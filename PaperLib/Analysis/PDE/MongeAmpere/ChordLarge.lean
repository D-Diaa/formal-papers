module

public import PaperLib.Analysis.PDE.MongeAmpere.BoundaryTaylor
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Large-Distance Boundary Chord Separation for Monge–Ampère Solutions

This module provides shared boundary Glaeser / Taylor helpers and proves the uniform two-point
boundary chord separation lower bound `c_L ≤ max (ut p) (ut q)` when `‖p - q‖ ≥ d₀ > 0` for
nonnegative convex classical Monge–Ampère solutions `ut` on a bounded uniformly convex `C³`
domain `Ω ⊆ ℝⁿ` (`n ≥ 2`).

## Main declarations

* `TauCeti.PDE.exists_unit_perp_of_two_le` — existence of a unit vector orthogonal to a given unit
  vector in `EuclideanSpace ℝ (Fin n)` (`n ≥ 2`).
* `TauCeti.PDE.glaeser_at_frontier` — quantitative tangential Glaeser gradient bound at a boundary
  point `p ∈ frontier Ω`.
* `TauCeti.PDE.glaeser_sqrt_bound` — square-root tangential gradient bound `|G v| ≤ C √M`.
* `TauCeti.PDE.twoPoint_chord_separation_large` — uniform separation lower bound when
  `‖p - q‖ ≥ d₀`.
-/

public section

noncomputable section

open PaperLib.PDE (IsUniformlyConvexDomainOfClass mongeAmpereDet)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

section SeparationHelpers

/-- For `n ≥ 2`, every unit vector `e ∈ ℝⁿ` admits a unit orthogonal vector `ν`. -/
theorem exists_unit_perp_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ∃ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 ∧ ⟪ν, e⟫_ℝ = 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1]
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 1
  let e1 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i1 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have he01 : ⟪e0, e1⟫_ℝ = 0 := by
    simp [e0, e1, EuclideanSpace.inner_single_left, hi01.symm]
  have he2 : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he]; ring
  let w0 : EuclideanSpace ℝ (Fin n) := e0 - ⟪e0, e⟫_ℝ • e
  let w1 : EuclideanSpace ℝ (Fin n) := e1 - ⟪e1, e⟫_ℝ • e
  have hw0_perp : ⟪w0, e⟫_ℝ = 0 := by
    simp only [w0, inner_sub_left, real_inner_smul_left, he2, mul_one, sub_self]
  have hw1_perp : ⟪w1, e⟫_ℝ = 0 := by
    simp only [w1, inner_sub_left, real_inner_smul_left, he2, mul_one, sub_self]
  by_cases h0 : w0 ≠ 0
  · refine ⟨‖w0‖⁻¹ • w0, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
    · rw [real_inner_smul_left, hw0_perp, mul_zero]
  · push Not at h0
    have h1 : w1 ≠ 0 := by
      intro hw1
      have he0_eq : e0 = ⟪e0, e⟫_ℝ • e := sub_eq_zero.mp h0
      have he1_eq : e1 = ⟪e1, e⟫_ℝ • e := sub_eq_zero.mp hw1
      have h0sq : ⟪e0, e⟫_ℝ ^ 2 = 1 := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖v‖ ^ 2) he0_eq
        simp only [he0_norm, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs] at this
        linarith
      have h1sq : ⟪e1, e⟫_ℝ ^ 2 = 1 := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖v‖ ^ 2) he1_eq
        simp only [he1_norm, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs] at this
        linarith
      have hprod : ⟪e0, e⟫_ℝ * ⟪e1, e⟫_ℝ = 0 := by
        have := he01
        rw [he0_eq, he1_eq, real_inner_smul_left, real_inner_smul_right, he2, mul_one] at this
        exact this
      have hprod_sq : (⟪e0, e⟫_ℝ * ⟪e1, e⟫_ℝ) ^ 2 = 1 := by
        rw [mul_pow, h0sq, h1sq, mul_one]
      rw [hprod, zero_pow two_ne_zero] at hprod_sq
      norm_num at hprod_sq
    refine ⟨‖w1‖⁻¹ • w1, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h1)]
    · rw [real_inner_smul_left, hw1_perp, mul_zero]

/-- Pointwise bound on `closure Ω` inherited from a bound on `‖iteratedFDeriv ℝ 0 f‖` on `Ω`. -/
theorem abs_le_on_closure_of_iteratedFDeriv_zero {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hf_c : ContinuousOn f (closure Ω))
    (h0 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 0 f x‖ ≤ M) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ closure Ω) : |f z| ≤ M := by
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hz
  have hseq_cl : Tendsto seq atTop (𝓝[closure Ω] z) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
      (Eventually.of_forall fun k ↦ subset_closure (hseq_mem k))
  have hlim : Tendsto (fun k ↦ |f (seq k)|) atTop (𝓝 |f z|) :=
    ((hf_c.continuousWithinAt hz).tendsto.comp hseq_cl).abs
  refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
  have hk := h0 (seq k) (hseq_mem k)
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hk

/-- Exact 3rd-order Taylor expansion of the defining function `ρ` at a boundary point
`p ∈ closure Ω`, with linear part `v ↦ ⟪∇ ρ p, v⟫_ℝ` and symmetric quadratic part
`fderiv ℝ (fderiv ℝ ρ) p`. -/
theorem taylor3_defining_at_closure {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    (hWo : IsOpen W) (hclW : closure Ω ⊆ W)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ3 : ContDiffOn ℝ 3 ρ W)
    {M_ρ : ℝ} (hM_ρ : 0 ≤ M_ρ)
    (hDm : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M_ρ)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ closure Ω) :
    ‖fderiv ℝ (fderiv ℝ ρ) p‖ ≤ M_ρ ∧
    (∀ u v, fderiv ℝ (fderiv ℝ ρ) p u v = fderiv ℝ (fderiv ℝ ρ) p v u) ∧
    (∀ x ∈ closure Ω,
      |ρ x - (ρ p + ⟪∇ ρ p, x - p⟫_ℝ +
        (1 / 2) * fderiv ℝ (fderiv ℝ ρ) p (x - p) (x - p))| ≤ (M_ρ / 6) * ‖x - p‖ ^ 3) := by
  obtain ⟨G, H, -, hH_bd, hH_sym, hGH_lip, htay⟩ :=
    exists_taylor3_at_closure hΩ.isOpen hΩ.convex hΩ.nonempty
      (hρ3.continuousOn.mono hclW) (hρ3.mono (subset_closure.trans hclW)) hM_ρ hDm hp
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hp
  have hpW : p ∈ W := hclW hp
  have hf1_cd : ContDiffOn ℝ 2 (fderiv ℝ ρ) W := hρ3.fderiv_of_isOpen hWo (m := 2) (by norm_num)
  have hf2_cd : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ ρ)) W :=
    hf1_cd.fderiv_of_isOpen hWo (m := 1) (by norm_num)
  have hG_eq : G = fderiv ℝ ρ p := by
    have hcont : ContinuousAt (fderiv ℝ ρ) p :=
      hf1_cd.continuousOn.continuousAt (hWo.mem_nhds hpW)
    have hlimL : Tendsto (fun k ↦ ‖G - fderiv ℝ ρ (seq k)‖) atTop (𝓝 ‖G - fderiv ℝ ρ p‖) :=
      (tendsto_const_nhds.sub (hcont.tendsto.comp hseq_lim)).norm
    have hlimR : Tendsto (fun k ↦ M_ρ * ‖p - seq k‖) atTop (𝓝 (M_ρ * ‖p - p‖)) :=
      ((tendsto_const_nhds.sub hseq_lim).norm).const_mul M_ρ
    simp only [sub_self, norm_zero, mul_zero] at hlimR
    have hle : ‖G - fderiv ℝ ρ p‖ ≤ 0 := le_of_tendsto_of_tendsto hlimL hlimR
      (Eventually.of_forall fun k ↦ (hGH_lip (seq k) (hseq_mem k)).1)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  have hH_eq : H = fderiv ℝ (fderiv ℝ ρ) p := by
    have hcont : ContinuousAt (fderiv ℝ (fderiv ℝ ρ)) p :=
      hf2_cd.continuousOn.continuousAt (hWo.mem_nhds hpW)
    have hlimL : Tendsto (fun k ↦ ‖H - fderiv ℝ (fderiv ℝ ρ) (seq k)‖) atTop
        (𝓝 ‖H - fderiv ℝ (fderiv ℝ ρ) p‖) :=
      (tendsto_const_nhds.sub (hcont.tendsto.comp hseq_lim)).norm
    have hlimR : Tendsto (fun k ↦ M_ρ * ‖p - seq k‖) atTop (𝓝 (M_ρ * ‖p - p‖)) :=
      ((tendsto_const_nhds.sub hseq_lim).norm).const_mul M_ρ
    simp only [sub_self, norm_zero, mul_zero] at hlimR
    have hle : ‖H - fderiv ℝ (fderiv ℝ ρ) p‖ ≤ 0 := le_of_tendsto_of_tendsto hlimL hlimR
      (Eventually.of_forall fun k ↦ (hGH_lip (seq k) (hseq_mem k)).2)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  have hG_inner : ∀ v, G v = ⟪∇ ρ p, v⟫_ℝ := fun v ↦ by
    rw [hG_eq]
    have hρg : HasGradientAt ρ (∇ ρ p) p :=
      ((hρ3.contDiffAt (hWo.mem_nhds hpW)).differentiableAt (by norm_num)).hasGradientAt
    rw [hρg.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
  refine ⟨hH_eq ▸ hH_bd, hH_eq ▸ hH_sym, fun x hx ↦ ?_⟩
  simpa only [hG_inner, hH_eq] using htay x hx

/-- Quantitative tangential Glaeser bound at a boundary point `p ∈ frontier Ω`: if `f ≥ 0` on
`frontier Ω`, `f p ≤ M`, `G ν_p = 0`, and `f` admits a 3rd-order Taylor expansion at `p` on
`closure Ω`, then for every tangential unit vector `v ⊥ ν_p` and small step `δ > 0`,
`|G v| * δ ≤ M + (1 / 2) * |H v v| * δ² + (3 * M_H * M_ρ / g_min + 8 * C₃) * δ³`. -/
theorem glaeser_at_frontier {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hWo : IsOpen W)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ2 : ContDiffOn ℝ 2 ρ W)
    (hmem : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) (hρ_fr : ∀ z ∈ frontier Ω, ρ z = 0)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ frontier Ω)
    {r_W M_ρ g_min : ℝ} (hr_W : 0 < r_W) (hM_ρ : 1 ≤ M_ρ) (hg_min : 0 < g_min)
    (hcbW : closedBall p r_W ⊆ W)
    (hgrad_lip : ∀ x ∈ closedBall p r_W, ‖∇ ρ x - ∇ ρ p‖ ≤ M_ρ * ‖x - p‖)
    (hgp_min : g_min ≤ ‖∇ ρ p‖)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {M M_H C₃ : ℝ}
    (hf_nonneg : ∀ z ∈ frontier Ω, 0 ≤ f z) (hfp : f p ≤ M) (hC₃ : 0 ≤ C₃)
    {G : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hH_bd : ‖H‖ ≤ M_H) (hH_sym : ∀ u w, H u w = H w u)
    (hG_norm : G (‖∇ ρ p‖⁻¹ • ∇ ρ p) = 0)
    (htay : ∀ x ∈ closure Ω,
      |f x - (f p + G (x - p) + (1 / 2) * H (x - p) (x - p))| ≤ C₃ * ‖x - p‖ ^ 3)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) (hv_perp : ⟪v, ‖∇ ρ p‖⁻¹ • ∇ ρ p⟫_ℝ = 0)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ min (r_W / 4) (g_min / (4 * M_ρ))) :
    |G v| * δ ≤ M + (1 / 2) * |H v v| * δ ^ 2 +
      (3 * M_H * M_ρ / g_min + 8 * C₃) * δ ^ 3 := by
  have hM_ρ_pos : 0 < M_ρ := by linarith
  let νp : EuclideanSpace ℝ (Fin n) := ‖∇ ρ p‖⁻¹ • ∇ ρ p
  have hgp_pos : 0 < ‖∇ ρ p‖ := hg_min.trans_le hgp_min
  have hνp_norm : ‖νp‖ = 1 := by
    simp only [νp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgp_pos.le)]
    exact inv_mul_cancel₀ hgp_pos.ne'
  have hgp_νp : g_min ≤ ⟪∇ ρ p, νp⟫_ℝ := by
    have : ⟪∇ ρ p, νp⟫_ℝ = ‖∇ ρ p‖ := by
      simp only [νp, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hgp_pos.ne']
    linarith
  have hgp_v : ⟪∇ ρ p, v⟫_ℝ = 0 := by
    have h0 : ‖∇ ρ p‖⁻¹ * ⟪∇ ρ p, v⟫_ℝ = 0 := by
      rw [real_inner_comm] at hv_perp
      simpa only [νp, real_inner_smul_left] using hv_perp
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hgp_pos.ne')
  let t_max : ℝ := min (r_W / 4) (g_min / (4 * M_ρ))
  have ht_max_pos : 0 < t_max := lt_min (by positivity) (by positivity)
  have hδ1 : δ ≤ r_W / 4 := hδ_le.trans (min_le_left _ _)
  have hδ2 : δ ≤ g_min / (4 * M_ρ) := hδ_le.trans (min_le_right _ _)
  have hδ_lt_tmax : M_ρ * δ ^ 2 < (g_min / 2) * t_max := by
    have hMδ : M_ρ * δ ≤ g_min / 4 := by
      calc M_ρ * δ ≤ M_ρ * (g_min / (4 * M_ρ)) := mul_le_mul_of_nonneg_left hδ2 hM_ρ_pos.le
        _ = g_min / 4 := by field_simp [hM_ρ_pos.ne']
    calc M_ρ * δ ^ 2 = (M_ρ * δ) * δ := by ring
      _ ≤ (g_min / 4) * t_max := mul_le_mul hMδ hδ_le hδ_pos.le (by positivity)
      _ < (g_min / 2) * t_max := by nlinarith [hg_min, ht_max_pos]
  -- Direct signed probe lemma for `s = δ` and `s = -δ`.
  have hprobe : ∀ s : ℝ, |s| = δ →
      -(s * G v) ≤ M + (1 / 2) * |H v v| * δ ^ 2 +
        (3 * M_H * M_ρ / g_min + 8 * C₃) * δ ^ 3 := by
    intro s hs
    let y : EuclideanSpace ℝ (Fin n) := p + s • v
    have hseg_cb : ∀ t ∈ Icc (-t_max) t_max, y + t • νp ∈ closedBall p r_W := fun t ht ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hdiff : y + t • νp - p = s • v + t • νp := by simp only [y]; abel
      rw [hdiff]
      have ht_abs : |t| ≤ t_max := abs_le.mpr ht
      have h1 : ‖s • v + t • νp‖ ≤ ‖s • v‖ + ‖t • νp‖ := norm_add_le _ _
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs, hs,
        norm_smul, hνp_norm, mul_one, Real.norm_eq_abs] at h1
      have ht_le : t_max ≤ r_W / 4 := min_le_left _ _
      linarith
    have hderiv_pos : ∀ t ∈ Icc (-t_max) t_max, g_min / 2 ≤ ⟪∇ ρ (y + t • νp), νp⟫_ℝ :=
      fun t ht ↦ by
        have hdiff : y + t • νp - p = s • v + t • νp := by simp only [y]; abel
        have hdist : ‖y + t • νp - p‖ ≤ g_min / (2 * M_ρ) := by
          rw [hdiff]
          have h1 : ‖s • v + t • νp‖ ≤ ‖s • v‖ + ‖t • νp‖ := norm_add_le _ _
          rw [norm_smul, hv, mul_one, Real.norm_eq_abs, hs,
            norm_smul, hνp_norm, mul_one, Real.norm_eq_abs] at h1
          have ht_abs : |t| ≤ g_min / (4 * M_ρ) := (abs_le.mpr ht).trans (min_le_right _ _)
          have : g_min / (4 * M_ρ) + g_min / (4 * M_ρ) = g_min / (2 * M_ρ) := by ring
          linarith
        have hlip := hgrad_lip (y + t • νp) (hseg_cb t ht)
        have hsub : |⟪∇ ρ (y + t • νp) - ∇ ρ p, νp⟫_ℝ| ≤ g_min / 2 := by
          calc |⟪∇ ρ (y + t • νp) - ∇ ρ p, νp⟫_ℝ|
              ≤ ‖∇ ρ (y + t • νp) - ∇ ρ p‖ * ‖νp‖ := abs_real_inner_le_norm _ _
            _ = ‖∇ ρ (y + t • νp) - ∇ ρ p‖ := by rw [hνp_norm, mul_one]
            _ ≤ M_ρ * ‖y + t • νp - p‖ := hlip
            _ ≤ M_ρ * (g_min / (2 * M_ρ)) := mul_le_mul_of_nonneg_left hdist hM_ρ_pos.le
            _ = g_min / 2 := by field_simp [hM_ρ_pos.ne']
        have hsplit : ⟪∇ ρ (y + t • νp), νp⟫_ℝ =
            ⟪∇ ρ p, νp⟫_ℝ + ⟪∇ ρ (y + t • νp) - ∇ ρ p, νp⟫_ℝ := by
          rw [inner_sub_left]; ring
        linarith [(abs_le.mp hsub).1]
    -- Bound `|ρ y| ≤ M_ρ * δ ^ 2` by 1D MVT along `[p, y]`.
    have hρy_le : |ρ y| ≤ M_ρ * δ ^ 2 := by
      let φ : ℝ → ℝ := fun r ↦ ρ (p + (r * s) • v)
      have hcb_seg : ∀ r ∈ Icc (0 : ℝ) 1, p + (r * s) • v ∈ closedBall p r_W := fun r hr ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg hr.1, hs]
        nlinarith [hr.2, hδ1, hr_W]
      have hφ_deriv : ∀ r ∈ Icc (0 : ℝ) 1,
          HasDerivAt φ (s * ⟪∇ ρ (p + (r * s) • v), v⟫_ℝ) r := fun r hr ↦ by
        have hline : HasDerivAt (fun τ : ℝ ↦ p + (τ * s) • v) (s • v) r := by
          have h1 : HasDerivAt (fun τ : ℝ ↦ τ * s) s r := by
            convert (hasDerivAt_id' r).mul_const s using 1; ring
          exact (h1.smul_const v).const_add p
        have hρd : HasGradientAt ρ (∇ ρ (p + (r * s) • v)) (p + (r * s) • v) :=
          ((hρ2.contDiffAt (hWo.mem_nhds (hcbW (hcb_seg r hr)))).differentiableAt
            two_ne_zero).hasGradientAt
        have hc := hρd.hasFDerivAt.comp_hasDerivAt r hline
        simpa [φ, Function.comp_def, InnerProductSpace.toDual_apply_apply,
          real_inner_smul_right] using hc
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ
        (fun r ↦ s * ⟪∇ ρ (p + (r * s) • v), v⟫_ℝ) zero_lt_one
        (fun r hr ↦ (hφ_deriv r hr).continuousAt.continuousWithinAt)
        (fun r hr ↦ hφ_deriv r ⟨hr.1.le, hr.2.le⟩)
      have hφ10 : φ 1 - φ 0 = ρ y := by simp [φ, y, hρ_fr p hp]
      rw [sub_zero, div_one, hφ10] at hslope
      rw [← hslope]
      have hsub_g : ⟪∇ ρ (p + (ξ * s) • v), v⟫_ℝ =
          ⟪∇ ρ (p + (ξ * s) • v) - ∇ ρ p, v⟫_ℝ := by
        rw [inner_sub_left, hgp_v, sub_zero]
      rw [hsub_g, abs_mul, hs]
      have hnorm_diff : ‖p + (ξ * s) • v - p‖ ≤ δ := by
        rw [add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_mul,
          abs_of_pos hξ.1, hs]
        nlinarith [hξ.2]
      calc δ * |⟪∇ ρ (p + (ξ * s) • v) - ∇ ρ p, v⟫_ℝ|
          ≤ δ * (‖∇ ρ (p + (ξ * s) • v) - ∇ ρ p‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hδ_pos.le
        _ = δ * ‖∇ ρ (p + (ξ * s) • v) - ∇ ρ p‖ := by rw [hv, mul_one]
        _ ≤ δ * (M_ρ * ‖p + (ξ * s) • v - p‖) :=
            mul_le_mul_of_nonneg_left (hgrad_lip _ (hcb_seg ξ ⟨hξ.1.le, hξ.2.le⟩)) hδ_pos.le
        _ ≤ δ * (M_ρ * δ) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hnorm_diff hM_ρ_pos.le) hδ_pos.le
        _ = M_ρ * δ ^ 2 := by ring
    -- Apply 1D normal boundary hitting at `y`.
    obtain ⟨t, ht_le, hz_fr⟩ := exists_frontier_along_normal hΩo hWo hρ2 hmem ht_max_pos
      (half_pos hg_min) (fun r hr ↦ hcbW (hseg_cb r hr)) hderiv_pos
      (hρy_le.trans_lt hδ_lt_tmax)
    let z : EuclideanSpace ℝ (Fin n) := y + t • νp
    have hz_diff : z - p = s • v + t • νp := by simp only [z, y]; abel
    have ht_bd : |t| ≤ (2 * M_ρ / g_min) * δ ^ 2 := by
      calc |t| ≤ |ρ y| / (g_min / 2) := ht_le
        _ ≤ (M_ρ * δ ^ 2) / (g_min / 2) :=
            div_le_div_of_nonneg_right hρy_le (by positivity)
        _ = (2 * M_ρ / g_min) * δ ^ 2 := by ring
    have ht_le_δ : |t| ≤ δ := by
      calc |t| ≤ (2 * M_ρ / g_min) * δ ^ 2 := ht_bd
        _ = ((2 * M_ρ / g_min) * δ) * δ := by ring
        _ ≤ (1 / 2) * δ := by
            refine mul_le_mul_of_nonneg_right ?_ hδ_pos.le
            have h := mul_le_mul_of_nonneg_left hδ2 (show 0 ≤ 2 * M_ρ / g_min by positivity)
            have heq : 2 * M_ρ / g_min * (g_min / (4 * M_ρ)) = 1 / 2 := by
              field_simp [hg_min.ne', hM_ρ_pos.ne']; ring
            linarith
        _ ≤ δ := by linarith
    have hz_norm : ‖z - p‖ ≤ 2 * δ := by
      rw [hz_diff]
      have h1 : ‖s • v + t • νp‖ ≤ ‖s • v‖ + ‖t • νp‖ := norm_add_le _ _
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs, hs,
        norm_smul, hνp_norm, mul_one, Real.norm_eq_abs] at h1
      linarith
    have hGz : G (z - p) = s * G v := by
      rw [hz_diff, map_add, map_smul, map_smul, hG_norm]
      simp [smul_eq_mul]
    have hHz : H (z - p) (z - p) =
        s ^ 2 * H v v + 2 * s * t * H v νp + t ^ 2 * H νp νp := by
      rw [hz_diff, map_add, map_smul, map_smul]
      simp only [add_apply, smul_apply, map_add, map_smul, smul_eq_mul, hH_sym νp v]
      ring
    have hHvν : |H v νp| ≤ M_H := by
      calc |H v νp| = ‖H v νp‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖H v‖ * ‖νp‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖H‖ * ‖v‖) * ‖νp‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖H‖ := by rw [hv, hνp_norm, mul_one, mul_one]
        _ ≤ M_H := hH_bd
    have hHνν : |H νp νp| ≤ M_H := by
      calc |H νp νp| = ‖H νp νp‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖H νp‖ * ‖νp‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖H‖ * ‖νp‖) * ‖νp‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖H‖ := by rw [hνp_norm, mul_one, mul_one]
        _ ≤ M_H := hH_bd
    have hHz_le : (1 / 2) * H (z - p) (z - p) ≤
        (1 / 2) * |H v v| * δ ^ 2 + (3 * M_H * M_ρ / g_min) * δ ^ 3 := by
      have hs2 : s ^ 2 = δ ^ 2 := by rw [← sq_abs s, hs]
      have h1 : s ^ 2 * H v v ≤ |H v v| * δ ^ 2 := by
        rw [hs2, mul_comm]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg δ)
      have h2 : |s * t * H v νp| ≤ (2 * M_H * M_ρ / g_min) * δ ^ 3 := by
        rw [abs_mul, abs_mul, hs]
        calc δ * |t| * |H v νp|
            ≤ δ * ((2 * M_ρ / g_min) * δ ^ 2) * M_H :=
              mul_le_mul (mul_le_mul_of_nonneg_left ht_bd hδ_pos.le) hHvν (abs_nonneg _)
                (by positivity)
          _ = (2 * M_H * M_ρ / g_min) * δ ^ 3 := by ring
      have h3 : |(1 / 2) * t ^ 2 * H νp νp| ≤ (M_H * M_ρ / g_min) * δ ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_pow]
        have ht2 : |t| ^ 2 ≤ (2 * M_ρ / g_min) * δ ^ 3 := by
          calc |t| ^ 2 = |t| * |t| := sq _
            _ ≤ δ * ((2 * M_ρ / g_min) * δ ^ 2) :=
                mul_le_mul ht_le_δ ht_bd (abs_nonneg _) hδ_pos.le
            _ = (2 * M_ρ / g_min) * δ ^ 3 := by ring
        calc 1 / 2 * |t| ^ 2 * |H νp νp|
            ≤ 1 / 2 * ((2 * M_ρ / g_min) * δ ^ 3) * M_H :=
              mul_le_mul (mul_le_mul_of_nonneg_left ht2 (by positivity)) hHνν (abs_nonneg _)
                (by positivity)
          _ = (M_H * M_ρ / g_min) * δ ^ 3 := by ring
      have hsum : 2 * M_H * M_ρ / g_min * δ ^ 3 + M_H * M_ρ / g_min * δ ^ 3 =
          3 * M_H * M_ρ / g_min * δ ^ 3 := by ring
      have h2' := (abs_le.mp h2).2
      have h3' := (abs_le.mp h3).2
      rw [hHz]
      linarith only [h1, h2', h3', hsum]
    have hfz0 : 0 ≤ f z := hf_nonneg z hz_fr
    have htay_z := (abs_le.mp (htay z (frontier_subset_closure hz_fr))).2
    have hcub : C₃ * ‖z - p‖ ^ 3 ≤ 8 * C₃ * δ ^ 3 := by
      have hpow : ‖z - p‖ ^ 3 ≤ (2 * δ) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hz_norm 3
      nlinarith [mul_le_mul_of_nonneg_left hpow hC₃]
    rw [hGz] at htay_z
    linarith
  have hpos := hprobe δ (abs_of_pos hδ_pos)
  have hneg := hprobe (-δ) (by rw [abs_neg, abs_of_pos hδ_pos])
  rcases le_total (G v) 0 with hle | hge
  · rw [abs_of_nonpos hle]; linarith
  · rw [abs_of_nonneg hge]; linarith

/-- Square-root form of `glaeser_at_frontier` handling `M = 0` and `M > 0` uniformly. -/
theorem glaeser_sqrt_bound {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hWo : IsOpen W)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ2 : ContDiffOn ℝ 2 ρ W)
    (hmem : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) (hρ_fr : ∀ z ∈ frontier Ω, ρ z = 0)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ frontier Ω)
    {r_W M_ρ g_min : ℝ} (hr_W : 0 < r_W) (hM_ρ : 1 ≤ M_ρ) (hg_min : 0 < g_min)
    (hcbW : closedBall p r_W ⊆ W)
    (hgrad_lip : ∀ x ∈ closedBall p r_W, ‖∇ ρ x - ∇ ρ p‖ ≤ M_ρ * ‖x - p‖)
    (hgp_min : g_min ≤ ‖∇ ρ p‖)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {M M_H C₃ : ℝ}
    (hf_nonneg : ∀ z ∈ frontier Ω, 0 ≤ f z) (hM_nonneg : 0 ≤ M) (hfp : f p ≤ M)
    (hM_H : 0 ≤ M_H) (hC₃ : 0 ≤ C₃)
    {G : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hH_bd : ‖H‖ ≤ M_H) (hH_sym : ∀ u w, H u w = H w u)
    (hG_norm : G (‖∇ ρ p‖⁻¹ • ∇ ρ p) = 0)
    (htay : ∀ x ∈ closure Ω,
      |f x - (f p + G (x - p) + (1 / 2) * H (x - p) (x - p))| ≤ C₃ * ‖x - p‖ ^ 3)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) (hv_perp : ⟪v, ‖∇ ρ p‖⁻¹ • ∇ ρ p⟫_ℝ = 0)
    (hM_le : M ≤ (min (r_W / 4) (g_min / (4 * M_ρ))) ^ 2) :
    |G v| ≤ (1 + (1 / 2) * M_H +
      (3 * M_H * M_ρ / g_min + 8 * C₃) * min (r_W / 4) (g_min / (4 * M_ρ))) * Real.sqrt M := by
  let t_max : ℝ := min (r_W / 4) (g_min / (4 * M_ρ))
  have ht_pos : 0 < t_max := lt_min (by positivity) (by positivity)
  have hHvv : |H v v| ≤ M_H := by
    calc |H v v| = ‖H v v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖H v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖H‖ * ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖H‖ := by rw [hv, mul_one, mul_one]
      _ ≤ M_H := hH_bd
  let C_gl : ℝ := 1 + (1 / 2) * M_H + (3 * M_H * M_ρ / g_min + 8 * C₃) * t_max
  have hC_gl_pos : 0 < C_gl := by positivity
  rcases hM_nonneg.eq_or_lt with rfl | hM_pos
  · rw [Real.sqrt_zero, mul_zero]
    by_contra hgt
    push Not at hgt
    let δ : ℝ := min t_max (|G v| / (2 * C_gl))
    have hδ_pos : 0 < δ := lt_min ht_pos (by positivity)
    have hδ_le : δ ≤ t_max := min_le_left _ _
    have hδ_le2 : δ ≤ |G v| / (2 * C_gl) := min_le_right _ _
    have hgl := glaeser_at_frontier hΩo hWo hρ2 hmem hρ_fr hp hr_W hM_ρ hg_min hcbW hgrad_lip
      hgp_min hf_nonneg hfp hC₃ hH_bd hH_sym hG_norm htay hv hv_perp hδ_pos hδ_le
    have hbd : |G v| * δ ≤ (C_gl * δ) * δ := by
      have h1 : (1 / 2) * |H v v| * δ ^ 2 ≤ (1 / 2) * M_H * δ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hHvv (by positivity)) (sq_nonneg δ)
      have h2 : (3 * M_H * M_ρ / g_min + 8 * C₃) * δ ^ 3 ≤
          ((3 * M_H * M_ρ / g_min + 8 * C₃) * t_max) * δ ^ 2 := by
        have hpow : δ ^ 3 = δ * δ ^ 2 := by ring
        rw [hpow]
        have := mul_le_mul_of_nonneg_left hδ_le
          (show 0 ≤ 3 * M_H * M_ρ / g_min + 8 * C₃ by positivity)
        have := mul_le_mul_of_nonneg_right this (sq_nonneg δ)
        linarith only [this]
      have h3 : (1 / 2) * M_H * δ ^ 2 + ((3 * M_H * M_ρ / g_min + 8 * C₃) * t_max) * δ ^ 2 ≤
          (C_gl * δ) * δ := by
        have : (C_gl * δ) * δ - ((1 / 2) * M_H * δ ^ 2 +
            ((3 * M_H * M_ρ / g_min + 8 * C₃) * t_max) * δ ^ 2) = δ ^ 2 := by
          simp only [C_gl]; ring
        linarith only [this, sq_nonneg δ]
      linarith only [hgl, h1, h2, h3]
    have hGv_le : |G v| ≤ C_gl * δ := le_of_mul_le_mul_right hbd hδ_pos
    have hCδ : C_gl * δ ≤ |G v| / 2 := by
      calc C_gl * δ ≤ C_gl * (|G v| / (2 * C_gl)) := mul_le_mul_of_nonneg_left hδ_le2 hC_gl_pos.le
        _ = |G v| / 2 := by field_simp [hC_gl_pos.ne']
    linarith only [hGv_le, hCδ, hgt]
  · let δ : ℝ := Real.sqrt M
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hM_pos
    have hδ_sq : δ ^ 2 = M := Real.sq_sqrt hM_pos.le
    have hδ_le : δ ≤ t_max := by
      have h := Real.sqrt_le_sqrt hM_le
      rwa [Real.sqrt_sq ht_pos.le] at h
    have hgl := glaeser_at_frontier hΩo hWo hρ2 hmem hρ_fr hp hr_W hM_ρ hg_min hcbW hgrad_lip
      hgp_min hf_nonneg hfp hC₃ hH_bd hH_sym hG_norm htay hv hv_perp hδ_pos hδ_le
    have hbd : |G v| * δ ≤ (C_gl * δ) * δ := by
      have h1 : (1 / 2) * |H v v| * δ ^ 2 ≤ (1 / 2) * M_H * δ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hHvv (by positivity)) (sq_nonneg δ)
      have h2 : (3 * M_H * M_ρ / g_min + 8 * C₃) * δ ^ 3 ≤
          ((3 * M_H * M_ρ / g_min + 8 * C₃) * t_max) * δ ^ 2 := by
        have hpow : δ ^ 3 = δ * δ ^ 2 := by ring
        rw [hpow]
        have := mul_le_mul_of_nonneg_left hδ_le
          (show 0 ≤ 3 * M_H * M_ρ / g_min + 8 * C₃ by positivity)
        have := mul_le_mul_of_nonneg_right this (sq_nonneg δ)
        linarith only [this]
      have h3 : M + (1 / 2) * M_H * δ ^ 2 +
          ((3 * M_H * M_ρ / g_min + 8 * C₃) * t_max) * δ ^ 2 = (C_gl * δ) * δ := by
        rw [← hδ_sq]; simp only [C_gl]; ring
      linarith only [hgl, h1, h2, h3]
    exact le_of_mul_le_mul_right hbd hδ_pos

/-- Scaled Glaeser tangential gradient bound `|G v| ≤ C √(M d)` when `|H v v| ≤ K_H d`
and `M ≤ t_max² d³`. -/
theorem glaeser_scaled_bound {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hWo : IsOpen W)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ2 : ContDiffOn ℝ 2 ρ W)
    (hmem : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) (hρ_fr : ∀ z ∈ frontier Ω, ρ z = 0)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ frontier Ω)
    {r_W M_ρ g_min : ℝ} (hr_W : 0 < r_W) (hM_ρ : 1 ≤ M_ρ) (hg_min : 0 < g_min)
    (hcbW : closedBall p r_W ⊆ W)
    (hgrad_lip : ∀ x ∈ closedBall p r_W, ‖∇ ρ x - ∇ ρ p‖ ≤ M_ρ * ‖x - p‖)
    (hgp_min : g_min ≤ ‖∇ ρ p‖)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {M M_H C₃ : ℝ}
    (hf_nonneg : ∀ z ∈ frontier Ω, 0 ≤ f z) (hM_nonneg : 0 ≤ M) (hfp : f p ≤ M)
    (hM_H : 0 ≤ M_H) (hC₃ : 0 ≤ C₃)
    {G : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hH_bd : ‖H‖ ≤ M_H) (hH_sym : ∀ u w, H u w = H w u)
    (hG_norm : G (‖∇ ρ p‖⁻¹ • ∇ ρ p) = 0)
    (htay : ∀ x ∈ closure Ω,
      |f x - (f p + G (x - p) + (1 / 2) * H (x - p) (x - p))| ≤ C₃ * ‖x - p‖ ^ 3)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) (hv_perp : ⟪v, ‖∇ ρ p‖⁻¹ • ∇ ρ p⟫_ℝ = 0)
    {d K_H : ℝ} (hd_pos : 0 < d) (hd_le1 : d ≤ 1)
    (hHvv : |H v v| ≤ K_H * d)
    (hM_le : M ≤ (min (r_W / 4) (g_min / (4 * M_ρ))) ^ 2 * d ^ 3) :
    |G v| ≤ (1 + (1 / 2) * K_H +
      (3 * M_H * M_ρ / g_min + 8 * C₃) * min (r_W / 4) (g_min / (4 * M_ρ))) *
      Real.sqrt (M * d) := by
  let t_max : ℝ := min (r_W / 4) (g_min / (4 * M_ρ))
  have ht_pos : 0 < t_max := lt_min (by positivity) (by positivity)
  rcases hM_nonneg.eq_or_lt with rfl | hM_pos
  · rw [zero_mul, Real.sqrt_zero, mul_zero]
    have h0 := glaeser_sqrt_bound hΩo hWo hρ2 hmem hρ_fr hp hr_W hM_ρ hg_min hcbW hgrad_lip
      hgp_min hf_nonneg le_rfl hfp hM_H hC₃ hH_bd hH_sym hG_norm htay hv hv_perp (sq_nonneg _)
    simpa only [Real.sqrt_zero, mul_zero] using h0
  · let δ : ℝ := Real.sqrt (M / d)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    have hδ_sq : δ ^ 2 = M / d := Real.sq_sqrt (by positivity)
    have hδ_le_td : δ ≤ t_max * d := by
      have hsq : M / d ≤ (t_max * d) ^ 2 := by
        have h1 := div_le_div_of_nonneg_right hM_le hd_pos.le
        have h2 : t_max ^ 2 * d ^ 3 / d = (t_max * d) ^ 2 := by field_simp [hd_pos.ne']
        linarith only [h1, h2]
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at h
    have hδ_le : δ ≤ t_max := by
      calc δ ≤ t_max * d := hδ_le_td
        _ ≤ t_max * 1 := mul_le_mul_of_nonneg_left hd_le1 ht_pos.le
        _ = t_max := mul_one _
    have hgl := glaeser_at_frontier hΩo hWo hρ2 hmem hρ_fr hp hr_W hM_ρ hg_min hcbW hgrad_lip
      hgp_min hf_nonneg hfp hC₃ hH_bd hH_sym hG_norm htay hv hv_perp hδ_pos hδ_le
    let C_sc : ℝ := 1 + (1 / 2) * K_H + (3 * M_H * M_ρ / g_min + 8 * C₃) * t_max
    have h1 : (1 / 2) * |H v v| * δ ^ 2 ≤ (1 / 2) * K_H * M := by
      rw [hδ_sq]
      calc (1 / 2) * |H v v| * (M / d) ≤ (1 / 2) * (K_H * d) * (M / d) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hHvv (by positivity)) (by positivity)
        _ = (1 / 2) * K_H * M := by field_simp [hd_pos.ne']
    have h2 : (3 * M_H * M_ρ / g_min + 8 * C₃) * δ ^ 3 ≤
        ((3 * M_H * M_ρ / g_min + 8 * C₃) * t_max) * M := by
      have hpow : δ ^ 3 = δ * δ ^ 2 := by ring
      rw [hpow, hδ_sq]
      calc (3 * M_H * M_ρ / g_min + 8 * C₃) * (δ * (M / d))
          ≤ (3 * M_H * M_ρ / g_min + 8 * C₃) * ((t_max * d) * (M / d)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hδ_le_td (by positivity)) (by positivity)
        _ = ((3 * M_H * M_ρ / g_min + 8 * C₃) * t_max) * M := by field_simp [hd_pos.ne']
    have hprod : Real.sqrt (M * d) * δ = M := by
      simp only [δ]
      rw [← Real.sqrt_mul (by positivity)]
      have heq : M * d * (M / d) = M ^ 2 := by field_simp [hd_pos.ne']
      rw [heq, Real.sqrt_sq hM_pos.le]
    have hbd : |G v| * δ ≤ (C_sc * Real.sqrt (M * d)) * δ := by
      have hsum : M + (1 / 2) * K_H * M + ((3 * M_H * M_ρ / g_min + 8 * C₃) * t_max) * M =
          (C_sc * Real.sqrt (M * d)) * δ := by
        calc M + (1 / 2) * K_H * M + ((3 * M_H * M_ρ / g_min + 8 * C₃) * t_max) * M
            = C_sc * M := by simp only [C_sc]; ring
          _ = C_sc * (Real.sqrt (M * d) * δ) := by rw [hprod]
          _ = (C_sc * Real.sqrt (M * d)) * δ := by ring
      linarith only [hgl, h1, h2, hsum]
    exact le_of_mul_le_mul_right hbd hδ_pos

end SeparationHelpers

section LargeDistance

/-- Near a transverse boundary endpoint `r₀ ∈ frontier Ω` (`|⟪∇ ρ r₀, e⟫| ≥ γ_0`), distance to
`r₀` on `frontier Ω` is controlled by perpendicular distance to the chord line `{m₀ + s • e}`. -/
theorem near_frontier_norm_le_perp {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hWo : IsOpen W)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ2 : ContDiffOn ℝ 2 ρ W)
    (hρ_fr : ∀ z ∈ frontier Ω, ρ z = 0)
    {r_W M_ρ g_max γ_0 : ℝ} (hr_W : 0 < r_W) (hM_ρ : 0 < M_ρ) (hg_max : 0 < g_max)
    (hγ_0 : 0 < γ_0)
    {m₀ e r₀ : EuclideanSpace ℝ (Fin n)} {r_n : ℝ}
    (he_norm : ‖e‖ = 1) (hr₀ : r₀ ∈ frontier Ω) (hr₀_diff : r₀ - m₀ = r_n • e)
    (hcbW : closedBall r₀ r_W ⊆ W)
    (hgrad_r₀ : ‖∇ ρ r₀‖ ≤ g_max)
    (hgrad_lip : ∀ x ∈ closedBall r₀ r_W, ‖∇ ρ x - ∇ ρ r₀‖ ≤ M_ρ * ‖x - r₀‖)
    (hγ_r₀ : γ_0 ≤ |⟪∇ ρ r₀, e⟫_ℝ|)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω)
    (hz_r₀ : ‖z - r₀‖ ≤ min (r_W / 2) (γ_0 / (2 * M_ρ))) :
    ‖z - r₀‖ ≤ (2 * g_max / γ_0 + 2) * ‖(z - m₀) - ⟪e, z - m₀⟫_ℝ • e‖ := by
  let δ_L : ℝ := min (r_W / 2) (γ_0 / (2 * M_ρ))
  let s_z : ℝ := ⟪e, z - m₀⟫_ℝ
  let z_perp : EuclideanSpace ℝ (Fin n) := (z - m₀) - s_z • e
  have hz_split : z - r₀ = z_perp + (s_z - r_n) • e := by
    have h1 : z - r₀ = (z - m₀) - (r₀ - m₀) := by abel
    rw [h1, hr₀_diff, sub_smul]; simp only [z_perp, s_z]; abel
  have hseg_cb : ∀ τ ∈ Icc (0 : ℝ) 1, r₀ + τ • (z - r₀) ∈ closedBall r₀ r_W := fun τ hτ ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hτ.1]
    have hδ1 : δ_L ≤ r_W / 2 := min_le_left _ _
    calc τ * ‖z - r₀‖ ≤ 1 * δ_L := mul_le_mul hτ.2 hz_r₀ (norm_nonneg _) zero_le_one
      _ = δ_L := one_mul _
      _ ≤ r_W / 2 := hδ1
      _ ≤ r_W := by linarith only [hr_W]
  let φ : ℝ → ℝ := fun τ ↦ ρ (r₀ + τ • (z - r₀))
  have hφ_deriv : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ ⟪∇ ρ (r₀ + τ • (z - r₀)), z - r₀⟫_ℝ τ := fun τ hτ ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ r₀ + t • (z - r₀)) (z - r₀) τ := by
      convert ((hasDerivAt_id' τ).smul_const (z - r₀)).const_add r₀ using 1; simp
    have hρd : HasGradientAt ρ (∇ ρ (r₀ + τ • (z - r₀))) (r₀ + τ • (z - r₀)) :=
      ((hρ2.contDiffAt (hWo.mem_nhds (hcbW (hseg_cb τ hτ)))).differentiableAt
        two_ne_zero).hasGradientAt
    simpa [φ, Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hρd.hasFDerivAt.comp_hasDerivAt τ hline
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun τ ↦ ⟪∇ ρ (r₀ + τ • (z - r₀)), z - r₀⟫_ℝ) zero_lt_one
    (fun τ hτ ↦ (hφ_deriv τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ hφ_deriv τ ⟨hτ.1.le, hτ.2.le⟩)
  have hφ10 : φ 1 - φ 0 = 0 := by
    simp [φ, one_smul, zero_smul, add_sub_cancel, hρ_fr z hz, hρ_fr r₀ hr₀]
  rw [hφ10, sub_zero, div_one] at hslope
  have hgrad_err : |⟪∇ ρ (r₀ + ξ • (z - r₀)) - ∇ ρ r₀, z - r₀⟫_ℝ| ≤
      (γ_0 / 2) * ‖z - r₀‖ := by
    have hlip := hgrad_lip _ (hseg_cb ξ ⟨hξ.1.le, hξ.2.le⟩)
    have hξ_norm : ‖r₀ + ξ • (z - r₀) - r₀‖ ≤ δ_L := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hξ.1.le]
      calc ξ * ‖z - r₀‖ ≤ 1 * δ_L := mul_le_mul hξ.2.le hz_r₀ (norm_nonneg _) zero_le_one
        _ = δ_L := one_mul _
    have hMδ : M_ρ * δ_L ≤ γ_0 / 2 := by
      have hδ2 : δ_L ≤ γ_0 / (2 * M_ρ) := min_le_right _ _
      calc M_ρ * δ_L ≤ M_ρ * (γ_0 / (2 * M_ρ)) := mul_le_mul_of_nonneg_left hδ2 hM_ρ.le
        _ = γ_0 / 2 := by field_simp [hM_ρ.ne']
    calc |⟪∇ ρ (r₀ + ξ • (z - r₀)) - ∇ ρ r₀, z - r₀⟫_ℝ|
        ≤ ‖∇ ρ (r₀ + ξ • (z - r₀)) - ∇ ρ r₀‖ * ‖z - r₀‖ := abs_real_inner_le_norm _ _
      _ ≤ (M_ρ * ‖r₀ + ξ • (z - r₀) - r₀‖) * ‖z - r₀‖ :=
          mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
      _ ≤ (M_ρ * δ_L) * ‖z - r₀‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hξ_norm hM_ρ.le) (norm_nonneg _)
      _ ≤ (γ_0 / 2) * ‖z - r₀‖ := mul_le_mul_of_nonneg_right hMδ (norm_nonneg _)
  have h0_eq : ⟪∇ ρ r₀, z - r₀⟫_ℝ = -(⟪∇ ρ (r₀ + ξ • (z - r₀)) - ∇ ρ r₀, z - r₀⟫_ℝ) := by
    rw [inner_sub_left]; linarith only [hslope]
  have hbase_le : |⟪∇ ρ r₀, z - r₀⟫_ℝ| ≤ (γ_0 / 2) * ‖z - r₀‖ := by
    rw [h0_eq, abs_neg]; exact hgrad_err
  have hsplit_in : ⟪∇ ρ r₀, z - r₀⟫_ℝ =
      ⟪∇ ρ r₀, z_perp⟫_ℝ + (s_z - r_n) * ⟪∇ ρ r₀, e⟫_ℝ := by
    rw [hz_split, inner_add_right, real_inner_smul_right]
  have hperp_in : |⟪∇ ρ r₀, z_perp⟫_ℝ| ≤ g_max * ‖z_perp‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hgrad_r₀ (norm_nonneg _))
  have htri_norm : ‖z - r₀‖ ≤ ‖z_perp‖ + |s_z - r_n| := by
    rw [hz_split]
    have h := norm_add_le z_perp ((s_z - r_n) • e)
    rwa [norm_smul, he_norm, mul_one, Real.norm_eq_abs] at h
  have hs_abs : γ_0 * |s_z - r_n| ≤ |(s_z - r_n) * ⟪∇ ρ r₀, e⟫_ℝ| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hγ_r₀ (abs_nonneg _)
  have htr : |(s_z - r_n) * ⟪∇ ρ r₀, e⟫_ℝ| ≤ |⟪∇ ρ r₀, z - r₀⟫_ℝ| + |⟪∇ ρ r₀, z_perp⟫_ℝ| := by
    have heq : (s_z - r_n) * ⟪∇ ρ r₀, e⟫_ℝ = ⟪∇ ρ r₀, z - r₀⟫_ℝ - ⟪∇ ρ r₀, z_perp⟫_ℝ := by
      linarith only [hsplit_in]
    rw [heq]; exact abs_sub _ _
  have hmul_tri : (γ_0 / 2) * ‖z - r₀‖ ≤ (γ_0 / 2) * (‖z_perp‖ + |s_z - r_n|) :=
    mul_le_mul_of_nonneg_left htri_norm (by positivity)
  have hs_bd : (γ_0 / 2) * |s_z - r_n| ≤ (g_max + γ_0 / 2) * ‖z_perp‖ := by
    linarith only [hs_abs, htr, hbase_le, hperp_in, hmul_tri]
  have hs_div : |s_z - r_n| ≤ (2 * g_max / γ_0 + 1) * ‖z_perp‖ := by
    have h1 := mul_le_mul_of_nonneg_left hs_bd (show 0 ≤ 2 / γ_0 by positivity)
    have hl : 2 / γ_0 * (γ_0 / 2 * |s_z - r_n|) = |s_z - r_n| := by field_simp [hγ_0.ne']
    have hr : 2 / γ_0 * ((g_max + γ_0 / 2) * ‖z_perp‖) =
        (2 * g_max / γ_0 + 1) * ‖z_perp‖ := by field_simp [hγ_0.ne']
    linarith only [h1, hl, hr]
  have hsum : ‖z_perp‖ + (2 * g_max / γ_0 + 1) * ‖z_perp‖ = (2 * g_max / γ_0 + 2) * ‖z_perp‖ := by
    ring
  linarith only [htri_norm, hs_div, hsum]

/-- Near a boundary point `r₀ ∈ frontier Ω` with `ut r₀ ≤ M ≤ t_max²`, Glaeser's bound and
3rd-order Taylor expansion yield `ut z ≤ 2 * M + A_p * ‖z - r₀‖²` for `‖z - r₀‖ ≤ δ_L`. -/
theorem near_frontier_quad_upper {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    (hWo : IsOpen W) (hclW : closure Ω ⊆ W)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ3 : ContDiffOn ℝ 3 ρ W)
    {r_W M_ρ g_min M_all δ_L M : ℝ}
    (hr_W : 0 < r_W) (hM_ρ : 1 ≤ M_ρ) (hg_min : 0 < g_min) (hM_all : 1 ≤ M_all)
    (hM_nn : 0 ≤ M)
    (hmem : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) (hρ_fr : ∀ z ∈ frontier Ω, ρ z = 0)
    (hDm_ρ : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M_ρ)
    {ut phit : EuclideanSpace ℝ (Fin n) → ℝ}
    (hut_nn : ∀ z ∈ frontier Ω, 0 ≤ ut z)
    (hphit_c : ContinuousOn phit (closure Ω)) (hphit_cd : ContDiffOn ℝ 3 phit Ω)
    (hphit_bd : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m phit x‖ ≤ M_all)
    (hut_eq : Set.EqOn ut phit (frontier Ω))
    {r₀ : EuclideanSpace ℝ (Fin n)} (hr₀ : r₀ ∈ frontier Ω)
    (hcbW : closedBall r₀ r_W ⊆ W)
    (hgrad_lip : ∀ x ∈ closedBall r₀ r_W, ‖∇ ρ x - ∇ ρ r₀‖ ≤ M_ρ * ‖x - r₀‖)
    (hgr₀_min : g_min ≤ ‖∇ ρ r₀‖)
    (hut_r₀ : ut r₀ ≤ M)
    (hM_le : M ≤ (min (r_W / 4) (g_min / (4 * M_ρ))) ^ 2)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω) (hz_r₀ : ‖z - r₀‖ ≤ δ_L) :
    let t_max := min (r_W / 4) (g_min / (4 * M_ρ))
    let M_H0 := M_all + (M_all / g_min) * M_ρ
    let C₃_0 := M_H0 / 6
    let C_gl := 1 + (1 / 2) * M_H0 + (3 * M_H0 * M_ρ / g_min + 8 * C₃_0) * t_max
    ut z ≤ 2 * M + (C_gl ^ 2 / 4 + (1 / 2) * M_H0 + C₃_0 * δ_L) * ‖z - r₀‖ ^ 2 := by
  intro t_max M_H0 C₃_0 C_gl
  have hM_ρ_pos : 0 < M_ρ := by linarith
  have hM_all_pos : 0 < M_all := by linarith
  have hM_H0 : 0 < M_H0 := by positivity
  have hC₃_0 : 0 < C₃_0 := by positivity
  have hρ2 : ContDiffOn ℝ 2 ρ W := hρ3.of_le (by norm_num)
  have hr₀_cl : r₀ ∈ closure Ω := frontier_subset_closure hr₀
  have hz_cl : z ∈ closure Ω := frontier_subset_closure hz
  have hgr₀_pos : 0 < ‖∇ ρ r₀‖ := hg_min.trans_le hgr₀_min
  obtain ⟨G_φ, H_φ, hGφ_bd, hHφ_bd, hHφ_sym, -, htay_φ⟩ :=
    exists_taylor3_at_closure hΩ.isOpen hΩ.convex hΩ.nonempty hphit_c hphit_cd hM_all_pos.le
      hphit_bd hr₀_cl
  obtain ⟨hHρ_bd, hHρ_sym, htay_ρ⟩ :=
    taylor3_defining_at_closure hΩ hWo hclW hρ3 hM_ρ_pos.le hDm_ρ hr₀_cl
  let νr : EuclideanSpace ℝ (Fin n) := ‖∇ ρ r₀‖⁻¹ • ∇ ρ r₀
  have hνr_norm : ‖νr‖ = 1 := by
    simp only [νr, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgr₀_pos.le)]
    exact inv_mul_cancel₀ hgr₀_pos.ne'
  have hgr_νr : ⟪∇ ρ r₀, νr⟫_ℝ = ‖∇ ρ r₀‖ := by
    simp only [νr, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hgr₀_pos.ne']
  let μ : ℝ := G_φ νr / ‖∇ ρ r₀‖
  have hμ_abs : |μ| ≤ M_all / g_min := by
    have h1 : |G_φ νr| ≤ M_all := by
      calc |G_φ νr| = ‖G_φ νr‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖G_φ‖ * ‖νr‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖G_φ‖ := by rw [hνr_norm, mul_one]
        _ ≤ M_all := hGφ_bd
    rw [abs_div, abs_of_pos hgr₀_pos]
    exact (div_le_div_of_nonneg_right h1 hgr₀_pos.le).trans
      (div_le_div_of_nonneg_left hM_all_pos.le hg_min hgr₀_min)
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ phit x - μ * ρ x
  let G₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := G_φ - μ • innerSL ℝ (∇ ρ r₀)
  let H₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    H_φ - μ • fderiv ℝ (fderiv ℝ ρ) r₀
  have hψ_fr : ∀ w ∈ frontier Ω, ψ w = ut w := fun w hw ↦ by
    simp only [ψ, hρ_fr w hw, mul_zero, sub_zero, hut_eq hw]
  have hψ_nn : ∀ w ∈ frontier Ω, 0 ≤ ψ w := fun w hw ↦ (hψ_fr w hw).symm ▸ hut_nn w hw
  have hψ_r₀ : ψ r₀ ≤ M := (hψ_fr r₀ hr₀).symm ▸ hut_r₀
  have hG₀_norm : G₀ νr = 0 := by
    simp only [G₀, sub_apply, smul_apply, innerSL_apply_apply, hgr_νr, smul_eq_mul, μ]
    field_simp [hgr₀_pos.ne']; ring
  have hH₀_bd : ‖H₀‖ ≤ M_H0 := by
    calc ‖H₀‖ ≤ ‖H_φ‖ + ‖μ • fderiv ℝ (fderiv ℝ ρ) r₀‖ := norm_sub_le _ _
      _ = ‖H_φ‖ + |μ| * ‖fderiv ℝ (fderiv ℝ ρ) r₀‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ M_all + (M_all / g_min) * M_ρ :=
          add_le_add hHφ_bd (mul_le_mul hμ_abs hHρ_bd (norm_nonneg _) (by positivity))
  have hH₀_sym : ∀ u w, H₀ u w = H₀ w u := fun u w ↦ by
    simp only [H₀, sub_apply, smul_apply, smul_eq_mul, hHφ_sym u w, hHρ_sym u w]
  have htay_ψ : ∀ x ∈ closure Ω,
      |ψ x - (ψ r₀ + G₀ (x - r₀) + (1 / 2) * H₀ (x - r₀) (x - r₀))| ≤
        C₃_0 * ‖x - r₀‖ ^ 3 := fun x hx ↦ by
    have h1 := htay_φ x hx
    have h2 := htay_ρ x hx
    have hdiff : ψ x - (ψ r₀ + G₀ (x - r₀) + (1 / 2) * H₀ (x - r₀) (x - r₀)) =
        (phit x - (phit r₀ + G_φ (x - r₀) + (1 / 2) * H_φ (x - r₀) (x - r₀))) -
        μ * (ρ x - (ρ r₀ + ⟪∇ ρ r₀, x - r₀⟫_ℝ +
          (1 / 2) * fderiv ℝ (fderiv ℝ ρ) r₀ (x - r₀) (x - r₀))) := by
      simp only [ψ, G₀, H₀, sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
    rw [hdiff]
    calc |phit x - (phit r₀ + G_φ (x - r₀) + (1 / 2) * H_φ (x - r₀) (x - r₀)) -
            μ * (ρ x - (ρ r₀ + ⟪∇ ρ r₀, x - r₀⟫_ℝ +
              (1 / 2) * fderiv ℝ (fderiv ℝ ρ) r₀ (x - r₀) (x - r₀)))|
        ≤ |phit x - (phit r₀ + G_φ (x - r₀) + (1 / 2) * H_φ (x - r₀) (x - r₀))| +
          |μ * (ρ x - (ρ r₀ + ⟪∇ ρ r₀, x - r₀⟫_ℝ +
            (1 / 2) * fderiv ℝ (fderiv ℝ ρ) r₀ (x - r₀) (x - r₀)))| := abs_sub _ _
      _ = |phit x - (phit r₀ + G_φ (x - r₀) + (1 / 2) * H_φ (x - r₀) (x - r₀))| +
          |μ| * |ρ x - (ρ r₀ + ⟪∇ ρ r₀, x - r₀⟫_ℝ +
            (1 / 2) * fderiv ℝ (fderiv ℝ ρ) r₀ (x - r₀) (x - r₀))| := by rw [abs_mul]
      _ ≤ (M_all / 6) * ‖x - r₀‖ ^ 3 + (M_all / g_min) * ((M_ρ / 6) * ‖x - r₀‖ ^ 3) :=
          add_le_add h1 (mul_le_mul hμ_abs h2 (abs_nonneg _) (by positivity))
      _ = C₃_0 * ‖x - r₀‖ ^ 3 := by simp only [C₃_0, M_H0]; ring
  have hG₀z_bd : |G₀ (z - r₀)| ≤ C_gl * Real.sqrt M * ‖z - r₀‖ := by
    let w_tan : EuclideanSpace ℝ (Fin n) := (z - r₀) - ⟪z - r₀, νr⟫_ℝ • νr
    have hνr2 : ⟪νr, νr⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hνr_norm]; ring
    have hw_perp : ⟪w_tan, νr⟫_ℝ = 0 := by
      simp only [w_tan, inner_sub_left, real_inner_smul_left, hνr2, mul_one, sub_self]
    have hw_norm : ‖w_tan‖ ≤ ‖z - r₀‖ := by
      have hsq : ‖w_tan‖ ^ 2 = ‖z - r₀‖ ^ 2 - ⟪z - r₀, νr⟫_ℝ ^ 2 := by
        change ‖(z - r₀) - ⟪z - r₀, νr⟫_ℝ • νr‖ ^ 2 = _
        generalize z - r₀ = u
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
          real_inner_smul_right, hνr2, real_inner_comm νr u]
        rw [real_inner_self_eq_norm_sq]; ring
      have hle : ‖w_tan‖ ^ 2 ≤ ‖z - r₀‖ ^ 2 := by linarith only [hsq, sq_nonneg ⟪z - r₀, νr⟫_ℝ]
      nlinarith only [hle, norm_nonneg w_tan, norm_nonneg (z - r₀)]
    have hG₀_eq : G₀ (z - r₀) = G₀ w_tan := by
      have hdec : z - r₀ = w_tan + ⟪z - r₀, νr⟫_ℝ • νr := by simp only [w_tan]; abel
      rw [hdec, map_add, map_smul, hG₀_norm, smul_zero, add_zero]
    rw [hG₀_eq]
    by_cases hw0 : w_tan = 0
    · rw [hw0, map_zero, abs_zero]
      have hC_gl_nn : 0 ≤ C_gl := by positivity
      positivity
    · let v : EuclideanSpace ℝ (Fin n) := ‖w_tan‖⁻¹ • w_tan
      have hw_pos : 0 < ‖w_tan‖ := norm_pos_iff.mpr hw0
      have hv_norm : ‖v‖ = 1 := by
        simp only [v, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le)]
        exact inv_mul_cancel₀ hw_pos.ne'
      have hv_perp : ⟪v, νr⟫_ℝ = 0 := by
        simp only [v, real_inner_smul_left, hw_perp, mul_zero]
      have hgl := glaeser_sqrt_bound hΩ.isOpen hWo hρ2 hmem hρ_fr hr₀ hr_W hM_ρ hg_min
        hcbW hgrad_lip hgr₀_min hψ_nn hM_nn hψ_r₀ hM_H0.le hC₃_0.le hH₀_bd hH₀_sym hG₀_norm
        htay_ψ hv_norm hv_perp hM_le
      have hw_eq : w_tan = ‖w_tan‖ • v := by
        simp only [v, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
      rw [hw_eq, map_smul, smul_eq_mul, abs_mul, abs_of_pos hw_pos, mul_comm]
      have hC_gl_nn : 0 ≤ C_gl := by positivity
      calc |G₀ v| * ‖w_tan‖ ≤ (C_gl * Real.sqrt M) * ‖z - r₀‖ :=
            mul_le_mul hgl hw_norm hw_pos.le (by positivity)
        _ = C_gl * Real.sqrt M * ‖z - r₀‖ := by ring
  have hamgm : C_gl * Real.sqrt M * ‖z - r₀‖ ≤ M + (C_gl ^ 2 / 4) * ‖z - r₀‖ ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt M - (C_gl / 2) * ‖z - r₀‖) ^ 2 := sq_nonneg _
    have hsm : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM_nn
    nlinarith only [hsq, hsm]
  have hH₀z : |H₀ (z - r₀) (z - r₀)| ≤ M_H0 * ‖z - r₀‖ ^ 2 := by
    calc |H₀ (z - r₀) (z - r₀)| = ‖H₀ (z - r₀) (z - r₀)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖H₀ (z - r₀)‖ * ‖z - r₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖H₀‖ * ‖z - r₀‖) * ‖z - r₀‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (M_H0 * ‖z - r₀‖) * ‖z - r₀‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hH₀_bd (norm_nonneg _)) (norm_nonneg _)
      _ = M_H0 * ‖z - r₀‖ ^ 2 := by ring
  have hcub : C₃_0 * ‖z - r₀‖ ^ 3 ≤ (C₃_0 * δ_L) * ‖z - r₀‖ ^ 2 := by
    have hpow : ‖z - r₀‖ ^ 3 = ‖z - r₀‖ * ‖z - r₀‖ ^ 2 := by ring
    rw [hpow]
    have := mul_le_mul_of_nonneg_left hz_r₀ hC₃_0.le
    have := mul_le_mul_of_nonneg_right this (sq_nonneg ‖z - r₀‖)
    linarith only [this]
  rw [← hψ_fr z hz]
  have ht := (abs_le.mp (htay_ψ z hz_cl)).2
  have hG := (abs_le.mp hG₀z_bd).2
  have hH := (abs_le.mp hH₀z).2
  have hAp : (C_gl ^ 2 / 4) * ‖z - r₀‖ ^ 2 + (1 / 2) * (M_H0 * ‖z - r₀‖ ^ 2) +
      (C₃_0 * δ_L) * ‖z - r₀‖ ^ 2 =
      (C_gl ^ 2 / 4 + (1 / 2) * M_H0 + C₃_0 * δ_L) * ‖z - r₀‖ ^ 2 := by ring
  linarith only [ht, hψ_r₀, hG, hamgm, hH, hcub, hAp]

/-- Uniform two-point boundary separation lower bound when `‖p - q‖ ≥ d₀ > 0`. -/
theorem twoPoint_chord_separation_large {n : ℕ} (hn : 2 ≤ n)
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    (hWo : IsOpen W) (hclW : closure Ω ⊆ W)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ3 : ContDiffOn ℝ 3 ρ W)
    {c_ρ C_ρ g_min g_max r_W M_ρ : ℝ}
    (hc_ρ : 0 < c_ρ) (hC_ρ : 0 < C_ρ) (hg_min : 0 < g_min) (hg_max : 0 < g_max)
    (hr_W : 0 < r_W) (hM_ρ : 1 ≤ M_ρ)
    (hmem : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hρ_fr : ∀ z ∈ frontier Ω, ρ z = 0)
    (hρ_low : ∀ x ∈ W, ∀ v, c_ρ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hρ_up : ∀ x ∈ closure Ω, ‖fderiv ℝ (∇ ρ) x‖ ≤ C_ρ)
    (hρ_sep : ∀ x₀ ∈ closure Ω, ∀ x ∈ closure Ω,
      ρ x₀ + ⟪∇ ρ x₀, x - x₀⟫_ℝ + (c_ρ / 2) * ‖x - x₀‖ ^ 2 ≤ ρ x)
    (hgrad_bd : ∀ z ∈ frontier Ω, g_min ≤ ‖∇ ρ z‖ ∧ ‖∇ ρ z‖ ≤ g_max)
    (hcbW : ∀ z ∈ closure Ω, closedBall z r_W ⊆ W)
    (hnbhd : ∀ z ∈ closure Ω, ∀ x ∈ closedBall z r_W,
      (∀ m ≤ 3, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M_ρ) ∧
      ‖∇ ρ x‖ ≤ M_ρ ∧ ‖fderiv ℝ (∇ ρ) x‖ ≤ M_ρ ∧
      ‖∇ ρ x - ∇ ρ z‖ ≤ M_ρ * ‖x - z‖)
    {lam M_all d₀ : ℝ} (hlam : 0 < lam) (hM_all : 1 ≤ M_all) (hd₀ : 0 < d₀) :
    ∃ c_L > 0, ∀ {ut phit : EuclideanSpace ℝ (Fin n) → ℝ},
      ContinuousOn ut (closure Ω) → ContDiffOn ℝ 2 ut Ω → ConvexOn ℝ Ω ut →
      (∀ x ∈ Ω, lam ≤ mongeAmpereDet ut x) →
      (∀ x ∈ closure Ω, 0 ≤ ut x) →
      ContinuousOn phit (closure Ω) → ContDiffOn ℝ 3 phit Ω →
      (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m phit x‖ ≤ M_all) →
      Set.EqOn ut phit (frontier Ω) →
      ∀ {p q : EuclideanSpace ℝ (Fin n)},
        p ∈ frontier Ω → q ∈ frontier Ω → d₀ ≤ ‖p - q‖ →
        c_L ≤ max (ut p) (ut q) := by
  have hM_ρ_pos : 0 < M_ρ := by linarith
  have hM_all_pos : 0 < M_all := by linarith
  have hρ2 : ContDiffOn ℝ 2 ρ W := hρ3.of_le (by norm_num)
  let c_s : ℝ := Real.sqrt (c_ρ / (4 * C_ρ))
  have hc_s : 0 < c_s := Real.sqrt_pos.mpr (by positivity)
  let γ_0 : ℝ := (c_ρ * c_s / 2) * d₀
  have hγ_0 : 0 < γ_0 := by positivity
  let t_max : ℝ := min (r_W / 4) (g_min / (4 * M_ρ))
  have ht_max : 0 < t_max := lt_min (by positivity) (by positivity)
  let δ_L : ℝ := min (r_W / 2) (γ_0 / (2 * M_ρ))
  have hδ_L : 0 < δ_L := lt_min (by positivity) (by positivity)
  let C_lip : ℝ := 2 * g_max / γ_0 + 2
  let M_H0 : ℝ := M_all + (M_all / g_min) * M_ρ
  let C₃_0 : ℝ := M_H0 / 6
  let C_gl : ℝ := 1 + (1 / 2) * M_H0 + (3 * M_H0 * M_ρ / g_min + 8 * C₃_0) * t_max
  let A_p : ℝ := C_gl ^ 2 / 4 + (1 / 2) * M_H0 + C₃_0 * δ_L
  have hA_p : 0 < A_p := by positivity
  let A_near : ℝ := A_p * C_lip ^ 2
  have hA_near : 0 < A_near := by positivity
  let r_away : ℝ := min (δ_L / 2)
    (min ((c_ρ / (8 * M_ρ)) * δ_L ^ 2) ((c_ρ / (2 * g_max)) * δ_L ^ 2))
  have hr_away : 0 < r_away := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let A : ℝ := max A_near (M_all / r_away ^ 2)
  have hA_pos : 0 < A := lt_of_lt_of_le hA_near (le_max_left _ _)
  let D_bar : ℝ := (C_ρ + 2 * A) * C_ρ * (C_ρ + 2 * A) ^ (n - 2) + 1
  have hD_bar : 0 < D_bar := by positivity
  let η : ℝ := min 1 (lam / D_bar)
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  let c_L : ℝ := min (t_max ^ 2) (η * (c_ρ / 16) * d₀ ^ 2)
  have hc_L : 0 < c_L := lt_min (by positivity) (by positivity)
  refine ⟨c_L, hc_L, ?_⟩
  intro ut phit hut_c hut_cd hut_conv hut_det hut_nn hphit_c hphit_cd hphit_bd hut_eq p q hp hq hd
  let M : ℝ := max (ut p) (ut q)
  have hM_nn : 0 ≤ M := (hut_nn p (frontier_subset_closure hp)).trans (le_max_left _ _)
  by_cases hM_big : t_max ^ 2 ≤ M
  · exact (min_le_left _ _).trans hM_big
  push Not at hM_big
  have hpq : p ≠ q := fun h ↦ by
    rw [h, sub_self, norm_zero] at hd; linarith only [hd₀, hd]
  let d : ℝ := ‖p - q‖
  let e : EuclideanSpace ℝ (Fin n) := d⁻¹ • (q - p)
  have hd_pos : 0 < d := hd₀.trans_le hd
  obtain ⟨m₀, p_n, q_n, hm₀_Ω, he_norm, hp_diff, hq_diff, -, -, -, hρm₀_le, -, -, -, -,
      hgrad_p, hgrad_q, hchord⟩ :=
    chord_minimizer_geometry hΩ hWo hclW hρ2 hc_ρ hC_ρ hmem hρ_fr hρ_up hρ_sep hp hq hpq
  change ⟪∇ ρ p, e⟫_ℝ ≤ -(c_ρ * c_s / 2) * d at hgrad_p
  change (c_ρ * c_s / 2) * d ≤ ⟪∇ ρ q, e⟫_ℝ at hgrad_q
  obtain ⟨ν, hν_norm, hνe⟩ := exists_unit_perp_of_two_le hn he_norm
  have he2 : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm]; ring
  let z_perp : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ (z - m₀) - ⟪e, z - m₀⟫_ℝ • e
  have hz_perp_sq : ∀ z, ‖z_perp z‖ ^ 2 = ‖z - m₀‖ ^ 2 - ⟪e, z - m₀⟫_ℝ ^ 2 := fun z ↦ by
    change ‖(z - m₀) - ⟪e, z - m₀⟫_ℝ • e‖ ^ 2 = _
    generalize z - m₀ = u
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, he2, real_inner_comm u e]
    rw [real_inner_self_eq_norm_sq]
    ring
  have hDm_ρ : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M_ρ := fun m hm x hx ↦
    (hnbhd x (subset_closure hx) x (Metric.mem_closedBall_self hr_W.le)).1 m hm
  have hcl_conv : Convex ℝ (closure Ω) := hΩ.convex.closure
  have hρ_lip_cl : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |ρ x - ρ y| ≤ M_ρ * ‖x - y‖ := by
    intro x hx y hy
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := ρ)
      (fun w hw ↦ (hρ3.contDiffAt (hWo.mem_nhds (hclW hw))).differentiableAt (by norm_num))
      (fun w hw ↦ by
        rw [← norm_iteratedFDeriv_one]
        exact (hnbhd w hw w (Metric.mem_closedBall_self hr_W.le)).1 1 (by norm_num))
      hcl_conv hy hx
    simpa only [Real.norm_eq_abs] using h
  -- Boundary domination on all of `frontier Ω`.
  have hfr_dom : ∀ z ∈ frontier Ω,
      ut z ≤ 2 * M + A * (‖z - m₀‖ ^ 2 - ⟪ν, z - m₀⟫_ℝ ^ 2 - ⟪e, z - m₀⟫_ℝ ^ 2) +
        A * ⟪ν, z - m₀⟫_ℝ ^ 2 := by
    intro z hz
    have hsimp : 2 * M + A * (‖z - m₀‖ ^ 2 - ⟪ν, z - m₀⟫_ℝ ^ 2 - ⟪e, z - m₀⟫_ℝ ^ 2) +
        A * ⟪ν, z - m₀⟫_ℝ ^ 2 = 2 * M + A * ‖z_perp z‖ ^ 2 := by
      rw [hz_perp_sq z]; ring
    rw [hsimp]
    by_cases hzp : ‖z - p‖ ≤ δ_L
    · have hγp : γ_0 ≤ |⟪∇ ρ p, e⟫_ℝ| := by
        have h1 : ⟪∇ ρ p, e⟫_ℝ ≤ -γ_0 := by
          have hγ0 : γ_0 = (c_ρ * c_s / 2) * d₀ := rfl
          have : (c_ρ * c_s / 2) * d₀ ≤ (c_ρ * c_s / 2) * d :=
            mul_le_mul_of_nonneg_left hd (by positivity)
          linarith only [hgrad_p, this, hγ0]
        rw [abs_of_neg (by linarith only [h1, hγ_0])]; linarith only [h1]
      have hlip_p := near_frontier_norm_le_perp hWo hρ2 hρ_fr hr_W hM_ρ_pos hg_max hγ_0
        he_norm hp hp_diff (hcbW p (frontier_subset_closure hp)) (hgrad_bd p hp).2
        (fun x hx ↦ (hnbhd p (frontier_subset_closure hp) x hx).2.2.2) hγp hz hzp
      have hqd_p := near_frontier_quad_upper hΩ hWo hclW hρ3 hr_W hM_ρ hg_min hM_all hM_nn
        hmem hρ_fr hDm_ρ (fun w hw ↦ hut_nn w (frontier_subset_closure hw)) hphit_c hphit_cd
        hphit_bd hut_eq hp (hcbW p (frontier_subset_closure hp))
        (fun x hx ↦ (hnbhd p (frontier_subset_closure hp) x hx).2.2.2)
        (hgrad_bd p hp).1 (le_max_left _ _) hM_big.le hz hzp
      change ut z ≤ 2 * M + A_p * ‖z - p‖ ^ 2 at hqd_p
      have hsq : ‖z - p‖ ^ 2 ≤ C_lip ^ 2 * ‖z_perp z‖ ^ 2 := by
        have h := pow_le_pow_left₀ (norm_nonneg _) hlip_p 2
        rwa [mul_pow] at h
      have hA1 : A_p * ‖z - p‖ ^ 2 ≤ A_near * ‖z_perp z‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hsq hA_p.le
        have heq : A_p * (C_lip ^ 2 * ‖z_perp z‖ ^ 2) = A_near * ‖z_perp z‖ ^ 2 := by
          simp only [A_near]; ring
        linarith only [this, heq]
      have hA2 : A_near * ‖z_perp z‖ ^ 2 ≤ A * ‖z_perp z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      linarith only [hqd_p, hA1, hA2]
    · by_cases hzq : ‖z - q‖ ≤ δ_L
      · have hγq : γ_0 ≤ |⟪∇ ρ q, e⟫_ℝ| := by
          have h1 : γ_0 ≤ ⟪∇ ρ q, e⟫_ℝ := by
            have hγ0 : γ_0 = (c_ρ * c_s / 2) * d₀ := rfl
            have : (c_ρ * c_s / 2) * d₀ ≤ (c_ρ * c_s / 2) * d :=
              mul_le_mul_of_nonneg_left hd (by positivity)
            linarith only [hgrad_q, this, hγ0]
          rw [abs_of_pos (hγ_0.trans_le h1)]; exact h1
        have hlip_q := near_frontier_norm_le_perp hWo hρ2 hρ_fr hr_W hM_ρ_pos hg_max hγ_0
          he_norm hq hq_diff (hcbW q (frontier_subset_closure hq)) (hgrad_bd q hq).2
          (fun x hx ↦ (hnbhd q (frontier_subset_closure hq) x hx).2.2.2) hγq hz hzq
        have hqd_q := near_frontier_quad_upper hΩ hWo hclW hρ3 hr_W hM_ρ hg_min hM_all hM_nn
          hmem hρ_fr hDm_ρ (fun w hw ↦ hut_nn w (frontier_subset_closure hw)) hphit_c hphit_cd
          hphit_bd hut_eq hq (hcbW q (frontier_subset_closure hq))
          (fun x hx ↦ (hnbhd q (frontier_subset_closure hq) x hx).2.2.2)
          (hgrad_bd q hq).1 (le_max_right _ _) hM_big.le hz hzq
        change ut z ≤ 2 * M + A_p * ‖z - q‖ ^ 2 at hqd_q
        have hsq : ‖z - q‖ ^ 2 ≤ C_lip ^ 2 * ‖z_perp z‖ ^ 2 := by
          have h := pow_le_pow_left₀ (norm_nonneg _) hlip_q 2
          rwa [mul_pow] at h
        have hA1 : A_p * ‖z - q‖ ^ 2 ≤ A_near * ‖z_perp z‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_left hsq hA_p.le
          have heq : A_p * (C_lip ^ 2 * ‖z_perp z‖ ^ 2) = A_near * ‖z_perp z‖ ^ 2 := by
            simp only [A_near]; ring
          linarith only [this, heq]
        have hA2 : A_near * ‖z_perp z‖ ^ 2 ≤ A * ‖z_perp z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        linarith only [hqd_q, hA1, hA2]
      · push Not at hzp hzq
        have hz_cl : z ∈ closure Ω := frontier_subset_closure hz
        let s_z : ℝ := ⟪e, z - m₀⟫_ℝ
        have hzp_sp : z - p = z_perp z + (s_z - p_n) • e := by
          have h1 : z - p = (z - m₀) - (p - m₀) := by abel
          rw [h1, hp_diff, sub_smul]; simp only [z_perp, s_z]; abel
        have hzq_sp : z - q = z_perp z + (s_z - q_n) • e := by
          have h1 : z - q = (z - m₀) - (q - m₀) := by abel
          rw [h1, hq_diff, sub_smul]; simp only [z_perp, s_z]; abel
        have hr_le : r_away ≤ ‖z_perp z‖ := by
          by_cases h_hi : q_n < s_z
          · have hsep := hρ_sep q (frontier_subset_closure hq) z hz_cl
            rw [hρ_fr q hq, hρ_fr z hz, zero_add] at hsep
            have hinner : ⟪∇ ρ q, z - q⟫_ℝ =
                ⟪∇ ρ q, z_perp z⟫_ℝ + (s_z - q_n) * ⟪∇ ρ q, e⟫_ℝ := by
              rw [hzq_sp, inner_add_right, real_inner_smul_right]
            rw [hinner] at hsep
            have hgq_nn : 0 ≤ ⟪∇ ρ q, e⟫_ℝ :=
              (show 0 ≤ (c_ρ * c_s / 2) * d by positivity).trans hgrad_q
            have hterm : 0 ≤ (s_z - q_n) * ⟪∇ ρ q, e⟫_ℝ :=
              mul_nonneg (by linarith only [h_hi]) hgq_nn
            have hperp : |⟪∇ ρ q, z_perp z⟫_ℝ| ≤ g_max * ‖z_perp z‖ :=
              (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right (hgrad_bd q hq).2 (norm_nonneg _))
            have hsq : δ_L ^ 2 ≤ ‖z - q‖ ^ 2 := pow_le_pow_left₀ hδ_L.le hzq.le 2
            have h1 : (c_ρ / 2) * δ_L ^ 2 ≤ g_max * ‖z_perp z‖ := by
              have h2 := (abs_le.mp hperp).1
              have h3 : (c_ρ / 2) * δ_L ^ 2 ≤ (c_ρ / 2) * ‖z - q‖ ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
              linarith only [hsep, hterm, h2, h3]
            have h2 : (c_ρ / (2 * g_max)) * δ_L ^ 2 ≤ ‖z_perp z‖ := by
              have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ g_max⁻¹ by positivity)
              have hl : g_max⁻¹ * ((c_ρ / 2) * δ_L ^ 2) = (c_ρ / (2 * g_max)) * δ_L ^ 2 := by
                field_simp [hg_max.ne']
              have hr : g_max⁻¹ * (g_max * ‖z_perp z‖) = ‖z_perp z‖ := by
                field_simp [hg_max.ne']
              linarith only [h3, hl, hr]
            exact ((min_le_right _ _).trans (min_le_right _ _)).trans h2
          · push Not at h_hi
            by_cases h_lo : s_z < p_n
            · have hsep := hρ_sep p (frontier_subset_closure hp) z hz_cl
              rw [hρ_fr p hp, hρ_fr z hz, zero_add] at hsep
              have hinner : ⟪∇ ρ p, z - p⟫_ℝ =
                  ⟪∇ ρ p, z_perp z⟫_ℝ + (s_z - p_n) * ⟪∇ ρ p, e⟫_ℝ := by
                rw [hzp_sp, inner_add_right, real_inner_smul_right]
              rw [hinner] at hsep
              have hgp_np : ⟪∇ ρ p, e⟫_ℝ ≤ 0 := hgrad_p.trans
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hd_pos.le)
              have hterm : 0 ≤ (s_z - p_n) * ⟪∇ ρ p, e⟫_ℝ :=
                mul_nonneg_of_nonpos_of_nonpos (by linarith only [h_lo]) hgp_np
              have hperp : |⟪∇ ρ p, z_perp z⟫_ℝ| ≤ g_max * ‖z_perp z‖ :=
                (abs_real_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_right (hgrad_bd p hp).2 (norm_nonneg _))
              have hsq : δ_L ^ 2 ≤ ‖z - p‖ ^ 2 := pow_le_pow_left₀ hδ_L.le hzp.le 2
              have h1 : (c_ρ / 2) * δ_L ^ 2 ≤ g_max * ‖z_perp z‖ := by
                have h2 := (abs_le.mp hperp).1
                have h3 : (c_ρ / 2) * δ_L ^ 2 ≤ (c_ρ / 2) * ‖z - p‖ ^ 2 :=
                  mul_le_mul_of_nonneg_left hsq (by positivity)
                linarith only [hsep, hterm, h2, h3]
              have h2 : (c_ρ / (2 * g_max)) * δ_L ^ 2 ≤ ‖z_perp z‖ := by
                have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ g_max⁻¹ by positivity)
                have hl : g_max⁻¹ * ((c_ρ / 2) * δ_L ^ 2) = (c_ρ / (2 * g_max)) * δ_L ^ 2 := by
                  field_simp [hg_max.ne']
                have hr : g_max⁻¹ * (g_max * ‖z_perp z‖) = ‖z_perp z‖ := by
                  field_simp [hg_max.ne']
                linarith only [h3, hl, hr]
              exact ((min_le_right _ _).trans (min_le_right _ _)).trans h2
            · push Not at h_lo
              by_cases hsmall : δ_L / 2 ≤ ‖z_perp z‖
              · exact (min_le_left _ _).trans hsmall
              · push Not at hsmall
                have htri_p : ‖z - p‖ ≤ ‖z_perp z‖ + |s_z - p_n| := by
                  rw [hzp_sp]
                  have h := norm_add_le (z_perp z) ((s_z - p_n) • e)
                  rwa [norm_smul, he_norm, mul_one, Real.norm_eq_abs] at h
                have htri_q : ‖z - q‖ ≤ ‖z_perp z‖ + |s_z - q_n| := by
                  rw [hzq_sp]
                  have h := norm_add_le (z_perp z) ((s_z - q_n) • e)
                  rwa [norm_smul, he_norm, mul_one, Real.norm_eq_abs] at h
                rw [abs_of_nonneg (by linarith only [h_lo])] at htri_p
                rw [abs_of_nonpos (by linarith only [h_hi])] at htri_q
                have hsp : δ_L / 2 ≤ s_z - p_n := by linarith only [hzp, htri_p, hsmall]
                have hsq_n : δ_L / 2 ≤ q_n - s_z := by linarith only [hzq, htri_q, hsmall]
                obtain ⟨hy_cl, hρy_le⟩ := hchord s_z ⟨h_lo, h_hi⟩
                have hρy_neg : ρ (m₀ + s_z • e) ≤ -(c_ρ / 8) * δ_L ^ 2 := by
                  have hprod : (δ_L / 2) * (δ_L / 2) ≤ (s_z - p_n) * (q_n - s_z) :=
                    mul_le_mul hsp hsq_n (by positivity) (by linarith only [h_lo])
                  have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ c_ρ / 2 by positivity)
                  have heq : c_ρ / 2 * (δ_L / 2 * (δ_L / 2)) = (c_ρ / 8) * δ_L ^ 2 := by ring
                  linarith only [hρy_le, hmul, heq]
                have hlip := hρ_lip_cl z hz_cl (m₀ + s_z • e) hy_cl
                have hz_sub_y : z - (m₀ + s_z • e) = z_perp z := by simp only [z_perp, s_z]; abel
                rw [hρ_fr z hz, zero_sub, abs_neg, hz_sub_y] at hlip
                have h1 : (c_ρ / 8) * δ_L ^ 2 ≤ M_ρ * ‖z_perp z‖ := by
                  have h2 := (abs_le.mp hlip).1
                  linarith only [hρy_neg, h2]
                have h2 : (c_ρ / (8 * M_ρ)) * δ_L ^ 2 ≤ ‖z_perp z‖ := by
                  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ M_ρ⁻¹ by positivity)
                  have hl : M_ρ⁻¹ * ((c_ρ / 8) * δ_L ^ 2) = (c_ρ / (8 * M_ρ)) * δ_L ^ 2 := by
                    field_simp [hM_ρ_pos.ne']
                  have hr : M_ρ⁻¹ * (M_ρ * ‖z_perp z‖) = ‖z_perp z‖ := by
                    field_simp [hM_ρ_pos.ne']
                  linarith only [h3, hl, hr]
                exact ((min_le_right _ _).trans (min_le_left _ _)).trans h2
        have hut_z_le : ut z ≤ M_all := by
          rw [hut_eq hz]
          exact (abs_le.mp (abs_le_on_closure_of_iteratedFDeriv_zero hphit_c
            (fun x hx ↦ hphit_bd 0 (by norm_num) x hx) hz_cl)).2
        have hsq_r : r_away ^ 2 ≤ ‖z_perp z‖ ^ 2 := pow_le_pow_left₀ hr_away.le hr_le 2
        have hA_r : M_all ≤ A * ‖z_perp z‖ ^ 2 := by
          calc M_all = (M_all / r_away ^ 2) * r_away ^ 2 := by field_simp [hr_away.ne']
            _ ≤ A * ‖z_perp z‖ ^ 2 :=
                mul_le_mul (le_max_right _ _) hsq_r (sq_nonneg _) (by positivity)
        linarith only [hut_z_le, hA_r, hM_nn]
  -- Apply `upper_barrier_rank2_le` with `K = 2 * M`, `B = A`, and `η`.
  have hdet_bar : (η * C_ρ + 2 * A) * (η * C_ρ) * (η * C_ρ + 2 * A) ^ (n - 2) ≤ lam := by
    have hle1 : η * C_ρ + 2 * A ≤ C_ρ + 2 * A := by
      have := mul_le_mul_of_nonneg_right hη_le1 hC_ρ.le
      linarith only [this]
    have hpow : (η * C_ρ + 2 * A) ^ (n - 2) ≤ (C_ρ + 2 * A) ^ (n - 2) :=
      pow_le_pow_left₀ (by positivity) hle1 (n - 2)
    have hη_le2 : η ≤ lam / D_bar := min_le_right _ _
    have h1 : (η * C_ρ + 2 * A) * (η * C_ρ) * (η * C_ρ + 2 * A) ^ (n - 2) ≤
        η * ((C_ρ + 2 * A) * C_ρ * (C_ρ + 2 * A) ^ (n - 2)) := by
      have hmul := mul_le_mul hle1 hpow (by positivity) (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ η * C_ρ by positivity)
      have hl : (η * C_ρ + 2 * A) * (η * C_ρ) * (η * C_ρ + 2 * A) ^ (n - 2) =
          (η * C_ρ) * ((η * C_ρ + 2 * A) * (η * C_ρ + 2 * A) ^ (n - 2)) := by ring
      have hr : (η * C_ρ) * ((C_ρ + 2 * A) * (C_ρ + 2 * A) ^ (n - 2)) =
          η * ((C_ρ + 2 * A) * C_ρ * (C_ρ + 2 * A) ^ (n - 2)) := by ring
      linarith only [hmul2, hl, hr]
    have h2 : η * ((C_ρ + 2 * A) * C_ρ * (C_ρ + 2 * A) ^ (n - 2)) ≤ η * D_bar := by
      refine mul_le_mul_of_nonneg_left ?_ hη_pos.le
      simp only [D_bar]; linarith
    have h3 : η * D_bar ≤ lam := by
      calc η * D_bar ≤ (lam / D_bar) * D_bar := mul_le_mul_of_nonneg_right hη_le2 hD_bar.le
        _ = lam := div_mul_cancel₀ lam hD_bar.ne'
    linarith only [h1, h2, h3]
  have hm₀_le := upper_barrier_rank2_le hn hΩ hWo hclW hρ2 hc_ρ hρ_fr hρ_low hρ_up hρ_sep
    hut_c hut_cd hut_conv hut_det hm₀_Ω hν_norm he_norm hνe hA_pos.le hA_pos.le hη_pos
    hdet_bar hfr_dom
  have hm₀_nn : 0 ≤ ut m₀ := hut_nn m₀ (subset_closure hm₀_Ω)
  have hd_sq : d₀ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hd₀.le hd 2
  have hρ_d0 : ρ m₀ ≤ -(c_ρ / 8) * d₀ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hd_sq (show 0 ≤ c_ρ / 8 by positivity)
    linarith only [hρm₀_le, this]
  have hηρ : η * ρ m₀ ≤ -(η * (c_ρ / 8) * d₀ ^ 2) := by
    have := mul_le_mul_of_nonneg_left hρ_d0 hη_pos.le
    linarith only [this]
  have hM_lb : η * (c_ρ / 16) * d₀ ^ 2 ≤ M := by linarith only [hm₀_nn, hm₀_le, hηρ]
  exact (min_le_right _ _).trans hM_lb

end LargeDistance

end TauCeti.PDE
