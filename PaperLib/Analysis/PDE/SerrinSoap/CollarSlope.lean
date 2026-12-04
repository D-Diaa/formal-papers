module

public import PaperLib.Analysis.PDE.SerrinSoap.BoundaryCollar

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import TauCeti.Analysis.InnerProductSpace.Laplacian.ZerothOrderMaximumPrinciple

/-!
# Boundary Gradient Collinearity, Collar Positivity, and Exterior-Ball / Core Barriers

This module proves the boundary-slope, exterior-ball Lipschitz, and interior-core positivity
estimates used in both Ciraolo–Magnanini–Sakaguchi parallel-surface stability and
Aftalion–Busca–Reichel Serrin stability.

## Main declarations

* `TauCeti.PDE.gradient_eq_inner_smul_of_eq_zero_frontier`
* `TauCeti.PDE.neg_inner_ge_of_abs_ge_of_pos`
* `TauCeti.PDE.collar_lower_bound_of_c2_parallel`
* `TauCeti.PDE.norm_gradient_le_of_nonneg_ball`
* `TauCeti.PDE.exterior_ball_boundary_lipschitz`
* `TauCeti.PDE.collar_exp_core_positivity`
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal Gradient NNReal Pointwise RealInnerProductSpace

namespace TauCeti.PDE

private lemma nonempty_frontier_of_open_bdd_slope {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) :
    (frontier Ω).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hcl : IsClosed Ω := by
    rw [← frontier_subset_iff_isClosed, hempty]
    exact empty_subset Ω
  have huniv : Ω = univ := IsClopen.eq_univ ⟨hcl, hΩ_open⟩ ⟨x₀, hx₀⟩
  rw [huniv] at hΩ_bdd
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hΩ_bdd
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  have hle := hM ((|M| + 1) • e₀) (mem_univ _)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he₀, mul_one] at hle
  have habsM := le_abs_self M
  linarith only [hle, habsM]

/-- If `u` is differentiable at `z ∈ frontier Ω`, vanishes on `frontier Ω`, and `Ω` admits an
outward unit normal `ν` at `z`, then `gradient u z = ⟪gradient u z, ν⟫_ℝ • ν`. -/
theorem gradient_eq_inner_smul_of_eq_zero_frontier {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {z ν : EuclideanSpace ℝ (Fin d)}
    (hu_diff : DifferentiableAt ℝ u z) (hu_zero : ∀ w ∈ frontier Ω, u w = 0)
    (hout : HasOutwardUnitNormalAt Ω ν z) :
    gradient u z = ⟪gradient u z, ν⟫_ℝ • ν := by
  obtain ⟨hin, -⟩ := hasOutwardUnitNormalAt_iff.mp hout
  obtain ⟨-, hν_unit_neg, -, htan⟩ := hasInwardUnitNormalAt_iff.mp hin
  have hν_unit : ‖ν‖ = 1 := by rwa [norm_neg] at hν_unit_neg
  have horth : ∀ τ : EuclideanSpace ℝ (Fin d), ⟪τ, ν⟫_ℝ = 0 → ⟪gradient u z, τ⟫_ℝ = 0 := by
    intro τ hτ
    have hτ_neg : ⟪τ, -ν⟫_ℝ = 0 := by rw [inner_neg_right, hτ, neg_zero]
    obtain ⟨γ, hγ0, hγd, hγev⟩ := htan τ hτ_neg
    have hufd : HasFDerivAt u (InnerProductSpace.toDual ℝ _ (gradient u z)) (γ 0) :=
      hγ0.symm ▸ hasGradientAt_iff_hasFDerivAt.mp hu_diff.hasGradientAt
    have hcomp := (hufd.comp_hasDerivAt (0 : ℝ) hγd).congr_deriv
      InnerProductSpace.toDual_apply_apply
    have hzero_ev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 (0 : ℝ)] (u ∘ γ) := by
      filter_upwards [hγev] with t ht
      exact (hu_zero (γ t) ht).symm
    have h0 := hasDerivAt_const (0 : ℝ) (0 : ℝ)
    exact (hcomp.congr_of_eventuallyEq hzero_ev).unique h0
  let w : EuclideanSpace ℝ (Fin d) := gradient u z - ⟪gradient u z, ν⟫_ℝ • ν
  have hw_orth : ⟪w, ν⟫_ℝ = 0 := by
    dsimp only [w]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_unit, one_pow,
      mul_one, sub_self]
  have hw_sq : ‖w‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    calc ⟪w, w⟫_ℝ = ⟪gradient u z - ⟪gradient u z, ν⟫_ℝ • ν, w⟫_ℝ := rfl
      _ = ⟪gradient u z, w⟫_ℝ - ⟪gradient u z, ν⟫_ℝ * ⟪ν, w⟫_ℝ := by
          rw [inner_sub_left, real_inner_smul_left]
      _ = 0 := by rw [horth w hw_orth, real_inner_comm w ν, hw_orth, mul_zero, sub_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hw_sq))

/-- If `u > 0` in `Ω`, `u z = 0` at `z ∈ frontier Ω` with outward unit normal `ν`, and
`d₀ ≤ |⟪gradient u z, ν⟫_ℝ|`, then `d₀ ≤ -⟪gradient u z, ν⟫_ℝ`. -/
theorem neg_inner_ge_of_abs_ge_of_pos {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {z ν : EuclideanSpace ℝ (Fin d)} {d₀ : ℝ}
    (hu_diff : DifferentiableAt ℝ u z) (hu_pos : ∀ x ∈ Ω, 0 < u x) (huz : u z = 0)
    (hout : HasOutwardUnitNormalAt Ω ν z) (habs : d₀ ≤ |⟪gradient u z, ν⟫_ℝ|) :
    d₀ ≤ -⟪gradient u z, ν⟫_ℝ := by
  obtain ⟨hin, -⟩ := hasOutwardUnitNormalAt_iff.mp hout
  obtain ⟨-, -, ⟨ε_in, hε_in, hray_in⟩, -⟩ := hasInwardUnitNormalAt_iff.mp hin
  have hlin : HasDerivAt (fun t : ℝ ↦ z + t • (-ν)) (-ν) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-ν)).const_add z
  have h0_eq : z + (0 : ℝ) • (-ν) = z := by simp
  have hufd : HasFDerivAt u (InnerProductSpace.toDual ℝ _ (gradient u z))
      (z + (0 : ℝ) • (-ν)) :=
    h0_eq.symm ▸ hasGradientAt_iff_hasFDerivAt.mp hu_diff.hasGradientAt
  have hd_eq : (InnerProductSpace.toDual ℝ _ (gradient u z)) (-ν) = -⟪gradient u z, ν⟫_ℝ := by
    rw [InnerProductSpace.toDual_apply_apply, inner_neg_right]
  have hderiv := (hufd.comp_hasDerivAt (0 : ℝ) hlin).congr_deriv hd_eq
  have hge0 : 0 ≤ -⟪gradient u z, ν⟫_ℝ := by
    refine ge_of_tendsto hderiv.tendsto_slope_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT hε_in] with t ht
    simp only [Function.comp_apply, smul_eq_mul, zero_add, zero_smul, add_zero, huz, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (hu_pos _ (hray_in t ht)).le
  have habs_eq : |⟪gradient u z, ν⟫_ℝ| = -⟪gradient u z, ν⟫_ℝ :=
    abs_of_nonpos (by linarith only [hge0])
  rwa [habs_eq] at habs

/-- **Quantitative `C²` collar lower bound for parallel domains `Ω = G + ball 0 R`.** Under
`R < (1 / 2) * d₀ * M_c2⁻¹`, `-⟪∇u(z), ν(z)⟫ ≥ d₀` on `frontier Ω`, and `‖D²u‖ ≤ M_c2` on
`closure Ω`, every `x ∈ closure Ω` with `infDist x (frontier Ω) ≤ R` satisfies
`(d₀ / 2) * infDist x (frontier Ω) ≤ u x`, and along every inward normal segment `z - s • ν z`
(`z ∈ frontier Ω`, `s ∈ [0, R]`), `-⟪∇u(z - s • ν z), ν z⟫ ≥ d₀ / 2` and for `0 ≤ s₁ ≤ s₂ ≤ R`,
`(d₀ / 2) * (s₂ - s₁) ≤ u (z - s₂ • ν z) - u (z - s₁ • ν z)`. -/
theorem collar_lower_bound_of_c2_parallel {d : ℕ} [NeZero d]
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG_open : IsOpen G) (hG_ne : G.Nonempty)
    (hG_bdd : Bornology.IsBounded G) {R M_c2 d₀ : ℝ}
    (hR : 0 < R) (hMc2 : 0 < M_c2) (_hd₀ : 0 < d₀)
    (hR_small : R < (1 / 2 : ℝ) * d₀ * M_c2⁻¹)
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hν : ∀ z ∈ frontier (G + ball 0 R), HasOutwardUnitNormalAt (G + ball 0 R) (ν z) z)
    (hu_cd : ∀ x ∈ closure (G + ball 0 R), ContDiffAt ℝ 2 u x)
    (hu_c2 : ∀ x ∈ closure (G + ball 0 R),
      |u x| + ‖gradient u x‖ + ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M_c2)
    (hu_zero : ∀ z ∈ frontier (G + ball 0 R), u z = 0)
    (hu_slope : ∀ z ∈ frontier (G + ball 0 R), d₀ ≤ -⟪gradient u z, ν z⟫_ℝ) :
    let Ω : Set (EuclideanSpace ℝ (Fin d)) := G + ball 0 R
    (∀ z ∈ frontier Ω, ∀ s ∈ Icc (0 : ℝ) R,
      d₀ / 2 ≤ -⟪gradient u (z - s • ν z), ν z⟫_ℝ) ∧
    (∀ z ∈ frontier Ω, ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ R →
      (d₀ / 2) * (s₂ - s₁) ≤ u (z - s₂ • ν z) - u (z - s₁ • ν z)) ∧
    (∀ x ∈ closure Ω, infDist x (frontier Ω) ≤ R →
      (d₀ / 2) * infDist x (frontier Ω) ≤ u x) := by
  intro Ω
  have hΩ_open : IsOpen Ω := hG_open.add_right
  have hΩ_bdd : Bornology.IsBounded Ω := hG_bdd.add isBounded_ball
  have hMR : M_c2 * R < d₀ / 2 := by
    have h1 := mul_lt_mul_of_pos_right hR_small hMc2
    rw [mul_assoc, inv_mul_cancel₀ hMc2.ne', mul_one] at h1
    linarith only [h1]
  have hν_unit : ∀ z ∈ frontier Ω, ‖ν z‖ = 1 := fun z hz ↦ by
    have hin := (hasOutwardUnitNormalAt_iff.mp (hν z hz)).1
    have hn := (hasInwardUnitNormalAt_iff.mp hin).2.1
    rwa [norm_neg] at hn
  have hray_cl : ∀ z ∈ frontier Ω, ∀ s ∈ Icc (0 : ℝ) R, z - s • ν z ∈ closure Ω := by
    intro z hz s hs
    have hpar := parallel_frontier_shift_mem_frontier hG_open hG_bdd hR hz (hν z hz)
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · rw [zero_smul, sub_zero]
      exact frontier_subset_closure hz
    · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · exact subset_closure (hpar.2.1 (mem_ball_self hR))
      · apply subset_closure (hpar.2.1 ?_)
        rw [mem_ball, dist_eq_norm]
        have hd : (z - s • ν z) - (z - R • ν z) = (R - s) • ν z := by
          rw [sub_smul]
          abel
        rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hs_lt), hν_unit z hz, mul_one]
        linarith only [hs_pos]
  have hray_slope : ∀ z ∈ frontier Ω, ∀ s ∈ Icc (0 : ℝ) R,
      d₀ / 2 ≤ -⟪gradient u (z - s • ν z), ν z⟫_ℝ := by
    intro z hz s hs
    let φ' : ℝ → ℝ := fun t ↦ -⟪gradient u (z - t • ν z), ν z⟫_ℝ
    have hderiv_φ' : ∀ t ∈ Icc (0 : ℝ) s,
        HasDerivWithinAt φ' (fderiv ℝ (fderiv ℝ u) (z - t • ν z) (ν z) (ν z)) (Icc 0 s) t := by
      intro t ht
      have ht_cl : z - t • ν z ∈ closure Ω := hray_cl z hz t ⟨ht.1, ht.2.trans hs.2⟩
      have hcd_pt : ContDiffAt ℝ 2 u (z - t • ν z) := hu_cd _ ht_cl
      have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ u) (z - t • ν z) :=
        (hcd_pt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
      have hlin : HasDerivAt (fun r : ℝ ↦ z - r • ν z) (-ν z) t := by
        have h1 : HasDerivAt (fun r : ℝ ↦ r • ν z) (ν z) t := by
          simpa using (hasDerivAt_id t).smul_const (ν z)
        simpa [sub_eq_add_neg] using h1.neg.const_add z
      have hcomp_clm := hd_fderiv.hasFDerivAt.comp_hasDerivAt t hlin
      let evL : ((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ) :=
        ContinuousLinearMap.apply ℝ ℝ (-ν z)
      have heval_clm := evL.hasFDerivAt.comp_hasDerivAt t hcomp_clm
      have hsign : (fderiv ℝ (fderiv ℝ u) (z - t • ν z) (-ν z)) (-ν z) =
          fderiv ℝ (fderiv ℝ u) (z - t • ν z) (ν z) (ν z) := by
        simp
      have hev_eq : φ' =ᶠ[𝓝 t] (evL ∘ (fderiv ℝ u ∘ fun r : ℝ ↦ z - r • ν z)) :=
        Eventually.of_forall fun r ↦ by
          dsimp only [φ', evL, Function.comp_apply, ContinuousLinearMap.apply_apply]
          rw [map_neg, inner_gradient_left]
      exact ((heval_clm.congr_of_eventuallyEq hev_eq).congr_deriv hsign).hasDerivWithinAt
    have hbd_φ' : ∀ t ∈ Icc (0 : ℝ) s,
        ‖fderiv ℝ (fderiv ℝ u) (z - t • ν z) (ν z) (ν z)‖ ≤ M_c2 := by
      intro t ht
      have ht_cl : z - t • ν z ∈ closure Ω := hray_cl z hz t ⟨ht.1, ht.2.trans hs.2⟩
      have hc2_t := hu_c2 _ ht_cl
      have h0a := abs_nonneg (u (z - t • ν z))
      have h0b := norm_nonneg (gradient u (z - t • ν z))
      have hhess : ‖fderiv ℝ (fderiv ℝ u) (z - t • ν z)‖ ≤ M_c2 := by
        linarith only [hc2_t, h0a, h0b]
      calc ‖fderiv ℝ (fderiv ℝ u) (z - t • ν z) (ν z) (ν z)‖
          ≤ ‖fderiv ℝ (fderiv ℝ u) (z - t • ν z) (ν z)‖ * ‖ν z‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ u) (z - t • ν z)‖ * ‖ν z‖) * ‖ν z‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖fderiv ℝ (fderiv ℝ u) (z - t • ν z)‖ := by rw [hν_unit z hz, mul_one, mul_one]
        _ ≤ M_c2 := hhess
    have hmvt := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv_φ' hbd_φ' (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hmvt
    have h0_ge : d₀ ≤ φ' 0 := by
      dsimp only [φ']
      rw [zero_smul, sub_zero]
      exact hu_slope z hz
    have hdiff_ge : -(M_c2 * s) ≤ φ' s - φ' 0 := (abs_le.mp hmvt).1
    have hMs : M_c2 * s ≤ M_c2 * R := mul_le_mul_of_nonneg_left hs.2 hMc2.le
    dsimp only [φ'] at h0_ge hdiff_ge
    linarith only [h0_ge, hdiff_ge, hMs, hMR]
  have hray_inc : ∀ z ∈ frontier Ω, ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ R →
      (d₀ / 2) * (s₂ - s₁) ≤ u (z - s₂ • ν z) - u (z - s₁ • ν z) := by
    intro z hz s₁ s₂ hs₁ hs₁₂ hs₂
    let ψ : ℝ → ℝ := fun s ↦ (d₀ / 2) * s - u (z - s • ν z)
    have hderiv_ψ : ∀ s ∈ Icc s₁ s₂,
        HasDerivWithinAt ψ (d₀ / 2 - (-⟪gradient u (z - s • ν z), ν z⟫_ℝ)) (Icc s₁ s₂) s := by
      intro s hs
      have hs_cl : z - s • ν z ∈ closure Ω :=
        hray_cl z hz s ⟨hs₁.trans hs.1, hs.2.trans hs₂⟩
      have hu_d : DifferentiableAt ℝ u (z - s • ν z) :=
        (hu_cd _ hs_cl).differentiableAt two_ne_zero
      have hlin : HasDerivAt (fun r : ℝ ↦ z - r • ν z) (-ν z) s := by
        have h1 : HasDerivAt (fun r : ℝ ↦ r • ν z) (ν z) s := by
          simpa using (hasDerivAt_id s).smul_const (ν z)
        simpa [sub_eq_add_neg] using h1.neg.const_add z
      have hd_eq : (InnerProductSpace.toDual ℝ _ (gradient u (z - s • ν z))) (-ν z) =
          -⟪gradient u (z - s • ν z), ν z⟫_ℝ := by
        rw [InnerProductSpace.toDual_apply_apply, inner_neg_right]
      have hc := ((hasGradientAt_iff_hasFDerivAt.mp hu_d.hasGradientAt).comp_hasDerivAt s
        hlin).congr_deriv hd_eq
      have hd_lin := ((hasDerivAt_id s).const_mul (d₀ / 2)).congr_deriv (mul_one (d₀ / 2))
      exact ((hd_lin.sub hc).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).hasDerivWithinAt
    have hnp : ∀ s ∈ Icc s₁ s₂, d₀ / 2 - (-⟪gradient u (z - s • ν z), ν z⟫_ℝ) ≤ 0 := by
      intro s hs
      have hsl := hray_slope z hz s ⟨hs₁.trans hs.1, hs.2.trans hs₂⟩
      linarith only [hsl]
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s₁ s₂)
      (fun s hs ↦ (hderiv_ψ s hs).continuousWithinAt)
      (fun s hs ↦ (hderiv_ψ s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ hnp s (interior_subset hs))
    have hle := hanti (left_mem_Icc.mpr hs₁₂) (right_mem_Icc.mpr hs₁₂) hs₁₂
    dsimp only [ψ] at hle
    linarith only [hle]
  refine ⟨hray_slope, hray_inc, fun x hx_cl hx_dist ↦ ?_⟩
  have hfr_ne : (frontier Ω).Nonempty := by
    obtain ⟨g₀, hg₀⟩ := hG_ne
    exact nonempty_frontier_of_open_bdd_slope hΩ_open
      ⟨g₀, (closure_add_ball_eq G R).2 g₀ (subset_closure hg₀) (mem_ball_self hR)⟩ hΩ_bdd
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨z, hz, hdz⟩ := hfr_cpt.exists_infDist_eq_dist hfr_ne x
  set t : ℝ := infDist x (frontier Ω)
  rcases eq_or_lt_of_le (infDist_nonneg : 0 ≤ t) with ht0 | ht_pos
  · have ht_zero : t = 0 := ht0.symm
    have hx_eq : x = z := dist_eq_zero.mp (hdz.symm.trans ht_zero)
    rw [ht_zero, mul_zero, hx_eq, hu_zero z hz]
  · have hx_in_Ω : x ∈ Ω := by
      by_contra hx_not
      have hx_fr : x ∈ frontier Ω := by
        rw [frontier, hΩ_open.interior_eq]
        exact ⟨hx_cl, hx_not⟩
      have h0 : t ≤ dist x x := infDist_le_dist_of_mem hx_fr
      rw [dist_self] at h0
      linarith only [ht_pos, h0]
    have hball_x : ball x t ⊆ Ω := ball_subset_of_le_infDist_frontier hΩ_open hx_in_Ω le_rfl
    have hzx : ‖z - x‖ = t := by rw [← dist_eq_norm, dist_comm, hdz]
    have hvec := inner_orth_of_ball_subset_of_hasOutwardNormal ht_pos hball_x hzx (hν z hz)
    have hx_eq : x = z - t • ν z := by
      calc x = z - (z - x) := by abel
        _ = z - t • ν z := by rw [hvec]
    have hinc := hray_inc z hz 0 t le_rfl ht_pos.le hx_dist
    simp only [zero_smul, sub_zero, hu_zero z hz, ← hx_eq] at hinc
    exact hinc

/-- **Interior low-value gradient bound on a ball.** If `u ≥ 0` on `closedBall z R` (`R > 0`),
`u` is `C²` on `closedBall z R`, and `‖fderiv ℝ (fderiv ℝ u)‖ ≤ M_c2` on `closedBall z R`, then
`‖gradient u z‖ ≤ u z / R + (M_c2 / 2) * R`. -/
theorem norm_gradient_le_of_nonneg_ball {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {z : EuclideanSpace ℝ (Fin d)} {R M_c2 : ℝ}
    (hR : 0 < R) (_hMc2 : 0 ≤ M_c2)
    (hu_cd : ∀ y ∈ closedBall z R, ContDiffAt ℝ 2 u y)
    (hu_nn : ∀ y ∈ closedBall z R, 0 ≤ u y)
    (hu_hess : ∀ y ∈ closedBall z R, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M_c2) :
    ‖gradient u z‖ ≤ u z / R + (M_c2 / 2) * R := by
  rcases eq_or_ne (gradient u z) 0 with hg0 | hg_ne
  · rw [hg0, norm_zero]
    have huz : 0 ≤ u z := hu_nn z (mem_closedBall_self hR.le)
    positivity
  · have hg_pos : 0 < ‖gradient u z‖ := norm_pos_iff.mpr hg_ne
    let v : EuclideanSpace ℝ (Fin d) := ‖gradient u z‖⁻¹ • gradient u z
    have hv_unit : ‖v‖ = 1 := by
      dsimp only [v]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hg_pos),
        inv_mul_cancel₀ hg_pos.ne']
    have hgv : ⟪gradient u z, v⟫_ℝ = ‖gradient u z‖ := by
      dsimp only [v]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hg_pos.ne']
    let y₀ : EuclideanSpace ℝ (Fin d) := z - R • v
    have hy₀_cb : y₀ ∈ closedBall z R := by
      rw [mem_closedBall, dist_eq_norm]
      have hd : y₀ - z = -(R • v) := sub_sub_cancel_left z (R • v)
      rw [hd, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hv_unit, mul_one]
    let rem : ℝ → ℝ := fun t ↦ u (z - t • v) - (u z - t * ‖gradient u z‖ + (M_c2 / 2) * t ^ 2)
    have hrem0 : rem 0 = 0 := by
      dsimp only [rem]
      simp
    have hseg_cb : ∀ t ∈ Icc (0 : ℝ) R, z - t • v ∈ closedBall z R := fun t ht ↦ by
      rw [mem_closedBall, dist_eq_norm]
      have hd : (z - t • v) - z = -(t • v) := sub_sub_cancel_left z (t • v)
      rw [hd, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hv_unit, mul_one]
      exact ht.2
    have hderiv1 : ∀ t ∈ Icc (0 : ℝ) R,
        HasDerivWithinAt (fun r : ℝ ↦ -⟪gradient u (z - r • v), v⟫_ℝ + ‖gradient u z‖ - M_c2 * r)
          (fderiv ℝ (fderiv ℝ u) (z - t • v) v v - M_c2) (Icc 0 R) t := by
      intro t ht
      have hcd_t := hu_cd _ (hseg_cb t ht)
      have hd_fd : DifferentiableAt ℝ (fderiv ℝ u) (z - t • v) :=
        (hcd_t.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
      have hlin : HasDerivAt (fun r : ℝ ↦ z - r • v) (-v) t := by
        have h1 : HasDerivAt (fun r : ℝ ↦ r • v) v t := by
          simpa using (hasDerivAt_id t).smul_const v
        simpa [sub_eq_add_neg] using h1.neg.const_add z
      let evL : ((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ) :=
        ContinuousLinearMap.apply ℝ ℝ (-v)
      have hsign : evL ((fderiv ℝ (fderiv ℝ u) (z - t • v)) (-v)) =
          fderiv ℝ (fderiv ℝ u) (z - t • v) v v := by
        simp [evL]
      have hev := (evL.hasFDerivAt.comp_hasDerivAt t
        (hd_fd.hasFDerivAt.comp_hasDerivAt t hlin)).congr_deriv hsign
      have hd_b := (hasDerivAt_const t ‖gradient u z‖).sub ((hasDerivAt_id t).const_mul M_c2)
      have heq_fn : (fun r : ℝ ↦ -⟪gradient u (z - r • v), v⟫_ℝ + ‖gradient u z‖ - M_c2 * r) =ᶠ[𝓝 t]
          ((evL ∘ (fderiv ℝ u ∘ fun r : ℝ ↦ z - r • v)) +
            ((fun _ : ℝ ↦ ‖gradient u z‖) - fun y : ℝ ↦ M_c2 * y)) :=
        Eventually.of_forall fun r ↦ by
          dsimp only [evL, Function.comp_apply, ContinuousLinearMap.apply_apply, Pi.add_apply,
            Pi.sub_apply]
          rw [map_neg, inner_gradient_left]
          ring
      exact (((hev.add hd_b).congr_of_eventuallyEq heq_fn).congr_deriv
        (by ring)).hasDerivWithinAt
    have hnp1 : ∀ t ∈ Icc (0 : ℝ) R,
        fderiv ℝ (fderiv ℝ u) (z - t • v) v v - M_c2 ≤ 0 := by
      intro t ht
      have hh := hu_hess _ (hseg_cb t ht)
      have hle : |fderiv ℝ (fderiv ℝ u) (z - t • v) v v| ≤ M_c2 := by
        calc |fderiv ℝ (fderiv ℝ u) (z - t • v) v v|
            = ‖fderiv ℝ (fderiv ℝ u) (z - t • v) v v‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ (fderiv ℝ u) (z - t • v) v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖fderiv ℝ (fderiv ℝ u) (z - t • v)‖ * ‖v‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = ‖fderiv ℝ (fderiv ℝ u) (z - t • v)‖ := by rw [hv_unit, mul_one, mul_one]
          _ ≤ M_c2 := hh
      have hhi := (abs_le.mp hle).2
      linarith only [hhi]
    have hanti1 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) R)
      (fun t ht ↦ (hderiv1 t ht).continuousWithinAt)
      (fun t ht ↦ (hderiv1 t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ hnp1 t (interior_subset ht))
    have hderiv_rem : ∀ t ∈ Icc (0 : ℝ) R,
        HasDerivWithinAt rem
          (-⟪gradient u (z - t • v), v⟫_ℝ + ‖gradient u z‖ - M_c2 * t) (Icc 0 R) t := by
      intro t ht
      have hu_d : DifferentiableAt ℝ u (z - t • v) :=
        (hu_cd _ (hseg_cb t ht)).differentiableAt two_ne_zero
      have hlin : HasDerivAt (fun r : ℝ ↦ z - r • v) (-v) t := by
        have h1 : HasDerivAt (fun r : ℝ ↦ r • v) v t := by
          simpa using (hasDerivAt_id t).smul_const v
        simpa [sub_eq_add_neg] using h1.neg.const_add z
      have hd_eq : (InnerProductSpace.toDual ℝ _ (gradient u (z - t • v))) (-v) =
          -⟪gradient u (z - t • v), v⟫_ℝ := by
        rw [InnerProductSpace.toDual_apply_apply, inner_neg_right]
      have hc := ((hasGradientAt_iff_hasFDerivAt.mp hu_d.hasGradientAt).comp_hasDerivAt t
        hlin).congr_deriv hd_eq
      have h1 := (hasDerivAt_const t (u z)).sub ((hasDerivAt_id t).mul_const ‖gradient u z‖)
      have h2_eq : (M_c2 / 2) * ((2 : ℕ) * id t ^ (2 - 1) * 1) = M_c2 * t := by
        simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
        ring
      have h2 := (((hasDerivAt_id t).pow 2).const_mul (M_c2 / 2)).congr_deriv h2_eq
      have heq_rem : rem =ᶠ[𝓝 t]
          ((u ∘ fun r : ℝ ↦ z - r • v) -
            (((fun _ : ℝ ↦ u z) - fun r : ℝ ↦ r * ‖gradient u z‖) +
              fun r : ℝ ↦ (M_c2 / 2) * (id ^ 2) r)) :=
        Eventually.of_forall fun r ↦ by
          dsimp only [rem, Function.comp_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, id_eq]
      exact (((hc.sub (h1.add h2)).congr_of_eventuallyEq heq_rem).congr_deriv
        (by ring)).hasDerivWithinAt
    have hnp_rem : ∀ t ∈ Icc (0 : ℝ) R,
        -⟪gradient u (z - t • v), v⟫_ℝ + ‖gradient u z‖ - M_c2 * t ≤ 0 := by
      intro t ht
      have hle := hanti1 (left_mem_Icc.mpr hR.le) ht ht.1
      dsimp only at hle
      rw [zero_smul, sub_zero, hgv, mul_zero, sub_zero, neg_add_cancel] at hle
      exact hle
    have hanti_rem := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) R)
      (fun t ht ↦ (hderiv_rem t ht).continuousWithinAt)
      (fun t ht ↦ (hderiv_rem t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ hnp_rem t (interior_subset ht))
    have hremR : rem R ≤ 0 := by
      have h := hanti_rem (left_mem_Icc.mpr hR.le) (right_mem_Icc.mpr hR.le) hR.le
      rwa [hrem0] at h
    dsimp only [rem] at hremR
    have hy₀_nn : 0 ≤ u y₀ := hu_nn y₀ hy₀_cb
    have hub : u y₀ ≤ u z - R * ‖gradient u z‖ + (M_c2 / 2) * R ^ 2 := by
      dsimp only [y₀]
      linarith only [hremR]
    have hR_mul : R * ‖gradient u z‖ ≤ u z + (M_c2 / 2) * R ^ 2 := by
      linarith only [hy₀_nn, hub]
    have hdiv := (le_div_iff₀' hR).mpr hR_mul
    refine hdiv.trans_eq ?_
    field_simp [hR.ne']

private lemma interior_closure_eq_of_exterior_balls {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {r_b : ℝ} (hr_b : 0 < r_b)
    (hext : ∀ z ∈ frontier Ω, ∃ ν_in : EuclideanSpace ℝ (Fin (m + 1)),
      ‖ν_in‖ = 1 ∧ Disjoint (ball (z - r_b • ν_in) r_b) (closure Ω)) :
    interior (closure Ω) = Ω ∧ frontier (closure Ω) = frontier Ω := by
  have hint : interior (closure Ω) = Ω := by
    refine Subset.antisymm (fun x hx ↦ ?_) (interior_maximal subset_closure hΩ_open)
    have hx_cl : x ∈ closure Ω := interior_subset hx
    by_contra hx_not
    have hx_fr : x ∈ frontier Ω := by
      rw [frontier, hΩ_open.interior_eq]
      exact ⟨hx_cl, hx_not⟩
    obtain ⟨ν_in, hν, hdisj⟩ := hext x hx_fr
    obtain ⟨δ, hδ, hball_cl⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    set s : ℝ := min (δ / 2) r_b
    have hs_pos : 0 < s := lt_min (half_pos hδ) hr_b
    have hs_lt_δ : s < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hs_le_rb : s ≤ r_b := min_le_right _ _
    let w : EuclideanSpace ℝ (Fin (m + 1)) := x - s • ν_in
    have hw_in_δ : w ∈ ball x δ := by
      rw [mem_ball, dist_eq_norm]
      have hd : w - x = -(s • ν_in) := sub_sub_cancel_left x (s • ν_in)
      rw [hd, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hν, mul_one]
      exact hs_lt_δ
    have hw_ext : w ∈ ball (x - r_b • ν_in) r_b := by
      rw [mem_ball, dist_eq_norm]
      have hd : w - (x - r_b • ν_in) = (r_b - s) • ν_in := by
        dsimp only [w]
        rw [sub_smul]
        abel
      rw [hd, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs_le_rb), hν, mul_one]
      linarith only [hs_pos]
    exact Set.disjoint_left.mp hdisj hw_ext (interior_subset (hball_cl hw_in_δ))
  refine ⟨hint, ?_⟩
  rw [frontier, closure_closure, hint, frontier, hΩ_open.interior_eq]

/-- **Uniform boundary Lipschitz bound from exterior tangent balls.** -/
theorem exterior_ball_boundary_lipschitz {m : ℕ}
    {r_ball D_max L_f : ℝ} (hr_ball : 0 < r_ball) (hD : 0 < D_max) (hLf : 0 ≤ L_f)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_diam : Metric.diam Ω ≤ D_max)
    (hext : ∀ z ∈ frontier Ω, ∃ ν_in : EuclideanSpace ℝ (Fin (m + 1)),
      ‖ν_in‖ = 1 ∧ Disjoint (ball (z - r_ball • ν_in) r_ball) (closure Ω))
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu_cd : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 u x)
    (hu_lap_abs : ∀ x ∈ Ω, |Δ u x| ≤ L_f)
    (hu_zero : ∀ z ∈ frontier Ω, u z = 0) :
    let Mf : ℝ := L_f + 1
    let D_bar : ℝ := D_max + r_ball + 1
    let c_k : ℝ := (m + 1 : ℝ) / r_ball ^ 2
    let η_bar : ℝ := 2 * (m + 1 : ℝ) * c_k * Real.exp (-(c_k * D_bar ^ 2))
    let M_b : ℝ := Mf / η_bar
    let L_bdry : ℝ := max M_b (M_b * c_k * (D_bar + r_ball))
    (∀ z ∈ frontier Ω, ∀ x ∈ closure Ω, |u x| ≤ L_bdry * ‖x - z‖) ∧
    (∀ x ∈ closure Ω, |u x| ≤ L_bdry * infDist x (frontier Ω)) := by
  intro Mf D_bar c_k η_bar M_b L_bdry
  have hMf_pos : 0 < Mf := by positivity
  have hD_bar : 0 < D_bar := by positivity
  have hc_k : 0 < c_k := by positivity
  have hη_bar : 0 < η_bar := by positivity
  have hM_b : 0 < M_b := div_pos hMf_pos hη_bar
  have hu_cont : ContinuousOn u (closure Ω) :=
    fun x hx ↦ (hu_cd x hx).continuousAt.continuousWithinAt
  have hint_fr := interior_closure_eq_of_exterior_balls hΩ_open hr_ball hext
  have hfr_ne : (frontier Ω).Nonempty :=
    nonempty_frontier_of_open_bdd_slope hΩ_open hΩ_ne hΩ_bdd
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hbar : ∀ z ∈ frontier Ω, ∀ x ∈ closure Ω,
      |u x| ≤ M_b * c_k * (D_bar + r_ball) * ‖x - z‖ := fun z hz ↦ by
    obtain ⟨ν_in, hν_in_u, hdisj⟩ := hext z hz
    set y₀ : EuclideanSpace ℝ (Fin (m + 1)) := z - r_ball • ν_in
    let ρ : ℝ → ℝ := fun t ↦ 1 - Real.exp ((-c_k) * (t - r_ball ^ 2))
    have hρ_cd : ContDiff ℝ 2 ρ :=
      contDiff_const.sub (Real.contDiff_exp.comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const)))
    have hlin_deriv := fun t : ℝ ↦
      ((hasDerivAt_id t).sub_const (r_ball ^ 2)).const_mul (-c_k)
    have hρ_d1 : ∀ t, deriv ρ t = c_k * Real.exp ((-c_k) * (t - r_ball ^ 2)) := fun t ↦ by
      have h2 := (hasDerivAt_const t (1 : ℝ)).sub (hlin_deriv t).exp
      change deriv ((fun _ ↦ 1) - fun x ↦ Real.exp ((-c_k) * (id x - r_ball ^ 2))) t = _
      rw [h2.deriv]
      simp only [id_eq]
      ring
    have hρ_d2 : ∀ t,
        deriv (deriv ρ) t = -c_k ^ 2 * Real.exp ((-c_k) * (t - r_ball ^ 2)) := fun t ↦ by
      have heq : deriv ρ = fun s ↦ c_k * Real.exp ((-c_k) * (s - r_ball ^ 2)) := funext hρ_d1
      rw [heq]
      have h2 := (hlin_deriv t).exp.const_mul c_k
      change deriv (fun y ↦ c_k * Real.exp ((-c_k) * (id y - r_ball ^ 2))) t = _
      rw [h2.deriv]
      simp only [id_eq]
      ring
    let b : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ ρ (‖x - y₀‖ ^ 2)
    let B : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ M_b * b x
    have hb_cd : ContDiff ℝ 2 b :=
      hρ_cd.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)
    have hB_cd : ContDiff ℝ 2 B := contDiff_const.mul hb_cd
    have hdist_zy₀ : ‖z - y₀‖ = r_ball := by
      have hd : z - y₀ = r_ball • ν_in := by
        dsimp only [y₀]
        abel
      rw [hd, norm_smul, Real.norm_of_nonneg hr_ball.le, hν_in_u, mul_one]
    have hnorm_bounds : ∀ x ∈ closure Ω, r_ball ≤ ‖x - y₀‖ ∧ ‖x - y₀‖ ≤ D_bar := by
      intro x hx
      refine ⟨?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        exact Set.disjoint_left.mp hdisj (mem_ball_iff_norm.mpr hlt) hx
      · have h1 : dist x z ≤ Metric.diam (closure Ω) :=
          Metric.dist_le_diam_of_mem hΩ_bdd.closure hx (frontier_subset_closure hz)
        rw [Metric.diam_closure] at h1
        have h2 : ‖x - z‖ ≤ D_max := by
          rw [← dist_eq_norm]
          exact h1.trans hΩ_diam
        calc ‖x - y₀‖ = ‖(x - z) + (z - y₀)‖ := by abel_nf
          _ ≤ ‖x - z‖ + ‖z - y₀‖ := norm_add_le _ _
          _ ≤ D_max + r_ball := add_le_add h2 hdist_zy₀.le
          _ ≤ D_bar := by
              have hDb : D_bar = D_max + r_ball + 1 := rfl
              linarith only [hDb]
    have hΔB : ∀ x ∈ interior (closure Ω), Δ B x ≤ -Mf := fun x hx ↦ by
      have hxcl : x ∈ closure Ω := interior_subset hx
      obtain ⟨hge, hle⟩ := hnorm_bounds x hxcl
      have hb_eq : b = fun w ↦ (fun y ↦ ρ (‖y‖ ^ 2)) (w + (-y₀)) := by
        ext w
        simp only [b, sub_eq_add_neg]
      have hΔb : Δ b x = 4 * ‖x - y₀‖ ^ 2 * deriv (deriv ρ) (‖x - y₀‖ ^ 2) +
          2 * (m + 1 : ℝ) * deriv ρ (‖x - y₀‖ ^ 2) := by
        rw [hb_eq, congrFun (TauCeti.laplacian_comp_add_right (fun y ↦ ρ (‖y‖ ^ 2)) (-y₀)) x,
          hρ_cd.laplacian_comp_norm_sq, finrank_euclideanSpace_fin]
        simp [sub_eq_add_neg]
      rw [hρ_d1, hρ_d2] at hΔb
      have hfac : Δ b x = c_k * Real.exp ((-c_k) * (‖x - y₀‖ ^ 2 - r_ball ^ 2)) *
          (2 * (m + 1 : ℝ) - 4 * c_k * ‖x - y₀‖ ^ 2) := by
        rw [hΔb]
        ring
      have h4ck : 4 * (m + 1 : ℝ) ≤ 4 * c_k * ‖x - y₀‖ ^ 2 := by
        have hsq : r_ball ^ 2 ≤ ‖x - y₀‖ ^ 2 := by gcongr
        have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * c_k)
        have h2 : 4 * c_k * r_ball ^ 2 = 4 * (m + 1 : ℝ) := by
          dsimp only [c_k]
          field_simp [hr_ball.ne']
        linarith only [h1, h2]
      have hneg : 2 * (m + 1 : ℝ) - 4 * c_k * ‖x - y₀‖ ^ 2 ≤ -(2 * (m + 1 : ℝ)) := by
        linarith only [h4ck]
      have hexp :
          Real.exp (-(c_k * D_bar ^ 2)) ≤ Real.exp ((-c_k) * (‖x - y₀‖ ^ 2 - r_ball ^ 2)) := by
        apply Real.exp_le_exp.mpr
        have hsq1 : ‖x - y₀‖ ^ 2 ≤ D_bar ^ 2 := by gcongr
        have hrb2 : 0 ≤ r_ball ^ 2 := sq_nonneg r_ball
        have hsq : ‖x - y₀‖ ^ 2 - r_ball ^ 2 ≤ D_bar ^ 2 := by linarith only [hsq1, hrb2]
        have hmul := mul_le_mul_of_nonneg_left hsq hc_k.le
        linarith only [hmul]
      have hΔb_le : Δ b x ≤ -η_bar := by
        rw [hfac]
        have h1 : c_k * Real.exp ((-c_k) * (‖x - y₀‖ ^ 2 - r_ball ^ 2)) *
            (2 * (m + 1 : ℝ) - 4 * c_k * ‖x - y₀‖ ^ 2) ≤
            c_k * Real.exp ((-c_k) * (‖x - y₀‖ ^ 2 - r_ball ^ 2)) * (-(2 * (m + 1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hneg (by positivity)
        have h2 :
            c_k * Real.exp ((-c_k) * (‖x - y₀‖ ^ 2 - r_ball ^ 2)) * (-(2 * (m + 1 : ℝ))) ≤
            c_k * Real.exp (-(c_k * D_bar ^ 2)) * (-(2 * (m + 1 : ℝ))) := by
          have hpos : 0 ≤ c_k * (2 * (m + 1 : ℝ)) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hexp hpos
          have hid1 : c_k * Real.exp ((-c_k) * (‖x - y₀‖ ^ 2 - r_ball ^ 2)) *
              (-(2 * (m + 1 : ℝ))) =
              -(c_k * (2 * (m + 1 : ℝ)) * Real.exp ((-c_k) * (‖x - y₀‖ ^ 2 - r_ball ^ 2))) := by
            ring
          have hid2 : c_k * Real.exp (-(c_k * D_bar ^ 2)) * (-(2 * (m + 1 : ℝ))) =
              -(c_k * (2 * (m + 1 : ℝ)) * Real.exp (-(c_k * D_bar ^ 2))) := by ring
          linarith only [hmul, hid1, hid2]
        have h3 : c_k * Real.exp (-(c_k * D_bar ^ 2)) * (-(2 * (m + 1 : ℝ))) = -η_bar := by
          dsimp only [η_bar]
          ring
        linarith only [h1, h2, h3]
      have hB_smul : B = M_b • b := by
        ext w
        simp [B, Pi.smul_apply]
      rw [hB_smul, laplacian_smul M_b hb_cd.contDiffAt, smul_eq_mul]
      calc M_b * Δ b x ≤ M_b * (-η_bar) := mul_le_mul_of_nonneg_left hΔb_le hM_b.le
        _ = -Mf := by
            dsimp only [M_b]
            field_simp [hη_bar.ne']
    have hB_nonneg : ∀ x ∈ closure Ω, 0 ≤ B x := fun x hx ↦ by
      have hge := (hnorm_bounds x hx).1
      have hge2 : r_ball ^ 2 ≤ ‖x - y₀‖ ^ 2 := by gcongr
      have hsq : 0 ≤ ‖x - y₀‖ ^ 2 - r_ball ^ 2 := sub_nonneg.mpr hge2
      have harg : (-c_k) * (‖x - y₀‖ ^ 2 - r_ball ^ 2) ≤ 0 := by
        rw [neg_mul]
        exact neg_nonpos.mpr (mul_nonneg hc_k.le hsq)
      have hexp1 := Real.exp_le_one_iff.mpr harg
      have hb0 : 0 ≤ b x := by
        dsimp only [b, ρ]
        linarith only [hexp1]
      exact mul_nonneg hM_b.le hb0
    have hΔu_Mf : ∀ x ∈ Ω, |Δ u x| ≤ Mf := fun x hx ↦ by
      have h := hu_lap_abs x hx
      have hMf_eq : Mf = L_f + 1 := rfl
      linarith only [h, hMf_eq]
    have hu_le_B : ∀ ⦃x⦄, x ∈ closure Ω → u x ≤ B x :=
      TauCeti.le_of_laplacian_le_of_le_frontier hΩ_bdd.isCompact_closure hu_cont
        hB_cd.continuous.continuousOn
        (fun x hx ↦ hu_cd x (interior_subset hx))
        (fun _ _ ↦ hB_cd.contDiffAt)
        (fun x hx ↦ (hΔB x hx).trans
          (abs_le.mp (hΔu_Mf x (by rwa [hint_fr.1] at hx))).1)
        (fun x hx ↦ by
          have hxf : x ∈ frontier Ω := by rwa [hint_fr.2] at hx
          rw [hu_zero x hxf]
          exact hB_nonneg x (frontier_subset_closure hxf))
    have hnegu_le_B : ∀ ⦃x⦄, x ∈ closure Ω → (-u) x ≤ B x :=
      TauCeti.le_of_laplacian_le_of_le_frontier hΩ_bdd.isCompact_closure hu_cont.neg
        hB_cd.continuous.continuousOn
        (fun x hx ↦ (hu_cd x (interior_subset hx)).neg)
        (fun _ _ ↦ hB_cd.contDiffAt)
        (fun x hx ↦ by
          rw [congrFun laplacian_neg x, Pi.neg_apply]
          refine (hΔB x hx).trans ?_
          have hhi := (abs_le.mp (hΔu_Mf x (by rwa [hint_fr.1] at hx))).2
          linarith only [hhi])
        (fun x hx ↦ by
          have hxf : x ∈ frontier Ω := by rwa [hint_fr.2] at hx
          rw [Pi.neg_apply, hu_zero x hxf, neg_zero]
          exact hB_nonneg x (frontier_subset_closure hxf))
    intro x hx
    have hneg_le : -u x ≤ B x := by simpa [Pi.neg_apply] using hnegu_le_B hx
    have hpos_le : u x ≤ B x := hu_le_B hx
    have habs : |u x| ≤ B x := abs_le.mpr ⟨by linarith only [hneg_le], hpos_le⟩
    have hb_lin : b x ≤ c_k * (D_bar + r_ball) * ‖x - z‖ := by
      have hexp1 := Real.add_one_le_exp ((-c_k) * (‖x - y₀‖ ^ 2 - r_ball ^ 2))
      have hb_sq : b x ≤ c_k * (‖x - y₀‖ ^ 2 - r_ball ^ 2) := by
        dsimp only [b, ρ]
        linarith only [hexp1]
      have hdiff_le : ‖x - y₀‖ - r_ball ≤ ‖x - z‖ := by
        rw [← hdist_zy₀]
        simpa only [sub_sub_sub_cancel_right] using norm_sub_norm_le (x - y₀) (z - y₀)
      have hhi_n := (hnorm_bounds x hx).2
      have hsum_le : ‖x - y₀‖ + r_ball ≤ D_bar + r_ball := add_le_add_left hhi_n r_ball
      have hsq_le : ‖x - y₀‖ ^ 2 - r_ball ^ 2 ≤ (D_bar + r_ball) * ‖x - z‖ := by
        have hge := (hnorm_bounds x hx).1
        have hfact : ‖x - y₀‖ ^ 2 - r_ball ^ 2 =
            (‖x - y₀‖ + r_ball) * (‖x - y₀‖ - r_ball) := by ring
        rw [hfact]
        exact mul_le_mul hsum_le hdiff_le (sub_nonneg.mpr hge) (by positivity)
      calc b x ≤ c_k * (‖x - y₀‖ ^ 2 - r_ball ^ 2) := hb_sq
        _ ≤ c_k * ((D_bar + r_ball) * ‖x - z‖) := mul_le_mul_of_nonneg_left hsq_le hc_k.le
        _ = c_k * (D_bar + r_ball) * ‖x - z‖ := by ring
    refine habs.trans ?_
    calc M_b * b x ≤ M_b * (c_k * (D_bar + r_ball) * ‖x - z‖) :=
          mul_le_mul_of_nonneg_left hb_lin hM_b.le
      _ = M_b * c_k * (D_bar + r_ball) * ‖x - z‖ := by ring
  have hlip_pt : ∀ z ∈ frontier Ω, ∀ x ∈ closure Ω, |u x| ≤ L_bdry * ‖x - z‖ :=
    fun z hz x hx ↦ (hbar z hz x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  refine ⟨hlip_pt, fun x hx ↦ ?_⟩
  obtain ⟨z, hz, hdz⟩ := hfr_cpt.exists_infDist_eq_dist hfr_ne x
  rw [hdz, dist_eq_norm]
  exact hlip_pt z hz x hx

/-- **Global interior positivity from collar normal lower bound and exponential comparison.** -/
theorem collar_exp_core_positivity {m : ℕ}
    {D_max L_f d₀ r_col : ℝ} (hLf : 0 ≤ L_f) (hd₀ : 0 < d₀) (hr_col_pos : 0 < r_col)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_diam : Metric.diam Ω ≤ D_max)
    {ν : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hν : ∀ z ∈ frontier Ω, HasOutwardUnitNormalAt Ω (ν z) z)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu_cd : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 u x)
    (hu_lap_super : ∀ x ∈ Ω, Δ u x ≤ L_f * u x)
    (hray_col : ∀ z ∈ frontier Ω, ∀ t ∈ Icc (0 : ℝ) r_col, (d₀ / 2) * t ≤ u (z - t • ν z)) :
    let c_int : ℝ := ((d₀ / 2) * r_col) * Real.exp (-(2 * Real.sqrt L_f * D_max))
    ∀ x ∈ Ω, min ((d₀ / 2) * infDist x (frontier Ω)) c_int ≤ u x := by
  intro c_int
  have hu_cont : ContinuousOn u (closure Ω) :=
    fun x hx ↦ (hu_cd x hx).continuousAt.continuousWithinAt
  have hfr_ne : (frontier Ω).Nonempty :=
    nonempty_frontier_of_open_bdd_slope hΩ_open hΩ_ne hΩ_bdd
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hcol_le : ∀ y ∈ Ω, infDist y (frontier Ω) ≤ r_col →
      (d₀ / 2) * infDist y (frontier Ω) ≤ u y := fun y hy hy_le ↦ by
    obtain ⟨z, hz, hdz⟩ := hfr_cpt.exists_infDist_eq_dist hfr_ne y
    set t : ℝ := infDist y (frontier Ω)
    have ht_pos : 0 < t := by
      rw [hdz, dist_pos]
      intro heq
      subst heq
      exact hz.2 (by rwa [hΩ_open.interior_eq])
    have hball_y : ball y t ⊆ Ω := ball_subset_of_le_infDist_frontier hΩ_open hy le_rfl
    have hzy : ‖z - y‖ = t := by rw [← dist_eq_norm, dist_comm, hdz]
    have hvec := inner_orth_of_ball_subset_of_hasOutwardNormal ht_pos hball_y hzy (hν z hz)
    have hy_eq : y = z - t • ν z := by
      calc y = z - (z - y) := by abel
        _ = z - t • ν z := by rw [hvec]
    rw [hy_eq]
    exact hray_col z hz t ⟨ht_pos.le, hy_le⟩
  intro x hx
  by_cases hx_col : infDist x (frontier Ω) ≤ r_col
  · exact (min_le_left _ _).trans (hcol_le x hx hx_col)
  · push Not at hx_col
    refine (min_le_right _ _).trans ?_
    obtain ⟨x₀, hx₀⟩ := hΩ_ne
    let K_in : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
      closure Ω ∩ {y | r_col ≤ infDist y (frontier Ω)}
    have hKin_closed : IsClosed K_in :=
      isClosed_closure.inter (isClosed_le continuous_const (continuous_infDist_pt (frontier Ω)))
    have hKin_cpt : IsCompact K_in :=
      hΩ_bdd.isCompact_closure.of_isClosed_subset hKin_closed inter_subset_left
    have hKin_sub_Ω : K_in ⊆ Ω := fun y hy ↦ by
      by_contra hy_not
      have hy_fr : y ∈ frontier Ω := by
        rw [frontier, hΩ_open.interior_eq]
        exact ⟨hy.1, hy_not⟩
      have h0 : infDist y (frontier Ω) ≤ dist y y := infDist_le_dist_of_mem hy_fr
      rw [dist_self] at h0
      have hy2 : r_col ≤ infDist y (frontier Ω) := hy.2
      linarith only [hy2, hr_col_pos, h0]
    let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    let L_e : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1))) e₀
    let c_q : ℝ := -⟪e₀, x₀⟫_ℝ + D_max
    let q : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ L_e y + c_q
    have hq_cd : ContDiff ℝ 2 q := L_e.contDiff.add contDiff_const
    have hq_fd : ∀ y, HasFDerivAt q L_e y := fun y ↦ L_e.hasFDerivAt.add_const c_q
    have hq_grad : ∀ y, gradient q y = e₀ := fun y ↦
      (hasGradientAt_iff_hasFDerivAt.mpr (hq_fd y)).gradient
    have hq_lap : ∀ y, Δ q y = 0 := fun y ↦ by
      have hfd_eq : fderiv ℝ q = fun _ ↦ L_e := funext fun w ↦ (hq_fd w).fderiv
      rw [TauCeti.laplacian_eq_traceL, hfd_eq, fderiv_const_apply, map_zero]
    set μ : ℝ := Real.sqrt L_f
    set m₀ : ℝ := (d₀ / 2) * r_col
    have hm₀_pos : 0 < m₀ := by positivity
    let F : ℝ → ℝ := fun s ↦ m₀ * Real.exp (-μ * s)
    have hF_cd : ContDiff ℝ 2 F :=
      contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    have hF_d1 : ∀ s, deriv F s = (-μ) * F s := fun s ↦ by
      have hd := (((hasDerivAt_id s).const_mul (-μ)).exp).const_mul m₀
      change deriv (fun r ↦ m₀ * Real.exp (-μ * id r)) s = (-μ) * F s
      rw [hd.deriv]
      dsimp only [F, id_eq]
      ring
    have hF_d2 : ∀ s, deriv (deriv F) s = L_f * F s := fun s ↦ by
      have heq : deriv F = fun r ↦ (-μ) * F r := funext hF_d1
      rw [heq]
      have hd : HasDerivAt (fun r ↦ (-μ) * F r) ((-μ) * ((-μ) * F s)) s := by
        have hf1 : HasDerivAt F ((-μ) * F s) s :=
          hF_d1 s ▸ (hF_cd.differentiable two_ne_zero s).hasDerivAt
        exact hf1.const_mul (-μ)
      rw [hd.deriv]
      have hμ2 : (-μ) * (-μ) = L_f := by
        dsimp only [μ]
        rw [neg_mul_neg, ← sq, Real.sq_sqrt hLf]
      rw [← mul_assoc, hμ2]
    let v_sub : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := F ∘ q
    have hv_cd_all : ContDiff ℝ 2 v_sub := hF_cd.comp hq_cd
    have hv_lap_eq : ∀ y, Δ v_sub y = L_f * v_sub y := fun y ↦ by
      rw [(hF_cd.contDiffAt).laplacian_comp (hq_cd.contDiffAt), hF_d2, hF_d1, hq_grad,
        he₀_norm, one_pow, mul_one, hq_lap, mul_zero, add_zero]
      rfl
    have hv_fr_le : ∀ z ∈ frontier K_in, v_sub z ≤ u z := fun z hz ↦ by
      have hz_Kin : z ∈ K_in := hKin_closed.frontier_subset hz
      have hz_Ω : z ∈ Ω := hKin_sub_Ω hz_Kin
      have hz_eq_rcol : infDist z (frontier Ω) = r_col := by
        by_contra hne
        have hgt : r_col < infDist z (frontier Ω) := lt_of_le_of_ne hz_Kin.2 (Ne.symm hne)
        have hopen_gt : IsOpen {w ∈ Ω | r_col < infDist w (frontier Ω)} :=
          hΩ_open.inter (isOpen_lt continuous_const (continuous_infDist_pt (frontier Ω)))
        have hsub_int : {w ∈ Ω | r_col < infDist w (frontier Ω)} ⊆ interior K_in :=
          interior_maximal (fun w hw ↦ ⟨subset_closure hw.1, hw.2.le⟩) hopen_gt
        exact hz.2 (hsub_int ⟨hz_Ω, hgt⟩)
      have hu_z_ge : m₀ ≤ u z := by
        have h := hcol_le z hz_Ω hz_eq_rcol.le
        rwa [hz_eq_rcol] at h
      have hqz_nn : 0 ≤ q z := by
        have h2 : ⟪e₀, x₀ - z⟫_ℝ ≤ ‖e₀‖ * ‖x₀ - z‖ := real_inner_le_norm e₀ (x₀ - z)
        rw [he₀_norm, one_mul, ← dist_eq_norm] at h2
        have h3 : dist x₀ z ≤ D_max :=
          (Metric.dist_le_diam_of_mem hΩ_bdd hx₀ hz_Ω).trans hΩ_diam
        have hqz_eq : q z = -⟪e₀, x₀ - z⟫_ℝ + D_max := by
          dsimp only [q, L_e, c_q]
          rw [InnerProductSpace.toDual_apply_apply, inner_sub_right]
          ring
        linarith only [h2, h3, hqz_eq]
      have hvz_le : v_sub z ≤ m₀ := by
        dsimp only [v_sub, Function.comp_apply, F]
        have hexp_le1 : Real.exp (-μ * q z) ≤ 1 := by
          rw [Real.exp_le_one_iff, neg_mul]
          exact neg_nonpos.mpr (mul_nonneg (Real.sqrt_nonneg L_f) hqz_nn)
        exact mul_le_of_le_one_right hm₀_pos.le hexp_le1
      exact hvz_le.trans hu_z_ge
    have hx_Kin : x ∈ K_in := ⟨subset_closure hx, hx_col.le⟩
    have hv_le_u : v_sub x ≤ u x :=
      TauCeti.le_of_mul_le_laplacian_le_of_le_frontier (c := fun _ ↦ L_f) hKin_cpt
        hv_cd_all.continuous.continuousOn (hu_cont.mono inter_subset_left)
        (fun _ _ ↦ hv_cd_all.contDiffAt)
        (fun y hy ↦ hu_cd y (interior_subset hy).1)
        (fun _ _ ↦ hLf)
        (fun y _ ↦ (hv_lap_eq y).ge)
        (fun y hy ↦ hu_lap_super y (hKin_sub_Ω (interior_subset hy)))
        (fun z hz ↦ hv_fr_le z hz) hx_Kin
    have hqx_le : q x ≤ 2 * D_max := by
      have h1 : ⟪e₀, x - x₀⟫_ℝ ≤ ‖e₀‖ * ‖x - x₀‖ := real_inner_le_norm e₀ (x - x₀)
      rw [he₀_norm, one_mul, ← dist_eq_norm] at h1
      have h2 : dist x x₀ ≤ D_max :=
        (Metric.dist_le_diam_of_mem hΩ_bdd hx hx₀).trans hΩ_diam
      have hqx_eq : q x = ⟪e₀, x - x₀⟫_ℝ + D_max := by
        dsimp only [q, L_e, c_q]
        rw [InnerProductSpace.toDual_apply_apply, inner_sub_right]
        ring
      linarith only [h1, h2, hqx_eq]
    have hc_le_v : c_int ≤ v_sub x := by
      dsimp only [c_int, v_sub, Function.comp_apply, F, m₀, μ]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hm₀_pos.le
      have hmul := mul_le_mul_of_nonneg_left hqx_le (Real.sqrt_nonneg L_f)
      have hid : Real.sqrt L_f * (2 * D_max) = 2 * Real.sqrt L_f * D_max := by ring
      have hid2 : -Real.sqrt L_f * q x = -(Real.sqrt L_f * q x) := neg_mul _ _
      linarith only [hmul, hid, hid2]
    exact hc_le_v.trans hv_le_u

end TauCeti.PDE
