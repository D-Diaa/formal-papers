/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Viscosity.ParabolicSemijet
public import PaperLib.Analysis.Viscosity.ParabolicTimeJet
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# Local-Compactness Parabolic Crandall–Ishii Theorem Under Condition (8.5)

Proves the parabolic Crandall–Ishii theorem on sums for semicontinuous functions on locally compact
spatial domains without continuity or time-Lipschitz regularity, assuming the uniform local
temporal slope bounds (Condition (8.5)) defined in
`PaperLib.Analysis.Viscosity.ParabolicTimeJet`, together with a positive boundary-maximum
witness and a sharpness counterexample.

## Main declarations

* `TauCeti.PDE.parabolic_crandall_ishii_closed`: Crandall–Ishii theorem on sums for upper/lower
  semicontinuous functions `u, v` on locally compact spatial domains `Ω₁, Ω₂` and an open time
  interval `I` under uniform local temporal slope bounds.
* `TauCeti.PDE.parabolic_crandall_ishii_closed_of_isCompact`,
  `TauCeti.PDE.parabolic_crandall_ishii_closed_of_isClosed`,
  `TauCeti.PDE.parabolic_crandall_ishii_closed_of_isOpen`: domain specializations.
* `TauCeti.PDE.witness_parabolic_crandall_ishii_closed_boundary`: positive boundary-maximum
  witness on `closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1`.
* `TauCeti.PDE.closedParabolicUpperSemijet_sqrt_abs_empty`,
  `TauCeti.PDE.witness_parabolic_crandall_ishii_closed_sharpness`: sharpness counterexample for
  `u(x, t) = √|t - 1|` without the upper temporal slope bound.
-/

public section

noncomputable section

open Asymptotics Filter InnerProductSpace Matrix Metric Set Topology
open scoped Gradient

namespace TauCeti.PDE

private lemma exists_pos_isCompact_inter_closedBall_loc {E : Type*} [MetricSpace E]
    {Ω : Set E} {x₀ : E} (hx₀ : x₀ ∈ Ω) (hΩ : LocallyCompactSpace Ω) :
    ∃ ρ > 0, IsCompact (Ω ∩ closedBall x₀ ρ) := by
  obtain ⟨C, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds (⟨x₀, hx₀⟩ : Ω)
  obtain ⟨U, hU_nhds, hUC⟩ := Filter.mem_comap.mp (nhds_induced Subtype.val ⟨x₀, hx₀⟩ ▸ hC_nhds)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  refine ⟨r / 2, half_pos hr, ?_⟩
  rw [show Ω ∩ closedBall x₀ (r / 2) = (Subtype.val '' C) ∩ closedBall x₀ (r / 2) by
    ext y; exact ⟨fun ⟨hyΩ, hycb⟩ ↦ ⟨⟨⟨y, hyΩ⟩, hUC (hball (by
      rw [mem_ball]; exact (mem_closedBall.mp hycb).trans_lt (half_lt_self hr))), rfl⟩, hycb⟩,
      fun ⟨⟨⟨_, hzΩ⟩, _, rfl⟩, hycb⟩ ↦ ⟨hzΩ, hycb⟩⟩]
  exact (hC_comp.image continuous_subtype_val).inter_right isClosed_closedBall


/-! ### Section 4: Local-Compactness Parabolic Crandall–Ishii Theorem on Sums -/

section MainTheorem

/-- **Parabolic Crandall–Ishii Theorem on Sums on Locally Compact Domains**: on
`E = EuclideanSpace ℝ (Fin d)`, if `Ω₁, Ω₂ ⊆ E` are locally compact, `I ⊆ ℝ` is open, `u` is upper
semicontinuous on `Ω₁ ×ˢ I`, `v` is lower semicontinuous on `Ω₂ ×ˢ I`, `φ` is `C²` at
`z₀ = (x₀, y₀)` with spatial Hessian `A = hessianOperator φ z₀`, `ψ` has derivative `dψ` at
`t₀ ∈ I`, `(x, y, t) ↦ u x t - v y t - φ (x, y) - ψ t` attains a local maximum on
`Ω₁ ×ˢ Ω₂ ×ˢ I` at `(x₀, y₀, t₀)`, and `(u, v)` satisfy `ParabolicTimeUpperJetBound` at
`(x₀, t₀, (∇ φ z₀).1)` and `ParabolicTimeLowerJetBound` at `(y₀, t₀, -(∇ φ z₀).2)`, then for
every `τ > 0` there exist `b₁, b₂ : ℝ` and symmetric `X, Y : E →L[ℝ] E` with `b₁ - b₂ = dψ`,
`(b₁, (∇ φ z₀).1, X) ∈ closedParabolicUpperSemijet Ω₁ I u x₀ t₀`,
`(b₂, -(∇ φ z₀).2, Y) ∈ closedParabolicLowerSemijet Ω₂ I v y₀ t₀`, and
`-(τ + ‖A‖) (‖ξ‖² + ‖η‖²) ≤ ⟪X ξ, ξ⟫ - ⟪Y η, η⟫ ≤ ⟪(A + τ⁻¹ A²) (ξ, η), (ξ, η)⟫`. -/
theorem parabolic_crandall_ishii_closed {d : ℕ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))} [LocallyCompactSpace Ω₁] [LocallyCompactSpace Ω₂]
    {I : Set ℝ} (hI : IsOpen I)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu : UpperSemicontinuousOn (Function.uncurry u) (Ω₁ ×ˢ I))
    (hv : LowerSemicontinuousOn (Function.uncurry v) (Ω₂ ×ˢ I))
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ} {ψ : ℝ → ℝ}
    {x₀ y₀ : EuclideanSpace ℝ (Fin d)} {t₀ dψ τ r₁ r₂ : ℝ}
    (hx₀ : x₀ ∈ Ω₁) (hy₀ : y₀ ∈ Ω₂) (ht₀ : t₀ ∈ I) (hτ : 0 < τ)
    (hφ : ContDiffAt ℝ 2 φ (WithLp.toLp 2 (x₀, y₀))) (hψ : HasDerivAt ψ dψ t₀)
    (hmax : IsLocalMaxOn
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ ↦
        u z.1 z.2.2 - v z.2.1 z.2.2 - φ (WithLp.toLp 2 (z.1, z.2.1)) - ψ z.2.2)
      (Ω₁ ×ˢ Ω₂ ×ˢ I) (x₀, y₀, t₀))
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hbd_u : ∀ R > 0, ∃ C₁ : ℝ, ParabolicTimeUpperJetBound Ω₁ I u x₀ t₀
      (WithLp.ofLp (∇ φ (WithLp.toLp 2 (x₀, y₀)))).1 r₁ R C₁)
    (hbd_v : ∀ R > 0, ∃ C₂ : ℝ, ParabolicTimeLowerJetBound Ω₂ I v y₀ t₀
      (-(WithLp.ofLp (∇ φ (WithLp.toLp 2 (x₀, y₀)))).2) r₂ R C₂) :
    ∃ (b₁ b₂ : ℝ) (X Y : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      b₁ - b₂ = dψ ∧
      (b₁, (WithLp.ofLp (∇ φ (WithLp.toLp 2 (x₀, y₀)))).1, X) ∈
        closedParabolicUpperSemijet Ω₁ I u x₀ t₀ ∧
      (b₂, -(WithLp.ofLp (∇ φ (WithLp.toLp 2 (x₀, y₀)))).2, Y) ∈
        closedParabolicLowerSemijet Ω₂ I v y₀ t₀ ∧
      ∀ ξ η : EuclideanSpace ℝ (Fin d),
        -(τ + ‖hessianOperator φ (WithLp.toLp 2 (x₀, y₀))‖) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤
          ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ∧
        ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ≤
          ⟪(hessianOperator φ (WithLp.toLp 2 (x₀, y₀)) +
            τ⁻¹ • (hessianOperator φ (WithLp.toLp 2 (x₀, y₀))).comp
              (hessianOperator φ (WithLp.toLp 2 (x₀, y₀))))
            (WithLp.toLp 2 (ξ, η)), WithLp.toLp 2 (ξ, η)⟫_ℝ := by
  let E := EuclideanSpace ℝ (Fin d); let z₀ : WithLp 2 (E × E) := WithLp.toLp 2 (x₀, y₀)
  let A := hessianOperator φ z₀
  let px := (WithLp.ofLp (∇ φ z₀)).1; let py := (WithLp.ofLp (∇ φ z₀)).2
  have hA : A.IsSymmetric := hφ.isSelfAdjoint_hessianOperator.isSymmetric
  have hφ_jet : (∇ φ z₀, A) ∈ upperSemijet univ φ z₀ :=
    mem_upperSemijet_of_touchesFromAboveOn hφ
      (touchesFromAboveOn_iff.mpr ⟨mem_univ z₀, rfl, .of_forall fun _ ↦ le_rfl⟩)
  have hψ_o : (fun t ↦ ψ t - ψ t₀ - (t - t₀) * dψ) =o[𝓝 t₀] fun t ↦ t - t₀ := by
    simpa [smul_eq_mul] using hasDerivAt_iff_isLittleO.mp hψ
  let M : ℝ := max (τ + ‖A‖ + 2) (‖A‖ + τ⁻¹ * ‖A‖ ^ 2)
  obtain ⟨C₁, hC₁⟩ := hbd_u (M + 2) (by positivity)
  obtain ⟨C₂, hC₂⟩ := hbd_v (M + 2) (by positivity)
  let B_bd : ℝ := max (-(C₂ - 1)) (C₁ - dψ + 2)
  obtain ⟨ρ₁, hρ₁, hK₁_comp⟩ :=
    exists_pos_isCompact_inter_closedBall_loc hx₀ (inferInstance : LocallyCompactSpace Ω₁)
  obtain ⟨ρ₂, hρ₂, hK₂_comp⟩ :=
    exists_pos_isCompact_inter_closedBall_loc hy₀ (inferInstance : LocallyCompactSpace Ω₂)
  have hstep_n : ∀ n : ℕ,
      let δ : ℝ := 1 / ((n : ℝ) + 1)
      ∃ (b d_t : ℝ) (X Y : E →L[ℝ] E),
        |d_t| ≤ δ ∧ |b| ≤ B_bd ∧ ‖X‖ ≤ M ∧ ‖Y‖ ≤ M ∧
        (b + d_t + dψ, px, X + δ • ContinuousLinearMap.id ℝ E) ∈
          closedParabolicUpperSemijet Ω₁ I u x₀ t₀ ∧
        (b, -py, Y - δ • ContinuousLinearMap.id ℝ E) ∈
          closedParabolicLowerSemijet Ω₂ I v y₀ t₀ ∧
        ∀ ξ η : E, -(τ + ‖A‖) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤ ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ∧
          ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ≤ ⟪A (WithLp.toLp 2 (ξ, η)), WithLp.toLp 2 (ξ, η)⟫_ℝ +
            τ⁻¹ * ‖A (WithLp.toLp 2 (ξ, η))‖ ^ 2 := fun n ↦ by
    intro δ; have hδ : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (by positivity)
    have hφ_ev : ∀ᶠ z : WithLp 2 (E × E) in 𝓝 z₀, φ z ≤ φ z₀ + ⟪∇ φ z₀, z - z₀⟫_ℝ +
        (1 / 2 : ℝ) * ⟪A (z - z₀), z - z₀⟫_ℝ + (δ / 2) * ‖z - z₀‖ ^ 2 := by
      simpa only [nhdsWithin_univ] using (mem_upperSemijet_iff.mp hφ_jet).2.2 (δ / 2) (half_pos hδ)
    have hψ_ev : ∀ᶠ t in 𝓝 t₀, ψ t ≤ ψ t₀ + dψ * (t - t₀) + δ * |t - t₀| :=
      (hψ_o.bound hδ).mono fun t ht ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at ht
        linarith [(abs_le.mp ht).2, mul_comm (t - t₀) dψ]
    obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.mp
      ((((continuous_snd.comp continuous_snd).tendsto (x₀, y₀, t₀)).eventually
          (hI.mem_nhds ht₀)).and
        ((eventually_nhdsWithin_iff.mp hmax).and
        (((((WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.continuous.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).tendsto
          (x₀, y₀, t₀)).eventually hφ_ev).and
         (((continuous_snd.comp continuous_snd).tendsto (x₀, y₀, t₀)).eventually hψ_ev))))
    let r : ℝ := min ρ₁ (min ρ₂ (R / 2))
    have hr : 0 < r := lt_min hρ₁ (lt_min hρ₂ (half_pos hR))
    have hball_pt : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall y₀ r, ∀ t ∈ closedBall t₀ r,
        dist (x, y, t) (x₀, y₀, t₀) < R := fun x hx y hy t ht ↦ by
      have hrR : r < R :=
        (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hR))
      rw [Prod.dist_eq, Prod.dist_eq]
      exact max_lt ((mem_closedBall.mp hx).trans_lt hrR)
        (max_lt ((mem_closedBall.mp hy).trans_lt hrR) ((mem_closedBall.mp ht).trans_lt hrR))
    have hK₁ : IsCompact (Ω₁ ∩ closedBall x₀ r) := by
      rw [show Ω₁ ∩ closedBall x₀ r = (Ω₁ ∩ closedBall x₀ ρ₁) ∩ closedBall x₀ r by
        ext x; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, closedBall_subset_closedBall (min_le_left _ _) h2⟩, h2⟩,
          fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩]
      exact hK₁_comp.inter_right isClosed_closedBall
    have hK₂ : IsCompact (Ω₂ ∩ closedBall y₀ r) := by
      rw [show Ω₂ ∩ closedBall y₀ r = (Ω₂ ∩ closedBall y₀ ρ₂) ∩ closedBall y₀ r by
        ext y; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, closedBall_subset_closedBall
          ((min_le_right _ _).trans (min_le_left _ _)) h2⟩, h2⟩,
          fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩]
      exact hK₂_comp.inter_right isClosed_closedBall
    refine parabolic_crandall_ishii_delta hu hv hA hτ hδ hδ1 hr hr₁ hr₂ hx₀ hy₀ hK₁ hK₂
      (fun t ht ↦
        (hball (hball_pt x₀ (mem_closedBall_self hr.le) y₀ (mem_closedBall_self hr.le) t ht)).1)
      hC₁ hC₂ fun x hx y hy t ht ↦ ?_
    obtain ⟨htI, h1, h2, h3⟩ := hball (hball_pt x hx.2 y hy.2 t ht)
    have h1' := h1 ⟨hx.1, hy.1, htI⟩
    have hdiff : WithLp.toLp 2 (x, y) - z₀ = WithLp.toLp 2 (x - x₀, y - y₀) :=
      WithLp.ofLp_injective 2 (by simp [z₀])
    have h2' : φ (WithLp.toLp 2 (x, y)) ≤ φ z₀ + ⟪px, x - x₀⟫_ℝ + ⟪py, y - y₀⟫_ℝ +
        (1 / 2 : ℝ) * ⟪A (WithLp.toLp 2 (x - x₀, y - y₀)), WithLp.toLp 2 (x - x₀, y - y₀)⟫_ℝ +
        (δ / 2) * (‖x - x₀‖ ^ 2 + ‖y - y₀‖ ^ 2) := by
      have h2_rw : φ (WithLp.toLp 2 (x, y)) ≤ φ z₀ + ⟪∇ φ z₀, WithLp.toLp 2 (x - x₀, y - y₀)⟫_ℝ +
          (1 / 2 : ℝ) * ⟪A (WithLp.toLp 2 (x - x₀, y - y₀)), WithLp.toLp 2 (x - x₀, y - y₀)⟫_ℝ +
          (δ / 2) * ‖WithLp.toLp 2 (x - x₀, y - y₀)‖ ^ 2 := by
        simpa only [Function.comp_apply, WithLp.prodContinuousLinearEquiv_symm_apply,
          hdiff] using h2
      rw [WithLp.prod_inner_apply (∇ φ z₀) _, WithLp.prod_norm_sq_eq_of_L2 _] at h2_rw
      change φ (WithLp.toLp 2 (x, y)) ≤ φ z₀ + (⟪px, x - x₀⟫_ℝ + ⟪py, y - y₀⟫_ℝ) +
          (1 / 2 : ℝ) * ⟪A (WithLp.toLp 2 (x - x₀, y - y₀)), WithLp.toLp 2 (x - x₀, y - y₀)⟫_ℝ +
          (δ / 2) * (‖x - x₀‖ ^ 2 + ‖y - y₀‖ ^ 2) at h2_rw
      linarith only [h2_rw]
    change u x t - v y t - φ (WithLp.toLp 2 (x, y)) - ψ t ≤ u x₀ t₀ - v y₀ t₀ - φ z₀ - ψ t₀ at h1'
    change ψ t ≤ ψ t₀ + dψ * (t - t₀) + δ * |t - t₀| at h3
    linarith only [h1', h2', h3]
  choose bs ds Xs Ys hds_b hbs_b hXs_b hYs_b hjet_us hjet_vs hquad_ns using hstep_n
  obtain ⟨⟨b₂, ⟨X, Y⟩⟩, -, σ, hσ_mono, hσ_lim⟩ :=
    ((isCompact_closedBall (0 : ℝ) B_bd).prod ((isCompact_closedBall (0 : E →L[ℝ] E) M).prod
      (isCompact_closedBall (0 : E →L[ℝ] E) M))).tendsto_subseq
      (x := fun n ↦ (bs n, (Xs n, Ys n))) fun n ↦
        ⟨by simpa [mem_closedBall, dist_zero_right] using hbs_b n,
         ⟨by simpa [mem_closedBall, dist_zero_right] using hXs_b n,
          by simpa [mem_closedBall, dist_zero_right] using hYs_b n⟩⟩
  have hb_lim := (continuous_fst.tendsto _).comp hσ_lim
  have hX_lim := ((continuous_fst.comp continuous_snd).tendsto _).comp hσ_lim
  have hY_lim := ((continuous_snd.comp continuous_snd).tendsto _).comp hσ_lim
  have hδ_lim : Tendsto (fun j ↦ 1 / ((σ j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ_mono.tendsto_atTop
  have hd_lim : Tendsto (fun j ↦ ds (σ j)) atTop (𝓝 0) :=
    (squeeze_zero_norm (fun n ↦ by simpa [Real.norm_eq_abs] using hds_b n)
      tendsto_one_div_add_atTop_nhds_zero_nat).comp hσ_mono.tendsto_atTop
  refine ⟨b₂ + dψ, b₂, X, Y, by ring,
    mem_closedParabolicUpperSemijet_of_tendsto hx₀ ht₀ (fun j ↦ hjet_us (σ j))
      tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
      (by simpa using (hb_lim.add hd_lim).add tendsto_const_nhds) tendsto_const_nhds
      (by simpa using hX_lim.add (hδ_lim.smul tendsto_const_nhds)),
    mem_closedParabolicLowerSemijet_of_tendsto hy₀ ht₀ (fun j ↦ hjet_vs (σ j))
      tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds hb_lim tendsto_const_nhds
      (by simpa using hY_lim.sub (hδ_lim.smul tendsto_const_nhds)),
    fun ξ η ↦ ?_⟩
  have hlim_q : Tendsto (fun j ↦ ⟪Xs (σ j) ξ, ξ⟫_ℝ - ⟪Ys (σ j) η, η⟫_ℝ) atTop
      (𝓝 (⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ)) :=
    ((((ContinuousLinearMap.apply ℝ E ξ).continuous.tendsto X).comp hX_lim).inner
      tendsto_const_nhds).sub
      ((((ContinuousLinearMap.apply ℝ E η).continuous.tendsto Y).comp hY_lim).inner
        tendsto_const_nhds)
  have hB_quad : ⟪(A + τ⁻¹ • (A.comp A)) (WithLp.toLp 2 (ξ, η)), WithLp.toLp 2 (ξ, η)⟫_ℝ =
      ⟪A (WithLp.toLp 2 (ξ, η)), WithLp.toLp 2 (ξ, η)⟫_ℝ +
        τ⁻¹ * ‖A (WithLp.toLp 2 (ξ, η))‖ ^ 2 := by
    rw [show (A + τ⁻¹ • (A.comp A)) (WithLp.toLp 2 (ξ, η)) =
        A (WithLp.toLp 2 (ξ, η)) + τ⁻¹ • A (A (WithLp.toLp 2 (ξ, η))) from rfl,
      inner_add_left, real_inner_smul_left, ← real_inner_self_eq_norm_sq,
      show ⟪A (A (WithLp.toLp 2 (ξ, η))), WithLp.toLp 2 (ξ, η)⟫_ℝ =
        ⟪A (WithLp.toLp 2 (ξ, η)), A (WithLp.toLp 2 (ξ, η))⟫_ℝ from hA _ _]
  rw [hB_quad]
  exact ⟨ge_of_tendsto hlim_q (.of_forall fun j ↦ (hquad_ns (σ j) ξ η).1),
    le_of_tendsto hlim_q (.of_forall fun j ↦ (hquad_ns (σ j) ξ η).2)⟩

/-- Parabolic Crandall–Ishii theorem on sums for compact spatial domains `Ω₁, Ω₂`. -/
theorem parabolic_crandall_ishii_closed_of_isCompact {d : ℕ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))} (hΩ₁ : IsCompact Ω₁) (hΩ₂ : IsCompact Ω₂)
    {I : Set ℝ} (hI : IsOpen I) {u v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu : UpperSemicontinuousOn (Function.uncurry u) (Ω₁ ×ˢ I))
    (hv : LowerSemicontinuousOn (Function.uncurry v) (Ω₂ ×ˢ I))
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ} {ψ : ℝ → ℝ}
    {x₀ y₀ : EuclideanSpace ℝ (Fin d)} {t₀ dψ τ r₁ r₂ : ℝ}
    (hx₀ : x₀ ∈ Ω₁) (hy₀ : y₀ ∈ Ω₂) (ht₀ : t₀ ∈ I) (hτ : 0 < τ)
    (hφ : ContDiffAt ℝ 2 φ (WithLp.toLp 2 (x₀, y₀))) (hψ : HasDerivAt ψ dψ t₀)
    (hmax : IsLocalMaxOn
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ ↦
        u z.1 z.2.2 - v z.2.1 z.2.2 - φ (WithLp.toLp 2 (z.1, z.2.1)) - ψ z.2.2)
      (Ω₁ ×ˢ Ω₂ ×ˢ I) (x₀, y₀, t₀))
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hbd_u : ∀ R > 0, ∃ C₁ : ℝ, ParabolicTimeUpperJetBound Ω₁ I u x₀ t₀
      (WithLp.ofLp (∇ φ (WithLp.toLp 2 (x₀, y₀)))).1 r₁ R C₁)
    (hbd_v : ∀ R > 0, ∃ C₂ : ℝ, ParabolicTimeLowerJetBound Ω₂ I v y₀ t₀
      (-(WithLp.ofLp (∇ φ (WithLp.toLp 2 (x₀, y₀)))).2) r₂ R C₂) :
    ∃ (b₁ b₂ : ℝ) (X Y : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      b₁ - b₂ = dψ ∧
      (b₁, (WithLp.ofLp (∇ φ (WithLp.toLp 2 (x₀, y₀)))).1, X) ∈
        closedParabolicUpperSemijet Ω₁ I u x₀ t₀ ∧
      (b₂, -(WithLp.ofLp (∇ φ (WithLp.toLp 2 (x₀, y₀)))).2, Y) ∈
        closedParabolicLowerSemijet Ω₂ I v y₀ t₀ ∧
      ∀ ξ η : EuclideanSpace ℝ (Fin d),
        -(τ + ‖hessianOperator φ (WithLp.toLp 2 (x₀, y₀))‖) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤
          ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ∧
        ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ≤
          ⟪(hessianOperator φ (WithLp.toLp 2 (x₀, y₀)) +
            τ⁻¹ • (hessianOperator φ (WithLp.toLp 2 (x₀, y₀))).comp
              (hessianOperator φ (WithLp.toLp 2 (x₀, y₀))))
            (WithLp.toLp 2 (ξ, η)), WithLp.toLp 2 (ξ, η)⟫_ℝ :=
  let _ : LocallyCompactSpace Ω₁ := hΩ₁.isClosed.locallyCompactSpace
  let _ : LocallyCompactSpace Ω₂ := hΩ₂.isClosed.locallyCompactSpace
  parabolic_crandall_ishii_closed hI hu hv hx₀ hy₀ ht₀ hτ hφ hψ hmax hr₁ hr₂ hbd_u hbd_v

/-- Parabolic Crandall–Ishii theorem on sums for closed spatial domains `Ω₁, Ω₂`. -/
theorem parabolic_crandall_ishii_closed_of_isClosed {d : ℕ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))} (hΩ₁ : IsClosed Ω₁) (hΩ₂ : IsClosed Ω₂)
    {I : Set ℝ} (hI : IsOpen I) {u v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu : UpperSemicontinuousOn (Function.uncurry u) (Ω₁ ×ˢ I))
    (hv : LowerSemicontinuousOn (Function.uncurry v) (Ω₂ ×ˢ I))
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ} {ψ : ℝ → ℝ}
    {x₀ y₀ : EuclideanSpace ℝ (Fin d)} {t₀ dψ τ r₁ r₂ : ℝ}
    (hx₀ : x₀ ∈ Ω₁) (hy₀ : y₀ ∈ Ω₂) (ht₀ : t₀ ∈ I) (hτ : 0 < τ)
    (hφ : ContDiffAt ℝ 2 φ (WithLp.toLp 2 (x₀, y₀))) (hψ : HasDerivAt ψ dψ t₀)
    (hmax : IsLocalMaxOn
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ ↦
        u z.1 z.2.2 - v z.2.1 z.2.2 - φ (WithLp.toLp 2 (z.1, z.2.1)) - ψ z.2.2)
      (Ω₁ ×ˢ Ω₂ ×ˢ I) (x₀, y₀, t₀))
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hbd_u : ∀ R > 0, ∃ C₁ : ℝ, ParabolicTimeUpperJetBound Ω₁ I u x₀ t₀
      (WithLp.ofLp (∇ φ (WithLp.toLp 2 (x₀, y₀)))).1 r₁ R C₁)
    (hbd_v : ∀ R > 0, ∃ C₂ : ℝ, ParabolicTimeLowerJetBound Ω₂ I v y₀ t₀
      (-(WithLp.ofLp (∇ φ (WithLp.toLp 2 (x₀, y₀)))).2) r₂ R C₂) :
    ∃ (b₁ b₂ : ℝ) (X Y : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      b₁ - b₂ = dψ ∧
      (b₁, (WithLp.ofLp (∇ φ (WithLp.toLp 2 (x₀, y₀)))).1, X) ∈
        closedParabolicUpperSemijet Ω₁ I u x₀ t₀ ∧
      (b₂, -(WithLp.ofLp (∇ φ (WithLp.toLp 2 (x₀, y₀)))).2, Y) ∈
        closedParabolicLowerSemijet Ω₂ I v y₀ t₀ ∧
      ∀ ξ η : EuclideanSpace ℝ (Fin d),
        -(τ + ‖hessianOperator φ (WithLp.toLp 2 (x₀, y₀))‖) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤
          ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ∧
        ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ≤
          ⟪(hessianOperator φ (WithLp.toLp 2 (x₀, y₀)) +
            τ⁻¹ • (hessianOperator φ (WithLp.toLp 2 (x₀, y₀))).comp
              (hessianOperator φ (WithLp.toLp 2 (x₀, y₀))))
            (WithLp.toLp 2 (ξ, η)), WithLp.toLp 2 (ξ, η)⟫_ℝ :=
  let _ : LocallyCompactSpace Ω₁ := hΩ₁.locallyCompactSpace
  let _ : LocallyCompactSpace Ω₂ := hΩ₂.locallyCompactSpace
  parabolic_crandall_ishii_closed hI hu hv hx₀ hy₀ ht₀ hτ hφ hψ hmax hr₁ hr₂ hbd_u hbd_v

/-- Parabolic Crandall–Ishii theorem on sums for open spatial domains `Ω₁, Ω₂`. -/
theorem parabolic_crandall_ishii_closed_of_isOpen {d : ℕ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))} (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    {I : Set ℝ} (hI : IsOpen I) {u v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu : UpperSemicontinuousOn (Function.uncurry u) (Ω₁ ×ˢ I))
    (hv : LowerSemicontinuousOn (Function.uncurry v) (Ω₂ ×ˢ I))
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ} {ψ : ℝ → ℝ}
    {x₀ y₀ : EuclideanSpace ℝ (Fin d)} {t₀ dψ τ r₁ r₂ : ℝ}
    (hx₀ : x₀ ∈ Ω₁) (hy₀ : y₀ ∈ Ω₂) (ht₀ : t₀ ∈ I) (hτ : 0 < τ)
    (hφ : ContDiffAt ℝ 2 φ (WithLp.toLp 2 (x₀, y₀))) (hψ : HasDerivAt ψ dψ t₀)
    (hmax : IsLocalMaxOn
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ ↦
        u z.1 z.2.2 - v z.2.1 z.2.2 - φ (WithLp.toLp 2 (z.1, z.2.1)) - ψ z.2.2)
      (Ω₁ ×ˢ Ω₂ ×ˢ I) (x₀, y₀, t₀))
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hbd_u : ∀ R > 0, ∃ C₁ : ℝ, ParabolicTimeUpperJetBound Ω₁ I u x₀ t₀
      (WithLp.ofLp (∇ φ (WithLp.toLp 2 (x₀, y₀)))).1 r₁ R C₁)
    (hbd_v : ∀ R > 0, ∃ C₂ : ℝ, ParabolicTimeLowerJetBound Ω₂ I v y₀ t₀
      (-(WithLp.ofLp (∇ φ (WithLp.toLp 2 (x₀, y₀)))).2) r₂ R C₂) :
    ∃ (b₁ b₂ : ℝ) (X Y : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      b₁ - b₂ = dψ ∧
      (b₁, (WithLp.ofLp (∇ φ (WithLp.toLp 2 (x₀, y₀)))).1, X) ∈
        closedParabolicUpperSemijet Ω₁ I u x₀ t₀ ∧
      (b₂, -(WithLp.ofLp (∇ φ (WithLp.toLp 2 (x₀, y₀)))).2, Y) ∈
        closedParabolicLowerSemijet Ω₂ I v y₀ t₀ ∧
      ∀ ξ η : EuclideanSpace ℝ (Fin d),
        -(τ + ‖hessianOperator φ (WithLp.toLp 2 (x₀, y₀))‖) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤
          ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ∧
        ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ≤
          ⟪(hessianOperator φ (WithLp.toLp 2 (x₀, y₀)) +
            τ⁻¹ • (hessianOperator φ (WithLp.toLp 2 (x₀, y₀))).comp
              (hessianOperator φ (WithLp.toLp 2 (x₀, y₀))))
            (WithLp.toLp 2 (ξ, η)), WithLp.toLp 2 (ξ, η)⟫_ℝ :=
  let _ : LocallyCompactSpace Ω₁ := hΩ₁.locallyCompactSpace
  let _ : LocallyCompactSpace Ω₂ := hΩ₂.locallyCompactSpace
  parabolic_crandall_ishii_closed hI hu hv hx₀ hy₀ ht₀ hτ hφ hψ hmax hr₁ hr₂ hbd_u hbd_v

end MainTheorem

/-! ### Section 5: Positive Boundary Witness and Sharpness Counterexample -/

section Witnesses

/-- **Positive boundary witness** on `EuclideanSpace ℝ (Fin 2)`: on the closed unit disk
`B = closedBall 0 1` and `I = Ioo 0 2`, `u(x, t) = ⟪e₀, x⟫ + t` and `v(y, t) = -⟪e₀, y⟫` with
`φ = 0` and `ψ(t) = t` attain a boundary maximum at `(e₀, e₀, 1)` where `e₀ = (1, 0)`. Applying
`parabolic_crandall_ishii_closed_of_isCompact` yields `b₁, b₂, X, Y` with `b₁ - b₂ = 1`, closed
parabolic semijet memberships at `(e₀, 1)`, and `-(‖ξ‖² + ‖η‖²) ≤ ⟪X ξ, ξ⟫ - ⟪Y η, η⟫ ≤ 0`. -/
theorem witness_parabolic_crandall_ishii_closed_boundary :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let B : Set E₂ := closedBall 0 1
    let I : Set ℝ := Set.Ioo 0 2
    let e₀ : E₂ := EuclideanSpace.single 0 1
    let u : E₂ → ℝ → ℝ := fun x t ↦ ⟪e₀, x⟫_ℝ + t
    let v : E₂ → ℝ → ℝ := fun y _ ↦ -⟪e₀, y⟫_ℝ
    ∃ (b₁ b₂ : ℝ) (X Y : E₂ →L[ℝ] E₂),
      b₁ - b₂ = 1 ∧
      (b₁, (0 : E₂), X) ∈ closedParabolicUpperSemijet B I u e₀ 1 ∧
      (b₂, (0 : E₂), Y) ∈ closedParabolicLowerSemijet B I v e₀ 1 ∧
      ∀ ξ η : E₂, -(‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤ ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ∧
        ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ≤ 0 := by
  intro E₂ B I e₀ u v
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e₀]
    nlinarith [norm_nonneg e₀]
  have he₀_mem : e₀ ∈ B := by simp [B, mem_closedBall, dist_zero_right, he₀_norm]
  have hmax : IsLocalMaxOn
      (fun z : E₂ × E₂ × ℝ ↦ u z.1 z.2.2 - v z.2.1 z.2.2 - (0 : ℝ) - z.2.2)
      (B ×ˢ B ×ˢ I) (e₀, e₀, 1) := eventually_nhdsWithin_of_forall fun z hz ↦ by
    have hle : ∀ w ∈ B, ⟪e₀, w⟫_ℝ ≤ 1 := fun w hw ↦ (real_inner_le_norm e₀ w).trans <| by
      rw [he₀_norm, one_mul]; simpa [B, mem_closedBall, dist_zero_right] using hw
    have hself : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
    simp only [u, v, hself]; linarith [hle z.1 hz.1, hle z.2.1 hz.2.1]
  have hgrad0 : ∇ (fun _ : WithLp 2 (E₂ × E₂) ↦ (0 : ℝ)) (WithLp.toLp 2 (e₀, e₀)) = 0 := by
    rw [gradient, fderiv_const_apply, map_zero]
  have hhess0 : hessianOperator (fun _ : WithLp 2 (E₂ × E₂) ↦ (0 : ℝ))
      (WithLp.toLp 2 (e₀, e₀)) = 0 := by
    rw [← TauCeti.fderiv_gradient, show ∇ (fun _ : WithLp 2 (E₂ × E₂) ↦ (0 : ℝ)) = fun _ ↦ 0 from
      funext fun _ ↦ by rw [gradient, fderiv_const_apply, map_zero], fderiv_const_apply]
  have hbd_u : ∀ R > 0, ∃ C₁ : ℝ, ParabolicTimeUpperJetBound B I u e₀ 1
      (WithLp.ofLp (∇ (fun _ : WithLp 2 (E₂ × E₂) ↦ (0 : ℝ)) (WithLp.toLp 2 (e₀, e₀)))).1
      1 R C₁ := fun _ _ ↦ ⟨1, parabolicTimeUpperJetBound_iff.mpr fun _ _ _ ht _ _ _ _ _ _ _ _ hj ↦
    (abs_le.mp (abs_le_of_mem_parabolicUpperSemijet_of_time_lipschitz (L_t := 1)
      (by rw [isOpen_Ioo.interior_eq]; exact ht) hj ⟨1, zero_lt_one, fun s _ ↦ by
        simp only [u, add_sub_add_left_eq_sub, one_mul, le_refl]⟩)).2⟩
  have hbd_v : ∀ R > 0, ∃ C₂ : ℝ, ParabolicTimeLowerJetBound B I v e₀ 1
      (-(WithLp.ofLp (∇ (fun _ : WithLp 2 (E₂ × E₂) ↦ (0 : ℝ)) (WithLp.toLp 2 (e₀, e₀)))).2)
      1 R C₂ := fun _ _ ↦ ⟨0, parabolicTimeLowerJetBound_iff.mpr fun _ _ _ ht _ _ _ _ _ _ _ _ hj ↦
    by linarith [(abs_le.mp (abs_le_of_mem_parabolicLowerSemijet_of_time_lipschitz (L_t := 0)
      (by rw [isOpen_Ioo.interior_eq]; exact ht) hj ⟨1, zero_lt_one, fun s _ ↦ by simp [v]⟩)).1]⟩
  obtain ⟨b₁, b₂, X, Y, hb, hX, hY, hq⟩ := parabolic_crandall_ishii_closed_of_isCompact (Ω₁ := B)
    (Ω₂ := B) (I := I) (isCompact_closedBall (0 : E₂) 1) (isCompact_closedBall (0 : E₂) 1)
    isOpen_Ioo (u := u) (v := v)
    ((show Continuous (fun q : E₂ × ℝ ↦ ⟪e₀, q.1⟫_ℝ + q.2) by
      fun_prop).upperSemicontinuous.upperSemicontinuousOn _)
    ((show Continuous (fun q : E₂ × ℝ ↦ -⟪e₀, q.1⟫_ℝ) by
      fun_prop).lowerSemicontinuous.lowerSemicontinuousOn _)
    he₀_mem he₀_mem ⟨zero_lt_one, by norm_num⟩ one_pos (φ := fun _ ↦ (0 : ℝ))
    contDiffAt_const (hasDerivAt_id 1) hmax one_pos one_pos hbd_u hbd_v
  rw [hgrad0] at hX hY
  simp only [WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero, neg_zero] at hX hY
  rw [hhess0] at hq
  exact ⟨b₁, b₂, X, Y, hb, hX, hY, fun ξ η ↦ by simpa using hq ξ η⟩

private lemma eq_deriv_of_mem_parabolicUpperSemijet_spatial_const {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {I : Set ℝ} {f : ℝ → ℝ}
    {x p : E} {t b d : ℝ} {X : E →L[ℝ] E} (ht : t ∈ interior I) (hd : HasDerivAt f d t)
    (hjet : (b, p, X) ∈ parabolicUpperSemijet Set.univ I (fun _ s ↦ f s) x t) : b = d := by
  have hI_nhds : I ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht
  have hbound := (mem_parabolicUpperSemijet_iff.mp hjet).2.2.2
  have hsign : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ ε > 0, σ * d ≤ σ * b + 2 * ε := fun σ hσ ε hε ↦ by
    have ht_lim : Tendsto (fun h : ℝ ↦ t + σ * h) (𝓝[>] 0) (𝓝 t) := by
      simpa using ((show Continuous fun h : ℝ ↦ t + σ * h by fun_prop).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hcurve : Tendsto (fun h : ℝ ↦ (x, t + σ * h)) (𝓝[>] 0) (𝓝[univ ×ˢ I] (x, t)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.prodMk_nhds ht_lim)
        ((ht_lim.eventually hI_nhds).mono fun _ hh ↦ ⟨mem_univ _, hh⟩)
    obtain ⟨_, hres⟩ := (by
      filter_upwards [self_mem_nhdsWithin, hcurve.eventually (hbound ε hε),
        ht_lim.eventually ((hasDerivAt_iff_isLittleO.mp hd).bound hε)] with h hh0 hj hf
      have hsub : t + σ * h - t = σ * h := by ring
      have habs : |σ * h| = h := by
        rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul, abs_of_pos hh0]
      simp only [sub_self, inner_zero_right, map_zero, norm_zero, zero_pow two_ne_zero,
        add_zero, hsub, habs] at hj
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hsub, habs, smul_eq_mul] at hf
      exact le_of_mul_le_mul_left
        (by nlinarith [(abs_le.mp hf).1] : h * (σ * d) ≤ h * (σ * b + 2 * ε)) hh0 :
      ∀ᶠ h : ℝ in 𝓝[>] 0, _).exists
    exact hres
  have hle : ∀ a c : ℝ, (∀ ε > 0, a ≤ c + 2 * ε) → a ≤ c := fun a c h ↦ by
    by_contra hlt; push Not at hlt; linarith [h ((a - c) / 4) (by linarith)]
  exact le_antisymm
    (by have := hle (-d) (-b) (fun ε hε ↦ by simpa using hsign (-1) (.inr rfl) ε hε); linarith)
    (hle d b (fun ε hε ↦ by simpa using hsign 1 (.inl rfl) ε hε))

private lemma hasDerivAt_sqrt_abs_sub_one {t : ℝ} (ht : t ≠ 1) :
    HasDerivAt (fun s : ℝ ↦ Real.sqrt |s - 1|)
      ((if 1 < t then (1 : ℝ) else -1) / (2 * Real.sqrt |t - 1|)) t := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hd : HasDerivAt (fun s ↦ Real.sqrt (1 - s)) ((-1 : ℝ) / (2 * Real.sqrt (1 - t))) t :=
      (h1.sqrt (sub_pos.mpr hlt).ne').congr_deriv (by ring)
    simp only [hlt.not_gt, ↓reduceIte, abs_of_neg (sub_neg.mpr hlt), neg_sub]
    exact hd.congr_of_eventuallyEq <| eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by
      dsimp only; rw [abs_of_neg (sub_neg.mpr hs), neg_sub]
  · have hd : HasDerivAt (fun s ↦ Real.sqrt (s - 1)) (1 / (2 * Real.sqrt (t - 1))) t :=
      (((hasDerivAt_id t).sub_const 1).sqrt (sub_pos.mpr hgt).ne').congr_deriv
        (by simp [div_eq_mul_inv, mul_comm])
    simp only [hgt, ↓reduceIte, abs_of_pos (sub_pos.mpr hgt)]
    exact hd.congr_of_eventuallyEq <| eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by
      dsimp only; rw [abs_of_pos (sub_pos.mpr hs)]

/-- **Sharpness emptiness lemma**: without the uniform local temporal slope bound (Condition (8.5)),
the closed parabolic upper semijet of `u(x, t) = √|t - 1|` on `ℝ² × (0, 2)` at `(0, 1)` is empty.
-/
theorem closedParabolicUpperSemijet_sqrt_abs_empty :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    closedParabolicUpperSemijet (Set.univ : Set E₂) (Set.Ioo (0 : ℝ) 2)
      (fun (_ : E₂) (t : ℝ) ↦ Real.sqrt |t - 1|) 0 1 = ∅ := by
  intro E₂; rw [Set.eq_empty_iff_forall_notMem]; rintro ⟨b, p, X⟩ hmem
  obtain ⟨-, -, -, xs, ts, bs, ps, Xs, hjet, _, hts, _, hbs, _, _⟩ :=
    mem_closedParabolicUpperSemijet_iff.mp hmem
  have hts_not_one : ∀ k, ts k ≠ 1 := fun k htk ↦ by
    have hbound := (mem_parabolicUpperSemijet_iff.mp (hjet k)).2.2.2 1 one_pos
    rw [htk] at hbound
    have ht_lim : Tendsto (fun h : ℝ ↦ 1 + h) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((show Continuous fun h : ℝ ↦ 1 + h by fun_prop).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hcurve : Tendsto (fun h : ℝ ↦ (xs k, 1 + h)) (𝓝[>] 0)
        (𝓝[univ ×ˢ Ioo (0 : ℝ) 2] (xs k, 1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.prodMk_nhds ht_lim)
        ((ht_lim.eventually (isOpen_Ioo.mem_nhds ⟨zero_lt_one, by norm_num⟩)).mono fun _ hh ↦
          ⟨mem_univ _, hh⟩)
    have hex : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧
        Real.sqrt |1 + h - 1| ≤ Real.sqrt |1 - 1| + bs k * (1 + h - 1) +
          ⟪ps k, xs k - xs k⟫_ℝ + (1 / 2 : ℝ) * ⟪Xs k (xs k - xs k), xs k - xs k⟫_ℝ +
          1 * (|1 + h - 1| + ‖xs k - xs k‖ ^ 2) ∧ h < 1 / ((bs k + 1) ^ 2 + 1) := by
      filter_upwards [self_mem_nhdsWithin, hcurve.eventually hbound,
        nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : 0 < 1 / ((bs k + 1) ^ 2 + 1)))]
        with h hh hle hlt; exact ⟨hh, hle, hlt⟩
    obtain ⟨h, hh_pos, hle, hsmall⟩ := hex.exists
    simp only [sub_self, inner_zero_right, map_zero, norm_zero, zero_pow two_ne_zero, add_zero,
      add_sub_cancel_left, abs_of_pos hh_pos, abs_zero, Real.sqrt_zero] at hle
    have hbs1 : 0 < bs k + 1 := by
      by_contra hle0; push Not at hle0
      linarith [Real.sqrt_pos.mpr hh_pos, mul_nonpos_of_nonpos_of_nonneg hle0 hh_pos.le]
    have hsq : h ≤ (bs k + 1) ^ 2 * h ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg h) (by linarith : Real.sqrt h ≤ (bs k + 1) * h) 2
      rwa [Real.sq_sqrt hh_pos.le, mul_pow] at this
    have hpos : 0 < (bs k + 1) ^ 2 + 1 := by positivity
    have h2 : (bs k + 1) ^ 2 * h < 1 :=
      ((mul_le_mul_of_nonneg_right (by linarith) hh_pos.le).trans_lt
        (mul_lt_mul_of_pos_left hsmall hpos)).trans_eq (mul_div_cancel₀ 1 hpos.ne')
    nlinarith
  have hprod : ∀ k, |bs k| * (2 * Real.sqrt |ts k - 1|) = 1 := fun k ↦ by
    have hbk := eq_deriv_of_mem_parabolicUpperSemijet_spatial_const
      (by rw [isOpen_Ioo.interior_eq]; exact (mem_parabolicUpperSemijet_iff.mp (hjet k)).2.1)
      (hasDerivAt_sqrt_abs_sub_one (hts_not_one k)) (hjet k)
    have hpos : 0 < 2 * Real.sqrt |ts k - 1| :=
      mul_pos two_pos (Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr (hts_not_one k))))
    rw [hbk, abs_div, abs_of_pos hpos, div_mul_cancel₀ _ hpos.ne']
    by_cases hgt : 1 < ts k <;> simp [hgt]
  have hlim : Tendsto (fun k ↦ |bs k| * (2 * Real.sqrt |ts k - 1|)) atTop (𝓝 0) := by
    simpa using hbs.abs.mul
      ((((hts.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs).sqrt).const_mul 2)
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hprod k).symm) hlim)

/-- **Sharpness counterexample without Condition (8.5)**: for `u(x, t) = √|t - 1|` and
`v(y, t) = 2 √|t - 1|` on `ℝ² × (0, 2)` with `φ = 0` and `ψ = 0`, all regularity and local-maximum
hypotheses of `parabolic_crandall_ishii_closed` hold at `(0, 0, 1)`, yet `u` violates
`ParabolicTimeUpperJetBound` for every `C₁ : ℝ` and no `(b₁, b₂, X, Y)` satisfies the conclusion
of `parabolic_crandall_ishii_closed`. -/
theorem witness_parabolic_crandall_ishii_closed_sharpness :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let I : Set ℝ := Set.Ioo 0 2
    let u : E₂ → ℝ → ℝ := fun _ t ↦ Real.sqrt |t - 1|
    let v : E₂ → ℝ → ℝ := fun _ t ↦ 2 * Real.sqrt |t - 1|
    UpperSemicontinuousOn (Function.uncurry u) (Set.univ ×ˢ I) ∧
      LowerSemicontinuousOn (Function.uncurry v) (Set.univ ×ˢ I) ∧
      IsLocalMaxOn
        (fun z : E₂ × E₂ × ℝ ↦ u z.1 z.2.2 - v z.2.1 z.2.2 - (0 : ℝ) - (0 : ℝ))
        (Set.univ ×ˢ Set.univ ×ˢ I) (0, 0, 1) ∧
      (∀ C₁ : ℝ, ¬ ParabolicTimeUpperJetBound Set.univ I u (0 : E₂) 1 0 1 1 C₁) ∧
      ¬ ∃ (b₁ b₂ : ℝ) (X Y : E₂ →L[ℝ] E₂),
        b₁ - b₂ = 0 ∧
        (b₁, (0 : E₂), X) ∈ closedParabolicUpperSemijet Set.univ I u 0 1 ∧
        (b₂, (0 : E₂), Y) ∈ closedParabolicLowerSemijet Set.univ I v 0 1 := by
  intro E₂ I u v
  have hmax : IsLocalMaxOn
      (fun z : E₂ × E₂ × ℝ ↦ u z.1 z.2.2 - v z.2.1 z.2.2 - (0 : ℝ) - (0 : ℝ))
      (univ ×ˢ univ ×ˢ I) (0, 0, 1) := Eventually.of_forall fun z ↦ by
    simp only [u, v, sub_self, abs_zero, Real.sqrt_zero, mul_zero, sub_zero]
    linarith [Real.sqrt_nonneg |z.2.2 - 1|]
  refine ⟨(show Continuous (fun q : E₂ × ℝ ↦ Real.sqrt |q.2 - 1|) by
      fun_prop).upperSemicontinuous.upperSemicontinuousOn _,
    (show Continuous (fun q : E₂ × ℝ ↦ 2 * Real.sqrt |q.2 - 1|) by
      fun_prop).lowerSemicontinuous.lowerSemicontinuousOn _, hmax, fun C₁ hbd ↦ ?_,
    fun ⟨b₁, _, X, _, _, hX, _⟩ ↦ ?_⟩
  · let K : ℝ := max C₁ 1; let δ : ℝ := min (1 / 2) (1 / (4 * (K + 1) ^ 2)); let t : ℝ := 1 + δ
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
    have ht_I : t ∈ I := ⟨by linarith, by linarith⟩
    have hd_f : HasDerivAt (fun s : ℝ ↦ Real.sqrt |s - 1|) (1 / (2 * Real.sqrt δ)) t :=
      (hasDerivAt_sqrt_abs_sub_one (by linarith : t ≠ 1)).congr_deriv
        (by simp [t, (by linarith : 1 < t), abs_of_pos hδ_pos])
    have hjet_t : (1 / (2 * Real.sqrt δ), (0 : E₂), (0 : E₂ →L[ℝ] E₂)) ∈
        parabolicUpperSemijet univ I u 0 t := by
      refine mem_parabolicUpperSemijet_of_touches_from_above (mem_univ _) ht_I
        (fun _ _ ↦ by simp) rfl (Eventually.of_forall fun _ ↦ le_rfl) fun ε hε ↦ ?_
      filter_upwards [(continuous_snd.tendsto ((0 : E₂), t)).eventually
        ((hasDerivAt_iff_isLittleO.mp hd_f).bound hε)] with z hz
      rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at hz
      simp only [u, sub_zero, inner_zero_left, zero_apply, mul_zero, add_zero]
      nlinarith [(abs_le.mp hz).2, mul_comm (z.2 - t) (1 / (2 * Real.sqrt δ)), sq_nonneg ‖z.1‖]
    have hsqrt_le : Real.sqrt δ ≤ 1 / (2 * (K + 1)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 * (K + 1)))]
      exact Real.sqrt_le_sqrt
        ((min_le_right _ _).trans_eq (by rw [div_pow, mul_pow, one_pow]; ring))
    have hslope_le := parabolicTimeUpperJetBound_iff.mp hbd 0 (mem_univ _) t ht_I
      (1 / (2 * Real.sqrt δ)) 0 0 (by simp)
      (by simpa only [t, add_sub_cancel_left, abs_of_pos hδ_pos] using hδ_le.trans_lt (by norm_num))
      (by
        simp only [u, sub_self, abs_zero, Real.sqrt_zero, sub_zero, t, add_sub_cancel_left,
          abs_of_pos hδ_pos, abs_of_nonneg (Real.sqrt_nonneg δ)]
        exact hsqrt_le.trans_lt (by rw [div_lt_one (by positivity)]; linarith [le_max_right C₁ 1]))
      (by simp) (by simp) hjet_t
    have h1 : K + 1 ≤ 1 / (2 * Real.sqrt δ) := by
      rw [le_div_iff₀ (mul_pos two_pos (Real.sqrt_pos.mpr hδ_pos))]
      calc (K + 1) * (2 * Real.sqrt δ) ≤ (K + 1) * (2 * (1 / (2 * (K + 1)))) := by gcongr
        _ = 1 := by field_simp [(by positivity : 0 < K + 1).ne']
    linarith [le_max_left C₁ 1]
  · have hemp := closedParabolicUpperSemijet_sqrt_abs_empty
    rw [Set.eq_empty_iff_forall_notMem] at hemp; exact hemp (b₁, 0, X) hX

end Witnesses

end TauCeti.PDE
