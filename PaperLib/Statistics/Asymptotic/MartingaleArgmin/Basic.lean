module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.PosDef

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Deterministic Quadratic Perturbation and First-Order Remainder Moduli

This module provides the deterministic analytical backbone for smoothness-minimal asymptotic
normality of quadratic martingale $M$-estimators:

1. Exact completing-the-square coercivity and minimizer perturbation bounds for quadratic objectives
   approximated uniformly on a closed ball.
2. Uniform vanishing Lipschitz moduli for first-order Taylor remainders of compactly parametrized
   differentiable mean functions with continuous gradients (zero second-derivative hypotheses).

## Main declarations

* `ProbabilityTheory.exists_pos_mul_sq_le_inner_toEuclideanLin`,
  `ProbabilityTheory.quadObj_sub_min_eq`,
  `ProbabilityTheory.mul_sq_norm_sub_inv_toEuclideanLin_le_of_quad_approx`,
  `ProbabilityTheory.norm_sub_inv_toEuclideanLin_le_of_quad_approx`.
* `ProbabilityTheory.exists_vanishing_lipschitz_modulus_of_hasGradientAt`,
  `ProbabilityTheory.exists_vanishing_lipschitz_modulus_of_differentiableOn`.
-/

public section

open Filter Matrix Set Topology
open scoped MatrixOrder RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Deterministic Quadratic Coercivity and Exact Minimizer Perturbation -/

section DeterministicQuadraticPerturbation

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every positive-definite real matrix `M` is strictly coercive on `EuclideanSpace ℝ ι`: there
exists `c > 0` such that `c * ‖v‖ ^ 2 ≤ ⟪v, M.toEuclideanLin v⟫` for all `v`. -/
theorem exists_pos_mul_sq_le_inner_toEuclideanLin {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : EuclideanSpace ℝ ι, c * ‖v‖ ^ 2 ≤ ⟪v, M.toEuclideanLin v⟫ := by
  let S : Matrix ι ι ℝ := CFC.sqrt M
  let C : ℝ := ‖S⁻¹.toEuclideanLin.toContinuousLinearMap‖ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C⁻¹ ^ 2, by positivity, fun v ↦ ?_⟩
  have hinner : ⟪v, M.toEuclideanLin v⟫ = ‖S.toEuclideanLin v‖ ^ 2 := by
    have hprod : Sᴴ * (1 : Matrix ι ι ℝ) * S = M := by
      rw [Matrix.mul_one, hM.posDef_cfc_sqrt.isHermitian.eq,
        CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg]
    have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin S (1 : Matrix ι ι ℝ) v
    have h1_id : (1 : Matrix ι ι ℝ).toEuclideanLin (S.toEuclideanLin v) = S.toEuclideanLin v := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hprod, h1_id, real_inner_self_eq_norm_sq] at h1; exact h1.symm
  have hv_rec : S⁻¹.toEuclideanLin (S.toEuclideanLin v) = v := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [show S⁻¹ * S = 1 from hM.inv_cfc_sqrt_mul_cfc_sqrt, Matrix.one_mulVec, WithLp.toLp_ofLp]
  have hv_le : ‖v‖ ≤ C * ‖S.toEuclideanLin v‖ := by
    have hop := S⁻¹.toEuclideanLin.toContinuousLinearMap.le_opNorm (S.toEuclideanLin v)
    rw [LinearMap.coe_toContinuousLinearMap', hv_rec] at hop
    exact hop.trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (norm_nonneg _))
  have hsq : ‖v‖ ^ 2 ≤ C ^ 2 * ‖S.toEuclideanLin v‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hv_le 2
  rw [hinner]
  have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg C⁻¹)
  rwa [show C⁻¹ ^ 2 * (C ^ 2 * ‖S.toEuclideanLin v‖ ^ 2) = ‖S.toEuclideanLin v‖ ^ 2 by
    field_simp [hC_pos.ne']] at hmul

/-- **Exact completing-the-square identity** for `u ↦ ⟪u, M.toEuclideanLin u⟫ - 2 * ⟪W, u⟫` about
its unique minimizer `u_star := M⁻¹.toEuclideanLin W` when `M.PosDef`. -/
theorem quadObj_sub_min_eq {M : Matrix ι ι ℝ} (hM : M.PosDef) (W u : EuclideanSpace ℝ ι) :
    (⟪u, M.toEuclideanLin u⟫ - 2 * ⟪W, u⟫) -
        (⟪M⁻¹.toEuclideanLin W, M.toEuclideanLin (M⁻¹.toEuclideanLin W)⟫ -
          2 * ⟪W, M⁻¹.toEuclideanLin W⟫) =
      ⟪u - M⁻¹.toEuclideanLin W, M.toEuclideanLin (u - M⁻¹.toEuclideanLin W)⟫ := by
  let u_star : EuclideanSpace ℝ ι := M⁻¹.toEuclideanLin W
  have hMu : M.toEuclideanLin u_star = W := by
    have hmul : M * M⁻¹ = 1 :=
      Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
    simp only [u_star, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hmul,
      Matrix.one_mulVec, WithLp.toLp_ofLp]
  have hsymm : ⟪u_star, M.toEuclideanLin u⟫ = ⟪W, u⟫ := by
    have hadj := LinearMap.adjoint_inner_left M.toEuclideanLin u_star u
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.isHermitian.eq, hMu] at hadj
    rw [real_inner_comm, hadj, real_inner_comm]
  change (⟪u, M.toEuclideanLin u⟫ - 2 * ⟪W, u⟫) -
      (⟪u_star, M.toEuclideanLin u_star⟫ - 2 * ⟪W, u_star⟫) =
    ⟪u - u_star, M.toEuclideanLin (u - u_star)⟫
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hMu, hsymm, real_inner_comm u W,
    real_inner_comm u_star W]
  ring

/-- **Deterministic quadratic minimizer perturbation bound (squared form)**: if `Q` uniformly
approximates `u ↦ ⟪u, M.toEuclideanLin u⟫ - 2 * ⟪W, u⟫` within `η` on `closedBall 0 R`, both
`u_star := M⁻¹.toEuclideanLin W` and `u_hat` lie in `closedBall 0 R`, and
`Q u_hat ≤ Q u_star + δ`, then `c * ‖u_hat - u_star‖ ^ 2 ≤ 2 * η + δ`. -/
theorem mul_sq_norm_sub_inv_toEuclideanLin_le_of_quad_approx {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {c R η δ : ℝ} (hcoerc : ∀ v : EuclideanSpace ℝ ι, c * ‖v‖ ^ 2 ≤ ⟪v, M.toEuclideanLin v⟫)
    {W u_hat : EuclideanSpace ℝ ι} {Q : EuclideanSpace ℝ ι → ℝ}
    (happrox : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
      |Q u - (⟪u, M.toEuclideanLin u⟫ - 2 * ⟪W, u⟫)| ≤ η)
    (hu_star : M⁻¹.toEuclideanLin W ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R)
    (hu_hat : u_hat ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R)
    (hmin : Q u_hat ≤ Q (M⁻¹.toEuclideanLin W) + δ) :
    c * ‖u_hat - M⁻¹.toEuclideanLin W‖ ^ 2 ≤ 2 * η + δ := by
  linarith [(abs_le.mp (happrox u_hat hu_hat)).1,
    (abs_le.mp (happrox (M⁻¹.toEuclideanLin W) hu_star)).2,
    quadObj_sub_min_eq hM W u_hat, hcoerc (u_hat - M⁻¹.toEuclideanLin W)]

/-- **Deterministic quadratic minimizer perturbation bound (norm form)**: under the hypotheses of
`ProbabilityTheory.mul_sq_norm_sub_inv_toEuclideanLin_le_of_quad_approx` with `0 < c`,
`‖u_hat - M⁻¹.toEuclideanLin W‖ ≤ Real.sqrt ((2 * η + δ) / c)`. -/
theorem norm_sub_inv_toEuclideanLin_le_of_quad_approx {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {c R η δ : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : EuclideanSpace ℝ ι, c * ‖v‖ ^ 2 ≤ ⟪v, M.toEuclideanLin v⟫)
    {W u_hat : EuclideanSpace ℝ ι} {Q : EuclideanSpace ℝ ι → ℝ}
    (happrox : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
      |Q u - (⟪u, M.toEuclideanLin u⟫ - 2 * ⟪W, u⟫)| ≤ η)
    (hu_star : M⁻¹.toEuclideanLin W ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R)
    (hu_hat : u_hat ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R)
    (hmin : Q u_hat ≤ Q (M⁻¹.toEuclideanLin W) + δ) :
    ‖u_hat - M⁻¹.toEuclideanLin W‖ ≤ Real.sqrt ((2 * η + δ) / c) :=
  Real.le_sqrt_of_sq_le ((le_div_iff₀ hc).mpr (by
    linarith [mul_sq_norm_sub_inv_toEuclideanLin_le_of_quad_approx hM hcoerc happrox hu_star
      hu_hat hmin]))

end DeterministicQuadraticPerturbation

/-! ### 2. Compact-Covariate First-Order Differentiable Mean-Function Wrapper -/

section ParametricVanishingModulus

/-- **Compact-covariate vanishing Lipschitz modulus for first-order differentiable mean functions
(`HasGradientAt` form)**: if `X` is compact, `θ ↦ μ_ext x θ` has gradient `f_ext x θ` on
`closedBall θ_bar ρ₀`, and `(x, θ) ↦ f_ext x θ` is jointly continuous on
`Set.univ ×ˢ closedBall θ_bar ρ₀`, then the first-order Taylor remainder
`h ↦ μ_ext x (θ_bar + h) - μ_ext x θ_bar - ⟪f_ext x θ_bar, h⟫` has a uniform vanishing Lipschitz
modulus `ω_mod r → 0` as `r → 0⁺` on `closedBall 0 r` (`r ∈ (0, ρ₀]`), requiring zero second
derivatives. -/
theorem exists_vanishing_lipschitz_modulus_of_hasGradientAt
    {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [Fintype ι]
    {μ_ext : X → EuclideanSpace ℝ ι → ℝ}
    {f_ext : X → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {θ_bar : EuclideanSpace ℝ ι} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hgrad : ∀ x : X, ∀ θ ∈ Metric.closedBall θ_bar ρ₀, HasGradientAt (μ_ext x) (f_ext x θ) θ)
    (hcont : ContinuousOn (Function.uncurry f_ext) (Set.univ ×ˢ Metric.closedBall θ_bar ρ₀)) :
    ∃ ω_mod : ℝ → ℝ, (∀ r, 0 ≤ ω_mod r) ∧ Tendsto ω_mod (𝓝[>] 0) (𝓝 0) ∧
      ∀ r ∈ Set.Ioc 0 ρ₀, ∀ x : X,
        ∀ h₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) r,
        ∀ h₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) r,
        |(μ_ext x (θ_bar + h₁) - μ_ext x θ_bar - ⟪f_ext x θ_bar, h₁⟫) -
          (μ_ext x (θ_bar + h₂) - μ_ext x θ_bar - ⟪f_ext x θ_bar, h₂⟫)| ≤
          ω_mod r * ‖h₁ - h₂‖ := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    let φ : X × EuclideanSpace ℝ ι → ℝ := fun p ↦ ‖f_ext p.1 (θ_bar + p.2) - f_ext p.1 θ_bar‖
    let K_r : ℝ → Set (X × EuclideanSpace ℝ ι) :=
      fun r ↦ Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ ι) (min (max r 0) ρ₀)
    let ω_mod : ℝ → ℝ := fun r ↦ sSup (φ '' K_r r)
    have hφ_cont : ContinuousOn φ (Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ ι) ρ₀) := by
      have hmap : MapsTo (fun p : X × EuclideanSpace ℝ ι ↦ (p.1, θ_bar + p.2))
          (Set.univ ×ˢ Metric.closedBall 0 ρ₀) (Set.univ ×ˢ Metric.closedBall θ_bar ρ₀) :=
        fun p hp ↦ ⟨trivial, by simpa [Metric.mem_closedBall, dist_eq_norm] using hp.2⟩
      have hmap0 : MapsTo (fun p : X × EuclideanSpace ℝ ι ↦ (p.1, θ_bar))
          (Set.univ ×ˢ Metric.closedBall 0 ρ₀) (Set.univ ×ˢ Metric.closedBall θ_bar ρ₀) :=
        fun _ _ ↦ ⟨trivial, Metric.mem_closedBall_self hρ₀.le⟩
      exact ((hcont.comp (continuous_fst.prodMk (continuous_const.add continuous_snd)).continuousOn
        hmap).sub (hcont.comp (continuous_fst.prodMk continuous_const).continuousOn hmap0)).norm
    have hK_sub : ∀ r, K_r r ⊆ Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ ι) ρ₀ :=
      fun r ↦ Set.prod_mono Subset.rfl (Metric.closedBall_subset_closedBall (min_le_right _ _))
    have hK_ne : ∀ r, (φ '' K_r r).Nonempty := fun r ↦
      ⟨0, (x₀, 0), ⟨trivial, Metric.mem_closedBall_self (le_min (le_max_right _ _) hρ₀.le)⟩,
        by simp [φ]⟩
    have hK_bdd : ∀ r, BddAbove (φ '' K_r r) := fun r ↦
      ((isCompact_univ.prod
        (isCompact_closedBall (0 : EuclideanSpace ℝ ι) _)).image_of_continuousOn
        (hφ_cont.mono (hK_sub r))).bddAbove
    refine ⟨ω_mod, fun r ↦ le_csSup (hK_bdd r) ⟨(x₀, 0),
      ⟨trivial, Metric.mem_closedBall_self (le_min (le_max_right _ _) hρ₀.le)⟩,
      by simp [φ]⟩, ?_, ?_⟩
    · rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
      have hopen : ∀ x : X, ∃ U ∈ 𝓝 x, ∃ δ > 0, ∀ x' ∈ U,
          ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) (min δ ρ₀), φ (x', h) ≤ ε / 2 :=
        fun x ↦ by
          obtain ⟨W, hW_nhds, hW⟩ :=
            (Metric.tendsto_nhds.mp (hφ_cont (x, 0) ⟨trivial, Metric.mem_closedBall_self hρ₀.le⟩)
              (ε / 2) (half_pos hε)).exists_mem
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hW_nhds
          obtain ⟨V, hV_nhds, hV_sub⟩ := hW_nhds
          rw [nhds_prod_eq, Filter.mem_prod_iff] at hV_nhds
          obtain ⟨U, hU, S, hS, hUS⟩ := hV_nhds
          obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hS
          refine ⟨U, hU, δ / 2, half_pos hδ_pos, fun x' hx' h hh ↦ ?_⟩
          have hmem_V : (x', h) ∈ V := hUS ⟨hx', hδ_ball (by
            rw [Metric.mem_ball]; exact (Metric.mem_closedBall.mp hh).trans_lt
              ((min_le_left _ _).trans_lt (half_lt_self hδ_pos)))⟩
          have hmem_dom : (x', h) ∈ Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ ι) ρ₀ :=
            ⟨trivial, Metric.closedBall_subset_closedBall (min_le_right _ _) hh⟩
          have hdist := hW (x', h) (hV_sub ⟨hmem_V, hmem_dom⟩)
          simp only [φ, add_zero, sub_self, norm_zero, Real.dist_eq, sub_zero,
            abs_of_nonneg (norm_nonneg _)] at hdist
          exact hdist.le
      choose U hU δ hδ_pos hU_bd using hopen
      obtain ⟨s, _, hs⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ ↦ hU x)
      let δ₀ : ℝ := s.inf' (by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have := hs (Set.mem_univ x₀); simp [hemp] at this) (fun x ↦ min (δ x) ρ₀)
      have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun x _ ↦ lt_min (hδ_pos x) hρ₀
      refine ⟨δ₀, hδ₀_pos, fun r hr_pos hr_lt ↦ ?_⟩
      have hr_le_δ₀ : min (max r 0) ρ₀ ≤ δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hr_lt
        exact (min_le_left _ _).trans (by rw [max_eq_left hr_pos.le]; exact hr_lt.le)
      have hsup_le : ω_mod r ≤ ε / 2 := csSup_le (hK_ne r) fun y hy ↦ by
        obtain ⟨⟨x', h⟩, ⟨_, hh⟩, rfl⟩ := hy
        obtain ⟨x, hx_s, hx'_U⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x'))
        exact hU_bd x x' hx'_U h (Metric.closedBall_subset_closedBall
          (hr_le_δ₀.trans (Finset.inf'_le _ hx_s)) hh)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_csSup (hK_bdd r) ⟨(x₀, 0),
        ⟨trivial, Metric.mem_closedBall_self (le_min (le_max_right _ _) hρ₀.le)⟩, by simp [φ]⟩)]
      linarith
    · rintro r ⟨hr_pos, hr_le⟩ x h₁ hh₁ h₂ hh₂
      let ψ : EuclideanSpace ℝ ι → ℝ :=
        fun h ↦ μ_ext x (θ_bar + h) - μ_ext x θ_bar - ⟪f_ext x θ_bar, h⟫
      have hderiv : ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) r,
          HasFDerivWithinAt ψ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι))
            (f_ext x (θ_bar + h) - f_ext x θ_bar)) (Metric.closedBall 0 r) h := fun h hh ↦ by
        have hθ : θ_bar + h ∈ Metric.closedBall θ_bar ρ₀ := by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
          exact (by simpa [Metric.mem_closedBall, dist_zero_right] using hh : ‖h‖ ≤ r).trans hr_le
        have h1 := ((hgrad x (θ_bar + h) hθ).hasFDerivAt.comp h
          ((hasFDerivAt_id h).const_add θ_bar)).sub_const (μ_ext x θ_bar)
        have h2 :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (f_ext x θ_bar)).hasFDerivAt (x := h)
        have h3 := (h1.sub h2).hasFDerivWithinAt (s := Metric.closedBall 0 r)
        convert h3 using 1
        · ext v; simp [ψ]
        · ext v; simp
      have hnorm_d : ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) r,
          ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι))
            (f_ext x (θ_bar + h) - f_ext x θ_bar)‖ ≤ ω_mod r := fun h hh ↦ by
        rw [LinearIsometryEquiv.norm_map]
        exact le_csSup (hK_bdd r) ⟨(x, h), ⟨trivial, by
          rwa [max_eq_left hr_pos.le, min_eq_left hr_le]⟩, rfl⟩
      simpa only [Real.norm_eq_abs] using
        (convex_closedBall (0 : EuclideanSpace ℝ ι) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
          hderiv hnorm_d hh₂ hh₁
  · have : IsEmpty X := not_nonempty_iff.mp hne
    exact ⟨fun _ ↦ 0, fun _ ↦ le_rfl, tendsto_const_nhds, fun _ _ x ↦ IsEmpty.elim this x⟩

/-- **Compact-covariate vanishing Lipschitz modulus (`DifferentiableAt` + `gradient` form)**:
equivalent wrapper for `exists_vanishing_lipschitz_modulus_of_hasGradientAt` stated directly in
terms of `DifferentiableAt` and `gradient`. -/
theorem exists_vanishing_lipschitz_modulus_of_differentiableOn
    {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [Fintype ι]
    {μ_ext : X → EuclideanSpace ℝ ι → ℝ}
    {f_ext : X → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {θ_bar : EuclideanSpace ℝ ι} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hdiff : ∀ x : X, ∀ θ ∈ Metric.closedBall θ_bar ρ₀, DifferentiableAt ℝ (μ_ext x) θ)
    (hgrad_eq : ∀ x : X, ∀ θ ∈ Metric.closedBall θ_bar ρ₀, gradient (μ_ext x) θ = f_ext x θ)
    (hcont : ContinuousOn (Function.uncurry f_ext) (Set.univ ×ˢ Metric.closedBall θ_bar ρ₀)) :
    ∃ ω_mod : ℝ → ℝ, (∀ r, 0 ≤ ω_mod r) ∧ Tendsto ω_mod (𝓝[>] 0) (𝓝 0) ∧
      ∀ r ∈ Set.Ioc 0 ρ₀, ∀ x : X,
        ∀ h₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) r,
        ∀ h₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) r,
        |(μ_ext x (θ_bar + h₁) - μ_ext x θ_bar - ⟪f_ext x θ_bar, h₁⟫) -
          (μ_ext x (θ_bar + h₂) - μ_ext x θ_bar - ⟪f_ext x θ_bar, h₂⟫)| ≤
          ω_mod r * ‖h₁ - h₂‖ :=
  exists_vanishing_lipschitz_modulus_of_hasGradientAt hρ₀
    (fun x θ hθ ↦ hgrad_eq x θ hθ ▸ (hdiff x θ hθ).hasGradientAt) hcont

end ParametricVanishingModulus

end ProbabilityTheory
