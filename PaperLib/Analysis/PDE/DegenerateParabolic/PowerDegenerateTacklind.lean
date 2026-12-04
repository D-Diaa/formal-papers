module

public import PaperLib.Analysis.PDE.DegenerateParabolic.PowerDegenerate
public import PaperLib.Analysis.PDE.DegenerateParabolic.TacklindWeight
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.PDE.DegenerateParabolic.TacklindUniqueness
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Täcklind Uniqueness for Power-Law Degenerate Parabolic Equations (`0 ≤ α ≤ 1`)

This module specializes the half-space Kamynin–Khimchenko / Täcklind uniqueness theorem
`PaperLib.DegenerateParabolic.eq_of_parabolicOp_eq_of_linear_growth_halfspace` to one-dimensional
power-law degenerate parabolic equations
`(\mathcal{P}_{a, \alpha} u)(\tau, y) = \partial_\tau u(\tau, y)`
`- a y^{2\alpha} \partial_{yy} u(\tau, y) = 0`
on `[0, T] × [0, ∞)` when `0 ≤ α ≤ 1`. In this regime the diffusion coefficient satisfies
`0 ≤ a y^{2α} ≤ a (y² + 1)`, so solutions are unique in the log-radial Tikhonov–Täcklind growth
class `PaperLib.DegenerateParabolic.HasOneDimLogTacklindGrowthOn`—a strictly wider growth class
than the uniform sublinear class `HasSublinearGrowthOn` required when `α > 1`.

## Main declarations

* `PaperLib.DegenerateParabolic.HasOneDimLogTacklindGrowthOn`,
  `PaperLib.DegenerateParabolic.hasOneDimLogTacklindGrowthOn_def`: one-dimensional log-radial
  Tikhonov–Täcklind spatial growth on `[0, T] × [0, ∞)`.
* `PaperLib.DegenerateParabolic.eq_of_powerDegenerateOp_eq_of_le_one`: uniqueness for classical
  solutions of `powerDegenerateOp a α u = 0` on `[0, T] × [0, ∞)` with `a > 0` and `0 ≤ α ≤ 1` in
  `HasOneDimLogTacklindGrowthOn`.

## References

* D. G. Aronson and P. Besala, *Uniqueness of solutions of the Cauchy problem for parabolic
  equations*, J. Math. Anal. Appl. 13 (1966), 516–526, doi:10.1016/0022-247x(66)90046-1.
* S. Eidelman, S. Kamin, and F. Porper, *Uniqueness of solutions of the Cauchy problem for
  parabolic equations degenerating at infinity*, Asymptot. Anal. 22 (2000), 349–358,
  doi:10.3233/asy-2000-388.
* E. Ekström and J. Tysk, *Bubbles, convexity and the Black–Scholes equation*, Ann. Appl. Probab.
  19 (2009), 1369–1384, doi:10.1214/08-aap579.
* O. A. Oleĭnik and E. V. Radkevič, *Second Order Equations with Nonnegative Characteristic Form*,
  Springer, 1973, doi:10.1007/978-1-4684-8965-1.
-/

public section

noncomputable section

open Filter Set Real
open scoped Topology

namespace PaperLib.DegenerateParabolic

section PowerDegenerateLeOne

/-- One-dimensional log-radial Tikhonov–Täcklind growth on `[0, T] × [0, ∞)`:
`|u τ y| ≤ C * exp(ρ(y) * h(ρ(y)))` for all `τ ∈ [0, T]` and `y ≥ 0`, where
`ρ(y) = log √(y² + e²)`. -/
def HasOneDimLogTacklindGrowthOn (u : ℝ → ℝ → ℝ) (T : ℝ) (h : ℝ → ℝ) : Prop :=
  ∃ C > 0, ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, 0 ≤ y →
    |u τ y| ≤ C * Real.exp (Real.log (Real.sqrt (y ^ 2 + Real.exp 2)) *
      h (Real.log (Real.sqrt (y ^ 2 + Real.exp 2))))

theorem hasOneDimLogTacklindGrowthOn_def (u : ℝ → ℝ → ℝ) (T : ℝ) (h : ℝ → ℝ) :
    HasOneDimLogTacklindGrowthOn u T h =
      (∃ C > 0, ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, 0 ≤ y →
        |u τ y| ≤ C * Real.exp (Real.log (Real.sqrt (y ^ 2 + Real.exp 2)) *
          h (Real.log (Real.sqrt (y ^ 2 + Real.exp 2))))) := by
  rfl

/-- **Täcklind Uniqueness for Power-Law Degenerate Equations with `0 ≤ α ≤ 1`**: when `a > 0`
and `0 ≤ α ≤ 1`, the diffusion coefficient `a y^{2α} ≤ a (y² + 1)` grows at most quadratically at
infinity, so any two classical solutions of `powerDegenerateOp a α u = 0` on `[0, T] × [0, ∞)`
agreeing at `τ = 0` and `y = 0` and belonging to `HasOneDimLogTacklindGrowthOn · T h` for a
Täcklind function `h` are equal identically on `[0, T] × [0, ∞)`. -/
theorem eq_of_powerDegenerateOp_eq_of_le_one {a α T : ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (ha : 0 < a) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hh : IsTacklindFunction h)
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (Icc 0 T ×ˢ Ici 0))
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (Icc 0 T ×ˢ Ici 0))
    (hu₁_c2 : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u₁ τ) y)
    (hu₂_c2 : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u₂ τ) y)
    (hu₁_diff : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u₁ s y) τ)
    (hu₂_diff : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u₂ s y) τ)
    (hu₁_pde : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp a α u₁ τ y = 0)
    (hu₂_pde : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp a α u₂ τ y = 0)
    (hinit : ∀ ⦃y⦄, 0 ≤ y → u₁ 0 y = u₂ 0 y)
    (hbdry : ∀ ⦃τ⦄, τ ∈ Icc 0 T → u₁ τ 0 = u₂ τ 0)
    (hu₁_growth : HasOneDimLogTacklindGrowthOn u₁ T h)
    (hu₂_growth : HasOneDimLogTacklindGrowthOn u₂ T h) :
    ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, 0 ≤ y → u₁ τ y = u₂ τ y := by
  intro τ₀ hτ₀ y₀ hy₀
  rcases eq_or_lt_of_le hτ₀.1 with rfl | hτ₀_pos
  · exact hinit hy₀
  rcases eq_or_lt_of_le hy₀ with rfl | hy₀_pos
  · exact hbdry hτ₀
  have hT_pos : 0 < T := hτ₀_pos.trans_le hτ₀.2
  have hhalf_T : ∀ {T' : ℝ}, 0 < T' → T' < T →
      ∀ ⦃τ⦄, τ ∈ Icc 0 T' → ∀ ⦃y⦄, 0 < y → u₁ τ y = u₂ τ y := by
    intro T' _hT'_pos hT'_lt
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let lift : (ℝ → ℝ → ℝ) → (ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) :=
      fun w τ x ↦ if 0 ≤ x 0 then w τ (x 0) else w τ 0
    let amat : ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun _ x ↦ Matrix.of fun _ _ ↦ a * (x 0) ^ (2 * α)
    have hlift_eq : ∀ w τ (x : EuclideanSpace ℝ (Fin 1)), 0 < x 0 → lift w τ x = w τ (x 0) :=
      fun w τ x hx ↦ by simp only [lift, hx.le, ↓reduceIte]
    have hlift_ev : ∀ w τ (x : EuclideanSpace ℝ (Fin 1)), 0 < x 0 →
        lift w τ =ᶠ[𝓝 x] fun z ↦ w τ (z 0) := by
      intro w τ x hx
      filter_upwards [(isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).mem_nhds hx] with z hz
      have hz0 : 0 ≤ z 0 := le_of_lt (by simpa using hz)
      simp only [lift, hz0, ↓reduceIte]
    have hderiv_lift : ∀ w τ (x : EuclideanSpace ℝ (Fin 1)), 0 < x 0 →
        ContDiffAt ℝ 2 (w τ) (x 0) →
        fderiv ℝ (fderiv ℝ (lift w τ)) x e₀ e₀ = deriv (deriv (w τ)) (x 0) := by
      intro w τ x hx hw_c2
      let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
      have hproj : HasFDerivAt p₀ p₀ x := p₀.hasFDerivAt
      have h1_ev : fderiv ℝ (lift w τ) =ᶠ[𝓝 x] fun z ↦ (deriv (w τ) (p₀ z)) • p₀ := by
        have h_open : {z : EuclideanSpace ℝ (Fin 1) | 0 < z 0} ∈ 𝓝 x :=
          (isOpen_lt continuous_const p₀.continuous).mem_nhds hx
        have h_c2_ev : ∀ᶠ y in 𝓝 (x 0), ContDiffAt ℝ 2 (w τ) y := hw_c2.eventually (by simp)
        filter_upwards [h_open, p₀.continuous.continuousAt h_c2_ev] with z hz hzc2
        have hfeq : lift w τ =ᶠ[𝓝 z] fun q ↦ w τ (p₀ q) := by
          simpa [p₀] using hlift_ev w τ z hz
        rw [hfeq.fderiv_eq]
        have hzc2' : ContDiffAt ℝ 2 (w τ) (z 0) := hzc2
        have hd1 : HasDerivAt (w τ) (deriv (w τ) (p₀ z)) (p₀ z) := by
          simpa [p₀] using (hzc2'.differentiableAt (by norm_num)).hasDerivAt
        exact (hd1.comp_hasFDerivAt z p₀.hasFDerivAt).fderiv
      have hd2_w : HasDerivAt (deriv (w τ)) (deriv (deriv (w τ)) (p₀ x)) (p₀ x) := by
        simpa [p₀] using
          ((hw_c2.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
      have hcomp2 := (hd2_w.comp_hasFDerivAt x hproj).smul_const p₀
      have hcomp2' : fderiv ℝ (fun z ↦ (deriv (w τ) (p₀ z)) • p₀) x =
          ((deriv (deriv (w τ)) (p₀ x)) • p₀).smulRight p₀ := hcomp2.fderiv
      rw [h1_ev.fderiv_eq, hcomp2']
      simp [e₀, p₀]
    have hparab_lift : ∀ w τ (x : EuclideanSpace ℝ (Fin 1)), 0 < x 0 →
        ContDiffAt ℝ 2 (w τ) (x 0) →
        parabolicOp amat (fun _ _ ↦ 0) (fun _ _ ↦ 0) (lift w) τ x =
          powerDegenerateOp a α w τ (x 0) := by
      intro w τ x hx hw_c2
      have ht : (fun s ↦ lift w s x) = fun s ↦ w s (x 0) := funext fun s ↦ hlift_eq w s x hx
      rw [parabolicOp_def, ht, powerDegenerateOp_def, ellipticParabolicOp_def]
      dsimp only [amat]
      rw [Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton, Matrix.of_apply,
        Fin.default_eq_zero]
      have hf0 : fderiv ℝ (lift w τ) x (0 : EuclideanSpace ℝ (Fin 1)) = 0 := map_zero _
      rw [hf0, zero_mul, add_zero, add_zero, hderiv_lift w τ x hx hw_c2]
    have hlift_growth : ∀ {w : ℝ → ℝ → ℝ}, HasOneDimLogTacklindGrowthOn w T h →
        HasLogRadialTacklindGrowth (lift w) T' h := by
      intro w ⟨C, hC, hb⟩
      refine ⟨C, hC, fun τ hτ x ↦ ?_⟩
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans hT'_lt.le⟩
      have hnorm : ‖x‖ ^ 2 = (x 0) ^ 2 := by
        rw [EuclideanSpace.norm_eq]
        simp [Real.sq_sqrt (sq_nonneg _)]
      have hρ_eq : logRadialCoord x = Real.log (Real.sqrt ((x 0) ^ 2 + Real.exp 2)) := by
        rw [logRadialCoord_def, hnorm]
      rw [hρ_eq]
      by_cases hx0 : 0 ≤ x 0
      · simp only [lift, hx0, ↓reduceIte]
        exact hb hτT hx0
      · push Not at hx0
        simp only [lift, not_le.2 hx0, ↓reduceIte]
        have h0 := hb hτT le_rfl
        have hρ0 : 1 ≤ Real.log (Real.sqrt ((0 : ℝ) ^ 2 + Real.exp 2)) := by
          simpa [logRadialCoord_def] using one_le_logRadialCoord (0 : EuclideanSpace ℝ (Fin 1))
        have hρx : 1 ≤ Real.log (Real.sqrt ((x 0) ^ 2 + Real.exp 2)) := by
          rw [← hρ_eq]; exact one_le_logRadialCoord x
        have hρ_le : Real.log (Real.sqrt ((0 : ℝ) ^ 2 + Real.exp 2)) ≤
            Real.log (Real.sqrt ((x 0) ^ 2 + Real.exp 2)) := by
          refine Real.log_le_log (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt ?_)
          nlinarith
        have hprod : Real.log (Real.sqrt ((0 : ℝ) ^ 2 + Real.exp 2)) *
              h (Real.log (Real.sqrt ((0 : ℝ) ^ 2 + Real.exp 2))) ≤
            Real.log (Real.sqrt ((x 0) ^ 2 + Real.exp 2)) *
              h (Real.log (Real.sqrt ((x 0) ^ 2 + Real.exp 2))) :=
          mul_le_mul hρ_le (hh.monotoneOn hρ0 hρx hρ_le) (hh.pos hρ0).le (zero_le_one.trans hρx)
        exact h0.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hprod) hC.le)
    have hlift_orig : ∀ {w : ℝ → ℝ → ℝ},
        ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ Ici 0) →
        (∀ ⦃τ⦄, τ ∈ Icc 0 T → w τ 0 = 0) →
        ∀ η > 0, ∃ δ > 0, ∀ ⦃τ⦄, τ ∈ Icc 0 T' →
          ∀ ⦃x : EuclideanSpace ℝ (Fin 1)⦄, 0 < x 0 → x 0 < δ → |lift w τ x| ≤ η * (1 : ℝ) := by
      intro w hw_cont hw_zero η hη
      have hopen_tube : ∀ τ ∈ Icc 0 T', ∃ U V : Set ℝ, IsOpen U ∧ IsOpen V ∧
          τ ∈ U ∧ (0 : ℝ) ∈ V ∧ ∀ s ∈ U ∩ Icc 0 T', ∀ y ∈ V ∩ Ici 0, |w s y| ≤ η := by
        intro τ hτ
        have hca : ContinuousWithinAt (Function.uncurry w) (Icc 0 T ×ˢ Ici 0) (τ, 0) :=
          hw_cont (τ, 0) ⟨⟨hτ.1, hτ.2.trans hT'_lt.le⟩, le_rfl⟩
        have hmem : {p : ℝ × ℝ | |Function.uncurry w p| ≤ η} ∈ 𝓝[Icc 0 T ×ˢ Ici 0] (τ, 0) := by
          have : {z : ℝ | |z| ≤ η} ∈ 𝓝 (w τ 0) := by
            rw [hw_zero ⟨hτ.1, hτ.2.trans hT'_lt.le⟩]
            simpa [Metric.closedBall, Real.dist_eq] using Metric.closedBall_mem_nhds (0 : ℝ) hη
          exact hca this
        rw [nhdsWithin_eq_map_subtype_coe, Filter.mem_map, Metric.mem_nhds_iff] at hmem
        · obtain ⟨r, hr_pos, hr⟩ := hmem
          refine ⟨Metric.ball τ (r / 2), Metric.ball 0 (r / 2), Metric.isOpen_ball,
            Metric.isOpen_ball, Metric.mem_ball_self (half_pos hr_pos),
            Metric.mem_ball_self (half_pos hr_pos), fun s hs y hy ↦ ?_⟩
          have hdist : dist (⟨(s, y), ⟨⟨hs.2.1, hs.2.2.trans hT'_lt.le⟩, hy.2⟩⟩ :
              ↥(Icc 0 T ×ˢ Ici (0 : ℝ)))
              ⟨(τ, (0 : ℝ)), ⟨⟨hτ.1, hτ.2.trans hT'_lt.le⟩, le_rfl⟩⟩ < r := by
            rw [Subtype.dist_eq, Prod.dist_eq, max_lt_iff]
            exact ⟨Metric.mem_ball.1 hs.1 |>.trans (half_lt_self hr_pos),
              Metric.mem_ball.1 hy.1 |>.trans (half_lt_self hr_pos)⟩
          exact hr hdist
        · exact ⟨⟨hτ.1, hτ.2.trans hT'_lt.le⟩, le_rfl⟩
      choose U V hUo hVo hτU h0V hUV using hopen_tube
      obtain ⟨t, ht_sub, ht_cov⟩ := isCompact_Icc.elim_nhds_subcover
        (fun τ ↦ if hτ : τ ∈ Icc 0 T' then U τ hτ else univ)
        (fun τ hτ ↦ by
          split_ifs with h_if
          · exact (hUo τ hτ).mem_nhds (hτU τ hτ)
          · exact absurd hτ h_if)
      let Vint : Set ℝ := ⋂ τ ∈ t, if hτ : τ ∈ Icc 0 T' then V τ hτ else univ
      have hVint_open : IsOpen Vint := isOpen_biInter_finset fun τ _ ↦ by
        split_ifs with hτ
        · exact hVo τ hτ
        · exact isOpen_univ
      have h0_Vint : (0 : ℝ) ∈ Vint := mem_iInter₂.2 fun τ _ ↦ by
        split_ifs with hτ
        · exact h0V τ hτ
        · trivial
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.1 hVint_open 0 h0_Vint
      refine ⟨δ, hδ_pos, fun τ hτ x hx0 hxδ ↦ ?_⟩
      have hx_mem : x 0 ∈ Vint := hδ_ball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx0]
        exact hxδ)
      obtain ⟨τ₁, hτ₁t, hτ₁U⟩ := mem_iUnion₂.1 (ht_cov hτ)
      have hτ₁ : τ₁ ∈ Icc 0 T' := ht_sub τ₁ hτ₁t
      simp only [hτ₁, ↓reduceDIte] at hτ₁U
      have hV₁ : x 0 ∈ V τ₁ hτ₁ := by
        have := mem_iInter₂.1 hx_mem τ₁ hτ₁t
        simpa only [hτ₁, ↓reduceDIte] using this
      rw [hlift_eq w τ x hx0, mul_one]
      exact hUV τ₁ hτ₁ τ ⟨hτ₁U, hτ⟩ (x 0) ⟨hV₁, hx0.le⟩
    have hdiff_orig : ∀ η > 0, ∃ δ > 0, ∀ ⦃τ⦄, τ ∈ Icc 0 T' →
        ∀ ⦃x : EuclideanSpace ℝ (Fin 1)⦄, 0 < x 0 → x 0 < δ → |lift (u₁ - u₂) τ x| ≤ η * (1 : ℝ) :=
      hlift_orig (hu₁_cont.sub hu₂_cont) (fun τ hτ ↦ sub_eq_zero.2 (hbdry hτ))
    have hmain := eq_of_parabolicOp_eq_of_linear_growth_halfspace (0 : Fin 1)
      (T := T') (Ca := a) (Cb := 0) (a := amat)
      (b := fun _ _ ↦ 0) (c := fun _ _ ↦ 0)
      (u₁ := lift (u₁ - u₂)) (u₂ := 0) (Φ := fun _ ↦ 1) (h := h)
      ha.le le_rfl hh
      (fun τ _ x hx ξ ↦ by
        simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec,
          Finset.univ_unique, Finset.sum_singleton, amat, Matrix.of_apply, Fin.default_eq_zero]
        have : 0 ≤ a * (x 0) ^ (2 * α) := mul_nonneg ha.le (Real.rpow_nonneg hx.le _)
        nlinarith [sq_nonneg (ξ 0)])
      (fun τ _ x hx i j ↦ by
        fin_cases i; fin_cases j
        dsimp [amat]
        have hy_nn : 0 ≤ (x 0) ^ (2 * α) := Real.rpow_nonneg hx.le _
        rw [abs_of_nonneg (mul_nonneg ha.le hy_nn)]
        have hpow_le : (x 0) ^ (2 * α) ≤ ‖x‖ ^ 2 + 1 := by
          have hnorm : ‖x‖ ^ 2 = (x 0) ^ 2 := by
            rw [EuclideanSpace.norm_eq]; simp [Real.sq_sqrt (sq_nonneg _)]
          rw [hnorm]
          by_cases hx1 : x 0 ≤ 1
          · exact (Real.rpow_le_one hx.le hx1 (by positivity)).trans (by linarith [sq_nonneg (x 0)])
          · push Not at hx1
            have h2 : (x 0) ^ (2 * α) ≤ (x 0) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
            norm_num at h2
            linarith
        exact mul_le_mul_of_nonneg_left hpow_le ha.le)
      (fun _ _ _ _ i ↦ by fin_cases i; simp)
      (fun _ _ _ _ ↦ le_rfl)
      (fun _ _ ↦ zero_lt_one)
      (fun _ _ ↦ contDiffAt_const)
      (fun _ _ _ _ ↦ by rw [parabolicOp_const]; simp)
      (by
        have hsub_dom : Icc 0 T' ×ˢ {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0} ⊆
            (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (p.1, p.2 0)) ⁻¹' (Icc 0 T ×ˢ Ici 0) :=
          fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.trans hT'_lt.le⟩, hp.2.le⟩
        refine ((hu₁_cont.sub hu₂_cont).comp
          (continuous_fst.prodMk ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
            continuous_snd)).continuousOn hsub_dom).congr fun p hp ↦ ?_
        exact hlift_eq (u₁ - u₂) p.1 p.2 hp.2)
      continuous_const.continuousOn
      (fun τ hτ x hx ↦ by
        have hτT : τ ∈ Ioo 0 T := ⟨hτ.1, hτ.2.trans_lt hT'_lt⟩
        exact ((hu₁_c2 hτT hx).sub (hu₂_c2 hτT hx)).comp x
          (EuclideanSpace.proj (𝕜 := ℝ) 0).contDiff.contDiffAt |>.congr_of_eventuallyEq
          (hlift_ev (u₁ - u₂) τ x hx))
      (fun _ _ _ _ ↦ contDiffAt_const)
      (fun τ hτ x hx ↦ by
        have hτT : τ ∈ Ioo 0 T := ⟨hτ.1, hτ.2.trans_lt hT'_lt⟩
        have ht : (fun s ↦ lift (u₁ - u₂) s x) = fun s ↦ (u₁ - u₂) s (x 0) :=
          funext fun s ↦ hlift_eq (u₁ - u₂) s x hx
        rw [ht]
        exact (hu₁_diff hτT hx).sub (hu₂_diff hτT hx))
      (fun _ _ _ _ ↦ differentiableAt_const 0)
      (fun τ hτ x hx ↦ by
        have hτT : τ ∈ Ioo 0 T := ⟨hτ.1, hτ.2.trans_lt hT'_lt⟩
        rw [hparab_lift (u₁ - u₂) τ x hx ((hu₁_c2 hτT hx).sub (hu₂_c2 hτT hx)),
          powerDegenerateOp_sub (hu₁_c2 hτT hx) (hu₂_c2 hτT hx) (hu₁_diff hτT hx) (hu₂_diff hτT hx),
          hu₁_pde hτT hx, hu₂_pde hτT hx, sub_self, parabolicOp_zero])
      (fun x hx ↦ by
        rw [hlift_eq (u₁ - u₂) 0 x hx]
        simp [hinit hx.le])
      (hlift_growth (by
        obtain ⟨C₁, hC₁, hb₁⟩ := hu₁_growth
        obtain ⟨C₂, hC₂, hb₂⟩ := hu₂_growth
        refine ⟨C₁ + C₂, by positivity, fun τ hτ y hy ↦ ?_⟩
        simp only [Pi.sub_apply]
        linarith [abs_sub (u₁ τ y) (u₂ τ y), hb₁ hτ hy, hb₂ hτ hy]))
      (hasLogRadialTacklindGrowth_zero T' h)
      hdiff_orig
      (fun η hη ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ ↦ by simp [hη.le]⟩)
    intro τ hτ y hy
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 y
    have hx0 : x 0 = y := by simp [x]
    have hres := hmain hτ (by rw [hx0]; exact hy)
    rw [hlift_eq (u₁ - u₂) τ x (by rw [hx0]; exact hy), hx0] at hres
    exact sub_eq_zero.1 hres
  rcases lt_or_eq_of_le hτ₀.2 with hτ₀_lt | hτ₀_eq
  · exact hhalf_T hτ₀_pos hτ₀_lt ⟨hτ₀.1, le_rfl⟩ hy₀_pos
  · have hcont_t : ContinuousOn (fun τ ↦ u₁ τ y₀ - u₂ τ y₀) (Icc 0 T) :=
      (hu₁_cont.sub hu₂_cont).comp (continuous_id.prodMk continuous_const).continuousOn
        fun τ hτ ↦ ⟨hτ, hy₀⟩
    have heq_on : EqOn (fun τ ↦ u₁ τ y₀ - u₂ τ y₀) (fun _ ↦ 0) (Ioo 0 T) := fun τ hτ ↦
      sub_eq_zero.2 (hhalf_T hτ.1 hτ.2 ⟨hτ.1.le, le_rfl⟩ hy₀_pos)
    have hmem_cl : T ∈ closure (Ioo (0 : ℝ) T) := by
      rw [closure_Ioo hT_pos.ne]
      exact right_mem_Icc.2 hT_pos.le
    have hval := hcont_t.continuousWithinAt (right_mem_Icc.2 hT_pos.le) |>.mono
      (Ioo_subset_Icc_self : Ioo 0 T ⊆ Icc 0 T)
    have hlim : Tendsto (fun τ ↦ u₁ τ y₀ - u₂ τ y₀) (𝓝[Ioo 0 T] T) (𝓝 0) :=
      (tendsto_const_nhds (x := (0 : ℝ))).congr'
        (eventuallyEq_nhdsWithin_of_eqOn heq_on.symm)
    have : NeBot (𝓝[Ioo (0 : ℝ) T] T) := mem_closure_iff_nhdsWithin_neBot.1 hmem_cl
    rw [hτ₀_eq]
    exact sub_eq_zero.1 (tendsto_nhds_unique hval hlim)

end PowerDegenerateLeOne

end PaperLib.DegenerateParabolic
