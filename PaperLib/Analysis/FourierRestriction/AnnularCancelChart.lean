module

public import PaperLib.Analysis.FourierRestriction.AnnularCancelKernel

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Single-Chart Dyadic Cancellation Bounds and Sokhotski–Plemelj Limits

Sharp pointwise bounds `O((2 ^ (-k) + |F ξ|)⁻¹)` and `ε → 0⁺` Sokhotski–Plemelj limits for
dyadically localized regularized, imaginary, and surface-layer convolutions supported inside a
single `LocalGraphChart F` around a regular zero of `F`.

## Main declarations

* `MeasureTheory.chart_piece_bounds_and_limits`: uniform sharp pointwise bounds, `ε → 0⁺`
  convergence of `regDyadicConv` and `imagDyadicConv` (with limit `π * surfaceDyadicConv`), and
  surface-measure integrability for a smooth compactly supported weight `ψ` with
  `tsupport ψ ⊆ ch.dom`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Real RealInnerProductSpace

namespace MeasureTheory

section ChartPiece

variable {N : ℕ}

/-- Chain-rule derivative bound for `τ ↦ dyadicKernel ηHat k (ξ - ch.Phi y τ)` along a local
parametric graph chart `ch`. -/
private lemma chart_k_deriv (hN : 1 ≤ N) {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (ch : LocalGraphChart F) (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) (k : ℕ)
    (ξ : EuclideanSpace ℝ (Fin N)) {y : EuclideanSpace ℝ (Fin (N - 1))} (hy : y ∈ ball 0 ch.r)
    {t : ℝ} (ht : t ∈ Ioo (-ch.δ) ch.δ) :
    DifferentiableAt ℝ (fun τ ↦ dyadicKernel ηHat k (ξ - ch.Phi y τ)) t ∧
    ‖fderiv ℝ (fun τ ↦ dyadicKernel ηHat k (ξ - ch.Phi y τ)) t‖ ≤
      ch.C₀ * (2 : ℝ) ^ (k * N + k) *
        ‖fderiv ℝ ηHat (((2 : ℝ) ^ k : ℝ) • (ξ - ch.Phi y t))‖ := by
  have hC₀_pos : 0 < ch.C₀ := ch.hc₀.trans_le ch.hC₀
  have hϕt := ch.differentiableAt_phi_t hy ht
  have hPhi_hd : HasDerivAt (fun τ ↦ ch.Phi y τ)
      (deriv (ch.ϕ y) t • ch.Q (EuclideanSpace.single ⟨N - 1, by omega⟩ 1)) t := by
    have hlin : (fun τ ↦ ch.Phi y τ) =
        fun τ ↦ (ch.ξ₀ + ch.Q (EuclideanSpace.appendCoord (N := N) y 0)) +
          (ch.ϕ y τ) • ch.Q (EuclideanSpace.single ⟨N - 1, by omega⟩ 1) := by
      ext τ
      rw [LocalGraphChart.Phi_def, ← map_smul, add_assoc, ← map_add,
        ← EuclideanSpace.appendCoord_eq_add_smul_single hN]
    rw [hlin]; exact (hϕt.hasDerivAt.smul_const _).const_add _
  have hK_diff : DifferentiableAt ℝ (dyadicKernel ηHat k) (ξ - ch.Phi y t) :=
    (contDiff_dyadicKernel ηHat k).differentiable (by simp) _
  have hcomp := hK_diff.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t ξ).sub hPhi_hd)
  refine ⟨hcomp.differentiableAt, ?_⟩
  have hd : deriv (fun τ ↦ dyadicKernel ηHat k (ξ - ch.Phi y τ)) t =
      (fderiv ℝ (dyadicKernel ηHat k) (ξ - ch.Phi y t))
        (-(deriv (ch.ϕ y) t • ch.Q (EuclideanSpace.single ⟨N - 1, by omega⟩ 1))) := by
    simpa [Function.comp_def] using hcomp.deriv
  rw [← norm_deriv_eq_norm_fderiv, hd, map_neg, norm_neg, map_smul, norm_smul,
    Real.norm_of_nonneg (ch.hc₀.trans_le (ch.hderiv y hy t ht).1).le]
  have hnorm_e : ‖ch.Q (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ))‖ = 1 := by
    rw [ch.Q.norm_map, PiLp.norm_single, norm_one]
  have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (dyadicKernel ηHat k) (ξ - ch.Phi y t))
    (ch.Q (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)))
  rw [hnorm_e, mul_one, norm_fderiv_dyadicKernel_eq] at h1
  calc deriv (ch.ϕ y) t * ‖(fderiv ℝ (dyadicKernel ηHat k) (ξ - ch.Phi y t)) _‖
      ≤ ch.C₀ * ((2 : ℝ) ^ (k * N + k) *
          ‖fderiv ℝ ηHat (((2 : ℝ) ^ k : ℝ) • (ξ - ch.Phi y t))‖) :=
        mul_le_mul (ch.hderiv y hy t ht).2 h1 (norm_nonneg _) hC₀_pos.le
    _ = _ := by ring

/-- Algebraic decay split `(1 + b) ^ (-(N + 1 + p)) ≤ (1 + a) ^ (-(N + 1)) * b ^ (-p)` for
`0 ≤ a ≤ b` and `0 < b`. -/
private lemma chart_split_pow (N p : ℕ) {a b_val : ℝ} (ha : 0 ≤ a) (hb : 0 < b_val)
    (hab : a ≤ b_val) :
    (1 + b_val) ^ (-((N + 1 + p : ℕ) : ℝ)) ≤
      (1 + a) ^ (-((N + 1 : ℕ) : ℝ)) * b_val ^ (-(p : ℝ)) := by
  have h1 : (1 + b_val) ^ (-((N + 1 + p : ℕ) : ℝ)) =
      (1 + b_val) ^ (-((N + 1 : ℕ) : ℝ)) * (1 + b_val) ^ (-(p : ℝ)) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; push_cast; ring
  rw [h1]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      Real.rpow_natCast, Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)
  · rw [Real.rpow_neg (by positivity), Real.rpow_neg hb.le,
      Real.rpow_natCast, Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hb.le (by linarith) _)

/-- Compact inner-box integral representations, joint continuity/integrability, `L¹` chart mass,
and surface-measure integrability for a single-chart smooth piece. -/
private lemma chart_box_repr (hN : 1 ≤ N) {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : ContDiff ℝ ∞ F) (ch : LocalGraphChart F)
    {ψ : EuclideanSpace ℝ (Fin N) → ℂ} (hψ_smooth : ContDiff ℝ ∞ ψ)
    (hψ_cpt : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ ch.dom)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ)
    {r₁ δ₁ Mψ : ℝ} (hr₁_lt : r₁ < ch.r) (hδ₁_pos : 0 < δ₁) (hδ₁_lt : δ₁ < ch.δ)
    (hMψ_le : ∀ s, ‖ψ s‖ ≤ Mψ)
    (hsupp_box : ∀ y ∈ ball 0 ch.r, ∀ t ∈ Ioo (-ch.δ) ch.δ,
      ψ (ch.Phi y t) ≠ 0 → y ∈ ball 0 r₁ ∧ t ∈ Ioo (-δ₁) δ₁)
    (hb_joint : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦
      ((deriv (ch.ϕ p.1) p.2 : ℝ) : ℂ) * ψ (ch.Phi p.1 p.2)) (closedBall 0 r₁ ×ˢ Icc (-δ₁) δ₁))
    (hPhi_joint : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦ ch.Phi p.1 p.2)
      (closedBall 0 r₁ ×ˢ Icc (-δ₁) δ₁)) :
    let b : EuclideanSpace ℝ (Fin (N - 1)) → ℝ → ℂ :=
      fun y t ↦ ((deriv (ch.ϕ y) t : ℝ) : ℂ) * ψ (ch.Phi y t)
    (∀ (k : ℕ) {ε : ℝ} (_ : 0 < ε) (ξ : EuclideanSpace ℝ (Fin N)),
      regDyadicConv F ψ ηHat k ε ξ =
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
          ∫ t in Ioo (-δ₁) δ₁,
            ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * b y t * dyadicKernel ηHat k (ξ - ch.Phi y t)) ∧
    (∀ (k : ℕ) {ε : ℝ} (_ : 0 < ε) (ξ : EuclideanSpace ℝ (Fin N)),
      imagDyadicConv F ψ ηHat k ε ξ =
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
          ∫ t in Ioo (-δ₁) δ₁,
            ((ε / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * b y t * dyadicKernel ηHat k (ξ - ch.Phi y t)) ∧
    (∀ (k : ℕ) (ξ : EuclideanSpace ℝ (Fin N)),
      surfaceDyadicConv F ψ ηHat k ξ =
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
          b y 0 * dyadicKernel ηHat k (ξ - ch.Phi y 0)) ∧
    (∀ (k : ℕ) (ξ : EuclideanSpace ℝ (Fin N)),
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦
        b p.1 p.2 * dyadicKernel ηHat k (ξ - ch.Phi p.1 p.2))
        (closedBall 0 r₁ ×ˢ Icc (-δ₁) δ₁)) ∧
    (∀ (k : ℕ) (ξ : EuclideanSpace ℝ (Fin N)),
      Integrable (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦
        b p.1 p.2 * dyadicKernel ηHat k (ξ - ch.Phi p.1 p.2))
        ((volume.restrict (ball 0 r₁)).prod (volume.restrict (Ioo (-δ₁) δ₁)))) ∧
    (∀ (k : ℕ) (ξ : EuclideanSpace ℝ (Fin N)),
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
        ∫ t in Ioo (-δ₁) δ₁, ‖b y t‖ * ‖dyadicKernel ηHat k (ξ - ch.Phi y t)‖ ≤
        Mψ * ∫ u : EuclideanSpace ℝ (Fin N), ‖ηHat u‖) ∧
    (∀ (k : ℕ) (ξ : EuclideanSpace ℝ (Fin N)),
      IntegrableOn (fun s ↦ ((‖gradient F s‖⁻¹ : ℝ) : ℂ) * ψ s * dyadicKernel ηHat k (ξ - s))
        (F ⁻¹' {0}) μHE[N - 1]) := by
  intro b
  have hball_sub : ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁ ⊆ ball 0 ch.r :=
    ball_subset_ball hr₁_lt.le
  have hIoo_sub : Ioo (-δ₁) δ₁ ⊆ Ioo (-ch.δ) ch.δ := Ioo_subset_Ioo (by linarith) hδ₁_lt.le
  have hcov_box : ∀ (k : ℕ) (ξ : EuclideanSpace ℝ (Fin N)) (w : ℝ → ℂ), Continuous w →
      ∫ s, w (F s) * ψ s * dyadicKernel ηHat k (ξ - s) =
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
          ∫ t in Ioo (-δ₁) δ₁, w t * b y t * dyadicKernel ηHat k (ξ - ch.Phi y t) := by
    intro k ξ w hw
    let g : EuclideanSpace ℝ (Fin N) → ℂ := fun s ↦ w (F s) * ψ s * dyadicKernel ηHat k (ξ - s)
    have hg_int : Integrable g volume :=
      (((hw.comp hF.continuous).mul hψ_smooth.continuous).mul
        ((contDiff_dyadicKernel ηHat k).continuous.comp
          (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        ((hψ_cpt.mul_left).mul_right)
    have hg_supp : ∀ x, x ∉ ch.dom → g x = 0 := fun x hx ↦ by
      simp [g, image_eq_zero_of_notMem_tsupport (fun hmem ↦ hx (hsub hmem))]
    rw [integral_eq_localGraph_iterated hN ch hg_int hg_supp]
    have h1 : ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) ch.r,
        ∫ t in Ioo (-ch.δ) ch.δ, ((deriv (ch.ϕ y) t : ℝ) : ℂ) * g (ch.Phi y t) =
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
          ∫ t in Ioo (-ch.δ) ch.δ, ((deriv (ch.ϕ y) t : ℝ) : ℂ) * g (ch.Phi y t) :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hball_sub
        (fun y ⟨hy, hy1⟩ ↦ setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
          have h0 : ψ (ch.Phi y t) = 0 := by
            by_contra hne; exact hy1 (hsupp_box y hy t ht hne).1
          simp [g, h0])
    rw [h1]
    refine setIntegral_congr_fun measurableSet_ball fun y hy1 ↦ ?_
    have hy := hball_sub hy1
    have h2 : ∫ t in Ioo (-ch.δ) ch.δ, ((deriv (ch.ϕ y) t : ℝ) : ℂ) * g (ch.Phi y t) =
        ∫ t in Ioo (-δ₁) δ₁, ((deriv (ch.ϕ y) t : ℝ) : ℂ) * g (ch.Phi y t) :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hIoo_sub
        (fun t ⟨ht, ht1⟩ ↦ by
          have h0 : ψ (ch.Phi y t) = 0 := by
            by_contra hne; exact ht1 (hsupp_box y hy t ht hne).2
          simp [g, h0])
    rw [h2]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht1 ↦ ?_
    simp only [g, b, ch.F_Phi hy (hIoo_sub ht1)]; ring
  have hH_joint : ∀ (k : ℕ) (ξ : EuclideanSpace ℝ (Fin N)),
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦
        b p.1 p.2 * dyadicKernel ηHat k (ξ - ch.Phi p.1 p.2))
        (closedBall 0 r₁ ×ˢ Icc (-δ₁) δ₁) := fun k ξ ↦
    hb_joint.mul ((contDiff_dyadicKernel ηHat k).continuous.comp_continuousOn
      (continuousOn_const.sub hPhi_joint))
  refine ⟨?_, ?_, ?_, hH_joint, ?_, ?_, ?_⟩
  · exact fun k ε hε ξ ↦ hcov_box k ξ _ (Complex.continuous_ofReal.comp
      (continuous_id.div ((continuous_id.pow 2).add continuous_const) fun t ↦ by
        have hpos : 0 < t ^ 2 + ε ^ 2 := by positivity
        exact hpos.ne'))
  · exact fun k ε hε ξ ↦ hcov_box k ξ _ (Complex.continuous_ofReal.comp
      (continuous_const.div ((continuous_id.pow 2).add continuous_const) fun t ↦ by
        have hpos : 0 < t ^ 2 + ε ^ 2 := by positivity
        exact hpos.ne'))
  · intro k ξ
    rw [surfaceDyadicConv_def, surfaceIntegral_eq_localGraph hN hF ch
      (fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hmem ↦ hx (hsub hmem)))]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hball_sub
      (fun y ⟨hy, hy1⟩ ↦ by
        have h0 : ψ (ch.Phi y 0) = 0 := by
          by_contra hne
          exact hy1 (hsupp_box y hy 0 ⟨neg_lt_zero.mpr ch.hδ, ch.hδ⟩ hne).1
        simp [h0])
  · intro k ξ
    rw [Measure.prod_restrict]
    exact ((hH_joint k ξ).integrableOn_compact
      ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set
      (Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self)
  · intro k ξ
    let g : EuclideanSpace ℝ (Fin N) → ℂ :=
      fun s ↦ ((‖ψ s‖ * ‖dyadicKernel ηHat k (ξ - s)‖ : ℝ) : ℂ)
    have hg_int : Integrable g volume :=
      (Complex.continuous_ofReal.comp (hψ_smooth.continuous.norm.mul
        ((contDiff_dyadicKernel ηHat k).continuous.comp
          (continuous_const.sub continuous_id)).norm)).integrable_of_hasCompactSupport
        (((hψ_cpt.norm).mul_right).comp_left Complex.ofReal_zero)
    have hg_supp : ∀ x, x ∉ ch.dom → g x = 0 := fun x hx ↦ by
      simp [g, image_eq_zero_of_notMem_tsupport (fun hmem ↦ hx (hsub hmem))]
    have hcov := integral_eq_localGraph_iterated hN ch hg_int hg_supp
    have hrhs : ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) ch.r,
        ∫ t in Ioo (-ch.δ) ch.δ, ((deriv (ch.ϕ y) t : ℝ) : ℂ) * g (ch.Phi y t) =
        ((∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
          ∫ t in Ioo (-δ₁) δ₁, ‖b y t‖ * ‖dyadicKernel ηHat k (ξ - ch.Phi y t)‖ : ℝ) : ℂ) := by
      have h1 : ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) ch.r,
          ∫ t in Ioo (-ch.δ) ch.δ, ((deriv (ch.ϕ y) t : ℝ) : ℂ) * g (ch.Phi y t) =
          ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
            ∫ t in Ioo (-ch.δ) ch.δ, ((deriv (ch.ϕ y) t : ℝ) : ℂ) * g (ch.Phi y t) :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hball_sub
          (fun y ⟨hy, hy1⟩ ↦ setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
            have h0 : ψ (ch.Phi y t) = 0 := by
              by_contra hne; exact hy1 (hsupp_box y hy t ht hne).1
            simp [g, h0])
      rw [h1]
      have hof1 : ((∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
          ∫ t in Ioo (-δ₁) δ₁, ‖b y t‖ * ‖dyadicKernel ηHat k (ξ - ch.Phi y t)‖ : ℝ) : ℂ) =
          ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
            ((∫ t in Ioo (-δ₁) δ₁, ‖b y t‖ * ‖dyadicKernel ηHat k (ξ - ch.Phi y t)‖ : ℝ) : ℂ) :=
        (integral_ofReal).symm
      rw [hof1]
      refine setIntegral_congr_fun measurableSet_ball fun y hy1 ↦ ?_
      have hy := hball_sub hy1
      have h2 : ∫ t in Ioo (-ch.δ) ch.δ, ((deriv (ch.ϕ y) t : ℝ) : ℂ) * g (ch.Phi y t) =
          ∫ t in Ioo (-δ₁) δ₁, ((deriv (ch.ϕ y) t : ℝ) : ℂ) * g (ch.Phi y t) :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hIoo_sub
          (fun t ⟨ht, ht1⟩ ↦ by
            have h0 : ψ (ch.Phi y t) = 0 := by
              by_contra hne; exact ht1 (hsupp_box y hy t ht hne).2
            simp [g, h0])
      have hof2 : ((∫ t in Ioo (-δ₁) δ₁,
          ‖b y t‖ * ‖dyadicKernel ηHat k (ξ - ch.Phi y t)‖ : ℝ) : ℂ) =
          ∫ t in Ioo (-δ₁) δ₁, ((‖b y t‖ * ‖dyadicKernel ηHat k (ξ - ch.Phi y t)‖ : ℝ) : ℂ) :=
        integral_ofReal.symm
      rw [h2, hof2]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht1 ↦ ?_
      have hdt_pos : 0 < deriv (ch.ϕ y) t :=
        ch.hc₀.trans_le (ch.hderiv y hy t (hIoo_sub ht1)).1
      simp only [g, b, norm_mul, Complex.norm_real, Real.norm_of_nonneg hdt_pos.le]
      push_cast; ring
    have heq_real : ∫ s, ‖ψ s‖ * ‖dyadicKernel ηHat k (ξ - s)‖ =
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
          ∫ t in Ioo (-δ₁) δ₁, ‖b y t‖ * ‖dyadicKernel ηHat k (ξ - ch.Phi y t)‖ := by
      apply Complex.ofReal_injective
      rw [← hrhs, ← hcov]
      exact (integral_ofReal (f := fun s ↦ ‖ψ s‖ * ‖dyadicKernel ηHat k (ξ - s)‖)).symm
    rw [← heq_real]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
      ((integrable_norm_dyadicKernel ηHat k ξ).const_mul Mψ) (Eventually.of_forall fun s ↦
        mul_le_mul_of_nonneg_right (hMψ_le s) (norm_nonneg _))).trans_eq ?_
    rw [integral_const_mul, integral_sub_left_eq_self (fun z ↦ ‖dyadicKernel ηHat k z‖) volume ξ,
      integral_norm_dyadicKernel_eq]
  · intro k ξ
    refine integrableOn_surfaceIntegral_of_localGraph hN hF ch
      (fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hmem ↦ hx (hsub hmem))) ?_
    have h0_in : (0 : ℝ) ∈ Icc (-δ₁) δ₁ := ⟨by linarith, hδ₁_pos.le⟩
    have hc0 : ContinuousOn (fun y ↦ b y 0 * dyadicKernel ηHat k (ξ - ch.Phi y 0))
        (closedBall 0 r₁) :=
      (hH_joint k ξ).comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hy, h0_in⟩
    have hint1 : IntegrableOn (fun y ↦ b y 0 * dyadicKernel ηHat k (ξ - ch.Phi y 0))
        (ball 0 r₁) volume :=
      (hc0.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have hint2 : IntegrableOn (fun y ↦ b y 0 * dyadicKernel ηHat k (ξ - ch.Phi y 0))
        (ball 0 ch.r \ ball 0 r₁) volume :=
      (integrableOn_zero (μ := volume) (s := ball 0 ch.r \ ball 0 r₁)).congr_fun
        (fun y ⟨hy, hy1⟩ ↦ by
          have h0 : ψ (ch.Phi y 0) = 0 := by
            by_contra hne
            exact hy1 (hsupp_box y hy 0 ⟨neg_lt_zero.mpr ch.hδ, ch.hδ⟩ hne).1
          simp [b, h0])
        (measurableSet_ball.diff measurableSet_ball)
    simpa [b, union_sdiff_cancel hball_sub] using hint1.union hint2

/-- Pointwise 1D odd-resolvent cancellation bound on a symmetric interval `Ioo (-η) η` from
uniform bounds on `K` and `∂_t K`. -/
private lemma chart_reg_inner_pt (hN : 1 ≤ N) {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (ch : LocalGraphChart F) {ψ : EuclideanSpace ℝ (Fin N) → ℂ}
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) {r₁ δ₁ B₀ L_b : ℝ}
    (hr₁_lt : r₁ < ch.r) (hδ₁_lt : δ₁ < ch.δ) (hB₀_nonneg : 0 ≤ B₀) (hLb_nonneg : 0 ≤ L_b)
    (hB₀_le : ∀ y ∈ ball 0 ch.r, ∀ t ∈ Ioo (-ch.δ) ch.δ,
      ‖((deriv (ch.ϕ y) t : ℝ) : ℂ) * ψ (ch.Phi y t)‖ ≤ B₀)
    (hb_lip : ∀ y ∈ ball 0 ch.r, ∀ t ∈ Ioo (-ch.δ) ch.δ, ∀ s ∈ Ioo (-ch.δ) ch.δ,
      ‖((deriv (ch.ϕ y) t : ℝ) : ℂ) * ψ (ch.Phi y t) -
        ((deriv (ch.ϕ y) s : ℝ) : ℂ) * ψ (ch.Phi y s)‖ ≤ L_b * |t - s|)
    (k : ℕ) {ε η : ℝ} (ξ : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin (N - 1)))
    (MK MD : ℝ) (hε : 0 < ε) (hη : 0 < η) (hηδ : η ≤ δ₁) (hy1 : y ∈ ball 0 r₁)
    (hMK : 0 ≤ MK) (hMD : 0 ≤ MD)
    (hbt_cont : ContinuousOn (fun t ↦
      ((deriv (ch.ϕ y) t : ℝ) : ℂ) * ψ (ch.Phi y t) * dyadicKernel ηHat k (ξ - ch.Phi y t))
      (Icc (-δ₁) δ₁))
    (hbdK : ∀ τ ∈ Ioo (-η) η, ‖dyadicKernel ηHat k (ξ - ch.Phi y τ)‖ ≤ MK)
    (hbdD : ∀ τ ∈ Ioo (-η) η,
      ‖fderiv ℝ (fun u ↦ dyadicKernel ηHat k (ξ - ch.Phi y u)) τ‖ ≤ MD) :
    ‖∫ t in Ioo (-η) η, ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) *
        (((deriv (ch.ϕ y) t : ℝ) : ℂ) * ψ (ch.Phi y t)) * dyadicKernel ηHat k (ξ - ch.Phi y t)‖ ≤
      (L_b * MK + B₀ * MD) * (2 * η) := by
  let b : ℝ → ℂ := fun t ↦ ((deriv (ch.ϕ y) t : ℝ) : ℂ) * ψ (ch.Phi y t)
  have hy : y ∈ ball 0 ch.r := ball_subset_ball hr₁_lt.le hy1
  have hη_sub : Ioo (-η) η ⊆ Ioo (-δ₁) δ₁ := Ioo_subset_Ioo (by linarith) hηδ
  have hη_sub_ch : Ioo (-η) η ⊆ Ioo (-ch.δ) ch.δ :=
    hη_sub.trans (Ioo_subset_Ioo (by linarith) hδ₁_lt.le)
  have hft_int : IntegrableOn (fun t ↦ b t * dyadicKernel ηHat k (ξ - ch.Phi y t))
      (Ioo (-η) η) volume :=
    (hbt_cont.integrableOn_Icc).mono_set (hη_sub.trans Ioo_subset_Icc_self)
  have hpair := integral_odd_resolvent_pair hε hft_int
  have hrew : (∫ t in Ioo (-η) η,
      ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * b t * dyadicKernel ηHat k (ξ - ch.Phi y t)) =
      ∫ t in Ioo (-η) η,
        ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * (b t * dyadicKernel ηHat k (ξ - ch.Phi y t)) :=
    setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring
  rw [hrew, hpair, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans ?_
  have hmono : ∫ t in Ioo (-η) η, ‖((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) *
      (b t * dyadicKernel ηHat k (ξ - ch.Phi y t) -
        b (-t) * dyadicKernel ηHat k (ξ - ch.Phi y (-t)))‖ ≤
      ∫ _ in Ioo (-η) η, 2 * (L_b * MK + B₀ * MD) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrableOn_const (by simp)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hnt : -t ∈ Ioo (-η) η := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases ht0 : t = 0
    · simp only [ht0, zero_div, abs_zero, zero_mul]; positivity
    · have habs_pos : 0 < |t| := abs_pos.mpr ht0
      have hker : |t / (t ^ 2 + ε ^ 2)| ≤ |t|⁻¹ := by
        rw [abs_div, abs_of_pos (by positivity : 0 < t ^ 2 + ε ^ 2), div_le_iff₀ (by positivity)]
        have h1 : |t| ^ 2 ≤ t ^ 2 + ε ^ 2 := by rw [sq_abs]; linarith [sq_nonneg ε]
        calc |t| = |t|⁻¹ * |t| ^ 2 := by field_simp [habs_pos.ne']
          _ ≤ |t|⁻¹ * (t ^ 2 + ε ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      have hdiff_id : b t * dyadicKernel ηHat k (ξ - ch.Phi y t) -
          b (-t) * dyadicKernel ηHat k (ξ - ch.Phi y (-t)) =
          (b t - b (-t)) * dyadicKernel ηHat k (ξ - ch.Phi y t) +
            b (-t) * (dyadicKernel ηHat k (ξ - ch.Phi y t) -
              dyadicKernel ηHat k (ξ - ch.Phi y (-t))) := by ring
      have hb_diff : ‖b t - b (-t)‖ ≤ 2 * L_b * |t| := by
        have h := hb_lip y hy t (hη_sub_ch ht) (-t) (hη_sub_ch hnt)
        have h2t : |t - (-t)| = 2 * |t| := by
          rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos two_pos]
        rw [h2t] at h; linarith
      have hK_diff : ‖dyadicKernel ηHat k (ξ - ch.Phi y t) -
          dyadicKernel ηHat k (ξ - ch.Phi y (-t))‖ ≤ 2 * MD * |t| := by
        have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
          (f := fun u ↦ dyadicKernel ηHat k (ξ - ch.Phi y u))
          (fun u hu ↦ (chart_k_deriv hN ch ηHat k ξ hy (hη_sub_ch hu)).1) hbdD
          (convex_Ioo (-η) η) hnt ht
        have h2t : ‖t - (-t)‖ = 2 * |t| := by
          rw [Real.norm_eq_abs, sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos two_pos]
        rw [h2t] at hmv; linarith
      have htri : ‖b t * dyadicKernel ηHat k (ξ - ch.Phi y t) -
          b (-t) * dyadicKernel ηHat k (ξ - ch.Phi y (-t))‖ ≤
          (2 * (L_b * MK + B₀ * MD)) * |t| := by
        rw [hdiff_id]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have h1 := mul_le_mul hb_diff (hbdK t ht) (norm_nonneg _) (by positivity)
        have h2 := mul_le_mul (hB₀_le y hy (-t) (hη_sub_ch hnt)) hK_diff (norm_nonneg _)
          hB₀_nonneg
        linarith
      calc |t / (t ^ 2 + ε ^ 2)| * ‖b t * dyadicKernel ηHat k (ξ - ch.Phi y t) -
            b (-t) * dyadicKernel ηHat k (ξ - ch.Phi y (-t))‖
          ≤ |t|⁻¹ * ((2 * (L_b * MK + B₀ * MD)) * |t|) :=
            mul_le_mul hker htri (norm_nonneg _) (by positivity)
        _ = 2 * (L_b * MK + B₀ * MD) := by field_simp [habs_pos.ne']
  refine (mul_le_mul_of_nonneg_left hmono (by positivity)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]; ring

/-- Far-field single-chart uniform bound for `ξ ∉ closedBall 0 (R₀ + 1)` with `|F ξ| ≤ R`. -/
private lemma chart_far_bounds (hN : 1 ≤ N) {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (ch : LocalGraphChart F) {ψ : EuclideanSpace ℝ (Fin N) → ℂ}
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ)
    {r₁ δ₁ B₀ L_b R₀ C1 D1 R : ℝ} (hr₁_lt : r₁ < ch.r) (hδ₁_pos : 0 < δ₁) (hδ₁_lt : δ₁ < ch.δ)
    (hB₀_nonneg : 0 ≤ B₀) (hLb_nonneg : 0 ≤ L_b) (hC1 : 0 ≤ C1) (hD1 : 0 ≤ D1)
    (hB₀_le : ∀ y ∈ ball 0 ch.r, ∀ t ∈ Ioo (-ch.δ) ch.δ,
      ‖((deriv (ch.ϕ y) t : ℝ) : ℂ) * ψ (ch.Phi y t)‖ ≤ B₀)
    (hb_lip : ∀ y ∈ ball 0 ch.r, ∀ t ∈ Ioo (-ch.δ) ch.δ, ∀ s ∈ Ioo (-ch.δ) ch.δ,
      ‖((deriv (ch.ϕ y) t : ℝ) : ℂ) * ψ (ch.Phi y t) -
        ((deriv (ch.ϕ y) s : ℝ) : ℂ) * ψ (ch.Phi y s)‖ ≤ L_b * |t - s|)
    (hPhi_lt : ∀ y ∈ closedBall 0 r₁, ∀ t ∈ Icc (-δ₁) δ₁, ‖ch.Phi y t‖ < R₀)
    (hη1 : ∀ z, ‖ηHat z‖ ≤ C1 * (1 + ‖z‖) ^ (-((N + 1 : ℕ) : ℝ)))
    (hdη1 : ∀ z, ‖fderiv ℝ ηHat z‖ ≤ D1 * (1 + ‖z‖) ^ (-((N + 1 : ℕ) : ℝ)))
    (k : ℕ) {ε : ℝ} (ξ : EuclideanSpace ℝ (Fin N)) (hε : 0 < ε) (hξR : |F ξ| ≤ R)
    (hξ_far : ξ ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) (R₀ + 1))
    (hH_joint : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦
      ((deriv (ch.ϕ p.1) p.2 : ℝ) : ℂ) * ψ (ch.Phi p.1 p.2) *
        dyadicKernel ηHat k (ξ - ch.Phi p.1 p.2)) (closedBall 0 r₁ ×ˢ Icc (-δ₁) δ₁))
    (hreg_eq : regDyadicConv F ψ ηHat k ε ξ =
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁, ∫ t in Ioo (-δ₁) δ₁,
        ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * (((deriv (ch.ϕ y) t : ℝ) : ℂ) * ψ (ch.Phi y t)) *
          dyadicKernel ηHat k (ξ - ch.Phi y t))
    (him_eq : imagDyadicConv F ψ ηHat k ε ξ =
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁, ∫ t in Ioo (-δ₁) δ₁,
        ((ε / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * (((deriv (ch.ϕ y) t : ℝ) : ℂ) * ψ (ch.Phi y t)) *
          dyadicKernel ηHat k (ξ - ch.Phi y t))
    (hsurf_eq : surfaceDyadicConv F ψ ηHat k ξ =
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
        (((deriv (ch.ϕ y) 0 : ℝ) : ℂ) * ψ (ch.Phi y 0)) *
          dyadicKernel ηHat k (ξ - ch.Phi y 0)) :
    let V_r₁ := (volume (ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁)).toReal
    let C_far := ((L_b * C1 + B₀ * ch.C₀ * D1) * (2 * δ₁) * V_r₁ +
      (π + 1) * B₀ * C1 * V_r₁ + 1) * (1 + R)
    ‖regDyadicConv F ψ ηHat k ε ξ‖ ≤ C_far / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) ∧
    ‖imagDyadicConv F ψ ηHat k ε ξ‖ ≤ C_far / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) ∧
    ‖surfaceDyadicConv F ψ ηHat k ξ‖ ≤ C_far / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by
  intro V_r₁ C_far
  have hC₀_pos : 0 < ch.C₀ := ch.hc₀.trans_le ch.hC₀
  have hVr₁_nonneg : 0 ≤ V_r₁ := ENNReal.toReal_nonneg
  have hball_sub : ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁ ⊆ ball 0 ch.r :=
    ball_subset_ball hr₁_lt.le
  have hIoo_sub : Ioo (-δ₁) δ₁ ⊆ Ioo (-ch.δ) ch.δ := Ioo_subset_Ioo (by linarith) hδ₁_lt.le
  have hden_pos : 0 < (2 : ℝ) ^ (-(k : ℝ)) + |F ξ| := by positivity
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hden_le : (2 : ℝ) ^ (-(k : ℝ)) + |F ξ| ≤ 1 + R := by
    have h2k : (2 : ℝ) ^ (-(k : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    linarith
  have hξ_gt : R₀ + 1 < ‖ξ‖ := by simpa [mem_closedBall, dist_zero_right] using hξ_far
  have hdist_ge : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
      ∀ τ ∈ Ioo (-δ₁) δ₁, 1 ≤ ‖ξ - ch.Phi y τ‖ := fun y hy1 τ hτ ↦ by
    have hlt := hPhi_lt y (ball_subset_closedBall hy1) τ (Ioo_subset_Icc_self hτ)
    linarith [norm_sub_norm_le ξ (ch.Phi y τ)]
  have hpow_far : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
      ∀ τ ∈ Ioo (-δ₁) δ₁,
        (2 : ℝ) ^ (k * N + k) * (1 + ‖((2 : ℝ) ^ k : ℝ) • (ξ - ch.Phi y τ)‖) ^
          (-((N + 1 : ℕ) : ℝ)) ≤ 1 := fun y hy1 τ hτ ↦ by
    have hge : (2 : ℝ) ^ k ≤ ‖((2 : ℝ) ^ k : ℝ) • (ξ - ch.Phi y τ)‖ := by
      rw [norm_smul, Real.norm_of_nonneg h2k_pos.le]
      exact le_mul_of_one_le_right h2k_pos.le (hdist_ge y hy1 τ hτ)
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
      div_le_one (by positivity)]
    have hpow_id : ((2 : ℝ) ^ k) ^ (N + 1) = (2 : ℝ) ^ (k * N + k) := by
      rw [← pow_mul, mul_add, mul_one]
    rw [← hpow_id]; exact pow_le_pow_left₀ h2k_pos.le (by linarith) (N + 1)
  have hK_far : ∀ y ∈ ball 0 r₁, ∀ τ ∈ Ioo (-δ₁) δ₁,
      ‖dyadicKernel ηHat k (ξ - ch.Phi y τ)‖ ≤ C1 := fun y hy1 τ hτ ↦ by
    rw [norm_dyadicKernel_eq]
    have hle_pow : (2 : ℝ) ^ (k * N) ≤ (2 : ℝ) ^ (k * N + k) := by
      rw [pow_add]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    calc (2 : ℝ) ^ (k * N) * ‖ηHat (((2 : ℝ) ^ k : ℝ) • (ξ - ch.Phi y τ))‖
        ≤ (2 : ℝ) ^ (k * N + k) *
            (C1 * (1 + ‖((2 : ℝ) ^ k : ℝ) • (ξ - ch.Phi y τ)‖) ^ (-((N + 1 : ℕ) : ℝ))) :=
          mul_le_mul hle_pow (hη1 _) (norm_nonneg _) (by positivity)
      _ = C1 * ((2 : ℝ) ^ (k * N + k) *
            (1 + ‖((2 : ℝ) ^ k : ℝ) • (ξ - ch.Phi y τ)‖) ^ (-((N + 1 : ℕ) : ℝ))) := by ring
      _ ≤ C1 * 1 := mul_le_mul_of_nonneg_left (hpow_far y hy1 τ hτ) hC1
      _ = C1 := mul_one C1
  have hD_far : ∀ y ∈ ball 0 r₁, ∀ τ ∈ Ioo (-δ₁) δ₁,
      ‖fderiv ℝ (fun u ↦ dyadicKernel ηHat k (ξ - ch.Phi y u)) τ‖ ≤ ch.C₀ * D1 :=
    fun y hy1 τ hτ ↦ by
      refine (chart_k_deriv hN ch ηHat k ξ (hball_sub hy1) (hIoo_sub hτ)).2.trans ?_
      calc ch.C₀ * (2 : ℝ) ^ (k * N + k) *
            ‖fderiv ℝ ηHat (((2 : ℝ) ^ k : ℝ) • (ξ - ch.Phi y τ))‖
          ≤ ch.C₀ * (2 : ℝ) ^ (k * N + k) *
              (D1 * (1 + ‖((2 : ℝ) ^ k : ℝ) • (ξ - ch.Phi y τ)‖) ^ (-((N + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (hdη1 _) (by positivity)
        _ = ch.C₀ * D1 * ((2 : ℝ) ^ (k * N + k) *
              (1 + ‖((2 : ℝ) ^ k : ℝ) • (ξ - ch.Phi y τ)‖) ^ (-((N + 1 : ℕ) : ℝ))) := by ring
        _ ≤ ch.C₀ * D1 * 1 := mul_le_mul_of_nonneg_left (hpow_far y hy1 τ hτ) (by positivity)
        _ = ch.C₀ * D1 := mul_one _
  let C₀_far : ℝ := (L_b * C1 + B₀ * ch.C₀ * D1) * (2 * δ₁) * V_r₁ + (π + 1) * B₀ * C1 * V_r₁ + 1
  have hCfar_le : C₀_far ≤ C_far / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by
    rw [le_div_iff₀ hden_pos]
    exact mul_le_mul_of_nonneg_left hden_le (by positivity)
  have hint_const_ball : ∀ (f_y : EuclideanSpace ℝ (Fin (N - 1)) → ℂ) (M : ℝ), 0 ≤ M →
      (∀ y ∈ ball 0 r₁, ‖f_y y‖ ≤ M) →
      ‖∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁, f_y y‖ ≤ M * V_r₁ :=
    fun f_y M hM hbd ↦ by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hfin_ball : volume (ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁) < ⊤ :=
      measure_ball_lt_top
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrableOn_const (C := M) (hs := hfin_ball.ne)) (by
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy; exact hbd y hy)).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · rw [hreg_eq]
    refine (hint_const_ball _ ((L_b * C1 + B₀ * (ch.C₀ * D1)) * (2 * δ₁)) (by positivity)
      fun y hy1 ↦ chart_reg_inner_pt hN ch ηHat hr₁_lt hδ₁_lt hB₀_nonneg hLb_nonneg hB₀_le hb_lip
        k ξ y C1 (ch.C₀ * D1) hε hδ₁_pos le_rfl hy1 hC1 (by positivity)
        (hH_joint.comp (continuousOn_const.prodMk continuousOn_id)
          fun t ht ↦ ⟨ball_subset_closedBall hy1, ht⟩)
        (hK_far y hy1) (hD_far y hy1)).trans (le_trans ?_ hCfar_le)
    have : 0 ≤ (π + 1) * B₀ * C1 * V_r₁ := by positivity
    simp only [C₀_far]; linarith
  · rw [him_eq]
    refine (hint_const_ball _ (π * B₀ * C1) (by positivity) fun y hy1 ↦ ?_).trans
      (le_trans ?_ hCfar_le)
    · have hpois_int : IntegrableOn (fun t : ℝ ↦ ε / (t ^ 2 + ε ^ 2)) (Ioo (-δ₁) δ₁) volume :=
        ((continuous_const.div ((continuous_id.pow 2).add continuous_const) fun t ↦ by
          have hpos : 0 < t ^ 2 + ε ^ 2 := by positivity
          exact hpos.ne').continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hpois_int.mul_const (B₀ * C1)) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : 0 ≤ ε / (t ^ 2 + ε ^ 2)), mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul
            (hB₀_le y (hball_sub hy1) t (hIoo_sub ht)) (hK_far y hy1 t ht) (norm_nonneg _)
            hB₀_nonneg) (by positivity))).trans ?_
      rw [integral_mul_const]
      calc (∫ t in Ioo (-δ₁) δ₁, ε / (t ^ 2 + ε ^ 2)) * (B₀ * C1)
          ≤ π * (B₀ * C1) := mul_le_mul_of_nonneg_right (integral_poisson_Ioo_le_pi hδ₁_pos hε)
            (by positivity)
        _ = π * B₀ * C1 := by ring
    · have : 0 ≤ (L_b * C1 + B₀ * ch.C₀ * D1) * (2 * δ₁) * V_r₁ := by positivity
      have : 0 ≤ B₀ * C1 * V_r₁ := by positivity
      simp only [C₀_far]; linarith
  · rw [hsurf_eq]
    refine (hint_const_ball _ (B₀ * C1) (by positivity) fun y hy1 ↦ ?_).trans
      (le_trans ?_ hCfar_le)
    · rw [norm_mul]
      exact mul_le_mul (hB₀_le y (hball_sub hy1) 0 ⟨neg_lt_zero.mpr ch.hδ, ch.hδ⟩)
        (hK_far y hy1 0 ⟨neg_lt_zero.mpr hδ₁_pos, hδ₁_pos⟩) (norm_nonneg _) hB₀_nonneg
    · have : 0 ≤ (L_b * C1 + B₀ * ch.C₀ * D1) * (2 * δ₁) * V_r₁ := by positivity
      have : 0 ≤ π * B₀ * C1 * V_r₁ := by positivity
      simp only [C₀_far]; linarith

/-- Near-field single-chart uniform bound for `ξ ∈ closedBall 0 (R₀ + 1)`. -/
private lemma chart_near_bounds (hN : 1 ≤ N) {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (ch : LocalGraphChart F) {ψ : EuclideanSpace ℝ (Fin N) → ℂ}
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ)
    {r₁ δ₁ B₀ L_b R₀ L_F Mψ C1 C2 C3 D1 D3 : ℝ}
    (hr₁_lt : r₁ < ch.r) (hδ₁_pos : 0 < δ₁) (hδ₁_lt : δ₁ < ch.δ)
    (hB₀_nonneg : 0 ≤ B₀) (hLb_nonneg : 0 ≤ L_b) (hLF_ge : 1 ≤ L_F) (hMψ_nonneg : 0 ≤ Mψ)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hD1 : 0 ≤ D1) (hD3 : 0 ≤ D3)
    (hB₀_le : ∀ y ∈ ball 0 ch.r, ∀ t ∈ Ioo (-ch.δ) ch.δ,
      ‖((deriv (ch.ϕ y) t : ℝ) : ℂ) * ψ (ch.Phi y t)‖ ≤ B₀)
    (hb_lip : ∀ y ∈ ball 0 ch.r, ∀ t ∈ Ioo (-ch.δ) ch.δ, ∀ s ∈ Ioo (-ch.δ) ch.δ,
      ‖((deriv (ch.ϕ y) t : ℝ) : ℂ) * ψ (ch.Phi y t) -
        ((deriv (ch.ϕ y) s : ℝ) : ℂ) * ψ (ch.Phi y s)‖ ≤ L_b * |t - s|)
    (hPhi_lt : ∀ y ∈ closedBall 0 r₁, ∀ t ∈ Icc (-δ₁) δ₁, ‖ch.Phi y t‖ < R₀)
    (hF_lip : ∀ ξ ∈ closedBall 0 (R₀ + 1), ∀ s ∈ closedBall 0 (R₀ + 1), |F ξ - F s| ≤ L_F * ‖ξ - s‖)
    (hη1 : ∀ z, ‖ηHat z‖ ≤ C1 * (1 + ‖z‖) ^ (-((N + 1 : ℕ) : ℝ)))
    (hη2 : ∀ z, ‖ηHat z‖ ≤ C2 * (1 + ‖z‖) ^ (-((N + 2 : ℕ) : ℝ)))
    (hη3 : ∀ z, ‖ηHat z‖ ≤ C3 * (1 + ‖z‖) ^ (-((N + 3 : ℕ) : ℝ)))
    (hdη1 : ∀ z, ‖fderiv ℝ ηHat z‖ ≤ D1 * (1 + ‖z‖) ^ (-((N + 1 : ℕ) : ℝ)))
    (hdη3 : ∀ z, ‖fderiv ℝ ηHat z‖ ≤ D3 * (1 + ‖z‖) ^ (-((N + 3 : ℕ) : ℝ)))
    (k : ℕ) {ε : ℝ} (ξ : EuclideanSpace ℝ (Fin N)) (hε : 0 < ε)
    (hξK : ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (R₀ + 1))
    (hH_joint : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦
      ((deriv (ch.ϕ p.1) p.2 : ℝ) : ℂ) * ψ (ch.Phi p.1 p.2) *
        dyadicKernel ηHat k (ξ - ch.Phi p.1 p.2)) (closedBall 0 r₁ ×ˢ Icc (-δ₁) δ₁))
    (hH_prod_int : Integrable (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦
      ((deriv (ch.ϕ p.1) p.2 : ℝ) : ℂ) * ψ (ch.Phi p.1 p.2) *
        dyadicKernel ηHat k (ξ - ch.Phi p.1 p.2))
      ((volume.restrict (ball 0 r₁)).prod (volume.restrict (Ioo (-δ₁) δ₁))))
    (hL1_mass : ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
      ∫ t in Ioo (-δ₁) δ₁, ‖((deriv (ch.ϕ y) t : ℝ) : ℂ) * ψ (ch.Phi y t)‖ *
        ‖dyadicKernel ηHat k (ξ - ch.Phi y t)‖ ≤ Mψ * ∫ u : EuclideanSpace ℝ (Fin N), ‖ηHat u‖)
    (hreg_eq : regDyadicConv F ψ ηHat k ε ξ =
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁, ∫ t in Ioo (-δ₁) δ₁,
        ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * (((deriv (ch.ϕ y) t : ℝ) : ℂ) * ψ (ch.Phi y t)) *
          dyadicKernel ηHat k (ξ - ch.Phi y t))
    (him_eq : imagDyadicConv F ψ ηHat k ε ξ =
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁, ∫ t in Ioo (-δ₁) δ₁,
        ((ε / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * (((deriv (ch.ϕ y) t : ℝ) : ℂ) * ψ (ch.Phi y t)) *
          dyadicKernel ηHat k (ξ - ch.Phi y t))
    (hsurf_eq : surfaceDyadicConv F ψ ηHat k ξ =
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
        (((deriv (ch.ϕ y) 0 : ℝ) : ℂ) * ψ (ch.Phi y 0)) *
          dyadicKernel ηHat k (ξ - ch.Phi y 0)) :
    let I_sl := ∫ u : EuclideanSpace ℝ (Fin (N - 1)), (1 + ‖u‖) ^ (-((N + 1 : ℕ) : ℝ))
    let I_η := ∫ u : EuclideanSpace ℝ (Fin N), ‖ηHat u‖
    let C_near := 3 * Mψ * I_η +
      3 * (2 * L_b * C1 * I_sl + 2 * B₀ * ch.C₀ * D1 * I_sl + (π + 1) * B₀ * C1 * I_sl) +
      2 * (L_b * C3 * I_sl * (2 * L_F) ^ 2 + B₀ * ch.C₀ * D3 * I_sl * (2 * L_F) ^ 2 +
        (2 * π + 2) * L_F * B₀ * C2 * I_sl) + 1
    ‖regDyadicConv F ψ ηHat k ε ξ‖ ≤ C_near / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) ∧
    ‖imagDyadicConv F ψ ηHat k ε ξ‖ ≤ C_near / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) ∧
    ‖surfaceDyadicConv F ψ ηHat k ξ‖ ≤ C_near / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by
  intro I_sl I_η C_near
  let b : EuclideanSpace ℝ (Fin (N - 1)) → ℝ → ℂ :=
    fun y t ↦ ((deriv (ch.ϕ y) t : ℝ) : ℂ) * ψ (ch.Phi y t)
  have hC₀_pos : 0 < ch.C₀ := ch.hc₀.trans_le ch.hC₀
  have hLF_pos : 0 < L_F := by linarith
  have hIsl_nonneg : 0 ≤ I_sl := integral_nonneg fun _ ↦ by positivity
  have hIη_nonneg : 0 ≤ I_η := integral_nonneg fun _ ↦ norm_nonneg _
  have hball_sub : ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁ ⊆ ball 0 ch.r :=
    ball_subset_ball hr₁_lt.le
  have hIoo_sub : Ioo (-δ₁) δ₁ ⊆ Ioo (-ch.δ) ch.δ := Ioo_subset_Ioo (by linarith) hδ₁_lt.le
  have hden_pos : 0 < (2 : ℝ) ^ (-(k : ℝ)) + |F ξ| := by positivity
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2kn_pos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℝ)) := by positivity
  let y_ξ := EuclideanSpace.dropLastCoord (ch.Q.symm (ξ - ch.ξ₀))
  have hdist_y : ∀ y τ, ‖y_ξ - y‖ ≤ ‖ξ - ch.Phi y τ‖ := fun y τ ↦
    norm_dropLastCoord_le_norm_sub_chart hN ch.ξ₀ ch.Q ξ y (ch.ϕ y τ)
  let sl : EuclideanSpace ℝ (Fin (N - 1)) → ℝ :=
    fun y ↦ (2 : ℝ) ^ (k * N) * (1 + (2 : ℝ) ^ k * ‖y_ξ - y‖) ^ (-((N + 1 : ℕ) : ℝ))
  have hsl_int : Integrable sl volume := integrable_slice_dyadic_decay hN k y_ξ
  have hsl_ball_le : ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁, sl y ≤
      (2 : ℝ) ^ k * I_sl := by
    rw [← integral_slice_dyadic_decay hN k y_ξ]
    exact setIntegral_le_integral hsl_int (Eventually.of_forall fun _ ↦ by positivity)
  let η₀ : ℝ := max ((2 : ℝ) ^ (-(k : ℝ))) (|F ξ| / 2)
  let η : ℝ := min δ₁ η₀
  have hη₀_pos : 0 < η₀ := lt_of_lt_of_le h2kn_pos (le_max_left _ _)
  have hη_pos : 0 < η := lt_min hδ₁_pos hη₀_pos
  have hη_le_δ₁ : η ≤ δ₁ := min_le_left _ _
  have hη_le_η₀ : η ≤ η₀ := min_le_right _ _
  have hden_le_3η₀ : (2 : ℝ) ^ (-(k : ℝ)) + |F ξ| ≤ 3 * η₀ := by
    linarith [le_max_left ((2 : ℝ) ^ (-(k : ℝ))) (|F ξ| / 2),
      le_max_right ((2 : ℝ) ^ (-(k : ℝ))) (|F ξ| / 2)]
  have hinv_η₀ : η₀⁻¹ ≤ 3 / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by
    rw [le_div_iff₀ hden_pos, inv_mul_le_iff₀ hη₀_pos]; linarith
  have hbt_cont : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
      ContinuousOn (fun t ↦ b y t * dyadicKernel ηHat k (ξ - ch.Phi y t)) (Icc (-δ₁) δ₁) :=
    fun y hy1 ↦ hH_joint.comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht ↦ ⟨ball_subset_closedBall hy1, ht⟩
  have hsplit_int : ∀ (w : ℝ → ℝ), Continuous w →
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
        ∫ t in Ioo (-δ₁) δ₁, ((w t : ℝ) : ℂ) * b y t * dyadicKernel ηHat k (ξ - ch.Phi y t) =
      (∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
        ∫ t in Ioo (-η) η, ((w t : ℝ) : ℂ) * b y t * dyadicKernel ηHat k (ξ - ch.Phi y t)) +
      (∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
        ∫ t in Ioo (-δ₁) δ₁ \ Ioo (-η) η,
          ((w t : ℝ) : ℂ) * b y t * dyadicKernel ηHat k (ξ - ch.Phi y t)) := by
    intro w hw
    have hsub_I : Ioo (-η) η ⊆ Ioo (-δ₁) δ₁ := Ioo_subset_Ioo (by linarith) hη_le_δ₁
    have hprod_w : ∀ S : Set ℝ, S ⊆ Ioo (-δ₁) δ₁ →
        IntegrableOn (fun y ↦ ∫ t in S,
          ((w t : ℝ) : ℂ) * b y t * dyadicKernel ηHat k (ξ - ch.Phi y t)) (ball 0 r₁) volume := by
      intro S hS
      have hc1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦
          ((w p.2 : ℝ) : ℂ) * (b p.1 p.2 * dyadicKernel ηHat k (ξ - ch.Phi p.1 p.2)))
          (closedBall 0 r₁ ×ˢ Icc (-δ₁) δ₁) :=
        ((Complex.continuous_ofReal.comp hw).comp continuous_snd).continuousOn.mul hH_joint
      have hc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦
          ((w p.2 : ℝ) : ℂ) * b p.1 p.2 * dyadicKernel ηHat k (ξ - ch.Phi p.1 p.2))
          (closedBall 0 r₁ ×ˢ Icc (-δ₁) δ₁) := hc1.congr fun p _ ↦ by ring
      have hint_p : Integrable (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦
          ((w p.2 : ℝ) : ℂ) * b p.1 p.2 * dyadicKernel ηHat k (ξ - ch.Phi p.1 p.2))
          ((volume.restrict (ball 0 r₁)).prod (volume.restrict S)) := by
        rw [Measure.prod_restrict]
        exact (hc.integrableOn_compact
          ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set
          (Set.prod_mono ball_subset_closedBall (hS.trans Ioo_subset_Icc_self))
      exact hint_p.integral_prod_left
    rw [← integral_add (hprod_w _ hsub_I) (hprod_w _ sdiff_subset)]
    refine setIntegral_congr_fun measurableSet_ball fun y hy1 ↦ ?_
    have hc_t : ContinuousOn (fun t ↦
        ((w t : ℝ) : ℂ) * b y t * dyadicKernel ηHat k (ξ - ch.Phi y t)) (Icc (-δ₁) δ₁) :=
      ((Complex.continuous_ofReal.comp hw).continuousOn.mul (hbt_cont y hy1)).congr fun t _ ↦ by
        simp only [Pi.mul_apply, Function.comp_apply]; ring
    have hgt_int : IntegrableOn (fun t ↦
        ((w t : ℝ) : ℂ) * b y t * dyadicKernel ηHat k (ξ - ch.Phi y t)) (Ioo (-δ₁) δ₁) volume :=
      hc_t.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [← setIntegral_union disjoint_sdiff_self_right (measurableSet_Ioo.diff measurableSet_Ioo)
      (hgt_int.mono_set hsub_I) (hgt_int.mono_set sdiff_subset), union_sdiff_cancel hsub_I]
  have houter_le : ∀ (w : ℝ → ℝ),
      (∀ t ∈ Ioo (-δ₁) δ₁ \ Ioo (-η) η, |w t| ≤ η₀⁻¹) →
      ‖∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
        ∫ t in Ioo (-δ₁) δ₁ \ Ioo (-η) η,
          ((w t : ℝ) : ℂ) * b y t * dyadicKernel ηHat k (ξ - ch.Phi y t)‖ ≤
        (3 * Mψ * I_η) / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by
    intro w hw
    have hdom_int : IntegrableOn (fun y ↦ η₀⁻¹ * ∫ t in Ioo (-δ₁) δ₁,
        ‖b y t‖ * ‖dyadicKernel ηHat k (ξ - ch.Phi y t)‖) (ball 0 r₁) volume := by
      have hnorm_p : Integrable (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦
          ‖b p.1 p.2‖ * ‖dyadicKernel ηHat k (ξ - ch.Phi p.1 p.2)‖)
          ((volume.restrict (ball 0 r₁)).prod (volume.restrict (Ioo (-δ₁) δ₁))) :=
        hH_prod_int.norm.congr (Eventually.of_forall fun p ↦ norm_mul _ _)
      exact hnorm_p.integral_prod_left.const_mul η₀⁻¹
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
        ‖∫ t in Ioo (-δ₁) δ₁ \ Ioo (-η) η,
          ((w t : ℝ) : ℂ) * b y t * dyadicKernel ηHat k (ξ - ch.Phi y t)‖ ≤
        η₀⁻¹ * ∫ t in Ioo (-δ₁) δ₁, ‖b y t‖ * ‖dyadicKernel ηHat k (ξ - ch.Phi y t)‖ := by
      intro y hy1
      have hnorm_t : IntegrableOn (fun t ↦ ‖b y t‖ * ‖dyadicKernel ηHat k (ξ - ch.Phi y t)‖)
          (Ioo (-δ₁) δ₁) volume :=
        (((hbt_cont y hy1).norm.integrableOn_Icc).mono_set Ioo_subset_Icc_self).congr_fun
          (fun t _ ↦ norm_mul _ _) measurableSet_Ioo
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hnorm_t.mono_set sdiff_subset |>.const_mul η₀⁻¹) ?_).trans ?_
      · filter_upwards [ae_restrict_mem (measurableSet_Ioo.diff measurableSet_Ioo)] with t ht
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hw t ht) (by positivity)
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hnorm_t (Eventually.of_forall fun _ ↦ by positivity)
            (Eventually.of_forall fun _ h ↦ h.1)) (by positivity)
    have hle1 : ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
        ‖∫ t in Ioo (-δ₁) δ₁ \ Ioo (-η) η,
          ((w t : ℝ) : ℂ) * b y t * dyadicKernel ηHat k (ξ - ch.Phi y t)‖ ≤ η₀⁻¹ * (Mψ * I_η) := by
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom_int
        (by filter_upwards [ae_restrict_mem measurableSet_ball] with y hy; exact hpt y hy)).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hL1_mass (by positivity)
    refine hle1.trans ?_
    calc η₀⁻¹ * (Mψ * I_η) ≤ (3 / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|)) * (Mψ * I_η) :=
          mul_le_mul_of_nonneg_right hinv_η₀ (by positivity)
      _ = (3 * Mψ * I_η) / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by ring
  have hη₀_out : ∀ t ∈ Ioo (-δ₁) δ₁ \ Ioo (-η) η, η₀ ≤ |t| := by
    rintro t ⟨ht1, ht2⟩
    have hη_eq : η = η₀ := by
      by_contra hne
      have hδ_lt : δ₁ < η₀ := lt_of_le_of_ne (not_le.mp fun h ↦ hne (min_eq_right h)).le
        (fun h ↦ hne (by simp [η, h]))
      have : η = δ₁ := min_eq_left hδ_lt.le
      rw [this] at ht2; exact ht2 ht1
    rw [hη_eq] at ht2; by_contra hlt; exact ht2 (abs_lt.mp (not_le.mp hlt))
  have hw_reg_out : ∀ t ∈ Ioo (-δ₁) δ₁ \ Ioo (-η) η, |t / (t ^ 2 + ε ^ 2)| ≤ η₀⁻¹ := fun t ht ↦ by
    have hη₀_le := hη₀_out t ht
    rw [abs_div, abs_of_pos (by positivity : 0 < t ^ 2 + ε ^ 2), div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ η₀⁻¹ * |t| := by rw [inv_mul_eq_div, one_le_div hη₀_pos]; exact hη₀_le
    have h2 : |t| ^ 2 ≤ t ^ 2 + ε ^ 2 := by rw [sq_abs]; linarith only [sq_nonneg ε]
    calc |t| = 1 * |t| := (one_mul _).symm
      _ ≤ (η₀⁻¹ * |t|) * |t| := mul_le_mul_of_nonneg_right h1 (abs_nonneg t)
      _ = η₀⁻¹ * |t| ^ 2 := by ring
      _ ≤ η₀⁻¹ * (t ^ 2 + ε ^ 2) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hη₀_pos.le)
  have hw_im_out : ∀ t ∈ Ioo (-δ₁) δ₁ \ Ioo (-η) η, |ε / (t ^ 2 + ε ^ 2)| ≤ η₀⁻¹ := fun t ht ↦ by
    have hη₀_le := hη₀_out t ht
    rw [abs_of_pos (by positivity : 0 < ε / (t ^ 2 + ε ^ 2)), div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ η₀⁻¹ * |t| := by rw [inv_mul_eq_div, one_le_div hη₀_pos]; exact hη₀_le
    have h2 : |t| * ε ≤ t ^ 2 + ε ^ 2 := by
      have hsq : 0 ≤ (|t| - ε) ^ 2 := sq_nonneg _
      have habs : |t| ^ 2 = t ^ 2 := sq_abs t
      have hmul : 0 ≤ |t| * ε := mul_nonneg (abs_nonneg t) hε.le
      linarith only [hsq, habs, hmul]
    calc ε = 1 * ε := (one_mul _).symm
      _ ≤ (η₀⁻¹ * |t|) * ε := mul_le_mul_of_nonneg_right h1 hε.le
      _ = η₀⁻¹ * (|t| * ε) := by ring
      _ ≤ η₀⁻¹ * (t ^ 2 + ε ^ 2) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hη₀_pos.le)
  have hw_reg_cont : Continuous (fun t : ℝ ↦ t / (t ^ 2 + ε ^ 2)) :=
    continuous_id.div ((continuous_id.pow 2).add continuous_const) fun t ↦ by
      have hpos : 0 < t ^ 2 + ε ^ 2 := by positivity
      exact hpos.ne'
  have hw_im_cont : Continuous (fun t : ℝ ↦ ε / (t ^ 2 + ε ^ 2)) :=
    continuous_const.div ((continuous_id.pow 2).add continuous_const) fun t ↦ by
      have hpos : 0 < t ^ 2 + ε ^ 2 := by positivity
      exact hpos.ne'
  have hint_sl : ∀ (f_y : EuclideanSpace ℝ (Fin (N - 1)) → ℂ) (A : ℝ), 0 ≤ A →
      (∀ y ∈ ball 0 r₁, ‖f_y y‖ ≤ A * sl y) →
      ‖∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁, f_y y‖ ≤ A * ((2 : ℝ) ^ k * I_sl) :=
    fun f_y A hA hbd ↦ by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hsl_int.integrableOn.const_mul A) (by
          filter_upwards [ae_restrict_mem measurableSet_ball] with y hy; exact hbd y hy)).trans ?_
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hsl_ball_le hA
  have him_inner_pt : ∀ (y : EuclideanSpace ℝ (Fin (N - 1))) (MK : ℝ),
      y ∈ ball 0 r₁ → 0 ≤ MK →
      (∀ τ ∈ Ioo (-η) η, ‖dyadicKernel ηHat k (ξ - ch.Phi y τ)‖ ≤ MK) →
      ‖∫ t in Ioo (-η) η,
          ((ε / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * b y t * dyadicKernel ηHat k (ξ - ch.Phi y t)‖ ≤
        π * B₀ * MK := fun y MK hy1 hMK hbdK ↦ by
    have hy := hball_sub hy1
    have hη_sub : Ioo (-η) η ⊆ Ioo (-ch.δ) ch.δ :=
      (Ioo_subset_Ioo (neg_le_neg hη_le_δ₁) hη_le_δ₁).trans hIoo_sub
    have hpois_int : IntegrableOn (fun t : ℝ ↦ ε / (t ^ 2 + ε ^ 2)) (Ioo (-η) η) volume :=
      (hw_im_cont.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hpois_int.mul_const (B₀ * MK)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ ε / (t ^ 2 + ε ^ 2)), mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hB₀_le y hy t (hη_sub ht)) (hbdK t ht) (norm_nonneg _) hB₀_nonneg)
          (by positivity))).trans ?_
    rw [integral_mul_const]
    calc (∫ t in Ioo (-η) η, ε / (t ^ 2 + ε ^ 2)) * (B₀ * MK)
        ≤ π * (B₀ * MK) := mul_le_mul_of_nonneg_right (integral_poisson_Ioo_le_pi hη_pos hε)
          (by positivity)
      _ = π * B₀ * MK := by ring
  by_cases hsmall : |F ξ| ≤ 2 * (2 : ℝ) ^ (-(k : ℝ))
  · -- Subcase 2a: `|F ξ| ≤ 2 · 2^{-k}`.
    have hη_le_2k : η ≤ (2 : ℝ) ^ (-(k : ℝ)) :=
      hη_le_η₀.trans (max_le le_rfl (by linarith only [hsmall]))
    have h2k_mul_η : (2 : ℝ) ^ k * η ≤ 1 := by
      calc (2 : ℝ) ^ k * η ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℝ)) :=
            mul_le_mul_of_nonneg_left hη_le_2k (by positivity)
        _ = 1 := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, mul_inv_cancel₀ (by positivity)]
    have hη_le_one : η ≤ 1 := hη_le_2k.trans (by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
    have h2k_le_den : (2 : ℝ) ^ k ≤ 3 / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by
      rw [le_div_iff₀ hden_pos]
      have h1 : (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℝ)) = 1 := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, mul_inv_cancel₀ (by positivity)]
      calc (2 : ℝ) ^ k * ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|)
          ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ (-(k : ℝ)) + 2 * (2 : ℝ) ^ (-(k : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith only [hsmall]) h2k_pos.le
        _ = 3 * ((2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℝ))) := by ring
        _ = 3 := by rw [h1, mul_one]
    have hmono_sl : ∀ y τ, (1 + ‖((2 : ℝ) ^ k : ℝ) • (ξ - ch.Phi y τ)‖) ^ (-((N + 1 : ℕ) : ℝ)) ≤
        (1 + (2 : ℝ) ^ k * ‖y_ξ - y‖) ^ (-((N + 1 : ℕ) : ℝ)) := fun y τ ↦ by
      rw [norm_smul, Real.norm_of_nonneg h2k_pos.le, Real.rpow_neg (by positivity),
        Real.rpow_neg (by positivity), Real.rpow_natCast, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hdist_y y τ) h2k_pos.le)) _)
    have hK_sl : ∀ y τ, ‖dyadicKernel ηHat k (ξ - ch.Phi y τ)‖ ≤ C1 * sl y := fun y τ ↦ by
      rw [norm_dyadicKernel_eq]
      calc (2 : ℝ) ^ (k * N) * ‖ηHat (((2 : ℝ) ^ k : ℝ) • (ξ - ch.Phi y τ))‖
          ≤ (2 : ℝ) ^ (k * N) * (C1 * (1 + ‖((2 : ℝ) ^ k : ℝ) • (ξ - ch.Phi y τ)‖) ^
              (-((N + 1 : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left (hη1 _) (by positivity)
        _ ≤ (2 : ℝ) ^ (k * N) * (C1 * (1 + (2 : ℝ) ^ k * ‖y_ξ - y‖) ^ (-((N + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmono_sl y τ) hC1) (by positivity)
        _ = C1 * sl y := by simp only [sl]; ring
    have hD_sl : ∀ y ∈ ball 0 r₁, ∀ τ ∈ Ioo (-η) η,
        ‖fderiv ℝ (fun u ↦ dyadicKernel ηHat k (ξ - ch.Phi y u)) τ‖ ≤
          ch.C₀ * D1 * (2 : ℝ) ^ k * sl y := fun y hy1 τ hτ ↦ by
      have hτc := ((Ioo_subset_Ioo (neg_le_neg hη_le_δ₁) hη_le_δ₁).trans hIoo_sub) hτ
      refine (chart_k_deriv hN ch ηHat k ξ (hball_sub hy1) hτc).2.trans ?_
      calc ch.C₀ * (2 : ℝ) ^ (k * N + k) * ‖fderiv ℝ ηHat (((2 : ℝ) ^ k : ℝ) • (ξ - ch.Phi y τ))‖
          ≤ ch.C₀ * (2 : ℝ) ^ (k * N + k) *
              (D1 * (1 + ‖((2 : ℝ) ^ k : ℝ) • (ξ - ch.Phi y τ)‖) ^ (-((N + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (hdη1 _) (by positivity)
        _ ≤ ch.C₀ * (2 : ℝ) ^ (k * N + k) *
              (D1 * (1 + (2 : ℝ) ^ k * ‖y_ξ - y‖) ^ (-((N + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmono_sl y τ) hD1) (by positivity)
        _ = ch.C₀ * D1 * (2 : ℝ) ^ k * sl y := by simp only [sl, pow_add]; ring
    have hrest_nonneg : 0 ≤ 2 * (L_b * C3 * I_sl * (2 * L_F) ^ 2 +
        B₀ * ch.C₀ * D3 * I_sl * (2 * L_F) ^ 2 + (2 * π + 2) * L_F * B₀ * C2 * I_sl) := by
      positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [hreg_eq, hsplit_int _ hw_reg_cont]
      refine (norm_add_le _ _).trans ?_
      have hin : ‖∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
          ∫ t in Ioo (-η) η,
            ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * b y t * dyadicKernel ηHat k (ξ - ch.Phi y t)‖ ≤
          (2 * L_b * C1 + 2 * B₀ * ch.C₀ * D1) * ((2 : ℝ) ^ k * I_sl) :=
        hint_sl _ _ (by positivity) fun y hy1 ↦ by
          have hpt := chart_reg_inner_pt hN ch ηHat hr₁_lt hδ₁_lt hB₀_nonneg hLb_nonneg hB₀_le
            hb_lip k ξ y (C1 * sl y) (ch.C₀ * D1 * (2 : ℝ) ^ k * sl y) hε hη_pos hη_le_δ₁ hy1
            (by positivity) (by positivity) (hbt_cont y hy1) (fun τ _ ↦ hK_sl y τ)
            (fun τ hτ ↦ hD_sl y hy1 τ hτ)
          refine hpt.trans ?_
          have h1 : L_b * (C1 * sl y) * (2 * η) ≤ 2 * L_b * C1 * sl y := by
            calc L_b * (C1 * sl y) * (2 * η) = 2 * (L_b * C1 * sl y) * η := by ring
              _ ≤ 2 * (L_b * C1 * sl y) * 1 := mul_le_mul_of_nonneg_left hη_le_one (by positivity)
              _ = 2 * L_b * C1 * sl y := by ring
          have h2 : B₀ * (ch.C₀ * D1 * (2 : ℝ) ^ k * sl y) * (2 * η) ≤
              2 * B₀ * ch.C₀ * D1 * sl y := by
            calc B₀ * (ch.C₀ * D1 * (2 : ℝ) ^ k * sl y) * (2 * η)
                = 2 * (B₀ * ch.C₀ * D1 * sl y) * ((2 : ℝ) ^ k * η) := by ring
              _ ≤ 2 * (B₀ * ch.C₀ * D1 * sl y) * 1 :=
                  mul_le_mul_of_nonneg_left h2k_mul_η (by positivity)
              _ = 2 * B₀ * ch.C₀ * D1 * sl y := by ring
          calc (L_b * (C1 * sl y) + B₀ * (ch.C₀ * D1 * (2 : ℝ) ^ k * sl y)) * (2 * η)
              = L_b * (C1 * sl y) * (2 * η) +
                B₀ * (ch.C₀ * D1 * (2 : ℝ) ^ k * sl y) * (2 * η) := by ring
            _ ≤ 2 * L_b * C1 * sl y + 2 * B₀ * ch.C₀ * D1 * sl y := add_le_add h1 h2
            _ = (2 * L_b * C1 + 2 * B₀ * ch.C₀ * D1) * sl y := by ring
      have hin' : (2 * L_b * C1 + 2 * B₀ * ch.C₀ * D1) * ((2 : ℝ) ^ k * I_sl) ≤
          (3 * (2 * L_b * C1 * I_sl + 2 * B₀ * ch.C₀ * D1 * I_sl)) /
            ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by
        calc (2 * L_b * C1 + 2 * B₀ * ch.C₀ * D1) * ((2 : ℝ) ^ k * I_sl)
            = (2 : ℝ) ^ k * (2 * L_b * C1 * I_sl + 2 * B₀ * ch.C₀ * D1 * I_sl) := by ring
          _ ≤ (3 / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|)) *
                (2 * L_b * C1 * I_sl + 2 * B₀ * ch.C₀ * D1 * I_sl) :=
              mul_le_mul_of_nonneg_right h2k_le_den (by positivity)
          _ = _ := by ring
      have hout := houter_le _ hw_reg_out
      have hsum : (3 * (2 * L_b * C1 * I_sl + 2 * B₀ * ch.C₀ * D1 * I_sl)) /
          ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) + (3 * Mψ * I_η) / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) ≤
          C_near / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by
        rw [← add_div]; refine div_le_div_of_nonneg_right ?_ hden_pos.le
        have hpos1 : 0 ≤ (π + 1) * B₀ * C1 * I_sl := by positivity
        simp only [C_near]; linarith only [hpos1, hrest_nonneg]
      exact (add_le_add (hin.trans hin') hout).trans hsum
    · rw [him_eq, hsplit_int _ hw_im_cont]
      refine (norm_add_le _ _).trans ?_
      have hin : ‖∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
          ∫ t in Ioo (-η) η,
            ((ε / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * b y t * dyadicKernel ηHat k (ξ - ch.Phi y t)‖ ≤
          (π * B₀ * C1) * ((2 : ℝ) ^ k * I_sl) :=
        hint_sl _ _ (by positivity) fun y hy1 ↦ by
          simpa [mul_assoc] using him_inner_pt y (C1 * sl y) hy1 (by positivity)
            (fun τ _ ↦ hK_sl y τ)
      have hin' : (π * B₀ * C1) * ((2 : ℝ) ^ k * I_sl) ≤
          (3 * (π * B₀ * C1 * I_sl)) / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by
        calc (π * B₀ * C1) * ((2 : ℝ) ^ k * I_sl) = (2 : ℝ) ^ k * (π * B₀ * C1 * I_sl) := by ring
          _ ≤ (3 / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|)) * (π * B₀ * C1 * I_sl) :=
              mul_le_mul_of_nonneg_right h2k_le_den (by positivity)
          _ = _ := by ring
      have hout := houter_le _ hw_im_out
      have hsum : (3 * (π * B₀ * C1 * I_sl)) / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) +
          (3 * Mψ * I_η) / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) ≤
          C_near / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by
        rw [← add_div]; refine div_le_div_of_nonneg_right ?_ hden_pos.le
        have hpos1 : 0 ≤ B₀ * C1 * I_sl := by positivity
        have hpos2 : 0 ≤ 2 * L_b * C1 * I_sl + 2 * B₀ * ch.C₀ * D1 * I_sl := by positivity
        simp only [C_near]; linarith only [hpos1, hpos2, hrest_nonneg]
      exact (add_le_add (hin.trans hin') hout).trans hsum
    · rw [hsurf_eq]
      have hsf : ‖∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
          b y 0 * dyadicKernel ηHat k (ξ - ch.Phi y 0)‖ ≤ (B₀ * C1) * ((2 : ℝ) ^ k * I_sl) :=
        hint_sl _ _ (by positivity) fun y hy1 ↦ by
          rw [norm_mul]
          exact (mul_le_mul (hB₀_le y (hball_sub hy1) 0 ⟨neg_lt_zero.mpr ch.hδ, ch.hδ⟩)
            (hK_sl y 0) (norm_nonneg _) hB₀_nonneg).trans_eq (by ring)
      refine hsf.trans ?_
      calc (B₀ * C1) * ((2 : ℝ) ^ k * I_sl) = (2 : ℝ) ^ k * (B₀ * C1 * I_sl) := by ring
        _ ≤ (3 / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|)) * (B₀ * C1 * I_sl) :=
            mul_le_mul_of_nonneg_right h2k_le_den (by positivity)
        _ = (3 * (B₀ * C1 * I_sl)) / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by ring
        _ ≤ C_near / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by
            refine div_le_div_of_nonneg_right ?_ hden_pos.le
            have hpos1 : 0 ≤ 3 * Mψ * I_η := by positivity
            have hpos2 : 0 ≤ 2 * L_b * C1 * I_sl + 2 * B₀ * ch.C₀ * D1 * I_sl := by positivity
            have hpos3 : 0 ≤ π * B₀ * C1 * I_sl := by positivity
            simp only [C_near]; linarith only [hpos1, hpos2, hpos3, hrest_nonneg]
  · -- Subcase 2b: `2 · 2^{-k} < |F ξ|`.
    have hbig : 2 * (2 : ℝ) ^ (-(k : ℝ)) < |F ξ| := not_le.mp hsmall
    have hFξ_pos : 0 < |F ξ| := by linarith only [hbig, h2kn_pos]
    have hη_le_half : η ≤ |F ξ| / 2 :=
      hη_le_η₀.trans (max_le (by linarith only [hbig]) le_rfl)
    have hinv_Fξ : |F ξ|⁻¹ ≤ 2 / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by
      rw [le_div_iff₀ hden_pos, inv_mul_le_iff₀ hFξ_pos]; linarith only [hbig, h2kn_pos]
    have hdist_vert : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
        ∀ τ ∈ Ioo (-η) η, |F ξ| / (2 * L_F) ≤ ‖ξ - ch.Phi y τ‖ := by
      intro y hy1 τ hτ
      have hτ_abs : |τ| ≤ |F ξ| / 2 := (abs_lt.mpr hτ).le.trans hη_le_half
      have hτ_Ioo : τ ∈ Ioo (-δ₁) δ₁ := Ioo_subset_Ioo (neg_le_neg hη_le_δ₁) hη_le_δ₁ hτ
      have hPhi_mem : ch.Phi y τ ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (R₀ + 1) := by
        rw [mem_closedBall, dist_zero_right]
        have hlt := hPhi_lt y (ball_subset_closedBall hy1) τ (Ioo_subset_Icc_self hτ_Ioo)
        linarith only [hlt]
      have hlip := hF_lip ξ hξK (ch.Phi y τ) hPhi_mem
      have hFPhi : F (ch.Phi y τ) = τ := ch.hsol y (hball_sub hy1) τ (hIoo_sub hτ_Ioo)
      rw [hFPhi] at hlip
      have hsub_ge : |F ξ| / 2 ≤ |F ξ - τ| := by
        have htri := abs_sub_abs_le_abs_sub (F ξ) τ
        linarith only [htri, hτ_abs]
      rw [div_le_iff₀ (by positivity)]
      calc |F ξ| = 2 * (|F ξ| / 2) := by ring
        _ ≤ 2 * |F ξ - τ| := by linarith only [hsub_ge]
        _ ≤ 2 * (L_F * ‖ξ - ch.Phi y τ‖) := by linarith only [hlip]
        _ = ‖ξ - ch.Phi y τ‖ * (2 * L_F) := by ring
    have hK_p : ∀ (y : EuclideanSpace ℝ (Fin (N - 1))) (τ : ℝ) (p : ℕ) (Cp : ℝ),
        y ∈ ball 0 r₁ → τ ∈ Ioo (-η) η → 0 ≤ Cp →
        (∀ z, ‖ηHat z‖ ≤ Cp * (1 + ‖z‖) ^ (-((N + 1 + p : ℕ) : ℝ))) →
        ‖dyadicKernel ηHat k (ξ - ch.Phi y τ)‖ ≤
          Cp * ((2 : ℝ) ^ k * |F ξ| / (2 * L_F)) ^ (-(p : ℝ)) * sl y := by
      intro y τ p Cp hy1 hτ hCp hηp
      have hb_pos : 0 < (2 : ℝ) ^ k * ‖ξ - ch.Phi y τ‖ :=
        mul_pos h2k_pos (lt_of_lt_of_le (by positivity) (hdist_vert y hy1 τ hτ))
      have hsp := chart_split_pow N p (by positivity) hb_pos
        (mul_le_mul_of_nonneg_left (hdist_y y τ) h2k_pos.le)
      have hlow : (2 : ℝ) ^ k * |F ξ| / (2 * L_F) ≤ (2 : ℝ) ^ k * ‖ξ - ch.Phi y τ‖ := by
        calc (2 : ℝ) ^ k * |F ξ| / (2 * L_F) = (2 : ℝ) ^ k * (|F ξ| / (2 * L_F)) := by ring
          _ ≤ (2 : ℝ) ^ k * ‖ξ - ch.Phi y τ‖ :=
              mul_le_mul_of_nonneg_left (hdist_vert y hy1 τ hτ) h2k_pos.le
      have hpow_le : ((2 : ℝ) ^ k * ‖ξ - ch.Phi y τ‖) ^ (-(p : ℝ)) ≤
          ((2 : ℝ) ^ k * |F ξ| / (2 * L_F)) ^ (-(p : ℝ)) := by
        rw [Real.rpow_neg hb_pos.le, Real.rpow_neg (by positivity),
          Real.rpow_natCast, Real.rpow_natCast]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hlow p)
      rw [norm_dyadicKernel_eq]
      have hnorm_sm : ‖((2 : ℝ) ^ k : ℝ) • (ξ - ch.Phi y τ)‖ = (2 : ℝ) ^ k * ‖ξ - ch.Phi y τ‖ := by
        rw [norm_smul, Real.norm_of_nonneg h2k_pos.le]
      calc (2 : ℝ) ^ (k * N) * ‖ηHat (((2 : ℝ) ^ k : ℝ) • (ξ - ch.Phi y τ))‖
          ≤ (2 : ℝ) ^ (k * N) * (Cp * (1 + (2 : ℝ) ^ k * ‖ξ - ch.Phi y τ‖) ^
              (-((N + 1 + p : ℕ) : ℝ))) := by
            rw [← hnorm_sm]; exact mul_le_mul_of_nonneg_left (hηp _) (by positivity)
        _ ≤ (2 : ℝ) ^ (k * N) * (Cp * ((1 + (2 : ℝ) ^ k * ‖y_ξ - y‖) ^ (-((N + 1 : ℕ) : ℝ)) *
              ((2 : ℝ) ^ k * |F ξ| / (2 * L_F)) ^ (-(p : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (hsp.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))) hCp) (by positivity)
        _ = Cp * ((2 : ℝ) ^ k * |F ξ| / (2 * L_F)) ^ (-(p : ℝ)) * sl y := by simp only [sl]; ring
    have hD_p2 : ∀ y ∈ ball 0 r₁, ∀ τ ∈ Ioo (-η) η,
        ‖fderiv ℝ (fun u ↦ dyadicKernel ηHat k (ξ - ch.Phi y u)) τ‖ ≤
          ch.C₀ * D3 * (2 : ℝ) ^ k * ((2 : ℝ) ^ k * |F ξ| / (2 * L_F)) ^ (-(2 : ℝ)) * sl y := by
      intro y hy1 τ hτ
      have hτc := ((Ioo_subset_Ioo (neg_le_neg hη_le_δ₁) hη_le_δ₁).trans hIoo_sub) hτ
      have hb_pos : 0 < (2 : ℝ) ^ k * ‖ξ - ch.Phi y τ‖ :=
        mul_pos h2k_pos (lt_of_lt_of_le (by positivity) (hdist_vert y hy1 τ hτ))
      have hsp := chart_split_pow N 2 (by positivity) hb_pos
        (mul_le_mul_of_nonneg_left (hdist_y y τ) h2k_pos.le)
      have hlow : (2 : ℝ) ^ k * |F ξ| / (2 * L_F) ≤ (2 : ℝ) ^ k * ‖ξ - ch.Phi y τ‖ := by
        calc (2 : ℝ) ^ k * |F ξ| / (2 * L_F) = (2 : ℝ) ^ k * (|F ξ| / (2 * L_F)) := by ring
          _ ≤ (2 : ℝ) ^ k * ‖ξ - ch.Phi y τ‖ :=
              mul_le_mul_of_nonneg_left (hdist_vert y hy1 τ hτ) h2k_pos.le
      have hpow_le : ((2 : ℝ) ^ k * ‖ξ - ch.Phi y τ‖) ^ (-(2 : ℝ)) ≤
          ((2 : ℝ) ^ k * |F ξ| / (2 * L_F)) ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg hb_pos.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hlow (by positivity))
      have hnorm_sm : ‖((2 : ℝ) ^ k : ℝ) • (ξ - ch.Phi y τ)‖ = (2 : ℝ) ^ k * ‖ξ - ch.Phi y τ‖ := by
        rw [norm_smul, Real.norm_of_nonneg h2k_pos.le]
      refine (chart_k_deriv hN ch ηHat k ξ (hball_sub hy1) hτc).2.trans ?_
      have hN3 : (N + 1 + 2 : ℕ) = N + 3 := by omega
      calc ch.C₀ * (2 : ℝ) ^ (k * N + k) * ‖fderiv ℝ ηHat (((2 : ℝ) ^ k : ℝ) • (ξ - ch.Phi y τ))‖
          ≤ ch.C₀ * (2 : ℝ) ^ (k * N + k) *
              (D3 * (1 + (2 : ℝ) ^ k * ‖ξ - ch.Phi y τ‖) ^ (-((N + 1 + 2 : ℕ) : ℝ))) := by
            rw [← hnorm_sm, hN3]; exact mul_le_mul_of_nonneg_left (hdη3 _) (by positivity)
        _ ≤ ch.C₀ * (2 : ℝ) ^ (k * N + k) *
              (D3 * ((1 + (2 : ℝ) ^ k * ‖y_ξ - y‖) ^ (-((N + 1 : ℕ) : ℝ)) *
                ((2 : ℝ) ^ k * |F ξ| / (2 * L_F)) ^ (-(2 : ℝ)))) := by
            have hsp2 : (1 + (2 : ℝ) ^ k * ‖ξ - ch.Phi y τ‖) ^ (-((N + 1 + 2 : ℕ) : ℝ)) ≤
                (1 + (2 : ℝ) ^ k * ‖y_ξ - y‖) ^ (-((N + 1 : ℕ) : ℝ)) *
                  ((2 : ℝ) ^ k * |F ξ| / (2 * L_F)) ^ (-(2 : ℝ)) := by
              simpa using hsp.trans
                (mul_le_mul_of_nonneg_left (by simpa using hpow_le) (by positivity))
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsp2 hD3) (by positivity)
        _ = ch.C₀ * D3 * (2 : ℝ) ^ k * ((2 : ℝ) ^ k * |F ξ| / (2 * L_F)) ^ (-(2 : ℝ)) * sl y := by
            simp only [sl, pow_add]; ring
    have hpow1_eq : ((2 : ℝ) ^ k * |F ξ| / (2 * L_F)) ^ (-((1 : ℕ) : ℝ)) =
        (2 * L_F) * ((2 : ℝ) ^ k)⁻¹ * |F ξ|⁻¹ := by
      rw [Nat.cast_one, Real.rpow_neg_one, inv_div]; field_simp [h2k_pos.ne', hFξ_pos.ne']
    have hpow2_eq : ((2 : ℝ) ^ k * |F ξ| / (2 * L_F)) ^ (-(2 : ℝ)) =
        (2 * L_F) ^ 2 * (((2 : ℝ) ^ k) ^ 2)⁻¹ * (|F ξ| ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, div_pow, inv_div, mul_pow]
      field_simp [h2k_pos.ne', hFξ_pos.ne']
    have h2a_nonneg : 0 ≤ 3 * (2 * L_b * C1 * I_sl + 2 * B₀ * ch.C₀ * D1 * I_sl +
        (π + 1) * B₀ * C1 * I_sl) := by positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [hreg_eq, hsplit_int _ hw_reg_cont]
      refine (norm_add_le _ _).trans ?_
      have h2k_inv_le : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have hin : ‖∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
          ∫ t in Ioo (-η) η,
            ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * b y t * dyadicKernel ηHat k (ξ - ch.Phi y t)‖ ≤
          ((L_b * C3 + B₀ * ch.C₀ * D3) * (2 * L_F) ^ 2 * ((2 : ℝ) ^ k)⁻¹ * |F ξ|⁻¹) *
            ((2 : ℝ) ^ k * I_sl) :=
        hint_sl _ _ (by positivity) fun y hy1 ↦ by
          have hpt := chart_reg_inner_pt hN ch ηHat hr₁_lt hδ₁_lt hB₀_nonneg hLb_nonneg hB₀_le
            hb_lip k ξ y
            (C3 * ((2 : ℝ) ^ k * |F ξ| / (2 * L_F)) ^ (-(2 : ℝ)) * sl y)
            (ch.C₀ * D3 * (2 : ℝ) ^ k * ((2 : ℝ) ^ k * |F ξ| / (2 * L_F)) ^ (-(2 : ℝ)) * sl y)
            hε hη_pos hη_le_δ₁ hy1 (by positivity) (by positivity) (hbt_cont y hy1)
            (fun τ hτ ↦ by
              simpa using hK_p y τ 2 C3 hy1 hτ hC3
                (by simpa [show N + 1 + 2 = N + 3 by omega] using hη3))
            (fun τ hτ ↦ hD_p2 y hy1 τ hτ)
          refine hpt.trans ?_
          rw [hpow2_eq]
          have h2η : 2 * η ≤ |F ξ| := by linarith only [hη_le_half]
          calc (L_b * (C3 * ((2 * L_F) ^ 2 * (((2 : ℝ) ^ k) ^ 2)⁻¹ * (|F ξ| ^ 2)⁻¹) * sl y) +
                B₀ * (ch.C₀ * D3 * (2 : ℝ) ^ k *
                  ((2 * L_F) ^ 2 * (((2 : ℝ) ^ k) ^ 2)⁻¹ * (|F ξ| ^ 2)⁻¹) * sl y)) * (2 * η)
              ≤ (L_b * (C3 * ((2 * L_F) ^ 2 * (((2 : ℝ) ^ k) ^ 2)⁻¹ * (|F ξ| ^ 2)⁻¹) * sl y) +
                B₀ * (ch.C₀ * D3 * (2 : ℝ) ^ k *
                  ((2 * L_F) ^ 2 * (((2 : ℝ) ^ k) ^ 2)⁻¹ * (|F ξ| ^ 2)⁻¹) * sl y)) * |F ξ| :=
                mul_le_mul_of_nonneg_left h2η (by positivity)
            _ = (L_b * C3 * ((2 : ℝ) ^ k)⁻¹ + B₀ * ch.C₀ * D3) *
                  (2 * L_F) ^ 2 * ((2 : ℝ) ^ k)⁻¹ * |F ξ|⁻¹ * sl y := by
                field_simp [h2k_pos.ne', hFξ_pos.ne']
            _ ≤ (L_b * C3 * 1 + B₀ * ch.C₀ * D3) *
                  (2 * L_F) ^ 2 * ((2 : ℝ) ^ k)⁻¹ * |F ξ|⁻¹ * sl y := by gcongr
            _ = _ := by ring
      have hin' : ((L_b * C3 + B₀ * ch.C₀ * D3) * (2 * L_F) ^ 2 * ((2 : ℝ) ^ k)⁻¹ * |F ξ|⁻¹) *
          ((2 : ℝ) ^ k * I_sl) ≤
          (2 * (L_b * C3 * I_sl * (2 * L_F) ^ 2 + B₀ * ch.C₀ * D3 * I_sl * (2 * L_F) ^ 2)) /
            ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by
        have hcancel : ((L_b * C3 + B₀ * ch.C₀ * D3) * (2 * L_F) ^ 2 * ((2 : ℝ) ^ k)⁻¹ * |F ξ|⁻¹) *
            ((2 : ℝ) ^ k * I_sl) =
            |F ξ|⁻¹ * (L_b * C3 * I_sl * (2 * L_F) ^ 2 + B₀ * ch.C₀ * D3 * I_sl * (2 * L_F) ^ 2) :=
          by field_simp [h2k_pos.ne']
        rw [hcancel]
        calc |F ξ|⁻¹ * (L_b * C3 * I_sl * (2 * L_F) ^ 2 + B₀ * ch.C₀ * D3 * I_sl * (2 * L_F) ^ 2)
            ≤ (2 / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|)) *
                (L_b * C3 * I_sl * (2 * L_F) ^ 2 + B₀ * ch.C₀ * D3 * I_sl * (2 * L_F) ^ 2) :=
              mul_le_mul_of_nonneg_right hinv_Fξ (by positivity)
          _ = _ := by ring
      have hout := houter_le _ hw_reg_out
      have hsum : (2 * (L_b * C3 * I_sl * (2 * L_F) ^ 2 + B₀ * ch.C₀ * D3 * I_sl * (2 * L_F) ^ 2)) /
          ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) + (3 * Mψ * I_η) / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) ≤
          C_near / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by
        rw [← add_div]; refine div_le_div_of_nonneg_right ?_ hden_pos.le
        have hpos1 : 0 ≤ (2 * π + 2) * L_F * B₀ * C2 * I_sl := by positivity
        simp only [C_near]; linarith only [hpos1, h2a_nonneg]
      exact (add_le_add (hin.trans hin') hout).trans hsum
    · rw [him_eq, hsplit_int _ hw_im_cont]
      refine (norm_add_le _ _).trans ?_
      have hin : ‖∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
          ∫ t in Ioo (-η) η,
            ((ε / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * b y t * dyadicKernel ηHat k (ξ - ch.Phi y t)‖ ≤
          (π * B₀ * C2 * (2 * L_F) * ((2 : ℝ) ^ k)⁻¹ * |F ξ|⁻¹) * ((2 : ℝ) ^ k * I_sl) :=
        hint_sl _ _ (by positivity) fun y hy1 ↦ by
          have hpt := him_inner_pt y
            (C2 * ((2 : ℝ) ^ k * |F ξ| / (2 * L_F)) ^ (-((1 : ℕ) : ℝ)) * sl y)
            hy1 (by positivity) (fun τ hτ ↦
              hK_p y τ 1 C2 hy1 hτ hC2 (by simpa [show N + 1 + 1 = N + 2 by omega] using hη2))
          rw [hpow1_eq] at hpt; exact hpt.trans_eq (by ring)
      have hin' : (π * B₀ * C2 * (2 * L_F) * ((2 : ℝ) ^ k)⁻¹ * |F ξ|⁻¹) * ((2 : ℝ) ^ k * I_sl) ≤
          (2 * (2 * π * L_F * B₀ * C2 * I_sl)) / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by
        have hcancel : (π * B₀ * C2 * (2 * L_F) * ((2 : ℝ) ^ k)⁻¹ * |F ξ|⁻¹) *
            ((2 : ℝ) ^ k * I_sl) = |F ξ|⁻¹ * (2 * π * L_F * B₀ * C2 * I_sl) := by
          field_simp [h2k_pos.ne']
        rw [hcancel]
        calc |F ξ|⁻¹ * (2 * π * L_F * B₀ * C2 * I_sl)
            ≤ (2 / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|)) * (2 * π * L_F * B₀ * C2 * I_sl) :=
              mul_le_mul_of_nonneg_right hinv_Fξ (by positivity)
          _ = _ := by ring
      have hout := houter_le _ hw_im_out
      have hsum : (2 * (2 * π * L_F * B₀ * C2 * I_sl)) / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) +
          (3 * Mψ * I_η) / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) ≤
          C_near / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by
        rw [← add_div]; refine div_le_div_of_nonneg_right ?_ hden_pos.le
        have hpos1 : 0 ≤ L_b * C3 * I_sl * (2 * L_F) ^ 2 + B₀ * ch.C₀ * D3 * I_sl * (2 * L_F) ^ 2 :=
          by positivity
        have hpos2 : 0 ≤ 2 * L_F * B₀ * C2 * I_sl := by positivity
        simp only [C_near]; linarith only [hpos1, hpos2, h2a_nonneg]
      exact (add_le_add (hin.trans hin') hout).trans hsum
    · rw [hsurf_eq]
      have hsf : ‖∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
          b y 0 * dyadicKernel ηHat k (ξ - ch.Phi y 0)‖ ≤
          (B₀ * C2 * (2 * L_F) * ((2 : ℝ) ^ k)⁻¹ * |F ξ|⁻¹) * ((2 : ℝ) ^ k * I_sl) :=
        hint_sl _ _ (by positivity) fun y hy1 ↦ by
          rw [norm_mul]
          have hK0 := hK_p y 0 1 C2 hy1 ⟨neg_lt_zero.mpr hη_pos, hη_pos⟩ hC2
            (by simpa [show N + 1 + 1 = N + 2 by omega] using hη2)
          rw [hpow1_eq] at hK0
          exact (mul_le_mul (hB₀_le y (hball_sub hy1) 0 ⟨neg_lt_zero.mpr ch.hδ, ch.hδ⟩) hK0
            (norm_nonneg _) hB₀_nonneg).trans_eq (by ring)
      refine hsf.trans ?_
      have hcancel : (B₀ * C2 * (2 * L_F) * ((2 : ℝ) ^ k)⁻¹ * |F ξ|⁻¹) * ((2 : ℝ) ^ k * I_sl) =
          |F ξ|⁻¹ * (2 * L_F * B₀ * C2 * I_sl) := by field_simp [h2k_pos.ne']
      rw [hcancel]
      calc |F ξ|⁻¹ * (2 * L_F * B₀ * C2 * I_sl)
          ≤ (2 / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|)) * (2 * L_F * B₀ * C2 * I_sl) :=
            mul_le_mul_of_nonneg_right hinv_Fξ (by positivity)
        _ = (2 * (2 * L_F * B₀ * C2 * I_sl)) / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by ring
        _ ≤ C_near / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) := by
            refine div_le_div_of_nonneg_right ?_ hden_pos.le
            have hpos1 : 0 ≤ 3 * Mψ * I_η := by positivity
            have hpos2 : 0 ≤ L_b * C3 * I_sl * (2 * L_F) ^ 2 +
                B₀ * ch.C₀ * D3 * I_sl * (2 * L_F) ^ 2 := by positivity
            have hpos3 : 0 ≤ 2 * π * L_F * B₀ * C2 * I_sl := by positivity
            simp only [C_near]; linarith only [hpos1, hpos2, hpos3, h2a_nonneg]

/-- Single-chart Sokhotski–Plemelj `ε → 0⁺` limits for `regDyadicConv` and `imagDyadicConv` via
Fubini, Lipschitz regularity of the slice integral at `t = 0`, and dominated convergence. -/
private lemma chart_limits (hN : 1 ≤ N) {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (ch : LocalGraphChart F) {ψ : EuclideanSpace ℝ (Fin N) → ℂ}
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ)
    {r₁ δ₁ B₀ L_b : ℝ} (hr₁_lt : r₁ < ch.r) (hδ₁_pos : 0 < δ₁) (hδ₁_lt : δ₁ < ch.δ)
    (hB₀_nonneg : 0 ≤ B₀) (hLb_nonneg : 0 ≤ L_b)
    (hB₀_le : ∀ y ∈ ball 0 ch.r, ∀ t ∈ Ioo (-ch.δ) ch.δ,
      ‖((deriv (ch.ϕ y) t : ℝ) : ℂ) * ψ (ch.Phi y t)‖ ≤ B₀)
    (hb_lip : ∀ y ∈ ball 0 ch.r, ∀ t ∈ Ioo (-ch.δ) ch.δ, ∀ s ∈ Ioo (-ch.δ) ch.δ,
      ‖((deriv (ch.ϕ y) t : ℝ) : ℂ) * ψ (ch.Phi y t) -
        ((deriv (ch.ϕ y) s : ℝ) : ℂ) * ψ (ch.Phi y s)‖ ≤ L_b * |t - s|)
    (k : ℕ) (ξ : EuclideanSpace ℝ (Fin N))
    (hH_joint : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦
      ((deriv (ch.ϕ p.1) p.2 : ℝ) : ℂ) * ψ (ch.Phi p.1 p.2) *
        dyadicKernel ηHat k (ξ - ch.Phi p.1 p.2)) (closedBall 0 r₁ ×ˢ Icc (-δ₁) δ₁))
    (hH_prod_int : Integrable (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦
      ((deriv (ch.ϕ p.1) p.2 : ℝ) : ℂ) * ψ (ch.Phi p.1 p.2) *
        dyadicKernel ηHat k (ξ - ch.Phi p.1 p.2))
      ((volume.restrict (ball 0 r₁)).prod (volume.restrict (Ioo (-δ₁) δ₁))))
    (hreg_eq : ∀ {ε : ℝ}, 0 < ε → regDyadicConv F ψ ηHat k ε ξ =
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁, ∫ t in Ioo (-δ₁) δ₁,
        ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * (((deriv (ch.ϕ y) t : ℝ) : ℂ) * ψ (ch.Phi y t)) *
          dyadicKernel ηHat k (ξ - ch.Phi y t))
    (him_eq : ∀ {ε : ℝ}, 0 < ε → imagDyadicConv F ψ ηHat k ε ξ =
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁, ∫ t in Ioo (-δ₁) δ₁,
        ((ε / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * (((deriv (ch.ϕ y) t : ℝ) : ℂ) * ψ (ch.Phi y t)) *
          dyadicKernel ηHat k (ξ - ch.Phi y t))
    (hsurf_eq : surfaceDyadicConv F ψ ηHat k ξ =
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
        (((deriv (ch.ϕ y) 0 : ℝ) : ℂ) * ψ (ch.Phi y 0)) *
          dyadicKernel ηHat k (ξ - ch.Phi y 0)) :
    (∃ L : ℂ, Tendsto (fun ε : ℝ ↦ regDyadicConv F ψ ηHat k ε ξ) (𝓝[>] 0) (𝓝 L)) ∧
    Tendsto (fun ε : ℝ ↦ imagDyadicConv F ψ ηHat k ε ξ) (𝓝[>] 0)
      (𝓝 ((π : ℂ) * surfaceDyadicConv F ψ ηHat k ξ)) := by
  let b : EuclideanSpace ℝ (Fin (N - 1)) → ℝ → ℂ :=
    fun y t ↦ ((deriv (ch.ϕ y) t : ℝ) : ℂ) * ψ (ch.Phi y t)
  let a : ℝ → ℂ := fun t ↦ ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
    b y t * dyadicKernel ηHat k (ξ - ch.Phi y t)
  have hball_sub : ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁ ⊆ ball 0 ch.r :=
    ball_subset_ball hr₁_lt.le
  have hIoo_sub : Ioo (-δ₁) δ₁ ⊆ Ioo (-ch.δ) ch.δ := Ioo_subset_Ioo (by linarith) hδ₁_lt.le
  have ha0 : a 0 = surfaceDyadicConv F ψ ηHat k ξ := hsurf_eq.symm
  have ha_meas : AEStronglyMeasurable a (volume.restrict (Ioo (-δ₁) δ₁)) :=
    hH_prod_int.integral_prod_right.aestronglyMeasurable
  have hfub : ∀ (w : ℝ → ℝ), Continuous w →
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁, ∫ t in Ioo (-δ₁) δ₁,
        ((w t : ℝ) : ℂ) * b y t * dyadicKernel ηHat k (ξ - ch.Phi y t) =
      ∫ t in Ioo (-δ₁) δ₁, ((w t : ℝ) : ℂ) * a t := by
    intro w hw
    have hc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦
        ((w p.2 : ℝ) : ℂ) * b p.1 p.2 * dyadicKernel ηHat k (ξ - ch.Phi p.1 p.2))
        (closedBall 0 r₁ ×ˢ Icc (-δ₁) δ₁) :=
      (((Complex.continuous_ofReal.comp hw).comp continuous_snd).continuousOn.mul
        hH_joint).congr fun p _ ↦ by simp only [Pi.mul_apply, Function.comp_apply, b]; ring
    have hint : Integrable (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦
        ((w p.2 : ℝ) : ℂ) * b p.1 p.2 * dyadicKernel ηHat k (ξ - ch.Phi p.1 p.2))
        ((volume.restrict (ball 0 r₁)).prod (volume.restrict (Ioo (-δ₁) δ₁))) := by
      rw [Measure.prod_restrict]
      exact (hc.integrableOn_compact
        ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set
        (Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self)
    rw [integral_integral_swap hint]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    simp only [a, ← integral_const_mul, mul_assoc]
  obtain ⟨C0, hC0, hη0⟩ := schwartz_one_add_norm_pow_mul_le ηHat 0
  obtain ⟨D0, hD0, hdη0⟩ := schwartz_one_add_norm_pow_mul_fderiv_le ηHat 0
  have hC₀_pos : 0 < ch.C₀ := ch.hc₀.trans_le ch.hC₀
  let MK : ℝ := (2 : ℝ) ^ (k * N) * C0
  let MD : ℝ := ch.C₀ * (2 : ℝ) ^ (k * N + k) * D0
  let V_r₁ : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁)).toReal
  let La : ℝ := (L_b * MK + B₀ * MD) * V_r₁
  have hMK_nonneg : 0 ≤ MK := by positivity
  have hMD_nonneg : 0 ≤ MD := by positivity
  have hLa_nonneg : 0 ≤ La := by positivity
  have ha_lip : ∀ t ∈ Ioo (-δ₁) δ₁, ‖a t - a 0‖ ≤ La * |t| := by
    intro t ht
    have hK_bd : ∀ y ∈ ball 0 r₁, ∀ τ ∈ Ioo (-δ₁) δ₁,
        ‖dyadicKernel ηHat k (ξ - ch.Phi y τ)‖ ≤ MK := fun y _ τ _ ↦ by
      rw [norm_dyadicKernel_eq]
      have h0 : ‖ηHat (((2 : ℝ) ^ k : ℝ) • (ξ - ch.Phi y τ))‖ ≤ C0 := by
        simpa using hη0 (((2 : ℝ) ^ k : ℝ) • (ξ - ch.Phi y τ))
      exact mul_le_mul_of_nonneg_left h0 (by positivity)
    have hD_bd : ∀ y ∈ ball 0 r₁, ∀ τ ∈ Ioo (-δ₁) δ₁,
        ‖fderiv ℝ (fun u ↦ dyadicKernel ηHat k (ξ - ch.Phi y u)) τ‖ ≤ MD := fun y hy1 τ hτ ↦ by
      refine (chart_k_deriv hN ch ηHat k ξ (hball_sub hy1) (hIoo_sub hτ)).2.trans ?_
      have h0 : ‖fderiv ℝ ηHat (((2 : ℝ) ^ k : ℝ) • (ξ - ch.Phi y τ))‖ ≤ D0 := by
        simpa using hdη0 (((2 : ℝ) ^ k : ℝ) • (ξ - ch.Phi y τ))
      exact mul_le_mul_of_nonneg_left h0 (by positivity)
    have hslice_int : ∀ s ∈ Ioo (-δ₁) δ₁,
        IntegrableOn (fun y ↦ b y s * dyadicKernel ηHat k (ξ - ch.Phi y s))
          (ball 0 r₁) volume := fun s hs ↦
      ((hH_joint.comp (continuousOn_id.prodMk continuousOn_const)
        fun y hy ↦ ⟨hy, Ioo_subset_Icc_self hs⟩).integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have h0_mem : (0 : ℝ) ∈ Ioo (-δ₁) δ₁ := ⟨neg_lt_zero.mpr hδ₁_pos, hδ₁_pos⟩
    have hsub_eq : a t - a 0 = ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁,
        (b y t * dyadicKernel ηHat k (ξ - ch.Phi y t) -
          b y 0 * dyadicKernel ηHat k (ξ - ch.Phi y 0)) := by
      simp only [a, ← integral_sub (hslice_int t ht) (hslice_int 0 h0_mem)]
    rw [hsub_eq]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrableOn_const (C := (L_b * MK + B₀ * MD) * |t|) (hs := measure_ball_lt_top.ne))
      ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy1
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
        (f := fun u ↦ dyadicKernel ηHat k (ξ - ch.Phi y u))
        (fun τ hτ ↦ (chart_k_deriv hN ch ηHat k ξ (hball_sub hy1) (hIoo_sub hτ)).1)
        (fun τ hτ ↦ hD_bd y hy1 τ hτ) (convex_Ioo (-δ₁) δ₁) h0_mem ht
      have hK_lip : ‖dyadicKernel ηHat k (ξ - ch.Phi y t) -
          dyadicKernel ηHat k (ξ - ch.Phi y 0)‖ ≤ MD * |t| := by
        simpa [sub_zero, Real.norm_eq_abs] using hmv
      have hb_diff : ‖b y t - b y 0‖ ≤ L_b * |t| := by
        simpa [sub_zero] using hb_lip y (hball_sub hy1) t (hIoo_sub ht) 0 (hIoo_sub h0_mem)
      have hsplit : b y t * dyadicKernel ηHat k (ξ - ch.Phi y t) -
          b y 0 * dyadicKernel ηHat k (ξ - ch.Phi y 0) =
          (b y t - b y 0) * dyadicKernel ηHat k (ξ - ch.Phi y t) + b y 0 *
            (dyadicKernel ηHat k (ξ - ch.Phi y t) - dyadicKernel ηHat k (ξ - ch.Phi y 0)) := by
        ring
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      calc ‖b y t - b y 0‖ * ‖dyadicKernel ηHat k (ξ - ch.Phi y t)‖ +
            ‖b y 0‖ * ‖dyadicKernel ηHat k (ξ - ch.Phi y t) - dyadicKernel ηHat k (ξ - ch.Phi y 0)‖
          ≤ (L_b * |t|) * MK + B₀ * (MD * |t|) := add_le_add
              (mul_le_mul hb_diff (hK_bd y hy1 t ht) (norm_nonneg _) (by positivity))
              (mul_le_mul (hB₀_le y (hball_sub hy1) 0 (hIoo_sub h0_mem)) hK_lip (norm_nonneg _)
                hB₀_nonneg)
        _ = (L_b * MK + B₀ * MD) * |t| := by ring
    · rw [setIntegral_const, smul_eq_mul, Measure.real_def]; simp only [La, V_r₁]; ring
  have hfin_I : volume (Ioo (-δ₁) δ₁) < ⊤ := by simp [Real.volume_Ioo]
  have hae_ne : ∀ᵐ t ∂volume.restrict (Ioo (-δ₁) δ₁), t ≠ (0 : ℝ) :=
    ae_restrict_of_ae (by simp [ae_iff])
  have hw_im_c : ∀ {ε : ℝ}, 0 < ε → Continuous (fun t : ℝ ↦ ε / (t ^ 2 + ε ^ 2)) := fun {ε} hε ↦
    continuous_const.div ((continuous_id.pow 2).add continuous_const) fun t ↦
      (by positivity : 0 < t ^ 2 + ε ^ 2).ne'
  have hw_reg_c : ∀ {ε : ℝ}, 0 < ε → Continuous (fun t : ℝ ↦ t / (t ^ 2 + ε ^ 2)) := fun {ε} hε ↦
    continuous_id.div ((continuous_id.pow 2).add continuous_const) fun t ↦
      (by positivity : 0 < t ^ 2 + ε ^ 2).ne'
  have him_dom : ∀ {ε : ℝ} (_ : 0 < ε) {t : ℝ} (_ : t ∈ Ioo (-δ₁) δ₁),
      ‖((ε / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * (a t - a 0)‖ ≤ La := fun {ε} hε {t} ht ↦ by
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ ε / (t ^ 2 + ε ^ 2))]
    calc ε / (t ^ 2 + ε ^ 2) * ‖a t - a 0‖
        ≤ ε / (t ^ 2 + ε ^ 2) * (La * |t|) :=
          mul_le_mul_of_nonneg_left (ha_lip t ht) (by positivity)
      _ = La * (ε * |t| / (t ^ 2 + ε ^ 2)) := by ring
      _ ≤ La * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by
          have hsq : 0 ≤ (|t| - ε) ^ 2 := sq_nonneg _
          have habs : |t| ^ 2 = t ^ 2 := sq_abs t
          have hmul : 0 ≤ ε * |t| := mul_nonneg hε.le (abs_nonneg t)
          linarith only [hsq, habs, hmul])) hLa_nonneg
      _ = La := mul_one La
  have hreg_rew : ∀ {ε : ℝ}, 0 < ε → regDyadicConv F ψ ηHat k ε ξ =
      ∫ t in Ioo (-δ₁) δ₁, ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * (a t - a 0) := fun {ε} hε ↦ by
    rw [hreg_eq hε, hfub _ (hw_reg_c hε)]
    have hodd : ∫ t in Ioo (-δ₁) δ₁, ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * a 0 = 0 := by
      simpa using integral_odd_resolvent_pair hε (η := δ₁) (f := fun _ ↦ a 0)
        (integrableOn_const (hs := hfin_I.ne))
    have hint1 : IntegrableOn (fun t : ℝ ↦ ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * a t)
        (Ioo (-δ₁) δ₁) volume := by
      have hc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦
          ((p.2 / (p.2 ^ 2 + ε ^ 2) : ℝ) : ℂ) * b p.1 p.2 *
            dyadicKernel ηHat k (ξ - ch.Phi p.1 p.2)) (closedBall 0 r₁ ×ˢ Icc (-δ₁) δ₁) :=
        (((Complex.continuous_ofReal.comp (hw_reg_c hε)).comp continuous_snd).continuousOn.mul
          hH_joint).congr fun p _ ↦ by simp only [Pi.mul_apply, Function.comp_apply, b]; ring
      have hp : Integrable (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦
          ((p.2 / (p.2 ^ 2 + ε ^ 2) : ℝ) : ℂ) * b p.1 p.2 *
            dyadicKernel ηHat k (ξ - ch.Phi p.1 p.2))
          ((volume.restrict (ball 0 r₁)).prod (volume.restrict (Ioo (-δ₁) δ₁))) := by
        rw [Measure.prod_restrict]
        exact (hc.integrableOn_compact
          ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set
          (Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self)
      exact hp.integral_prod_right.congr
        (Eventually.of_forall fun t ↦ by simp only [a, ← integral_const_mul, mul_assoc])
    have hint0 : IntegrableOn (fun t : ℝ ↦ ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * a 0)
        (Ioo (-δ₁) δ₁) volume :=
      ((Complex.continuous_ofReal.comp (hw_reg_c hε)).mul
        continuous_const).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [← sub_zero (∫ t in Ioo (-δ₁) δ₁, _), ← hodd, ← integral_sub hint1 hint0]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring
  constructor
  · refine ⟨∫ t in Ioo (-δ₁) δ₁, ((t⁻¹ : ℝ) : ℂ) * (a t - a 0), ?_⟩
    have htend : Tendsto (fun ε : ℝ ↦ ∫ t in Ioo (-δ₁) δ₁,
        ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * (a t - a 0)) (𝓝[>] 0)
        (𝓝 (∫ t in Ioo (-δ₁) δ₁, ((t⁻¹ : ℝ) : ℂ) * (a t - a 0))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ La) ?_ ?_
        (integrableOn_const (C := La) (hs := hfin_I.ne)) ?_
      · exact eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
          (Complex.continuous_ofReal.comp (hw_reg_c hε)).aestronglyMeasurable.mul
            (ha_meas.sub aestronglyMeasurable_const)
      · refine eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_pos (by positivity : 0 < t ^ 2 + ε ^ 2)]
        calc |t| / (t ^ 2 + ε ^ 2) * ‖a t - a 0‖
            ≤ |t| / (t ^ 2 + ε ^ 2) * (La * |t|) :=
              mul_le_mul_of_nonneg_left (ha_lip t ht) (by positivity)
          _ = La * (t ^ 2 / (t ^ 2 + ε ^ 2)) := by rw [← sq_abs t]; ring
          _ ≤ La * 1 := mul_le_mul_of_nonneg_left
              ((div_le_one (by positivity)).mpr (by linarith only [sq_nonneg ε])) hLa_nonneg
          _ = La := mul_one La
      · filter_upwards [hae_ne] with t ht0
        have h1 : Tendsto (fun ε : ℝ ↦ t / (t ^ 2 + ε ^ 2)) (𝓝 0)
            (𝓝 (t / (t ^ 2 + (0 : ℝ) ^ 2))) :=
          tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_id.pow 2)) (by positivity)
        have h2 : t / (t ^ 2 + (0 : ℝ) ^ 2) = t⁻¹ := by
          rw [zero_pow two_ne_zero, add_zero, sq, div_mul_cancel_left₀ ht0]
        rw [h2] at h1
        exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (h1.mono_left nhdsWithin_le_nhds)).mul_const _
    exact htend.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ (hreg_rew hε).symm)
  · have him_rew : ∀ {ε : ℝ}, 0 < ε → imagDyadicConv F ψ ηHat k ε ξ =
        ((2 * Real.arctan (δ₁ / ε) : ℝ) : ℂ) * surfaceDyadicConv F ψ ηHat k ξ +
        ∫ t in Ioo (-δ₁) δ₁, ((ε / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * (a t - a 0) := fun {ε} hε ↦ by
      rw [him_eq hε, hfub _ (hw_im_c hε)]
      have hint0 : IntegrableOn (fun t : ℝ ↦ ((ε / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * a 0)
          (Ioo (-δ₁) δ₁) volume :=
        ((Complex.continuous_ofReal.comp (hw_im_c hε)).mul
          continuous_const).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hint_diff : IntegrableOn (fun t : ℝ ↦ ((ε / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * (a t - a 0))
          (Ioo (-δ₁) δ₁) volume :=
        Integrable.mono' (integrableOn_const (C := La) (hs := hfin_I.ne))
          ((Complex.continuous_ofReal.comp (hw_im_c hε)).aestronglyMeasurable.mul
            (ha_meas.sub aestronglyMeasurable_const))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact him_dom hε ht)
      have hsplit : ∫ t in Ioo (-δ₁) δ₁, ((ε / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * a t =
          (∫ t in Ioo (-δ₁) δ₁, ((ε / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * a 0) +
          ∫ t in Ioo (-δ₁) δ₁, ((ε / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * (a t - a 0) := by
        rw [← integral_add hint0 hint_diff]
        exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring
      have hof : ∫ t in Ioo (-δ₁) δ₁, ((ε / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) =
          ((∫ t in Ioo (-δ₁) δ₁, ε / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) := integral_ofReal
      rw [hsplit, integral_mul_const, hof, integral_poisson_Ioo_eq hδ₁_pos hε, ha0]
    have hlim1 : Tendsto (fun ε : ℝ ↦
        ((2 * Real.arctan (δ₁ / ε) : ℝ) : ℂ) * surfaceDyadicConv F ψ ηHat k ξ)
        (𝓝[>] 0) (𝓝 ((π : ℂ) * surfaceDyadicConv F ψ ηHat k ξ)) := by
      have hdiv : Tendsto (fun ε : ℝ ↦ δ₁ / ε) (𝓝[>] 0) atTop := by
        simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop hδ₁_pos tendsto_inv_nhdsGT_zero
      have harc : Tendsto (fun ε : ℝ ↦ 2 * Real.arctan (δ₁ / ε)) (𝓝[>] 0) (𝓝 π) := by
        have h := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv).const_mul 2
        simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp harc).mul_const _
    have hlim2 : Tendsto (fun ε : ℝ ↦ ∫ t in Ioo (-δ₁) δ₁,
        ((ε / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) * (a t - a 0)) (𝓝[>] 0) (𝓝 0) := by
      have h0_eq : (0 : ℂ) = ∫ _ in Ioo (-δ₁) δ₁, (0 : ℂ) := by simp
      rw [h0_eq]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ La) ?_ ?_
        (integrableOn_const (C := La) (hs := hfin_I.ne)) ?_
      · exact eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
          (Complex.continuous_ofReal.comp (hw_im_c hε)).aestronglyMeasurable.mul
            (ha_meas.sub aestronglyMeasurable_const)
      · refine eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact him_dom hε ht
      · filter_upwards [hae_ne] with t ht0
        have h1 : Tendsto (fun ε : ℝ ↦ ε / (t ^ 2 + ε ^ 2)) (𝓝 0)
            (𝓝 (0 / (t ^ 2 + (0 : ℝ) ^ 2))) :=
          tendsto_id.div (tendsto_const_nhds.add (tendsto_id.pow 2)) (by positivity)
        have h2 : (0 : ℝ) / (t ^ 2 + (0 : ℝ) ^ 2) = 0 := zero_div _
        rw [h2] at h1
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (h1.mono_left nhdsWithin_le_nhds)).mul_const (a t - a 0)
    have hsum := hlim1.add hlim2
    rw [add_zero] at hsum
    exact hsum.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ (him_rew hε).symm)

/-- Single-chart sharp uniform pointwise bounds, `ε → 0⁺` Sokhotski–Plemelj limits, and
surface-measure integrability for a smooth compactly supported weight `ψ` with
`tsupport ψ ⊆ ch.dom`. -/
lemma chart_piece_bounds_and_limits (hN : 1 ≤ N) {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : ContDiff ℝ ∞ F) (ch : LocalGraphChart F)
    {ψ : EuclideanSpace ℝ (Fin N) → ℂ} (hψ_smooth : ContDiff ℝ ∞ ψ)
    (hψ_cpt : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ ch.dom)
    (ηHat : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) {R : ℝ} (hR : 0 < R) :
    (∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) {ε : ℝ} (ξ : EuclideanSpace ℝ (Fin N)),
      0 < ε → |F ξ| ≤ R →
      ‖regDyadicConv F ψ ηHat k ε ξ‖ ≤ C / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) ∧
      ‖imagDyadicConv F ψ ηHat k ε ξ‖ ≤ C / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|) ∧
      ‖surfaceDyadicConv F ψ ηHat k ξ‖ ≤ C / ((2 : ℝ) ^ (-(k : ℝ)) + |F ξ|)) ∧
    (∀ (k : ℕ) (ξ : EuclideanSpace ℝ (Fin N)),
      (∃ L : ℂ, Tendsto (fun ε : ℝ ↦ regDyadicConv F ψ ηHat k ε ξ) (𝓝[>] 0) (𝓝 L)) ∧
      Tendsto (fun ε : ℝ ↦ imagDyadicConv F ψ ηHat k ε ξ) (𝓝[>] 0)
        (𝓝 ((π : ℂ) * surfaceDyadicConv F ψ ηHat k ξ)) ∧
      IntegrableOn (fun s ↦ ((‖gradient F s‖⁻¹ : ℝ) : ℂ) * ψ s * dyadicKernel ηHat k (ξ - s))
        (F ⁻¹' {0}) μHE[N - 1]) := by
  obtain ⟨r₁, δ₁, B₀, L_b, R₀, L_F, _, hr₁_lt, hδ₁_pos, hδ₁_lt, hB₀_nonneg, hLb_nonneg, _,
      hLF_ge, hsupp_box, hB₀_le, hb_lip, hPhi_lt, hF_lip, hb_joint, hPhi_joint⟩ :=
    chart_weight_bounds hN hF ch hψ_smooth hψ_cpt hsub
  obtain ⟨Mψ, hMψ_nonneg, hMψ_le⟩ : ∃ Mψ : ℝ, 0 ≤ Mψ ∧ ∀ s, ‖ψ s‖ ≤ Mψ := by
    obtain ⟨Mψ, hMψ⟩ := hψ_smooth.continuous.bounded_above_of_compact_support hψ_cpt
    exact ⟨max Mψ 0, le_max_right _ _, fun s ↦ (hMψ s).trans (le_max_left _ _)⟩
  obtain ⟨hreg_box, him_box, hsurf_box, hH_joint, hH_prod_int, hL1_mass, hsurf_int⟩ :=
    chart_box_repr hN hF ch hψ_smooth hψ_cpt hsub ηHat hr₁_lt hδ₁_pos hδ₁_lt hMψ_le hsupp_box
      hb_joint hPhi_joint
  obtain ⟨C1, hC1, hη1⟩ := schwartz_one_add_norm_pow_mul_le ηHat (N + 1)
  obtain ⟨C2, hC2, hη2⟩ := schwartz_one_add_norm_pow_mul_le ηHat (N + 2)
  obtain ⟨C3, hC3, hη3⟩ := schwartz_one_add_norm_pow_mul_le ηHat (N + 3)
  obtain ⟨D1, hD1, hdη1⟩ := schwartz_one_add_norm_pow_mul_fderiv_le ηHat (N + 1)
  obtain ⟨D3, hD3, hdη3⟩ := schwartz_one_add_norm_pow_mul_fderiv_le ηHat (N + 3)
  let V_r₁ := (volume (ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₁)).toReal
  let I_sl := ∫ u : EuclideanSpace ℝ (Fin (N - 1)), (1 + ‖u‖) ^ (-((N + 1 : ℕ) : ℝ))
  let I_η := ∫ u : EuclideanSpace ℝ (Fin N), ‖ηHat u‖
  let C_far := ((L_b * C1 + B₀ * ch.C₀ * D1) * (2 * δ₁) * V_r₁ +
    (π + 1) * B₀ * C1 * V_r₁ + 1) * (1 + R)
  let C_near := 3 * Mψ * I_η +
    3 * (2 * L_b * C1 * I_sl + 2 * B₀ * ch.C₀ * D1 * I_sl + (π + 1) * B₀ * C1 * I_sl) +
    2 * (L_b * C3 * I_sl * (2 * L_F) ^ 2 + B₀ * ch.C₀ * D3 * I_sl * (2 * L_F) ^ 2 +
      (2 * π + 2) * L_F * B₀ * C2 * I_sl) + 1
  have hCfar_pos : 0 < C_far := by
    have : 0 < ch.C₀ := ch.hc₀.trans_le ch.hC₀
    have : 0 ≤ V_r₁ := ENNReal.toReal_nonneg
    positivity
  refine ⟨⟨max C_far C_near, lt_of_lt_of_le hCfar_pos (le_max_left _ _), fun k ε ξ hε hξR ↦ ?_⟩,
    fun k ξ ↦ ?_⟩
  · have hden_pos : 0 < (2 : ℝ) ^ (-(k : ℝ)) + |F ξ| := by positivity
    by_cases hξK : ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (R₀ + 1)
    · obtain ⟨h1, h2, h3⟩ := chart_near_bounds hN ch ηHat hr₁_lt hδ₁_pos hδ₁_lt hB₀_nonneg
        hLb_nonneg hLF_ge hMψ_nonneg hC1 hC2 hC3 hD1 hD3 hB₀_le hb_lip hPhi_lt hF_lip hη1 hη2 hη3
        hdη1 hdη3 k ξ hε hξK (hH_joint k ξ) (hH_prod_int k ξ) (hL1_mass k ξ)
        (hreg_box k hε ξ) (him_box k hε ξ) (hsurf_box k ξ)
      exact ⟨h1.trans (div_le_div_of_nonneg_right (le_max_right _ _) hden_pos.le),
        h2.trans (div_le_div_of_nonneg_right (le_max_right _ _) hden_pos.le),
        h3.trans (div_le_div_of_nonneg_right (le_max_right _ _) hden_pos.le)⟩
    · obtain ⟨h1, h2, h3⟩ := chart_far_bounds hN ch ηHat hr₁_lt hδ₁_pos hδ₁_lt hB₀_nonneg
        hLb_nonneg hC1 hD1 hB₀_le hb_lip hPhi_lt hη1 hdη1 k ξ hε hξR hξK (hH_joint k ξ)
        (hreg_box k hε ξ) (him_box k hε ξ) (hsurf_box k ξ)
      exact ⟨h1.trans (div_le_div_of_nonneg_right (le_max_left _ _) hden_pos.le),
        h2.trans (div_le_div_of_nonneg_right (le_max_left _ _) hden_pos.le),
        h3.trans (div_le_div_of_nonneg_right (le_max_left _ _) hden_pos.le)⟩
  · obtain ⟨hreg_lim, him_lim⟩ := chart_limits hN ch ηHat hr₁_lt hδ₁_pos hδ₁_lt hB₀_nonneg
      hLb_nonneg hB₀_le hb_lip k ξ (hH_joint k ξ) (hH_prod_int k ξ)
      (fun hε ↦ hreg_box k hε ξ) (fun hε ↦ him_box k hε ξ) (hsurf_box k ξ)
    exact ⟨hreg_lim, him_lim, hsurf_int k ξ⟩

end ChartPiece

end MeasureTheory
