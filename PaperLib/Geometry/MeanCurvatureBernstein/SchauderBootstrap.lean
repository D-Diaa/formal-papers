module

public import PaperLib.Geometry.MeanCurvatureBernstein.HolderCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.HessianLimit
public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.PreciseRepresentative
import TauCeti.Topology.MetricSpace.Holder

/-!
# Divergence-Form Schauder Difference-Quotient Bootstrap

This module provides the core elliptic-regularity bootstrap for `C^{1,α}` weak solutions of
uniformly elliptic divergence-form PDEs on balls in `ℝ^{m+1}`:
- `TauCeti.core_schauder_diffQuot`: uniform interior Caccioppoli + Schauder estimate +
  `HessianLimit` upgrading a locally uniform limit of `C¹` weak solutions to `C^{1,α}`.
- `TauCeti.linear_div_bootstrap`: upgrades a `C^{1,α}` weak solution of a linear divergence-form
  PDE with `C^{1,α}` coefficients and right-hand side to `C^{2,α}` and derives the differentiated
  weak PDE for every coordinate partial derivative.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology TopologicalSpace
open TauCeti.MeasureTheory TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient Matrix NNReal RealInnerProductSpace

namespace TauCeti

section CoreBootstrap

/-- Elementary interior Caccioppoli estimate for a `C¹` weak solution on `ball 0 r₁`. -/
private lemma caccioppoli_contDiff_one {m : ℕ} {r₁ r₂ lam Lam : ℝ}
    (hr₂₁ : r₂ < r₁) (hlam : 0 < lam) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
        {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
        {v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mv Mg : ℝ},
        0 ≤ Mv → 0 ≤ Mg →
        UniformlyEllipticOn (ball 0 r₁) a lam Lam →
        ContinuousOn (fun x ↦ matrixBilinearForm (a x)) (ball 0 r₁) →
        ContinuousOn G (ball 0 r₁) →
        ContDiffOn ℝ 1 v (ball 0 r₁) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₁, |v x| ≤ Mv) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₁, ‖G x‖ ≤ Mg) →
        (∀ {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}, ContDiff ℝ 1 φ → HasCompactSupport φ →
          tsupport φ ⊆ ball 0 r₁ →
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₁,
            matrixBilinearForm (a x) (∇ φ x) (∇ v x) =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₁, ⟪G x, ∇ φ x⟫) →
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂, ‖∇ v x‖ ^ 2 ≤
          C * (Mv ^ 2 + Mg ^ 2) := by
  obtain ⟨η, hη_sm, hη_rng, hη_one, hη_hc, hη_supp⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂).exists_contDiff_cutoff
      isOpen_ball (closedBall_subset_ball hr₂₁)
  have hη_grad_cont : Continuous (∇ η) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hη_sm.continuous_fderiv (by simp))
  obtain ⟨Mη0, hMη0⟩ := hη_hc.isCompact.exists_bound_of_continuousOn hη_grad_cont.continuousOn
  let Mη : ℝ := max Mη0 0
  have hMη_nn : 0 ≤ Mη := le_max_right _ _
  have hMη_bd (x : EuclideanSpace ℝ (Fin (m + 1))) : ‖∇ η x‖ ≤ Mη := by
    by_cases hx : x ∈ tsupport η
    · exact (hMη0 x hx).trans (le_max_left _ _)
    · rw [gradient_of_notMem_tsupport hx, norm_zero]; exact hMη_nn
  let V₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₁)
  have hV₁_nn : 0 ≤ V₁ := ENNReal.toReal_nonneg
  let C₁ : ℝ := 4 * Lam ^ 2 * Mη ^ 2 / lam + Mη ^ 2
  let C₂ : ℝ := 1 / lam + 1
  let C : ℝ := (2 / lam) * V₁ * max C₁ C₂
  refine ⟨C, by positivity, ?_⟩
  intro a G v Mv Mg hMv hMg ha ha_cont hG_cont hv hv_bd hG_bd hweak
  let η2 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ (η x) ^ 2
  have hη2_sm : ContDiff ℝ ∞ η2 := hη_sm.pow 2
  have hη2_supp : tsupport η2 ⊆ tsupport η :=
    closure_minimal (fun x hx ↦ subset_tsupport η fun h0 ↦ hx (by simp [η2, h0]))
      (isClosed_tsupport η)
  have hη2_ball : tsupport η2 ⊆ ball 0 r₁ := hη2_supp.trans hη_supp
  let φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ η2 x * v x
  have hφ_cd : ContDiff ℝ 1 φ :=
    hv.contDiff_smul_of_tsupport_subset isOpen_ball (hη2_sm.of_le (by simp)).contDiffOn hη2_ball
  have hφ_supp_sub : tsupport φ ⊆ tsupport η :=
    closure_minimal (fun x hx ↦ subset_tsupport η fun h0 ↦ hx (by simp [φ, η2, h0]))
      (isClosed_tsupport η)
  have hφ_hc : HasCompactSupport φ :=
    hη_hc.of_isClosed_subset (isClosed_tsupport φ) hφ_supp_sub
  have hφ_ball : tsupport φ ⊆ ball 0 r₁ := hφ_supp_sub.trans hη_supp
  have hgrad_φ (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ ball 0 r₁) :
      ∇ φ x = (η x) ^ 2 • ∇ v x + (2 * η x * v x) • ∇ η x := by
    have hv_d := ((hv.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds hx)).hasFDerivAt
    have hη_d := (hη_sm.differentiable (by simp) x).hasFDerivAt
    have hη2_d : HasFDerivAt η2 ((2 * η x) • fderiv ℝ η x) x := by
      have h1 := hη_d.fun_mul hη_d
      rw [show (fun y ↦ η y * η y) = η2 from funext fun y ↦ (sq (η y)).symm] at h1
      refine h1.congr_fderiv ?_
      ext w; simp [two_mul]; ring
    have hφ_d := hη2_d.fun_mul hv_d
    rw [show (fun y ↦ η2 y * v y) = φ from rfl] at hφ_d
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ φ x) =
      (η x) ^ 2 • (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ v x) +
      (2 * η x * v x) • (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ η x)
    rw [hφ_d.fderiv, map_add, map_smul, map_smul, map_smul]
    simp only [η2, smul_smul]
    congr 2; ring
  have heq := hweak hφ_cd hφ_hc hφ_ball
  have hη_bd (x : EuclideanSpace ℝ (Fin (m + 1))) : 0 ≤ η x ∧ η x ≤ 1 := hη_rng ⟨x, rfl⟩
  have hgrad_v_cont : ContinuousOn (∇ v) (ball 0 r₁) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hv.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  have hgrad_φ_cont : Continuous (∇ φ) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hφ_cd.continuous_fderiv one_ne_zero)
  let lhs : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun x ↦ (lam / 2) * (η x * ‖∇ v x‖) ^ 2
  have hpt (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ ball 0 r₁) :
      lhs x ≤ (matrixBilinearForm (a x) (∇ φ x) (∇ v x) - ⟪G x, ∇ φ x⟫) +
        (C₁ * Mv ^ 2 + C₂ * Mg ^ 2) := by
    have hη0 := (hη_bd x).1
    have hη1 := (hη_bd x).2
    have hLam_nn : 0 ≤ Lam := ha.upper_nonneg
    have hlo : lam * ‖∇ v x‖ ^ 2 ≤ matrixBilinearForm (a x) (∇ v x) (∇ v x) := by
      rw [matrixBilinearForm_self]; exact ((uniformlyEllipticOn_iff.mp ha).2.2 hx).1 (∇ v x)
    have hhi : |matrixBilinearForm (a x) (∇ η x) (∇ v x)| ≤ Lam * Mη * ‖∇ v x‖ := by
      simpa only [Real.norm_eq_abs] using
        ha.norm_point_matrixBilinearForm_le_mul_of_norm_le hx (hMη_bd x) le_rfl
    have hBexp : matrixBilinearForm (a x) (∇ φ x) (∇ v x) =
        (η x) ^ 2 * matrixBilinearForm (a x) (∇ v x) (∇ v x) +
        (2 * η x * v x) * matrixBilinearForm (a x) (∇ η x) (∇ v x) := by
      rw [hgrad_φ x hx, map_add, FunLike.coe_add, Pi.add_apply, map_smul, map_smul,
        FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
    have hGexp : ⟪G x, ∇ φ x⟫ =
        (η x) ^ 2 * ⟪G x, ∇ v x⟫ + (2 * η x * v x) * ⟪G x, ∇ η x⟫ := by
      rw [hgrad_φ x hx, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    let X : ℝ := η x * ‖∇ v x‖
    have hX_nn : 0 ≤ X := by positivity
    have hB_cross : |(2 * η x * v x) * matrixBilinearForm (a x) (∇ η x) (∇ v x)| ≤
        (lam / 4) * X ^ 2 + (4 * Lam ^ 2 * Mη ^ 2 / lam) * (v x) ^ 2 := by
      have hstep : |(2 * η x * v x) * matrixBilinearForm (a x) (∇ η x) (∇ v x)| ≤
          2 * (Lam * Mη * |v x|) * X := by
        rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg hη0]
        calc 2 * η x * |v x| * |matrixBilinearForm (a x) (∇ η x) (∇ v x)|
            ≤ 2 * η x * |v x| * (Lam * Mη * ‖∇ v x‖) := by gcongr
          _ = 2 * (Lam * Mη * |v x|) * X := by dsimp only [X]; ring
      have hyoung : 2 * (Lam * Mη * |v x|) * X ≤
          (lam / 4) * X ^ 2 + (4 * Lam ^ 2 * Mη ^ 2 / lam) * (v x) ^ 2 := by
        have hsq : 0 ≤ (lam * X - 4 * Lam * Mη * |v x|) ^ 2 / (4 * lam) := by positivity
        have hid : (lam / 4) * X ^ 2 + (4 * Lam ^ 2 * Mη ^ 2 / lam) * (v x) ^ 2 -
            2 * (Lam * Mη * |v x|) * X =
            (lam * X - 4 * Lam * Mη * |v x|) ^ 2 / (4 * lam) := by
          field_simp [hlam.ne']
          rw [← sq_abs (v x)]; ring
        linarith
      exact hstep.trans hyoung
    have hG1 : (η x) ^ 2 * ⟪G x, ∇ v x⟫ ≤ (lam / 4) * X ^ 2 + (1 / lam) * ‖G x‖ ^ 2 := by
      have h1 : (η x) ^ 2 * ⟪G x, ∇ v x⟫ ≤ X * ‖G x‖ := by
        have hcs : ⟪G x, ∇ v x⟫ ≤ ‖G x‖ * ‖∇ v x‖ :=
          (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        have hsq_le : (η x) ^ 2 ≤ η x := by nlinarith
        calc (η x) ^ 2 * ⟪G x, ∇ v x⟫ ≤ (η x) ^ 2 * (‖G x‖ * ‖∇ v x‖) :=
              mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
          _ ≤ η x * (‖G x‖ * ‖∇ v x‖) := by gcongr
          _ = X * ‖G x‖ := by dsimp only [X]; ring
      have hyoung : X * ‖G x‖ ≤ (lam / 4) * X ^ 2 + (1 / lam) * ‖G x‖ ^ 2 := by
        have hsq : 0 ≤ (lam * X - 2 * ‖G x‖) ^ 2 / (4 * lam) := by positivity
        have hid : (lam / 4) * X ^ 2 + (1 / lam) * ‖G x‖ ^ 2 - X * ‖G x‖ =
            (lam * X - 2 * ‖G x‖) ^ 2 / (4 * lam) := by
          field_simp [hlam.ne']; ring
        linarith
      exact h1.trans hyoung
    have hG2 : (2 * η x * v x) * ⟪G x, ∇ η x⟫ ≤ Mη ^ 2 * (v x) ^ 2 + ‖G x‖ ^ 2 := by
      have h1 : (2 * η x * v x) * ⟪G x, ∇ η x⟫ ≤ 2 * (Mη * |v x|) * ‖G x‖ := by
        calc (2 * η x * v x) * ⟪G x, ∇ η x⟫
            ≤ |(2 * η x * v x) * ⟪G x, ∇ η x⟫| := le_abs_self _
          _ = 2 * η x * |v x| * |⟪G x, ∇ η x⟫| := by
              rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg hη0]
          _ ≤ 2 * 1 * |v x| * (‖G x‖ * Mη) := by
              gcongr
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (hMη_bd x) (norm_nonneg _))
          _ = 2 * (Mη * |v x|) * ‖G x‖ := by ring
      have hsq : 0 ≤ (Mη * |v x| - ‖G x‖) ^ 2 := sq_nonneg _
      have hvs : |v x| ^ 2 = (v x) ^ 2 := sq_abs (v x)
      nlinarith
    have hv_sq : (v x) ^ 2 ≤ Mv ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg (v x)) (hv_bd x hx) 2
      rwa [sq_abs] at this
    have hG_sq : ‖G x‖ ^ 2 ≤ Mg ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hG_bd x hx) 2
    have hB_main : lam * X ^ 2 ≤ (η x) ^ 2 * matrixBilinearForm (a x) (∇ v x) (∇ v x) := by
      have := mul_le_mul_of_nonneg_left hlo (sq_nonneg (η x))
      have hXsq : X ^ 2 = (η x) ^ 2 * ‖∇ v x‖ ^ 2 := by dsimp only [X]; ring
      linarith
    have hB_neg := (abs_le.mp hB_cross).1
    have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
    have hC₂_nn : 0 ≤ C₂ := by dsimp only [C₂]; positivity
    have hC₁_bd : C₁ * (v x) ^ 2 ≤ C₁ * Mv ^ 2 := mul_le_mul_of_nonneg_left hv_sq hC₁_nn
    have hC₂_bd : C₂ * ‖G x‖ ^ 2 ≤ C₂ * Mg ^ 2 := mul_le_mul_of_nonneg_left hG_sq hC₂_nn
    have hfin : (lam / 2) * X ^ 2 ≤
        matrixBilinearForm (a x) (∇ φ x) (∇ v x) - ⟪G x, ∇ φ x⟫ +
          (C₁ * Mv ^ 2 + C₂ * Mg ^ 2) := by
      rw [hBexp, hGexp]
      have hC₁_eq : C₁ * (v x) ^ 2 =
          (4 * Lam ^ 2 * Mη ^ 2 / lam) * (v x) ^ 2 + Mη ^ 2 * (v x) ^ 2 := by
        dsimp only [C₁]; ring
      have hC₂_eq : C₂ * ‖G x‖ ^ 2 = (1 / lam) * ‖G x‖ ^ 2 + ‖G x‖ ^ 2 := by
        dsimp only [C₂]; ring
      linarith
    dsimp only [lhs]
    exact hfin
  have hint_lhs : IntegrableOn lhs (ball 0 r₁) volume :=
    integrableOn_of_continuousOn_support_subset hη_hc.isCompact hη_supp
      (continuousOn_const.mul ((hη_sm.continuous.continuousOn.mul hgrad_v_cont.norm).pow 2))
      fun x hx ↦ by
        have h0 : η x = 0 := by by_contra h; exact hx (subset_tsupport η h)
        simp [lhs, h0]
  have hint_B : IntegrableOn (fun x ↦ matrixBilinearForm (a x) (∇ φ x) (∇ v x))
      (ball 0 r₁) volume :=
    integrableOn_of_continuousOn_support_subset hη_hc.isCompact hη_supp
      ((ha_cont.clm_apply hgrad_φ_cont.continuousOn).clm_apply hgrad_v_cont) fun x hx ↦ by
        simp [gradient_of_notMem_tsupport fun hm ↦ hx (hφ_supp_sub hm)]
  have hint_G : IntegrableOn (fun x ↦ ⟪G x, ∇ φ x⟫) (ball 0 r₁) volume :=
    integrableOn_of_continuousOn_support_subset hη_hc.isCompact hη_supp
      (hG_cont.inner hgrad_φ_cont.continuousOn) fun x hx ↦ by
        simp [gradient_of_notMem_tsupport fun hm ↦ hx (hφ_supp_sub hm)]
  have hint_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦
      C₁ * Mv ^ 2 + C₂ * Mg ^ 2) (ball 0 r₁) volume :=
    integrableOn_const (measure_ball_lt_top (x := 0) (r := r₁)).ne
  have hint_BG : IntegrableOn
      (fun x ↦ matrixBilinearForm (a x) (∇ φ x) (∇ v x) - ⟪G x, ∇ φ x⟫) (ball 0 r₁) volume :=
    hint_B.sub hint_G
  have hint_le := setIntegral_mono_on hint_lhs (hint_BG.add hint_const) measurableSet_ball hpt
  simp only [Pi.add_apply] at hint_le
  rw [integral_add hint_BG hint_const, integral_sub hint_B hint_G, heq, sub_self,
    zero_add, setIntegral_const, smul_eq_mul] at hint_le
  have hball_eq : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂, lhs x =
      (lam / 2) * ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂, ‖∇ v x‖ ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
    have h1 : η x = 1 := interior_subset (hη_one (ball_subset_closedBall hx))
    simp [lhs, h1]
  have hmono_set : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂, lhs x ≤
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₁, lhs x :=
    setIntegral_mono_set hint_lhs (ae_of_all _ fun x ↦ by dsimp only [lhs]; positivity)
      (Eventually.of_forall (ball_subset_ball hr₂₁.le))
  have hmain : (lam / 2) * ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂, ‖∇ v x‖ ^ 2 ≤
      V₁ * (C₁ * Mv ^ 2 + C₂ * Mg ^ 2) := by
    rw [← hball_eq]; exact hmono_set.trans hint_le
  have hmax : C₁ * Mv ^ 2 + C₂ * Mg ^ 2 ≤ max C₁ C₂ * (Mv ^ 2 + Mg ^ 2) := by
    nlinarith [le_max_left C₁ C₂, le_max_right C₁ C₂, sq_nonneg Mv, sq_nonneg Mg]
  calc ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂, ‖∇ v x‖ ^ 2
      = (2 / lam) * ((lam / 2) *
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂, ‖∇ v x‖ ^ 2) := by
        field_simp [hlam.ne']
    _ ≤ (2 / lam) * (V₁ * (C₁ * Mv ^ 2 + C₂ * Mg ^ 2)) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ ≤ (2 / lam) * (V₁ * (max C₁ C₂ * (Mv ^ 2 + Mg ^ 2))) := by gcongr
    _ = C * (Mv ^ 2 + Mg ^ 2) := by dsimp only [C]; ring

/-- Core Schauder + difference-quotient regularity engine: a locally uniform limit of `C¹` weak
solutions with uniform ellipticity, Hölder coefficients/RHS, and `L^∞` bounds is `C^{1,α}`. -/
theorem core_schauder_diffQuot {m : ℕ} {r₁ r₂ lam Lam Mv Mg : ℝ}
    (hr₂₁ : r₂ < r₁) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hMv : 0 ≤ Mv) (hMg : 0 ≤ Mg) {Ka KG : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hconv : TendstoLocallyUniformlyOn v f (𝓝[≠] (0 : ℝ)) (ball 0 r₂))
    (hev : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      UniformlyEllipticOn (ball 0 r₁) (a h) lam Lam ∧
      HolderOnWith Ka α (fun x ↦ matrixBilinearForm (a h x)) (ball 0 r₁) ∧
      HolderOnWith KG α (G h) (ball 0 r₁) ∧
      ContDiffOn ℝ 1 (v h) (ball 0 r₁) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₁, |v h x| ≤ Mv) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₁, ‖G h x‖ ≤ Mg) ∧
      (∀ {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}, ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ ball 0 r₁ →
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₁,
          matrixBilinearForm (a h x) (∇ φ x) (∇ (v h) x) =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₁, ⟪G h x, ∇ φ x⟫)) :
    ContDiffOn ℝ 1 f (ball 0 r₂) ∧
    ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ f) (ball 0 r₂) := by
  let r₃ : ℝ := (r₂ + r₁) / 2
  have hr₂₃ : r₂ < r₃ := by dsimp only [r₃]; linarith
  have hr₃₁ : r₃ < r₁ := by dsimp only [r₃]; linarith
  let R : ℝ := (r₃ - r₂) / 2
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hthick_sub : thickening R (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂) ⊆ ball 0 r₃ := by
    intro x hx
    rw [mem_thickening_iff] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    rw [mem_ball_zero_iff] at hy ⊢
    calc ‖x‖ = dist x 0 := (dist_zero_right x).symm
      _ ≤ dist x y + dist y 0 := dist_triangle x y 0
      _ = dist x y + ‖y‖ := by rw [dist_zero_right]
      _ < R + r₂ := add_lt_add hxy hy
      _ < r₃ := by dsimp only [R]; linarith
  obtain ⟨Cc, hCc_nn, hCc⟩ := caccioppoli_contDiff_one (m := m) (Lam := Lam) hr₃₁ hlam
  obtain ⟨Cs, hCs_nn, hCs⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm
      (n := m) hα hα1 (lam := lam) (Lam := Lam) (M := (Ka : ℝ) * R ^ (α : ℝ))
  let Ω₃ : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨ball 0 r₃, isOpen_ball⟩
  let B_grad : ℝ := Real.sqrt (Cc * (Mv ^ 2 + Mg ^ 2))
  let K : ℝ≥0 := (Cs * ((KG : ℝ) +
    R ^ (-(((m : ℝ) + 1) / 2 + (α : ℝ))) * B_grad)).toNNReal
  have hdiff_ev : ∀ᶠ h in 𝓝[≠] (0 : ℝ), DifferentiableOn ℝ (v h) (ball 0 r₂) :=
    hev.mono fun h hh ↦ (hh.2.2.2.1.differentiableOn one_ne_zero).mono (ball_subset_ball hr₂₁.le)
  have hhol_ev : ∀ᶠ h in 𝓝[≠] (0 : ℝ), HolderOnWith K α (fderiv ℝ (v h)) (ball 0 r₂) := by
    refine hev.mono fun h ⟨ha, ha_h, hG_h, hv, hv_bd, hG_bd, hweak⟩ ↦ ?_
    have hcacc : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₃, ‖∇ (v h) x‖ ^ 2 ≤
        Cc * (Mv ^ 2 + Mg ^ 2) :=
      hCc hMv hMg ha (ha_h.continuousOn hα) (hG_h.continuousOn hα) hv hv_bd hG_bd hweak
    obtain ⟨Vh, _, hVh_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Ω₃) (p := 2) isOpen_ball hv
      (isCompact_closedBall 0 r₃) ball_subset_closedBall (closedBall_subset_ball hr₃₁)
    have hVh_norm : ‖W1p.gradient Vh‖ ≤ B_grad := by
      have hsq : ‖W1p.gradient Vh‖ ^ 2 ≤ Cc * (Mv ^ 2 + Mg ^ 2) := by
        rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
        have hcongr : ∫ x in Ω₃, ‖W1p.gradient Vh x‖ ^ 2 =
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₃, ‖∇ (v h) x‖ ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [hVh_grad] with x hx; rw [hx]
        rw [hcongr]; exact hcacc
      calc ‖W1p.gradient Vh‖ = Real.sqrt (‖W1p.gradient Vh‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (Cc * (Mv ^ 2 + Mg ^ 2)) := Real.sqrt_le_sqrt hsq
    have hVh_pde (φ : 𝓓(Ω₃, ℝ)) :
        energyFormH1 (a h) 0 0 Vh (W1p.ofTestFunctionₗ volume Ω₃ 2 φ) =
          ∫ x in Ω₃, ⟪G h x, ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ := by
      rw [energyFormH1_zero_zero_eq_setIntegral]
      have hcongr :
          ∫ x in Ω₃, matrixBilinearForm (a h x)
              (W1p.gradient (W1p.ofTestFunctionₗ volume Ω₃ 2 φ) x) (W1p.gradient Vh x) =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₃,
            matrixBilinearForm (a h x) (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)
              (∇ (v h) x) := by
        refine integral_congr_ae ?_
        filter_upwards [W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := Ω₃) (p := 2) φ ▸
          gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω₃) 2 φ, hVh_grad] with x hx1 hx2
        rw [hx1, hx2]
      rw [hcongr]
      have hsupp1 : tsupport (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) ⊆ ball 0 r₁ :=
        φ.tsupport_subset.trans (ball_subset_ball hr₃₁.le)
      have h1 := (setIntegral_eq_of_subset_compl_eq_zero (μ := volume)
        (f := fun x ↦ matrixBilinearForm (a h x) (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)
          (∇ (v h) x))
        (ball_subset_ball (x := (0 : EuclideanSpace ℝ (Fin (m + 1)))) hr₃₁.le) fun x hx ↦ by
          simp [gradient_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)]).symm
      have h2 := setIntegral_eq_of_subset_compl_eq_zero (μ := volume)
        (f := fun x ↦ ⟪G h x, ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫)
        (ball_subset_ball (x := (0 : EuclideanSpace ℝ (Fin (m + 1)))) hr₃₁.le) fun x hx ↦ by
          simp [gradient_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)]
      rw [h1, hweak (φ.contDiff.of_le (by simp)) φ.hasCompactSupport hsupp1, h2]; rfl
    have ha_ell2 : UniformlyEllipticOn (ball 0 r₂) (a h) lam Lam :=
      uniformlyEllipticOn_iff.mpr
        ⟨ha.pos, ha.le,
          fun x hx ↦ (uniformlyEllipticOn_iff.mp ha).2.2 (ball_subset_ball hr₂₁.le hx)⟩
    have hsch := hCs (Omega := Ω₃) (u := Vh) (a := a h) (G := G h)
      (Ka := Ka) (KG := KG) (S := ball 0 r₂) (R := R) ha_ell2
      (ha_h.mono (hthick_sub.trans (ball_subset_ball hr₃₁.le)))
      (hG_h.mono (hthick_sub.trans (ball_subset_ball hr₃₁.le)))
      le_rfl hVh_pde hR_pos hthick_sub
    have hK_le :
        (Cs * ((KG : ℝ) + R ^ (-(((m : ℝ) + 1) / 2 + (α : ℝ))) * ‖W1p.gradient Vh‖)).toNNReal ≤
          K := by
      refine Real.toNNReal_le_toNNReal ?_
      have hpow_nn : 0 ≤ R ^ (-(((m : ℝ) + 1) / 2 + (α : ℝ))) := Real.rpow_nonneg hR_pos.le _
      gcongr
    have hsch' : HolderOnWith K α
        (preciseRepresentative volume
          (W1p.gradient Vh : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))))
        (ball 0 r₂) := fun x hx y hy ↦
      (hsch x hx y hy).trans (by gcongr)
    have heq_pr : EqOn (preciseRepresentative volume
        (W1p.gradient Vh : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))))
        (∇ (v h)) (ball 0 r₂) := by
      have hloc : LocallyIntegrableOn
          (W1p.gradient Vh : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
          (ball 0 r₂) volume := by
        have hint3 : IntegrableOn
            (W1p.gradient Vh : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
            Ω₃ volume := by
          have hfin : volume (Ω₃ : Set (EuclideanSpace ℝ (Fin (m + 1)))) ≠ ⊤ :=
            (measure_ball_lt_top (x := 0) (r := r₃)).ne
          have : IsFiniteMeasure (volume.restrict (Ω₃ : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
            ⟨by simp [hfin.lt_top]⟩
          exact (Lp.memLp (W1p.gradient Vh)).integrable (by simp)
        exact (hint3.mono_set (ball_subset_ball hr₂₃.le)).locallyIntegrableOn
      have hae2 :
          (W1p.gradient Vh : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
            =ᵐ[volume.restrict (ball 0 r₂)] ∇ (v h) :=
        ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hr₂₃.le) hVh_grad
      have hcont2 : ContinuousOn (∇ (v h)) (ball 0 r₂) :=
        ((InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
          (hv.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)).mono (ball_subset_ball hr₂₁.le)
      exact eqOn_preciseRepresentative_of_continuousOn isOpen_ball hloc hae2 hcont2
    have hgrad_hold : HolderOnWith K α (∇ (v h)) (ball 0 r₂) := by
      refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      rw [← heq_pr hx, ← heq_pr hy]
      exact hsch'.dist_le hx hy
    have hfderiv_eq : fderiv ℝ (v h) = (InnerProductSpace.toDual ℝ _) ∘ ∇ (v h) := by
      ext x w
      rw [Function.comp_apply, InnerProductSpace.toDual_apply_apply, inner_gradient_left]
    rw [hfderiv_eq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).isometry.comp_holderOnWith
      hgrad_hold
  obtain ⟨hf_cd, hf_h⟩ :=
    contDiffOn_one_and_holderOnWith_fderiv_of_tendstoLocallyUniformlyOn hα isOpen_ball
      hdiff_ev hconv hhol_ev
  exact ⟨hf_cd, K, hf_h⟩

/-- Passes `h → 0` in the difference-quotient weak PDE via dominated convergence once `w` is
established to be `C²` on `ball 0 r_out`. -/
private lemma linear_div_bootstrap_pde_limit {m : ℕ} {r_in r_out r_mid r_hi lam Lam : ℝ}
    (hr_out : 0 < r_out) (hrm : r_out < r_mid) (hm_hi : r_mid < r_hi) (hhi_in : r_hi < r_in)
    {α : ℝ≥0} (hα1_le : (α : ℝ) ≤ 1)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {Ka1 KG1 : ℝ≥0} {MDa MDG MDw : ℝ}
    (ha_ell : UniformlyEllipticOn (ball 0 r_in) a lam Lam)
    (ha_cd : ContDiffOn ℝ 1 (fun x ↦ matrixBilinearForm (a x)) (ball 0 r_in))
    (ha_h : HolderOnWith Ka1 α (fderiv ℝ (fun x ↦ matrixBilinearForm (a x))) (ball 0 r_in))
    (hG_cd : ContDiffOn ℝ 1 G (ball 0 r_in))
    (hG_h : HolderOnWith KG1 α (fderiv ℝ G) (ball 0 r_in))
    (hw_cd : ContDiffOn ℝ 1 w (ball 0 r_in))
    (hw_cd2 : ContDiffOn ℝ 2 w (ball 0 r_out))
    (hMDa_nn : 0 ≤ MDa) (hMDG_nn : 0 ≤ MDG) (hMDw_nn : 0 ≤ MDw)
    (hMDa : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_hi,
      ‖fderiv ℝ (fun y ↦ matrixBilinearForm (a y)) x‖ ≤ MDa)
    (hMDG : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_hi, ‖fderiv ℝ G x‖ ≤ MDG)
    (hgrad_w_bd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_mid, ‖∇ w x‖ ≤ MDw)
    (hgrad_w_c : ContinuousOn (∇ w) (ball 0 r_in))
    {e : EuclideanSpace ℝ (Fin (m + 1))} (he : ‖e‖ = 1)
    (hweak_h : ∀ (h : ℝ), h ≠ 0 → |h| < r_hi - r_mid →
      ∀ {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}, ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ ball 0 r_mid →
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_mid,
          matrixBilinearForm (a (x + h • e)) (∇ φ x)
            (∇ (fun y ↦ h⁻¹ * (w (y + h • e) - w y)) x) =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_mid,
          ⟪h⁻¹ • (G (x + h • e) - G x) -
            bilinDualCLM (h⁻¹ • (matrixBilinearForm (a (x + h • e)) - matrixBilinearForm (a x)))
              (∇ w x), ∇ φ x⟫)
    {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_hc : HasCompactSupport φ) (hφ_supp : tsupport φ ⊆ ball 0 r_out) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_out,
      matrixBilinearForm (a x) (∇ φ x) (∇ (fun y ↦ fderiv ℝ w y e) x) =
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_out,
      ⟪fderiv ℝ G x e -
        bilinDualCLM (fderiv ℝ (fun y ↦ matrixBilinearForm (a y)) x e) (∇ w x), ∇ φ x⟫ := by
  have hr : r_out < r_in := hrm.trans (hm_hi.trans hhi_in)
  obtain ⟨r_φ, hr_φ_lt, hr_φ_sub⟩ : ∃ r_φ : ℝ, r_φ < r_out ∧ tsupport φ ⊆ ball 0 r_φ := by
    by_cases hne : (tsupport φ).Nonempty
    · obtain ⟨xm, hxm_mem, hxm_max⟩ :=
        hφ_hc.isCompact.exists_isMaxOn hne continuous_norm.continuousOn
      have hxm_lt : ‖xm‖ < r_out := mem_ball_zero_iff.mp (hφ_supp hxm_mem)
      refine ⟨(‖xm‖ + r_out) / 2, by linarith, fun x hx ↦ ?_⟩
      rw [mem_ball_zero_iff]; have hle : ‖x‖ ≤ ‖xm‖ := hxm_max hx; linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨r_out / 2, half_lt_self hr_out, by simp [hne]⟩
  let δ : ℝ := min ((r_out - r_φ) / 2) ((r_hi - r_mid) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  let r_φ' : ℝ := (r_φ + r_out) / 2
  have hr_φ'_lt : r_φ' < r_out := by dsimp only [r_φ']; linarith
  have hgrad_φ_c : Continuous (∇ φ) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hφ_cd.continuous_fderiv one_ne_zero)
  obtain ⟨Mφ0, hMφ0⟩ := hφ_hc.isCompact.exists_bound_of_continuousOn hgrad_φ_c.continuousOn
  let Mφ : ℝ := max Mφ0 0
  have hMφ_nn : 0 ≤ Mφ := le_max_right _ _
  have hMφ_bd (x : EuclideanSpace ℝ (Fin (m + 1))) : ‖∇ φ x‖ ≤ Mφ := by
    by_cases hx : x ∈ tsupport φ
    · exact (hMφ0 x hx).trans (le_max_left _ _)
    · rw [gradient_of_notMem_tsupport hx, norm_zero]; exact hMφ_nn
  have hgrad_w_cd1 : ContDiffOn ℝ 1 (∇ w) (ball 0 r_out) :=
    (InnerProductSpace.toDual ℝ _).symm.contDiff.comp_contDiffOn
      ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) isOpen_ball).mp hw_cd2).2.2
  obtain ⟨_, ⟨MD2w, hMD2w_nn, hMD2w⟩, _⟩ :=
    holderOnWith_of_contDiffOn_ball hr_φ'_lt hα1_le hgrad_w_cd1
  have hshift_φ' {h : ℝ} (hh : |h| < δ) :
      MapsTo (fun x ↦ x + h • e) (ball 0 r_φ) (ball 0 r_φ') := by
    intro x hx; rw [mem_ball_zero_iff] at hx ⊢
    have hh1 : |h| < (r_out - r_φ) / 2 := hh.trans_le (min_le_left _ _)
    calc ‖x + h • e‖ ≤ ‖x‖ + ‖h • e‖ := norm_add_le _ _
      _ = ‖x‖ + |h| := by rw [norm_smul, Real.norm_eq_abs, he, mul_one]
      _ < r_φ' := by dsimp only [r_φ']; linarith
  have hshift_in {h : ℝ} (hh : |h| < δ) :
      MapsTo (fun x ↦ x + h • e) (ball 0 r_out) (ball 0 r_in) := by
    intro x hx; rw [mem_ball_zero_iff] at hx ⊢
    have hh2 : |h| < (r_hi - r_mid) / 2 := hh.trans_le (min_le_right _ _)
    calc ‖x + h • e‖ ≤ ‖x‖ + ‖h • e‖ := norm_add_le _ _
      _ = ‖x‖ + |h| := by rw [norm_smul, Real.norm_eq_abs, he, mul_one]
      _ < r_in := by linarith
  let lhs_h : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun h x ↦
    matrixBilinearForm (a (x + h • e)) (∇ φ x)
      (∇ (fun y ↦ h⁻¹ * (w (y + h • e) - w y)) x)
  let rhs_h : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun h x ↦
    ⟪h⁻¹ • (G (x + h • e) - G x) -
      bilinDualCLM (h⁻¹ • (matrixBilinearForm (a (x + h • e)) - matrixBilinearForm (a x)))
        (∇ w x), ∇ φ x⟫
  let lhs_lim : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦
    matrixBilinearForm (a x) (∇ φ x) (∇ (fun y ↦ fderiv ℝ w y e) x)
  let rhs_lim : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦
    ⟪fderiv ℝ G x e - bilinDualCLM (fderiv ℝ (fun y ↦ matrixBilinearForm (a y)) x e) (∇ w x),
      ∇ φ x⟫
  have hsmall_δ : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| < δ :=
    ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by simpa using hδ_pos))
  have heq_ev : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_out, lhs_h h x =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_out, rhs_h h x := by
    filter_upwards [hsmall_δ, self_mem_nhdsWithin] with h hh (hh0 : h ≠ 0)
    have hh_mid : |h| < r_hi - r_mid := hh.trans_le ((min_le_right _ _).trans (by linarith))
    have h1 := hweak_h h hh0 hh_mid hφ_cd hφ_hc (hφ_supp.trans (ball_subset_ball hrm.le))
    have hL := (setIntegral_eq_of_subset_compl_eq_zero (μ := volume) (f := lhs_h h)
      (ball_subset_ball (x := (0 : EuclideanSpace ℝ (Fin (m + 1)))) hrm.le) fun x hx ↦ by
        simp [lhs_h, gradient_of_notMem_tsupport fun hm ↦ hx (hφ_supp hm)]).symm
    have hR := (setIntegral_eq_of_subset_compl_eq_zero (μ := volume) (f := rhs_h h)
      (ball_subset_ball (x := (0 : EuclideanSpace ℝ (Fin (m + 1)))) hrm.le) fun x hx ↦ by
        dsimp only [rhs_h]
        rw [gradient_of_notMem_tsupport fun hm ↦ hx (hφ_supp hm), inner_zero_right]).symm
    rw [hL, hR]; exact h1
  have hgrad_dq {h : ℝ} (hh : |h| < δ) {x : EuclideanSpace ℝ (Fin (m + 1))}
      (hx : x ∈ ball 0 r_out) :
      ∇ (fun y ↦ h⁻¹ * (w (y + h • e) - w y)) x = h⁻¹ • (∇ w (x + h • e) - ∇ w x) :=
    gradient_diffQuot_eq
      ((hw_cd.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball hr.le hx)))
      ((hw_cd.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds (hshift_in hh hx)))
  have htend_L : Tendsto (fun h ↦ ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_out,
      lhs_h h x) (𝓝[≠] (0 : ℝ))
      (𝓝 (∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_out, lhs_lim x)) := by
    let boundL : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun _ ↦ Lam * Mφ * MD2w
    refine tendsto_integral_filter_of_dominated_convergence boundL ?_ ?_
      (integrableOn_const (measure_ball_lt_top (x := 0) (r := r_out)).ne) ?_
    · filter_upwards [hsmall_δ] with h hh
      have hc : ContinuousOn (fun x ↦ matrixBilinearForm (a (x + h • e)) (∇ φ x)
          (h⁻¹ • (∇ w (x + h • e) - ∇ w x))) (ball 0 r_out) :=
        ((ha_cd.continuousOn.comp (continuous_id.add continuous_const).continuousOn
          (hshift_in hh)).clm_apply hgrad_φ_c.continuousOn).clm_apply
          (((hgrad_w_c.comp (continuous_id.add continuous_const).continuousOn
            (hshift_in hh)).sub (hgrad_w_c.mono (ball_subset_ball hr.le))).const_smul h⁻¹)
      exact (hc.aestronglyMeasurable measurableSet_ball).congr
        ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
          dsimp only [lhs_h]; rw [hgrad_dq hh hx])
    · filter_upwards [hsmall_δ, self_mem_nhdsWithin] with h hh (hh0 : h ≠ 0)
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      by_cases hxφ : x ∈ tsupport φ
      · have hxh_φ' : x + h • e ∈ ball 0 r_φ' := hshift_φ' hh (hr_φ_sub hxφ)
        have hmv := (convex_ball (0 : EuclideanSpace ℝ (Fin (m + 1)))
          r_φ').norm_image_sub_le_of_norm_fderivWithin_le
          (fun z hz ↦ (hgrad_w_cd1.differentiableOn one_ne_zero z
            (ball_subset_ball hr_φ'_lt.le hz)).mono (ball_subset_ball hr_φ'_lt.le))
          (fun z hz ↦ by rw [fderivWithin_of_isOpen isOpen_ball hz]; exact hMD2w z hz)
          (ball_subset_ball (by dsimp only [r_φ']; linarith) (hr_φ_sub hxφ)) hxh_φ'
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he, mul_one] at hmv
        have hbd_dq : ‖h⁻¹ • (∇ w (x + h • e) - ∇ w x)‖ ≤ MD2w := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv]
          calc |h|⁻¹ * ‖∇ w (x + h • e) - ∇ w x‖ ≤ |h|⁻¹ * (MD2w * |h|) :=
                mul_le_mul_of_nonneg_left hmv (inv_nonneg.mpr (abs_nonneg _))
            _ = MD2w := by field_simp [abs_ne_zero.mpr hh0]
        dsimp only [lhs_h, boundL]
        rw [hgrad_dq hh hx]
        exact ha_ell.norm_point_matrixBilinearForm_le_mul_of_norm_le
          (hshift_in hh hx) (hMφ_bd x) hbd_dq
      · dsimp only [lhs_h, boundL]
        rw [gradient_of_notMem_tsupport hxφ, map_zero, zero_apply, norm_zero]
        have := ha_ell.upper_nonneg; positivity
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      by_cases hxφ : x ∈ tsupport φ
      · have h1 : Tendsto (fun h : ℝ ↦ matrixBilinearForm (a (x + h • e))) (𝓝[≠] (0 : ℝ))
            (𝓝 (matrixBilinearForm (a x))) :=
          (ha_cd.continuousOn.continuousAt
            (isOpen_ball.mem_nhds (ball_subset_ball hr.le hx))).tendsto.comp <| by
              simpa using (tendsto_const_nhds (x := x)).add
                (((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).smul_const e)
        have h2 : Tendsto (fun h : ℝ ↦ h⁻¹ • (∇ w (x + h • e) - ∇ w x)) (𝓝[≠] (0 : ℝ))
            (𝓝 (∇ (fun y ↦ fderiv ℝ w y e) x)) := by
          rw [← fderiv_gradient_eq_gradient_fderiv isOpen_ball hw_cd2 hx e]
          exact tendsto_diffQuot_of_differentiableAt
            ((hgrad_w_cd1.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hx))
        have h1φ : Tendsto (fun h : ℝ ↦ matrixBilinearForm (a (x + h • e)) (∇ φ x))
            (𝓝[≠] (0 : ℝ)) (𝓝 (matrixBilinearForm (a x) (∇ φ x))) :=
          ((ContinuousLinearMap.apply ℝ _ (∇ φ x)).continuous.tendsto _).comp h1
        refine ((isBoundedBilinearMap_apply.continuous.tendsto _).comp
          (h1φ.prodMk_nhds h2)).congr' ?_
        filter_upwards [hsmall_δ] with h hh
        dsimp only [lhs_h]; rw [hgrad_dq hh hx]; rfl
      · simp [lhs_h, lhs_lim, gradient_of_notMem_tsupport hxφ]
  have htend_R : Tendsto (fun h ↦ ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_out,
      rhs_h h x) (𝓝[≠] (0 : ℝ))
      (𝓝 (∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_out, rhs_lim x)) := by
    let boundR : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun _ ↦ (MDG + MDa * MDw) * Mφ
    refine tendsto_integral_filter_of_dominated_convergence boundR ?_ ?_
      (integrableOn_const (measure_ball_lt_top (x := 0) (r := r_out)).ne) ?_
    · filter_upwards [hsmall_δ] with h hh
      have hc1 := ((hG_cd.continuousOn.comp
        (continuous_id.add continuous_const).continuousOn (hshift_in hh)).sub
        (hG_cd.continuousOn.mono (ball_subset_ball hr.le))).const_smul h⁻¹
      have hda_c := ((ha_cd.continuousOn.comp
        (continuous_id.add continuous_const).continuousOn (hshift_in hh)).sub
        (ha_cd.continuousOn.mono (ball_subset_ball hr.le))).const_smul h⁻¹
      have hc2 := bilinDualCLM.isBoundedBilinearMap.continuous.comp_continuousOn
        (hda_c.prodMk (hgrad_w_c.mono (ball_subset_ball hr.le)))
      exact ((hc1.sub hc2).inner hgrad_φ_c.continuousOn).aestronglyMeasurable measurableSet_ball
    · filter_upwards [hsmall_δ, self_mem_nhdsWithin] with h hh (hh0 : h ≠ 0)
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hh_mid : |h| < r_hi - r_mid := hh.trans_le ((min_le_right _ _).trans (by linarith))
      have hx_mid : x ∈ ball 0 r_mid := ball_subset_ball hrm.le hx
      have hda_dq := (diffQuot_holder_and_bound hm_hi (ha_cd.mono (ball_subset_ball hhi_in.le))
        (by simpa [Real.toNNReal_coe] using ha_h.mono (ball_subset_ball hhi_in.le))
        Ka1.coe_nonneg hMDa e he hh0 hh_mid).1 x hx_mid
      have hdG_dq := (diffQuot_holder_and_bound hm_hi (hG_cd.mono (ball_subset_ball hhi_in.le))
        (by simpa [Real.toNNReal_coe] using hG_h.mono (ball_subset_ball hhi_in.le))
        KG1.coe_nonneg hMDG e he hh0 hh_mid).1 x hx_mid
      have hvec_bd : ‖h⁻¹ • (G (x + h • e) - G x) -
          bilinDualCLM (h⁻¹ • (matrixBilinearForm (a (x + h • e)) - matrixBilinearForm (a x)))
            (∇ w x)‖ ≤ MDG + MDa * MDw :=
        (norm_sub_le _ _).trans (add_le_add hdG_dq ((norm_bilinDualCLM_le _ _).trans
          (mul_le_mul hda_dq (hgrad_w_bd x hx_mid) (norm_nonneg _) hMDa_nn)))
      dsimp only [rhs_h, boundR]
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hvec_bd (hMφ_bd x) (norm_nonneg _) (by positivity))
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hx_in : x ∈ ball 0 r_in := ball_subset_ball hr.le hx
      have hG_t := tendsto_diffQuot_of_differentiableAt (e := e)
        ((hG_cd.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hx_in))
      have ha_t := tendsto_diffQuot_of_differentiableAt (e := e)
        ((ha_cd.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hx_in))
      have hda_w := ((ContinuousLinearMap.apply ℝ _ (∇ w x)).continuous.tendsto _).comp
        ((bilinDualCLM.continuous.tendsto _).comp ha_t)
      exact (hG_t.sub hda_w).inner tendsto_const_nhds
  exact tendsto_nhds_unique (htend_L.congr' heq_ev) htend_R

/-- **Linear divergence-form Schauder bootstrap**: upgrades a `C^{1,α}` weak solution of
`∫ B(a x, ∇φ, ∇w) = ∫ ⟪G x, ∇φ⟫` with `C^{1,α}` coefficients `a` and RHS `G` on `ball 0 r_in`
to `C^{2,α}` on any smaller ball `ball 0 r_out`, and derives the differentiated weak PDE for
every coordinate partial derivative `∂_l w`. -/
theorem linear_div_bootstrap {m : ℕ} {r_in r_out lam Lam : ℝ}
    (hr_out : 0 < r_out) (hr : r_out < r_in) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {Ka1 KG1 Kw : ℝ≥0}
    (ha_ell : UniformlyEllipticOn (ball 0 r_in) a lam Lam)
    (ha_cd : ContDiffOn ℝ 1 (fun x ↦ matrixBilinearForm (a x)) (ball 0 r_in))
    (ha_h : HolderOnWith Ka1 α (fderiv ℝ (fun x ↦ matrixBilinearForm (a x))) (ball 0 r_in))
    (hG_cd : ContDiffOn ℝ 1 G (ball 0 r_in))
    (hG_h : HolderOnWith KG1 α (fderiv ℝ G) (ball 0 r_in))
    (hw_cd : ContDiffOn ℝ 1 w (ball 0 r_in))
    (hw_h : HolderOnWith Kw α (fderiv ℝ w) (ball 0 r_in))
    (hweak : ∀ {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ ball 0 r_in →
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_in,
        matrixBilinearForm (a x) (∇ φ x) (∇ w x) =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_in, ⟪G x, ∇ φ x⟫) :
    ContDiffOn ℝ 2 w (ball 0 r_out) ∧
    (∃ K₂ : ℝ≥0, HolderOnWith K₂ α (fderiv ℝ (fderiv ℝ w)) (ball 0 r_out)) ∧
    (∀ l : Fin (m + 1), ∀ {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
      ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 r_out →
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_out,
        matrixBilinearForm (a x) (∇ φ x)
          (∇ (fun y ↦ fderiv ℝ w y (EuclideanSpace.single l 1)) x) =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_out,
        ⟪fderiv ℝ G x (EuclideanSpace.single l 1) -
          bilinDualCLM (fderiv ℝ (fun y ↦ matrixBilinearForm (a y)) x
            (EuclideanSpace.single l 1)) (∇ w x), ∇ φ x⟫) := by
  have hα1_le : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
  let r_mid : ℝ := (r_out + r_in) / 2
  let r_hi : ℝ := (r_mid + r_in) / 2
  have hrm : r_out < r_mid := by dsimp only [r_mid]; linarith
  have hm_hi : r_mid < r_hi := by dsimp only [r_mid, r_hi]; linarith
  have hhi_in : r_hi < r_in := by dsimp only [r_mid, r_hi]; linarith
  obtain ⟨_, ⟨MDa, hMDa_nn, hMDa⟩, ⟨Ka0, hKa0⟩⟩ :=
    holderOnWith_of_contDiffOn_ball hhi_in hα1_le ha_cd
  obtain ⟨_, ⟨MDG, hMDG_nn, hMDG⟩, _⟩ :=
    holderOnWith_of_contDiffOn_ball hhi_in hα1_le hG_cd
  obtain ⟨_, ⟨MDw, hMDw_nn, hMDw⟩, _⟩ :=
    holderOnWith_of_contDiffOn_ball hhi_in hα1_le hw_cd
  have hgrad_w_bd (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ ball 0 r_mid) :
      ‖∇ w x‖ ≤ MDw := by
    change ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm (fderiv ℝ w x)‖ ≤ MDw
    rw [LinearIsometryEquiv.norm_map]
    exact hMDw x (ball_subset_ball hm_hi.le hx)
  have hgrad_w_hold : HolderOnWith Kw α (∇ w) (ball 0 r_mid) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm.isometry.comp_holderOnWith
      (hw_h.mono (ball_subset_ball (hm_hi.trans hhi_in).le))
  have hgrad_w_c : ContinuousOn (∇ w) (ball 0 r_in) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hw_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  -- Difference-quotient step for each coordinate direction `l`.
  have hstep (l : Fin (m + 1)) :
      let e : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single l 1
      let wh : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
        fun h x ↦ h⁻¹ * (w (x + h • e) - w x)
      let ah : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        fun h x ↦ a (x + h • e)
      let Gh : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
        fun h x ↦ h⁻¹ • (G (x + h • e) - G x) -
          bilinDualCLM (h⁻¹ • (matrixBilinearForm (a (x + h • e)) - matrixBilinearForm (a x)))
            (∇ w x)
      ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ w x e) (ball 0 r_out) ∧
      (∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ (fun x ↦ fderiv ℝ w x e)) (ball 0 r_out)) ∧
      (∀ h : ℝ, h ≠ 0 → |h| < r_hi - r_mid →
        ∀ {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}, ContDiff ℝ 1 φ → HasCompactSupport φ →
          tsupport φ ⊆ ball 0 r_mid →
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_mid,
            matrixBilinearForm (ah h x) (∇ φ x) (∇ (wh h) x) =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_mid, ⟪Gh h x, ∇ φ x⟫) := by
    intro e wh ah Gh
    have he : ‖e‖ = 1 := by simp [e]
    have hweak_h (h : ℝ) (hh0 : h ≠ 0) (hh : |h| < r_hi - r_mid)
        {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hφ_cd : ContDiff ℝ 1 φ)
        (hφ_hc : HasCompactSupport φ) (hφ_supp : tsupport φ ⊆ ball 0 r_mid) :
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_mid,
          matrixBilinearForm (ah h x) (∇ φ x) (∇ (wh h) x) =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_mid, ⟪Gh h x, ∇ φ x⟫ := by
      let φs : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ φ (y - h • e)
      have hφs_cd : ContDiff ℝ 1 φs := hφ_cd.comp (contDiff_id.sub contDiff_const)
      have hφs_supp_eq : tsupport φs ⊆ (· + h • e) '' tsupport φ := by
        have hcl : IsClosed ((· + h • e) '' tsupport φ) :=
          (hφ_hc.isCompact.image (continuous_id.add continuous_const)).isClosed
        exact closure_minimal (fun y hy ↦ ⟨y - h • e, subset_tsupport φ hy, sub_add_cancel _ _⟩) hcl
      have hφs_hc : HasCompactSupport φs :=
        (hφ_hc.isCompact.image (continuous_id.add continuous_const)).of_isClosed_subset
          (isClosed_tsupport φs) hφs_supp_eq
      have hφs_ball : tsupport φs ⊆ ball 0 r_in := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := hφs_supp_eq hy
        have hz_m : ‖z‖ < r_mid := mem_ball_zero_iff.mp (hφ_supp hz)
        rw [mem_ball_zero_iff]
        calc ‖z + h • e‖ ≤ ‖z‖ + ‖h • e‖ := norm_add_le _ _
          _ = ‖z‖ + |h| := by rw [norm_smul, Real.norm_eq_abs, he, mul_one]
          _ < r_in := by linarith
      have hgrad_φs (x : EuclideanSpace ℝ (Fin (m + 1))) : ∇ φs (x + h • e) = ∇ φ x := by
        have h1 : HasFDerivAt (fun y ↦ y - h • e)
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1)))) (x + h • e) :=
          (hasFDerivAt_id _).sub_const _
        have h2 : HasFDerivAt φ (fderiv ℝ φ x) ((x + h • e) - h • e) := by
          rw [add_sub_cancel_right]; exact (hφ_cd.differentiable one_ne_zero x).hasFDerivAt
        have h3 : HasFDerivAt φs (fderiv ℝ φ x) (x + h • e) := by
          simpa [φs, Function.comp_def] using h2.comp (x + h • e) h1
        change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ φs (x + h • e)) =
          (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ φ x)
        rw [h3.fderiv]
      have hshift_B :
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_mid,
            matrixBilinearForm (a (x + h • e)) (∇ φ x) (∇ w (x + h • e)) =
          ∫ y in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_in,
            matrixBilinearForm (a y) (∇ φs y) (∇ w y) := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
              simp [gradient_of_notMem_tsupport fun hm ↦ hx (hφ_supp hm)]),
            setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy ↦ by
              simp [gradient_of_notMem_tsupport fun hm ↦ hy (hφs_ball hm)]),
            ← integral_add_right_eq_self
              (fun y ↦ matrixBilinearForm (a y) (∇ φs y) (∇ w y)) (h • e)]
        congr 1; ext x; rw [hgrad_φs x]
      have hshift_G :
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_mid, ⟪G (x + h • e), ∇ φ x⟫ =
          ∫ y in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_in, ⟪G y, ∇ φs y⟫ := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
              simp [gradient_of_notMem_tsupport fun hm ↦ hx (hφ_supp hm)]),
            setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy ↦ by
              simp [gradient_of_notMem_tsupport fun hm ↦ hy (hφs_ball hm)]),
            ← integral_add_right_eq_self (fun y ↦ ⟪G y, ∇ φs y⟫) (h • e)]
        congr 1; ext x; rw [hgrad_φs x]
      have hbase_B := (setIntegral_eq_of_subset_compl_eq_zero (μ := volume)
        (f := fun y ↦ matrixBilinearForm (a y) (∇ φ y) (∇ w y))
        (ball_subset_ball (x := (0 : EuclideanSpace ℝ (Fin (m + 1))))
          (hm_hi.trans hhi_in).le) fun y hy ↦ by
            simp [gradient_of_notMem_tsupport fun hm ↦ hy (hφ_supp hm)]).symm
      have hbase_G := (setIntegral_eq_of_subset_compl_eq_zero (μ := volume)
        (f := fun y ↦ ⟪G y, ∇ φ y⟫)
        (ball_subset_ball (x := (0 : EuclideanSpace ℝ (Fin (m + 1))))
          (hm_hi.trans hhi_in).le) fun y hy ↦ by
            simp [gradient_of_notMem_tsupport fun hm ↦ hy (hφ_supp hm)]).symm
      have heq1 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_mid,
            matrixBilinearForm (a (x + h • e)) (∇ φ x) (∇ w (x + h • e)) =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_mid, ⟪G (x + h • e), ∇ φ x⟫ := by
        rw [hshift_B, hweak hφs_cd hφs_hc hφs_ball, ← hshift_G]
      have heq0 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_mid,
            matrixBilinearForm (a x) (∇ φ x) (∇ w x) =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_mid, ⟪G x, ∇ φ x⟫ := by
        rw [hbase_B, hweak hφ_cd hφ_hc (hφ_supp.trans (ball_subset_ball (hm_hi.trans hhi_in).le)),
          ← hbase_G]
      have hshift_sub : MapsTo (fun x ↦ x + h • e) (ball 0 r_mid) (ball 0 r_in) := by
        intro x hx; rw [mem_ball_zero_iff] at hx ⊢
        calc ‖x + h • e‖ ≤ ‖x‖ + ‖h • e‖ := norm_add_le _ _
          _ = ‖x‖ + |h| := by rw [norm_smul, Real.norm_eq_abs, he, mul_one]
          _ < r_in := by linarith
      have hgrad_φ_c : Continuous (∇ φ) :=
        (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hφ_cd.continuous_fderiv one_ne_zero)
      have ha_sh_c := ha_cd.continuousOn.comp (continuous_id.add continuous_const).continuousOn
        hshift_sub
      have hw_sh_c := hgrad_w_c.comp (continuous_id.add continuous_const).continuousOn hshift_sub
      have ha_m_c := ha_cd.continuousOn.mono (ball_subset_ball (hm_hi.trans hhi_in).le)
      have hw_m_c := hgrad_w_c.mono (ball_subset_ball (hm_hi.trans hhi_in).le)
      have hG_sh_c := hG_cd.continuousOn.comp (continuous_id.add continuous_const).continuousOn
        hshift_sub
      have hG_m_c := hG_cd.continuousOn.mono (ball_subset_ball (hm_hi.trans hhi_in).le)
      have h_i1 : IntegrableOn (fun x ↦ matrixBilinearForm (a (x + h • e)) (∇ φ x)
          (∇ w (x + h • e))) (ball 0 r_mid) volume :=
        integrableOn_of_continuousOn_support_subset hφ_hc.isCompact hφ_supp
          ((ha_sh_c.clm_apply hgrad_φ_c.continuousOn).clm_apply hw_sh_c)
          fun x hx ↦ by simp [gradient_of_notMem_tsupport hx]
      have h_i0 : IntegrableOn (fun x ↦ matrixBilinearForm (a x) (∇ φ x) (∇ w x))
          (ball 0 r_mid) volume :=
        integrableOn_of_continuousOn_support_subset hφ_hc.isCompact hφ_supp
          ((ha_m_c.clm_apply hgrad_φ_c.continuousOn).clm_apply hw_m_c)
          fun x hx ↦ by simp [gradient_of_notMem_tsupport hx]
      have h_iG1 : IntegrableOn (fun x ↦ ⟪G (x + h • e), ∇ φ x⟫) (ball 0 r_mid) volume :=
        integrableOn_of_continuousOn_support_subset hφ_hc.isCompact hφ_supp
          (hG_sh_c.inner hgrad_φ_c.continuousOn)
          fun x hx ↦ by simp [gradient_of_notMem_tsupport hx]
      have h_iG0 : IntegrableOn (fun x ↦ ⟪G x, ∇ φ x⟫) (ball 0 r_mid) volume :=
        integrableOn_of_continuousOn_support_subset hφ_hc.isCompact hφ_supp
          (hG_m_c.inner hgrad_φ_c.continuousOn)
          fun x hx ↦ by simp [gradient_of_notMem_tsupport hx]
      have h_icross : IntegrableOn (fun x ↦ matrixBilinearForm (a (x + h • e)) (∇ φ x)
          (h⁻¹ • (∇ w (x + h • e) - ∇ w x))) (ball 0 r_mid) volume :=
        integrableOn_of_continuousOn_support_subset hφ_hc.isCompact hφ_supp
          ((ha_sh_c.clm_apply hgrad_φ_c.continuousOn).clm_apply
            ((hw_sh_c.sub hw_m_c).const_smul h⁻¹))
          fun x hx ↦ by simp [gradient_of_notMem_tsupport hx]
      have h_ida : IntegrableOn (fun x ↦
          ⟪bilinDualCLM (h⁻¹ • (matrixBilinearForm (a (x + h • e)) - matrixBilinearForm (a x)))
            (∇ w x), ∇ φ x⟫) (ball 0 r_mid) volume :=
        integrableOn_of_continuousOn_support_subset hφ_hc.isCompact hφ_supp
          ((bilinDualCLM.isBoundedBilinearMap.continuous.comp_continuousOn
            (((ha_sh_c.sub ha_m_c).const_smul h⁻¹).prodMk hw_m_c)).inner
            hgrad_φ_c.continuousOn)
          fun x hx ↦ by simp [gradient_of_notMem_tsupport hx]
      have hdiff_eq :
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_mid,
            h⁻¹ * (matrixBilinearForm (a (x + h • e)) (∇ φ x) (∇ w (x + h • e)) -
              matrixBilinearForm (a x) (∇ φ x) (∇ w x)) =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_mid,
            h⁻¹ * (⟪G (x + h • e), ∇ φ x⟫ - ⟪G x, ∇ φ x⟫) := by
        rw [integral_const_mul, integral_const_mul, integral_sub h_i1 h_i0,
          integral_sub h_iG1 h_iG0, heq1, heq0]
      have hlhs_pt : EqOn
          (fun x ↦ h⁻¹ * (matrixBilinearForm (a (x + h • e)) (∇ φ x) (∇ w (x + h • e)) -
              matrixBilinearForm (a x) (∇ φ x) (∇ w x)))
          (fun x ↦ matrixBilinearForm (a (x + h • e)) (∇ φ x) (h⁻¹ • (∇ w (x + h • e) - ∇ w x)) +
            ⟪bilinDualCLM (h⁻¹ • (matrixBilinearForm (a (x + h • e)) - matrixBilinearForm (a x)))
              (∇ w x), ∇ φ x⟫) (ball 0 r_mid) := by
        intro x _
        dsimp only
        rw [inner_bilinDualCLM, FunLike.coe_smul, FunLike.coe_sub,
          Pi.smul_apply, Pi.sub_apply, FunLike.coe_smul, FunLike.coe_sub,
          Pi.smul_apply, Pi.sub_apply, map_smul, map_sub, smul_eq_mul, smul_eq_mul]
        ring
      have hrhs_pt : EqOn
          (fun x ↦ h⁻¹ * (⟪G (x + h • e), ∇ φ x⟫ - ⟪G x, ∇ φ x⟫))
          (fun x ↦ ⟪Gh h x, ∇ φ x⟫ +
            ⟪bilinDualCLM (h⁻¹ • (matrixBilinearForm (a (x + h • e)) - matrixBilinearForm (a x)))
              (∇ w x), ∇ φ x⟫) (ball 0 r_mid) := by
        intro x _; dsimp only [Gh]
        rw [inner_sub_left, real_inner_smul_left, inner_sub_left]; ring
      have h_iGh : IntegrableOn (fun x ↦ ⟪Gh h x, ∇ φ x⟫) (ball 0 r_mid) volume :=
        IntegrableOn.congr_fun
          (((h_iG1.sub h_iG0).const_mul h⁻¹).sub h_ida)
          (fun x _ ↦ by
            simp only [Pi.sub_apply, Gh, inner_sub_left, real_inner_smul_left, mul_sub])
          measurableSet_ball
      rw [setIntegral_congr_fun measurableSet_ball hlhs_pt,
        setIntegral_congr_fun measurableSet_ball hrhs_pt,
        integral_add h_icross h_ida, integral_add h_iGh h_ida] at hdiff_eq
      rw [← add_right_cancel hdiff_eq]
      exact setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
        dsimp only [ah, wh]
        rw [gradient_diffQuot_eq
          ((hw_cd.differentiableOn one_ne_zero).differentiableAt
            (isOpen_ball.mem_nhds (ball_subset_ball (hm_hi.trans hhi_in).le hx)))
          ((hw_cd.differentiableOn one_ne_zero).differentiableAt
            (isOpen_ball.mem_nhds (hshift_sub hx)))]
    have hconv_w : TendstoLocallyUniformlyOn wh (fun x ↦ fderiv ℝ w x e)
        (𝓝[≠] (0 : ℝ)) (ball 0 r_out) :=
      tendstoLocallyUniformlyOn_diffQuot (hrm.trans (hm_hi.trans hhi_in)) hα hw_cd hw_h e he
    let Mg : ℝ := MDG + MDa * MDw
    let KG : ℝ≥0 := KG1 + (‖bilinDualCLM (E := EuclideanSpace ℝ (Fin (m + 1)))‖ *
      ((Ka1 : ℝ) * MDw + MDa * (Kw : ℝ))).toNNReal
    have hev : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
        UniformlyEllipticOn (ball 0 r_mid) (ah h) lam Lam ∧
        HolderOnWith Ka0 α (fun x ↦ matrixBilinearForm (ah h x)) (ball 0 r_mid) ∧
        HolderOnWith KG α (Gh h) (ball 0 r_mid) ∧
        ContDiffOn ℝ 1 (wh h) (ball 0 r_mid) ∧
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_mid, |wh h x| ≤ MDw) ∧
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_mid, ‖Gh h x‖ ≤ Mg) ∧
        (∀ {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}, ContDiff ℝ 1 φ → HasCompactSupport φ →
          tsupport φ ⊆ ball 0 r_mid →
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_mid,
            matrixBilinearForm (ah h x) (∇ φ x) (∇ (wh h) x) =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_mid, ⟪Gh h x, ∇ φ x⟫) := by
      have hsmall : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| < r_hi - r_mid :=
        ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).eventually
          (Iio_mem_nhds (by simpa using sub_pos.mpr hm_hi))
      filter_upwards [hsmall, self_mem_nhdsWithin] with h hh (hh0 : h ≠ 0)
      have hshift_hi : MapsTo (fun x ↦ x + h • e) (ball 0 r_mid) (ball 0 r_hi) := by
        intro x hx; rw [mem_ball_zero_iff] at hx ⊢
        calc ‖x + h • e‖ ≤ ‖x‖ + ‖h • e‖ := norm_add_le _ _
          _ = ‖x‖ + |h| := by rw [norm_smul, Real.norm_eq_abs, he, mul_one]
          _ < r_hi := by linarith
      have hda_dq := diffQuot_holder_and_bound hm_hi (ha_cd.mono (ball_subset_ball hhi_in.le))
        (by simpa [Real.toNNReal_coe] using ha_h.mono (ball_subset_ball hhi_in.le))
        Ka1.coe_nonneg hMDa e he hh0 hh
      have hdG_dq := diffQuot_holder_and_bound hm_hi (hG_cd.mono (ball_subset_ball hhi_in.le))
        (by simpa [Real.toNNReal_coe] using hG_h.mono (ball_subset_ball hhi_in.le))
        KG1.coe_nonneg hMDG e he hh0 hh
      have hdw_dq := diffQuot_holder_and_bound hm_hi (hw_cd.mono (ball_subset_ball hhi_in.le))
        (by simpa [Real.toNNReal_coe] using hw_h.mono (ball_subset_ball hhi_in.le))
        Kw.coe_nonneg hMDw e he hh0 hh
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hweak_h h hh0 hh⟩
      · exact uniformlyEllipticOn_iff.mpr ⟨ha_ell.pos, ha_ell.le, fun x hx ↦
          (uniformlyEllipticOn_iff.mp ha_ell).2.2 (ball_subset_ball hhi_in.le (hshift_hi hx))⟩
      · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
        simpa [ah, dist_eq_norm] using hKa0.dist_le (hshift_hi hx) (hshift_hi hy)
      · have hprod_h := holderOnWith_bilin_apply hMDa_nn hMDw_nn
          (bilinDualCLM (E := EuclideanSpace ℝ (Fin (m + 1))))
          hda_dq.1 hgrad_w_bd (by simpa [Real.toNNReal_coe] using hda_dq.2) hgrad_w_hold
        have hG1_h : HolderOnWith KG1 α (fun x ↦ h⁻¹ • (G (x + h • e) - G x)) (ball 0 r_mid) := by
          simpa [Real.toNNReal_coe] using hdG_dq.2
        exact hG1_h.sub hprod_h
      · exact contDiffOn_const.mul
          (((hw_cd.mono (ball_subset_ball hhi_in.le)).comp
            (contDiff_id.add contDiff_const).contDiffOn hshift_hi).sub
            (hw_cd.mono (ball_subset_ball (hm_hi.trans hhi_in).le)))
      · intro x hx; simpa [wh, Real.norm_eq_abs, smul_eq_mul] using hdw_dq.1 x hx
      · intro x hx; dsimp only [Gh]
        calc ‖h⁻¹ • (G (x + h • e) - G x) -
              bilinDualCLM (h⁻¹ • (matrixBilinearForm (a (x + h • e)) -
                matrixBilinearForm (a x))) (∇ w x)‖
            ≤ ‖h⁻¹ • (G (x + h • e) - G x)‖ +
              ‖bilinDualCLM (h⁻¹ • (matrixBilinearForm (a (x + h • e)) -
                matrixBilinearForm (a x))) (∇ w x)‖ := norm_sub_le _ _
          _ ≤ MDG + MDa * MDw :=
              add_le_add (hdG_dq.1 x hx) ((norm_bilinDualCLM_le _ _).trans
                (mul_le_mul (hda_dq.1 x hx) (hgrad_w_bd x hx) (norm_nonneg _) hMDa_nn))
          _ = Mg := rfl
    obtain ⟨hcd1, K, hK⟩ := core_schauder_diffQuot hrm hα hα1 ha_ell.pos hMDw_nn
      (by positivity : 0 ≤ Mg) hconv_w hev
    exact ⟨hcd1, ⟨K, hK⟩, hweak_h⟩
  have hw_cd2 : ContDiffOn ℝ 2 w (ball 0 r_out) :=
    contDiffOn_succ_of_forall_partial (k := 1) isOpen_ball
      ((hw_cd.differentiableOn one_ne_zero).mono (ball_subset_ball hr.le))
      fun l ↦ (hstep l).1
  have hw_h2 : ∃ K₂ : ℝ≥0, HolderOnWith K₂ α (fderiv ℝ (fderiv ℝ w)) (ball 0 r_out) :=
    exists_holderOnWith_fderiv_fderiv_of_forall_partial isOpen_ball
      fun l ↦ ⟨(hstep l).1.differentiableOn one_ne_zero, (hstep l).2.1⟩
  refine ⟨hw_cd2, hw_h2, fun l φ hφ_cd hφ_hc hφ_supp ↦
    linear_div_bootstrap_pde_limit hr_out hrm hm_hi hhi_in hα1_le ha_ell ha_cd ha_h hG_cd hG_h
      hw_cd hw_cd2 hMDa_nn hMDG_nn hMDw_nn hMDa hMDG hgrad_w_bd hgrad_w_c (by simp)
      (hstep l).2.2 hφ_cd hφ_hc hφ_supp⟩

end CoreBootstrap

end TauCeti
