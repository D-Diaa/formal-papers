module

public import PaperLib.Dynamics.DifferenceEquation.CubicElimination
public import PaperLib.Dynamics.DifferenceEquation.TaylorNormalForm
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Parameter-Difference and Normal-Form Remainder Bounds

This module establishes the second-order parameter-perturbation estimate for a `C^5` planar
discrete-time family `F(μ, x)` conjugated by parameter-dependent linear canonicalizers
`P(μ), P_inv(μ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)` satisfying `‖P(μ) - id‖ ≤ C_P |μ|`,
`‖P_inv(μ) - id‖ ≤ C_P |μ|`, and `‖λ(μ) - μ₀‖ ≤ C_lam |μ|`, together with the combined
polar normal-form remainder and local Lipschitz estimate for `T w = ψ (ftilde μ (Φ w))`.

## Main declarations

- `Dynamics.clm_near_id_bounds`: two-sided operator bounds `(1 / 2) * ‖v‖ ≤ ‖L v‖ ≤ (3 / 2) * ‖v‖`
  when `‖L - id‖ ≤ 1 / 2`.
- `Dynamics.planar_param_conjugacy_diff_bound`: uniform `O(|μ| s)` Lipschitz bound for
  `ftilde μ z - ftilde 0 z - (lam μ - μ₀) * z` over `closedBall 0 s`.
- `Dynamics.polar_normal_form_rem_bound`: quantitative `O(ε ‖w‖² + ‖w‖⁴)` pointwise and
  `O(ε r + r³)` local Lipschitz bounds for the reduced polar normal-form remainder `E w` under
  standard Lean axioms.
-/

public section

open Filter Metric Set Topology

namespace Dynamics

section PolarParamDiff

private noncomputable def mkLinearEquivFromMaps
    {P P_inv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (hPPinv : ∀ p, P (P_inv p) = p) (hPinvP : ∀ p, P_inv (P p) = p) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toLinearMap := P.toLinearMap
  invFun := P_inv
  left_inv := hPinvP
  right_inv := hPPinv
  continuous_toFun := P.continuous
  continuous_invFun := P_inv.continuous

/-- Two-sided operator bounds `(1 / 2) * ‖v‖ ≤ ‖L v‖ ≤ (3 / 2) * ‖v‖` when
`‖L - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ 1 / 2`. -/
theorem clm_near_id_bounds {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (hL : ‖L - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ 1 / 2) (v : ℝ × ℝ) :
    (1 / 2 : ℝ) * ‖v‖ ≤ ‖L v‖ ∧ ‖L v‖ ≤ (3 / 2 : ℝ) * ‖v‖ := by
  have hdiff : ‖L v - v‖ ≤ (1 / 2 : ℝ) * ‖v‖ :=
    ((L - ContinuousLinearMap.id ℝ (ℝ × ℝ)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg v))
  have hup : ‖L v‖ ≤ (3 / 2 : ℝ) * ‖v‖ := by
    calc ‖L v‖ = ‖v + (L v - v)‖ := congrArg norm (by abel)
      _ ≤ ‖v‖ + ‖L v - v‖ := norm_add_le _ _
      _ ≤ (3 / 2 : ℝ) * ‖v‖ := by linarith
  have hlo : (1 / 2 : ℝ) * ‖v‖ ≤ ‖L v‖ := by
    have h1 : ‖v‖ ≤ ‖L v‖ + ‖L v - v‖ := by
      calc ‖v‖ = ‖L v - (L v - v)‖ := congrArg norm (by abel)
        _ ≤ ‖L v‖ + ‖L v - v‖ := norm_sub_le _ _
    linarith
  exact ⟨hlo, hup⟩

private lemma conj_ftilde_contDiffOn
    {F : ℝ → ℝ × ℝ → ℝ × ℝ} {r_μ r_x r₁ r_y : ℝ}
    {P P_inv : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (hr₁_lt : r₁ < r_μ) (hr_yx : (3 / 2 : ℝ) * r_y ≤ r_x / 2)
    (hF_smooth : ContDiffOn ℝ 5 (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2)
      (Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball ((0, 0) : ℝ × ℝ) r_x))
    {μ : ℝ} (hμ : μ ∈ Metric.closedBall (0 : ℝ) r₁)
    (hP_bd : ∀ v : ℝ × ℝ, ‖P μ v‖ ≤ (3 / 2 : ℝ) * ‖v‖) :
    ContDiffOn ℝ 5
      (fun z : ℂ ↦ Complex.equivRealProdCLM.symm
        (P_inv μ (F μ (P μ (Complex.equivRealProdCLM z)))))
      (Metric.ball (0 : ℂ) r_y) := by
  have hμ_ball : μ ∈ Metric.ball (0 : ℝ) r_μ := Metric.closedBall_subset_ball hr₁_lt hμ
  let ι := Complex.equivRealProdCLM
  let R : ℂ →L[ℝ] (ℝ × ℝ) := (P μ).comp (ι : ℂ →L[ℝ] ℝ × ℝ)
  let L : (ℝ × ℝ) →L[ℝ] ℂ := (ι.symm : (ℝ × ℝ) →L[ℝ] ℂ).comp (P_inv μ)
  have hmaps : Set.MapsTo (fun z : ℂ ↦ (μ, R z)) (Metric.ball (0 : ℂ) r_y)
      (Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball ((0, 0) : ℝ × ℝ) r_x) := by
    intro z hz
    have hzr : ‖z‖ < r_y := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hRz : ‖R z‖ < r_x := by
      calc ‖P μ (ι z)‖ ≤ (3 / 2 : ℝ) * ‖ι z‖ := hP_bd (ι z)
        _ ≤ (3 / 2 : ℝ) * ‖z‖ :=
            mul_le_mul_of_nonneg_left (norm_equivRealProdCLM_le z) (by norm_num)
        _ < (3 / 2 : ℝ) * r_y := mul_lt_mul_of_pos_left hzr (by norm_num)
        _ ≤ r_x / 2 := hr_yx
        _ < r_x := by linarith [norm_nonneg z]
    exact ⟨hμ_ball, by simpa [show ((0, 0) : ℝ × ℝ) = 0 from rfl, Metric.mem_ball,
      dist_zero_right] using hRz⟩
  have hinner : ContDiffOn ℝ 5 (fun z : ℂ ↦ F μ (R z)) (Metric.ball (0 : ℂ) r_y) :=
    hF_smooth.comp ((contDiff_const.prodMk R.contDiff).contDiffOn) hmaps
  exact L.contDiff.contDiffOn.comp hinner (Set.mapsTo_univ _ _)

private lemma conj_ftilde_d2_eq
    {F : ℝ × ℝ → ℝ × ℝ} {P P_inv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (hPPinv : ∀ p, P (P_inv p) = p) (hPinvP : ∀ p, P_inv (P p) = p) (y u v : ℂ) :
    let ι := Complex.equivRealProdCLM
    fderiv ℝ (fderiv ℝ (fun z : ℂ ↦ ι.symm (P_inv (F (P (ι z)))))) y u v =
      ι.symm (P_inv (fderiv ℝ (fderiv ℝ F) (P (ι y)) (P (ι u)) (P (ι v)))) := by
  dsimp only
  let ι := Complex.equivRealProdCLM
  let Pe := mkLinearEquivFromMaps hPPinv hPinvP
  let L : (ℝ × ℝ) ≃L[ℝ] ℂ := Pe.symm.trans ι.symm
  let R : ℂ ≃L[ℝ] (ℝ × ℝ) := ι.trans Pe
  have h1 : iteratedFDeriv ℝ 2 (fun z : ℂ ↦ ι.symm (P_inv (F (P (ι z))))) y ![u, v] =
      L (iteratedFDeriv ℝ 2 F (R y) ![R u, R v]) := by
    change iteratedFDeriv ℝ 2 ((⇑L) ∘ (F ∘ (⇑R))) y ![u, v] = _
    rw [ContinuousLinearEquiv.iteratedFDeriv_comp_left L,
      ContinuousLinearEquiv.iteratedFDeriv_comp_right R F y 2]
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have harg : (fun i : Fin 2 ↦ R (![u, v] i)) = ![R u, R v] := by
      funext i; fin_cases i <;> rfl
    change L ((iteratedFDeriv ℝ 2 F (R y)) (fun i ↦ R (![u, v] i))) =
      L ((iteratedFDeriv ℝ 2 F (R y)) ![R u, R v])
    rw [harg]
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply] at h1
  exact h1

private lemma conj_ftilde_fderiv_zero
    {F : ℝ → ℝ × ℝ → ℝ × ℝ} {r_μ r_x r₁ r_y : ℝ}
    {P P_inv : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {lam : ℝ → ℂ}
    (hr₁_lt : r₁ < r_μ) (hr_yx : (3 / 2 : ℝ) * r_y ≤ r_x / 2) (hr_y_pos : 0 < r_y)
    (hF_smooth : ContDiffOn ℝ 5 (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2)
      (Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball ((0, 0) : ℝ × ℝ) r_x))
    {μ : ℝ} (hμ : μ ∈ Metric.closedBall (0 : ℝ) r₁) (hP0 : P μ 0 = 0)
    (hlam : ∀ z : ℂ, Complex.equivRealProdCLM.symm
      (P_inv μ (fderiv ℝ (F μ) (0, 0) (P μ (Complex.equivRealProdCLM z)))) = lam μ * z) :
    fderiv ℝ (fun z : ℂ ↦ Complex.equivRealProdCLM.symm
        (P_inv μ (F μ (P μ (Complex.equivRealProdCLM z))))) 0 =
      ContinuousLinearMap.mul ℝ ℂ (lam μ) := by
  have hμ_ball : μ ∈ Metric.ball (0 : ℝ) r_μ := Metric.closedBall_subset_ball hr₁_lt hμ
  have hr_x_pos : 0 < r_x := by linarith
  have hF_diff : DifferentiableAt ℝ (F μ) (0, 0) :=
    ((hF_smooth.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      ⟨hμ_ball, Metric.mem_ball_self hr_x_pos⟩)).comp (0, 0)
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  let ι := Complex.equivRealProdCLM
  let R : ℂ →L[ℝ] (ℝ × ℝ) := (P μ).comp (ι : ℂ →L[ℝ] ℝ × ℝ)
  let L : (ℝ × ℝ) →L[ℝ] ℂ := (ι.symm : (ℝ × ℝ) →L[ℝ] ℂ).comp (P_inv μ)
  have hR0 : R 0 = (0, 0) := by change P μ (ι 0) = (0, 0); rw [map_zero, hP0]; rfl
  have hdiff_all : HasFDerivAt (fun z ↦ L (F μ (R z)))
      (L.comp ((fderiv ℝ (F μ) (0, 0)).comp R)) 0 :=
    L.hasFDerivAt.comp 0
      ((show HasFDerivAt (F μ) (fderiv ℝ (F μ) (0, 0)) (R 0) by
        rw [hR0]; exact hF_diff.hasFDerivAt).comp 0 R.hasFDerivAt)
  rw [show fderiv ℝ (fun z : ℂ ↦ Complex.equivRealProdCLM.symm
      (P_inv μ (F μ (P μ (Complex.equivRealProdCLM z))))) 0 =
    L.comp ((fderiv ℝ (F μ) (0, 0)).comp R) from hdiff_all.fderiv]
  ext z
  simp only [ContinuousLinearMap.comp_apply, L, R, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.mul_apply']
  exact hlam z

private lemma clm_bilin_norm_le {B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    {u v : ℝ × ℝ} {M ru rv : ℝ} (hB : ‖B‖ ≤ M) (hu : ‖u‖ ≤ ru) (hv : ‖v‖ ≤ rv) :
    ‖B u v‖ ≤ M * ru * rv := by
  have h1 : ‖B u‖ ≤ M * ru :=
    (B.le_opNorm u).trans (mul_le_mul hB hu (norm_nonneg u) ((norm_nonneg B).trans hB))
  exact ((B u).le_opNorm v).trans (mul_le_mul h1 hv (norm_nonneg v)
    (mul_nonneg ((norm_nonneg B).trans hB) ((norm_nonneg u).trans hu)))

/-- Uniform `O(|μ| s)` Lipschitz bound and `O(|μ| ‖z‖²)` perturbation estimate for the
parameter-dependent difference `g μ z = ftilde μ z - ftilde 0 z - (lam μ - μ₀) * z` of a `C^5`
planar family conjugated by parameter-dependent linear canonicalizers `P(μ)` and `P_inv(μ)`. -/
theorem planar_param_conjugacy_diff_bound
    {F : ℝ → ℝ × ℝ → ℝ × ℝ} {r_μ r_x r₁ r_y C_P C_lam : ℝ}
    {P P_inv : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {lam : ℝ → ℂ} {μ₀ : ℂ}
    (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < r_μ) (hr_y_pos : 0 < r_y)
    (hr_yx : (3 / 2 : ℝ) * r_y ≤ r_x / 2)
    (hCP : 0 ≤ C_P) (hCPr : C_P * r₁ ≤ 1 / 2)
    (hF_smooth : ContDiffOn ℝ 5 (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2)
      (Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball ((0, 0) : ℝ × ℝ) r_x))
    (hP : ∀ μ ∈ Metric.closedBall (0 : ℝ) r₁,
      P μ 0 = 0 ∧ P_inv μ 0 = 0 ∧
      (∀ p, P μ (P_inv μ p) = p) ∧ (∀ p, P_inv μ (P μ p) = p) ∧
      (∀ z : ℂ, Complex.equivRealProdCLM.symm
        (P_inv μ (fderiv ℝ (F μ) (0, 0) (P μ (Complex.equivRealProdCLM z)))) = lam μ * z) ∧
      ‖P μ - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ C_P * |μ| ∧
      ‖P_inv μ - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ C_P * |μ| ∧
      ‖lam μ - μ₀‖ ≤ C_lam * |μ|) :
    let ftilde : ℝ → ℂ → ℂ := fun μ z ↦
      Complex.equivRealProdCLM.symm (P_inv μ (F μ (P μ (Complex.equivRealProdCLM z))))
    let g : ℝ → ℂ → ℂ := fun μ z ↦ ftilde μ z - ftilde 0 z - (lam μ - μ₀) * z
    ∃ C_g ≥ (0 : ℝ), ∀ μ ∈ Metric.closedBall (0 : ℝ) r₁,
      ∀ s ∈ Set.Icc (0 : ℝ) (r_y / 2),
      ∀ z₁ ∈ Metric.closedBall (0 : ℂ) s, ∀ z₂ ∈ Metric.closedBall (0 : ℂ) s,
        ‖g μ z₁ - g μ z₂‖ ≤ C_g * |μ| * s * ‖z₁ - z₂‖ := by
  intro ftilde g
  let ι := Complex.equivRealProdCLM
  have hr_x_pos : 0 < r_x := by linarith
  have h0_mem : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) r₁ := Metric.mem_closedBall_self hr₁_pos.le
  have hP0_id : P 0 = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using (hP 0 h0_mem).2.2.2.2.2.1))
  have hPinv0_id : P_inv 0 = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using (hP 0 h0_mem).2.2.2.2.2.2.1))
  have hlam0 : lam 0 = μ₀ :=
    sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using (hP 0 h0_mem).2.2.2.2.2.2.2))
  have hP_half : ∀ μ ∈ Metric.closedBall (0 : ℝ) r₁,
      ‖P μ - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ 1 / 2 ∧
      ‖P_inv μ - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ 1 / 2 := fun μ hμ ↦ by
    have hμr : |μ| ≤ r₁ := by simpa [Metric.mem_closedBall, Real.dist_eq] using hμ
    exact ⟨(hP μ hμ).2.2.2.2.2.1.trans ((mul_le_mul_of_nonneg_left hμr hCP).trans hCPr),
      (hP μ hμ).2.2.2.2.2.2.1.trans ((mul_le_mul_of_nonneg_left hμr hCP).trans hCPr)⟩
  let DF : ℝ → (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun μ x ↦ fderiv ℝ (F μ) x
  let D2F : ℝ × (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    fun p ↦ fderiv ℝ (DF p.1) p.2
  have hD2F_smooth : ContDiffOn ℝ 3 D2F
      (Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball ((0, 0) : ℝ × ℝ) r_x) :=
    ContDiffOn.fderiv_right Metric.isOpen_ball
      (ContDiffOn.fderiv_right Metric.isOpen_ball hF_smooth)
  let K : Set (ℝ × (ℝ × ℝ)) :=
    Metric.closedBall (0 : ℝ) r₁ ×ˢ Metric.closedBall ((0, 0) : ℝ × ℝ) (r_x / 2)
  have hK_sub : K ⊆ Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball ((0, 0) : ℝ × ℝ) r_x :=
    Set.prod_mono (Metric.closedBall_subset_ball hr₁_lt)
      (Metric.closedBall_subset_ball (by linarith))
  have hU_open : IsOpen (Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball ((0, 0) : ℝ × ℝ) r_x) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  obtain ⟨A, hA_nn, hA_bd⟩ := hD2F_smooth.exists_nonneg_bound_iteratedFDeriv_of_isOpen hU_open
    ((isCompact_closedBall (0 : ℝ) r₁).prod (isCompact_closedBall _ _)) hK_sub
  have hD2F_norm : ∀ p ∈ K, ‖D2F p‖ ≤ A := fun p hp ↦ by
    simpa [norm_iteratedFDeriv_zero] using hA_bd 0 (by norm_num) p hp
  have hD2F_diff : ∀ p ∈ K, DifferentiableAt ℝ D2F p := fun p hp ↦
    (hD2F_smooth.contDiffAt (hU_open.mem_nhds (hK_sub hp))).differentiableAt (by norm_num)
  have hD2F_fderiv : ∀ p ∈ K, ‖fderiv ℝ D2F p‖ ≤ A := fun p hp ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ hA_nn fun v ↦ ?_
    have h1 := hA_bd 1 (by norm_num) p hp
    rw [show fderiv ℝ D2F p v = iteratedFDeriv ℝ 1 D2F p ![v] by
      rw [iteratedFDeriv_one_apply]; rfl]
    have hle := (iteratedFDeriv ℝ 1 D2F p).le_opNorm ![v]
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg v))
  have hD2F_lip : ∀ p₁ ∈ K, ∀ p₂ ∈ K, ‖D2F p₁ - D2F p₂‖ ≤ A * ‖p₁ - p₂‖ :=
    fun p₁ hp₁ p₂ hp₂ ↦
      ((convex_closedBall (0 : ℝ) r₁).prod
        (convex_closedBall _ _)).norm_image_sub_le_of_norm_fderiv_le
          hD2F_diff hD2F_fderiv hp₂ hp₁
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  let C_g : ℝ := (9 / 2 : ℝ) * A * C_P + (9 / 2 : ℝ) * A * (1 + C_P * r_y) + 5 * A * C_P
  refine ⟨C_g, by positivity, fun μ hμ s hs z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hμ_ball : μ ∈ Metric.ball (0 : ℝ) r_μ := Metric.closedBall_subset_ball hr₁_lt hμ
  have hP_bd : ∀ v : ℝ × ℝ, ‖P μ v‖ ≤ (3 / 2 : ℝ) * ‖v‖ :=
    fun v ↦ (clm_near_id_bounds (hP_half μ hμ).1 v).2
  have hP0_bd : ∀ v : ℝ × ℝ, ‖P 0 v‖ ≤ (3 / 2 : ℝ) * ‖v‖ :=
    fun v ↦ (clm_near_id_bounds (hP_half 0 h0_mem).1 v).2
  have hft_c5 : ContDiffOn ℝ 5 (ftilde μ) (Metric.ball (0 : ℂ) r_y) :=
    conj_ftilde_contDiffOn hr₁_lt hr_yx hF_smooth hμ hP_bd
  have hft0_c5 : ContDiffOn ℝ 5 (ftilde 0) (Metric.ball (0 : ℂ) r_y) :=
    conj_ftilde_contDiffOn hr₁_lt hr_yx hF_smooth h0_mem hP0_bd
  have hg_c5 : ContDiffOn ℝ 5 (g μ) (Metric.ball (0 : ℂ) r_y) :=
    (hft_c5.sub hft0_c5).sub
      ((ContinuousLinearMap.mul ℝ ℂ (lam μ - μ₀)).contDiff.of_le le_top).contDiffOn
  have hfd_ftμ0 : fderiv ℝ (ftilde μ) 0 = ContinuousLinearMap.mul ℝ ℂ (lam μ) :=
    conj_ftilde_fderiv_zero hr₁_lt hr_yx hr_y_pos hF_smooth hμ (hP μ hμ).1 (hP μ hμ).2.2.2.2.1
  have hfd_ft00 : fderiv ℝ (ftilde 0) 0 = ContinuousLinearMap.mul ℝ ℂ μ₀ := by
    rw [← hlam0]
    exact conj_ftilde_fderiv_zero hr₁_lt hr_yx hr_y_pos hF_smooth h0_mem
      (hP 0 h0_mem).1 (hP 0 h0_mem).2.2.2.2.1
  have hfd_lin : ∀ z : ℂ, fderiv ℝ (fun w : ℂ ↦ (lam μ - μ₀) * w) z =
      ContinuousLinearMap.mul ℝ ℂ (lam μ - μ₀) := fun _ ↦
    (ContinuousLinearMap.mul ℝ ℂ (lam μ - μ₀)).hasFDerivAt.fderiv
  have hdg0 : fderiv ℝ (g μ) 0 = 0 := by
    have h0_in : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r_y := Metric.mem_ball_self hr_y_pos
    have h1 :=
      (hft_c5.contDiffAt (Metric.isOpen_ball.mem_nhds h0_in)).differentiableAt (by norm_num)
    have h2 :=
      (hft0_c5.contDiffAt (Metric.isOpen_ball.mem_nhds h0_in)).differentiableAt (by norm_num)
    have hf1 : HasFDerivAt (ftilde μ) (ContinuousLinearMap.mul ℝ ℂ (lam μ)) 0 := by
      rw [← hfd_ftμ0]; exact h1.hasFDerivAt
    have hf2 : HasFDerivAt (ftilde 0) (ContinuousLinearMap.mul ℝ ℂ μ₀) 0 := by
      rw [← hfd_ft00]; exact h2.hasFDerivAt
    have hhas : HasFDerivAt (g μ)
        (ContinuousLinearMap.mul ℝ ℂ (lam μ) - ContinuousLinearMap.mul ℝ ℂ μ₀ -
          ContinuousLinearMap.mul ℝ ℂ (lam μ - μ₀)) 0 :=
      (hf1.sub hf2).sub (ContinuousLinearMap.mul ℝ ℂ (lam μ - μ₀)).hasFDerivAt
    rw [hhas.fderiv]
    ext z; simp only [sub_apply, ContinuousLinearMap.mul_apply', zero_apply]; ring
  have hd2g_bd : ∀ y ∈ Metric.closedBall (0 : ℂ) s,
      ‖fderiv ℝ (fderiv ℝ (g μ)) y‖ ≤ C_g * |μ| := by
    intro y hy
    have hy_ball : y ∈ Metric.ball (0 : ℂ) r_y :=
      Metric.closedBall_subset_ball (lt_of_le_of_lt hs.2 (by linarith)) hy
    have hd_sub : fderiv ℝ (g μ) =ᶠ[𝓝 y]
        (fun w ↦ (fderiv ℝ (ftilde μ) w - fderiv ℝ (ftilde 0) w) -
          fderiv ℝ (fun z : ℂ ↦ (lam μ - μ₀) * z) w) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy_ball] with w hw
      have d1 := (hft_c5.contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by norm_num)
      have d2 :=
        (hft0_c5.contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by norm_num)
      have hhas : HasFDerivAt (g μ)
          (fderiv ℝ (ftilde μ) w - fderiv ℝ (ftilde 0) w -
            ContinuousLinearMap.mul ℝ ℂ (lam μ - μ₀)) w :=
        (d1.hasFDerivAt.sub d2.hasFDerivAt).sub
          (ContinuousLinearMap.mul ℝ ℂ (lam μ - μ₀)).hasFDerivAt
      rw [hhas.fderiv, hfd_lin w]
    have hfd1 := ((hft_c5.contDiffAt (Metric.isOpen_ball.mem_nhds hy_ball)).fderiv_right
      (m := 4) (by norm_num)).differentiableAt (by norm_num)
    have hfd2 := ((hft0_c5.contDiffAt (Metric.isOpen_ball.mem_nhds hy_ball)).fderiv_right
      (m := 4) (by norm_num)).differentiableAt (by norm_num)
    have hfd3 : DifferentiableAt ℝ (fderiv ℝ (fun w : ℂ ↦ (lam μ - μ₀) * w)) y := by
      rw [show fderiv ℝ (fun w : ℂ ↦ (lam μ - μ₀) * w) =
        fun _ ↦ ContinuousLinearMap.mul ℝ ℂ (lam μ - μ₀) from funext hfd_lin]
      exact differentiableAt_const _
    have hd2_lin : fderiv ℝ (fderiv ℝ (fun z : ℂ ↦ (lam μ - μ₀) * z)) y = 0 := by
      rw [show fderiv ℝ (fun w : ℂ ↦ (lam μ - μ₀) * w) =
        fun _ ↦ ContinuousLinearMap.mul ℝ ℂ (lam μ - μ₀) from funext hfd_lin]
      exact fderiv_const_apply _
    have hd2_has : HasFDerivAt
        (fun w ↦ (fderiv ℝ (ftilde μ) w - fderiv ℝ (ftilde 0) w) -
          fderiv ℝ (fun z : ℂ ↦ (lam μ - μ₀) * z) w)
        (fderiv ℝ (fderiv ℝ (ftilde μ)) y - fderiv ℝ (fderiv ℝ (ftilde 0)) y -
          fderiv ℝ (fderiv ℝ (fun z : ℂ ↦ (lam μ - μ₀) * z)) y) y :=
      (hfd1.hasFDerivAt.sub hfd2.hasFDerivAt).sub hfd3.hasFDerivAt
    rw [hd_sub.fderiv_eq, hd2_has.fderiv, hd2_lin, sub_zero]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [sub_apply, sub_apply,
      show (fderiv ℝ (fderiv ℝ (ftilde μ)) y u) v =
        ι.symm (P_inv μ (D2F (μ, P μ (ι y)) (P μ (ι u)) (P μ (ι v)))) from
          conj_ftilde_d2_eq (hP μ hμ).2.2.1 (hP μ hμ).2.2.2.1 y u v,
      show (fderiv ℝ (fderiv ℝ (ftilde 0)) y u) v = ι.symm (D2F (0, ι y) (ι u) (ι v)) from
        (conj_ftilde_d2_eq (hP 0 h0_mem).2.2.1 (hP 0 h0_mem).2.2.2.1 y u v).trans
          (by simp only [hP0_id, hPinv0_id, ContinuousLinearMap.id_apply]; rfl)]
    have hy_norm : ‖y‖ ≤ r_y :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hy : ‖y‖ ≤ s).trans
        (hs.2.trans (by linarith))
    have hp1 : (μ, P μ (ι y)) ∈ K := ⟨hμ, by
      have hny : ‖P μ (ι y)‖ ≤ r_x / 2 := calc ‖P μ (ι y)‖
        _ ≤ (3 / 2 : ℝ) * ‖ι y‖ := hP_bd (ι y)
        _ ≤ (3 / 2 : ℝ) * ‖y‖ :=
            mul_le_mul_of_nonneg_left (norm_equivRealProdCLM_le y) (by norm_num)
        _ ≤ (3 / 2 : ℝ) * r_y := mul_le_mul_of_nonneg_left hy_norm (by norm_num)
        _ ≤ r_x / 2 := hr_yx
      simpa [show ((0, 0) : ℝ × ℝ) = 0 from rfl, Metric.mem_closedBall, dist_zero_right] using hny⟩
    have hp2 : ((0 : ℝ), ι y) ∈ K := ⟨h0_mem, by
      rw [show ((0, 0) : ℝ × ℝ) = 0 from rfl, Metric.mem_closedBall, dist_zero_right]
      exact (norm_equivRealProdCLM_le y).trans (hy_norm.trans (by linarith))⟩
    have hPinv_diff : ‖P_inv μ - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ C_P * |μ| :=
      (hP μ hμ).2.2.2.2.2.2.1
    have hP_diff : ‖P μ - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ C_P * |μ| :=
      (hP μ hμ).2.2.2.2.2.1
    have hP_w : ∀ w, ‖P μ (ι w)‖ ≤ (3 / 2 : ℝ) * ‖w‖ := fun w ↦
      (hP_bd (ι w)).trans (mul_le_mul_of_nonneg_left (norm_equivRealProdCLM_le w) (by norm_num))
    have hP_diff_w : ∀ w, ‖P μ (ι w) - ι w‖ ≤ C_P * |μ| * ‖w‖ := fun w ↦
      ((P μ - ContinuousLinearMap.id ℝ (ℝ × ℝ)).le_opNorm (ι w)).trans
        (mul_le_mul hP_diff (norm_equivRealProdCLM_le w) (norm_nonneg _) (by positivity))
    have hpt_dist : ‖((μ, P μ (ι y)) : ℝ × (ℝ × ℝ)) - (0, ι y)‖ ≤ (1 + C_P * r_y) * |μ| := by
      rw [Prod.norm_def]
      refine max_le (by simpa [Real.norm_eq_abs] using
        le_mul_of_one_le_left (abs_nonneg μ) (by linarith [mul_nonneg hCP hr_y_pos.le])) ?_
      exact ((hP_diff_w y).trans (mul_le_mul_of_nonneg_left hy_norm (by positivity))).trans
        (by nlinarith [abs_nonneg μ])
    let d_all := D2F (μ, P μ (ι y)) (P μ (ι u)) (P μ (ι v))
    let t₁ := P_inv μ d_all - d_all
    let t₂ := (D2F (μ, P μ (ι y)) - D2F (0, ι y)) (P μ (ι u)) (P μ (ι v))
    let t₃ := D2F (0, ι y) (P μ (ι u) - ι u) (P μ (ι v))
    let t₄ := D2F (0, ι y) (ι u) (P μ (ι v) - ι v)
    have hsplit : P_inv μ d_all - D2F (0, ι y) (ι u) (ι v) = t₁ + t₂ + t₃ + t₄ := by
      dsimp only [t₁, t₂, t₃, t₄, d_all]; simp only [sub_apply, map_sub]; abel
    rw [← map_sub, hsplit]
    have ht1 : ‖t₁‖ ≤ (9 / 4 : ℝ) * A * C_P * |μ| * ‖u‖ * ‖v‖ := by
      have hd_bd : ‖d_all‖ ≤ A * ((3 / 2 : ℝ) * ‖u‖) * ((3 / 2 : ℝ) * ‖v‖) := by
        simpa [d_all] using clm_bilin_norm_le (hD2F_norm _ hp1) (hP_w u) (hP_w v)
      calc ‖(P_inv μ - ContinuousLinearMap.id ℝ (ℝ × ℝ)) d_all‖
          ≤ ‖P_inv μ - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ * ‖d_all‖ :=
            (P_inv μ - ContinuousLinearMap.id ℝ (ℝ × ℝ)).le_opNorm d_all
        _ ≤ (C_P * |μ|) * (A * ((3 / 2 : ℝ) * ‖u‖) * ((3 / 2 : ℝ) * ‖v‖)) :=
            mul_le_mul hPinv_diff hd_bd (norm_nonneg _) (by positivity)
        _ = (9 / 4 : ℝ) * A * C_P * |μ| * ‖u‖ * ‖v‖ := by ring
    have ht2 : ‖t₂‖ ≤ (9 / 4 : ℝ) * A * (1 + C_P * r_y) * |μ| * ‖u‖ * ‖v‖ :=
      (clm_bilin_norm_le ((hD2F_lip _ hp1 _ hp2).trans
        (mul_le_mul_of_nonneg_left hpt_dist hA_nn)) (hP_w u) (hP_w v)).trans_eq (by ring)
    have ht3 : ‖t₃‖ ≤ (3 / 2 : ℝ) * A * C_P * |μ| * ‖u‖ * ‖v‖ :=
      (clm_bilin_norm_le (hD2F_norm _ hp2) (hP_diff_w u) (hP_w v)).trans_eq (by ring)
    have ht4 : ‖t₄‖ ≤ A * C_P * |μ| * ‖u‖ * ‖v‖ :=
      (clm_bilin_norm_le (hD2F_norm _ hp2) (norm_equivRealProdCLM_le u)
        (hP_diff_w v)).trans_eq (by ring)
    have s12 := (norm_add_le t₁ t₂).trans (add_le_add ht1 ht2)
    have s123 := (norm_add_le (t₁ + t₂) t₃).trans (add_le_add s12 ht3)
    have hsum := ((norm_add_le (t₁ + t₂ + t₃) t₄).trans (add_le_add s123 ht4)).trans_eq (by ring :
      (9 / 4 : ℝ) * A * C_P * |μ| * ‖u‖ * ‖v‖ +
        (9 / 4 : ℝ) * A * (1 + C_P * r_y) * |μ| * ‖u‖ * ‖v‖ +
        (3 / 2 : ℝ) * A * C_P * |μ| * ‖u‖ * ‖v‖ + A * C_P * |μ| * ‖u‖ * ‖v‖ =
      ((9 / 4 : ℝ) * A * C_P + (9 / 4 : ℝ) * A * (1 + C_P * r_y) +
        (5 / 2 : ℝ) * A * C_P) * |μ| * ‖u‖ * ‖v‖)
    exact ((norm_equivRealProdCLM_symm_le _).trans
      (mul_le_mul_of_nonneg_right hsqrt2 (norm_nonneg _))).trans
      ((mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq (by dsimp [C_g]; ring))
  have hdiff_fd : ∀ y ∈ Metric.ball (0 : ℂ) r_y, DifferentiableAt ℝ (fderiv ℝ (g μ)) y :=
    fun y hy ↦ ((hg_c5.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).fderiv_right
      (m := 4) (by norm_num)).differentiableAt (by norm_num)
  have hfd_bd : ∀ y ∈ Metric.closedBall (0 : ℂ) s, ‖fderiv ℝ (g μ) y‖ ≤ C_g * |μ| * s :=
    mvt_step_zero hs.1 (lt_of_le_of_lt hs.2 (by linarith)) hdiff_fd hdg0 hd2g_bd
  have hdiff_g : ∀ y ∈ Metric.closedBall (0 : ℂ) s, DifferentiableAt ℝ (g μ) y := fun y hy ↦
    (hg_c5.contDiffAt (Metric.isOpen_ball.mem_nhds
      (Metric.closedBall_subset_ball (lt_of_le_of_lt hs.2 (by linarith)) hy))).differentiableAt
      (by norm_num)
  exact ((convex_closedBall (0 : ℂ) s).norm_image_sub_le_of_norm_fderiv_le
    hdiff_g hfd_bd hz₂ hz₁).trans_eq (by ring)

private lemma deg3_res_lip {d₁ w₁ w₂ : ℂ} {r : ℝ} (hw₁ : ‖w₁‖ ≤ r) (hw₂ : ‖w₂‖ ≤ r) :
    ‖d₁ * ((‖w₁‖ ^ 2 : ℝ) : ℂ) * w₁ - d₁ * ((‖w₂‖ ^ 2 : ℝ) : ℂ) * w₂‖ ≤
      3 * ‖d₁‖ * r ^ 2 * ‖w₁ - w₂‖ := by
  have hw_sq : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) * w = w ^ 2 * starRingEnd ℂ w := fun w ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; ring
  have h1 : d₁ * ((‖w₁‖ ^ 2 : ℝ) : ℂ) * w₁ - d₁ * ((‖w₂‖ ^ 2 : ℝ) : ℂ) * w₂ =
      d₁ * ((w₁ - w₂) * w₁ * starRingEnd ℂ w₁ + w₂ * (w₁ - w₂) * starRingEnd ℂ w₁ +
        w₂ ^ 2 * starRingEnd ℂ (w₁ - w₂)) := by
    rw [mul_assoc d₁ _ w₁, hw_sq w₁, mul_assoc d₁ _ w₂, hw_sq w₂, map_sub]; ring
  rw [h1, norm_mul]
  have hr0 : 0 ≤ r := (norm_nonneg w₁).trans hw₁
  have ha : ‖(w₁ - w₂) * w₁ * starRingEnd ℂ w₁‖ ≤ r ^ 2 * ‖w₁ - w₂‖ := by
    rw [norm_mul, norm_mul, Complex.norm_conj]
    calc ‖w₁ - w₂‖ * ‖w₁‖ * ‖w₁‖ ≤ ‖w₁ - w₂‖ * r * r :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw₁ (norm_nonneg _)) hw₁ (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) hr0)
      _ = r ^ 2 * ‖w₁ - w₂‖ := by ring
  have hb : ‖w₂ * (w₁ - w₂) * starRingEnd ℂ w₁‖ ≤ r ^ 2 * ‖w₁ - w₂‖ := by
    rw [norm_mul, norm_mul, Complex.norm_conj]
    calc ‖w₂‖ * ‖w₁ - w₂‖ * ‖w₁‖ ≤ r * ‖w₁ - w₂‖ * r :=
          mul_le_mul (mul_le_mul_of_nonneg_right hw₂ (norm_nonneg _)) hw₁ (norm_nonneg _)
            (mul_nonneg hr0 (norm_nonneg _))
      _ = r ^ 2 * ‖w₁ - w₂‖ := by ring
  have hc : ‖w₂ ^ 2 * starRingEnd ℂ (w₁ - w₂)‖ ≤ r ^ 2 * ‖w₁ - w₂‖ := by
    rw [norm_mul, norm_pow, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw₂ 2) (norm_nonneg _)
  have s12 := (norm_add_le _ _).trans (add_le_add ha hb)
  have hsum : ‖(w₁ - w₂) * w₁ * starRingEnd ℂ w₁ + w₂ * (w₁ - w₂) * starRingEnd ℂ w₁ +
      w₂ ^ 2 * starRingEnd ℂ (w₁ - w₂)‖ ≤ 3 * r ^ 2 * ‖w₁ - w₂‖ :=
    ((norm_add_le _ _).trans (add_le_add s12 hc)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hsum (norm_nonneg d₁)).trans_eq (by ring)

/-- Quantitative `O(ε ‖w‖² + ‖w‖⁴)` pointwise and `O(ε r + r³)` local Lipschitz bounds for
the reduced cubic polar normal-form remainder `E w = ψ (ftildeμ (Φ w)) - (lamμ w + d₁ ‖w‖² w)`
over `closedBall 0 R₀`. -/
theorem polar_normal_form_rem_bound
    (μ₀ g20 g11 g02 g30 g21 g12 g03 h20 h11 h02 h30 h12 h03 d₁ : ℂ)
    {r_y R_Φ R₀ C_rem C_lam C_μ C_g C_ft M4 : ℝ}
    (hnorm_μ0 : ‖μ₀‖ = 1) (hR_Φ : 0 < R_Φ) (hR_Φ1 : R_Φ ≤ 1) (hR₀ : 0 < R₀)
    (hR₀1 : R₀ ≤ 1) (hRy : (5 / 4 : ℝ) * R₀ ≤ r_y / 2)
    (hC_lam : 0 ≤ C_lam) (hC_μ : 0 < C_μ)
    (hC_g : 0 ≤ C_g) (hC_ft : 0 < C_ft) (hM4 : 0 ≤ M4)
    (hH_contr : 3 * (‖h20‖ + ‖h11‖ + ‖h02‖) * R_Φ +
      6 * (‖h30‖ + ‖h12‖ + ‖h03‖) * R_Φ ^ 2 ≤ 1 / 4)
    (hCρ_le : max ((5 / 3 : ℝ) * C_ft) (3 / 2) * R₀ ≤ R_Φ)
    (hft_RΦ : C_ft * (5 / 4 : ℝ) * R₀ ≤ R_Φ / 2)
    (hdR : ‖d₁‖ * R₀ ^ 2 ≤ 1 / 4) (h3dR : 3 * ‖d₁‖ * R₀ ^ 2 ≤ 1)
    {Φ ψ ftilde0 R4 rem₀ : ℂ → ℂ}
    (hΦ_def : ∀ w, Φ w = w + polyH23 h20 h11 h02 h30 h12 h03 w)
    (hΦ_bilip : ∀ w₁ ∈ Metric.closedBall (0 : ℂ) R_Φ, ∀ w₂ ∈ Metric.closedBall (0 : ℂ) R_Φ,
      (3 / 4 : ℝ) * ‖w₁ - w₂‖ ≤ ‖Φ w₁ - Φ w₂‖ ∧ ‖Φ w₁ - Φ w₂‖ ≤ (5 / 4 : ℝ) * ‖w₁ - w₂‖)
    (hψ_mem : ∀ y ∈ Metric.closedBall (0 : ℂ) (R_Φ / 2), ψ y ∈ Metric.closedBall (0 : ℂ) R_Φ)
    (hψ_right : ∀ y ∈ Metric.closedBall (0 : ℂ) (R_Φ / 2), Φ (ψ y) = y)
    (hψ0 : ψ 0 = 0)
    (hR4_eq : ∀ z, R4 z =
      ftilde0 z - (μ₀ * z + deg2Poly g20 g11 g02 z + deg3Poly g30 g21 g12 g03 z))
    (hR4_lip : ∀ s ∈ Set.Icc (0 : ℝ) (r_y / 2), ∀ z₁ ∈ Metric.closedBall (0 : ℂ) s,
      ∀ z₂ ∈ Metric.closedBall (0 : ℂ) s, ‖R4 z₁ - R4 z₂‖ ≤ M4 * s ^ 3 * ‖z₁ - z₂‖)
    (hrem0_eq : ∀ w, rem₀ w =
      (μ₀ * Φ w + deg2Poly g20 g11 g02 (Φ w) + deg3Poly g30 g21 g12 g03 (Φ w)) -
        Φ (μ₀ * w + d₁ * ((‖w‖ ^ 2 : ℝ) : ℂ) * w))
    (hrem0_lip : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ w₁ ∈ Metric.closedBall (0 : ℂ) r,
      ∀ w₂ ∈ Metric.closedBall (0 : ℂ) r, ‖rem₀ w₁ - rem₀ w₂‖ ≤ C_rem * r ^ 3 * ‖w₁ - w₂‖) :
    ∃ M ≥ (0 : ℝ),
      ∀ (ftildeμ : ℂ → ℂ) (lamμ : ℂ) (ε μ_val : ℝ),
        0 < ε → |μ_val| ≤ C_μ * ε → ‖lamμ - μ₀‖ ≤ C_lam * |μ_val| → ‖lamμ‖ ≤ 5 / 4 →
        ftildeμ 0 = 0 →
        (∀ z ∈ Metric.closedBall (0 : ℂ) (r_y / 2), ‖ftildeμ z‖ ≤ C_ft * ‖z‖) →
        (∀ s ∈ Set.Icc (0 : ℝ) (r_y / 2), ∀ z₁ ∈ Metric.closedBall (0 : ℂ) s,
          ∀ z₂ ∈ Metric.closedBall (0 : ℂ) s,
            ‖(ftildeμ z₁ - ftilde0 z₁ - (lamμ - μ₀) * z₁) -
              (ftildeμ z₂ - ftilde0 z₂ - (lamμ - μ₀) * z₂)‖ ≤ C_g * |μ_val| * s * ‖z₁ - z₂‖) →
        (∀ w ∈ Metric.closedBall (0 : ℂ) R₀,
          let T := fun w ↦ ψ (ftildeμ (Φ w))
          let E := fun w ↦ T w - (lamμ * w + d₁ * ((‖w‖ ^ 2 : ℝ) : ℂ) * w)
          ‖E w‖ ≤ M * (ε * ‖w‖ ^ 2 + ‖w‖ ^ 4)) ∧
        (∀ r ∈ Set.Icc (0 : ℝ) R₀, ∀ w₁ ∈ Metric.closedBall (0 : ℂ) r,
          ∀ w₂ ∈ Metric.closedBall (0 : ℂ) r,
            let T := fun w ↦ ψ (ftildeμ (Φ w))
            let E := fun w ↦ T w - (lamμ * w + d₁ * ((‖w‖ ^ 2 : ℝ) : ℂ) * w)
            ‖E w₁ - E w₂‖ ≤ M * (ε * r + r ^ 3) * ‖w₁ - w₂‖) := by
  let cH₂ := ‖h20‖ + ‖h11‖ + ‖h02‖
  let cH₃ := ‖h30‖ + ‖h12‖ + ‖h03‖
  let M_ε := (25 / 16 : ℝ) * C_g * C_μ + C_lam * C_μ * (3 * cH₂ + 6 * cH₃) +
    C_lam * C_μ * (7 * cH₂ + 25 * cH₃)
  let M_r := (625 / 256 : ℝ) * M4 + C_rem
  let M_pt := (4 / 3 : ℝ) * max M_ε M_r
  let M := (4 / 3 : ℝ) * (max M_ε M_r + 6 * M_pt * (cH₂ + 3 * cH₃))
  have hcH₂_nn : 0 ≤ cH₂ := by positivity
  have hcH₃_nn : 0 ≤ cH₃ := by positivity
  have hMpt_nn : 0 ≤ M_pt := by positivity
  refine ⟨M, by positivity, fun ftildeμ lamμ ε μ_val hε hμε hlam_diff hlam_bd hft0 hft_bd
      hg_lip ↦ ?_⟩
  let H := polyH23 h20 h11 h02 h30 h12 h03
  let Lμ : ℂ → ℂ := fun w ↦ lamμ * w + d₁ * ((‖w‖ ^ 2 : ℝ) : ℂ) * w
  let L0 : ℂ → ℂ := fun w ↦ μ₀ * w + d₁ * ((‖w‖ ^ 2 : ℝ) : ℂ) * w
  let g : ℂ → ℂ := fun z ↦ ftildeμ z - ftilde0 z - (lamμ - μ₀) * z
  let T : ℂ → ℂ := fun w ↦ ψ (ftildeμ (Φ w))
  let E : ℂ → ℂ := fun w ↦ T w - Lμ w
  let C_ρ := max ((5 / 3 : ℝ) * C_ft) (3 / 2)
  have hCρ_pos : 0 < C_ρ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hR₀_RΦ : R₀ ≤ R_Φ := by
    have : (3 / 2 : ℝ) * R₀ ≤ C_ρ * R₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hR₀.le
    linarith [hCρ_le]
  have hΦ0 : Φ 0 = 0 := by simp [hΦ_def]
  have hL_bd : ∀ c : ℂ, ‖c‖ ≤ 5 / 4 → ∀ w ∈ Metric.closedBall (0 : ℂ) R₀,
      ‖c * w + d₁ * ((‖w‖ ^ 2 : ℝ) : ℂ) * w‖ ≤ (3 / 2 : ℝ) * ‖w‖ := by
    intro c hc w hw
    have hwR : ‖w‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have h1 : ‖c * w‖ ≤ (5 / 4 : ℝ) * ‖w‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hc (norm_nonneg w)
    have h2 : ‖d₁ * ((‖w‖ ^ 2 : ℝ) : ℂ) * w‖ ≤ (1 / 4 : ℝ) * ‖w‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwR 2)
          (norm_nonneg _)).trans hdR) (norm_nonneg w)
    exact (norm_add_le _ _).trans (by linarith)
  have hLμ_bd : ∀ w ∈ Metric.closedBall (0 : ℂ) R₀, ‖Lμ w‖ ≤ (3 / 2 : ℝ) * ‖w‖ :=
    hL_bd lamμ hlam_bd
  have hL0_bd : ∀ w ∈ Metric.closedBall (0 : ℂ) R₀, ‖L0 w‖ ≤ (3 / 2 : ℝ) * ‖w‖ :=
    hL_bd μ₀ (by linarith [hnorm_μ0])
  have hLμ_mem : ∀ w ∈ Metric.closedBall (0 : ℂ) R₀, Lμ w ∈ Metric.closedBall (0 : ℂ) R_Φ := by
    intro w hw
    have hwR : ‖w‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    simpa [Metric.mem_closedBall, dist_zero_right] using
      (hLμ_bd w hw).trans ((mul_le_mul_of_nonneg_left hwR (by norm_num)).trans
        ((mul_le_mul_of_nonneg_right (le_max_right _ _) hR₀.le).trans hCρ_le))
  have hΦ_lip_zero : ∀ w ∈ Metric.closedBall (0 : ℂ) R₀, ‖Φ w‖ ≤ (5 / 4 : ℝ) * ‖w‖ := fun w hw ↦ by
    have h := (hΦ_bilip w (Metric.closedBall_subset_closedBall hR₀_RΦ hw)
      0 (Metric.mem_closedBall_self hR_Φ.le)).2
    simpa [hΦ0, sub_zero] using h
  have hΦ_ry : ∀ w ∈ Metric.closedBall (0 : ℂ) R₀, Φ w ∈ Metric.closedBall (0 : ℂ) (r_y / 2) :=
    fun w hw ↦ by
      have hwR : ‖w‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      simpa [Metric.mem_closedBall, dist_zero_right] using
        (hΦ_lip_zero w hw).trans ((mul_le_mul_of_nonneg_left hwR (by norm_num)).trans hRy)
  have hftΦ_mem : ∀ w ∈ Metric.closedBall (0 : ℂ) R₀,
      ftildeμ (Φ w) ∈ Metric.closedBall (0 : ℂ) (R_Φ / 2) := fun w hw ↦ by
    have hwR : ‖w‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have h1 : ‖ftildeμ (Φ w)‖ ≤ R_Φ / 2 :=
      (hft_bd (Φ w) (hΦ_ry w hw)).trans
        ((mul_le_mul_of_nonneg_left (hΦ_lip_zero w hw) hC_ft.le).trans
          (by
            calc C_ft * ((5 / 4 : ℝ) * ‖w‖) ≤ C_ft * ((5 / 4 : ℝ) * R₀) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwR (by norm_num)) hC_ft.le
              _ ≤ R_Φ / 2 := by rw [← mul_assoc]; exact hft_RΦ))
    simpa [Metric.mem_closedBall, dist_zero_right] using h1
  have hT_mem : ∀ w ∈ Metric.closedBall (0 : ℂ) R₀, T w ∈ Metric.closedBall (0 : ℂ) R_Φ :=
    fun w hw ↦ hψ_mem (ftildeμ (Φ w)) (hftΦ_mem w hw)
  have hT_bd : ∀ w ∈ Metric.closedBall (0 : ℂ) R₀, ‖T w‖ ≤ C_ρ * ‖w‖ := fun w hw ↦ by
    have hbil := (hΦ_bilip (T w) (hT_mem w hw) 0 (Metric.mem_closedBall_self hR_Φ.le)).1
    rw [hΦ0, sub_zero, sub_zero, hψ_right _ (hftΦ_mem w hw)] at hbil
    have h1 : (3 / 4 : ℝ) * ‖T w‖ ≤ C_ft * ((5 / 4 : ℝ) * ‖w‖) :=
      hbil.trans ((hft_bd (Φ w) (hΦ_ry w hw)).trans
        (mul_le_mul_of_nonneg_left (hΦ_lip_zero w hw) hC_ft.le))
    exact (by linarith : ‖T w‖ ≤ (5 / 3 : ℝ) * C_ft * ‖w‖).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg w))
  have hΦ_diff_eq : ∀ w ∈ Metric.closedBall (0 : ℂ) R₀,
      Φ (T w) - Φ (Lμ w) =
        g (Φ w) + (lamμ - μ₀) * H w + R4 (Φ w) + rem₀ w - (H (Lμ w) - H (L0 w)) := by
    intro w hw
    rw [hψ_right (ftildeμ (Φ w)) (hftΦ_mem w hw), hΦ_def (Lμ w), hR4_eq (Φ w),
      hrem0_eq w, hΦ_def (L0 w)]
    simp only [g, H, Lμ, L0]; rw [hΦ_def w]; ring
  have hΦ_diff_lip : ∀ r ∈ Set.Icc (0 : ℝ) R₀, ∀ w₁ ∈ Metric.closedBall (0 : ℂ) r,
      ∀ w₂ ∈ Metric.closedBall (0 : ℂ) r,
        ‖(Φ (T w₁) - Φ (Lμ w₁)) - (Φ (T w₂) - Φ (Lμ w₂))‖ ≤
          (M_ε * ε * r + M_r * r ^ 3) * ‖w₁ - w₂‖ := by
    intro r hr w₁ hw₁ w₂ hw₂
    have hr0 : 0 ≤ r := hr.1
    have hrR : r ≤ R₀ := hr.2
    have hr1 : r ≤ 1 := hrR.trans hR₀1
    have hr21 : r ^ 2 ≤ r := by simpa [sq] using mul_le_of_le_one_right hr0 hr1
    have hw₁_R₀ := Metric.closedBall_subset_closedBall hrR hw₁
    have hw₂_R₀ := Metric.closedBall_subset_closedBall hrR hw₂
    have hn₁ : ‖w₁‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hw₁
    have hn₂ : ‖w₂‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hw₂
    have hΦ_lip12 : ‖Φ w₁ - Φ w₂‖ ≤ (5 / 4 : ℝ) * ‖w₁ - w₂‖ :=
      (hΦ_bilip w₁ (Metric.closedBall_subset_closedBall hR₀_RΦ hw₁_R₀)
        w₂ (Metric.closedBall_subset_closedBall hR₀_RΦ hw₂_R₀)).2
    let s : ℝ := (5 / 4 : ℝ) * r
    have hs_mem : s ∈ Set.Icc (0 : ℝ) (r_y / 2) :=
      ⟨by positivity, by dsimp [s]; linarith [hrR, hRy]⟩
    have hΦ_s : ∀ w ∈ Metric.closedBall (0 : ℂ) R₀, ‖w‖ ≤ r → Φ w ∈ Metric.closedBall (0 : ℂ) s :=
      fun w hw hn ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using
          (hΦ_lip_zero w hw).trans (mul_le_mul_of_nonneg_left hn (by norm_num))
    have hlam_ε : ‖lamμ - μ₀‖ ≤ C_lam * C_μ * ε :=
      hlam_diff.trans ((mul_le_mul_of_nonneg_left hμε hC_lam).trans_eq (by ring))
    have ht1 : ‖g (Φ w₁) - g (Φ w₂)‖ ≤ (25 / 16 : ℝ) * C_g * C_μ * ε * r * ‖w₁ - w₂‖ :=
      (hg_lip s hs_mem (Φ w₁) (hΦ_s w₁ hw₁_R₀ hn₁) (Φ w₂) (hΦ_s w₂ hw₂_R₀ hn₂)).trans
        ((mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμε hC_g) (by positivity))
          hΦ_lip12 (norm_nonneg _) (by positivity)).trans_eq (by dsimp [s]; ring))
    have ht2 : ‖(lamμ - μ₀) * H w₁ - (lamμ - μ₀) * H w₂‖ ≤
        C_lam * C_μ * (3 * cH₂ + 6 * cH₃) * ε * r * ‖w₁ - w₂‖ := by
      rw [← mul_sub, norm_mul]
      have h36 : 3 * cH₂ * r + 6 * cH₃ * r ^ 2 ≤ (3 * cH₂ + 6 * cH₃) * r := by
        linarith [mul_le_mul_of_nonneg_left hr21 (show 0 ≤ 6 * cH₃ by positivity)]
      exact (mul_le_mul hlam_ε ((polyH23_lip h20 h11 h02 h30 h12 h03 hn₁ hn₂).trans
        (mul_le_mul_of_nonneg_right h36 (norm_nonneg _))) (norm_nonneg _) (by positivity)).trans_eq
        (by ring)
    have ht3 : ‖R4 (Φ w₁) - R4 (Φ w₂)‖ ≤ (625 / 256 : ℝ) * M4 * r ^ 3 * ‖w₁ - w₂‖ :=
      (hR4_lip s hs_mem (Φ w₁) (hΦ_s w₁ hw₁_R₀ hn₁) (Φ w₂) (hΦ_s w₂ hw₂_R₀ hn₂)).trans
        ((mul_le_mul_of_nonneg_left hΦ_lip12 (by positivity)).trans_eq (by dsimp [s]; ring))
    have ht4 : ‖rem₀ w₁ - rem₀ w₂‖ ≤ C_rem * r ^ 3 * ‖w₁ - w₂‖ :=
      hrem0_lip r ⟨hr0, hr1⟩ w₁ hw₁ w₂ hw₂
    have ht5 : ‖(H (Lμ w₁) - H (L0 w₁)) - (H (Lμ w₂) - H (L0 w₂))‖ ≤
        C_lam * C_μ * (7 * cH₂ + 25 * cH₃) * ε * r * ‖w₁ - w₂‖ := by
      let ρ_L : ℝ := (3 / 2 : ℝ) * r
      have hfp := polyH23_fourPoint h20 h11 h02 h30 h12 h03
        ((hLμ_bd w₁ hw₁_R₀).trans (mul_le_mul_of_nonneg_left hn₁ (by norm_num)))
        ((hLμ_bd w₂ hw₂_R₀).trans (mul_le_mul_of_nonneg_left hn₂ (by norm_num)))
        ((hL0_bd w₁ hw₁_R₀).trans (mul_le_mul_of_nonneg_left hn₁ (by norm_num)))
        ((hL0_bd w₂ hw₂_R₀).trans (mul_le_mul_of_nonneg_left hn₂ (by norm_num)))
      have hd12_bd : ‖(Lμ w₁ - L0 w₁) - (Lμ w₂ - L0 w₂)‖ ≤ C_lam * C_μ * ε * ‖w₁ - w₂‖ := by
        rw [show (Lμ w₁ - L0 w₁) - (Lμ w₂ - L0 w₂) = (lamμ - μ₀) * (w₁ - w₂) by
          simp only [Lμ, L0]; ring, norm_mul]
        exact mul_le_mul_of_nonneg_right hlam_ε (norm_nonneg _)
      have hd_each : ∀ w, ‖w‖ ≤ r → ‖Lμ w - L0 w‖ ≤ C_lam * C_μ * ε * r := fun w hw ↦ by
        rw [show Lμ w - L0 w = (lamμ - μ₀) * w by simp only [Lμ, L0]; ring, norm_mul]
        exact mul_le_mul hlam_ε hw (norm_nonneg w) (by positivity)
      have hL0_lip : ‖L0 w₁ - L0 w₂‖ ≤ 2 * ‖w₁ - w₂‖ := by
        rw [show L0 w₁ - L0 w₂ = μ₀ * (w₁ - w₂) +
          (d₁ * ((‖w₁‖ ^ 2 : ℝ) : ℂ) * w₁ - d₁ * ((‖w₂‖ ^ 2 : ℝ) : ℂ) * w₂) by simp only [L0]; ring]
        have hm0 : ‖μ₀ * (w₁ - w₂)‖ = ‖w₁ - w₂‖ := by rw [norm_mul, hnorm_μ0, one_mul]
        have h3d : 3 * ‖d₁‖ * r ^ 2 ≤ 1 :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrR 2) (by positivity)).trans h3dR
        exact (norm_add_le _ _).trans (by
          linarith [(deg3_res_lip hn₁ hn₂).trans (mul_le_mul_of_nonneg_right h3d (norm_nonneg _))])
      have hc1 : 2 * cH₂ * ρ_L + 3 * cH₃ * ρ_L ^ 2 ≤ (3 * cH₂ + 7 * cH₃) * r := by
        have h27 : (27 / 4 : ℝ) * cH₃ * r ^ 2 ≤ 7 * cH₃ * r :=
          (mul_le_mul_of_nonneg_left hr21 (by positivity)).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) hcH₃_nn) hr0)
        dsimp [ρ_L]; linarith
      have hc2 : (cH₂ + 3 * cH₃ * ρ_L) * (‖Lμ w₁ - L0 w₁‖ + ‖Lμ w₂ - L0 w₂‖) * ‖L0 w₁ - L0 w₂‖ ≤
          (4 * cH₂ + 18 * cH₃) * (C_lam * C_μ * ε * r) * ‖w₁ - w₂‖ := by
        have hρL : ρ_L ≤ 3 / 2 := by dsimp [ρ_L]; linarith
        have hb_ch : cH₂ + 3 * cH₃ * ρ_L ≤ cH₂ + (9 / 2 : ℝ) * cH₃ := by
          linarith [(mul_le_mul_of_nonneg_left hρL (by positivity)).trans_eq (by ring :
            3 * cH₃ * (3 / 2 : ℝ) = (9 / 2 : ℝ) * cH₃)]
        have hb_sum : ‖Lμ w₁ - L0 w₁‖ + ‖Lμ w₂ - L0 w₂‖ ≤ 2 * (C_lam * C_μ * ε * r) :=
          (add_le_add (hd_each w₁ hn₁) (hd_each w₂ hn₂)).trans_eq (by ring)
        exact (mul_le_mul (mul_le_mul hb_ch hb_sum (by positivity) (by positivity))
          hL0_lip (norm_nonneg _) (by positivity)).trans_eq (by ring)
      exact hfp.trans ((add_le_add (mul_le_mul hc1 hd12_bd (norm_nonneg _) (by positivity))
        hc2).trans_eq (by ring))
    rw [hΦ_diff_eq w₁ hw₁_R₀, hΦ_diff_eq w₂ hw₂_R₀,
      show (g (Φ w₁) + (lamμ - μ₀) * H w₁ + R4 (Φ w₁) + rem₀ w₁ - (H (Lμ w₁) - H (L0 w₁))) -
          (g (Φ w₂) + (lamμ - μ₀) * H w₂ + R4 (Φ w₂) + rem₀ w₂ - (H (Lμ w₂) - H (L0 w₂))) =
        (g (Φ w₁) - g (Φ w₂)) + ((lamμ - μ₀) * H w₁ - (lamμ - μ₀) * H w₂) +
          (R4 (Φ w₁) - R4 (Φ w₂)) + (rem₀ w₁ - rem₀ w₂) -
          ((H (Lμ w₁) - H (L0 w₁)) - (H (Lμ w₂) - H (L0 w₂))) by ring]
    have s12 := (norm_add_le _ _).trans (add_le_add ht1 ht2)
    have s123 := (norm_add_le _ _).trans (add_le_add s12 ht3)
    have s1234 := (norm_add_le _ _).trans (add_le_add s123 ht4)
    exact ((norm_sub_le _ _).trans (add_le_add s1234 ht5)).trans_eq (by dsimp [M_ε, M_r]; ring)
  have hE_pt : ∀ w ∈ Metric.closedBall (0 : ℂ) R₀, ‖E w‖ ≤ M_pt * (ε * ‖w‖ ^ 2 + ‖w‖ ^ 4) := by
    intro w hw
    have hwR : ‖w‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hΦT0 : Φ (T 0) - Φ (Lμ 0) = 0 := by simp [T, Lμ, hΦ0, hft0, hψ0]
    have hlip := hΦ_diff_lip ‖w‖ ⟨norm_nonneg w, hwR⟩ w
      (by simp [Metric.mem_closedBall, dist_zero_right])
      0 (Metric.mem_closedBall_self (norm_nonneg w))
    rw [hΦT0, sub_zero, sub_zero] at hlip
    have hE_le : (3 / 4 : ℝ) * ‖E w‖ ≤ (M_ε * ε * ‖w‖ + M_r * ‖w‖ ^ 3) * ‖w‖ :=
      ((hΦ_bilip (T w) (hT_mem w hw) (Lμ w) (hLμ_mem w hw)).1).trans hlip
    have h1 := mul_le_mul_of_nonneg_right (le_max_left M_ε M_r) (by positivity : 0 ≤ ε * ‖w‖ ^ 2)
    have h2 := mul_le_mul_of_nonneg_right (le_max_right M_ε M_r) (by positivity : 0 ≤ ‖w‖ ^ 4)
    have hE_fin : (3 / 4 : ℝ) * ‖E w‖ ≤ max M_ε M_r * (ε * ‖w‖ ^ 2 + ‖w‖ ^ 4) :=
      hE_le.trans (by linarith)
    calc ‖E w‖ = (4 / 3 : ℝ) * ((3 / 4 : ℝ) * ‖E w‖) := by ring
      _ ≤ (4 / 3 : ℝ) * (max M_ε M_r * (ε * ‖w‖ ^ 2 + ‖w‖ ^ 4)) :=
          mul_le_mul_of_nonneg_left hE_fin (by norm_num)
      _ = M_pt * (ε * ‖w‖ ^ 2 + ‖w‖ ^ 4) := by dsimp [M_pt]; ring
  have hMpt_le_M : M_pt ≤ M := by
    dsimp [M, M_pt]; linarith [show 0 ≤ 6 * ((4 / 3 : ℝ) * max M_ε M_r) * (cH₂ + 3 * cH₃) by
      positivity]
  refine ⟨fun w hw ↦ (hE_pt w hw).trans (mul_le_mul_of_nonneg_right hMpt_le_M (by positivity)),
    fun r hr w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  have hr0 : 0 ≤ r := hr.1
  have hrR : r ≤ R₀ := hr.2
  have hr1 : r ≤ 1 := hrR.trans hR₀1
  have hr21 : r ^ 2 ≤ r := by simpa [sq] using mul_le_of_le_one_right hr0 hr1
  have hw₁_R₀ := Metric.closedBall_subset_closedBall hrR hw₁
  have hw₂_R₀ := Metric.closedBall_subset_closedBall hrR hw₂
  have hn₁ : ‖w₁‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hw₁
  have hn₂ : ‖w₂‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hw₂
  let ρ : ℝ := C_ρ * r
  have hρ_le_RΦ : ρ ≤ R_Φ := (mul_le_mul_of_nonneg_left hrR hCρ_pos.le).trans hCρ_le
  have hfp := polyH23_fourPoint h20 h11 h02 h30 h12 h03
    ((hT_bd w₁ hw₁_R₀).trans (mul_le_mul_of_nonneg_left hn₁ hCρ_pos.le))
    ((hT_bd w₂ hw₂_R₀).trans (mul_le_mul_of_nonneg_left hn₂ hCρ_pos.le))
    ((hLμ_bd w₁ hw₁_R₀).trans (mul_le_mul (le_max_right _ _) hn₁ (norm_nonneg _) hCρ_pos.le))
    ((hLμ_bd w₂ hw₂_R₀).trans (mul_le_mul (le_max_right _ _) hn₂ (norm_nonneg _) hCρ_pos.le))
  have hcontr_ρ : 2 * cH₂ * ρ + 3 * cH₃ * ρ ^ 2 ≤ 1 / 4 := by
    have hρ0 : 0 ≤ ρ := mul_nonneg hCρ_pos.le hr0
    have ha : 2 * cH₂ * ρ ≤ 3 * cH₂ * R_Φ :=
      (mul_le_mul_of_nonneg_left hρ_le_RΦ (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hcH₂_nn) hR_Φ.le)
    have hb : 3 * cH₃ * ρ ^ 2 ≤ 6 * cH₃ * R_Φ ^ 2 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hρ_le_RΦ 2) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hcH₃_nn)
          (sq_nonneg R_Φ))
    linarith [hH_contr]
  have hLμ_lip : ‖Lμ w₁ - Lμ w₂‖ ≤ 3 * ‖w₁ - w₂‖ := by
    rw [show Lμ w₁ - Lμ w₂ = lamμ * (w₁ - w₂) +
      (d₁ * ((‖w₁‖ ^ 2 : ℝ) : ℂ) * w₁ - d₁ * ((‖w₂‖ ^ 2 : ℝ) : ℂ) * w₂) by simp only [Lμ]; ring]
    have hl1 : ‖lamμ * (w₁ - w₂)‖ ≤ (5 / 4 : ℝ) * ‖w₁ - w₂‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hlam_bd (norm_nonneg _)
    have h3d : 3 * ‖d₁‖ * r ^ 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrR 2) (by positivity)).trans h3dR
    exact (norm_add_le _ _).trans (by
      linarith [(deg3_res_lip hn₁ hn₂).trans (mul_le_mul_of_nonneg_right h3d (norm_nonneg _)),
        norm_nonneg (w₁ - w₂)])
  have he_bd : ∀ w ∈ Metric.closedBall (0 : ℂ) r, ‖E w‖ ≤ M_pt * (ε * r + r ^ 3) := fun w hw ↦ by
    have hn : ‖w‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have h43 : r ^ 4 ≤ r ^ 3 := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr0 3) hr1
    have hsq : ‖w‖ ^ 2 ≤ r := (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hr21
    have hq4 : ‖w‖ ^ 4 ≤ r ^ 3 := (pow_le_pow_left₀ (norm_nonneg _) hn 4).trans h43
    exact (hE_pt w (Metric.closedBall_subset_closedBall hrR hw)).trans
      (mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hsq hε.le]) hMpt_nn)
  have hcross_bd : (cH₂ + 3 * cH₃ * ρ) * (‖E w₁‖ + ‖E w₂‖) * ‖Lμ w₁ - Lμ w₂‖ ≤
      6 * M_pt * (cH₂ + 3 * cH₃) * (ε * r + r ^ 3) * ‖w₁ - w₂‖ := by
    have hc_le : cH₂ + 3 * cH₃ * ρ ≤ cH₂ + 3 * cH₃ := by
      linarith [show 3 * cH₃ * ρ ≤ 3 * cH₃ by
        simpa using mul_le_mul_of_nonneg_left (hρ_le_RΦ.trans hR_Φ1)
          (show 0 ≤ 3 * cH₃ by positivity)]
    exact (mul_le_mul (mul_le_mul hc_le (add_le_add (he_bd w₁ hw₁) (he_bd w₂ hw₂))
      (by positivity) (by positivity)) hLμ_lip (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hH_tri : ‖(H (T w₁) - H (Lμ w₁)) - (H (T w₂) - H (Lμ w₂))‖ ≤
      (1 / 4 : ℝ) * ‖E w₁ - E w₂‖ + 6 * M_pt * (cH₂ + 3 * cH₃) * (ε * r + r ^ 3) * ‖w₁ - w₂‖ :=
    (show ‖(H (T w₁) - H (Lμ w₁)) - (H (T w₂) - H (Lμ w₂))‖ ≤ _ from hfp).trans
      (add_le_add (mul_le_mul_of_nonneg_right hcontr_ρ (norm_nonneg _)) hcross_bd)
  have hΦE : E w₁ - E w₂ = ((Φ (T w₁) - Φ (Lμ w₁)) - (Φ (T w₂) - Φ (Lμ w₂))) -
      ((H (T w₁) - H (Lμ w₁)) - (H (T w₂) - H (Lμ w₂))) := by
    dsimp only [E, H]; rw [hΦ_def (T w₁), hΦ_def (Lμ w₁), hΦ_def (T w₂), hΦ_def (Lμ w₂)]; ring
  have hΦ_main : ‖(Φ (T w₁) - Φ (Lμ w₁)) - (Φ (T w₂) - Φ (Lμ w₂))‖ ≤
      max M_ε M_r * (ε * r + r ^ 3) * ‖w₁ - w₂‖ :=
    (hΦ_diff_lip r hr w₁ hw₁ w₂ hw₂).trans (mul_le_mul_of_nonneg_right (by
      linarith [mul_le_mul_of_nonneg_right (le_max_left M_ε M_r) (mul_nonneg hε.le hr0),
        mul_le_mul_of_nonneg_right (le_max_right M_ε M_r) (pow_nonneg hr0 3)]) (norm_nonneg _))
  have htot : ‖E w₁ - E w₂‖ ≤
      (max M_ε M_r + 6 * M_pt * (cH₂ + 3 * cH₃)) * (ε * r + r ^ 3) * ‖w₁ - w₂‖ +
        (1 / 4 : ℝ) * ‖E w₁ - E w₂‖ :=
    ((norm_sub_le _ _).trans' (by rw [hΦE])).trans
      ((add_le_add hΦ_main hH_tri).trans_eq (by ring))
  have h34 : (3 / 4 : ℝ) * ‖E w₁ - E w₂‖ ≤
      (max M_ε M_r + 6 * M_pt * (cH₂ + 3 * cH₃)) * (ε * r + r ^ 3) * ‖w₁ - w₂‖ := by linarith
  calc ‖E w₁ - E w₂‖ = (4 / 3 : ℝ) * ((3 / 4 : ℝ) * ‖E w₁ - E w₂‖) := by ring
    _ ≤ (4 / 3 : ℝ) *
          ((max M_ε M_r + 6 * M_pt * (cH₂ + 3 * cH₃)) * (ε * r + r ^ 3) * ‖w₁ - w₂‖) :=
        mul_le_mul_of_nonneg_left h34 (by norm_num)
    _ = M * (ε * r + r ^ 3) * ‖w₁ - w₂‖ := by dsimp [M]; ring

end PolarParamDiff

end Dynamics
