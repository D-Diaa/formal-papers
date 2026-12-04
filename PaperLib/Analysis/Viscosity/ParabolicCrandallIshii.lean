/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Viscosity.GeneralCrandallIshii
public import PaperLib.Analysis.Viscosity.ParabolicSemijet

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# Parabolic Crandall–Ishii Theorem on Sums and Radial Specialization

The parabolic Crandall–Ishii theorem on sums (User's Guide Theorem 8.3) and its radial-coupling
matrix bounds on finite-dimensional real inner product spaces.

## Main declarations

* `TauCeti.PDE.parabolic_crandall_ishii`: the parabolic Crandall–Ishii theorem on sums on
  `Ω₁ ×ˢ Ω₂ ×ˢ I` for continuous functions `u, v` with `v` uniformly Lipschitz in time, a `C²`
  spatial coupling `φ`, and a differentiable temporal coupling `ψ`.
* `TauCeti.PDE.parabolic_crandall_ishii_radial`: specialization to radial spatial coupling
  `φ(x, y) = ρ(‖x - y‖)` with `x₀ ≠ y₀`, `ρ'(d) > 0`, and `ρ''(d) < 0`, yielding the sharp matrix
  bounds `X ≤ Y`, `⟪X e, e⟫_ℝ - ⟪Y e, e⟫_ℝ ≤ 2 * ρ''(d)`, and
  `‖X‖ + ‖Y‖ ≤ 12 * (|ρ''(d)| + ρ'(d) / d)`.
* `TauCeti.PDE.witness_parabolic_crandall_ishii_euclidean`: non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open Asymptotics Filter InnerProductSpace Metric Set Topology
open scoped Gradient

namespace TauCeti.PDE

/-! ### Section 1: Parabolic Crandall–Ishii Theorem on Sums -/

section ParabolicCrandallIshii

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma abs_inner_le_opNorm_mul_sq_par (T : H →L[ℝ] H) (v : H) :
    |⟪T v, v⟫_ℝ| ≤ ‖T‖ * ‖v‖ ^ 2 :=
  (abs_real_inner_le_norm (T v) v).trans <| by
    have := mul_le_mul_of_nonneg_right (T.le_opNorm v) (norm_nonneg v)
    rwa [mul_assoc, ← sq] at this

private lemma contDiff_and_grad_hess_quartic_par [CompleteSpace H] (x₀ : H) :
    ContDiff ℝ 2 (fun z : H ↦ ‖z - x₀‖ ^ 4) ∧
      ∇ (fun z : H ↦ ‖z - x₀‖ ^ 4) x₀ = 0 ∧
      hessianOperator (fun z : H ↦ ‖z - x₀‖ ^ 4) x₀ = 0 := by
  set g : H → ℝ := fun z ↦ ‖z - x₀‖ ^ 4
  have hg : ContDiff ℝ 2 g := by
    rw [show g = fun z ↦ (‖z - x₀‖ ^ 2) ^ 2 from funext fun _ ↦ by simp [g]; ring]
    exact ((contDiff_id.sub contDiff_const).norm_sq ℝ).pow 2
  have hgrad : ∀ z : H, ∇ g z = (4 * ‖z - x₀‖ ^ 2) • (z - x₀) := fun z ↦ by
    have hsq : HasFDerivAt (fun w : H ↦ ‖w - x₀‖ ^ 2) ((2 : ℕ) • innerSL ℝ (z - x₀)) z := by
      simpa [ContinuousLinearMap.comp_id] using ((hasFDerivAt_id z).sub_const x₀).norm_sq
    have h4 : HasFDerivAt g ((4 * ‖z - x₀‖ ^ 2) • innerSL ℝ (z - x₀)) z := by
      have hp := hsq.pow 2
      rw [show (fun w : H ↦ (‖w - x₀‖ ^ 2) ^ 2) = g from funext fun _ ↦ by simp [g]; ring] at hp
      convert hp using 1; ext v; simp [smul_eq_mul]; ring
    apply (InnerProductSpace.toDual ℝ H).injective
    rw [toDual_gradient, h4.fderiv]; ext v; simp [innerSL_apply_apply]
  refine ⟨hg, by simp [hgrad], ?_⟩
  rw [← TauCeti.fderiv_gradient]
  have hfg : HasFDerivAt (∇ g) (0 : H →L[ℝ] H) x₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : H)
      (Real.sqrt_pos.mpr (div_pos hε (by norm_num : (0 : ℝ) < 4)))] with h hh
    rw [hgrad (x₀ + h), hgrad x₀, add_sub_cancel_left, sub_self, norm_zero]
    norm_num
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ) * ‖h‖ ^ 2)]
    have hlt : ‖h‖ < Real.sqrt (ε / 4) := by simpa [mem_ball, dist_zero_right] using hh
    have hsq : 4 * ‖h‖ ^ 2 ≤ ε := by
      have := sq_le_sq' (by linarith [norm_nonneg h, Real.sqrt_nonneg (ε / 4)]) hlt.le
      rw [Real.sq_sqrt (by positivity)] at this; linarith
    exact mul_le_mul_of_nonneg_right hsq (norm_nonneg h)
  exact hfg.fderiv

private def parabolicCouplingOp (A : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)) (ε : ℝ) :
    WithLp 2 (WithLp 2 (H × ℝ) × WithLp 2 (H × ℝ)) →L[ℝ]
      WithLp 2 (WithLp 2 (H × ℝ) × WithLp 2 (H × ℝ)) :=
  let ST := WithLp 2 (H × ℝ); let ST2 := WithLp 2 (ST × ST)
  let prX : ST2 →L[ℝ] H := (WithLp.fstL 2 ℝ H ℝ).comp (WithLp.fstL 2 ℝ ST ST)
  let prT : ST2 →L[ℝ] ℝ := (WithLp.sndL 2 ℝ H ℝ).comp (WithLp.fstL 2 ℝ ST ST)
  let prY : ST2 →L[ℝ] H := (WithLp.fstL 2 ℝ H ℝ).comp (WithLp.sndL 2 ℝ ST ST)
  let prS : ST2 →L[ℝ] ℝ := (WithLp.sndL 2 ℝ H ℝ).comp (WithLp.sndL 2 ℝ ST ST)
  let toHH : ST2 →L[ℝ] WithLp 2 (H × H) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap.comp (prX.prod prY)
  let toST : (H × ℝ) →L[ℝ] ST :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).symm.toContinuousLinearMap
  let toST2 : (ST × ST) →L[ℝ] ST2 :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ST ST).symm.toContinuousLinearMap
  toST2.comp ((toST.comp (((WithLp.fstL 2 ℝ H H).comp (A.comp toHH)).prod (ε • (prT - prS)))).prod
    (toST.comp (((WithLp.sndL 2 ℝ H H).comp (A.comp toHH)).prod (ε • (prS - prT)))))

private lemma parabolicCouplingOp_apply (A : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)) (ε : ℝ)
    (z : WithLp 2 (WithLp 2 (H × ℝ) × WithLp 2 (H × ℝ))) :
    let x := (WithLp.ofLp (WithLp.ofLp z).1).1; let t := (WithLp.ofLp (WithLp.ofLp z).1).2
    let y := (WithLp.ofLp (WithLp.ofLp z).2).1; let s := (WithLp.ofLp (WithLp.ofLp z).2).2
    let Av := A (WithLp.toLp 2 (x, y))
    parabolicCouplingOp A ε z = WithLp.toLp 2
      (WithLp.toLp 2 ((WithLp.ofLp Av).1, ε * (t - s)),
       WithLp.toLp 2 ((WithLp.ofLp Av).2, ε * (s - t))) := rfl

private lemma parabolicCouplingOp_inner (A : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)) (ε : ℝ)
    (z₁ z₂ : WithLp 2 (WithLp 2 (H × ℝ) × WithLp 2 (H × ℝ))) :
    ⟪parabolicCouplingOp A ε z₁, z₂⟫_ℝ =
      ⟪A (WithLp.toLp 2 ((WithLp.ofLp (WithLp.ofLp z₁).1).1, (WithLp.ofLp (WithLp.ofLp z₁).2).1)),
        WithLp.toLp 2 ((WithLp.ofLp (WithLp.ofLp z₂).1).1, (WithLp.ofLp (WithLp.ofLp z₂).2).1)⟫_ℝ +
        ε * ((WithLp.ofLp (WithLp.ofLp z₁).1).2 - (WithLp.ofLp (WithLp.ofLp z₁).2).2) *
          ((WithLp.ofLp (WithLp.ofLp z₂).1).2 - (WithLp.ofLp (WithLp.ofLp z₂).2).2) := by
  rw [parabolicCouplingOp_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma parabolicCouplingOp_isSymmetric {A : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)}
    (hA : A.IsSymmetric) (ε : ℝ) : (parabolicCouplingOp A ε).IsSymmetric := fun z₁ z₂ ↦ by
  change ⟪parabolicCouplingOp A ε z₁, z₂⟫_ℝ = ⟪z₁, parabolicCouplingOp A ε z₂⟫_ℝ
  rw [real_inner_comm (parabolicCouplingOp A ε z₂) z₁, parabolicCouplingOp_inner,
    parabolicCouplingOp_inner]
  have hAs : ⟪A (WithLp.toLp 2 ((WithLp.ofLp (WithLp.ofLp z₁).1).1,
        (WithLp.ofLp (WithLp.ofLp z₁).2).1)),
      WithLp.toLp 2 ((WithLp.ofLp (WithLp.ofLp z₂).1).1,
        (WithLp.ofLp (WithLp.ofLp z₂).2).1)⟫_ℝ =
      ⟪A (WithLp.toLp 2 ((WithLp.ofLp (WithLp.ofLp z₂).1).1,
        (WithLp.ofLp (WithLp.ofLp z₂).2).1)),
      WithLp.toLp 2 ((WithLp.ofLp (WithLp.ofLp z₁).1).1,
        (WithLp.ofLp (WithLp.ofLp z₁).2).1)⟫_ℝ :=
    (hA _ _).trans (real_inner_comm _ _)
  rw [hAs]; ring

private lemma norm_parabolicCouplingOp_le (A : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H))
    {ε : ℝ} (hε : 0 ≤ ε) : ‖parabolicCouplingOp A ε‖ ≤ max ‖A‖ (2 * ε) := by
  set M : ℝ := max ‖A‖ (2 * ε)
  have hM : 0 ≤ M := le_trans (norm_nonneg A) (le_max_left _ _)
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun z ↦ ?_
  set x := (WithLp.ofLp (WithLp.ofLp z).1).1; set t := (WithLp.ofLp (WithLp.ofLp z).1).2
  set y := (WithLp.ofLp (WithLp.ofLp z).2).1; set s := (WithLp.ofLp (WithLp.ofLp z).2).2
  have hzn : ‖z‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2 + (‖y‖ ^ 2 + s ^ 2) := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]; simp [x, t, y, s, Real.norm_eq_abs, sq_abs]
  have hAz : ‖parabolicCouplingOp A ε z‖ ^ 2 =
      ‖A (WithLp.toLp 2 (x, y))‖ ^ 2 + 2 * ε ^ 2 * (t - s) ^ 2 := by
    rw [parabolicCouplingOp_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖(WithLp.ofLp (A (WithLp.toLp 2 (x, y)))).1‖ ^ 2 + ‖ε * (t - s)‖ ^ 2 +
      (‖(WithLp.ofLp (A (WithLp.toLp 2 (x, y)))).2‖ ^ 2 + ‖ε * (s - t)‖ ^ 2) = _
    rw [show ‖A (WithLp.toLp 2 (x, y))‖ ^ 2 =
        ‖(WithLp.ofLp (A (WithLp.toLp 2 (x, y)))).1‖ ^ 2 +
          ‖(WithLp.ofLp (A (WithLp.toLp 2 (x, y)))).2‖ ^ 2 from WithLp.prod_norm_sq_eq_of_L2 _]
    simp only [Real.norm_eq_abs, sq_abs]; ring
  have hAxy : ‖A (WithLp.toLp 2 (x, y))‖ ^ 2 ≤ ‖A‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (WithLp.toLp 2 (x, y))) 2
    rw [mul_pow, show ‖WithLp.toLp 2 (x, y)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 from
      WithLp.prod_norm_sq_eq_of_L2 _] at h1
    exact h1
  have hA_M : ‖A‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg A) (le_max_left _ _) 2
  have hε_M : (2 * ε) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
  have hts : 2 * ε ^ 2 * (t - s) ^ 2 ≤ (2 * ε) ^ 2 * (t ^ 2 + s ^ 2) := by
    nlinarith [sq_nonneg (t + s), sq_nonneg ε]
  refine le_of_sq_le_sq ?_ (mul_nonneg hM (norm_nonneg z))
  rw [hAz, mul_pow, hzn]
  nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖, sq_nonneg t, sq_nonneg s]

private lemma smooth_abs_props (t₀ : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    δ * Real.sqrt ((t₀ - t₀) ^ 2 + η ^ 2) = δ * η ∧
      (∀ t, δ * |t - t₀| ≤ δ * Real.sqrt ((t - t₀) ^ 2 + η ^ 2)) ∧
      (∀ t, HasDerivAt (fun s ↦ δ * Real.sqrt ((s - t₀) ^ 2 + η ^ 2))
        (δ * (t - t₀) / Real.sqrt ((t - t₀) ^ 2 + η ^ 2)) t) ∧
      Continuous (fun t ↦ δ * (t - t₀) / Real.sqrt ((t - t₀) ^ 2 + η ^ 2)) ∧
      ∀ t, |δ * (t - t₀) / Real.sqrt ((t - t₀) ^ 2 + η ^ 2)| ≤ δ := by
  have hpos : ∀ t, 0 < (t - t₀) ^ 2 + η ^ 2 := fun t ↦ by positivity
  have hsq : ∀ t, 0 < Real.sqrt ((t - t₀) ^ 2 + η ^ 2) := fun t ↦ Real.sqrt_pos.mpr (hpos t)
  have habs : ∀ t, |t - t₀| ≤ Real.sqrt ((t - t₀) ^ 2 + η ^ 2) := fun t ↦ by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
  refine ⟨by simp [Real.sqrt_sq hη.le], fun t ↦ mul_le_mul_of_nonneg_left (habs t) hδ.le,
    fun t ↦ ?_, Continuous.div (by fun_prop) (by fun_prop) fun t ↦ (hsq t).ne', fun t ↦ ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ 2 + η ^ 2) (2 * (t - t₀)) t := by
      simpa using (((hasDerivAt_pow 2 (t - t₀)).comp t ((hasDerivAt_id t).sub_const t₀))).add_const
        (η ^ 2)
    convert (h1.sqrt (hpos t).ne').const_mul δ using 1; field_simp [(hsq t).ne']
  · rw [abs_div, abs_mul, abs_of_pos hδ, abs_of_pos (hsq t), div_le_iff₀ (hsq t)]
    exact mul_le_mul_of_nonneg_left (habs t) hδ.le

omit [InnerProductSpace ℝ H] in
private lemma st_coord_le (z : WithLp 2 (H × ℝ)) :
    ‖(WithLp.ofLp z).1‖ ≤ ‖z‖ ∧ |(WithLp.ofLp z).2| ≤ ‖z‖ := by
  have hsq : ‖z‖ ^ 2 = ‖(WithLp.ofLp z).1‖ ^ 2 + |(WithLp.ofLp z).2| ^ 2 := by
    rw [show ‖z‖ ^ 2 = ‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2 from
      WithLp.prod_norm_sq_eq_of_L2 z, Real.norm_eq_abs]
  exact ⟨le_of_sq_le_sq (by linarith [sq_nonneg |(WithLp.ofLp z).2|]) (norm_nonneg _),
    le_of_sq_le_sq (by linarith [sq_nonneg ‖(WithLp.ofLp z).1‖]) (norm_nonneg _)⟩

omit [InnerProductSpace ℝ H] in
private lemma st_sub_closedBall {a₀ : H} {t₀ r : ℝ} {z : WithLp 2 (H × ℝ)}
    (hz : z ∈ closedBall (WithLp.toLp 2 (a₀, t₀)) r) :
    (WithLp.ofLp z).1 ∈ closedBall a₀ r ∧ (WithLp.ofLp z).2 ∈ closedBall t₀ r := by
  rw [mem_closedBall, dist_eq_norm] at hz
  exact ⟨mem_closedBall.mpr <| by
      rw [dist_eq_norm]; exact (st_coord_le (z - WithLp.toLp 2 (a₀, t₀))).1.trans hz,
    mem_closedBall.mpr <| by
      rw [Real.dist_eq]; exact (st_coord_le (z - WithLp.toLp 2 (a₀, t₀))).2.trans hz⟩

omit [InnerProductSpace ℝ H] in
private lemma st_rescale_mem_closedBall {c₀ p₁ : WithLp 2 (H × ℝ)} {r l : ℝ}
    (hl : 0 < l) (hl1 : l ≤ 1) (hp1 : p₁ ∈ ball c₀ (r / 2))
    {z : WithLp 2 (H × ℝ)}
    (hz : z ∈ closedBall (WithLp.toLp 2 ((WithLp.ofLp p₁).1, (0 : ℝ))) (r / 2)) :
    WithLp.toLp 2 ((WithLp.ofLp z).1, (WithLp.ofLp p₁).2 + l * (WithLp.ofLp z).2) ∈
      closedBall c₀ r := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have hsq : ‖WithLp.toLp 2 ((WithLp.ofLp z).1, (WithLp.ofLp p₁).2 + l * (WithLp.ofLp z).2) -
      p₁‖ ^ 2 ≤ ‖z - WithLp.toLp 2 ((WithLp.ofLp p₁).1, (0 : ℝ))‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(WithLp.ofLp z).1 - (WithLp.ofLp p₁).1‖ ^ 2 +
        ‖(WithLp.ofLp p₁).2 + l * (WithLp.ofLp z).2 - (WithLp.ofLp p₁).2‖ ^ 2 ≤
      ‖(WithLp.ofLp z).1 - (WithLp.ofLp p₁).1‖ ^ 2 + ‖(WithLp.ofLp z).2 - 0‖ ^ 2
    simp only [add_sub_cancel_left, sub_zero, Real.norm_eq_abs, sq_abs, mul_pow]
    have hl2 : l ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (WithLp.ofLp z).2]
  have hdist1 : dist (WithLp.toLp 2 ((WithLp.ofLp z).1,
      (WithLp.ofLp p₁).2 + l * (WithLp.ofLp z).2)) p₁ ≤ r / 2 := by
    rw [dist_eq_norm]; exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans hz
  exact mem_closedBall.mpr <| (dist_triangle _ p₁ c₀).trans (by linarith [mem_ball.mp hp1])

private lemma parabolic_delta_step [FiniteDimensional ℝ H]
    {Ω₁ Ω₂ : Set H} {I : Set ℝ} (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (hI : IsOpen I)
    {U V : H → ℝ → ℝ}
    (hU : ContinuousOn (Function.uncurry U) (Ω₁ ×ˢ I))
    (hV : ContinuousOn (Function.uncurry V) (Ω₂ ×ˢ I))
    {L_t : ℝ} (hV_lip : ∀ y ∈ Ω₂, ∀ s₁ ∈ I, ∀ s₂ ∈ I, |V y s₁ - V y s₂| ≤ L_t * |s₁ - s₂|)
    {A : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)} (hA : A.IsSymmetric)
    {τ δ r : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (hr : 0 < r) {x₀ y₀ : H} {t₀ : ℝ}
    (hK₁ : closedBall x₀ r ⊆ Ω₁) (hK₂ : closedBall y₀ r ⊆ Ω₂) (hK_I : closedBall t₀ r ⊆ I)
    (k : ℕ) {p₁ p₂ : WithLp 2 (H × ℝ)}
    (hp₁ : p₁ ∈ ball (WithLp.toLp 2 (x₀, t₀)) (r / 2))
    (hp₂ : p₂ ∈ ball (WithLp.toLp 2 (y₀, t₀)) (r / 2))
    (hmax_k : ∀ q₁ ∈ closedBall (WithLp.toLp 2 (x₀, t₀)) r,
      ∀ q₂ ∈ closedBall (WithLp.toLp 2 (y₀, t₀)) r,
      let x1 := (WithLp.ofLp q₁).1; let t1 := (WithLp.ofLp q₁).2
      let y1 := (WithLp.ofLp q₂).1; let s1 := (WithLp.ofLp q₂).2
      let xk := (WithLp.ofLp p₁).1; let tk := (WithLp.ofLp p₁).2
      let yk := (WithLp.ofLp p₂).1; let sk := (WithLp.ofLp p₂).2
      let g : ℝ → ℝ := fun t ↦ δ * Real.sqrt ((t - t₀) ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2)
      U x1 t1 - V y1 s1 - (1 / 2 : ℝ) *
          ⟪A (WithLp.toLp 2 (x1 - x₀, y1 - y₀)), WithLp.toLp 2 (x1 - x₀, y1 - y₀)⟫_ℝ -
          g t1 - (((k : ℝ) + 1) / 2) * (t1 - s1) ^ 2 -
          ‖x1 - x₀‖ ^ 4 - ‖y1 - y₀‖ ^ 4 - (t1 - t₀) ^ 4 - (s1 - t₀) ^ 4 ≤
        U xk tk - V yk sk - (1 / 2 : ℝ) *
          ⟪A (WithLp.toLp 2 (xk - x₀, yk - y₀)), WithLp.toLp 2 (xk - x₀, yk - y₀)⟫_ℝ -
          g tk - (((k : ℝ) + 1) / 2) * (tk - sk) ^ 2 -
          ‖xk - x₀‖ ^ 4 - ‖yk - y₀‖ ^ 4 - (tk - t₀) ^ 4 - (sk - t₀) ^ 4) :
    let xk := (WithLp.ofLp p₁).1; let tk := (WithLp.ofLp p₁).2
    let yk := (WithLp.ofLp p₂).1; let sk := (WithLp.ofLp p₂).2
    let εk : ℝ := 1 / ((k : ℝ) + 1)
    let M : ℝ := max (τ + ‖A‖ + 2) (‖A‖ + τ⁻¹ * ‖A‖ ^ 2)
    let g' : ℝ → ℝ := fun t ↦ δ * (t - t₀) / Real.sqrt ((t - t₀) ^ 2 + εk ^ 2)
    let qx : H → ℝ := fun x ↦ ‖x - x₀‖ ^ 4
    let qy : H → ℝ := fun y ↦ ‖y - y₀‖ ^ 4
    ∃ (bk : ℝ) (Xk Yk : H →L[ℝ] H),
      |bk| ≤ L_t + 4 * r ^ 3 ∧ ‖Xk‖ ≤ M ∧ ‖Yk‖ ≤ M ∧
      (bk + g' tk + 4 * (tk - t₀) ^ 3,
        (WithLp.ofLp (A (WithLp.toLp 2 (xk - x₀, yk - y₀)))).1 + ∇ qx xk,
        Xk + hessianOperator qx xk) ∈ closedParabolicUpperSemijet Ω₁ I U xk tk ∧
      (bk - 4 * (sk - t₀) ^ 3,
        -(WithLp.ofLp (A (WithLp.toLp 2 (xk - x₀, yk - y₀)))).2 - ∇ qy yk,
        Yk - hessianOperator qy yk) ∈ closedParabolicLowerSemijet Ω₂ I V yk sk ∧
      ∀ ξ η : H,
        -(τ + max ‖A‖ (2 * εk)) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤ ⟪Xk ξ, ξ⟫_ℝ - ⟪Yk η, η⟫_ℝ ∧
        ⟪Xk ξ, ξ⟫_ℝ - ⟪Yk η, η⟫_ℝ ≤
          ⟪A (WithLp.toLp 2 (ξ, η)), WithLp.toLp 2 (ξ, η)⟫_ℝ +
            τ⁻¹ * ‖A (WithLp.toLp 2 (ξ, η))‖ ^ 2 := by
  intro xk tk yk sk εk M g' qx qy
  let ST := WithLp 2 (H × ℝ)
  set z₀ : ST := WithLp.toLp 2 (x₀, t₀); set w₀ : ST := WithLp.toLp 2 (y₀, t₀)
  set g : ℝ → ℝ := fun t ↦ δ * Real.sqrt ((t - t₀) ^ 2 + εk ^ 2)
  have hofLp_c : Continuous (WithLp.ofLp (p := 2) : ST → H × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).continuous
  have hqx_p : ContDiff ℝ 2 qx ∧ ∇ qx x₀ = 0 ∧ hessianOperator qx x₀ = 0 :=
    contDiff_and_grad_hess_quartic_par x₀
  have hqy_p : ContDiff ℝ 2 qy ∧ ∇ qy y₀ = 0 ∧ hessianOperator qy y₀ = 0 :=
    contDiff_and_grad_hess_quartic_par y₀
  have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  set γk : ℝ := (k : ℝ) + 1; set lk : ℝ := εk
  have hγk : 0 < γk := by positivity
  have hlk : 0 < lk := by positivity
  have hlk_le : lk ≤ 1 := div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1) hγk.le
  have hεk_eq : γk * lk ^ 2 = εk := by simp only [γk, lk, εk]; field_simp [hγk.ne']
  set bk : ℝ := γk * (tk - sk)
  set p1k : H := (WithLp.ofLp (A (WithLp.toLp 2 (xk - x₀, yk - y₀)))).1
  set p2k : H := (WithLp.ofLp (A (WithLp.toLp 2 (xk - x₀, yk - y₀)))).2
  set Ik1 : Set ℝ := (fun s ↦ tk + lk * s) ⁻¹' I
  set Ik2 : Set ℝ := (fun s ↦ sk + lk * s) ⁻¹' I
  set Ω₁' : Set ST := (WithLp.ofLp (p := 2)) ⁻¹' (Ω₁ ×ˢ Ik1)
  set Ω₂' : Set ST := (WithLp.ofLp (p := 2)) ⁻¹' (Ω₂ ×ˢ Ik2)
  have hΩ₁' : IsOpen Ω₁' := (hΩ₁.prod (hI.preimage (by fun_prop))).preimage hofLp_c
  have hΩ₂' : IsOpen Ω₂' := (hΩ₂.prod (hI.preimage (by fun_prop))).preimage hofLp_c
  set Uk : H → ℝ → ℝ := fun x t ↦ U x t - g t - qx x - (t - t₀) ^ 4
  set Vk : H → ℝ → ℝ := fun y s ↦ V y s + qy y + (s - t₀) ^ 4
  set u1 : ST → ℝ := fun z ↦ Uk (WithLp.ofLp z).1 (tk + lk * (WithLp.ofLp z).2) -
    ⟪p1k, (WithLp.ofLp z).1 - xk⟫_ℝ - (lk * bk) * (WithLp.ofLp z).2
  set v1 : ST → ℝ := fun w ↦ Vk (WithLp.ofLp w).1 (sk + lk * (WithLp.ofLp w).2) +
    ⟪p2k, (WithLp.ofLp w).1 - yk⟫_ℝ - (lk * bk) * (WithLp.ofLp w).2
  set zh : ST := WithLp.toLp 2 (xk, 0); set wh : ST := WithLp.toLp 2 (yk, 0)
  have hu1_c : ContinuousOn u1 Ω₁' := by
    have hm1 : Continuous (fun z : ST ↦ ((WithLp.ofLp z).1, tk + lk * (WithLp.ofLp z).2)) :=
      (continuous_fst.comp hofLp_c).prodMk
        (continuous_const.add (continuous_const.mul (continuous_snd.comp hofLp_c)))
    have hg_c : Continuous (fun z : ST ↦ g (tk + lk * (WithLp.ofLp z).2)) :=
      continuous_const.mul ((((continuous_const.add (continuous_const.mul
        (continuous_snd.comp hofLp_c))).sub continuous_const).pow 2).add continuous_const).sqrt
    exact (((((hU.comp hm1.continuousOn fun _ hz ↦ hz).sub hg_c.continuousOn).sub
      (hqx_p.1.continuous.comp (continuous_fst.comp hofLp_c)).continuousOn).sub
      ((((continuous_const.add (continuous_const.mul (continuous_snd.comp hofLp_c))).sub
        continuous_const).pow 4).continuousOn)).sub
      ((continuous_const.inner ((continuous_fst.comp hofLp_c).sub continuous_const)).continuousOn
        )).sub ((continuous_const.mul (continuous_snd.comp hofLp_c)).continuousOn)
  have hv1_c : ContinuousOn v1 Ω₂' := by
    have hm2 : Continuous (fun w : ST ↦ ((WithLp.ofLp w).1, sk + lk * (WithLp.ofLp w).2)) :=
      (continuous_fst.comp hofLp_c).prodMk
        (continuous_const.add (continuous_const.mul (continuous_snd.comp hofLp_c)))
    exact ((((hV.comp hm2.continuousOn fun _ hw ↦ hw).add
      (hqy_p.1.continuous.comp (continuous_fst.comp hofLp_c)).continuousOn).add
      ((((continuous_const.add (continuous_const.mul (continuous_snd.comp hofLp_c))).sub
        continuous_const).pow 4).continuousOn)).add
      ((continuous_const.inner ((continuous_fst.comp hofLp_c).sub continuous_const)).continuousOn
        )).sub ((continuous_const.mul (continuous_snd.comp hofLp_c)).continuousOn)
  have hmax_st : ∀ z ∈ closedBall zh (r / 2), ∀ w ∈ closedBall wh (r / 2),
      u1 z - v1 w - (1 / 2 : ℝ) * ⟪parabolicCouplingOp A εk (WithLp.toLp 2 (z - zh, w - wh)),
          WithLp.toLp 2 (z - zh, w - wh)⟫_ℝ ≤ u1 zh - v1 wh := fun z hz w hw ↦ by
    set z' : ST := WithLp.toLp 2 ((WithLp.ofLp z).1, tk + lk * (WithLp.ofLp z).2)
    set w' : ST := WithLp.toLp 2 ((WithLp.ofLp w).1, sk + lk * (WithLp.ofLp w).2)
    have hm := hmax_k z' (st_rescale_mem_closedBall hlk hlk_le hp₁ hz)
      w' (st_rescale_mem_closedBall hlk hlk_le hp₂ hw)
    set d₀ : WithLp 2 (H × H) := WithLp.toLp 2 (xk - x₀, yk - y₀)
    set d : WithLp 2 (H × H) := WithLp.toLp 2 ((WithLp.ofLp z).1 - xk, (WithLp.ofLp w).1 - yk)
    have hA_exp : ⟪A (d₀ + d), d₀ + d⟫_ℝ =
        ⟪A d₀, d₀⟫_ℝ + 2 * (⟪p1k, (WithLp.ofLp z).1 - xk⟫_ℝ + ⟪p2k, (WithLp.ofLp w).1 - yk⟫_ℝ) +
          ⟪A d, d⟫_ℝ := by
      have hsym : ⟪A d, d₀⟫_ℝ = ⟪A d₀, d⟫_ℝ := (hA d d₀).trans (real_inner_comm _ _)
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsym,
        WithLp.prod_inner_apply (A d₀) d]; ring
    have hd_eq : WithLp.toLp 2 ((WithLp.ofLp z).1 - x₀, (WithLp.ofLp w).1 - y₀) = d₀ + d :=
      WithLp.ofLp_injective 2 (Prod.ext (by simp [d₀, d]) (by simp [d₀, d]))
    have hpc : ⟪parabolicCouplingOp A εk (WithLp.toLp 2 (z - zh, w - wh)),
          WithLp.toLp 2 (z - zh, w - wh)⟫_ℝ =
        ⟪A d, d⟫_ℝ + εk * ((WithLp.ofLp z).2 - (WithLp.ofLp w).2) ^ 2 := by
      rw [parabolicCouplingOp_inner]
      change ⟪A (WithLp.toLp 2 ((WithLp.ofLp z).1 - xk, (WithLp.ofLp w).1 - yk)),
          WithLp.toLp 2 ((WithLp.ofLp z).1 - xk, (WithLp.ofLp w).1 - yk)⟫_ℝ +
        εk * (((WithLp.ofLp z).2 - 0) - ((WithLp.ofLp w).2 - 0)) *
          (((WithLp.ofLp z).2 - 0) - ((WithLp.ofLp w).2 - 0)) = _
      simp only [sub_zero]; ring
    have ht_exp : γk * ((tk + lk * (WithLp.ofLp z).2) - (sk + lk * (WithLp.ofLp w).2)) ^ 2 =
        γk * (tk - sk) ^ 2 + 2 * (lk * bk) * ((WithLp.ofLp z).2 - (WithLp.ofLp w).2) +
          εk * ((WithLp.ofLp z).2 - (WithLp.ofLp w).2) ^ 2 := by
      have hsq : ((tk + lk * (WithLp.ofLp z).2) - (sk + lk * (WithLp.ofLp w).2)) ^ 2 =
          (tk - sk) ^ 2 + 2 * lk * (tk - sk) * ((WithLp.ofLp z).2 - (WithLp.ofLp w).2) +
            lk ^ 2 * ((WithLp.ofLp z).2 - (WithLp.ofLp w).2) ^ 2 := by ring
      rw [hsq, mul_add, mul_add, ← mul_assoc γk (lk ^ 2), hεk_eq]; simp only [bk]; ring
    rw [hpc]
    simp only [z', w', u1, v1, Uk, Vk, zh, wh, qx, qy, sub_self, inner_zero_right, mul_zero,
      add_zero, sub_zero, hd_eq, hA_exp] at hm ⊢
    have hmul2 : (γk / 2) * ((tk + lk * (WithLp.ofLp z).2) - (sk + lk * (WithLp.ofLp w).2)) ^ 2 =
        (1 / 2 : ℝ) *
          (γk * ((tk + lk * (WithLp.ofLp z).2) - (sk + lk * (WithLp.ofLp w).2)) ^ 2) := by ring
    change U (WithLp.ofLp z).1 (tk + lk * (WithLp.ofLp z).2) -
        V (WithLp.ofLp w).1 (sk + lk * (WithLp.ofLp w).2) -
        (1 / 2 : ℝ) * (⟪A d₀, d₀⟫_ℝ +
          2 * (⟪p1k, (WithLp.ofLp z).1 - xk⟫_ℝ + ⟪p2k, (WithLp.ofLp w).1 - yk⟫_ℝ) + ⟪A d, d⟫_ℝ) -
        g (tk + lk * (WithLp.ofLp z).2) -
        (γk / 2) * (tk + lk * (WithLp.ofLp z).2 - (sk + lk * (WithLp.ofLp w).2)) ^ 2 -
        ‖(WithLp.ofLp z).1 - x₀‖ ^ 4 - ‖(WithLp.ofLp w).1 - y₀‖ ^ 4 -
        (tk + lk * (WithLp.ofLp z).2 - t₀) ^ 4 - (sk + lk * (WithLp.ofLp w).2 - t₀) ^ 4 ≤
      U xk tk - V yk sk - (1 / 2 : ℝ) * ⟪A d₀, d₀⟫_ℝ - g tk - (γk / 2) * (tk - sk) ^ 2 -
        ‖xk - x₀‖ ^ 4 - ‖yk - y₀‖ ^ 4 - (tk - t₀) ^ 4 - (sk - t₀) ^ 4 at hm
    rw [hmul2, ht_exp] at hm
    linarith only [hm]
  have hK1' : closedBall zh (r / 2) ⊆ Ω₁' := fun z hz ↦ by
    have h := st_sub_closedBall (st_rescale_mem_closedBall hlk hlk_le hp₁ hz)
    exact ⟨hK₁ h.1, hK_I h.2⟩
  have hK2' : closedBall wh (r / 2) ⊆ Ω₂' := fun w hw ↦ by
    have h := st_sub_closedBall (st_rescale_mem_closedBall hlk hlk_le hp₂ hw)
    exact ⟨hK₂ h.1, hK_I h.2⟩
  obtain ⟨Xt, Yt, hXt_jet, hYt_jet, hquad_st⟩ := crandall_ishii_general hΩ₁' hΩ₂' hu1_c hv1_c
    (parabolicCouplingOp_isSymmetric hA εk) hτ (half_pos hr) hK1' hK2' hmax_st
  set inlH : H →L[ℝ] ST :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ H ℝ)
  set prH : ST →L[ℝ] H := WithLp.fstL 2 ℝ H ℝ
  set Xk : H →L[ℝ] H := prH.comp (Xt.comp inlH); set Yk : H →L[ℝ] H := prH.comp (Yt.comp inlH)
  have hquad_k : ∀ ξ η : H,
      -(τ + max ‖A‖ (2 * εk)) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤ ⟪Xk ξ, ξ⟫_ℝ - ⟪Yk η, η⟫_ℝ ∧
      ⟪Xk ξ, ξ⟫_ℝ - ⟪Yk η, η⟫_ℝ ≤
        ⟪A (WithLp.toLp 2 (ξ, η)), WithLp.toLp 2 (ξ, η)⟫_ℝ +
          τ⁻¹ * ‖A (WithLp.toLp 2 (ξ, η))‖ ^ 2 := fun ξ η ↦ by
    have hq := hquad_st (WithLp.toLp 2 (ξ, 0)) (WithLp.toLp 2 (η, 0))
    have hX_in : ⟪Xk ξ, ξ⟫_ℝ = ⟪Xt (WithLp.toLp 2 (ξ, 0)), WithLp.toLp 2 (ξ, 0)⟫_ℝ := by
      change ⟪(WithLp.ofLp (Xt (WithLp.toLp 2 (ξ, 0)))).1, ξ⟫_ℝ = _
      rw [WithLp.prod_inner_apply]; simp
    have hY_in : ⟪Yk η, η⟫_ℝ = ⟪Yt (WithLp.toLp 2 (η, 0)), WithLp.toLp 2 (η, 0)⟫_ℝ := by
      change ⟪(WithLp.ofLp (Yt (WithLp.toLp 2 (η, 0)))).1, η⟫_ℝ = _
      rw [WithLp.prod_inner_apply]; simp
    rw [← hX_in, ← hY_in] at hq
    have hpc_in : ⟪parabolicCouplingOp A εk (WithLp.toLp 2 (WithLp.toLp 2 (ξ, 0),
          WithLp.toLp 2 (η, 0))), WithLp.toLp 2 (WithLp.toLp 2 (ξ, 0), WithLp.toLp 2 (η, 0))⟫_ℝ =
        ⟪A (WithLp.toLp 2 (ξ, η)), WithLp.toLp 2 (ξ, η)⟫_ℝ := by
      rw [parabolicCouplingOp_inner]; simp
    have hpc_n : ‖parabolicCouplingOp A εk (WithLp.toLp 2 (WithLp.toLp 2 (ξ, 0),
          WithLp.toLp 2 (η, 0)))‖ ^ 2 = ‖A (WithLp.toLp 2 (ξ, η))‖ ^ 2 := by
      rw [parabolicCouplingOp_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
        WithLp.prod_norm_sq_eq_of_L2]
      change ‖(WithLp.ofLp (A (WithLp.toLp 2 (ξ, η)))).1‖ ^ 2 + ‖εk * (0 - 0)‖ ^ 2 +
        (‖(WithLp.ofLp (A (WithLp.toLp 2 (ξ, η)))).2‖ ^ 2 + ‖εk * (0 - 0)‖ ^ 2) = _
      rw [show ‖A (WithLp.toLp 2 (ξ, η))‖ ^ 2 =
          ‖(WithLp.ofLp (A (WithLp.toLp 2 (ξ, η)))).1‖ ^ 2 +
            ‖(WithLp.ofLp (A (WithLp.toLp 2 (ξ, η)))).2‖ ^ 2 from
        WithLp.prod_norm_sq_eq_of_L2 _]
      simp
    have hξ0 : ‖WithLp.toLp 2 (ξ, (0 : ℝ))‖ ^ 2 = ‖ξ‖ ^ 2 := by
      rw [show ‖WithLp.toLp 2 (ξ, (0 : ℝ))‖ ^ 2 = ‖ξ‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 from
        WithLp.prod_norm_sq_eq_of_L2 _]; simp
    have hη0 : ‖WithLp.toLp 2 (η, (0 : ℝ))‖ ^ 2 = ‖η‖ ^ 2 := by
      rw [show ‖WithLp.toLp 2 (η, (0 : ℝ))‖ ^ 2 = ‖η‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 from
        WithLp.prod_norm_sq_eq_of_L2 _]; simp
    rw [hξ0, hη0, hpc_in, hpc_n] at hq
    have hnormA := norm_parabolicCouplingOp_le A (by positivity : 0 ≤ εk)
    exact ⟨le_trans (by nlinarith only [hnormA, sq_nonneg ‖ξ‖, sq_nonneg ‖η‖]) hq.1, hq.2⟩
  have h0st : (0 : ST) = WithLp.toLp 2 ((0 : H), (0 : ℝ)) := WithLp.ofLp_injective 2 rfl
  rw [h0st] at hXt_jet hYt_jet
  have hjet_u1 : ((0 : ℝ), (0 : H), Xk) ∈ closedParabolicUpperSemijet Ω₁ Ik1
      (fun x s ↦ Uk x (tk + lk * s) - ⟪p1k, x - xk⟫_ℝ - lk * bk * s) xk 0 :=
    mem_closedParabolicUpperSemijet_of_mem_closedUpperSemijet (E := H) (p := (0 : H))
      (b := (0 : ℝ)) hXt_jet
  have hjet_v1 : ((0 : ℝ), (0 : H), Yk) ∈ closedParabolicLowerSemijet Ω₂ Ik2
      (fun y s ↦ Vk y (sk + lk * s) + ⟪p2k, y - yk⟫_ℝ - lk * bk * s) yk 0 :=
    mem_closedParabolicLowerSemijet_of_mem_closedLowerSemijet (E := H) (p := (0 : H))
      (b := (0 : ℝ)) hYt_jet
  have hjet_Uk : (bk, p1k, Xk) ∈ closedParabolicUpperSemijet Ω₁ I Uk xk tk := by
    have h1 := (mem_closedParabolicUpperSemijet_add_affine_iff p1k xk (lk * bk) 0).mpr hjet_u1
    rw [zero_add, zero_add] at h1
    rw [show (fun x s ↦ (Uk x (tk + lk * s) - ⟪p1k, x - xk⟫_ℝ - lk * bk * s) +
        ⟪p1k, x - xk⟫_ℝ + lk * bk * (s - 0)) = fun x s ↦ Uk x (tk + lk * s) by ext x s; ring] at h1
    simpa using mem_closedParabolicUpperSemijet_of_time_rescale hlk h1
  have hjet_Vk : (bk, -p2k, Yk) ∈ closedParabolicLowerSemijet Ω₂ I Vk yk sk := by
    have h1 := (mem_closedParabolicLowerSemijet_add_affine_iff (-p2k) yk (lk * bk) 0).mpr hjet_v1
    rw [zero_add, zero_add] at h1
    rw [show (fun y s ↦ (Vk y (sk + lk * s) + ⟪p2k, y - yk⟫_ℝ - lk * bk * s) +
        ⟪-p2k, y - yk⟫_ℝ + lk * bk * (s - 0)) = fun y s ↦ Vk y (sk + lk * s) by
      ext y s; simp only [inner_neg_left]; ring] at h1
    simpa using mem_closedParabolicLowerSemijet_of_time_rescale hlk h1
  have hbk_bdd : |bk| ≤ L_t + 4 * r ^ 3 := by
    have hp2_cl : p₂ ∈ closedBall w₀ r :=
      ball_subset_closedBall (Metric.ball_subset_ball (by linarith : r / 2 ≤ r) hp₂)
    have hsk_int : sk ∈ interior I := by
      rw [hI.interior_eq]; exact hK_I (st_sub_closedBall hp2_cl).2
    refine abs_le_of_mem_closedParabolicLowerSemijet_of_time_lipschitz hsk_int (half_pos hr)
      hjet_Vk fun y hy s₁ hs₁ s₂ hs₂ ↦ ?_
    have hball2 : ‖p₂ - w₀‖ < r / 2 := by simpa [dist_eq_norm] using hp₂
    have hyk_dist : dist yk y₀ < r / 2 := by
      rw [dist_eq_norm]; exact (st_coord_le (p₂ - w₀)).1.trans_lt hball2
    have hsk_dist : |sk - t₀| < r / 2 := (st_coord_le (p₂ - w₀)).2.trans_lt hball2
    have hy_r : y ∈ closedBall y₀ r :=
      mem_closedBall.mpr <| (dist_triangle y yk y₀).trans (by linarith [mem_ball.mp hy])
    have hs1_r : |s₁ - t₀| < r := by
      have h1 : |s₁ - sk| < r / 2 := by simpa [mem_ball, Real.dist_eq] using hs₁
      linarith [abs_sub_le s₁ sk t₀]
    have hs2_r : |s₂ - t₀| < r := by
      have h2 : |s₂ - sk| < r / 2 := by simpa [mem_ball, Real.dist_eq] using hs₂
      linarith [abs_sub_le s₂ sk t₀]
    have hV_b := hV_lip y (hK₂ hy_r) s₁
      (hK_I (mem_closedBall.mpr (by rw [Real.dist_eq]; exact hs1_r.le))) s₂
      (hK_I (mem_closedBall.mpr (by rw [Real.dist_eq]; exact hs2_r.le)))
    have hpow4 : |(s₁ - t₀) ^ 4 - (s₂ - t₀) ^ 4| ≤ 4 * r ^ 3 * |s₁ - s₂| := by
      have hfac : (s₁ - t₀) ^ 4 - (s₂ - t₀) ^ 4 =
          (s₁ - s₂) * ((s₁ - t₀) + (s₂ - t₀)) * ((s₁ - t₀) ^ 2 + (s₂ - t₀) ^ 2) := by ring
      rw [hfac, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (s₁ - t₀) ^ 2 + (s₂ - t₀) ^ 2)]
      have ha : |(s₁ - t₀) + (s₂ - t₀)| ≤ 2 * r := (abs_add_le _ _).trans (by linarith)
      have hsq1 : (s₁ - t₀) ^ 2 ≤ r ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs1_r.le 2
      have hsq2 : (s₂ - t₀) ^ 2 ≤ r ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs2_r.le 2
      have hb : (s₁ - t₀) ^ 2 + (s₂ - t₀) ^ 2 ≤ 2 * r ^ 2 := by linarith
      have hprod : |(s₁ - t₀) + (s₂ - t₀)| * ((s₁ - t₀) ^ 2 + (s₂ - t₀) ^ 2) ≤ 4 * r ^ 3 :=
        (mul_le_mul ha hb (by positivity) (by positivity)).trans (by ring_nf; exact le_rfl)
      calc |s₁ - s₂| * |(s₁ - t₀) + (s₂ - t₀)| * ((s₁ - t₀) ^ 2 + (s₂ - t₀) ^ 2)
          = |s₁ - s₂| * (|(s₁ - t₀) + (s₂ - t₀)| * ((s₁ - t₀) ^ 2 + (s₂ - t₀) ^ 2)) := by ring
        _ ≤ |s₁ - s₂| * (4 * r ^ 3) := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
        _ = 4 * r ^ 3 * |s₁ - s₂| := by ring
    have hVk_sub : Vk y s₁ - Vk y s₂ = (V y s₁ - V y s₂) + ((s₁ - t₀) ^ 4 - (s₂ - t₀) ^ 4) := by
      change (V y s₁ + qy y + (s₁ - t₀) ^ 4) - (V y s₂ + qy y + (s₂ - t₀) ^ 4) = _; ring
    calc |Vk y s₁ - Vk y s₂| = |(V y s₁ - V y s₂) + ((s₁ - t₀) ^ 4 - (s₂ - t₀) ^ 4)| := by
          rw [hVk_sub]
      _ ≤ |V y s₁ - V y s₂| + |(s₁ - t₀) ^ 4 - (s₂ - t₀) ^ 4| := abs_add_le _ _
      _ ≤ (L_t + 4 * r ^ 3) * |s₁ - s₂| := by linarith only [hV_b, hpow4]
  have hjet_U : (bk + g' tk + 4 * (tk - t₀) ^ 3, p1k + ∇ qx xk, Xk + hessianOperator qx xk) ∈
      closedParabolicUpperSemijet Ω₁ I U xk tk := by
    have hg_pr := smooth_abs_props t₀ hδ (by positivity : 0 < εk)
    have hqt_d : ∀ s, HasDerivAt (fun r : ℝ ↦ g r + (r - t₀) ^ 4)
        (g' s + 4 * (s - t₀) ^ 3) s := fun s ↦ by
      have h4 : HasDerivAt (fun r : ℝ ↦ (r - t₀) ^ 4) (4 * (s - t₀) ^ 3) s := by
        convert (hasDerivAt_pow 4 (s - t₀)).comp s ((hasDerivAt_id s).sub_const t₀) using 1
        · rfl
        · norm_num
      exact (hg_pr.2.2.1 s).add h4
    have h1 := mem_closedParabolicUpperSemijet_add_smooth hjet_Uk hqx_p.1 hqt_d
      (hg_pr.2.2.2.1.add (by fun_prop))
    rw [show (fun x s ↦ Uk x s + qx x + (g s + (s - t₀) ^ 4)) = U by ext x s; simp only [Uk]; ring,
      ← add_assoc] at h1
    exact h1
  have hjet_V : (bk - 4 * (sk - t₀) ^ 3, -p2k - ∇ qy yk, Yk - hessianOperator qy yk) ∈
      closedParabolicLowerSemijet Ω₂ I V yk sk := by
    have hqt_d : ∀ s, HasDerivAt (fun r : ℝ ↦ -((r - t₀) ^ 4)) (-(4 * (s - t₀) ^ 3)) s := fun s ↦ by
      have h4 : HasDerivAt (fun r : ℝ ↦ (r - t₀) ^ 4) (4 * (s - t₀) ^ 3) s := by
        convert (hasDerivAt_pow 4 (s - t₀)).comp s ((hasDerivAt_id s).sub_const t₀) using 1
        · rfl
        · norm_num
      exact h4.neg
    have h1 := mem_closedParabolicLowerSemijet_add_smooth (g_x := -qy) hjet_Vk hqy_p.1.neg
      hqt_d (by fun_prop)
    have hgn : ∇ (-qy) yk = -∇ qy yk := TauCeti.gradient_neg
    have hhn : hessianOperator (-qy) yk = -hessianOperator qy yk := by
      rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
        show ∇ (-qy) = -(∇ qy) from funext fun _ ↦ TauCeti.gradient_neg, fderiv_neg]
    rw [hgn, hhn, show (fun y s ↦ Vk y s + (-qy) y + -(s - t₀) ^ 4) = V by
      ext y s; simp only [Vk, Pi.neg_apply]; ring,
      show bk + -(4 * (sk - t₀) ^ 3) = bk - 4 * (sk - t₀) ^ 3 by ring,
      show -p2k + -∇ qy yk = -p2k - ∇ qy yk by abel,
      show Yk + -hessianOperator qy yk = Yk - hessianOperator qy yk by abel] at h1
    exact h1
  have hmax_le : τ + max ‖A‖ (2 * εk) ≤ M := by
    have h2ε : 2 * εk ≤ 2 := by linarith only [hlk_le]
    have hmle : max ‖A‖ (2 * εk) ≤ ‖A‖ + 2 := max_le (by linarith only)
      (by linarith only [h2ε, norm_nonneg A])
    have hsum : τ + max ‖A‖ (2 * εk) ≤ τ + ‖A‖ + 2 := by linarith only [hmle]
    exact hsum.trans (le_max_left (τ + ‖A‖ + 2) (‖A‖ + τ⁻¹ * ‖A‖ ^ 2))
  have hA_le_M : ∀ v : WithLp 2 (H × H), ⟪A v, v⟫_ℝ + τ⁻¹ * ‖A v‖ ^ 2 ≤ M * ‖v‖ ^ 2 := fun v ↦ by
    have h1 := (abs_le.mp (abs_inner_le_opNorm_mul_sq_par A v)).2
    have h2 : ‖A v‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖v‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm v) 2
    have h3 : ‖A‖ + τ⁻¹ * ‖A‖ ^ 2 ≤ M := le_max_right _ _
    have h2' : τ⁻¹ * ‖A v‖ ^ 2 ≤ (τ⁻¹ * ‖A‖ ^ 2) * ‖v‖ ^ 2 := by
      calc τ⁻¹ * ‖A v‖ ^ 2 ≤ τ⁻¹ * (‖A‖ ^ 2 * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hτ.le)
        _ = (τ⁻¹ * ‖A‖ ^ 2) * ‖v‖ ^ 2 := by ring
    have h3' : (‖A‖ + τ⁻¹ * ‖A‖ ^ 2) * ‖v‖ ^ 2 ≤ M * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖v‖)
    linarith only [h1, h2', h3']
  have hXk_op : ‖Xk‖ ≤ M := opNorm_le_of_isSymmetric_quad
    (mem_closedParabolicUpperSemijet_iff.mp hjet_Uk).2.2.1 hM_nn fun v ↦ by
      have hq := hquad_k v 0
      have hup := hA_le_M (WithLp.toLp 2 (v, (0 : H)))
      have hnsq : ‖WithLp.toLp 2 (v, (0 : H))‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [show ‖WithLp.toLp 2 (v, (0 : H))‖ ^ 2 = ‖v‖ ^ 2 + ‖(0 : H)‖ ^ 2 from
          WithLp.prod_norm_sq_eq_of_L2 _]; simp
      rw [hnsq] at hup
      rw [map_zero, inner_zero_left, sub_zero, norm_zero, zero_pow two_ne_zero, add_zero] at hq
      have hlow : -(M * ‖v‖ ^ 2) ≤ -(τ + max ‖A‖ (2 * εk)) * ‖v‖ ^ 2 := by
        nlinarith only [hmax_le, sq_nonneg ‖v‖]
      exact abs_le.mpr ⟨hlow.trans hq.1, hq.2.trans hup⟩
  have hYk_op : ‖Yk‖ ≤ M := opNorm_le_of_isSymmetric_quad
    (mem_closedParabolicLowerSemijet_iff.mp hjet_Vk).2.2.1 hM_nn fun w ↦ by
      have hq := hquad_k 0 w
      have hup := hA_le_M (WithLp.toLp 2 ((0 : H), w))
      have hnsq : ‖WithLp.toLp 2 ((0 : H), w)‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [show ‖WithLp.toLp 2 ((0 : H), w)‖ ^ 2 = ‖(0 : H)‖ ^ 2 + ‖w‖ ^ 2 from
          WithLp.prod_norm_sq_eq_of_L2 _]; simp
      rw [hnsq] at hup
      rw [map_zero, inner_zero_left, zero_sub, norm_zero, zero_pow two_ne_zero, zero_add] at hq
      have hhigh : -(τ + max ‖A‖ (2 * εk)) * ‖w‖ ^ 2 ≥ -(M * ‖w‖ ^ 2) := by
        nlinarith only [hmax_le, sq_nonneg ‖w‖]
      exact abs_le.mpr ⟨by linarith only [hq.2, hup], by linarith only [hq.1, hhigh]⟩
  exact ⟨bk, Xk, Yk, hbk_bdd, hXk_op, hYk_op, hjet_U, hjet_V, hquad_k⟩

private lemma parabolic_crandall_ishii_delta [FiniteDimensional ℝ H]
    {Ω₁ Ω₂ : Set H} {I : Set ℝ} (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (hI : IsOpen I)
    {U V : H → ℝ → ℝ}
    (hU : ContinuousOn (Function.uncurry U) (Ω₁ ×ˢ I))
    (hV : ContinuousOn (Function.uncurry V) (Ω₂ ×ˢ I))
    {L_t : ℝ} (hV_lip : ∀ y ∈ Ω₂, ∀ s₁ ∈ I, ∀ s₂ ∈ I, |V y s₁ - V y s₂| ≤ L_t * |s₁ - s₂|)
    {A : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)} (hA : A.IsSymmetric)
    {τ δ r : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (hr : 0 < r) {x₀ y₀ : H} {t₀ : ℝ}
    (hK₁ : closedBall x₀ r ⊆ Ω₁) (hK₂ : closedBall y₀ r ⊆ Ω₂) (hK_I : closedBall t₀ r ⊆ I)
    (hmax : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall y₀ r, ∀ t ∈ closedBall t₀ r,
      U x t - V y t - (1 / 2 : ℝ) *
          ⟪A (WithLp.toLp 2 (x - x₀, y - y₀)), WithLp.toLp 2 (x - x₀, y - y₀)⟫_ℝ -
          δ * |t - t₀| ≤ U x₀ t₀ - V y₀ t₀) :
    let M : ℝ := max (τ + ‖A‖ + 2) (‖A‖ + τ⁻¹ * ‖A‖ ^ 2)
    ∃ (b d : ℝ) (X Y : H →L[ℝ] H),
      |d| ≤ δ ∧ |b| ≤ L_t ∧ ‖X‖ ≤ M ∧ ‖Y‖ ≤ M ∧
      (b + d, (0 : H), X) ∈ closedParabolicUpperSemijet Ω₁ I U x₀ t₀ ∧
      (b, (0 : H), Y) ∈ closedParabolicLowerSemijet Ω₂ I V y₀ t₀ ∧
      ∀ ξ η : H,
        -(τ + ‖A‖) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤ ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ∧
        ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ≤
          ⟪A (WithLp.toLp 2 (ξ, η)), WithLp.toLp 2 (ξ, η)⟫_ℝ +
            τ⁻¹ * ‖A (WithLp.toLp 2 (ξ, η))‖ ^ 2 := by
  intro M
  set ST := WithLp 2 (H × ℝ)
  set z₀ : ST := WithLp.toLp 2 (x₀, t₀); set w₀ : ST := WithLp.toLp 2 (y₀, t₀)
  set Kz : Set ST := closedBall z₀ r; set Kw : Set ST := closedBall w₀ r
  have hofLp_c : Continuous (WithLp.ofLp (p := 2) : ST → H × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).continuous
  have hKz_Ω : Kz ⊆ (WithLp.ofLp (p := 2)) ⁻¹' (Ω₁ ×ˢ I) := fun z hz ↦
    ⟨hK₁ (st_sub_closedBall hz).1, hK_I (st_sub_closedBall hz).2⟩
  have hKw_Ω : Kw ⊆ (WithLp.ofLp (p := 2)) ⁻¹' (Ω₂ ×ˢ I) := fun w hw ↦
    ⟨hK₂ (st_sub_closedBall hw).1, hK_I (st_sub_closedBall hw).2⟩
  set g : ℕ → ℝ → ℝ := fun k t ↦ δ * Real.sqrt ((t - t₀) ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2)
  set g' : ℕ → ℝ → ℝ := fun k t ↦ δ * (t - t₀) / Real.sqrt ((t - t₀) ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2)
  set qx : H → ℝ := fun x ↦ ‖x - x₀‖ ^ 4; set qy : H → ℝ := fun y ↦ ‖y - y₀‖ ^ 4
  have hqx_p : ContDiff ℝ 2 qx ∧ ∇ qx x₀ = 0 ∧ hessianOperator qx x₀ = 0 :=
    contDiff_and_grad_hess_quartic_par x₀
  have hqy_p : ContDiff ℝ 2 qy ∧ ∇ qy y₀ = 0 ∧ hessianOperator qy y₀ = 0 :=
    contDiff_and_grad_hess_quartic_par y₀
  set Ψ₀ : ST × ST → ℝ := fun p ↦ U (WithLp.ofLp p.1).1 (WithLp.ofLp p.1).2 -
    V (WithLp.ofLp p.2).1 (WithLp.ofLp p.2).2 -
    (1 / 2 : ℝ) * ⟪A (WithLp.toLp 2 ((WithLp.ofLp p.1).1 - x₀, (WithLp.ofLp p.2).1 - y₀)),
      WithLp.toLp 2 ((WithLp.ofLp p.1).1 - x₀, (WithLp.ofLp p.2).1 - y₀)⟫_ℝ
  have hΨ₀_c : ContinuousOn Ψ₀ (Kz ×ˢ Kw) := by
    have hdiff_c : Continuous (fun p : ST × ST ↦
        WithLp.toLp 2 ((WithLp.ofLp p.1).1 - x₀, (WithLp.ofLp p.2).1 - y₀)) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.continuous.comp
        (((continuous_fst.comp hofLp_c).comp continuous_fst |>.sub continuous_const).prodMk
          ((continuous_fst.comp hofLp_c).comp continuous_snd |>.sub continuous_const))
    have hU1 : ContinuousOn (fun p : ST × ST ↦ U (WithLp.ofLp p.1).1 (WithLp.ofLp p.1).2)
        (Kz ×ˢ Kw) :=
      (hU.comp hofLp_c.continuousOn (fun _ hz ↦ hz) |>.mono hKz_Ω).comp
        continuous_fst.continuousOn (fun _ hp ↦ hp.1)
    have hV2 : ContinuousOn (fun p : ST × ST ↦ V (WithLp.ofLp p.2).1 (WithLp.ofLp p.2).2)
        (Kz ×ˢ Kw) :=
      (hV.comp hofLp_c.continuousOn (fun _ hw ↦ hw) |>.mono hKw_Ω).comp
        continuous_snd.continuousOn (fun _ hp ↦ hp.2)
    exact (hU1.sub hV2).sub
      ((continuous_const.mul ((A.continuous.comp hdiff_c).inner hdiff_c)).continuousOn)
  set Ψ : ℕ → ST × ST → ℝ := fun k p ↦ Ψ₀ p - g k (WithLp.ofLp p.1).2 -
    (((k : ℝ) + 1) / 2) * ((WithLp.ofLp p.1).2 - (WithLp.ofLp p.2).2) ^ 2 -
    qx (WithLp.ofLp p.1).1 - qy (WithLp.ofLp p.2).1 -
    ((WithLp.ofLp p.1).2 - t₀) ^ 4 - ((WithLp.ofLp p.2).2 - t₀) ^ 4
  have hK_comp : IsCompact (Kz ×ˢ Kw) :=
    (isCompact_closedBall z₀ r).prod (isCompact_closedBall w₀ r)
  have hK_ne : (Kz ×ˢ Kw).Nonempty :=
    ⟨(z₀, w₀), mem_closedBall_self hr.le, mem_closedBall_self hr.le⟩
  have hmax_ex : ∀ k : ℕ, ∃ p ∈ Kz ×ˢ Kw, ∀ q ∈ Kz ×ˢ Kw, Ψ k q ≤ Ψ k p := fun k ↦ by
    have ht1 : Continuous (fun p : ST × ST ↦ (WithLp.ofLp p.1).2) :=
      (continuous_snd.comp hofLp_c).comp continuous_fst
    have ht2 : Continuous (fun p : ST × ST ↦ (WithLp.ofLp p.2).2) :=
      (continuous_snd.comp hofLp_c).comp continuous_snd
    have hΨk_c : ContinuousOn (Ψ k) (Kz ×ˢ Kw) :=
      (((((hΨ₀_c.sub (continuous_const.mul (((ht1.sub continuous_const).pow 2).add
          continuous_const).sqrt).continuousOn).sub
        (continuous_const.mul ((ht1.sub ht2).pow 2)).continuousOn).sub
        (hqx_p.1.continuous.comp ((continuous_fst.comp hofLp_c).comp continuous_fst)).continuousOn
        ).sub
        (hqy_p.1.continuous.comp ((continuous_fst.comp hofLp_c).comp continuous_snd)).continuousOn
        ).sub ((ht1.sub continuous_const).pow 4).continuousOn).sub
        ((ht2.sub continuous_const).pow 4).continuousOn
    obtain ⟨p, hp, hpm⟩ := hK_comp.exists_isMaxOn hK_ne hΨk_c
    exact ⟨p, hp, fun q hq ↦ hpm hq⟩
  choose ps hps_mem hps_max using hmax_ex
  obtain ⟨⟨zb, wb⟩, hzw_mem, σ, hσ_mono, hσ_lim⟩ := hK_comp.tendsto_subseq hps_mem
  obtain ⟨p₀, -, hC₀⟩ := hK_comp.exists_isMaxOn hK_ne hΨ₀_c
  set C₀ : ℝ := Ψ₀ p₀
  have hΨ_at0 : ∀ k, Ψ k (z₀, w₀) = U x₀ t₀ - V y₀ t₀ - δ * (1 / ((k : ℝ) + 1)) := fun k ↦ by
    have hg0 := (smooth_abs_props t₀ hδ (by positivity : 0 < 1 / ((k : ℝ) + 1))).1
    have h00 : WithLp.toLp 2 ((0 : H), (0 : H)) = 0 := WithLp.ofLp_injective 2 rfl
    simp only [Ψ, Ψ₀, z₀, w₀, qx, qy, g, sub_self, norm_zero, zero_pow (by norm_num : 4 ≠ 0),
      zero_pow two_ne_zero, h00, map_zero, inner_zero_left, mul_zero, sub_zero]
    rw [← zero_pow two_ne_zero, ← sub_self t₀, hg0]
  have hzw_eq : (zb, wb) = (z₀, w₀) := by
    have hts_sq : ∀ j, ((WithLp.ofLp (ps (σ j)).1).2 - (WithLp.ofLp (ps (σ j)).2).2) ^ 2 ≤
        2 * (C₀ - (U x₀ t₀ - V y₀ t₀) + δ) / ((σ j : ℝ) + 1) := fun j ↦ by
      have hle := hps_max (σ j) (z₀, w₀) ⟨mem_closedBall_self hr.le, mem_closedBall_self hr.le⟩
      rw [hΨ_at0] at hle
      have hC : Ψ₀ (ps (σ j)) ≤ C₀ := hC₀ (hps_mem (σ j))
      have hg_nn : 0 ≤ g (σ j) (WithLp.ofLp (ps (σ j)).1).2 :=
        mul_nonneg hδ.le (Real.sqrt_nonneg _)
      have hη_le : 1 / ((σ j : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hmul_le : (((σ j : ℝ) + 1) / 2) *
          ((WithLp.ofLp (ps (σ j)).1).2 - (WithLp.ofLp (ps (σ j)).2).2) ^ 2 ≤
          C₀ - (U x₀ t₀ - V y₀ t₀) + δ := by
        simp only [Ψ, qx, qy] at hle
        nlinarith [pow_nonneg (norm_nonneg ((WithLp.ofLp (ps (σ j)).1).1 - x₀)) 4,
          pow_nonneg (norm_nonneg ((WithLp.ofLp (ps (σ j)).2).1 - y₀)) 4,
          show 0 ≤ ((WithLp.ofLp (ps (σ j)).1).2 - t₀) ^ 4 by positivity,
          show 0 ≤ ((WithLp.ofLp (ps (σ j)).2).2 - t₀) ^ 4 by positivity]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (σ j : ℝ) + 1)]; linarith
    have hlim_ts := ((((continuous_snd.comp hofLp_c).comp continuous_fst).sub
        ((continuous_snd.comp hofLp_c).comp continuous_snd) |>.pow 2).tendsto (zb, wb)).comp hσ_lim
    have hlim_rhs : Tendsto (fun j ↦ 2 * (C₀ - (U x₀ t₀ - V y₀ t₀) + δ) / ((σ j : ℝ) + 1))
        atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.comp
        hσ_mono.tendsto_atTop).const_mul (2 * (C₀ - (U x₀ t₀ - V y₀ t₀) + δ))
    have hts0 : (WithLp.ofLp zb).2 = (WithLp.ofLp wb).2 :=
      sub_eq_zero.mp <| sq_eq_zero_iff.mp <| le_antisymm
        (le_of_tendsto_of_tendsto hlim_ts hlim_rhs (.of_forall hts_sq)) (sq_nonneg _)
    have hineq : ∀ j, U x₀ t₀ - V y₀ t₀ - δ * (1 / ((σ j : ℝ) + 1)) ≤
        Ψ₀ (ps (σ j)) - δ * |(WithLp.ofLp (ps (σ j)).1).2 - t₀| -
          qx (WithLp.ofLp (ps (σ j)).1).1 - qy (WithLp.ofLp (ps (σ j)).2).1 -
          ((WithLp.ofLp (ps (σ j)).1).2 - t₀) ^ 4 - ((WithLp.ofLp (ps (σ j)).2).2 - t₀) ^ 4 :=
      fun j ↦ by
        have hle := hps_max (σ j) (z₀, w₀) ⟨mem_closedBall_self hr.le, mem_closedBall_self hr.le⟩
        rw [hΨ_at0] at hle
        have hg_ge := (smooth_abs_props t₀ hδ (by positivity : 0 < 1 / ((σ j : ℝ) + 1))).2.1
          (WithLp.ofLp (ps (σ j)).1).2
        simp only [Ψ, g] at hle
        have hpen_nn : 0 ≤ (((σ j : ℝ) + 1) / 2) *
            ((WithLp.ofLp (ps (σ j)).1).2 - (WithLp.ofLp (ps (σ j)).2).2) ^ 2 := by positivity
        linarith
    have hlim_l : Tendsto (fun j ↦ U x₀ t₀ - V y₀ t₀ - δ * (1 / ((σ j : ℝ) + 1))) atTop
        (𝓝 (U x₀ t₀ - V y₀ t₀)) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ_mono.tendsto_atTop).const_mul δ)
    have hΨ₀_t : Tendsto (fun j ↦ Ψ₀ (ps (σ j))) atTop (𝓝 (Ψ₀ (zb, wb))) :=
      (hΨ₀_c.continuousWithinAt hzw_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hσ_lim
          (.of_forall fun j ↦ hps_mem (σ j)))
    have ht1_t :=
      (((continuous_snd.comp hofLp_c).comp continuous_fst).tendsto (zb, wb)).comp hσ_lim
    have ht2_t :=
      (((continuous_snd.comp hofLp_c).comp continuous_snd).tendsto (zb, wb)).comp hσ_lim
    have hx1_t :=
      (((continuous_fst.comp hofLp_c).comp continuous_fst).tendsto (zb, wb)).comp hσ_lim
    have hy2_t :=
      (((continuous_fst.comp hofLp_c).comp continuous_snd).tendsto (zb, wb)).comp hσ_lim
    have hlim_r := ((((hΨ₀_t.sub ((ht1_t.sub (tendsto_const_nhds (x := t₀))).abs.const_mul δ)).sub
      ((hqx_p.1.continuous.tendsto _).comp hx1_t)).sub
      ((hqy_p.1.continuous.tendsto _).comp hy2_t)).sub
      ((ht1_t.sub (tendsto_const_nhds (x := t₀))).pow 4)).sub
      ((ht2_t.sub (tendsto_const_nhds (x := t₀))).pow 4)
    have hlim_ineq := le_of_tendsto_of_tendsto hlim_l hlim_r (.of_forall hineq)
    have hmb := hmax (WithLp.ofLp zb).1 (st_sub_closedBall hzw_mem.1).1
      (WithLp.ofLp wb).1 (st_sub_closedBall hzw_mem.2).1
      (WithLp.ofLp zb).2 (st_sub_closedBall hzw_mem.1).2
    simp only [Ψ₀, Function.comp_apply] at hlim_ineq; rw [hts0] at hmb hlim_ineq
    have hsum0 : ‖(WithLp.ofLp zb).1 - x₀‖ ^ 4 + ‖(WithLp.ofLp wb).1 - y₀‖ ^ 4 +
        ((WithLp.ofLp wb).2 - t₀) ^ 4 + ((WithLp.ofLp wb).2 - t₀) ^ 4 ≤ 0 := by
      simp only [qx, qy] at hlim_ineq; linarith
    have hx0 : (WithLp.ofLp zb).1 = x₀ := sub_eq_zero.mp <| norm_eq_zero.mp <|
      eq_zero_of_pow_eq_zero (n := 4) (le_antisymm (by
        linarith [pow_nonneg (norm_nonneg ((WithLp.ofLp wb).1 - y₀)) 4,
          show (0 : ℝ) ≤ ((WithLp.ofLp wb).2 - t₀) ^ 4 by positivity])
        (pow_nonneg (norm_nonneg _) 4))
    have hy0 : (WithLp.ofLp wb).1 = y₀ := sub_eq_zero.mp <| norm_eq_zero.mp <|
      eq_zero_of_pow_eq_zero (n := 4) (le_antisymm (by
        linarith [pow_nonneg (norm_nonneg ((WithLp.ofLp zb).1 - x₀)) 4,
          show (0 : ℝ) ≤ ((WithLp.ofLp wb).2 - t₀) ^ 4 by positivity])
        (pow_nonneg (norm_nonneg _) 4))
    have ht0 : (WithLp.ofLp wb).2 = t₀ := sub_eq_zero.mp <| eq_zero_of_pow_eq_zero (n := 4)
      (le_antisymm (by
        linarith [pow_nonneg (norm_nonneg ((WithLp.ofLp zb).1 - x₀)) 4,
          pow_nonneg (norm_nonneg ((WithLp.ofLp wb).1 - y₀)) 4,
          show (0 : ℝ) ≤ ((WithLp.ofLp wb).2 - t₀) ^ 4 by positivity]) (by positivity))
    exact Prod.ext (WithLp.ofLp_injective 2 (Prod.ext hx0 (hts0.trans ht0)))
      (WithLp.ofLp_injective 2 (Prod.ext hy0 ht0))
  rw [hzw_eq] at hσ_lim
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp
    ((((continuous_fst.tendsto _).comp hσ_lim).eventually (ball_mem_nhds z₀ (half_pos hr))).and
     (((continuous_snd.tendsto _).comp hσ_lim).eventually (ball_mem_nhds w₀ (half_pos hr))))
  have hstep : ∀ m : ℕ,
      let k := σ (m + J₀)
      let xk := (WithLp.ofLp (ps k).1).1; let tk := (WithLp.ofLp (ps k).1).2
      let yk := (WithLp.ofLp (ps k).2).1; let sk := (WithLp.ofLp (ps k).2).2
      let εk : ℝ := 1 / ((k : ℝ) + 1)
      ∃ (bk : ℝ) (Xk Yk : H →L[ℝ] H),
        |bk| ≤ L_t + 4 * r ^ 3 ∧ ‖Xk‖ ≤ M ∧ ‖Yk‖ ≤ M ∧
        (bk + g' k tk + 4 * (tk - t₀) ^ 3,
          (WithLp.ofLp (A (WithLp.toLp 2 (xk - x₀, yk - y₀)))).1 + ∇ qx xk,
          Xk + hessianOperator qx xk) ∈ closedParabolicUpperSemijet Ω₁ I U xk tk ∧
        (bk - 4 * (sk - t₀) ^ 3,
          -(WithLp.ofLp (A (WithLp.toLp 2 (xk - x₀, yk - y₀)))).2 - ∇ qy yk,
          Yk - hessianOperator qy yk) ∈ closedParabolicLowerSemijet Ω₂ I V yk sk ∧
        ∀ ξ η : H,
          -(τ + max ‖A‖ (2 * εk)) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤ ⟪Xk ξ, ξ⟫_ℝ - ⟪Yk η, η⟫_ℝ ∧
          ⟪Xk ξ, ξ⟫_ℝ - ⟪Yk η, η⟫_ℝ ≤
            ⟪A (WithLp.toLp 2 (ξ, η)), WithLp.toLp 2 (ξ, η)⟫_ℝ +
              τ⁻¹ * ‖A (WithLp.toLp 2 (ξ, η))‖ ^ 2 := fun m ↦ by
    have hball_m := hJ₀ (m + J₀) (Nat.le_add_left J₀ m)
    exact parabolic_delta_step hΩ₁ hΩ₂ hI hU hV hV_lip hA hτ hδ hr hK₁ hK₂ hK_I
      (σ (m + J₀)) hball_m.1 hball_m.2 fun q₁ hq₁ q₂ hq₂ ↦ hps_max (σ (m + J₀)) (q₁, q₂) ⟨hq₁, hq₂⟩
  choose bs Xs Ys hbs_b hXs_b hYs_b hjet_Us hjet_Vs hquad_ms using hstep
  set ds : ℕ → ℝ := fun m ↦ g' (σ (m + J₀)) (WithLp.ofLp (ps (σ (m + J₀))).1).2
  have hds_b : ∀ m, |ds m| ≤ δ := fun m ↦
    (smooth_abs_props t₀ hδ (by positivity : 0 < 1 / ((σ (m + J₀) : ℝ) + 1))).2.2.2.2 _
  obtain ⟨⟨⟨b, d⟩, ⟨X, Y⟩⟩, hbd_mem, φ, hφ_mono, hφ_lim⟩ :=
    (((isCompact_closedBall (0 : ℝ) (L_t + 4 * r ^ 3)).prod (isCompact_closedBall (0 : ℝ) δ)).prod
      ((isCompact_closedBall (0 : H →L[ℝ] H) M).prod
        (isCompact_closedBall (0 : H →L[ℝ] H) M))).tendsto_subseq
      (x := fun m ↦ ((bs m, ds m), (Xs m, Ys m))) fun m ↦
        ⟨⟨by simpa [mem_closedBall, dist_zero_right] using hbs_b m,
          by simpa [mem_closedBall, dist_zero_right] using hds_b m⟩,
         ⟨by simpa [mem_closedBall, dist_zero_right] using hXs_b m,
          by simpa [mem_closedBall, dist_zero_right] using hYs_b m⟩⟩
  have hb_lim := ((continuous_fst.comp continuous_fst).tendsto _).comp hφ_lim
  have hd_lim := ((continuous_snd.comp continuous_fst).tendsto _).comp hφ_lim
  have hX_lim := ((continuous_fst.comp continuous_snd).tendsto _).comp hφ_lim
  have hY_lim := ((continuous_snd.comp continuous_snd).tendsto _).comp hφ_lim
  set idx : ℕ → ℕ := fun j ↦ σ (φ j + J₀)
  have hidx_lim : Tendsto (fun j ↦ ps (idx j)) atTop (𝓝 (z₀, w₀)) :=
    hσ_lim.comp ((tendsto_add_atTop_nat J₀).comp hφ_mono.tendsto_atTop)
  have hxs_lim : Tendsto (fun j ↦ (WithLp.ofLp (ps (idx j)).1).1) atTop (𝓝 x₀) :=
    (((continuous_fst.comp hofLp_c).comp continuous_fst).tendsto (z₀, w₀)).comp hidx_lim
  have hts_lim : Tendsto (fun j ↦ (WithLp.ofLp (ps (idx j)).1).2) atTop (𝓝 t₀) :=
    (((continuous_snd.comp hofLp_c).comp continuous_fst).tendsto (z₀, w₀)).comp hidx_lim
  have hys_lim : Tendsto (fun j ↦ (WithLp.ofLp (ps (idx j)).2).1) atTop (𝓝 y₀) :=
    (((continuous_fst.comp hofLp_c).comp continuous_snd).tendsto (z₀, w₀)).comp hidx_lim
  have hss_lim : Tendsto (fun j ↦ (WithLp.ofLp (ps (idx j)).2).2) atTop (𝓝 t₀) :=
    (((continuous_snd.comp hofLp_c).comp continuous_snd).tendsto (z₀, w₀)).comp hidx_lim
  have hA_lim : Tendsto (fun j ↦ A (WithLp.toLp 2
      ((WithLp.ofLp (ps (idx j)).1).1 - x₀, (WithLp.ofLp (ps (idx j)).2).1 - y₀))) atTop (𝓝 0) := by
    have h0 : A (WithLp.toLp 2 (x₀ - x₀, y₀ - y₀)) = 0 := by
      rw [show WithLp.toLp 2 (x₀ - x₀, y₀ - y₀) = (0 : WithLp 2 (H × H)) from
        WithLp.ofLp_injective 2 (by simp), map_zero]
    rw [← h0]
    exact (A.continuous.tendsto _).comp
      (((WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.continuous.tendsto _).comp
        ((hxs_lim.sub tendsto_const_nhds).prodMk_nhds (hys_lim.sub tendsto_const_nhds)))
  have hA1_lim : Tendsto (fun j ↦ (WithLp.ofLp (A (WithLp.toLp 2
      ((WithLp.ofLp (ps (idx j)).1).1 - x₀, (WithLp.ofLp (ps (idx j)).2).1 - y₀)))).1)
      atTop (𝓝 0) :=
    ((continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ H H).continuous).tendsto 0).comp
      hA_lim
  have hA2_lim : Tendsto (fun j ↦ (WithLp.ofLp (A (WithLp.toLp 2
      ((WithLp.ofLp (ps (idx j)).1).1 - x₀, (WithLp.ofLp (ps (idx j)).2).1 - y₀)))).2)
      atTop (𝓝 0) :=
    ((continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ H H).continuous).tendsto 0).comp
      hA_lim
  have hqx_h_lim : Tendsto (fun j ↦ hessianOperator qx (WithLp.ofLp (ps (idx j)).1).1)
      atTop (𝓝 0) := by
    rw [← hqx_p.2.2]
    exact ((hqx_p.1.contDiff_hessianOperator (m := 0) (by norm_num)).continuous.tendsto x₀).comp
      hxs_lim
  have hqy_h_lim : Tendsto (fun j ↦ hessianOperator qy (WithLp.ofLp (ps (idx j)).2).1)
      atTop (𝓝 0) := by
    rw [← hqy_p.2.2]
    exact ((hqy_p.1.contDiff_hessianOperator (m := 0) (by norm_num)).continuous.tendsto y₀).comp
      hys_lim
  have hjet_U0 : (b + d, (0 : H), X) ∈ closedParabolicUpperSemijet Ω₁ I U x₀ t₀ :=
    mem_closedParabolicUpperSemijet_of_tendsto (hK₁ (mem_closedBall_self hr.le))
      (hK_I (mem_closedBall_self hr.le)) (fun j ↦ hjet_Us (φ j)) hxs_lim hts_lim
      ((hU.continuousAt ((hΩ₁.prod hI).mem_nhds ⟨hK₁ (mem_closedBall_self hr.le),
        hK_I (mem_closedBall_self hr.le)⟩)).tendsto.comp (hxs_lim.prodMk_nhds hts_lim))
      (by
        simpa [ds, idx] using
          (hb_lim.add hd_lim).add
            (((hts_lim.sub (tendsto_const_nhds (x := t₀))).pow 3).const_mul 4))
      (by
        simpa [hqx_p.2.1] using
          hA1_lim.add (((hqx_p.1.continuous_gradient (by norm_num)).tendsto x₀).comp hxs_lim))
      (by simpa using hX_lim.add hqx_h_lim)
  have hjet_V0 : (b, (0 : H), Y) ∈ closedParabolicLowerSemijet Ω₂ I V y₀ t₀ :=
    mem_closedParabolicLowerSemijet_of_tendsto (hK₂ (mem_closedBall_self hr.le))
      (hK_I (mem_closedBall_self hr.le)) (fun j ↦ hjet_Vs (φ j)) hys_lim hss_lim
      ((hV.continuousAt ((hΩ₂.prod hI).mem_nhds ⟨hK₂ (mem_closedBall_self hr.le),
        hK_I (mem_closedBall_self hr.le)⟩)).tendsto.comp (hys_lim.prodMk_nhds hss_lim))
      (by
        simpa [idx] using
          hb_lim.sub (((hss_lim.sub (tendsto_const_nhds (x := t₀))).pow 3).const_mul 4))
      (by
        simpa [hqy_p.2.1] using
          hA2_lim.neg.sub (((hqy_p.1.continuous_gradient (by norm_num)).tendsto y₀).comp hys_lim))
      (by simpa using hY_lim.sub hqy_h_lim)
  have hb_tight : |b| ≤ L_t :=
    abs_le_of_mem_closedParabolicLowerSemijet_of_time_lipschitz
      (by rw [hI.interior_eq]; exact hK_I (mem_closedBall_self hr.le)) hr hjet_V0
      fun y hy s₁ hs₁ s₂ hs₂ ↦ hV_lip y (hK₂ (ball_subset_closedBall hy)) s₁
        (hK_I (ball_subset_closedBall hs₁)) s₂ (hK_I (ball_subset_closedBall hs₂))
  refine ⟨b, d, X, Y, by simpa [mem_closedBall, dist_zero_right] using hbd_mem.1.2, hb_tight,
    by simpa [mem_closedBall, dist_zero_right] using hbd_mem.2.1,
    by simpa [mem_closedBall, dist_zero_right] using hbd_mem.2.2, hjet_U0, hjet_V0, fun ξ η ↦ ?_⟩
  have hlim_q : Tendsto (fun j ↦ ⟪Xs (φ j) ξ, ξ⟫_ℝ - ⟪Ys (φ j) η, η⟫_ℝ) atTop
      (𝓝 (⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ)) :=
    ((((ContinuousLinearMap.apply ℝ H ξ).continuous.tendsto X).comp hX_lim).inner
      tendsto_const_nhds).sub
      ((((ContinuousLinearMap.apply ℝ H η).continuous.tendsto Y).comp hY_lim).inner
        tendsto_const_nhds)
  have hlim_l : Tendsto (fun j ↦ -(τ + max ‖A‖ (2 * (1 / ((idx j : ℝ) + 1)))) *
      (‖ξ‖ ^ 2 + ‖η‖ ^ 2)) atTop (𝓝 (-(τ + ‖A‖) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2))) := by
    have hε0 : Tendsto (fun j ↦ (2 : ℝ) * (1 / ((idx j : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (hσ_mono.tendsto_atTop.comp ((tendsto_add_atTop_nat J₀).comp
          hφ_mono.tendsto_atTop))).const_mul (2 : ℝ)
    have hmax_lim : Tendsto (fun j ↦ max ‖A‖ (2 * (1 / ((idx j : ℝ) + 1)))) atTop (𝓝 ‖A‖) := by
      simpa [max_eq_left (norm_nonneg A)] using (tendsto_const_nhds (x := ‖A‖)).max hε0
    exact (tendsto_const_nhds.add hmax_lim).neg.mul tendsto_const_nhds
  exact ⟨le_of_tendsto_of_tendsto hlim_l hlim_q (.of_forall fun j ↦ (hquad_ms (φ j) ξ η).1),
    le_of_tendsto hlim_q (.of_forall fun j ↦ (hquad_ms (φ j) ξ η).2)⟩

/-- **Parabolic Crandall–Ishii Theorem on Sums** (Crandall–Ishii–Lions Theorem 8.3): on a
finite-dimensional real inner product space `H`, if `Ω₁, Ω₂ ⊆ H` and `I ⊆ ℝ` are open, `u, v` are
continuous on `Ω₁ ×ˢ I` and `Ω₂ ×ˢ I` with `v` uniformly Lipschitz in time on `Ω₂ ×ˢ I`, `φ` is
`C²` at `(x₀, y₀)` with spatial Hessian `A = hessianOperator φ (x₀, y₀)`, `ψ` has derivative `dψ`
at `t₀`, and `(x, y, t) ↦ u x t - v y t - φ (x, y) - ψ t` attains a local maximum on
`Ω₁ ×ˢ Ω₂ ×ˢ I` at `(x₀, y₀, t₀)`, then for every `τ > 0` there exist `b₁, b₂ : ℝ` and symmetric
`X, Y : H →L[ℝ] H` with `b₁ - b₂ = dψ`,
`(b₁, grad_x φ, X) ∈ closedParabolicUpperSemijet Ω₁ I u x₀ t₀`,
`(b₂, -grad_y φ, Y) ∈ closedParabolicLowerSemijet Ω₂ I v y₀ t₀`, and
`-(τ + ‖A‖) (‖ξ‖² + ‖η‖²) ≤ ⟪X ξ, ξ⟫ - ⟪Y η, η⟫ ≤ ⟪(A + τ⁻¹ A²) (ξ, η), (ξ, η)⟫`. -/
theorem parabolic_crandall_ishii [FiniteDimensional ℝ H]
    {Ω₁ Ω₂ : Set H} {I : Set ℝ} (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (hI : IsOpen I)
    {u v : H → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Ω₁ ×ˢ I))
    (hv : ContinuousOn (Function.uncurry v) (Ω₂ ×ˢ I))
    {L_t : ℝ} (hv_lip : ∀ y ∈ Ω₂, ∀ s₁ ∈ I, ∀ s₂ ∈ I, |v y s₁ - v y s₂| ≤ L_t * |s₁ - s₂|)
    {φ : WithLp 2 (H × H) → ℝ} {ψ : ℝ → ℝ} {x₀ y₀ : H} {t₀ dψ τ : ℝ}
    (hx₀ : x₀ ∈ Ω₁) (hy₀ : y₀ ∈ Ω₂) (ht₀ : t₀ ∈ I) (hτ : 0 < τ)
    (hφ : ContDiffAt ℝ 2 φ (WithLp.toLp 2 (x₀, y₀)))
    (hψ : HasDerivAt ψ dψ t₀)
    (hmax : IsLocalMaxOn
      (fun z : H × H × ℝ ↦
        u z.1 z.2.2 - v z.2.1 z.2.2 - φ (WithLp.toLp 2 (z.1, z.2.1)) - ψ z.2.2)
      (Ω₁ ×ˢ Ω₂ ×ˢ I) (x₀, y₀, t₀)) :
    let z₀ : WithLp 2 (H × H) := WithLp.toLp 2 (x₀, y₀)
    let A : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) := hessianOperator φ z₀
    ∃ (b₁ b₂ : ℝ) (X Y : H →L[ℝ] H),
      b₁ - b₂ = dψ ∧
      (b₁, (WithLp.ofLp (∇ φ z₀)).1, X) ∈ closedParabolicUpperSemijet Ω₁ I u x₀ t₀ ∧
      (b₂, -(WithLp.ofLp (∇ φ z₀)).2, Y) ∈ closedParabolicLowerSemijet Ω₂ I v y₀ t₀ ∧
      ∀ ξ η : H,
        -(τ + ‖A‖) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤ ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ∧
        ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ≤
          ⟪(A + τ⁻¹ • (A.comp A)) (WithLp.toLp 2 (ξ, η)), WithLp.toLp 2 (ξ, η)⟫_ℝ := by
  intro z₀ A
  set px : H := (WithLp.ofLp (∇ φ z₀)).1; set py : H := (WithLp.ofLp (∇ φ z₀)).2
  have hA : A.IsSymmetric := hφ.isSelfAdjoint_hessianOperator.isSymmetric
  have hφ_jet : (∇ φ z₀, A) ∈ upperSemijet univ φ z₀ :=
    mem_upperSemijet_of_touchesFromAboveOn hφ
      (touchesFromAboveOn_iff.mpr ⟨mem_univ z₀, rfl, .of_forall fun _ ↦ le_rfl⟩)
  have hψ_o : (fun t ↦ ψ t - ψ t₀ - (t - t₀) * dψ) =o[𝓝 t₀] (fun t ↦ t - t₀) := by
    simpa [smul_eq_mul] using hasDerivAt_iff_isLittleO.mp hψ
  set M : ℝ := max (τ + ‖A‖ + 2) (‖A‖ + τ⁻¹ * ‖A‖ ^ 2)
  have hstep_n : ∀ n : ℕ,
      let δ : ℝ := 1 / ((n : ℝ) + 1)
      ∃ (b d : ℝ) (X Y : H →L[ℝ] H),
        |d| ≤ δ ∧ |b| ≤ L_t ∧ ‖X‖ ≤ M ∧ ‖Y‖ ≤ M ∧
        (b + d + dψ, px, X + δ • ContinuousLinearMap.id ℝ H) ∈
          closedParabolicUpperSemijet Ω₁ I u x₀ t₀ ∧
        (b, -py, Y - δ • ContinuousLinearMap.id ℝ H) ∈
          closedParabolicLowerSemijet Ω₂ I v y₀ t₀ ∧
        ∀ ξ η : H,
          -(τ + ‖A‖) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤ ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ∧
          ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ≤
            ⟪A (WithLp.toLp 2 (ξ, η)), WithLp.toLp 2 (ξ, η)⟫_ℝ +
              τ⁻¹ * ‖A (WithLp.toLp 2 (ξ, η))‖ ^ 2 := fun n ↦ by
    intro δ; have hδ : 0 < δ := by positivity
    have hloc_nhds : ∀ᶠ z : H × H × ℝ in 𝓝 (x₀, y₀, t₀),
        u z.1 z.2.2 - v z.2.1 z.2.2 - φ (WithLp.toLp 2 (z.1, z.2.1)) - ψ z.2.2 ≤
          u x₀ t₀ - v y₀ t₀ - φ z₀ - ψ t₀ := by
      rw [← (hΩ₁.prod (hΩ₂.prod hI)).nhdsWithin_eq ⟨hx₀, hy₀, ht₀⟩]; exact hmax
    have hφ_ev : ∀ᶠ z : WithLp 2 (H × H) in 𝓝 z₀,
        φ z ≤ φ z₀ + ⟪∇ φ z₀, z - z₀⟫_ℝ + (1 / 2 : ℝ) * ⟪A (z - z₀), z - z₀⟫_ℝ +
          (δ / 2) * ‖z - z₀‖ ^ 2 := by
      have h := (mem_upperSemijet_iff.mp hφ_jet).2.2 (δ / 2) (half_pos hδ)
      rwa [nhdsWithin_univ] at h
    have hψ_ev : ∀ᶠ t in 𝓝 t₀, ψ t ≤ ψ t₀ + dψ * (t - t₀) + δ * |t - t₀| :=
      (hψ_o.bound hδ).mono fun t ht ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at ht
        have h2 := (abs_le.mp ht).2; rw [mul_comm (t - t₀) dψ] at h2; linarith
    have hφ_ev' := (((WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).tendsto
      (x₀, y₀, t₀)).eventually hφ_ev
    have hψ_ev' := ((continuous_snd.comp continuous_snd).tendsto (x₀, y₀, t₀)).eventually hψ_ev
    have hopen_ev : ∀ᶠ z : H × H × ℝ in 𝓝 (x₀, y₀, t₀), z ∈ Ω₁ ×ˢ Ω₂ ×ˢ I :=
      (hΩ₁.prod (hΩ₂.prod hI)).mem_nhds ⟨hx₀, hy₀, ht₀⟩
    obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.mp
      (hopen_ev.and (hloc_nhds.and (hφ_ev'.and hψ_ev')))
    set r : ℝ := R / 2; have hr : 0 < r := half_pos hR
    have hball_pt : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall y₀ r, ∀ t ∈ closedBall t₀ r,
        dist (x, y, t) (x₀, y₀, t₀) < R := fun x hx y hy t ht ↦ by
      rw [Prod.dist_eq, Prod.dist_eq]
      exact max_lt ((mem_closedBall.mp hx).trans_lt (half_lt_self hR))
        (max_lt ((mem_closedBall.mp hy).trans_lt (half_lt_self hR))
          ((mem_closedBall.mp ht).trans_lt (half_lt_self hR)))
    have hK₁ : closedBall x₀ r ⊆ Ω₁ := fun x hx ↦
      (hball (hball_pt x hx y₀ (mem_closedBall_self hr.le) t₀ (mem_closedBall_self hr.le))).1.1
    have hK₂ : closedBall y₀ r ⊆ Ω₂ := fun y hy ↦
      (hball (hball_pt x₀ (mem_closedBall_self hr.le) y hy t₀ (mem_closedBall_self hr.le))).1.2.1
    have hK_I : closedBall t₀ r ⊆ I := fun t ht ↦
      (hball (hball_pt x₀ (mem_closedBall_self hr.le) y₀ (mem_closedBall_self hr.le) t ht)).1.2.2
    set U : H → ℝ → ℝ := fun x t ↦ u x t - ⟪px, x - x₀⟫_ℝ - dψ * (t - t₀) - (δ / 2) * ‖x - x₀‖ ^ 2
    set V : H → ℝ → ℝ := fun y s ↦ v y s + ⟪py, y - y₀⟫_ℝ + (δ / 2) * ‖y - y₀‖ ^ 2
    have hU_c : ContinuousOn (Function.uncurry U) (Ω₁ ×ˢ I) := by
      have h1 : Continuous (fun z : H × ℝ ↦
          ⟪px, z.1 - x₀⟫_ℝ + dψ * (z.2 - t₀) + (δ / 2) * ‖z.1 - x₀‖ ^ 2) :=
        ((continuous_const.inner (continuous_fst.sub continuous_const)).add
          (continuous_const.mul (continuous_snd.sub continuous_const))).add
          (continuous_const.mul ((continuous_fst.sub continuous_const).norm.pow 2))
      convert hu.sub h1.continuousOn using 1; ext ⟨x, t⟩; simp [U]; ring
    have hV_c : ContinuousOn (Function.uncurry V) (Ω₂ ×ˢ I) := by
      have h1 : Continuous (fun z : H × ℝ ↦ ⟪py, z.1 - y₀⟫_ℝ + (δ / 2) * ‖z.1 - y₀‖ ^ 2) :=
        (continuous_const.inner (continuous_fst.sub continuous_const)).add
          (continuous_const.mul ((continuous_fst.sub continuous_const).norm.pow 2))
      convert hv.add h1.continuousOn using 1; ext ⟨y, s⟩; simp [V]; ring
    have hmax_UV : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall y₀ r, ∀ t ∈ closedBall t₀ r,
        U x t - V y t - (1 / 2 : ℝ) *
            ⟪A (WithLp.toLp 2 (x - x₀, y - y₀)), WithLp.toLp 2 (x - x₀, y - y₀)⟫_ℝ -
            δ * |t - t₀| ≤ U x₀ t₀ - V y₀ t₀ := fun x hx y hy t ht ↦ by
      obtain ⟨-, h1, h2, h3⟩ := hball (hball_pt x hx y hy t ht)
      have hdiff : WithLp.toLp 2 (x, y) - z₀ = WithLp.toLp 2 (x - x₀, y - y₀) :=
        WithLp.ofLp_injective 2 (by simp [z₀])
      have hin : ⟪∇ φ z₀, WithLp.toLp 2 (x - x₀, y - y₀)⟫_ℝ = ⟪px, x - x₀⟫_ℝ + ⟪py, y - y₀⟫_ℝ :=
        WithLp.prod_inner_apply (∇ φ z₀) _
      have hnsq : ‖WithLp.toLp 2 (x - x₀, y - y₀)‖ ^ 2 = ‖x - x₀‖ ^ 2 + ‖y - y₀‖ ^ 2 :=
        WithLp.prod_norm_sq_eq_of_L2 _
      change u x t - v y t - φ (WithLp.toLp 2 (x, y)) - ψ t ≤ u x₀ t₀ - v y₀ t₀ - φ z₀ - ψ t₀ at h1
      change φ (WithLp.toLp 2 (x, y)) ≤ φ z₀ + ⟪∇ φ z₀, WithLp.toLp 2 (x, y) - z₀⟫_ℝ +
          (1 / 2 : ℝ) * ⟪A (WithLp.toLp 2 (x, y) - z₀), WithLp.toLp 2 (x, y) - z₀⟫_ℝ +
          (δ / 2) * ‖WithLp.toLp 2 (x, y) - z₀‖ ^ 2 at h2
      change ψ t ≤ ψ t₀ + dψ * (t - t₀) + δ * |t - t₀| at h3
      rw [hdiff, hin, hnsq, mul_add] at h2
      simp only [U, V, sub_self, inner_zero_right, mul_zero, norm_zero, zero_pow two_ne_zero,
        sub_zero, add_zero]
      linarith only [h1, h2, h3]
    obtain ⟨b, d, X, Y, hd_b, hb_b, hX_b, hY_b, hjet_U, hjet_V, hquad⟩ :=
      parabolic_crandall_ishii_delta hΩ₁ hΩ₂ hI hU_c hV_c
        (fun y hy s₁ hs₁ s₂ hs₂ ↦ by simpa [V] using hv_lip y hy s₁ hs₁ s₂ hs₂)
        hA hτ hδ hr hK₁ hK₂ hK_I hmax_UV
    have hjet_u : (b + d + dψ, px, X + δ • ContinuousLinearMap.id ℝ H) ∈
        closedParabolicUpperSemijet Ω₁ I u x₀ t₀ := by
      have h1 := (mem_closedParabolicUpperSemijet_add_affine_iff px x₀ dψ t₀).mpr hjet_U
      rw [zero_add] at h1
      have h2 := (mem_closedParabolicUpperSemijet_add_quad_iff δ x₀).mpr h1
      simp only [sub_self, smul_zero, add_zero] at h2
      rw [show (fun y s ↦ (U y s + ⟪px, y - x₀⟫_ℝ + dψ * (s - t₀)) + δ / 2 * ‖y - x₀‖ ^ 2) = u by
        ext y s; simp only [U]; ring] at h2
      exact h2
    have hjet_v : (b, -py, Y - δ • ContinuousLinearMap.id ℝ H) ∈
        closedParabolicLowerSemijet Ω₂ I v y₀ t₀ := by
      have h1 := (mem_closedParabolicLowerSemijet_add_affine_iff (-py) y₀ 0 t₀).mpr hjet_V
      rw [add_zero, zero_add] at h1
      have h2 := (mem_closedParabolicLowerSemijet_add_quad_iff (-δ) y₀).mpr h1
      simp only [sub_self, smul_zero, add_zero, neg_smul, ← sub_eq_add_neg] at h2
      rw [show (fun y s ↦ (V y s + ⟪-py, y - y₀⟫_ℝ + 0 * (s - t₀)) + -δ / 2 * ‖y - y₀‖ ^ 2) = v by
        ext y s; simp only [V, inner_neg_left]; ring] at h2
      exact h2
    exact ⟨b, d, X, Y, hd_b, hb_b, hX_b, hY_b, hjet_u, hjet_v, hquad⟩
  choose bs ds Xs Ys hds_b hbs_b hXs_b hYs_b hjet_us hjet_vs hquad_ns using hstep_n
  obtain ⟨⟨b₂, ⟨X, Y⟩⟩, -, σ, hσ_mono, hσ_lim⟩ :=
    ((isCompact_closedBall (0 : ℝ) L_t).prod
      ((isCompact_closedBall (0 : H →L[ℝ] H) M).prod
        (isCompact_closedBall (0 : H →L[ℝ] H) M))).tendsto_subseq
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
    ((((ContinuousLinearMap.apply ℝ H ξ).continuous.tendsto X).comp hX_lim).inner
      tendsto_const_nhds).sub
      ((((ContinuousLinearMap.apply ℝ H η).continuous.tendsto Y).comp hY_lim).inner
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

/-! ### Section 2: Radial-Coupling Specialization -/

/-- **Radial-Coupling Parabolic Crandall–Ishii Theorem**: specialization of
`parabolic_crandall_ishii` to the radial spatial coupling `φ(x, y) = ρ(‖x - y‖)` at distinct points
`x₀ ≠ y₀` with `d = ‖x₀ - y₀‖ > 0`, `ρ'(d) > 0`, and `ρ''(d) < 0`. Setting
`e = (1 / d) • (x₀ - y₀)` and `S = |ρ''(d)| + ρ'(d) / d`, the choice `τ = 4 * S` yields
`b₁ - b₂ = dψ`, closed parabolic semijet memberships at gradient `ρ'(d) • e`, Loewner ordering
`X ≤ Y`, the sharp radial bound `⟪X e, e⟫_ℝ - ⟪Y e, e⟫_ℝ ≤ 2 * ρ''(d)`, and the operator-norm
bound `‖X‖ + ‖Y‖ ≤ 12 * S`. -/
theorem parabolic_crandall_ishii_radial [FiniteDimensional ℝ H]
    {Ω₁ Ω₂ : Set H} {I : Set ℝ} (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (hI : IsOpen I)
    {u v : H → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Ω₁ ×ˢ I))
    (hv : ContinuousOn (Function.uncurry v) (Ω₂ ×ˢ I))
    {L_t : ℝ} (hv_lip : ∀ y ∈ Ω₂, ∀ s₁ ∈ I, ∀ s₂ ∈ I, |v y s₁ - v y s₂| ≤ L_t * |s₁ - s₂|)
    {ρ ψ : ℝ → ℝ} {x₀ y₀ : H} {t₀ dψ : ℝ}
    (hx₀ : x₀ ∈ Ω₁) (hy₀ : y₀ ∈ Ω₂) (ht₀ : t₀ ∈ I) (hxy : x₀ ≠ y₀)
    (hρ : ContDiffAt ℝ 2 ρ ‖x₀ - y₀‖)
    (hρ' : 0 < deriv ρ ‖x₀ - y₀‖)
    (hρ'' : deriv (deriv ρ) ‖x₀ - y₀‖ < 0)
    (hψ : HasDerivAt ψ dψ t₀)
    (hmax : IsLocalMaxOn
      (fun z : H × H × ℝ ↦ u z.1 z.2.2 - v z.2.1 z.2.2 - ρ ‖z.1 - z.2.1‖ - ψ z.2.2)
      (Ω₁ ×ˢ Ω₂ ×ˢ I) (x₀, y₀, t₀)) :
    let d : ℝ := ‖x₀ - y₀‖
    let e : H := (1 / d) • (x₀ - y₀)
    let S : ℝ := |deriv (deriv ρ) d| + deriv ρ d / d
    ∃ (b₁ b₂ : ℝ) (X Y : H →L[ℝ] H),
      b₁ - b₂ = dψ ∧
      (b₁, deriv ρ d • e, X) ∈ closedParabolicUpperSemijet Ω₁ I u x₀ t₀ ∧
      (b₂, deriv ρ d • e, Y) ∈ closedParabolicLowerSemijet Ω₂ I v y₀ t₀ ∧
      (∀ z : H, ⟪X z, z⟫_ℝ ≤ ⟪Y z, z⟫_ℝ) ∧
      ⟪X e, e⟫_ℝ - ⟪Y e, e⟫_ℝ ≤ 2 * deriv (deriv ρ) d ∧
      ‖X‖ + ‖Y‖ ≤ 12 * S := by
  intro d e S
  set w₀ : H := x₀ - y₀; set z₀ : WithLp 2 (H × H) := WithLp.toLp 2 (x₀, y₀)
  have hw₀ : w₀ ≠ 0 := sub_ne_zero.mpr hxy
  have hd_pos : 0 < d := norm_pos_iff.mpr hw₀
  have he_norm : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_eq_abs, one_div, abs_of_pos (inv_pos.mpr hd_pos)]
    exact inv_mul_cancel₀ hd_pos.ne'
  have hde : d • e = w₀ := by
    simp only [e, one_div, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul, w₀]
  set r1 : ℝ := deriv ρ d; set r2 : ℝ := deriv (deriv ρ) d
  have hS_pos : 0 < S := by positivity
  set τ : ℝ := 4 * S; have hτ : 0 < τ := by positivity
  set diffL : WithLp 2 (H × H) →L[ℝ] H := WithLp.fstL 2 ℝ H H - WithLp.sndL 2 ℝ H H
  set toHH : (H × H) →L[ℝ] WithLp 2 (H × H) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap
  set f : H → ℝ := fun w ↦ ρ ‖w‖
  set Φ : WithLp 2 (H × H) → ℝ := fun z ↦ f (diffL z)
  have hf_cd : ContDiffAt ℝ 2 f w₀ := hρ.comp w₀ (contDiffAt_norm ℝ hw₀)
  have hΦ_cd : ContDiffAt ℝ 2 Φ z₀ :=
    ContDiffAt.comp (𝕜 := ℝ) (E := WithLp 2 (H × H)) (F := H) (G := ℝ) z₀
      (by simpa [diffL, z₀, w₀] using hf_cd) (diffL.contDiff.contDiffAt (x := z₀))
  have hnorm_fd : ∀ w : H, w ≠ 0 → HasFDerivAt (fun y : H ↦ ‖y‖) (‖w‖⁻¹ • innerSL ℝ w) w :=
    fun w hw ↦ by
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have h1 := ((hasFDerivAt_id w).norm_sq).sqrt (pow_ne_zero 2 hw_pos.ne')
      have hfun : (fun y : H ↦ Real.sqrt (‖id y‖ ^ 2)) = fun y ↦ ‖y‖ :=
        funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
      rw [hfun] at h1
      refine h1.congr_fderiv ?_; ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, id_eq,
        innerSL_apply_apply, Real.sqrt_sq hw_pos.le, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      field_simp [hw_pos.ne']
  have hgrad_f : ∀ᶠ w in 𝓝 w₀, ∇ f w = (deriv ρ ‖w‖ / ‖w‖) • w := by
    have hρ_ev : ∀ᶠ r in 𝓝 d, DifferentiableAt ℝ ρ r :=
      (hρ.eventually (by simp)).mono fun r hr ↦ hr.differentiableAt (by norm_num)
    filter_upwards [isOpen_ne.mem_nhds hw₀, continuous_norm.continuousAt.eventually hρ_ev]
      with w hw hρw
    have hf' := hρw.hasDerivAt.comp_hasFDerivAt w (hnorm_fd w hw)
    apply (InnerProductSpace.toDual ℝ H).injective
    rw [toDual_gradient, show f = ρ ∘ norm from rfl, hf'.fderiv]; ext v
    simp [innerSL_apply_apply, div_eq_mul_inv]; ring
  have hgrad_f0 : ∇ f w₀ = r1 • e := by
    rw [hgrad_f.self_of_nhds, show e = (1 / d) • w₀ from rfl, smul_smul]
    simp [d, w₀, r1, div_eq_mul_inv]
  have hgrad_Φ : ∀ᶠ z in 𝓝 z₀, ∇ Φ z = WithLp.toLp 2 (∇ f (diffL z), -(∇ f (diffL z))) := by
    have hf_ev : ∀ᶠ w in 𝓝 w₀, DifferentiableAt ℝ f w :=
      (hf_cd.eventually (by simp)).mono fun w hw ↦ hw.differentiableAt (by norm_num)
    filter_upwards [diffL.continuous.continuousAt.eventually hf_ev] with z hz
    have hΦ' : HasFDerivAt Φ ((fderiv ℝ f (diffL z)).comp diffL) z :=
      hz.hasFDerivAt.comp z diffL.hasFDerivAt
    apply (InnerProductSpace.toDual ℝ (WithLp 2 (H × H))).injective
    rw [toDual_gradient, hΦ'.fderiv]; ext v
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      WithLp.prod_inner_apply, inner_neg_left]
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
    change ⟪∇ f (diffL z), (WithLp.ofLp v).1 - (WithLp.ofLp v).2⟫_ℝ = _
    rw [inner_sub_right]; ring
  have hgrad_Φ0 : ∇ Φ z₀ = WithLp.toLp 2 (r1 • e, -(r1 • e)) := by
    have h0 := hgrad_Φ.self_of_nhds
    rwa [show diffL z₀ = w₀ from rfl, hgrad_f0] at h0
  set Z : H →L[ℝ] H := r2 • symmRankOne e + (r1 / d) • (ContinuousLinearMap.id ℝ H - symmRankOne e)
  set A_rad : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) :=
    toHH.comp ((Z.comp diffL).prod (-(Z.comp diffL)))
  have hhess_f : HasFDerivAt (∇ f) Z w₀ := by
    have hρ'_diff : DifferentiableAt ℝ (deriv ρ) d := by
      have h1 : ContDiffAt ℝ 1 (fun r ↦ fderiv ℝ ρ r 1) d :=
        (hρ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
      have heq : (fun r ↦ fderiv ℝ ρ r 1) = deriv ρ := funext fun _ ↦ rfl
      rw [heq] at h1; exact h1.differentiableAt one_ne_zero
    have hg_d : HasDerivAt (fun r : ℝ ↦ deriv ρ r / r) ((r2 * d - r1 * 1) / d ^ 2) d :=
      hρ'_diff.hasDerivAt.div (hasDerivAt_id d) hd_pos.ne'
    have hg_fd := hg_d.comp_hasFDerivAt w₀ (hnorm_fd w₀ hw₀)
    have hsmul := hg_fd.smul (hasFDerivAt_id w₀)
    refine (hsmul.congr_of_eventuallyEq hgrad_f).congr_fderiv ?_
    ext v
    have hinner : ⟪w₀, v⟫_ℝ = d * ⟪e, v⟫_ℝ := by rw [← hde, real_inner_smul_left]
    simp only [Z, add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, symmRankOne_apply, innerSL_apply_apply,
      Function.comp_apply, id_eq, smul_sub, smul_eq_mul]
    change (r1 / d) • v + ((r2 * d - r1 * 1) / d ^ 2 * (d⁻¹ * ⟪w₀, v⟫_ℝ)) • w₀ =
      r2 • ⟪e, v⟫_ℝ • e + ((r1 / d) • v - (r1 / d) • ⟪e, v⟫_ℝ • e)
    rw [hinner, ← hde, smul_smul]
    have hcoeff : ((r2 * d - r1 * 1) / d ^ 2 * (d⁻¹ * (d * ⟪e, v⟫_ℝ))) * d =
        (r2 - r1 / d) * ⟪e, v⟫_ℝ := by field_simp [hd_pos.ne']
    rw [hcoeff, sub_mul, sub_smul, mul_smul, mul_smul]
    abel
  have hhess_Φ : hessianOperator Φ z₀ = A_rad := by
    rw [← TauCeti.fderiv_gradient]
    have h1 : HasFDerivAt (fun z : WithLp 2 (H × H) ↦
        WithLp.toLp 2 (∇ f (diffL z), -(∇ f (diffL z)))) A_rad z₀ := by
      have hfd := hhess_f.comp z₀ diffL.hasFDerivAt
      exact toHH.hasFDerivAt.comp z₀ (hfd.prodMk hfd.neg)
    exact (h1.congr_of_eventuallyEq hgrad_Φ).fderiv
  have hZ_norm : ‖Z‖ ≤ S := ContinuousLinearMap.opNorm_le_bound Z hS_pos.le fun v ↦ by
    set v1 : H := ⟪e, v⟫_ℝ • e; set v2 : H := v - v1
    have horth : ⟪v1, v2⟫_ℝ = 0 := by
      rw [show v2 = v - v1 from rfl, inner_sub_right, real_inner_self_eq_norm_sq]
      simp only [v1, real_inner_smul_left, norm_smul, Real.norm_eq_abs, he_norm, mul_one,
        sq_abs]; ring
    have hv_sq : ‖v‖ ^ 2 = ‖v1‖ ^ 2 + ‖v2‖ ^ 2 := by
      rw [show v = v1 + v2 by simp [v2], norm_add_sq_real, horth]; ring
    have hZv : Z v = r2 • v1 + (r1 / d) • v2 := by
      simp [Z, v1, v2, symmRankOne_apply]
    have hZv_sq : ‖Z v‖ ^ 2 = r2 ^ 2 * ‖v1‖ ^ 2 + (r1 / d) ^ 2 * ‖v2‖ ^ 2 := by
      rw [hZv, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, horth]
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have hr2_S : r2 ^ 2 ≤ S ^ 2 := by
      rw [← sq_abs r2]; exact pow_le_pow_left₀ (abs_nonneg r2) (by linarith [div_pos hρ' hd_pos]) 2
    have hr1_S : (r1 / d) ^ 2 ≤ S ^ 2 :=
      pow_le_pow_left₀ (div_pos hρ' hd_pos).le (by linarith [abs_nonneg r2]) 2
    exact le_of_sq_le_sq
      (by rw [hZv_sq, mul_pow, hv_sq]; nlinarith [sq_nonneg ‖v1‖, sq_nonneg ‖v2‖])
      (mul_nonneg hS_pos.le (norm_nonneg v))
  have hA_norm : ‖A_rad‖ ≤ 2 * S :=
    ContinuousLinearMap.opNorm_le_bound A_rad (by positivity) fun v ↦ by
      set ξ := (WithLp.ofLp v).1; set η := (WithLp.ofLp v).2
      have hAv : ‖A_rad v‖ ^ 2 = 2 * ‖Z (ξ - η)‖ ^ 2 := by
        change ‖WithLp.toLp 2 (Z (ξ - η), -(Z (ξ - η)))‖ ^ 2 = _
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖Z (ξ - η)‖ ^ 2 + ‖-(Z (ξ - η))‖ ^ 2 = _
        rw [norm_neg]; ring
      have hZ_b : ‖Z (ξ - η)‖ ^ 2 ≤ S ^ 2 * ‖ξ - η‖ ^ 2 := by
        have h1 := (Z.le_opNorm (ξ - η)).trans (mul_le_mul_of_nonneg_right hZ_norm (norm_nonneg _))
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hdiff_sq : ‖ξ - η‖ ^ 2 ≤ 2 * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) := by
        have := norm_add_sq_real ξ η; have := norm_sub_sq_real ξ η; nlinarith [sq_nonneg ‖ξ + η‖]
      have hv_sq : ‖v‖ ^ 2 = ‖ξ‖ ^ 2 + ‖η‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 v
      exact le_of_sq_le_sq (by rw [hAv, mul_pow, hv_sq]; nlinarith [sq_nonneg S])
        (mul_nonneg (by positivity) (norm_nonneg v))
  obtain ⟨b₁, b₂, X, Y, hb_eq, hX_jet, hY_jet, hquad⟩ :=
    parabolic_crandall_ishii hΩ₁ hΩ₂ hI hu hv hv_lip hx₀ hy₀ ht₀ hτ hΦ_cd hψ hmax
  rw [hgrad_Φ0] at hX_jet hY_jet
  simp only [neg_neg] at hY_jet
  rw [hhess_Φ] at hquad
  have hX_symm : X.IsSymmetric := (mem_closedParabolicUpperSemijet_iff.mp hX_jet).2.2.1
  have hY_symm : Y.IsSymmetric := (mem_closedParabolicLowerSemijet_iff.mp hY_jet).2.2.1
  have hA_zz : ∀ z : H, A_rad (WithLp.toLp 2 (z, z)) = 0 := fun z ↦
    WithLp.ofLp_injective 2 (by change (Z (z - z), -Z (z - z)) = (0, 0); simp)
  have hZe : Z e = r2 • e := by simp [Z, symmRankOne_apply, he_norm]
  have hA_ee : A_rad (WithLp.toLp 2 (e, -e)) = WithLp.toLp 2 ((2 * r2) • e, -((2 * r2) • e)) := by
    apply WithLp.ofLp_injective 2
    change (Z (e - -e), -Z (e - -e)) = ((2 * r2) • e, -((2 * r2) • e))
    rw [sub_neg_eq_add, ← two_smul ℝ e, map_smul, hZe, smul_smul]
  have hA_quad_up : ∀ v : WithLp 2 (H × H),
      ⟪(A_rad + τ⁻¹ • (A_rad.comp A_rad)) v, v⟫_ℝ ≤ (3 * S) * ‖v‖ ^ 2 := fun v ↦ by
    have h1 := (abs_le.mp (abs_inner_le_opNorm_mul_sq_par A_rad v)).2
    have h2 : ⟪A_rad (A_rad v), v⟫_ℝ ≤ ‖A_rad‖ ^ 2 * ‖v‖ ^ 2 := by
      have := (abs_real_inner_le_norm (A_rad (A_rad v)) v).trans
        (mul_le_mul_of_nonneg_right ((A_rad.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (A_rad.le_opNorm v) (norm_nonneg A_rad))) (norm_nonneg v))
      have hsq : ‖A_rad‖ * (‖A_rad‖ * ‖v‖) * ‖v‖ = ‖A_rad‖ ^ 2 * ‖v‖ ^ 2 := by ring
      linarith [(abs_le.mp this).2]
    have h3 : ‖A_rad‖ ^ 2 ≤ (2 * S) ^ 2 := pow_le_pow_left₀ (norm_nonneg A_rad) hA_norm 2
    have h4 : τ⁻¹ * (2 * S) ^ 2 = S := by simp only [τ]; field_simp [hS_pos.ne']; ring
    have h1' : ⟪A_rad v, v⟫_ℝ ≤ (2 * S) * ‖v‖ ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_right hA_norm (sq_nonneg ‖v‖))
    have h2' : τ⁻¹ * ⟪A_rad (A_rad v), v⟫_ℝ ≤ S * ‖v‖ ^ 2 := by
      calc τ⁻¹ * ⟪A_rad (A_rad v), v⟫_ℝ
          ≤ τ⁻¹ * (‖A_rad‖ ^ 2 * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hτ.le)
        _ ≤ τ⁻¹ * ((2 * S) ^ 2 * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖v‖))
              (inv_nonneg.mpr hτ.le)
        _ = (τ⁻¹ * (2 * S) ^ 2) * ‖v‖ ^ 2 := by ring
        _ = S * ‖v‖ ^ 2 := by rw [h4]
    rw [show (A_rad + τ⁻¹ • (A_rad.comp A_rad)) v = A_rad v + τ⁻¹ • A_rad (A_rad v) from rfl,
      inner_add_left, real_inner_smul_left]
    linarith only [h1', h2']
  have hX_op : ‖X‖ ≤ 6 * S := opNorm_le_of_isSymmetric_quad hX_symm (by positivity) fun v ↦ by
    have hq := hquad v 0
    have hup := hA_quad_up (WithLp.toLp 2 (v, (0 : H)))
    rw [show ‖WithLp.toLp 2 (v, (0 : H))‖ ^ 2 = ‖v‖ ^ 2 + ‖(0 : H)‖ ^ 2 from
      WithLp.prod_norm_sq_eq_of_L2 _] at hup
    simp only [map_zero, inner_zero_left, sub_zero, norm_zero, zero_pow two_ne_zero, add_zero]
      at hq hup
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg ‖v‖], by nlinarith [sq_nonneg ‖v‖, hq.2.trans hup]⟩
  have hY_op : ‖Y‖ ≤ 6 * S := opNorm_le_of_isSymmetric_quad hY_symm (by positivity) fun w ↦ by
    have hq := hquad 0 w
    have hup := hA_quad_up (WithLp.toLp 2 ((0 : H), w))
    rw [show ‖WithLp.toLp 2 ((0 : H), w)‖ ^ 2 = ‖(0 : H)‖ ^ 2 + ‖w‖ ^ 2 from
      WithLp.prod_norm_sq_eq_of_L2 _] at hup
    simp only [map_zero, inner_zero_left, zero_sub, norm_zero, zero_pow two_ne_zero, zero_add]
      at hq hup
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg ‖w‖, hq.2.trans hup], by nlinarith [sq_nonneg ‖w‖]⟩
  refine ⟨b₁, b₂, X, Y, hb_eq, hX_jet, hY_jet, fun z ↦ ?_, ?_, by linarith⟩
  · have hq := (hquad z z).2
    rw [show (A_rad + τ⁻¹ • (A_rad.comp A_rad)) (WithLp.toLp 2 (z, z)) = 0 by
      simp [hA_zz z], inner_zero_left] at hq; linarith
  · have hq := (hquad e (-e)).2
    have hA2_ee : A_rad (A_rad (WithLp.toLp 2 (e, -e))) =
        WithLp.toLp 2 ((4 * r2 ^ 2) • e, -((4 * r2 ^ 2) • e)) := by
      rw [hA_ee]; apply WithLp.ofLp_injective 2
      change (Z ((2 * r2) • e - -((2 * r2) • e)), -Z ((2 * r2) • e - -((2 * r2) • e))) = _
      rw [sub_neg_eq_add, ← two_smul ℝ _, smul_smul, map_smul, hZe, smul_smul]; ring_nf
    rw [map_neg, inner_neg_left, inner_neg_right, neg_neg,
      show (A_rad + τ⁻¹ • (A_rad.comp A_rad)) (WithLp.toLp 2 (e, -e)) =
        A_rad (WithLp.toLp 2 (e, -e)) + τ⁻¹ • A_rad (A_rad (WithLp.toLp 2 (e, -e))) from rfl,
      hA2_ee, hA_ee, inner_add_left, real_inner_smul_left, WithLp.prod_inner_apply,
      WithLp.prod_inner_apply] at hq
    simp only [inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one] at hq
    have hb_pos : 0 < -r2 := neg_pos.mpr hρ''
    have hb_le_S : -r2 ≤ S := by
      simp only [S, r2, abs_of_neg hρ'']; linarith [div_pos hρ' hd_pos]
    have hfrac : τ⁻¹ * (4 * r2 ^ 2 + 4 * r2 ^ 2) ≤ -2 * r2 := by
      rw [show τ⁻¹ * (4 * r2 ^ 2 + 4 * r2 ^ 2) = 2 * r2 ^ 2 / S by
        simp only [τ]; field_simp [hS_pos.ne']; ring, div_le_iff₀ hS_pos]
      nlinarith
    linarith

end ParabolicCrandallIshii

/-! ### Section 3: Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` exercising `parabolic_crandall_ishii` on
`u(x, t) = t - ‖x‖²`, `v(y, t) = ‖y‖²`, `φ = 0`, `ψ(t) = t` at `(0, 0, 0)`. -/
theorem witness_parabolic_crandall_ishii_euclidean :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let u : E₂ → ℝ → ℝ := fun x t ↦ t - ‖x‖ ^ 2
    let v : E₂ → ℝ → ℝ := fun y _ ↦ ‖y‖ ^ 2
    ∃ (b₁ b₂ : ℝ) (X Y : E₂ →L[ℝ] E₂),
      b₁ - b₂ = 1 ∧
      (b₁, (0 : E₂), X) ∈ closedParabolicUpperSemijet univ univ u 0 0 ∧
      (b₂, (0 : E₂), Y) ∈ closedParabolicLowerSemijet univ univ v 0 0 ∧
      ∀ ξ η : E₂, -(‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤ ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ∧
        ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ≤ 0 := by
  intro E₂ u v
  have hmax : IsLocalMaxOn
      (fun z : E₂ × E₂ × ℝ ↦ u z.1 z.2.2 - v z.2.1 z.2.2 - (0 : ℝ) - z.2.2)
      (univ ×ˢ univ ×ˢ univ) (0, 0, 0) :=
    Filter.Eventually.of_forall fun z ↦ by
      simp only [u, v, norm_zero, zero_pow two_ne_zero, sub_zero]
      linarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2.1‖]
  obtain ⟨b₁, b₂, X, Y, hb, hX, hY, hq⟩ := parabolic_crandall_ishii (H := E₂)
    isOpen_univ isOpen_univ isOpen_univ
    (show Continuous (Function.uncurry u) by fun_prop).continuousOn
    (show Continuous (Function.uncurry v) by fun_prop).continuousOn
    (L_t := 0) (fun _ _ _ _ _ _ ↦ by simp [v])
    (mem_univ _) (mem_univ _) (mem_univ _) one_pos
    (φ := fun _ ↦ (0 : ℝ)) contDiffAt_const (hasDerivAt_id (0 : ℝ)) hmax
  have hgrad0 : ∇ (fun _ : WithLp 2 (E₂ × E₂) ↦ (0 : ℝ)) (WithLp.toLp 2 (0, 0)) = 0 := by
    rw [gradient, fderiv_const_apply, map_zero]
  have hhess0 :
      hessianOperator (fun _ : WithLp 2 (E₂ × E₂) ↦ (0 : ℝ)) (WithLp.toLp 2 (0, 0)) = 0 := by
    rw [← TauCeti.fderiv_gradient,
      show ∇ (fun _ : WithLp 2 (E₂ × E₂) ↦ (0 : ℝ)) = fun _ ↦ 0 from
        funext fun _ ↦ by rw [gradient, fderiv_const_apply, map_zero], fderiv_const_apply]
  rw [hgrad0] at hX hY; rw [hhess0] at hq
  refine ⟨b₁, b₂, X, Y, hb, by simpa using hX, by simpa using hY, fun ξ η ↦ ?_⟩
  simpa using hq ξ η

end Witnesses

end TauCeti.PDE
