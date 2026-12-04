/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.ExteriorConformal
public import PaperLib.Analysis.Complex.KelloggWarschawski.Interior

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Jordan.Complement
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Exterior Kellogg–Warschawski Theorem and Boundary Derivative Bounds

This module transfers the higher-order interior Kellogg–Warschawski theorem
(`Complex.kelloggWarschawski_interior`) across inversion about an interior point
(`Complex.IsCkHolderJordanDomain.invert`) to obtain the **exterior Kellogg–Warschawski theorem**
for the canonical normalized exterior conformal mapping $\varphi = \mathrm{exteriorConformalMap}(D)$
and its inverse $\psi = \mathrm{exteriorConformalInv}(D)$ on any $C^{k,\alpha}$-smooth Jordan domain
$D \subset \mathbb{C}$ ($k \ge 1$, $0 < \alpha < 1$).

Specifically:
1. $\psi$ belongs to the circle Hölder space `Fourier.IsCircleCkHolder k α ψ`,
2. for every $0 \le j \le k$, `iteratedDeriv j ψ` extends continuously to `(Metric.ball 0 1)ᶜ` and
   `iteratedDeriv j φ` extends continuously to `Dᶜ`,
3. `deriv ψ` and `deriv φ` admit canonical continuous extensions
   `Complex.exteriorConformalInvDerivExt D` ($G_1$) on `(Metric.ball 0 1)ᶜ` and
   `Complex.exteriorConformalMapDerivExt D` ($F_1$) on `Dᶜ`, satisfying uniform positive two-sided
   bounds $0 < c \le \|G_1(\zeta)\| \le C$ and $0 < c' \le \|F_1(z)\| \le C'$, the inverse
   chain-rule identities $F_1(\psi(\zeta)) G_1(\zeta) = 1$ on `(Metric.ball 0 1)ᶜ` and
   $F_1(z) G_1(\varphi(z)) = 1$ on `Dᶜ`, and the exterior maximum modulus bound
   $\|F_1(z)\| \le \mathrm{exteriorConformalDerivSupNorm}(D)$ for all $z \in D^c$, where
   `Complex.exteriorConformalDerivSupNorm D` equals
   $\sup_{z \in \partial D} \|F_1(z)\| = (\inf_{\zeta \in \mathbb{T}} \|G_1(\zeta)\|)^{-1}$.

## Main declarations

* `Complex.kelloggWarschawski_exterior_inv`: higher-order Kellogg–Warschawski theorem for
  `Complex.exteriorConformalInv D`.
* `Complex.kelloggWarschawski_exterior`: full higher-order exterior Kellogg–Warschawski theorem
  for both `Complex.exteriorConformalInv D` and `Complex.exteriorConformalMap D`.
* `Complex.exteriorConformalInvDerivExt`, `Complex.exteriorConformalMapDerivExt`,
  `Complex.exteriorConformalDerivSupNorm`: canonical continuous boundary extensions of $\psi'$ and
  $\varphi'$ and the boundary supremum norm $\|\varphi'\|_{L^\infty(\partial D)}$, together with
  their uniqueness, positivity, two-sided bounds, reciprocal identities, maximum modulus bound, and
  infimum-reciprocal identity.
-/

@[expose] public section

open Bornology Filter Metric Real Set Topology
open scoped Real

namespace Complex

/-! ### Section 1: Private helpers for circle reflection, inversion, and iterated derivatives -/

private lemma exp_I_mul_mem_sphere_kwe (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma exists_exp_I_eq_kwe {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    ∃ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) = ζ := by
  refine ⟨Complex.arg ζ, ?_⟩
  rw [mul_comm]
  have h := Complex.norm_mul_exp_arg_mul_I ζ
  rwa [mem_sphere_zero_iff_norm.mp hζ, Complex.ofReal_one, one_mul] at h

private lemma inv_exp_I_mul_kwe (θ : ℝ) :
    (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ = Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) := by
  rw [← Complex.exp_neg]; congr 1; push_cast; ring

private lemma compl_ball_subset_ne_zero : (ball (0 : ℂ) 1)ᶜ ⊆ {z : ℂ | z ≠ 0} :=
  fun _ hz h0 ↦ hz (h0 ▸ mem_ball_self one_pos)

private lemma compl_closedBall_subset_compl_ball_kwe :
    (closedBall (0 : ℂ) 1)ᶜ ⊆ (ball (0 : ℂ) 1)ᶜ :=
  compl_subset_compl.mpr ball_subset_closedBall

private lemma sphere_subset_compl_ball_kwe : sphere (0 : ℂ) 1 ⊆ (ball (0 : ℂ) 1)ᶜ := fun _ hζ ↦ by
  simpa [mem_compl_iff, mem_ball_zero_iff] using (mem_sphere_zero_iff_norm.mp hζ).ge

private lemma compl_closure_subset_compl_kwe (D : Set ℂ) : (closure D)ᶜ ⊆ Dᶜ :=
  compl_subset_compl.mpr subset_closure

private lemma frontier_subset_compl_kwe {D : Set ℂ} (hD : IsOpen D) : frontier D ⊆ Dᶜ :=
  fun _ hz ↦ by rw [frontier, hD.interior_eq] at hz; exact hz.2

private lemma closure_compl_closedBall_eq_compl_ball :
    closure (closedBall (0 : ℂ) 1)ᶜ = (ball (0 : ℂ) 1)ᶜ := by
  refine subset_antisymm
    (closure_minimal compl_closedBall_subset_compl_ball_kwe isOpen_ball.isClosed_compl)
    fun z hz ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  have hz1 : 1 ≤ ‖z‖ := by simpa [mem_compl_iff, mem_ball_zero_iff] using hz
  have hzn : 0 < ‖z‖ := lt_of_lt_of_le one_pos hz1
  let δ : ℝ := ε / (2 * ‖z‖)
  have hδ : 0 < δ := by positivity
  refine ⟨((1 + δ : ℝ) : ℂ) * z, ?_, ?_⟩
  · rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    nlinarith
  · rw [dist_eq_norm, show z - ((1 + δ : ℝ) : ℂ) * z = -((δ : ℂ) * z) by push_cast; ring,
      norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    dsimp [δ]
    rw [show ε / (2 * ‖z‖) * ‖z‖ = ε / 2 by field_simp [hzn.ne']]; linarith

private lemma closure_compl_closure_eq_compl {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    closure (closure D)ᶜ = Dᶜ := by
  have hFH : TauCeti.filledHull (frontier D) = closure D := by
    rw [← hD.isJordanCurve_frontier.closure_jordanInside, hD.jordanInside_frontier]
  rw [← hFH, ← TauCeti.jordanOutside_def, hD.isJordanCurve_frontier.closure_jordanOutside,
    hD.jordanInside_frontier]

private lemma isCircleCkHolder_congr_sphere {m : ℕ} {α : ℝ} {f g : ℂ → ℂ}
    (hf : Fourier.IsCircleCkHolder m α f) (heq : EqOn f g (sphere (0 : ℂ) 1)) :
    Fourier.IsCircleCkHolder m α g := by
  have hfun : (fun θ : ℝ ↦ g (Complex.exp (Complex.I * (θ : ℂ)))) =
      fun θ : ℝ ↦ f (Complex.exp (Complex.I * (θ : ℂ))) :=
    funext fun θ ↦ (heq (exp_I_mul_mem_sphere_kwe θ)).symm
  obtain ⟨C, hC0, hC⟩ := hf.2
  refine ⟨by rw [hfun]; exact hf.1, C, hC0, fun ζ hζ η hη ↦ ?_⟩
  obtain ⟨θ, rfl⟩ := exists_exp_I_eq_kwe hζ
  obtain ⟨φ, rfl⟩ := exists_exp_I_eq_kwe hη
  rw [Fourier.circleAngularDeriv_iterate_exp_I, Fourier.circleAngularDeriv_iterate_exp_I, hfun,
    ← Fourier.circleAngularDeriv_iterate_exp_I, ← Fourier.circleAngularDeriv_iterate_exp_I]
  exact hC _ (exp_I_mul_mem_sphere_kwe θ) _ (exp_I_mul_mem_sphere_kwe φ)

private lemma isCircleCkHolder_comp_inv {m : ℕ} {α : ℝ} {g : ℂ → ℂ}
    (hg : Fourier.IsCircleCkHolder m α g) :
    Fourier.IsCircleCkHolder m α (fun ζ ↦ g ζ⁻¹) := by
  have hfun : (fun θ : ℝ ↦ g (Complex.exp (Complex.I * (θ : ℂ)))⁻¹) =
      fun θ : ℝ ↦ g (Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))) :=
    funext fun θ ↦ congrArg g (inv_exp_I_mul_kwe θ)
  have hit : ∀ (j : ℕ) (θ : ℝ),
      (Fourier.circleAngularDeriv^[j] (fun ζ ↦ g ζ⁻¹)) (Complex.exp (Complex.I * (θ : ℂ))) =
        (-1 : ℂ) ^ j * (Fourier.circleAngularDeriv^[j] g)
          (Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))) := fun j θ ↦ by
    rw [Fourier.circleAngularDeriv_iterate_exp_I, Fourier.circleAngularDeriv_iterate_exp_I, hfun]
    simpa [smul_eq_mul] using
      iteratedDeriv_comp_neg j (fun t : ℝ ↦ g (Complex.exp (Complex.I * (t : ℂ)))) θ
  obtain ⟨C, hC0, hC⟩ := hg.2
  refine ⟨by rw [hfun]; exact hg.1.comp contDiff_neg, C, hC0, fun ζ hζ η hη ↦ ?_⟩
  obtain ⟨θ, rfl⟩ := exists_exp_I_eq_kwe hζ
  obtain ⟨φ, rfl⟩ := exists_exp_I_eq_kwe hη
  rw [hit m θ, hit m φ, ← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hdist :
      ‖Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) - Complex.exp (Complex.I * ((-φ : ℝ) : ℂ))‖ =
      ‖Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))‖ := by
    rw [← inv_exp_I_mul_kwe θ, ← inv_exp_I_mul_kwe φ]
    have h1 := Complex.exp_ne_zero (Complex.I * (θ : ℂ))
    have h2 := Complex.exp_ne_zero (Complex.I * (φ : ℂ))
    rw [show (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ - (Complex.exp (Complex.I * (φ : ℂ)))⁻¹ =
        (Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (Complex.I * (θ : ℂ))) /
          (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))) by
          field_simp [h1, h2],
      norm_div, norm_mul, mul_comm Complex.I (θ : ℂ), mul_comm Complex.I (φ : ℂ),
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, div_one, norm_sub_rev]
  rw [← hdist]
  exact hC _ (exp_I_mul_mem_sphere_kwe (-θ)) _ (exp_I_mul_mem_sphere_kwe (-φ))

private lemma isCircleCkHolder_const_kwe (m : ℕ) (α : ℝ) (c : ℂ) :
    Fourier.IsCircleCkHolder m α (fun _ ↦ c) := by
  refine ⟨contDiff_const, 0, le_rfl, fun ζ hζ η hη ↦ ?_⟩
  obtain ⟨θ, rfl⟩ := exists_exp_I_eq_kwe hζ
  obtain ⟨φ, rfl⟩ := exists_exp_I_eq_kwe hη
  cases m with
  | zero => simp
  | succ m => simp [Fourier.circleAngularDeriv_iterate_exp_I, iteratedDeriv_const]

private lemma isCircleCkHolder_inv_kwe {m : ℕ} {α : ℝ} (hα1 : α ≤ 1) {g : ℂ → ℂ}
    (hg : Fourier.IsCircleCkHolder m α g) (hne : ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ ≠ 0) :
    Fourier.IsCircleCkHolder m α (fun ζ ↦ (g ζ)⁻¹) := by
  induction m with
  | zero =>
    have hgc : Continuous (fun θ : ℝ ↦ g (Complex.exp (Complex.I * (θ : ℂ)))) :=
      contDiff_zero.mp hg.1
    obtain ⟨θ₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (by linarith [Real.pi_pos] : (-Real.pi : ℝ) ≤ Real.pi))
      hgc.norm.continuousOn
    let c : ℝ := ‖g (Complex.exp (Complex.I * (θ₀ : ℂ)))‖
    have hc_pos : 0 < c := norm_pos_iff.mpr (hne _ (exp_I_mul_mem_sphere_kwe θ₀))
    have hc_le : ∀ ζ ∈ sphere (0 : ℂ) 1, c ≤ ‖g ζ‖ := fun ζ hζ ↦ by
      have harg : Complex.exp (Complex.I * (Complex.arg ζ : ℂ)) = ζ := by
        rw [mul_comm]
        have h := Complex.norm_mul_exp_arg_mul_I ζ
        rwa [mem_sphere_zero_iff_norm.mp hζ, Complex.ofReal_one, one_mul] at h
      rw [← harg]; exact hmin ⟨(Complex.neg_pi_lt_arg ζ).le, Complex.arg_le_pi ζ⟩
    obtain ⟨Cg, hCg0, hCg⟩ := hg.2
    refine ⟨contDiff_zero.mpr (hgc.inv₀ fun θ ↦ hne _ (exp_I_mul_mem_sphere_kwe θ)),
      Cg / c ^ 2, by positivity, fun ζ hζ η hη ↦ ?_⟩
    simp only [Function.iterate_zero, id_eq]
    rw [show (g ζ)⁻¹ - (g η)⁻¹ = (g η - g ζ) / (g ζ * g η) by field_simp [hne ζ hζ, hne η hη],
      norm_div, norm_mul, norm_sub_rev]
    calc ‖g ζ - g η‖ / (‖g ζ‖ * ‖g η‖)
        ≤ (Cg * ‖ζ - η‖ ^ α) / (c * c) :=
          div_le_div₀ (mul_nonneg hCg0 (Real.rpow_nonneg (norm_nonneg _) _))
            (by simpa using hCg ζ hζ η hη) (mul_pos hc_pos hc_pos)
            (mul_le_mul (hc_le ζ hζ) (hc_le η hη) hc_pos.le (hc_pos.le.trans (hc_le ζ hζ)))
      _ = (Cg / c ^ 2) * ‖ζ - η‖ ^ α := by ring
  | succ m ih =>
    have hg_m : Fourier.IsCircleCkHolder m α g := by
      set K : ℝ := max 1 ((Real.pi / 2) * (2 : ℝ) ^ (1 - α))
      exact ⟨hg.1.of_le (Nat.cast_le.mpr (Nat.le_succ m)),
        K * Fourier.circleCkHolderNorm (m + 1) α g,
        mul_nonneg (le_trans zero_le_one (le_max_left _ _))
          (Fourier.circleCkHolderNorm_nonneg (m + 1) α g),
        fun ζ hζ η hη ↦ hg.norm_sub_iterate_le hα1 (Nat.le_succ m) hζ hη⟩
    have hinv_m : Fourier.IsCircleCkHolder m α (fun ζ ↦ (g ζ)⁻¹) := ih hg_m
    have hg1 : ContDiff ℝ 1 (fun θ : ℝ ↦ (g (Complex.exp (Complex.I * (θ : ℂ))))⁻¹) :=
      (hg.1.of_le (Nat.cast_le.mpr (Nat.succ_le_succ (Nat.zero_le m)))).inv
        fun θ ↦ hne _ (exp_I_mul_mem_sphere_kwe θ)
    have hd_prod : Fourier.IsCircleCkHolder m α
        (fun ζ ↦ (-1 : ℂ) * (Fourier.circleAngularDeriv g ζ * ((g ζ)⁻¹ * (g ζ)⁻¹))) :=
      Fourier.IsCircleCkHolder.smul (-1) (Fourier.IsCircleCkHolder.mul hα1 hg.deriv_angular
        (Fourier.IsCircleCkHolder.mul hα1 hinv_m hinv_m))
    have hd_inv : Fourier.IsCircleCkHolder m α (Fourier.circleAngularDeriv (fun ζ ↦ (g ζ)⁻¹)) := by
      refine isCircleCkHolder_congr_sphere hd_prod fun ζ hζ ↦ ?_
      obtain ⟨θ, rfl⟩ := exists_exp_I_eq_kwe hζ
      rw [Fourier.circleAngularDeriv_exp_I, Fourier.circleAngularDeriv_exp_I]
      have hd_g := ((hg.1.of_le (Nat.cast_le.mpr (Nat.succ_le_succ (Nat.zero_le m)))).differentiable
        one_ne_zero θ).hasDerivAt
      have hd_inv : HasDerivAt (fun t : ℝ ↦ (g (Complex.exp (Complex.I * (t : ℂ))))⁻¹)
          (-deriv (fun t : ℝ ↦ g (Complex.exp (Complex.I * (t : ℂ)))) θ /
            g (Complex.exp (Complex.I * (θ : ℂ))) ^ 2) θ :=
        hd_g.inv (hne _ (exp_I_mul_mem_sphere_kwe θ))
      rw [hd_inv.deriv]; ring
    have hfun : deriv (fun θ : ℝ ↦ (g (Complex.exp (Complex.I * (θ : ℂ))))⁻¹) =
        fun θ : ℝ ↦ Fourier.circleAngularDeriv (fun ζ ↦ (g ζ)⁻¹)
          (Complex.exp (Complex.I * (θ : ℂ))) :=
      funext fun θ ↦ (Fourier.circleAngularDeriv_exp_I (fun ζ ↦ (g ζ)⁻¹) θ).symm
    have hcd_succ : ContDiff ℝ ((m : WithTop ℕ∞) + 1)
        (fun θ : ℝ ↦ (g (Complex.exp (Complex.I * (θ : ℂ))))⁻¹) :=
      contDiff_succ_iff_deriv.mpr ⟨hg1.differentiable one_ne_zero, by simp, by
        rw [hfun]; exact hd_inv.1⟩
    obtain ⟨C, hC0, hC⟩ := hd_inv.2
    exact ⟨by simpa using hcd_succ, C, hC0, fun ζ hζ η hη ↦ by
      simpa only [Function.iterate_succ_apply] using hC ζ hζ η hη⟩

private lemma continuousOn_sum_kwe {ι : Type*} {S : Set ℂ} {s : Finset ι} {F : ι → ℂ → ℂ}
    (hF : ∀ i ∈ s, ContinuousOn (F i) S) :
    ContinuousOn (fun z ↦ ∑ i ∈ s, F i z) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- If `f` and `g` are holomorphic on an open set `U` and their iterated derivatives up to order
`m` extend continuously to a larger set `S ⊇ U`, then so do those of `f * g`. -/
private lemma exists_continuousOn_iteratedDeriv_mul {U S : Set ℂ} (hU : IsOpen U) {m : ℕ}
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hf_ext : ∀ j ≤ m, ∃ Fj : ℂ → ℂ, ContinuousOn Fj S ∧ ∀ z ∈ U, Fj z = iteratedDeriv j f z)
    (hg_ext : ∀ j ≤ m, ∃ Gj : ℂ → ℂ, ContinuousOn Gj S ∧ ∀ z ∈ U, Gj z = iteratedDeriv j g z) :
    ∀ j ≤ m, ∃ Hj : ℂ → ℂ, ContinuousOn Hj S ∧
      ∀ z ∈ U, Hj z = iteratedDeriv j (fun w ↦ f w * g w) z := by
  classical
  choose F hFc hFeq using hf_ext
  choose G hGc hGeq using hg_ext
  intro j hj
  refine ⟨fun z ↦ ∑ i ∈ (Finset.range (j + 1)).attach,
      (j.choose i.1 : ℂ) * F i.1 (by have := Finset.mem_range.mp i.2; omega) z *
        G (j - i.1) (by omega) z, ?_, fun z hz ↦ ?_⟩
  · refine continuousOn_sum_kwe fun i _ ↦ ?_
    exact (continuousOn_const.mul (hFc i.1 (by have := Finset.mem_range.mp i.2; omega))).mul
      (hGc (j - i.1) (by omega))
  · dsimp only
    have hcf : ContDiffAt ℂ j f z := (hf.analyticAt (hU.mem_nhds hz)).contDiffAt.of_le le_top
    have hcg : ContDiffAt ℂ j g z := (hg.analyticAt (hU.mem_nhds hz)).contDiffAt.of_le le_top
    change _ = iteratedDeriv j (f * g) z
    rw [iteratedDeriv_mul hcf hcg, ← Finset.sum_attach (Finset.range (j + 1))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hFeq i.1 (by have := Finset.mem_range.mp i.2; omega) z hz,
      hGeq (j - i.1) (by omega) z hz, mul_assoc]

/-- If `g` is holomorphic on an open set `U ⊆ S`, `g` has a nonvanishing continuous extension `G0`
to `S`, and `iteratedDeriv j g` extends continuously to `S` for all `j ≤ m`, then
`iteratedDeriv j (fun w ↦ (g w)⁻¹)` extends continuously to `S` for all `j ≤ m`. -/
private lemma exists_continuousOn_iteratedDeriv_inv' {U S : Set ℂ} (hU : IsOpen U) (hUS : U ⊆ S)
    {m : ℕ} {g G0 : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (hG0c : ContinuousOn G0 S)
    (hG0eq : ∀ z ∈ U, G0 z = g z) (hG0ne : ∀ z ∈ S, G0 z ≠ 0)
    (hg_ext : ∀ j ≤ m, ∃ Gj : ℂ → ℂ, ContinuousOn Gj S ∧ ∀ z ∈ U, Gj z = iteratedDeriv j g z) :
    ∀ j ≤ m, ∃ Hj : ℂ → ℂ, ContinuousOn Hj S ∧
      ∀ z ∈ U, Hj z = iteratedDeriv j (fun w ↦ (g w)⁻¹) z := by
  have hgne : ∀ z ∈ U, g z ≠ 0 := fun z hz ↦ by rw [← hG0eq z hz]; exact hG0ne z (hUS hz)
  have hinv_diff : DifferentiableOn ℂ (fun w ↦ (g w)⁻¹) U := hg.inv hgne
  induction m with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    exact ⟨fun z ↦ (G0 z)⁻¹, hG0c.inv₀ hG0ne, fun z hz ↦ by simp [hG0eq z hz]⟩
  | succ m ih =>
    have hprev := ih (fun j hj ↦ hg_ext j (hj.trans (Nat.le_succ m)))
    classical
    choose H hHc hHeq using hprev
    choose G hGc hGeq using hg_ext
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · exact ⟨H j (Nat.lt_succ_iff.mp hlt), hHc j (Nat.lt_succ_iff.mp hlt),
        hHeq j (Nat.lt_succ_iff.mp hlt)⟩
    · refine ⟨fun z ↦ -(G0 z)⁻¹ * ∑ i ∈ (Finset.range (m + 1)).attach,
          ((m + 1).choose i.1 : ℂ) *
            H i.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2)) z *
            G (m + 1 - i.1) (by omega) z, ?_, fun z hz ↦ ?_⟩
      · refine (hG0c.inv₀ hG0ne).neg.mul (continuousOn_sum_kwe fun i _ ↦ ?_)
        exact (continuousOn_const.mul (hHc i.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2)))).mul
          (hGc (m + 1 - i.1) (by omega))
      · dsimp only
        have hc_inv : ContDiffAt ℂ (m + 1) (fun w ↦ (g w)⁻¹) z :=
          (hinv_diff.analyticAt (hU.mem_nhds hz)).contDiffAt.of_le le_top
        have hc_g : ContDiffAt ℂ (m + 1) g z :=
          (hg.analyticAt (hU.mem_nhds hz)).contDiffAt.of_le le_top
        have hprod_ev : ((fun w ↦ (g w)⁻¹) * g) =ᶠ[nhds z] fun _ ↦ (1 : ℂ) := by
          filter_upwards [hU.mem_nhds hz] with w hw
          exact inv_mul_cancel₀ (hgne w hw)
        have hzero : iteratedDeriv (m + 1) ((fun w ↦ (g w)⁻¹) * g) z = 0 := by
          rw [Filter.EventuallyEq.iteratedDeriv_eq (m + 1) hprod_ev, iteratedDeriv_const]
          simp
        rw [iteratedDeriv_mul hc_inv hc_g, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one,
          one_mul, Nat.sub_self, iteratedDeriv_zero] at hzero
        have hsum_eq : ∑ i ∈ (Finset.range (m + 1)).attach,
            ((m + 1).choose i.1 : ℂ) *
              H i.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2)) z *
              G (m + 1 - i.1) (by omega) z =
            ∑ i ∈ Finset.range (m + 1),
              ((m + 1).choose i : ℂ) *
                iteratedDeriv i (fun w ↦ (g w)⁻¹) z * iteratedDeriv (m + 1 - i) g z := by
          rw [← Finset.sum_attach (Finset.range (m + 1))]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hHeq i.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2)) z hz,
            hGeq (m + 1 - i.1) (by omega) z hz]
        rw [hsum_eq, hG0eq z hz]
        have hgz : g z ≠ 0 := hgne z hz
        have hsol : iteratedDeriv (m + 1) (fun w ↦ (g w)⁻¹) z * g z =
            -(∑ i ∈ Finset.range (m + 1),
              ((m + 1).choose i : ℂ) *
                iteratedDeriv i (fun w ↦ (g w)⁻¹) z * iteratedDeriv (m + 1 - i) g z) := by
          linear_combination hzero
        calc -(g z)⁻¹ * ∑ i ∈ Finset.range (m + 1),
              ((m + 1).choose i : ℂ) *
                iteratedDeriv i (fun w ↦ (g w)⁻¹) z * iteratedDeriv (m + 1 - i) g z
            = (g z)⁻¹ * (-(∑ i ∈ Finset.range (m + 1),
                ((m + 1).choose i : ℂ) *
                  iteratedDeriv i (fun w ↦ (g w)⁻¹) z * iteratedDeriv (m + 1 - i) g z)) := by ring
          _ = (g z)⁻¹ * (iteratedDeriv (m + 1) (fun w ↦ (g w)⁻¹) z * g z) := by rw [hsol]
          _ = iteratedDeriv (m + 1) (fun w ↦ (g w)⁻¹) z := by
              rw [mul_comm (iteratedDeriv _ _ _), inv_mul_cancel_left₀ hgz]

/-- Continuous extension of iterated derivatives of `z ↦ h z⁻¹` from `ball 0 1` to
`(ball 0 1)ᶜ` when `iteratedDeriv j h` extends continuously to `closedBall 0 1` for all `j ≤ m`. -/
private lemma exists_continuousOn_iteratedDeriv_comp_inv {m : ℕ} {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hh_ext : ∀ j ≤ m, ∃ Hj : ℂ → ℂ, ContinuousOn Hj (closedBall (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, Hj z = iteratedDeriv j h z) :
    ∀ j ≤ m, ∃ Kj : ℂ → ℂ, ContinuousOn Kj (ball (0 : ℂ) 1)ᶜ ∧
      ∀ w ∈ (closedBall (0 : ℂ) 1)ᶜ, Kj w = iteratedDeriv j (fun u ↦ h u⁻¹) w := by
  have hinv_maps_cl : MapsTo (fun w : ℂ ↦ w⁻¹) (ball (0 : ℂ) 1)ᶜ (closedBall (0 : ℂ) 1) :=
    fun w hw ↦ by
      have hw1 : 1 ≤ ‖w‖ := by simpa [mem_compl_iff, mem_ball_zero_iff] using hw
      rw [mem_closedBall_zero_iff, norm_inv]
      exact inv_le_one_of_one_le₀ hw1
  have hinv_maps_open : MapsTo (fun w : ℂ ↦ w⁻¹) (closedBall (0 : ℂ) 1)ᶜ (ball (0 : ℂ) 1) :=
    fun w hw ↦ by
      have hw1 : 1 < ‖w‖ := by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hw
      rw [mem_ball_zero_iff, norm_inv]
      exact inv_lt_one_of_one_lt₀ hw1
  have hinv_cont : ContinuousOn (fun w : ℂ ↦ w⁻¹) (ball (0 : ℂ) 1)ᶜ :=
    continuousOn_inv₀.mono compl_ball_subset_ne_zero
  -- Induct on `j`: every `iteratedDeriv j (h ∘ inv)` on `(closedBall 0 1)ᶜ` is a finite sum of
  -- `(iteratedDeriv r h) (w⁻¹) * w^(-(j + r))` terms, or more simply induct over all `h` at once!
  induction m generalizing h with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    obtain ⟨H0, hH0c, hH0eq⟩ := hh_ext 0 le_rfl
    refine ⟨fun w ↦ H0 w⁻¹, hH0c.comp hinv_cont hinv_maps_cl, fun w hw ↦ ?_⟩
    simpa [iteratedDeriv_zero] using hH0eq w⁻¹ (hinv_maps_open hw)
  | succ m ih =>
    intro j hj
    cases j with
    | zero =>
      obtain ⟨H0, hH0c, hH0eq⟩ := hh_ext 0 (Nat.zero_le _)
      refine ⟨fun w ↦ H0 w⁻¹, hH0c.comp hinv_cont hinv_maps_cl, fun w hw ↦ ?_⟩
      simpa [iteratedDeriv_zero] using hH0eq w⁻¹ (hinv_maps_open hw)
    | succ r =>
      -- `iteratedDeriv (r + 1) (h ∘ inv) = iteratedDeriv r (fun w ↦ -w⁻¹^2 * (deriv h) w⁻¹)`.
      have hr : r ≤ m := Nat.le_of_succ_le_succ hj
      have hdh : DifferentiableOn ℂ (deriv h) (ball (0 : ℂ) 1) := hh.deriv isOpen_ball
      have hdh_ext : ∀ i ≤ m, ∃ Hi : ℂ → ℂ, ContinuousOn Hi (closedBall (0 : ℂ) 1) ∧
          ∀ z ∈ ball (0 : ℂ) 1, Hi z = iteratedDeriv i (deriv h) z := fun i hi ↦ by
        obtain ⟨Hi, hHic, hHieq⟩ := hh_ext (i + 1) (Nat.succ_le_succ hi)
        exact ⟨Hi, hHic, fun z hz ↦ by rw [← iteratedDeriv_succ', hHieq z hz]⟩
      have hcomp_ext := ih hdh hdh_ext
      have hfac_diff : DifferentiableOn ℂ (fun w : ℂ ↦ -(w⁻¹ ^ 2)) (closedBall (0 : ℂ) 1)ᶜ :=
        ((differentiableOn_inv.mono (compl_closedBall_subset_compl_ball_kwe.trans
          compl_ball_subset_ne_zero)).pow 2).neg
      have hfac_ext : ∀ i ≤ m, ∃ Fi : ℂ → ℂ, ContinuousOn Fi (ball (0 : ℂ) 1)ᶜ ∧
          ∀ w ∈ (closedBall (0 : ℂ) 1)ᶜ, Fi w = iteratedDeriv i (fun u : ℂ ↦ -(u⁻¹ ^ 2)) w := by
        intro i _
        have hcont : ContinuousOn (fun w : ℂ ↦
            (-1 : ℂ) ^ (i + 1) * ((i + 1).factorial : ℂ) * (w⁻¹) ^ (i + 2)) (ball (0 : ℂ) 1)ᶜ :=
          continuousOn_const.mul (hinv_cont.pow (i + 2))
        refine ⟨_, hcont, fun w hw ↦ ?_⟩
        have hform : ∀ n : ℕ, ∀ u : ℂ, u ≠ 0 →
            iteratedDeriv n (fun v : ℂ ↦ -(v⁻¹ ^ 2)) u =
              (-1 : ℂ) ^ (n + 1) * ((n + 1).factorial : ℂ) * (u⁻¹) ^ (n + 2) := by
          intro n
          induction n with
          | zero => intro u _; simp
          | succ n ihn =>
            intro u hu
            rw [iteratedDeriv_succ]
            have hev : iteratedDeriv n (fun v : ℂ ↦ -(v⁻¹ ^ 2)) =ᶠ[nhds u]
                fun v ↦ (-1 : ℂ) ^ (n + 1) * ((n + 1).factorial : ℂ) * (v⁻¹) ^ (n + 2) := by
              filter_upwards [isOpen_ne.mem_nhds hu] with v hv
              exact ihn v hv
            rw [hev.deriv_eq]
            have hd_inv : HasDerivAt (fun v : ℂ ↦ v⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu
            have hd_pow : HasDerivAt (fun v : ℂ ↦ (v⁻¹) ^ (n + 2))
                (((n + 2 : ℕ) : ℂ) * (u⁻¹) ^ (n + 1) * (-(u ^ 2)⁻¹)) u :=
              hd_inv.pow (n + 2)
            rw [(hd_pow.const_mul ((-1 : ℂ) ^ (n + 1) * ((n + 1).factorial : ℂ))).deriv]
            have hfac : ((n + 2).factorial : ℂ) = ((n + 2 : ℕ) : ℂ) * ((n + 1).factorial : ℂ) := by
              rw [Nat.factorial_succ, Nat.cast_mul]
            have hpow : (u⁻¹) ^ (n + 1) * (u ^ 2)⁻¹ = (u⁻¹) ^ (n + 3) := by
              rw [← inv_pow, ← pow_add]
            rw [hfac, show (-1 : ℂ) ^ (n + 1 + 1) = -((-1 : ℂ) ^ (n + 1)) by ring]
            calc (-1 : ℂ) ^ (n + 1) * ((n + 1).factorial : ℂ) *
                    (((n + 2 : ℕ) : ℂ) * (u⁻¹) ^ (n + 1) * -(u ^ 2)⁻¹)
                = -((-1 : ℂ) ^ (n + 1)) * (((n + 2 : ℕ) : ℂ) * ((n + 1).factorial : ℂ)) *
                    ((u⁻¹) ^ (n + 1) * (u ^ 2)⁻¹) := by ring
              _ = -((-1 : ℂ) ^ (n + 1)) * (((n + 2 : ℕ) : ℂ) * ((n + 1).factorial : ℂ)) *
                    (u⁻¹) ^ (n + 3) := by rw [hpow]
        exact (hform i w (compl_ball_subset_ne_zero
          (compl_closedBall_subset_compl_ball_kwe hw))).symm
      have hdh_comp_diff : DifferentiableOn ℂ (fun u : ℂ ↦ deriv h u⁻¹) (closedBall (0 : ℂ) 1)ᶜ :=
        hdh.comp (differentiableOn_inv.mono
          (compl_closedBall_subset_compl_ball_kwe.trans compl_ball_subset_ne_zero)) hinv_maps_open
      obtain ⟨Kr, hKrc, hKreq⟩ := exists_continuousOn_iteratedDeriv_mul
        isClosed_closedBall.isOpen_compl hfac_diff hdh_comp_diff hfac_ext hcomp_ext r hr
      refine ⟨Kr, hKrc, fun w hw ↦ ?_⟩
      rw [hKreq w hw, iteratedDeriv_succ']
      have hev : deriv (fun u ↦ h u⁻¹) =ᶠ[nhds w] fun u ↦ -(u⁻¹ ^ 2) * deriv h u⁻¹ := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw] with u hu
        have hu0 : u ≠ 0 := compl_ball_subset_ne_zero (compl_closedBall_subset_compl_ball_kwe hu)
        have h1 : HasDerivAt h (deriv h u⁻¹) u⁻¹ :=
          (hh.differentiableAt (isOpen_ball.mem_nhds (hinv_maps_open hu))).hasDerivAt
        have h2 : HasDerivAt (fun v : ℂ ↦ v⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu0
        have h3 : HasDerivAt (fun v : ℂ ↦ h v⁻¹) (deriv h u⁻¹ * -(u ^ 2)⁻¹) u := h1.comp u h2
        rw [h3.deriv]
        field_simp [hu0]
      exact (Filter.EventuallyEq.iteratedDeriv_eq r hev).symm

/-- Continuous extension of iterated derivatives of an inverse holomorphic map `φ = ψ⁻¹` on `Dᶜ`
from those of `ψ` on `(ball 0 1)ᶜ` when `deriv ψ` extends continuously and nonvanishingly to
`(ball 0 1)ᶜ`. -/
private lemma exists_continuousOn_iteratedDeriv_inverse {D : Set ℂ} {m : ℕ} {ψ φ G1 : ℂ → ℂ}
    (hψd : DifferentiableOn ℂ ψ (closedBall (0 : ℂ) 1)ᶜ)
    (hφc : ContinuousOn φ Dᶜ)
    (hφd : DifferentiableOn ℂ φ (closure D)ᶜ)
    (hφ_maps_cl : MapsTo φ Dᶜ (ball (0 : ℂ) 1)ᶜ)
    (hφ_maps_open : MapsTo φ (closure D)ᶜ (closedBall (0 : ℂ) 1)ᶜ)
    (hleft : LeftInvOn ψ φ Dᶜ)
    (hG1c : ContinuousOn G1 (ball (0 : ℂ) 1)ᶜ)
    (hG1eq : ∀ w ∈ (closedBall (0 : ℂ) 1)ᶜ, G1 w = deriv ψ w)
    (hG1ne : ∀ w ∈ (ball (0 : ℂ) 1)ᶜ, G1 w ≠ 0)
    (hψ_ext : ∀ j ≤ m, ∃ Gj : ℂ → ℂ, ContinuousOn Gj (ball (0 : ℂ) 1)ᶜ ∧
      ∀ w ∈ (closedBall (0 : ℂ) 1)ᶜ, Gj w = iteratedDeriv j ψ w) :
    ∀ j ≤ m, ∃ Fj : ℂ → ℂ, ContinuousOn Fj Dᶜ ∧
      ∀ z ∈ (closure D)ᶜ, Fj z = iteratedDeriv j φ z := by
  have hchain : ∀ z ∈ (closure D)ᶜ, deriv φ z = (deriv ψ (φ z))⁻¹ := fun z hz ↦ by
    have hψ_at : HasDerivAt ψ (deriv ψ (φ z)) (φ z) :=
      (hψd.differentiableAt
        (isClosed_closedBall.isOpen_compl.mem_nhds (hφ_maps_open hz))).hasDerivAt
    have hφ_at : HasDerivAt φ (deriv φ z) z :=
      (hφd.differentiableAt (isClosed_closure.isOpen_compl.mem_nhds hz)).hasDerivAt
    have hcomp : HasDerivAt (fun u ↦ ψ (φ u)) (deriv ψ (φ z) * deriv φ z) z :=
      hψ_at.comp z hφ_at
    have hev : id =ᶠ[nhds z] fun u ↦ ψ (φ u) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz] with u hu
      exact (hleft (compl_closure_subset_compl_kwe D hu)).symm
    have h1 : deriv ψ (φ z) * deriv φ z = 1 :=
      (hcomp.congr_of_eventuallyEq hev).unique (hasDerivAt_id z)
    exact eq_inv_of_mul_eq_one_right h1
  -- Stronger induction statement: for every `r` with `r + 1 ≤ m`, we simultaneously show that
  -- `iteratedDeriv j φ` (`j ≤ r + 1`) and `iteratedDeriv i (g ∘ φ)` extend continuously to `Dᶜ`
  -- whenever `iteratedDeriv l g` (`l ≤ r`) extends continuously to `(ball 0 1)ᶜ`.
  have hmain : ∀ r : ℕ, r + 1 ≤ m →
      (∀ j ≤ r + 1, ∃ Fj : ℂ → ℂ, ContinuousOn Fj Dᶜ ∧
        ∀ z ∈ (closure D)ᶜ, Fj z = iteratedDeriv j φ z) ∧
      (∀ {g : ℂ → ℂ}, DifferentiableOn ℂ g (closedBall (0 : ℂ) 1)ᶜ →
        (∀ l ≤ r, ∃ Gl : ℂ → ℂ, ContinuousOn Gl (ball (0 : ℂ) 1)ᶜ ∧
          ∀ w ∈ (closedBall (0 : ℂ) 1)ᶜ, Gl w = iteratedDeriv l g w) →
        ∀ i ≤ r, ∃ Hi : ℂ → ℂ, ContinuousOn Hi Dᶜ ∧
          ∀ z ∈ (closure D)ᶜ, Hi z = iteratedDeriv i (fun u ↦ g (φ u)) z) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨fun j hj ↦ ?_, fun {g} _ hg_ext i hi ↦ ?_⟩
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
        · exact ⟨φ, hφc, fun z _ ↦ by simp⟩
        · refine ⟨fun z ↦ (G1 (φ z))⁻¹, (hG1c.comp hφc hφ_maps_cl).inv₀
            (fun z hz ↦ hG1ne (φ z) (hφ_maps_cl hz)), fun z hz ↦ ?_⟩
          dsimp only
          rw [iteratedDeriv_one, hchain z hz, hG1eq (φ z) (hφ_maps_open hz)]
      · obtain rfl : i = 0 := Nat.le_zero.mp hi
        obtain ⟨G0, hG0c, hG0eq⟩ := hg_ext 0 le_rfl
        refine ⟨fun z ↦ G0 (φ z), hG0c.comp hφc hφ_maps_cl, fun z hz ↦ ?_⟩
        simpa [iteratedDeriv_zero] using hG0eq (φ z) (hφ_maps_open hz)
    | succ r ih =>
      intro hr1
      obtain ⟨hφ_prev, hcomp_prev⟩ := ih (Nat.le_of_succ_le hr1)
      -- First upgrade composition extension to order `r + 1`:
      have hcomp_succ : ∀ {g : ℂ → ℂ}, DifferentiableOn ℂ g (closedBall (0 : ℂ) 1)ᶜ →
          (∀ l ≤ r + 1, ∃ Gl : ℂ → ℂ, ContinuousOn Gl (ball (0 : ℂ) 1)ᶜ ∧
            ∀ w ∈ (closedBall (0 : ℂ) 1)ᶜ, Gl w = iteratedDeriv l g w) →
          ∀ i ≤ r + 1, ∃ Hi : ℂ → ℂ, ContinuousOn Hi Dᶜ ∧
            ∀ z ∈ (closure D)ᶜ, Hi z = iteratedDeriv i (fun u ↦ g (φ u)) z := by
        intro g hg hg_ext i hi
        cases i with
        | zero =>
          obtain ⟨G0, hG0c, hG0eq⟩ := hg_ext 0 (Nat.zero_le _)
          refine ⟨fun z ↦ G0 (φ z), hG0c.comp hφc hφ_maps_cl, fun z hz ↦ ?_⟩
          simpa [iteratedDeriv_zero] using hG0eq (φ z) (hφ_maps_open hz)
        | succ q =>
          have hq : q ≤ r := Nat.le_of_succ_le_succ hi
          have hdg : DifferentiableOn ℂ (deriv g) (closedBall (0 : ℂ) 1)ᶜ :=
            hg.deriv isClosed_closedBall.isOpen_compl
          have hdg_ext : ∀ l ≤ r, ∃ Gl : ℂ → ℂ, ContinuousOn Gl (ball (0 : ℂ) 1)ᶜ ∧
              ∀ w ∈ (closedBall (0 : ℂ) 1)ᶜ, Gl w = iteratedDeriv l (deriv g) w := fun l hl ↦ by
            obtain ⟨Gl, hGlc, hGleq⟩ := hg_ext (l + 1) (Nat.succ_le_succ hl)
            exact ⟨Gl, hGlc, fun w hw ↦ by rw [← iteratedDeriv_succ', hGleq w hw]⟩
          have hdg_comp := hcomp_prev hdg hdg_ext
          have hdφ_ext : ∀ l ≤ r, ∃ Fl : ℂ → ℂ, ContinuousOn Fl Dᶜ ∧
              ∀ z ∈ (closure D)ᶜ, Fl z = iteratedDeriv l (deriv φ) z := fun l hl ↦ by
            obtain ⟨Fl, hFlc, hFleq⟩ := hφ_prev (l + 1) (Nat.succ_le_succ hl)
            exact ⟨Fl, hFlc, fun z hz ↦ by rw [← iteratedDeriv_succ', hFleq z hz]⟩
          obtain ⟨Hq, hHqc, hHqeq⟩ := exists_continuousOn_iteratedDeriv_mul
            isClosed_closure.isOpen_compl
            (hdg.comp hφd hφ_maps_open) (hφd.deriv isClosed_closure.isOpen_compl)
            hdg_comp hdφ_ext q hq
          refine ⟨Hq, hHqc, fun z hz ↦ ?_⟩
          rw [hHqeq z hz, iteratedDeriv_succ']
          have hev : deriv (fun u ↦ g (φ u)) =ᶠ[nhds z] fun u ↦ deriv g (φ u) * deriv φ u := by
            filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz] with u hu
            have h1 : HasDerivAt g (deriv g (φ u)) (φ u) :=
              (hg.differentiableAt
                (isClosed_closedBall.isOpen_compl.mem_nhds (hφ_maps_open hu))).hasDerivAt
            have h2 := (hφd.differentiableAt (isClosed_closure.isOpen_compl.mem_nhds hu)).hasDerivAt
            exact (h1.comp u h2).deriv
          exact (Filter.EventuallyEq.iteratedDeriv_eq q hev).symm
      -- Now deduce `iteratedDeriv (r + 2) φ = iteratedDeriv (r + 1) (fun u ↦ (deriv ψ (φ u))⁻¹)`:
      have hdψ_ext : ∀ l ≤ r + 1, ∃ Gl : ℂ → ℂ, ContinuousOn Gl (ball (0 : ℂ) 1)ᶜ ∧
          ∀ w ∈ (closedBall (0 : ℂ) 1)ᶜ, Gl w = iteratedDeriv l (deriv ψ) w := fun l hl ↦ by
        obtain ⟨Gl, hGlc, hGleq⟩ := hψ_ext (l + 1) ((Nat.succ_le_succ hl).trans hr1)
        exact ⟨Gl, hGlc, fun w hw ↦ by rw [← iteratedDeriv_succ', hGleq w hw]⟩
      have hdψ_comp := hcomp_succ (hψd.deriv isClosed_closedBall.isOpen_compl) hdψ_ext
      have hinv_ext := exists_continuousOn_iteratedDeriv_inv' isClosed_closure.isOpen_compl
        (compl_closure_subset_compl_kwe D)
        ((hψd.deriv isClosed_closedBall.isOpen_compl).comp hφd hφ_maps_open)
        (hG1c.comp hφc hφ_maps_cl)
        (fun z hz ↦ hG1eq (φ z) (hφ_maps_open hz))
        (fun z hz ↦ hG1ne (φ z) (hφ_maps_cl hz))
        hdψ_comp
      refine ⟨fun j hj ↦ ?_, hcomp_succ⟩
      cases j with
      | zero => exact ⟨φ, hφc, fun z _ ↦ by simp⟩
      | succ q =>
        obtain ⟨Fq, hFqc, hFqeq⟩ := hinv_ext q (Nat.le_of_succ_le_succ hj)
        refine ⟨Fq, hFqc, fun z hz ↦ ?_⟩
        rw [hFqeq z hz, iteratedDeriv_succ']
        have hev : deriv φ =ᶠ[nhds z] fun u ↦ (deriv ψ (φ u))⁻¹ := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz] with u hu
          exact hchain u hu
        exact (Filter.EventuallyEq.iteratedDeriv_eq q hev).symm
  cases m with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    exact ⟨φ, hφc, fun z _ ↦ by simp⟩
  | succ m =>
    exact (hmain m le_rfl).1

/-! ### Section 2: Exterior Kellogg–Warschawski theorem -/

/-- **Exterior Kellogg–Warschawski Theorem for the inverse exterior conformal map.**
Let $D \subset \mathbb{C}$ be a $C^{k,\alpha}$-smooth Jordan domain ($k \ge 1$, $0 < \alpha < 1$),
and let $\psi = \mathrm{exteriorConformalInv}(D)$. Then:
1. $\psi$ belongs to the circle Hölder space `Fourier.IsCircleCkHolder k α ψ`,
2. for every $0 \le j \le k$, `iteratedDeriv j ψ` extends continuously to `(Metric.ball 0 1)ᶜ`,
3. `deriv ψ` admits a continuous extension $G_1$ to `(Metric.ball 0 1)ᶜ` satisfying uniform
   positive two-sided bounds $0 < c \le \|G_1(\zeta)\| \le C$ for all $\zeta \in (\mathbb{D})^c$. -/
theorem kelloggWarschawski_exterior_inv {k : ℕ} {α : ℝ} {D : Set ℂ}
    (hk : 1 ≤ k) (hα0 : 0 < α) (hα1 : α < 1) (hD : IsCkHolderJordanDomain k α D) :
    let ψ := exteriorConformalInv D
    Fourier.IsCircleCkHolder k α ψ ∧
      (∀ j ≤ k, ∃ Gj : ℂ → ℂ, ContinuousOn Gj (ball (0 : ℂ) 1)ᶜ ∧
        ∀ w ∈ (closedBall (0 : ℂ) 1)ᶜ, Gj w = iteratedDeriv j ψ w) ∧
      (∃ G1 : ℂ → ℂ, ContinuousOn G1 (ball (0 : ℂ) 1)ᶜ ∧
        (∀ w ∈ (closedBall (0 : ℂ) 1)ᶜ, G1 w = deriv ψ w) ∧
        ∃ c > 0, ∃ C > 0, ∀ ζ ∈ (ball (0 : ℂ) 1)ᶜ, c ≤ ‖G1 ζ‖ ∧ ‖G1 ζ‖ ≤ C) := by
  intro ψ
  have hJ : TauCeti.IsJordanDomain D := hD.isJordanDomain
  obtain ⟨p, hp⟩ := hJ.nonempty
  set W : Set ℂ := insert 0 ((fun z : ℂ ↦ (z - p)⁻¹) '' (closure D)ᶜ)
  have hW : IsCkHolderJordanDomain k α W := hD.invert hα0.le hα1.le hp
  have hψ_cont : ContinuousOn ψ (ball (0 : ℂ) 1)ᶜ := exteriorConformalInv_continuousOn hJ
  have hψ_diff : DifferentiableOn ℂ ψ (closedBall (0 : ℂ) 1)ᶜ :=
    exteriorConformalInv_differentiableOn hJ
  have hψ_bij_ballc : BijOn ψ (ball (0 : ℂ) 1)ᶜ Dᶜ := exteriorConformalInv_bijOn_compl_ball hJ
  have hψ_bij_ext : BijOn ψ (closedBall (0 : ℂ) 1)ᶜ (closure D)ᶜ :=
    exteriorConformalInv_bijOn_compl_closedBall hJ
  obtain ⟨a, ha_pos, hψ_lim⟩ := exteriorConformalInv_tendsto_div_id hJ
  have hψ_ne_p : ∀ w ∈ (ball (0 : ℂ) 1)ᶜ, ψ w ≠ p :=
    fun w hw hEq ↦ (hψ_bij_ballc.mapsTo hw) (hEq ▸ hp)
  let f : ℂ → ℂ := fun z ↦ if z = 0 then 0 else (ψ z⁻¹ - p)⁻¹
  have hf0 : f 0 = 0 := by simp [f]
  have hf_ne0 : ∀ {z : ℂ}, z ≠ 0 → f z = (ψ z⁻¹ - p)⁻¹ := fun hz ↦ ite_eq_right hz
  have hinv_ball : BijOn (fun z : ℂ ↦ z⁻¹) (ball (0 : ℂ) 1 \ {0}) (closedBall (0 : ℂ) 1)ᶜ :=
    ⟨fun z hz ↦ by
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_inv]
        exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hz.2, mem_ball_zero_iff.mp hz.1⟩,
      inv_injective.injOn, fun w hw ↦ by
        have hw1 : 1 < ‖w‖ := by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hw
        exact ⟨w⁻¹, ⟨by rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hw1,
          inv_ne_zero (norm_pos_iff.mp (by linarith))⟩, inv_inv w⟩⟩
  have hinv_cl : BijOn (fun z : ℂ ↦ z⁻¹) (closedBall (0 : ℂ) 1 \ {0}) (ball (0 : ℂ) 1)ᶜ :=
    ⟨fun z hz ↦ by
        rw [mem_compl_iff, mem_ball_zero_iff, not_lt, norm_inv]
        exact (one_le_inv₀ (norm_pos_iff.mpr hz.2)).mpr (mem_closedBall_zero_iff.mp hz.1),
      inv_injective.injOn, fun w hw ↦ by
        have hw1 : 1 ≤ ‖w‖ := by simpa [mem_compl_iff, mem_ball_zero_iff] using hw
        exact ⟨w⁻¹, ⟨by rw [mem_closedBall_zero_iff, norm_inv]; exact inv_le_one_of_one_le₀ hw1,
          inv_ne_zero (norm_pos_iff.mp (by linarith))⟩, inv_inv w⟩⟩
  have hψ_cb : Tendsto ψ (cobounded ℂ) (cobounded ℂ) := by
    rw [Filter.hasBasis_cobounded_norm.tendsto_right_iff]
    intro R _
    have h1 : ∀ᶠ w in cobounded ℂ, a / 2 ≤ ‖ψ w / w‖ := by
      have ha_norm : ‖(a : ℂ)‖ = a := by
        rw [Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
      exact hψ_lim.norm.eventually
        (le_mem_nhds (by rw [ha_norm]; linarith : a / 2 < ‖(a : ℂ)‖))
    filter_upwards [h1, isBounded_def.mp (isBounded_closedBall (x := (0 : ℂ))
        (r := max (2 * R / a) 1))] with w hw1 hw2
    have hw_gt : max (2 * R / a) 1 < ‖w‖ := by
      simpa [mem_compl_iff, mem_closedBall_zero_iff] using hw2
    have hwp : 0 < ‖w‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hw_gt.le)
    rw [norm_div] at hw1
    calc R = (a / 2) * (2 * R / a) := by field_simp [ha_pos.ne']
      _ ≤ (a / 2) * ‖w‖ := by gcongr; exact (le_max_left _ _).trans hw_gt.le
      _ ≤ (‖ψ w‖ / ‖w‖) * ‖w‖ := by gcongr
      _ = ‖ψ w‖ := div_mul_cancel₀ _ hwp.ne'
  have hf_cont0 : ContinuousAt f 0 := by
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, hf0]
    exact (tendsto_inv₀_cobounded.comp (((tendsto_sub_const_cobounded p).comp hψ_cb).comp
      tendsto_inv₀_nhdsNE_zero)).congr'
        (eventually_nhdsWithin_of_forall fun _ (hz : _ ≠ 0) ↦ (hf_ne0 hz).symm)
  have hf_cont : ContinuousOn f (closedBall (0 : ℂ) 1) := fun z hz ↦ by
    rcases eq_or_ne z 0 with rfl | hz0
    · exact hf_cont0.continuousWithinAt
    · have hraw : ContinuousWithinAt (fun u : ℂ ↦ (ψ u⁻¹ - p)⁻¹)
          (closedBall (0 : ℂ) 1 \ {0}) z :=
        (((hψ_cont z⁻¹ (hinv_cl.mapsTo ⟨hz, hz0⟩)).comp (continuousAt_inv₀ hz0).continuousWithinAt
          (fun _ hu ↦ hinv_cl.mapsTo hu)).sub continuousWithinAt_const).inv₀
            (sub_ne_zero.mpr (hψ_ne_p z⁻¹ (hinv_cl.mapsTo ⟨hz, hz0⟩)))
      have hraw' : ContinuousWithinAt (fun u : ℂ ↦ (ψ u⁻¹ - p)⁻¹) (closedBall (0 : ℂ) 1) z := by
        rw [ContinuousWithinAt] at hraw ⊢; rwa [hz0.nhdsWithin_sdiff_singleton] at hraw
      exact hraw'.congr_of_eventuallyEq
        (Filter.mem_of_superset (nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz0)) fun _ hu ↦ hf_ne0 hu)
        (hf_ne0 hz0)
  have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
    (differentiableOn_compl_singleton_and_continuousAt_iff
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mp
      ⟨(((hψ_diff.comp (show DifferentiableOn ℂ (fun z : ℂ ↦ z⁻¹) (ball (0 : ℂ) 1 \ {0}) from
        differentiableOn_inv.mono fun _ hz ↦ hz.2) hinv_ball.mapsTo).sub
        (differentiableOn_const p)).inv fun z hz ↦ sub_ne_zero.mpr
        (hψ_ne_p z⁻¹ (compl_closedBall_subset_compl_ball_kwe (hinv_ball.mapsTo hz)))).congr
        fun _ hz ↦ hf_ne0 hz.2, hf_cont0⟩
  have hf_inj : InjOn f (closedBall (0 : ℂ) 1) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    rcases eq_or_ne z₁ 0 with rfl | h1 <;> rcases eq_or_ne z₂ 0 with rfl | h2
    · rfl
    · rw [hf0, hf_ne0 h2] at heq
      exact absurd heq.symm
        (inv_ne_zero (sub_ne_zero.mpr (hψ_ne_p z₂⁻¹ (hinv_cl.mapsTo ⟨hz₂, h2⟩))))
    · rw [hf0, hf_ne0 h1] at heq
      exact absurd heq (inv_ne_zero (sub_ne_zero.mpr (hψ_ne_p z₁⁻¹ (hinv_cl.mapsTo ⟨hz₁, h1⟩))))
    · rw [hf_ne0 h1, hf_ne0 h2] at heq
      exact inv_injective (hψ_bij_ballc.injOn (hinv_cl.mapsTo ⟨hz₁, h1⟩)
        (hinv_cl.mapsTo ⟨hz₂, h2⟩) (sub_left_injective (inv_injective heq)))
  have hf_bij : BijOn f (ball (0 : ℂ) 1) W :=
    ⟨fun z hz ↦ by
        rcases eq_or_ne z 0 with rfl | hz0
        · rw [hf0]; exact mem_insert 0 _
        · rw [hf_ne0 hz0]
          exact mem_insert_of_mem 0 ⟨ψ z⁻¹, hψ_bij_ext.mapsTo (hinv_ball.mapsTo ⟨hz, hz0⟩), rfl⟩,
      hf_inj.mono ball_subset_closedBall, fun y hy ↦ by
        rcases mem_insert_iff.mp hy with rfl | ⟨x, hx, rfl⟩
        · exact ⟨0, mem_ball_self one_pos, hf0⟩
        · obtain ⟨w, hw, rfl⟩ := hψ_bij_ext.surjOn hx
          obtain ⟨z, hz, rfl⟩ := hinv_ball.surjOn hw
          exact ⟨z, hz.1, hf_ne0 hz.2⟩⟩
  -- Apply the interior Kellogg–Warschawski theorem to `f` on `W`!
  obtain ⟨hf_ck, hf_iter_ext, F1, hF1c, hF1eq, cF, hcF_pos, CF, hCF_pos, hF1bnds⟩ :=
    kelloggWarschawski_interior hk hα0 hα1 hW hf_cont hf_diff hf_bij hf_inj
  -- Also compute `f'(0) = a⁻¹` (actually `f z / z → a⁻¹` as `z → 0`).
  have hf_ne_zero_punct : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 := fun z hz hz0 ↦ by
    rw [hf_ne0 hz0]; exact inv_ne_zero (sub_ne_zero.mpr (hψ_ne_p z⁻¹ (hinv_cl.mapsTo ⟨hz, hz0⟩)))
  -- (1) `ψ ∈ Fourier.IsCircleCkHolder k α ψ`:
  -- On `sphere 0 1`, `ψ ζ = p + (f ζ⁻¹)⁻¹`!
  have hψ_ck : Fourier.IsCircleCkHolder k α ψ := by
    have hfinv : Fourier.IsCircleCkHolder k α (fun ζ ↦ f ζ⁻¹) := isCircleCkHolder_comp_inv hf_ck
    have hfinv_ne : ∀ ζ ∈ sphere (0 : ℂ) 1, f ζ⁻¹ ≠ 0 := fun ζ hζ ↦ by
      have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hζ]; exact one_pos)
      exact hf_ne_zero_punct ζ⁻¹
        (by rw [mem_closedBall_zero_iff, norm_inv, mem_sphere_zero_iff_norm.mp hζ, inv_one])
        (inv_ne_zero hζ0)
    have hrec : Fourier.IsCircleCkHolder k α (fun ζ ↦ p + (f ζ⁻¹)⁻¹) :=
      (isCircleCkHolder_const_kwe k α p).add (isCircleCkHolder_inv_kwe hα1.le hfinv hfinv_ne)
    refine isCircleCkHolder_congr_sphere hrec fun ζ hζ ↦ ?_
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hζ]; exact one_pos)
    rw [hf_ne0 (inv_ne_zero hζ0), inv_inv, inv_inv, add_sub_cancel]
  -- (2) Continuous extensions of `iteratedDeriv j ψ` (`0 ≤ j ≤ k`) to `(ball 0 1)ᶜ`:
  have hf_inv_maps_cl : MapsTo (fun w : ℂ ↦ w⁻¹) (ball (0 : ℂ) 1)ᶜ (closedBall (0 : ℂ) 1) :=
    fun w hw ↦ by
      rw [mem_closedBall_zero_iff, norm_inv]
      exact inv_le_one_of_one_le₀ (by simpa [mem_compl_iff, mem_ball_zero_iff] using hw)
  have hf_inv_maps_open : MapsTo (fun w : ℂ ↦ w⁻¹) (closedBall (0 : ℂ) 1)ᶜ (ball (0 : ℂ) 1) :=
    fun w hw ↦ by
      rw [mem_ball_zero_iff, norm_inv]
      exact inv_lt_one_of_one_lt₀ (by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hw)
  have hf_comp_diff : DifferentiableOn ℂ (fun u ↦ f u⁻¹) (closedBall (0 : ℂ) 1)ᶜ :=
    hf_diff.comp (differentiableOn_inv.mono
      (compl_closedBall_subset_compl_ball_kwe.trans compl_ball_subset_ne_zero)) hf_inv_maps_open
  have hf_comp_cont : ContinuousOn (fun u ↦ f u⁻¹) (ball (0 : ℂ) 1)ᶜ :=
    hf_cont.comp (continuousOn_inv₀.mono compl_ball_subset_ne_zero) hf_inv_maps_cl
  have hf_comp_ne : ∀ w ∈ (ball (0 : ℂ) 1)ᶜ, f w⁻¹ ≠ 0 := fun w hw ↦
    hf_ne_zero_punct w⁻¹ (hf_inv_maps_cl hw) (inv_ne_zero (compl_ball_subset_ne_zero hw))
  have hrec_iter_ext := exists_continuousOn_iteratedDeriv_inv' isClosed_closedBall.isOpen_compl
    compl_closedBall_subset_compl_ball_kwe hf_comp_diff hf_comp_cont (fun _ _ ↦ rfl) hf_comp_ne
    (exists_continuousOn_iteratedDeriv_comp_inv hf_diff hf_iter_ext)
  have hψ_iter_ext : ∀ j ≤ k, ∃ Gj : ℂ → ℂ, ContinuousOn Gj (ball (0 : ℂ) 1)ᶜ ∧
      ∀ w ∈ (closedBall (0 : ℂ) 1)ᶜ, Gj w = iteratedDeriv j ψ w := fun j hj ↦ by
    cases j with
    | zero => exact ⟨ψ, hψ_cont, fun _ _ ↦ by simp⟩
    | succ r =>
      obtain ⟨Hr, hHrc, hHreq⟩ := hrec_iter_ext (r + 1) hj
      refine ⟨Hr, hHrc, fun w hw ↦ ?_⟩
      rw [hHreq w hw]
      have hev : (fun u ↦ p + (f u⁻¹)⁻¹) =ᶠ[nhds w] ψ := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw] with u hu
        have hu0 := compl_ball_subset_ne_zero (compl_closedBall_subset_compl_ball_kwe hu)
        rw [hf_ne0 (inv_ne_zero hu0), inv_inv, inv_inv, add_sub_cancel]
      rw [← Filter.EventuallyEq.iteratedDeriv_eq (r + 1) hev,
        iteratedDeriv_const_add (Nat.succ_pos r) p]
  -- (3) Explicit `G1` with uniform positive two-sided bounds on all of `(ball 0 1)ᶜ`:
  let G1 : ℂ → ℂ := fun w ↦ F1 w⁻¹ / (w * f w⁻¹) ^ 2
  have hwf_ne : ∀ w ∈ (ball (0 : ℂ) 1)ᶜ, w * f w⁻¹ ≠ 0 := fun w hw ↦
    mul_ne_zero (compl_ball_subset_ne_zero hw) (hf_comp_ne w hw)
  have hG1c : ContinuousOn G1 (ball (0 : ℂ) 1)ᶜ :=
    (hF1c.comp (continuousOn_inv₀.mono compl_ball_subset_ne_zero) hf_inv_maps_cl).div
      ((continuousOn_id.mul hf_comp_cont).pow 2)
      (fun w hw ↦ pow_ne_zero 2 (hwf_ne w hw))
  have hG1eq : ∀ w ∈ (closedBall (0 : ℂ) 1)ᶜ, G1 w = deriv ψ w := fun w hw ↦ by
    have hw0 : w ≠ 0 := compl_ball_subset_ne_zero (compl_closedBall_subset_compl_ball_kwe hw)
    have hwinv_b : w⁻¹ ∈ ball (0 : ℂ) 1 := hf_inv_maps_open hw
    have hfw0 : f w⁻¹ ≠ 0 := hf_comp_ne w (compl_closedBall_subset_compl_ball_kwe hw)
    have h1 : HasDerivAt f (deriv f w⁻¹) w⁻¹ :=
      (hf_diff.differentiableAt (isOpen_ball.mem_nhds hwinv_b)).hasDerivAt
    have h2 : HasDerivAt (fun u : ℂ ↦ u⁻¹) (-(w ^ 2)⁻¹) w := hasDerivAt_inv hw0
    have h3 : HasDerivAt (fun u ↦ p + (f u⁻¹)⁻¹)
        (-(deriv f w⁻¹ * -(w ^ 2)⁻¹) / (f w⁻¹) ^ 2) w := by
      simpa using ((h1.comp w h2).inv hfw0).const_add p
    have hev : ψ =ᶠ[nhds w] fun u ↦ p + (f u⁻¹)⁻¹ := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw] with u hu
      have hu0 : u ≠ 0 := compl_ball_subset_ne_zero (compl_closedBall_subset_compl_ball_kwe hu)
      rw [hf_ne0 (inv_ne_zero hu0), inv_inv, inv_inv, add_sub_cancel]
    rw [(h3.congr_of_eventuallyEq hev).deriv]
    dsimp [G1]
    rw [hF1eq w⁻¹ hwinv_b]
    field_simp [hw0, hfw0]
  have hG1_ne : ∀ ζ ∈ (ball (0 : ℂ) 1)ᶜ, G1 ζ ≠ 0 := fun ζ hζ ↦ by
    dsimp [G1]
    have hF1ne : F1 ζ⁻¹ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hcF_pos (hF1bnds ζ⁻¹
      (hf_inv_maps_cl hζ)).1)
    exact div_ne_zero hF1ne (pow_ne_zero 2 (hwf_ne ζ hζ))
  have hG1_tendsto : Tendsto G1 (cobounded ℂ) (nhds (a : ℂ)) := by
    have hsub : Tendsto (fun w : ℂ ↦ ψ w / w - p / w) (cobounded ℂ) (nhds (a : ℂ)) := by
      simpa [div_eq_mul_inv] using hψ_lim.sub (tendsto_inv₀_cobounded.const_mul p)
    have hwf_lim : Tendsto (fun w : ℂ ↦ w * f w⁻¹) (cobounded ℂ) (nhds ((a : ℂ)⁻¹)) := by
      refine ((continuousAt_inv₀ (Complex.ofReal_ne_zero.mpr ha_pos.ne')).tendsto.comp hsub).congr'
        ?_
      filter_upwards [isBounded_def.mp (isBounded_closedBall (x := (0 : ℂ)) (r := 1))] with w hw
      have hw1 : 1 < ‖w‖ := by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hw
      have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
      have hψp : ψ w - p ≠ 0 :=
        sub_ne_zero.mpr (hψ_ne_p w (compl_closedBall_subset_compl_ball_kwe hw))
      change (ψ w / w - p / w)⁻¹ = w * f w⁻¹
      rw [hf_ne0 (inv_ne_zero hw0), inv_inv]; field_simp [hw0, hψp]
    have hF1_lim : Tendsto (fun w : ℂ ↦ F1 w⁻¹) (cobounded ℂ) (nhds (F1 0)) :=
      (hF1c.continuousAt (closedBall_mem_nhds (0 : ℂ) one_pos)).tendsto.comp tendsto_inv₀_cobounded
    have hF1_0 : F1 0 = (a : ℂ)⁻¹ := by
      rw [hF1eq 0 (mem_ball_self one_pos)]
      have hslope : Tendsto (fun z : ℂ ↦ f z / z) (𝓝[≠] 0) (nhds (deriv f 0)) := by
        have h0 :=
          (hf_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
        exact (hasDerivAt_iff_tendsto_slope.mp h0).congr'
          (eventually_nhdsWithin_of_forall fun _ _ ↦ by simp [slope_def_field, hf0])
      refine tendsto_nhds_unique ((hslope.comp tendsto_inv₀_cobounded').congr' ?_) hwf_lim
      filter_upwards [isBounded_def.mp (isBounded_closedBall (x := (0 : ℂ)) (r := 0))] with w _
      simp [div_inv_eq_mul, mul_comm]
    rw [hF1_0] at hF1_lim
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    have hdiv := hF1_lim.div (hwf_lim.pow 2) (pow_ne_zero 2 (inv_ne_zero ha_ne))
    rwa [show (a : ℂ)⁻¹ / ((a : ℂ)⁻¹) ^ 2 = (a : ℂ) by field_simp [ha_ne]] at hdiv
  -- Uniform positive two-sided bounds on `(ball 0 1)ᶜ` from the limit `a > 0` at `∞` + compactness:
  have hG1_bnds : ∃ c > 0, ∃ C > 0, ∀ ζ ∈ (ball (0 : ℂ) 1)ᶜ, c ≤ ‖G1 ζ‖ ∧ ‖G1 ζ‖ ≤ C := by
    have hev : ∀ᶠ w in cobounded ℂ, a / 2 ≤ ‖G1 w‖ ∧ ‖G1 w‖ ≤ 2 * a := by
      have ha_norm : ‖(a : ℂ)‖ = a := by
        rw [Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
      have hmem : Set.Icc (a / 2) (2 * a) ∈ nhds ‖(a : ℂ)‖ :=
        Icc_mem_nhds (by rw [ha_norm]; linarith) (by rw [ha_norm]; linarith)
      exact hG1_tendsto.norm.eventually hmem
    rw [Filter.hasBasis_cobounded_norm.eventually_iff] at hev
    obtain ⟨R₀, -, hR₀⟩ := hev
    let R : ℝ := max R₀ 2
    have hR1 : 1 ≤ R := by linarith [le_max_right R₀ 2]
    let K : Set ℂ := closedBall (0 : ℂ) R \ ball (0 : ℂ) 1
    have hK_cpt : IsCompact K := (isCompact_closedBall (0 : ℂ) R).diff isOpen_ball
    have hK_ne : K.Nonempty := ⟨(1 : ℂ), by simp [K, hR1]⟩
    have hK_sub : K ⊆ (ball (0 : ℂ) 1)ᶜ := fun _ hw ↦ hw.2
    obtain ⟨w_min, hw_min_K, hmin⟩ := hK_cpt.exists_isMinOn hK_ne (hG1c.mono hK_sub).norm
    obtain ⟨w_max, hw_max_K, hmax⟩ := hK_cpt.exists_isMaxOn hK_ne (hG1c.mono hK_sub).norm
    have hcK : 0 < ‖G1 w_min‖ := norm_pos_iff.mpr (hG1_ne w_min (hK_sub hw_min_K))
    have hCK : 0 < ‖G1 w_max‖ := norm_pos_iff.mpr (hG1_ne w_max (hK_sub hw_max_K))
    refine ⟨min (a / 2) ‖G1 w_min‖, lt_min (by positivity) hcK,
      max (2 * a) ‖G1 w_max‖, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun ζ hζ ↦ ?_⟩
    by_cases hR : ‖ζ‖ ≤ R
    · have hζK : ζ ∈ K := ⟨mem_closedBall_zero_iff.mpr hR, hζ⟩
      exact ⟨(min_le_right _ _).trans (hmin hζK), (hmax hζK).trans (le_max_right _ _)⟩
    · push Not at hR
      have hζR0 : R₀ ≤ ‖ζ‖ := (le_max_left R₀ 2).trans hR.le
      exact ⟨(min_le_left _ _).trans (hR₀ hζR0).1, (hR₀ hζR0).2.trans (le_max_left _ _)⟩
  exact ⟨hψ_ck, hψ_iter_ext, G1, hG1c, hG1eq, hG1_bnds⟩

/-- **Full Exterior Kellogg–Warschawski Theorem (higher order $k \ge 1$).**
Let $D \subset \mathbb{C}$ be a $C^{k,\alpha}$-smooth Jordan domain ($k \ge 1$, $0 < \alpha < 1$),
and let $\varphi = \mathrm{exteriorConformalMap}(D)$ and $\psi = \mathrm{exteriorConformalInv}(D)$.
Then:
1. $\psi \in C^{k,\alpha}(\mathbb{T})$ (`Fourier.IsCircleCkHolder k α ψ`),
2. for every $0 \le j \le k$, `iteratedDeriv j ψ` extends continuously to `(Metric.ball 0 1)ᶜ` and
   `iteratedDeriv j φ` extends continuously to `Dᶜ`,
3. `deriv ψ` and `deriv φ` admit continuous extensions $G_1$ on `(Metric.ball 0 1)ᶜ` and $F_1$ on
   `Dᶜ` with uniform positive two-sided bounds $0 < c \le \|G_1(\zeta)\| \le C$ and
   $0 < c' \le \|F_1(z)\| \le C'$, satisfying $F_1(\psi(\zeta)) G_1(\zeta) = 1$ for
   $\zeta \in (\mathbb{D})^c$ and $F_1(z) G_1(\varphi(z)) = 1$ for $z \in D^c$. -/
theorem kelloggWarschawski_exterior {k : ℕ} {α : ℝ} {D : Set ℂ}
    (hk : 1 ≤ k) (hα0 : 0 < α) (hα1 : α < 1) (hD : IsCkHolderJordanDomain k α D) :
    let φ := exteriorConformalMap D
    let ψ := exteriorConformalInv D
    Fourier.IsCircleCkHolder k α ψ ∧
      (∀ j ≤ k, ∃ Gj : ℂ → ℂ, ContinuousOn Gj (ball (0 : ℂ) 1)ᶜ ∧
        ∀ w ∈ (closedBall (0 : ℂ) 1)ᶜ, Gj w = iteratedDeriv j ψ w) ∧
      (∀ j ≤ k, ∃ Fj : ℂ → ℂ, ContinuousOn Fj Dᶜ ∧
        ∀ z ∈ (closure D)ᶜ, Fj z = iteratedDeriv j φ z) ∧
      (∃ G1 F1 : ℂ → ℂ,
        ContinuousOn G1 (ball (0 : ℂ) 1)ᶜ ∧
        ContinuousOn F1 Dᶜ ∧
        (∀ w ∈ (closedBall (0 : ℂ) 1)ᶜ, G1 w = deriv ψ w) ∧
        (∀ z ∈ (closure D)ᶜ, F1 z = deriv φ z) ∧
        (∀ ζ ∈ (ball (0 : ℂ) 1)ᶜ, F1 (ψ ζ) * G1 ζ = 1) ∧
        (∀ z ∈ Dᶜ, F1 z * G1 (φ z) = 1) ∧
        (∃ c > 0, ∃ C > 0, ∀ ζ ∈ (ball (0 : ℂ) 1)ᶜ, c ≤ ‖G1 ζ‖ ∧ ‖G1 ζ‖ ≤ C) ∧
        (∃ c' > 0, ∃ C' > 0, ∀ z ∈ Dᶜ, c' ≤ ‖F1 z‖ ∧ ‖F1 z‖ ≤ C')) := by
  intro φ ψ
  have hJ : TauCeti.IsJordanDomain D := hD.isJordanDomain
  obtain ⟨hψ_ck, hψ_iter, G1, hG1c, hG1eq, c, hc_pos, C, hC_pos, hG1bnds⟩ :=
    kelloggWarschawski_exterior_inv hk hα0 hα1 hD
  have hG1ne : ∀ ζ ∈ (ball (0 : ℂ) 1)ᶜ, G1 ζ ≠ 0 := fun ζ hζ ↦
    norm_pos_iff.mp (lt_of_lt_of_le hc_pos (hG1bnds ζ hζ).1)
  have hφ_iter := exists_continuousOn_iteratedDeriv_inverse
    (exteriorConformalInv_differentiableOn hJ) (exteriorConformalMap_continuousOn hJ)
    (exteriorConformalMap_differentiableOn hJ)
    (exteriorConformalMap_bijOn_compl hJ).mapsTo
    (exteriorConformalMap_bijOn_compl_closure hJ).mapsTo
    (exteriorConformalInv_leftInvOn hJ)
    hG1c hG1eq hG1ne hψ_iter
  let F1 : ℂ → ℂ := fun z ↦ (G1 (φ z))⁻¹
  have hF1c : ContinuousOn F1 Dᶜ :=
    (hG1c.comp (exteriorConformalMap_continuousOn hJ)
      (exteriorConformalMap_bijOn_compl hJ).mapsTo).inv₀
      (fun z hz ↦ hG1ne (φ z) ((exteriorConformalMap_bijOn_compl hJ).mapsTo hz))
  have hF1eq : ∀ z ∈ (closure D)ᶜ, F1 z = deriv φ z := fun z hz ↦ by
    dsimp [F1]
    have hφz : φ z ∈ (closedBall (0 : ℂ) 1)ᶜ :=
      (exteriorConformalMap_bijOn_compl_closure hJ).mapsTo hz
    rw [hG1eq (φ z) hφz]
    have hψ_at : HasDerivAt ψ (deriv ψ (φ z)) (φ z) :=
      ((exteriorConformalInv_differentiableOn hJ).differentiableAt
        (isClosed_closedBall.isOpen_compl.mem_nhds hφz)).hasDerivAt
    have hφ_at : HasDerivAt φ (deriv φ z) z :=
      ((exteriorConformalMap_differentiableOn hJ).differentiableAt
        (isClosed_closure.isOpen_compl.mem_nhds hz)).hasDerivAt
    have hev : id =ᶠ[nhds z] ψ ∘ φ := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz] with u hu
      exact (exteriorConformalInv_leftInvOn hJ (compl_closure_subset_compl_kwe D hu)).symm
    have h1 : deriv ψ (φ z) * deriv φ z = 1 :=
      ((hψ_at.comp z hφ_at).congr_of_eventuallyEq hev).unique (hasDerivAt_id z)
    exact (eq_inv_of_mul_eq_one_right h1).symm
  have hF1_mul_G1_comp : ∀ ζ ∈ (ball (0 : ℂ) 1)ᶜ, F1 (ψ ζ) * G1 ζ = 1 := fun ζ hζ ↦ by
    dsimp [F1, φ, ψ]
    rw [exteriorConformalInv_rightInvOn hJ hζ, inv_mul_cancel₀ (hG1ne ζ hζ)]
  have hF1_mul_G1 : ∀ z ∈ Dᶜ, F1 z * G1 (φ z) = 1 := fun z hz ↦ by
    dsimp [F1]
    exact inv_mul_cancel₀ (hG1ne (φ z) ((exteriorConformalMap_bijOn_compl hJ).mapsTo hz))
  have hF1bnds : ∃ c' > 0, ∃ C' > 0, ∀ z ∈ Dᶜ, c' ≤ ‖F1 z‖ ∧ ‖F1 z‖ ≤ C' := by
    refine ⟨C⁻¹, inv_pos.mpr hC_pos, c⁻¹, inv_pos.mpr hc_pos, fun z hz ↦ ?_⟩
    have hφz := (exteriorConformalMap_bijOn_compl hJ).mapsTo hz
    dsimp [F1]
    rw [norm_inv]
    exact ⟨inv_anti₀ (lt_of_lt_of_le hc_pos (hG1bnds (φ z) hφz).1) (hG1bnds (φ z) hφz).2,
      inv_anti₀ hc_pos (hG1bnds (φ z) hφz).1⟩
  exact ⟨hψ_ck, hψ_iter, hφ_iter, G1, F1, hG1c, hF1c, hG1eq, hF1eq, hF1_mul_G1_comp, hF1_mul_G1,
    ⟨c, hc_pos, C, hC_pos, hG1bnds⟩, hF1bnds⟩

/-! ### Section 3: Canonical boundary derivative extensions and boundary supremum norm -/

/-- Canonical continuous extension of `deriv (exteriorConformalInv D)` to `(Metric.ball 0 1)ᶜ`:
equals `deriv (exteriorConformalInv D) ζ` for `1 < ‖ζ‖`, and the continuous boundary limit
`lim_{w → ζ, 1 < ‖w‖} deriv (exteriorConformalInv D) w` for `ζ ∈ sphere 0 1`. -/
noncomputable def exteriorConformalInvDerivExt (D : Set ℂ) (ζ : ℂ) : ℂ :=
  limUnder (𝓝[(closedBall (0 : ℂ) 1)ᶜ] ζ) (deriv (exteriorConformalInv D))

/-- Definitional unfolding of `Complex.exteriorConformalInvDerivExt`. -/
theorem exteriorConformalInvDerivExt_def (D : Set ℂ) :
    exteriorConformalInvDerivExt D =
      fun ζ ↦ limUnder (𝓝[(closedBall (0 : ℂ) 1)ᶜ] ζ) (deriv (exteriorConformalInv D)) := rfl

/-- Canonical continuous extension of `deriv (exteriorConformalMap D)` to `Dᶜ`:
equals `deriv (exteriorConformalMap D) z` for `z ∈ (closure D)ᶜ`, and the continuous boundary
limit `lim_{w → z, w ∈ (closure D)ᶜ} deriv (exteriorConformalMap D) w` for `z ∈ frontier D`. -/
noncomputable def exteriorConformalMapDerivExt (D : Set ℂ) (z : ℂ) : ℂ :=
  limUnder (𝓝[(closure D)ᶜ] z) (deriv (exteriorConformalMap D))

/-- Definitional unfolding of `Complex.exteriorConformalMapDerivExt`. -/
theorem exteriorConformalMapDerivExt_def (D : Set ℂ) :
    exteriorConformalMapDerivExt D =
      fun z ↦ limUnder (𝓝[(closure D)ᶜ] z) (deriv (exteriorConformalMap D)) := rfl

/-- Boundary $L^\infty$ supremum norm $\|\varphi'\|_{L^\infty(\partial D)}$ of the continuous
boundary extension of `deriv (exteriorConformalMap D)`. -/
noncomputable def exteriorConformalDerivSupNorm (D : Set ℂ) : ℝ :=
  sSup ((fun z ↦ ‖exteriorConformalMapDerivExt D z‖) '' frontier D)

/-- Definitional unfolding of `Complex.exteriorConformalDerivSupNorm`. -/
theorem exteriorConformalDerivSupNorm_def (D : Set ℂ) :
    exteriorConformalDerivSupNorm D =
      sSup ((fun z ↦ ‖exteriorConformalMapDerivExt D z‖) '' frontier D) := rfl

private lemma limUnder_nhdsWithin_eq_of_continuousOn {s u : Set ℂ} {f g : ℂ → ℂ} {x : ℂ}
    (hg : ContinuousOn g s) (hu : u ⊆ s) (hcl : x ∈ closure u) (hx : x ∈ s)
    (heq : ∀ w ∈ u, g w = f w) :
    limUnder (𝓝[u] x) f = g x := by
  have : NeBot (𝓝[u] x) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact (((hg x hx).mono_left (nhdsWithin_mono x hu)).congr'
    (eventually_nhdsWithin_of_forall fun w hw ↦ heq w hw)).limUnder_eq

/-- Any continuous extension of `deriv (exteriorConformalInv D)` to `(ball 0 1)ᶜ` coincides with
`Complex.exteriorConformalInvDerivExt D` on `(ball 0 1)ᶜ`. -/
theorem eqOn_exteriorConformalInvDerivExt {D : Set ℂ} {G1 : ℂ → ℂ}
    (hG1c : ContinuousOn G1 (ball (0 : ℂ) 1)ᶜ)
    (hG1eq : ∀ w ∈ (closedBall (0 : ℂ) 1)ᶜ, G1 w = deriv (exteriorConformalInv D) w) :
    EqOn G1 (exteriorConformalInvDerivExt D) (ball (0 : ℂ) 1)ᶜ := fun ζ hζ ↦ by
  rw [exteriorConformalInvDerivExt_def]
  exact (limUnder_nhdsWithin_eq_of_continuousOn hG1c compl_closedBall_subset_compl_ball_kwe
    (closure_compl_closedBall_eq_compl_ball.symm ▸ hζ) hζ hG1eq).symm

/-- Any continuous extension of `deriv (exteriorConformalMap D)` to `Dᶜ` coincides with
`Complex.exteriorConformalMapDerivExt D` on `Dᶜ`. -/
theorem eqOn_exteriorConformalMapDerivExt {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {F1 : ℂ → ℂ} (hF1c : ContinuousOn F1 Dᶜ)
    (hF1eq : ∀ z ∈ (closure D)ᶜ, F1 z = deriv (exteriorConformalMap D) z) :
    EqOn F1 (exteriorConformalMapDerivExt D) Dᶜ := fun z hz ↦ by
  rw [exteriorConformalMapDerivExt_def]
  exact (limUnder_nhdsWithin_eq_of_continuousOn hF1c (compl_closure_subset_compl_kwe D)
    (closure_compl_closure_eq_compl hD |>.symm ▸ hz) hz hF1eq).symm

/-- On the open exterior `(closedBall 0 1)ᶜ`, `Complex.exteriorConformalInvDerivExt D` agrees with
`deriv (exteriorConformalInv D)` for every planar Jordan domain `D`. -/
@[simp]
theorem exteriorConformalInvDerivExt_eq_deriv_of_isJordanDomain {D : Set ℂ}
    (hD : TauCeti.IsJordanDomain D) {w : ℂ} (hw : w ∈ (closedBall (0 : ℂ) 1)ᶜ) :
    exteriorConformalInvDerivExt D w = deriv (exteriorConformalInv D) w := by
  have hopen : IsOpen (closedBall (0 : ℂ) 1)ᶜ := isClosed_closedBall.isOpen_compl
  have hcont : ContinuousOn (deriv (exteriorConformalInv D)) (closedBall (0 : ℂ) 1)ᶜ :=
    (exteriorConformalInv_differentiableOn hD).deriv hopen |>.continuousOn
  rw [exteriorConformalInvDerivExt_def]
  exact limUnder_nhdsWithin_eq_of_continuousOn hcont Subset.rfl (subset_closure hw) hw fun _ _ ↦ rfl

/-- On the open exterior `(closure D)ᶜ`, `Complex.exteriorConformalMapDerivExt D` agrees with
`deriv (exteriorConformalMap D)` for every planar Jordan domain `D`. -/
@[simp]
theorem exteriorConformalMapDerivExt_eq_deriv_of_isJordanDomain {D : Set ℂ}
    (hD : TauCeti.IsJordanDomain D) {z : ℂ} (hz : z ∈ (closure D)ᶜ) :
    exteriorConformalMapDerivExt D z = deriv (exteriorConformalMap D) z := by
  have hopen : IsOpen (closure D)ᶜ := isClosed_closure.isOpen_compl
  have hcont : ContinuousOn (deriv (exteriorConformalMap D)) (closure D)ᶜ :=
    (exteriorConformalMap_differentiableOn hD).deriv hopen |>.continuousOn
  rw [exteriorConformalMapDerivExt_def]
  exact limUnder_nhdsWithin_eq_of_continuousOn hcont Subset.rfl (subset_closure hz) hz fun _ _ ↦ rfl

/-- Continuity of `Complex.exteriorConformalInvDerivExt D` on `(ball 0 1)ᶜ`. -/
theorem exteriorConformalInvDerivExt_continuousOn {k : ℕ} {α : ℝ} {D : Set ℂ}
    (hk : 1 ≤ k) (hα0 : 0 < α) (hα1 : α < 1) (hD : IsCkHolderJordanDomain k α D) :
    ContinuousOn (exteriorConformalInvDerivExt D) (ball (0 : ℂ) 1)ᶜ := by
  obtain ⟨_, _, G1, hG1c, hG1eq, _⟩ := kelloggWarschawski_exterior_inv hk hα0 hα1 hD
  exact hG1c.congr fun ζ hζ ↦ (eqOn_exteriorConformalInvDerivExt hG1c hG1eq hζ).symm

/-- `Complex.exteriorConformalInvDerivExt D` agrees with `deriv (exteriorConformalInv D)` on
`(closedBall 0 1)ᶜ`. -/
theorem exteriorConformalInvDerivExt_eq_deriv {k : ℕ} {α : ℝ} {D : Set ℂ}
    (hk : 1 ≤ k) (hα0 : 0 < α) (hα1 : α < 1) (hD : IsCkHolderJordanDomain k α D)
    {w : ℂ} (hw : w ∈ (closedBall (0 : ℂ) 1)ᶜ) :
    exteriorConformalInvDerivExt D w = deriv (exteriorConformalInv D) w := by
  obtain ⟨_, _, G1, hG1c, hG1eq, _⟩ := kelloggWarschawski_exterior_inv hk hα0 hα1 hD
  rw [← eqOn_exteriorConformalInvDerivExt hG1c hG1eq (compl_closedBall_subset_compl_ball_kwe hw),
    hG1eq w hw]

/-- Uniform positive two-sided bounds on `Complex.exteriorConformalInvDerivExt D` across
`(ball 0 1)ᶜ`. -/
theorem exteriorConformalInvDerivExt_bounds {k : ℕ} {α : ℝ} {D : Set ℂ}
    (hk : 1 ≤ k) (hα0 : 0 < α) (hα1 : α < 1) (hD : IsCkHolderJordanDomain k α D) :
    ∃ c > 0, ∃ C > 0, ∀ ζ ∈ (ball (0 : ℂ) 1)ᶜ,
      c ≤ ‖exteriorConformalInvDerivExt D ζ‖ ∧ ‖exteriorConformalInvDerivExt D ζ‖ ≤ C := by
  obtain ⟨_, _, G1, hG1c, hG1eq, c, hc, C, hC, hbnds⟩ :=
    kelloggWarschawski_exterior_inv hk hα0 hα1 hD
  exact ⟨c, hc, C, hC, fun ζ hζ ↦ by
    rw [← eqOn_exteriorConformalInvDerivExt hG1c hG1eq hζ]; exact hbnds ζ hζ⟩

/-- Nonvanishing of `Complex.exteriorConformalInvDerivExt D` on `(ball 0 1)ᶜ`. -/
theorem exteriorConformalInvDerivExt_ne_zero {k : ℕ} {α : ℝ} {D : Set ℂ}
    (hk : 1 ≤ k) (hα0 : 0 < α) (hα1 : α < 1) (hD : IsCkHolderJordanDomain k α D)
    {ζ : ℂ} (hζ : ζ ∈ (ball (0 : ℂ) 1)ᶜ) :
    exteriorConformalInvDerivExt D ζ ≠ 0 := by
  obtain ⟨c, hc, _, _, hbnds⟩ := exteriorConformalInvDerivExt_bounds hk hα0 hα1 hD
  exact norm_pos_iff.mp (lt_of_lt_of_le hc (hbnds ζ hζ).1)

/-- Continuity of `Complex.exteriorConformalMapDerivExt D` on `Dᶜ`. -/
theorem exteriorConformalMapDerivExt_continuousOn {k : ℕ} {α : ℝ} {D : Set ℂ}
    (hk : 1 ≤ k) (hα0 : 0 < α) (hα1 : α < 1) (hD : IsCkHolderJordanDomain k α D) :
    ContinuousOn (exteriorConformalMapDerivExt D) Dᶜ := by
  obtain ⟨_, _, _, _, F1, _, hF1c, _, hF1eq, _⟩ := kelloggWarschawski_exterior hk hα0 hα1 hD
  exact hF1c.congr fun z hz ↦
    (eqOn_exteriorConformalMapDerivExt hD.isJordanDomain hF1c hF1eq hz).symm

/-- `Complex.exteriorConformalMapDerivExt D` agrees with `deriv (exteriorConformalMap D)` on
`(closure D)ᶜ`. -/
theorem exteriorConformalMapDerivExt_eq_deriv {k : ℕ} {α : ℝ} {D : Set ℂ}
    (hk : 1 ≤ k) (hα0 : 0 < α) (hα1 : α < 1) (hD : IsCkHolderJordanDomain k α D)
    {z : ℂ} (hz : z ∈ (closure D)ᶜ) :
    exteriorConformalMapDerivExt D z = deriv (exteriorConformalMap D) z := by
  obtain ⟨_, _, _, _, F1, _, hF1c, _, hF1eq, _⟩ := kelloggWarschawski_exterior hk hα0 hα1 hD
  rw [← eqOn_exteriorConformalMapDerivExt hD.isJordanDomain hF1c hF1eq
      (compl_closure_subset_compl_kwe D hz), hF1eq z hz]

/-- Uniform positive two-sided bounds on `Complex.exteriorConformalMapDerivExt D` across `Dᶜ`. -/
theorem exteriorConformalMapDerivExt_bounds {k : ℕ} {α : ℝ} {D : Set ℂ}
    (hk : 1 ≤ k) (hα0 : 0 < α) (hα1 : α < 1) (hD : IsCkHolderJordanDomain k α D) :
    ∃ c > 0, ∃ C > 0, ∀ z ∈ Dᶜ,
      c ≤ ‖exteriorConformalMapDerivExt D z‖ ∧ ‖exteriorConformalMapDerivExt D z‖ ≤ C := by
  obtain ⟨_, _, _, _, F1, _, hF1c, _, hF1eq, _, _, _, c, hc, C, hC, hbnds⟩ :=
    kelloggWarschawski_exterior hk hα0 hα1 hD
  exact ⟨c, hc, C, hC, fun z hz ↦ by
    rw [← eqOn_exteriorConformalMapDerivExt hD.isJordanDomain hF1c hF1eq hz]; exact hbnds z hz⟩

/-- Reciprocal derivative identity on `Dᶜ`. -/
theorem exteriorConformalMapDerivExt_mul_invDerivExt_eq_one {k : ℕ} {α : ℝ} {D : Set ℂ}
    (hk : 1 ≤ k) (hα0 : 0 < α) (hα1 : α < 1) (hD : IsCkHolderJordanDomain k α D)
    {z : ℂ} (hz : z ∈ Dᶜ) :
    exteriorConformalMapDerivExt D z *
      exteriorConformalInvDerivExt D (exteriorConformalMap D z) = 1 := by
  obtain ⟨_, _, _, G1, F1, hG1c, hF1c, hG1eq, hF1eq, _, hprod, _⟩ :=
    kelloggWarschawski_exterior hk hα0 hα1 hD
  rw [← eqOn_exteriorConformalMapDerivExt hD.isJordanDomain hF1c hF1eq hz,
    ← eqOn_exteriorConformalInvDerivExt hG1c hG1eq
      ((exteriorConformalMap_bijOn_compl hD.isJordanDomain).mapsTo hz)]
  exact hprod z hz

/-- Reciprocal derivative identity on `(ball 0 1)ᶜ`. -/
theorem exteriorConformalMapDerivExt_comp_mul_invDerivExt_eq_one {k : ℕ} {α : ℝ} {D : Set ℂ}
    (hk : 1 ≤ k) (hα0 : 0 < α) (hα1 : α < 1) (hD : IsCkHolderJordanDomain k α D)
    {ζ : ℂ} (hζ : ζ ∈ (ball (0 : ℂ) 1)ᶜ) :
    exteriorConformalMapDerivExt D (exteriorConformalInv D ζ) *
      exteriorConformalInvDerivExt D ζ = 1 := by
  obtain ⟨_, _, _, G1, F1, hG1c, hF1c, hG1eq, hF1eq, hprod, _⟩ :=
    kelloggWarschawski_exterior hk hα0 hα1 hD
  rw [← eqOn_exteriorConformalMapDerivExt hD.isJordanDomain hF1c hF1eq
      ((exteriorConformalInv_bijOn_compl_ball hD.isJordanDomain).mapsTo hζ),
    ← eqOn_exteriorConformalInvDerivExt hG1c hG1eq hζ]
  exact hprod ζ hζ

/-- Positivity of `Complex.exteriorConformalDerivSupNorm D` on any `C^{k,α}` Jordan domain. -/
theorem exteriorConformalDerivSupNorm_pos {k : ℕ} {α : ℝ} {D : Set ℂ}
    (hk : 1 ≤ k) (hα0 : 0 < α) (hα1 : α < 1) (hD : IsCkHolderJordanDomain k α D) :
    0 < exteriorConformalDerivSupNorm D := by
  obtain ⟨c, hc, C, _, hbnds⟩ := exteriorConformalMapDerivExt_bounds hk hα0 hα1 hD
  obtain ⟨z₀, hz₀⟩ := hD.isJordanDomain.frontier_nonempty
  have hbdd : BddAbove ((fun z ↦ ‖exteriorConformalMapDerivExt D z‖) '' frontier D) :=
    ⟨C, by
      rintro _ ⟨z, hz, rfl⟩
      exact (hbnds z (frontier_subset_compl_kwe hD.isJordanDomain.isOpen hz)).2⟩
  rw [exteriorConformalDerivSupNorm_def]
  exact lt_of_lt_of_le hc
    ((hbnds z₀ (frontier_subset_compl_kwe hD.isJordanDomain.isOpen hz₀)).1.trans
      (le_csSup hbdd ⟨z₀, hz₀, rfl⟩))

/-- **Exterior maximum modulus bound for `φ'`:** for every `z ∈ Dᶜ`,
`‖exteriorConformalMapDerivExt D z‖ ≤ exteriorConformalDerivSupNorm D`. -/
theorem norm_exteriorConformalMapDerivExt_le_supNorm {k : ℕ} {α : ℝ} {D : Set ℂ}
    (hk : 1 ≤ k) (hα0 : 0 < α) (hα1 : α < 1) (hD : IsCkHolderJordanDomain k α D)
    {z : ℂ} (hz : z ∈ Dᶜ) :
    ‖exteriorConformalMapDerivExt D z‖ ≤ exteriorConformalDerivSupNorm D := by
  have hJ := hD.isJordanDomain
  obtain ⟨_, _, C, _, hbnds⟩ := exteriorConformalMapDerivExt_bounds hk hα0 hα1 hD
  have hFd : DifferentiableOn ℂ (exteriorConformalMapDerivExt D) (closure D)ᶜ :=
    ((exteriorConformalMap_differentiableOn hJ).deriv isClosed_closure.isOpen_compl).congr
      fun w hw ↦ exteriorConformalMapDerivExt_eq_deriv hk hα0 hα1 hD hw
  have hFb : IsBoundedUnder (· ≤ ·) (cobounded ℂ)
      fun w ↦ ‖exteriorConformalMapDerivExt D w‖ := by
    refine ⟨C, Filter.eventually_map.mpr ?_⟩
    obtain ⟨M_D, hM_D⟩ := hJ.isBounded.subset_closedBall 0
    filter_upwards [isBounded_def.mp (isBounded_closedBall (x := (0 : ℂ)) (r := M_D))] with w hw
    have hw_gt : M_D < ‖w‖ := by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hw
    exact (hbnds w fun hwD ↦ not_lt.mpr (mem_closedBall_zero_iff.mp (hM_D hwD)) hw_gt).2
  have hbdd : BddAbove ((fun w ↦ ‖exteriorConformalMapDerivExt D w‖) '' frontier D) :=
    ⟨C, by rintro _ ⟨w, hw, rfl⟩; exact (hbnds w (frontier_subset_compl_kwe hJ.isOpen hw)).2⟩
  exact norm_le_of_forall_frontier_norm_le_exterior hJ
    (exteriorConformalMapDerivExt_continuousOn hk hα0 hα1 hD) hFd hFb
    (fun w hw ↦ by rw [exteriorConformalDerivSupNorm_def]; exact le_csSup hbdd ⟨w, hw, rfl⟩) z hz

/-- Reciprocal boundary-infimum identity: `exteriorConformalDerivSupNorm D` equals the reciprocal
of the infimum of `‖exteriorConformalInvDerivExt D ζ‖` over `ζ ∈ sphere 0 1`. -/
theorem exteriorConformalDerivSupNorm_eq_inv_sInf {k : ℕ} {α : ℝ} {D : Set ℂ}
    (hk : 1 ≤ k) (hα0 : 0 < α) (hα1 : α < 1) (hD : IsCkHolderJordanDomain k α D) :
    exteriorConformalDerivSupNorm D =
      (sInf ((fun ζ ↦ ‖exteriorConformalInvDerivExt D ζ‖) '' sphere (0 : ℂ) 1))⁻¹ := by
  have hJ := hD.isJordanDomain
  set S_F : Set ℝ := (fun z ↦ ‖exteriorConformalMapDerivExt D z‖) '' frontier D
  set S_G : Set ℝ := (fun ζ ↦ ‖exteriorConformalInvDerivExt D ζ‖) '' sphere (0 : ℂ) 1
  obtain ⟨cG, hcG_pos, _, _, hGbnds⟩ := exteriorConformalInvDerivExt_bounds hk hα0 hα1 hD
  obtain ⟨_, _, CF, _, hFbnds⟩ := exteriorConformalMapDerivExt_bounds hk hα0 hα1 hD
  have hSG_ne : S_G.Nonempty := ⟨‖exteriorConformalInvDerivExt D 1‖, 1, by simp, rfl⟩
  have hSF_ne : S_F.Nonempty :=
    let ⟨z₀, hz₀⟩ := hJ.frontier_nonempty; ⟨‖exteriorConformalMapDerivExt D z₀‖, z₀, hz₀, rfl⟩
  have hSG_bdd : BddBelow S_G :=
    ⟨cG, by rintro _ ⟨ζ, hζ, rfl⟩; exact (hGbnds ζ (sphere_subset_compl_ball_kwe hζ)).1⟩
  have hSF_bdd : BddAbove S_F :=
    ⟨CF, by rintro _ ⟨z, hz, rfl⟩; exact (hFbnds z (frontier_subset_compl_kwe hJ.isOpen hz)).2⟩
  have hinf_pos : 0 < sInf S_G := lt_of_lt_of_le hcG_pos (le_csInf hSG_ne fun _ ⟨ζ, hζ, hEq⟩ ↦
    hEq ▸ (hGbnds ζ (sphere_subset_compl_ball_kwe hζ)).1)
  have hsup_pos : 0 < sSup S_F := by
    simpa [exteriorConformalDerivSupNorm_def] using exteriorConformalDerivSupNorm_pos hk hα0 hα1 hD
  have hnorm_rec : ∀ ζ ∈ sphere (0 : ℂ) 1,
      ‖exteriorConformalMapDerivExt D (exteriorConformalInv D ζ)‖ =
        ‖exteriorConformalInvDerivExt D ζ‖⁻¹ := fun ζ hζ ↦ by
    have hnorm := congrArg norm (exteriorConformalMapDerivExt_comp_mul_invDerivExt_eq_one hk hα0
      hα1 hD (sphere_subset_compl_ball_kwe hζ))
    rw [norm_mul, norm_one] at hnorm
    exact eq_inv_of_mul_eq_one_left hnorm
  rw [exteriorConformalDerivSupNorm_def]
  apply le_antisymm
  · refine csSup_le hSF_ne ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨ζ, hζ, rfl⟩ := (exteriorConformalInv_bijOn_sphere hJ).surjOn hz
    dsimp only; rw [hnorm_rec ζ hζ]
    exact inv_anti₀ hinf_pos (csInf_le hSG_bdd ⟨ζ, hζ, rfl⟩)
  · rw [inv_le_comm₀ hinf_pos hsup_pos]
    refine le_csInf hSG_ne ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    have hle : ‖exteriorConformalMapDerivExt D (exteriorConformalInv D ζ)‖ ≤ sSup S_F :=
      le_csSup hSF_bdd ⟨exteriorConformalInv D ζ,
        (exteriorConformalInv_bijOn_sphere hJ).mapsTo hζ, rfl⟩
    rw [hnorm_rec ζ hζ] at hle
    exact (inv_le_comm₀ (lt_of_lt_of_le hcG_pos (hGbnds ζ (sphere_subset_compl_ball_kwe hζ)).1)
      hsup_pos).mp hle

end Complex
