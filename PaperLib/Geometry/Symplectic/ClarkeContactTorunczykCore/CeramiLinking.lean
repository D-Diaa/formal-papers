module

public import PaperLib.Geometry.SymplecticFloer.LinkingMinimax
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Cerami-Condition Rabinowitz Linking Minimax Theorem

This module proves the finite-dimensional Rabinowitz linking minimax theorem under the
Cerami compactness condition, removing the global Lipschitz bound on the gradient from
the classical Palais–Smale formulation.

## Main results

- `PaperLib.SymplecticFloer.ClarkeContactTorunczykCore.exists_deformation_of_cerami_bound`:
  localized negative-gradient deformation lemma on a finite-dimensional inner product
  space under a Cerami lower bound on an energy strip.
- `PaperLib.SymplecticFloer.ClarkeContactTorunczykCore.exists_critPt_linkingMinimax_of_cerami`:
  existence of a critical point with critical value at least `γ` for a `C²` (i.e. `C¹`
  gradient) functional satisfying linking geometry and the Cerami condition.
- `PaperLib.SymplecticFloer.ClarkeContactTorunczykCore.exists_critPt_quarticSaddle_cerami`:
  unconditional finite-dimensional witness on `WithLp 2 (ℝ × ℝ)` with unbounded Hessian.

All proofs use standard Lean axioms only.
-/

public section

open Filter Metric Set Topology

namespace PaperLib.SymplecticFloer.ClarkeContactTorunczykCore

section CeramiDeformation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma contDiff_one_of_hasFDerivAt_innerSL {F : V → ℝ} {gF : V → V}
    (hF : ∀ x, HasFDerivAt F (innerSL ℝ (gF x)) x) (hgF : ContDiff ℝ 1 gF) :
    ContDiff ℝ 1 F := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hF x).differentiableAt, ?_⟩
  have heq : fderiv ℝ F = fun x ↦ innerSL ℝ (gF x) := funext fun x ↦ (hF x).fderiv
  rw [heq]
  exact (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).continuous.comp hgF.continuous

private lemma cerami_weight_inner_bound (x v : V) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    2 * inner ℝ x (-s • (((1 + ‖x‖ ^ 2) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2)) • v)) ≤
      1 + ‖x‖ ^ 2 := by
  have h1x : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hden : 0 < 1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2 := by positivity
  have hnorm_smul :
      ‖-s • (((1 + ‖x‖ ^ 2) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2)) • v)‖ ≤
        ((1 + ‖x‖ ^ 2) * ‖v‖) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2) := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg hs0, abs_of_pos (div_pos h1x hden)]
    calc
      s * ((1 + ‖x‖ ^ 2) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2) * ‖v‖)
        ≤ 1 * ((1 + ‖x‖ ^ 2) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2) * ‖v‖) := by
          gcongr
      _ = ((1 + ‖x‖ ^ 2) * ‖v‖) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2) := by ring
  have hinner :
      inner ℝ x (-s • (((1 + ‖x‖ ^ 2) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2)) • v)) ≤
        ‖x‖ * ‖-s • (((1 + ‖x‖ ^ 2) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2)) • v)‖ :=
    real_inner_le_norm _ _
  have hstep :
      2 * inner ℝ x (-s • (((1 + ‖x‖ ^ 2) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2)) • v)) ≤
        (2 * ‖x‖ * ((1 + ‖x‖ ^ 2) * ‖v‖)) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2) := by
    have hmul :
        ‖x‖ * ‖-s • (((1 + ‖x‖ ^ 2) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2)) • v)‖ ≤
          ‖x‖ * (((1 + ‖x‖ ^ 2) * ‖v‖) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hnorm_smul (norm_nonneg x)
    linarith [show 2 * (‖x‖ * (((1 + ‖x‖ ^ 2) * ‖v‖) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2))) =
      (2 * ‖x‖ * ((1 + ‖x‖ ^ 2) * ‖v‖)) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2) by ring]
  refine hstep.trans ?_
  rw [div_le_iff₀ hden]
  have hkey : 2 * ‖x‖ * ‖v‖ ≤ 1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg (1 - ‖x‖ * ‖v‖), sq_nonneg ‖v‖]
  nlinarith

private lemma cerami_exp_norm_sq_bound [CompleteSpace V]
    {W : V → V} {K : NNReal} (hW : LipschitzWith K W)
    (hgrow : ∀ y : V, 2 * inner ℝ y (W y) ≤ 1 + ‖y‖ ^ 2)
    (x : V) {t : ℝ} (ht : 0 ≤ t) :
    1 + ‖ODE.globalSolution W hW x t‖ ^ 2 ≤ Real.exp t * (1 + ‖x‖ ^ 2) := by
  let φ : ℝ → V := ODE.globalSolution W hW x
  let E : ℝ → ℝ := fun s ↦ Real.exp (-s) * (1 + ‖φ s‖ ^ 2)
  have hE_deriv : ∀ s : ℝ,
      HasDerivAt E
        (Real.exp (-s) * (2 * inner ℝ (φ s) (W (φ s)) - (1 + ‖φ s‖ ^ 2))) s := by
    intro s
    have hsol : HasDerivAt φ (W (φ s)) s := ODE.hasDerivAt_globalSolution W hW x s
    have hnorm_sq : HasDerivAt (fun r ↦ 1 + ‖φ r‖ ^ 2) (2 * inner ℝ (φ s) (W (φ s))) s := by
      have h1 : HasDerivAt (fun r ↦ inner ℝ (φ r) (φ r)) (2 * inner ℝ (φ s) (W (φ s))) s := by
        convert hsol.inner ℝ hsol using 1
        rw [real_inner_comm (W (φ s)) (φ s)]
        ring
      have heq : (fun r ↦ 1 + ‖φ r‖ ^ 2) = (fun r ↦ (1 : ℝ) + inner ℝ (φ r) (φ r)) := by
        ext r
        rw [real_inner_self_eq_norm_sq]
      rw [heq]
      exact h1.const_add (1 : ℝ)
    have hexp : HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
      have h := (hasDerivAt_id s).neg.exp
      simpa using h
    convert hexp.mul hnorm_sq using 1
    ring
  have hE_anti : Antitone E := by
    refine antitone_of_deriv_nonpos (fun s ↦ (hE_deriv s).differentiableAt) fun s ↦ ?_
    rw [(hE_deriv s).deriv]
    have hsub : 2 * inner ℝ (φ s) (W (φ s)) - (1 + ‖φ s‖ ^ 2) ≤ 0 := by linarith [hgrow (φ s)]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hsub
  have hle : E t ≤ E 0 := hE_anti ht
  dsimp only [E, φ] at hle
  rw [neg_zero, Real.exp_zero, one_mul, ODE.globalSolution_zero] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos t).le
  have hcancel : Real.exp t * (Real.exp (-t) * (1 + ‖ODE.globalSolution W hW x t‖ ^ 2)) =
      1 + ‖ODE.globalSolution W hW x t‖ ^ 2 := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  linarith

/-- **Cerami deformation lemma on a finite-dimensional inner product space:** given a
$C^1$ functional $F \colon V \to \mathbb{R}$ with $C^1$ gradient $g_F$ satisfying the
Cerami lower bound $\delta \le (1 + \|x\|)\|g_F(x)\|$ on the strip
$|F(x) - c| \le 2\varepsilon$, for every radius $R_0 \ge 0$ there exists a continuous
deformation $\eta \colon V \to V$ that fixes the sublevel $\{F \le c - 2\varepsilon\}$
and pushes every point in $\overline{B}(0, R_0) \cap \{F \le c + \varepsilon\}$ into
$\{F \le c - \varepsilon\}$. -/
theorem exists_deformation_of_cerami_bound [FiniteDimensional ℝ V]
    {F : V → ℝ} {gF : V → V} {c ε δ R₀ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hR₀ : 0 ≤ R₀)
    (hF : ∀ x, HasFDerivAt F (innerSL ℝ (gF x)) x)
    (hgF : ContDiff ℝ 1 gF)
    (hcerami_lb : ∀ x, |F x - c| ≤ 2 * ε → δ ≤ (1 + ‖x‖) * ‖gF x‖) :
    ∃ η : V → V, Continuous η ∧
      (∀ x, F x ≤ c - 2 * ε → η x = x) ∧
      (∀ x, ‖x‖ ≤ R₀ → F x ≤ c + ε → F (η x) ≤ c - ε) := by
  let α : ℝ := (δ ^ 2 / 2) / (1 + δ ^ 2 / 2)
  have hα_pos : 0 < α := by positivity
  let T : ℝ := 2 * ε / α + 1
  have hT_pos : 0 < T := by positivity
  let R₁ : ℝ := Real.sqrt (Real.exp T * (1 + R₀ ^ 2)) + 1
  have hR₁_pos : 0 < R₁ := by positivity
  let ψ : ContDiffBump c := ⟨ε, 2 * ε, hε, by linarith⟩
  let θ : ContDiffBump (0 : V) := ⟨R₁, R₁ + 1, hR₁_pos, by linarith⟩
  let W : V → V := fun x ↦
    -(θ x * ψ (F x)) • (((1 + ‖x‖ ^ 2) / (1 + (1 + ‖x‖ ^ 2) * ‖gF x‖ ^ 2)) • gF x)
  have hF_c1 : ContDiff ℝ 1 F := contDiff_one_of_hasFDerivAt_innerSL hF hgF
  have hW_c1 : ContDiff ℝ 1 W := by
    have hnorm_x : ContDiff ℝ 1 (fun x : V ↦ 1 + ‖x‖ ^ 2) := by
      have heq : (fun x : V ↦ 1 + ‖x‖ ^ 2) = (fun x : V ↦ (1 : ℝ) + inner ℝ x x) := by
        ext x
        rw [real_inner_self_eq_norm_sq]
      rw [heq]
      exact contDiff_const.add (contDiff_id.inner ℝ contDiff_id)
    have hnorm_g : ContDiff ℝ 1 (fun x : V ↦ ‖gF x‖ ^ 2) := by
      have heq : (fun x : V ↦ ‖gF x‖ ^ 2) = (fun x : V ↦ inner ℝ (gF x) (gF x)) := by
        ext x
        rw [real_inner_self_eq_norm_sq]
      rw [heq]
      exact hgF.inner ℝ hgF
    have hden : ContDiff ℝ 1 (fun x : V ↦ 1 + (1 + ‖x‖ ^ 2) * ‖gF x‖ ^ 2) :=
      contDiff_const.add (hnorm_x.mul hnorm_g)
    have hfrac : ContDiff ℝ 1 (fun x : V ↦
        (1 + ‖x‖ ^ 2) / (1 + (1 + ‖x‖ ^ 2) * ‖gF x‖ ^ 2)) :=
      hnorm_x.div hden fun x ↦ by positivity
    have hcut : ContDiff ℝ 1 (fun x : V ↦ -(θ x * ψ (F x))) :=
      (θ.contDiff.mul (ψ.contDiff.comp hF_c1)).neg
    exact hcut.smul (hfrac.smul hgF)
  have hW_diff : Differentiable ℝ W := hW_c1.differentiable (by simp)
  have hW_fderiv_cont : Continuous (fderiv ℝ W) := hW_c1.continuous_fderiv (by simp)
  obtain ⟨C₀, hC₀⟩ :=
    (isCompact_closedBall (0 : V) (R₁ + 1)).exists_bound_of_continuousOn hW_fderiv_cont.continuousOn
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right _ _
  have hW_fderiv_bound : ∀ x : V, ‖fderiv ℝ W x‖ ≤ C := by
    intro x
    by_cases hx : x ∈ closedBall (0 : V) (R₁ + 1)
    · exact (hC₀ x hx).trans (le_max_left _ _)
    · have hzero : fderiv ℝ W x = 0 := by
        have hopen : IsOpen (closedBall (0 : V) (R₁ + 1))ᶜ := isClosed_closedBall.isOpen_compl
        have hev : W =ᶠ[𝓝 x] 0 := by
          filter_upwards [hopen.mem_nhds hx] with y hy
          simp only [mem_compl_iff, mem_closedBall, not_le] at hy
          have hθ0 : θ y = 0 := θ.zero_of_le_dist hy.le
          simp [W, hθ0]
        simpa using hev.fderiv_eq
      rw [hzero, norm_zero]
      exact hC_nonneg
  let K : NNReal := ⟨C, hC_nonneg⟩
  have hW_lip : LipschitzWith K W :=
    lipschitzWith_of_nnNorm_fderiv_le hW_diff fun x ↦ by exact_mod_cast hW_fderiv_bound x
  have hW_grow : ∀ y : V, 2 * inner ℝ y (W y) ≤ 1 + ‖y‖ ^ 2 := fun y ↦
    cerami_weight_inner_bound y (gF y) (mul_nonneg θ.nonneg ψ.nonneg)
      ((mul_le_of_le_one_left ψ.nonneg θ.le_one).trans ψ.le_one)
  let η : V → V := fun x ↦ ODE.globalSolution W hW_lip x T
  refine ⟨η, ?_, ?_, ?_⟩
  · exact (ODE.continuous_globalSolution W hW_lip).comp (continuous_const.prodMk continuous_id)
  · intro x hx
    have hψx : ψ (F x) = 0 := by
      refine ψ.zero_of_le_dist ?_
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    have hWx : W x = 0 := by simp [W, hψx]
    have hconst : (fun _ : ℝ ↦ x) = ODE.globalSolution W hW_lip x :=
      ODE.eq_globalSolution W hW_lip fun t ↦ by
        simpa [hWx] using hasDerivAt_const t x
    exact (congrFun hconst T).symm
  · intro x hxR hxF
    let φ : ℝ → V := ODE.globalSolution W hW_lip x
    have hderiv_comp : ∀ t : ℝ,
        HasDerivAt (fun s ↦ F (φ s))
          (-(θ (φ t) * ψ (F (φ t))) *
            (((1 + ‖φ t‖ ^ 2) * ‖gF (φ t)‖ ^ 2) /
              (1 + (1 + ‖φ t‖ ^ 2) * ‖gF (φ t)‖ ^ 2))) t := by
      intro t
      have hsol := ODE.hasDerivAt_globalSolution W hW_lip x t
      have hcomp := (hF (φ t)).comp_hasDerivAt t hsol
      have hval :
          innerSL ℝ (gF (φ t)) (W (φ t)) =
            -(θ (φ t) * ψ (F (φ t))) *
              (((1 + ‖φ t‖ ^ 2) * ‖gF (φ t)‖ ^ 2) /
                (1 + (1 + ‖φ t‖ ^ 2) * ‖gF (φ t)‖ ^ 2)) := by
        simp only [innerSL_apply_apply, W, inner_smul_right, real_inner_self_eq_norm_sq]
        ring
      rw [← hval]
      exact hcomp
    have hanti : Antitone (fun s ↦ F (φ s)) := by
      refine antitone_of_deriv_nonpos (fun t ↦ (hderiv_comp t).differentiableAt) fun t ↦ ?_
      rw [(hderiv_comp t).deriv]
      have hnonneg :
          0 ≤ (θ (φ t) * ψ (F (φ t))) *
            (((1 + ‖φ t‖ ^ 2) * ‖gF (φ t)‖ ^ 2) /
              (1 + (1 + ‖φ t‖ ^ 2) * ‖gF (φ t)‖ ^ 2)) :=
        mul_nonneg (mul_nonneg θ.nonneg ψ.nonneg) (div_nonneg (by positivity) (by positivity))
      linarith
    by_contra hgt
    push Not at hgt
    have hrate : ∀ t ∈ Icc (0 : ℝ) T, deriv (fun s ↦ F (φ s)) t ≤ -α := by
      intro t ⟨ht0, htT⟩
      have hhi : F (φ t) ≤ c + ε := by
        have hle := hanti ht0
        dsimp only [φ] at hle
        rw [ODE.globalSolution_zero] at hle
        exact hle.trans hxF
      have hlo : c - ε ≤ F (φ t) := hgt.le.trans (hanti htT)
      have habs : |F (φ t) - c| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
      have hψ1 : ψ (F (φ t)) = 1 :=
        ψ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using habs)
      have hnorm_le : ‖φ t‖ ≤ R₁ := by
        have hgrow_t := cerami_exp_norm_sq_bound hW_lip hW_grow x ht0
        have hsq_le : ‖φ t‖ ^ 2 ≤ Real.exp T * (1 + R₀ ^ 2) := by
          have hexp_le : Real.exp t ≤ Real.exp T := Real.exp_le_exp.mpr htT
          have hx_sq : 1 + ‖x‖ ^ 2 ≤ 1 + R₀ ^ 2 := by nlinarith [norm_nonneg x]
          have hprod : Real.exp t * (1 + ‖x‖ ^ 2) ≤ Real.exp T * (1 + R₀ ^ 2) :=
            mul_le_mul hexp_le hx_sq (by positivity) (Real.exp_pos T).le
          linarith
        have hsqrt_le : ‖φ t‖ ≤ Real.sqrt (Real.exp T * (1 + R₀ ^ 2)) := by
          rw [← Real.sqrt_sq (norm_nonneg (φ t))]
          exact Real.sqrt_le_sqrt hsq_le
        linarith
      have hθ1 : θ (φ t) = 1 :=
        θ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_le)
      have hcer : δ ≤ (1 + ‖φ t‖) * ‖gF (φ t)‖ := hcerami_lb _ (habs.trans (by linarith))
      rw [(hderiv_comp t).deriv, hθ1, hψ1, mul_one, neg_one_mul, neg_le_neg_iff]
      set u : ℝ := (1 + ‖φ t‖ ^ 2) * ‖gF (φ t)‖ ^ 2
      have hu_ge : δ ^ 2 / 2 ≤ u := by
        have h1 : δ ^ 2 ≤ ((1 + ‖φ t‖) * ‖gF (φ t)‖) ^ 2 := by nlinarith
        have h2 : (1 + ‖φ t‖) ^ 2 ≤ 2 * (1 + ‖φ t‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖φ t‖)]
        have h3 : ((1 + ‖φ t‖) * ‖gF (φ t)‖) ^ 2 ≤ 2 * u := by
          have : ((1 + ‖φ t‖) * ‖gF (φ t)‖) ^ 2 = (1 + ‖φ t‖) ^ 2 * ‖gF (φ t)‖ ^ 2 := by ring
          rw [this]
          nlinarith [sq_nonneg ‖gF (φ t)‖]
        linarith
      have hdpos : 0 < 1 + δ ^ 2 / 2 := by positivity
      have hupos : 0 < 1 + u := by positivity
      dsimp only [α]
      rw [div_le_div_iff₀ hdpos hupos]
      nlinarith
    have hdiff_le : F (φ T) - F (φ 0) ≤ -α * (T - 0) := by
      have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv
        (f := fun s ↦ -(F (φ s))) (D := Icc 0 T) (C := α) (convex_Icc 0 T)
        (fun t _ ↦ ((hderiv_comp t).differentiableAt.neg).continuousAt.continuousWithinAt)
        (fun t _ ↦ ((hderiv_comp t).differentiableAt.neg).differentiableWithinAt)
        (fun t ht ↦ by
          have hneg : HasDerivAt (fun s ↦ -(F (φ s))) (-(deriv (fun s ↦ F (φ s)) t)) t :=
            (hderiv_comp t).differentiableAt.hasDerivAt.neg
          rw [hneg.deriv]
          linarith [hrate t (interior_subset ht)])
        0 (left_mem_Icc.mpr hT_pos.le) T (right_mem_Icc.mpr hT_pos.le) hT_pos.le
      linarith
    have hφ0 : φ 0 = x := ODE.globalSolution_zero W hW_lip x
    rw [hφ0, sub_zero] at hdiff_le
    have hTmul : α * T = 2 * ε + α := by
      dsimp [T]
      field_simp [hα_pos.ne']
    change c - ε < F (φ T) at hgt
    linarith

end CeramiDeformation

section CeramiLinkingMinimax

variable {Y Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- **Finite-dimensional Rabinowitz linking minimax theorem under the Cerami condition:**
if a $C^1$ functional $F \colon Y \oplus Z \to \mathbb{R}$ with $C^1$ gradient $g_F$
satisfies the linking inequalities $F|_{\Gamma} \ge \gamma > 0$ and
$F|_{\partial \Sigma} \le 0$ together with the Cerami boundedness condition at positive
energy levels, then $F$ admits a critical point $x$ with $F(x) \ge \gamma$. -/
theorem exists_critPt_linkingMinimax_of_cerami
    {e : Z} (he : ‖e‖ = 1) {ρ τ γ : ℝ}
    (hρ : 0 < ρ) (hρτ : ρ < τ) (hγ : 0 < γ)
    {F : WithLp 2 (Y × Z) → ℝ} {gF : WithLp 2 (Y × Z) → WithLp 2 (Y × Z)}
    (hF : ∀ x, HasFDerivAt F (innerSL ℝ (gF x)) x)
    (hgF : ContDiff ℝ 1 gF)
    (hGamma : ∀ u ∈ TauCeti.linkingGamma (Y := Y) (Z := Z) ρ, γ ≤ F u)
    (hBdry : ∀ u ∈ TauCeti.linkingSigmaBoundary (Y := Y) e τ, F u ≤ 0)
    (hCerami : ∀ c : ℝ, 0 < c → ∀ u : ℕ → WithLp 2 (Y × Z),
      Filter.Tendsto (F ∘ u) Filter.atTop (𝓝 c) →
      Filter.Tendsto (fun k ↦ (1 + ‖u k‖) * ‖gF (u k)‖) Filter.atTop (𝓝 0) →
      Bornology.IsBounded (Set.range u)) :
    ∃ x : WithLp 2 (Y × Z), gF x = 0 ∧ γ ≤ F x := by
  let cyl : Set (WithLp 2 (Y × Z)) := TauCeti.linkingSigma (Y := Y) e τ
  let bdry : Set (WithLp 2 (Y × Z)) := TauCeti.linkingSigmaBoundary (Y := Y) e τ
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  have hcyl_comp : IsCompact cyl := TauCeti.isCompact_linkingSigma e
  have hτ_pos : 0 < τ := hρ.trans hρτ
  have hcyl_ne : cyl.Nonempty := TauCeti.linkingSigma_nonempty e hτ_pos.le
  let ℋ : Set (WithLp 2 (Y × Z) → WithLp 2 (Y × Z)) :=
    {h | Continuous h ∧ ∀ u ∈ bdry, h u = u}
  let val : (WithLp 2 (Y × Z) → WithLp 2 (Y × Z)) → ℝ := fun h ↦ sSup (F '' (h '' cyl))
  have hval_bddAbove : ∀ h ∈ ℋ, BddAbove (F '' (h '' cyl)) := fun h hh ↦
    ((hcyl_comp.image hh.1).image hF_cont).bddAbove
  have hval_ge_γ : ∀ h ∈ ℋ, γ ≤ val h := by
    intro h hh
    obtain ⟨u, hucyl, huΓ⟩ :=
      TauCeti.exists_mem_linkingGamma_of_eqOn_linkingSigmaBoundary he hρ hρτ hh.1 hh.2
    exact (hGamma (h u) huΓ).trans
      (le_csSup (hval_bddAbove h hh) ⟨h u, ⟨u, hucyl, rfl⟩, rfl⟩)
  let S : Set ℝ := val '' ℋ
  have hS_ne : S.Nonempty := ⟨val id, id, ⟨continuous_id, fun _ _ ↦ rfl⟩, rfl⟩
  have hS_bddBelow : BddBelow S := ⟨γ, by rintro _ ⟨h, hh, rfl⟩; exact hval_ge_γ h hh⟩
  let c : ℝ := sInf S
  have hc_ge : γ ≤ c := le_csInf hS_ne (by rintro _ ⟨h, hh, rfl⟩; exact hval_ge_γ h hh)
  have hc_pos : 0 < c := hγ.trans_le hc_ge
  by_contra hnocrit
  push Not at hnocrit
  have hnocrit_c : ∀ x : WithLp 2 (Y × Z), F x = c → gF x ≠ 0 := by
    intro x hFx hg0
    linarith [hnocrit x hg0]
  have hex_eps_delta : ∃ ε > 0, 2 * ε < c ∧
      ∃ δ > 0, ∀ x : WithLp 2 (Y × Z), |F x - c| ≤ 2 * ε → δ ≤ (1 + ‖x‖) * ‖gF x‖ := by
    by_contra hnone
    push Not at hnone
    have hseq : ∀ k : ℕ, ∃ x : WithLp 2 (Y × Z),
        |F x - c| ≤ min (c / 2) (1 / ((k : ℝ) + 1)) ∧
          (1 + ‖x‖) * ‖gF x‖ < 1 / ((k : ℝ) + 1) := by
      intro k
      let εk : ℝ := min (c / 4) (1 / (2 * ((k : ℝ) + 1)))
      have hεk_pos : 0 < εk := lt_min (by positivity) (by positivity)
      have h2εk : 2 * εk < c := by
        have hle : εk ≤ c / 4 := min_le_left _ _
        linarith
      obtain ⟨x, hxF, hxg⟩ := hnone εk hεk_pos h2εk (1 / ((k : ℝ) + 1)) (by positivity)
      refine ⟨x, ?_, hxg⟩
      have hle1 : 2 * εk ≤ c / 2 := by
        linarith [min_le_left (c / 4) (1 / (2 * ((k : ℝ) + 1)))]
      have hle2 : 2 * εk ≤ 1 / ((k : ℝ) + 1) := by
        have h' : εk ≤ 1 / (2 * ((k : ℝ) + 1)) := min_le_right _ _
        have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have heq : 2 * (1 / (2 * ((k : ℝ) + 1))) = 1 / ((k : ℝ) + 1) := by
          field_simp [hpos.ne']
        linarith
      exact hxF.trans (le_min hle1 hle2)
    choose u huF hug using hseq
    have hF_lim : Tendsto (F ∘ u) atTop (𝓝 c) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Function.comp_apply, Real.dist_eq]
      have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      exact ((huF k).trans (min_le_right _ _)).trans_lt (hk1.trans_lt hN)
    have hcer_lim : Tendsto (fun k ↦ (1 + ‖u k‖) * ‖gF (u k)‖) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      exact lt_trans (lt_of_lt_of_le (hug k) hk1) hN
    have hbdd : Bornology.IsBounded (Set.range u) := hCerami c hc_pos u hF_lim hcer_lim
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : WithLp 2 (Y × Z))
    obtain ⟨x₀, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : WithLp 2 (Y × Z)) R).tendsto_subseq fun k ↦ hR ⟨k, rfl⟩
    have hFx₀ : F x₀ = c := tendsto_nhds_unique
      ((hF_cont.tendsto x₀).comp hφ_lim) (hF_lim.comp hφ_mono.tendsto_atTop)
    have hcer_cont : Continuous fun x : WithLp 2 (Y × Z) ↦ (1 + ‖x‖) * ‖gF x‖ :=
      (continuous_const.add continuous_norm).mul (continuous_norm.comp hgF.continuous)
    have hcer_zero : (1 + ‖x₀‖) * ‖gF x₀‖ = 0 := tendsto_nhds_unique
      ((hcer_cont.tendsto x₀).comp hφ_lim) (hcer_lim.comp hφ_mono.tendsto_atTop)
    have h1x₀ : (0 : ℝ) < 1 + ‖x₀‖ := by positivity
    have hgx₀_norm : ‖gF x₀‖ = 0 := by
      rcases mul_eq_zero.mp hcer_zero with h | h
      · linarith
      · exact h
    exact hnocrit_c x₀ hFx₀ (norm_eq_zero.mp hgx₀_norm)
  obtain ⟨ε, hε, h2εc, δ, hδ, hcerami_lb⟩ := hex_eps_delta
  have hex_h : ∃ h ∈ ℋ, val h < c + ε := by
    obtain ⟨y, hyS, hy_lt⟩ := exists_lt_of_csInf_lt hS_ne (show c < c + ε by linarith)
    rcases hyS with ⟨h, hh, rfl⟩
    exact ⟨h, hh, hy_lt⟩
  obtain ⟨h, hh, hval_lt⟩ := hex_h
  obtain ⟨R₀₀, hR₀₀⟩ :=
    (hcyl_comp.image hh.1).exists_bound_of_continuousOn continuous_id.continuousOn
  let R₀ : ℝ := max R₀₀ 0
  have hR₀_nonneg : 0 ≤ R₀ := le_max_right _ _
  have hh_norm_le : ∀ u ∈ cyl, ‖h u‖ ≤ R₀ := fun u hu ↦
    (hR₀₀ (h u) ⟨u, hu, rfl⟩).trans (le_max_left _ _)
  obtain ⟨η, hη_cont, hη_fix, hη_push⟩ :=
    exists_deformation_of_cerami_bound hε hδ hR₀_nonneg hF hgF hcerami_lb
  have hηh_mem : η ∘ h ∈ ℋ := by
    refine ⟨hη_cont.comp hh.1, fun u hu ↦ ?_⟩
    rw [Function.comp_apply, hh.2 u hu]
    exact hη_fix u ((hBdry u hu).trans (by linarith))
  have hval_le : val (η ∘ h) ≤ c - ε := by
    refine csSup_le ((hcyl_ne.image _).image F) ?_
    rintro _ ⟨_, ⟨u, hucyl, rfl⟩, rfl⟩
    have hFhu : F (h u) ≤ c + ε :=
      (le_csSup (hval_bddAbove h hh) ⟨h u, ⟨u, hucyl, rfl⟩, rfl⟩).trans hval_lt.le
    exact hη_push (h u) (hh_norm_le u hucyl) hFhu
  have hc_le : c ≤ val (η ∘ h) := csInf_le hS_bddBelow ⟨η ∘ h, hηh_mem, rfl⟩
  linarith

end CeramiLinkingMinimax

section Witness

private noncomputable def quarticSaddle (x : WithLp 2 (ℝ × ℝ)) : ℝ :=
  WithLp.snd x ^ 2 - WithLp.fst x ^ 2 - WithLp.snd x ^ 4 / 4

private def quarticSaddleGrad (x : WithLp 2 (ℝ × ℝ)) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (-2 * WithLp.fst x, 2 * WithLp.snd x - WithLp.snd x ^ 3)

private lemma hasFDerivAt_quarticSaddle (x : WithLp 2 (ℝ × ℝ)) :
    HasFDerivAt quarticSaddle (innerSL ℝ (quarticSaddleGrad x)) x := by
  let L1 : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap
  let L2 : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap
  have h1 : HasFDerivAt (fun u : WithLp 2 (ℝ × ℝ) ↦ WithLp.fst u) L1 x := L1.hasFDerivAt
  have h2 : HasFDerivAt (fun u : WithLp 2 (ℝ × ℝ) ↦ WithLp.snd u) L2 x := L2.hasFDerivAt
  have hsq1 : HasFDerivAt (fun u : WithLp 2 (ℝ × ℝ) ↦ WithLp.fst u ^ 2)
      ((2 * WithLp.fst x) • L1) x := by
    have heq : (fun u : WithLp 2 (ℝ × ℝ) ↦ WithLp.fst u ^ 2) =
        fun u ↦ WithLp.fst u * WithLp.fst u := funext fun u ↦ sq _
    rw [heq]
    convert h1.mul h1 using 1
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hsq2 : HasFDerivAt (fun u : WithLp 2 (ℝ × ℝ) ↦ WithLp.snd u ^ 2)
      ((2 * WithLp.snd x) • L2) x := by
    have heq : (fun u : WithLp 2 (ℝ × ℝ) ↦ WithLp.snd u ^ 2) =
        fun u ↦ WithLp.snd u * WithLp.snd u := funext fun u ↦ sq _
    rw [heq]
    convert h2.mul h2 using 1
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hq4 : HasFDerivAt (fun u : WithLp 2 (ℝ × ℝ) ↦ WithLp.snd u ^ 4 / 4)
      ((WithLp.snd x ^ 3) • L2) x := by
    have heq : (fun u : WithLp 2 (ℝ × ℝ) ↦ WithLp.snd u ^ 4 / 4) =
        fun u ↦ (1 / 4 : ℝ) * (WithLp.snd u ^ 2 * WithLp.snd u ^ 2) := funext fun u ↦ by ring
    rw [heq]
    convert (hsq2.mul hsq2).const_mul (1 / 4 : ℝ) using 1
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hF : HasFDerivAt quarticSaddle
      (((2 * WithLp.snd x) • L2 - (2 * WithLp.fst x) • L1) - (WithLp.snd x ^ 3) • L2) x :=
    (hsq2.sub hsq1).sub hq4
  convert hF using 1
  ext v
  simp only [innerSL_apply_apply, quarticSaddleGrad, WithLp.prod_inner_apply,
    RCLike.inner_apply, conj_trivial, sub_apply, smul_apply, smul_eq_mul]
  change WithLp.fst v * (-2 * WithLp.fst x) + WithLp.snd v * (2 * WithLp.snd x - WithLp.snd x ^ 3) =
    2 * WithLp.snd x * WithLp.snd v - 2 * WithLp.fst x * WithLp.fst v -
      WithLp.snd x ^ 3 * WithLp.snd v
  ring

private lemma contDiff_quarticSaddleGrad : ContDiff ℝ 1 quarticSaddleGrad := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  have h1 : ContDiff ℝ 1 (fun u : WithLp 2 (ℝ × ℝ) ↦ WithLp.fst u) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp e.toContinuousLinearMap).contDiff
  have h2 : ContDiff ℝ 1 (fun u : WithLp 2 (ℝ × ℝ) ↦ WithLp.snd u) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp e.toContinuousLinearMap).contDiff
  have hcomp1 : ContDiff ℝ 1 (fun u : WithLp 2 (ℝ × ℝ) ↦ -2 * WithLp.fst u) :=
    contDiff_const.mul h1
  have hcomp2 : ContDiff ℝ 1 (fun u : WithLp 2 (ℝ × ℝ) ↦ 2 * WithLp.snd u - WithLp.snd u ^ 3) :=
    (contDiff_const.mul h2).sub (h2.pow 3)
  exact e.symm.toContinuousLinearMap.contDiff.comp (hcomp1.prodMk hcomp2)

/-- **Unconditional finite-dimensional Cerami linking witness:** the quartic saddle
functional $F(y, z) = z^2 - y^2 - \frac{1}{4} z^4$ on $\mathbb{R} \oplus \mathbb{R}$
has an unbounded Hessian, satisfies the linking geometry and the Cerami condition, and
therefore admits a critical point with critical value at least $3/4$ by
`exists_critPt_linkingMinimax_of_cerami`. -/
theorem exists_critPt_quarticSaddle_cerami :
    ∃ x : WithLp 2 (ℝ × ℝ),
      WithLp.toLp 2 (-2 * WithLp.fst x, 2 * WithLp.snd x - WithLp.snd x ^ 3) = 0 ∧
      (3 / 4 : ℝ) ≤ WithLp.snd x ^ 2 - WithLp.fst x ^ 2 - WithLp.snd x ^ 4 / 4 := by
  refine exists_critPt_linkingMinimax_of_cerami
    (Y := ℝ) (Z := ℝ) (e := (1 : ℝ)) (by simp)
    (ρ := 1) (τ := 2) (γ := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
    (F := quarticSaddle) (gF := quarticSaddleGrad)
    hasFDerivAt_quarticSaddle contDiff_quarticSaddleGrad ?_ ?_ ?_
  · intro u hu
    rw [TauCeti.mem_linkingGamma_iff] at hu
    rcases hu with ⟨hy, hz⟩
    have hz_sq : WithLp.snd u ^ 2 = 1 := by
      have habs : |WithLp.snd u| = 1 := by simpa [Real.norm_eq_abs] using hz
      nlinarith [sq_abs (WithLp.snd u)]
    have hz_4 : WithLp.snd u ^ 4 = 1 := by
      have : WithLp.snd u ^ 4 = (WithLp.snd u ^ 2) ^ 2 := by ring
      rw [this, hz_sq]
      norm_num
    simp only [quarticSaddle, hy, hz_sq, hz_4]
    norm_num
  · intro u hu
    rw [TauCeti.mem_linkingSigmaBoundary_iff, TauCeti.mem_linkingSigma_iff] at hu
    rcases hu with ⟨⟨_, s, hs0, hs2, hzs⟩, hcase⟩
    have hz_eq : WithLp.snd u = s := by simpa using hzs
    rcases hcase with hy_eq | hz0 | hz2
    · have hy_sq : WithLp.fst u ^ 2 = 4 := by
        have habs : |WithLp.fst u| = 2 := by simpa [Real.norm_eq_abs] using hy_eq
        nlinarith [sq_abs (WithLp.fst u)]
      have hs_sq : s ^ 2 ≤ 4 := by nlinarith
      simp only [quarticSaddle, hz_eq, hy_sq]
      nlinarith [sq_nonneg (s ^ 2)]
    · simp only [quarticSaddle, hz0]
      nlinarith [sq_nonneg (WithLp.fst u)]
    · have hz2' : WithLp.snd u = 2 := by simpa using hz2
      simp only [quarticSaddle, hz2']
      nlinarith [sq_nonneg (WithLp.fst u)]
  · intro _ _ u _ hcer
    rw [Metric.tendsto_atTop] at hcer
    obtain ⟨N, hN⟩ := hcer 1 one_pos
    have htail : ∀ k ≥ N, ‖u k‖ ≤ 3 := by
      intro k hk
      have hlt := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      have hgnorm : ‖quarticSaddleGrad (u k)‖ ≤ 1 := by
        have h1 : (1 : ℝ) ≤ 1 + ‖u k‖ := by linarith [norm_nonneg (u k)]
        nlinarith [norm_nonneg (quarticSaddleGrad (u k))]
      have hsq : ‖quarticSaddleGrad (u k)‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (quarticSaddleGrad (u k))]
      rw [WithLp.prod_norm_sq_eq_of_L2] at hsq
      simp only [quarticSaddleGrad, Real.norm_eq_abs, sq_abs] at hsq
      change (-2 * WithLp.fst (u k)) ^ 2 + (2 * WithLp.snd (u k) - WithLp.snd (u k) ^ 3) ^ 2 ≤ 1
        at hsq
      have hy_sq : (-2 * WithLp.fst (u k)) ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (2 * WithLp.snd (u k) - WithLp.snd (u k) ^ 3)]
      have hz_sq : (2 * WithLp.snd (u k) - WithLp.snd (u k) ^ 3) ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (-2 * WithLp.fst (u k))]
      have hy_bound : WithLp.fst (u k) ^ 2 ≤ 1 := by nlinarith
      have hz_bound : WithLp.snd (u k) ^ 2 ≤ 4 := by
        by_contra hgt
        push Not at hgt
        have hval : 2 < WithLp.snd (u k) ^ 2 - 2 := by linarith
        have hprod : 16 < WithLp.snd (u k) ^ 2 * (WithLp.snd (u k) ^ 2 - 2) ^ 2 := by
          nlinarith [hval]
        have hid : (2 * WithLp.snd (u k) - WithLp.snd (u k) ^ 3) ^ 2 =
            WithLp.snd (u k) ^ 2 * (WithLp.snd (u k) ^ 2 - 2) ^ 2 := by ring
        linarith [hid, hprod, hz_sq]
      have hu_sq : ‖u k‖ ^ 2 ≤ 9 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp only [Real.norm_eq_abs, sq_abs]
        linarith [hy_bound, hz_bound]
      nlinarith [norm_nonneg (u k)]
    rw [Metric.isBounded_iff_subset_closedBall (0 : WithLp 2 (ℝ × ℝ))]
    let M : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      fun k ↦ ‖u k‖
    refine ⟨max M 3, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hk : k ≥ N
    · exact (htail k hk).trans (le_max_right _ _)
    · push Not at hk
      have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      exact (Finset.le_sup' (fun j ↦ ‖u j‖) hmem).trans (le_max_left _ _)

end Witness

end PaperLib.SymplecticFloer.ClarkeContactTorunczykCore
