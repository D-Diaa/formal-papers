/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.FirstOrderCauchy.ParametricODE
public import PaperLib.Analysis.PDE.FirstOrderCauchy.Uniqueness

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Local Analytic Existence for First-Order Nonlinear Cauchy Problems

This module proves the local existence theorem of Cauchy and Kovalevskaya for general first-order
nonlinear analytic partial differential equations in two independent variables over any scalar
field `𝕜` satisfying `[RCLike 𝕜]`:
$$
  \partial_x p(x, y) = F\bigl(x, y, p(x, y), \partial_y p(x, y)\bigr), \qquad p(0, y) = t(y).
$$

Over `ℂ`, existence is obtained by constructing a parametric autonomous holomorphic ODE solver via
Cauchy's method of majorants and `FormalMultilinearSeries.changeOrigin`, integrating Charpit's
characteristic ODE system, proving the strip condition via Schwarz mixed-partial symmetry, and
inverting the characteristic flow via the analytic inverse function theorem. Real-analytic
existence follows by complexification and Schwarz conjugation invariance, and general `[RCLike 𝕜]`
existence follows by isometric ring transport.

## Main declarations

* `PDE.exists_analyticAt_firstOrderCauchy`: local analytic existence for
  `∂_x p = F(x, y, p, ∂_y p)`, `p(0, y) = t(y)` over `[RCLike 𝕜]`.
* `PDE.exists_unique_analyticAt_firstOrderCauchy`: combined local analytic existence and
  germ uniqueness over `[RCLike 𝕜]`.
* `PDE.exists_unique_analyticAt_firstOrderCauchy_snd`: symmetric coordinate-axis version
  solving `∂_y p = F(x, y, p, ∂_x p)` with `p(x, 0) = t(x)` near `0`.
* `PDE.exists_analyticAt_burgers_witness`: explicit nonlinear inviscid Burgers witness
  `∂_x p = p ∂_y p`, `p(0, y) = y` with unique germ `q ↦ q.2 / (1 - q.1)`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace PDE

/-! ### 1. Slice Derivatives and Parametric Holomorphic Autonomous ODEs over `ℂ` -/

section ComplexExistence

private lemma analyticAt_linear_ex {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}
    (hadd : ∀ x y, f (x + y) = f x + f y) (hsmul : ∀ (c : 𝕜) x, f (c • x) = c • f x) (x : E) :
    AnalyticAt 𝕜 f x :=
  (LinearMap.mk ⟨f, hadd⟩ hsmul).toContinuousLinearMap.analyticAt x

private lemma deriv_fst_eq_fderiv_ex {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f : 𝕜 × 𝕜 → E} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p) :
    deriv (fun x ↦ f (x, p.2)) p.1 = fderiv 𝕜 f p (1, 0) :=
  ((by simpa [Function.comp_def] using
    (hf.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).hasDerivAt :
    HasDerivAt (fun x ↦ f (x, p.2)) (fderiv 𝕜 f p (1, 0)) p.1)).deriv

private lemma deriv_snd_eq_fderiv_ex {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f : 𝕜 × 𝕜 → E} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p) :
    deriv (fun y ↦ f (p.1, y)) p.2 = fderiv 𝕜 f p (0, 1) :=
  ((by simpa [Function.comp_def] using
    (hf.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).hasDerivAt :
    HasDerivAt (fun y ↦ f (p.1, y)) (fderiv 𝕜 f p (0, 1)) p.2)).deriv

private lemma hasDerivAt_partial_fst_ex {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f : 𝕜 × 𝕜 → E} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p) :
    HasDerivAt (fun x ↦ f (x, p.2)) (deriv (fun x ↦ f (x, p.2)) p.1) p.1 := by
  rw [deriv_fst_eq_fderiv_ex hf]
  simpa [Function.comp_def] using
    (hf.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).hasDerivAt

private lemma hasDerivAt_partial_snd_ex {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f : 𝕜 × 𝕜 → E} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p) :
    HasDerivAt (fun y ↦ f (p.1, y)) (deriv (fun y ↦ f (p.1, y)) p.2) p.2 := by
  rw [deriv_snd_eq_fderiv_ex hf]
  simpa [Function.comp_def] using
    (hf.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).hasDerivAt

private lemma analyticAt_deriv_ex {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] {f : 𝕜 → E} {z₀ : 𝕜} (hf : AnalyticAt 𝕜 f z₀) :
    AnalyticAt 𝕜 (deriv f) z₀ :=
  (((ContinuousLinearMap.apply 𝕜 E (1 : 𝕜)).analyticAt _).comp hf.fderiv).congr
    (.of_forall fun _ ↦ by simp [fderiv_eq_smul_deriv])

private lemma analyticAt_partial_snd_ex {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {f : 𝕜 × 𝕜 → E} {p : 𝕜 × 𝕜} (hf : AnalyticAt 𝕜 f p) :
    AnalyticAt 𝕜 (fun q : 𝕜 × 𝕜 ↦ deriv (fun y ↦ f (q.1, y)) q.2) p :=
  (((ContinuousLinearMap.apply 𝕜 E ((0 : 𝕜), (1 : 𝕜))).analyticAt _).comp hf.fderiv).congr
    (hf.eventually_analyticAt.mono fun _ hq ↦ (deriv_snd_eq_fderiv_ex hq.differentiableAt).symm)

private lemma deriv_partial_snd_fst_eq_ex {𝕜 : Type*} [RCLike 𝕜] {f : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜}
    (hf : AnalyticAt 𝕜 f p) :
    deriv (fun y ↦ deriv (fun x ↦ f (x, y)) p.1) p.2 =
      deriv (fun x ↦ deriv (fun y ↦ f (x, y)) p.2) p.1 := by
  have h1 : HasDerivAt (fun y ↦ deriv (fun x ↦ f (x, y)) p.1)
      (fderiv 𝕜 (fderiv 𝕜 f) p (0, 1) (1, 0)) p.2 :=
    ((by simpa [Function.comp_def] using
      (((ContinuousLinearMap.apply 𝕜 𝕜 ((1 : 𝕜), (0 : 𝕜))).hasFDerivAt.comp p
        hf.fderiv.differentiableAt.hasFDerivAt).comp p.2
          (hasFDerivAt_prodMk_right p.1 p.2)).hasDerivAt :
      HasDerivAt (fun y ↦ fderiv 𝕜 f (p.1, y) (1, 0)) _ p.2)).congr_of_eventuallyEq
      (((show ContinuousAt (fun y : 𝕜 ↦ (p.1, y)) p.2 by fun_prop).eventually
        hf.eventually_analyticAt).mono fun _ hy ↦ deriv_fst_eq_fderiv_ex hy.differentiableAt)
  have h2 : HasDerivAt (fun x ↦ deriv (fun y ↦ f (x, y)) p.2)
      (fderiv 𝕜 (fderiv 𝕜 f) p (1, 0) (0, 1)) p.1 :=
    ((by simpa [Function.comp_def] using
      (((ContinuousLinearMap.apply 𝕜 𝕜 ((0 : 𝕜), (1 : 𝕜))).hasFDerivAt.comp p
        hf.fderiv.differentiableAt.hasFDerivAt).comp p.1
          (hasFDerivAt_prodMk_left p.1 p.2)).hasDerivAt :
      HasDerivAt (fun x ↦ fderiv 𝕜 f (x, p.2) (0, 1)) _ p.1)).congr_of_eventuallyEq
      (((show ContinuousAt (fun x : 𝕜 ↦ (x, p.2)) p.1 by fun_prop).eventually
        hf.eventually_analyticAt).mono fun _ hx ↦ deriv_snd_eq_fderiv_ex hx.differentiableAt)
  rw [h1.deriv, h2.deriv]
  exact ((hf.contDiffAt (n := ⊤)).isSymmSndFDerivAt le_top).eq (0, 1) (1, 0)

/-! ### 2. Method of Characteristics over `ℂ` -/

private lemma exists_analyticAt_firstOrderCauchy_zero_complex {G : ℂ × ℂ × ℂ × ℂ → ℂ}
    (hG : AnalyticAt ℂ G (0, 0, 0, 0)) :
    ∃ u : ℂ × ℂ → ℂ, AnalyticAt ℂ u (0, 0) ∧
      ((fun y ↦ u (0, y)) =ᶠ[𝓝 0] 0) ∧
      ∀ᶠ q in 𝓝 ((0 : ℂ), (0 : ℂ)),
        deriv (fun x ↦ u (x, q.2)) q.1 = G (q.1, q.2, u q, deriv (fun y ↦ u (q.1, y)) q.2) := by
  let Gy : ℂ × ℂ × ℂ × ℂ → ℂ := (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), 1, 0, 0)) ∘ fderiv ℂ G
  let Gp : ℂ × ℂ × ℂ × ℂ → ℂ := (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), 0, 1, 0)) ∘ fderiv ℂ G
  let Gq : ℂ × ℂ × ℂ × ℂ → ℂ := (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), 0, 0, 1)) ∘ fderiv ℂ G
  have hGy : AnalyticAt ℂ Gy (0, 0, 0, 0) :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), 1, 0, 0)).analyticAt _).comp hG.fderiv
  have hGp : AnalyticAt ℂ Gp (0, 0, 0, 0) :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), 0, 1, 0)).analyticAt _).comp hG.fderiv
  have hGq : AnalyticAt ℂ Gq (0, 0, 0, 0) :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), 0, 0, 1)).analyticAt _).comp hG.fderiv
  let γMap : ℂ × (ℂ × ℂ × ℂ × ℂ) → ℂ × ℂ × ℂ × ℂ :=
    fun sz ↦ (sz.2.1, sz.1 + sz.2.2.1, sz.2.2.2.1, sz.2.2.2.2)
  have hγ_an : AnalyticAt ℂ γMap (0, (0, 0, 0, 0)) :=
    analyticAt_linear_ex (by intros; dsimp [γMap]; ext <;> simp; ring)
      (by intros; dsimp [γMap]; ext <;> simp; ring) _
  have hγ0 : γMap (0, (0, 0, 0, 0)) = (0, 0, 0, 0) := by simp [γMap]
  let z4Map : ℂ × (ℂ × ℂ × ℂ × ℂ) → ℂ := fun sz ↦ sz.2.2.2.2
  have hz4_an : AnalyticAt ℂ z4Map (0, (0, 0, 0, 0)) :=
    analyticAt_linear_ex (by intros; rfl) (by intros; rfl) _
  let P : ℂ × (ℂ × ℂ × ℂ × ℂ) → ℂ × ℂ × ℂ × ℂ := fun sz ↦
    (1, -(Gq (γMap sz)), G (γMap sz) - z4Map sz * Gq (γMap sz),
      Gy (γMap sz) + z4Map sz * Gp (γMap sz))
  have hP_an : AnalyticAt ℂ P (0, (0, 0, 0, 0)) :=
    analyticAt_const.prod ((hGq.comp_of_eq hγ_an hγ0).neg.prod
      (((hG.comp_of_eq hγ_an hγ0).sub (hz4_an.mul (hGq.comp_of_eq hγ_an hγ0))).prod
        ((hGy.comp_of_eq hγ_an hγ0).add (hz4_an.mul (hGp.comp_of_eq hγ_an hγ0)))))
  obtain ⟨Z, hZ_an, hZ_init, hZ_ode⟩ := exists_analyticAt_parametric_ode_complex hP_an
  let X : ℂ × ℂ → ℂ := fun w ↦ (Z w).1
  let Y : ℂ × ℂ → ℂ := fun w ↦ w.2 + (Z w).2.1
  let U : ℂ × ℂ → ℂ := fun w ↦ (Z w).2.2.1
  let Q : ℂ × ℂ → ℂ := fun w ↦ (Z w).2.2.2
  have hX_an : AnalyticAt ℂ X (0, 0) := analyticAt_fst.comp hZ_an
  have hY_an : AnalyticAt ℂ Y (0, 0) :=
    analyticAt_snd.add (analyticAt_fst.comp (analyticAt_snd.comp hZ_an))
  have hU_an : AnalyticAt ℂ U (0, 0) :=
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp hZ_an))
  have hQ_an : AnalyticAt ℂ Q (0, 0) :=
    analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp hZ_an))
  have hX_eq : X =ᶠ[𝓝 ((0 : ℂ), (0 : ℂ))] Prod.fst := by
    have hpde_X : ∀ᶠ w in 𝓝 ((0 : ℂ), (0 : ℂ)),
        deriv (fun x ↦ (X (x, w.2) - x)) w.1 =
          0 * (X w - w.1) + 0 * deriv (fun s ↦ X (w.1, s) - w.1) w.2 := by
      filter_upwards [hZ_ode, hZ_an.eventually_analyticAt] with w hw hZw
      have hdZ := hasDerivAt_partial_fst_ex hZw.differentiableAt
      rw [hw] at hdZ
      have hdX : HasDerivAt (fun x ↦ X (x, w.2)) 1 w.1 := by
        simpa [X, P, Function.comp_def] using
          (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt w.1 hdZ
      have hdsub : HasDerivAt (fun x ↦ X (x, w.2) - x) (1 - 1) w.1 := hdX.sub (hasDerivAt_id w.1)
      rw [hdsub.deriv]; ring
    exact (eventuallyEq_zero_of_linear_firstOrder (hX_an.sub analyticAt_fst)
      analyticAt_const analyticAt_const (hZ_init.mono fun s hs ↦ by simp [X, hs]) hpde_X).mono
      fun _ hw ↦ sub_eq_zero.mp hw
  let γ : ℂ × ℂ → ℂ × ℂ × ℂ × ℂ := fun w ↦ (w.1, Y w, U w, Q w)
  have hγw_an : AnalyticAt ℂ γ (0, 0) := analyticAt_fst.prod (hY_an.prod (hU_an.prod hQ_an))
  have hZ0 : Z (0, 0) = (0, 0, 0, 0) := hZ_init.self_of_nhds
  have hγw0 : γ (0, 0) = (0, 0, 0, 0) := by simp [γ, Y, U, Q, hZ0]
  have hODEs : ∀ᶠ w in 𝓝 ((0 : ℂ), (0 : ℂ)),
      deriv (fun x ↦ Y (x, w.2)) w.1 = -Gq (γ w) ∧
      deriv (fun x ↦ U (x, w.2)) w.1 = G (γ w) - Q w * Gq (γ w) ∧
      deriv (fun x ↦ Q (x, w.2)) w.1 = Gy (γ w) + Q w * Gp (γ w) := by
    filter_upwards [hZ_ode, hZ_an.eventually_analyticAt, hX_eq] with w hw hZw hXw
    have hγ_eq : γMap (w.2, Z w) = γ w := by
      dsimp [γMap, γ, Y, U, Q]; rw [show (Z w).1 = w.1 from hXw]
    have hdZ := hasDerivAt_partial_fst_ex hZw.differentiableAt
    rw [hw] at hdZ
    let p21 : ℂ × ℂ × ℂ × ℂ →L[ℂ] ℂ :=
      (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ))
    let p221 : ℂ × ℂ × ℂ × ℂ →L[ℂ] ℂ :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).comp
        ((ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ)))
    let p222 : ℂ × ℂ × ℂ × ℂ →L[ℂ] ℂ :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).comp
        ((ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ)))
    have h1 : HasDerivAt (fun x ↦ (Z (x, w.2)).2.1) (-Gq (γ w)) w.1 := by
      rw [← hγ_eq]
      simpa [p21, P, Function.comp_def] using p21.hasFDerivAt.comp_hasDerivAt w.1 hdZ
    have hdY : HasDerivAt (fun x ↦ Y (x, w.2)) (0 + -Gq (γ w)) w.1 :=
      (hasDerivAt_const w.1 w.2).add h1
    have hdU : HasDerivAt (fun x ↦ U (x, w.2)) (G (γ w) - Q w * Gq (γ w)) w.1 := by
      simpa [U, p221, P, z4Map, Q, hγ_eq, Function.comp_def] using
        p221.hasFDerivAt.comp_hasDerivAt w.1 hdZ
    have hdQ : HasDerivAt (fun x ↦ Q (x, w.2)) (Gy (γ w) + Q w * Gp (γ w)) w.1 := by
      simpa [Q, p222, P, z4Map, hγ_eq, Function.comp_def] using
        p222.hasFDerivAt.comp_hasDerivAt w.1 hdZ
    exact ⟨hdY.deriv.trans (zero_add _), hdU.deriv, hdQ.deriv⟩
  let Us : ℂ × ℂ → ℂ := fun w ↦ deriv (fun s ↦ U (w.1, s)) w.2
  let Ys : ℂ × ℂ → ℂ := fun w ↦ deriv (fun s ↦ Y (w.1, s)) w.2
  let Δ : ℂ × ℂ → ℂ := fun w ↦ Us w - Q w * Ys w
  have hUs_an : AnalyticAt ℂ Us (0, 0) := analyticAt_partial_snd_ex hU_an
  have hYs_an : AnalyticAt ℂ Ys (0, 0) := analyticAt_partial_snd_ex hY_an
  have hΔ_an : AnalyticAt ℂ Δ (0, 0) := hUs_an.sub (hQ_an.mul hYs_an)
  have hY_init : (fun s ↦ Y (0, s)) =ᶠ[𝓝 0] id := hZ_init.mono fun s hs ↦ by simp [Y, hs]
  have hU_init : (fun s ↦ U (0, s)) =ᶠ[𝓝 0] 0 := hZ_init.mono fun s hs ↦ by simp [U, hs]
  have hQ_init : (fun s ↦ Q (0, s)) =ᶠ[𝓝 0] 0 := hZ_init.mono fun s hs ↦ by simp [Q, hs]
  have hΔ_init : (fun s ↦ Δ (0, s)) =ᶠ[𝓝 0] 0 := by
    filter_upwards [hU_init.deriv, hQ_init] with s hUs0 hQs0; dsimp [Δ, Us]; rw [hUs0, hQs0]; simp
  let Hq : ℂ × ℂ → ℂ := Gq ∘ γ
  have hHq_an : AnalyticAt ℂ Hq (0, 0) := hGq.comp_of_eq hγw_an hγw0
  have hΔ_pde : ∀ᶠ w in 𝓝 ((0 : ℂ), (0 : ℂ)),
      deriv (fun x ↦ Δ (x, w.2)) w.1 = Gp (γ w) * Δ w + 0 * deriv (fun s ↦ Δ (w.1, s)) w.2 := by
    obtain ⟨W_nhd, hW_sub, hW_open, h0W⟩ := _root_.eventually_nhds_iff.mp
      (hODEs.and (hU_an.eventually_analyticAt.and (hY_an.eventually_analyticAt.and
        (hQ_an.eventually_analyticAt.and (hUs_an.eventually_analyticAt.and
          (hYs_an.eventually_analyticAt.and (hHq_an.eventually_analyticAt.and
            (hγw_an.continuousAt.tendsto.eventually
              (hγw0.symm ▸ hG.eventually_analyticAt)))))))))
    filter_upwards [hW_open.mem_nhds h0W] with w hw
    rcases hW_sub w hw with ⟨hode_w, hUw, hYw, hQw, hUsw, hYsw, hHqw, hGw⟩
    have hdΔ_x : deriv (fun x ↦ Δ (x, w.2)) w.1 =
        deriv (fun x ↦ Us (x, w.2)) w.1 -
          (deriv (fun x ↦ Q (x, w.2)) w.1 * Ys w + Q w * deriv (fun x ↦ Ys (x, w.2)) w.1) :=
      ((hasDerivAt_partial_fst_ex hUsw.differentiableAt).sub
        ((hasDerivAt_partial_fst_ex hQw.differentiableAt).mul
          (hasDerivAt_partial_fst_ex hYsw.differentiableAt))).deriv
    have hs_mem : {s : ℂ | (w.1, s) ∈ W_nhd} ∈ 𝓝 w.2 :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hW_open.mem_nhds hw)
    have hYx_eq_s : (fun s ↦ deriv (fun x ↦ Y (x, s)) w.1) =ᶠ[𝓝 w.2] fun s ↦ -Hq (w.1, s) :=
      Filter.eventually_of_mem hs_mem fun s hs ↦ (hW_sub (w.1, s) hs).1.1
    have hUx_eq_s : (fun s ↦ deriv (fun x ↦ U (x, s)) w.1) =ᶠ[𝓝 w.2]
        fun s ↦ G (γ (w.1, s)) - Q (w.1, s) * Hq (w.1, s) :=
      Filter.eventually_of_mem hs_mem fun s hs ↦ (hW_sub (w.1, s) hs).1.2.1
    have hdHq_s := hasDerivAt_partial_snd_ex hHqw.differentiableAt
    have hdQ_s := hasDerivAt_partial_snd_ex hQw.differentiableAt
    have hdG_s : HasDerivAt (fun s ↦ G (γ (w.1, s)))
        (Ys w * Gy (γ w) + Us w * Gp (γ w) + deriv (fun s ↦ Q (w.1, s)) w.2 * Gq (γ w)) w.2 := by
      have hc := hGw.differentiableAt.hasFDerivAt.comp_hasDerivAt w.2
        ((hasDerivAt_const w.2 w.1).prodMk
          ((hasDerivAt_partial_snd_ex hYw.differentiableAt).prodMk
            ((hasDerivAt_partial_snd_ex hUw.differentiableAt).prodMk hdQ_s)))
      have hvec : ((0 : ℂ), Ys w, Us w, deriv (fun s ↦ Q (w.1, s)) w.2) =
          Ys w • ((0 : ℂ), 1, 0, 0) + Us w • ((0 : ℂ), 0, 1, 0) +
            deriv (fun s ↦ Q (w.1, s)) w.2 • ((0 : ℂ), 0, 0, 1) := by ext <;> simp
      have hlin : fderiv ℂ G (γ w) (0, Ys w, Us w, deriv (fun s ↦ Q (w.1, s)) w.2) =
          Ys w * Gy (γ w) + Us w * Gp (γ w) + deriv (fun s ↦ Q (w.1, s)) w.2 * Gq (γ w) := by
        rw [hvec, map_add, map_add, map_smul, map_smul, map_smul]; simp [Gy, Gp, Gq, smul_eq_mul]
      rwa [hlin] at hc
    rw [hdΔ_x, (deriv_partial_snd_fst_eq_ex hUw).symm, (deriv_partial_snd_fst_eq_ex hYw).symm,
      hUx_eq_s.deriv_eq.trans (hdG_s.sub (hdQ_s.mul hdHq_s)).deriv,
      hYx_eq_s.deriv_eq.trans hdHq_s.neg.deriv, hode_w.2.2]
    dsimp [Hq, Δ]; ring
  have hΔ_zero : Δ =ᶠ[𝓝 ((0 : ℂ), (0 : ℂ))] 0 :=
    eventuallyEq_zero_of_linear_firstOrder hΔ_an (hGp.comp_of_eq hγw_an hγw0)
      analyticAt_const hΔ_init hΔ_pde
  let Φ : ℂ × ℂ → ℂ × ℂ := fun w ↦ (w.1, Y w)
  have hΦ_an : AnalyticAt ℂ Φ (0, 0) := analyticAt_fst.prod hY_an
  have hΦ0 : Φ (0, 0) = (0, 0) := by simp [Φ, Y, hZ0]
  let gq0 : ℂ := Gq (0, 0, 0, 0)
  let L_cle : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
    { toFun := fun v ↦ (v.1, -gq0 * v.1 + v.2)
      invFun := fun v ↦ (v.1, gq0 * v.1 + v.2)
      map_add' := fun _ _ ↦ by ext <;> simp; ring
      map_smul' := fun _ _ ↦ by ext <;> simp; ring
      left_inv := fun _ ↦ by ext <;> simp
      right_inv := fun _ ↦ by ext <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hΦ_fderiv : fderiv ℂ Φ (0, 0) = (L_cle : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) := by
    have hYx0 : fderiv ℂ Y (0, 0) (1, 0) = -gq0 := by
      rw [← deriv_fst_eq_fderiv_ex hY_an.differentiableAt]
      simpa [gq0, hγw0] using hODEs.self_of_nhds.1
    have hYs0 : fderiv ℂ Y (0, 0) (0, 1) = 1 := by
      rw [← deriv_snd_eq_fderiv_ex hY_an.differentiableAt]; simpa using hY_init.deriv_eq
    have hdΦ : HasFDerivAt Φ ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod (fderiv ℂ Y (0, 0))) (0, 0) :=
      (hasFDerivAt_fst (𝕜 := ℂ)).prodMk hY_an.differentiableAt.hasFDerivAt
    rw [hdΦ.fderiv]; refine ContinuousLinearMap.ext fun v ↦ Prod.ext rfl ?_
    change fderiv ℂ Y (0, 0) v = -gq0 * v.1 + v.2
    rw [show v = v.1 • ((1 : ℂ), 0) + v.2 • (0, (1 : ℂ)) by ext <;> simp,
      map_add, map_smul, map_smul, hYx0, hYs0]; simp; ring
  obtain ⟨Θ, hΘ_coe, h0_src, -, -, hΘ_symm_an⟩ :=
    hΦ_an.exists_openPartialHomeomorph hΦ_fderiv Filter.univ_mem
  have h0_tgt : ((0 : ℂ), (0 : ℂ)) ∈ Θ.target := by
    have hm := Θ.map_source h0_src; rwa [hΘ_coe, hΦ0] at hm
  let Ψ : ℂ × ℂ → ℂ × ℂ := Θ.symm
  have hΨ_an : AnalyticAt ℂ Ψ (0, 0) := hΘ_symm_an (0, 0) h0_tgt
  have hΨ0 : Ψ (0, 0) = (0, 0) := by have hl := Θ.left_inv h0_src; rwa [hΘ_coe, hΦ0] at hl
  let S : ℂ × ℂ → ℂ := fun q ↦ (Ψ q).2
  have hS_an : AnalyticAt ℂ S (0, 0) := analyticAt_snd.comp hΨ_an
  have hS0 : S (0, 0) = 0 := by simp [S, hΨ0]
  have hΦΨ : ∀ᶠ q in 𝓝 ((0 : ℂ), (0 : ℂ)), (Ψ q).1 = q.1 ∧ Y (q.1, S q) = q.2 := by
    filter_upwards [Θ.open_target.mem_nhds h0_tgt] with q hq
    have hrinv : Φ (Ψ q) = q := by rw [← hΘ_coe]; exact Θ.right_inv hq
    obtain ⟨h1, h2⟩ := Prod.mk.inj hrinv
    change Y (Ψ q) = q.2 at h2; rw [show Ψ q = ((Ψ q).1, S q) from rfl, h1] at h2
    exact ⟨h1, h2⟩
  have hS_init : (fun y ↦ S (0, y)) =ᶠ[𝓝 0] id := by
    filter_upwards [hY_init, ((continuous_const.prodMk continuous_id).tendsto (0 : ℂ)).eventually
      (Θ.open_source.mem_nhds h0_src)] with y hy hsrc
    dsimp at hy hsrc ⊢
    have hlinv : Ψ (Θ (0, y)) = (0, y) := Θ.left_inv hsrc
    rw [show Θ (0, y) = (0, y) by rw [hΘ_coe]; dsimp [Φ]; rw [hy]] at hlinv
    exact congrArg Prod.snd hlinv
  let u : ℂ × ℂ → ℂ := fun q ↦ U (q.1, S q)
  have hu_an : AnalyticAt ℂ u (0, 0) :=
    hU_an.comp_of_eq (analyticAt_fst.prod hS_an) (Prod.ext rfl hS0)
  have hu_init : (fun y ↦ u (0, y)) =ᶠ[𝓝 0] 0 := by
    filter_upwards [hS_init, hU_init] with y hSy hUy; dsimp [u] at hSy hUy ⊢; rw [hSy, hUy]
  refine ⟨u, hu_an, hu_init, ?_⟩
  let lift : ℂ × ℂ → ℂ × ℂ := fun q ↦ (q.1, S q)
  have hlift_an : AnalyticAt ℂ lift (0, 0) := analyticAt_fst.prod hS_an
  have hlift_tend : Tendsto lift (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    simpa [lift, hS0] using hlift_an.continuousAt.tendsto
  obtain ⟨V_nhd, hV_sub, hV_open, h0V⟩ := _root_.eventually_nhds_iff.mp
    (hΦΨ.and (hS_an.eventually_analyticAt.and ((hlift_tend.eventually hODEs).and
      ((hlift_tend.eventually hΔ_zero).and ((hlift_tend.eventually hU_an.eventually_analyticAt).and
        (hlift_tend.eventually hY_an.eventually_analyticAt))))))
  filter_upwards [hV_open.mem_nhds h0V] with q hq
  rcases hV_sub q hq with ⟨⟨_, hYS⟩, hSq_an, hode_l, hΔ_l, hUl_an, hYl_an⟩
  have hUs_eq : Us (lift q) = Q (lift q) * Ys (lift q) := sub_eq_zero.mp hΔ_l
  have chain_fst : ∀ {f : ℂ × ℂ → ℂ}, AnalyticAt ℂ f (lift q) →
      HasDerivAt (fun x ↦ f (x, S (x, q.2)))
        (deriv (fun x ↦ f (x, S q)) q.1 +
          deriv (fun s ↦ f (q.1, s)) (S q) * deriv (fun x ↦ S (x, q.2)) q.1) q.1 := by
    intro f hf_l
    have hdSx := hasDerivAt_partial_fst_ex hSq_an.differentiableAt
    have hc := hf_l.differentiableAt.hasFDerivAt.comp_hasDerivAt q.1
      ((hasDerivAt_id q.1).prodMk hdSx)
    have hlin : fderiv ℂ f (lift q) (1, deriv (fun x ↦ S (x, q.2)) q.1) =
        deriv (fun x ↦ f (x, S q)) q.1 +
          deriv (fun s ↦ f (q.1, s)) (S q) * deriv (fun x ↦ S (x, q.2)) q.1 := by
      rw [show ((1 : ℂ), deriv (fun x ↦ S (x, q.2)) q.1) =
          (1 : ℂ) • ((1 : ℂ), 0) + deriv (fun x ↦ S (x, q.2)) q.1 • (0, (1 : ℂ)) by ext <;> simp,
        map_add, map_smul, map_smul, ← deriv_fst_eq_fderiv_ex hf_l.differentiableAt,
        ← deriv_snd_eq_fderiv_ex hf_l.differentiableAt]
      simp [lift, smul_eq_mul, mul_comm]
    rwa [hlin] at hc
  have chain_snd : ∀ {f : ℂ × ℂ → ℂ}, AnalyticAt ℂ f (lift q) →
      HasDerivAt (fun y ↦ f (q.1, S (q.1, y)))
        (deriv (fun s ↦ f (q.1, s)) (S q) * deriv (fun y ↦ S (q.1, y)) q.2) q.2 := by
    intro f hf_l
    have hdSy := hasDerivAt_partial_snd_ex hSq_an.differentiableAt
    have hc := hf_l.differentiableAt.hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk hdSy)
    have hlin : fderiv ℂ f (lift q) (0, deriv (fun y ↦ S (q.1, y)) q.2) =
        deriv (fun s ↦ f (q.1, s)) (S q) * deriv (fun y ↦ S (q.1, y)) q.2 := by
      rw [show ((0 : ℂ), deriv (fun y ↦ S (q.1, y)) q.2) =
          deriv (fun y ↦ S (q.1, y)) q.2 • (0, (1 : ℂ)) by ext <;> simp,
        map_smul, ← deriv_snd_eq_fderiv_ex hf_l.differentiableAt]
      simp [lift, smul_eq_mul, mul_comm]
    rwa [hlin] at hc
  have hYS_ev_x : (fun x ↦ Y (x, S (x, q.2))) =ᶠ[𝓝 q.1] fun _ ↦ q.2 :=
    ((continuous_id.prodMk continuous_const).continuousAt.eventually
      (hV_open.mem_nhds hq)).mono fun x hx ↦ (hV_sub (x, q.2) hx).1.2
  have hYS_ev_y : (fun y ↦ Y (q.1, S (q.1, y))) =ᶠ[𝓝 q.2] id :=
    ((continuous_const.prodMk continuous_id).continuousAt.eventually
      (hV_open.mem_nhds hq)).mono fun y hy ↦ (hV_sub (q.1, y) hy).1.2
  have hYs_Sx : deriv (fun x ↦ Y (x, S q)) q.1 +
      Ys (lift q) * deriv (fun x ↦ S (x, q.2)) q.1 = 0 :=
    (chain_fst hYl_an).unique ((hasDerivAt_const q.1 q.2).congr_of_eventuallyEq hYS_ev_x)
  have hYs_Sy : Ys (lift q) * deriv (fun y ↦ S (q.1, y)) q.2 = 1 :=
    (chain_snd hYl_an).unique ((hasDerivAt_id q.2).congr_of_eventuallyEq hYS_ev_y)
  change deriv (fun x ↦ U (x, S (x, q.2))) q.1 = _; rw [(chain_fst hUl_an).deriv]
  have huy_eq : deriv (fun y ↦ u (q.1, y)) q.2 = Q (lift q) := by
    change deriv (fun y ↦ U (q.1, S (q.1, y))) q.2 = Q (lift q)
    rw [(chain_snd hUl_an).deriv, show deriv (fun s ↦ U (q.1, s)) (S q) = Us (lift q) from rfl,
      hUs_eq, mul_assoc, hYs_Sy, mul_one]
  have hγ_lift : γ (lift q) = (q.1, q.2, u q, deriv (fun y ↦ u (q.1, y)) q.2) := by
    dsimp [γ, lift, u]; rw [hYS, huy_eq]
  rw [hode_l.1] at hYs_Sx
  rw [hode_l.2.1, show deriv (fun s ↦ U (q.1, s)) (S q) = Us (lift q) from rfl, hUs_eq, ← hγ_lift]
  linear_combination Q (lift q) * hYs_Sx

private lemma exists_analyticAt_firstOrderCauchy_complex {F : ℂ × ℂ × ℂ × ℂ → ℂ} {t : ℂ → ℂ}
    (ht : AnalyticAt ℂ t 0) (hF : AnalyticAt ℂ F (0, 0, t 0, deriv t 0)) :
    ∃ p : ℂ × ℂ → ℂ, AnalyticAt ℂ p (0, 0) ∧
      ((fun y ↦ p (0, y)) =ᶠ[𝓝 0] t) ∧
      ∀ᶠ q in 𝓝 ((0 : ℂ), (0 : ℂ)),
        deriv (fun x ↦ p (x, q.2)) q.1 = F (q.1, q.2, p q, deriv (fun y ↦ p (q.1, y)) q.2) := by
  have hdt : AnalyticAt ℂ (deriv t) 0 := analyticAt_deriv_ex ht
  let shift : ℂ × ℂ × ℂ × ℂ → ℂ × ℂ × ℂ × ℂ :=
    fun w ↦ (w.1, w.2.1, t w.2.1 + w.2.2.1, deriv t w.2.1 + w.2.2.2)
  have hw21 : AnalyticAt ℂ (fun w : ℂ × ℂ × ℂ × ℂ ↦ w.2.1) (0, 0, 0, 0) :=
    analyticAt_linear_ex (by intros; rfl) (by intros; rfl) _
  have hw221 : AnalyticAt ℂ (fun w : ℂ × ℂ × ℂ × ℂ ↦ w.2.2.1) (0, 0, 0, 0) :=
    analyticAt_linear_ex (by intros; rfl) (by intros; rfl) _
  have hw222 : AnalyticAt ℂ (fun w : ℂ × ℂ × ℂ × ℂ ↦ w.2.2.2) (0, 0, 0, 0) :=
    analyticAt_linear_ex (by intros; rfl) (by intros; rfl) _
  have hshift_an : AnalyticAt ℂ shift (0, 0, 0, 0) :=
    analyticAt_fst.prod (hw21.prod
      (((ht.comp_of_eq hw21 rfl).add hw221).prod ((hdt.comp_of_eq hw21 rfl).add hw222)))
  obtain ⟨u, hu_an, hu_init, hu_pde⟩ :=
    exists_analyticAt_firstOrderCauchy_zero_complex (hF.comp_of_eq hshift_an (by simp [shift]))
  let p : ℂ × ℂ → ℂ := fun q ↦ t q.2 + u q
  refine ⟨p, (ht.comp_of_eq analyticAt_snd rfl).add hu_an,
    hu_init.mono fun y hy ↦ by dsimp [p] at hy ⊢; rw [hy, add_zero], ?_⟩
  filter_upwards [hu_pde, hu_an.eventually_analyticAt,
    (continuous_snd.tendsto ((0 : ℂ), (0 : ℂ))).eventually ht.eventually_analyticAt]
    with q hq huq htq
  have hpx : deriv (fun x ↦ p (x, q.2)) q.1 = deriv (fun x ↦ u (x, q.2)) q.1 :=
    (((hasDerivAt_const q.1 (t q.2)).add
      (hasDerivAt_partial_fst_ex huq.differentiableAt)).deriv).trans (zero_add _)
  have hpy : deriv (fun y ↦ p (q.1, y)) q.2 = deriv t q.2 + deriv (fun y ↦ u (q.1, y)) q.2 :=
    (htq.differentiableAt.hasDerivAt.add (hasDerivAt_partial_snd_ex huq.differentiableAt)).deriv
  rw [hpx, hq, hpy]; rfl

end ComplexExistence

/-! ### 3. Real Complexification Descent and General `[RCLike 𝕜]` Cauchy–Kovalevskaya Theorems -/

section GeneralRCLike

private lemma hasDerivAt_star_comp_star {f : ℂ → ℂ} {a d : ℂ} (hf : HasDerivAt f d (star a)) :
    HasDerivAt (fun w ↦ star (f (star w))) (star d) a := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  have hst : Tendsto (star : ℂ → ℂ) (𝓝[≠] a) (𝓝[≠] star a) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_star.continuousAt.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hw h ↦ hw (star_involutive.injective h))
  exact ((continuous_star.tendsto _).comp (hf.comp hst)).congr fun _ ↦ by simp [slope_def_field]

private lemma deriv_star_comp_star {g : ℂ → ℂ} {z : ℂ} :
    deriv (fun w ↦ star (g (star w))) z = star (deriv g (star z)) := by
  by_cases hg : DifferentiableAt ℂ g (star z)
  · exact (hasDerivAt_star_comp_star hg.hasDerivAt).deriv
  · have hng : ¬ DifferentiableAt ℂ (fun w ↦ star (g (star w))) z := fun hd ↦ hg <| by
      have hd0 : HasDerivAt (fun w ↦ star (g (star w)))
          (deriv (fun w ↦ star (g (star w))) z) (star (star z)) := by
        rw [star_star]; exact hd.hasDerivAt
      simpa using (hasDerivAt_star_comp_star hd0).differentiableAt
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hng, star_zero]

private lemma deriv_ofReal_comp {g : ℂ → ℂ} {f : ℝ → ℝ} {x : ℝ}
    (hg : DifferentiableAt ℂ g (x : ℂ))
    (heq : (fun y : ℝ ↦ g (y : ℂ)) =ᶠ[𝓝 x] fun y : ℝ ↦ Complex.ofReal (f y)) :
    deriv g (x : ℂ) = Complex.ofReal (deriv f x) := by
  have hdf_c : HasDerivAt (fun y : ℝ ↦ g (y : ℂ)) (deriv g (x : ℂ)) x := by
    simpa [Function.comp_def] using
      (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x Complex.ofRealCLM.hasDerivAt
  have hdf : HasDerivAt f (deriv g (x : ℂ)).re x :=
    (by simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hdf_c :
      HasDerivAt (fun y : ℝ ↦ (g (y : ℂ)).re) _ x).congr_of_eventuallyEq
      (heq.mono fun y hy ↦ by dsimp at hy ⊢; rw [hy, Complex.ofReal_re])
  have h1 : HasDerivAt (fun y : ℝ ↦ Complex.ofReal (f y))
      (Complex.ofReal (deriv g (x : ℂ)).re) x := by
    simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdf
  rw [← hdf.deriv] at h1
  exact (h1.congr_of_eventuallyEq heq).unique hdf_c |>.symm

private def equivFin4 (𝕜 : Type*) [RCLike 𝕜] : (𝕜 × 𝕜 × 𝕜 × 𝕜) ≃L[𝕜] (Fin 4 → 𝕜) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w ↦ ![w.1, w.2.1, w.2.2.1, w.2.2.2]
      invFun := fun f ↦ (f 0, f 1, f 2, f 3)
      left_inv := fun _ ↦ by simp
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }

private lemma exists_analyticAt_firstOrderCauchy_real {F : ℝ × ℝ × ℝ × ℝ → ℝ} {t : ℝ → ℝ}
    (ht : AnalyticAt ℝ t 0) (hF : AnalyticAt ℝ F (0, 0, t 0, deriv t 0)) :
    ∃ p : ℝ × ℝ → ℝ, AnalyticAt ℝ p (0, 0) ∧
      ((fun y ↦ p (0, y)) =ᶠ[𝓝 0] t) ∧
      ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)),
        deriv (fun x ↦ p (x, q.2)) q.1 = F (q.1, q.2, p q, deriv (fun y ↦ p (q.1, y)) q.2) := by
  let e1R : ℝ ≃L[ℝ] (Fin 1 → ℝ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  let e1C : ℂ ≃L[ℂ] (Fin 1 → ℂ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  obtain ⟨rt, hrt, T₁, hT₁_an, hT₁_real, hT₁_star⟩ :=
    (ht.comp_of_eq (e1R.symm.analyticAt (e1R 0)) (e1R.symm_apply_apply 0)).exists_complexification
  let T : ℂ → ℂ := T₁ ∘ e1C
  have he1_0 : e1C 0 = fun i : Fin 1 ↦ (e1R 0 i : ℂ) := by ext i; simp [e1C, e1R]
  have hT_an : AnalyticAt ℂ T 0 := (hT₁_an _ (he1_0 ▸ mem_ball_self hrt)).comp (e1C.analyticAt 0)
  have hT_real : (fun y : ℝ ↦ T (y : ℂ)) =ᶠ[𝓝 0] fun y : ℝ ↦ Complex.ofReal (t y) := by
    filter_upwards [e1R.continuous.continuousAt.preimage_mem_nhds
      (ball_mem_nhds (e1R 0) hrt)] with y hy
    have h1 := hT₁_real (e1R y) hy
    rw [show (fun i : Fin 1 ↦ (e1R y i : ℂ)) = e1C (y : ℂ) by ext i; simp [e1R, e1C]] at h1
    simpa [T] using h1
  have hT_star : ∀ z : ℂ, T (star z) = star (T z) := fun z ↦
    (congrArg T₁ (by ext i; simp [e1C] : e1C (star z) = star (e1C z))).trans (hT₁_star (e1C z))
  have hT0 : T 0 = Complex.ofReal (t 0) := by simpa using hT_real.self_of_nhds
  have hdT0 : deriv T 0 = Complex.ofReal (deriv t 0) :=
    deriv_ofReal_comp (x := 0) (by simpa using hT_an.differentiableAt) hT_real
  let c₀R : ℝ × ℝ × ℝ × ℝ := (0, 0, t 0, deriv t 0)
  obtain ⟨rF, hrF, Φ₁, hΦ₁_an, hΦ₁_real, hΦ₁_star⟩ :=
    (hF.comp_of_eq ((equivFin4 ℝ).symm.analyticAt (equivFin4 ℝ c₀R))
      ((equivFin4 ℝ).symm_apply_apply c₀R)).exists_complexification
  let Φ : ℂ × ℂ × ℂ × ℂ → ℂ := Φ₁ ∘ equivFin4 ℂ
  let c₀C : ℂ × ℂ × ℂ × ℂ := (0, 0, T 0, deriv T 0)
  have hto4C_c₀ : equivFin4 ℂ c₀C = fun i : Fin 4 ↦ (equivFin4 ℝ c₀R i : ℂ) := by
    ext i; fin_cases i <;> simp [equivFin4, c₀C, c₀R, hT0, hdT0]
  have hΦ_an : AnalyticAt ℂ Φ (0, 0, T 0, deriv T 0) :=
    (hΦ₁_an _ (hto4C_c₀ ▸ mem_ball_self hrF)).comp ((equivFin4 ℂ).analyticAt c₀C)
  have hΦ_real : ∀ᶠ w : ℝ × ℝ × ℝ × ℝ in 𝓝 c₀R,
      Φ (w.1, w.2.1, w.2.2.1, w.2.2.2) = (F w : ℂ) := by
    filter_upwards [(equivFin4 ℝ).continuous.continuousAt.preimage_mem_nhds
      (ball_mem_nhds (equivFin4 ℝ c₀R) hrF)] with w hw
    have h1 := hΦ₁_real (equivFin4 ℝ w) hw
    rw [show (fun i : Fin 4 ↦ (equivFin4 ℝ w i : ℂ)) = equivFin4 ℂ (w.1, w.2.1, w.2.2.1, w.2.2.2)
      by ext i; fin_cases i <;> rfl, Function.comp_apply, (equivFin4 ℝ).symm_apply_apply] at h1
    exact h1
  have hΦ_star : ∀ z : ℂ × ℂ × ℂ × ℂ, Φ (star z) = star (Φ z) := fun z ↦
    (congrArg Φ₁ (by ext i; fin_cases i <;> rfl : equivFin4 ℂ (star z) = star (equivFin4 ℂ z)))
      |>.trans (hΦ₁_star (equivFin4 ℂ z))
  obtain ⟨P, hP_an, hP_init, hP_pde⟩ := exists_analyticAt_firstOrderCauchy_complex hT_an hΦ_an
  let P_conj : ℂ × ℂ → ℂ := fun q ↦ star (P (star q))
  have hstar00 : star ((0 : ℂ), (0 : ℂ)) = (0, 0) := by ext <;> simp
  have hP_conj_an : AnalyticAt ℂ P_conj (0, 0) := by
    have hss := hP_an.star_star
    rw [hstar00] at hss
    exact hss
  have hP_conj_init : (fun y ↦ P_conj (0, y)) =ᶠ[𝓝 0] T := by
    have hst1 : Tendsto (star : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
      have ht0 := continuous_star.tendsto (0 : ℂ)
      rwa [star_zero] at ht0
    filter_upwards [hst1.eventually hP_init] with y hy
    have hy' : P (0, star y) = T (star y) := hy
    change star (P (star (0, y))) = T y
    rw [show star ((0 : ℂ), y) = (0, star y) by ext <;> simp, hy', hT_star, star_star]
  have hP_conj_pde : ∀ᶠ q in 𝓝 ((0 : ℂ), (0 : ℂ)),
      deriv (fun x ↦ P_conj (x, q.2)) q.1 =
        Φ (q.1, q.2, P_conj q, deriv (fun y ↦ P_conj (q.1, y)) q.2) := by
    have hst2 : Tendsto (star : ℂ × ℂ → ℂ × ℂ) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
      have ht0 := continuous_star.tendsto ((0 : ℂ), (0 : ℂ))
      rwa [hstar00] at ht0
    filter_upwards [hst2.eventually hP_pde] with q hq
    have hdx : deriv (fun x ↦ P_conj (x, q.2)) q.1 =
        star (deriv (fun x ↦ P (x, star q.2)) (star q.1)) :=
      deriv_star_comp_star (g := fun x ↦ P (x, star q.2))
    have hdy : deriv (fun y ↦ P_conj (q.1, y)) q.2 =
        star (deriv (fun y ↦ P (star q.1, y)) (star q.2)) :=
      deriv_star_comp_star (g := fun y ↦ P (star q.1, y))
    change _ = Φ _
    rw [hdx, hdy]
    have hq' : deriv (fun x ↦ P (x, star q.2)) (star q.1) =
        Φ (star q.1, star q.2, P (star q), deriv (fun y ↦ P (star q.1, y)) (star q.2)) := hq
    rw [hq', ← hΦ_star]
    congr 1; ext <;> simp [P_conj]
  have hP_symm := eventuallyEq_of_firstOrderCauchy hΦ_an hP_conj_an hP_an hP_conj_init hP_init
    hP_conj_pde hP_pde
  let embR : (ℝ × ℝ) →L[ℝ] (ℂ × ℂ) :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hemb0 : embR (0, 0) = (0, 0) := by ext <;> simp [embR]
  let p : ℝ × ℝ → ℝ := fun q ↦ (P (embR q)).re
  have hp_an : AnalyticAt ℝ p (0, 0) :=
    (Complex.reCLM.analyticAt _).comp
      ((hP_an.restrictScalars (𝕜 := ℝ)).comp_of_eq (embR.analyticAt (0, 0)) hemb0)
  have hemb_tend : Tendsto embR (𝓝 (0, 0)) (𝓝 (0, 0)) := hemb0 ▸ embR.continuous.tendsto (0, 0)
  have hp_real : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), Complex.ofReal (p q) = P (embR q) := by
    filter_upwards [hemb_tend.eventually hP_symm] with q hq
    have h1 : P_conj (embR q) = P (embR q) := hq
    exact Complex.conj_eq_iff_re.mp
      (by simpa [P_conj, show star (embR q) = embR q by ext <;> simp [embR]] using h1)
  have hp_init : (fun y ↦ p (0, y)) =ᶠ[𝓝 0] t := by
    filter_upwards [(by simpa using Complex.continuous_ofReal.tendsto 0 :
      Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝 0) (𝓝 0)).eventually hP_init, hT_real] with y hy1 hy2
    dsimp [p, embR] at hy1 hy2 ⊢; rw [hy1, hy2, Complex.ofReal_re]
  refine ⟨p, hp_an, hp_init, ?_⟩
  obtain ⟨U, hU_sub, hU_open, h0U⟩ := _root_.eventually_nhds_iff.mp
    (hp_real.and ((hemb_tend.eventually hP_pde).and
      (hemb_tend.eventually hP_an.eventually_analyticAt)))
  let zR : ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun q ↦ (q.1, q.2, p q, deriv (fun y ↦ p (q.1, y)) q.2)
  have hzR_an : AnalyticAt ℝ zR (0, 0) :=
    analyticAt_fst.prod (analyticAt_snd.prod (hp_an.prod (analyticAt_partial_snd_ex hp_an)))
  have hzR0 : zR (0, 0) = c₀R := by simp [zR, c₀R, hp_init.self_of_nhds, hp_init.deriv_eq]
  filter_upwards [hU_open.mem_nhds h0U,
    (by simpa [hzR0] using hzR_an.continuousAt.tendsto : Tendsto zR (𝓝 (0, 0)) (𝓝 c₀R)).eventually
      hΦ_real] with q hq hΦq
  rcases hU_sub q hq with ⟨hpreal_q, hpde_q, hPan_q⟩
  have hdx : deriv (fun x : ℂ ↦ P (x, (q.2 : ℂ))) (q.1 : ℂ) =
      Complex.ofReal (deriv (fun x : ℝ ↦ p (x, q.2)) q.1) := by
    have hdP : DifferentiableAt ℂ (fun x : ℂ ↦ P (x, (q.2 : ℂ))) (q.1 : ℂ) :=
      ((hPan_q.comp_of_eq (analyticAt_id.prod analyticAt_const)
        (by ext <;> simp [embR])).differentiableAt)
    exact deriv_ofReal_comp hdP
      (((continuous_id.prodMk continuous_const).continuousAt.eventually (hU_open.mem_nhds hq)).mono
        fun x hx ↦ (hU_sub (x, q.2) hx).1.symm)
  have hdy : deriv (fun y : ℂ ↦ P ((q.1 : ℂ), y)) (q.2 : ℂ) =
      Complex.ofReal (deriv (fun y : ℝ ↦ p (q.1, y)) q.2) := by
    have hdP : DifferentiableAt ℂ (fun y : ℂ ↦ P ((q.1 : ℂ), y)) (q.2 : ℂ) :=
      ((hPan_q.comp_of_eq (analyticAt_const.prod analyticAt_id)
        (by ext <;> simp [embR])).differentiableAt)
    exact deriv_ofReal_comp hdP
      (((continuous_const.prodMk continuous_id).continuousAt.eventually (hU_open.mem_nhds hq)).mono
        fun y hy ↦ (hU_sub (q.1, y) hy).1.symm)
  apply Complex.ofReal_injective
  rw [← hdx]
  change deriv (fun x : ℂ ↦ P (x, (embR q).2)) (embR q).1 = Complex.ofReal (F (zR q))
  rw [hpde_q, ← hΦq]
  dsimp [embR, zR] at hpreal_q ⊢
  rw [← hpreal_q, hdy]

private lemma analyticAt_of_semilinearIsometry {𝕜₁ 𝕜₂ E₁ E₂ : Type*}
    [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜₁ E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜₂ E₂]
    (σ : 𝕜₁ ≃+* 𝕜₂) (hσ : ∀ c, ‖σ c‖ = ‖c‖) (e : E₁ ≃+ E₂)
    (he_smul : ∀ (c : 𝕜₁) (x : E₁), e (c • x) = σ c • e x) (he_norm : ∀ x, ‖e x‖ = ‖x‖)
    {a : E₁} {b : E₂} (hab : e a = b) {f : E₂ → 𝕜₂} (hf : AnalyticAt 𝕜₂ f b) :
    AnalyticAt 𝕜₁ (fun x ↦ σ.symm (f (e x))) a := by
  subst hab; obtain ⟨p, r, hp⟩ := hf
  have hσs (d : 𝕜₂) : ‖σ.symm d‖ = ‖d‖ := by simpa using (hσ (σ.symm d)).symm
  have hσi : Isometry σ.symm := AddMonoidHomClass.isometry_of_norm σ.symm hσs
  refine ⟨fun n ↦ MultilinearMap.mkContinuous
    { toFun v := σ.symm (p n (e ∘ v))
      map_update_add' := @fun _ m i x y ↦ by
        rw [Function.comp_update, Function.comp_update, Function.comp_update,
          map_add e x y, (p n).map_update_add, map_add]
      map_update_smul' := @fun _ m i c x ↦ by
        rw [Function.comp_update, Function.comp_update, he_smul,
          (p n).map_update_smul, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply,
          RingHom.id_apply, smul_eq_mul] }
    ‖p n‖ (fun v ↦ by
      change ‖σ.symm (p n (e ∘ v))‖ ≤ ‖p n‖ * ∏ i, ‖v i‖
      rw [hσs]; exact ((p n).le_opNorm (e ∘ v)).trans_eq (by simp [he_norm])),
    r, ⟨hp.r_le.trans <| FormalMultilinearSeries.radius_le_of_le fun n ↦
      MultilinearMap.mkContinuous_norm_le _ (norm_nonneg (p n)) _, hp.r_pos, fun {y} hy ↦ ?_⟩⟩
  have hey : e y ∈ Metric.eball (0 : E₂) r := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
      coe_nnNorm] at hy ⊢
    rwa [he_norm]
  have hsum := hp.hasSum hey; rw [← map_add e a y] at hsum
  exact ((hσi.continuous.tendsto _).comp hsum).congr fun s ↦ by
    rw [Function.comp_apply, map_sum]; rfl

private lemma hasDerivAt_conj_ringEquiv {𝕜₁ 𝕜₂ : Type*} [NontriviallyNormedField 𝕜₁]
    [NontriviallyNormedField 𝕜₂] (σ : 𝕜₁ ≃+* 𝕜₂) (hσ : Isometry σ) (hσs : Isometry σ.symm)
    {h : 𝕜₁ → 𝕜₁} {a d : 𝕜₁} (hd : HasDerivAt h d a) :
    HasDerivAt (fun u ↦ σ (h (σ.symm u))) (σ d) (σ a) := by
  rw [hasDerivAt_iff_tendsto_slope] at hd ⊢
  have htend : Tendsto σ.symm (𝓝[≠] (σ a)) (𝓝[≠] a) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (hσs.continuous.tendsto (σ a)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun u hu ↦ by
        simp only [mem_compl_iff, mem_singleton_iff] at hu ⊢
        intro heq; exact hu (by rw [← heq, RingEquiv.apply_symm_apply]))
  exact ((hσ.continuous.tendsto d).comp (hd.comp htend)).congr fun _ ↦ by
    simp [slope_def_field, map_div₀, map_sub]

private lemma deriv_conj_ringEquiv {𝕜₁ 𝕜₂ : Type*} [NontriviallyNormedField 𝕜₁]
    [NontriviallyNormedField 𝕜₂] (σ : 𝕜₁ ≃+* 𝕜₂) (hσ : ∀ c, ‖σ c‖ = ‖c‖)
    (g : 𝕜₁ → 𝕜₁) (x : 𝕜₁) :
    deriv (fun u ↦ σ (g (σ.symm u))) (σ x) = σ (deriv g x) := by
  have hσ_iso : Isometry σ := AddMonoidHomClass.isometry_of_norm σ hσ
  have hσs_iso : Isometry σ.symm :=
    AddMonoidHomClass.isometry_of_norm σ.symm fun d ↦ by simpa using (hσ (σ.symm d)).symm
  by_cases hg : DifferentiableAt 𝕜₁ g x
  · exact (hasDerivAt_conj_ringEquiv σ hσ_iso hσs_iso hg.hasDerivAt).deriv
  · have hng : ¬ DifferentiableAt 𝕜₂ (fun u ↦ σ (g (σ.symm u))) (σ x) := fun hd ↦ hg <| by
      simpa using
        (hasDerivAt_conj_ringEquiv σ.symm hσs_iso hσ_iso hd.hasDerivAt).differentiableAt
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hng, map_zero]

private lemma exists_analyticAt_firstOrderCauchy_of_ringEquiv {𝕜₁ 𝕜₂ : Type*}
    [RCLike 𝕜₁] [RCLike 𝕜₂] (σ : 𝕜₁ ≃+* 𝕜₂) (hσ : ∀ c, ‖σ c‖ = ‖c‖)
    (hexists : ∀ {F₂ : 𝕜₂ × 𝕜₂ × 𝕜₂ × 𝕜₂ → 𝕜₂} {t₂ : 𝕜₂ → 𝕜₂},
      AnalyticAt 𝕜₂ t₂ 0 → AnalyticAt 𝕜₂ F₂ (0, 0, t₂ 0, deriv t₂ 0) →
      ∃ p₂ : 𝕜₂ × 𝕜₂ → 𝕜₂, AnalyticAt 𝕜₂ p₂ (0, 0) ∧
        ((fun y ↦ p₂ (0, y)) =ᶠ[𝓝 0] t₂) ∧
        ∀ᶠ q in 𝓝 ((0 : 𝕜₂), (0 : 𝕜₂)),
          deriv (fun x ↦ p₂ (x, q.2)) q.1 =
            F₂ (q.1, q.2, p₂ q, deriv (fun y ↦ p₂ (q.1, y)) q.2))
    {F : 𝕜₁ × 𝕜₁ × 𝕜₁ × 𝕜₁ → 𝕜₁} {t : 𝕜₁ → 𝕜₁}
    (ht : AnalyticAt 𝕜₁ t 0) (hF : AnalyticAt 𝕜₁ F (0, 0, t 0, deriv t 0)) :
    ∃ p : 𝕜₁ × 𝕜₁ → 𝕜₁, AnalyticAt 𝕜₁ p (0, 0) ∧
      ((fun y ↦ p (0, y)) =ᶠ[𝓝 0] t) ∧
      ∀ᶠ q in 𝓝 ((0 : 𝕜₁), (0 : 𝕜₁)),
        deriv (fun x ↦ p (x, q.2)) q.1 = F (q.1, q.2, p q, deriv (fun y ↦ p (q.1, y)) q.2) := by
  have hσs (d : 𝕜₂) : ‖σ.symm d‖ = ‖d‖ := by simpa using (hσ (σ.symm d)).symm
  let e1 : 𝕜₂ ≃+ 𝕜₁ := σ.symm.toAddEquiv
  let e2 : (𝕜₁ × 𝕜₁) ≃+ (𝕜₂ × 𝕜₂) :=
    { toFun := fun q ↦ (σ q.1, σ q.2)
      invFun := fun q ↦ (σ.symm q.1, σ.symm q.2)
      left_inv := fun _ ↦ by ext <;> simp
      right_inv := fun _ ↦ by ext <;> simp
      map_add' := fun _ _ ↦ by ext <;> simp }
  let e4 : (𝕜₂ × 𝕜₂ × 𝕜₂ × 𝕜₂) ≃+ (𝕜₁ × 𝕜₁ × 𝕜₁ × 𝕜₁) :=
    { toFun := fun w ↦ (σ.symm w.1, σ.symm w.2.1, σ.symm w.2.2.1, σ.symm w.2.2.2)
      invFun := fun w ↦ (σ w.1, σ w.2.1, σ w.2.2.1, σ w.2.2.2)
      left_inv := fun _ ↦ by ext <;> simp
      right_inv := fun _ ↦ by ext <;> simp
      map_add' := fun _ _ ↦ by ext <;> simp }
  let t₂ : 𝕜₂ → 𝕜₂ := fun u ↦ σ (t (σ.symm u))
  have ht₂ : AnalyticAt 𝕜₂ t₂ 0 := by
    simpa [t₂, e1] using analyticAt_of_semilinearIsometry σ.symm hσs e1
      (fun c x ↦ by simp [e1, smul_eq_mul]) hσs (map_zero σ.symm) ht
  have ht₂0 : t₂ 0 = σ (t 0) := by simp [t₂]
  have hdt₂0 : deriv t₂ 0 = σ (deriv t 0) := by simpa [t₂] using deriv_conj_ringEquiv σ hσ t 0
  let F₂ : 𝕜₂ × 𝕜₂ × 𝕜₂ × 𝕜₂ → 𝕜₂ := fun w ↦ σ (F (e4 w))
  have hF₂ : AnalyticAt 𝕜₂ F₂ (0, 0, t₂ 0, deriv t₂ 0) := by
    simpa [F₂] using analyticAt_of_semilinearIsometry σ.symm hσs e4
      (fun c x ↦ by dsimp [e4]; ext <;> simp)
      (fun x ↦ by simp only [e4, AddEquiv.coe_mk, Equiv.coe_fn_mk, Prod.norm_def, hσs])
      (by dsimp [e4]; ext <;> simp [ht₂0, hdt₂0]) hF
  obtain ⟨p₂, hp₂_an, hp₂_init, hp₂_pde⟩ := hexists ht₂ hF₂
  let p : 𝕜₁ × 𝕜₁ → 𝕜₁ := fun q ↦ σ.symm (p₂ (e2 q))
  have hp_an : AnalyticAt 𝕜₁ p (0, 0) :=
    analyticAt_of_semilinearIsometry σ hσ e2
      (fun c x ↦ by dsimp [e2]; ext <;> simp)
      (fun x ↦ by simp only [e2, AddEquiv.coe_mk, Equiv.coe_fn_mk, Prod.norm_def, hσ])
      (by dsimp [e2]; ext <;> simp) hp₂_an
  have hσ_cont : Continuous σ := (AddMonoidHomClass.isometry_of_norm σ hσ).continuous
  have hp_init : (fun y ↦ p (0, y)) =ᶠ[𝓝 0] t := by
    filter_upwards [(by simpa using hσ_cont.tendsto 0 : Tendsto σ (𝓝 0) (𝓝 0)).eventually
      hp₂_init] with y hy
    dsimp [p, e2] at hy ⊢; rw [map_zero, hy]; simp [t₂]
  refine ⟨p, hp_an, hp_init, ?_⟩
  have he2_cont : Continuous e2 :=
    (hσ_cont.comp continuous_fst).prodMk (hσ_cont.comp continuous_snd)
  have he2_tend : Tendsto e2 (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    have h00 : e2 (0, 0) = (0, 0) := by dsimp [e2]; ext <;> simp
    exact h00 ▸ he2_cont.tendsto (0, 0)
  filter_upwards [he2_tend.eventually hp₂_pde] with q hq
  apply σ.injective
  have hdx : deriv (fun x ↦ p₂ (x, σ q.2)) (σ q.1) = σ (deriv (fun x ↦ p (x, q.2)) q.1) := by
    simpa [p, e2] using deriv_conj_ringEquiv σ hσ (fun x ↦ p (x, q.2)) q.1
  have hdy : deriv (fun y ↦ p₂ (σ q.1, y)) (σ q.2) = σ (deriv (fun y ↦ p (q.1, y)) q.2) := by
    simpa [p, e2] using deriv_conj_ringEquiv σ hσ (fun y ↦ p (q.1, y)) q.2
  rw [← hdx]; change deriv (fun x ↦ p₂ (x, (e2 q).2)) (e2 q).1 = _
  rw [hq]
  change σ (F (e4 (σ q.1, σ q.2, p₂ (σ q.1, σ q.2), deriv (fun y ↦ p₂ (σ q.1, y)) (σ q.2)))) = _
  rw [hdy]; simp [e4, p, e2]

private def cplxRingEquiv {𝕜 : Type*} [RCLike 𝕜] (hI : RCLike.im (RCLike.I : 𝕜) = 1) : 𝕜 ≃+* ℂ where
  toFun c := (RCLike.re c : ℂ) + (RCLike.im c : ℂ) * Complex.I
  invFun z := (z.re : 𝕜) + (z.im : 𝕜) * (RCLike.I : 𝕜)
  left_inv c := by dsimp; simp [RCLike.re_add_im]
  right_inv z := Complex.ext (by simp) (by simp [hI])
  map_mul' a b := by rw [RCLike.mul_re, RCLike.mul_im]; apply Complex.ext <;> simp
  map_add' a b := by simp only [map_add, Complex.ofReal_add]; ring

private lemma norm_cplxRingEquiv {𝕜 : Type*} [RCLike 𝕜] (hI : RCLike.im (RCLike.I : 𝕜) = 1)
    (c : 𝕜) : ‖cplxRingEquiv hI c‖ = ‖c‖ := by
  have hsq : ‖cplxRingEquiv hI c‖ ^ 2 = ‖c‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, RCLike.norm_sq_eq_def]; simp [cplxRingEquiv]
  nlinarith [norm_nonneg (cplxRingEquiv hI c), norm_nonneg c]

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **First-order nonlinear analytic Cauchy–Kovalevskaya existence theorem** over `[RCLike 𝕜]`:
if `t : 𝕜 → 𝕜` is analytic at `0` and `F : 𝕜 × 𝕜 × 𝕜 × 𝕜 → 𝕜` is analytic at
`(0, 0, t 0, deriv t 0)`, there exists `p : 𝕜 × 𝕜 → 𝕜` analytic at `(0, 0)` satisfying
`p(0, y) = t(y)` near `0` and `∂_x p(x, y) = F(x, y, p(x, y), ∂_y p(x, y))` near `(0, 0)`. -/
theorem exists_analyticAt_firstOrderCauchy {F : 𝕜 × 𝕜 × 𝕜 × 𝕜 → 𝕜} {t : 𝕜 → 𝕜}
    (ht : AnalyticAt 𝕜 t 0) (hF : AnalyticAt 𝕜 F (0, 0, t 0, deriv t 0)) :
    ∃ p : 𝕜 × 𝕜 → 𝕜, AnalyticAt 𝕜 p (0, 0) ∧
      ((fun y ↦ p (0, y)) =ᶠ[𝓝 0] t) ∧
      ∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
        deriv (fun x ↦ p (x, q.2)) q.1 = F (q.1, q.2, p q, deriv (fun y ↦ p (q.1, y)) q.2) := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
  · exact exists_analyticAt_firstOrderCauchy_of_ringEquiv
      (RCLike.realRingEquiv hI) (fun c ↦ (RCLike.realLinearIsometryEquiv hI).norm_map c)
      exists_analyticAt_firstOrderCauchy_real ht hF
  · exact exists_analyticAt_firstOrderCauchy_of_ringEquiv
      (cplxRingEquiv hI) (norm_cplxRingEquiv hI)
      exists_analyticAt_firstOrderCauchy_complex ht hF

/-- **First-order nonlinear analytic Cauchy–Kovalevskaya theorem** over `[RCLike 𝕜]`:
given `t : 𝕜 → 𝕜` analytic at `0` and `F : 𝕜 × 𝕜 × 𝕜 × 𝕜 → 𝕜` analytic at `(0, 0, t 0, deriv t 0)`,
there exists a locally unique analytic solution `p : 𝕜 × 𝕜 → 𝕜` at `(0, 0)` to the Cauchy problem
`∂_x p(x, y) = F(x, y, p(x, y), ∂_y p(x, y))` with initial datum `p(0, y) = t(y)` near `0`. -/
theorem exists_unique_analyticAt_firstOrderCauchy {F : 𝕜 × 𝕜 × 𝕜 × 𝕜 → 𝕜} {t : 𝕜 → 𝕜}
    (ht : AnalyticAt 𝕜 t 0) (hF : AnalyticAt 𝕜 F (0, 0, t 0, deriv t 0)) :
    ∃ p : 𝕜 × 𝕜 → 𝕜, AnalyticAt 𝕜 p (0, 0) ∧
      ((fun y ↦ p (0, y)) =ᶠ[𝓝 0] t) ∧
      (∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
        deriv (fun x ↦ p (x, q.2)) q.1 = F (q.1, q.2, p q, deriv (fun y ↦ p (q.1, y)) q.2)) ∧
      ∀ p' : 𝕜 × 𝕜 → 𝕜, AnalyticAt 𝕜 p' (0, 0) →
        ((fun y ↦ p' (0, y)) =ᶠ[𝓝 0] t) →
        (∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
          deriv (fun x ↦ p' (x, q.2)) q.1 = F (q.1, q.2, p' q, deriv (fun y ↦ p' (q.1, y)) q.2)) →
        p' =ᶠ[𝓝 ((0 : 𝕜), (0 : 𝕜))] p := by
  obtain ⟨p, hp_an, hp_init, hp_pde⟩ := exists_analyticAt_firstOrderCauchy ht hF
  exact ⟨p, hp_an, hp_init, hp_pde, fun p' hp'_an hp'_init hp'_pde ↦
    eventuallyEq_of_firstOrderCauchy hF hp'_an hp_an hp'_init hp_init hp'_pde hp_pde⟩

/-- **Symmetric second-axis first-order nonlinear analytic Cauchy–Kovalevskaya theorem** over
`[RCLike 𝕜]`: given `t : 𝕜 → 𝕜` analytic at `0` and `F : 𝕜 × 𝕜 × 𝕜 × 𝕜 → 𝕜` analytic at
`(0, 0, t 0, deriv t 0)`, there exists a locally unique analytic solution `p : 𝕜 × 𝕜 → 𝕜` at
`(0, 0)` solving `∂_y p(x, y) = F(x, y, p(x, y), ∂_x p(x, y))` near `(0, 0)` with initial datum
`p(x, 0) = t(x)` near `0`. -/
theorem exists_unique_analyticAt_firstOrderCauchy_snd {F : 𝕜 × 𝕜 × 𝕜 × 𝕜 → 𝕜} {t : 𝕜 → 𝕜}
    (ht : AnalyticAt 𝕜 t 0) (hF : AnalyticAt 𝕜 F (0, 0, t 0, deriv t 0)) :
    ∃ p : 𝕜 × 𝕜 → 𝕜, AnalyticAt 𝕜 p (0, 0) ∧
      ((fun x ↦ p (x, 0)) =ᶠ[𝓝 0] t) ∧
      (∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
        deriv (fun y ↦ p (q.1, y)) q.2 = F (q.1, q.2, p q, deriv (fun x ↦ p (x, q.2)) q.1)) ∧
      ∀ p' : 𝕜 × 𝕜 → 𝕜, AnalyticAt 𝕜 p' (0, 0) →
        ((fun x ↦ p' (x, 0)) =ᶠ[𝓝 0] t) →
        (∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
          deriv (fun y ↦ p' (q.1, y)) q.2 = F (q.1, q.2, p' q, deriv (fun x ↦ p' (x, q.2)) q.1)) →
        p' =ᶠ[𝓝 ((0 : 𝕜), (0 : 𝕜))] p := by
  let F_swap : 𝕜 × 𝕜 × 𝕜 × 𝕜 → 𝕜 := fun w ↦ F (w.2.1, w.1, w.2.2.1, w.2.2.2)
  have hF_swap : AnalyticAt 𝕜 F_swap (0, 0, t 0, deriv t 0) :=
    hF.comp_of_eq (analyticAt_linear_ex (by intros; rfl) (by intros; rfl) _) rfl
  obtain ⟨p₀, hp₀_an, hp₀_init, hp₀_pde, hp₀_uniq⟩ :=
    exists_unique_analyticAt_firstOrderCauchy ht hF_swap
  have hswap_an : AnalyticAt 𝕜 (Prod.swap : 𝕜 × 𝕜 → 𝕜 × 𝕜) (0, 0) :=
    analyticAt_linear_ex (by intros; rfl) (by intros; rfl) _
  have hswap_tend : Tendsto (Prod.swap : 𝕜 × 𝕜 → 𝕜 × 𝕜) (𝓝 (0, 0)) (𝓝 (0, 0)) :=
    continuous_swap.tendsto (0, 0)
  refine ⟨p₀ ∘ Prod.swap, hp₀_an.comp_of_eq hswap_an rfl, hp₀_init,
    hswap_tend.eventually hp₀_pde, fun p' hp'_an hp'_init hp'_pde ↦ ?_⟩
  exact (hswap_tend.eventually (hp₀_uniq (p' ∘ Prod.swap)
    (hp'_an.comp_of_eq hswap_an rfl) hp'_init
    (hswap_tend.eventually hp'_pde))).mono fun _ hq ↦ hq

/-- **Active nonlinear inviscid Burgers witness** over `[RCLike 𝕜]`: for `F(x, y, p, q) = p * q`
and `t(y) = y`, `exists_unique_analyticAt_firstOrderCauchy` produces an analytic solution `p` of
`∂_x p = p * ∂_y p`, `p(0, y) = y`, whose germ at `(0, 0)` equals `q ↦ q.2 / (1 - q.1)`. -/
theorem exists_analyticAt_burgers_witness :
    ∃ p : 𝕜 × 𝕜 → 𝕜, AnalyticAt 𝕜 p (0, 0) ∧
      ((fun y ↦ p (0, y)) =ᶠ[𝓝 0] id) ∧
      (∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
        deriv (fun x ↦ p (x, q.2)) q.1 = p q * deriv (fun y ↦ p (q.1, y)) q.2) ∧
      p =ᶠ[𝓝 ((0 : 𝕜), (0 : 𝕜))] fun q ↦ q.2 / (1 - q.1) := by
  let F : 𝕜 × 𝕜 × 𝕜 × 𝕜 → 𝕜 := fun w ↦ w.2.2.1 * w.2.2.2
  have hF : AnalyticAt 𝕜 F (0, 0, id 0, deriv id 0) :=
    (analyticAt_linear_ex (by intros; rfl) (by intros; rfl) _).mul
      (analyticAt_linear_ex (by intros; rfl) (by intros; rfl) _)
  obtain ⟨p, hp_an, hp_init, hp_pde, hp_uniq⟩ :=
    exists_unique_analyticAt_firstOrderCauchy (F := F) (t := id) analyticAt_id hF
  let p_exp : 𝕜 × 𝕜 → 𝕜 := fun q ↦ q.2 * (1 - q.1)⁻¹
  have hp_exp_an : AnalyticAt 𝕜 p_exp (0, 0) :=
    analyticAt_snd.mul ((analyticAt_const.sub analyticAt_fst).inv (by simp))
  have hp_exp_init : (fun y ↦ p_exp (0, y)) =ᶠ[𝓝 0] id := .of_forall fun y ↦ by simp [p_exp]
  have hne1 : ∀ᶠ q : 𝕜 × 𝕜 in 𝓝 (0, 0), 1 - q.1 ≠ 0 :=
    ((continuous_const.sub continuous_fst).continuousAt).eventually_ne (by simp)
  have hp_exp_pde : ∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
      deriv (fun x ↦ p_exp (x, q.2)) q.1 =
        F (q.1, q.2, p_exp q, deriv (fun y ↦ p_exp (q.1, y)) q.2) := by
    filter_upwards [hne1] with q hq
    have hdx : HasDerivAt (fun x ↦ q.2 * (1 - x)⁻¹) (q.2 * (1 / (1 - q.1) ^ 2)) q.1 := by
      have h1 : HasDerivAt (fun x : 𝕜 ↦ 1 - x) (0 - 1) q.1 :=
        (hasDerivAt_const q.1 (1 : 𝕜)).sub (hasDerivAt_id q.1)
      convert (h1.inv hq).const_mul q.2 using 1; ring
    have hdy : HasDerivAt (fun y ↦ y * (1 - q.1)⁻¹) (1 * (1 - q.1)⁻¹) q.2 :=
      (hasDerivAt_id q.2).mul_const (1 - q.1)⁻¹
    dsimp [p_exp, F]; rw [hdx.deriv, hdy.deriv]; field_simp [hq]
  have heq := (hp_uniq p_exp hp_exp_an hp_exp_init hp_exp_pde).symm
  exact ⟨p, hp_an, hp_init, hp_pde, heq.mono fun q hq ↦ by simpa [p_exp, div_eq_mul_inv] using hq⟩

end GeneralRCLike

end PDE
