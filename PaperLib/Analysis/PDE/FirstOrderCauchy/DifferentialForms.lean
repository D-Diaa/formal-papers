/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.FirstOrderCauchy.Existence
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Scalar Analytic ODEs, Planar Analytic Poincaré Lemma, and Integrating Factors

As corollaries of the first-order nonlinear analytic Cauchy–Kovalevskaya theorem over `[RCLike 𝕜]`,
this module establishes:
1. Local existence and germ uniqueness for non-autonomous scalar analytic ordinary differential
   equations `w'(z) = f(z, w(z))`, `w(z₀) = w₀`.
2. The local 2D analytic Poincaré lemma for closed differential `1`-forms on `𝕜 × 𝕜`.
3. Local analytic integrating factors and noncritical first integrals `df =ᶠ[𝓝 (0, 0)] u • ω` for
   analytic planar `1`-forms nonvanishing at `(0, 0)`.

## Main declarations

* `PDE.exists_unique_analyticAt_ode`: local existence and germ uniqueness for scalar
  non-autonomous analytic ODEs over `[RCLike 𝕜]`.
* `PDE.exists_analyticAt_potential_of_extDeriv_eq_zero`: local 2D analytic Poincaré lemma
  for closed differential `1`-forms on `𝕜 × 𝕜`.
* `PDE.exists_analyticAt_integratingFactor`: local analytic integrating factor and first
  integral for any analytic planar `1`-form with `ω (0, 0) ≠ 0`.
* `PDE.not_exists_potential_of_extDeriv_ne_zero_witness`: closedness sharpness witness
  exhibiting a non-closed analytic `1`-form admitting an integrating factor but no potential.
-/

@[expose] public section

open Filter Set Topology

namespace PDE

section Corollaries

private lemma analyticAt_linear_df {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}
    (hadd : ∀ x y, f (x + y) = f x + f y) (hsmul : ∀ (c : 𝕜) x, f (c • x) = c • f x) (x : E) :
    AnalyticAt 𝕜 f x :=
  (LinearMap.mk ⟨f, hadd⟩ hsmul).toContinuousLinearMap.analyticAt x

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma deriv_fst_eq_fderiv_df {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 × 𝕜 → E} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p) :
    deriv (fun x ↦ f (x, p.2)) p.1 = fderiv 𝕜 f p (1, 0) :=
  ((by simpa [Function.comp_def] using
    (hf.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).hasDerivAt :
    HasDerivAt (fun x ↦ f (x, p.2)) (fderiv 𝕜 f p (1, 0)) p.1)).deriv

private lemma deriv_snd_eq_fderiv_df {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 × 𝕜 → E} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p) :
    deriv (fun y ↦ f (p.1, y)) p.2 = fderiv 𝕜 f p (0, 1) :=
  ((by simpa [Function.comp_def] using
    (hf.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).hasDerivAt :
    HasDerivAt (fun y ↦ f (p.1, y)) (fderiv 𝕜 f p (0, 1)) p.2)).deriv

private lemma hasDerivAt_partial_fst_df {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 × 𝕜 → E} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p) :
    HasDerivAt (fun x ↦ f (x, p.2)) (deriv (fun x ↦ f (x, p.2)) p.1) p.1 := by
  rw [deriv_fst_eq_fderiv_df hf]
  simpa [Function.comp_def] using
    (hf.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).hasDerivAt

private lemma analyticAt_partial_fst_df {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] {f : 𝕜 × 𝕜 → E} {p : 𝕜 × 𝕜} (hf : AnalyticAt 𝕜 f p) :
    AnalyticAt 𝕜 (fun q : 𝕜 × 𝕜 ↦ deriv (fun x ↦ f (x, q.2)) q.1) p :=
  (((ContinuousLinearMap.apply 𝕜 E ((1 : 𝕜), (0 : 𝕜))).analyticAt _).comp hf.fderiv).congr
    (hf.eventually_analyticAt.mono fun _ hq ↦ (deriv_fst_eq_fderiv_df hq.differentiableAt).symm)

private lemma analyticAt_partial_snd_df {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] {f : 𝕜 × 𝕜 → E} {p : 𝕜 × 𝕜} (hf : AnalyticAt 𝕜 f p) :
    AnalyticAt 𝕜 (fun q : 𝕜 × 𝕜 ↦ deriv (fun y ↦ f (q.1, y)) q.2) p :=
  (((ContinuousLinearMap.apply 𝕜 E ((0 : 𝕜), (1 : 𝕜))).analyticAt _).comp hf.fderiv).congr
    (hf.eventually_analyticAt.mono fun _ hq ↦ (deriv_snd_eq_fderiv_df hq.differentiableAt).symm)

private lemma deriv_partial_snd_fst_eq_df {f : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜} (hf : AnalyticAt 𝕜 f p) :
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
        hf.eventually_analyticAt).mono fun _ hy ↦ deriv_fst_eq_fderiv_df hy.differentiableAt)
  have h2 : HasDerivAt (fun x ↦ deriv (fun y ↦ f (x, y)) p.2)
      (fderiv 𝕜 (fderiv 𝕜 f) p (1, 0) (0, 1)) p.1 :=
    ((by simpa [Function.comp_def] using
      (((ContinuousLinearMap.apply 𝕜 𝕜 ((0 : 𝕜), (1 : 𝕜))).hasFDerivAt.comp p
        hf.fderiv.differentiableAt.hasFDerivAt).comp p.1
          (hasFDerivAt_prodMk_left p.1 p.2)).hasDerivAt :
      HasDerivAt (fun x ↦ fderiv 𝕜 f (x, p.2) (0, 1)) _ p.1)).congr_of_eventuallyEq
      (((show ContinuousAt (fun x : 𝕜 ↦ (x, p.2)) p.1 by fun_prop).eventually
        hf.eventually_analyticAt).mono fun _ hx ↦ deriv_snd_eq_fderiv_df hx.differentiableAt)
  rw [h1.deriv, h2.deriv]
  exact ((hf.contDiffAt (n := ⊤)).isSymmSndFDerivAt le_top).eq (0, 1) (1, 0)

/-- **Local existence and germ uniqueness for non-autonomous scalar analytic ODEs** over
`[RCLike 𝕜]`: given `f : 𝕜 × 𝕜 → 𝕜` analytic at `(z₀, w₀)`, there exists a locally unique
analytic function `w : 𝕜 → 𝕜` at `z₀` solving `w z₀ = w₀` and `deriv w z = f (z, w z)` near `z₀`. -/
theorem exists_unique_analyticAt_ode {f : 𝕜 × 𝕜 → 𝕜} {z₀ w₀ : 𝕜}
    (hf : AnalyticAt 𝕜 f (z₀, w₀)) :
    ∃ w : 𝕜 → 𝕜, AnalyticAt 𝕜 w z₀ ∧ w z₀ = w₀ ∧
      (∀ᶠ z in 𝓝 z₀, deriv w z = f (z, w z)) ∧
      ∀ w' : 𝕜 → 𝕜, AnalyticAt 𝕜 w' z₀ → w' z₀ = w₀ →
        (∀ᶠ z in 𝓝 z₀, deriv w' z = f (z, w' z)) → w' =ᶠ[𝓝 z₀] w := by
  let F : 𝕜 × 𝕜 × 𝕜 × 𝕜 → 𝕜 := fun w ↦ f (z₀ + w.1, w.2.2.1)
  let t : 𝕜 → 𝕜 := fun _ ↦ w₀
  have hproj : AnalyticAt 𝕜 (fun w : 𝕜 × 𝕜 × 𝕜 × 𝕜 ↦ (z₀ + w.1, w.2.2.1)) (0, 0, t 0, deriv t 0) :=
    (analyticAt_const.add analyticAt_fst).prod
      (analyticAt_linear_df (by intros; rfl) (by intros; rfl) _)
  have hF : AnalyticAt 𝕜 F (0, 0, t 0, deriv t 0) := hf.comp_of_eq hproj (by simp [t])
  obtain ⟨p, hp_an, hp_init, hp_pde, hp_uniq⟩ :=
    exists_unique_analyticAt_firstOrderCauchy analyticAt_const hF
  let w : 𝕜 → 𝕜 := fun z ↦ p (z - z₀, 0)
  have hw_an : AnalyticAt 𝕜 w z₀ :=
    hp_an.comp_of_eq ((analyticAt_id.sub analyticAt_const).prod analyticAt_const) (by simp)
  have hw0 : w z₀ = w₀ := by simpa [w, t] using hp_init.self_of_nhds
  have hsub_tend : Tendsto (fun z : 𝕜 ↦ (z - z₀, (0 : 𝕜))) (𝓝 z₀) (𝓝 (0, 0)) := by
    have hc : Continuous (fun z : 𝕜 ↦ (z - z₀, (0 : 𝕜))) := by fun_prop
    simpa using hc.tendsto z₀
  have hw_ode : ∀ᶠ z in 𝓝 z₀, deriv w z = f (z, w z) := by
    filter_upwards [hsub_tend.eventually hp_pde, hsub_tend.eventually hp_an.eventually_analyticAt]
      with z hz hpan
    have hdw : HasDerivAt w (deriv (fun x ↦ p (x, 0)) (z - z₀)) z := by
      simpa [w, Function.comp_def] using
        (hasDerivAt_partial_fst_df hpan.differentiableAt).comp z ((hasDerivAt_id z).sub_const z₀)
    rw [hdw.deriv, hz]; simp [F, w]
  refine ⟨w, hw_an, hw0, hw_ode, fun w' hw'_an hw'0 hw'_ode ↦ ?_⟩
  let p' : 𝕜 × 𝕜 → 𝕜 := fun q ↦ w' (z₀ + q.1)
  have hp'_an : AnalyticAt 𝕜 p' (0, 0) :=
    hw'_an.comp_of_eq (analyticAt_const.add analyticAt_fst) (by simp)
  have hp'_init : (fun y ↦ p' (0, y)) =ᶠ[𝓝 0] t := .of_forall fun _ ↦ by simp [p', t, hw'0]
  have hadd_tend : Tendsto (fun q : 𝕜 × 𝕜 ↦ z₀ + q.1) (𝓝 (0, 0)) (𝓝 z₀) := by
    have hc : Continuous (fun q : 𝕜 × 𝕜 ↦ z₀ + q.1) := by fun_prop
    simpa using hc.tendsto (0, 0)
  have hp'_pde : ∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
      deriv (fun x ↦ p' (x, q.2)) q.1 = F (q.1, q.2, p' q, deriv (fun y ↦ p' (q.1, y)) q.2) := by
    filter_upwards [hadd_tend.eventually hw'_ode, hadd_tend.eventually hw'_an.eventually_analyticAt]
      with q hq hwan
    have hdp' : HasDerivAt (fun x ↦ p' (x, q.2)) (deriv w' (z₀ + q.1)) q.1 := by
      simpa [p', Function.comp_def] using
        hwan.differentiableAt.hasDerivAt.comp q.1 ((hasDerivAt_id q.1).const_add z₀)
    rw [hdp'.deriv, hq]
  filter_upwards [hsub_tend.eventually (hp_uniq p' hp'_an hp'_init hp'_pde)] with z hz
  simpa [p', w] using hz

private lemma oneForm_eval_eq (α : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) (v : Fin 1 → 𝕜 × 𝕜) :
    α v = (v 0).1 * α ![((1 : 𝕜), 0)] + (v 0).2 * α ![(0, (1 : 𝕜))] := by
  let L : (𝕜 × 𝕜) →L[𝕜] 𝕜 := (ContinuousAlternatingMap.ofSubsingleton 𝕜 (𝕜 × 𝕜) 𝕜 0).symm α
  have hα : ∀ w : Fin 1 → 𝕜 × 𝕜, α w = L (w 0) := fun w ↦
    (DFunLike.congr_fun
      ((ContinuousAlternatingMap.ofSubsingleton 𝕜 (𝕜 × 𝕜) 𝕜 0).apply_symm_apply α) w).symm
  have hv0 : v 0 = (v 0).1 • ((1 : 𝕜), 0) + (v 0).2 • (0, (1 : 𝕜)) := by ext <;> simp
  calc α v = L (v 0) := hα v
    _ = L ((v 0).1 • ((1 : 𝕜), 0) + (v 0).2 • (0, (1 : 𝕜))) := congrArg L hv0
    _ = (v 0).1 * L ((1 : 𝕜), 0) + (v 0).2 * L (0, (1 : 𝕜)) := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    _ = (v 0).1 * α ![((1 : 𝕜), 0)] + (v 0).2 * α ![(0, (1 : 𝕜))] := by
        rw [hα ![((1 : 𝕜), 0)], hα ![(0, (1 : 𝕜))]]; rfl

private lemma extDeriv_oneForm_apply_basis {ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜} {p : 𝕜 × 𝕜}
    (hω : DifferentiableAt 𝕜 ω p) :
    extDeriv ω p ![((1 : 𝕜), 0), (0, (1 : 𝕜))] =
      deriv (fun x ↦ ω (x, p.2) ![(0, (1 : 𝕜))]) p.1 -
        deriv (fun y ↦ ω (p.1, y) ![((1 : 𝕜), 0)]) p.2 := by
  rw [extDeriv_apply hω, Fin.sum_univ_two]
  have hrm0 : (0 : Fin 2).removeNth ![((1 : 𝕜), 0), (0, (1 : 𝕜))] = ![(0, (1 : 𝕜))] := by
    ext i : 1; fin_cases i; rfl
  have hrm1 : (1 : Fin 2).removeNth ![((1 : 𝕜), 0), (0, (1 : 𝕜))] = ![((1 : 𝕜), 0)] := by
    ext i : 1; fin_cases i; rfl
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, hrm0, hrm1]
  have hdY : DifferentiableAt 𝕜 (fun q ↦ ω q ![(0, (1 : 𝕜))]) p :=
    (ContinuousAlternatingMap.apply 𝕜 (𝕜 × 𝕜) 𝕜 ![(0, (1 : 𝕜))]).differentiableAt.comp p hω
  have hdX : DifferentiableAt 𝕜 (fun q ↦ ω q ![((1 : 𝕜), 0)]) p :=
    (ContinuousAlternatingMap.apply 𝕜 (𝕜 × 𝕜) 𝕜 ![((1 : 𝕜), 0)]).differentiableAt.comp p hω
  rw [← deriv_fst_eq_fderiv_df hdY, ← deriv_snd_eq_fderiv_df hdX, sub_eq_add_neg]

private lemma ofSubsingleton_fderiv_eq_of_partials {g : 𝕜 × 𝕜 → 𝕜}
    {α : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜} {p : 𝕜 × 𝕜} (hg : DifferentiableAt 𝕜 g p)
    (hx : deriv (fun x ↦ g (x, p.2)) p.1 = α ![((1 : 𝕜), 0)])
    (hy : deriv (fun y ↦ g (p.1, y)) p.2 = α ![(0, (1 : 𝕜))]) :
    ContinuousAlternatingMap.ofSubsingleton 𝕜 (𝕜 × 𝕜) 𝕜 0 (fderiv 𝕜 g p) = α := by
  ext v; change fderiv 𝕜 g p (v 0) = α v
  rw [show v 0 = (v 0).1 • ((1 : 𝕜), 0) + (v 0).2 • (0, (1 : 𝕜)) by ext <;> simp,
    map_add, map_smul, map_smul, ← deriv_fst_eq_fderiv_df hg, ← deriv_snd_eq_fderiv_df hg,
    hx, hy, smul_eq_mul, smul_eq_mul, oneForm_eval_eq α v]

/-- **Local 2D analytic Poincaré lemma** over `[RCLike 𝕜]`: every closed analytic differential
`1`-form `ω` near `(0, 0) ∈ 𝕜 × 𝕜` is locally exact, admitting an analytic potential
`g : 𝕜 × 𝕜 → 𝕜` at `(0, 0)` with `g (0, 0) = 0` and `dg =ᶠ[𝓝 (0, 0)] ω`. -/
theorem exists_analyticAt_potential_of_extDeriv_eq_zero
    {ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜}
    (hω : AnalyticAt 𝕜 ω (0, 0))
    (hclosed : extDeriv ω =ᶠ[𝓝 ((0 : 𝕜), (0 : 𝕜))] 0) :
    ∃ g : 𝕜 × 𝕜 → 𝕜, AnalyticAt 𝕜 g (0, 0) ∧ g (0, 0) = 0 ∧
      (fun p ↦ ContinuousAlternatingMap.ofSubsingleton 𝕜 (𝕜 × 𝕜) 𝕜 0 (fderiv 𝕜 g p)) =ᶠ[𝓝 (0, 0)]
        ω := by
  let A : 𝕜 × 𝕜 → 𝕜 := (ContinuousAlternatingMap.apply 𝕜 (𝕜 × 𝕜) 𝕜 ![((1 : 𝕜), 0)]) ∘ ω
  let B : 𝕜 × 𝕜 → 𝕜 := (ContinuousAlternatingMap.apply 𝕜 (𝕜 × 𝕜) 𝕜 ![(0, (1 : 𝕜))]) ∘ ω
  have hA : AnalyticAt 𝕜 A (0, 0) :=
    ((ContinuousAlternatingMap.apply 𝕜 (𝕜 × 𝕜) 𝕜 ![((1 : 𝕜), 0)]).analyticAt _).comp hω
  have hB : AnalyticAt 𝕜 B (0, 0) :=
    ((ContinuousAlternatingMap.apply 𝕜 (𝕜 × 𝕜) 𝕜 ![(0, (1 : 𝕜))]).analyticAt _).comp hω
  obtain ⟨b, hb_an, hb0, hb_deriv, -⟩ :=
    exists_unique_analyticAt_ode (f := fun zw : 𝕜 × 𝕜 ↦ B (0, zw.1)) (z₀ := 0) (w₀ := 0)
      (hB.comp_of_eq (analyticAt_const.prod analyticAt_fst) rfl)
  obtain ⟨g, hg_an, hg_init, hg_pde⟩ := exists_analyticAt_firstOrderCauchy
    (F := fun w ↦ A (w.1, w.2.1)) hb_an
    (hA.comp_of_eq (analyticAt_linear_df (by intros; rfl) (by intros; rfl) _) rfl)
  have hg0 : g (0, 0) = 0 := hg_init.self_of_nhds.trans hb0
  let δ : 𝕜 × 𝕜 → 𝕜 := fun p ↦ deriv (fun y ↦ g (p.1, y)) p.2 - B p
  have hδ_an : AnalyticAt 𝕜 δ (0, 0) := (analyticAt_partial_snd_df hg_an).sub hB
  have hδ_init : (fun y ↦ δ (0, y)) =ᶠ[𝓝 0] 0 := by
    filter_upwards [hg_init.deriv, hb_deriv] with y hgy hby; dsimp [δ]; rw [hgy, hby, sub_self]
  have hδ_pde : ∀ᶠ p in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
      deriv (fun x ↦ δ (x, p.2)) p.1 = 0 * δ p + 0 * deriv (fun y ↦ δ (p.1, y)) p.2 := by
    obtain ⟨U, hU_sub, hU_open, h0U⟩ := _root_.eventually_nhds_iff.mp
      (hg_pde.and (hclosed.and (hg_an.eventually_analyticAt.and
        ((analyticAt_partial_snd_df hg_an).eventually_analyticAt.and
          (hA.eventually_analyticAt.and (hB.eventually_analyticAt.and
            hω.eventually_analyticAt))))))
    filter_upwards [hU_open.mem_nhds h0U] with p hp
    rcases hU_sub p hp with ⟨_, hcl_p, hgp_an, hgy_an, _, hBp_an, hωp_an⟩
    have hdδ_x : deriv (fun x ↦ δ (x, p.2)) p.1 =
        deriv (fun x ↦ deriv (fun y ↦ g (x, y)) p.2) p.1 - deriv (fun x ↦ B (x, p.2)) p.1 :=
      ((hasDerivAt_partial_fst_df hgy_an.differentiableAt).sub
        (hasDerivAt_partial_fst_df hBp_an.differentiableAt)).deriv
    have hy_mem : {y : 𝕜 | (p.1, y) ∈ U} ∈ 𝓝 p.2 :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hU_open.mem_nhds hp)
    have hgx_eq_A : (fun y ↦ deriv (fun x ↦ g (x, y)) p.1) =ᶠ[𝓝 p.2] fun y ↦ A (p.1, y) :=
      Filter.eventually_of_mem hy_mem fun y hy ↦ (hU_sub (p.1, y) hy).1
    have hcl_eq : deriv (fun x ↦ B (x, p.2)) p.1 - deriv (fun y ↦ A (p.1, y)) p.2 = 0 := by
      have hb_eval := extDeriv_oneForm_apply_basis hωp_an.differentiableAt
      rw [hcl_p] at hb_eval; simpa [A, B] using hb_eval.symm
    rw [hdδ_x, (deriv_partial_snd_fst_eq_df hgp_an).symm, hgx_eq_A.deriv_eq]
    linear_combination -hcl_eq
  have hδ_zero := eventuallyEq_zero_of_linear_firstOrder hδ_an analyticAt_const analyticAt_const
    hδ_init hδ_pde
  refine ⟨g, hg_an, hg0, ?_⟩
  filter_upwards [hg_an.eventually_analyticAt, hg_pde, hδ_zero] with p hgp hgx hδp
  exact ofSubsingleton_fderiv_eq_of_partials hgp.differentiableAt hgx (sub_eq_zero.mp hδp)

/-- **Local analytic integrating factor and first integral** over `[RCLike 𝕜]`: every analytic
planar `1`-form `ω` at `(0, 0)` with `ω (0, 0) ≠ 0` admits analytic functions `f, u : 𝕜 × 𝕜 → 𝕜`
at `(0, 0)` with `f (0, 0) = 0`, `fderiv 𝕜 f (0, 0) ≠ 0`, `u (0, 0) ≠ 0`, and
`df =ᶠ[𝓝 (0, 0)] u • ω`. -/
theorem exists_analyticAt_integratingFactor
    {ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜}
    (hω : AnalyticAt 𝕜 ω (0, 0)) (hω0 : ω (0, 0) ≠ 0) :
    ∃ f u : 𝕜 × 𝕜 → 𝕜, AnalyticAt 𝕜 f (0, 0) ∧ AnalyticAt 𝕜 u (0, 0) ∧
      f (0, 0) = 0 ∧ fderiv 𝕜 f (0, 0) ≠ 0 ∧ u (0, 0) ≠ 0 ∧
      (fun p ↦ ContinuousAlternatingMap.ofSubsingleton 𝕜 (𝕜 × 𝕜) 𝕜 0 (fderiv 𝕜 f p)) =ᶠ[𝓝 (0, 0)]
        fun p ↦ u p • ω p := by
  let A : 𝕜 × 𝕜 → 𝕜 := (ContinuousAlternatingMap.apply 𝕜 (𝕜 × 𝕜) 𝕜 ![((1 : 𝕜), 0)]) ∘ ω
  let B : 𝕜 × 𝕜 → 𝕜 := (ContinuousAlternatingMap.apply 𝕜 (𝕜 × 𝕜) 𝕜 ![(0, (1 : 𝕜))]) ∘ ω
  have hA : AnalyticAt 𝕜 A (0, 0) :=
    ((ContinuousAlternatingMap.apply 𝕜 (𝕜 × 𝕜) 𝕜 ![((1 : 𝕜), 0)]).analyticAt _).comp hω
  have hB : AnalyticAt 𝕜 B (0, 0) :=
    ((ContinuousAlternatingMap.apply 𝕜 (𝕜 × 𝕜) 𝕜 ![(0, (1 : 𝕜))]).analyticAt _).comp hω
  have hp12 : AnalyticAt 𝕜 (fun w : 𝕜 × 𝕜 × 𝕜 × 𝕜 ↦ (w.1, w.2.1)) (0, 0, id 0, deriv id 0) :=
    analyticAt_linear_df (by intros; rfl) (by intros; rfl) _
  have hp4 : AnalyticAt 𝕜 (fun w : 𝕜 × 𝕜 × 𝕜 × 𝕜 ↦ w.2.2.2) (0, 0, id 0, deriv id 0) :=
    analyticAt_linear_df (by intros; rfl) (by intros; rfl) _
  by_cases hB0 : B (0, 0) ≠ 0
  · have hAB : AnalyticAt 𝕜 (fun p ↦ A p * (B p)⁻¹) (0, 0) := hA.mul (hB.inv hB0)
    obtain ⟨f, hf_an, hf_init, hf_pde⟩ := exists_analyticAt_firstOrderCauchy
      (F := fun w ↦ (A (w.1, w.2.1) * (B (w.1, w.2.1))⁻¹) * w.2.2.2) (t := id) analyticAt_id
      ((hAB.comp_of_eq hp12 rfl).mul hp4)
    let u : 𝕜 × 𝕜 → 𝕜 := fun p ↦ deriv (fun y ↦ f (p.1, y)) p.2 * (B p)⁻¹
    have hu_an : AnalyticAt 𝕜 u (0, 0) := (analyticAt_partial_snd_df hf_an).mul (hB.inv hB0)
    have hfy0 : deriv (fun y ↦ f (0, y)) 0 = 1 := by simpa using hf_init.deriv_eq
    have hdf0 : fderiv 𝕜 f (0, 0) ≠ 0 := fun h0 ↦ one_ne_zero (α := 𝕜) <| by
      rw [← hfy0, deriv_snd_eq_fderiv_df hf_an.differentiableAt, h0]; simp
    refine ⟨f, u, hf_an, hu_an, hf_init.self_of_nhds, hdf0, by simp [u, hfy0, hB0], ?_⟩
    filter_upwards [hf_an.eventually_analyticAt, hf_pde, hB.continuousAt.eventually_ne hB0]
      with p hfp hfp_pde hBp
    refine ofSubsingleton_fderiv_eq_of_partials hfp.differentiableAt ?_ ?_
    · change deriv (fun x ↦ f (x, p.2)) p.1 = u p * A p; rw [hfp_pde]; dsimp [u]; ring
    · change deriv (fun y ↦ f (p.1, y)) p.2 = u p * B p
      dsimp [u]; rw [mul_assoc, inv_mul_cancel₀ hBp, mul_one]
  · push Not at hB0
    have hA0 : A (0, 0) ≠ 0 := fun hA0 ↦ hω0 <| by
      ext v; rw [oneForm_eval_eq, show ω (0, 0) ![((1 : 𝕜), 0)] = A (0, 0) from rfl,
        show ω (0, 0) ![(0, (1 : 𝕜))] = B (0, 0) from rfl, hA0, hB0]; simp
    have hBA : AnalyticAt 𝕜 (fun p ↦ B p * (A p)⁻¹) (0, 0) := hB.mul (hA.inv hA0)
    obtain ⟨f, hf_an, hf_init, hf_pde, -⟩ := exists_unique_analyticAt_firstOrderCauchy_snd
      (F := fun w ↦ (B (w.1, w.2.1) * (A (w.1, w.2.1))⁻¹) * w.2.2.2) (t := id) analyticAt_id
      ((hBA.comp_of_eq hp12 rfl).mul hp4)
    let u : 𝕜 × 𝕜 → 𝕜 := fun p ↦ deriv (fun x ↦ f (x, p.2)) p.1 * (A p)⁻¹
    have hu_an : AnalyticAt 𝕜 u (0, 0) := (analyticAt_partial_fst_df hf_an).mul (hA.inv hA0)
    have hfx0 : deriv (fun x ↦ f (x, 0)) 0 = 1 := by simpa using hf_init.deriv_eq
    have hdf0 : fderiv 𝕜 f (0, 0) ≠ 0 := fun h0 ↦ one_ne_zero (α := 𝕜) <| by
      rw [← hfx0, deriv_fst_eq_fderiv_df hf_an.differentiableAt, h0]; simp
    refine ⟨f, u, hf_an, hu_an, hf_init.self_of_nhds, hdf0, by simp [u, hfx0, hA0], ?_⟩
    filter_upwards [hf_an.eventually_analyticAt, hf_pde, hA.continuousAt.eventually_ne hA0]
      with p hfp hfp_pde hAp
    refine ofSubsingleton_fderiv_eq_of_partials hfp.differentiableAt ?_ ?_
    · change deriv (fun x ↦ f (x, p.2)) p.1 = u p * A p
      dsimp [u]; rw [mul_assoc, inv_mul_cancel₀ hAp, mul_one]
    · change deriv (fun y ↦ f (p.1, y)) p.2 = u p * B p; rw [hfp_pde]; dsimp [u]; ring

/-- **Closedness sharpness witness for planar `1`-forms** over `[RCLike 𝕜]`: the analytic
nonvanishing `1`-form `ω(x, y) = (1 + x) dy` satisfies `extDeriv ω (0, 0) ≠ 0`, so it admits no
local analytic potential `dg =ᶠ[𝓝 (0, 0)] ω`, while `exists_analyticAt_integratingFactor` still
produces a local analytic integrating factor and noncritical first integral. -/
theorem not_exists_potential_of_extDeriv_ne_zero_witness :
    let ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜 := fun p ↦
      (1 + p.1) • ContinuousAlternatingMap.ofSubsingleton 𝕜 (𝕜 × 𝕜) 𝕜 0 (.snd 𝕜 𝕜 𝕜)
    AnalyticAt 𝕜 ω (0, 0) ∧ ω (0, 0) ≠ 0 ∧ extDeriv ω (0, 0) ≠ 0 ∧
      (∃ f u : 𝕜 × 𝕜 → 𝕜, AnalyticAt 𝕜 f (0, 0) ∧ AnalyticAt 𝕜 u (0, 0) ∧
        f (0, 0) = 0 ∧ fderiv 𝕜 f (0, 0) ≠ 0 ∧ u (0, 0) ≠ 0 ∧
        (fun p ↦ ContinuousAlternatingMap.ofSubsingleton 𝕜 (𝕜 × 𝕜) 𝕜 0 (fderiv 𝕜 f p)) =ᶠ[𝓝 (0, 0)]
          fun p ↦ u p • ω p) ∧
      ¬ ∃ g : 𝕜 × 𝕜 → 𝕜, AnalyticAt 𝕜 g (0, 0) ∧
        (fun p ↦ ContinuousAlternatingMap.ofSubsingleton 𝕜 (𝕜 × 𝕜) 𝕜 0 (fderiv 𝕜 g p)) =ᶠ[𝓝 (0, 0)]
          ω := by
  intro ω
  have hω_an : AnalyticAt 𝕜 ω (0, 0) :=
    (analyticAt_const.add analyticAt_fst).smul analyticAt_const
  have hω0 : ω (0, 0) ≠ 0 := fun h0 ↦ one_ne_zero (α := 𝕜) <| by
    simpa [ω] using DFunLike.congr_fun h0 ![(0, (1 : 𝕜))]
  have hdω0_val : extDeriv ω (0, 0) ![((1 : 𝕜), 0), (0, (1 : 𝕜))] = 1 := by
    rw [extDeriv_oneForm_apply_basis hω_an.differentiableAt]
    have h1 : deriv (fun x : 𝕜 ↦ 1 + x) 0 = 1 :=
      ((hasDerivAt_const (0 : 𝕜) (1 : 𝕜)).add (hasDerivAt_id 0)).deriv.trans (zero_add 1)
    simp [ω, h1]
  have hdω0 : extDeriv ω (0, 0) ≠ 0 := fun h0 ↦ one_ne_zero (α := 𝕜) <| by
    rw [← hdω0_val, h0]; rfl
  refine ⟨hω_an, hω0, hdω0, exists_analyticAt_integratingFactor hω_an hω0, ?_⟩
  rintro ⟨g, hg_an, heq⟩
  let g₀ : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 0]→L[𝕜] 𝕜 := fun p ↦
    ContinuousAlternatingMap.constOfIsEmpty 𝕜 (𝕜 × 𝕜) (Fin 0) (g p)
  have hg₀_an : AnalyticAt 𝕜 g₀ (0, 0) :=
    ((ContinuousAlternatingMap.constOfIsEmptyLIE 𝕜 (𝕜 × 𝕜) 𝕜 (Fin 0)).toContinuousLinearEquiv
      |>.analyticAt _).comp hg_an
  have hdg₀ : extDeriv g₀ = fun p ↦
      ContinuousAlternatingMap.ofSubsingleton 𝕜 (𝕜 × 𝕜) 𝕜 (0 : Fin 1) (fderiv 𝕜 g p) :=
    funext fun p ↦ extDeriv_constOfIsEmpty (𝕜 := 𝕜) g p
  have hdd : extDeriv ω (0, 0) = 0 := by
    rw [← heq.extDeriv_eq, ← hdg₀]
    exact extDeriv_extDeriv_apply (hg₀_an.contDiffAt (n := ⊤)) le_top
  exact hdω0 hdd

end Corollaries

end PDE
