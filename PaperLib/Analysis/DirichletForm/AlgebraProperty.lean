/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DirichletForm.Semigroup

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Resolvent Approximation and Algebra Property of Dirichlet Forms

Resolvent-approximating bilinear forms $\mathcal{E}^{(\beta)}(u, v) =
\beta \langle u - \beta R_\beta u, v \rangle_{L^2(\mu)}$ (`[FOT11, Lem 1.3.4]`), the
Kadison–Schwarz inequality for sub-Markovian resolvents, and the Fukushima–Oshima–Takeda
algebra property and Leibniz square-root inequality on $D(Q) \cap L^\infty(\mu)$
(`[FOT11, Thm 1.4.2]`).

## Main declarations

* `Analysis.DirichletForm.approxForm`, `Analysis.DirichletForm.approxForm_def`,
  `Analysis.DirichletForm.approxForm_apply`, `Analysis.DirichletForm.approxForm_symm`,
  `Analysis.DirichletForm.approxForm_nonneg`, `Analysis.DirichletForm.approxForm_mono`,
  `Analysis.DirichletForm.approxForm_le_form`,
  `Analysis.DirichletForm.tendsto_smul_resolvent_atTop`,
  `Analysis.DirichletForm.tendsto_approxForm_self`, `Analysis.DirichletForm.tendsto_approxForm`,
  `Analysis.DirichletForm.mem_domain_iff_bddAbove_approxForm`,
  `Analysis.DirichletForm.form_eq_iSup_approxForm`: resolvent approximation of Dirichlet forms
  (`[FOT11, Lem 1.3.4]`).
* `Analysis.mulLpOfMemLpTop`, `Analysis.mulLpOfMemLpTop_def`, `Analysis.mulLpOfMemLpTop_coeFn`,
  `Analysis.DirichletForm.kadison_schwarz_smul_resolvent`,
  `Analysis.DirichletForm.mul_mem_of_memLp_top`, `Analysis.DirichletForm.sqrt_form_mul_le`,
  `Analysis.DirichletForm.sq_mem_of_memLp_top`: Kadison–Schwarz inequality for sub-Markovian
  resolvents and the algebra property of $D(Q) \cap L^\infty(\mu)$ (`[FOT11, Thm 1.4.2]`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Analysis

/-! ### 1. Resolvent Approximation of Dirichlet Forms (`[FOT11, Lem 1.3.4]`) -/

namespace DirichletForm

section ResolventApproximation

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The resolvent-approximating bilinear form
$\mathcal{E}^{(\beta)}(u, v) = \beta \langle u - \beta R_\beta u, v \rangle_{L^2(\mu)}$
for $\beta > 0$. -/
@[expose] def approxForm (Q : DirichletForm μ) {β : ℝ} (hβ : 0 < β) (u v : Lp ℝ 2 μ) : ℝ :=
  β * inner ℝ (u - β • Q.resolvent hβ u) v

lemma approxForm_def (Q : DirichletForm μ) {β : ℝ} (hβ : 0 < β) (u v : Lp ℝ 2 μ) :
    Q.approxForm hβ u v = β * inner ℝ (u - β • Q.resolvent hβ u) v := rfl

@[simp, grind =]
lemma approxForm_apply (Q : DirichletForm μ) {β : ℝ} (hβ : 0 < β) (u v : Lp ℝ 2 μ) :
    Q.approxForm hβ u v = β * inner ℝ (u - β • Q.resolvent hβ u) v := rfl

/-- Symmetry of the approximating bilinear form `Q.approxForm hβ`. -/
theorem approxForm_symm (Q : DirichletForm μ) {β : ℝ} (hβ : 0 < β) (u v : Lp ℝ 2 μ) :
    Q.approxForm hβ u v = Q.approxForm hβ v u := by
  simp only [approxForm_apply, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
    Q.inner_resolvent_comm hβ u v, real_inner_comm v u, real_inner_comm (Q.resolvent hβ v) u]

/-- Nonnegativity of `Q.approxForm hβ u u` for all `u : Lp ℝ 2 μ`. -/
theorem approxForm_nonneg (Q : DirichletForm μ) {β : ℝ} (hβ : 0 < β) (u : Lp ℝ 2 μ) :
    0 ≤ Q.approxForm hβ u u := by
  rw [approxForm_apply]
  refine mul_nonneg hβ.le ?_
  have h1 : inner ℝ (β • Q.resolvent hβ u) u ≤ ‖β • Q.resolvent hβ u‖ * ‖u‖ :=
    real_inner_le_norm _ _
  have h2 : ‖β • Q.resolvent hβ u‖ ≤ ‖u‖ :=
    ((β • Q.resolvent hβ).le_opNorm u).trans
      ((mul_le_mul_of_nonneg_right (Q.norm_smul_resolvent_le hβ) (norm_nonneg u)).trans_eq
        (one_mul _))
  have h3 : inner ℝ (β • Q.resolvent hβ u) u ≤ inner ℝ u u := by
    rw [real_inner_self_eq_norm_sq, sq]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg u))
  rw [inner_sub_left]
  linarith

private lemma inner_resolvent_self_nonneg (Q : DirichletForm μ) {β : ℝ} (hβ : 0 < β)
    (u : Lp ℝ 2 μ) : 0 ≤ inner ℝ u (Q.resolvent hβ u) := by
  let w : Q.domain := ⟨Q.resolvent hβ u, Q.resolvent_mem_domain hβ u⟩
  have hv := Q.form_resolvent_add_smul_inner hβ u w
  dsimp only [w] at hv
  have h1 : 0 ≤ Q.form w w + β * inner ℝ (Q.resolvent hβ u) (Q.resolvent hβ u) :=
    add_nonneg (Q.nonneg w) (mul_nonneg hβ.le real_inner_self_nonneg)
  linarith

/-- Monotonicity of `β ↦ Q.approxForm hβ u u` on `(0, ∞)`. -/
theorem approxForm_mono (Q : DirichletForm μ) {β γ : ℝ} (hβ : 0 < β) (hβγ : β ≤ γ)
    (u : Lp ℝ 2 μ) (hγ : 0 < γ := hβ.trans_le hβγ) :
    Q.approxForm hβ u u ≤ Q.approxForm hγ u u := by
  set fβ : Lp ℝ 2 μ := u - β • Q.resolvent hβ u
  set fγ : Lp ℝ 2 μ := u - γ • Q.resolvent hγ u
  have hres := DFunLike.congr_fun (Q.resolvent_sub_resolvent hβ hγ) u
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply] at hres
  have hRfγ : Q.resolvent hβ fγ = Q.resolvent hγ u - β • Q.resolvent hβ (Q.resolvent hγ u) := by
    dsimp only [fγ]
    rw [map_sub, map_smul]
    calc Q.resolvent hβ u - γ • Q.resolvent hβ (Q.resolvent hγ u)
        = (Q.resolvent hβ u - Q.resolvent hγ u) + Q.resolvent hγ u -
            γ • Q.resolvent hβ (Q.resolvent hγ u) := by abel
      _ = (γ - β) • Q.resolvent hβ (Q.resolvent hγ u) + Q.resolvent hγ u -
            γ • Q.resolvent hβ (Q.resolvent hγ u) := by rw [hres]
      _ = Q.resolvent hγ u - β • Q.resolvent hβ (Q.resolvent hγ u) := by module
  have hf_diff : fβ - fγ = (γ - β) • Q.resolvent hβ fγ := by
    dsimp only [fβ, fγ]
    rw [hRfγ]
    calc (u - β • Q.resolvent hβ u) - (u - γ • Q.resolvent hγ u)
        = γ • Q.resolvent hγ u - β • (Q.resolvent hβ u - Q.resolvent hγ u) -
            β • Q.resolvent hγ u := by module
      _ = γ • Q.resolvent hγ u - β • ((γ - β) • Q.resolvent hβ (Q.resolvent hγ u)) -
            β • Q.resolvent hγ u := by rw [hres]
      _ = (γ - β) • (Q.resolvent hγ u - β • Q.resolvent hβ (Q.resolvent hγ u)) := by module
  have hdiff : Q.approxForm hγ u u - Q.approxForm hβ u u =
      (γ - β) * inner ℝ fγ fγ + (γ - β) ^ 2 * inner ℝ fγ (Q.resolvent hβ fγ) := by
    have hcomm : inner ℝ (Q.resolvent hβ fγ) u = inner ℝ fγ (Q.resolvent hβ u) :=
      Q.inner_resolvent_comm hβ fγ u
    have hfβ_eq : fβ = fγ + (γ - β) • Q.resolvent hβ fγ := by
      rw [← hf_diff]; abel
    calc Q.approxForm hγ u u - Q.approxForm hβ u u
        = γ * inner ℝ fγ u - β * inner ℝ fβ u := rfl
      _ = (γ - β) * inner ℝ fγ u - β * inner ℝ (fβ - fγ) u := by
            rw [inner_sub_left fβ fγ u]; ring
      _ = (γ - β) * inner ℝ fγ u - β * ((γ - β) * inner ℝ (Q.resolvent hβ fγ) u) := by
            rw [hf_diff, inner_smul_left, starRingEnd_apply, star_trivial]
      _ = (γ - β) * inner ℝ fγ (u - β • Q.resolvent hβ u) := by
            rw [hcomm, inner_sub_right, inner_smul_right]; ring
      _ = (γ - β) * inner ℝ fγ (fγ + (γ - β) • Q.resolvent hβ fγ) := by
            change (γ - β) * inner ℝ fγ fβ = _; rw [hfβ_eq]
      _ = (γ - β) * inner ℝ fγ fγ + (γ - β) ^ 2 * inner ℝ fγ (Q.resolvent hβ fγ) := by
            rw [inner_add_right, inner_smul_right]; ring
  have hgb : 0 ≤ γ - β := sub_nonneg.mpr hβγ
  have hnn : 0 ≤ inner ℝ fγ fγ := real_inner_self_nonneg
  linarith [mul_nonneg hgb hnn,
    mul_nonneg (sq_nonneg (γ - β)) (Q.inner_resolvent_self_nonneg hβ fγ)]

/-- Exact energy defect identity on `Q.domain`:
`Q.form u u - Q.approxForm hβ u.1 u.1 = Q.form (u - β • R_β u) (u - β • R_β u) + β ‖u - β R_β u‖²`.
-/
private lemma form_sub_approxForm (Q : DirichletForm μ) {β : ℝ} (hβ : 0 < β) (u : Q.domain) :
    Q.form u u - Q.approxForm hβ u.1 u.1 =
      Q.form (u - β • ⟨Q.resolvent hβ u.1, Q.resolvent_mem_domain hβ u.1⟩)
          (u - β • ⟨Q.resolvent hβ u.1, Q.resolvent_mem_domain hβ u.1⟩) +
        β * ‖(u : Lp ℝ 2 μ) - β • Q.resolvent hβ u.1‖ ^ 2 := by
  let w : Q.domain := ⟨Q.resolvent hβ u.1, Q.resolvent_mem_domain hβ u.1⟩
  have hvar (v : Q.domain) :
      Q.form (β • w) v = β * inner ℝ (u.1 - β • Q.resolvent hβ u.1) v.1 := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, inner_sub_left, inner_smul_left,
      starRingEnd_apply, star_trivial]
    have h1 := Q.form_resolvent_add_smul_inner hβ u.1 v
    change Q.form w v + β * inner ℝ (Q.resolvent hβ u.1) v.1 = inner ℝ u.1 v.1 at h1
    linear_combination β * h1
  have hwu : Q.form (β • w) u = Q.approxForm hβ u.1 u.1 := hvar u
  have hww : Q.form (β • w) (β • w) =
      β * inner ℝ (u.1 - β • Q.resolvent hβ u.1) (β • Q.resolvent hβ u.1) := hvar (β • w)
  have hexp : Q.form (u - β • w) (u - β • w) =
      Q.form u u - 2 * Q.form (β • w) u + Q.form (β • w) (β • w) := by
    simp only [map_sub, LinearMap.sub_apply, Q.symm u (β • w)]; ring
  have hnorm : ‖(u : Lp ℝ 2 μ) - β • Q.resolvent hβ u.1‖ ^ 2 =
      inner ℝ (u.1 - β • Q.resolvent hβ u.1) (u.1 - β • Q.resolvent hβ u.1) :=
    (real_inner_self_eq_norm_sq _).symm
  have hin : inner ℝ (u.1 - β • Q.resolvent hβ u.1) (u.1 - β • Q.resolvent hβ u.1) =
      inner ℝ (u.1 - β • Q.resolvent hβ u.1) u.1 -
        inner ℝ (u.1 - β • Q.resolvent hβ u.1) (β • Q.resolvent hβ u.1) :=
    inner_sub_right _ _ _
  rw [hexp, hwu, hww, hnorm, hin]
  change _ = _ + β * (inner ℝ (u.1 - β • Q.resolvent hβ u.1) u.1 -
    inner ℝ (u.1 - β • Q.resolvent hβ u.1) (β • Q.resolvent hβ u.1))
  dsimp only [approxForm]
  ring

/-- Upper bound `Q.approxForm hβ u.1 u.1 ≤ Q.form u u` for every `u ∈ Q.domain`. -/
theorem approxForm_le_form (Q : DirichletForm μ) {β : ℝ} (hβ : 0 < β) (u : Q.domain) :
    Q.approxForm hβ u.1 u.1 ≤ Q.form u u := by
  have h := Q.form_sub_approxForm hβ u
  have h1 := Q.nonneg (u - β • ⟨Q.resolvent hβ u.1, Q.resolvent_mem_domain hβ u.1⟩)
  have h2 := mul_nonneg hβ.le (sq_nonneg ‖(u : Lp ℝ 2 μ) - β • Q.resolvent hβ u.1‖)
  linarith

private lemma tendsto_type_val_atTop :
    Tendsto (fun t : {β : ℝ // 0 < β} ↦ t.1) atTop atTop :=
  tendsto_atTop_atTop.mpr fun B ↦
    ⟨⟨max B 1, by positivity⟩, fun _ ht ↦ le_trans (le_max_left B 1) ht⟩

private lemma tendsto_smul_resolvent_of_mem_domain (Q : DirichletForm μ) (u : Q.domain) :
    Tendsto (fun t : {β : ℝ // 0 < β} ↦ t.1 • Q.resolvent t.2 u.1) atTop (𝓝 u.1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    ((tendsto_const_nhds.div_atTop tendsto_type_val_atTop).eventually_lt_const (sq_pos_of_pos hε))
  refine ⟨⟨max B 1, by positivity⟩, fun t ht ↦ ?_⟩
  have htB : B ≤ t.1 := (le_max_left B 1).trans ht
  have hdiv : Q.form u u / t.1 < ε ^ 2 := hB t htB
  have hdef := Q.form_sub_approxForm t.2 u
  have hsq : t.1 * ‖(u : Lp ℝ 2 μ) - t.1 • Q.resolvent t.2 u.1‖ ^ 2 ≤ Q.form u u := by
    linarith [Q.nonneg (u - t.1 • ⟨Q.resolvent t.2 u.1, Q.resolvent_mem_domain t.2 u.1⟩),
      Q.approxForm_nonneg t.2 u.1]
  have hsq' : ‖t.1 • Q.resolvent t.2 u.1 - u.1‖ ^ 2 < ε ^ 2 := by
    rw [norm_sub_rev]
    exact ((le_div_iff₀' t.2).mpr hsq).trans_lt hdiv
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (t.1 • Q.resolvent t.2 u.1 - u.1)]

/-- Strong convergence `β • Q.resolvent hβ u → u` in `Lp ℝ 2 μ` as `β → ∞`. -/
theorem tendsto_smul_resolvent_atTop (Q : DirichletForm μ) (u : Lp ℝ 2 μ) :
    Tendsto (fun t : {β : ℝ // 0 < β} ↦ t.1 • Q.resolvent t.2 u) atTop (𝓝 u) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨v, hvD, hv⟩ := Metric.mem_closure_iff.mp (Q.dense_domain u) (ε / 3) (by positivity)
  obtain ⟨t₀, ht₀⟩ := (Metric.tendsto_atTop.mp (Q.tendsto_smul_resolvent_of_mem_domain ⟨v, hvD⟩))
    (ε / 3) (by positivity)
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have h1 : ‖t.1 • Q.resolvent t.2 (u - v)‖ ≤ ‖u - v‖ :=
    ((t.1 • Q.resolvent t.2).le_opNorm (u - v)).trans
      ((mul_le_mul_of_nonneg_right (Q.norm_smul_resolvent_le t.2) (norm_nonneg _)).trans_eq
        (one_mul _))
  have h2 : dist (t.1 • Q.resolvent t.2 v) v < ε / 3 := ht₀ t ht
  rw [dist_eq_norm] at hv h2 ⊢
  calc ‖t.1 • Q.resolvent t.2 u - u‖
      = ‖t.1 • Q.resolvent t.2 (u - v) + (t.1 • Q.resolvent t.2 v - v) - (u - v)‖ := by
          congr 1; simp only [map_sub, smul_sub]; abel
    _ ≤ ‖t.1 • Q.resolvent t.2 (u - v)‖ + ‖t.1 • Q.resolvent t.2 v - v‖ + ‖u - v‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ ‖u - v‖ + ‖t.1 • Q.resolvent t.2 v - v‖ + ‖u - v‖ := by gcongr
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith [norm_sub_rev u v]
    _ = ε := by ring

/-- Convergence `Q.approxForm hβ u.1 u.1 → Q.form u u` as `β → ∞` for `u ∈ Q.domain`. -/
theorem tendsto_approxForm_self (Q : DirichletForm μ) (u : Q.domain) :
    Tendsto (fun t : {β : ℝ // 0 < β} ↦ Q.approxForm t.2 u.1 u.1) atTop (𝓝 (Q.form u u)) := by
  let H := ClosedMarkovForm.FormHilbert Q.toClosedMarkovForm
  let w (t : {β : ℝ // 0 < β}) : H :=
    ⟨t.1 • ⟨Q.resolvent t.2 u.1, Q.resolvent_mem_domain t.2 u.1⟩⟩
  have hw_bound (t : {β : ℝ // 0 < β}) : ‖w t‖ ≤ ‖(⟨u⟩ : H)‖ := by
    have hsq : ‖w t‖ ^ 2 ≤ ‖(⟨u⟩ : H)‖ ^ 2 := by
      rw [ClosedMarkovForm.FormHilbert.norm_sq_eq_formNormSq,
        ClosedMarkovForm.FormHilbert.norm_sq_eq_formNormSq,
        ClosedMarkovForm.formNormSq_def, ClosedMarkovForm.formNormSq_def]
      have hform : Q.form (w t).val (w t).val ≤ Q.form u u := by
        have h1 := Q.nonneg (u - (w t).val)
        have hexp : Q.form (u - (w t).val) (u - (w t).val) =
            Q.form u u - 2 * Q.form (w t).val (u - (w t).val) - Q.form (w t).val (w t).val := by
          simp only [map_sub, LinearMap.sub_apply, Q.symm u (w t).val]; ring
        have hwu : 0 ≤ Q.form (w t).val (u - (w t).val) := by
          change 0 ≤ Q.form (t.1 • ⟨Q.resolvent t.2 u.1, Q.resolvent_mem_domain t.2 u.1⟩)
            (u - (w t).val)
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
          refine mul_nonneg t.2.le ?_
          have hv := Q.form_resolvent_add_smul_inner t.2 u.1 (u - (w t).val)
          have hsub : Q.form ⟨Q.resolvent t.2 u.1, Q.resolvent_mem_domain t.2 u.1⟩
              (u - (w t).val) =
              inner ℝ (u.1 - t.1 • Q.resolvent t.2 u.1) (u.1 - t.1 • Q.resolvent t.2 u.1) := by
            rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
            simp only [Submodule.coe_sub] at hv
            change _ = inner ℝ u.1 (u.1 - (w t).val.1) -
              t.1 * inner ℝ (Q.resolvent t.2 u.1) (u.1 - (w t).val.1)
            linarith
          rw [hsub]
          exact real_inner_self_nonneg
        linarith
      have hnorm : ‖((w t).val : Lp ℝ 2 μ)‖ ^ 2 ≤ ‖(u : Lp ℝ 2 μ)‖ ^ 2 := by
        have hn : ‖t.1 • Q.resolvent t.2 u.1‖ ≤ ‖u.1‖ :=
          ((t.1 • Q.resolvent t.2).le_opNorm u.1).trans
            ((mul_le_mul_of_nonneg_right (Q.norm_smul_resolvent_le t.2) (norm_nonneg _)).trans_eq
              (one_mul _))
        change ‖t.1 • Q.resolvent t.2 u.1‖ ^ 2 ≤ ‖u.1‖ ^ 2
        nlinarith [norm_nonneg (t.1 • Q.resolvent t.2 u.1), norm_nonneg u.1]
      exact add_le_add hform hnorm
    nlinarith [norm_nonneg (w t), norm_nonneg (⟨u⟩ : H)]
  let R1 : Submodule ℝ H :=
    { carrier := {φ : H | ∃ g : Lp ℝ 2 μ,
        φ.val = ⟨Q.resolvent one_pos g, Q.resolvent_mem_domain one_pos g⟩}
      zero_mem' := ⟨0, Subtype.ext (map_zero _).symm⟩
      add_mem' := by
        rintro a b ⟨g₁, h1⟩ ⟨g₂, h2⟩
        refine ⟨g₁ + g₂, Subtype.ext ?_⟩
        change (a.val : Lp ℝ 2 μ) + (b.val : Lp ℝ 2 μ) = Q.resolvent one_pos (g₁ + g₂)
        rw [congrArg Subtype.val h1, congrArg Subtype.val h2, map_add]
      smul_mem' := by
        rintro c a ⟨g, h1⟩
        refine ⟨c • g, Subtype.ext ?_⟩
        change c • (a.val : Lp ℝ 2 μ) = Q.resolvent one_pos (c • g)
        rw [congrArg Subtype.val h1, map_smul] }
  have hR1_dense : Dense (R1 : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro ψ hψ
    have h0 : inner ℝ (ψ.val : Lp ℝ 2 μ) (ψ.val : Lp ℝ 2 μ) = 0 := by
      have horth := hψ ⟨⟨Q.resolvent one_pos ψ.val, Q.resolvent_mem_domain one_pos ψ.val⟩⟩
        ⟨ψ.val, rfl⟩
      rw [ClosedMarkovForm.FormHilbert.inner_def] at horth
      dsimp only at horth
      have hv := Q.form_resolvent_add_smul_inner one_pos ψ.val ψ.val
      rw [one_mul] at hv
      exact hv.symm.trans horth
    exact ClosedMarkovForm.FormHilbert.ext (Subtype.ext (inner_self_eq_zero.mp h0))
  have hinner_dense : ∀ φ ∈ (R1 : Set H),
      Tendsto (fun t : {β : ℝ // 0 < β} ↦ inner ℝ (w t) φ) atTop (𝓝 (inner ℝ (⟨u⟩ : H) φ)) := by
    rintro φ ⟨g, hφ⟩
    have heq (z : H) : inner ℝ z φ = inner ℝ (z.val : Lp ℝ 2 μ) g := by
      rw [ClosedMarkovForm.FormHilbert.inner_def, hφ]
      have hv := Q.form_resolvent_add_smul_inner one_pos g z.val
      rw [Q.symm ⟨Q.resolvent one_pos g, Q.resolvent_mem_domain one_pos g⟩ z.val, one_mul,
        real_inner_comm (z.val : Lp ℝ 2 μ) (Q.resolvent one_pos g),
        real_inner_comm (z.val : Lp ℝ 2 μ) g] at hv
      dsimp only
      linarith
    simp_rw [heq]
    exact Tendsto.inner (Q.tendsto_smul_resolvent_of_mem_domain u) tendsto_const_nhds
  have hinner_u : Tendsto (fun t : {β : ℝ // 0 < β} ↦ inner ℝ (w t) (⟨u⟩ : H)) atTop
      (𝓝 (inner ℝ (⟨u⟩ : H) (⟨u⟩ : H))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨φ, hφR1, hφu⟩ := Metric.mem_closure_iff.mp (hR1_dense (⟨u⟩ : H))
      (ε / (3 * (‖(⟨u⟩ : H)‖ + 1))) (by positivity)
    obtain ⟨t₀, ht₀⟩ := (Metric.tendsto_atTop.mp (hinner_dense φ hφR1)) (ε / 3) (by positivity)
    refine ⟨t₀, fun t ht ↦ ?_⟩
    have hd1 : |inner ℝ (w t - ⟨u⟩) (⟨u⟩ - φ)| ≤ 2 * ‖(⟨u⟩ : H)‖ * ‖(⟨u⟩ : H) - φ‖ := by
      have hsum : ‖w t‖ + ‖(⟨u⟩ : H)‖ ≤ 2 * ‖(⟨u⟩ : H)‖ := by linarith [hw_bound t]
      calc |inner ℝ (w t - ⟨u⟩) (⟨u⟩ - φ)| ≤ ‖w t - ⟨u⟩‖ * ‖(⟨u⟩ : H) - φ‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (‖w t‖ + ‖(⟨u⟩ : H)‖) * ‖(⟨u⟩ : H) - φ‖ :=
            mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
        _ ≤ (2 * ‖(⟨u⟩ : H)‖) * ‖(⟨u⟩ : H) - φ‖ :=
            mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
    have hd2 : 2 * ‖(⟨u⟩ : H)‖ * ‖(⟨u⟩ : H) - φ‖ < 2 * ε / 3 := by
      rw [dist_eq_norm] at hφu
      have hpos : 0 < ‖(⟨u⟩ : H)‖ + 1 := by linarith [norm_nonneg (⟨u⟩ : H)]
      have hmul := mul_le_mul_of_nonneg_left hφu.le (by positivity : (0 : ℝ) ≤ 2 * ‖(⟨u⟩ : H)‖)
      calc 2 * ‖(⟨u⟩ : H)‖ * ‖(⟨u⟩ : H) - φ‖
          ≤ 2 * ‖(⟨u⟩ : H)‖ * (ε / (3 * (‖(⟨u⟩ : H)‖ + 1))) := hmul
        _ < 2 * ε / 3 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [norm_nonneg (⟨u⟩ : H)]
    have hd3 : |inner ℝ (w t) φ - inner ℝ (⟨u⟩ : H) φ| < ε / 3 := by
      simpa [Real.dist_eq] using ht₀ t ht
    have hsplit : inner ℝ (w t) (⟨u⟩ : H) - inner ℝ (⟨u⟩ : H) (⟨u⟩ : H) =
        inner ℝ (w t - ⟨u⟩) (⟨u⟩ - φ) + (inner ℝ (w t) φ - inner ℝ (⟨u⟩ : H) φ) := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
    rw [Real.dist_eq, hsplit]
    calc |inner ℝ (w t - ⟨u⟩) (⟨u⟩ - φ) + (inner ℝ (w t) φ - inner ℝ (⟨u⟩ : H) φ)|
        ≤ |inner ℝ (w t - ⟨u⟩) (⟨u⟩ - φ)| + |inner ℝ (w t) φ - inner ℝ (⟨u⟩ : H) φ| :=
          abs_add_le _ _
      _ < 2 * ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hform_eq (t : {β : ℝ // 0 < β}) :
      Q.approxForm t.2 u.1 u.1 =
        inner ℝ (w t) (⟨u⟩ : H) - inner ℝ (t.1 • Q.resolvent t.2 u.1) u.1 := by
    rw [ClosedMarkovForm.FormHilbert.inner_def]
    have hwu : Q.form (w t).val u = Q.approxForm t.2 u.1 u.1 := by
      change Q.form (t.1 • ⟨Q.resolvent t.2 u.1, Q.resolvent_mem_domain t.2 u.1⟩) u = _
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, approxForm_apply, inner_sub_left,
        inner_smul_left, starRingEnd_apply, star_trivial]
      have hv := Q.form_resolvent_add_smul_inner t.2 u.1 u
      linear_combination t.1 * hv
    change Q.approxForm t.2 u.1 u.1 =
      (Q.form (w t).val u + inner ℝ (t.1 • Q.resolvent t.2 u.1) u.1) -
        inner ℝ (t.1 • Q.resolvent t.2 u.1) u.1
    linarith
  rw [funext hform_eq]
  have hlim_sub := hinner_u.sub
    (Tendsto.inner (Q.tendsto_smul_resolvent_of_mem_domain u) (tendsto_const_nhds (x := u.1)))
  have hlim_eq :
      inner ℝ (⟨u⟩ : H) (⟨u⟩ : H) - inner ℝ (u : Lp ℝ 2 μ) (u : Lp ℝ 2 μ) = Q.form u u := by
    rw [ClosedMarkovForm.FormHilbert.inner_def]
    change (Q.form u u + inner ℝ (u : Lp ℝ 2 μ) (u : Lp ℝ 2 μ)) -
      inner ℝ (u : Lp ℝ 2 μ) (u : Lp ℝ 2 μ) = Q.form u u
    ring
  exact hlim_eq ▸ hlim_sub

/-- Polarization convergence `Q.approxForm hβ u.1 v.1 → Q.form u v` as `β → ∞`. -/
theorem tendsto_approxForm (Q : DirichletForm μ) (u v : Q.domain) :
    Tendsto (fun t : {β : ℝ // 0 < β} ↦ Q.approxForm t.2 u.1 v.1) atTop (𝓝 (Q.form u v)) := by
  have hpol (t : {β : ℝ // 0 < β}) :
      Q.approxForm t.2 u.1 v.1 =
        (Q.approxForm t.2 (u + v).1 (u + v).1 - Q.approxForm t.2 (u - v).1 (u - v).1) / 4 := by
    have h1 : Q.approxForm t.2 (u + v).1 (u + v).1 =
        Q.approxForm t.2 u.1 u.1 + 2 * Q.approxForm t.2 u.1 v.1 + Q.approxForm t.2 v.1 v.1 := by
      simp only [approxForm_apply, Submodule.coe_add, map_add, inner_sub_left, inner_add_left,
        inner_add_right, inner_smul_left, starRingEnd_apply, star_trivial,
        Q.inner_resolvent_comm t.2 u.1 v.1, real_inner_comm v.1 u.1,
        real_inner_comm (Q.resolvent t.2 v.1) u.1]
      ring
    have h2 : Q.approxForm t.2 (u - v).1 (u - v).1 =
        Q.approxForm t.2 u.1 u.1 - 2 * Q.approxForm t.2 u.1 v.1 + Q.approxForm t.2 v.1 v.1 := by
      simp only [approxForm_apply, Submodule.coe_sub, map_sub, inner_sub_left, inner_sub_right,
        inner_smul_left, starRingEnd_apply, star_trivial, Q.inner_resolvent_comm t.2 u.1 v.1,
        real_inner_comm v.1 u.1, real_inner_comm (Q.resolvent t.2 v.1) u.1]
      ring
    linarith
  simp_rw [hpol]
  rw [Q.polarization u v]
  exact ((Q.tendsto_approxForm_self (u + v)).sub (Q.tendsto_approxForm_self (u - v))).div_const 4

private def posTwoPow (n : ℕ) : {β : ℝ // 0 < β} := ⟨(2 : ℝ) ^ n, by positivity⟩

private lemma form_dyadic_resolvent_le (Q : DirichletForm μ) (u : Lp ℝ 2 μ) {n m : ℕ}
    (hnm : n < m) :
    Q.form ⟨(posTwoPow m).1 • Q.resolvent (posTwoPow m).2 u -
          (posTwoPow n).1 • Q.resolvent (posTwoPow n).2 u,
        Q.domain.sub_mem
          (Q.domain.smul_mem _ (Q.resolvent_mem_domain _ u))
          (Q.domain.smul_mem _ (Q.resolvent_mem_domain _ u))⟩
      ⟨(posTwoPow m).1 • Q.resolvent (posTwoPow m).2 u -
          (posTwoPow n).1 • Q.resolvent (posTwoPow n).2 u,
        Q.domain.sub_mem
          (Q.domain.smul_mem _ (Q.resolvent_mem_domain _ u))
          (Q.domain.smul_mem _ (Q.resolvent_mem_domain _ u))⟩ ≤
      3 * (Q.approxForm (posTwoPow m).2 u u - Q.approxForm (posTwoPow n).2 u u) := by
  set β : ℝ := (posTwoPow n).1
  set γ : ℝ := (posTwoPow m).1
  have hβ : 0 < β := (posTwoPow n).2
  have hγ : 0 < γ := (posTwoPow m).2
  have hβγ : β < γ := pow_lt_pow_right₀ one_lt_two hnm
  have hgb : 0 < γ - β := sub_pos.mpr hβγ
  let wβ : Q.domain := ⟨β • Q.resolvent hβ u, Q.domain.smul_mem _ (Q.resolvent_mem_domain hβ u)⟩
  let wγ : Q.domain := ⟨γ • Q.resolvent hγ u, Q.domain.smul_mem _ (Q.resolvent_mem_domain hγ u)⟩
  set Eβ := Q.approxForm hβ u u
  set Eγ := Q.approxForm hγ u u
  have hEβ_in : β * inner ℝ (Q.resolvent hβ u) u = inner ℝ u u - Eβ / β := by
    dsimp only [Eβ, approxForm]
    rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
    field_simp [hβ.ne']; ring
  have hEγ_in : γ * inner ℝ (Q.resolvent hγ u) u = inner ℝ u u - Eγ / γ := by
    dsimp only [Eγ, approxForm]
    rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
    field_simp [hγ.ne']; ring
  have hres := DFunLike.congr_fun (Q.resolvent_sub_resolvent hβ hγ) u
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply] at hres
  have hcross : (γ - β) * Q.form wβ wγ = γ * Eβ - β * Eγ := by
    have h1 : Q.form wβ wγ = β * γ * inner ℝ (u - β • Q.resolvent hβ u) (Q.resolvent hγ u) := by
      have hv := Q.form_resolvent_add_smul_inner hβ u
        ⟨Q.resolvent hγ u, Q.resolvent_mem_domain hγ u⟩
      dsimp only at hv
      have hw : Q.form wβ wγ = β * γ * Q.form ⟨Q.resolvent hβ u, Q.resolvent_mem_domain hβ u⟩
          ⟨Q.resolvent hγ u, Q.resolvent_mem_domain hγ u⟩ := by
        change Q.form (β • ⟨Q.resolvent hβ u, Q.resolvent_mem_domain hβ u⟩)
          (γ • ⟨Q.resolvent hγ u, Q.resolvent_mem_domain hγ u⟩) = _
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
      rw [hw, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
      linear_combination (β * γ) * hv
    have h2 : (γ - β) * inner ℝ (Q.resolvent hβ u) (Q.resolvent hγ u) =
        inner ℝ (Q.resolvent hβ u) u - inner ℝ (Q.resolvent hγ u) u := by
      rw [Q.inner_resolvent_comm hβ u (Q.resolvent hγ u), ← inner_smul_right, ← hres,
        inner_sub_right, real_inner_comm u (Q.resolvent hβ u),
        real_inner_comm u (Q.resolvent hγ u)]
    rw [h1, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
    calc (γ - β) * (β * γ * (inner ℝ u (Q.resolvent hγ u) -
          β * inner ℝ (Q.resolvent hβ u) (Q.resolvent hγ u)))
        = β * γ * ((γ - β) * inner ℝ (Q.resolvent hγ u) u -
            β * ((γ - β) * inner ℝ (Q.resolvent hβ u) (Q.resolvent hγ u))) := by
          rw [real_inner_comm u (Q.resolvent hγ u)]; ring
      _ = β * γ * (γ * inner ℝ (Q.resolvent hγ u) u - β * inner ℝ (Q.resolvent hβ u) u) := by
          rw [h2]; ring
      _ = β * γ * ((inner ℝ u u - Eγ / γ) - (inner ℝ u u - Eβ / β)) := by rw [hEγ_in, hEβ_in]
      _ = γ * Eβ - β * Eγ := by field_simp [hβ.ne', hγ.ne']; ring
  have hwβ_le : Q.form wβ wβ ≤ Eβ := by
    have hv := Q.form_resolvent_add_smul_inner hβ u wβ
    have hw : Q.form wβ wβ = β * Q.form ⟨Q.resolvent hβ u, Q.resolvent_mem_domain hβ u⟩ wβ := by
      change Q.form (β • ⟨Q.resolvent hβ u, Q.resolvent_mem_domain hβ u⟩) wβ = _
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hsub : Eβ - Q.form wβ wβ = β * ‖u - β • Q.resolvent hβ u‖ ^ 2 := by
      rw [hw, ← real_inner_self_eq_norm_sq]
      dsimp only [Eβ, approxForm]
      change β * inner ℝ (u - β • Q.resolvent hβ u) u -
        β * Q.form ⟨Q.resolvent hβ u, Q.resolvent_mem_domain hβ u⟩
          ⟨β • Q.resolvent hβ u, Q.domain.smul_mem β (Q.resolvent_mem_domain hβ u)⟩ = _
      change Q.form ⟨Q.resolvent hβ u, Q.resolvent_mem_domain hβ u⟩
          ⟨β • Q.resolvent hβ u, Q.domain.smul_mem β (Q.resolvent_mem_domain hβ u)⟩ +
        β * inner ℝ (Q.resolvent hβ u) (β • Q.resolvent hβ u) =
        inner ℝ u (β • Q.resolvent hβ u) at hv
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, real_inner_comm (Q.resolvent hβ u) u] at hv ⊢
      linear_combination -β * hv
    linarith [mul_nonneg hβ.le (sq_nonneg ‖u - β • Q.resolvent hβ u‖)]
  have hwγ_le : Q.form wγ wγ ≤ Eγ := by
    have hv := Q.form_resolvent_add_smul_inner hγ u wγ
    have hw : Q.form wγ wγ = γ * Q.form ⟨Q.resolvent hγ u, Q.resolvent_mem_domain hγ u⟩ wγ := by
      change Q.form (γ • ⟨Q.resolvent hγ u, Q.resolvent_mem_domain hγ u⟩) wγ = _
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hsub : Eγ - Q.form wγ wγ = γ * ‖u - γ • Q.resolvent hγ u‖ ^ 2 := by
      rw [hw, ← real_inner_self_eq_norm_sq]
      dsimp only [Eγ, approxForm]
      change γ * inner ℝ (u - γ • Q.resolvent hγ u) u -
        γ * Q.form ⟨Q.resolvent hγ u, Q.resolvent_mem_domain hγ u⟩
          ⟨γ • Q.resolvent hγ u, Q.domain.smul_mem γ (Q.resolvent_mem_domain hγ u)⟩ = _
      change Q.form ⟨Q.resolvent hγ u, Q.resolvent_mem_domain hγ u⟩
          ⟨γ • Q.resolvent hγ u, Q.domain.smul_mem γ (Q.resolvent_mem_domain hγ u)⟩ +
        γ * inner ℝ (Q.resolvent hγ u) (γ • Q.resolvent hγ u) =
        inner ℝ u (γ • Q.resolvent hγ u) at hv
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, real_inner_comm (Q.resolvent hγ u) u] at hv ⊢
      linear_combination -γ * hv
    linarith [mul_nonneg hγ.le (sq_nonneg ‖u - γ • Q.resolvent hγ u‖)]
  have hexp : (γ - β) * Q.form (wγ - wβ) (wγ - wβ) ≤ (γ + β) * (Eγ - Eβ) := by
    have hform_exp : Q.form (wγ - wβ) (wγ - wβ) =
        Q.form wγ wγ + Q.form wβ wβ - 2 * Q.form wβ wγ := by
      simp only [map_sub, LinearMap.sub_apply, Q.symm wγ wβ]; ring
    rw [hform_exp]
    nlinarith
  have h2pow : γ + β ≤ 3 * (γ - β) := by
    have hpow : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ one_le_two hnm
    have hpow' : 2 * β ≤ γ := by
      change 2 * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ m
      rw [pow_succ'] at hpow; exact hpow
    linarith
  have hE_mono : 0 ≤ Eγ - Eβ := sub_nonneg.mpr (Q.approxForm_mono hβ hβγ.le u)
  have hmul : (γ - β) * Q.form (wγ - wβ) (wγ - wβ) ≤ (γ - β) * (3 * (Eγ - Eβ)) := by
    nlinarith
  exact (mul_le_mul_iff_right₀ hgb).mp hmul

/-- Domain membership characterization: `u ∈ Q.domain` if and only if
`β ↦ Q.approxForm hβ u u` is bounded above on `(0, ∞)`. -/
theorem mem_domain_iff_bddAbove_approxForm (Q : DirichletForm μ) (u : Lp ℝ 2 μ) :
    u ∈ Q.domain ↔ BddAbove (Set.range fun t : {β : ℝ // 0 < β} ↦ Q.approxForm t.2 u u) := by
  refine ⟨fun hu ↦ ⟨Q.form ⟨u, hu⟩ ⟨u, hu⟩, ?_⟩, fun ⟨M, hM⟩ ↦ ?_⟩
  · rintro _ ⟨t, rfl⟩; exact Q.approxForm_le_form t.2 ⟨u, hu⟩
  · let w (n : ℕ) : Q.domain :=
      ⟨(posTwoPow n).1 • Q.resolvent (posTwoPow n).2 u,
        Q.domain.smul_mem _ (Q.resolvent_mem_domain _ u)⟩
    let E (n : ℕ) : ℝ := Q.approxForm (posTwoPow n).2 u u
    have hE_bdd (n : ℕ) : E n ≤ M := hM ⟨posTwoPow n, rfl⟩
    have hE_mono : Monotone E := fun m n hmn ↦
      Q.approxForm_mono (posTwoPow m).2 (pow_le_pow_right₀ one_le_two hmn) u
    have hE_tendsto : Tendsto E atTop (𝓝 (⨆ n, E n)) :=
      tendsto_atTop_ciSup hE_mono ⟨M, by rintro _ ⟨n, rfl⟩; exact hE_bdd n⟩
    have hE_cauchy : CauchySeq E := hE_tendsto.cauchySeq
    have hpos_tendsto : Tendsto posTwoPow atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro t
      obtain ⟨N, hN⟩ := exists_nat_gt t.1
      refine ⟨N, fun n hn ↦ ?_⟩
      change t.1 ≤ (2 : ℝ) ^ n
      have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have h2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      linarith
    have hw_to_u : Tendsto (fun n ↦ (w n : Lp ℝ 2 μ)) atTop (𝓝 u) :=
      (Q.tendsto_smul_resolvent_atTop u).comp hpos_tendsto
    have hw_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        ‖(w m : Lp ℝ 2 μ) - (w n : Lp ℝ 2 μ)‖ ^ 2 + Q.form (w m - w n) (w m - w n) < ε := by
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hw_to_u.cauchySeq (Real.sqrt (ε / 2))
        (Real.sqrt_pos.mpr (half_pos hε))
      obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hE_cauchy (ε / 6) (by positivity)
      refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
      have hm1 : N₁ ≤ m := (le_max_left _ _).trans hm
      have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
      have hm2 : N₂ ≤ m := (le_max_right _ _).trans hm
      have hn2 : N₂ ≤ n := (le_max_right _ _).trans hn
      have hd1 : ‖(w m : Lp ℝ 2 μ) - (w n : Lp ℝ 2 μ)‖ ^ 2 < ε / 2 := by
        have h := hN₁ m hm1 n hn1
        rw [dist_eq_norm] at h
        calc ‖(w m : Lp ℝ 2 μ) - (w n : Lp ℝ 2 μ)‖ ^ 2 < (Real.sqrt (ε / 2)) ^ 2 := by
              nlinarith [norm_nonneg ((w m : Lp ℝ 2 μ) - (w n : Lp ℝ 2 μ))]
          _ = ε / 2 := Real.sq_sqrt (half_pos hε).le
      have hd2 : Q.form (w m - w n) (w m - w n) < ε / 2 := by
        rcases lt_trichotomy m n with hlt | rfl | hgt
        · have h := Q.form_dyadic_resolvent_le u hlt
          have hweq : w n - w m =
              ⟨(posTwoPow n).1 • Q.resolvent (posTwoPow n).2 u -
                (posTwoPow m).1 • Q.resolvent (posTwoPow m).2 u,
              Q.domain.sub_mem
                (Q.domain.smul_mem _ (Q.resolvent_mem_domain _ u))
                (Q.domain.smul_mem _ (Q.resolvent_mem_domain _ u))⟩ := rfl
          have hdE : E n - E m < ε / 6 := by
            have := hN₂ n hn2 m hm2
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hE_mono hlt.le))] at this
            exact this
          have hneg : Q.form (-(w n - w m)) (-(w n - w m)) = Q.form (w n - w m) (w n - w m) := by
            simp only [map_neg, LinearMap.neg_apply, neg_neg]
          rw [← neg_sub (w n) (w m), hneg, hweq]
          linarith
        · simp [hε]
        · have h := Q.form_dyadic_resolvent_le u hgt
          have hweq : w m - w n =
              ⟨(posTwoPow m).1 • Q.resolvent (posTwoPow m).2 u -
                (posTwoPow n).1 • Q.resolvent (posTwoPow n).2 u,
              Q.domain.sub_mem
                (Q.domain.smul_mem _ (Q.resolvent_mem_domain _ u))
                (Q.domain.smul_mem _ (Q.resolvent_mem_domain _ u))⟩ := rfl
          have hdE : E m - E n < ε / 6 := by
            have := hN₂ m hm2 n hn2
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hE_mono hgt.le))] at this
            exact this
          rw [hweq]
          linarith
      linarith
    obtain ⟨v, hv⟩ := Q.complete w hw_cauchy
    have hv_to_v : Tendsto (fun n ↦ (w n : Lp ℝ 2 μ)) atTop (𝓝 (v : Lp ℝ 2 μ)) := by
      rw [Metric.tendsto_atTop] at hv ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hv (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have h := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (sq_nonneg _) (Q.nonneg _))] at h
      rw [dist_eq_norm]
      nlinarith [norm_nonneg ((w n : Lp ℝ 2 μ) - (v : Lp ℝ 2 μ)), Q.nonneg (w n - v)]
    have huv : u = (v : Lp ℝ 2 μ) := tendsto_nhds_unique hw_to_u hv_to_v
    exact huv ▸ v.2

/-- Supremum representation `Q.form u u = ⨆ t : {β : ℝ // 0 < β}, Q.approxForm t.2 u.1 u.1`
for `u ∈ Q.domain`. -/
theorem form_eq_iSup_approxForm (Q : DirichletForm μ) (u : Q.domain) :
    Q.form u u = ⨆ t : {β : ℝ // 0 < β}, Q.approxForm t.2 u.1 u.1 := by
  have hmono : Monotone (fun t : {β : ℝ // 0 < β} ↦ Q.approxForm t.2 u.1 u.1) :=
    fun _ _ h ↦ Q.approxForm_mono _ h u.1
  have hbdd : BddAbove (Set.range fun t : {β : ℝ // 0 < β} ↦ Q.approxForm t.2 u.1 u.1) :=
    (Q.mem_domain_iff_bddAbove_approxForm u.1).mp u.2
  have : Nonempty {β : ℝ // 0 < β} := ⟨⟨1, one_pos⟩⟩
  exact tendsto_nhds_unique (Q.tendsto_approxForm_self u) (tendsto_atTop_ciSup hmono hbdd)

end ResolventApproximation

end DirichletForm

/-! ### 2. Kadison–Schwarz Inequality and Algebra Property (`[FOT11, Thm 1.4.2]`) -/

section AlgebraProperty

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Product of `f : Lp ℝ 2 μ` and an essentially bounded function `g : Lp ℝ 2 μ` in `Lp ℝ 2 μ`. -/
@[expose] def mulLpOfMemLpTop (f g : Lp ℝ 2 μ) (hg : MemLp (g : X → ℝ) ⊤ μ) : Lp ℝ 2 μ :=
  ((Lp.memLp f).fun_mul hg).toLp (fun x ↦ f x * g x)

lemma mulLpOfMemLpTop_def (f g : Lp ℝ 2 μ) (hg : MemLp (g : X → ℝ) ⊤ μ) :
    mulLpOfMemLpTop f g hg = ((Lp.memLp f).fun_mul hg).toLp (fun x ↦ f x * g x) := rfl

lemma mulLpOfMemLpTop_coeFn (f g : Lp ℝ 2 μ) (hg : MemLp (g : X → ℝ) ⊤ μ) :
    (mulLpOfMemLpTop f g hg : X → ℝ) =ᵐ[μ] fun x ↦ f x * g x :=
  ((Lp.memLp f).fun_mul hg).coeFn_toLp

private lemma ae_abs_le_eLpNorm_top {f : X → ℝ} (hf : MemLp f ⊤ μ) :
    ∀ᵐ x ∂μ, |f x| ≤ (eLpNorm f ⊤ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  rw [Real.eNorm_eq_ofReal_abs, ← eLpNorm_exponent_top] at hx
  · have htr := ENNReal.toReal_mono hf.eLpNorm_ne_top hx
    rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at htr
  · exact hf.aestronglyMeasurable

private lemma simpleFunc_pair_decomp (s t : SimpleFunc X ℝ) (hs : MemLp s 2 μ)
    (ht : MemLp t 2 μ) :
    let S : Finset (ℝ × ℝ) := (s.pair t).range.erase (0, 0)
    let E : S → Set X := fun z ↦ (s.pair t) ⁻¹' {z.1}
    (∀ z : S, MeasurableSet (E z)) ∧
    (∀ z : S, μ (E z) < ⊤) ∧
    (Pairwise fun i j ↦ Disjoint (E i) (E j)) ∧
    (∀ x : X, s x = ∑ z : S, z.1.1 * (E z).indicator (fun _ ↦ (1 : ℝ)) x) ∧
    (∀ x : X, t x = ∑ z : S, z.1.2 * (E z).indicator (fun _ ↦ (1 : ℝ)) x) ∧
    (∀ x : X, s x * t x = ∑ z : S, (z.1.1 * z.1.2) * (E z).indicator (fun _ ↦ (1 : ℝ)) x) ∧
    (∀ x : X, s x ^ 2 = ∑ z : S, (z.1.1 ^ 2) * (E z).indicator (fun _ ↦ (1 : ℝ)) x) := by
  classical
  dsimp only
  set p := s.pair t
  set S : Finset (ℝ × ℝ) := p.range.erase (0, 0)
  let E : S → Set X := fun z ↦ p ⁻¹' {z.1}
  refine ⟨fun z ↦ p.measurableSet_preimage {z.1}, fun z ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · have hne : z.1 ≠ (0, 0) := (Finset.mem_erase.mp z.2).1
    rcases ne_or_eq z.1.1 0 with h1 | h1
    · refine lt_of_le_of_lt (measure_mono fun x hx ↦ ?_)
        (s.measure_preimage_lt_top_of_memLp (by norm_num) (by norm_num) hs z.1.1 h1)
      have hpx : (s x, t x) = z.1 := hx
      exact congrArg Prod.fst hpx
    · have h2 : z.1.2 ≠ 0 := fun h2 ↦ hne (Prod.ext h1 h2)
      refine lt_of_le_of_lt (measure_mono fun x hx ↦ ?_)
        (t.measure_preimage_lt_top_of_memLp (by norm_num) (by norm_num) ht z.1.2 h2)
      have hpx : (s x, t x) = z.1 := hx
      exact congrArg Prod.snd hpx
  · dsimp only [E]
    rw [Set.disjoint_left]
    intro x hxi hxj
    exact hij (Subtype.ext (hxi.symm.trans hxj))
  · have hsum_eval (f : S → ℝ) (x : X) :
        ∑ z : S, f z * (E z).indicator (fun _ ↦ (1 : ℝ)) x =
          if hpx : p x = (0, 0) then 0
          else f ⟨p x, Finset.mem_erase.mpr ⟨hpx, p.mem_range_self x⟩⟩ := by
      split_ifs with hpx
      · refine Finset.sum_eq_zero fun z _ ↦ ?_
        have hz : x ∉ E z := fun hx ↦ (Finset.mem_erase.mp z.2).1 (hx.symm.trans hpx)
        simp [Set.indicator_of_notMem hz]
      · have hmem : p x ∈ S := Finset.mem_erase.mpr ⟨hpx, p.mem_range_self x⟩
        rw [Finset.sum_eq_single ⟨p x, hmem⟩]
        · simp [E]
        · intro z _ hzne
          have hz : x ∉ E z := fun hx ↦ hzne (Subtype.ext hx.symm)
          simp [Set.indicator_of_notMem hz]
        · intro habs; exact absurd (Finset.mem_univ _) habs
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [hsum_eval]; split_ifs with hpx
      · exact congrArg Prod.fst hpx
      · rfl
    · rw [hsum_eval]; split_ifs with hpx
      · exact congrArg Prod.snd hpx
      · rfl
    · rw [hsum_eval]; split_ifs with hpx
      · have hsx : s x = 0 := congrArg Prod.fst hpx
        rw [hsx, zero_mul]
      · rfl
    · rw [hsum_eval]; split_ifs with hpx
      · have hsx : s x = 0 := congrArg Prod.fst hpx
        rw [hsx, sq, zero_mul]
      · dsimp only [p, SimpleFunc.pair_apply]

private lemma finset_sum_Lp_coeFn {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    (∑ i ∈ s, f i : Lp ℝ 2 μ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : X → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      exact Lp.coeFn_zero ℝ 2 μ
  | @insert a s' ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s', f i), ih] with x hadd hih
      rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]

private lemma simpleFunc_leibniz_and_kadison (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hTsymm : ∀ u v : Lp ℝ 2 μ, inner ℝ (T u) v = inner ℝ u (T v))
    (hTsub : ∀ g : Lp ℝ 2 μ, 0 ≤ g → g ≤ᵐ[μ] (1 : X → ℝ) → 0 ≤ T g ∧ T g ≤ᵐ[μ] (1 : X → ℝ))
    (s t : SimpleFunc X ℝ) (hs : MemLp s 2 μ) (ht : MemLp t 2 μ)
    {Ms Mt : ℝ} (hMs : ∀ x : X, |s x| ≤ Ms) (hMt : ∀ x : X, |t x| ≤ Mt) :
    let sLp : Lp ℝ 2 μ := hs.toLp s
    let tLp : Lp ℝ 2 μ := ht.toLp t
    let stLp : Lp ℝ 2 μ :=
      (hs.fun_mul (SimpleFunc.memLp_top t μ) : MemLp _ 2 μ).toLp (fun x ↦ s x * t x)
    let s2Lp : Lp ℝ 2 μ :=
      (hs.fun_mul (SimpleFunc.memLp_top s μ) : MemLp _ 2 μ).toLp (fun x ↦ s x * s x)
    (∀ᵐ x ∂μ, (T sLp x) ^ 2 ≤ (T s2Lp) x) ∧
    Real.sqrt (inner ℝ (stLp - T stLp) stLp) ≤
      Mt * Real.sqrt (inner ℝ (sLp - T sLp) sLp) + Ms * Real.sqrt (inner ℝ (tLp - T tLp) tLp) := by
  classical
  dsimp only
  set p := s.pair t
  set S : Finset (ℝ × ℝ) := p.range.erase (0, 0)
  let E : S → Set X := fun z ↦ p ⁻¹' {z.1}
  obtain ⟨hEm, hEf, hEdisj, hs_eq, ht_eq, hst_eq, hs2_eq⟩ := simpleFunc_pair_decomp s t hs ht
  let χ : S → Lp ℝ 2 μ := fun z ↦ indicatorConstLp 2 (hEm z) (hEf z).ne (1 : ℝ)
  have hχ_ae (z : S) : (χ z : X → ℝ) =ᵐ[μ] (E z).indicator (fun _ ↦ (1 : ℝ)) :=
    indicatorConstLp_coeFn
  have hχ_nonneg (z : S) : 0 ≤ χ z := by
    rw [← Lp.coeFn_nonneg]
    exact (hχ_ae z).mono fun _ hx ↦ by
      rw [Pi.zero_apply, hx]; exact Set.indicator_nonneg (by simp) _
  have hsum_χ_le : (∑ z : S, χ z : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ) := by
    have hall : ∀ᵐ x ∂μ, ∀ z : S, (χ z : X → ℝ) x = (E z).indicator (fun _ ↦ (1 : ℝ)) x :=
      ae_all_iff.mpr hχ_ae
    filter_upwards [finset_sum_Lp_coeFn Finset.univ χ, hall] with x hx hz
    rw [hx, Pi.one_apply]
    simp_rw [hz]
    by_cases hmem : ∃ z₀ : S, x ∈ E z₀
    · obtain ⟨z₀, hz₀⟩ := hmem
      rw [Finset.sum_eq_single z₀]
      · simp [hz₀]
      · intro z _ hzne
        have hnot : x ∉ E z := fun hxz ↦ Set.disjoint_left.mp (hEdisj hzne) hxz hz₀
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    · push Not at hmem
      simp [hmem]
  have hsmul_χ_sum (c : S → ℝ) :
      (∑ z : S, c z • χ z : Lp ℝ 2 μ) =ᵐ[μ]
        fun x ↦ ∑ z : S, c z * (E z).indicator (fun _ ↦ (1 : ℝ)) x := by
    have hall : ∀ᵐ x ∂μ, ∀ z : S, (c z • χ z : Lp ℝ 2 μ) x =
        c z * (E z).indicator (fun _ ↦ (1 : ℝ)) x := ae_all_iff.mpr fun z ↦ by
      filter_upwards [Lp.coeFn_smul (c z) (χ z), hχ_ae z] with x h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    filter_upwards [finset_sum_Lp_coeFn Finset.univ (fun z : S ↦ c z • χ z), hall] with x h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun z _ ↦ h2 z
  have htoLp_eq (f : X → ℝ) (hf : MemLp f 2 μ) (c : S → ℝ)
      (hfeq : ∀ x, f x = ∑ z : S, c z * (E z).indicator (fun _ ↦ (1 : ℝ)) x) :
      hf.toLp f = ∑ z : S, c z • χ z := by
    apply Lp.ext
    filter_upwards [hf.coeFn_toLp, hsmul_χ_sum c] with x h1 h2
    rw [h1, h2, hfeq]
  have hsLp : hs.toLp s = ∑ z : S, z.1.1 • χ z := htoLp_eq s hs _ hs_eq
  have htLp : ht.toLp t = ∑ z : S, z.1.2 • χ z := htoLp_eq t ht _ ht_eq
  have hstLp : (hs.fun_mul (SimpleFunc.memLp_top t μ) : MemLp _ 2 μ).toLp (fun x ↦ s x * t x) =
      ∑ z : S, (z.1.1 * z.1.2) • χ z := htoLp_eq _ _ _ hst_eq
  have hs2Lp : (hs.fun_mul (SimpleFunc.memLp_top s μ) : MemLp _ 2 μ).toLp (fun x ↦ s x * s x) =
      ∑ z : S, (z.1.1 ^ 2) • χ z :=
    htoLp_eq _ _ _ fun x ↦ by rw [← sq, hs2_eq]
  have hTχ_sub := hTsub (∑ z : S, χ z) (Finset.sum_nonneg fun z _ ↦ hχ_nonneg z) hsum_χ_le
  have hTχ_nonneg (z : S) : 0 ≤ T (χ z) :=
    (hTsub (χ z) (hχ_nonneg z) ((hχ_ae z).mono fun _ hx ↦ by
      rw [Pi.one_apply, hx, Set.indicator_apply]; split_ifs <;> norm_num)).1
  constructor
  · -- Kadison–Schwarz on simple functions
    rw [hsLp, hs2Lp, map_sum, map_sum]
    simp_rw [map_smul]
    have hall_T : ∀ᵐ x ∂μ, ∀ z : S, 0 ≤ (T (χ z) : X → ℝ) x :=
      ae_all_iff.mpr fun z ↦ (Lp.coeFn_nonneg _).mpr (hTχ_nonneg z)
    have hsum_T : (∑ z : S, T (χ z) : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ) := by
      rw [← map_sum]; exact hTχ_sub.2
    have hsmul_T (c : S → ℝ) : (∑ z : S, c z • T (χ z) : Lp ℝ 2 μ) =ᵐ[μ]
        fun x ↦ ∑ z : S, c z * (T (χ z)) x := by
      have hall : ∀ᵐ x ∂μ, ∀ z : S, (c z • T (χ z) : Lp ℝ 2 μ) x = c z * (T (χ z)) x :=
        ae_all_iff.mpr fun z ↦ by
          filter_upwards [Lp.coeFn_smul (c z) (T (χ z))] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul]
      filter_upwards [finset_sum_Lp_coeFn Finset.univ (fun z : S ↦ c z • T (χ z)), hall]
        with x h1 h2
      rw [h1]
      exact Finset.sum_congr rfl fun z _ ↦ h2 z
    filter_upwards [hsmul_T (fun z ↦ z.1.1), hsmul_T (fun z ↦ z.1.1 ^ 2),
      finset_sum_Lp_coeFn Finset.univ (fun z : S ↦ T (χ z)), hall_T, hsum_T]
      with x h1 h2 h3 hnn hle1
    rw [h1, h2]
    rw [h3, Pi.one_apply] at hle1
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset S)
      (fun z ↦ z.1.1 * Real.sqrt ((T (χ z)) x)) (fun z ↦ Real.sqrt ((T (χ z)) x))
    have hleft : (∑ z : S, z.1.1 * (T (χ z)) x) ^ 2 =
        (∑ z : S, (z.1.1 * Real.sqrt ((T (χ z)) x)) * Real.sqrt ((T (χ z)) x)) ^ 2 := by
      congr 1
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [mul_assoc, Real.mul_self_sqrt (hnn z)]
    have hright : (∑ z : S, (z.1.1 * Real.sqrt ((T (χ z)) x)) ^ 2) *
        (∑ z : S, (Real.sqrt ((T (χ z)) x)) ^ 2) =
        (∑ z : S, z.1.1 ^ 2 * (T (χ z)) x) * (∑ z : S, (T (χ z)) x) := by
      congr 1
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt (hnn z)]
      · refine Finset.sum_congr rfl fun z _ ↦ Real.sq_sqrt (hnn z)
    rw [hleft]
    have hsum_nn : 0 ≤ ∑ z : S, z.1.1 ^ 2 * (T (χ z)) x :=
      Finset.sum_nonneg fun z _ ↦ mul_nonneg (sq_nonneg _) (hnn z)
    nlinarith [hcs, hright]
  · -- Finite-sum quadratic representation and Cauchy–Schwarz Leibniz bound
    let a (i j : S) : ℝ := inner ℝ (T (χ i)) (χ j)
    let m (i : S) : ℝ := inner ℝ (χ i) (χ i)
    let r (i : S) : ℝ := m i - ∑ j : S, a i j
    have ha_symm (i j : S) : a i j = a j i := by
      dsimp only [a]; rw [hTsymm, real_inner_comm]
    have ha_nn (i j : S) : 0 ≤ a i j := by
      dsimp only [a]; rw [L2.inner_def]
      refine integral_nonneg_of_ae ?_
      filter_upwards [(Lp.coeFn_nonneg _).mpr (hTχ_nonneg i),
        (Lp.coeFn_nonneg _).mpr (hχ_nonneg j)] with x h1 h2
      rw [Pi.zero_apply] at h1 h2
      rw [RCLike.inner_apply, starRingEnd_apply, star_trivial]
      exact mul_nonneg h2 h1
    have hr_nn (i : S) : 0 ≤ r i := by
      dsimp only [r, a, m]
      rw [← inner_sum, hTsymm, L2.inner_def, L2.inner_def]
      refine sub_nonneg.mpr (integral_mono_ae ?_ ?_ ?_)
      · exact L2.integrable_inner _ _
      · exact L2.integrable_inner _ _
      · filter_upwards [hχ_ae i, hTχ_sub.2] with x hχi h2
        rw [Pi.one_apply] at h2
        simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, hχi]
        by_cases hxE : x ∈ E i
        · simp only [hxE, Set.indicator_of_mem, mul_one]; exact h2
        · simp only [hxE, not_false_eq_true, Set.indicator_of_notMem, mul_zero, le_rfl]
    have horth (i j : S) (hij : i ≠ j) : inner ℝ (χ i) (χ j) = 0 := by
      rw [L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hχ_ae i, hχ_ae j] with x hi hj
      rw [RCLike.inner_apply, hi, hj]
      by_cases hxi : x ∈ E i
      · have hxj : x ∉ E j := fun h ↦ Set.disjoint_left.mp (hEdisj hij) hxi h; simp [hxj]
      · simp [hxi]
    have hquad (c : S → ℝ) :
        inner ℝ ((∑ i : S, c i • χ i) - T (∑ i : S, c i • χ i)) (∑ i : S, c i • χ i) =
          (1 / 2) * ∑ i : S, ∑ j : S, a i j * (c i - c j) ^ 2 + ∑ i : S, r i * c i ^ 2 := by
      have h1 : inner ℝ (∑ i : S, c i • χ i) (∑ j : S, c j • χ j) = ∑ i : S, m i * c i ^ 2 := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single i]
        · rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
          dsimp only [m]; ring
        · intro j _ hji
          rw [inner_smul_left, inner_smul_right, horth i j hji.symm, mul_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : inner ℝ (T (∑ i : S, c i • χ i)) (∑ j : S, c j • χ j) =
          ∑ i : S, ∑ j : S, a i j * c i * c j := by
        rw [map_sum, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
        dsimp only [a]; ring
      have h3 : ∑ i : S, ∑ j : S, a i j * (c i - c j) ^ 2 =
          2 * ∑ i : S, (∑ j : S, a i j) * c i ^ 2 - 2 * ∑ i : S, ∑ j : S, a i j * c i * c j := by
        have hexp : ∀ i j : S, a i j * (c i - c j) ^ 2 =
            a i j * c i ^ 2 + a i j * c j ^ 2 - 2 * (a i j * c i * c j) := fun i j ↦ by ring
        simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hswap : ∑ i : S, ∑ j : S, a i j * c j ^ 2 = ∑ i : S, (∑ j : S, a i j) * c i ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by rw [ha_symm j i]
        have hdiag : ∑ i : S, ∑ j : S, a i j * c i ^ 2 = ∑ i : S, (∑ j : S, a i j) * c i ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
        rw [hdiag, hswap]; simp_rw [← Finset.mul_sum]; ring
      rw [inner_sub_left, h1, h2, h3]; dsimp only [r]
      simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
    have hMs_bound (i : S) : |i.1.1| ≤ Ms := by
      obtain ⟨x, hx⟩ := SimpleFunc.mem_range.mp (Finset.mem_erase.mp i.2).2
      rw [← congrArg Prod.fst hx]; exact hMs x
    have hMt_bound (i : S) : |i.1.2| ≤ Mt := by
      obtain ⟨x, hx⟩ := SimpleFunc.mem_range.mp (Finset.mem_erase.mp i.2).2
      rw [← congrArg Prod.snd hx]; exact hMt x
    rw [hsLp, htLp, hstLp, hquad (fun z ↦ z.1.1 * z.1.2), hquad (fun z ↦ z.1.1),
      hquad (fun z ↦ z.1.2)]
    by_cases hS : Nonempty S
    · obtain ⟨i₀⟩ := hS
      have hMs_nn : 0 ≤ Ms := (abs_nonneg _).trans (hMs_bound i₀)
      have hMt_nn : 0 ≤ Mt := (abs_nonneg _).trans (hMt_bound i₀)
      have hquad_nn (c : S → ℝ) :
          0 ≤ (1 / 2) * ∑ i : S, ∑ j : S, a i j * (c i - c j) ^ 2 + ∑ i : S, r i * c i ^ 2 :=
        add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha_nn i j) (sq_nonneg _)))
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr_nn i) (sq_nonneg _))
      set Ns := Real.sqrt ((1 / 2) * ∑ i : S, ∑ j : S, a i j * (i.1.1 - j.1.1) ^ 2 +
        ∑ i : S, r i * i.1.1 ^ 2)
      set Nt := Real.sqrt ((1 / 2) * ∑ i : S, ∑ j : S, a i j * (i.1.2 - j.1.2) ^ 2 +
        ∑ i : S, r i * i.1.2 ^ 2)
      have hNs_nn : 0 ≤ Ns := Real.sqrt_nonneg _
      have hNt_nn : 0 ≤ Nt := Real.sqrt_nonneg _
      have hNs_sq : Ns ^ 2 = (1 / 2) * ∑ i : S, ∑ j : S, a i j * (i.1.1 - j.1.1) ^ 2 +
          ∑ i : S, r i * i.1.1 ^ 2 := Real.sq_sqrt (hquad_nn _)
      have hNt_sq : Nt ^ 2 = (1 / 2) * ∑ i : S, ∑ j : S, a i j * (i.1.2 - j.1.2) ^ 2 +
          ∑ i : S, r i * i.1.2 ^ 2 := Real.sq_sqrt (hquad_nn _)
      let U : (S × S) ⊕ S → ℝ := Sum.elim
        (fun p ↦ Real.sqrt ((1 / 2) * a p.1 p.2) * |p.1.1.1 - p.2.1.1|)
        (fun i ↦ Real.sqrt (r i) * |i.1.1|)
      let V : (S × S) ⊕ S → ℝ := Sum.elim
        (fun p ↦ Real.sqrt ((1 / 2) * a p.1 p.2) * |p.1.1.2 - p.2.1.2|)
        (fun i ↦ Real.sqrt (r i) * |i.1.2|)
      have hsum_sq (N : ℝ) (c : S → ℝ) (W : (S × S) ⊕ S → ℝ)
          (hW1 : ∀ i j, W (Sum.inl (i, j)) = Real.sqrt ((1 / 2) * a i j) * |c i - c j|)
          (hW2 : ∀ i, W (Sum.inr i) = Real.sqrt (r i) * |c i|)
          (hNsq : N ^ 2 = (1 / 2) * ∑ i : S, ∑ j : S, a i j * (c i - c j) ^ 2 +
            ∑ i : S, r i * c i ^ 2) : ∑ k : (S × S) ⊕ S, W k ^ 2 = N ^ 2 := by
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type, hNsq]; congr 1
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hW1, mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (ha_nn i j)), sq_abs]; ring
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hW2, mul_pow, Real.sq_sqrt (hr_nn i), sq_abs]
      have hU_sq : ∑ k : (S × S) ⊕ S, U k ^ 2 = Ns ^ 2 :=
        hsum_sq Ns (fun z ↦ z.1.1) U (fun _ _ ↦ rfl) (fun _ ↦ rfl) hNs_sq
      have hV_sq : ∑ k : (S × S) ⊕ S, V k ^ 2 = Nt ^ 2 :=
        hsum_sq Nt (fun z ↦ z.1.2) V (fun _ _ ↦ rfl) (fun _ ↦ rfl) hNt_sq
      have hcs_UV : ∑ k : (S × S) ⊕ S, U k * V k ≤ Ns * Nt := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((S × S) ⊕ S)) U V
        rw [hU_sq, hV_sq] at h1
        have hle := abs_le_of_sq_le_sq' (by linarith [h1]) (mul_nonneg hNs_nn hNt_nn)
        exact hle.2
      have hst_le : (1 / 2) * ∑ i : S, ∑ j : S, a i j * (i.1.1 * i.1.2 - j.1.1 * j.1.2) ^ 2 +
          ∑ i : S, r i * (i.1.1 * i.1.2) ^ 2 ≤
          ∑ k : (S × S) ⊕ S, (Mt * U k + Ms * V k) ^ 2 := by
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
        refine add_le_add ?_ ?_
        · rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          dsimp only [U, V, Sum.elim_inl]
          have hid : i.1.1 * i.1.2 - j.1.1 * j.1.2 =
              i.1.2 * (i.1.1 - j.1.1) + j.1.1 * (i.1.2 - j.1.2) := by ring
          have habs : |i.1.1 * i.1.2 - j.1.1 * j.1.2| ≤
              Mt * |i.1.1 - j.1.1| + Ms * |i.1.2 - j.1.2| := by
            rw [hid]
            exact (abs_add_le _ _).trans (add_le_add
              (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hMt_bound i) (abs_nonneg _))
              (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hMs_bound j) (abs_nonneg _)))
          have hsq_le : (i.1.1 * i.1.2 - j.1.1 * j.1.2) ^ 2 ≤
              (Mt * |i.1.1 - j.1.1| + Ms * |i.1.2 - j.1.2|) ^ 2 := by
            nlinarith [sq_abs (i.1.1 * i.1.2 - j.1.1 * j.1.2),
              abs_nonneg (i.1.1 * i.1.2 - j.1.1 * j.1.2), abs_nonneg (i.1.1 - j.1.1),
              abs_nonneg (i.1.2 - j.1.2)]
          rw [← mul_assoc]
          refine (mul_le_mul_of_nonneg_left hsq_le
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (ha_nn i j))).trans_eq ?_
          have hsq_r := Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (ha_nn i j))
          calc (1 / 2) * a i j * (Mt * |i.1.1 - j.1.1| + Ms * |i.1.2 - j.1.2|) ^ 2
              = (Real.sqrt ((1 / 2) * a i j)) ^ 2 *
                  (Mt * |i.1.1 - j.1.1| + Ms * |i.1.2 - j.1.2|) ^ 2 := by rw [hsq_r]
            _ = (Mt * (Real.sqrt ((1 / 2) * a i j) * |i.1.1 - j.1.1|) +
                  Ms * (Real.sqrt ((1 / 2) * a i j) * |i.1.2 - j.1.2|)) ^ 2 := by ring
        · refine Finset.sum_le_sum fun i _ ↦ ?_
          dsimp only [U, V, Sum.elim_inr]
          have habs : |i.1.1 * i.1.2| ≤ Mt * |i.1.1| + Ms * |i.1.2| := by
            rw [abs_mul]
            linarith [mul_le_mul_of_nonneg_right (hMt_bound i) (abs_nonneg i.1.1),
              mul_nonneg hMs_nn (abs_nonneg i.1.2)]
          have hsq_le : (i.1.1 * i.1.2) ^ 2 ≤ (Mt * |i.1.1| + Ms * |i.1.2|) ^ 2 := by
            nlinarith [sq_abs (i.1.1 * i.1.2), abs_nonneg (i.1.1 * i.1.2), abs_nonneg i.1.1,
              abs_nonneg i.1.2]
          refine (mul_le_mul_of_nonneg_left hsq_le (hr_nn i)).trans_eq ?_
          have hsq_r := Real.sq_sqrt (hr_nn i)
          calc r i * (Mt * |i.1.1| + Ms * |i.1.2|) ^ 2
              = (Real.sqrt (r i)) ^ 2 * (Mt * |i.1.1| + Ms * |i.1.2|) ^ 2 := by rw [hsq_r]
            _ = (Mt * (Real.sqrt (r i) * |i.1.1|) + Ms * (Real.sqrt (r i) * |i.1.2|)) ^ 2 := by ring
      have hexp_UV : ∑ k : (S × S) ⊕ S, (Mt * U k + Ms * V k) ^ 2 =
          Mt ^ 2 * Ns ^ 2 + 2 * Mt * Ms * ∑ k : (S × S) ⊕ S, U k * V k + Ms ^ 2 * Nt ^ 2 := by
        have hterm (k : (S × S) ⊕ S) :
            (Mt * U k + Ms * V k) ^ 2 =
              Mt ^ 2 * U k ^ 2 + 2 * Mt * Ms * (U k * V k) + Ms ^ 2 * V k ^ 2 := by
          ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hU_sq, hV_sq]
      have hfinal : (1 / 2) * ∑ i : S, ∑ j : S, a i j * (i.1.1 * i.1.2 - j.1.1 * j.1.2) ^ 2 +
          ∑ i : S, r i * (i.1.1 * i.1.2) ^ 2 ≤ (Mt * Ns + Ms * Nt) ^ 2 := by
        nlinarith [hst_le, hexp_UV, hcs_UV, mul_nonneg hMt_nn hMs_nn]
      exact Real.sqrt_le_iff.mpr ⟨add_nonneg (mul_nonneg hMt_nn hNs_nn)
        (mul_nonneg hMs_nn hNt_nn), hfinal⟩
    · rw [not_nonempty_iff] at hS
      simp

private lemma clampedSimpleApprox (f : Lp ℝ 2 μ) (hf_top : MemLp (f : X → ℝ) ⊤ μ) (n : ℕ) :
    ∃ s : SimpleFunc X ℝ, MemLp s 2 μ ∧
      (∀ x : X, |s x| ≤ (eLpNorm (f : X → ℝ) ⊤ μ).toReal) ∧
      ∀ᵐ x ∂μ, |s x - f x| ≤
        |SimpleFunc.approxOn (f : X → ℝ) (Lp.stronglyMeasurable f).measurable
          (Set.range (f : X → ℝ) ∪ {0}) 0 (Or.inr rfl) n x - f x| := by
  set M := (eLpNorm (f : X → ℝ) ⊤ μ).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  let s₀ := SimpleFunc.approxOn (f : X → ℝ) (Lp.stronglyMeasurable f).measurable
    (Set.range (f : X → ℝ) ∪ {0}) 0 (Or.inr rfl) n
  let s := s₀.map (fun r ↦ max (-M) (min M r))
  have hs_abs (x : X) : |s x| ≤ M := by
    change |max (-M) (min M (s₀ x))| ≤ M
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hs_dist : ∀ᵐ x ∂μ, |s x - f x| ≤ |s₀ x - f x| := by
    filter_upwards [ae_abs_le_eLpNorm_top hf_top] with x hx
    rw [abs_le] at hx
    change |max (-M) (min M (s₀ x)) - f x| ≤ |s₀ x - f x|
    rcases le_total (s₀ x) (-M) with h1 | h1
    · rw [min_eq_right (h1.trans (by linarith)), max_eq_left h1, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rcases le_total M (s₀ x) with h2 | h2
      · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_right h2, max_eq_right h1]
  have hs_memLp : MemLp s 2 μ := by
    have hs₀_mem := SimpleFunc.memLp_approxOn_range (Lp.stronglyMeasurable f).measurable
      (Lp.memLp f) n
    refine MemLp.of_le_mul (c := 1) hs₀_mem s.aestronglyMeasurable ?_
    filter_upwards [ae_abs_le_eLpNorm_top hf_top] with x hx
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    change |max (-M) (min M (s₀ x))| ≤ |s₀ x|
    rcases le_total 0 (s₀ x) with h0 | h0
    · rw [max_eq_right (le_trans (by linarith) (le_min hM h0)), abs_of_nonneg (le_min hM h0),
        abs_of_nonneg h0]
      exact min_le_right _ _
    · rw [min_eq_right (h0.trans hM), abs_of_nonpos h0,
        abs_of_nonpos (max_le (by linarith) h0)]
      have := le_max_right (-M) (s₀ x)
      linarith
  exact ⟨s, hs_memLp, hs_abs, hs_dist⟩

private lemma tendsto_clampedSimpleApprox (f : Lp ℝ 2 μ) (hf_top : MemLp (f : X → ℝ) ⊤ μ) :
    ∃ s : ℕ → SimpleFunc X ℝ, ∃ hs : ∀ n, MemLp (s n) 2 μ,
      (∀ n x, |s n x| ≤ (eLpNorm (f : X → ℝ) ⊤ μ).toReal) ∧
      Tendsto (fun n ↦ (hs n).toLp (s n)) atTop (𝓝 f) := by
  choose s hs habs hdist using clampedSimpleApprox f hf_top
  refine ⟨s, hs, habs, ?_⟩
  let hs₀ (n : ℕ) := SimpleFunc.memLp_approxOn_range (Lp.stronglyMeasurable f).measurable
    (Lp.memLp f) n
  have ht0 := SimpleFunc.tendsto_approxOn_range_Lp (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (Lp.stronglyMeasurable f).measurable (Lp.memLp f)
  rw [Lp.toLp_coeFn] at ht0
  rw [Metric.tendsto_atTop] at ht0 ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ht0 ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN n hn
  rw [dist_eq_norm, Lp.norm_def] at h1 ⊢
  have hle : eLpNorm (((hs n).toLp (s n) - f : Lp ℝ 2 μ) : X → ℝ) 2 μ ≤
      eLpNorm ((hs₀ n).toLp _ - f : Lp ℝ 2 μ) 2 μ := by
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Lp.coeFn_sub ((hs n).toLp (s n)) f, (hs n).coeFn_toLp,
      Lp.coeFn_sub ((hs₀ n).toLp _) f, (hs₀ n).coeFn_toLp, hdist n] with x h1' h2' h3' h4' hd
    rw [h1', Pi.sub_apply, h2', h3', Pi.sub_apply, h4', Real.norm_eq_abs, Real.norm_eq_abs]
    exact hd
  exact (ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) hle).trans_lt h1

namespace DirichletForm

/-- **Kadison–Schwarz inequality** for the normalized resolvent `β • Q.resolvent hβ`:
`(β • Q.resolvent hβ f) x ^ 2 ≤ (β • Q.resolvent hβ f2) x` almost everywhere whenever
`f ∈ L²(μ) ∩ L^∞(μ)` and `f2 = f ^ 2` almost everywhere. -/
theorem kadison_schwarz_smul_resolvent (Q : DirichletForm μ) {β : ℝ} (hβ : 0 < β)
    {f f2 : Lp ℝ 2 μ} (hf_top : MemLp (f : X → ℝ) ⊤ μ)
    (hf2_ae : (f2 : X → ℝ) =ᵐ[μ] fun x ↦ f x ^ 2) :
    ∀ᵐ x ∂μ, (β • Q.resolvent hβ f) x ^ 2 ≤ (β • Q.resolvent hβ f2) x := by
  obtain ⟨s, hs, habs, hs_lim⟩ := tendsto_clampedSimpleApprox f hf_top
  let M := (eLpNorm (f : X → ℝ) ⊤ μ).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  let s2Lp (n : ℕ) : Lp ℝ 2 μ :=
    ((hs n).fun_mul (SimpleFunc.memLp_top (s n) μ) : MemLp _ 2 μ).toLp (fun x ↦ s n x * s n x)
  have hs2_lim : Tendsto s2Lp atTop (𝓝 f2) := by
    rw [Metric.tendsto_atTop] at hs_lim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hs_lim (ε / (2 * M + 1)) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_lt := hN n hn
    rw [dist_eq_norm, Lp.norm_def] at hn_lt ⊢
    have hae_bd : ∀ᵐ x ∂μ, |(s2Lp n - f2) x| ≤ (2 * M) * |((hs n).toLp (s n) - f) x| := by
      filter_upwards [Lp.coeFn_sub (s2Lp n) f2,
        ((hs n).fun_mul (SimpleFunc.memLp_top (s n) μ) : MemLp _ 2 μ).coeFn_toLp,
        hf2_ae, Lp.coeFn_sub ((hs n).toLp (s n)) f, (hs n).coeFn_toLp,
        ae_abs_le_eLpNorm_top hf_top] with x h1 h2 h3 h4 h5 hfx
      rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply, h5]
      have hdiff : s n x * s n x - f x ^ 2 = (s n x + f x) * (s n x - f x) := by ring
      rw [hdiff, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact (abs_add_le _ _).trans (by linarith [habs n x])
    have heLp : eLpNorm ((s2Lp n - f2 : Lp ℝ 2 μ) : X → ℝ) 2 μ ≤
        ENNReal.ofReal (2 * M) * eLpNorm (((hs n).toLp (s n) - f : Lp ℝ 2 μ) : X → ℝ) 2 μ := by
      rw [← Real.eNorm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * M), ← eLpNorm_const_smul]
      refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
      filter_upwards [hae_bd] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * M)]
      exact hx
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) heLp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
    calc (eLpNorm ((s2Lp n - f2 : Lp ℝ 2 μ) : X → ℝ) 2 μ).toReal
        ≤ (2 * M) * (eLpNorm (((hs n).toLp (s n) - f : Lp ℝ 2 μ) : X → ℝ) 2 μ).toReal := htr
      _ ≤ (2 * M) * (ε / (2 * M + 1)) := mul_le_mul_of_nonneg_left hn_lt.le (by positivity)
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  have hTs_lim : Tendsto (fun n ↦ β • Q.resolvent hβ ((hs n).toLp (s n))) atTop
      (𝓝 (β • Q.resolvent hβ f)) :=
    (β • Q.resolvent hβ).continuous.continuousAt.tendsto.comp hs_lim
  have hTs2_lim : Tendsto (fun n ↦ β • Q.resolvent hβ (s2Lp n)) atTop
      (𝓝 (β • Q.resolvent hβ f2)) :=
    (β • Q.resolvent hβ).continuous.continuousAt.tendsto.comp hs2_lim
  obtain ⟨φ, hφ_mono, hae1⟩ := (tendstoInMeasure_of_tendsto_Lp hTs_lim).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ_mono, hae2⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hTs2_lim.comp hφ_mono.tendsto_atTop)).exists_seq_tendsto_ae
  have hall_ks : ∀ᵐ x ∂μ, ∀ k : ℕ,
      (β • Q.resolvent hβ ((hs (φ (ψ k))).toLp (s (φ (ψ k))))) x ^ 2 ≤
        (β • Q.resolvent hβ (s2Lp (φ (ψ k)))) x := ae_all_iff.mpr fun k ↦
    (simpleFunc_leibniz_and_kadison (β • Q.resolvent hβ)
      (fun u v ↦ by
        simp only [smul_apply, inner_smul_left, inner_smul_right,
          starRingEnd_apply, star_trivial, Q.inner_resolvent_comm hβ u v])
      (fun g hg0 hg1 ↦ Q.resolvent_subMarkov hβ hg0 hg1)
      (s (φ (ψ k))) (s (φ (ψ k))) (hs _) (hs _) (habs _) (habs _)).1
  filter_upwards [hae1, hae2, hall_ks] with x hx1 hx2 hks
  have hx1' : Tendsto (fun k ↦ (β • Q.resolvent hβ ((hs (φ (ψ k))).toLp (s (φ (ψ k))))) x ^ 2)
      atTop (𝓝 ((β • Q.resolvent hβ f) x ^ 2)) :=
    (hx1.comp hψ_mono.tendsto_atTop).pow 2
  exact le_of_tendsto_of_tendsto hx1' hx2 (Eventually.of_forall hks)

private lemma sqrt_approxForm_mul_le (Q : DirichletForm μ) {β : ℝ} (hβ : 0 < β)
    {f g fg : Lp ℝ 2 μ} (hf_top : MemLp (f : X → ℝ) ⊤ μ) (hg_top : MemLp (g : X → ℝ) ⊤ μ)
    (hfg_ae : (fg : X → ℝ) =ᵐ[μ] fun x ↦ f x * g x) :
    Real.sqrt (Q.approxForm hβ fg fg) ≤
      (eLpNorm (g : X → ℝ) ⊤ μ).toReal * Real.sqrt (Q.approxForm hβ f f) +
        (eLpNorm (f : X → ℝ) ⊤ μ).toReal * Real.sqrt (Q.approxForm hβ g g) := by
  obtain ⟨s, hs, habs_s, hs_lim⟩ := tendsto_clampedSimpleApprox f hf_top
  obtain ⟨t, ht, habs_t, ht_lim⟩ := tendsto_clampedSimpleApprox g hg_top
  let Mf := (eLpNorm (f : X → ℝ) ⊤ μ).toReal
  let Mg := (eLpNorm (g : X → ℝ) ⊤ μ).toReal
  have hMf : 0 ≤ Mf := ENNReal.toReal_nonneg
  have hMg : 0 ≤ Mg := ENNReal.toReal_nonneg
  let stLp (n : ℕ) : Lp ℝ 2 μ :=
    ((hs n).fun_mul (SimpleFunc.memLp_top (t n) μ) : MemLp _ 2 μ).toLp (fun x ↦ s n x * t n x)
  have hst_lim : Tendsto stLp atTop (𝓝 fg) := by
    rw [Metric.tendsto_atTop] at hs_lim ht_lim ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hs_lim (ε / (2 * (Mg + 1))) (by positivity)
    obtain ⟨N₂, hN₂⟩ := ht_lim (ε / (2 * (Mf + 1))) (by positivity)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hn1 := hN₁ n ((le_max_left _ _).trans hn)
    have hn2 := hN₂ n ((le_max_right _ _).trans hn)
    rw [dist_eq_norm, Lp.norm_def] at hn1 hn2 ⊢
    have hae_bd : ∀ᵐ x ∂μ, |(stLp n - fg) x| ≤
        Mg * |((hs n).toLp (s n) - f) x| + Mf * |((ht n).toLp (t n) - g) x| := by
      filter_upwards [Lp.coeFn_sub (stLp n) fg,
        ((hs n).fun_mul (SimpleFunc.memLp_top (t n) μ) : MemLp _ 2 μ).coeFn_toLp, hfg_ae,
        Lp.coeFn_sub ((hs n).toLp (s n)) f, (hs n).coeFn_toLp,
        Lp.coeFn_sub ((ht n).toLp (t n)) g, (ht n).coeFn_toLp,
        ae_abs_le_eLpNorm_top hf_top] with x h1 h2 h3 h4 h5 h6 h7 hfx
      rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply, h5, h6, Pi.sub_apply, h7]
      have hdiff :
          s n x * t n x - f x * g x = (s n x - f x) * t n x + f x * (t n x - g x) := by ring
      rw [hdiff]
      exact (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (habs_t n x) (abs_nonneg _))
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hfx (abs_nonneg _)))
    have heLp : eLpNorm ((stLp n - fg : Lp ℝ 2 μ) : X → ℝ) 2 μ ≤
        ENNReal.ofReal Mg * eLpNorm (((hs n).toLp (s n) - f : Lp ℝ 2 μ) : X → ℝ) 2 μ +
          ENNReal.ofReal Mf * eLpNorm (((ht n).toLp (t n) - g : Lp ℝ 2 μ) : X → ℝ) 2 μ := by
      have htri := (eLpNorm_add_le (p := 2) (μ := μ)
        (f := Mg • fun x ↦ ‖((hs n).toLp (s n) - f) x‖)
        (g := Mf • fun x ↦ ‖((ht n).toLp (t n) - g) x‖)) one_le_two
      rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg hMg, abs_of_nonneg hMf,
        eLpNorm_norm, eLpNorm_norm] at htri
      · refine (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_).trans htri
        filter_upwards [hae_bd] with x hx
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
        exact hx.trans (le_abs_self _)
      · exact Lp.aestronglyMeasurable _
      · exact Lp.aestronglyMeasurable _
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _),
       ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)⟩) heLp
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hMg,
      ENNReal.toReal_ofReal hMf] at htr
    have h1 : Mg * (eLpNorm (((hs n).toLp (s n) - f : Lp ℝ 2 μ) : X → ℝ) 2 μ).toReal < ε / 2 := by
      calc Mg * (eLpNorm (((hs n).toLp (s n) - f : Lp ℝ 2 μ) : X → ℝ) 2 μ).toReal
          ≤ Mg * (ε / (2 * (Mg + 1))) := mul_le_mul_of_nonneg_left hn1.le hMg
        _ < ε / 2 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    have h2 : Mf * (eLpNorm (((ht n).toLp (t n) - g : Lp ℝ 2 μ) : X → ℝ) 2 μ).toReal < ε / 2 := by
      calc Mf * (eLpNorm (((ht n).toLp (t n) - g : Lp ℝ 2 μ) : X → ℝ) 2 μ).toReal
          ≤ Mf * (ε / (2 * (Mf + 1))) := mul_le_mul_of_nonneg_left hn2.le hMf
        _ < ε / 2 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    linarith
  have hcont (w : Lp ℝ 2 μ) :
      Tendsto (fun u : Lp ℝ 2 μ ↦ Real.sqrt (Q.approxForm hβ u u)) (𝓝 w)
        (𝓝 (Real.sqrt (Q.approxForm hβ w w))) := by
    refine Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (Tendsto.inner
        (tendsto_id.sub (β • Q.resolvent hβ).continuous.continuousAt.tendsto) tendsto_id))
  have hlim_lhs : Tendsto (fun n ↦ Real.sqrt (Q.approxForm hβ (stLp n) (stLp n))) atTop
      (𝓝 (Real.sqrt (Q.approxForm hβ fg fg))) :=
    (hcont fg).comp hst_lim
  have hlim_rhs : Tendsto (fun n ↦
      Mg * Real.sqrt (Q.approxForm hβ ((hs n).toLp (s n)) ((hs n).toLp (s n))) +
        Mf * Real.sqrt (Q.approxForm hβ ((ht n).toLp (t n)) ((ht n).toLp (t n)))) atTop
      (𝓝 (Mg * Real.sqrt (Q.approxForm hβ f f) + Mf * Real.sqrt (Q.approxForm hβ g g))) :=
    (tendsto_const_nhds.mul ((hcont f).comp hs_lim)).add
      (tendsto_const_nhds.mul ((hcont g).comp ht_lim))
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun n ↦ ?_)
  have hstep := (simpleFunc_leibniz_and_kadison (β • Q.resolvent hβ)
    (fun u v ↦ by
      simp only [smul_apply, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, Q.inner_resolvent_comm hβ u v])
    (fun w hw0 hw1 ↦ Q.resolvent_subMarkov hβ hw0 hw1)
    (s n) (t n) (hs n) (ht n) (habs_s n) (habs_t n)).2
  dsimp only [approxForm]
  simp only [Real.sqrt_mul hβ.le, smul_apply] at hstep ⊢
  nlinarith [Real.sqrt_nonneg β, hstep]

private lemma sqrt_approxForm_mul_bound (Q : DirichletForm μ) {f g fg : Lp ℝ 2 μ}
    (hf : f ∈ Q.domain) (hg : g ∈ Q.domain)
    (hf_top : MemLp (f : X → ℝ) ⊤ μ) (hg_top : MemLp (g : X → ℝ) ⊤ μ)
    (hfg_ae : (fg : X → ℝ) =ᵐ[μ] fun x ↦ f x * g x) (t : {β : ℝ // 0 < β}) :
    Real.sqrt (Q.approxForm t.2 fg fg) ≤
      (eLpNorm (g : X → ℝ) ⊤ μ).toReal * Real.sqrt (Q.form ⟨f, hf⟩ ⟨f, hf⟩) +
        (eLpNorm (f : X → ℝ) ⊤ μ).toReal * Real.sqrt (Q.form ⟨g, hg⟩ ⟨g, hg⟩) := by
  have h1 := Q.sqrt_approxForm_mul_le t.2 hf_top hg_top hfg_ae
  have h2 := Real.sqrt_le_sqrt (Q.approxForm_le_form t.2 ⟨f, hf⟩)
  have h3 := Real.sqrt_le_sqrt (Q.approxForm_le_form t.2 ⟨g, hg⟩)
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (g : X → ℝ) ⊤ μ),
    ENNReal.toReal_nonneg (a := eLpNorm (f : X → ℝ) ⊤ μ)]

/-- **Fukushima–Oshima–Takeda Theorem 1.4.2 (algebra property)**: if `f, g ∈ Q.domain` are both
essentially bounded (`MemLp _ ⊤ μ`), then any `fg : Lp ℝ 2 μ` agreeing almost everywhere with
`fun x ↦ f x * g x` belongs to `Q.domain`. -/
theorem mul_mem_of_memLp_top (Q : DirichletForm μ) {f g fg : Lp ℝ 2 μ}
    (hf : f ∈ Q.domain) (hg : g ∈ Q.domain)
    (hf_top : MemLp (f : X → ℝ) ⊤ μ) (hg_top : MemLp (g : X → ℝ) ⊤ μ)
    (hfg_ae : (fg : X → ℝ) =ᵐ[μ] fun x ↦ f x * g x) : fg ∈ Q.domain := by
  rw [Q.mem_domain_iff_bddAbove_approxForm]
  let M := ((eLpNorm (g : X → ℝ) ⊤ μ).toReal * Real.sqrt (Q.form ⟨f, hf⟩ ⟨f, hf⟩) +
    (eLpNorm (f : X → ℝ) ⊤ μ).toReal * Real.sqrt (Q.form ⟨g, hg⟩ ⟨g, hg⟩)) ^ 2
  refine ⟨M, ?_⟩
  rintro _ ⟨t, rfl⟩
  have h4 := Q.sqrt_approxForm_mul_bound hf hg hf_top hg_top hfg_ae t
  have hsq : Real.sqrt (Q.approxForm t.2 fg fg) ^ 2 ≤ M := by
    nlinarith [Real.sqrt_nonneg (Q.approxForm t.2 fg fg)]
  rwa [Real.sq_sqrt (Q.approxForm_nonneg t.2 fg)] at hsq

/-- **Fukushima–Oshima–Takeda Theorem 1.4.2 (Leibniz square-root inequality)**: for
`f, g ∈ Q.domain ∩ L^∞(μ)`,
`√Q(fg, fg) ≤ ‖g‖_{L^∞} √Q(f, f) + ‖f‖_{L^∞} √Q(g, g)`. -/
theorem sqrt_form_mul_le (Q : DirichletForm μ) {f g fg : Lp ℝ 2 μ}
    (hf : f ∈ Q.domain) (hg : g ∈ Q.domain)
    (hf_top : MemLp (f : X → ℝ) ⊤ μ) (hg_top : MemLp (g : X → ℝ) ⊤ μ)
    (hfg_ae : (fg : X → ℝ) =ᵐ[μ] fun x ↦ f x * g x)
    (hfg : fg ∈ Q.domain := Q.mul_mem_of_memLp_top hf hg hf_top hg_top hfg_ae) :
    Real.sqrt (Q.form ⟨fg, hfg⟩ ⟨fg, hfg⟩) ≤
      (eLpNorm (g : X → ℝ) ⊤ μ).toReal * Real.sqrt (Q.form ⟨f, hf⟩ ⟨f, hf⟩) +
        (eLpNorm (f : X → ℝ) ⊤ μ).toReal * Real.sqrt (Q.form ⟨g, hg⟩ ⟨g, hg⟩) :=
  le_of_tendsto
    (Real.continuous_sqrt.continuousAt.tendsto.comp (Q.tendsto_approxForm_self ⟨fg, hfg⟩))
    (Eventually.of_forall (Q.sqrt_approxForm_mul_bound hf hg hf_top hg_top hfg_ae))

/-- Square stability on `Q.domain ∩ L^∞(μ)`: if `f ∈ Q.domain` is essentially bounded, then any
`f2 : Lp ℝ 2 μ` agreeing almost everywhere with `fun x ↦ f x ^ 2` belongs to `Q.domain`. -/
theorem sq_mem_of_memLp_top (Q : DirichletForm μ) {f f2 : Lp ℝ 2 μ}
    (hf : f ∈ Q.domain) (hf_top : MemLp (f : X → ℝ) ⊤ μ)
    (hf2_ae : (f2 : X → ℝ) =ᵐ[μ] fun x ↦ f x ^ 2) : f2 ∈ Q.domain :=
  Q.mul_mem_of_memLp_top hf hf hf_top hf_top
    (hf2_ae.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx, sq])

end DirichletForm

end AlgebraProperty

end Analysis
