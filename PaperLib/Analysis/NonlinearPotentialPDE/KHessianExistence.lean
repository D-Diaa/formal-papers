/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianCollar
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import PaperLib.Analysis.NonlinearPotentialPDE.BallHessianSolver
import PaperLib.Analysis.NonlinearPotentialPDE.HessianConeAlgebra
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianApprox
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianBarrier
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianComparison
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianPerron
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianSubharmonic
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianVague
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianWolff
import PaperLib.Analysis.NonlinearPotentialPDE.PerronSubadditivity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# $k$-Hessian Dirichlet Existence for $L^s$ Densities and Combined Measure Data

Establishes existence of weak $k$-Hessian Dirichlet solutions (`TauCeti.PDE.IsKHessianDirichletSol`)
on bounded uniformly $(k - 1)$-convex $C^2$ domains $\Omega \subseteq \mathbb{R}^N$
($1 \le k \le N$) for nonnegative $L^s(\Omega)$ density measures $(g\,dx)|_\Omega$ in the sharp
range $s \ge 1$ and $s > N / (2k)$ (covering $s > N / (2k)$ when $2k \le N$ and every $s \ge 1$,
including $s = 1$, when $N < 2k$), together with combined existence and Phuc–Verbitsky comparison
for sums $\nu + (g\,dx)|_\Omega$ of a finite compactly supported measure $\nu$ and an $L^s(\Omega)$
density.

The proof combines:
1. The (under standard Lean axioms) uniform $L^\infty$ truncated Wolff potential bound for
   $L^s(\Omega)$ densities
   (`PaperLib.Analysis.NonlinearPotentialPDE.truncatedWolffPotential_withDensity_le_of_memLp`).
2. $L^s(\Omega)$ approximation by nonnegative continuous functions with uniform tail decay
   $\sup_m \|(h_m - M)_+\|_{L^s(\Omega)} \to 0$ as $M \to \infty$.
3. standard Lean axioms Perron and ball subadditive lower bounds
   (`TauCeti.PDE.perronSol_add_le_of_le_add`,
   `TauCeti.PDE.isBallKHessianSol_subadd_ball_lower_bound`) yielding uniform global equicontinuity
   of the Perron approximants on $\overline{\Omega}$, Arzelà–Ascoli uniform extraction, and
   Trudinger–Wang measure-limit transfer.
4. Combination with `TauCeti.PDE.exists_kHessianDirichletSol_of_compact_support` and (Lean with
   standard axioms)
   `TauCeti.PDE.phucVerbitsky_kHessianComparison`.

## Main declarations

* `TauCeti.PDE.exists_kHessianDirichletSol_of_memLp` (`@[megatheorem_corollary]`): Dirichlet
  existence for nonnegative $g \in L^s(\Omega)$ with $s \ge 1$ and $s > N / (2k)$.
* `TauCeti.PDE.exists_kHessianDirichletSol_of_compact_support_add_memLp`
  (`@[megatheorem_corollary]`): Dirichlet existence for $\nu + (g\,dx)|_\Omega$ with finite
  compactly supported $\nu$ and $g \in L^s(\Omega)$.
* `TauCeti.PDE.phucVerbitsky_kHessianComparison_of_compact_support_add_memLp`
  (`@[megatheorem_corollary]`): Phuc–Verbitsky additive-measure comparison for any measure
  dominated on $\Omega$ by $\nu_0 + (g\,dx)|_\Omega$.
-/

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped CompactlySupported ContDiff ENNReal NNReal

namespace TauCeti.PDE

section KHessianExistence

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### 1. standard Lean axioms $L^s$ Continuous Approximation, Uniform Tail Decay, and Vague
Convergence -/

private lemma exists_continuous_nonneg_approx_memLp {Ω : Set E} (hΩ : IsOpen Ω)
    {g : E → ℝ} {s : ℝ} (hg_nn : ∀ x ∈ Ω, 0 ≤ g x)
    (hg_lp : MemLp g (ENNReal.ofReal s) (volume.restrict Ω)) :
    ∃ hSeq : ℕ → E → ℝ,
      (∀ m, Continuous (hSeq m)) ∧
      (∀ m x, 0 ≤ hSeq m x) ∧
      Tendsto (fun m ↦ eLpNorm (fun x ↦ hSeq m x - g x) (ENNReal.ofReal s) (volume.restrict Ω))
        atTop (𝓝 0) := by
  have hg_ind : MemLp (Ω.indicator g) (ENNReal.ofReal s) volume :=
    (memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr hg_lp
  have happrox : ∀ m : ℕ, ∃ h₀ : E → ℝ,
      eLpNorm (Ω.indicator g - h₀) (ENNReal.ofReal s) volume ≤
        ENNReal.ofReal (1 / ((m : ℝ) + 1)) ∧ Continuous h₀ := fun m ↦ by
    obtain ⟨h₀, _, hle, hcont, _⟩ := hg_ind.exists_hasCompactSupport_eLpNorm_sub_le
      ENNReal.ofReal_ne_top
      (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))).ne'
    exact ⟨h₀, hle, hcont⟩
  choose h₀Seq hh₀_le hh₀_cont using happrox
  let hSeq : ℕ → E → ℝ := fun m x ↦ max (h₀Seq m x) 0
  have hh_cont : ∀ m, Continuous (hSeq m) := fun m ↦ (hh₀_cont m).max continuous_const
  refine ⟨hSeq, hh_cont, fun m x ↦ le_max_right _ _, ?_⟩
  have hle : ∀ m : ℕ,
      eLpNorm (fun x ↦ hSeq m x - g x) (ENNReal.ofReal s) (volume.restrict Ω) ≤
        ENNReal.ofReal (1 / ((m : ℝ) + 1)) := fun m ↦ by
    have hpt : ∀ᵐ x ∂(volume.restrict Ω), ‖hSeq m x - g x‖ ≤ ‖(Ω.indicator g - h₀Seq m) x‖ := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      simp only [Pi.sub_apply, indicator_of_mem hx, Real.norm_eq_abs, hSeq]
      have hgx : 0 ≤ g x := hg_nn x hx
      rcases le_total (h₀Seq m x) 0 with hneg | hpos
      · rw [max_eq_right hneg, zero_sub, abs_neg, abs_of_nonneg hgx]
        rw [abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left hpos, abs_sub_comm]
    calc eLpNorm (fun x ↦ hSeq m x - g x) (ENNReal.ofReal s) (volume.restrict Ω)
        ≤ eLpNorm (Ω.indicator g - h₀Seq m) (ENNReal.ofReal s) (volume.restrict Ω) :=
          eLpNorm_mono_ae ((hh_cont m).aestronglyMeasurable.sub hg_lp.aestronglyMeasurable) hpt
      _ ≤ eLpNorm (Ω.indicator g - h₀Seq m) (ENNReal.ofReal s) volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) := hh₀_le m
  have hlim_rhs : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      h1.congr fun m ↦ (one_div _).symm
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
    (fun _ ↦ zero_le) hle

private lemma exists_cutoff_eLpNorm_tail_le {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {g : E → ℝ} {s : ℝ} (hs1 : 1 ≤ s)
    (hg_nn : ∀ x ∈ Ω, 0 ≤ g x) (hg_lp : MemLp g (ENNReal.ofReal s) (volume.restrict Ω))
    {hSeq : ℕ → E → ℝ} (hh_cont : ∀ m, Continuous (hSeq m))
    (hh_lim : Tendsto (fun m ↦ eLpNorm (fun x ↦ hSeq m x - g x) (ENNReal.ofReal s)
      (volume.restrict Ω)) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ m : ℕ,
      (eLpNorm (fun x ↦ max (hSeq m x - M) 0) (ENNReal.ofReal s) (volume.restrict Ω)).toReal ≤
        η := by
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hs_ne0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs_pos).ne'
  have hs_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hs1
  -- Step 1: `eLpNorm (max (g - M) 0) → 0` as `M → ∞` by dominated convergence
  have htail_g_lim : Tendsto
      (fun M : ℕ ↦ ∫⁻ x in Ω, ‖max (g x - (M : ℝ)) 0‖ₑ ^ s ∂volume) atTop (𝓝 0) := by
    have hdom_lt : ∫⁻ x in Ω, ‖g x‖ₑ ^ s ∂volume ≠ ⊤ := by
      have h1 : eLpNorm g (ENNReal.ofReal s) (volume.restrict Ω) < ⊤ := hg_lp
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs_ne0 ENNReal.ofReal_ne_top
        hg_lp.aestronglyMeasurable, ENNReal.toReal_ofReal hs_pos.le] at h1
      intro htop
      rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at h1
      exact lt_irrefl ⊤ h1
    have hlim0 : (0 : ℝ≥0∞) = ∫⁻ _ in Ω, (0 : ℝ≥0∞) ∂volume := by simp
    rw [hlim0]
    refine tendsto_lintegral_of_dominated_convergence' (fun x ↦ ‖g x‖ₑ ^ s)
      (fun M ↦ ((hg_lp.aestronglyMeasurable.sub
        (aestronglyMeasurable_const (b := (M : ℝ)))).sup
          (aestronglyMeasurable_const (b := (0 : ℝ)))).eNorm.pow_const s)
      (fun M ↦ ?_) hdom_lt ?_
    · filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      refine ENNReal.rpow_le_rpow ?_ hs_pos.le
      rw [Real.eNorm_eq_ofReal (le_max_right _ _), Real.eNorm_eq_ofReal (hg_nn x hx)]
      exact ENNReal.ofReal_le_ofReal
        (max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (hg_nn x hx))
    · filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨M₀, hM₀⟩ := exists_nat_ge (g x)
      refine eventually_atTop.mpr ⟨M₀, fun M hM ↦ ?_⟩
      dsimp only
      have hle : g x - (M : ℝ) ≤ 0 := by
        have : (M₀ : ℝ) ≤ M := Nat.cast_le.mpr hM
        linarith
      rw [max_eq_right hle, eNorm_zero, ENNReal.zero_rpow_of_pos hs_pos]
  have htail_g_eLp : Tendsto
      (fun M : ℕ ↦ eLpNorm (fun x ↦ max (g x - (M : ℝ)) 0) (ENNReal.ofReal s) (volume.restrict Ω))
      atTop (𝓝 0) := by
    have hcont_rpow : Continuous (fun t : ℝ≥0∞ ↦ t ^ (1 / s)) :=
      ENNReal.continuous_rpow_const
    have hlim' := (hcont_rpow.tendsto 0).comp htail_g_lim
    rw [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity)] at hlim'
    refine hlim'.congr fun M ↦ ?_
    have haesm_M : AEStronglyMeasurable (fun x ↦ max (g x - (M : ℝ)) 0) (volume.restrict Ω) :=
      (hg_lp.aestronglyMeasurable.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs_ne0 ENNReal.ofReal_ne_top haesm_M,
      ENNReal.toReal_ofReal hs_pos.le]
  -- Step 2: Pick `M₀` for `g` and `m₀` for `hSeq m - g`
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (htail_g_eLp.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hη))))
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp
    (hh_lim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hη))))
  -- Step 3: Bound the finitely many `m < m₀` on compact `closure Ω`
  have hcl_comp : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hbm : ∀ m : ℕ, ∃ B : ℝ, ∀ x ∈ closure Ω, |hSeq m x| ≤ B := fun m ↦ by
    obtain ⟨B, hB⟩ := hcl_comp.exists_bound_of_continuousOn (hh_cont m).continuousOn
    exact ⟨B, fun x hx ↦ by simpa only [Real.norm_eq_abs] using hB x hx⟩
  choose Bseq hBseq using hbm
  let M : ℝ := (Finset.range m₀).fold max (max (M₀ : ℝ) 1) Bseq
  have hM_ge_base : max (M₀ : ℝ) 1 ≤ M := by
    have hfold : ∀ t : Finset ℕ, max (M₀ : ℝ) 1 ≤ t.fold max (max (M₀ : ℝ) 1) Bseq := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a s' _ ih => rw [Finset.fold_insert_idem]; exact ih.trans (le_max_right _ _)
    exact hfold (Finset.range m₀)
  have hM_ge_mem : ∀ m < m₀, Bseq m ≤ M := fun m hm ↦ by
    have hfold : ∀ t : Finset ℕ, m ∈ t → Bseq m ≤ t.fold max (max (M₀ : ℝ) 1) Bseq := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a s' _ ih =>
        intro hmem
        rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · exact le_max_left _ _
        · exact (ih hmem').trans (le_max_right _ _)
    exact hfold (Finset.range m₀) (Finset.mem_range.mpr hm)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hM_ge_base)
  have hM_ge_M₀ : (M₀ : ℝ) ≤ M := (le_max_left _ _).trans hM_ge_base
  refine ⟨M, hM_pos, fun m ↦ ?_⟩
  by_cases hm : m < m₀
  · have hzero : (fun x ↦ max (hSeq m x - M) 0) =ᵐ[volume.restrict Ω] (0 : E → ℝ) := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      have h1 : hSeq m x ≤ Bseq m := (abs_le.mp (hBseq m x (subset_closure hx))).2
      have h2 : Bseq m ≤ M := hM_ge_mem m hm
      exact max_eq_right (by linarith)
    have heq :
        eLpNorm (fun x ↦ max (hSeq m x - M) 0) (ENNReal.ofReal s) (volume.restrict Ω) = 0 := by
      rw [eLpNorm_congr_ae hzero, eLpNorm_zero]
    rw [heq, ENNReal.toReal_zero]
    exact hη.le
  · push Not at hm
    have htri : eLpNorm (fun x ↦ max (hSeq m x - M) 0) (ENNReal.ofReal s) (volume.restrict Ω) ≤
        ENNReal.ofReal η := by
      have hpt : ∀ x : E, ‖max (hSeq m x - M) 0‖ ≤
          ‖max (g x - (M₀ : ℝ)) 0 + |hSeq m x - g x|‖ := fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs,
          abs_of_nonneg (add_nonneg (le_max_right _ _) (abs_nonneg _))]
        refine max_le ?_ (add_nonneg (le_max_right _ _) (abs_nonneg _))
        have h1 : g x - (M₀ : ℝ) ≤ max (g x - (M₀ : ℝ)) 0 := le_max_left _ _
        have h2 : hSeq m x - g x ≤ |hSeq m x - g x| := le_abs_self _
        linarith
      have haesm_tail :
          AEStronglyMeasurable (fun x ↦ max (hSeq m x - M) 0) (volume.restrict Ω) :=
        (((hh_cont m).sub continuous_const).max continuous_const).aestronglyMeasurable
      have hadd := eLpNorm_add_le
        (f := fun x ↦ max (g x - (M₀ : ℝ)) 0) (g := fun x ↦ |hSeq m x - g x|)
        (μ := volume.restrict Ω) hs_ge1
      have habs_eq : eLpNorm (fun x ↦ |hSeq m x - g x|) (ENNReal.ofReal s) (volume.restrict Ω) =
          eLpNorm (fun x ↦ hSeq m x - g x) (ENNReal.ofReal s) (volume.restrict Ω) := by
        simpa only [Real.norm_eq_abs] using eLpNorm_norm (fun x ↦ hSeq m x - g x)
          ((hh_cont m).aestronglyMeasurable.sub hg_lp.aestronglyMeasurable) (p := ENNReal.ofReal s)
      calc eLpNorm (fun x ↦ max (hSeq m x - M) 0) (ENNReal.ofReal s) (volume.restrict Ω)
          ≤ eLpNorm ((fun x ↦ max (g x - (M₀ : ℝ)) 0) + (fun x ↦ |hSeq m x - g x|))
              (ENNReal.ofReal s) (volume.restrict Ω) := eLpNorm_mono haesm_tail hpt
        _ ≤ eLpNorm (fun x ↦ max (g x - (M₀ : ℝ)) 0) (ENNReal.ofReal s) (volume.restrict Ω) +
              eLpNorm (fun x ↦ |hSeq m x - g x|) (ENNReal.ofReal s) (volume.restrict Ω) := hadd
        _ = eLpNorm (fun x ↦ max (g x - (M₀ : ℝ)) 0) (ENNReal.ofReal s) (volume.restrict Ω) +
              eLpNorm (fun x ↦ hSeq m x - g x) (ENNReal.ofReal s) (volume.restrict Ω) := by
            rw [habs_eq]
        _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) :=
            add_le_add (hM₀ M₀ le_rfl).le (hm₀ m hm).le
        _ = ENNReal.ofReal η := by
            rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves]
    exact ENNReal.toReal_le_of_le_ofReal hη.le htri

private lemma tendstoVaguelyOn_of_tendsto_eLpNorm {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {g : E → ℝ} {s : ℝ} (hs1 : 1 ≤ s)
    (hg_nn : ∀ x ∈ Ω, 0 ≤ g x) (hg_lp : MemLp g (ENNReal.ofReal s) (volume.restrict Ω))
    {hSeq : ℕ → E → ℝ} (hh_cont : ∀ m, Continuous (hSeq m))
    (hh_nn : ∀ m x, 0 ≤ hSeq m x)
    (hh_lim : Tendsto (fun m ↦ eLpNorm (fun x ↦ hSeq m x - g x) (ENNReal.ofReal s)
      (volume.restrict Ω)) atTop (𝓝 0)) :
    TendstoVaguelyOn Ω
      (fun m ↦ (volume.withDensity fun x ↦ ENNReal.ofReal (hSeq m x)).restrict Ω)
      ((volume.withDensity fun x ↦ ENNReal.ofReal (g x)).restrict Ω) := by
  have _ : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  have hs_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hs1
  have hg_int : IntegrableOn g Ω volume := hg_lp.integrable hs_ge1
  have hh_int : ∀ m, IntegrableOn (hSeq m) Ω volume := fun m ↦
    ((hh_cont m).continuousOn.integrableOn_compact hΩ_bdd.isCompact_closure).mono_set subset_closure
  have hl1_enn : Tendsto
      (fun m ↦ eLpNorm (fun x ↦ hSeq m x - g x) 1 (volume.restrict Ω)) atTop (𝓝 0) := by
    have hle : ∀ m, eLpNorm (fun x ↦ hSeq m x - g x) 1 (volume.restrict Ω) ≤
        eLpNorm (fun x ↦ hSeq m x - g x) (ENNReal.ofReal s) (volume.restrict Ω) *
          (volume Ω) ^ (1 - (ENNReal.ofReal s).toReal⁻¹) := fun m ↦ by
      have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
        (f := fun x ↦ hSeq m x - g x) (μ := volume.restrict Ω) hs_ge1 one_pos
      simpa only [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one, one_div] using h1
    have hfin : (volume Ω) ^ (1 - (ENNReal.ofReal s).toReal⁻¹) ≠ ⊤ := by
      refine (ENNReal.rpow_lt_top_of_nonneg ?_ hΩ_bdd.measure_lt_top.ne).ne
      rw [ENNReal.toReal_ofReal (lt_of_lt_of_le zero_lt_one hs1).le]
      have : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
      linarith
    have hrhs : Tendsto (fun m ↦
        eLpNorm (fun x ↦ hSeq m x - g x) (ENNReal.ofReal s) (volume.restrict Ω) *
          (volume Ω) ^ (1 - (ENNReal.ofReal s).toReal⁻¹)) atTop (𝓝 0) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const hh_lim (Or.inr hfin)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun _ ↦ zero_le) hle
  have hl1 : Tendsto (fun m ↦ ∫ x in Ω, |hSeq m x - g x| ∂volume) atTop (𝓝 0) := by
    have heq : ∀ m, ∫ x in Ω, |hSeq m x - g x| ∂volume =
        (eLpNorm (fun x ↦ hSeq m x - g x) 1 (volume.restrict Ω)).toReal := fun m ↦ by
      have haesm : AEStronglyMeasurable (fun x ↦ hSeq m x - g x) (volume.restrict Ω) :=
        (hh_cont m).aestronglyMeasurable.sub hg_lp.aestronglyMeasurable
      rw [eLpNorm_one_eq_lintegral_eNorm haesm,
        ← integral_toReal haesm.aemeasurable.eNorm (Eventually.of_forall fun _ ↦ eNorm_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
    simp_rw [heq]
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl1_enn
  exact tendstoVaguelyOn_withDensity_of_tendsto_setIntegral_abs hΩ.measurableSet
    (fun m x _ ↦ hh_nn m x) hg_nn hh_int hg_int hl1

/-! ### 2. Main $L^s$ and Combined Measure Dirichlet Existence Theorems -/

private lemma exists_kHessianDirichletSol_of_memLp_aux {k : ℕ}
    {Ω : Set E} {μOp : (E → EReal) → Measure E}
    (hk1 : 1 ≤ k) (hkN : k ≤ n + 1) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp)
    {g : E → ℝ} {s : ℝ} (hg_nn : ∀ x ∈ Ω, 0 ≤ g x)
    (hs1 : 1 ≤ s) (hs : ((n + 1 : ℕ) : ℝ) / (2 * (k : ℝ)) < s)
    (hg_lp : MemLp g (ENNReal.ofReal s) (volume.restrict Ω)) :
    ∃ v : E → EReal,
      IsKHessianDirichletSol k Ω μOp
        ((volume.withDensity fun x ↦ ENNReal.ofReal (g x)).restrict Ω) v := by
  classical
  have _ : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
  have hs_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hs1
  have hcl_comp : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  -- Step 1: Global defining function `Ψ` with `F_k[Ψ] ≥ c₀ > 0` on `closure Ω`
  obtain ⟨W₀, Ψ, hW₀_open, hW₀_sub, hΨ_c2, _, hΨ_zero, hΨ_adm⟩ :=
    exists_strict_kSubharmonic_defining hk1 hkN hΩ
  have hFΨ_cont : ContinuousOn (kHessianOp k Ψ) (closure Ω) :=
    (((cont_pvElemSymm k).comp_continuousOn
      (continuousOn_hessianMatrix_of_contDiffOn hW₀_open hΨ_c2.contDiffOn)).mono hW₀_sub).congr
      fun _ _ ↦ kHessianOp_def k Ψ _
  obtain ⟨x_min, hx_min, hx_min_le⟩ :=
    hcl_comp.exists_isMinOn (hΩ.nonempty.mono subset_closure) hFΨ_cont
  set c₀ : ℝ := kHessianOp k Ψ x_min
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]; rw [kHessianOp_def]
    exact ((pv_isStrictKAdm_iff k _).mp (hΨ_adm x_min (hW₀_sub hx_min))).2 k hk1 le_rfl
  -- Step 2: Uniform `L^∞` Wolff bound constant for `R = max (2 * diam Ω) 1`
  let R_wolff : ℝ := max (2 * Metric.diam Ω) 1
  have hR_pos : 0 < R_wolff := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hs_fin : (Module.finrank ℝ E : ℝ) / (2 * (k : ℝ)) < s := by
    simpa only [finrank_euclideanSpace_fin] using hs
  obtain ⟨C_W, hC_W_nn, hC_W⟩ :=
    PaperLib.Analysis.NonlinearPotentialPDE.truncatedWolffPotential_withDensity_le_of_memLp
      hk1 hs1 hs_fin hR_pos
  let K_lpv : ℝ := labutinPhucVerbitskyConstOf (n + 1) k hk1 hkN
  have hK_lpv_nn : 0 ≤ K_lpv := labutinPhucVerbitskyConstOf_nonneg (n + 1) k hk1 hkN
  have hperron_linf : ∀ {f : E → ℝ}, Continuous f → (∀ x, 0 ≤ f x) →
      ∀ x ∈ closure Ω,
        -(K_lpv * (C_W * ((eLpNorm f (ENNReal.ofReal s) (volume.restrict Ω)).toReal) ^
          ((1 : ℝ) / k))) ≤ perronSol k Ω f x := fun {f} hf_cont hf_nn x hx ↦ by
    by_cases hxΩ : x ∈ Ω
    · let νf : Measure E := (volume.withDensity fun y ↦ ENNReal.ofReal (f y)).restrict Ω
      have hf_int : IntegrableOn f Ω volume :=
        (hf_cont.continuousOn.integrableOn_compact hcl_comp).mono_set subset_closure
      have hf_lp : MemLp f (ENNReal.ofReal s) (volume.restrict Ω) := by
        obtain ⟨Bf, hBf⟩ := hcl_comp.exists_bound_of_continuousOn hf_cont.continuousOn
        refine memLp_of_bounded (a := 0) (b := Bf)
          (ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun y hy ↦ ⟨hf_nn y, ?_⟩)
          hf_cont.aestronglyMeasurable _
        exact (Real.le_norm_self _).trans (hBf y (subset_closure hy))
      have hνf_lt : νf Ω < ⊤ := by
        rw [Measure.restrict_apply_self, withDensity_apply _ hΩ.isOpen.measurableSet]
        refine lt_of_le_of_lt (lintegral_mono fun y ↦ ?_) hf_int.2
        rw [Real.eNorm_eq_ofReal (hf_nn y)]
      have hdir : IsKHessianDirichletSol k Ω μOp νf (-(fun y ↦ (perronSol k Ω f y : EReal))) := by
        refine (isKHessianDirichletSol_iff ..).mpr ⟨fun y hy ↦ ?_, ?_, ?_, ?_⟩
        · change (0 : EReal) ≤ -(perronSol k Ω f y : EReal)
          simpa using EReal.neg_le_neg_iff.mpr (EReal.coe_le_coe_iff.mpr
            (perronSol_nonpos hk1 hkN hΩ hf_cont.continuousOn (fun _ _ ↦ hf_nn _)
              (subset_closure hy)))
        · rw [neg_neg]
          exact perronSol_mem_phiKSubharmonic hk1 hkN hΩ hf_cont.continuousOn (fun _ _ ↦ hf_nn _)
        · exact continuousNearBoundaryZero_neg_perronSol hk1 hkN hΩ hf_cont.continuousOn
            (fun _ _ ↦ hf_nn _)
        · rw [neg_neg,
            hTW.restrict_perronSol_eq hk1 hkN hΩ hf_cont.continuousOn (fun _ _ ↦ hf_nn _),
            Measure.restrict_restrict_of_subset le_rfl]
      have hw1 := le_truncatedWolffPotential_restrict_of_labutinPhucVerbitsky
        hk1 hkN hΩ hTW hνf_lt hdir hxΩ
      have hw2 : TauCeti.truncatedWolffPotential (νf.restrict Ω)
            (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) ((n + 1 : ℕ) : ℝ) (2 * Metric.diam Ω) x ≤
          ENNReal.ofReal (C_W * ((eLpNorm f (ENNReal.ofReal s) (volume.restrict Ω)).toReal) ^
            ((1 : ℝ) / k)) := by
        rw [Measure.restrict_restrict_of_subset le_rfl]
        have hw_mem := hC_W Ω hΩ.isOpen.measurableSet f (fun y _ ↦ hf_nn y) hf_lp x
        rw [finrank_euclideanSpace_fin] at hw_mem
        exact (TauCeti.truncatedWolffPotential_mono_radius _ _ _ _ (le_max_left _ _) x).trans
          hw_mem
      have hcomb : ((-(perronSol k Ω f x) : ℝ) : EReal) ≤
          ((ENNReal.ofReal (K_lpv * (C_W *
            ((eLpNorm f (ENNReal.ofReal s) (volume.restrict Ω)).toReal) ^ ((1 : ℝ) / k))) : ℝ≥0∞) :
              EReal) := by
        have h1 : (-(perronSol k Ω f x : EReal)) ≤
            ((ENNReal.ofReal K_lpv * ENNReal.ofReal (C_W *
              ((eLpNorm f (ENNReal.ofReal s) (volume.restrict Ω)).toReal) ^ ((1 : ℝ) / k)) :
                ℝ≥0∞) : EReal) :=
          hw1.trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
            (mul_le_mul_of_nonneg_left hw2 zero_le))
        rwa [← EReal.coe_neg, ← ENNReal.ofReal_mul hK_lpv_nn] at h1
      rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity), EReal.coe_le_coe_iff] at hcomb
      linarith
    · have hxfr : x ∈ frontier Ω := ⟨hx, by rwa [hΩ.isOpen.interior_eq]⟩
      rw [perronSol_eq_zero_frontier hk1 hkN hΩ hf_cont.continuousOn (fun _ _ ↦ hf_nn _) hxfr]
      have hnn : 0 ≤ K_lpv * (C_W * ((eLpNorm f (ENNReal.ofReal s) (volume.restrict Ω)).toReal) ^
          ((1 : ℝ) / k)) := by positivity
      linarith
  -- Step 3: `L^s` approximation `hSeq` and Perron solutions `WSeq`
  obtain ⟨hSeq, hh_cont, hh_nn, hh_lim⟩ :=
    exists_continuous_nonneg_approx_memLp hΩ.isOpen hg_nn hg_lp
  have hν_vague := tendstoVaguelyOn_of_tendsto_eLpNorm hΩ.isOpen hΩ.isBounded hs1 hg_nn hg_lp
    hh_cont hh_nn hh_lim
  let WSeq : ℕ → E → ℝ := fun m ↦ perronSol k Ω (hSeq m)
  have hW_cont : ∀ m, ContinuousOn (WSeq m) (closure Ω) := fun m ↦
    continuousOn_perronSol hk1 hkN hΩ (hh_cont m).continuousOn (fun x _ ↦ hh_nn m x)
  have hW_nonpos : ∀ m, ∀ x ∈ closure Ω, WSeq m x ≤ 0 := fun m _ hx ↦
    perronSol_nonpos hk1 hkN hΩ (hh_cont m).continuousOn (fun x _ ↦ hh_nn m x) hx
  have hW_fr : ∀ m, ∀ x ∈ frontier Ω, WSeq m x = 0 := fun m _ hx ↦
    perronSol_eq_zero_frontier hk1 hkN hΩ (hh_cont m).continuousOn (fun x _ ↦ hh_nn m x) hx
  have hW_phi : ∀ m, (fun x ↦ (WSeq m x : EReal)) ∈ PhiKSubharmonic k Ω := fun m ↦
    perronSol_mem_phiKSubharmonic hk1 hkN hΩ (hh_cont m).continuousOn (fun x _ ↦ hh_nn m x)
  have hW_meas : ∀ m,
      (μOp (fun x ↦ (WSeq m x : EReal))).restrict Ω =
        ((volume.withDensity fun x ↦ ENNReal.ofReal (hSeq m x)).restrict Ω).restrict Ω := fun m ↦ by
    rw [hTW.restrict_perronSol_eq hk1 hkN hΩ (hh_cont m).continuousOn (fun x _ ↦ hh_nn m x),
      Measure.restrict_restrict_of_subset le_rfl]
  -- Step 4: Uniform `L^∞` bound on `closure Ω`
  have hW_bdd : ∃ B : ℝ, ∀ m, ∀ x ∈ closure Ω, |WSeq m x| ≤ B := by
    obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp
      (hh_lim.eventually (gt_mem_nhds (zero_lt_one (α := ℝ≥0∞))))
    have hnorm_le : ∀ m, m₁ ≤ m →
        (eLpNorm (hSeq m) (ENNReal.ofReal s) (volume.restrict Ω)).toReal ≤
          (eLpNorm g (ENNReal.ofReal s) (volume.restrict Ω)).toReal + 1 := fun m hm ↦ by
      have htri : eLpNorm (hSeq m) (ENNReal.ofReal s) (volume.restrict Ω) ≤
          eLpNorm (fun x ↦ hSeq m x - g x) (ENNReal.ofReal s) (volume.restrict Ω) +
            eLpNorm g (ENNReal.ofReal s) (volume.restrict Ω) := by
        have heq : hSeq m = (fun x ↦ hSeq m x - g x) + g := funext fun x ↦ by
          simp only [Pi.add_apply]; ring
        conv_lhs => rw [heq]
        exact eLpNorm_add_le hs_ge1
      have hle2 : eLpNorm (hSeq m) (ENNReal.ofReal s) (volume.restrict Ω) ≤
          ENNReal.ofReal ((eLpNorm g (ENNReal.ofReal s) (volume.restrict Ω)).toReal + 1) := by
        calc eLpNorm (hSeq m) (ENNReal.ofReal s) (volume.restrict Ω)
            ≤ eLpNorm (fun x ↦ hSeq m x - g x) (ENNReal.ofReal s) (volume.restrict Ω) +
                eLpNorm g (ENNReal.ofReal s) (volume.restrict Ω) := htri
          _ ≤ 1 + eLpNorm g (ENNReal.ofReal s) (volume.restrict Ω) :=
              add_le_add (hm₁ m hm).le le_rfl
          _ = ENNReal.ofReal ((eLpNorm g (ENNReal.ofReal s) (volume.restrict Ω)).toReal + 1) := by
              rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,
                ENNReal.ofReal_toReal hg_lp.ne, ENNReal.ofReal_one, add_comm]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle2
    let B_tail : ℝ := K_lpv * (C_W *
      ((eLpNorm g (ENNReal.ofReal s) (volume.restrict Ω)).toReal + 1) ^ ((1 : ℝ) / k))
    have hbm : ∀ m : ℕ, ∃ Bm : ℝ, ∀ x ∈ closure Ω, |WSeq m x| ≤ Bm := fun m ↦ by
      obtain ⟨Bm, hBm⟩ := hcl_comp.exists_bound_of_continuousOn (hW_cont m)
      exact ⟨Bm, fun x hx ↦ by simpa only [Real.norm_eq_abs] using hBm x hx⟩
    choose Bm hBm using hbm
    let B : ℝ := (Finset.range m₁).fold max B_tail Bm
    have hB_tail : B_tail ≤ B := by
      have hfold : ∀ t : Finset ℕ, B_tail ≤ t.fold max B_tail Bm := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simp
        | insert a s' _ ih => rw [Finset.fold_insert_idem]; exact ih.trans (le_max_right _ _)
      exact hfold (Finset.range m₁)
    have hB_head : ∀ m < m₁, Bm m ≤ B := fun m hm ↦ by
      have hfold : ∀ t : Finset ℕ, m ∈ t → Bm m ≤ t.fold max B_tail Bm := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simp
        | insert a s' _ ih =>
          intro hmem
          rw [Finset.fold_insert_idem]
          rcases Finset.mem_insert.mp hmem with rfl | hmem'
          · exact le_max_left _ _
          · exact (ih hmem').trans (le_max_right _ _)
      exact hfold (Finset.range m₁) (Finset.mem_range.mpr hm)
    refine ⟨B, fun m x hx ↦ ?_⟩
    by_cases hm : m < m₁
    · exact (hBm m x hx).trans (hB_head m hm)
    · push Not at hm
      have hlo := hperron_linf (hh_cont m) (hh_nn m) x hx
      have hmono :
          ((eLpNorm (hSeq m) (ENNReal.ofReal s) (volume.restrict Ω)).toReal) ^ ((1 : ℝ) / k) ≤
            ((eLpNorm g (ENNReal.ofReal s) (volume.restrict Ω)).toReal + 1) ^ ((1 : ℝ) / k) :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg (hnorm_le m hm) (by positivity)
      have hle_B : -B ≤ WSeq m x := by
        have h1 :
            K_lpv * (C_W * ((eLpNorm (hSeq m) (ENNReal.ofReal s) (volume.restrict Ω)).toReal) ^
              ((1 : ℝ) / k)) ≤ B_tail :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono hC_W_nn) hK_lpv_nn
        linarith
      rw [abs_of_nonpos (hW_nonpos m x hx)]
      linarith
  obtain ⟨B₀, hB₀⟩ := hW_bdd
  let B : ℝ := max B₀ 0
  have hB_nn : 0 ≤ B := le_max_right B₀ 0
  have hW_abs_le : ∀ m, ∀ x ∈ closure Ω, |WSeq m x| ≤ B := fun m x hx ↦
    (hB₀ m x hx).trans (le_max_left B₀ 0)
  -- Helper: given `δ > 0`, pick `M > 0` so `perronSol (max (hSeq m - M) 0) ≥ -δ` uniformly
  have htail_small : ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 < M ∧
      ∀ m, ∀ x ∈ closure Ω, -δ ≤ perronSol k Ω (fun y ↦ max (hSeq m y - M) 0) x := fun δ hδ ↦ by
    let η : ℝ := (δ / (K_lpv * C_W + 1)) ^ (k : ℕ)
    have hη_pos : 0 < η := pow_pos (div_pos hδ (by positivity)) k
    obtain ⟨M, hM_pos, hM⟩ := exists_cutoff_eLpNorm_tail_le hΩ.isOpen hΩ.isBounded hs1 hg_nn hg_lp
      hh_cont hh_lim hη_pos
    refine ⟨M, hM_pos, fun m x hx ↦ ?_⟩
    have hlo : -(K_lpv * (C_W *
        ((eLpNorm (fun y ↦ max (hSeq m y - M) 0) (ENNReal.ofReal s)
          (volume.restrict Ω)).toReal) ^ ((1 : ℝ) / k))) ≤
        perronSol k Ω (fun y ↦ max (hSeq m y - M) 0) x :=
      hperron_linf (f := fun y ↦ max (hSeq m y - M) 0)
        (((hh_cont m).sub continuous_const).max continuous_const)
        (fun _ ↦ le_max_right _ _) x hx
    have hrpow : ((eLpNorm (fun y ↦ max (hSeq m y - M) 0) (ENNReal.ofReal s)
        (volume.restrict Ω)).toReal) ^ ((1 : ℝ) / k) ≤ δ / (K_lpv * C_W + 1) := by
      have h1 := Real.rpow_le_rpow ENNReal.toReal_nonneg (hM m)
        (by positivity : (0 : ℝ) ≤ (1 : ℝ) / k)
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : η ^ ((1 : ℝ) / k) = δ / (K_lpv * C_W + 1) := by
        dsimp only [η]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hδ (by positivity)).le,
          mul_one_div, div_self hk_ne, Real.rpow_one]
      exact h1.trans_eq h2
    have hbound : K_lpv * (C_W * ((eLpNorm (fun y ↦ max (hSeq m y - M) 0) (ENNReal.ofReal s)
        (volume.restrict Ω)).toReal) ^ ((1 : ℝ) / k)) ≤ δ := by
      have hmul : K_lpv * C_W * (δ / (K_lpv * C_W + 1)) ≤ δ := by
        rw [show K_lpv * C_W * (δ / (K_lpv * C_W + 1)) =
            δ * ((K_lpv * C_W) / (K_lpv * C_W + 1)) by ring]
        have hlt1 : (K_lpv * C_W) / (K_lpv * C_W + 1) ≤ 1 :=
          div_le_one_of_le₀ (by linarith) (by positivity)
        nlinarith
      calc K_lpv * (C_W * ((eLpNorm (fun y ↦ max (hSeq m y - M) 0) (ENNReal.ofReal s)
              (volume.restrict Ω)).toReal) ^ ((1 : ℝ) / k))
          = (K_lpv * C_W) * ((eLpNorm (fun y ↦ max (hSeq m y - M) 0) (ENNReal.ofReal s)
              (volume.restrict Ω)).toReal) ^ ((1 : ℝ) / k) := by ring
        _ ≤ (K_lpv * C_W) * (δ / (K_lpv * C_W + 1)) :=
            mul_le_mul_of_nonneg_left hrpow (mul_nonneg hK_lpv_nn hC_W_nn)
        _ ≤ δ := hmul
    linarith
  -- Step 5: Equicontinuity of `WSeq` on compact `closure Ω`
  have hW_equi : ∀ x₀ ∈ closure Ω, ∀ ε > 0, ∃ δ > 0,
      ∀ m, ∀ y ∈ closure Ω, ‖y - x₀‖ < δ → |WSeq m y - WSeq m x₀| < ε := by
    intro x₀ hx₀ ε hε
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hfr : x₀ ∈ frontier Ω
    · obtain ⟨M, hM_pos, hM_tail⟩ := htail_small (ε / 2) (half_pos hε)
      set A_M : ℝ := (M / c₀) ^ ((1 : ℝ) / k) + 1
      have hA_M_pos : 0 < A_M := by positivity
      have hA_M_op : ∀ y ∈ Ω, M ≤ kHessianOp k (fun z ↦ A_M * Ψ z) y := fun y hy ↦ by
        rw [kHessianOp_def, hessianMatrix_const_mul_on hΩ.isOpen hy hΨ_c2.contDiffOn A_M,
          pvElemSymm_smul, ← kHessianOp_def]
        set t : ℝ := (M / c₀) ^ ((1 : ℝ) / k)
        have ht_nn : 0 ≤ t := Real.rpow_nonneg (div_nonneg hM_pos.le hc₀_pos.le) _
        have ht_pow : t ^ k = M / c₀ := by
          dsimp only [t]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hM_pos.le hc₀_pos.le),
            one_div_mul_cancel hk_ne, Real.rpow_one]
        have hpow : M / c₀ ≤ A_M ^ k :=
          ht_pow.symm.le.trans (pow_le_pow_left₀ ht_nn (by linarith) k)
        have h1 : M ≤ A_M ^ k * c₀ := (div_le_iff₀ hc₀_pos).mp hpow
        have hFge : c₀ ≤ kHessianOp k Ψ y := hx_min_le (subset_closure hy)
        nlinarith [pow_nonneg hA_M_pos.le k]
      have hbar_le : ∀ y ∈ closure Ω, A_M * Ψ y ≤ perronSol k Ω (fun _ ↦ M) y :=
        classical_le_perronSol hk1 hkN hΩ.isOpen hΩ.isBounded continuousOn_const
          (fun _ _ ↦ hM_pos.le) (contDiff_const.mul hΨ_c2).contDiffOn
          ((continuous_const (y := A_M)).mul hΨ_c2.continuous).continuousOn
          (fun y hy ↦ by
            rw [hessianMatrix_const_mul_on hΩ.isOpen hy hΨ_c2.contDiffOn A_M]
            exact (hΨ_adm y (hW₀_sub (subset_closure hy))).isKAdmissible.smulPV
              hA_M_pos.le)
          hA_M_op (fun y hy ↦ by rw [hΨ_zero y hy, mul_zero])
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
        ((continuous_const (y := A_M)).mul hΨ_c2.continuous).continuousAt (ε / 2) (half_pos hε)
      refine ⟨δ, hδ_pos, fun m y hy hdist ↦ ?_⟩
      have hΨ_sm : |A_M * Ψ y| < ε / 2 := by
        have h1 := hδ (by simpa only [dist_eq_norm] using hdist)
        simp only [Real.dist_eq, Pi.mul_apply] at h1
        rwa [hΨ_zero x₀ hfr, mul_zero, sub_zero] at h1
      have hsub := perronSol_add_le_of_le_add hk1 hkN hΩ
        (h := hSeq m) (h₁ := fun _ ↦ M) (h₂ := fun z ↦ max (hSeq m z - M) 0)
        (hh_cont m).continuousOn (fun _ _ ↦ hh_nn m _)
        continuousOn_const (fun _ _ ↦ hM_pos.le)
        (((hh_cont m).sub continuous_const).max continuous_const).continuousOn
        (fun _ _ ↦ le_max_right _ _)
        (fun z _ ↦ by linarith [le_max_left (hSeq m z - M) 0]) y hy
      rw [hW_fr m x₀ hfr, sub_zero, abs_of_nonpos (hW_nonpos m y hy)]
      have h1 := (abs_lt.mp hΨ_sm).1
      have h2 := hbar_le y hy
      have h3 := hM_tail m y hy
      linarith
    · have hx₀_Ω : x₀ ∈ Ω := by
        by_contra hnot
        exact hfr ⟨hx₀, by rwa [hΩ.isOpen.interior_eq]⟩
      obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.isOpen_iff.mp hΩ.isOpen x₀ hx₀_Ω
      obtain ⟨M, hM_pos, hM_tail⟩ := htail_small (ε / 6) (by positivity)
      have hch_pos : (0 : ℝ) < (Nat.choose (n + 1) k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkN)
      set a_M : ℝ := (M / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k)
      have ha_M_nn : 0 ≤ a_M := Real.rpow_nonneg (div_nonneg hM_pos.le hch_pos.le) _
      have ha_M_pow : a_M ^ k * (Nat.choose (n + 1) k : ℝ) = M := by
        have h1 : a_M ^ k = M / (Nat.choose (n + 1) k : ℝ) := by
          dsimp only [a_M]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hM_pos.le hch_pos.le),
            one_div_mul_cancel hk_ne, Real.rpow_one]
        rw [h1, div_mul_cancel₀ M hch_pos.ne']
      let r : ℝ := min (R₀ / 2) (Real.sqrt (ε / (6 * (a_M + 1))))
      have hr_pos : 0 < r := lt_min (half_pos hR₀_pos) (Real.sqrt_pos.mpr (by positivity))
      have hball_sub : closedBall x₀ r ⊆ Ω :=
        (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hR₀_pos))).trans hR₀_sub
      have hquad_sm : (a_M / 2) * r ^ 2 < ε / 6 := by
        have hr_sq : r ^ 2 ≤ ε / (6 * (a_M + 1)) := by
          calc r ^ 2 ≤ (Real.sqrt (ε / (6 * (a_M + 1)))) ^ 2 :=
                sq_le_sq' (by linarith [hr_pos, Real.sqrt_nonneg (ε / (6 * (a_M + 1)))])
                  (min_le_right _ _)
            _ = ε / (6 * (a_M + 1)) := Real.sq_sqrt (by positivity)
        have h1 : (a_M / 2) * (ε / (6 * (a_M + 1))) = (ε / 6) * (a_M / (2 * (a_M + 1))) := by
          field_simp
        have h2 : a_M / (2 * (a_M + 1)) < 1 :=
          (div_lt_one (by linarith)).mpr (by linarith)
        have h3 : (a_M / 2) * r ^ 2 ≤ (a_M / 2) * (ε / (6 * (a_M + 1))) :=
          mul_le_mul_of_nonneg_left hr_sq (by positivity)
        nlinarith
      let q : E → ℝ := fun z ↦ (a_M / 2) * ‖z - x₀‖ ^ 2 + (-(a_M / 2) * r ^ 2)
      have hq_c2 : ContDiff ℝ 2 q :=
        (contDiff_const.mul (((contDiff_norm_sq ℝ).of_le (by norm_cast)).comp
          (contDiff_id.sub contDiff_const))).add contDiff_const
      have hq_adm : ∀ z ∈ ball x₀ r, IsKAdmissibleMatrix k (euclidHessian q z) := fun z _ ↦ by
        rw [hessianMatrix_quad_sub]
        exact (isKAdmissibleMatrix_one_matrix k).smulPV ha_M_nn
      have hq_op : ∀ z : E, kHessianOp k q z = M := fun z ↦ by
        rw [kHessianOp_def, hessianMatrix_quad_sub, pvElemSymm_smul,
          elemSymmMatrix_one_matrix, ha_M_pow]
      have hq_fr : ∀ z ∈ sphere x₀ r, q z ≤ 0 := fun z hz ↦ by
        have hnorm : ‖z - x₀‖ = r := by simpa only [mem_sphere, dist_eq_norm] using hz
        dsimp only [q]; rw [hnorm]; linarith
      have hq_lo : ∀ z ∈ closedBall x₀ r, -(a_M / 2) * r ^ 2 ≤ q z := fun z _ ↦ by
        dsimp only [q]; nlinarith [sq_nonneg ‖z - x₀‖]
      let L : ℝ := 128 * Real.sqrt ((n : ℝ) + 1) * (0 - (-B)) / r
      have hL_nn : 0 ≤ L := by dsimp only [L]; rw [sub_neg_eq_add, zero_add]; positivity
      let δ : ℝ := min (r / 2) (ε / (3 * (L + 1)))
      have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by positivity)
      refine ⟨δ, hδ_pos, fun m y hy hdist ↦ ?_⟩
      have hy_ball : y ∈ ball x₀ (r / 2) := by
        rw [mem_ball, dist_eq_norm]; exact hdist.trans_le (min_le_left _ _)
      have hx₀_ball : x₀ ∈ ball x₀ (r / 2) := mem_ball_self (half_pos hr_pos)
      let h₀ : E → ℝ := ballKHessianSol k x₀ r (WSeq m) 0
      have hh₀ : IsBallKHessianSol k x₀ r (WSeq m) 0 h₀ :=
        isBallKHessianSol_ballKHessianSol hk1 hkN hr_pos
          ((hW_cont m).mono (hball_sub.trans subset_closure)) continuousOn_const (fun _ _ ↦ le_rfl)
      let h_tail : E → ℝ := fun z ↦ max (hSeq m z - M) 0
      have htail_cont : ContinuousOn h_tail (closure Ω) :=
        (((hh_cont m).sub continuous_const).max continuous_const).continuousOn
      have htail_nn : ∀ z ∈ closure Ω, 0 ≤ h_tail z := fun _ _ ↦ le_max_right _ _
      let Vm : E → ℝ := perronSol k Ω h_tail
      have hVm_ball : IsBallKHessianSol k x₀ r Vm h_tail Vm :=
        isBallKHessianSol_perronSol hk1 hkN hΩ htail_cont htail_nn hr_pos hball_sub
      have hW_ball : IsBallKHessianSol k x₀ r (WSeq m) (hSeq m) (WSeq m) :=
        isBallKHessianSol_perronSol hk1 hkN hΩ (hh_cont m).continuousOn (fun _ _ ↦ hh_nn m _)
          hr_pos hball_sub
      have hsub := isBallKHessianSol_subadd_ball_lower_bound hk1 hkN hr_pos hW_ball hh₀ hVm_ball
        (fun z _ ↦ hh_nn m z) hq_c2.contDiffOn hq_c2.continuous.continuousOn hq_adm hq_fr
        (fun z hz ↦ perronSol_nonpos hk1 hkN hΩ htail_cont htail_nn
          (subset_closure (hball_sub (sphere_subset_closedBall hz))))
        (fun z _ ↦ by rw [hq_op z]; dsimp only [h_tail]; linarith [le_max_left (hSeq m z - M) 0])
      have hclose : ∀ z ∈ closedBall x₀ r, |WSeq m z - h₀ z| < ε / 3 := fun z hz ↦ by
        have h1 := hsub z hz
        have h2 := hq_lo z hz
        have h3 := hM_tail m z (subset_closure (hball_sub hz))
        rw [abs_of_nonpos (by linarith [h1.2])]
        linarith
      have hlip := (isBallKHessianSol_zero_lipschitz hk1 hkN hr_pos
        ((hW_cont m).mono (hball_sub.trans subset_closure)) hh₀ (m := -B) (M := 0)
        (fun z hz ↦ ⟨(abs_le.mp (hW_abs_le m z
            (subset_closure (hball_sub (sphere_subset_closedBall hz))))).1,
          hW_nonpos m z (subset_closure (hball_sub (sphere_subset_closedBall hz)))⟩)).2
        y hy_ball x₀ hx₀_ball
      have hlip_lt : |h₀ y - h₀ x₀| < ε / 3 := by
        have hdist_lt : ‖y - x₀‖ < ε / (3 * (L + 1)) := hdist.trans_le (min_le_right _ _)
        have hmul : L * ‖y - x₀‖ ≤ L * (ε / (3 * (L + 1))) :=
          mul_le_mul_of_nonneg_left hdist_lt.le hL_nn
        have hfrac : L * (ε / (3 * (L + 1))) < ε / 3 := by
          rw [show L * (ε / (3 * (L + 1))) = (ε / 3) * (L / (L + 1)) by field_simp]
          have hlt1 : L / (L + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          nlinarith
        exact (hlip.trans hmul).trans_lt hfrac
      have hy_cl : y ∈ closedBall x₀ r :=
        ball_subset_closedBall (ball_subset_ball (half_lt_self hr_pos).le hy_ball)
      have hc1 := hclose y hy_cl
      have hc2 := hclose x₀ (mem_closedBall_self hr_pos.le)
      have t1 := abs_sub_le (WSeq m y) (h₀ y) (WSeq m x₀)
      have t2 := abs_sub_le (h₀ y) (h₀ x₀) (WSeq m x₀)
      rw [abs_sub_comm (h₀ x₀) (WSeq m x₀)] at t2
      linarith
  -- Step 6: Global Arzelà–Ascoli extraction on `closure Ω` and Trudinger–Wang transfer
  obtain ⟨φ, W, hφ_mono, hW_lim_cont, hW_lim_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_of_equicontinuous hcl_comp ⟨B, hW_abs_le⟩ hW_equi
  have hW_lim_nonpos : ∀ x ∈ closure Ω, W x ≤ 0 := fun x hx ↦
    le_of_tendsto (hW_lim_unif.tendsto_at hx) (Eventually.of_forall fun m ↦ hW_nonpos (φ m) x hx)
  have hW_lim_fr : ∀ x ∈ frontier Ω, W x = 0 := fun x hx ↦
    tendsto_nhds_unique (hW_lim_unif.tendsto_at (frontier_subset_closure hx))
      (tendsto_const_nhds.congr fun m ↦ (hW_fr (φ m) x hx).symm)
  have hW_lim_sub : IsKSubharmonicOn k Ω (fun x ↦ (W x : EReal)) :=
    isKSubharmonicOn_of_tendstoUniformlyOn (hW_lim_cont.mono subset_closure)
      (fun m ↦ ((mem_phiKSubharmonic_iff _).mp (hW_phi (φ m))).1)
      (fun K' _ hK'Ω ↦ hW_lim_unif.mono (hK'Ω.trans subset_closure))
  have hW_lim_phi : (fun x ↦ (W x : EReal)) ∈ PhiKSubharmonic k Ω :=
    (mem_phiKSubharmonic_iff _).mpr ⟨hW_lim_sub,
      let ⟨x₀, hx₀⟩ := hΩ.nonempty; ⟨x₀, hx₀, EReal.coe_ne_bot _⟩⟩
  let v : E → EReal := fun x ↦ ((-(W x) : ℝ) : EReal)
  have hv_nonneg : ∀ x ∈ Ω, (0 : EReal) ≤ v x := fun x hx ↦
    EReal.coe_le_coe_iff.mpr (neg_nonneg.mpr (hW_lim_nonpos x (subset_closure hx)))
  have hnegv_eq : (-v) = fun x ↦ (W x : EReal) := by
    funext x; change -(v x) = (W x : EReal); dsimp only [v]; rw [EReal.coe_neg, neg_neg]
  have hv_bdry : ContinuousNearBoundaryZero Ω v := by
    rw [continuousNearBoundaryZero_iff]
    refine ⟨univ, isOpen_univ, subset_univ _, fun x _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
      ?_, fun x hx ↦ by dsimp only [v]; rw [hW_lim_fr x hx, neg_zero, EReal.coe_zero]⟩
    rw [univ_inter]
    exact (EReal.continuous_coe_iff.mpr continuous_id).comp_continuousOn hW_lim_cont.neg
  have hg_int : IntegrableOn g Ω volume := hg_lp.integrable hs_ge1
  have hνg_fin : ∀ K' : Set E, IsCompact K' → K' ⊆ Ω →
      ((volume.withDensity fun x ↦ ENNReal.ofReal (g x)).restrict Ω) K' < ⊤ := fun K' _ hK'Ω ↦ by
    refine (measure_mono hK'Ω).trans_lt ?_
    rw [Measure.restrict_apply_self, withDensity_apply _ hΩ.isOpen.measurableSet]
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hg_int.2
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self (g x))
  have hν_vague_sub : TendstoVaguelyOn Ω
      (fun m ↦ (volume.withDensity fun x ↦ ENNReal.ofReal (hSeq (φ m) x)).restrict Ω)
      ((volume.withDensity fun x ↦ ENNReal.ofReal (g x)).restrict Ω) := by
    rw [tendstoVaguelyOn_iff] at hν_vague ⊢
    intro ψ hψ
    exact (hν_vague ψ hψ).comp hφ_mono.tendsto_atTop
  have hnegv_meas : (μOp (-v)).restrict Ω =
      ((volume.withDensity fun x ↦ ENNReal.ofReal (g x)).restrict Ω).restrict Ω := by
    rw [hnegv_eq]
    refine hTW.restrict_eq_of_ae_tendsto hΩ.isOpen hνg_fin (fun m ↦ hW_phi (φ m)) hW_lim_phi
      (fun K' _ hK'Ω ↦ ⟨0, fun m x hx ↦
        EReal.coe_le_coe_iff.mpr (hW_nonpos (φ m) x (subset_closure (hK'Ω hx)))⟩)
      ?_ (fun m ↦ hW_meas (φ m)) hν_vague_sub
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
    exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp
      (hW_lim_unif.tendsto_at (subset_closure hx))
  exact ⟨v, (isKHessianDirichletSol_iff ..).mpr
    ⟨hv_nonneg, hnegv_eq ▸ hW_lim_phi, hv_bdry, hnegv_meas⟩⟩

private lemma withDensity_memLp_apply_lt_top {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩm : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {s : ℝ} (hs1 : 1 ≤ s)
    (hg_lp : MemLp g (ENNReal.ofReal s) (volume.restrict Ω)) :
    ((volume.withDensity fun x ↦ ENNReal.ofReal (g x)).restrict Ω) Ω < ⊤ := by
  have _ : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  have hs_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hs1
  have hg_int : IntegrableOn g Ω volume := hg_lp.integrable hs_ge1
  rw [Measure.restrict_apply_self, withDensity_apply _ hΩm]
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hg_int.2
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self (g x))

public section

/-- **$L^s$-density $k$-Hessian Dirichlet existence**: on a bounded uniformly $(k - 1)$-convex
$C^2$ domain $\Omega \subseteq \mathbb{R}^N$ ($1 \le k \le N$) with Trudinger–Wang measure
operator $\mu_{\mathrm{op}}$, every nonnegative density $g \in L^s(\Omega)$ with $s \ge 1$ and
$s > N / (2k)$ (covering $s > N / (2k)$ when $2k \le N$, and every $s \ge 1$ including $s = 1$
when $N < 2k$) admits a weak $k$-Hessian Dirichlet solution $v$ of
$F_k[-v] = (g\,dx)|_\Omega$ in $\Omega$. -/
theorem exists_kHessianDirichletSol_of_memLp
    {N k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {s : ℝ}
    (hg_nn : ∀ x ∈ Ω, 0 ≤ g x) (hs1 : 1 ≤ s) (hs : (N : ℝ) / (2 * (k : ℝ)) < s)
    (hg_lp : MemLp g (ENNReal.ofReal s) (volume.restrict Ω)) :
    ∃ v : EuclideanSpace ℝ (Fin N) → EReal,
      IsKHessianDirichletSol k Ω μOp
        ((volume.withDensity fun x ↦ ENNReal.ofReal (g x)).restrict Ω) v := by
  cases N with
  | zero => omega
  | succ n =>
    exact exists_kHessianDirichletSol_of_memLp_aux hk1 hkN hΩ hTW hg_nn hs1 hs hg_lp

/-- **Compact-support plus $L^s$-density $k$-Hessian Dirichlet existence**: on a bounded uniformly
$(k - 1)$-convex $C^2$ domain $\Omega \subseteq \mathbb{R}^N$ ($1 \le k \le N$) with
Trudinger–Wang measure operator $\mu_{\mathrm{op}}$, the sum $\nu + (g\,dx)|_\Omega$ of a finite
Borel measure $\nu$ supported in a compact subset $K \subseteq \Omega$ ($\nu(\Omega \setminus K)
= 0$) and a nonnegative density $g \in L^s(\Omega)$ ($s \ge 1$, $s > N / (2k)$) admits a weak
$k$-Hessian Dirichlet solution in $\Omega$. -/
theorem exists_kHessianDirichletSol_of_compact_support_add_memLp
    {N k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))}
    {ν : Measure (EuclideanSpace ℝ (Fin N))}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp) (hν : ν Ω < ⊤)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hsupp : ν (Ω \ K) = 0)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {s : ℝ}
    (hg_nn : ∀ x ∈ Ω, 0 ≤ g x) (hs1 : 1 ≤ s) (hs : (N : ℝ) / (2 * (k : ℝ)) < s)
    (hg_lp : MemLp g (ENNReal.ofReal s) (volume.restrict Ω)) :
    ∃ v : EuclideanSpace ℝ (Fin N) → EReal,
      IsKHessianDirichletSol k Ω μOp
        (ν + (volume.withDensity fun x ↦ ENNReal.ofReal (g x)).restrict Ω) v := by
  obtain ⟨u₁, hu₁⟩ :=
    exists_kHessianDirichletSol_of_compact_support hk1 hkN hΩ hTW hν hK hKΩ hsupp
  have hsol₂ := exists_kHessianDirichletSol_of_memLp hk1 hkN hΩ hTW hg_nn hs1 hs hg_lp
  have hμg_lt := withDensity_memLp_apply_lt_top hΩ.isOpen.measurableSet hΩ.isBounded hs1 hg_lp
  obtain ⟨w, hw, _⟩ :=
    exists_ge_kHessianDirichletSol_add hk1 hkN hΩ hTW hν hμg_lt hu₁ hsol₂
  exact ⟨w, hw⟩

/-- **Phuc–Verbitsky comparison for measures dominated by compact-support plus $L^s$ data**: on a
bounded uniformly $(k - 1)$-convex $C^2$ domain $\Omega \subseteq \mathbb{R}^N$ ($1 \le k \le N$)
with Trudinger–Wang measure operator $\mu_{\mathrm{op}}$, if $\mu(\Omega) < \infty$, $u$ solves
$F_k[-u] = \mu$, and $\nu|_\Omega \le (\nu_0 + (g\,dx)|_\Omega)|_\Omega$ for a finite compactly
supported measure $\nu_0$ ($\nu_0(\Omega \setminus K) = 0$) and a nonnegative density
$g \in L^s(\Omega)$ ($s \ge 1$, $s > N / (2k)$), then there exists a Dirichlet solution $w \ge u$
on $\Omega$ of $F_k[-w] = \mu + \nu$. -/
theorem phucVerbitsky_kHessianComparison_of_compact_support_add_memLp
    {N k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))}
    {μ ν ν₀ : Measure (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → EReal}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp)
    (hμ : μ Ω < ⊤) (hν₀ : ν₀ Ω < ⊤)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hsupp : ν₀ (Ω \ K) = 0)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {s : ℝ}
    (hg_nn : ∀ x ∈ Ω, 0 ≤ g x) (hs1 : 1 ≤ s) (hs : (N : ℝ) / (2 * (k : ℝ)) < s)
    (hg_lp : MemLp g (ENNReal.ofReal s) (volume.restrict Ω))
    (hν_le : ν.restrict Ω ≤
      (ν₀ + (volume.withDensity fun x ↦ ENNReal.ofReal (g x)).restrict Ω).restrict Ω)
    (hu : IsKHessianDirichletSol k Ω μOp μ u) :
    ∃ w : EuclideanSpace ℝ (Fin N) → EReal,
      IsKHessianDirichletSol k Ω μOp (μ + ν) w ∧ ∀ x ∈ Ω, u x ≤ w x := by
  have hμg_lt := withDensity_memLp_apply_lt_top hΩ.isOpen.measurableSet hΩ.isBounded hs1 hg_lp
  have hνBar_lt : (ν₀ + (volume.withDensity fun x ↦ ENNReal.ofReal (g x)).restrict Ω) Ω < ⊤ := by
    simp only [FunLike.coe_add, Pi.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨hν₀, hμg_lt⟩
  have hνBar_sol := exists_kHessianDirichletSol_of_compact_support_add_memLp
    hk1 hkN hΩ hTW hν₀ hK hKΩ hsupp hg_nn hs1 hs hg_lp
  exact phucVerbitsky_kHessianComparison hk1 hkN hΩ hTW hμ hνBar_lt hν_le hu hνBar_sol

end

end KHessianExistence

end TauCeti.PDE
