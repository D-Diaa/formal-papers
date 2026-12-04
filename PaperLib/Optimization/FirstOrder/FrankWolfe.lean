/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.PerturbedLimitSet
public import PaperLib.Optimization.GameTheory.ParametricVariationalInequality
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Frank–Wolfe Gap, Best-Response Inclusions, and Monotone Variational Inequalities

Continuous-time and discrete-time foundations of the Frank–Wolfe (conditional gradient) method for
Stampacchia variational inequalities over nonempty compact convex subsets of real inner product
spaces:
$$\text{find } x^* \in \mathcal{C} \quad \text{such that} \quad
\langle F(x^*), z - x^* \rangle \ge 0 \quad \forall z \in \mathcal{C}.$$

## Main declarations

- `Optimization.lmoSet`, `Optimization.fwGap`: linear minimization oracle (LMO)
  $\beta_{\mathcal{C}}(\pi)$ and Frank–Wolfe duality gap $V_{\mathcal{C}, F}(x)$ relative to
  the Stampacchia variational inequality solution set `GameTheory.viSolSet`.
- `Optimization.nonempty_lmoSet`, `Optimization.isClosed_lmoSet`, `Optimization.isCompact_lmoSet`,
  `Optimization.convex_lmoSet`, `Optimization.inner_sub_le_fwGap`,
  `Optimization.fwGap_eq_inner_of_mem_lmoSet`, `Optimization.fwGap_nonneg`,
  `Optimization.fwGap_eq_zero_iff_mem_viSolSet`,
  `Optimization.lipschitzOnWith_fwGap_of_lipschitzOnWith`,
  `Optimization.lipschitzOnWith_fwGap_of_contDiffOn`: LMO structure, gap nonnegativity and
  zero-set equivalence with `GameTheory.viSolSet`, and Lipschitz regularity under $C^1$ operators.
- `Optimization.fwBestResponse`, `Optimization.fwProjectedBestResponse`,
  `Optimization.fwProjectedBestResponse_eq_of_mem`,
  `Optimization.isCompact_fwProjectedBestResponse`: best-response set-valued map
  $\mathcal{F}(x) = \beta_{\mathcal{C}}(F(x)) - x$ and its metric-projection extension
  $\widetilde{\mathcal{F}}(x) = \beta_{\mathcal{C}}(F(P_{\mathcal{C}}(x))) - x$.
- `Optimization.isMarchaudMap_fwProjectedBestResponse`,
  `Optimization.exists_linearGrowth_fwProjectedBestResponse`,
  `Optimization.ae_deriv_fwGap_le_of_isIntervalDiffInclusionSol`,
  `Optimization.fwGap_le_exp_neg_mul_of_isIntervalDiffInclusionSol`,
  `Optimization.fwGap_lt_of_notMem_viSolSet`,
  `Optimization.fwGap_eq_zero_of_mem_viSolSet`: Marchaud regularity and linear growth of
  $\widetilde{\mathcal{F}}$, and Chen–Kizilkale–Arcak exponential Lyapunov decay
  $V_{\mathcal{C}, F}(x(t)) \le \mathrm{e}^{-t} V_{\mathcal{C}, F}(x(0))$ along best-response
  trajectories for monotone $C^1$ operators.
-/

@[expose] public section

open Filter intervalIntegral MeasureTheory Metric Set
open scoped NNReal RealInnerProductSpace Topology

namespace Optimization

/-! ## Linear Minimization Oracle and Frank–Wolfe Gap -/

section LMOAndGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linear minimization oracle (LMO) set
`β_C(π) = {s ∈ C | ∀ z ∈ C, inner ℝ π s ≤ inner ℝ π z}` on a real inner product space. -/
def lmoSet (C : Set E) (π : E) : Set E :=
  {s ∈ C | ∀ z ∈ C, inner ℝ π s ≤ inner ℝ π z}

/-- Definitional unfolding of `Optimization.lmoSet`. -/
lemma lmoSet_def (C : Set E) (π : E) :
    lmoSet C π = {s ∈ C | ∀ z ∈ C, inner ℝ π s ≤ inner ℝ π z} :=
  rfl

/-- Membership characterization for `Optimization.lmoSet`. -/
@[simp, grind =]
lemma mem_lmoSet_iff {C : Set E} {π s : E} :
    s ∈ lmoSet C π ↔ s ∈ C ∧ ∀ z ∈ C, inner ℝ π s ≤ inner ℝ π z :=
  Iff.rfl

/-- Every LMO minimizer lies in the constraint set `C`. -/
lemma lmoSet_subset (C : Set E) (π : E) : lmoSet C π ⊆ C :=
  fun _ hs ↦ hs.1

/-- The Frank–Wolfe duality gap `V_{C, F}(x) = sSup ((fun s ↦ inner ℝ (F x) (x - s)) '' C)`. -/
noncomputable def fwGap (C : Set E) (F : E → E) (x : E) : ℝ :=
  sSup ((fun s ↦ inner ℝ (F x) (x - s)) '' C)

/-- Definitional unfolding of `Optimization.fwGap`. -/
lemma fwGap_def (C : Set E) (F : E → E) (x : E) :
    fwGap C F x = sSup ((fun s ↦ inner ℝ (F x) (x - s)) '' C) :=
  rfl

/-- On any nonempty compact set `C`, the linear minimization oracle `lmoSet C π` is nonempty. -/
theorem nonempty_lmoSet {C : Set E} (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (π : E) :
    (lmoSet C π).Nonempty := by
  have hcont : ContinuousOn (fun s ↦ inner ℝ π s) C :=
    (continuous_const.inner continuous_id).continuousOn
  obtain ⟨s, hsC, hsmin⟩ := hC_comp.exists_isMinOn hC_ne hcont
  exact ⟨s, hsC, fun z hz ↦ hsmin hz⟩

/-- If `C` is closed, then `lmoSet C π` is closed. -/
theorem isClosed_lmoSet {C : Set E} (hC_closed : IsClosed C) (π : E) :
    IsClosed (lmoSet C π) := by
  have heq : lmoSet C π = C ∩ ⋂ z ∈ C, {s : E | inner ℝ π s ≤ inner ℝ π z} := by
    ext s; simp only [mem_lmoSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  refine hC_closed.inter (isClosed_biInter fun z _ ↦ ?_)
  exact isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- If `C` is compact, then `lmoSet C π` is compact. -/
theorem isCompact_lmoSet {C : Set E} (hC_comp : IsCompact C) (π : E) :
    IsCompact (lmoSet C π) :=
  hC_comp.of_isClosed_subset (isClosed_lmoSet hC_comp.isClosed π) (lmoSet_subset C π)

/-- If `C` is convex, then `lmoSet C π` is convex. -/
theorem convex_lmoSet {C : Set E} (hC_conv : Convex ℝ C) (π : E) : Convex ℝ (lmoSet C π) := by
  rintro s₁ ⟨hs₁C, hs₁min⟩ s₂ ⟨hs₂C, hs₂min⟩ a b ha hb hab
  refine ⟨hC_conv hs₁C hs₂C ha hb hab, fun z hz ↦ ?_⟩
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc a * inner ℝ π s₁ + b * inner ℝ π s₂
      ≤ a * inner ℝ π z + b * inner ℝ π z :=
        add_le_add (mul_le_mul_of_nonneg_left (hs₁min z hz) ha)
          (mul_le_mul_of_nonneg_left (hs₂min z hz) hb)
    _ = (a + b) * inner ℝ π z := by ring
    _ = inner ℝ π z := by rw [hab, one_mul]

/-- For any compact set `C` and `s ∈ C`, `inner ℝ (F x) (x - s) ≤ fwGap C F x`. -/
theorem inner_sub_le_fwGap {C : Set E} (hC_comp : IsCompact C) (F : E → E) (x : E) {s : E}
    (hs : s ∈ C) : inner ℝ (F x) (x - s) ≤ fwGap C F x := by
  have hbdd : BddAbove ((fun u ↦ inner ℝ (F x) (x - u)) '' C) :=
    (hC_comp.image_of_continuousOn
      (continuous_const.inner (continuous_const.sub continuous_id)).continuousOn).bddAbove
  exact le_csSup hbdd ⟨s, hs, rfl⟩

/-- Any LMO minimizer `s ∈ lmoSet C (F x)` attains the Frank–Wolfe gap:
`fwGap C F x = inner ℝ (F x) (x - s)`. -/
theorem fwGap_eq_inner_of_mem_lmoSet {C : Set E} {F : E → E} {x s : E}
    (hs : s ∈ lmoSet C (F x)) : fwGap C F x = inner ℝ (F x) (x - s) := by
  have hle : ∀ y ∈ (fun u ↦ inner ℝ (F x) (x - u)) '' C, y ≤ inner ℝ (F x) (x - s) := by
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [inner_sub_right, inner_sub_right]
    linarith [hs.2 z hz]
  exact le_antisymm (csSup_le ⟨inner ℝ (F x) (x - s), ⟨s, hs.1, rfl⟩⟩ hle)
    (le_csSup ⟨inner ℝ (F x) (x - s), hle⟩ ⟨s, hs.1, rfl⟩)

/-- On a compact constraint set `C`, the Frank–Wolfe gap is nonnegative at every `x ∈ C`. -/
theorem fwGap_nonneg {C : Set E} (hC_comp : IsCompact C) (F : E → E) {x : E} (hx : x ∈ C) :
    0 ≤ fwGap C F x := by
  have h := inner_sub_le_fwGap hC_comp F x hx
  simpa using h

/-- For `x ∈ C` (with `C` compact), `fwGap C F x = 0` if and only if
`x ∈ GameTheory.viSolSet C F`. -/
theorem fwGap_eq_zero_iff_mem_viSolSet {C : Set E} (hC_comp : IsCompact C) (F : E → E)
    {x : E} (hx : x ∈ C) : fwGap C F x = 0 ↔ x ∈ GameTheory.viSolSet C F := by
  constructor
  · intro hgap
    refine ⟨hx, fun z hz ↦ ?_⟩
    have hle := (inner_sub_le_fwGap hC_comp F x hz).trans_eq hgap
    have hsub : z - x = -(x - z) := by abel
    rw [hsub, inner_neg_right, neg_nonneg]
    exact hle
  · rintro ⟨_, hvi⟩
    refine le_antisymm (csSup_le ⟨0, ⟨x, hx, by simp⟩⟩ ?_) (fwGap_nonneg hC_comp F hx)
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    have hsub : x - z = -(z - x) := by abel
    rw [hsub, inner_neg_right, neg_nonpos]
    exact hvi z hz

/-- If `F` is `L`-Lipschitz on a compact set `C` and `‖F x‖ ≤ M` on `C`, then `fwGap C F` is
Lipschitz on `C`. -/
theorem lipschitzOnWith_fwGap_of_lipschitzOnWith {C : Set E} (hC_ne : C.Nonempty)
    (hC_comp : IsCompact C) {F : E → E} {L : ℝ≥0} {M : ℝ}
    (hF_lip : LipschitzOnWith L F C) (hF_bdd : ∀ x ∈ C, ‖F x‖ ≤ M) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fwGap C F) C := by
  let K : ℝ≥0 := ⟨(L : ℝ) * Metric.diam C + max M 0, by positivity⟩
  refine ⟨K, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
  have hbound : ∀ u ∈ C, ∀ v ∈ C, fwGap C F u - fwGap C F v ≤ (K : ℝ) * dist u v := by
    intro u hu v hv
    obtain ⟨s, hs⟩ := nonempty_lmoSet hC_ne hC_comp (F u)
    rw [fwGap_eq_inner_of_mem_lmoSet hs]
    have hv_le := inner_sub_le_fwGap hC_comp F v hs.1
    have hsplit : inner ℝ (F u) (u - s) - inner ℝ (F v) (v - s) =
        inner ℝ (F u - F v) (u - s) + inner ℝ (F v) (u - v) := by
      simp only [inner_sub_left, inner_sub_right]
      ring
    have h1 : inner ℝ (F u - F v) (u - s) ≤ (L : ℝ) * Metric.diam C * dist u v := by
      calc inner ℝ (F u - F v) (u - s)
          ≤ ‖F u - F v‖ * ‖u - s‖ := real_inner_le_norm _ _
        _ = dist (F u) (F v) * dist u s := by rw [dist_eq_norm, dist_eq_norm]
        _ ≤ ((L : ℝ) * dist u v) * Metric.diam C :=
            mul_le_mul ((lipschitzOnWith_iff_dist_le_mul.mp hF_lip) u hu v hv)
              (Metric.dist_le_diam_of_mem hC_comp.isBounded hu hs.1) dist_nonneg (by positivity)
        _ = (L : ℝ) * Metric.diam C * dist u v := by ring
    have h2 : inner ℝ (F v) (u - v) ≤ max M 0 * dist u v := by
      calc inner ℝ (F v) (u - v)
          ≤ ‖F v‖ * ‖u - v‖ := real_inner_le_norm _ _
        _ = ‖F v‖ * dist u v := by rw [dist_eq_norm]
        _ ≤ max M 0 * dist u v :=
            mul_le_mul_of_nonneg_right ((hF_bdd v hv).trans (le_max_left _ _)) dist_nonneg
    have hKcoe : (K : ℝ) = (L : ℝ) * Metric.diam C + max M 0 := rfl
    calc inner ℝ (F u) (u - s) - fwGap C F v
        ≤ inner ℝ (F u) (u - s) - inner ℝ (F v) (v - s) := by linarith
      _ = inner ℝ (F u - F v) (u - s) + inner ℝ (F v) (u - v) := hsplit
      _ ≤ (L : ℝ) * Metric.diam C * dist u v + max M 0 * dist u v := add_le_add h1 h2
      _ = (K : ℝ) * dist u v := by rw [hKcoe]; ring
  rw [Real.dist_eq, abs_le]
  refine ⟨?_, hbound x hx y hy⟩
  have hyx := hbound y hy x hx
  rw [dist_comm] at hyx
  linarith

/-- If `C` is nonempty, compact, and convex and `F` is `C^1` on `C` (`ContDiffOn ℝ 1 F C`), then
the Frank–Wolfe gap `fwGap C F` is Lipschitz continuous on `C`. -/
theorem lipschitzOnWith_fwGap_of_contDiffOn {C : Set E} (hC_ne : C.Nonempty)
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) {F : E → E} (hF : ContDiffOn ℝ 1 F C) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fwGap C F) C := by
  obtain ⟨L, hL⟩ := hF.exists_lipschitzOnWith one_ne_zero hC_conv hC_comp
  obtain ⟨M, hM⟩ := (hC_comp.image_of_continuousOn hF.continuousOn).isBounded.exists_norm_le
  exact lipschitzOnWith_fwGap_of_lipschitzOnWith hC_ne hC_comp hL
    fun x hx ↦ hM (F x) ⟨x, hx, rfl⟩

end LMOAndGap

/-! ## Best-Response Set-Valued Maps and Exponential Lyapunov Decay -/

section BestResponse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Best-response set-valued map `F_BR(x) = {b - x | b ∈ lmoSet C (F x)}`. -/
def fwBestResponse (C : Set E) (F : E → E) (x : E) : Set E :=
  (fun b ↦ b - x) '' lmoSet C (F x)

/-- Definitional unfolding of `Optimization.fwBestResponse`. -/
lemma fwBestResponse_def (C : Set E) (F : E → E) (x : E) :
    fwBestResponse C F x = (fun b ↦ b - x) '' lmoSet C (F x) :=
  rfl

/-- Membership characterization for `Optimization.fwBestResponse`. -/
@[simp, grind =]
lemma mem_fwBestResponse_iff {C : Set E} {F : E → E} {x y : E} :
    y ∈ fwBestResponse C F x ↔ x + y ∈ lmoSet C (F x) := by
  simp only [fwBestResponse, Set.mem_image]
  refine ⟨fun ⟨b, hb, hbx⟩ ↦ ?_, fun hxy ↦ ⟨x + y, hxy, add_sub_cancel_left x y⟩⟩
  rw [← hbx, add_sub_cancel]; exact hb

/-- Projection extension `F_PBR(x) = {b - x | b ∈ lmoSet C (F (P_C x))}` of the best-response map,
defined via `GameTheory.hilbertProjection`. -/
noncomputable def fwProjectedBestResponse (C : Set E) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : E → E) (x : E) : Set E :=
  (fun b ↦ b - x) '' lmoSet C (F (GameTheory.hilbertProjection C hne hcomp hconv x))

/-- Definitional unfolding of `Optimization.fwProjectedBestResponse`. -/
lemma fwProjectedBestResponse_def (C : Set E) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : E → E) (x : E) :
    fwProjectedBestResponse C hne hcomp hconv F x =
      (fun b ↦ b - x) '' lmoSet C (F (GameTheory.hilbertProjection C hne hcomp hconv x)) :=
  rfl

/-- Membership characterization for `Optimization.fwProjectedBestResponse`. -/
@[simp, grind =]
lemma mem_fwProjectedBestResponse_iff (C : Set E) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : E → E) (x y : E) :
    y ∈ fwProjectedBestResponse C hne hcomp hconv F x ↔
      x + y ∈ lmoSet C (F (GameTheory.hilbertProjection C hne hcomp hconv x)) := by
  simp only [fwProjectedBestResponse, Set.mem_image]
  refine ⟨fun ⟨b, hb, hbx⟩ ↦ ?_, fun hxy ↦ ⟨x + y, hxy, add_sub_cancel_left x y⟩⟩
  rw [← hbx, add_sub_cancel]; exact hb

/-- On the constraint set `C`, `fwProjectedBestResponse` coincides with `fwBestResponse`. -/
@[simp]
theorem fwProjectedBestResponse_eq_of_mem (C : Set E) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : E → E) {x : E} (hx : x ∈ C) :
    fwProjectedBestResponse C hne hcomp hconv F x = fwBestResponse C F x := by
  simp only [fwProjectedBestResponse, fwBestResponse,
    GameTheory.hilbertProjection_eq_self hne hcomp hconv hx]

/-- For compact `C`, every value of `fwProjectedBestResponse` is compact. -/
theorem isCompact_fwProjectedBestResponse {C : Set E} (hne : C.Nonempty) (hcomp : IsCompact C)
    (hconv : Convex ℝ C) (F : E → E) (x : E) :
    IsCompact (fwProjectedBestResponse C hne hcomp.isComplete hconv F x) :=
  (isCompact_lmoSet hcomp _).image (continuous_id.sub continuous_const)

/-- For nonempty compact convex `C` and continuous `F` on `C`, `fwProjectedBestResponse` is a
Marchaud set-valued map on `E`. -/
theorem isMarchaudMap_fwProjectedBestResponse {C : Set E} (hne : C.Nonempty) (hcomp : IsCompact C)
    (hconv : Convex ℝ C) {F : E → E} (hF : ContinuousOn F C) :
    ODE.IsMarchaudMap (fwProjectedBestResponse C hne hcomp.isComplete hconv F) := by
  have hcpl : IsComplete C := hcomp.isComplete
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ :=
      nonempty_lmoSet hne hcomp (F (GameTheory.hilbertProjection C hne hcpl hconv x))
    exact ⟨b - x, b, hb, rfl⟩
  · rintro y₁ ⟨b₁, hb₁, rfl⟩ y₂ ⟨b₂, hb₂, rfl⟩ a b ha hb hab
    refine ⟨a • b₁ + b • b₂, convex_lmoSet hconv _ hb₁ hb₂ ha hb hab, ?_⟩
    have hx_comb : a • x + b • x = x := Convex.combo_self hab x
    calc a • b₁ + b • b₂ - x = a • b₁ + b • b₂ - (a • x + b • x) := by rw [hx_comb]
      _ = a • (b₁ - x) + b • (b₂ - x) := by rw [smul_sub, smul_sub]; abel
  · rw [ODE.hasClosedGraphSetValued_iff]
    have hcont_FP : Continuous (fun p : E × E ↦
        F (GameTheory.hilbertProjection C hne hcpl hconv p.1)) :=
      (hF.comp_continuous (GameTheory.continuous_hilbertProjection C hne hcpl hconv)
        (GameTheory.hilbertProjection_mem C hne hcpl hconv)).comp continuous_fst
    have hcont_sum : Continuous (fun p : E × E ↦ p.1 + p.2) :=
      continuous_fst.add continuous_snd
    have heq : {p : E × E | p.2 ∈ fwProjectedBestResponse C hne hcpl hconv F p.1} =
        ((fun p : E × E ↦ p.1 + p.2) ⁻¹' C) ∩
          ⋂ z ∈ C, {p : E × E |
            inner ℝ (F (GameTheory.hilbertProjection C hne hcpl hconv p.1)) (p.1 + p.2) ≤
              inner ℝ (F (GameTheory.hilbertProjection C hne hcpl hconv p.1)) z} := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, mem_fwProjectedBestResponse_iff, mem_lmoSet_iff,
        Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
    rw [heq]
    exact (hcomp.isClosed.preimage hcont_sum).inter
      (isClosed_biInter fun z _ ↦
        isClosed_le (hcont_FP.inner hcont_sum) (hcont_FP.inner continuous_const))
  · obtain ⟨M, hM⟩ := hcomp.isBounded.exists_norm_le
    refine fun x ↦ ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos,
      max M 0 + (‖x‖ + 1), fun y hy z ⟨b, hb, hbz⟩ ↦ ?_⟩
    rw [← hbz]
    have hb_norm : ‖b‖ ≤ max M 0 := (hM b hb.1).trans (le_max_left _ _)
    have hy_norm : ‖y‖ ≤ ‖x‖ + 1 := by
      have h1 : dist y x < 1 := Metric.mem_ball.mp hy
      rw [dist_eq_norm] at h1
      linarith [norm_sub_norm_le y x]
    exact (norm_sub_le b y).trans (add_le_add hb_norm hy_norm)

/-- Linear growth of `fwProjectedBestResponse`: on any nonempty compact convex set `C`, there exists
`c > 0` such that `‖z‖ ≤ c * (1 + ‖x‖)` for all `x : E` and
`z ∈ fwProjectedBestResponse C hne hcomp hconv F x`. -/
theorem exists_linearGrowth_fwProjectedBestResponse {C : Set E} (hne : C.Nonempty)
    (hcomp : IsCompact C) (hconv : Convex ℝ C) (F : E → E) :
    ∃ c > (0 : ℝ), ∀ x : E, ∀ z ∈ fwProjectedBestResponse C hne hcomp.isComplete hconv F x,
      ‖z‖ ≤ c * (1 + ‖x‖) := by
  obtain ⟨M, hM⟩ := hcomp.isBounded.exists_norm_le
  refine ⟨max M 1, by positivity, fun x z ⟨b, hb, hbx⟩ ↦ ?_⟩
  rw [← hbx]
  have hb_norm : ‖b‖ ≤ max M 1 := (hM b hb.1).trans (le_max_left _ _)
  have hc_ge : (1 : ℝ) ≤ max M 1 := le_max_right _ _
  calc ‖b - x‖ ≤ ‖b‖ + ‖x‖ := norm_sub_le b x
    _ ≤ max M 1 + 1 * ‖x‖ := add_le_add hb_norm (by simp)
    _ ≤ max M 1 + max M 1 * ‖x‖ := by
        gcongr
    _ = max M 1 * (1 + ‖x‖) := by ring

private lemma lipschitzOnWith_fwBestResponse_Ici {C : Set E} (hC_comp : IsCompact C)
    (F : E → E) {x : ℝ → E}
    (hx_sol : ODE.IsIntervalDiffInclusionSol (fwBestResponse C F) (Set.Ici 0) x)
    (hx_mem : ∀ t ≥ (0 : ℝ), x t ∈ C) :
    LipschitzOnWith ⟨Metric.diam C, Metric.diam_nonneg⟩ x (Set.Ici 0) := by
  let K : ℝ≥0 := ⟨Metric.diam C, Metric.diam_nonneg⟩
  change LipschitzOnWith K x (Set.Ici 0)
  rw [lipschitzOnWith_iff_dist_le_mul]; intro a (ha : 0 ≤ a) b (hb : 0 ≤ b)
  wlog hab : a ≤ b generalizing a b
  · rw [dist_comm, dist_comm a b]; exact this b hb a ha (le_of_not_ge hab)
  obtain ⟨v, hv, hrep, hae⟩ := hx_sol a b hab (fun _ h ↦ ha.trans h.1)
  have hnorm : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), ‖v t‖ ≤ K := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ⟨b', hb', hvt⟩ htmem
    rw [← hvt, ← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hC_comp.isBounded hb'.1 (hx_mem t (ha.trans htmem.1))
  exact (lipschitzOnWith_iff_dist_le_mul.mp
    (ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv hrep hnorm))
    a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩

private lemma deriv_fwGap_le_of_pointwise {C : Set E} (hC_comp : IsCompact C)
    (hC_conv : Convex ℝ C) {F : E → E} (hF : ContDiffOn ℝ 1 F C)
    (hmono : GameTheory.IsMonotoneOperatorOn C F) {x : ℝ → E}
    (hx_mem : ∀ s ≥ (0 : ℝ), x s ∈ C) {t : ℝ} (ht_pos : 0 < t) {v_x : E}
    (hdx : HasDerivAt x v_x t) (hv_mem : v_x ∈ fwBestResponse C F (x t)) {v_g : ℝ}
    (hdg : HasDerivAt (fun s ↦ fwGap C F (x s)) v_g t) :
    v_g ≤ -fwGap C F (x t) := by
  obtain ⟨b, hb_lmo, hvx_eq⟩ := hv_mem
  have hxt_mem : x t ∈ C := hx_mem t ht_pos.le
  have hgap_eq : fwGap C F (x t) = inner ℝ (F (x t)) (x t - b) :=
    fwGap_eq_inner_of_mem_lmoSet hb_lmo
  have hF_diff : HasFDerivWithinAt F (fderivWithin ℝ F C (x t)) C (x t) :=
    ((hF (x t) hxt_mem).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  set L : E →L[ℝ] E := fderivWithin ℝ F C (x t)
  have hL_nonneg : 0 ≤ inner ℝ (L v_x) v_x := by
    let γ : ℝ → E := fun s ↦ x t + s • v_x
    have hγ0 : γ 0 = x t := by simp [γ]
    have hγ_maps : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) C := fun s hs ↦ by
      have hrew : γ s = (1 - s) • x t + s • b := by
        dsimp [γ]; rw [← hvx_eq, sub_smul, one_smul, smul_sub]; abel
      rw [hrew]
      exact hC_conv hxt_mem hb_lmo.1 (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    have hγ_deriv : HasDerivWithinAt γ v_x (Set.Icc (0 : ℝ) 1) 0 := by
      have hd : HasDerivAt (fun s : ℝ ↦ x t + s • v_x) (0 + (1 : ℝ) • v_x) 0 :=
        (hasDerivAt_const (0 : ℝ) (x t)).add ((hasDerivAt_id (0 : ℝ)).smul_const v_x)
      rw [zero_add, one_smul] at hd
      exact hd.hasDerivWithinAt
    have hFγ_deriv : HasDerivWithinAt (F ∘ γ) (L v_x) (Set.Icc (0 : ℝ) 1) 0 :=
      (hγ0 ▸ hF_diff).comp_hasDerivWithinAt 0 hγ_deriv hγ_maps
    have hφ_deriv : HasDerivWithinAt (fun s ↦ inner ℝ (F (γ s) - F (x t)) v_x)
        (inner ℝ (L v_x) v_x) (Set.Icc (0 : ℝ) 1) 0 := by
      have h1 :=
        HasDerivWithinAt.inner ℝ (hFγ_deriv.sub_const (F (x t)))
          (hasDerivWithinAt_const 0 (Set.Icc (0 : ℝ) 1) v_x)
      simpa using h1
    have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0 :=
      nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
        fun s hs ↦ ⟨⟨hs.1.le, hs.2.le⟩, hs.1.ne'⟩)
    have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hφ_deriv).mono_left hnhds
    refine ge_of_tendsto hslope (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one)
      fun s hs ↦ ?_)
    have hm := hmono (γ s) (hγ_maps ⟨hs.1.le, hs.2.le⟩) (x t) hxt_mem
    have hsub : γ s - x t = s • v_x := by dsimp [γ]; abel
    rw [hsub, real_inner_smul_right] at hm
    have hquot : 0 ≤ inner ℝ (F (γ s) - F (x t)) v_x := nonneg_of_mul_nonneg_right hm hs.1
    simpa [slope, vsub_eq_sub, γ, smul_eq_mul] using
      mul_nonneg (inv_nonneg.mpr hs.1.le) hquot
  let η : ℝ → E := fun s ↦ x (t - s)
  have hη0 : η 0 = x t := by simp [η]
  have hη_maps : Set.MapsTo η (Set.Icc (0 : ℝ) t) C := fun s hs ↦
    hx_mem (t - s) (sub_nonneg.mpr hs.2)
  have hsub0 : HasDerivAt (fun s : ℝ ↦ t - s) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub t
  have hdx0 : HasDerivAt x v_x (t - 0) := by simpa using hdx
  have hη_deriv : HasDerivWithinAt η (-v_x) (Set.Icc (0 : ℝ) t) 0 := by
    have hd := HasDerivAt.scomp (0 : ℝ) hdx0 hsub0
    rw [neg_one_smul] at hd
    exact hd.hasDerivWithinAt
  have hFη_deriv : HasDerivWithinAt (F ∘ η) (L (-v_x)) (Set.Icc (0 : ℝ) t) 0 :=
    (hη0 ▸ hF_diff).comp_hasDerivWithinAt 0 hη_deriv hη_maps
  let ψ : ℝ → ℝ := fun s ↦ inner ℝ (F (η s)) (η s - b)
  have hψ_deriv : HasDerivWithinAt ψ
      (inner ℝ (L (-v_x)) (x t - b) + inner ℝ (F (x t)) (-v_x)) (Set.Icc (0 : ℝ) t) 0 := by
    have h1 := HasDerivWithinAt.inner ℝ hFη_deriv (hη_deriv.sub_const b)
    simpa [η, add_comm] using h1
  have hdg0 : HasDerivAt (fun s ↦ fwGap C F (x s)) v_g (t - 0) := by simpa using hdg
  have hg_rev_deriv : HasDerivWithinAt (fun s ↦ fwGap C F (x (t - s))) (-v_g)
      (Set.Icc (0 : ℝ) t) 0 := by
    have hd := hdg0.comp (0 : ℝ) hsub0
    rw [mul_neg_one] at hd
    exact hd.hasDerivWithinAt
  have hnhds_t : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc (0 : ℝ) t \ {0}] 0 :=
    nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT ht_pos)
      fun s hs ↦ ⟨⟨hs.1.le, hs.2.le⟩, hs.1.ne'⟩)
  have hslope_ψ := (hasDerivWithinAt_iff_tendsto_slope.mp hψ_deriv).mono_left hnhds_t
  have hslope_g := (hasDerivWithinAt_iff_tendsto_slope.mp hg_rev_deriv).mono_left hnhds_t
  have hle_lim : inner ℝ (L (-v_x)) (x t - b) + inner ℝ (F (x t)) (-v_x) ≤ -v_g := by
    refine le_of_tendsto_of_tendsto hslope_ψ hslope_g
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht_pos) fun s hs ↦ ?_)
    have hψ_le : ψ s ≤ fwGap C F (x (t - s)) :=
      inner_sub_le_fwGap hC_comp F (x (t - s)) hb_lmo.1
    have hψ_0 : ψ 0 = fwGap C F (x (t - 0)) := by
      simp only [ψ, η, sub_zero]; exact hgap_eq.symm
    rw [slope, slope, vsub_eq_sub, vsub_eq_sub, sub_zero, hψ_0, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hψ_le _) (inv_nonneg.mpr hs.1.le)
  have hrew1 : inner ℝ (L (-v_x)) (x t - b) = inner ℝ (L v_x) v_x := by
    have hxb : x t - b = -v_x := by
      have hvx' : v_x = b - x t := hvx_eq.symm
      subst hvx'; abel
    rw [hxb, map_neg, inner_neg_neg]
  have hrew2 : inner ℝ (F (x t)) (-v_x) = fwGap C F (x t) := by
    have hxb : -v_x = x t - b := by
      have hvx' : v_x = b - x t := hvx_eq.symm
      subst hvx'; abel
    rw [hxb, ← hgap_eq]
  linarith

/-- **Chen–Kizilkale–Arcak differential Lyapunov inequality**: if `C` is nonempty, compact, and
convex in a real Hilbert space `E`, `F` is `C^1` and monotone on `C`, and `x : ℝ → E` is a
Carathéodory solution of `x'(t) ∈ fwBestResponse C F (x t)` on `[0, ∞)` taking values in `C`,
then `t ↦ fwGap C F (x t)` is differentiable almost everywhere on `(0, ∞)` with
`deriv (fun s ↦ fwGap C F (x s)) t ≤ -fwGap C F (x t)` a.e. -/
theorem ae_deriv_fwGap_le_of_isIntervalDiffInclusionSol [CompleteSpace E] {C : Set E}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) {F : E → E}
    (hF : ContDiffOn ℝ 1 F C) (hmono : GameTheory.IsMonotoneOperatorOn C F) {x : ℝ → E}
    (hx_sol : ODE.IsIntervalDiffInclusionSol (fwBestResponse C F) (Set.Ici 0) x)
    (hx_mem : ∀ t ≥ (0 : ℝ), x t ∈ C) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      HasDerivAt (fun s ↦ fwGap C F (x s)) (deriv (fun s ↦ fwGap C F (x s)) t) t ∧
        deriv (fun s ↦ fwGap C F (x s)) t ≤ -fwGap C F (x t) := by
  obtain ⟨Kv, hKv⟩ := lipschitzOnWith_fwGap_of_contDiffOn hC_ne hC_comp hC_conv hF
  have hx_lip := lipschitzOnWith_fwBestResponse_Ici hC_comp F hx_sol hx_mem
  let g : ℝ → ℝ := fun s ↦ fwGap C F (x s)
  have hg_lip : LipschitzOnWith (Kv * ⟨Metric.diam C, Metric.diam_nonneg⟩) g (Set.Ici 0) :=
    hKv.comp hx_lip fun s hs ↦ hx_mem s hs
  have hIoi_eq : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Icc]
    refine ⟨fun ht ↦ ?_, fun ⟨n, h1, _⟩ ↦ lt_of_lt_of_le Nat.one_div_pos_of_nat h1⟩
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt ht
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt t
    refine ⟨max n₁ n₂, ?_, ?_⟩
    · exact (Nat.one_div_le_one_div (le_max_left n₁ n₂)).trans hn₁.le
    · exact hn₂.le.trans (by exact_mod_cast (le_max_right n₁ n₂).trans (Nat.le_succ _))
  rw [hIoi_eq, ae_restrict_iUnion_iff]
  intro n
  set a : ℝ := 1 / ((n : ℝ) + 1)
  set b : ℝ := (n : ℝ) + 1
  rcases le_or_gt b a with hba | hab
  · have heq : Set.Icc a b = if a = b then {a} else ∅ := by
      split_ifs with h
      · rw [h, Set.Icc_self]
      · exact Set.Icc_eq_empty (not_le_of_gt (lt_of_le_of_ne hba (Ne.symm h)))
    rw [heq]; split_ifs <;> simp
  · have hsub_Ici : Set.Icc a b ⊆ Set.Ici 0 := fun _ hs ↦
      (Nat.one_div_pos_of_nat.le : (0 : ℝ) ≤ a).trans hs.1
    obtain ⟨vg, _, _, hae_g⟩ :=
      ODE.lipschitzOnWith_isAbsolutelyContinuousOn hab.le (hg_lip.mono hsub_Ici)
    obtain ⟨_, hae_x⟩ := hx_sol.ae_hasDerivAt_mem hab.le hsub_Ici
    filter_upwards [hae_g, hae_x, ae_restrict_mem measurableSet_Icc] with t
      ⟨hdg, _⟩ ⟨hdx, hvm⟩ htmem
    have hveq : vg t = deriv g t := hdg.deriv.symm
    rw [hveq] at hdg
    exact ⟨hdg, deriv_fwGap_le_of_pointwise hC_comp hC_conv hF hmono hx_mem
      (lt_of_lt_of_le Nat.one_div_pos_of_nat htmem.1) hdx hvm hdg⟩

/-- **Chen–Kizilkale–Arcak exponential Lyapunov decay**: if `C` is nonempty, compact, and convex
in a real Hilbert space `E`, `F` is `C^1` and monotone on `C`, and `x : ℝ → E` is a Carathéodory
solution of `x'(t) ∈ fwBestResponse C F (x t)` on `[0, ∞)` taking values in `C`, then
`fwGap C F (x t) ≤ Real.exp (-t) * fwGap C F (x 0)` for all `t ≥ 0`. -/
theorem fwGap_le_exp_neg_mul_of_isIntervalDiffInclusionSol [CompleteSpace E] {C : Set E}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) {F : E → E}
    (hF : ContDiffOn ℝ 1 F C) (hmono : GameTheory.IsMonotoneOperatorOn C F) {x : ℝ → E}
    (hx_sol : ODE.IsIntervalDiffInclusionSol (fwBestResponse C F) (Set.Ici 0) x)
    (hx_mem : ∀ t ≥ (0 : ℝ), x t ∈ C) {t : ℝ} (ht : 0 ≤ t) :
    fwGap C F (x t) ≤ Real.exp (-t) * fwGap C F (x 0) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  obtain ⟨Kv, hKv⟩ := lipschitzOnWith_fwGap_of_contDiffOn hC_ne hC_comp hC_conv hF
  have hx_lip := lipschitzOnWith_fwBestResponse_Ici hC_comp F hx_sol hx_mem
  let g : ℝ → ℝ := fun s ↦ fwGap C F (x s)
  let Kg : ℝ≥0 := Kv * ⟨Metric.diam C, Metric.diam_nonneg⟩
  have hg_lip : LipschitzOnWith Kg g (Set.Ici 0) :=
    hKv.comp hx_lip fun s hs ↦ hx_mem s hs
  have hg_lip_Icc : LipschitzOnWith Kg g (Set.Icc 0 t) :=
    hg_lip.mono Set.Icc_subset_Ici_self
  obtain ⟨Mg, hMg⟩ :=
    (isCompact_Icc.image_of_continuousOn hg_lip_Icc.continuousOn).isBounded.exists_norm_le
  let Kexp : ℝ≥0 := ⟨Real.exp t, (Real.exp_pos t).le⟩
  have hexp_lip : LipschitzOnWith Kexp Real.exp (Set.Icc 0 t) :=
    Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (f' := fun s ↦ ContinuousLinearMap.toSpanSingleton ℝ (Real.exp s))
      (fun s _ ↦ (Real.hasDerivAt_exp s).hasFDerivAt.hasFDerivWithinAt)
      (fun s hs ↦ by
        rw [← NNReal.coe_le_coe]
        refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos t).le fun u ↦ ?_
        simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs,
          abs_mul, abs_of_pos (Real.exp_pos s)]
        have hexp_le : Real.exp s ≤ (Kexp : ℝ) := Real.exp_le_exp.mpr hs.2
        nlinarith [abs_nonneg u])
      (convex_Icc 0 t)
  let h : ℝ → ℝ := fun s ↦ g s * Real.exp s
  let Kh : ℝ≥0 := Kg * Kexp + ⟨max Mg 0, le_max_right _ _⟩ * Kexp
  have hh_lip : LipschitzOnWith Kh h (Set.Icc 0 t) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro s₁ hs₁ s₂ hs₂
    have hg1 := lipschitzOnWith_iff_dist_le_mul.mp hg_lip_Icc s₁ hs₁ s₂ hs₂
    have he1 := lipschitzOnWith_iff_dist_le_mul.mp hexp_lip s₁ hs₁ s₂ hs₂
    have hg_bdd : |g s₂| ≤ max Mg 0 :=
      (hMg (g s₂) ⟨s₂, hs₂, rfl⟩).trans (le_max_left _ _)
    have he_bdd : |Real.exp s₁| ≤ Real.exp t := by
      rw [abs_of_pos (Real.exp_pos s₁)]; exact Real.exp_le_exp.mpr hs₁.2
    have hsplit : g s₁ * Real.exp s₁ - g s₂ * Real.exp s₂ =
        (g s₁ - g s₂) * Real.exp s₁ + g s₂ * (Real.exp s₁ - Real.exp s₂) := by ring
    have hKexp : (Kexp : ℝ) = Real.exp t := rfl
    have hKh : (Kh : ℝ) = (Kg : ℝ) * Real.exp t + max Mg 0 * Real.exp t := rfl
    rw [hKexp] at he1
    rw [Real.dist_eq, hsplit]
    calc |(g s₁ - g s₂) * Real.exp s₁ + g s₂ * (Real.exp s₁ - Real.exp s₂)|
        ≤ |(g s₁ - g s₂) * Real.exp s₁| + |g s₂ * (Real.exp s₁ - Real.exp s₂)| :=
          abs_add_le _ _
      _ = |g s₁ - g s₂| * |Real.exp s₁| + |g s₂| * |Real.exp s₁ - Real.exp s₂| := by
          rw [abs_mul, abs_mul]
      _ ≤ ((Kg : ℝ) * dist s₁ s₂) * Real.exp t +
            max Mg 0 * (Real.exp t * dist s₁ s₂) :=
          add_le_add (mul_le_mul hg1 he_bdd (abs_nonneg _) (by positivity))
            (mul_le_mul hg_bdd he1 (abs_nonneg _) (by positivity))
      _ = (Kh : ℝ) * dist s₁ s₂ := by rw [hKh]; ring
  obtain ⟨vh, hvh_int, hvh_rep, hvh_ae⟩ :=
    ODE.lipschitzOnWith_isAbsolutelyContinuousOn ht_pos.le hh_lip
  have hae_deriv := ae_deriv_fwGap_le_of_isIntervalDiffInclusionSol
    hC_ne hC_comp hC_conv hF hmono hx_sol hx_mem
  have hae_deriv_Icc : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
      HasDerivAt g (deriv g s) s ∧ deriv g s ≤ -g s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    rw [ae_restrict_iff' measurableSet_Ioi] at hae_deriv
    have hne0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [hae_deriv, hne0] with s hs hs0 hsmem
    exact hs (lt_of_le_of_ne hsmem.1 hs0.symm)
  have hvh_nonpos : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) t)), vh s ≤ 0 := by
    filter_upwards [hvh_ae, hae_deriv_Icc] with s ⟨hdh, _⟩ ⟨hdg, hle⟩
    have hmul : HasDerivAt h (deriv g s * Real.exp s + g s * Real.exp s) s :=
      hdg.mul (Real.hasDerivAt_exp s)
    rw [hdh.unique hmul]
    nlinarith [Real.exp_pos s]
  have hint_nonpos : ∫ s in (0 : ℝ)..t, vh s ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht_pos.le, setIntegral_congr_set Ioc_ae_eq_Icc]
    exact integral_nonpos_of_ae hvh_nonpos
  have hh_le : h t ≤ h 0 := by
    rw [hvh_rep t ⟨ht_pos.le, le_rfl⟩]
    linarith
  have hgt_mul : g t * Real.exp t ≤ g 0 := by
    simpa [h] using hh_le
  calc g t = (g t * Real.exp t) * Real.exp (-t) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ g 0 * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right hgt_mul (Real.exp_pos (-t)).le
    _ = Real.exp (-t) * fwGap C F (x 0) := by rw [mul_comm]

/-- Strict gap decay along `fwBestResponse` trajectories starting outside
`GameTheory.viSolSet C F`. -/
theorem fwGap_lt_of_notMem_viSolSet [CompleteSpace E] {C : Set E} (hC_ne : C.Nonempty)
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) {F : E → E} (hF : ContDiffOn ℝ 1 F C)
    (hmono : GameTheory.IsMonotoneOperatorOn C F) {x : ℝ → E}
    (hx_sol : ODE.IsIntervalDiffInclusionSol (fwBestResponse C F) (Set.Ici 0) x)
    (hx_mem : ∀ t ≥ (0 : ℝ), x t ∈ C) (hx0 : x 0 ∉ GameTheory.viSolSet C F) {t : ℝ} (ht : 0 < t) :
    fwGap C F (x t) < fwGap C F (x 0) := by
  have hdec := fwGap_le_exp_neg_mul_of_isIntervalDiffInclusionSol
    hC_ne hC_comp hC_conv hF hmono hx_sol hx_mem ht.le
  have hpos : 0 < fwGap C F (x 0) := lt_of_le_of_ne (fwGap_nonneg hC_comp F (hx_mem 0 le_rfl))
    (fun h0 ↦ hx0 ((fwGap_eq_zero_iff_mem_viSolSet hC_comp F (hx_mem 0 le_rfl)).mp h0.symm))
  have hexp : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  nlinarith

/-- Zero-gap invariance along `fwBestResponse` trajectories starting inside
`GameTheory.viSolSet C F`. -/
theorem fwGap_eq_zero_of_mem_viSolSet [CompleteSpace E] {C : Set E} (hC_ne : C.Nonempty)
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) {F : E → E} (hF : ContDiffOn ℝ 1 F C)
    (hmono : GameTheory.IsMonotoneOperatorOn C F) {x : ℝ → E}
    (hx_sol : ODE.IsIntervalDiffInclusionSol (fwBestResponse C F) (Set.Ici 0) x)
    (hx_mem : ∀ t ≥ (0 : ℝ), x t ∈ C) (hx0 : x 0 ∈ GameTheory.viSolSet C F) {t : ℝ} (ht : 0 ≤ t) :
    fwGap C F (x t) = 0 := by
  have hdec := fwGap_le_exp_neg_mul_of_isIntervalDiffInclusionSol
    hC_ne hC_comp hC_conv hF hmono hx_sol hx_mem ht
  have h0 : fwGap C F (x 0) = 0 :=
    (fwGap_eq_zero_iff_mem_viSolSet hC_comp F (hx_mem 0 le_rfl)).mpr hx0
  rw [h0, mul_zero] at hdec
  exact le_antisymm hdec (fwGap_nonneg hC_comp F (hx_mem t ht))

end BestResponse

end Optimization
