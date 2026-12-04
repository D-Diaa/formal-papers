/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.GameTheory.CommonLines.Defs
public import PaperLib.Optimization.GameTheory.CommonLines.InverseWaiting
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Optimization.GameTheory.CommonLines.InducedFlow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Social Optimum and Price of Anarchy in Congested Common-Lines Networks

This module formalizes the mathematical theory of system-optimal flow assignment and Price of
Anarchy in congested single-OD common-lines transit networks:

1. **Strategy-to-line social optimum reduction**:
   - `TransitNetwork.lineTotalCost_le_strategyTotalCost` and
     `TransitNetwork.exists_isInducedFlow_strategyTotalCost_eq_lineTotalCost`:
     the minimum total waiting time `\sum_s h_s \tau_s(v)` over strategy flows inducing a given
     line flow `v` equals `\max_i (v_i / f_i(v_i))`.
   - `PaperLib.Optimization.CommonLines.TransitNetwork.isSocialOptimumStrategy_iff_line` and
     `PaperLib.Optimization.CommonLines.TransitNetwork.exists_isSocialOptimumStrategy_of_line`:
     equivalence between strategy-flow social optima and line-flow social optima.
2. **Implicit marginal multiplier `\psi_\alpha(\lambda)` and `\bar{\lambda}(\alpha)`**:
   - `PaperLib.Optimization.CommonLines.TransitNetwork.socialMultiplierSum`
     (`\psi_\alpha(\lambda)`) and
     `PaperLib.Optimization.CommonLines.TransitNetwork.socialMultiplier` (`\bar{\lambda}(\alpha)`):
     existence, uniqueness, strict monotonicity and continuity in `\alpha` when `w_i` are strictly
     concave and `C^1`, active-line rational formula, and critical threshold criteria.
-/

public section

open Filter Set
open scoped Topology BigOperators

namespace PaperLib.Optimization.CommonLines

namespace TransitNetwork

/-! ### 1. Strategy-to-Line Social Optimum Reduction -/

section StrategyReduction
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (net : TransitNetwork ι)

/-- For any nonnegative strategy flow `h` inducing a line flow `v`, the strategy waiting sum
`\sum_s h_s \tau_s(v)` dominates `\max_i (v_i / f_i(v_i))`. -/
theorem lineSocialWaitingCost_le_sum_strategyRate [Nonempty ι] (hnet : net.IsCongested)
    {h : Strategy ι → ℝ} (hh : ∀ s, 0 ≤ h s) {v : ι → ℝ} (hind : net.IsInducedFlow h v) :
    net.lineSocialWaitingCost v ≤ ∑ s : Strategy ι, h s * net.strategyRate v s := by
  rw [lineSocialWaitingCost_def, Finset.sup'_le_iff]
  intro i _
  have hfi : 0 < net.freq i (v i) := (hnet i).pos (hind.1 i)
  have hratio : v i / net.freq i (v i) =
      ∑ s : Strategy ι, if i ∈ s.1 then h s * net.strategyRate v s else 0 := by
    rw [div_eq_iff hfi.ne']
    nth_rw 1 [hind.2 i]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> ring
  rw [hratio]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (hh s) (net.strategyRate_pos hnet hind.1 s).le

/-- Total strategy cost dominates line-level social cost for every nonnegative strategy flow `h`
inducing `v`. -/
theorem lineTotalCost_le_strategyTotalCost [Nonempty ι] (hnet : net.IsCongested)
    {h : Strategy ι → ℝ} (hh : ∀ s, 0 ≤ h s) {v : ι → ℝ} (hind : net.IsInducedFlow h v) :
    net.lineTotalCost v ≤ net.strategyTotalCost h := by
  have heq_ind : net.inducedFlow h = v := hind.inducedFlow_eq net hnet hh
  rw [net.strategyTotalCost_eq_sum_rate_add_travel hind heq_ind, lineTotalCost_def]
  linarith [net.lineSocialWaitingCost_le_sum_strategyRate hnet hh hind]

/-- Every domain-feasible line flow `v` is induced by a nonnegative strategy flow `h` whose
total strategy cost equals `net.lineTotalCost v`. -/
theorem exists_isInducedFlow_strategyTotalCost_eq_lineTotalCost [Nonempty ι]
    (hnet : net.IsCongested) {v : ι → ℝ} (hv : net.IsLineFlowInDomain v) :
    ∃ h : Strategy ι → ℝ,
      (∀ s, 0 ≤ h s) ∧ net.IsInducedFlow h v ∧ net.strategyTotalCost h = net.lineTotalCost v := by
  obtain ⟨h, hh, hind, hsum_rate, _⟩ := net.exists_isInducedFlow_of_lineFlow hnet hv
  refine ⟨h, hh, hind, ?_⟩
  have heq_ind : net.inducedFlow h = v := hind.inducedFlow_eq net hnet hh
  rw [net.strategyTotalCost_eq_sum_rate_add_travel hind heq_ind, hsum_rate, lineTotalCost_def]
  ring

/-- A feasible strategy flow `h` is a strategy-level social optimum if and only if its induced
line flow `v = net.inducedFlow h` is a line-level social optimum and `h` attains
`net.strategyTotalCost h = net.lineTotalCost v`. -/
theorem isSocialOptimumStrategy_iff_line [Nonempty ι] (hnet : net.IsCongested)
    {x : ℝ} {h : Strategy ι → ℝ} (hfeas : net.IsFeasibleStrategyFlow x h) :
    net.IsSocialOptimumStrategy x h ↔
      net.IsSocialOptimumLine x (net.inducedFlow h) ∧
        net.strategyTotalCost h = net.lineTotalCost (net.inducedFlow h) := by
  obtain ⟨hh, hh_sum, hEx⟩ := hfeas
  have hind : net.IsInducedFlow h (net.inducedFlow h) := net.isInducedFlow_inducedFlow hEx
  have hv_feas : net.IsFeasibleLineFlow x (net.inducedFlow h) :=
    ⟨hind.1, (hind.sum_eq net hnet).trans hh_sum⟩
  constructor
  · intro hopt
    obtain ⟨h0, hh0, hind0, hcost0⟩ :=
      net.exists_isInducedFlow_strategyTotalCost_eq_lineTotalCost hnet hind.1
    have h0_feas : net.IsFeasibleStrategyFlow x h0 :=
      ⟨hh0, ((hind0.sum_eq net hnet).symm.trans (hind.sum_eq net hnet)).trans hh_sum, ⟨_, hind0⟩⟩
    have hle0 := hopt.2 h0 h0_feas
    have hge0 := net.lineTotalCost_le_strategyTotalCost hnet hh hind
    have hcost_eq : net.strategyTotalCost h = net.lineTotalCost (net.inducedFlow h) :=
      le_antisymm (hle0.trans_eq hcost0) hge0
    refine ⟨⟨hv_feas, fun v' hv' ↦ ?_⟩, hcost_eq⟩
    obtain ⟨h', hh', hind', hcost'⟩ :=
      net.exists_isInducedFlow_strategyTotalCost_eq_lineTotalCost hnet hv'.1
    have h'_feas : net.IsFeasibleStrategyFlow x h' :=
      ⟨hh', (hind'.sum_eq net hnet).symm.trans hv'.2, ⟨_, hind'⟩⟩
    rw [← hcost_eq, ← hcost']
    exact hopt.2 h' h'_feas
  · rintro ⟨hv_opt, hcost_eq⟩
    refine ⟨⟨hh, hh_sum, hEx⟩, fun h' ⟨hh', hh'_sum, hEx'⟩ ↦ ?_⟩
    have hind' : net.IsInducedFlow h' (net.inducedFlow h') := net.isInducedFlow_inducedFlow hEx'
    have hv'_feas : net.IsFeasibleLineFlow x (net.inducedFlow h') :=
      ⟨hind'.1, (hind'.sum_eq net hnet).trans hh'_sum⟩
    calc
      net.strategyTotalCost h = net.lineTotalCost (net.inducedFlow h) := hcost_eq
      _ ≤ net.lineTotalCost (net.inducedFlow h') := hv_opt.2 _ hv'_feas
      _ ≤ net.strategyTotalCost h' := net.lineTotalCost_le_strategyTotalCost hnet hh' hind'

/-- Lifting a line-level social optimum `v` to a strategy-level social optimum `h` inducing `v`. -/
theorem exists_isSocialOptimumStrategy_of_line [Nonempty ι] (hnet : net.IsCongested)
    {x : ℝ} {v : ι → ℝ} (hv_opt : net.IsSocialOptimumLine x v) :
    ∃ h : Strategy ι → ℝ, net.IsSocialOptimumStrategy x h ∧ net.IsInducedFlow h v := by
  obtain ⟨h, hh, hind, hcost⟩ :=
    net.exists_isInducedFlow_strategyTotalCost_eq_lineTotalCost hnet hv_opt.1.1
  have heq_ind : net.inducedFlow h = v := hind.inducedFlow_eq net hnet hh
  have hfeas : net.IsFeasibleStrategyFlow x h :=
    ⟨hh, (hind.sum_eq net hnet).symm.trans hv_opt.1.2, ⟨v, hind⟩⟩
  refine ⟨h, (net.isSocialOptimumStrategy_iff_line hnet hfeas).mpr ⟨?_, ?_⟩, hind⟩
  · simpa [heq_ind] using hv_opt
  · simpa [heq_ind] using hcost

end StrategyReduction

/-! ### 2. Implicit Marginal Multiplier `\psi_\alpha(\lambda)` and `\bar{\lambda}(\alpha)` -/

section Multiplier

private theorem continuousOn_sum {ι α : Type*} {s : Finset ι} {f : ι → α → ℝ}
    [TopologicalSpace α] {t : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_sum {ι α : Type*} {s : Finset ι} {f : ι → α → ℝ} {l : Filter α}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem isOpen_isOpenDomainVal (vBar : WithTop ℝ) :
    IsOpen {v : ℝ | IsOpenDomainVal vBar v} := by
  cases vBar with
  | top =>
    have heq : {v : ℝ | IsOpenDomainVal ⊤ v} = Set.Ioi 0 := by
      ext v; simp [isOpenDomainVal_iff, WithTop.coe_lt_top]
    rw [heq]; exact isOpen_Ioi
  | coe b =>
    have heq : {v : ℝ | IsOpenDomainVal (b : WithTop ℝ) v} = Set.Ioo 0 b := by
      ext v; simp [isOpenDomainVal_iff]
    rw [heq]; exact isOpen_Ioo

private theorem freq_hasDerivAt_and_nonpos {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar)
    (hf1 : ContDiffOn ℝ 1 f {v | IsDomainVal vBar v})
    {v : ℝ} (hv : IsOpenDomainVal vBar v) :
    HasDerivAt f (deriv f v) v ∧ deriv f v ≤ 0 := by
  have hopen_nhds : {u | IsOpenDomainVal vBar u} ∈ 𝓝 v :=
    (isOpen_isOpenDomainVal vBar).mem_nhds hv
  have hnhds : {u | IsDomainVal vBar u} ∈ 𝓝 v :=
    Filter.mem_of_superset hopen_nhds fun _ hu ↦ hu.isDomainVal
  have hdiff : DifferentiableAt ℝ f v :=
    (hf1.differentiableOn one_ne_zero).differentiableAt hnhds
  refine ⟨hdiff.hasDerivAt, ?_⟩
  have htend : Filter.Tendsto (slope f v) (𝓝[>] v) (𝓝 (deriv f v)) :=
    (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).mono_left (nhdsGT_le_nhdsNE _)
  refine le_of_tendsto htend ?_
  filter_upwards [nhdsWithin_le_nhds hopen_nhds, self_mem_nhdsWithin] with y hy_open (hy_gt : v < y)
  have hanti := hf.strictAntiOn.antitoneOn hv.isDomainVal hy_open.isDomainVal hy_gt.le
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hanti) (sub_nonneg.mpr hy_gt.le)

/-- Differentiability of `invWaiting (net.freq i) (net.satFlow i)` at `\alpha > 0` when `f_i` is
`C^1` on `[0, \bar{v}_i)`. -/
theorem invWaiting_differentiableAt_of_c1 {ι : Type*} (net : TransitNetwork ι)
    (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    (i : ι) {α : ℝ} (hα : 0 < α) :
    DifferentiableAt ℝ (invWaiting (net.freq i) (net.satFlow i)) α := by
  obtain ⟨hd, hle⟩ :=
    freq_hasDerivAt_and_nonpos (hnet i) (hf1 i) (invWaiting_mem_openDomain (hnet i) hα)
  exact (hasDerivAt_invWaiting (hnet i) hα hd hle).differentiableAt

private theorem deriv_invWaiting_pos_of_c1 {ι : Type*} (net : TransitNetwork ι)
    (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    (i : ι) {α : ℝ} (hα : 0 < α) :
    0 < deriv (invWaiting (net.freq i) (net.satFlow i)) α := by
  obtain ⟨hd, hle⟩ :=
    freq_hasDerivAt_and_nonpos (hnet i) (hf1 i) (invWaiting_mem_openDomain (hnet i) hα)
  exact deriv_invWaiting_pos (hnet i) hα hd hle

/-- Extension of concavity from `(0, \infty)` to `[0, \infty)` by continuity at `0`. -/
theorem concaveOn_Ici_of_Ioi {w : ℝ → ℝ}
    (hw_conc : ConcaveOn ℝ (Set.Ioi 0) w) (hw_cont : ContinuousOn w (Set.Ici 0)) :
    ConcaveOn ℝ (Set.Ici 0) w := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let seq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n ↦ inv_pos.mpr (by positivity)
  have hseq_lim : Filter.Tendsto seq Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hx_lim : Filter.Tendsto (fun n ↦ x + seq n) Filter.atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add hseq_lim
  have hy_lim : Filter.Tendsto (fun n ↦ y + seq n) Filter.atTop (𝓝 y) := by
    simpa using tendsto_const_nhds.add hseq_lim
  have hxy_lim : Filter.Tendsto (fun n ↦ a * (x + seq n) + b * (y + seq n)) Filter.atTop
      (𝓝 (a * x + b * y)) :=
    (tendsto_const_nhds.mul hx_lim).add (tendsto_const_nhds.mul hy_lim)
  have hwx : Filter.Tendsto (fun n ↦ w (x + seq n)) Filter.atTop (𝓝 (w x)) :=
    (hw_cont.continuousWithinAt hx).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hx_lim, Filter.Eventually.of_forall fun n ↦ by
        exact Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hx, hseq_pos n])⟩)
  have hwy : Filter.Tendsto (fun n ↦ w (y + seq n)) Filter.atTop (𝓝 (w y)) :=
    (hw_cont.continuousWithinAt hy).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hy_lim, Filter.Eventually.of_forall fun n ↦ by
        exact Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hy, hseq_pos n])⟩)
  have hwxy : Filter.Tendsto (fun n ↦ w (a * (x + seq n) + b * (y + seq n))) Filter.atTop
      (𝓝 (w (a * x + b * y))) :=
    (hw_cont.continuousWithinAt (convex_Ici 0 hx hy ha hb hab)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hxy_lim, Filter.Eventually.of_forall fun n ↦ by
        have h1 : 0 ≤ a * (x + seq n) :=
          mul_nonneg ha (by linarith [Set.mem_Ici.mp hx, hseq_pos n])
        have h2 : 0 ≤ b * (y + seq n) :=
          mul_nonneg hb (by linarith [Set.mem_Ici.mp hy, hseq_pos n])
        exact Set.mem_Ici.mpr (add_nonneg h1 h2)⟩)
  refine le_of_tendsto_of_tendsto ((tendsto_const_nhds.mul hwx).add (tendsto_const_nhds.mul hwy))
    hwxy (Filter.Eventually.of_forall fun n ↦ ?_)
  exact hw_conc.2 (Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hx, hseq_pos n]))
    (Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hy, hseq_pos n])) ha hb hab

variable {ι : Type*} [Fintype ι] (net : TransitNetwork ι)

/-- The KKT marginal multiplier sum
`\psi_\alpha(\lambda) = \sum_{i \in I} \max(0, \lambda - t_i) w'_i(\alpha)`. -/
@[expose] noncomputable def socialMultiplierSum (α lam : ℝ) : ℝ :=
  ∑ i, max 0 (lam - net.travelTime i) *
    deriv (invWaiting (net.freq i) (net.satFlow i)) α

/-- Definitional expansion of `socialMultiplierSum`. -/
theorem socialMultiplierSum_def (α lam : ℝ) :
    net.socialMultiplierSum α lam =
      ∑ i, max 0 (lam - net.travelTime i) *
        deriv (invWaiting (net.freq i) (net.satFlow i)) α := rfl

/-- `\psi_\alpha(\lambda) = 0` whenever `\lambda \le \min_i t_i`. -/
theorem socialMultiplierSum_eq_zero_of_le_min [Nonempty ι] {α lam : ℝ}
    (hlam : lam ≤ Finset.univ.inf' Finset.univ_nonempty net.travelTime) :
    net.socialMultiplierSum α lam = 0 := by
  rw [socialMultiplierSum_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hti : lam ≤ net.travelTime i :=
    hlam.trans (Finset.inf'_le net.travelTime (Finset.mem_univ i))
  rw [max_eq_left (sub_nonpos.mpr hti), zero_mul]

/-- Continuity of `\lambda \mapsto \psi_\alpha(\lambda)` for fixed `\alpha`. -/
theorem continuous_socialMultiplierSum_right (α : ℝ) :
    Continuous (fun lam ↦ net.socialMultiplierSum α lam) := by
  refine continuous_iff_continuousAt.mpr fun lam ↦ ?_
  have hcontOn : ContinuousOn (fun u ↦ net.socialMultiplierSum α u) Set.univ := by
    unfold socialMultiplierSum
    refine continuousOn_sum fun i _ ↦ ?_
    exact ((continuous_const.max (continuous_id.sub continuous_const)).mul
      continuous_const).continuousOn
  exact hcontOn.continuousAt Filter.univ_mem

/-- Strict monotonicity of `\lambda \mapsto \psi_\alpha(\lambda)` on `[\min_i t_i, \infty)` when
`w'_i(\alpha) > 0`. -/
theorem strictMonoOn_socialMultiplierSum_right [Nonempty ι] (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (fun lam ↦ net.socialMultiplierSum α lam)
      (Set.Ici (Finset.univ.inf' Finset.univ_nonempty net.travelTime)) := by
  intro lam₁ hlam₁ lam₂ _ hlt
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty net.travelTime
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i0, Finset.mem_univ i0, ?_⟩
  · exact mul_le_mul_of_nonneg_right (max_le_max_left 0 (sub_le_sub_right hlt.le _))
      (deriv_invWaiting_nonneg (hnet i) hα)
  · have ht0 : net.travelTime i0 ≤ lam₁ := by rw [← hi0]; exact Set.mem_Ici.mp hlam₁
    rw [max_eq_right (sub_nonneg.mpr ht0), max_eq_right (sub_nonneg.mpr (ht0.trans hlt.le))]
    exact mul_lt_mul_of_pos_right (sub_lt_sub_right hlt _)
      (net.deriv_invWaiting_pos_of_c1 hnet hf1 i0 hα)

/-- Divergence `\psi_\alpha(\lambda) \to +\infty` as `\lambda \to +\infty`. -/
theorem tendsto_socialMultiplierSum_atTop [Nonempty ι] (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun lam ↦ net.socialMultiplierSum α lam) Filter.atTop Filter.atTop := by
  let i0 := Classical.arbitrary ι
  have hdw_pos : 0 < deriv (invWaiting (net.freq i0) (net.satFlow i0)) α :=
    net.deriv_invWaiting_pos_of_c1 hnet hf1 i0 hα
  have hge : ∀ᶠ lam in Filter.atTop,
      (lam - net.travelTime i0) * deriv (invWaiting (net.freq i0) (net.satFlow i0)) α ≤
        net.socialMultiplierSum α lam := by
    refine Filter.eventually_atTop.mpr ⟨net.travelTime i0, fun lam hlam ↦ ?_⟩
    have hterm : (lam - net.travelTime i0) * deriv (invWaiting (net.freq i0) (net.satFlow i0)) α =
        max 0 (lam - net.travelTime i0) * deriv (invWaiting (net.freq i0) (net.satFlow i0)) α := by
      rw [max_eq_right (sub_nonneg.mpr hlam)]
    rw [hterm, socialMultiplierSum_def]
    refine Finset.single_le_sum
      (f := fun i ↦ max 0 (lam - net.travelTime i) *
        deriv (invWaiting (net.freq i) (net.satFlow i)) α)
      (fun i _ ↦ mul_nonneg (le_max_left 0 _) (deriv_invWaiting_nonneg (hnet i) hα))
      (Finset.mem_univ i0)
  have hconst : Filter.Tendsto (fun _ : ℝ ↦ -net.travelTime i0) Filter.atTop
      (𝓝 (-net.travelTime i0)) := tendsto_const_nhds
  have hlin : Filter.Tendsto
      (fun lam : ℝ ↦ (lam - net.travelTime i0) *
        deriv (invWaiting (net.freq i0) (net.satFlow i0)) α)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const hdw_pos (Filter.tendsto_id.atTop_add hconst)
  exact Filter.tendsto_atTop_mono' Filter.atTop hge hlin

/-- **Proposition (`prop:psidecr`)**: when `w_i` are strictly concave and differentiable on
`(0, \infty)` and `\lambda > \min_i t_i`, `\alpha \mapsto \psi_\alpha(\lambda)` is strictly
antitone on `(0, \infty)`. -/
theorem strictAntiOn_socialMultiplierSum_left [Nonempty ι] (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    (hw_strict : ∀ i, StrictConcaveOn ℝ (Set.Ioi 0)
      (invWaiting (net.freq i) (net.satFlow i)))
    {lam : ℝ} (hlam : Finset.univ.inf' Finset.univ_nonempty net.travelTime < lam) :
    StrictAntiOn (fun α ↦ net.socialMultiplierSum α lam) (Set.Ioi 0) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty net.travelTime
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i0, Finset.mem_univ i0, ?_⟩
  · have hanti_i : AntitoneOn (deriv (invWaiting (net.freq i) (net.satFlow i))) (Set.Ioi 0) :=
      (hw_strict i).concaveOn.antitoneOn_deriv fun α hα ↦
        net.invWaiting_differentiableAt_of_c1 hnet hf1 i hα
    exact mul_le_mul_of_nonneg_left (hanti_i hα₁ hα₂ hlt.le) (le_max_left 0 _)
  · have ht0_lt : net.travelTime i0 < lam := by rw [← hi0]; exact hlam
    have hanti_i0 : StrictAntiOn (deriv (invWaiting (net.freq i0) (net.satFlow i0))) (Set.Ioi 0) :=
      (hw_strict i0).strictAntiOn_deriv fun α hα ↦
        net.invWaiting_differentiableAt_of_c1 hnet hf1 i0 hα
    exact mul_lt_mul_of_pos_left (hanti_i0 hα₁ hα₂ hlt) (lt_max_of_lt_right (sub_pos.mpr ht0_lt))

/-- Continuity of `\alpha \mapsto \psi_\alpha(\lambda)` on `(0, \infty)` when each `f_i` is
`C^1`. -/
theorem continuousOn_socialMultiplierSum_left (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    (lam : ℝ) :
    ContinuousOn (fun α ↦ net.socialMultiplierSum α lam) (Set.Ioi 0) := by
  unfold socialMultiplierSum
  refine continuousOn_sum fun i _ ↦ ?_
  have hf1_open : ContDiffOn ℝ 1 (net.freq i) {v | IsOpenDomainVal (net.satFlow i) v} :=
    (hf1 i).mono fun _ hv ↦ hv.isDomainVal
  have hf'_cont : ContinuousOn (deriv (net.freq i)) {v | IsOpenDomainVal (net.satFlow i) v} :=
    ContDiffOn.continuousOn_deriv_of_isOpen
      hf1_open (isOpen_isOpenDomainVal (net.satFlow i)) le_rfl
  exact continuousOn_const.mul
    (continuousOn_deriv_invWaiting (hnet i)
      (fun _ hv ↦ (freq_hasDerivAt_and_nonpos (hnet i) (hf1 i) hv).1)
      (fun _ hv ↦ (freq_hasDerivAt_and_nonpos (hnet i) (hf1 i) hv).2) hf'_cont)

/-- Existence and uniqueness of `\bar{\lambda}(\alpha) > \min_i t_i` solving
`\psi_\alpha(\lambda) = 1` for every `\alpha > 0`. -/
theorem existsUnique_socialMultiplier [Nonempty ι] (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    {α : ℝ} (hα : 0 < α) :
    ∃! lam : ℝ,
      Finset.univ.inf' Finset.univ_nonempty net.travelTime < lam ∧
        net.socialMultiplierSum α lam = 1 := by
  let tmin := Finset.univ.inf' Finset.univ_nonempty net.travelTime
  obtain ⟨u, hu⟩ :=
    Filter.eventually_atTop.mp
      (Filter.tendsto_atTop.mp (net.tendsto_socialMultiplierSum_atTop hnet hf1 hα) 1)
  let b := max (tmin + 1) u
  have hb_gt : tmin < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hb_ge1 : 1 ≤ net.socialMultiplierSum α b := hu b (le_max_right _ _)
  have hmem : (1 : ℝ) ∈ Set.Icc (net.socialMultiplierSum α tmin) (net.socialMultiplierSum α b) := by
    rw [net.socialMultiplierSum_eq_zero_of_le_min (α := α) le_rfl]
    exact ⟨zero_le_one, hb_ge1⟩
  obtain ⟨lam, hlam_Icc, hlam_eq⟩ :=
    intermediate_value_Icc hb_gt.le (net.continuous_socialMultiplierSum_right α).continuousOn hmem
  have hlam_gt : tmin < lam := by
    rcases eq_or_lt_of_le hlam_Icc.1 with rfl | hlt
    · dsimp only at hlam_eq
      rw [net.socialMultiplierSum_eq_zero_of_le_min (α := α) le_rfl] at hlam_eq
      norm_num at hlam_eq
    · exact hlt
  refine ⟨lam, ⟨hlam_gt, hlam_eq⟩, fun lam' ⟨hlam'_gt, hlam'_eq⟩ ↦ ?_⟩
  exact (net.strictMonoOn_socialMultiplierSum_right hnet hf1 hα).injOn
    hlam'_gt.le hlam_gt.le (hlam'_eq.trans hlam_eq.symm)

/-- The implicit marginal multiplier function `\bar{\lambda}(\alpha)` defined as the unique
solution to `\psi_\alpha(\bar{\lambda}(\alpha)) = 1`. -/
noncomputable def socialMultiplier [Nonempty ι] (α : ℝ) : ℝ := by
  classical
  exact if h : net.IsCongested ∧
      (∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v}) ∧ 0 < α then
    Classical.choose (net.existsUnique_socialMultiplier h.1 h.2.1 h.2.2).exists
  else 0

/-- Lower bound `\min_i t_i < \bar{\lambda}(\alpha)` for `\alpha > 0`. -/
theorem min_travelTime_lt_socialMultiplier [Nonempty ι] (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    {α : ℝ} (hα : 0 < α) :
    Finset.univ.inf' Finset.univ_nonempty net.travelTime < net.socialMultiplier α := by
  classical
  unfold socialMultiplier
  split_ifs with h
  · exact (Classical.choose_spec (net.existsUnique_socialMultiplier h.1 h.2.1 h.2.2).exists).1
  · exact absurd ⟨hnet, hf1, hα⟩ h

/-- Defining equation `\psi_\alpha(\bar{\lambda}(\alpha)) = 1` for `\alpha > 0`. -/
theorem socialMultiplierSum_socialMultiplier [Nonempty ι] (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    {α : ℝ} (hα : 0 < α) :
    net.socialMultiplierSum α (net.socialMultiplier α) = 1 := by
  classical
  unfold socialMultiplier
  split_ifs with h
  · exact (Classical.choose_spec (net.existsUnique_socialMultiplier h.1 h.2.1 h.2.2).exists).2
  · exact absurd ⟨hnet, hf1, hα⟩ h

/-- Uniqueness characterization `\bar{\lambda}(\alpha) = \lambda \iff \psi_\alpha(\lambda) = 1`. -/
theorem socialMultiplier_eq_iff [Nonempty ι] (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    {α : ℝ} (hα : 0 < α) (lam : ℝ) :
    net.socialMultiplier α = lam ↔ net.socialMultiplierSum α lam = 1 := by
  constructor
  · rintro rfl; exact net.socialMultiplierSum_socialMultiplier hnet hf1 hα
  · intro hsum
    have hgt : Finset.univ.inf' Finset.univ_nonempty net.travelTime < lam := by
      by_contra hle
      have h0 := net.socialMultiplierSum_eq_zero_of_le_min (α := α) (not_lt.mp hle)
      linarith
    exact (net.existsUnique_socialMultiplier hnet hf1 hα).unique
      ⟨net.min_travelTime_lt_socialMultiplier hnet hf1 hα,
       net.socialMultiplierSum_socialMultiplier hnet hf1 hα⟩ ⟨hgt, hsum⟩

/-- **Proposition 3.1**: when `w_i` are strictly concave and `C^1`, `\bar{\lambda}(\alpha)` is
strictly increasing on `(0, \infty)`. -/
theorem strictMonoOn_socialMultiplier [Nonempty ι] (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    (hw_strict : ∀ i, StrictConcaveOn ℝ (Set.Ioi 0)
      (invWaiting (net.freq i) (net.satFlow i))) :
    StrictMonoOn net.socialMultiplier (Set.Ioi 0) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  have h1 := net.socialMultiplierSum_socialMultiplier hnet hf1 hα₁
  have h2 := net.socialMultiplierSum_socialMultiplier hnet hf1 hα₂
  have hanti := net.strictAntiOn_socialMultiplierSum_left hnet hf1 hw_strict
    (net.min_travelTime_lt_socialMultiplier hnet hf1 hα₂) hα₁ hα₂ hlt
  by_contra hle
  have hmono := (net.strictMonoOn_socialMultiplierSum_right hnet hf1 hα₁).monotoneOn
    (net.min_travelTime_lt_socialMultiplier hnet hf1 hα₂).le
    (net.min_travelTime_lt_socialMultiplier hnet hf1 hα₁).le (not_lt.mp hle)
  linarith

/-- **Theorem 3.2**: when `w_i` are strictly concave and `C^1`, `\bar{\lambda}(\alpha)` is
continuous on `(0, \infty)`. -/
theorem continuousOn_socialMultiplier [Nonempty ι] (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v}) :
    ContinuousOn net.socialMultiplier (Set.Ioi 0) := by
  intro α hα
  rw [continuousWithinAt_iff_continuousAt (Ioi_mem_nhds hα)]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let tmin := Finset.univ.inf' Finset.univ_nonempty net.travelTime
  have htmin_lt : tmin < net.socialMultiplier α :=
    net.min_travelTime_lt_socialMultiplier hnet hf1 hα
  let δ := min (ε / 2) ((net.socialMultiplier α - tmin) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr htmin_lt))
  have hlow_gt : tmin < net.socialMultiplier α - δ := by
    have : δ ≤ (net.socialMultiplier α - tmin) / 2 := min_le_right _ _
    linarith
  have hhigh_gt : tmin < net.socialMultiplier α + δ := by linarith
  have hlt1 : net.socialMultiplierSum α (net.socialMultiplier α - δ) < 1 := by
    rw [← net.socialMultiplierSum_socialMultiplier hnet hf1 hα]
    exact net.strictMonoOn_socialMultiplierSum_right hnet hf1 hα
      hlow_gt.le htmin_lt.le (by linarith)
  have hgt1 : 1 < net.socialMultiplierSum α (net.socialMultiplier α + δ) := by
    rw [← net.socialMultiplierSum_socialMultiplier hnet hf1 hα]
    exact net.strictMonoOn_socialMultiplierSum_right hnet hf1 hα
      htmin_lt.le hhigh_gt.le (by linarith)
  have hcont_low :
      ContinuousAt (fun u ↦ net.socialMultiplierSum u (net.socialMultiplier α - δ)) α :=
    (net.continuousOn_socialMultiplierSum_left hnet hf1 _).continuousAt (Ioi_mem_nhds hα)
  have hcont_high :
      ContinuousAt (fun u ↦ net.socialMultiplierSum u (net.socialMultiplier α + δ)) α :=
    (net.continuousOn_socialMultiplierSum_left hnet hf1 _).continuousAt (Ioi_mem_nhds hα)
  filter_upwards [Ioi_mem_nhds hα,
    (tendsto_order.mp hcont_low.tendsto).2 1 hlt1,
    (tendsto_order.mp hcont_high.tendsto).1 1 hgt1] with u hu hlow_u hhigh_u
  have h_lb : net.socialMultiplier α - δ < net.socialMultiplier u := by
    by_contra hle
    have hmono := (net.strictMonoOn_socialMultiplierSum_right hnet hf1 hu).monotoneOn
      (net.min_travelTime_lt_socialMultiplier hnet hf1 hu).le
      hlow_gt.le (not_lt.mp hle)
    rw [net.socialMultiplierSum_socialMultiplier hnet hf1 hu] at hmono
    linarith
  have h_ub : net.socialMultiplier u < net.socialMultiplier α + δ := by
    by_contra hle
    have hmono := (net.strictMonoOn_socialMultiplierSum_right hnet hf1 hu).monotoneOn
      hhigh_gt.le
      (net.min_travelTime_lt_socialMultiplier hnet hf1 hu).le (not_lt.mp hle)
    rw [net.socialMultiplierSum_socialMultiplier hnet hf1 hu] at hmono
    linarith
  have hδ_le : δ ≤ ε / 2 := min_le_left _ _
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Closed-form active-line expression (`eq:lambdanew`, `eq:lambdafunct`):
`\bar{\lambda}(\alpha) = (1 + \sum_{i \in S} t_i w'_i(\alpha)) / (\sum_{i \in S} w'_i(\alpha))`
whenever `S` contains all lines with `t_i < \bar{\lambda}(\alpha)` and no lines with
`t_i > \bar{\lambda}(\alpha)`. -/
theorem socialMultiplier_eq_div_of_active [Nonempty ι] (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    {α : ℝ} (hα : 0 < α) (S : Finset ι)
    (hsub : ∀ i, net.travelTime i < net.socialMultiplier α → i ∈ S)
    (hsup : ∀ i ∈ S, net.travelTime i ≤ net.socialMultiplier α) :
    net.socialMultiplier α =
      (1 + ∑ i ∈ S, net.travelTime i *
        deriv (invWaiting (net.freq i) (net.satFlow i)) α) /
      (∑ i ∈ S, deriv (invWaiting (net.freq i) (net.satFlow i)) α) := by
  have hsum1 := net.socialMultiplierSum_socialMultiplier hnet hf1 hα
  rw [socialMultiplierSum_def] at hsum1
  have hS_sum : ∑ i ∈ S, (net.socialMultiplier α - net.travelTime i) *
      deriv (invWaiting (net.freq i) (net.satFlow i)) α = 1 := by
    calc
      ∑ i ∈ S, (net.socialMultiplier α - net.travelTime i) *
          deriv (invWaiting (net.freq i) (net.satFlow i)) α =
        ∑ i ∈ S, max 0 (net.socialMultiplier α - net.travelTime i) *
          deriv (invWaiting (net.freq i) (net.satFlow i)) α := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [max_eq_right (sub_nonneg.mpr (hsup i hi))]
      _ = ∑ i, max 0 (net.socialMultiplier α - net.travelTime i) *
          deriv (invWaiting (net.freq i) (net.satFlow i)) α := by
            refine Finset.sum_subset (Finset.subset_univ S) fun i _ hni ↦ ?_
            have hle : net.socialMultiplier α ≤ net.travelTime i :=
              not_lt.mp fun hlt ↦ hni (hsub i hlt)
            rw [max_eq_left (sub_nonpos.mpr hle), zero_mul]
      _ = 1 := hsum1
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty net.travelTime
  have hi0_S : i0 ∈ S :=
    hsub i0 (by rw [← hi0]; exact net.min_travelTime_lt_socialMultiplier hnet hf1 hα)
  have hden_pos : 0 < ∑ i ∈ S, deriv (invWaiting (net.freq i) (net.satFlow i)) α := by
    refine lt_of_lt_of_le (net.deriv_invWaiting_pos_of_c1 hnet hf1 i0 hα) ?_
    exact Finset.single_le_sum (fun i _ ↦ deriv_invWaiting_nonneg (hnet i) hα) hi0_S
  rw [eq_div_iff hden_pos.ne']
  have hrearr :
      ∑ i ∈ S, (net.socialMultiplier α - net.travelTime i) *
          deriv (invWaiting (net.freq i) (net.satFlow i)) α =
        net.socialMultiplier α *
          (∑ i ∈ S, deriv (invWaiting (net.freq i) (net.satFlow i)) α) -
          ∑ i ∈ S, net.travelTime i *
            deriv (invWaiting (net.freq i) (net.satFlow i)) α := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- **Proposition (`prop:chain_alpha`, upward part)**: if `\psi_{\alpha^*}(\lambda^*) = 1` for
some `\alpha^* > 0`, then for every `\lambda > \lambda^*` there exists `\alpha > \alpha^*` with
`\psi_\alpha(\lambda) = 1`. -/
theorem exists_socialMultiplier_eq_mono [Nonempty ι] (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    (hw_strict : ∀ i, StrictConcaveOn ℝ (Set.Ioi 0)
      (invWaiting (net.freq i) (net.satFlow i)))
    {α₀ lam₀ lam : ℝ} (hα₀ : 0 < α₀) (hsol : net.socialMultiplierSum α₀ lam₀ = 1)
    (hlam : lam₀ < lam) :
    ∃ α > α₀, net.socialMultiplierSum α lam = 1 := by
  have hlam₀_gt : Finset.univ.inf' Finset.univ_nonempty net.travelTime < lam₀ := by
    by_contra hle
    have h0 := net.socialMultiplierSum_eq_zero_of_le_min (α := α₀) (not_lt.mp hle)
    linarith
  have hgt_α₀ : 1 < net.socialMultiplierSum α₀ lam := by
    rw [← hsol]
    exact net.strictMonoOn_socialMultiplierSum_right hnet hf1 hα₀ hlam₀_gt.le
      (hlam₀_gt.trans hlam).le hlam
  have htend_0 : Filter.Tendsto (fun α ↦ net.socialMultiplierSum α lam) Filter.atTop (𝓝 0) := by
    have h0_eq : (∑ _i : ι, max 0 (lam - net.travelTime _i) * 0) = 0 := by simp
    rw [← h0_eq]
    unfold socialMultiplierSum
    refine tendsto_sum fun i _ ↦ ?_
    refine Filter.Tendsto.const_mul (max 0 (lam - net.travelTime i)) ?_
    exact tendsto_deriv_invWaiting_atTop (hnet i)
      (concaveOn_Ici_of_Ioi (hw_strict i).concaveOn (continuousOn_invWaiting (hnet i)))
      fun α hα ↦ net.invWaiting_differentiableAt_of_c1 hnet hf1 i hα
  obtain ⟨u, hu⟩ :=
    Filter.eventually_atTop.mp ((tendsto_order.mp htend_0).2 1 zero_lt_one)
  let b := max (α₀ + 1) u
  have hb_gt : α₀ < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hb_lt1 : net.socialMultiplierSum b lam < 1 := hu b (le_max_right _ _)
  have hmem : (1 : ℝ) ∈ Set.Icc (net.socialMultiplierSum b lam) (net.socialMultiplierSum α₀ lam) :=
    ⟨hb_lt1.le, hgt_α₀.le⟩
  have hcont : ContinuousOn (fun α ↦ net.socialMultiplierSum α lam) (Set.Icc α₀ b) :=
    (net.continuousOn_socialMultiplierSum_left hnet hf1 lam).mono fun α hα ↦
      Set.mem_Ioi.mpr (lt_of_lt_of_le hα₀ hα.1)
  obtain ⟨α, hα_Icc, hα_eq⟩ := intermediate_value_Icc' hb_gt.le hcont hmem
  have hα_gt : α₀ < α := by
    rcases eq_or_lt_of_le hα_Icc.1 with rfl | hgt
    · linarith
    · exact hgt
  exact ⟨α, hα_gt, hα_eq⟩

/-- **Proposition (`prop:chain_alpha`, downward part)**: if no `\alpha > 0` solves
`\psi_\alpha(\lambda^*) = 1`, then no `\alpha > 0` solves `\psi_\alpha(\lambda) = 1` for any
`\lambda < \lambda^*`. -/
theorem not_exists_socialMultiplier_eq_anti [Nonempty ι] (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    (hw_strict : ∀ i, StrictConcaveOn ℝ (Set.Ioi 0)
      (invWaiting (net.freq i) (net.satFlow i)))
    {lam₀ lam : ℝ} (hno : ∀ α > 0, net.socialMultiplierSum α lam₀ ≠ 1) (hlam : lam < lam₀) :
    ∀ α > 0, net.socialMultiplierSum α lam ≠ 1 := by
  intro α hα heq
  obtain ⟨α', _, hα'⟩ := net.exists_socialMultiplier_eq_mono hnet hf1 hw_strict hα heq hlam
  exact hno α' (by linarith) hα'

/-- **Lemma B.1 (`lem:alphak`, general zero-limit threshold)**: whenever
`\sum_{i \in I} \max(0, \lambda - t_i) f_i(0) > 1`, there exists `\alpha > 0` solving
`\psi_\alpha(\lambda) = 1`. -/
theorem exists_socialMultiplier_eq_of_one_lt_zero_limit (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    (hw_conc : ∀ i, ConcaveOn ℝ (Set.Ioi 0) (invWaiting (net.freq i) (net.satFlow i)))
    {lam : ℝ} (hgt1 : 1 < ∑ i, max 0 (lam - net.travelTime i) * net.freq i 0) :
    ∃ α > 0, net.socialMultiplierSum α lam = 1 := by
  have hlim0 : Filter.Tendsto (fun α ↦ net.socialMultiplierSum α lam) (𝓝[>] 0)
      (𝓝 (∑ i, max 0 (lam - net.travelTime i) * net.freq i 0)) := by
    unfold socialMultiplierSum
    refine tendsto_sum fun i _ ↦ ?_
    refine Filter.Tendsto.const_mul (max 0 (lam - net.travelTime i)) ?_
    exact tendsto_deriv_invWaiting_zero (hnet i)
      (concaveOn_Ici_of_Ioi (hw_conc i) (continuousOn_invWaiting (hnet i)))
      fun α hα ↦ net.invWaiting_differentiableAt_of_c1 hnet hf1 i hα
  obtain ⟨a, ha_gt1, ha_pos⟩ :=
    (((tendsto_order.mp hlim0).1 1 hgt1).and self_mem_nhdsWithin).exists
  have hlim_inf : Filter.Tendsto (fun α ↦ net.socialMultiplierSum α lam) Filter.atTop (𝓝 0) := by
    have h0_eq : (∑ _i : ι, max 0 (lam - net.travelTime _i) * 0) = 0 := by simp
    rw [← h0_eq]
    unfold socialMultiplierSum
    refine tendsto_sum fun i _ ↦ ?_
    refine Filter.Tendsto.const_mul (max 0 (lam - net.travelTime i)) ?_
    exact tendsto_deriv_invWaiting_atTop (hnet i)
      (concaveOn_Ici_of_Ioi (hw_conc i) (continuousOn_invWaiting (hnet i)))
      fun α hα ↦ net.invWaiting_differentiableAt_of_c1 hnet hf1 i hα
  obtain ⟨u, hu⟩ :=
    Filter.eventually_atTop.mp ((tendsto_order.mp hlim_inf).2 1 zero_lt_one)
  let b := max (a + 1) u
  have hb_gt : a < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hb_lt1 : net.socialMultiplierSum b lam < 1 := hu b (le_max_right _ _)
  have hmem : (1 : ℝ) ∈ Set.Icc (net.socialMultiplierSum b lam) (net.socialMultiplierSum a lam) :=
    ⟨hb_lt1.le, ha_gt1.le⟩
  have hcont : ContinuousOn (fun α ↦ net.socialMultiplierSum α lam) (Set.Icc a b) :=
    (net.continuousOn_socialMultiplierSum_left hnet hf1 lam).mono fun α hα ↦
      Set.mem_Ioi.mpr (lt_of_lt_of_le ha_pos hα.1)
  obtain ⟨α, hα_Icc, hα_eq⟩ := intermediate_value_Icc' hb_gt.le hcont hmem
  exact ⟨α, lt_of_lt_of_le ha_pos hα_Icc.1, hα_eq⟩

/-- **Lemma B.1 (`lem:alphak`, strict threshold)**: if there exists a line `i₀` with
`\lambda > (1 + t_{i₀} f_{i₀}(0)) / f_{i₀}(0)`, then there exists `\alpha > 0` solving
`\psi_\alpha(\lambda) = 1`. -/
theorem exists_socialMultiplier_eq_of_gt (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    (hw_conc : ∀ i, ConcaveOn ℝ (Set.Ioi 0) (invWaiting (net.freq i) (net.satFlow i)))
    {lam : ℝ} (i0 : ι)
    (hgt : (1 + net.travelTime i0 * net.freq i0 0) / net.freq i0 0 < lam) :
    ∃ α > 0, net.socialMultiplierSum α lam = 1 := by
  have hf0_pos : 0 < net.freq i0 0 := (hnet i0).pos (isDomainVal_zero (hnet i0).satFlow_pos)
  have hprod_gt : 1 < (lam - net.travelTime i0) * net.freq i0 0 := by
    rw [div_lt_iff₀ hf0_pos] at hgt
    linarith
  have hsum_gt1 : 1 < ∑ i, max 0 (lam - net.travelTime i) * net.freq i 0 := by
    have hle : max 0 (lam - net.travelTime i0) * net.freq i0 0 ≤
        ∑ i, max 0 (lam - net.travelTime i) * net.freq i 0 :=
      Finset.single_le_sum (f := fun i ↦ max 0 (lam - net.travelTime i) * net.freq i 0)
        (fun i _ ↦ mul_nonneg (le_max_left 0 _)
          ((hnet i).pos (isDomainVal_zero (hnet i).satFlow_pos)).le) (Finset.mem_univ i0)
    have hmax_i0 : max 0 (lam - net.travelTime i0) = lam - net.travelTime i0 :=
      max_eq_right (by nlinarith)
    rw [hmax_i0] at hle
    linarith
  exact net.exists_socialMultiplier_eq_of_one_lt_zero_limit hnet hf1 hw_conc hsum_gt1

/-- **Lemma B.1 (`lem:alphak`, weak threshold with two active lines)**: if
`\lambda \ge (1 + t_{i₀} f_{i₀}(0)) / f_{i₀}(0)` and there exists another line `i₁ ≠ i₀` with
`t_{i₁} < \lambda`, then there exists `\alpha > 0` solving `\psi_\alpha(\lambda) = 1`. -/
theorem exists_socialMultiplier_eq_of_ge_and_active (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    (hw_conc : ∀ i, ConcaveOn ℝ (Set.Ioi 0) (invWaiting (net.freq i) (net.satFlow i)))
    {lam : ℝ} (i0 i1 : ι) (hne : i1 ≠ i0)
    (hge : (1 + net.travelTime i0 * net.freq i0 0) / net.freq i0 0 ≤ lam)
    (hlt1 : net.travelTime i1 < lam) :
    ∃ α > 0, net.socialMultiplierSum α lam = 1 := by
  classical
  have hf0_pos : 0 < net.freq i0 0 := (hnet i0).pos (isDomainVal_zero (hnet i0).satFlow_pos)
  have hf1_pos : 0 < net.freq i1 0 := (hnet i1).pos (isDomainVal_zero (hnet i1).satFlow_pos)
  have hprod0 : 1 ≤ (lam - net.travelTime i0) * net.freq i0 0 := by
    rw [div_le_iff₀ hf0_pos] at hge
    linarith
  have hprod1 : 0 < (lam - net.travelTime i1) * net.freq i1 0 :=
    mul_pos (sub_pos.mpr hlt1) hf1_pos
  have hsub_le : ∑ i ∈ ({i0, i1} : Finset ι), max 0 (lam - net.travelTime i) * net.freq i 0 ≤
      ∑ i, max 0 (lam - net.travelTime i) * net.freq i 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
      mul_nonneg (le_max_left 0 _) ((hnet i).pos (isDomainVal_zero (hnet i).satFlow_pos)).le
  rw [Finset.sum_pair hne.symm] at hsub_le
  have hm0 : max 0 (lam - net.travelTime i0) = lam - net.travelTime i0 :=
    max_eq_right (by nlinarith)
  have hm1 : max 0 (lam - net.travelTime i1) = lam - net.travelTime i1 :=
    max_eq_right (sub_pos.mpr hlt1).le
  rw [hm0, hm1] at hsub_le
  exact net.exists_socialMultiplier_eq_of_one_lt_zero_limit hnet hf1 hw_conc (by linarith)

/-- Nonexistence of `\alpha > 0` solving `\psi_\alpha(\lambda) = 1` whenever
`\sum_{i \in I} \max(0, \lambda - t_i) f_i(0) \le 1` (since `w'_i(\alpha) < f_i(0)` for all
`\alpha > 0` when `w_i` is concave). -/
theorem not_exists_socialMultiplier_eq_of_sum_le_one [Nonempty ι] (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    (hw_conc : ∀ i, ConcaveOn ℝ (Set.Ioi 0) (invWaiting (net.freq i) (net.satFlow i)))
    {lam : ℝ} (hsum_le : ∑ i, max 0 (lam - net.travelTime i) * net.freq i 0 ≤ 1)
    {α : ℝ} (hα : 0 < α) :
    net.socialMultiplierSum α lam < 1 := by
  by_cases hle_min : lam ≤ Finset.univ.inf' Finset.univ_nonempty net.travelTime
  · rw [net.socialMultiplierSum_eq_zero_of_le_min hle_min]
    exact zero_lt_one
  · push Not at hle_min
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty net.travelTime
    have hlt_sum : net.socialMultiplierSum α lam <
        ∑ i, max 0 (lam - net.travelTime i) * net.freq i 0 := by
      unfold socialMultiplierSum
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i0, Finset.mem_univ i0, ?_⟩
      · have hle_f0 : deriv (invWaiting (net.freq i) (net.satFlow i)) α ≤ net.freq i 0 :=
          (deriv_invWaiting_lt_freq_zero (hnet i)
            (concaveOn_Ici_of_Ioi (hw_conc i) (continuousOn_invWaiting (hnet i))) hα
            (net.invWaiting_differentiableAt_of_c1 hnet hf1 i hα)).le
        exact mul_le_mul_of_nonneg_left hle_f0 (le_max_left 0 _)
      · have ht0_lt : net.travelTime i0 < lam := by rw [← hi0]; exact hle_min
        have hlt_f0 : deriv (invWaiting (net.freq i0) (net.satFlow i0)) α < net.freq i0 0 :=
          deriv_invWaiting_lt_freq_zero (hnet i0)
            (concaveOn_Ici_of_Ioi (hw_conc i0) (continuousOn_invWaiting (hnet i0))) hα
            (net.invWaiting_differentiableAt_of_c1 hnet hf1 i0 hα)
        exact mul_lt_mul_of_pos_left hlt_f0 (lt_max_of_lt_right (sub_pos.mpr ht0_lt))
    exact lt_of_lt_of_le hlt_sum hsum_le

/-- **Repaired Lemma B.1 (`lem:alphak`, sharp nonexistence bound)**: if
`\max_{i \in I} [(\lambda - t_i)_+ f_i(0)] \le n^{-1}` where `n = |I|`, then there is no
`\alpha > 0` solving `\psi_\alpha(\lambda) = 1`. -/
theorem not_exists_socialMultiplier_eq_of_le_inv_card [Nonempty ι] (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    (hw_conc : ∀ i, ConcaveOn ℝ (Set.Ioi 0) (invWaiting (net.freq i) (net.satFlow i)))
    {lam : ℝ}
    (hbound : ∀ i, max 0 (lam - net.travelTime i) * net.freq i 0 ≤ (Fintype.card ι : ℝ)⁻¹)
    {α : ℝ} (hα : 0 < α) :
    net.socialMultiplierSum α lam < 1 := by
  have hsum_le : ∑ i, max 0 (lam - net.travelTime i) * net.freq i 0 ≤ 1 := by
    have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    calc
      ∑ i, max 0 (lam - net.travelTime i) * net.freq i 0 ≤
          ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ := Finset.sum_le_sum fun i _ ↦ hbound i
      _ = (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ)⁻¹ := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := mul_inv_cancel₀ hcard_pos.ne'
  exact net.not_exists_socialMultiplier_eq_of_sum_le_one hnet hf1 hw_conc hsum_le hα

end Multiplier

end TransitNetwork

end PaperLib.Optimization.CommonLines
