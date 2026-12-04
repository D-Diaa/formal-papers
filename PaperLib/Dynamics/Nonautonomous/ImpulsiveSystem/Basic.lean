/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.Topology.Separation.Hausdorff

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Algebra.Order.Floor
import PaperLib.Analysis.ODE.Caratheodory
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Impulse-Time Sequences, Average Dwell Time, and Impulsive Differential Equations

Foundational infrastructure for impulsive dynamical systems and impulsive differential
equations on real Banach spaces:

1. **Extended half-open intervals `IcoTop`**: `PaperLib.Dynamics.IcoTop` models right-open
   existence intervals $[t_0, T_x)$ with $T_x \in \mathrm{WithTop}\,\mathbb{R}$, along with
   endpoint, subset, and measurability APIs.
2. **Left limits and càdlàg boundedness**: strict left filter limits via Mathlib's
   `Function.leftLim` along $\mathcal{N}_{<}(t)$ with local agreement
   (`PaperLib.Dynamics.leftLim_eq_of_eqOn_Ioo`) and Heine–Borel boundedness of càdlàg trajectories
   on compact intervals (`PaperLib.Dynamics.isBounded_image_Icc_of_cadlag`).
3. **Impulse-time sets, sequence representations, jump counts, and average dwell time**:
   `PaperLib.Dynamics.IsImpulseSet` characterizes discrete positive impulse sets
   $\sigma \subset (0, \infty)$ (countability, Lebesgue nullity, closedness, and impulse-free
   one-sided neighborhoods), `PaperLib.Dynamics.IsImpulseSeqRep` establishes the bijective
   correspondence with strictly increasing finite or divergent sequences
   (`PaperLib.Dynamics.isImpulseSet_of_seqRep`, `PaperLib.Dynamics.IsImpulseSet.exists_seqRep`,
   `PaperLib.Dynamics.IsImpulseSeqRep.unique`), `PaperLib.Dynamics.jumpCount` and
   `PaperLib.Dynamics.impulsesIn` provide additive/monotone jump counts and sorted impulse lists,
   and `PaperLib.Dynamics.HasImpulseAverageDwellTime` formalizes Hespanha–Morse ADT.
4. **Right-continuous locally-AC impulsive ODE solutions**: `PaperLib.Dynamics.IsImpulsiveSolOn`
   defines solutions to impulsive differential equations $\dot{x} = F(t, x)$ on
   $[t_0, T_x) \setminus \sigma$ with $x(t) = G(t, x(t^-))$ on $\sigma$, proved equivalent to the
   piecewise Bochner integral and jump-sum representation
   (`PaperLib.Dynamics.isImpulsiveSolOn_iff_piecewise_integral`), together with private concrete
   witnesses on $\mathbb{R}$.

## Main declarations

* `PaperLib.Dynamics.IcoTop`, `PaperLib.Dynamics.icoTop_def`, `PaperLib.Dynamics.mem_icoTop_iff`,
  `PaperLib.Dynamics.icoTop_top`, `PaperLib.Dynamics.icoTop_coe`,
  `PaperLib.Dynamics.left_mem_icoTop`, `PaperLib.Dynamics.Icc_subset_icoTop`,
  `PaperLib.Dynamics.icoTop_subset_icoTop_of_le`, `PaperLib.Dynamics.measurableSet_icoTop`.
* `PaperLib.Dynamics.leftLim_eq_of_eqOn_Ioo`, `PaperLib.Dynamics.isBounded_image_Icc_of_cadlag`.
* `PaperLib.Dynamics.IsImpulseSet`, `PaperLib.Dynamics.isImpulseSet_def`,
  `PaperLib.Dynamics.isImpulseSet_iff`, `PaperLib.Dynamics.isImpulseSet_empty`,
  `PaperLib.Dynamics.IsImpulseSet.pos_of_mem`, `PaperLib.Dynamics.IsImpulseSet.notMem_of_nonpos`,
  `PaperLib.Dynamics.IsImpulseSet.finite_inter_Ioc`, `PaperLib.Dynamics.IsImpulseSet.countable`,
  `PaperLib.Dynamics.IsImpulseSet.volume_eq_zero`, `PaperLib.Dynamics.IsImpulseSet.isClosed`,
  `PaperLib.Dynamics.IsImpulseSet.exists_Ioo_disjoint_right`,
  `PaperLib.Dynamics.IsImpulseSet.exists_Ioo_disjoint_left`.
* `PaperLib.Dynamics.IsImpulseSeqRep`, `PaperLib.Dynamics.isImpulseSeqRep_def`,
  `PaperLib.Dynamics.isImpulseSeqRep_iff`, `PaperLib.Dynamics.isImpulseSet_of_seqRep`,
  `PaperLib.Dynamics.IsImpulseSet.exists_seqRep`, `PaperLib.Dynamics.IsImpulseSeqRep.unique`.
* `PaperLib.Dynamics.jumpCount`, `PaperLib.Dynamics.jumpCount_def`,
  `PaperLib.Dynamics.jumpCount_eq_zero_of_le`, `PaperLib.Dynamics.jumpCount_eq_zero_of_disjoint`,
  `PaperLib.Dynamics.IsImpulseSet.jumpCount_add`,
  `PaperLib.Dynamics.IsImpulseSet.jumpCount_mono_right`,
  `PaperLib.Dynamics.IsImpulseSet.jumpCount_mono_left`,
  `PaperLib.Dynamics.IsImpulseSet.jumpCount_Ioc_eq_Ioo_add_one`,
  `PaperLib.Dynamics.jumpCount_Ioc_eq_Ioo`,
  `PaperLib.Dynamics.IsImpulseSet.eventually_jumpCount_eq_right`,
  `PaperLib.Dynamics.IsImpulseSet.eventually_jumpCount_eq_left`.
* `PaperLib.Dynamics.impulsesIn`, `PaperLib.Dynamics.impulsesIn_eq_sort`,
  `PaperLib.Dynamics.IsImpulseSet.mem_impulsesIn_iff`,
  `PaperLib.Dynamics.IsImpulseSet.impulsesIn_chain_lt`,
  `PaperLib.Dynamics.IsImpulseSet.length_impulsesIn`,
  `PaperLib.Dynamics.impulsesIn_eq_nil_of_le`, `PaperLib.Dynamics.IsImpulseSet.impulsesIn_append`,
  `PaperLib.Dynamics.IsImpulseSet.sum_impulsesIn_eq_sum_toFinset`.
* `PaperLib.Dynamics.HasImpulseAverageDwellTime`,
  `PaperLib.Dynamics.hasImpulseAverageDwellTime_def`,
  `PaperLib.Dynamics.hasImpulseAverageDwellTime_iff`,
  `PaperLib.Dynamics.HasImpulseAverageDwellTime.le_of_le`.
* `PaperLib.Dynamics.IsImpulsiveSolOn`, `PaperLib.Dynamics.isImpulsiveSolOn_def`,
  `PaperLib.Dynamics.isImpulsiveSolOn_iff`, `PaperLib.Dynamics.IsImpulsiveSolOn.mono_horizon`,
  `PaperLib.Dynamics.IsImpulsiveSolOn.congr_right`,
  `PaperLib.Dynamics.IsImpulsiveSolOn.congr_data`,
  `PaperLib.Dynamics.IsImpulsiveSolOn.isBounded_image_Icc`,
  `PaperLib.Dynamics.isImpulsiveSolOn_iff_piecewise_integral`,
  `PaperLib.Dynamics.isImpulseSet_nat_succ`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.Dynamics

/-! ### Extended half-open intervals `IcoTop` -/

section IcoTop

/-- The half-open interval $[t_0, T_x) \subseteq \mathbb{R}$ for $t_0 \in \mathbb{R}$ and an
extended upper horizon $T_x \in \mathrm{WithTop}\,\mathbb{R}$. -/
@[expose] def IcoTop (t₀ : ℝ) (T_x : WithTop ℝ) : Set ℝ :=
  {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T_x}

/-- Definitional unfolding of `PaperLib.Dynamics.IcoTop`. -/
theorem icoTop_def (t₀ : ℝ) (T_x : WithTop ℝ) :
    IcoTop t₀ T_x = {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T_x} := rfl

@[simp, grind =]
theorem mem_icoTop_iff {t₀ t : ℝ} {T_x : WithTop ℝ} :
    t ∈ IcoTop t₀ T_x ↔ t₀ ≤ t ∧ (t : WithTop ℝ) < T_x := Iff.rfl

@[simp]
theorem icoTop_top (t₀ : ℝ) : IcoTop t₀ ⊤ = Set.Ici t₀ := by
  ext t; simp [IcoTop, WithTop.coe_lt_top]

@[simp]
theorem icoTop_coe (t₀ T : ℝ) : IcoTop t₀ (T : WithTop ℝ) = Set.Ico t₀ T := by
  ext t; simp [IcoTop, WithTop.coe_lt_coe]

/-- The left endpoint `t₀` belongs to `IcoTop t₀ T_x` iff `(t₀ : WithTop ℝ) < T_x`. -/
theorem left_mem_icoTop {t₀ : ℝ} {T_x : WithTop ℝ} :
    t₀ ∈ IcoTop t₀ T_x ↔ (t₀ : WithTop ℝ) < T_x := by
  simp [IcoTop]

/-- Any compact interval `[t₀, T]` with `(T : WithTop ℝ) < T_x` lies inside `IcoTop t₀ T_x`. -/
theorem Icc_subset_icoTop {t₀ T : ℝ} {T_x : WithTop ℝ} (hT : (T : WithTop ℝ) < T_x) :
    Set.Icc t₀ T ⊆ IcoTop t₀ T_x :=
  fun _ hs ↦ ⟨hs.1, (WithTop.coe_le_coe.mpr hs.2).trans_lt hT⟩

/-- Monotonicity of `IcoTop t₀ T_x` in the upper horizon `T_x`. -/
theorem icoTop_subset_icoTop_of_le {t₀ : ℝ} {T₁ T₂ : WithTop ℝ} (h : T₁ ≤ T₂) :
    IcoTop t₀ T₁ ⊆ IcoTop t₀ T₂ :=
  fun _ hs ↦ ⟨hs.1, hs.2.trans_le h⟩

/-- `IcoTop t₀ T_x` is Borel measurable in `ℝ`. -/
theorem measurableSet_icoTop (t₀ : ℝ) (T_x : WithTop ℝ) : MeasurableSet (IcoTop t₀ T_x) := by
  cases T_x with
  | top => simpa only [icoTop_top] using measurableSet_Ici
  | coe T => simpa only [icoTop_coe] using measurableSet_Ico

end IcoTop

/-! ### Left limits and càdlàg boundedness -/

section LeftLim

/-- Left limits of Hausdorff-valued functions on `ℝ` agree whenever they coincide on an open left
neighborhood `(a, t)` (`a < t`) and the first function admits a strict left limit at `t`. -/
theorem leftLim_eq_of_eqOn_Ioo {E : Type*} [TopologicalSpace E] [T2Space E]
    {x y : ℝ → E} {a t : ℝ} (hat : a < t) (hxy : Set.EqOn x y (Set.Ioo a t))
    (hx : ∃ l : E, Filter.Tendsto x (𝓝[<] t) (𝓝 l)) :
    Function.leftLim x t = Function.leftLim y t := by
  obtain ⟨l, hl⟩ := hx
  have hEq : Filter.EventuallyEq (𝓝[<] t) x y :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hat) hxy
  rw [leftLim_eq_of_tendsto hl, leftLim_eq_of_tendsto (hl.congr' hEq)]

/-- **Càdlàg boundedness on compact intervals.** Any right-continuous function on `[a, b]`
admitting left limits on `(a, b]` into a normed group has bounded image `x '' Set.Icc a b`. -/
theorem isBounded_image_Icc_of_cadlag {E : Type*} [NormedAddCommGroup E] {x : ℝ → E} {a b : ℝ}
    (hright : ∀ t ∈ Set.Icc a b, ContinuousWithinAt x (Set.Ici t) t)
    (hleft : ∀ t ∈ Set.Ioc a b, ∃ l : E, Filter.Tendsto x (𝓝[<] t) (𝓝 l)) :
    Bornology.IsBounded (x '' Set.Icc a b) := by
  classical
  have hloc : ∀ t ∈ Set.Icc a b,
      ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ ∃ M : ℝ, ∀ s ∈ U ∩ Set.Icc a b, ‖x s‖ ≤ M := by
    intro t ht
    obtain ⟨δr, hδr_pos, hδr⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hright t ht) 1 zero_lt_one
    have hr_bound : ∀ s ∈ Set.Ico t (t + δr), ‖x s‖ ≤ ‖x t‖ + 1 := by
      intro s hs
      have hdist : dist (x s) (x t) < 1 :=
        hδr hs.1 (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2])
      rw [dist_eq_norm] at hdist
      calc ‖x s‖ = ‖(x s - x t) + x t‖ := by abel_nf
        _ ≤ ‖x s - x t‖ + ‖x t‖ := norm_add_le _ _
        _ ≤ ‖x t‖ + 1 := by linarith
    rcases eq_or_lt_of_le ht.1 with rfl | hat
    · refine ⟨Set.Iio (a + δr), isOpen_Iio, by simp [hδr_pos], ‖x a‖ + 1, fun s hs ↦ ?_⟩
      exact hr_bound s ⟨hs.2.1, hs.1⟩
    · obtain ⟨l, hl⟩ := hleft t ⟨hat, ht.2⟩
      obtain ⟨δl, hδl_pos, hδl⟩ := Metric.tendsto_nhdsWithin_nhds.mp hl 1 zero_lt_one
      refine ⟨Set.Ioo (t - δl) (t + δr), isOpen_Ioo,
        ⟨by linarith [hδl_pos], by linarith [hδr_pos]⟩,
        max (‖l‖ + 1) (‖x t‖ + 1), fun s hs ↦ ?_⟩
      rcases lt_or_ge s t with hst | hts
      · have hdist : dist (x s) l < 1 := hδl hst
          (by rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hst)]; linarith [hs.1.1])
        rw [dist_eq_norm] at hdist
        have hle : ‖x s‖ ≤ ‖l‖ + 1 := by
          calc ‖x s‖ = ‖(x s - l) + l‖ := by abel_nf
            _ ≤ ‖x s - l‖ + ‖l‖ := norm_add_le _ _
            _ ≤ ‖l‖ + 1 := by linarith
        exact hle.trans (le_max_left _ _)
      · exact (hr_bound s ⟨hts, hs.1.2⟩).trans (le_max_right _ _)
  choose U hU_open htU M hM using fun t (ht : t ∈ Set.Icc a b) ↦ hloc t ht
  let U' : ℝ → Set ℝ := fun t ↦ if ht : t ∈ Set.Icc a b then U t ht else ∅
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := isCompact_Icc.elim_finite_subcover_image (c := U')
    (fun t ht ↦ by dsimp only [U']; rw [dite_eq_left ht]; exact hU_open t ht)
    (fun t ht ↦ Set.mem_biUnion ht (by dsimp only [U']; rw [dite_eq_left ht]; exact htU t ht))
  let fB : ℝ → ℝ := fun u ↦ |if hu : u ∈ Set.Icc a b then M u hu else 0| + 1
  refine isBounded_iff_forall_norm_le.mpr ⟨∑ u ∈ hF_fin.toFinset, fB u, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨u, huF, hsu⟩ := Set.mem_iUnion₂.mp (hF_cov hs)
  have hu_icc : u ∈ Set.Icc a b := hF_sub huF
  have hsu' : s ∈ U u hu_icc := by dsimp only [U'] at hsu; rwa [dite_eq_left hu_icc] at hsu
  have hle_M : ‖x s‖ ≤ M u hu_icc := hM u hu_icc s ⟨hsu', hs⟩
  have hle_abs : M u hu_icc ≤ fB u := by
    dsimp only [fB]; rw [dite_eq_left hu_icc]; linarith [le_abs_self (M u hu_icc)]
  exact hle_M.trans (hle_abs.trans (Finset.single_le_sum (f := fB)
    (fun v _ ↦ by dsimp only [fB]; positivity) (hF_fin.mem_toFinset.mpr huF)))

end LeftLim

/-! ### Impulse-time sets, sequence representations, jump counts, and average dwell time -/

section ImpulseSets

/-- An **impulse-time set** $\sigma \subseteq \mathbb{R}$ consists of strictly positive times
having only finitely many points in $(0, T]$ for every $T \in \mathbb{R}$. -/
@[expose] def IsImpulseSet (σ : Set ℝ) : Prop :=
  (∀ ⦃t : ℝ⦄, t ∈ σ → 0 < t) ∧ ∀ T : ℝ, (σ ∩ Set.Ioc 0 T).Finite

/-- Definitional unfolding of `PaperLib.Dynamics.IsImpulseSet`. -/
theorem isImpulseSet_def (σ : Set ℝ) :
    IsImpulseSet σ = ((∀ ⦃t : ℝ⦄, t ∈ σ → 0 < t) ∧ ∀ T : ℝ, (σ ∩ Set.Ioc 0 T).Finite) := rfl

@[grind =]
theorem isImpulseSet_iff {σ : Set ℝ} :
    IsImpulseSet σ ↔ (∀ ⦃t : ℝ⦄, t ∈ σ → 0 < t) ∧ ∀ T : ℝ, (σ ∩ Set.Ioc 0 T).Finite :=
  Iff.rfl

/-- The empty set is an impulse-time set. -/
theorem isImpulseSet_empty : IsImpulseSet ∅ :=
  ⟨fun _ h ↦ h.elim, fun _ ↦ by simp⟩

/-- Every element of an impulse-time set is strictly positive. -/
theorem IsImpulseSet.pos_of_mem {σ : Set ℝ} (hσ : IsImpulseSet σ) {t : ℝ} (ht : t ∈ σ) : 0 < t :=
  hσ.1 ht

/-- Nonpositive reals cannot belong to an impulse-time set. -/
theorem IsImpulseSet.notMem_of_nonpos {σ : Set ℝ} (hσ : IsImpulseSet σ) {t : ℝ} (ht : t ≤ 0) :
    t ∉ σ :=
  fun h ↦ (hσ.pos_of_mem h).not_ge ht

/-- An impulse-time set has finite intersection with every half-open interval `(a, b]`. -/
theorem IsImpulseSet.finite_inter_Ioc {σ : Set ℝ} (hσ : IsImpulseSet σ) (a b : ℝ) :
    (σ ∩ Set.Ioc a b).Finite :=
  (hσ.2 b).subset fun _ ⟨htσ, _, htb⟩ ↦ ⟨htσ, hσ.pos_of_mem htσ, htb⟩

/-- Every impulse-time set in `ℝ` is countable. -/
theorem IsImpulseSet.countable {σ : Set ℝ} (hσ : IsImpulseSet σ) : σ.Countable := by
  have heq : σ = ⋃ n : ℕ, (σ ∩ Set.Ioc 0 (n : ℝ)) := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ioc]
    refine ⟨fun ht ↦ ?_, fun ⟨_, ht, _⟩ ↦ ht⟩
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact ⟨n, ht, hσ.pos_of_mem ht, hn⟩
  rw [heq]
  exact Set.countable_iUnion fun n ↦ (hσ.2 n).countable

/-- Every impulse-time set has Lebesgue measure zero. -/
theorem IsImpulseSet.volume_eq_zero {σ : Set ℝ} (hσ : IsImpulseSet σ) :
    MeasureTheory.volume σ = 0 :=
  hσ.countable.measure_zero MeasureTheory.volume

/-- Every impulse-time set is closed in `ℝ`. -/
theorem IsImpulseSet.isClosed {σ : Set ℝ} (hσ : IsImpulseSet σ) : IsClosed σ := by
  rw [← closure_eq_iff_isClosed]
  refine Set.Subset.antisymm (fun t ht ↦ ?_) subset_closure
  have hfin : (σ ∩ Set.Icc (t - 1) (t + 1)).Finite :=
    (hσ.finite_inter_Ioc (t - 2) (t + 1)).subset fun _ ⟨h1, h2⟩ ↦ ⟨h1, by linarith [h2.1], h2.2⟩
  have hmem_cl : t ∈ closure (σ ∩ Set.Icc (t - 1) (t + 1)) := by
    rw [mem_closure_iff]
    intro U hU htU
    obtain ⟨x, hx⟩ := mem_closure_iff.mp ht (U ∩ Set.Ioo (t - 1) (t + 1))
      (hU.inter isOpen_Ioo) ⟨htU, by linarith, by linarith⟩
    exact ⟨x, hx.1.1, hx.2, hx.1.2.1.le, hx.1.2.2.le⟩
  rw [hfin.isClosed.closure_eq] at hmem_cl
  exact hmem_cl.1

/-- For every `t : ℝ`, there is an impulse-free open interval `(t, b)` to the right of `t`. -/
theorem IsImpulseSet.exists_Ioo_disjoint_right {σ : Set ℝ} (hσ : IsImpulseSet σ) (t : ℝ) :
    ∃ b > t, Disjoint (Set.Ioo t b) σ := by
  classical
  have hfin : (σ ∩ Set.Ioo t (t + 1)).Finite :=
    (hσ.finite_inter_Ioc t (t + 1)).subset fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.1, h2.2.le⟩
  rcases hfin.toFinset.eq_empty_or_nonempty with hemp | hne
  · refine ⟨t + 1, lt_add_one t, Set.disjoint_left.mpr fun s hs hsσ ↦ ?_⟩
    have hmem : s ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hsσ, hs⟩
    rw [hemp] at hmem; exact Finset.notMem_empty s hmem
  · let b := hfin.toFinset.min' hne
    have hb_mem : b ∈ σ ∩ Set.Ioo t (t + 1) := hfin.mem_toFinset.mp (Finset.min'_mem _ hne)
    refine ⟨b, hb_mem.2.1, Set.disjoint_left.mpr fun s hs hsσ ↦ ?_⟩
    have hmem : s ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hsσ, hs.1, hs.2.trans hb_mem.2.2⟩
    exact (Finset.min'_le _ s hmem).not_gt hs.2

/-- For every `t : ℝ`, there is an impulse-free open interval `(a, t)` to the left of `t`. -/
theorem IsImpulseSet.exists_Ioo_disjoint_left {σ : Set ℝ} (hσ : IsImpulseSet σ) (t : ℝ) :
    ∃ a < t, Disjoint (Set.Ioo a t) σ := by
  classical
  have hfin : (σ ∩ Set.Ioo (t - 1) t).Finite :=
    (hσ.finite_inter_Ioc (t - 1) t).subset fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.1, h2.2.le⟩
  rcases hfin.toFinset.eq_empty_or_nonempty with hemp | hne
  · refine ⟨t - 1, sub_one_lt t, Set.disjoint_left.mpr fun s hs hsσ ↦ ?_⟩
    have hmem : s ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hsσ, hs⟩
    rw [hemp] at hmem; exact Finset.notMem_empty s hmem
  · let a := hfin.toFinset.max' hne
    have ha_mem : a ∈ σ ∩ Set.Ioo (t - 1) t := hfin.mem_toFinset.mp (Finset.max'_mem _ hne)
    refine ⟨a, ha_mem.2.2, Set.disjoint_left.mpr fun s hs hsσ ↦ ?_⟩
    have hmem : s ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hsσ, ha_mem.2.1.trans hs.1, hs.2⟩
    exact (Finset.le_max' _ s hmem).not_gt hs.1

/-! #### Sequence representation of impulse-time sets -/

/-- A pair `(N, τ)` with $N \in \mathbb{N} \cup \{\infty\}$ and $\tau : \mathbb{N} \to \mathbb{R}$
represents a finite or infinite strictly increasing positive sequence $0 < \tau_1 < \tau_2 < \dots$
(for $1 \le k \le N$) that diverges to $+\infty$ when $N = \infty$. -/
@[expose] def IsImpulseSeqRep (N : ℕ∞) (τ : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 1 ≤ k → (k : ℕ∞) ≤ N → 0 < τ k) ∧
    (∀ j k : ℕ, 1 ≤ j → j < k → (k : ℕ∞) ≤ N → τ j < τ k) ∧
    (N = ⊤ → Filter.Tendsto τ Filter.atTop Filter.atTop)

/-- Definitional unfolding of `PaperLib.Dynamics.IsImpulseSeqRep`. -/
theorem isImpulseSeqRep_def (N : ℕ∞) (τ : ℕ → ℝ) :
    IsImpulseSeqRep N τ =
      ((∀ k : ℕ, 1 ≤ k → (k : ℕ∞) ≤ N → 0 < τ k) ∧
        (∀ j k : ℕ, 1 ≤ j → j < k → (k : ℕ∞) ≤ N → τ j < τ k) ∧
        (N = ⊤ → Filter.Tendsto τ Filter.atTop Filter.atTop)) := rfl

@[grind =]
theorem isImpulseSeqRep_iff {N : ℕ∞} {τ : ℕ → ℝ} :
    IsImpulseSeqRep N τ ↔
      (∀ k : ℕ, 1 ≤ k → (k : ℕ∞) ≤ N → 0 < τ k) ∧
        (∀ j k : ℕ, 1 ≤ j → j < k → (k : ℕ∞) ≤ N → τ j < τ k) ∧
        (N = ⊤ → Filter.Tendsto τ Filter.atTop Filter.atTop) := Iff.rfl

/-- Every sequence representation `(N, τ)` generates an `IsImpulseSet`. -/
theorem isImpulseSet_of_seqRep {N : ℕ∞} {τ : ℕ → ℝ} (h : IsImpulseSeqRep N τ) :
    IsImpulseSet {t : ℝ | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) ≤ N ∧ τ k = t} := by
  classical
  refine ⟨?_, fun T ↦ ?_⟩
  · rintro t ⟨k, hk1, hkN, rfl⟩; exact h.1 k hk1 hkN
  · cases N with
    | top =>
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((h.2.2 rfl).eventually_gt_atTop T)
      refine ((Finset.range K).image τ).finite_toSet.subset ?_
      rintro t ⟨⟨k, _, _, rfl⟩, _, hkT⟩
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨k, Finset.mem_range.mpr ?_, rfl⟩
      by_contra! hge
      exact (hK k hge).not_ge hkT
    | coe n =>
      refine ((Finset.Icc 1 n).image τ).finite_toSet.subset ?_
      rintro t ⟨⟨k, hk1, hkn, rfl⟩, _⟩
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, Nat.cast_le.mp hkn⟩, rfl⟩

private lemma prefix_sort_of_impulses {σ : Set ℝ} (hσ : IsImpulseSet σ) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) :
    let _ := Classical.decRel (· ≤ · : ℝ → ℝ → Prop)
    let _ := Classical.decEq ℝ
    ∃ r : List ℝ, (hσ.2 m₂).toFinset.sort (· ≤ ·) = (hσ.2 m₁).toFinset.sort (· ≤ ·) ++ r := by
  classical
  let s₁ := (hσ.2 m₁).toFinset
  let s₂ := (hσ.2 m₂).toFinset
  refine ⟨(s₂ \ s₁).sort (· ≤ ·), ?_⟩
  have hsub : s₁ ⊆ s₂ := fun x hx ↦ by
    have hx' := (hσ.2 m₁).mem_toFinset.mp hx
    exact (hσ.2 m₂).mem_toFinset.mpr ⟨hx'.1, hx'.2.1, hx'.2.2.trans (Nat.cast_le.mpr hm)⟩
  have hlt : ∀ a ∈ s₁.sort (· ≤ ·), ∀ b ∈ (s₂ \ s₁).sort (· ≤ ·), a < b := by
    intro a ha b hb
    have ha' := (hσ.2 m₁).mem_toFinset.mp ((Finset.mem_sort _).mp ha)
    have hb_mem := Finset.mem_sdiff.mp ((Finset.mem_sort _).mp hb)
    have hb' := (hσ.2 m₂).mem_toFinset.mp hb_mem.1
    have hgt : (m₁ : ℝ) < b := by
      by_contra! hle
      exact hb_mem.2 ((hσ.2 m₁).mem_toFinset.mpr ⟨hb'.1, hb'.2.1, hle⟩)
    exact ha'.2.2.trans_lt hgt
  refine (s₂.sortedLT_sort).eq_of_mem_iff
    (List.sortedLT_append.mpr ⟨s₁.sortedLT_sort, (s₂ \ s₁).sortedLT_sort, hlt⟩) ?_
  intro x
  simp only [Finset.mem_sort, List.mem_append, Finset.mem_sdiff]
  exact ⟨fun hx ↦ if h1 : x ∈ s₁ then Or.inl h1 else Or.inr ⟨hx, h1⟩,
    fun h ↦ h.elim (fun h1 ↦ hsub h1) And.left⟩

/-- Every impulse-time set admits a canonical sequence representation `(N, τ)`. -/
theorem IsImpulseSet.exists_seqRep {σ : Set ℝ} (hσ : IsImpulseSet σ) :
    ∃ (N : ℕ∞) (τ : ℕ → ℝ), IsImpulseSeqRep N τ ∧
      σ = {t : ℝ | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) ≤ N ∧ τ k = t} := by
  classical
  by_cases hfin : σ.Finite
  · let l := hfin.toFinset.sort (· ≤ ·)
    let n := l.length
    let τ : ℕ → ℝ := fun k ↦ if hk : 1 ≤ k ∧ k ≤ n then l[k - 1]'(by omega) else 0
    have hτ_eq : ∀ k : ℕ, (hk : 1 ≤ k ∧ k ≤ n) → τ k = l[k - 1]'(by omega) := fun k hk ↦ by
      dsimp only [τ]; exact dite_eq_left hk
    refine ⟨(n : ℕ∞), τ, ⟨?_, ?_, fun htop ↦ absurd htop (ENat.natCast_ne_top n)⟩, ?_⟩
    · intro k hk1 hkN
      have hkn : k ≤ n := Nat.cast_le.mp hkN
      rw [hτ_eq k ⟨hk1, hkn⟩]
      exact hσ.pos_of_mem (hfin.mem_toFinset.mp ((Finset.mem_sort _).mp (List.getElem_mem _)))
    · intro j k hj1 hjk hkN
      have hkn : k ≤ n := Nat.cast_le.mp hkN
      have hjn : j ≤ n := hjk.le.trans hkn
      rw [hτ_eq j ⟨hj1, hjn⟩, hτ_eq k ⟨hj1.trans hjk.le, hkn⟩]
      exact (hfin.toFinset.sortedLT_sort).getElem_lt_getElem_iff.mpr (by omega)
    · ext t; simp only [Set.mem_ofPred_eq]
      constructor
      · intro ht
        have hmem : t ∈ l := (Finset.mem_sort _).mpr (hfin.mem_toFinset.mpr ht)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        refine ⟨i + 1, by omega, Nat.cast_le.mpr (by omega), ?_⟩
        rw [hτ_eq (i + 1) ⟨by omega, by omega⟩]
        simp only [Nat.add_sub_cancel]
      · rintro ⟨k, hk1, hkN, rfl⟩
        have hkn : k ≤ n := Nat.cast_le.mp hkN
        rw [hτ_eq k ⟨hk1, hkn⟩]
        exact hfin.mem_toFinset.mp ((Finset.mem_sort _).mp (List.getElem_mem _))
  · have hinf : σ.Infinite := hfin
    have hex_m : ∀ k : ℕ, ∃ m : ℕ, k + 1 ≤ (hσ.2 m).toFinset.card := by
      intro k
      obtain ⟨F, hF_sub, hF_card⟩ := hinf.exists_subset_card_eq (k + 1)
      obtain ⟨m, hm⟩ := exists_nat_ge (∑ x ∈ F, |x|)
      refine ⟨m, ?_⟩
      rw [← hF_card]
      refine Finset.card_le_card fun x hx ↦ ?_
      have hxσ : x ∈ σ := hF_sub hx
      have hx_le : x ≤ (m : ℝ) :=
        (le_abs_self x).trans ((Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) hx).trans hm)
      exact (hσ.2 m).mem_toFinset.mpr ⟨hxσ, hσ.pos_of_mem hxσ, hx_le⟩
    let m : ℕ → ℕ := fun k ↦ Nat.find (hex_m k)
    have hm_spec : ∀ k : ℕ, k < ((hσ.2 (m k)).toFinset.sort (· ≤ ·)).length := fun k ↦ by
      rw [Finset.length_sort]; exact Nat.lt_of_succ_le (Nat.find_spec (hex_m k))
    let τ : ℕ → ℝ := fun k ↦ if 1 ≤ k then
      ((hσ.2 (m (k - 1))).toFinset.sort (· ≤ ·))[k - 1]'(hm_spec (k - 1)) else 0
    have hτ_def_pos : ∀ k : ℕ, 1 ≤ k →
        τ k = ((hσ.2 (m (k - 1))).toFinset.sort (· ≤ ·))[k - 1]'(hm_spec (k - 1)) :=
      fun k hk ↦ by dsimp only [τ]; exact ite_eq_left hk
    have hτ_eq_at : ∀ {k M : ℕ}, 1 ≤ k → m (k - 1) ≤ M →
        ∀ (hlen : k - 1 < ((hσ.2 M).toFinset.sort (· ≤ ·)).length),
        τ k = ((hσ.2 M).toFinset.sort (· ≤ ·))[k - 1]'hlen := by
      intro k M hk1 hmM hlen
      rw [hτ_def_pos k hk1]
      obtain ⟨r, hr⟩ := prefix_sort_of_impulses hσ hmM
      simp only [hr, List.getElem_append_left (hm_spec (k - 1))]
    have hτ_pos : ∀ k : ℕ, 1 ≤ k → 0 < τ k := by
      intro k hk1
      rw [hτ_def_pos k hk1]
      exact hσ.pos_of_mem ((hσ.2 _).mem_toFinset.mp ((Finset.mem_sort _).mp (List.getElem_mem _))).1
    have hτ_mono : ∀ j k : ℕ, 1 ≤ j → j < k → τ j < τ k := by
      intro j k hj1 hjk
      let M := max (m (j - 1)) (m (k - 1))
      have hlen_k : k - 1 < ((hσ.2 M).toFinset.sort (· ≤ ·)).length := by
        obtain ⟨r, hr⟩ := prefix_sort_of_impulses hσ (le_max_right (m (j - 1)) (m (k - 1)))
        rw [hr, List.length_append]
        exact Nat.lt_of_lt_of_le (hm_spec (k - 1)) (Nat.le_add_right _ _)
      have hlen_j : j - 1 < ((hσ.2 M).toFinset.sort (· ≤ ·)).length :=
        (by omega : j - 1 < k - 1).trans hlen_k
      rw [hτ_eq_at hj1 (le_max_left _ _) hlen_j,
        hτ_eq_at (hj1.trans hjk.le) (le_max_right _ _) hlen_k]
      exact ((hσ.2 M).toFinset.sortedLT_sort).getElem_lt_getElem_iff.mpr (by omega)
    have hτ_mem : ∀ k : ℕ, 1 ≤ k → τ k ∈ σ := by
      intro k hk1
      rw [hτ_def_pos k hk1]
      exact ((hσ.2 _).mem_toFinset.mp ((Finset.mem_sort _).mp (List.getElem_mem _))).1
    refine ⟨⊤, τ, ⟨fun k hk1 _ ↦ hτ_pos k hk1, fun j k hj1 hjk _ ↦ hτ_mono j k hj1 hjk, ?_⟩, ?_⟩
    · intro _
      rw [Filter.tendsto_atTop_atTop]
      intro b
      obtain ⟨n, hn⟩ := exists_nat_ge b
      refine ⟨(hσ.2 n).toFinset.card + 1, fun k hk ↦ ?_⟩
      by_contra! hlt
      have hsub : (Finset.range k).image (fun i ↦ τ (i + 1)) ⊆ (hσ.2 n).toFinset := by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
        have hi_lt : i < k := Finset.mem_range.mp hi
        have hle_τk : τ (i + 1) ≤ τ k := by
          rcases eq_or_lt_of_le (Nat.add_one_le_iff.mpr hi_lt) with heq | hlt'
          · rw [heq]
          · exact (hτ_mono (i + 1) k (Nat.succ_pos i) hlt').le
        exact (hσ.2 n).mem_toFinset.mpr
          ⟨hτ_mem (i + 1) (Nat.succ_pos i), hτ_pos (i + 1) (Nat.succ_pos i),
            hle_τk.trans (hlt.le.trans hn)⟩
      have hinj : Set.InjOn (fun i : ℕ ↦ τ (i + 1)) (Finset.range k : Set ℕ) := by
        intro i₁ _ i₂ _ heq
        rcases lt_trichotomy i₁ i₂ with h12 | rfl | h21
        · exact absurd heq (hτ_mono (i₁ + 1) (i₂ + 1) (Nat.succ_pos i₁) (by omega)).ne
        · rfl
        · exact absurd heq.symm (hτ_mono (i₂ + 1) (i₁ + 1) (Nat.succ_pos i₂) (by omega)).ne
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
      omega
    · ext t; simp only [Set.mem_ofPred_eq]
      constructor
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_ge t
        have hmem_fin : t ∈ (hσ.2 n).toFinset :=
          (hσ.2 n).mem_toFinset.mpr ⟨ht, hσ.pos_of_mem ht, hn⟩
        obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem
          ((Finset.mem_sort (· ≤ · : ℝ → ℝ → Prop)).mpr hmem_fin)
        have hlen_n : i < ((hσ.2 n).toFinset.sort (· ≤ · : ℝ → ℝ → Prop)).length := hi
        have hcard_le : i + 1 ≤ (hσ.2 n).toFinset.card := by
          rw [Finset.length_sort] at hi; exact hi
        have hm_le : m i ≤ n := Nat.find_min' (hex_m i) hcard_le
        refine ⟨i + 1, Nat.succ_pos i, le_top, ?_⟩
        rw [hτ_eq_at (Nat.succ_pos i) hm_le hlen_n]
        exact hi_eq
      · rintro ⟨k, hk1, _, rfl⟩
        exact hτ_mem k hk1

/-- **Uniqueness of sequence representations.** Two sequence representations `(N₁, τ₁)` and
`(N₂, τ₂)` generating the same impulse-time set have equal lengths `N₁ = N₂` and agree at every
valid index `1 ≤ k ≤ N₁`. -/
theorem IsImpulseSeqRep.unique {N₁ N₂ : ℕ∞} {τ₁ τ₂ : ℕ → ℝ}
    (h₁ : IsImpulseSeqRep N₁ τ₁) (h₂ : IsImpulseSeqRep N₂ τ₂)
    (heq : {t : ℝ | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) ≤ N₁ ∧ τ₁ k = t} =
      {t : ℝ | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) ≤ N₂ ∧ τ₂ k = t}) :
    N₁ = N₂ ∧ ∀ k : ℕ, 1 ≤ k → (k : ℕ∞) ≤ N₁ → τ₁ k = τ₂ k := by
  have hagree : ∀ k : ℕ, 1 ≤ k → (k : ℕ∞) ≤ N₁ → (k : ℕ∞) ≤ N₂ → τ₁ k = τ₂ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk1 hkN₁ hkN₂
      have h1_in : τ₁ k ∈ {t : ℝ | ∃ j : ℕ, 1 ≤ j ∧ (j : ℕ∞) ≤ N₂ ∧ τ₂ j = t} := by
        rw [← heq]; exact ⟨k, hk1, hkN₁, rfl⟩
      obtain ⟨j, hj1, hjN₂, hj_eq⟩ := h1_in
      have hk_le_j : k ≤ j := by
        by_contra! hlt
        exact (h₁.2.1 j k hj1 hlt hkN₁).ne
          ((ih j hlt hj1 ((Nat.cast_le.mpr hlt.le).trans hkN₁) hjN₂).trans hj_eq)
      have h2_in : τ₂ k ∈ {t : ℝ | ∃ r : ℕ, 1 ≤ r ∧ (r : ℕ∞) ≤ N₁ ∧ τ₁ r = t} := by
        rw [heq]; exact ⟨k, hk1, hkN₂, rfl⟩
      obtain ⟨r, hr1, hrN₁, hr_eq⟩ := h2_in
      have hk_le_r : k ≤ r := by
        by_contra! hlt
        exact (h₂.2.1 r k hr1 hlt hkN₂).ne
          ((ih r hlt hr1 hrN₁ ((Nat.cast_le.mpr hlt.le).trans hkN₂)).symm.trans hr_eq)
      have hle1 : τ₂ k ≤ τ₁ k := by
        rcases eq_or_lt_of_le hk_le_j with rfl | hlt
        · exact hj_eq.le
        · exact (h₂.2.1 k j hk1 hlt hjN₂).le.trans hj_eq.le
      have hle2 : τ₁ k ≤ τ₂ k := by
        rcases eq_or_lt_of_le hk_le_r with rfl | hlt
        · exact hr_eq.le
        · exact (h₁.2.1 k r hk1 hlt hrN₁).le.trans hr_eq.le
      exact le_antisymm hle2 hle1
  have hN_le : ∀ {M₁ M₂ : ℕ∞} {σ₁ σ₂ : ℕ → ℝ},
      IsImpulseSeqRep M₁ σ₁ → IsImpulseSeqRep M₂ σ₂ →
      {t : ℝ | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) ≤ M₁ ∧ σ₁ k = t} =
        {t : ℝ | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) ≤ M₂ ∧ σ₂ k = t} →
      (∀ k : ℕ, 1 ≤ k → (k : ℕ∞) ≤ M₁ → (k : ℕ∞) ≤ M₂ → σ₁ k = σ₂ k) →
      M₁ ≤ M₂ := by
    intro M₁ M₂ σ₁ σ₂ hM₁ hM₂ hset hag
    by_contra! hlt
    cases M₂ with
    | top => exact not_top_lt hlt
    | coe n =>
      have hn1_le : ((n + 1 : ℕ) : ℕ∞) ≤ M₁ := Order.add_one_le_of_lt hlt
      have hin : σ₁ (n + 1) ∈ {t : ℝ | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) ≤ n ∧ σ₂ k = t} := by
        rw [← hset]; exact ⟨n + 1, Nat.succ_pos n, hn1_le, rfl⟩
      obtain ⟨j, hj1, hjn, hj_eq⟩ := hin
      have hj_le_M₁ : (j : ℕ∞) ≤ M₁ := hjn.trans hlt.le
      have hag_j := hag j hj1 hj_le_M₁ hjn
      have hj_lt : j < n + 1 := Nat.lt_succ_of_le (Nat.cast_le.mp hjn)
      exact (hM₁.2.1 j (n + 1) hj1 hj_lt hn1_le).ne (hag_j.trans hj_eq)
  have hN : N₁ = N₂ := le_antisymm
    (hN_le h₁ h₂ heq hagree)
    (hN_le h₂ h₁ heq.symm fun k hk1 hk2 hk1' ↦ (hagree k hk1 hk1' hk2).symm)
  exact ⟨hN, fun k hk1 hkN₁ ↦ hagree k hk1 hkN₁ (hN ▸ hkN₁)⟩

/-! #### Jump counts, ordered impulse lists, and average dwell time -/

/-- Number of impulse times of `σ` lying in the half-open interval `(s, t]`. -/
@[expose] noncomputable def jumpCount (σ : Set ℝ) (s t : ℝ) : ℕ :=
  (σ ∩ Set.Ioc s t).ncard

/-- Definitional unfolding of `PaperLib.Dynamics.jumpCount`. -/
theorem jumpCount_def (σ : Set ℝ) (s t : ℝ) :
    jumpCount σ s t = (σ ∩ Set.Ioc s t).ncard := rfl

/-- `jumpCount σ s t` vanishes whenever `t ≤ s`. -/
theorem jumpCount_eq_zero_of_le (σ : Set ℝ) {s t : ℝ} (h : t ≤ s) :
    jumpCount σ s t = 0 := by
  simp [jumpCount, Set.Ioc_eq_empty_of_le h]

/-- `jumpCount σ s t` vanishes when `Set.Ioc s t` is disjoint from `σ`. -/
theorem jumpCount_eq_zero_of_disjoint {σ : Set ℝ} {s t : ℝ} (h : Disjoint (Set.Ioc s t) σ) :
    jumpCount σ s t = 0 := by
  simp [jumpCount, h.symm.inter_eq]

/-- Additivity of `jumpCount` across contiguous intervals `(s, u]` and `(u, t]`. -/
theorem IsImpulseSet.jumpCount_add {σ : Set ℝ} (hσ : IsImpulseSet σ) {s u t : ℝ}
    (hsu : s ≤ u) (hut : u ≤ t) :
    jumpCount σ s u + jumpCount σ u t = jumpCount σ s t := by
  have hunion : (σ ∩ Set.Ioc s u) ∪ (σ ∩ Set.Ioc u t) = σ ∩ Set.Ioc s t := by
    rw [← Set.inter_union_distrib_left, Set.Ioc_union_Ioc_eq_Ioc hsu hut]
  have hdisj : Disjoint (σ ∩ Set.Ioc s u) (σ ∩ Set.Ioc u t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.2.not_gt h2.2.1
  rw [jumpCount_def, jumpCount_def, jumpCount_def, ← hunion]
  exact (Set.ncard_union_eq hdisj (hσ.finite_inter_Ioc s u) (hσ.finite_inter_Ioc u t)).symm

/-- Monotonicity of `jumpCount σ s t` in the right endpoint `t`. -/
theorem IsImpulseSet.jumpCount_mono_right {σ : Set ℝ} (hσ : IsImpulseSet σ) (s : ℝ)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    jumpCount σ s t₁ ≤ jumpCount σ s t₂ :=
  Set.ncard_le_ncard (Set.inter_subset_inter_right σ (Set.Ioc_subset_Ioc_right ht))
    (hσ.finite_inter_Ioc s t₂)

/-- Antitonicity of `jumpCount σ s t` in the left endpoint `s`. -/
theorem IsImpulseSet.jumpCount_mono_left {σ : Set ℝ} (hσ : IsImpulseSet σ) {s₁ s₂ : ℝ}
    (t : ℝ) (hs : s₁ ≤ s₂) :
    jumpCount σ s₂ t ≤ jumpCount σ s₁ t :=
  Set.ncard_le_ncard (Set.inter_subset_inter_right σ (Set.Ioc_subset_Ioc_left hs))
    (hσ.finite_inter_Ioc s₁ t)

/-- Splitting off the right endpoint `t ∈ σ` when `s < t`. -/
theorem IsImpulseSet.jumpCount_Ioc_eq_Ioo_add_one {σ : Set ℝ} (hσ : IsImpulseSet σ)
    {s t : ℝ} (hst : s < t) (ht : t ∈ σ) :
    jumpCount σ s t = (σ ∩ Set.Ioo s t).ncard + 1 := by
  have hfin : (σ ∩ Set.Ioo s t).Finite :=
    (hσ.finite_inter_Ioc s t).subset (Set.inter_subset_inter_right σ Set.Ioo_subset_Ioc_self)
  have hins : σ ∩ Set.Ioc s t = insert t (σ ∩ Set.Ioo s t) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_insert_iff, Set.mem_Ioo]
    constructor
    · rintro ⟨hxσ, hsx, hxt⟩
      rcases eq_or_lt_of_le hxt with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hxσ, hsx, hlt⟩
    · rintro (rfl | ⟨hxσ, hsx, hxt⟩)
      · exact ⟨ht, hst, le_rfl⟩
      · exact ⟨hxσ, hsx, hxt.le⟩
  rw [jumpCount_def, hins]
  exact Set.ncard_insert_of_notMem (s := σ ∩ Set.Ioo s t) (a := t)
    (fun h ↦ lt_irrefl t h.2.2) hfin

/-- When `t ∉ σ`, `jumpCount σ s t` equals `(σ ∩ Set.Ioo s t).ncard`. -/
theorem jumpCount_Ioc_eq_Ioo {σ : Set ℝ} {s t : ℝ} (ht : t ∉ σ) :
    jumpCount σ s t = (σ ∩ Set.Ioo s t).ncard := by
  have heq : σ ∩ Set.Ioc s t = σ ∩ Set.Ioo s t := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo]
    exact ⟨fun ⟨hxσ, hsx, hxt⟩ ↦ ⟨hxσ, hsx, lt_of_le_of_ne hxt fun h ↦ ht (h ▸ hxσ)⟩,
      fun ⟨hxσ, hsx, hxt⟩ ↦ ⟨hxσ, hsx, hxt.le⟩⟩
  rw [jumpCount_def, heq]

/-- Right-continuity of `u ↦ jumpCount σ s u` at every `t : ℝ`. -/
theorem IsImpulseSet.eventually_jumpCount_eq_right {σ : Set ℝ} (hσ : IsImpulseSet σ)
    (s t : ℝ) :
    ∀ᶠ u in nhdsWithin t (Set.Ioi t), jumpCount σ s u = jumpCount σ s t := by
  rcases le_or_gt s t with hst | hts
  · obtain ⟨b, htb, hdisj⟩ := hσ.exists_Ioo_disjoint_right t
    filter_upwards [Ioo_mem_nhdsGT (a := b) htb] with u hu
    have hdisj' : Disjoint (Set.Ioc t u) σ :=
      hdisj.mono_left fun _ hx ↦ by
        simp only [Set.mem_Ioc, Set.mem_Ioo] at hx ⊢
        exact ⟨hx.1, hx.2.trans_lt hu.2⟩
    rw [← hσ.jumpCount_add hst hu.1.le, jumpCount_eq_zero_of_disjoint hdisj', add_zero]
  · filter_upwards [Ioo_mem_nhdsGT (a := s) hts] with u hu
    rw [jumpCount_eq_zero_of_le σ hu.2.le, jumpCount_eq_zero_of_le σ hts.le]

/-- Left-continuity of `u ↦ jumpCount σ s u` at any non-impulse time `t ∉ σ`. -/
theorem IsImpulseSet.eventually_jumpCount_eq_left {σ : Set ℝ} (hσ : IsImpulseSet σ)
    (s : ℝ) {t : ℝ} (ht : t ∉ σ) :
    ∀ᶠ u in nhdsWithin t (Set.Iio t), jumpCount σ s u = jumpCount σ s t := by
  rcases le_or_gt t s with hts | hst
  · filter_upwards [Ioo_mem_nhdsLT (a := t - 1) (sub_one_lt t)] with u hu
    rw [jumpCount_eq_zero_of_le σ (hu.2.le.trans hts), jumpCount_eq_zero_of_le σ hts]
  · obtain ⟨a, hat, hdisj⟩ := hσ.exists_Ioo_disjoint_left t
    filter_upwards [Ioo_mem_nhdsLT (a := max s a) (max_lt hst hat)] with u hu
    have hsu : s < u := (le_max_left s a).trans_lt hu.1
    have hau : a < u := (le_max_right s a).trans_lt hu.1
    have hdisj' : Disjoint (Set.Ioc u t) σ :=
      Set.disjoint_left.mpr fun x hx hxσ ↦ by
        simp only [Set.mem_Ioc] at hx
        exact Set.disjoint_left.mp hdisj
          ⟨hau.trans hx.1, lt_of_le_of_ne hx.2 fun h ↦ ht (h ▸ hxσ)⟩ hxσ
    rw [← hσ.jumpCount_add hsu.le hu.2.le, jumpCount_eq_zero_of_disjoint hdisj', add_zero]

/-- Strictly increasing list of impulse times of `σ` in `(s, t]` (empty if infinite). -/
noncomputable def impulsesIn (σ : Set ℝ) (s t : ℝ) : List ℝ := by
  classical
  exact if h : (σ ∩ Set.Ioc s t).Finite then h.toFinset.sort (· ≤ ·) else []

/-- Definitional evaluation of `impulsesIn σ s t` when `(σ ∩ Set.Ioc s t).Finite`. -/
theorem impulsesIn_eq_sort {σ : Set ℝ} {s t : ℝ} (h : (σ ∩ Set.Ioc s t).Finite) :
    impulsesIn σ s t =
      let _ := Classical.decRel (· ≤ · : ℝ → ℝ → Prop)
      h.toFinset.sort (· ≤ ·) := by
  classical
  dsimp only [impulsesIn]
  exact dite_eq_left h

/-- Membership characterization for `impulsesIn σ s t` on an impulse-time set. -/
theorem IsImpulseSet.mem_impulsesIn_iff {σ : Set ℝ} (hσ : IsImpulseSet σ) {s t x : ℝ} :
    x ∈ impulsesIn σ s t ↔ x ∈ σ ∧ s < x ∧ x ≤ t := by
  classical
  rw [impulsesIn_eq_sort (hσ.finite_inter_Ioc s t), Finset.mem_sort,
    (hσ.finite_inter_Ioc s t).mem_toFinset, Set.mem_inter_iff, Set.mem_Ioc]

/-- `impulsesIn σ s t` is strictly increasing (`List.IsChain (· < ·)`). -/
theorem IsImpulseSet.impulsesIn_chain_lt {σ : Set ℝ} (hσ : IsImpulseSet σ) (s t : ℝ) :
    List.IsChain (· < ·) (impulsesIn σ s t) := by
  classical
  rw [impulsesIn_eq_sort (hσ.finite_inter_Ioc s t), List.isChain_iff_pairwise]
  exact ((hσ.finite_inter_Ioc s t).toFinset.sortedLT_sort).pairwise

/-- The length of `impulsesIn σ s t` equals `jumpCount σ s t`. -/
theorem IsImpulseSet.length_impulsesIn {σ : Set ℝ} (hσ : IsImpulseSet σ) (s t : ℝ) :
    (impulsesIn σ s t).length = jumpCount σ s t := by
  classical
  rw [impulsesIn_eq_sort (hσ.finite_inter_Ioc s t), Finset.length_sort, jumpCount_def,
    Set.ncard_eq_toFinset_card _ (hσ.finite_inter_Ioc s t)]

/-- `impulsesIn σ s t` is empty whenever `t ≤ s`. -/
theorem impulsesIn_eq_nil_of_le (σ : Set ℝ) {s t : ℝ} (h : t ≤ s) :
    impulsesIn σ s t = [] := by
  classical
  have hemp : σ ∩ Set.Ioc s t = ∅ := by simp [Set.Ioc_eq_empty_of_le h]
  rw [impulsesIn_eq_sort (hemp ▸ Set.finite_empty)]
  simp [hemp]

private lemma IsImpulseSet.sortedLT_impulsesIn {σ : Set ℝ} (hσ : IsImpulseSet σ) (s t : ℝ) :
    (impulsesIn σ s t).SortedLT := by
  classical
  rw [impulsesIn_eq_sort (hσ.finite_inter_Ioc s t)]
  exact (hσ.finite_inter_Ioc s t).toFinset.sortedLT_sort

/-- Concatenation of `impulsesIn` across contiguous intervals `(s, u]` and `(u, t]`. -/
theorem IsImpulseSet.impulsesIn_append {σ : Set ℝ} (hσ : IsImpulseSet σ) {s u t : ℝ}
    (hsu : s ≤ u) (hut : u ≤ t) :
    impulsesIn σ s t = impulsesIn σ s u ++ impulsesIn σ u t := by
  have hs2 : (impulsesIn σ s u ++ impulsesIn σ u t).SortedLT :=
    List.sortedLT_append.mpr ⟨hσ.sortedLT_impulsesIn s u, hσ.sortedLT_impulsesIn u t,
      fun a ha b hb ↦ (hσ.mem_impulsesIn_iff.mp ha).2.2.trans_lt
        (hσ.mem_impulsesIn_iff.mp hb).2.1⟩
  refine (hσ.sortedLT_impulsesIn s t).eq_of_mem_iff hs2 fun x ↦ ?_
  simp only [List.mem_append, hσ.mem_impulsesIn_iff]
  constructor
  · rintro ⟨hxσ, hsx, hxt⟩
    rcases le_or_gt x u with hxu | hux
    · exact Or.inl ⟨hxσ, hsx, hxu⟩
    · exact Or.inr ⟨hxσ, hux, hxt⟩
  · rintro (⟨hxσ, hsx, hxu⟩ | ⟨hxσ, hux, hxt⟩)
    · exact ⟨hxσ, hsx, hxu.trans hut⟩
    · exact ⟨hxσ, hsu.trans_lt hux, hxt⟩

/-- List sum over `impulsesIn σ s t` agrees with the `Finset.sum` over
`(hσ.finite_inter_Ioc s t).toFinset`. -/
theorem IsImpulseSet.sum_impulsesIn_eq_sum_toFinset {M : Type*} [AddCommMonoid M]
    {σ : Set ℝ} (hσ : IsImpulseSet σ) (s t : ℝ) (g : ℝ → M) :
    ((impulsesIn σ s t).map g).sum = ∑ τ ∈ (hσ.finite_inter_Ioc s t).toFinset, g τ := by
  classical
  rw [impulsesIn_eq_sort (hσ.finite_inter_Ioc s t), ← Multiset.sum_coe,
    ← Multiset.map_coe, Finset.sort_eq]
  rfl

/-- **Hespanha–Morse average dwell time.** An impulse set `σ` has average dwell time `τ_D > 0`
with chatter bound `N₀ : ℕ` if `jumpCount σ t₀ t ≤ N₀ + (t - t₀) / τ_D` for all `0 ≤ t₀ < t`. -/
@[expose] def HasImpulseAverageDwellTime (σ : Set ℝ) (N₀ : ℕ) (τ_D : ℝ) : Prop :=
  IsImpulseSet σ ∧ 0 < τ_D ∧
    ∀ ⦃t₀ t : ℝ⦄, 0 ≤ t₀ → t₀ < t → (jumpCount σ t₀ t : ℝ) ≤ (N₀ : ℝ) + (t - t₀) / τ_D

/-- Definitional unfolding of `PaperLib.Dynamics.HasImpulseAverageDwellTime`. -/
theorem hasImpulseAverageDwellTime_def (σ : Set ℝ) (N₀ : ℕ) (τ_D : ℝ) :
    HasImpulseAverageDwellTime σ N₀ τ_D =
      (IsImpulseSet σ ∧ 0 < τ_D ∧
        ∀ ⦃t₀ t : ℝ⦄, 0 ≤ t₀ → t₀ < t →
          (jumpCount σ t₀ t : ℝ) ≤ (N₀ : ℝ) + (t - t₀) / τ_D) := rfl

@[grind =]
theorem hasImpulseAverageDwellTime_iff {σ : Set ℝ} {N₀ : ℕ} {τ_D : ℝ} :
    HasImpulseAverageDwellTime σ N₀ τ_D ↔
      IsImpulseSet σ ∧ 0 < τ_D ∧
        ∀ ⦃t₀ t : ℝ⦄, 0 ≤ t₀ → t₀ < t →
          (jumpCount σ t₀ t : ℝ) ≤ (N₀ : ℝ) + (t - t₀) / τ_D := Iff.rfl

/-- Average dwell-time bound extended to non-strict inequalities `0 ≤ t₀ ≤ t`. -/
theorem HasImpulseAverageDwellTime.le_of_le {σ : Set ℝ} {N₀ : ℕ} {τ_D : ℝ}
    (h : HasImpulseAverageDwellTime σ N₀ τ_D) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (hle : t₀ ≤ t) :
    (jumpCount σ t₀ t : ℝ) ≤ (N₀ : ℝ) + (t - t₀) / τ_D := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp [jumpCount_eq_zero_of_le σ le_rfl]
  · exact h.2.2 ht₀ hlt

end ImpulseSets

/-! ### Impulsive differential equation solutions -/

section ImpulsiveSolutions

private lemma exists_gt_mem_icoTop {t₀ t : ℝ} {T_x : WithTop ℝ} (ht : t ∈ IcoTop t₀ T_x) :
    ∃ u > t, u ∈ IcoTop t₀ T_x := by
  cases T_x with
  | top =>
    exact ⟨t + 1, lt_add_one t, ⟨ht.1.trans (le_add_of_nonneg_right zero_le_one), by simp⟩⟩
  | coe T =>
    have htT : t < T := WithTop.coe_lt_coe.mp ht.2
    exact ⟨(t + T) / 2, by linarith,
      ⟨by linarith [ht.1], WithTop.coe_lt_coe.mpr (by linarith)⟩⟩

/-- A trajectory $x : \mathbb{R} \to E$ is a **right-continuous locally absolutely continuous
impulsive solution** on $[t_0, T_x)$ to $\dot{x} = F(t, x)$ ($t \notin \sigma$),
$x(t) = G(t, x(t^-))$ ($t \in \sigma$) with initial value $x(t_0) = x_0$. -/
@[expose] def IsImpulsiveSolOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Set ℝ) (F G : ℝ → E → E) (t₀ : ℝ) (T_x : WithTop ℝ) (x₀ : E) (x : ℝ → E) : Prop :=
  0 ≤ t₀ ∧ (t₀ : WithTop ℝ) < T_x ∧ x t₀ = x₀ ∧
    (∀ t ∈ IcoTop t₀ T_x, ContinuousWithinAt x (Set.Ici t) t) ∧
    (∀ a b : ℝ, Set.Ico a b ⊆ IcoTop t₀ T_x → Disjoint (Set.Ioo a b) σ →
      ∀ c ∈ Set.Ico a b, AbsolutelyContinuousOnInterval x a c) ∧
    (∀ t ∈ IcoTop t₀ T_x, t₀ < t → ∃ l : E, Filter.Tendsto x (𝓝[<] t) (𝓝 l)) ∧
    (∀ᵐ t ∂MeasureTheory.volume.restrict (IcoTop t₀ T_x \ σ), HasDerivAt x (F t (x t)) t) ∧
    (∀ t ∈ IcoTop t₀ T_x, t₀ < t → t ∈ σ → x t = G t (Function.leftLim x t))

/-- Definitional unfolding of `PaperLib.Dynamics.IsImpulsiveSolOn`. -/
theorem isImpulsiveSolOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Set ℝ) (F G : ℝ → E → E) (t₀ : ℝ) (T_x : WithTop ℝ) (x₀ : E) (x : ℝ → E) :
    IsImpulsiveSolOn σ F G t₀ T_x x₀ x =
      (0 ≤ t₀ ∧ (t₀ : WithTop ℝ) < T_x ∧ x t₀ = x₀ ∧
        (∀ t ∈ IcoTop t₀ T_x, ContinuousWithinAt x (Set.Ici t) t) ∧
        (∀ a b : ℝ, Set.Ico a b ⊆ IcoTop t₀ T_x → Disjoint (Set.Ioo a b) σ →
          ∀ c ∈ Set.Ico a b, AbsolutelyContinuousOnInterval x a c) ∧
        (∀ t ∈ IcoTop t₀ T_x, t₀ < t → ∃ l : E, Filter.Tendsto x (𝓝[<] t) (𝓝 l)) ∧
        (∀ᵐ t ∂MeasureTheory.volume.restrict (IcoTop t₀ T_x \ σ), HasDerivAt x (F t (x t)) t) ∧
        (∀ t ∈ IcoTop t₀ T_x, t₀ < t → t ∈ σ → x t = G t (Function.leftLim x t))) := rfl

@[grind =]
theorem isImpulsiveSolOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : Set ℝ} {F G : ℝ → E → E} {t₀ : ℝ} {T_x : WithTop ℝ} {x₀ : E} {x : ℝ → E} :
    IsImpulsiveSolOn σ F G t₀ T_x x₀ x ↔
      0 ≤ t₀ ∧ (t₀ : WithTop ℝ) < T_x ∧ x t₀ = x₀ ∧
        (∀ t ∈ IcoTop t₀ T_x, ContinuousWithinAt x (Set.Ici t) t) ∧
        (∀ a b : ℝ, Set.Ico a b ⊆ IcoTop t₀ T_x → Disjoint (Set.Ioo a b) σ →
          ∀ c ∈ Set.Ico a b, AbsolutelyContinuousOnInterval x a c) ∧
        (∀ t ∈ IcoTop t₀ T_x, t₀ < t → ∃ l : E, Filter.Tendsto x (𝓝[<] t) (𝓝 l)) ∧
        (∀ᵐ t ∂MeasureTheory.volume.restrict (IcoTop t₀ T_x \ σ), HasDerivAt x (F t (x t)) t) ∧
        (∀ t ∈ IcoTop t₀ T_x, t₀ < t → t ∈ σ → x t = G t (Function.leftLim x t)) := Iff.rfl

/-- Restricting an impulsive solution to a shorter valid horizon `T₁ ≤ T₂`. -/
theorem IsImpulsiveSolOn.mono_horizon {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : Set ℝ} {F G : ℝ → E → E} {t₀ : ℝ} {T₁ T₂ : WithTop ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsImpulsiveSolOn σ F G t₀ T₂ x₀ x) (ht₀ : (t₀ : WithTop ℝ) < T₁) (hT : T₁ ≤ T₂) :
    IsImpulsiveSolOn σ F G t₀ T₁ x₀ x := by
  have hsub : IcoTop t₀ T₁ ⊆ IcoTop t₀ T₂ := icoTop_subset_icoTop_of_le hT
  exact ⟨hx.1, ht₀, hx.2.2.1,
    fun t ht ↦ hx.2.2.2.1 t (hsub ht),
    fun a b hab hdisj c hc ↦ hx.2.2.2.2.1 a b (hab.trans hsub) hdisj c hc,
    fun t ht hlt ↦ hx.2.2.2.2.2.1 t (hsub ht) hlt,
    ae_restrict_of_ae_restrict_of_subset (Set.sdiff_subset_sdiff_left hsub) hx.2.2.2.2.2.2.1,
    fun t ht hlt htσ ↦ hx.2.2.2.2.2.2.2 t (hsub ht) hlt htσ⟩

/-- Congruence of `IsImpulsiveSolOn` with respect to trajectories agreeing on `IcoTop t₀ T_x`. -/
theorem IsImpulsiveSolOn.congr_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : Set ℝ} {F G : ℝ → E → E} {t₀ : ℝ} {T_x : WithTop ℝ} {x₀ : E} {x y : ℝ → E}
    (hx : IsImpulsiveSolOn σ F G t₀ T_x x₀ x) (hxy : Set.EqOn x y (IcoTop t₀ T_x)) :
    IsImpulsiveSolOn σ F G t₀ T_x x₀ y := by
  have ht₀_mem : t₀ ∈ IcoTop t₀ T_x := left_mem_icoTop.mpr hx.2.1
  refine ⟨hx.1, hx.2.1, (hxy ht₀_mem).symm.trans hx.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨u, htu, hu⟩ := exists_gt_mem_icoTop ht
    have hnhds : IcoTop t₀ T_x ∈ nhdsWithin t (Set.Ici t) := by
      refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici t)
        (Ioo_mem_nhds (sub_one_lt t) htu)) fun s hs ↦ ?_
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioo] at hs
      exact ⟨ht.1.trans hs.1, (WithTop.coe_lt_coe.mpr hs.2.2).trans hu.2⟩
    have hEq : Filter.EventuallyEq (nhdsWithin t (Set.Ici t)) y x :=
      Filter.eventuallyEq_of_mem hnhds fun s hs ↦ (hxy hs).symm
    exact (hx.2.2.2.1 t ht).congr_of_eventuallyEq hEq (hxy ht).symm
  · intro a b hab hdisj c hc
    have hsub_uIcc : Set.uIcc a c ⊆ IcoTop t₀ T_x := by
      rw [Set.uIcc_of_le hc.1]
      exact (Set.Icc_subset_Ico_right hc.2).trans hab
    exact (hx.2.2.2.2.1 a b hab hdisj c hc).congr fun s hs ↦ hxy (hsub_uIcc hs)
  · intro t ht hlt
    have hsub_ioo : Set.Ioo t₀ t ⊆ IcoTop t₀ T_x :=
      fun s hs ↦ ⟨hs.1.le, (WithTop.coe_lt_coe.mpr hs.2).trans ht.2⟩
    have hEq : Filter.EventuallyEq (nhdsWithin t (Set.Iio t)) x y :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hlt) fun s hs ↦ hxy (hsub_ioo hs)
    obtain ⟨l, hl⟩ := hx.2.2.2.2.2.1 t ht hlt
    exact ⟨l, hl.congr' hEq⟩
  · have hne_t₀ : ∀ᵐ t ∂MeasureTheory.volume.restrict (IcoTop t₀ T_x \ σ), t ≠ t₀ := by
      rw [ae_iff]
      refine measure_mono_null (fun t ht ↦ ?_) (measure_singleton t₀)
      simpa using ht
    have hmem : ∀ᵐ t ∂MeasureTheory.volume.restrict (IcoTop t₀ T_x \ σ), t ∈ IcoTop t₀ T_x :=
      ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset
        (ae_restrict_mem (measurableSet_icoTop t₀ T_x))
    filter_upwards [hx.2.2.2.2.2.2.1, hne_t₀, hmem] with t hderiv hne ht
    have ht₀t : t₀ < t := lt_of_le_of_ne ht.1 hne.symm
    obtain ⟨u, htu, hu⟩ := exists_gt_mem_icoTop ht
    have hEq : Filter.EventuallyEq (nhds t) y x := by
      refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht₀t htu) fun s hs ↦ ?_
      exact (hxy ⟨hs.1.le, (WithTop.coe_lt_coe.mpr hs.2).trans hu.2⟩).symm
    rw [← hxy ht]
    exact hderiv.congr_of_eventuallyEq hEq
  · intro t ht hlt htσ
    have hsub_ioo : Set.Ioo t₀ t ⊆ IcoTop t₀ T_x :=
      fun s hs ↦ ⟨hs.1.le, (WithTop.coe_lt_coe.mpr hs.2).trans ht.2⟩
    rw [← hxy ht, ← leftLim_eq_of_eqOn_Ioo hlt (hxy.mono hsub_ioo) (hx.2.2.2.2.2.1 t ht hlt)]
    exact hx.2.2.2.2.2.2.2 t ht hlt htσ

/-- Congruence of `IsImpulsiveSolOn` with respect to vector field `F` and jump map `G`. -/
theorem IsImpulsiveSolOn.congr_data {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : Set ℝ} {F₁ F₂ G₁ G₂ : ℝ → E → E} {t₀ : ℝ} {T_x : WithTop ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsImpulsiveSolOn σ F₁ G₁ t₀ T_x x₀ x)
    (hF : ∀ᵐ t ∂MeasureTheory.volume.restrict (IcoTop t₀ T_x \ σ), F₁ t (x t) = F₂ t (x t))
    (hG : ∀ t ∈ IcoTop t₀ T_x, t₀ < t → t ∈ σ →
      G₁ t (Function.leftLim x t) = G₂ t (Function.leftLim x t)) :
    IsImpulsiveSolOn σ F₂ G₂ t₀ T_x x₀ x := by
  refine ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1, ?_, ?_⟩
  · filter_upwards [hx.2.2.2.2.2.2.1, hF] with t hderiv heq
    rwa [← heq]
  · intro t ht hlt htσ
    rw [← hG t ht hlt htσ]
    exact hx.2.2.2.2.2.2.2 t ht hlt htσ

/-- Boundedness of an impulsive solution on any compact subinterval `[t₀, T] ⊆ [t₀, T_x)`. -/
theorem IsImpulsiveSolOn.isBounded_image_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : Set ℝ} {F G : ℝ → E → E} {t₀ : ℝ} {T_x : WithTop ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsImpulsiveSolOn σ F G t₀ T_x x₀ x) {T : ℝ} (hT : T ∈ IcoTop t₀ T_x) :
    Bornology.IsBounded (x '' Set.Icc t₀ T) :=
  isBounded_image_Icc_of_cadlag
    (fun t ht ↦ hx.2.2.2.1 t (Icc_subset_icoTop hT.2 ht))
    (fun t ht ↦ hx.2.2.2.2.2.1 t (Icc_subset_icoTop hT.2 (Set.Ioc_subset_Icc_self ht)) ht.1)

private lemma eq_add_intervalIntegral_of_impulsesIn_nil {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {σ : Set ℝ} {F G : ℝ → E → E} {t₀ a b : ℝ}
    {T_x : WithTop ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsImpulsiveSolOn σ F G t₀ T_x x₀ x) (hσ : IsImpulseSet σ)
    (hint : ∀ T ∈ IcoTop t₀ T_x,
      MeasureTheory.IntegrableOn (fun s ↦ F s (x s)) (Set.Icc t₀ T))
    (ht₀a : t₀ ≤ a) (hab : a ≤ b) (hb : b ∈ IcoTop t₀ T_x) (hnil : impulsesIn σ a b = []) :
    x b = x a + ∫ s in a..b, F s (x s) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hdisj_ioc : Disjoint (Set.Ioc a b) σ := by
      rw [Set.disjoint_left]
      intro r hr hrσ
      have hmem : r ∈ impulsesIn σ a b := hσ.mem_impulsesIn_iff.mpr ⟨hrσ, hr.1, hr.2⟩
      rw [hnil] at hmem; cases hmem
    have hb_notMem : b ∉ σ := fun hbσ ↦ Set.disjoint_left.mp hdisj_ioc ⟨hlt, le_rfl⟩ hbσ
    obtain ⟨u₁, hbu₁, hdisj_right⟩ := hσ.exists_Ioo_disjoint_right b
    obtain ⟨u₂, hbu₂, hu₂_ico⟩ := exists_gt_mem_icoTop hb
    let u := min u₁ u₂
    have hbu : b < u := lt_min hbu₁ hbu₂
    have hsub_ico : Set.Ico a u ⊆ IcoTop t₀ T_x := fun s hs ↦
      ⟨ht₀a.trans hs.1,
        (WithTop.coe_lt_coe.mpr (hs.2.trans_le (min_le_right u₁ u₂))).trans hu₂_ico.2⟩
    have hdisj_ioo : Disjoint (Set.Ioo a u) σ := by
      rw [Set.disjoint_left]
      intro r hr hrσ
      rcases lt_trichotomy r b with hrb | rfl | hbr
      · exact Set.disjoint_left.mp hdisj_ioc ⟨hr.1, hrb.le⟩ hrσ
      · exact hb_notMem hrσ
      · exact Set.disjoint_left.mp hdisj_right ⟨hbr, hr.2.trans_le (min_le_left u₁ u₂)⟩ hrσ
    have hac : AbsolutelyContinuousOnInterval x a b :=
      hx.2.2.2.2.1 a u hsub_ico hdisj_ioo b ⟨hlt.le, hbu⟩
    have hderiv : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc a b),
        HasDerivAt x (F s (x s)) s := by
      rw [ae_iff]
      let N : Set ℝ := {s | ¬ HasDerivAt x (F s (x s)) s}
      have hN_null : MeasureTheory.volume.restrict (IcoTop t₀ T_x \ σ) N = 0 :=
        ae_iff.mp hx.2.2.2.2.2.2.1
      have hsub_N : N ∩ Set.Icc a b ⊆ (N ∩ (IcoTop t₀ T_x \ σ)) ∪ σ := by
        intro s ⟨hsN, hs_icc⟩
        by_cases hsσ : s ∈ σ
        · exact Or.inr hsσ
        · exact Or.inl ⟨hsN, ⟨Icc_subset_icoTop hb.2 (Set.Icc_subset_Icc_left ht₀a hs_icc), hsσ⟩⟩
      have hmeas_diff : MeasurableSet (IcoTop t₀ T_x \ σ) :=
        (measurableSet_icoTop t₀ T_x).diff hσ.isClosed.measurableSet
      rw [Measure.restrict_apply' measurableSet_Icc]
      exact nonpos_iff_eq_zero.mp <| calc
        MeasureTheory.volume (N ∩ Set.Icc a b)
          ≤ MeasureTheory.volume ((N ∩ (IcoTop t₀ T_x \ σ)) ∪ σ) := measure_mono hsub_N
        _ ≤ MeasureTheory.volume (N ∩ (IcoTop t₀ T_x \ σ)) + MeasureTheory.volume σ :=
            measure_union_le _ _
        _ = MeasureTheory.volume.restrict (IcoTop t₀ T_x \ σ) N + MeasureTheory.volume σ := by
            rw [Measure.restrict_apply' hmeas_diff]
        _ ≤ 0 := by rw [hN_null, hσ.volume_eq_zero, add_zero]
    have hint_ab : MeasureTheory.IntegrableOn (fun s ↦ F s (x s)) (Set.Icc a b) :=
      (hint b hb).mono_set (Set.Icc_subset_Icc_left ht₀a)
    exact (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab hint_ab).mp ⟨hac, hderiv⟩ b (right_mem_Icc.mpr hab)

private lemma leftLim_eq_add_intervalIntegral_of_disjoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {σ : Set ℝ} {F G : ℝ → E → E} {t₀ a t : ℝ}
    {T_x : WithTop ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsImpulsiveSolOn σ F G t₀ T_x x₀ x) (hσ : IsImpulseSet σ)
    (hint : ∀ T ∈ IcoTop t₀ T_x,
      MeasureTheory.IntegrableOn (fun s ↦ F s (x s)) (Set.Icc t₀ T))
    (ht₀a : t₀ ≤ a) (hat : a < t) (ht : t ∈ IcoTop t₀ T_x)
    (hdisj : Disjoint (Set.Ioo a t) σ) :
    Function.leftLim x t = x a + ∫ s in a..t, F s (x s) := by
  have heq_ioo : ∀ u ∈ Set.Ioo a t, x u = x a + ∫ s in a..u, F s (x s) := by
    intro u hu
    have hu_ico : u ∈ IcoTop t₀ T_x :=
      ⟨ht₀a.trans hu.1.le, (WithTop.coe_lt_coe.mpr hu.2).trans ht.2⟩
    have hdisj' : Disjoint (Set.Ioc a u) σ :=
      hdisj.mono_left fun _ hs ↦ by
        simp only [Set.mem_Ioc, Set.mem_Ioo] at hs ⊢
        exact ⟨hs.1, hs.2.trans_lt hu.2⟩
    have hlen0 := hσ.length_impulsesIn a u
    rw [jumpCount_eq_zero_of_disjoint hdisj'] at hlen0
    exact eq_add_intervalIntegral_of_impulsesIn_nil hx hσ hint ht₀a hu.1.le hu_ico
      (List.eq_nil_of_length_eq_zero hlen0)
  have ht_left : Filter.Tendsto x (𝓝[<] t) (𝓝 (Function.leftLim x t)) :=
    tendsto_leftLim_of_tendsto (hx.2.2.2.2.2.1 t ht (ht₀a.trans_lt hat))
  have hcont_int : ContinuousOn (fun u ↦ x a + ∫ s in a..u, F s (x s)) (Set.Icc a t) := by
    rw [← Set.uIcc_of_le hat.le]
    have hint_at : IntervalIntegrable (fun s ↦ F s (x s)) MeasureTheory.volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hat.le).mpr
        ((hint t ht).mono_set (Set.Icc_subset_Icc_left ht₀a))
    exact continuousOn_const.add
      (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral'
        hint_at left_mem_uIcc).continuousOn
  have ht_int : Filter.Tendsto (fun u ↦ x a + ∫ s in a..u, F s (x s))
      (𝓝[<] t) (𝓝 (x a + ∫ s in a..t, F s (x s))) := by
    have hmem_nhds : Set.Icc a t ∈ 𝓝[<] t :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT hat) Set.Ioo_subset_Icc_self
    exact (hcont_int t (right_mem_Icc.mpr hat.le)).tendsto.mono_left
      (nhdsWithin_le_of_mem hmem_nhds)
  have hEq : Filter.EventuallyEq (𝓝[<] t) x
      (fun u ↦ x a + ∫ s in a..u, F s (x s)) :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hat) heq_ioo
  exact tendsto_nhds_unique ht_left (ht_int.congr' hEq.symm)

private lemma piecewise_integral_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {σ : Set ℝ} {F G : ℝ → E → E} {t₀ : ℝ}
    {T_x : WithTop ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsImpulsiveSolOn σ F G t₀ T_x x₀ x) (hσ : IsImpulseSet σ)
    (hint : ∀ T ∈ IcoTop t₀ T_x,
      MeasureTheory.IntegrableOn (fun s ↦ F s (x s)) (Set.Icc t₀ T)) :
    ∀ (n : ℕ) (a b : ℝ), t₀ ≤ a → a ≤ b → b ∈ IcoTop t₀ T_x →
      (impulsesIn σ a b).length = n →
      x b = x a + (∫ s in a..b, F s (x s)) +
        ((impulsesIn σ a b).map
          (fun τ ↦ G τ (Function.leftLim x τ) - Function.leftLim x τ)).sum := by
  intro n
  induction n with
  | zero =>
    intro a b ht₀a hab hb hlen
    have hnil : impulsesIn σ a b = [] := List.eq_nil_of_length_eq_zero hlen
    rw [hnil, List.map_nil, List.sum_nil, add_zero]
    exact eq_add_intervalIntegral_of_impulsesIn_nil hx hσ hint ht₀a hab hb hnil
  | succ n ih =>
    intro a b ht₀a _ hb hlen
    cases hlist : impulsesIn σ a b with
    | nil =>
      rw [hlist, List.length_nil] at hlen; omega
    | cons τ rest =>
      rw [hlist, List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hτ_mem : τ ∈ impulsesIn σ a b := by rw [hlist]; exact List.mem_cons_self
      obtain ⟨hτσ, haτ, hτb⟩ := hσ.mem_impulsesIn_iff.mp hτ_mem
      have hτ_ico : τ ∈ IcoTop t₀ T_x :=
        ⟨ht₀a.trans haτ.le, (WithTop.coe_le_coe.mpr hτb).trans_lt hb.2⟩
      have hchain : List.IsChain (· < ·) (τ :: rest) := by
        rw [← hlist]; exact hσ.impulsesIn_chain_lt a b
      have hrest_gt : ∀ r ∈ rest, τ < r := by
        intro r hr
        rw [List.isChain_iff_pairwise] at hchain
        exact (List.pairwise_cons.mp hchain).1 r hr
      have hdisj_aτ : Disjoint (Set.Ioo a τ) σ := by
        rw [Set.disjoint_left]
        intro r hr hrσ
        have hr_in : r ∈ τ :: rest := by
          rw [← hlist]; exact hσ.mem_impulsesIn_iff.mpr ⟨hrσ, hr.1, hr.2.le.trans hτb⟩
        rcases List.mem_cons.mp hr_in with rfl | hr_rest
        · exact lt_irrefl r hr.2
        · exact (hrest_gt r hr_rest).not_gt hr.2
      have hrest_eq : impulsesIn σ τ b = rest := by
        have hs1 : (impulsesIn σ τ b).SortedLT := by
          rw [impulsesIn_eq_sort (hσ.finite_inter_Ioc τ b)]
          exact (hσ.finite_inter_Ioc τ b).toFinset.sortedLT_sort
        have hs2 : rest.SortedLT := by
          rw [List.sortedLT_iff_pairwise]
          rw [List.isChain_iff_pairwise] at hchain
          exact (List.pairwise_cons.mp hchain).2
        refine hs1.eq_of_mem_iff hs2 fun r ↦ ?_
        rw [hσ.mem_impulsesIn_iff]
        constructor
        · rintro ⟨hrσ, hτr, hrb⟩
          have hr_in : r ∈ τ :: rest := by
            rw [← hlist]; exact hσ.mem_impulsesIn_iff.mpr ⟨hrσ, haτ.trans hτr, hrb⟩
          rcases List.mem_cons.mp hr_in with rfl | hr_rest
          · exact absurd rfl hτr.ne
          · exact hr_rest
        · intro hr_rest
          have hr_in : r ∈ τ :: rest := List.mem_cons_of_mem τ hr_rest
          rw [← hlist] at hr_in
          obtain ⟨hrσ, _, hrb⟩ := hσ.mem_impulsesIn_iff.mp hr_in
          exact ⟨hrσ, hrest_gt r hr_rest, hrb⟩
      have hleft_τ : Function.leftLim x τ = x a + ∫ s in a..τ, F s (x s) :=
        leftLim_eq_add_intervalIntegral_of_disjoint hx hσ hint ht₀a haτ hτ_ico hdisj_aτ
      have hx_τ : x τ = G τ (Function.leftLim x τ) :=
        hx.2.2.2.2.2.2.2 τ hτ_ico (ht₀a.trans_lt haτ) hτσ
      have hih := ih τ b (ht₀a.trans haτ.le) hτb hb (by rw [hrest_eq]; exact hlen)
      have hint_aτ : IntervalIntegrable (fun s ↦ F s (x s)) MeasureTheory.volume a τ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le haτ.le).mpr
          ((hint τ hτ_ico).mono_set (Set.Icc_subset_Icc_left ht₀a))
      have hint_τb : IntervalIntegrable (fun s ↦ F s (x s)) MeasureTheory.volume τ b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hτb).mpr
          ((hint b hb).mono_set (Set.Icc_subset_Icc_left (ht₀a.trans haτ.le)))
      rw [hih, hrest_eq, hx_τ, List.map_cons, List.sum_cons,
        ← intervalIntegral.integral_add_adjacent_intervals hint_aτ hint_τb, hleft_τ]
      abel

/-- **Piecewise Bochner integral and jump-sum characterization of impulsive solutions.**
Under `hσ : IsImpulseSet σ` and local integrability `hint` of `s ↦ F s (x s)` on `[t₀, T]` for all
`T ∈ IcoTop t₀ T_x`, `x` is an impulsive solution on `[t₀, T_x)` iff `0 ≤ t₀ < T_x` and for every
`t ∈ IcoTop t₀ T_x`,
`x t = x₀ + ∫ s in t₀..t, F s (x s)`
`+ ∑_{τ ∈ σ ∩ (t₀, t]} (G τ (Function.leftLim x τ) - Function.leftLim x τ)`. -/
theorem isImpulsiveSolOn_iff_piecewise_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {σ : Set ℝ} {F G : ℝ → E → E}
    {t₀ : ℝ} {T_x : WithTop ℝ} {x₀ : E} {x : ℝ → E}
    (hσ : IsImpulseSet σ)
    (hint : ∀ T ∈ IcoTop t₀ T_x,
      MeasureTheory.IntegrableOn (fun s ↦ F s (x s)) (Set.Icc t₀ T)) :
    IsImpulsiveSolOn σ F G t₀ T_x x₀ x ↔
      0 ≤ t₀ ∧ (t₀ : WithTop ℝ) < T_x ∧
        ∀ t ∈ IcoTop t₀ T_x,
          x t = x₀ + (∫ s in t₀..t, F s (x s)) +
            ((impulsesIn σ t₀ t).map
              (fun τ ↦ G τ (Function.leftLim x τ) - Function.leftLim x τ)).sum := by
  constructor
  · intro hx
    refine ⟨hx.1, hx.2.1, fun t ht ↦ ?_⟩
    have haux := piecewise_integral_aux hx hσ hint (impulsesIn σ t₀ t).length t₀ t
      le_rfl ht.1 ht rfl
    rwa [hx.2.2.1] at haux
  · rintro ⟨ht₀, hT, heq⟩
    let g : ℝ → E := fun τ ↦ G τ (Function.leftLim x τ) - Function.leftLim x τ
    let J : ℝ → E := fun t ↦ ((impulsesIn σ t₀ t).map g).sum
    have heq' : ∀ t ∈ IcoTop t₀ T_x, x t = x₀ + (∫ s in t₀..t, F s (x s)) + J t := heq
    have hJ_const : ∀ {a b : ℝ}, t₀ ≤ a → a ≤ b → Disjoint (Set.Ioc a b) σ → J b = J a := by
      intro a b ht₀a hab hdisj
      have hlen0 := hσ.length_impulsesIn a b
      rw [jumpCount_eq_zero_of_disjoint hdisj] at hlen0
      simp only [J, hσ.impulsesIn_append ht₀a hab, List.eq_nil_of_length_eq_zero hlen0,
        List.append_nil]
    have hx₀ : x t₀ = x₀ := by
      have h0 := heq t₀ (left_mem_icoTop.mpr hT)
      simpa only [intervalIntegral.integral_same, add_zero, impulsesIn_eq_nil_of_le σ le_rfl,
        List.map_nil, List.sum_nil] using h0
    have hcont_prim : ∀ {b : ℝ}, b ∈ IcoTop t₀ T_x → ∀ c : E,
        ContinuousOn (fun u ↦ c + ∫ s in t₀..u, F s (x s)) (Set.Icc t₀ b) := by
      intro b hb c
      rw [← Set.uIcc_of_le hb.1]
      have hint_tb : IntervalIntegrable (fun s ↦ F s (x s)) MeasureTheory.volume t₀ b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hb.1).mpr (hint b hb)
      exact continuousOn_const.add
        (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral'
          hint_tb left_mem_uIcc).continuousOn
    have heq_on : ∀ {a : ℝ} {S : Set ℝ}, t₀ ≤ a → S ⊆ IcoTop t₀ T_x →
        (∀ u ∈ S, a ≤ u ∧ Disjoint (Set.Ioc a u) σ) →
        Set.EqOn x (fun u ↦ (x₀ + J a) + ∫ s in t₀..u, F s (x s)) S := by
      intro a S ht₀a hS_ico hS u hu
      rw [heq' u (hS_ico hu), hJ_const ht₀a (hS u hu).1 (hS u hu).2]
      abel_nf
    have hright : ∀ t ∈ IcoTop t₀ T_x, ContinuousWithinAt x (Set.Ici t) t := by
      intro t ht
      obtain ⟨b₁, htb₁, hdisj⟩ := hσ.exists_Ioo_disjoint_right t
      obtain ⟨b₂, htb₂, hb₂_ico⟩ := exists_gt_mem_icoTop ht
      let b := min b₁ b₂
      have htb : t < b := lt_min htb₁ htb₂
      have hb_ico : b ∈ IcoTop t₀ T_x :=
        ⟨ht.1.trans htb.le, (WithTop.coe_le_coe.mpr (min_le_right b₁ b₂)).trans_lt hb₂_ico.2⟩
      have heq_ico : Set.EqOn x (fun u ↦ (x₀ + J t) + ∫ s in t₀..u, F s (x s)) (Set.Ico t b) := by
        refine heq_on ht.1 (fun u hu ↦ ?_) fun u hu ↦ ?_
        · simp only [Set.mem_Ico] at hu
          exact ⟨ht.1.trans hu.1,
            (WithTop.coe_lt_coe.mpr (hu.2.trans_le (min_le_right b₁ b₂))).trans hb₂_ico.2⟩
        · simp only [Set.mem_Ico] at hu
          exact ⟨hu.1, Set.disjoint_left.mpr fun r hr hrσ ↦ by
            simp only [Set.mem_Ioc] at hr
            exact Set.disjoint_left.mp hdisj
              ⟨hr.1, hr.2.trans_lt (hu.2.trans_le (min_le_left b₁ b₂))⟩ hrσ⟩
      have hnhds_ico : Set.Ico t b ∈ nhdsWithin t (Set.Ici t) := by
        refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici t)
          (Ioo_mem_nhds (sub_one_lt t) htb)) fun s hs ↦ ?_
        simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioo] at hs
        exact ⟨hs.1, hs.2.2⟩
      have hnhds_icc : Set.Icc t₀ b ∈ nhdsWithin t (Set.Ici t) :=
        Filter.mem_of_superset hnhds_ico fun s hs ↦ ⟨ht.1.trans hs.1, hs.2.le⟩
      have ht_int : ContinuousWithinAt (fun u ↦ (x₀ + J t) + ∫ s in t₀..u, F s (x s))
          (Set.Ici t) t :=
        (hcont_prim hb_ico (x₀ + J t) t ⟨ht.1, htb.le⟩).mono_of_mem_nhdsWithin hnhds_icc
      exact ht_int.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnhds_ico heq_ico)
        (heq_ico ⟨le_rfl, htb⟩)
    have hac : ∀ a b : ℝ, Set.Ico a b ⊆ IcoTop t₀ T_x → Disjoint (Set.Ioo a b) σ →
        ∀ c ∈ Set.Ico a b, AbsolutelyContinuousOnInterval x a c := by
      intro a b hab hdisj c hc
      simp only [Set.mem_Ico] at hc
      have ha_ico : a ∈ IcoTop t₀ T_x := hab ⟨le_rfl, hc.1.trans_lt hc.2⟩
      have hc_ico : c ∈ IcoTop t₀ T_x := hab hc
      have heq_icc : Set.EqOn x (fun u ↦ (x₀ + J a) + ∫ s in t₀..u, F s (x s)) (Set.Icc a c) := by
        refine heq_on ha_ico.1 ((Set.Icc_subset_Ico_right hc.2).trans hab) fun u hu ↦ ?_
        simp only [Set.mem_Icc] at hu
        exact ⟨hu.1, Set.disjoint_left.mpr fun r hr hrσ ↦ by
          simp only [Set.mem_Ioc] at hr
          exact Set.disjoint_left.mp hdisj ⟨hr.1, hr.2.trans_lt (hu.2.trans_lt hc.2)⟩ hrσ⟩
      have hint_tc : IntervalIntegrable (fun s ↦ F s (x s)) MeasureTheory.volume t₀ c :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hc_ico.1).mpr (hint c hc_ico)
      have hac_prim : AbsolutelyContinuousOnInterval
          (fun u ↦ (x₀ + J a) + ∫ s in t₀..u, F s (x s)) t₀ c :=
        ((LipschitzWith.const (x₀ + J a)).lipschitzOnWith.absolutelyContinuousOnInterval).add
          (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral'
            hint_tc left_mem_uIcc)
      have hac_sub : AbsolutelyContinuousOnInterval
          (fun u ↦ (x₀ + J a) + ∫ s in t₀..u, F s (x s)) a c :=
        AbsolutelyContinuousOnInterval.mono hac_prim (Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le hc_ico.1]; exact ⟨ha_ico.1, hc.1⟩)
          (by rw [Set.uIcc_of_le hc_ico.1]; exact right_mem_Icc.mpr hc_ico.1))
      exact hac_sub.congr (fun u hu ↦ (heq_icc (Set.uIcc_of_le hc.1 ▸ hu)).symm)
    have hleft_formula : ∀ {a t : ℝ}, t₀ ≤ a → a < t → t ∈ IcoTop t₀ T_x →
        Disjoint (Set.Ioo a t) σ → Filter.Tendsto x (𝓝[<] t)
          (𝓝 ((x₀ + J a) + ∫ s in t₀..t, F s (x s))) := by
      intro a t ht₀a hat ht hdisj
      have heq_ioo : Set.EqOn x (fun u ↦ (x₀ + J a) + ∫ s in t₀..u, F s (x s)) (Set.Ioo a t) := by
        refine heq_on ht₀a (fun u hu ↦ ?_) fun u hu ↦ ?_
        · simp only [Set.mem_Ioo] at hu
          exact ⟨ht₀a.trans hu.1.le, (WithTop.coe_lt_coe.mpr hu.2).trans ht.2⟩
        · simp only [Set.mem_Ioo] at hu
          exact ⟨hu.1.le, Set.disjoint_left.mpr fun r hr hrσ ↦ by
            simp only [Set.mem_Ioc] at hr
            exact Set.disjoint_left.mp hdisj ⟨hr.1, hr.2.trans_lt hu.2⟩ hrσ⟩
      have hnhds_icc : Set.Icc t₀ t ∈ 𝓝[<] t :=
        Filter.mem_of_superset (Ioo_mem_nhdsLT (a := a) hat) fun s hs ↦
          ⟨ht₀a.trans hs.1.le, hs.2.le⟩
      have ht_int : Filter.Tendsto (fun u ↦ (x₀ + J a) + ∫ s in t₀..u, F s (x s))
          (𝓝[<] t) (𝓝 ((x₀ + J a) + ∫ s in t₀..t, F s (x s))) :=
        (hcont_prim ht (x₀ + J a) t (right_mem_Icc.mpr ht.1)).tendsto.mono_left
          (nhdsWithin_le_of_mem hnhds_icc)
      exact ht_int.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT (a := a) hat) heq_ioo).symm
    have hex_left : ∀ {t : ℝ}, t₀ < t →
        ∃ a', t₀ ≤ a' ∧ a' < t ∧ Disjoint (Set.Ioo a' t) σ := by
      intro t hlt
      obtain ⟨a, hat, hdisj⟩ := hσ.exists_Ioo_disjoint_left t
      exact ⟨max t₀ a, le_max_left t₀ a, max_lt hlt hat,
        hdisj.mono_left fun _ hs ↦ by
          simp only [Set.mem_Ioo] at hs ⊢
          exact ⟨(le_max_right t₀ a).trans_lt hs.1, hs.2⟩⟩
    have hleft : ∀ t ∈ IcoTop t₀ T_x, t₀ < t →
        ∃ l : E, Filter.Tendsto x (𝓝[<] t) (𝓝 l) := by
      intro t ht hlt
      obtain ⟨a', ht₀a', ha't, hdisj'⟩ := hex_left hlt
      exact ⟨(x₀ + J a') + ∫ s in t₀..t, F s (x s), hleft_formula ht₀a' ha't ht hdisj'⟩
    have hjump : ∀ t ∈ IcoTop t₀ T_x, t₀ < t → t ∈ σ →
        x t = G t (Function.leftLim x t) := by
      intro t ht hlt htσ
      obtain ⟨a', ht₀a', ha't, hdisj'⟩ := hex_left hlt
      have hll : Function.leftLim x t = (x₀ + J a') + ∫ s in t₀..t, F s (x s) :=
        leftLim_eq_of_tendsto (hleft_formula ht₀a' ha't ht hdisj')
      have himp_a't : impulsesIn σ a' t = [t] := by
        refine (hσ.sortedLT_impulsesIn a' t).eq_of_mem_iff
          (by simp [List.sortedLT_iff_pairwise]) fun r ↦ ?_
        rw [hσ.mem_impulsesIn_iff, List.mem_singleton]
        refine ⟨fun ⟨hrσ, ha'r, hrt⟩ ↦ ?_, ?_⟩
        · rcases eq_or_lt_of_le hrt with rfl | hlt_r
          · rfl
          · exact absurd hrσ (Set.disjoint_left.mp hdisj' ⟨ha'r, hlt_r⟩)
        · rintro rfl; exact ⟨htσ, ha't, le_rfl⟩
      have hJt : J t = J a' + g t := by
        simp only [J, hσ.impulsesIn_append ht₀a' ha't.le, himp_a't, List.map_append,
          List.map_singleton, List.sum_append, List.sum_singleton]
      rw [heq' t ht, hJt]
      dsimp only [g]
      rw [hll]
      abel
    have hderiv : ∀ᵐ t ∂MeasureTheory.volume.restrict (IcoTop t₀ T_x \ σ),
        HasDerivAt x (F t (x t)) t := by
      let S : Set ℝ := IcoTop t₀ T_x \ σ
      let Qset : Set (ℚ × ℚ) := {q | (q.1 : ℝ) < (q.2 : ℝ) ∧ Set.Icc (q.1 : ℝ) (q.2 : ℝ) ⊆ S}
      have hQ_ae : ∀ q ∈ Qset,
          ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc (q.1 : ℝ) (q.2 : ℝ)),
            HasDerivAt x (F t (x t)) t := by
        intro q hq
        have hq_lt : (q.1 : ℝ) < (q.2 : ℝ) := hq.1
        have hq2_ico : (q.2 : ℝ) ∈ IcoTop t₀ T_x := (hq.2 (right_mem_Icc.mpr hq_lt.le)).1
        have hq1_ge : t₀ ≤ (q.1 : ℝ) := (hq.2 (left_mem_Icc.mpr hq_lt.le)).1.1
        have heq_q : Set.EqOn x
            (fun u ↦ (x₀ + J (q.1 : ℝ)) + ∫ s in t₀..u, F s (x s))
            (Set.Icc (q.1 : ℝ) (q.2 : ℝ)) := by
          refine heq_on hq1_ge (hq.2.trans Set.sdiff_subset) fun u hu ↦ ?_
          simp only [Set.mem_Icc] at hu
          exact ⟨hu.1, Set.disjoint_left.mpr fun r hr hrσ ↦
            (hq.2 ⟨hr.1.le, hr.2.trans hu.2⟩).2 hrσ⟩
        have hint_t₀q : IntervalIntegrable (fun s ↦ F s (x s)) MeasureTheory.volume t₀ (q.2 : ℝ) :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hq2_ico.1).mpr (hint (q.2 : ℝ) hq2_ico)
        have hderiv_prim : ∀ᵐ t ∂MeasureTheory.volume.restrict
            (Set.Icc (q.1 : ℝ) (q.2 : ℝ)),
            HasDerivAt (fun u ↦ (x₀ + J (q.1 : ℝ)) + ∫ s in t₀..u, F s (x s))
              (F t (x t)) t := by
          rw [ae_restrict_iff' measurableSet_Icc]
          filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hint_t₀q] with t ht ht_icc
          have ht_uicc : t ∈ Set.uIcc t₀ (q.2 : ℝ) := by
            rw [Set.uIcc_of_le hq2_ico.1]; exact Set.Icc_subset_Icc_left hq1_ge ht_icc
          exact (ht ht_uicc t₀ left_mem_uIcc).const_add (x₀ + J (q.1 : ℝ))
        have hioo_ae : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (q.1 : ℝ) (q.2 : ℝ)),
            HasDerivAt x (F t (x t)) t := by
          rw [ae_restrict_iff' measurableSet_Ioo]
          filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv_prim] with t ht ht_ioo
          have hEq_nhds : Filter.EventuallyEq (nhds t) x
              (fun u ↦ (x₀ + J (q.1 : ℝ)) + ∫ s in t₀..u, F s (x s)) :=
            Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht_ioo.1 ht_ioo.2)
              fun s hs ↦ heq_q (Set.Ioo_subset_Icc_self hs)
          exact (ht (Set.Ioo_subset_Icc_self ht_ioo)).congr_of_eventuallyEq hEq_nhds
        rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
        exact hioo_ae
      have hU_ae : ∀ᵐ t ∂MeasureTheory.volume.restrict
          (⋃ q ∈ Qset, Set.Icc (q.1 : ℝ) (q.2 : ℝ)), HasDerivAt x (F t (x t)) t :=
        (ae_restrict_biUnion_iff (fun q : ℚ × ℚ ↦ Set.Icc (q.1 : ℝ) (q.2 : ℝ))
          (Set.to_countable Qset) _).mpr hQ_ae
      have hS_sub : S ⊆ {t₀} ∪ ⋃ q ∈ Qset, Set.Icc (q.1 : ℝ) (q.2 : ℝ) := by
        intro t ⟨ht_ico, htσ⟩
        rcases eq_or_lt_of_le ht_ico.1 with rfl | ht₀t
        · exact Or.inl rfl
        · refine Or.inr ?_
          obtain ⟨a, hat, hdisj_l⟩ := hσ.exists_Ioo_disjoint_left t
          obtain ⟨b, htb, hdisj_r⟩ := hσ.exists_Ioo_disjoint_right t
          obtain ⟨u, htu, hu_ico⟩ := exists_gt_mem_icoTop ht_ico
          obtain ⟨q₁, hq₁a, hq₁t⟩ := exists_rat_btwn (max_lt ht₀t hat)
          obtain ⟨q₂, htq₂, hq₂b⟩ := exists_rat_btwn (lt_min htb htu)
          refine Set.mem_iUnion₂.mpr ⟨(q₁, q₂), ⟨hq₁t.trans htq₂, fun s hs ↦ ?_⟩,
            hq₁t.le, htq₂.le⟩
          simp only [Set.mem_Icc] at hs
          refine ⟨⟨(le_max_left t₀ a).trans (hq₁a.le.trans hs.1),
            (WithTop.coe_lt_coe.mpr
              (lt_of_le_of_lt hs.2 (hq₂b.trans_le (min_le_right b u)))).trans hu_ico.2⟩,
            fun hsσ ↦ ?_⟩
          rcases lt_trichotomy s t with hst | rfl | hts
          · exact Set.disjoint_left.mp hdisj_l
              ⟨(le_max_right t₀ a).trans_lt (hq₁a.trans_le hs.1), hst⟩ hsσ
          · exact htσ hsσ
          · exact Set.disjoint_left.mp hdisj_r
              ⟨hts, lt_of_le_of_lt hs.2 (hq₂b.trans_le (min_le_left b u))⟩ hsσ
      have hsing_ae : ∀ᵐ t ∂MeasureTheory.volume.restrict ({t₀} : Set ℝ),
          HasDerivAt x (F t (x t)) t := by
        rw [ae_iff, Measure.restrict_apply' (measurableSet_singleton t₀)]
        exact measure_mono_null Set.inter_subset_right (measure_singleton t₀)
      exact ae_restrict_of_ae_restrict_of_subset hS_sub
        ((ae_restrict_union_iff {t₀} (⋃ q ∈ Qset, Set.Icc (q.1 : ℝ) (q.2 : ℝ)) _).mpr
          ⟨hsing_ae, hU_ae⟩)
    exact ⟨ht₀, hT, hx₀, hright, hac, hleft, hderiv, hjump⟩

/-! ### Concrete witnesses on `ℝ` -/

/-- The positive integers $\{1, 2, 3, \dots\} \subset \mathbb{R}$ form an impulse-time set. -/
theorem isImpulseSet_nat_succ :
    IsImpulseSet (Set.range (fun n : ℕ ↦ (n + 1 : ℝ))) := by
  have heq : Set.range (fun n : ℕ ↦ (n + 1 : ℝ)) =
      {t : ℝ | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) ≤ ⊤ ∧ (k : ℝ) = t} := by
    ext t; simp only [Set.mem_range, Set.mem_ofPred_eq, le_top, true_and]
    refine ⟨fun ⟨n, h⟩ ↦ ⟨n + 1, Nat.succ_pos n, by push_cast; exact h⟩, fun ⟨k, hk1, h⟩ ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk1)
    exact ⟨n, by push_cast at h; exact h⟩
  rw [heq]
  exact isImpulseSet_of_seqRep
    ⟨fun k hk1 _ ↦ Nat.cast_pos.mpr hk1, fun j k _ hjk _ ↦ Nat.cast_lt.mpr hjk,
      fun _ ↦ tendsto_natCast_atTop_atTop⟩

/-- Equilibrium zero witness for `IsImpulsiveSolOn` on `[0, ∞)` for any impulse set `σ`. -/
private theorem isImpulsiveSolOn_zero_witness (σ : Set ℝ) :
    IsImpulsiveSolOn σ (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) 0 ⊤ 0 (fun _ ↦ 0) := by
  refine ⟨le_rfl, WithTop.coe_lt_top 0, rfl, fun _ _ ↦ continuousWithinAt_const,
    fun _ _ _ _ _ _ ↦ (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval,
    fun _ _ _ ↦ ⟨0, tendsto_const_nhds⟩,
    ae_restrict_of_ae (Filter.Eventually.of_forall fun t ↦ hasDerivAt_const t (0 : ℝ)),
    fun _ _ _ _ ↦ ?_⟩
  rw [leftLim_eq_of_tendsto (tendsto_const_nhds (x := (0 : ℝ)))]

private lemma floor_lt_of_notMem_nat_succ {t : ℝ} (ht_pos : 0 < t)
    (htσ : t ∉ Set.range (fun n : ℕ ↦ (n + 1 : ℝ))) : (⌊t⌋ : ℝ) < t := by
  refine (Int.floor_le t).lt_of_ne ?_
  intro heq
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.mpr ht_pos.le)
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [hn] at heq; norm_cast at heq; exact ht_pos.ne heq
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    exact htσ ⟨m, by rw [← heq, hn]; push_cast; rfl⟩

/-- Nontrivial impulsive witness on `[0, ∞)`: the fractional-part sawtooth `x(t) = Int.fract t`
solves $\dot{x} = 1$ between unit-spaced impulses $\sigma = \{1, 2, 3, \dots\}$ with reset
$x(t) = x(t^-) - 1$ at every impulse time. -/
private theorem isImpulsiveSolOn_impulsive_witness :
    IsImpulsiveSolOn (Set.range (fun n : ℕ ↦ (n + 1 : ℝ)))
      (fun _ _ ↦ (1 : ℝ)) (fun _ z ↦ z - 1) 0 ⊤ 0 Int.fract := by
  let σ : Set ℝ := Set.range (fun n : ℕ ↦ (n + 1 : ℝ))
  have hσ : IsImpulseSet σ := isImpulseSet_nat_succ
  refine ⟨le_rfl, WithTop.coe_lt_top 0, Int.fract_zero, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    have hnhds : Set.Ico (⌊t⌋ : ℝ) ((⌊t⌋ : ℝ) + 1) ∈ nhdsWithin t (Set.Ici t) := by
      refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici t)
        (Ioo_mem_nhds (sub_one_lt t) (Int.lt_floor_add_one t))) fun s hs ↦ ?_
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioo] at hs
      exact ⟨(Int.floor_le t).trans hs.1, hs.2.2⟩
    exact (continuousOn_fract ⌊t⌋ t ⟨Int.floor_le t, Int.lt_floor_add_one t⟩).mono_of_mem_nhdsWithin
      hnhds
  · intro a b hab hdisj c hc
    simp only [Set.mem_Ico] at hc
    have hfl1_in : (⌊a⌋ : ℝ) + 1 ∈ σ := by
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le
        (Int.floor_nonneg.mpr (hab ⟨le_rfl, hc.1.trans_lt hc.2⟩).1)
      exact ⟨n, by rw [hn]; push_cast; rfl⟩
    have hc_lt : c < (⌊a⌋ : ℝ) + 1 := by
      by_contra! hge
      exact Set.disjoint_left.mp hdisj ⟨Int.lt_floor_add_one a, hge.trans_lt hc.2⟩ hfl1_in
    have heq_ac : Set.EqOn Int.fract (fun s ↦ s - (⌊a⌋ : ℝ)) (Set.uIcc a c) := by
      rw [Set.uIcc_of_le hc.1]
      intro s hs
      have hfl_s : ⌊s⌋ = ⌊a⌋ :=
        Int.floor_eq_on_Ico ⌊a⌋ s ⟨(Int.floor_le a).trans hs.1, hs.2.trans_lt hc_lt⟩
      simp [Int.fract, hfl_s]
    have hlip : LipschitzWith 1 (fun s : ℝ ↦ s - (⌊a⌋ : ℝ)) :=
      lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by simp [Real.dist_eq]
    exact hlip.lipschitzOnWith.absolutelyContinuousOnInterval.congr heq_ac.symm
  · intro t ht hlt
    by_cases htσ : t ∈ σ
    · obtain ⟨n, rfl⟩ := htσ
      have hcast : ((n : ℝ) + 1) = ((n + 1 : ℤ) : ℝ) := by push_cast; rfl
      exact ⟨1, by simpa only [hcast] using tendsto_fract_left' (n + 1 : ℤ)⟩
    · exact ⟨Int.fract t,
        (continuousAt_fract (floor_lt_of_notMem_nat_succ hlt htσ).ne').tendsto.mono_left
          nhdsWithin_le_nhds⟩
  · have hmeas : MeasurableSet (IcoTop 0 ⊤ \ σ) :=
      (measurableSet_icoTop 0 ⊤).diff hσ.isClosed.measurableSet
    have hne0 : ∀ᵐ t ∂MeasureTheory.volume.restrict (IcoTop 0 ⊤ \ σ), t ≠ 0 := by
      rw [ae_iff, Measure.restrict_apply' hmeas]
      exact measure_mono_null (fun t ht ↦ by simpa using ht.1) (measure_singleton 0)
    filter_upwards [hne0, ae_restrict_mem hmeas] with t ht0 ⟨ht_ico, htσ⟩
    have hfl_lt := floor_lt_of_notMem_nat_succ (lt_of_le_of_ne ht_ico.1 ht0.symm) htσ
    have hEq_nhds : Filter.EventuallyEq (nhds t) Int.fract (fun s ↦ s - (⌊t⌋ : ℝ)) := by
      refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds hfl_lt (Int.lt_floor_add_one t)) fun s hs ↦ ?_
      simp [Int.fract, Int.floor_eq_on_Ico ⌊t⌋ s ⟨hs.1.le, hs.2⟩]
    exact (by simpa using (hasDerivAt_id t).sub_const (⌊t⌋ : ℝ) :
      HasDerivAt (fun s : ℝ ↦ s - (⌊t⌋ : ℝ)) 1 t).congr_of_eventuallyEq hEq_nhds
  · intro t _ _ htσ
    obtain ⟨n, rfl⟩ := htσ
    have hcast : ((n : ℝ) + 1) = ((n + 1 : ℤ) : ℝ) := by push_cast; rfl
    have hll : Function.leftLim Int.fract ((n : ℝ) + 1) = 1 :=
      leftLim_eq_of_tendsto
        (by simpa only [hcast] using tendsto_fract_left' (n + 1 : ℤ))
    dsimp only; rw [hll, sub_self]
    simpa only [hcast] using Int.fract_intCast (n + 1 : ℤ)

end ImpulsiveSolutions

end PaperLib.Dynamics
