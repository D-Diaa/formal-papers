module

public import PaperLib.Combinatorics.Domination.Broadcast.Basic
public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Nat

/-!
# Asymptotic `(t, r)` Broadcast Density on Infinite Simple Graphs

Reusable foundations for asymptotic `(t, r)` broadcast density along a sequence of finite vertex
windows `H : ℕ → Finset V`, following Drews, Harris, and Randolph (2019).

Given a finite window `H : Finset V` and a tower set `T : Set V`, the portion density is
`SimpleGraph.broadcastPortionDensity H T = |(H ∩ T)| / |H|` (in `ℝ`). Along a sequence of finite
windows `H : ℕ → Finset V`, a tower set `T` has asymptotic density `d`
(`SimpleGraph.HasBroadcastDensity H T d`) when `broadcastPortionDensity (H n) T → d` as
`n → ∞`. The optimal `(t, r)` broadcast density `SimpleGraph.optimalBroadcastDensity G H t r` is
the infimum over all `(t, r)`-broadcast dominating sets `T` of `G` admitting an asymptotic density
along `H`.

## Main declarations

- **Portion density**: `SimpleGraph.broadcastPortionDensity`,
  `SimpleGraph.broadcastPortionDensity_def`, `SimpleGraph.broadcastPortionDensity_nonneg`,
  `SimpleGraph.broadcastPortionDensity_le_one`, `SimpleGraph.broadcastPortionDensity_univ`,
  `SimpleGraph.broadcastPortionDensity_empty`, `SimpleGraph.broadcastPortionDensity_mono`.
- **Asymptotic broadcast density**: `SimpleGraph.HasBroadcastDensity`,
  `SimpleGraph.hasBroadcastDensity_def`, `SimpleGraph.hasBroadcastDensity_iff`,
  `SimpleGraph.HasBroadcastDensity.unique`, `SimpleGraph.HasBroadcastDensity.nonneg`,
  `SimpleGraph.HasBroadcastDensity.le_one`, `SimpleGraph.hasBroadcastDensity_univ`,
  `SimpleGraph.hasBroadcastDensity_empty`, `SimpleGraph.HasBroadcastDensity.le_of_subset`.
- **Optimal broadcast density**: `SimpleGraph.optimalBroadcastDensity`,
  `SimpleGraph.optimalBroadcastDensity_def`, `SimpleGraph.bddBelow_broadcastDensitySet`,
  `SimpleGraph.nonempty_broadcastDensitySet`, `SimpleGraph.optimalBroadcastDensity_nonneg`,
  `SimpleGraph.optimalBroadcastDensity_le_one`,
  `SimpleGraph.optimalBroadcastDensity_le_of_hasBroadcastDensity`,
  `SimpleGraph.optimalBroadcastDensity_mono_params`,
  `SimpleGraph.optimalBroadcastDensity_anti_graph`,
  `SimpleGraph.optimalBroadcastDensity_zero_right`.
- **Concrete infinite-graph benchmark**: on `SimpleGraph.intLatticeGraph 1` (the bi-infinite path
  `ℤ`), with symmetric windows `[-n, n]` (`intLInfBall 0 n`), the even-integer tower set is
  `(2, 1)`-broadcast dominating of asymptotic density `1 / 2`, witnessing
  `optimalBroadcastDensity (intLatticeGraph 1) (fun n ↦ intLInfBall 0 n) 2 1 ≤ 1 / 2`.
-/

public section

namespace SimpleGraph

/-! ### 1. Finite-Window Portion Density -/

section PortionDensity

variable {V : Type*}

/-- The proportion $|H \cap T| / |H| \in \mathbb{R}$ of vertices in a finite window `H : Finset V`
that belong to a tower set `T : Set V` (defaulting to `0` when `H = ∅`). -/
noncomputable def broadcastPortionDensity (H : Finset V) (T : Set V) : ℝ := by
  classical exact ((H.filter (· ∈ T)).card : ℝ) / H.card

/-- Definitional expansion of `SimpleGraph.broadcastPortionDensity`. -/
lemma broadcastPortionDensity_def (H : Finset V) (T : Set V) :
    broadcastPortionDensity H T =
      by classical exact ((H.filter (· ∈ T)).card : ℝ) / H.card := by rfl

/-- Portion density is always nonnegative. -/
lemma broadcastPortionDensity_nonneg (H : Finset V) (T : Set V) :
    0 ≤ broadcastPortionDensity H T := by
  classical
  rw [broadcastPortionDensity_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Portion density never exceeds `1`. -/
lemma broadcastPortionDensity_le_one (H : Finset V) (T : Set V) :
    broadcastPortionDensity H T ≤ 1 := by
  classical
  rw [broadcastPortionDensity_def]
  by_cases hH : H.card = 0
  · simp [hH]
  · have hpos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hH)
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_filter_le H (· ∈ T)

/-- On any nonempty finite window `H`, the full vertex set `Set.univ` has portion density `1`. -/
lemma broadcastPortionDensity_univ {H : Finset V} (hH : H.Nonempty) :
    broadcastPortionDensity H Set.univ = 1 := by
  classical
  rw [broadcastPortionDensity_def]
  have hne : (H.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hH).ne'
  simp [hne]

/-- On every finite window `H`, the empty tower set has portion density `0`. -/
@[simp]
lemma broadcastPortionDensity_empty (H : Finset V) :
    broadcastPortionDensity H ∅ = 0 := by
  classical
  simp [broadcastPortionDensity_def]

/-- Portion density is monotone in the tower set `T`. -/
lemma broadcastPortionDensity_mono (H : Finset V) {T₁ T₂ : Set V} (hT : T₁ ⊆ T₂) :
    broadcastPortionDensity H T₁ ≤ broadcastPortionDensity H T₂ := by
  classical
  rw [broadcastPortionDensity_def, broadcastPortionDensity_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : H.filter (· ∈ T₁) ⊆ H.filter (· ∈ T₂) := fun v hv ↦ by
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, hT hv.2⟩
  exact_mod_cast Finset.card_le_card hsub

end PortionDensity

/-! ### 2. Asymptotic Broadcast Density Along a Window Sequence -/

section AsymptoticDensity

variable {V : Type*}

/-- A tower set `T : Set V` has **asymptotic broadcast density** `d : ℝ` along a sequence of
finite windows `H : ℕ → Finset V` if `broadcastPortionDensity (H n) T → d` as `n → ∞`. -/
def HasBroadcastDensity (H : ℕ → Finset V) (T : Set V) (d : ℝ) : Prop :=
  Filter.Tendsto (fun n ↦ broadcastPortionDensity (H n) T) Filter.atTop (nhds d)

/-- Definitional expansion of `SimpleGraph.HasBroadcastDensity`. -/
lemma hasBroadcastDensity_def (H : ℕ → Finset V) (T : Set V) (d : ℝ) :
    HasBroadcastDensity H T d =
      Filter.Tendsto (fun n ↦ broadcastPortionDensity (H n) T) Filter.atTop (nhds d) := by rfl

/-- Logical characterization of `SimpleGraph.HasBroadcastDensity`. -/
@[grind =]
lemma hasBroadcastDensity_iff {H : ℕ → Finset V} {T : Set V} {d : ℝ} :
    HasBroadcastDensity H T d ↔
      Filter.Tendsto (fun n ↦ broadcastPortionDensity (H n) T) Filter.atTop (nhds d) := by rfl

/-- The asymptotic broadcast density of `T` along `H` is unique when it exists. -/
theorem HasBroadcastDensity.unique {H : ℕ → Finset V} {T : Set V} {d₁ d₂ : ℝ}
    (h₁ : HasBroadcastDensity H T d₁) (h₂ : HasBroadcastDensity H T d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Every asymptotic broadcast density is nonnegative. -/
theorem HasBroadcastDensity.nonneg {H : ℕ → Finset V} {T : Set V} {d : ℝ}
    (hd : HasBroadcastDensity H T d) : 0 ≤ d :=
  ge_of_tendsto' hd fun n ↦ broadcastPortionDensity_nonneg (H n) T

/-- Every asymptotic broadcast density is at most `1`. -/
theorem HasBroadcastDensity.le_one {H : ℕ → Finset V} {T : Set V} {d : ℝ}
    (hd : HasBroadcastDensity H T d) : d ≤ 1 :=
  le_of_tendsto' hd fun n ↦ broadcastPortionDensity_le_one (H n) T

/-- When `H n` is eventually nonempty, `Set.univ` has asymptotic broadcast density `1`. -/
theorem hasBroadcastDensity_univ {H : ℕ → Finset V} (hH : ∃ N : ℕ, ∀ n ≥ N, (H n).Nonempty) :
    HasBroadcastDensity H Set.univ 1 := by
  obtain ⟨N, hN⟩ := hH
  rw [hasBroadcastDensity_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  exact (broadcastPortionDensity_univ (hN n hn)).symm

/-- For every window sequence `H`, the empty set has asymptotic broadcast density `0`. -/
theorem hasBroadcastDensity_empty (H : ℕ → Finset V) : HasBroadcastDensity H ∅ 0 := by
  rw [hasBroadcastDensity_iff]
  simp only [broadcastPortionDensity_empty]
  exact tendsto_const_nhds

/-- Asymptotic broadcast density respects set inclusion. -/
theorem HasBroadcastDensity.le_of_subset {H : ℕ → Finset V} {T₁ T₂ : Set V} {d₁ d₂ : ℝ}
    (h₁ : HasBroadcastDensity H T₁ d₁) (h₂ : HasBroadcastDensity H T₂ d₂) (hT : T₁ ⊆ T₂) :
    d₁ ≤ d₂ :=
  le_of_tendsto_of_tendsto' h₁ h₂ fun n ↦ broadcastPortionDensity_mono (H n) hT

end AsymptoticDensity

/-! ### 3. Optimal `(t, r)` Broadcast Density -/

section OptimalDensity

variable {V : Type*}

/-- The **optimal `(t, r)` broadcast density** of `G` along a sequence of finite windows
`H : ℕ → Finset V`: the infimum of all real numbers `d` attained as the asymptotic broadcast
density along `H` of some `(t, r)`-broadcast dominating set `T` of `G`. -/
noncomputable def optimalBroadcastDensity (G : SimpleGraph V) (H : ℕ → Finset V) (t r : ℕ) : ℝ :=
  sInf {d : ℝ | ∃ T : Set V, G.IsBroadcastDominating t r T ∧ HasBroadcastDensity H T d}

/-- Definitional expansion of `SimpleGraph.optimalBroadcastDensity`. -/
lemma optimalBroadcastDensity_def (G : SimpleGraph V) (H : ℕ → Finset V) (t r : ℕ) :
    G.optimalBroadcastDensity H t r =
      sInf {d : ℝ | ∃ T : Set V, G.IsBroadcastDominating t r T ∧ HasBroadcastDensity H T d} := by
  rfl

/-- The set of achievable `(t, r)` broadcast densities is bounded below by `0`. -/
theorem bddBelow_broadcastDensitySet (G : SimpleGraph V) (H : ℕ → Finset V) (t r : ℕ) :
    BddBelow {d : ℝ | ∃ T : Set V, G.IsBroadcastDominating t r T ∧ HasBroadcastDensity H T d} :=
  ⟨0, fun _ ⟨_, _, hd⟩ ↦ hd.nonneg⟩

/-- Under `[G.LocallyFinite]`, `r ≤ t`, and eventual nonemptiness of `H n`, the set of achievable
`(t, r)` broadcast densities is nonempty (witnessed by `Set.univ` with density `1`). -/
theorem nonempty_broadcastDensitySet (G : SimpleGraph V) [G.LocallyFinite] {H : ℕ → Finset V}
    (hH : ∃ N : ℕ, ∀ n ≥ N, (H n).Nonempty) {t r : ℕ} (hrt : r ≤ t) :
    {d : ℝ | ∃ T : Set V, G.IsBroadcastDominating t r T ∧ HasBroadcastDensity H T d}.Nonempty :=
  ⟨1, Set.univ, G.isBroadcastDominating_univ hrt, hasBroadcastDensity_univ hH⟩

/-- The optimal `(t, r)` broadcast density is always nonnegative. -/
theorem optimalBroadcastDensity_nonneg (G : SimpleGraph V) (H : ℕ → Finset V) (t r : ℕ) :
    0 ≤ G.optimalBroadcastDensity H t r := by
  rw [optimalBroadcastDensity_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, hd⟩ ↦ hd.nonneg

/-- Under `[G.LocallyFinite]`, `r ≤ t`, and eventual nonemptiness of `H n`, the optimal
`(t, r)` broadcast density is at most `1`. -/
theorem optimalBroadcastDensity_le_one (G : SimpleGraph V) [G.LocallyFinite] {H : ℕ → Finset V}
    (hH : ∃ N : ℕ, ∀ n ≥ N, (H n).Nonempty) {t r : ℕ} (hrt : r ≤ t) :
    G.optimalBroadcastDensity H t r ≤ 1 := by
  rw [optimalBroadcastDensity_def]
  exact csInf_le (G.bddBelow_broadcastDensitySet H t r)
    ⟨Set.univ, G.isBroadcastDominating_univ hrt, hasBroadcastDensity_univ hH⟩

/-- **Upper-bound witness theorem**: any `(t, r)`-broadcast dominating set `T` with asymptotic
density `d` along `H` certifies `G.optimalBroadcastDensity H t r ≤ d`. -/
theorem optimalBroadcastDensity_le_of_hasBroadcastDensity (G : SimpleGraph V) {H : ℕ → Finset V}
    {t r : ℕ} {T : Set V} {d : ℝ} (hT : G.IsBroadcastDominating t r T)
    (hd : HasBroadcastDensity H T d) : G.optimalBroadcastDensity H t r ≤ d := by
  rw [optimalBroadcastDensity_def]
  exact csInf_le (G.bddBelow_broadcastDensitySet H t r) ⟨T, hT, hd⟩

/-- Monotonicity of `optimalBroadcastDensity` in `(t, r)`: increasing strength `t` or decreasing
reception threshold `r` cannot increase the optimal density (under `[G.LocallyFinite]`,
`r₁ ≤ t₁`, and eventual nonemptiness of `H n`). -/
theorem optimalBroadcastDensity_mono_params (G : SimpleGraph V) [G.LocallyFinite]
    {H : ℕ → Finset V} (hH : ∃ N : ℕ, ∀ n ≥ N, (H n).Nonempty)
    {t₁ t₂ r₁ r₂ : ℕ} (hrt : r₁ ≤ t₁) (ht : t₁ ≤ t₂) (hr : r₂ ≤ r₁) :
    G.optimalBroadcastDensity H t₂ r₂ ≤ G.optimalBroadcastDensity H t₁ r₁ := by
  rw [optimalBroadcastDensity_def, optimalBroadcastDensity_def]
  refine csInf_le_csInf (G.bddBelow_broadcastDensitySet H t₂ r₂)
    (G.nonempty_broadcastDensitySet hH hrt) ?_
  rintro d ⟨T, hT, hd⟩
  exact ⟨T, hT.mono_params ht hr, hd⟩

/-- Adding edges to `G` (within a locally finite supergraph `G'`) cannot increase optimal
broadcast density (when `r ≤ t` and `H n` is eventually nonempty). -/
theorem optimalBroadcastDensity_anti_graph {G G' : SimpleGraph V} [G.LocallyFinite]
    [G'.LocallyFinite] {H : ℕ → Finset V} (hH : ∃ N : ℕ, ∀ n ≥ N, (H n).Nonempty)
    {t r : ℕ} (hrt : r ≤ t) (hGG' : G ≤ G') :
    G'.optimalBroadcastDensity H t r ≤ G.optimalBroadcastDensity H t r := by
  rw [optimalBroadcastDensity_def, optimalBroadcastDensity_def]
  refine csInf_le_csInf (G'.bddBelow_broadcastDensitySet H t r)
    (G.nonempty_broadcastDensitySet hH hrt) ?_
  rintro d ⟨T, hT, hd⟩
  exact ⟨T, hT.of_le hGG', hd⟩

/-- For `r = 0`, the optimal `(t, 0)` broadcast density is `0`. -/
@[simp]
theorem optimalBroadcastDensity_zero_right (G : SimpleGraph V) (H : ℕ → Finset V) (t : ℕ) :
    G.optimalBroadcastDensity H t 0 = 0 :=
  le_antisymm
    (G.optimalBroadcastDensity_le_of_hasBroadcastDensity
      (G.isBroadcastDominating_zero_right t ∅) (hasBroadcastDensity_empty H))
    (G.optimalBroadcastDensity_nonneg H t 0)

end OptimalDensity

/-! ### 4. Concrete Infinite-Graph Benchmark on the Integer Line `ℤ` -/

section IntLineBenchmark

open Combinatorics.Grid

private lemma card_intLInfBall_one (n : ℕ) :
    (intLInfBall (0 : Fin 1 → ℤ) n).card = 2 * n + 1 := by
  rw [intLInfBall_def, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, Pi.zero_apply,
    zero_sub, zero_add, Int.card_Icc]
  omega

private lemma card_filter_even_intLInfBall_one (n : ℕ) :
    ((intLInfBall (0 : Fin 1 → ℤ) n).filter fun x : Fin 1 → ℤ ↦ x 0 % 2 = 0).card =
      2 * (n / 2) + 1 := by
  let f : ℤ → Fin 1 → ℤ := fun k _ ↦ 2 * k
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have h0 := congr_fun hab 0
    dsimp [f] at h0
    omega
  have hset : ((intLInfBall (0 : Fin 1 → ℤ) n).filter fun x : Fin 1 → ℤ ↦ x 0 % 2 = 0) =
      (Finset.Icc (-(n / 2 : ℕ) : ℤ) ((n / 2 : ℕ) : ℤ)).image f := by
    ext x
    simp only [Finset.mem_filter, mem_intLInfBall, intLInfDist_zero_left, intLInfNorm_le_iff,
      Fin.forall_fin_one, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨habs, heven⟩
      refine ⟨x 0 / 2, ?_, funext fun i ↦ by fin_cases i; dsimp [f]; omega⟩
      omega
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      refine ⟨?_, by dsimp [f]; omega⟩
      dsimp [f]
      omega
  rw [hset, Finset.card_image_of_injective _ hf_inj, Int.card_Icc]
  omega

/-- On the bi-infinite integer line `intLatticeGraph 1`, the set of even lattice points
`{x | x 0 % 2 = 0}` is `(2, 1)`-broadcast dominating. -/
theorem isBroadcastDominating_intLatticeGraph_one_even :
    (intLatticeGraph 1).IsBroadcastDominating 2 1 {x : Fin 1 → ℤ | x 0 % 2 = 0} := by
  rw [isBroadcastDominating_two_one_iff, isDominatingSet_iff]
  intro u hu
  simp only [Set.mem_ofPred_eq] at hu
  refine ⟨fun _ ↦ u 0 + 1, by simp only [Set.mem_ofPred_eq]; omega, ?_⟩
  rw [intLatticeGraph_adj]
  simp

/-- Along the symmetric intervals `[-n, n]` (`intLInfBall 0 n`), the even-integer tower set has
asymptotic broadcast density `1 / 2`. -/
theorem hasBroadcastDensity_intLatticeGraph_one_even :
    HasBroadcastDensity (fun n ↦ intLInfBall (0 : Fin 1 → ℤ) n)
      {x : Fin 1 → ℤ | x 0 % 2 = 0} (1 / 2) := by
  rw [hasBroadcastDensity_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hportion : broadcastPortionDensity (intLInfBall (0 : Fin 1 → ℤ) n)
      {x : Fin 1 → ℤ | x 0 % 2 = 0} = ((2 * (n / 2) + 1 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by
    rw [broadcastPortionDensity_def, card_intLInfBall_one]
    congr 2
    rw [← card_filter_even_intLInfBall_one n]
    congr 1
    ext x
    simp
  rw [Real.dist_eq, hportion]
  have hdiff : (((2 * (n / 2) + 1 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ)) - 1 / 2 =
      ((2 * (2 * ((n / 2 : ℕ) : ℝ) + 1) - (2 * (n : ℝ) + 1)) / (2 * (2 * (n : ℝ) + 1))) := by
    have hden_ne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hden_ne]
  rw [hdiff, abs_div]
  have hnum_le : |2 * (2 * ((n / 2 : ℕ) : ℝ) + 1) - (2 * (n : ℝ) + 1)| ≤ 1 := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hk : 2 * k / 2 = k := by omega
      rw [hk]
      have hsimp : (2 * (2 * (k : ℝ) + 1) - (2 * ((2 * k : ℕ) : ℝ) + 1)) = 1 := by
        push_cast; ring
      rw [hsimp]
      norm_num
    · have hk : (2 * k + 1) / 2 = k := by omega
      rw [hk]
      have hsimp : (2 * (2 * (k : ℝ) + 1) - (2 * ((2 * k + 1 : ℕ) : ℝ) + 1)) = -1 := by
        push_cast; ring
      rw [hsimp]
      norm_num
  have hNpos : (0 : ℝ) < 1 / ε := div_pos one_pos hε
  have hden_gt : 1 / ε < |2 * (2 * (n : ℝ) + 1)| := by
    have hpos : (0 : ℝ) < 2 * (2 * (n : ℝ) + 1) := by positivity
    rw [abs_of_pos hpos]
    have hn' : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hden_abs_pos : 0 < |2 * (2 * (n : ℝ) + 1)| := hNpos.trans hden_gt
  calc |2 * (2 * ((n / 2 : ℕ) : ℝ) + 1) - (2 * (n : ℝ) + 1)| / |2 * (2 * (n : ℝ) + 1)|
      ≤ 1 / |2 * (2 * (n : ℝ) + 1)| :=
        div_le_div_of_nonneg_right hnum_le hden_abs_pos.le
    _ < 1 / (1 / ε) :=
        one_div_lt_one_div_of_lt hNpos hden_gt
    _ = ε := one_div_one_div ε

/-- Benchmark on `ℤ` (`intLatticeGraph 1`): the optimal `(2, 1)` broadcast density along the
symmetric windows `[-n, n]` is at most `1 / 2`. -/
theorem optimalBroadcastDensity_intLatticeGraph_one_two_one_le :
    (intLatticeGraph 1).optimalBroadcastDensity (fun n ↦ intLInfBall (0 : Fin 1 → ℤ) n) 2 1 ≤
      1 / 2 :=
  (intLatticeGraph 1).optimalBroadcastDensity_le_of_hasBroadcastDensity
    isBroadcastDominating_intLatticeGraph_one_even
    hasBroadcastDensity_intLatticeGraph_one_even

end IntLineBenchmark

end SimpleGraph
