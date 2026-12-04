module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.CoverFoliation

import Mathlib.Topology.UniformSpace.Compact

/-!
# Plaque Uniqueness and Trivial Local Unstable Holonomy

This module establishes the Stage 2C local foliation and holonomy results on the universal cover:

1. **Local plaque characterization**: inside any `(1, u)` local product chart `h`, membership in
   `localUnstableSet` / `localStableSet` is equivalent to equality of `chartCoordS` / `chartCoordU`,
   and equality of `chartCoordS` is chart-independent on chart overlaps.
2. **Trivial local `W^u`-holonomy**: because every global unstable leaf `(W^u(f, x), τ_u)` is
   homeomorphic to `ℝ^u` (hence simply connected / contractible), any closed chain of local
   `W^u`-plaques in `(1, u)` local product charts has trivial local transverse holonomy — ruling
   out the limit holonomy cycles produced by `GridFoliation.exists_limit_holonomy_cycle`.
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric Set Topology

/-! ### 1. Local plaque characterization in `(1, u)` product charts -/

section LocalPlaque

lemma mem_localUnstableSet_iff_chartCoordS_eq {E : Type*} [MetricSpace E] {u : ℕ}
    {f : E ≃ₜ E} {ε : ℝ} {h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E}
    (hh : IsLocalProductChart 1 u f ε h) {x y : E}
    (hx : x ∈ Set.range h) (hy : y ∈ Set.range h) :
    y ∈ localUnstableSet f ε x ↔ chartCoordS h hh.1 x = chartCoordS h hh.1 y := by
  obtain ⟨⟨ax, bx⟩, rfl⟩ := hx
  obtain ⟨⟨ay, by_⟩, rfl⟩ := hy
  rw [chartCoordS_apply, chartCoordS_apply]
  constructor
  · intro hyu
    have hmem : h (ay, by_) ∈ localUnstableSet f ε (h (ax, bx)) ∩ Set.range h :=
      ⟨hyu, ⟨(ay, by_), rfl⟩⟩
    rw [← (hh.2 ax bx).2] at hmem
    obtain ⟨⟨a', b'⟩, ⟨ha', -⟩, heq⟩ := hmem
    simp only [Set.mem_singleton_iff] at ha'
    have hinj := hh.1.injective heq
    cases hinj
    rw [ha']
  · intro heq
    have ha : ay = ax := by
      ext i; rw [Subsingleton.elim i 0]; exact heq.symm
    have hmem : h (ay, by_) ∈ h '' ({ax} ×ˢ Set.univ) :=
      ⟨(ay, by_), ⟨ha, Set.mem_univ _⟩, rfl⟩
    rw [(hh.2 ax bx).2] at hmem
    exact hmem.1

lemma mem_localStableSet_iff_chartCoordU_eq {E : Type*} [MetricSpace E] {u : ℕ}
    {f : E ≃ₜ E} {ε : ℝ} {h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E}
    (hh : IsLocalProductChart 1 u f ε h) {x y : E}
    (hx : x ∈ Set.range h) (hy : y ∈ Set.range h) :
    y ∈ localStableSet f ε x ↔ chartCoordU h hh.1 x = chartCoordU h hh.1 y := by
  obtain ⟨⟨ax, bx⟩, rfl⟩ := hx
  obtain ⟨⟨ay, by_⟩, rfl⟩ := hy
  rw [chartCoordU_apply, chartCoordU_apply]
  constructor
  · intro hys
    have hmem : h (ay, by_) ∈ localStableSet f ε (h (ax, bx)) ∩ Set.range h :=
      ⟨hys, ⟨(ay, by_), rfl⟩⟩
    rw [← (hh.2 ax bx).1] at hmem
    obtain ⟨⟨a', b'⟩, ⟨-, hb'⟩, heq⟩ := hmem
    simp only [Set.mem_singleton_iff] at hb'
    have hinj := hh.1.injective heq
    cases hinj
    exact hb'.symm
  · intro heq
    have hmem : h (ay, by_) ∈ h '' (Set.univ ×ˢ {bx}) :=
      ⟨(ay, by_), ⟨Set.mem_univ _, heq.symm⟩, rfl⟩
    rw [(hh.2 ax bx).1] at hmem
    exact hmem.1

lemma chartCoordS_eq_iff_of_overlap {E : Type*} [MetricSpace E] {u : ℕ}
    {f : E ≃ₜ E} {ε : ℝ}
    {h₁ h₂ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E}
    (hh₁ : IsLocalProductChart 1 u f ε h₁) (hh₂ : IsLocalProductChart 1 u f ε h₂)
    {x y : E} (hx₁ : x ∈ Set.range h₁) (hy₁ : y ∈ Set.range h₁)
    (hx₂ : x ∈ Set.range h₂) (hy₂ : y ∈ Set.range h₂) :
    chartCoordS h₁ hh₁.1 x = chartCoordS h₁ hh₁.1 y ↔
      chartCoordS h₂ hh₂.1 x = chartCoordS h₂ hh₂.1 y := by
  rw [← mem_localUnstableSet_iff_chartCoordS_eq hh₁ hx₁ hy₁,
    ← mem_localUnstableSet_iff_chartCoordS_eq hh₂ hx₂ hy₂]

lemma chartCoordU_eq_iff_of_overlap {E : Type*} [MetricSpace E] {u : ℕ}
    {f : E ≃ₜ E} {ε : ℝ}
    {h₁ h₂ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E}
    (hh₁ : IsLocalProductChart 1 u f ε h₁) (hh₂ : IsLocalProductChart 1 u f ε h₂)
    {x y : E} (hx₁ : x ∈ Set.range h₁) (hy₁ : y ∈ Set.range h₁)
    (hx₂ : x ∈ Set.range h₂) (hy₂ : y ∈ Set.range h₂) :
    chartCoordU h₁ hh₁.1 x = chartCoordU h₁ hh₁.1 y ↔
      chartCoordU h₂ hh₂.1 x = chartCoordU h₂ hh₂.1 y := by
  rw [← mem_localStableSet_iff_chartCoordU_eq hh₁ hx₁ hy₁,
    ← mem_localStableSet_iff_chartCoordU_eq hh₂ hx₂ hy₂]

lemma localUnstableSet_self {E : Type*} [MetricSpace E] {f : E ≃ₜ E} {ε : ℝ} (hε : 0 < ε)
    (x : E) : x ∈ localUnstableSet f ε x := fun k ↦ by
  simp only [dist_self]; exact hε.le

lemma localStableSet_self {E : Type*} [MetricSpace E] {f : E ≃ₜ E} {ε : ℝ} (hε : 0 < ε)
    (x : E) : x ∈ localStableSet f ε x := fun k ↦ by
  simp only [dist_self]; exact hε.le

lemma localUnstableSet_symm {E : Type*} [MetricSpace E] {f : E ≃ₜ E} {ε : ℝ}
    {x y : E} (h : y ∈ localUnstableSet f ε x) : x ∈ localUnstableSet f ε y := fun k ↦ by
  rw [dist_comm]; exact h k

lemma localStableSet_symm {E : Type*} [MetricSpace E] {f : E ≃ₜ E} {ε : ℝ}
    {x y : E} (h : y ∈ localStableSet f ε x) : x ∈ localStableSet f ε y := fun k ↦ by
  rw [dist_comm]; exact h k

end LocalPlaque

/-! ### 2. Continuous vertical segments inside `(W^u(f, x), τ_u)` -/

section UnstableLeafSegments

/-- A vertical straight-line segment in any `(1, u)` local product chart `h` starting at a point
`q₀ ∈ W^u(f, x)` stays inside `W^u(f, x)` and is continuous for the intrinsic leaf topology
`unstableLeafTopology`. -/
private lemma verticalSegment_continuousOn_unstableLeaf {E : Type*} [MetricSpace E] {u : ℕ}
    {f : E ≃ₜ E} {lam ε r₀ : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet f ε a →
      ∀ k : ℕ, dist ((f ^ (-(k : ℤ))) a) ((f ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u f ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (x : E)
    {h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E}
    (hh_c : IsLocalProductChart 1 u f ε h)
    {q₀ q₁ : E} (hq₀_mem : q₀ ∈ unstableSet f x)
    (hq₀_in : q₀ ∈ Set.range h) (hq₁_in : q₁ ∈ Set.range h)
    (hs_eq : chartCoordS h hh_c.1 q₀ = chartCoordS h hh_c.1 q₁) :
    let tU := unstableLeafTopology hpos (localUnstableSet_subset_unstableSet_of_exp hlam hcon_u)
      (fun a ↦ ⟨(hh a).1, (hh a).2.1⟩) x
    let a₀ := realEquivEuclideanOne (chartCoordS h hh_c.1 q₀)
    let b₀ := chartCoordU h hh_c.1 q₀
    let b₁ := chartCoordU h hh_c.1 q₁
    let σ : ℝ → E := fun τ ↦ h (a₀, (1 - τ) • b₀ + τ • b₁)
    (∀ τ : ℝ, σ τ ∈ unstableSet f x) ∧
    (∀ τ : ℝ, σ τ ∈ Set.range h) ∧
    σ 0 = q₀ ∧ σ 1 = q₁ ∧
    @Continuous ℝ ↥(unstableSet f x) _ tU (fun τ ↦ ⟨σ τ, by
      have hloc : σ τ ∈ localUnstableSet f ε q₀ :=
        (mem_localUnstableSet_iff_chartCoordS_eq hh_c hq₀_in ⟨_, rfl⟩).mpr (by
          simp only [a₀, chartCoordS_apply, realEquivEuclideanOne_apply])
      exact mem_unstableSet_trans hq₀_mem
        (localUnstableSet_subset_unstableSet_of_exp hlam hcon_u q₀ hloc)⟩) := by
  intro tU a₀ b₀ b₁ σ
  have hsub_u := localUnstableSet_subset_unstableSet_of_exp hlam hcon_u
  have hσ_mem : ∀ τ : ℝ, σ τ ∈ unstableSet f x := fun τ ↦ by
    have hloc : σ τ ∈ localUnstableSet f ε q₀ :=
      (mem_localUnstableSet_iff_chartCoordS_eq hh_c hq₀_in ⟨_, rfl⟩).mpr (by
        simp only [a₀, chartCoordS_apply, realEquivEuclideanOne_apply])
    exact mem_unstableSet_trans hq₀_mem (hsub_u q₀ hloc)
  have hσ0 : σ 0 = q₀ := by
    simp only [σ, sub_zero, one_smul, zero_smul, add_zero, a₀, b₀]
    exact chart_apply_coords hh_c.1 hq₀_in
  have hσ1 : σ 1 = q₁ := by
    simp only [σ, sub_self, zero_smul, one_smul, zero_add, a₀, b₁, hs_eq]
    exact chart_apply_coords hh_c.1 hq₁_in
  have hσ_contE : Continuous σ :=
    hh_c.1.continuous.comp (continuous_const.prodMk
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)))
  obtain ⟨_, _, hplaque_open⟩ :=
    exists_unstableLeaf_homeomorph_euclideanSpace hlam hε hr₀ hcon_u hpos hh x
  refine ⟨hσ_mem, fun τ ↦ ⟨_, rfl⟩, hσ0, hσ1, ?_⟩
  rw [@continuous_iff_continuousAt ℝ ↥(unstableSet f x) _ tU]
  intro τ₀
  let z₀ : E := σ τ₀
  have hz₀_mem : z₀ ∈ unstableSet f x := hσ_mem τ₀
  let ι : EuclideanSpace ℝ (Fin u) → ↥(unstableSet f x) := fun b ↦
    ⟨hpos z₀ (0, b), mem_unstableSet_trans hz₀_mem (hsub_u z₀ (by
      have h1 : hpos z₀ (0, b) ∈ hpos z₀ '' ({0} ×ˢ Set.univ) :=
        ⟨(0, b), ⟨rfl, Set.mem_univ _⟩, rfl⟩
      rw [((hh z₀).1.2 0 0).2, (hh z₀).2.1] at h1; exact h1.1))⟩
  have hι_cont : @Continuous (EuclideanSpace ℝ (Fin u)) ↥(unstableSet f x) _ tU ι :=
    (hplaque_open z₀ hz₀_mem).continuous
  let U : Set ℝ := σ ⁻¹' Set.range (hpos z₀)
  have hU_open : IsOpen U := (hh z₀).1.1.isOpen_range.preimage hσ_contE
  have hτ₀_U : τ₀ ∈ U := by
    change z₀ ∈ Set.range (hpos z₀)
    exact ⟨(0, 0), (hh z₀).2.1⟩
  let g : ℝ → ↥(unstableSet f x) :=
    fun τ ↦ ι (chartCoordU (hpos z₀) (hh z₀).1.1 (σ τ))
  have hg_contAt : @ContinuousAt ℝ ↥(unstableSet f x) _ tU g τ₀ := by
    have hcu_contAt :
        ContinuousAt (fun τ ↦ chartCoordU (hpos z₀) (hh z₀).1.1 (σ τ)) τ₀ :=
      ((continuousOn_chartCoordU (hh z₀).1.1).comp hσ_contE.continuousOn
        (fun τ hτ ↦ hτ)).continuousAt (hU_open.mem_nhds hτ₀_U)
    exact (@Continuous.continuousAt _ _ _ tU _ _ hι_cont).comp hcu_contAt
  have heq_ev :
      (fun τ ↦ (⟨σ τ, hσ_mem τ⟩ : ↥(unstableSet f x))) =ᶠ[nhds τ₀] g := by
    filter_upwards [hU_open.mem_nhds hτ₀_U] with τ hτ
    apply Subtype.ext
    change σ τ = hpos z₀ (0, chartCoordU (hpos z₀) (hh z₀).1.1 (σ τ))
    have hloc : σ τ ∈ localUnstableSet f ε z₀ :=
      (mem_localUnstableSet_iff_chartCoordS_eq hh_c ⟨_, rfl⟩ ⟨_, rfl⟩).mpr (by
        simp only [chartCoordS_apply])
    have hs0 : chartCoordS (hpos z₀) (hh z₀).1.1 (σ τ) = 0 := by
      have h1 := (mem_localUnstableSet_iff_chartCoordS_eq (hh z₀).1
        ⟨(0, 0), (hh z₀).2.1⟩ hτ).mp hloc
      have hz₀_0 : chartCoordS (hpos z₀) (hh z₀).1.1 z₀ = 0 := by
        calc chartCoordS (hpos z₀) (hh z₀).1.1 z₀
            = chartCoordS (hpos z₀) (hh z₀).1.1 (hpos z₀ (0, 0)) :=
              congrArg _ (hh z₀).2.1.symm
          _ = 0 := by rw [chartCoordS_apply]; rfl
      exact h1.symm.trans hz₀_0
    have h2 := chart_apply_coords (hh z₀).1.1 hτ
    rw [hs0, realEquivEuclideanOne_zero] at h2
    exact h2.symm
  exact @ContinuousAt.congr _ _ _ tU _ _ _ hg_contAt heq_ev.symm

end UnstableLeafSegments

/-! ### 3. Trivial local `W^u`-holonomy along closed plaque chains -/

section TrivialHolonomy

/-- **Trivial Local `W^u`-Holonomy Theorem**: along any closed cycle of `L ≥ 1` local product
charts `h_step 0, ..., h_step (L - 1)` whose consecutive `W^u`-plaques meet at
`q 0, ..., q L = q 0`, no approximating plaque-matched sequence `p j i → q i` can return with a
different `chartCoordS` at `i = 0` vs `i = L`. -/
theorem not_exists_nontrivial_local_unstable_holonomy {E : Type*} [MetricSpace E] {u : ℕ}
    {f : E ≃ₜ E} {lam ε r₀ : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet f ε a →
      ∀ k : ℕ, dist ((f ^ (-(k : ℤ))) a) ((f ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u f ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    {L : ℕ} (hL : 1 ≤ L)
    (h_step : Fin L → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh_step : ∀ i : Fin L, IsLocalProductChart 1 u f ε (h_step i))
    (q : Fin (L + 1) → E) (hq_closed : q 0 = q ⟨L, Nat.lt_succ_self L⟩)
    (hq_in : ∀ i : Fin L,
      q ⟨i.1, by omega⟩ ∈ Set.range (h_step i) ∧
        q ⟨i.1 + 1, by omega⟩ ∈ Set.range (h_step i))
    (hq_eq : ∀ i : Fin L,
      chartCoordS (h_step i) (hh_step i).1 (q ⟨i.1, by omega⟩) =
        chartCoordS (h_step i) (hh_step i).1 (q ⟨i.1 + 1, by omega⟩))
    (p : ℕ → Fin (L + 1) → E)
    (hp_lim : ∀ i : Fin (L + 1), Filter.Tendsto (fun j ↦ p j i) Filter.atTop (nhds (q i)))
    (hp_in : ∀ j : ℕ, ∀ i : Fin L,
      p j ⟨i.1, by omega⟩ ∈ Set.range (h_step i) ∧
        p j ⟨i.1 + 1, by omega⟩ ∈ Set.range (h_step i))
    (hp_eq : ∀ j : ℕ, ∀ i : Fin L,
      chartCoordS (h_step i) (hh_step i).1 (p j ⟨i.1, by omega⟩) =
        chartCoordS (h_step i) (hh_step i).1 (p j ⟨i.1 + 1, by omega⟩))
    (hp_ne : ∀ j : ℕ,
      chartCoordS (h_step ⟨0, hL⟩) (hh_step ⟨0, hL⟩).1 (p j 0) ≠
        chartCoordS (h_step ⟨0, hL⟩) (hh_step ⟨0, hL⟩).1
          (p j ⟨L, Nat.lt_succ_self L⟩)) :
    False := by
  classical
  have hsub_u := localUnstableSet_subset_unstableSet_of_exp hlam hcon_u
  let x₀ : E := q 0
  -- Step 1: Every `q i` lies on the single global unstable leaf `W^u(f, x₀)`.
  have hq_mem : ∀ i : Fin (L + 1), q i ∈ unstableSet f x₀ := by
    intro ⟨m, hm⟩
    induction m with
    | zero => exact mem_unstableSet_self f x₀
    | succ m ih =>
      have hmL : m < L := by omega
      have hloc : q ⟨m + 1, hm⟩ ∈ localUnstableSet f ε (q ⟨m, by omega⟩) :=
        (mem_localUnstableSet_iff_chartCoordS_eq (hh_step ⟨m, hmL⟩)
          (hq_in ⟨m, hmL⟩).1 (hq_in ⟨m, hmL⟩).2).mpr (hq_eq ⟨m, hmL⟩)
      exact mem_unstableSet_trans (ih (by omega)) (hsub_u _ hloc)
  -- Step 2: Build the piecewise vertical loop `α : [0, 1] → (W^u(f, x₀), τ_u)`.
  let tU := unstableLeafTopology hpos hsub_u (fun a ↦ ⟨(hh a).1, (hh a).2.1⟩) x₀
  let segE (i : Fin L) (τ : ℝ) : E :=
    h_step i (realEquivEuclideanOne (chartCoordS (h_step i) (hh_step i).1 (q ⟨i.1, by omega⟩)),
      (1 - τ) • chartCoordU (h_step i) (hh_step i).1 (q ⟨i.1, by omega⟩) +
        τ • chartCoordU (h_step i) (hh_step i).1 (q ⟨i.1 + 1, by omega⟩))
  have hseg_prop : ∀ i : Fin L,
      (∀ τ : ℝ, segE i τ ∈ unstableSet f x₀) ∧
      (∀ τ : ℝ, segE i τ ∈ Set.range (h_step i)) ∧
      segE i 0 = q ⟨i.1, by omega⟩ ∧
      segE i 1 = q ⟨i.1 + 1, by omega⟩ ∧
      @Continuous ℝ ↥(unstableSet f x₀) _ tU (fun τ ↦ ⟨segE i τ, by
        have hloc : segE i τ ∈ localUnstableSet f ε (q ⟨i.1, by omega⟩) :=
          (mem_localUnstableSet_iff_chartCoordS_eq (hh_step i)
            (hq_in i).1 ⟨_, rfl⟩).mpr (by
              simp only [chartCoordS_apply, realEquivEuclideanOne_apply])
        exact mem_unstableSet_trans (hq_mem ⟨i.1, by omega⟩) (hsub_u _ hloc)⟩) := fun i ↦
    verticalSegment_continuousOn_unstableLeaf hlam hε hr₀ hcon_u hpos hh x₀
      (hh_step i) (hq_mem ⟨i.1, by omega⟩) (hq_in i).1 (hq_in i).2 (hq_eq i)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  let segIdx (t : ℝ) : Fin L := ⟨min ⌊t * (L : ℝ)⌋₊ (L - 1), by omega⟩
  let αE (t : ℝ) : E := segE (segIdx t) (t * (L : ℝ) - ((segIdx t).1 : ℝ))
  have hα_mem : ∀ t : ℝ, αE t ∈ unstableSet f x₀ := fun t ↦ (hseg_prop (segIdx t)).1 _
  let α (t : ℝ) : ↥(unstableSet f x₀) := ⟨αE t, hα_mem t⟩
  have hα_piece : ∀ (i : Fin L) {t : ℝ},
      (i.1 : ℝ) / (L : ℝ) ≤ t → t ≤ ((i.1 : ℝ) + 1) / (L : ℝ) →
      α t = ⟨segE i (t * (L : ℝ) - (i.1 : ℝ)), (hseg_prop i).1 _⟩ := by
    intro i t ht1 ht2
    have hmul1 : (i.1 : ℝ) ≤ t * (L : ℝ) := (div_le_iff₀ hL_pos).mp ht1
    have hmul2 : t * (L : ℝ) ≤ (i.1 : ℝ) + 1 := (le_div_iff₀ hL_pos).mp ht2
    apply Subtype.ext
    change αE t = segE i (t * (L : ℝ) - (i.1 : ℝ))
    rcases eq_or_lt_of_le hmul2 with heq | hlt
    · have hfl : ⌊t * (L : ℝ)⌋₊ = i.1 + 1 := by
        rw [heq]; exact_mod_cast Nat.floor_natCast (i.1 + 1)
      by_cases hi : i.1 + 1 < L
      · have hidx : segIdx t = ⟨i.1 + 1, hi⟩ := by
          ext; change min ⌊t * (L : ℝ)⌋₊ (L - 1) = i.1 + 1; rw [hfl]; omega
        simp only [αE, hidx, heq, Nat.cast_add, Nat.cast_one, sub_self,
          (hseg_prop ⟨i.1 + 1, hi⟩).2.2.1, add_sub_cancel_left, (hseg_prop i).2.2.2.1]
      · have hi_eq : i.1 = L - 1 := by omega
        have hidx : segIdx t = i := by
          ext; change min ⌊t * (L : ℝ)⌋₊ (L - 1) = i.1; rw [hfl]; omega
        simp only [αE, hidx]
    · have hfl : ⌊t * (L : ℝ)⌋₊ = i.1 := by
        rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg i.1) hmul1)]
        exact ⟨hmul1, hlt⟩
      have hidx : segIdx t = i := by
        ext; change min ⌊t * (L : ℝ)⌋₊ (L - 1) = i.1; rw [hfl]; omega
      simp only [αE, hidx]
  have hα_0 : α 0 = ⟨x₀, mem_unstableSet_self f x₀⟩ := by
    have h := hα_piece ⟨0, hL⟩ (t := 0) (by simp) (by positivity)
    simpa [x₀, (hseg_prop ⟨0, hL⟩).2.2.1] using h
  have hα_1 : α 1 = ⟨x₀, mem_unstableSet_self f x₀⟩ := by
    let iL : Fin L := ⟨L - 1, by omega⟩
    have hiL_cast : (iL.1 : ℝ) + 1 = (L : ℝ) := by
      have : L - 1 + 1 = L := by omega
      exact_mod_cast this
    have h := hα_piece iL
      (div_le_one_of_le₀ (by linarith) hL_pos.le)
      (by rw [hiL_cast, div_self hL_pos.ne'])
    apply Subtype.ext
    rw [h]
    change segE iL (1 * (L : ℝ) - (iL.1 : ℝ)) = x₀
    have hsub : 1 * (L : ℝ) - (iL.1 : ℝ) = 1 := by linarith
    rw [hsub, (hseg_prop iL).2.2.2.1]
    have hiL1 : (⟨iL.1 + 1, by omega⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ := by
      ext; change L - 1 + 1 = L; omega
    rw [hiL1, ← hq_closed]
  have hα_contOn : @ContinuousOn ℝ ↥(unstableSet f x₀) _ tU α (Set.Icc (0 : ℝ) 1) := by
    have hcov : Set.Icc (0 : ℝ) 1 ⊆
        ⋃ i : Fin L, Set.Icc ((i.1 : ℝ) / (L : ℝ)) (((i.1 : ℝ) + 1) / (L : ℝ)) := by
      intro t ht
      refine Set.mem_iUnion.mpr ⟨segIdx t, ?_, ?_⟩
      · have hle : ((segIdx t).1 : ℝ) ≤ t * (L : ℝ) := by
          have h1 : (segIdx t).1 ≤ ⌊t * (L : ℝ)⌋₊ := Nat.min_le_left _ _
          exact le_trans (Nat.cast_le.mpr h1) (Nat.floor_le (mul_nonneg ht.1 hL_pos.le))
        exact (div_le_iff₀ hL_pos).mpr hle
      · rw [le_div_iff₀ hL_pos]
        by_cases hlt : ⌊t * (L : ℝ)⌋₊ < L - 1
        · have hidx : (segIdx t).1 = ⌊t * (L : ℝ)⌋₊ := Nat.min_eq_left hlt.le
          rw [hidx]; exact (Nat.lt_floor_add_one _).le
        · have hidx : (segIdx t).1 = L - 1 := Nat.min_eq_right (by omega)
          have hcast : ((L - 1 : ℕ) : ℝ) + 1 = (L : ℝ) := by
            have : L - 1 + 1 = L := by omega
            exact_mod_cast this
          rw [hidx, hcast]
          nlinarith [ht.2, hL_pos]
    have hlf : LocallyFinite
        (fun i : Fin L ↦ Set.Icc ((i.1 : ℝ) / (L : ℝ)) (((i.1 : ℝ) + 1) / (L : ℝ))) :=
      locallyFinite_of_finite _
    have hUnion : @ContinuousOn ℝ ↥(unstableSet f x₀) _ tU α
        (⋃ i : Fin L, Set.Icc ((i.1 : ℝ) / (L : ℝ)) (((i.1 : ℝ) + 1) / (L : ℝ))) := by
      refine @LocallyFinite.continuousOn_iUnion (Fin L) ℝ ↥(unstableSet f x₀) _ tU _ α hlf
        (fun _ ↦ isClosed_Icc) (fun i ↦ ?_)
      have hseg_c : @ContinuousOn ℝ ↥(unstableSet f x₀) _ tU
          (fun t ↦ ⟨segE i (t * (L : ℝ) - (i.1 : ℝ)), (hseg_prop i).1 _⟩)
          (Set.Icc ((i.1 : ℝ) / (L : ℝ)) (((i.1 : ℝ) + 1) / (L : ℝ))) :=
        (@Continuous.comp _ _ _ _ _ tU _ _ (hseg_prop i).2.2.2.2
          ((continuous_id.mul continuous_const).sub continuous_const)).continuousOn
      exact @ContinuousOn.congr _ _ _ tU _ _ _ hseg_c (fun t ht ↦ hα_piece i ht.1 ht.2)
    exact @ContinuousOn.mono _ _ _ tU _ _ _ hUnion hcov
  -- Step 3: Contract `α` in `(W^u(f, x₀), τ_u) ≃ₜ ℝ^u` to a square `Γ : I² → W^u`.
  obtain ⟨⟨e⟩, hval_cont, hplaque_open⟩ :=
    exists_unstableLeaf_homeomorph_euclideanSpace hlam hε hr₀ hcon_u hpos hh x₀
  let I := Set.Icc (0 : ℝ) 1
  let Γ : I × I → ↥(unstableSet f x₀) := fun z ↦
    e.symm ((1 - z.2.1) • e (α z.1.1) + z.2.1 • e ⟨x₀, mem_unstableSet_self f x₀⟩)
  have hΓ_cont : @Continuous (I × I) ↥(unstableSet f x₀) _ tU Γ := by
    have hα_sub : @Continuous I ↥(unstableSet f x₀) _ tU (fun t : I ↦ α t.1) :=
      (@continuousOn_iff_continuous_domRestrict _ _ _ tU _ _).mp hα_contOn
    have heα : Continuous (fun z : I × I ↦ e (α z.1.1)) :=
      (@Continuous.comp _ _ _ _ tU _ _ _ e.continuous hα_sub).comp continuous_fst
    have hlin : Continuous (fun z : I × I ↦
        (1 - z.2.1) • e (α z.1.1) + z.2.1 • e ⟨x₀, mem_unstableSet_self f x₀⟩) :=
      (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul heα).add
        ((continuous_subtype_val.comp continuous_snd).smul continuous_const))
    exact @Continuous.comp _ _ _ _ _ tU _ _ e.symm.continuous hlin
  have hΓ_bot : ∀ t : I, Γ (t, ⟨0, le_rfl, zero_le_one⟩) = α t.1 := fun t ↦ by
    simp only [Γ, sub_zero, one_smul, zero_smul, add_zero, e.symm_apply_apply]
  have hΓ_top : ∀ t : I,
      Γ (t, ⟨1, zero_le_one, le_rfl⟩) = ⟨x₀, mem_unstableSet_self f x₀⟩ := fun t ↦ by
    simp only [Γ, sub_self, zero_smul, one_smul, zero_add, e.symm_apply_apply]
  have hΓ_left : ∀ s : I,
      Γ (⟨0, le_rfl, zero_le_one⟩, s) = ⟨x₀, mem_unstableSet_self f x₀⟩ := fun s ↦ by
    simp only [Γ, hα_0, ← add_smul, sub_add_cancel, one_smul, e.symm_apply_apply]
  have hΓ_right : ∀ s : I,
      Γ (⟨1, zero_le_one, le_rfl⟩, s) = ⟨x₀, mem_unstableSet_self f x₀⟩ := fun s ↦ by
    simp only [Γ, hα_1, ← add_smul, sub_add_cancel, one_smul, e.symm_apply_apply]
  -- Step 4: Lebesgue-number grid subdivision `M = k * L` so every grid cell maps into one plaque.
  let plaque (w : ↥(unstableSet f x₀)) : Set ↥(unstableSet f x₀) :=
    Set.range (fun b : EuclideanSpace ℝ (Fin u) ↦
      ⟨hpos w.1 (0, b), mem_unstableSet_trans w.2 (hsub_u w.1 (by
        have h1 : hpos w.1 (0, b) ∈ hpos w.1 '' ({0} ×ˢ Set.univ) :=
          ⟨(0, b), ⟨rfl, Set.mem_univ _⟩, rfl⟩
        rw [((hh w.1).1.2 0 0).2, (hh w.1).2.1] at h1; exact h1.1))⟩)
  have hplaque_isOpen : ∀ w : ↥(unstableSet f x₀),
      @IsOpen ↥(unstableSet f x₀) tU (plaque w) := fun w ↦ (hplaque_open w.1 w.2).isOpen_range
  let W : ↥(unstableSet f x₀) → Set (I × I) := fun w ↦ Γ ⁻¹' plaque w
  have hW_open : ∀ w, IsOpen (W w) := fun w ↦
    @Continuous.isOpen_preimage (I × I) ↥(unstableSet f x₀) _ tU Γ hΓ_cont
      (plaque w) (hplaque_isOpen w)
  have hW_cov : (Set.univ : Set (I × I)) ⊆ ⋃ w, W w := fun z _ ↦
    Set.mem_iUnion.mpr ⟨Γ z, ⟨0, Subtype.ext (hh (Γ z).1).2.1⟩⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_univ hW_open hW_cov
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (1 / (δ * (L : ℝ)))
  let k' : ℕ := max k 1
  have hk'_pos : 1 ≤ k' := le_max_right _ _
  let M : ℕ := k' * L
  have hM_pos : 1 ≤ M := Nat.mul_pos (by omega) (by omega)
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinvM_lt : (1 : ℝ) / (M : ℝ) < δ := by
    have hk_le : (k : ℝ) ≤ (k' : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    have h1 : 1 / (δ * (L : ℝ)) < (k' : ℝ) := lt_of_lt_of_le hk_gt hk_le
    have h2 : 1 < (k' : ℝ) * (δ * (L : ℝ)) := (div_lt_iff₀ (mul_pos hδ_pos hL_pos)).mp h1
    rw [div_lt_iff₀ hM_real_pos]
    have hMcast : (M : ℝ) = (k' : ℝ) * (L : ℝ) := Nat.cast_mul k' L
    rw [hMcast]; linarith
  -- Grid points `pt a b ∈ I × I` and their images `v a b := (Γ (pt a b)).1 : E`.
  let coord (a : ℕ) : I :=
    ⟨min ((a : ℝ) / (M : ℝ)) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hcoord_eq : ∀ a : ℕ, a ≤ M → (coord a).1 = (a : ℝ) / (M : ℝ) := fun a ha ↦
    min_eq_left (div_le_one_of_le₀ (Nat.cast_le.mpr ha) hM_real_pos.le)
  let v (a b : ℕ) : E := (Γ (coord a, coord b)).1
  -- For each cell `(a, b)` with `a < M, b < M`, choose a plaque center `c a b : E`.
  have hcell : ∀ a b : ℕ, a < M → b < M →
      ∃ c : E,
        v a b ∈ Set.range (hpos c) ∧ chartCoordS (hpos c) (hh c).1.1 (v a b) = 0 ∧
        v (a + 1) b ∈ Set.range (hpos c) ∧ chartCoordS (hpos c) (hh c).1.1 (v (a + 1) b) = 0 ∧
        v a (b + 1) ∈ Set.range (hpos c) ∧ chartCoordS (hpos c) (hh c).1.1 (v a (b + 1)) = 0 ∧
        v (a + 1) (b + 1) ∈ Set.range (hpos c) ∧
          chartCoordS (hpos c) (hh c).1.1 (v (a + 1) (b + 1)) = 0 := by
    intro a b ha hb
    obtain ⟨w, hw⟩ := hδ (coord a, coord b) (Set.mem_univ _)
    have hmem_pl : ∀ (a' b' : ℕ), a' ≤ M → b' ≤ M →
        |(a' : ℝ) / (M : ℝ) - (a : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) →
        |(b' : ℝ) / (M : ℝ) - (b : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) →
        v a' b' ∈ Set.range (hpos w.1) ∧ chartCoordS (hpos w.1) (hh w.1).1.1 (v a' b') = 0 := by
      intro a' b' ha' hb' hda hdb
      have hdist : dist (coord a', coord b') (coord a, coord b) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        constructor
        · change |(coord a').1 - (coord a).1| < δ
          rw [hcoord_eq a' ha', hcoord_eq a ha.le]; exact lt_of_le_of_lt hda hinvM_lt
        · change |(coord b').1 - (coord b).1| < δ
          rw [hcoord_eq b' hb', hcoord_eq b hb.le]; exact lt_of_le_of_lt hdb hinvM_lt
      have hpl : Γ (coord a', coord b') ∈ plaque w := hw hdist
      obtain ⟨u', hu'⟩ := hpl
      have hv_eq : v a' b' = hpos w.1 (0, u') := (congrArg Subtype.val hu').symm
      refine ⟨⟨(0, u'), hv_eq.symm⟩, ?_⟩
      rw [hv_eq, chartCoordS_apply]; rfl
    have hd0 : ∀ n : ℕ,
        |(n : ℝ) / (M : ℝ) - (n : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) := fun n ↦ by
      rw [sub_self, abs_zero]; positivity
    have hd1 : ∀ n : ℕ,
        |((n + 1 : ℕ) : ℝ) / (M : ℝ) - (n : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) := by
      intro n
      rw [Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left,
        abs_of_nonneg (by positivity)]
    have h00 := hmem_pl a b ha.le hb.le (hd0 a) (hd0 b)
    have h10 := hmem_pl (a + 1) b ha hb.le (hd1 a) (hd0 b)
    have h01 := hmem_pl a (b + 1) ha.le hb (hd0 a) (hd1 b)
    have h11 := hmem_pl (a + 1) (b + 1) ha hb (hd1 a) (hd1 b)
    exact ⟨w.1, h00.1, h00.2, h10.1, h10.2, h01.1, h01.2, h11.1, h11.2⟩
  let c (a b : ℕ) : E := if h : a < M ∧ b < M then (hcell a b h.1 h.2).choose else x₀
  have hc_spec : ∀ a b : ℕ, a < M → b < M →
      v a b ∈ Set.range (hpos (c a b)) ∧
        chartCoordS (hpos (c a b)) (hh (c a b)).1.1 (v a b) = 0 ∧
      v (a + 1) b ∈ Set.range (hpos (c a b)) ∧
        chartCoordS (hpos (c a b)) (hh (c a b)).1.1 (v (a + 1) b) = 0 ∧
      v a (b + 1) ∈ Set.range (hpos (c a b)) ∧
        chartCoordS (hpos (c a b)) (hh (c a b)).1.1 (v a (b + 1)) = 0 ∧
      v (a + 1) (b + 1) ∈ Set.range (hpos (c a b)) ∧
        chartCoordS (hpos (c a b)) (hh (c a b)).1.1 (v (a + 1) (b + 1)) = 0 := by
    intro a b ha hb
    have hceq : c a b = (hcell a b ha hb).choose :=
      dite_eq_left_of_eq_true (eq_true ⟨ha, hb⟩)
    rw [hceq]; exact (hcell a b ha hb).choose_spec
  -- Boundary values of `v`: left, right, top are `x₀`; bottom hits `q i` at `a = i * k'`.
  have hv_left : ∀ b, v 0 b = x₀ := fun b ↦ by
    have hc0 : coord 0 = ⟨0, le_rfl, zero_le_one⟩ := by ext; simp [coord]
    simp only [v, hc0, hΓ_left]
  have hv_right : ∀ b, v M b = x₀ := fun b ↦ by
    have hcM : coord M = ⟨1, zero_le_one, le_rfl⟩ := by
      ext; simp [coord, div_self hM_real_pos.ne']
    simp only [v, hcM, hΓ_right]
  have hv_top : ∀ a, v a M = x₀ := fun a ↦ by
    have hcM : coord M = ⟨1, zero_le_one, le_rfl⟩ := by
      ext; simp [coord, div_self hM_real_pos.ne']
    simp only [v, hcM, hΓ_top]
  have hv_bot : ∀ a, a ≤ M → v a 0 = αE ((a : ℝ) / (M : ℝ)) := fun a ha ↦ by
    have hc0 : coord 0 = ⟨0, le_rfl, zero_le_one⟩ := by ext; simp [coord]
    simp only [v, hc0, hΓ_bot, α, hcoord_eq a ha]
  -- Step 5: Row-by-row plaque transport `y j a b` starting from `p j 0` on the left & top edges.
  let y : ℕ → ℕ → ℕ → E := fun j ↦ Nat.rec (fun _ ↦ p j 0) (fun a prev b ↦
    if b < M then
      hpos (c a b) (realEquivEuclideanOne (chartCoordS (hpos (c a b)) (hh (c a b)).1.1 (prev b)),
        chartCoordU (hpos (c a b)) (hh (c a b)).1.1 (v (a + 1) b))
    else p j 0)
  have hy_zero : ∀ j b, y j 0 b = p j 0 := fun _ _ ↦ rfl
  have hy_top : ∀ j a, y j a M = p j 0 := fun j a ↦ by
    cases a with
    | zero => rfl
    | succ a => simp [y]
  have hy_step : ∀ j a b, b < M →
      y j (a + 1) b =
        hpos (c a b)
          (realEquivEuclideanOne (chartCoordS (hpos (c a b)) (hh (c a b)).1.1 (y j a b)),
            chartCoordU (hpos (c a b)) (hh (c a b)).1.1 (v (a + 1) b)) := fun j a b hb ↦ by
    change (if b < M then _ else _) = _
    simp only [hb, ite_true]; rfl
  -- Step 6: `y j a b → v a b` as `j → ∞` for all `a ≤ M`, `b ≤ M`.
  have hy_lim : ∀ a ≤ M, ∀ b ≤ M,
      Filter.Tendsto (fun j ↦ y j a b) Filter.atTop (nhds (v a b)) := by
    intro a ha
    induction a with
    | zero =>
      intro b _
      rw [hv_left b]; exact hp_lim 0
    | succ a ih =>
      intro b hb
      rcases eq_or_lt_of_le hb with rfl | hb_lt
      · simp only [hy_top, hv_top]; exact hp_lim 0
      · have ha_lt : a < M := by omega
        have hsp := hc_spec a b ha_lt hb_lt
        have hprev := ih ha_lt.le b hb
        have hS_cont : ContinuousAt (chartCoordS (hpos (c a b)) (hh (c a b)).1.1) (v a b) :=
          (continuousOn_chartCoordS (hh (c a b)).1.1).continuousAt
            ((hh (c a b)).1.1.isOpen_range.mem_nhds hsp.1)
        have hS_lim : Filter.Tendsto
            (fun j ↦ chartCoordS (hpos (c a b)) (hh (c a b)).1.1 (y j a b))
            Filter.atTop (nhds (chartCoordS (hpos (c a b)) (hh (c a b)).1.1 (v (a + 1) b))) := by
          rw [hsp.2.2.2.1, ← hsp.2.1]
          exact hS_cont.tendsto.comp hprev
        have hcomp : Filter.Tendsto (fun j ↦ y j (a + 1) b) Filter.atTop
            (nhds (hpos (c a b)
              (realEquivEuclideanOne (chartCoordS (hpos (c a b)) (hh (c a b)).1.1 (v (a + 1) b)),
                chartCoordU (hpos (c a b)) (hh (c a b)).1.1 (v (a + 1) b)))) := by
          have hfn : (fun j ↦ y j (a + 1) b) = fun j ↦
              hpos (c a b)
                (realEquivEuclideanOne (chartCoordS (hpos (c a b)) (hh (c a b)).1.1 (y j a b)),
                  chartCoordU (hpos (c a b)) (hh (c a b)).1.1 (v (a + 1) b)) :=
            funext fun j ↦ hy_step j a b hb_lt
          rw [hfn]
          exact ((hh (c a b)).1.1.continuous.comp
            (realEquivEuclideanOne.continuous.prodMk continuous_const)).continuousAt.tendsto.comp
              hS_lim
        rwa [chart_apply_coords (hh (c a b)).1.1 hsp.2.2.1] at hcomp
  -- Step 7: Vertical invariant: for every `a ≤ M`, eventually all vertical pairs lie in `W^u_ε`.
  have hy_vert : ∀ a ≤ M, ∀ᶠ j in Filter.atTop, ∀ b < M,
      y j a (b + 1) ∈ localUnstableSet f ε (y j a b) := by
    intro a ha
    induction a with
    | zero =>
      exact Filter.Eventually.of_forall fun j b _ ↦ localUnstableSet_self hε (p j 0)
    | succ a ih =>
      have ha_lt : a < M := by omega
      have hfin : ∀ b : Fin M, ∀ᶠ j in Filter.atTop,
          y j (a + 1) (b.1 + 1) ∈ localUnstableSet f ε (y j (a + 1) b.1) := by
        intro ⟨b, hb⟩
        have hsp := hc_spec a b ha_lt hb
        have hU_open := (hh (c a b)).1.1.isOpen_range
        have h00 : ∀ᶠ j in Filter.atTop, y j a b ∈ Set.range (hpos (c a b)) :=
          (hy_lim a ha_lt.le b hb.le).eventually (hU_open.mem_nhds hsp.1)
        have h10 : ∀ᶠ j in Filter.atTop, y j (a + 1) b ∈ Set.range (hpos (c a b)) :=
          (hy_lim (a + 1) ha b hb.le).eventually (hU_open.mem_nhds hsp.2.2.1)
        have h01 : ∀ᶠ j in Filter.atTop, y j a (b + 1) ∈ Set.range (hpos (c a b)) :=
          (hy_lim a ha_lt.le (b + 1) hb).eventually (hU_open.mem_nhds hsp.2.2.2.2.1)
        have h11 : ∀ᶠ j in Filter.atTop, y j (a + 1) (b + 1) ∈ Set.range (hpos (c a b)) :=
          (hy_lim (a + 1) ha (b + 1) hb).eventually (hU_open.mem_nhds hsp.2.2.2.2.2.2.1)
        have htop_eq : ∀ᶠ j in Filter.atTop,
            y j (a + 1) (b + 1) ∈ localUnstableSet f ε (y j a (b + 1)) := by
          by_cases hb1 : b + 1 < M
          · have hsp1 := hc_spec a (b + 1) ha_lt hb1
            have h01' : ∀ᶠ j in Filter.atTop,
                y j a (b + 1) ∈ Set.range (hpos (c a (b + 1))) :=
              (hy_lim a ha_lt.le (b + 1) hb).eventually
                ((hh (c a (b + 1))).1.1.isOpen_range.mem_nhds hsp1.1)
            filter_upwards [h01'] with j hj01'
            have hj11' : y j (a + 1) (b + 1) ∈ Set.range (hpos (c a (b + 1))) := by
              rw [hy_step j a (b + 1) hb1]; exact ⟨_, rfl⟩
            refine (mem_localUnstableSet_iff_chartCoordS_eq (hh (c a (b + 1))).1
              hj01' hj11').mpr ?_
            rw [hy_step j a (b + 1) hb1, chartCoordS_apply, realEquivEuclideanOne_apply]
          · have hbM : b + 1 = M := by omega
            exact Filter.Eventually.of_forall fun j ↦ by
              simp only [hbM, hy_top]; exact localUnstableSet_self hε _
        filter_upwards [ih ha_lt.le, h00, h10, h01, h11, htop_eq]
          with j hj_ih hj00 hj10 hj01 hj11 hjtop
        have heq_bot : chartCoordS (hpos (c a b)) (hh (c a b)).1.1 (y j (a + 1) b) =
            chartCoordS (hpos (c a b)) (hh (c a b)).1.1 (y j a b) := by
          rw [hy_step j a b hb, chartCoordS_apply, realEquivEuclideanOne_apply]
        have heq_left : chartCoordS (hpos (c a b)) (hh (c a b)).1.1 (y j a b) =
            chartCoordS (hpos (c a b)) (hh (c a b)).1.1 (y j a (b + 1)) :=
          (mem_localUnstableSet_iff_chartCoordS_eq (hh (c a b)).1 hj00 hj01).mp (hj_ih b hb)
        have heq_top : chartCoordS (hpos (c a b)) (hh (c a b)).1.1 (y j a (b + 1)) =
            chartCoordS (hpos (c a b)) (hh (c a b)).1.1 (y j (a + 1) (b + 1)) :=
          (mem_localUnstableSet_iff_chartCoordS_eq (hh (c a b)).1 hj01 hj11).mp hjtop
        exact (mem_localUnstableSet_iff_chartCoordS_eq (hh (c a b)).1 hj10 hj11).mpr
          (heq_bot.trans (heq_left.trans heq_top))
      filter_upwards [Filter.eventually_all.mpr hfin] with j hj b hb
      exact hj ⟨b, hb⟩
  -- Step 8: Along the right edge `a = M`, `chartCoordS h₀ (y j M 0) = chartCoordS h₀ (p j 0)`.
  let h₀ := h_step ⟨0, hL⟩
  have hh₀ := hh_step ⟨0, hL⟩
  have hx₀_h₀ : x₀ ∈ Set.range h₀ := (hq_in ⟨0, hL⟩).1
  have hright_eq : ∀ᶠ j in Filter.atTop,
      chartCoordS h₀ hh₀.1 (y j M 0) = chartCoordS h₀ hh₀.1 (p j 0) := by
    have hM_in : ∀ b : Fin (M + 1), ∀ᶠ j in Filter.atTop,
        y j M b.1 ∈ Set.range h₀ := fun b ↦
      (hy_lim M le_rfl b.1 (Nat.lt_succ_iff.mp b.2)).eventually
        (hh₀.1.isOpen_range.mem_nhds (by rw [hv_right]; exact hx₀_h₀))
    filter_upwards [hy_vert M le_rfl, Filter.eventually_all.mpr hM_in] with j hj_vert hj_in
    have hconst : ∀ b : ℕ, b ≤ M →
        chartCoordS h₀ hh₀.1 (y j M b) = chartCoordS h₀ hh₀.1 (y j M 0) := by
      intro b hb
      induction b with
      | zero => rfl
      | succ b ihb =>
        have hb_lt : b < M := by omega
        have heq := (mem_localUnstableSet_iff_chartCoordS_eq hh₀
          (hj_in ⟨b, by omega⟩) (hj_in ⟨b + 1, by omega⟩)).mp (hj_vert b hb_lt)
        exact heq.symm.trans (ihb hb_lt.le)
    have hM0 := hconst M le_rfl
    rw [hy_top] at hM0
    exact hM0.symm
  -- Step 9: Along `b = 0`, eventually `y j (i * k') 0 ∈ localUnstableSet f ε (p j i)`.
  have hbot_step : ∀ a : Fin M, ∀ᶠ j in Filter.atTop,
      y j (a.1 + 1) 0 ∈ localUnstableSet f ε (y j a.1 0) := fun ⟨a, ha⟩ ↦ by
    have hsp := hc_spec a 0 ha (by omega)
    filter_upwards [(hy_lim a ha.le 0 (Nat.zero_le M)).eventually
      ((hh (c a 0)).1.1.isOpen_range.mem_nhds hsp.1)] with j hj
    have hj1 : y j (a + 1) 0 ∈ Set.range (hpos (c a 0)) := by
      rw [hy_step j a 0 (by omega)]; exact ⟨_, rfl⟩
    refine (mem_localUnstableSet_iff_chartCoordS_eq (hh (c a 0)).1 hj hj1).mpr ?_
    rw [hy_step j a 0 (by omega), chartCoordS_apply, realEquivEuclideanOne_apply]
  have hM_comm : L * k' = M := Nat.mul_comm L k'
  have hbot_match : ∀ (i : ℕ) (hi : i ≤ L), ∀ᶠ j in Filter.atTop,
      y j (i * k') 0 ∈ localUnstableSet f ε (p j ⟨i, by omega⟩) := by
    intro i hi
    induction i with
    | zero =>
      exact Filter.Eventually.of_forall fun j ↦ by
        simp only [zero_mul, hy_zero]; exact localUnstableSet_self hε (p j 0)
    | succ i ihi =>
      have hiL : i < L := by omega
      let fi : Fin L := ⟨i, hiL⟩
      -- Every `v (i * k' + r) 0` for `r ≤ k'` lies in `Set.range (h_step fi)`.
      have hv_in_hi : ∀ r : Fin (k' + 1), v (i * k' + r.1) 0 ∈ Set.range (h_step fi) := by
        intro ⟨r, hr⟩
        have ha_le : i * k' + r ≤ M := by
          have h1 : i * k' + r ≤ (i + 1) * k' := by nlinarith
          have h2 : (i + 1) * k' ≤ L * k' := Nat.mul_le_mul_right k' hi
          omega
        rw [hv_bot (i * k' + r) ha_le]
        have hMcast : (M : ℝ) = (k' : ℝ) * (L : ℝ) := Nat.cast_mul k' L
        have hk'_real : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : (i : ℝ) / (L : ℝ) ≤ ((i * k' + r : ℕ) : ℝ) / (M : ℝ) := by
          rw [hMcast, div_le_div_iff₀ hL_pos (mul_pos hk'_real hL_pos)]
          push_cast; nlinarith [hL_pos]
        have h2 : ((i * k' + r : ℕ) : ℝ) / (M : ℝ) ≤ ((i : ℝ) + 1) / (L : ℝ) := by
          rw [hMcast, div_le_div_iff₀ (mul_pos hk'_real hL_pos) hL_pos]
          have hr_le : (r : ℝ) ≤ (k' : ℝ) := Nat.cast_le.mpr (by omega)
          push_cast; nlinarith [hL_pos]
        have hαeq := congrArg Subtype.val (hα_piece fi h1 h2)
        change (α (((i * k' + r : ℕ) : ℝ) / (M : ℝ))).1 ∈ Set.range (h_step fi)
        rw [hαeq]
        exact (hseg_prop fi).2.1 _
      have hy_in_hi : ∀ r : Fin (k' + 1), ∀ᶠ j in Filter.atTop,
          y j (i * k' + r.1) 0 ∈ Set.range (h_step fi) := fun r ↦ by
        have ha_le : i * k' + r.1 ≤ M := by
          have h1 : i * k' + r.1 ≤ (i + 1) * k' := by nlinarith [r.2]
          have h2 : (i + 1) * k' ≤ L * k' := Nat.mul_le_mul_right k' hi
          omega
        exact (hy_lim (i * k' + r.1) ha_le 0 (Nat.zero_le M)).eventually
          ((hh_step fi).1.isOpen_range.mem_nhds (hv_in_hi r))
      filter_upwards [ihi hiL.le, Filter.eventually_all.mpr hbot_step,
        Filter.eventually_all.mpr hy_in_hi] with j hj_ih hj_step hj_in
      have hconst_r : ∀ r : ℕ, r ≤ k' →
          chartCoordS (h_step fi) (hh_step fi).1 (y j (i * k' + r) 0) =
            chartCoordS (h_step fi) (hh_step fi).1 (y j (i * k') 0) := by
        intro r hr
        induction r with
        | zero => rfl
        | succ r ihr =>
          have ha_lt : i * k' + r < M := by
            have h1 : i * k' + r < (i + 1) * k' := by nlinarith
            have h2 : (i + 1) * k' ≤ L * k' := Nat.mul_le_mul_right k' hi
            omega
          have heq := (mem_localUnstableSet_iff_chartCoordS_eq (hh_step fi)
            (hj_in ⟨r, by omega⟩) (hj_in ⟨r + 1, by omega⟩)).mp
              (hj_step ⟨i * k' + r, ha_lt⟩)
          exact heq.symm.trans (ihr (by omega))
      have hseg_eq : chartCoordS (h_step fi) (hh_step fi).1 (y j ((i + 1) * k') 0) =
          chartCoordS (h_step fi) (hh_step fi).1 (y j (i * k') 0) := by
        have h1 := hconst_r k' le_rfl
        rwa [show i * k' + k' = (i + 1) * k' by ring] at h1
      have hstart_eq : chartCoordS (h_step fi) (hh_step fi).1 (p j ⟨i, by omega⟩) =
          chartCoordS (h_step fi) (hh_step fi).1 (y j (i * k') 0) :=
        (mem_localUnstableSet_iff_chartCoordS_eq (hh_step fi)
          (hp_in j fi).1 (hj_in ⟨0, by omega⟩)).mp hj_ih
      have hend_in : y j ((i + 1) * k') 0 ∈ Set.range (h_step fi) := by
        simpa [show i * k' + k' = (i + 1) * k' by ring] using hj_in ⟨k', Nat.lt_succ_self k'⟩
      exact (mem_localUnstableSet_iff_chartCoordS_eq (hh_step fi) (hp_in j fi).2 hend_in).mpr
        ((hp_eq j fi).symm.trans (hstart_eq.trans hseg_eq.symm))
  -- Step 10: Contradiction at `(M, 0)`: `chartCoordS h₀ (p j 0) = chartCoordS h₀ (p j L)`.
  have hpL_in : ∀ᶠ j in Filter.atTop, p j ⟨L, Nat.lt_succ_self L⟩ ∈ Set.range h₀ :=
    (hp_lim ⟨L, Nat.lt_succ_self L⟩).eventually
      (hh₀.1.isOpen_range.mem_nhds (by rw [← hq_closed]; exact hx₀_h₀))
  have hyM0_in : ∀ᶠ j in Filter.atTop, y j M 0 ∈ Set.range h₀ :=
    (hy_lim M le_rfl 0 (Nat.zero_le M)).eventually
      (hh₀.1.isOpen_range.mem_nhds (by rw [hv_right]; exact hx₀_h₀))
  have hcontra : ∀ᶠ (j : ℕ) in Filter.atTop, False := by
    filter_upwards [hright_eq, hbot_match L le_rfl, hpL_in, hyM0_in] with j hj_r hj_b hj_pL hj_yM
    have hM_eq : L * k' = M := Nat.mul_comm L k'
    rw [hM_eq] at hj_b
    have heqL : chartCoordS h₀ hh₀.1 (p j ⟨L, Nat.lt_succ_self L⟩) =
        chartCoordS h₀ hh₀.1 (y j M 0) :=
      (mem_localUnstableSet_iff_chartCoordS_eq hh₀ hj_pL hj_yM).mp hj_b
    exact hp_ne j (hj_r.symm.trans heqL.symm)
  exact hcontra.exists.choose_spec

end TrivialHolonomy

end Dynamics
