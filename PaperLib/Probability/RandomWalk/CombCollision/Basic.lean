module

public import PaperLib.Probability.RandomWalk.GraphGreenKernel
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Infinite Collision Property and Comb Graphs

Defines the infinite collision property for simple random walks on locally finite connected simple
graphs (`SimpleGraph.HasInfiniteCollisionProperty`), together with the two-sided comb graph
`SimpleGraph.combGraph` on $\mathbb{Z}$ and the first-quadrant comb graph
`SimpleGraph.halfCombGraph` on $\mathbb{N}$:

1. **Infinite collision property**: For a locally finite graph `G : SimpleGraph V` on a countable
   vertex type, `G.HasInfiniteCollisionProperty` states that for any two starting vertices `u, u'`
   joined by a walk of even length (in particular `u = u'`, and any same-parity pair on a bipartite
   graph), two independent simple random walks started at `u` and `u'` collide at the same vertex
   at the same time infinitely often almost surely. We prove same-start specialization and
   invariance under graph isomorphism (`SimpleGraph.Iso.hasInfiniteCollisionProperty_iff`).
2. **Two-sided and one-sided comb graphs**: `SimpleGraph.combGraph f` (`f : ℤ → ℕ`) and
   `SimpleGraph.halfCombGraph f` (`f : ℕ → ℕ`), with explicit neighbor finsets, `LocallyFinite`,
   `Connected`, `IsTree`, degree bounds (`1 ≤ degree ≤ 4` and `1 ≤ degree ≤ 3`), bipartiteness,
   and running-maximum envelopes `combRunningMax` and `halfCombRunningMax`.
3. **Non-vacuity witnesses**: Graph isomorphisms `halfCombGraph (fun _ ↦ 0) ≃g hasse ℕ` and
   `combGraph (fun _ ↦ 0) ≃g hasse ℤ` when tooth heights vanish, plus unbounded-tooth combs.

## Main declarations

* `SimpleGraph.HasInfiniteCollisionProperty`, `SimpleGraph.HasInfiniteCollisionPropertyAt`,
  `SimpleGraph.hasInfiniteCollisionProperty_def`, `SimpleGraph.hasInfiniteCollisionProperty_iff`,
  `SimpleGraph.HasInfiniteCollisionProperty.at_vertex`,
  `SimpleGraph.Iso.hasInfiniteCollisionProperty_iff`.
* `SimpleGraph.CombVertex`, `SimpleGraph.combGraph`, `SimpleGraph.combGraph_adj`,
  `SimpleGraph.combRunningMax`, `SimpleGraph.combRunningMax_pos`,
  `SimpleGraph.le_combRunningMax`.
* `SimpleGraph.HalfCombVertex`, `SimpleGraph.halfCombGraph`, `SimpleGraph.halfCombGraph_adj`,
  `SimpleGraph.halfCombRunningMax`, `SimpleGraph.halfCombRunningMax_pos`,
  `SimpleGraph.le_halfCombRunningMax`.
* `SimpleGraph.connected_combGraph`, `SimpleGraph.isTree_combGraph`,
  `SimpleGraph.connected_halfCombGraph`, `SimpleGraph.isTree_halfCombGraph`,
  `SimpleGraph.halfCombGraphZeroIsoHasse`, `SimpleGraph.combGraphZeroIsoHasse`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Set
open scoped BigOperators ENNReal Finset

namespace SimpleGraph

/-! ### 1. Infinite Collision Property on Locally Finite Graphs -/

section InfiniteCollision

variable {V : Type*} (G : SimpleGraph V)

/-- Two vertices `u` and `u'` in `G` have the **same walk parity** if there exists a walk of even
length between them (equivalently, on a connected bipartite graph, they lie in the same bipartition
class; in particular `u = u'` always has a walk of length `0`). -/
def SameWalkParity (u u' : V) : Prop :=
  ∃ w : G.Walk u u', Even w.length

/-- Definitional unfolding of `SimpleGraph.SameWalkParity`. -/
theorem sameWalkParity_def (u u' : V) :
    G.SameWalkParity u u' ↔ ∃ w : G.Walk u u', Even w.length := Iff.rfl

@[simp]
theorem sameWalkParity_self (u : V) : G.SameWalkParity u u :=
  ⟨Walk.nil, Even.zero⟩

theorem SameWalkParity.symm {u u' : V} (h : G.SameWalkParity u u') :
    G.SameWalkParity u' u := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w.reverse, by simpa [Walk.length_reverse] using hw⟩

theorem SameWalkParity.trans {u v w : V} (h1 : G.SameWalkParity u v)
    (h2 : G.SameWalkParity v w) : G.SameWalkParity u w := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  exact ⟨p.append q, by simpa [Walk.length_append] using hp.add hq⟩

variable [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] [G.LocallyFinite]

/-- A locally finite graph `G` has the **infinite collision property** if for any two starting
vertices `u, u'` of the same walk parity, two independent simple random walks started at `u` and
`u'` occupy the same vertex simultaneously infinitely often almost surely. -/
def HasInfiniteCollisionProperty : Prop :=
  ∀ u u' : V, G.SameWalkParity u u' →
    ∀ᵐ p ∂((pathLaw G.srwMatrix u).prod (pathLaw G.srwMatrix u')),
      {n : ℕ | p.1 n = p.2 n}.Infinite

/-- Definitional unfolding of `SimpleGraph.HasInfiniteCollisionProperty`. -/
theorem hasInfiniteCollisionProperty_def :
    G.HasInfiniteCollisionProperty ↔
      ∀ u u' : V, G.SameWalkParity u u' →
        ∀ᵐ p ∂((pathLaw G.srwMatrix u).prod (pathLaw G.srwMatrix u')),
          {n : ℕ | p.1 n = p.2 n}.Infinite := Iff.rfl

/-- Characterization of `SimpleGraph.HasInfiniteCollisionProperty` via `Filter.frequently_atTop`. -/
@[simp, grind =]
theorem hasInfiniteCollisionProperty_iff :
    G.HasInfiniteCollisionProperty ↔
      ∀ u u' : V, G.SameWalkParity u u' →
        ∀ᵐ p ∂((pathLaw G.srwMatrix u).prod (pathLaw G.srwMatrix u')),
          ∃ᶠ n in atTop, p.1 n = p.2 n := by
  simp only [hasInfiniteCollisionProperty_def, Nat.frequently_atTop_iff_infinite]

/-- A locally finite graph `G` has the **infinite collision property from `u`** if two independent
simple random walks started at `u` collide infinitely often almost surely. -/
def HasInfiniteCollisionPropertyAt (u : V) : Prop :=
  ∀ᵐ p ∂((pathLaw G.srwMatrix u).prod (pathLaw G.srwMatrix u)),
    {n : ℕ | p.1 n = p.2 n}.Infinite

/-- Definitional unfolding of `SimpleGraph.HasInfiniteCollisionPropertyAt`. -/
theorem hasInfiniteCollisionPropertyAt_def (u : V) :
    G.HasInfiniteCollisionPropertyAt u ↔
      ∀ᵐ p ∂((pathLaw G.srwMatrix u).prod (pathLaw G.srwMatrix u)),
        {n : ℕ | p.1 n = p.2 n}.Infinite := Iff.rfl

/-- The global infinite collision property implies the same-start infinite collision property at
every vertex `u`. -/
theorem HasInfiniteCollisionProperty.at_vertex (h : G.HasInfiniteCollisionProperty) (u : V) :
    G.HasInfiniteCollisionPropertyAt u :=
  h u u (G.sameWalkParity_self u)

end InfiniteCollision

section IsoTransport

private lemma srwMatrix_iso_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) (x y : V) :
    H.srwMatrix (e x) (e y) = G.srwMatrix x y := by
  classical
  rw [H.srwMatrix_def, G.srwMatrix_def, e.map_rel_iff, e.degree_eq x]

private lemma pathLaw_srwMatrix_iso {V W : Type*} [Countable V] [Countable W]
    [MeasurableSpace V] [MeasurableSpace W] [MeasurableSingletonClass V]
    [MeasurableSingletonClass W] {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) (hdegG : ∀ v : V, 0 < G.degree v)
    (u : V) :
    (pathLaw G.srwMatrix u).map (fun ω n ↦ e (ω n)) = pathLaw H.srwMatrix (e u) := by
  have hdegH : ∀ w : W, 0 < H.degree w := fun w ↦ by
    simpa [e.degree_eq (e.symm w)] using hdegG (e.symm w)
  have hstG := G.isStochasticMatrix_srwMatrix hdegG
  have hstH := H.isStochasticMatrix_srwMatrix hdegH
  let _ := isMarkovKernel_transitionKernelOfMatrix hstG
  let _ := isMarkovKernel_transitionKernelOfMatrix hstH
  have hpG := pathLaw_eq_markovChainLaw hstG u
  have hpH := pathLaw_eq_markovChainLaw hstH (e u)
  have hemeas : Measurable (e : V → W) := measurable_of_countable (e : V → W)
  have hdirac : Measure.dirac (e u) = (Measure.dirac u).map (e : V → W) :=
    (Measure.map_dirac' hemeas u).symm
  rw [hpG, hpH, hdirac]
  refine Measure.markovChainLaw_map_comp (Measure.dirac u)
    (transitionKernelOfMatrix G.srwMatrix) (transitionKernelOfMatrix H.srwMatrix)
    hemeas fun x ↦ Measure.ext_of_singleton fun w ↦ ?_
  rw [Measure.map_apply hemeas (measurableSet_singleton w)]
  have hpre : (e : V → W) ⁻¹' {w} = {e.symm w} := by
    ext v; simp [e.eq_symm_apply]
  rw [hpre, transitionKernelOfMatrix_apply_singleton, transitionKernelOfMatrix_apply_singleton]
  have h1 := srwMatrix_iso_apply e x (e.symm w)
  rw [e.apply_symm_apply] at h1
  rw [h1]

private lemma iso_hasInfiniteCollisionProperty_imp {V W : Type*} [Countable V] [Countable W]
    [MeasurableSpace V] [MeasurableSpace W] [MeasurableSingletonClass V]
    [MeasurableSingletonClass W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [G₁.LocallyFinite] [G₂.LocallyFinite] (e₁ : G₁ ≃g G₂) (hdeg₁ : ∀ v : V, 0 < G₁.degree v)
    (hG₁ : G₁.HasInfiniteCollisionProperty) : G₂.HasInfiniteCollisionProperty := by
  intro u₂ u₂' ⟨w₂, hw₂⟩
  have hw₁ : G₁.SameWalkParity (e₁.symm u₂) (e₁.symm u₂') := by
    refine ⟨w₂.map e₁.symm.toHom, ?_⟩
    simpa using hw₂
  have h1 := hG₁ (e₁.symm u₂) (e₁.symm u₂') hw₁
  let φ : (ℕ → V) → (ℕ → W) := fun ω n ↦ e₁ (ω n)
  have hφ : Measurable φ := measurable_pi_iff.mpr fun n ↦
    (measurable_of_countable e₁.toFun).comp (measurable_pi_apply n)
  have hst₁ := G₁.isStochasticMatrix_srwMatrix hdeg₁
  let _ := isMarkovKernel_transitionKernelOfMatrix hst₁
  let _ : IsProbabilityMeasure (pathLaw G₁.srwMatrix (e₁.symm u₂)) := by
    rw [pathLaw_eq_markovChainLaw hst₁]; infer_instance
  let _ : IsProbabilityMeasure (pathLaw G₁.srwMatrix (e₁.symm u₂')) := by
    rw [pathLaw_eq_markovChainLaw hst₁]; infer_instance
  have hmap : ((pathLaw G₁.srwMatrix (e₁.symm u₂)).prod
      (pathLaw G₁.srwMatrix (e₁.symm u₂'))).map (Prod.map φ φ) =
      (pathLaw G₂.srwMatrix u₂).prod (pathLaw G₂.srwMatrix u₂') := by
    have hp1 : (pathLaw G₁.srwMatrix (e₁.symm u₂)).map φ = pathLaw G₂.srwMatrix u₂ := by
      simpa [φ, e₁.apply_symm_apply] using pathLaw_srwMatrix_iso e₁ hdeg₁ (e₁.symm u₂)
    have hp2 : (pathLaw G₁.srwMatrix (e₁.symm u₂')).map φ = pathLaw G₂.srwMatrix u₂' := by
      simpa [φ, e₁.apply_symm_apply] using pathLaw_srwMatrix_iso e₁ hdeg₁ (e₁.symm u₂')
    rw [← Measure.map_prod_map (pathLaw G₁.srwMatrix (e₁.symm u₂))
      (pathLaw G₁.srwMatrix (e₁.symm u₂')) hφ hφ, hp1, hp2]
  have hmeas_eq : ∀ n : ℕ, MeasurableSet {p : (ℕ → W) × (ℕ → W) | p.1 n = p.2 n} := by
    intro n
    have hset : {p : (ℕ → W) × (ℕ → W) | p.1 n = p.2 n} =
        ⋃ w : W, ((fun p : (ℕ → W) × (ℕ → W) ↦ p.1 n) ⁻¹' {w} ∩
          (fun p : (ℕ → W) × (ℕ → W) ↦ p.2 n) ⁻¹' {w}) := by
      ext p
      simp [Set.mem_iUnion, eq_comm]
    rw [hset]
    exact MeasurableSet.iUnion fun w ↦
      ((measurable_pi_apply n).comp measurable_fst (MeasurableSet.singleton w)).inter
        ((measurable_pi_apply n).comp measurable_snd (MeasurableSet.singleton w))
  have hmeas_inf : MeasurableSet {p : (ℕ → W) × (ℕ → W) | {n : ℕ | p.1 n = p.2 n}.Infinite} := by
    have hset : {p : (ℕ → W) × (ℕ → W) | {n : ℕ | p.1 n = p.2 n}.Infinite} =
        ⋂ N : ℕ, ⋃ n ≥ N, {p : (ℕ → W) × (ℕ → W) | p.1 n = p.2 n} := by
      ext p
      dsimp only [Set.mem_ofPred_eq]
      rw [← Nat.frequently_atTop_iff_infinite (p := fun n ↦ p.1 n = p.2 n), Filter.frequently_atTop]
      simp [Set.mem_iInter, Set.mem_iUnion]
    rw [hset]
    exact MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun n ↦
      MeasurableSet.iUnion fun _ ↦ hmeas_eq n
  rw [← hmap, ae_map_iff (hφ.prodMap hφ).aemeasurable hmeas_inf]
  filter_upwards [h1] with _ hp
  refine hp.mono fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, φ] at hn ⊢
  exact congrArg e₁ hn

/-- Graph isomorphisms preserve `SimpleGraph.HasInfiniteCollisionProperty`. -/
theorem Iso.hasInfiniteCollisionProperty_iff {V W : Type*} [Countable V] [Countable W]
    [MeasurableSpace V] [MeasurableSpace W] [MeasurableSingletonClass V]
    [MeasurableSingletonClass W] {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) (hdegG : ∀ v : V, 0 < G.degree v) :
    G.HasInfiniteCollisionProperty ↔ H.HasInfiniteCollisionProperty :=
  ⟨iso_hasInfiniteCollisionProperty_imp e hdegG,
    iso_hasInfiniteCollisionProperty_imp e.symm (fun w ↦ by
      simpa [e.degree_eq (e.symm w)] using hdegG (e.symm w))⟩

end IsoTransport

/-! ### 2. General Acyclicity Criterion via Height Function -/

section AcyclicCriterion

/-- If a graph `G` admits a height function `h : V → ℕ` such that every edge joins vertices of
distinct heights and every vertex has at most one neighbor of strictly smaller height, then `G` is
acyclic. -/
theorem isAcyclic_of_height_unique_pred {V : Type*} (G : SimpleGraph V) (h : V → ℕ)
    (hne : ∀ {u v}, G.Adj u v → h u ≠ h v)
    (huniq : ∀ u v₁ v₂, G.Adj u v₁ → G.Adj u v₂ → h v₁ < h u → h v₂ < h u → v₁ = v₂) :
    G.IsAcyclic := by
  classical
  intro v c hc
  have hne_supp : c.support.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := c.support_nonempty
    exact ⟨x, List.mem_toFinset.mpr hx⟩
  obtain ⟨w, hw, hmax⟩ := c.support.toFinset.exists_max_image h hne_supp
  rw [List.mem_toFinset] at hw
  set c' := c.rotate w hw
  have hc' : c'.IsCycle := hc.rotate hw
  have hne_nil : ¬ c'.Nil := hc'.not_nil
  have hadj1 : G.Adj w c'.snd := c'.adj_snd hne_nil
  have hadj2 : G.Adj w c'.penultimate := (c'.adj_penultimate hne_nil).symm
  have hlen3 : 3 ≤ c'.length := hc'.three_le_length
  have hrot := @List.IsRotated.mem_iff V _ _ (c.support_rotate w hw)
  have hmem1 : c'.snd ∈ c.support.toFinset :=
    List.mem_toFinset.mpr (List.mem_of_mem_tail (hrot.mp
      (c'.getVert_mem_tail_support (by omega) (by omega))))
  have hmem2 : c'.penultimate ∈ c.support.toFinset :=
    List.mem_toFinset.mpr (List.mem_of_mem_tail (hrot.mp
      (c'.getVert_mem_tail_support (by omega) (by omega))))
  have hlt1 : h c'.snd < h w := lt_of_le_of_ne (hmax _ hmem1) (hne hadj1).symm
  have hlt2 : h c'.penultimate < h w := lt_of_le_of_ne (hmax _ hmem2) (hne hadj2).symm
  exact hc'.snd_ne_penultimate (huniq w c'.snd c'.penultimate hadj1 hadj2 hlt1 hlt2)

end AcyclicCriterion

/-! ### 3. Two-Sided Comb Graph `Comb(ℤ, f)` -/

section CombGraph

/-- Vertex type of the two-sided comb graph `Comb(ℤ, f)`:
`{(x, y) ∈ ℤ × ℤ | -(f x : ℤ) ≤ y ∧ y ≤ f x}`. -/
abbrev CombVertex (f : ℤ → ℕ) : Type :=
  {p : ℤ × ℤ // -(f p.1 : ℤ) ≤ p.2 ∧ p.2 ≤ (f p.1 : ℤ)}

/-- Canonical origin vertex `(0, 0)` of `CombVertex f`. -/
def combOrigin (f : ℤ → ℕ) : CombVertex f :=
  ⟨(0, 0), by simp, by simp⟩

@[simp, grind =]
theorem combOrigin_val (f : ℤ → ℕ) : (combOrigin f).1 = (0, 0) := rfl

/-- Adjacency relation on `CombVertex f`: vertical steps `(x, y) ~ (x, y ± 1)` inside each tooth,
and horizontal backbone steps `(x, 0) ~ (x ± 1, 0)`. -/
def combGraph (f : ℤ → ℕ) : SimpleGraph (CombVertex f) where
  Adj u v :=
    (u.1.1 = v.1.1 ∧ Int.natAbs (u.1.2 - v.1.2) = 1) ∨
      (u.1.2 = 0 ∧ v.1.2 = 0 ∧ Int.natAbs (u.1.1 - v.1.1) = 1)
  symm := ⟨by
    rintro u v (⟨hx, hy⟩ | ⟨hu, hv, hx⟩)
    · exact Or.inl ⟨hx.symm, by omega⟩
    · exact Or.inr ⟨hv, hu, by omega⟩⟩
  loopless := ⟨by
    rintro u (⟨_, hy⟩ | ⟨_, _, hx⟩) <;> omega⟩

/-- Adjacency characterization in `SimpleGraph.combGraph f`. -/
@[simp, grind =]
theorem combGraph_adj {f : ℤ → ℕ} {u v : CombVertex f} :
    (combGraph f).Adj u v ↔
      (u.1.1 = v.1.1 ∧ Int.natAbs (u.1.2 - v.1.2) = 1) ∨
        (u.1.2 = 0 ∧ v.1.2 = 0 ∧ Int.natAbs (u.1.1 - v.1.1) = 1) := Iff.rfl

instance (f : ℤ → ℕ) (u v : CombVertex f) : Decidable ((combGraph f).Adj u v) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Optional constructor for `CombVertex f` from a pair of integers `(x, y)`. -/
def toCombVertex? (f : ℤ → ℕ) (p : ℤ × ℤ) : Option (CombVertex f) :=
  if h : -(f p.1 : ℤ) ≤ p.2 ∧ p.2 ≤ (f p.1 : ℤ) then some ⟨p, h⟩ else none

private lemma toCombVertex?_some_iff (f : ℤ → ℕ) (p : ℤ × ℤ) (v : CombVertex f) :
    toCombVertex? f p = some v ↔ v.1 = p := by
  dsimp [toCombVertex?]
  split_ifs with h
  · exact ⟨fun h1 ↦ (Option.some.inj h1) ▸ rfl,
      fun h1 ↦ congrArg some (Subtype.ext h1.symm)⟩
  · exact ⟨fun h1 ↦ by simp at h1, fun h1 ↦ absurd (h1 ▸ v.2) h⟩

/-- Explicit finite neighbor list for `SimpleGraph.combGraph f`. -/
def combNeighborFinset (f : ℤ → ℕ) (u : CombVertex f) : Finset (CombVertex f) :=
  ([(u.1.1, u.1.2 + 1), (u.1.1, u.1.2 - 1), (u.1.1 + 1, 0), (u.1.1 - 1, 0)].filterMap
    (toCombVertex? f)).toFinset.filter (fun v ↦ (combGraph f).Adj u v)

/-- Membership in `SimpleGraph.combNeighborFinset` characterizes adjacency in `combGraph f`. -/
lemma mem_combNeighborFinset (f : ℤ → ℕ) (u v : CombVertex f) :
    v ∈ combNeighborFinset f u ↔ (combGraph f).Adj u v := by
  rw [combNeighborFinset, Finset.mem_filter, List.mem_toFinset, List.mem_filterMap,
    and_iff_right_iff_imp]
  intro hadj
  rcases hadj with ⟨hx, hy⟩ | ⟨hu, hv, hx⟩
  · have hcases : v.1.2 = u.1.2 + 1 ∨ v.1.2 = u.1.2 - 1 := by omega
    rcases hcases with h1 | h1
    · exact ⟨(u.1.1, u.1.2 + 1), by simp, (toCombVertex?_some_iff f _ v).mpr (Prod.ext hx.symm h1)⟩
    · exact ⟨(u.1.1, u.1.2 - 1), by simp, (toCombVertex?_some_iff f _ v).mpr (Prod.ext hx.symm h1)⟩
  · have hcases : v.1.1 = u.1.1 + 1 ∨ v.1.1 = u.1.1 - 1 := by omega
    rcases hcases with h1 | h1
    · exact ⟨(u.1.1 + 1, 0), by simp, (toCombVertex?_some_iff f _ v).mpr (Prod.ext h1 hv)⟩
    · exact ⟨(u.1.1 - 1, 0), by simp, (toCombVertex?_some_iff f _ v).mpr (Prod.ext h1 hv)⟩

instance (f : ℤ → ℕ) : (combGraph f).LocallyFinite :=
  fun u ↦ Fintype.ofFinset (combNeighborFinset f u) (mem_combNeighborFinset f u)

/-- Every vertex in `combGraph f` has positive degree (`1 ≤ degree`). -/
theorem combGraph_degree_pos (f : ℤ → ℕ) (u : CombVertex f) :
    0 < (combGraph f).degree u := by
  by_cases hy : u.1.2 = 0
  · let v : CombVertex f := ⟨(u.1.1 + 1, 0), by simp, by simp⟩
    have hadj : (combGraph f).Adj u v := Or.inr ⟨hy, rfl, by dsimp [v]; omega⟩
    exact hadj.degree_pos_left
  · by_cases hypos : 0 < u.1.2
    · let v : CombVertex f := ⟨(u.1.1, u.1.2 - 1), by dsimp; omega, by dsimp; have := u.2.2; omega⟩
      have hadj : (combGraph f).Adj u v := Or.inl ⟨rfl, by dsimp [v]; omega⟩
      exact hadj.degree_pos_left
    · let v : CombVertex f := ⟨(u.1.1, u.1.2 + 1), by dsimp; have := u.2.1; omega, by dsimp; omega⟩
      have hadj : (combGraph f).Adj u v := Or.inl ⟨rfl, by dsimp [v]; omega⟩
      exact hadj.degree_pos_left

/-- Every vertex in `combGraph f` has degree at most `4`. -/
theorem combGraph_degree_le (f : ℤ → ℕ) (u : CombVertex f) :
    (combGraph f).degree u ≤ 4 := by
  rw [← card_neighborFinset_eq_degree]
  have hsub : (combGraph f).neighborFinset u ⊆ combNeighborFinset f u := fun v hv ↦
    (mem_combNeighborFinset f u v).mpr ((mem_neighborFinset _ u v).mp hv)
  calc ((combGraph f).neighborFinset u).card
      ≤ (combNeighborFinset f u).card := Finset.card_le_card hsub
    _ ≤ ([(u.1.1, u.1.2 + 1), (u.1.1, u.1.2 - 1), (u.1.1 + 1, 0), (u.1.1 - 1, 0)].filterMap
          (toCombVertex? f)).toFinset.card := Finset.card_filter_le _ _
    _ ≤ ([(u.1.1, u.1.2 + 1), (u.1.1, u.1.2 - 1), (u.1.1 + 1, 0), (u.1.1 - 1, 0)].filterMap
          (toCombVertex? f)).length := List.toFinset_card_le _
    _ ≤ 4 := (List.length_filterMap_le (toCombVertex? f)
        [(u.1.1, u.1.2 + 1), (u.1.1, u.1.2 - 1), (u.1.1 + 1, 0), (u.1.1 - 1, 0)]).trans
        (by simp)

/-- `SimpleGraph.combGraph f` is connected for every `f : ℤ → ℕ`. -/
theorem connected_combGraph (f : ℤ → ℕ) : (combGraph f).Connected := by
  refine (connected_iff _).mpr ⟨?_, ⟨combOrigin f⟩⟩
  have h0 : ∀ u : CombVertex f, (combGraph f).Reachable (combOrigin f) u := by
    intro u
    have hspine : ∀ x : ℤ,
        (combGraph f).Reachable (combOrigin f) ⟨(x, 0), by simp, by simp⟩ := by
      intro x
      refine Int.induction_on x (.refl _) (fun k ih ↦ ?_) (fun k ih ↦ ?_)
      · exact ih.trans (Adj.reachable (Or.inr ⟨rfl, rfl, by dsimp; omega⟩))
      · exact ih.trans (Adj.reachable (Or.inr ⟨rfl, rfl, by dsimp; omega⟩))
    have htooth_pos : ∀ (x : ℤ) (n : ℕ) (hn : (n : ℤ) ≤ (f x : ℤ)),
        (combGraph f).Reachable ⟨(x, 0), by simp, by simp⟩
          ⟨(x, n), by dsimp; omega, hn⟩ := by
      intro x n hn
      induction n with
      | zero => exact .refl _
      | succ n ih =>
        have h1 : (n : ℤ) ≤ (f x : ℤ) := by omega
        exact (ih h1).trans (Adj.reachable (Or.inl ⟨rfl, by dsimp; omega⟩))
    have htooth_neg : ∀ (x : ℤ) (n : ℕ) (hn : -(f x : ℤ) ≤ -(n : ℤ)),
        (combGraph f).Reachable ⟨(x, 0), by simp, by simp⟩
          ⟨(x, -(n : ℤ)), hn, by dsimp; omega⟩ := by
      intro x n hn
      induction n with
      | zero => exact .refl _
      | succ n ih =>
        have h1 : -(f x : ℤ) ≤ -(n : ℤ) := by omega
        exact (ih h1).trans (Adj.reachable (Or.inl ⟨rfl, by dsimp; omega⟩))
    have hu1 : -(f u.1.1 : ℤ) ≤ u.1.2 := u.2.1
    have hu2 : u.1.2 ≤ (f u.1.1 : ℤ) := u.2.2
    rcases le_total 0 u.1.2 with hy0 | hy0
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hy0
      have hu_eq : u = ⟨(u.1.1, (n : ℤ)), by dsimp; omega, by dsimp; omega⟩ := by
        apply Subtype.ext; exact Prod.ext rfl hn
      rw [hu_eq]
      exact (hspine u.1.1).trans (htooth_pos u.1.1 n (by omega))
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hy0)
      have hy_eq : u.1.2 = -(n : ℤ) := by omega
      have hu_eq : u = ⟨(u.1.1, -(n : ℤ)), by dsimp; omega, by dsimp; omega⟩ := by
        apply Subtype.ext; exact Prod.ext rfl hy_eq
      rw [hu_eq]
      exact (hspine u.1.1).trans (htooth_neg u.1.1 n (by omega))
  exact fun u v ↦ (h0 u).symm.trans (h0 v)

/-- `SimpleGraph.combGraph f` is a tree for every `f : ℤ → ℕ`. -/
theorem isTree_combGraph (f : ℤ → ℕ) : (combGraph f).IsTree := by
  refine ⟨connected_combGraph f, isAcyclic_of_height_unique_pred (combGraph f)
    (fun u ↦ u.1.1.natAbs + u.1.2.natAbs) ?_ ?_⟩
  · intro u v hadj
    rcases hadj with ⟨hx, hy⟩ | ⟨hu, hv, hx⟩ <;> omega
  · intro u v₁ v₂ h1 h2 hlt1 hlt2
    apply Subtype.ext
    rcases h1 with ⟨hx1, hy1⟩ | ⟨hu1, hv1, hx1⟩ <;>
      rcases h2 with ⟨hx2, hy2⟩ | ⟨hu2, hv2, hx2⟩ <;>
      ext <;> omega

/-- Walk-parity characterization in `SimpleGraph.combGraph f`: two vertices have a walk of even
length iff the sum of all four coordinates is even. -/
theorem combGraph_sameWalkParity_iff (f : ℤ → ℕ) (u u' : CombVertex f) :
    (combGraph f).SameWalkParity u u' ↔ Even (u.1.1 + u.1.2 + u'.1.1 + u'.1.2) := by
  have hwalk : ∀ {a b : CombVertex f} (w : (combGraph f).Walk a b),
      (w.length : ℤ) ≡ (b.1.1 + b.1.2) - (a.1.1 + a.1.2) [ZMOD 2] := by
    intro a b w
    induction w with
    | nil => simp
    | @cons x y z hxy _ ih =>
      rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
      have hstep : (1 : ℤ) ≡ (y.1.1 + y.1.2) - (x.1.1 + x.1.2) [ZMOD 2] := by
        rw [Int.modEq_iff_dvd]
        rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy, _⟩
        · have hcases : y.1.2 = x.1.2 + 1 ∨ y.1.2 = x.1.2 - 1 := by omega
          rcases hcases with h1 | h1
          · simp [hx, h1]
          · refine ⟨-1, ?_⟩; omega
        · have hcases : y.1.1 = x.1.1 + 1 ∨ y.1.1 = x.1.1 - 1 := by omega
          rcases hcases with h1 | h1
          · simp [hx, hy, h1]
          · refine ⟨-1, ?_⟩; omega
      have hsum := ih.add hstep
      have heq : (z.1.1 + z.1.2 - (y.1.1 + y.1.2)) + (y.1.1 + y.1.2 - (x.1.1 + x.1.2)) =
          z.1.1 + z.1.2 - (x.1.1 + x.1.2) := by ring
      rwa [heq] at hsum
  constructor
  · rintro ⟨w, hw⟩
    have hm := hwalk w
    rw [Int.modEq_iff_dvd] at hm
    obtain ⟨k, hk⟩ := hw
    have hdvd : (2 : ℤ) ∣ u.1.1 + u.1.2 + u'.1.1 + u'.1.2 := by
      obtain ⟨m, hm'⟩ := hm
      refine ⟨m + k + u.1.1 + u.1.2, ?_⟩
      omega
    exact even_iff_two_dvd.mpr hdvd
  · intro heven
    obtain ⟨w⟩ := connected_combGraph f u u'
    refine ⟨w, ?_⟩
    have hm := hwalk w
    rw [Int.modEq_iff_dvd] at hm
    obtain ⟨k, hk⟩ := even_iff_two_dvd.mp heven
    obtain ⟨m, hm'⟩ := hm
    have h2 : 2 ∣ w.length := by
      have hz : (2 : ℤ) ∣ (w.length : ℤ) := ⟨k - m - u.1.1 - u.1.2, by omega⟩
      exact Int.natCast_dvd_natCast.mp hz
    exact even_iff_two_dvd.mpr h2

/-- Running maximum envelope `f̃(n) = 1 ∨ max_{-n ≤ i ≤ n} f(i)` for `combGraph f`. -/
def combRunningMax (f : ℤ → ℕ) (n : ℕ) : ℕ :=
  max 1 ((Finset.Icc (-n : ℤ) n).sup f)

/-- Definitional unfolding of `SimpleGraph.combRunningMax`. -/
theorem combRunningMax_def (f : ℤ → ℕ) (n : ℕ) :
    combRunningMax f n = max 1 ((Finset.Icc (-n : ℤ) n).sup f) := rfl

/-- `SimpleGraph.combRunningMax f n` is strictly positive for all `n`. -/
@[simp]
theorem combRunningMax_pos (f : ℤ → ℕ) (n : ℕ) : 0 < combRunningMax f n :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- `SimpleGraph.combRunningMax f n` is at least `1`. -/
theorem one_le_combRunningMax (f : ℤ → ℕ) (n : ℕ) : 1 ≤ combRunningMax f n :=
  le_max_left _ _

/-- Any tooth height `f i` with `-n ≤ i ≤ n` is bounded above by `combRunningMax f n`. -/
theorem le_combRunningMax (f : ℤ → ℕ) {n : ℕ} {i : ℤ} (h1 : -n ≤ i) (h2 : i ≤ n) :
    f i ≤ combRunningMax f n :=
  (Finset.le_sup (f := f) (Finset.mem_Icc.mpr ⟨h1, h2⟩)).trans (le_max_right _ _)

/-- `SimpleGraph.combRunningMax f` is monotone in `n`. -/
theorem combRunningMax_mono (f : ℤ → ℕ) : Monotone (combRunningMax f) := by
  intro m n hmn
  refine max_le_max le_rfl (Finset.sup_mono ?_)
  intro i hi
  rw [Finset.mem_Icc] at hi ⊢
  omega

end CombGraph

/-! ### 4. First-Quadrant Comb Graph `Comb*(ℤ, f)` -/

section HalfCombGraph

/-- Vertex type of the first-quadrant comb graph `Comb*(ℤ, f)`:
`{(x, y) ∈ ℕ × ℕ | y ≤ f x}`. -/
abbrev HalfCombVertex (f : ℕ → ℕ) : Type :=
  {p : ℕ × ℕ // p.2 ≤ f p.1}

/-- Canonical origin vertex `(0, 0)` of `HalfCombVertex f`. -/
def halfCombOrigin (f : ℕ → ℕ) : HalfCombVertex f :=
  ⟨(0, 0), Nat.zero_le _⟩

@[simp, grind =]
theorem halfCombOrigin_val (f : ℕ → ℕ) : (halfCombOrigin f).1 = (0, 0) := rfl

/-- Adjacency relation on `HalfCombVertex f`: vertical steps `(x, y) ~ (x, y + 1)` along each
tooth and horizontal backbone steps `(x, 0) ~ (x + 1, 0)` along `ℕ × {0}`. -/
def halfCombGraph (f : ℕ → ℕ) : SimpleGraph (HalfCombVertex f) where
  Adj (u v : HalfCombVertex f) : Prop :=
    (u.1.1 = v.1.1 ∧ (u.1.2 + 1 = v.1.2 ∨ v.1.2 + 1 = u.1.2)) ∨
      (u.1.2 = 0 ∧ v.1.2 = 0 ∧ (u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1))
  symm := ⟨by
    rintro u v (⟨hx, hy⟩ | ⟨hu, hv, hx⟩)
    · exact Or.inl ⟨hx.symm, hy.symm⟩
    · exact Or.inr ⟨hv, hu, hx.symm⟩⟩
  loopless := ⟨by
    rintro u (⟨_, hy⟩ | ⟨_, _, hx⟩) <;> omega⟩

/-- Adjacency characterization in `SimpleGraph.halfCombGraph f`. -/
@[simp, grind =]
theorem halfCombGraph_adj {f : ℕ → ℕ} {u v : HalfCombVertex f} :
    (halfCombGraph f).Adj u v ↔
      (u.1.1 = v.1.1 ∧ (u.1.2 + 1 = v.1.2 ∨ v.1.2 + 1 = u.1.2)) ∨
        (u.1.2 = 0 ∧ v.1.2 = 0 ∧ (u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1)) := Iff.rfl

instance (f : ℕ → ℕ) (u v : HalfCombVertex f) : Decidable ((halfCombGraph f).Adj u v) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Optional constructor for `HalfCombVertex f` from a pair of natural numbers `(x, y)`. -/
def toHalfCombVertex? (f : ℕ → ℕ) (p : ℕ × ℕ) : Option (HalfCombVertex f) :=
  if h : p.2 ≤ f p.1 then some ⟨p, h⟩ else none

private lemma toHalfCombVertex?_some_iff (f : ℕ → ℕ) (p : ℕ × ℕ) (v : HalfCombVertex f) :
    toHalfCombVertex? f p = some v ↔ v.1 = p := by
  dsimp [toHalfCombVertex?]
  split_ifs with h
  · exact ⟨fun h1 ↦ (Option.some.inj h1) ▸ rfl,
      fun h1 ↦ congrArg some (Subtype.ext h1.symm)⟩
  · exact ⟨fun h1 ↦ by simp at h1, fun h1 ↦ absurd (h1 ▸ v.2) h⟩

/-- Explicit finite neighbor list for `SimpleGraph.halfCombGraph f`. -/
def halfCombNeighborFinset (f : ℕ → ℕ) (u : HalfCombVertex f) :
    Finset (HalfCombVertex f) :=
  ([(u.1.1, u.1.2 + 1), (u.1.1, u.1.2 - 1), (u.1.1 + 1, 0), (u.1.1 - 1, 0)].filterMap
    (toHalfCombVertex? f)).toFinset.filter (fun v ↦ (halfCombGraph f).Adj u v)

/-- Membership in `SimpleGraph.halfCombNeighborFinset` characterizes adjacency in
`halfCombGraph f`. -/
lemma mem_halfCombNeighborFinset (f : ℕ → ℕ) (u v : HalfCombVertex f) :
    v ∈ halfCombNeighborFinset f u ↔ (halfCombGraph f).Adj u v := by
  rw [halfCombNeighborFinset, Finset.mem_filter, List.mem_toFinset, List.mem_filterMap,
    and_iff_right_iff_imp]
  intro hadj
  rcases hadj with ⟨hx, hy | hy⟩ | ⟨hu, hv, hx | hx⟩
  · exact ⟨(u.1.1, u.1.2 + 1), by simp,
      (toHalfCombVertex?_some_iff f _ v).mpr (Prod.ext hx.symm hy.symm)⟩
  · have hsub : v.1.2 = u.1.2 - 1 := by omega
    exact ⟨(u.1.1, u.1.2 - 1), by simp,
      (toHalfCombVertex?_some_iff f _ v).mpr (Prod.ext hx.symm hsub)⟩
  · exact ⟨(u.1.1 + 1, 0), by simp,
      (toHalfCombVertex?_some_iff f _ v).mpr (Prod.ext hx.symm hv)⟩
  · have hsub : v.1.1 = u.1.1 - 1 := by omega
    exact ⟨(u.1.1 - 1, 0), by simp,
      (toHalfCombVertex?_some_iff f _ v).mpr (Prod.ext hsub hv)⟩

instance (f : ℕ → ℕ) : (halfCombGraph f).LocallyFinite :=
  fun u ↦ Fintype.ofFinset (halfCombNeighborFinset f u) (mem_halfCombNeighborFinset f u)

/-- Every vertex in `halfCombGraph f` has positive degree (`1 ≤ degree`). -/
theorem halfCombGraph_degree_pos (f : ℕ → ℕ) (u : HalfCombVertex f) :
    0 < (halfCombGraph f).degree u := by
  by_cases hy : u.1.2 = 0
  · let v : HalfCombVertex f := ⟨(u.1.1 + 1, 0), Nat.zero_le _⟩
    have hadj : (halfCombGraph f).Adj u v := Or.inr ⟨hy, rfl, Or.inl rfl⟩
    exact hadj.degree_pos_left
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hy
    have hk_le : k ≤ f u.1.1 := by have := u.2; omega
    let v : HalfCombVertex f := ⟨(u.1.1, k), hk_le⟩
    have hadj : (halfCombGraph f).Adj u v := Or.inl ⟨rfl, Or.inr hk.symm⟩
    exact hadj.degree_pos_left

/-- Every vertex in `halfCombGraph f` has degree at most `3`. -/
theorem halfCombGraph_degree_le (f : ℕ → ℕ) (u : HalfCombVertex f) :
    (halfCombGraph f).degree u ≤ 3 := by
  rw [← card_neighborFinset_eq_degree]
  let cands : List (ℕ × ℕ) :=
    if u.1.2 = 0 then [(u.1.1, u.1.2 + 1), (u.1.1 + 1, 0), (u.1.1 - 1, 0)]
    else [(u.1.1, u.1.2 + 1), (u.1.1, u.1.2 - 1)]
  have hcands_len : cands.length ≤ 3 := by
    dsimp [cands]
    split_ifs <;> simp
  have hsub : (halfCombGraph f).neighborFinset u ⊆
      (cands.filterMap (toHalfCombVertex? f)).toFinset := by
    intro v hv
    rw [mem_neighborFinset, halfCombGraph_adj] at hv
    rw [List.mem_toFinset, List.mem_filterMap]
    rcases hv with ⟨hx, hy | hy⟩ | ⟨hu, hv, hx | hx⟩
    · refine ⟨(u.1.1, u.1.2 + 1), ?_,
        (toHalfCombVertex?_some_iff f _ v).mpr (Prod.ext hx.symm hy.symm)⟩
      dsimp [cands]; split_ifs <;> simp
    · have hy0 : u.1.2 ≠ 0 := by omega
      have hsub : v.1.2 = u.1.2 - 1 := by omega
      refine ⟨(u.1.1, u.1.2 - 1), ?_,
        (toHalfCombVertex?_some_iff f _ v).mpr (Prod.ext hx.symm hsub)⟩
      simp [cands, hy0]
    · refine ⟨(u.1.1 + 1, 0), ?_,
        (toHalfCombVertex?_some_iff f _ v).mpr (Prod.ext hx.symm hv)⟩
      simp [cands, hu]
    · have hsub : v.1.1 = u.1.1 - 1 := by omega
      refine ⟨(u.1.1 - 1, 0), ?_,
        (toHalfCombVertex?_some_iff f _ v).mpr (Prod.ext hsub hv)⟩
      simp [cands, hu]
  calc ((halfCombGraph f).neighborFinset u).card
      ≤ (cands.filterMap (toHalfCombVertex? f)).toFinset.card := Finset.card_le_card hsub
    _ ≤ (cands.filterMap (toHalfCombVertex? f)).length := List.toFinset_card_le _
    _ ≤ cands.length := List.length_filterMap_le _ _
    _ ≤ 3 := hcands_len

/-- `SimpleGraph.halfCombGraph f` is connected for every `f : ℕ → ℕ`. -/
theorem connected_halfCombGraph (f : ℕ → ℕ) : (halfCombGraph f).Connected := by
  refine (connected_iff _).mpr ⟨?_, ⟨halfCombOrigin f⟩⟩
  have h0 : ∀ u : HalfCombVertex f, (halfCombGraph f).Reachable (halfCombOrigin f) u := by
    intro u
    have hspine : ∀ x : ℕ,
        (halfCombGraph f).Reachable (halfCombOrigin f) ⟨(x, 0), Nat.zero_le _⟩ := by
      intro x
      induction x with
      | zero => exact .refl _
      | succ x ih =>
        exact ih.trans
          (Adj.reachable (by rw [halfCombGraph_adj]; exact Or.inr ⟨rfl, rfl, Or.inl rfl⟩))
    have htooth : ∀ (x y : ℕ) (hy : y ≤ f x),
        (halfCombGraph f).Reachable ⟨(x, 0), Nat.zero_le _⟩ ⟨(x, y), hy⟩ := by
      intro x y hy
      induction y with
      | zero => exact .refl _
      | succ y ih =>
        exact (ih (Nat.le_of_succ_le hy)).trans
          (Adj.reachable (by rw [halfCombGraph_adj]; exact Or.inl ⟨rfl, Or.inl rfl⟩))
    exact (hspine u.1.1).trans (htooth u.1.1 u.1.2 u.2)
  exact fun u v ↦ (h0 u).symm.trans (h0 v)

/-- `SimpleGraph.halfCombGraph f` is a tree for every `f : ℕ → ℕ`. -/
theorem isTree_halfCombGraph (f : ℕ → ℕ) : (halfCombGraph f).IsTree := by
  refine ⟨connected_halfCombGraph f, isAcyclic_of_height_unique_pred (halfCombGraph f)
    (fun u ↦ u.1.1 + u.1.2) ?_ ?_⟩
  · intro u v hadj
    rw [halfCombGraph_adj] at hadj
    rcases hadj with ⟨hx, hy | hy⟩ | ⟨hu, hv, hx | hx⟩ <;> omega
  · intro u v₁ v₂ h1 h2 hlt1 hlt2
    rw [halfCombGraph_adj] at h1 h2
    apply Subtype.ext
    rcases h1 with ⟨hx1, hy1 | hy1⟩ | ⟨hu1, hv1, hx1 | hx1⟩ <;>
      rcases h2 with ⟨hx2, hy2 | hy2⟩ | ⟨hu2, hv2, hx2 | hx2⟩ <;>
      ext <;> omega

/-- Walk-parity characterization in `SimpleGraph.halfCombGraph f`: two vertices have a walk of
even length iff the sum of all four coordinates is even. -/
theorem halfCombGraph_sameWalkParity_iff (f : ℕ → ℕ) (u u' : HalfCombVertex f) :
    (halfCombGraph f).SameWalkParity u u' ↔ Even (u.1.1 + u.1.2 + u'.1.1 + u'.1.2) := by
  have hwalk : ∀ {a b : HalfCombVertex f} (w : (halfCombGraph f).Walk a b),
      (w.length : ℤ) ≡ ((b.1.1 + b.1.2 : ℕ) : ℤ) - ((a.1.1 + a.1.2 : ℕ) : ℤ) [ZMOD 2] := by
    intro a b w
    induction w with
    | nil => simp
    | @cons x y z hxy _ ih =>
      rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
      rw [halfCombGraph_adj] at hxy
      have hstep : (1 : ℤ) ≡ ((y.1.1 + y.1.2 : ℕ) : ℤ) - ((x.1.1 + x.1.2 : ℕ) : ℤ) [ZMOD 2] := by
        rw [Int.modEq_iff_dvd]
        rcases hxy with ⟨hx, hy | hy⟩ | ⟨hx, hy, hxz | hxz⟩
        · have : ((y.1.1 + y.1.2 : ℕ) : ℤ) - ((x.1.1 + x.1.2 : ℕ) : ℤ) = 1 := by omega
          rw [this, sub_self]; exact dvd_zero _
        · have : ((y.1.1 + y.1.2 : ℕ) : ℤ) - ((x.1.1 + x.1.2 : ℕ) : ℤ) = -1 := by omega
          rw [this]; exact ⟨-1, by norm_num⟩
        · have : ((y.1.1 + y.1.2 : ℕ) : ℤ) - ((x.1.1 + x.1.2 : ℕ) : ℤ) = 1 := by omega
          rw [this, sub_self]; exact dvd_zero _
        · have : ((y.1.1 + y.1.2 : ℕ) : ℤ) - ((x.1.1 + x.1.2 : ℕ) : ℤ) = -1 := by omega
          rw [this]; exact ⟨-1, by norm_num⟩
      have hsum := ih.add hstep
      have heq : (((z.1.1 + z.1.2 : ℕ) : ℤ) - ((y.1.1 + y.1.2 : ℕ) : ℤ)) +
          (((y.1.1 + y.1.2 : ℕ) : ℤ) - ((x.1.1 + x.1.2 : ℕ) : ℤ)) =
          ((z.1.1 + z.1.2 : ℕ) : ℤ) - ((x.1.1 + x.1.2 : ℕ) : ℤ) := by ring
      rwa [heq] at hsum
  constructor
  · rintro ⟨w, hw⟩
    have hm := hwalk w
    rw [Int.modEq_iff_dvd] at hm
    obtain ⟨k, hk⟩ := hw
    obtain ⟨m, hm'⟩ := hm
    have hdvd : 2 ∣ u.1.1 + u.1.2 + u'.1.1 + u'.1.2 := by
      have hz : (2 : ℤ) ∣ ((u.1.1 + u.1.2 + u'.1.1 + u'.1.2 : ℕ) : ℤ) :=
        ⟨m + k + u.1.1 + u.1.2, by omega⟩
      exact Int.natCast_dvd_natCast.mp hz
    exact even_iff_two_dvd.mpr hdvd
  · intro heven
    obtain ⟨w⟩ := connected_halfCombGraph f u u'
    refine ⟨w, ?_⟩
    have hm := hwalk w
    rw [Int.modEq_iff_dvd] at hm
    obtain ⟨k, hk⟩ := even_iff_two_dvd.mp heven
    obtain ⟨m, hm'⟩ := hm
    have hdvd : 2 ∣ w.length := by
      have hz : (2 : ℤ) ∣ (w.length : ℤ) := ⟨k - m - u.1.1 - u.1.2, by omega⟩
      exact Int.natCast_dvd_natCast.mp hz
    exact even_iff_two_dvd.mpr hdvd

/-- Running maximum envelope `f̃*(n) = 1 ∨ max_{0 ≤ i ≤ n} f(i)` for `halfCombGraph f`. -/
def halfCombRunningMax (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  max 1 ((Finset.Icc 0 n).sup f)

/-- Definitional unfolding of `SimpleGraph.halfCombRunningMax`. -/
theorem halfCombRunningMax_def (f : ℕ → ℕ) (n : ℕ) :
    halfCombRunningMax f n = max 1 ((Finset.Icc 0 n).sup f) := rfl

/-- `SimpleGraph.halfCombRunningMax f n` is strictly positive for all `n`. -/
@[simp]
theorem halfCombRunningMax_pos (f : ℕ → ℕ) (n : ℕ) : 0 < halfCombRunningMax f n :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- `SimpleGraph.halfCombRunningMax f n` is at least `1`. -/
theorem one_le_halfCombRunningMax (f : ℕ → ℕ) (n : ℕ) : 1 ≤ halfCombRunningMax f n :=
  le_max_left _ _

/-- Any tooth height `f i` with `i ≤ n` is bounded above by `halfCombRunningMax f n`. -/
theorem le_halfCombRunningMax (f : ℕ → ℕ) {n i : ℕ} (hi : i ≤ n) :
    f i ≤ halfCombRunningMax f n :=
  (Finset.le_sup (f := f) (Finset.mem_Icc.mpr ⟨Nat.zero_le i, hi⟩)).trans (le_max_right _ _)

/-- `SimpleGraph.halfCombRunningMax f` is monotone in `n`. -/
theorem halfCombRunningMax_mono (f : ℕ → ℕ) : Monotone (halfCombRunningMax f) := by
  intro m n hmn
  refine max_le_max le_rfl (Finset.sup_mono ?_)
  intro i hi
  rw [Finset.mem_Icc] at hi ⊢
  omega

end HalfCombGraph

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- When `f = 0`, `halfCombGraph (fun _ ↦ 0)` is isomorphic to `hasse ℕ`. -/
def halfCombGraphZeroIsoHasse : halfCombGraph (fun _ ↦ 0) ≃g hasse ℕ where
  toFun u := u.1.1
  invFun x := ⟨(x, 0), le_rfl⟩
  left_inv u := by
    apply Subtype.ext
    ext
    · rfl
    · have hu : u.1.2 ≤ 0 := u.2
      exact (Nat.eq_zero_of_le_zero hu).symm
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    have hu : u.1.2 = 0 := Nat.eq_zero_of_le_zero u.2
    have hv : v.1.2 = 0 := Nat.eq_zero_of_le_zero v.2
    change (hasse ℕ).Adj u.1.1 v.1.1 ↔ (halfCombGraph (fun _ ↦ 0)).Adj u v
    rw [halfCombGraph_adj, hasse_adj, Order.covBy_iff_add_one_eq, Order.covBy_iff_add_one_eq]
    omega

/-- When `f = 0`, `combGraph (fun _ ↦ 0)` is isomorphic to `hasse ℤ`. -/
def combGraphZeroIsoHasse : combGraph (fun _ ↦ 0) ≃g hasse ℤ where
  toFun u := u.1.1
  invFun x := ⟨(x, 0), by simp, by simp⟩
  left_inv u := by
    apply Subtype.ext
    ext
    · rfl
    · have h1 : (0 : ℤ) ≤ u.1.2 := by simpa using u.2.1
      have h2 : u.1.2 ≤ (0 : ℤ) := by simpa using u.2.2
      exact (le_antisymm h2 h1).symm
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    have hu1 : (0 : ℤ) ≤ u.1.2 := by simpa using u.2.1
    have hu2 : u.1.2 ≤ (0 : ℤ) := by simpa using u.2.2
    have hv1 : (0 : ℤ) ≤ v.1.2 := by simpa using v.2.1
    have hv2 : v.1.2 ≤ (0 : ℤ) := by simpa using v.2.2
    have hu : u.1.2 = 0 := le_antisymm hu2 hu1
    have hv : v.1.2 = 0 := le_antisymm hv2 hv1
    change (hasse ℤ).Adj u.1.1 v.1.1 ↔ (combGraph (fun _ ↦ 0)).Adj u v
    rw [combGraph_adj, hasse_adj, Order.covBy_iff_add_one_eq, Order.covBy_iff_add_one_eq]
    omega

end Witnesses

end SimpleGraph
