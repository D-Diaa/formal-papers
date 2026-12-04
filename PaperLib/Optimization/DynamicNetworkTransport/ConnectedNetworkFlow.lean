module

public import PaperLib.Optimization.DynamicNetworkTransport.ContinuousFlow

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Connected-Graph Feasibility and Existence for Continuous Dynamic Network Flows

Bidirectional walk-flux decomposition, zero-sum divergence surjectivity, and existence of
finite-action optimal continuous-time Benamou--Brenier dynamic network flows on connected directed
graphs:

1. **Walk-flux decomposition and nonnegative divergence surjectivity**:
   `Optimization.exists_nonneg_networkDivergence_eq_of_connected_bidirectional`.
2. **Connected-graph finite-action feasibility and optimality**:
   `Optimization.exists_finiteAction_admissibleContinuousFlows_of_pos`,
   `Optimization.exists_finiteAction_admissibleContinuousFlows_of_connected_pos`, and
   `Optimization.exists_isMinOn_continuousNetworkAction_of_connected_pos`.

## Main declarations

- `Optimization.exists_nonneg_networkDivergence_eq_of_connected_bidirectional`,
  `Optimization.exists_finiteAction_admissibleContinuousFlows_of_pos`,
  `Optimization.exists_finiteAction_admissibleContinuousFlows_of_connected_pos`,
  `Optimization.exists_isMinOn_continuousNetworkAction_of_connected_pos`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Metric Set Topology
open scoped ENNReal Interval

namespace Optimization

section ConnectedExistence

private def walkFlux {V E : Type*} [DecidableEq E] (tail head : E → V)
    (hbidir : ∀ v w : V, (underlyingSimpleGraph tail head).Adj v w →
      Nonempty (DirectedArrow tail head v w)) :
    ∀ {a b : V}, (underlyingSimpleGraph tail head).Walk a b → ℝ → E → ℝ
  | _, _, .nil, _ => 0
  | _, _, @SimpleGraph.Walk.cons _ _ u v _ hadj w, c =>
      Pi.single (Classical.choice (hbidir u v hadj)).1 c + walkFlux tail head hbidir w c

private lemma walkFlux_nonneg {V E : Type*} [DecidableEq E] (tail head : E → V)
    (hbidir : ∀ v w : V, (underlyingSimpleGraph tail head).Adj v w →
      Nonempty (DirectedArrow tail head v w))
    {a b : V} (w : (underlyingSimpleGraph tail head).Walk a b) {c : ℝ} (hc : 0 ≤ c) (e : E) :
    0 ≤ walkFlux tail head hbidir w c e := by
  induction w with
  | nil => simp [walkFlux]
  | @cons u v x hadj w ih =>
    simp only [walkFlux, Pi.add_apply]
    refine add_nonneg ?_ ih
    by_cases he : e = (Classical.choice (hbidir u v hadj)).1
    · subst he; simp [hc]
    · rw [Pi.single_eq_of_ne he]

private lemma walkFlux_eq_zero_of_notMem_edges {V E : Type*} [DecidableEq E]
    (tail head : E → V)
    (hbidir : ∀ v w : V, (underlyingSimpleGraph tail head).Adj v w →
      Nonempty (DirectedArrow tail head v w))
    {a b : V} (w : (underlyingSimpleGraph tail head).Walk a b) (c : ℝ) (e : E)
    (he : s(tail e, head e) ∉ w.edges) :
    walkFlux tail head hbidir w c e = 0 := by
  induction w with
  | nil => simp [walkFlux]
  | @cons u v x hadj w ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at he
    simp only [walkFlux, Pi.add_apply, ih he.2, add_zero]
    have hne : e ≠ (Classical.choice (hbidir u v hadj)).1 := by
      rintro rfl
      have hprop := (Classical.choice (hbidir u v hadj)).2
      exact he.1 (by rw [hprop.1, hprop.2])
    rw [Pi.single_eq_of_ne hne]

private lemma walkFlux_le_of_isPath {V E : Type*} [DecidableEq E] (tail head : E → V)
    (hbidir : ∀ v w : V, (underlyingSimpleGraph tail head).Adj v w →
      Nonempty (DirectedArrow tail head v w))
    {a b : V} {w : (underlyingSimpleGraph tail head).Walk a b} (hw : w.IsPath)
    {c : ℝ} (hc : 0 ≤ c) (e : E) :
    walkFlux tail head hbidir w c e ≤ c := by
  induction w with
  | nil => simpa [walkFlux] using hc
  | @cons u v x hadj w ih =>
    have hnd : s(u, v) ∉ w.edges ∧ w.edges.Nodup := List.nodup_cons.mp hw.edges_nodup
    simp only [walkFlux, Pi.add_apply]
    by_cases he : e = (Classical.choice (hbidir u v hadj)).1
    · subst he
      have hprop := (Classical.choice (hbidir u v hadj)).2
      have hnot : s(tail (Classical.choice (hbidir u v hadj)).1,
          head (Classical.choice (hbidir u v hadj)).1) ∉ w.edges := by
        simpa [hprop.1, hprop.2] using hnd.1
      rw [Pi.single_eq_same,
        walkFlux_eq_zero_of_notMem_edges tail head hbidir w c
          (Classical.choice (hbidir u v hadj)).1 hnot, add_zero]
    · rw [Pi.single_eq_of_ne he, zero_add]
      exact ih hw.of_cons

private lemma networkDivergence_walkFlux {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V)
    (hbidir : ∀ v w : V, (underlyingSimpleGraph tail head).Adj v w →
      Nonempty (DirectedArrow tail head v w))
    {a b : V} (w : (underlyingSimpleGraph tail head).Walk a b) (c : ℝ) :
    networkDivergence tail head (walkFlux tail head hbidir w c) =
      Pi.single b c - Pi.single a c := by
  induction w with
  | nil =>
    ext x
    simp [walkFlux]
  | @cons u v x hadj w ih =>
    simp only [walkFlux, map_add, ih]
    set e := (Classical.choice (hbidir u v hadj)).1
    have hprop := (Classical.choice (hbidir u v hadj)).2
    have hsingle : networkDivergence tail head (Pi.single e c) = Pi.single v c - Pi.single u c := by
      ext y
      simp only [networkDivergence_apply, Pi.sub_apply]
      have h1 : (∑ e' with head e' = y, Pi.single e c e') = if head e = y then c else 0 := by
        simp [Pi.single_apply, Finset.sum_ite_eq']
      have h2 : (∑ e' with tail e' = y, Pi.single e c e') = if tail e = y then c else 0 := by
        simp [Pi.single_apply, Finset.sum_ite_eq']
      rw [h1, h2, hprop.1, hprop.2]
      by_cases hyv : y = v <;> by_cases hyu : y = u <;>
        simp [Pi.single_apply, hyv, hyu, Ne.symm, eq_comm]
    rw [hsingle]
    ext y
    simp only [Pi.add_apply, Pi.sub_apply]
    ring

/-- **Nonnegative divergence surjectivity on bidirectional connected graphs.** When
`(underlyingSimpleGraph tail head).Connected` and every undirected adjacency admits a directed edge
in `E`, every zero-sum vertex supply `g : V → ℝ` (`∑ v, g v = 0`) is realized by a nonnegative
edge flux `m : E → ℝ` bounded entrywise by `∑ v, |g v|`. -/
theorem exists_nonneg_networkDivergence_eq_of_connected_bidirectional {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V)
    (hconn : (underlyingSimpleGraph tail head).Connected)
    (hbidir : ∀ v w : V, (underlyingSimpleGraph tail head).Adj v w →
      Nonempty (DirectedArrow tail head v w))
    {g : V → ℝ} (hg : ∑ v : V, g v = 0) :
    ∃ m : E → ℝ, (∀ e : E, 0 ≤ m e) ∧ (∀ e : E, m e ≤ ∑ v : V, |g v|) ∧
      networkDivergence tail head m = g := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨r⟩⟩
  · refine ⟨0, fun _ ↦ le_rfl, fun _ ↦ by simp, ?_⟩
    ext v; exact (hV.false v).elim
  let pPos : ∀ v : V, (underlyingSimpleGraph tail head).Path r v :=
    fun v ↦ (hconn.preconnected r v).some.toPath
  let pNeg : ∀ v : V, (underlyingSimpleGraph tail head).Path v r :=
    fun v ↦ (hconn.preconnected v r).some.toPath
  let m : E → ℝ := fun e ↦
    ∑ v : V, (walkFlux tail head hbidir (pPos v).1 (max (g v) 0) e +
      walkFlux tail head hbidir (pNeg v).1 (max (-g v) 0) e)
  refine ⟨m, fun e ↦ ?_, fun e ↦ ?_, ?_⟩
  · exact Finset.sum_nonneg fun v _ ↦ add_nonneg
      (walkFlux_nonneg tail head hbidir (pPos v).1 (le_max_right _ 0) e)
      (walkFlux_nonneg tail head hbidir (pNeg v).1 (le_max_right _ 0) e)
  · refine (Finset.sum_le_sum fun v _ ↦ add_le_add
      (walkFlux_le_of_isPath tail head hbidir (pPos v).2 (le_max_right _ 0) e)
      (walkFlux_le_of_isPath tail head hbidir (pNeg v).2 (le_max_right _ 0) e)).trans_eq ?_
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rcases le_total 0 (g v) with hv | hv
    · rw [max_eq_left hv, max_eq_right (neg_nonpos.mpr hv), abs_of_nonneg hv, add_zero]
    · rw [max_eq_right hv, max_eq_left (neg_nonneg.mpr hv), abs_of_nonpos hv, zero_add]
  · have hm_eq : m = ∑ v : V, (walkFlux tail head hbidir (pPos v).1 (max (g v) 0) +
        walkFlux tail head hbidir (pNeg v).1 (max (-g v) 0)) := by
      ext e; simp [m]
    rw [hm_eq, map_sum]
    have hsplit : ∀ v : V, max (g v) 0 - max (-g v) 0 = g v := fun v ↦ by
      rcases le_total 0 (g v) with hv | hv
      · rw [max_eq_left hv, max_eq_right (neg_nonpos.mpr hv), sub_zero]
      · rw [max_eq_right hv, max_eq_left (neg_nonneg.mpr hv), zero_sub, neg_neg]
    calc
      ∑ v : V, networkDivergence tail head
          (walkFlux tail head hbidir (pPos v).1 (max (g v) 0) +
           walkFlux tail head hbidir (pNeg v).1 (max (-g v) 0))
          = ∑ v : V, ((Pi.single v (max (g v) 0) - Pi.single r (max (g v) 0)) +
              (Pi.single r (max (-g v) 0) - Pi.single v (max (-g v) 0))) := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [map_add, networkDivergence_walkFlux, networkDivergence_walkFlux]
      _ = ∑ v : V, (Pi.single v (g v) - Pi.single r (g v)) := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            ext x
            simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
            split_ifs <;> linarith [hsplit v]
      _ = (∑ v : V, Pi.single v (g v)) - Pi.single r (∑ v : V, g v) := by
            ext x
            simp only [Finset.sum_apply, Pi.sub_apply, Pi.single_apply]
            split_ifs with hx <;> simp [hx]
      _ = g := by rw [hg, Pi.single_zero, sub_zero]; ext x; simp

/-- **Finite-action feasibility from a constant nonnegative flux.** On any directed graph, if
`ρ₀, ρ₁` are strictly positive densities with equal total mass and `mBase : E → ℝ` is a
nonnegative flux with `networkDivergence tail head mBase = ρ₁ - ρ₀` lying below the capacity
`Q t e` along the linear interpolation `(1 - t) • ρ₀ + t • ρ₁`, then
`AdmissibleContinuousFlows tail head Q ρ₀ ρ₁` contains a finite-action flow. -/
theorem exists_finiteAction_admissibleContinuousFlows_of_pos {V E : Type*} [Finite V] [Fintype E]
    [DecidableEq V] (tail head : E → V) (Q : ℝ → E → ℝ → ℝ)
    {ρ₀ ρ₁ : V → ℝ} (hρ₀ : ∀ v, 0 < ρ₀ v) (hρ₁ : ∀ v, 0 < ρ₁ v)
    (mBase : E → ℝ) (hm_nn : ∀ e, 0 ≤ mBase e)
    (hdiv : networkDivergence tail head mBase = ρ₁ - ρ₀)
    (hcap : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E,
      mBase e ≤ Q t e (midpointEdgeDensity tail head ((1 - t) • ρ₀ + t • ρ₁) e)) :
    ∃ p ∈ AdmissibleContinuousFlows tail head Q ρ₀ ρ₁,
      continuousNetworkAction tail head p.1 p.2 < ⊤ := by
  have : Fintype V := Fintype.ofFinite V
  let ρ : ℝ → V → ℝ := fun t ↦ (1 - t) • ρ₀ + t • ρ₁
  let m : ℝ → E → ℝ := fun _ ↦ mBase
  have htraj : IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρ m := by
    refine IsContinuousNetworkTraj.of_continuousOn_hasDerivAt
      (by ext v; simp [ρ]) (by ext v; simp [ρ]) continuousOn_const fun v t _ ↦ ?_
    have hdiv_v : networkDivergence tail head mBase v = ρ₁ v - ρ₀ v := by
      have := congrFun hdiv v
      simpa using this
    rw [hdiv_v]
    have hd : HasDerivAt (fun s : ℝ ↦ (1 - s) * ρ₀ v + s * ρ₁ v)
        ((-1) * ρ₀ v + 1 * ρ₁ v) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by simp)
      exact (h1.mul_const (ρ₀ v)).add ((hasDerivAt_id t).mul_const (ρ₁ v))
    refine hd.congr_deriv ?_
    ring
  have hρ_pos_unif : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : V, δ ≤ ρ t v := by
    rcases isEmpty_or_nonempty V with hV | hV
    · exact ⟨1, zero_lt_one, fun _ _ v ↦ (hV.false v).elim⟩
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun v : V ↦ min (ρ₀ v) (ρ₁ v)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun v _ ↦
      lt_min (hρ₀ v) (hρ₁ v)
    refine ⟨δ, hδ_pos, fun t ht v ↦ ?_⟩
    have hmin_le : δ ≤ min (ρ₀ v) (ρ₁ v) := Finset.inf'_le _ (Finset.mem_univ v)
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have ht0 : 0 ≤ t := ht.1
    calc
      δ = (1 - t) * δ + t * δ := by ring
      _ ≤ (1 - t) * ρ₀ v + t * ρ₁ v := add_le_add
          (mul_le_mul_of_nonneg_left (hmin_le.trans (min_le_left _ _)) h1t)
          (mul_le_mul_of_nonneg_left (hmin_le.trans (min_le_right _ _)) ht0)
      _ = ρ t v := by simp [ρ]
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hρ_pos_unif
  have hρ_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : V, 0 ≤ ρ t v := fun t ht v ↦
    hδ_pos.le.trans (hδ_le t ht v)
  have hmem : (ρ, m) ∈ AdmissibleContinuousFlows tail head Q ρ₀ ρ₁ :=
    ⟨htraj, hρ_nn, fun _ _ e ↦ hm_nn e, fun t ht e ↦ hcap t ht e⟩
  refine ⟨(ρ, m), hmem, ?_⟩
  let C : ℝ := ∑ e : E, (mBase e ^ 2 / (2 * δ) + mBase e ^ 2 / (2 * δ))
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun e _ ↦ by positivity
  have hle : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      networkKineticEnergy tail head (ρ t) (m t) ≤ ENNReal.ofReal C := by
    intro t ht
    have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    dsimp only [C]
    rw [networkKineticEnergy_def, ENNReal.ofReal_sum_of_nonneg fun e _ ↦ by positivity]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have htail_pos : 0 < ρ t (tail e) := lt_of_lt_of_le hδ_pos (hδ_le t ht_cc (tail e))
    have hhead_pos : 0 < ρ t (head e) := lt_of_lt_of_le hδ_pos (hδ_le t ht_cc (head e))
    have ht_term : (ennKineticTerm (ρ t (tail e)) (mBase e)).toReal ≤ mBase e ^ 2 / (2 * δ) := by
      rw [ennKineticTerm_of_pos htail_pos, ENNReal.toReal_ofReal (by positivity)]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left (hδ_le t ht_cc (tail e)) (by norm_num))
    have hh_term : (ennKineticTerm (ρ t (head e)) (mBase e)).toReal ≤ mBase e ^ 2 / (2 * δ) := by
      rw [ennKineticTerm_of_pos hhead_pos, ENNReal.toReal_ofReal (by positivity)]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left (hδ_le t ht_cc (head e)) (by norm_num))
    have hfin_t : ennKineticTerm (ρ t (tail e)) (mBase e) ≠ ⊤ := by
      rw [ennKineticTerm_of_pos htail_pos]; exact ENNReal.ofReal_ne_top
    have hfin_h : ennKineticTerm (ρ t (head e)) (mBase e) ≠ ⊤ := by
      rw [ennKineticTerm_of_pos hhead_pos]; exact ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_toReal hfin_t, ← ENNReal.ofReal_toReal hfin_h,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (add_le_add ht_term hh_term)
  calc
    continuousNetworkAction tail head ρ m
        = ∫⁻ t in Set.Ioc (0 : ℝ) 1, networkKineticEnergy tail head (ρ t) (m t) := rfl
    _ ≤ ∫⁻ _t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal C := setLIntegral_mono' measurableSet_Ioc hle
    _ = ENNReal.ofReal C * volume (Set.Ioc (0 : ℝ) 1) := setLIntegral_const _ _
    _ = ENNReal.ofReal C := by simp [Real.volume_Ioc]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- **Connected-graph finite-action feasibility.** On a connected bidirectional directed graph, if
`ρ₀, ρ₁ ∈ networkSimplex V` are strictly positive and the edge capacity satisfies
`2 ≤ Q t e r` for all `t ∈ Set.Icc 0 1`, `e : E`, and `r ∈ Set.Icc 0 1`, then
`AdmissibleContinuousFlows tail head Q ρ₀ ρ₁` contains a finite-action flow. -/
theorem exists_finiteAction_admissibleContinuousFlows_of_connected_pos {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V)
    (hconn : (underlyingSimpleGraph tail head).Connected)
    (hbidir : ∀ v w : V, (underlyingSimpleGraph tail head).Adj v w →
      Nonempty (DirectedArrow tail head v w))
    (Q : ℝ → E → ℝ → ℝ)
    (hQ_low : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, ∀ r ∈ Set.Icc (0 : ℝ) 1, 2 ≤ Q t e r)
    {ρ₀ ρ₁ : V → ℝ} (hρ₀ : ρ₀ ∈ networkSimplex V) (hρ₁ : ρ₁ ∈ networkSimplex V)
    (hρ₀_pos : ∀ v, 0 < ρ₀ v) (hρ₁_pos : ∀ v, 0 < ρ₁ v) :
    ∃ p ∈ AdmissibleContinuousFlows tail head Q ρ₀ ρ₁,
      continuousNetworkAction tail head p.1 p.2 < ⊤ := by
  have hsum : ∑ v : V, (ρ₁ v - ρ₀ v) = 0 := by
    rw [Finset.sum_sub_distrib, hρ₁.2, hρ₀.2, sub_self]
  obtain ⟨mBase, hm_nn, hm_le, hdiv⟩ :=
    exists_nonneg_networkDivergence_eq_of_connected_bidirectional tail head hconn hbidir hsum
  have hm_le_two : ∀ e : E, mBase e ≤ 2 := fun e ↦ by
    refine (hm_le e).trans ?_
    calc
      ∑ v : V, |ρ₁ v - ρ₀ v| ≤ ∑ v : V, (ρ₁ v + ρ₀ v) :=
        Finset.sum_le_sum fun v _ ↦ by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (hρ₁.1 v), abs_of_nonneg (hρ₀.1 v)] using
            abs_sub (ρ₁ v) (ρ₀ v)
      _ = (∑ v : V, ρ₁ v) + ∑ v : V, ρ₀ v := Finset.sum_add_distrib
      _ = 2 := by rw [hρ₁.2, hρ₀.2]; norm_num
  refine exists_finiteAction_admissibleContinuousFlows_of_pos tail head Q hρ₀_pos hρ₁_pos
    mBase hm_nn hdiv fun t ht e ↦ ?_
  have hmem_simp : (1 - t) • ρ₀ + t • ρ₁ ∈ networkSimplex V :=
    (convex_networkSimplex V) hρ₀ hρ₁ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hr_mem : midpointEdgeDensity tail head ((1 - t) • ρ₀ + t • ρ₁) e ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨midpointEdgeDensity_nonneg tail head hmem_simp e,
     midpointEdgeDensity_le_one tail head hmem_simp e⟩
  exact (hm_le_two e).trans (hQ_low t ht e _ hr_mem)

/-- **Connected-graph existence of optimal continuous-time dynamic network flows.** -/
theorem exists_isMinOn_continuousNetworkAction_of_connected_pos {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V)
    (hconn : (underlyingSimpleGraph tail head).Connected)
    (hbidir : ∀ v w : V, (underlyingSimpleGraph tail head).Adj v w →
      Nonempty (DirectedArrow tail head v w))
    (Q : ℝ → E → ℝ → ℝ)
    (hQ_meas : ∀ e : E, ∀ r ≥ 0,
      AEStronglyMeasurable (fun t ↦ Q t e r) (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hQ_cont : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, ContinuousOn (Q t e) (Set.Ici 0))
    (hQ_bdd : ∃ M_Q : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, ∀ r ≥ 0, Q t e r ≤ M_Q)
    (hQ_conc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, ConcaveOn ℝ (Set.Ici 0) (Q t e))
    (hQ_low : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, ∀ r ∈ Set.Icc (0 : ℝ) 1, 2 ≤ Q t e r)
    {ρ₀ ρ₁ : V → ℝ} (hρ₀ : ρ₀ ∈ networkSimplex V) (hρ₁ : ρ₁ ∈ networkSimplex V)
    (hρ₀_pos : ∀ v, 0 < ρ₀ v) (hρ₁_pos : ∀ v, 0 < ρ₁ v) :
    ∃ pStar ∈ AdmissibleContinuousFlows tail head Q ρ₀ ρ₁,
      IsMinOn (fun p ↦ continuousNetworkAction tail head p.1 p.2)
        (AdmissibleContinuousFlows tail head Q ρ₀ ρ₁) pStar ∧
      continuousNetworkAction tail head pStar.1 pStar.2 < ⊤ :=
  exists_isMinOn_continuousNetworkAction tail head Q hQ_meas hQ_cont hQ_bdd hQ_conc ρ₀ ρ₁
    (exists_finiteAction_admissibleContinuousFlows_of_connected_pos tail head hconn hbidir
      Q hQ_low hρ₀ hρ₁ hρ₀_pos hρ₁_pos)

end ConnectedExistence

end Optimization
