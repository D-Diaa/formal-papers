module

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Concentration.MultiplicativeChernoff

/-!
# Depth-First Exploration and the Supercritical Giant Component in Random Graphs

This module proves monotone edge-domination for inhomogeneous independent-edge random graphs and
establishes the Krivelevich–Sudakov depth-first exploration theorem on supercritical long simple
paths and linear-order giant connected components in `G(V, p)` and
`SimpleGraph.inhomogeneousRandomMeasure V q`:

1. **Monotone coordinate-swap domination**: off-diagonal domination `p e ≤ q e` on
   `SimpleGraph.nonDiagSym2Finset V` implies
   `PaperLib.SimpleGraph.inhomogeneousRandomMeasure_real_le_of_isUpperSet` for any increasing event
   `IsUpperSet A`, yielding
   `PaperLib.SimpleGraph.binomialRandom_real_le_inhomogeneousRandomMeasure_of_isUpperSet`.
2. **Deterministic tape-driven DFS exploration on `Fin M`**: state `PaperLib.SimpleGraph.DFSState`,
   step `PaperLib.SimpleGraph.dfsStep`, trajectory `PaperLib.SimpleGraph.dfsRun`, edge-preserving
   bijection `PaperLib.SimpleGraph.dfsTapeEquiv`, pushforward
   `PaperLib.SimpleGraph.map_dfsTapeEquiv_bernoulli`, and partition, active-path, empty-cut,
   queried-cut, positive-query, and exhaustion invariants.
3. **Quantitative Krivelevich–Sudakov supercritical bounds (`η ∈ (0, 1 / 2]`)**: exponential tail
   bound `exp (-(η ^ 3 / 3000) * Fintype.card V)` for absence of simple paths and connected
   components of order at least `⌈η ^ 2 / 36 * Fintype.card V⌉₊` under `G(V, p)`.
4. **Supercritical `1 < c` schedule, inhomogeneous transfer, and witnesses**: explicit constants
   `PaperLib.SimpleGraph.supercriticalEta`, `PaperLib.SimpleGraph.giantComponentDensity`,
   `PaperLib.SimpleGraph.giantComponentRate`, and `PaperLib.SimpleGraph.giantComponentMinCard`,
   giant-component lower bounds on `G(V, p)` and `inhomogeneousRandomMeasure V q`, concrete
   supercritical witnesses at `c = 2`, and subcritical sharpness at `p = 0`.

## Main definitions

- `PaperLib.SimpleGraph.DFSState`, `PaperLib.SimpleGraph.DFSState.queried`,
  `PaperLib.SimpleGraph.dfsInit`, `PaperLib.SimpleGraph.dfsStep`, `PaperLib.SimpleGraph.dfsRun`,
  `PaperLib.SimpleGraph.dfsTapeEquiv`.
- `PaperLib.SimpleGraph.supercriticalEta`, `PaperLib.SimpleGraph.giantComponentDensity`,
  `PaperLib.SimpleGraph.giantComponentRate`, `PaperLib.SimpleGraph.giantComponentMinCard`.

## Main results

- `PaperLib.SimpleGraph.inhomogeneousRandomMeasure_real_le_of_isUpperSet`,
  `PaperLib.SimpleGraph.binomialRandom_real_le_inhomogeneousRandomMeasure_of_isUpperSet`.
- `PaperLib.SimpleGraph.dfsTapeEquiv_edgeSet_ncard`,
  `PaperLib.SimpleGraph.map_dfsTapeEquiv_bernoulli`,
  `PaperLib.SimpleGraph.dfsRun_card_partition`,
  `PaperLib.SimpleGraph.dfsRun_active_exists_isPath`,
  `PaperLib.SimpleGraph.dfsRun_not_adj_retired_unvisited`,
  `PaperLib.SimpleGraph.dfsRun_mul_le_card_queried`,
  `PaperLib.SimpleGraph.dfsRun_posQuery_le`,
  `PaperLib.SimpleGraph.dfsRun_retired_step`,
  `PaperLib.SimpleGraph.dfsRun_retired_terminal`.
- `PaperLib.SimpleGraph.binomialRandom_real_not_exists_isPath_le_exp`,
  `PaperLib.SimpleGraph.binomialRandom_real_forall_connectedComponent_lt_le_exp`,
  `PaperLib.SimpleGraph.one_sub_exp_le_binomialRandom_real_exists_connectedComponent`.
- `PaperLib.SimpleGraph.one_sub_exp_le_binomialRandom_real_exists_giantComponent`,
  `PaperLib.SimpleGraph.one_sub_exp_le_binomialRandom_of_div_le`,
  `PaperLib.SimpleGraph.one_sub_exp_le_inhomogeneousRandomMeasure_real_exists_giantComponent`,
  `PaperLib.SimpleGraph.one_sub_exp_le_inhomogeneousRandomMeasure_of_div_le`,
  `PaperLib.SimpleGraph.binomialRandom_real_exists_giantComponent_fin24_two`,
  `PaperLib.SimpleGraph.binomialRandom_zero_real_exists_connectedComponent_two_le`,
  `PaperLib.SimpleGraph.binomialRandom_zero_and_one_real_exists_connectedComponent_two_le`.

## References

- R. M. Karp, *The transitive closure of a random digraph*, Random Structures Algorithms 1 (1990),
  73–93, DOI `10.1002/rsa.3240010106`.
- B. Bollobás, *The evolution of random graphs*, Trans. Amer. Math. Soc. 286 (1984), 257–274,
  DOI `10.1090/s0002-9947-1984-0756039-5`.
- B. Bollobás, *Random Graphs*, 2nd ed., Cambridge Univ. Press, 2001,
  DOI `10.1017/cbo9780511814068`.
- S. Janson, T. Łuczak, and A. Ruciński, *Random Graphs*, John Wiley & Sons, 2000,
  DOI `10.1002/9781118032718`.
- A. Frieze and M. Karoński, *Introduction to Random Graphs*, Cambridge Univ. Press, 2015,
  DOI `10.1017/cbo9781316339831`.
- R. van der Hofstad, *Random Graphs and Complex Networks*, Vol. 1, Cambridge Univ. Press, 2016,
  DOI `10.1017/9781316779422`.
-/

public section

open MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Monotone edge-domination for inhomogeneous and binomial random graphs -/

section MonotoneDomination

private lemma inhomogeneousRandomMeasure_real_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (r : Sym2 V → unitInterval) (A : Set (SimpleGraph V)) :
    (inhomogeneousRandomMeasure V r).real A =
      ∑ G : SimpleGraph V, inhomogeneousWeight r G * A.indicator (1 : SimpleGraph V → ℝ) G := by
  rw [← integral_indicator_one (Set.toFinite A).measurableSet, integral_inhomogeneousRandomMeasure]

private lemma sum_inhomogeneousWeight_le_update_of_isUpperSet {V : Type*} [Fintype V]
    [DecidableEq V] (r : Sym2 V → unitInterval) {e₀ : Sym2 V} (he₀ : e₀ ∈ nonDiagSym2Finset V)
    {t : unitInterval} (hrt : (r e₀ : ℝ) ≤ (t : ℝ)) {A : Set (SimpleGraph V)}
    (hA : IsUpperSet A) :
    ∑ G : SimpleGraph V, inhomogeneousWeight r G * A.indicator (1 : SimpleGraph V → ℝ) G ≤
      ∑ G : SimpleGraph V,
        inhomogeneousWeight (Function.update r e₀ t) G *
          A.indicator (1 : SimpleGraph V → ℝ) G := by
  classical
  have hnd : ¬ e₀.IsDiag := mem_nonDiagSym2Finset_iff.mp he₀
  have hedge_e₀ : (fromEdgeSet ({e₀} : Set (Sym2 V))).edgeSet = {e₀} := by
    rw [edgeSet_fromEdgeSet]; ext e
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Sym2.mem_diagSet]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hnd⟩⟩
  let S₀ : Finset (SimpleGraph V) := Finset.univ.filter (fun G ↦ e₀ ∉ G.edgeSet)
  let S₁ : Finset (SimpleGraph V) := Finset.univ.filter (fun G ↦ e₀ ∈ G.edgeSet)
  have hdisj : Disjoint S₀ S₁ := Finset.disjoint_filter.mpr fun _ _ h₀ h₁ ↦ h₀ h₁
  have hunion : S₀ ∪ S₁ = Finset.univ := by
    ext G; by_cases hG : e₀ ∈ G.edgeSet <;> simp [S₀, S₁, hG]
  let ins : SimpleGraph V → SimpleGraph V := fun G ↦ G ⊔ fromEdgeSet {e₀}
  have hins_edgeSet : ∀ G, (ins G).edgeSet = G.edgeSet ∪ {e₀} := fun G ↦ by
    rw [edgeSet_sup, hedge_e₀]
  have hins_inj : Set.InjOn ins (S₀ : Set (SimpleGraph V)) := by
    intro G₁ hG₁ G₂ hG₂ hEq
    have h₁ : e₀ ∉ G₁.edgeSet := (Finset.mem_filter.mp hG₁).2
    have h₂ : e₀ ∉ G₂.edgeSet := (Finset.mem_filter.mp hG₂).2
    rw [← edgeSet_inj]; ext e
    have hset := congrArg edgeSet hEq
    rw [hins_edgeSet, hins_edgeSet] at hset
    by_cases he : e = e₀
    · subst he; simp [h₁, h₂]
    · simpa [he] using Set.ext_iff.mp hset e
  have hpair : ∀ w : SimpleGraph V → ℝ,
      ∑ G : SimpleGraph V, w G = ∑ G ∈ S₀, (w G + w (ins G)) := fun w ↦ by
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_add_distrib]
    congr 1
    refine (Finset.sum_bij (fun G _ ↦ ins G) (fun G _ ↦ by simp [S₁, hins_edgeSet]) hins_inj
      (fun H hH ↦ ?_) (fun _ _ ↦ rfl)).symm
    have hH_mem : e₀ ∈ H.edgeSet := (Finset.mem_filter.mp hH).2
    let G : SimpleGraph V := H \ fromEdgeSet {e₀}
    have hG_edge : G.edgeSet = H.edgeSet \ {e₀} := by rw [edgeSet_sdiff, hedge_e₀]
    refine ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ G, by simp [hG_edge]⟩, ?_⟩
    rw [← edgeSet_inj, hins_edgeSet, hG_edge,
      Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hH_mem)]
  rw [hpair, hpair]
  refine Finset.sum_le_sum fun G hG ↦ ?_
  have hG₀ : e₀ ∉ G.edgeSet := (Finset.mem_filter.mp hG).2
  have hins₀ : e₀ ∈ (ins G).edgeSet := by simp [hins_edgeSet]
  let rem : Finset (Sym2 V) := (nonDiagSym2Finset V).erase e₀
  let W : ℝ := ∏ e ∈ rem, if e ∈ G.edgeSet then (r e : ℝ) else 1 - (r e : ℝ)
  have hW_nonneg : 0 ≤ W := Finset.prod_nonneg fun e _ ↦ by
    split_ifs
    · exact (r e).2.1
    · exact sub_nonneg.mpr (r e).2.2
  have hrem_eq : ∀ (s : Sym2 V → unitInterval), (∀ e ∈ rem, s e = r e) →
      inhomogeneousWeight s G = (1 - (s e₀ : ℝ)) * W ∧
        inhomogeneousWeight s (ins G) = (s e₀ : ℝ) * W := by
    intro s hs
    have hprodG : (∏ e ∈ rem, if e ∈ G.edgeSet then (s e : ℝ) else 1 - (s e : ℝ)) = W :=
      Finset.prod_congr rfl fun e he ↦ by rw [hs e he]
    have hprodIns : (∏ e ∈ rem, if e ∈ (ins G).edgeSet then (s e : ℝ) else 1 - (s e : ℝ)) = W :=
      Finset.prod_congr rfl fun e he ↦ by
        have hmem : e ∈ (ins G).edgeSet ↔ e ∈ G.edgeSet := by
          simp [hins_edgeSet, Finset.ne_of_mem_erase he]
        rw [hs e he]; by_cases hm : e ∈ G.edgeSet <;> simp [hmem, hm]
    refine ⟨?_, ?_⟩
    · rw [inhomogeneousWeight_def, ← Finset.mul_prod_erase _ _ he₀]; simp [hG₀, hprodG, rem]
    · rw [inhomogeneousWeight_def, ← Finset.mul_prod_erase _ _ he₀]; simp [hins₀, hprodIns, rem]
  obtain ⟨hrG, hrIns⟩ := hrem_eq r (fun _ _ ↦ rfl)
  obtain ⟨htG, htIns⟩ := hrem_eq (Function.update r e₀ t) fun e he ↦
    Function.update_of_ne (Finset.ne_of_mem_erase he) t r
  rw [Function.update_self] at htG htIns
  rw [hrG, hrIns, htG, htIns]
  set a := A.indicator (1 : SimpleGraph V → ℝ) G
  set b := A.indicator (1 : SimpleGraph V → ℝ) (ins G)
  have hind_le : a ≤ b := by
    by_cases hGA : G ∈ A
    · have hInsA : ins G ∈ A := hA (le_sup_left : G ≤ ins G) hGA
      simp [a, b, hGA, hInsA]
    · simp only [a, b, Set.indicator_of_notMem hGA]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  calc
    (1 - (r e₀ : ℝ)) * W * a + (r e₀ : ℝ) * W * b = W * (a + (r e₀ : ℝ) * (b - a)) := by ring
    _ ≤ W * (a + (t : ℝ) * (b - a)) := mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_right hrt (sub_nonneg.mpr hind_le)) a) hW_nonneg
    _ = (1 - (t : ℝ)) * W * a + (t : ℝ) * W * b := by ring

/-- **Monotone edge-domination for inhomogeneous random graphs**: on a finite vertex type `V`, if
`p e ≤ q e` for every off-diagonal pair `e ∈ nonDiagSym2Finset V` and `A` is an increasing graph
property (`IsUpperSet A`), then
`(inhomogeneousRandomMeasure V p).real A ≤ (inhomogeneousRandomMeasure V q).real A`. -/
theorem inhomogeneousRandomMeasure_real_le_of_isUpperSet {V : Type*} [Fintype V] [DecidableEq V]
    {p q : Sym2 V → unitInterval} (hpq : ∀ e ∈ nonDiagSym2Finset V, (p e : ℝ) ≤ (q e : ℝ))
    {A : Set (SimpleGraph V)} (hA : IsUpperSet A) :
    (inhomogeneousRandomMeasure V p).real A ≤ (inhomogeneousRandomMeasure V q).real A := by
  rw [inhomogeneousRandomMeasure_real_eq_sum, inhomogeneousRandomMeasure_real_eq_sum]
  let interp : Finset (Sym2 V) → Sym2 V → unitInterval := fun F e ↦ if e ∈ F then q e else p e
  have hstep : ∀ F : Finset (Sym2 V), F ⊆ nonDiagSym2Finset V →
      ∑ G : SimpleGraph V, inhomogeneousWeight p G * A.indicator (1 : SimpleGraph V → ℝ) G ≤
        ∑ G : SimpleGraph V,
          inhomogeneousWeight (interp F) G * A.indicator (1 : SimpleGraph V → ℝ) G := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _; have heq : interp ∅ = p := funext fun e ↦ by simp [interp]
      rw [heq]
    | @insert e₀ F he₀ ih =>
      intro hsub
      have he₀_nd : e₀ ∈ nonDiagSym2Finset V := hsub (Finset.mem_insert_self e₀ F)
      have hupd : interp (insert e₀ F) = Function.update (interp F) e₀ (q e₀) := by
        ext e
        by_cases he : e = e₀
        · subst he; simp [interp]
        · simp [interp, he]
      have hle_coord : (interp F e₀ : ℝ) ≤ (q e₀ : ℝ) := by
        simp only [interp, he₀, ↓reduceIte]; exact hpq e₀ he₀_nd
      rw [hupd]
      exact (ih ((Finset.subset_insert e₀ F).trans hsub)).trans
        (sum_inhomogeneousWeight_le_update_of_isUpperSet (interp F) he₀_nd hle_coord hA)
  refine (hstep (nonDiagSym2Finset V) Finset.Subset.rfl).trans_eq
    (Finset.sum_congr rfl fun G _ ↦ ?_)
  congr 1; classical
  rw [inhomogeneousWeight_def, inhomogeneousWeight_def]
  exact Finset.prod_congr rfl fun e he ↦ by simp [interp, he]

/-- **Monotone comparison from homogeneous `G(V, p)` to `inhomogeneousRandomMeasure V q`**: if
`p ≤ q e` for every off-diagonal pair `e ∈ nonDiagSym2Finset V` and `A` is an increasing graph
property (`IsUpperSet A`), then `(G(V, p)).real A ≤ (inhomogeneousRandomMeasure V q).real A`. -/
theorem binomialRandom_real_le_inhomogeneousRandomMeasure_of_isUpperSet {V : Type*} [Fintype V]
    [DecidableEq V] (p : unitInterval) (q : Sym2 V → unitInterval)
    (hpq : ∀ e ∈ nonDiagSym2Finset V, (p : ℝ) ≤ (q e : ℝ))
    {A : Set (SimpleGraph V)} (hA : IsUpperSet A) :
    (G(V, p)).real A ≤ (inhomogeneousRandomMeasure V q).real A := by
  rw [← inhomogeneousRandomMeasure_const_eq_binomialRandom V p]
  exact inhomogeneousRandomMeasure_real_le_of_isUpperSet hpq hA

end MonotoneDomination

/-! ### 2. Tape-driven depth-first exploration on `Fin M`, bijection, and invariants -/

section DFSExploration

/-- Instantaneous state of the deterministic depth-first exploration of a simple graph on `Fin M`,
recording the retired vertex set `retired`, active path stack `active` (with current tip at the
head), unvisited vertex set `unvisited`, and chronological queried-pair list `queryLog`. -/
structure DFSState (M : ℕ) where
  /-- Vertices whose neighborhood in `unvisited` has been completely explored and popped. -/
  retired : Finset (Fin M)
  /-- Active depth-first path stack, with the currently explored vertex at the head. -/
  active : List (Fin M)
  /-- Vertices not yet visited by the exploration. -/
  unvisited : Finset (Fin M)
  /-- Duplicate-free chronological list of queried unordered pairs. -/
  queryLog : List (Sym2 (Fin M))

/-- Finset of off-diagonal unordered pairs queried up to the current exploration state `st`. -/
@[expose] def DFSState.queried {M : ℕ} (st : DFSState M) : Finset (Sym2 (Fin M)) :=
  st.queryLog.toFinset

/-- Definitional unfolding of `PaperLib.SimpleGraph.DFSState.queried`. -/
theorem DFSState.queried_def {M : ℕ} (st : DFSState M) : st.queried = st.queryLog.toFinset := rfl

@[simp, grind =] theorem DFSState.mem_queried_iff {M : ℕ} {st : DFSState M} {e : Sym2 (Fin M)} :
    e ∈ st.queried ↔ e ∈ st.queryLog := List.mem_toFinset

/-- Initial depth-first exploration state on `Fin M`: all vertices unvisited and stack/log empty. -/
@[expose] def dfsInit (M : ℕ) : DFSState M := ⟨∅, [], Finset.univ, []⟩

/-- Definitional unfolding of `PaperLib.SimpleGraph.dfsInit`. -/
theorem dfsInit_def (M : ℕ) : dfsInit M = ⟨∅, [], Finset.univ, []⟩ := rfl

@[simp] theorem dfsInit_retired (M : ℕ) : (dfsInit M).retired = ∅ := rfl

@[simp] theorem dfsInit_active (M : ℕ) : (dfsInit M).active = [] := rfl

@[simp] theorem dfsInit_unvisited (M : ℕ) : (dfsInit M).unvisited = Finset.univ := rfl

@[simp] theorem dfsInit_queryLog (M : ℕ) : (dfsInit M).queryLog = [] := rfl

@[simp] theorem dfsInit_queried (M : ℕ) : (dfsInit M).queried = ∅ := rfl

/-- Single step of the tape-driven depth-first exploration on `Fin M` driven by `bit : ℕ → Bool`. -/
@[expose] def dfsStep {M : ℕ} (bit : ℕ → Bool) (st : DFSState M) : DFSState M :=
  match st.active with
  | [] =>
    if hU : st.unvisited.Nonempty then
      ⟨st.retired, [st.unvisited.min' hU], st.unvisited.erase (st.unvisited.min' hU), st.queryLog⟩
    else st
  | v :: rest =>
    let cand := st.unvisited.filter (fun u ↦ s(v, u) ∉ st.queried)
    if hC : cand.Nonempty then
      let u₀ := cand.min' hC
      if bit st.queryLog.length then
        ⟨st.retired, u₀ :: v :: rest, st.unvisited.erase u₀, st.queryLog ++ [s(v, u₀)]⟩
      else ⟨st.retired, v :: rest, st.unvisited, st.queryLog ++ [s(v, u₀)]⟩
    else ⟨insert v st.retired, rest, st.unvisited, st.queryLog⟩

/-- Definitional unfolding of `PaperLib.SimpleGraph.dfsStep`. -/
theorem dfsStep_def {M : ℕ} (bit : ℕ → Bool) (st : DFSState M) :
    dfsStep bit st =
      match st.active with
      | [] =>
        if hU : st.unvisited.Nonempty then
          ⟨st.retired, [st.unvisited.min' hU],
            st.unvisited.erase (st.unvisited.min' hU), st.queryLog⟩
        else st
      | v :: rest =>
        let cand := st.unvisited.filter (fun u ↦ s(v, u) ∉ st.queried)
        if hC : cand.Nonempty then
          let u₀ := cand.min' hC
          if bit st.queryLog.length then
            ⟨st.retired, u₀ :: v :: rest, st.unvisited.erase u₀, st.queryLog ++ [s(v, u₀)]⟩
          else ⟨st.retired, v :: rest, st.unvisited, st.queryLog ++ [s(v, u₀)]⟩
        else ⟨insert v st.retired, rest, st.unvisited, st.queryLog⟩ := rfl

/-- State of the depth-first exploration on `Fin M` after `t` steps under tape `ω`. -/
@[expose] def dfsRun {M : ℕ} (ω : Fin (M.choose 2) → Bool) (t : ℕ) : DFSState M :=
  (dfsStep (fun k ↦ if hk : k < M.choose 2 then ω ⟨k, hk⟩ else false))^[t] (dfsInit M)

/-- Definitional unfolding of `PaperLib.SimpleGraph.dfsRun`. -/
theorem dfsRun_def {M : ℕ} (ω : Fin (M.choose 2) → Bool) (t : ℕ) :
    dfsRun ω t =
      (dfsStep (fun k ↦ if hk : k < M.choose 2 then ω ⟨k, hk⟩ else false))^[t] (dfsInit M) := rfl

@[simp] theorem dfsRun_zero {M : ℕ} (ω : Fin (M.choose 2) → Bool) : dfsRun ω 0 = dfsInit M := rfl

/-- Stepwise recurrence for `PaperLib.SimpleGraph.dfsRun`. -/
theorem dfsRun_succ {M : ℕ} (ω : Fin (M.choose 2) → Bool) (t : ℕ) :
    dfsRun ω (t + 1) =
      dfsStep (fun k ↦ if hk : k < M.choose 2 then ω ⟨k, hk⟩ else false) (dfsRun ω t) :=
  Function.iterate_succ_apply' _ t (dfsInit M)

private abbrev tapeBit {M : ℕ} (ω : Fin (M.choose 2) → Bool) (k : ℕ) : Bool :=
  if hk : k < M.choose 2 then ω ⟨k, hk⟩ else false

private lemma nodup_append_singleton {α : Type*} {l : List α} {x : α} (hl : l.Nodup) (hx : x ∉ l) :
    (l ++ [x]).Nodup :=
  List.nodup_append.mpr ⟨hl, List.nodup_singleton x,
    fun _ ha _ hb heq ↦ hx (List.mem_singleton.mp hb ▸ heq ▸ ha)⟩

private structure DFSInv (M : ℕ) (bit : ℕ → Bool) (st : DFSState M) : Prop where
  active_nodup : st.active.Nodup
  disj_ret_act : Disjoint st.retired st.active.toFinset
  disj_ret_unv : Disjoint st.retired st.unvisited
  disj_act_unv : Disjoint st.active.toFinset st.unvisited
  union_univ : st.retired ∪ st.active.toFinset ∪ st.unvisited = Finset.univ
  log_nodup : st.queryLog.Nodup
  queried_sub : st.queried ⊆ nonDiagSym2Finset (Fin M)
  active_chain : st.active.IsChain (fun a b ↦
    ∃ (i : ℕ) (hi : i < st.queryLog.length), st.queryLog[i]'hi = s(a, b) ∧ bit i = true)
  pos_disj_unv : ∀ (i : ℕ) (hi : i < st.queryLog.length), bit i = true →
    ∀ x : Fin M, ∀ u ∈ st.unvisited, st.queryLog[i]'hi ≠ s(x, u)
  cut_queried : ∀ x ∈ st.retired, ∀ u ∈ st.unvisited, s(x, u) ∈ st.queried
  pos_le_sum : #(Finset.range st.queryLog.length |>.filter (fun k ↦ bit k = true)) ≤
    st.retired.card + st.active.length

private lemma dfsInv_init (M : ℕ) (bit : ℕ → Bool) : DFSInv M bit (dfsInit M) :=
  ⟨List.nodup_nil, by simp, by simp, by simp, by simp, List.nodup_nil, Finset.empty_subset _,
    List.isChain_nil, fun _ hi ↦ by simp at hi, by simp, by simp⟩

private lemma dfsInv_card_queried {M : ℕ} {bit : ℕ → Bool} {st : DFSState M}
    (h : DFSInv M bit st) : st.queried.card = st.queryLog.length :=
  List.toFinset_card_of_nodup h.log_nodup

private lemma dfsInv_card_partition {M : ℕ} {bit : ℕ → Bool} {st : DFSState M}
    (h : DFSInv M bit st) : st.retired.card + st.active.length + st.unvisited.card = M := by
  have hdisj : Disjoint (st.retired ∪ st.active.toFinset) st.unvisited :=
    Finset.disjoint_union_left.mpr ⟨h.disj_ret_unv, h.disj_act_unv⟩
  have hcard := congrArg Finset.card h.union_univ
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint h.disj_ret_act,
    List.toFinset_card_of_nodup h.active_nodup, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

private lemma cand_min_props {M : ℕ} {bit : ℕ → Bool} {st : DFSState M} (h : DFSInv M bit st)
    {v : Fin M} (hv_act : v ∈ st.active.toFinset)
    (hC : (st.unvisited.filter (fun u ↦ s(v, u) ∉ st.queried)).Nonempty) :
    let u₀ := (st.unvisited.filter (fun u ↦ s(v, u) ∉ st.queried)).min' hC
    u₀ ∈ st.unvisited ∧ s(v, u₀) ∉ st.queryLog ∧ s(v, u₀) ∈ nonDiagSym2Finset (Fin M) ∧
      st.queryLog.length < M.choose 2 := by
  dsimp only
  set u₀ := (st.unvisited.filter (fun u ↦ s(v, u) ∉ st.queried)).min' hC
  obtain ⟨hu₀_unv, he_not_q⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hC)
  have he_not_log : s(v, u₀) ∉ st.queryLog := DFSState.mem_queried_iff.not.mp he_not_q
  have hv_ne : v ≠ u₀ := fun heq ↦ Finset.disjoint_left.mp h.disj_act_unv hv_act (heq ▸ hu₀_unv)
  have he_nd : s(v, u₀) ∈ nonDiagSym2Finset (Fin M) := by
    rw [mem_nonDiagSym2Finset_iff, Sym2.mk_isDiag_iff]; exact hv_ne
  have hq_lt : st.queryLog.length < M.choose 2 := by
    have hle := Finset.card_le_card (Finset.insert_subset he_nd h.queried_sub)
    rw [Finset.card_insert_of_notMem he_not_q, dfsInv_card_queried h, card_nonDiagSym2Finset,
      Fintype.card_fin] at hle
    omega
  exact ⟨hu₀_unv, he_not_log, he_nd, hq_lt⟩

private lemma dfsInv_step {M : ℕ} {bit : ℕ → Bool} {st : DFSState M} (h : DFSInv M bit st) :
    DFSInv M bit (dfsStep bit st) := by
  unfold dfsStep
  cases hact : st.active with
  | nil =>
    dsimp only
    split_ifs with hU
    · set u₀ := st.unvisited.min' hU
      have hu₀ : u₀ ∈ st.unvisited := Finset.min'_mem st.unvisited hU
      have hu₀_ret : u₀ ∉ st.retired := Finset.disjoint_right.mp h.disj_ret_unv hu₀
      refine ⟨List.nodup_singleton u₀, by simpa using hu₀_ret,
        h.disj_ret_unv.mono_right (Finset.erase_subset u₀ st.unvisited), by simp, ?_,
        h.log_nodup, h.queried_sub, List.isChain_singleton u₀,
        fun i hi hb x u hu ↦ h.pos_disj_unv i hi hb x u (Finset.mem_of_mem_erase hu),
        fun x hx u hu ↦ h.cut_queried x hx u (Finset.mem_of_mem_erase hu), ?_⟩
      · ext x
        have hx := Finset.ext_iff.mp h.union_univ x
        simp only [hact, List.toFinset_nil, Finset.union_empty] at hx
        by_cases hxu : x = u₀
        · subst hxu; simp
        · simpa [hxu] using hx
      · have hle := h.pos_le_sum
        simp only [hact, List.length_nil, add_zero] at hle
        simp only [List.length_singleton]; omega
    · exact h
  | cons v rest =>
    dsimp only
    have hnd_cons := List.nodup_cons.mp (hact ▸ h.active_nodup)
    have hv_act : v ∈ st.active.toFinset := by simp [hact]
    by_cases hC : (st.unvisited.filter (fun u ↦ s(v, u) ∉ st.queried)).Nonempty
    · simp only [hC, ↓reduceDIte]
      obtain ⟨hu₀_unv, he_not_log, he_nd, _⟩ := cand_min_props h hv_act hC
      set u₀ := (st.unvisited.filter (fun u ↦ s(v, u) ∉ st.queried)).min' hC
      have hlog_nd : (st.queryLog ++ [s(v, u₀)]).Nodup :=
        nodup_append_singleton h.log_nodup he_not_log
      have hq_sub : (st.queryLog ++ [s(v, u₀)]).toFinset ⊆ nonDiagSym2Finset (Fin M) := by
        intro x hx
        simp only [List.mem_toFinset, List.mem_append, List.mem_singleton] at hx
        exact hx.elim (fun h1 ↦ h.queried_sub (DFSState.mem_queried_iff.mpr h1)) (· ▸ he_nd)
      have hch_ext : (v :: rest).IsChain (fun a b ↦ ∃ (i : ℕ)
          (hi : i < (st.queryLog ++ [s(v, u₀)]).length),
          (st.queryLog ++ [s(v, u₀)])[i]'hi = s(a, b) ∧ bit i = true) := by
        refine (hact ▸ h.active_chain).imp fun a b hab ↦ ?_
        obtain ⟨i, hi, hget, hbi⟩ := hab
        refine ⟨i, by rw [List.length_append]; omega, ?_, hbi⟩
        rw [List.getElem_append_left hi]; exact hget
      by_cases hb : bit st.queryLog.length = true
      · simp only [hb, ↓reduceIte]
        have hu₀_not_act : u₀ ∉ st.active.toFinset :=
          Finset.disjoint_right.mp h.disj_act_unv hu₀_unv
        have hu₀_not_ret : u₀ ∉ st.retired := Finset.disjoint_right.mp h.disj_ret_unv hu₀_unv
        refine ⟨List.nodup_cons.mpr ⟨by simpa [hact] using List.mem_toFinset.not.mp hu₀_not_act,
            hact ▸ h.active_nodup⟩,
          by rw [List.toFinset_cons, Finset.disjoint_insert_right]
             exact ⟨hu₀_not_ret, hact ▸ h.disj_ret_act⟩,
          h.disj_ret_unv.mono_right (Finset.erase_subset u₀ st.unvisited),
          by rw [List.toFinset_cons, Finset.disjoint_insert_left]
             exact ⟨Finset.notMem_erase u₀ st.unvisited,
               (hact ▸ h.disj_act_unv).mono_right (Finset.erase_subset u₀ st.unvisited)⟩,
          ?_, hlog_nd, hq_sub,
          List.isChain_cons_cons.mpr ⟨⟨st.queryLog.length, by simp, by simp [Sym2.eq_swap], hb⟩,
            hch_ext⟩,
          ?_, fun x hx u hu ↦ DFSState.mem_queried_iff.mpr (List.mem_append_left _
            (DFSState.mem_queried_iff.mp (h.cut_queried x hx u (Finset.mem_of_mem_erase hu)))),
          ?_⟩
        · ext x
          have hx := Finset.ext_iff.mp h.union_univ x
          by_cases hxu : x = u₀
          · subst hxu; simp
          · simpa [hact, hxu] using hx
        · intro i hi hbi x u hu heq
          obtain ⟨hu_ne, hu_unv⟩ := Finset.mem_erase.mp hu
          rw [List.length_append, List.length_singleton] at hi
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
          · rw [List.getElem_append_left hlt] at heq
            exact h.pos_disj_unv i hlt hbi x u hu_unv heq
          · simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
              List.getElem_cons_zero] at heq
            rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
            · exact hu_ne rfl
            · exact Finset.disjoint_left.mp h.disj_act_unv hv_act hu_unv
        · dsimp only
          rw [List.length_append, List.length_singleton, Finset.range_add_one,
            Finset.filter_insert]
          simp only [hb, ↓reduceIte, List.length_cons]
          rw [Finset.card_insert_of_notMem (by simp)]
          have hle := h.pos_le_sum; rw [hact, List.length_cons] at hle; omega
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hact ▸ h.active_nodup, hact ▸ h.disj_ret_act, h.disj_ret_unv,
          hact ▸ h.disj_act_unv, hact ▸ h.union_univ, hlog_nd, hq_sub, hch_ext, ?_,
          fun x hx u hu ↦ DFSState.mem_queried_iff.mpr
            (List.mem_append_left _ (DFSState.mem_queried_iff.mp (h.cut_queried x hx u hu))),
          ?_⟩
        · intro i hi hbi x u hu
          rw [List.length_append, List.length_singleton] at hi
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
          · rw [List.getElem_append_left hlt]; exact h.pos_disj_unv i hlt hbi x u hu
          · exact (hb hbi).elim
        · dsimp only
          rw [List.length_append, List.length_singleton, Finset.range_add_one,
            Finset.filter_insert]
          simp only [hb]
          simpa [hact] using h.pos_le_sum
    · simp only [hC, ↓reduceDIte]
      have hcand_empty : ∀ u ∈ st.unvisited, s(v, u) ∈ st.queried := fun u hu ↦ by
        by_contra hnq; exact hC ⟨u, Finset.mem_filter.mpr ⟨hu, hnq⟩⟩
      have hv_not_ret : v ∉ st.retired := Finset.disjoint_right.mp h.disj_ret_act hv_act
      have hv_not_unv : v ∉ st.unvisited := Finset.disjoint_left.mp h.disj_act_unv hv_act
      refine ⟨hnd_cons.2,
        Finset.disjoint_insert_left.mpr ⟨List.mem_toFinset.not.mpr hnd_cons.1,
          h.disj_ret_act.mono_right (by simp [hact])⟩,
        Finset.disjoint_insert_left.mpr ⟨hv_not_unv, h.disj_ret_unv⟩,
        h.disj_act_unv.mono_left (by simp [hact]), ?_, h.log_nodup, h.queried_sub,
        by have hch := hact ▸ h.active_chain
           cases rest with
           | nil => exact List.isChain_nil
           | cons w ws => exact (List.isChain_cons_cons.mp hch).2,
        h.pos_disj_unv,
        fun x hx u hu ↦ (Finset.mem_insert.mp hx).elim
          (fun hxv ↦ hxv ▸ hcand_empty u hu) (fun hx' ↦ h.cut_queried x hx' u hu), ?_⟩
      · ext x
        have hx := Finset.ext_iff.mp h.union_univ x
        simpa [hact, Finset.insert_union, Finset.union_assoc, or_left_comm, or_assoc] using hx
      · dsimp only
        have hle := h.pos_le_sum
        rw [hact, List.length_cons] at hle
        rw [Finset.card_insert_of_notMem hv_not_ret]; omega

private lemma dfsInv_iterate (M : ℕ) (bit : ℕ → Bool) (t : ℕ) :
    DFSInv M bit ((dfsStep bit)^[t] (dfsInit M)) := by
  induction t with
  | zero => exact dfsInv_init M bit
  | succ t ih => rw [Function.iterate_succ_apply']; exact dfsInv_step ih

private lemma dfsStep_queryLog_prefix {M : ℕ} (bit : ℕ → Bool) (st : DFSState M) :
    st.queryLog <+: (dfsStep bit st).queryLog := by
  unfold dfsStep
  cases st.active with
  | nil => dsimp only; split_ifs <;> exact List.prefix_rfl
  | cons v rest => dsimp only; split_ifs <;> simp [List.prefix_append]

private lemma dfsStep_iterate_queryLog_prefix (M : ℕ) (bit : ℕ → Bool) {s t : ℕ} (hst : s ≤ t) :
    ((dfsStep bit)^[s] (dfsInit M)).queryLog <+: ((dfsStep bit)^[t] (dfsInit M)).queryLog := by
  induction hst with
  | refl => exact List.prefix_rfl
  | @step m _ ih =>
    rw [Function.iterate_succ_apply']; exact ih.trans (dfsStep_queryLog_prefix bit _)

private def dfsPotential {M : ℕ} (st : DFSState M) : ℕ :=
  2 * st.unvisited.card + st.active.length + (M.choose 2 - st.queryLog.length)

private lemma dfsPotential_step_lt {M : ℕ} {bit : ℕ → Bool} {st : DFSState M}
    (h : DFSInv M bit st) (hnt : st.active ≠ [] ∨ st.unvisited.Nonempty) :
    dfsPotential (dfsStep bit st) < dfsPotential st := by
  unfold dfsStep dfsPotential
  cases hact : st.active with
  | nil =>
    have hU : st.unvisited.Nonempty := hnt.resolve_left (by simp [hact])
    simp only [hU, ↓reduceDIte, List.length_nil, List.length_singleton]
    have hcard := Finset.card_erase_add_one (Finset.min'_mem _ hU)
    omega
  | cons v rest =>
    dsimp only
    have hv_act : v ∈ st.active.toFinset := by simp [hact]
    split_ifs with hC hb
    · obtain ⟨hu₀_unv, _, _, hq_lt⟩ := cand_min_props h hv_act hC
      have hcard_u := Finset.card_erase_add_one hu₀_unv
      simp only [List.length_cons, List.length_append]; omega
    · obtain ⟨_, _, _, hq_lt⟩ := cand_min_props h hv_act hC
      simp only [List.length_cons, List.length_append]; omega
    · simp only [List.length_cons]; omega

private lemma dfsStep_of_nil_empty {M : ℕ} {bit : ℕ → Bool} {st : DFSState M}
    (ha : st.active = []) (hu : st.unvisited = ∅) : dfsStep bit st = st := by
  unfold dfsStep; rw [ha]; simp [hu]

private lemma dfsStep_terminal_of_horizon (M : ℕ) (bit : ℕ → Bool) :
    ((dfsStep bit)^[2 * M + M.choose 2] (dfsInit M)).active = [] ∧
      ((dfsStep bit)^[2 * M + M.choose 2] (dfsInit M)).unvisited = ∅ := by
  set T := 2 * M + M.choose 2
  let run : ℕ → DFSState M := fun t ↦ (dfsStep bit)^[t] (dfsInit M)
  change (run T).active = [] ∧ (run T).unvisited = ∅
  have hbound : ∀ t : ℕ, ((run t).active = [] ∧ (run t).unvisited = ∅) ∨
      dfsPotential (run t) + t ≤ T := fun t ↦ by
    induction t with
    | zero => right; simp [run, dfsPotential, dfsInit, T]
    | succ t ih =>
      have hsucc : run (t + 1) = dfsStep bit (run t) := Function.iterate_succ_apply' _ t _
      rw [hsucc]
      rcases ih with ⟨hact, hunv⟩ | hle
      · left; rw [dfsStep_of_nil_empty hact hunv]; exact ⟨hact, hunv⟩
      · by_cases hterm : (run t).active = [] ∧ (run t).unvisited = ∅
        · left; rw [dfsStep_of_nil_empty hterm.1 hterm.2]; exact hterm
        · right
          have hnt : (run t).active ≠ [] ∨ (run t).unvisited.Nonempty :=
            (eq_or_ne (run t).active []).elim
              (fun ha ↦ Or.inr (Finset.nonempty_iff_ne_empty.mpr fun hu ↦ hterm ⟨ha, hu⟩)) Or.inl
          have hinv : DFSInv M bit (run t) := dfsInv_iterate M bit t
          have hlt := dfsPotential_step_lt hinv hnt; omega
  rcases hbound T with hterm | hle
  · exact hterm
  · have hp0 : dfsPotential (run T) = 0 := by omega
    simp only [dfsPotential] at hp0
    exact ⟨List.eq_nil_of_length_eq_zero (by omega), Finset.card_eq_zero.mp (by omega)⟩

/-- **DFS vertex-partition identity**: at every step `t`, `retired.card + active.length +
unvisited.card = M`. -/
theorem dfsRun_card_partition {M : ℕ} (ω : Fin (M.choose 2) → Bool) (t : ℕ) :
    (dfsRun ω t).retired.card + (dfsRun ω t).active.length + (dfsRun ω t).unvisited.card = M :=
  dfsInv_card_partition (dfsInv_iterate M (tapeBit ω) t)

/-- **DFS retired-count step bound**: at each step `t → t + 1`, `retired.card` either stays
constant or increases by `1`. -/
theorem dfsRun_retired_step {M : ℕ} (ω : Fin (M.choose 2) → Bool) (t : ℕ) :
    (dfsRun ω (t + 1)).retired.card = (dfsRun ω t).retired.card ∨
      (dfsRun ω (t + 1)).retired.card = (dfsRun ω t).retired.card + 1 := by
  have hinv := dfsInv_iterate M (tapeBit ω) t
  rw [dfsRun_succ]
  set st := dfsRun ω t
  have hdisj : Disjoint st.retired st.active.toFinset := hinv.disj_ret_act
  unfold dfsStep
  cases hact : st.active with
  | nil => dsimp only; split_ifs <;> exact Or.inl rfl
  | cons v rest =>
    dsimp only
    by_cases hC : (st.unvisited.filter (fun u ↦ s(v, u) ∉ st.queried)).Nonempty
    · simp only [hC, ↓reduceDIte]
      by_cases hb : (if hk : st.queryLog.length < M.choose 2 then ω ⟨st.queryLog.length, hk⟩
        else false) = true <;> simp [hb]
    · simp only [hC, ↓reduceDIte]
      have hv_act : v ∈ st.active.toFinset := by simp [hact]
      exact Or.inr (Finset.card_insert_of_notMem (Finset.disjoint_right.mp hdisj hv_act))

/-- **DFS finite-horizon exhaustion**: after `2 * M + M.choose 2` steps, all `M` vertices of
`Fin M` are retired. -/
theorem dfsRun_retired_terminal {M : ℕ} (ω : Fin (M.choose 2) → Bool) :
    (dfsRun ω (2 * M + M.choose 2)).retired.card = M := by
  obtain ⟨hact, hunv⟩ := dfsStep_terminal_of_horizon M (tapeBit ω)
  have hpart := dfsRun_card_partition ω (2 * M + M.choose 2)
  rw [dfsRun_def] at hpart ⊢
  rw [hact, hunv] at hpart
  simpa using hpart

private noncomputable def remPairs {M : ℕ} (Q : Finset (Sym2 (Fin M))) : List (Sym2 (Fin M)) :=
  (nonDiagSym2Finset (Fin M)).toList.filter (fun e ↦ decide (e ∉ Q))

private lemma mem_remPairs_iff {M : ℕ} {Q : Finset (Sym2 (Fin M))} {e : Sym2 (Fin M)} :
    e ∈ remPairs Q ↔ e ∈ nonDiagSym2Finset (Fin M) ∧ e ∉ Q := by simp [remPairs]

private noncomputable def fullPairOrder (M : ℕ) (bit : ℕ → Bool) : List (Sym2 (Fin M)) :=
  let stT := (dfsStep bit)^[2 * M + M.choose 2] (dfsInit M)
  stT.queryLog ++ remPairs stT.queried

private lemma fullPairOrder_nodup (M : ℕ) (bit : ℕ → Bool) : (fullPairOrder M bit).Nodup := by
  have hinv := dfsInv_iterate M bit (2 * M + M.choose 2)
  refine List.nodup_append.mpr ⟨hinv.log_nodup, (Finset.nodup_toList _).filter _,
    fun e he1 _ he2 heq ↦ ?_⟩
  exact (mem_remPairs_iff.mp (heq ▸ he2)).2 (DFSState.mem_queried_iff.mpr he1)

private lemma mem_fullPairOrder_iff (M : ℕ) (bit : ℕ → Bool) {e : Sym2 (Fin M)} :
    e ∈ fullPairOrder M bit ↔ e ∈ nonDiagSym2Finset (Fin M) := by
  have hinv := dfsInv_iterate M bit (2 * M + M.choose 2)
  rw [fullPairOrder, List.mem_append, ← DFSState.mem_queried_iff, mem_remPairs_iff]
  exact ⟨fun h ↦ h.elim (fun hQ ↦ hinv.queried_sub hQ) And.left,
    fun hnd ↦ if hQ : e ∈ ((dfsStep bit)^[2 * M + M.choose 2] (dfsInit M)).queried
      then Or.inl hQ else Or.inr ⟨hnd, hQ⟩⟩

private lemma fullPairOrder_length (M : ℕ) (bit : ℕ → Bool) :
    (fullPairOrder M bit).length = M.choose 2 := by
  have hset : (fullPairOrder M bit).toFinset = nonDiagSym2Finset (Fin M) := by
    ext e; simp [mem_fullPairOrder_iff]
  rw [← List.toFinset_card_of_nodup (fullPairOrder_nodup M bit), hset, card_nonDiagSym2Finset,
    Fintype.card_fin]

private noncomputable def tapeEdgeFinset {M : ℕ} (ω : Fin (M.choose 2) → Bool) :
    Finset (Sym2 (Fin M)) :=
  ((Finset.univ : Finset (Fin (M.choose 2))).filter (fun i ↦ ω i = true)).image
    (fun i ↦ (fullPairOrder M (tapeBit ω))[i.1]'(by rw [fullPairOrder_length]; exact i.2))

private lemma getElem_fullPairOrder_mem_tapeEdgeFinset_iff {M : ℕ}
    (ω : Fin (M.choose 2) → Bool) (i : Fin (M.choose 2)) :
    (fullPairOrder M (tapeBit ω))[i.1]'(by rw [fullPairOrder_length]; exact i.2) ∈
      tapeEdgeFinset ω ↔ ω i = true := by
  have hnd := fullPairOrder_nodup M (tapeBit ω)
  simp only [tapeEdgeFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj, heq⟩ ↦ Fin.ext (hnd.getElem_inj_iff.mp heq) ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩

private lemma card_tapeEdgeFinset {M : ℕ} (ω : Fin (M.choose 2) → Bool) :
    (tapeEdgeFinset ω).card =
      #(Finset.univ.filter (fun i : Fin (M.choose 2) ↦ ω i = true)) := by
  have hnd := fullPairOrder_nodup M (tapeBit ω)
  exact Finset.card_image_of_injective _ fun i j hij ↦ Fin.ext (hnd.getElem_inj_iff.mp hij)

private lemma tapeEdgeFinset_sub_nonDiag {M : ℕ} (ω : Fin (M.choose 2) → Bool) :
    tapeEdgeFinset ω ⊆ nonDiagSym2Finset (Fin M) := by
  intro e he
  simp only [tapeEdgeFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨_, -, rfl⟩ := he
  exact (mem_fullPairOrder_iff M (tapeBit ω)).mp (List.getElem_mem _)

private noncomputable def tapeToGraphFun {M : ℕ} (ω : Fin (M.choose 2) → Bool) :
    SimpleGraph (Fin M) :=
  fromEdgeSet (tapeEdgeFinset ω : Set (Sym2 (Fin M)))

private lemma edgeSet_tapeToGraphFun {M : ℕ} (ω : Fin (M.choose 2) → Bool) :
    (tapeToGraphFun ω).edgeSet = (tapeEdgeFinset ω : Set (Sym2 (Fin M))) := by
  rw [tapeToGraphFun, edgeSet_fromEdgeSet]; ext e
  simp only [Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, mem_nonDiagSym2Finset_iff.mp (tapeEdgeFinset_sub_nonDiag ω h)⟩⟩

private lemma dfsStep_agree_step {M : ℕ} {b₁ b₂ : ℕ → Bool} {m : ℕ}
    (hagree : ∀ k < m, b₁ k = b₂ k) (st : DFSState M) (hle : st.queryLog.length ≤ m) :
    (dfsStep b₁ st = dfsStep b₂ st ∧ (dfsStep b₁ st).queryLog.length ≤ m) ∨
      ∃ p : List (Sym2 (Fin M)), p.length = m + 1 ∧
        p <+: (dfsStep b₁ st).queryLog ∧ p <+: (dfsStep b₂ st).queryLog := by
  unfold dfsStep
  cases st.active with
  | nil => left; dsimp only; split_ifs <;> exact ⟨rfl, hle⟩
  | cons v rest =>
    dsimp only
    by_cases hC : (st.unvisited.filter (fun u ↦ s(v, u) ∉ st.queried)).Nonempty
    · simp only [hC, ↓reduceDIte]
      rcases lt_or_eq_of_le hle with hlt | heq
      · left
        rw [hagree _ hlt]
        refine ⟨rfl, ?_⟩
        split_ifs <;> (simp only [List.length_append, List.length_singleton]; omega)
      · right
        set e := s(v, (st.unvisited.filter (fun u ↦ s(v, u) ∉ st.queried)).min' hC)
        refine ⟨st.queryLog ++ [e], by simp [heq], ?_, ?_⟩ <;> (split_ifs <;> exact List.prefix_rfl)
    · left; simp only [hC, ↓reduceDIte]; exact ⟨trivial, hle⟩

private lemma getElem_of_prefix {α : Type*} {p l : List α} (hp : p <+: l) {k : ℕ}
    (hk : k < p.length) (hkl : k < l.length) : l[k]'hkl = p[k]'hk := by
  obtain ⟨r, rfl⟩ := hp; exact List.getElem_append_left hk

private lemma fullPairOrder_getElem_eq_of_agree_lt (M : ℕ) {b₁ b₂ : ℕ → Bool}
    (i : Fin (M.choose 2)) (hagree : ∀ k < i.1, b₁ k = b₂ k) :
    (fullPairOrder M b₁)[i.1]'(by rw [fullPairOrder_length]; exact i.2) =
      (fullPairOrder M b₂)[i.1]'(by rw [fullPairOrder_length]; exact i.2) := by
  have hiter : ∀ t : ℕ,
      ((dfsStep b₁)^[t] (dfsInit M) = (dfsStep b₂)^[t] (dfsInit M) ∧
        ((dfsStep b₁)^[t] (dfsInit M)).queryLog.length ≤ i.1) ∨
      ∃ p : List (Sym2 (Fin M)), p.length = i.1 + 1 ∧
        p <+: ((dfsStep b₁)^[t] (dfsInit M)).queryLog ∧
        p <+: ((dfsStep b₂)^[t] (dfsInit M)).queryLog := fun t ↦ by
    induction t with
    | zero => left; simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rcases ih with ⟨heq_t, hle⟩ | ⟨p, hp_len, hp1, hp2⟩
      · rw [← heq_t]; exact dfsStep_agree_step hagree _ hle
      · exact Or.inr ⟨p, hp_len, hp1.trans (dfsStep_queryLog_prefix b₁ _),
          hp2.trans (dfsStep_queryLog_prefix b₂ _)⟩
  rcases hiter (2 * M + M.choose 2) with ⟨hT, _⟩ | ⟨p, hp_len, hp1, hp2⟩
  · have hfull : fullPairOrder M b₁ = fullPairOrder M b₂ := by simp only [fullPairOrder, hT]
    simp [hfull]
  · have hip : i.1 < p.length := by omega
    have h1 : p <+: fullPairOrder M b₁ := hp1.trans (List.prefix_append _ _)
    have h2 : p <+: fullPairOrder M b₂ := hp2.trans (List.prefix_append _ _)
    exact (getElem_of_prefix h1 hip _).trans (getElem_of_prefix h2 hip _).symm

private lemma tapeToGraphFun_bijective (M : ℕ) :
    Function.Bijective (tapeToGraphFun (M := M)) := by
  classical
  have hinj : Function.Injective (tapeToGraphFun (M := M)) := by
    intro ω₁ ω₂ hEq
    by_contra hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    set D := Finset.univ.filter (fun j : Fin (M.choose 2) ↦ ω₁ j ≠ ω₂ j)
    have hD : D.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ := D.min' hD
    have hi₀_ne : ω₁ i₀ ≠ ω₂ i₀ := (Finset.mem_filter.mp (Finset.min'_mem D hD)).2
    have hagree : ∀ k < i₀.1, tapeBit ω₁ k = tapeBit ω₂ k := fun k hk ↦ by
      have hk_lt : k < M.choose 2 := lt_trans hk i₀.2
      have hnotMem : (⟨k, hk_lt⟩ : Fin (M.choose 2)) ∉ D := fun hm ↦
        (Finset.min'_le D ⟨k, hk_lt⟩ hm).not_gt hk
      have heq_k : ω₁ ⟨k, hk_lt⟩ = ω₂ ⟨k, hk_lt⟩ := by simpa [D] using hnotMem
      simp [tapeBit, hk_lt, heq_k]
    have hpair_eq := fullPairOrder_getElem_eq_of_agree_lt M i₀ hagree
    have hedge_eq := congrArg edgeSet hEq
    rw [edgeSet_tapeToGraphFun, edgeSet_tapeToGraphFun, Finset.coe_inj] at hedge_eq
    have hm1 := getElem_fullPairOrder_mem_tapeEdgeFinset_iff ω₁ i₀
    have hm2 := getElem_fullPairOrder_mem_tapeEdgeFinset_iff ω₂ i₀
    rw [hpair_eq, hedge_eq] at hm1
    exact hi₀_ne (Bool.eq_iff_iff.mpr (hm1.symm.trans hm2))
  have hcard : Fintype.card (Fin (M.choose 2) → Bool) = Fintype.card (SimpleGraph (Fin M)) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      natCard_simpleGraph, Fintype.card_fin]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-- **DFS tape-to-graph equivalence**: deterministic bijection `(Fin (M.choose 2) → Bool) ≃
SimpleGraph (Fin M)` induced by depth-first graph exploration on `Fin M`. -/
noncomputable def dfsTapeEquiv (M : ℕ) : (Fin (M.choose 2) → Bool) ≃ SimpleGraph (Fin M) :=
  Equiv.ofBijective tapeToGraphFun (tapeToGraphFun_bijective M)

/-- **Present-edge count preservation**: for every binary query tape `ω : Fin (M.choose 2) → Bool`,
`dfsTapeEquiv M ω` has as many edges as `true` entries in `ω`. -/
theorem dfsTapeEquiv_edgeSet_ncard {M : ℕ} (ω : Fin (M.choose 2) → Bool) :
    (dfsTapeEquiv M ω).edgeSet.ncard =
      #(Finset.univ.filter (fun i : Fin (M.choose 2) ↦ ω i = true)) := by
  change (tapeToGraphFun ω).edgeSet.ncard = _
  rw [edgeSet_tapeToGraphFun, Set.ncard_coe_finset, card_tapeEdgeFinset]

/-- **Measure-preserving DFS pushforward**: pushing the product Bernoulli measure
`Measure.pi (fun _ : Fin (M.choose 2) ↦ Ber(true, false, p))` forward along `dfsTapeEquiv M`
yields the binomial random graph measure `G(Fin M, p)`. -/
theorem map_dfsTapeEquiv_bernoulli (M : ℕ) (p : unitInterval) :
    (Measure.pi fun _ : Fin (M.choose 2) ↦ Ber(true, false, p)).map (dfsTapeEquiv M) =
      G(Fin M, p) := by
  classical
  ext A
  have hfin : A.Finite := Set.toFinite A
  rw [(Set.Finite.coe_toFinset hfin).symm, ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton G)]
  set ω := (dfsTapeEquiv M).symm G
  have hpre : dfsTapeEquiv M ⁻¹' {G} = {ω} := by ext b; simp [ω, Equiv.eq_symm_apply]
  have hpi : ({ω} : Set (Fin (M.choose 2) → Bool)) =
      Set.univ.pi (fun i : Fin (M.choose 2) ↦ ({ω i} : Set Bool)) := by
    ext b; simp [funext_iff]
  rw [hpre, hpi, Measure.pi_pi]
  have hfac : ∀ i : Fin (M.choose 2), Ber(true, false, p) {ω i} =
      if ω i = true then (toNNReal p : ℝ≥0∞) else (toNNReal (σ p) : ℝ≥0∞) := fun i ↦ by
    cases ω i <;> simp
  simp_rw [hfac]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcard1 : #(Finset.univ.filter (fun i : Fin (M.choose 2) ↦ ω i = true)) =
      G.edgeSet.ncard := by
    rw [← (dfsTapeEquiv M).apply_symm_apply G, dfsTapeEquiv_edgeSet_ncard]
  have hcard0 : #(Finset.univ.filter (fun i : Fin (M.choose 2) ↦ ¬ ω i = true)) =
      M.choose 2 - G.edgeSet.ncard := by
    have hcomp : Finset.univ.filter (fun i : Fin (M.choose 2) ↦ ¬ ω i = true) =
        Finset.univ \ Finset.univ.filter (fun i : Fin (M.choose 2) ↦ ω i = true) := by
      ext i; simp
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
      Fintype.card_fin, hcard1]
  rw [hcard1, hcard0, binomialRandom_singleton, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma exists_isPath_of_isChain_of_nodup {V : Type*} {G : SimpleGraph V} :
    ∀ {L : List V}, L ≠ [] → L.Nodup → L.IsChain G.Adj →
      ∃ (u v : V) (w : G.Walk u v), w.IsPath ∧ w.support = L
  | [x], _, _, _ => ⟨x, x, Walk.nil, Walk.IsPath.nil, rfl⟩
  | x :: y :: rest, _, hnd, hch => by
    obtain ⟨hadj, hch'⟩ := List.isChain_cons_cons.mp hch
    obtain ⟨hx_not, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨u', v', w', hw', hsupp'⟩ :=
      exists_isPath_of_isChain_of_nodup (List.cons_ne_nil y rest) hnd' hch'
    have hy : u' = y := by
      cases w' with
      | nil => exact (List.cons.inj hsupp').1
      | cons _ _ => exact (List.cons.inj hsupp').1
    subst hy
    exact ⟨x, v', Walk.cons hadj w', Walk.IsPath.cons hw' (hsupp' ▸ hx_not), by simp [hsupp']⟩

private lemma dfsRun_stabilizes {M : ℕ} (ω : Fin (M.choose 2) → Bool) (t : ℕ) :
    ∃ s ≤ 2 * M + M.choose 2, dfsRun ω t = dfsRun ω s := by
  set T := 2 * M + M.choose 2
  rcases le_or_gt t T with ht | ht
  · exact ⟨t, ht, rfl⟩
  · refine ⟨T, le_refl T, ?_⟩
    obtain ⟨hact, hunv⟩ := dfsStep_terminal_of_horizon M (tapeBit ω)
    have hfix : ∀ d : ℕ, dfsRun ω (T + d) = dfsRun ω T := fun d ↦ by
      induction d with
      | zero => rfl
      | succ d ih => rw [Nat.add_succ, dfsRun_succ, ih]; exact dfsStep_of_nil_empty hact hunv
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht.le
    exact hfix d

private lemma queryLog_getElem_eq_fullPairOrder {M : ℕ} (ω : Fin (M.choose 2) → Bool)
    {s : ℕ} (hs : s ≤ 2 * M + M.choose 2) {i : ℕ} (hi : i < (dfsRun ω s).queryLog.length) :
    ∃ hi_c : i < M.choose 2,
      (fullPairOrder M (tapeBit ω))[i]'(by rw [fullPairOrder_length]; exact hi_c) =
        (dfsRun ω s).queryLog[i]'hi := by
  have hpref : (dfsRun ω s).queryLog <+: fullPairOrder M (tapeBit ω) :=
    (dfsStep_iterate_queryLog_prefix M (tapeBit ω) hs).trans (List.prefix_append _ _)
  have hi_full : i < (fullPairOrder M (tapeBit ω)).length := lt_of_lt_of_le hi hpref.length_le
  have hi_c : i < M.choose 2 := by rwa [fullPairOrder_length] at hi_full
  exact ⟨hi_c, getElem_of_prefix hpref hi hi_full⟩

/-- **DFS active-stack simple-path invariant**: whenever `(dfsRun ω t).active` is nonempty, it is
the support of a simple path in `dfsTapeEquiv M ω`. -/
theorem dfsRun_active_exists_isPath {M : ℕ} (ω : Fin (M.choose 2) → Bool) (t : ℕ)
    (hne : (dfsRun ω t).active ≠ []) :
    ∃ (u v : Fin M) (w : (dfsTapeEquiv M ω).Walk u v),
      w.IsPath ∧ w.support = (dfsRun ω t).active := by
  obtain ⟨s, hs, heq⟩ := dfsRun_stabilizes ω t
  rw [heq] at hne ⊢
  have hinv : DFSInv M (tapeBit ω) (dfsRun ω s) := dfsInv_iterate M (tapeBit ω) s
  refine exists_isPath_of_isChain_of_nodup hne hinv.active_nodup
    (hinv.active_chain.imp fun a b hab ↦ ?_)
  obtain ⟨i, hi, hget, hbi⟩ := hab
  obtain ⟨hi_c, hfull⟩ := queryLog_getElem_eq_fullPairOrder ω hs hi
  have hωi : ω ⟨i, hi_c⟩ = true := by simpa [tapeBit, hi_c] using hbi
  have hm := (getElem_fullPairOrder_mem_tapeEdgeFinset_iff ω ⟨i, hi_c⟩).mpr hωi
  change (fullPairOrder M (tapeBit ω))[i]'(by rw [fullPairOrder_length]; exact hi_c) ∈
    tapeEdgeFinset ω at hm
  rw [hfull, hget] at hm
  change (tapeToGraphFun ω).Adj a b
  rw [← (tapeToGraphFun ω).mem_edgeSet, edgeSet_tapeToGraphFun]
  exact hm

/-- **DFS empty `S × U` cut invariant**: at every step `t`, no edge of `dfsTapeEquiv M ω` joins a
retired vertex in `(dfsRun ω t).retired` to an unvisited vertex in `(dfsRun ω t).unvisited`. -/
theorem dfsRun_not_adj_retired_unvisited {M : ℕ} (ω : Fin (M.choose 2) → Bool) (t : ℕ)
    {x u : Fin M} (hx : x ∈ (dfsRun ω t).retired) (hu : u ∈ (dfsRun ω t).unvisited) :
    ¬ (dfsTapeEquiv M ω).Adj x u := by
  obtain ⟨s, hs, heq⟩ := dfsRun_stabilizes ω t
  rw [heq] at hx hu
  have hinv : DFSInv M (tapeBit ω) (dfsRun ω s) := dfsInv_iterate M (tapeBit ω) s
  have hq : s(x, u) ∈ (dfsRun ω s).queryLog :=
    DFSState.mem_queried_iff.mp (hinv.cut_queried x hx u hu)
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hq
  obtain ⟨hi_c, hfull⟩ := queryLog_getElem_eq_fullPairOrder ω hs hi
  intro hadj
  have hmem : s(x, u) ∈ (tapeToGraphFun ω).edgeSet := (tapeToGraphFun ω).mem_edgeSet.mpr hadj
  rw [edgeSet_tapeToGraphFun, Finset.mem_coe, ← hget, ← hfull] at hmem
  have hωi : ω ⟨i, hi_c⟩ = true :=
    (getElem_fullPairOrder_mem_tapeEdgeFinset_iff ω ⟨i, hi_c⟩).mp hmem
  exact hinv.pos_disj_unv i hi (by simp [tapeBit, hi_c, hωi]) x u hu hget

/-- **DFS queried `S × U` cut invariant**: at every step `t`, every unordered pair between
`(dfsRun ω t).retired` and `(dfsRun ω t).unvisited` has already been queried. -/
theorem dfsRun_mem_queried_retired_unvisited {M : ℕ} (ω : Fin (M.choose 2) → Bool) (t : ℕ)
    {x u : Fin M} (hx : x ∈ (dfsRun ω t).retired) (hu : u ∈ (dfsRun ω t).unvisited) :
    s(x, u) ∈ (dfsRun ω t).queried :=
  (dfsInv_iterate M (tapeBit ω) t).cut_queried x hx u hu

/-- **DFS queried-pair cardinality lower bound**: at every step `t`,
`retired.card * unvisited.card ≤ queried.card`. -/
theorem dfsRun_mul_le_card_queried {M : ℕ} (ω : Fin (M.choose 2) → Bool) (t : ℕ) :
    (dfsRun ω t).retired.card * (dfsRun ω t).unvisited.card ≤ (dfsRun ω t).queried.card := by
  have hinv := dfsInv_iterate M (tapeBit ω) t
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p : Fin M × Fin M ↦ s(p.1, p.2))
    (fun p hp ↦ hinv.cut_queried p.1 (Finset.mem_product.mp hp).1 p.2
      (Finset.mem_product.mp hp).2) ?_
  intro p₁ hp₁ p₂ hp₂ heq
  rcases p₁ with ⟨x₁, u₁⟩; rcases p₂ with ⟨x₂, u₂⟩
  obtain ⟨hx₁, _⟩ := Finset.mem_product.mp hp₁
  obtain ⟨_, hu₂⟩ := Finset.mem_product.mp hp₂
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (Finset.disjoint_left.mp hinv.disj_ret_unv hx₁ hu₂).elim

/-- **DFS positive-query upper bound**: at every step `t`, the number of `true` entries among the
first `(dfsRun ω t).queried.card` positions of `ω` is at most
`(dfsRun ω t).retired.card + (dfsRun ω t).active.length`. -/
theorem dfsRun_posQuery_le {M : ℕ} (ω : Fin (M.choose 2) → Bool) (t : ℕ) :
    #(Finset.univ.filter (fun i : Fin (M.choose 2) ↦
        i.1 < (dfsRun ω t).queried.card ∧ ω i = true)) ≤
      (dfsRun ω t).retired.card + (dfsRun ω t).active.length := by
  have hinv := dfsInv_iterate M (tapeBit ω) t
  have hq_eq : (dfsRun ω t).queried.card = (dfsRun ω t).queryLog.length :=
    dfsInv_card_queried hinv
  refine (Finset.card_le_card_of_injOn (fun i : Fin (M.choose 2) ↦ i.1) ?_
    fun _ _ _ _ hij ↦ Fin.ext hij).trans hinv.pos_le_sum
  intro i hi
  obtain ⟨hlt, htrue⟩ := (Finset.mem_filter.mp hi).2
  rw [hq_eq] at hlt
  exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hlt, by simp [tapeBit, i.2, htrue]⟩)

end DFSExploration

/-! ### 3. Krivelevich–Sudakov quantitative long-path and giant-component tail bounds -/

section QuantitativeBounds

private lemma exists_step_eq_of_step_zero_one {T : ℕ} {f : ℕ → ℕ} (h0 : f 0 = 0)
    (hstep : ∀ t, f (t + 1) = f t ∨ f (t + 1) = f t + 1) {s : ℕ} (hs : s ≤ f T) :
    ∃ t ≤ T, f t = s := by
  induction T generalizing s with
  | zero => rw [h0] at hs; exact ⟨0, le_refl 0, by omega⟩
  | succ T ih =>
    rcases le_or_gt s (f T) with hle | hgt
    · obtain ⟨t, ht, hft⟩ := ih hle; exact ⟨t, Nat.le_succ_of_le ht, hft⟩
    · rcases hstep T with heq | hinc
      · omega
      · exact ⟨T + 1, le_refl _, by omega⟩

private lemma krivelevich_sudakov_algebra {η : ℝ} {M : ℕ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hM : ⌈12 / η⌉₊ ≤ M) {p : ℝ} (hp : (1 + η) / (M : ℝ) ≤ p) :
    let sStar : ℕ := ⌊η * (M : ℝ) / 3⌋₊
    let α : ℝ := η ^ 2 / 36
    let N₀ : ℕ := ⌈(sStar : ℝ) * ((M : ℝ) - (sStar : ℝ) - α * (M : ℝ))⌉₊
    sStar ≤ M ∧ N₀ ≤ M.choose 2 ∧
      (sStar : ℝ) + α * (M : ℝ) ≤ (1 - η / 6) * ((N₀ : ℝ) * p) ∧
      η ^ 3 / 3000 * (M : ℝ) ≤ (N₀ : ℝ) * p * (η / 6) ^ 2 / 2 := by
  dsimp only
  set sStar : ℕ := ⌊η * (M : ℝ) / 3⌋₊
  set α : ℝ := η ^ 2 / 36
  set N₀ : ℕ := ⌈(sStar : ℝ) * ((M : ℝ) - (sStar : ℝ) - α * (M : ℝ))⌉₊
  have h12_div : 12 / η ≤ (M : ℝ) := (Nat.le_ceil (12 / η)).trans (by exact_mod_cast hM)
  have hηM : 12 ≤ η * (M : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left h12_div hη0.le
    rwa [mul_div_cancel₀ 12 hη0.ne'] at hmul
  have hM24 : (24 : ℝ) ≤ (M : ℝ) := by nlinarith
  have hM_pos : 0 < (M : ℝ) := by linarith
  have hs_le : (sStar : ℝ) ≤ η * (M : ℝ) / 3 := Nat.floor_le (by positivity)
  have hs_gt : η * (M : ℝ) / 4 < (sStar : ℝ) := by linarith [Nat.sub_one_lt_floor (η * (M : ℝ) / 3)]
  have hs_pos : 0 < (sStar : ℝ) := lt_trans (by positivity) hs_gt
  have hs_le_M6 : (sStar : ℝ) ≤ (M : ℝ) / 6 := by nlinarith
  have hs_nat_le_M : sStar ≤ M := Nat.cast_le (α := ℝ) |>.mp (by linarith)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_le : α ≤ 1 / 144 := by dsimp only [α]; nlinarith
  have hrem_ge : (3 / 4 : ℝ) * (M : ℝ) ≤ (M : ℝ) - (sStar : ℝ) - α * (M : ℝ) := by nlinarith
  have hN₀_ge : (sStar : ℝ) * ((M : ℝ) - (sStar : ℝ) - α * (M : ℝ)) ≤ (N₀ : ℝ) := Nat.le_ceil _
  have hN₀_le_choose : N₀ ≤ M.choose 2 := by
    refine Nat.ceil_le.mpr ?_; rw [Nat.cast_choose_two]
    have hαM : 0 ≤ α * (M : ℝ) := mul_nonneg hα_pos.le hM_pos.le
    have hprod_le := mul_le_mul hs_le_M6
      (show (M : ℝ) - (sStar : ℝ) - α * (M : ℝ) ≤ (M : ℝ) by linarith)
      (by linarith) (by positivity)
    nlinarith
  have hN₀_pos : 0 ≤ (N₀ : ℝ) := Nat.cast_nonneg N₀
  have hN₀p_ge : (sStar : ℝ) * (1 - η / 3 - α) * (1 + η) ≤ (N₀ : ℝ) * p := by
    have h1 : (sStar : ℝ) * ((1 - η / 3 - α) * (M : ℝ)) ≤
        (sStar : ℝ) * ((M : ℝ) - (sStar : ℝ) - α * (M : ℝ)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hs_pos.le
    have h2 := mul_le_mul (h1.trans hN₀_ge) hp (by positivity) hN₀_pos
    have h3 : (sStar : ℝ) * ((1 - η / 3 - α) * (M : ℝ)) * ((1 + η) / (M : ℝ)) =
        (sStar : ℝ) * (1 - η / 3 - α) * (1 + η) := by field_simp [hM_pos.ne']
    linarith
  have hpoly : 1 + η / 9 ≤ (1 - η / 6) * ((1 - η / 3 - α) * (1 + η)) := by
    have ha : 1 + 3 * η / 4 ≤ (1 - η / 6) * (1 + η) := by nlinarith
    have hb : 1 - 3 * η / 8 ≤ 1 - η / 3 - α := by dsimp only [α]; nlinarith
    have hc := mul_le_mul ha hb (by linarith) (by linarith)
    have hd : 1 + η / 9 ≤ (1 + 3 * η / 4) * (1 - 3 * η / 8) := by nlinarith
    exact hd.trans (hc.trans_eq (by ring))
  have hthresh : (sStar : ℝ) + α * (M : ℝ) ≤ (1 - η / 6) * ((N₀ : ℝ) * p) := by
    have hαM_le : α * (M : ℝ) ≤ (η / 9) * (sStar : ℝ) := by dsimp only [α]; nlinarith
    calc
      (sStar : ℝ) + α * (M : ℝ) ≤ (sStar : ℝ) * (1 + η / 9) := by linarith
      _ ≤ (sStar : ℝ) * ((1 - η / 6) * ((1 - η / 3 - α) * (1 + η))) :=
          mul_le_mul_of_nonneg_left hpoly hs_pos.le
      _ = (1 - η / 6) * ((sStar : ℝ) * (1 - η / 3 - α) * (1 + η)) := by ring
      _ ≤ (1 - η / 6) * ((N₀ : ℝ) * p) := mul_le_mul_of_nonneg_left hN₀p_ge (by linarith)
  have hrate : η ^ 3 / 3000 * (M : ℝ) ≤ (N₀ : ℝ) * p * (η / 6) ^ 2 / 2 := by
    have hN₀_quad : 3 / 16 * η * (M : ℝ) ^ 2 ≤ (N₀ : ℝ) := by
      linarith [mul_le_mul hs_gt.le hrem_ge (by positivity) hs_pos.le]
    have hp_inv : 1 / (M : ℝ) ≤ p := (div_le_div_of_nonneg_right (by linarith) hM_pos.le).trans hp
    have hNp_lin : 3 / 16 * η * (M : ℝ) ≤ (N₀ : ℝ) * p := by
      have hm := mul_le_mul hN₀_quad hp_inv (by positivity) hN₀_pos
      have hid : (3 / 16 * η * (M : ℝ) ^ 2) * (1 / (M : ℝ)) = 3 / 16 * η * (M : ℝ) := by
        field_simp [hM_pos.ne']
      linarith
    have hm2 := mul_le_mul_of_nonneg_right hNp_lin (show 0 ≤ (η / 6) ^ 2 / 2 by positivity)
    have hpos3 : 0 ≤ η ^ 3 * (M : ℝ) := by positivity
    linarith
  exact ⟨hs_nat_le_M, hN₀_le_choose, hthresh, hrate⟩

private lemma binomialRandom_fin_not_exists_isPath_le_exp {M : ℕ} {η : ℝ} {p : unitInterval}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hM : ⌈12 / η⌉₊ ≤ M)
    (hp : (1 + η) / (M : ℝ) ≤ (p : ℝ)) :
    (G(Fin M, p)).real {G : SimpleGraph (Fin M) |
        ¬ ∃ (u v : Fin M) (w : G.Walk u v),
          w.IsPath ∧ ⌈η ^ 2 / 36 * (M : ℝ)⌉₊ ≤ w.support.length} ≤
      Real.exp (-(η ^ 3 / 3000) * (M : ℝ)) := by
  classical
  obtain ⟨hs_le_M, hN₀_le_choose, hthresh, hrate⟩ := krivelevich_sudakov_algebra hη0 hη1 hM hp
  set sStar : ℕ := ⌊η * (M : ℝ) / 3⌋₊
  set α : ℝ := η ^ 2 / 36
  set kStar : ℕ := ⌈α * (M : ℝ)⌉₊
  set N₀ : ℕ := ⌈(sStar : ℝ) * ((M : ℝ) - (sStar : ℝ) - α * (M : ℝ))⌉₊
  have hM_pos : 0 < (M : ℝ) := lt_of_lt_of_le (by positivity)
    ((Nat.le_ceil (12 / η)).trans (by exact_mod_cast hM))
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  set μ := Measure.pi fun _ : Fin (M.choose 2) ↦ Ber(true, false, p)
  set E : Set (SimpleGraph (Fin M)) :=
    {G | ¬ ∃ (u v : Fin M) (w : G.Walk u v), w.IsPath ∧ kStar ≤ w.support.length}
  rw [← map_dfsTapeEquiv_bernoulli M p, measureReal_def,
    Measure.map_apply Measurable.of_discrete (Set.toFinite E).measurableSet, ← measureReal_def]
  let fBool : Bool → ℝ := fun b ↦ if b = true then 1 else 0
  let X : Fin (M.choose 2) → (Fin (M.choose 2) → Bool) → ℝ := fun i ω ↦ fBool (ω i)
  let sPref : Finset (Fin (M.choose 2)) :=
    Finset.univ.filter (fun i : Fin (M.choose 2) ↦ i.1 < N₀)
  have hsPref_card : sPref.card = N₀ := by
    refine (Finset.card_bij (fun (i : Fin (M.choose 2)) _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ hij ↦ Fin.ext hij) ?_).trans (Finset.card_range N₀)
    intro k hk
    exact ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hN₀_le_choose⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
  have hindep : iIndepFun X μ := by
    simpa [X, Function.comp_def] using
      (iIndepFun_pi (μ := fun _ : Fin (M.choose 2) ↦ Ber(true, false, p))
        (fun _ ↦ aemeasurable_id)).comp (fun _ ↦ fBool) (fun _ ↦ Measurable.of_discrete)
  have hX_meas : ∀ i ∈ sPref, AEMeasurable (X i) μ := fun _ _ ↦ Measurable.of_discrete.aemeasurable
  have hX_01 : ∀ i ∈ sPref, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1 := fun i _ ↦
    Filter.Eventually.of_forall fun ω ↦ by
      by_cases hω : ω i = true <;> simp [X, fBool, hω]
  have hX_mean : ∀ i : Fin (M.choose 2), ∫ ω, X i ω ∂μ = (p : ℝ) := fun i ↦ by
    have heval := measurePreserving_eval (fun _ : Fin (M.choose 2) ↦ Ber(true, false, p)) i
    have hmap := integral_map (μ := μ) (φ := Function.eval i) heval.measurable.aemeasurable
      (f := fBool) Measurable.of_discrete.aestronglyMeasurable
    change ∫ ω, fBool (Function.eval i ω) ∂μ = (p : ℝ)
    rw [← hmap, heval.map_eq, integral_bernoulliMeasure]
    simp [fBool]
  have hsum_mean : ∑ i ∈ sPref, ∫ ω, X i ω ∂μ = (N₀ : ℝ) * (p : ℝ) := by
    simp [hX_mean, hsPref_card]
  have hsub : dfsTapeEquiv M ⁻¹' E ⊆
      {ω : Fin (M.choose 2) → Bool |
        ∑ i ∈ sPref, X i ω ≤ (1 - η / 6) * (∑ i ∈ sPref, ∫ ω', X i ω' ∂μ)} := by
    intro ω hω
    simp only [Set.mem_preimage, E, Set.mem_ofPred_eq] at hω
    obtain ⟨t, _, hret_t⟩ := exists_step_eq_of_step_zero_one
      (f := fun s ↦ (dfsRun ω s).retired.card) rfl (dfsRun_retired_step ω)
      (hs_le_M.trans_eq (dfsRun_retired_terminal ω).symm)
    have hact_lt_nat : (dfsRun ω t).active.length < kStar := by
      by_contra hge
      have hge' : kStar ≤ (dfsRun ω t).active.length := not_lt.mp hge
      have hne : (dfsRun ω t).active ≠ [] := by
        intro hnil; rw [hnil, List.length_nil] at hge'
        have hk_pos : 0 < kStar := Nat.ceil_pos.mpr (mul_pos hα_pos hM_pos)
        omega
      obtain ⟨u, v, w, hw, hsupp⟩ := dfsRun_active_exists_isPath ω t hne
      exact hω ⟨u, v, w, hw, hsupp.symm ▸ hge'⟩
    have hact_lt : ((dfsRun ω t).active.length : ℝ) < α * (M : ℝ) := Nat.lt_ceil.mp hact_lt_nat
    have hpart_real : (sStar : ℝ) + ((dfsRun ω t).active.length : ℝ) +
        ((dfsRun ω t).unvisited.card : ℝ) = (M : ℝ) := by
      have hp := dfsRun_card_partition ω t; rw [hret_t] at hp; exact_mod_cast hp
    have hQ_ge : N₀ ≤ (dfsRun ω t).queried.card := by
      refine Nat.ceil_le.mpr ?_
      have hmul : (sStar : ℝ) * ((M : ℝ) - (sStar : ℝ) - α * (M : ℝ)) ≤
          (sStar : ℝ) * ((dfsRun ω t).unvisited.card : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg sStar)
      have hcut : ((sStar * (dfsRun ω t).unvisited.card : ℕ) : ℝ) ≤
          ((dfsRun ω t).queried.card : ℝ) := by
        have hq := dfsRun_mul_le_card_queried ω t; rw [hret_t] at hq; exact_mod_cast hq
      exact hmul.trans (by simpa [Nat.cast_mul] using hcut)
    have hsum_X_le : ∑ i ∈ sPref, X i ω ≤
        (sStar : ℝ) + ((dfsRun ω t).active.length : ℝ) := by
      have hsum_card : ∑ i ∈ sPref, X i ω = (#(sPref.filter (fun i ↦ ω i = true)) : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          by_cases hωi : ω i = true <;> simp [X, fBool, hωi]
      have hsub_pref : #(sPref.filter (fun i ↦ ω i = true)) ≤
          #(Finset.univ.filter (fun i : Fin (M.choose 2) ↦
            i.1 < (dfsRun ω t).queried.card ∧ ω i = true)) :=
        Finset.card_le_card fun i hi ↦ by
          obtain ⟨hi_pref, htrue⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, lt_of_lt_of_le (Finset.mem_filter.mp hi_pref).2 hQ_ge, htrue⟩
      have hpos_le := hsub_pref.trans (dfsRun_posQuery_le ω t)
      rw [hret_t] at hpos_le; rw [hsum_card]
      exact_mod_cast hpos_le
    simp only [Set.mem_ofPred_eq, hsum_mean]; linarith
  calc
    μ.real (dfsTapeEquiv M ⁻¹' E)
      ≤ μ.real {ω | ∑ i ∈ sPref, X i ω ≤ (1 - η / 6) * (∑ i ∈ sPref, ∫ ω', X i ω' ∂μ)} :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ Real.exp (-(∑ i ∈ sPref, ∫ ω', X i ω' ∂μ) * (η / 6) ^ 2 / 2) :=
        hindep.measureReal_sum_le_one_sub_mul_le_exp hX_meas hX_01 (by positivity)
    _ ≤ Real.exp (-(η ^ 3 / 3000) * (M : ℝ)) := by
        rw [hsum_mean]; exact Real.exp_le_exp.mpr (by linarith)

/-- **Krivelevich–Sudakov supercritical long-path theorem**: on any finite vertex type `V`, for
`0 < η ≤ 1 / 2`, `⌈12 / η⌉₊ ≤ Fintype.card V`, and `(1 + η) / Fintype.card V ≤ p`, the probability
under `G(V, p)` that `G` contains no simple path on at least `⌈η ^ 2 / 36 * Fintype.card V⌉₊`
vertices is at most `exp (-(η ^ 3 / 3000) * Fintype.card V)`. -/
theorem binomialRandom_real_not_exists_isPath_le_exp {V : Type*} [Fintype V]
    {η : ℝ} {p : unitInterval} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hV : ⌈12 / η⌉₊ ≤ Fintype.card V) (hp : (1 + η) / (Fintype.card V : ℝ) ≤ (p : ℝ)) :
    (G(V, p)).real {G : SimpleGraph V |
        ¬ ∃ (u v : V) (w : G.Walk u v),
          w.IsPath ∧ ⌈η ^ 2 / 36 * (Fintype.card V : ℝ)⌉₊ ≤ w.support.length} ≤
      Real.exp (-(η ^ 3 / 3000) * (Fintype.card V : ℝ)) := by
  set M := Fintype.card V
  let φ : V ≃ Fin M := Fintype.equivFin V
  have hmp := measurePreserving_comap_binomialRandom φ p
  set E_V : Set (SimpleGraph V) :=
    {G | ¬ ∃ (u v : V) (w : G.Walk u v), w.IsPath ∧ ⌈η ^ 2 / 36 * (M : ℝ)⌉₊ ≤ w.support.length}
  set E_M : Set (SimpleGraph (Fin M)) :=
    {H | ¬ ∃ (u v : Fin M) (w : H.Walk u v),
      w.IsPath ∧ ⌈η ^ 2 / 36 * (M : ℝ)⌉₊ ≤ w.support.length}
  have hpre : SimpleGraph.comap φ ⁻¹' E_V ⊆ E_M := by
    intro H hH ⟨u, v, w, hw, hlen⟩
    refine hH ?_
    let hom : H →g H.comap φ :=
      { toFun := φ.symm
        map_rel' := fun {_ _} hxy ↦ by simpa using hxy }
    exact ⟨hom u, hom v, w.map hom, hw.map φ.symm.injective, by simpa using hlen⟩
  have heq : (G(V, p)).real E_V = (G(Fin M, p)).real (SimpleGraph.comap φ ⁻¹' E_V) := by
    rw [← hmp.map_eq, measureReal_def,
      Measure.map_apply (measurable_comap φ) (Set.toFinite E_V).measurableSet, ← measureReal_def]
  rw [heq]
  exact (measureReal_mono hpre (measure_ne_top _ _)).trans
    (binomialRandom_fin_not_exists_isPath_le_exp hη0 hη1 hV hp)

private lemma ncard_connectedComponentMk_ge_of_isPath {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} {w : G.Walk u v} (hw : w.IsPath) :
    w.support.length ≤ (G.connectedComponentMk u).supp.ncard := by
  classical
  have hsub : (w.support.toFinset : Set V) ⊆ (G.connectedComponentMk u).supp := fun z hz ↦ by
    rw [Finset.mem_coe, List.mem_toFinset] at hz
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact (w.takeUntil z hz).reachable.symm
  calc
    w.support.length = w.support.toFinset.card :=
      (List.toFinset_card_of_nodup hw.support_nodup).symm
    _ = (w.support.toFinset : Set V).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ (G.connectedComponentMk u).supp.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- **Krivelevich–Sudakov supercritical giant-component upper tail bound**: on any finite vertex
type `V`, for `0 < η ≤ 1 / 2`, `⌈12 / η⌉₊ ≤ Fintype.card V`, and `(1 + η) / Fintype.card V ≤ p`,
the probability under `G(V, p)` that every connected component has cardinality strictly less than
`⌈η ^ 2 / 36 * Fintype.card V⌉₊` is at most `exp (-(η ^ 3 / 3000) * Fintype.card V)`. -/
theorem binomialRandom_real_forall_connectedComponent_lt_le_exp {V : Type*} [Fintype V]
    {η : ℝ} {p : unitInterval} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hV : ⌈12 / η⌉₊ ≤ Fintype.card V) (hp : (1 + η) / (Fintype.card V : ℝ) ≤ (p : ℝ)) :
    (G(V, p)).real {G : SimpleGraph V |
        ∀ C : G.ConnectedComponent,
          C.supp.ncard < ⌈η ^ 2 / 36 * (Fintype.card V : ℝ)⌉₊} ≤
      Real.exp (-(η ^ 3 / 3000) * (Fintype.card V : ℝ)) := by
  set kStar := ⌈η ^ 2 / 36 * (Fintype.card V : ℝ)⌉₊
  have hsub : {G : SimpleGraph V | ∀ C : G.ConnectedComponent, C.supp.ncard < kStar} ⊆
      {G : SimpleGraph V | ¬ ∃ (u v : V) (w : G.Walk u v), w.IsPath ∧ kStar ≤ w.support.length} :=
    fun G hG ⟨u, _, w, hw, hlen⟩ ↦
      (hG (G.connectedComponentMk u)).not_ge
        (hlen.trans (ncard_connectedComponentMk_ge_of_isPath hw))
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (binomialRandom_real_not_exists_isPath_le_exp hη0 hη1 hV hp)

/-- **Krivelevich–Sudakov supercritical giant-component existence bound**: on any finite vertex
type `V`, for `0 < η ≤ 1 / 2`, `⌈12 / η⌉₊ ≤ Fintype.card V`, and `(1 + η) / Fintype.card V ≤ p`,
`G(V, p)` contains a connected component of cardinality at least
`⌈η ^ 2 / 36 * Fintype.card V⌉₊` with probability at least
`1 - exp (-(η ^ 3 / 3000) * Fintype.card V)`. -/
theorem one_sub_exp_le_binomialRandom_real_exists_connectedComponent {V : Type*} [Fintype V]
    {η : ℝ} {p : unitInterval} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hV : ⌈12 / η⌉₊ ≤ Fintype.card V) (hp : (1 + η) / (Fintype.card V : ℝ) ≤ (p : ℝ)) :
    1 - Real.exp (-(η ^ 3 / 3000) * (Fintype.card V : ℝ)) ≤
      (G(V, p)).real {G : SimpleGraph V |
        ∃ C : G.ConnectedComponent,
          ⌈η ^ 2 / 36 * (Fintype.card V : ℝ)⌉₊ ≤ C.supp.ncard} := by
  set kStar := ⌈η ^ 2 / 36 * (Fintype.card V : ℝ)⌉₊
  set A : Set (SimpleGraph V) := {G | ∃ C : G.ConnectedComponent, kStar ≤ C.supp.ncard}
  have hcompl : Aᶜ = {G : SimpleGraph V | ∀ C : G.ConnectedComponent, C.supp.ncard < kStar} := by
    ext G; simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_le]
  have hprob : (G(V, p)).real Aᶜ = 1 - (G(V, p)).real A := by
    rw [measureReal_compl (Set.toFinite A).measurableSet, probReal_univ]
  have hup := binomialRandom_real_forall_connectedComponent_lt_le_exp hη0 hη1 hV hp
  change (G(V, p)).real {G : SimpleGraph V | ∀ C : G.ConnectedComponent, C.supp.ncard < kStar} ≤ _
    at hup
  rw [← hcompl, hprob] at hup; linarith

end QuantitativeBounds

/-! ### 4. Supercritical `1 < c` schedule, inhomogeneous transfer, and sharpness witnesses -/

section SupercriticalSchedule

/-- Effective supercritical excess parameter `min ((c - 1) / 2) (1 / 2)`. -/
@[expose] noncomputable def supercriticalEta (c : ℝ) : ℝ := min ((c - 1) / 2) (1 / 2)

/-- Definitional unfolding of `PaperLib.SimpleGraph.supercriticalEta`. -/
theorem supercriticalEta_def (c : ℝ) : supercriticalEta c = min ((c - 1) / 2) (1 / 2) := rfl

/-- Linear giant-component vertex-density constant `(supercriticalEta c) ^ 2 / 36`. -/
@[expose] noncomputable def giantComponentDensity (c : ℝ) : ℝ := (supercriticalEta c) ^ 2 / 36

/-- Definitional unfolding of `PaperLib.SimpleGraph.giantComponentDensity`. -/
theorem giantComponentDensity_def (c : ℝ) :
    giantComponentDensity c = (supercriticalEta c) ^ 2 / 36 := rfl

/-- Exponential failure-rate constant `(supercriticalEta c) ^ 3 / 3000`. -/
@[expose] noncomputable def giantComponentRate (c : ℝ) : ℝ := (supercriticalEta c) ^ 3 / 3000

/-- Definitional unfolding of `PaperLib.SimpleGraph.giantComponentRate`. -/
theorem giantComponentRate_def (c : ℝ) :
    giantComponentRate c = (supercriticalEta c) ^ 3 / 3000 := rfl

/-- Minimum vertex-cardinality threshold `⌈12 / supercriticalEta c⌉₊`. -/
@[expose] noncomputable def giantComponentMinCard (c : ℝ) : ℕ := ⌈12 / supercriticalEta c⌉₊

/-- Definitional unfolding of `PaperLib.SimpleGraph.giantComponentMinCard`. -/
theorem giantComponentMinCard_def (c : ℝ) :
    giantComponentMinCard c = ⌈12 / supercriticalEta c⌉₊ := rfl

/-- For every `c : ℝ`, `supercriticalEta c ≤ 1 / 2`. -/
theorem supercriticalEta_le_half (c : ℝ) : supercriticalEta c ≤ 1 / 2 := min_le_right _ _

/-- For `1 < c`, `0 < supercriticalEta c`. -/
theorem supercriticalEta_pos {c : ℝ} (hc : 1 < c) : 0 < supercriticalEta c :=
  lt_min (by linarith) (by norm_num)

/-- For `1 < c`, `0 < giantComponentDensity c`. -/
theorem giantComponentDensity_pos {c : ℝ} (hc : 1 < c) : 0 < giantComponentDensity c := by
  rw [giantComponentDensity_def]; have hη := supercriticalEta_pos hc; positivity

/-- For `1 < c`, `0 < giantComponentRate c`. -/
theorem giantComponentRate_pos {c : ℝ} (hc : 1 < c) : 0 < giantComponentRate c := by
  rw [giantComponentRate_def]; have hη := supercriticalEta_pos hc; positivity

private lemma isUpperSet_exists_connectedComponent_ge {V : Type*} [Finite V] (k : ℕ) :
    IsUpperSet {G : SimpleGraph V | ∃ C : G.ConnectedComponent, k ≤ C.supp.ncard} := by
  rintro G₁ G₂ hle ⟨C₁, hC₁⟩
  obtain ⟨u, hu⟩ := C₁.nonempty_supp
  rw [ConnectedComponent.mem_supp_iff] at hu; subst hu
  refine ⟨G₂.connectedComponentMk u,
    hC₁.trans (Set.ncard_le_ncard (fun x hx ↦ ?_) (Set.toFinite _))⟩
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hx ⊢
  exact hx.mono hle

private lemma one_add_supercriticalEta_div_le_one {c : ℝ} {N : ℕ} (hc : 1 < c)
    (hN : giantComponentMinCard c ≤ N) :
    (1 + supercriticalEta c) / (N : ℝ) ≤ 1 := by
  have hη0 : 0 < supercriticalEta c := supercriticalEta_pos hc
  have hη1 : supercriticalEta c ≤ 1 / 2 := supercriticalEta_le_half c
  have h12 : 12 / supercriticalEta c ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hηN : 12 ≤ supercriticalEta c * (N : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left h12 hη0.le
    rwa [mul_div_cancel₀ 12 hη0.ne'] at hm
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by nlinarith
  rw [div_le_one (by linarith)]; linarith

private lemma min_one_add_supercriticalEta_le_min_div {c : ℝ} (N : ℕ) (hc : 1 < c) :
    min 1 ((1 + supercriticalEta c) / (N : ℝ)) ≤ min 1 (c / (N : ℝ)) := by
  refine min_le_min_left 1 ?_
  have hη_le : supercriticalEta c ≤ (c - 1) / 2 := min_le_left _ _
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)

/-- **Supercritical giant-component lower bound for `G(V, p)` (`supercriticalEta` threshold)**: for
`1 < c`, `giantComponentMinCard c ≤ Fintype.card V`, and
`min 1 ((1 + supercriticalEta c) / Fintype.card V) ≤ p`, `G(V, p)` has a connected component of
size at least `⌈giantComponentDensity c * Fintype.card V⌉₊` with probability at least
`1 - exp (-giantComponentRate c * Fintype.card V)`. -/
theorem one_sub_exp_le_binomialRandom_real_exists_giantComponent {V : Type*} [Fintype V]
    {c : ℝ} {p : unitInterval} (hc : 1 < c) (hV : giantComponentMinCard c ≤ Fintype.card V)
    (hp : min 1 ((1 + supercriticalEta c) / (Fintype.card V : ℝ)) ≤ (p : ℝ)) :
    1 - Real.exp (-giantComponentRate c * (Fintype.card V : ℝ)) ≤
      (G(V, p)).real {G : SimpleGraph V |
        ∃ C : G.ConnectedComponent,
          ⌈giantComponentDensity c * (Fintype.card V : ℝ)⌉₊ ≤ C.supp.ncard} := by
  rw [min_eq_right (one_add_supercriticalEta_div_le_one hc hV)] at hp
  have h := one_sub_exp_le_binomialRandom_real_exists_connectedComponent
    (supercriticalEta_pos hc) (supercriticalEta_le_half c) hV hp
  simpa [giantComponentDensity_def, giantComponentRate_def, neg_div] using h

/-- **Supercritical giant-component lower bound for `G(V, p)` (`c / |V|` threshold)**: convenience
specialization when `min 1 (c / Fintype.card V) ≤ p`. -/
theorem one_sub_exp_le_binomialRandom_of_div_le {V : Type*} [Fintype V]
    {c : ℝ} {p : unitInterval} (hc : 1 < c) (hV : giantComponentMinCard c ≤ Fintype.card V)
    (hp : min 1 (c / (Fintype.card V : ℝ)) ≤ (p : ℝ)) :
    1 - Real.exp (-giantComponentRate c * (Fintype.card V : ℝ)) ≤
      (G(V, p)).real {G : SimpleGraph V |
        ∃ C : G.ConnectedComponent,
          ⌈giantComponentDensity c * (Fintype.card V : ℝ)⌉₊ ≤ C.supp.ncard} :=
  one_sub_exp_le_binomialRandom_real_exists_giantComponent hc hV
    ((min_one_add_supercriticalEta_le_min_div (Fintype.card V) hc).trans hp)

/-- **Supercritical giant-component lower bound for inhomogeneous random graphs**: for `1 < c`,
`giantComponentMinCard c ≤ Fintype.card V`, and `q : Sym2 V → unitInterval` satisfying
`min 1 ((1 + supercriticalEta c) / Fintype.card V) ≤ q e` on `nonDiagSym2Finset V`,
`inhomogeneousRandomMeasure V q` has a connected component of cardinality at least
`⌈giantComponentDensity c * Fintype.card V⌉₊` with probability at least
`1 - exp (-giantComponentRate c * Fintype.card V)`. -/
theorem one_sub_exp_le_inhomogeneousRandomMeasure_real_exists_giantComponent {V : Type*}
    [Fintype V] [DecidableEq V] {c : ℝ} {q : Sym2 V → unitInterval} (hc : 1 < c)
    (hV : giantComponentMinCard c ≤ Fintype.card V)
    (hq : ∀ e ∈ nonDiagSym2Finset V,
      min 1 ((1 + supercriticalEta c) / (Fintype.card V : ℝ)) ≤ (q e : ℝ)) :
    1 - Real.exp (-giantComponentRate c * (Fintype.card V : ℝ)) ≤
      (inhomogeneousRandomMeasure V q).real {G : SimpleGraph V |
        ∃ C : G.ConnectedComponent,
          ⌈giantComponentDensity c * (Fintype.card V : ℝ)⌉₊ ≤ C.supp.ncard} := by
  have hle1 := one_add_supercriticalEta_div_le_one hc hV
  have hnonneg : 0 ≤ (1 + supercriticalEta c) / (Fintype.card V : ℝ) := by
    have hη := supercriticalEta_pos hc; positivity
  let p₀ : unitInterval := ⟨(1 + supercriticalEta c) / (Fintype.card V : ℝ), hnonneg, hle1⟩
  refine (one_sub_exp_le_binomialRandom_real_exists_giantComponent hc hV (min_le_right 1 _)).trans
    (binomialRandom_real_le_inhomogeneousRandomMeasure_of_isUpperSet p₀ q (fun e he ↦ ?_)
      (isUpperSet_exists_connectedComponent_ge _))
  have hqe := hq e he; rwa [min_eq_right hle1] at hqe

/-- **Supercritical giant-component lower bound for inhomogeneous random graphs (`c / |V|`
form)**: convenience corollary when `min 1 (c / Fintype.card V) ≤ q e` on `nonDiagSym2Finset V`. -/
theorem one_sub_exp_le_inhomogeneousRandomMeasure_of_div_le {V : Type*} [Fintype V]
    [DecidableEq V] {c : ℝ} {q : Sym2 V → unitInterval} (hc : 1 < c)
    (hV : giantComponentMinCard c ≤ Fintype.card V)
    (hq : ∀ e ∈ nonDiagSym2Finset V, min 1 (c / (Fintype.card V : ℝ)) ≤ (q e : ℝ)) :
    1 - Real.exp (-giantComponentRate c * (Fintype.card V : ℝ)) ≤
      (inhomogeneousRandomMeasure V q).real {G : SimpleGraph V |
        ∃ C : G.ConnectedComponent,
          ⌈giantComponentDensity c * (Fintype.card V : ℝ)⌉₊ ≤ C.supp.ncard} :=
  one_sub_exp_le_inhomogeneousRandomMeasure_real_exists_giantComponent hc hV fun e he ↦
    (min_one_add_supercriticalEta_le_min_div (Fintype.card V) hc).trans (hq e he)

/-- **Concrete supercritical non-vacuity witness at `c = 2`**: on `Fin 24` (`Fintype.card =
giantComponentMinCard 2 = 24`) at `p = 1 / 12`, the supercritical lower bound
`1 - exp (-1 / 1000) > 0` holds, and on `Fin 288` at `p = 1 / 144` it yields a strictly positive
lower bound `1 - exp (-3 / 250) > 0` for having a connected component on at least `2` vertices. -/
theorem binomialRandom_real_exists_giantComponent_fin24_two :
    giantComponentMinCard 2 = 24 ∧
      0 < 1 - Real.exp (-1 / 1000 : ℝ) ∧
      1 - Real.exp (-1 / 1000 : ℝ) ≤
        (G(Fin 24, ⟨1 / 12, by norm_num, by norm_num⟩)).real {G : SimpleGraph (Fin 24) |
          ∃ C : G.ConnectedComponent,
            ⌈giantComponentDensity 2 * 24⌉₊ ≤ C.supp.ncard} ∧
      1 - Real.exp (-3 / 250 : ℝ) ≤
        (G(Fin 288, ⟨1 / 144, by norm_num, by norm_num⟩)).real {G : SimpleGraph (Fin 288) |
          ∃ C : G.ConnectedComponent, 2 ≤ C.supp.ncard} := by
  have heta : supercriticalEta 2 = 1 / 2 := by rw [supercriticalEta_def]; norm_num
  have hmin : giantComponentMinCard 2 = 24 := by rw [giantComponentMinCard_def, heta]; norm_num
  have hdens : giantComponentDensity 2 = 1 / 144 := by
    rw [giantComponentDensity_def, heta]; norm_num
  have hrate : giantComponentRate 2 = 1 / 24000 := by rw [giantComponentRate_def, heta]; norm_num
  have hpos : 0 < 1 - Real.exp (-1 / 1000 : ℝ) := by
    linarith [Real.exp_lt_one_iff.mpr (show (-1 / 1000 : ℝ) < 0 by norm_num)]
  let p24 : unitInterval := ⟨1 / 12, by norm_num, by norm_num⟩
  let p288 : unitInterval := ⟨1 / 144, by norm_num, by norm_num⟩
  have hb24 := one_sub_exp_le_binomialRandom_of_div_le (V := Fin 24) (c := 2) (p := p24)
    (by norm_num) (by rw [hmin, Fintype.card_fin]) (by rw [Fintype.card_fin]; norm_num [p24])
  have hb288 := one_sub_exp_le_binomialRandom_of_div_le (V := Fin 288) (c := 2) (p := p288)
    (by norm_num) (by rw [hmin, Fintype.card_fin]; norm_num)
    (by rw [Fintype.card_fin]; norm_num [p288])
  have hexp24 : -giantComponentRate 2 * (Fintype.card (Fin 24) : ℝ) = -1 / 1000 := by
    rw [hrate, Fintype.card_fin]; norm_num
  have hexp288 : -giantComponentRate 2 * (Fintype.card (Fin 288) : ℝ) = -3 / 250 := by
    rw [hrate, Fintype.card_fin]; norm_num
  have hceil288 : ⌈giantComponentDensity 2 * (Fintype.card (Fin 288) : ℝ)⌉₊ = 2 := by
    rw [hdens, Fintype.card_fin]; norm_num
  have hcard24 : (Fintype.card (Fin 24) : ℝ) = 24 := by rw [Fintype.card_fin]; norm_num
  rw [hexp24, hcard24] at hb24
  rw [hexp288, hceil288] at hb288
  exact ⟨hmin, hpos, hb24, hb288⟩

/-- **Subcritical boundary sharpness at `p = 0`**: on any finite vertex type `V`, under `G(V, 0)`
the probability of having a connected component of cardinality at least `2` is `0`. -/
theorem binomialRandom_zero_real_exists_connectedComponent_two_le (V : Type*) [Finite V] :
    (G(V, 0)).real {G : SimpleGraph V | ∃ C : G.ConnectedComponent, 2 ≤ C.supp.ncard} = 0 := by
  have : Countable V := Finite.to_countable
  set E : Set (SimpleGraph V) := {G | ∃ C : G.ConnectedComponent, 2 ≤ C.supp.ncard}
  have hbot : (⊥ : SimpleGraph V) ∉ E := by
    rintro ⟨C, hC⟩
    obtain ⟨v, hv⟩ := C.nonempty_supp
    rw [ConnectedComponent.mem_supp_iff] at hv; subst hv
    have hsupp : ((⊥ : SimpleGraph V).connectedComponentMk v).supp = {v} := by
      ext u; simp only [ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff,
        ConnectedComponent.eq]
      exact ⟨fun ⟨w⟩ ↦ by cases w with | nil => rfl | cons h _ => exact False.elim h,
        fun h ↦ h ▸ Reachable.refl u⟩
    rw [hsupp, Set.ncard_singleton] at hC; omega
  rw [binomialRandom_zero, measureReal_def, Measure.dirac_apply' ⊥ (Set.toFinite E).measurableSet,
    Set.indicator_of_notMem hbot, ENNReal.toReal_zero]

/-- **Boundary phase contrast on `[Fintype V]` (`2 ≤ Fintype.card V`)**: the event of containing a
connected component on at least `2` vertices has probability `0` under `G(V, 0)` and probability
`1` under `G(V, 1)`, witnessing sharpness of the supercritical threshold. -/
theorem binomialRandom_zero_and_one_real_exists_connectedComponent_two_le {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) :
    (G(V, 0)).real {G : SimpleGraph V | ∃ C : G.ConnectedComponent, 2 ≤ C.supp.ncard} = 0 ∧
      (G(V, 1)).real {G : SimpleGraph V | ∃ C : G.ConnectedComponent, 2 ≤ C.supp.ncard} = 1 := by
  refine ⟨binomialRandom_zero_real_exists_connectedComponent_two_le V, ?_⟩
  set E : Set (SimpleGraph V) := {G | ∃ C : G.ConnectedComponent, 2 ≤ C.supp.ncard}
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have htop : (⊤ : SimpleGraph V) ∈ E := by
    refine ⟨(⊤ : SimpleGraph V).connectedComponentMk v₀, ?_⟩
    have huniv : ((⊤ : SimpleGraph V).connectedComponentMk v₀).supp = Set.univ := by
      classical
      ext u; simp only [ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true,
        ConnectedComponent.eq]
      exact if huv : u = v₀ then huv ▸ Reachable.refl u
        else (show (⊤ : SimpleGraph V).Adj u v₀ by simp [huv]).reachable
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card]; exact hV
  rw [binomialRandom_one, measureReal_def, Measure.dirac_apply' ⊤ (Set.toFinite E).measurableSet]
  simp [htop]

end SupercriticalSchedule

end PaperLib.SimpleGraph
