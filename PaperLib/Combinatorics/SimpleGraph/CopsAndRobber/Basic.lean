module

public import PaperLib.Combinatorics.Digraph.PursuitGame
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Classical Cops and Robber, Retractions, Path Guarding, and Cartesian Products

This module develops the classical Cops and Robber pursuit game on undirected simple graphs
`SimpleGraph V`, with all results proved under standard Lean axioms:

1. **Legal moves, capture, and cop number**: `PaperLib.SimpleGraph.IsLegalMove`,
   `PaperLib.SimpleGraph.IsLegalCopMove`, `PaperLib.SimpleGraph.CopCapturesFrom`,
   `PaperLib.SimpleGraph.IsClassicalCopWin`, `PaperLib.SimpleGraph.classicalCopNumber`,
   evasion invariants, walking-phase reduction, and equivalence with
   `SimpleGraph.fastCopNumber 1` (`PaperLib.SimpleGraph.classicalCopNumber_eq_fastCopNumber_one`).
2. **Disconnected graphs and reflexive retractions**:
   `PaperLib.SimpleGraph.two_le_classicalCopNumber_of_not_connected`,
   `PaperLib.SimpleGraph.IsRetract`, and retraction monotonicity
   `PaperLib.SimpleGraph.IsRetract.classicalCopNumber_le`.
3. **Complete graphs, trees, paths, and cycles**: exact cop numbers for complete graphs, nonempty
   finite trees (`PaperLib.SimpleGraph.IsTree.classicalCopNumber_eq_one`), path graphs, $C_3$, and
   cycle lower bounds `PaperLib.SimpleGraph.two_le_classicalCopNumber_cycleGraph`.
4. **Isometric path $1$-guardability and Cartesian products**:
   `PaperLib.SimpleGraph.IsGuardingSet`, `PaperLib.SimpleGraph.ReachesGuard`,
   `PaperLib.SimpleGraph.IsGuardable`, geodesic $1$-guardability
   (`PaperLib.SimpleGraph.Walk.IsGeodesic.isGuardable_one`), and Tošić's Cartesian product bound
   `PaperLib.SimpleGraph.classicalCopNumber_boxProd_le`.

## Main definitions

- `PaperLib.SimpleGraph.IsLegalMove`, `PaperLib.SimpleGraph.IsLegalCopMove`,
  `PaperLib.SimpleGraph.CopCapturesFrom`, `PaperLib.SimpleGraph.IsClassicalCopWin`,
  `PaperLib.SimpleGraph.classicalCopNumber`
- `PaperLib.SimpleGraph.IsRetract`
- `PaperLib.SimpleGraph.IsGuardingSet`, `PaperLib.SimpleGraph.ReachesGuard`,
  `PaperLib.SimpleGraph.IsGuardable`

## Main results

- `PaperLib.SimpleGraph.classicalCopNumber_eq_fastCopNumber_one`,
  `PaperLib.SimpleGraph.two_le_classicalCopNumber_of_not_connected`,
  `PaperLib.SimpleGraph.IsRetract.classicalCopNumber_le`
- `PaperLib.SimpleGraph.classicalCopNumber_top`,
  `PaperLib.SimpleGraph.classicalCopNumber_completeGraph`,
  `PaperLib.SimpleGraph.IsTree.classicalCopNumber_eq_one`,
  `PaperLib.SimpleGraph.classicalCopNumber_pathGraph`,
  `PaperLib.SimpleGraph.two_le_classicalCopNumber_cycleGraph`,
  `PaperLib.SimpleGraph.classicalCopNumber_cycleGraph_three`
- `PaperLib.SimpleGraph.Walk.IsGeodesic.isGuardable_one`,
  `PaperLib.SimpleGraph.classicalCopNumber_boxProd_le`,
  `PaperLib.SimpleGraph.not_classicalCopNumber_boxProd_le_bot_three`

## References

- R. Nowakowski and P. Winkler, *Vertex-to-vertex pursuit in a graph*, Discrete Math. **43**
  (1983), 235–239, doi:10.1016/0012-365x(83)90160-7.
- M. Aigner and M. Fromme, *A game of cops and robbers*, Discrete Appl. Math. **8** (1984), no. 1,
  1–12, doi:10.1016/0166-218x(84)90073-8.
- S. Neufeld and R. Nowakowski, *A game of cops and robbers played on products of graphs*,
  Discrete Math. **186** (1998), no. 1–3, 253–268, doi:10.1016/s0012-365x(97)00165-9.
- A. Bonato and R. Nowakowski, *The Game of Cops and Robbers on Graphs*, Student Mathematical
  Library, vol. 61, American Mathematical Society, 2011, doi:10.1090/stml/061.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section ClassicalGame
variable {V W : Type*}

/-! ### Section 1: Legal Moves and Classical Cops and Robber -/

/-- A pair of vertices `(u, v)` is a legal move in `G` if `u = v` or `G.Adj u v`. -/
@[expose] def IsLegalMove (G : SimpleGraph V) (u v : V) : Prop := u = v ∨ G.Adj u v

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsLegalMove`. -/
lemma isLegalMove_def (G : SimpleGraph V) (u v : V) :
    IsLegalMove G u v = (u = v ∨ G.Adj u v) := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsLegalMove`. -/
@[simp, grind =]
theorem isLegalMove_iff {G : SimpleGraph V} {u v : V} :
    IsLegalMove G u v ↔ u = v ∨ G.Adj u v := .rfl

/-- Staying at the same vertex is always a legal move. -/
theorem IsLegalMove.refl (G : SimpleGraph V) (u : V) : IsLegalMove G u u := .inl rfl

/-- Legal moves in an undirected simple graph are symmetric. -/
theorem IsLegalMove.symm {G : SimpleGraph V} {u v : V} (h : IsLegalMove G u v) :
    IsLegalMove G v u :=
  h.elim (fun heq ↦ .inl heq.symm) (fun hadj ↦ .inr hadj.symm)

/-- Adjacent vertices form a legal move. -/
theorem IsLegalMove.of_adj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : IsLegalMove G u v :=
  .inr h

/-- Legal moves imply graph reachability. -/
theorem IsLegalMove.reachable {G : SimpleGraph V} {u v : V} (h : IsLegalMove G u v) :
    G.Reachable u v :=
  h.elim (fun heq ↦ heq ▸ Reachable.refl u) Adj.reachable

/-- Graph homomorphisms preserve legal moves. -/
theorem Hom.isLegalMove {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) {u v : V}
    (h : IsLegalMove G u v) : IsLegalMove H (f u) (f v) :=
  h.elim (fun heq ↦ .inl (congrArg f heq)) (fun hadj ↦ .inr (f.map_adj hadj))

/-- Graph isomorphisms preserve and reflect legal moves. -/
theorem Iso.isLegalMove_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {u v : V} :
    IsLegalMove H (φ u) (φ v) ↔ IsLegalMove G u v := by
  simp only [PaperLib.SimpleGraph.isLegalMove_iff, φ.injective.eq_iff, φ.map_rel_iff]

/-- A transition `c → c'` of `k` cops on `G` is legal if every cop makes a legal move. -/
@[expose] def IsLegalCopMove (G : SimpleGraph V) {k : ℕ} (c c' : Fin k → V) : Prop :=
  ∀ i : Fin k, IsLegalMove G (c i) (c' i)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsLegalCopMove`. -/
lemma isLegalCopMove_def (G : SimpleGraph V) {k : ℕ} (c c' : Fin k → V) :
    IsLegalCopMove G c c' = ∀ i : Fin k, IsLegalMove G (c i) (c' i) := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsLegalCopMove`. -/
@[grind =]
theorem isLegalCopMove_iff {G : SimpleGraph V} {k : ℕ} {c c' : Fin k → V} :
    IsLegalCopMove G c c' ↔ ∀ i : Fin k, IsLegalMove G (c i) (c' i) := .rfl

/-- Keeping all cops stationary is a legal cop transition. -/
theorem IsLegalCopMove.refl (G : SimpleGraph V) {k : ℕ} (c : Fin k → V) :
    IsLegalCopMove G c c :=
  fun i ↦ IsLegalMove.refl G (c i)

/-- Graph isomorphisms preserve and reflect legal `k`-cop transitions. -/
theorem Iso.isLegalCopMove_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {k : ℕ}
    {c c' : Fin k → V} : IsLegalCopMove H (φ ∘ c) (φ ∘ c') ↔ IsLegalCopMove G c c' := by
  simp only [PaperLib.SimpleGraph.isLegalCopMove_iff, Function.comp_apply,
    PaperLib.SimpleGraph.Iso.isLegalMove_iff φ]

/-- Inductive capture relation for classical Cops and Robber on `G`: `k` cops force capture from
`(c, r)` if there is a legal transition `c → c'` such that whenever `r ∉ Set.range c'`, every
legal robber move `r → r'` leads to a capture position `(c', r')`. -/
inductive CopCapturesFrom (G : SimpleGraph V) {k : ℕ} : (Fin k → V) → V → Prop
  | step {c : Fin k → V} {r : V} (c' : Fin k → V) (hmove : IsLegalCopMove G c c')
      (hnext : r ∉ Set.range c' → ∀ r' : V, IsLegalMove G r r' → CopCapturesFrom G c' r') :
      CopCapturesFrom G c r

/-- If a legal cop transition `c → c'` places a cop on `r`, capture succeeds immediately. -/
theorem CopCapturesFrom.of_copMove_capture {G : SimpleGraph V} {k : ℕ} {c c' : Fin k → V} {r : V}
    (hmove : IsLegalCopMove G c c') (hr : r ∈ Set.range c') : CopCapturesFrom G c r :=
  .step c' hmove fun hnot ↦ (hnot hr).elim

/-- If a cop already occupies `r`, the cops capture immediately by staying put. -/
theorem CopCapturesFrom.of_mem_range {G : SimpleGraph V} {k : ℕ} {c : Fin k → V} {r : V}
    (hr : r ∈ Set.range c) : CopCapturesFrom G c r :=
  .of_copMove_capture (IsLegalCopMove.refl G c) hr

/-- Adding stationary extra cops preserves capture. -/
theorem CopCapturesFrom.of_prefix {G : SimpleGraph V} {k k' : ℕ} (hle : k ≤ k')
    {c : Fin k → V} {c₁ : Fin k' → V} {r : V}
    (hpre : ∀ i : Fin k, c₁ (Fin.castLE hle i) = c i) (h : CopCapturesFrom G c r) :
    CopCapturesFrom G c₁ r := by
  classical
  induction h generalizing c₁ with
  | @step c r c' hmove _ ih =>
    let c₁' : Fin k' → V := fun j ↦ if hj : j.val < k then c' ⟨j.val, hj⟩ else c₁ j
    have hpre' : ∀ i : Fin k, c₁' (Fin.castLE hle i) = c' i := fun i ↦ by simp [c₁', i.isLt]
    have hmove₁ : IsLegalCopMove G c₁ c₁' := fun j ↦ by
      by_cases hj : j.val < k
      · have hcj : c₁ j = c ⟨j.val, hj⟩ := hpre ⟨j.val, hj⟩
        simpa [c₁', hj, hcj] using hmove ⟨j.val, hj⟩
      · simp [c₁', hj]
    have hsub : Set.range c' ⊆ Set.range c₁' := fun _ ⟨i, hi⟩ ↦ ⟨Fin.castLE hle i, hi ▸ hpre' i⟩
    exact .step c₁' hmove₁ fun hr' r' hrmove ↦ ih (fun h ↦ hr' (hsub h)) r' hrmove hpre'

private lemma copCapturesFrom_map_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {k : ℕ} {c : Fin k → V} {r : V} (h : CopCapturesFrom G c r) :
    CopCapturesFrom H (φ ∘ c) (φ r) := by
  induction h with
  | step c' hmove _ ih =>
    refine .step (φ ∘ c') ((Iso.isLegalCopMove_iff φ).mpr hmove) fun hr' w hw ↦ ?_
    obtain ⟨r', rfl⟩ := φ.surjective w
    have hr_not : _ ∉ Set.range c' := fun ⟨i, hi⟩ ↦ hr' ⟨i, congrArg φ hi⟩
    exact ih hr_not r' ((Iso.isLegalMove_iff φ).mp hw)

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.CopCapturesFrom`. -/
theorem Iso.copCapturesFrom_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {k : ℕ}
    {c : Fin k → V} {r : V} :
    CopCapturesFrom H (φ ∘ c) (φ r) ↔ CopCapturesFrom G c r := by
  refine ⟨fun h ↦ ?_, copCapturesFrom_map_iso φ⟩
  have h' := copCapturesFrom_map_iso φ.symm h
  have hc : φ.symm ∘ (φ ∘ c) = c := by ext i; exact φ.symm_apply_apply (c i)
  rwa [hc, φ.symm_apply_apply] at h'

/-- Robber evasion invariant: if `I c r` implies `r ∉ Set.range c'` and admits a legal robber
response `r → r'` preserving `I c' r'` for every legal cop move `c → c'`, then the cops cannot
capture from `(c, r)`. -/
theorem not_copCapturesFrom_of_invariant {G : SimpleGraph V} {k : ℕ}
    (I : (Fin k → V) → V → Prop)
    (hstep : ∀ c r, I c r → ∀ c', IsLegalCopMove G c c' →
      r ∉ Set.range c' ∧ ∃ r', IsLegalMove G r r' ∧ I c' r')
    {c : Fin k → V} {r : V} (hI : I c r) : ¬ CopCapturesFrom G c r := by
  intro hcap
  induction hcap with
  | step c' hmove _ ih =>
    obtain ⟨hr', r', hrmove, hI'⟩ := hstep _ _ hI c' hmove
    exact ih hr' r' hrmove hI'

private lemma isLegalCopMove_iff_toDigraph {G : SimpleGraph V} {k : ℕ} {c c' : Fin k → V} :
    IsLegalCopMove G c c' ↔ G.toDigraph.IsLegalCopMove c c' := by
  simp only [isLegalCopMove_iff, isLegalMove_iff, Digraph.isLegalCopMove_iff,
    toDigraph_adj, eq_comm]

private lemma robberReachable_one_toDigraph_iff {G : SimpleGraph V} {X : Set V} {r r' : V} :
    G.toDigraph.RobberReachable 1 X r r' ↔ r ∉ X ∧ r' ∉ X ∧ IsLegalMove G r r' := by
  constructor
  · rintro ⟨n, hn, hw⟩
    have hn1 : n ≤ 1 := Nat.cast_le.mp hn
    cases hw with
    | refl hr => exact ⟨hr, hr, IsLegalMove.refl G r⟩
    | @step m _ v _ hr huv hw' =>
      have hm0 : m = 0 := by omega
      subst hm0
      obtain ⟨rfl, hv⟩ := Digraph.avoidWalk_zero_iff.mp hw'
      exact ⟨hr, hv, .inr huv⟩
  · rintro ⟨hr, hr', hmove⟩
    rcases hmove with rfl | hadj
    · exact ⟨0, by simp, .refl hr⟩
    · exact ⟨1, le_rfl, .step hr hadj (.refl hr')⟩

private lemma copCapturesFrom_iff_toDigraph {G : SimpleGraph V} {k : ℕ} {c : Fin k → V} {r : V} :
    CopCapturesFrom G c r ↔ G.toDigraph.CopCapturesFrom 1 c r := by
  constructor
  · intro h
    induction h with
    | step c' hmove _ ih =>
      refine .step c' (isLegalCopMove_iff_toDigraph.mp hmove) fun r' hr' ↦ ?_
      obtain ⟨hr_not, _, hrmove⟩ := robberReachable_one_toDigraph_iff.mp hr'
      exact ih hr_not r' hrmove
  · intro h
    induction h with
    | step c' hmove _ ih =>
      refine .step c' (isLegalCopMove_iff_toDigraph.mpr hmove) fun hr_not r' hrmove ↦ ?_
      by_cases hr'_not : r' ∈ Set.range c'
      · exact .of_mem_range hr'_not
      · exact ih r' (robberReachable_one_toDigraph_iff.mpr ⟨hr_not, hr'_not, hrmove⟩)

private lemma avoidWalk_toDigraph_iff_exists_walk {G : SimpleGraph V} {B : Set V} {u v : V} :
    (∃ n : ℕ, G.toDigraph.AvoidWalk B n u v) ↔
      ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∉ B := by
  constructor
  · rintro ⟨n, hw⟩
    induction hw with
    | refl hu => exact ⟨.nil, fun x hx ↦ (List.mem_singleton.mp hx).symm ▸ hu⟩
    | step hu huv _ ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨.cons huv p, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hu
      · exact hp x hx'
  · rintro ⟨p, hp⟩
    induction p with
    | nil => exact ⟨0, .refl (hp _ (Walk.start_mem_support _))⟩
    | cons hadj q ih =>
      obtain ⟨n, hq⟩ := ih fun x hx ↦ hp x (List.mem_cons_of_mem _ hx)
      exact ⟨n + 1, .step (hp _ (List.mem_cons_self ..)) hadj hq⟩

/-- **Walking-phase lemma**: if every vertex in `B` is held fixed by some cop (`c i = c' i`) while
every cop can reach `c' i` in `G`, and the cops capture from `c'` whenever the robber can reach
`r'` from `r` along a walk avoiding `B`, then the cops capture from `(c, r)`. -/
theorem CopCapturesFrom.of_walk_phase {G : SimpleGraph V} {k : ℕ}
    {c c' : Fin k → V} {B : Set V} {r : V}
    (hB : ∀ b ∈ B, ∃ i : Fin k, c i = b ∧ c' i = b)
    (hreach : ∀ i : Fin k, G.Reachable (c i) (c' i))
    (hwin : ∀ r' : V, (∃ p : G.Walk r r', ∀ x ∈ p.support, x ∉ B) → CopCapturesFrom G c' r') :
    CopCapturesFrom G c r := by
  rw [copCapturesFrom_iff_toDigraph]
  refine Digraph.CopCapturesFrom.of_walk_phase hB
    (fun i ↦ by
      change Relation.ReflTransGen G.Adj (c i) (c' i)
      rw [← reachable_iff_reflTransGen]
      exact hreach i)
    fun r' hr' ↦ ?_
  obtain ⟨n, -, hw⟩ := hr'
  obtain ⟨p, hp⟩ := avoidWalk_toDigraph_iff_exists_walk.mp ⟨n, hw⟩
  exact copCapturesFrom_iff_toDigraph.mp (hwin r' ⟨p, hp⟩)

/-- `IsClassicalCopWin G k` holds when `k` cops have a winning strategy in classical Cops and
Robber on `G`. -/
@[expose] def IsClassicalCopWin (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c₀ : Fin k → V, ∀ r₀ : V, CopCapturesFrom G c₀ r₀

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsClassicalCopWin`. -/
lemma isClassicalCopWin_def (G : SimpleGraph V) (k : ℕ) :
    IsClassicalCopWin G k = ∃ c₀ : Fin k → V, ∀ r₀ : V, CopCapturesFrom G c₀ r₀ := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsClassicalCopWin`. -/
@[grind =]
theorem isClassicalCopWin_iff {G : SimpleGraph V} {k : ℕ} :
    IsClassicalCopWin G k ↔ ∃ c₀ : Fin k → V, ∀ r₀ : V, CopCapturesFrom G c₀ r₀ := .rfl

private lemma isClassicalCopWin_iff_toDigraph {G : SimpleGraph V} {k : ℕ} :
    IsClassicalCopWin G k ↔ G.toDigraph.IsCopWin 1 k := by
  simp only [isClassicalCopWin_iff, Digraph.isCopWin_iff, copCapturesFrom_iff_toDigraph]

/-- Adding cops preserves `PaperLib.SimpleGraph.IsClassicalCopWin` on any nonempty vertex type. -/
theorem IsClassicalCopWin.mono_cops [Nonempty V] {G : SimpleGraph V} {k k' : ℕ}
    (hle : k ≤ k') (h : IsClassicalCopWin G k) : IsClassicalCopWin G k' :=
  isClassicalCopWin_iff_toDigraph.mpr ((isClassicalCopWin_iff_toDigraph.mp h).mono_cops hle)

/-- On any finite vertex type `V`, `Nat.card V` cops win by occupying every vertex. -/
theorem isClassicalCopWin_natCard [Finite V] (G : SimpleGraph V) :
    IsClassicalCopWin G (Nat.card V) :=
  isClassicalCopWin_iff_toDigraph.mpr (G.toDigraph.isCopWin_natCard 1)

/-- On a nonempty vertex type, zero cops never win. -/
theorem not_isClassicalCopWin_zero [Nonempty V] (G : SimpleGraph V) : ¬ IsClassicalCopWin G 0 :=
  fun h ↦ G.toDigraph.not_isCopWin_zero 1 (isClassicalCopWin_iff_toDigraph.mp h)

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.IsClassicalCopWin`. -/
theorem Iso.isClassicalCopWin_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {k : ℕ} :
    IsClassicalCopWin G k ↔ IsClassicalCopWin H k := by
  constructor
  · rintro ⟨c₀, hc₀⟩
    refine ⟨φ ∘ c₀, fun w ↦ ?_⟩
    obtain ⟨r₀, rfl⟩ := φ.surjective w
    exact (Iso.copCapturesFrom_iff φ).mpr (hc₀ r₀)
  · rintro ⟨c₀, hc₀⟩
    refine ⟨φ.symm ∘ c₀, fun r₀ ↦ ?_⟩
    have hcomp : φ ∘ (φ.symm ∘ c₀) = c₀ := by ext i; exact φ.apply_symm_apply (c₀ i)
    exact (Iso.copCapturesFrom_iff φ).mp (hcomp.symm ▸ hc₀ (φ r₀))

/-- Robber evasion invariant refuting `IsClassicalCopWin G k`. -/
theorem not_isClassicalCopWin_of_invariant {G : SimpleGraph V} {k : ℕ}
    (I : (Fin k → V) → V → Prop)
    (hinit : ∀ c₀ : Fin k → V, ∃ r₀ : V, I c₀ r₀)
    (hstep : ∀ c r, I c r → ∀ c', IsLegalCopMove G c c' →
      r ∉ Set.range c' ∧ ∃ r', IsLegalMove G r r' ∧ I c' r') : ¬ IsClassicalCopWin G k := by
  rintro ⟨c₀, hc₀⟩
  obtain ⟨r₀, hr₀⟩ := hinit c₀
  exact not_copCapturesFrom_of_invariant I hstep hr₀ (hc₀ r₀)

/-- The cop number `c(G)` of a finite simple graph `G`, defined as the least number of cops with
a winning strategy. -/
noncomputable def classicalCopNumber [Finite V] (G : SimpleGraph V) : ℕ :=
  let _ := Fintype.ofFinite V
  sInf {k : ℕ | k ≤ Fintype.card V ∧ IsClassicalCopWin G k}

/-- Definitional unfolding of `PaperLib.SimpleGraph.classicalCopNumber`. -/
lemma classicalCopNumber_def [Finite V] (G : SimpleGraph V) :
    classicalCopNumber G = sInf {k : ℕ | IsClassicalCopWin G k} := by
  let _ := Fintype.ofFinite V
  have hnat : IsClassicalCopWin G (Fintype.card V) := by
    simpa only [Nat.card_eq_fintype_card] using isClassicalCopWin_natCard G
  unfold classicalCopNumber
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le ⟨Nat.sInf_le hnat, Nat.sInf_mem (s := {k : ℕ | IsClassicalCopWin G k})
      ⟨Fintype.card V, hnat⟩⟩
  · exact Nat.sInf_le (Nat.sInf_mem
      (s := {k : ℕ | k ≤ Fintype.card V ∧ IsClassicalCopWin G k})
      ⟨Fintype.card V, le_rfl, hnat⟩).2

/-- The classical cop number equals the speed-`1` fast cop number. -/
theorem classicalCopNumber_eq_fastCopNumber_one [Finite V] (G : SimpleGraph V) :
    classicalCopNumber G = G.fastCopNumber 1 := by
  simp only [classicalCopNumber_def, fastCopNumber_def, Digraph.fastCopNumber_def,
    isClassicalCopWin_iff_toDigraph]

/-- On any finite vertex type, `classicalCopNumber G` cops have a winning strategy on `G`. -/
theorem isClassicalCopWin_classicalCopNumber [Finite V] (G : SimpleGraph V) :
    IsClassicalCopWin G (classicalCopNumber G) :=
  isClassicalCopWin_iff_toDigraph.mpr
    (classicalCopNumber_eq_fastCopNumber_one G ▸ G.toDigraph.isCopWin_fastCopNumber 1)

/-- If `k` cops win on `G`, then `classicalCopNumber G ≤ k`. -/
theorem classicalCopNumber_le_of_isClassicalCopWin [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : IsClassicalCopWin G k) : classicalCopNumber G ≤ k := by
  rw [classicalCopNumber_def]
  exact Nat.sInf_le h

/-- On a finite nonempty vertex type, `classicalCopNumber G ≤ k` if and only if
`IsClassicalCopWin G k`. -/
@[simp, grind =]
theorem classicalCopNumber_le_iff [Finite V] [Nonempty V] {G : SimpleGraph V} {k : ℕ} :
    classicalCopNumber G ≤ k ↔ IsClassicalCopWin G k :=
  ⟨fun hle ↦ (isClassicalCopWin_classicalCopNumber G).mono_cops hle,
    classicalCopNumber_le_of_isClassicalCopWin⟩

/-- On a finite nonempty vertex type, at least one cop is always required. -/
theorem one_le_classicalCopNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ classicalCopNumber G :=
  classicalCopNumber_eq_fastCopNumber_one G ▸ G.one_le_fastCopNumber 1

/-- On an empty vertex type, the cop number is `0`. -/
theorem classicalCopNumber_eq_zero_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    classicalCopNumber G = 0 :=
  Nat.le_zero.mp (classicalCopNumber_le_of_isClassicalCopWin ⟨Fin.elim0, fun r ↦ isEmptyElim r⟩)

/-- On any finite vertex type, `classicalCopNumber G ≤ Nat.card V`. -/
theorem classicalCopNumber_le_natCard [Finite V] (G : SimpleGraph V) :
    classicalCopNumber G ≤ Nat.card V :=
  classicalCopNumber_le_of_isClassicalCopWin (isClassicalCopWin_natCard G)

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.classicalCopNumber`. -/
theorem Iso.classicalCopNumber_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : classicalCopNumber G = classicalCopNumber H := by
  simp only [classicalCopNumber_def, (Iso.isClassicalCopWin_iff φ)]

/-- Robber evasion lower bound: an evasion invariant on `k` cops proves `k < classicalCopNumber G`
on any finite nonempty vertex type. -/
theorem lt_classicalCopNumber_of_invariant [Finite V] [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (I : (Fin k → V) → V → Prop)
    (hinit : ∀ c₀ : Fin k → V, ∃ r₀ : V, I c₀ r₀)
    (hstep : ∀ c r, I c r → ∀ c', IsLegalCopMove G c c' →
      r ∉ Set.range c' ∧ ∃ r', IsLegalMove G r r' ∧ I c' r') : k < classicalCopNumber G := by
  by_contra hle
  exact not_isClassicalCopWin_of_invariant I hinit hstep
    (classicalCopNumber_le_iff.mp (Nat.not_lt.mp hle))

end ClassicalGame

/-! ### Section 2: Disconnected Graphs and Reflexive Retractions -/

section DisconnectedAndRetract
variable {V W : Type*}

/-- Every nonempty finite disconnected graph has cop number at least `2`. -/
theorem two_le_classicalCopNumber_of_not_connected [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : ¬ G.Connected) : 2 ≤ classicalCopNumber G := by
  have hlt : 1 < classicalCopNumber G := by
    refine lt_classicalCopNumber_of_invariant (fun (c : Fin 1 → V) r ↦ ¬ G.Reachable (c 0) r) ?_ ?_
    · intro c₀
      by_contra! hall
      exact hG ⟨fun u v ↦ (hall u).symm.trans (hall v)⟩
    · intro c r hI c' hmove
      have hnot : ¬ G.Reachable (c' 0) r := fun hr ↦ hI ((hmove 0).reachable.trans hr)
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, r, IsLegalMove.refl G r, hnot⟩
      rw [Fin.eq_zero i] at hi
      exact hnot (hi ▸ Reachable.refl (G := G) r)
  omega

/-- `H` is a reflexive retract of `G` if there exist a reflexive homomorphism `f : V → W` and an
induced embedding `g : H ↪g G` such that `f (g w) = w` for all `w : W`. -/
@[expose] def IsRetract (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ (f : V → W) (g : H ↪g G), (∀ w : W, f (g w) = w) ∧
    ∀ ⦃u v : V⦄, G.Adj u v → IsLegalMove H (f u) (f v)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsRetract`. -/
lemma isRetract_def (G : SimpleGraph V) (H : SimpleGraph W) :
    IsRetract G H = (∃ (f : V → W) (g : H ↪g G), (∀ w : W, f (g w) = w) ∧
      ∀ ⦃u v : V⦄, G.Adj u v → IsLegalMove H (f u) (f v)) := rfl

/-- Any graph homomorphism `f : G →g H` with an induced section `g : H ↪g G` exhibits `H` as a
reflexive retract of `G`. -/
theorem IsRetract.of_hom {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (g : H ↪g G) (hfg : ∀ w : W, f (g w) = w) : IsRetract G H :=
  ⟨f, g, hfg, fun _ _ hadj ↦ .inr (f.map_adj hadj)⟩

/-- Every simple graph is a reflexive retract of itself. -/
theorem IsRetract.refl (G : SimpleGraph V) : IsRetract G G :=
  ⟨id, Embedding.refl, fun _ ↦ rfl, fun _ _ hadj ↦ .inr hadj⟩

private lemma copCapturesFrom_of_isRetract {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (g : H ↪g G) (hfg : ∀ w : W, f (g w) = w)
    (hf : ∀ ⦃u v : V⦄, G.Adj u v → IsLegalMove H (f u) (f v))
    {k : ℕ} {c : Fin k → V} {w : W} (h : CopCapturesFrom G c (g w)) :
    CopCapturesFrom H (f ∘ c) w := by
  generalize hr : g w = r at h
  induction h generalizing w with
  | @step c r c' hmove _ ih =>
    subst hr
    have hmoveH : IsLegalCopMove H (f ∘ c) (f ∘ c') := fun i ↦ by
      rcases hmove i with heq | hadj
      · exact .inl (congrArg f heq)
      · exact hf hadj
    refine .step (f ∘ c') hmoveH fun hw w' hw' ↦ ?_
    have hgnot : g w ∉ Set.range c' := fun ⟨i, hi⟩ ↦ hw ⟨i, by simp [hi, hfg]⟩
    have hgmove : IsLegalMove G (g w) (g w') := by
      rcases hw' with rfl | hadj
      · exact .inl rfl
      · exact .inr (g.map_rel_iff.mpr hadj)
    exact ih hgnot (g w') hgmove rfl

/-- Reflexive retracts have cop number at most that of the ambient graph. -/
theorem IsRetract.classicalCopNumber_le [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : IsRetract G H) :
    classicalCopNumber H ≤ classicalCopNumber G := by
  obtain ⟨f, g, hfg, hf⟩ := h
  obtain ⟨c₀, hc₀⟩ := isClassicalCopWin_classicalCopNumber G
  exact classicalCopNumber_le_of_isClassicalCopWin
    ⟨f ∘ c₀, fun w ↦ copCapturesFrom_of_isRetract f g hfg hf (hc₀ (g w))⟩

end DisconnectedAndRetract

/-! ### Section 3: Complete Graphs, Trees, Paths, and Cycles -/

section CompleteAndTreesAndCycles
variable {V : Type*}

/-- Every finite nonempty complete graph `⊤` has cop number `1`. -/
theorem classicalCopNumber_top [Finite V] [Nonempty V] :
    classicalCopNumber (⊤ : SimpleGraph V) = 1 := by
  rw [classicalCopNumber_eq_fastCopNumber_one]
  exact fastCopNumber_top 1

/-- Every nonempty finite complete graph `completeGraph (Fin n)` has cop number `1`. -/
theorem classicalCopNumber_completeGraph (n : ℕ) [NeZero n] :
    classicalCopNumber (completeGraph (Fin n)) = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  exact classicalCopNumber_top

private lemma isPath_cons_iff {T : SimpleGraph V} {a b c : V} {hadj : T.Adj a b}
    {p : T.Walk b c} : (Walk.cons hadj p).IsPath ↔ p.IsPath ∧ a ∉ p.support := by
  simp only [Walk.isPath_def, Walk.support_cons, List.nodup_cons, and_comm]

private lemma isPath_concat_iff {T : SimpleGraph V} {a b c : V} {p : T.Walk a b}
    {hadj : T.Adj b c} : (p.concat hadj).IsPath ↔ p.IsPath ∧ c ∉ p.support := by
  rw [← Walk.isPath_reverse_iff, Walk.reverse_concat, isPath_cons_iff, Walk.isPath_reverse_iff,
    Walk.support_reverse, List.mem_reverse]

private lemma tree_path_length_eq_dist {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (p : T.Walk u v) (hp : p.IsPath) : p.length = T.dist u v := by
  obtain ⟨q, hq, hqlen⟩ := (hT.connected u v).exists_path_of_dist
  have heq : (⟨p, hp⟩ : T.Path u v) = ⟨q, hq⟩ :=
    (hT.isAcyclic.subsingleton_path u v).elim _ _
  exact (congrArg Walk.length (Subtype.ext_iff.mp heq)).trans hqlen

private lemma tree_dist_step_towards {T : SimpleGraph V} (hT : T.IsTree) {c r : V}
    (hne : c ≠ r) : ∃ c' : V, T.Adj c c' ∧ T.dist c' r < T.dist c r := by
  obtain ⟨p, hp, hplen⟩ := (hT.connected c r).exists_path_of_dist
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ c' _ hadj q =>
    obtain ⟨hq, _⟩ := isPath_cons_iff.mp hp
    have hqlen : q.length = T.dist c' r := tree_path_length_eq_dist hT q hq
    exact ⟨c', hadj, by rw [← hplen, ← hqlen, Walk.length_cons]; omega⟩

private lemma tree_dist_adj_cases {T : SimpleGraph V} (hT : T.IsTree) (c c' x : V)
    (hadj : T.Adj c c') : T.dist c x = T.dist c' x + 1 ∨ T.dist c' x = T.dist c x + 1 := by
  simpa only [dist_comm] using hT.dist_eq_dist_add_one_of_adj x hadj

private lemma tree_branch_mem_of_adj_move {T : SimpleGraph V} (hT : T.IsTree) {c c' r r' : V}
    (hadj : T.Adj c c') (hne : r ≠ c') (hr : T.dist c' r < T.dist c r) (hrr' : T.Adj r r') :
    T.dist c' r' < T.dist c r' := by
  classical
  by_contra hnot
  have hcr : T.dist c r = T.dist c' r + 1 :=
    (tree_dist_adj_cases hT c c' r hadj).resolve_right (by omega)
  have hc'r' : T.dist c' r' = T.dist c r' + 1 :=
    (tree_dist_adj_cases hT c c' r' hadj).resolve_left (by omega)
  have htri : T.dist c' r' ≤ T.dist c' r + 1 := by
    have := hT.connected.dist_triangle (u := c') (v := r) (w := r')
    rw [dist_eq_one_iff_adj.mpr hrr'] at this
    exact this
  have hcr_eq : T.dist c r = T.dist c r' + 1 := by
    rcases hT.dist_eq_dist_add_one_of_adj c hrr' with h1 | h2
    · exact h1
    · omega
  have hc'r_eq : T.dist c' r = T.dist c r' := by omega
  obtain ⟨p, hp, hplen⟩ := (hT.connected c r').exists_path_of_dist
  have hc'_not : c' ∉ p.support := by
    intro hc'p
    have hle : T.dist c' r' ≤ (p.dropUntil c' hc'p).length := dist_le _
    have hlen_split : (p.takeUntil c' hc'p).length + (p.dropUntil c' hc'p).length = p.length := by
      rw [← Walk.length_append, Walk.take_spec]
    omega
  have hr_not : r ∉ p.support := by
    intro hrp
    have hle : T.dist c r ≤ (p.takeUntil r hrp).length := dist_le _
    have hlen_split : (p.takeUntil r hrp).length + (p.dropUntil r hrp).length = p.length := by
      rw [← Walk.length_append, Walk.take_spec]
    omega
  have hpath1 : (p.concat hrr'.symm).IsPath := isPath_concat_iff.mpr ⟨hp, hr_not⟩
  have hc'_not1 : c' ∉ (p.concat hrr'.symm).support := by
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (h | h)
    · exact hc'_not h
    · exact hne h.symm
  have hpath2 : (Walk.cons hadj.symm (p.concat hrr'.symm)).IsPath :=
    isPath_cons_iff.mpr ⟨hpath1, hc'_not1⟩
  have hlen2 : (Walk.cons hadj.symm (p.concat hrr'.symm)).length = T.dist c' r + 2 := by
    rw [Walk.length_cons, Walk.length_concat, hplen, hc'r_eq]
  have hlen_dist := tree_path_length_eq_dist hT _ hpath2
  omega

private lemma tree_branch_ssubset {T : SimpleGraph V} (hT : T.IsTree) {c c' c'' : V}
    (hadj1 : T.Adj c c') (hadj2 : T.Adj c' c'') (hne : c'' ≠ c) :
    {x : V | T.dist c'' x < T.dist c' x} ⊂ {x : V | T.dist c' x < T.dist c x} := by
  classical
  refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · change T.dist c'' x < T.dist c' x at hx
    change T.dist c' x < T.dist c x
    by_contra hnot
    have hc'x1 : T.dist c' x = T.dist c'' x + 1 :=
      (tree_dist_adj_cases hT c' c'' x hadj2).resolve_right (by omega)
    have hc'x2 : T.dist c' x = T.dist c x + 1 :=
      (tree_dist_adj_cases hT c c' x hadj1).resolve_left (by omega)
    obtain ⟨q, hq, hqlen⟩ := (hT.connected c x).exists_path_of_dist
    have hc'_not : c' ∉ q.support := by
      intro hc'q
      have hle : T.dist c' x ≤ (q.dropUntil c' hc'q).length := dist_le _
      have hlen_split : (q.takeUntil c' hc'q).length + (q.dropUntil c' hc'q).length = q.length := by
        rw [← Walk.length_append, Walk.take_spec]
      omega
    have hc''_not : c'' ∉ q.support := by
      intro hc''q
      have hle : T.dist c'' x ≤ (q.dropUntil c'' hc''q).length := dist_le _
      have hlen_split :
          (q.takeUntil c'' hc''q).length + (q.dropUntil c'' hc''q).length = q.length := by
        rw [← Walk.length_append, Walk.take_spec]
      have hpos : 0 < (q.takeUntil c'' hc''q).length := by
        by_contra _
        have hz0 : (q.takeUntil c'' hc''q).length = 0 := by omega
        have heq : c = c'' := by
          have h0 := Walk.getVert_zero (q.takeUntil c'' hc''q)
          have hl := Walk.getVert_length (q.takeUntil c'' hc''q)
          rw [hz0] at hl
          exact h0.symm.trans hl
        exact hne heq.symm
      omega
    have hpath1 : (Walk.cons hadj1.symm q).IsPath := isPath_cons_iff.mpr ⟨hq, hc'_not⟩
    have hc''_not1 : c'' ∉ (Walk.cons hadj1.symm q).support := by
      rw [Walk.support_cons, List.mem_cons]
      rintro (rfl | h)
      · exact hadj2.ne rfl
      · exact hc''_not h
    have hpath2 : (Walk.cons hadj2.symm (Walk.cons hadj1.symm q)).IsPath :=
      isPath_cons_iff.mpr ⟨hpath1, hc''_not1⟩
    have hlen2 : (Walk.cons hadj2.symm (Walk.cons hadj1.symm q)).length = T.dist c'' x + 2 := by
      rw [Walk.length_cons, Walk.length_cons, hqlen]
      omega
    have hlen_dist := tree_path_length_eq_dist hT _ hpath2
    omega
  · have hmem : c' ∈ {x : V | T.dist c' x < T.dist c x} := by
      change T.dist c' c' < T.dist c c'
      rw [dist_self, dist_eq_one_iff_adj.mpr hadj1]
      exact Nat.zero_lt_one
    have hnot : c' ∉ {x : V | T.dist c'' x < T.dist c' x} := by
      change ¬ (T.dist c'' c' < T.dist c' c')
      rw [dist_self]
      exact Nat.not_lt_zero _
    exact hnot (hsub hmem)

/-- Every nonempty finite tree has cop number `1`. -/
theorem IsTree.classicalCopNumber_eq_one [Finite V] [Nonempty V] {T : SimpleGraph V}
    (hT : T.IsTree) : classicalCopNumber T = 1 := by
  refine le_antisymm (classicalCopNumber_le_of_isClassicalCopWin ?_) (one_le_classicalCopNumber T)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hcap_branch : ∀ (m : ℕ) (c c' r : V),
      T.Adj c c' → T.dist c' r < T.dist c r →
      {x : V | T.dist c' x < T.dist c x}.ncard ≤ m →
      CopCapturesFrom T (fun _ : Fin 1 ↦ c) r := by
    intro m
    induction m with
    | zero =>
      intro c c' r _ hcr hcard
      have hpos : 0 < {x : V | T.dist c' x < T.dist c x}.ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨r, hcr⟩
      omega
    | succ m ih =>
      intro c c' r hadj hcr hcard
      refine .step (fun _ ↦ c') (fun _ ↦ .inr hadj) fun hrnot r' hrmove ↦ ?_
      have hne_c'r : c' ≠ r := fun heq ↦ hrnot ⟨0, heq⟩
      have hcr' : T.dist c' r' < T.dist c r' := by
        rcases hrmove with rfl | hrr'
        · exact hcr
        · exact tree_branch_mem_of_adj_move hT hadj hne_c'r.symm hcr hrr'
      by_cases heq_c'r' : c' = r'
      · exact .of_mem_range ⟨0, heq_c'r'⟩
      · obtain ⟨c'', hadj', hc''r'⟩ := tree_dist_step_towards hT heq_c'r'
        have hne_c''c : c'' ≠ c := by
          rintro rfl
          omega
        have hlt_card :
            {x : V | T.dist c'' x < T.dist c' x}.ncard <
              {x : V | T.dist c' x < T.dist c x}.ncard :=
          Set.ncard_lt_ncard (tree_branch_ssubset hT hadj hadj' hne_c''c) (Set.toFinite _)
        exact ih c' c'' r' hadj' hc''r' (by omega)
  refine ⟨fun _ ↦ v₀, fun r₀ ↦ ?_⟩
  by_cases heq : v₀ = r₀
  · exact .of_mem_range ⟨0, heq⟩
  · obtain ⟨c', hadj, hc'r₀⟩ := tree_dist_step_towards hT heq
    exact hcap_branch _ v₀ c' r₀ hadj hc'r₀ le_rfl

/-- Every nonempty finite path graph `pathGraph n` has cop number `1`. -/
theorem classicalCopNumber_pathGraph (n : ℕ) [NeZero n] : classicalCopNumber (pathGraph n) = 1 :=
  IsTree.classicalCopNumber_eq_one (isTree_pathGraph.mpr (NeZero.ne n))

private lemma cycleGraph_adj_iff_add_one {m : ℕ} {u v : Fin (m + 2)} :
    (cycleGraph (m + 2)).Adj u v ↔ u = v + 1 ∨ v = u + 1 := by
  rw [cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add, add_comm 1 v, add_comm 1 u]

private lemma fin4_add_ne {m : ℕ} (x d : Fin (m + 4)) (hd0 : 0 < d.val) (hd4 : d.val < 4) :
    x + d ≠ x := by
  intro heq
  have hd : d = 0 := add_left_cancel (heq.trans (add_zero x).symm)
  have hval := congrArg Fin.val hd
  rw [Fin.val_zero] at hval
  omega

private lemma fin4_val_two (m : ℕ) : ((1 : Fin (m + 4)) + 1).val = 2 := by
  rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by omega)]

private lemma fin4_val_three (m : ℕ) : ((1 : Fin (m + 4)) + 1 + 1).val = 3 := by
  rw [Fin.val_add, fin4_val_two, Fin.val_one, Nat.mod_eq_of_lt (by omega)]

private lemma fin4_val_one (m : ℕ) : (1 : Fin (m + 4)).val = 1 :=
  Fin.val_one (m + 3)

private lemma fin4_not_adj_add_two {m : ℕ} (x : Fin (m + 4)) :
    ¬ (cycleGraph (m + 4)).Adj x (x + (1 + 1)) := by
  rw [cycleGraph_adj_iff_add_one]
  rintro (h1 | h2)
  · have h3 : x + ((1 : Fin (m + 4)) + 1 + 1) = x := by
      calc x + ((1 : Fin (m + 4)) + 1 + 1) = (x + (1 + 1)) + 1 := by abel
      _ = x := h1.symm
    exact fin4_add_ne x ((1 : Fin (m + 4)) + 1 + 1)
      (by rw [fin4_val_three]; omega) (by rw [fin4_val_three]; omega) h3
  · have h1' : x + (1 : Fin (m + 4)) = x := by
      calc x + (1 : Fin (m + 4)) = (x + (1 + 1)) - 1 := by abel
      _ = (x + 1) - 1 := by rw [h2]
      _ = x := by abel
    exact fin4_add_ne x 1 (by rw [fin4_val_one]; omega) (by rw [fin4_val_one]; omega) h1'

/-- Every cycle graph `cycleGraph n` with `n ≥ 4` has cop number at least `2`. -/
theorem two_le_classicalCopNumber_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    2 ≤ classicalCopNumber (cycleGraph n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hlt : 1 < classicalCopNumber (cycleGraph (m + 4)) := by
    refine lt_classicalCopNumber_of_invariant
      (fun (c : Fin 1 → Fin (m + 4)) r ↦ r ≠ c 0 ∧ ¬ (cycleGraph (m + 4)).Adj (c 0) r) ?_ ?_
    · intro c₀
      refine ⟨c₀ 0 + (1 + 1), ?_, fin4_not_adj_add_two (c₀ 0)⟩
      exact fin4_add_ne (c₀ 0) ((1 : Fin (m + 4)) + 1)
        (by rw [fin4_val_two]; omega) (by rw [fin4_val_two]; omega)
    · intro c r ⟨hne, hnadj⟩ c' hmove
      have hne' : r ≠ c' 0 := by
        rcases hmove 0 with heq | hadj
        · exact heq ▸ hne
        · rintro rfl
          exact hnadj hadj
      have hr_not_range : r ∉ Set.range c' := by
        rintro ⟨i, hi⟩
        rw [Fin.eq_zero i] at hi
        exact hne' hi.symm
      refine ⟨hr_not_range, ?_⟩
      by_cases hadj' : (cycleGraph (m + 4)).Adj (c' 0) r
      · rw [cycleGraph_adj_iff_add_one] at hadj'
        rcases hadj' with hc'r | hrc'
        · have hr_eq : r - 1 + (1 + 1) = c' 0 := by
            calc r - 1 + (1 + 1) = r + 1 := by abel
            _ = c' 0 := hc'r.symm
          refine ⟨r - 1, .inr (cycleGraph_adj_iff_add_one.mpr (.inl (sub_add_cancel r 1).symm)),
            ?_, ?_⟩
          · intro heq
            rw [← hr_eq] at heq
            exact fin4_add_ne (r - 1) ((1 : Fin (m + 4)) + 1)
              (by rw [fin4_val_two]; omega) (by rw [fin4_val_two]; omega) heq.symm
          · rw [← hr_eq, adj_comm]
            exact fin4_not_adj_add_two (r - 1)
        · have hr_eq : r + 1 = c' 0 + (1 + 1) := by
            calc r + 1 = (c' 0 + 1) + 1 := by rw [hrc']
            _ = c' 0 + (1 + 1) := by abel
          refine ⟨r + 1, .inr (cycleGraph_adj_iff_add_one.mpr (.inr rfl)), ?_, ?_⟩
          · rw [hr_eq]
            exact fin4_add_ne (c' 0) ((1 + 1 : Fin (m + 4)))
              (by rw [fin4_val_two]; omega) (by rw [fin4_val_two]; omega)
          · rw [hr_eq]
            exact fin4_not_adj_add_two (c' 0)
      · exact ⟨r, IsLegalMove.refl (cycleGraph (m + 4)) r, hne', hadj'⟩
  omega

/-- The $3$-cycle `cycleGraph 3` has cop number `1`. -/
theorem classicalCopNumber_cycleGraph_three : classicalCopNumber (cycleGraph 3) = 1 := by
  rw [cycleGraph_three_eq_top]
  exact classicalCopNumber_top

end CompleteAndTreesAndCycles

/-! ### Section 4: Isometric Path $1$-Guardability and Cartesian Products -/

section GuardingAndBoxProd
variable {V W : Type*}

/-- An invariant `Inv : (Fin k → V) → V → Prop` is a guarding invariant for `H : Set V` if from
every state `(c, r)` satisfying `Inv c r` and every legal robber move `r → r'`, there is a legal
cop transition `c → c'` that captures `r'` whenever `r' ∈ H` and preserves `Inv c' r'`. -/
@[expose] def IsGuardingSet (G : SimpleGraph V) (H : Set V) {k : ℕ}
    (Inv : (Fin k → V) → V → Prop) : Prop :=
  ∀ c r, Inv c r → ∀ r', IsLegalMove G r r' →
    ∃ c', IsLegalCopMove G c c' ∧ (r' ∈ H → r' ∈ Set.range c') ∧ Inv c' r'

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsGuardingSet`. -/
lemma isGuardingSet_def (G : SimpleGraph V) (H : Set V) {k : ℕ}
    (Inv : (Fin k → V) → V → Prop) :
    IsGuardingSet G H Inv = (∀ c r, Inv c r → ∀ r', IsLegalMove G r r' →
      ∃ c', IsLegalCopMove G c c' ∧ (r' ∈ H → r' ∈ Set.range c') ∧ Inv c' r') := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsGuardingSet`. -/
@[grind =]
theorem isGuardingSet_iff {G : SimpleGraph V} {H : Set V} {k : ℕ}
    {Inv : (Fin k → V) → V → Prop} :
    IsGuardingSet G H Inv ↔ ∀ c r, Inv c r → ∀ r', IsLegalMove G r r' →
      ∃ c', IsLegalCopMove G c c' ∧ (r' ∈ H → r' ∈ Set.range c') ∧ Inv c' r' := .rfl

/-- `ReachesGuard G H Inv c r` holds when `k` cops at `c` can force the game against a robber at
`r` into a post-cop-move guarding state satisfying `Inv` in finitely many moves (or capture before
`Inv` is reached). -/
inductive ReachesGuard (G : SimpleGraph V) (H : Set V) {k : ℕ}
    (Inv : (Fin k → V) → V → Prop) : (Fin k → V) → V → Prop
  | cop_hit {c : Fin k → V} {r : V} (c' : Fin k → V) (hmove : IsLegalCopMove G c c')
      (hinv : r ∉ Set.range c' → Inv c' r) : ReachesGuard G H Inv c r
  | step {c : Fin k → V} {r : V} (c' : Fin k → V) (hmove : IsLegalCopMove G c c')
      (hnext : r ∉ Set.range c' → ∀ r' : V, IsLegalMove G r r' → ReachesGuard G H Inv c' r') :
      ReachesGuard G H Inv c r

/-- If a guarding state `Inv c r` already holds, `ReachesGuard` holds immediately. -/
theorem ReachesGuard.base {G : SimpleGraph V} {H : Set V} {k : ℕ}
    {Inv : (Fin k → V) → V → Prop} {c : Fin k → V} {r : V} (h : Inv c r) :
    ReachesGuard G H Inv c r :=
  .cop_hit c (IsLegalCopMove.refl G c) fun _ ↦ h

/-- If a legal cop transition `c → c'` places a cop on `r`, `ReachesGuard` holds immediately. -/
theorem ReachesGuard.of_copMove_capture {G : SimpleGraph V} {H : Set V} {k : ℕ}
    {Inv : (Fin k → V) → V → Prop} {c c' : Fin k → V} {r : V}
    (hmove : IsLegalCopMove G c c') (hr : r ∈ Set.range c') :
    ReachesGuard G H Inv c r :=
  .cop_hit c' hmove fun hnot ↦ (hnot hr).elim

/-- If a cop already occupies `r`, `ReachesGuard` holds immediately. -/
theorem ReachesGuard.of_mem_range {G : SimpleGraph V} {H : Set V} {k : ℕ}
    {Inv : (Fin k → V) → V → Prop} {c : Fin k → V} {r : V}
    (hr : r ∈ Set.range c) : ReachesGuard G H Inv c r :=
  .of_copMove_capture (IsLegalCopMove.refl G c) hr

/-- A vertex subset `H : Set V` is `k`-guardable in `G` if there is a guarding invariant `Inv`
and an initial `k`-cop placement `c₀` from which `ReachesGuard G H Inv c₀ r₀` holds for every
initial robber vertex `r₀ : V`. -/
@[expose] def IsGuardable (G : SimpleGraph V) (k : ℕ) (H : Set V) : Prop :=
  ∃ Inv, IsGuardingSet G H Inv ∧ ∃ c₀ : Fin k → V, ∀ r₀ : V, ReachesGuard G H Inv c₀ r₀

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsGuardable`. -/
lemma isGuardable_def (G : SimpleGraph V) (k : ℕ) (H : Set V) :
    IsGuardable G k H =
      (∃ Inv, IsGuardingSet G H Inv ∧ ∃ c₀ : Fin k → V, ∀ r₀ : V, ReachesGuard G H Inv c₀ r₀) :=
  rfl

/-- Characterization of `PaperLib.SimpleGraph.IsGuardable`. -/
@[grind =]
theorem isGuardable_iff {G : SimpleGraph V} {k : ℕ} {H : Set V} :
    IsGuardable G k H ↔
      ∃ Inv, IsGuardingSet G H Inv ∧ ∃ c₀ : Fin k → V, ∀ r₀ : V, ReachesGuard G H Inv c₀ r₀ :=
  .rfl

/-- Guarding the entire vertex set `Set.univ` implies a classical winning strategy. -/
theorem IsGuardable.isClassicalCopWin_of_univ {G : SimpleGraph V} {k : ℕ}
    (h : IsGuardable G k Set.univ) : IsClassicalCopWin G k := by
  obtain ⟨Inv, hguard, c₀, hreach⟩ := h
  have hcap : ∀ {c : Fin k → V} {r : V},
      ReachesGuard G Set.univ Inv c r → CopCapturesFrom G c r := by
    intro c r hcr
    induction hcr with
    | cop_hit c' hmove hinv =>
      refine .step c' hmove fun hnot r' hrm ↦ ?_
      obtain ⟨c'', hmove', hcap, _⟩ := hguard _ _ (hinv hnot) r' hrm
      exact .of_copMove_capture hmove' (hcap trivial)
    | step c' hmove _ ih =>
      exact .step c' hmove ih
  exact ⟨c₀, fun r₀ ↦ hcap (hreach r₀)⟩

private lemma isLegalMove_getVert_of_adj_index {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) (h1 : i ≤ j + 1) (h2 : j ≤ i + 1) :
    IsLegalMove G (p.getVert i) (p.getVert j) := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · obtain rfl : j = i + 1 := by omega
    exact .inr (p.adj_getVert_succ (by omega))
  · exact IsLegalMove.refl G _
  · obtain rfl : i = j + 1 := by omega
    exact .inr (p.adj_getVert_succ (by omega)).symm

private lemma reachable_getVert_self {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (k : ℕ) :
    G.Reachable u (p.getVert k) := by
  induction k generalizing u v p with
  | zero => rw [p.getVert_zero]
  | succ k ih =>
    cases p with
    | nil => exact Reachable.refl u
    | @cons _ w _ hadj q =>
      rw [Walk.getVert_cons_succ]
      exact hadj.reachable.trans (ih q)

/-- **Aigner–Fromme Isometric Path Lemma**: the vertex set of any geodesic walk `p` in `G` is
$1$-guardable (`IsGuardable G 1 {x : V | x ∈ p.support}`). -/
theorem Walk.IsGeodesic.isGuardable_one {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsGeodesic) : IsGuardable G 1 {x : V | x ∈ p.support} := by
  classical
  let m : ℕ := p.length
  let proj : V → ℕ := fun r ↦ if G.Reachable u r then min m (G.dist u r) else m
  let Inv : (Fin 1 → V) → V → Prop := fun c r ↦ c 0 = p.getVert (proj r)
  have hproj_le : ∀ r, proj r ≤ m := fun r ↦ by
    by_cases hr : G.Reachable u r
    · simp only [proj, hr, ↓reduceIte, min_le_iff, le_refl, true_or]
    · simp only [proj, hr, ↓reduceIte, le_refl]
  have hproj_move : ∀ {r r' : V}, IsLegalMove G r r' →
      proj r ≤ proj r' + 1 ∧ proj r' ≤ proj r + 1 := by
    intro r r' hrm
    rcases hrm with rfl | hadj
    · exact ⟨Nat.le_succ _, Nat.le_succ _⟩
    · have hreach_iff : G.Reachable u r ↔ G.Reachable u r' :=
        ⟨fun hr ↦ hr.trans hadj.reachable, fun hr' ↦ hr'.trans hadj.symm.reachable⟩
      by_cases hr : G.Reachable u r
      · have hr' : G.Reachable u r' := hreach_iff.mp hr
        simp only [proj, hr, hr', ↓reduceIte]
        rcases hadj.diff_dist_adj (u := u) with h | h | h <;> omega
      · have hr' : ¬ G.Reachable u r' := mt hreach_iff.mpr hr
        simp only [proj, hr, hr', ↓reduceIte]
        omega
  have hproj_getVert : ∀ {k : ℕ}, k ≤ m → proj (p.getVert k) = k := by
    intro k hk
    have hreach : G.Reachable u (p.getVert k) := reachable_getVert_self p k
    have hdist : G.dist u (p.getVert k) = k := by
      have h0 : p.getVert 0 = u := p.getVert_zero
      simpa only [h0, Nat.sub_zero] using hp.dist_getVert (Nat.zero_le k) hk
    simp only [proj, hreach, ↓reduceIte, hdist]
    exact min_eq_right hk
  refine ⟨Inv, ?_, fun _ ↦ p.getVert 0, ?_⟩
  · intro c r hInv r' hrm
    have ⟨h1, h2⟩ := hproj_move hrm
    refine ⟨fun _ ↦ p.getVert (proj r'), fun idx ↦ ?_, fun hr'mem ↦ ?_, rfl⟩
    · rw [Fin.eq_zero idx, hInv]
      exact isLegalMove_getVert_of_adj_index p (hproj_le r) (hproj_le r') h1 h2
    · obtain ⟨k, hk_eq, hkm⟩ := Walk.mem_support_iff_exists_getVert.mp hr'mem
      refine ⟨0, ?_⟩
      rw [← hk_eq, hproj_getVert hkm]
  · intro r₀
    have hreach : ∀ (d i : ℕ) (r : V), i ≤ proj r → m - i ≤ d →
        ReachesGuard G {x : V | x ∈ p.support} Inv (fun _ ↦ p.getVert i) r := by
      intro d
      induction d with
      | zero =>
        intro i r hip hdi
        have hrm := hproj_le r
        have him : i = m := by omega
        have hip_eq : i = proj r := le_antisymm hip (him ▸ hproj_le r)
        exact .base (congrArg p.getVert hip_eq)
      | succ d ih =>
        intro i r hip hdi
        rcases eq_or_lt_of_le hip with rfl | hlt
        · exact .base rfl
        · have hi1 : i + 1 ≤ m := le_trans hlt (hproj_le r)
          have hmove1 : IsLegalCopMove G (fun _ : Fin 1 ↦ p.getVert i)
              (fun _ ↦ p.getVert (i + 1)) :=
            fun _ ↦ isLegalMove_getVert_of_adj_index p (le_trans hip (hproj_le r)) hi1
              (by omega) le_rfl
          by_cases heq1 : i + 1 = proj r
          · exact .cop_hit (fun _ ↦ p.getVert (i + 1)) hmove1 fun _ ↦ congrArg p.getVert heq1
          · refine .step (fun _ ↦ p.getVert (i + 1)) hmove1 fun _ r' hrm ↦ ?_
            have h2 := (hproj_move hrm).1
            exact ih (i + 1) r' (by omega) (by omega)
    exact hreach m 0 r₀ (Nat.zero_le _) le_rfl

private def combineCops {α : Type*} {p q : ℕ} (c₁ : Fin p → α) (c₂ : Fin q → α) :
    Fin (p + q) → α :=
  Fin.addCases c₁ c₂

private lemma isLegalCopMove_combineCops {α : Type*} {H : SimpleGraph α} {p q : ℕ}
    {c₁ c₁' : Fin p → α} {c₂ c₂' : Fin q → α}
    (h₁ : IsLegalCopMove H c₁ c₁') (h₂ : IsLegalCopMove H c₂ c₂') :
    IsLegalCopMove H (combineCops c₁ c₂) (combineCops c₁' c₂') := by
  intro idx
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
  · simpa only [combineCops, Fin.addCases_left] using h₁ i
  · simpa only [combineCops, Fin.addCases_right] using h₂ j

private lemma mem_range_combineCops_left {α : Type*} {p q : ℕ} {c₁ : Fin p → α}
    {c₂ : Fin q → α} {x : α} (hx : x ∈ Set.range c₁) :
    x ∈ Set.range (combineCops c₁ c₂) := by
  obtain ⟨i, rfl⟩ := hx
  exact ⟨Fin.castAdd q i, by simp only [combineCops, Fin.addCases_left]⟩

private lemma mem_range_combineCops_right {α : Type*} {p q : ℕ} {c₁ : Fin p → α}
    {c₂ : Fin q → α} {x : α} (hx : x ∈ Set.range c₂) :
    x ∈ Set.range (combineCops c₁ c₂) := by
  obtain ⟨j, rfl⟩ := hx
  exact ⟨Fin.natAdd p j, by simp only [combineCops, Fin.addCases_right]⟩

private lemma boxProd_isLegalMove_left {G : SimpleGraph V} {H : SimpleGraph W}
    {u u' : V} (w : W) (h : IsLegalMove G u u') :
    IsLegalMove (G □ H) (u, w) (u', w) := by
  rcases h with rfl | hadj
  · exact IsLegalMove.refl _ _
  · exact .inr (boxProd_adj.mpr (.inl ⟨hadj, rfl⟩))

private lemma boxProd_isLegalMove_right {G : SimpleGraph V} {H : SimpleGraph W}
    (u : V) {w w' : W} (h : IsLegalMove H w w') :
    IsLegalMove (G □ H) (u, w) (u, w') := by
  rcases h with rfl | hadj
  · exact IsLegalMove.refl _ _
  · exact .inr (boxProd_adj.mpr (.inr ⟨hadj, rfl⟩))

private lemma boxProd_walk_to_target_aux {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (a₁ b₁ : V) (a₂ b₂ : W) :
    ((a₁, a₂) = (b₁, b₂)) ∨ ∃ a' : V × W, (G □ H).Adj (a₁, a₂) a' ∧
      (G.dist a'.1 b₁ + H.dist a'.2 b₂ < G.dist a₁ b₁ + H.dist a₂ b₂) := by
  by_cases h1 : a₁ = b₁
  · by_cases h2 : a₂ = b₂
    · exact .inl (Prod.ext h1 h2)
    · obtain ⟨p, _, hplen⟩ := (hH a₂ b₂).exists_path_of_dist
      cases p with
      | nil => exact (h2 rfl).elim
      | @cons _ w' _ hadj q =>
        have hqle : H.dist w' b₂ ≤ q.length := dist_le q
        refine .inr ⟨(a₁, w'), boxProd_adj.mpr (.inr ⟨hadj, rfl⟩), ?_⟩
        dsimp only
        rw [Walk.length_cons] at hplen
        omega
  · obtain ⟨p, _, hplen⟩ := (hG a₁ b₁).exists_path_of_dist
    cases p with
    | nil => exact (h1 rfl).elim
    | @cons _ u' _ hadj q =>
      have hqle : G.dist u' b₁ ≤ q.length := dist_le q
      refine .inr ⟨(u', a₂), boxProd_adj.mpr (.inl ⟨hadj, rfl⟩), ?_⟩
      dsimp only
      rw [Walk.length_cons] at hplen
      omega

private lemma boxProd_walk_to_target {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (a b : V × W) :
    (a = b) ∨ ∃ a' : V × W, (G □ H).Adj a a' ∧
      (G.dist a'.1 b.1 + H.dist a'.2 b.2 < G.dist a.1 b.1 + H.dist a.2 b.2) :=
  boxProd_walk_to_target_aux hG hH a.1 b.1 a.2 b.2

private lemma boxProd_copCapturesFrom_walk_phase2 {G : SimpleGraph V} {H : SimpleGraph W}
    {p q : ℕ} (hG : G.Connected) (hH : H.Connected)
    {c₀G : Fin p → V} (hc₀G : ∀ u : V, CopCapturesFrom G c₀G u)
    {y : Fin q → W} {r_anc : W}
    (ih_synced : ∀ (cG' : Fin p → V × W) (cH' : Fin q → V × W) (r' : V × W),
      (∀ j, (cH' j).2 = y j) → (∀ j, (cH' j).1 = r'.1) →
      IsLegalMove H r_anc r'.2 →
      CopCapturesFrom (G □ H) (combineCops cG' cH') r') :
    ∀ (d : ℕ) (cG : Fin p → V × W) (cH : Fin q → V × W) (r₁ : V),
      (∑ i : Fin p, (G.dist (cG i).1 (c₀G i) + H.dist (cG i).2 r_anc)) ≤ d →
      (∀ j, (cH j).2 = y j) → (∀ j, IsLegalMove G (cH j).1 r₁) →
      CopCapturesFrom (G □ H) (combineCops cG cH) (r₁, r_anc) := by
  classical
  have hbase : ∀ (cG : Fin p → V × W) (cH : Fin q → V × W) (r₁ : V),
      (∀ i, cG i = (c₀G i, r_anc)) →
      (∀ j, (cH j).2 = y j) → (∀ j, IsLegalMove G (cH j).1 r₁) →
      CopCapturesFrom (G □ H) (combineCops cG cH) (r₁, r_anc) := by
    intro cG cH r₁ hcG_eq hy hshadow
    have hfromG : ∀ (c₁ : Fin p → V) (cH₁ : Fin q → V × W) (u : V),
        CopCapturesFrom G c₁ u →
        (∀ j, (cH₁ j).2 = y j) → (∀ j, IsLegalMove G (cH₁ j).1 u) →
        CopCapturesFrom (G □ H) (combineCops (fun i ↦ (c₁ i, r_anc)) cH₁) (u, r_anc) := by
      intro c₁ cH₁ u hcapG
      induction hcapG generalizing cH₁ with
      | @step c₁ u c₁' hmove₁ _ ih₁ =>
        intro hy₁ hsh₁
        let cH₁' : Fin q → V × W := fun j ↦ (u, y j)
        have hmoveH₁ : IsLegalCopMove (G □ H) cH₁ cH₁' := fun j ↦ by
          rw [← Prod.eta (cH₁ j), hy₁ j]
          exact boxProd_isLegalMove_left (y j) (hsh₁ j)
        have hmoveG₁ :
            IsLegalCopMove (G □ H) (fun i ↦ (c₁ i, r_anc)) (fun i ↦ (c₁' i, r_anc)) :=
          fun i ↦ boxProd_isLegalMove_left r_anc (hmove₁ i)
        by_cases hu : u ∈ Set.range c₁'
        · obtain ⟨i₀, hi₀⟩ := hu
          refine .of_copMove_capture (isLegalCopMove_combineCops hmoveG₁ hmoveH₁) ?_
          exact mem_range_combineCops_left ⟨i₀, Prod.ext hi₀ rfl⟩
        · refine .step _ (isLegalCopMove_combineCops hmoveG₁ hmoveH₁) fun _ r' hrm' ↦ ?_
          rcases hrm' with rfl | hadj'
          · exact ih_synced _ cH₁' (u, r_anc) (fun _ ↦ rfl) (fun _ ↦ rfl) (IsLegalMove.refl _ _)
          · rw [boxProd_adj] at hadj'
            rcases hadj' with ⟨hadjG, hr2⟩ | ⟨hadjH, hr1⟩
            · rw [← Prod.eta r', ← hr2]
              exact ih₁ hu r'.1 (.inr hadjG) cH₁' (fun _ ↦ rfl) fun _ ↦ .inr hadjG
            · exact ih_synced _ cH₁' r' (fun _ ↦ rfl) (fun _ ↦ hr1) (.inr hadjH)
    have hcG_fun : cG = fun i ↦ (c₀G i, r_anc) := funext hcG_eq
    rw [hcG_fun]
    exact hfromG c₀G cH r₁ (hc₀G r₁) hy hshadow
  intro d
  induction d with
  | zero =>
    intro cG cH r₁ hd hy hshadow
    refine hbase cG cH r₁ (fun i ↦ ?_) hy hshadow
    have h0 : G.dist (cG i).1 (c₀G i) + H.dist (cG i).2 r_anc = 0 :=
      Nat.le_zero.mp ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hd)
    have h1 : G.dist (cG i).1 (c₀G i) = 0 := by omega
    have h2 : H.dist (cG i).2 r_anc = 0 := by omega
    exact Prod.ext ((hG _ _).dist_eq_zero_iff.mp h1) ((hH _ _).dist_eq_zero_iff.mp h2)
  | succ d ih =>
    intro cG cH r₁ hd hy hshadow
    by_cases hall : ∀ i : Fin p, cG i = (c₀G i, r_anc)
    · exact hbase cG cH r₁ hall hy hshadow
    · have hex : ∃ i₀ : Fin p, cG i₀ ≠ (c₀G i₀, r_anc) := by
        by_contra! h
        exact hall h
      obtain ⟨i₀, hi₀⟩ := hex
      let stepG : Fin p → V × W := fun i ↦
        if h : cG i = (c₀G i, r_anc) then cG i
        else (boxProd_walk_to_target hG hH (cG i) (c₀G i, r_anc)).resolve_left h |>.choose
      have hmoveG : IsLegalCopMove (G □ H) cG stepG := fun i ↦ by
        by_cases h : cG i = (c₀G i, r_anc)
        · simp only [stepG, h, ↓reduceDIte, IsLegalMove.refl]
        · simp only [stepG, h, ↓reduceDIte]
          exact .inr
            ((boxProd_walk_to_target hG hH (cG i) (c₀G i, r_anc)).resolve_left h).choose_spec.1
      have hle_i : ∀ i : Fin p,
          G.dist (stepG i).1 (c₀G i) + H.dist (stepG i).2 r_anc ≤
            G.dist (cG i).1 (c₀G i) + H.dist (cG i).2 r_anc := fun i ↦ by
        by_cases h : cG i = (c₀G i, r_anc)
        · simp only [stepG, h, ↓reduceDIte, le_refl]
        · simp only [stepG, h, ↓reduceDIte]
          exact le_of_lt
            ((boxProd_walk_to_target hG hH (cG i) (c₀G i, r_anc)).resolve_left h).choose_spec.2
      have hlt_i0 :
          G.dist (stepG i₀).1 (c₀G i₀) + H.dist (stepG i₀).2 r_anc <
            G.dist (cG i₀).1 (c₀G i₀) + H.dist (cG i₀).2 r_anc := by
        simp only [stepG, hi₀, ↓reduceDIte]
        exact ((boxProd_walk_to_target hG hH (cG i₀) (c₀G i₀, r_anc)).resolve_left
          hi₀).choose_spec.2
      have hsum_lt :
          (∑ i : Fin p, (G.dist (stepG i).1 (c₀G i) + H.dist (stepG i).2 r_anc)) <
            (∑ i : Fin p, (G.dist (cG i).1 (c₀G i) + H.dist (cG i).2 r_anc)) :=
        Finset.sum_lt_sum (fun i _ ↦ hle_i i) ⟨i₀, Finset.mem_univ i₀, hlt_i0⟩
      let cH' : Fin q → V × W := fun j ↦ (r₁, y j)
      have hmoveH : IsLegalCopMove (G □ H) cH cH' := fun j ↦ by
        rw [← Prod.eta (cH j), hy j]
        exact boxProd_isLegalMove_left (y j) (hshadow j)
      refine .step (combineCops stepG cH') (isLegalCopMove_combineCops hmoveG hmoveH)
        fun _ r' hrm' ↦ ?_
      rcases hrm' with rfl | hadj'
      · exact ih_synced _ cH' (r₁, r_anc) (fun _ ↦ rfl) (fun _ ↦ rfl) (IsLegalMove.refl _ _)
      · rw [boxProd_adj] at hadj'
        rcases hadj' with ⟨hadjG, hr2⟩ | ⟨hadjH, hr1⟩
        · rw [← Prod.eta r', ← hr2]
          exact ih stepG cH' r'.1 (by omega) (fun _ ↦ rfl) fun _ ↦ .inr hadjG
        · exact ih_synced _ cH' r' (fun _ ↦ rfl) (fun _ ↦ hr1) (.inr hadjH)

private lemma boxProd_phase2 {G : SimpleGraph V} {H : SimpleGraph W} {p q : ℕ}
    (hG : G.Connected) (hH : H.Connected)
    {c₀G : Fin p → V} (hc₀G : ∀ u : V, CopCapturesFrom G c₀G u) :
    ∀ {y : Fin q → W} {w : W}, CopCapturesFrom H y w →
      ∀ (cG : Fin p → V × W) (cH : Fin q → V × W) (r : V × W), r.2 = w →
        (∀ j, (cH j).2 = y j) → (∀ j, (cH j).1 = r.1) →
        CopCapturesFrom (G □ H) (combineCops cG cH) r := by
  classical
  intro y w hcapH
  induction hcapH with
  | @step y w y' hmoveH hnextH ihH =>
    intro cG cH r hw hy hx
    subst hw
    let cH' : Fin q → V × W := fun j ↦ (r.1, y' j)
    have hmoveH' : IsLegalCopMove (G □ H) cH cH' := fun j ↦ by
      rw [← Prod.eta (cH j), hx j, hy j]
      exact boxProd_isLegalMove_right r.1 (hmoveH j)
    by_cases hr2 : r.2 ∈ Set.range y'
    · obtain ⟨j₀, hj₀⟩ := hr2
      refine .of_copMove_capture
        (isLegalCopMove_combineCops (IsLegalCopMove.refl _ cG) hmoveH') ?_
      exact mem_range_combineCops_right ⟨j₀, Prod.ext rfl hj₀⟩
    · refine .step (combineCops cG cH')
        (isLegalCopMove_combineCops (IsLegalCopMove.refl _ cG) hmoveH') fun _ r' hrm' ↦ ?_
      rcases hrm' with rfl | hadj'
      · exact ihH hr2 r.2 (IsLegalMove.refl _ r.2) cG cH' r rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
      · rw [boxProd_adj] at hadj'
        rcases hadj' with ⟨hadjG, hr2'⟩ | ⟨hadjH, hr1'⟩
        · rw [← Prod.eta r', ← hr2']
          refine boxProd_copCapturesFrom_walk_phase2 hG hH hc₀G
            (fun cG' cH'' r'' hy'' hx'' hrm2 ↦
              ihH hr2 r''.2 hrm2 cG' cH'' r'' rfl hy'' hx'')
            (∑ i : Fin p, (G.dist (cG i).1 (c₀G i) + H.dist (cG i).2 r.2))
            cG cH' r'.1 le_rfl (fun _ ↦ rfl) fun _ ↦ .inr hadjG
        · exact ihH hr2 r'.2 (.inr hadjH) cG cH' r' rfl (fun _ ↦ rfl) (fun _ ↦ hr1')

private lemma copCapturesFrom_comp_equiv {α : Type*} {G : SimpleGraph α} {k₁ k₂ : ℕ}
    (σ : Fin k₂ ≃ Fin k₁) {c : Fin k₁ → α} {r : α} (h : CopCapturesFrom G c r) :
    CopCapturesFrom G (c ∘ σ) r := by
  induction h with
  | @step c r c' hmove _ ih =>
    refine .step (c' ∘ σ) (fun i ↦ hmove (σ i)) fun hr' r' hrm ↦ ?_
    have hr_not : r ∉ Set.range c' := fun ⟨j, hj⟩ ↦ hr' ⟨σ.symm j, by simp [hj]⟩
    exact ih hr_not r' hrm

private lemma boxProd_phase1_step {G : SimpleGraph V} {H : SimpleGraph W} {p q : ℕ}
    (hG : G.Connected) (hH : H.Connected)
    {c₀G : Fin p → V} (hc₀G : ∀ u : V, CopCapturesFrom G c₀G u)
    (c₀H : Fin q → W) (k : ℕ) (hk : k < q)
    (ih_next : ∀ (cG' : Fin p → V × W) (cH' : Fin q → V × W) (r' : V × W),
      (∀ j : Fin q, (cH' j).2 = c₀H j) →
      (∀ j : Fin q, j.val < k + 1 → IsLegalMove G (cH' j).1 r'.1) →
      CopCapturesFrom (G □ H) (combineCops cG' cH') r') :
    ∀ (d : ℕ) (cG : Fin p → V × W) (cH : Fin q → V × W) (r : V × W),
      (∑ i : Fin p, (G.dist (cG i).1 (c₀G i) + H.dist (cG i).2 (c₀H ⟨k, hk⟩))) ≤ d →
      (∀ j : Fin q, (cH j).2 = c₀H j) →
      (∀ j : Fin q, j.val < k → IsLegalMove G (cH j).1 r.1) →
      CopCapturesFrom (G □ H) (combineCops cG cH) r := by
  classical
  have hbase : ∀ (cG : Fin p → V × W) (cH : Fin q → V × W) (r : V × W),
      (∀ i, cG i = (c₀G i, c₀H ⟨k, hk⟩)) → (∀ j : Fin q, (cH j).2 = c₀H j) →
      (∀ j : Fin q, j.val < k → IsLegalMove G (cH j).1 r.1) →
      CopCapturesFrom (G □ H) (combineCops cG cH) r := by
    intro cG cH r hcG_eq hy hsh
    have hfromG : ∀ (c₁ : Fin p → V) (u : V),
        CopCapturesFrom G c₁ u →
        ∀ (cH₁ : Fin q → V × W) (r : V × W), r.1 = u → (∀ j : Fin q, (cH₁ j).2 = c₀H j) →
          (∀ j : Fin q, j.val < k → IsLegalMove G (cH₁ j).1 r.1) →
          CopCapturesFrom (G □ H) (combineCops (fun i ↦ (c₁ i, c₀H ⟨k, hk⟩)) cH₁) r := by
      intro c₁ u hcapG
      induction hcapG with
      | @step c₁ u c₁' hmove₁ _ ih₁ =>
        intro cH₁ r hu hy₁ hsh₁
        subst hu
        let cH₁' : Fin q → V × W := fun j ↦ if j.val < k then (r.1, c₀H j) else cH₁ j
        have hmoveH₁ : IsLegalCopMove (G □ H) cH₁ cH₁' := fun j ↦ by
          by_cases hj : j.val < k
          · simp only [cH₁', hj, ↓reduceIte]
            rw [← Prod.eta (cH₁ j), hy₁ j]
            exact boxProd_isLegalMove_left (c₀H j) (hsh₁ j hj)
          · simp only [cH₁', hj, ↓reduceIte, IsLegalMove.refl]
        have hy₁' : ∀ j : Fin q, (cH₁' j).2 = c₀H j := fun j ↦ by
          by_cases hj : j.val < k
          · simp only [cH₁', hj, ↓reduceIte]
          · simp only [cH₁', hj, ↓reduceIte, hy₁ j]
        have hmoveG₁ :
            IsLegalCopMove (G □ H)
              (fun i ↦ (c₁ i, c₀H ⟨k, hk⟩)) (fun i ↦ (c₁' i, c₀H ⟨k, hk⟩)) :=
          fun i ↦ boxProd_isLegalMove_left (c₀H ⟨k, hk⟩) (hmove₁ i)
        by_cases hu : r.1 ∈ Set.range c₁'
        · obtain ⟨i₀, hi₀⟩ := hu
          refine .step _ (isLegalCopMove_combineCops hmoveG₁ hmoveH₁) fun _ r' hrm' ↦ ?_
          have hrmG : IsLegalMove G r.1 r'.1 := by
            rcases hrm' with rfl | hadj'
            · exact IsLegalMove.refl G _
            · rw [boxProd_adj] at hadj'
              rcases hadj' with ⟨hadjG, _⟩ | ⟨_, hr1⟩
              · exact .inr hadjG
              · exact hr1 ▸ IsLegalMove.refl G _
          let σ := Equiv.swap (Fin.castAdd q i₀) (Fin.natAdd p ⟨k, hk⟩)
          let cG_sw : Fin p → V × W :=
            Function.update (fun i ↦ (c₁' i, c₀H ⟨k, hk⟩)) i₀ (cH₁' ⟨k, hk⟩)
          let cH_sw : Fin q → V × W := Function.update cH₁' ⟨k, hk⟩ (c₁' i₀, c₀H ⟨k, hk⟩)
          have hcomp : combineCops (fun i ↦ (c₁' i, c₀H ⟨k, hk⟩)) cH₁' =
              combineCops cG_sw cH_sw ∘ σ := by
            funext idx
            by_cases hidx : idx.val < p
            · obtain ⟨i, hi⟩ : ∃ i : Fin p, Fin.castAdd q i = idx :=
                ⟨Fin.castLT idx hidx, Fin.ext rfl⟩
              rw [← hi, Function.comp_apply]
              by_cases hii : i = i₀
              · subst hii
                simp only [σ, Equiv.swap_apply_left, combineCops, Fin.addCases_right, cH_sw,
                  Function.update_self]
                simp only [Fin.addCases_left]
              · have hne1 : Fin.castAdd q i ≠ Fin.castAdd q i₀ :=
                  fun h ↦ hii (Fin.ext (by simpa using congrArg Fin.val h))
                have hne2 : Fin.castAdd q i ≠ Fin.natAdd p ⟨k, hk⟩ :=
                  fun h ↦ by have := congrArg Fin.val h; simp at this; omega
                simp only [σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2, combineCops,
                  Fin.addCases_left, cG_sw, Function.update_of_ne hii]
            · obtain ⟨j, hj⟩ : ∃ j : Fin q, Fin.natAdd p j = idx :=
                ⟨⟨idx.val - p, by omega⟩, Fin.ext (by simp; omega)⟩
              rw [← hj, Function.comp_apply]
              by_cases hjk : j = ⟨k, hk⟩
              · subst hjk
                simp only [σ, Equiv.swap_apply_right, combineCops, Fin.addCases_left, cG_sw,
                  Function.update_self]
                simp only [Fin.addCases_right]
              · have hne1 : Fin.natAdd p j ≠ Fin.castAdd q i₀ :=
                  fun h ↦ by have := congrArg Fin.val h; simp at this; omega
                have hne2 : Fin.natAdd p j ≠ Fin.natAdd p ⟨k, hk⟩ :=
                  fun h ↦ hjk (Fin.ext (by simpa using congrArg Fin.val h))
                simp only [σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2, combineCops,
                  Fin.addCases_right, cH_sw, Function.update_of_ne hjk]
          rw [hcomp]
          refine copCapturesFrom_comp_equiv σ (ih_next cG_sw cH_sw r' (fun j ↦ ?_) (fun j hj ↦ ?_))
          · by_cases hjk : j = ⟨k, hk⟩
            · subst hjk
              simp only [cH_sw, Function.update_self]
            · simp only [cH_sw, Function.update_of_ne hjk, hy₁' j]
          · by_cases hjk : j = ⟨k, hk⟩
            · subst hjk
              simpa only [cH_sw, Function.update_self, hi₀] using hrmG
            · have hj_lt : j.val < k := by
                have hne_val : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
                omega
              simpa only [cH_sw, Function.update_of_ne hjk, cH₁', hj_lt, ↓reduceIte] using hrmG
        · refine .step _ (isLegalCopMove_combineCops hmoveG₁ hmoveH₁) fun _ r' hrm' ↦ ?_
          have hrmG : IsLegalMove G r.1 r'.1 := by
            rcases hrm' with rfl | hadj'
            · exact IsLegalMove.refl G _
            · rw [boxProd_adj] at hadj'
              rcases hadj' with ⟨hadjG, _⟩ | ⟨_, hr1⟩
              · exact .inr hadjG
              · exact hr1 ▸ IsLegalMove.refl G _
          exact ih₁ hu r'.1 hrmG cH₁' r' rfl hy₁' fun j hj ↦ by
            simpa only [cH₁', hj, ↓reduceIte] using hrmG
    have hcG_fun : cG = fun i ↦ (c₀G i, c₀H ⟨k, hk⟩) := funext hcG_eq
    rw [hcG_fun]
    exact hfromG c₀G r.1 (hc₀G r.1) cH r rfl hy hsh
  intro d
  induction d with
  | zero =>
    intro cG cH r hd hy hsh
    refine hbase cG cH r (fun i ↦ ?_) hy hsh
    have h0 : G.dist (cG i).1 (c₀G i) + H.dist (cG i).2 (c₀H ⟨k, hk⟩) = 0 :=
      Nat.le_zero.mp ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hd)
    have h1 : G.dist (cG i).1 (c₀G i) = 0 := by omega
    have h2 : H.dist (cG i).2 (c₀H ⟨k, hk⟩) = 0 := by omega
    exact Prod.ext ((hG _ _).dist_eq_zero_iff.mp h1) ((hH _ _).dist_eq_zero_iff.mp h2)
  | succ d ih =>
    intro cG cH r hd hy hsh
    by_cases hall : ∀ i : Fin p, cG i = (c₀G i, c₀H ⟨k, hk⟩)
    · exact hbase cG cH r hall hy hsh
    · have hex : ∃ i₀ : Fin p, cG i₀ ≠ (c₀G i₀, c₀H ⟨k, hk⟩) := by
        by_contra! h
        exact hall h
      obtain ⟨i₀, hi₀⟩ := hex
      let stepG : Fin p → V × W := fun i ↦
        if h : cG i = (c₀G i, c₀H ⟨k, hk⟩) then cG i
        else (boxProd_walk_to_target hG hH (cG i) (c₀G i, c₀H ⟨k, hk⟩)).resolve_left h |>.choose
      have hmoveG : IsLegalCopMove (G □ H) cG stepG := fun i ↦ by
        by_cases h : cG i = (c₀G i, c₀H ⟨k, hk⟩)
        · simp only [stepG, h, ↓reduceDIte, IsLegalMove.refl]
        · simp only [stepG, h, ↓reduceDIte]
          exact .inr
            ((boxProd_walk_to_target hG hH (cG i) (c₀G i, c₀H ⟨k, hk⟩)).resolve_left
              h).choose_spec.1
      have hle_i : ∀ i : Fin p,
          G.dist (stepG i).1 (c₀G i) + H.dist (stepG i).2 (c₀H ⟨k, hk⟩) ≤
            G.dist (cG i).1 (c₀G i) + H.dist (cG i).2 (c₀H ⟨k, hk⟩) := fun i ↦ by
        by_cases h : cG i = (c₀G i, c₀H ⟨k, hk⟩)
        · simp only [stepG, h, ↓reduceDIte, le_refl]
        · simp only [stepG, h, ↓reduceDIte]
          exact le_of_lt
            ((boxProd_walk_to_target hG hH (cG i) (c₀G i, c₀H ⟨k, hk⟩)).resolve_left
              h).choose_spec.2
      have hlt_i0 :
          G.dist (stepG i₀).1 (c₀G i₀) + H.dist (stepG i₀).2 (c₀H ⟨k, hk⟩) <
            G.dist (cG i₀).1 (c₀G i₀) + H.dist (cG i₀).2 (c₀H ⟨k, hk⟩) := by
        simp only [stepG, hi₀, ↓reduceDIte]
        exact ((boxProd_walk_to_target hG hH (cG i₀) (c₀G i₀, c₀H ⟨k, hk⟩)).resolve_left
          hi₀).choose_spec.2
      have hsum_lt :
          (∑ i : Fin p, (G.dist (stepG i).1 (c₀G i) + H.dist (stepG i).2 (c₀H ⟨k, hk⟩))) <
            (∑ i : Fin p, (G.dist (cG i).1 (c₀G i) + H.dist (cG i).2 (c₀H ⟨k, hk⟩))) :=
        Finset.sum_lt_sum (fun i _ ↦ hle_i i) ⟨i₀, Finset.mem_univ i₀, hlt_i0⟩
      let cH' : Fin q → V × W := fun j ↦ if j.val < k then (r.1, c₀H j) else cH j
      have hmoveH : IsLegalCopMove (G □ H) cH cH' := fun j ↦ by
        by_cases hj : j.val < k
        · simp only [cH', hj, ↓reduceIte]
          rw [← Prod.eta (cH j), hy j]
          exact boxProd_isLegalMove_left (c₀H j) (hsh j hj)
        · simp only [cH', hj, ↓reduceIte, IsLegalMove.refl]
      refine .step (combineCops stepG cH') (isLegalCopMove_combineCops hmoveG hmoveH)
        fun _ r' hrm' ↦ ?_
      have hrmG : IsLegalMove G r.1 r'.1 := by
        rcases hrm' with rfl | hadj'
        · exact IsLegalMove.refl G _
        · rw [boxProd_adj] at hadj'
          rcases hadj' with ⟨hadjG, _⟩ | ⟨_, hr1⟩
          · exact .inr hadjG
          · exact hr1 ▸ IsLegalMove.refl G _
      refine ih stepG cH' r' (by omega) (fun j ↦ ?_) (fun j hj ↦ ?_)
      · by_cases hj' : j.val < k
        · simp only [cH', hj', ↓reduceIte]
        · simp only [cH', hj', ↓reduceIte, hy j]
      · simpa only [cH', hj, ↓reduceIte] using hrmG

/-- **Tošić's Cartesian Product Theorem**: for finite connected simple graphs `G` and `H`,
`c(G □ H) ≤ c(G) + c(H)`. -/
theorem classicalCopNumber_boxProd_le [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) :
    classicalCopNumber (G □ H) ≤ classicalCopNumber G + classicalCopNumber H := by
  classical
  have : Nonempty V := hG.nonempty
  have : Nonempty W := hH.nonempty
  obtain ⟨c₀G, hc₀G⟩ := isClassicalCopWin_classicalCopNumber G
  obtain ⟨c₀H, hc₀H⟩ := isClassicalCopWin_classicalCopNumber H
  let p := classicalCopNumber G
  let q := classicalCopNumber H
  have hq : 1 ≤ q := one_le_classicalCopNumber H
  have hphase1 : ∀ (m k : ℕ), k ≤ q → q - k ≤ m →
      ∀ (cG : Fin p → V × W) (cH : Fin q → V × W) (r : V × W),
        (∀ j : Fin q, (cH j).2 = c₀H j) →
        (∀ j : Fin q, j.val < k → IsLegalMove G (cH j).1 r.1) →
        CopCapturesFrom (G □ H) (combineCops cG cH) r := by
    intro m
    induction m with
    | zero =>
      intro k hk hle cG cH r hy hsh
      obtain rfl : k = q := by omega
      rw [← Prod.eta r]
      exact boxProd_copCapturesFrom_walk_phase2 hG hH hc₀G
        (fun cG' cH' r'' hy'' hx'' _ ↦
          boxProd_phase2 hG hH hc₀G (hc₀H r''.2) cG' cH' r'' rfl hy'' hx'')
        _ cG cH r.1 le_rfl hy fun j ↦ hsh j j.isLt
    | succ m ih =>
      intro k hk hle cG cH r hy hsh
      rcases eq_or_lt_of_le hk with rfl | hlt
      · rw [← Prod.eta r]
        exact boxProd_copCapturesFrom_walk_phase2 hG hH hc₀G
          (fun cG' cH' r'' hy'' hx'' _ ↦
            boxProd_phase2 hG hH hc₀G (hc₀H r''.2) cG' cH' r'' rfl hy'' hx'')
          _ cG cH r.1 le_rfl hy fun j ↦ hsh j j.isLt
      · exact boxProd_phase1_step hG hH hc₀G c₀H k hlt
          (fun cG' cH' r' hy' hsh' ↦ ih (k + 1) hlt (by omega) cG' cH' r' hy' hsh')
          _ cG cH r le_rfl hy hsh
  refine classicalCopNumber_le_of_isClassicalCopWin ?_
  refine ⟨combineCops (fun i ↦ (c₀G i, c₀H ⟨0, hq⟩))
      (fun j ↦ (c₀G ⟨0, one_le_classicalCopNumber G⟩, c₀H j)),
    fun r₀ ↦ hphase1 q 0 (Nat.zero_le _) le_rfl _ _ r₀ (fun _ ↦ rfl)
      (fun _ h ↦ (Nat.not_lt_zero _ h).elim)⟩

private lemma bot_copCapturesFrom_iff {U : Type*} {k : ℕ} (c : Fin k → U) (r : U) :
    CopCapturesFrom (⊥ : SimpleGraph U) c r ↔ r ∈ Set.range c := by
  constructor
  · intro h
    induction h with
    | @step c r c' hmove _ ih =>
      rcases (funext fun i ↦ (hmove i).elim (fun h ↦ h) False.elim : c = c') with rfl
      by_cases hr : r ∈ Set.range c
      · exact hr
      · exact ih hr r (IsLegalMove.refl _ r)
  · exact CopCapturesFrom.of_mem_range

private lemma bot_classicalCopNumber {U : Type*} [Finite U] :
    classicalCopNumber (⊥ : SimpleGraph U) = Nat.card U := by
  classical
  refine le_antisymm (classicalCopNumber_le_natCard _) ?_
  obtain ⟨c₀, hc₀⟩ := isClassicalCopWin_classicalCopNumber (⊥ : SimpleGraph U)
  have hsurj : Function.Surjective c₀ := fun r ↦ (bot_copCapturesFrom_iff c₀ r).mp (hc₀ r)
  have hinj : Function.Injective (Function.surjInv hsurj) := Function.injective_surjInv hsurj
  have hle := @Fintype.card_le_of_injective _ _ (Fintype.ofFinite U) _ _ hinj
  rw [@Nat.card_eq_fintype_card U (Fintype.ofFinite U)]
  simpa only [Fintype.card_fin] using hle

/-- Counterexample showing that Tošić's Cartesian product bound fails when `G` and `H` are
disconnected: for the edgeless graph `⊥` on `Fin 3`, `c(⊥ □ ⊥) = 9 > 3 + 3 = c(⊥) + c(⊥)`. -/
theorem not_classicalCopNumber_boxProd_le_bot_three :
    ¬ classicalCopNumber ((⊥ : SimpleGraph (Fin 3)) □ (⊥ : SimpleGraph (Fin 3))) ≤
      classicalCopNumber (⊥ : SimpleGraph (Fin 3)) +
        classicalCopNumber (⊥ : SimpleGraph (Fin 3)) := by
  have hbox : ((⊥ : SimpleGraph (Fin 3)) □ (⊥ : SimpleGraph (Fin 3))) = ⊥ := by
    ext x y
    simp [boxProd_adj]
  rw [hbox, bot_classicalCopNumber, bot_classicalCopNumber (U := Fin 3)]
  simp

end GuardingAndBoxProd

end PaperLib.SimpleGraph
