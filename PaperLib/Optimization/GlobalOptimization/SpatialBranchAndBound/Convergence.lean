module

public import PaperLib.Optimization.GlobalOptimization.SpatialBranchAndBound.Hyperrectangle

/-!
# Spatial Branch-and-Bound Convergence and Adaptive Node Tolerances

Module `PaperLib.Optimization.GlobalOptimization.SpatialBranchAndBound.Convergence`.

Tree-theoretic soundness, finite termination under fixed and clipped adaptive node tolerances,
and asymptotic best-bound convergence for spatial branch-and-bound in `EuclideanSpace ℝ (Fin D)`:

1. **Clipped adaptive node tolerance**: `PaperLib.Optimization.adaptiveNodeTol` and exact
   cancellation `PaperLib.Optimization.sub_le_of_adaptiveNodeTol` showing that loose tolerances on
   suboptimal boxes cancel against the optimality gap `ubNode - ubStar`.
2. **König's lemma on finite paths**: `PaperLib.Optimization.konig_infinite_branch` for infinite
   prefix-closed subsets of `List ℕ` with finitely many roots and path-dependent branching bounds.
3. **Spatial branch-and-bound state and trace model**: `PaperLib.Optimization.SBBNode`,
   `PaperLib.Optimization.SBBState`, `PaperLib.Optimization.SBBState.IsTerminated`,
   `PaperLib.Optimization.SBBState.minActiveLB`, `PaperLib.Optimization.IsBoxCover`,
   `PaperLib.Optimization.IsExhaustiveSplit`,
   `PaperLib.Optimization.isExhaustiveSplit_longestEdgeBisect`,
   `PaperLib.Optimization.IsSBBInit`, and `PaperLib.Optimization.IsSBBStep`.
4. **Soundness, finite termination, and asymptotic best-bound convergence**:
   `PaperLib.Optimization.sbb_bestVal_antitone`,
   `PaperLib.Optimization.sbb_soundness_incumbent`,
   `PaperLib.Optimization.sbb_soundness_invariant`,
   `PaperLib.Optimization.sbb_active_lb_le`, `PaperLib.Optimization.sbb_minActiveLB_le`,
   `PaperLib.Optimization.sbb_soundness`, `PaperLib.Optimization.sbb_soundness_exact`,
   `PaperLib.Optimization.sbb_finite_termination`,
   `PaperLib.Optimization.sbb_finite_termination_fixed_tol`,
   `PaperLib.Optimization.sbb_finite_termination_adaptive_tol`,
   `PaperLib.Optimization.sbb_finite_termination_longestEdgeBisect`,
   `PaperLib.Optimization.sbb_best_bound_convergence`, and
   `PaperLib.Optimization.sbb_best_bound_convergence_dichotomy`.

## Main declarations

- `PaperLib.Optimization.adaptiveNodeTol`, `PaperLib.Optimization.adaptiveNodeTol_def`,
  `PaperLib.Optimization.le_adaptiveNodeTol`, `PaperLib.Optimization.adaptiveNodeTol_le_of_le`,
  `PaperLib.Optimization.adaptiveNodeTol_mem_Icc`,
  `PaperLib.Optimization.min_sub_le_of_adaptiveNodeTol`,
  `PaperLib.Optimization.sub_le_of_adaptiveNodeTol`.
- `PaperLib.Optimization.konig_infinite_branch`.
- `PaperLib.Optimization.SBBNode`, `PaperLib.Optimization.SBBState`,
  `PaperLib.Optimization.SBBState.IsTerminated`, `PaperLib.Optimization.SBBState.minActiveLB`,
  `PaperLib.Optimization.IsBoxCover`, `PaperLib.Optimization.IsExhaustiveSplit`,
  `PaperLib.Optimization.isExhaustiveSplit_longestEdgeBisect`, `PaperLib.Optimization.IsSBBInit`,
  `PaperLib.Optimization.IsSBBStep`.
- `PaperLib.Optimization.sbb_bestVal_antitone`, `PaperLib.Optimization.sbb_soundness_incumbent`,
  `PaperLib.Optimization.sbb_soundness_invariant`, `PaperLib.Optimization.sbb_active_lb_le`,
  `PaperLib.Optimization.sbb_minActiveLB_le`, `PaperLib.Optimization.sbb_soundness`,
  `PaperLib.Optimization.sbb_soundness_exact`.
- `PaperLib.Optimization.sbb_finite_termination`,
  `PaperLib.Optimization.sbb_finite_termination_fixed_tol`,
  `PaperLib.Optimization.sbb_finite_termination_adaptive_tol`,
  `PaperLib.Optimization.sbb_finite_termination_longestEdgeBisect`.
- `PaperLib.Optimization.sbb_best_bound_convergence`,
  `PaperLib.Optimization.sbb_best_bound_convergence_dichotomy`.

(A private two-dimensional spatial branch-and-bound execution witness on `[0, 1] × [0, 1]` is also
proved internally.)

## References

- R. Horst, P. M. Pardalos, and N. V. Thoai, *Introduction to Global Optimization*,
  Springer, 2000, doi:10.1007/978-1-4615-0015-5.
- M. Tawarmalani and N. V. Sahinidis, *Convexification and Global Optimization in Continuous and
  Mixed-Integer Nonlinear Programming*, Springer, 2002, doi:10.1007/978-1-4757-3532-1.
- H. S. Ryoo and N. V. Sahinidis, *A branch-and-reduce approach to global optimization*,
  J. Global Optim. **8** (1996), 107–138, doi:10.1007/BF00138689.
- E. M. B. Smith and C. C. Pantelides, *A symbolic reformulation/spatial branch-and-bound
  algorithm for the global optimisation of nonconvex MINLPs*, Comput. Chem. Eng. **23** (1999),
  457–478, doi:10.1016/S0098-1354(98)00286-5.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Optimization

/-! ### Clipped Adaptive Node Tolerance -/

section AdaptiveTolerance

/-- Clipped adaptive node solver tolerance `max εMin (min εMax (ubNode - ubStar))`, tightening to
`εMin` on near-optimal boxes while permitting looser tolerances up to `εMax` on suboptimal
boxes. -/
def adaptiveNodeTol (εMin εMax ubNode ubStar : ℝ) : ℝ :=
  max εMin (min εMax (ubNode - ubStar))

theorem adaptiveNodeTol_def (εMin εMax ubNode ubStar : ℝ) :
    adaptiveNodeTol εMin εMax ubNode ubStar = max εMin (min εMax (ubNode - ubStar)) := by rfl

/-- The clipped adaptive node tolerance is always at least `εMin`. -/
theorem le_adaptiveNodeTol (εMin εMax ubNode ubStar : ℝ) :
    εMin ≤ adaptiveNodeTol εMin εMax ubNode ubStar := le_max_left _ _

/-- When `εMin ≤ εMax`, the clipped adaptive node tolerance is at most `εMax`. -/
theorem adaptiveNodeTol_le_of_le {εMin εMax ubNode ubStar : ℝ} (h : εMin ≤ εMax) :
    adaptiveNodeTol εMin εMax ubNode ubStar ≤ εMax := max_le h (min_le_left _ _)

/-- When `εMin ≤ εMax`, the clipped adaptive node tolerance lies in `[εMin, εMax]`. -/
theorem adaptiveNodeTol_mem_Icc {εMin εMax ubNode ubStar : ℝ} (h : εMin ≤ εMax) :
    adaptiveNodeTol εMin εMax ubNode ubStar ∈ Set.Icc εMin εMax :=
  ⟨le_adaptiveNodeTol _ _ _ _, adaptiveNodeTol_le_of_le h⟩

/-- Cancellation inequality for clipped adaptive node tolerances: for `0 ≤ εMin`, if
`lbExact - adaptiveNodeTol εMin εMax ubNode ubStar ≤ lbNode`, then
`min ubNode ubStar - lbNode ≤ (ubNode - lbExact) + εMin`. -/
theorem min_sub_le_of_adaptiveNodeTol {εMin εMax ubNode ubStar lbExact lbNode : ℝ}
    (hεMin : 0 ≤ εMin) (hlb : lbExact - adaptiveNodeTol εMin εMax ubNode ubStar ≤ lbNode) :
    min ubNode ubStar - lbNode ≤ (ubNode - lbExact) + εMin := by
  have htol : adaptiveNodeTol εMin εMax ubNode ubStar ≤ max εMin (ubNode - ubStar) := by
    rw [adaptiveNodeTol_def]
    exact max_le_max_left εMin (min_le_right εMax (ubNode - ubStar))
  rcases le_total εMin (ubNode - ubStar) with h | h
  · rw [max_eq_right h] at htol; linarith [min_le_right ubNode ubStar]
  · rw [max_eq_left h] at htol; linarith [min_le_left ubNode ubStar]

/-- Exact cancellation lemma for clipped adaptive node tolerances: if `0 ≤ εMin`,
`ubStar ≤ ubNode`, and `lbExact - adaptiveNodeTol εMin εMax ubNode ubStar ≤ lbNode`, then
`ubStar - lbNode ≤ (ubNode - lbExact) + εMin`, independently of `εMax`. -/
theorem sub_le_of_adaptiveNodeTol {εMin εMax ubNode ubStar lbExact lbNode : ℝ}
    (hεMin : 0 ≤ εMin) (hub : ubStar ≤ ubNode)
    (hlb : lbExact - adaptiveNodeTol εMin εMax ubNode ubStar ≤ lbNode) :
    ubStar - lbNode ≤ (ubNode - lbExact) + εMin := by
  simpa only [min_eq_right hub] using min_sub_le_of_adaptiveNodeTol hεMin hlb

end AdaptiveTolerance

/-! ### König's Lemma on Finite Paths -/

section KonigLemma

private lemma prefix_append_singleton_iff {α : Type*} {p q : List α} {i : α} :
    p <+: q ++ [i] ↔ p = q ++ [i] ∨ p <+: q := by
  constructor
  · rintro ⟨t, ht⟩
    induction t using List.reverseRecOn with
    | nil => left; simpa using ht
    | append_singleton t' a _ =>
      right; have ht' : (p ++ t') ++ [a] = q ++ [i] := by simpa [List.append_assoc] using ht
      exact ⟨t', List.append_inj_left' ht' rfl⟩
  · rintro (rfl | h)
    · exact List.prefix_refl _
    · exact h.trans (List.prefix_append q [i])

private lemma eq_of_prefix_of_length_eq {α : Type*} {p q : List α}
    (h : p <+: q) (hlen : p.length = q.length) : p = q := by
  obtain ⟨t, rfl⟩ := h; have ht : t = [] := by simpa using hlen
  simp [ht]

private lemma mem_of_prefix_nonempty {E : Set (List ℕ)}
    (hPrefix : ∀ p i, (p ++ [i]) ∈ E → p ≠ [] → p ∈ E)
    {u v : List ℕ} (huv : (u ++ v) ∈ E) (hu : u ≠ []) : u ∈ E := by
  induction v using List.reverseRecOn with
  | nil => simpa using huv
  | append_singleton v' j ih =>
    rw [← List.append_assoc] at huv
    exact ih (hPrefix (u ++ v') j huv (List.append_ne_nil_of_left_ne_nil hu _))

/-- König's lemma for infinite prefix-closed sets of nonempty finite paths in `List ℕ` with
finitely many roots and path-dependent branching bounds: there exists an infinite ray
`ray : ℕ → List ℕ` starting at a singleton `[r]`, extending by one index at each step, and
remaining inside `E`. -/
theorem konig_infinite_branch {E : Set (List ℕ)} {deg : List ℕ → ℕ}
    (hInf : E.Infinite) (hNonempty : ∀ p ∈ E, p ≠ [])
    (hRoot : ∃ R : ℕ, ∀ i p, (i :: p) ∈ E → i < R)
    (hPrefix : ∀ p i, (p ++ [i]) ∈ E → p ≠ [] → p ∈ E)
    (hDeg : ∀ p i, (p ++ [i]) ∈ E → i < deg p) :
    ∃ ray : ℕ → List ℕ,
      (∃ r, ray 0 = [r]) ∧ (∀ m, ∃ i, ray (m + 1) = ray m ++ [i]) ∧ (∀ m, ray m ∈ E) := by
  classical
  let ext (p : List ℕ) : Set (List ℕ) := {q ∈ E | p <+: q}
  have hRootEx : ∃ r : ℕ, (ext [r]).Infinite := by
    obtain ⟨R, hR⟩ := hRoot; by_contra hAll; push Not at hAll
    have hSub : E ⊆ ⋃ r ∈ (Finset.range R : Set ℕ), ext [r] := fun q hq ↦ by
      cases q with
      | nil => exact (hNonempty [] hq rfl).elim
      | cons r t => exact Set.mem_biUnion (Finset.mem_range.mpr (hR r t hq)) ⟨hq, ⟨t, rfl⟩⟩
    exact hInf (((Finset.finite_toSet (Finset.range R)).biUnion fun r _ ↦ hAll r).subset hSub)
  have hChildEx : ∀ p : List ℕ, (ext p).Infinite → ∃ i : ℕ, (ext (p ++ [i])).Infinite := by
    intro p hpInf; by_contra hAll; push Not at hAll
    have hSub : ext p ⊆ {p} ∪ ⋃ i ∈ (Finset.range (deg p) : Set ℕ), ext (p ++ [i]) := by
      rintro q ⟨hqE, t, rfl⟩
      cases t with
      | nil => left; simp
      | cons i t' =>
        right
        have hpi : (p ++ [i]) ∈ E := mem_of_prefix_nonempty hPrefix
          (by simpa [List.append_assoc] using hqE)
          (List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil i []))
        exact Set.mem_biUnion (Finset.mem_range.mpr (hDeg p i hpi))
          ⟨hqE, ⟨t', by simp [List.append_assoc]⟩⟩
    exact hpInf (((Set.finite_singleton p).union
      ((Finset.finite_toSet (Finset.range (deg p))).biUnion fun i _ ↦ hAll i)).subset hSub)
  let r₀ : ℕ := hRootEx.choose
  let build : ℕ → {p : List ℕ // p ≠ [] ∧ (ext p).Infinite} :=
    Nat.rec ⟨[r₀], List.cons_ne_nil r₀ [], hRootEx.choose_spec⟩ fun _ prev ↦
      ⟨prev.1 ++ [(hChildEx prev.1 prev.2.2).choose],
        List.append_ne_nil_of_right_ne_nil prev.1 (List.cons_ne_nil _ []),
        (hChildEx prev.1 prev.2.2).choose_spec⟩
  refine ⟨fun m ↦ (build m).1, ⟨r₀, rfl⟩,
    fun m ↦ ⟨(hChildEx (build m).1 (build m).2.2).choose, rfl⟩, fun m ↦ ?_⟩
  obtain ⟨q, hqE, t, rfl⟩ := (build m).2.2.nonempty
  exact mem_of_prefix_nonempty hPrefix hqE (build m).2.1

end KonigLemma

/-! ### Spatial Branch-and-Bound Nodes, States, Covers, and Execution Traces -/

section SBBDefinitions

/-- A node in a spatial branch-and-bound tree, carrying its path from the root, axis-aligned
hyperrectangle, objective lower bound, and a feasible incumbent point inside the box. -/
@[ext]
structure SBBNode (D : ℕ) where
  /-- Nonempty sequence of child indices identifying the node in the branching tree. -/
  path : List ℕ
  /-- Axis-aligned hyperrectangle associated with the node. -/
  box : Hyperrectangle D
  /-- Lower bound on the objective function over `box.toSet`. -/
  lb : ℝ
  /-- Feasible incumbent point evaluated inside `box.toSet`. -/
  incumbent : EuclideanSpace ℝ (Fin D)
  /-- Feasibility certificate `incumbent ∈ box.toSet`. -/
  incumbent_mem : incumbent ∈ box.toSet

/-- State of a spatial branch-and-bound execution, storing the active frontier of nodes together
with the current best feasible point and its objective value. -/
@[ext]
structure SBBState (D : ℕ) where
  /-- Currently active (unfathomed) branch-and-bound nodes. -/
  active : List (SBBNode D)
  /-- Current best feasible point found so far. -/
  bestPoint : EuclideanSpace ℝ (Fin D)
  /-- Objective value of the current incumbent. -/
  bestVal : ℝ

namespace SBBState

variable {D : ℕ}

/-- Termination predicate at optimality tolerance `ε`: either the active frontier is empty, or
every active node has lower bound at least `s.bestVal - ε`. -/
def IsTerminated (s : SBBState D) (ε : ℝ) : Prop :=
  s.active = [] ∨ ∀ n ∈ s.active, s.bestVal - ε ≤ n.lb

theorem isTerminated_def (s : SBBState D) (ε : ℝ) :
    s.IsTerminated ε ↔ s.active = [] ∨ ∀ n ∈ s.active, s.bestVal - ε ≤ n.lb := Iff.rfl

@[grind =]
theorem isTerminated_iff (s : SBBState D) (ε : ℝ) :
    s.IsTerminated ε ↔ s.active = [] ∨ ∀ n ∈ s.active, s.bestVal - ε ≤ n.lb := Iff.rfl

/-- Equivalent universal characterization of termination (vacuously satisfied when
`s.active = []`). -/
theorem isTerminated_iff_forall (s : SBBState D) (ε : ℝ) :
    s.IsTerminated ε ↔ ∀ n ∈ s.active, s.bestVal - ε ≤ n.lb :=
  ⟨fun h n hn ↦ h.elim (fun ha ↦ by simp [ha] at hn) (fun hf ↦ hf n hn), Or.inr⟩

/-- Minimum lower bound across a nonempty active frontier `s.active ≠ []`. -/
noncomputable def minActiveLB (s : SBBState D) (hne : s.active ≠ []) : ℝ :=
  (Finset.univ : Finset (Fin s.active.length)).inf'
    ⟨⟨0, List.length_pos_of_ne_nil hne⟩, Finset.mem_univ _⟩ (fun i ↦ s.active[i].lb)

theorem minActiveLB_def (s : SBBState D) (hne : s.active ≠ []) :
    s.minActiveLB hne = (Finset.univ : Finset (Fin s.active.length)).inf'
      ⟨⟨0, List.length_pos_of_ne_nil hne⟩, Finset.mem_univ _⟩ (fun i ↦ s.active[i].lb) := by rfl

/-- Universal lower-bound characterization of `s.minActiveLB hne`. -/
theorem le_minActiveLB_iff (s : SBBState D) (hne : s.active ≠ []) (c : ℝ) :
    c ≤ s.minActiveLB hne ↔ ∀ n ∈ s.active, c ≤ n.lb := by
  rw [minActiveLB_def]
  refine ⟨fun h n hn ↦ ?_,
    fun h ↦ Finset.le_inf' _ _ fun i _ ↦ h s.active[i] (List.getElem_mem ..)⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hn
  exact h.trans
    (Finset.inf'_le (fun j : Fin s.active.length ↦ s.active[j].lb) (Finset.mem_univ ⟨i, hi⟩))

/-- Every active node has lower bound at least `s.minActiveLB hne`. -/
theorem minActiveLB_le (s : SBBState D) (hne : s.active ≠ []) {n : SBBNode D}
    (hn : n ∈ s.active) :
    s.minActiveLB hne ≤ n.lb :=
  (s.le_minActiveLB_iff hne (s.minActiveLB hne)).mp le_rfl n hn

/-- Attainment of `s.minActiveLB hne` by an active node in `s.active`. -/
theorem exists_eq_minActiveLB (s : SBBState D) (hne : s.active ≠ []) :
    ∃ n ∈ s.active, n.lb = s.minActiveLB hne := by
  rw [minActiveLB_def]
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf'
    (s := (Finset.univ : Finset (Fin s.active.length)))
    ⟨⟨0, List.length_pos_of_ne_nil hne⟩, Finset.mem_univ _⟩ (fun i ↦ s.active[i].lb)
  exact ⟨s.active[i], List.getElem_mem .., hi.symm⟩

end SBBState

variable {D : ℕ}

/-- A finite list of hyperrectangles `boxes` covers `root` if every box in `boxes` is contained in
`root.toSet` and `root.toSet` is contained in their union. -/
def IsBoxCover (root : Hyperrectangle D) (boxes : List (Hyperrectangle D)) : Prop :=
  (∀ B ∈ boxes, B.toSet ⊆ root.toSet) ∧ root.toSet ⊆ ⋃ B ∈ boxes, B.toSet

theorem isBoxCover_def (root : Hyperrectangle D) (boxes : List (Hyperrectangle D)) :
    IsBoxCover root boxes ↔
      (∀ B ∈ boxes, B.toSet ⊆ root.toSet) ∧ root.toSet ⊆ ⋃ B ∈ boxes, B.toSet := Iff.rfl

@[grind =]
theorem isBoxCover_iff (root : Hyperrectangle D) (boxes : List (Hyperrectangle D)) :
    IsBoxCover root boxes ↔
      (∀ B ∈ boxes, B.toSet ⊆ root.toSet) ∧ root.toSet ⊆ ⋃ B ∈ boxes, B.toSet := Iff.rfl

/-- A box splitting operator `split` is exhaustive if every split covers its parent box and along
every infinite sequence of successively split child boxes, the Euclidean diameter converges to
`0`. -/
def IsExhaustiveSplit (split : Hyperrectangle D → List (Hyperrectangle D)) : Prop :=
  (∀ B, IsBoxCover B (split B)) ∧
    ∀ seq : ℕ → Hyperrectangle D, (∀ k, seq (k + 1) ∈ split (seq k)) →
      Filter.Tendsto (fun k ↦ Metric.diam (seq k).toSet) Filter.atTop (nhds 0)

theorem isExhaustiveSplit_def (split : Hyperrectangle D → List (Hyperrectangle D)) :
    IsExhaustiveSplit split ↔
      (∀ B, IsBoxCover B (split B)) ∧
        ∀ seq : ℕ → Hyperrectangle D, (∀ k, seq (k + 1) ∈ split (seq k)) →
          Filter.Tendsto (fun k ↦ Metric.diam (seq k).toSet) Filter.atTop (nhds 0) := Iff.rfl

@[grind =]
theorem isExhaustiveSplit_iff (split : Hyperrectangle D → List (Hyperrectangle D)) :
    IsExhaustiveSplit split ↔
      (∀ B, IsBoxCover B (split B)) ∧
        ∀ seq : ℕ → Hyperrectangle D, (∀ k, seq (k + 1) ∈ split (seq k)) →
          Filter.Tendsto (fun k ↦ Metric.diam (seq k).toSet) Filter.atTop (nhds 0) := Iff.rfl

/-- Longest-edge bisection in positive dimension `0 < D` defines an exhaustive splitting rule. -/
theorem isExhaustiveSplit_longestEdgeBisect (hD : 0 < D) :
    IsExhaustiveSplit (fun B : Hyperrectangle D ↦
      [(B.longestEdgeBisect hD).1, (B.longestEdgeBisect hD).2]) := by
  rw [isExhaustiveSplit_def]
  refine ⟨fun B ↦ ⟨fun C hC ↦ ?_, fun x hx ↦ ?_⟩,
    fun seq hseq ↦ tendsto_diam_longestEdgeBisect hD fun k ↦ List.mem_pair.mp (hseq k)⟩
  · rcases List.mem_pair.mp hC with rfl | rfl
    · exact B.longestEdgeBisect_fst_subset hD
    · exact B.longestEdgeBisect_snd_subset hD
  · rw [← B.longestEdgeBisect_union_eq hD] at hx
    rcases hx with h1 | h2
    · exact Set.mem_iUnion₂.mpr ⟨_, List.mem_cons_self .., h1⟩
    · exact Set.mem_iUnion₂.mpr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h2⟩

/-- Initialization predicate for a spatial branch-and-bound execution on `root` at tolerance `ε`:
the initial nodes cover `root`, carry singleton paths `[0], [1], ...`, establish a feasible global
incumbent bounded above by every initial node's incumbent, and retain every unfathomed initial
node in the active frontier. -/
def IsSBBInit (f : EuclideanSpace ℝ (Fin D) → ℝ) (root : Hyperrectangle D) (ε : ℝ)
    (initNodes : List (SBBNode D)) (s₀ : SBBState D) : Prop :=
  IsBoxCover root (initNodes.map (·.box)) ∧
  initNodes.map (·.path) = (List.range initNodes.length).map (fun i ↦ [i]) ∧
  s₀.bestPoint ∈ root.toSet ∧ s₀.bestVal = f s₀.bestPoint ∧
  (∀ n ∈ initNodes, s₀.bestVal ≤ f n.incumbent) ∧
  (∀ m ∈ s₀.active, m ∈ initNodes) ∧
  (∀ m ∈ initNodes, m ∈ s₀.active ∨ s₀.bestVal - ε ≤ m.lb)

theorem isSBBInit_def (f : EuclideanSpace ℝ (Fin D) → ℝ) (root : Hyperrectangle D) (ε : ℝ)
    (initNodes : List (SBBNode D)) (s₀ : SBBState D) :
    IsSBBInit f root ε initNodes s₀ ↔
      IsBoxCover root (initNodes.map (·.box)) ∧
      initNodes.map (·.path) = (List.range initNodes.length).map (fun i ↦ [i]) ∧
      s₀.bestPoint ∈ root.toSet ∧ s₀.bestVal = f s₀.bestPoint ∧
      (∀ n ∈ initNodes, s₀.bestVal ≤ f n.incumbent) ∧
      (∀ m ∈ s₀.active, m ∈ initNodes) ∧
      (∀ m ∈ initNodes, m ∈ s₀.active ∨ s₀.bestVal - ε ≤ m.lb) := Iff.rfl

@[grind =]
theorem isSBBInit_iff (f : EuclideanSpace ℝ (Fin D) → ℝ) (root : Hyperrectangle D) (ε : ℝ)
    (initNodes : List (SBBNode D)) (s₀ : SBBState D) :
    IsSBBInit f root ε initNodes s₀ ↔
      IsBoxCover root (initNodes.map (·.box)) ∧
      initNodes.map (·.path) = (List.range initNodes.length).map (fun i ↦ [i]) ∧
      s₀.bestPoint ∈ root.toSet ∧ s₀.bestVal = f s₀.bestPoint ∧
      (∀ n ∈ initNodes, s₀.bestVal ≤ f n.incumbent) ∧
      (∀ m ∈ s₀.active, m ∈ initNodes) ∧
      (∀ m ∈ initNodes, m ∈ s₀.active ∨ s₀.bestVal - ε ≤ m.lb) := Iff.rfl

/-- Single-iteration transition predicate for spatial branch-and-bound. If `s₁.IsTerminated ε`, the
state remains stationary with no expansion; otherwise an active unfathomed node `node` is expanded
via `split node.box`, child paths extend `node.path` by `0, 1, ...`, the feasible incumbent
weakly improves over both `s₁.bestVal` and every child's incumbent, `node` is removed from the
frontier, and every remaining active or newly created node either stays active or is fathomed at
the updated threshold `s₂.bestVal - ε`. -/
def IsSBBStep (f : EuclideanSpace ℝ (Fin D) → ℝ) (root : Hyperrectangle D)
    (split : Hyperrectangle D → List (Hyperrectangle D)) (ε : ℝ)
    (s₁ s₂ : SBBState D) (expanded : Option (SBBNode D)) (created : List (SBBNode D)) : Prop :=
  (s₁.IsTerminated ε → s₂ = s₁ ∧ expanded = none ∧ created = []) ∧
  (¬ s₁.IsTerminated ε →
    ∃ node ∈ s₁.active,
      node.lb < s₁.bestVal - ε ∧ expanded = some node ∧
      created.map (·.box) = split node.box ∧
      created.map (·.path) =
        (List.range (split node.box).length).map (fun i ↦ node.path ++ [i]) ∧
      s₂.bestPoint ∈ root.toSet ∧ s₂.bestVal = f s₂.bestPoint ∧ s₂.bestVal ≤ s₁.bestVal ∧
      (∀ c ∈ created, s₂.bestVal ≤ f c.incumbent) ∧
      (∀ m ∈ s₂.active, (m ∈ s₁.active ∧ m ≠ node) ∨ m ∈ created) ∧
      (∀ m ∈ s₁.active, m ≠ node → m ∈ s₂.active ∨ s₂.bestVal - ε ≤ m.lb) ∧
      (∀ c ∈ created, c ∈ s₂.active ∨ s₂.bestVal - ε ≤ c.lb))

theorem isSBBStep_def (f : EuclideanSpace ℝ (Fin D) → ℝ) (root : Hyperrectangle D)
    (split : Hyperrectangle D → List (Hyperrectangle D)) (ε : ℝ)
    (s₁ s₂ : SBBState D) (expanded : Option (SBBNode D)) (created : List (SBBNode D)) :
    IsSBBStep f root split ε s₁ s₂ expanded created ↔
      (s₁.IsTerminated ε → s₂ = s₁ ∧ expanded = none ∧ created = []) ∧
      (¬ s₁.IsTerminated ε →
        ∃ node ∈ s₁.active,
          node.lb < s₁.bestVal - ε ∧ expanded = some node ∧
          created.map (·.box) = split node.box ∧
          created.map (·.path) =
            (List.range (split node.box).length).map (fun i ↦ node.path ++ [i]) ∧
          s₂.bestPoint ∈ root.toSet ∧ s₂.bestVal = f s₂.bestPoint ∧ s₂.bestVal ≤ s₁.bestVal ∧
          (∀ c ∈ created, s₂.bestVal ≤ f c.incumbent) ∧
          (∀ m ∈ s₂.active, (m ∈ s₁.active ∧ m ≠ node) ∨ m ∈ created) ∧
          (∀ m ∈ s₁.active, m ≠ node → m ∈ s₂.active ∨ s₂.bestVal - ε ≤ m.lb) ∧
          (∀ c ∈ created, c ∈ s₂.active ∨ s₂.bestVal - ε ≤ c.lb)) := Iff.rfl

@[grind =]
theorem isSBBStep_iff (f : EuclideanSpace ℝ (Fin D) → ℝ) (root : Hyperrectangle D)
    (split : Hyperrectangle D → List (Hyperrectangle D)) (ε : ℝ)
    (s₁ s₂ : SBBState D) (expanded : Option (SBBNode D)) (created : List (SBBNode D)) :
    IsSBBStep f root split ε s₁ s₂ expanded created ↔
      (s₁.IsTerminated ε → s₂ = s₁ ∧ expanded = none ∧ created = []) ∧
      (¬ s₁.IsTerminated ε →
        ∃ node ∈ s₁.active,
          node.lb < s₁.bestVal - ε ∧ expanded = some node ∧
          created.map (·.box) = split node.box ∧
          created.map (·.path) =
            (List.range (split node.box).length).map (fun i ↦ node.path ++ [i]) ∧
          s₂.bestPoint ∈ root.toSet ∧ s₂.bestVal = f s₂.bestPoint ∧ s₂.bestVal ≤ s₁.bestVal ∧
          (∀ c ∈ created, s₂.bestVal ≤ f c.incumbent) ∧
          (∀ m ∈ s₂.active, (m ∈ s₁.active ∧ m ≠ node) ∨ m ∈ created) ∧
          (∀ m ∈ s₁.active, m ≠ node → m ∈ s₂.active ∨ s₂.bestVal - ε ≤ m.lb) ∧
          (∀ c ∈ created, c ∈ s₂.active ∨ s₂.bestVal - ε ≤ c.lb)) := Iff.rfl

end SBBDefinitions

/-! ### Structural Execution Invariants -/

section SBBRunStructure

variable {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ} {root : Hyperrectangle D}
  {split : Hyperrectangle D → List (Hyperrectangle D)} {ε : ℝ}
  {initNodes : List (SBBNode D)} {state : ℕ → SBBState D}
  {expanded : ℕ → Option (SBBNode D)} {created : ℕ → List (SBBNode D)}

private lemma eq_of_map_nodup {α β : Type*} {g : α → β} {l : List α} (hnd : (l.map g).Nodup)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (heq : g a = g b) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have hmap : (l.map g)[i]'(by simpa using hi) = (l.map g)[j]'(by simpa using hj) := by
    simpa using heq
  have hij : i = j := (List.Nodup.getElem_inj_iff hnd).mp hmap
  subst hij; rfl

private lemma bestVal_antitone
    (hStep : ∀ k, IsSBBStep f root split ε (state k) (state (k + 1)) (expanded k) (created k))
    {m n : ℕ} (hmn : m ≤ n) : (state n).bestVal ≤ (state m).bestVal := by
  induction hmn with
  | refl => exact le_rfl
  | @step n _ ih =>
    refine le_trans ?_ ih
    by_cases hT : (state n).IsTerminated ε
    · rw [((hStep n).1 hT).1]
    · obtain ⟨_, _, _, _, _, _, _, _, hle, _⟩ := (hStep n).2 hT; exact hle

private lemma created_bestVal_le_incumbent
    (hStep : ∀ k, IsSBBStep f root split ε (state k) (state (k + 1)) (expanded k) (created k))
    {k : ℕ} {n : SBBNode D} (hnc : n ∈ created k) : (state (k + 1)).bestVal ≤ f n.incumbent := by
  by_cases hT : (state k).IsTerminated ε
  · rw [((hStep k).1 hT).2.2] at hnc; simp at hnc
  · obtain ⟨_, _, _, _, _, _, _, _, _, hBestC, _⟩ := (hStep k).2 hT; exact hBestC n hnc

private lemma expanded_mem_active
    (hStep : ∀ k, IsSBBStep f root split ε (state k) (state (k + 1)) (expanded k) (created k))
    {k : ℕ} {n : SBBNode D} (hexp : expanded k = some n) :
    n ∈ (state k).active ∧ n.lb < (state k).bestVal - ε := by
  by_cases hT : (state k).IsTerminated ε
  · rw [((hStep k).1 hT).2.1] at hexp; cases hexp
  · obtain ⟨node, hnode, hlt, hsome, _⟩ := (hStep k).2 hT
    rw [hsome] at hexp; cases hexp; exact ⟨hnode, hlt⟩

private lemma bestPoint_and_bestVal_invariant
    (hInit : IsSBBInit f root ε initNodes (state 0))
    (hStep : ∀ k, IsSBBStep f root split ε (state k) (state (k + 1)) (expanded k) (created k))
    (k : ℕ) : (state k).bestPoint ∈ root.toSet ∧ (state k).bestVal = f (state k).bestPoint := by
  induction k with
  | zero => exact ⟨hInit.2.2.1, hInit.2.2.2.1⟩
  | succ k ih =>
    by_cases hT : (state k).IsTerminated ε
    · rw [((hStep k).1 hT).1]; exact ih
    · obtain ⟨_, _, _, _, _, _, hbp, hbv, _⟩ := (hStep k).2 hT; exact ⟨hbp, hbv⟩

private lemma active_lb_valid {δPrimal : ℝ}
    (hInit : IsSBBInit f root ε initNodes (state 0))
    (hStep : ∀ k, IsSBBStep f root split ε (state k) (state (k + 1)) (expanded k) (created k))
    (hInitLB : ∀ n ∈ initNodes, ∀ x ∈ n.box.toSet, n.lb ≤ f x + δPrimal)
    (hCreatedLB : ∀ k, ∀ n ∈ created k, ∀ x ∈ n.box.toSet, n.lb ≤ f x + δPrimal) (k : ℕ) :
    ∀ n ∈ (state k).active, ∀ x ∈ n.box.toSet, n.lb ≤ f x + δPrimal := by
  induction k with
  | zero => exact fun n hn ↦ hInitLB n (hInit.2.2.2.2.2.1 n hn)
  | succ k ih =>
    intro n hn
    by_cases hT : (state k).IsTerminated ε
    · rw [((hStep k).1 hT).1] at hn; exact ih n hn
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, hAct, _⟩ := (hStep k).2 hT
      exact (hAct n hn).elim (fun h ↦ ih n h.1) (hCreatedLB k n)

private lemma active_box_subset_root
    (hInit : IsSBBInit f root ε initNodes (state 0))
    (hStep : ∀ k, IsSBBStep f root split ε (state k) (state (k + 1)) (expanded k) (created k))
    (hCover : ∀ B, IsBoxCover B (split B)) (k : ℕ) :
    ∀ n ∈ (state k).active, n.box.toSet ⊆ root.toSet := by
  induction k with
  | zero => exact fun n hn ↦ hInit.1.1 n.box (List.mem_map.mpr ⟨n, hInit.2.2.2.2.2.1 n hn, rfl⟩)
  | succ k ih =>
    intro n hn
    by_cases hT : (state k).IsTerminated ε
    · rw [((hStep k).1 hT).1] at hn; exact ih n hn
    · obtain ⟨node, hnode, _, _, hbox, _, _, _, _, _, hAct, _⟩ := (hStep k).2 hT
      exact (hAct n hn).elim (fun h ↦ ih n h.1) fun hnc ↦
        ((hCover node.box).1 n.box (hbox ▸ List.mem_map.mpr ⟨n, hnc, rfl⟩)).trans (ih node hnode)

private lemma created_box_subset_root
    (hInit : IsSBBInit f root ε initNodes (state 0))
    (hStep : ∀ k, IsSBBStep f root split ε (state k) (state (k + 1)) (expanded k) (created k))
    (hCover : ∀ B, IsBoxCover B (split B)) {k : ℕ} {n : SBBNode D} (hn : n ∈ created k) :
    n.box.toSet ⊆ root.toSet := by
  by_cases hT : (state k).IsTerminated ε
  · rw [((hStep k).1 hT).2.2] at hn; simp at hn
  · obtain ⟨node, hnode, _, _, hbox, _, _⟩ := (hStep k).2 hT
    exact ((hCover node.box).1 n.box (hbox ▸ List.mem_map.mpr ⟨n, hn, rfl⟩)).trans
      (active_box_subset_root hInit hStep hCover k node hnode)

private lemma active_origin
    (hInit : IsSBBInit f root ε initNodes (state 0))
    (hStep : ∀ k, IsSBBStep f root split ε (state k) (state (k + 1)) (expanded k) (created k))
    (k : ℕ) :
    ∀ n ∈ (state k).active,
      n ∈ initNodes ∨ ∃ j < k, ∃ parent, expanded j = some parent ∧ n ∈ created j := by
  induction k with
  | zero => exact fun n hn ↦ Or.inl (hInit.2.2.2.2.2.1 n hn)
  | succ k ih =>
    intro n hn
    by_cases hT : (state k).IsTerminated ε
    · rw [((hStep k).1 hT).1] at hn
      exact (ih n hn).imp_right fun ⟨j, hjk, p, hp, hnc⟩ ↦ ⟨j, Nat.lt_succ_of_lt hjk, p, hp, hnc⟩
    · obtain ⟨node, _, _, hexp, _, _, _, _, _, _, hAct, _⟩ := (hStep k).2 hT
      exact (hAct n hn).elim
        (fun h ↦ (ih n h.1).imp_right fun ⟨j, hjk, p, hp, h'⟩ ↦
          ⟨j, Nat.lt_succ_of_lt hjk, p, hp, h'⟩)
        fun hnc ↦ Or.inr ⟨k, Nat.lt_succ_self k, node, hexp, hnc⟩

private lemma active_head_lt
    (hInit : IsSBBInit f root ε initNodes (state 0))
    (hStep : ∀ k, IsSBBStep f root split ε (state k) (state (k + 1)) (expanded k) (created k))
    (k : ℕ) :
    ∀ n ∈ (state k).active, ∃ i t, n.path = i :: t ∧ i < initNodes.length := by
  induction k with
  | zero =>
    intro n hn
    obtain ⟨i, hi, hpi⟩ := List.mem_map.mp
      (hInit.2.1 ▸ List.mem_map.mpr ⟨n, hInit.2.2.2.2.2.1 n hn, rfl⟩)
    exact ⟨i, [], hpi.symm, List.mem_range.mp hi⟩
  | succ k ih =>
    intro n hn
    by_cases hT : (state k).IsTerminated ε
    · rw [((hStep k).1 hT).1] at hn; exact ih n hn
    · obtain ⟨node, hnode, _, _, _, hpath, _, _, _, _, hAct, _⟩ := (hStep k).2 hT
      rcases hAct n hn with ⟨hn', -⟩ | hnc
      · exact ih n hn'
      · obtain ⟨j, -, hpj⟩ := List.mem_map.mp (hpath ▸ List.mem_map.mpr ⟨n, hnc, rfl⟩)
        obtain ⟨i, t, hni, hi⟩ := ih node hnode
        exact ⟨i, t ++ [j], by rw [← hpj, hni]; rfl, hi⟩

private lemma tree_prefix_invariants
    (hInit : IsSBBInit f root ε initNodes (state 0))
    (hStep : ∀ k, IsSBBStep f root split ε (state k) (state (k + 1)) (expanded k) (created k))
    (k : ℕ) :
    (∀ n ∈ (state k).active, ∀ p, p ≠ [] → p <+: n.path → p ≠ n.path →
      ∃ j < k, ∃ e, expanded j = some e ∧ e.path = p) ∧
    (∀ n ∈ (state k).active, ∀ j < k, ∀ e, expanded j = some e → ¬ (n.path <+: e.path)) ∧
    (∀ m₁ ∈ (state k).active, ∀ m₂ ∈ (state k).active, m₁.path <+: m₂.path → m₁ = m₂) := by
  induction k with
  | zero =>
    have hnd : (initNodes.map (·.path)).Nodup := by
      rw [hInit.2.1]; exact List.nodup_range.map fun _ _ h ↦ by simpa using h
    refine ⟨fun n hn p hpne hpref hne ↦ ?_, fun _ _ j hj ↦ (Nat.not_lt_zero j hj).elim,
      fun m₁ hm₁ m₂ hm₂ hpref ↦ ?_⟩
    · obtain ⟨i, -, hpi⟩ := List.mem_map.mp
        (hInit.2.1 ▸ List.mem_map.mpr ⟨n, hInit.2.2.2.2.2.1 n hn, rfl⟩)
      rw [← hpi] at hpref hne; obtain ⟨t, ht⟩ := hpref
      cases p with
      | nil => exact (hpne rfl).elim
      | cons a p' =>
        cases p' with
        | nil => cases t with | nil => exact (hne (by simpa using ht)).elim | cons _ _ => simp at ht
        | cons _ _ => simp at ht
    · have hm₁' := hInit.2.2.2.2.2.1 m₁ hm₁; have hm₂' := hInit.2.2.2.2.2.1 m₂ hm₂
      obtain ⟨i₁, -, hi₁⟩ := List.mem_map.mp (hInit.2.1 ▸ List.mem_map.mpr ⟨m₁, hm₁', rfl⟩)
      obtain ⟨i₂, -, hi₂⟩ := List.mem_map.mp (hInit.2.1 ▸ List.mem_map.mpr ⟨m₂, hm₂', rfl⟩)
      exact eq_of_map_nodup hnd hm₁' hm₂'
        (eq_of_prefix_of_length_eq hpref (by simp [← hi₁, ← hi₂]))
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    by_cases hT : (state k).IsTerminated ε
    · obtain ⟨hs, hexpNone, -⟩ := (hStep k).1 hT; rw [hs]
      refine ⟨fun n hn p hpne hpref hne ↦ ?_, fun n hn j hj e he ↦ ?_, ih3⟩
      · obtain ⟨j, hjk, e, he, hep⟩ := ih1 n hn p hpne hpref hne
        exact ⟨j, Nat.lt_succ_of_lt hjk, e, he, hep⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
        · exact ih2 n hn j hjk e he
        · rw [hexpNone] at he; cases he
    · obtain ⟨node, hnode, _, hexp, _, hpath, _, _, _, _, hAct, _⟩ := (hStep k).2 hT
      have hndC : ((created k).map (·.path)).Nodup := by
        rw [hpath]; exact List.nodup_range.map fun _ _ h ↦ by simpa using h
      have hCpath : ∀ c ∈ created k, ∃ i < (split node.box).length, c.path = node.path ++ [i] := by
        intro c hc
        obtain ⟨i, hi, hci⟩ := List.mem_map.mp (hpath ▸ List.mem_map.mpr ⟨c, hc, rfl⟩)
        exact ⟨i, List.mem_range.mp hi, hci.symm⟩
      refine ⟨?_, ?_, ?_⟩
      · intro n hn p hpne hpref hne
        rcases hAct n hn with ⟨hn', -⟩ | hnc
        · obtain ⟨j, hjk, e, he, hep⟩ := ih1 n hn' p hpne hpref hne
          exact ⟨j, Nat.lt_succ_of_lt hjk, e, he, hep⟩
        · obtain ⟨i, -, hci⟩ := hCpath n hnc; rw [hci] at hpref hne
          have hpn := (prefix_append_singleton_iff.mp hpref).resolve_left hne
          by_cases hpeq : p = node.path
          · exact ⟨k, Nat.lt_succ_self k, node, hexp, hpeq.symm⟩
          · obtain ⟨j, hjk, e, he, hep⟩ := ih1 node hnode p hpne hpn hpeq
            exact ⟨j, Nat.lt_succ_of_lt hjk, e, he, hep⟩
      · intro n hn j hj e he hpref
        rcases hAct n hn with ⟨hn', hne⟩ | hnc
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
          · exact ih2 n hn' j hjk e he hpref
          · rw [hexp] at he; cases he; exact hne (ih3 n hn' node hnode hpref)
        · obtain ⟨i, -, hci⟩ := hCpath n hnc; rw [hci] at hpref
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
          · exact ih2 node hnode j hjk e he ((List.prefix_append node.path [i]).trans hpref)
          · rw [hexp] at he; cases he; have hlen := hpref.length_le; simp at hlen
      · intro m₁ hm₁ m₂ hm₂ hpref
        rcases hAct m₁ hm₁ with ⟨h1, hne1⟩ | hc1 <;> rcases hAct m₂ hm₂ with ⟨h2, hne2⟩ | hc2
        · exact ih3 m₁ h1 m₂ h2 hpref
        · obtain ⟨i, -, hci⟩ := hCpath m₂ hc2; rw [hci] at hpref
          rcases prefix_append_singleton_iff.mp hpref with heq | hpn
          · exact (hne1 (ih3 node hnode m₁ h1 (heq ▸ List.prefix_append node.path [i])).symm).elim
          · exact (hne1 (ih3 m₁ h1 node hnode hpn)).elim
        · obtain ⟨i, -, hci⟩ := hCpath m₁ hc1; rw [hci] at hpref
          exact (hne2 (ih3 node hnode m₂ h2
            ((List.prefix_append node.path [i]).trans hpref)).symm).elim
        · obtain ⟨i₁, -, hci₁⟩ := hCpath m₁ hc1; obtain ⟨i₂, -, hci₂⟩ := hCpath m₂ hc2
          exact eq_of_map_nodup hndC hc1 hc2
            (eq_of_prefix_of_length_eq hpref (by simp [hci₁, hci₂]))

private lemma expanded_path_inj
    (hInit : IsSBBInit f root ε initNodes (state 0))
    (hStep : ∀ k, IsSBBStep f root split ε (state k) (state (k + 1)) (expanded k) (created k))
    {k₁ k₂ : ℕ} {n₁ n₂ : SBBNode D}
    (h₁ : expanded k₁ = some n₁) (h₂ : expanded k₂ = some n₂) (hp : n₁.path = n₂.path) :
    k₁ = k₂ ∧ n₁ = n₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact ((tree_prefix_invariants hInit hStep k₂).2.1 n₂ (expanded_mem_active hStep h₂).1
      k₁ hlt n₁ h₁ (hp ▸ List.prefix_refl _)).elim
  · rw [h₁] at h₂; cases h₂; exact ⟨rfl, rfl⟩
  · exact ((tree_prefix_invariants hInit hStep k₁).2.1 n₁ (expanded_mem_active hStep h₁).1
      k₂ hgt n₂ h₂ (hp ▸ List.prefix_refl _)).elim

private lemma expanded_child_of_append
    (hInit : IsSBBInit f root ε initNodes (state 0))
    (hStep : ∀ k, IsSBBStep f root split ε (state k) (state (k + 1)) (expanded k) (created k))
    {k : ℕ} {n : SBBNode D} (hexp : expanded k = some n)
    {p : List ℕ} {i : ℕ} (hpne : p ≠ []) (hnp : n.path = p ++ [i]) :
    ∃ j < k, ∃ parent, expanded j = some parent ∧ parent.path = p ∧ n ∈ created j ∧
      i < (split parent.box).length ∧ n.box ∈ split parent.box := by
  rcases active_origin hInit hStep k n (expanded_mem_active hStep hexp).1 with
      hni | ⟨j, hjk, parent, hpar, hnc⟩
  · obtain ⟨r, -, hr⟩ := List.mem_map.mp (hInit.2.1 ▸ List.mem_map.mpr ⟨n, hni, rfl⟩)
    have hlen : n.path.length = 1 := by simp [← hr]
    rw [hnp, List.length_append, List.length_singleton] at hlen
    exact (hpne (List.eq_nil_of_length_eq_zero (by omega))).elim
  · by_cases hT : (state j).IsTerminated ε
    · rw [((hStep j).1 hT).2.1] at hpar; cases hpar
    · obtain ⟨node, _, _, hsome, hbox, hpath, _⟩ := (hStep j).2 hT
      rw [hsome] at hpar; cases hpar
      obtain ⟨i', hi', hpi'⟩ := List.mem_map.mp (hpath ▸ List.mem_map.mpr ⟨n, hnc, rfl⟩)
      have heq : p ++ [i] = parent.path ++ [i'] := hnp.symm.trans hpi'.symm
      have hi_eq : i = i' := by simpa using List.append_inj_right' heq rfl
      exact ⟨j, hjk, parent, hsome, (List.append_inj_left' heq rfl).symm, hnc,
        hi_eq ▸ List.mem_range.mp hi', hbox ▸ List.mem_map.mpr ⟨n, hnc, rfl⟩⟩

private lemma expanded_box_subset_of_prefix
    (hInit : IsSBBInit f root ε initNodes (state 0))
    (hStep : ∀ k, IsSBBStep f root split ε (state k) (state (k + 1)) (expanded k) (created k))
    (hCover : ∀ B, IsBoxCover B (split B)) {k₁ k₂ : ℕ} {n₁ n₂ : SBBNode D}
    (h₁ : expanded k₁ = some n₁) (h₂ : expanded k₂ = some n₂) (hpref : n₁.path <+: n₂.path) :
    n₂.box.toSet ⊆ n₁.box.toSet := by
  suffices ∀ m, ∀ {k₂ : ℕ} {n₂ : SBBNode D},
      n₂.path.length = m → expanded k₂ = some n₂ → n₁.path <+: n₂.path →
      n₂.box.toSet ⊆ n₁.box.toSet from this n₂.path.length rfl h₂ hpref
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro k₂ n₂ hlen h₂ hpref
    by_cases heq : n₁.path = n₂.path
    · obtain ⟨-, rfl⟩ := expanded_path_inj hInit hStep h₁ h₂ heq; exact Subset.rfl
    · have hn₁pos : 0 < n₁.path.length := by
        obtain ⟨i, t, hi, -⟩ := active_head_lt hInit hStep k₁ n₁ (expanded_mem_active hStep h₁).1
        rw [hi]; simp
      have hlen_lt : n₁.path.length < n₂.path.length := by
        obtain ⟨t, ht⟩ := hpref
        have htpos : 0 < t.length := List.length_pos_iff.mpr fun ht0 ↦ heq (by simpa [ht0] using ht)
        have hsum : n₂.path.length = n₁.path.length + t.length := by rw [← ht, List.length_append]
        omega
      obtain ⟨p, i, hpi⟩ : ∃ p i, n₂.path = p ++ [i] := by
        cases hrev : n₂.path using List.reverseRecOn with
        | nil => rw [hrev] at hlen_lt; simp at hlen_lt
        | append_singleton p i => exact ⟨p, i, rfl⟩
      have hpne : p ≠ [] := fun hp0 ↦ by
        rw [hpi, hp0] at hlen_lt; simp only [List.nil_append, List.length_singleton] at hlen_lt
        omega
      have hp_pref : n₁.path <+: p :=
        (prefix_append_singleton_iff.mp (hpi ▸ hpref)).resolve_left (hpi ▸ heq)
      obtain ⟨j, -, parent, hpar, hpp, -, -, hbm⟩ :=
        expanded_child_of_append hInit hStep h₂ hpne hpi
      exact ((hCover parent.box).1 n₂.box hbm).trans
        (ih parent.path.length (by rw [hpp, ← hlen, hpi]; simp) rfl hpar (hpp ▸ hp_pref))

private lemma exists_vanishing_ray
    (hInit : IsSBBInit f root ε initNodes (state 0))
    (hStep : ∀ k, IsSBBStep f root split ε (state k) (state (k + 1)) (expanded k) (created k))
    (hExh : IsExhaustiveSplit split) {S : Set (List ℕ)} (hSInf : S.Infinite)
    (hSSub : ∀ p ∈ S, ∃ k n, expanded k = some n ∧ n.path = p)
    (hSPref : ∀ p i, (p ++ [i]) ∈ S → p ≠ [] → p ∈ S) :
    ∃ (k : ℕ → ℕ) (node : ℕ → SBBNode D),
      (∀ m, expanded (k m) = some (node m)) ∧ (∀ m, (node m).path ∈ S) ∧
      Filter.Tendsto (fun m ↦ Metric.diam (node m).box.toSet) Filter.atTop (nhds 0) := by
  classical
  let deg : List ℕ → ℕ := fun p ↦
    if p = [] then initNodes.length
    else if h : ∃ k n, expanded k = some n ∧ n.path = p then
      (split h.choose_spec.choose.box).length
    else 0
  have hNonempty : ∀ p ∈ S, p ≠ [] := by
    intro p hp; obtain ⟨k, n, hexp, rfl⟩ := hSSub p hp
    obtain ⟨i, t, hi, -⟩ := active_head_lt hInit hStep k n (expanded_mem_active hStep hexp).1
    rw [hi]; exact List.cons_ne_nil i t
  have hRoot : ∃ R : ℕ, ∀ i p, (i :: p) ∈ S → i < R := by
    refine ⟨initNodes.length, fun i p hip ↦ ?_⟩
    obtain ⟨k, n, hexp, hnp⟩ := hSSub (i :: p) hip
    obtain ⟨i', t, hi', hilt⟩ := active_head_lt hInit hStep k n (expanded_mem_active hStep hexp).1
    rw [hnp] at hi'; cases hi'; exact hilt
  have hDeg : ∀ p i, (p ++ [i]) ∈ S → i < deg p := by
    intro p i hpi
    by_cases hp0 : p = []
    · subst hp0; obtain ⟨k, n, hexp, hnp⟩ := hSSub [i] (by simpa using hpi)
      obtain ⟨i', t, hi', hilt⟩ := active_head_lt hInit hStep k n (expanded_mem_active hStep hexp).1
      rw [hnp] at hi'; cases hi'; simpa [deg] using hilt
    · obtain ⟨k, n, hexp, hnp⟩ := hSSub (p ++ [i]) hpi
      obtain ⟨j, -, parent, hpar, hpp, -, hilt, -⟩ :=
        expanded_child_of_append hInit hStep hexp hp0 hnp
      have hex : ∃ k' n', expanded k' = some n' ∧ n'.path = p := ⟨j, parent, hpar, hpp⟩
      have heq : hex.choose_spec.choose = parent :=
        (expanded_path_inj hInit hStep hex.choose_spec.choose_spec.1 hpar
          (hex.choose_spec.choose_spec.2.trans hpp.symm)).2
      simp only [deg, hp0, ↓reduceDIte, hex, heq]; exact hilt
  obtain ⟨ray, -, hStepRay, hRayS⟩ := konig_infinite_branch hSInf hNonempty hRoot hSPref hDeg
  have hRayE : ∀ m, ∃ k n, expanded k = some n ∧ n.path = ray m := fun m ↦ hSSub (ray m) (hRayS m)
  let k : ℕ → ℕ := fun m ↦ (hRayE m).choose
  let node : ℕ → SBBNode D := fun m ↦ (hRayE m).choose_spec.choose
  have hExp : ∀ m, expanded (k m) = some (node m) := fun m ↦ (hRayE m).choose_spec.choose_spec.1
  have hPath : ∀ m, (node m).path = ray m := fun m ↦ (hRayE m).choose_spec.choose_spec.2
  have hBoxStep : ∀ m, (node (m + 1)).box ∈ split (node m).box := by
    intro m; obtain ⟨i, hi⟩ := hStepRay m
    obtain ⟨j, -, parent, hpar, hpp, -, -, hbm⟩ := expanded_child_of_append hInit hStep
      (hExp (m + 1)) (hNonempty (ray m) (hRayS m)) ((hPath (m + 1)).trans hi)
    have hpeq : parent = node m :=
      (expanded_path_inj hInit hStep hpar (hExp m) (hpp.trans (hPath m).symm)).2
    rwa [← hpeq]
  exact ⟨k, node, hExp, fun m ↦ (hPath m).symm ▸ hRayS m,
    hExh.2 (fun m ↦ (node m).box) hBoxStep⟩

end SBBRunStructure

/-! ### Soundness, Finite Termination, and Best-Bound Convergence -/

section SoundnessAndConvergence

variable {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ} {root : Hyperrectangle D}
  {split : Hyperrectangle D → List (Hyperrectangle D)}
  {initNodes : List (SBBNode D)} {state : ℕ → SBBState D}
  {expanded : ℕ → Option (SBBNode D)} {created : ℕ → List (SBBNode D)}

/-- Global monotonicity of incumbent upper bounds along any spatial branch-and-bound execution:
`m ≤ n → (state n).bestVal ≤ (state m).bestVal`. -/
theorem sbb_bestVal_antitone {ε : ℝ}
    (hStep : ∀ k, IsSBBStep f root split ε (state k) (state (k + 1)) (expanded k) (created k)) :
    Antitone (fun k ↦ (state k).bestVal) :=
  fun _ _ hmn ↦ bestVal_antitone hStep hmn

/-- Incumbent feasibility, exact objective consistency, global lower bound, and monotonicity across
every iteration `k : ℕ`: `(state k).bestPoint ∈ root.toSet`,
`(state k).bestVal = f (state k).bestPoint`, `(state (k + 1)).bestVal ≤ (state k).bestVal`,
`Antitone (fun k ↦ (state k).bestVal)`, and `sInf (f '' root.toSet) ≤ f (state k).bestPoint`
whenever `f '' root.toSet` is bounded below. -/
theorem sbb_soundness_incumbent {ε : ℝ}
    (hInit : IsSBBInit f root ε initNodes (state 0))
    (hStep : ∀ k, IsSBBStep f root split ε (state k) (state (k + 1)) (expanded k) (created k)) :
    (∀ k, (state k).bestPoint ∈ root.toSet ∧ (state k).bestVal = f (state k).bestPoint ∧
      (state (k + 1)).bestVal ≤ (state k).bestVal) ∧
    Antitone (fun k ↦ (state k).bestVal) ∧
    (BddBelow (f '' root.toSet) → ∀ k, sInf (f '' root.toSet) ≤ f (state k).bestPoint) := by
  refine ⟨fun k ↦ ⟨(bestPoint_and_bestVal_invariant hInit hStep k).1,
      (bestPoint_and_bestVal_invariant hInit hStep k).2,
      bestVal_antitone hStep (Nat.le_succ k)⟩,
    sbb_bestVal_antitone hStep, fun hBdd k ↦ ?_⟩
  exact csInf_le hBdd ⟨(state k).bestPoint, (bestPoint_and_bestVal_invariant hInit hStep k).1, rfl⟩

/-- Covering-and-pruning invariant of spatial branch-and-bound: at every iteration `k`, the global
incumbent is feasible in `root.toSet` with value `f (state k).bestPoint`, and every point
`x ∈ root.toSet` either belongs to some active node's box or satisfies
`(state k).bestVal - (ε + δPrimal) ≤ f x`. -/
theorem sbb_soundness_invariant {ε δPrimal : ℝ}
    (hInit : IsSBBInit f root ε initNodes (state 0))
    (hStep : ∀ k, IsSBBStep f root split ε (state k) (state (k + 1)) (expanded k) (created k))
    (hCover : ∀ B, IsBoxCover B (split B))
    (hInitLB : ∀ n ∈ initNodes, ∀ x ∈ n.box.toSet, n.lb ≤ f x + δPrimal)
    (hCreatedLB : ∀ k, ∀ n ∈ created k, ∀ x ∈ n.box.toSet, n.lb ≤ f x + δPrimal) (k : ℕ) :
    (state k).bestPoint ∈ root.toSet ∧ (state k).bestVal = f (state k).bestPoint ∧
    ∀ x ∈ root.toSet,
      (∃ n ∈ (state k).active, x ∈ n.box.toSet) ∨ (state k).bestVal - (ε + δPrimal) ≤ f x := by
  refine ⟨(bestPoint_and_bestVal_invariant hInit hStep k).1,
    (bestPoint_and_bestVal_invariant hInit hStep k).2, ?_⟩
  induction k with
  | zero =>
    intro x hx
    obtain ⟨B, hB, hxB⟩ := Set.mem_iUnion₂.mp (hInit.1.2 hx)
    obtain ⟨n, hni, rfl⟩ := List.mem_map.mp hB
    exact (hInit.2.2.2.2.2.2 n hni).elim (fun h ↦ Or.inl ⟨n, h, hxB⟩)
      fun h ↦ Or.inr (by linarith [hInitLB n hni x hxB])
  | succ k ih =>
    intro x hx
    by_cases hT : (state k).IsTerminated ε
    · rw [((hStep k).1 hT).1]; exact ih x hx
    · obtain ⟨node, _, _, _, hbox, _, _, _, hle, _, _, hStay, hNew⟩ := (hStep k).2 hT
      rcases ih x hx with ⟨m, hm, hxm⟩ | hbound
      · by_cases hmn : m = node
        · subst hmn
          obtain ⟨B, hB, hxB⟩ := Set.mem_iUnion₂.mp ((hCover m.box).2 hxm)
          rw [← hbox] at hB; obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hB
          exact (hNew c hcm).elim (fun h ↦ Or.inl ⟨c, h, hxB⟩)
            fun h ↦ Or.inr (by linarith [hCreatedLB k c hcm x hxB])
        · exact (hStay m hm hmn).elim (fun h ↦ Or.inl ⟨m, h, hxm⟩)
            fun h ↦ Or.inr (by
              linarith [active_lb_valid hInit hStep hInitLB hCreatedLB k m hm x hxm])
      · right; linarith

/-- Active-frontier anytime lower-bound inequality: if `lbMin ≤ n.lb` for every active node
`n ∈ (state k).active`, then `min lbMin ((state k).bestVal - ε)` bounds `f x + δPrimal` below
across all `x ∈ root.toSet` and hence satisfies
`min lbMin ((state k).bestVal - ε) ≤ sInf (f '' root.toSet) + δPrimal`. -/
theorem sbb_active_lb_le {ε δPrimal : ℝ}
    (hInit : IsSBBInit f root ε initNodes (state 0))
    (hStep : ∀ k, IsSBBStep f root split ε (state k) (state (k + 1)) (expanded k) (created k))
    (hCover : ∀ B, IsBoxCover B (split B))
    (hInitLB : ∀ n ∈ initNodes, ∀ x ∈ n.box.toSet, n.lb ≤ f x + δPrimal)
    (hCreatedLB : ∀ k, ∀ n ∈ created k, ∀ x ∈ n.box.toSet, n.lb ≤ f x + δPrimal)
    (k : ℕ) {lbMin : ℝ} (hlbMin : ∀ n ∈ (state k).active, lbMin ≤ n.lb) :
    (∀ x ∈ root.toSet, min lbMin ((state k).bestVal - ε) ≤ f x + δPrimal) ∧
    min lbMin ((state k).bestVal - ε) ≤ sInf (f '' root.toSet) + δPrimal := by
  obtain ⟨-, -, hinv⟩ := sbb_soundness_invariant hInit hStep hCover hInitLB hCreatedLB k
  have hpt : ∀ x ∈ root.toSet, min lbMin ((state k).bestVal - ε) ≤ f x + δPrimal := by
    intro x hx
    rcases hinv x hx with ⟨n, hn, hxn⟩ | hbound
    · have h1 : lbMin ≤ n.lb := hlbMin n hn
      have h2 : n.lb ≤ f x + δPrimal := active_lb_valid hInit hStep hInitLB hCreatedLB k n hn x hxn
      exact (min_le_left _ _).trans (h1.trans h2)
    · exact (min_le_right _ _).trans (by linarith)
  refine ⟨hpt, ?_⟩
  have hle : min lbMin ((state k).bestVal - ε) - δPrimal ≤ sInf (f '' root.toSet) := by
    refine le_csInf (root.nonempty_toSet.image f) ?_
    rintro _ ⟨x, hx, rfl⟩
    linarith [hpt x hx]
  linarith

/-- Active-frontier anytime lower-bound inequality specialized to the minimum active node lower
bound `(state k).minActiveLB hne` when `(state k).active ≠ []`:
`min ((state k).minActiveLB hne) ((state k).bestVal - ε) ≤ sInf (f '' root.toSet) + δPrimal`
(and pointwise `≤ f x + δPrimal` on `root.toSet`). -/
theorem sbb_minActiveLB_le {ε δPrimal : ℝ}
    (hInit : IsSBBInit f root ε initNodes (state 0))
    (hStep : ∀ k, IsSBBStep f root split ε (state k) (state (k + 1)) (expanded k) (created k))
    (hCover : ∀ B, IsBoxCover B (split B))
    (hInitLB : ∀ n ∈ initNodes, ∀ x ∈ n.box.toSet, n.lb ≤ f x + δPrimal)
    (hCreatedLB : ∀ k, ∀ n ∈ created k, ∀ x ∈ n.box.toSet, n.lb ≤ f x + δPrimal)
    {k : ℕ} (hne : (state k).active ≠ []) :
    (∀ x ∈ root.toSet,
      min ((state k).minActiveLB hne) ((state k).bestVal - ε) ≤ f x + δPrimal) ∧
    min ((state k).minActiveLB hne) ((state k).bestVal - ε) ≤ sInf (f '' root.toSet) + δPrimal :=
  sbb_active_lb_le hInit hStep hCover hInitLB hCreatedLB k fun _ hn ↦
    (state k).minActiveLB_le hne hn

/-- Primal-inexact soundness of spatial branch-and-bound: at any terminated iteration `k`, the
incumbent `(state k).bestPoint` is feasible in `root.toSet` and `(ε + δPrimal)`-globally optimal
over `root.toSet`. -/
theorem sbb_soundness {ε δPrimal : ℝ}
    (hInit : IsSBBInit f root ε initNodes (state 0))
    (hStep : ∀ k, IsSBBStep f root split ε (state k) (state (k + 1)) (expanded k) (created k))
    (hCover : ∀ B, IsBoxCover B (split B))
    (hInitLB : ∀ n ∈ initNodes, ∀ x ∈ n.box.toSet, n.lb ≤ f x + δPrimal)
    (hCreatedLB : ∀ k, ∀ n ∈ created k, ∀ x ∈ n.box.toSet, n.lb ≤ f x + δPrimal)
    {k : ℕ} (hTerm : (state k).IsTerminated ε) :
    (state k).bestPoint ∈ root.toSet ∧
    ∀ x ∈ root.toSet, f (state k).bestPoint ≤ f x + (ε + δPrimal) := by
  obtain ⟨hbp, hbv, hinv⟩ := sbb_soundness_invariant hInit hStep hCover hInitLB hCreatedLB k
  refine ⟨hbp, fun x hx ↦ ?_⟩; rw [← hbv]
  rcases hinv x hx with ⟨n, hn, hxn⟩ | hbound
  · have hpruned := (SBBState.isTerminated_iff_forall (state k) ε).mp hTerm n hn
    linarith [active_lb_valid hInit hStep hInitLB hCreatedLB k n hn x hxn]
  · linarith

/-- Exact soundness of spatial branch-and-bound (`δPrimal = 0`): at any terminated iteration `k`,
the incumbent `(state k).bestPoint` is feasible in `root.toSet` and `ε`-globally optimal over
`root.toSet`. -/
theorem sbb_soundness_exact {ε : ℝ}
    (hInit : IsSBBInit f root ε initNodes (state 0))
    (hStep : ∀ k, IsSBBStep f root split ε (state k) (state (k + 1)) (expanded k) (created k))
    (hCover : ∀ B, IsBoxCover B (split B))
    (hInitLB : ∀ n ∈ initNodes, ∀ x ∈ n.box.toSet, n.lb ≤ f x)
    (hCreatedLB : ∀ k, ∀ n ∈ created k, ∀ x ∈ n.box.toSet, n.lb ≤ f x)
    {k : ℕ} (hTerm : (state k).IsTerminated ε) :
    (state k).bestPoint ∈ root.toSet ∧ ∀ x ∈ root.toSet, f (state k).bestPoint ≤ f x + ε := by
  simpa using sbb_soundness (δPrimal := 0) hInit hStep hCover
    (fun n hn x hx ↦ by simpa using hInitLB n hn x hx)
    (fun k n hn x hx ↦ by simpa using hCreatedLB k n hn x hx) hTerm

/-- Finite termination of spatial branch-and-bound under an exhaustive splitting rule: if there
exists `γ > 0` such that every initial or created node with box diameter strictly below `γ`
satisfies the fathoming threshold at its creation step, then the execution terminates in finitely
many steps. -/
theorem sbb_finite_termination {ε : ℝ}
    (hInit : IsSBBInit f root ε initNodes (state 0))
    (hStep : ∀ k, IsSBBStep f root split ε (state k) (state (k + 1)) (expanded k) (created k))
    (hExh : IsExhaustiveSplit split)
    (hFathom : ∃ γ > 0,
      (∀ n ∈ initNodes, Metric.diam n.box.toSet < γ → (state 0).bestVal - ε ≤ n.lb) ∧
      (∀ k, ∀ n ∈ created k, Metric.diam n.box.toSet < γ → (state (k + 1)).bestVal - ε ≤ n.lb)) :
    ∃ k, (state k).IsTerminated ε := by
  classical
  by_contra hNotTerm; push Not at hNotTerm
  obtain ⟨γ, hγ, hInitF, hCreatedF⟩ := hFathom
  let E : Set (List ℕ) := {p | ∃ k n, expanded k = some n ∧ n.path = p}
  have hEInf : E.Infinite := by
    have hEx : ∀ k, ∃ n, expanded k = some n := fun k ↦ by
      obtain ⟨node, _, _, hexp, _⟩ := (hStep k).2 (hNotTerm k); exact ⟨node, hexp⟩
    let φ : ℕ → List ℕ := fun k ↦ (hEx k).choose.path
    have hφInj : Function.Injective φ := fun k₁ k₂ heq ↦
      (expanded_path_inj hInit hStep (hEx k₁).choose_spec (hEx k₂).choose_spec heq).1
    exact (Set.infinite_range_of_injective hφInj).mono (by
      rintro _ ⟨k, rfl⟩; exact ⟨k, (hEx k).choose, (hEx k).choose_spec, rfl⟩)
  have hEPref : ∀ p i, (p ++ [i]) ∈ E → p ≠ [] → p ∈ E := by
    intro p i ⟨k, n, hexp, hnp⟩ hpne
    have hne : p ≠ n.path := fun h ↦ by have := congrArg List.length (h.trans hnp); simp at this
    obtain ⟨j, -, e, he, hep⟩ := (tree_prefix_invariants hInit hStep k).1 n
      (expanded_mem_active hStep hexp).1 p hpne (hnp ▸ List.prefix_append p [i]) hne
    exact ⟨j, e, he, hep⟩
  obtain ⟨k, node, hExp, -, hDiam⟩ :=
    exists_vanishing_ray hInit hStep hExh hEInf (fun _ h ↦ h) hEPref
  obtain ⟨m, hm⟩ := (hDiam.eventually (Iio_mem_nhds hγ)).exists
  obtain ⟨hact, hlt⟩ := expanded_mem_active hStep (hExp m)
  rcases active_origin hInit hStep (k m) (node m) hact with hni | ⟨j, hjk, _, _, hnc⟩
  · linarith [bestVal_antitone hStep (Nat.zero_le (k m)), hInitF (node m) hni hm]
  · linarith [bestVal_antitone hStep (Nat.succ_le_of_lt hjk), hCreatedF j (node m) hnc hm]

/-- Finite termination of spatial branch-and-bound under a fixed node tolerance `δ < ε` and a
uniformly consistent exact relaxation `exactLB`. -/
theorem sbb_finite_termination_fixed_tol {exactLB : Hyperrectangle D → ℝ} {ε δ : ℝ}
    (hInit : IsSBBInit f root ε initNodes (state 0))
    (hStep : ∀ k, IsSBBStep f root split ε (state k) (state (k + 1)) (expanded k) (created k))
    (hExh : IsExhaustiveSplit split) (hδε : δ < ε)
    (hUnif : ∀ η > 0, ∃ γ > 0, ∀ B : Hyperrectangle D,
      B.toSet ⊆ root.toSet → Metric.diam B.toSet < γ → ∀ x ∈ B.toSet, f x - exactLB B < η)
    (hInitTol : ∀ n ∈ initNodes, exactLB n.box - δ ≤ n.lb)
    (hCreatedTol : ∀ k, ∀ n ∈ created k, exactLB n.box - δ ≤ n.lb) :
    ∃ k, (state k).IsTerminated ε := by
  obtain ⟨γ, hγ, hγSpec⟩ := hUnif (ε - δ) (sub_pos.mpr hδε)
  refine sbb_finite_termination hInit hStep hExh ⟨γ, hγ, fun n hni hd ↦ ?_, fun k n hnc hd ↦ ?_⟩
  · have hsub := hInit.1.1 n.box (List.mem_map.mpr ⟨n, hni, rfl⟩)
    linarith [hγSpec n.box hsub hd n.incumbent n.incumbent_mem,
      hInit.2.2.2.2.1 n hni, hInitTol n hni]
  · have hsub := created_box_subset_root hInit hStep hExh.1 hnc
    linarith [hγSpec n.box hsub hd n.incumbent n.incumbent_mem,
      created_bestVal_le_incumbent hStep hnc, hCreatedTol k n hnc]

/-- Finite termination of spatial branch-and-bound under the clipped adaptive node tolerance
`adaptiveNodeTol εMin εMax (f n.incumbent) ub` with `0 ≤ εMin < ε` and a uniformly consistent
exact relaxation `exactLB`, independently of `εMax`. -/
theorem sbb_finite_termination_adaptive_tol {exactLB : Hyperrectangle D → ℝ} {ε εMin εMax : ℝ}
    (hInit : IsSBBInit f root ε initNodes (state 0))
    (hStep : ∀ k, IsSBBStep f root split ε (state k) (state (k + 1)) (expanded k) (created k))
    (hExh : IsExhaustiveSplit split) (hεMin : 0 ≤ εMin) (hεMinLt : εMin < ε)
    (hUnif : ∀ η > 0, ∃ γ > 0, ∀ B : Hyperrectangle D,
      B.toSet ⊆ root.toSet → Metric.diam B.toSet < γ → ∀ x ∈ B.toSet, f x - exactLB B < η)
    (hInitTol : ∀ n ∈ initNodes,
      exactLB n.box - adaptiveNodeTol εMin εMax (f n.incumbent) (state 0).bestVal ≤ n.lb)
    (hCreatedTol : ∀ k, ∀ n ∈ created k,
      exactLB n.box - adaptiveNodeTol εMin εMax (f n.incumbent) (state (k + 1)).bestVal ≤ n.lb) :
    ∃ k, (state k).IsTerminated ε := by
  obtain ⟨γ, hγ, hγSpec⟩ := hUnif (ε - εMin) (sub_pos.mpr hεMinLt)
  refine sbb_finite_termination hInit hStep hExh ⟨γ, hγ, fun n hni hd ↦ ?_, fun k n hnc hd ↦ ?_⟩
  · have hsub := hInit.1.1 n.box (List.mem_map.mpr ⟨n, hni, rfl⟩)
    linarith [hγSpec n.box hsub hd n.incumbent n.incumbent_mem,
      sub_le_of_adaptiveNodeTol hεMin (hInit.2.2.2.2.1 n hni) (hInitTol n hni)]
  · have hsub := created_box_subset_root hInit hStep hExh.1 hnc
    linarith [hγSpec n.box hsub hd n.incumbent n.incumbent_mem,
      sub_le_of_adaptiveNodeTol hεMin (created_bestVal_le_incumbent hStep hnc)
        (hCreatedTol k n hnc)]

/-- Finite termination specialization for longest-edge bisection in positive dimension `0 < D`. -/
theorem sbb_finite_termination_longestEdgeBisect (hD : 0 < D) {ε : ℝ}
    (hInit : IsSBBInit f root ε initNodes (state 0))
    (hStep : ∀ k, IsSBBStep f root
      (fun B : Hyperrectangle D ↦ [(B.longestEdgeBisect hD).1, (B.longestEdgeBisect hD).2])
      ε (state k) (state (k + 1)) (expanded k) (created k))
    (hFathom : ∃ γ > 0,
      (∀ n ∈ initNodes, Metric.diam n.box.toSet < γ → (state 0).bestVal - ε ≤ n.lb) ∧
      (∀ k, ∀ n ∈ created k, Metric.diam n.box.toSet < γ → (state (k + 1)).bestVal - ε ≤ n.lb)) :
    ∃ k, (state k).IsTerminated ε :=
  sbb_finite_termination hInit hStep (isExhaustiveSplit_longestEdgeBisect hD) hFathom

/-- Asymptotic best-bound convergence of exact (`ε = 0`) spatial branch-and-bound for a continuous
objective `f` on `root.toSet`: if the execution does not terminate finitely, both the incumbent
value sequence `(state k).bestVal` and the selected lower-bound sequence
`(expanded k).elim 0 (·.lb)` converge to `sInf (f '' root.toSet)`. -/
theorem sbb_best_bound_convergence {exactLB : Hyperrectangle D → ℝ}
    (hInit : IsSBBInit f root 0 initNodes (state 0))
    (hStep : ∀ k, IsSBBStep f root split 0 (state k) (state (k + 1)) (expanded k) (created k))
    (hExh : IsExhaustiveSplit split) (hCont : ContinuousOn f root.toSet)
    (hInitValidLB : ∀ n ∈ initNodes, ∀ x ∈ n.box.toSet, n.lb ≤ f x)
    (hCreatedValidLB : ∀ k, ∀ n ∈ created k, ∀ x ∈ n.box.toSet, n.lb ≤ f x)
    (hInitExactLB : ∀ n ∈ initNodes, exactLB n.box ≤ n.lb)
    (hCreatedExactLB : ∀ k, ∀ n ∈ created k, exactLB n.box ≤ n.lb)
    (hUnif : ∀ η > 0, ∃ γ > 0, ∀ B : Hyperrectangle D,
      B.toSet ⊆ root.toSet → Metric.diam B.toSet < γ → ∀ x ∈ B.toSet, f x - exactLB B < η)
    (hBestBound : ∀ k node, expanded k = some node → ∀ m ∈ (state k).active, node.lb ≤ m.lb)
    (hNotTerm : ∀ k, ¬ (state k).IsTerminated 0) :
    Filter.Tendsto (fun k ↦ (state k).bestVal) Filter.atTop (nhds (sInf (f '' root.toSet))) ∧
    Filter.Tendsto (fun k ↦ (expanded k).elim 0 (·.lb)) Filter.atTop
      (nhds (sInf (f '' root.toSet))) := by
  classical
  let fStar : ℝ := sInf (f '' root.toSet)
  have hImgBdd : BddBelow (f '' root.toSet) :=
    (root.isCompact_toSet.image_of_continuousOn hCont).bddBelow
  have hSel : ∀ k, ∃ n, expanded k = some n := fun k ↦ by
    obtain ⟨node, _, _, hexp, _⟩ := (hStep k).2 (hNotTerm k); exact ⟨node, hexp⟩
  let sel : ℕ → SBBNode D := fun k ↦ (hSel k).choose
  have hSelExp : ∀ k, expanded k = some (sel k) := fun k ↦ (hSel k).choose_spec
  have hBestGe : ∀ k, fStar ≤ (state k).bestVal := fun k ↦ by
    obtain ⟨hbp, hbv⟩ := bestPoint_and_bestVal_invariant hInit hStep k
    rw [hbv]; exact csInf_le hImgBdd ⟨(state k).bestPoint, hbp, rfl⟩
  have hLbLe : ∀ k, (sel k).lb ≤ fStar := fun k ↦ by
    have hact := (sbb_active_lb_le (δPrimal := 0) hInit hStep hExh.1
      (fun n hn y hy ↦ by simpa using hInitValidLB n hn y hy)
      (fun j n hn y hy ↦ by simpa using hCreatedValidLB j n hn y hy) k
      (fun m hm ↦ hBestBound k (sel k) (hSelExp k) m hm)).2
    have hlt := (expanded_mem_active hStep (hSelExp k)).2
    rw [min_eq_left (by linarith)] at hact
    linarith
  have hSelExact : ∀ k, exactLB (sel k).box ≤ (sel k).lb := fun k ↦
    (active_origin hInit hStep k (sel k) (expanded_mem_active hStep (hSelExp k)).1).elim
      (hInitExactLB _) fun ⟨j, _, _, _, hnc⟩ ↦ hCreatedExactLB j _ hnc
  have hBestLeInc : ∀ k, (state k).bestVal ≤ f (sel k).incumbent := fun k ↦
    (active_origin hInit hStep k (sel k) (expanded_mem_active hStep (hSelExp k)).1).elim
      (fun hni ↦ (bestVal_antitone hStep (Nat.zero_le k)).trans (hInit.2.2.2.2.1 _ hni))
      fun ⟨j, hjk, _, _, hnc⟩ ↦ (bestVal_antitone hStep (Nat.succ_le_of_lt hjk)).trans
        (created_bestVal_le_incumbent hStep hnc)
  have hSmallDiam : ∀ γ > 0, ∃ K : ℕ, ∀ k ≥ K, Metric.diam (sel k).box.toSet < γ := by
    intro γ hγ
    have hBadFin : {k | γ ≤ Metric.diam (sel k).box.toSet}.Finite := by
      by_contra hBadInf
      let S : Set (List ℕ) :=
        {p | ∃ k, p ≠ [] ∧ p <+: (sel k).path ∧ γ ≤ Metric.diam (sel k).box.toSet}
      have hSInf : S.Infinite := by
        have hInj : Function.Injective (fun k ↦ (sel k).path) := fun k₁ k₂ heq ↦
          (expanded_path_inj hInit hStep (hSelExp k₁) (hSelExp k₂) heq).1
        refine (Set.Infinite.image hInj.injOn hBadInf).mono ?_
        rintro _ ⟨k, hk, rfl⟩
        obtain ⟨i, t, hi, -⟩ :=
          active_head_lt hInit hStep k (sel k) (expanded_mem_active hStep (hSelExp k)).1
        exact ⟨k, by dsimp only; rw [hi]; exact List.cons_ne_nil i t, List.prefix_refl _, hk⟩
      have hSSub : ∀ p ∈ S, ∃ k n, expanded k = some n ∧ n.path = p := by
        rintro p ⟨k, hpne, hpref, -⟩
        by_cases hpeq : p = (sel k).path
        · exact ⟨k, sel k, hSelExp k, hpeq.symm⟩
        · obtain ⟨j, -, e, he, hep⟩ := (tree_prefix_invariants hInit hStep k).1 (sel k)
            (expanded_mem_active hStep (hSelExp k)).1 p hpne hpref hpeq
          exact ⟨j, e, he, hep⟩
      obtain ⟨kr, noder, hExpR, hMemS, hDiamR⟩ := exists_vanishing_ray hInit hStep hExh hSInf
        hSSub (fun p i ⟨k, _, hpref, hd⟩ hpne ↦
          ⟨k, hpne, (List.prefix_append p [i]).trans hpref, hd⟩)
      obtain ⟨m, hm⟩ := (hDiamR.eventually (Iio_mem_nhds hγ)).exists
      obtain ⟨k', -, hpref', hdiam'⟩ := hMemS m
      have hsub := expanded_box_subset_of_prefix hInit hStep hExh.1 (hExpR m) (hSelExp k') hpref'
      linarith [Metric.diam_mono hsub (noder m).box.isBounded_toSet]
    obtain ⟨K, hK⟩ := hBadFin.bddAbove
    exact ⟨K + 1, fun k hk ↦ by_contra fun hn ↦ by push Not at hn; have := hK hn; omega⟩
  have hBounds : ∀ η > 0, ∃ K : ℕ, ∀ k ≥ K,
      dist (state k).bestVal fStar < η ∧ dist ((expanded k).elim 0 (·.lb)) fStar < η := by
    intro η hη
    obtain ⟨γ, hγ, hγSpec⟩ := hUnif η hη
    obtain ⟨K, hK⟩ := hSmallDiam γ hγ
    refine ⟨K, fun k hk ↦ ?_⟩
    have hsub := active_box_subset_root hInit hStep hExh.1 k (sel k)
      (expanded_mem_active hStep (hSelExp k)).1
    have hgap := hγSpec (sel k).box hsub (hK k hk) (sel k).incumbent (sel k).incumbent_mem
    have h1 := hBestGe k; have h2 := hBestLeInc k; have h3 := hSelExact k; have h4 := hLbLe k
    rw [hSelExp k, Option.elim_some, Real.dist_eq, Real.dist_eq]
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  rw [Metric.tendsto_atTop, Metric.tendsto_atTop]
  exact ⟨fun η hη ↦ let ⟨K, hK⟩ := hBounds η hη; ⟨K, fun k hk ↦ (hK k hk).1⟩,
    fun η hη ↦ let ⟨K, hK⟩ := hBounds η hη; ⟨K, fun k hk ↦ (hK k hk).2⟩⟩

/-- Full finite-or-asymptotic dichotomy for exact (`ε = 0`) best-bound spatial branch-and-bound:
either the execution terminates at some step `K` with exact global minimum
`f (state K).bestPoint = sInf (f '' root.toSet)`, or it runs forever and both `(state k).bestVal`
and `(expanded k).elim 0 (·.lb)` converge to `sInf (f '' root.toSet)`. -/
theorem sbb_best_bound_convergence_dichotomy {exactLB : Hyperrectangle D → ℝ}
    (hInit : IsSBBInit f root 0 initNodes (state 0))
    (hStep : ∀ k, IsSBBStep f root split 0 (state k) (state (k + 1)) (expanded k) (created k))
    (hExh : IsExhaustiveSplit split) (hCont : ContinuousOn f root.toSet)
    (hInitValidLB : ∀ n ∈ initNodes, ∀ x ∈ n.box.toSet, n.lb ≤ f x)
    (hCreatedValidLB : ∀ k, ∀ n ∈ created k, ∀ x ∈ n.box.toSet, n.lb ≤ f x)
    (hInitExactLB : ∀ n ∈ initNodes, exactLB n.box ≤ n.lb)
    (hCreatedExactLB : ∀ k, ∀ n ∈ created k, exactLB n.box ≤ n.lb)
    (hUnif : ∀ η > 0, ∃ γ > 0, ∀ B : Hyperrectangle D,
      B.toSet ⊆ root.toSet → Metric.diam B.toSet < γ → ∀ x ∈ B.toSet, f x - exactLB B < η)
    (hBestBound : ∀ k node, expanded k = some node → ∀ m ∈ (state k).active, node.lb ≤ m.lb) :
    (∃ K, (state K).IsTerminated 0 ∧ (state K).bestPoint ∈ root.toSet ∧
      f (state K).bestPoint = sInf (f '' root.toSet)) ∨
    ((∀ k, ¬ (state k).IsTerminated 0) ∧
      Filter.Tendsto (fun k ↦ (state k).bestVal) Filter.atTop (nhds (sInf (f '' root.toSet))) ∧
      Filter.Tendsto (fun k ↦ (expanded k).elim 0 (·.lb)) Filter.atTop
        (nhds (sInf (f '' root.toSet)))) := by
  by_cases hTerm : ∃ K, (state K).IsTerminated 0
  · left; obtain ⟨K, hK⟩ := hTerm
    obtain ⟨hbp, hopt⟩ := sbb_soundness_exact hInit hStep hExh.1 hInitValidLB hCreatedValidLB hK
    have hge : sInf (f '' root.toSet) ≤ f (state K).bestPoint :=
      csInf_le (root.isCompact_toSet.image_of_continuousOn hCont).bddBelow
        ⟨(state K).bestPoint, hbp, rfl⟩
    have hle : f (state K).bestPoint ≤ sInf (f '' root.toSet) :=
      le_csInf (root.nonempty_toSet.image f) fun _ ⟨x, hx, hy⟩ ↦ by rw [← hy]; simpa using hopt x hx
    exact ⟨K, hK, hbp, le_antisymm hle hge⟩
  · right; push Not at hTerm
    exact ⟨hTerm, sbb_best_bound_convergence hInit hStep hExh hCont hInitValidLB hCreatedValidLB
      hInitExactLB hCreatedExactLB hUnif hBestBound hTerm⟩

end SoundnessAndConvergence

/-! ### Concrete Instantiation Witness -/

section Witnesses

private noncomputable def boxMidpoint {D : ℕ} (B : Hyperrectangle D) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun j ↦ (B.lower j + B.upper j) / 2

private lemma boxMidpoint_mem {D : ℕ} (B : Hyperrectangle D) : boxMidpoint B ∈ B.toSet := by
  rw [Hyperrectangle.mem_toSet_iff]
  intro j; change B.lower j ≤ (B.lower j + B.upper j) / 2 ∧ (B.lower j + B.upper j) / 2 ≤ B.upper j
  exact ⟨by linarith [B.lower_le j], by linarith [B.lower_le j]⟩

private lemma norm_sq_lower_le {D : ℕ} {B : Hyperrectangle D} (h0 : ∀ j, 0 ≤ B.lower j)
    {x : EuclideanSpace ℝ (Fin D)} (hx : x ∈ B.toSet) : ‖B.lower‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_le_sum fun j _ ↦
    pow_le_pow_left₀ (h0 j) ((Hyperrectangle.mem_toSet_iff.mp hx j).1) 2

private lemma fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp

private lemma witness_bisect_coords (h2 : 0 < 2)
    {root : Hyperrectangle 2} (hlo : ∀ i, root.lower i = 0) (hhi : ∀ i, root.upper i = 1) :
    let j0 := root.longestEdgeIndex h2
    let B0 := (root.longestEdgeBisect h2).1
    let B1 := (root.longestEdgeBisect h2).2
    let j1 := B0.longestEdgeIndex h2
    let B00 := (B0.longestEdgeBisect h2).1
    let B01 := (B0.longestEdgeBisect h2).2
    j1 ≠ j0 ∧
    (∀ i, B0.lower i = 0) ∧ (∀ i, B0.upper i = if i = j0 then 1 / 2 else 1) ∧
    (∀ i, B1.lower i = if i = j0 then 1 / 2 else 0) ∧ (∀ i, B1.upper i = 1) ∧
    (∀ i, B00.lower i = 0) ∧ (∀ i, B00.upper i = 1 / 2) ∧
    (∀ i, B01.lower i = if i = j1 then 1 / 2 else 0) ∧
    (∀ i, B01.upper i = if i = j0 then 1 / 2 else 1) := by
  intro j0 B0 B1 j1 B00 B01
  have hB0 : B0 = (root.bisectAt j0).1 := congrArg Prod.fst (root.longestEdgeBisect_def h2)
  have hB1 : B1 = (root.bisectAt j0).2 := congrArg Prod.snd (root.longestEdgeBisect_def h2)
  have hB00 : B00 = (B0.bisectAt j1).1 := congrArg Prod.fst (B0.longestEdgeBisect_def h2)
  have hB01 : B01 = (B0.bisectAt j1).2 := congrArg Prod.snd (B0.longestEdgeBisect_def h2)
  have hB0_lo : ∀ i, B0.lower i = 0 := fun i ↦ by rw [hB0, root.bisectAt_fst_lower, hlo]
  have hB0_hi : ∀ i, B0.upper i = if i = j0 then 1 / 2 else 1 := fun i ↦ by
    rw [hB0, root.bisectAt_fst_upper_apply, hlo, hhi, hhi]; split_ifs <;> norm_num
  have hB1_lo : ∀ i, B1.lower i = if i = j0 then 1 / 2 else 0 := fun i ↦ by
    rw [hB1, root.bisectAt_snd_lower_apply, hlo, hhi, hlo]; split_ifs <;> norm_num
  have hB1_hi : ∀ i, B1.upper i = 1 := fun i ↦ by rw [hB1, root.bisectAt_snd_upper, hhi]
  have hj1_ne : j1 ≠ j0 := by
    have hside : ∀ i, B0.sideLength i = if i = j0 then 1 / 2 else 1 := fun i ↦ by
      rw [Hyperrectangle.sideLength_def, hB0_hi, hB0_lo]; split_ifs <;> norm_num
    have hmax : (1 : ℝ) ≤ B0.maxSideLength := by
      rcases fin2_cases j0 with hj0 | hj0
      · have h1 : B0.sideLength 1 = 1 := by simpa [hj0] using hside 1
        exact h1 ▸ B0.sideLength_le_maxSideLength 1
      · have h0 : B0.sideLength 0 = 1 := by simpa [hj0] using hside 0
        exact h0 ▸ B0.sideLength_le_maxSideLength 0
    intro heq; have hspec : B0.sideLength j1 = B0.maxSideLength := B0.sideLength_longestEdgeIndex h2
    rw [heq, hside j0] at hspec; simp at hspec; linarith
  refine ⟨hj1_ne, hB0_lo, hB0_hi, hB1_lo, hB1_hi,
    fun i ↦ by rw [hB00, B0.bisectAt_fst_lower, hB0_lo], fun i ↦ ?_, fun i ↦ ?_,
    fun i ↦ by rw [hB01, B0.bisectAt_snd_upper, hB0_hi]⟩
  · rw [hB00, B0.bisectAt_fst_upper_apply, hB0_lo, hB0_hi, hB0_hi]
    rcases fin2_cases j0 with hj0 | hj0 <;> rcases fin2_cases j1 with hj1 | hj1
    · exact (hj1_ne (hj1.trans hj0.symm)).elim
    · rcases fin2_cases i with hi | hi <;> simp only [hj0, hj1, hi] <;> norm_num
    · rcases fin2_cases i with hi | hi <;> simp only [hj0, hj1, hi] <;> norm_num
    · exact (hj1_ne (hj1.trans hj0.symm)).elim
  · rw [hB01, B0.bisectAt_snd_lower_apply, hB0_lo, hB0_hi, hB0_lo]
    rcases fin2_cases j0 with hj0 | hj0 <;> rcases fin2_cases j1 with hj1 | hj1
    · exact (hj1_ne (hj1.trans hj0.symm)).elim
    · rcases fin2_cases i with hi | hi <;> simp only [hj0, hj1, hi] <;> norm_num
    · rcases fin2_cases i with hi | hi <;> simp only [hj0, hj1, hi] <;> norm_num
    · exact (hj1_ne (hj1.trans hj0.symm)).elim

/-- Concrete two-dimensional spatial branch-and-bound witness minimizing `f x = ‖x‖ ^ 2` over the
unit square `[0, 1] × [0, 1]` with `longestEdgeBisect` at tolerance `ε = 1 / 4`. The execution
branches twice, fathoms the suboptimal half-box at step 1, improves its incumbent `1/2 → 5/16 →
1/8`, and terminates at step 2 with a certified `1 / 4`-global minimizer. -/
private theorem sbb_sq_norm_fin2_witness :
    let root : Hyperrectangle 2 :=
      { lower := !₂[0, 0]
        upper := !₂[1, 1]
        lower_le := fun j ↦ by fin_cases j <;> norm_num }
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let split : Hyperrectangle 2 → List (Hyperrectangle 2) :=
      fun B ↦ [(B.longestEdgeBisect (by decide)).1, (B.longestEdgeBisect (by decide)).2]
    ∃ (initNodes : List (SBBNode 2)) (state : ℕ → SBBState 2)
      (expanded : ℕ → Option (SBBNode 2)) (created : ℕ → List (SBBNode 2)),
      IsSBBInit f root (1 / 4) initNodes (state 0) ∧
      (∀ k, IsSBBStep f root split (1 / 4) (state k) (state (k + 1)) (expanded k) (created k)) ∧
      ¬ (state 0).IsTerminated (1 / 4) ∧ ¬ (state 1).IsTerminated (1 / 4) ∧
      (state 2).IsTerminated (1 / 4) ∧ (state 2).bestPoint ∈ root.toSet ∧
      ∀ x ∈ root.toSet, f (state 2).bestPoint ≤ f x + 1 / 4 := by
  intro root f split
  let h2 : 0 < 2 := by decide
  let mkNode (p : List ℕ) (B : Hyperrectangle 2) : SBBNode 2 :=
    ⟨p, B, ‖B.lower‖ ^ 2, boxMidpoint B, boxMidpoint_mem B⟩
  let B0 := (root.longestEdgeBisect h2).1; let B1 := (root.longestEdgeBisect h2).2
  let B00 := (B0.longestEdgeBisect h2).1; let B01 := (B0.longestEdgeBisect h2).2
  obtain ⟨hj1_ne, hB0_lo, hB0_hi, hB1_lo, hB1_hi, hB00_lo, hB00_hi, hB01_lo, hB01_hi⟩ :=
    witness_bisect_coords h2 (root := root)
      (fun i ↦ by rcases fin2_cases i with rfl | rfl <;> norm_num [root])
      (fun i ↦ by rcases fin2_cases i with rfl | rfl <;> norm_num [root])
  let nRoot := mkNode [0] root; let c0 := mkNode [0, 0] B0; let c1 := mkNode [0, 1] B1
  let c00 := mkNode [0, 0, 0] B00; let c01 := mkNode [0, 0, 1] B01
  have hN2 : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 :=
    fun v ↦ by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hM2 : ∀ B : Hyperrectangle 2, f (boxMidpoint B) =
      ((B.lower 0 + B.upper 0) / 2) ^ 2 + ((B.lower 1 + B.upper 1) / 2) ^ 2 :=
    fun B ↦ hN2 (boxMidpoint B)
  have hfRoot : f nRoot.incumbent = 1 / 2 := by
    change f (boxMidpoint root) = 1 / 2; rw [hM2]; norm_num [root]
  have hlbRoot : nRoot.lb = 0 := by change ‖root.lower‖ ^ 2 = 0; rw [hN2]; norm_num [root]
  have hfC0 : f c0.incumbent = 5 / 16 := by
    change f (boxMidpoint B0) = 5 / 16; rw [hM2, hB0_lo, hB0_lo, hB0_hi, hB0_hi]
    rcases fin2_cases (root.longestEdgeIndex h2) with hj0 | hj0 <;> simp only [hj0] <;> norm_num
  have hlbC0 : c0.lb = 0 := by change ‖B0.lower‖ ^ 2 = 0; rw [hN2, hB0_lo, hB0_lo]; norm_num
  have hfC1 : f c1.incumbent = 13 / 16 := by
    change f (boxMidpoint B1) = 13 / 16; rw [hM2, hB1_lo, hB1_lo, hB1_hi, hB1_hi]
    rcases fin2_cases (root.longestEdgeIndex h2) with hj0 | hj0 <;> simp only [hj0] <;> norm_num
  have hlbC1 : c1.lb = 1 / 4 := by
    change ‖B1.lower‖ ^ 2 = 1 / 4; rw [hN2, hB1_lo, hB1_lo]
    rcases fin2_cases (root.longestEdgeIndex h2) with hj0 | hj0 <;> simp only [hj0] <;> norm_num
  have hfC00 : f c00.incumbent = 1 / 8 := by
    change f (boxMidpoint B00) = 1 / 8; rw [hM2, hB00_lo, hB00_lo, hB00_hi, hB00_hi]; norm_num
  have hlbC00 : c00.lb = 0 := by change ‖B00.lower‖ ^ 2 = 0; rw [hN2, hB00_lo, hB00_lo]; norm_num
  have hfC01 : f c01.incumbent = 5 / 8 := by
    change f (boxMidpoint B01) = 5 / 8; rw [hM2, hB01_lo, hB01_lo, hB01_hi, hB01_hi]
    rcases fin2_cases (root.longestEdgeIndex h2) with hj0 | hj0 <;>
      rcases fin2_cases ((root.longestEdgeBisect h2).1.longestEdgeIndex h2) with hj1 | hj1
    · exact (hj1_ne (hj1.trans hj0.symm)).elim
    · simp only [hj0, hj1]; norm_num
    · simp only [hj0, hj1]; norm_num
    · exact (hj1_ne (hj1.trans hj0.symm)).elim
  have hlbC01 : c01.lb = 1 / 4 := by
    change ‖B01.lower‖ ^ 2 = 1 / 4; rw [hN2, hB01_lo, hB01_lo]
    rcases fin2_cases ((root.longestEdgeBisect h2).1.longestEdgeIndex h2) with hj1 | hj1 <;>
      simp only [hj1] <;> norm_num
  let state : ℕ → SBBState 2 := fun k ↦ match k with
    | 0 => ⟨[nRoot], nRoot.incumbent, 1 / 2⟩
    | 1 => ⟨[c0], c0.incumbent, 5 / 16⟩
    | _ + 2 => ⟨[], c00.incumbent, 1 / 8⟩
  let expanded : ℕ → Option (SBBNode 2) := fun k ↦ match k with
    | 0 => some nRoot | 1 => some c0 | _ + 2 => none
  let created : ℕ → List (SBBNode 2) := fun k ↦ match k with
    | 0 => [c0, c1] | 1 => [c00, c01] | _ + 2 => []
  have hNotT0 : ¬ (state 0).IsTerminated (1 / 4) := by
    rw [SBBState.isTerminated_iff_forall]; push Not
    exact ⟨nRoot, by simp [state], by dsimp [state]; linarith [hlbRoot]⟩
  have hNotT1 : ¬ (state 1).IsTerminated (1 / 4) := by
    rw [SBBState.isTerminated_iff_forall]; push Not
    exact ⟨c0, by simp [state], by dsimp [state]; linarith [hlbC0]⟩
  have hT2 : (state 2).IsTerminated (1 / 4) := Or.inl rfl
  have hInit : IsSBBInit f root (1 / 4) [nRoot] (state 0) := by
    refine ⟨⟨fun B hB ↦ ?_, fun x hx ↦ Set.mem_iUnion₂.mpr ⟨root, by simp [nRoot, mkNode], hx⟩⟩,
      by simp [nRoot, mkNode], nRoot.incumbent_mem, hfRoot.symm,
      fun n hn ↦ by simp only [List.mem_singleton] at hn; subst hn; exact hfRoot.ge,
      fun m hm ↦ hm, fun m hm ↦ Or.inl hm⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hB; subst hB; exact Subset.rfl
  have hStep : ∀ k, IsSBBStep f root split (1 / 4) (state k) (state (k + 1))
      (expanded k) (created k) := by
    intro k
    match k with
    | 0 =>
      refine ⟨fun hT ↦ (hNotT0 hT).elim, fun _ ↦ ⟨nRoot, by simp [state],
        by dsimp [state]; linarith [hlbRoot], rfl, rfl,
        by simp [created, c0, c1, nRoot, mkNode, split, List.range_succ],
        root.longestEdgeBisect_fst_subset h2 c0.incumbent_mem, hfC0.symm,
        by dsimp [state]; norm_num, fun c hc ↦ ?_, fun m hm ↦ ?_,
        fun m hm hne ↦ (hne (by simpa [state] using hm)).elim, fun c hc ↦ ?_⟩⟩
      · rcases List.mem_pair.mp hc with rfl | rfl <;> dsimp [state] <;> linarith [hfC0, hfC1]
      · simp only [state, List.mem_singleton] at hm; subst hm; exact Or.inr (by simp [created])
      · rcases List.mem_pair.mp hc with rfl | rfl
        · exact Or.inl (by simp [state])
        · right; dsimp [state]; linarith [hlbC1]
    | 1 =>
      refine ⟨fun hT ↦ (hNotT1 hT).elim, fun _ ↦ ⟨c0, by simp [state],
        by dsimp [state]; linarith [hlbC0], rfl, rfl,
        by simp [created, c00, c01, c0, mkNode, split, List.range_succ],
        root.longestEdgeBisect_fst_subset h2 (B0.longestEdgeBisect_fst_subset h2 c00.incumbent_mem),
        hfC00.symm, by dsimp [state]; norm_num, fun c hc ↦ ?_, fun m hm ↦ by simp [state] at hm,
        fun m hm hne ↦ (hne (by simpa [state] using hm)).elim, fun c hc ↦ ?_⟩⟩
      · rcases List.mem_pair.mp hc with rfl | rfl <;> dsimp [state] <;> linarith [hfC00, hfC01]
      · rcases List.mem_pair.mp hc with rfl | rfl <;> right <;> dsimp [state] <;>
          linarith [hlbC00, hlbC01]
    | k + 2 => exact ⟨fun _ ↦ ⟨rfl, rfl, rfl⟩, fun hNT ↦ (hNT hT2).elim⟩
  have hInitLB : ∀ n ∈ [nRoot], ∀ x ∈ n.box.toSet, n.lb ≤ f x := by
    intro n hn x hx; simp only [List.mem_singleton] at hn; subst hn
    exact norm_sq_lower_le (fun j ↦ by rcases fin2_cases j with rfl | rfl <;> norm_num [root]) hx
  have hCreatedLB : ∀ k, ∀ n ∈ created k, ∀ x ∈ n.box.toSet, n.lb ≤ f x := by
    intro k n hn x hx
    match k with
    | 0 =>
      rcases List.mem_pair.mp hn with rfl | rfl
      · exact norm_sq_lower_le (fun j ↦ by rw [hB0_lo j]) hx
      · exact norm_sq_lower_le (fun j ↦ by rw [hB1_lo j]; split_ifs <;> norm_num) hx
    | 1 =>
      rcases List.mem_pair.mp hn with rfl | rfl
      · exact norm_sq_lower_le (fun j ↦ by rw [hB00_lo j]) hx
      · exact norm_sq_lower_le (fun j ↦ by rw [hB01_lo j]; split_ifs <;> norm_num) hx
    | _ + 2 => simp [created] at hn
  obtain ⟨hbp2, hopt2⟩ := sbb_soundness_exact (k := 2) hInit hStep
    (isExhaustiveSplit_longestEdgeBisect h2).1 hInitLB hCreatedLB hT2
  exact ⟨[nRoot], state, expanded, created, hInit, hStep, hNotT0, hNotT1, hT2, hbp2, hopt2⟩

end Witnesses

end PaperLib.Optimization

end
