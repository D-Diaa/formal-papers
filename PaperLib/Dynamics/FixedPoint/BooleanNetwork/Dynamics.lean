module

public import PaperLib.Dynamics.FixedPoint.BooleanNetwork.Schedule

/-!
# Update Graphs, Monotonicity, DAG Convergence, and Positive Cycles

This module develops the four classical dynamical theorems linking Boolean network update schedules
and signed/unsigned interaction graphs on arbitrary and finite node types `V`:

1. **Update labels and update graphs**: `PaperLib.Dynamics.UpdateLabel`,
   `PaperLib.Dynamics.PeriodicSchedule.updateLabel`, and `PaperLib.Dynamics.UpdateGraphEq`, with
   monotonicity, reflexivity, symmetry, and transitivity.
2. **Aracena's update-graph invariance theorem**: the prefix-evaluation formula
   `PaperLib.Dynamics.PeriodicSchedule.globalTransition_blockSequential_apply` on arbitrary node
   types `V`, and global transition equality
   `PaperLib.Dynamics.globalTransition_eq_of_updateGraphEq` and
   `PaperLib.Dynamics.ThresholdNetwork.globalTransition_eq_of_updateGraphEq` for
   block-sequential schedules sharing the same update graph on `dependencyDigraph f` or
   `N.interactionDigraph`.
3. **Goles–Martínez fixed-point theorem**: monotonicity of fixed points
   `PaperLib.Dynamics.isFixedPt_globalTransition_of_isFixedPt` for arbitrary periodic schedules,
   exact fixed-point invariance
   `PaperLib.Dynamics.isFixedPt_globalTransition_iff_of_isBlockSequential` for block-sequential
   schedules on arbitrary node types, and a three-node positive-cycle witness
   `PaperLib.Dynamics.exists_fin_three_fair_fixed_not_parallel_fixed` showing strict failure for
   non-sequential fair schedules (`2` parallel fixed points vs `4` under
   `[{1, 2}, {0, 2}, {0, 1}]`).
4. **Robert's DAG unique-attractor theorem and fairness sharpness**: unique fixed point
   `PaperLib.Dynamics.existsUnique_isFixedPt_of_isAcyclic`, global finite-time convergence
   `PaperLib.Dynamics.iterate_globalTransition_eq_of_isAcyclic` in `Fintype.card V` steps, unique
   fixed point of `δ.globalTransition f`, elimination of nontrivial periodic orbits
   `PaperLib.Dynamics.isPeriodicPt_eq_of_isAcyclic`, threshold specializations under
   `N.interactionDigraph.IsAcyclic`, and the two-node non-fair sharpness witness
   `PaperLib.Dynamics.exists_fin_two_threshold_acyclic_not_isFair_two_fixed`.
5. **Thomas's positive-cycle theorem and schedule-family sharpness**: existence of a simple positive
   cycle in `signedInteractionGraph f` from two distinct fixed points
   (`PaperLib.Dynamics.hasPositiveCycle_of_two_fixedPoints`), block-sequential and threshold forms,
   and sharpness witnesses on `Fin 2` (general fair schedules) and `Fin 5` (block-parallel
   schedules) showing multistationarity without positive cycles outside block-sequential schedules.

## Main declarations

- `PaperLib.Dynamics.UpdateLabel`, `PaperLib.Dynamics.PeriodicSchedule.updateLabel`,
  `PaperLib.Dynamics.UpdateGraphEq`
- `PaperLib.Dynamics.PeriodicSchedule.globalTransition_blockSequential_apply`,
  `PaperLib.Dynamics.globalTransition_eq_of_updateGraphEq`,
  `PaperLib.Dynamics.ThresholdNetwork.globalTransition_eq_of_updateGraphEq`
- `PaperLib.Dynamics.isFixedPt_globalTransition_of_isFixedPt`,
  `PaperLib.Dynamics.isFixedPt_globalTransition_iff_of_isBlockSequential`,
  `PaperLib.Dynamics.exists_fin_three_fair_fixed_not_parallel_fixed`
- `PaperLib.Dynamics.existsUnique_isFixedPt_of_isAcyclic`,
  `PaperLib.Dynamics.iterate_globalTransition_eq_of_isAcyclic`,
  `PaperLib.Dynamics.existsUnique_isFixedPt_globalTransition_of_isAcyclic`,
  `PaperLib.Dynamics.isPeriodicPt_eq_of_isAcyclic`,
  `PaperLib.Dynamics.ThresholdNetwork.existsUnique_isFixedPt_of_isAcyclic`,
  `PaperLib.Dynamics.ThresholdNetwork.iterate_globalTransition_eq_of_isAcyclic`,
  `PaperLib.Dynamics.ThresholdNetwork.existsUnique_isFixedPt_globalTransition_of_isAcyclic`,
  `PaperLib.Dynamics.ThresholdNetwork.isPeriodicPt_eq_of_isAcyclic`,
  `PaperLib.Dynamics.exists_fin_two_threshold_acyclic_not_isFair_two_fixed`
- `PaperLib.Dynamics.hasPositiveCycle_of_two_fixedPoints`,
  `PaperLib.Dynamics.hasPositiveCycle_of_two_fixedPoints_blockSequential`,
  `PaperLib.Dynamics.ThresholdNetwork.hasPositiveCycle_of_two_fixedPoints`,
  `PaperLib.Dynamics.ThresholdNetwork.hasPositiveCycle_of_two_fixedPoints_blockSequential`,
  `PaperLib.Dynamics.exists_fin_two_threshold_neg_cycle_no_pos_fair_four_fixed`,
  `PaperLib.Dynamics.exists_fin_five_threshold_neg_cycle_no_pos_blockParallel_two_fixed`

## References

- F. Robert, *Discrete Iterations*, Springer Berlin Heidelberg, 1986.
  DOI: `10.1007/978-3-642-61607-5`.
- R. Thomas, *Logical analysis of systems comprising feedback loops*,
  Journal of Theoretical Biology 73 (1978), no. 4, 631–656.
  DOI: `10.1016/0022-5193(78)90127-3`.
- J. Aracena, *Maximum Number of Fixed Points in Regulatory Boolean Networks*,
  Bulletin of Mathematical Biology 70 (2008), no. 5, 1398–1409.
  DOI: `10.1007/s11538-008-9304-7`.
- É. Remy, P. Ruet, and D. Thieffry, *Graphic requirements for multistability and attractive cycles
  in a Boolean dynamical framework*, Advances in Applied Mathematics 41 (2008), no. 3, 335–350.
  DOI: `10.1016/j.aam.2007.11.003`.
- E. Goles and M. Noual, *Block-sequential update schedules and Boolean automata circuits*,
  Discrete Mathematics & Theoretical Computer Science (2010).
  DOI: `10.46298/dmtcs.2762`.
- J. Aracena, J. Demongeot, E. Fanchon, and M. Montalva, *On the number of different dynamics in
  Boolean networks with deterministic update schedules*,
  Mathematical Biosciences 242 (2013), no. 2, 188–194.
  DOI: `10.1016/j.mbs.2013.01.007`.
-/

public section

namespace PaperLib.Dynamics

/-! ### Update Labels and Update Graphs -/

section UpdateGraph

/-- The two-element label type for arcs `(i, j)` of an update graph, distinguishing `.lt`
(`τ_δ(i) < τ_δ(j)`) from `.geq` (`τ_δ(i) ≥ τ_δ(j)`). -/
inductive UpdateLabel : Type
  | lt
  | geq
  deriving DecidableEq, Repr

namespace UpdateLabel

/-- Default update label `.lt`. -/
instance : Inhabited UpdateLabel := ⟨.lt⟩

/-- Finite type instance enumerating `.lt` and `.geq`. -/
instance : Fintype UpdateLabel where
  elems := {.lt, .geq}
  complete s := by cases s <;> simp

/-- `UpdateLabel` is nontrivial since `.lt ≠ .geq`. -/
@[expose]
instance : Nontrivial UpdateLabel :=
  ⟨⟨.lt, .geq, UpdateLabel.noConfusion⟩⟩

end UpdateLabel

namespace PeriodicSchedule

/-- The update label of an arc `(i, j)` under a block-sequential schedule `δ`, equal to `.lt` when
`δ.blockIdx hδ i < δ.blockIdx hδ j` and `.geq` otherwise. -/
@[expose]
noncomputable def updateLabel {V : Type*} (δ : PeriodicSchedule V) (hδ : δ.IsBlockSequential)
    (i j : V) : UpdateLabel :=
  if δ.blockIdx hδ i < δ.blockIdx hδ j then .lt else .geq

/-- `δ.updateLabel hδ i j = .lt` if and only if `δ.blockIdx hδ i < δ.blockIdx hδ j`. -/
@[simp, grind =]
theorem updateLabel_eq_lt_iff {V : Type*} (δ : PeriodicSchedule V) (hδ : δ.IsBlockSequential)
    (i j : V) :
    δ.updateLabel hδ i j = .lt ↔ δ.blockIdx hδ i < δ.blockIdx hδ j := by
  rw [updateLabel]
  split_ifs with h <;> simp [h]

/-- `δ.updateLabel hδ i j = .geq` if and only if `δ.blockIdx hδ j ≤ δ.blockIdx hδ i`. -/
@[simp, grind =]
theorem updateLabel_eq_geq_iff {V : Type*} (δ : PeriodicSchedule V) (hδ : δ.IsBlockSequential)
    (i j : V) :
    δ.updateLabel hδ i j = .geq ↔ δ.blockIdx hδ j ≤ δ.blockIdx hδ i := by
  rw [updateLabel]
  split_ifs with h
  · exact ⟨fun hc ↦ False.elim hc, fun hle ↦ absurd h (not_lt_of_ge hle)⟩
  · exact ⟨fun _ ↦ Nat.le_of_not_lt h, fun _ ↦ rfl⟩

end PeriodicSchedule

/-- Two block-sequential schedules `δ₁` and `δ₂` have equal update graphs relative to `D` if
every arc `D.Adj i j` receives the same `UpdateLabel` under `δ₁` and `δ₂`. -/
@[expose]
def UpdateGraphEq {V : Type*} (D : Digraph V) (δ₁ δ₂ : PeriodicSchedule V)
    (h₁ : δ₁.IsBlockSequential) (h₂ : δ₂.IsBlockSequential) : Prop :=
  ∀ ⦃i j : V⦄, D.Adj i j → δ₁.updateLabel h₁ i j = δ₂.updateLabel h₂ i j

/-- Characterization of `PaperLib.Dynamics.UpdateGraphEq` in terms of arc-wise update-label
agreement. -/
theorem updateGraphEq_iff {V : Type*} {D : Digraph V} {δ₁ δ₂ : PeriodicSchedule V}
    {h₁ : δ₁.IsBlockSequential} {h₂ : δ₂.IsBlockSequential} :
    UpdateGraphEq D δ₁ δ₂ h₁ h₂ ↔
      ∀ ⦃i j : V⦄, D.Adj i j → δ₁.updateLabel h₁ i j = δ₂.updateLabel h₂ i j :=
  Iff.rfl

/-- Equality of update graphs passes downward to spanning subdigraphs `D₁ ≤ D₂`. -/
theorem UpdateGraphEq.mono {V : Type*} {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    {δ₁ δ₂ : PeriodicSchedule V} {h₁ : δ₁.IsBlockSequential} {h₂ : δ₂.IsBlockSequential}
    (h : UpdateGraphEq D₂ δ₁ δ₂ h₁ h₂) : UpdateGraphEq D₁ δ₁ δ₂ h₁ h₂ :=
  fun _ _ hij ↦ h (hle hij)

/-- Every block-sequential schedule has the same update graph as itself on any digraph `D`. -/
theorem UpdateGraphEq.refl {V : Type*} (D : Digraph V) (δ : PeriodicSchedule V)
    (h : δ.IsBlockSequential) : UpdateGraphEq D δ δ h h :=
  fun _ _ _ ↦ rfl

/-- Equality of update graphs is symmetric. -/
theorem UpdateGraphEq.symm {V : Type*} {D : Digraph V} {δ₁ δ₂ : PeriodicSchedule V}
    {h₁ : δ₁.IsBlockSequential} {h₂ : δ₂.IsBlockSequential}
    (h : UpdateGraphEq D δ₁ δ₂ h₁ h₂) : UpdateGraphEq D δ₂ δ₁ h₂ h₁ :=
  fun _ _ hij ↦ (h hij).symm

/-- Equality of update graphs is transitive. -/
theorem UpdateGraphEq.trans {V : Type*} {D : Digraph V} {δ₁ δ₂ δ₃ : PeriodicSchedule V}
    {h₁ : δ₁.IsBlockSequential} {h₂ : δ₂.IsBlockSequential} {h₃ : δ₃.IsBlockSequential}
    (h₁₂ : UpdateGraphEq D δ₁ δ₂ h₁ h₂) (h₂₃ : UpdateGraphEq D δ₂ δ₃ h₂ h₃) :
    UpdateGraphEq D δ₁ δ₃ h₁ h₃ :=
  fun _ _ hij ↦ (h₁₂ hij).trans (h₂₃ hij)

end UpdateGraph

/-! ### Aracena's Update-Graph Invariance Theorem -/

section Aracena

private lemma prefixFoldl_succ {V : Type*} (δ : PeriodicSchedule V) (hδ : δ.IsBlockSequential)
    (f : (V → Bool) → (V → Bool)) (x : V → Bool) {k : ℕ} (hk : k < δ.blocks.length) (i : V) :
    ((δ.blocks.take (k + 1)).foldl (fun acc B ↦ updateBlock f B acc) x) i =
      if δ.blockIdx hδ i = k then
        f ((δ.blocks.take k).foldl (fun acc B ↦ updateBlock f B acc) x) i
      else
        ((δ.blocks.take k).foldl (fun acc B ↦ updateBlock f B acc) x) i := by
  have htake : δ.blocks.take (k + 1) = δ.blocks.take k ++ [δ.blocks[k]'hk] :=
    List.take_add_one.trans (by simp [hk])
  rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
  split_ifs with hidx
  · exact updateBlock_of_mem ((δ.blockIdx_eq_iff hδ hk).mpr hidx)
  · exact updateBlock_of_notMem (mt (δ.blockIdx_eq_iff hδ hk).mp hidx)

private lemma prefixFoldl_eq_init_of_le {V : Type*} (δ : PeriodicSchedule V)
    (hδ : δ.IsBlockSequential) (f : (V → Bool) → (V → Bool)) (x : V → Bool) :
    ∀ k : ℕ, k ≤ δ.blocks.length → ∀ i : V, k ≤ δ.blockIdx hδ i →
      ((δ.blocks.take k).foldl (fun acc B ↦ updateBlock f B acc) x) i = x i
  | 0, _, _, _ => rfl
  | k + 1, hk, i, hik => by
    rw [prefixFoldl_succ δ hδ f x hk i]
    have hne : δ.blockIdx hδ i ≠ k := by omega
    simp only [hne, ↓reduceIte]
    exact prefixFoldl_eq_init_of_le δ hδ f x k (Nat.le_of_lt hk) i (by omega)

private lemma prefixFoldl_eq_of_lt_add {V : Type*} (δ : PeriodicSchedule V)
    (hδ : δ.IsBlockSequential) (f : (V → Bool) → (V → Bool)) (x : V → Bool) (k : ℕ) :
    ∀ d : ℕ, k + d ≤ δ.blocks.length → ∀ i : V, δ.blockIdx hδ i < k →
      ((δ.blocks.take (k + d)).foldl (fun acc B ↦ updateBlock f B acc) x) i =
        ((δ.blocks.take k).foldl (fun acc B ↦ updateBlock f B acc) x) i
  | 0, _, _, _ => rfl
  | d + 1, hk, i, hik => by
    have hk' : k + d < δ.blocks.length := by omega
    rw [← add_assoc, prefixFoldl_succ δ hδ f x hk' i]
    have hne : δ.blockIdx hδ i ≠ k + d := by omega
    simp only [hne, ↓reduceIte]
    exact prefixFoldl_eq_of_lt_add δ hδ f x k d hk'.le i hik

private lemma prefixFoldl_eq_globalTransition_of_lt {V : Type*} (δ : PeriodicSchedule V)
    (hδ : δ.IsBlockSequential) (f : (V → Bool) → (V → Bool)) (x : V → Bool)
    {k : ℕ} (hk : k ≤ δ.blocks.length) {i : V} (hik : δ.blockIdx hδ i < k) :
    ((δ.blocks.take k).foldl (fun acc B ↦ updateBlock f B acc) x) i =
      δ.globalTransition f x i := by
  have h1 : ((δ.blocks.take k).foldl (fun acc B ↦ updateBlock f B acc) x) i =
      ((δ.blocks.take (δ.blockIdx hδ i + 1)).foldl (fun acc B ↦ updateBlock f B acc) x) i := by
    have hk_eq : k = (δ.blockIdx hδ i + 1) + (k - (δ.blockIdx hδ i + 1)) := by omega
    rw [hk_eq]
    exact prefixFoldl_eq_of_lt_add δ hδ f x (δ.blockIdx hδ i + 1) (k - (δ.blockIdx hδ i + 1))
      (by omega) i (by omega)
  have h2 : δ.globalTransition f x i =
      ((δ.blocks.take (δ.blockIdx hδ i + 1)).foldl (fun acc B ↦ updateBlock f B acc) x) i := by
    have hlen_eq : δ.blocks.length =
        (δ.blockIdx hδ i + 1) + (δ.blocks.length - (δ.blockIdx hδ i + 1)) := by
      have := δ.blockIdx_lt hδ i
      omega
    have hgt : δ.globalTransition f x =
        (δ.blocks.take δ.blocks.length).foldl (fun acc B ↦ updateBlock f B acc) x := by
      rw [List.take_length]
      exact δ.globalTransition_apply f x
    rw [hgt, hlen_eq]
    exact prefixFoldl_eq_of_lt_add δ hδ f x (δ.blockIdx hδ i + 1)
      (δ.blocks.length - (δ.blockIdx hδ i + 1)) (by omega) i (by omega)
  exact h1.trans h2.symm

/-- Coordinate evaluation formula for a block-sequential global transition on an arbitrary (possibly
infinite) node type `V`: each coordinate `j` is updated using `δ.globalTransition f x i` at nodes
`i` with strictly smaller block index and the initial value `x i` at all remaining nodes. -/
theorem PeriodicSchedule.globalTransition_blockSequential_apply {V : Type*}
    (δ : PeriodicSchedule V) (hδ : δ.IsBlockSequential)
    (f : (V → Bool) → (V → Bool)) (x : V → Bool) (j : V) :
    δ.globalTransition f x j =
      f (fun i ↦
        if δ.blockIdx hδ i < δ.blockIdx hδ j then δ.globalTransition f x i else x i) j := by
  let k := δ.blockIdx hδ j
  have hk_lt : k < δ.blocks.length := δ.blockIdx_lt hδ j
  have hlhs : δ.globalTransition f x j =
      ((δ.blocks.take (k + 1)).foldl (fun acc B ↦ updateBlock f B acc) x) j :=
    (prefixFoldl_eq_globalTransition_of_lt δ hδ f x hk_lt (by omega : δ.blockIdx hδ j < k + 1)).symm
  rw [hlhs, prefixFoldl_succ δ hδ f x hk_lt j]
  change (if k = k then _ else _) = _
  simp only [↓reduceIte]
  congr 1
  funext i
  split_ifs with hlt
  · exact prefixFoldl_eq_globalTransition_of_lt δ hδ f x hk_lt.le hlt
  · exact prefixFoldl_eq_init_of_le δ hδ f x k hk_lt.le i (Nat.le_of_not_lt hlt)

/-- **Aracena's update-graph invariance theorem**: two block-sequential schedules on a finite node
type `V` inducing the same update graph relative to `dependencyDigraph f` induce the same global
transition map on `V → Bool`. -/
theorem globalTransition_eq_of_updateGraphEq {V : Type*} [Finite V]
    {f : (V → Bool) → (V → Bool)} {δ₁ δ₂ : PeriodicSchedule V}
    {h₁ : δ₁.IsBlockSequential} {h₂ : δ₂.IsBlockSequential}
    (heq : UpdateGraphEq (dependencyDigraph f) δ₁ δ₂ h₁ h₂) :
    δ₁.globalTransition f = δ₂.globalTransition f := by
  funext x j
  have hmain : ∀ n : ℕ, ∀ v : V, δ₁.blockIdx h₁ v = n →
      δ₁.globalTransition f x v = δ₂.globalTransition f x v := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv
      rw [δ₁.globalTransition_blockSequential_apply h₁ f x v,
        δ₂.globalTransition_blockSequential_apply h₂ f x v]
      refine eval_eq_of_not_dependsOn fun i hij ↦ ?_
      have hlab : δ₁.updateLabel h₁ i v = δ₂.updateLabel h₂ i v :=
        heq ((dependencyDigraph_adj f i v).mpr hij)
      have hlt_iff : δ₁.blockIdx h₁ i < δ₁.blockIdx h₁ v ↔
          δ₂.blockIdx h₂ i < δ₂.blockIdx h₂ v := by
        rw [← PeriodicSchedule.updateLabel_eq_lt_iff, ← PeriodicSchedule.updateLabel_eq_lt_iff,
          hlab]
      by_cases hlt : δ₁.blockIdx h₁ i < δ₁.blockIdx h₁ v
      · have hlt₂ : δ₂.blockIdx h₂ i < δ₂.blockIdx h₂ v := hlt_iff.mp hlt
        simp only [hlt, ↓reduceIte, hlt₂]
        exact ih (δ₁.blockIdx h₁ i) (hv ▸ hlt) i rfl
      · have hlt₂ : ¬ δ₂.blockIdx h₂ i < δ₂.blockIdx h₂ v := mt hlt_iff.mpr hlt
        simp only [hlt, ↓reduceIte, hlt₂]
  exact hmain (δ₁.blockIdx h₁ j) j rfl

/-- **Aracena's update-graph invariance theorem (threshold networks)**: two block-sequential
schedules on a finite node type `V` inducing the same update graph relative to
`N.interactionDigraph` induce the same global transition map `δ.globalTransition N.eval`. -/
theorem ThresholdNetwork.globalTransition_eq_of_updateGraphEq {V : Type*} [Fintype V]
    (N : ThresholdNetwork V) {δ₁ δ₂ : PeriodicSchedule V}
    {h₁ : δ₁.IsBlockSequential} {h₂ : δ₂.IsBlockSequential}
    (heq : UpdateGraphEq N.interactionDigraph δ₁ δ₂ h₁ h₂) :
    δ₁.globalTransition N.eval = δ₂.globalTransition N.eval :=
  PaperLib.Dynamics.globalTransition_eq_of_updateGraphEq (heq.mono N.dependencyDigraph_le)

end Aracena

/-! ### Goles–Martínez Fixed-Point Theorem -/

section GolesMartinez

/-- Every fixed point of `f` is also a fixed point of `δ.globalTransition f` for any periodic
update schedule `δ`. -/
theorem isFixedPt_globalTransition_of_isFixedPt {V : Type*}
    {f : (V → Bool) → (V → Bool)} (δ : PeriodicSchedule V) {x : V → Bool}
    (hx : Function.IsFixedPt f x) : Function.IsFixedPt (δ.globalTransition f) x :=
  δ.globalTransition_eq_self_of_fixed hx

/-- **Goles–Martínez fixed-point theorem**: on an arbitrary node type `V`, a configuration `x` is
fixed by the global transition of a block-sequential schedule `δ` if and only if it is fixed by
`f`. -/
theorem isFixedPt_globalTransition_iff_of_isBlockSequential {V : Type*}
    {f : (V → Bool) → (V → Bool)} {δ : PeriodicSchedule V} (hδ : δ.IsBlockSequential)
    {x : V → Bool} :
    Function.IsFixedPt (δ.globalTransition f) x ↔ Function.IsFixedPt f x := by
  refine ⟨fun hfix ↦ ?_, isFixedPt_globalTransition_of_isFixedPt δ⟩
  funext j
  have hstep := δ.globalTransition_blockSequential_apply hδ f x j
  have hcongr : (fun i ↦ if δ.blockIdx hδ i < δ.blockIdx hδ j then
      δ.globalTransition f x i else x i) = x := by
    funext i
    split_ifs with hlt
    · exact congrFun hfix i
    · rfl
  rw [hcongr] at hstep
  exact hstep.symm.trans (congrFun hfix j)

private lemma updateBlock_eq_ite {V : Type*} [DecidableEq V]
    (f : (V → Bool) → (V → Bool)) (B : Finset V) (x : V → Bool) :
    updateBlock f B x = fun i ↦ if i ∈ B then f x i else x i := by
  funext i
  by_cases hi : i ∈ B
  · simp [hi]
  · simp [hi]

private lemma list_prod_eq_pos_of_forall_pos {ss : List InteractionSign}
    (h : ∀ s ∈ ss, s = .pos) : ss.prod = .pos := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have hs : s = .pos := h s (by simp)
    have hss : ss.prod = .pos := ih fun t ht ↦ h t (by simp [ht])
    simp [hs, hss]

/-- Witness on `Fin 3` separating fair schedules from block-sequential schedules with respect to
fixed-point preservation: the positive `3`-cycle threshold network has exactly `2` parallel fixed
points, whereas under the fair schedule `[{1, 2}, {0, 2}, {0, 1}]` it admits `4` fixed points,
including `![false, true, false]`. -/
theorem exists_fin_three_fair_fixed_not_parallel_fixed :
    ∃ (N : ThresholdNetwork (Fin 3)) (δ : PeriodicSchedule (Fin 3)) (x : Fin 3 → Bool),
      δ.IsFair ∧
        N.signedInteractionGraph.HasPositiveCycle ∧
        ¬ N.signedInteractionGraph.HasNegativeCycle ∧
        Function.IsFixedPt (δ.globalTransition N.eval) x ∧
        ¬ Function.IsFixedPt N.eval x ∧
        (Finset.univ.filter fun y : Fin 3 → Bool ↦ Function.IsFixedPt N.eval y).card = 2 ∧
        (Finset.univ.filter fun y : Fin 3 → Bool ↦
          Function.IsFixedPt (δ.globalTransition N.eval) y).card = 4 := by
  let N : ThresholdNetwork (Fin 3) :=
    { weight := fun i j ↦
        if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 2) then 1 else 0
      threshold := fun _ ↦ 1 / 2 }
  let δ : PeriodicSchedule (Fin 3) :=
    { blocks := [{1, 2}, {0, 2}, {0, 1}]
      nonempty B hB := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl | rfl <;> decide }
  have hN_eval : ∀ y : Fin 3 → Bool, N.eval y = ![y 2, y 0, y 1] := by
    intro y
    funext i
    rw [N.eval_eq_heaviside_sum]
    fin_cases i
    · cases h2 : y 2 <;> simp [N, Fin.sum_univ_three, h2]; norm_num
    · cases h0 : y 0 <;> simp [N, Fin.sum_univ_three, h0]; norm_num
    · cases h1 : y 1 <;> simp [N, Fin.sum_univ_three, h1]; norm_num
  have hfair : δ.IsFair := by
    intro v
    fin_cases v
    · exact ⟨{0, 2}, by simp [δ], by decide⟩
    · exact ⟨{1, 2}, by simp [δ], by decide⟩
    · exact ⟨{1, 2}, by simp [δ], by decide⟩
  have hpos : N.signedInteractionGraph.HasPositiveCycle := by
    refine ⟨[0, 1, 2], [.pos, .pos, .pos], ⟨by decide, by decide, rfl, fun k hk hks ↦ ?_⟩,
      by simp⟩
    match k with
    | 0 => simp [N]
    | 1 => simp [N]
    | 2 => simp [N]
    | k + 3 => simp at hk
  have hno_neg : ¬ N.signedInteractionGraph.HasNegativeCycle := by
    rintro ⟨vs, ss, hsc, hprod⟩
    have hmem : ∀ s ∈ ss, s = .pos := by
      intro s hs
      obtain ⟨k, hk, hsk⟩ := List.mem_iff_getElem.mp hs
      have hkv : k < vs.length := hsc.2.2.1 ▸ hk
      have hadj := hsc.adj hkv
      rw [hsk] at hadj
      cases hs_eq : s with
      | pos => rfl
      | neg =>
        rw [hs_eq, ThresholdNetwork.signedInteractionGraph_adj_neg] at hadj
        have hnonneg : ∀ a b : Fin 3, 0 ≤ N.weight a b := fun a b ↦ by
          dsimp [N]
          split_ifs <;> norm_num
        linarith [hnonneg (vs[(k + 1) % vs.length]'(Nat.mod_lt _ (by omega))) (vs[k]'hkv)]
    have hpos_prod := list_prod_eq_pos_of_forall_pos hmem
    rw [hpos_prod] at hprod
    exact InteractionSign.noConfusion hprod
  let g : (Fin 3 → Bool) → (Fin 3 → Bool) := fun y ↦ ![y 2, y 0, y 1]
  let gδ : (Fin 3 → Bool) → (Fin 3 → Bool) :=
    [({1, 2} : Finset (Fin 3)), {0, 2}, {0, 1}].foldl
      (fun acc B i ↦ if i ∈ B then g acc i else acc i)
  have hδ_eval : ∀ y : Fin 3 → Bool, δ.globalTransition N.eval y = gδ y := by
    intro y
    rw [δ.globalTransition_apply]
    dsimp only [δ, gδ]
    simp only [List.foldl_cons, List.foldl_nil, updateBlock_eq_ite, hN_eval]
    rfl
  have hx_fix : Function.IsFixedPt (δ.globalTransition N.eval) ![false, true, false] := by
    change δ.globalTransition N.eval ![false, true, false] = ![false, true, false]
    rw [hδ_eval]
    decide
  have hx_not_fix : ¬ Function.IsFixedPt N.eval ![false, true, false] := by
    change N.eval ![false, true, false] ≠ ![false, true, false]
    rw [hN_eval]
    decide
  have hcard_par :
      (Finset.univ.filter fun y : Fin 3 → Bool ↦ Function.IsFixedPt N.eval y).card = 2 := by
    have hset : (Finset.univ.filter fun y : Fin 3 → Bool ↦ Function.IsFixedPt N.eval y) =
        {![false, false, false], ![true, true, true]} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      have hy : y = ![y 0, y 1, y 2] := by ext i; fin_cases i <;> rfl
      change N.eval y = y ↔ _
      rw [hN_eval, hy]
      cases h0 : y 0 <;> cases h1 : y 1 <;> cases h2 : y 2 <;> decide
    rw [hset]
    decide
  have hcard_δ :
      (Finset.univ.filter fun y : Fin 3 → Bool ↦
        Function.IsFixedPt (δ.globalTransition N.eval) y).card = 4 := by
    have hset : (Finset.univ.filter fun y : Fin 3 → Bool ↦
          Function.IsFixedPt (δ.globalTransition N.eval) y) =
        {![false, false, false], ![false, true, false],
          ![true, false, true], ![true, true, true]} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      have hy : y = ![y 0, y 1, y 2] := by ext i; fin_cases i <;> rfl
      change δ.globalTransition N.eval y = y ↔ _
      rw [hδ_eval, hy]
      cases h0 : y 0 <;> cases h1 : y 1 <;> cases h2 : y 2 <;> decide
    rw [hset]
    decide
  exact ⟨N, δ, ![false, true, false], hfair, hpos, hno_neg, hx_fix, hx_not_fix,
    hcard_par, hcard_δ⟩

end GolesMartinez

/-! ### Robert's DAG Unique-Attractor Theorem and Fairness Sharpness -/

section RobertDAG

private noncomputable def dagPrefix {V : Type*} [DecidableEq V]
    (f : (V → Bool) → (V → Bool)) (n : ℕ) (σ : V ≃ Fin n) : ℕ → (V → Bool)
  | 0 => fun _ ↦ false
  | k + 1 =>
    if hk : k < n then
      let v := σ.symm ⟨k, hk⟩
      Function.update (dagPrefix f n σ k) v (f (dagPrefix f n σ k) v)
    else
      dagPrefix f n σ k

private lemma dagPrefix_eq_of_lt_add {V : Type*} [DecidableEq V]
    (f : (V → Bool) → (V → Bool)) (n : ℕ) (σ : V ≃ Fin n) (k : ℕ) :
    ∀ d : ℕ, ∀ u : V, (σ u : ℕ) < k → dagPrefix f n σ (k + d) u = dagPrefix f n σ k u
  | 0, _, _ => rfl
  | d + 1, u, hu => by
    rw [← add_assoc]
    dsimp only [dagPrefix]
    split_ifs with hk
    · have hne : u ≠ σ.symm ⟨k + d, hk⟩ := by
        intro heq
        have hval : (σ u : ℕ) = k + d := by
          rw [heq]
          simp
        omega
      rw [Function.update_of_ne hne]
      exact dagPrefix_eq_of_lt_add f n σ k d u hu
    · exact dagPrefix_eq_of_lt_add f n σ k d u hu

private lemma dagPrefix_fixed {V : Type*} [Finite V] [DecidableEq V]
    {f : (V → Bool) → (V → Bool)} {D : Digraph V} (hle : dependencyDigraph f ≤ D)
    {n : ℕ} (σ : V ≃ Fin n) (hσ : ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v) :
    Function.IsFixedPt f (dagPrefix f n σ n) := by
  let xStar := dagPrefix f n σ n
  funext v
  let k : ℕ := (σ v : ℕ)
  have hk_lt : k < n := (σ v).isLt
  have h1 : xStar v = dagPrefix f n σ (k + 1) v := by
    have hstep := dagPrefix_eq_of_lt_add f n σ (k + 1) (n - (k + 1)) v (by omega)
    rw [show (k + 1) + (n - (k + 1)) = n by omega] at hstep
    exact hstep
  have h2 : dagPrefix f n σ (k + 1) v = f (dagPrefix f n σ k) v := by
    dsimp only [dagPrefix]
    simp only [hk_lt, ↓reduceDIte]
    have hsymm : σ.symm ⟨k, hk_lt⟩ = v := by
      apply σ.injective
      ext
      simp [k]
    rw [hsymm, Function.update_self]
  have h3 : f (dagPrefix f n σ k) v = f xStar v := by
    refine eval_eq_of_not_dependsOn fun i hij ↦ ?_
    have hadj : D.Adj i v := hle ((dependencyDigraph_adj f i v).mpr hij)
    have hlt : (σ i : ℕ) < k := hσ hadj
    have hstep := dagPrefix_eq_of_lt_add f n σ k (n - k) i hlt
    rw [show k + (n - k) = n by omega] at hstep
    exact hstep.symm
  exact (h1.trans (h2.trans h3)).symm

/-- **Robert's DAG unique fixed-point theorem**: if `dependencyDigraph f ≤ D` for an acyclic digraph
`D` on a finite node type `V`, then `f` has a unique fixed point in `V → Bool`. -/
theorem existsUnique_isFixedPt_of_isAcyclic {V : Type*} [Finite V]
    {f : (V → Bool) → (V → Bool)} {D : Digraph V} (hD : D.IsAcyclic)
    (hle : dependencyDigraph f ≤ D) :
    ∃! xStar : V → Bool, Function.IsFixedPt f xStar := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hD
  refine ⟨dagPrefix f (Fintype.card V) σ (Fintype.card V), dagPrefix_fixed hle σ hσ, ?_⟩
  intro y hy
  have huniq : ∀ k : ℕ, ∀ v : V, (σ v : ℕ) = k →
      y v = dagPrefix f (Fintype.card V) σ (Fintype.card V) v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hv
      have hfix := dagPrefix_fixed hle σ hσ
      rw [← congrFun hy v, ← congrFun hfix v]
      refine eval_eq_of_not_dependsOn fun i hij ↦ ?_
      have hadj : D.Adj i v := hle ((dependencyDigraph_adj f i v).mpr hij)
      have hlt : (σ i : ℕ) < k := hv ▸ hσ hadj
      exact ih (σ i : ℕ) hlt i rfl
  funext v
  exact huniq (σ v : ℕ) v rfl

private lemma updateBlock_preserves_prefix {V : Type*} [Finite V]
    {f : (V → Bool) → (V → Bool)} {D : Digraph V} (hle : dependencyDigraph f ≤ D)
    {n : ℕ} (σ : V ≃ Fin n) (hσ : ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v)
    {xStar z : V → Bool} (hxStar : Function.IsFixedPt f xStar) {m : ℕ}
    (hz : ∀ v : V, (σ v : ℕ) < m → z v = xStar v) (B : Finset V) :
    ∀ v : V, (σ v : ℕ) < m → updateBlock f B z v = xStar v := by
  classical
  intro v hv
  by_cases hvB : v ∈ B
  · rw [updateBlock_of_mem hvB, ← congrFun hxStar v]
    refine eval_eq_of_not_dependsOn fun i hij ↦ ?_
    have hadj : D.Adj i v := hle ((dependencyDigraph_adj f i v).mpr hij)
    exact hz i (lt_trans (hσ hadj) hv)
  · rw [updateBlock_of_notMem hvB]
    exact hz v hv

private lemma foldl_preserves_prefix {V : Type*} [Finite V]
    {f : (V → Bool) → (V → Bool)} {D : Digraph V} (hle : dependencyDigraph f ≤ D)
    {n : ℕ} (σ : V ≃ Fin n) (hσ : ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v)
    {xStar : V → Bool} (hxStar : Function.IsFixedPt f xStar) {m : ℕ}
    (bs : List (Finset V)) {z : V → Bool}
    (hz : ∀ v : V, (σ v : ℕ) < m → z v = xStar v) :
    ∀ v : V, (σ v : ℕ) < m →
      (bs.foldl (fun acc B ↦ updateBlock f B acc) z) v = xStar v := by
  induction bs generalizing z with
  | nil => exact hz
  | cons B _bs ih =>
    exact ih (updateBlock_preserves_prefix hle σ hσ hxStar hz B)

private lemma foldl_settles_next {V : Type*} [Finite V]
    {f : (V → Bool) → (V → Bool)} {D : Digraph V} (hle : dependencyDigraph f ≤ D)
    {n : ℕ} (σ : V ≃ Fin n) (hσ : ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v)
    {xStar : V → Bool} (hxStar : Function.IsFixedPt f xStar) {k : ℕ}
    {w : V} (hw : (σ w : ℕ) = k) :
    ∀ (bs : List (Finset V)) (z : V → Bool),
      (∀ v : V, (σ v : ℕ) < k → z v = xStar v) →
      (∃ B ∈ bs, w ∈ B) →
      (bs.foldl (fun acc B ↦ updateBlock f B acc) z) w = xStar w
  | [], _, _, hmem => by
    obtain ⟨_, hB, _⟩ := hmem
    cases hB
  | B :: bs, z, hz, hmem => by
    classical
    let z' := updateBlock f B z
    have hz' : ∀ v : V, (σ v : ℕ) < k → z' v = xStar v :=
      updateBlock_preserves_prefix hle σ hσ hxStar hz B
    by_cases hwB : w ∈ B
    · have hw' : z' w = xStar w := by
        dsimp only [z']
        rw [updateBlock_of_mem hwB, ← congrFun hxStar w]
        refine eval_eq_of_not_dependsOn fun i hij ↦ ?_
        have hadj : D.Adj i w := hle ((dependencyDigraph_adj f i w).mpr hij)
        exact hz i (hw ▸ hσ hadj)
      have hz'_succ : ∀ v : V, (σ v : ℕ) < k + 1 → z' v = xStar v := by
        intro v hv
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | heq
        · exact hz' v hlt
        · have hveq : v = w := σ.injective (Fin.ext (heq.trans hw.symm))
          rw [hveq, hw']
      exact foldl_preserves_prefix hle σ hσ hxStar bs hz'_succ w (by omega)
    · have hmem' : ∃ B' ∈ bs, w ∈ B' := by
        obtain ⟨B', hB', hwB'⟩ := hmem
        simp only [List.mem_cons] at hB'
        rcases hB' with rfl | hB's
        · exact absurd hwB' hwB
        · exact ⟨B', hB's, hwB'⟩
      exact foldl_settles_next hle σ hσ hxStar hw bs z' hz' hmem'

/-- **Robert's DAG finite-time convergence theorem**: under any fair periodic schedule `δ` on a
finite node type `V` whose dependency digraph is contained in an acyclic digraph `D`, every
configuration reaches the unique fixed point `xStar` of `f` in at most `Fintype.card V` periods. -/
theorem iterate_globalTransition_eq_of_isAcyclic {V : Type*} [Fintype V]
    {f : (V → Bool) → (V → Bool)} {D : Digraph V} (hD : D.IsAcyclic)
    (hle : dependencyDigraph f ≤ D) {δ : PeriodicSchedule V} (hfair : δ.IsFair)
    {xStar : V → Bool} (hxStar : Function.IsFixedPt f xStar) (x : V → Bool) :
    ((δ.globalTransition f)^[Fintype.card V]) x = xStar := by
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hD
  have hprefix : ∀ k : ℕ, ∀ v : V, (σ v : ℕ) < k →
      (((δ.globalTransition f)^[k]) x) v = xStar v := by
    intro k
    induction k with
    | zero =>
      intro v hv
      omega
    | succ k ih =>
      intro v hv
      rw [Function.iterate_succ_apply']
      rw [δ.globalTransition_apply f (((δ.globalTransition f)^[k]) x)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | heq
      · exact foldl_preserves_prefix hle σ hσ hxStar δ.blocks ih v hlt
      · exact foldl_settles_next hle σ hσ hxStar heq δ.blocks
          (((δ.globalTransition f)^[k]) x) ih (hfair v)
  funext v
  exact hprefix (Fintype.card V) v (σ v).isLt

/-- **Robert's DAG unique fixed-point theorem (fair schedules)**: under any fair periodic schedule
`δ`, `δ.globalTransition f` has a unique fixed point whenever `dependencyDigraph f ≤ D` for an
acyclic digraph `D`. -/
theorem existsUnique_isFixedPt_globalTransition_of_isAcyclic {V : Type*} [Finite V]
    {f : (V → Bool) → (V → Bool)} {D : Digraph V} (hD : D.IsAcyclic)
    (hle : dependencyDigraph f ≤ D) {δ : PeriodicSchedule V} (hfair : δ.IsFair) :
    ∃! xStar : V → Bool, Function.IsFixedPt (δ.globalTransition f) xStar := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨xStar, hxStar, -⟩ := existsUnique_isFixedPt_of_isAcyclic hD hle
  refine ⟨xStar, isFixedPt_globalTransition_of_isFixedPt δ hxStar, fun y hy ↦ ?_⟩
  have hiter : ((δ.globalTransition f)^[Fintype.card V]) y = y := (hy.iterate (Fintype.card V)).eq
  rw [← hiter]
  exact iterate_globalTransition_eq_of_isAcyclic hD hle hfair hxStar y

/-- **Robert's DAG unique-attractor theorem**: every periodic point of `δ.globalTransition f` of
positive period equals the unique fixed point `xStar` of `f` whenever `δ` is fair and
`dependencyDigraph f ≤ D` for an acyclic digraph `D`. -/
theorem isPeriodicPt_eq_of_isAcyclic {V : Type*} [Finite V]
    {f : (V → Bool) → (V → Bool)} {D : Digraph V} (hD : D.IsAcyclic)
    (hle : dependencyDigraph f ≤ D) {δ : PeriodicSchedule V} (hfair : δ.IsFair)
    {xStar : V → Bool} (hxStar : Function.IsFixedPt f xStar) {p : ℕ} {x : V → Bool}
    (hper : Function.IsPeriodicPt (δ.globalTransition f) p x) (hp : 0 < p) :
    x = xStar := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hfix : ((δ.globalTransition f)^[(q + 1) * Fintype.card V]) x = x := by
    rw [Function.iterate_mul]
    exact (Function.IsFixedPt.iterate hper (Fintype.card V)).eq
  have hconv : ((δ.globalTransition f)^[(q + 1) * Fintype.card V]) x = xStar := by
    rw [Nat.succ_mul, add_comm, Function.iterate_add_apply]
    exact iterate_globalTransition_eq_of_isAcyclic hD hle hfair hxStar _
  exact hfix.symm.trans hconv

/-- **Robert's DAG unique fixed-point theorem (threshold networks)**: if `N.interactionDigraph` is
acyclic, then `N.eval` has a unique fixed point. -/
theorem ThresholdNetwork.existsUnique_isFixedPt_of_isAcyclic {V : Type*} [Fintype V]
    (N : ThresholdNetwork V) (hD : N.interactionDigraph.IsAcyclic) :
    ∃! xStar : V → Bool, Function.IsFixedPt N.eval xStar :=
  PaperLib.Dynamics.existsUnique_isFixedPt_of_isAcyclic hD N.dependencyDigraph_le

/-- **Robert's DAG finite-time convergence theorem (threshold networks)**: under any fair schedule
`δ`, every configuration converges in `Fintype.card V` periods to the unique fixed point `xStar`
when `N.interactionDigraph` is acyclic. -/
theorem ThresholdNetwork.iterate_globalTransition_eq_of_isAcyclic {V : Type*} [Fintype V]
    (N : ThresholdNetwork V) (hD : N.interactionDigraph.IsAcyclic) {δ : PeriodicSchedule V}
    (hfair : δ.IsFair) {xStar : V → Bool} (hxStar : Function.IsFixedPt N.eval xStar)
    (x : V → Bool) :
    ((δ.globalTransition N.eval)^[Fintype.card V]) x = xStar :=
  PaperLib.Dynamics.iterate_globalTransition_eq_of_isAcyclic
    hD N.dependencyDigraph_le hfair hxStar x

/-- **Robert's DAG unique fixed-point theorem (threshold networks, fair schedules)**: under any fair
schedule `δ`, `δ.globalTransition N.eval` has a unique fixed point whenever `N.interactionDigraph`
is acyclic. -/
theorem ThresholdNetwork.existsUnique_isFixedPt_globalTransition_of_isAcyclic {V : Type*}
    [Fintype V] (N : ThresholdNetwork V) (hD : N.interactionDigraph.IsAcyclic)
    {δ : PeriodicSchedule V} (hfair : δ.IsFair) :
    ∃! xStar : V → Bool, Function.IsFixedPt (δ.globalTransition N.eval) xStar :=
  PaperLib.Dynamics.existsUnique_isFixedPt_globalTransition_of_isAcyclic
    hD N.dependencyDigraph_le hfair

/-- **Robert's DAG unique-attractor theorem (threshold networks)**: every periodic point of
`δ.globalTransition N.eval` of positive period equals the unique fixed point `xStar` when
`N.interactionDigraph` is acyclic and `δ` is fair. -/
theorem ThresholdNetwork.isPeriodicPt_eq_of_isAcyclic {V : Type*} [Fintype V]
    (N : ThresholdNetwork V) (hD : N.interactionDigraph.IsAcyclic) {δ : PeriodicSchedule V}
    (hfair : δ.IsFair) {xStar : V → Bool} (hxStar : Function.IsFixedPt N.eval xStar) {p : ℕ}
    {x : V → Bool} (hper : Function.IsPeriodicPt (δ.globalTransition N.eval) p x)
    (hp : 0 < p) :
    x = xStar :=
  PaperLib.Dynamics.isPeriodicPt_eq_of_isAcyclic hD N.dependencyDigraph_le hfair hxStar hper hp

/-- Fairness sharpness witness on `Fin 2`: the acyclic threshold network `W₁₀ = 1` with threshold
`(-1/2, 1/2)` and the non-fair periodic schedule `[{1}]` admit two distinct fixed points
`![false, false]` and `![true, true]`. -/
theorem exists_fin_two_threshold_acyclic_not_isFair_two_fixed :
    ∃ (N : ThresholdNetwork (Fin 2)) (δ : PeriodicSchedule (Fin 2)) (x y : Fin 2 → Bool),
      N.interactionDigraph.IsAcyclic ∧
        ¬ δ.IsFair ∧
        x ≠ y ∧
        Function.IsFixedPt (δ.globalTransition N.eval) x ∧
        Function.IsFixedPt (δ.globalTransition N.eval) y := by
  let N : ThresholdNetwork (Fin 2) :=
    { weight := fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
      threshold := fun i ↦ if i = 0 then -(1 / 2) else 1 / 2 }
  let δ : PeriodicSchedule (Fin 2) :=
    { blocks := [{1}]
      nonempty B hB := by
        simp only [List.mem_singleton] at hB
        subst hB
        exact ⟨1, Finset.mem_singleton_self 1⟩ }
  have hacyc : N.interactionDigraph.IsAcyclic := by
    rw [Digraph.isAcyclic_iff_exists_linearOrder]
    refine ⟨inferInstance, fun u v huv ↦ ?_⟩
    rw [ThresholdNetwork.interactionDigraph_adj] at huv
    fin_cases u <;> fin_cases v
    · exfalso; apply huv; norm_num [N]
    · decide
    · exfalso; apply huv; norm_num [N]
    · exfalso; apply huv; norm_num [N]
  have hnot_fair : ¬ δ.IsFair := by
    intro hfair
    obtain ⟨B, hB, h0B⟩ := hfair 0
    simp only [δ, List.mem_singleton] at hB
    subst hB
    exact absurd h0B (by decide)
  have hN_eval : ∀ z : Fin 2 → Bool, N.eval z = ![true, z 0] := by
    intro z
    funext i
    rw [N.eval_eq_heaviside_sum]
    fin_cases i
    · simp [N]
    · cases h0 : z 0 <;> simp [N, Fin.sum_univ_two, h0]; norm_num
  have hδ_eval : ∀ z : Fin 2 → Bool, δ.globalTransition N.eval z = ![z 0, z 0] := by
    intro z
    rw [δ.globalTransition_apply]
    dsimp only [δ]
    rw [List.foldl_cons, List.foldl_nil, updateBlock_eq_ite, hN_eval]
    funext i
    fin_cases i <;> cases h0 : z 0 <;> simp [h0]
  have hx : Function.IsFixedPt (δ.globalTransition N.eval) ![false, false] := by
    change δ.globalTransition N.eval ![false, false] = ![false, false]
    rw [hδ_eval]
    decide
  have hy : Function.IsFixedPt (δ.globalTransition N.eval) ![true, true] := by
    change δ.globalTransition N.eval ![true, true] = ![true, true]
    rw [hδ_eval]
    decide
  exact ⟨N, δ, ![false, false], ![true, true], hacyc, hnot_fair, by decide, hx, hy⟩

end RobertDAG

/-! ### Thomas's Positive-Cycle Theorem and Schedule-Family Sharpness -/

section ThomasPositiveCycle

private lemma exists_adj_of_override_subset {V : Type*} [DecidableEq V]
    {f : (V → Bool) → (V → Bool)} {x y : V → Bool}
    {Δ : Finset V} (hΔ : ∀ v, v ∈ Δ ↔ x v ≠ y v)
    (eps : V → InteractionSign) (heps : ∀ k, eps k = if y k then .pos else .neg)
    {j : V} (hj : j ∈ Δ) (hxj_fix : f x j = x j) :
    ∀ S : Finset V, S ⊆ Δ →
      f (fun k ↦ if k ∈ S then y k else x k) j = y j →
      ∃ i ∈ S, (signedInteractionGraph f).Adj i (eps i * eps j) j := by
  intro S
  induction S using Finset.induction with
  | empty =>
    intro _ hfx
    have h0 : (fun k ↦ if k ∈ (∅ : Finset V) then y k else x k) = x := by
      funext k
      simp
    rw [h0, hxj_fix] at hfx
    exact absurd hfx ((hΔ j).mp hj)
  | @insert a S ha ih =>
    intro hsub hfx
    have hSsub : S ⊆ Δ := Finset.Subset.trans (Finset.subset_insert a S) hsub
    by_cases hS : f (fun k ↦ if k ∈ S then y k else x k) j = y j
    · obtain ⟨i, hiS, hadj⟩ := ih hSsub hS
      exact ⟨i, Finset.mem_insert_of_mem hiS, hadj⟩
    · refine ⟨a, Finset.mem_insert_self a S, ?_⟩
      let z : V → Bool := fun k ↦ if k ∈ S then y k else x k
      have haΔ : a ∈ Δ := hsub (Finset.mem_insert_self a S)
      have hne_a : x a ≠ y a := (hΔ a).mp haΔ
      have hne_j : x j ≠ y j := (hΔ j).mp hj
      have hzS : (fun k ↦ if k ∈ S then y k else x k) = Function.update z a (x a) := by
        funext k
        by_cases hka : k = a
        · subst hka; simp [z, ha]
        · simp [z, hka]
      have hzIns : (fun k ↦ if k ∈ insert a S then y k else x k) = Function.update z a (y a) := by
        funext k
        by_cases hka : k = a
        · subst hka; simp
        · simp [z, hka]
      rw [hzS] at hS
      rw [hzIns] at hfx
      have hSx : f (Function.update z a (x a)) j = x j := by
        cases hval : f (Function.update z a (x a)) j <;>
          cases hyj : y j <;> cases hxj : x j <;> simp_all
      rw [heps a, heps j]
      have hxa_eq : x a = !y a := by cases hxa : x a <;> cases hya : y a <;> simp_all
      have hxj_eq : x j = !y j := by cases hxj : x j <;> cases hyj : y j <;> simp_all
      rw [hxa_eq, hxj_eq] at hSx
      cases hya : y a <;> cases hyj : y j
      · rw [hya, hyj] at hSx hfx
        simp only [Bool.not_false] at hSx
        simp only [Bool.false_eq_true, ↓reduceIte, InteractionSign.neg_mul_neg,
          signedInteractionGraph_adj_pos]
        exact ⟨z, by convert hfx, by convert hSx⟩
      · rw [hya, hyj] at hSx hfx
        simp only [Bool.not_false, Bool.not_true] at hSx
        simp only [Bool.false_eq_true, ↓reduceIte, InteractionSign.mul_pos,
          signedInteractionGraph_adj_neg]
        exact ⟨z, by convert hfx, by convert hSx⟩
      · rw [hya, hyj] at hSx hfx
        simp only [Bool.not_false, Bool.not_true] at hSx
        simp only [Bool.false_eq_true, ↓reduceIte, InteractionSign.pos_mul,
          signedInteractionGraph_adj_neg]
        exact ⟨z, by convert hSx, by convert hfx⟩
      · rw [hya, hyj] at hSx hfx
        simp only [Bool.not_true] at hSx
        simp only [↓reduceIte, InteractionSign.pos_mul, signedInteractionGraph_adj_pos]
        exact ⟨z, by convert hSx, by convert hfx⟩

private lemma list_range_map_prod_telescope (φ : ℕ → InteractionSign) :
    ∀ n : ℕ, 0 < n →
      ((List.range n).map (fun k ↦ φ k * φ (k + 1))).prod = φ 0 * φ n
  | 0, hn => absurd hn (Nat.lt_irrefl 0)
  | 1, _ => by simp
  | n + 2, _ => by
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, list_range_map_prod_telescope φ (n + 1) (Nat.succ_pos n)]
    rw [mul_assoc, ← mul_assoc (φ (n + 1)), InteractionSign.mul_self_eq_pos,
      InteractionSign.pos_mul]

/-- **Thomas's positive-cycle theorem**: if a Boolean network `f` on a finite node type `V` admits
two distinct fixed points, then its signed interaction graph `signedInteractionGraph f` contains a
simple positive cycle. -/
theorem hasPositiveCycle_of_two_fixedPoints {V : Type*} [Finite V]
    {f : (V → Bool) → (V → Bool)} {x y : V → Bool} (hne : x ≠ y)
    (hx : Function.IsFixedPt f x) (hy : Function.IsFixedPt f y) :
    (signedInteractionGraph f).HasPositiveCycle := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let Δ : Finset V := Finset.univ.filter fun v ↦ x v ≠ y v
  have hΔ : ∀ v, v ∈ Δ ↔ x v ≠ y v := fun v ↦ by simp [Δ]
  have hΔ_ne : Δ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    funext v
    by_contra hv
    have hvΔ : v ∈ Δ := (hΔ v).mpr hv
    rw [hemp] at hvΔ
    exact Finset.notMem_empty v hvΔ
  let eps : V → InteractionSign := fun k ↦ if y k then .pos else .neg
  have hex_pred : ∀ j : Δ, ∃ i : Δ,
      (signedInteractionGraph f).Adj i.1 (eps i.1 * eps j.1) j.1 := by
    intro j
    have hyΔ : (fun k ↦ if k ∈ Δ then y k else x k) = y := by
      funext k
      by_cases hk : k ∈ Δ
      · simp [hk]
      · have hxy : x k = y k := by
          by_contra hne_k
          exact hk ((hΔ k).mpr hne_k)
        simp [hk, hxy]
    have hfy : f (fun k ↦ if k ∈ Δ then y k else x k) j.1 = y j.1 := by
      rw [hyΔ]
      exact congrFun hy j.1
    obtain ⟨i, hiΔ, hadj⟩ := exists_adj_of_override_subset hΔ eps (fun _ ↦ rfl) j.2
      (congrFun hx j.1) Δ Finset.Subset.rfl hfy
    exact ⟨⟨i, hiΔ⟩, hadj⟩
  let p : Δ → Δ := fun j ↦ Classical.choose (hex_pred j)
  have hp_adj : ∀ j : Δ, (signedInteractionGraph f).Adj (p j).1 (eps (p j).1 * eps j.1) j.1 :=
    fun j ↦ Classical.choose_spec (hex_pred j)
  obtain ⟨j₀_val, hj₀_mem⟩ := hΔ_ne
  let seq : ℕ → Δ := fun t ↦ (p^[t]) ⟨j₀_val, hj₀_mem⟩
  have hrep : ∃ b : ℕ, ∃ a < b, seq a = seq b := by
    obtain ⟨t₁, t₂, hne_t, heq_t⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (Fintype.card Δ + 1) ↦ seq t.1)
        (by simp)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_t) with hlt | hgt
    · exact ⟨t₂.1, t₁.1, hlt, heq_t⟩
    · exact ⟨t₁.1, t₂.1, hgt, heq_t.symm⟩
  let b : ℕ := Nat.find hrep
  have hb_spec : ∃ a < b, seq a = seq b := Nat.find_spec hrep
  obtain ⟨a, hab, hseq_ab⟩ := hb_spec
  let m : ℕ := b - a
  have hm_pos : 0 < m := by omega
  have hmin : ∀ t₁ t₂ : ℕ, t₁ < t₂ → t₂ < b → seq t₁ ≠ seq t₂ := by
    intro t₁ t₂ h12 h2b heq
    exact Nat.find_min hrep h2b ⟨t₁, h12, heq⟩
  let vs : List V := (List.range m).map fun k ↦ (seq (b - 1 - k)).1
  let φ : ℕ → InteractionSign := fun k ↦ eps (seq (b - 1 - (k % m))).1
  let ss : List InteractionSign := (List.range m).map fun k ↦ φ k * φ (k + 1)
  have hvs_ne : vs ≠ [] := List.length_pos_iff_ne_nil.mp (by simp [vs]; omega)
  have hvs_nodup : vs.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ heq
    simp only [vs, List.length_map, List.length_range] at hk₁ hk₂
    simp only [vs, List.getElem_map, List.getElem_range] at heq
    congr 1
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · exact hmin (b - 1 - k₂) (b - 1 - k₁) (by omega) (by omega) (Subtype.ext heq.symm)
    · exact hmin (b - 1 - k₁) (b - 1 - k₂) (by omega) (by omega) (Subtype.ext heq)
  have hlen_eq : vs.length = ss.length := by simp [vs, ss]
  have hadj_cyc : ∀ k (hk : k < vs.length) (hks : k < ss.length),
      (signedInteractionGraph f).Adj vs[k] ss[k]
        (vs[(k + 1) % vs.length]'(Nat.mod_lt _ (by omega))) := by
    intro k hk hks
    simp only [vs, List.length_map, List.length_range] at hk
    have hk_mod : k % m = k := Nat.mod_eq_of_lt hk
    simp only [vs, ss, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    have hnext : seq (b - 1 - k) = p (seq (b - 1 - (k + 1) % m)) := by
      by_cases hk1 : k + 1 < m
      · rw [Nat.mod_eq_of_lt hk1]
        have hstep : b - 1 - k = (b - 1 - (k + 1)) + 1 := by omega
        rw [hstep]
        exact Function.iterate_succ_apply' p _ _
      · have hkm : k + 1 = m := by omega
        rw [hkm, Nat.mod_self, Nat.sub_zero]
        have hba : b - 1 - k = a := by omega
        have hbstep : b = (b - 1) + 1 := by omega
        rw [hba, hseq_ab, hbstep]
        exact Function.iterate_succ_apply' p _ _
    have hadj := hp_adj (seq (b - 1 - (k + 1) % m))
    rw [← hnext] at hadj
    simpa only [φ, hk_mod] using hadj
  have hprod : ss.prod = .pos := by
    dsimp only [ss]
    rw [list_range_map_prod_telescope φ m hm_pos]
    have hφm : φ m = φ 0 := by simp [φ, Nat.mod_self, Nat.zero_mod]
    rw [hφm, InteractionSign.mul_self_eq_pos]
  exact ⟨vs, ss, ⟨hvs_ne, hvs_nodup, hlen_eq, hadj_cyc⟩, hprod⟩

/-- **Thomas's positive-cycle theorem (block-sequential schedules)**: if `δ` is block-sequential
and `δ.globalTransition f` admits two distinct fixed points, then `signedInteractionGraph f`
contains a simple positive cycle. -/
theorem hasPositiveCycle_of_two_fixedPoints_blockSequential {V : Type*} [Finite V]
    {f : (V → Bool) → (V → Bool)} {δ : PeriodicSchedule V} (hδ : δ.IsBlockSequential)
    {x y : V → Bool} (hne : x ≠ y)
    (hx : Function.IsFixedPt (δ.globalTransition f) x)
    (hy : Function.IsFixedPt (δ.globalTransition f) y) :
    (signedInteractionGraph f).HasPositiveCycle :=
  hasPositiveCycle_of_two_fixedPoints hne
    ((isFixedPt_globalTransition_iff_of_isBlockSequential hδ).mp hx)
    ((isFixedPt_globalTransition_iff_of_isBlockSequential hδ).mp hy)

/-- **Thomas's positive-cycle theorem (threshold networks)**: if `N.eval` admits two distinct
fixed points, then `N.signedInteractionGraph` contains a simple positive cycle. -/
theorem ThresholdNetwork.hasPositiveCycle_of_two_fixedPoints {V : Type*} [Fintype V]
    (N : ThresholdNetwork V) {x y : V → Bool} (hne : x ≠ y)
    (hx : Function.IsFixedPt N.eval x) (hy : Function.IsFixedPt N.eval y) :
    N.signedInteractionGraph.HasPositiveCycle :=
  (PaperLib.Dynamics.hasPositiveCycle_of_two_fixedPoints hne hx hy).mono
    N.signedInteractionGraph_le

/-- **Thomas's positive-cycle theorem (threshold networks, block-sequential schedules)**: if `δ` is
block-sequential and `δ.globalTransition N.eval` admits two distinct fixed points, then
`N.signedInteractionGraph` contains a simple positive cycle. -/
theorem ThresholdNetwork.hasPositiveCycle_of_two_fixedPoints_blockSequential {V : Type*}
    [Fintype V] (N : ThresholdNetwork V) {δ : PeriodicSchedule V} (hδ : δ.IsBlockSequential)
    {x y : V → Bool} (hne : x ≠ y)
    (hx : Function.IsFixedPt (δ.globalTransition N.eval) x)
    (hy : Function.IsFixedPt (δ.globalTransition N.eval) y) :
    N.signedInteractionGraph.HasPositiveCycle :=
  (PaperLib.Dynamics.hasPositiveCycle_of_two_fixedPoints_blockSequential hδ hne hx hy).mono
    N.signedInteractionGraph_le

/-- Schedule-family sharpness witness on `Fin 2`: the negative `2`-cycle threshold network has a
negative cycle and no positive cycle, yet under the fair schedule
`[{0, 1}, {0, 1}, {0, 1}, {0, 1}]` every configuration is a fixed point. -/
theorem exists_fin_two_threshold_neg_cycle_no_pos_fair_four_fixed :
    ∃ (N : ThresholdNetwork (Fin 2)) (δ : PeriodicSchedule (Fin 2)),
      δ.IsFair ∧
        N.signedInteractionGraph.HasNegativeCycle ∧
        ¬ N.signedInteractionGraph.HasPositiveCycle ∧
        ∀ x : Fin 2 → Bool, Function.IsFixedPt (δ.globalTransition N.eval) x := by
  let N : ThresholdNetwork (Fin 2) :=
    { weight := fun i j ↦
        if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
      threshold := fun i ↦ if i = 0 then -(1 / 2) else 1 / 2 }
  let δ : PeriodicSchedule (Fin 2) :=
    { blocks := [{0, 1}, {0, 1}, {0, 1}, {0, 1}]
      nonempty B hB := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl | rfl | rfl <;> decide }
  have hfair : δ.IsFair := fun v ↦ ⟨{0, 1}, by simp [δ], by fin_cases v <;> decide⟩
  have hneg : N.signedInteractionGraph.HasNegativeCycle := by
    refine ⟨[0, 1], [.pos, .neg], ⟨by decide, by decide, rfl, fun k hk hks ↦ ?_⟩, by simp⟩
    match k with
    | 0 => simp [N]
    | 1 => simp [N]
    | k + 2 => simp at hk
  have hno_pos : ¬ N.signedInteractionGraph.HasPositiveCycle := by
    rintro ⟨vs, ss, hsc, hprod⟩
    have hadj_spec : ∀ {u v : Fin 2} {s : InteractionSign},
        N.signedInteractionGraph.Adj u s v →
          (u = 0 ∧ v = 1 ∧ s = .pos) ∨ (u = 1 ∧ v = 0 ∧ s = .neg) := by
      intro u v s huv
      cases s with
      | pos =>
        rw [ThresholdNetwork.signedInteractionGraph_adj_pos] at huv
        dsimp only [N] at huv
        split_ifs at huv with h1 h2
        · norm_num at huv
        · exact Or.inl ⟨h2.2, h2.1, rfl⟩
        · norm_num at huv
      | neg =>
        rw [ThresholdNetwork.signedInteractionGraph_adj_neg] at huv
        dsimp only [N] at huv
        split_ifs at huv with h1 h2
        · exact Or.inr ⟨h1.2, h1.1, rfl⟩
        · norm_num at huv
        · norm_num at huv
    have hlen_le : vs.length ≤ 2 := by simpa using hsc.2.1.length_le_card
    have hlen_pos : 0 < vs.length := List.length_pos_iff_ne_nil.mpr hsc.1
    have hlen_eq : vs.length = 2 := by
      by_contra hne2
      have hlen1 : vs.length = 1 := by omega
      have hadj0 := hsc.adj (by omega : 0 < vs.length)
      have hmod : (0 + 1) % vs.length = 0 := by rw [hlen1]
      simp only [hmod] at hadj0
      rcases hadj_spec hadj0 with ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ <;>
        exact absurd (h0.symm.trans h1) (by decide)
    have hss_len : ss.length = 2 := hsc.2.2.1.symm.trans hlen_eq
    have hadj0 := hsc.adj (by omega : 0 < vs.length)
    have hadj1 := hsc.adj (by omega : 1 < vs.length)
    have hmod0 : (0 + 1) % vs.length = 1 := by rw [hlen_eq]
    have hmod1 : (1 + 1) % vs.length = 0 := by rw [hlen_eq]
    simp only [hmod0] at hadj0
    simp only [hmod1] at hadj1
    have hss_eq : ss = [ss[0], ss[1]] := by
      refine List.ext_getElem (by simpa using hss_len) fun k hk1 hk2 ↦ ?_
      match k with
      | 0 => rfl
      | 1 => rfl
      | k + 2 => omega
    rw [hss_eq] at hprod
    rcases hadj_spec hadj0 with ⟨hu0, hv0, hs0⟩ | ⟨hu0, hv0, hs0⟩ <;>
      rcases hadj_spec hadj1 with ⟨hu1, hv1, hs1⟩ | ⟨hu1, hv1, hs1⟩
    · rw [hv0] at hu1
      exact absurd hu1 (by decide)
    · rw [hs0, hs1] at hprod
      exact InteractionSign.noConfusion hprod
    · rw [hs0, hs1] at hprod
      exact InteractionSign.noConfusion hprod
    · rw [hv0] at hu1
      exact absurd hu1 (by decide)
  have hN_eval : ∀ x : Fin 2 → Bool, N.eval x = ![!x 1, x 0] := by
    intro x
    funext i
    rw [N.eval_eq_heaviside_sum]
    fin_cases i
    · cases h1 : x 1 <;> simp [N, Fin.sum_univ_two, h1]; norm_num
    · cases h0 : x 0 <;> simp [N, Fin.sum_univ_two, h0]; norm_num
  refine ⟨N, δ, hfair, hneg, hno_pos, fun x ↦ ?_⟩
  change δ.globalTransition N.eval x = x
  rw [δ.globalTransition_apply]
  dsimp only [δ]
  simp only [List.foldl_cons, List.foldl_nil, updateBlock_eq_ite, hN_eval]
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rw [hx]
  cases h0 : x 0 <;> cases h1 : x 1 <;> decide

private lemma fin5_ofNat_succ (k : ℕ) : Fin.ofNat 5 (k + 1) = Fin.ofNat 5 k + 1 := by
  ext
  simp [Fin.ofNat, Fin.val_add, Nat.add_mod]

private lemma fin5_neg_cycle_walk {N : ThresholdNetwork (Fin 5)}
    (hadj_spec : ∀ {u v : Fin 5} {s : InteractionSign},
      N.signedInteractionGraph.Adj u s v →
        v = u + 1 ∧ s = if u = 4 then .neg else .pos)
    {vs : List (Fin 5)} {ss : List InteractionSign}
    (hsc : N.signedInteractionGraph.IsSimpleCycle vs ss) :
    ∀ k : ℕ, k ≤ vs.length →
      (∀ hk : k < vs.length, vs[k] = vs[0] + Fin.ofNat 5 k) ∧
      (k = vs.length → Fin.ofNat 5 vs.length = 0)
  | 0, _ => ⟨fun _ ↦ by simp, fun hk ↦ absurd (List.length_eq_zero_iff.mp hk.symm) hsc.1⟩
  | k + 1, hk => by
    have hk_lt : k < vs.length := by omega
    have ih := (fin5_neg_cycle_walk hadj_spec hsc k hk_lt.le).1 hk_lt
    have hadj := hadj_spec (hsc.adj hk_lt)
    have hstep := hadj.1
    rw [ih] at hstep
    constructor
    · intro hk1
      simp only [Nat.mod_eq_of_lt hk1] at hstep
      rw [fin5_ofNat_succ, ← add_assoc]
      exact hstep
    · intro hk1
      have hmod : (k + 1) % vs.length = 0 := by rw [hk1, Nat.mod_self]
      simp only [hmod] at hstep
      have h0 : vs[0] = vs[0] + Fin.ofNat 5 (k + 1) := by
        rw [fin5_ofNat_succ, ← add_assoc]
        exact hstep
      rw [← hk1]
      simpa [add_sub_cancel_left] using congrArg (· - vs[0]) h0.symm

/-- Schedule-family sharpness witness on `Fin 5`: the negative `5`-cycle threshold network has a
negative simple cycle and no positive cycle, yet the block-parallel schedule `{[0, 1], [2, 4, 3]}`
induces a fair block-parallel periodic schedule with two distinct fixed points
`![false, false, true, true, false]` and `![true, true, false, false, true]`. -/
theorem exists_fin_five_threshold_neg_cycle_no_pos_blockParallel_two_fixed :
    ∃ (N : ThresholdNetwork (Fin 5)) (σ : BlockParallelSchedule (Fin 5)) (x y : Fin 5 → Bool),
      N.signedInteractionGraph.HasNegativeCycle ∧
        ¬ N.signedInteractionGraph.HasPositiveCycle ∧
        σ.toPeriodicSchedule.IsBlockParallel ∧
        σ.toPeriodicSchedule.IsFair ∧
        x ≠ y ∧
        Function.IsFixedPt (σ.toPeriodicSchedule.globalTransition N.eval) x ∧
        Function.IsFixedPt (σ.toPeriodicSchedule.globalTransition N.eval) y := by
  let N : ThresholdNetwork (Fin 5) :=
    { weight := fun i j ↦ if i = j + 1 then (if j = 4 then -1 else 1) else 0
      threshold := fun i ↦ if i = 0 then -(1 / 2) else 1 / 2 }
  let σ : BlockParallelSchedule (Fin 5) :=
    { sequences := {[0, 1], [2, 4, 3]}
      nonempty S hS := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl <;> decide
      nodup S hS := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl <;> decide
      pairwiseDisjoint := by
        intro S₁ hS₁ S₂ hS₂ hne
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hS₁ hS₂
        rcases hS₁ with rfl | rfl <;> rcases hS₂ with rfl | rfl
        · exact absurd rfl hne
        · intro a ha hb; fin_cases a <;> simp at ha hb
        · intro a ha hb; fin_cases a <;> simp at ha hb
        · exact absurd rfl hne
      covers v := by
        fin_cases v
        · exact ⟨[0, 1], by simp, by simp⟩
        · exact ⟨[0, 1], by simp, by simp⟩
        · exact ⟨[2, 4, 3], by simp, by simp⟩
        · exact ⟨[2, 4, 3], by simp, by simp⟩
        · exact ⟨[2, 4, 3], by simp, by simp⟩ }
  have hadj_spec : ∀ {u v : Fin 5} {s : InteractionSign},
      N.signedInteractionGraph.Adj u s v →
        v = u + 1 ∧ s = if u = 4 then .neg else .pos := by
    intro u v s huv
    cases s with
    | pos =>
      rw [ThresholdNetwork.signedInteractionGraph_adj_pos] at huv
      dsimp only [N] at huv
      by_cases hv : v = u + 1
      · subst hv
        by_cases hu : u = 4
        · subst hu; norm_num at huv
        · exact ⟨rfl, by simp [hu]⟩
      · simp [hv] at huv
    | neg =>
      rw [ThresholdNetwork.signedInteractionGraph_adj_neg] at huv
      dsimp only [N] at huv
      by_cases hv : v = u + 1
      · subst hv
        by_cases hu : u = 4
        · exact ⟨rfl, by simp [hu]⟩
        · simp [hu] at huv; norm_num at huv
      · simp [hv] at huv
  have hneg : N.signedInteractionGraph.HasNegativeCycle := by
    refine ⟨[0, 1, 2, 3, 4], [.pos, .pos, .pos, .pos, .neg],
      ⟨by decide, by decide, rfl, fun k hk hks ↦ ?_⟩, by simp⟩
    match k with
    | 0 => simp [N]
    | 1 => simp [N]
    | 2 => simp [N]
    | 3 => simp [N]
    | 4 => simp [N]
    | k + 5 => simp at hk
  have hno_pos : ¬ N.signedInteractionGraph.HasPositiveCycle := by
    rintro ⟨vs, ss, hsc, hprod⟩
    have hlen_le : vs.length ≤ 5 := by simpa using hsc.2.1.length_le_card
    have hlen_pos : 0 < vs.length := List.length_pos_iff_ne_nil.mpr hsc.1
    have hmod5 := (fin5_neg_cycle_walk hadj_spec hsc vs.length le_rfl).2 rfl
    have hlen_eq : vs.length = 5 := by
      have hmod_zero : vs.length % 5 = 0 := by
        have hval := congrArg Fin.val hmod5
        simpa [Fin.ofNat] using hval
      omega
    have hss_len : ss.length = 5 := hsc.2.2.1.symm.trans hlen_eq
    have hwalk : ∀ (k : ℕ) (hk : k < vs.length), vs[k] = vs[0] + Fin.ofNat 5 k :=
      fun k hk ↦ (fin5_neg_cycle_walk hadj_spec hsc k hk.le).1 hk
    have hss_at : ∀ (k : ℕ) (hk : k < 5), ss[k]'(by omega) =
        if vs[0] + Fin.ofNat 5 k = 4 then .neg else .pos := by
      intro k hk
      have hkv : k < vs.length := by omega
      have hadj := hadj_spec (hsc.adj hkv)
      rw [hwalk k hkv] at hadj
      exact hadj.2
    have hss_eq : ss = [ss[0]'(by omega), ss[1]'(by omega), ss[2]'(by omega),
        ss[3]'(by omega), ss[4]'(by omega)] := by
      refine List.ext_getElem (by simpa using hss_len) fun k hk1 hk2 ↦ ?_
      match k with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | 4 => rfl
      | k + 5 => omega
    rw [hss_eq] at hprod
    have hs0 := hss_at 0 (by omega)
    have hs1 := hss_at 1 (by omega)
    have hs2 := hss_at 2 (by omega)
    have hs3 := hss_at 3 (by omega)
    have hs4 := hss_at 4 (by omega)
    rw [hs0, hs1, hs2, hs3, hs4] at hprod
    generalize vs[0]'hlen_pos = v0 at hprod
    fin_cases v0 <;> simp [Fin.ofNat] at hprod
  have hN_eval : ∀ z : Fin 5 → Bool, ∀ i : Fin 5,
      N.eval z i = if i = 0 then !z 4 else z (i - 1) := by
    intro z i
    rw [N.eval_eq_heaviside_sum]
    have hsum : (∑ j : Fin 5, if z j then N.weight i j else 0) =
        if z (i - 1) then N.weight i (i - 1) else 0 := by
      refine Finset.sum_eq_single (i - 1) (fun j _ hj ↦ ?_)
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)
      have hne : i ≠ j + 1 := fun h ↦ hj (by rw [h]; simp)
      simp [N, hne]
    rw [hsum]
    by_cases hi : i = 0
    · subst hi
      have hsub : (0 - 1 : Fin 5) = 4 := rfl
      rw [hsub]
      cases hz4 : z 4 <;> simp [N]; norm_num
    · have hne4 : i - 1 ≠ 4 := fun h ↦ hi (by have := congrArg (· + 1) h; simpa using this)
      have hi_eq : i = (i - 1) + 1 := (sub_add_cancel i 1).symm
      have hw : N.weight i (i - 1) = 1 := by
        dsimp only [N]
        simp only [show (i = (i - 1) + 1) = True from eq_true hi_eq, ↓reduceIte, hne4]
      have hthr : N.threshold i = 1 / 2 := by
        dsimp only [N]
        simp only [hi, ↓reduceIte]
      have hite : (if i = 0 then !z 4 else z (i - 1)) = z (i - 1) := by
        simp only [hi, ↓reduceIte]
      rw [hw, hthr, hite]
      cases hz : z (i - 1) <;> simp; norm_num
  have hcanon : σ.canonicalPeriod = 6 := by
    rw [σ.canonicalPeriod_eq_lcm ⟨[0, 1], by simp [σ]⟩]
    simp only [σ, Finset.lcm_insert, Finset.lcm_singleton, List.length_cons, List.length_nil]
    decide
  have hblocks : σ.toPeriodicSchedule.blocks =
      [{0, 2}, {1, 4}, {0, 3}, {1, 2}, {0, 4}, {1, 3}] := by
    have hlen : σ.toPeriodicSchedule.blocks.length = 6 := by
      rw [← PeriodicSchedule.period_eq_length, σ.toPeriodicSchedule_period, hcanon]
    have hblock : ∀ (k : ℕ) (hk : k < 6) (B : Finset (Fin 5)),
        [0, 1][k % 2]'(Nat.mod_lt _ (by decide)) ∈ B →
        [2, 4, 3][k % 3]'(Nat.mod_lt _ (by decide)) ∈ B →
        (∀ v ∈ B, v = [0, 1][k % 2]'(Nat.mod_lt _ (by decide)) ∨
          v = [2, 4, 3][k % 3]'(Nat.mod_lt _ (by decide))) →
        σ.toPeriodicSchedule.blocks[k]'(hlen ▸ hk) = B := by
      intro k hk B h1 h2 honly
      ext v
      rw [σ.mem_toPeriodicSchedule_blocks_getElem_iff (hlen ▸ hk) v]
      constructor
      · rintro ⟨S, hS, rfl⟩
        simp only [σ, Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl
        · exact h1
        · exact h2
      · intro hv
        rcases honly v hv with rfl | rfl
        · exact ⟨[0, 1], by simp [σ], rfl⟩
        · exact ⟨[2, 4, 3], by simp [σ], rfl⟩
    refine List.ext_getElem (by simpa using hlen) fun k hk1 hk2 ↦ ?_
    match k with
    | 0 => exact hblock 0 (by decide) _ (by simp) (by simp) (by simp)
    | 1 => exact hblock 1 (by decide) _ (by simp) (by simp) (by simp)
    | 2 => exact hblock 2 (by decide) _ (by simp) (by simp) (by simp)
    | 3 => exact hblock 3 (by decide) _ (by simp) (by simp) (by simp)
    | 4 => exact hblock 4 (by decide) _ (by simp) (by simp) (by simp)
    | 5 => exact hblock 5 (by decide) _ (by simp) (by simp) (by simp)
    | k + 6 => omega
  have hx : Function.IsFixedPt (σ.toPeriodicSchedule.globalTransition N.eval)
      ![false, false, true, true, false] := by
    change σ.toPeriodicSchedule.globalTransition N.eval ![false, false, true, true, false] =
      ![false, false, true, true, false]
    rw [σ.toPeriodicSchedule.globalTransition_apply, hblocks]
    simp only [List.foldl_cons, List.foldl_nil, updateBlock_eq_ite,
      show N.eval = fun z i ↦ if i = 0 then !z 4 else z (i - 1)
        from funext fun z ↦ funext (hN_eval z)]
    decide
  have hy : Function.IsFixedPt (σ.toPeriodicSchedule.globalTransition N.eval)
      ![true, true, false, false, true] := by
    change σ.toPeriodicSchedule.globalTransition N.eval ![true, true, false, false, true] =
      ![true, true, false, false, true]
    rw [σ.toPeriodicSchedule.globalTransition_apply, hblocks]
    simp only [List.foldl_cons, List.foldl_nil, updateBlock_eq_ite,
      show N.eval = fun z i ↦ if i = 0 then !z 4 else z (i - 1)
        from funext fun z ↦ funext (hN_eval z)]
    decide
  exact ⟨N, σ, ![false, false, true, true, false], ![true, true, false, false, true],
    hneg, hno_pos, ⟨σ, rfl⟩, σ.isFair_toPeriodicSchedule, by decide, hx, hy⟩

end ThomasPositiveCycle

end PaperLib.Dynamics
