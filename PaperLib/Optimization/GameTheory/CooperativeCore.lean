module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Transferable-Utility Cooperative Games, Supermodularity, and Gillies' Core

This module develops the foundational theory of finite transferable-utility (TU) cooperative games
`v : Finset ι → ℝ`, payoff allocations `x : ι → ℝ`, Gillies' core, and the Shapley–Ichiishi theorem
on supermodular (convex) games under standard Lean axioms:

- **Characteristic-function classes**: grounded games (`IsGrounded`, `v ∅ = 0`), superadditive
  games (`IsSuperadditive`), and supermodular / convex games (`IsSupermodularGame`), together with
  increasing marginal returns (`IsSupermodularGame.marginal_mono`) and the implication from
  grounded supermodularity to superadditivity (`IsSupermodularGame.isSuperadditive`).
- **Allocations and Gillies' core**: efficiency (`IsEfficient`), individual rationality
  (`IsIndividuallyRational`), coalitional rationality (`IsCoalitionallyRational`), the core
  polytope (`coreSet`), and core membership (`IsInCore`), along with equivalence to all-coalition
  inequalities (`mem_coreSet_iff_forall_finset`), unconditional individual rationality
  (`IsInCore.isIndividuallyRational`), two-sided coordinate bounds
  (`IsInCore.le_univ_sub_sum_erase`), partition upper bounds
  (`IsInCore.sum_le_univ_of_pairwiseDisjoint`), and convexity, closedness, and compactness of the
  core (`convex_coreSet`, `isClosed_coreSet`, `isCompact_coreSet`).
- **Marginal vectors and core nonemptiness**: strict predecessor coalitions (`predecessors`),
  marginal contribution vectors along linear orderings (`marginalVector`), telescoping efficiency
  (`sum_marginalVector`, `isEfficient_marginalVector`), the Shapley–Ichiishi theorem that every
  marginal vector of a grounded supermodular game belongs to the core
  (`marginalVector_mem_coreSet_of_isSupermodularGame`, `nonempty_coreSet_of_isSupermodularGame`),
  and core nonemptiness for grounded superadditive games with at most two players
  (`isSupermodularGame_of_card_le_two`, `nonempty_coreSet_of_card_le_two`).
- **Empty-core counterexample**: the three-player simple majority game (`majorityGame3`), which is
  grounded (`isGrounded_majorityGame3`) yet has an empty core (`coreSet_majorityGame3_eq_empty`).

## Main declarations

- `CooperativeGame.IsGrounded`, `CooperativeGame.IsSuperadditive`,
  `CooperativeGame.IsSupermodularGame`, `CooperativeGame.IsSupermodularGame.isSuperadditive`,
  `CooperativeGame.IsSupermodularGame.marginal_mono`: groundedness, superadditivity, and
  supermodularity of characteristic functions.
- `CooperativeGame.IsEfficient`, `CooperativeGame.IsIndividuallyRational`,
  `CooperativeGame.IsCoalitionallyRational`, `CooperativeGame.coreSet`,
  `CooperativeGame.IsInCore`, `CooperativeGame.mem_coreSet_iff_forall_finset`: rationality
  predicates and Gillies' core.
- `CooperativeGame.IsInCore.isEfficient`, `CooperativeGame.IsInCore.le_sum`,
  `CooperativeGame.IsInCore.isIndividuallyRational`, `CooperativeGame.IsInCore.empty_le_zero`,
  `CooperativeGame.IsInCore.le_univ_sub_sum_erase`, `CooperativeGame.convex_coreSet`,
  `CooperativeGame.isClosed_coreSet`, `CooperativeGame.isCompact_coreSet`: structural bounds and
  compactness of the core.
- `CooperativeGame.predecessors`, `CooperativeGame.marginalVector`,
  `CooperativeGame.sum_marginalVector`, `CooperativeGame.isEfficient_marginalVector`,
  `CooperativeGame.marginalVector_mem_coreSet_of_isSupermodularGame`,
  `CooperativeGame.nonempty_coreSet_of_isSupermodularGame`,
  `CooperativeGame.nonempty_coreSet_of_card_le_two`: marginal contribution vectors, the
  Shapley–Ichiishi theorem, and two-player superadditive nonemptiness.
- `CooperativeGame.majorityGame3`, `CooperativeGame.isGrounded_majorityGame3`,
  `CooperativeGame.coreSet_majorityGame3_eq_empty`: three-player simple majority game with empty
  core.
-/

public section

namespace CooperativeGame

/-! ### Characteristic-function classes -/

section CharacteristicFunction

variable {ι : Type*}

/-- A transferable-utility cooperative game `v : Finset ι → ℝ` is *grounded* if the empty coalition
has worth zero (`v ∅ = 0`). -/
def IsGrounded (v : Finset ι → ℝ) : Prop :=
  v ∅ = 0

/-- Definitional unfolding of `IsGrounded`. -/
theorem isGrounded_def (v : Finset ι → ℝ) : IsGrounded v = (v ∅ = 0) := by
  rfl

/-- Characterization of `IsGrounded v` as `v ∅ = 0`. -/
@[simp, grind =]
theorem isGrounded_iff {v : Finset ι → ℝ} : IsGrounded v ↔ v ∅ = 0 :=
  Iff.rfl

/-- The identically zero characteristic function is grounded. -/
theorem isGrounded_zero : IsGrounded (0 : Finset ι → ℝ) := by
  rfl

/-- Pointwise sum of two grounded games is grounded. -/
theorem IsGrounded.add {u w : Finset ι → ℝ} (hu : IsGrounded u) (hw : IsGrounded w) :
    IsGrounded (u + w) := by
  rw [isGrounded_iff, Pi.add_apply, isGrounded_iff.mp hu, isGrounded_iff.mp hw, add_zero]

/-- Scalar multiple of a grounded game is grounded. -/
theorem IsGrounded.smul {v : Finset ι → ℝ} (c : ℝ) (hv : IsGrounded v) :
    IsGrounded (c • v) := by
  rw [isGrounded_iff, Pi.smul_apply, isGrounded_iff.mp hv, smul_zero]

/-- Finite sum of grounded games is grounded. -/
theorem IsGrounded.sum {α : Type*} {s : Finset α} {f : α → Finset ι → ℝ}
    (hf : ∀ a ∈ s, IsGrounded (f a)) : IsGrounded (∑ a ∈ s, f a) := by
  rw [isGrounded_iff, Finset.sum_apply]
  exact Finset.sum_eq_zero fun a ha ↦ isGrounded_iff.mp (hf a ha)

/-- Precomposing a grounded game with a coalition-preserving embedding preserves groundedness. -/
theorem IsGrounded.comp_map {κ : Type*} {v : Finset κ → ℝ} (hv : IsGrounded v) (e : ι ↪ κ) :
    IsGrounded (fun S ↦ v (S.map e)) := by
  rw [isGrounded_iff, Finset.map_empty]
  exact isGrounded_iff.mp hv

end CharacteristicFunction

section SuperadditiveAndSupermodular

variable {ι : Type*} [DecidableEq ι]

/-- A cooperative game `v : Finset ι → ℝ` is *superadditive* if merging any two disjoint coalitions
`S` and `T` yields worth at least `v S + v T`. -/
def IsSuperadditive (v : Finset ι → ℝ) : Prop :=
  ∀ ⦃S T : Finset ι⦄, Disjoint S T → v S + v T ≤ v (S ∪ T)

/-- Definitional unfolding of `IsSuperadditive`. -/
theorem isSuperadditive_def (v : Finset ι → ℝ) :
    IsSuperadditive v = ∀ ⦃S T : Finset ι⦄, Disjoint S T → v S + v T ≤ v (S ∪ T) := by
  rfl

/-- Characterization of `IsSuperadditive v` via disjoint coalition unions. -/
@[simp, grind =]
theorem isSuperadditive_iff {v : Finset ι → ℝ} :
    IsSuperadditive v ↔ ∀ ⦃S T : Finset ι⦄, Disjoint S T → v S + v T ≤ v (S ∪ T) :=
  Iff.rfl

/-- A cooperative game `v : Finset ι → ℝ` is *supermodular* (or *convex* in Shapley's sense) if
`v S + v T ≤ v (S ∪ T) + v (S ∩ T)` for all coalitions `S, T`. -/
def IsSupermodularGame (v : Finset ι → ℝ) : Prop :=
  ∀ S T : Finset ι, v S + v T ≤ v (S ∪ T) + v (S ∩ T)

/-- Definitional unfolding of `IsSupermodularGame`. -/
theorem isSupermodularGame_def (v : Finset ι → ℝ) :
    IsSupermodularGame v = ∀ S T : Finset ι, v S + v T ≤ v (S ∪ T) + v (S ∩ T) := by
  rfl

/-- Characterization of `IsSupermodularGame v` via union-intersection inequalities. -/
@[simp, grind =]
theorem isSupermodularGame_iff {v : Finset ι → ℝ} :
    IsSupermodularGame v ↔ ∀ S T : Finset ι, v S + v T ≤ v (S ∪ T) + v (S ∩ T) :=
  Iff.rfl

/-- Every grounded supermodular game is superadditive. -/
theorem IsSupermodularGame.isSuperadditive {v : Finset ι → ℝ} (hsm : IsSupermodularGame v)
    (hg : IsGrounded v) : IsSuperadditive v := by
  intro S T hST
  have hinter : S ∩ T = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hST
  have h := hsm S T
  rw [hinter, isGrounded_iff.mp hg, add_zero] at h
  exact h

/-- Increasing marginal contributions for supermodular games: if `A ⊆ B` and `i ∉ B`, then player
`i`'s marginal contribution to `A` is at most player `i`'s marginal contribution to `B`. -/
theorem IsSupermodularGame.marginal_mono {v : Finset ι → ℝ} (hsm : IsSupermodularGame v)
    {A B : Finset ι} {i : ι} (hAB : A ⊆ B) (hiB : i ∉ B) :
    v (insert i A) - v A ≤ v (insert i B) - v B := by
  have h := hsm (insert i A) B
  have hunion : insert i A ∪ B = insert i B := by
    rw [Finset.insert_union, Finset.union_eq_right.mpr hAB]
  have hinter : insert i A ∩ B = A := by
    rw [Finset.insert_inter_of_notMem hiB, Finset.inter_eq_left.mpr hAB]
  rw [hunion, hinter] at h
  linarith

end SuperadditiveAndSupermodular

/-! ### Payoff allocations, rationality predicates, and Gillies' core -/

section CoreDefinitions

variable {ι : Type*}

/-- A payoff allocation `x : ι → ℝ` is *individually rational* for `v` if every player receives at
least its standalone singleton worth `v {i}`. -/
def IsIndividuallyRational (v : Finset ι → ℝ) (x : ι → ℝ) : Prop :=
  ∀ i : ι, v {i} ≤ x i

/-- Definitional unfolding of `IsIndividuallyRational`. -/
theorem isIndividuallyRational_def (v : Finset ι → ℝ) (x : ι → ℝ) :
    IsIndividuallyRational v x = ∀ i : ι, v {i} ≤ x i := by
  rfl

/-- Characterization of `IsIndividuallyRational v x` via singleton lower bounds. -/
@[simp, grind =]
theorem isIndividuallyRational_iff {v : Finset ι → ℝ} {x : ι → ℝ} :
    IsIndividuallyRational v x ↔ ∀ i : ι, v {i} ≤ x i :=
  Iff.rfl

private lemma continuous_sum_eval (S : Finset ι) :
    Continuous fun x : ι → ℝ ↦ ∑ i ∈ S, x i := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (continuous_apply a).add ih

section Fintype

variable [Fintype ι]

/-- A payoff allocation `x : ι → ℝ` is *efficient* for `v` if the aggregate payoff across all
players equals the worth `v Finset.univ` of the grand coalition. -/
def IsEfficient (v : Finset ι → ℝ) (x : ι → ℝ) : Prop :=
  ∑ i, x i = v Finset.univ

/-- Definitional unfolding of `IsEfficient`. -/
theorem isEfficient_def (v : Finset ι → ℝ) (x : ι → ℝ) :
    IsEfficient v x = (∑ i, x i = v Finset.univ) := by
  rfl

/-- Characterization of `IsEfficient v x` as grand-coalition balance. -/
@[simp, grind =]
theorem isEfficient_iff {v : Finset ι → ℝ} {x : ι → ℝ} :
    IsEfficient v x ↔ ∑ i, x i = v Finset.univ :=
  Iff.rfl

/-- A payoff allocation `x : ι → ℝ` is *coalitionally rational* for `v` if every proper coalition
`S ⊂ Finset.univ` receives aggregate payoff at least `v S`. -/
def IsCoalitionallyRational (v : Finset ι → ℝ) (x : ι → ℝ) : Prop :=
  ∀ S : Finset ι, S ⊂ Finset.univ → v S ≤ ∑ i ∈ S, x i

/-- Definitional unfolding of `IsCoalitionallyRational`. -/
theorem isCoalitionallyRational_def (v : Finset ι → ℝ) (x : ι → ℝ) :
    IsCoalitionallyRational v x = ∀ S : Finset ι, S ⊂ Finset.univ → v S ≤ ∑ i ∈ S, x i := by
  rfl

/-- Characterization of `IsCoalitionallyRational v x` over proper coalitions. -/
@[simp, grind =]
theorem isCoalitionallyRational_iff {v : Finset ι → ℝ} {x : ι → ℝ} :
    IsCoalitionallyRational v x ↔ ∀ S : Finset ι, S ⊂ Finset.univ → v S ≤ ∑ i ∈ S, x i :=
  Iff.rfl

/-- *Gillies' core* `coreSet v` of a cooperative game `v` is the set of all efficient and
coalitionally rational payoff allocations `x : ι → ℝ`. -/
def coreSet (v : Finset ι → ℝ) : Set (ι → ℝ) :=
  {x | IsEfficient v x ∧ IsCoalitionallyRational v x}

/-- Definitional unfolding of `coreSet`. -/
theorem coreSet_def (v : Finset ι → ℝ) :
    coreSet v = {x | IsEfficient v x ∧ IsCoalitionallyRational v x} := by
  rfl

/-- Membership in `coreSet v` holds iff `x` is efficient and coalitionally rational. -/
@[simp, grind =]
theorem mem_coreSet_iff {v : Finset ι → ℝ} {x : ι → ℝ} :
    x ∈ coreSet v ↔ IsEfficient v x ∧ IsCoalitionallyRational v x :=
  Iff.rfl

/-- Predicate asserting that payoff allocation `x : ι → ℝ` belongs to Gillies' core `coreSet v`. -/
def IsInCore (v : Finset ι → ℝ) (x : ι → ℝ) : Prop :=
  x ∈ coreSet v

/-- Definitional unfolding of `IsInCore`. -/
theorem isInCore_def (v : Finset ι → ℝ) (x : ι → ℝ) :
    IsInCore v x = (x ∈ coreSet v) := by
  rfl

/-- Characterization of `IsInCore v x` as membership in `coreSet v`. -/
@[simp, grind =]
theorem isInCore_iff {v : Finset ι → ℝ} {x : ι → ℝ} :
    IsInCore v x ↔ x ∈ coreSet v :=
  Iff.rfl

/-- Under efficiency, coalitional rationality on proper subsets `S ⊂ Finset.univ` is equivalent to
coalitional rationality across *all* coalitions `S : Finset ι`. -/
theorem mem_coreSet_iff_forall_finset {v : Finset ι → ℝ} {x : ι → ℝ} :
    x ∈ coreSet v ↔ (∑ i, x i = v Finset.univ) ∧ ∀ S : Finset ι, v S ≤ ∑ i ∈ S, x i := by
  classical
  rw [mem_coreSet_iff, isEfficient_iff, isCoalitionallyRational_iff]
  constructor
  · rintro ⟨heff, hcr⟩
    refine ⟨heff, fun S ↦ ?_⟩
    by_cases hS : S = Finset.univ
    · subst hS
      exact heff.symm.le
    · exact hcr S (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hS⟩)
  · rintro ⟨heff, hall⟩
    exact ⟨heff, fun S _ ↦ hall S⟩

/-- Equivalent formulation of `IsInCore v x` quantifying over all coalitions `S : Finset ι`. -/
theorem isInCore_iff_forall_finset {v : Finset ι → ℝ} {x : ι → ℝ} :
    IsInCore v x ↔ (∑ i, x i = v Finset.univ) ∧ ∀ S : Finset ι, v S ≤ ∑ i ∈ S, x i := by
  rw [isInCore_iff, mem_coreSet_iff_forall_finset]

/-- Every core allocation is efficient. -/
theorem IsInCore.isEfficient {v : Finset ι → ℝ} {x : ι → ℝ} (hx : IsInCore v x) :
    IsEfficient v x :=
  (mem_coreSet_iff.mp hx).1

/-- Every core allocation is coalitionally rational on proper coalitions. -/
theorem IsInCore.isCoalitionallyRational {v : Finset ι → ℝ} {x : ι → ℝ} (hx : IsInCore v x) :
    IsCoalitionallyRational v x :=
  (mem_coreSet_iff.mp hx).2

/-- Every core allocation gives aggregate payoff at least `v S` to every coalition
`S : Finset ι`. -/
theorem IsInCore.le_sum {v : Finset ι → ℝ} {x : ι → ℝ} (hx : IsInCore v x) (S : Finset ι) :
    v S ≤ ∑ i ∈ S, x i :=
  (isInCore_iff_forall_finset.mp hx).2 S

/-- Every core allocation is unconditionally individually rational, regardless of
`Fintype.card ι`. -/
theorem IsInCore.isIndividuallyRational {v : Finset ι → ℝ} {x : ι → ℝ} (hx : IsInCore v x) :
    IsIndividuallyRational v x := by
  intro i
  simpa using hx.le_sum {i}

/-- Singleton lower bound `v {i} ≤ x i` for any core allocation `x`. -/
theorem IsInCore.singleton_le {v : Finset ι → ℝ} {x : ι → ℝ} (hx : IsInCore v x) (i : ι) :
    v {i} ≤ x i :=
  hx.isIndividuallyRational i

/-- If `v` admits a core allocation, then the empty coalition has nonpositive worth `v ∅ ≤ 0`. -/
theorem IsInCore.empty_le_zero {v : Finset ι → ℝ} {x : ι → ℝ} (hx : IsInCore v x) :
    v ∅ ≤ 0 := by
  simpa using hx.le_sum ∅

/-- Coordinate decomposition `x i = v Finset.univ - ∑ j ∈ Finset.univ.erase i, x j` for any core
allocation `x`. -/
theorem IsInCore.eq_univ_sub_sum_erase [DecidableEq ι] {v : Finset ι → ℝ} {x : ι → ℝ}
    (hx : IsInCore v x) (i : ι) :
    x i = v Finset.univ - ∑ j ∈ Finset.univ.erase i, x j := by
  have hsum := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
  rw [isEfficient_iff.mp hx.isEfficient] at hsum
  linarith

/-- Coordinate upper bound `x i ≤ v Finset.univ - ∑ j ∈ Finset.univ.erase i, v {j}` for any core
allocation `x`. -/
theorem IsInCore.le_univ_sub_sum_erase [DecidableEq ι] {v : Finset ι → ℝ} {x : ι → ℝ}
    (hx : IsInCore v x) (i : ι) :
    x i ≤ v Finset.univ - ∑ j ∈ Finset.univ.erase i, v {j} := by
  rw [hx.eq_univ_sub_sum_erase i]
  have hle : ∑ j ∈ Finset.univ.erase i, v {j} ≤ ∑ j ∈ Finset.univ.erase i, x j :=
    Finset.sum_le_sum fun j _ ↦ hx.singleton_le j
  linarith

/-- Partition bound: if `x ∈ coreSet v` and `P` is a pairwise-disjoint family of coalitions whose
union is `Finset.univ`, then `∑ S ∈ P, v S ≤ v Finset.univ`. -/
theorem IsInCore.sum_le_univ_of_pairwiseDisjoint [DecidableEq ι] {v : Finset ι → ℝ} {x : ι → ℝ}
    (hx : IsInCore v x) {P : Finset (Finset ι)}
    (hdisj : (P : Set (Finset ι)).PairwiseDisjoint id)
    (hcov : P.biUnion id = Finset.univ) :
    ∑ S ∈ P, v S ≤ v Finset.univ := by
  calc
    ∑ S ∈ P, v S ≤ ∑ S ∈ P, ∑ i ∈ S, x i := Finset.sum_le_sum fun S _ ↦ hx.le_sum S
    _ = ∑ i ∈ P.biUnion id, x i := (Finset.sum_biUnion hdisj).symm
    _ = ∑ i, x i := by rw [hcov]
    _ = v Finset.univ := isEfficient_iff.mp hx.isEfficient

/-! ### Convexity, closedness, and compactness of the core -/

/-- Gillies' core `coreSet v` is a convex subset of `ι → ℝ`. -/
theorem convex_coreSet (v : Finset ι → ℝ) : Convex ℝ (coreSet v) := by
  intro x hx y hy a b ha hb hab
  rw [mem_coreSet_iff_forall_finset] at hx hy ⊢
  constructor
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.1, hy.1]
    rw [← add_mul, hab, one_mul]
  · intro S
    have hSx : a * v S ≤ a * ∑ i ∈ S, x i := mul_le_mul_of_nonneg_left (hx.2 S) ha
    have hSy : b * v S ≤ b * ∑ i ∈ S, y i := mul_le_mul_of_nonneg_left (hy.2 S) hb
    have hab_v : a * v S + b * v S = v S := by rw [← add_mul, hab, one_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith

/-- Gillies' core `coreSet v` is a closed subset of `ι → ℝ`. -/
theorem isClosed_coreSet (v : Finset ι → ℝ) : IsClosed (coreSet v) := by
  have heq : coreSet v =
      {x : ι → ℝ | ∑ i, x i = v Finset.univ} ∩
        ⋂ S : Finset ι, {x : ι → ℝ | v S ≤ ∑ i ∈ S, x i} := by
    ext x
    rw [mem_coreSet_iff_forall_finset]
    simp
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_eq (continuous_sum_eval Finset.univ) continuous_const
  · exact isClosed_iInter fun S ↦ isClosed_le continuous_const (continuous_sum_eval S)

/-- Gillies' core `coreSet v` is a compact subset of `ι → ℝ`. -/
theorem isCompact_coreSet (v : Finset ι → ℝ) : IsCompact (coreSet v) := by
  classical
  let box : Set (ι → ℝ) :=
    Set.pi Set.univ fun i ↦ Set.Icc (v {i}) (v Finset.univ - ∑ j ∈ Finset.univ.erase i, v {j})
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_coreSet v) ?_
  intro x hx i _
  have hxc : IsInCore v x := hx
  exact ⟨hxc.singleton_le i, hxc.le_univ_sub_sum_erase i⟩

end Fintype

end CoreDefinitions

/-! ### Marginal contribution vectors and the Shapley–Ichiishi theorem -/

section MarginalVectors

variable {ι : Type*} [Fintype ι]

/-- Coalition of strict predecessors of player `i` under a linear ordering
`σ : Fin (Fintype.card ι) ≃ ι`. -/
def predecessors (σ : Fin (Fintype.card ι) ≃ ι) (i : ι) : Finset ι :=
  Finset.univ.filter fun j ↦ σ.symm j < σ.symm i

/-- Definitional unfolding of `predecessors`. -/
theorem predecessors_def (σ : Fin (Fintype.card ι) ≃ ι) (i : ι) :
    predecessors σ i = Finset.univ.filter fun j ↦ σ.symm j < σ.symm i := by
  rfl

/-- Player `j` belongs to `predecessors σ i` iff `j` precedes `i` under `σ`. -/
@[simp, grind =]
theorem mem_predecessors_iff {σ : Fin (Fintype.card ι) ≃ ι} {i j : ι} :
    j ∈ predecessors σ i ↔ σ.symm j < σ.symm i := by
  rw [predecessors_def]
  simp

/-- No player is a strict predecessor of itself under `σ`. -/
theorem notMem_predecessors_self (σ : Fin (Fintype.card ι) ≃ ι) (i : ι) :
    i ∉ predecessors σ i := by
  simp

/-- The number of strict predecessors of `i` under `σ` equals the 0-based position
`(σ.symm i).val`. -/
theorem card_predecessors (σ : Fin (Fintype.card ι) ≃ ι) (i : ι) :
    (predecessors σ i).card = (σ.symm i : ℕ) := by
  classical
  have hbij : (predecessors σ i).image σ.symm = Finset.Iio (σ.symm i) := by
    ext m
    simp only [Finset.mem_image, mem_predecessors_iff, Finset.mem_Iio]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hm
      exact ⟨σ m, by simpa using hm, σ.symm_apply_apply m⟩
  rw [← Finset.card_image_of_injective _ σ.symm.injective, hbij, Fin.card_Iio]

private def prefixCoalition (σ : Fin (Fintype.card ι) ≃ ι) (k : ℕ) : Finset ι :=
  Finset.univ.filter fun j ↦ (σ.symm j : ℕ) < k

private lemma prefixCoalition_zero (σ : Fin (Fintype.card ι) ≃ ι) :
    prefixCoalition σ 0 = ∅ := by
  ext j
  simp [prefixCoalition]

private lemma prefixCoalition_card (σ : Fin (Fintype.card ι) ≃ ι) :
    prefixCoalition σ (Fintype.card ι) = Finset.univ := by
  ext j
  simp [prefixCoalition]

private lemma predecessors_eq_prefixCoalition (σ : Fin (Fintype.card ι) ≃ ι)
    (m : Fin (Fintype.card ι)) :
    predecessors σ (σ m) = prefixCoalition σ m.val := by
  ext j
  simp [predecessors_def, prefixCoalition]

private lemma notMem_prefixCoalition_apply (σ : Fin (Fintype.card ι) ≃ ι)
    (m : Fin (Fintype.card ι)) :
    σ m ∉ prefixCoalition σ m.val := by
  simp [prefixCoalition]

section DecidableEq

variable [DecidableEq ι]

/-- The *marginal contribution vector* of game `v` along ordering `σ : Fin (Fintype.card ι) ≃ ι`,
assigning to player `i` its marginal worth `v (insert i (predecessors σ i)) - v (predecessors σ i)`
upon joining its predecessors. -/
def marginalVector (v : Finset ι → ℝ) (σ : Fin (Fintype.card ι) ≃ ι) (i : ι) : ℝ :=
  v (insert i (predecessors σ i)) - v (predecessors σ i)

/-- Definitional unfolding of `marginalVector`. -/
theorem marginalVector_def (v : Finset ι → ℝ) (σ : Fin (Fintype.card ι) ≃ ι) (i : ι) :
    marginalVector v σ i = v (insert i (predecessors σ i)) - v (predecessors σ i) := by
  rfl

/-- Marginal contribution vector of the identically zero game is zero. -/
@[simp]
theorem marginalVector_zero (σ : Fin (Fintype.card ι) ≃ ι) (i : ι) :
    marginalVector (0 : Finset ι → ℝ) σ i = 0 := by
  rw [marginalVector_def]
  simp

private lemma prefixCoalition_succ_eq_insert (σ : Fin (Fintype.card ι) ≃ ι)
    (m : Fin (Fintype.card ι)) :
    prefixCoalition σ (m.val + 1) = insert (σ m) (prefixCoalition σ m.val) := by
  ext j
  simp only [prefixCoalition, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact Or.inr hlt
    · left
      apply σ.symm.injective
      ext
      simpa using heq
  · rintro (rfl | hlt)
    · simp
    · omega

/-- Telescoping identity: the coordinates of any marginal vector `marginalVector v σ` sum to
`v Finset.univ - v ∅`. -/
theorem sum_marginalVector (v : Finset ι → ℝ) (σ : Fin (Fintype.card ι) ≃ ι) :
    ∑ i, marginalVector v σ i = v Finset.univ - v ∅ := by
  rw [← Equiv.sum_comp σ]
  have hterm : ∀ m : Fin (Fintype.card ι),
      marginalVector v σ (σ m) =
        v (prefixCoalition σ (m.val + 1)) - v (prefixCoalition σ m.val) := by
    intro m
    rw [marginalVector_def, predecessors_eq_prefixCoalition, prefixCoalition_succ_eq_insert]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ v (prefixCoalition σ (k + 1)) - v (prefixCoalition σ k)) (Fintype.card ι)]
  rw [Finset.sum_range_sub (fun k ↦ v (prefixCoalition σ k)) (Fintype.card ι)]
  rw [prefixCoalition_card, prefixCoalition_zero]

/-- Every marginal contribution vector of a grounded game is efficient. -/
theorem isEfficient_marginalVector {v : Finset ι → ℝ} (hg : IsGrounded v)
    (σ : Fin (Fintype.card ι) ≃ ι) :
    IsEfficient v (marginalVector v σ) := by
  rw [isEfficient_iff, sum_marginalVector, isGrounded_iff.mp hg, sub_zero]

/-- **Shapley–Ichiishi Theorem**: in a grounded supermodular game, every marginal contribution
vector `marginalVector v σ` belongs to Gillies' core `coreSet v`. -/
theorem marginalVector_mem_coreSet_of_isSupermodularGame {v : Finset ι → ℝ}
    (hg : IsGrounded v) (hsm : IsSupermodularGame v) (σ : Fin (Fintype.card ι) ≃ ι) :
    marginalVector v σ ∈ coreSet v := by
  rw [mem_coreSet_iff_forall_finset]
  refine ⟨isEfficient_iff.mp (isEfficient_marginalVector hg σ), fun S ↦ ?_⟩
  suffices hind : ∀ k ≤ Fintype.card ι,
      v (S ∩ prefixCoalition σ k) ≤ ∑ i ∈ S ∩ prefixCoalition σ k, marginalVector v σ i by
    have hfinal := hind (Fintype.card ι) le_rfl
    simpa [prefixCoalition_card] using hfinal
  intro k
  induction k with
  | zero =>
    intro _
    simp [prefixCoalition_zero, isGrounded_iff.mp hg]
  | succ k ih =>
    intro hk
    let m : Fin (Fintype.card ι) := ⟨k, hk⟩
    have hk_le : k ≤ Fintype.card ι := Nat.le_of_lt hk
    have hstep := ih hk_le
    have hsucc : prefixCoalition σ (k + 1) = insert (σ m) (prefixCoalition σ k) :=
      prefixCoalition_succ_eq_insert σ m
    have hnotMem : σ m ∉ prefixCoalition σ k := notMem_prefixCoalition_apply σ m
    by_cases hxS : σ m ∈ S
    · have hinter_succ :
          S ∩ prefixCoalition σ (k + 1) = insert (σ m) (S ∩ prefixCoalition σ k) := by
        rw [hsucc, Finset.inter_insert_of_mem hxS]
      have hxnot : σ m ∉ S ∩ prefixCoalition σ k := by
        simp [hnotMem]
      rw [hinter_succ, Finset.sum_insert hxnot]
      have hmarg : marginalVector v σ (σ m) =
          v (insert (σ m) (prefixCoalition σ k)) - v (prefixCoalition σ k) := by
        rw [marginalVector_def, predecessors_eq_prefixCoalition]
      have hmono := hsm.marginal_mono (Finset.inter_subset_right (s₁ := S)) hnotMem
      linarith
    · have hinter_succ : S ∩ prefixCoalition σ (k + 1) = S ∩ prefixCoalition σ k := by
        rw [hsucc, Finset.inter_insert_of_notMem hxS]
      rwa [hinter_succ]

/-- Every grounded supermodular cooperative game has a nonempty core. -/
theorem nonempty_coreSet_of_isSupermodularGame {v : Finset ι → ℝ}
    (hg : IsGrounded v) (hsm : IsSupermodularGame v) :
    (coreSet v).Nonempty :=
  ⟨marginalVector v (Fintype.equivFin ι).symm,
    marginalVector_mem_coreSet_of_isSupermodularGame hg hsm (Fintype.equivFin ι).symm⟩

/-- On a player set of cardinality at most `2`, every grounded superadditive game is
supermodular. -/
theorem isSupermodularGame_of_card_le_two (hcard : Fintype.card ι ≤ 2) {v : Finset ι → ℝ}
    (hg : IsGrounded v) (hsa : IsSuperadditive v) :
    IsSupermodularGame v := by
  intro S T
  by_cases hdisj : Disjoint S T
  · have hinter : S ∩ T = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
    rw [hinter, isGrounded_iff.mp hg, add_zero]
    exact hsa hdisj
  · rw [Finset.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨a, haS, haT⟩
    by_cases hST : S ⊆ T
    · rw [Finset.union_eq_right.mpr hST, Finset.inter_eq_left.mpr hST]
      exact add_comm (v S) (v T) |>.le
    · by_cases hTS : T ⊆ S
      · rw [Finset.union_eq_left.mpr hTS, Finset.inter_eq_right.mpr hTS]
      · rcases Finset.not_subset.mp hST with ⟨b, hbS, hbT⟩
        rcases Finset.not_subset.mp hTS with ⟨c, hcT, hcS⟩
        have hab : a ≠ b := fun h ↦ hbT (h ▸ haT)
        have hac : a ≠ c := fun h ↦ hcS (h ▸ haS)
        have hbc : b ≠ c := fun h ↦ hbT (h ▸ hcT)
        have hthree : 3 ≤ ({a, b, c} : Finset ι).card := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
            Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
        have hle : ({a, b, c} : Finset ι).card ≤ Fintype.card ι := Finset.card_le_univ _
        omega

/-- Every grounded superadditive cooperative game with at most two players has a nonempty core. -/
theorem nonempty_coreSet_of_card_le_two (hcard : Fintype.card ι ≤ 2)
    {v : Finset ι → ℝ} (hg : IsGrounded v) (hsa : IsSuperadditive v) :
    (coreSet v).Nonempty :=
  nonempty_coreSet_of_isSupermodularGame hg (isSupermodularGame_of_card_le_two hcard hg hsa)

end DecidableEq

end MarginalVectors

/-! ### Three-player majority game counterexample with empty core -/

section MajorityGameCounterexample

/-- The three-player simple majority game on `Fin 3`, assigning worth `1` to coalitions of size at
least `2` and worth `0` otherwise. -/
def majorityGame3 (S : Finset (Fin 3)) : ℝ :=
  if 2 ≤ S.card then 1 else 0

/-- Definitional unfolding of `majorityGame3`. -/
theorem majorityGame3_def (S : Finset (Fin 3)) :
    majorityGame3 S = if 2 ≤ S.card then 1 else 0 := by
  rfl

/-- The three-player simple majority game is grounded (`majorityGame3 ∅ = 0`). -/
theorem isGrounded_majorityGame3 : IsGrounded majorityGame3 := by
  rw [isGrounded_iff, majorityGame3_def]
  simp

/-- The three-player simple majority game has an empty core (`coreSet majorityGame3 = ∅`). -/
theorem coreSet_majorityGame3_eq_empty : coreSet majorityGame3 = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_coreSet_iff_forall_finset] at hx
  rcases hx with ⟨heff, hcoal⟩
  have huniv : majorityGame3 Finset.univ = 1 := by
    rw [majorityGame3_def]
    simp
  rw [Fin.sum_univ_three, huniv] at heff
  have h01 := hcoal {0, 1}
  have h02 := hcoal {0, 2}
  have h12 := hcoal {1, 2}
  have hc01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have hc02 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have hc12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  have hs01 : ∑ i ∈ ({0, 1} : Finset (Fin 3)), x i = x 0 + x 1 := by
    rw [Finset.sum_pair (by decide)]
  have hs02 : ∑ i ∈ ({0, 2} : Finset (Fin 3)), x i = x 0 + x 2 := by
    rw [Finset.sum_pair (by decide)]
  have hs12 : ∑ i ∈ ({1, 2} : Finset (Fin 3)), x i = x 1 + x 2 := by
    rw [Finset.sum_pair (by decide)]
  simp only [majorityGame3_def, hc01, le_rfl, ↓reduceIte, hs01] at h01
  simp only [majorityGame3_def, hc02, le_rfl, ↓reduceIte, hs02] at h02
  simp only [majorityGame3_def, hc12, le_rfl, ↓reduceIte, hs12] at h12
  linarith

end MajorityGameCounterexample

end CooperativeGame
