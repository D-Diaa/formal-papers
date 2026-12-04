module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Cooperative Games with Transferable Utility

This module develops foundational infrastructure for cooperative games with transferable
utility (TU games) over an arbitrary player index type `ι` and payoff codomain `β`:

- **Core structure and algebraic operations (`GameTheory.TuGame`)**: coalition worth functions
  `val : Finset ι → β` normalized by `empty' : val ∅ = 0`, bundled with a `FunLike` coercion,
  extensionality (`ext`, `ext_iff`), and pointwise `Zero`, `Add`, `Neg`, `Sub`, `SMul`,
  `AddCommMonoid`, `AddCommGroup`, and `Module R` structures.
- **Marginal contributions and structural predicates**: `TuGame.marginalContrib`,
  `TuGame.IsSuperadditive`, `TuGame.IsStrictlySuperadditive`, `TuGame.IsAdditive`,
  `TuGame.IsConvex` (supermodularity), `TuGame.IsMonotonic`, `TuGame.IsDummyPlayer`, and
  `TuGame.IsNullPlayer`, each equipped with `_def`, `_iff`, and `.apply` projections.
- **Hierarchy, closure, additivity, dummy-player, and partition laws**: implication hierarchy,
  cone and module closure, singleton nonnegativity, additive singleton decomposition
  (`isAdditive_iff_eq_sum_singleton`), dummy-player coalitional sum
  (`IsDummyPlayer.eval_subset_eq_sum`), superadditive and strictly superadditive partition
  inequalities (`IsSuperadditive.sum_le_eval_biUnion`, `IsSuperadditive.sum_image_le_eval_biUnion`,
  `IsSuperadditive.eval_singleton_le_sub_of_partition`,
  `IsStrictlySuperadditive.sum_lt_eval_biUnion`), and the increasing-marginal-contribution
  characterization of convexity (`isConvex_iff_marginalContrib_mono`,
  `IsConvex.sub_le_sub_of_subset`).
- **Canonical game families and nontrivial witnesses**: `TuGame.ofWeight`, `TuGame.unanimity`,
  `TuGame.attachment`, and finite separation witnesses on `Fin 2` and `Fin 3`
  (`TuGame.negWeightFinTwo`, `TuGame.thresholdTwoFinThree`).

## Main declarations

- `GameTheory.TuGame`, `GameTheory.TuGame.ext`, `GameTheory.TuGame.ext_iff`,
  `GameTheory.TuGame.coe_mk`, `GameTheory.TuGame.map_empty`: TU-game carrier and `FunLike` API.
- `GameTheory.TuGame.marginalContrib`, `GameTheory.TuGame.IsSuperadditive`,
  `GameTheory.TuGame.IsStrictlySuperadditive`, `GameTheory.TuGame.IsAdditive`,
  `GameTheory.TuGame.IsConvex`, `GameTheory.TuGame.IsMonotonic`,
  `GameTheory.TuGame.IsDummyPlayer`, `GameTheory.TuGame.IsNullPlayer`: marginal contributions and
  cooperative TU-game predicates.
- `GameTheory.TuGame.isAdditive_iff_eq_sum_singleton`,
  `GameTheory.TuGame.IsDummyPlayer.eval_subset_eq_sum`,
  `GameTheory.TuGame.IsSuperadditive.sum_le_eval_biUnion`,
  `GameTheory.TuGame.IsSuperadditive.sum_image_le_eval_biUnion`,
  `GameTheory.TuGame.IsSuperadditive.eval_singleton_le_sub_of_partition`,
  `GameTheory.TuGame.IsStrictlySuperadditive.sum_lt_eval_biUnion`,
  `GameTheory.TuGame.isConvex_iff_marginalContrib_mono`,
  `GameTheory.TuGame.IsConvex.sub_le_sub_of_subset`: core structural theorems.
- `GameTheory.TuGame.ofWeight`, `GameTheory.TuGame.unanimity`, `GameTheory.TuGame.attachment`,
  `GameTheory.TuGame.negWeightFinTwo`, `GameTheory.TuGame.thresholdTwoFinThree`: canonical
  cooperative game families and finite separation witnesses.
-/

@[expose] public section

namespace GameTheory

/-- A cooperative game with transferable utility (TU game) on player index type $\iota$ taking
values in a zero-pointed codomain $\beta$: a coalition worth function
$v : \mathcal{P}_{\mathrm{fin}}(\iota) \to \beta$ normalized by $v(\emptyset) = 0$. -/
structure TuGame (ι : Type*) (β : Type*) [Zero β] where
  /-- Underlying coalition worth function $S \mapsto v(S)$. -/
  val : Finset ι → β
  /-- Empty-coalition normalization $v(\emptyset) = 0$. -/
  empty' : val ∅ = 0

namespace TuGame

section Basic

variable {ι β : Type*} [Zero β]

/-- Coercion of `TuGame ι β` to coalition functions `Finset ι → β`. -/
instance instFunLike : FunLike (TuGame ι β) (Finset ι) β where
  coe v := v.val
  coe_injective v w h := by cases v; cases w; congr

/-- Two TU games are equal if and only if they assign the same worth to every finite coalition. -/
@[ext] theorem ext {v w : TuGame ι β} (h : ∀ S, v S = w S) : v = w := DFunLike.ext v w h

/-- Evaluating a constructed TU game `TuGame.mk f hf` yields `f`. -/
@[simp, grind =] theorem coe_mk (f : Finset ι → β) (hf : f ∅ = 0) : ⇑(mk f hf) = f := rfl

/-- The raw `TuGame.val` projection agrees with function coercion. -/
@[simp, grind =] theorem val_eq_coe (v : TuGame ι β) : v.val = ⇑v := rfl

/-- Every TU game assigns worth `0` to the empty coalition. -/
@[simp, grind =] theorem map_empty (v : TuGame ι β) : v ∅ = 0 := v.empty'

/-- The identically zero TU game assigning `0` to every coalition. -/
instance instZero : Zero (TuGame ι β) where zero := ⟨0, rfl⟩

/-- `TuGame ι β` is inhabited by the zero game. -/
instance instInhabited : Inhabited (TuGame ι β) := ⟨0⟩

/-- Coercion of `0 : TuGame ι β` to a function is `0`. -/
@[norm_cast] theorem coe_zero : ⇑(0 : TuGame ι β) = 0 := rfl

/-- Pointwise evaluation of the zero TU game. -/
@[simp, grind =] theorem zero_apply (S : Finset ι) : (0 : TuGame ι β) S = 0 := rfl

/-- Pointwise scalar multiplication on TU games preserving `v ∅ = 0`. -/
instance instSMul {R : Type*} [SMulZeroClass R β] : SMul R (TuGame ι β) where
  smul a v := ⟨fun S ↦ a • v S, by rw [v.map_empty, smul_zero]⟩

/-- Coercion of a scalar multiple `a • v` to a function. -/
@[norm_cast] theorem coe_smul {R : Type*} [SMulZeroClass R β] (a : R) (v : TuGame ι β) :
    ⇑(a • v) = a • ⇑v := rfl

/-- Pointwise evaluation of a scalar multiple of a TU game. -/
@[simp, grind =] theorem smul_apply {R : Type*} [SMulZeroClass R β] (a : R) (v : TuGame ι β)
    (S : Finset ι) : (a • v) S = a • v S := rfl

end Basic

section AlgebraicOperations

variable {ι β : Type*}

/-- Pointwise addition of TU games over an `AddZeroClass` codomain. -/
instance instAdd [AddZeroClass β] : Add (TuGame ι β) where
  add v w := ⟨fun S ↦ v S + w S, by rw [v.map_empty, w.map_empty, add_zero]⟩

/-- Coercion of a sum of TU games to a function. -/
@[norm_cast] theorem coe_add [AddZeroClass β] (v w : TuGame ι β) : ⇑(v + w) = ⇑v + ⇑w := rfl

/-- Pointwise evaluation of the sum of two TU games. -/
@[simp, grind =] theorem add_apply [AddZeroClass β] (v w : TuGame ι β) (S : Finset ι) :
    (v + w) S = v S + w S := rfl

/-- Pointwise negation of a TU game over a `NegZeroClass` codomain. -/
instance instNeg [NegZeroClass β] : Neg (TuGame ι β) where
  neg v := ⟨fun S ↦ -v S, by rw [v.map_empty, neg_zero]⟩

/-- Coercion of the negation of a TU game to a function. -/
@[norm_cast] theorem coe_neg [NegZeroClass β] (v : TuGame ι β) : ⇑(-v) = -⇑v := rfl

/-- Pointwise evaluation of the negation of a TU game. -/
@[simp, grind =] theorem neg_apply [NegZeroClass β] (v : TuGame ι β) (S : Finset ι) :
    (-v) S = -v S := rfl

/-- Pointwise subtraction of TU games over a `SubNegZeroMonoid` codomain. -/
instance instSub [SubNegZeroMonoid β] : Sub (TuGame ι β) where
  sub v w := ⟨fun S ↦ v S - w S, by rw [v.map_empty, w.map_empty, sub_zero]⟩

/-- Coercion of a difference of TU games to a function. -/
@[norm_cast] theorem coe_sub [SubNegZeroMonoid β] (v w : TuGame ι β) :
    ⇑(v - w) = ⇑v - ⇑w := rfl

/-- Pointwise evaluation of the difference of two TU games. -/
@[simp, grind =] theorem sub_apply [SubNegZeroMonoid β] (v w : TuGame ι β) (S : Finset ι) :
    (v - w) S = v S - w S := rfl

/-- Pointwise `ℕ`-scalar multiplication on TU games. -/
instance instSMulNat [AddCommMonoid β] : SMul ℕ (TuGame ι β) where
  smul n v := ⟨fun S ↦ n • v S, by rw [v.map_empty, nsmul_zero]⟩

/-- Pointwise `ℤ`-scalar multiplication on TU games. -/
instance instSMulInt [AddCommGroup β] : SMul ℤ (TuGame ι β) where
  smul z v := ⟨fun S ↦ z • v S, by rw [v.map_empty, zsmul_zero]⟩

/-- Pointwise additive commutative monoid structure on `TuGame ι β`. -/
instance instAddCommMonoid [AddCommMonoid β] : AddCommMonoid (TuGame ι β) :=
  DFunLike.coe_injective.addCommMonoid _ coe_zero coe_add fun _ _ ↦ rfl

/-- Pointwise evaluation of a finite sum of TU games. -/
@[simp, grind =] theorem sum_apply {κ : Type*} [AddCommMonoid β] (s : Finset κ)
    (f : κ → TuGame ι β) (S : Finset ι) : (∑ k ∈ s, f k) S = ∑ k ∈ s, f k S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s' hks ih => simp [Finset.sum_insert hks, ih]

/-- Pointwise additive commutative group structure on `TuGame ι β`. -/
instance instAddCommGroup [AddCommGroup β] : AddCommGroup (TuGame ι β) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise `R`-module structure on `TuGame ι β`. -/
instance instModule {R : Type*} [Semiring R] [AddCommMonoid β] [Module R β] :
    Module R (TuGame ι β) :=
  DFunLike.coe_injective.module R ⟨⟨DFunLike.coe, coe_zero⟩, coe_add⟩ coe_smul

end AlgebraicOperations

section MarginalAndPredicates

variable {ι β : Type*} [Zero β]

/-- Marginal contribution $v(S \cup \{i\}) - v(S)$ of player $i$ joining coalition $S$. -/
def marginalContrib [DecidableEq ι] [Sub β] (v : TuGame ι β) (i : ι) (S : Finset ι) : β :=
  v (insert i S) - v S

/-- Definitional equality for `TuGame.marginalContrib`. -/
theorem marginalContrib_def [DecidableEq ι] [Sub β] (v : TuGame ι β) (i : ι) (S : Finset ι) :
    v.marginalContrib i S = v (insert i S) - v S := rfl

/-- Pointwise evaluation of `TuGame.marginalContrib`. -/
@[grind =] theorem marginalContrib_apply [DecidableEq ι] [Sub β] {v : TuGame ι β} {i : ι}
    {S : Finset ι} : v.marginalContrib i S = v (insert i S) - v S := rfl

/-- A TU game $v$ is *superadditive* if $v(S) + v(Q) \le v(S \cup Q)$ for all disjoint finite
coalitions $S$ and $Q$. -/
def IsSuperadditive [DecidableEq ι] [Add β] [LE β] (v : TuGame ι β) : Prop :=
  ∀ ⦃S Q : Finset ι⦄, Disjoint S Q → v S + v Q ≤ v (S ∪ Q)

/-- Definitional equality for `TuGame.IsSuperadditive`. -/
theorem isSuperadditive_def [DecidableEq ι] [Add β] [LE β] (v : TuGame ι β) :
    v.IsSuperadditive = (∀ ⦃S Q : Finset ι⦄, Disjoint S Q → v S + v Q ≤ v (S ∪ Q)) := rfl

/-- Logical characterization of `TuGame.IsSuperadditive`. -/
theorem isSuperadditive_iff [DecidableEq ι] [Add β] [LE β] {v : TuGame ι β} :
    v.IsSuperadditive ↔ ∀ ⦃S Q : Finset ι⦄, Disjoint S Q → v S + v Q ≤ v (S ∪ Q) := Iff.rfl

/-- Direct application of `TuGame.IsSuperadditive` to disjoint coalitions $S$ and $Q$. -/
theorem IsSuperadditive.apply [DecidableEq ι] [Add β] [LE β] {v : TuGame ι β}
    (hv : v.IsSuperadditive) {S Q : Finset ι} (hSQ : Disjoint S Q) :
    v S + v Q ≤ v (S ∪ Q) := hv hSQ

/-- A TU game $v$ is *strictly superadditive* if $v(S) + v(Q) < v(S \cup Q)$ for all disjoint
nonempty finite coalitions $S$ and $Q$. -/
def IsStrictlySuperadditive [DecidableEq ι] [Add β] [LT β] (v : TuGame ι β) : Prop :=
  ∀ ⦃S Q : Finset ι⦄, S.Nonempty → Q.Nonempty → Disjoint S Q → v S + v Q < v (S ∪ Q)

/-- Definitional equality for `TuGame.IsStrictlySuperadditive`. -/
theorem isStrictlySuperadditive_def [DecidableEq ι] [Add β] [LT β] (v : TuGame ι β) :
    v.IsStrictlySuperadditive =
      (∀ ⦃S Q : Finset ι⦄, S.Nonempty → Q.Nonempty → Disjoint S Q → v S + v Q < v (S ∪ Q)) := rfl

/-- Logical characterization of `TuGame.IsStrictlySuperadditive`. -/
theorem isStrictlySuperadditive_iff [DecidableEq ι] [Add β] [LT β] {v : TuGame ι β} :
    v.IsStrictlySuperadditive ↔
      ∀ ⦃S Q : Finset ι⦄, S.Nonempty → Q.Nonempty → Disjoint S Q → v S + v Q < v (S ∪ Q) :=
  Iff.rfl

/-- Direct application of `TuGame.IsStrictlySuperadditive` to nonempty disjoint coalitions. -/
theorem IsStrictlySuperadditive.apply [DecidableEq ι] [Add β] [LT β] {v : TuGame ι β}
    (hv : v.IsStrictlySuperadditive) {S Q : Finset ι} (hS : S.Nonempty) (hQ : Q.Nonempty)
    (hSQ : Disjoint S Q) : v S + v Q < v (S ∪ Q) := hv hS hQ hSQ

/-- A TU game $v$ is *additive* (modular) if $v(S \cup Q) = v(S) + v(Q)$ for all disjoint finite
coalitions $S$ and $Q$. -/
def IsAdditive [DecidableEq ι] [Add β] (v : TuGame ι β) : Prop :=
  ∀ ⦃S Q : Finset ι⦄, Disjoint S Q → v (S ∪ Q) = v S + v Q

/-- Definitional equality for `TuGame.IsAdditive`. -/
theorem isAdditive_def [DecidableEq ι] [Add β] (v : TuGame ι β) :
    v.IsAdditive = (∀ ⦃S Q : Finset ι⦄, Disjoint S Q → v (S ∪ Q) = v S + v Q) := rfl

/-- Logical characterization of `TuGame.IsAdditive`. -/
theorem isAdditive_iff [DecidableEq ι] [Add β] {v : TuGame ι β} :
    v.IsAdditive ↔ ∀ ⦃S Q : Finset ι⦄, Disjoint S Q → v (S ∪ Q) = v S + v Q := Iff.rfl

/-- Direct application of `TuGame.IsAdditive` to disjoint coalitions $S$ and $Q$. -/
theorem IsAdditive.apply [DecidableEq ι] [Add β] {v : TuGame ι β} (hv : v.IsAdditive)
    {S Q : Finset ι} (hSQ : Disjoint S Q) : v (S ∪ Q) = v S + v Q := hv hSQ

/-- A TU game $v$ is *convex* (supermodular) if $v(S) + v(Q) \le v(S \cup Q) + v(S \cap Q)$ for
all finite coalitions $S$ and $Q$. -/
def IsConvex [DecidableEq ι] [Add β] [LE β] (v : TuGame ι β) : Prop :=
  ∀ ⦃S Q : Finset ι⦄, v S + v Q ≤ v (S ∪ Q) + v (S ∩ Q)

/-- Definitional equality for `TuGame.IsConvex`. -/
theorem isConvex_def [DecidableEq ι] [Add β] [LE β] (v : TuGame ι β) :
    v.IsConvex = (∀ ⦃S Q : Finset ι⦄, v S + v Q ≤ v (S ∪ Q) + v (S ∩ Q)) := rfl

/-- Logical characterization of `TuGame.IsConvex`. -/
theorem isConvex_iff [DecidableEq ι] [Add β] [LE β] {v : TuGame ι β} :
    v.IsConvex ↔ ∀ ⦃S Q : Finset ι⦄, v S + v Q ≤ v (S ∪ Q) + v (S ∩ Q) := Iff.rfl

/-- Direct application of `TuGame.IsConvex` to coalitions $S$ and $Q$. -/
theorem IsConvex.apply [DecidableEq ι] [Add β] [LE β] {v : TuGame ι β} (hv : v.IsConvex)
    (S Q : Finset ι) : v S + v Q ≤ v (S ∪ Q) + v (S ∩ Q) := hv (S := S) (Q := Q)

/-- A TU game $v$ is *monotonic* if $S \subseteq Q \implies v(S) \le v(Q)$ for all finite
coalitions $S$ and $Q$. -/
def IsMonotonic [LE β] (v : TuGame ι β) : Prop := ∀ ⦃S Q : Finset ι⦄, S ⊆ Q → v S ≤ v Q

/-- Definitional equality for `TuGame.IsMonotonic`. -/
theorem isMonotonic_def [LE β] (v : TuGame ι β) :
    v.IsMonotonic = (∀ ⦃S Q : Finset ι⦄, S ⊆ Q → v S ≤ v Q) := rfl

/-- Logical characterization of `TuGame.IsMonotonic`. -/
theorem isMonotonic_iff [LE β] {v : TuGame ι β} :
    v.IsMonotonic ↔ ∀ ⦃S Q : Finset ι⦄, S ⊆ Q → v S ≤ v Q := Iff.rfl

/-- Direct application of `TuGame.IsMonotonic` to $S \subseteq Q$. -/
theorem IsMonotonic.apply [LE β] {v : TuGame ι β} (hv : v.IsMonotonic) {S Q : Finset ι}
    (hSQ : S ⊆ Q) : v S ≤ v Q := hv hSQ

/-- Player $i$ is a *dummy player* in TU game $v$ if $v(S \cup \{i\}) = v(S) + v(\{i\})$ for
every finite coalition $S$ not containing $i$. -/
def IsDummyPlayer [DecidableEq ι] [Add β] (v : TuGame ι β) (i : ι) : Prop :=
  ∀ S : Finset ι, i ∉ S → v (insert i S) = v S + v {i}

/-- Definitional equality for `TuGame.IsDummyPlayer`. -/
theorem isDummyPlayer_def [DecidableEq ι] [Add β] (v : TuGame ι β) (i : ι) :
    v.IsDummyPlayer i = (∀ S : Finset ι, i ∉ S → v (insert i S) = v S + v {i}) := rfl

/-- Logical characterization of `TuGame.IsDummyPlayer`. -/
theorem isDummyPlayer_iff [DecidableEq ι] [Add β] {v : TuGame ι β} {i : ι} :
    v.IsDummyPlayer i ↔ ∀ S : Finset ι, i ∉ S → v (insert i S) = v S + v {i} := Iff.rfl

/-- Direct application of `TuGame.IsDummyPlayer` at a coalition $S$ not containing $i$. -/
theorem IsDummyPlayer.apply [DecidableEq ι] [Add β] {v : TuGame ι β} {i : ι}
    (hv : v.IsDummyPlayer i) {S : Finset ι} (hi : i ∉ S) : v (insert i S) = v S + v {i} := hv S hi

/-- Player $i$ is a *null player* in TU game $v$ if $v(S \cup \{i\}) = v(S)$ for every finite
coalition $S$. -/
def IsNullPlayer [DecidableEq ι] (v : TuGame ι β) (i : ι) : Prop :=
  ∀ S : Finset ι, v (insert i S) = v S

/-- Definitional equality for `TuGame.IsNullPlayer`. -/
theorem isNullPlayer_def [DecidableEq ι] (v : TuGame ι β) (i : ι) :
    v.IsNullPlayer i = (∀ S : Finset ι, v (insert i S) = v S) := rfl

/-- Logical characterization of `TuGame.IsNullPlayer`. -/
theorem isNullPlayer_iff [DecidableEq ι] {v : TuGame ι β} {i : ι} :
    v.IsNullPlayer i ↔ ∀ S : Finset ι, v (insert i S) = v S := Iff.rfl

/-- Direct application of `TuGame.IsNullPlayer` at an arbitrary coalition $S$. -/
theorem IsNullPlayer.apply [DecidableEq ι] {v : TuGame ι β} {i : ι}
    (hv : v.IsNullPlayer i) (S : Finset ι) : v (insert i S) = v S := hv S

/-- A null player always has singleton worth $v(\{i\}) = 0$. -/
theorem IsNullPlayer.eval_singleton_eq_zero [DecidableEq ι] {v : TuGame ι β} {i : ι}
    (hv : v.IsNullPlayer i) : v {i} = 0 := by
  simpa only [Finset.insert_empty, map_empty] using hv ∅

end MarginalAndPredicates

section MarginalLemmas

variable {ι β : Type*}

/-- The marginal contribution of $i$ to the empty coalition equals the singleton worth
$v(\{i\})$. -/
theorem marginalContrib_empty [DecidableEq ι] [SubNegZeroMonoid β] (v : TuGame ι β) (i : ι) :
    v.marginalContrib i ∅ = v {i} := by
  rw [marginalContrib_def, Finset.insert_empty, map_empty, sub_zero]

/-- If $i \in S$, then player $i$'s marginal contribution to $S$ is $0$. -/
@[simp, grind =] theorem marginalContrib_of_mem [DecidableEq ι] [AddGroup β] (v : TuGame ι β)
    {i : ι} {S : Finset ι} (hi : i ∈ S) : v.marginalContrib i S = 0 := by
  rw [marginalContrib_def, Finset.insert_eq_of_mem hi, sub_self]

/-- Adding the marginal contribution of $i$ to $v(S)$ recovers $v(S \cup \{i\})$. -/
theorem add_marginalContrib [DecidableEq ι] [AddCommGroup β] (v : TuGame ι β) (i : ι)
    (S : Finset ι) : v S + v.marginalContrib i S = v (insert i S) := add_sub_cancel _ _

/-- Adding $v(S)$ on the right of `marginalContrib v i S` recovers $v(S \cup \{i\})$. -/
theorem marginalContrib_add_self [DecidableEq ι] [AddGroup β] (v : TuGame ι β) (i : ι)
    (S : Finset ι) : v.marginalContrib i S + v S = v (insert i S) := sub_add_cancel _ _

/-- Marginal contributions vanish identically for the zero TU game. -/
@[simp] theorem marginalContrib_zero [DecidableEq ι] [AddGroup β] (i : ι) (S : Finset ι) :
    (0 : TuGame ι β).marginalContrib i S = 0 := by
  rw [marginalContrib_def, zero_apply, zero_apply, sub_self]

/-- Marginal contributions distribute over addition of TU games. -/
@[simp] theorem marginalContrib_add [DecidableEq ι] [AddCommGroup β] (v w : TuGame ι β) (i : ι)
    (S : Finset ι) :
    (v + w).marginalContrib i S = v.marginalContrib i S + w.marginalContrib i S := by
  simp only [marginalContrib_def, add_apply]; abel

/-- Marginal contributions commute with negation of TU games. -/
@[simp] theorem marginalContrib_neg [DecidableEq ι] [AddCommGroup β] (v : TuGame ι β) (i : ι)
    (S : Finset ι) : (-v).marginalContrib i S = -v.marginalContrib i S := by
  simp only [marginalContrib_def, neg_apply]; abel

/-- Marginal contributions distribute over subtraction of TU games. -/
@[simp] theorem marginalContrib_sub [DecidableEq ι] [AddCommGroup β] (v w : TuGame ι β) (i : ι)
    (S : Finset ι) :
    (v - w).marginalContrib i S = v.marginalContrib i S - w.marginalContrib i S := by
  simp only [marginalContrib_def, sub_apply]; abel

/-- Marginal contributions commute with scalar multiplication on TU games. -/
@[simp] theorem marginalContrib_smul {R : Type*} [DecidableEq ι] [AddGroup β] [DistribSMul R β]
    (a : R) (v : TuGame ι β) (i : ι) (S : Finset ι) :
    (a • v).marginalContrib i S = a • v.marginalContrib i S := by
  simp only [marginalContrib_def, smul_apply, smul_sub]

end MarginalLemmas

section HierarchyAndClosure

variable {ι β : Type*}

/-- Every additive TU game over a preordered additive codomain is superadditive. -/
theorem IsAdditive.isSuperadditive [DecidableEq ι] [Zero β] [Add β] [Preorder β]
    {v : TuGame ι β} (hv : v.IsAdditive) : v.IsSuperadditive :=
  fun _ _ hSQ ↦ le_of_eq (hv hSQ).symm

/-- Every additive TU game satisfies the modular identity
$v(S \cup Q) + v(S \cap Q) = v(S) + v(Q)$. -/
theorem IsAdditive.eval_union_add_inter [DecidableEq ι] [AddCommMonoid β] {v : TuGame ι β}
    (hv : v.IsAdditive) (S Q : Finset ι) : v (S ∪ Q) + v (S ∩ Q) = v S + v Q := by
  have h1 : v (S ∪ Q) = v (S \ Q) + v Q := by
    have h := hv (disjoint_sdiff_self_left : Disjoint (S \ Q) Q)
    rwa [Finset.sdiff_union_self_eq_union] at h
  have h2 : v S = v (S \ Q) + v (S ∩ Q) := by
    have h := hv (disjoint_sdiff_self_left.mono_right Finset.inter_subset_right :
      Disjoint (S \ Q) (S ∩ Q))
    rwa [Finset.sdiff_union_inter] at h
  rw [h1, h2]
  exact add_right_comm (v (S \ Q)) (v Q) (v (S ∩ Q))

/-- Every additive TU game over a preordered commutative additive monoid is convex. -/
theorem IsAdditive.isConvex [DecidableEq ι] [AddCommMonoid β] [Preorder β] {v : TuGame ι β}
    (hv : v.IsAdditive) : v.IsConvex :=
  fun S Q ↦ le_of_eq (hv.eval_union_add_inter S Q).symm

/-- Every convex TU game over an `AddZeroClass` is superadditive. -/
theorem IsConvex.isSuperadditive [DecidableEq ι] [AddZeroClass β] [LE β] {v : TuGame ι β}
    (hv : v.IsConvex) : v.IsSuperadditive := by
  intro S Q hSQ
  have h := hv.apply S Q
  rwa [Finset.disjoint_iff_inter_eq_empty.mp hSQ, map_empty, add_zero] at h

/-- Every strictly superadditive TU game over a preordered `AddZeroClass` is superadditive. -/
theorem IsStrictlySuperadditive.isSuperadditive [DecidableEq ι] [AddZeroClass β] [Preorder β]
    {v : TuGame ι β} (hv : v.IsStrictlySuperadditive) : v.IsSuperadditive := by
  intro S Q hSQ
  by_cases hS : S.Nonempty
  · by_cases hQ : Q.Nonempty
    · exact le_of_lt (hv hS hQ hSQ)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hQ, map_empty, add_zero, Finset.union_empty]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, map_empty, zero_add, Finset.empty_union]

/-- Every null player is a dummy player. -/
theorem IsNullPlayer.isDummyPlayer [DecidableEq ι] [AddZeroClass β] {v : TuGame ι β} {i : ι}
    (hv : v.IsNullPlayer i) : v.IsDummyPlayer i := by
  intro S _; rw [hv S, hv.eval_singleton_eq_zero, add_zero]

/-- A dummy player with zero singleton worth $v(\{i\}) = 0$ is a null player. -/
theorem IsDummyPlayer.isNullPlayer_of_singleton_eq_zero [DecidableEq ι] [AddZeroClass β]
    {v : TuGame ι β} {i : ι} (hv : v.IsDummyPlayer i) (h0 : v {i} = 0) :
    v.IsNullPlayer i := by
  intro S
  by_cases hi : i ∈ S
  · rw [Finset.insert_eq_of_mem hi]
  · rw [hv S hi, h0, add_zero]

/-- A player is a null player if and only if they are a dummy player with singleton worth $0$. -/
theorem isNullPlayer_iff_isDummyPlayer_and_singleton_eq_zero [DecidableEq ι] [AddZeroClass β]
    {v : TuGame ι β} {i : ι} : v.IsNullPlayer i ↔ v.IsDummyPlayer i ∧ v {i} = 0 :=
  ⟨fun h ↦ ⟨h.isDummyPlayer, h.eval_singleton_eq_zero⟩,
    fun ⟨h1, h2⟩ ↦ h1.isNullPlayer_of_singleton_eq_zero h2⟩

/-- The zero TU game is superadditive. -/
theorem isSuperadditive_zero [DecidableEq ι] [AddZeroClass β] [Preorder β] :
    (0 : TuGame ι β).IsSuperadditive := fun _ _ _ ↦ by simp only [zero_apply, add_zero, le_rfl]

/-- The sum of two superadditive TU games is superadditive. -/
theorem IsSuperadditive.add [DecidableEq ι] [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β]
    {v w : TuGame ι β} (hv : v.IsSuperadditive) (hw : w.IsSuperadditive) :
    (v + w).IsSuperadditive := by
  intro S Q hSQ; simp only [add_apply]
  calc
    (v S + w S) + (v Q + w Q) = (v S + v Q) + (w S + w Q) := add_add_add_comm _ _ _ _
    _ ≤ v (S ∪ Q) + w (S ∪ Q) := add_le_add (hv hSQ) (hw hSQ)

/-- Nonnegative scalar multiples preserve superadditivity. -/
theorem IsSuperadditive.smul {R : Type*} [DecidableEq ι] [Zero R] [Preorder R] [AddZeroClass β]
    [Preorder β] [DistribSMul R β] [PosSMulMono R β] {v : TuGame ι β} (hv : v.IsSuperadditive)
    {a : R} (ha : 0 ≤ a) : (a • v).IsSuperadditive := by
  intro S Q hSQ; simp only [smul_apply, ← smul_add]
  exact smul_le_smul_of_nonneg_left (hv hSQ) ha

/-- Finite sums of superadditive TU games are superadditive. -/
theorem isSuperadditive_sum {κ : Type*} [DecidableEq ι] [AddCommMonoid β] [Preorder β]
    [IsOrderedAddMonoid β] (s : Finset κ) {f : κ → TuGame ι β}
    (hf : ∀ k ∈ s, (f k).IsSuperadditive) : (∑ k ∈ s, f k).IsSuperadditive := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isSuperadditive_zero
  | @insert k s' hks ih =>
    rw [Finset.sum_insert hks]
    exact (hf k (Finset.mem_insert_self k s')).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The zero TU game is convex. -/
theorem isConvex_zero [DecidableEq ι] [AddZeroClass β] [Preorder β] :
    (0 : TuGame ι β).IsConvex := fun _ _ ↦ by simp only [zero_apply, add_zero, le_rfl]

/-- The sum of two convex TU games is convex. -/
theorem IsConvex.add [DecidableEq ι] [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β]
    {v w : TuGame ι β} (hv : v.IsConvex) (hw : w.IsConvex) : (v + w).IsConvex := by
  intro S Q; simp only [add_apply]
  calc
    (v S + w S) + (v Q + w Q) = (v S + v Q) + (w S + w Q) := add_add_add_comm _ _ _ _
    _ ≤ (v (S ∪ Q) + v (S ∩ Q)) + (w (S ∪ Q) + w (S ∩ Q)) :=
      add_le_add (hv.apply S Q) (hw.apply S Q)
    _ = (v (S ∪ Q) + w (S ∪ Q)) + (v (S ∩ Q) + w (S ∩ Q)) := add_add_add_comm _ _ _ _

/-- Nonnegative scalar multiples preserve convexity. -/
theorem IsConvex.smul {R : Type*} [DecidableEq ι] [Zero R] [Preorder R] [AddZeroClass β]
    [Preorder β] [DistribSMul R β] [PosSMulMono R β] {v : TuGame ι β} (hv : v.IsConvex) {a : R}
    (ha : 0 ≤ a) : (a • v).IsConvex := by
  intro S Q; simp only [smul_apply, ← smul_add]
  exact smul_le_smul_of_nonneg_left (hv.apply S Q) ha

/-- Finite sums of convex TU games are convex. -/
theorem isConvex_sum {κ : Type*} [DecidableEq ι] [AddCommMonoid β] [Preorder β]
    [IsOrderedAddMonoid β] (s : Finset κ) {f : κ → TuGame ι β}
    (hf : ∀ k ∈ s, (f k).IsConvex) : (∑ k ∈ s, f k).IsConvex := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isConvex_zero
  | @insert k s' hks ih =>
    rw [Finset.sum_insert hks]
    exact (hf k (Finset.mem_insert_self k s')).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The zero TU game is additive. -/
theorem isAdditive_zero [DecidableEq ι] [AddZeroClass β] : (0 : TuGame ι β).IsAdditive :=
  fun _ _ _ ↦ by simp only [zero_apply, add_zero]

/-- The sum of two additive TU games is additive. -/
theorem IsAdditive.add [DecidableEq ι] [AddCommMonoid β] {v w : TuGame ι β}
    (hv : v.IsAdditive) (hw : w.IsAdditive) : (v + w).IsAdditive := by
  intro S Q hSQ; simp only [add_apply, hv hSQ, hw hSQ]; exact add_add_add_comm _ _ _ _

/-- The negation of an additive TU game is additive. -/
theorem IsAdditive.neg [DecidableEq ι] [AddCommGroup β] {v : TuGame ι β} (hv : v.IsAdditive) :
    (-v).IsAdditive := fun _ _ hSQ ↦ by simp only [neg_apply, hv hSQ, neg_add]

/-- The difference of two additive TU games is additive. -/
theorem IsAdditive.sub [DecidableEq ι] [AddCommGroup β] {v w : TuGame ι β}
    (hv : v.IsAdditive) (hw : w.IsAdditive) : (v - w).IsAdditive := by
  intro S Q hSQ; simp only [sub_apply, hv hSQ, hw hSQ]; abel

/-- Arbitrary scalar multiples preserve additivity. -/
theorem IsAdditive.smul {R : Type*} [DecidableEq ι] [AddZeroClass β] [DistribSMul R β]
    {v : TuGame ι β} (hv : v.IsAdditive) (a : R) : (a • v).IsAdditive :=
  fun _ _ hSQ ↦ by simp only [smul_apply, hv hSQ, smul_add]

/-- Finite sums of additive TU games are additive. -/
theorem isAdditive_sum {κ : Type*} [DecidableEq ι] [AddCommMonoid β] (s : Finset κ)
    {f : κ → TuGame ι β} (hf : ∀ k ∈ s, (f k).IsAdditive) : (∑ k ∈ s, f k).IsAdditive := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isAdditive_zero
  | @insert k s' hks ih =>
    rw [Finset.sum_insert hks]
    exact (hf k (Finset.mem_insert_self k s')).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Arbitrary linear combinations `a • v + b • w` of additive TU games are additive. -/
theorem IsAdditive.smul_add_smul {R : Type*} [DecidableEq ι] [AddCommMonoid β]
    [DistribSMul R β] {v w : TuGame ι β} (hv : v.IsAdditive) (hw : w.IsAdditive) (a b : R) :
    (a • v + b • w).IsAdditive := (hv.smul a).add (hw.smul b)

/-- The zero TU game is monotonic. -/
theorem isMonotonic_zero [Zero β] [Preorder β] : (0 : TuGame ι β).IsMonotonic :=
  fun _ _ _ ↦ le_rfl

/-- The sum of two monotonic TU games is monotonic. -/
theorem IsMonotonic.add [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β]
    {v w : TuGame ι β} (hv : v.IsMonotonic) (hw : w.IsMonotonic) : (v + w).IsMonotonic :=
  fun _ _ hSQ ↦ add_le_add (hv hSQ) (hw hSQ)

/-- Nonnegative scalar multiples preserve monotonicity. -/
theorem IsMonotonic.smul {R : Type*} [Zero R] [Preorder R] [Zero β] [Preorder β] [SMulZeroClass R β]
    [PosSMulMono R β] {v : TuGame ι β} (hv : v.IsMonotonic) {a : R} (ha : 0 ≤ a) :
    (a • v).IsMonotonic := fun _ _ hSQ ↦ smul_le_smul_of_nonneg_left (hv hSQ) ha

/-- Finite sums of monotonic TU games are monotonic. -/
theorem isMonotonic_sum {κ : Type*} [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β]
    (s : Finset κ) {f : κ → TuGame ι β} (hf : ∀ k ∈ s, (f k).IsMonotonic) :
    (∑ k ∈ s, f k).IsMonotonic := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isMonotonic_zero
  | @insert k s' hks ih =>
    rw [Finset.sum_insert hks]
    exact (hf k (Finset.mem_insert_self k s')).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Every monotonic TU game takes nonnegative values on all coalitions. -/
theorem IsMonotonic.nonneg [Zero β] [LE β] {v : TuGame ι β} (hv : v.IsMonotonic)
    (S : Finset ι) : 0 ≤ v S := by
  simpa only [map_empty] using hv (Finset.empty_subset S)

/-- In a superadditive game, every coalition worth is bounded below by the sum of its singleton
worths. -/
theorem IsSuperadditive.sum_singleton_le [DecidableEq ι] [AddCommMonoid β] [Preorder β]
    [IsOrderedAddMonoid β] {v : TuGame ι β} (hv : v.IsSuperadditive) (S : Finset ι) :
    ∑ i ∈ S, v {i} ≤ v S := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, map_empty, le_rfl]
  | @insert i S' hi ih =>
    rw [Finset.sum_insert hi, ← Finset.singleton_union]
    exact (add_le_add_right ih (v {i})).trans (hv (Finset.disjoint_singleton_left.mpr hi))

/-- A superadditive game is nonnegative on any coalition $S$ whose players all have nonnegative
singleton worths. -/
theorem IsSuperadditive.nonneg_of_forall_singleton_nonneg [DecidableEq ι] [AddCommMonoid β]
    [Preorder β] [IsOrderedAddMonoid β] {v : TuGame ι β} (hv : v.IsSuperadditive)
    {S : Finset ι} (h : ∀ i ∈ S, 0 ≤ v {i}) : 0 ≤ v S :=
  (Finset.sum_nonneg h).trans (hv.sum_singleton_le S)

end HierarchyAndClosure

section AdditiveDummyAndPartitions

variable {ι β : Type*}

/-- Every additive TU game evaluates a coalition $S$ to the sum of its singleton worths. -/
theorem IsAdditive.eval_eq_sum [DecidableEq ι] [AddCommMonoid β] {v : TuGame ι β}
    (hv : v.IsAdditive) (S : Finset ι) : v S = ∑ i ∈ S, v {i} := by
  induction S using Finset.induction_on with
  | empty => simp only [map_empty, Finset.sum_empty]
  | @insert i S' hi ih =>
    rw [Finset.sum_insert hi, ← Finset.singleton_union,
      hv (Finset.disjoint_singleton_left.mpr hi), ih]

/-- Characterization of additive TU games via singleton sums. -/
theorem isAdditive_iff_eq_sum_singleton [DecidableEq ι] [AddCommMonoid β] {v : TuGame ι β} :
    v.IsAdditive ↔ ∀ S : Finset ι, v S = ∑ i ∈ S, v {i} :=
  ⟨IsAdditive.eval_eq_sum, fun h S Q hSQ ↦ by rw [h (S ∪ Q), h S, h Q, Finset.sum_union hSQ]⟩

/-- If every player in coalition $T$ is a dummy player in $v$, then $v(T)$ equals the sum of
their singleton worths. -/
theorem IsDummyPlayer.eval_subset_eq_sum [DecidableEq ι] [AddCommMonoid β] {v : TuGame ι β}
    {T : Finset ι} (hT : ∀ j ∈ T, v.IsDummyPlayer j) : v T = ∑ j ∈ T, v {j} := by
  induction T using Finset.induction_on with
  | empty => simp only [map_empty, Finset.sum_empty]
  | @insert j T' hj ih =>
    have hj_dummy : v.IsDummyPlayer j := hT j (Finset.mem_insert_self j T')
    have hT'_dummy : ∀ k ∈ T', v.IsDummyPlayer k :=
      fun k hk ↦ hT k (Finset.mem_insert_of_mem hk)
    rw [hj_dummy T' hj, ih hT'_dummy, Finset.sum_insert hj, add_comm]

/-- A dummy player's marginal contribution to any coalition $S$ not containing them equals their
singleton worth $v(\{i\})$. -/
theorem IsDummyPlayer.marginalContrib_eq [DecidableEq ι] [AddCommGroup β] {v : TuGame ι β}
    {i : ι} (hv : v.IsDummyPlayer i) {S : Finset ι} (hi : i ∉ S) :
    v.marginalContrib i S = v {i} := by
  rw [marginalContrib_def, hv S hi, add_sub_cancel_left]

/-- Characterization of dummy players via constant marginal contributions on coalitions excluding
the player. -/
theorem isDummyPlayer_iff_marginalContrib_eq [DecidableEq ι] [AddCommGroup β] {v : TuGame ι β}
    {i : ι} : v.IsDummyPlayer i ↔ ∀ S : Finset ι, i ∉ S → v.marginalContrib i S = v {i} :=
  ⟨fun hv _ hi ↦ hv.marginalContrib_eq hi,
    fun h S hi ↦ by rw [← h S hi, marginalContrib_def, add_sub_cancel]⟩

/-- A null player has zero marginal contribution to every coalition. -/
theorem IsNullPlayer.marginalContrib_eq_zero [DecidableEq ι] [AddGroup β] {v : TuGame ι β}
    {i : ι} (hv : v.IsNullPlayer i) (S : Finset ι) : v.marginalContrib i S = 0 := by
  rw [marginalContrib_def, hv S, sub_self]

/-- Characterization of null players via identically vanishing marginal contributions. -/
theorem isNullPlayer_iff_marginalContrib_eq_zero [DecidableEq ι] [AddGroup β] {v : TuGame ι β}
    {i : ι} : v.IsNullPlayer i ↔ ∀ S : Finset ι, v.marginalContrib i S = 0 :=
  ⟨fun hv S ↦ hv.marginalContrib_eq_zero S,
    fun h S ↦ sub_eq_zero.mp (by simpa only [marginalContrib_def] using h S)⟩

/-- Indexed partition inequality for superadditive TU games: for any finite family
`(f k)_{k ∈ s}` of pairwise disjoint coalitions, $\sum_{k \in s} v(f(k)) \le v(\bigcup_{k \in s}
f(k))$. -/
theorem IsSuperadditive.sum_image_le_eval_biUnion {κ : Type*} [DecidableEq ι] [AddCommMonoid β]
    [Preorder β] [IsOrderedAddMonoid β] {v : TuGame ι β} (hv : v.IsSuperadditive)
    {s : Finset κ} {f : κ → Finset ι} (hs : Set.PairwiseDisjoint (s : Set κ) f) :
    ∑ k ∈ s, v (f k) ≤ v (s.biUnion f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.biUnion_empty, map_empty, le_rfl]
  | @insert k s' hk ih =>
    have hs' : Set.PairwiseDisjoint (s' : Set κ) f := hs.subset (Finset.subset_insert k s')
    have hdisj : Disjoint (f k) (s'.biUnion f) :=
      (Finset.disjoint_biUnion_right (f k) s' f).mpr fun j hj ↦
        hs (Finset.mem_insert_self k s') (Finset.mem_insert_of_mem hj) (fun hjk ↦ hk (hjk ▸ hj))
    rw [Finset.sum_insert hk, Finset.biUnion_insert]
    exact (add_le_add_right (ih hs') (v (f k))).trans (hv hdisj)

/-- Partition inequality for superadditive TU games: for any pairwise disjoint finite collection
$P$ of coalitions, $\sum_{K \in P} v(K) \le v(\bigcup_{K \in P} K)$. -/
theorem IsSuperadditive.sum_le_eval_biUnion [DecidableEq ι] [AddCommMonoid β] [Preorder β]
    [IsOrderedAddMonoid β] {v : TuGame ι β} (hv : v.IsSuperadditive) {P : Finset (Finset ι)}
    (hP : (P : Set (Finset ι)).PairwiseDisjoint id) : ∑ K ∈ P, v K ≤ v (P.biUnion id) :=
  hv.sum_image_le_eval_biUnion hP

/-- Additive partition bound for a singleton player $i \in T$ in a superadditive game:
$v(\{i\}) + \sum_{K \in P} v(K) \le v(T)$ whenever $P$ partitions $T \setminus \{i\}$. -/
theorem IsSuperadditive.eval_singleton_add_sum_le_of_partition [DecidableEq ι] [AddCommMonoid β]
    [Preorder β] [IsOrderedAddMonoid β] {v : TuGame ι β} (hv : v.IsSuperadditive)
    {i : ι} {T : Finset ι} (hi : i ∈ T) {P : Finset (Finset ι)}
    (hP : (P : Set (Finset ι)).PairwiseDisjoint id) (hunion : P.biUnion id = T.erase i) :
    v {i} + ∑ K ∈ P, v K ≤ v T := by
  have hdisj : Disjoint {i} (P.biUnion id) := by
    rw [hunion, Finset.disjoint_singleton_left]
    exact Finset.notMem_erase i T
  have hunionT : {i} ∪ P.biUnion id = T := by
    rw [hunion, Finset.singleton_union, Finset.insert_erase hi]
  calc
    v {i} + ∑ K ∈ P, v K ≤ v {i} + v (P.biUnion id) :=
      add_le_add_right (hv.sum_le_eval_biUnion hP) (v {i})
    _ ≤ v ({i} ∪ P.biUnion id) := hv hdisj
    _ = v T := by rw [hunionT]

/-- Singleton upper bound for a player $i \in T$ relative to a partition $P$ of $T \setminus \{i\}$
in a superadditive TU game: $v(\{i\}) \le v(T) - \sum_{K \in P} v(K)$. -/
theorem IsSuperadditive.eval_singleton_le_sub_of_partition [DecidableEq ι] [AddCommGroup β]
    [Preorder β] [IsOrderedAddMonoid β] {v : TuGame ι β} (hv : v.IsSuperadditive)
    {i : ι} {T : Finset ι} (hi : i ∈ T) {P : Finset (Finset ι)}
    (hP : (P : Set (Finset ι)).PairwiseDisjoint id) (hunion : P.biUnion id = T.erase i) :
    v {i} ≤ v T - ∑ K ∈ P, v K :=
  le_sub_iff_add_le.mpr (hv.eval_singleton_add_sum_le_of_partition hi hP hunion)

/-- Indexed-partition form of `IsSuperadditive.eval_singleton_le_sub_of_partition`: if
`i ∈ T` and `(f k)_{k ∈ s}` is pairwise disjoint with union `T.erase i`, then
$v(\{i\}) \le v(T) - \sum_{k \in s} v(f(k))$. -/
theorem IsSuperadditive.eval_singleton_le_sub_of_indexed_partition {κ : Type*} [DecidableEq ι]
    [AddCommGroup β] [Preorder β] [IsOrderedAddMonoid β] {v : TuGame ι β}
    (hv : v.IsSuperadditive) {i : ι} {T : Finset ι} (hi : i ∈ T) {s : Finset κ}
    {f : κ → Finset ι} (hs : Set.PairwiseDisjoint (s : Set κ) f)
    (hunion : s.biUnion f = T.erase i) : v {i} ≤ v T - ∑ k ∈ s, v (f k) := by
  have hdisj : Disjoint {i} (s.biUnion f) := by
    rw [hunion, Finset.disjoint_singleton_left]
    exact Finset.notMem_erase i T
  have hunionT : {i} ∪ s.biUnion f = T := by
    rw [hunion, Finset.singleton_union, Finset.insert_erase hi]
  refine le_sub_iff_add_le.mpr ?_
  calc
    v {i} + ∑ k ∈ s, v (f k) ≤ v {i} + v (s.biUnion f) :=
      add_le_add_right (hv.sum_image_le_eval_biUnion hs) (v {i})
    _ ≤ v ({i} ∪ s.biUnion f) := hv hdisj
    _ = v T := by rw [hunionT]

/-- Strict partition inequality for strictly superadditive TU games: if `(f k)_{k ∈ s}` is
pairwise disjoint and at least two distinct indices $a \neq b$ in $s$ have nonempty blocks, then
$\sum_{k \in s} v(f(k)) < v(\bigcup_{k \in s} f(k))$. -/
theorem IsStrictlySuperadditive.sum_lt_eval_biUnion {κ : Type*} [DecidableEq ι]
    [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β] [AddLeftStrictMono β]
    {v : TuGame ι β} (hv : v.IsStrictlySuperadditive) {s : Finset κ} {f : κ → Finset ι}
    (hs : Set.PairwiseDisjoint (s : Set κ) f) {a b : κ} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (hna : (f a).Nonempty) (hnb : (f b).Nonempty) : ∑ k ∈ s, v (f k) < v (s.biUnion f) := by
  classical
  let s1 := s.erase a
  let t := s1.erase b
  have hb_s1 : b ∈ s1 := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have ha_not_ins : a ∉ insert b t := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with rfl | ht
    · exact hab rfl
    · exact (Finset.notMem_erase a s) (Finset.erase_subset b s1 ht)
  have hb_not_t : b ∉ t := Finset.notMem_erase b s1
  have hsplit : insert a (insert b t) = s := by
    rw [Finset.insert_erase hb_s1, Finset.insert_erase ha]
  have ht_sub : (t : Set κ) ⊆ s := fun k hk ↦
    Finset.erase_subset a s (Finset.erase_subset b s1 hk)
  have hsup : v.IsSuperadditive := hv.isSuperadditive
  have h_sum_t : ∑ k ∈ t, v (f k) ≤ v (t.biUnion f) :=
    hsup.sum_image_le_eval_biUnion (hs.subset ht_sub)
  have hdisj_ab_t : Disjoint (f a ∪ f b) (t.biUnion f) := by
    refine (Finset.disjoint_biUnion_right (f a ∪ f b) t f).mpr fun k hk ↦ ?_
    have hk_ne_b : k ≠ b := (Finset.mem_erase.mp hk).1
    have hk_s1 : k ∈ s1 := (Finset.mem_erase.mp hk).2
    have hk_ne_a : k ≠ a := (Finset.mem_erase.mp hk_s1).1
    have hk_s : k ∈ s := (Finset.mem_erase.mp hk_s1).2
    exact Finset.disjoint_union_left.mpr
      ⟨hs ha hk_s hk_ne_a.symm, hs hb hk_s hk_ne_b.symm⟩
  have hlt_ab : v (f a) + v (f b) < v (f a ∪ f b) := hv hna hnb (hs ha hb hab)
  have h_sum_eq : ∑ k ∈ s, v (f k) = (v (f a) + v (f b)) + ∑ k ∈ t, v (f k) := by
    rw [← hsplit, Finset.sum_insert ha_not_ins, Finset.sum_insert hb_not_t, add_assoc]
  have h_biUnion_eq : s.biUnion f = (f a ∪ f b) ∪ t.biUnion f := by
    rw [← hsplit, Finset.biUnion_insert, Finset.biUnion_insert, Finset.union_assoc]
  calc
    ∑ k ∈ s, v (f k) = (v (f a) + v (f b)) + ∑ k ∈ t, v (f k) := h_sum_eq
    _ < v (f a ∪ f b) + ∑ k ∈ t, v (f k) := add_lt_add_left hlt_ab _
    _ ≤ v (f a ∪ f b) + v (t.biUnion f) := add_le_add_right h_sum_t (v (f a ∪ f b))
    _ ≤ v ((f a ∪ f b) ∪ t.biUnion f) := hsup hdisj_ab_t
    _ = v (s.biUnion f) := by rw [h_biUnion_eq]

end AdditiveDummyAndPartitions

section ConvexityCharacterization

variable {ι β : Type*}

/-- **Increasing marginal contributions**: in a convex TU game, if $S \subseteq T$ and
$i \notin T$, then player $i$'s marginal contribution to $S$ is at most their marginal
contribution to $T$. -/
theorem IsConvex.marginalContrib_mono [DecidableEq ι] [AddCommGroup β] [Preorder β]
    [IsOrderedAddMonoid β] {v : TuGame ι β} (hv : v.IsConvex) {S T : Finset ι} (hST : S ⊆ T)
    {i : ι} (hi : i ∉ T) : v.marginalContrib i S ≤ v.marginalContrib i T := by
  have hconv := hv.apply (insert i S) T
  rw [Finset.insert_union, Finset.union_eq_right.mpr hST, Finset.insert_inter_of_notMem hi,
    Finset.inter_eq_left.mpr hST] at hconv
  calc
    v.marginalContrib i S = (v (insert i S) + v T) - (v S + v T) := by
      rw [marginalContrib_def]; abel
    _ ≤ (v (insert i T) + v S) - (v S + v T) := sub_le_sub_right hconv _
    _ = v.marginalContrib i T := by rw [marginalContrib_def]; abel

/-- **Increasing Marginal Contributions Characterization**: over any preordered commutative
additive group, a TU game $v$ is convex if and only if its marginal contributions are monotone
with respect to coalition inclusion outside the larger coalition ($S \subseteq T$ and
$i \notin T$). -/
theorem isConvex_iff_marginalContrib_mono [DecidableEq ι] [AddCommGroup β] [Preorder β]
    [IsOrderedAddMonoid β] {v : TuGame ι β} :
    v.IsConvex ↔
      ∀ ⦃S T : Finset ι⦄, S ⊆ T → ∀ ⦃i : ι⦄, i ∉ T →
        v.marginalContrib i S ≤ v.marginalContrib i T := by
  refine ⟨fun hv S T hST i hi ↦ hv.marginalContrib_mono hST hi, fun h A B ↦ ?_⟩
  have haux : ∀ D : Finset ι, Disjoint A D →
      v ((A ∩ B) ∪ D) - v (A ∩ B) ≤ v (A ∪ D) - v A := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro _; simp only [Finset.union_empty, sub_self, le_rfl]
    | @insert i D' hiD ih =>
      intro hdisj
      rw [Finset.disjoint_insert_right] at hdisj
      have hsub : (A ∩ B) ∪ D' ⊆ A ∪ D' :=
        Finset.union_subset_union Finset.inter_subset_left Finset.Subset.rfl
      have hi_not_mem : i ∉ A ∪ D' := by simp [hdisj.1, hiD]
      have hsum := add_le_add (h hsub hi_not_mem) (ih hdisj.2)
      simpa only [marginalContrib_def, sub_add_sub_cancel, Finset.union_insert] using hsum
  have hBA := haux (B \ A) Finset.disjoint_sdiff
  have hinter : (A ∩ B) ∪ (B \ A) = B := by ext x; by_cases hx : x ∈ A <;> simp [hx]
  rw [Finset.union_sdiff_self_eq_union, hinter] at hBA
  calc
    v A + v B = (v B - v (A ∩ B)) + (v A + v (A ∩ B)) := by abel
    _ ≤ (v (A ∪ B) - v A) + (v A + v (A ∩ B)) := add_le_add hBA le_rfl
    _ = v (A ∪ B) + v (A ∩ B) := by abel

/-- Additive incremental inequality for convex TU games: for $C \subseteq A$ and
$\mathrm{Disjoint}\; A\; B$, $v(A) + v(C \cup B) \le v(A \cup B) + v(C)$. -/
theorem IsConvex.add_union_le [DecidableEq ι] [Zero β] [Add β] [LE β] {v : TuGame ι β}
    (hv : v.IsConvex) {C A B : Finset ι} (hCA : C ⊆ A) (hAB : Disjoint A B) :
    v A + v (C ∪ B) ≤ v (A ∪ B) + v C := by
  have h := hv.apply A (C ∪ B)
  have hu : A ∪ (C ∪ B) = A ∪ B := by
    ext x; simp only [Finset.mem_union]
    exact ⟨fun hx ↦ hx.elim Or.inl (fun hcb ↦ hcb.elim (fun hc ↦ Or.inl (hCA hc)) Or.inr),
      fun hx ↦ hx.elim Or.inl (fun hb ↦ Or.inr (Or.inr hb))⟩
  have hi : A ∩ (C ∪ B) = C := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨ha, hcb⟩ ↦ hcb.elim id (fun hb ↦ False.elim (Finset.disjoint_left.mp hAB ha hb)),
      fun hc ↦ ⟨hCA hc, Or.inl hc⟩⟩
  rwa [hu, hi] at h

/-- Incremental gain monotonicity for convex TU games: for $C \subseteq A$ and
$\mathrm{Disjoint}\; A\; B$, $v(A) - v(C) \le v(A \cup B) - v(C \cup B)$. -/
theorem IsConvex.sub_le_sub_of_subset [DecidableEq ι] [AddCommGroup β] [Preorder β]
    [IsOrderedAddMonoid β] {v : TuGame ι β} (hv : v.IsConvex) {C A B : Finset ι}
    (hCA : C ⊆ A) (hAB : Disjoint A B) : v A - v C ≤ v (A ∪ B) - v (C ∪ B) := by
  have h := hv.add_union_le hCA hAB
  calc
    v A - v C = (v A + v (C ∪ B)) - (v C + v (C ∪ B)) := by abel
    _ ≤ (v (A ∪ B) + v C) - (v C + v (C ∪ B)) := sub_le_sub_right h _
    _ = v (A ∪ B) - v (C ∪ B) := by abel

end ConvexityCharacterization

section CanonicalFamilies

variable {ι β : Type*}

/-- Additive (inessential) TU game determined by player weights $w : \iota \to \beta$ via
$v(S) = \sum_{i \in S} w_i$. -/
def ofWeight [AddCommMonoid β] (w : ι → β) : TuGame ι β where
  val S := ∑ i ∈ S, w i
  empty' := Finset.sum_empty

/-- Definitional equality for `TuGame.ofWeight`. -/
theorem ofWeight_def [AddCommMonoid β] (w : ι → β) :
    ofWeight w = ⟨fun S ↦ ∑ i ∈ S, w i, Finset.sum_empty⟩ := rfl

/-- Pointwise evaluation of `TuGame.ofWeight`. -/
@[simp, grind =] theorem ofWeight_apply [AddCommMonoid β] (w : ι → β) (S : Finset ι) :
    ofWeight w S = ∑ i ∈ S, w i := rfl

/-- Singleton evaluation of `TuGame.ofWeight`. -/
theorem ofWeight_singleton [AddCommMonoid β] (w : ι → β) (i : ι) :
    ofWeight w {i} = w i := Finset.sum_singleton w i

/-- Every weighted TU game `TuGame.ofWeight w` is additive. -/
theorem isAdditive_ofWeight [DecidableEq ι] [AddCommMonoid β] (w : ι → β) :
    (ofWeight w).IsAdditive := fun _ _ hSQ ↦ Finset.sum_union hSQ

/-- Every weighted TU game `TuGame.ofWeight w` over a preordered additive monoid is convex. -/
theorem isConvex_ofWeight [DecidableEq ι] [AddCommMonoid β] [Preorder β] (w : ι → β) :
    (ofWeight w).IsConvex := (isAdditive_ofWeight w).isConvex

/-- Every weighted TU game `TuGame.ofWeight w` over a preordered additive monoid is
superadditive. -/
theorem isSuperadditive_ofWeight [DecidableEq ι] [AddCommMonoid β] [Preorder β] (w : ι → β) :
    (ofWeight w).IsSuperadditive := (isAdditive_ofWeight w).isSuperadditive

/-- A weighted TU game `TuGame.ofWeight w` with nonnegative weights is monotonic. -/
theorem isMonotonic_ofWeight [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β]
    {w : ι → β} (hw : ∀ i, 0 ≤ w i) : (ofWeight w).IsMonotonic :=
  fun _ _ hSQ ↦ Finset.sum_le_sum_of_subset_of_nonneg hSQ fun i _ _ ↦ hw i

/-- Every player is a dummy player in `TuGame.ofWeight w`. -/
theorem isDummyPlayer_ofWeight [DecidableEq ι] [AddCommMonoid β] (w : ι → β) (i : ι) :
    (ofWeight w).IsDummyPlayer i := by
  intro S hi; rw [ofWeight_apply, Finset.sum_insert hi, ofWeight_apply, ofWeight_singleton,
    add_comm]

/-- Unanimity game $u_T$ associated with a nonempty finite target coalition $T$: $u_T(S) = 1$
if $T \subseteq S$ and $0$ otherwise. -/
def unanimity [DecidableEq ι] (T : Finset ι) (hT : T.Nonempty) : TuGame ι ℝ where
  val S := if T ⊆ S then 1 else 0
  empty' := ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.subset_empty.not.mpr hT.ne_empty)

/-- Definitional equality for `TuGame.unanimity`. -/
theorem unanimity_def [DecidableEq ι] (T : Finset ι) (hT : T.Nonempty) :
    unanimity T hT =
      ⟨fun S ↦ if T ⊆ S then 1 else 0,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.subset_empty.not.mpr hT.ne_empty)⟩ := rfl

/-- Pointwise evaluation of `TuGame.unanimity`. -/
@[simp, grind =] theorem unanimity_apply [DecidableEq ι] (T : Finset ι) (hT : T.Nonempty)
    (S : Finset ι) : unanimity T hT S = if T ⊆ S then 1 else 0 := rfl

/-- A unanimity game evaluates to $1$ on supersets of $T$. -/
theorem unanimity_of_subset [DecidableEq ι] {T S : Finset ι} (hT : T.Nonempty) (hTS : T ⊆ S) :
    unanimity T hT S = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hTS h

/-- A unanimity game evaluates to $0$ on coalitions not containing $T$. -/
theorem unanimity_of_not_subset [DecidableEq ι] {T S : Finset ι} (hT : T.Nonempty)
    (hTS : ¬ T ⊆ S) : unanimity T hT S = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hTS

/-- Every nonempty unanimity game is convex. -/
theorem isConvex_unanimity [DecidableEq ι] (T : Finset ι) (hT : T.Nonempty) :
    (unanimity T hT).IsConvex := by
  intro S Q
  simp only [unanimity_apply, Finset.subset_inter_iff]
  by_cases hS : T ⊆ S <;> by_cases hQ : T ⊆ Q
  · simp [hS, hQ, hS.trans Finset.subset_union_left]
  · simp [hS, hQ, hS.trans Finset.subset_union_left]
  · simp [hS, hQ, hQ.trans Finset.subset_union_right]
  · simp only [hS, hQ, ↓reduceIte, add_zero, and_self]; split_ifs <;> norm_num

/-- Every nonempty unanimity game is superadditive. -/
theorem isSuperadditive_unanimity [DecidableEq ι] (T : Finset ι) (hT : T.Nonempty) :
    (unanimity T hT).IsSuperadditive := (isConvex_unanimity T hT).isSuperadditive

/-- Every nonempty unanimity game is monotonic. -/
theorem isMonotonic_unanimity [DecidableEq ι] (T : Finset ι) (hT : T.Nonempty) :
    (unanimity T hT).IsMonotonic := by
  intro S Q hSQ; simp only [unanimity_apply]
  split_ifs with hTS hTQ
  · exact le_rfl
  · exact absurd (hTS.trans hSQ) hTQ
  · exact zero_le_one
  · exact le_rfl

/-- Whenever $|T| \ge 2$, the unanimity game $u_T$ fails additivity. -/
theorem not_isAdditive_unanimity [DecidableEq ι] {T : Finset ι} (hT : T.Nonempty)
    (hcard : 2 ≤ T.card) : ¬ (unanimity T hT).IsAdditive := by
  intro hadd
  have ⟨i, hi⟩ := hT
  have hdisj : Disjoint ({i} : Finset ι) (T.erase i) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i T)
  have hunion : ({i} : Finset ι) ∪ T.erase i = T := by
    rw [Finset.singleton_union, Finset.insert_erase hi]
  have hnot_sing : ¬ T ⊆ {i} := fun hsub ↦ by
    have hc := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hc; omega
  have hnot_erase : ¬ T ⊆ T.erase i := fun hsub ↦ Finset.notMem_erase i T (hsub hi)
  have heq := hadd hdisj
  rw [hunion, unanimity_of_subset hT Finset.Subset.rfl, unanimity_of_not_subset hT hnot_sing,
    unanimity_of_not_subset hT hnot_erase, add_zero] at heq
  norm_num at heq

/-- Every player outside $T$ is a null player in the unanimity game $u_T$. -/
theorem isNullPlayer_unanimity_of_notMem [DecidableEq ι] {T : Finset ι} (hT : T.Nonempty)
    {i : ι} (hi : i ∉ T) : (unanimity T hT).IsNullPlayer i := by
  intro S
  have hiff : T ⊆ insert i S ↔ T ⊆ S := by
    refine ⟨fun h j hj ↦ ?_, fun h ↦ h.trans (Finset.subset_insert i S)⟩
    have hne : j ≠ i := fun hji ↦ hi (hji ▸ hj)
    exact (Finset.mem_insert.mp (h hj)).resolve_left hne
  simp only [unanimity_apply, hiff]

/-- The attachment game $v(S) = |S| - 1$ for nonempty coalitions $S$ and $v(\emptyset) = 0$. -/
def attachment : TuGame ι ℝ where
  val S := if S.Nonempty then (S.card : ℝ) - 1 else 0
  empty' := ite_eq_right_iff.mpr fun h ↦ absurd h Finset.not_nonempty_empty

/-- Definitional equality for `TuGame.attachment`. -/
theorem attachment_def :
    (attachment : TuGame ι ℝ) =
      ⟨fun S ↦ if S.Nonempty then (S.card : ℝ) - 1 else 0,
        ite_eq_right_iff.mpr fun h ↦ absurd h Finset.not_nonempty_empty⟩ := rfl

/-- Pointwise evaluation of `TuGame.attachment`. -/
@[simp, grind =] theorem attachment_apply (S : Finset ι) :
    (attachment : TuGame ι ℝ) S = if S.Nonempty then (S.card : ℝ) - 1 else 0 := rfl

/-- Every singleton coalition has worth $0$ in `TuGame.attachment`. -/
theorem attachment_singleton (i : ι) : (attachment : TuGame ι ℝ) {i} = 0 := by
  simp only [attachment_apply, Finset.singleton_nonempty, ↓reduceIte, Finset.card_singleton,
    Nat.cast_one, sub_self]

/-- The attachment game is convex on every ground type $\iota$. -/
theorem isConvex_attachment [DecidableEq ι] : (attachment (ι := ι)).IsConvex := by
  intro S Q
  have hcard : ((S ∪ Q).card : ℝ) + ((S ∩ Q).card : ℝ) = (S.card : ℝ) + (Q.card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter S Q
  by_cases hS : S.Nonempty <;> by_cases hQ : Q.Nonempty
  · have hSQ : (S ∪ Q).Nonempty := hS.mono Finset.subset_union_left
    by_cases hI : (S ∩ Q).Nonempty
    · simp only [attachment_apply, hS, hQ, hSQ, hI, ↓reduceIte]; linarith
    · simp only [attachment_apply, hS, hQ, hSQ, hI, ↓reduceIte, add_zero]
      have hI_card : ((S ∩ Q).card : ℝ) = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hI, Finset.card_empty, Nat.cast_zero]
      linarith
  · have hQe : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hQ
    simp only [hQe, Finset.union_empty, Finset.inter_empty, map_empty, add_zero, le_rfl]
  · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp only [hSe, Finset.empty_union, Finset.empty_inter, map_empty, zero_add, add_zero, le_rfl]
  · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    have hQe : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hQ
    simp only [hSe, hQe, Finset.union_empty, Finset.inter_empty, map_empty, add_zero, le_rfl]

/-- The attachment game is superadditive on every ground type $\iota$. -/
theorem isSuperadditive_attachment [DecidableEq ι] :
    (attachment (ι := ι)).IsSuperadditive := isConvex_attachment.isSuperadditive

/-- The attachment game is strictly superadditive on every ground type $\iota$. -/
theorem isStrictlySuperadditive_attachment [DecidableEq ι] :
    (attachment (ι := ι)).IsStrictlySuperadditive := by
  intro S Q hS hQ hSQ
  have hU : (S ∪ Q).Nonempty := hS.mono Finset.subset_union_left
  have hcard : ((S ∪ Q).card : ℝ) = (S.card : ℝ) + (Q.card : ℝ) := by
    exact_mod_cast Finset.card_union_of_disjoint hSQ
  simp only [attachment_apply, hS, hQ, hU, ↓reduceIte]; linarith

/-- The attachment game is monotonic on every ground type $\iota$. -/
theorem isMonotonic_attachment : (attachment (ι := ι)).IsMonotonic := by
  intro S Q hSQ
  by_cases hS : S.Nonempty
  · have hQ : Q.Nonempty := hS.mono hSQ
    have hle : (S.card : ℝ) ≤ (Q.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hSQ)
    simp only [attachment_apply, hS, hQ, ↓reduceIte]; linarith
  · by_cases hQ : Q.Nonempty
    · have h1 : (1 : ℝ) ≤ (Q.card : ℝ) := Nat.one_le_cast.mpr hQ.card_pos
      simp only [attachment_apply, hS, hQ, ↓reduceIte]; linarith
    · simp only [attachment_apply, hS, hQ, ↓reduceIte, le_rfl]

end CanonicalFamilies

section Witnesses

/-- Additive two-player TU game on `Fin 2` with constant weight `-1`. -/
def negWeightFinTwo : TuGame (Fin 2) ℝ := ofWeight (fun _ : Fin 2 ↦ (-1 : ℝ))

/-- Definitional equality for `TuGame.negWeightFinTwo`. -/
theorem negWeightFinTwo_def : negWeightFinTwo = ofWeight (fun _ : Fin 2 ↦ (-1 : ℝ)) := rfl

/-- Pointwise evaluation of `TuGame.negWeightFinTwo`. -/
@[simp, grind =] theorem negWeightFinTwo_apply (S : Finset (Fin 2)) :
    negWeightFinTwo S = -(S.card : ℝ) := by
  simp only [negWeightFinTwo, ofWeight_apply, Finset.sum_const, nsmul_eq_mul, mul_neg_one]

/-- `negWeightFinTwo` is additive. -/
theorem isAdditive_negWeightFinTwo : negWeightFinTwo.IsAdditive := isAdditive_ofWeight _

/-- `negWeightFinTwo` is superadditive despite taking strictly negative values. -/
theorem isSuperadditive_negWeightFinTwo : negWeightFinTwo.IsSuperadditive :=
  isSuperadditive_ofWeight _

/-- `negWeightFinTwo` assigns `-1 < 0` to the singleton coalition `{0}`. -/
theorem negWeightFinTwo_singleton_zero_lt_zero : negWeightFinTwo {0} < 0 := by
  norm_num [negWeightFinTwo_apply]

/-- `negWeightFinTwo` is not monotonic (`negWeightFinTwo {0} = -1 < 0 = negWeightFinTwo ∅`). -/
theorem not_isMonotonic_negWeightFinTwo : ¬ negWeightFinTwo.IsMonotonic := by
  intro hmono
  have hle : negWeightFinTwo ∅ ≤ negWeightFinTwo {0} := hmono (Finset.empty_subset {0})
  have hlt := negWeightFinTwo_singleton_zero_lt_zero
  rw [map_empty] at hle; linarith

/-- Two-or-more threshold game on `Fin 3`: `v S = 1` when `2 ≤ S.card` and `0` otherwise. -/
def thresholdTwoFinThree : TuGame (Fin 3) ℝ where
  val S := if 2 ≤ S.card then 1 else 0
  empty' := by simp only [Finset.card_empty]; norm_num

/-- Definitional equality for `TuGame.thresholdTwoFinThree`. -/
theorem thresholdTwoFinThree_def :
    thresholdTwoFinThree =
      ⟨fun S : Finset (Fin 3) ↦ if 2 ≤ S.card then 1 else 0,
        by simp only [Finset.card_empty]; norm_num⟩ := rfl

/-- Pointwise evaluation of `TuGame.thresholdTwoFinThree`. -/
@[simp, grind =] theorem thresholdTwoFinThree_apply (S : Finset (Fin 3)) :
    thresholdTwoFinThree S = if 2 ≤ S.card then 1 else 0 := rfl

/-- `thresholdTwoFinThree` is superadditive on `Fin 3`. -/
theorem isSuperadditive_thresholdTwoFinThree : thresholdTwoFinThree.IsSuperadditive := by
  intro S Q hSQ
  simp only [thresholdTwoFinThree_apply]
  by_cases hS : 2 ≤ S.card <;> by_cases hQ : 2 ≤ Q.card
  · exfalso
    have hcard : (S ∪ Q).card ≤ Fintype.card (Fin 3) := Finset.card_le_univ (S ∪ Q)
    rw [Fintype.card_fin, Finset.card_union_of_disjoint hSQ] at hcard; omega
  · have hSQ_card : 2 ≤ (S ∪ Q).card :=
      hS.trans (Finset.card_le_card Finset.subset_union_left)
    simp only [hS, hQ, hSQ_card, ↓reduceIte, add_zero, le_rfl]
  · have hSQ_card : 2 ≤ (S ∪ Q).card :=
      hQ.trans (Finset.card_le_card Finset.subset_union_right)
    simp only [hS, hQ, hSQ_card, ↓reduceIte, zero_add, le_rfl]
  · simp only [hS, hQ, ↓reduceIte, add_zero]; split_ifs <;> norm_num

/-- `thresholdTwoFinThree` is monotonic on `Fin 3`. -/
theorem isMonotonic_thresholdTwoFinThree : thresholdTwoFinThree.IsMonotonic := by
  intro S Q hSQ; simp only [thresholdTwoFinThree_apply]
  split_ifs with hS hQ
  · exact le_rfl
  · exact absurd (hS.trans (Finset.card_le_card hSQ)) hQ
  · exact zero_le_one
  · exact le_rfl

/-- `thresholdTwoFinThree` is not convex: `{0, 1}` and `{0, 2}` both have worth `1`, while their
union `{0, 1, 2}` has worth `1` and their intersection `{0}` has worth `0`. -/
theorem not_isConvex_thresholdTwoFinThree : ¬ thresholdTwoFinThree.IsConvex := by
  intro hconv
  have h := hconv.apply ({0, 1} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3))
  have h12 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have h02 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have hu : (({0, 1} : Finset (Fin 3)) ∪ {0, 2}).card = 3 := by decide
  have hi : (({0, 1} : Finset (Fin 3)) ∩ {0, 2}).card = 1 := by decide
  simp only [thresholdTwoFinThree_apply, h12, h02, hu, hi] at h; norm_num at h

/-- Separation witness: there exists a superadditive TU game on `Fin 2` taking negative values. -/
theorem exists_nontrivial_isSuperadditive_neg_val :
    ∃ v : TuGame (Fin 2) ℝ, v.IsSuperadditive ∧ ∃ S : Finset (Fin 2), v S < 0 :=
  ⟨negWeightFinTwo, isSuperadditive_negWeightFinTwo, {0}, negWeightFinTwo_singleton_zero_lt_zero⟩

/-- Separation witness: on `Fin 3`, there exists a superadditive, monotonic TU game that fails
convexity. -/
theorem exists_nontrivial_isSuperadditive_isMonotonic_not_isConvex :
    ∃ v : TuGame (Fin 3) ℝ, v.IsSuperadditive ∧ v.IsMonotonic ∧ ¬ v.IsConvex :=
  ⟨thresholdTwoFinThree, isSuperadditive_thresholdTwoFinThree, isMonotonic_thresholdTwoFinThree,
    not_isConvex_thresholdTwoFinThree⟩

/-- Separation witness: on `Fin 2`, there exists a convex TU game that is not additive. -/
theorem exists_nontrivial_isConvex_not_isAdditive :
    ∃ v : TuGame (Fin 2) ℝ, v.IsConvex ∧ ¬ v.IsAdditive := by
  have hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hc : 2 ≤ (Finset.univ : Finset (Fin 2)).card := by simp
  exact ⟨unanimity Finset.univ hne, isConvex_unanimity _ hne, not_isAdditive_unanimity hne hc⟩

/-- Non-vacuity witness for strict superadditivity on `Fin 2`. -/
theorem exists_nontrivial_isStrictlySuperadditive :
    ∃ v : TuGame (Fin 2) ℝ, v.IsStrictlySuperadditive :=
  ⟨attachment, isStrictlySuperadditive_attachment⟩

/-- Separation witness: on `Fin 2`, there exists a superadditive TU game that is not strictly
superadditive. -/
theorem exists_nontrivial_isSuperadditive_not_isStrictlySuperadditive :
    ∃ v : TuGame (Fin 2) ℝ, v.IsSuperadditive ∧ ¬ v.IsStrictlySuperadditive := by
  refine ⟨ofWeight (fun _ : Fin 2 ↦ (1 : ℝ)), isSuperadditive_ofWeight _, fun hstrict ↦ ?_⟩
  have h := hstrict (Finset.singleton_nonempty (0 : Fin 2)) (Finset.singleton_nonempty (1 : Fin 2))
    (by decide)
  norm_num [ofWeight_apply] at h

/-- Separation witness: on `Fin 2`, a dummy player need not be a null player. -/
theorem exists_nontrivial_isDummyPlayer_not_isNullPlayer :
    ∃ (v : TuGame (Fin 2) ℝ) (i : Fin 2), v.IsDummyPlayer i ∧ ¬ v.IsNullPlayer i := by
  refine ⟨ofWeight (fun _ : Fin 2 ↦ (1 : ℝ)), 0, isDummyPlayer_ofWeight _ 0, fun hnull ↦ ?_⟩
  have h0 := hnull.eval_singleton_eq_zero
  norm_num [ofWeight_singleton] at h0

/-- Non-vacuity witness: on `Fin 2`, a nontrivial TU game can have a null player. -/
theorem exists_nontrivial_isNullPlayer :
    ∃ (v : TuGame (Fin 2) ℝ) (i : Fin 2), v.IsNullPlayer i ∧ ∃ S : Finset (Fin 2), v S ≠ 0 := by
  have hne : ({0} : Finset (Fin 2)).Nonempty := Finset.singleton_nonempty 0
  refine ⟨unanimity {0} hne, 1, isNullPlayer_unanimity_of_notMem hne (by decide), {0}, ?_⟩
  simp [unanimity_of_subset hne Finset.Subset.rfl]

end Witnesses

end TuGame

end GameTheory
