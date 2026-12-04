module

public import PaperLib.Order.Extension.LinearExtension
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Antichain
public import Mathlib.Order.Grade
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Minimal
public import Mathlib.Order.UpperLower.Closure

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.End
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Order.WellFounded
import Mathlib.Tactic.FinCases

/-!
# Interval-Closed Sets, Generalized Toggles, and Rowmotion

This module develops the order-theoretic foundations of interval-closed (order-convex) subsets of a
partially ordered set, generalized toggles on arbitrary families of subsets (Striker 2018),
toggle-defined rowmotion on finite posets, the global characterization of interval-closed set
rowmotion (Elder–Lafrenière–McNicholas–Striker–Welch 2024, Theorem 2.20), and the signed
cardinality statistic on finite `ℕ`-graded posets (Stanley 2011).

All results are proved under standard Lean axioms.

## Main declarations

- **Poset subset operators (`Order`)**: `Order.incomparableSet`, `Order.incomparableIn`,
  `Order.minElements`, `Order.ceiling`, with antichain, finiteness, and isomorphism APIs.
- **Generalized toggles (`Order`)**: `Order.toggle`, `Order.toggle_involutive`, `Order.togglePerm`.
- **Interval-closed sets (`Order.IntervalClosedSet`)**: `Order.IntervalClosedSet`, its `SetLike`,
  `SemilatticeInf`, `OrderBot`, `OrderTop`, and `Fintype` instances, `Order.IntervalClosedSet.map`,
  `Order.IntervalClosedSet.ofLowerSet`, `Order.IntervalClosedSet.ofUpperSet`, and
  `Order.IntervalClosedSet.singleton`.
- **ICS toggles and rowmotion (`Order.IntervalClosedSet`)**: `Order.IntervalClosedSet.toggle`,
  `Order.IntervalClosedSet.toggle_comm_of_incomparable`, `Order.IntervalClosedSet.rowmotionAlong`,
  `Order.IntervalClosedSet.elmswGlobalRow`,
  `Order.IntervalClosedSet.coe_rowmotionAlong_eq_elmswGlobalRow`,
  `Order.IntervalClosedSet.rowmotionAlong_eq_of_isLinearExtension`,
  `Order.IntervalClosedSet.rowmotion`, `Order.IntervalClosedSet.rowmotion_eq_rowmotionAlong`,
  `Order.IntervalClosedSet.coe_rowmotion_eq_elmswGlobalRow`,
  `Order.IntervalClosedSet.rowmotion_bot`, `Order.IntervalClosedSet.rowmotion_top`, and
  `Order.IntervalClosedSet.rowmotion_conj_map`.
- **Signed cardinality (`Order`)**: `Order.signedCardElem`, `Order.signedCard`,
  `Order.signedCardRat`.
- **Concrete evaluations**: `Order.IntervalClosedSet.rowmotion_fin_two_bot`,
  `Order.IntervalClosedSet.rowmotion_fin_two_top`,
  `Order.IntervalClosedSet.rowmotion_fin_two_singleton_zero`,
  `Order.IntervalClosedSet.rowmotion_fin_two_singleton_one`, and
  `Order.IntervalClosedSet.card_intervalClosedSet_fin_two`.

## References

- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press (2011).
- J. Striker, *Rowmotion and generalized toggle groups*, Discrete Math. Theor. Comput. Sci.
  **20** (2018), no. 1, #17.
- J. Elder, N. Lafrenière, E. McNicholas, J. Striker, and A. Welch, *Toggling, rowmotion, and
  homomesy on interval-closed sets*, J. Comb. (2024).
-/

@[expose] public section

namespace Order

/-! ### 1. Poset Subset Operators -/

section SubsetOps

variable {P Q : Type*}

section Preorder

variable [Preorder P] [Preorder Q]

/-- The set of elements of `P` incomparable with every element of `s`. -/
def incomparableSet (s : Set P) : Set P := {x | ∀ y ∈ s, ¬ x ≤ y ∧ ¬ y ≤ x}

/-- Definitional unfolding of `Order.incomparableSet`. -/
theorem incomparableSet_def (s : Set P) :
    incomparableSet s = {x | ∀ y ∈ s, ¬ x ≤ y ∧ ¬ y ≤ x} := rfl

/-- Membership criterion for `Order.incomparableSet`. -/
@[simp, grind =]
theorem mem_incomparableSet_iff {s : Set P} {x : P} :
    x ∈ incomparableSet s ↔ ∀ y ∈ s, ¬ x ≤ y ∧ ¬ y ≤ x := Iff.rfl

/-- Every element is incomparable with the empty set. -/
@[simp]
theorem incomparableSet_empty : incomparableSet (∅ : Set P) = Set.univ := by ext x; simp

/-- No element is incomparable with `Set.univ`. -/
@[simp]
theorem incomparableSet_univ : incomparableSet (Set.univ : Set P) = ∅ := by
  ext x
  simp only [mem_incomparableSet_iff, Set.mem_univ, forall_const, Set.mem_empty_iff_false,
    iff_false, not_forall, not_and_or]
  exact ⟨x, Or.inl (not_not.mpr le_rfl)⟩

/-- `incomparableSet s` is disjoint from `s`. -/
theorem incomparableSet_disjoint (s : Set P) : Disjoint (incomparableSet s) s :=
  Set.disjoint_left.mpr fun x hx hxs ↦ (hx x hxs).1 le_rfl

/-- `incomparableSet` is antitone in the subset argument. -/
theorem incomparableSet_anti {s t : Set P} (h : s ⊆ t) :
    incomparableSet t ⊆ incomparableSet s :=
  fun _ hx y hy ↦ hx y (h hy)

/-- The set of elements of `t` that are incomparable with every element of `s`. -/
def incomparableIn (t s : Set P) : Set P := t ∩ incomparableSet s

/-- Definitional unfolding of `Order.incomparableIn`. -/
theorem incomparableIn_def (t s : Set P) : incomparableIn t s = t ∩ incomparableSet s := rfl

/-- Membership criterion for `Order.incomparableIn`. -/
@[simp, grind =]
theorem mem_incomparableIn_iff {t s : Set P} {x : P} :
    x ∈ incomparableIn t s ↔ x ∈ t ∧ ∀ y ∈ s, ¬ x ≤ y ∧ ¬ y ≤ x := Iff.rfl

/-- `incomparableIn ∅ s` is empty. -/
@[simp]
theorem incomparableIn_empty_left (s : Set P) : incomparableIn ∅ s = ∅ := by simp [incomparableIn]

/-- `incomparableIn t ∅` equals `t`. -/
@[simp]
theorem incomparableIn_empty_right (t : Set P) : incomparableIn t ∅ = t := by simp [incomparableIn]

/-- The set of minimal elements of a subset `s ⊆ P`. -/
def minElements (s : Set P) : Set P := {x | Minimal (· ∈ s) x}

/-- Definitional unfolding of `Order.minElements`. -/
theorem minElements_def (s : Set P) : minElements s = {x | Minimal (· ∈ s) x} := rfl

/-- Membership criterion for `Order.minElements`. -/
@[simp, grind =]
theorem mem_minElements_iff {s : Set P} {x : P} :
    x ∈ minElements s ↔ Minimal (· ∈ s) x := Iff.rfl

/-- Every minimal element of `s` belongs to `s`. -/
theorem minElements_subset (s : Set P) : minElements s ⊆ s := setOfPred_minimal_subset s

/-- The empty set has no minimal elements. -/
@[simp]
theorem minElements_empty : minElements (∅ : Set P) = ∅ := by ext x; simp [minElements, Minimal]

/-- In a finite preordered set, every element of `s` lies above a minimal element of `s`. -/
theorem exists_mem_minElements_le [Finite P] {s : Set P} {x : P} (hx : x ∈ s) :
    ∃ m ∈ minElements s, m ≤ x := by
  obtain ⟨m, hmx, hm⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ s) x hx
  exact ⟨m, hm, hmx⟩

/-- The ceiling of `s`: minimal elements of the upper closure of `s` outside `s`. -/
def ceiling (s : Set P) : Set P := minElements ((upperClosure s : Set P) \ s)

/-- Definitional unfolding of `Order.ceiling`. -/
theorem ceiling_def (s : Set P) :
    ceiling s = minElements ((upperClosure s : Set P) \ s) := rfl

/-- Membership criterion for `Order.ceiling`. -/
@[simp, grind =]
theorem mem_ceiling_iff {s : Set P} {x : P} :
    x ∈ ceiling s ↔ Minimal (· ∈ (upperClosure s : Set P) \ s) x := Iff.rfl

/-- The ceiling of the empty set is empty. -/
@[simp]
theorem ceiling_empty : ceiling (∅ : Set P) = ∅ := by simp [ceiling]

/-- The ceiling of `Set.univ` is empty. -/
@[simp]
theorem ceiling_univ : ceiling (Set.univ : Set P) = ∅ := by simp [ceiling]

/-- Every element of `ceiling s` lies in `upperClosure s`. -/
theorem ceiling_subset_upperClosure (s : Set P) : ceiling s ⊆ (upperClosure s : Set P) :=
  fun _ hx ↦ (minElements_subset _ hx).1

/-- `ceiling s` is disjoint from `s`. -/
theorem ceiling_disjoint (s : Set P) : Disjoint (ceiling s) s :=
  Set.disjoint_left.mpr fun _ hx ↦ (minElements_subset _ hx).2

/-- Order isomorphisms commute with `Order.incomparableSet`. -/
theorem image_incomparableSet (e : P ≃o Q) (s : Set P) :
    e '' incomparableSet s = incomparableSet (e '' s) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ z ⟨w, hw, rfl⟩
    simpa [e.le_iff_le] using hx w hw
  · intro hy
    refine ⟨e.symm y, fun w hw ↦ ?_, e.apply_symm_apply y⟩
    have h := hy (e w) ⟨w, hw, rfl⟩
    rw [← e.le_iff_le, ← e.le_iff_le, e.apply_symm_apply]
    exact h

/-- Order isomorphisms commute with `Order.incomparableIn`. -/
theorem image_incomparableIn (e : P ≃o Q) (t s : Set P) :
    e '' incomparableIn t s = incomparableIn (e '' t) (e '' s) := by
  rw [incomparableIn_def, incomparableIn_def, Set.image_inter e.injective, image_incomparableSet]

/-- Order isomorphisms commute with `Order.minElements`. -/
theorem image_minElements (e : P ≃o Q) (s : Set P) :
    e '' minElements s = minElements (e '' s) :=
  image_monotone_setOfPred_minimal_mem (fun _ _ _ _ ↦ e.le_iff_le)

/-- Order isomorphisms commute with `Order.ceiling`. -/
theorem image_ceiling (e : P ≃o Q) (s : Set P) : e '' ceiling s = ceiling (e '' s) := by
  rw [ceiling_def, ceiling_def, image_minElements, Set.image_sdiff e.injective, upperClosure_image]
  rfl

end Preorder

section PartialOrder

variable [PartialOrder P]

/-- The minimal elements of any subset of a poset form an antichain. -/
theorem isAntichain_minElements (s : Set P) : IsAntichain (· ≤ ·) (minElements s) :=
  fun _ hx _ hy hne hxy ↦ hne (hy.eq_of_le hx.prop hxy)

/-- The ceiling of any subset of a poset is an antichain. -/
theorem isAntichain_ceiling (s : Set P) : IsAntichain (· ≤ ·) (ceiling s) :=
  isAntichain_minElements _

/-- In a finite poset, every element of `upperClosure s \ s` lies above an element of
`ceiling s`. -/
theorem exists_mem_ceiling_le [Finite P] {s : Set P} {x : P}
    (hx : x ∈ (upperClosure s : Set P) \ s) : ∃ c ∈ ceiling s, c ≤ x :=
  exists_mem_minElements_le hx

end PartialOrder

end SubsetOps

/-! ### 2. Generalized Toggles -/

section GeneralizedToggle

variable {P : Type*}

/-- The generalized toggle at `x : P` on an arbitrary family `L : Set (Set P)` of subsets
(Striker 2018): deletes `x` if `x ∈ I` and `I \ {x} ∈ L`, inserts `x` if `x ∉ I` and
`insert x I ∈ L`, and leaves `I` unchanged otherwise. -/
noncomputable def toggle (L : Set (Set P)) (x : P) (I : L) : L := by
  classical
  exact if h₁ : x ∈ I.1 ∧ I.1 \ {x} ∈ L then ⟨I.1 \ {x}, h₁.2⟩
    else if h₂ : x ∉ I.1 ∧ insert x I.1 ∈ L then ⟨insert x I.1, h₂.2⟩
    else I

/-- When `x ∈ I` and `I \ {x} ∈ L`, `Order.toggle L x I` deletes `x`. -/
@[simp]
theorem toggle_of_mem_of_sdiff {L : Set (Set P)} {x : P} {I : L}
    (hx : x ∈ I.1) (hs : I.1 \ {x} ∈ L) : (toggle L x I : Set P) = I.1 \ {x} := by
  classical
  unfold toggle; simp [hx, hs]

/-- When `x ∉ I` and `insert x I ∈ L`, `Order.toggle L x I` inserts `x`. -/
@[simp]
theorem toggle_of_notMem_of_insert {L : Set (Set P)} {x : P} {I : L}
    (hx : x ∉ I.1) (hi : insert x I.1 ∈ L) : (toggle L x I : Set P) = insert x I.1 := by
  classical
  unfold toggle; simp [hx, hi]

/-- When `x ∈ I` and `I \ {x} ∉ L`, `Order.toggle L x` fixes `I`. -/
@[simp]
theorem toggle_of_mem_of_not_sdiff {L : Set (Set P)} {x : P} {I : L}
    (hx : x ∈ I.1) (hs : I.1 \ {x} ∉ L) : toggle L x I = I := by
  classical
  unfold toggle; simp [hx, hs]

/-- When `x ∉ I` and `insert x I ∉ L`, `Order.toggle L x` fixes `I`. -/
@[simp]
theorem toggle_of_notMem_of_not_insert {L : Set (Set P)} {x : P} {I : L}
    (hx : x ∉ I.1) (hi : insert x I.1 ∉ L) : toggle L x I = I := by
  classical
  unfold toggle; simp [hx, hi]

/-- Toggling at `x` does not change membership of any element `y ≠ x`. -/
theorem mem_toggle_of_ne {L : Set (Set P)} {x y : P} (hxy : y ≠ x) (I : L) :
    y ∈ (toggle L x I : Set P) ↔ y ∈ I.1 := by
  by_cases hx : x ∈ I.1
  · by_cases hs : I.1 \ {x} ∈ L
    · simp [toggle_of_mem_of_sdiff hx hs, hxy]
    · simp [toggle_of_mem_of_not_sdiff hx hs]
  · by_cases hi : insert x I.1 ∈ L
    · simp [toggle_of_notMem_of_insert hx hi, hxy]
    · simp [toggle_of_notMem_of_not_insert hx hi]

/-- Every generalized toggle is an involution. -/
theorem toggle_involutive (L : Set (Set P)) (x : P) : Function.Involutive (toggle L x) := by
  intro I
  apply Subtype.ext
  by_cases hx : x ∈ I.1
  · by_cases hs : I.1 \ {x} ∈ L
    · have h1 : (toggle L x I : Set P) = I.1 \ {x} := toggle_of_mem_of_sdiff hx hs
      have hx' : x ∉ (toggle L x I : Set P) := by simp [h1]
      have hi' : insert x (toggle L x I : Set P) ∈ L := by
        rw [h1, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx]; exact I.2
      rw [toggle_of_notMem_of_insert hx' hi', h1, Set.insert_sdiff_singleton,
        Set.insert_eq_of_mem hx]
    · rw [toggle_of_mem_of_not_sdiff hx hs, toggle_of_mem_of_not_sdiff hx hs]
  · by_cases hi : insert x I.1 ∈ L
    · have h1 : (toggle L x I : Set P) = insert x I.1 := toggle_of_notMem_of_insert hx hi
      have hx' : x ∈ (toggle L x I : Set P) := by simp [h1]
      have hs' : (toggle L x I : Set P) \ {x} ∈ L := by
        rw [h1, Set.insert_sdiff_self_of_notMem hx]; exact I.2
      rw [toggle_of_mem_of_sdiff hx' hs', h1, Set.insert_sdiff_self_of_notMem hx]
    · rw [toggle_of_notMem_of_not_insert hx hi, toggle_of_notMem_of_not_insert hx hi]

/-- The generalized toggle `Order.toggle L x` bundled as a permutation of `L`. -/
noncomputable def togglePerm (L : Set (Set P)) (x : P) : Equiv.Perm L :=
  (toggle_involutive L x).toPerm

/-- Applying `Order.togglePerm L x` evaluates `Order.toggle L x`. -/
@[simp, grind =]
theorem togglePerm_apply (L : Set (Set P)) (x : P) (I : L) :
    togglePerm L x I = toggle L x I := rfl

/-- `Order.togglePerm L x` is self-inverse. -/
@[simp]
theorem togglePerm_symm (L : Set (Set P)) (x : P) :
    (togglePerm L x).symm = togglePerm L x :=
  Equiv.ext fun I ↦ (togglePerm L x).symm_apply_eq.mpr (toggle_involutive L x I).symm

/-- Every generalized toggle permutation squares to the identity. -/
@[simp]
theorem togglePerm_sq (L : Set (Set P)) (x : P) : togglePerm L x ^ 2 = 1 :=
  Equiv.ext fun I ↦ by simpa [sq] using toggle_involutive L x I

end GeneralizedToggle

/-! ### 3. Canonical Carrier `Order.IntervalClosedSet` -/

/-- An interval-closed (order-convex) subset of a preordered set `P`. -/
structure IntervalClosedSet (P : Type*) [Preorder P] where
  /-- The underlying set of elements. -/
  carrier : Set P
  /-- Order-convexity: whenever `x, y ∈ carrier`, `[x, y] ⊆ carrier`. -/
  ordConnected' : carrier.OrdConnected

namespace IntervalClosedSet

section Preorder

variable {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]

/-- Coercion from `Order.IntervalClosedSet P` to `Set P`. -/
instance instSetLike : SetLike (IntervalClosedSet P) P where
  coe := IntervalClosedSet.carrier
  coe_injective I J h := by cases I; cases J; congr

/-- Extensionality for interval-closed sets by membership. -/
@[ext]
theorem ext {I J : IntervalClosedSet P} (h : ∀ x, x ∈ I ↔ x ∈ J) : I = J := SetLike.ext h

/-- The `carrier` field agrees with the set coercion. -/
@[simp]
theorem carrier_eq_coe (I : IntervalClosedSet P) : I.carrier = (I : Set P) := rfl

/-- Coercion of a constructed interval-closed set recovers its underlying set. -/
@[simp, norm_cast]
theorem coe_mk (s : Set P) (hs : s.OrdConnected) :
    ((⟨s, hs⟩ : IntervalClosedSet P) : Set P) = s := rfl

/-- Membership in a constructed interval-closed set agrees with membership in its carrier. -/
@[simp, grind =]
theorem mem_mk {s : Set P} {hs : s.OrdConnected} {x : P} :
    x ∈ (⟨s, hs⟩ : IntervalClosedSet P) ↔ x ∈ s := Iff.rfl

/-- Every `IntervalClosedSet P` has an order-connected underlying set. -/
protected theorem ordConnected (I : IntervalClosedSet P) : (I : Set P).OrdConnected :=
  I.ordConnected'

/-- Order-convexity in membership form: if `x, y ∈ I` and `x ≤ z ≤ y`, then `z ∈ I`. -/
theorem mem_of_le_of_le {I : IntervalClosedSet P} {x y z : P}
    (hx : x ∈ I) (hy : y ∈ I) (hxz : x ≤ z) (hzy : z ≤ y) : z ∈ I :=
  I.ordConnected.out hx hy ⟨hxz, hzy⟩

/-- Meet-semilattice structure on `Order.IntervalClosedSet P` ordered by inclusion, with
binary infimum given by intersection. -/
instance instSemilatticeInf : SemilatticeInf (IntervalClosedSet P) where
  __ := PartialOrder.ofSetLike (IntervalClosedSet P)
  inf I J := ⟨(I : Set P) ∩ J, I.ordConnected.inter J.ordConnected⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩

/-- The empty set is the least interval-closed set. -/
instance instOrderBot : OrderBot (IntervalClosedSet P) where
  bot := ⟨∅, Set.ordConnected_empty⟩
  bot_le _ _ hx := False.elim hx

/-- `Set.univ` is the greatest interval-closed set. -/
instance instOrderTop : OrderTop (IntervalClosedSet P) where
  top := ⟨Set.univ, Set.ordConnected_univ⟩
  le_top _ _ _ := trivial

/-- Underlying set of `⊥ : IntervalClosedSet P`. -/
@[simp, norm_cast, grind =]
theorem coe_bot : ((⊥ : IntervalClosedSet P) : Set P) = ∅ := rfl

/-- Underlying set of `⊤ : IntervalClosedSet P`. -/
@[simp, norm_cast, grind =]
theorem coe_top : ((⊤ : IntervalClosedSet P) : Set P) = Set.univ := rfl

/-- Underlying set of `I ⊓ J`. -/
@[simp, norm_cast, grind =]
theorem coe_inf (I J : IntervalClosedSet P) :
    ((I ⊓ J : IntervalClosedSet P) : Set P) = (I : Set P) ∩ J := rfl

/-- No element belongs to `⊥ : IntervalClosedSet P`. -/
@[simp]
theorem notMem_bot (x : P) : x ∉ (⊥ : IntervalClosedSet P) := Set.notMem_empty x

/-- Every element belongs to `⊤ : IntervalClosedSet P`. -/
@[simp]
theorem mem_top (x : P) : x ∈ (⊤ : IntervalClosedSet P) := Set.mem_univ x

/-- Membership criterion for `I ⊓ J`. -/
@[simp, grind =]
theorem mem_inf {I J : IntervalClosedSet P} {x : P} : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

/-- `IntervalClosedSet P` is finite whenever `P` is finite. -/
noncomputable instance instFintype [Fintype P] : Fintype (IntervalClosedSet P) := by
  classical
  exact Fintype.ofEquiv {s : Finset P // (s : Set P).OrdConnected}
    { toFun := fun s ↦ ⟨s.1, s.2⟩
      invFun := fun I ↦ ⟨(I : Set P).toFinset, by simpa using I.ordConnected⟩
      left_inv := fun s ↦ by ext x; simp
      right_inv := fun I ↦ by ext x; simp }

/-- Order isomorphism induced on interval-closed sets by `e : P ≃o Q`. -/
def map (e : P ≃o Q) : IntervalClosedSet P ≃o IntervalClosedSet Q where
  toFun I := ⟨e '' (I : Set P), by have := I.ordConnected; exact Set.ordConnected_image e⟩
  invFun J := ⟨e.symm '' (J : Set Q), by
    have := J.ordConnected
    exact Set.ordConnected_image e.symm⟩
  left_inv I := by ext x; simp
  right_inv J := by ext y; simp
  map_rel_iff' := fun {I J} ↦ Set.image_subset_image_iff e.injective

/-- Underlying set of `Order.IntervalClosedSet.map e I`. -/
@[simp, norm_cast, grind =]
theorem coe_map (e : P ≃o Q) (I : IntervalClosedSet P) :
    ((map e I : IntervalClosedSet Q) : Set Q) = e '' (I : Set P) := rfl

/-- Underlying set of `(Order.IntervalClosedSet.map e).symm J`. -/
@[simp, norm_cast, grind =]
theorem coe_map_symm (e : P ≃o Q) (J : IntervalClosedSet Q) :
    (((map e).symm J : IntervalClosedSet P) : Set P) = e.symm '' (J : Set Q) := rfl

/-- Membership criterion for `Order.IntervalClosedSet.map e I`. -/
@[simp, grind =]
theorem mem_map_iff (e : P ≃o Q) {I : IntervalClosedSet P} {y : Q} :
    y ∈ map e I ↔ e.symm y ∈ I :=
  ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx, fun h ↦ ⟨e.symm y, h, e.apply_symm_apply y⟩⟩

/-- `map` preserves the identity order isomorphism. -/
@[simp]
theorem map_refl : map (OrderIso.refl P) = OrderIso.refl (IntervalClosedSet P) := by ext I x; simp

/-- `map` is functorial under composition of order isomorphisms. -/
@[simp]
theorem map_trans (e : P ≃o Q) (f : Q ≃o R) : map (e.trans f) = (map e).trans (map f) := by
  ext I z; simp

/-- `map` commutes with inversion of order isomorphisms. -/
@[simp]
theorem map_symm (e : P ≃o Q) : map e.symm = (map e).symm := by
  ext J x
  change x ∈ map e.symm J ↔ x ∈ (map e).symm J
  rw [mem_map_iff]
  exact ⟨fun h ↦ ⟨e x, h, e.symm_apply_apply x⟩, fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩

/-- `map e` preserves `⊥`. -/
theorem map_bot (e : P ≃o Q) : map e ⊥ = ⊥ := by ext y; simp

/-- `map e` preserves `⊤`. -/
theorem map_top (e : P ≃o Q) : map e ⊤ = ⊤ := by ext y; simp

/-- Coercion of a `LowerSet P` to an `IntervalClosedSet P`. -/
def ofLowerSet (I : LowerSet P) : IntervalClosedSet P := ⟨(I : Set P), I.lower.ordConnected⟩

/-- Underlying set of `Order.IntervalClosedSet.ofLowerSet I`. -/
@[simp, grind =]
theorem coe_ofLowerSet (I : LowerSet P) :
    ((ofLowerSet I : IntervalClosedSet P) : Set P) = (I : Set P) := rfl

/-- Membership criterion for `Order.IntervalClosedSet.ofLowerSet I`. -/
@[simp, grind =]
theorem mem_ofLowerSet_iff {I : LowerSet P} {x : P} : x ∈ ofLowerSet I ↔ x ∈ I := Iff.rfl

/-- Coercion of an `UpperSet P` to an `IntervalClosedSet P`. -/
def ofUpperSet (U : UpperSet P) : IntervalClosedSet P := ⟨(U : Set P), U.upper.ordConnected⟩

/-- Underlying set of `Order.IntervalClosedSet.ofUpperSet U`. -/
@[simp, grind =]
theorem coe_ofUpperSet (U : UpperSet P) :
    ((ofUpperSet U : IntervalClosedSet P) : Set P) = (U : Set P) := rfl

/-- Membership criterion for `Order.IntervalClosedSet.ofUpperSet U`. -/
@[simp, grind =]
theorem mem_ofUpperSet_iff {U : UpperSet P} {x : P} : x ∈ ofUpperSet U ↔ x ∈ U := Iff.rfl

/-- Equivalence between `IntervalClosedSet P` and the subtype `{s : Set P | s.OrdConnected}`. -/
def equivOrdConnected : IntervalClosedSet P ≃ {s : Set P | s.OrdConnected} where
  toFun I := ⟨I, I.ordConnected⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Preorder

section Singleton

variable {P : Type*} [PartialOrder P]

/-- The singleton interval-closed set `{x}` in a poset `P`. -/
def singleton (x : P) : IntervalClosedSet P := ⟨{x}, Set.ordConnected_singleton⟩

/-- Underlying set of `Order.IntervalClosedSet.singleton x`. -/
@[simp, norm_cast, grind =]
theorem coe_singleton (x : P) : ((singleton x : IntervalClosedSet P) : Set P) = {x} := rfl

/-- Membership criterion for `Order.IntervalClosedSet.singleton x`. -/
@[simp, grind =]
theorem mem_singleton_iff {x y : P} : y ∈ singleton x ↔ y = x := Iff.rfl

/-- `Order.IntervalClosedSet.singleton` is injective. -/
theorem singleton_injective : Function.Injective (singleton : P → IntervalClosedSet P) :=
  fun _ _ h ↦ Set.singleton_injective (congrArg SetLike.coe h)

/-- Equality criterion for singleton interval-closed sets. -/
@[simp]
theorem singleton_inj {x y : P} : singleton x = singleton y ↔ x = y := singleton_injective.eq_iff

end Singleton

/-! ### 4. Interval-Closed Set Toggles and Rowmotion -/

section Toggles

variable {P Q : Type*}

/-- The interval-closed set toggle at `x : P`, specialized from `Order.togglePerm`. -/
noncomputable def toggle [Preorder P] (x : P) : Equiv.Perm (IntervalClosedSet P) :=
  (equivOrdConnected (P := P)).symm.permCongr
    (Order.togglePerm {s : Set P | s.OrdConnected} x)

/-- Every ICS toggle is an involution. -/
theorem toggle_involutive [Preorder P] (x : P) : Function.Involutive (toggle x) := fun I ↦ by
  simp only [toggle, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    togglePerm_apply]
  rw [Order.toggle_involutive]
  rfl

/-- Every ICS toggle is self-inverse. -/
@[simp]
theorem toggle_symm [Preorder P] (x : P) : (toggle x).symm = toggle x :=
  Equiv.ext fun I ↦ (toggle x).symm_apply_eq.mpr (toggle_involutive x I).symm

/-- Every ICS toggle squares to the identity. -/
@[simp]
theorem toggle_sq [Preorder P] (x : P) : toggle x ^ 2 = 1 :=
  Equiv.ext fun I ↦ by simpa [sq] using toggle_involutive x I

/-- When `x ∈ I` and `I \ {x}` is order-connected, `toggle x I` deletes `x`. -/
theorem coe_toggle_of_mem_of_sdiff [Preorder P] {x : P} {I : IntervalClosedSet P}
    (hx : x ∈ I) (hs : ((I : Set P) \ {x}).OrdConnected) :
    ((toggle x I : IntervalClosedSet P) : Set P) = (I : Set P) \ {x} :=
  Order.toggle_of_mem_of_sdiff (L := {s : Set P | s.OrdConnected})
    (I := equivOrdConnected I) hx hs

/-- When `x ∉ I` and `insert x I` is order-connected, `toggle x I` inserts `x`. -/
theorem coe_toggle_of_notMem_of_insert [Preorder P] {x : P} {I : IntervalClosedSet P}
    (hx : x ∉ I) (hi : (insert x (I : Set P)).OrdConnected) :
    ((toggle x I : IntervalClosedSet P) : Set P) = insert x (I : Set P) :=
  Order.toggle_of_notMem_of_insert (L := {s : Set P | s.OrdConnected})
    (I := equivOrdConnected I) hx hi

/-- When `x ∈ I` and `I \ {x}` is not order-connected, `toggle x` fixes `I`. -/
theorem toggle_of_mem_of_not_sdiff [Preorder P] {x : P} {I : IntervalClosedSet P}
    (hx : x ∈ I) (hs : ¬ ((I : Set P) \ {x}).OrdConnected) : toggle x I = I :=
  SetLike.coe_injective (congrArg Subtype.val
    (Order.toggle_of_mem_of_not_sdiff (L := {s : Set P | s.OrdConnected})
      (I := equivOrdConnected I) hx hs))

/-- When `x ∉ I` and `insert x I` is not order-connected, `toggle x` fixes `I`. -/
theorem toggle_of_notMem_of_not_insert [Preorder P] {x : P} {I : IntervalClosedSet P}
    (hx : x ∉ I) (hi : ¬ (insert x (I : Set P)).OrdConnected) : toggle x I = I :=
  SetLike.coe_injective (congrArg Subtype.val
    (Order.toggle_of_notMem_of_not_insert (L := {s : Set P | s.OrdConnected})
      (I := equivOrdConnected I) hx hi))

/-- Toggling at `x` does not change membership of any `y ≠ x`. -/
theorem mem_toggle_of_ne [Preorder P] {x y : P} (hxy : y ≠ x) (I : IntervalClosedSet P) :
    y ∈ toggle x I ↔ y ∈ I :=
  Order.mem_toggle_of_ne (L := {s : Set P | s.OrdConnected}) hxy (equivOrdConnected I)

/-- Criterion for deleting `x ∈ I` to preserve order-convexity: `x` cannot lie strictly between
two elements of `I`. -/
theorem ordConnected_sdiff_singleton_iff [PartialOrder P] {I : IntervalClosedSet P} {x : P}
    (hx : x ∈ I) :
    ((I : Set P) \ {x}).OrdConnected ↔ ¬ ((∃ a ∈ I, a < x) ∧ (∃ b ∈ I, x < b)) := by
  constructor
  · rintro h ⟨⟨a, ha, hax⟩, ⟨b, hb, hxb⟩⟩
    exact (h.out ⟨ha, ne_of_lt hax⟩ ⟨hb, ne_of_gt hxb⟩ ⟨le_of_lt hax, le_of_lt hxb⟩).2 rfl
  · intro h
    refine ⟨fun a ha b hb z hz ↦ ⟨I.mem_of_le_of_le ha.1 hb.1 hz.1 hz.2, ?_⟩⟩
    rintro rfl
    exact h ⟨⟨a, ha.1, lt_of_le_of_ne hz.1 ha.2⟩,
      ⟨b, hb.1, lt_of_le_of_ne hz.2 (Ne.symm hb.2)⟩⟩

/-- Criterion for inserting `x ∉ I` to preserve order-convexity: no open interval `(x, b)` or
`(a, x)` with `a, b ∈ I` may escape `I`. -/
theorem ordConnected_insert_iff [PartialOrder P] {I : IntervalClosedSet P} {x : P}
    (hx : x ∉ I) :
    (insert x (I : Set P)).OrdConnected ↔
      (∀ b ∈ I, ∀ w, x < w → w < b → w ∈ I) ∧ (∀ a ∈ I, ∀ w, a < w → w < x → w ∈ I) := by
  constructor
  · intro h
    refine ⟨fun b hb w hxw hwb ↦ ?_, fun a ha w haw hwx ↦ ?_⟩
    · exact (h.out (Set.mem_insert x _) (Set.mem_insert_of_mem x hb)
        ⟨le_of_lt hxw, le_of_lt hwb⟩).resolve_left (ne_of_gt hxw)
    · exact (h.out (Set.mem_insert_of_mem x ha) (Set.mem_insert x _)
        ⟨le_of_lt haw, le_of_lt hwx⟩).resolve_left (ne_of_lt hwx)
  · rintro ⟨hR, hL⟩
    refine ⟨fun a ha b hb w ⟨haw, hwb⟩ ↦ ?_⟩
    by_cases hwx : w = x
    · exact Or.inl hwx
    · rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact False.elim (hwx (le_antisymm hwb haw))
      · rcases eq_or_lt_of_le hwb with rfl | hwb'
        · exact Or.inr hb
        · exact Or.inr (hR b hb w (lt_of_le_of_ne haw (Ne.symm hwx)) hwb')
      · rcases eq_or_lt_of_le haw with rfl | haw'
        · exact Or.inr ha
        · exact Or.inr (hL a ha w haw' (lt_of_le_of_ne hwb hwx))
      · exact Or.inr (I.mem_of_le_of_le ha hb haw hwb)

/-- Toggles at incomparable elements of a poset commute. -/
theorem toggle_comm_of_incomparable [PartialOrder P] {x y : P}
    (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x) : Commute (toggle x) (toggle y) := by
  have hne : x ≠ y := fun h ↦ hxy (le_of_eq h)
  have hmem_indep : ∀ (u v : P), ¬ u ≤ v → ¬ v ≤ u →
      ∀ (I J : IntervalClosedSet P), (∀ w, w ≠ v → (w ∈ J ↔ w ∈ I)) →
        (u ∈ toggle u J ↔ u ∈ toggle u I) := by
    intro u v huv hvu I J hIJ
    have hu_eq : u ∈ J ↔ u ∈ I := hIJ u (fun h ↦ huv (le_of_eq h))
    by_cases huI : u ∈ I
    · have huJ : u ∈ J := hu_eq.mpr huI
      have hs_iff : ((J : Set P) \ {u}).OrdConnected ↔ ((I : Set P) \ {u}).OrdConnected := by
        rw [ordConnected_sdiff_singleton_iff huJ, ordConnected_sdiff_singleton_iff huI]
        have hlt : (∃ a ∈ J, a < u) ↔ (∃ a ∈ I, a < u) := exists_congr fun a ↦
          and_congr_left fun hau ↦ hIJ a (fun h ↦ hvu (le_of_lt (h ▸ hau)))
        have hgt : (∃ b ∈ J, u < b) ↔ (∃ b ∈ I, u < b) := exists_congr fun b ↦
          and_congr_left fun hub ↦ hIJ b (fun h ↦ huv (le_of_lt (h ▸ hub)))
        rw [hlt, hgt]
      by_cases hs : ((I : Set P) \ {u}).OrdConnected
      · have h1 : u ∉ toggle u J := by
          change u ∉ ((toggle u J : IntervalClosedSet P) : Set P)
          rw [coe_toggle_of_mem_of_sdiff huJ (hs_iff.mpr hs)]; simp
        have h2 : u ∉ toggle u I := by
          change u ∉ ((toggle u I : IntervalClosedSet P) : Set P)
          rw [coe_toggle_of_mem_of_sdiff huI hs]; simp
        simp [h1, h2]
      · rw [toggle_of_mem_of_not_sdiff huJ (fun h ↦ hs (hs_iff.mp h)),
          toggle_of_mem_of_not_sdiff huI hs]
        exact hu_eq
    · have huJ : u ∉ J := fun h ↦ huI (hu_eq.mp h)
      have hdir : ∀ A B : IntervalClosedSet P, (∀ w, w ≠ v → (w ∈ A ↔ w ∈ B)) →
          u ∉ A → u ∉ B → (insert u (A : Set P)).OrdConnected →
          (insert u (B : Set P)).OrdConnected := by
        intro A B hAB huA huB hA
        rw [ordConnected_insert_iff huA] at hA
        rw [ordConnected_insert_iff huB]
        refine ⟨fun b hb w huw hwb ↦ ?_, fun a ha w haw hwu ↦ ?_⟩
        · have hbv : b ≠ v := fun heq ↦ huv (le_of_lt (huw.trans (heq ▸ hwb)))
          have hwv : w ≠ v := fun heq ↦ huv (le_of_lt (heq ▸ huw))
          exact (hAB w hwv).mp (hA.1 b ((hAB b hbv).mpr hb) w huw hwb)
        · have hav : a ≠ v := fun heq ↦ hvu (le_of_lt ((heq ▸ haw).trans hwu))
          have hwv : w ≠ v := fun heq ↦ hvu (le_of_lt (heq ▸ hwu))
          exact (hAB w hwv).mp (hA.2 a ((hAB a hav).mpr ha) w haw hwu)
      have hi_iff : (insert u (J : Set P)).OrdConnected ↔ (insert u (I : Set P)).OrdConnected :=
        ⟨hdir J I hIJ huJ huI, hdir I J (fun w hw ↦ (hIJ w hw).symm) huI huJ⟩
      by_cases hi : (insert u (I : Set P)).OrdConnected
      · have h1 : u ∈ toggle u J := by
          change u ∈ ((toggle u J : IntervalClosedSet P) : Set P)
          rw [coe_toggle_of_notMem_of_insert huJ (hi_iff.mpr hi)]; exact Set.mem_insert u _
        have h2 : u ∈ toggle u I := by
          change u ∈ ((toggle u I : IntervalClosedSet P) : Set P)
          rw [coe_toggle_of_notMem_of_insert huI hi]; exact Set.mem_insert u _
        simp [h1, h2]
      · rw [toggle_of_notMem_of_not_insert huJ (fun h ↦ hi (hi_iff.mp h)),
          toggle_of_notMem_of_not_insert huI hi]
        exact hu_eq
  ext I w
  change w ∈ toggle x (toggle y I) ↔ w ∈ toggle y (toggle x I)
  by_cases hwx : w = x
  · rw [hwx, mem_toggle_of_ne hne (toggle x I)]
    exact hmem_indep x y hxy hyx I (toggle y I) (fun z hz ↦ mem_toggle_of_ne hz I)
  · by_cases hwy : w = y
    · rw [hwy, mem_toggle_of_ne (Ne.symm hne) (toggle y I)]
      exact (hmem_indep y x hyx hxy I (toggle x I) (fun z hz ↦ mem_toggle_of_ne hz I)).symm
    · rw [mem_toggle_of_ne hwx, mem_toggle_of_ne hwy, mem_toggle_of_ne hwy, mem_toggle_of_ne hwx]

/-- Rowmotion along a bijection `e : Fin (Fintype.card P) ≃ P`, applying ICS toggles in reverse
order from `e (N - 1)` down to `e 0`. -/
noncomputable def rowmotionAlong [PartialOrder P] [Fintype P]
    (e : Fin (Fintype.card P) ≃ P) : Equiv.Perm (IntervalClosedSet P) :=
  ((List.finRange (Fintype.card P)).map (fun i ↦ toggle (e i))).prod

/-- The global three-term formula of Elder–Lafrenière–McNicholas–Striker–Welch (2024, Theorem 2.20)
for rowmotion on interval-closed sets. -/
def elmswGlobalRow [Preorder P] (I : IntervalClosedSet P) : Set P :=
  incomparableSet (I : Set P) ∪
    ((lowerClosure (incomparableIn (I : Set P) (ceiling (I : Set P))) : Set P) \
      ((I : Set P) ∪ (lowerClosure (ceiling (I : Set P)) : Set P))) ∪
    ((lowerClosure (ceiling (I : Set P)) : Set P) \
      (lowerClosure (minElements (I : Set P) ∩ (lowerClosure (ceiling (I : Set P)) : Set P)) :
        Set P))

/-- Definitional unfolding of `Order.IntervalClosedSet.elmswGlobalRow`. -/
theorem elmswGlobalRow_def [Preorder P] (I : IntervalClosedSet P) :
    elmswGlobalRow I =
      incomparableSet (I : Set P) ∪
        ((lowerClosure (incomparableIn (I : Set P) (ceiling (I : Set P))) : Set P) \
          ((I : Set P) ∪ (lowerClosure (ceiling (I : Set P)) : Set P))) ∪
        ((lowerClosure (ceiling (I : Set P)) : Set P) \
          (lowerClosure (minElements (I : Set P) ∩ (lowerClosure (ceiling (I : Set P)) : Set P)) :
            Set P)) := rfl

section ElmswProof

variable [PartialOrder P] [Finite P]

private lemma mem_elmswGlobalRow_iff_aux (I : IntervalClosedSet P) (x : P) :
    x ∈ elmswGlobalRow I ↔
      (x ∈ incomparableSet (ceiling (I : Set P)) ∧ x ∉ I) ∨
        (x ∈ (lowerClosure (ceiling (I : Set P)) : Set P) ∧
          x ∉ (lowerClosure (minElements (I : Set P) ∩
            (lowerClosure (ceiling (I : Set P)) : Set P)) : Set P)) := by
  set C : Set P := ceiling (I : Set P)
  constructor
  · rintro ((hx | ⟨⟨y, ⟨hyI, hyInc⟩, hxy⟩, hxnot⟩) | hx)
    · have hxI : x ∉ I := fun h ↦ (hx x h).1 le_rfl
      by_cases hxC : x ∈ (lowerClosure C : Set P)
      · exact Or.inr ⟨hxC, fun ⟨m, ⟨hmMin, _⟩, hxm⟩ ↦ (hx m (minElements_subset _ hmMin)).1 hxm⟩
      · refine Or.inl ⟨fun c hc ↦ ⟨fun hxc ↦ hxC ⟨c, hc, hxc⟩, fun hcx ↦ ?_⟩, hxI⟩
        obtain ⟨y, hyI, hyc⟩ := ceiling_subset_upperClosure _ hc
        exact (hx y hyI).2 (hyc.trans hcx)
    · refine Or.inl ⟨fun c hc ↦ ⟨fun hxc ↦ hxnot (Or.inr ⟨c, hc, hxc⟩),
        fun hcx ↦ (hyInc c hc).2 (hcx.trans hxy)⟩, fun h ↦ hxnot (Or.inl h)⟩
    · exact Or.inr hx
  · rintro (⟨hxInc, hxI⟩ | hx)
    · by_cases hxI_inc : x ∈ incomparableSet (I : Set P)
      · exact Or.inl (Or.inl hxI_inc)
      · apply Or.inl ∘ Or.inr
        have hxC : x ∉ (lowerClosure C : Set P) := fun ⟨c, hc, hxc⟩ ↦ (hxInc c hc).1 hxc
        refine ⟨?_, fun h ↦ h.elim hxI hxC⟩
        simp only [mem_incomparableSet_iff, not_forall, not_and_or, not_not] at hxI_inc
        obtain ⟨y, hyI, hxy | hyx⟩ := hxI_inc
        · refine ⟨y, ⟨hyI, fun c hc ↦ ⟨fun hyc ↦ (hxInc c hc).1 (hxy.trans hyc), fun hcy ↦ ?_⟩⟩,
            hxy⟩
          obtain ⟨z, hzI, hzc⟩ := ceiling_subset_upperClosure _ hc
          exact Set.disjoint_left.mp (ceiling_disjoint (I : Set P)) hc
            (I.mem_of_le_of_le hzI hyI hzc hcy)
        · obtain ⟨c, hc, hcx⟩ := exists_mem_ceiling_le ⟨⟨y, hyI, hyx⟩, hxI⟩
          exact False.elim ((hxInc c hc).2 hcx)
    · exact Or.inr hx

private lemma ceiling_subset_elmswGlobalRow (I : IntervalClosedSet P) :
    ceiling (I : Set P) ⊆ elmswGlobalRow I := by
  intro c hc
  rw [mem_elmswGlobalRow_iff_aux]
  refine Or.inr ⟨⟨c, hc, le_rfl⟩, fun ⟨m, ⟨hmMin, _⟩, hcm⟩ ↦ ?_⟩
  obtain ⟨z, hzI, hzc⟩ := ceiling_subset_upperClosure _ hc
  exact Set.disjoint_left.mp (ceiling_disjoint (I : Set P)) hc
    (I.mem_of_le_of_le hzI (minElements_subset _ hmMin) hzc hcm)

private lemma notMem_lowerClosure_min_of_mem_elmswGlobalRow (I : IntervalClosedSet P) {x : P}
    (hx : x ∈ elmswGlobalRow I) :
    x ∉ (lowerClosure (minElements (I : Set P) ∩
      (lowerClosure (ceiling (I : Set P)) : Set P)) : Set P) := by
  rw [mem_elmswGlobalRow_iff_aux] at hx
  rintro ⟨m, ⟨hmMin, ⟨c, hc, hmc⟩⟩, hxm⟩
  rcases hx with ⟨hxInc, _⟩ | ⟨_, hxnot⟩
  · exact (hxInc c hc).1 (hxm.trans hmc)
  · exact hxnot ⟨m, ⟨hmMin, ⟨c, hc, hmc⟩⟩, hxm⟩

private lemma ordConnected_elmswGlobalRow (I : IntervalClosedSet P) :
    (elmswGlobalRow I).OrdConnected := by
  refine ⟨fun a ha b hb w ⟨haw, hwb⟩ ↦ ?_⟩
  have hw_notM : w ∉ (lowerClosure (minElements (I : Set P) ∩
      (lowerClosure (ceiling (I : Set P)) : Set P)) : Set P) :=
    fun h ↦ notMem_lowerClosure_min_of_mem_elmswGlobalRow I ha ((lowerClosure _).lower haw h)
  rw [mem_elmswGlobalRow_iff_aux] at hb ⊢
  rcases hb with ⟨hbInc, hbI⟩ | ⟨hbC, _⟩
  · by_cases hwC : w ∈ (lowerClosure (ceiling (I : Set P)) : Set P)
    · exact Or.inr ⟨hwC, hw_notM⟩
    · refine Or.inl ⟨fun c hc ↦ ⟨fun hwc ↦ hwC ⟨c, hc, hwc⟩,
        fun hcw ↦ (hbInc c hc).2 (hcw.trans hwb)⟩, fun hwI ↦ ?_⟩
      obtain ⟨c, hc, hcb⟩ := exists_mem_ceiling_le ⟨⟨w, hwI, hwb⟩, hbI⟩
      exact (hbInc c hc).2 hcb
  · exact Or.inr ⟨(lowerClosure _).lower hwb hbC, hw_notM⟩

private lemma mem_elmswGlobalRow_of_mem_iff (I : IntervalClosedSet P) {x : P} (hx : x ∈ I) :
    x ∈ elmswGlobalRow I ↔ (∃ z ∈ I, z < x) ∧ (∃ y ∈ elmswGlobalRow I, x < y) := by
  rw [mem_elmswGlobalRow_iff_aux]
  have h1 : x ∈ (lowerClosure (ceiling (I : Set P)) : Set P) ↔
      ∃ y ∈ elmswGlobalRow I, x < y := by
    constructor
    · rintro ⟨c, hc, hxc⟩
      exact ⟨c, ceiling_subset_elmswGlobalRow I hc, lt_of_le_of_ne hxc
        (fun h ↦ Set.disjoint_left.mp (ceiling_disjoint (I : Set P)) hc (h ▸ hx))⟩
    · rintro ⟨y, hyR, hxy⟩
      rw [mem_elmswGlobalRow_iff_aux] at hyR
      rcases hyR with ⟨hyInc, hyI⟩ | ⟨hyC, _⟩
      · obtain ⟨c, hc, hcy⟩ := exists_mem_ceiling_le ⟨⟨x, hx, le_of_lt hxy⟩, hyI⟩
        exact False.elim ((hyInc c hc).2 hcy)
      · exact (lowerClosure _).lower (le_of_lt hxy) hyC
  constructor
  · rintro (⟨_, hx'⟩ | ⟨hxC, hxnotM⟩)
    · exact False.elim (hx' hx)
    · refine ⟨?_, h1.mp hxC⟩
      by_contra hno
      push Not at hno
      have hxMin : x ∈ minElements (I : Set P) :=
        ⟨hx, fun z hz hzx ↦ by_contra fun hxz ↦ hno z hz (lt_of_le_not_ge hzx hxz)⟩
      exact hxnotM ⟨x, ⟨hxMin, hxC⟩, le_rfl⟩
  · rintro ⟨⟨z, hzI, hzx⟩, hy⟩
    refine Or.inr ⟨h1.mpr hy, fun ⟨m, ⟨hmMin, _⟩, hxm⟩ ↦
      hmMin.not_lt hzI (lt_of_lt_of_le hzx hxm)⟩

private lemma mem_elmswGlobalRow_of_notMem_iff (I : IntervalClosedSet P) {x : P} (hx : x ∉ I) :
    x ∈ elmswGlobalRow I ↔
      (∀ y ∈ elmswGlobalRow I, ∀ w, x < w → w < y → w ∈ elmswGlobalRow I) ∧
        (∀ z ∈ I, ∀ w, z < w → w < x → w ∈ I) := by
  constructor
  · intro hxR
    refine ⟨fun y hy w hxw hwy ↦
      (ordConnected_elmswGlobalRow I).out hxR hy ⟨le_of_lt hxw, le_of_lt hwy⟩,
      fun z hz w hzw hwx ↦ ?_⟩
    by_contra hwI
    obtain ⟨c, hc, hcw⟩ := exists_mem_ceiling_le ⟨⟨z, hz, le_of_lt hzw⟩, hwI⟩
    have hcx : c < x := lt_of_le_of_lt hcw hwx
    rw [mem_elmswGlobalRow_iff_aux] at hxR
    rcases hxR with ⟨hxInc, _⟩ | ⟨⟨c', hc', hxc'⟩, _⟩
    · exact (hxInc c hc).2 (le_of_lt hcx)
    · exact isAntichain_ceiling (I : Set P) hc hc' (ne_of_lt (lt_of_lt_of_le hcx hxc'))
        (le_of_lt (lt_of_lt_of_le hcx hxc'))
  · rintro ⟨hR, hI⟩
    by_contra hxR
    have hxR' := hxR
    rw [mem_elmswGlobalRow_iff_aux] at hxR'
    have hnotInc : x ∉ incomparableSet (ceiling (I : Set P)) := fun h ↦ hxR' (Or.inl ⟨h, hx⟩)
    simp only [mem_incomparableSet_iff, not_forall, not_and_or, not_not] at hnotInc
    obtain ⟨c, hc, hxc | hcx⟩ := hnotInc
    · have hxM : x ∈ (lowerClosure (minElements (I : Set P) ∩
          (lowerClosure (ceiling (I : Set P)) : Set P)) : Set P) :=
        by_contra fun hnotM ↦ hxR' (Or.inr ⟨⟨c, hc, hxc⟩, hnotM⟩)
      obtain ⟨m, ⟨hmMin, ⟨c', hc', hmc'⟩⟩, hxm⟩ := hxM
      have hmI : m ∈ I := minElements_subset _ hmMin
      have hxm_lt : x < m := lt_of_le_of_ne hxm (fun h ↦ hx (h ▸ hmI))
      have hmc'_lt : m < c' := lt_of_le_of_ne hmc' (fun h ↦
        Set.disjoint_left.mp (ceiling_disjoint (I : Set P)) hc' (h ▸ hmI))
      exact notMem_lowerClosure_min_of_mem_elmswGlobalRow I
        (hR c' (ceiling_subset_elmswGlobalRow I hc') m hxm_lt hmc'_lt)
        ⟨m, ⟨hmMin, ⟨c', hc', hmc'⟩⟩, le_rfl⟩
    · have hcI : c ∉ I := Set.disjoint_left.mp (ceiling_disjoint (I : Set P)) hc
      have hcx_lt : c < x := lt_of_le_of_ne hcx (fun h ↦
        hxR (h ▸ ceiling_subset_elmswGlobalRow I hc))
      obtain ⟨z, hzI, hzc⟩ := ceiling_subset_upperClosure _ hc
      exact hcI (hI z hzI c (lt_of_le_of_ne hzc (fun h ↦ hcI (h ▸ hzI))) hcx_lt)

end ElmswProof

/-- **ELMSW Global Rowmotion Theorem** (Elder–Lafrenière–McNicholas–Striker–Welch 2024,
Theorem 2.20): applying ICS toggles in the reverse order of any linear extension `e` produces the
interval-closed set with carrier `elmswGlobalRow I`. -/
theorem coe_rowmotionAlong_eq_elmswGlobalRow [PartialOrder P] [Fintype P]
    {e : Fin (Fintype.card P) ≃ P} (he : e.IsLinearExtension) (I : IntervalClosedSet P) :
    ((rowmotionAlong e I : IntervalClosedSet P) : Set P) = elmswGlobalRow I := by
  let N := Fintype.card P
  let L : List (Equiv.Perm (IntervalClosedSet P)) :=
    (List.finRange N).map (fun i ↦ toggle (e i))
  let R : Set P := elmswGlobalRow I
  let U : ℕ → Set P := fun k ↦ {w : P | k ≤ (e.symm w).val}
  have hstep : ∀ d ≤ N,
      (((L.drop (N - d)).prod I : IntervalClosedSet P) : Set P) =
        (R ∩ U (N - d)) ∪ ((I : Set P) \ U (N - d)) := by
    intro d
    induction d with
    | zero =>
      intro _
      have hdropN : L.drop N = [] := List.drop_eq_nil_of_le (by simp [L])
      have hUN : U N = ∅ := Set.ext fun w ↦ by
        simp only [Set.mem_empty_iff_false, iff_false]
        exact not_le_of_gt (e.symm w).isLt
      simp [hdropN, hUN]
    | succ d ih =>
      intro hd
      set k := N - (d + 1)
      have hkN : k < N := by omega
      have hk1 : k + 1 = N - d := by omega
      have ih' := ih (by omega); rw [← hk1] at ih'
      set x : P := e ⟨k, hkN⟩
      set J : IntervalClosedSet P := (L.drop (k + 1)).prod I
      have hdrop : L.drop k = toggle x :: L.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [L, hkN])]; congr 1; simp [L, x]
      have hx_symm : (e.symm x).val = k := by simp [x]
      have hx_notU : x ∉ U (k + 1) := by change ¬ (k + 1 ≤ (e.symm x).val); omega
      have hJ_mem : ∀ w, w ∈ J ↔ (w ∈ R ∧ w ∈ U (k + 1)) ∨ (w ∈ I ∧ w ∉ U (k + 1)) := fun w ↦ by
        change w ∈ ((J : IntervalClosedSet P) : Set P) ↔ _; rw [ih']; rfl
      have hJ_gt : ∀ y, x < y → (y ∈ J ↔ y ∈ R) := fun y hxy ↦ by
        have hyU : y ∈ U (k + 1) := by
          have : (e.symm x).val < (e.symm y).val := he.symm_lt_of_lt hxy
          change k + 1 ≤ (e.symm y).val; omega
        simp [hJ_mem y, hyU]
      have hJ_lt : ∀ z, z < x → (z ∈ J ↔ z ∈ I) := fun z hzx ↦ by
        have hzU : z ∉ U (k + 1) := by
          have : (e.symm z).val < (e.symm x).val := he.symm_lt_of_lt hzx
          change ¬ (k + 1 ≤ (e.symm z).val); omega
        simp [hJ_mem z, hzU]
      have hJ_x : x ∈ J ↔ x ∈ I := by simp [hJ_mem x, hx_notU]
      have hx_toggle : x ∈ toggle x J ↔ x ∈ R := by
        by_cases hxI : x ∈ I
        · have hxJ : x ∈ J := hJ_x.mpr hxI
          have hcond : ¬ ((J : Set P) \ {x}).OrdConnected ↔ x ∈ R := by
            rw [ordConnected_sdiff_singleton_iff hxJ, not_not, mem_elmswGlobalRow_of_mem_iff I hxI]
            exact ⟨fun ⟨⟨z, hz, hzx⟩, ⟨y, hy, hxy⟩⟩ ↦
                ⟨⟨z, (hJ_lt z hzx).mp hz, hzx⟩, ⟨y, (hJ_gt y hxy).mp hy, hxy⟩⟩,
              fun ⟨⟨z, hz, hzx⟩, ⟨y, hy, hxy⟩⟩ ↦
                ⟨⟨z, (hJ_lt z hzx).mpr hz, hzx⟩, ⟨y, (hJ_gt y hxy).mpr hy, hxy⟩⟩⟩
          by_cases hs : ((J : Set P) \ {x}).OrdConnected
          · have h1 : x ∉ toggle x J := by
              change x ∉ ((toggle x J : IntervalClosedSet P) : Set P)
              rw [coe_toggle_of_mem_of_sdiff hxJ hs]; simp
            simp [h1, show x ∉ R from fun h ↦ hcond.mpr h hs]
          · rw [toggle_of_mem_of_not_sdiff hxJ hs]; simp [hxJ, hcond.mp hs]
        · have hxJ : x ∉ J := fun h ↦ hxI (hJ_x.mp h)
          have hcond : (insert x (J : Set P)).OrdConnected ↔ x ∈ R := by
            rw [ordConnected_insert_iff hxJ, mem_elmswGlobalRow_of_notMem_iff I hxI]
            exact ⟨fun ⟨h1, h2⟩ ↦
                ⟨fun y hy w hxw hwy ↦ (hJ_gt w hxw).mp
                    (h1 y ((hJ_gt y (hxw.trans hwy)).mpr hy) w hxw hwy),
                 fun z hz w hzw hwx ↦ (hJ_lt w hwx).mp
                    (h2 z ((hJ_lt z (hzw.trans hwx)).mpr hz) w hzw hwx)⟩,
              fun ⟨h1, h2⟩ ↦
                ⟨fun y hy w hxw hwy ↦ (hJ_gt w hxw).mpr
                    (h1 y ((hJ_gt y (hxw.trans hwy)).mp hy) w hxw hwy),
                 fun z hz w hzw hwx ↦ (hJ_lt w hwx).mpr
                    (h2 z ((hJ_lt z (hzw.trans hwx)).mp hz) w hzw hwx)⟩⟩
          by_cases hi : (insert x (J : Set P)).OrdConnected
          · have h1 : x ∈ toggle x J := by
              change x ∈ ((toggle x J : IntervalClosedSet P) : Set P)
              rw [coe_toggle_of_notMem_of_insert hxJ hi]; exact Set.mem_insert x _
            simp [h1, hcond.mp hi]
          · rw [toggle_of_notMem_of_not_insert hxJ hi]
            simp [hxJ, show x ∉ R from fun h ↦ hi (hcond.mpr h)]
      rw [hdrop, List.prod_cons, Equiv.Perm.mul_apply]
      ext w
      change w ∈ toggle x J ↔ (w ∈ R ∧ w ∈ U k) ∨ (w ∈ I ∧ w ∉ U k)
      by_cases hwx : w = x
      · rw [hwx]
        have hxUk : x ∈ U k := by change k ≤ (e.symm x).val; omega
        simp [hx_toggle, hxUk]
      · have hU_iff : w ∈ U k ↔ w ∈ U (k + 1) := by
          change k ≤ (e.symm w).val ↔ k + 1 ≤ (e.symm w).val
          have hne : (e.symm w).val ≠ k := fun h ↦
            hwx (by simpa [x] using congrArg e (Fin.ext h : e.symm w = ⟨k, hkN⟩))
          omega
        rw [mem_toggle_of_ne hwx J, hJ_mem w, hU_iff]
  have h0 := hstep N le_rfl
  have hU0 : U 0 = Set.univ := Set.ext fun _ ↦ by simp [U]
  simpa [rowmotionAlong, L, N, hU0] using h0

/-- Rowmotion along a linear extension is independent of the chosen linear extension. -/
theorem rowmotionAlong_eq_of_isLinearExtension [PartialOrder P] [Fintype P]
    {e₁ e₂ : Fin (Fintype.card P) ≃ P}
    (he₁ : e₁.IsLinearExtension) (he₂ : e₂.IsLinearExtension) :
    rowmotionAlong e₁ = rowmotionAlong e₂ :=
  Equiv.ext fun I ↦ SetLike.coe_injective
    ((coe_rowmotionAlong_eq_elmswGlobalRow he₁ I).trans
      (coe_rowmotionAlong_eq_elmswGlobalRow he₂ I).symm)

/-- Canonical toggle-defined rowmotion on interval-closed sets of a finite poset `P`,
defined via any linear extension of `P`. -/
noncomputable def rowmotion [PartialOrder P] [Fintype P] :
    Equiv.Perm (IntervalClosedSet P) :=
  rowmotionAlong (Equiv.exists_isLinearExtension P).choose

/-- `rowmotion` equals `rowmotionAlong e` for any linear extension `e` of `P`. -/
theorem rowmotion_eq_rowmotionAlong [PartialOrder P] [Fintype P]
    {e : Fin (Fintype.card P) ≃ P} (he : e.IsLinearExtension) :
    rowmotion = rowmotionAlong e :=
  rowmotionAlong_eq_of_isLinearExtension (Equiv.exists_isLinearExtension P).choose_spec he

/-- The global three-term ELMSW formula holds for canonical `IntervalClosedSet.rowmotion`. -/
theorem coe_rowmotion_eq_elmswGlobalRow [PartialOrder P] [Fintype P]
    (I : IntervalClosedSet P) :
    ((rowmotion I : IntervalClosedSet P) : Set P) = elmswGlobalRow I :=
  coe_rowmotionAlong_eq_elmswGlobalRow (Equiv.exists_isLinearExtension P).choose_spec I

/-- Rowmotion sends the empty interval-closed set `⊥` to `⊤`. -/
@[simp]
theorem rowmotion_bot [PartialOrder P] [Fintype P] :
    rowmotion (⊥ : IntervalClosedSet P) = ⊤ := by
  apply SetLike.coe_injective
  rw [coe_rowmotion_eq_elmswGlobalRow, elmswGlobalRow_def]; simp

/-- Rowmotion sends the full interval-closed set `⊤` to `⊥`. -/
@[simp]
theorem rowmotion_top [PartialOrder P] [Fintype P] :
    rowmotion (⊤ : IntervalClosedSet P) = ⊥ := by
  apply SetLike.coe_injective
  rw [coe_rowmotion_eq_elmswGlobalRow, elmswGlobalRow_def]; simp

/-- Order isomorphisms commute with `Order.IntervalClosedSet.rowmotion`. -/
theorem map_rowmotion [PartialOrder P] [Fintype P] [PartialOrder Q] [Fintype Q]
    (e : P ≃o Q) (I : IntervalClosedSet P) :
    map e (rowmotion I) = rowmotion (map e I) := by
  apply SetLike.coe_injective
  have hlow : ∀ s : Set P, e '' (lowerClosure s : Set P) = (lowerClosure (e '' s) : Set Q) :=
    fun s ↦ by rw [lowerClosure_image]; rfl
  rw [coe_map, coe_rowmotion_eq_elmswGlobalRow, coe_rowmotion_eq_elmswGlobalRow,
    elmswGlobalRow_def, elmswGlobalRow_def, coe_map]
  simp only [Set.image_union, Set.image_sdiff e.injective, Set.image_inter e.injective, hlow,
    image_incomparableSet, image_incomparableIn, image_minElements, image_ceiling]

/-- Order isomorphisms conjugate `IntervalClosedSet.rowmotion` on `P` to `rowmotion` on `Q`. -/
theorem rowmotion_conj_map [PartialOrder P] [Fintype P] [PartialOrder Q] [Fintype Q]
    (e : P ≃o Q) : (map e).toEquiv.permCongr rowmotion = rowmotion := by
  ext J x
  change x ∈ map e (rowmotion ((map e).symm J)) ↔ x ∈ rowmotion J
  rw [map_rowmotion, OrderIso.apply_symm_apply]

end Toggles

end IntervalClosedSet

/-! ### 5. Signed Cardinality on Graded Posets -/

section SignedCard

variable {P : Type*} [Preorder P] [GradeOrder ℕ P]

/-- The parity sign `(-1)^{grade(x)} ∈ {1, -1}` of an element `x` in an `ℕ`-graded poset. -/
def signedCardElem (x : P) : ℤ := if Even (grade ℕ x) then 1 else -1

/-- Definitional unfolding of `Order.signedCardElem`. -/
theorem signedCardElem_def (x : P) :
    signedCardElem x = if Even (grade ℕ x) then 1 else -1 := rfl

/-- Elements of even rank have `signedCardElem x = 1`. -/
@[simp]
theorem signedCardElem_even {x : P} (h : Even (grade ℕ x)) : signedCardElem x = 1 :=
  ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h))

/-- Elements of odd rank have `signedCardElem x = -1`. -/
@[simp]
theorem signedCardElem_odd {x : P} (h : Odd (grade ℕ x)) : signedCardElem x = -1 :=
  ite_eq_right_iff.mpr (fun he ↦ False.elim (Nat.not_even_iff_odd.mpr h he))

/-- `signedCardElem x` equals `(-1 : ℤ) ^ grade ℕ x`. -/
theorem signedCardElem_eq_neg_one_pow (x : P) :
    signedCardElem x = (-1 : ℤ) ^ grade ℕ x := by
  rcases Nat.even_or_odd (grade ℕ x) with h | h
  · rw [signedCardElem_even h, h.neg_one_pow]
  · rw [signedCardElem_odd h, h.neg_one_pow]

section FiniteSignedCard

variable [Fintype P]

/-- The signed cardinality `∑_{x ∈ s} (-1)^{grade(x)}` of a subset `s` of a finite `ℕ`-graded
poset. -/
noncomputable def signedCard (s : Set P) : ℤ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (· ∈ s), signedCardElem x

/-- Definitional evaluation of `Order.signedCard` using any decidable membership predicate. -/
theorem signedCard_def (s : Set P) [DecidablePred (· ∈ s)] :
    signedCard s = ∑ x ∈ Finset.univ.filter (· ∈ s), signedCardElem x := by
  classical
  unfold signedCard
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- Rational-valued signed cardinality of a subset `s` of a finite `ℕ`-graded poset. -/
noncomputable def signedCardRat (s : Set P) : ℚ := (signedCard s : ℚ)

/-- Definitional unfolding of `Order.signedCardRat`. -/
theorem signedCardRat_def (s : Set P) : signedCardRat s = (signedCard s : ℚ) := rfl

/-- The signed cardinality of the empty set is `0`. -/
@[simp]
theorem signedCard_empty : signedCard (∅ : Set P) = 0 := by
  classical
  simp [signedCard_def]

/-- The signed cardinality of a singleton `{x}` is `signedCardElem x`. -/
@[simp]
theorem signedCard_singleton (x : P) : signedCard ({x} : Set P) = signedCardElem x := by
  classical
  rw [signedCard_def]
  convert Finset.sum_singleton signedCardElem x
  ext y; simp

/-- Signed cardinality is additive on disjoint subsets. -/
theorem signedCard_union_of_disjoint {s t : Set P} (h : Disjoint s t) :
    signedCard (s ∪ t) = signedCard s + signedCard t := by
  classical
  rw [signedCard_def, signedCard_def, signedCard_def]
  have hdisj : Disjoint (Finset.univ.filter (· ∈ s)) (Finset.univ.filter (· ∈ t)) :=
    Finset.disjoint_left.mpr fun x hxs hxt ↦
      Set.disjoint_left.mp h (Finset.mem_filter.mp hxs).2 (Finset.mem_filter.mp hxt).2
  rw [← Finset.sum_union hdisj]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext x; simp

/-- The signed cardinalities of `s` and `sᶜ` sum to the signed cardinality of `Set.univ`. -/
theorem signedCard_add_compl (s : Set P) :
    signedCard s + signedCard sᶜ = signedCard (Set.univ : Set P) := by
  rw [← signedCard_union_of_disjoint disjoint_compl_right, Set.union_compl_self]

/-- Signed cardinality of a set difference `s \ t` when `t ⊆ s`. -/
theorem signedCard_sdiff {s t : Set P} (h : t ⊆ s) :
    signedCard (s \ t) = signedCard s - signedCard t := by
  have hadd := signedCard_union_of_disjoint (s := s \ t) (t := t) disjoint_sdiff_self_left
  rw [Set.sdiff_union_of_subset h] at hadd
  omega

end FiniteSignedCard

end SignedCard

/-! ### 6. Concrete Non-Vacuous Checks on `Fin 2` -/

namespace IntervalClosedSet

/-- On the 2-element chain `Fin 2`, `rowmotion ⊥ = ⊤`. -/
theorem rowmotion_fin_two_bot : rowmotion (⊥ : IntervalClosedSet (Fin 2)) = ⊤ := rowmotion_bot

/-- On the 2-element chain `Fin 2`, `rowmotion ⊤ = ⊥`. -/
theorem rowmotion_fin_two_top : rowmotion (⊤ : IntervalClosedSet (Fin 2)) = ⊥ := rowmotion_top

/-- On the 2-element chain `Fin 2`, `rowmotion {0} = {1}`. -/
theorem rowmotion_fin_two_singleton_zero :
    rowmotion (singleton (0 : Fin 2)) = singleton 1 := by
  let e : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := (Fin.castOrderIso (Fintype.card_fin 2)).toEquiv
  have he : e.IsLinearExtension := (Fin.castOrderIso (Fintype.card_fin 2)).isLinearExtension
  rw [rowmotion_eq_rowmotionAlong he]
  have h1 : toggle (1 : Fin 2) (singleton (0 : Fin 2)) = ⊤ := by
    apply SetLike.coe_injective
    have heq : insert (1 : Fin 2) ({0} : Set (Fin 2)) = Set.univ := by ext x; fin_cases x <;> simp
    have hins : (insert (1 : Fin 2) (singleton (0 : Fin 2) : Set (Fin 2))).OrdConnected := by
      rw [coe_singleton, heq]; exact Set.ordConnected_univ
    rw [coe_toggle_of_notMem_of_insert (by simp) hins, coe_singleton, coe_top, heq]
  have h0 : toggle (0 : Fin 2) (⊤ : IntervalClosedSet (Fin 2)) = singleton 1 := by
    apply SetLike.coe_injective
    have heq : (Set.univ : Set (Fin 2)) \ {0} = {1} := by ext x; fin_cases x <;> simp
    have hsdiff : (((⊤ : IntervalClosedSet (Fin 2)) : Set (Fin 2)) \ {0}).OrdConnected := by
      rw [coe_top, heq]; exact Set.ordConnected_singleton
    rw [coe_toggle_of_mem_of_sdiff (mem_top 0) hsdiff, coe_top, coe_singleton, heq]
  have hprod : rowmotionAlong e (singleton (0 : Fin 2)) =
      toggle (0 : Fin 2) (toggle (1 : Fin 2) (singleton (0 : Fin 2))) := by
    simp [rowmotionAlong, e, List.finRange]
  rw [hprod, h1, h0]

/-- On the 2-element chain `Fin 2`, `rowmotion {1} = {0}`. -/
theorem rowmotion_fin_two_singleton_one :
    rowmotion (singleton (1 : Fin 2)) = singleton 0 := by
  let e : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := (Fin.castOrderIso (Fintype.card_fin 2)).toEquiv
  have he : e.IsLinearExtension := (Fin.castOrderIso (Fintype.card_fin 2)).isLinearExtension
  rw [rowmotion_eq_rowmotionAlong he]
  have h1 : toggle (1 : Fin 2) (singleton (1 : Fin 2)) = ⊥ := by
    apply SetLike.coe_injective
    have hsdiff : ((singleton (1 : Fin 2) : Set (Fin 2)) \ {1}).OrdConnected := by
      simp [Set.ordConnected_empty]
    rw [coe_toggle_of_mem_of_sdiff (by simp) hsdiff, coe_singleton, coe_bot]; simp
  have h0 : toggle (0 : Fin 2) (⊥ : IntervalClosedSet (Fin 2)) = singleton 0 := by
    apply SetLike.coe_injective
    have heq : insert (0 : Fin 2) (∅ : Set (Fin 2)) = {0} := by ext x; simp
    have hins :
        (insert (0 : Fin 2) ((⊥ : IntervalClosedSet (Fin 2)) : Set (Fin 2))).OrdConnected := by
      rw [coe_bot, heq]; exact Set.ordConnected_singleton
    rw [coe_toggle_of_notMem_of_insert (notMem_bot 0) hins, coe_bot, coe_singleton, heq]
  have hprod : rowmotionAlong e (singleton (1 : Fin 2)) =
      toggle (0 : Fin 2) (toggle (1 : Fin 2) (singleton (1 : Fin 2))) := by
    simp [rowmotionAlong, e, List.finRange]
  rw [hprod, h1, h0]

/-- The 2-element chain `Fin 2` has exactly `4` interval-closed sets. -/
theorem card_intervalClosedSet_fin_two : Fintype.card (IntervalClosedSet (Fin 2)) = 4 := by
  classical
  have e : IntervalClosedSet (Fin 2) ≃ Finset (Fin 2) :=
    { toFun := fun I ↦ (I : Set (Fin 2)).toFinset
      invFun := fun s ↦ ⟨(s : Set (Fin 2)), ⟨fun a ha b hb z hz ↦ by
        fin_cases a <;> fin_cases b <;> fin_cases z <;> simp_all⟩⟩
      left_inv := fun I ↦ by ext x; simp
      right_inv := fun s ↦ by ext x; simp }
  rw [Fintype.card_congr e, Fintype.card_finset, Fintype.card_fin]
  rfl

end IntervalClosedSet

end Order
