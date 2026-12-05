module

public import PaperLib.Order.PartialOrder.Mereology.Defs
public import Mathlib.Data.Set.BooleanAlgebra
public import Mathlib.Order.WithBot

/-!
# Mereological Sum Calculus and Tarski's Complete Boolean Algebra Representation

This module develops the persistence and supremum calculus of mereological sums and establishes
Tarski's bidirectional representation between nonempty classical mereological partial orders and
nontrivial complete Boolean algebras:

1. **Persistence, union absorption, suprema, bounds, and order-isomorphism invariance**:
   Establishes upward persistence of `PaperLib.Mereology.Overlaps` and downward heredity of
   `PaperLib.Mereology.DisjointRel` under transitivity, the sum characterization of overlap, union
   absorption `PaperLib.Mereology.IsSum.union`, the least-upper-bound property of mereological sums
   (`PaperLib.Mereology.IsSum.le_of_upperBound`, `PaperLib.Mereology.IsSum.isLUB`,
   `PaperLib.Mereology.theSum_isLUB`, `PaperLib.Mereology.isSum_ofLE_iff_isLUB`), Pietruszczak's
   sum-uniqueness equivalence for partial orders with unrestricted sums
   (`PaperLib.Mereology.isMereologicalOrder_iff_hasUniqueSums`), the greatest element
   `PaperLib.Mereology.topElem`, absence of a least element on nontrivial mereological orders
   (`PaperLib.Mereology.not_exists_isBot_of_nontrivial`), and invariance across order isomorphisms
   (`PaperLib.OrderIso.isMereologicalOrder`, `PaperLib.OrderIso.isMereologicalOrder_iff`).
2. **Tarski's representation theorem, Part I (from complete Boolean algebras to mereology)**:
   Equips the subtype `{x : B // x ≠ ⊥}` of non-bottom elements of any `CompleteBooleanAlgebra B`
   with `PaperLib.Mereology.IsMereologicalOrder`
   (`PaperLib.Mereology.instIsMereologicalOrderSubtypeNeBot`), characterizing nonemptiness via
   `Nontrivial B`, overlap via `x.1 ⊓ y.1 ≠ ⊥`, disjointness via `Disjoint x.1 y.1`, and
   mereological sums via nonempty suprema `sSup (Subtype.val '' X)`, and specializes these
   characterizations to `{s : Set α // s.Nonempty}` via
   `PaperLib.Mereology.nonemptySetOrderIsoSubtypeNeBot`.
3. **Tarski's representation theorem, Part II & bidirectional equivalence (`BooleanCompletion`)**:
   Defines the dedicated completion carrier `PaperLib.Mereology.BooleanCompletion M` adjoining a
   fresh bottom element `⊥` to `M`, proves its order isomorphism with `WithBot M`
   (`PaperLib.Mereology.BooleanCompletion.orderIsoWithBot`), constructs explicit diamond-free
   `CompleteLattice`, `BooleanAlgebra`, `CompleteBooleanAlgebra`, and `Nontrivial` instances on
   `PaperLib.Mereology.BooleanCompletion M` for any nonempty classical mereological order `M`, and
   proves both canonical round-trip order isomorphisms
   `PaperLib.Mereology.BooleanCompletion.nonbotOrderIso`
   (`M ≃o {u : BooleanCompletion M // u ≠ ⊥}`) and
   `PaperLib.Mereology.BooleanCompletion.subtypeNeBotOrderIso`
   (`BooleanCompletion {x : B // x ≠ ⊥} ≃o B`), together with concrete power-set realization
   `PaperLib.Mereology.BooleanCompletion.nonemptySetOrderIso`.

## Main declarations

- `PaperLib.Mereology.Overlaps.mono_left`, `PaperLib.Mereology.Overlaps.mono_right`,
  `PaperLib.Mereology.DisjointRel.mono_left`, `PaperLib.Mereology.DisjointRel.mono_right`,
  `PaperLib.Mereology.overlaps_iff_exists_isSum_inter_nonempty`,
  `PaperLib.Mereology.IsSum.union`: relational persistence and sum-absorption calculus.
- `PaperLib.Mereology.StrongSupplementation.mem_of_isSum_of_forall_mem`,
  `PaperLib.Mereology.IsSum.le_of_upperBound`, `PaperLib.Mereology.IsSum.isLUB`,
  `PaperLib.Mereology.theSum_isLUB`, `PaperLib.Mereology.isSum_ofLE_iff_isLUB`:
  least-upper-bound properties of mereological sums.
- `PaperLib.Mereology.isAntisymm_of_hasUniqueSums`,
  `PaperLib.Mereology.isMereologicalOrder_iff_hasUniqueSums`: antisymmetry from sum uniqueness and
  Pietruszczak's sum-uniqueness criterion on partial orders.
- `PaperLib.Mereology.topElem`, `PaperLib.Mereology.le_topElem`,
  `PaperLib.Mereology.not_exists_isBot_of_nontrivial`, `PaperLib.OrderIso.isMereologicalOrder`,
  `PaperLib.OrderIso.isMereologicalOrder_iff`: greatest element, bottom-freeness, and
  order-isomorphism invariance.
- `PaperLib.Mereology.nonempty_subtypeNeBot_iff_nontrivial`,
  `PaperLib.Mereology.instNonemptySubtypeNeBot`, `PaperLib.Mereology.overlaps_subtypeNeBot_iff`,
  `PaperLib.Mereology.disjointRel_subtypeNeBot_iff`,
  `PaperLib.Mereology.isSum_subtypeNeBot_iff`,
  `PaperLib.Mereology.instIsMereologicalOrderSubtypeNeBot`,
  `PaperLib.Mereology.nonemptySetOrderIsoSubtypeNeBot`,
  `PaperLib.Mereology.overlaps_nonemptySet_iff`,
  `PaperLib.Mereology.disjointRel_nonemptySet_iff`,
  `PaperLib.Mereology.isSum_nonemptySet_iff`: Tarski's representation on `{x : B // x ≠ ⊥}` and
  `{s : Set α // s.Nonempty}`.
- `PaperLib.Mereology.BooleanCompletion`,
  `PaperLib.Mereology.BooleanCompletion.orderIsoWithBot`,
  `PaperLib.Mereology.BooleanCompletion.instCompleteLattice`,
  `PaperLib.Mereology.BooleanCompletion.instBooleanAlgebra`,
  `PaperLib.Mereology.BooleanCompletion.instCompleteBooleanAlgebra`,
  `PaperLib.Mereology.BooleanCompletion.instNontrivial`,
  `PaperLib.Mereology.BooleanCompletion.nonbotOrderIso`,
  `PaperLib.Mereology.BooleanCompletion.subtypeNeBotOrderIso`,
  `PaperLib.Mereology.BooleanCompletion.mapOrderIso`,
  `PaperLib.Mereology.BooleanCompletion.nonemptySetOrderIso`: Tarski's complete Boolean completion
  and bidirectional equivalence.
-/

public section

universe u v

open scoped _root_.SetRel

/-! ### Relational persistence, sum absorption, and antisymmetry from sum uniqueness -/

namespace PaperLib.Mereology

section RelationalCalculus

variable {M : Type u} {R : _root_.SetRel M M}

/-- Upward persistence of mereological overlap in the left argument under a transitive relation
`R`. -/
theorem Overlaps.mono_left [R.IsTrans] {x x' y : M} (h : Overlaps R x y) (hx : x ~[R] x') :
    Overlaps R x' y :=
  let ⟨z, hzx, hzy⟩ := overlaps_iff.mp h
  overlaps_iff.mpr ⟨z, R.trans hzx hx, hzy⟩

/-- Upward persistence of mereological overlap in the right argument under a transitive relation
`R`. -/
theorem Overlaps.mono_right [R.IsTrans] {x y y' : M} (h : Overlaps R x y) (hy : y ~[R] y') :
    Overlaps R x y' :=
  let ⟨z, hzx, hzy⟩ := overlaps_iff.mp h
  overlaps_iff.mpr ⟨z, hzx, R.trans hzy hy⟩

/-- Downward heredity of mereological disjointness in the left argument under a transitive relation
`R`. -/
theorem DisjointRel.mono_left [R.IsTrans] {x x' y : M} (h : DisjointRel R x' y) (hx : x ~[R] x') :
    DisjointRel R x y :=
  disjointRel_iff_not_overlaps.mpr fun hov ↦
    disjointRel_iff_not_overlaps.mp h (hov.mono_left hx)

/-- Downward heredity of mereological disjointness in the right argument under a transitive
relation `R`. -/
theorem DisjointRel.mono_right [R.IsTrans] {x y y' : M} (h : DisjointRel R x y') (hy : y ~[R] y') :
    DisjointRel R x y :=
  disjointRel_iff_not_overlaps.mpr fun hov ↦
    disjointRel_iff_not_overlaps.mp h (hov.mono_right hy)

/-- Characterization of mereological overlap via sums under a reflexive relation `R`: two elements
overlap if and only if they are `R`-sums of subsets with nonempty intersection. -/
theorem overlaps_iff_exists_isSum_inter_nonempty [R.IsRefl] {x y : M} :
    Overlaps R x y ↔ ∃ X Y : Set M, IsSum R x X ∧ IsSum R y Y ∧ (X ∩ Y).Nonempty :=
  ⟨fun h ↦ let ⟨z, hzx, hzy⟩ := overlaps_iff.mp h
    ⟨R.ball x, R.ball y, isSum_ball x, isSum_ball y, z, hzx, hzy⟩,
    fun ⟨_, _, hX, hY, z, hzX, hzY⟩ ↦
      overlaps_iff.mpr ⟨z, hX.mem_of_mem hzX, hY.mem_of_mem hzY⟩⟩

/-- Union absorption for mereological sums under a transitive relation `R`: if `x` sums `X`, `y`
sums `Y`, and `x ∈ Y`, then `y` sums `X ∪ Y`. -/
theorem IsSum.union [R.IsTrans] {x y : M} {X Y : Set M}
    (hx : IsSum R x X) (hy : IsSum R y Y) (hxy : x ∈ Y) :
    IsSum R y (X ∪ Y) := by
  rw [isSum_iff]
  refine ⟨fun w hw ↦ ?_, fun a hay ↦ ?_⟩
  · rcases hw with hwX | hwY
    · exact R.trans (hx.mem_of_mem hwX) (hy.mem_of_mem hxy)
    · exact hy.mem_of_mem hwY
  · obtain ⟨v, hvY, hav⟩ := hy.exists_overlaps hay
    exact ⟨v, Or.inr hvY, hav⟩

/-- Relational least-upper-bound property of mereological sums: under transitivity and strong
supplementation, any `R`-sum `x` of `X` is an `R`-part of every common `R`-upper bound `u` of
`X`. -/
theorem StrongSupplementation.mem_of_isSum_of_forall_mem [R.IsTrans]
    (hss : StrongSupplementation R) {x u : M} {X : Set M}
    (hx : IsSum R x X) (hu : ∀ y ∈ X, y ~[R] u) : x ~[R] u :=
  hss.le_of_forall_overlaps fun _ hax ↦
    let ⟨y, hyX, hay⟩ := hx.exists_overlaps hax
    hay.mono_right (hu y hyX)

/-- Every reflexive binary relation `R` with unique mereological sums is antisymmetric. -/
theorem isAntisymm_of_hasUniqueSums [R.IsRefl] (huniq : HasUniqueSums R) :
    PaperLib.SetRel.IsAntisymm R where
  antisymm x y hxy hyx :=
    hasUniqueSums_iff.mp huniq (isSum_insert_self hyx) (Set.pair_comm y x ▸ isSum_insert_self hxy)

end RelationalCalculus

/-! ### Poset sum-uniqueness criterion, suprema, greatest element, and bottom-freeness -/

section PosetCriterion

variable {M : Type u} [PartialOrder M]

/-- Pietruszczak's sum-uniqueness criterion for partial orders with unrestricted sums: a partial
order `M` satisfying `HasUnrestrictedSums (PaperLib.SetRel.ofLE M)` is a classical mereological
order if and only if its mereological sums are unique. -/
theorem isMereologicalOrder_iff_hasUniqueSums
    (hsum : HasUnrestrictedSums (PaperLib.SetRel.ofLE M)) :
    IsMereologicalOrder M ↔ HasUniqueSums (PaperLib.SetRel.ofLE M) :=
  ⟨fun _ ↦ PaperLib.SetRel.IsMereological.hasUniqueSums, IsMereologicalOrder.of_hasUniqueSums hsum⟩

end PosetCriterion

section MereologicalOrderBasic

variable {M : Type u} [PartialOrder M] [IsMereologicalOrder M]

/-- In a classical mereological order, any mereological sum `x` of `X` is below every upper bound
`u` of `X`. -/
theorem IsSum.le_of_upperBound {x u : M} {X : Set M}
    (hx : IsSum (PaperLib.SetRel.ofLE M) x X) (hu : ∀ y ∈ X, y ≤ u) : x ≤ u :=
  IsMereologicalOrder.strong_supplementation.mem_of_isSum_of_forall_mem hx hu

/-- In a classical mereological order, every mereological sum `x` of `X` is the least upper bound
of `X`. -/
theorem IsSum.isLUB {x : M} {X : Set M} (hx : IsSum (PaperLib.SetRel.ofLE M) x X) : IsLUB X x :=
  ⟨fun _ hy ↦ hx.mem_of_mem hy, fun _ hu ↦ hx.le_of_upperBound hu⟩

/-- For any nonempty subset `X` of a classical mereological order, `theSum X hX` is the least upper
bound of `X`. -/
theorem theSum_isLUB (X : Set M) (hX : X.Nonempty) : IsLUB X (theSum X hX) :=
  (theSum_isSum X hX).isLUB

/-- In a classical mereological order, `x` is a mereological sum of `X` if and only if `X` is
nonempty and `x` is a least upper bound of `X`. -/
theorem isSum_ofLE_iff_isLUB {x : M} {X : Set M} :
    IsSum (PaperLib.SetRel.ofLE M) x X ↔ X.Nonempty ∧ IsLUB X x :=
  ⟨fun hx ↦ ⟨hx.nonempty, hx.isLUB⟩,
    fun ⟨hX, hlub⟩ ↦ hlub.unique (theSum_isLUB X hX) ▸ theSum_isSum X hX⟩

end MereologicalOrderBasic

section TopAndBottomFree

/-- The greatest element (universal individual) `theSum Set.univ Set.univ_nonempty` of a nonempty
classical mereological order `M`. -/
noncomputable def topElem {M : Type u} [PartialOrder M] [Nonempty M] [IsMereologicalOrder M] : M :=
  theSum (Set.univ : Set M) Set.univ_nonempty

/-- Explicit characterization of `PaperLib.Mereology.topElem` as the mereological sum of
`Set.univ`. -/
theorem topElem_def (M : Type u) [PartialOrder M] [Nonempty M] [IsMereologicalOrder M] :
    (topElem : M) = theSum (Set.univ : Set M) Set.univ_nonempty := by
  rfl

/-- Every element of a nonempty classical mereological order is bounded above by
`PaperLib.Mereology.topElem`. -/
@[simp] theorem le_topElem {M : Type u} [PartialOrder M] [Nonempty M] [IsMereologicalOrder M]
    (x : M) : x ≤ topElem :=
  (theSum_isSum (Set.univ : Set M) Set.univ_nonempty).mem_of_mem (Set.mem_univ x)

/-- In a nonempty classical mereological order, `PaperLib.Mereology.topElem` satisfies `IsTop`. -/
theorem isTop_topElem {M : Type u} [PartialOrder M] [Nonempty M] [IsMereologicalOrder M] :
    IsTop (topElem : M) := le_topElem

/-- No nontrivial classical mereological order possesses a least element. -/
theorem not_exists_isBot_of_nontrivial {M : Type u}
    [PartialOrder M] [Nontrivial M] [IsMereologicalOrder M] : ¬ ∃ b : M, IsBot b := by
  rintro ⟨b, hb⟩
  obtain ⟨x, hxb⟩ := exists_ne b
  have hnxb : ¬ x ≤ b := fun hle ↦ hxb (le_antisymm hle (hb x))
  obtain ⟨z, _, hdisj⟩ :=
    PaperLib.SetRel.IsMereological.exists_disjointRel (R := PaperLib.SetRel.ofLE M) hnxb
  exact disjointRel_iff_not_overlaps.mp hdisj (overlaps_ofLE_iff.mpr ⟨b, hb z, le_rfl⟩)

end TopAndBottomFree

end PaperLib.Mereology

/-! ### Order-isomorphism invariance of mereological structure -/

namespace PaperLib.OrderIso

section LE

variable {M : Type u} {N : Type v} [LE M] [LE N] (e : M ≃o N)

/-- An order isomorphism preserves and reflects mereological overlap. -/
theorem overlaps_iff {x y : M} :
    PaperLib.Mereology.Overlaps (PaperLib.SetRel.ofLE N) (e x) (e y) ↔
      PaperLib.Mereology.Overlaps (PaperLib.SetRel.ofLE M) x y :=
  ⟨fun h ↦ let ⟨z, hzx, hzy⟩ := PaperLib.Mereology.overlaps_ofLE_iff.mp h
    PaperLib.Mereology.overlaps_ofLE_iff.mpr
      ⟨e.symm z, (e.symm_apply_le).mpr hzx, (e.symm_apply_le).mpr hzy⟩,
    fun h ↦ let ⟨z, hzx, hzy⟩ := PaperLib.Mereology.overlaps_ofLE_iff.mp h
      PaperLib.Mereology.overlaps_ofLE_iff.mpr
        ⟨e z, e.map_rel_iff.mpr hzx, e.map_rel_iff.mpr hzy⟩⟩

/-- An order isomorphism preserves and reflects mereological disjointness. -/
@[simp] theorem disjointRel_iff {x y : M} :
    PaperLib.Mereology.DisjointRel (PaperLib.SetRel.ofLE N) (e x) (e y) ↔
      PaperLib.Mereology.DisjointRel (PaperLib.SetRel.ofLE M) x y := by
  rw [PaperLib.Mereology.disjointRel_iff_not_overlaps,
    PaperLib.Mereology.disjointRel_iff_not_overlaps, overlaps_iff e]

/-- An order isomorphism preserves and reflects mereological sums along set images. -/
@[simp] theorem isSum_image_iff {x : M} {X : Set M} :
    PaperLib.Mereology.IsSum (PaperLib.SetRel.ofLE N) (e x) (e '' X) ↔
      PaperLib.Mereology.IsSum (PaperLib.SetRel.ofLE M) x X := by
  rw [PaperLib.Mereology.isSum_iff, PaperLib.Mereology.isSum_iff]
  constructor
  · rintro ⟨hub, hov⟩
    refine ⟨fun y hy ↦ e.map_rel_iff.mp (hub (e y) ⟨y, hy, rfl⟩), fun a hax ↦ ?_⟩
    obtain ⟨_, ⟨y, hyX, rfl⟩, hay⟩ := hov (e a) (e.map_rel_iff.mpr hax)
    exact ⟨y, hyX, (overlaps_iff e).mp hay⟩
  · rintro ⟨hub, hov⟩
    refine ⟨?_, fun b hbx ↦ ?_⟩
    · rintro _ ⟨y, hyX, rfl⟩
      exact e.map_rel_iff.mpr (hub y hyX)
    · obtain ⟨y, hyX, hay⟩ := hov (e.symm b) ((e.symm_apply_le).mpr hbx)
      refine ⟨e y, ⟨y, hyX, rfl⟩, ?_⟩
      have heq : e (e.symm b) = b := e.apply_symm_apply b
      exact heq ▸ (overlaps_iff e).mpr hay

end LE

section PartialOrder

variable {M : Type u} {N : Type v} [PartialOrder M] [PartialOrder N]

/-- Transport `PaperLib.Mereology.IsMereologicalOrder` forward along an order isomorphism
`e : M ≃o N`. -/
theorem isMereologicalOrder (e : M ≃o N) [PaperLib.Mereology.IsMereologicalOrder M] :
    PaperLib.Mereology.IsMereologicalOrder N where
  strong_supplementation := by
    intro x y hnxy
    have hnsymm : ¬ e.symm x ~[PaperLib.SetRel.ofLE M] e.symm y := fun h ↦ by
      have hle : e (e.symm x) ≤ e (e.symm y) := e.map_rel_iff.mpr (PaperLib.SetRel.mem_ofLE.mp h)
      rw [e.apply_symm_apply, e.apply_symm_apply] at hle
      exact hnxy (PaperLib.SetRel.mem_ofLE.mpr hle)
    obtain ⟨z, hzx, hdisj⟩ :=
      PaperLib.SetRel.IsMereological.exists_disjointRel (R := PaperLib.SetRel.ofLE M) hnsymm
    refine ⟨e z,
      PaperLib.SetRel.mem_ofLE.mpr ((e.le_symm_apply).mp (PaperLib.SetRel.mem_ofLE.mp hzx)), ?_⟩
    have hy : e (e.symm y) = y := e.apply_symm_apply y
    exact hy ▸ (disjointRel_iff e).mpr hdisj
  unrestricted_sums := by
    rw [PaperLib.Mereology.hasUnrestrictedSums_iff_isSum]
    intro Y hY
    obtain ⟨x, hx⟩ :=
      PaperLib.SetRel.IsMereological.exists_isSum (R := PaperLib.SetRel.ofLE M) (hY.image e.symm)
    refine ⟨e x, ?_⟩
    have himg : e '' (e.symm '' Y) = Y := by
      ext b
      exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact (e.apply_symm_apply y).symm ▸ hy,
        fun hb ↦ ⟨e.symm b, ⟨b, hb, rfl⟩, e.apply_symm_apply b⟩⟩
    exact himg ▸ (isSum_image_iff e).mpr hx

/-- Two order-isomorphic partial orders are classical mereological orders simultaneously. -/
theorem isMereologicalOrder_iff (e : M ≃o N) :
    PaperLib.Mereology.IsMereologicalOrder M ↔ PaperLib.Mereology.IsMereologicalOrder N :=
  ⟨fun _ ↦ isMereologicalOrder e, fun _ ↦ isMereologicalOrder e.symm⟩

end PartialOrder

end PaperLib.OrderIso

/-! ### Tarski Part I: non-bottom elements of a complete Boolean algebra -/

namespace PaperLib.Mereology

section SubtypeNeBotBasic

/-- The subtype `{x : B // x ≠ ⊥}` of non-bottom elements is nonempty if and only if `B` is
nontrivial. -/
theorem nonempty_subtypeNeBot_iff_nontrivial {B : Type u} [Bot B] :
    Nonempty {x : B // x ≠ ⊥} ↔ Nontrivial B :=
  ⟨fun ⟨⟨x, hx⟩⟩ ↦ ⟨⟨x, ⊥, hx⟩⟩, fun _ ↦ let ⟨x, hx⟩ := exists_ne (⊥ : B); ⟨⟨x, hx⟩⟩⟩

/-- For any nontrivial type `B` with `⊥`, the non-bottom subtype `{x : B // x ≠ ⊥}` is nonempty. -/
scoped instance instNonemptySubtypeNeBot {B : Type u} [Bot B] [Nontrivial B] :
    Nonempty {x : B // x ≠ ⊥} :=
  nonempty_subtypeNeBot_iff_nontrivial.mpr ‹_›

/-- Two non-bottom elements of a meet-semilattice with `⊥` overlap if and only if their meet is
non-bottom. -/
@[grind =] theorem overlaps_subtypeNeBot_iff {B : Type u} [SemilatticeInf B] [OrderBot B]
    {x y : {u : B // u ≠ ⊥}} :
    Overlaps (PaperLib.SetRel.ofLE {u : B // u ≠ ⊥}) x y ↔ x.1 ⊓ y.1 ≠ ⊥ :=
  ⟨fun h hbot ↦ let ⟨z, hzx, hzy⟩ := overlaps_ofLE_iff.mp h
    z.2 (le_bot_iff.mp ((le_inf hzx hzy).trans hbot.le)),
    fun hne ↦ overlaps_ofLE_iff.mpr ⟨⟨x.1 ⊓ y.1, hne⟩, inf_le_left, inf_le_right⟩⟩

/-- Two non-bottom elements of a meet-semilattice with `⊥` are mereologically disjoint if and only
if they are lattice-disjoint in `B`. -/
@[simp, grind =] theorem disjointRel_subtypeNeBot_iff {B : Type u} [SemilatticeInf B] [OrderBot B]
    {x y : {u : B // u ≠ ⊥}} :
    DisjointRel (PaperLib.SetRel.ofLE {u : B // u ≠ ⊥}) x y ↔ Disjoint x.1 y.1 := by
  rw [disjointRel_iff_not_overlaps, overlaps_subtypeNeBot_iff, Classical.not_not, disjoint_iff]

end SubtypeNeBotBasic

section SubtypeNeBotCompleteBooleanAlgebra

variable {B : Type u} [CompleteBooleanAlgebra B]

/-- Characterization of mereological sums in `{x : B // x ≠ ⊥}` for a complete Boolean algebra `B`:
`x` sums `X` if and only if `X` is nonempty and `x.1 = sSup (Subtype.val '' X)`. -/
theorem isSum_subtypeNeBot_iff {x : {u : B // u ≠ ⊥}} {X : Set {u : B // u ≠ ⊥}} :
    IsSum (PaperLib.SetRel.ofLE {u : B // u ≠ ⊥}) x X ↔
      X.Nonempty ∧ x.1 = sSup (Subtype.val '' X) := by
  constructor
  · intro hx
    refine ⟨hx.nonempty, le_antisymm ?_ (sSup_le ?_)⟩
    · by_contra hnot
      let a : {u : B // u ≠ ⊥} := ⟨x.1 \ sSup (Subtype.val '' X), sdiff_eq_bot_iff.not.mpr hnot⟩
      have hax : a ≤ x := sdiff_le
      obtain ⟨y, hyX, hay⟩ := hx.exists_overlaps hax
      have hdisj : Disjoint a.1 y.1 :=
        disjoint_sdiff_self_left.mono_right (le_sSup (Set.mem_image_of_mem Subtype.val hyX))
      exact (overlaps_subtypeNeBot_iff.mp hay) hdisj.eq_bot
    · rintro _ ⟨y, hyX, rfl⟩
      exact hx.mem_of_mem hyX
  · rintro ⟨_, hxeq⟩
    rw [isSum_iff]
    refine ⟨fun y hyX ↦ PaperLib.SetRel.mem_ofLE.mpr
        (Subtype.mk_le_mk.mpr (hxeq ▸ le_sSup (Set.mem_image_of_mem Subtype.val hyX))),
      fun a hax ↦ ?_⟩
    by_contra hno
    have hall : ∀ y ∈ X, a.1 ⊓ y.1 = ⊥ := fun y hyX ↦
      Classical.byContradiction fun hne ↦ hno ⟨y, hyX, overlaps_subtypeNeBot_iff.mpr hne⟩
    have hbot : a.1 = ⊥ := by
      calc
        a.1 = a.1 ⊓ x.1 := (inf_eq_left.mpr hax).symm
        _ = a.1 ⊓ sSup (Subtype.val '' X) := by rw [hxeq]
        _ = ⨆ b ∈ Subtype.val '' X, a.1 ⊓ b := inf_sSup_eq
        _ = ⊥ := by
          refine iSup_eq_bot.mpr fun _ ↦ iSup_eq_bot.mpr ?_
          rintro ⟨y, hyX, rfl⟩
          exact hall y hyX
    exact a.2 hbot

/-- Tarski's representation theorem (Part I): for any complete Boolean algebra `B`, the partial
order `{x : B // x ≠ ⊥}` of non-bottom elements is a classical mereological order. -/
instance instIsMereologicalOrderSubtypeNeBot : IsMereologicalOrder {x : B // x ≠ ⊥} where
  strong_supplementation := fun x y hnxy ↦
    ⟨⟨x.1 \ y.1, sdiff_eq_bot_iff.not.mpr hnxy⟩, sdiff_le,
      disjointRel_subtypeNeBot_iff.mpr disjoint_sdiff_self_left⟩
  unrestricted_sums := by
    rw [hasUnrestrictedSums_iff_isSum]
    intro X hX
    have ⟨y₀, hy₀⟩ := hX
    have hs : sSup (Subtype.val '' X) ≠ ⊥ := fun h ↦
      y₀.2 (le_bot_iff.mp ((le_sSup (Set.mem_image_of_mem Subtype.val hy₀)).trans h.le))
    exact ⟨⟨sSup (Subtype.val '' X), hs⟩, isSum_subtypeNeBot_iff.mpr ⟨hX, rfl⟩⟩

end SubtypeNeBotCompleteBooleanAlgebra

section NonemptySetBridge

/-- The collection `{s : Set α // s.Nonempty}` of nonempty subsets of `α` is nonempty if and only
if `α` is nonempty. -/
theorem nonempty_nonemptySet_iff {α : Type u} :
    Nonempty {s : Set α // s.Nonempty} ↔ Nonempty α :=
  ⟨fun ⟨⟨_, a, _⟩⟩ ↦ ⟨a⟩, fun ⟨a⟩ ↦ ⟨⟨{a}, a, rfl⟩⟩⟩

/-- Canonical order isomorphism identifying `{s : Set α // s.Nonempty}` with the non-bottom subtype
`{s : Set α // s ≠ ⊥}` of the power-set complete Boolean algebra `Set α`. -/
def nonemptySetOrderIsoSubtypeNeBot (α : Type u) :
    {s : Set α // s.Nonempty} ≃o {s : Set α // s ≠ ⊥} where
  toFun s := ⟨s.1, s.2.ne_empty⟩
  invFun s := ⟨s.1, Set.nonempty_iff_ne_empty.mpr s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Explicit function characterization of `PaperLib.Mereology.nonemptySetOrderIsoSubtypeNeBot`. -/
theorem nonemptySetOrderIsoSubtypeNeBot_def (α : Type u) :
    (nonemptySetOrderIsoSubtypeNeBot α : {s : Set α // s.Nonempty} → {s : Set α // s ≠ ⊥}) =
      fun s ↦ ⟨s.1, s.2.ne_empty⟩ := by
  rfl

@[simp, grind =] theorem nonemptySetOrderIsoSubtypeNeBot_apply (α : Type u)
    (s : {s : Set α // s.Nonempty}) :
    nonemptySetOrderIsoSubtypeNeBot α s = ⟨s.1, s.2.ne_empty⟩ := by
  rfl

@[simp, grind =] theorem nonemptySetOrderIsoSubtypeNeBot_symm_apply (α : Type u)
    (s : {s : Set α // s ≠ ⊥}) :
    (nonemptySetOrderIsoSubtypeNeBot α).symm s =
      ⟨s.1, Set.nonempty_iff_ne_empty.mpr s.2⟩ := by
  rfl

/-- Two nonempty subsets of `α` overlap mereologically if and only if their intersection is
nonempty. -/
@[grind =] theorem overlaps_nonemptySet_iff {α : Type u}
    {s t : {s : Set α // s.Nonempty}} :
    Overlaps (PaperLib.SetRel.ofLE {s : Set α // s.Nonempty}) s t ↔ (s.1 ∩ t.1).Nonempty := by
  rw [← PaperLib.OrderIso.overlaps_iff (nonemptySetOrderIsoSubtypeNeBot α),
    overlaps_subtypeNeBot_iff, nonemptySetOrderIsoSubtypeNeBot_apply,
    nonemptySetOrderIsoSubtypeNeBot_apply, Set.nonempty_iff_ne_empty]
  rfl

/-- Two nonempty subsets of `α` are mereologically disjoint if and only if their intersection is
empty. -/
@[simp, grind =] theorem disjointRel_nonemptySet_iff {α : Type u}
    {s t : {s : Set α // s.Nonempty}} :
    DisjointRel (PaperLib.SetRel.ofLE {s : Set α // s.Nonempty}) s t ↔ s.1 ∩ t.1 = ∅ := by
  rw [disjointRel_iff_not_overlaps, overlaps_nonemptySet_iff, Set.not_nonempty_iff_eq_empty]

/-- In `{s : Set α // s.Nonempty}`, `s` is a mereological sum of `X` if and only if `X` is nonempty
and `s.1 = ⋃ t ∈ X, t.1`. -/
theorem isSum_nonemptySet_iff {α : Type u}
    {s : {s : Set α // s.Nonempty}} {X : Set {s : Set α // s.Nonempty}} :
    IsSum (PaperLib.SetRel.ofLE {s : Set α // s.Nonempty}) s X ↔
      X.Nonempty ∧ s.1 = ⋃ t ∈ X, t.1 := by
  rw [← PaperLib.OrderIso.isSum_image_iff (nonemptySetOrderIsoSubtypeNeBot α),
    isSum_subtypeNeBot_iff, Set.image_nonempty, nonemptySetOrderIsoSubtypeNeBot_apply]
  refine and_congr_right fun _ ↦ eq_iff_eq_cancel_left.mpr ?_
  ext a
  simp only [Set.sSup_eq_sUnion, Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and,
    nonemptySetOrderIsoSubtypeNeBot_apply, Set.mem_iUnion, exists_prop]

end NonemptySetBridge

/-! ### Tarski Part II: the complete Boolean completion `M_\bot` -/

/-- The Boolean completion carrier `M_\bot = M \sqcup \{\bot\}` obtained by adjoining a fresh least
element `bot` (`⊥`) to a type `M` of mereological individuals. -/
inductive BooleanCompletion (M : Type u) : Type u
  | /-- The adjoined least element `⊥`. -/
    bot : BooleanCompletion M
  | /-- Canonical inclusion of an individual `x : M` into `BooleanCompletion M`. -/
    of (x : M) : BooleanCompletion M

namespace BooleanCompletion

section CarrierBasic

variable {M : Type u}

/-- Canonical `Bot` instance on `BooleanCompletion M` given by `BooleanCompletion.bot`. -/
instance instBot : Bot (BooleanCompletion M) where bot := .bot

/-- `BooleanCompletion M` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (BooleanCompletion M) := ⟨⊥⟩

@[grind =] theorem bot_eq_bot : (BooleanCompletion.bot : BooleanCompletion M) = ⊥ := rfl

@[simp] theorem of_ne_bot (x : M) : BooleanCompletion.of x ≠ ⊥ := fun h ↦ nomatch h

@[simp] theorem bot_ne_of (x : M) : (⊥ : BooleanCompletion M) ≠ BooleanCompletion.of x :=
  fun h ↦ nomatch h

@[grind =] theorem of_inj {x y : M} :
    BooleanCompletion.of x = BooleanCompletion.of y ↔ x = y :=
  ⟨BooleanCompletion.of.inj, congrArg BooleanCompletion.of⟩

/-- Injectivity of the canonical inclusion `BooleanCompletion.of : M → BooleanCompletion M`. -/
theorem of_injective (M : Type u) :
    Function.Injective (BooleanCompletion.of : M → BooleanCompletion M) :=
  fun _ _ ↦ BooleanCompletion.of.inj

/-- Every element of `BooleanCompletion M` is either `⊥` or `BooleanCompletion.of x` for some
`x : M`. -/
theorem eq_bot_or_exists_of (u : BooleanCompletion M) : u = ⊥ ∨ ∃ x : M, u = .of x := by
  cases u with | bot => exact Or.inl rfl | of x => exact Or.inr ⟨x, rfl⟩

/-- An element of `BooleanCompletion M` is non-bottom if and only if it lies in the image of
`BooleanCompletion.of`. -/
theorem ne_bot_iff_exists_of {u : BooleanCompletion M} : u ≠ ⊥ ↔ ∃ x : M, u = .of x := by
  cases u with
  | bot => exact ⟨fun h ↦ False.elim (h rfl), fun ⟨_, h⟩ _ ↦ bot_ne_of _ h⟩
  | of x => exact ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ of_ne_bot x⟩

/-- Whenever `M` is nonempty, `BooleanCompletion M` is nontrivial (`of x ≠ ⊥`). -/
instance instNontrivial [Nonempty M] : Nontrivial (BooleanCompletion M) :=
  let ⟨x⟩ := ‹Nonempty M›; ⟨⟨.of x, ⊥, of_ne_bot x⟩⟩

end CarrierBasic

section OrderAndWithBot

/-- Extended order relation on `BooleanCompletion M`: `⊥` is below every element, no `of x` is
below `⊥`, and `of x ≤ of y` holds if and only if `x ≤ y` in `M`. -/
@[expose] protected def le {M : Type u} [LE M] :
    BooleanCompletion M → BooleanCompletion M → Prop
  | .bot, _ => True
  | .of _, .bot => False
  | .of x, .of y => x ≤ y

/-- Extended `LE` instance on `BooleanCompletion M`. -/
instance instLE {M : Type u} [LE M] : LE (BooleanCompletion M) where
  le := BooleanCompletion.le

/-- `⊥` is the least element of `BooleanCompletion M`. -/
instance instOrderBot {M : Type u} [LE M] : OrderBot (BooleanCompletion M) where
  bot := ⊥
  bot_le u := by cases u <;> trivial

@[simp, grind =] theorem of_le_of_iff {M : Type u} [LE M] {x y : M} :
    BooleanCompletion.of x ≤ BooleanCompletion.of y ↔ x ≤ y := Iff.rfl

/-- No element `BooleanCompletion.of x` is below `⊥`. -/
theorem not_of_le_bot {M : Type u} [LE M] (x : M) : ¬ BooleanCompletion.of x ≤ ⊥ := id

/-- Extended `PartialOrder` structure on `BooleanCompletion M` induced by a `PartialOrder` on
`M`. -/
instance instPartialOrder {M : Type u} [PartialOrder M] :
    PartialOrder (BooleanCompletion M) where
  le := (· ≤ ·)
  le_refl u := by cases u with | bot => trivial | of x => exact le_refl x
  le_trans u v w huv hvw := by
    cases u with
    | bot => trivial
    | of x =>
      cases v with
      | bot => exact False.elim huv
      | of y =>
        cases w with
        | bot => exact False.elim hvw
        | of z => exact le_trans huv hvw
  le_antisymm u v huv hvu := by
    cases u with
    | bot => cases v with | bot => rfl | of _ => exact False.elim hvu
    | of x =>
      cases v with
      | bot => exact False.elim huv
      | of y => exact congrArg BooleanCompletion.of (le_antisymm huv hvu)

/-- If no `BooleanCompletion.of a` lies below `w`, then `w ≤ ⊥`. -/
theorem le_bot_of_forall_not_of_le {M : Type u} [PartialOrder M] {w : BooleanCompletion M}
    (h : ∀ a : M, ¬ BooleanCompletion.of a ≤ w) : w ≤ ⊥ := by
  cases w with | bot => exact le_rfl | of a => exact False.elim (h a (le_refl _))

/-- Canonical order isomorphism between `BooleanCompletion M` and `WithBot M`. -/
def orderIsoWithBot (M : Type u) [LE M] : BooleanCompletion M ≃o WithBot M where
  toFun | .bot => ⊥ | .of x => (x : WithBot M)
  invFun | none => ⊥ | some x => .of x
  left_inv u := by cases u <;> rfl
  right_inv u := by cases u <;> rfl
  map_rel_iff' {u v} := by
    cases u with
    | bot => exact ⟨fun _ ↦ trivial, fun _ ↦ bot_le⟩
    | of x =>
      cases v with
      | bot => exact ⟨fun h ↦ WithBot.not_coe_le_bot x h, False.elim⟩
      | of y => exact WithBot.coe_le_coe

theorem orderIsoWithBot_def (M : Type u) [LE M] :
    (orderIsoWithBot M : BooleanCompletion M → WithBot M) =
      fun u ↦ match u with | .bot => ⊥ | .of x => (x : WithBot M) := by
  rfl

@[simp, grind =] theorem orderIsoWithBot_bot (M : Type u) [LE M] :
    orderIsoWithBot M ⊥ = ⊥ := by
  rfl

@[simp, grind =] theorem orderIsoWithBot_of (M : Type u) [LE M] (x : M) :
    orderIsoWithBot M (.of x) = (x : WithBot M) := by
  rfl

@[simp, grind =] theorem orderIsoWithBot_symm_bot (M : Type u) [LE M] :
    (orderIsoWithBot M).symm ⊥ = ⊥ := by
  rfl

@[simp, grind =] theorem orderIsoWithBot_symm_coe (M : Type u) [LE M] (x : M) :
    (orderIsoWithBot M).symm (x : WithBot M) = .of x := by
  rfl

/-- Functorial extension of an order isomorphism `e : M ≃o N` to
`BooleanCompletion M ≃o BooleanCompletion N` fixing `⊥`. -/
def mapOrderIso {M : Type u} {N : Type v} [LE M] [LE N] (e : M ≃o N) :
    BooleanCompletion M ≃o BooleanCompletion N where
  toFun | .bot => ⊥ | .of x => .of (e x)
  invFun | .bot => ⊥ | .of y => .of (e.symm y)
  left_inv u := by cases u with | bot => rfl | of x => simp
  right_inv v := by cases v with | bot => rfl | of y => simp
  map_rel_iff' {u v} := by cases u <;> cases v <;> first | exact Iff.rfl | exact e.map_rel_iff

theorem mapOrderIso_def {M : Type u} {N : Type v} [LE M] [LE N] (e : M ≃o N) :
    (mapOrderIso e : BooleanCompletion M → BooleanCompletion N) =
      fun u ↦ match u with | .bot => ⊥ | .of x => .of (e x) := by
  rfl

@[simp, grind =] theorem mapOrderIso_bot {M : Type u} {N : Type v} [LE M] [LE N] (e : M ≃o N) :
    mapOrderIso e ⊥ = ⊥ := by
  rfl

@[simp, grind =] theorem mapOrderIso_of {M : Type u} {N : Type v} [LE M] [LE N]
    (e : M ≃o N) (x : M) : mapOrderIso e (.of x) = .of (e x) := by
  rfl

@[simp, grind =] theorem mapOrderIso_symm {M : Type u} {N : Type v} [LE M] [LE N] (e : M ≃o N) :
    (mapOrderIso e).symm = mapOrderIso e.symm := by
  rfl

/-- Canonical order isomorphism `M ≃o {u : BooleanCompletion M // u ≠ ⊥}` identifying `M` with the
non-bottom elements of its Boolean completion `BooleanCompletion M`. -/
def nonbotOrderIso (M : Type u) [LE M] : M ≃o {u : BooleanCompletion M // u ≠ ⊥} where
  toFun x := ⟨.of x, of_ne_bot x⟩
  invFun | ⟨.of x, _⟩ => x | ⟨.bot, h⟩ => False.elim (h rfl)
  left_inv _ := rfl
  right_inv u := by
    rcases u with ⟨_ | x, h⟩
    · exact False.elim (h rfl)
    · rfl
  map_rel_iff' := Iff.rfl

theorem nonbotOrderIso_def (M : Type u) [LE M] :
    (nonbotOrderIso M : M → {u : BooleanCompletion M // u ≠ ⊥}) =
      fun x ↦ ⟨.of x, of_ne_bot x⟩ := by
  rfl

@[simp, grind =] theorem nonbotOrderIso_apply (M : Type u) [LE M] (x : M) :
    nonbotOrderIso M x = ⟨.of x, of_ne_bot x⟩ := by
  rfl

@[simp, grind =] theorem nonbotOrderIso_symm_apply (M : Type u) [LE M] (x : M)
    (hx : BooleanCompletion.of x ≠ ⊥) : (nonbotOrderIso M).symm ⟨.of x, hx⟩ = x := by
  rfl

@[simp, grind =] theorem of_nonbotOrderIso_symm (M : Type u) [LE M]
    (u : {u : BooleanCompletion M // u ≠ ⊥}) :
    BooleanCompletion.of ((nonbotOrderIso M).symm u) = u.1 := by
  rcases u with ⟨_ | x, h⟩
  · exact False.elim (h rfl)
  · rfl

end OrderAndWithBot

/-! ### Complete lattice and complete Boolean algebra structure on `BooleanCompletion M` -/

section LatticePrimitives

/-- Set of strictly positive lower bounds `L(S) = {z : M | ∀ s ∈ S, of z ≤ s}` in `M` of a subset
`S : Set (BooleanCompletion M)`. -/
def lowerBoundsInMereo {M : Type u} [LE M] (S : Set (BooleanCompletion M)) : Set M :=
  {z : M | ∀ s ∈ S, BooleanCompletion.of z ≤ s}

theorem lowerBoundsInMereo_def {M : Type u} [LE M] (S : Set (BooleanCompletion M)) :
    lowerBoundsInMereo S = {z : M | ∀ s ∈ S, BooleanCompletion.of z ≤ s} := by
  rfl

@[simp, grind =] theorem mem_lowerBoundsInMereo {M : Type u} [LE M]
    {S : Set (BooleanCompletion M)} {z : M} :
    z ∈ lowerBoundsInMereo S ↔ ∀ s ∈ S, BooleanCompletion.of z ≤ s := Iff.rfl

/-- Set `D(x) = {z : M | DisjointRel (PaperLib.SetRel.ofLE M) z x}` of elements mereologically
disjoint from `x : M`. -/
def disjointSet {M : Type u} [LE M] (x : M) : Set M :=
  {z : M | DisjointRel (PaperLib.SetRel.ofLE M) z x}

theorem disjointSet_def {M : Type u} [LE M] (x : M) :
    disjointSet x = {z : M | DisjointRel (PaperLib.SetRel.ofLE M) z x} := by
  rfl

@[simp, grind =] theorem mem_disjointSet {M : Type u} [LE M] {x z : M} :
    z ∈ disjointSet x ↔ DisjointRel (PaperLib.SetRel.ofLE M) z x := Iff.rfl

section SumOrBot

variable {M : Type u} [PartialOrder M] [IsMereologicalOrder M]

/-- Lift a subset `X : Set M` to `BooleanCompletion M` as `of (theSum X hX)` when `X` is nonempty
and `⊥` when `X` is empty. -/
noncomputable def sumOrBot (X : Set M) : BooleanCompletion M :=
  @dite _ X.Nonempty (Classical.propDecidable X.Nonempty) (fun hX ↦ .of (theSum X hX)) (fun _ ↦ ⊥)

theorem sumOrBot_def (X : Set M) :
    sumOrBot X = @dite _ X.Nonempty (Classical.propDecidable X.Nonempty)
      (fun hX ↦ .of (theSum X hX)) (fun _ ↦ ⊥) := by
  rfl

/-- On a nonempty subset `X : Set M`, `sumOrBot X` evaluates to `of (theSum X hX)`. -/
theorem sumOrBot_of_nonempty {X : Set M} (hX : X.Nonempty) : sumOrBot X = .of (theSum X hX) :=
  dite_eq_left_of_eq_true (eq_true hX)

/-- When `X : Set M` is not nonempty, `sumOrBot X` evaluates to `⊥`. -/
theorem sumOrBot_of_not_nonempty {X : Set M} (hX : ¬ X.Nonempty) : sumOrBot X = ⊥ :=
  dite_eq_right_of_eq_false (eq_false hX)

@[simp, grind =] theorem sumOrBot_empty : sumOrBot (∅ : Set M) = ⊥ :=
  sumOrBot_of_not_nonempty Set.not_nonempty_empty

@[simp, grind =] theorem sumOrBot_eq_bot_iff {X : Set M} : sumOrBot X = ⊥ ↔ X = ∅ := by
  by_cases hX : X.Nonempty
  · rw [sumOrBot_of_nonempty hX]
    exact ⟨fun h ↦ False.elim (of_ne_bot _ h), fun h ↦ False.elim (hX.ne_empty h)⟩
  · rw [sumOrBot_of_not_nonempty hX, Set.not_nonempty_iff_eq_empty.mp hX]
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Universal upper-bound characterization of `sumOrBot X` in `BooleanCompletion M`:
`sumOrBot X ≤ u` holds if and only if `of x ≤ u` for every `x ∈ X`. -/
theorem sumOrBot_le_iff {X : Set M} {u : BooleanCompletion M} :
    sumOrBot X ≤ u ↔ ∀ x ∈ X, BooleanCompletion.of x ≤ u := by
  by_cases hX : X.Nonempty
  · rw [sumOrBot_of_nonempty hX]
    cases u with
    | bot =>
      obtain ⟨x₀, hx₀⟩ := hX
      exact ⟨fun h ↦ False.elim (not_of_le_bot _ h),
        fun h ↦ False.elim (not_of_le_bot _ (h x₀ hx₀))⟩
    | of y => rw [of_le_of_iff]; exact isLUB_le_iff (theSum_isLUB X hX)
  · rw [sumOrBot_of_not_nonempty hX]
    have hemp : X = ∅ := Set.not_nonempty_iff_eq_empty.mp hX
    subst hemp; simp

/-- Every member of `X` embeds below `sumOrBot X`. -/
theorem of_le_sumOrBot {X : Set M} {x : M} (hx : x ∈ X) : BooleanCompletion.of x ≤ sumOrBot X :=
  (sumOrBot_le_iff.mp le_rfl) x hx

/-- `sumOrBot X` is the least upper bound of `BooleanCompletion.of '' X` in
`BooleanCompletion M`. -/
theorem isLUB_sumOrBot (X : Set M) : IsLUB (BooleanCompletion.of '' X) (sumOrBot X) :=
  ⟨by rintro _ ⟨x, hx, rfl⟩; exact of_le_sumOrBot hx,
    fun _ hu ↦ sumOrBot_le_iff.mpr fun x hx ↦ hu ⟨x, hx, rfl⟩⟩

/-- Arbitrary supremum `SupSet` on `BooleanCompletion M` defined by `sumOrBot (of ⁻¹' S)`. -/
noncomputable instance instSupSet : SupSet (BooleanCompletion M) where
  sSup S := sumOrBot (BooleanCompletion.of ⁻¹' S)

/-- Arbitrary infimum `InfSet` on `BooleanCompletion M` defined by
`sumOrBot (lowerBoundsInMereo S)`. -/
noncomputable instance instInfSet : InfSet (BooleanCompletion M) where
  sInf S := sumOrBot (lowerBoundsInMereo S)

/-- Binary join `Max` (`⊔`) on `BooleanCompletion M` defined by `sSup {u, v}`. -/
noncomputable instance instSup : Max (BooleanCompletion M) where
  max u v := sSup {u, v}

/-- Binary meet `Min` (`⊓`) on `BooleanCompletion M` defined by `sInf {u, v}`. -/
noncomputable instance instInf : Min (BooleanCompletion M) where
  min u v := sInf {u, v}

theorem sSup_def (S : Set (BooleanCompletion M)) :
    sSup S = sumOrBot (BooleanCompletion.of ⁻¹' S) := by
  rfl

theorem sInf_def (S : Set (BooleanCompletion M)) :
    sInf S = sumOrBot (lowerBoundsInMereo S) := by
  rfl

theorem sup_def (u v : BooleanCompletion M) : u ⊔ v = sSup {u, v} := by
  rfl

theorem inf_def (u v : BooleanCompletion M) : u ⊓ v = sInf {u, v} := by
  rfl

/-- Binary join of two positive elements in `BooleanCompletion M` is the mereological sum of their
pair. -/
theorem of_sup_of (x y : M) :
    (BooleanCompletion.of x : BooleanCompletion M) ⊔ .of y =
      .of (theSum {x, y} ⟨x, Set.mem_insert x {y}⟩) := by
  have hpre : BooleanCompletion.of ⁻¹' ({.of x, .of y} : Set (BooleanCompletion M)) = {x, y} := by
    ext z; simp
  change sumOrBot (BooleanCompletion.of ⁻¹' {.of x, .of y}) = _
  rw [hpre, sumOrBot_of_nonempty ⟨x, Set.mem_insert x {y}⟩]

/-- Least-upper-bound verification for `sSup` on `BooleanCompletion M`. -/
theorem isLUB_sSup_aux (S : Set (BooleanCompletion M)) : IsLUB S (sSup S) := by
  refine ⟨fun s hs ↦ ?_, fun _ hu ↦ sumOrBot_le_iff.mpr fun _ hx ↦ hu hx⟩
  cases s with | bot => exact bot_le | of _ => exact of_le_sumOrBot hs

/-- Greatest-lower-bound verification for `sInf` on `BooleanCompletion M`. -/
theorem isGLB_sInf_aux (S : Set (BooleanCompletion M)) : IsGLB S (sInf S) := by
  refine ⟨fun s hs ↦ sumOrBot_le_iff.mpr fun _ hz ↦ hz s hs, fun w hw ↦ ?_⟩
  cases w with | bot => exact bot_le | of _ => exact of_le_sumOrBot fun _ hs ↦ hw hs

end SumOrBot

end LatticePrimitives

section CompleteBooleanAlgebra

variable {M : Type u} [PartialOrder M] [Nonempty M] [IsMereologicalOrder M]

/-- Greatest element `Top` (`⊤`) on `BooleanCompletion M` given by
`BooleanCompletion.of PaperLib.Mereology.topElem`. -/
noncomputable instance instTop : Top (BooleanCompletion M) where top := .of topElem

theorem top_def : (⊤ : BooleanCompletion M) = .of topElem := by
  rfl

/-- Complementation `Compl` (`ᶜ`) on `BooleanCompletion M`: `⊥ᶜ = ⊤` and
`(of x)ᶜ = sumOrBot (disjointSet x)`. -/
noncomputable instance instCompl : Compl (BooleanCompletion M) where
  compl | .bot => ⊤ | .of x => sumOrBot (disjointSet x)

theorem compl_bot_eq_top : (⊥ : BooleanCompletion M)ᶜ = ⊤ := by
  rfl

theorem compl_of (x : M) : (BooleanCompletion.of x)ᶜ = sumOrBot (disjointSet x) := by
  rfl

/-- Complete lattice structure on `BooleanCompletion M` for any nonempty classical mereological
order `M`. -/
noncomputable instance instCompleteLattice : CompleteLattice (BooleanCompletion M) where
  __ := instPartialOrder
  bot := ⊥
  bot_le _ := bot_le
  top := ⊤
  le_top u := by cases u with | bot => trivial | of x => exact le_topElem x
  sup := (· ⊔ ·)
  le_sup_left u v := (isLUB_sSup_aux {u, v}).1 (Set.mem_insert u {v})
  le_sup_right u v := (isLUB_sSup_aux {u, v}).1 (Set.mem_insert_of_mem u rfl)
  sup_le u v _ hu hv := (isLUB_sSup_aux {u, v}).2 (by rintro _ (rfl | rfl); exacts [hu, hv])
  inf := (· ⊓ ·)
  inf_le_left u v := (isGLB_sInf_aux {u, v}).1 (Set.mem_insert u {v})
  inf_le_right u v := (isGLB_sInf_aux {u, v}).1 (Set.mem_insert_of_mem u rfl)
  le_inf _ u v hu hv := (isGLB_sInf_aux {u, v}).2 (by rintro _ (rfl | rfl); exacts [hu, hv])
  sSup := sSup
  isLUB_sSup := isLUB_sSup_aux
  sInf := sInf
  isGLB_sInf := isGLB_sInf_aux

/-- Binary meet of two positive elements in `BooleanCompletion M` equals `⊥` if and only if they
are mereologically disjoint in `M`. -/
@[simp] theorem of_inf_of_eq_bot_iff {x y : M} :
    (BooleanCompletion.of x : BooleanCompletion M) ⊓ .of y = ⊥ ↔
      DisjointRel (PaperLib.SetRel.ofLE M) x y := by
  rw [← le_bot_iff, PaperLib.Mereology.disjointRel_iff]
  exact ⟨fun h z hzx hzy ↦
      not_of_le_bot z ((le_inf (of_le_of_iff.mpr hzx) (of_le_of_iff.mpr hzy)).trans h),
    fun h ↦ le_bot_of_forall_not_of_le fun z hz ↦
      h z (of_le_of_iff.mp (hz.trans inf_le_left)) (of_le_of_iff.mp (hz.trans inf_le_right))⟩

/-- Complementation meet law `u ⊓ uᶜ ≤ ⊥` in `BooleanCompletion M`. -/
protected theorem inf_compl_le_bot (u : BooleanCompletion M) : u ⊓ uᶜ ≤ ⊥ := by
  cases u with
  | bot => exact inf_le_left
  | of x =>
    refine le_bot_of_forall_not_of_le fun a ha ↦ ?_
    have hax : a ≤ x := of_le_of_iff.mp (ha.trans inf_le_left)
    have hac : BooleanCompletion.of a ≤ sumOrBot (disjointSet x) := ha.trans inf_le_right
    have hD : (disjointSet x).Nonempty := by
      by_contra hne
      rw [sumOrBot_of_not_nonempty hne] at hac
      exact not_of_le_bot a hac
    rw [sumOrBot_of_nonempty hD, of_le_of_iff] at hac
    obtain ⟨z, hzD, haz⟩ := (theSum_isSum (disjointSet x) hD).exists_overlaps hac
    exact disjointRel_iff_not_overlaps.mp hzD ((haz.mono_left hax).symm)

/-- Complementation join law `⊤ ≤ u ⊔ uᶜ` in `BooleanCompletion M`. -/
protected theorem top_le_sup_compl (u : BooleanCompletion M) : ⊤ ≤ u ⊔ uᶜ := by
  cases u with
  | bot => exact le_sup_right
  | of x =>
    have hne : (BooleanCompletion.of x : BooleanCompletion M) ⊔ (.of x)ᶜ ≠ ⊥ :=
      fun h ↦ not_of_le_bot x (h ▸ le_sup_left)
    obtain ⟨s, hs⟩ := ne_bot_iff_exists_of.mp hne
    rw [hs, top_def, of_le_of_iff]
    by_contra hnot
    obtain ⟨z, _, hdisj⟩ :=
      PaperLib.SetRel.IsMereological.exists_disjointRel (R := PaperLib.SetRel.ofLE M) hnot
    have hxs : x ≤ s := of_le_of_iff.mp (hs ▸ le_sup_left)
    have hzD : z ∈ disjointSet x := hdisj.mono_right hxs
    have hzs : z ≤ s :=
      of_le_of_iff.mp (hs ▸ (of_le_sumOrBot hzD).trans (le_sup_right (a := BooleanCompletion.of x)))
    exact disjointRel_iff_not_overlaps.mp hdisj (overlaps_of_mem_left hzs)

/-- Distributivity of binary meet over binary join in `BooleanCompletion M`. -/
theorem inf_sup_le_sup_inf (u v w : BooleanCompletion M) :
    u ⊓ (v ⊔ w) ≤ (u ⊓ v) ⊔ (u ⊓ w) := by
  rcases eq_bot_or_exists_of (u ⊓ (v ⊔ w)) with hbot | ⟨x₀, hx₀⟩
  · exact hbot ▸ bot_le
  · have hx₀u : BooleanCompletion.of x₀ ≤ u := hx₀ ▸ inf_le_left
    have hx₀vw : BooleanCompletion.of x₀ ≤ v ⊔ w := hx₀ ▸ inf_le_right
    cases u with
    | bot => exact False.elim (not_of_le_bot x₀ hx₀u)
    | of x =>
      cases v with
      | bot => rw [bot_eq_bot, bot_sup_eq]; exact le_sup_right
      | of y =>
        cases w with
        | bot => rw [bot_eq_bot, sup_bot_eq]; exact le_sup_left
        | of z =>
          have hx₀x : x₀ ≤ x := of_le_of_iff.mp hx₀u
          let s := theSum {y, z} ⟨y, Set.mem_insert y {z}⟩
          have hvw : (BooleanCompletion.of y : BooleanCompletion M) ⊔ .of z = .of s :=
            of_sup_of y z
          have hx₀s : x₀ ≤ s := of_le_of_iff.mp (hvw ▸ hx₀vw)
          have hr_ne :
              ((BooleanCompletion.of x : BooleanCompletion M) ⊓ .of y) ⊔ (.of x ⊓ .of z) ≠ ⊥ := by
            obtain ⟨t, ht, c, hcx₀, hct⟩ :=
              (theSum_isSum {y, z} ⟨y, Set.mem_insert y {z}⟩).exists_overlaps hx₀s
            rcases ht with rfl | rfl
            · exact fun h ↦ not_of_le_bot c (h ▸ (le_inf (of_le_of_iff.mpr (hcx₀.trans hx₀x))
                (of_le_of_iff.mpr hct)).trans le_sup_left)
            · exact fun h ↦ not_of_le_bot c (h ▸ (le_inf (of_le_of_iff.mpr (hcx₀.trans hx₀x))
                (of_le_of_iff.mpr hct)).trans le_sup_right)
          obtain ⟨r, hr⟩ := ne_bot_iff_exists_of.mp hr_ne
          rw [hx₀, hr, of_le_of_iff]
          refine IsMereologicalOrder.strong_supplementation.le_of_forall_overlaps fun a hax₀ ↦ ?_
          obtain ⟨t, ht, d, hda, hdt⟩ :=
            (theSum_isSum {y, z} ⟨y, Set.mem_insert y {z}⟩).exists_overlaps (hax₀.trans hx₀s)
          have hdx : d ≤ x := hda.trans (hax₀.trans hx₀x)
          rcases ht with rfl | rfl
          · have hdr : d ≤ r := of_le_of_iff.mp
              (hr ▸ (le_inf (of_le_of_iff.mpr hdx) (of_le_of_iff.mpr hdt)).trans le_sup_left)
            exact overlaps_ofLE_iff.mpr ⟨d, hda, hdr⟩
          · have hdr : d ≤ r := of_le_of_iff.mp
              (hr ▸ (le_inf (of_le_of_iff.mpr hdx) (of_le_of_iff.mpr hdt)).trans le_sup_right)
            exact overlaps_ofLE_iff.mpr ⟨d, hda, hdr⟩

/-- Boolean algebra structure on `BooleanCompletion M` for any nonempty classical mereological
order `M`. -/
noncomputable instance instBooleanAlgebra : BooleanAlgebra (BooleanCompletion M) where
  __ := instCompleteLattice.toBoundedOrder
  __ := DistribLattice.ofInfSupLe inf_sup_le_sup_inf
  compl := Compl.compl
  inf_compl_le_bot := BooleanCompletion.inf_compl_le_bot
  top_le_sup_compl := BooleanCompletion.top_le_sup_compl
  sdiff u v := u ⊓ vᶜ
  himp u v := v ⊔ uᶜ
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

/-- Tarski's representation theorem (Part II): for any nonempty classical mereological order `M`,
`BooleanCompletion M` is a nontrivial complete Boolean algebra extending `instCompleteLattice` and
`instBooleanAlgebra` without diamonds. -/
noncomputable instance instCompleteBooleanAlgebra :
    CompleteBooleanAlgebra (BooleanCompletion M) where
  __ := instCompleteLattice
  __ := instBooleanAlgebra

end CompleteBooleanAlgebra

/-! ### Bidirectional round-trip equivalence `(B^+)_\bot ≃o B` -/

section BidirectionalEquivalence

/-- Canonical round-trip order isomorphism `BooleanCompletion {x : B // x ≠ ⊥} ≃o B` sending `⊥` to
`⊥` and `BooleanCompletion.of x` to `x.1`. When `B` is a nontrivial complete Boolean algebra, both
sides carry `CompleteBooleanAlgebra` structures and this order isomorphism is an isomorphism of
complete Boolean algebras. -/
noncomputable def subtypeNeBotOrderIso (B : Type u) [PartialOrder B] [OrderBot B] :
    BooleanCompletion {x : B // x ≠ ⊥} ≃o B where
  toFun | .bot => ⊥ | .of x => x.1
  invFun b := @dite _ (b = ⊥) (Classical.propDecidable (b = ⊥)) (fun _ ↦ ⊥) (fun hb ↦ .of ⟨b, hb⟩)
  left_inv u := by
    cases u with
    | bot => exact dite_eq_left_of_eq_true (eq_true rfl)
    | of x => exact dite_eq_right_of_eq_false (eq_false x.2)
  right_inv b := by
    dsimp only
    by_cases hb : b = ⊥
    · have h : @dite (BooleanCompletion {x : B // x ≠ ⊥}) (b = ⊥) (Classical.propDecidable (b = ⊥))
          (fun _ ↦ ⊥) (fun hb ↦ .of ⟨b, hb⟩) = ⊥ := dite_eq_left_of_eq_true (eq_true hb)
      rw [h, hb]
    · have h : @dite (BooleanCompletion {x : B // x ≠ ⊥}) (b = ⊥) (Classical.propDecidable (b = ⊥))
          (fun _ ↦ ⊥) (fun hb ↦ .of ⟨b, hb⟩) = .of ⟨b, hb⟩ :=
        dite_eq_right_of_eq_false (eq_false hb)
      rw [h]
  map_rel_iff' {u v} := by
    cases u with
    | bot => exact ⟨fun _ ↦ trivial, fun _ ↦ bot_le⟩
    | of x =>
      cases v with
      | bot => exact ⟨fun h ↦ x.2 (le_bot_iff.mp h), False.elim⟩
      | of y => exact Iff.rfl

theorem subtypeNeBotOrderIso_def (B : Type u) [PartialOrder B] [OrderBot B] :
    (subtypeNeBotOrderIso B : BooleanCompletion {x : B // x ≠ ⊥} → B) =
      fun u ↦ match u with | .bot => ⊥ | .of x => x.1 := by
  rfl

@[simp, grind =] theorem subtypeNeBotOrderIso_bot (B : Type u) [PartialOrder B] [OrderBot B] :
    subtypeNeBotOrderIso B ⊥ = ⊥ := by
  rfl

@[simp, grind =] theorem subtypeNeBotOrderIso_of (B : Type u) [PartialOrder B] [OrderBot B]
    (x : {x : B // x ≠ ⊥}) : subtypeNeBotOrderIso B (.of x) = x.1 := by
  rfl

@[grind =] theorem subtypeNeBotOrderIso_symm_bot (B : Type u) [PartialOrder B] [OrderBot B] :
    (subtypeNeBotOrderIso B).symm ⊥ = ⊥ := (subtypeNeBotOrderIso B).symm_apply_eq.mpr rfl

@[simp] theorem subtypeNeBotOrderIso_symm_of_ne_bot (B : Type u) [PartialOrder B] [OrderBot B]
    {b : B} (hb : b ≠ ⊥) : (subtypeNeBotOrderIso B).symm b = .of ⟨b, hb⟩ :=
  (subtypeNeBotOrderIso B).symm_apply_eq.mpr rfl

@[simp, grind =] theorem subtypeNeBotOrderIso_symm_coe (B : Type u) [PartialOrder B] [OrderBot B]
    (x : {x : B // x ≠ ⊥}) : (subtypeNeBotOrderIso B).symm x.1 = .of x :=
  subtypeNeBotOrderIso_symm_of_ne_bot B x.2

/-- Preservation of complements along `subtypeNeBotOrderIso` for any nontrivial complete Boolean
algebra `B`. -/
theorem subtypeNeBotOrderIso_compl (B : Type u) [CompleteBooleanAlgebra B] [Nontrivial B]
    (u : BooleanCompletion {x : B // x ≠ ⊥}) :
    subtypeNeBotOrderIso B uᶜ = (subtypeNeBotOrderIso B u)ᶜ := by
  let e := subtypeNeBotOrderIso B
  have hcompl : IsCompl (e u) (e uᶜ) :=
    ⟨disjoint_iff.mpr ((e.map_inf u uᶜ).symm.trans (congrArg e (inf_compl_eq_bot (a := u)))),
      codisjoint_iff.mpr ((e.map_sup u uᶜ).symm.trans
        ((congrArg e (sup_compl_eq_top (x := u))).trans e.map_top))⟩
  exact hcompl.compl_eq.symm

/-- Concrete power-set realization of Tarski's Boolean completion: for every type `α`, the Boolean
completion of `{s : Set α // s.Nonempty}` is canonically order-isomorphic to `Set α`. -/
noncomputable def nonemptySetOrderIso (α : Type u) :
    BooleanCompletion {s : Set α // s.Nonempty} ≃o Set α :=
  (mapOrderIso (nonemptySetOrderIsoSubtypeNeBot α)).trans (subtypeNeBotOrderIso (Set α))

theorem nonemptySetOrderIso_def (α : Type u) :
    nonemptySetOrderIso α =
      (mapOrderIso (nonemptySetOrderIsoSubtypeNeBot α)).trans (subtypeNeBotOrderIso (Set α)) := by
  rfl

@[simp, grind =] theorem nonemptySetOrderIso_bot (α : Type u) :
    nonemptySetOrderIso α ⊥ = ∅ := by
  rfl

@[simp, grind =] theorem nonemptySetOrderIso_of (α : Type u) (s : {s : Set α // s.Nonempty}) :
    nonemptySetOrderIso α (.of s) = s.1 := by
  rfl

end BidirectionalEquivalence

end BooleanCompletion

end PaperLib.Mereology
