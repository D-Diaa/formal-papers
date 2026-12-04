/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Schmeidler's Completeness Theorem for Connected Ordered Spaces

This module formalizes David Schmeidler's topological completeness theorem (1971) for preorders
and partial orders on connected topological spaces: if `X` is a preconnected topological space
equipped with a preorder whose principal weak cones `Set.Ici x` and `Set.Iic x` are closed and
whose principal strict cones `Set.Ioi x` and `Set.Iio x` are open for every `x : X`, and if the
strict relation is nonempty (`∃ a b : X, a < b`), then the preorder is total
(`Std.Total (α := X) (· ≤ ·)`).

## Main results

- `Order.Ici_union_Iic_eq_Ioi_union_Iio`: whenever `a < b` in a preorder,
  `Set.Ici a ∪ Set.Iic b = Set.Ioi a ∪ Set.Iio b`.
- `Order.isClopen_Ici_union_Iic`, `Order.Ici_union_Iic_eq_univ_of_lt`: for any `a < b` under the
  closed/open cone hypotheses on a preconnected space, `Set.Ici a ∪ Set.Iic b = Set.univ`.
- `Order.Ioi_eq_of_incomparable`, `Order.Iio_eq_of_incomparable`: incomparable elements share the
  exact same strict upper and strict lower cones.
- `Order.total_of_isPreconnected_of_isClosed_Ici_Iic`,
  `Order.total_of_preconnectedSpace_of_closedIci_closedIic`,
  `Order.total_of_preconnectedSpace_of_orderClosedTopology`,
  `Order.total_of_connectedSpace_of_closedIci_closedIic`,
  `Order.total_of_connectedSpace_of_orderClosedTopology`: Schmeidler's completeness theorem for
  spaces with `IsPreconnected (Set.univ : Set X)`, `PreconnectedSpace`, or `ConnectedSpace`,
  equipped with closed weak cones (`ClosedIciTopology` / `ClosedIicTopology` or
  `OrderClosedTopology`).
- `Order.indiscrete_or_total_of_isPreconnected_preorder`,
  `Order.discrete_or_total_of_isPreconnected_partialOrder`: dichotomous corollaries showing that on
  a preconnected space with closed weak cones and open strict cones, a preorder is either
  symmetric (`x ≤ y → y ≤ x`) or total, and a partial order is either trivial (`x ≤ y → x = y`)
  or total.
- `Order.total_real_of_schmeidler`, `Order.exists_disconnected_nonTotal_closed_open_cones`,
  `Order.not_isOpen_Ioi_prod_real`, `Order.exists_nonClosed_Ici_nonTotal_open_cones_real`,
  `Order.exists_trivial_partialOrder_real_not_total`: positive and sharpness examples showing the
  necessity of each hypothesis.

## References

- D. Schmeidler, *A Condition for the Completeness of Partial Preference Relations*,
  Econometrica **39** (1971), 403–404, doi:10.2307/1913353.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed.,
  Cambridge University Press, 2002, ISBN 0-521-78451-4, doi:10.1017/cbo9780511809088.
- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. Mislove, and D. S. Scott,
  *A Compendium of Continuous Lattices*, Springer-Verlag, 1980, ISBN 3-540-10111-X,
  doi:10.1007/978-3-642-67678-9.

## Tags

Schmeidler theorem, connected poset, preorder, order-closed topology, totality
-/

public section

namespace Order

/-- Whenever `a < b` in a preorder, the union of the weak principal cones `Set.Ici a ∪ Set.Iic b`
coincides with the union of the strict principal cones `Set.Ioi a ∪ Set.Iio b`. -/
theorem Ici_union_Iic_eq_Ioi_union_Iio {X : Type*} [Preorder X] {a b : X} (hab : a < b) :
    Set.Ici a ∪ Set.Iic b = Set.Ioi a ∪ Set.Iio b := by
  ext z
  simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iic, Set.mem_Ioi, Set.mem_Iio]
  constructor
  · rintro (haz | hzb)
    · by_cases hza : z ≤ a
      · exact Or.inr (lt_of_le_of_lt hza hab)
      · exact Or.inl (lt_of_le_not_ge haz hza)
    · by_cases hbz : b ≤ z
      · exact Or.inl (lt_of_lt_of_le hab hbz)
      · exact Or.inr (lt_of_le_not_ge hzb hbz)
  · rintro (haz | hzb)
    · exact Or.inl (le_of_lt haz)
    · exact Or.inr (le_of_lt hzb)

/-- If `a < b` in a topological preorder whose weak principal cones are closed and whose strict
principal cones are open, then `Set.Ici a ∪ Set.Iic b` is clopen. -/
theorem isClopen_Ici_union_Iic {X : Type*} [TopologicalSpace X] [Preorder X]
    (hclosed_Ici : ∀ x : X, IsClosed (Set.Ici x))
    (hclosed_Iic : ∀ x : X, IsClosed (Set.Iic x))
    (hopen_Ioi : ∀ x : X, IsOpen (Set.Ioi x))
    (hopen_Iio : ∀ x : X, IsOpen (Set.Iio x))
    {a b : X} (hab : a < b) :
    IsClopen (Set.Ici a ∪ Set.Iic b) := by
  refine ⟨(hclosed_Ici a).union (hclosed_Iic b), ?_⟩
  rw [Ici_union_Iic_eq_Ioi_union_Iio hab]
  exact (hopen_Ioi a).union (hopen_Iio b)

/-- In a preconnected topological preorder with closed weak principal cones and open strict
principal cones, whenever `a < b`, every point lies in `Set.Ici a ∪ Set.Iic b`. -/
theorem Ici_union_Iic_eq_univ_of_lt {X : Type*} [TopologicalSpace X] [Preorder X]
    (hconn : IsPreconnected (Set.univ : Set X))
    (hclosed_Ici : ∀ x : X, IsClosed (Set.Ici x))
    (hclosed_Iic : ∀ x : X, IsClosed (Set.Iic x))
    (hopen_Ioi : ∀ x : X, IsOpen (Set.Ioi x))
    (hopen_Iio : ∀ x : X, IsOpen (Set.Iio x))
    {a b : X} (hab : a < b) :
    Set.Ici a ∪ Set.Iic b = Set.univ := by
  set S : Set X := Set.Ici a ∪ Set.Iic b
  have hclopen : IsClopen S :=
    isClopen_Ici_union_Iic hclosed_Ici hclosed_Iic hopen_Ioi hopen_Iio hab
  by_contra hne
  obtain ⟨z, hz⟩ := Set.ne_univ_iff_exists_notMem _ |>.mp hne
  obtain ⟨w, -, hwS, hwSc⟩ := hconn S Sᶜ hclopen.isOpen hclopen.isClosed.isOpen_compl
    (fun u _ ↦ em (u ∈ S)) ⟨a, trivial, Or.inl le_rfl⟩ ⟨z, trivial, hz⟩
  exact hwSc hwS

/-- In a preconnected topological preorder with closed weak principal cones and open strict
principal cones, any two incomparable elements have identical strict upper cones. -/
theorem Ioi_eq_of_incomparable {X : Type*} [TopologicalSpace X] [Preorder X]
    (hconn : IsPreconnected (Set.univ : Set X))
    (hclosed_Ici : ∀ x : X, IsClosed (Set.Ici x))
    (hclosed_Iic : ∀ x : X, IsClosed (Set.Iic x))
    (hopen_Ioi : ∀ x : X, IsOpen (Set.Ioi x))
    (hopen_Iio : ∀ x : X, IsOpen (Set.Iio x))
    {x y : X} (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x) :
    Set.Ioi x = Set.Ioi y := by
  have hsub : ∀ {u v : X}, ¬ u ≤ v → ¬ v ≤ u → Set.Ioi u ⊆ Set.Ioi v := by
    intro u v huv _ z hzu
    have hvmem : v ∈ Set.Ici u ∪ Set.Iic z :=
      (Ici_union_Iic_eq_univ_of_lt hconn hclosed_Ici hclosed_Iic hopen_Ioi hopen_Iio hzu) ▸
        Set.mem_univ v
    rcases hvmem with huv' | hvz
    · exact (huv huv').elim
    · exact lt_of_le_not_ge hvz fun hzv ↦ huv (le_of_lt (lt_of_lt_of_le hzu hzv))
  exact Set.Subset.antisymm (hsub hxy hyx) (hsub hyx hxy)

/-- In a preconnected topological preorder with closed weak principal cones and open strict
principal cones, any two incomparable elements have identical strict lower cones. -/
theorem Iio_eq_of_incomparable {X : Type*} [TopologicalSpace X] [Preorder X]
    (hconn : IsPreconnected (Set.univ : Set X))
    (hclosed_Ici : ∀ x : X, IsClosed (Set.Ici x))
    (hclosed_Iic : ∀ x : X, IsClosed (Set.Iic x))
    (hopen_Ioi : ∀ x : X, IsOpen (Set.Ioi x))
    (hopen_Iio : ∀ x : X, IsOpen (Set.Iio x))
    {x y : X} (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x) :
    Set.Iio x = Set.Iio y := by
  have hsub : ∀ {u v : X}, ¬ u ≤ v → ¬ v ≤ u → Set.Iio u ⊆ Set.Iio v := by
    intro u v _ hvu z hzu
    have hvmem : v ∈ Set.Ici z ∪ Set.Iic u :=
      (Ici_union_Iic_eq_univ_of_lt hconn hclosed_Ici hclosed_Iic hopen_Ioi hopen_Iio hzu) ▸
        Set.mem_univ v
    rcases hvmem with hzv | hvu'
    · exact lt_of_le_not_ge hzv fun hvz ↦ hvu (le_of_lt (lt_of_le_of_lt hvz hzu))
    · exact (hvu hvu').elim
  exact Set.Subset.antisymm (hsub hxy hyx) (hsub hyx hxy)

/-- **Schmeidler's Completeness Theorem**: let `X` be a preconnected topological space equipped
with a preorder whose weak principal cones `Set.Ici x` and `Set.Iic x` are closed and whose strict
principal cones `Set.Ioi x` and `Set.Iio x` are open for every `x : X`. If there exist `a b : X`
with `a < b`, then `(· ≤ ·)` is total on `X`. -/
theorem total_of_isPreconnected_of_isClosed_Ici_Iic {X : Type*} [TopologicalSpace X]
    [Preorder X] (hconn : IsPreconnected (Set.univ : Set X))
    (hclosed_Ici : ∀ x : X, IsClosed (Set.Ici x))
    (hclosed_Iic : ∀ x : X, IsClosed (Set.Iic x))
    (hopen_Ioi : ∀ x : X, IsOpen (Set.Ioi x))
    (hopen_Iio : ∀ x : X, IsOpen (Set.Iio x))
    (hnontriv : ∃ a b : X, a < b) :
    Std.Total (α := X) (· ≤ ·) := by
  refine ⟨fun x y ↦ ?_⟩
  by_contra hnot
  rcases not_or.mp hnot with ⟨hxy, hyx⟩
  -- Step 1: Incomparable elements `x` and `y` share the same strict upper and lower cones.
  have hIoi : Set.Ioi x = Set.Ioi y :=
    Ioi_eq_of_incomparable hconn hclosed_Ici hclosed_Iic hopen_Ioi hopen_Iio hxy hyx
  have hIio : Set.Iio x = Set.Iio y :=
    Iio_eq_of_incomparable hconn hclosed_Ici hclosed_Iic hopen_Ioi hopen_Iio hxy hyx
  -- Step 2: Cover `X` by open sets `U` (strictly comparable to `x`) and `V` (incomparable to `x`
  -- or `y`).
  set U : Set X := Set.Ioi x ∪ Set.Iio x
  set V : Set X := (Set.Ici x ∪ Set.Iic x)ᶜ ∪ (Set.Ici y ∪ Set.Iic y)ᶜ
  have hU_open : IsOpen U := (hopen_Ioi x).union (hopen_Iio x)
  have hV_open : IsOpen V :=
    ((hclosed_Ici x).union (hclosed_Iic x)).isOpen_compl.union
      ((hclosed_Ici y).union (hclosed_Iic y)).isOpen_compl
  have huniv_sub : (Set.univ : Set X) ⊆ U ∪ V := by
    intro z _
    by_cases hxz : x ≤ z
    · by_cases hzx : z ≤ x
      · refine Or.inr (Or.inr ?_)
        rintro (hyz | hzy)
        · exact hyx (le_trans hyz hzx)
        · exact hxy (le_trans hxz hzy)
      · exact Or.inl (Or.inl (lt_of_le_not_ge hxz hzx))
    · by_cases hzx : z ≤ x
      · exact Or.inl (Or.inr (lt_of_le_not_ge hzx hxz))
      · refine Or.inr (Or.inl ?_)
        rintro (hxz' | hzx')
        · exact hxz hxz'
        · exact hzx hzx'
  have hxV : x ∈ V := Or.inr fun h ↦ h.elim hyx hxy
  -- Step 3: Disjointness of `U` and `V` plus preconnectedness forces `U = ∅`.
  have hnotU : ∀ w : X, w ∉ U := fun w hwU ↦ by
    obtain ⟨z, -, hzU, hzV⟩ := hconn U V hU_open hV_open huniv_sub
      ⟨w, trivial, hwU⟩ ⟨x, trivial, hxV⟩
    rcases hzU with hxz | hzx
    · have hyz : y < z := (Set.ext_iff.mp hIoi z).mp hxz
      exact hzV.elim (fun h ↦ h (Or.inl (le_of_lt hxz))) (fun h ↦ h (Or.inl (le_of_lt hyz)))
    · have hzy : z < y := (Set.ext_iff.mp hIio z).mp hzx
      exact hzV.elim (fun h ↦ h (Or.inr (le_of_lt hzx))) (fun h ↦ h (Or.inr (le_of_lt hzy)))
  -- Step 4: Any strict pair `a₀ < b₀` forces either `a₀ ∈ U` or `b₀ ∈ U`, contradiction.
  obtain ⟨a₀, b₀, hab₀⟩ := hnontriv
  have hx_mem : x ∈ Set.Ici a₀ ∪ Set.Iic b₀ :=
    (Ici_union_Iic_eq_univ_of_lt hconn hclosed_Ici hclosed_Iic hopen_Ioi hopen_Iio hab₀) ▸
      Set.mem_univ x
  rcases hx_mem with ha₀x | hxb₀
  · have hxa₀ : x ≤ a₀ := by
      by_contra hnot_xa₀
      exact hnotU a₀ (Or.inr (lt_of_le_not_ge ha₀x hnot_xa₀))
    exact hnotU b₀ (Or.inl (lt_of_le_of_lt hxa₀ hab₀))
  · have hb₀x : b₀ ≤ x := by
      by_contra hnot_b₀x
      exact hnotU b₀ (Or.inl (lt_of_le_not_ge hxb₀ hnot_b₀x))
    exact hnotU a₀ (Or.inr (lt_of_lt_of_le hab₀ hb₀x))

/-- Schmeidler's completeness theorem for preconnected topological spaces equipped with a preorder
satisfying `ClosedIciTopology` and `ClosedIicTopology`. -/
theorem total_of_preconnectedSpace_of_closedIci_closedIic {X : Type*} [TopologicalSpace X]
    [Preorder X] [PreconnectedSpace X] [ClosedIciTopology X] [ClosedIicTopology X]
    (hopen_Ioi : ∀ x : X, IsOpen (Set.Ioi x))
    (hopen_Iio : ∀ x : X, IsOpen (Set.Iio x))
    (hnontriv : ∃ a b : X, a < b) :
    Std.Total (α := X) (· ≤ ·) :=
  total_of_isPreconnected_of_isClosed_Ici_Iic isPreconnected_univ
    (fun _ ↦ isClosed_Ici) (fun _ ↦ isClosed_Iic) hopen_Ioi hopen_Iio hnontriv

/-- Schmeidler's completeness theorem for preconnected topological spaces equipped with a preorder
satisfying `OrderClosedTopology`. -/
theorem total_of_preconnectedSpace_of_orderClosedTopology {X : Type*} [TopologicalSpace X]
    [Preorder X] [PreconnectedSpace X] [OrderClosedTopology X]
    (hopen_Ioi : ∀ x : X, IsOpen (Set.Ioi x))
    (hopen_Iio : ∀ x : X, IsOpen (Set.Iio x))
    (hnontriv : ∃ a b : X, a < b) :
    Std.Total (α := X) (· ≤ ·) :=
  total_of_preconnectedSpace_of_closedIci_closedIic hopen_Ioi hopen_Iio hnontriv

/-- Schmeidler's completeness theorem for connected topological spaces equipped with a preorder
satisfying `ClosedIciTopology` and `ClosedIicTopology`. -/
theorem total_of_connectedSpace_of_closedIci_closedIic {X : Type*} [TopologicalSpace X]
    [Preorder X] [ConnectedSpace X] [ClosedIciTopology X] [ClosedIicTopology X]
    (hopen_Ioi : ∀ x : X, IsOpen (Set.Ioi x))
    (hopen_Iio : ∀ x : X, IsOpen (Set.Iio x))
    (hnontriv : ∃ a b : X, a < b) :
    Std.Total (α := X) (· ≤ ·) :=
  total_of_preconnectedSpace_of_closedIci_closedIic hopen_Ioi hopen_Iio hnontriv

/-- Schmeidler's completeness theorem for connected topological spaces equipped with a preorder
satisfying `OrderClosedTopology`. -/
theorem total_of_connectedSpace_of_orderClosedTopology {X : Type*} [TopologicalSpace X]
    [Preorder X] [ConnectedSpace X] [OrderClosedTopology X]
    (hopen_Ioi : ∀ x : X, IsOpen (Set.Ioi x))
    (hopen_Iio : ∀ x : X, IsOpen (Set.Iio x))
    (hnontriv : ∃ a b : X, a < b) :
    Std.Total (α := X) (· ≤ ·) :=
  total_of_preconnectedSpace_of_orderClosedTopology hopen_Ioi hopen_Iio hnontriv

/-- Dichotomous form of Schmeidler's theorem for preorders: on a preconnected topological space
with closed weak principal cones and open strict principal cones, either the preorder is symmetric
(`x ≤ y → y ≤ x`) or it is total. -/
theorem indiscrete_or_total_of_isPreconnected_preorder {X : Type*} [TopologicalSpace X]
    [Preorder X] (hconn : IsPreconnected (Set.univ : Set X))
    (hclosed_Ici : ∀ x : X, IsClosed (Set.Ici x))
    (hclosed_Iic : ∀ x : X, IsClosed (Set.Iic x))
    (hopen_Ioi : ∀ x : X, IsOpen (Set.Ioi x))
    (hopen_Iio : ∀ x : X, IsOpen (Set.Iio x)) :
    (∀ x y : X, x ≤ y → y ≤ x) ∨ Std.Total (α := X) (· ≤ ·) := by
  by_cases hnontriv : ∃ a b : X, a < b
  · exact Or.inr (total_of_isPreconnected_of_isClosed_Ici_Iic hconn
      hclosed_Ici hclosed_Iic hopen_Ioi hopen_Iio hnontriv)
  · refine Or.inl fun x y hxy ↦ ?_
    by_contra hyx
    exact hnontriv ⟨x, y, lt_of_le_not_ge hxy hyx⟩

/-- Dichotomous form of Schmeidler's theorem for partial orders: on a preconnected topological
space with closed weak principal cones and open strict principal cones, a partial order is either
trivial (`x ≤ y → x = y`) or linear (`Std.Total (α := X) (· ≤ ·)`). -/
theorem discrete_or_total_of_isPreconnected_partialOrder {X : Type*} [TopologicalSpace X]
    [PartialOrder X] (hconn : IsPreconnected (Set.univ : Set X))
    (hclosed_Ici : ∀ x : X, IsClosed (Set.Ici x))
    (hclosed_Iic : ∀ x : X, IsClosed (Set.Iic x))
    (hopen_Ioi : ∀ x : X, IsOpen (Set.Ioi x))
    (hopen_Iio : ∀ x : X, IsOpen (Set.Iio x)) :
    (∀ x y : X, x ≤ y → x = y) ∨ Std.Total (α := X) (· ≤ ·) := by
  rcases indiscrete_or_total_of_isPreconnected_preorder hconn
    hclosed_Ici hclosed_Iic hopen_Ioi hopen_Iio with hsymm | htot
  · exact Or.inl fun x y hxy ↦ le_antisymm hxy (hsymm x y hxy)
  · exact Or.inr htot

/-- `ℝ` with its standard order topology satisfies all hypotheses of Schmeidler's completeness
theorem, recovering totality of `(· ≤ ·)` on `ℝ`. -/
theorem total_real_of_schmeidler : Std.Total (α := ℝ) (· ≤ ·) :=
  total_of_preconnectedSpace_of_orderClosedTopology
    (fun _ ↦ isOpen_Ioi) (fun _ ↦ isOpen_Iio) ⟨0, 1, zero_lt_one⟩

/-- Sharpness of connectedness: on the discrete three-point space `Fin 3`, the V-shaped partial
order (`0 < 2`, `1 < 2`, with `0` and `1` incomparable) has closed weak principal cones, open
strict principal cones, and nonempty strict relation, yet fails to be total because `Fin 3` is
not preconnected. -/
theorem exists_disconnected_nonTotal_closed_open_cones :
    ∃ (inst : PartialOrder (Fin 3)),
      (∀ x : Fin 3, IsClosed (@Set.Ici (Fin 3) inst.toPreorder x)) ∧
      (∀ x : Fin 3, IsClosed (@Set.Iic (Fin 3) inst.toPreorder x)) ∧
      (∀ x : Fin 3, IsOpen (@Set.Ioi (Fin 3) inst.toPreorder x)) ∧
      (∀ x : Fin 3, IsOpen (@Set.Iio (Fin 3) inst.toPreorder x)) ∧
      (∃ a b : Fin 3, @LT.lt (Fin 3) inst.toLT a b) ∧
      ¬ IsPreconnected (Set.univ : Set (Fin 3)) ∧
      ¬ Std.Total (α := Fin 3) (@LE.le (Fin 3) inst.toLE) := by
  let inst : PartialOrder (Fin 3) :=
    { le := fun a b ↦ a = b ∨ b = 2
      lt := fun a b ↦ a ≠ 2 ∧ b = 2
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := by
        rintro a b c (rfl | rfl) hbc
        · exact hbc
        · rcases hbc with rfl | rfl <;> exact Or.inr rfl
      lt_iff_le_not_ge := by
        intro a b
        constructor
        · rintro ⟨ha, rfl⟩
          exact ⟨Or.inr rfl, fun h ↦ h.elim (fun heq ↦ ha heq.symm) ha⟩
        · rintro ⟨rfl | rfl, hnot⟩
          · exact (hnot (Or.inl rfl)).elim
          · exact ⟨fun ha ↦ hnot (Or.inl ha.symm), rfl⟩
      le_antisymm := by
        rintro a b (rfl | rfl) hba
        · rfl
        · rcases hba with rfl | rfl <;> rfl }
  refine ⟨inst, fun _ ↦ isClosed_discrete _, fun _ ↦ isClosed_discrete _,
    fun _ ↦ isOpen_discrete _, fun _ ↦ isOpen_discrete _, ⟨0, 2, ⟨by decide, rfl⟩⟩, ?_, ?_⟩
  · intro hconn
    obtain ⟨w, -, hw0, hw1⟩ := hconn ({0} : Set (Fin 3)) ({0}ᶜ : Set (Fin 3))
      (isOpen_discrete _) (isOpen_discrete _) (fun u _ ↦ em (u = 0))
      ⟨0, trivial, rfl⟩ ⟨1, trivial, by decide⟩
    exact hw1 hw0
  · intro htot
    rcases htot.total 0 1 with (h | h) | (h | h) <;> exact absurd h (by decide)

/-- Sharpness of open strict cones: on `ℝ × ℝ` with the product topology and componentwise order,
`PreconnectedSpace (ℝ × ℝ)` and `OrderClosedTopology (ℝ × ℝ)` hold and `(0, 0) < (1, 1)`, yet
`Set.Ioi ((0, 0) : ℝ × ℝ)` is not open and the order is not total. -/
theorem not_isOpen_Ioi_prod_real :
    PreconnectedSpace (ℝ × ℝ) ∧
    OrderClosedTopology (ℝ × ℝ) ∧
    ((0, 0) : ℝ × ℝ) < (1, 1) ∧
    ¬ IsOpen (Set.Ioi ((0, 0) : ℝ × ℝ)) ∧
    ¬ Std.Total (α := ℝ × ℝ) (· ≤ ·) := by
  refine ⟨inferInstance, inferInstance, ?_, fun hopen ↦ ?_, fun htot ↦ ?_⟩
  · refine ⟨⟨zero_le_one, zero_le_one⟩, fun hle ↦ ?_⟩
    have : (1 : ℝ) ≤ 0 := hle.1
    linarith
  · have hmem : ((1, 0) : ℝ × ℝ) ∈ Set.Ioi ((0, 0) : ℝ × ℝ) :=
      ⟨⟨zero_le_one, le_rfl⟩, fun hle ↦ by have : (1 : ℝ) ≤ 0 := hle.1; linarith⟩
    have hnhds : Set.Ioi ((0, 0) : ℝ × ℝ) ∈ nhds ((1, 0) : ℝ × ℝ) := hopen.mem_nhds hmem
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    rcases hnhds with ⟨U, hU, V, hV, hsub⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    have hneg_mem : -(ε / 2) ∈ V := hball <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (by linarith)]
      linarith
    have h0_le : (0 : ℝ) ≤ -(ε / 2) := (hsub (Set.mk_mem_prod (mem_of_mem_nhds hU) hneg_mem)).1.2
    linarith
  · rcases htot.total (1, 0) (0, 1) with h1 | h2
    · have : (1 : ℝ) ≤ 0 := h1.1
      linarith
    · have : (1 : ℝ) ≤ 0 := h2.2
      linarith

/-- Sharpness of closed weak cones: on `ℝ` with its standard topology, the partial order
`x ≼ y ↔ x = y ∨ (x < 0 ∧ 0 < y)` has open strict principal cones, is nonempty, and lives on a
preconnected space, yet fails to be total because `Set.Ici (-1)` is not closed. -/
theorem exists_nonClosed_Ici_nonTotal_open_cones_real :
    ∃ (inst : PartialOrder ℝ),
      (∀ x : ℝ, IsOpen (@Set.Ioi ℝ inst.toPreorder x)) ∧
      (∀ x : ℝ, IsOpen (@Set.Iio ℝ inst.toPreorder x)) ∧
      (∃ a b : ℝ, @LT.lt ℝ inst.toLT a b) ∧
      ¬ (∀ x : ℝ, IsClosed (@Set.Ici ℝ inst.toPreorder x)) ∧
      ¬ Std.Total (α := ℝ) (@LE.le ℝ inst.toLE) := by
  have hneg1_lt_0 : (-1 : ℝ) < 0 := by norm_num
  have h0_lt_1 : (0 : ℝ) < 1 := by norm_num
  have h1_ne_2 : (1 : ℝ) ≠ 2 := by norm_num
  have hnot_1_lt_0 : ¬ ((1 : ℝ) < 0) := by norm_num
  have hnot_2_lt_0 : ¬ ((2 : ℝ) < 0) := by norm_num
  have hneg1_ne_0 : (-1 : ℝ) ≠ 0 := by norm_num
  have hhalf : ∀ {ε : ℝ}, 0 < ε → 0 < ε / 2 ∧ ε / 2 < ε :=
    fun hε ↦ ⟨half_pos hε, half_lt_self hε⟩
  let inst : PartialOrder ℝ :=
    { le := fun a b ↦ a = b ∨ (a < 0 ∧ 0 < b)
      lt := fun a b ↦ a < 0 ∧ 0 < b
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := by
        rintro a b c (rfl | ⟨ha, hb⟩) hbc
        · exact hbc
        · rcases hbc with rfl | ⟨hb', _⟩
          · exact Or.inr ⟨ha, hb⟩
          · linarith
      lt_iff_le_not_ge := by
        intro a b
        constructor
        · rintro ⟨ha, hb⟩
          exact ⟨Or.inr ⟨ha, hb⟩, fun h ↦ by rcases h with rfl | ⟨hb', _⟩ <;> linarith⟩
        · rintro ⟨rfl | h, hnot⟩
          · exact (hnot (Or.inl rfl)).elim
          · exact h
      le_antisymm := by
        rintro a b (rfl | ⟨_, hb⟩) hba
        · rfl
        · rcases hba with rfl | ⟨hb', _⟩
          · rfl
          · linarith }
  refine ⟨inst, fun x ↦ ?_, fun x ↦ ?_, ⟨-1, 1, ⟨hneg1_lt_0, h0_lt_1⟩⟩,
    fun hclosed ↦ ?_, fun htot ↦ ?_⟩
  · by_cases hx : x < 0
    · have heq : @Set.Ioi ℝ inst.toPreorder x = Set.Ioi (0 : ℝ) :=
        Set.ext fun _ ↦ ⟨fun h ↦ h.2, fun hy ↦ ⟨hx, hy⟩⟩
      rw [heq]
      exact isOpen_Ioi
    · have heq : @Set.Ioi ℝ inst.toPreorder x = ∅ :=
        Set.ext fun _ ↦ ⟨fun h ↦ hx h.1, False.elim⟩
      rw [heq]
      exact isOpen_empty
  · by_cases hx : 0 < x
    · have heq : @Set.Iio ℝ inst.toPreorder x = Set.Iio (0 : ℝ) :=
        Set.ext fun _ ↦ ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, hx⟩⟩
      rw [heq]
      exact isOpen_Iio
    · have heq : @Set.Iio ℝ inst.toPreorder x = ∅ :=
        Set.ext fun _ ↦ ⟨fun h ↦ hx h.2, False.elim⟩
      rw [heq]
      exact isOpen_empty
  · have h0 : (0 : ℝ) ∉ @Set.Ici ℝ inst.toPreorder (-1) := fun h ↦
      h.elim hneg1_ne_0 fun ⟨_, hlt⟩ ↦ lt_irrefl (0 : ℝ) hlt
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ((hclosed (-1)).isOpen_compl.mem_nhds h0)
    obtain ⟨hhalf_pos, hhalf_lt⟩ := hhalf hε
    have hhalf_ball : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hhalf_pos]
      exact hhalf_lt
    exact hball hhalf_ball (Or.inr ⟨hneg1_lt_0, hhalf_pos⟩)
  · rcases htot.total 1 2 with h12 | h21
    · exact h12.elim h1_ne_2 fun ⟨h, _⟩ ↦ hnot_1_lt_0 h
    · exact h21.elim (fun h ↦ h1_ne_2 h.symm) fun ⟨h, _⟩ ↦ hnot_2_lt_0 h

/-- Sharpness of nontriviality: on `ℝ` with its standard topology, the discrete equality partial
order (`x ≼ y ↔ x = y`) lives on a preconnected space with closed weak principal cones and open
strict principal cones, yet fails to be total because the strict relation is empty. -/
theorem exists_trivial_partialOrder_real_not_total :
    ∃ (inst : PartialOrder ℝ),
      (∀ x : ℝ, IsClosed (@Set.Ici ℝ inst.toPreorder x)) ∧
      (∀ x : ℝ, IsClosed (@Set.Iic ℝ inst.toPreorder x)) ∧
      (∀ x : ℝ, IsOpen (@Set.Ioi ℝ inst.toPreorder x)) ∧
      (∀ x : ℝ, IsOpen (@Set.Iio ℝ inst.toPreorder x)) ∧
      ¬ Std.Total (α := ℝ) (@LE.le ℝ inst.toLE) := by
  have h0_ne_1 : (0 : ℝ) ≠ 1 := by norm_num
  let inst : PartialOrder ℝ :=
    { le := (· = ·)
      lt := fun _ _ ↦ False
      le_refl := fun _ ↦ rfl
      le_trans := fun _ _ _ ↦ Eq.trans
      lt_iff_le_not_ge := fun _ _ ↦ ⟨False.elim, fun ⟨heq, hne⟩ ↦ hne heq.symm⟩
      le_antisymm := fun _ _ h _ ↦ h }
  refine ⟨inst, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun htot ↦ ?_⟩
  · have heq : @Set.Ici ℝ inst.toPreorder x = {x} := Set.ext fun _ ↦ eq_comm
    rw [heq]
    exact isClosed_singleton
  · have heq : @Set.Iic ℝ inst.toPreorder x = {x} := Set.ext fun _ ↦ Iff.rfl
    rw [heq]
    exact isClosed_singleton
  · have heq : @Set.Ioi ℝ inst.toPreorder x = ∅ := Set.ext fun _ ↦ Iff.rfl
    rw [heq]
    exact isOpen_empty
  · have heq : @Set.Iio ℝ inst.toPreorder x = ∅ := Set.ext fun _ ↦ Iff.rfl
    rw [heq]
    exact isOpen_empty
  · exact (htot.total 0 1).elim h0_ne_1 fun h ↦ h0_ne_1 h.symm

end Order
