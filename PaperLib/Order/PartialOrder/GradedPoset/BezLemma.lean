module

public import PaperLib.Order.PartialOrder.GradedPoset.Basic

import Mathlib.Data.Pi.Interval

/-!
# Stanley's Semilattice Completion and the Björner–Edelman–Ziegler (BEZ) Lattice Lemma

This module develops finite and locally finite lattice-completion criteria for partially ordered
sets:

1. **Stanley's semilattice completion (Prop. 3.3.1)**: any finite join-semilattice with `⊥`
   (`PaperLib.Order.latticeOfSemilatticeSup`), or more generally any join-semilattice with `⊥` and
   locally finite principal lower sets (`PaperLib.Order.latticeOfSemilatticeSupLocallyFinite`), is
   a lattice with `a ⊓ b = sup {c | c ≤ a ∧ c ≤ b}`, together with
   `PaperLib.Order.boundedOrderOfSemilatticeSup` and the dual meet-semilattice completion
   `PaperLib.Order.latticeOfSemilatticeInf`.
2. **Finite BEZ Lemma (Björner–Edelman–Ziegler Lemma 2.1)**: in any finite partial order with `⊥`,
   if every pair of elements covering a common element admits a least upper bound, then every pair
   of elements admits a least upper bound (`PaperLib.Order.exists_isLUB_of_covBy_finite`), yielding
   a lattice (`PaperLib.Order.latticeOfCovByFinite`), together with the dual
   `PaperLib.Order.exists_isGLB_of_covBy_finite` and `PaperLib.Order.latticeOfCovByDualFinite`.
3. **Locally finite / infinite BEZ Lemma**: in any locally finite partial order with `⊥` that is
   upward directed, the local cover-join hypothesis implies all binary least upper bounds
   (`PaperLib.Order.exists_isLUB_of_covBy`) and a lattice structure
   (`PaperLib.Order.latticeOfCovBy`), with specializations for finite-type $\mathbb{N}$-graded
   posets (`PaperLib.Order.exists_isLUB_of_covBy_of_isFiniteTypeNatGraded`,
   `PaperLib.Order.latticeOfCovByOfIsFiniteTypeNatGraded`) and `OrderIso` invariance.
4. **Sharpness counterexample**: the 4-element non-lattice `PaperLib.Order.ForkFour` failing the
   local cover-join hypothesis at `⊥`.

## Main definitions

- `PaperLib.Order.latticeOfSemilatticeSupLocallyFinite`,
  `PaperLib.Order.latticeOfSemilatticeSup`, `PaperLib.Order.boundedOrderOfSemilatticeSup`,
  `PaperLib.Order.latticeOfSemilatticeInf`, `PaperLib.Order.boundedOrderOfSemilatticeInf`.
- `PaperLib.Order.semilatticeSupOfExistsLUB`, `PaperLib.Order.latticeOfCovByFinite`,
  `PaperLib.Order.latticeOfCovByDualFinite`, `PaperLib.Order.latticeOfCovBy`,
  `PaperLib.Order.latticeOfCovByOfIsFiniteTypeNatGraded`.
- `PaperLib.Order.ForkFour`: 4-element fork poset failing local cover-joins at `⊥`.

## Main results

- `PaperLib.Order.sup_latticeOfSemilatticeSupLocallyFinite`,
  `PaperLib.Order.isGLB_inf_latticeOfSemilatticeSupLocallyFinite`,
  `PaperLib.Order.exists_isGLB_of_semilatticeSup_locallyFinite`,
  `PaperLib.Order.sup_latticeOfSemilatticeSup`,
  `PaperLib.Order.isGLB_inf_latticeOfSemilatticeSup`,
  `PaperLib.Order.exists_isGLB_of_semilatticeSup_finite`,
  `PaperLib.Order.inf_latticeOfSemilatticeInf`,
  `PaperLib.Order.isLUB_sup_latticeOfSemilatticeInf`,
  `PaperLib.Order.exists_isLUB_of_semilatticeInf_finite`.
- `PaperLib.Order.exists_isLUB_of_covBy_finite`, `PaperLib.Order.isLUB_sup_latticeOfCovByFinite`,
  `PaperLib.Order.isGLB_inf_latticeOfCovByFinite`, `PaperLib.Order.exists_isGLB_of_covBy_finite`.
- `PaperLib.Order.exists_isLUB_of_covBy`, `PaperLib.Order.isLUB_sup_latticeOfCovBy`,
  `PaperLib.Order.isGLB_inf_latticeOfCovBy`,
  `PaperLib.Order.exists_isLUB_of_covBy_of_isFiniteTypeNatGraded`,
  `PaperLib.OrderIso.exists_isLUB_iff`, `PaperLib.OrderIso.exists_covBy_join_iff`.
- `PaperLib.Order.ForkFour.bot_eq`, `PaperLib.Order.ForkFour.le_iff`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012.
* A. Björner, P. H. Edelman, G. M. Ziegler, *Hyperplane arrangements with a lattice of regions*,
  Discrete & Computational Geometry 5 (1990), 263–288, https://doi.org/10.1007/BF02187790.
-/

public section

open scoped Finset PaperLib.Order.GradedPoset

namespace PaperLib

namespace Order

/-! ### 1. Stanley's Semilattice-to-Lattice Completion (Prop. 3.3.1) -/

section SemilatticeCompletion

/-- **Stanley's semilattice completion (locally finite version)**: any join-semilattice `P` with
least element `⊥` and locally finite principal lower sets (`LocallyFiniteOrderBot P`) is a lattice
via `a ⊓ b = Finset.sup {c ≤ a | c ≤ b} id`. -/
@[expose, instance_reducible]
noncomputable def latticeOfSemilatticeSupLocallyFinite (P : Type*) [SemilatticeSup P] [OrderBot P]
    [LocallyFiniteOrderBot P] : Lattice P :=
  let _ : DecidableRel (· ≤ · : P → P → Prop) := Classical.decRel _
  { __ := ‹SemilatticeSup P›
    inf := fun a b ↦ ((Finset.Iic a).filter fun c ↦ c ≤ b).sup id
    inf_le_left := fun a b ↦ Finset.sup_le fun _ hc ↦
      Finset.mem_Iic.mp (Finset.mem_filter.mp hc).1
    inf_le_right := fun a b ↦ Finset.sup_le fun _ hc ↦
      (Finset.mem_filter.mp hc).2
    le_inf := fun _ _ _ hca hcb ↦ Finset.le_sup (f := id)
      (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hca, hcb⟩) }

/-- The join operation of `PaperLib.Order.latticeOfSemilatticeSupLocallyFinite` agrees
definitionally with the ambient `⊔`. -/
@[simp]
theorem sup_latticeOfSemilatticeSupLocallyFinite {P : Type*} [SemilatticeSup P] [OrderBot P]
    [LocallyFiniteOrderBot P] (a b : P) :
    @SemilatticeSup.sup P (latticeOfSemilatticeSupLocallyFinite P).toSemilatticeSup a b =
      a ⊔ b :=
  rfl

/-- The meet operation of `PaperLib.Order.latticeOfSemilatticeSupLocallyFinite` is the greatest
lower bound of `{a, b}`. -/
theorem isGLB_inf_latticeOfSemilatticeSupLocallyFinite {P : Type*} [SemilatticeSup P]
    [OrderBot P] [LocallyFiniteOrderBot P] (a b : P) :
    IsGLB ({a, b} : Set P)
      (@SemilatticeInf.inf P (latticeOfSemilatticeSupLocallyFinite P).toSemilatticeInf a b) := by
  let _ : Lattice P := latticeOfSemilatticeSupLocallyFinite P
  exact isGLB_pair

/-- Any join-semilattice with `⊥` and locally finite lower rays has all binary greatest lower
bounds. -/
theorem exists_isGLB_of_semilatticeSup_locallyFinite {P : Type*} [SemilatticeSup P] [OrderBot P]
    [LocallyFiniteOrderBot P] (a b : P) :
    ∃ w : P, IsGLB ({a, b} : Set P) w :=
  ⟨@SemilatticeInf.inf P (latticeOfSemilatticeSupLocallyFinite P).toSemilatticeInf a b,
    isGLB_inf_latticeOfSemilatticeSupLocallyFinite a b⟩

/-- **Stanley's semilattice completion (finite version, Prop. 3.3.1)**: every finite
join-semilattice with `⊥` is a lattice. -/
@[expose, instance_reducible]
noncomputable def latticeOfSemilatticeSup (P : Type*) [SemilatticeSup P] [OrderBot P] [Finite P] :
    Lattice P :=
  let _ : Fintype P := Fintype.ofFinite P
  let _ : DecidableRel (· ≤ · : P → P → Prop) := Classical.decRel _
  { __ := ‹SemilatticeSup P›
    inf := fun a b ↦ (Finset.univ.filter fun c : P ↦ c ≤ a ∧ c ≤ b).sup id
    inf_le_left := fun _ _ ↦ Finset.sup_le fun _ hc ↦ (Finset.mem_filter.mp hc).2.1
    inf_le_right := fun _ _ ↦ Finset.sup_le fun _ hc ↦ (Finset.mem_filter.mp hc).2.2
    le_inf := fun _ _ _ hca hcb ↦ Finset.le_sup (f := id)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca, hcb⟩) }

/-- The join operation of `PaperLib.Order.latticeOfSemilatticeSup` agrees definitionally with the
ambient `⊔`. -/
@[simp]
theorem sup_latticeOfSemilatticeSup {P : Type*} [SemilatticeSup P] [OrderBot P] [Finite P]
    (a b : P) :
    @SemilatticeSup.sup P (latticeOfSemilatticeSup P).toSemilatticeSup a b = a ⊔ b :=
  rfl

/-- The meet operation of `PaperLib.Order.latticeOfSemilatticeSup` is the greatest lower bound of
`{a, b}`. -/
theorem isGLB_inf_latticeOfSemilatticeSup {P : Type*} [SemilatticeSup P] [OrderBot P] [Finite P]
    (a b : P) :
    IsGLB ({a, b} : Set P)
      (@SemilatticeInf.inf P (latticeOfSemilatticeSup P).toSemilatticeInf a b) := by
  let _ : Lattice P := latticeOfSemilatticeSup P
  exact isGLB_pair

/-- Every finite join-semilattice with `⊥` has all binary greatest lower bounds. -/
theorem exists_isGLB_of_semilatticeSup_finite {P : Type*} [SemilatticeSup P] [OrderBot P]
    [Finite P] (a b : P) :
    ∃ w : P, IsGLB ({a, b} : Set P) w :=
  ⟨@SemilatticeInf.inf P (latticeOfSemilatticeSup P).toSemilatticeInf a b,
    isGLB_inf_latticeOfSemilatticeSup a b⟩

/-- Every finite join-semilattice with `⊥` is a bounded order with `⊤ = Finset.univ.sup id`. -/
@[expose, instance_reducible]
noncomputable def boundedOrderOfSemilatticeSup (P : Type*) [SemilatticeSup P] [OrderBot P]
    [Finite P] : BoundedOrder P :=
  let _ : Fintype P := Fintype.ofFinite P
  { __ := ‹OrderBot P›
    top := Finset.univ.sup id
    le_top := fun x ↦ Finset.le_sup (f := id) (Finset.mem_univ x) }

/-- Dual of Stanley's semilattice completion: every finite meet-semilattice with `⊤` is a lattice.
-/
@[expose, instance_reducible]
noncomputable def latticeOfSemilatticeInf (P : Type*) [SemilatticeInf P] [OrderTop P] [Finite P] :
    Lattice P :=
  let _ : Fintype P := Fintype.ofFinite P
  let _ : DecidableRel (· ≤ · : P → P → Prop) := Classical.decRel _
  { __ := ‹SemilatticeInf P›
    sup := fun a b ↦ (Finset.univ.filter fun c : P ↦ a ≤ c ∧ b ≤ c).inf id
    le_sup_left := fun _ _ ↦ Finset.le_inf fun _ hc ↦ (Finset.mem_filter.mp hc).2.1
    le_sup_right := fun _ _ ↦ Finset.le_inf fun _ hc ↦ (Finset.mem_filter.mp hc).2.2
    sup_le := fun _ _ _ hac hbc ↦ Finset.inf_le (f := id)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac, hbc⟩) }

/-- The meet operation of `PaperLib.Order.latticeOfSemilatticeInf` agrees definitionally with the
ambient `⊓`. -/
@[simp]
theorem inf_latticeOfSemilatticeInf {P : Type*} [SemilatticeInf P] [OrderTop P] [Finite P]
    (a b : P) :
    @SemilatticeInf.inf P (latticeOfSemilatticeInf P).toSemilatticeInf a b = a ⊓ b :=
  rfl

/-- The join operation of `PaperLib.Order.latticeOfSemilatticeInf` is the least upper bound of
`{a, b}`. -/
theorem isLUB_sup_latticeOfSemilatticeInf {P : Type*} [SemilatticeInf P] [OrderTop P] [Finite P]
    (a b : P) :
    IsLUB ({a, b} : Set P)
      (@SemilatticeSup.sup P (latticeOfSemilatticeInf P).toSemilatticeSup a b) := by
  let _ : Lattice P := latticeOfSemilatticeInf P
  exact isLUB_pair

/-- Every finite meet-semilattice with `⊤` has all binary least upper bounds. -/
theorem exists_isLUB_of_semilatticeInf_finite {P : Type*} [SemilatticeInf P] [OrderTop P]
    [Finite P] (a b : P) :
    ∃ w : P, IsLUB ({a, b} : Set P) w :=
  ⟨@SemilatticeSup.sup P (latticeOfSemilatticeInf P).toSemilatticeSup a b,
    isLUB_sup_latticeOfSemilatticeInf a b⟩

/-- Every finite meet-semilattice with `⊤` is a bounded order with `⊥ = Finset.univ.inf id`. -/
@[expose, instance_reducible]
noncomputable def boundedOrderOfSemilatticeInf (P : Type*) [SemilatticeInf P] [OrderTop P]
    [Finite P] : BoundedOrder P :=
  let _ : Fintype P := Fintype.ofFinite P
  { __ := ‹OrderTop P›
    bot := Finset.univ.inf id
    bot_le := fun x ↦ Finset.inf_le (f := id) (Finset.mem_univ x) }

end SemilatticeCompletion

/-! ### 2. Finite Björner–Edelman–Ziegler (BEZ) Lemma -/

section FiniteBEZ

private lemma exists_covBy_le_of_lt_finite {P : Type*} [PartialOrder P] [Finite P]
    {a b : P} (hab : a < b) : ∃ c : P, a ⋖ c ∧ c ≤ b := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  obtain ⟨c, hc, hcmin⟩ := (Finset.univ.filter fun w : P ↦ a < w ∧ w ≤ b).exists_minimal
    ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, le_rfl⟩⟩
  obtain ⟨hac, hcb⟩ := (Finset.mem_filter.mp hc).2
  exact ⟨c, ⟨hac, fun w haw hwc ↦ hwc.not_ge
    (hcmin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haw, hwc.le.trans hcb⟩) hwc.le)⟩, hcb⟩

private lemma isLUB_pair_of_le_left {P : Type*} [PartialOrder P] {x y : P} (h : x ≤ y) :
    IsLUB ({x, y} : Set P) y := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ht (Set.mem_insert_of_mem _ rfl)⟩
  rcases ht with rfl | rfl
  · exact h
  · exact le_rfl

private lemma isLUB_pair_of_le_right {P : Type*} [PartialOrder P] {x y : P} (h : y ≤ x) :
    IsLUB ({x, y} : Set P) x := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ht (Set.mem_insert _ _)⟩
  rcases ht with rfl | rfl
  · exact le_rfl
  · exact h

private lemma isLUB_trans_step {P : Type*} [PartialOrder P] {x y x₁ y₁ w₁ u v : P}
    (hx₁ : x₁ ≤ x) (hy₁ : y₁ ≤ y) (hw₁ : IsLUB ({x₁, y₁} : Set P) w₁)
    (hu : IsLUB ({x, w₁} : Set P) u) (hv : IsLUB ({u, y} : Set P) v) :
    IsLUB ({x, y} : Set P) v := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases ht with rfl | rfl
    · exact (hu.1 (Set.mem_insert _ _)).trans (hv.1 (Set.mem_insert _ _))
    · exact hv.1 (Set.mem_insert_of_mem _ rfl)
  · have hxt : x ≤ t := ht (Set.mem_insert x {y})
    have hyt : y ≤ t := ht (Set.mem_insert_of_mem x rfl)
    have hw₁t : w₁ ≤ t := hw₁.2 fun a ha ↦ by
      rcases ha with rfl | rfl
      · exact hx₁.trans hxt
      · exact hy₁.trans hyt
    have hut : u ≤ t := hu.2 fun a ha ↦ by
      rcases ha with rfl | rfl
      · exact hxt
      · exact hw₁t
    exact hv.2 fun a ha ↦ by
      rcases ha with rfl | rfl
      · exact hut
      · exact hyt

/-- **Finite BEZ Lemma** (Björner–Edelman–Ziegler Lemma 2.1): in a finite partial order `P` with
`⊥`, if any two elements covering a common element `z` have a least upper bound, then every pair of
elements `{x, y}` has a least upper bound. -/
theorem exists_isLUB_of_covBy_finite {P : Type*} [PartialOrder P] [OrderBot P] [Finite P]
    (hcov : ∀ x y z : P, z ⋖ x → z ⋖ y → ∃ w : P, IsLUB ({x, y} : Set P) w)
    (x y : P) :
    ∃ w : P, IsLUB ({x, y} : Set P) w := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  suffices h : ∀ n (z a b : P), (Finset.univ.filter fun c : P ↦ z ≤ c).card = n →
      z ≤ a → z ≤ b → ∃ w : P, IsLUB ({a, b} : Set P) w from
    h _ (⊥ : P) x y rfl bot_le bot_le
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z a b hn hza hzb
    rcases hza.eq_or_lt with rfl | hza_lt
    · exact ⟨b, isLUB_pair_of_le_left hzb⟩
    rcases hzb.eq_or_lt with rfl | hzb_lt
    · exact ⟨a, isLUB_pair_of_le_right hza_lt.le⟩
    obtain ⟨a₁, hza₁, ha₁a⟩ := exists_covBy_le_of_lt_finite hza_lt
    obtain ⟨b₁, hzb₁, hb₁b⟩ := exists_covBy_le_of_lt_finite hzb_lt
    obtain ⟨w₁, hw₁⟩ := hcov a₁ b₁ z hza₁ hzb₁
    have hlt_a : (Finset.univ.filter fun c : P ↦ a₁ ≤ c).card < n := by
      rw [← hn]
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset fun c hc ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hza₁.le.trans (Finset.mem_filter.mp hc).2⟩]
      exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩,
        fun hz ↦ hza₁.lt.not_ge (Finset.mem_filter.mp hz).2⟩
    have hlt_b : (Finset.univ.filter fun c : P ↦ b₁ ≤ c).card < n := by
      rw [← hn]
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset fun c hc ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hzb₁.le.trans (Finset.mem_filter.mp hc).2⟩]
      exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩,
        fun hz ↦ hzb₁.lt.not_ge (Finset.mem_filter.mp hz).2⟩
    have ha₁w₁ : a₁ ≤ w₁ := hw₁.1 (Set.mem_insert a₁ {b₁})
    have hb₁w₁ : b₁ ≤ w₁ := hw₁.1 (Set.mem_insert_of_mem a₁ rfl)
    obtain ⟨u, hu⟩ := ih _ hlt_a a₁ a w₁ rfl ha₁a ha₁w₁
    have hb₁u : b₁ ≤ u := hb₁w₁.trans (hu.1 (Set.mem_insert_of_mem a rfl))
    obtain ⟨v, hv⟩ := ih _ hlt_b b₁ u b rfl hb₁u hb₁b
    exact ⟨v, isLUB_trans_step ha₁a hb₁b hw₁ hu hv⟩

/-- Join-semilattice structure on a partial order in which every pair admits a least upper bound.
-/
@[expose, instance_reducible]
noncomputable def semilatticeSupOfExistsLUB {P : Type*} [PartialOrder P]
    (hlub : ∀ x y : P, ∃ w : P, IsLUB ({x, y} : Set P) w) : SemilatticeSup P where
  sup x y := (hlub x y).choose
  le_sup_left x y := (hlub x y).choose_spec.1 (Set.mem_insert x {y})
  le_sup_right x y := (hlub x y).choose_spec.1 (Set.mem_insert_of_mem x rfl)
  sup_le x y _ hxz hyz := (hlub x y).choose_spec.2 fun _ ha ↦ by
    rcases ha with rfl | rfl
    · exact hxz
    · exact hyz

/-- Lattice structure on a finite partial order with `⊥` satisfying the local cover-join
hypothesis of the finite BEZ lemma. -/
@[expose, instance_reducible]
noncomputable def latticeOfCovByFinite (P : Type*) [PartialOrder P] [OrderBot P] [Finite P]
    (hcov : ∀ x y z : P, z ⋖ x → z ⋖ y → ∃ w : P, IsLUB ({x, y} : Set P) w) : Lattice P :=
  @latticeOfSemilatticeSup P (semilatticeSupOfExistsLUB (exists_isLUB_of_covBy_finite hcov))
    ‹OrderBot P› ‹Finite P›

/-- The join operation of `PaperLib.Order.latticeOfCovByFinite` is the least upper bound of
`{a, b}`. -/
theorem isLUB_sup_latticeOfCovByFinite {P : Type*} [PartialOrder P] [OrderBot P] [Finite P]
    (hcov : ∀ x y z : P, z ⋖ x → z ⋖ y → ∃ w : P, IsLUB ({x, y} : Set P) w) (a b : P) :
    IsLUB ({a, b} : Set P)
      (@SemilatticeSup.sup P (latticeOfCovByFinite P hcov).toSemilatticeSup a b) := by
  let _ : Lattice P := latticeOfCovByFinite P hcov
  exact isLUB_pair

/-- The meet operation of `PaperLib.Order.latticeOfCovByFinite` is the greatest lower bound of
`{a, b}`. -/
theorem isGLB_inf_latticeOfCovByFinite {P : Type*} [PartialOrder P] [OrderBot P] [Finite P]
    (hcov : ∀ x y z : P, z ⋖ x → z ⋖ y → ∃ w : P, IsLUB ({x, y} : Set P) w) (a b : P) :
    IsGLB ({a, b} : Set P)
      (@SemilatticeInf.inf P (latticeOfCovByFinite P hcov).toSemilatticeInf a b) := by
  let _ : Lattice P := latticeOfCovByFinite P hcov
  exact isGLB_pair

/-- **Dual finite BEZ Lemma**: in a finite partial order `P` with `⊤`, if any two elements covered
by a common element `z` have a greatest lower bound, then every pair of elements `{x, y}` has a
greatest lower bound. -/
theorem exists_isGLB_of_covBy_finite {P : Type*} [PartialOrder P] [OrderTop P] [Finite P]
    (hcov : ∀ x y z : P, x ⋖ z → y ⋖ z → ∃ w : P, IsGLB ({x, y} : Set P) w)
    (x y : P) :
    ∃ w : P, IsGLB ({x, y} : Set P) w := by
  have hcovDual : ∀ a b c : Pᵒᵈ, c ⋖ a → c ⋖ b → ∃ w : Pᵒᵈ, IsLUB ({a, b} : Set Pᵒᵈ) w := by
    intro a b c hca hcb
    obtain ⟨w, hw⟩ := hcov (OrderDual.ofDual a) (OrderDual.ofDual b) (OrderDual.ofDual c)
      (ofDual_covBy_ofDual_iff.mpr hca) (ofDual_covBy_ofDual_iff.mpr hcb)
    refine ⟨OrderDual.toDual w, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rcases ht with rfl | rfl
      · exact hw.1 (Set.mem_insert _ _)
      · exact hw.1 (Set.mem_insert_of_mem _ rfl)
    · exact hw.2 fun s hs ↦ by
        rcases hs with rfl | rfl
        · exact ht (Set.mem_insert _ _)
        · exact ht (Set.mem_insert_of_mem _ rfl)
  obtain ⟨w, hw⟩ := exists_isLUB_of_covBy_finite hcovDual (OrderDual.toDual x) (OrderDual.toDual y)
  refine ⟨OrderDual.ofDual w, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases ht with rfl | rfl
    · exact hw.1 (Set.mem_insert _ _)
    · exact hw.1 (Set.mem_insert_of_mem _ rfl)
  · exact hw.2 fun s hs ↦ by
      rcases hs with rfl | rfl
      · exact ht (Set.mem_insert _ _)
      · exact ht (Set.mem_insert_of_mem _ rfl)

/-- Dual lattice structure on a finite partial order with `⊤` satisfying the local cover-meet
hypothesis. -/
@[expose, instance_reducible]
noncomputable def latticeOfCovByDualFinite (P : Type*) [PartialOrder P] [OrderTop P] [Finite P]
    (hcov : ∀ x y z : P, x ⋖ z → y ⋖ z → ∃ w : P, IsGLB ({x, y} : Set P) w) : Lattice P :=
  let sInf : SemilatticeInf P :=
    { inf := fun x y ↦ (exists_isGLB_of_covBy_finite hcov x y).choose
      inf_le_left := fun x y ↦
        (exists_isGLB_of_covBy_finite hcov x y).choose_spec.1 (Set.mem_insert x {y})
      inf_le_right := fun x y ↦
        (exists_isGLB_of_covBy_finite hcov x y).choose_spec.1 (Set.mem_insert_of_mem x rfl)
      le_inf := fun z x y hzx hzy ↦
        (exists_isGLB_of_covBy_finite hcov x y).choose_spec.2 fun a ha ↦ by
          rcases ha with rfl | rfl
          · exact hzx
          · exact hzy }
  @latticeOfSemilatticeInf P sInf ‹OrderTop P› ‹Finite P›

end FiniteBEZ

/-! ### 3. Locally Finite / Infinite BEZ Lemma and `OrderIso` Transport -/

section InfiniteBEZ

private lemma exists_isLUB_Iic_of_covBy {P : Type*} [PartialOrder P] [OrderBot P]
    (hcov : ∀ x y z : P, z ⋖ x → z ⋖ y → ∃ w : P, IsLUB ({x, y} : Set P) w)
    (u : P) [Finite (Set.Iic u)] :
    ∀ x y : Set.Iic u, ∃ w : Set.Iic u, IsLUB ({x, y} : Set (Set.Iic u)) w := by
  let f : Set.Iic u ↪o P := OrderEmbedding.subtype (· ∈ Set.Iic u)
  have hf : (Set.range f).OrdConnected := by
    rw [OrderEmbedding.coe_subtype, Subtype.range_coe]
    exact Set.ordConnected_Iic
  have hcov_u : ∀ x y z : Set.Iic u, z ⋖ x → z ⋖ y →
      ∃ w : Set.Iic u, IsLUB ({x, y} : Set (Set.Iic u)) w := by
    intro x y z hzx hzy
    obtain ⟨w, hw⟩ := hcov x.1 y.1 z.1 (_root_.CovBy.image f hzx hf) (_root_.CovBy.image f hzy hf)
    have hwu : w ≤ u := hw.2 fun a ha ↦ by
      rcases ha with rfl | rfl
      · exact x.2
      · exact y.2
    refine ⟨⟨w, hwu⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rcases ht with rfl | rfl
      · exact hw.1 (Set.mem_insert _ _)
      · exact hw.1 (Set.mem_insert_of_mem _ rfl)
    · exact hw.2 fun a ha ↦ by
        rcases ha with rfl | rfl
        · exact ht (Set.mem_insert x {y})
        · exact ht (Set.mem_insert_of_mem x rfl)
  exact exists_isLUB_of_covBy_finite hcov_u

/-- **Locally finite / infinite BEZ Lemma**: in an upward-directed locally finite partial order `P`
with `⊥`, if any two elements covering a common element have a least upper bound, then every pair
of elements has a least upper bound. -/
theorem exists_isLUB_of_covBy {P : Type*} [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P]
    (hdir : ∀ x y : P, ∃ u : P, x ≤ u ∧ y ≤ u)
    (hcov : ∀ x y z : P, z ⋖ x → z ⋖ y → ∃ w : P, IsLUB ({x, y} : Set P) w)
    (x y : P) :
    ∃ w : P, IsLUB ({x, y} : Set P) w := by
  obtain ⟨u, hxu, hyu⟩ := hdir x y
  obtain ⟨v, hv⟩ := exists_isLUB_Iic_of_covBy hcov u ⟨x, hxu⟩ ⟨y, hyu⟩
  refine ⟨v.1, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases ht with rfl | rfl
    · exact hv.1 (Set.mem_insert _ _)
    · exact hv.1 (Set.mem_insert_of_mem _ rfl)
  · have hxt : x ≤ t := ht (Set.mem_insert x {y})
    have hyt : y ≤ t := ht (Set.mem_insert_of_mem x rfl)
    obtain ⟨M, huM, htM⟩ := hdir u t
    obtain ⟨vM, hvM⟩ :=
      exists_isLUB_Iic_of_covBy hcov M ⟨x, hxu.trans huM⟩ ⟨y, hyu.trans huM⟩
    have hvMu : vM ≤ ⟨u, huM⟩ := hvM.2 fun a ha ↦ by
      rcases ha with rfl | rfl
      · exact hxu
      · exact hyu
    have hv_le_vM : v ≤ ⟨vM.1, hvMu⟩ := hv.2 fun a ha ↦ by
      rcases ha with rfl | rfl
      · exact hvM.1 (Set.mem_insert _ _)
      · exact hvM.1 (Set.mem_insert_of_mem _ rfl)
    have hvM_le_t : vM ≤ ⟨t, htM⟩ := hvM.2 fun a ha ↦ by
      rcases ha with rfl | rfl
      · exact hxt
      · exact hyt
    exact (Subtype.coe_le_coe.mpr hv_le_vM).trans (Subtype.coe_le_coe.mpr hvM_le_t)

/-- Lattice structure on an upward-directed locally finite partial order with `⊥` satisfying the
local cover-join hypothesis. -/
@[expose, instance_reducible]
noncomputable def latticeOfCovBy (P : Type*) [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P]
    (hdir : ∀ x y : P, ∃ u : P, x ≤ u ∧ y ≤ u)
    (hcov : ∀ x y z : P, z ⋖ x → z ⋖ y → ∃ w : P, IsLUB ({x, y} : Set P) w) : Lattice P :=
  @latticeOfSemilatticeSupLocallyFinite P
    (semilatticeSupOfExistsLUB (exists_isLUB_of_covBy hdir hcov)) ‹OrderBot P› inferInstance

/-- The join operation of `PaperLib.Order.latticeOfCovBy` is the least upper bound of `{a, b}`. -/
theorem isLUB_sup_latticeOfCovBy {P : Type*} [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P]
    (hdir : ∀ x y : P, ∃ u : P, x ≤ u ∧ y ≤ u)
    (hcov : ∀ x y z : P, z ⋖ x → z ⋖ y → ∃ w : P, IsLUB ({x, y} : Set P) w) (a b : P) :
    IsLUB ({a, b} : Set P)
      (@SemilatticeSup.sup P (latticeOfCovBy P hdir hcov).toSemilatticeSup a b) := by
  let _ : Lattice P := latticeOfCovBy P hdir hcov
  exact isLUB_pair

/-- The meet operation of `PaperLib.Order.latticeOfCovBy` is the greatest lower bound of `{a, b}`.
-/
theorem isGLB_inf_latticeOfCovBy {P : Type*} [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P]
    (hdir : ∀ x y : P, ∃ u : P, x ≤ u ∧ y ≤ u)
    (hcov : ∀ x y z : P, z ⋖ x → z ⋖ y → ∃ w : P, IsLUB ({x, y} : Set P) w) (a b : P) :
    IsGLB ({a, b} : Set P)
      (@SemilatticeInf.inf P (latticeOfCovBy P hdir hcov).toSemilatticeInf a b) := by
  let _ : Lattice P := latticeOfCovBy P hdir hcov
  exact isGLB_pair

/-- Finite-type $\mathbb{N}$-graded BEZ lemma: in an upward-directed finite-type
$\mathbb{N}$-graded poset `P`, local cover-joins imply all binary least upper bounds. -/
theorem exists_isLUB_of_covBy_of_isFiniteTypeNatGraded {P : Type*} [PartialOrder P] [OrderBot P]
    [IsFiniteTypeNatGraded P] (hdir : ∀ x y : P, ∃ u : P, x ≤ u ∧ y ≤ u)
    (hcov : ∀ x y z : P, z ⋖ x → z ⋖ y → ∃ w : P, IsLUB ({x, y} : Set P) w)
    (x y : P) :
    ∃ w : P, IsLUB ({x, y} : Set P) w :=
  let _ : LocallyFiniteOrder P := locallyFiniteOrderOfFiniteTypeNatGraded P
  exists_isLUB_of_covBy hdir hcov x y

/-- Lattice structure on an upward-directed finite-type $\mathbb{N}$-graded poset satisfying the
local cover-join hypothesis. -/
@[expose, instance_reducible]
noncomputable def latticeOfCovByOfIsFiniteTypeNatGraded (P : Type*) [PartialOrder P] [OrderBot P]
    [IsFiniteTypeNatGraded P] (hdir : ∀ x y : P, ∃ u : P, x ≤ u ∧ y ≤ u)
    (hcov : ∀ x y z : P, z ⋖ x → z ⋖ y → ∃ w : P, IsLUB ({x, y} : Set P) w) : Lattice P :=
  let _ : LocallyFiniteOrder P := locallyFiniteOrderOfFiniteTypeNatGraded P
  latticeOfCovBy P hdir hcov

end InfiniteBEZ

end Order

namespace OrderIso

private lemma exists_isLUB_of_orderIso {A B : Type*} [PartialOrder A] [PartialOrder B]
    (φ : A ≃o B) (h : ∀ x y : A, ∃ w : A, IsLUB ({x, y} : Set A) w) :
    ∀ x y : B, ∃ w : B, IsLUB ({x, y} : Set B) w := by
  intro x y
  obtain ⟨w, hw⟩ := h (φ.symm x) (φ.symm y)
  refine ⟨φ w, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases ht with rfl | rfl
    · simpa using φ.monotone (hw.1 (Set.mem_insert _ _))
    · simpa using φ.monotone (hw.1 (Set.mem_insert_of_mem _ rfl))
  · rw [← φ.apply_symm_apply t]
    exact φ.monotone (hw.2 fun a ha ↦ by
      rcases ha with rfl | rfl
      · exact φ.symm.monotone (ht (Set.mem_insert x {y}))
      · exact φ.symm.monotone (ht (Set.mem_insert_of_mem x rfl)))

/-- Existence of binary least upper bounds is preserved and reflected by order isomorphisms. -/
theorem exists_isLUB_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    (∀ x y : P, ∃ w : P, IsLUB ({x, y} : Set P) w) ↔
      (∀ x y : Q, ∃ w : Q, IsLUB ({x, y} : Set Q) w) :=
  ⟨exists_isLUB_of_orderIso e, exists_isLUB_of_orderIso e.symm⟩

private lemma exists_covBy_join_of_orderIso {A B : Type*} [PartialOrder A] [PartialOrder B]
    (φ : A ≃o B) (h : ∀ x y z : A, z ⋖ x → z ⋖ y → ∃ w : A, IsLUB ({x, y} : Set A) w) :
    ∀ x y z : B, z ⋖ x → z ⋖ y → ∃ w : B, IsLUB ({x, y} : Set B) w := by
  intro x y z hzx hzy
  obtain ⟨w, hw⟩ := h (φ.symm x) (φ.symm y) (φ.symm z)
    ((apply_covBy_apply_iff φ.symm).mpr hzx) ((apply_covBy_apply_iff φ.symm).mpr hzy)
  refine ⟨φ w, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases ht with rfl | rfl
    · simpa using φ.monotone (hw.1 (Set.mem_insert _ _))
    · simpa using φ.monotone (hw.1 (Set.mem_insert_of_mem _ rfl))
  · rw [← φ.apply_symm_apply t]
    exact φ.monotone (hw.2 fun a ha ↦ by
      rcases ha with rfl | rfl
      · exact φ.symm.monotone (ht (Set.mem_insert x {y}))
      · exact φ.symm.monotone (ht (Set.mem_insert_of_mem x rfl)))

/-- The BEZ local cover-join hypothesis is preserved and reflected by order isomorphisms. -/
theorem exists_covBy_join_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    (∀ x y z : P, z ⋖ x → z ⋖ y → ∃ w : P, IsLUB ({x, y} : Set P) w) ↔
      (∀ x y z : Q, z ⋖ x → z ⋖ y → ∃ w : Q, IsLUB ({x, y} : Set Q) w) :=
  ⟨exists_covBy_join_of_orderIso e, exists_covBy_join_of_orderIso e.symm⟩

end OrderIso

namespace Order

/-! ### 4. Concrete Positive and Negative BEZ Witnesses -/

section Witnesses

/-- A concrete 4-element poset (`bot` below three pairwise incomparable atoms `a`, `b`, `c`)
witnessing failure of the BEZ local cover-join hypothesis at `⊥`. -/
inductive ForkFour : Type
  /-- Least element `⊥`. -/
  | bot : ForkFour
  /-- First atom `a`. -/
  | a : ForkFour
  /-- Second atom `b`. -/
  | b : ForkFour
  /-- Third atom `c`. -/
  | c : ForkFour

namespace ForkFour

/-- Computable decidable equality on `PaperLib.Order.ForkFour`. -/
instance : DecidableEq ForkFour
  | .bot, .bot | .a, .a | .b, .b | .c, .c => isTrue rfl
  | .bot, .a | .bot, .b | .bot, .c
  | .a, .bot | .a, .b | .a, .c
  | .b, .bot | .b, .a | .b, .c
  | .c, .bot | .c, .a | .c, .b => isFalse fun h ↦ nomatch h

instance instPartialOrder : PartialOrder ForkFour where
  le x y := x = .bot ∨ x = y
  le_refl _ := Or.inr rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | rfl
    · exact Or.inl rfl
    · exact hyz
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | rfl
    · rcases hyx with rfl | h
      · rfl
      · exact h.symm
    · rfl

instance : OrderBot ForkFour where
  bot := .bot
  bot_le _ := Or.inl rfl

instance : Fintype ForkFour where
  elems := {.bot, .a, .b, .c}
  complete x := by cases x <;> decide

instance : DecidableRel (· ≤ · : ForkFour → ForkFour → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x = .bot ∨ x = y))

instance : DecidableRel (· < · : ForkFour → ForkFour → Prop) :=
  fun _ _ ↦ instDecidableAnd

/-- `⊥` in `ForkFour` is definitionally `ForkFour.bot`. -/
@[simp]
theorem bot_eq : (⊥ : ForkFour) = ForkFour.bot := rfl

/-- Characterization of `≤` on `PaperLib.Order.ForkFour`. -/
@[simp]
theorem le_iff {x y : ForkFour} : x ≤ y ↔ x = .bot ∨ x = y := Iff.rfl

end ForkFour

/- Concrete positive and negative BEZ witnesses:
- On `ModularM (Fin 3)`, `latticeOfCovByFinite` recovers the lattice operations of
  `ModularM (Fin 3)`.
- On `Fin 2 → ℕ`, `latticeOfCovByOfIsFiniteTypeNatGraded` recovers coordinatewise `sup` and `inf`.
- On the 4-element poset `PaperLib.Order.ForkFour`, `⊥ ⋖ a` and `⊥ ⋖ b`, yet `{a, b}` has no least
  upper bound, so no lattice structure extends its partial order. -/
private theorem bez_witnesses :
    (∃ hcov : ∀ x y z : _root_.ModularM (Fin 3),
        z ⋖ x → z ⋖ y → ∃ w : _root_.ModularM (Fin 3),
          IsLUB ({x, y} : Set (_root_.ModularM (Fin 3))) w,
      ∀ x y : _root_.ModularM (Fin 3),
        @SemilatticeSup.sup _
          (latticeOfCovByFinite (_root_.ModularM (Fin 3)) hcov).toSemilatticeSup x y = x ⊔ y ∧
        @SemilatticeInf.inf _
          (latticeOfCovByFinite (_root_.ModularM (Fin 3)) hcov).toSemilatticeInf x y = x ⊓ y) ∧
      (∃ (hdir : ∀ x y : Fin 2 → ℕ, ∃ u : Fin 2 → ℕ, x ≤ u ∧ y ≤ u)
        (hcov : ∀ x y z : Fin 2 → ℕ,
          z ⋖ x → z ⋖ y → ∃ w : Fin 2 → ℕ, IsLUB ({x, y} : Set (Fin 2 → ℕ)) w),
        ∀ x y : Fin 2 → ℕ,
          @SemilatticeSup.sup _
            (latticeOfCovByOfIsFiniteTypeNatGraded (Fin 2 → ℕ) hdir hcov).toSemilatticeSup x y =
            x ⊔ y ∧
          @SemilatticeInf.inf _
            (latticeOfCovByOfIsFiniteTypeNatGraded (Fin 2 → ℕ) hdir hcov).toSemilatticeInf x y =
            x ⊓ y) ∧
      (Fintype.card ForkFour = 4 ∧
        (⊥ : ForkFour) ⋖ .a ∧ (⊥ : ForkFour) ⋖ .b ∧
        (¬ ∃ w : ForkFour, IsLUB ({ForkFour.a, ForkFour.b} : Set ForkFour) w) ∧
        ∀ L : Lattice ForkFour, L.toPartialOrder ≠ ForkFour.instPartialOrder) := by
  have hM : ∀ x y z : _root_.ModularM (Fin 3),
      z ⋖ x → z ⋖ y → ∃ w : _root_.ModularM (Fin 3),
        IsLUB ({x, y} : Set (_root_.ModularM (Fin 3))) w :=
    fun x y _ _ _ ↦ ⟨x ⊔ y, isLUB_pair⟩
  have hFdir : ∀ x y : Fin 2 → ℕ, ∃ u : Fin 2 → ℕ, x ≤ u ∧ y ≤ u :=
    fun x y ↦ ⟨x ⊔ y, le_sup_left, le_sup_right⟩
  have hFcov : ∀ x y z : Fin 2 → ℕ,
      z ⋖ x → z ⋖ y → ∃ w : Fin 2 → ℕ, IsLUB ({x, y} : Set (Fin 2 → ℕ)) w :=
    fun x y _ _ _ ↦ ⟨x ⊔ y, isLUB_pair⟩
  refine ⟨⟨hM, fun x y ↦ ⟨?_, ?_⟩⟩, ⟨hFdir, hFcov, fun x y ↦ ⟨?_, ?_⟩⟩, ?_⟩
  · exact (isLUB_sup_latticeOfCovByFinite hM x y).unique isLUB_pair
  · exact (isGLB_inf_latticeOfCovByFinite hM x y).unique isGLB_pair
  · exact (isLUB_pair (a := x) (b := y)).unique
      (@isLUB_pair (Fin 2 → ℕ)
        (latticeOfCovByOfIsFiniteTypeNatGraded (Fin 2 → ℕ) hFdir hFcov).toSemilatticeSup
        x y) |>.symm
  · exact (isGLB_pair (a := x) (b := y)).unique
      (@isGLB_pair (Fin 2 → ℕ)
        (latticeOfCovByOfIsFiniteTypeNatGraded (Fin 2 → ℕ) hFdir hFcov).toSemilatticeInf
        x y) |>.symm
  · have hbot_a : (⊥ : ForkFour) ⋖ .a :=
      ⟨by decide, fun z h1 h2 ↦ by cases z <;> revert h1 h2 <;> decide⟩
    have hbot_b : (⊥ : ForkFour) ⋖ .b :=
      ⟨by decide, fun z h1 h2 ↦ by cases z <;> revert h1 h2 <;> decide⟩
    have hnolub : ¬ ∃ w : ForkFour, IsLUB ({ForkFour.a, ForkFour.b} : Set ForkFour) w := by
      rintro ⟨w, hw⟩
      have ha : ForkFour.a ≤ w := hw.1 (Set.mem_insert ForkFour.a {ForkFour.b})
      have hb : ForkFour.b ≤ w := hw.1 (Set.mem_insert_of_mem ForkFour.a rfl)
      cases w <;> revert ha hb <;> decide
    refine ⟨rfl, hbot_a, hbot_b, hnolub, fun L heq ↦
      hnolub ⟨@SemilatticeSup.sup _ L.toSemilatticeSup .a .b, ?_⟩⟩
    have hL : @IsLUB ForkFour L.toPartialOrder.toLE ({ForkFour.a, ForkFour.b} : Set ForkFour)
        (@SemilatticeSup.sup ForkFour L.toSemilatticeSup .a .b) :=
      @isLUB_pair ForkFour L.toSemilatticeSup .a .b
    rwa [heq] at hL

end Witnesses

end Order

end PaperLib
