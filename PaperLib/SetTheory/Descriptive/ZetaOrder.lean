/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Descriptive.EOne

/-!
# Borel $\zeta$-Orders for Aperiodic Hyperfinite Borel Equivalence Relations

This module formalizes Borel $\zeta$-orders (`Descriptive.IsBorelZetaOrder`) on top of
`PaperLib.SetTheory.Descriptive.EOne` (`Setoid.IsAperiodic`) together with their order-theoretic
characterization and consequences (strict total order on each class, `LinearOrder` and `OrderIso`
to $\mathbb{Z}$, unboundedness, immediate successors and predecessors, finite intervals, and
infinite upper and lower rays), and proves the **Dougherty–Jackson–Kechris Borel $\zeta$-ordering
theorem** unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
every aperiodic hyperfinite Borel equivalence relation $E$ on a standard Borel space $X$ admits a
Borel subrelation $\prec$ refining $E$ whose restriction to each $E$-class has order type $\zeta$.

The construction proceeds directly from a finite Borel exhaustion $\{F_n\}_{n \in \mathbb{N}}$ of
$E$ (prepended with $F_0 = \bot$):
1. Define the canonical $F_n$-class minima $m_n(x) = \mathrm{borelMin}(\{z \mid F_n(x, z)\})$,
   which are Borel measurable by countable-section Lusin–Novikov projection.
2. Define the raw Borel linear order $\prec_0$ on each $E$-class by comparing $m_n(x)$ and $m_n(y)$
   at the unique stage $n$ where $(x, y) \in F_{n+1} \setminus F_n$. On each $E$-class, $\prec_0$
   is a strict linear order with finite intervals, hence of order type $\omega$, $\omega^*$, or
   $\zeta$ (since $E$ is aperiodic).
3. Partition $X$ into three $E$-invariant Borel pieces $X_\omega$, $X_{\omega^*}$, and $X_\zeta$
   according to whether the $E$-class has a $\prec_0$-minimum, a $\prec_0$-maximum, or neither.
4. On $X_\omega$ and $X_{\omega^*}$, fold the $\mathbb{N}$-indexing into $\mathbb{Z}$ via the
   alternating bijection $2q \mapsto q$, $2q + 1 \mapsto -(q + 1)$, which is Borel since level sets
   of finite section cardinalities are Borel via `Descriptive.orderedSectionTupleSet` and
   countable-section Lusin–Novikov projection; on $X_\zeta$, retain $\prec_0$.

## Main definitions

- `Descriptive.IsBorelZetaOrder`: predicate for a Borel subrelation of `E` restricting to a
  $(\mathbb{Z}, <)$-isomorphic order on every `E`-equivalence class.
- `Descriptive.IsBorelZetaOrder.classLinearOrder`: canonical `LinearOrder` induced on each
  `E`-class `{y : X // E x y}` by a Borel $\zeta$-order.

## Main results

- `Descriptive.isBorelZetaOrder_def`, `Descriptive.isBorelZetaOrder_iff`,
  `Descriptive.IsBorelZetaOrder.measurableSet_rel`, `Descriptive.IsBorelZetaOrder.rel_equiv`,
  `Descriptive.IsBorelZetaOrder.exists_equiv_int`, `Descriptive.IsBorelZetaOrder.irrefl`,
  `Descriptive.IsBorelZetaOrder.trans`, `Descriptive.IsBorelZetaOrder.asymm`,
  `Descriptive.IsBorelZetaOrder.trichotomy`, `Descriptive.IsBorelZetaOrder.classLinearOrder_lt_iff`,
  `Descriptive.IsBorelZetaOrder.nonempty_orderIso_int`, `Descriptive.IsBorelZetaOrder.exists_gt`,
  `Descriptive.IsBorelZetaOrder.exists_lt`, `Descriptive.IsBorelZetaOrder.exists_succ`,
  `Descriptive.IsBorelZetaOrder.exists_pred`, `Descriptive.IsBorelZetaOrder.finite_Ioo`,
  `Descriptive.IsBorelZetaOrder.finite_Icc`, `Descriptive.IsBorelZetaOrder.infinite_above`,
  `Descriptive.IsBorelZetaOrder.infinite_below`, `Descriptive.IsBorelZetaOrder.isAperiodic`:
  complete order-theoretic and Borel API for `Descriptive.IsBorelZetaOrder`.
- `Descriptive.isBorelZetaOrder_iff_orderProperties`: characterization of Borel $\zeta$-orders via
  measurability, refinement of `E`, strict linear order on classes, unboundedness, and finite open
  intervals.
- `Setoid.IsHyperfiniteBorel.exists_borel_zetaOrder`,
  `Setoid.IsHyperfiniteBorel.exists_borel_zetaOrder_orderIso`: the Dougherty–Jackson–Kechris
  Borel $\zeta$-ordering theorem for aperiodic hyperfinite Borel equivalence relations.
- `Setoid.exists_borel_zetaOrder_eZero`, `Descriptive.not_isAperiodic_bot_nat`,
  `Descriptive.not_exists_borelZetaOrder_bot_nat`, `Descriptive.not_isBorelZetaOrder_nat_lt`:
  positive and negative sharpness witnesses on Cantor space `ℕ → Bool` and `ℕ`.

## References

- R. Dougherty, S. Jackson, and A. S. Kechris, *The Structure of Hyperfinite Borel Equivalence
  Relations*, Trans. Amer. Math. Soc. **341** (1994), no. 1, 193–225,
  `doi:10.1090/s0002-9947-1994-1149121-0`.
- S. Gao, *Invariant Descriptive Set Theory*, Chapman & Hall/CRC, 2008,
  `doi:10.1201/9781584887942`.
- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics **156**,
  Springer, 1995, `doi:10.1007/978-1-4612-4190-4`.

## Tags

descriptive set theory, hyperfinite equivalence relation, Borel zeta-order,
Dougherty-Jackson-Kechris, standard Borel space
-/

public section

open Filter Function MeasureTheory Set

namespace Descriptive

/-! ### 1. Borel $\zeta$-orders and basic order-theoretic API -/

section BorelZetaOrder

variable {X : Type*}

/-- A binary relation `lt : X → X → Prop` on a measurable space `X` is a **Borel $\zeta$-order**
for an equivalence relation `E : Setoid X` (`Descriptive.IsBorelZetaOrder E lt`) if
`{p : X × X | lt p.1 p.2}` is measurable in `X × X`, `lt` refines `E` (`lt x y → E x y`), and on
every `E`-equivalence class `{y : X // E x y}`, `lt` is order-isomorphic to $(\mathbb{Z}, <)$. -/
@[expose] def IsBorelZetaOrder [MeasurableSpace X] (E : Setoid X) (lt : X → X → Prop) : Prop :=
  MeasurableSet {p : X × X | lt p.1 p.2} ∧
    (∀ {x y : X}, lt x y → E x y) ∧
    ∀ x : X, ∃ e : {y : X // E x y} ≃ ℤ, ∀ a b : {y : X // E x y}, lt a.1 b.1 ↔ e a < e b

/-- Definitional equality unfolding `Descriptive.IsBorelZetaOrder`. -/
lemma isBorelZetaOrder_def [MeasurableSpace X] (E : Setoid X) (lt : X → X → Prop) :
    IsBorelZetaOrder E lt =
      (MeasurableSet {p : X × X | lt p.1 p.2} ∧
        (∀ {x y : X}, lt x y → E x y) ∧
        ∀ x : X, ∃ e : {y : X // E x y} ≃ ℤ, ∀ a b : {y : X // E x y}, lt a.1 b.1 ↔ e a < e b) :=
  rfl

/-- Characterization of `Descriptive.IsBorelZetaOrder`. -/
@[simp, grind =]
lemma isBorelZetaOrder_iff [MeasurableSpace X] {E : Setoid X} {lt : X → X → Prop} :
    IsBorelZetaOrder E lt ↔
      MeasurableSet {p : X × X | lt p.1 p.2} ∧
        (∀ {x y : X}, lt x y → E x y) ∧
        ∀ x : X, ∃ e : {y : X // E x y} ≃ ℤ, ∀ a b : {y : X // E x y}, lt a.1 b.1 ↔ e a < e b :=
  Iff.rfl

section OrderConsequences

variable [MeasurableSpace X] {E : Setoid X} {lt : X → X → Prop}

/-- The graph `{p : X × X | lt p.1 p.2}` of a Borel $\zeta$-order is measurable. -/
lemma IsBorelZetaOrder.measurableSet_rel (h : IsBorelZetaOrder E lt) :
    MeasurableSet {p : X × X | lt p.1 p.2} := h.1

/-- Every pair related by a Borel $\zeta$-order for `E` lies in the same `E`-class. -/
lemma IsBorelZetaOrder.rel_equiv (h : IsBorelZetaOrder E lt) {x y : X} (hxy : lt x y) : E x y :=
  h.2.1 hxy

/-- On each `E`-class `{y : X // E x y}`, a Borel $\zeta$-order admits an order-preserving
bijection onto $(\mathbb{Z}, <)$. -/
lemma IsBorelZetaOrder.exists_equiv_int (h : IsBorelZetaOrder E lt) (x : X) :
    ∃ e : {y : X // E x y} ≃ ℤ, ∀ a b : {y : X // E x y}, lt a.1 b.1 ↔ e a < e b :=
  h.2.2 x

/-- Irreflexivity of a Borel $\zeta$-order. -/
lemma IsBorelZetaOrder.irrefl (h : IsBorelZetaOrder E lt) (x : X) : ¬ lt x x := by
  obtain ⟨e, he⟩ := h.exists_equiv_int x
  have hx := he ⟨x, E.refl x⟩ ⟨x, E.refl x⟩
  intro hxx
  exact lt_irrefl (e ⟨x, E.refl x⟩) (hx.mp hxx)

/-- Transitivity of a Borel $\zeta$-order. -/
lemma IsBorelZetaOrder.trans (h : IsBorelZetaOrder E lt) {x y z : X} (hxy : lt x y)
    (hyz : lt y z) : lt x z := by
  have exy := h.rel_equiv hxy
  have eyz := h.rel_equiv hyz
  obtain ⟨e, he⟩ := h.exists_equiv_int x
  have h1 := (he ⟨x, E.refl x⟩ ⟨y, exy⟩).mp hxy
  have h2 := (he ⟨y, exy⟩ ⟨z, E.trans exy eyz⟩).mp hyz
  exact (he ⟨x, E.refl x⟩ ⟨z, E.trans exy eyz⟩).mpr (lt_trans h1 h2)

/-- Asymmetry of a Borel $\zeta$-order. -/
lemma IsBorelZetaOrder.asymm (h : IsBorelZetaOrder E lt) {x y : X} (hxy : lt x y) : ¬ lt y x :=
  fun hyx ↦ h.irrefl x (h.trans hxy hyx)

/-- Trichotomy of a Borel $\zeta$-order on every `E`-equivalence class. -/
lemma IsBorelZetaOrder.trichotomy (h : IsBorelZetaOrder E lt) {x y : X} (hxy : E x y) :
    lt x y ∨ x = y ∨ lt y x := by
  obtain ⟨e, he⟩ := h.exists_equiv_int x
  let a : {z : X // E x z} := ⟨x, E.refl x⟩
  let b : {z : X // E x z} := ⟨y, hxy⟩
  rcases lt_trichotomy (e a) (e b) with hlt | heq | hgt
  · exact Or.inl ((he a b).mpr hlt)
  · exact Or.inr (Or.inl (congrArg Subtype.val (e.injective heq)))
  · exact Or.inr (Or.inr ((he b a).mpr hgt))

/-- Canonical `LinearOrder` structure induced by a Borel $\zeta$-order `lt` on the `E`-class
`{y : X // E x y}`, whose strict order `<` is definitionally `fun a b ↦ lt a.1 b.1`. -/
@[expose, instance_reducible]
noncomputable def IsBorelZetaOrder.classLinearOrder (h : IsBorelZetaOrder E lt) (x : X) :
    LinearOrder {y : X // E x y} where
  le a b := a = b ∨ lt a.1 b.1
  lt a b := lt a.1 b.1
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab
    · exact hbc
    · rcases hbc with rfl | hbc
      · exact Or.inr hab
      · exact Or.inr (h.trans hab hbc)
  le_antisymm a b hab hba := by
    rcases hab with rfl | hab
    · rfl
    · rcases hba with rfl | hba
      · rfl
      · exact False.elim (h.asymm hab hba)
  le_total a b := by
    rcases h.trichotomy (E.trans (E.symm a.2) b.2) with hlt | heq | hgt
    · exact Or.inl (Or.inr hlt)
    · exact Or.inl (Or.inl (Subtype.ext heq))
    · exact Or.inr (Or.inr hgt)
  lt_iff_le_not_ge a b := by
    refine ⟨fun hab ↦ ⟨Or.inr hab, ?_⟩, fun ⟨hab, hba⟩ ↦ ?_⟩
    · rintro (rfl | hba)
      · exact h.irrefl _ hab
      · exact h.asymm hab hba
    · rcases hab with rfl | hab
      · exact False.elim (hba (Or.inl rfl))
      · exact hab
  toDecidableLE a b := Classical.propDecidable _
  toDecidableEq a b := Classical.propDecidable _
  toDecidableLT a b := Classical.propDecidable _

/-- Under `IsBorelZetaOrder.classLinearOrder`, `a < b ↔ lt a.1 b.1`. -/
lemma IsBorelZetaOrder.classLinearOrder_lt_iff (h : IsBorelZetaOrder E lt) (x : X)
    (a b : {y : X // E x y}) :
    @LT.lt _ (h.classLinearOrder x).toLT a b ↔ lt a.1 b.1 := Iff.rfl

/-- Every `E`-equivalence class `{y : X // E x y}` equipped with `h.classLinearOrder x` is
order-isomorphic to `(ℤ, <)`. -/
theorem IsBorelZetaOrder.nonempty_orderIso_int (h : IsBorelZetaOrder E lt) (x : X) :
    let _ : LinearOrder {y : X // E x y} := h.classLinearOrder x
    Nonempty ({y : X // E x y} ≃o ℤ) := by
  let _ : LinearOrder {y : X // E x y} := h.classLinearOrder x
  obtain ⟨e, he⟩ := h.exists_equiv_int x
  refine ⟨⟨e, ?_⟩⟩
  intro a b
  change e a ≤ e b ↔ a = b ∨ lt a.1 b.1
  rw [le_iff_eq_or_lt, e.injective.eq_iff, ← he a b]

/-- A Borel $\zeta$-order has no greatest element in any `E`-class. -/
theorem IsBorelZetaOrder.exists_gt (h : IsBorelZetaOrder E lt) (x : X) :
    ∃ y : X, E x y ∧ lt x y := by
  obtain ⟨e, he⟩ := h.exists_equiv_int x
  let a : {z : X // E x z} := ⟨x, E.refl x⟩
  let b : {z : X // E x z} := e.symm (e a + 1)
  refine ⟨b.1, b.2, (he a b).mpr ?_⟩
  simp [b]

/-- A Borel $\zeta$-order has no least element in any `E`-class. -/
theorem IsBorelZetaOrder.exists_lt (h : IsBorelZetaOrder E lt) (x : X) :
    ∃ y : X, E x y ∧ lt y x := by
  obtain ⟨e, he⟩ := h.exists_equiv_int x
  let a : {z : X // E x z} := ⟨x, E.refl x⟩
  let b : {z : X // E x z} := e.symm (e a - 1)
  refine ⟨b.1, b.2, (he b a).mpr ?_⟩
  simp [b]

/-- Every element has an immediate successor inside its `E`-class under a Borel $\zeta$-order. -/
theorem IsBorelZetaOrder.exists_succ (h : IsBorelZetaOrder E lt) (x : X) :
    ∃ y : X, E x y ∧ lt x y ∧ ∀ z : X, lt x z → ¬ lt z y := by
  obtain ⟨e, he⟩ := h.exists_equiv_int x
  let a : {z : X // E x z} := ⟨x, E.refl x⟩
  let b : {z : X // E x z} := e.symm (e a + 1)
  refine ⟨b.1, b.2, (he a b).mpr (by simp [b]), fun z hxz hzb ↦ ?_⟩
  let c : {w : X // E x w} := ⟨z, h.rel_equiv hxz⟩
  have h1 : e a < e c := (he a c).mp hxz
  have h2 : e c < e b := (he c b).mp hzb
  have hbe : e b = e a + 1 := by simp [b]
  omega

/-- Every element has an immediate predecessor inside its `E`-class under a Borel $\zeta$-order. -/
theorem IsBorelZetaOrder.exists_pred (h : IsBorelZetaOrder E lt) (x : X) :
    ∃ y : X, E x y ∧ lt y x ∧ ∀ z : X, lt z x → ¬ lt y z := by
  obtain ⟨e, he⟩ := h.exists_equiv_int x
  let a : {z : X // E x z} := ⟨x, E.refl x⟩
  let b : {z : X // E x z} := e.symm (e a - 1)
  refine ⟨b.1, b.2, (he b a).mpr (by simp [b]), fun z hzx hbz ↦ ?_⟩
  let c : {w : X // E x w} := ⟨z, E.symm (h.rel_equiv hzx)⟩
  have h1 : e b < e c := (he b c).mp hbz
  have h2 : e c < e a := (he c a).mp hzx
  have hbe : e b = e a - 1 := by simp [b]
  omega

/-- Every open order interval `{z : X | lt a z ∧ lt z b}` of a Borel $\zeta$-order is finite. -/
theorem IsBorelZetaOrder.finite_Ioo (h : IsBorelZetaOrder E lt) (a b : X) :
    {z : X | lt a z ∧ lt z b}.Finite := by
  obtain ⟨e, he⟩ := h.exists_equiv_int a
  let a' : {y : X // E a y} := ⟨a, E.refl a⟩
  by_cases hab : lt a b
  · let b' : {y : X // E a y} := ⟨b, h.rel_equiv hab⟩
    have hfin : (Set.Ioo (e a') (e b')).Finite := Set.finite_Ioo (e a') (e b')
    refine (hfin.image (fun k : ℤ ↦ (e.symm k).1)).subset fun z ⟨haz, hzb⟩ ↦ ?_
    let z' : {y : X // E a y} := ⟨z, h.rel_equiv haz⟩
    refine ⟨e z', ⟨(he a' z').mp haz, (he z' b').mp hzb⟩, ?_⟩
    simp [z']
  · have hemp : {z : X | lt a z ∧ lt z b} = ∅ := by
      ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro haz hzb; exact hab (h.trans haz hzb)
    rw [hemp]; exact finite_empty

/-- Every closed order interval `{z : X | (a = z ∨ lt a z) ∧ (z = b ∨ lt z b)}` of a Borel
$\zeta$-order is finite. -/
theorem IsBorelZetaOrder.finite_Icc (h : IsBorelZetaOrder E lt) (a b : X) :
    {z : X | (a = z ∨ lt a z) ∧ (z = b ∨ lt z b)}.Finite := by
  refine (((h.finite_Ioo a b).insert a).insert b).subset fun z hz ↦ ?_
  rcases hz with ⟨haz_eq | haz, hzb_eq | hzb⟩
  · rw [← hzb_eq]; exact mem_insert z _
  · rw [← haz_eq]; exact mem_insert_of_mem b (mem_insert a _)
  · rw [hzb_eq]; exact mem_insert b _
  · exact mem_insert_of_mem b (mem_insert_of_mem a ⟨haz, hzb⟩)

/-- The upper ray `{z : X | E x z ∧ lt y z}` above any `y` in `[x]_E` is infinite. -/
theorem IsBorelZetaOrder.infinite_above (h : IsBorelZetaOrder E lt) {x y : X} (hxy : E x y) :
    {z : X | E x z ∧ lt y z}.Infinite := by
  obtain ⟨e, he⟩ := h.exists_equiv_int x
  let y' : {w : X // E x w} := ⟨y, hxy⟩
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ (e.symm (e y' + (n + 1 : ℤ))).1) ?_ ?_
  · intro m n hmn
    have hsub : e.symm (e y' + (m + 1 : ℤ)) = e.symm (e y' + (n + 1 : ℤ)) := Subtype.ext hmn
    have hinj := e.symm.injective hsub
    omega
  · intro n
    refine ⟨(e.symm (e y' + (n + 1 : ℤ))).2, (he y' (e.symm (e y' + (n + 1 : ℤ)))).mpr ?_⟩
    simp

/-- The lower ray `{z : X | E x z ∧ lt z y}` below any `y` in `[x]_E` is infinite. -/
theorem IsBorelZetaOrder.infinite_below (h : IsBorelZetaOrder E lt) {x y : X} (hxy : E x y) :
    {z : X | E x z ∧ lt z y}.Infinite := by
  obtain ⟨e, he⟩ := h.exists_equiv_int x
  let y' : {w : X // E x w} := ⟨y, hxy⟩
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ (e.symm (e y' - (n + 1 : ℤ))).1) ?_ ?_
  · intro m n hmn
    have hsub : e.symm (e y' - (m + 1 : ℤ)) = e.symm (e y' - (n + 1 : ℤ)) := Subtype.ext hmn
    have hinj := e.symm.injective hsub
    omega
  · intro n
    refine ⟨(e.symm (e y' - (n + 1 : ℤ))).2, (he (e.symm (e y' - (n + 1 : ℤ))) y').mpr ?_⟩
    simp only [Equiv.apply_symm_apply]
    omega

/-- Any equivalence relation admitting a Borel $\zeta$-order is necessarily aperiodic. -/
theorem IsBorelZetaOrder.isAperiodic (h : IsBorelZetaOrder E lt) : E.IsAperiodic :=
  fun x ↦ (h.infinite_above (E.refl x)).mono fun _ hz ↦ (mem_ofPred_eq.mp hz).1

end OrderConsequences

/-! ### 2. Order-theoretic characterization of Borel $\zeta$-orders -/

section OrderTypeCharacterization

private def rayPosSet {α : Type*} (x₀ : α) (r : α → α → Prop) (a : α) : Set α :=
  {z : α | (z = x₀ ∨ r x₀ z) ∧ r z a}

private lemma rayPosSet_finite {α : Type*} (x₀ : α) (r : α → α → Prop)
    (hfin : ∀ a b : α, {z : α | r a z ∧ r z b}.Finite) (a : α) :
    (rayPosSet x₀ r a).Finite :=
  ((hfin x₀ a).insert x₀).subset fun z hz ↦ by
    rcases hz.1 with rfl | hxz
    · exact mem_insert z _
    · exact mem_insert_of_mem x₀ ⟨hxz, hz.2⟩

private lemma rayPosSet_self_empty {α : Type*} (x₀ : α) (r : α → α → Prop)
    (hirr : ∀ a : α, ¬ r a a) (htrans : ∀ {a b c : α}, r a b → r b c → r a c) :
    rayPosSet x₀ r x₀ = ∅ := by
  ext z; simp only [rayPosSet, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro hz0 hzx
  rcases hz0 with rfl | hxz
  · exact hirr z hzx
  · exact hirr x₀ (htrans hxz hzx)

private lemma rayPosIdx_strict {α : Type*} (x₀ : α) (r : α → α → Prop)
    (hirr : ∀ a : α, ¬ r a a) (htrans : ∀ {a b c : α}, r a b → r b c → r a c)
    (hfin : ∀ a b : α, {z : α | r a z ∧ r z b}.Finite) {a b : α}
    (ha : a = x₀ ∨ r x₀ a) (hab : r a b) :
    (rayPosSet x₀ r a).ncard < (rayPosSet x₀ r b).ncard := by
  refine Set.ncard_lt_ncard ?_ (rayPosSet_finite x₀ r hfin b)
  rw [Set.ssubset_iff_of_subset fun z hz ↦ by
    simp only [rayPosSet, mem_ofPred_eq] at hz ⊢; exact ⟨hz.1, htrans hz.2 hab⟩]
  exact ⟨a, ⟨ha, hab⟩, fun hza ↦ hirr a hza.2⟩

private lemma rayPosIdx_surj {α : Type*} (x₀ : α) (r : α → α → Prop)
    (hirr : ∀ a : α, ¬ r a a) (htrans : ∀ {a b c : α}, r a b → r b c → r a c)
    (htot : ∀ a b : α, r a b ∨ a = b ∨ r b a)
    (hgt : ∀ a : α, ∃ b : α, r a b)
    (hfin : ∀ a b : α, {z : α | r a z ∧ r z b}.Finite) (n : ℕ) :
    ∃ a : α, (a = x₀ ∨ r x₀ a) ∧ (rayPosSet x₀ r a).ncard = n := by
  classical
  induction n with
  | zero =>
    refine ⟨x₀, Or.inl rfl, ?_⟩
    simp [rayPosSet_self_empty x₀ r hirr htrans]
  | succ n ih =>
    obtain ⟨a, ha_ge, ha_idx⟩ := ih
    obtain ⟨w, haw⟩ := hgt a
    let S : Set α := {z : α | r a z ∧ (z = w ∨ r z w)}
    have hS_fin : S.Finite := ((hfin a w).insert w).subset fun z hz ↦ by
      rcases hz.2 with rfl | hzw
      · exact mem_insert z _
      · exact mem_insert_of_mem w ⟨hz.1, hzw⟩
    have hS_ne : hS_fin.toFinset.Nonempty := ⟨w, hS_fin.mem_toFinset.mpr ⟨haw, Or.inl rfl⟩⟩
    obtain ⟨b, hb_mem, hb_min⟩ :=
      Finset.exists_min_image hS_fin.toFinset (fun z ↦ (rayPosSet x₀ r z).ncard) hS_ne
    have hbS : r a b ∧ (b = w ∨ r b w) := hS_fin.mem_toFinset.mp hb_mem
    have hxb : r x₀ b := ha_ge.elim (fun h ↦ h ▸ hbS.1) fun h ↦ htrans h hbS.1
    have hset : rayPosSet x₀ r b = insert a (rayPosSet x₀ r a) := by
      ext z; simp only [rayPosSet, mem_insert_iff, mem_ofPred_eq]
      refine ⟨fun ⟨hz_ge, hzb⟩ ↦ ?_, fun h ↦ h.elim (fun hza ↦ hza ▸ ⟨ha_ge, hbS.1⟩)
        fun ⟨hz_ge, hza⟩ ↦ ⟨hz_ge, htrans hza hbS.1⟩⟩
      rcases htot z a with hza | rfl | haz
      · exact Or.inr ⟨hz_ge, hza⟩
      · exact Or.inl rfl
      · have hzS : z ∈ hS_fin.toFinset := hS_fin.mem_toFinset.mpr
          ⟨haz, hbS.2.elim (fun h ↦ Or.inr (h ▸ hzb)) fun h ↦ Or.inr (htrans hzb h)⟩
        have hle := hb_min z hzS
        have hlt := rayPosIdx_strict x₀ r hirr htrans hfin hz_ge hzb
        omega
    have ha_not : a ∉ rayPosSet x₀ r a := fun ha_in ↦ hirr a ha_in.2
    refine ⟨b, Or.inr hxb, ?_⟩
    simp only [hset, Set.ncard_insert_of_notMem ha_not (rayPosSet_finite x₀ r hfin a), ha_idx]

/-- Purely order-theoretic construction of an order-preserving bijection `α ≃ ℤ` from a strict
total order `r` on a nonempty type `α` that is unbounded above and below and has finite
intervals. -/
private lemma equiv_int_of_orderProperties {α : Type*} (x₀ : α) (r : α → α → Prop)
    (hirr : ∀ a : α, ¬ r a a)
    (htrans : ∀ {a b c : α}, r a b → r b c → r a c)
    (htot : ∀ a b : α, r a b ∨ a = b ∨ r b a)
    (hgt : ∀ a : α, ∃ b : α, r a b)
    (hlt : ∀ a : α, ∃ b : α, r b a)
    (hfin : ∀ a b : α, {z : α | r a z ∧ r z b}.Finite) :
    ∃ e : α ≃ ℤ, ∀ a b : α, r a b ↔ e a < e b := by
  classical
  -- Step 1: Index upper and lower rays from `x₀` by counting intermediate elements.
  let posIdx : α → ℕ := fun a ↦ (rayPosSet x₀ r a).ncard
  let negIdx : α → ℕ := fun a ↦ (rayPosSet x₀ (fun u v ↦ r v u) a).ncard
  have hpos_strict : ∀ {a b : α}, (a = x₀ ∨ r x₀ a) → r a b → posIdx a < posIdx b :=
    fun ha hab ↦ rayPosIdx_strict x₀ r hirr htrans hfin ha hab
  have hneg_strict : ∀ {a b : α}, (b = x₀ ∨ r b x₀) → r a b → negIdx b < negIdx a :=
    fun hb hab ↦ rayPosIdx_strict x₀ (fun u v ↦ r v u) hirr
      (fun h1 h2 ↦ htrans h2 h1) (fun a b ↦ by
        convert hfin b a using 1; ext z; simp [and_comm]) hb hab
  let toInt : α → ℤ := fun a ↦
    if r x₀ a then (posIdx a : ℤ) else if a = x₀ then 0 else -(negIdx a : ℤ)
  have htoInt_pos : ∀ {a : α}, r x₀ a → toInt a = (posIdx a : ℤ) :=
    fun h ↦ by simp [toInt, h]
  have htoInt_zero : toInt x₀ = 0 := by simp [toInt, hirr x₀]
  have htoInt_neg : ∀ {a : α}, r a x₀ → toInt a = -(negIdx a : ℤ) := fun {a} h ↦ by
    have h1 : ¬ r x₀ a := fun h' ↦ hirr x₀ (htrans h' h)
    have h2 : a ≠ x₀ := fun heq ↦ hirr x₀ (heq ▸ h)
    simp [toInt, h1, h2]
  have hpos_ge_one : ∀ {a : α}, r x₀ a → 1 ≤ posIdx a := fun h ↦ by
    have h0 : posIdx x₀ < posIdx _ := hpos_strict (Or.inl rfl) h; omega
  have hneg_ge_one : ∀ {a : α}, r a x₀ → 1 ≤ negIdx a := fun h ↦ by
    have h0 : negIdx x₀ < negIdx _ := hneg_strict (Or.inl rfl) h; omega
  -- Step 2: Prove strict monotonicity, order-reflection, and injectivity of `toInt`.
  have hmono : ∀ {a b : α}, r a b → toInt a < toInt b := fun {a b} hab ↦ by
    rcases htot x₀ a with hxa | rfl | hax
    · rw [htoInt_pos hxa, htoInt_pos (htrans hxa hab)]
      exact Int.ofNat_lt.mpr (hpos_strict (Or.inr hxa) hab)
    · rw [htoInt_zero, htoInt_pos hab]; have h1 := hpos_ge_one hab; omega
    · rcases htot x₀ b with hxb | rfl | hbx
      · rw [htoInt_neg hax, htoInt_pos hxb]
        have h1 := hneg_ge_one hax; have h2 := hpos_ge_one hxb; omega
      · rw [htoInt_neg hax, htoInt_zero]; have h1 := hneg_ge_one hax; omega
      · rw [htoInt_neg hax, htoInt_neg hbx]; have hlt_n := hneg_strict (Or.inr hbx) hab; omega
  have hiff : ∀ a b : α, r a b ↔ toInt a < toInt b := fun a b ↦
    ⟨hmono, fun hlt_z ↦ by
      rcases htot a b with hab | rfl | hba
      · exact hab
      · exact False.elim (lt_irrefl _ hlt_z)
      · exact False.elim (lt_asymm hlt_z (hmono hba))⟩
  have hinj : Function.Injective toInt := fun a b hab ↦ by
    rcases htot a b with h1 | rfl | h2
    · exact False.elim (lt_irrefl _ (hab ▸ hmono h1))
    · rfl
    · exact False.elim (lt_irrefl _ (hab ▸ hmono h2))
  -- Step 3: Establish surjectivity onto `ℤ` from surjectivity of both ray indices onto `ℕ`.
  have hsurj : Function.Surjective toInt := fun k ↦ by
    by_cases hk : 0 ≤ k
    · obtain ⟨a, ha_ge, ha_idx⟩ := rayPosIdx_surj x₀ r hirr htrans htot hgt hfin k.toNat
      refine ⟨a, ?_⟩
      rcases ha_ge with rfl | hxa
      · have h0 : posIdx a = 0 := by simp [posIdx, rayPosSet_self_empty a r hirr htrans]
        dsimp only [posIdx] at h0 ha_idx
        have hk0 : k = 0 := by omega
        rw [hk0, htoInt_zero]
      · dsimp only [posIdx] at *; rw [htoInt_pos hxa, ha_idx]; omega
    · obtain ⟨a, ha_le, ha_idx⟩ := rayPosIdx_surj x₀ (fun u v ↦ r v u) hirr
        (fun h1 h2 ↦ htrans h2 h1) (fun a b ↦ by
          rcases htot a b with h | rfl | h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h)
        hlt (fun a b ↦ by convert hfin b a using 1; ext z; simp [and_comm]) (-k).toNat
      refine ⟨a, ?_⟩
      rcases ha_le with rfl | hax
      · have h0 : negIdx a = 0 := by
          simp [negIdx, rayPosSet_self_empty a (fun u v ↦ r v u) hirr (fun h1 h2 ↦ htrans h2 h1)]
        dsimp only [negIdx] at h0 ha_idx
        omega
      · dsimp only [negIdx] at *; rw [htoInt_neg hax, ha_idx]; omega
  exact ⟨Equiv.ofBijective toInt ⟨hinj, hsurj⟩, hiff⟩

/-- **Order-theoretic characterization of Borel $\zeta$-orders**: a binary relation `lt` on `X` is a
Borel $\zeta$-order for `E` if and only if `{p | lt p.1 p.2}` is measurable, `lt` refines `E`,
and on each `E`-class `lt` is irreflexive, transitive, trichotomous, unbounded above and below, and
has finite intervals `{z | lt a z ∧ lt z b}`. -/
theorem isBorelZetaOrder_iff_orderProperties [MeasurableSpace X] {E : Setoid X}
    {lt : X → X → Prop} :
    IsBorelZetaOrder E lt ↔
      MeasurableSet {p : X × X | lt p.1 p.2} ∧
      (∀ {x y : X}, lt x y → E x y) ∧
      (∀ x : X, ¬ lt x x) ∧
      (∀ {x y z : X}, lt x y → lt y z → lt x z) ∧
      (∀ {x y : X}, E x y → lt x y ∨ x = y ∨ lt y x) ∧
      (∀ x : X, ∃ y : X, E x y ∧ lt x y) ∧
      (∀ x : X, ∃ y : X, E x y ∧ lt y x) ∧
      (∀ a b : X, {z : X | lt a z ∧ lt z b}.Finite) := by
  refine ⟨fun h ↦ ⟨h.measurableSet_rel, fun hxy ↦ h.rel_equiv hxy, h.irrefl,
      fun hxy hyz ↦ h.trans hxy hyz, fun hxy ↦ h.trichotomy hxy, h.exists_gt, h.exists_lt,
      h.finite_Ioo⟩, ?_⟩
  rintro ⟨hm, hE, hirr, htrans, htot, hgt, hlt, hfin⟩
  refine ⟨hm, hE, fun x ↦ ?_⟩
  refine equiv_int_of_orderProperties (⟨x, E.refl x⟩ : {y : X // E x y})
    (fun a b : {y : X // E x y} ↦ lt a.1 b.1)
    (fun a ↦ hirr a.1) (fun hab hbc ↦ htrans hab hbc)
    (fun a b ↦ by
      rcases htot (E.trans (E.symm a.2) b.2) with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl (Subtype.ext h2))
      · exact Or.inr (Or.inr h3))
    (fun a ↦ let ⟨b, _, hab⟩ := hgt a.1; ⟨⟨b, E.trans a.2 (hE hab)⟩, hab⟩)
    (fun a ↦ let ⟨b, _, hba⟩ := hlt a.1; ⟨⟨b, E.trans a.2 (E.symm (hE hba))⟩, hba⟩)
    (fun a b ↦ (hfin a.1 b.1).preimage Subtype.coe_injective.injOn)

end OrderTypeCharacterization

end BorelZetaOrder

end Descriptive

/-! ### 3. The Dougherty–Jackson–Kechris Borel $\zeta$-ordering theorem -/

namespace Setoid

section ZetaOrderTheorem

open Descriptive

private def foldNat (n : ℕ) : ℤ :=
  if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -(((n / 2 : ℕ) : ℤ) + 1)

private def unfoldInt (k : ℤ) : ℕ :=
  if 0 ≤ k then 2 * k.toNat else 2 * (-k - 1).toNat + 1

private def foldNatEquiv : ℕ ≃ ℤ where
  toFun := foldNat
  invFun := unfoldInt
  left_inv n := by
    dsimp [foldNat, unfoldInt]
    split_ifs <;> omega
  right_inv k := by
    dsimp [foldNat, unfoldInt]
    split_ifs <;> omega

/-- Any strict linear order `r` on an infinite type `α` with finite intervals and a least element
`m` is indexed bijectively onto `ℕ` by `a ↦ {z | r z a}.ncard`. -/
private lemma nat_bijective_of_least_finite_intervals {α : Type*} [Infinite α]
    (r : α → α → Prop)
    (hirr : ∀ a : α, ¬ r a a)
    (htrans : ∀ {a b c : α}, r a b → r b c → r a c)
    (htot : ∀ a b : α, r a b ∨ a = b ∨ r b a)
    (hfin : ∀ a b : α, {z : α | r a z ∧ r z b}.Finite)
    (m : α) (hm : ∀ a : α, ¬ r a m) :
    let idx : α → ℕ := fun a ↦ {z : α | r z a}.ncard
    Function.Bijective idx ∧ ∀ a b : α, r a b ↔ idx a < idx b := by
  intro idx
  have hge : ∀ z : α, z = m ∨ r m z := fun z ↦
    (htot m z).elim Or.inr fun h ↦ h.elim (fun h' ↦ Or.inl h'.symm) fun h' ↦ (hm z h').elim
  have hray_eq : ∀ a : α, {z : α | r z a} = rayPosSet m r a := fun a ↦ by
    ext z; exact ⟨fun hz ↦ ⟨hge z, hz⟩, fun hz ↦ hz.2⟩
  have hlt_fin : ∀ a : α, {z : α | r z a}.Finite := fun a ↦
    hray_eq a ▸ rayPosSet_finite m r hfin a
  have hgt : ∀ a : α, ∃ b : α, r a b := fun a ↦ by
    by_contra hemp
    rw [not_exists] at hemp
    have huniv_sub : (Set.univ : Set α) ⊆ insert a {z : α | r z a} := fun z _ ↦ by
      rcases htot z a with hza | rfl | haz
      · exact mem_insert_of_mem a hza
      · exact mem_insert z _
      · exact (hemp z haz).elim
    exact Set.infinite_univ ((hlt_fin a).insert a |>.subset huniv_sub)
  have hmono : ∀ {a b : α}, r a b → idx a < idx b := fun {a b} hab ↦ by
    simpa only [idx, hray_eq] using rayPosIdx_strict m r hirr htrans hfin (hge a) hab
  have hiff : ∀ a b : α, r a b ↔ idx a < idx b := fun a b ↦
    ⟨hmono, fun hlt ↦ by
      rcases htot a b with hab | rfl | hba
      · exact hab
      · exact False.elim (lt_irrefl _ hlt)
      · exact False.elim (lt_asymm hlt (hmono hba))⟩
  have hinj : Function.Injective idx := fun a b hab ↦ by
    rcases htot a b with h1 | rfl | h2
    · exact False.elim (lt_irrefl _ (hab ▸ hmono h1))
    · rfl
    · exact False.elim (lt_irrefl _ (hab ▸ hmono h2))
  have hsurj : Function.Surjective idx := fun n ↦ by
    obtain ⟨a, -, ha⟩ := rayPosIdx_surj m r hirr htrans htot hgt hfin n
    exact ⟨a, by simpa only [idx, hray_eq] using ha⟩
  exact ⟨⟨hinj, hsurj⟩, hiff⟩

private def prependBot {X : Type*} (F₀ : ℕ → Setoid X) : ℕ → Setoid X
  | 0 => ⊥
  | k + 1 => F₀ k

private lemma hasFiniteBorelExhaustion_prependBot {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    {E : Setoid X} {F₀ : ℕ → Setoid X} (hF₀ : E.HasFiniteBorelExhaustion F₀) :
    E.HasFiniteBorelExhaustion (prependBot F₀) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | k)
    · exact Setoid.isFiniteBorel_bot
    · exact hF₀.isFiniteBorel k
  · intro i j hij x y hxy
    cases i with
    | zero =>
      cases j with
      | zero => exact hxy
      | succ k =>
        have hbot : x = y := hxy
        subst hbot; exact (F₀ k).refl x
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact hF₀.mono (Nat.succ_le_succ_iff.mp hij) hxy
  · intro x y; refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
    · obtain ⟨n, hn⟩ := (hF₀.rel_iff x y).mp h
      exact ⟨n + 1, hn⟩
    · cases n with
      | zero =>
        have hbot : x = y := hn
        subst hbot; exact E.refl x
      | succ k => exact (hF₀.rel_iff x y).mpr ⟨k, hn⟩

private noncomputable def stageMin {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] (F : ℕ → Setoid X) (n : ℕ) (x : X) : X :=
  Descriptive.borelMin {z : X | F n x z}

private lemma measurable_stageMin {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] {F : ℕ → Setoid X} (hF : ∀ n : ℕ, (F n).IsFiniteBorel) (n : ℕ) :
    Measurable (stageMin F n) := by
  let R : Set (X × X) := {p : X × X | F n p.1 p.2}
  have hR_meas : MeasurableSet R := ((hF n).isBorel).measurableSet_setOf
  let Q : Set ((X × X) × X) :=
    {q : (X × X) × X | F n q.1.1 q.2 ∧ Descriptive.BorelLT q.2 q.1.2}
  have hQ_meas : MeasurableSet Q :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd hR_meas).inter
      (measurable_snd.measurableSet_borelLT (measurable_snd.comp measurable_fst))
  have hQ_cnt : ∀ p : X × X, (Descriptive.verticalSection Q p).Countable := fun p ↦
    ((hF n).finite_equivClass p.1).countable.mono fun w hw ↦
      (Descriptive.mem_verticalSection.mp hw).1
  have hm_rel : ∀ x : X, F n x (stageMin F n x) := fun x ↦
    Descriptive.borelMin_mem ⟨x, (F n).refl x⟩ ((hF n).finite_equivClass x)
  have hm_le : ∀ {x z : X}, F n x z → Descriptive.BorelLE (stageMin F n x) z := fun {x z} hxz ↦
    Descriptive.borelLE_borelMin ⟨x, (F n).refl x⟩ ((hF n).finite_equivClass x) hxz
  have hgraph_eq : Function.graph (stageMin F n) = R \ Prod.fst '' Q := by
    ext ⟨x, z⟩
    simp only [Function.mem_graph, Set.mem_sdiff, Set.mem_image, Prod.exists,
      mem_ofPred_eq, R, Q, not_exists, not_and]
    refine ⟨fun hmz ↦ ⟨hmz ▸ hm_rel x, fun _ _ w ⟨hxw, hwz⟩ hpair ↦ ?_⟩, ?_⟩
    · cases hpair
      exact (Descriptive.borelLT_iff_borelLE_and_not_borelLE.mp hwz).2 (hmz ▸ hm_le hxw)
    · rintro ⟨hxz, hnot⟩
      refine Descriptive.borelMin_eq_of_mem_of_forall_borelLE
        (show z ∈ {w : X | F n x w} from hxz) fun w hxw ↦ ?_
      exact Descriptive.not_borelLT.mp fun hwz ↦ hnot x z w ⟨hxw, hwz⟩ rfl
  have hgraph_meas : MeasurableSet (Function.graph (stageMin F n)) :=
    hgraph_eq ▸ hR_meas.diff (hQ_meas.fst_image_of_countable_verticalSection hQ_cnt)
  intro B hB
  let G_B : Set (X × X) := Function.graph (stageMin F n) ∩ (Set.univ ×ˢ B)
  have hGB_meas : MeasurableSet G_B := hgraph_meas.inter (MeasurableSet.univ.prod hB)
  have hGB_sec : ∀ x : X, (Descriptive.verticalSection G_B x).encard ≤ (1 : ℕ) := by
    intro x
    rw [Nat.cast_one, Set.encard_le_one_iff_subsingleton]
    intro y₁ hy₁ y₂ hy₂
    have hy₁' := (Descriptive.mem_verticalSection.mp hy₁).1
    have hy₂' := (Descriptive.mem_verticalSection.mp hy₂).1
    rw [Function.mem_graph] at hy₁' hy₂'
    exact hy₁'.symm.trans hy₂'
  have hpre_eq : stageMin F n ⁻¹' B = Prod.fst '' G_B := by
    ext x; simp only [Set.mem_preimage, Set.mem_image, Prod.exists, G_B, Set.mem_inter_iff,
      Function.mem_graph, Set.mem_prod, Set.mem_univ, true_and]
    refine ⟨fun hx ↦ ⟨x, stageMin F n x, ⟨rfl, hx⟩, rfl⟩, ?_⟩
    rintro ⟨_, y, ⟨hm_eq, hyB⟩, rfl⟩
    rw [hm_eq]; exact hyB
  rw [hpre_eq]
  exact hGB_meas.fst_image_of_encard_verticalSection_le hGB_sec

private def rawOrder {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (F : ℕ → Setoid X) (x y : X) : Prop :=
  ∃ n : ℕ, F (n + 1) x y ∧ ¬ F n x y ∧ Descriptive.BorelLT (stageMin F n x) (stageMin F n y)

private lemma measurableSet_rawOrder {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] {F : ℕ → Setoid X} (hF : ∀ n : ℕ, (F n).IsFiniteBorel) :
    MeasurableSet {p : X × X | rawOrder F p.1 p.2} := by
  have heq : {p : X × X | rawOrder F p.1 p.2} =
      ⋃ n : ℕ, ({p : X × X | F (n + 1) p.1 p.2} ∩ {p : X × X | F n p.1 p.2}ᶜ) ∩
        {p : X × X | Descriptive.BorelLT (stageMin F n p.1) (stageMin F n p.2)} := by
    ext ⟨x, y⟩; simp [rawOrder, and_assoc]
  rw [heq]
  refine MeasurableSet.iUnion fun n ↦ ?_
  exact (((hF (n + 1)).isBorel.measurableSet_setOf).inter
    ((hF n).isBorel.measurableSet_setOf).compl).inter
    (((measurable_stageMin hF n).comp measurable_fst).measurableSet_borelLT
      ((measurable_stageMin hF n).comp measurable_snd))

private lemma measurableSet_foldIdx {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {E : Setoid X} (hE_cnt : ∀ x : X, {y : X | E x y}.Countable)
    {A : Set X} (hA_meas : MeasurableSet A)
    {R : Set (X × X)} (hR_meas : MeasurableSet R) (hRE : ∀ x y : X, (x, y) ∈ R → E x y)
    (hR_fin : ∀ x ∈ A, (Descriptive.verticalSection R x).Finite)
    (g : X → ℕ) (hgA : ∀ x ∈ A, g x = (Descriptive.verticalSection R x).ncard)
    (hgNA : ∀ x ∉ A, g x = 0) :
    Measurable (fun x : X ↦ foldNat (g x)) := by
  have hmeas_ge : ∀ k : ℕ,
      MeasurableSet {x : X | (k : ℕ∞) ≤ (Descriptive.verticalSection R x).encard} := by
    intro k
    rw [← Descriptive.fst_image_orderedSectionTupleSet R k]
    refine MeasurableSet.fst_image_of_countable_verticalSection
      (hR_meas.orderedSectionTupleSet k) fun x ↦ ?_
    have hcls_cnt : Countable {y : X // E x y} := (hE_cnt x).to_subtype
    let h : (Fin k → {y : X // E x y}) → (Fin k → X) := fun t i ↦ (t i).1
    refine (Set.countable_range h).mono fun t ht ↦ ?_
    rw [Descriptive.mem_verticalSection, Descriptive.mem_orderedSectionTupleSet] at ht
    refine ⟨fun i ↦ ⟨t i, hRE x (t i) (ht.1 i)⟩, rfl⟩
  intro S _
  have heq_pre : (fun x : X ↦ foldNat (g x)) ⁻¹' S =
      ⋃ k : ℕ, {x : X | g x = k ∧ foldNat k ∈ S} := by
    ext x; simp
  rw [heq_pre]
  refine MeasurableSet.iUnion fun k ↦ ?_
  by_cases hkS : foldNat k ∈ S
  · have hA_eq_k : A ∩ {x : X | g x = k} =
        A ∩ ({x : X | (k : ℕ∞) ≤ (Descriptive.verticalSection R x).encard} \
          {x : X | ((k + 1 : ℕ) : ℕ∞) ≤ (Descriptive.verticalSection R x).encard}) := by
      ext x; refine and_congr_right fun hxA ↦ ?_
      have hfin := hR_fin x hxA
      have hcast : (Descriptive.verticalSection R x).encard = (g x : ℕ∞) := by
        rw [hgA x hxA, hfin.cast_ncard_eq]
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, hcast, ENat.natCast_le_natCast]
      omega
    have hA_eq_k_meas : MeasurableSet (A ∩ {x : X | g x = k}) :=
      hA_eq_k ▸ hA_meas.inter ((hmeas_ge k).diff (hmeas_ge (k + 1)))
    cases k with
    | zero =>
      have h0 : {x : X | g x = 0 ∧ foldNat 0 ∈ S} = Aᶜ ∪ (A ∩ {x : X | g x = 0}) := by
        ext x; by_cases hx : x ∈ A
        · simp [hx, hkS]
        · simp [hx, hkS, hgNA x hx]
      exact h0 ▸ hA_meas.compl.union hA_eq_k_meas
    | succ k =>
      have hs : {x : X | g x = k + 1 ∧ foldNat (k + 1) ∈ S} = A ∩ {x : X | g x = k + 1} := by
        ext x; by_cases hx : x ∈ A
        · simp [hx, hkS]
        · simp [hx, hkS, hgNA x hx]
      exact hs ▸ hA_eq_k_meas
  · have hemp : {x : X | g x = k ∧ foldNat k ∈ S} = ∅ := by
      ext x; simp [hkS]
    exact hemp ▸ MeasurableSet.empty

private lemma rawOrder_properties {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] {E : Setoid X} {F : ℕ → Setoid X} (hF : HasFiniteBorelExhaustion E F)
    (hF0 : F 0 = ⊥) :
    (∀ x : X, ¬ rawOrder F x x) ∧
      (∀ {x y : X}, E x y → rawOrder F x y ∨ x = y ∨ rawOrder F y x) ∧
      (∀ {x y z : X}, rawOrder F x y → rawOrder F y z → rawOrder F x z) ∧
      (∀ a b : X, {z : X | rawOrder F a z ∧ rawOrder F z b}.Finite) := by
  classical
  have hF_fin : ∀ n : ℕ, (F n).IsFiniteBorel := hF.isFiniteBorel
  have hF_mono : Monotone F := hF.monotone
  have hm_rel : ∀ (n : ℕ) (x : X), F n x (stageMin F n x) := fun n x ↦
    Descriptive.borelMin_mem ⟨x, (F n).refl x⟩ ((hF_fin n).finite_equivClass x)
  have hm_eq_iff : ∀ (n : ℕ) {x y : X}, stageMin F n x = stageMin F n y ↔ F n x y := by
    intro n x y; refine ⟨fun h ↦ (F n).trans (hm_rel n x) (h ▸ (F n).symm (hm_rel n y)), fun h ↦ ?_⟩
    have heq : {z : X | F n x z} = {z : X | F n y z} := by
      ext z; exact ⟨fun hxz ↦ (F n).trans ((F n).symm h) hxz, fun hyz ↦ (F n).trans h hyz⟩
    simp only [stageMin, heq]
  have hstage_uniq : ∀ {n₁ n₂ : ℕ} {x y : X},
      F (n₁ + 1) x y → ¬ F n₁ x y → F (n₂ + 1) x y → ¬ F n₂ x y → n₁ = n₂ := by
    intro n₁ n₂ x y h1 hn1 h2 hn2
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · exact False.elim (hn2 (hF_mono hlt h1))
    · rfl
    · exact False.elim (hn1 (hF_mono hgt h2))
  have hirr : ∀ x : X, ¬ rawOrder F x x := fun x ⟨n, _, hnot, _⟩ ↦ hnot ((F n).refl x)
  have htot : ∀ {x y : X}, E x y → rawOrder F x y ∨ x = y ∨ rawOrder F y x := by
    intro x y hxy
    by_cases heq : x = y
    · exact Or.inr (Or.inl heq)
    · have hex : ∃ k : ℕ, F k x y := (hF.rel_iff x y).mp hxy
      let k₀ := Nat.find hex
      have hk₀ : F k₀ x y := Nat.find_spec hex
      have hk₀_pos : k₀ ≠ 0 := fun hz ↦
        heq (by change (⊥ : Setoid X) x y; rw [← hF0]; exact hz ▸ hk₀)
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_pos
      have hFn1 : F (n + 1) x y := by rw [← Nat.succ_eq_add_one, ← hn]; exact hk₀
      have hFn : ¬ F n x y := Nat.find_min hex (by omega)
      have hm_ne : stageMin F n x ≠ stageMin F n y := fun hmeq ↦ hFn ((hm_eq_iff n).mp hmeq)
      rcases Descriptive.borelLT_trichotomy (stageMin F n x) (stageMin F n y) with hlt | heqm | hgt
      · exact Or.inl ⟨n, hFn1, hFn, hlt⟩
      · exact False.elim (hm_ne heqm)
      · exact Or.inr (Or.inr ⟨n, (F (n + 1)).symm hFn1, fun h ↦ hFn ((F n).symm h), hgt⟩)
  have htrans : ∀ {x y z : X}, rawOrder F x y → rawOrder F y z → rawOrder F x z := by
    rintro x y z ⟨n₁, h1s, h1n, h1lt⟩ ⟨n₂, h2s, h2n, h2lt⟩
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · have hxy2 : F n₂ x y := hF_mono hlt h1s
      refine ⟨n₂, (F (n₂ + 1)).trans (hF_mono (Nat.le_succ n₂) hxy2) h2s,
        fun hxz ↦ h2n ((F n₂).trans ((F n₂).symm hxy2) hxz), ?_⟩
      rwa [(hm_eq_iff n₂).mpr hxy2]
    · refine ⟨n₁, (F (n₁ + 1)).trans h1s h2s, fun hxz ↦ ?_, Descriptive.borelLT_trans h1lt h2lt⟩
      have hlt_xz := Descriptive.borelLT_trans h1lt h2lt
      rw [(hm_eq_iff n₁).mpr hxz] at hlt_xz
      exact Descriptive.borelLT_irrefl (stageMin F n₁ z) hlt_xz
    · have hyz1 : F n₁ y z := hF_mono hgt h2s
      refine ⟨n₁, (F (n₁ + 1)).trans h1s (hF_mono (Nat.le_succ n₁) hyz1),
        fun hxz ↦ h1n ((F n₁).trans hxz ((F n₁).symm hyz1)), ?_⟩
      rwa [← (hm_eq_iff n₁).mpr hyz1]
  have hfin : ∀ a b : X, {z : X | rawOrder F a z ∧ rawOrder F z b}.Finite := fun a b ↦ by
    by_cases hab : rawOrder F a b
    · obtain ⟨N, hNs, _, _⟩ := hab
      refine ((hF_fin (N + 1)).finite_equivClass a).subset fun z ⟨haz, hzb⟩ ↦ ?_
      by_contra hnot
      obtain ⟨n₁, hn1s, hn1n, hn1lt⟩ := haz
      have hN_lt_n1 : N + 1 ≤ n₁ := by
        by_contra hle; exact hnot (hF_mono (by omega : n₁ + 1 ≤ N + 1) hn1s)
      have hFab1 : F n₁ a b := hF_mono hN_lt_n1 hNs
      have hFzb2 : F (n₁ + 1) z b :=
        (F (n₁ + 1)).trans ((F (n₁ + 1)).symm hn1s) (hF_mono (Nat.le_succ n₁) hFab1)
      have hFzb1 : ¬ F n₁ z b := fun hzb1 ↦ hn1n ((F n₁).trans hFab1 ((F n₁).symm hzb1))
      obtain ⟨n₂, hn2s, hn2n, hn2lt⟩ := hzb
      have heq_n : n₂ = n₁ := hstage_uniq hn2s hn2n hFzb2 hFzb1
      subst heq_n
      exact Descriptive.borelLT_asymm hn1lt (((hm_eq_iff n₂).mpr hFab1) ▸ hn2lt)
    · have hemp : {z : X | rawOrder F a z ∧ rawOrder F z b} = ∅ := by
        ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        exact fun haz hzb ↦ hab (htrans haz hzb)
      rw [hemp]; exact finite_empty
  exact ⟨hirr, htot, htrans, hfin⟩

private lemma foldedRay_finite {X : Type*} {E : Setoid X} (r : X → X → Prop)
    (htot : ∀ {x y : X}, E x y → r x y ∨ x = y ∨ r y x)
    (hfin : ∀ a b : X, {z : X | r a z ∧ r z b}.Finite)
    {x m₀ : X} (hxm : E x m₀) (hm_min : ∀ y : X, E m₀ y → ¬ r y m₀) :
    {z : X | E x z ∧ r z x}.Finite := by
  rcases htot hxm with hxm_lt | hxm_eq | _hmx
  · exact False.elim (hm_min x (E.symm hxm) hxm_lt)
  · subst hxm_eq
    have hemp : {z : X | E x z ∧ r z x} = ∅ := by
      ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun hxz hzx ↦ hm_min z hxz hzx
    rw [hemp]; exact finite_empty
  · refine ((hfin m₀ x).insert m₀).subset fun z ⟨hxz, hzx⟩ ↦ ?_
    rcases htot (E.trans (E.symm hxm) hxz) with hmz | hmz_eq | hzm
    · exact mem_insert_of_mem m₀ ⟨hmz, hzx⟩
    · exact mem_insert_iff.mpr (Or.inl hmz_eq.symm)
    · exact False.elim (hm_min z (E.trans (E.symm hxm) hxz) hzm)

private lemma foldedRay_iso {X : Type*} {E : Setoid X} (r : X → X → Prop)
    (hirr : ∀ x : X, ¬ r x x)
    (htot : ∀ {x y : X}, E x y → r x y ∨ x = y ∨ r y x)
    (htrans : ∀ {x y z : X}, r x y → r y z → r x z)
    (hfin : ∀ a b : X, {z : X | r a z ∧ r z b}.Finite)
    {x m₀ : X} (hxm : E x m₀) (hm_min : ∀ y : X, E m₀ y → ¬ r y m₀)
    (hInf : Infinite {y : X // E x y}) :
    ∃ e : {y : X // E x y} ≃ ℤ,
      ∀ a : {y : X // E x y}, e a = foldNat ({z : X | E a.1 z ∧ r z a.1}.ncard) := by
  let r_cls : {y : X // E x y} → {y : X // E x y} → Prop := fun a b ↦ r a.1 b.1
  obtain ⟨hbij, _⟩ := nat_bijective_of_least_finite_intervals r_cls
    (fun a ↦ hirr a.1) (fun hab hbc ↦ htrans hab hbc)
    (fun a b ↦ by
      rcases htot (E.trans (E.symm a.2) b.2) with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl (Subtype.ext h2))
      · exact Or.inr (Or.inr h3))
    (fun a b ↦ (hfin a.1 b.1).preimage Subtype.coe_injective.injOn)
    ⟨m₀, hxm⟩ (fun a ha ↦ hm_min a.1 (E.trans (E.symm hxm) a.2) ha)
  let idx : X → ℕ := fun y ↦ ({z : X | E y z ∧ r z y}).ncard
  have hidx_eq : ∀ a : {y : X // E x y}, {z : {y : X // E x y} | r_cls z a}.ncard = idx a.1 := by
    intro a
    have himg :
        Subtype.val '' {z : {y : X // E x y} | r_cls z a} = {z : X | E a.1 z ∧ r z a.1} := by
      ext z; simp only [Set.mem_image, mem_ofPred_eq, Subtype.exists, r_cls]
      exact ⟨fun ⟨w, hw, hwa, heq⟩ ↦ heq ▸ ⟨E.trans (E.symm a.2) hw, hwa⟩,
        fun ⟨haz, hza⟩ ↦ ⟨z, E.trans a.2 haz, hza, rfl⟩⟩
    dsimp only [idx]
    rw [← himg, Set.ncard_image_of_injective _ Subtype.coe_injective]
  have hbij' : Function.Bijective (fun a : {y : X // E x y} ↦ idx a.1) := by
    convert hbij using 1; ext a; exact (hidx_eq a).symm
  let e : {y : X // E x y} ≃ ℤ :=
    (Equiv.ofBijective (fun a : {y : X // E x y} ↦ idx a.1) hbij').trans foldNatEquiv
  exact ⟨e, fun _ ↦ rfl⟩

private def extremumSet {X : Type*} (E : Setoid X) (r : X → X → Prop) : Set X :=
  (Prod.fst '' {p : X × X | E p.1 p.2 ∧ r p.2 p.1})ᶜ

private def extremumSat {X : Type*} (E : Setoid X) (r : X → X → Prop) : Set X :=
  Prod.fst '' {p : X × X | E p.1 p.2 ∧ p.2 ∈ extremumSet E r}

private lemma mem_extremumSet {X : Type*} {E : Setoid X} {r : X → X → Prop} {x : X} :
    x ∈ extremumSet E r ↔ ∀ y : X, E x y → ¬ r y x := by
  simp only [extremumSet, Set.mem_compl_iff, Set.mem_image, Prod.exists, mem_ofPred_eq,
    not_exists, not_and]
  exact ⟨fun h y hxy hyx ↦ h x y ⟨hxy, hyx⟩ rfl,
    fun h _ y ⟨hxy, hyx⟩ heq ↦ by cases heq; exact h y hxy hyx⟩

private lemma mem_extremumSat {X : Type*} {E : Setoid X} {r : X → X → Prop} {x : X} :
    x ∈ extremumSat E r ↔ ∃ m₀ ∈ extremumSet E r, E x m₀ := by
  simp only [extremumSat, Set.mem_image, Prod.exists, mem_ofPred_eq]
  exact ⟨fun ⟨_, m₀, ⟨hxm, hm₀⟩, heq⟩ ↦ ⟨m₀, hm₀, heq ▸ hxm⟩,
    fun ⟨m₀, hm₀, hxm⟩ ↦ ⟨x, m₀, ⟨hxm, hm₀⟩, rfl⟩⟩

private lemma extremumSat_inv {X : Type*} {E : Setoid X} {r : X → X → Prop} {x y : X}
    (hxy : E x y) : x ∈ extremumSat E r ↔ y ∈ extremumSat E r := by
  simp only [mem_extremumSat]
  exact ⟨fun ⟨m₀, hm₀, hxm⟩ ↦ ⟨m₀, hm₀, E.trans (E.symm hxy) hxm⟩,
    fun ⟨m₀, hm₀, hym⟩ ↦ ⟨m₀, hm₀, E.trans hxy hym⟩⟩

private lemma measurableSet_extremumSat {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {E : Setoid X} (hE_graph : MeasurableSet {p : X × X | E p.1 p.2})
    (hE_cnt : ∀ x : X, {y : X | E x y}.Countable) {r : X → X → Prop}
    (hr_meas : MeasurableSet {p : X × X | r p.1 p.2}) :
    MeasurableSet (extremumSat E r) := by
  have hset : MeasurableSet (extremumSet E r) :=
    (MeasurableSet.fst_image_of_countable_verticalSection
      (hE_graph.inter (measurable_snd.prodMk measurable_fst hr_meas))
      fun x ↦ (hE_cnt x).mono fun _ hy ↦ (Descriptive.mem_verticalSection.mp hy).1).compl
  exact MeasurableSet.fst_image_of_countable_verticalSection
    (hE_graph.inter (measurable_snd hset))
    fun x ↦ (hE_cnt x).mono fun _ hy ↦ (Descriptive.mem_verticalSection.mp hy).1

/-- **Dougherty–Jackson–Kechris Borel $\zeta$-ordering theorem**: every aperiodic hyperfinite
Borel equivalence relation `E` on a standard Borel space `X` admits a Borel $\zeta$-order
`lt : X → X → Prop` (`Descriptive.IsBorelZetaOrder E lt`). -/
theorem IsHyperfiniteBorel.exists_borel_zetaOrder {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {E : Setoid X} (hE : E.IsHyperfiniteBorel) (hAp : E.IsAperiodic) :
    ∃ lt : X → X → Prop, Descriptive.IsBorelZetaOrder E lt := by
  by_cases hne : Nonempty X
  · classical
    -- Step 1: Prepend `⊥` to a finite Borel exhaustion and build the raw Borel order `rel0`.
    obtain ⟨F₀, hF₀⟩ := hE.exists_hasFiniteBorelExhaustion
    let F : ℕ → Setoid X := prependBot F₀
    have hF := hasFiniteBorelExhaustion_prependBot hF₀
    obtain ⟨hrel0_irrefl, hrel0_tot, hrel0_trans, hrel0_fin_Ioo⟩ :=
      rawOrder_properties hF rfl
    let rel0 : X → X → Prop := rawOrder F
    have hrel0_meas : MeasurableSet {p : X × X | rel0 p.1 p.2} :=
      measurableSet_rawOrder hF.isFiniteBorel
    have hE_graph_meas : MeasurableSet {p : X × X | E p.1 p.2} := hE.isBorel.measurableSet_setOf
    have hE_cnt : ∀ x : X, {y : X | E x y}.Countable := hE.isCountableBorel.countable_equivClass
    let rel0Rev : X → X → Prop := fun x y ↦ rel0 y x
    have hrel0Rev_meas : MeasurableSet {p : X × X | rel0Rev p.1 p.2} :=
      measurable_snd.prodMk measurable_fst hrel0_meas
    -- Step 2: Partition `X` into invariant Borel sets `X_omega`, `X_omegaStar`, and the rest.
    let X_omega : Set X := extremumSat E rel0
    let X_omegaStar : Set X := extremumSat E rel0Rev
    have hX_omega_meas : MeasurableSet X_omega :=
      measurableSet_extremumSat hE_graph_meas hE_cnt hrel0_meas
    have hX_omegaStar_meas : MeasurableSet X_omegaStar :=
      measurableSet_extremumSat hE_graph_meas hE_cnt hrel0Rev_meas
    have hdisj : Disjoint X_omega X_omegaStar := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      obtain ⟨m₀, hm₀, hxm⟩ := mem_extremumSat.mp hx1
      obtain ⟨M₀, hM₀, hxM⟩ := mem_extremumSat.mp hx2
      refine hAp x (((hrel0_fin_Ioo m₀ M₀).insert M₀).insert m₀ |>.subset fun y hxy ↦ ?_)
      have hmy : E m₀ y := E.trans (E.symm hxm) hxy
      have hMy : E M₀ y := E.trans (E.symm hxM) hxy
      rcases hrel0_tot hmy with h1 | h2 | h3
      · rcases hrel0_tot hMy with h1' | h2' | h3'
        · exact False.elim (mem_extremumSet.mp hM₀ y hMy h1')
        · exact mem_insert_of_mem m₀ (mem_insert_iff.mpr (Or.inl h2'.symm))
        · exact mem_insert_of_mem m₀ (mem_insert_of_mem M₀ ⟨h1, h3'⟩)
      · exact mem_insert_iff.mpr (Or.inl h2.symm)
      · exact False.elim (mem_extremumSet.mp hm₀ y hmy h3)
    -- Step 3: Build measurable folded `ℤ`-indexings on `X_omega` and `X_omegaStar`.
    let idxOmega : X → ℕ := fun x ↦ ({z : X | E x z ∧ rel0 z x}).ncard
    let idxOmegaStar : X → ℕ := fun x ↦ ({z : X | E x z ∧ rel0Rev z x}).ncard
    have hrev_tot : ∀ {x y : X}, E x y → rel0Rev x y ∨ x = y ∨ rel0Rev y x := fun hxy ↦
      (hrel0_tot hxy).elim (fun h ↦ Or.inr (Or.inr h)) fun h ↦
        h.elim (fun h ↦ Or.inr (Or.inl h)) fun h ↦ Or.inl h
    have hrev_fin : ∀ a b : X, {z : X | rel0Rev a z ∧ rel0Rev z b}.Finite := fun a b ↦ by
      change {z : X | rel0 z a ∧ rel0 b z}.Finite
      convert hrel0_fin_Ioo b a using 1; ext z; exact and_comm
    have hgOmega_meas : Measurable (fun x ↦ foldNat (if x ∈ X_omega then idxOmega x else 0)) :=
      measurableSet_foldIdx hE_cnt hX_omega_meas (hE_graph_meas.inter hrel0Rev_meas)
        (fun _ _ h ↦ h.1) (fun x hx ↦ let ⟨m₀, hm₀, hxm⟩ := mem_extremumSat.mp hx
          foldedRay_finite rel0 hrel0_tot hrel0_fin_Ioo hxm (mem_extremumSet.mp hm₀))
        (fun x ↦ if x ∈ X_omega then idxOmega x else 0)
        (fun x hx ↦ by simp [hx]; rfl) (fun x hx ↦ by simp [hx])
    have hgOmegaStar_meas :
        Measurable (fun x ↦ foldNat (if x ∈ X_omegaStar then idxOmegaStar x else 0)) :=
      measurableSet_foldIdx hE_cnt hX_omegaStar_meas (hE_graph_meas.inter hrel0_meas)
        (fun _ _ h ↦ h.1) (fun x hx ↦ let ⟨M₀, hM₀, hxM⟩ := mem_extremumSat.mp hx
          foldedRay_finite rel0Rev hrev_tot hrev_fin hxM (mem_extremumSet.mp hM₀))
        (fun x ↦ if x ∈ X_omegaStar then idxOmegaStar x else 0)
        (fun x hx ↦ by simp [hx]; rfl) (fun x hx ↦ by simp [hx])
    -- Step 4: Assemble the piecewise Borel subrelation `zetaLT` and prove measurability.
    let gOmega : X → ℤ := fun x ↦ foldNat (if x ∈ X_omega then idxOmega x else 0)
    let gOmegaStar : X → ℤ := fun x ↦ foldNat (if x ∈ X_omegaStar then idxOmegaStar x else 0)
    let zetaLT : X → X → Prop := fun x y ↦ E x y ∧
      ((x ∈ X_omega ∧ gOmega x < gOmega y) ∨
       (x ∈ X_omegaStar ∧ gOmegaStar x < gOmegaStar y) ∨
       (x ∉ X_omega ∧ x ∉ X_omegaStar ∧ rel0 x y))
    refine ⟨zetaLT, ?_, fun {x y} hxy ↦ hxy.1, fun x ↦ ?_⟩
    · have heq : {p : X × X | zetaLT p.1 p.2} = {p : X × X | E p.1 p.2} ∩
          (({p : X × X | p.1 ∈ X_omega} ∩ {p : X × X | gOmega p.1 < gOmega p.2}) ∪
           ({p : X × X | p.1 ∈ X_omegaStar} ∩ {p : X × X | gOmegaStar p.1 < gOmegaStar p.2}) ∪
           (({p : X × X | p.1 ∈ X_omega}ᶜ ∩ {p : X × X | p.1 ∈ X_omegaStar}ᶜ) ∩
             {p : X × X | rel0 p.1 p.2})) := by
        ext ⟨x, y⟩
        simp only [mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff, zetaLT]
        tauto
      exact heq ▸ hE_graph_meas.inter
        ((((measurable_fst hX_omega_meas).inter (measurableSet_lt (hgOmega_meas.comp measurable_fst)
          (hgOmega_meas.comp measurable_snd))).union
          ((measurable_fst hX_omegaStar_meas).inter (measurableSet_lt
            (hgOmegaStar_meas.comp measurable_fst) (hgOmegaStar_meas.comp measurable_snd)))).union
          (((measurable_fst hX_omega_meas).compl.inter
            (measurable_fst hX_omegaStar_meas).compl).inter hrel0_meas))
    · -- Step 5: Verify an order isomorphism onto `ℤ` on each `E`-class across the three pieces.
      have hInf : Infinite {y : X // E x y} := (hAp x).to_subtype
      by_cases hx1 : x ∈ X_omega
      · obtain ⟨m₀, hm₀, hxm⟩ := mem_extremumSat.mp hx1
        obtain ⟨e, he_val⟩ := foldedRay_iso rel0 hrel0_irrefl hrel0_tot hrel0_trans
          hrel0_fin_Ioo hxm (mem_extremumSet.mp hm₀) hInf
        refine ⟨e, fun a b ↦ ?_⟩
        have ha_om : a.1 ∈ X_omega := (extremumSat_inv a.2).mp hx1
        have hb_om : b.1 ∈ X_omega := (extremumSat_inv b.2).mp hx1
        have ha_not : a.1 ∉ X_omegaStar := fun h ↦ Set.disjoint_left.mp hdisj ha_om h
        have hea : e a = gOmega a.1 := by simp [gOmega, ha_om, he_val a, idxOmega]
        have heb : e b = gOmega b.1 := by simp [gOmega, hb_om, he_val b, idxOmega]
        simp [zetaLT, E.trans (E.symm a.2) b.2, ha_om, ha_not, hea, heb]
      · by_cases hx2 : x ∈ X_omegaStar
        · obtain ⟨M₀, hM₀, hxM⟩ := mem_extremumSat.mp hx2
          obtain ⟨e, he_val⟩ := foldedRay_iso rel0Rev hrel0_irrefl hrev_tot
            (fun h1 h2 ↦ hrel0_trans h2 h1) hrev_fin hxM (mem_extremumSet.mp hM₀) hInf
          refine ⟨e, fun a b ↦ ?_⟩
          have ha_oms : a.1 ∈ X_omegaStar := (extremumSat_inv a.2).mp hx2
          have hb_oms : b.1 ∈ X_omegaStar := (extremumSat_inv b.2).mp hx2
          have ha_not : a.1 ∉ X_omega := fun h ↦ Set.disjoint_left.mp hdisj h ha_oms
          have hea : e a = gOmegaStar a.1 := by simp [gOmegaStar, ha_oms, he_val a, idxOmegaStar]
          have heb : e b = gOmegaStar b.1 := by simp [gOmegaStar, hb_oms, he_val b, idxOmegaStar]
          simp [zetaLT, E.trans (E.symm a.2) b.2, ha_not, ha_oms, hea, heb]
        · have hno_min : ∀ a : {y : X // E x y}, ∃ b : {y : X // E x y}, rel0 b.1 a.1 := fun a ↦ by
            have ha_not : a.1 ∉ extremumSet E rel0 :=
              fun hm ↦ hx1 (mem_extremumSat.mpr ⟨a.1, hm, a.2⟩)
            have hex : ∃ y : X, E a.1 y ∧ rel0 y a.1 := by
              by_contra hnone; push Not at hnone; exact ha_not (mem_extremumSet.mpr hnone)
            let ⟨y, hay, hya⟩ := hex; exact ⟨⟨y, E.trans a.2 hay⟩, hya⟩
          have hno_max : ∀ a : {y : X // E x y}, ∃ b : {y : X // E x y}, rel0 a.1 b.1 := fun a ↦ by
            have ha_not : a.1 ∉ extremumSet E rel0Rev :=
              fun hm ↦ hx2 (mem_extremumSat.mpr ⟨a.1, hm, a.2⟩)
            have hex : ∃ y : X, E a.1 y ∧ rel0 a.1 y := by
              by_contra hnone; push Not at hnone; exact ha_not (mem_extremumSet.mpr hnone)
            let ⟨y, hay, hay'⟩ := hex; exact ⟨⟨y, E.trans a.2 hay⟩, hay'⟩
          obtain ⟨e, he⟩ := equiv_int_of_orderProperties ⟨x, E.refl x⟩
            (fun a b : {y : X // E x y} ↦ rel0 a.1 b.1) (fun a ↦ hrel0_irrefl a.1)
            (fun hab hbc ↦ hrel0_trans hab hbc) (fun a b ↦ by
              rcases hrel0_tot (E.trans (E.symm a.2) b.2) with h1 | h2 | h3
              · exact Or.inl h1
              · exact Or.inr (Or.inl (Subtype.ext h2))
              · exact Or.inr (Or.inr h3))
            hno_max hno_min (fun a b ↦ (hrel0_fin_Ioo a.1 b.1).preimage Subtype.coe_injective.injOn)
          refine ⟨e, fun a b ↦ ?_⟩
          have ha_not1 : a.1 ∉ X_omega := fun h ↦ hx1 ((extremumSat_inv a.2).mpr h)
          have ha_not2 : a.1 ∉ X_omegaStar := fun h ↦ hx2 ((extremumSat_inv a.2).mpr h)
          simp [zetaLT, E.trans (E.symm a.2) b.2, ha_not1, ha_not2, he a b]
  · have hEmpty : IsEmpty X := not_nonempty_iff.mp hne
    refine ⟨fun _ _ ↦ False, MeasurableSet.empty, fun {x} _ ↦ (hEmpty.false x).elim,
      fun x ↦ (hEmpty.false x).elim⟩

/-- Explicit `OrderIso` corollary of `Setoid.IsHyperfiniteBorel.exists_borel_zetaOrder`: every
aperiodic hyperfinite Borel equivalence relation `E` on a standard Borel space `X` admits a Borel
subrelation `lt` inducing on each `E`-class `{y : X // E x y}` a `LinearOrder` isomorphic to
`(ℤ, <)`. -/
theorem IsHyperfiniteBorel.exists_borel_zetaOrder_orderIso {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {E : Setoid X} (hE : E.IsHyperfiniteBorel) (hAp : E.IsAperiodic) :
    ∃ lt : X → X → Prop,
      MeasurableSet {p : X × X | lt p.1 p.2} ∧
      (∀ {x y : X}, lt x y → E x y) ∧
      ∀ x : X, ∃ (inst : LinearOrder {y : X // E x y}),
        (∀ a b : {y : X // E x y}, @LT.lt _ inst.toLT a b ↔ lt a.1 b.1) ∧
        @Nonempty (@OrderIso {y : X // E x y} ℤ inst.toLE inferInstance) := by
  obtain ⟨lt, hlt⟩ := hE.exists_borel_zetaOrder hAp
  refine ⟨lt, hlt.measurableSet_rel, fun hxy ↦ hlt.rel_equiv hxy, fun x ↦ ?_⟩
  exact ⟨hlt.classLinearOrder x, fun a b ↦ hlt.classLinearOrder_lt_iff x a b,
    hlt.nonempty_orderIso_int x⟩

end ZetaOrderTheorem

/-! ### 4. Positive and negative witnesses -/

section EZeroWitness

/-- Positive `[Nontrivial]` witness on Cantor space `ℕ → Bool`: `TauCeti.eZero` admits a Borel
$\zeta$-order. -/
theorem exists_borel_zetaOrder_eZero :
    ∃ lt : (ℕ → Bool) → (ℕ → Bool) → Prop,
      Descriptive.IsBorelZetaOrder TauCeti.eZero lt :=
  isHyperfiniteBorel_eZero.exists_borel_zetaOrder isAperiodic_eZero

end EZeroWitness

end Setoid

namespace Descriptive

section NegativeWitnesses

/-- Negative sharpness witness on `ℕ`: equality `(⊥ : Setoid ℕ)` is not aperiodic. -/
theorem not_isAperiodic_bot_nat : ¬ (⊥ : Setoid ℕ).IsAperiodic :=
  fun h ↦ h 0 (by simp [eq_comm])

/-- Negative sharpness witness on `ℕ`: `(⊥ : Setoid ℕ)` admits no Borel $\zeta$-order (every
class has size `1`, so no class can be order-isomorphic to `ℤ`). -/
theorem not_exists_borelZetaOrder_bot_nat :
    ¬ ∃ lt : ℕ → ℕ → Prop, IsBorelZetaOrder (⊥ : Setoid ℕ) lt := by
  rintro ⟨lt, hlt⟩
  exact not_isAperiodic_bot_nat hlt.isAperiodic

/-- Negative witness on `ℕ`: the usual strict order `(<)` on `ℕ` is not a Borel $\zeta$-order
for `(⊤ : Setoid ℕ)` because `0` has no predecessor. -/
theorem not_isBorelZetaOrder_nat_lt :
    ¬ IsBorelZetaOrder (⊤ : Setoid ℕ) (· < ·) := by
  intro h
  obtain ⟨y, -, hy⟩ := h.exists_lt 0
  omega

end NegativeWitnesses

end Descriptive
