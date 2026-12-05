module

public import PaperLib.Algebra.MonoidAlgebra.SemilatticeAlgebra.Boolean
public import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.Order.WithBot

import PaperLib.Order.BooleanAlgebra.Atomic
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Upper-Even Subsets, Atoms of `V(L)`, Parity Hyperplanes, and Finite Meet-Semilattices

This module classifies the atoms of `V(L) = PaperLib.FormalSum.SemilatticeAlgebra (ZMod 2) L` for
any finite bounded lattice `L` (and more generally any finite meet-semilattice with top) without
assuming distributivity or modularity, develops the atom-coordinate hyperplanes `P_l(L)` and
parity-check code `P_⊥(L)`, and extends the Boolean algebra structure and atom classification to
arbitrary finite meet-semilattices `S` via Mathlib's top-adjunction `WithTop S`:

1. **Upper-even subsets of finite posets with top**: `PaperLib.Order.existsUnique_upperEvenFinset`
   constructs the unique subset `PaperLib.Order.upperEvenFinset D` (`a^*(D)`) of any finite poset
   `D` with top element `⊤` satisfying `⊤ ∈ PaperLib.Order.upperEvenFinset D` and
   `Even {x ∈ PaperLib.Order.upperEvenFinset D | m ≤ x}.ncard` for every `m ≠ ⊤`.
2. **Atoms of `V(L)`**: for any finite meet-semilattice `L` with top,
   `PaperLib.FormalSum.SemilatticeAlgebra.latticeAtom l` (`a^l`) is an atom of `V(L)`
   (`isAtom_latticeAtom`), every atom `b` equals `latticeAtom (minMulIndex b)`, and when `L` is a
   bounded lattice `minMulIndex` agrees with `supSupport` (`⋁ b`), yielding the canonical bijection
   `PaperLib.FormalSum.SemilatticeAlgebra.atomEquiv : L ≃ {a : V(L) // IsAtom a}`.
3. **Atom-coordinate hyperplanes and parity-check codes**:
   `PaperLib.FormalSum.SemilatticeAlgebra.atomCoord l` (`|x|_l`) and
   `PaperLib.FormalSum.SemilatticeAlgebra.paritySublattice l` (`P_l(L)`) satisfy
   `paritySublattice l = Set.Iic (latticeAtom l + 1)`, the closed-interval splitting identities
   `Icc_inter_paritySublattice` and `Icc_diff_paritySublattice`, the top coordinate formula
   `atomCoord_top` (`|x|_⊤ = x.coeff ⊤`), and when `[BoundedOrder L]` the bottom parity-check
   formula `atomCoord_bot` (`x ∈ P_⊥(L) ↔ Even x.support.card`).
4. **Finite meet-semilattices without top (`WithTop S`)**: Mathlib's top-adjunction `WithTop S`
   carries explicit bounded-lattice operations `withTopLattice` and `withTopBoundedOrder`, and
   `embedAdjoinTop : V(S) →ₙ+* V(WithTop S)` identifies `V(S)` onto
   `paritySublattice (⊤ : WithTop S) = Set.Iic (of ⊤ + latticeAtom ⊤)`, equipping `V(S)` with
   `finiteBooleanRing`, `finiteBooleanAlgebra`, `orderIsoAdjoinTopIic`, and `finiteAtomEquiv`.

## Main definitions

- `PaperLib.Order.upperEvenFinset`: unique upper-even subset of a finite poset with top.
- `PaperLib.FormalSum.SemilatticeAlgebra.supSupport`,
  `PaperLib.FormalSum.SemilatticeAlgebra.latticeAtom`,
  `PaperLib.FormalSum.SemilatticeAlgebra.atomEquiv`: support supremum, canonical atoms `a^l`, and
  atom bijection of `V(L)`.
- `PaperLib.FormalSum.SemilatticeAlgebra.atomCoord`,
  `PaperLib.FormalSum.SemilatticeAlgebra.paritySublattice`: atom-coordinate functionals and
  codimension-one parity hyperplanes.
- `PaperLib.FormalSum.SemilatticeAlgebra.withTopLattice`,
  `PaperLib.FormalSum.SemilatticeAlgebra.withTopBoundedOrder`,
  `PaperLib.FormalSum.SemilatticeAlgebra.embedAdjoinTop`,
  `PaperLib.FormalSum.SemilatticeAlgebra.retractAdjoinTop`,
  `PaperLib.FormalSum.SemilatticeAlgebra.finiteOne`,
  `PaperLib.FormalSum.SemilatticeAlgebra.finiteBooleanRing`,
  `PaperLib.FormalSum.SemilatticeAlgebra.finiteBooleanAlgebra`,
  `PaperLib.FormalSum.SemilatticeAlgebra.orderIsoAdjoinTopIic`,
  `PaperLib.FormalSum.SemilatticeAlgebra.finiteAtomEquiv`: Boolean algebra and atom bijection for
  finite meet-semilattices via `WithTop S`.

## Main results

- `PaperLib.Order.existsUnique_upperEvenFinset`, `PaperLib.Order.upperEvenFinset_spec`,
  `PaperLib.Order.upperEvenFinset_unique`: existence and uniqueness of upper-even subsets.
- `PaperLib.FormalSum.SemilatticeAlgebra.of_mul_eq_zero_of_isAtom_of_lt`,
  `PaperLib.FormalSum.SemilatticeAlgebra.supSupport_latticeAtom`,
  `PaperLib.FormalSum.SemilatticeAlgebra.latticeAtom_bot`,
  `PaperLib.FormalSum.SemilatticeAlgebra.latticeAtom_of_isAtom`,
  `PaperLib.FormalSum.SemilatticeAlgebra.isAtom_latticeAtom`,
  `PaperLib.FormalSum.SemilatticeAlgebra.latticeAtom_of_isAtom_orderTop`,
  `PaperLib.FormalSum.SemilatticeAlgebra.setOf_isAtom`,
  `PaperLib.FormalSum.SemilatticeAlgebra.card_zmod_two_eq_two_pow`: classification of atoms of
  `V(L)`.
- `PaperLib.FormalSum.SemilatticeAlgebra.paritySublattice_eq_Iic`,
  `PaperLib.FormalSum.SemilatticeAlgebra.Icc_inter_paritySublattice`,
  `PaperLib.FormalSum.SemilatticeAlgebra.Icc_diff_paritySublattice`,
  `PaperLib.FormalSum.SemilatticeAlgebra.atomCoord_bot`,
  `PaperLib.FormalSum.SemilatticeAlgebra.mem_paritySublattice_bot_iff`,
  `PaperLib.FormalSum.SemilatticeAlgebra.atomCoord_top`: hyperplane interval splitting and
  parity-check code.
- `PaperLib.FormalSum.SemilatticeAlgebra.range_embedAdjoinTop_eq_paritySublattice`,
  `PaperLib.FormalSum.SemilatticeAlgebra.range_embedAdjoinTop_eq_Iic`,
  `PaperLib.FormalSum.SemilatticeAlgebra.setOf_coe_isAtom_adjoinTopIic`: top-adjunction range and
  atom identification.

## References

- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511805967`.
- R. Gilmer, *Commutative Semigroup Rings*, University of Chicago Press, Chicago, 1984.
- L. Solomon, *The Burnside algebra of a finite group*, J. Combinatorial Theory **2** (1967),
  no. 4, 603–615, `doi:10.1016/s0021-9800(67)80064-4`.

## Tags

semilattice algebra, Boolean algebra, atoms, parity hyperplane, upper-even subset
-/

public section

/-! ### Upper-even subsets of finite posets with top -/

namespace PaperLib.Order

section UpperEvenFinset

/-- In any finite partially ordered set `D` with greatest element `⊤`, there exists a unique finite
subset `s : Finset D` such that `⊤ ∈ s` and `{x ∈ s | m ≤ x}` has even cardinality for every
`m ≠ ⊤`. -/
theorem existsUnique_upperEvenFinset (D : Type*) [PartialOrder D] [OrderTop D] [Finite D] :
    ∃! s : Finset D, ⊤ ∈ s ∧ ∀ m : D, m ≠ ⊤ → Even {x : D | x ∈ s ∧ m ≤ x}.ncard := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  let wf : WellFounded (fun x y : D ↦ y < x) := wellFounded_gt
  let memFn : D → Bool :=
    wf.fix fun m rec ↦
      if m = ⊤ then true
      else decide (Odd (Finset.univ.attach.filter
        (fun x ↦ if h : m < x.1 then rec x.1 h = true else false)).card)
  let s₀ : Finset D := Finset.univ.filter (fun x ↦ memFn x = true)
  have hmemFn : ∀ m : D,
      (m ∈ s₀) ↔ (if m = ⊤ then True else Odd (s₀.filter (m < ·)).card) := by
    intro m
    have hfix : memFn m =
        (if m = ⊤ then true
         else decide (Odd (Finset.univ.attach.filter
           (fun x ↦ if _ : m < x.1 then memFn x.1 = true else false)).card)) := wf.fix_eq _ m
    simp only [s₀, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfix]
    by_cases hm : m = ⊤
    · simp [hm]
    · simp only [hm, ↓reduceIte, decide_eq_true_eq]
      have hcard :
          (Finset.univ.attach.filter
            (fun x : {x : D // x ∈ (Finset.univ : Finset D)} ↦
              if _ : m < x.1 then memFn x.1 = true else false)).card =
          ((Finset.univ.filter (fun x ↦ memFn x = true)).filter (m < ·)).card := by
        rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
        congr 1; ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_univ, exists_true_left]
        by_cases hmx : m < x <;> simp [hmx, and_comm]
      rw [hcard]
  have hn_eq : ∀ (s : Finset D) (m : D),
      {x : D | x ∈ s ∧ m ≤ x}.ncard = (s.filter (m ≤ ·)).card := by
    intro s m; rw [← Finset.coe_filter, Set.ncard_coe_finset]
  have hsplit : ∀ (s : Finset D) (m : D),
      (s.filter (m ≤ ·)).card = (if m ∈ s then 1 else 0) + (s.filter (m < ·)).card := by
    intro s m
    by_cases hms : m ∈ s
    · have hins : s.filter (m ≤ ·) = insert m (s.filter (m < ·)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hxs, hmx⟩ ↦ (eq_or_lt_of_le hmx).imp Eq.symm (fun hlt ↦ ⟨hxs, hlt⟩),
          fun h ↦ h.elim (fun hxm ↦ ⟨hxm ▸ hms, hxm ▸ le_rfl⟩)
            (fun ⟨hxs, hlt⟩ ↦ ⟨hxs, hlt.le⟩)⟩
      have hcard_ins : (s.filter (m ≤ ·)).card = 1 + (s.filter (m < ·)).card := by
        rw [hins, Finset.card_insert_of_notMem (by simp), add_comm]
      simp [hms, hcard_ins]
    · have heq : s.filter (m ≤ ·) = s.filter (m < ·) := by
        ext x; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hxs, hmx⟩ ↦ ⟨hxs, lt_of_le_of_ne hmx fun h ↦ hms (h ▸ hxs)⟩,
          fun ⟨hxs, hlt⟩ ↦ ⟨hxs, hlt.le⟩⟩
      simp [hms, heq]
  have hs₀ : ⊤ ∈ s₀ ∧ ∀ m : D, m ≠ ⊤ → Even {x : D | x ∈ s₀ ∧ m ≤ x}.ncard := by
    refine ⟨(hmemFn ⊤).mpr (by simp), fun m hm ↦ ?_⟩
    rw [hn_eq, hsplit]
    have hiff : m ∈ s₀ ↔ Odd (s₀.filter (m < ·)).card := by simpa [hm] using hmemFn m
    by_cases hms : m ∈ s₀
    · simp only [hms, ↓reduceIte]; obtain ⟨k, hk⟩ := hiff.mp hms; exact ⟨k + 1, by omega⟩
    · simp only [hms, ↓reduceIte, zero_add]; exact Nat.not_odd_iff_even.mp (mt hiff.mpr hms)
  refine ⟨s₀, hs₀, fun s ⟨htop, heven⟩ ↦ Finset.ext fun m ↦
    wf.induction (C := fun m ↦ m ∈ s ↔ m ∈ s₀) m fun m ih ↦ ?_⟩
  by_cases hm : m = ⊤
  · subst hm; exact ⟨fun _ ↦ hs₀.1, fun _ ↦ htop⟩
  · have hfilt : s.filter (m < ·) = s₀.filter (m < ·) := by
      ext x; simp only [Finset.mem_filter, and_congr_left_iff]; exact fun hmx ↦ ih x hmx
    have he₁ := heven m hm; have he₂ := hs₀.2 m hm
    rw [hn_eq, hsplit, hfilt] at he₁; rw [hn_eq, hsplit] at he₂
    by_cases hms : m ∈ s <;> by_cases hms₀ : m ∈ s₀ <;> simp only [hms, ↓reduceIte] at he₁ <;>
      simp only [hms₀, ↓reduceIte] at he₂
    · simp [hms, hms₀]
    · obtain ⟨k₁, hk₁⟩ := he₁; obtain ⟨k₂, hk₂⟩ := he₂; omega
    · obtain ⟨k₁, hk₁⟩ := he₁; obtain ⟨k₂, hk₂⟩ := he₂; omega
    · simp [hms, hms₀]

/-- The unique upper-even finite subset `a^*(D)` of a finite poset `D` with greatest element `⊤`.
-/
noncomputable def upperEvenFinset (D : Type*) [PartialOrder D] [OrderTop D] [Finite D] :
    Finset D := (existsUnique_upperEvenFinset D).choose

/-- Defining specification of `Order.upperEvenFinset D`. -/
theorem upperEvenFinset_spec (D : Type*) [PartialOrder D] [OrderTop D] [Finite D] :
    ⊤ ∈ upperEvenFinset D ∧
      ∀ m : D, m ≠ ⊤ → Even {x : D | x ∈ upperEvenFinset D ∧ m ≤ x}.ncard :=
  (existsUnique_upperEvenFinset D).choose_spec.1

@[simp] theorem mem_upperEvenFinset_top (D : Type*) [PartialOrder D] [OrderTop D] [Finite D] :
    (⊤ : D) ∈ upperEvenFinset D := (upperEvenFinset_spec D).1

/-- For every `m ≠ ⊤` in a finite poset `D` with top, `{x ∈ Order.upperEvenFinset D | m ≤ x}`
has even cardinality. -/
theorem even_ncard_upperEvenFinset {D : Type*} [PartialOrder D] [OrderTop D] [Finite D]
    {m : D} (hm : m ≠ ⊤) : Even {x : D | x ∈ upperEvenFinset D ∧ m ≤ x}.ncard :=
  (upperEvenFinset_spec D).2 m hm

/-- Filter-cardinality version of `Order.even_ncard_upperEvenFinset`. -/
theorem even_card_filter_upperEvenFinset {D : Type*} [PartialOrder D] [OrderTop D] [Finite D]
    {m : D} [DecidablePred (fun x : D ↦ m ≤ x)] (hm : m ≠ ⊤) :
    Even ((upperEvenFinset D).filter (fun x ↦ m ≤ x)).card := by
  have hncard : {x : D | x ∈ upperEvenFinset D ∧ m ≤ x}.ncard =
      ((upperEvenFinset D).filter (fun x ↦ m ≤ x)).card := by
    rw [← Finset.coe_filter, Set.ncard_coe_finset]
  exact hncard ▸ even_ncard_upperEvenFinset hm

/-- Uniqueness of `Order.upperEvenFinset D`: any `s : Finset D` containing `⊤` with even
principal-filter intersections above all `m ≠ ⊤` equals `Order.upperEvenFinset D`. -/
theorem upperEvenFinset_unique {D : Type*} [PartialOrder D] [OrderTop D] [Finite D]
    {s : Finset D} (htop : ⊤ ∈ s)
    (heven : ∀ m : D, m ≠ ⊤ → Even {x : D | x ∈ s ∧ m ≤ x}.ncard) :
    s = upperEvenFinset D :=
  (existsUnique_upperEvenFinset D).choose_spec.2 s ⟨htop, heven⟩

end UpperEvenFinset

end PaperLib.Order

/-! ### Support supremum and classification of atoms of `V(L)` -/

namespace PaperLib.FormalSum

namespace SemilatticeAlgebra

open PaperLib.Order

section BoundedLattice

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- The supremum `⋁ x = x.support.sup id` in `L` of the finite support of `x : V(L)`. -/
def supSupport (x : SemilatticeAlgebra (ZMod 2) L) : L := x.support.sup id

lemma supSupport_def (x : SemilatticeAlgebra (ZMod 2) L) : supSupport x = x.support.sup id := by rfl

@[simp, grind =] theorem supSupport_zero :
    supSupport (0 : SemilatticeAlgebra (ZMod 2) L) = ⊥ := by
  rw [supSupport_def, support_zero, Finset.sup_empty]

@[simp, grind =] theorem supSupport_of (l : L) : supSupport (of (R := ZMod 2) l) = l := by
  rw [supSupport_def, support_of, Finset.sup_singleton, id_eq]

theorem le_supSupport_of_mem_support {x : SemilatticeAlgebra (ZMod 2) L} {l : L}
    (hl : l ∈ x.support) : l ≤ supSupport x := Finset.le_sup (f := id) hl

/-- **Annihilation below the support supremum**: if `a` is an atom of `V(L)` and
`l < supSupport a`, then `of l * a = 0`. -/
theorem of_mul_eq_zero_of_isAtom_of_lt {a : SemilatticeAlgebra (ZMod 2) L} (ha : IsAtom a)
    {l : L} (hl : l < supSupport a) : of l * a = 0 := by
  rcases (isAtom_iff_forall_of_mul_mem.mp ha).2 l with heq | h0
  · exact False.elim (hl.not_ge (Finset.sup_le fun u hu ↦ le_of_mem_support_of_mul (heq ▸ hu)))
  · exact h0

end BoundedLattice

section LatticeAtomDefs

variable {L : Type*} [SemilatticeInf L] [Finite L]

/-- The canonical atom candidate `a^l = ∑ x ∈ a^*(l^↓), of x` in
`SemilatticeAlgebra (ZMod 2) L`. -/
noncomputable def latticeAtom (l : L) : SemilatticeAlgebra (ZMod 2) L :=
  ∑ x ∈ upperEvenFinset (Set.Iic l), of x.1

lemma latticeAtom_def (l : L) :
    latticeAtom l = ∑ x ∈ upperEvenFinset (Set.Iic l), of x.1 := by rfl

/-- Explicit support of `latticeAtom l` via `upperEvenFinset (Set.Iic l)`. -/
theorem support_latticeAtom (l : L) :
    (latticeAtom l).support =
      (upperEvenFinset (Set.Iic l)).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  have hsum : (∑ x ∈ upperEvenFinset (Set.Iic l), of (R := ZMod 2) x.1) =
      ∑ u ∈ (upperEvenFinset (Set.Iic l)).map ⟨Subtype.val, Subtype.val_injective⟩, of u :=
    (Finset.sum_map (upperEvenFinset (Set.Iic l)) ⟨Subtype.val, Subtype.val_injective⟩
      (fun u ↦ of (R := ZMod 2) u)).symm
  rw [latticeAtom_def, hsum, support_sum_of]

/-- The element `l` itself belongs to `(latticeAtom l).support`. -/
theorem mem_support_latticeAtom_self (l : L) : l ∈ (latticeAtom l).support := by
  rw [support_latticeAtom]
  exact Finset.mem_map.mpr ⟨⊤, mem_upperEvenFinset_top (Set.Iic l), rfl⟩

@[simp] theorem latticeAtom_ne_zero (l : L) : latticeAtom l ≠ 0 := fun h0 ↦
  Finset.notMem_empty l (support_zero (R := ZMod 2) (L := L) ▸ h0 ▸ mem_support_latticeAtom_self l)

/-- Every element in `(latticeAtom l).support` lies below `l`. -/
theorem le_of_mem_support_latticeAtom {l x : L} (hx : x ∈ (latticeAtom l).support) : x ≤ l := by
  rw [support_latticeAtom] at hx
  obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx; exact y.2

/-- For every `m < l`, `{x ∈ (latticeAtom l).support | m ≤ x}` has even cardinality. -/
theorem even_ncard_support_latticeAtom {l m : L} (hm : m < l) :
    Even {x : L | x ∈ (latticeAtom l).support ∧ m ≤ x}.ncard := by
  have hm_ne_top : (⟨m, hm.le⟩ : Set.Iic l) ≠ ⊤ := fun htop ↦ hm.ne (congrArg Subtype.val htop)
  have himg : {x : L | x ∈ (latticeAtom l).support ∧ m ≤ x} =
      Subtype.val '' {y : Set.Iic l | y ∈ upperEvenFinset (Set.Iic l) ∧ ⟨m, hm.le⟩ ≤ y} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, ← Subtype.coe_le_coe]
    refine ⟨fun ⟨hx, hmx⟩ ↦ ⟨x, le_of_mem_support_latticeAtom hx, ⟨?_, hmx⟩, rfl⟩,
      fun ⟨y, hyl, ⟨hy, hmy⟩, hyx⟩ ↦ hyx ▸ ⟨?_, hmy⟩⟩
    · rw [support_latticeAtom] at hx
      obtain ⟨z, hz, hzx⟩ := Finset.mem_map.mp hx
      have hzx' : z = ⟨x, le_of_mem_support_latticeAtom (support_latticeAtom l ▸
          Finset.mem_map.mpr ⟨z, hz, hzx⟩)⟩ := Subtype.ext hzx
      exact hzx' ▸ hz
    · rw [support_latticeAtom]; exact Finset.mem_map.mpr ⟨⟨y, hyl⟩, hy, rfl⟩
  rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  exact even_ncard_upperEvenFinset hm_ne_top

/-- Filter-cardinality version of `even_ncard_support_latticeAtom`. -/
theorem even_card_filter_support_latticeAtom {l m : L} [DecidablePred (fun x : L ↦ m ≤ x)]
    (hm : m < l) : Even ((latticeAtom l).support.filter (fun x ↦ m ≤ x)).card := by
  have hncard : {x : L | x ∈ (latticeAtom l).support ∧ m ≤ x}.ncard =
      ((latticeAtom l).support.filter (fun x ↦ m ≤ x)).card := by
    rw [← Finset.coe_filter, Set.ncard_coe_finset]
  exact hncard ▸ even_ncard_support_latticeAtom hm

/-- Support-uniqueness criterion for `latticeAtom l`. -/
theorem eq_latticeAtom_of_support {l : L} {x : SemilatticeAlgebra (ZMod 2) L}
    (hl : l ∈ x.support) (hle : ∀ u ∈ x.support, u ≤ l)
    (heven : ∀ m : L, m < l → Even {u : L | u ∈ x.support ∧ m ≤ u}.ncard) :
    x = latticeAtom l := by
  classical
  let _ : Fintype (Set.Iic l) := Fintype.ofFinite (Set.Iic l)
  let s : Finset (Set.Iic l) := Finset.univ.filter (fun y : Set.Iic l ↦ y.1 ∈ x.support)
  have hs_even : ∀ m : Set.Iic l, m ≠ ⊤ → Even {y : Set.Iic l | y ∈ s ∧ m ≤ y}.ncard := by
    intro m hm
    have hml : m.1 < l := lt_of_le_of_ne m.2 (fun h ↦ hm (Subtype.ext h))
    have himg : Subtype.val '' {y : Set.Iic l | y ∈ s ∧ m ≤ y} =
        {u : L | u ∈ x.support ∧ m.1 ≤ u} := by
      ext u; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, s, Finset.mem_filter,
        Finset.mem_univ, true_and, ← Subtype.coe_le_coe]
      exact ⟨fun ⟨y, _, ⟨hy, hmy⟩, hyu⟩ ↦ hyu ▸ ⟨hy, hmy⟩,
        fun ⟨hu, hmu⟩ ↦ ⟨u, hle u hu, ⟨hu, hmu⟩, rfl⟩⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
    exact heven m.1 hml
  have hsu : s = upperEvenFinset (Set.Iic l) :=
    upperEvenFinset_unique (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩) hs_even
  apply (supportEquiv L).injective
  simp only [supportEquiv_apply]
  rw [support_latticeAtom, ← hsu]
  ext u; simp only [Finset.mem_map, s, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, Subtype.exists]
  exact ⟨fun hu ↦ ⟨u, hle u hu, hu, rfl⟩, fun ⟨_, _, hy, hyu⟩ ↦ hyu ▸ hy⟩

/-- When `l ≤ m`, multiplying `latticeAtom l` by `of m` fixes `latticeAtom l`. -/
theorem of_mul_latticeAtom_of_le {l m : L} (h : l ≤ m) :
    of m * latticeAtom l = latticeAtom l := by
  conv_lhs => rw [← sum_support_of (latticeAtom l)]
  conv_rhs => rw [← sum_support_of (latticeAtom l)]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [of_mul_of, inf_eq_right.mpr ((le_of_mem_support_latticeAtom hx).trans h)]

/-- When `¬ (l ≤ m)`, multiplying `latticeAtom l` by `of m` yields `0`. -/
theorem of_mul_latticeAtom_of_not_le {l m : L} (h : ¬ l ≤ m) :
    of m * latticeAtom l = 0 := by
  let m' : L := m ⊓ l
  have hm'_lt : m' < l := lt_of_le_of_ne inf_le_right fun heq ↦ h (inf_eq_right.mp heq)
  have hred : of m * latticeAtom l = of m' * latticeAtom l := by
    conv_lhs => rw [← sum_support_of (latticeAtom l)]
    conv_rhs => rw [← sum_support_of (latticeAtom l)]
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [of_mul_of, of_mul_of]
    exact congrArg of ((congrArg (m ⊓ ·)
      (inf_eq_right.mpr (le_of_mem_support_latticeAtom hx)).symm).trans (inf_assoc m l x).symm)
  rw [hred]
  refine eq_zero_of_forall_coeff_of_mul_self_eq_zero fun u hu ↦ ?_
  have hum' : u ≤ m' := le_of_mem_support_of_mul hu
  have hmul : of u * (of m' * latticeAtom l) = of u * latticeAtom l := by
    rw [← mul_assoc, of_mul_of, inf_eq_left.mpr hum']
  rw [hmul, coeff_of_mul_self]
  exact ZMod.natCast_eq_zero_iff_even.mpr (even_ncard_support_latticeAtom (hum'.trans_lt hm'_lt))

/-- Multiplication of `latticeAtom l` by `of m` detects `l ≤ m`. -/
theorem of_mul_latticeAtom_eq_iff {l m : L} :
    of m * latticeAtom l = latticeAtom l ↔ l ≤ m := by
  refine ⟨fun heq ↦ by_contra fun hnot ↦ ?_, of_mul_latticeAtom_of_le⟩
  rw [of_mul_latticeAtom_of_not_le hnot] at heq
  exact latticeAtom_ne_zero l heq.symm

end LatticeAtomDefs

section FiniteOrderTop

variable {L : Type*} [SemilatticeInf L] [OrderTop L] [Finite L]

/-- **Every `latticeAtom l` is an atom of `SemilatticeAlgebra (ZMod 2) L`** for any finite
meet-semilattice with top (without assuming distributivity, modularity, or bottom). -/
theorem isAtom_latticeAtom (l : L) : IsAtom (latticeAtom l) := by
  rw [isAtom_iff_forall_of_mul_mem]
  refine ⟨latticeAtom_ne_zero l, fun m ↦ ?_⟩
  by_cases hlm : l ≤ m
  · exact Or.inl (of_mul_latticeAtom_of_le hlm)
  · exact Or.inr (of_mul_latticeAtom_of_not_le hlm)

/-- For any atom `a` of `SemilatticeAlgebra (ZMod 2) L` where `[SemilatticeInf L] [OrderTop L]
[Finite L]`, there exists a unique `l : L` such that `a = latticeAtom l`. -/
theorem latticeAtom_of_isAtom_orderTop {a : SemilatticeAlgebra (ZMod 2) L} (ha : IsAtom a) :
    ∃! l : L, latticeAtom l = a := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let S : Finset L := Finset.univ.filter (fun m ↦ of (R := ZMod 2) m * a = a)
  let l : L := S.inf id
  have hS_ne : S.Nonempty := ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [← one_def, one_mul]⟩⟩
  have hl_mem : of (R := ZMod 2) l * a = a := by
    have hinf_eq : l = S.inf' hS_ne id := (Finset.inf'_eq_inf hS_ne id).symm
    rw [hinf_eq]
    exact Finset.inf'_induction (p := fun x ↦ of (R := ZMod 2) x * a = a) hS_ne id
      (fun u hu v hv ↦ by rw [← of_mul_of, mul_assoc, hv, hu])
      (fun u hu ↦ (Finset.mem_filter.mp hu).2)
  have hiff : ∀ m : L, l ≤ m ↔ of (R := ZMod 2) m * a = a := fun m ↦
    ⟨fun hlm ↦ calc of (R := ZMod 2) m * a = of m * (of l * a) := by rw [hl_mem]
        _ = of (m ⊓ l) * a := by rw [← mul_assoc, of_mul_of]
        _ = a := by rw [inf_eq_right.mpr hlm, hl_mem],
      fun hm ↦ Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩
  have hlt_zero : ∀ m : L, m < l → of (R := ZMod 2) m * a = 0 := fun m hm ↦ by
    rcases (isAtom_iff_forall_of_mul_mem.mp ha).2 m with heq | h0
    · exact False.elim (hm.not_ge ((hiff m).mpr heq))
    · exact h0
  have hle : ∀ u ∈ a.support, u ≤ l := fun u hu ↦
    le_of_mem_support_of_mul (hl_mem.symm ▸ hu)
  have hx_mem : l ∈ a.support := by
    obtain ⟨x, hxs, hmax⟩ := exists_maximal_of_nonempty
      (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp ha.1))
    have hcx : (of x * a).coeff x = 1 := by
      have hset : {v : L | v ∈ a.support ∧ x ≤ v} = {x} := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun ⟨hvs, hxv⟩ ↦ hmax v hvs hxv, fun hv ↦ by subst hv; exact ⟨hxs, le_rfl⟩⟩
      rw [coeff_of_mul_self, hset, Set.ncard_singleton, Nat.cast_one]
    have hxl : x = l := le_antisymm (hle x hxs) <| by_contra fun hnot ↦ by
      rw [hlt_zero x (lt_of_le_not_ge (hle x hxs) hnot), coeff_zero] at hcx
      exact zero_ne_one hcx
    exact hxl ▸ hxs
  have heq_atom : latticeAtom l = a := by
    symm
    refine eq_latticeAtom_of_support hx_mem hle fun m hm ↦ ?_
    have hm0 : (of m * a).coeff m = 0 := by rw [hlt_zero m hm, coeff_zero]
    rw [coeff_of_mul_self] at hm0
    exact ZMod.natCast_eq_zero_iff_even.mp hm0
  refine ⟨l, heq_atom, fun l' hl' ↦ ?_⟩
  have h1 : l' ≤ l := of_mul_latticeAtom_eq_iff.mp (by rw [hl', hl_mem])
  have h2 : l ≤ l' := (hiff l').mpr (by rw [← hl', of_mul_latticeAtom_of_le le_rfl])
  exact le_antisymm h1 h2

end FiniteOrderTop

section FiniteOrderBot

variable {L : Type*} [SemilatticeInf L] [OrderBot L] [Finite L]

/-- The atom attached to `⊥ : L` is `of ⊥`. -/
@[simp, grind =] theorem latticeAtom_bot : latticeAtom (⊥ : L) = of ⊥ :=
  (eq_latticeAtom_of_support (by simp) (fun _ hu ↦ by simp_all)
    (fun _ hm ↦ False.elim (not_lt_bot hm))).symm

/-- For every lattice atom `t : L` (`IsAtom t`), `latticeAtom t = of t + of ⊥`. -/
theorem latticeAtom_of_isAtom {t : L} (ht : IsAtom t) : latticeAtom t = of t + of ⊥ := by
  classical
  have hsum : of (R := ZMod 2) t + of ⊥ = ∑ u ∈ ({t, ⊥} : Finset L), of u :=
    (Finset.sum_pair ht.ne_bot).symm
  symm
  refine eq_latticeAtom_of_support (by rw [hsum, support_sum_of]; simp) (fun u hu ↦ ?_)
    fun m hm ↦ ?_
  · rw [hsum, support_sum_of, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl; exacts [le_rfl, bot_le]
  · have hm0 : m = ⊥ := ht.2 m hm; subst hm0
    rw [hsum, support_sum_of]
    have hset : {u : L | u ∈ ({t, ⊥} : Finset L) ∧ ⊥ ≤ u} = ({t, ⊥} : Set L) := by ext; simp
    rw [hset, Set.ncard_pair ht.ne_bot]; exact even_two

end FiniteOrderBot

section FiniteBoundedLattice

variable {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]

/-- The support supremum of `latticeAtom l` equals `l`. -/
@[simp, grind =] theorem supSupport_latticeAtom (l : L) : supSupport (latticeAtom l) = l :=
  le_antisymm (Finset.sup_le fun _ hx ↦ le_of_mem_support_latticeAtom hx)
    (le_supSupport_of_mem_support (mem_support_latticeAtom_self l))

/-- Every atom `a` of `SemilatticeAlgebra (ZMod 2) L` equals `latticeAtom (supSupport a)`. -/
theorem latticeAtom_supSupport_of_isAtom {a : SemilatticeAlgebra (ZMod 2) L} (ha : IsAtom a) :
    latticeAtom (supSupport a) = a := by
  obtain ⟨l, rfl, -⟩ := latticeAtom_of_isAtom_orderTop ha
  rw [supSupport_latticeAtom]

/-- **Atom classification theorem**: `{a ∈ V(L) | IsAtom a} = Set.range latticeAtom`. -/
theorem setOf_isAtom :
    {a : SemilatticeAlgebra (ZMod 2) L | IsAtom a} = Set.range latticeAtom :=
  Set.ext fun a ↦ ⟨fun ha ↦ ⟨supSupport a, latticeAtom_supSupport_of_isAtom ha⟩,
    fun ⟨_, hl⟩ ↦ hl ▸ isAtom_latticeAtom _⟩

variable (L) in
/-- Canonical bijection `L ≃ {a : SemilatticeAlgebra (ZMod 2) L // IsAtom a}` sending `l ↦ a^l`
with inverse `a ↦ supSupport a`. -/
noncomputable def atomEquiv : L ≃ {a : SemilatticeAlgebra (ZMod 2) L // IsAtom a} where
  toFun l := ⟨latticeAtom l, isAtom_latticeAtom l⟩
  invFun a := supSupport a.1
  left_inv := supSupport_latticeAtom
  right_inv a := Subtype.ext (latticeAtom_supSupport_of_isAtom a.2)

variable (L) in
lemma atomEquiv_def (l : L) : atomEquiv L l = ⟨latticeAtom l, isAtom_latticeAtom l⟩ := by rfl

@[simp, grind =] theorem coe_atomEquiv_apply (l : L) :
    (atomEquiv L l : SemilatticeAlgebra (ZMod 2) L) = latticeAtom l := by rfl

@[simp, grind =] theorem atomEquiv_symm_apply
    (a : {a : SemilatticeAlgebra (ZMod 2) L // IsAtom a}) :
    (atomEquiv L).symm a = supSupport a.1 := by rfl

/-- Cardinality of `SemilatticeAlgebra (ZMod 2) M` via
`BooleanAlgebra.natCard_eq_two_pow_natCard_atoms` and `atomEquiv`. -/
theorem card_zmod_two_eq_two_pow (M : Type*) [Lattice M] [BoundedOrder M] [Fintype M] :
    Nat.card (SemilatticeAlgebra (ZMod 2) M) = 2 ^ Fintype.card M := by
  let _ : Finite (SemilatticeAlgebra (ZMod 2) M) :=
    Finite.of_equiv (Finset M) (supportEquiv M).symm
  rw [BooleanAlgebra.natCard_eq_two_pow_natCard_atoms,
    Nat.card_congr (atomEquiv M).symm, Nat.card_eq_fintype_card]

end FiniteBoundedLattice

/-! ### Atom-coordinate hyperplanes `P_l(L)`, interval splitting, and the parity-check code -/

section Hyperplane

variable {L : Type*} [SemilatticeInf L] [OrderTop L] [Finite L]

/-- Scalar-multiple identity for the indicator of `latticeAtom l ≤ x`. -/
theorem ite_latticeAtom_smul (l : L) (x : SemilatticeAlgebra (ZMod 2) L) :
    (@ite _ (latticeAtom l ≤ x) (Classical.propDecidable _) (1 : ZMod 2) 0) • latticeAtom l =
      x * latticeAtom l := by
  by_cases h : latticeAtom l ≤ x
  · simp only [h, ↓reduceIte, one_smul]; rw [mul_comm, le_iff_mul_eq_left.mp h]
  · simp only [h, ↓reduceIte, zero_smul]
    have hdisj := (isAtom_latticeAtom l).not_le_iff_disjoint.mp h
    rw [disjoint_iff, inf_eq_mul, mul_comm] at hdisj; exact hdisj.symm

/-- The `l`-atom coordinate functional `|x|_l : SemilatticeAlgebra (ZMod 2) L →+ ZMod 2` sending
`x` to `1` if `latticeAtom l ≤ x` and `0` otherwise. -/
noncomputable def atomCoord (l : L) : SemilatticeAlgebra (ZMod 2) L →+ ZMod 2 where
  toFun x := @ite _ (latticeAtom l ≤ x) (Classical.propDecidable _) 1 0
  map_zero' := smul_left_injective_of_ne_zero (latticeAtom_ne_zero l) <| by
    dsimp only; rw [ite_latticeAtom_smul, zero_mul, zero_smul]
  map_add' x y := smul_left_injective_of_ne_zero (latticeAtom_ne_zero l) <| by
    dsimp only
    rw [ite_latticeAtom_smul, add_mul, ← ite_latticeAtom_smul, ← ite_latticeAtom_smul, add_smul]

lemma atomCoord_def (l : L) (x : SemilatticeAlgebra (ZMod 2) L) :
    atomCoord l x = @ite _ (latticeAtom l ≤ x) (Classical.propDecidable _) 1 0 := by rfl

/-- Fundamental identity `(atomCoord l x) • latticeAtom l = x * latticeAtom l`. -/
theorem atomCoord_smul_latticeAtom (l : L) (x : SemilatticeAlgebra (ZMod 2) L) :
    (atomCoord l x) • latticeAtom l = x * latticeAtom l := ite_latticeAtom_smul l x

@[simp, grind =] theorem atomCoord_eq_one_iff {l : L} {x : SemilatticeAlgebra (ZMod 2) L} :
    atomCoord l x = 1 ↔ latticeAtom l ≤ x := by
  rw [atomCoord_def]; by_cases h : latticeAtom l ≤ x <;> simp [h]

@[simp, grind =] theorem atomCoord_eq_zero_iff {l : L} {x : SemilatticeAlgebra (ZMod 2) L} :
    atomCoord l x = 0 ↔ ¬ latticeAtom l ≤ x := by
  rw [atomCoord_def]; by_cases h : latticeAtom l ≤ x <;> simp [h]

theorem atomCoord_eq_one_iff_mul_eq {l : L} {x : SemilatticeAlgebra (ZMod 2) L} :
    atomCoord l x = 1 ↔ x * latticeAtom l = latticeAtom l := by
  rw [atomCoord_eq_one_iff, le_iff_mul_eq_left, mul_comm]

theorem atomCoord_eq_zero_iff_mul_eq_zero {l : L} {x : SemilatticeAlgebra (ZMod 2) L} :
    atomCoord l x = 0 ↔ x * latticeAtom l = 0 := by
  rw [← (smul_left_injective_of_ne_zero (latticeAtom_ne_zero l)).eq_iff,
    atomCoord_smul_latticeAtom, zero_smul]

/-- The hyperplane sublattice `P_l(L) = {x ∈ V(L) | |x|_l = 0}`. -/
def paritySublattice (l : L) : Set (SemilatticeAlgebra (ZMod 2) L) := {x | atomCoord l x = 0}

lemma paritySublattice_def (l : L) :
    paritySublattice l = {x : SemilatticeAlgebra (ZMod 2) L | atomCoord l x = 0} := by rfl

@[simp, grind =] theorem mem_paritySublattice_iff {l : L} {x : SemilatticeAlgebra (ZMod 2) L} :
    x ∈ paritySublattice l ↔ atomCoord l x = 0 := by rfl

/-- **Principal-ideal realization**: `P_l(L) = (a^l + e_⊤)^↓ = Set.Iic (latticeAtom l + 1)`. -/
theorem paritySublattice_eq_Iic (l : L) : paritySublattice l = Set.Iic (latticeAtom l + 1) := by
  ext x; rw [mem_paritySublattice_iff, atomCoord_eq_zero_iff_mul_eq_zero, Set.mem_Iic,
    add_comm (latticeAtom l) 1, ← compl_eq_one_add, le_compl_iff_disjoint_right,
    disjoint_iff, inf_eq_mul, bot_eq_zero]

/-- **Interval intersection**: `Set.Icc lam ups ∩ P_l(L) = Set.Icc lam (ups + ups * a^l)`. -/
theorem Icc_inter_paritySublattice (l : L) (lam ups : SemilatticeAlgebra (ZMod 2) L) :
    Set.Icc lam ups ∩ paritySublattice l = Set.Icc lam (ups + ups * latticeAtom l) := by
  rw [paritySublattice_eq_Iic, ← Set.Icc_bot, Set.Icc_inter_Icc, sup_bot_eq, inf_eq_mul,
    mul_add, mul_one, add_comm]

/-- **Interval complement**: `Set.Icc lam ups \ P_l(L) = Set.Icc (lam + a^l + lam * a^l) ups`. -/
theorem Icc_diff_paritySublattice (l : L) (lam ups : SemilatticeAlgebra (ZMod 2) L) :
    Set.Icc lam ups \ paritySublattice l =
      Set.Icc (lam + latticeAtom l + lam * latticeAtom l) ups := by
  have hcompl : (paritySublattice l)ᶜ = Set.Icc (latticeAtom l) ⊤ := Set.ext fun x ↦ by
    rw [Set.mem_compl_iff, mem_paritySublattice_iff]
    change atomCoord l x ≠ 0 ↔ _
    rw [zmod_two_ne_zero_iff, atomCoord_eq_one_iff, Set.mem_Icc]
    exact ⟨fun h ↦ ⟨h, le_top⟩, fun h ↦ h.1⟩
  rw [Set.sdiff_eq, hcompl, Set.Icc_inter_Icc, inf_top_eq, sup_eq_add_add_mul]

/-- **Top atom coordinate**: `|x|_⊤ = x.coeff ⊤` for every `x : SemilatticeAlgebra (ZMod 2) L`.
-/
@[simp, grind =] theorem atomCoord_top (x : SemilatticeAlgebra (ZMod 2) L) :
    atomCoord (⊤ : L) x = x.coeff ⊤ := by
  classical
  refine smul_left_injective_of_ne_zero (latticeAtom_ne_zero (⊤ : L)) ?_
  dsimp only; rw [atomCoord_smul_latticeAtom]
  conv_lhs => rw [← sum_support_of x]
  rw [Finset.sum_mul]
  have hlt_zero : ∀ l : L, l ≠ ⊤ → of l * latticeAtom (⊤ : L) = 0 := fun l hl ↦
    of_mul_latticeAtom_of_not_le fun h ↦ hl (top_unique h)
  by_cases htop : (⊤ : L) ∈ x.support
  · rw [Finset.sum_eq_single (⊤ : L) (fun l _ hl ↦ hlt_zero l hl)
      (fun hnot ↦ False.elim (hnot htop)), ← one_def, one_mul,
      coeff_eq_one_iff_mem_support.mpr htop, one_smul]
  · rw [Finset.sum_eq_zero fun l hl ↦ hlt_zero l fun heq ↦ htop (heq ▸ hl),
      coeff_eq_zero_iff_notMem_support.mpr htop, zero_smul]

theorem mem_paritySublattice_top_iff {x : SemilatticeAlgebra (ZMod 2) L} :
    x ∈ paritySublattice (⊤ : L) ↔ x.coeff ⊤ = 0 := by
  rw [mem_paritySublattice_iff, atomCoord_top]

end Hyperplane

section HyperplaneBottom

variable {L : Type*} [SemilatticeInf L] [BoundedOrder L] [Finite L]

/-- **Parity-check coordinate at `⊥`**: `|x|_⊥ = (x.support.card : ZMod 2)`. -/
@[simp, grind =] theorem atomCoord_bot (x : SemilatticeAlgebra (ZMod 2) L) :
    atomCoord (⊥ : L) x = (x.support.card : ZMod 2) := by
  classical
  refine smul_left_injective_of_ne_zero (of_ne_zero (R := ZMod 2) (⊥ : L)) ?_
  dsimp only
  have hbot : latticeAtom (⊥ : L) = of ⊥ := latticeAtom_bot
  rw [← hbot, atomCoord_smul_latticeAtom, hbot]
  conv_lhs => rw [← sum_support_of x]
  rw [Finset.sum_mul]; simp_rw [of_mul_of, inf_bot_eq]
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul (ZMod 2)]

/-- Membership in the parity-check code `P_⊥(L)` holds iff `x.support.card` is even. -/
theorem mem_paritySublattice_bot_iff {x : SemilatticeAlgebra (ZMod 2) L} :
    x ∈ paritySublattice (⊥ : L) ↔ Even x.support.card := by
  rw [mem_paritySublattice_iff, atomCoord_bot, ZMod.natCast_eq_zero_iff_even]

theorem paritySublattice_bot_eq_Iic : paritySublattice (⊥ : L) = Set.Iic (of ⊥ + 1) := by
  have hbot : latticeAtom (⊥ : L) = of ⊥ := latticeAtom_bot
  rw [paritySublattice_eq_Iic, hbot]

end HyperplaneBottom

/-! ### Top-adjunction `WithTop S` and Boolean algebra of a finite meet-semilattice -/

section WithTopLattice

variable (S : Type*) [SemilatticeInf S] [Finite S]

/-- Explicit `Lattice` structure on Mathlib's `WithTop S` for any finite meet-semilattice `S`
(defined with `x ⊔ y := ⨅ {z : WithTop S | x ≤ z ∧ y ≤ z}`; kept as an explicit definition rather
than a global instance to avoid diamonds when `[OrderTop S]` or `[Lattice S]` already exists). -/
@[instance_reducible] noncomputable def withTopLattice : Lattice (WithTop S) where
  __ := (inferInstance : SemilatticeInf (WithTop S))
  sup x y :=
    let _ : Fintype (WithTop S) := Fintype.ofFinite (WithTop S)
    (@Finset.filter (WithTop S) (fun z ↦ x ≤ z ∧ y ≤ z)
      (Classical.decPred _) Finset.univ).inf id
  le_sup_left _ _ :=
    let _ : Fintype (WithTop S) := Fintype.ofFinite (WithTop S)
    Finset.le_inf fun z hz ↦
      ((@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ z).mp hz).2.1
  le_sup_right _ _ :=
    let _ : Fintype (WithTop S) := Fintype.ofFinite (WithTop S)
    Finset.le_inf fun z hz ↦
      ((@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ z).mp hz).2.2
  sup_le _ _ w hxw hyw :=
    let _ : Fintype (WithTop S) := Fintype.ofFinite (WithTop S)
    Finset.inf_le (f := id)
      ((@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ w).mpr
        ⟨Finset.mem_univ w, hxw, hyw⟩)

/-- Explicit `BoundedOrder` structure on Mathlib's `WithTop S` for any finite meet-semilattice `S`
(with `⊥ := ⨅ z : WithTop S, z`; kept as an explicit definition rather than a global instance to
avoid diamonds with existing `OrderBot S` instances). -/
@[instance_reducible] noncomputable def withTopBoundedOrder : BoundedOrder (WithTop S) where
  __ := (inferInstance : OrderTop (WithTop S))
  bot := (let _ : Fintype (WithTop S) := Fintype.ofFinite (WithTop S); Finset.univ.inf id)
  bot_le x :=
    let _ : Fintype (WithTop S) := Fintype.ofFinite (WithTop S)
    Finset.inf_le (f := id) (Finset.mem_univ x)

end WithTopLattice

section EmbedAdjoinTop

variable {S : Type*} [SemilatticeInf S]

/-- Canonical non-unital ring embedding `V(S) →ₙ+* V(WithTop S)` induced by `WithTop.some`. -/
noncomputable def embedAdjoinTop :
    SemilatticeAlgebra (ZMod 2) S →ₙ+* SemilatticeAlgebra (ZMod 2) (WithTop S) where
  toFun x := ⟨x.toFinsupp.mapDomain WithTop.some⟩
  map_zero' := toFinsupp_injective (Finsupp.mapDomain_zero (f := WithTop.some))
  map_add' _ _ := toFinsupp_injective (Finsupp.mapDomain_add (f := WithTop.some))
  map_mul' x y := toFinsupp_injective <| by
    change (x.toFinsupp.sum fun l rl ↦ y.toFinsupp.sum fun m rm ↦
      Finsupp.single (l ⊓ m) (rl * rm)).mapDomain WithTop.some =
      (x.toFinsupp.mapDomain WithTop.some).sum fun l rl ↦
        (y.toFinsupp.mapDomain WithTop.some).sum fun m rm ↦ Finsupp.single (l ⊓ m) (rl * rm)
    rw [Finsupp.mapDomain_sum, Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun _ _ ↦ by rw [add_mul, Finsupp.single_add])]
    refine Finsupp.sum_congr fun l _ ↦ ?_
    change (Finsupp.mapDomain WithTop.some _) = _
    rw [Finsupp.mapDomain_sum, Finsupp.sum_mapDomain_index (fun _ ↦ by simp)
      (fun _ _ _ ↦ by rw [mul_add, Finsupp.single_add])]
    refine Finsupp.sum_congr fun m _ ↦ ?_
    change Finsupp.mapDomain WithTop.some (Finsupp.single (l ⊓ m) _) = _
    rw [Finsupp.mapDomain_single]
    change Finsupp.single (WithTop.some (l ⊓ m)) _ =
      Finsupp.single (WithTop.some l ⊓ WithTop.some m) _
    rw [WithTop.coe_inf]

lemma embedAdjoinTop_def (x : SemilatticeAlgebra (ZMod 2) S) :
    (embedAdjoinTop x).toFinsupp = x.toFinsupp.mapDomain WithTop.some := by rfl

@[simp, grind =] theorem embedAdjoinTop_of (s : S) :
    embedAdjoinTop (of s) = of (WithTop.some s) := toFinsupp_injective <| by
  rw [embedAdjoinTop_def, toFinsupp_of, toFinsupp_of, Finsupp.mapDomain_single]

@[simp, grind =] theorem coeff_embedAdjoinTop_some (x : SemilatticeAlgebra (ZMod 2) S) (s : S) :
    (embedAdjoinTop x).coeff (WithTop.some s) = x.coeff s := by
  classical
  rw [coeff_def, embedAdjoinTop_def, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, coeff_def]
  by_cases hs : s ∈ x.toFinsupp.support
  · rw [Finset.sum_eq_single s (fun a _ has ↦ Finsupp.single_eq_of_ne
      (mt WithTop.coe_injective.eq_iff.mp (Ne.symm has))) (fun hnot ↦ False.elim (hnot hs)),
      Finsupp.single_eq_same]
  · rw [Finset.sum_eq_zero (fun a ha ↦ ?_), Finsupp.notMem_support_iff.mp hs]
    exact Finsupp.single_eq_of_ne fun h : WithTop.some s = WithTop.some a ↦
      hs (by rwa [WithTop.coe_injective h])

@[simp, grind =] theorem coeff_embedAdjoinTop_top (x : SemilatticeAlgebra (ZMod 2) S) :
    (embedAdjoinTop x).coeff ⊤ = 0 := by
  rw [coeff_def, embedAdjoinTop_def]
  exact Finsupp.mapDomain_of_notMem_range x.toFinsupp ⊤ fun ⟨s, hs⟩ ↦ WithTop.coe_ne_top hs

/-- `embedAdjoinTop` is injective for every meet-semilattice `S`. -/
theorem embedAdjoinTop_injective : Function.Injective (embedAdjoinTop (S := S)) :=
  fun _ _ h ↦ toFinsupp_injective
    (Finsupp.mapDomain_injective WithTop.coe_injective (congrArg toFinsupp h))

/-- Coordinate restriction `V(WithTop S) → V(S)` dropping the `⊤` coordinate. -/
noncomputable def retractAdjoinTop
    (y : SemilatticeAlgebra (ZMod 2) (WithTop S)) : SemilatticeAlgebra (ZMod 2) S :=
  ⟨y.toFinsupp.comapDomain WithTop.some WithTop.coe_injective.injOn⟩

@[simp, grind =] theorem retractAdjoinTop_embedAdjoinTop (x : SemilatticeAlgebra (ZMod 2) S) :
    retractAdjoinTop (embedAdjoinTop x) = x := ext_coeff fun s ↦ coeff_embedAdjoinTop_some x s

theorem embedAdjoinTop_retractAdjoinTop {y : SemilatticeAlgebra (ZMod 2) (WithTop S)}
    (hy : y.coeff ⊤ = 0) : embedAdjoinTop (retractAdjoinTop y) = y := ext_coeff fun u ↦ by
  rcases eq_or_ne u ⊤ with rfl | hu
  · rw [coeff_embedAdjoinTop_top, hy]
  · lift u to S using hu
    exact coeff_embedAdjoinTop_some _ u

end EmbedAdjoinTop

section FiniteSemilattice

variable {S : Type*} [SemilatticeInf S] [Finite S]

/-- **Range of `embedAdjoinTop` equals `P_⊤(S^⊤)`**. -/
theorem range_embedAdjoinTop_eq_paritySublattice :
    Set.range (embedAdjoinTop (S := S)) = paritySublattice (⊤ : WithTop S) := by
  ext y; rw [mem_paritySublattice_top_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ coeff_embedAdjoinTop_top x,
    fun hy ↦ ⟨retractAdjoinTop y, embedAdjoinTop_retractAdjoinTop hy⟩⟩

/-- **Range of `embedAdjoinTop` as a principal lower interval**:
`Set.range embedAdjoinTop = Set.Iic (of ⊤ + latticeAtom (⊤ : WithTop S))`. -/
theorem range_embedAdjoinTop_eq_Iic :
    Set.range (embedAdjoinTop (S := S)) = Set.Iic (of ⊤ + latticeAtom (⊤ : WithTop S)) := by
  rw [range_embedAdjoinTop_eq_paritySublattice, paritySublattice_eq_Iic, one_def, add_comm]

variable (S) in
/-- Multiplicative identity `1_{V(S)}` of `SemilatticeAlgebra (ZMod 2) S` for finite `S`. -/
noncomputable def finiteOne : SemilatticeAlgebra (ZMod 2) S :=
  retractAdjoinTop (of ⊤ + latticeAtom (⊤ : WithTop S))

@[simp, grind =] theorem embedAdjoinTop_finiteOne :
    embedAdjoinTop (finiteOne S) = of ⊤ + latticeAtom (⊤ : WithTop S) := by
  refine embedAdjoinTop_retractAdjoinTop ?_
  rw [coeff_add, coeff_of_self,
    coeff_eq_one_iff_mem_support.mpr (mem_support_latticeAtom_self (⊤ : WithTop S))]
  decide

@[simp, grind =] theorem finiteOne_mul (x : SemilatticeAlgebra (ZMod 2) S) :
    finiteOne S * x = x := by
  apply embedAdjoinTop_injective
  rw [map_mul, embedAdjoinTop_finiteOne, mul_comm]
  have hx : embedAdjoinTop x ∈ Set.Iic (of ⊤ + latticeAtom (⊤ : WithTop S)) := by
    rw [← range_embedAdjoinTop_eq_Iic]; exact ⟨x, rfl⟩
  exact le_iff_mul_eq_left.mp hx

variable (S) in
/-- Explicit `BooleanRing` structure on `SemilatticeAlgebra (ZMod 2) S` for finite `S` (kept as a
`def` rather than a global instance to avoid diamonds with `[OrderTop S]`). -/
@[instance_reducible] noncomputable def finiteBooleanRing :
    BooleanRing (SemilatticeAlgebra (ZMod 2) S) where
  __ := (inferInstance : NonUnitalCommRing (SemilatticeAlgebra (ZMod 2) S))
  one := finiteOne S
  one_mul := finiteOne_mul
  mul_one x := (mul_comm x (finiteOne S)).trans (finiteOne_mul x)
  natCast n := (n : ZMod 2) • finiteOne S
  natCast_zero := zero_smul _ _
  natCast_succ n := by
    change ((n + 1 : ℕ) : ZMod 2) • finiteOne S = (n : ZMod 2) • finiteOne S + finiteOne S
    push_cast; rw [add_smul, one_smul]
  intCast z := (z : ZMod 2) • finiteOne S
  intCast_ofNat n := by
    change ((n : ℤ) : ZMod 2) • finiteOne S = (n : ZMod 2) • finiteOne S
    simp
  intCast_negSucc n := by
    change (Int.cast (Int.negSucc n) : ZMod 2) • finiteOne S =
      -(((n + 1 : ℕ) : ZMod 2) • finiteOne S)
    rw [Int.cast_negSucc, neg_smul]
  npow n x := match n with | 0 => finiteOne S | _ + 1 => x
  npow_zero _ := rfl
  npow_succ n x := by
    cases n
    · exact (finiteOne_mul x).symm
    · exact (mul_self x).symm
  isIdempotentElem := mul_self

variable (S) in
/-- Explicit `BooleanAlgebra` structure on `SemilatticeAlgebra (ZMod 2) S` for finite `S` (kept as
a `def` rather than a global instance to avoid diamonds with `[OrderTop S]`). -/
@[instance_reducible] noncomputable def finiteBooleanAlgebra :
    BooleanAlgebra (SemilatticeAlgebra (ZMod 2) S) :=
  @_root_.BooleanRing.toBooleanAlgebra _ (finiteBooleanRing S)

variable (S) in
/-- Order isomorphism between `SemilatticeAlgebra (ZMod 2) S` (equipped with
`finiteBooleanAlgebra S`) and `Set.Iic (of ⊤ + latticeAtom (⊤ : WithTop S))`. -/
noncomputable def orderIsoAdjoinTopIic :
    @OrderIso (SemilatticeAlgebra (ZMod 2) S)
      (Set.Iic (of ⊤ + latticeAtom (⊤ : WithTop S)))
      (finiteBooleanAlgebra S).toLE _ :=
  let _ : BooleanRing (SemilatticeAlgebra (ZMod 2) S) := finiteBooleanRing S
  let _ : BooleanAlgebra (SemilatticeAlgebra (ZMod 2) S) := finiteBooleanAlgebra S
  { toFun := fun x ↦ ⟨embedAdjoinTop x, by rw [← range_embedAdjoinTop_eq_Iic]; exact ⟨x, rfl⟩⟩
    invFun := fun z ↦ retractAdjoinTop z.1
    left_inv := retractAdjoinTop_embedAdjoinTop
    right_inv := fun z ↦ Subtype.ext <| by
      obtain ⟨x, hx⟩ : z.1 ∈ Set.range (embedAdjoinTop (S := S)) := by
        rw [range_embedAdjoinTop_eq_Iic]; exact z.2
      dsimp only; rw [← hx, retractAdjoinTop_embedAdjoinTop]
    map_rel_iff' := fun {x y} ↦ by
      change embedAdjoinTop x ≤ embedAdjoinTop y ↔ @LE.le _ (finiteBooleanAlgebra S).toLE x y
      rw [le_iff_mul_eq_left, @PaperLib.BooleanRing.le_iff_mul_eq_left _ (finiteBooleanRing S)]
      exact ⟨fun h ↦ embedAdjoinTop_injective (by rw [map_mul, h]), fun h ↦ by rw [← map_mul, h]⟩ }

@[simp, grind =] theorem coe_orderIsoAdjoinTopIic_apply (x : SemilatticeAlgebra (ZMod 2) S) :
    ((orderIsoAdjoinTopIic S x) : SemilatticeAlgebra (ZMod 2) (WithTop S)) =
      embedAdjoinTop x := by rfl

private lemma isAtom_iic_iff {B : Type*} [BooleanAlgebra B] {u : B} {z : Set.Iic u} :
    IsAtom z ↔ IsAtom (z : B) :=
  ⟨fun hz ↦ ⟨fun h0 ↦ hz.1 (Subtype.ext h0),
    fun b hbz ↦ congrArg Subtype.val (hz.2 ⟨b, hbz.le.trans z.2⟩ hbz)⟩,
   fun hz ↦ ⟨fun h0 ↦ hz.1 (congrArg Subtype.val h0), fun w hwz ↦ Subtype.ext (hz.2 w.1 hwz)⟩⟩

private lemma not_le_compl_self_of_ne_bot {B : Type*} [BooleanAlgebra B] {a : B}
    (ha : a ≠ ⊥) (hle : a ≤ aᶜ) : False :=
  ha (by have h := inf_eq_left.mpr hle; rwa [inf_compl_eq_bot, eq_comm] at h)

/-- The atoms of `Set.Iic (of ⊤ + latticeAtom (⊤ : WithTop S))` have underlying elements
`{a ∈ V(WithTop S) | IsAtom a} \ {latticeAtom ⊤}`. -/
theorem setOf_coe_isAtom_adjoinTopIic :
    Subtype.val '' {z : Set.Iic (of ⊤ + latticeAtom (⊤ : WithTop S)) | IsAtom z} =
      {a : SemilatticeAlgebra (ZMod 2) (WithTop S) | IsAtom a} \ {latticeAtom ⊤} := by
  ext a; refine ⟨fun ⟨z, hz, hza⟩ ↦ ?_, fun ⟨ha, hne⟩ ↦ ?_⟩
  · subst hza
    have ha : IsAtom (z : SemilatticeAlgebra (ZMod 2) (WithTop S)) := isAtom_iic_iff.mp hz
    refine ⟨ha, fun heq ↦ ?_⟩
    have hle : (z : SemilatticeAlgebra (ZMod 2) (WithTop S)) ≤ (latticeAtom ⊤)ᶜ := by
      rw [compl_eq_one_add, one_def]; exact z.2
    rw [heq] at hle
    exact not_le_compl_self_of_ne_bot (by simp) hle
  · have hle : a ≤ of ⊤ + latticeAtom (⊤ : WithTop S) := by
      rw [← one_def, ← compl_eq_one_add, le_compl_iff_disjoint_right]
      exact ha.disjoint_of_ne (isAtom_latticeAtom ⊤) hne
    exact ⟨⟨a, hle⟩, isAtom_iic_iff.mpr ha, rfl⟩

/-- Every atom `z` of `Set.Iic (of ⊤ + latticeAtom (⊤ : WithTop S))` has underlying atom
`latticeAtom (WithTop.some s)` for a unique `s : S`. -/
theorem existsUnique_some_latticeAtom_of_isAtom_adjoinTopIic
    (z : {z : Set.Iic (of ⊤ + latticeAtom (⊤ : WithTop S)) // IsAtom z}) :
    ∃! s : S, latticeAtom (WithTop.some s) = z.1.1 := by
  have hz_atom : IsAtom (z.1 : SemilatticeAlgebra (ZMod 2) (WithTop S)) := isAtom_iic_iff.mp z.2
  obtain ⟨u, hu, hu_uniq⟩ := latticeAtom_of_isAtom_orderTop hz_atom
  have hu_ne : u ≠ ⊤ := by
    intro htop
    have hz_le : z.1.1 ≤ of ⊤ + latticeAtom (⊤ : WithTop S) := z.1.2
    rw [← hu, htop, ← one_def, ← compl_eq_one_add] at hz_le
    exact not_le_compl_self_of_ne_bot (by simp) hz_le
  lift u to S using hu_ne
  exact ⟨u, hu, fun s hs ↦ WithTop.coe_injective (hu_uniq (WithTop.some s) hs)⟩

/-- Extract the element of `S` whose `latticeAtom (WithTop.some s)` equals `z.1.1`. -/
noncomputable def adjoinTopIicAtomToElem
    (z : {z : Set.Iic (of ⊤ + latticeAtom (⊤ : WithTop S)) // IsAtom z}) : S :=
  (existsUnique_some_latticeAtom_of_isAtom_adjoinTopIic z).choose

theorem latticeAtom_adjoinTopIicAtomToElem
    (z : {z : Set.Iic (of ⊤ + latticeAtom (⊤ : WithTop S)) // IsAtom z}) :
    latticeAtom (WithTop.some (adjoinTopIicAtomToElem z)) = z.1.1 :=
  (existsUnique_some_latticeAtom_of_isAtom_adjoinTopIic z).choose_spec.1

theorem mem_Iic_latticeAtom_some (s : S) :
    latticeAtom (WithTop.some s) ∈ Set.Iic (of ⊤ + latticeAtom (⊤ : WithTop S)) := by
  rw [Set.mem_Iic, ← one_def, ← compl_eq_one_add, le_compl_iff_disjoint_right]
  refine (isAtom_latticeAtom (WithTop.some s)).disjoint_of_ne (isAtom_latticeAtom ⊤)
    fun h ↦ latticeAtom_ne_zero (⊤ : WithTop S) ?_
  have h1 : of (R := ZMod 2) (WithTop.some s) * latticeAtom (⊤ : WithTop S) = 0 :=
    of_mul_latticeAtom_of_not_le fun hle ↦ WithTop.coe_ne_top (top_unique hle)
  have h2 : of (R := ZMod 2) (WithTop.some s) * latticeAtom (WithTop.some s) =
      latticeAtom (WithTop.some s) :=
    of_mul_latticeAtom_of_le (le_rfl : WithTop.some s ≤ WithTop.some s)
  rw [← h]; rw [← h] at h1; exact h2.symm.trans h1

theorem isAtom_coe_latticeAtom_some (s : S) :
    IsAtom (⟨latticeAtom (WithTop.some s), mem_Iic_latticeAtom_some s⟩ :
      Set.Iic (of ⊤ + latticeAtom (⊤ : WithTop S))) :=
  ⟨fun h0 ↦ latticeAtom_ne_zero (WithTop.some s) (by simpa using congrArg Subtype.val h0),
   fun w hw ↦ Subtype.ext ((isAtom_latticeAtom (WithTop.some s)).2 w.1 hw)⟩

variable (S) in
/-- Auxiliary atom equivalence between `Set.Iic (of ⊤ + latticeAtom (⊤ : WithTop S))` and `S`. -/
noncomputable def adjoinTopIicAtomEquiv :
    {z : Set.Iic (of ⊤ + latticeAtom (⊤ : WithTop S)) // IsAtom z} ≃ S where
  toFun := adjoinTopIicAtomToElem
  invFun s := ⟨⟨latticeAtom (WithTop.some s), mem_Iic_latticeAtom_some s⟩,
    isAtom_coe_latticeAtom_some s⟩
  left_inv z := Subtype.ext (Subtype.ext (latticeAtom_adjoinTopIicAtomToElem z))
  right_inv s := by
    apply WithTop.coe_injective
    have hz_eq := latticeAtom_adjoinTopIicAtomToElem (S := S)
      ⟨⟨latticeAtom (WithTop.some s), mem_Iic_latticeAtom_some s⟩, isAtom_coe_latticeAtom_some s⟩
    obtain ⟨l, -, hl_uniq⟩ := latticeAtom_of_isAtom_orderTop (isAtom_latticeAtom (WithTop.some s))
    have h1 := hl_uniq (WithTop.some s) rfl
    have h2 := hl_uniq (WithTop.some (adjoinTopIicAtomToElem
      ⟨⟨latticeAtom (WithTop.some s), mem_Iic_latticeAtom_some s⟩,
        isAtom_coe_latticeAtom_some s⟩)) hz_eq
    exact h2.trans h1.symm

variable (S) in
/-- **Atom classification for finite meet-semilattices**: the atoms of
`SemilatticeAlgebra (ZMod 2) S` (with respect to `finiteBooleanAlgebra S`) correspond bijectively
to elements of `S`. -/
noncomputable def finiteAtomEquiv :
    {a : SemilatticeAlgebra (ZMod 2) S //
      @IsAtom _ (finiteBooleanAlgebra S).toPartialOrder.toPreorder
        (finiteBooleanAlgebra S).toBoundedOrder.toOrderBot a} ≃ S :=
  (@BooleanAlgebra.orderIsoAtomEquiv
    (SemilatticeAlgebra (ZMod 2) S) (Set.Iic (of ⊤ + latticeAtom (⊤ : WithTop S)))
    (finiteBooleanAlgebra S).toPartialOrder
    (finiteBooleanAlgebra S).toBoundedOrder.toOrderBot _ _
    (orderIsoAdjoinTopIic S)).trans (adjoinTopIicAtomEquiv S)

end FiniteSemilattice

end SemilatticeAlgebra

end PaperLib.FormalSum
