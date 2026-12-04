module

public import PaperLib.Order.Lattice.BirkhoffSublattice
public import PaperLib.Order.Lattice.SemimodularLattice.Basic
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.Irreducible
public import Mathlib.Order.JordanHolder

import PaperLib.Order.Lattice.AntichainBirkhoff
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Dedekind's Forbidden-Sublattice Theorem, Arguesian Lattices, Zassenhaus--Schreier,
# Jordan--Hölder Rank Valuation, and the Kurosh--Ore Replacement Theorem

This module develops the classical structural theorems of modular lattices under standard Lean
axioms:

1. **Dedekind's Forbidden-Sublattice Theorem ($\mathcal{N}_5$) and Jónsson's Arguesian
   Lattices**:
   - `OrderTheory.ClosureModular.IsPentagonTuple` and
     `OrderTheory.ClosureModular.dedekind_modular_iff_noPentagonN5` (together with the four-way
     characterization `OrderTheory.ClosureModular.dedekind_modular_tfae` and
     `OrderTheory.ClosureModular.dedekind_modular_four_way_iff`): a lattice $L$ is modular if and
     only if it contains no pentagon tuple $o < a < b < i$, $o < c < i$ with $a \sqcup c = i$
     and $b \sqcap c = o$ (equivalently, no injective lattice homomorphism from `PentagonN5`
     and no sublattice order-isomorphic to `PentagonN5`).
   - `OrderTheory.ClosureModular.IsArguesianLattice`: Jónsson's projective-geometry identity,
     proving `OrderTheory.ClosureModular.isModularLattice_of_isArguesianLattice`,
     `OrderTheory.ClosureModular.isArguesianLattice_of_distribLattice`, and
     `OrderTheory.ClosureModular.isArguesianLattice_submodule` for submodule lattices over
     arbitrary rings.
2. **Modular Diamond Isomorphism Theorem**:
   - `OrderTheory.ClosureModular.diamondIsoIntervals`,
     `OrderTheory.ClosureModular.diamond_isomorphism_intervals`, and its converse
     `OrderTheory.ClosureModular.isModularLattice_of_diamond_inverse` /
     `OrderTheory.ClosureModular.isModularLattice_iff_diamond_inverse`.
3. **Zassenhaus Butterfly Lemma and Schreier Refinement Theorem**:
   - `OrderTheory.ClosureModular.zassenhausButterflyIntervals` and
     `OrderTheory.ClosureModular.schreier_refinement_modularLattice`.
4. **Jordan--Hölder Equicardinality and Dedekind's Valuation Equality**:
   - `OrderTheory.ClosureModular.jordanHolder_rankFunction_modular` and the valuation converse
     `OrderTheory.ClosureModular.isModularLattice_of_rank_valuation` /
     `OrderTheory.ClosureModular.isModularLattice_iff_rank_valuation`.
5. **Kurosh--Ore Minimal Join-Irreducible Replacement Theorem**:
   - `OrderTheory.ClosureModular.IsIrredundantSupIrredDecomp`,
     `OrderTheory.ClosureModular.exists_irredundantSupIrredDecomp`,
     `OrderTheory.ClosureModular.kuroshOre_replacement`,
     `OrderTheory.ClosureModular.kuroshOre_card_eq`, and
     `OrderTheory.ClosureModular.kuroshOre_irredundant_replacement`.
6. **Non-Vacuity and Sharpness Witnesses**:
   - `OrderTheory.ClosureModular.pentagonN5_isPentagonTuple`,
     `OrderTheory.ClosureModular.pentagonN5_not_isModularLattice`,
     `OrderTheory.ClosureModular.pentagonN5_not_isArguesianLattice`,
     `OrderTheory.ClosureModular.modularM_fin_three_witness`,
     `OrderTheory.ClosureModular.bool_prod_bool_witness`, and
     `OrderTheory.ClosureModular.submodule_fin_two_rat_witness`.
-/

public section

namespace OrderTheory.ClosureModular

/-! ### 1. Dedekind's Forbidden-Sublattice Theorem (`N_5`) and Arguesian Lattices -/

/-- A pentagon tuple `(o, a, b, c, i)` in a lattice `L` satisfies `o < a < b < i`, `o < c < i`,
`a ⊔ c = i`, and `b ⊓ c = o`. -/
def IsPentagonTuple {L : Type*} [Lattice L] (o a b c i : L) : Prop :=
  o < a ∧ a < b ∧ b < i ∧ o < c ∧ c < i ∧ a ⊔ c = i ∧ b ⊓ c = o

/-- Definitional equivalence for `IsPentagonTuple`. -/
theorem isPentagonTuple_def {L : Type*} [Lattice L] (o a b c i : L) :
    IsPentagonTuple o a b c i ↔
      o < a ∧ a < b ∧ b < i ∧ o < c ∧ c < i ∧ a ⊔ c = i ∧ b ⊓ c = o :=
  Iff.rfl

/-- Characterization of `IsPentagonTuple` by its seven defining relations. -/
theorem isPentagonTuple_iff {L : Type*} [Lattice L] (o a b c i : L) :
    IsPentagonTuple o a b c i ↔
      o < a ∧ a < b ∧ b < i ∧ o < c ∧ c < i ∧ a ⊔ c = i ∧ b ⊓ c = o :=
  Iff.rfl

/-- In a pentagon tuple `(o, a, b, c, i)`, the upper join `b ⊔ c` also equals `i`. -/
theorem IsPentagonTuple.sup_eq {L : Type*} [Lattice L] {o a b c i : L}
    (h : IsPentagonTuple o a b c i) : b ⊔ c = i :=
  le_antisymm (sup_le h.2.2.1.le h.2.2.2.2.1.le)
    (h.2.2.2.2.2.1 ▸ sup_le_sup_right h.2.1.le c)

/-- In a pentagon tuple `(o, a, b, c, i)`, the lower meet `a ⊓ c` also equals `o`. -/
theorem IsPentagonTuple.inf_eq {L : Type*} [Lattice L] {o a b c i : L}
    (h : IsPentagonTuple o a b c i) : a ⊓ c = o :=
  le_antisymm (h.2.2.2.2.2.2 ▸ inf_le_inf_right c h.2.1.le)
    (le_inf h.1.le h.2.2.2.1.le)

/-- Any lattice containing a pentagon tuple fails modularity. -/
theorem IsPentagonTuple.not_modular {L : Type*} [Lattice L] {o a b c i : L}
    (h : IsPentagonTuple o a b c i) : ¬ IsModularLattice L := by
  intro hmod
  have hlaw : (a ⊔ c) ⊓ b = a ⊔ (c ⊓ b) := sup_inf_assoc_of_le c h.2.1.le
  rw [h.2.2.2.2.2.1, inf_eq_right.mpr h.2.2.1.le, inf_comm c b, h.2.2.2.2.2.2,
    sup_eq_left.mpr h.1.le] at hlaw
  exact h.2.1.ne hlaw.symm

private lemma pentagonN5_bot_lt_a : (PentagonN5.bot : PentagonN5) < PentagonN5.a :=
  ⟨rfl, fun h ↦ by cases h⟩

private lemma pentagonN5_a_lt_b : (PentagonN5.a : PentagonN5) < PentagonN5.b :=
  ⟨rfl, fun h ↦ by cases h⟩

private lemma pentagonN5_b_lt_top : (PentagonN5.b : PentagonN5) < PentagonN5.top :=
  ⟨rfl, fun h ↦ by cases h⟩

private lemma pentagonN5_bot_lt_c : (PentagonN5.bot : PentagonN5) < PentagonN5.c :=
  ⟨rfl, fun h ↦ by cases h⟩

private lemma pentagonN5_c_lt_top : (PentagonN5.c : PentagonN5) < PentagonN5.top :=
  ⟨rfl, fun h ↦ by cases h⟩

/-- A lattice `L` is modular if and only if it admits no pentagon tuple `(o, a, b, c, i)`. -/
theorem isModularLattice_iff_not_exists_pentagonTuple (L : Type*) [Lattice L] :
    IsModularLattice L ↔ ¬ ∃ o a b c i : L, IsPentagonTuple o a b c i := by
  refine ⟨fun hmod ⟨o, a, b, c, i, hp⟩ ↦ hp.not_modular hmod, fun hno ↦ ?_⟩
  by_contra hnot
  obtain ⟨f, hf⟩ := IsModularLattice.exists_latticeHom_pentagonN5 hnot
  refine hno ⟨f PentagonN5.bot, f PentagonN5.a, f PentagonN5.b, f PentagonN5.c, f PentagonN5.top,
    ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (OrderHomClass.mono f pentagonN5_bot_lt_a.le).lt_of_ne (hf.ne (by decide))
  · exact (OrderHomClass.mono f pentagonN5_a_lt_b.le).lt_of_ne (hf.ne (by decide))
  · exact (OrderHomClass.mono f pentagonN5_b_lt_top.le).lt_of_ne (hf.ne (by decide))
  · exact (OrderHomClass.mono f pentagonN5_bot_lt_c.le).lt_of_ne (hf.ne (by decide))
  · exact (OrderHomClass.mono f pentagonN5_c_lt_top.le).lt_of_ne (hf.ne (by decide))
  · rw [← map_sup]
    exact congrArg f rfl
  · rw [← map_inf]
    exact congrArg f rfl

/-- **Dedekind's forbidden-sublattice theorem**: a lattice `L` is modular if and only if it
contains no sublattice order-isomorphic to `PentagonN5`. -/
theorem dedekind_modular_iff_noPentagonN5 (L : Type*) [Lattice L] :
    IsModularLattice L ↔ ¬ ∃ S : Sublattice L, Nonempty (S ≃o PentagonN5) :=
  IsModularLattice.iff_not_exists_sublattice_pentagonN5 L

/-- Four-way `List.TFAE` equivalence for Dedekind's characterization of modular lattices via
pentagon tuples, injective lattice homomorphisms from `PentagonN5`, and embedded `PentagonN5`
sublattices. -/
theorem dedekind_modular_tfae (L : Type*) [Lattice L] :
    List.TFAE
      [IsModularLattice L,
       ¬ ∃ o a b c i : L, IsPentagonTuple o a b c i,
       IsEmpty {f : LatticeHom PentagonN5 L // Function.Injective f},
       ¬ ∃ S : Sublattice L, Nonempty (S ≃o PentagonN5)] := by
  tfae_have 1 ↔ 2 := isModularLattice_iff_not_exists_pentagonTuple L
  tfae_have 1 ↔ 3 := IsModularLattice.iff_isEmpty_latticeHom_pentagonN5 L
  tfae_have 1 ↔ 4 := dedekind_modular_iff_noPentagonN5 L
  tfae_finish

/-- Companion four-way equivalence connecting `IsModularLattice L`, absence of pentagon tuples,
emptiness of injective `PentagonN5` homomorphisms, and absence of `PentagonN5` sublattices. -/
theorem dedekind_modular_four_way_iff (L : Type*) [Lattice L] :
    (IsModularLattice L ↔ ¬ ∃ o a b c i : L, IsPentagonTuple o a b c i) ∧
    ((¬ ∃ o a b c i : L, IsPentagonTuple o a b c i) ↔
      IsEmpty {f : LatticeHom PentagonN5 L // Function.Injective f}) ∧
    (IsEmpty {f : LatticeHom PentagonN5 L // Function.Injective f} ↔
      ¬ ∃ S : Sublattice L, Nonempty (S ≃o PentagonN5)) :=
  ⟨(dedekind_modular_tfae L).out 1 2,
   (dedekind_modular_tfae L).out 2 3,
   (dedekind_modular_tfae L).out 3 4⟩

/-- Jónsson's Arguesian lattice identity: for any two triangles `(a₀, a₁, a₂)` and `(b₀, b₁, b₂)`
in `L`, with `cᵢ = (aⱼ ⊔ aₖ) ⊓ (bⱼ ⊔ bₖ)` and `c = c₂ ⊓ (c₀ ⊔ c₁)`, the perspective inequality
`(a₀ ⊔ b₀) ⊓ (a₁ ⊔ b₁) ⊓ (a₂ ⊔ b₂) ≤ (a₀ ⊓ (a₁ ⊔ c)) ⊔ (b₀ ⊓ (b₁ ⊔ c))` holds. -/
def IsArguesianLattice (L : Type*) [Lattice L] : Prop :=
  ∀ a₀ a₁ a₂ b₀ b₁ b₂ : L,
    let c₀ := (a₁ ⊔ a₂) ⊓ (b₁ ⊔ b₂)
    let c₁ := (a₀ ⊔ a₂) ⊓ (b₀ ⊔ b₂)
    let c₂ := (a₀ ⊔ a₁) ⊓ (b₀ ⊔ b₁)
    let c := c₂ ⊓ (c₀ ⊔ c₁)
    (a₀ ⊔ b₀) ⊓ (a₁ ⊔ b₁) ⊓ (a₂ ⊔ b₂) ≤ (a₀ ⊓ (a₁ ⊔ c)) ⊔ (b₀ ⊓ (b₁ ⊔ c))

/-- Definitional equivalence for `IsArguesianLattice`. -/
theorem isArguesianLattice_def (L : Type*) [Lattice L] :
    IsArguesianLattice L ↔
      ∀ a₀ a₁ a₂ b₀ b₁ b₂ : L,
        let c₀ := (a₁ ⊔ a₂) ⊓ (b₁ ⊔ b₂)
        let c₁ := (a₀ ⊔ a₂) ⊓ (b₀ ⊔ b₂)
        let c₂ := (a₀ ⊔ a₁) ⊓ (b₀ ⊔ b₁)
        let c := c₂ ⊓ (c₀ ⊔ c₁)
        (a₀ ⊔ b₀) ⊓ (a₁ ⊔ b₁) ⊓ (a₂ ⊔ b₂) ≤ (a₀ ⊓ (a₁ ⊔ c)) ⊔ (b₀ ⊓ (b₁ ⊔ c)) :=
  Iff.rfl

/-- Characterization of `IsArguesianLattice` by Jónsson's inequality. -/
theorem isArguesianLattice_iff (L : Type*) [Lattice L] :
    IsArguesianLattice L ↔
      ∀ a₀ a₁ a₂ b₀ b₁ b₂ : L,
        let c₀ := (a₁ ⊔ a₂) ⊓ (b₁ ⊔ b₂)
        let c₁ := (a₀ ⊔ a₂) ⊓ (b₀ ⊔ b₂)
        let c₂ := (a₀ ⊔ a₁) ⊓ (b₀ ⊔ b₁)
        let c := c₂ ⊓ (c₀ ⊔ c₁)
        (a₀ ⊔ b₀) ⊓ (a₁ ⊔ b₁) ⊓ (a₂ ⊔ b₂) ≤ (a₀ ⊓ (a₁ ⊔ c)) ⊔ (b₀ ⊓ (b₁ ⊔ c)) :=
  Iff.rfl

/-- **Jónsson (1953)**: every Arguesian lattice is modular. -/
theorem isModularLattice_of_isArguesianLattice {L : Type*} [Lattice L]
    (h : IsArguesianLattice L) : IsModularLattice L := by
  refine ⟨fun {x} y {z} hxz ↦ ?_⟩
  have hinst := h x z z y z z
  dsimp only at hinst
  have hc₀ : (z ⊔ z) ⊓ (z ⊔ z) = z := by simp
  have hc₁ : (x ⊔ z) ⊓ (y ⊔ z) = z := by
    rw [sup_eq_right.mpr hxz, inf_eq_left.mpr le_sup_right]
  rw [hc₀, hc₁, sup_idem, inf_idem] at hinst
  simpa [sup_idem, inf_eq_left.mpr hxz, inf_comm z y] using hinst

private lemma distrib_arguesian_half {L : Type*} [DistribLattice L] (a₀ a₁ a₂ b₀ b₁ b₂ : L) :
    let c₀ := (a₁ ⊔ a₂) ⊓ (b₁ ⊔ b₂)
    let c₁ := (a₀ ⊔ a₂) ⊓ (b₀ ⊔ b₂)
    let c₂ := (a₀ ⊔ a₁) ⊓ (b₀ ⊔ b₁)
    let c := c₂ ⊓ (c₀ ⊔ c₁)
    a₀ ⊓ (a₁ ⊔ b₁) ⊓ (a₂ ⊔ b₂) ≤ a₀ ⊓ (a₁ ⊔ c) := by
  intro c₀ c₁ c₂ c
  have hsplit : a₀ ⊓ (a₁ ⊔ b₁) ⊓ (a₂ ⊔ b₂) =
      (a₀ ⊓ a₁ ⊓ (a₂ ⊔ b₂)) ⊔ (a₀ ⊓ b₁ ⊓ (a₂ ⊔ b₂)) := by
    rw [inf_sup_left a₀ a₁ b₁, inf_sup_right]
  rw [hsplit]
  refine sup_le ?_ ?_
  · exact inf_le_left.trans (inf_le_inf_left a₀ le_sup_left)
  · refine le_inf (inf_le_left.trans inf_le_left) (le_sup_of_le_right (le_inf ?_ ?_))
    · exact le_inf ((inf_le_left.trans inf_le_left).trans le_sup_left)
        ((inf_le_left.trans inf_le_right).trans le_sup_right)
    · rw [inf_sup_left]
      refine sup_le ?_ ?_
      · exact le_sup_of_le_left (le_inf (inf_le_right.trans le_sup_right)
          ((inf_le_left.trans inf_le_right).trans le_sup_left))
      · exact le_sup_of_le_right (le_inf ((inf_le_left.trans inf_le_left).trans le_sup_left)
          (inf_le_right.trans le_sup_right))

/-- Every distributive lattice is Arguesian. -/
theorem isArguesianLattice_of_distribLattice (L : Type*) [DistribLattice L] :
    IsArguesianLattice L := by
  intro a₀ a₁ a₂ b₀ b₁ b₂
  dsimp only
  have hsplit : (a₀ ⊔ b₀) ⊓ (a₁ ⊔ b₁) ⊓ (a₂ ⊔ b₂) =
      (a₀ ⊓ (a₁ ⊔ b₁) ⊓ (a₂ ⊔ b₂)) ⊔ (b₀ ⊓ (a₁ ⊔ b₁) ⊓ (a₂ ⊔ b₂)) := by
    rw [inf_sup_right a₀ b₀ (a₁ ⊔ b₁),
      inf_sup_right (a₀ ⊓ (a₁ ⊔ b₁)) (b₀ ⊓ (a₁ ⊔ b₁)) (a₂ ⊔ b₂)]
  rw [hsplit]
  refine sup_le (le_sup_of_le_left (distrib_arguesian_half a₀ a₁ a₂ b₀ b₁ b₂)) ?_
  refine le_sup_of_le_right ?_
  have hsym := distrib_arguesian_half b₀ b₁ b₂ a₀ a₁ a₂
  dsimp only at hsym
  have hc₀ : (b₁ ⊔ b₂) ⊓ (a₁ ⊔ a₂) = (a₁ ⊔ a₂) ⊓ (b₁ ⊔ b₂) := inf_comm _ _
  have hc₁ : (b₀ ⊔ b₂) ⊓ (a₀ ⊔ a₂) = (a₀ ⊔ a₂) ⊓ (b₀ ⊔ b₂) := inf_comm _ _
  have hc₂ : (b₀ ⊔ b₁) ⊓ (a₀ ⊔ a₁) = (a₀ ⊔ a₁) ⊓ (b₀ ⊔ b₁) := inf_comm _ _
  rw [hc₀, hc₁, hc₂, sup_comm b₁ a₁, sup_comm b₂ a₂] at hsym
  exact hsym

/-- For any ring `R` and left `R`-module `M`, the submodule lattice `Submodule R M` is Arguesian.
-/
theorem isArguesianLattice_submodule (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    IsArguesianLattice (Submodule R M) := by
  intro A₀ A₁ A₂ B₀ B₁ B₂
  dsimp only
  intro v hv
  rcases hv with ⟨⟨hv₀, hv₁⟩, hv₂⟩
  simp only [SetLike.mem_coe, Submodule.mem_sup] at hv₀ hv₁ hv₂
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hv₀
  obtain ⟨x₁, hx₁, y₁, hy₁, hxy₁⟩ := hv₁
  obtain ⟨x₂, hx₂, y₂, hy₂, hxy₂⟩ := hv₂
  have h01 : x₀ - x₁ = y₁ - y₀ :=
    sub_eq_sub_iff_add_eq_add.mpr ((hxy₀.trans hxy₁.symm).trans (add_comm _ _))
  have h02 : x₀ - x₂ = y₂ - y₀ :=
    sub_eq_sub_iff_add_eq_add.mpr ((hxy₀.trans hxy₂.symm).trans (add_comm _ _))
  have h21 : x₂ - x₁ = y₁ - y₂ :=
    sub_eq_sub_iff_add_eq_add.mpr ((hxy₂.trans hxy₁.symm).trans (add_comm _ _))
  set w : M := x₀ - x₁
  have hwC₂ : w ∈ (A₀ ⊔ A₁) ⊓ (B₀ ⊔ B₁) := by
    refine ⟨(A₀ ⊔ A₁).sub_mem (Submodule.mem_sup_left hx₀) (Submodule.mem_sup_right hx₁), ?_⟩
    rw [h01]
    exact (B₀ ⊔ B₁).sub_mem (Submodule.mem_sup_right hy₁) (Submodule.mem_sup_left hy₀)
  have hwC₁ : x₀ - x₂ ∈ (A₀ ⊔ A₂) ⊓ (B₀ ⊔ B₂) := by
    refine ⟨(A₀ ⊔ A₂).sub_mem (Submodule.mem_sup_left hx₀) (Submodule.mem_sup_right hx₂), ?_⟩
    rw [h02]
    exact (B₀ ⊔ B₂).sub_mem (Submodule.mem_sup_right hy₂) (Submodule.mem_sup_left hy₀)
  have hwC₀ : x₂ - x₁ ∈ (A₁ ⊔ A₂) ⊓ (B₁ ⊔ B₂) := by
    refine ⟨(A₁ ⊔ A₂).sub_mem (Submodule.mem_sup_right hx₂) (Submodule.mem_sup_left hx₁), ?_⟩
    rw [h21]
    exact (B₁ ⊔ B₂).sub_mem (Submodule.mem_sup_left hy₁) (Submodule.mem_sup_right hy₂)
  have hwC : w ∈ (A₀ ⊔ A₁) ⊓ (B₀ ⊔ B₁) ⊓
      ((A₁ ⊔ A₂) ⊓ (B₁ ⊔ B₂) ⊔ (A₀ ⊔ A₂) ⊓ (B₀ ⊔ B₂)) := by
    refine ⟨hwC₂, ?_⟩
    have hw_eq : w = (x₂ - x₁) + (x₀ - x₂) := by simp only [w]; abel
    rw [hw_eq]
    exact Submodule.add_mem_sup hwC₀ hwC₁
  have hx₀_mem : x₀ ∈ A₀ ⊓ (A₁ ⊔ (A₀ ⊔ A₁) ⊓ (B₀ ⊔ B₁) ⊓
      ((A₁ ⊔ A₂) ⊓ (B₁ ⊔ B₂) ⊔ (A₀ ⊔ A₂) ⊓ (B₀ ⊔ B₂))) := by
    refine ⟨hx₀, ?_⟩
    have hx_eq : x₀ = x₁ + w := by simp [w]
    rw [hx_eq]
    exact Submodule.add_mem_sup hx₁ hwC
  have hy₀_mem : y₀ ∈ B₀ ⊓ (B₁ ⊔ (A₀ ⊔ A₁) ⊓ (B₀ ⊔ B₁) ⊓
      ((A₁ ⊔ A₂) ⊓ (B₁ ⊔ B₂) ⊔ (A₀ ⊔ A₂) ⊓ (B₀ ⊔ B₂))) := by
    refine ⟨hy₀, ?_⟩
    have hy_eq : y₀ = y₁ - w := by rw [h01]; abel
    rw [hy_eq]
    exact (B₁ ⊔ _).sub_mem (Submodule.mem_sup_left hy₁) (Submodule.mem_sup_right hwC)
  rw [← hxy₀]
  exact Submodule.add_mem_sup hx₀_mem hy₀_mem

/-! ### 2. Modular Diamond Isomorphism Theorem -/

/-- The **Modular Diamond Isomorphism Theorem**: in any modular lattice `L`, for any `a b : L`,
the maps `x ↦ x ⊔ b` and `y ↦ a ⊓ y` form mutually inverse order isomorphisms between
`Set.Icc (a ⊓ b) a` and `Set.Icc b (a ⊔ b)`. -/
@[expose]
def diamondIsoIntervals {L : Type*} [Lattice L] [IsModularLattice L] (a b : L) :
    Set.Icc (a ⊓ b) a ≃o Set.Icc b (a ⊔ b) :=
  infIccOrderIsoIccSup a b

/-- Definitional formula for `diamondIsoIntervals`. -/
theorem diamondIsoIntervals_def {L : Type*} [Lattice L] [IsModularLattice L] (a b : L) :
    diamondIsoIntervals a b = infIccOrderIsoIccSup a b :=
  rfl

/-- Application formula for `diamondIsoIntervals`. -/
@[simp]
theorem diamondIsoIntervals_apply {L : Type*} [Lattice L] [IsModularLattice L]
    (a b : L) (x : Set.Icc (a ⊓ b) a) :
    (diamondIsoIntervals a b x : L) = (x : L) ⊔ b :=
  rfl

/-- Inverse application formula for `diamondIsoIntervals`. -/
@[simp]
theorem diamondIsoIntervals_symm_apply {L : Type*} [Lattice L] [IsModularLattice L]
    (a b : L) (y : Set.Icc b (a ⊔ b)) :
    ((diamondIsoIntervals a b).symm y : L) = a ⊓ (y : L) :=
  rfl

/-- `diamondIsoIntervals` maps the bottom element `⊥` to `⊥`. -/
theorem diamondIsoIntervals_bot {L : Type*} [Lattice L] [IsModularLattice L]
    (a b : L) [Fact (a ⊓ b ≤ a)] [Fact (b ≤ a ⊔ b)] :
    diamondIsoIntervals a b ⊥ = ⊥ :=
  OrderIso.map_bot _

/-- `diamondIsoIntervals` maps the top element `⊤` to `⊤`. -/
theorem diamondIsoIntervals_top {L : Type*} [Lattice L] [IsModularLattice L]
    (a b : L) [Fact (a ⊓ b ≤ a)] [Fact (b ≤ a ⊔ b)] :
    diamondIsoIntervals a b ⊤ = ⊤ :=
  OrderIso.map_top _

/-- **Modular Diamond Isomorphism Theorem** (existential statement): in any modular lattice `L`,
for any `a, b : L`, the intervals `Set.Icc (a ⊓ b) a` and `Set.Icc b (a ⊔ b)` are order-isomorphic
via `x ↦ x ⊔ b` and `y ↦ a ⊓ y`. -/
theorem diamond_isomorphism_intervals {L : Type*} [Lattice L] [IsModularLattice L] (a b : L) :
    ∃ e : Set.Icc (a ⊓ b) a ≃o Set.Icc b (a ⊔ b),
      (∀ x : Set.Icc (a ⊓ b) a, (e x : L) = (x : L) ⊔ b) ∧
      (∀ y : Set.Icc b (a ⊔ b), (e.symm y : L) = a ⊓ (y : L)) :=
  ⟨diamondIsoIntervals a b, diamondIsoIntervals_apply a b, diamondIsoIntervals_symm_apply a b⟩

/-- Converse of the Modular Diamond Isomorphism Theorem: if `x ↦ x ⊔ b` and `y ↦ a ⊓ y` are
mutually inverse between `Set.Icc (a ⊓ b) a` and `Set.Icc b (a ⊔ b)` for all `a, b : L`, then
`L` is modular. -/
theorem isModularLattice_of_diamond_inverse {L : Type*} [Lattice L]
    (h : ∀ a b : L,
      (∀ x ∈ Set.Icc (a ⊓ b) a, a ⊓ (x ⊔ b) = x) ∧
      (∀ y ∈ Set.Icc b (a ⊔ b), (a ⊓ y) ⊔ b = y)) :
    IsModularLattice L := by
  refine ⟨fun {x} y {z} hxz ↦ ?_⟩
  have hmem : x ⊔ (y ⊓ z) ∈ Set.Icc (z ⊓ y) z :=
    ⟨inf_comm z y ▸ le_sup_right, sup_le hxz inf_le_right⟩
  have hinv := (h z y).1 (x ⊔ (y ⊓ z)) hmem
  have hle : y ⊓ z ≤ y := inf_le_left
  have hsup : (x ⊔ (y ⊓ z)) ⊔ y = x ⊔ y := by
    rw [sup_assoc, sup_eq_right.mpr hle]
  rw [hsup, inf_comm z (x ⊔ y)] at hinv
  exact hinv.le

/-- Equivalence characterization of modularity via the diamond interval maps `x ↦ x ⊔ b` and
`y ↦ a ⊓ y`. -/
theorem isModularLattice_iff_diamond_inverse (L : Type*) [Lattice L] :
    IsModularLattice L ↔
      ∀ a b : L,
        (∀ x ∈ Set.Icc (a ⊓ b) a, a ⊓ (x ⊔ b) = x) ∧
        (∀ y ∈ Set.Icc b (a ⊔ b), (a ⊓ y) ⊔ b = y) := by
  refine ⟨fun _ a b ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩, isModularLattice_of_diamond_inverse⟩
  · exact congrArg Subtype.val
      ((diamondIsoIntervals a b).symm_apply_apply ⟨x, hx⟩)
  · exact congrArg Subtype.val
      ((diamondIsoIntervals a b).apply_symm_apply ⟨y, hy⟩)

/-! ### 3. Zassenhaus Butterfly Lemma and Schreier Refinement Theorem -/

private lemma zassenhaus_left_inf_eq {L : Type*} [Lattice L] [IsModularLattice L]
    {a' a b' b : L} (ha : a' ≤ a) (hb : b' ≤ b) :
    (a ⊓ b) ⊓ (a' ⊔ (a ⊓ b')) = (a' ⊓ b) ⊔ (a ⊓ b') := by
  have hle : a ⊓ b' ≤ a ⊓ b := inf_le_inf_left a hb
  have hmod := inf_sup_assoc_of_le a' hle
  rw [← hmod, inf_comm (a ⊓ b) a', ← inf_assoc, inf_eq_left.mpr ha, sup_comm]

private lemma zassenhaus_left_sup_eq {L : Type*} [Lattice L]
    {a' a b' b : L} (hb : b' ≤ b) :
    (a ⊓ b) ⊔ (a' ⊔ (a ⊓ b')) = a' ⊔ (a ⊓ b) := by
  have hle : a ⊓ b' ≤ a ⊓ b := inf_le_inf_left a hb
  have hsup : (a ⊓ b) ⊔ (a' ⊔ (a ⊓ b')) = a' ⊔ ((a ⊓ b) ⊔ (a ⊓ b')) := sup_left_comm _ _ _
  rw [hsup, sup_eq_left.mpr hle]

private lemma zassenhaus_right_inf_eq {L : Type*} [Lattice L] [IsModularLattice L]
    {a' a b' b : L} (ha : a' ≤ a) (hb : b' ≤ b) :
    (a ⊓ b) ⊓ (b' ⊔ (b ⊓ a')) = (a' ⊓ b) ⊔ (a ⊓ b') := by
  have h := zassenhaus_left_inf_eq hb ha
  simpa only [inf_comm b a, inf_comm b' a, inf_comm b a', sup_comm] using h

private lemma zassenhaus_right_sup_eq {L : Type*} [Lattice L]
    {a' a b' b : L} (ha : a' ≤ a) :
    (a ⊓ b) ⊔ (b' ⊔ (b ⊓ a')) = b' ⊔ (a ⊓ b) := by
  have h := zassenhaus_left_sup_eq (a' := b') (a := b) (b' := a') (b := a) ha
  rwa [inf_comm b a] at h

/-- **Zassenhaus Butterfly Lemma**: in any modular lattice `L`, for `a' ≤ a` and `b' ≤ b`, there
is a canonical order isomorphism between `[a' ⊔ (a ⊓ b'), a' ⊔ (a ⊓ b)]` and
`[b' ⊔ (a' ⊓ b), b' ⊔ (a ⊓ b)]` obtained by composing two diamond isomorphisms meeting at
`[(a' ⊓ b) ⊔ (a ⊓ b'), a ⊓ b]`. -/
@[expose]
def zassenhausButterflyIntervals {L : Type*} [Lattice L] [IsModularLattice L]
    {a' a b' b : L} (ha : a' ≤ a) (hb : b' ≤ b) :
    Set.Icc (a' ⊔ (a ⊓ b')) (a' ⊔ (a ⊓ b)) ≃o Set.Icc (b' ⊔ (a' ⊓ b)) (b' ⊔ (a ⊓ b)) :=
  (Set.orderIsoOfEq _ _ (by rw [zassenhaus_left_sup_eq hb])).trans <|
    (diamondIsoIntervals (a ⊓ b) (a' ⊔ (a ⊓ b'))).symm.trans <|
      (Set.orderIsoOfEq _ _
        (by rw [zassenhaus_left_inf_eq ha hb, zassenhaus_right_inf_eq ha hb])).trans <|
        (diamondIsoIntervals (a ⊓ b) (b' ⊔ (b ⊓ a'))).trans <|
          Set.orderIsoOfEq _ _ (by rw [zassenhaus_right_sup_eq ha, inf_comm b a'])

/-- Application formula for `zassenhausButterflyIntervals`. -/
@[simp]
theorem zassenhausButterflyIntervals_apply {L : Type*} [Lattice L] [IsModularLattice L]
    {a' a b' b : L} (ha : a' ≤ a) (hb : b' ≤ b)
    (x : Set.Icc (a' ⊔ (a ⊓ b')) (a' ⊔ (a ⊓ b))) :
    (zassenhausButterflyIntervals ha hb x : L) = b' ⊔ ((a ⊓ b) ⊓ (x : L)) := by
  change ((a ⊓ b) ⊓ (x : L)) ⊔ (b' ⊔ (b ⊓ a')) = b' ⊔ ((a ⊓ b) ⊓ (x : L))
  have hle : b ⊓ a' ≤ (a ⊓ b) ⊓ (x : L) := by
    refine le_inf (inf_comm b a' ▸ inf_le_inf_right b ha) ?_
    exact inf_le_right.trans (le_sup_left.trans x.2.1)
  rw [← sup_assoc, sup_comm ((a ⊓ b) ⊓ (x : L)) b', sup_assoc, sup_eq_left.mpr hle]

/-- Inverse application formula for `zassenhausButterflyIntervals`. -/
@[simp]
theorem zassenhausButterflyIntervals_symm_apply {L : Type*} [Lattice L] [IsModularLattice L]
    {a' a b' b : L} (ha : a' ≤ a) (hb : b' ≤ b)
    (y : Set.Icc (b' ⊔ (a' ⊓ b)) (b' ⊔ (a ⊓ b))) :
    ((zassenhausButterflyIntervals ha hb).symm y : L) = a' ⊔ ((a ⊓ b) ⊓ (y : L)) := by
  change ((a ⊓ b) ⊓ (y : L)) ⊔ (a' ⊔ (a ⊓ b')) = a' ⊔ ((a ⊓ b) ⊓ (y : L))
  have hle : a ⊓ b' ≤ (a ⊓ b) ⊓ (y : L) := by
    refine le_inf (inf_le_inf_left a hb) ?_
    exact inf_le_right.trans (le_sup_left.trans y.2.1)
  rw [← sup_assoc, sup_comm ((a ⊓ b) ⊓ (y : L)) a', sup_assoc, sup_eq_left.mpr hle]

/-- `zassenhausButterflyIntervals` maps `⊥` to `⊥`. -/
theorem zassenhausButterflyIntervals_bot {L : Type*} [Lattice L] [IsModularLattice L]
    {a' a b' b : L} (ha : a' ≤ a) (hb : b' ≤ b)
    [Fact (a' ⊔ (a ⊓ b') ≤ a' ⊔ (a ⊓ b))] [Fact (b' ⊔ (a' ⊓ b) ≤ b' ⊔ (a ⊓ b))] :
    zassenhausButterflyIntervals ha hb ⊥ = ⊥ :=
  OrderIso.map_bot _

/-- `zassenhausButterflyIntervals` maps `⊤` to `⊤`. -/
theorem zassenhausButterflyIntervals_top {L : Type*} [Lattice L] [IsModularLattice L]
    {a' a b' b : L} (ha : a' ≤ a) (hb : b' ≤ b)
    [Fact (a' ⊔ (a ⊓ b') ≤ a' ⊔ (a ⊓ b))] [Fact (b' ⊔ (a' ⊓ b) ≤ b' ⊔ (a ⊓ b))] :
    zassenhausButterflyIntervals ha hb ⊤ = ⊤ :=
  OrderIso.map_top _

section SchreierHelpers

private def schreierRefineChain {L : Type*} [Lattice L] {m n : ℕ}
    (c : Fin (m + 1) → L) (d : Fin (n + 1) → L) (k : Fin (m * n + 1)) : L :=
  if hk : k.val < m * n then
    let p := finProdFinEquiv.symm (⟨k.val, hk⟩ : Fin (m * n))
    c p.1.castSucc ⊔ (c p.1.succ ⊓ d p.2.castSucc)
  else
    c (Fin.last m)

private lemma schreierRefineChain_zero {L : Type*} [Lattice L] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (c : Fin (m + 1) → L) (d : Fin (n + 1) → L)
    (hc : Monotone c) (h0 : c 0 = d 0) :
    schreierRefineChain c d (0 : Fin (m * n + 1)) = c 0 := by
  have hmul : 0 < m * n := Nat.mul_pos hm hn
  simp only [schreierRefineChain, Fin.val_zero, hmul, ↓reduceDIte]
  have hp : finProdFinEquiv.symm (⟨0, hmul⟩ : Fin (m * n)) = (⟨0, hm⟩, ⟨0, hn⟩) := by
    rw [Equiv.symm_apply_eq]
    ext; simp
  rw [hp]
  dsimp only
  have hci : (⟨0, hm⟩ : Fin m).castSucc = 0 := Fin.ext rfl
  have hdj : (⟨0, hn⟩ : Fin n).castSucc = 0 := Fin.ext rfl
  have hle : d 0 ≤ c (⟨0, hm⟩ : Fin m).succ := by
    rw [← h0]
    exact hc (Fin.zero_le _)
  rw [hci, hdj, inf_eq_right.mpr hle, ← h0, sup_idem]

private lemma schreierRefineChain_last {L : Type*} [Lattice L] {m n : ℕ}
    (c : Fin (m + 1) → L) (d : Fin (n + 1) → L) :
    schreierRefineChain c d (Fin.last (m * n)) = c (Fin.last m) := by
  simp [schreierRefineChain]

private lemma schreierRefineChain_castSucc {L : Type*} [Lattice L] {m n : ℕ}
    (c : Fin (m + 1) → L) (d : Fin (n + 1) → L) (k : Fin (m * n)) :
    let p := finProdFinEquiv.symm k
    schreierRefineChain c d (Fin.castSucc k) = c p.1.castSucc ⊔ (c p.1.succ ⊓ d p.2.castSucc) := by
  simp only [schreierRefineChain, Fin.val_castSucc, k.isLt, ↓reduceDIte]

private lemma schreierRefineChain_succ {L : Type*} [Lattice L] {m n : ℕ}
    (c : Fin (m + 1) → L) (d : Fin (n + 1) → L) (hc : Monotone c)
    (h0 : c 0 = d 0) (hlast : c (Fin.last m) = d (Fin.last n)) (k : Fin (m * n)) :
    let p := finProdFinEquiv.symm k
    schreierRefineChain c d k.succ = c p.1.castSucc ⊔ (c p.1.succ ⊓ d p.2.succ) := by
  dsimp only
  set p := finProdFinEquiv.symm k
  have hk_val : k.val = p.2.val + n * p.1.val := by
    have hk_eq : finProdFinEquiv p = k := finProdFinEquiv.apply_symm_apply k
    exact congrArg Fin.val hk_eq.symm
  by_cases hj : p.2.val + 1 < n
  · have hksucc : (k.succ : Fin (m * n + 1)).val < m * n := by
      rw [Fin.val_succ, hk_val]
      calc p.2.val + n * p.1.val + 1
          = n * p.1.val + (p.2.val + 1) := by ring
        _ < n * p.1.val + n := Nat.add_lt_add_left hj _
        _ = (p.1.val + 1) * n := by ring
        _ ≤ m * n := Nat.mul_le_mul_right n p.1.isLt
    simp only [schreierRefineChain, hksucc, ↓reduceDIte]
    let j' : Fin n := ⟨p.2.val + 1, hj⟩
    have hp' : finProdFinEquiv.symm (⟨(k.succ : Fin (m * n + 1)).val, hksucc⟩ : Fin (m * n)) =
        (p.1, j') := by
      rw [Equiv.symm_apply_eq]
      ext
      dsimp only [finProdFinEquiv]
      simp only [Equiv.coe_fn_mk, Fin.val_succ, hk_val]
      ring
    rw [hp']
    dsimp only
    have hj_eq : j'.castSucc = p.2.succ := Fin.ext rfl
    rw [hj_eq]
  · have hj_last : p.2.val + 1 = n := by have := p.2.isLt; omega
    have hjsucc : p.2.succ = Fin.last n := Fin.ext hj_last
    have hrhs : c p.1.castSucc ⊔ (c p.1.succ ⊓ d p.2.succ) = c p.1.succ := by
      rw [hjsucc, ← hlast, inf_eq_left.mpr (hc (Fin.le_last _)),
        sup_eq_right.mpr (hc p.1.castSucc_le_succ)]
    rw [hrhs]
    have hk_mul : k.val + 1 = (p.1.val + 1) * n := by
      calc k.val + 1 = p.2.val + 1 + n * p.1.val := by rw [hk_val]; ring
        _ = n + n * p.1.val := by rw [hj_last]
        _ = (p.1.val + 1) * n := by ring
    by_cases hi : p.1.val + 1 < m
    · have hksucc : (k.succ : Fin (m * n + 1)).val < m * n := by
        rw [Fin.val_succ, hk_mul]
        exact Nat.mul_lt_mul_of_pos_right hi p.2.pos
      simp only [schreierRefineChain, hksucc, ↓reduceDIte]
      let i' : Fin m := ⟨p.1.val + 1, hi⟩
      let z : Fin n := ⟨0, p.2.pos⟩
      have hp' : finProdFinEquiv.symm (⟨(k.succ : Fin (m * n + 1)).val, hksucc⟩ : Fin (m * n)) =
          (i', z) := by
        rw [Equiv.symm_apply_eq]
        ext
        dsimp only [finProdFinEquiv]
        simp only [Equiv.coe_fn_mk, Fin.val_succ]
        rw [hk_mul]
        ring
      rw [hp']
      dsimp only
      have hi_eq : i'.castSucc = p.1.succ := Fin.ext rfl
      have hz_eq : z.castSucc = (0 : Fin (n + 1)) := Fin.ext rfl
      rw [hi_eq, hz_eq]
      have hdz : d 0 ≤ c i'.succ := by
        rw [← h0]
        exact hc (Fin.zero_le _)
      rw [inf_eq_right.mpr hdz]
      exact sup_eq_left.mpr (by rw [← h0]; exact hc (Fin.zero_le _))
    · have hi_last : p.1.val + 1 = m := by have := p.1.isLt; omega
      have hnotlt : ¬ (k.succ : Fin (m * n + 1)).val < m * n := by
        have hval : (k.succ : Fin (m * n + 1)).val = m * n := by
          rw [Fin.val_succ, hk_mul, hi_last]
        omega
      simp only [schreierRefineChain, hnotlt, ↓reduceDIte]
      exact congrArg c (Fin.ext hi_last.symm)

private lemma monotone_schreierRefineChain {L : Type*} [Lattice L] {m n : ℕ}
    (c : Fin (m + 1) → L) (d : Fin (n + 1) → L) (hc : Monotone c) (hd : Monotone d)
    (h0 : c 0 = d 0) (hlast : c (Fin.last m) = d (Fin.last n)) :
    Monotone (schreierRefineChain c d) := by
  rw [Fin.monotone_iff_le_succ]
  intro k
  rw [schreierRefineChain_castSucc, schreierRefineChain_succ c d hc h0 hlast k]
  exact sup_le_sup_left (inf_le_inf_left _ (hd (Fin.castSucc_le_succ _))) _

private lemma range_subset_schreierRefineChain {L : Type*} [Lattice L] {m n : ℕ}
    (hn : 0 < n) (c : Fin (m + 1) → L) (d : Fin (n + 1) → L)
    (hc : Monotone c) (h0 : c 0 = d 0) :
    Set.range c ⊆ Set.range (schreierRefineChain c d) := by
  rintro _ ⟨i, rfl⟩
  by_cases hi : i.val < m
  · let i' : Fin m := ⟨i.val, hi⟩
    let z : Fin n := ⟨0, hn⟩
    let k : Fin (m * n) := finProdFinEquiv (i', z)
    refine ⟨Fin.castSucc k, ?_⟩
    rw [schreierRefineChain_castSucc, Equiv.symm_apply_apply]
    dsimp only
    have hi_eq : i'.castSucc = i := Fin.ext rfl
    have hz_eq : z.castSucc = (0 : Fin (n + 1)) := Fin.ext rfl
    rw [hi_eq, hz_eq]
    have hle : d 0 ≤ c i'.succ := by
      rw [← h0]
      exact hc (Fin.zero_le _)
    rw [inf_eq_right.mpr hle]
    exact sup_eq_left.mpr (by rw [← h0]; exact hc (Fin.zero_le _))
  · have hi_last : i = Fin.last m :=
      Fin.ext (Nat.eq_of_le_of_lt_succ (not_lt.mp hi) i.isLt)
    rw [hi_last]
    exact ⟨Fin.last (m * n), schreierRefineChain_last c d⟩

end SchreierHelpers

/-- **Schreier Refinement Theorem** for modular lattices: any two finite monotone chains
`c : Fin (m + 1) → L` and `d : Fin (n + 1) → L` with the same endpoints admit monotone
refinements `c', d' : Fin (m * n + 1) → L` and a permutation `σ : Equiv.Perm (Fin (m * n))`
matching their factor intervals up to order isomorphism. -/
theorem schreier_refinement_modularLattice {L : Type*} [Lattice L] [IsModularLattice L]
    {m n : ℕ} (c : Fin (m + 1) → L) (d : Fin (n + 1) → L)
    (hc : Monotone c) (hd : Monotone d)
    (h0 : c 0 = d 0) (hlast : c (Fin.last m) = d (Fin.last n)) :
    ∃ (c' : Fin (m * n + 1) → L) (d' : Fin (m * n + 1) → L)
      (σ : Equiv.Perm (Fin (m * n))),
      Monotone c' ∧ Monotone d' ∧
      Set.range c ⊆ Set.range c' ∧ Set.range d ⊆ Set.range d' ∧
      c' 0 = c 0 ∧ c' (Fin.last (m * n)) = c (Fin.last m) ∧
      d' 0 = d 0 ∧ d' (Fin.last (m * n)) = d (Fin.last n) ∧
      ∀ k : Fin (m * n),
        Nonempty (Set.Icc (c' (Fin.castSucc k)) (c' k.succ) ≃o
          Set.Icc (d' (Fin.castSucc (σ k))) (d' (σ k).succ)) := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨fun _ ↦ c 0, fun _ ↦ d 0, Equiv.refl _, monotone_const, monotone_const, ?_, ?_,
      rfl, ?_, rfl, ?_, fun k ↦ Fin.elim0 (Fin.cast (by simp) k)⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨0, congrArg c (Fin.ext (by omega)).symm⟩
    · rintro _ ⟨j, rfl⟩
      refine ⟨0, le_antisymm (hd (Fin.zero_le j)) ?_⟩
      calc d j ≤ d (Fin.last n) := hd (Fin.le_last j)
        _ = c (Fin.last 0) := hlast.symm
        _ = c 0 := congrArg c (Fin.ext rfl)
        _ = d 0 := h0
    · exact congrArg c (Fin.ext rfl)
    · calc d 0 = c 0 := h0.symm
        _ = c (Fin.last 0) := congrArg c (Fin.ext rfl)
        _ = d (Fin.last n) := hlast
  · by_cases hn : n = 0
    · subst hn
      refine ⟨fun _ ↦ c 0, fun _ ↦ d 0, Equiv.refl _, monotone_const, monotone_const, ?_, ?_,
        rfl, ?_, rfl, ?_, fun k ↦ Fin.elim0 (Fin.cast (by simp) k)⟩
      · rintro _ ⟨i, rfl⟩
        refine ⟨0, le_antisymm (hc (Fin.zero_le i)) ?_⟩
        calc c i ≤ c (Fin.last m) := hc (Fin.le_last i)
          _ = d (Fin.last 0) := hlast
          _ = d 0 := congrArg d (Fin.ext rfl)
          _ = c 0 := h0.symm
      · rintro _ ⟨j, rfl⟩
        exact ⟨0, congrArg d (Fin.ext (by omega)).symm⟩
      · calc c 0 = d 0 := h0
          _ = d (Fin.last 0) := congrArg d (Fin.ext rfl)
          _ = c (Fin.last m) := hlast.symm
      · exact congrArg d (Fin.ext rfl)
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      let c' : Fin (m * n + 1) → L := schreierRefineChain c d
      let ecast : Fin (m * n + 1) ≃o Fin (n * m + 1) :=
        Fin.castOrderIso (congrArg (· + 1) (mul_comm m n))
      let d' : Fin (m * n + 1) → L := fun l ↦ schreierRefineChain d c (ecast l)
      let σ : Equiv.Perm (Fin (m * n)) :=
        (finProdFinEquiv.symm.trans (Equiv.prodComm (Fin m) (Fin n))).trans
          (finProdFinEquiv.trans (Fin.castOrderIso (mul_comm n m)).toEquiv)
      refine ⟨c', d', σ,
        monotone_schreierRefineChain c d hc hd h0 hlast,
        (monotone_schreierRefineChain d c hd hc h0.symm hlast.symm).comp ecast.monotone,
        range_subset_schreierRefineChain hn_pos c d hc h0, ?_,
        schreierRefineChain_zero hm_pos hn_pos c d hc h0,
        schreierRefineChain_last c d, ?_, ?_, fun k ↦ ?_⟩
      · intro x hx
        obtain ⟨l, rfl⟩ := range_subset_schreierRefineChain hm_pos d c hd h0.symm hx
        exact ⟨ecast.symm l, by simp [d']⟩
      · have hzero : ecast 0 = 0 := Fin.ext rfl
        simp only [d', hzero]
        exact schreierRefineChain_zero hn_pos hm_pos d c hd h0.symm
      · have hlast_eq : ecast (Fin.last (m * n)) = Fin.last (n * m) :=
          Fin.ext (by simp [ecast])
        simp only [d', hlast_eq]
        exact schreierRefineChain_last d c
      · set p := finProdFinEquiv.symm k
        have hσ_cast : Fin.castOrderIso (mul_comm m n) (σ k) = finProdFinEquiv (p.2, p.1) := by
          apply Fin.ext
          simp [σ, p]
        have h1 : c' (Fin.castSucc k) = c p.1.castSucc ⊔ (c p.1.succ ⊓ d p.2.castSucc) :=
          schreierRefineChain_castSucc c d k
        have h2 : c' k.succ = c p.1.castSucc ⊔ (c p.1.succ ⊓ d p.2.succ) :=
          schreierRefineChain_succ c d hc h0 hlast k
        have hecast_cast : ecast (Fin.castSucc (σ k)) =
            Fin.castSucc (Fin.castOrderIso (mul_comm m n) (σ k)) :=
          Fin.ext rfl
        have hecast_succ : ecast (σ k).succ =
            (Fin.castOrderIso (mul_comm m n) (σ k)).succ :=
          Fin.ext rfl
        have h3 : d' (Fin.castSucc (σ k)) =
            d p.2.castSucc ⊔ (c p.1.castSucc ⊓ d p.2.succ) := by
          dsimp only [d']
          rw [hecast_cast, schreierRefineChain_castSucc, hσ_cast, Equiv.symm_apply_apply,
            inf_comm (d p.2.succ) (c p.1.castSucc)]
        have h4 : d' (σ k).succ =
            d p.2.castSucc ⊔ (c p.1.succ ⊓ d p.2.succ) := by
          dsimp only [d']
          rw [hecast_succ, schreierRefineChain_succ d c hd h0.symm hlast.symm, hσ_cast,
            Equiv.symm_apply_apply, inf_comm (d p.2.succ) (c p.1.succ)]
        rw [h1, h2, h3, h4]
        exact ⟨zassenhausButterflyIntervals
          (hc (Fin.castSucc_le_succ p.1)) (hd (Fin.castSucc_le_succ p.2))⟩

/-! ### 4. Jordan--Hölder Equicardinality and Dedekind's Valuation Equality -/

/-- **Dedekind valuation equality** for `PaperLib.Order.rank` in a finite-dimensional modular
lattice with bottom:
`PaperLib.Order.rank (a ⊔ b) + PaperLib.Order.rank (a ⊓ b) =`
`PaperLib.Order.rank a + PaperLib.Order.rank b`. -/
theorem rank_sup_add_rank_inf {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L]
    [FiniteDimensionalOrder L] (a b : L) :
    PaperLib.Order.rank (a ⊔ b) + PaperLib.Order.rank (a ⊓ b) =
      PaperLib.Order.rank a + PaperLib.Order.rank b := by
  have h := Order.height_sup_add_height_inf a b
  rw [← PaperLib.Order.coe_rank (a ⊔ b), ← PaperLib.Order.coe_rank (a ⊓ b),
    ← PaperLib.Order.coe_rank a, ← PaperLib.Order.coe_rank b] at h
  exact_mod_cast h

/-- Along any covering chain `s` in a finite-dimensional modular lattice with bottom, the length
satisfies `s.length + PaperLib.Order.rank s.head = PaperLib.Order.rank s.last`. -/
theorem covBy_series_length_add_rank {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L]
    [FiniteDimensionalOrder L] (s : RelSeries {(x, y) : L × L | x ⋖ y}) :
    s.length + PaperLib.Order.rank s.head = PaperLib.Order.rank s.last := by
  induction s using RelSeries.inductionOn with
  | singleton x => simp
  | cons p x hx ih =>
    simp only [RelSeries.cons_length, RelSeries.head_cons, RelSeries.last_cons]
    have hrank : PaperLib.Order.rank p.head = PaperLib.Order.rank x + 1 :=
      (PaperLib.Order.covBy_iff_le_and_rank_eq_add_one.mp hx).2
    omega

/-- Any two covering series with the same endpoints in a modular lattice have the same length. -/
theorem covBy_series_length_eq {L : Type*} [Lattice L] [IsModularLattice L]
    (s₁ s₂ : RelSeries {(x, y) : L × L | x ⋖ y})
    (hhead : s₁.head = s₂.head) (hlast : s₁.last = s₂.last) :
    s₁.length = s₂.length :=
  (CompositionSeries.jordan_holder s₁ s₂ hhead hlast).length_eq

/-- Any two covering series with the same endpoints in a modular lattice admit a bijection between
their covering factors yielding order-isomorphic closed factor intervals. -/
theorem covBy_series_factor_iso {L : Type*} [Lattice L] [IsModularLattice L]
    (s₁ s₂ : RelSeries {(x, y) : L × L | x ⋖ y})
    (hhead : s₁.head = s₂.head) (hlast : s₁.last = s₂.last) :
    ∃ σ : Fin s₁.length ≃ Fin s₂.length,
      ∀ i : Fin s₁.length,
        Nonempty (Set.Icc (s₁ (Fin.castSucc i)) (s₁ i.succ) ≃o
          Set.Icc (s₂ (Fin.castSucc (σ i))) (s₂ (σ i).succ)) := by
  obtain ⟨σ, hσ⟩ := CompositionSeries.jordan_holder s₁ s₂ hhead hlast
  refine ⟨σ, fun i ↦ ?_⟩
  refine JordanHolderLattice.Iso.rel
    (fun p q : L × L ↦ Nonempty (Set.Icc p.1 p.2 ≃o Set.Icc q.1 q.2))
    ⟨OrderIso.refl _⟩ (fun ⟨f⟩ ↦ ⟨f.symm⟩) (fun ⟨f⟩ ⟨g⟩ ↦ ⟨f.trans g⟩) ?_ (hσ i)
  intro x y _
  refine ⟨(Set.orderIsoOfEq _ _ (by rw [sup_comm])).trans <|
    (diamondIsoIntervals y x).symm.trans <|
      Set.orderIsoOfEq _ _ (by rw [inf_comm])⟩

/-- Unified **Jordan--Hölder and Dedekind Rank Valuation Theorem** for finite-dimensional modular
lattices with bottom. -/
theorem jordanHolder_rankFunction_modular (L : Type*) [Lattice L] [OrderBot L]
    [IsModularLattice L] [FiniteDimensionalOrder L] :
    PaperLib.Order.rank (⊥ : L) = 0 ∧
    (∀ a b : L, a ⋖ b ↔ a ≤ b ∧ PaperLib.Order.rank b = PaperLib.Order.rank a + 1) ∧
    (∀ a b : L, PaperLib.Order.rank (a ⊔ b) + PaperLib.Order.rank (a ⊓ b) =
      PaperLib.Order.rank a + PaperLib.Order.rank b) ∧
    (∀ s₁ s₂ : RelSeries {(x, y) : L × L | x ⋖ y},
      s₁.head = s₂.head → s₁.last = s₂.last →
        s₁.length = s₂.length ∧
        s₁.length + PaperLib.Order.rank s₁.head = PaperLib.Order.rank s₁.last ∧
        ∃ σ : Fin s₁.length ≃ Fin s₂.length,
          ∀ i : Fin s₁.length,
            Nonempty (Set.Icc (s₁ (Fin.castSucc i)) (s₁ i.succ) ≃o
              Set.Icc (s₂ (Fin.castSucc (σ i))) (s₂ (σ i).succ))) := by
  refine ⟨PaperLib.Order.rank_bot, fun _ _ ↦ PaperLib.Order.covBy_iff_le_and_rank_eq_add_one,
    rank_sup_add_rank_inf, fun s₁ s₂ hhead hlast ↦ ?_⟩
  exact ⟨covBy_series_length_eq s₁ s₂ hhead hlast,
    covBy_series_length_add_rank s₁,
    covBy_series_factor_iso s₁ s₂ hhead hlast⟩

/-- **Dedekind valuation converse**: if a finite-dimensional lattice `L` satisfies
`PaperLib.Order.rank (a ⊔ b) + PaperLib.Order.rank (a ⊓ b) =`
`PaperLib.Order.rank a + PaperLib.Order.rank b` for all `a, b : L`, then `L` is modular. -/
theorem isModularLattice_of_rank_valuation {L : Type*} [Lattice L]
    [FiniteDimensionalOrder L]
    (h : ∀ a b : L, PaperLib.Order.rank (a ⊔ b) + PaperLib.Order.rank (a ⊓ b) =
      PaperLib.Order.rank a + PaperLib.Order.rank b) :
    IsModularLattice L := by
  rw [isModularLattice_iff_not_exists_pentagonTuple]
  rintro ⟨o, a, b, c, i, hp⟩
  have ha := h a c
  have hb := h b c
  rw [hp.2.2.2.2.2.1, hp.inf_eq] at ha
  rw [hp.sup_eq, hp.2.2.2.2.2.2] at hb
  have hrank : PaperLib.Order.rank a = PaperLib.Order.rank b := by omega
  exact (PaperLib.Order.rank_strictMono hp.2.1).ne hrank

/-- Characterization of modularity on finite-dimensional lattices with bottom via Dedekind's rank
valuation identity. -/
theorem isModularLattice_iff_rank_valuation (L : Type*) [Lattice L] [OrderBot L]
    [FiniteDimensionalOrder L] :
    IsModularLattice L ↔
      ∀ a b : L, PaperLib.Order.rank (a ⊔ b) + PaperLib.Order.rank (a ⊓ b) =
        PaperLib.Order.rank a + PaperLib.Order.rank b :=
  ⟨fun _ ↦ rank_sup_add_rank_inf, isModularLattice_of_rank_valuation⟩

/-! ### 5. Kurosh--Ore Minimal Join-Irreducible Replacement Theorem -/

/-- A finite set `S : Finset L` is an *irredundant join-irreducible decomposition* of `a : L` if
`S.sup id = a`, every `x ∈ S` is `SupIrred`, and removing any `x ∈ S` strictly decreases the
join. -/
def IsIrredundantSupIrredDecomp {L : Type*} [SemilatticeSup L] [OrderBot L]
    (a : L) (S : Finset L) : Prop :=
  let _ := Classical.decEq L
  S.sup id = a ∧ (∀ x ∈ S, SupIrred x) ∧ (∀ x ∈ S, (S.erase x).sup id ≠ a)

/-- Definitional equivalence for `IsIrredundantSupIrredDecomp`. -/
theorem isIrredundantSupIrredDecomp_def {L : Type*} [SemilatticeSup L] [OrderBot L]
    (a : L) (S : Finset L) :
    IsIrredundantSupIrredDecomp a S ↔
      let _ := Classical.decEq L
      S.sup id = a ∧ (∀ x ∈ S, SupIrred x) ∧ (∀ x ∈ S, (S.erase x).sup id ≠ a) :=
  Iff.rfl

/-- Characterization of `IsIrredundantSupIrredDecomp`. -/
theorem isIrredundantSupIrredDecomp_iff {L : Type*} [SemilatticeSup L] [OrderBot L]
    [DecidableEq L] (a : L) (S : Finset L) :
    IsIrredundantSupIrredDecomp a S ↔
      S.sup id = a ∧ (∀ x ∈ S, SupIrred x) ∧ (∀ x ∈ S, (S.erase x).sup id ≠ a) := by
  simp only [IsIrredundantSupIrredDecomp]
  convert Iff.rfl

private lemma exists_irredundant_subset {L : Type*} [SemilatticeSup L] [OrderBot L]
    {a : L} (U : Finset L) (hU_sup : U.sup id = a) (hU_irr : ∀ x ∈ U, SupIrred x) :
    ∃ S ⊆ U, IsIrredundantSupIrredDecomp a S := by
  classical
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    by_cases hirr : ∀ x ∈ U, (U.erase x).sup id ≠ a
    · refine ⟨U, Finset.Subset.rfl, ?_⟩
      rw [isIrredundantSupIrredDecomp_iff]
      exact ⟨hU_sup, hU_irr, hirr⟩
    · push Not at hirr
      obtain ⟨x, hxU, hxer⟩ := hirr
      have hcard : (U.erase x).card < n := hn ▸ Finset.card_erase_lt_of_mem hxU
      obtain ⟨S, hSU, hS⟩ := ih _ hcard (U.erase x) hxer
        (fun z hz ↦ hU_irr z (Finset.erase_subset x U hz)) rfl
      exact ⟨S, hSU.trans (Finset.erase_subset x U), hS⟩

/-- Every element of a well-founded join-semilattice with bottom admits an irredundant
join-irreducible decomposition. -/
theorem exists_irredundantSupIrredDecomp {L : Type*} [SemilatticeSup L] [OrderBot L]
    [WellFoundedLT L] (a : L) :
    ∃ S : Finset L, IsIrredundantSupIrredDecomp a S := by
  obtain ⟨U, hU_sup, hU_irr⟩ := exists_supIrred_decomposition a
  obtain ⟨S, _, hS⟩ := exists_irredundant_subset U hU_sup (fun x hx ↦ hU_irr hx)
  exact ⟨S, hS⟩

private lemma finset_sup_sup_const {L : Type*} [SemilatticeSup L] [OrderBot L] {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → L) (b : L) :
    s.sup f ⊔ b = s.sup (fun y ↦ f y ⊔ b) := by
  refine le_antisymm ?_ (Finset.sup_le fun y hy ↦ sup_le_sup_right (Finset.le_sup (f := f) hy) b)
  obtain ⟨y₀, hy₀⟩ := hs
  exact sup_le (Finset.sup_mono_fun fun _ _ ↦ le_sup_left)
    (le_sup_right.trans (Finset.le_sup (f := fun y ↦ f y ⊔ b) hy₀))

/-- **Kurosh--Ore Replacement Theorem**: in any modular lattice with bottom, if `S` is an
irredundant join-irreducible decomposition of `a` and `T` is any join-irreducible decomposition of
`a`, then every `x ∈ S` can be replaced by some `y ∈ T \ (S.erase x)` while preserving the join `a`.
-/
theorem kuroshOre_replacement {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L]
    {a : L} {S T : Finset L}
    (hS : IsIrredundantSupIrredDecomp a S)
    (hT_sup : T.sup id = a) (hT_irr : ∀ y ∈ T, SupIrred y)
    {x : L} (hx : x ∈ S) :
    let _ := Classical.decEq L
    ∃ y ∈ T, y ∉ S.erase x ∧ (insert y (S.erase x)).sup id = a := by
  classical
  rw [isIrredundantSupIrredDecomp_iff] at hS
  have hx_irr : SupIrred x := hS.2.1 x hx
  have ha_ne_bot : a ≠ ⊥ := by
    intro habot
    have hxle : x ≤ a := hS.1 ▸ Finset.le_sup (f := id) hx
    rw [habot, le_bot_iff] at hxle
    exact hx_irr.ne_bot hxle
  have hT_ne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact ha_ne_bot hT_sup.symm
  set b : L := (S.erase x).sup id
  have hxb_sup : x ⊔ b = a := by
    have h := Finset.sup_insert (s := S.erase x) (b := x) (f := id)
    rw [Finset.insert_erase hx, hS.1] at h
    exact h.symm
  have hba : b ≤ a := hxb_sup ▸ le_sup_right
  set u : L := T.sup (fun y ↦ x ⊓ (y ⊔ b))
  have hux : u ≤ x := Finset.sup_le fun _ _ ↦ inf_le_left
  have hub : u ⊔ b = a := by
    rw [finset_sup_sup_const T hT_ne (fun y ↦ x ⊓ (y ⊔ b)) b]
    have hterm : ∀ y ∈ T, (x ⊓ (y ⊔ b)) ⊔ b = y ⊔ b := by
      intro y hy
      have hyb_le : y ⊔ b ≤ x ⊔ b :=
        hxb_sup.symm ▸ sup_le (hT_sup ▸ Finset.le_sup (f := id) hy) hba
      rw [sup_comm (x ⊓ (y ⊔ b)) b, ← sup_inf_assoc_of_le x le_sup_right,
        sup_comm b x, inf_eq_right.mpr hyb_le]
    have hsup2 : (T.sup fun y ↦ y ⊔ b) = T.sup id ⊔ b :=
      (finset_sup_sup_const T hT_ne id b).symm
    rw [Finset.sup_congr rfl hterm, hsup2, hT_sup, sup_eq_left.mpr hba]
  have hu_eq_x : u = x := by
    have hxb_le_u : x ⊓ b ≤ u := by
      obtain ⟨y₀, hy₀⟩ := hT_ne
      exact le_trans (inf_le_inf_left x le_sup_right) (Finset.le_sup (f := fun y ↦ x ⊓ (y ⊔ b)) hy₀)
    exact eq_of_le_of_inf_le_of_sup_le hux (le_inf hxb_le_u inf_le_right) (by rw [hub, hxb_sup])
  obtain ⟨y, hyT, hy_eq⟩ := hx_irr.finset_sup_eq hu_eq_x
  have hxy : x ≤ y ⊔ b := inf_eq_left.mp hy_eq
  have hyb_eq : y ⊔ b = a := by
    refine le_antisymm (sup_le (hT_sup ▸ Finset.le_sup (f := id) hyT) hba) ?_
    rw [← hxb_sup]
    exact sup_le hxy le_sup_right
  have hy_not_mem : y ∉ S.erase x := by
    intro hymem
    have hyb : y ≤ b := Finset.le_sup (f := id) hymem
    have hba_eq : b = a := by rwa [sup_eq_right.mpr hyb] at hyb_eq
    exact hS.2.2 x hx hba_eq
  refine ⟨y, hyT, hy_not_mem, ?_⟩
  rw [Finset.sup_insert]
  exact hyb_eq

private lemma kuroshOre_card_le {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L]
    {a : L} {S T : Finset L}
    (hS : IsIrredundantSupIrredDecomp a S)
    (hT : IsIrredundantSupIrredDecomp a T) :
    S.card ≤ T.card := by
  classical
  have hS' := (isIrredundantSupIrredDecomp_iff a S).mp hS
  induction hk : (T \ S).card using Nat.strong_induction_on generalizing T with
  | ind k ih =>
    have hT_unfold := (isIrredundantSupIrredDecomp_iff a T).mp hT
    by_cases hsub : T \ S = ∅
    · rw [Finset.sdiff_eq_empty_iff_subset] at hsub
      have hST : S ⊆ T := by
        intro x hx
        by_contra hxT
        have hsub_er : T ⊆ S.erase x :=
          fun y hy ↦ Finset.mem_erase.mpr ⟨fun h ↦ hxT (h ▸ hy), hsub hy⟩
        have ha_eq : (S.erase x).sup id = a :=
          le_antisymm (hS'.1 ▸ Finset.sup_mono (Finset.erase_subset x S))
            (hT_unfold.1 ▸ Finset.sup_mono hsub_er)
        exact hS'.2.2 x hx ha_eq
      exact Finset.card_le_card hST
    · obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hsub
      rw [Finset.mem_sdiff] at hy
      obtain ⟨hyT, hyS⟩ := hy
      have hrep : ∃ x ∈ S, x ∉ T.erase y ∧ (insert x (T.erase y)).sup id = a :=
        kuroshOre_replacement hT hS'.1 hS'.2.1 hyT
      obtain ⟨x, hxS, hx_not_mem, hx_sup⟩ := hrep
      set T₁ : Finset L := insert x (T.erase y)
      have hT₁_irr : ∀ z ∈ T₁, SupIrred z := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hS'.2.1 z hxS
        · exact hT_unfold.2.1 z (Finset.erase_subset y T hz')
      obtain ⟨T', hT'T₁, hT'⟩ := exists_irredundant_subset T₁ hx_sup hT₁_irr
      have hT'_card : T'.card ≤ T.card := by
        calc T'.card ≤ T₁.card := Finset.card_le_card hT'T₁
          _ = (T.erase y).card + 1 := Finset.card_insert_of_notMem hx_not_mem
          _ = T.card := Finset.card_erase_add_one hyT
      have hsdiff_sub : T' \ S ⊆ (T \ S).erase y := by
        intro z hz
        rw [Finset.mem_sdiff] at hz
        have hzT₁ := hT'T₁ hz.1
        rcases Finset.mem_insert.mp hzT₁ with rfl | hz'
        · exact (hz.2 hxS).elim
        · rw [Finset.mem_erase] at hz'
          exact Finset.mem_erase.mpr ⟨hz'.1, Finset.mem_sdiff.mpr ⟨hz'.2, hz.2⟩⟩
      have hsdiff_lt : (T' \ S).card < k := by
        rw [← hk]
        exact (Finset.card_le_card hsdiff_sub).trans_lt
          (Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨hyT, hyS⟩))
      exact (ih _ hsdiff_lt hT' rfl).trans hT'_card

/-- **Kurosh--Ore Equicardinality Theorem**: any two irredundant join-irreducible decompositions of
the same element in a modular lattice with bottom have the same cardinality. -/
theorem kuroshOre_card_eq {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L]
    {a : L} {S T : Finset L}
    (hS : IsIrredundantSupIrredDecomp a S)
    (hT : IsIrredundantSupIrredDecomp a T) :
    S.card = T.card :=
  le_antisymm (kuroshOre_card_le hS hT) (kuroshOre_card_le hT hS)

/-- **Kurosh--Ore Irredundant Replacement Theorem**: if `S` and `T` are irredundant
join-irreducible decompositions of `a` in a modular lattice with bottom, then every `x ∈ S` can be
replaced by some `y ∈ T \ (S.erase x)` such that `insert y (S.erase x)` is again an irredundant
join-irreducible decomposition of `a`. -/
theorem kuroshOre_irredundant_replacement {L : Type*} [Lattice L] [OrderBot L]
    [IsModularLattice L] {a : L} {S T : Finset L}
    (hS : IsIrredundantSupIrredDecomp a S)
    (hT : IsIrredundantSupIrredDecomp a T)
    {x : L} (hx : x ∈ S) :
    let _ := Classical.decEq L
    ∃ y ∈ T, y ∉ S.erase x ∧ IsIrredundantSupIrredDecomp a (insert y (S.erase x)) := by
  classical
  have hS' := (isIrredundantSupIrredDecomp_iff a S).mp hS
  have hT' := (isIrredundantSupIrredDecomp_iff a T).mp hT
  have hrep : ∃ y ∈ T, y ∉ S.erase x ∧ (insert y (S.erase x)).sup id = a :=
    kuroshOre_replacement hS hT'.1 hT'.2.1 hx
  obtain ⟨y, hyT, hy_not_mem, hsup⟩ := hrep
  set S₁ : Finset L := insert y (S.erase x)
  have hS₁_irr : ∀ z ∈ S₁, SupIrred z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hT'.2.1 z hyT
    · exact hS'.2.1 z (Finset.erase_subset x S hz')
  have hS₁_card : S₁.card = S.card := by
    rw [Finset.card_insert_of_notMem hy_not_mem, Finset.card_erase_add_one hx]
  refine ⟨y, hyT, hy_not_mem, ?_⟩
  rw [isIrredundantSupIrredDecomp_iff]
  refine ⟨hsup, hS₁_irr, fun z hz hzer ↦ ?_⟩
  obtain ⟨S', hS'S₁, hS'⟩ := exists_irredundant_subset (S₁.erase z) hzer
    (fun w hw ↦ hS₁_irr w (Finset.erase_subset z S₁ hw))
  have hcard_lt : S'.card < S.card := by
    calc S'.card ≤ (S₁.erase z).card := Finset.card_le_card hS'S₁
      _ < S₁.card := Finset.card_erase_lt_of_mem hz
      _ = S.card := hS₁_card
  exact hcard_lt.ne (kuroshOre_card_eq hS' hS)

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

/-- `PentagonN5` exhibits a concrete pentagon tuple `(bot, a, b, c, top)`. -/
theorem pentagonN5_isPentagonTuple :
    IsPentagonTuple PentagonN5.bot PentagonN5.a PentagonN5.b PentagonN5.c PentagonN5.top :=
  ⟨pentagonN5_bot_lt_a, pentagonN5_a_lt_b, pentagonN5_b_lt_top,
   pentagonN5_bot_lt_c, pentagonN5_c_lt_top, rfl, rfl⟩

/-- `PentagonN5` is not modular. -/
theorem pentagonN5_not_isModularLattice : ¬ IsModularLattice PentagonN5 :=
  pentagonN5_isPentagonTuple.not_modular

/-- `PentagonN5` is not Arguesian. -/
theorem pentagonN5_not_isArguesianLattice : ¬ IsArguesianLattice PentagonN5 :=
  fun h ↦ pentagonN5_not_isModularLattice (isModularLattice_of_isArguesianLattice h)

private lemma finiteDimensionalOrder_of_finite {γ : Type*} [Preorder γ] [Finite γ]
    [Nonempty γ] : FiniteDimensionalOrder γ := by
  have : Fintype γ := Fintype.ofFinite γ
  rw [Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top]
  refine ⟨Order.krullDim_ne_bot_iff.mpr ‹Nonempty γ›, fun htop ↦ ?_⟩
  have hle : Order.krullDim γ ≤ (Fintype.card γ : WithBot ℕ∞) := by
    rw [Order.krullDim_eq_iSup_length]
    trans ((Fintype.card γ : ℕ∞) : WithBot ℕ∞)
    · rw [WithBot.coe_le_coe]
      refine ciSup_le fun p ↦ ?_
      rw [Nat.cast_le]
      have hcard : p.length + 1 ≤ Fintype.card γ := by
        simpa using Fintype.card_le_of_injective p p.strictMono.injective
      exact (Nat.le_succ p.length).trans hcard
    · simp
  rw [htop] at hle
  have hlt : (Fintype.card γ : WithBot ℕ∞) < ⊤ :=
    WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)
  exact hlt.not_ge hle

private lemma modularM_isAtom (I : Type*) (i : I) : IsAtom (ModularM.atom i) := by
  refine ⟨fun h ↦ ?_, fun x hx ↦ ?_⟩
  · rw [ModularM.bot_eq] at h
    cases h
  · cases x with
    | bot => rfl
    | atom j =>
      exfalso
      rcases hx with ⟨hle, hnotle⟩
      change ModularM.atom j = ModularM.bot ∨
        ModularM.atom i = ModularM.top ∨ ModularM.atom j = ModularM.atom i at hle
      rcases hle with h | h | h
      · cases h
      · cases h
      · exact hnotle (Or.inr (Or.inr h.symm))
    | top =>
      exfalso
      have hle : (ModularM.top : ModularM I) ≤ ModularM.atom i := hx.le
      change (ModularM.top : ModularM I) = ModularM.bot ∨
        ModularM.atom i = ModularM.top ∨ (ModularM.top : ModularM I) = ModularM.atom i at hle
      rcases hle with h | h | h <;> cases h

private lemma modularM_bot_covBy_atom (I : Type*) (i : I) :
    (⊥ : ModularM I) ⋖ ModularM.atom i :=
  (modularM_isAtom I i).bot_covBy

private lemma modularM_atom_covBy_top (I : Type*) (i : I) :
    ModularM.atom i ⋖ (⊤ : ModularM I) := by
  refine ⟨?_, fun x hx₁ hx₂ ↦ ?_⟩
  · rw [ModularM.top_eq, lt_iff_le_not_ge]
    refine ⟨?_, ?_⟩
    · change ModularM.atom i = ModularM.bot ∨
        (ModularM.top : ModularM I) = ModularM.top ∨
        ModularM.atom i = (ModularM.top : ModularM I)
      exact Or.inr (Or.inl rfl)
    · intro hle
      change (ModularM.top : ModularM I) = ModularM.bot ∨
        ModularM.atom i = ModularM.top ∨
        (ModularM.top : ModularM I) = ModularM.atom i at hle
      rcases hle with h | h | h <;> cases h
  · cases x with
    | bot =>
      have hle : ModularM.atom i ≤ (ModularM.bot : ModularM I) := hx₁.le
      change ModularM.atom i = ModularM.bot ∨
        (ModularM.bot : ModularM I) = ModularM.top ∨
        ModularM.atom i = (ModularM.bot : ModularM I) at hle
      rcases hle with h | h | h <;> cases h
    | atom j =>
      rcases hx₁ with ⟨hle, hnotle⟩
      change ModularM.atom i = ModularM.bot ∨
        ModularM.atom j = ModularM.top ∨ ModularM.atom i = ModularM.atom j at hle
      rcases hle with h | h | h
      · cases h
      · cases h
      · exact hnotle (Or.inr (Or.inr h.symm))
    | top => exact hx₂.ne rfl

private lemma modularM_fin_three_finite : Finite (ModularM (Fin 3)) := by
  refine Finite.of_injective
    (fun x : ModularM (Fin 3) ↦ match x with
      | .bot => (0 : Fin 5)
      | .atom i => ⟨i.val + 1, by omega⟩
      | .top => 4) fun x y hxy ↦ ?_
  cases x <;> cases y <;> simp only [Fin.ext_iff] at hxy
  all_goals first
    | rfl
    | omega
    | exact congrArg ModularM.atom (Fin.ext (by omega))

/-- Concrete non-distributive modular witness on `ModularM (Fin 3)`: modular, non-distributive,
of rank `2`, with two distinct irredundant join-irreducible decompositions `{atom 0, atom 1}`
and `{atom 0, atom 2}` of `⊤`. -/
theorem modularM_fin_three_witness :
    IsModularLattice (ModularM (Fin 3)) ∧
    (¬ ∀ x y z : ModularM (Fin 3), (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)) ∧
    PaperLib.Order.rank (⊤ : ModularM (Fin 3)) = 2 ∧
    IsIrredundantSupIrredDecomp (⊤ : ModularM (Fin 3)) {ModularM.atom 0, ModularM.atom 1} ∧
    IsIrredundantSupIrredDecomp (⊤ : ModularM (Fin 3)) {ModularM.atom 0, ModularM.atom 2} ∧
    ({ModularM.atom 0, ModularM.atom 1} : Finset (ModularM (Fin 3))) ≠
      {ModularM.atom 0, ModularM.atom 2} := by
  have : Finite (ModularM (Fin 3)) := modularM_fin_three_finite
  have : FiniteDimensionalOrder (ModularM (Fin 3)) := finiteDimensionalOrder_of_finite
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · push Not
    exact ModularM.not_distrib_fin_three
  · let s : RelSeries {(x, y) : ModularM (Fin 3) × ModularM (Fin 3) | x ⋖ y} :=
      { length := 2
        toFun := ![⊥, ModularM.atom 0, ⊤]
        step := fun i ↦ by
          fin_cases i
          · exact modularM_bot_covBy_atom (Fin 3) 0
          · exact modularM_atom_covBy_top (Fin 3) 0 }
    have hlen := covBy_series_length_add_rank s
    have hbot : PaperLib.Order.rank (ModularM.bot : ModularM (Fin 3)) = 0 :=
      PaperLib.Order.rank_bot
    simpa [s, RelSeries.head, RelSeries.last, hbot] using hlen.symm
  · rw [isIrredundantSupIrredDecomp_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp [ModularM.atom_sup_atom_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (modularM_isAtom (Fin 3) 0).supIrred
      · exact (modularM_isAtom (Fin 3) 1).supIrred
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · have hne : (ModularM.atom 0 : ModularM (Fin 3)) ∉
            ({ModularM.atom 1} : Finset (ModularM (Fin 3))) := by decide
        rw [Finset.erase_insert hne, Finset.sup_singleton, id_eq]
        decide
      · rw [Finset.erase_insert_of_ne (by decide), Finset.erase_singleton]
        simp only [Finset.sup_insert, Finset.sup_empty, sup_bot_eq, id_eq]
        decide
  · rw [isIrredundantSupIrredDecomp_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp [ModularM.atom_sup_atom_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (modularM_isAtom (Fin 3) 0).supIrred
      · exact (modularM_isAtom (Fin 3) 2).supIrred
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · have hne : (ModularM.atom 0 : ModularM (Fin 3)) ∉
            ({ModularM.atom 2} : Finset (ModularM (Fin 3))) := by decide
        rw [Finset.erase_insert hne, Finset.sup_singleton, id_eq]
        decide
      · rw [Finset.erase_insert_of_ne (by decide), Finset.erase_singleton]
        simp only [Finset.sup_insert, Finset.sup_empty, sup_bot_eq, id_eq]
        decide
  · intro heq
    have hmem : (ModularM.atom 1 : ModularM (Fin 3)) ∈
        ({ModularM.atom 0, ModularM.atom 2} : Finset (ModularM (Fin 3))) := by
      rw [← heq]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h <;> cases h

private lemma bool_prod_covBy_one : ((false, false) : Bool × Bool) ⋖ (true, false) := by
  refine ⟨⟨⟨by decide, by decide⟩, fun h ↦ absurd h.1 (by decide)⟩, fun z hz₁ hz₂ ↦ ?_⟩
  rcases z with ⟨a, b⟩
  rcases hz₁ with ⟨hle₁, hnot₁⟩
  rcases hz₂ with ⟨hle₂, hnot₂⟩
  cases a <;> cases b <;> simp_all

private lemma bool_prod_covBy_two : ((true, false) : Bool × Bool) ⋖ (true, true) := by
  refine ⟨⟨⟨by decide, by decide⟩, fun h ↦ absurd h.2 (by decide)⟩, fun z hz₁ hz₂ ↦ ?_⟩
  rcases z with ⟨a, b⟩
  rcases hz₁ with ⟨hle₁, hnot₁⟩
  rcases hz₂ with ⟨hle₂, hnot₂⟩
  cases a <;> cases b <;> simp_all

/-- Concrete distributive and Arguesian witness on `Bool × Bool` of rank `2`. -/
theorem bool_prod_bool_witness :
    IsArguesianLattice (Bool × Bool) ∧
    IsModularLattice (Bool × Bool) ∧
    PaperLib.Order.rank (⊤ : Bool × Bool) = 2 := by
  have : FiniteDimensionalOrder (Bool × Bool) := finiteDimensionalOrder_of_finite
  refine ⟨isArguesianLattice_of_distribLattice (Bool × Bool), inferInstance, ?_⟩
  let s : RelSeries {(x, y) : (Bool × Bool) × (Bool × Bool) | x ⋖ y} :=
    { length := 2
      toFun := ![(false, false), (true, false), (true, true)]
      step := fun i ↦ by
        fin_cases i
        · exact bool_prod_covBy_one
        · exact bool_prod_covBy_two }
  have hlen := covBy_series_length_add_rank s
  have hbot : PaperLib.Order.rank (false, false) = 0 := PaperLib.Order.rank_bot
  have htop : (⊤ : Bool × Bool) = (true, true) := rfl
  rw [htop]
  simpa [s, RelSeries.head, RelSeries.last, hbot] using hlen.symm

/-- Concrete nontrivial Arguesian (and hence modular) witness on `Submodule ℚ (Fin 2 → ℚ)`. -/
theorem submodule_fin_two_rat_witness :
    Nontrivial (Submodule ℚ (Fin 2 → ℚ)) ∧
    IsArguesianLattice (Submodule ℚ (Fin 2 → ℚ)) ∧
    IsModularLattice (Submodule ℚ (Fin 2 → ℚ)) :=
  ⟨inferInstance, isArguesianLattice_submodule ℚ (Fin 2 → ℚ), inferInstance⟩

end OrderTheory.ClosureModular
