module

public import PaperLib.Order.Lattice.ModularIntervalLength

/-!
# Order Height Refinement and Anti-Isomorphism Duality in Modular Lattices

This module establishes finiteness, monotonicity, upward covering and downward one-step height
refinements, and order anti-isomorphism height additivity on bounded modular lattices of finite
order Krull dimension, building on Jordan–Hölder interval length additivity from
`PaperLib.Order.Lattice.ModularIntervalLength`.

## Main declarations

- `Order.height_lt_top_of_krullDim_ne_top`, `Order.toNat_height_mono`,
  `Order.krullDim_ne_top_of_finite`: finiteness and monotonicity of order height under finite
  order Krull dimension, and finiteness of Krull dimension on finite preorders.
- `Order.intervalLength_eq_one_of_covBy`,
  `Order.exists_covBy_and_height_eq_succ_of_lt_top`,
  `Order.exists_le_and_toNat_height_eq_succ`,
  `Order.exists_le_and_toNat_height_eq_pred`: unit interval length of covering pairs and upward
  and downward one-step natural height refinements.
- `Order.height_add_coheight_eq_height_top`,
  `Order.height_ofDual_add_height_eq_height_top`,
  `Order.toNat_height_ofDual_add_toNat_height_eq`: height–coheight additivity and
  complementary height identities for order anti-isomorphisms `σ : Y ≃o Yᵒᵈ` of bounded modular
  lattices.
-/

public section

namespace Order

section FinitenessAndCovering

/-- In a preordered type with greatest element $\top$ and finite order Krull dimension
(`Order.krullDim Y ≠ ⊤`), every element has finite height `Order.height y < ⊤`. -/
lemma height_lt_top_of_krullDim_ne_top {Y : Type*} [Preorder Y] [OrderTop Y]
    (hfin : Order.krullDim Y ≠ ⊤) (y : Y) : Order.height y < ⊤ := by
  have htop : (Order.height (⊤ : Y) : WithBot ℕ∞) ≠ ⊤ := by
    rw [Order.height_top_eq_krullDim]
    exact hfin
  have htop' : Order.height (⊤ : Y) < ⊤ := lt_top_iff_ne_top.mpr fun h ↦
    htop (by rw [h]; rfl)
  exact (Order.height_mono (le_top : y ≤ ⊤)).trans_lt htop'

/-- Monotonicity of natural-valued order height `ENat.toNat (Order.height ·)` on any preordered
type with greatest element $\top$ and finite Krull dimension (`Order.krullDim Y ≠ ⊤`). -/
lemma toNat_height_mono {Y : Type*} [Preorder Y] [OrderTop Y]
    (hfin : Order.krullDim Y ≠ ⊤) : Monotone (fun y : Y ↦ ENat.toNat (Order.height y)) := by
  intro x y hxy
  apply ENat.toNat_le_of_le_natCast
  rw [ENat.natCast_toNat (height_lt_top_of_krullDim_ne_top hfin y).ne]
  exact Order.height_mono hxy

/-- Any finite preordered type has finite order Krull dimension (`Order.krullDim Y ≠ ⊤`). -/
lemma krullDim_ne_top_of_finite {Y : Type*} [Preorder Y] [Finite Y] :
    Order.krullDim Y ≠ ⊤ := by
  have : Fintype Y := Fintype.ofFinite Y
  have hle : Order.krullDim Y ≤ (Fintype.card Y : WithBot ℕ∞) := by
    rw [Order.krullDim]
    refine iSup_le fun p ↦ WithBot.coe_le_coe.mpr ?_
    have hcard : p.length + 1 ≤ Fintype.card Y := by
      simpa using Fintype.card_le_of_injective p p.strictMono.injective
    exact_mod_cast (Nat.le_of_lt (Nat.lt_of_succ_le hcard))
  intro htop
  rw [htop, top_le_iff] at hle
  exact (ENat.natCast_ne_top (Fintype.card Y)) (WithBot.coe_inj.mp hle)

/-- Any covering pair $x \lessdot y$ (`x ⋖ y`) in a partial order spans a closed interval of
Jordan–Hölder length $1$ (`Order.intervalLength x y = 1`). -/
lemma intervalLength_eq_one_of_covBy {Y : Type*} [PartialOrder Y] {x y : Y} (hxy : x ⋖ y) :
    Order.intervalLength x y = 1 := by
  have : Fact (x ≤ y) := ⟨hxy.le⟩
  have : Nontrivial (Set.Icc x y) := ⟨⟨⟨x, Set.left_mem_Icc.mpr hxy.le⟩,
    ⟨y, Set.right_mem_Icc.mpr hxy.le⟩, fun h ↦ hxy.lt.ne (congrArg Subtype.val h)⟩⟩
  have : IsSimpleOrder (Set.Icc x y) := by
    refine ⟨fun z ↦ ?_⟩
    rcases eq_or_lt_of_le z.2.1 with h1 | h1
    · exact Or.inl (Subtype.ext h1.symm)
    · rcases eq_or_lt_of_le z.2.2 with h2 | h2
      · exact Or.inr (Subtype.ext h2)
      · exact (hxy.2 h1 h2).elim
  apply WithBot.coe_injective
  rw [Order.coe_intervalLength hxy.le, Order.krullDim_of_isSimpleOrder]
  rfl

end FinitenessAndCovering

section HeightRefinementAndDuality

/-- In a bounded modular lattice `Y` of finite Krull dimension (`Order.krullDim Y ≠ ⊤`), every
element `u : Y` of natural height strictly below `ENat.toNat (Order.height (⊤ : Y))` admits an
upward cover `v : Y` (`u ⋖ v`) satisfying
`ENat.toNat (Order.height v) = ENat.toNat (Order.height u) + 1`. -/
theorem exists_covBy_and_height_eq_succ_of_lt_top {Y : Type*} [Lattice Y] [BoundedOrder Y]
    [IsModularLattice Y] (hfin : Order.krullDim Y ≠ ⊤) {u : Y}
    (hu : ENat.toNat (Order.height u) < ENat.toNat (Order.height (⊤ : Y))) :
    ∃ v : Y, u ⋖ v ∧ ENat.toNat (Order.height v) = ENat.toNat (Order.height u) + 1 := by
  have hu_fin := height_lt_top_of_krullDim_ne_top hfin u
  have htop_fin := height_lt_top_of_krullDim_ne_top hfin (⊤ : Y)
  have hlt_h : Order.height u < Order.height (⊤ : Y) := by
    rw [← ENat.natCast_toNat hu_fin.ne, ← ENat.natCast_toNat htop_fin.ne]
    exact_mod_cast hu
  have hu_lt : u < ⊤ := lt_of_le_of_ne le_top fun h ↦ (h ▸ hlt_h).false
  have : Fact (u ≤ ⊤) := ⟨le_top⟩
  have hkd : Order.krullDim (Set.Icc u ⊤) ≠ ⊤ := by
    intro hkd_top
    have hle : Order.krullDim (Set.Icc u ⊤) ≤ Order.krullDim Y :=
      Order.krullDim_le_of_orderEmbedding
        (RelEmbedding.mk ⟨Subtype.val, Subtype.val_injective⟩ Iff.rfl)
    rw [hkd_top, top_le_iff] at hle
    exact hfin hle
  obtain ⟨s, hs0, hsn⟩ := ModularLattice.exists_compositionSeries_of_krullDim_ne_top hkd
  have hlen : 0 < s.length := by
    by_contra h0
    have h0' : s.length = 0 := by omega
    have heq : s.head = s.last := by
      simp [RelSeries.head, RelSeries.last, Fin.ext_iff, h0']
    rw [hs0, hsn] at heq
    exact hu_lt.ne (congrArg Subtype.val heq)
  let v : Y := (s ⟨1, Nat.succ_lt_succ hlen⟩ : Y)
  have hcov_icc : s ⟨0, Nat.zero_lt_succ _⟩ ⋖ s ⟨1, Nat.succ_lt_succ hlen⟩ :=
    s.step ⟨0, hlen⟩
  have h0_eq : (s ⟨0, Nat.zero_lt_succ _⟩ : Y) = u := congrArg Subtype.val hs0
  have huv : u ⋖ v := by
    refine ⟨?_, fun z h1 h2 ↦ ?_⟩
    · exact h0_eq ▸ (hcov_icc.lt : (s ⟨0, Nat.zero_lt_succ _⟩ : Y) < v)
    · have hz_mem : z ∈ Set.Icc u ⊤ := ⟨h1.le, le_top⟩
      have hz1 : s ⟨0, Nat.zero_lt_succ _⟩ < ⟨z, hz_mem⟩ := by
        change (s ⟨0, Nat.zero_lt_succ _⟩ : Y) < z
        rw [h0_eq]
        exact h1
      exact hcov_icc.2 hz1 h2
  have hadd : Order.height v = Order.height u + 1 := by
    rw [← Order.intervalLength_bot_eq_height, ← Order.intervalLength_bot_eq_height,
      Order.intervalLength_eq_add (bot_le : ⊥ ≤ u) huv.le,
      intervalLength_eq_one_of_covBy huv]
  refine ⟨v, huv, ?_⟩
  rw [hadd, ENat.toNat_add hu_fin.ne (by simp), ENat.toNat_one]

/-- Upward one-step natural height refinement in a bounded modular lattice of finite Krull
dimension: whenever `ENat.toNat (Order.height u) < ENat.toNat (Order.height (⊤ : Y))`, there
exists `v ≥ u` with `ENat.toNat (Order.height v) = ENat.toNat (Order.height u) + 1`. -/
theorem exists_le_and_toNat_height_eq_succ {Y : Type*} [Lattice Y] [BoundedOrder Y]
    [IsModularLattice Y] (hfin : Order.krullDim Y ≠ ⊤) {u : Y}
    (hu : ENat.toNat (Order.height u) < ENat.toNat (Order.height (⊤ : Y))) :
    ∃ v : Y, u ≤ v ∧ ENat.toNat (Order.height v) = ENat.toNat (Order.height u) + 1 := by
  obtain ⟨v, huv, hv⟩ := exists_covBy_and_height_eq_succ_of_lt_top hfin hu
  exact ⟨v, huv.le, hv⟩

/-- Downward one-step natural height refinement in a preordered type with greatest element $\top$
and finite Krull dimension: for every `v : Y` with `0 < ENat.toNat (Order.height v)`, there exists
`u ≤ v` satisfying `ENat.toNat (Order.height u) = ENat.toNat (Order.height v) - 1`. -/
theorem exists_le_and_toNat_height_eq_pred {Y : Type*} [Preorder Y] [OrderTop Y]
    (hfin : Order.krullDim Y ≠ ⊤) {v : Y} (hv : 0 < ENat.toNat (Order.height v)) :
    ∃ u : Y, u ≤ v ∧ ENat.toNat (Order.height u) = ENat.toNat (Order.height v) - 1 := by
  have hv_fin := height_lt_top_of_krullDim_ne_top hfin v
  set n := ENat.toNat (Order.height v) - 1
  have hlt : (n : ℕ∞) < Order.height v := by
    rw [← ENat.natCast_toNat hv_fin.ne]
    exact_mod_cast (Nat.sub_lt hv Nat.zero_lt_one)
  obtain ⟨u, huv, hu⟩ := (Order.coe_lt_height_iff hv_fin).mp hlt
  refine ⟨u, huv.le, ?_⟩
  rw [hu, ENat.toNat_natCast]

/-- In any bounded modular lattice `Y`, every element `y : Y` satisfies
`Order.height y + Order.coheight y = Order.height (⊤ : Y)`. -/
theorem height_add_coheight_eq_height_top {Y : Type*} [Lattice Y] [BoundedOrder Y]
    [IsModularLattice Y] (y : Y) :
    Order.height y + Order.coheight y = Order.height (⊤ : Y) := by
  have hico : Order.intervalLength y (⊤ : Y) = Order.coheight y := by
    apply WithBot.coe_injective
    rw [Order.coe_intervalLength (le_top : y ≤ ⊤), Order.coheight_eq_krullDim_Ici]
    exact Order.krullDim_eq_of_orderIso
      { toFun z := ⟨z.1, z.2.1⟩
        invFun z := ⟨z.1, z.2, le_top⟩
        left_inv _ := rfl
        right_inv _ := rfl
        map_rel_iff' := Iff.rfl }
  rw [← Order.intervalLength_bot_eq_height y, ← Order.intervalLength_bot_eq_height (⊤ : Y),
    Order.intervalLength_eq_add (bot_le : ⊥ ≤ y) (le_top : y ≤ ⊤), hico]

/-- In any bounded modular lattice `Y`, any order anti-isomorphism `σ : Y ≃o Yᵒᵈ` satisfies
`Order.height (OrderDual.ofDual (σ y)) + Order.height y = Order.height (⊤ : Y)`. -/
theorem height_ofDual_add_height_eq_height_top {Y : Type*} [Lattice Y] [BoundedOrder Y]
    [IsModularLattice Y] (σ : Y ≃o Yᵒᵈ) (y : Y) :
    Order.height (OrderDual.ofDual (σ y)) + Order.height y = Order.height (⊤ : Y) := by
  have hcoheight : Order.coheight (OrderDual.ofDual (σ y)) = Order.height y := by
    rw [Order.coheight]
    change Order.height (σ y) = Order.height y
    exact Order.height_orderIso σ y
  rw [← hcoheight]
  exact height_add_coheight_eq_height_top (OrderDual.ofDual (σ y))

/-- Natural-number form of `Order.height_ofDual_add_height_eq_height_top` when
`Order.krullDim Y ≠ ⊤`. -/
theorem toNat_height_ofDual_add_toNat_height_eq {Y : Type*} [Lattice Y] [BoundedOrder Y]
    [IsModularLattice Y] (hfin : Order.krullDim Y ≠ ⊤) (σ : Y ≃o Yᵒᵈ) (y : Y) :
    ENat.toNat (Order.height (OrderDual.ofDual (σ y))) + ENat.toNat (Order.height y) =
      ENat.toNat (Order.height (⊤ : Y)) := by
  have h1 := height_lt_top_of_krullDim_ne_top hfin (OrderDual.ofDual (σ y))
  have h2 := height_lt_top_of_krullDim_ne_top hfin y
  have h3 := height_lt_top_of_krullDim_ne_top hfin (⊤ : Y)
  have hsum := height_ofDual_add_height_eq_height_top σ y
  rw [← ENat.natCast_toNat h1.ne, ← ENat.natCast_toNat h2.ne,
    ← ENat.natCast_toNat h3.ne, ← Nat.cast_add] at hsum
  exact Nat.cast_injective hsum

end HeightRefinementAndDuality

end Order
