module

public import PaperLib.Order.Hom.ConePreserving.Basic
public import PaperLib.Order.UpperLower.NoetherianPoset
public import Mathlib.Order.Comparable
public import Mathlib.Order.Hom.Lattice
public import Mathlib.Order.Minimal
public import Mathlib.Order.Sum.Order

/-!
# Berrone's Theorem, Directly Decomposable Maps, Chain Criteria, and Ordinal Sums

This module develops semilattice, lattice, chain, descending-chain-condition, and ordinal-sum
theorems for monotone, strictly monotone, and upper-cone-preserving mappings, proved under
standard Lean axioms:

1. **Berrone's characterization of chains**: every monotone map from a linear order into a join- or
   meet-semilattice preserves joins or meets (`PaperLib.Order.Monotone.map_sup_of_linearOrder`,
   `PaperLib.Order.Monotone.map_inf_of_linearOrder`); conversely, a join-semilattice,
   meet-semilattice, or lattice is a chain (`Std.Total (· ≤ ·)`) if and only if every monotone
   endomap is a semilattice or lattice homomorphism
   (`PaperLib.Order.stdTotal_iff_forall_monotone_sup_eq`,
   `PaperLib.Order.stdTotal_iff_forall_monotone_supHom`,
   `PaperLib.Order.stdTotal_iff_forall_monotone_inf_eq`,
   `PaperLib.Order.stdTotal_iff_forall_monotone_infHom`,
   `PaperLib.Order.stdTotal_iff_forall_monotone_lattice_eq`,
   `PaperLib.Order.stdTotal_iff_forall_monotone_latticeHom`).
2. **Directly decomposable maps**: `PaperLib.Order.IsDirectlyDecomposable g`
   (`∃ g₁ g₂, Prod.map g₁ g₂ = g`) is characterized on nonempty product domains by coordinate
   projection constancy (`PaperLib.Order.isDirectlyDecomposable_iff_fst_snd_eq`), satisfies
   factorwise monotonicity on nonempty posets
   (`PaperLib.Order.IsDirectlyDecomposable.monotone_factors`), and forces every monotone directly
   decomposable map from a product of two chains into a product of two lattices to be a lattice
   homomorphism (`PaperLib.Order.IsDirectlyDecomposable.lattice_eq_of_monotone`,
   `PaperLib.Order.IsDirectlyDecomposable.toLatticeHom`,
   `PaperLib.Order.IsDirectlyDecomposable.exists_latticeHom_of_monotone`).
3. **Chain criteria and minimal-upper-bound / DCC obstructions**: monotone and strictly monotone
   maps between linear orders preserve all binary upper cones if and only if their range is an
   upper set (`PaperLib.Order.Monotone.isUpperConePreserving_iff_Ici_subset_range`,
   `PaperLib.Order.Monotone.isUpperConePreserving_iff_isUpperSet_range`,
   `PaperLib.Order.StrictMono.isUpperConePreserving_iff_isUpperSet_range`). On a partial order, any
   incomparable pair whose upper cone has a minimal element
   (`PaperLib.Order.exists_monotone_image_upperBounds_ne_of_minimal`), and hence any non-chain
   partial order with `WellFoundedLT`
   (`PaperLib.Order.exists_monotone_not_isStrictlyUpperConePreserving_of_wellFoundedLT`), admits a
   monotone endomap failing strict upper cone preservation.
4. **Ordinal sum of an antichain and a finite chain**: on `A ⊕ₗ C` where `A` is an antichain and
   `C` is a finite linear order, every strictly monotone endomap fixes `C` pointwise
   (`PaperLib.Order.StrictMono.sumLex_inr_eq_self`), maps `A` into `A`
   (`PaperLib.Order.StrictMono.sumLex_inl_mem_range_inl`), and is strongly upper cone preserving
   (`PaperLib.Order.StrictMono.isStronglyUpperConePreserving_sumLex`).
5. **Concrete witnesses and sharpness**: a monotone non-join-homomorphism on `Bool × Bool`
   (`PaperLib.Order.exists_monotone_not_sup_eq_bool_prod`), the nontrivial involutive swap on
   `Order.DiscreteAntichain (Fin 2) ⊕ₗ Fin 2` (`PaperLib.Order.swapFinTwoSumLex`,
   `PaperLib.Order.isStronglyUpperConePreserving_swap_finTwo_sumLex`), and sharpness witnesses
   (`PaperLib.Order.collapseFinTwoSumLex`,
   `PaperLib.Order.not_isStrictlyUpperConePreserving_collapseFinTwoSumLex`,
   `PaperLib.Order.exists_strictMono_not_isStronglyUpperConePreserving_empty_sumLex_nat`).

## Main definitions

- `PaperLib.Order.IsDirectlyDecomposable`: predicate for maps between Cartesian products that
  factor as `Prod.map g₁ g₂`.
- `PaperLib.Order.IsDirectlyDecomposable.toLatticeHom`: bundled `LatticeHom` induced by a monotone
  directly decomposable map from a product of two chains into a product of two lattices.
- `PaperLib.Order.swapFinTwoSumLex`: involutive swap on the antichain summand of
  `Order.DiscreteAntichain (Fin 2) ⊕ₗ Fin 2`.
- `PaperLib.Order.collapseFinTwoSumLex`: non-injective collapse map on
  `Order.DiscreteAntichain (Fin 2) ⊕ₗ Fin 1`.

## Main results

- `PaperLib.Order.Monotone.map_sup_of_linearOrder`,
  `PaperLib.Order.stdTotal_iff_forall_monotone_sup_eq`,
  `PaperLib.Order.stdTotal_iff_forall_monotone_supHom`,
  `PaperLib.Order.Monotone.map_inf_of_linearOrder`,
  `PaperLib.Order.stdTotal_iff_forall_monotone_inf_eq`,
  `PaperLib.Order.stdTotal_iff_forall_monotone_infHom`,
  `PaperLib.Order.stdTotal_iff_forall_monotone_lattice_eq`,
  `PaperLib.Order.stdTotal_iff_forall_monotone_latticeHom`
- `PaperLib.Order.isDirectlyDecomposable_def`, `PaperLib.Order.isDirectlyDecomposable_iff`,
  `PaperLib.Order.isDirectlyDecomposable_prodMap`,
  `PaperLib.Order.isDirectlyDecomposable_iff_fst_snd_eq`,
  `PaperLib.Order.IsDirectlyDecomposable.monotone_factors`,
  `PaperLib.Order.IsDirectlyDecomposable.monotone_prodMap_iff`,
  `PaperLib.Order.IsDirectlyDecomposable.lattice_eq_of_monotone`,
  `PaperLib.Order.IsDirectlyDecomposable.exists_latticeHom_of_monotone`
- `PaperLib.Order.Monotone.isUpperConePreserving_iff_Ici_subset_range`,
  `PaperLib.Order.Monotone.isUpperConePreserving_iff_isUpperSet_range`,
  `PaperLib.Order.StrictMono.isUpperConePreserving_iff_isUpperSet_range`,
  `PaperLib.Order.exists_monotone_image_upperBounds_ne_of_minimal`,
  `PaperLib.Order.exists_monotone_not_isStrictlyUpperConePreserving_of_wellFoundedLT`
- `PaperLib.Order.StrictMono.sumLex_inr_eq_self`,
  `PaperLib.Order.StrictMono.sumLex_inl_mem_range_inl`,
  `PaperLib.Order.StrictMono.isStronglyUpperConePreserving_sumLex`
- `PaperLib.Order.exists_monotone_not_sup_eq_bool_prod`,
  `PaperLib.Order.strictMono_swapFinTwoSumLex`, `PaperLib.Order.swapFinTwoSumLex_ne_id`,
  `PaperLib.Order.isStronglyUpperConePreserving_swap_finTwo_sumLex`,
  `PaperLib.Order.exists_strictMono_ne_id_isStronglyUpperConePreserving_finTwo_sumLex`,
  `PaperLib.Order.not_isStrictlyUpperConePreserving_collapseFinTwoSumLex`,
  `PaperLib.Order.exists_strictMono_not_isStronglyUpperConePreserving_empty_sumLex_nat`

## References

- I. Chajda and H. Länger, *Monotone and cone preserving mappings on posets*,
  Math. Bohem. **147** (2022), no. 4, 495–506. DOI: `10.21136/mb.2022.0026-21`.
- L. R. Berrone, *The homomorphism equation on semilattices*, Aequationes Math. (2020).
  DOI: `10.1007/s00010-020-00699-1`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed.,
  Cambridge University Press, 2002. ISBN: `0-521-78451-4`.
- F. W. Lawvere, *Ordinal sums and equational doctrines*, Lecture Notes in Mathematics,
  Springer, 1969. DOI: `10.1007/bfb0083085`.
-/

public section

namespace PaperLib.Order

/-! ### Berrone's characterization of chains -/

section Berrone

/-- Every monotone map from a linear order into a join-semilattice preserves binary joins. -/
theorem Monotone.map_sup_of_linearOrder {C Q : Type*} [LinearOrder C] [SemilatticeSup Q]
    {f : C → Q} (hf : Monotone f) (a b : C) : f (a ⊔ b) = f a ⊔ f b :=
  hf.map_sup a b

/-- **Berrone's theorem for join-semilattices**: a join-semilattice `P` is a chain if and only if
every monotone self-map `f : P → P` preserves binary joins. -/
theorem stdTotal_iff_forall_monotone_sup_eq {P : Type*} [SemilatticeSup P] :
    Std.Total (· ≤ · : P → P → Prop) ↔
      ∀ f : P → P, Monotone f → ∀ a b : P, f (a ⊔ b) = f a ⊔ f b := by
  classical
  constructor
  · intro htot f hf a b
    rcases htot.total a b with hab | hba
    · rw [sup_of_le_right hab, sup_of_le_right (hf hab)]
    · rw [sup_of_le_left hba, sup_of_le_left (hf hba)]
  · intro h
    by_contra htot
    have hnot : ¬ ∀ a b : P, a ≤ b ∨ b ≤ a := fun hpair ↦ htot ⟨hpair⟩
    push Not at hnot
    obtain ⟨c, d, hncd, hndc⟩ := hnot
    have hc_lt : c < c ⊔ d := lt_of_le_not_ge le_sup_left fun hle ↦ hndc (le_sup_right.trans hle)
    have hd_lt : d < c ⊔ d := lt_of_le_not_ge le_sup_right fun hle ↦ hncd (le_sup_left.trans hle)
    let g : P → P := fun x ↦ if x < c ⊔ d then c else c ⊔ d
    have hg : Monotone g := by
      intro x y hxy
      by_cases hx : x < c ⊔ d
      · by_cases hy : y < c ⊔ d
        · simp [g, hx, hy]
        · simp [g, hx, hy, le_sup_left]
      · have hy : ¬ y < c ⊔ d := fun hy_lt ↦ hx (lt_of_le_of_lt hxy hy_lt)
        simp [g, hx, hy]
    have hsup := h g hg c d
    have hgc : g c = c := by simp [g, hc_lt]
    have hgd : g d = c := by simp [g, hd_lt]
    have hgcd : g (c ⊔ d) = c ⊔ d := by simp [g]
    rw [hgcd, hgc, hgd, sup_idem] at hsup
    exact hndc (le_sup_right.trans hsup.le)

/-- **Berrone's theorem for bundled join-semilattice endomorphisms**: a join-semilattice `P` is a
chain if and only if every monotone self-map lifts to a `SupHom P P`. -/
theorem stdTotal_iff_forall_monotone_supHom {P : Type*} [SemilatticeSup P] :
    Std.Total (· ≤ · : P → P → Prop) ↔
      ∀ f : P → P, Monotone f → ∃ g : SupHom P P, (g : P → P) = f := by
  rw [stdTotal_iff_forall_monotone_sup_eq]
  refine ⟨fun h f hf ↦ ⟨⟨f, h f hf⟩, rfl⟩, fun h f hf a b ↦ ?_⟩
  obtain ⟨g, rfl⟩ := h f hf
  exact map_sup g a b

/-- Every monotone map from a linear order into a meet-semilattice preserves binary meets. -/
theorem Monotone.map_inf_of_linearOrder {C Q : Type*} [LinearOrder C] [SemilatticeInf Q]
    {f : C → Q} (hf : Monotone f) (a b : C) : f (a ⊓ b) = f a ⊓ f b :=
  hf.map_inf a b

/-- **Berrone's theorem for meet-semilattices**: a meet-semilattice `P` is a chain if and only if
every monotone self-map `f : P → P` preserves binary meets. -/
theorem stdTotal_iff_forall_monotone_inf_eq {P : Type*} [SemilatticeInf P] :
    Std.Total (· ≤ · : P → P → Prop) ↔
      ∀ f : P → P, Monotone f → ∀ a b : P, f (a ⊓ b) = f a ⊓ f b := by
  have htot : Std.Total (· ≤ · : P → P → Prop) ↔ Std.Total (· ≤ · : Pᵒᵈ → Pᵒᵈ → Prop) :=
    ⟨fun h ↦ ⟨fun a b ↦ (h.total (OrderDual.ofDual a) (OrderDual.ofDual b)).symm⟩,
      fun h ↦ ⟨fun a b ↦ (h.total (OrderDual.toDual a) (OrderDual.toDual b)).symm⟩⟩
  rw [htot, stdTotal_iff_forall_monotone_sup_eq]
  constructor
  · intro h f hf a b
    exact h (fun x : Pᵒᵈ ↦ OrderDual.toDual (f (OrderDual.ofDual x))) hf.dual
      (OrderDual.toDual a) (OrderDual.toDual b)
  · intro h f hf a b
    exact h (fun x : P ↦ OrderDual.ofDual (f (OrderDual.toDual x))) hf.dual
      (OrderDual.ofDual a) (OrderDual.ofDual b)

/-- **Berrone's theorem for bundled meet-semilattice endomorphisms**: a meet-semilattice `P` is a
chain if and only if every monotone self-map lifts to an `InfHom P P`. -/
theorem stdTotal_iff_forall_monotone_infHom {P : Type*} [SemilatticeInf P] :
    Std.Total (· ≤ · : P → P → Prop) ↔
      ∀ f : P → P, Monotone f → ∃ g : InfHom P P, (g : P → P) = f := by
  rw [stdTotal_iff_forall_monotone_inf_eq]
  refine ⟨fun h f hf ↦ ⟨⟨f, h f hf⟩, rfl⟩, fun h f hf a b ↦ ?_⟩
  obtain ⟨g, rfl⟩ := h f hf
  exact map_inf g a b

/-- **Berrone's theorem for lattices**: a lattice `P` is a chain if and only if every monotone
self-map `f : P → P` preserves both binary joins and binary meets. -/
theorem stdTotal_iff_forall_monotone_lattice_eq {P : Type*} [Lattice P] :
    Std.Total (· ≤ · : P → P → Prop) ↔
      ∀ f : P → P, Monotone f → ∀ a b : P, f (a ⊔ b) = f a ⊔ f b ∧ f (a ⊓ b) = f a ⊓ f b := by
  refine ⟨fun htot f hf a b ↦ ?_, fun h ↦ ?_⟩
  · exact ⟨stdTotal_iff_forall_monotone_sup_eq.mp htot f hf a b,
      stdTotal_iff_forall_monotone_inf_eq.mp htot f hf a b⟩
  · exact stdTotal_iff_forall_monotone_sup_eq.mpr fun f hf a b ↦ (h f hf a b).1

/-- **Berrone's theorem for bundled lattice endomorphisms**: a lattice `P` is a chain if and only
if every monotone self-map lifts to a `LatticeHom P P`. -/
theorem stdTotal_iff_forall_monotone_latticeHom {P : Type*} [Lattice P] :
    Std.Total (· ≤ · : P → P → Prop) ↔
      ∀ f : P → P, Monotone f → ∃ g : LatticeHom P P, (g : P → P) = f := by
  rw [stdTotal_iff_forall_monotone_lattice_eq]
  refine ⟨fun h f hf ↦ ⟨⟨⟨f, fun a b ↦ (h f hf a b).1⟩, fun a b ↦ (h f hf a b).2⟩, rfl⟩,
    fun h f hf a b ↦ ?_⟩
  obtain ⟨g, rfl⟩ := h f hf
  exact ⟨map_sup g a b, map_inf g a b⟩

end Berrone

/-! ### Directly decomposable maps -/

section DirectlyDecomposable

/-- A map `g : A₁ × A₂ → B₁ × B₂` between Cartesian products is *directly decomposable* if it
factors as `Prod.map g₁ g₂` for some `g₁ : A₁ → B₁` and `g₂ : A₂ → B₂`. -/
@[expose]
def IsDirectlyDecomposable {A₁ A₂ B₁ B₂ : Type*} (g : A₁ × A₂ → B₁ × B₂) : Prop :=
  ∃ (g₁ : A₁ → B₁) (g₂ : A₂ → B₂), Prod.map g₁ g₂ = g

/-- Definitional equality for `IsDirectlyDecomposable`. -/
lemma isDirectlyDecomposable_def {A₁ A₂ B₁ B₂ : Type*} (g : A₁ × A₂ → B₁ × B₂) :
    IsDirectlyDecomposable g = (∃ (g₁ : A₁ → B₁) (g₂ : A₂ → B₂), Prod.map g₁ g₂ = g) :=
  rfl

/-- Characterization of `IsDirectlyDecomposable`. -/
lemma isDirectlyDecomposable_iff {A₁ A₂ B₁ B₂ : Type*} {g : A₁ × A₂ → B₁ × B₂} :
    IsDirectlyDecomposable g ↔ ∃ (g₁ : A₁ → B₁) (g₂ : A₂ → B₂), Prod.map g₁ g₂ = g :=
  Iff.rfl

/-- Every product map `Prod.map g₁ g₂` is directly decomposable. -/
theorem isDirectlyDecomposable_prodMap {A₁ A₂ B₁ B₂ : Type*} (g₁ : A₁ → B₁) (g₂ : A₂ → B₂) :
    IsDirectlyDecomposable (Prod.map g₁ g₂) :=
  ⟨g₁, g₂, rfl⟩

/-- On nonempty domains `A₁` and `A₂`, a map `f : A₁ × A₂ → B₁ × B₂` is directly decomposable if
and only if each output coordinate depends only on the corresponding input coordinate. -/
theorem isDirectlyDecomposable_iff_fst_snd_eq {A₁ A₂ B₁ B₂ : Type*}
    [Nonempty A₁] [Nonempty A₂] {f : A₁ × A₂ → B₁ × B₂} :
    IsDirectlyDecomposable f ↔
      ∀ x₁ y₁ x₂ y₂, (f (x₁, x₂)).1 = (f (x₁, y₂)).1 ∧ (f (x₁, x₂)).2 = (f (y₁, x₂)).2 := by
  constructor
  · rintro ⟨g₁, g₂, rfl⟩ x₁ y₁ x₂ y₂
    exact ⟨rfl, rfl⟩
  · intro h
    obtain ⟨a₁⟩ := ‹Nonempty A₁›
    obtain ⟨a₂⟩ := ‹Nonempty A₂›
    refine ⟨fun x₁ ↦ (f (x₁, a₂)).1, fun x₂ ↦ (f (a₁, x₂)).2, ?_⟩
    funext ⟨x₁, x₂⟩
    exact Prod.ext (h x₁ a₁ x₂ a₂).1.symm (h x₁ a₁ x₂ a₂).2.symm

/-- On nonempty preorders `P₁` and `P₂`, if `Prod.map g₁ g₂` is monotone then both factors `g₁`
and `g₂` are monotone. -/
theorem IsDirectlyDecomposable.monotone_factors {P₁ P₂ Q₁ Q₂ : Type*}
    [Preorder P₁] [Preorder P₂] [Preorder Q₁] [Preorder Q₂] [Nonempty P₁] [Nonempty P₂]
    {g₁ : P₁ → Q₁} {g₂ : P₂ → Q₂} (h : Monotone (Prod.map g₁ g₂)) :
    Monotone g₁ ∧ Monotone g₂ := by
  obtain ⟨p₁⟩ := ‹Nonempty P₁›
  obtain ⟨p₂⟩ := ‹Nonempty P₂›
  refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
  · exact (h (show (x, p₂) ≤ (y, p₂) from ⟨hxy, le_rfl⟩)).1
  · exact (h (show (p₁, x) ≤ (p₁, y) from ⟨le_rfl, hxy⟩)).2

/-- On nonempty preorders `P₁` and `P₂`, `Prod.map g₁ g₂` is monotone if and only if both `g₁`
and `g₂` are monotone. -/
theorem IsDirectlyDecomposable.monotone_prodMap_iff {P₁ P₂ Q₁ Q₂ : Type*}
    [Preorder P₁] [Preorder P₂] [Preorder Q₁] [Preorder Q₂] [Nonempty P₁] [Nonempty P₂]
    {g₁ : P₁ → Q₁} {g₂ : P₂ → Q₂} :
    Monotone (Prod.map g₁ g₂) ↔ Monotone g₁ ∧ Monotone g₂ :=
  ⟨IsDirectlyDecomposable.monotone_factors, fun ⟨hg₁, hg₂⟩ ↦ hg₁.prodMap hg₂⟩

/-- Every monotone directly decomposable map from a product of two chains into a product of two
lattices preserves binary joins and binary meets. -/
theorem IsDirectlyDecomposable.lattice_eq_of_monotone {C₁ C₂ L₁ L₂ : Type*}
    [LinearOrder C₁] [LinearOrder C₂] [Lattice L₁] [Lattice L₂]
    {f : C₁ × C₂ → L₁ × L₂} (hf_dec : IsDirectlyDecomposable f) (hf_mono : Monotone f)
    (x y : C₁ × C₂) :
    f (x ⊔ y) = f x ⊔ f y ∧ f (x ⊓ y) = f x ⊓ f y := by
  have : Nonempty C₁ := ⟨x.1⟩
  have : Nonempty C₂ := ⟨x.2⟩
  obtain ⟨g₁, g₂, rfl⟩ := hf_dec
  obtain ⟨hg₁, hg₂⟩ := IsDirectlyDecomposable.monotone_factors hf_mono
  exact ⟨Prod.ext (hg₁.map_sup x.1 y.1) (hg₂.map_sup x.2 y.2),
    Prod.ext (hg₁.map_inf x.1 y.1) (hg₂.map_inf x.2 y.2)⟩

/-- Bundled `LatticeHom` induced by a monotone directly decomposable map from a product of two
chains into a product of two lattices. -/
@[expose]
def IsDirectlyDecomposable.toLatticeHom {C₁ C₂ L₁ L₂ : Type*}
    [LinearOrder C₁] [LinearOrder C₂] [Lattice L₁] [Lattice L₂]
    {f : C₁ × C₂ → L₁ × L₂} (hf_dec : IsDirectlyDecomposable f) (hf_mono : Monotone f) :
    LatticeHom (C₁ × C₂) (L₁ × L₂) where
  toFun := f
  map_sup' x y := (hf_dec.lattice_eq_of_monotone hf_mono x y).1
  map_inf' x y := (hf_dec.lattice_eq_of_monotone hf_mono x y).2

@[simp, norm_cast, grind =]
lemma IsDirectlyDecomposable.coe_toLatticeHom {C₁ C₂ L₁ L₂ : Type*}
    [LinearOrder C₁] [LinearOrder C₂] [Lattice L₁] [Lattice L₂]
    {f : C₁ × C₂ → L₁ × L₂} (hf_dec : IsDirectlyDecomposable f) (hf_mono : Monotone f) :
    (hf_dec.toLatticeHom hf_mono : C₁ × C₂ → L₁ × L₂) = f :=
  rfl

@[grind =]
lemma IsDirectlyDecomposable.toLatticeHom_apply {C₁ C₂ L₁ L₂ : Type*}
    [LinearOrder C₁] [LinearOrder C₂] [Lattice L₁] [Lattice L₂]
    {f : C₁ × C₂ → L₁ × L₂} (hf_dec : IsDirectlyDecomposable f) (hf_mono : Monotone f)
    (x : C₁ × C₂) :
    hf_dec.toLatticeHom hf_mono x = f x :=
  rfl

/-- Every monotone directly decomposable map from a product of two chains into a product of two
lattices lifts to a `LatticeHom`. -/
theorem IsDirectlyDecomposable.exists_latticeHom_of_monotone {C₁ C₂ L₁ L₂ : Type*}
    [LinearOrder C₁] [LinearOrder C₂] [Lattice L₁] [Lattice L₂]
    {f : C₁ × C₂ → L₁ × L₂} (hf_dec : IsDirectlyDecomposable f) (hf_mono : Monotone f) :
    ∃ g : LatticeHom (C₁ × C₂) (L₁ × L₂), (g : C₁ × C₂ → L₁ × L₂) = f :=
  ⟨hf_dec.toLatticeHom hf_mono, rfl⟩

end DirectlyDecomposable

/-! ### Chain cone-preservation criteria and minimal/DCC obstructions -/

section ChainAndMinimalObstructions

private lemma upperBounds_pair_eq_Ici_of_le {α : Type*} [Preorder α] {x y : α} (hxy : x ≤ y) :
    upperBounds ({x, y} : Set α) = Set.Ici y := by
  ext z
  refine ⟨fun hz ↦ hz (Set.mem_insert_of_mem x (Set.mem_singleton y)), fun hz w hw ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl
  · exact hxy.trans hz
  · exact hz

/-- A monotone map between linear orders is upper cone preserving if and only if the principal
upper cone of every value `f x` is contained in `Set.range f`. -/
theorem Monotone.isUpperConePreserving_iff_Ici_subset_range {C D : Type*}
    [LinearOrder C] [LinearOrder D] {f : C → D} (hf : Monotone f) :
    IsUpperConePreserving f ↔ ∀ x : C, Set.Ici (f x) ⊆ Set.range f := by
  constructor
  · intro h x y hy
    rw [← h.image_Ici x] at hy
    exact Set.image_subset_range f (Set.Ici x) hy
  · intro hrange
    have hIci : ∀ a : C, f '' Set.Ici a = Set.Ici (f a) := by
      intro a
      refine Set.Subset.antisymm (monotone_iff_image_Ici_subset.mp hf a) fun y hy ↦ ?_
      rcases eq_or_lt_of_le hy with rfl | hlt
      · exact ⟨a, le_rfl, rfl⟩
      · obtain ⟨c, rfl⟩ := hrange a hy
        refine ⟨c, ?_, rfl⟩
        by_contra hca
        exact hlt.not_ge (hf (lt_of_not_ge hca).le)
    rw [isUpperConePreserving_iff]
    intro x y
    rcases le_total x y with hxy | hyx
    · rw [upperBounds_pair_eq_Ici_of_le hxy, upperBounds_pair_eq_Ici_of_le (hf hxy), hIci y]
    · rw [Set.pair_comm x y, Set.pair_comm (f x) (f y), upperBounds_pair_eq_Ici_of_le hyx,
        upperBounds_pair_eq_Ici_of_le (hf hyx), hIci x]

/-- A monotone map between linear orders is upper cone preserving if and only if its range is an
upper set. -/
theorem Monotone.isUpperConePreserving_iff_isUpperSet_range {C D : Type*}
    [LinearOrder C] [LinearOrder D] {f : C → D} (hf : Monotone f) :
    IsUpperConePreserving f ↔ IsUpperSet (Set.range f) := by
  rw [Monotone.isUpperConePreserving_iff_Ici_subset_range hf]
  constructor
  · rintro h _ z hyz ⟨x, rfl⟩
    exact h x hyz
  · rintro h x y hy
    exact h hy ⟨x, rfl⟩

/-- A strictly monotone map between linear orders is upper cone preserving if and only if its
range is an upper set. -/
theorem StrictMono.isUpperConePreserving_iff_isUpperSet_range {C D : Type*}
    [LinearOrder C] [LinearOrder D] {f : C → D} (hf : StrictMono f) :
    IsUpperConePreserving f ↔ IsUpperSet (Set.range f) :=
  Monotone.isUpperConePreserving_iff_isUpperSet_range hf.monotone

/-- Minimal-upper-bound obstruction: if `a` and `b` are incomparable in a partial order `P` and
`c` is a minimal element of `upperBounds {a, b}`, then there exists a monotone endomap `f : P → P`
failing `f '' upperBounds {a, b} = upperBounds {f a, f b}`, and in particular failing strict upper
cone preservation. -/
theorem exists_monotone_image_upperBounds_ne_of_minimal {P : Type*} [PartialOrder P]
    {a b c : P} (hab : IncompRel (· ≤ ·) a b)
    (hc : Minimal (· ∈ upperBounds ({a, b} : Set P)) c) :
    ∃ f : P → P,
      Monotone f ∧
      f '' upperBounds ({a, b} : Set P) ≠ upperBounds {f a, f b} ∧
      ¬ IsStrictlyUpperConePreserving f := by
  classical
  have hac : a ≤ c := hc.prop (Set.mem_insert a {b})
  have hbc : b ≤ c := hc.prop (Set.mem_insert_of_mem a (Set.mem_singleton b))
  have hac_lt : a < c := lt_of_le_of_ne hac fun heq ↦ hab.not_ge (heq ▸ hbc)
  have hbc_lt : b < c := lt_of_le_of_ne hbc fun heq ↦ hab.not_le (heq ▸ hac)
  let f : P → P := fun x ↦ if x < c then a else c
  have hf_mono : Monotone f := by
    intro x y hxy
    by_cases hx : x < c
    · by_cases hy : y < c
      · simp [f, hx, hy]
      · simp [f, hx, hy, hac]
    · have hy : ¬ y < c := fun hy_lt ↦ hx (lt_of_le_of_lt hxy hy_lt)
      simp [f, hx, hy]
  have hfa : f a = a := by simp [f, hac_lt]
  have hfb : f b = a := by simp [f, hbc_lt]
  have hmem : a ∈ upperBounds {f a, f b} := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hfa.le
    · exact hfb.le
  have hnotMem : a ∉ f '' upperBounds ({a, b} : Set P) := by
    rintro ⟨d, hd_ub, hfd⟩
    by_cases hdc : d < c
    · exact hc.not_lt hd_ub hdc
    · have hfc : f d = c := by simp [f, hdc]
      exact hac_lt.ne (hfd.symm.trans hfc)
  have hne : f '' upperBounds ({a, b} : Set P) ≠ upperBounds {f a, f b} :=
    fun heq ↦ hnotMem (heq ▸ hmem)
  have hnot_strict : ¬ IsStrictlyUpperConePreserving f :=
    fun hstrict ↦ hne (hstrict.image_upperBounds_pair hab.ne)
  exact ⟨f, hf_mono, hne, hnot_strict⟩

/-- Descending-chain-condition obstruction: if a partial order `P` satisfies `WellFoundedLT P` and
is not a chain, then there exists a monotone endomap `f : P → P` that is neither strictly upper
cone preserving nor upper cone preserving. -/
theorem exists_monotone_not_isStrictlyUpperConePreserving_of_wellFoundedLT
    {P : Type*} [PartialOrder P] [WellFoundedLT P]
    (hnot : ¬ Std.Total (· ≤ · : P → P → Prop)) :
    ∃ f : P → P,
      Monotone f ∧ ¬ IsStrictlyUpperConePreserving f ∧ ¬ IsUpperConePreserving f := by
  have hpair_not : ¬ ∀ a b : P, a ≤ b ∨ b ≤ a := fun htot ↦ hnot ⟨htot⟩
  push Not at hpair_not
  obtain ⟨a, b, hnab, hnba⟩ := hpair_not
  have hab : IncompRel (· ≤ ·) a b := ⟨hnab, hnba⟩
  by_cases hne : (upperBounds ({a, b} : Set P)).Nonempty
  · obtain ⟨c, hc⟩ := exists_minimal_of_wellFoundedLT (· ∈ upperBounds ({a, b} : Set P)) hne
    obtain ⟨f, hf_mono, -, hf_strict⟩ := exists_monotone_image_upperBounds_ne_of_minimal hab hc
    exact ⟨f, hf_mono, hf_strict, fun hup ↦ hf_strict hup.isStrictlyUpperConePreserving⟩
  · have hnot_strict : ¬ IsStrictlyUpperConePreserving (Function.const P a) := by
      intro hstrict
      have ha : a ∈ upperBounds {Function.const P a a, Function.const P a b} := by
        intro z hz
        simp only [Function.const_apply, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl <;> exact le_rfl
      rw [← hstrict.image_upperBounds_pair hab.ne] at ha
      obtain ⟨z, hz, -⟩ := ha
      exact hne ⟨z, hz⟩
    exact ⟨Function.const P a, monotone_const, hnot_strict,
      fun hup ↦ hnot_strict hup.isStrictlyUpperConePreserving⟩

end ChainAndMinimalObstructions

/-! ### Ordinal sum of an antichain and a finite chain -/

section OrdinalSumAntichainChain

/-- Every strictly monotone self-map on the ordinal sum `A ⊕ₗ C` of an antichain `A` and a finite
chain `C` fixes every element of `C` pointwise. -/
theorem StrictMono.sumLex_inr_eq_self {A C : Type*} [PartialOrder A]
    (hA : IsAntichain (· ≤ ·) (Set.univ : Set A)) [LinearOrder C] [Finite C]
    {f : A ⊕ₗ C → A ⊕ₗ C} (hf : StrictMono f) (c : C) :
    f (Sum.inrₗ c) = Sum.inrₗ c := by
  have hmem_inr : ∀ d : C, ∃ d' : C, f (Sum.inrₗ d) = Sum.inrₗ d' := by
    intro d
    rcases hfd : ofLex (f (Sum.inrₗ d)) with a₀ | d'
    · exfalso
      have hlt : f (Sum.inlₗ a₀) < f (Sum.inrₗ d) := hf (Sum.Lex.inl_lt_inr a₀ d)
      have hfd' : f (Sum.inrₗ d) = Sum.inlₗ a₀ := by
        rw [← toLex_ofLex (f (Sum.inrₗ d)), hfd]
      rw [hfd'] at hlt
      rcases hfa : ofLex (f (Sum.inlₗ a₀)) with a₁ | c₁
      · have hfa' : f (Sum.inlₗ a₀) = Sum.inlₗ a₁ := by
          rw [← toLex_ofLex (f (Sum.inlₗ a₀)), hfa]
        rw [hfa', Sum.Lex.inl_lt_inl_iff] at hlt
        exact hA (Set.mem_univ a₁) (Set.mem_univ a₀) hlt.ne hlt.le
      · have hfa' : f (Sum.inlₗ a₀) = Sum.inrₗ c₁ := by
          rw [← toLex_ofLex (f (Sum.inlₗ a₀)), hfa]
        rw [hfa'] at hlt
        exact Sum.Lex.not_inr_lt_inl hlt
    · exact ⟨d', by rw [← toLex_ofLex (f (Sum.inrₗ d)), hfd]⟩
  have hle : ∀ d : C, Sum.inrₗ d ≤ f (Sum.inrₗ d) := by
    intro d
    refine (Finite.wellFounded_of_trans_of_irrefl (· < · : C → C → Prop)).induction
      (C := fun d ↦ Sum.inrₗ d ≤ f (Sum.inrₗ d)) d fun x ih ↦ ?_
    obtain ⟨x', hx'⟩ := hmem_inr x
    rw [hx', Sum.Lex.inr_le_inr_iff]
    by_contra hnot
    have hlt : x' < x := lt_of_not_ge hnot
    have hih := ih x' hlt
    have hf_lt : f (Sum.inrₗ x') < f (Sum.inrₗ x) := hf (Sum.Lex.inr_lt_inr_iff.mpr hlt)
    rw [hx'] at hf_lt
    exact (lt_of_le_of_lt hih hf_lt).false
  have hge : ∀ d : C, f (Sum.inrₗ d) ≤ Sum.inrₗ d := by
    intro d
    refine (Finite.wellFounded_of_trans_of_irrefl (· > · : C → C → Prop)).induction
      (C := fun d ↦ f (Sum.inrₗ d) ≤ Sum.inrₗ d) d fun x ih ↦ ?_
    obtain ⟨x', hx'⟩ := hmem_inr x
    rw [hx', Sum.Lex.inr_le_inr_iff]
    by_contra hnot
    have hlt : x < x' := lt_of_not_ge hnot
    have hih := ih x' hlt
    have hf_lt : f (Sum.inrₗ x) < f (Sum.inrₗ x') := hf (Sum.Lex.inr_lt_inr_iff.mpr hlt)
    rw [hx'] at hf_lt
    exact (lt_of_lt_of_le hf_lt hih).false
  exact le_antisymm (hge c) (hle c)

/-- Every strictly monotone self-map on `A ⊕ₗ C` (`A` an antichain, `C` a finite chain) maps
every element of `A` into `A`. -/
theorem StrictMono.sumLex_inl_mem_range_inl {A C : Type*} [PartialOrder A]
    (hA : IsAntichain (· ≤ ·) (Set.univ : Set A)) [LinearOrder C] [Finite C]
    {f : A ⊕ₗ C → A ⊕ₗ C} (hf : StrictMono f) (a : A) :
    ∃ a' : A, f (Sum.inlₗ a) = Sum.inlₗ a' := by
  rcases hfa : ofLex (f (Sum.inlₗ a)) with a' | c'
  · exact ⟨a', by rw [← toLex_ofLex (f (Sum.inlₗ a)), hfa]⟩
  · exfalso
    have hfa' : f (Sum.inlₗ a) = Sum.inrₗ c' := by
      rw [← toLex_ofLex (f (Sum.inlₗ a)), hfa]
    have hlt : f (Sum.inlₗ a) < f (Sum.inrₗ c') := hf (Sum.Lex.inl_lt_inr a c')
    rw [hfa', StrictMono.sumLex_inr_eq_self hA hf c'] at hlt
    exact hlt.false

/-- Every strictly monotone self-map on `A ⊕ₗ C` (`A` an antichain, `C` a finite chain) is
strongly upper cone preserving. -/
theorem StrictMono.isStronglyUpperConePreserving_sumLex {A C : Type*} [PartialOrder A]
    (hA : IsAntichain (· ≤ ·) (Set.univ : Set A)) [LinearOrder C] [Finite C]
    {f : A ⊕ₗ C → A ⊕ₗ C} (hf : StrictMono f) :
    IsStronglyUpperConePreserving f := by
  rw [isStronglyUpperConePreserving_iff]
  intro x y hfxy
  refine Set.Subset.antisymm (Monotone.image_upperBounds_pair_subset hf.monotone x y) fun z hz ↦ ?_
  have hz_fx : f x ≤ z := hz (Set.mem_insert (f x) {f y})
  have hz_fy : f y ≤ z := hz (Set.mem_insert_of_mem (f x) (Set.mem_singleton (f y)))
  have hz_inr : ∃ c : C, z = Sum.inrₗ c := by
    rcases hz_eq : ofLex z with a₃ | c₃
    · exfalso
      have hz' : z = Sum.inlₗ a₃ := by rw [← toLex_ofLex z, hz_eq]
      rw [hz'] at hz_fx hz_fy
      rcases hx_eq : ofLex x with a₁ | c₁
      · have hx' : x = Sum.inlₗ a₁ := by rw [← toLex_ofLex x, hx_eq]
        obtain ⟨a₁', ha₁'⟩ := StrictMono.sumLex_inl_mem_range_inl hA hf a₁
        rw [hx', ha₁', Sum.Lex.inl_le_inl_iff] at hz_fx
        rcases hy_eq : ofLex y with a₂ | c₂
        · have hy' : y = Sum.inlₗ a₂ := by rw [← toLex_ofLex y, hy_eq]
          obtain ⟨a₂', ha₂'⟩ := StrictMono.sumLex_inl_mem_range_inl hA hf a₂
          rw [hy', ha₂', Sum.Lex.inl_le_inl_iff] at hz_fy
          have heq₁ : a₁' = a₃ := hA.eq (Set.mem_univ a₁') (Set.mem_univ a₃) hz_fx
          have heq₂ : a₂' = a₃ := hA.eq (Set.mem_univ a₂') (Set.mem_univ a₃) hz_fy
          apply hfxy
          rw [hx', hy', ha₁', ha₂', heq₁, heq₂]
        · have hy' : y = Sum.inrₗ c₂ := by rw [← toLex_ofLex y, hy_eq]
          rw [hy', StrictMono.sumLex_inr_eq_self hA hf c₂] at hz_fy
          exact Sum.Lex.not_inr_le_inl hz_fy
      · have hx' : x = Sum.inrₗ c₁ := by rw [← toLex_ofLex x, hx_eq]
        rw [hx', StrictMono.sumLex_inr_eq_self hA hf c₁] at hz_fx
        exact Sum.Lex.not_inr_le_inl hz_fx
    · exact ⟨c₃, by rw [← toLex_ofLex z, hz_eq]⟩
  obtain ⟨c, rfl⟩ := hz_inr
  refine ⟨Sum.inrₗ c, fun w hw ↦ ?_, StrictMono.sumLex_inr_eq_self hA hf c⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl
  · rcases hw_eq : ofLex w with a₁ | c₁
    · have hw' : w = Sum.inlₗ a₁ := by rw [← toLex_ofLex w, hw_eq]
      rw [hw']
      exact Sum.Lex.inl_le_inr a₁ c
    · have hw' : w = Sum.inrₗ c₁ := by rw [← toLex_ofLex w, hw_eq]
      rw [hw', StrictMono.sumLex_inr_eq_self hA hf c₁] at hz_fx
      rw [hw']
      exact hz_fx
  · rcases hw_eq : ofLex w with a₂ | c₂
    · have hw' : w = Sum.inlₗ a₂ := by rw [← toLex_ofLex w, hw_eq]
      rw [hw']
      exact Sum.Lex.inl_le_inr a₂ c
    · have hw' : w = Sum.inrₗ c₂ := by rw [← toLex_ofLex w, hw_eq]
      rw [hw', StrictMono.sumLex_inr_eq_self hA hf c₂] at hz_fy
      rw [hw']
      exact hz_fy

end OrdinalSumAntichainChain

/-! ### Concrete witnesses and sharpness -/

section Witnesses

/-- Concrete Berrone witness on `Bool × Bool`: there exists a monotone endomap that does not
preserve binary joins. -/
theorem exists_monotone_not_sup_eq_bool_prod :
    ∃ f : Bool × Bool → Bool × Bool,
      Monotone f ∧ ¬ ∀ a b : Bool × Bool, f (a ⊔ b) = f a ⊔ f b := by
  classical
  let f : Bool × Bool → Bool × Bool :=
    fun x ↦ if x < (true, true) then (true, false) else (true, true)
  refine ⟨f, ?_, ?_⟩
  · intro x y hxy
    dsimp only [f]
    split_ifs with hx hy hy
    · exact le_rfl
    · exact ⟨le_rfl, bot_le⟩
    · exact (hx (lt_of_le_of_lt hxy hy)).elim
    · exact le_rfl
  · intro h
    have hsup := h (true, false) (false, true)
    have h1 : ((true, false) : Bool × Bool) < (true, true) :=
      Prod.lt_iff.mpr (Or.inr ⟨le_rfl, Bool.false_lt_true⟩)
    have h2 : ((false, true) : Bool × Bool) < (true, true) :=
      Prod.lt_iff.mpr (Or.inl ⟨Bool.false_lt_true, le_rfl⟩)
    have hjoin : ((true, false) : Bool × Bool) ⊔ (false, true) = (true, true) := rfl
    have h1f : f (true, false) = (true, false) := by simp [f, h1]
    have h2f : f (false, true) = (true, false) := by simp [f, h2]
    have h3f : f (true, true) = (true, true) := by simp [f]
    rw [hjoin, h3f, h1f, h2f] at hsup
    simp at hsup

private lemma strictMono_sumLex_of_antichain {A C : Type*} [PartialOrder A]
    (hA : IsAntichain (· ≤ ·) (Set.univ : Set A)) [Preorder C]
    {f : A ⊕ₗ C → A ⊕ₗ C}
    (hf_inl : ∀ a : A, ∃ a' : A, f (Sum.inlₗ a) = Sum.inlₗ a')
    (hf_inr : ∀ c : C, f (Sum.inrₗ c) = Sum.inrₗ c) :
    StrictMono f := by
  intro x y hxy
  rcases hx : ofLex x with a₁ | c₁ <;> rcases hy : ofLex y with a₂ | c₂ <;>
    have hx' : x = toLex _ := (toLex_ofLex x).symm.trans (congrArg toLex hx) <;>
    have hy' : y = toLex _ := (toLex_ofLex y).symm.trans (congrArg toLex hy) <;>
    rw [hx', hy'] at hxy ⊢
  · exfalso
    exact hA (Set.mem_univ a₁) (Set.mem_univ a₂) (Sum.Lex.inl_lt_inl_iff.mp hxy).ne
      (Sum.Lex.inl_lt_inl_iff.mp hxy).le
  · obtain ⟨a₁', ha₁'⟩ := hf_inl a₁
    rw [ha₁', hf_inr c₂]
    exact Sum.Lex.inl_lt_inr a₁' c₂
  · exfalso
    exact Sum.Lex.not_inr_lt_inl hxy
  · rw [hf_inr c₁, hf_inr c₂]
    exact hxy

/-- Swap map `0 ↔ 1` on the antichain summand of `Order.DiscreteAntichain (Fin 2) ⊕ₗ Fin 2`,
fixing the right chain `Fin 2` pointwise. -/
@[expose]
def swapFinTwoSumLex (x : _root_.Order.DiscreteAntichain (Fin 2) ⊕ₗ Fin 2) :
    _root_.Order.DiscreteAntichain (Fin 2) ⊕ₗ Fin 2 :=
  match ofLex x with
  | Sum.inl a => Sum.inlₗ (_root_.Order.DiscreteAntichain.ofVal (1 - a.val))
  | Sum.inr c => Sum.inrₗ c

/-- Definitional equality for `swapFinTwoSumLex`. -/
lemma swapFinTwoSumLex_def (x : _root_.Order.DiscreteAntichain (Fin 2) ⊕ₗ Fin 2) :
    swapFinTwoSumLex x =
      match ofLex x with
      | Sum.inl a => Sum.inlₗ (_root_.Order.DiscreteAntichain.ofVal (1 - a.val))
      | Sum.inr c => Sum.inrₗ c :=
  rfl

@[simp, grind =]
lemma swapFinTwoSumLex_inl (a : _root_.Order.DiscreteAntichain (Fin 2)) :
    swapFinTwoSumLex (Sum.inlₗ a) = Sum.inlₗ (_root_.Order.DiscreteAntichain.ofVal (1 - a.val)) :=
  rfl

@[simp, grind =]
lemma swapFinTwoSumLex_inr (c : Fin 2) :
    swapFinTwoSumLex (Sum.inrₗ c) = Sum.inrₗ c :=
  rfl

/-- `swapFinTwoSumLex` is strictly monotone on `Order.DiscreteAntichain (Fin 2) ⊕ₗ Fin 2`. -/
theorem strictMono_swapFinTwoSumLex : StrictMono swapFinTwoSumLex :=
  strictMono_sumLex_of_antichain (_root_.Order.DiscreteAntichain.isAntichain_subset Set.univ)
    (fun a ↦ ⟨_, swapFinTwoSumLex_inl a⟩) swapFinTwoSumLex_inr

/-- `swapFinTwoSumLex` is not the identity map. -/
theorem swapFinTwoSumLex_ne_id : swapFinTwoSumLex ≠ id := by
  intro h
  have h0 := congrArg (fun f ↦ f (Sum.inlₗ (_root_.Order.DiscreteAntichain.ofVal 0))) h
  simp only [swapFinTwoSumLex_inl, id_eq] at h0
  have hval := congrArg (fun x : _root_.Order.DiscreteAntichain (Fin 2) ⊕ₗ Fin 2 ↦
    match ofLex x with | Sum.inl a => a.val | Sum.inr _ => 0) h0
  simp at hval

/-- `swapFinTwoSumLex` is strongly upper cone preserving. -/
theorem isStronglyUpperConePreserving_swap_finTwo_sumLex :
    IsStronglyUpperConePreserving swapFinTwoSumLex :=
  StrictMono.isStronglyUpperConePreserving_sumLex
    (_root_.Order.DiscreteAntichain.isAntichain_subset Set.univ)
    strictMono_swapFinTwoSumLex

/-- Non-vacuity witness on `Order.DiscreteAntichain (Fin 2) ⊕ₗ Fin 2`: there exists a strictly
monotone non-identity self-map that is strongly upper cone preserving. -/
theorem exists_strictMono_ne_id_isStronglyUpperConePreserving_finTwo_sumLex :
    ∃ f : _root_.Order.DiscreteAntichain (Fin 2) ⊕ₗ Fin 2 →
        _root_.Order.DiscreteAntichain (Fin 2) ⊕ₗ Fin 2,
      StrictMono f ∧ f ≠ id ∧ IsStronglyUpperConePreserving f :=
  ⟨swapFinTwoSumLex, strictMono_swapFinTwoSumLex, swapFinTwoSumLex_ne_id,
    isStronglyUpperConePreserving_swap_finTwo_sumLex⟩

/-- Non-injective collapse map on `Order.DiscreteAntichain (Fin 2) ⊕ₗ Fin 1` sending both elements
of the antichain to `0` and fixing the top singleton. -/
@[expose]
def collapseFinTwoSumLex (x : _root_.Order.DiscreteAntichain (Fin 2) ⊕ₗ Fin 1) :
    _root_.Order.DiscreteAntichain (Fin 2) ⊕ₗ Fin 1 :=
  match ofLex x with
  | Sum.inl _ => Sum.inlₗ (_root_.Order.DiscreteAntichain.ofVal 0)
  | Sum.inr c => Sum.inrₗ c

/-- Definitional equality for `collapseFinTwoSumLex`. -/
lemma collapseFinTwoSumLex_def (x : _root_.Order.DiscreteAntichain (Fin 2) ⊕ₗ Fin 1) :
    collapseFinTwoSumLex x =
      match ofLex x with
      | Sum.inl _ => Sum.inlₗ (_root_.Order.DiscreteAntichain.ofVal 0)
      | Sum.inr c => Sum.inrₗ c :=
  rfl

@[simp, grind =]
lemma collapseFinTwoSumLex_inl (a : _root_.Order.DiscreteAntichain (Fin 2)) :
    collapseFinTwoSumLex (Sum.inlₗ a) = Sum.inlₗ (_root_.Order.DiscreteAntichain.ofVal 0) :=
  rfl

@[simp, grind =]
lemma collapseFinTwoSumLex_inr (c : Fin 1) :
    collapseFinTwoSumLex (Sum.inrₗ c) = Sum.inrₗ c :=
  rfl

/-- `collapseFinTwoSumLex` is strictly monotone on `Order.DiscreteAntichain (Fin 2) ⊕ₗ Fin 1`. -/
theorem strictMono_collapseFinTwoSumLex : StrictMono collapseFinTwoSumLex :=
  strictMono_sumLex_of_antichain (_root_.Order.DiscreteAntichain.isAntichain_subset Set.univ)
    (fun a ↦ ⟨_, collapseFinTwoSumLex_inl a⟩) collapseFinTwoSumLex_inr

/-- `collapseFinTwoSumLex` is strongly upper cone preserving. -/
theorem isStronglyUpperConePreserving_collapseFinTwoSumLex :
    IsStronglyUpperConePreserving collapseFinTwoSumLex :=
  StrictMono.isStronglyUpperConePreserving_sumLex
    (_root_.Order.DiscreteAntichain.isAntichain_subset Set.univ)
    strictMono_collapseFinTwoSumLex

/-- Sharpness witness for `StrictMono.isStronglyUpperConePreserving_sumLex`:
`collapseFinTwoSumLex` is strictly monotone and strongly upper cone preserving, yet fails strict
upper cone preservation. -/
theorem not_isStrictlyUpperConePreserving_collapseFinTwoSumLex :
    ¬ IsStrictlyUpperConePreserving collapseFinTwoSumLex := by
  intro hstrict
  have hne : (Sum.inlₗ (_root_.Order.DiscreteAntichain.ofVal 0) :
      _root_.Order.DiscreteAntichain (Fin 2) ⊕ₗ Fin 1) ≠
      Sum.inlₗ (_root_.Order.DiscreteAntichain.ofVal 1) := by
    intro h
    have hval := congrArg (fun x : _root_.Order.DiscreteAntichain (Fin 2) ⊕ₗ Fin 1 ↦
      match ofLex x with | Sum.inl a => a.val | Sum.inr _ => 0) h
    simp at hval
  have hmem : (Sum.inlₗ (_root_.Order.DiscreteAntichain.ofVal 0) :
      _root_.Order.DiscreteAntichain (Fin 2) ⊕ₗ Fin 1) ∈
      upperBounds
        {collapseFinTwoSumLex (Sum.inlₗ (_root_.Order.DiscreteAntichain.ofVal 0)),
          collapseFinTwoSumLex (Sum.inlₗ (_root_.Order.DiscreteAntichain.ofVal 1))} := by
    intro w hw
    simp only [collapseFinTwoSumLex_inl, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;> exact le_rfl
  rw [← hstrict.image_upperBounds_pair hne] at hmem
  obtain ⟨z, hz, hz_eq⟩ := hmem
  rcases hz_cas : ofLex z with a | c
  · have hz0 := hz (Set.mem_insert _ _)
    have hz1 := hz (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hz' : z = Sum.inlₗ a := (toLex_ofLex z).symm.trans (congrArg toLex hz_cas)
    rw [hz', Sum.Lex.inl_le_inl_iff, _root_.Order.DiscreteAntichain.le_iff_eq] at hz0 hz1
    have h01 := congrArg _root_.Order.DiscreteAntichain.val (hz0.trans hz1.symm)
    simp at h01
  · have hz' : z = Sum.inrₗ c := (toLex_ofLex z).symm.trans (congrArg toLex hz_cas)
    rw [hz', collapseFinTwoSumLex_inr] at hz_eq
    nomatch toLex.injective hz_eq

/-- Sharpness witness for finiteness of the chain summand: on `Order.DiscreteAntichain Empty ⊕ₗ ℕ`,
doubling `ℕ` is strictly monotone yet fails strong upper cone preservation. -/
theorem exists_strictMono_not_isStronglyUpperConePreserving_empty_sumLex_nat :
    ∃ f : _root_.Order.DiscreteAntichain Empty ⊕ₗ ℕ →
        _root_.Order.DiscreteAntichain Empty ⊕ₗ ℕ,
      StrictMono f ∧ ¬ IsStronglyUpperConePreserving f := by
  let f : _root_.Order.DiscreteAntichain Empty ⊕ₗ ℕ →
      _root_.Order.DiscreteAntichain Empty ⊕ₗ ℕ := fun x ↦
    match ofLex x with
    | Sum.inl a => Sum.inlₗ a
    | Sum.inr n => Sum.inrₗ (2 * n)
  refine ⟨f, ?_, ?_⟩
  · intro x y hxy
    rcases hx : ofLex x with a₁ | n₁ <;> rcases hy : ofLex y with a₂ | n₂
    · exact isEmptyElim a₁.val
    · exact isEmptyElim a₁.val
    · exact isEmptyElim a₂.val
    · have hx' : x = Sum.inrₗ n₁ := (toLex_ofLex x).symm.trans (congrArg toLex hx)
      have hy' : y = Sum.inrₗ n₂ := (toLex_ofLex y).symm.trans (congrArg toLex hy)
      rw [hx', hy', Sum.Lex.inr_lt_inr_iff] at hxy
      rw [hx', hy']
      dsimp only [f, ofLex_toLex]
      rw [Sum.Lex.inr_lt_inr_iff]
      omega
  · intro hstrong
    have hne : f (Sum.inrₗ 0) ≠ f (Sum.inrₗ 1) := by
      intro h
      have h01 : 2 * 0 = 2 * 1 := Sum.inr.inj (toLex.injective h)
      omega
    have hmem : (Sum.inrₗ 3 : _root_.Order.DiscreteAntichain Empty ⊕ₗ ℕ) ∈
        upperBounds {f (Sum.inrₗ 0), f (Sum.inrₗ 1)} := by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact Sum.Lex.inr_le_inr_iff.mpr (by decide : 2 * 0 ≤ 3)
      · exact Sum.Lex.inr_le_inr_iff.mpr (by decide : 2 * 1 ≤ 3)
    rw [← hstrong.image_upperBounds_pair hne] at hmem
    obtain ⟨z, -, hz_eq⟩ := hmem
    rcases hz : ofLex z with a | k
    · exact isEmptyElim a.val
    · have hz' : z = Sum.inrₗ k := (toLex_ofLex z).symm.trans (congrArg toLex hz)
      rw [hz'] at hz_eq
      have hk : 2 * k = 3 := Sum.inr.inj (toLex.injective hz_eq)
      omega

end Witnesses

end PaperLib.Order
