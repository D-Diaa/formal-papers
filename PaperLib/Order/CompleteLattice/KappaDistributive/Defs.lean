module

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# $\kappa$-Distributive Complete Lattices and Wide Coframes

This module defines $\kappa$-small covers `PaperLib.Order.kappaCover`, the $\kappa$-way-below
approximation set `PaperLib.Order.kappaWayBelow`, crosscut systems `PaperLib.Order.crosscutSystem`,
$\kappa$-distributive complete lattices `PaperLib.Order.IsKappaDistributive`, and wide coframes
`PaperLib.Order.IsWideCoframe` (corresponding to $\kappa = \aleph_0$), following Ern\'e's
cardinal-indexed distributivity hierarchy for $\kappa \in [2, \infty]$.

## Main definitions

- `PaperLib.Order.kappaCover`: the family of subsets `A : Set L` of cardinality strictly smaller
  than `κ`.
- `PaperLib.Order.kappaWayBelow`: the intersection of lower closures of `κ`-small covers joining
  above `b`.
- `PaperLib.Order.crosscutSystem`: the system of subsets `Z ⊆ ⋃₀ 𝒜` meeting every `A ∈ 𝒜`.
- `PaperLib.Order.IsKappaDistributive`: predicate class requiring `sSup (kappaWayBelow κ b) = b`
  for every `b : L`.
- `PaperLib.Order.IsWideCoframe`: predicate class for `ℵ₀`-distributive complete lattices.

## Main results

- `PaperLib.Order.kappaCover_def`, `PaperLib.Order.mem_kappaCover_iff`,
  `PaperLib.Order.kappaCover_top`, `PaperLib.Order.kappaCover_aleph0`,
  `PaperLib.Order.mem_kappaCover_aleph0_iff`, `PaperLib.Order.kappaCover_mono`,
  `PaperLib.Order.empty_mem_kappaCover`, `PaperLib.Order.singleton_mem_kappaCover`,
  `PaperLib.Order.pair_mem_kappaCover`: basic API for `κ`-small covers.
- `PaperLib.Order.kappaWayBelow_def`, `PaperLib.Order.mem_kappaWayBelow_iff`,
  `PaperLib.Order.kappaWayBelow_bot`, `PaperLib.Order.kappaWayBelow_le`,
  `PaperLib.Order.sSup_kappaWayBelow_le`, `PaperLib.Order.kappaWayBelow_three_iff`,
  `PaperLib.Order.kappaWayBelow_antitone`, `PaperLib.Order.kappaWayBelow_mono`: elementary
  calculus of `κ`-way-below approximation.
- `PaperLib.Order.crosscutSystem_def`, `PaperLib.Order.mem_crosscutSystem_iff`: characterization
  of crosscut systems.
- `PaperLib.Order.isKappaDistributive_iff`, `PaperLib.Order.isWideCoframe_iff`,
  `PaperLib.Order.isWideCoframe_iff_isKappaDistributive_aleph0`,
  `PaperLib.Order.isKappaDistributive_two`, `PaperLib.Order.IsKappaDistributive.of_le`,
  `PaperLib.Order.IsKappaDistributive.to_isWideCoframe`: unconditional `2`-distributivity,
  monotonicity in decreasing `κ ≥ 2`, and passage from `⊤`-distributivity to wide coframes.

## References

- M. Erné, *Infinite distributive laws versus local connectedness and compactness properties*,
  Topology and its Applications (2009), `doi:10.1016/j.topol.2009.03.029`.
- G. N. Raney, *Completely Distributive Complete Lattices*, Proc. Amer. Math. Soc. **3** (1952),
  677–680, `doi:10.1090/s0002-9939-1952-0052392-3`.
- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. Mislove, and D. S. Scott, *A Compendium
  of Continuous Lattices*, Springer-Verlag, Berlin–New York, 1980,
  `doi:10.1007/978-3-642-67678-9`, ISBN `3-540-10111-X`.
-/

public section

universe u

open Set
open scoped Cardinal

namespace PaperLib.Order

/-! ### $\kappa$-Small Covers -/

section KappaCover

/-- The collection of subsets `A : Set L` whose cardinality is strictly smaller than
`κ : WithTop Cardinal.{u}`. -/
def kappaCover (L : Type u) (κ : WithTop Cardinal.{u}) : Set (Set L) :=
  {A : Set L | (#A : WithTop Cardinal.{u}) < κ}

/-- Unfolding equation for `PaperLib.Order.kappaCover`. -/
theorem kappaCover_def (L : Type u) (κ : WithTop Cardinal.{u}) :
    kappaCover L κ = {A : Set L | (#A : WithTop Cardinal.{u}) < κ} := by
  rfl

/-- Characterization of membership in `PaperLib.Order.kappaCover L κ`. -/
@[simp, grind =]
theorem mem_kappaCover_iff {L : Type u} {κ : WithTop Cardinal.{u}} {A : Set L} :
    A ∈ kappaCover L κ ↔ (#A : WithTop Cardinal.{u}) < κ :=
  Iff.rfl

/-- Every subset of `L` lies in `PaperLib.Order.kappaCover L ⊤`. -/
@[simp]
theorem kappaCover_top (L : Type u) : kappaCover L ⊤ = Set.univ := by
  ext A
  simp

/-- The `ℵ₀`-small covers of `L` are precisely the finite subsets of `L`. -/
theorem kappaCover_aleph0 (L : Type u) :
    kappaCover L (Cardinal.aleph0 : WithTop Cardinal.{u}) = {A : Set L | A.Finite} := by
  ext A
  simp only [mem_kappaCover_iff, WithTop.coe_lt_coe, Cardinal.lt_aleph0_iff_set_finite,
    Set.mem_ofPred_eq]

/-- Membership in `PaperLib.Order.kappaCover L ℵ₀` is equivalent to finiteness. -/
theorem mem_kappaCover_aleph0_iff {L : Type u} {A : Set L} :
    A ∈ kappaCover L (Cardinal.aleph0 : WithTop Cardinal.{u}) ↔ A.Finite := by
  simp [kappaCover_aleph0]

/-- `PaperLib.Order.kappaCover L` is monotone in `κ`. -/
theorem kappaCover_mono {L : Type u} {κ₁ κ₂ : WithTop Cardinal.{u}} (hκ : κ₁ ≤ κ₂) :
    kappaCover L κ₁ ⊆ kappaCover L κ₂ :=
  fun _ hA ↦ lt_of_lt_of_le hA hκ

/-- The empty set belongs to `PaperLib.Order.kappaCover L κ` whenever `0 < κ`. -/
theorem empty_mem_kappaCover {L : Type u} {κ : WithTop Cardinal.{u}} (hκ : 0 < κ) :
    (∅ : Set L) ∈ kappaCover L κ := by
  simpa using hκ

/-- Every singleton belongs to `PaperLib.Order.kappaCover L κ` whenever `2 ≤ κ`. -/
theorem singleton_mem_kappaCover {L : Type u} {κ : WithTop Cardinal.{u}} (hκ : 2 ≤ κ) (b : L) :
    ({b} : Set L) ∈ kappaCover L κ := by
  have hcard : (#({b} : Set L) : WithTop Cardinal.{u}) = 1 := by
    rw [Cardinal.mk_eq_one]
    rfl
  have h12 : (1 : WithTop Cardinal.{u}) < 2 :=
    WithTop.coe_lt_coe.mpr (by exact_mod_cast Nat.lt_succ_self 1)
  exact lt_of_lt_of_le (hcard ▸ h12) hκ

/-- Every pair `{c, d}` belongs to `PaperLib.Order.kappaCover L κ` whenever `3 ≤ κ`. -/
theorem pair_mem_kappaCover {L : Type u} {κ : WithTop Cardinal.{u}} (hκ : 3 ≤ κ) (c d : L) :
    ({c, d} : Set L) ∈ kappaCover L κ := by
  let f : ULift.{u} Bool → ({c, d} : Set L) :=
    fun b ↦ Bool.rec ⟨d, Set.mem_insert_of_mem c rfl⟩ ⟨c, Set.mem_insert c {d}⟩ b.down
  have hf : Function.Surjective f := by
    rintro ⟨x, rfl | rfl⟩
    · exact ⟨⟨true⟩, rfl⟩
    · exact ⟨⟨false⟩, rfl⟩
  have hle : #({c, d} : Set L) ≤ 2 := by
    simpa [f, Cardinal.mk_bool] using Cardinal.mk_le_of_surjective hf
  have h23 : (2 : Cardinal.{u}) < 3 := by exact_mod_cast Nat.lt_succ_self 2
  have hlt : (#({c, d} : Set L) : WithTop Cardinal.{u}) < 3 :=
    WithTop.coe_lt_coe.mpr (lt_of_le_of_lt hle h23)
  exact lt_of_lt_of_le hlt hκ

private lemma subsingleton_of_mem_kappaCover_two {L : Type u} {A : Set L}
    (hA : A ∈ kappaCover L 2) : A.Subsingleton := by
  intro c hc d hd
  by_contra hcd
  let f : ULift.{u} Bool → A := fun b ↦ Bool.rec ⟨d, hd⟩ ⟨c, hc⟩ b.down
  have hf : Function.Injective f := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ h
    · rfl
    · exact False.elim (hcd (Subtype.ext_iff.mp h).symm)
    · exact False.elim (hcd (Subtype.ext_iff.mp h))
    · rfl
  have hle : (2 : Cardinal.{u}) ≤ #A := by
    simpa [f, Cardinal.mk_bool] using Cardinal.mk_le_of_injective hf
  exact not_le_of_gt (WithTop.coe_lt_coe.mp hA) hle

end KappaCover

/-! ### $\kappa$-Way-Below Approximation and Crosscut Systems -/

section KappaWayBelow

/-- The `κ`-way-below set of `b` in a complete lattice `L`: all elements lying below at least one
member of every `κ`-small subset `A` whose join dominates `b`. -/
def kappaWayBelow {L : Type u} [CompleteLattice L] (κ : WithTop Cardinal.{u}) (b : L) : Set L :=
  ⋂ A ∈ {A : Set L | A ∈ kappaCover L κ ∧ b ≤ sSup A}, (lowerClosure A : Set L)

/-- Unfolding equation for `PaperLib.Order.kappaWayBelow`. -/
theorem kappaWayBelow_def {L : Type u} [CompleteLattice L]
    (κ : WithTop Cardinal.{u}) (b : L) :
    kappaWayBelow κ b =
      ⋂ A ∈ {A : Set L | A ∈ kappaCover L κ ∧ b ≤ sSup A}, (lowerClosure A : Set L) := by
  rfl

/-- Characterization of membership in `PaperLib.Order.kappaWayBelow κ b`. -/
@[grind =]
theorem mem_kappaWayBelow_iff {L : Type u} [CompleteLattice L]
    {κ : WithTop Cardinal.{u}} {a b : L} :
    a ∈ kappaWayBelow κ b ↔ ∀ A ∈ kappaCover L κ, b ≤ sSup A → ∃ c ∈ A, a ≤ c := by
  simp only [kappaWayBelow, Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe,
    mem_lowerClosure, and_imp]

/-- For `0 < κ`, the `κ`-way-below set of `⊥` is empty (taking the empty cover `∅`). -/
theorem kappaWayBelow_bot {L : Type u} [CompleteLattice L]
    {κ : WithTop Cardinal.{u}} (hκ : 0 < κ) :
    kappaWayBelow κ (⊥ : L) = ∅ := by
  ext a
  simp only [mem_kappaWayBelow_iff, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨∅, empty_mem_kappaCover hκ, by simp, fun ⟨c, hc, _⟩ ↦ hc⟩

/-- For `2 ≤ κ`, every element of `PaperLib.Order.kappaWayBelow κ b` is bounded above by `b`. -/
theorem kappaWayBelow_le {L : Type u} [CompleteLattice L]
    {κ : WithTop Cardinal.{u}} (hκ : 2 ≤ κ) {a b : L} (ha : a ∈ kappaWayBelow κ b) :
    a ≤ b := by
  obtain ⟨c, hc, hac⟩ :=
    mem_kappaWayBelow_iff.mp ha {b} (singleton_mem_kappaCover hκ b) (by simp)
  simpa [Set.mem_singleton_iff.mp hc] using hac

/-- For `2 ≤ κ`, the supremum of `PaperLib.Order.kappaWayBelow κ b` is at most `b`. -/
theorem sSup_kappaWayBelow_le {L : Type u} [CompleteLattice L]
    {κ : WithTop Cardinal.{u}} (hκ : 2 ≤ κ) (b : L) :
    sSup (kappaWayBelow κ b) ≤ b :=
  sSup_le fun _ ha ↦ kappaWayBelow_le hκ ha

/-- Characterization of membership in `PaperLib.Order.kappaWayBelow 3 b` for `b ≠ ⊥`. -/
theorem kappaWayBelow_three_iff {L : Type u} [CompleteLattice L] {a b : L} (hb : b ≠ ⊥) :
    a ∈ kappaWayBelow (3 : WithTop Cardinal.{u}) b ↔
      ∀ c d : L, b ≤ c ⊔ d → a ≤ c ∨ a ≤ d := by
  refine ⟨fun ha c d hbcd ↦ ?_, fun h ↦ mem_kappaWayBelow_iff.mpr fun A hA hbA ↦ ?_⟩
  · have hpair : ({c, d} : Set L) ∈ kappaCover L 3 := pair_mem_kappaCover le_rfl c d
    have hsup : b ≤ sSup ({c, d} : Set L) := by
      refine hbcd.trans (sup_le (le_sSup ?_) (le_sSup ?_)) <;> simp
    obtain ⟨x, hx, hax⟩ := mem_kappaWayBelow_iff.mp ha {c, d} hpair hsup
    rcases hx with rfl | rfl
    · exact Or.inl hax
    · exact Or.inr hax
  · have hne : A.Nonempty := by
      by_contra hbot
      rw [Set.not_nonempty_iff_eq_empty] at hbot
      subst hbot
      simp only [sSup_empty, le_bot_iff] at hbA
      exact hb hbA
    obtain ⟨c, hc⟩ := hne
    by_cases hsub : (A \ {c}).Nonempty
    · obtain ⟨d, hdA, hdc⟩ := hsub
      have hsub_pair : ∀ x ∈ A, x = c ∨ x = d := by
        intro x hxA
        by_contra hxd
        push Not at hxd
        let f : ULift.{u} (Fin 3) → A := fun i ↦
          if i.down.val = 0 then ⟨c, hc⟩ else if i.down.val = 1 then ⟨d, hdA⟩ else ⟨x, hxA⟩
        have hf : Function.Injective f := by
          rintro ⟨⟨_ | _ | _ | k, hi⟩⟩ ⟨⟨_ | _ | _ | l, hj⟩⟩ hij
          · rfl
          · exact False.elim (hdc (Subtype.ext_iff.mp hij).symm)
          · exact False.elim (hxd.1 (Subtype.ext_iff.mp hij).symm)
          · omega
          · exact False.elim (hdc (Subtype.ext_iff.mp hij))
          · rfl
          · exact False.elim (hxd.2 (Subtype.ext_iff.mp hij).symm)
          · omega
          · exact False.elim (hxd.1 (Subtype.ext_iff.mp hij))
          · exact False.elim (hxd.2 (Subtype.ext_iff.mp hij))
          · rfl
          · omega
          · omega
          · omega
          · omega
          · omega
        have h3 : (3 : Cardinal.{u}) ≤ #A := by
          simpa [f] using Cardinal.mk_le_of_injective hf
        exact not_le_of_gt (WithTop.coe_lt_coe.mp hA) h3
      have hbcd : b ≤ c ⊔ d := hbA.trans <| sSup_le fun x hx ↦ by
        rcases hsub_pair x hx with rfl | rfl
        · exact le_sup_left
        · exact le_sup_right
      rcases h c d hbcd with hac | had
      · exact ⟨c, hc, hac⟩
      · exact ⟨d, hdA, had⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hsub
      have hbc : b ≤ c ⊔ c := hbA.trans <| sSup_le fun x hx ↦ by
        have hxc : x = c := by
          by_contra hne_c
          have hmem : x ∈ A \ {c} := ⟨hx, hne_c⟩
          rw [hsub] at hmem
          exact hmem
        simp [hxc]
      rcases h c c hbc with hac | hac <;> exact ⟨c, hc, hac⟩

/-- `PaperLib.Order.kappaWayBelow` is antitone in the cardinal parameter `κ`. -/
theorem kappaWayBelow_antitone {L : Type u} [CompleteLattice L] (b : L) :
    Antitone (fun κ : WithTop Cardinal.{u} ↦ kappaWayBelow κ b) := by
  intro κ₁ κ₂ hκ a ha
  exact mem_kappaWayBelow_iff.mpr fun A hA hbA ↦
    mem_kappaWayBelow_iff.mp ha A (kappaCover_mono hκ hA) hbA

/-- `PaperLib.Order.kappaWayBelow` is monotone in its element argument `b`. -/
theorem kappaWayBelow_mono {L : Type u} [CompleteLattice L] (κ : WithTop Cardinal.{u}) :
    Monotone (kappaWayBelow (L := L) κ) := by
  intro b₁ b₂ hb a ha
  exact mem_kappaWayBelow_iff.mpr fun A hA hbA ↦
    mem_kappaWayBelow_iff.mp ha A hA (hb.trans hbA)

/-- The crosscut system `𝒜^#` of a family `𝒜 : Set (Set L)`: subsets of `⋃₀ 𝒜` that meet every
member `A ∈ 𝒜`. -/
def crosscutSystem {L : Type*} (𝒜 : Set (Set L)) : Set (Set L) :=
  {Z : Set L | Z ⊆ ⋃₀ 𝒜 ∧ ∀ A ∈ 𝒜, (Z ∩ A).Nonempty}

/-- Unfolding equation for `PaperLib.Order.crosscutSystem`. -/
theorem crosscutSystem_def {L : Type*} (𝒜 : Set (Set L)) :
    crosscutSystem 𝒜 = {Z : Set L | Z ⊆ ⋃₀ 𝒜 ∧ ∀ A ∈ 𝒜, (Z ∩ A).Nonempty} := by
  rfl

/-- Characterization of membership in `PaperLib.Order.crosscutSystem 𝒜`. -/
@[grind =]
theorem mem_crosscutSystem_iff {L : Type*} {𝒜 : Set (Set L)} {Z : Set L} :
    Z ∈ crosscutSystem 𝒜 ↔ Z ⊆ ⋃₀ 𝒜 ∧ ∀ A ∈ 𝒜, (Z ∩ A).Nonempty :=
  Iff.rfl

end KappaWayBelow

/-! ### $\kappa$-Distributive Complete Lattices and Wide Coframes -/

section Classes

/-- A complete lattice `L` is *`κ`-distributive* if every element `b : L` equals the supremum of
its `κ`-way-below approximations `PaperLib.Order.kappaWayBelow κ b`. -/
class IsKappaDistributive (L : Type u) [CompleteLattice L] (κ : WithTop Cardinal.{u}) : Prop where
  /-- Every element equals the supremum of its `κ`-way-below approximations. -/
  sSup_kappaWayBelow_eq : ∀ b : L, sSup (kappaWayBelow κ b) = b

attribute [simp] IsKappaDistributive.sSup_kappaWayBelow_eq

/-- Characterization of `PaperLib.Order.IsKappaDistributive L κ`. -/
@[grind =]
theorem isKappaDistributive_iff {L : Type u} [CompleteLattice L] {κ : WithTop Cardinal.{u}} :
    IsKappaDistributive L κ ↔ ∀ b : L, sSup (kappaWayBelow κ b) = b :=
  ⟨fun h ↦ h.sSup_kappaWayBelow_eq, fun h ↦ ⟨h⟩⟩

/-- A complete lattice `L` is a *wide coframe* if it is `ℵ₀`-distributive. -/
class IsWideCoframe (L : Type u) [CompleteLattice L] : Prop where
  /-- Wide coframes are `ℵ₀`-distributive. -/
  isKappaDistributive_aleph0 : IsKappaDistributive L (Cardinal.aleph0 : WithTop Cardinal.{u})

attribute [instance 100] IsWideCoframe.isKappaDistributive_aleph0

/-- Unfolding characterization of `PaperLib.Order.IsWideCoframe L`. -/
@[grind =]
theorem isWideCoframe_iff {L : Type u} [CompleteLattice L] :
    IsWideCoframe L ↔
      ∀ b : L, sSup (kappaWayBelow (Cardinal.aleph0 : WithTop Cardinal.{u}) b) = b :=
  ⟨fun h ↦ h.isKappaDistributive_aleph0.sSup_kappaWayBelow_eq, fun h ↦ ⟨⟨h⟩⟩⟩

/-- A complete lattice is a wide coframe if and only if it is `ℵ₀`-distributive. -/
theorem isWideCoframe_iff_isKappaDistributive_aleph0 {L : Type u} [CompleteLattice L] :
    IsWideCoframe L ↔ IsKappaDistributive L (Cardinal.aleph0 : WithTop Cardinal.{u}) :=
  ⟨fun h ↦ h.isKappaDistributive_aleph0, fun h ↦ ⟨h⟩⟩

/-- Every complete lattice is `2`-distributive. -/
theorem isKappaDistributive_two {L : Type u} [CompleteLattice L] : IsKappaDistributive L 2 := by
  refine ⟨fun b ↦ le_antisymm (sSup_kappaWayBelow_le le_rfl b) ?_⟩
  by_cases hb : b = ⊥
  · subst hb
    exact bot_le
  · refine le_sSup (mem_kappaWayBelow_iff.mpr fun A hA hbA ↦ ?_)
    have hsub : A.Subsingleton := subsingleton_of_mem_kappaCover_two hA
    have hne : A.Nonempty := by
      by_contra hbot
      rw [Set.not_nonempty_iff_eq_empty] at hbot
      subst hbot
      simp only [sSup_empty, le_bot_iff] at hbA
      exact hb hbA
    obtain ⟨c, hc⟩ := hne
    refine ⟨c, hc, hbA.trans (sSup_le fun x hx ↦ ?_)⟩
    exact (hsub hx hc).le

/-- Increasing the cardinal threshold preserves `κ`-distributivity downward above `2`. -/
theorem IsKappaDistributive.of_le {L : Type u} [CompleteLattice L]
    {κ₁ κ₂ : WithTop Cardinal.{u}} (h₁ : 2 ≤ κ₁) (h₁₂ : κ₁ ≤ κ₂)
    (hL : IsKappaDistributive L κ₂) : IsKappaDistributive L κ₁ := by
  refine ⟨fun b ↦ le_antisymm (sSup_kappaWayBelow_le h₁ b) ?_⟩
  calc b = sSup (kappaWayBelow κ₂ b) := (hL.sSup_kappaWayBelow_eq b).symm
    _ ≤ sSup (kappaWayBelow κ₁ b) := sSup_le_sSup (kappaWayBelow_antitone b h₁₂)

/-- Every `⊤`-distributive (completely distributive) lattice is a wide coframe. -/
theorem IsKappaDistributive.to_isWideCoframe {L : Type u} [CompleteLattice L]
    (hL : IsKappaDistributive L ⊤) : IsWideCoframe L :=
  ⟨hL.of_le (WithTop.coe_le_coe.mpr Cardinal.ofNat_le_aleph0) le_top⟩

end Classes

end PaperLib.Order
