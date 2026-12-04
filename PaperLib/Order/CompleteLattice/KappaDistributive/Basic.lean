module

public import PaperLib.Order.CompleteLattice.KappaDistributive.Defs
public import Mathlib.Data.Fintype.Order
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Distributive Equivalences, Finite Escalation, and Witnesses for $\kappa$-Distributivity

This module establishes the fundamental equivalence theorem
(`PaperLib.Order.isKappaDistributive_tfae`) connecting $\kappa$-distributivity, crosscut
distributivity, and $\kappa$-bounded matrix distributivity for $\kappa \ge 2$, together with
universe-polymorphic and finite-cardinality matrix forms
(`PaperLib.Order.IsKappaDistributive.iInf_iSup_eq`,
`PaperLib.Order.IsKappaDistributive.iInf_iSup_eq_nat`), the characterization of
$\top$-distributivity as complete distributivity
(`PaperLib.Order.isKappaDistributive_top_iff_nonempty_minimalAxioms`,
`PaperLib.Order.IsKappaDistributive.top_of_completelyDistribLattice`), binary distributivity and
finite-index escalation from $3$-distributivity (`PaperLib.Order.IsKappaDistributive.inf_sup_left`,
`PaperLib.Order.IsKappaDistributive.distribLattice`,
`PaperLib.Order.IsKappaDistributive.of_three_of_lt_aleph0`), and nontrivial positive (`Set ℕ`) and
negative (`PaperLib.Order.DiamondFive`) witnesses.

## Main definitions

- `PaperLib.Order.IsKappaDistributive.distribLattice`: `DistribLattice` structure induced by
  `3`-distributivity.
- `PaperLib.Order.DiamondFive`: the five-element diamond complete lattice `M₃` separating
  `2`-distributivity from `3`-distributivity.

## Main results

- `PaperLib.Order.sInf_crosscutSystem_le`: unconditional upper bound for crosscut joins of meets
  by meets of joins.
- `PaperLib.Order.IsKappaDistributive.iInf_iSup_eq`,
  `PaperLib.Order.IsKappaDistributive.iInf_iSup_eq_nat`: universe-polymorphic forward matrix
  distributivity for arbitrary index types `I : Type v` and `J : I → Type w` (and
  finite-cardinality specialization via `Nat.card`).
- `PaperLib.Order.IsKappaDistributive.of_iInf_iSup_eq`: backward implication from matrix
  distributivity to `PaperLib.Order.IsKappaDistributive` for `2 ≤ κ`.
- `PaperLib.Order.isKappaDistributive_tfae`: three-way equivalence (`List.TFAE`) between
  `PaperLib.Order.IsKappaDistributive L κ`, crosscut distributivity over
  `PaperLib.Order.kappaCover L κ`, and `κ`-bounded matrix distributivity.
- `PaperLib.Order.isKappaDistributive_top_iff_iInf_iSup_eq`,
  `PaperLib.Order.isKappaDistributive_top_iff_nonempty_minimalAxioms`,
  `PaperLib.Order.IsKappaDistributive.top_of_completelyDistribLattice`: identification of
  `⊤`-distributivity with complete distributivity.
- `PaperLib.Order.IsKappaDistributive.inf_sup_left`,
  `PaperLib.Order.IsKappaDistributive.of_three_of_lt_aleph0`: binary distributivity at `κ = 3` and
  inductive escalation to every finite integer `κ ≥ 2`.
- `PaperLib.Order.isKappaDistributive_set_nat`, `PaperLib.Order.isWideCoframe_set_nat`: positive
  `[Nontrivial]` witness on `Set ℕ`.
- `PaperLib.Order.isKappaDistributive_two_diamondFive`,
  `PaperLib.Order.not_isKappaDistributive_three_diamondFive`: separation of `2`-distributivity from
  `3`-distributivity via `PaperLib.Order.DiamondFive`.

## References

- M. Erné, *Infinite distributive laws versus local connectedness and compactness properties*,
  Topology and its Applications (2009), `doi:10.1016/j.topol.2009.03.029`.
- G. N. Raney, *Completely Distributive Complete Lattices*, Proc. Amer. Math. Soc. **3** (1952),
  677–680, `doi:10.1090/s0002-9939-1952-0052392-3`.
- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. Mislove, and D. S. Scott, *A Compendium
  of Continuous Lattices*, Springer-Verlag, Berlin–New York, 1980,
  `doi:10.1007/978-3-642-67678-9`, ISBN `3-540-10111-X`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, New York, 2002, `doi:10.1017/cbo9780511809088`, ISBN `0-521-78451-4`.
- G. Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  `doi:10.1007/978-3-0348-0018-1`, ISBN `978-3-0348-0018-1`.
-/

public section

universe u v w

open Set
open scoped Cardinal

namespace PaperLib.Order

/-! ### Crosscut and Matrix Characterizations -/

section Equivalence

/-- In every complete lattice, the join of meets over the crosscut system of `𝒜` is bounded
above by the meet of joins over `𝒜`. -/
theorem sInf_crosscutSystem_le {L : Type*} [CompleteLattice L] (𝒜 : Set (Set L)) :
    (⨆ Z ∈ crosscutSystem 𝒜, sInf Z) ≤ ⨅ A ∈ 𝒜, sSup A := by
  refine iSup₂_le fun Z hZ ↦ le_iInf₂ fun A hA ↦ ?_
  obtain ⟨z, hzZ, hzA⟩ := (mem_crosscutSystem_iff.mp hZ).2 A hA
  exact (sInf_le hzZ).trans (le_sSup hzA)

private lemma biInf_sSup_eq_of_isKappaDistributive {L : Type u} [CompleteLattice L]
    {κ : WithTop Cardinal.{u}} (hL : IsKappaDistributive L κ)
    {𝒜 : Set (Set L)} (h𝒜 : 𝒜 ⊆ kappaCover L κ) :
    (⨅ A ∈ 𝒜, sSup A) = ⨆ Z ∈ crosscutSystem 𝒜, sInf Z := by
  refine le_antisymm ?_ (sInf_crosscutSystem_le 𝒜)
  let b : L := ⨅ A ∈ 𝒜, sSup A
  calc b = sSup (kappaWayBelow κ b) := (hL.sSup_kappaWayBelow_eq b).symm
    _ ≤ ⨆ Z ∈ crosscutSystem 𝒜, sInf Z := sSup_le fun a ha ↦ ?_
  let Zₐ : Set L := (⋃₀ 𝒜) ∩ Set.Ici a
  have hZₐ : Zₐ ∈ crosscutSystem 𝒜 := by
    refine mem_crosscutSystem_iff.mpr ⟨Set.inter_subset_left, fun A hA ↦ ?_⟩
    obtain ⟨c, hcA, hac⟩ := mem_kappaWayBelow_iff.mp ha A (h𝒜 hA) (iInf₂_le A hA)
    exact ⟨c, ⟨⟨A, hA, hcA⟩, hac⟩, hcA⟩
  exact le_iSup₂_of_le Zₐ hZₐ (le_sInf fun _ hz ↦ hz.2)

private lemma biInf_sSup_eq_of_iInf_iSup_eq {L : Type u} [CompleteLattice L]
    {κ : WithTop Cardinal.{u}}
    (h : ∀ (I : Type u) (J : I → Type u),
      (∀ i, (#(J i) : WithTop Cardinal.{u}) < κ) →
      ∀ a : (i : I) → J i → L, (⨅ i, ⨆ j, a i j) = ⨆ f : ∀ i, J i, ⨅ i, a i (f i))
    {𝒜 : Set (Set L)} (h𝒜 : 𝒜 ⊆ kappaCover L κ) :
    (⨅ A ∈ 𝒜, sSup A) = ⨆ Z ∈ crosscutSystem 𝒜, sInf Z := by
  refine le_antisymm ?_ (sInf_crosscutSystem_le 𝒜)
  let I : Type u := ↥𝒜
  let J : I → Type u := fun A ↦ ↥(A.1)
  have hJ : ∀ i : I, (#(J i) : WithTop Cardinal.{u}) < κ :=
    fun i ↦ mem_kappaCover_iff.mp (h𝒜 i.2)
  let a : (i : I) → J i → L := fun _ x ↦ x.1
  calc (⨅ A ∈ 𝒜, sSup A)
    _ = ⨅ i : I, ⨆ j : J i, a i j := by
        simp only [I, J, a, iInf_subtype, sSup_eq_iSup']
    _ = ⨆ f : ∀ i, J i, ⨅ i, a i (f i) := h I J hJ a
    _ ≤ ⨆ Z ∈ crosscutSystem 𝒜, sInf Z := iSup_le fun f ↦ ?_
  let Z : Set L := Set.range fun i : I ↦ a i (f i)
  have hZ : Z ∈ crosscutSystem 𝒜 := by
    refine mem_crosscutSystem_iff.mpr ⟨?_, fun A hA ↦ ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨i.1, i.2, (f i).2⟩
    · exact ⟨(f ⟨A, hA⟩).1, ⟨⟨A, hA⟩, rfl⟩, (f ⟨A, hA⟩).2⟩
  refine le_iSup₂_of_le Z hZ (le_sInf ?_)
  rintro _ ⟨i, rfl⟩
  exact iInf_le (fun j : I ↦ a j (f j)) i

private lemma isKappaDistributive_of_biInf_sSup_eq {L : Type u} [CompleteLattice L]
    {κ : WithTop Cardinal.{u}} (hκ : 2 ≤ κ)
    (h : ∀ 𝒜 ⊆ kappaCover L κ, (⨅ A ∈ 𝒜, sSup A) = ⨆ Z ∈ crosscutSystem 𝒜, sInf Z) :
    IsKappaDistributive L κ := by
  refine ⟨fun b ↦ le_antisymm (sSup_kappaWayBelow_le hκ b) ?_⟩
  let 𝒜b : Set (Set L) := {A : Set L | A ∈ kappaCover L κ ∧ b ≤ sSup A}
  have h𝒜b : 𝒜b ⊆ kappaCover L κ := fun _ hA ↦ hA.1
  calc b ≤ ⨅ A ∈ 𝒜b, sSup A := le_iInf₂ fun _ hA ↦ hA.2
    _ = ⨆ Z ∈ crosscutSystem 𝒜b, sInf Z := h 𝒜b h𝒜b
    _ ≤ sSup (kappaWayBelow κ b) := iSup₂_le fun Z hZ ↦ le_sSup <| by
        refine mem_kappaWayBelow_iff.mpr fun A hA hbA ↦ ?_
        obtain ⟨z, hzZ, hzA⟩ := (mem_crosscutSystem_iff.mp hZ).2 A ⟨hA, hbA⟩
        exact ⟨z, hzA, sInf_le hzZ⟩

/-- Universe-polymorphic forward matrix distributivity: a `κ`-distributive complete lattice `L`
distributes arbitrary meets over joins indexed by types of cardinality strictly below `κ`. -/
theorem IsKappaDistributive.iInf_iSup_eq {L : Type u} [CompleteLattice L]
    {κ : WithTop Cardinal.{u}} (hL : IsKappaDistributive L κ)
    {I : Type v} {J : I → Type w}
    (hJ : ∀ i, WithTop.map Cardinal.lift.{u, w} (#(J i) : WithTop Cardinal.{w}) <
      WithTop.map Cardinal.lift.{w, u} κ)
    (a : (i : I) → J i → L) :
    (⨅ i, ⨆ j, a i j) = ⨆ f : ∀ i, J i, ⨅ i, a i (f i) := by
  classical
  refine le_antisymm ?_ le_iInf_iSup
  let 𝒜 : Set (Set L) := Set.range fun i : I ↦ Set.range (a i)
  have h𝒜 : 𝒜 ⊆ kappaCover L κ := by
    rintro _ ⟨i, rfl⟩
    rw [mem_kappaCover_iff]
    let g : ULift.{u} (J i) → ULift.{w} (Set.range (a i)) :=
      fun j ↦ ⟨⟨a i j.down, j.down, rfl⟩⟩
    have hg : Function.Surjective g := by
      rintro ⟨⟨_, j, rfl⟩⟩
      exact ⟨⟨j⟩, rfl⟩
    have hle : Cardinal.lift.{w, u} #(Set.range (a i)) ≤ Cardinal.lift.{u, w} #(J i) := by
      simpa [g, Cardinal.mk_uLift] using Cardinal.mk_le_of_surjective hg
    have hlt_lift :
        WithTop.map Cardinal.lift.{w, u} (#(Set.range (a i)) : WithTop Cardinal.{u}) <
          WithTop.map Cardinal.lift.{w, u} κ :=
      lt_of_le_of_lt (by simpa [WithTop.map_coe] using WithTop.coe_le_coe.mpr hle) (hJ i)
    exact (WithTop.strictMono_map_iff.mpr Cardinal.lift_strictMono).lt_iff_lt.mp hlt_lift
  calc (⨅ i, ⨆ j, a i j)
    _ = ⨅ A ∈ 𝒜, sSup A := by
        simp only [𝒜, iInf_range, sSup_range]
    _ = ⨆ Z ∈ crosscutSystem 𝒜, sInf Z :=
        biInf_sSup_eq_of_isKappaDistributive hL h𝒜
    _ ≤ ⨆ f : ∀ i, J i, ⨅ i, a i (f i) := iSup₂_le fun Z hZ ↦ ?_
  have hchoice : ∀ i : I, ∃ j : J i, a i j ∈ Z := by
    intro i
    obtain ⟨z, hzZ, j, rfl⟩ := (mem_crosscutSystem_iff.mp hZ).2 (Set.range (a i)) ⟨i, rfl⟩
    exact ⟨j, hzZ⟩
  choose f hf using hchoice
  exact le_iSup_of_le f (le_iInf fun i ↦ sInf_le (hf i))

/-- Finite-cardinality specialization of `PaperLib.Order.IsKappaDistributive.iInf_iSup_eq` for
`κ = n : ℕ` over arbitrary universes `v` and `w`. -/
theorem IsKappaDistributive.iInf_iSup_eq_nat {L : Type u} [CompleteLattice L] {n : ℕ}
    (hL : IsKappaDistributive L (n : WithTop Cardinal.{u}))
    {I : Type v} {J : I → Type w} [∀ i, Finite (J i)] (hJ : ∀ i, Nat.card (J i) < n)
    (a : (i : I) → J i → L) :
    (⨅ i, ⨆ j, a i j) = ⨆ f : ∀ i, J i, ⨅ i, a i (f i) := by
  refine hL.iInf_iSup_eq (fun i ↦ ?_) a
  rw [← Nat.cast_card (α := J i)]
  simpa only [WithTop.map_natCast, Cardinal.lift_natCast, WithTop.coe_natCast,
    WithTop.coe_lt_coe, Nat.cast_lt] using hJ i

/-- Backward characterization: for `2 ≤ κ`, `κ`-bounded matrix distributivity implies
`PaperLib.Order.IsKappaDistributive L κ`. -/
theorem IsKappaDistributive.of_iInf_iSup_eq {L : Type u} [CompleteLattice L]
    {κ : WithTop Cardinal.{u}} (hκ : 2 ≤ κ)
    (h : ∀ (I : Type u) (J : I → Type u),
      (∀ i, (#(J i) : WithTop Cardinal.{u}) < κ) →
      ∀ a : (i : I) → J i → L, (⨅ i, ⨆ j, a i j) = ⨆ f : ∀ i, J i, ⨅ i, a i (f i)) :
    IsKappaDistributive L κ :=
  isKappaDistributive_of_biInf_sSup_eq hκ fun _ h𝒜 ↦ biInf_sSup_eq_of_iInf_iSup_eq h h𝒜

/-- For `2 ≤ κ`, `κ`-distributivity, crosscut distributivity over `PaperLib.Order.kappaCover L κ`,
and `κ`-bounded matrix distributivity are equivalent (`List.TFAE`). -/
theorem isKappaDistributive_tfae {L : Type u} [CompleteLattice L]
    {κ : WithTop Cardinal.{u}} (hκ : 2 ≤ κ) :
    List.TFAE [
      IsKappaDistributive L κ,
      ∀ 𝒜 ⊆ kappaCover L κ, (⨅ A ∈ 𝒜, sSup A) = ⨆ Z ∈ crosscutSystem 𝒜, sInf Z,
      ∀ (I : Type u) (J : I → Type u),
        (∀ i, (#(J i) : WithTop Cardinal.{u}) < κ) →
        ∀ a : (i : I) → J i → L, (⨅ i, ⨆ j, a i j) = ⨆ f : ∀ i, J i, ⨅ i, a i (f i)
    ] := by
  tfae_have 1 → 2 := fun h _ h𝒜 ↦ biInf_sSup_eq_of_isKappaDistributive h h𝒜
  tfae_have 2 → 3 := fun h I J hJ a ↦ by
    have hL : IsKappaDistributive L κ := isKappaDistributive_of_biInf_sSup_eq hκ h
    refine hL.iInf_iSup_eq (fun i ↦ ?_) a
    simpa using hJ i
  tfae_have 3 → 1 := IsKappaDistributive.of_iInf_iSup_eq hκ
  tfae_finish

end Equivalence

/-! ### Complete Distributivity and Finite-Cardinality Escalation -/

section CompleteAndFinite

/-- A complete lattice is `⊤`-distributive if and only if it satisfies the unrestricted
infinitary distributive law `⨅ i, ⨆ j, a i j = ⨆ f, ⨅ i, a i (f i)`. -/
theorem isKappaDistributive_top_iff_iInf_iSup_eq {L : Type u} [CompleteLattice L] :
    IsKappaDistributive L ⊤ ↔
      ∀ (I : Type u) (J : I → Type u) (a : (i : I) → J i → L),
        (⨅ i, ⨆ j, a i j) = ⨆ f : ∀ i, J i, ⨅ i, a i (f i) := by
  have h2 : (2 : WithTop Cardinal.{u}) ≤ ⊤ := le_top
  refine ((isKappaDistributive_tfae (L := L) h2).out 1 3).trans ?_
  simp

/-- A complete lattice is `⊤`-distributive if and only if `CompletelyDistribLattice.MinimalAxioms L`
is nonempty. -/
theorem isKappaDistributive_top_iff_nonempty_minimalAxioms {L : Type u} [CompleteLattice L] :
    IsKappaDistributive L ⊤ ↔ Nonempty (CompletelyDistribLattice.MinimalAxioms L) := by
  rw [isKappaDistributive_top_iff_iInf_iSup_eq]
  exact ⟨fun h ↦ ⟨⟨fun a ↦ h _ _ a⟩⟩, fun ⟨h⟩ _ _ a ↦ h.iInf_iSup_eq a⟩

/-- Every completely distributive lattice is `⊤`-distributive. -/
theorem IsKappaDistributive.top_of_completelyDistribLattice {L : Type u}
    [CompletelyDistribLattice L] : IsKappaDistributive L ⊤ :=
  isKappaDistributive_top_iff_nonempty_minimalAxioms.mpr ⟨CompletelyDistribLattice.MinimalAxioms.of⟩

/-- Every `3`-distributive complete lattice satisfies the binary distributive law
`a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)`. -/
theorem IsKappaDistributive.inf_sup_left {L : Type u} [CompleteLattice L]
    (hL : IsKappaDistributive L 3) (a b c : L) :
    a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := by
  let M : Bool → Bool → L := fun i j ↦ if i then a else if j then b else c
  have hcard : ∀ _ : Bool, Nat.card Bool < 3 := fun _ ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_bool]
    decide
  have hdist := hL.iInf_iSup_eq_nat (n := 3) (I := Bool) (J := fun _ ↦ Bool) hcard M
  have hlhs : (⨅ i : Bool, ⨆ j : Bool, M i j) = a ⊓ (b ⊔ c) := by
    simp [M, iInf_bool_eq, iSup_bool_eq]
  have hrhs : (⨆ f : Bool → Bool, ⨅ i : Bool, M i (f i)) = (a ⊓ b) ⊔ (a ⊓ c) := by
    refine le_antisymm (iSup_le fun f ↦ ?_) (sup_le ?_ ?_)
    · cases hff : f false
      · exact le_sup_of_le_right (by simp [M, iInf_bool_eq, hff])
      · exact le_sup_of_le_left (by simp [M, iInf_bool_eq, hff])
    · exact le_iSup_of_le (fun _ ↦ true) (by simp [M, iInf_bool_eq])
    · exact le_iSup_of_le (fun _ ↦ false) (by simp [M, iInf_bool_eq])
  exact hlhs.symm.trans (hdist.trans hrhs)

-- See note [reducible non-instances]
/-- Every `3`-distributive complete lattice inherits a `DistribLattice` structure. -/
abbrev IsKappaDistributive.distribLattice {L : Type u} [CompleteLattice L]
    (hL : IsKappaDistributive L 3) : DistribLattice L :=
  DistribLattice.ofInfSupLe fun a b c ↦ (hL.inf_sup_left a b c).le

/-- Every `3`-distributive complete lattice is `κ`-distributive for every finite integer `κ ≥ 2`. -/
theorem IsKappaDistributive.of_three_of_lt_aleph0 {L : Type u} [CompleteLattice L]
    (h3 : IsKappaDistributive L 3) :
    ∀ κ : ℕ, 2 ≤ κ → IsKappaDistributive L (κ : WithTop Cardinal.{u}) := by
  classical
  intro κ hκ
  induction κ with
  | zero => omega
  | succ n ih =>
    rcases le_or_gt 2 n with hn | hn
    · have hn_dist : IsKappaDistributive L (n : WithTop Cardinal.{u}) := ih hn
      have h2n1 : (2 : WithTop Cardinal.{u}) ≤ ((n + 1 : ℕ) : WithTop Cardinal.{u}) :=
        WithTop.coe_le_coe.mpr (by exact_mod_cast (by omega : 2 ≤ n + 1))
      refine IsKappaDistributive.of_iInf_iSup_eq h2n1 fun I J hJ a ↦ ?_
      refine le_antisymm ?_ le_iInf_iSup
      by_cases hne : ∀ i : I, Nonempty (J i)
      · let j₀ : ∀ i : I, J i := fun i ↦ Classical.choice (hne i)
        let J' : I → Type u := fun i ↦ {j : J i // j ≠ j₀ i}
        have hfin : ∀ i : I, Finite (J i) := fun i ↦ by
          have hlt : #(J i) < ((n + 1 : ℕ) : Cardinal.{u}) := WithTop.coe_lt_coe.mp (hJ i)
          exact Cardinal.lt_aleph0_iff_finite.mp (hlt.trans Cardinal.natCast_lt_aleph0)
        have hJ'_card : ∀ i : I, Nat.card (J' i) < n := fun i ↦ by
          have hfin_i : Finite (J i) := hfin i
          have hfin'_i : Finite (J' i) := inferInstance
          have hft : Fintype (J i) := Fintype.ofFinite (J i)
          have hft' : Fintype (J' i) := Fintype.ofFinite (J' i)
          let e : Option (J' i) ≃ J i :=
            { toFun := Option.elim' (j₀ i) Subtype.val
              invFun := fun j ↦ if hj : j = j₀ i then none else some ⟨j, hj⟩
              left_inv := fun
                | none => by simp
                | some ⟨j, hj⟩ => by simp [hj]
              right_inv := fun j ↦ by
                by_cases hj : j = j₀ i
                · simp [hj]
                · simp [hj] }
          have heq : Nat.card (J' i) + 1 = Nat.card (J i) := by
            have hfc := Fintype.card_congr e
            rw [Fintype.card_option, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card] at hfc
            exact hfc
          have hlt : #(J i) < ((n + 1 : ℕ) : Cardinal.{u}) := WithTop.coe_lt_coe.mp (hJ i)
          rw [← Nat.cast_card (α := J i)] at hlt
          have hlt_nat : Nat.card (J i) < n + 1 := Nat.cast_lt.mp hlt
          omega
        let b : I → Bool → L :=
          fun i k ↦ if k then ⨆ j : J' i, a i j.1 else a i (j₀ i)
        have hrow : ∀ i : I, (⨆ j : J i, a i j) = ⨆ k : Bool, b i k := fun i ↦ by
          refine le_antisymm (iSup_le fun j ↦ ?_) (iSup_le fun k ↦ ?_)
          · by_cases hj : j = j₀ i
            · subst hj
              exact le_iSup_of_le false (by simp [b])
            · refine le_iSup_of_le true ?_
              simpa [b] using le_iSup (fun x : J' i ↦ a i x.1) ⟨j, hj⟩
          · cases k
            · simpa [b] using le_iSup (a i) (j₀ i)
            · simpa [b] using iSup_le fun x : J' i ↦ le_iSup (a i) x.1
        have h3bool : ∀ _ : I, Nat.card Bool < 3 := fun _ ↦ by
          rw [Nat.card_eq_fintype_card, Fintype.card_bool]
          decide
        calc (⨅ i, ⨆ j, a i j)
          _ = ⨅ i, ⨆ k : Bool, b i k := by simp_rw [hrow]
          _ = ⨆ s : I → Bool, ⨅ i, b i (s i) :=
              h3.iInf_iSup_eq_nat (n := 3) (I := I) (J := fun _ ↦ Bool) h3bool b
          _ ≤ ⨆ f : ∀ i, J i, ⨅ i, a i (f i) := iSup_le fun s ↦ ?_
        let K : I → Type u :=
          fun i ↦ {x : J i // (s i = true ∧ x ≠ j₀ i) ∨ (s i = false ∧ x = j₀ i)}
        have hK_fin : ∀ i : I, Finite (K i) := fun i ↦
          @Subtype.finite (J i) (hfin i) _
        have hK_card : ∀ i : I, Nat.card (K i) < n := fun i ↦ by
          have hfin_i : Finite (J i) := hfin i
          have hfin_Ki : Finite (K i) := hK_fin i
          cases hs : s i
          · have hsub : Subsingleton (K i) := ⟨fun x y ↦ Subtype.ext <| by
              rcases x.2 with ⟨hx, _⟩ | ⟨_, hxj⟩
              · simp [hs] at hx
              · rcases y.2 with ⟨hy, _⟩ | ⟨_, hyj⟩
                · simp [hs] at hy
                · exact hxj.trans hyj.symm⟩
            have hne_K : Nonempty (K i) := ⟨⟨j₀ i, Or.inr ⟨hs, rfl⟩⟩⟩
            have hcard1 : Nat.card (K i) = 1 := Nat.card_unique
            omega
          · let eK : K i ≃ J' i :=
              { toFun := fun x ↦ ⟨x.1, by
                  rcases x.2 with ⟨_, hne_x⟩ | ⟨hf, _⟩
                  · exact hne_x
                  · simp [hs] at hf⟩
                invFun := fun y ↦ ⟨y.1, Or.inl ⟨hs, y.2⟩⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            rw [Nat.card_congr eK]
            exact hJ'_card i
        let c : (i : I) → K i → L := fun i k ↦ a i k.1
        have hrow_s : ∀ i : I, b i (s i) = ⨆ k : K i, c i k := fun i ↦ by
          cases hs : s i
          · simp only [b, Bool.false_eq_true, ↓reduceIte, c]
            refine le_antisymm ?_ (iSup_le fun k ↦ ?_)
            · exact le_iSup_of_le ⟨j₀ i, Or.inr ⟨hs, rfl⟩⟩ le_rfl
            · rcases k.2 with ⟨hx, _⟩ | ⟨_, hkx⟩
              · simp [hs] at hx
              · simp [hkx]
          · simp only [b, ↓reduceIte, c]
            refine le_antisymm (iSup_le fun x ↦ ?_) (iSup_le fun k ↦ ?_)
            · exact le_iSup_of_le ⟨x.1, Or.inl ⟨hs, x.2⟩⟩ le_rfl
            · have hkx : k.1 ≠ j₀ i := by
                rcases k.2 with ⟨_, hne_k⟩ | ⟨hf, _⟩
                · exact hne_k
                · simp [hs] at hf
              exact le_iSup_of_le ⟨k.1, hkx⟩ le_rfl
        have hn_s := hn_dist.iInf_iSup_eq_nat (n := n) (I := I) (J := K) hK_card c
        calc (⨅ i, b i (s i))
          _ = ⨅ i, ⨆ k : K i, c i k := by simp_rw [hrow_s]
          _ = ⨆ g : ∀ i, K i, ⨅ i, c i (g i) := hn_s
          _ ≤ ⨆ f : ∀ i, J i, ⨅ i, a i (f i) :=
              iSup_le fun g ↦ le_iSup_of_le (fun i ↦ (g i).1) le_rfl
      · push Not at hne
        obtain ⟨i₀, hi₀⟩ := hne
        have hbot : (⨆ j : J i₀, a i₀ j) = ⊥ := by simp [iSup_of_empty']
        exact (iInf_le (fun i ↦ ⨆ j : J i, a i j) i₀).trans (hbot ▸ bot_le)
    · have h2 : n + 1 = 2 := by omega
      rw [h2, Nat.cast_ofNat]
      exact isKappaDistributive_two

end CompleteAndFinite

/-! ### Positive and Negative Complete-Lattice Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: `Set ℕ` is `⊤`-distributive. -/
theorem isKappaDistributive_set_nat : IsKappaDistributive (Set ℕ) ⊤ :=
  IsKappaDistributive.top_of_completelyDistribLattice

/-- Positive `[Nontrivial]` witness: `Set ℕ` is a wide coframe. -/
theorem isWideCoframe_set_nat : IsWideCoframe (Set ℕ) :=
  isKappaDistributive_set_nat.to_isWideCoframe

/-- The five-element diamond lattice `M₃` consisting of `bot`, `top`, and three pairwise
incomparable atoms `a`, `b`, and `c`. -/
inductive DiamondFive : Type
  /-- Least element `⊥`. -/
  | bot : DiamondFive
  /-- First atom `a`. -/
  | a : DiamondFive
  /-- Second atom `b`. -/
  | b : DiamondFive
  /-- Third atom `c`. -/
  | c : DiamondFive
  /-- Greatest element `⊤`. -/
  | top : DiamondFive

namespace DiamondFive

/-- Computable decidable equality on `PaperLib.Order.DiamondFive`. -/
instance instDecidableEq : DecidableEq DiamondFive
  | .bot, .bot => isTrue rfl
  | .bot, .a => isFalse (fun h ↦ nomatch h)
  | .bot, .b => isFalse (fun h ↦ nomatch h)
  | .bot, .c => isFalse (fun h ↦ nomatch h)
  | .bot, .top => isFalse (fun h ↦ nomatch h)
  | .a, .bot => isFalse (fun h ↦ nomatch h)
  | .a, .a => isTrue rfl
  | .a, .b => isFalse (fun h ↦ nomatch h)
  | .a, .c => isFalse (fun h ↦ nomatch h)
  | .a, .top => isFalse (fun h ↦ nomatch h)
  | .b, .bot => isFalse (fun h ↦ nomatch h)
  | .b, .a => isFalse (fun h ↦ nomatch h)
  | .b, .b => isTrue rfl
  | .b, .c => isFalse (fun h ↦ nomatch h)
  | .b, .top => isFalse (fun h ↦ nomatch h)
  | .c, .bot => isFalse (fun h ↦ nomatch h)
  | .c, .a => isFalse (fun h ↦ nomatch h)
  | .c, .b => isFalse (fun h ↦ nomatch h)
  | .c, .c => isTrue rfl
  | .c, .top => isFalse (fun h ↦ nomatch h)
  | .top, .bot => isFalse (fun h ↦ nomatch h)
  | .top, .a => isFalse (fun h ↦ nomatch h)
  | .top, .b => isFalse (fun h ↦ nomatch h)
  | .top, .c => isFalse (fun h ↦ nomatch h)
  | .top, .top => isTrue rfl

/-- Canonical equivalence between `PaperLib.Order.DiamondFive` and `Fin 5`. -/
def equivFinFive : DiamondFive ≃ Fin 5 where
  toFun
    | .bot => 0
    | .a => 1
    | .b => 2
    | .c => 3
    | .top => 4
  invFun
    | ⟨0, _⟩ => .bot
    | ⟨1, _⟩ => .a
    | ⟨2, _⟩ => .b
    | ⟨3, _⟩ => .c
    | ⟨_ + 4, _⟩ => .top
  left_inv := fun x ↦ by cases x <;> rfl
  right_inv := fun ⟨k, hk⟩ ↦ by
    rcases k with _ | _ | _ | _ | _ | k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · omega

/-- `PaperLib.Order.DiamondFive` is finite (with `5` elements). -/
instance instFintype : Fintype DiamondFive :=
  Fintype.ofEquiv (Fin 5) equivFinFive.symm

/-- Boolean decision procedure for the partial order on `PaperLib.Order.DiamondFive`. -/
def leBool : DiamondFive → DiamondFive → Bool
  | .bot, _ => true
  | _, .top => true
  | .a, .a => true
  | .b, .b => true
  | .c, .c => true
  | _, _ => false

/-- Partial order relation on `PaperLib.Order.DiamondFive`. -/
instance instLE : LE DiamondFive where
  le x y := leBool x y = true

/-- Computable decidability of `≤` on `PaperLib.Order.DiamondFive`. -/
instance instDecidableLE : DecidableRel (· ≤ · : DiamondFive → DiamondFive → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Computable binary join on `PaperLib.Order.DiamondFive`. -/
def sup : DiamondFive → DiamondFive → DiamondFive
  | .bot, y => y
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .a, .a => .a
  | .b, .b => .b
  | .c, .c => .c
  | _, _ => .top

/-- Computable binary meet on `PaperLib.Order.DiamondFive`. -/
def inf : DiamondFive → DiamondFive → DiamondFive
  | .top, y => y
  | x, .top => x
  | .bot, _ => .bot
  | _, .bot => .bot
  | .a, .a => .a
  | .b, .b => .b
  | .c, .c => .c
  | _, _ => .bot

/-- Partial order structure on `PaperLib.Order.DiamondFive`. -/
instance instPartialOrder : PartialOrder DiamondFive where
  le_refl x := by cases x <;> rfl
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp_all [LE.le, leBool]
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all [LE.le, leBool]

/-- Bounded order structure on `PaperLib.Order.DiamondFive`. -/
instance instBoundedOrder : BoundedOrder DiamondFive where
  bot := .bot
  bot_le x := by cases x <;> rfl
  top := .top
  le_top x := by cases x <;> rfl

/-- The bottom element `⊥` of `PaperLib.Order.DiamondFive` equals `DiamondFive.bot`. -/
@[simp]
theorem bot_eq : (⊥ : DiamondFive) = .bot := by rfl

/-- The top element `⊤` of `PaperLib.Order.DiamondFive` equals `DiamondFive.top`. -/
@[simp]
theorem top_eq : (⊤ : DiamondFive) = .top := by rfl

/-- Lattice structure on `PaperLib.Order.DiamondFive`. -/
instance instLattice : Lattice DiamondFive where
  sup := sup
  le_sup_left x y := by cases x <;> cases y <;> rfl
  le_sup_right x y := by cases x <;> cases y <;> rfl
  sup_le x y z hxz hyz := by cases x <;> cases y <;> cases z <;> simp_all [LE.le, leBool, sup]
  inf := inf
  inf_le_left x y := by cases x <;> cases y <;> rfl
  inf_le_right x y := by cases x <;> cases y <;> rfl
  le_inf x y z hxy hxz := by cases x <;> cases y <;> cases z <;> simp_all [LE.le, leBool, inf]

/-- `PaperLib.Order.DiamondFive` is a complete lattice (via its finite bounded lattice
structure). -/
noncomputable instance instCompleteLattice : CompleteLattice DiamondFive :=
  Fintype.toCompleteLattice DiamondFive

/-- `PaperLib.Order.DiamondFive` is nontrivial since `⊥ ≠ ⊤`. -/
instance instNontrivial : Nontrivial DiamondFive :=
  ⟨⟨.bot, .top, fun h ↦ nomatch h⟩⟩

end DiamondFive

/-- `PaperLib.Order.DiamondFive` is `2`-distributive, as is every complete lattice. -/
theorem isKappaDistributive_two_diamondFive : IsKappaDistributive DiamondFive 2 :=
  isKappaDistributive_two

/-- Negative `[Nontrivial]` witness: `PaperLib.Order.DiamondFive` is not `3`-distributive because
binary meet fails to distribute over binary join on the three atoms `a, b, c`. -/
theorem not_isKappaDistributive_three_diamondFive : ¬ IsKappaDistributive DiamondFive 3 := by
  intro h
  have hdist := h.inf_sup_left .a .b .c
  have hlhs : DiamondFive.a ⊓ (DiamondFive.b ⊔ DiamondFive.c) = .a := rfl
  have hrhs : (DiamondFive.a ⊓ DiamondFive.b) ⊔ (DiamondFive.a ⊓ DiamondFive.c) = .bot := rfl
  rw [hlhs, hrhs] at hdist
  exact absurd hdist (by decide)

end Witnesses

end PaperLib.Order
