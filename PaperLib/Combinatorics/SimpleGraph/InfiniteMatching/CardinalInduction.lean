/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.SetTheory.Cardinal.Basic
public import PaperLib.Combinatorics.SimpleGraph.InfiniteMatching.WaveOrder
import Mathlib.Order.Cofinal
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.FixedPoint
import Mathlib.Order.SuccPred.Limit
import PaperLib.SetTheory.Cardinal.ClubFilter
import PaperLib.SetTheory.Cardinal.FodorStationary
import PaperLib.Combinatorics.SimpleGraph.InfiniteMatching.FodorHindrance

/-!
# Transfinite Cardinal Induction and Infinite König Duality for Countable Degrees

This module establishes the transfinite cardinal induction proving Aharoni's matchability criterion
and König duality in bipartite graphs of arbitrary cardinality whose top (or bottom) neighborhoods
are countable (Aharoni 1984; Aharoni 1991; Diestel, *Graph Theory*, Section 8.4):

1. **`μ`-closed sets (`IsMuClosed`)**: subsets `X ⊆ A` whose complement has every subset `W ⊆ Xᶜ`
   of cardinality `≤ μ` matchable outside `N_G(X)`. Under the inductive hypothesis up to `μ`,
   stationary hindrance gluing (`exists_isHindrance_of_stationary_hindrances`) yields `μ`-closed
   supersets of cardinality `≤ μ` in any hindrance-free bipartite graph with countable top
   neighborhoods.
2. **Regular-cardinal induction step**: decomposes an uncountable regular cardinal `κ` into a
   continuous filtration `X_α` of cardinality `< κ`; stationary failure of matchability on slices
   yields a global hindrance, while non-stationarity yields a club whose consecutive slices admit
   disjoint matchings.
3. **Singular-cardinal induction step (Hodges–Shelah `ω × cf(κ)` grid)**: closes `μ_ξ`-closed
   matched approximations across `ℕ × cf(κ)` so that upward matchings absorb backward neighbor
   collisions into earlier blocks, producing a global matching covering `A`.
4. **Arbitrary-cardinality König duality**: derives matchability for hindrance-free and wave-free
   bipartite graphs with countable top neighborhoods, hinderedness of inadmissible graphs,
   the unconditional wave–matchable decomposition, orthogonal matching–cover pairs for countable
   top or bottom degrees, and the `SimpleGraph` König duality and `vertexCoverNum` theorem for
   bipartite graphs of arbitrary cardinality with countable degrees on one color class.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.InfiniteMatching.IsMuClosed`: `μ`-closed top subsets in a bipartite graph.

## Main results

- `PaperLib.InfiniteMatching.IsHindranceFree.isMatchable_of_countable_topNeighborSet`,
  `PaperLib.InfiniteMatching.IsWaveFree.isMatchable_of_countable_topNeighborSet`,
  `PaperLib.InfiniteMatching.IsInadmissible.isHindered_of_countable_topNeighborSet`
- `PaperLib.InfiniteMatching.IsHindranceFree.exists_isMuClosed_superset_of_countable_topNeighborSet`
- `PaperLib.InfiniteMatching.exists_wave_matchable_decomposition_of_countable_topNeighborSet`
- `PaperLib.InfiniteMatching.exists_isOrthogonalPair_of_countable_topNeighborSet`,
  `PaperLib.InfiniteMatching.exists_isOrthogonalPair_of_countable_botNeighborSet`
- `PaperLib.InfiniteMatching.exists_isOrthogonalPairSimple_of_countable_neighborSet_colorClass`,
`PaperLib.InfiniteMatching.exists_isMatching_vertexCoverNum_eq_of_countable_neighborSet_colorClass`

## References

- R. Aharoni, *König's duality theorem for infinite bipartite graphs*, J. London Math. Soc. (2)
  29 (1984), 1–12. DOI: `10.1112/jlms/s2-29.1.1`.
- R. Aharoni, *Infinite matching theory*, Discrete Math. 95 (1991), 5–22.
  DOI: `10.1016/0012-365x(91)90327-x`.
- R. Diestel, *Graph Theory*, 5th ed., Springer GTM 173, 2017, Section 8.4 (Theorem 8.4.2).
  DOI: `10.1007/978-3-662-53622-3`.
-/

public section

open Set
open scoped Cardinal

namespace PaperLib.InfiniteMatching

universe u v

/-! ### 0. Private Cardinal and Cofinality Helpers -/

section PrivateHelpers

private lemma mk_ord_toType (κ : Cardinal.{u}) : #(κ.ord.ToType) = κ := by
  rw [← Ordinal.card_type ((· < ·) : κ.ord.ToType → _ → Prop), Ordinal.type_toType,
    Cardinal.card_ord]

private lemma mk_Iio_ord_toType_lt {κ : Cardinal.{u}} (t : κ.ord.ToType) :
    #(Set.Iio t) < κ := by
  have hlt : Ordinal.typein ((· < ·) : κ.ord.ToType → _ → Prop) t < κ.ord := by
    have := Ordinal.typein_lt_type ((· < ·) : κ.ord.ToType → _ → Prop) t
    rwa [Ordinal.type_toType] at this
  have hcard : #(Set.Iio t) = (Ordinal.typein ((· < ·) : κ.ord.ToType → _ → Prop) t).card := by
    have h1 := Ordinal.card_type (Subrel ((· < ·) : κ.ord.ToType → _ → Prop) fun x ↦ x < t)
    exact h1.symm
  rw [hcard]
  exact Cardinal.lt_ord.mp hlt

private lemma noMaxOrder_ord_toType_of_aleph0_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    NoMaxOrder κ.ord.ToType := by
  refine ⟨fun t ↦ ?_⟩
  have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ
  have hlt : Ordinal.typein ((· < ·) : κ.ord.ToType → _ → Prop) t < κ.ord := by
    have := Ordinal.typein_lt_type ((· < ·) : κ.ord.ToType → _ → Prop) t
    rwa [Ordinal.type_toType] at this
  have hsucc_lt : Order.succ (Ordinal.typein ((· < ·) : κ.ord.ToType → _ → Prop) t) < κ.ord :=
    Order.IsSuccLimit.succ_lt hlim hlt
  have ho' : Order.succ (Ordinal.typein ((· < ·) : κ.ord.ToType → _ → Prop) t) ∈
      Set.Iio (Ordinal.type ((· < ·) : κ.ord.ToType → _ → Prop)) := by
    simpa [Ordinal.type_toType] using hsucc_lt
  refine ⟨Ordinal.enum ((· < ·) : κ.ord.ToType → _ → Prop) ⟨_, ho'⟩, ?_⟩
  have hlt_enum : Ordinal.enum ((· < ·) : κ.ord.ToType → _ → Prop)
      ⟨Ordinal.typein ((· < ·) : κ.ord.ToType → _ → Prop) t,
        Ordinal.typein_lt_type _ t⟩ <
      Ordinal.enum ((· < ·) : κ.ord.ToType → _ → Prop) ⟨_, ho'⟩ :=
    (Ordinal.enum _).map_rel_iff.mpr (Subtype.mk_lt_mk.mpr (Order.lt_succ _))
  simpa using hlt_enum

private lemma nonempty_ord_toType_of_pos {κ : Cardinal.{u}} (hκ : 0 < κ) :
    Nonempty κ.ord.ToType :=
  Cardinal.mk_ne_zero_iff.mp (by rw [mk_ord_toType]; exact hκ.ne')

private lemma aleph0_le_cof_ord {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : ℵ₀ ≤ κ.ord.cof := by
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType_of_aleph0_le hκ
  have : Nonempty κ.ord.ToType := nonempty_ord_toType_of_pos (Cardinal.aleph0_pos.trans_le hκ)
  rw [← Ordinal.cof_toType]
  obtain ⟨S, hScf, hScard⟩ := Order.exists_cof_eq κ.ord.ToType
  rw [← hScard]
  by_contra hlt
  push Not at hlt
  have hfin : S.Finite := Cardinal.lt_aleph0_iff_set_finite.mp hlt
  have hSne : S.Nonempty := by
    obtain ⟨y, hyS, _⟩ := hScf (Classical.arbitrary _)
    exact ⟨y, hyS⟩
  obtain ⟨m, hmS, hmax⟩ := hfin.exists_maximal hSne
  obtain ⟨m', hmm'⟩ := exists_gt m
  obtain ⟨y, hyS, hm'y⟩ := hScf m'
  exact (hmm'.trans_le hm'y).not_ge (hmax hyS (hmm'.trans_le hm'y).le)

private lemma isSuccLimit_mem_clubFilter {κ : Cardinal.{u}} (hκ₁ : ℵ₁ ≤ κ) (hκ : κ.IsRegular) :
    {α : κ.ord.ToType | Order.IsSuccLimit α} ∈ Cardinal.clubFilter κ hκ₁ hκ := by
  have hκinf : ℵ₀ ≤ κ := (Cardinal.aleph_one_le_iff.mp hκ₁).le
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType_of_aleph0_le hκinf
  have : Nonempty κ.ord.ToType :=
    nonempty_ord_toType_of_pos (Cardinal.aleph0_pos.trans_le hκinf)
  let next : κ.ord.ToType → κ.ord.ToType := fun α ↦ (exists_gt α).choose
  have hnext : ∀ α, α < next α := fun α ↦ (exists_gt α).choose_spec
  let a₀ : κ.ord.ToType := Classical.arbitrary _
  have hIoi_mem : ∀ γ : κ.ord.ToType, Set.Ioi γ ∈ Cardinal.clubFilter κ hκ₁ hκ := fun γ ↦
    Filter.mem_of_superset ((Cardinal.isFineNormal_clubFilter hκ₁ hκ).Ici_mem (next γ))
      (fun _ hx ↦ (hnext γ).trans_le hx)
  have hdiag : Set.diagInter (fun α ↦ Set.Ioi (next α)) ∈ Cardinal.clubFilter κ hκ₁ hκ :=
    Cardinal.diagInter_mem_clubFilter hκ₁ hκ (fun α ↦ hIoi_mem (next α))
  refine Filter.mem_of_superset (Filter.inter_mem hdiag (hIoi_mem a₀)) ?_
  intro α ⟨hα_diag, hα_gt⟩
  rw [mem_ofPred_eq, ← Order.isLimitElement_iff_isSuccLimit, Order.isLimitElement_iff]
  exact ⟨⟨a₀, hα_gt⟩, fun γ hγ ↦ ⟨next γ, hnext γ, hα_diag γ hγ⟩⟩

private lemma topNeighborImage_card_le_of_countable {A : Type u} {B : Type v}
    {G : BipartiteGraph A B} (hcnt : ∀ a : A, (G.topNeighborSet a).Countable) (X : Set A) :
    Cardinal.lift.{u, v} #(topNeighborImage G X) ≤ Cardinal.lift.{v, u} (max #X ℵ₀) := by
  have hEq : topNeighborImage G X = ⋃ a : X, G.topNeighborSet a.val := by
    ext b; simp [mem_topNeighborImage_iff]
  rw [hEq]
  have hbound : ∀ a : X, Cardinal.lift.{u, v} #(G.topNeighborSet a.val) ≤
      Cardinal.lift.{v, u} (ℵ₀ : Cardinal.{u}) := fun a ↦ by
    have hle : #(G.topNeighborSet a.val) ≤ ℵ₀ :=
      Cardinal.le_aleph0_iff_set_countable.mpr (hcnt a.val)
    simpa using Cardinal.lift_le.{u, v}.mpr hle
  calc Cardinal.lift.{u, v} #(⋃ a : X, G.topNeighborSet a.val)
      ≤ Cardinal.lift.{v, u} #X *
          ⨆ a : X, Cardinal.lift.{u, v} #(G.topNeighborSet a.val) :=
        Cardinal.mk_iUnion_le_lift (fun a : X ↦ G.topNeighborSet a.val)
    _ ≤ Cardinal.lift.{v, u} #X * Cardinal.lift.{v, u} (ℵ₀ : Cardinal.{u}) :=
        mul_le_mul_right (ciSup_le' hbound) _
    _ = Cardinal.lift.{v, u} (#X * ℵ₀) := (Cardinal.lift_mul #X ℵ₀).symm
    _ ≤ Cardinal.lift.{v, u} (max #X ℵ₀) := by
        apply Cardinal.lift_le.mpr
        calc #X * ℵ₀ ≤ max #X ℵ₀ * max #X ℵ₀ :=
              mul_le_mul' (le_max_left _ _) (le_max_right _ _)
          _ = max #X ℵ₀ := Cardinal.mul_eq_self (le_max_right _ _)

end PrivateHelpers

/-! ### 1. Transfinite Cardinal Induction and Arbitrary-Cardinality König Duality -/

section TransfiniteCardinalInduction

variable {A : Type u} {B : Type v}

/-- A top subset `X : Set A` is *`μ`-closed* in `G` if every subset `W ⊆ Xᶜ` of cardinality at
most `μ` is matchable in `G.induce W (topNeighborImage G X)ᶜ`. -/
def IsMuClosed (G : BipartiteGraph A B) (μ : Cardinal.{u}) (X : Set A) : Prop :=
  ∀ W : Set A, W ⊆ Xᶜ → #W ≤ μ → IsMatchable (G.induce W (topNeighborImage G X)ᶜ)

theorem isMuClosed_def (G : BipartiteGraph A B) (μ : Cardinal.{u}) (X : Set A) :
    IsMuClosed G μ X ↔
      ∀ W : Set A, W ⊆ Xᶜ → #W ≤ μ → IsMatchable (G.induce W (topNeighborImage G X)ᶜ) := by rfl

private lemma isHindranceFree_induce_left {G : BipartiteGraph A B}
    (hHF : IsHindranceFree G) (S : Set A) :
    IsHindranceFree (G.induce S (topNeighborImage G S)) := by
  rw [isHindranceFree_def]
  intro W M hH
  obtain ⟨hW, a₀, ha₀W, ha₀unc⟩ := (isHindrance_def _ W M).mp hH
  let W' : Set A := Subtype.val '' W
  let M' : Set (A × B) := Prod.map Subtype.val Subtype.val '' M
  refine (isHindranceFree_def G).mp hHF W' M' ((isHindrance_def G W' M').mpr ⟨?_, ?_⟩)
  · rw [isWave_def]
    refine ⟨hW.isMatching.induce_image, ?_, ?_⟩
    · rintro _ ⟨⟨a, b⟩, hm, rfl⟩
      exact ⟨a, hW.fst_mem hm, rfl⟩
    · intro b hb
      obtain ⟨a, ⟨a', ha'W, rfl⟩, hadj⟩ := mem_topNeighborImage_iff.mp hb
      have hbN : b ∈ topNeighborImage G S :=
        mem_topNeighborImage_iff.mpr ⟨a'.val, a'.property, hadj⟩
      obtain ⟨x, hx⟩ := hW.coversBot_neighborImage ⟨b, hbN⟩
        (mem_topNeighborImage_iff.mpr ⟨a', ha'W, hadj⟩)
      exact ⟨x.val, ⟨(x, ⟨b, hbN⟩), hx, rfl⟩⟩
  · refine ⟨a₀.val, ⟨a₀, ha₀W, rfl⟩, ?_⟩
    rw [mem_topUncovered_iff]
    rintro b ⟨⟨x, y⟩, hm, heq⟩
    simp only [Prod.map_apply, Prod.mk.injEq] at heq
    exact (mem_topUncovered_iff.mp ha₀unc) y (Subtype.ext heq.1 ▸ hm)

private lemma countable_topNeighborSet_induce {G : BipartiteGraph A B}
    (hcnt : ∀ a : A, (G.topNeighborSet a).Countable) (S : Set A) (T : Set B) :
    ∀ a : S, ((G.induce S T).topNeighborSet a).Countable := by
  intro a
  refine ((hcnt a.val).preimage Subtype.val_injective).mono ?_
  intro b hb
  exact hb

private lemma exists_isMuClosed_of_ih {G : BipartiteGraph A B}
    (hcnt : ∀ a : A, (G.topNeighborSet a).Countable) (hHF : IsHindranceFree G)
    {μ : Cardinal.{u}} (hμinf : ℵ₀ ≤ μ)
    (hIH : ∀ (A' : Type u) (B' : Type v) (H : BipartiteGraph A' B'),
      #A' ≤ μ → (∀ a', (H.topNeighborSet a').Countable) → IsHindranceFree H → IsMatchable H)
    (S₀ : Set A) (hS₀ : #S₀ ≤ μ) :
    ∃ X : Set A, S₀ ⊆ X ∧ #X ≤ μ ∧ IsMuClosed G μ X := by
  classical
  let θ : Cardinal.{u} := Order.succ μ
  have hθ_reg : θ.IsRegular := Cardinal.isRegular_succ hμinf
  have hθ₁ : ℵ₁ ≤ θ := by
    rw [Cardinal.aleph_one_le_iff]
    exact hμinf.trans_lt (Order.lt_succ μ)
  have hlt_θ_iff : ∀ c : Cardinal.{u}, c < θ ↔ c ≤ μ := fun _ ↦ Order.lt_succ_iff
  have : NoMaxOrder θ.ord.ToType :=
    noMaxOrder_ord_toType_of_aleph0_le (hμinf.trans (Order.le_succ μ))
  let pickBad : Set A → Set A := fun X_curr ↦
    if h : ∃ W : Set A, W ⊆ X_currᶜ ∧ #W ≤ μ ∧
        ¬ IsMatchable (G.induce W (topNeighborImage G X_curr)ᶜ)
    then h.choose else ∅
  let X : θ.ord.ToType → Set A :=
    WellFounded.fix wellFounded_lt fun α rec ↦
      S₀ ∪ ⋃ γ : Set.Iio α, (rec γ.val γ.property ∪ pickBad (rec γ.val γ.property))
  have hX_eq : ∀ α : θ.ord.ToType,
      X α = S₀ ∪ ⋃ γ : Set.Iio α, (X γ.val ∪ pickBad (X γ.val)) :=
    fun α ↦ WellFounded.fix_eq _ _ α
  have hX_mono : Monotone X := by
    intro α₁ α₂ hle a ha
    rw [hX_eq] at ha ⊢
    rcases ha with haS | haU
    · exact Or.inl haS
    · rcases mem_iUnion.mp haU with ⟨⟨γ, hγ⟩, hmem⟩
      exact Or.inr (mem_iUnion.mpr ⟨⟨γ, hγ.trans_le hle⟩, hmem⟩)
  have hS₀_sub : ∀ α : θ.ord.ToType, S₀ ⊆ X α := fun α a ha ↦ by
    rw [hX_eq]; exact Or.inl ha
  have hpick_sub : ∀ {α β : θ.ord.ToType}, α < β → pickBad (X α) ⊆ X β := by
    intro α β hlt a ha
    rw [hX_eq]
    exact Or.inr (mem_iUnion.mpr ⟨⟨α, hlt⟩, Or.inr ha⟩)
  have hX_card : ∀ α : θ.ord.ToType, #(X α) ≤ μ := by
    intro α
    refine wellFounded_lt.induction (C := fun α ↦ #(X α) ≤ μ) α fun α ih ↦ ?_
    rw [hX_eq]
    have hIio : #(Set.Iio α) ≤ μ := (hlt_θ_iff _).mp (mk_Iio_ord_toType_lt α)
    have hstep_card : ∀ γ : Set.Iio α, #((X γ.val ∪ pickBad (X γ.val) : Set A)) ≤ μ := fun γ ↦ by
      have hpick_card : #(pickBad (X γ.val)) ≤ μ := by
        dsimp only [pickBad]
        split_ifs with h
        · exact h.choose_spec.2.1
        · simp
      calc #((X γ.val ∪ pickBad (X γ.val) : Set A))
          ≤ #(X γ.val) + #(pickBad (X γ.val)) := Cardinal.mk_union_le _ _
        _ ≤ μ + μ := add_le_add (ih γ.val γ.property) hpick_card
        _ = μ := Cardinal.add_eq_self hμinf
    have hU_card : #(⋃ γ : Set.Iio α, (X γ.val ∪ pickBad (X γ.val))) ≤ μ := by
      calc #(⋃ γ : Set.Iio α, (X γ.val ∪ pickBad (X γ.val)))
          ≤ #(Set.Iio α) * ⨆ γ : Set.Iio α, #((X γ.val ∪ pickBad (X γ.val) : Set A)) :=
            Cardinal.mk_iUnion_le _
        _ ≤ μ * μ := mul_le_mul' hIio (ciSup_le' hstep_card)
        _ = μ := Cardinal.mul_eq_self hμinf
    calc #((S₀ ∪ ⋃ γ : Set.Iio α, (X γ.val ∪ pickBad (X γ.val)) : Set A))
        ≤ #S₀ + #(⋃ γ : Set.Iio α, (X γ.val ∪ pickBad (X γ.val))) := Cardinal.mk_union_le _ _
      _ ≤ μ + μ := add_le_add hS₀ hU_card
      _ = μ := Cardinal.add_eq_self hμinf
  by_contra hno
  push Not at hno
  have hbad : ∀ α : θ.ord.ToType, ∃ W : Set A, W ⊆ (X α)ᶜ ∧ #W ≤ μ ∧
      ¬ IsMatchable (G.induce W (topNeighborImage G (X α))ᶜ) := by
    intro α
    have hnotCl : ¬ IsMuClosed G μ (X α) := fun hCl ↦ hno (X α) (hS₀_sub α) (hX_card α) hCl
    rw [isMuClosed_def] at hnotCl
    push Not at hnotCl
    exact hnotCl
  let next : θ.ord.ToType → θ.ord.ToType := fun α ↦ (exists_gt α).choose
  have hnext : ∀ α, α < next α := fun α ↦ (exists_gt α).choose_spec
  let Y : θ.ord.ToType → Set B := fun α ↦ topNeighborImage G (X α)
  have hY_mono : Monotone Y := fun _ _ h ↦ topNeighborImage_mono (hX_mono h)
  have hX_cont : ∀ α : θ.ord.ToType, Order.IsSuccLimit α → X α = ⋃ γ < α, X γ := by
    intro α hlim
    obtain ⟨⟨γ₀, hγ₀⟩, hnoMax⟩ := Order.isLimitElement_iff.mp
      (Order.isLimitElement_iff_isSuccLimit.mpr hlim)
    apply Subset.antisymm
    · intro a ha
      rw [hX_eq] at ha
      rcases ha with haS | haU
      · exact mem_iUnion₂.mpr ⟨γ₀, hγ₀, hS₀_sub γ₀ haS⟩
      · rcases mem_iUnion.mp haU with ⟨⟨γ, hγα⟩, haγ | hapick⟩
        · exact mem_iUnion₂.mpr ⟨γ, hγα, haγ⟩
        · obtain ⟨δ, hγδ, hδα⟩ := hnoMax γ hγα
          exact mem_iUnion₂.mpr ⟨δ, hδα, hpick_sub hγδ hapick⟩
    · exact iUnion₂_subset fun γ hγα ↦ hX_mono hγα.le
  have hY_cont : ∀ α : θ.ord.ToType, Order.IsSuccLimit α → Y α = ⋃ γ < α, Y γ := by
    intro α hlim
    ext b
    simp only [Y, mem_topNeighborImage_iff, mem_iUnion, exists_prop]
    rw [hX_cont α hlim]
    constructor
    · rintro ⟨a, haU, hadj⟩
      rcases mem_iUnion₂.mp haU with ⟨γ, hγα, haγ⟩
      exact ⟨γ, hγα, a, haγ, hadj⟩
    · rintro ⟨γ, hγα, a, haγ, hadj⟩
      exact ⟨a, mem_iUnion₂.mpr ⟨γ, hγα, haγ⟩, hadj⟩
  have hY_card : ∀ α : θ.ord.ToType, Cardinal.lift.{u, v} #(Y α) < Cardinal.lift.{v, u} θ := by
    intro α
    calc Cardinal.lift.{u, v} #(Y α)
        ≤ Cardinal.lift.{v, u} (max #(X α) ℵ₀) :=
          topNeighborImage_card_le_of_countable hcnt (X α)
      _ ≤ Cardinal.lift.{v, u} μ :=
          Cardinal.lift_le.mpr (max_le (hX_card α) hμinf)
      _ < Cardinal.lift.{v, u} θ := Cardinal.lift_lt.mpr (Order.lt_succ μ)
  have hHind : ∀ α : θ.ord.ToType, ∃ (W' : Set ↑(pickBad (X α)))
      (M' : Set (↑(pickBad (X α)) × ↑(Y α)ᶜ)),
      IsHindrance (G.induce (pickBad (X α)) (Y α)ᶜ) W' M' := by
    intro α
    have hsp := (hbad α).choose_spec
    have hpeq : pickBad (X α) = (hbad α).choose := by simp [pickBad, hbad α]
    have hnotM : ¬ IsMatchable (G.induce (pickBad (X α)) (Y α)ᶜ) := hpeq.symm ▸ hsp.2.2
    have hnotHF : ¬ IsHindranceFree (G.induce (pickBad (X α)) (Y α)ᶜ) := fun hHF' ↦
      hnotM (hIH _ _ _ (hpeq.symm ▸ hsp.2.1) (countable_topNeighborSet_induce hcnt _ _) hHF')
    exact (isHindered_def _).mp ((isHindered_iff_not_isHindranceFree _).mpr hnotHF)
  let W_f : θ.ord.ToType → Set A := fun α ↦ Subtype.val '' (hHind α).choose
  let M_f : θ.ord.ToType → Set (A × B) := fun α ↦
    Prod.map Subtype.val Subtype.val '' (hHind α).choose_spec.choose
  have hstat_lim : IsStationary {α : θ.ord.ToType | Order.IsSuccLimit α} := by
    rw [Cardinal.isStationary_iff_compl_notMem_clubFilter hθ₁ hθ_reg]
    intro hmem
    have hempty : (∅ : Set θ.ord.ToType) ∈ Cardinal.clubFilter θ hθ₁ hθ_reg := by
      have hint := Filter.inter_mem (isSuccLimit_mem_clubFilter hθ₁ hθ_reg) hmem
      rwa [Set.inter_compl_self] at hint
    obtain ⟨C, hCempty, hCclub⟩ := (Cardinal.mem_clubFilter_iff hθ₁ hθ_reg).mp hempty
    have : Nonempty θ.ord.ToType :=
      nonempty_ord_toType_of_pos (Cardinal.aleph0_pos.trans_le (hμinf.trans (Order.le_succ μ)))
    obtain ⟨c, hc, _⟩ := hCclub.isCofinal (Classical.arbitrary _)
    exact hCempty hc
  have hHind_G : IsHindered G := by
    refine exists_isHindrance_of_stationary_hindrances hθ₁ hθ_reg X Y hX_mono hY_mono hY_cont
      hY_card {α | Order.IsSuccLimit α} hstat_lim next W_f M_f
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rintro α _ a ⟨x, _, rfl⟩
      have hpeq : pickBad (X α) = (hbad α).choose := by simp [pickBad, hbad α]
      exact ⟨hpick_sub (hnext α) x.property, (hpeq ▸ (hbad α).choose_spec.1) x.property⟩
    · intro α _ b hb
      obtain ⟨a, ⟨x, _, rfl⟩, hadj⟩ := mem_topNeighborImage_iff.mp hb
      exact mem_topNeighborImage_iff.mpr ⟨x.val, hpick_sub (hnext α) x.property, hadj⟩
    · intro α _
      exact ((isHindrance_def _ _ _).mp
        (hHind α).choose_spec.choose_spec).1.isMatching.induce_image
    · rintro α _ p ⟨⟨x, y⟩, hm, rfl⟩
      have hW := ((isHindrance_def _ _ _).mp (hHind α).choose_spec.choose_spec).1
      exact ⟨x, hW.fst_mem hm, rfl⟩
    · rintro α _ p ⟨⟨x, y⟩, _, rfl⟩
      exact y.property
    · intro α _ b ⟨hbN, hbnotY⟩
      obtain ⟨a, ⟨x, hxW, rfl⟩, hadj⟩ := mem_topNeighborImage_iff.mp hbN
      have hW := ((isHindrance_def _ _ _).mp (hHind α).choose_spec.choose_spec).1
      obtain ⟨x', hx'⟩ := hW.coversBot_neighborImage ⟨b, hbnotY⟩
        (mem_topNeighborImage_iff.mpr ⟨x, hxW, hadj⟩)
      exact ⟨x'.val, ⟨(x', ⟨b, hbnotY⟩), hx', rfl⟩⟩
    · intro α _
      obtain ⟨x, hxW, hxunc⟩ := ((isHindrance_def _ _ _).mp (hHind α).choose_spec.choose_spec).2
      refine ⟨x.val, ⟨x, hxW, rfl⟩, ?_⟩
      rw [mem_topUncovered_iff]
      rintro b ⟨⟨x', y'⟩, hm, heq⟩
      simp only [Prod.map_apply, Prod.mk.injEq] at heq
      exact (mem_topUncovered_iff.mp hxunc) y' (Subtype.ext heq.1 ▸ hm)
  exact (isHindered_iff_not_isHindranceFree G).mp hHind_G hHF

private lemma regular_step_of_countable_topNeighborSet {κ : Cardinal.{u}}
    (hκ₁ : ℵ₁ ≤ κ) (hκ : κ.IsRegular)
    (hIH : ∀ (A' : Type u) (B' : Type v) (H : BipartiteGraph A' B'),
      #A' < κ → (∀ a', (H.topNeighborSet a').Countable) → IsHindranceFree H → IsMatchable H)
    {G : BipartiteGraph A B} (hA : #A = κ)
    (hcnt : ∀ a : A, (G.topNeighborSet a).Countable) (hHF : IsHindranceFree G) :
    IsMatchable G := by
  classical
  have hκinf : ℵ₀ ≤ κ := (Cardinal.aleph_one_le_iff.mp hκ₁).le
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType_of_aleph0_le hκinf
  have : Nonempty κ.ord.ToType :=
    nonempty_ord_toType_of_pos (Cardinal.aleph0_pos.trans_le hκinf)
  have heq : #A = #(κ.ord.ToType) := by rw [hA, mk_ord_toType]
  let e : A ≃ κ.ord.ToType := (Cardinal.eq.mp heq).some
  let X : κ.ord.ToType → Set A := fun α ↦ {a : A | e a < α}
  let Y : κ.ord.ToType → Set B := fun α ↦ topNeighborImage G (X α)
  have hX_mono : Monotone X := fun _ _ h _ ha ↦ lt_of_lt_of_le ha h
  have hY_mono : Monotone Y := fun _ _ h ↦ topNeighborImage_mono (hX_mono h)
  have hX_card : ∀ α : κ.ord.ToType, #(X α) < κ := fun α ↦ by
    have h1 : #(X α) = #(Set.Iio α) := by
      refine Cardinal.mk_congr ⟨fun a ↦ ⟨e a.val, a.property⟩,
        fun t ↦ ⟨e.symm t.val, by
          change e (e.symm t.val) < α
          rw [e.apply_symm_apply]
          exact t.property⟩,
        fun a ↦ Subtype.ext (e.symm_apply_apply a.val),
        fun t ↦ Subtype.ext (e.apply_symm_apply t.val)⟩
    rw [h1]
    exact mk_Iio_ord_toType_lt α
  have hY_cont : ∀ α : κ.ord.ToType, Order.IsSuccLimit α → Y α = ⋃ γ < α, Y γ := by
    intro α hlim
    have hnoMax := (Order.isLimitElement_iff.mp (Order.isLimitElement_iff_isSuccLimit.mpr hlim)).2
    ext b
    simp only [Y, X, mem_topNeighborImage_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨a, ha, hadj⟩
      obtain ⟨γ, hαγ, hγα⟩ := hnoMax (e a) ha
      exact ⟨γ, hγα, a, hαγ, hadj⟩
    · rintro ⟨γ, hγα, a, haγ, hadj⟩
      exact ⟨a, haγ.trans hγα, hadj⟩
  have hY_card : ∀ α : κ.ord.ToType, Cardinal.lift.{u, v} #(Y α) < Cardinal.lift.{v, u} κ := by
    intro α
    calc Cardinal.lift.{u, v} #(Y α)
        ≤ Cardinal.lift.{v, u} (max #(X α) ℵ₀) :=
          topNeighborImage_card_le_of_countable hcnt (X α)
      _ < Cardinal.lift.{v, u} κ :=
          Cardinal.lift_lt.mpr (max_lt (hX_card α) (Cardinal.aleph_one_le_iff.mp hκ₁))
  let S : Set κ.ord.ToType :=
    {α : κ.ord.ToType | ∃ β : κ.ord.ToType, α < β ∧
      ¬ IsMatchable (G.induce (X β \ X α) (Y α)ᶜ)}
  have hS_notStat : ¬ IsStationary S := by
    intro hS_stat
    let β_f : κ.ord.ToType → κ.ord.ToType := fun α ↦
      if h : α ∈ S then h.choose else α
    have hHind : ∀ α ∈ S, ∃ (W' : Set ↑(X (β_f α) \ X α))
        (M' : Set (↑(X (β_f α) \ X α) × ↑(Y α)ᶜ)),
        IsHindrance (G.induce (X (β_f α) \ X α) (Y α)ᶜ) W' M' := by
      intro α hα
      have hβeq : β_f α = hα.choose := by simp [β_f, hα]
      have hnotM : ¬ IsMatchable (G.induce (X (β_f α) \ X α) (Y α)ᶜ) := by
        rw [hβeq]
        exact hα.choose_spec.2
      have hcard_diff : #((X (β_f α) \ X α : Set A)) < κ :=
        (Cardinal.mk_le_mk_of_subset sdiff_subset).trans_lt (hX_card (β_f α))
      have hnotHF : ¬ IsHindranceFree (G.induce (X (β_f α) \ X α) (Y α)ᶜ) := fun hHF' ↦
        hnotM (hIH _ _ _ hcard_diff (countable_topNeighborSet_induce hcnt _ _) hHF')
      exact (isHindered_def _).mp ((isHindered_iff_not_isHindranceFree _).mpr hnotHF)
    let W_f : κ.ord.ToType → Set A := fun α ↦
      if h : α ∈ S then Subtype.val '' (hHind α h).choose else ∅
    let M_f : κ.ord.ToType → Set (A × B) := fun α ↦
      if h : α ∈ S then Prod.map Subtype.val Subtype.val '' (hHind α h).choose_spec.choose else ∅
    have hHind_G : IsHindered G := by
      refine exists_isHindrance_of_stationary_hindrances hκ₁ hκ X Y hX_mono hY_mono hY_cont
        hY_card S hS_stat β_f W_f M_f ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro α hα a ha
        simp only [W_f, hα, ↓reduceDIte] at ha
        rcases ha with ⟨x, _, rfl⟩
        exact x.property
      · intro α hα b hb
        obtain ⟨a, haW, hadj⟩ := mem_topNeighborImage_iff.mp hb
        simp only [W_f, hα, ↓reduceDIte] at haW
        rcases haW with ⟨x, _, rfl⟩
        exact mem_topNeighborImage_iff.mpr ⟨x.val, x.property.1, hadj⟩
      · intro α hα
        simp only [M_f, hα, ↓reduceDIte]
        exact ((isHindrance_def _ _ _).mp
          (hHind α hα).choose_spec.choose_spec).1.isMatching.induce_image
      · intro α hα p hp
        simp only [M_f, W_f, hα, ↓reduceDIte] at hp ⊢
        rcases hp with ⟨⟨x, y⟩, hm, rfl⟩
        exact ⟨x, ((isHindrance_def _ _ _).mp
          (hHind α hα).choose_spec.choose_spec).1.fst_mem hm, rfl⟩
      · intro α hα p hp
        simp only [M_f, hα, ↓reduceDIte] at hp
        rcases hp with ⟨⟨x, y⟩, _, rfl⟩
        exact y.property
      · intro α hα b ⟨hbN, hbnotY⟩
        obtain ⟨a, haW, hadj⟩ := mem_topNeighborImage_iff.mp hbN
        simp only [W_f, hα, ↓reduceDIte] at haW
        rcases haW with ⟨x, hxW, rfl⟩
        have hW := ((isHindrance_def _ _ _).mp (hHind α hα).choose_spec.choose_spec).1
        obtain ⟨x', hx'⟩ := hW.coversBot_neighborImage ⟨b, hbnotY⟩
          (mem_topNeighborImage_iff.mpr ⟨x, hxW, hadj⟩)
        refine ⟨x'.val, ?_⟩
        simp only [M_f, hα, ↓reduceDIte]
        exact ⟨(x', ⟨b, hbnotY⟩), hx', rfl⟩
      · intro α hα
        obtain ⟨x, hxW, hxunc⟩ := ((isHindrance_def _ _ _).mp
          (hHind α hα).choose_spec.choose_spec).2
        refine ⟨x.val, ?_, ?_⟩
        · simp only [W_f, hα, ↓reduceDIte]; exact ⟨x, hxW, rfl⟩
        · rw [mem_topUncovered_iff]
          intro b hb
          simp only [M_f, hα, ↓reduceDIte] at hb
          rcases hb with ⟨⟨x', y'⟩, hm, heq⟩
          simp only [Prod.map_apply, Prod.mk.injEq] at heq
          exact (mem_topUncovered_iff.mp hxunc) y' (Subtype.ext heq.1 ▸ hm)
    exact (isHindered_iff_not_isHindranceFree G).mp hHind_G hHF
  rw [Cardinal.isStationary_iff_compl_notMem_clubFilter hκ₁ hκ] at hS_notStat
  push Not at hS_notStat
  obtain ⟨C, hCS, hCclub⟩ := (Cardinal.mem_clubFilter_iff hκ₁ hκ).mp hS_notStat
  have hC_cof : IsCofinal C := hCclub.isCofinal
  have hC_ne : C.Nonempty := by
    obtain ⟨c, hc, _⟩ := hC_cof (Classical.arbitrary _)
    exact ⟨c, hc⟩
  let γ₀ : κ.ord.ToType := wellFounded_lt.min C hC_ne
  have hγ₀_mem : γ₀ ∈ C := wellFounded_lt.min_mem C hC_ne
  have hnextC_ne : ∀ γ : κ.ord.ToType, {δ ∈ C | γ < δ}.Nonempty := fun γ ↦ by
    obtain ⟨γ', hγ'⟩ := exists_gt γ
    obtain ⟨δ, hδC, hle⟩ := hC_cof γ'
    exact ⟨δ, hδC, hγ'.trans_le hle⟩
  let nextC : κ.ord.ToType → κ.ord.ToType := fun γ ↦
    wellFounded_lt.min {δ ∈ C | γ < δ} (hnextC_ne γ)
  have hnextC_mem : ∀ γ, nextC γ ∈ C := fun γ ↦ (wellFounded_lt.min_mem {δ ∈ C | γ < δ} _).1
  have hnextC_gt : ∀ γ, γ < nextC γ := fun γ ↦ (wellFounded_lt.min_mem {δ ∈ C | γ < δ} _).2
  have hnextC_min : ∀ γ δ, δ ∈ C → γ < δ → nextC γ ≤ δ := fun γ δ hδ hlt ↦
    le_of_not_gt fun h ↦ wellFounded_lt.not_lt_min {δ ∈ C | γ < δ} ⟨hδ, hlt⟩ h
  have hM₀_ex : IsMatchable (G.induce (X γ₀) (Y γ₀)) :=
    hIH _ _ _ (hX_card γ₀) (countable_topNeighborSet_induce hcnt _ _)
      (isHindranceFree_induce_left hHF (X γ₀))
  obtain ⟨M₀_sub, hM₀_sub, hcov₀_sub⟩ := (isMatchable_def _).mp hM₀_ex
  let M₀ : Set (A × B) := Prod.map Subtype.val Subtype.val '' M₀_sub
  have hM₀ : G.IsMatching M₀ := hM₀_sub.induce_image
  have hM_slice : ∀ γ ∈ C, ∃ M_γ : Set (A × B), G.IsMatching M_γ ∧
      (∀ p ∈ M_γ, p.fst ∈ X (nextC γ) \ X γ ∧ p.snd ∈ Y (nextC γ) \ Y γ) ∧
      BipartiteGraph.CoversTop M_γ (X (nextC γ) \ X γ) := by
    intro γ hγC
    have hnotS : γ ∉ S := hCS hγC
    have hmatch : IsMatchable (G.induce (X (nextC γ) \ X γ) (Y γ)ᶜ) := by
      by_contra hnot
      exact hnotS ⟨nextC γ, hnextC_gt γ, hnot⟩
    obtain ⟨Ms, hMs, hcovs⟩ := (isMatchable_def _).mp hmatch
    refine ⟨Prod.map Subtype.val Subtype.val '' Ms, hMs.induce_image, ?_, ?_⟩
    · rintro _ ⟨⟨a, b⟩, hm, rfl⟩
      exact ⟨a.property,
        mem_topNeighborImage_iff.mpr ⟨a.val, a.property.1, hMs.adj hm⟩, b.property⟩
    · intro a ha
      obtain ⟨b, hb⟩ := hcovs ⟨a, ha⟩ trivial
      exact ⟨b.val, ⟨(⟨a, ha⟩, b), hb, rfl⟩⟩
  let M_tot : Set (A × B) := M₀ ∪ ⋃ (γ : κ.ord.ToType) (hγ : γ ∈ C), (hM_slice γ hγ).choose
  have hC_disj : ∀ γ₁ ∈ C, ∀ γ₂ ∈ C, γ₁ < γ₂ → nextC γ₁ ≤ γ₂ := fun _ _ γ₂ h₂ hlt ↦
    hnextC_min _ γ₂ h₂ hlt
  rw [isMatchable_def]
  refine ⟨M_tot, ⟨?_, ?_, ?_⟩, ?_⟩
  · refine union_subset hM₀.subset_edgeSet ?_
    exact iUnion₂_subset fun γ hγ ↦ (hM_slice γ hγ).choose_spec.1.subset_edgeSet
  · intro a b₁ b₂ h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact hM₀.eq_of_left h₁ h₂
    · rcases h₁ with ⟨⟨a₁, _⟩, _, heq₁⟩
      rcases mem_iUnion₂.mp h₂ with ⟨γ₂, hγ₂, hm₂⟩
      simp only [Prod.map_apply, Prod.mk.injEq] at heq₁
      have hle : γ₀ ≤ γ₂ := le_of_not_gt fun hlt ↦ wellFounded_lt.not_lt_min _ hγ₂ hlt
      exact False.elim (((hM_slice γ₂ hγ₂).choose_spec.2.1 _ hm₂).1.2
        (hX_mono hle (heq₁.1 ▸ a₁.property)))
    · rcases h₂ with ⟨⟨a₂, _⟩, _, heq₂⟩
      rcases mem_iUnion₂.mp h₁ with ⟨γ₁, hγ₁, hm₁⟩
      simp only [Prod.map_apply, Prod.mk.injEq] at heq₂
      have hle : γ₀ ≤ γ₁ := le_of_not_gt fun hlt ↦ wellFounded_lt.not_lt_min _ hγ₁ hlt
      exact False.elim (((hM_slice γ₁ hγ₁).choose_spec.2.1 _ hm₁).1.2
        (hX_mono hle (heq₂.1 ▸ a₂.property)))
    · rcases mem_iUnion₂.mp h₁ with ⟨γ₁, hγ₁, hm₁⟩
      rcases mem_iUnion₂.mp h₂ with ⟨γ₂, hγ₂, hm₂⟩
      have hγeq : γ₁ = γ₂ := by
        rcases lt_trichotomy γ₁ γ₂ with hlt | heq | hgt
        · exact False.elim (((hM_slice γ₂ hγ₂).choose_spec.2.1 _ hm₂).1.2
            (hX_mono (hC_disj γ₁ hγ₁ γ₂ hγ₂ hlt)
              ((hM_slice γ₁ hγ₁).choose_spec.2.1 _ hm₁).1.1))
        · exact heq
        · exact False.elim (((hM_slice γ₁ hγ₁).choose_spec.2.1 _ hm₁).1.2
            (hX_mono (hC_disj γ₂ hγ₂ γ₁ hγ₁ hgt)
              ((hM_slice γ₂ hγ₂).choose_spec.2.1 _ hm₂).1.1))
      subst hγeq
      exact (hM_slice γ₁ hγ₁).choose_spec.1.eq_of_left hm₁ hm₂
  · intro a₁ a₂ b h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact hM₀.eq_of_right h₁ h₂
    · rcases h₁ with ⟨⟨_, b₁⟩, _, heq₁⟩
      rcases mem_iUnion₂.mp h₂ with ⟨γ₂, hγ₂, hm₂⟩
      simp only [Prod.map_apply, Prod.mk.injEq] at heq₁
      have hle : γ₀ ≤ γ₂ := le_of_not_gt fun hlt ↦ wellFounded_lt.not_lt_min _ hγ₂ hlt
      exact False.elim (((hM_slice γ₂ hγ₂).choose_spec.2.1 _ hm₂).2.2
        (hY_mono hle (heq₁.2 ▸ b₁.property)))
    · rcases h₂ with ⟨⟨_, b₂⟩, _, heq₂⟩
      rcases mem_iUnion₂.mp h₁ with ⟨γ₁, hγ₁, hm₁⟩
      simp only [Prod.map_apply, Prod.mk.injEq] at heq₂
      have hle : γ₀ ≤ γ₁ := le_of_not_gt fun hlt ↦ wellFounded_lt.not_lt_min _ hγ₁ hlt
      exact False.elim (((hM_slice γ₁ hγ₁).choose_spec.2.1 _ hm₁).2.2
        (hY_mono hle (heq₂.2 ▸ b₂.property)))
    · rcases mem_iUnion₂.mp h₁ with ⟨γ₁, hγ₁, hm₁⟩
      rcases mem_iUnion₂.mp h₂ with ⟨γ₂, hγ₂, hm₂⟩
      have hγeq : γ₁ = γ₂ := by
        rcases lt_trichotomy γ₁ γ₂ with hlt | heq | hgt
        · exact False.elim (((hM_slice γ₂ hγ₂).choose_spec.2.1 _ hm₂).2.2
            (hY_mono (hC_disj γ₁ hγ₁ γ₂ hγ₂ hlt)
              ((hM_slice γ₁ hγ₁).choose_spec.2.1 _ hm₁).2.1))
        · exact heq
        · exact False.elim (((hM_slice γ₁ hγ₁).choose_spec.2.1 _ hm₁).2.2
            (hY_mono (hC_disj γ₂ hγ₂ γ₁ hγ₁ hgt)
              ((hM_slice γ₂ hγ₂).choose_spec.2.1 _ hm₂).2.1))
      subst hγeq
      exact (hM_slice γ₁ hγ₁).choose_spec.1.eq_of_right hm₁ hm₂
  · intro a _
    by_cases ha₀ : e a < γ₀
    · obtain ⟨b, hb⟩ := hcov₀_sub ⟨a, ha₀⟩ trivial
      exact ⟨b.val, Or.inl ⟨(⟨a, ha₀⟩, b), hb, rfl⟩⟩
    · have hle₀ : γ₀ ≤ e a := le_of_not_gt ha₀
      let s : Set κ.ord.ToType := {γ ∈ C | γ ≤ e a}
      have hs_ne : s.Nonempty := ⟨γ₀, hγ₀_mem, hle₀⟩
      let ubs : Set κ.ord.ToType := {u : κ.ord.ToType | ∀ γ ∈ s, γ ≤ u}
      have hs_ub : ubs.Nonempty := ⟨e a, fun _ h ↦ h.2⟩
      let γ_a : κ.ord.ToType := wellFounded_lt.min ubs hs_ub
      have hγ_a_ub : ∀ γ ∈ s, γ ≤ γ_a := wellFounded_lt.min_mem ubs hs_ub
      have hγ_a_lub : IsLUB s γ_a :=
        ⟨hγ_a_ub, fun u hu ↦ le_of_not_gt fun hlt ↦ wellFounded_lt.not_lt_min ubs hu hlt⟩
      have hs_dir : DirectedOn (· ≤ ·) s := fun x hx y hy ↦ by
        rcases le_total x y with h | h
        · exact ⟨y, hy, h, le_rfl⟩
        · exact ⟨x, hx, le_rfl, h⟩
      have hγ_a_mem : γ_a ∈ C :=
        hCclub.dirSupClosed (fun _ (h : _ ∈ s) ↦ h.1) hs_ne hs_dir hγ_a_lub
      have hγ_a_le : γ_a ≤ e a := hγ_a_lub.2 (fun _ h ↦ h.2)
      have ha_lt_next : e a < nextC γ_a := by
        by_contra hnot
        have hle_next : nextC γ_a ≤ e a := le_of_not_gt hnot
        exact (hnextC_gt γ_a).not_ge (hγ_a_ub (nextC γ_a) ⟨hnextC_mem γ_a, hle_next⟩)
      obtain ⟨b, hb⟩ := (hM_slice γ_a hγ_a_mem).choose_spec.2.2 a
        ⟨ha_lt_next, fun hlt ↦ hlt.not_ge hγ_a_le⟩
      exact ⟨b, Or.inr (mem_iUnion₂.mpr ⟨γ_a, hγ_a_mem, hb⟩)⟩

private structure GridStage {A : Type u} {B : Type v} (G : BipartiteGraph A B)
    (ι : Type u) (μ : ι → Cardinal.{u}) where
  X : ι → Set A
  M : ι → Set (A × B)
  X_card : ∀ ξ, #(X ξ) ≤ μ ξ
  X_closed : ∀ ξ, IsMuClosed G (μ ξ) (X ξ)
  M_match : ∀ ξ, G.IsMatching (M ξ)
  M_fst : ∀ ξ, ∀ p ∈ M ξ, p.fst ∈ X ξ
  M_cov : ∀ ξ, BipartiteGraph.CoversTop (M ξ) (X ξ)

private lemma singular_step_of_countable_topNeighborSet {κ : Cardinal.{u}}
    (hκ_gt : ℵ₀ < κ) (hκ_sing : ¬ κ.IsRegular)
    (hIH : ∀ (A' : Type u) (B' : Type v) (H : BipartiteGraph A' B'),
      #A' < κ → (∀ a', (H.topNeighborSet a').Countable) → IsHindranceFree H → IsMatchable H)
    {G : BipartiteGraph A B} (hA : #A = κ)
    (hcnt : ∀ a : A, (G.topNeighborSet a).Countable) (hHF : IsHindranceFree G) :
    IsMatchable G := by
  classical
  have hκinf : ℵ₀ ≤ κ := hκ_gt.le
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType_of_aleph0_le hκinf
  let lam : Cardinal.{u} := κ.ord.cof
  have hlam_lt : lam < κ := by
    by_contra hge
    push Not at hge
    exact hκ_sing ⟨hκinf, hge⟩
  have hlam_inf : ℵ₀ ≤ lam := aleph0_le_cof_ord hκinf
  have hlam_pos : 0 < lam := Cardinal.aleph0_pos.trans_le hlam_inf
  have : Nonempty lam.ord.ToType := nonempty_ord_toType_of_pos hlam_pos
  have : NoMaxOrder lam.ord.ToType := noMaxOrder_ord_toType_of_aleph0_le hlam_inf
  have hcof_eq : Order.cof κ.ord.ToType = lam := Ordinal.cof_toType κ.ord
  obtain ⟨S_cf, hS_cf, hS_card⟩ := Order.exists_cof_eq κ.ord.ToType
  rw [hcof_eq] at hS_card
  have hS_eq : #(lam.ord.ToType) = #S_cf := by rw [mk_ord_toType, hS_card]
  let e_cf : lam.ord.ToType ≃ S_cf := (Cardinal.eq.mp hS_eq).some
  let f₀ : lam.ord.ToType → κ.ord.ToType := fun ξ ↦ (e_cf ξ).val
  have hf₀_cof : ∀ t : κ.ord.ToType, ∃ ξ : lam.ord.ToType, t ≤ f₀ ξ := fun t ↦ by
    obtain ⟨y, hyS, hty⟩ := hS_cf t
    exact ⟨e_cf.symm ⟨y, hyS⟩, by simpa [f₀] using hty⟩
  have hf₀_bdd : ∀ ξ : lam.ord.ToType, {y : κ.ord.ToType | ∀ η ≤ ξ, f₀ η ≤ y}.Nonempty := by
    intro ξ
    by_contra hno
    have hcof_img : IsCofinal (f₀ '' Set.Iic ξ) := by
      intro y
      by_contra hno'
      push Not at hno'
      exact hno ⟨y, fun η hη ↦ (hno' (f₀ η) ⟨η, hη, rfl⟩).le⟩
    have hle : lam ≤ #(f₀ '' Set.Iic ξ) := hcof_eq.symm.le.trans (Order.cof_le hcof_img)
    have hIic : #(Set.Iic ξ) < lam := by
      have hEq : Set.Iic ξ = insert ξ (Set.Iio ξ) := by ext η; simp [le_iff_eq_or_lt]
      rw [hEq]
      have h1 := Cardinal.mk_union_le ({ξ} : Set lam.ord.ToType) (Set.Iio ξ)
      have h2 : #((insert ξ (Set.Iio ξ) : Set lam.ord.ToType)) ≤ 1 + #(Set.Iio ξ) := by
        have hsub : insert ξ (Set.Iio ξ) ⊆ ({ξ} ∪ Set.Iio ξ : Set lam.ord.ToType) := Subset.rfl
        have hle' := (Cardinal.mk_le_mk_of_subset hsub).trans h1
        rwa [Cardinal.mk_singleton] at hle'
      exact h2.trans_lt (Cardinal.add_lt_of_lt hlam_inf (Cardinal.one_lt_aleph0.trans_le hlam_inf)
        (mk_Iio_ord_toType_lt ξ))
    exact (hle.trans Cardinal.mk_image_le).not_gt hIic
  let f : lam.ord.ToType → κ.ord.ToType := fun ξ ↦ wellFounded_lt.min _ (hf₀_bdd ξ)
  have hf_ge : ∀ {η ξ : lam.ord.ToType}, η ≤ ξ → f₀ η ≤ f ξ := fun hηξ ↦
    wellFounded_lt.min_mem _ (hf₀_bdd _) _ hηξ
  have hf_mono : Monotone f := fun _ _ hle ↦
    le_of_not_gt fun hlt ↦ wellFounded_lt.not_lt_min _
      (fun _ hη ↦ hf_ge (hη.trans hle)) hlt
  have hf_cof : ∀ t : κ.ord.ToType, ∃ ξ : lam.ord.ToType, t ≤ f ξ := fun t ↦ by
    obtain ⟨ξ, hξ⟩ := hf₀_cof t
    exact ⟨ξ, hξ.trans (hf_ge le_rfl)⟩
  have heqA : #A = #(κ.ord.ToType) := by rw [hA, mk_ord_toType]
  let eA : A ≃ κ.ord.ToType := (Cardinal.eq.mp heqA).some
  let A_blk : lam.ord.ToType → Set A := fun ξ ↦ {a : A | eA a < f ξ}
  have hA_blk_card : ∀ ξ, #(A_blk ξ) < κ := fun ξ ↦ by
    have h1 : #(A_blk ξ) = #(Set.Iio (f ξ)) := by
      refine Cardinal.mk_congr ⟨fun a ↦ ⟨eA a.val, a.property⟩,
        fun t ↦ ⟨eA.symm t.val, by
          change eA (eA.symm t.val) < f ξ
          rw [eA.apply_symm_apply]
          exact t.property⟩,
        fun a ↦ Subtype.ext (eA.symm_apply_apply a.val),
        fun t ↦ Subtype.ext (eA.apply_symm_apply t.val)⟩
    rw [h1]
    exact mk_Iio_ord_toType_lt (f ξ)
  let μ : lam.ord.ToType → Cardinal.{u} := fun ξ ↦ max lam (max ℵ₀ #(A_blk ξ))
  have hμ_ge_lam : ∀ ξ, lam ≤ μ ξ := fun _ ↦ le_max_left _ _
  have hμ_inf : ∀ ξ, ℵ₀ ≤ μ ξ := fun _ ↦ le_trans (le_max_left _ _) (le_max_right _ _)
  have hμ_ge_A : ∀ ξ, #(A_blk ξ) ≤ μ ξ := fun _ ↦ le_trans (le_max_right _ _) (le_max_right _ _)
  have hμ_lt : ∀ ξ, μ ξ < κ := fun ξ ↦ max_lt hlam_lt (max_lt hκ_gt (hA_blk_card ξ))
  have hμ_mono : Monotone μ := fun _ _ hle ↦
    max_le_max_left lam (max_le_max_left ℵ₀
      (Cardinal.mk_le_mk_of_subset fun _ ha ↦ lt_of_lt_of_le ha (hf_mono hle)))
  have hIH_le : ∀ ξ (A' : Type u) (B' : Type v) (H : BipartiteGraph A' B'),
      #A' ≤ μ ξ → (∀ a', (H.topNeighborSet a').Countable) → IsHindranceFree H → IsMatchable H :=
    fun ξ A' B' H hle ↦ hIH A' B' H (hle.trans_lt (hμ_lt ξ))
  have hinit : ∀ ξ : lam.ord.ToType, ∃ (X₀ : Set A) (M₀ : Set (A × B)),
      A_blk ξ ⊆ X₀ ∧ #X₀ ≤ μ ξ ∧ IsMuClosed G (μ ξ) X₀ ∧
        G.IsMatching M₀ ∧ (∀ p ∈ M₀, p.fst ∈ X₀) ∧ BipartiteGraph.CoversTop M₀ X₀ := by
    intro ξ
    obtain ⟨X₀, hAX₀, hX₀card, hX₀cl⟩ :=
      exists_isMuClosed_of_ih hcnt hHF (hμ_inf ξ) (hIH_le ξ) (A_blk ξ) (hμ_ge_A ξ)
    have hmatch : IsMatchable (G.induce X₀ (topNeighborImage G X₀)) :=
      hIH_le ξ _ _ _ hX₀card (countable_topNeighborSet_induce hcnt _ _)
        (isHindranceFree_induce_left hHF X₀)
    obtain ⟨Ms, hMs, hcovs⟩ := (isMatchable_def _).mp hmatch
    refine ⟨X₀, Prod.map Subtype.val Subtype.val '' Ms, hAX₀, hX₀card, hX₀cl, hMs.induce_image,
      ?_, ?_⟩
    · rintro _ ⟨⟨a, _⟩, _, rfl⟩; exact a.property
    · intro a ha
      obtain ⟨b, hb⟩ := hcovs ⟨a, ha⟩ trivial
      exact ⟨b.val, ⟨(⟨a, ha⟩, b), hb, rfl⟩⟩
  let st₀ : GridStage G lam.ord.ToType μ :=
    { X := fun ξ ↦ (hinit ξ).choose
      M := fun ξ ↦ (hinit ξ).choose_spec.choose
      X_card := fun ξ ↦ (hinit ξ).choose_spec.choose_spec.2.1
      X_closed := fun ξ ↦ (hinit ξ).choose_spec.choose_spec.2.2.1
      M_match := fun ξ ↦ (hinit ξ).choose_spec.choose_spec.2.2.2.1
      M_fst := fun ξ ↦ (hinit ξ).choose_spec.choose_spec.2.2.2.2.1
      M_cov := fun ξ ↦ (hinit ξ).choose_spec.choose_spec.2.2.2.2.2 }
  have hstep_grid : ∀ (st : GridStage G lam.ord.ToType μ) (ξ : lam.ord.ToType),
      ∃ (X' : Set A) (M' : Set (A × B)),
        st.X ξ ⊆ X' ∧
        (∀ η < ξ, st.X η ⊆ X') ∧
        (∀ η, ξ < η → ∀ a b, (a, b) ∈ st.M η → b ∈ topNeighborImage G (st.X ξ) → a ∈ X') ∧
        #X' ≤ μ ξ ∧ IsMuClosed G (μ ξ) X' ∧
        st.M ξ ⊆ M' ∧ G.IsMatching M' ∧ (∀ p ∈ M', p.fst ∈ X') ∧
        BipartiteGraph.CoversTop M' X' := by
    intro st ξ
    let S₁ : Set A := ⋃ η : {η : lam.ord.ToType // η ≤ ξ}, st.X η.val
    let S₂ : Set A := ⋃ η : {η : lam.ord.ToType // ξ < η},
      {a : A | ∃ b ∈ topNeighborImage G (st.X ξ), (a, b) ∈ st.M η.val}
    let S_seed : Set A := S₁ ∪ S₂
    have hS₁_card : #S₁ ≤ μ ξ := by
      have hidx : #{η : lam.ord.ToType // η ≤ ξ} ≤ lam :=
        (Cardinal.mk_set_le {η : lam.ord.ToType | η ≤ ξ}).trans (mk_ord_toType lam).le
      calc #S₁ ≤ #{η : lam.ord.ToType // η ≤ ξ} *
            ⨆ η : {η : lam.ord.ToType // η ≤ ξ}, #(st.X η.val) := Cardinal.mk_iUnion_le _
        _ ≤ lam * μ ξ := mul_le_mul' hidx
            (ciSup_le' fun η ↦ (st.X_card η.val).trans (hμ_mono η.property))
        _ ≤ μ ξ * μ ξ := mul_le_mul_left (hμ_ge_lam ξ) _
        _ = μ ξ := Cardinal.mul_eq_self (hμ_inf ξ)
    have hS₂_card : #S₂ ≤ μ ξ := by
      have hidx : #{η : lam.ord.ToType // ξ < η} ≤ lam :=
        (Cardinal.mk_set_le {η : lam.ord.ToType | ξ < η}).trans (mk_ord_toType lam).le
      have hfib : ∀ η : {η : lam.ord.ToType // ξ < η},
          #{a : A | ∃ b ∈ topNeighborImage G (st.X ξ), (a, b) ∈ st.M η.val} ≤ μ ξ := by
        intro η
        let g : ↑{a : A | ∃ b ∈ topNeighborImage G (st.X ξ), (a, b) ∈ st.M η.val} →
            ↑(topNeighborImage G (st.X ξ)) := fun a ↦ ⟨a.property.choose, a.property.choose_spec.1⟩
        have hg_inj : Function.Injective g := by
          intro a₁ a₂ heq
          have hb_eq : a₁.property.choose = a₂.property.choose := congrArg Subtype.val heq
          exact Subtype.ext ((st.M_match η.val).eq_of_right a₁.property.choose_spec.2
            (hb_eq ▸ a₂.property.choose_spec.2))
        have hlift_le : Cardinal.lift.{v, u}
            #{a : A | ∃ b ∈ topNeighborImage G (st.X ξ), (a, b) ∈ st.M η.val} ≤
            Cardinal.lift.{u, v} #(topNeighborImage G (st.X ξ)) :=
          Cardinal.mk_le_of_injective (f := ULift.up.{u, v} ∘ g ∘ ULift.down.{v, u})
            (ULift.up_injective.comp (hg_inj.comp ULift.down_injective))
        have hN_le : Cardinal.lift.{u, v} #(topNeighborImage G (st.X ξ)) ≤
            Cardinal.lift.{v, u} (μ ξ) :=
          (topNeighborImage_card_le_of_countable hcnt (st.X ξ)).trans
            (Cardinal.lift_le.mpr (max_le (st.X_card ξ) (hμ_inf ξ)))
        exact Cardinal.lift_le.mp (hlift_le.trans hN_le)
      calc #S₂ ≤ #{η : lam.ord.ToType // ξ < η} *
            ⨆ η : {η : lam.ord.ToType // ξ < η},
              #{a : A | ∃ b ∈ topNeighborImage G (st.X ξ), (a, b) ∈ st.M η.val} :=
            Cardinal.mk_iUnion_le _
        _ ≤ lam * μ ξ := mul_le_mul' hidx (ciSup_le' hfib)
        _ ≤ μ ξ * μ ξ := mul_le_mul_left (hμ_ge_lam ξ) _
        _ = μ ξ := Cardinal.mul_eq_self (hμ_inf ξ)
    have hseed_card : #S_seed ≤ μ ξ := by
      calc #S_seed ≤ #S₁ + #S₂ := Cardinal.mk_union_le _ _
        _ ≤ μ ξ + μ ξ := add_le_add hS₁_card hS₂_card
        _ = μ ξ := Cardinal.add_eq_self (hμ_inf ξ)
    obtain ⟨X', hseed_sub, hX'_card, hX'_cl⟩ :=
      exists_isMuClosed_of_ih hcnt hHF (hμ_inf ξ) (hIH_le ξ) S_seed hseed_card
    have hX_sub_X' : st.X ξ ⊆ X' :=
      (subset_iUnion (fun η : {η : lam.ord.ToType // η ≤ ξ} ↦ st.X η.val) ⟨ξ, le_rfl⟩).trans
        (subset_union_left.trans hseed_sub)
    have hdiff_match : IsMatchable (G.induce (X' \ st.X ξ) (topNeighborImage G (st.X ξ))ᶜ) :=
      st.X_closed ξ (X' \ st.X ξ) (fun _ h ↦ h.2)
        ((Cardinal.mk_le_mk_of_subset sdiff_subset).trans hX'_card)
    obtain ⟨K_sub, hK_sub, hK_cov⟩ := (isMatchable_def _).mp hdiff_match
    let K : Set (A × B) := Prod.map Subtype.val Subtype.val '' K_sub
    have hK_match : G.IsMatching K := hK_sub.induce_image
    let M' : Set (A × B) := st.M ξ ∪ K
    refine ⟨X', M', hX_sub_X', ?_, ?_, hX'_card, hX'_cl, subset_union_left, ?_, ?_, ?_⟩
    · intro η hη
      exact (subset_iUnion (fun η' : {η' : lam.ord.ToType // η' ≤ ξ} ↦ st.X η'.val)
        ⟨η, hη.le⟩).trans (subset_union_left.trans hseed_sub)
    · intro η hη a b hab hbN
      exact hseed_sub (Or.inr (mem_iUnion.mpr ⟨⟨η, hη⟩, b, hbN, hab⟩))
    · refine ⟨union_subset (st.M_match ξ).subset_edgeSet hK_match.subset_edgeSet, ?_, ?_⟩
      · intro a b₁ b₂ h₁ h₂
        rcases h₁ with h₁ | ⟨⟨a₁, _⟩, hm₁, heq₁⟩ <;> rcases h₂ with h₂ | ⟨⟨a₂, _⟩, hm₂, heq₂⟩
        · exact (st.M_match ξ).eq_of_left h₁ h₂
        · simp only [Prod.map_apply, Prod.mk.injEq] at heq₂
          exact False.elim (a₂.property.2 (heq₂.1 ▸ st.M_fst ξ (a, b₁) h₁))
        · simp only [Prod.map_apply, Prod.mk.injEq] at heq₁
          exact False.elim (a₁.property.2 (heq₁.1 ▸ st.M_fst ξ (a, b₂) h₂))
        · exact hK_match.eq_of_left ⟨_, hm₁, heq₁⟩ ⟨_, hm₂, heq₂⟩
      · intro a₁ a₂ b h₁ h₂
        rcases h₁ with h₁ | ⟨⟨_, b₁⟩, hm₁, heq₁⟩ <;> rcases h₂ with h₂ | ⟨⟨_, b₂⟩, hm₂, heq₂⟩
        · exact (st.M_match ξ).eq_of_right h₁ h₂
        · simp only [Prod.map_apply, Prod.mk.injEq] at heq₂
          exact False.elim (b₂.property (heq₂.2 ▸ mem_topNeighborImage_iff.mpr
            ⟨a₁, st.M_fst ξ (a₁, b) h₁, (st.M_match ξ).adj h₁⟩))
        · simp only [Prod.map_apply, Prod.mk.injEq] at heq₁
          exact False.elim (b₁.property (heq₁.2 ▸ mem_topNeighborImage_iff.mpr
            ⟨a₂, st.M_fst ξ (a₂, b) h₂, (st.M_match ξ).adj h₂⟩))
        · exact hK_match.eq_of_right ⟨_, hm₁, heq₁⟩ ⟨_, hm₂, heq₂⟩
    · rintro p (hp | ⟨⟨a, _⟩, _, rfl⟩)
      · exact hX_sub_X' (st.M_fst ξ p hp)
      · exact a.property.1
    · intro a haX'
      by_cases ha : a ∈ st.X ξ
      · obtain ⟨b, hb⟩ := st.M_cov ξ a ha
        exact ⟨b, Or.inl hb⟩
      · obtain ⟨b, hb⟩ := hK_cov ⟨a, haX', ha⟩ trivial
        exact ⟨b.val, Or.inr ⟨(⟨a, haX', ha⟩, b), hb, rfl⟩⟩
  let grid : ℕ → GridStage G lam.ord.ToType μ := Nat.rec st₀ fun _ st ↦
    { X := fun ξ ↦ (hstep_grid st ξ).choose
      M := fun ξ ↦ (hstep_grid st ξ).choose_spec.choose
      X_card := fun ξ ↦ (hstep_grid st ξ).choose_spec.choose_spec.2.2.2.1
      X_closed := fun ξ ↦ (hstep_grid st ξ).choose_spec.choose_spec.2.2.2.2.1
      M_match := fun ξ ↦ (hstep_grid st ξ).choose_spec.choose_spec.2.2.2.2.2.2.1
      M_fst := fun ξ ↦ (hstep_grid st ξ).choose_spec.choose_spec.2.2.2.2.2.2.2.1
      M_cov := fun ξ ↦ (hstep_grid st ξ).choose_spec.choose_spec.2.2.2.2.2.2.2.2 }
  have hgrid_X_mono : ∀ (ξ : lam.ord.ToType) {n m : ℕ},
      n ≤ m → (grid n).X ξ ⊆ (grid m).X ξ := by
    intro ξ n m hnm
    induction hnm with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans (hstep_grid (grid _) ξ).choose_spec.choose_spec.1
  have hgrid_M_mono : ∀ (ξ : lam.ord.ToType) {n m : ℕ},
      n ≤ m → (grid n).M ξ ⊆ (grid m).M ξ := by
    intro ξ n m hnm
    induction hnm with
    | refl => exact Subset.rfl
    | step _ ih =>
      exact ih.trans (hstep_grid (grid _) ξ).choose_spec.choose_spec.2.2.2.2.2.1
  let Z : lam.ord.ToType → Set A := fun ξ ↦ ⋃ n : ℕ, (grid n).X ξ
  let M_lim : lam.ord.ToType → Set (A × B) := fun ξ ↦ ⋃ n : ℕ, (grid n).M ξ
  have hM_lim_match : ∀ ξ, G.IsMatching (M_lim ξ) := by
    intro ξ
    refine ⟨iUnion_subset fun n ↦ ((grid n).M_match ξ).subset_edgeSet, ?_, ?_⟩
    · intro a b₁ b₂ h₁ h₂
      rcases mem_iUnion.mp h₁ with ⟨n₁, h₁⟩
      rcases mem_iUnion.mp h₂ with ⟨n₂, h₂⟩
      exact ((grid (max n₁ n₂)).M_match ξ).eq_of_left
        (hgrid_M_mono ξ (le_max_left n₁ n₂) h₁) (hgrid_M_mono ξ (le_max_right n₁ n₂) h₂)
    · intro a₁ a₂ b h₁ h₂
      rcases mem_iUnion.mp h₁ with ⟨n₁, h₁⟩
      rcases mem_iUnion.mp h₂ with ⟨n₂, h₂⟩
      exact ((grid (max n₁ n₂)).M_match ξ).eq_of_right
        (hgrid_M_mono ξ (le_max_left n₁ n₂) h₁) (hgrid_M_mono ξ (le_max_right n₁ n₂) h₂)
  have hM_lim_cov : ∀ ξ, BipartiteGraph.CoversTop (M_lim ξ) (Z ξ) := fun ξ a ha ↦ by
    rcases mem_iUnion.mp ha with ⟨n, hn⟩
    obtain ⟨b, hb⟩ := (grid n).M_cov ξ a hn
    exact ⟨b, mem_iUnion.mpr ⟨n, hb⟩⟩
  have hbackward : ∀ {η ξ : lam.ord.ToType}, η < ξ → ∀ a b,
      (a, b) ∈ M_lim ξ → b ∈ topNeighborImage G (Z η) → a ∈ Z η := by
    intro η ξ hηξ a b hab hbN
    rcases mem_iUnion.mp hab with ⟨n₁, hn₁⟩
    obtain ⟨a', ha'Z, hadj'⟩ := mem_topNeighborImage_iff.mp hbN
    rcases mem_iUnion.mp ha'Z with ⟨n₂, hn₂⟩
    let n := max n₁ n₂
    have hm : (a, b) ∈ (grid n).M ξ := hgrid_M_mono ξ (le_max_left n₁ n₂) hn₁
    have hbN' : b ∈ topNeighborImage G ((grid n).X η) :=
      mem_topNeighborImage_iff.mpr ⟨a', hgrid_X_mono η (le_max_right n₁ n₂) hn₂, hadj'⟩
    exact mem_iUnion.mpr ⟨n + 1,
      (hstep_grid (grid n) η).choose_spec.choose_spec.2.2.1 ξ hηξ a b hm hbN'⟩
  let Z_tilde : lam.ord.ToType → Set A := fun ξ ↦ Z ξ \ ⋃ η < ξ, Z η
  let M_fin : Set (A × B) := ⋃ ξ : lam.ord.ToType, {p ∈ M_lim ξ | p.fst ∈ Z_tilde ξ}
  rw [isMatchable_def]
  refine ⟨M_fin, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact iUnion_subset fun ξ ↦ (sep_subset (M_lim ξ) _).trans (hM_lim_match ξ).subset_edgeSet
  · intro a b₁ b₂ h₁ h₂
    rcases mem_iUnion.mp h₁ with ⟨ξ₁, hm₁, hZ₁⟩
    rcases mem_iUnion.mp h₂ with ⟨ξ₂, hm₂, hZ₂⟩
    have hξeq : ξ₁ = ξ₂ := by
      rcases lt_trichotomy ξ₁ ξ₂ with hlt | heq | hgt
      · exact False.elim (hZ₂.2 (mem_iUnion₂.mpr ⟨ξ₁, hlt, hZ₁.1⟩))
      · exact heq
      · exact False.elim (hZ₁.2 (mem_iUnion₂.mpr ⟨ξ₂, hgt, hZ₂.1⟩))
    subst hξeq
    exact (hM_lim_match ξ₁).eq_of_left hm₁ hm₂
  · intro a₁ a₂ b h₁ h₂
    rcases mem_iUnion.mp h₁ with ⟨ξ₁, hm₁, hZ₁⟩
    rcases mem_iUnion.mp h₂ with ⟨ξ₂, hm₂, hZ₂⟩
    have hξeq : ξ₁ = ξ₂ := by
      rcases lt_trichotomy ξ₁ ξ₂ with hlt | heq | hgt
      · have hbN : b ∈ topNeighborImage G (Z ξ₁) :=
          mem_topNeighborImage_iff.mpr ⟨a₁, hZ₁.1, (hM_lim_match ξ₁).adj hm₁⟩
        exact False.elim (hZ₂.2 (mem_iUnion₂.mpr ⟨ξ₁, hlt, hbackward hlt a₂ b hm₂ hbN⟩))
      · exact heq
      · have hbN : b ∈ topNeighborImage G (Z ξ₂) :=
          mem_topNeighborImage_iff.mpr ⟨a₂, hZ₂.1, (hM_lim_match ξ₂).adj hm₂⟩
        exact False.elim (hZ₁.2 (mem_iUnion₂.mpr ⟨ξ₂, hgt, hbackward hgt a₁ b hm₁ hbN⟩))
    subst hξeq
    exact (hM_lim_match ξ₁).eq_of_right hm₁ hm₂
  · intro a _
    have hne : {ξ : lam.ord.ToType | a ∈ Z ξ}.Nonempty := by
      obtain ⟨t, ht⟩ := exists_gt (eA a)
      obtain ⟨ξ, hξ⟩ := hf_cof t
      refine ⟨ξ, mem_iUnion.mpr ⟨0, ?_⟩⟩
      exact (hinit ξ).choose_spec.choose_spec.1 (lt_of_lt_of_le ht hξ)
    let ξ₀ : lam.ord.ToType := wellFounded_lt.min {ξ : lam.ord.ToType | a ∈ Z ξ} hne
    have haZ : a ∈ Z ξ₀ := wellFounded_lt.min_mem {ξ : lam.ord.ToType | a ∈ Z ξ} hne
    have haNot : a ∉ ⋃ η < ξ₀, Z η := by
      intro hU
      rcases mem_iUnion₂.mp hU with ⟨η, hη, haη⟩
      exact wellFounded_lt.not_lt_min {ξ : lam.ord.ToType | a ∈ Z ξ} haη hη
    obtain ⟨b, hb⟩ := hM_lim_cov ξ₀ a haZ
    exact ⟨b, mem_iUnion.mpr ⟨ξ₀, hb, haZ, haNot⟩⟩

/-- **Arbitrary-cardinality hindrance-free matchability for countable top degrees** (Aharoni
1984; Diestel Section 8.4): every hindrance-free bipartite graph `G : BipartiteGraph A B` of
arbitrary cardinality in which every top vertex has countable neighborhood is matchable,
unconditionally under standard Lean axioms. -/
theorem IsHindranceFree.isMatchable_of_countable_topNeighborSet {G : BipartiteGraph A B}
    (hcnt : ∀ a : A, (G.topNeighborSet a).Countable) (hHF : IsHindranceFree G) :
    IsMatchable G := by
  have hmain : ∀ κ : Cardinal.{u},
      ∀ (A' : Type u) (B' : Type v) (H : BipartiteGraph A' B'),
        #A' = κ → (∀ a', (H.topNeighborSet a').Countable) → IsHindranceFree H →
          IsMatchable H := by
    intro κ
    refine wellFounded_lt.induction (C := fun κ ↦
      ∀ (A' : Type u) (B' : Type v) (H : BipartiteGraph A' B'),
        #A' = κ → (∀ a', (H.topNeighborSet a').Countable) → IsHindranceFree H →
          IsMatchable H) κ fun κ ih ↦ ?_
    intro A' B' H hcard hcnt' hHF'
    by_cases hle : κ ≤ ℵ₀
    · have : Countable A' := Cardinal.mk_le_aleph0_iff.mp (hcard.le.trans hle)
      exact hHF'.isMatchable_of_countable
    · have hgt : ℵ₀ < κ := lt_of_not_ge hle
      have hIH_lt : ∀ (A'' : Type u) (B'' : Type v) (H' : BipartiteGraph A'' B''),
          #A'' < κ → (∀ a'', (H'.topNeighborSet a'').Countable) →
            IsHindranceFree H' → IsMatchable H' :=
        fun A'' B'' H' hlt ↦ ih (#A'') hlt A'' B'' H' rfl
      by_cases hreg : κ.IsRegular
      · exact regular_step_of_countable_topNeighborSet (Cardinal.aleph_one_le_iff.mpr hgt)
          hreg hIH_lt hcard hcnt' hHF'
      · exact singular_step_of_countable_topNeighborSet hgt hreg hIH_lt hcard hcnt' hHF'
  exact hmain (#A) A B G rfl hcnt hHF

/-- Every wave-free bipartite graph of arbitrary cardinality with countable top neighborhoods is
matchable. -/
theorem IsWaveFree.isMatchable_of_countable_topNeighborSet {G : BipartiteGraph A B}
    (hcnt : ∀ a : A, (G.topNeighborSet a).Countable) (hWF : IsWaveFree G) : IsMatchable G :=
  hWF.isHindranceFree.isMatchable_of_countable_topNeighborSet hcnt

/-- Inadmissibility implies hinderedness for every bipartite graph of arbitrary cardinality with
countable top neighborhoods. -/
theorem IsInadmissible.isHindered_of_countable_topNeighborSet {G : BipartiteGraph A B}
    (hcnt : ∀ a : A, (G.topNeighborSet a).Countable) (hInadm : IsInadmissible G) :
    IsHindered G := by
  rw [isHindered_iff_not_isHindranceFree]
  intro hHF
  exact (isInadmissible_def G).mp hInadm (hHF.isMatchable_of_countable_topNeighborSet hcnt)

/-- **Unconditional `μ`-closure**: in any hindrance-free bipartite graph `G` of arbitrary
cardinality with countable top neighborhoods, every top subset `S₀` of cardinality `≤ μ` (for
infinite `μ`) extends to a `μ`-closed superset `X ⊇ S₀` of cardinality `≤ μ`. -/
theorem IsHindranceFree.exists_isMuClosed_superset_of_countable_topNeighborSet
    {G : BipartiteGraph A B} (hcnt : ∀ a : A, (G.topNeighborSet a).Countable)
    (hHF : IsHindranceFree G) {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    (S₀ : Set A) (hS₀ : #S₀ ≤ μ) :
    ∃ X : Set A, S₀ ⊆ X ∧ #X ≤ μ ∧ IsMuClosed G μ X :=
  exists_isMuClosed_of_ih hcnt hHF hμ
    (fun _ _ _ _ hc hH ↦ hH.isMatchable_of_countable_topNeighborSet hc) S₀ hS₀

/-- **Arbitrary-cardinality wave–matchable decomposition** for countable top degrees: every
bipartite graph `G` of arbitrary cardinality with countable top neighborhoods decomposes into its
unique maximum wave `(maxWaveTop G, M₁)` and a wave-free residual equipped with a top-covering
matching `M₂`. -/
theorem exists_wave_matchable_decomposition_of_countable_topNeighborSet (G : BipartiteGraph A B)
    (hcnt : ∀ a : A, (G.topNeighborSet a).Countable) :
    ∃ (M₁ : Set (A × B))
      (M₂ : Set (↑(maxWaveTop G)ᶜ × ↑(topNeighborImage G (maxWaveTop G))ᶜ)),
      IsWave G (maxWaveTop G) M₁ ∧
      IsWaveFree (G.induce (maxWaveTop G)ᶜ (topNeighborImage G (maxWaveTop G))ᶜ) ∧
      (G.induce (maxWaveTop G)ᶜ (topNeighborImage G (maxWaveTop G))ᶜ).IsMatching M₂ ∧
      BipartiteGraph.CoversTop M₂ Set.univ := by
  obtain ⟨w, hmax⟩ := WavePair.exists_maximal G
  have hW_eq : w.topSet = maxWaveTop G := w.topSet_eq_maxWaveTop_of_isMaximal hmax
  have hWF : IsWaveFree w.residualGraph := (WavePair.isMaximal_iff_isWaveFree_residual w).mp hmax
  have hTopEq : w.sepTop = (maxWaveTop G)ᶜ := by rw [← hW_eq, WavePair.topSet_def, compl_compl]
  have hBotEq : w.sepBotᶜ = (topNeighborImage G (maxWaveTop G))ᶜ := by
    rw [w.sepBot_eq_topNeighborImage, hW_eq]
  have hWF' : IsWaveFree (G.induce (maxWaveTop G)ᶜ (topNeighborImage G (maxWaveTop G))ᶜ) := by
    let eTop : ↑w.sepTop ≃ ↑(maxWaveTop G)ᶜ :=
      ⟨fun a ↦ ⟨a.val, hTopEq ▸ a.property⟩, fun a ↦ ⟨a.val, hTopEq.symm ▸ a.property⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    let eBot : ↑(w.sepBotᶜ) ≃ ↑(topNeighborImage G (maxWaveTop G))ᶜ :=
      ⟨fun b ↦ ⟨b.val, hBotEq ▸ b.property⟩, fun b ↦ ⟨b.val, hBotEq.symm ▸ b.property⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact hWF.of_iso { topEquiv := eTop, botEquiv := eBot, map_rel_iff' := Iff.rfl }
  obtain ⟨M₂, hM₂, hcov₂⟩ := (isMatchable_def _).mp
    (hWF'.isMatchable_of_countable_topNeighborSet (countable_topNeighborSet_induce hcnt _ _))
  exact ⟨w.matching, M₂, hW_eq ▸ w.isWave, hWF', hM₂, hcov₂⟩

/-- **Arbitrary-cardinality infinite König duality (countable top degrees)** (Aharoni 1984;
Diestel Theorem 8.4.2): every bipartite graph `G : BipartiteGraph A B` of arbitrary cardinality in
which every top vertex has countable neighborhood admits an orthogonal matching–cover pair. -/
theorem exists_isOrthogonalPair_of_countable_topNeighborSet (G : BipartiteGraph A B)
    (hcnt : ∀ a : A, (G.topNeighborSet a).Countable) :
    ∃ (M : Set (A × B)) (CA : Set A) (CB : Set B), IsOrthogonalPair G M CA CB := by
  obtain ⟨M₁, M₂, hW, _, hM₂, hcov₂⟩ :=
    exists_wave_matchable_decomposition_of_countable_topNeighborSet G hcnt
  exact ⟨_, _, _, isOrthogonalPair_of_wave_of_residual_matchable hW hM₂ hcov₂⟩

/-- **Arbitrary-cardinality infinite König duality (countable bottom degrees)**: every bipartite
graph `G : BipartiteGraph A B` of arbitrary cardinality in which every bottom vertex has countable
neighborhood admits an orthogonal matching–cover pair. -/
theorem exists_isOrthogonalPair_of_countable_botNeighborSet (G : BipartiteGraph A B)
    (hcnt : ∀ b : B, (G.botNeighborSet b).Countable) :
    ∃ (M : Set (A × B)) (CA : Set A) (CB : Set B), IsOrthogonalPair G M CA CB := by
  have hcnt_swap : ∀ b : B, (G.swap.topNeighborSet b).Countable := hcnt
  obtain ⟨M, CB, CA, hO⟩ := exists_isOrthogonalPair_of_countable_topNeighborSet G.swap hcnt_swap
  have hO' : IsOrthogonalPair G (Prod.swap '' M) CA CB := by
    rw [← isOrthogonalPair_swap_iff]
    simpa [Set.image_image] using hO
  exact ⟨Prod.swap '' M, CA, CB, hO'⟩

private lemma countable_topNeighborSet_coloringToBipartite_false {V : Type u} {G : SimpleGraph V}
    (c : G.Coloring Bool) (hcnt : ∀ v : V, c v = false → (G.neighborSet v).Countable) :
    ∀ a : ↑{v : V | c v = false},
      ((coloringToBipartite c).topNeighborSet a).Countable := by
  intro a
  refine ((hcnt a.val a.property).preimage Subtype.val_injective).mono ?_
  intro b hb
  exact (coloringToBipartite_adj c a b).mp hb

private lemma countable_botNeighborSet_coloringToBipartite_true {V : Type u} {G : SimpleGraph V}
    (c : G.Coloring Bool) (hcnt : ∀ v : V, c v = true → (G.neighborSet v).Countable) :
    ∀ b : ↑{v : V | c v = true},
      ((coloringToBipartite c).botNeighborSet b).Countable := by
  intro b
  refine ((hcnt b.val b.property).preimage Subtype.val_injective).mono ?_
  intro a ha
  exact ((coloringToBipartite_adj c a b).mp ha).symm

/-- **Arbitrary-cardinality infinite König duality on `SimpleGraph` with countable degrees on one
color class** (Aharoni 1984; Diestel Theorem 8.4.2): if a simple graph `G` of arbitrary
cardinality admits a proper `Bool`-coloring `c` such that every vertex of at least one color class
has countable degree in `G`, then `G` admits an orthogonal matching–cover pair `(M, C)`. -/
theorem exists_isOrthogonalPairSimple_of_countable_neighborSet_colorClass {V : Type u}
    {G : SimpleGraph V} (c : G.Coloring Bool)
    (hcnt : (∀ v : V, c v = false → (G.neighborSet v).Countable) ∨
      (∀ v : V, c v = true → (G.neighborSet v).Countable)) :
    ∃ (M : G.Subgraph) (C : Set V), IsOrthogonalPairSimple G M C := by
  rcases hcnt with hfalse | htrue
  · obtain ⟨M, CA, CB, hO⟩ :=
      exists_isOrthogonalPair_of_countable_topNeighborSet (coloringToBipartite c)
        (countable_topNeighborSet_coloringToBipartite_false c hfalse)
    exact exists_isOrthogonalPairSimple_of_coloringToBipartite c hO
  · obtain ⟨M, CA, CB, hO⟩ :=
      exists_isOrthogonalPair_of_countable_botNeighborSet (coloringToBipartite c)
        (countable_botNeighborSet_coloringToBipartite_true c htrue)
    exact exists_isOrthogonalPairSimple_of_coloringToBipartite c hO

/-- Singleton-intersection, bijection, and `vertexCoverNum` duality corollaries on arbitrary
`SimpleGraph V` with countable degrees on one color class. -/
theorem exists_isMatching_vertexCoverNum_eq_of_countable_neighborSet_colorClass {V : Type u}
    {G : SimpleGraph V} (c : G.Coloring Bool)
    (hcnt : (∀ v : V, c v = false → (G.neighborSet v).Countable) ∨
      (∀ v : V, c v = true → (G.neighborSet v).Countable)) :
    ∃ (M : G.Subgraph) (C : Set V),
      M.IsMatching ∧ G.IsVertexCover C ∧ C ⊆ M.verts ∧
        (∀ e ∈ M.edgeSet, ((e : Set V) ∩ C).encard = 1) ∧
        Nonempty (↥C ≃ ↥M.edgeSet) ∧ C.encard = M.edgeSet.encard ∧
        G.vertexCoverNum = M.edgeSet.encard := by
  obtain ⟨M, C, hO⟩ :=
    exists_isOrthogonalPairSimple_of_countable_neighborSet_colorClass c hcnt
  obtain ⟨hM, hC, hCM, _⟩ := (isOrthogonalPairSimple_def G M C).mp hO
  exact ⟨M, C, hM, hC, hCM, hO.singleton_inter_encard, hO.nonempty_equiv, hO.encard_eq,
    hO.vertexCoverNum_eq⟩

end TransfiniteCardinalInduction

/-! ### 2. Private Non-Vacuity Witness -/

section PrivateWitnesses

/-- Uncountable non-vacuity witness: on `V = (ℵ₁ : Cardinal.{0}).ord.ToType` (uncountable of
size `ℵ₁`), the diagonal matching graph has countable (singleton) top neighborhoods and admits an
orthogonal matching–cover pair via `exists_isOrthogonalPair_of_countable_topNeighborSet`. -/
private example :
    let V : Type 0 := (ℵ₁ : Cardinal.{0}).ord.ToType
    let G : BipartiteGraph V V := ⟨{p : V × V | p.fst = p.snd}⟩
    ∃ (M : Set (V × V)) (CA CB : Set V), IsOrthogonalPair G M CA CB := by
  intro V G
  refine exists_isOrthogonalPair_of_countable_topNeighborSet G fun a ↦ ?_
  have hsub : G.topNeighborSet a = {a} := by
    ext b
    rw [BipartiteGraph.mem_topNeighborSet, Set.mem_singleton_iff]
    exact eq_comm
  rw [hsub]
  exact Set.countable_singleton a

/-- Uncountable `ℵ₀`-closure witness: in the diagonal graph on `(ℵ₁ : Cardinal.{0}).ord.ToType`,
every countable subset extends to an `ℵ₀`-closed superset of cardinality `≤ ℵ₀`. -/
private example :
    let V : Type 0 := (ℵ₁ : Cardinal.{0}).ord.ToType
    let G : BipartiteGraph V V := ⟨{p : V × V | p.fst = p.snd}⟩
    ∃ X : Set V, (∅ : Set V) ⊆ X ∧ #X ≤ ℵ₀ ∧ IsMuClosed G ℵ₀ X := by
  intro V G
  have hcnt : ∀ a : V, (G.topNeighborSet a).Countable := fun a ↦ by
    have hsub : G.topNeighborSet a = {a} := by
      ext b
      rw [BipartiteGraph.mem_topNeighborSet, Set.mem_singleton_iff]
      exact eq_comm
    rw [hsub]
    exact Set.countable_singleton a
  have hHF : IsHindranceFree G := by
    rw [isHindranceFree_def]
    rintro W M hH
    obtain ⟨hW, a₀, ha₀W, ha₀unc⟩ := (isHindrance_def G W M).mp hH
    have ha₀N : a₀ ∈ topNeighborImage G W := mem_topNeighborImage_iff.mpr ⟨a₀, ha₀W, rfl⟩
    obtain ⟨x, hx⟩ := hW.coversBot_neighborImage a₀ ha₀N
    have hxa : x = a₀ := hW.isMatching.adj hx
    exact (mem_topUncovered_iff.mp ha₀unc) a₀ (hxa ▸ hx)
  exact hHF.exists_isMuClosed_superset_of_countable_topNeighborSet hcnt le_rfl ∅
    (by simp)

/-- Uncountable `SimpleGraph` König duality witness: on `V ⊕ V` with
`V = (ℵ₁ : Cardinal.{0}).ord.ToType` and matching edges between `Sum.inl v` and `Sum.inr v`,
`exists_isMatching_vertexCoverNum_eq_of_countable_neighborSet_colorClass` produces an orthogonal
matching achieving `G.vertexCoverNum = M.edgeSet.encard`. -/
private example :
    let V : Type 0 := (ℵ₁ : Cardinal.{0}).ord.ToType
    let G : SimpleGraph (V ⊕ V) :=
      { Adj := fun x y ↦
          (∃ v, x = Sum.inl v ∧ y = Sum.inr v) ∨ (∃ v, x = Sum.inr v ∧ y = Sum.inl v)
        symm := ⟨by
          rintro _ _ (⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩)
          · exact Or.inr ⟨v, rfl, rfl⟩
          · exact Or.inl ⟨v, rfl, rfl⟩⟩
        loopless := ⟨fun x h ↦ by rcases h with ⟨v, h1, h2⟩ | ⟨v, h1, h2⟩ <;> simp [h1] at h2⟩ }
    ∃ (M : G.Subgraph) (C : Set (V ⊕ V)),
      M.IsMatching ∧ G.IsVertexCover C ∧ C ⊆ M.verts ∧
        (∀ e ∈ M.edgeSet, ((e : Set (V ⊕ V)) ∩ C).encard = 1) ∧
        Nonempty (↥C ≃ ↥M.edgeSet) ∧ C.encard = M.edgeSet.encard ∧
        G.vertexCoverNum = M.edgeSet.encard := by
  intro V G
  let c : G.Coloring Bool :=
    SimpleGraph.Coloring.mk (fun x ↦ match x with | Sum.inl _ => false | Sum.inr _ => true) (by
      rintro _ _ (⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩) <;> simp)
  refine exists_isMatching_vertexCoverNum_eq_of_countable_neighborSet_colorClass c (Or.inl ?_)
  rintro (v | v) hv
  · have hsub : G.neighborSet (Sum.inl v) = {Sum.inr v} := by
      ext y
      simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff, G]
      constructor
      · rintro (⟨w, h1, rfl⟩ | ⟨w, h1, _⟩)
        · cases h1; rfl
        · cases h1
      · rintro rfl; exact Or.inl ⟨v, rfl, rfl⟩
    rw [hsub]
    exact Set.countable_singleton _
  · exact False.elim (Bool.noConfusion hv)

end PrivateWitnesses

end PaperLib.InfiniteMatching
