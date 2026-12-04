/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Order.SuccPred.Limit
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Regular
public import PaperLib.Combinatorics.SimpleGraph.InfiniteMatching.WaveOrder

import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Arithmetic
import PaperLib.SetTheory.Cardinal.FodorStationary

/-!
# Wave-Free Matchability Equivalence, High-Degree Extensions, and Fodor Hindrance Gluing

This module develops the cardinal-level bridge between infinite König duality and wave-free or
hindrance-free matchability, proves unconditional transfinite greedy matchability and high-degree
reductions for top vertices of large degree, and proves the master Fodor pressing-down
stationary-hindrance gluing theorem on arbitrary regular uncountable cardinals (Aharoni,
*J. London Math. Soc.* (2) **29** (1984), no. 1, 1–12; Diestel, *Graph Theory*, 5th ed.,
Springer, 2017, Theorem 8.4.2), completely under standard Lean axioms.

## Main results

- `PaperLib.InfiniteMatching.IsWaveFree.isMatchable_of_exists_isOrthogonalPair`,
  `PaperLib.InfiniteMatching.exists_isOrthogonalPair_of_wavePair_residual_isMatchable`,
  `PaperLib.InfiniteMatching.forall_exists_isOrthogonalPair_iff_forall_isWaveFree_isMatchable`,
  `PaperLib.InfiniteMatching.forall_isWaveFree_isMatchable_iff_forall_isHindranceFree_isMatchable`:
  cardinal-level equivalences between orthogonal matching–cover pairs, wave-free matchability, and
  hindrance-free matchability.
- `PaperLib.InfiniteMatching.isMatchable_of_card_le_topNeighborSet`,
  `PaperLib.InfiniteMatching.isMatchable_iff_induce_topNeighborSet_le`: unconditional high-degree
  transfinite greedy matchability and degree-truncation reduction.
- `PaperLib.InfiniteMatching.exists_isHindrance_of_stationary_hindrances`: master Fodor
  pressing-down stationary-hindrance gluing theorem on arbitrary regular uncountable cardinals.

## References

- R. Aharoni, *König's duality theorem for infinite bipartite graphs*, J. London Math. Soc. (2)
  29 (1984), no. 1, 1–12, doi:10.1112/jlms/s2-29.1.1.
- R. Aharoni, *Infinite matching theory*, Discrete Math. 95 (1991), 5–22,
  doi:10.1016/0012-365x(91)90327-x.
- R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017,
  Theorem 8.4.2, doi:10.1007/978-3-662-53622-3.
-/

public section

open Cardinal Ordinal Order Set

namespace PaperLib.InfiniteMatching

universe u v

/-! ### 0. Private Transfinite-Recursion and Cardinal Helpers -/

section PrivateHelpers

private noncomputable def wfGreedyChoice {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]
    {B : Type v} (S : ι → Set B) (B₀ : Set B)
    (hstep : ∀ (t : ι) (used : Set B),
      (∃ f : Set.Iio t → B, used = B₀ ∪ Set.range f) → (S t \ used).Nonempty) :
    ι → B :=
  WellFounded.fix wellFounded_lt fun t rec ↦
    (hstep t (B₀ ∪ Set.range fun s : Set.Iio t ↦ rec s.val s.property)
      ⟨fun s ↦ rec s.val s.property, rfl⟩).choose

private lemma wfGreedyChoice_spec {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]
    {B : Type v} (S : ι → Set B) (B₀ : Set B)
    (hstep : ∀ (t : ι) (used : Set B),
      (∃ f : Set.Iio t → B, used = B₀ ∪ Set.range f) → (S t \ used).Nonempty)
    (t : ι) :
    wfGreedyChoice S B₀ hstep t ∈ S t ∧
      wfGreedyChoice S B₀ hstep t ∉ B₀ ∧
      ∀ s < t, wfGreedyChoice S B₀ hstep t ≠ wfGreedyChoice S B₀ hstep s := by
  let f : Set.Iio t → B := fun s ↦ wfGreedyChoice S B₀ hstep s.val
  have heq : wfGreedyChoice S B₀ hstep t = (hstep t (B₀ ∪ Set.range f) ⟨f, rfl⟩).choose :=
    WellFounded.fix_eq _ _ t
  have hspec := (hstep t (B₀ ∪ Set.range f) ⟨f, rfl⟩).choose_spec
  rw [← heq] at hspec
  exact ⟨hspec.1, fun h ↦ hspec.2 (Or.inl h),
    fun s hs hEq ↦ hspec.2 (Or.inr ⟨⟨s, hs⟩, hEq.symm⟩)⟩

private lemma wfGreedyChoice_injective {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]
    {B : Type v} (S : ι → Set B) (B₀ : Set B)
    (hstep : ∀ (t : ι) (used : Set B),
      (∃ f : Set.Iio t → B, used = B₀ ∪ Set.range f) → (S t \ used).Nonempty) :
    Function.Injective (wfGreedyChoice S B₀ hstep) := by
  intro t₁ t₂ hEq
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact False.elim ((wfGreedyChoice_spec S B₀ hstep t₂).2.2 t₁ hlt hEq.symm)
  · rfl
  · exact False.elim ((wfGreedyChoice_spec S B₀ hstep t₁).2.2 t₂ hgt hEq)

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
    Nonempty κ.ord.ToType := by
  exact Cardinal.mk_ne_zero_iff.mp (by rw [mk_ord_toType]; exact hκ.ne')

private lemma isStationary_inter_mem_clubFilter {κ : Cardinal.{u}} (hκ₁ : ℵ₁ ≤ κ)
    (hκ : κ.IsRegular) {S C : Set κ.ord.ToType} (hS : IsStationary S)
    (hC : C ∈ Cardinal.clubFilter κ hκ₁ hκ) : IsStationary (S ∩ C) := by
  rw [Cardinal.isStationary_iff_compl_notMem_clubFilter hκ₁ hκ] at hS ⊢
  intro hmem
  apply hS
  have hint : (S ∩ C)ᶜ ∩ C ∈ Cardinal.clubFilter κ hκ₁ hκ :=
    Filter.inter_mem hmem hC
  refine Filter.mem_of_superset hint ?_
  intro x ⟨hxSC, hxC⟩ hxS
  exact hxSC ⟨hxS, hxC⟩

private lemma mk_eq_of_isStationary {κ : Cardinal.{u}} (hκ₁ : ℵ₁ ≤ κ) (hκ : κ.IsRegular)
    {S : Set κ.ord.ToType} (hS : IsStationary S) : #S = κ := by
  apply le_antisymm
  · calc #S ≤ #(κ.ord.ToType) := Cardinal.mk_set_le S
      _ = κ := mk_ord_toType κ
  · by_contra hlt
    push Not at hlt
    have hcof : Order.cof κ.ord.ToType = κ := by
      rw [Ordinal.cof_toType, hκ.cof_ord]
    have hbdd : BddAbove S := by
      by_contra hunbdd
      have hcof_le : Order.cof κ.ord.ToType ≤ #S := by
        have hcf : IsCofinal S := by
          intro x
          by_contra hno
          push Not at hno
          exact hunbdd ⟨x, fun y hy ↦ (hno y hy).le⟩
        exact Order.cof_le hcf
      rw [hcof] at hcof_le
      exact hlt.not_ge hcof_le
    obtain ⟨b, hb⟩ := hbdd
    have hnoMax : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType_of_aleph0_le
      ((Cardinal.aleph_one_le_iff.mp hκ₁).le)
    obtain ⟨b', hbb'⟩ := exists_gt b
    have hdisj : Set.Ici b' ⊆ Sᶜ := fun x hx hxS ↦ (hb hxS).not_gt (hbb'.trans_le hx)
    have hIci : Set.Ici b' ∈ Cardinal.clubFilter κ hκ₁ hκ :=
      (Cardinal.isFineNormal_clubFilter hκ₁ hκ).Ici_mem b'
    exact ((Cardinal.isStationary_iff_compl_notMem_clubFilter hκ₁ hκ).mp hS)
      (Filter.mem_of_superset hIci hdisj)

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
  change Order.IsSuccLimit α
  rw [← Order.isLimitElement_iff_isSuccLimit, Order.isLimitElement_iff]
  exact ⟨⟨a₀, hα_gt⟩, fun γ hγ ↦ ⟨next γ, hnext γ, hα_diag γ hγ⟩⟩

end PrivateHelpers

/-! ### 1. Wave-Free Matchability Equivalence and High-Degree Transfinite Extensions -/

section EquivalenceAndHighDegree

variable {A : Type u} {B : Type v}

/-- If a wave-free bipartite graph `G` admits an orthogonal matching–cover pair `(M, CA, CB)`,
then `CA = Set.univ` and `M` covers all of `A`; in particular, `G` is matchable. -/
theorem IsWaveFree.isMatchable_of_exists_isOrthogonalPair {G : BipartiteGraph A B}
    (hWF : IsWaveFree G) (hO : ∃ (M : Set (A × B)) (CA : Set A) (CB : Set B),
      IsOrthogonalPair G M CA CB) : IsMatchable G := by
  obtain ⟨M, CA, CB, hOrth⟩ := hO
  let W : Set A := CAᶜ
  let MW : Set (A × B) := {p ∈ M | p.fst ∈ W}
  have hWave : IsWave G W MW := by
    rw [isWave_def]
    refine ⟨hOrth.isMatching.mono (sep_subset M _), fun _ hp ↦ hp.2, ?_⟩
    intro b hb
    obtain ⟨a, haW, hadj⟩ := mem_topNeighborImage_iff.mp hb
    have hbCB : b ∈ CB :=
      ((isVertexCover_def G CA CB).mp hOrth.isVertexCover hadj).resolve_left haW
    obtain ⟨a', ha'⟩ := mem_botCovered_iff.mp (hOrth.subset_botCovered hbCB)
    have ha'W : a' ∈ W := fun ha'CA ↦ ((hOrth.mem_left_iff_notMem_right ha').mp ha'CA) hbCB
    exact ⟨a', ha', ha'W⟩
  have hWempty : W = ∅ := (isWaveFree_def G).mp hWF W MW hWave
  have hCAuniv : CA = Set.univ := compl_empty_iff.mp hWempty
  rw [isMatchable_def]
  refine ⟨M, hOrth.isMatching, ?_⟩
  rw [coversTop_iff_subset_topCovered, ← hCAuniv]
  exact hOrth.subset_topCovered

/-- If a separator–matching wave `w` in `G` has matchable residual graph `w.residualGraph`, then
`G` admits an orthogonal matching–cover pair. -/
theorem exists_isOrthogonalPair_of_wavePair_residual_isMatchable {G : BipartiteGraph A B}
    (w : WavePair G) (hres : IsMatchable w.residualGraph) :
    ∃ (M : Set (A × B)) (CA : Set A) (CB : Set B), IsOrthogonalPair G M CA CB := by
  obtain ⟨M₂, hM₂, hcov₂⟩ := (isMatchable_def w.residualGraph).mp hres
  have htop_eq : w.topSetᶜ = w.sepTop := by rw [WavePair.topSet_def, compl_compl]
  have hbot_eq : (topNeighborImage G w.topSet)ᶜ = w.sepBotᶜ :=
    congrArg compl w.sepBot_eq_topNeighborImage.symm
  let eTop : ↑(w.topSetᶜ) ≃ ↑w.sepTop :=
    ⟨fun a ↦ ⟨a.val, htop_eq ▸ a.property⟩, fun a ↦ ⟨a.val, htop_eq.symm ▸ a.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eBot : ↑((topNeighborImage G w.topSet)ᶜ) ≃ ↑(w.sepBotᶜ) :=
    ⟨fun b ↦ ⟨b.val, hbot_eq ▸ b.property⟩, fun b ↦ ⟨b.val, hbot_eq.symm ▸ b.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let M₂' : Set (↑(w.topSetᶜ) × ↑((topNeighborImage G w.topSet)ᶜ)) :=
    Prod.map eTop.symm eBot.symm '' M₂
  have hM₂' : (G.induce w.topSetᶜ (topNeighborImage G w.topSet)ᶜ).IsMatching M₂' := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨⟨a, b⟩, hm, rfl⟩
      exact (BipartiteGraph.mem_edgeSet_iff _ _ _).mpr (hM₂.adj hm)
    · rintro a b₁ b₂ ⟨⟨a₁, b₁'⟩, hm₁, heq₁⟩ ⟨⟨a₂, b₂'⟩, hm₂, heq₂⟩
      simp only [Prod.map_apply, Prod.mk.injEq] at heq₁ heq₂
      have haeq : a₁ = a₂ := eTop.symm.injective (heq₁.1.trans heq₂.1.symm)
      rw [← heq₁.2, ← heq₂.2, hM₂.eq_of_left hm₁ (haeq ▸ hm₂)]
    · rintro a₁ a₂ b ⟨⟨a₁', b₁⟩, hm₁, heq₁⟩ ⟨⟨a₂', b₂⟩, hm₂, heq₂⟩
      simp only [Prod.map_apply, Prod.mk.injEq] at heq₁ heq₂
      have hbeq : b₁ = b₂ := eBot.symm.injective (heq₁.2.trans heq₂.2.symm)
      rw [← heq₁.1, ← heq₂.1, hM₂.eq_of_right hm₁ (hbeq ▸ hm₂)]
  have hcov₂' : BipartiteGraph.CoversTop M₂' Set.univ := by
    intro a _
    obtain ⟨b, hb⟩ := hcov₂ (eTop a) trivial
    exact ⟨eBot.symm b, ⟨(eTop a, b), hb, by simp⟩⟩
  exact ⟨_, _, _, isOrthogonalPair_of_wave_of_residual_matchable w.isWave hM₂' hcov₂'⟩

/-- **Cardinal-level equivalence between König duality and wave-free matchability**: at any
cardinal bound `κ`, every bipartite graph with `#A ≤ κ` admits an orthogonal pair if and only if
every wave-free bipartite graph with `#A ≤ κ` is matchable. -/
theorem forall_exists_isOrthogonalPair_iff_forall_isWaveFree_isMatchable (κ : Cardinal.{u}) :
    (∀ (A : Type u) (B : Type v) (G : BipartiteGraph A B), #A ≤ κ →
      ∃ (M : Set (A × B)) (CA : Set A) (CB : Set B), IsOrthogonalPair G M CA CB) ↔
    (∀ (A : Type u) (B : Type v) (G : BipartiteGraph A B), #A ≤ κ →
      IsWaveFree G → IsMatchable G) := by
  constructor
  · intro hK A B G hcard hWF
    exact hWF.isMatchable_of_exists_isOrthogonalPair (hK A B G hcard)
  · intro hM A B G hcard
    obtain ⟨w, hmax⟩ := WavePair.exists_maximal G
    have hWF : IsWaveFree w.residualGraph :=
      (WavePair.isMaximal_iff_isWaveFree_residual w).mp hmax
    have hcard_res : #(↑w.sepTop) ≤ κ := (Cardinal.mk_set_le w.sepTop).trans hcard
    exact exists_isOrthogonalPair_of_wavePair_residual_isMatchable w
      (hM _ _ w.residualGraph hcard_res hWF)

/-- **Cardinal-level equivalence between wave-free and hindrance-free matchability**: at any
cardinal bound `κ`, every wave-free bipartite graph with `#A ≤ κ` is matchable if and only if
every hindrance-free bipartite graph with `#A ≤ κ` is matchable. -/
theorem forall_isWaveFree_isMatchable_iff_forall_isHindranceFree_isMatchable (κ : Cardinal.{u}) :
    (∀ (A : Type u) (B : Type v) (G : BipartiteGraph A B), #A ≤ κ →
      IsWaveFree G → IsMatchable G) ↔
    (∀ (A : Type u) (B : Type v) (G : BipartiteGraph A B), #A ≤ κ →
      IsHindranceFree G → IsMatchable G) := by
  constructor
  · intro hWF A B G hcard hHF
    obtain ⟨W, M₁, hW, hWFres⟩ := exists_maximal_wave_decomposition G
    have hcard_res : #(↑(Wᶜ)) ≤ κ := (Cardinal.mk_set_le Wᶜ).trans hcard
    obtain ⟨M₂, hM₂, hcov₂⟩ := (isMatchable_def _).mp (hWF _ _ _ hcard_res hWFres)
    have hBW : IsBalancedWave G W M₁ := hHF.isBalancedWave_of_isWave hW
    have hOrth := isOrthogonalPair_of_wave_of_residual_matchable hW hM₂ hcov₂
    rw [isMatchable_def]
    refine ⟨M₁ ∪ Prod.map Subtype.val Subtype.val '' M₂, hOrth.isMatching, ?_⟩
    intro a _
    by_cases ha : a ∈ W
    · obtain ⟨b, hb⟩ := ((isBalancedWave_def G W M₁).mp hBW).2 a ha
      exact ⟨b, Or.inl hb⟩
    · obtain ⟨b, hb⟩ := hcov₂ ⟨a, ha⟩ trivial
      exact ⟨b.val, Or.inr ⟨(⟨a, ha⟩, b), hb, rfl⟩⟩
  · intro hHF A B G hcard hWF
    exact hHF A B G hcard hWF.isHindranceFree

/-- **High-degree transfinite matchability**: if every top vertex `a : A` has neighborhood
cardinality at least `#A`, then `G` is unconditionally matchable. -/
theorem isMatchable_of_card_le_topNeighborSet {G : BipartiteGraph A B}
    (hdeg : ∀ a : A, Cardinal.lift.{v, u} #A ≤ Cardinal.lift.{u, v} #(G.topNeighborSet a)) :
    IsMatchable G := by
  let κ : Cardinal.{u} := #A
  have heq : #A = #(κ.ord.ToType) := (mk_ord_toType κ).symm
  let e : A ≃ κ.ord.ToType := (Cardinal.eq.mp heq).some
  have hstep : ∀ (t : κ.ord.ToType) (used : Set B),
      (∃ f : Set.Iio t → B, used = ∅ ∪ Set.range f) →
        (G.topNeighborSet (e.symm t) \ used).Nonempty := by
    rintro t _ ⟨f, rfl⟩
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hempty
    have h1 : Cardinal.lift.{u, v} #(Set.range f) ≤ Cardinal.lift.{v, u} #(Set.Iio t) :=
      Cardinal.mk_range_le_lift
    have hlt : Cardinal.lift.{u, v} #((∅ ∪ Set.range f : Set B)) < Cardinal.lift.{v, u} κ := by
      rw [empty_union]
      exact h1.trans_lt (Cardinal.lift_lt.mpr (mk_Iio_ord_toType_lt t))
    exact ((Cardinal.lift_le.mpr (Cardinal.mk_le_mk_of_subset hempty)).trans_lt hlt).not_ge
      (hdeg (e.symm t))
  let φ : A → B := fun a ↦ wfGreedyChoice (fun t ↦ G.topNeighborSet (e.symm t)) ∅ hstep (e a)
  have hφ_inj : Function.Injective φ := (wfGreedyChoice_injective _ _ hstep).comp e.injective
  have hφ_adj : ∀ a : A, G.Adj a (φ a) := fun a ↦ by
    have h := (wfGreedyChoice_spec _ _ hstep (e a)).1
    rwa [e.symm_apply_apply] at h
  rw [isMatchable_def]
  refine ⟨Set.range fun a : A ↦ (a, φ a), ⟨?_, ?_, ?_⟩, fun a _ ↦ ⟨φ a, a, rfl⟩⟩
  · rintro _ ⟨a, rfl⟩; exact hφ_adj a
  · rintro _ _ _ ⟨a₁, h₁⟩ ⟨a₂, h₂⟩
    simp only [Prod.mk.injEq] at h₁ h₂
    rw [← h₁.2, ← h₂.2, h₁.1.trans h₂.1.symm]
  · rintro _ _ _ ⟨a₁, h₁⟩ ⟨a₂, h₂⟩
    simp only [Prod.mk.injEq] at h₁ h₂
    rw [← h₁.1, ← h₂.1]
    exact hφ_inj (h₁.2.trans h₂.2.symm)

/-- **High-degree reduction**: for any infinite cardinal `κ ≥ #A`, a bipartite graph `G` is
matchable if and only if its restriction to top vertices of neighborhood cardinality `≤ κ` is
matchable. -/
theorem isMatchable_iff_induce_topNeighborSet_le {G : BipartiteGraph A B} {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hA : #A ≤ κ) :
    IsMatchable G ↔
      IsMatchable (G.induce
        {a : A | Cardinal.lift.{u, v} #(G.topNeighborSet a) ≤ Cardinal.lift.{v, u} κ}
        Set.univ) := by
  let S_le : Set A :=
    {a : A | Cardinal.lift.{u, v} #(G.topNeighborSet a) ≤ Cardinal.lift.{v, u} κ}
  constructor
  · intro hM
    obtain ⟨M, hMatch, hcov⟩ := (isMatchable_def G).mp hM
    rw [isMatchable_def]
    refine ⟨{p : ↑S_le × ↑(Set.univ : Set B) | (p.fst.val, p.snd.val) ∈ M}, ⟨?_, ?_, ?_⟩, ?_⟩
    · rintro ⟨a, b⟩ hp; exact hMatch.adj hp
    · intro a b₁ b₂ h₁ h₂; exact Subtype.ext (hMatch.eq_of_left h₁ h₂)
    · intro a₁ a₂ b h₁ h₂; exact Subtype.ext (hMatch.eq_of_right h₁ h₂)
    · intro a _
      obtain ⟨b, hb⟩ := hcov a.val trivial
      exact ⟨⟨b, trivial⟩, hb⟩
  · intro hMle
    obtain ⟨M₀, hM₀, hcov₀⟩ := (isMatchable_def _).mp hMle
    let M₁ : Set (A × B) := Prod.map Subtype.val Subtype.val '' M₀
    have hM₁ : G.IsMatching M₁ := hM₀.induce_image
    have hM₁_fst : ∀ p ∈ M₁, p.fst ∈ S_le := by
      rintro _ ⟨⟨a, b⟩, _, rfl⟩; exact a.property
    have hcov₁ : BipartiteGraph.CoversTop M₁ S_le := by
      intro a ha
      obtain ⟨b, hb⟩ := hcov₀ ⟨a, ha⟩ trivial
      exact ⟨b.val, ⟨(⟨a, ha⟩, b), hb, rfl⟩⟩
    let X : Type u := ↑(S_leᶜ)
    have hB₁_le : Cardinal.lift.{u, v} #(botCovered M₁) ≤ Cardinal.lift.{v, u} κ := by
      let f : ↑(botCovered M₁) → A := fun b ↦ (mem_botCovered_iff.mp b.property).choose
      have hf_inj : Function.Injective f := by
        intro b₁ b₂ heq
        have h₁ : (f b₁, b₁.val) ∈ M₁ := (mem_botCovered_iff.mp b₁.property).choose_spec
        have h₂ : (f b₂, b₂.val) ∈ M₁ := (mem_botCovered_iff.mp b₂.property).choose_spec
        exact Subtype.ext (hM₁.eq_of_left h₁ (heq ▸ h₂))
      calc Cardinal.lift.{u, v} #(botCovered M₁)
          ≤ Cardinal.lift.{v, u} #A := Cardinal.mk_le_of_injective
            (f := ULift.up ∘ f ∘ ULift.down)
            (ULift.up_injective.comp (hf_inj.comp ULift.down_injective))
        _ ≤ Cardinal.lift.{v, u} κ := Cardinal.lift_le.mpr hA
    have heqX : #X = #((#X).ord.ToType) := (mk_ord_toType (#X)).symm
    let eX : X ≃ (#X).ord.ToType := (Cardinal.eq.mp heqX).some
    have hstep : ∀ (t : (#X).ord.ToType) (used : Set B),
        (∃ f : Set.Iio t → B, used = botCovered M₁ ∪ Set.range f) →
          (G.topNeighborSet (eX.symm t).val \ used).Nonempty := by
      rintro t _ ⟨f, rfl⟩
      by_contra hempty
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hempty
      have hlt_deg : Cardinal.lift.{v, u} κ <
          Cardinal.lift.{u, v} #(G.topNeighborSet (eX.symm t).val) :=
        lt_of_not_ge (eX.symm t).property
      have hrange : Cardinal.lift.{u, v} #(Set.range f) ≤ Cardinal.lift.{v, u} κ := by
        have h1 : Cardinal.lift.{u, v} #(Set.range f) ≤ Cardinal.lift.{v, u} #(Set.Iio t) :=
          Cardinal.mk_range_le_lift
        have h2 : #(Set.Iio t) ≤ #X := by
          calc #(Set.Iio t) ≤ #((#X).ord.ToType) := Cardinal.mk_set_le (Set.Iio t)
            _ = #X := mk_ord_toType (#X)
        exact h1.trans (Cardinal.lift_le.mpr (h2.trans ((Cardinal.mk_set_le S_leᶜ).trans hA)))
      have hused_le : Cardinal.lift.{u, v} #((botCovered M₁ ∪ Set.range f : Set B)) ≤
          Cardinal.lift.{v, u} κ := by
        have hu := Cardinal.mk_union_le (botCovered M₁) (Set.range f)
        calc Cardinal.lift.{u, v} #((botCovered M₁ ∪ Set.range f : Set B))
            ≤ Cardinal.lift.{u, v} #(botCovered M₁) + Cardinal.lift.{u, v} #(Set.range f) := by
              simpa [Cardinal.lift_add] using Cardinal.lift_le.mpr hu
          _ ≤ Cardinal.lift.{v, u} κ + Cardinal.lift.{v, u} κ := add_le_add hB₁_le hrange
          _ = Cardinal.lift.{v, u} κ :=
              Cardinal.add_eq_self (by simpa using Cardinal.lift_le.{v, u}.mpr hκ)
      exact (hlt_deg.trans_le ((Cardinal.lift_le.mpr (Cardinal.mk_le_mk_of_subset hempty)).trans
        hused_le)).false
    let φ : X → B := fun x ↦
      wfGreedyChoice (fun t ↦ G.topNeighborSet (eX.symm t).val) (botCovered M₁) hstep (eX x)
    have hφ_inj : Function.Injective φ := (wfGreedyChoice_injective _ _ hstep).comp eX.injective
    have hφ_adj : ∀ x : X, G.Adj x.val (φ x) := fun x ↦ by
      have h := (wfGreedyChoice_spec _ _ hstep (eX x)).1
      rwa [eX.symm_apply_apply] at h
    have hφ_notMem : ∀ x : X, φ x ∉ botCovered M₁ := fun x ↦
      (wfGreedyChoice_spec _ _ hstep (eX x)).2.1
    let M₂ : Set (A × B) := Set.range fun x : X ↦ (x.val, φ x)
    rw [isMatchable_def]
    refine ⟨M₁ ∪ M₂, ⟨union_subset hM₁.subset_edgeSet ?_, ?_, ?_⟩, ?_⟩
    · rintro _ ⟨x, rfl⟩; exact hφ_adj x
    · intro a b₁ b₂ h₁ h₂
      rcases h₁ with h₁ | ⟨x₁, hx₁⟩ <;> rcases h₂ with h₂ | ⟨x₂, hx₂⟩
      · exact hM₁.eq_of_left h₁ h₂
      · simp only [Prod.mk.injEq] at hx₂
        exact False.elim (x₂.property (hx₂.1 ▸ hM₁_fst (a, b₁) h₁))
      · simp only [Prod.mk.injEq] at hx₁
        exact False.elim (x₁.property (hx₁.1 ▸ hM₁_fst (a, b₂) h₂))
      · simp only [Prod.mk.injEq] at hx₁ hx₂
        have hxeq : x₁ = x₂ := Subtype.ext (hx₁.1.trans hx₂.1.symm)
        rw [← hx₁.2, ← hx₂.2, hxeq]
    · intro a₁ a₂ b h₁ h₂
      rcases h₁ with h₁ | ⟨x₁, hx₁⟩ <;> rcases h₂ with h₂ | ⟨x₂, hx₂⟩
      · exact hM₁.eq_of_right h₁ h₂
      · simp only [Prod.mk.injEq] at hx₂
        exact False.elim (hφ_notMem x₂ (hx₂.2 ▸ mem_botCovered_iff.mpr ⟨a₁, h₁⟩))
      · simp only [Prod.mk.injEq] at hx₁
        exact False.elim (hφ_notMem x₁ (hx₁.2 ▸ mem_botCovered_iff.mpr ⟨a₂, h₂⟩))
      · simp only [Prod.mk.injEq] at hx₁ hx₂
        have hxeq : x₁ = x₂ := hφ_inj (hx₁.2.trans hx₂.2.symm)
        rw [← hx₁.1, ← hx₂.1, hxeq]
    · intro a _
      by_cases ha : a ∈ S_le
      · obtain ⟨b, hb⟩ := hcov₁ a ha
        exact ⟨b, Or.inl hb⟩
      · exact ⟨φ ⟨a, ha⟩, Or.inr ⟨⟨a, ha⟩, rfl⟩⟩

end EquivalenceAndHighDegree

/-! ### 2. Master Fodor Stationary-Hindrance Gluing Theorem -/

section FodorHindranceGluing

variable {A : Type u} {B : Type v}

/-- **Master Fodor stationary-hindrance gluing theorem**: on any regular uncountable cardinal `θ`,
given a monotone continuous filtration `(X, Y)` with `#(Y α) < θ` and a stationary set `S` of
hindrances `(W α, M α)` supported in `(X (β α) \ X α) × (Y (β α) \ Y α)` covering
`N_G(W α) \ Y α`, the ambient bipartite graph `G` admits a global hindrance `(W*, M*)`. -/
theorem exists_isHindrance_of_stationary_hindrances {G : BipartiteGraph A B}
    {θ : Cardinal.{u}} (hθ₁ : ℵ₁ ≤ θ) (hθ : θ.IsRegular)
    (X : θ.ord.ToType → Set A) (Y : θ.ord.ToType → Set B)
    (hX_mono : Monotone X) (hY_mono : Monotone Y)
    (hY_cont : ∀ α : θ.ord.ToType, Order.IsSuccLimit α → Y α = ⋃ γ < α, Y γ)
    (hY_card : ∀ α : θ.ord.ToType, Cardinal.lift.{u, v} #(Y α) < Cardinal.lift.{v, u} θ)
    (S : Set θ.ord.ToType) (hS : IsStationary S)
    (β : θ.ord.ToType → θ.ord.ToType)
    (W : θ.ord.ToType → Set A) (M : θ.ord.ToType → Set (A × B))
    (hW_sub : ∀ α ∈ S, W α ⊆ X (β α) \ X α)
    (hN_sub : ∀ α ∈ S, topNeighborImage G (W α) ⊆ Y (β α))
    (hM_match : ∀ α ∈ S, G.IsMatching (M α))
    (hM_fst : ∀ α ∈ S, ∀ p ∈ M α, p.fst ∈ W α)
    (hM_snd : ∀ α ∈ S, ∀ p ∈ M α, p.snd ∉ Y α)
    (hM_cov : ∀ α ∈ S, BipartiteGraph.CoversBot (M α) (topNeighborImage G (W α) \ Y α))
    (hM_unc : ∀ α ∈ S, (W α ∩ topUncovered (M α)).Nonempty) :
    IsHindered G := by
  classical
  have hθinf : ℵ₀ ≤ θ := (Cardinal.aleph_one_le_iff.mp hθ₁).le
  have : NoMaxOrder θ.ord.ToType := noMaxOrder_ord_toType_of_aleph0_le hθinf
  -- Step 1: Thin `S` to a stationary subset `S₀` of limit ordinals closed under `β`
  have hIoi_mem : ∀ γ : θ.ord.ToType, Set.Ioi γ ∈ Cardinal.clubFilter θ hθ₁ hθ := fun γ ↦ by
    obtain ⟨γ', hγ'⟩ := exists_gt γ
    exact Filter.mem_of_superset ((Cardinal.isFineNormal_clubFilter hθ₁ hθ).Ici_mem γ')
      (fun _ hx ↦ hγ'.trans_le hx)
  have hCcl : Set.diagInter (fun α ↦ Set.Ioi (β α)) ∈ Cardinal.clubFilter θ hθ₁ hθ :=
    Cardinal.diagInter_mem_clubFilter hθ₁ hθ (fun α ↦ hIoi_mem (β α))
  have hClim : {α : θ.ord.ToType | Order.IsSuccLimit α} ∈ Cardinal.clubFilter θ hθ₁ hθ :=
    isSuccLimit_mem_clubFilter hθ₁ hθ
  let S₀ : Set θ.ord.ToType :=
    S ∩ ({α | Order.IsSuccLimit α} ∩ Set.diagInter (fun α ↦ Set.Ioi (β α)))
  have hS₀ : IsStationary S₀ :=
    isStationary_inter_mem_clubFilter hθ₁ hθ hS (Filter.inter_mem hClim hCcl)
  have hS₀_sub : S₀ ⊆ S := fun _ h ↦ h.1
  have hS₀_lim : ∀ α ∈ S₀, Order.IsSuccLimit α := fun _ h ↦ h.2.1
  have hS₀_sep : ∀ α₁ ∈ S₀, ∀ α₂ ∈ S₀, α₁ < α₂ → β α₁ < α₂ := fun α₁ _ α₂ h₂ hlt ↦ h₂.2.2 α₁ hlt
  -- Step 2: Shrink each `(W α, M α)` to its alternating-reachability hull `(R α, M' α)`
  let a₀ : (α : θ.ord.ToType) → α ∈ S₀ → A := fun α hα ↦ (hM_unc α (hS₀_sub hα)).choose
  have ha₀_mem : ∀ (α : θ.ord.ToType) (hα : α ∈ S₀),
      a₀ α hα ∈ W α ∧ a₀ α hα ∈ topUncovered (M α) :=
    fun α hα ↦ (hM_unc α (hS₀_sub hα)).choose_spec
  let R : θ.ord.ToType → Set A := fun α ↦
    if hα : α ∈ S₀ then {x : A | AltReachTop G (M α) {a₀ α hα} x} else ∅
  let M' : θ.ord.ToType → Set (A × B) := fun α ↦ {p ∈ M α | p.fst ∈ R α}
  have hR_sub_W : ∀ α ∈ S₀, R α ⊆ W α := by
    intro α hα x hx
    simp only [R, hα, ↓reduceDIte, mem_ofPred_eq] at hx
    induction hx with
    | base hxeq => exact (mem_singleton_iff.mp hxeq) ▸ (ha₀_mem α hα).1
    | step _ _ _ hm _ => exact hM_fst α (hS₀_sub hα) _ hm
  have hR_disj : ∀ α₁ ∈ S₀, ∀ α₂ ∈ S₀, α₁ ≠ α₂ → Disjoint (R α₁) (R α₂) := by
    intro α₁ h₁ α₂ h₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hw₁ := hW_sub α₁ (hS₀_sub h₁) (hR_sub_W α₁ h₁ hx₁)
    have hw₂ := hW_sub α₂ (hS₀_sub h₂) (hR_sub_W α₂ h₂ hx₂)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hw₂.2 (hX_mono (hS₀_sep α₁ h₁ α₂ h₂ hlt).le hw₁.1)
    · exact hw₁.2 (hX_mono (hS₀_sep α₂ h₂ α₁ h₁ hgt).le hw₂.1)
  have hM'_match : ∀ α ∈ S₀, G.IsMatching (M' α) := fun α hα ↦
    (hM_match α (hS₀_sub hα)).mono (sep_subset (M α) _)
  have hM'_snd_slice : ∀ α ∈ S₀, ∀ p ∈ M' α, p.snd ∈ Y (β α) \ Y α := fun α hα p hp ↦
    ⟨hN_sub α (hS₀_sub hα) (mem_topNeighborImage_iff.mpr
        ⟨p.fst, hR_sub_W α hα hp.2, (hM_match α (hS₀_sub hα)).adj hp.1⟩),
      hM_snd α (hS₀_sub hα) p hp.1⟩
  have hM'_cov : ∀ α ∈ S₀, BipartiteGraph.CoversBot (M' α) (topNeighborImage G (R α) \ Y α) := by
    intro α hα b ⟨hbN, hbnotY⟩
    obtain ⟨x, hxR, hadj⟩ := mem_topNeighborImage_iff.mp hbN
    have hxReach : AltReachTop G (M α) {a₀ α hα} x := by simpa [R, hα] using hxR
    have hbRB : b ∈ AltReachBot G (M α) {a₀ α hα} := by
      by_cases hxb : (x, b) ∈ M α
      · exact mem_altReachBot_of_altReachTop_of_mem (hM_match α (hS₀_sub hα))
          (fun _ h ↦ (mem_singleton_iff.mp h) ▸ (ha₀_mem α hα).2) hxReach hxb
      · exact mem_altReachBot_iff.mpr ⟨x, hxReach, hadj, hxb⟩
    obtain ⟨x', hx'⟩ := hM_cov α (hS₀_sub hα) b
      ⟨mem_topNeighborImage_iff.mpr ⟨x, hR_sub_W α hα hxR, hadj⟩, hbnotY⟩
    refine ⟨x', hx', ?_⟩
    simp only [R, hα, ↓reduceDIte, mem_ofPred_eq]
    exact altReachTop_of_mem_altReachBot_of_mem hbRB hx'
  have hAug_of_mem : ∀ α ∈ S₀, ∀ b ∈ topNeighborImage G (R α) ∩ Y α,
      ∃ M_aug : Set (A × B), G.IsMatching M_aug ∧ (∀ p ∈ M_aug, p.fst ∈ R α) ∧
        botCovered M_aug = insert b (botCovered (M' α)) := by
    intro α hα b ⟨hbN, hbY⟩
    obtain ⟨x, hxR, hadj⟩ := mem_topNeighborImage_iff.mp hbN
    have hxReach : AltReachTop G (M α) {a₀ α hα} x := by simpa [R, hα] using hxR
    have hb_uncM : b ∈ botUncovered (M α) :=
      mem_botUncovered_iff.mpr fun z hz ↦ hM_snd α (hS₀_sub hα) (z, b) hz hbY
    have hxb_notM : (x, b) ∉ M α := (mem_botUncovered_iff.mp hb_uncM) x
    have hbRB : b ∈ AltReachBot G (M α) {a₀ α hα} :=
      mem_altReachBot_iff.mpr ⟨x, hxReach, hadj, hxb_notM⟩
    obtain ⟨k, aseq, bseq, hP, ha0, hbk, haReach⟩ :=
      exists_isAltPath_of_mem_altReachBot (hM_match α (hS₀_sub hα)) hbRB
    have hP' : IsAltPath G (M' α) k aseq bseq := by
      obtain ⟨hinjA, hinjB, hnonM, hMstep⟩ := (isAltPath_def G (M α) k aseq bseq).mp hP
      rw [isAltPath_def]
      refine ⟨hinjA, hinjB, fun i ↦ ⟨(hnonM i).1, fun hm ↦ (hnonM i).2 hm.1⟩, fun i ↦ ?_⟩
      refine ⟨hMstep i, ?_⟩
      simp only [R, hα, ↓reduceDIte, mem_ofPred_eq]
      exact haReach i.succ
    have hAug' : IsAugPath G (M' α) k aseq bseq := by
      rw [isAugPath_def]
      refine ⟨hP', ?_, ?_⟩
      · rw [mem_singleton_iff.mp ha0, mem_topUncovered_iff]
        intro y hy; exact (mem_topUncovered_iff.mp (ha₀_mem α hα).2) y hy.1
      · rw [hbk, mem_botUncovered_iff]
        intro z hz; exact (mem_botUncovered_iff.mp hb_uncM) z hz.1
    refine ⟨augmentAlongPath (M' α) k aseq bseq, hAug'.isMatching_augmentAlongPath (hM'_match α hα),
      ?_, ?_⟩
    · intro p hp
      rw [augmentAlongPath_eq_diff_union hP'] at hp
      rcases hp with ⟨hp₁, _⟩ | ⟨i, rfl⟩
      · exact hp₁.2
      · simp only [R, hα, ↓reduceDIte, mem_ofPred_eq]
        exact haReach i
    · rw [hAug'.botCovered_augmentAlongPath, hbk]
  -- Step 3: Transfinite low-multiplicity pruning via Fodor's pressing-down lemma
  let B_tot : Set B := ⋃ α : θ.ord.ToType, Y α
  have hB_tot_card : Cardinal.lift.{u, v} #B_tot ≤ Cardinal.lift.{v, u} θ := by
    have h1 := Cardinal.mk_iUnion_le_lift Y
    have hsup : (⨆ α : θ.ord.ToType, Cardinal.lift.{u, v} #(Y α)) ≤ Cardinal.lift.{v, u} θ :=
      ciSup_le' fun α ↦ (hY_card α).le
    calc Cardinal.lift.{u, v} #B_tot
        ≤ Cardinal.lift.{v, u} #(θ.ord.ToType) *
            ⨆ α : θ.ord.ToType, Cardinal.lift.{u, v} #(Y α) := h1
      _ ≤ Cardinal.lift.{v, u} θ * Cardinal.lift.{v, u} θ := by
          rw [mk_ord_toType θ]
          exact mul_le_mul_right hsup _
      _ = Cardinal.lift.{v, u} θ := by
          rw [← Cardinal.lift_mul, Cardinal.mul_eq_self hθinf]
  let Surv : Set B_tot → Set θ.ord.ToType := fun D ↦
    {α ∈ S₀ | ∀ b ∈ D, b.val ∉ topNeighborImage G (R α) ∩ Y α}
  let F : Set B_tot → Set B_tot := fun D ↦
    D ∪ {b : B_tot |
      #{α : θ.ord.ToType | α ∈ Surv D ∧ b.val ∈ topNeighborImage G (R α) ∩ Y α} < θ}
  let θsucc : Cardinal.{u} := Order.succ θ
  let D : θsucc.ord.ToType → Set B_tot :=
    WellFounded.fix wellFounded_lt fun ξ rec ↦ ⋃ η : Set.Iio ξ, F (rec η.val η.property)
  have hD_eq : ∀ ξ : θsucc.ord.ToType, D ξ = ⋃ η : Set.Iio ξ, F (D η.val) :=
    fun ξ ↦ WellFounded.fix_eq _ _ ξ
  have hF_sub_D_of_lt : ∀ {ξ₁ ξ₂ : θsucc.ord.ToType}, ξ₁ < ξ₂ → F (D ξ₁) ⊆ D ξ₂ := by
    intro ξ₁ ξ₂ hlt b hb
    rw [hD_eq]
    exact mem_iUnion.mpr ⟨⟨ξ₁, hlt⟩, hb⟩
  have hex_fix : ∃ ξ : θsucc.ord.ToType, F (D ξ) ⊆ D ξ := by
    by_contra hno
    push Not at hno
    have hstep : ∀ ξ : θsucc.ord.ToType, (F (D ξ) \ D ξ).Nonempty := fun ξ ↦
      Set.sdiff_nonempty.mpr (hno ξ)
    let g : θsucc.ord.ToType → B_tot := fun ξ ↦ (hstep ξ).choose
    have hg_inj : Function.Injective g := by
      intro ξ₁ ξ₂ heq
      rcases lt_trichotomy ξ₁ ξ₂ with hlt | rfl | hgt
      · have hmem : g ξ₁ ∈ F (D ξ₁) := (hstep ξ₁).choose_spec.1
        rw [heq] at hmem
        exact False.elim ((hstep ξ₂).choose_spec.2 (hF_sub_D_of_lt hlt hmem))
      · rfl
      · have hmem : g ξ₂ ∈ F (D ξ₂) := (hstep ξ₂).choose_spec.1
        rw [← heq] at hmem
        exact False.elim ((hstep ξ₁).choose_spec.2 (hF_sub_D_of_lt hgt hmem))
    have hle_card : Cardinal.lift.{v, u} θsucc ≤ Cardinal.lift.{u, v} #B_tot := by
      have h := Cardinal.mk_le_of_injective (f := ULift.up.{u, v} ∘ g ∘ ULift.down.{v, u})
        (ULift.up_injective.comp (hg_inj.comp ULift.down_injective))
      simpa [mk_ord_toType θsucc] using h
    exact (hle_card.trans hB_tot_card).not_gt (Cardinal.lift_lt.mpr (Order.lt_succ θ))
  obtain ⟨ξ_stop, hfix⟩ := hex_fix
  let S_star : Set θ.ord.ToType := Surv (D ξ_stop)
  have hS_star_stat : IsStationary S_star := by
    by_contra hnotStat
    have hdel_stat : IsStationary (S₀ \ S_star) := by
      rw [Cardinal.isStationary_iff_compl_notMem_clubFilter hθ₁ hθ] at hS₀ hnotStat ⊢
      push Not at hnotStat
      intro hmem
      apply hS₀
      refine Filter.mem_of_superset (Filter.inter_mem hmem hnotStat) ?_
      intro α ⟨h1, h2⟩ hαS₀
      exact h1 ⟨hαS₀, h2⟩
    let S_del : Set θ.ord.ToType := S₀ \ S_star
    have hbirth : ∀ α ∈ S_del, ∃ (ξ : θsucc.ord.ToType) (b : B_tot),
        α ∈ Surv (D ξ) ∧ b ∈ F (D ξ) \ D ξ ∧ b.val ∈ topNeighborImage G (R α) ∩ Y α := by
      intro α ⟨hαS₀, hαNot⟩
      have hne : {η : θsucc.ord.ToType | α ∉ Surv (D η)}.Nonempty := ⟨ξ_stop, hαNot⟩
      let η₀ : θsucc.ord.ToType := wellFounded_lt.min _ hne
      have hη₀_mem : α ∉ Surv (D η₀) := wellFounded_lt.min_mem _ hne
      have hex_b : ∃ b ∈ D η₀, b.val ∈ topNeighborImage G (R α) ∩ Y α := by
        by_contra hno
        push Not at hno
        exact hη₀_mem ⟨hαS₀, hno⟩
      obtain ⟨b, hbD, hbR⟩ := hex_b
      rw [hD_eq] at hbD
      rcases mem_iUnion.mp hbD with ⟨⟨ξ, hξη₀⟩, hbF⟩
      have hαSurv : α ∈ Surv (D ξ) := by
        by_contra hnot
        exact wellFounded_lt.not_lt_min _ hnot (Set.mem_Iio.mp hξη₀)
      have hbNotD : b ∉ D ξ := fun h ↦ hαSurv.2 b h hbR
      exact ⟨ξ, b, hαSurv, ⟨hbF, hbNotD⟩, hbR⟩
    have hreg : ∀ α ∈ S_del, ∃ γ < α, ∃ (ξ : θsucc.ord.ToType) (b : B_tot),
        α ∈ Surv (D ξ) ∧ b ∈ F (D ξ) \ D ξ ∧ b.val ∈ topNeighborImage G (R α) ∩ Y α ∧
          b.val ∈ Y γ := by
      intro α hα
      obtain ⟨ξ, b, hSurv, hbF, hbR⟩ := hbirth α hα
      have hbY : b.val ∈ Y α := hbR.2
      rw [hY_cont α (hS₀_lim α hα.1)] at hbY
      rcases mem_iUnion₂.mp hbY with ⟨γ, hγα, hbYγ⟩
      exact ⟨γ, hγα, ξ, b, hSurv, hbF, hbR, hbYγ⟩
    let f_reg : θ.ord.ToType → θ.ord.ToType := fun α ↦
      if hα : α ∈ S_del then (hreg α hα).choose else α
    obtain ⟨γ₀, hfib_stat⟩ :=
      Cardinal.fodor_pressing_down (f := f_reg) hθ₁ hθ hdel_stat fun α hα _ ↦ by
        simp only [f_reg, show α ∈ S_del from hα, ↓reduceDIte]
        exact (hreg α hα).choose_spec.1
    let S_fib : Set θ.ord.ToType := {α ∈ S_del | f_reg α = γ₀}
    have hfib_card : #S_fib = θ := mk_eq_of_isStationary hθ₁ hθ hfib_stat
    let b_wit : S_fib → ↑(Y γ₀) := fun α ↦
      let hspec := (hreg α.val α.property.1).choose_spec.2
      let b : B_tot := hspec.choose_spec.choose
      have hbYγ : b.val ∈ Y γ₀ := by
        have h1 := hspec.choose_spec.choose_spec.2.2.2
        have hf : (hreg α.val α.property.1).choose = γ₀ := by
          simpa [f_reg, α.property.1] using α.property.2
        exact hf ▸ h1
      ⟨b.val, hbYγ⟩
    have hfib_small : ∀ y : ↑(Y γ₀), #(b_wit ⁻¹' {y}) < θ := by
      intro y
      by_cases hne : (b_wit ⁻¹' {y}).Nonempty
      · obtain ⟨α₁, hα₁⟩ := hne
        let ξ₁ : θsucc.ord.ToType := (hreg α₁.val α₁.property.1).choose_spec.2.choose
        let b₁ : B_tot := (hreg α₁.val α₁.property.1).choose_spec.2.choose_spec.choose
        have hb₁_spec := (hreg α₁.val α₁.property.1).choose_spec.2.choose_spec.choose_spec
        have hb₁_val : b₁.val = y.val := congrArg Subtype.val hα₁
        have hb₁_Flt : #{α : θ.ord.ToType | α ∈ Surv (D ξ₁) ∧
            b₁.val ∈ topNeighborImage G (R α) ∩ Y α} < θ :=
          hb₁_spec.2.1.1.resolve_left hb₁_spec.2.1.2
        have hmem_target : ∀ α₂ : ↑(b_wit ⁻¹' {y}),
            α₂.val.val ∈ {α : θ.ord.ToType | α ∈ Surv (D ξ₁) ∧
              b₁.val ∈ topNeighborImage G (R α) ∩ Y α} := by
          intro α₂
          let ξ₂ : θsucc.ord.ToType := (hreg α₂.val.val α₂.val.property.1).choose_spec.2.choose
          let b₂ : B_tot :=
            (hreg α₂.val.val α₂.val.property.1).choose_spec.2.choose_spec.choose
          have hb₂_spec :=
            (hreg α₂.val.val α₂.val.property.1).choose_spec.2.choose_spec.choose_spec
          have hb₂_eq : b₂ = b₁ :=
            Subtype.ext ((congrArg Subtype.val α₂.property).trans hb₁_val.symm)
          have hξ_eq : ξ₂ = ξ₁ := by
            rcases lt_trichotomy ξ₂ ξ₁ with hlt | heq | hgt
            · have hm : b₂ ∈ F (D ξ₂) := hb₂_spec.2.1.1
              rw [hb₂_eq] at hm
              exact False.elim (hb₁_spec.2.1.2 (hF_sub_D_of_lt hlt hm))
            · exact heq
            · have hm : b₁ ∈ F (D ξ₁) := hb₁_spec.2.1.1
              rw [← hb₂_eq] at hm
              exact False.elim (hb₂_spec.2.1.2 (hF_sub_D_of_lt hgt hm))
          have hS₂ : α₂.val.val ∈ Surv (D ξ₂) := hb₂_spec.1
          rw [hξ_eq] at hS₂
          have hR₂ : b₂.val ∈ topNeighborImage G (R α₂.val.val) ∩ Y α₂.val.val := hb₂_spec.2.2.1
          rw [hb₂_eq] at hR₂
          exact ⟨hS₂, hR₂⟩
        have hle_fib : #(b_wit ⁻¹' {y}) ≤
            #{α : θ.ord.ToType | α ∈ Surv (D ξ₁) ∧ b₁.val ∈ topNeighborImage G (R α) ∩ Y α} := by
          refine Cardinal.mk_le_of_injective
            (f := fun x : ↑(b_wit ⁻¹' {y}) ↦ ⟨x.val.val, hmem_target x⟩) ?_
          intro x₁ x₂ h
          exact Subtype.ext (Subtype.ext (Subtype.mk.inj h))
        exact hle_fib.trans_lt hb₁_Flt
      · rw [not_nonempty_iff_eq_empty.mp hne]
        simpa using Cardinal.aleph0_pos.trans_le hθinf
    have hfib_lt : #S_fib < θ := by
      let ψ : ULift.{v, u} S_fib → Σ y : ULift.{u, v} ↑(Y γ₀), ULift.{v, u} ↑(b_wit ⁻¹' {y.down}) :=
        fun α ↦ ⟨ULift.up (b_wit α.down), ULift.up ⟨α.down, rfl⟩⟩
      have hψ_inj : Function.Injective ψ := fun α₁ α₂ h ↦ by
        have h2 : α₁.down = α₂.down :=
          congrArg (fun p : Σ y : ULift.{u, v} ↑(Y γ₀), ULift.{v, u} ↑(b_wit ⁻¹' {y.down}) ↦
            p.2.down.val) h
        exact ULift.ext h2
      have hsum_le : Cardinal.lift.{v, u} #S_fib ≤
          Cardinal.sum (fun y : ULift.{u, v} ↑(Y γ₀) ↦
            Cardinal.lift.{v, u} #(b_wit ⁻¹' {y.down})) := by
        have h1 : Cardinal.lift.{v, u} #S_fib ≤
            #(Σ y : ULift.{u, v} ↑(Y γ₀), ULift.{v, u} ↑(b_wit ⁻¹' {y.down})) := by
          simpa using Cardinal.mk_le_of_injective hψ_inj
        calc Cardinal.lift.{v, u} #S_fib
            ≤ #(Σ y : ULift.{u, v} ↑(Y γ₀), ULift.{v, u} ↑(b_wit ⁻¹' {y.down})) := h1
          _ = Cardinal.sum (fun y : ULift.{u, v} ↑(Y γ₀) ↦
                Cardinal.lift.{v, u} #(b_wit ⁻¹' {y.down})) := by
              rw [Cardinal.mk_sigma]
              simp
      have hlt_lift : Cardinal.lift.{v, u} #S_fib < Cardinal.lift.{v, u} θ :=
        hsum_le.trans_lt (Cardinal.sum_lt_of_isRegular hθ.lift (by simpa using hY_card γ₀)
          (fun y ↦ Cardinal.lift_lt.mpr (hfib_small y.down)))
      exact Cardinal.lift_lt.mp hlt_lift
    exact hfib_lt.ne hfib_card
  -- Step 4: Greedy assignment of `Y_rem` to `S_star \ {α₀}` and global hindrance assembly
  have hS_star_ne : S_star.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have h0 := mk_eq_of_isStationary hθ₁ hθ hS_star_stat
    rw [hempty] at h0
    simp only [Cardinal.mk_eq_zero] at h0
    exact (Cardinal.aleph0_pos.trans_le hθinf).ne h0
  obtain ⟨α₀, hα₀⟩ := hS_star_ne
  let Y_rem : Set B :=
    (⋃ α ∈ S_star, topNeighborImage G (R α) ∩ Y α) \ ⋃ α ∈ S_star, botCovered (M' α)
  have hY_rem_sub : Y_rem ⊆ B_tot := fun b ⟨hb, _⟩ ↦ by
    rcases mem_iUnion₂.mp hb with ⟨α, _, _, hbY⟩
    exact mem_iUnion.mpr ⟨α, hbY⟩
  have hY_rem_card : Cardinal.lift.{u, v} #Y_rem ≤ Cardinal.lift.{v, u} θ :=
    (Cardinal.lift_le.mpr (Cardinal.mk_le_mk_of_subset hY_rem_sub)).trans hB_tot_card
  have hY_rem_emb : Nonempty (↑Y_rem ↪ θ.ord.ToType) := by
    have hle : Cardinal.lift.{u, v} #Y_rem ≤ Cardinal.lift.{v, u} #(θ.ord.ToType) := by
      rwa [mk_ord_toType θ]
    exact Cardinal.lift_mk_le'.mp hle
  let e_rem : ↑Y_rem ↪ θ.ord.ToType := hY_rem_emb.some
  have hHit_card : ∀ b : ↑Y_rem,
      #{α : θ.ord.ToType | α ∈ S_star ∧ α ≠ α₀ ∧ b.val ∈ topNeighborImage G (R α) ∩ Y α} = θ := by
    intro b
    let b' : B_tot := ⟨b.val, hY_rem_sub b.property⟩
    have hb'_notD : b' ∉ D ξ_stop := by
      intro hbD
      rcases mem_iUnion₂.mp b.property.1 with ⟨α, hαS, hbR⟩
      exact hαS.2 b' hbD hbR
    have hge : θ ≤ #{α : θ.ord.ToType | α ∈ S_star ∧ b.val ∈ topNeighborImage G (R α) ∩ Y α} := by
      by_contra hlt
      push Not at hlt
      exact hb'_notD (hfix (Or.inr hlt))
    have hle : #{α : θ.ord.ToType | α ∈ S_star ∧ α ≠ α₀ ∧
        b.val ∈ topNeighborImage G (R α) ∩ Y α} ≤ θ :=
      (Cardinal.mk_set_le _).trans (mk_ord_toType θ).le
    apply le_antisymm hle
    have hunion : {α : θ.ord.ToType | α ∈ S_star ∧ b.val ∈ topNeighborImage G (R α) ∩ Y α} ⊆
        {α : θ.ord.ToType | α ∈ S_star ∧ α ≠ α₀ ∧
          b.val ∈ topNeighborImage G (R α) ∩ Y α} ∪ {α₀} := by
      intro α ⟨h1, h2⟩
      by_cases hα : α = α₀
      · exact Or.inr hα
      · exact Or.inl ⟨h1, hα, h2⟩
    have hle2 := (Cardinal.mk_le_mk_of_subset hunion).trans (Cardinal.mk_union_le _ _)
    rw [Cardinal.mk_singleton] at hle2
    by_contra hlt
    push Not at hlt
    have hsum_lt : #{α : θ.ord.ToType | α ∈ S_star ∧ α ≠ α₀ ∧
        b.val ∈ topNeighborImage G (R α) ∩ Y α} + 1 < θ :=
      Cardinal.add_lt_of_lt hθinf hlt (Cardinal.one_lt_aleph0.trans_le hθinf)
    exact (hge.trans hle2).not_gt hsum_lt
  let targets : θ.ord.ToType → Set θ.ord.ToType := fun t ↦
    if ht : ∃ b : ↑Y_rem, e_rem b = t then
      {α : θ.ord.ToType | α ∈ S_star ∧ α ≠ α₀ ∧
        ht.choose.val ∈ topNeighborImage G (R α) ∩ Y α}
    else {α : θ.ord.ToType | α ≠ α₀}
  have hstep_rem : ∀ (t : θ.ord.ToType) (used : Set θ.ord.ToType),
      (∃ f : Set.Iio t → θ.ord.ToType, used = {α₀} ∪ Set.range f) →
        (targets t \ used).Nonempty := by
    rintro t _ ⟨f, rfl⟩
    have hused_lt : #( ({α₀} ∪ Set.range f : Set θ.ord.ToType) ) < θ := by
      have h1 : #( ({α₀} ∪ Set.range f : Set θ.ord.ToType) ) ≤ 1 + #(Set.Iio t) := by
        calc #( ({α₀} ∪ Set.range f : Set θ.ord.ToType) )
            ≤ #({α₀} : Set θ.ord.ToType) + #(Set.range f) := Cardinal.mk_union_le _ _
          _ ≤ 1 + #(Set.Iio t) := by
              rw [Cardinal.mk_singleton]
              exact add_le_add le_rfl Cardinal.mk_range_le
      exact h1.trans_lt (Cardinal.add_lt_of_lt hθinf (Cardinal.one_lt_aleph0.trans_le hθinf)
        (mk_Iio_ord_toType_lt t))
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hempty
    have htar_card : #(targets t) = θ := by
      dsimp only [targets]
      split_ifs with ht
      · exact hHit_card ht.choose
      · have hun : (Set.univ : Set θ.ord.ToType) ⊆ {α : θ.ord.ToType | α ≠ α₀} ∪ {α₀} := by
          intro α _
          by_cases h : α = α₀
          · exact Or.inr h
          · exact Or.inl h
        apply le_antisymm
        · exact (Cardinal.mk_set_le _).trans (mk_ord_toType θ).le
        · by_contra hlt
          push Not at hlt
          have hle := (Cardinal.mk_le_mk_of_subset hun).trans (Cardinal.mk_union_le _ _)
          rw [Cardinal.mk_univ, mk_ord_toType θ, Cardinal.mk_singleton] at hle
          exact hle.not_gt (Cardinal.add_lt_of_lt hθinf hlt (Cardinal.one_lt_aleph0.trans_le hθinf))
    exact ((Cardinal.mk_le_mk_of_subset hempty).trans_lt hused_lt).ne htar_card
  let assign : θ.ord.ToType → θ.ord.ToType := wfGreedyChoice targets {α₀} hstep_rem
  have hassign_inj : Function.Injective assign := wfGreedyChoice_injective targets {α₀} hstep_rem
  have hassign_spec : ∀ b : ↑Y_rem,
      assign (e_rem b) ∈ S_star ∧ assign (e_rem b) ≠ α₀ ∧
        b.val ∈ topNeighborImage G (R (assign (e_rem b))) ∩ Y (assign (e_rem b)) := by
    intro b
    have hmem := (wfGreedyChoice_spec targets {α₀} hstep_rem (e_rem b)).1
    have hex : ∃ b' : ↑Y_rem, e_rem b' = e_rem b := ⟨b, rfl⟩
    simp only [targets, hex, ↓reduceDIte, mem_ofPred_eq] at hmem
    have hbeq : hex.choose = b := e_rem.injective hex.choose_spec
    rcases hmem with ⟨h1, h2, h3⟩
    rw [hbeq] at h3
    exact ⟨h1, h2, h3⟩
  have hAug_wit : ∀ (α : θ.ord.ToType) (h : ∃ b : ↑Y_rem, assign (e_rem b) = α),
      α ∈ S₀ ∧ h.choose.val ∈ topNeighborImage G (R α) ∩ Y α := by
    intro α h
    have h1 := (hassign_spec h.choose).1.1
    have h2 := (hassign_spec h.choose).2.2
    rw [h.choose_spec] at h1 h2
    exact ⟨h1, h2⟩
  let M_tilde : θ.ord.ToType → Set (A × B) := fun α ↦
    if h : ∃ b : ↑Y_rem, assign (e_rem b) = α then
      (hAug_of_mem α (hAug_wit α h).1 h.choose.val (hAug_wit α h).2).choose
    else M' α
  have hM_tilde_match : ∀ α ∈ S_star, G.IsMatching (M_tilde α) := by
    intro α hα
    dsimp only [M_tilde]
    split_ifs with h
    · exact (hAug_of_mem α (hAug_wit α h).1 h.choose.val (hAug_wit α h).2).choose_spec.1
    · exact hM'_match α hα.1
  have hM_tilde_fst : ∀ α ∈ S_star, ∀ p ∈ M_tilde α, p.fst ∈ R α := by
    intro α hα p hp
    dsimp only [M_tilde] at hp
    split_ifs at hp with h
    · exact (hAug_of_mem α (hAug_wit α h).1 h.choose.val (hAug_wit α h).2).choose_spec.2.1 p hp
    · exact hp.2
  have hM_tilde_bot : ∀ α ∈ S_star,
      botCovered (M_tilde α) =
        if h : ∃ b : ↑Y_rem, assign (e_rem b) = α then
          insert h.choose.val (botCovered (M' α))
        else botCovered (M' α) := by
    intro α _
    dsimp only [M_tilde]
    split_ifs with h
    · exact (hAug_of_mem α (hAug_wit α h).1 h.choose.val (hAug_wit α h).2).choose_spec.2.2
    · rfl
  have hM'_bot_disj : ∀ α₁ ∈ S_star, ∀ α₂ ∈ S_star, α₁ ≠ α₂ →
      Disjoint (botCovered (M' α₁)) (botCovered (M' α₂)) := by
    intro α₁ h₁ α₂ h₂ hne
    rw [Set.disjoint_left]
    intro b hb₁ hb₂
    obtain ⟨a₁, ha₁⟩ := mem_botCovered_iff.mp hb₁
    obtain ⟨a₂, ha₂⟩ := mem_botCovered_iff.mp hb₂
    have hs₁ := hM'_snd_slice α₁ h₁.1 (a₁, b) ha₁
    have hs₂ := hM'_snd_slice α₂ h₂.1 (a₂, b) ha₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hs₂.2 (hY_mono (hS₀_sep α₁ h₁.1 α₂ h₂.1 hlt).le hs₁.1)
    · exact hs₁.2 (hY_mono (hS₀_sep α₂ h₂.1 α₁ h₁.1 hgt).le hs₂.1)
  let W_star : Set A := ⋃ α ∈ S_star, R α
  let M_star : Set (A × B) := ⋃ α ∈ S_star, M_tilde α
  rw [isHindered_def]
  refine ⟨W_star, M_star, (isHindrance_def G W_star M_star).mpr ⟨(isWave_def G W_star M_star).mpr
    ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · exact iUnion₂_subset fun α hα ↦ (hM_tilde_match α hα).subset_edgeSet
  · intro a b₁ b₂ hm₁ hm₂
    rcases mem_iUnion₂.mp hm₁ with ⟨α₁, hα₁, hm₁⟩
    rcases mem_iUnion₂.mp hm₂ with ⟨α₂, hα₂, hm₂⟩
    have hαeq : α₁ = α₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (hR_disj α₁ hα₁.1 α₂ hα₂.1 hne)
        (hM_tilde_fst α₁ hα₁ (a, b₁) hm₁) (hM_tilde_fst α₂ hα₂ (a, b₂) hm₂)
    subst hαeq
    exact (hM_tilde_match α₁ hα₁).eq_of_left hm₁ hm₂
  · intro a₁ a₂ b hm₁ hm₂
    rcases mem_iUnion₂.mp hm₁ with ⟨α₁, hα₁, hm₁⟩
    rcases mem_iUnion₂.mp hm₂ with ⟨α₂, hα₂, hm₂⟩
    have hαeq : α₁ = α₂ := by
      by_contra hne
      have hb₁ : b ∈ botCovered (M_tilde α₁) := mem_botCovered_iff.mpr ⟨a₁, hm₁⟩
      have hb₂ : b ∈ botCovered (M_tilde α₂) := mem_botCovered_iff.mpr ⟨a₂, hm₂⟩
      rw [hM_tilde_bot α₁ hα₁] at hb₁
      rw [hM_tilde_bot α₂ hα₂] at hb₂
      split_ifs at hb₁ with h₁ <;> split_ifs at hb₂ with h₂
      · rcases hb₁ with rfl | hb₁' <;> rcases hb₂ with heqb | hb₂'
        · have heq_b : h₁.choose = h₂.choose := Subtype.ext heqb
          exact hne (h₁.choose_spec.symm.trans (heq_b ▸ h₂.choose_spec))
        · exact h₁.choose.property.2 (mem_iUnion₂.mpr ⟨α₂, hα₂, hb₂'⟩)
        · exact h₂.choose.property.2 (mem_iUnion₂.mpr ⟨α₁, hα₁, heqb ▸ hb₁'⟩)
        · exact Set.disjoint_left.mp (hM'_bot_disj α₁ hα₁ α₂ hα₂ hne) hb₁' hb₂'
      · rcases hb₁ with rfl | hb₁'
        · exact h₁.choose.property.2 (mem_iUnion₂.mpr ⟨α₂, hα₂, hb₂⟩)
        · exact Set.disjoint_left.mp (hM'_bot_disj α₁ hα₁ α₂ hα₂ hne) hb₁' hb₂
      · rcases hb₂ with rfl | hb₂'
        · exact h₂.choose.property.2 (mem_iUnion₂.mpr ⟨α₁, hα₁, hb₁⟩)
        · exact Set.disjoint_left.mp (hM'_bot_disj α₁ hα₁ α₂ hα₂ hne) hb₁ hb₂'
      · exact Set.disjoint_left.mp (hM'_bot_disj α₁ hα₁ α₂ hα₂ hne) hb₁ hb₂
    subst hαeq
    exact (hM_tilde_match α₁ hα₁).eq_of_right hm₁ hm₂
  · intro p hp
    rcases mem_iUnion₂.mp hp with ⟨α, hα, hp'⟩
    exact mem_iUnion₂.mpr ⟨α, hα, hM_tilde_fst α hα p hp'⟩
  · intro b hb
    obtain ⟨a, haW, hadj⟩ := mem_topNeighborImage_iff.mp hb
    rcases mem_iUnion₂.mp haW with ⟨α, hα, haR⟩
    have hbNα : b ∈ topNeighborImage G (R α) := mem_topNeighborImage_iff.mpr ⟨a, haR, hadj⟩
    by_cases hbCov : b ∈ ⋃ α' ∈ S_star, botCovered (M' α')
    · rcases mem_iUnion₂.mp hbCov with ⟨α', hα', hb'⟩
      have hb_tilde : b ∈ botCovered (M_tilde α') := by
        rw [hM_tilde_bot α' hα']
        split_ifs
        · exact Or.inr hb'
        · exact hb'
      obtain ⟨x, hx⟩ := mem_botCovered_iff.mp hb_tilde
      exact ⟨x, mem_iUnion₂.mpr ⟨α', hα', hx⟩⟩
    · have hbY : b ∈ Y α := by
        by_contra hbnotY
        exact hbCov (mem_iUnion₂.mpr
          ⟨α, hα, mem_botCovered_iff.mpr (hM'_cov α hα.1 b ⟨hbNα, hbnotY⟩)⟩)
      have hbRem : b ∈ Y_rem := ⟨mem_iUnion₂.mpr ⟨α, hα, hbNα, hbY⟩, hbCov⟩
      let b_sub : ↑Y_rem := ⟨b, hbRem⟩
      let α_b : θ.ord.ToType := assign (e_rem b_sub)
      have hα_b : α_b ∈ S_star := (hassign_spec b_sub).1
      have hex_b : ∃ b' : ↑Y_rem, assign (e_rem b') = α_b := ⟨b_sub, rfl⟩
      have hb_tilde : b ∈ botCovered (M_tilde α_b) := by
        rw [hM_tilde_bot α_b hα_b]
        simp only [hex_b, ↓reduceDIte]
        have hchoose_eq : hex_b.choose = b_sub :=
          e_rem.injective (hassign_inj hex_b.choose_spec)
        exact Or.inl (congrArg Subtype.val hchoose_eq.symm)
      obtain ⟨x, hx⟩ := mem_botCovered_iff.mp hb_tilde
      exact ⟨x, mem_iUnion₂.mpr ⟨α_b, hα_b, hx⟩⟩
  · refine ⟨a₀ α₀ hα₀.1, mem_iUnion₂.mpr ⟨α₀, hα₀, ?_⟩, ?_⟩
    · simp only [R, hα₀.1, ↓reduceDIte, mem_ofPred_eq]
      exact AltReachTop.base rfl
    · rw [mem_topUncovered_iff]
      intro b hb
      rcases mem_iUnion₂.mp hb with ⟨α, hα, hbm⟩
      have hαeq : α = α₀ := by
        by_contra hne
        have ha₀R : a₀ α₀ hα₀.1 ∈ R α₀ := by
          simp only [R, hα₀.1, ↓reduceDIte, mem_ofPred_eq]; exact AltReachTop.base rfl
        exact Set.disjoint_left.mp (hR_disj α hα.1 α₀ hα₀.1 hne)
          (hM_tilde_fst α hα (a₀ α₀ hα₀.1, b) hbm) ha₀R
      rw [hαeq] at hbm
      have hno_b : ¬ ∃ b' : ↑Y_rem, assign (e_rem b') = α₀ :=
        fun ⟨b', hb'⟩ ↦ (hassign_spec b').2.1 hb'
      dsimp only [M_tilde] at hbm
      simp only [hno_b, ↓reduceDIte] at hbm
      exact (mem_topUncovered_iff.mp (ha₀_mem α₀ hα₀.1).2) b hbm.1

end FodorHindranceGluing

/-! ### 3. Private Non-Vacuity Witness -/

section PrivateWitnesses

/-- Uncountable high-degree witness: `completeGraph (Set ℕ) (Set ℕ)` satisfies the hypotheses of
`isMatchable_of_card_le_topNeighborSet` and is matchable. -/
private example : IsMatchable (BipartiteGraph.completeGraph (Set ℕ) (Set ℕ)) := by
  refine isMatchable_of_card_le_topNeighborSet fun a ↦ ?_
  have hEq : (BipartiteGraph.completeGraph (Set ℕ) (Set ℕ)).topNeighborSet a = Set.univ := by
    ext b; simp [BipartiteGraph.mem_topNeighborSet]
  simp [hEq]

/-- Joint-hypothesis non-vacuity witness for `exists_isHindrance_of_stationary_hindrances` on
`θ = ℵ₁`: for `I := (ℵ₁ : Cardinal.{0}).ord.ToType` with least element `γ₀`, the bipartite graph
`G` on `(I × Bool) × I` connecting `(α, false)` to `α` and `(α, true)` to both `α` and `γ₀` has
stationary hindrances on limit slices `S = {α | Order.IsSuccLimit α}`, so `IsHindered G`. -/
private example :
    let θ : Cardinal.{0} := ℵ₁
    let I : Type 0 := θ.ord.ToType
    have hθ₁ : ℵ₁ ≤ θ := le_rfl
    have hθinf : ℵ₀ ≤ θ := (Cardinal.aleph_one_le_iff.mp hθ₁).le
    have hneI : (Set.univ : Set I).Nonempty := by
      have : Nonempty I := nonempty_ord_toType_of_pos (Cardinal.aleph0_pos.trans_le hθinf)
      exact ⟨Classical.arbitrary I, trivial⟩
    let γ₀ : I := wellFounded_lt.min Set.univ hneI
    let G : BipartiteGraph (I × Bool) I :=
      ⟨{p : (I × Bool) × I | p.2 = p.1.1 ∨ (p.1.2 = true ∧ p.2 = γ₀)}⟩
    IsHindered G := by
  intro θ I hθ₁ hθinf hneI γ₀ G
  have hθ : θ.IsRegular := Cardinal.isRegular_aleph_one
  have : NoMaxOrder I := noMaxOrder_ord_toType_of_aleph0_le hθinf
  have hγ₀_le : ∀ α : I, γ₀ ≤ α := fun α ↦
    le_of_not_gt fun h ↦ wellFounded_lt.not_lt_min Set.univ trivial h
  let X : I → Set (I × Bool) := fun α ↦ {p | p.1 < α}
  let Y : I → Set I := fun α ↦ Set.Iio α
  have hX_mono : Monotone X := fun _ _ h _ hp ↦ lt_of_lt_of_le hp h
  have hY_mono : Monotone Y := fun _ _ h _ hp ↦ lt_of_lt_of_le hp h
  have hY_cont : ∀ α : I, Order.IsSuccLimit α → Y α = ⋃ γ < α, Y γ := by
    intro α hlim
    have hnoMax := (Order.isLimitElement_iff.mp (Order.isLimitElement_iff_isSuccLimit.mpr hlim)).2
    ext β
    simp only [Y, mem_Iio, mem_iUnion, exists_prop]
    constructor
    · intro hβα
      obtain ⟨γ, hβγ, hγα⟩ := hnoMax β hβα
      exact ⟨γ, hγα, hβγ⟩
    · rintro ⟨γ, hγα, hβγ⟩
      exact hβγ.trans hγα
  have hY_card : ∀ α : I, Cardinal.lift.{0, 0} #(Y α) < Cardinal.lift.{0, 0} θ := fun α ↦ by
    simpa using mk_Iio_ord_toType_lt α
  let S : Set I := {α | Order.IsSuccLimit α}
  have hS : IsStationary S := by
    rw [Cardinal.isStationary_iff_compl_notMem_clubFilter hθ₁ hθ]
    intro hmem
    have hempty : (∅ : Set I) ∈ Cardinal.clubFilter θ hθ₁ hθ := by
      have hint := Filter.inter_mem (isSuccLimit_mem_clubFilter hθ₁ hθ) hmem
      rwa [Set.inter_compl_self] at hint
    obtain ⟨C, hCempty, hCclub⟩ := (Cardinal.mem_clubFilter_iff hθ₁ hθ).mp hempty
    obtain ⟨c, hc, _⟩ := hCclub.isCofinal γ₀
    exact hCempty hc
  let β : I → I := fun α ↦ (exists_gt α).choose
  have hβ : ∀ α : I, α < β α := fun α ↦ (exists_gt α).choose_spec
  let W : I → Set (I × Bool) := fun α ↦ {(α, false), (α, true)}
  let M : I → Set ((I × Bool) × I) := fun α ↦ {((α, false), α)}
  refine exists_isHindrance_of_stationary_hindrances hθ₁ hθ X Y hX_mono hY_mono hY_cont hY_card
    S hS β W M ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro α _ p (rfl | rfl) <;> exact ⟨hβ α, lt_irrefl α⟩
  · intro α hα b hb
    obtain ⟨p, hpW, hadj⟩ := mem_topNeighborImage_iff.mp hb
    have hγ₀_lt : γ₀ < α := by
      obtain ⟨⟨δ, hδα⟩, _⟩ :=
        Order.isLimitElement_iff.mp (Order.isLimitElement_iff_isSuccLimit.mpr hα)
      exact (hγ₀_le δ).trans_lt hδα
    rcases hpW with rfl | rfl
    · rcases hadj with h | ⟨hfalse, _⟩
      · change b = α at h; rw [h]; exact hβ α
      · exact Bool.noConfusion hfalse
    · rcases hadj with h | ⟨_, h⟩
      · change b = α at h; rw [h]; exact hβ α
      · change b = γ₀ at h; rw [h]; exact hγ₀_lt.trans (hβ α)
  · intro α _
    refine ⟨?_, ?_, ?_⟩
    · rintro p rfl; exact Or.inl rfl
    · rintro a b₁ b₂ h₁ h₂
      simp only [M, mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
      exact h₁.2.trans h₂.2.symm
    · rintro a₁ a₂ b h₁ h₂
      simp only [M, mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
      exact h₁.1.trans h₂.1.symm
  · rintro α _ p rfl; exact Or.inl rfl
  · rintro α _ p rfl; exact lt_irrefl α
  · intro α hα b ⟨hbN, hbnotY⟩
    obtain ⟨p, hpW, hadj⟩ := mem_topNeighborImage_iff.mp hbN
    have hγ₀_lt : γ₀ < α := by
      obtain ⟨⟨δ, hδα⟩, _⟩ :=
        Order.isLimitElement_iff.mp (Order.isLimitElement_iff_isSuccLimit.mpr hα)
      exact (hγ₀_le δ).trans_lt hδα
    have hbeq : b = α := by
      rcases hpW with rfl | rfl
      · rcases hadj with h | ⟨hfalse, _⟩
        · exact h
        · exact Bool.noConfusion hfalse
      · rcases hadj with h | ⟨_, h⟩
        · exact h
        · change b = γ₀ at h
          exact False.elim (hbnotY (h.symm ▸ hγ₀_lt))
    subst hbeq
    exact ⟨(b, false), rfl⟩
  · intro α _
    refine ⟨(α, true), Or.inr rfl, ?_⟩
    rw [mem_topUncovered_iff]
    intro b hb
    simp only [M, mem_singleton_iff, Prod.mk.injEq] at hb
    exact Bool.noConfusion hb.1.2

end PrivateWitnesses

end PaperLib.InfiniteMatching
