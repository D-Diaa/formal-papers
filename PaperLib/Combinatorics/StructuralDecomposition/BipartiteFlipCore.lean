module

public import PaperLib.Combinatorics.StructuralDecomposition.BipartiteFreezeDivision
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Degenerate Coloring, Alternating Time Ranks, and Star Leaf-Bucketing

This module supplies the combinatorial building blocks for quotient flip-and-star-forest
decompositions of stable ordered bipartite graphs of bounded convex twin-width:

1. **Degenerate coloring and weak `2`-reachability star-forest covers**
   (`exists_properColoring_of_backDeg_lt`,
   `ColoredBipartiteGraph.exists_wcol2_starForest_coloring`).
2. **Time-alternation ranks** (`ColoredBipartiteGraph.exists_alternating_time_ranks`): bounding the
   alternation length of opposite-polarity non-top parts by `(2 * d + 1) * k`.
3. **Star leaf-bucketing** (`ColoredBipartiteGraph.exists_leaf_buckets_left`,
   `ColoredBipartiteGraph.exists_leaf_buckets_right`): partitioning star leaves into `2 * d + 1`
   buckets relative to the center's freeze snapshot so each bucket induces quasi-chain number at
   most `k - 1`.

## Main results

* `PaperLib.SimpleGraph.exists_properColoring_of_backDeg_lt`: greedy `C`-coloring of finite
  ordered relations with backward degree strictly less than `C`.
* `PaperLib.SimpleGraph.ColoredBipartiteGraph.exists_wcol2_starForest_coloring`: weak
  `2`-reachability `C`-coloring yielding induced bipartite star forests whose multi-leaf centers
  strictly precede their leaves.
* `PaperLib.SimpleGraph.ColoredBipartiteGraph.exists_alternating_time_ranks`: bounded alternation
  ranks characterizing birth-time order across opposite-polarity parts.
* `PaperLib.SimpleGraph.ColoredBipartiteGraph.exists_leaf_buckets_left`,
  `PaperLib.SimpleGraph.ColoredBipartiteGraph.exists_leaf_buckets_right`: `(2 * d + 1)`-bucket
  leaf splitting preserving `quasiChainNumber ≤ k - 1`.

## References

* J. Gajarský, M. Pilipczuk, and S. Toruńczyk, "Stable Graphs of Bounded Twin-Width",
  in *Proc. 37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022)*, Article 29,
  2022, pp. 1–12, Main Lemma, `doi:10.1145/3531130.3533345`.
-/

public section

namespace PaperLib.SimpleGraph

open Finset

/-! ### 1. Degenerate Coloring and Weak `2`-Reachability Star-Forest Covers -/

/-- Greedy `C`-coloring of a finite type `α` ordered by an injective map `pos : α → ℕ`: if every
vertex `v` has strictly fewer than `C` earlier neighbors under a symmetric relation `R`, then
there exists `col : α → Fin C` such that `u ≠ v → R u v → col u ≠ col v`. -/
theorem exists_properColoring_of_backDeg_lt {α : Type*} [Fintype α]
    (R : α → α → Prop) [DecidableRel R] (hR_symm : ∀ u v, R u v → R v u) (pos : α → ℕ)
    (hpos_inj : Function.Injective pos) (C : ℕ)
    (hdeg : ∀ v : α, (Finset.univ.filter fun u : α ↦ pos u < pos v ∧ R u v).card < C) :
    ∃ col : α → Fin C, ∀ u v : α, u ≠ v → R u v → col u ≠ col v := by
  classical
  let imgPos := Finset.univ.image pos
  have himg_card : imgPos.card = Fintype.card α := by
    rw [Finset.card_image_of_injective _ hpos_inj, Finset.card_univ]
  let emb : Fin (Fintype.card α) ↪o ℕ := imgPos.orderEmbOfFin himg_card
  let eFun (i : Fin (Fintype.card α)) : α :=
    Classical.choose (Finset.mem_image.mp (imgPos.orderEmbOfFin_mem himg_card i))
  have heFun_pos (i : Fin (Fintype.card α)) : pos (eFun i) = emb i :=
    (Classical.choose_spec (Finset.mem_image.mp (imgPos.orderEmbOfFin_mem himg_card i))).2
  have heFun_bij : Function.Bijective eFun := by
    constructor
    · intro i j hij
      exact emb.injective (by rw [← heFun_pos i, ← heFun_pos j, hij])
    · intro a
      have ha : pos a ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin imgPos himg_card]
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem pos (Finset.mem_univ a))
      obtain ⟨i, hi⟩ := ha
      exact ⟨i, hpos_inj ((heFun_pos i).trans hi)⟩
  let e : Fin (Fintype.card α) ≃ α := Equiv.ofBijective eFun heFun_bij
  have he_mono : ∀ i j : Fin (Fintype.card α), pos (e i) < pos (e j) ↔ i < j := by
    intro i j
    change pos (eFun i) < pos (eFun j) ↔ i < j
    rw [heFun_pos i, heFun_pos j]
    exact emb.strictMono.lt_iff_lt
  have hbuild : ∀ m : ℕ, m ≤ Fintype.card α →
      ∃ f : ∀ i : Fin (Fintype.card α), i.1 < m → Fin C,
        ∀ (i j : Fin (Fintype.card α)) (hi : i.1 < m) (hj : j.1 < m),
          i ≠ j → R (e i) (e j) → f i hi ≠ f j hj := by
    intro m
    induction m with
    | zero => exact fun _ ↦ ⟨fun i hi ↦ False.elim (Nat.not_lt_zero i.1 hi),
        fun _ _ hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩
    | succ m ih =>
      intro hle
      obtain ⟨f, hf⟩ := ih (Nat.le_of_succ_le hle)
      let i₀ : Fin (Fintype.card α) := ⟨m, hle⟩
      let backIdx : Finset (Fin (Fintype.card α)) :=
        Finset.univ.filter fun j ↦ j < i₀ ∧ R (e j) (e i₀)
      have hcard_back : backIdx.card < C := by
        have hcard_eq : backIdx.card =
            (Finset.univ.filter fun u : α ↦ pos u < pos (e i₀) ∧ R u (e i₀)).card := by
          refine Finset.card_bij (fun j _ ↦ e j) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
          · intro j hj
            obtain ⟨_, hlt, hr⟩ := Finset.mem_filter.mp hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he_mono j i₀).mpr hlt, hr⟩
          · intro u hu
            obtain ⟨_, hlt, hr⟩ := Finset.mem_filter.mp hu
            refine ⟨e.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simpa using hr⟩,
              e.apply_symm_apply u⟩
            exact (he_mono (e.symm u) i₀).mp (by simpa using hlt)
        rw [hcard_eq]
        convert hdeg (e i₀)
      let used : Finset (Fin C) :=
        backIdx.attach.image fun j ↦ f j.1 (by
          have := (Finset.mem_filter.mp j.2).2.1
          simpa [i₀, Fin.lt_def] using this)
      have hused_lt : used.card < Fintype.card (Fin C) := by
        rw [Fintype.card_fin]
        exact lt_of_le_of_lt (Finset.card_image_le.trans (by simp)) hcard_back
      obtain ⟨c₀, hc₀⟩ : ∃ c : Fin C, c ∉ used := by
        by_contra hall
        push Not at hall
        have hsub : (Finset.univ : Finset (Fin C)) ⊆ used := fun c _ ↦ hall c
        have := Finset.card_le_card hsub
        rw [Finset.card_univ] at this
        omega
      let f' : ∀ i : Fin (Fintype.card α), i.1 < m + 1 → Fin C := fun i hi ↦
        if h : i.1 < m then f i h else c₀
      refine ⟨f', fun i j hi hj hne hR ↦ ?_⟩
      dsimp only [f']
      by_cases him : i.1 < m <;> by_cases hjm : j.1 < m
      · rw [dite_eq_left him, dite_eq_left hjm]
        exact hf i j him hjm hne hR
      · rw [dite_eq_left him, dite_eq_right hjm]
        have hj_eq : j = i₀ := Fin.ext (by dsimp [i₀]; omega)
        subst hj_eq
        intro heq
        apply hc₀
        refine Finset.mem_image.mpr ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simp only [Fin.lt_def, i₀]; exact him, hR⟩⟩, Finset.mem_attach _ _, heq⟩
      · rw [dite_eq_right him, dite_eq_left hjm]
        have hi_eq : i = i₀ := Fin.ext (by dsimp [i₀]; omega)
        subst hi_eq
        intro heq
        apply hc₀
        refine Finset.mem_image.mpr ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simp only [Fin.lt_def, i₀]; exact hjm, hR_symm _ _ hR⟩⟩,
          Finset.mem_attach _ _, heq.symm⟩
      · exact False.elim (hne (Fin.ext (by omega)))
  obtain ⟨f, hf⟩ := hbuild (Fintype.card α) le_rfl
  exact ⟨fun u ↦ f (e.symm u) (e.symm u).2, fun u v huv hR ↦
    hf (e.symm u) (e.symm v) (e.symm u).2 (e.symm v).2
      (e.symm.injective.ne huv) (by simpa using hR)⟩

namespace ColoredBipartiteGraph

/-- Weak `2`-reachability star-forest coloring: if a finite bipartite graph `H` is ordered by an
injective `pos : U ⊕ V → ℕ` such that every vertex `v` has strictly fewer than `C` weakly
`2`-reachable earlier vertices, then there exist `colU : U → Fin C` and `colV : V → Fin C` such
that each `(c₁, c₂)`-colored induced subgraph is a bipartite star forest and every star with at
least two leaves has its center strictly earlier under `pos` than all of its leaves. -/
theorem exists_wcol2_starForest_coloring {U V : Type*} [Fintype U] [Fintype V]
    (H : ColoredBipartiteGraph U V) [DecidableRel H.toSimpleGraph.Adj]
    (pos : U ⊕ V → ℕ) (hpos_inj : Function.Injective pos) (C : ℕ)
    (hwreach : ∀ v : U ⊕ V, (Finset.univ.filter fun u : U ⊕ V ↦
      pos u < pos v ∧
        (H.toSimpleGraph.Adj u v ∨
          ∃ w : U ⊕ V, H.toSimpleGraph.Adj u w ∧ H.toSimpleGraph.Adj w v ∧
            pos u < pos w)).card < C) :
    ∃ (colU : U → Fin C) (colV : V → Fin C),
      (∀ c₁ c₂ : Fin C,
        (H.induce {u : U | colU u = c₁} {v : V | colV v = c₂}).IsBipartiteStarForest) ∧
      (∀ (u₁ u₂ : U) (v : V), u₁ ≠ u₂ → colU u₁ = colU u₂ →
        H.Adj u₁ v → H.Adj u₂ v →
        pos (Sum.inr v) < pos (Sum.inl u₁) ∧ pos (Sum.inr v) < pos (Sum.inl u₂)) ∧
      (∀ (u : U) (v₁ v₂ : V), v₁ ≠ v₂ → colV v₁ = colV v₂ →
        H.Adj u v₁ → H.Adj u v₂ →
        pos (Sum.inl u) < pos (Sum.inr v₁) ∧ pos (Sum.inl u) < pos (Sum.inr v₂)) := by
  classical
  let R (a b : U ⊕ V) : Prop :=
    H.toSimpleGraph.Adj a b ∨
      ∃ w : U ⊕ V, H.toSimpleGraph.Adj a w ∧ H.toSimpleGraph.Adj w b ∧
        (pos a < pos w ∨ pos b < pos w)
  have hR_symm : ∀ a b, R a b → R b a := by
    rintro a b (hab | ⟨w, haw, hwb, hlt⟩)
    · exact Or.inl hab.symm
    · exact Or.inr ⟨w, hwb.symm, haw.symm, hlt.symm⟩
  have hdeg : ∀ v : U ⊕ V,
      (Finset.univ.filter fun u : U ⊕ V ↦ pos u < pos v ∧ R u v).card < C := by
    intro v
    refine lt_of_le_of_lt (Finset.card_le_card ?_) (by convert hwreach v)
    intro u hu
    obtain ⟨_, huv, hRuv⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, ?_⟩
    rcases hRuv with hadj | ⟨w, huw, hwv, hlt | hlt⟩
    · exact Or.inl hadj
    · exact Or.inr ⟨w, huw, hwv, hlt⟩
    · exact Or.inr ⟨w, huw, hwv, lt_trans huv hlt⟩
  obtain ⟨col, hcol⟩ := exists_properColoring_of_backDeg_lt R hR_symm pos hpos_inj C
    (by convert hdeg)
  let colU : U → Fin C := fun u ↦ col (Sum.inl u)
  let colV : V → Fin C := fun v ↦ col (Sum.inr v)
  have hU_center : ∀ (u₁ u₂ : U) (v : V), u₁ ≠ u₂ → colU u₁ = colU u₂ →
      H.Adj u₁ v → H.Adj u₂ v →
      pos (Sum.inr v) < pos (Sum.inl u₁) ∧ pos (Sum.inr v) < pos (Sum.inl u₂) := by
    intro u₁ u₂ v hne hceq h1 h2
    have hne1 : pos (Sum.inl u₁) ≠ pos (Sum.inr v) := hpos_inj.ne (by simp)
    have hne2 : pos (Sum.inl u₂) ≠ pos (Sum.inr v) := hpos_inj.ne (by simp)
    constructor
    · by_contra hge
      have hlt : pos (Sum.inl u₁) < pos (Sum.inr v) := by omega
      exact hcol (Sum.inl u₁) (Sum.inl u₂) (by simp [hne])
        (Or.inr ⟨Sum.inr v, h1, h2, Or.inl hlt⟩) hceq
    · by_contra hge
      have hlt : pos (Sum.inl u₂) < pos (Sum.inr v) := by omega
      exact hcol (Sum.inl u₁) (Sum.inl u₂) (by simp [hne])
        (Or.inr ⟨Sum.inr v, h1, h2, Or.inr hlt⟩) hceq
  have hV_center : ∀ (u : U) (v₁ v₂ : V), v₁ ≠ v₂ → colV v₁ = colV v₂ →
      H.Adj u v₁ → H.Adj u v₂ →
      pos (Sum.inl u) < pos (Sum.inr v₁) ∧ pos (Sum.inl u) < pos (Sum.inr v₂) := by
    intro u v₁ v₂ hne hceq h1 h2
    have hne1 : pos (Sum.inr v₁) ≠ pos (Sum.inl u) := hpos_inj.ne (by simp)
    have hne2 : pos (Sum.inr v₂) ≠ pos (Sum.inl u) := hpos_inj.ne (by simp)
    constructor
    · by_contra hge
      have hlt : pos (Sum.inr v₁) < pos (Sum.inl u) := by omega
      exact hcol (Sum.inr v₁) (Sum.inr v₂) (by simp [hne])
        (Or.inr ⟨Sum.inl u, h1, h2, Or.inl hlt⟩) hceq
    · by_contra hge
      have hlt : pos (Sum.inr v₂) < pos (Sum.inl u) := by omega
      exact hcol (Sum.inr v₁) (Sum.inr v₂) (by simp [hne])
        (Or.inr ⟨Sum.inl u, h1, h2, Or.inr hlt⟩) hceq
  refine ⟨colU, colV, fun c₁ c₂ ↦ ?_, hU_center, hV_center⟩
  rw [isBipartiteStarForest_iff_forall_adj_unique]
  intro u v huv
  by_contra hboth
  push Not at hboth
  obtain ⟨⟨v', huv', hv'ne⟩, ⟨u', hu'v, hu'ne⟩⟩ := hboth
  have h1 := (hV_center u.1 v.1 v'.1 (fun h ↦ hv'ne (Subtype.ext h.symm))
    (v.2.trans v'.2.symm) huv huv').1
  have h2 := (hU_center u.1 u'.1 v.1 (fun h ↦ hu'ne (Subtype.ext h.symm))
    (u.2.trans u'.2.symm) huv hu'v).1
  omega

/-! ### 2. Time-Alternation Ranks for Opposite-Polarity Parts -/

section CoreDecomposition

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [LinearOrder X] [LinearOrder Y]

/-- If `A ∈ F.DX` was born at `tA` and `B ∈ F.DY` was born at `tB` with `tA < tB` and polarity
`cB`, then `¬G.IsPureCol cB A B` implies `A` contains a mixed neighbor `U ∈ (S.div tB.castSucc).1`
of `F.parentY B`. -/
theorem exists_mixed_subpart_left_of_not_pureCol {G : ColoredBipartiteGraph X Y} {d k : ℕ}
    {S : BipartiteUncontractionSeq G d} {t₀ : Fin (S.len + 1)} (F : FreezeDivision S t₀ k)
    {A : Finset X} (hA : A ∈ F.DX) {B : Finset Y} (hB : B ∈ F.DY)
    {tA tB : Fin S.len} {cA cB : Bool}
    (hbA : F.birthX A = some (tA, cA)) (hbB : F.birthY B = some (tB, cB))
    (hlt : tA.1 < tB.1) (hnp : ¬G.IsPureCol cB (A : Set X) (B : Set Y)) :
    ∃ U ∈ (S.div tB.castSucc).1, U ⊆ A ∧
      G.IsMixedBip (U : Set X) (F.parentY B : Set Y) := by
  have hspecA := F.bornX_spec A hA tA cA hbA
  have hspecB := F.bornY_spec B hB tB cB hbB
  have hle : tA.succ ≤ tB.castSucc := by
    simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
  by_contra hnone
  push Not at hnone
  apply hnp
  have hall_p : G.IsPureCol cB (A : Set X) (F.parentY B : Set Y) := by
    cases cB with
    | false =>
      intro x hx y hy
      obtain ⟨U, hU, hUA, hxU⟩ := S.exists_subpart_mem_left hle hspecA.2.1 hx
      have hpure := not_not.mp (isMixedBip_iff_not_isPureBip.not.mp (hnone U hU hUA))
      rcases hpure with h0 | h1
      · exact h0 x hxU y hy
      · exact False.elim (hspecB.2.2.2.2.1 U hU h1)
    | true =>
      intro x hx y hy
      obtain ⟨U, hU, hUA, hxU⟩ := S.exists_subpart_mem_left hle hspecA.2.1 hx
      have hpure := not_not.mp (isMixedBip_iff_not_isPureBip.not.mp (hnone U hU hUA))
      rcases hpure with h0 | h1
      · exact False.elim (hspecB.2.2.2.2.1 U hU h0)
      · exact h1 x hxU y hy
  exact hall_p.mono Subset.rfl (Finset.coe_subset.mpr hspecB.2.2.2.1)

/-- Symmetric lemma: if `tB < tA` and `¬G.IsPureCol cA A B`, then `B` contains a mixed neighbor
`W ∈ (S.div tA.castSucc).2` of `F.parentX A`. -/
theorem exists_mixed_subpart_right_of_not_pureCol {G : ColoredBipartiteGraph X Y} {d k : ℕ}
    {S : BipartiteUncontractionSeq G d} {t₀ : Fin (S.len + 1)} (F : FreezeDivision S t₀ k)
    {A : Finset X} (hA : A ∈ F.DX) {B : Finset Y} (hB : B ∈ F.DY)
    {tA tB : Fin S.len} {cA cB : Bool}
    (hbA : F.birthX A = some (tA, cA)) (hbB : F.birthY B = some (tB, cB))
    (hlt : tB.1 < tA.1) (hnp : ¬G.IsPureCol cA (A : Set X) (B : Set Y)) :
    ∃ W ∈ (S.div tA.castSucc).2, W ⊆ B ∧
      G.IsMixedBip (F.parentX A : Set X) (W : Set Y) := by
  have hspecA := F.bornX_spec A hA tA cA hbA
  have hspecB := F.bornY_spec B hB tB cB hbB
  have hle : tB.succ ≤ tA.castSucc := by
    simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
  by_contra hnone
  push Not at hnone
  apply hnp
  have hall_p : G.IsPureCol cA (F.parentX A : Set X) (B : Set Y) := by
    cases cA with
    | false =>
      intro x hx y hy
      obtain ⟨W, hW, hWB, hyW⟩ := S.exists_subpart_mem_right hle hspecB.2.1 hy
      have hpure := not_not.mp (isMixedBip_iff_not_isPureBip.not.mp (hnone W hW hWB))
      rcases hpure with h0 | h1
      · exact h0 x hx y hyW
      · exact False.elim (hspecA.2.2.2.2.1 W hW h1)
    | true =>
      intro x hx y hy
      obtain ⟨W, hW, hWB, hyW⟩ := S.exists_subpart_mem_right hle hspecB.2.1 hy
      have hpure := not_not.mp (isMixedBip_iff_not_isPureBip.not.mp (hnone W hW hWB))
      rcases hpure with h0 | h1
      · exact False.elim (hspecA.2.2.2.2.1 W hW h0)
      · exact h1 x hx y hyW
  exact hall_p.mono (Finset.coe_subset.mpr hspecA.2.2.2.1) Subset.rfl

/-- Time-alternation rank bound for opposite-polarity non-top parts: for any polarity `c : Bool`,
there exist bounded ranks `rA : Finset X → Fin ((2 * d + 1) * k + 1)` and
`rB : Finset Y → Fin ((2 * d + 1) * k + 2)` such that for every `A ∈ DX` with polarity `c` and
`B ∈ DY` with polarity `!c`, `tA < tB ↔ (rA A).1 < (rB B).1`. -/
theorem exists_alternating_time_ranks {G : ColoredBipartiteGraph X Y} {d k : ℕ}
    (hqchG : G.quasiChainNumber ≤ k) {S : BipartiteUncontractionSeq G d}
    {t₀ : Fin (S.len + 1)} (F : FreezeDivision S t₀ k) (c : Bool) :
    ∃ (rA : Finset X → Fin ((2 * d + 1) * k + 1))
      (rB : Finset Y → Fin ((2 * d + 1) * k + 2)),
      ∀ A ∈ F.DX, ∀ B ∈ F.DY, ∀ tA tB : Fin S.len,
        F.birthX A = some (tA, c) → F.birthY B = some (tB, !c) →
        (tA.1 < tB.1 ↔ (rA A).1 < (rB B).1) := by
  classical
  let As := F.DX.filter fun A ↦ ∃ t : Fin S.len, F.birthX A = some (t, c)
  let Bs := F.DY.filter fun B ↦ ∃ t : Fin S.len, F.birthY B = some (t, !c)
  let tA (A : Finset X) : ℕ := (F.birthX A).map (fun p ↦ p.1.1) |>.getD 0
  let tB (B : Finset Y) : ℕ := (F.birthY B).map (fun p ↦ p.1.1) |>.getD 0
  let N : ℕ := (2 * d + 1) * k + 1
  let hasAltA : ℕ → ℕ → Prop :=
    Nat.rec (fun _ ↦ True) (fun _ ih bnd ↦
      ∃ B ∈ Bs, tB B < bnd ∧ ∃ A ∈ As, tA A < tB B ∧ ih (tA A))
  let hasAltB : ℕ → ℕ → Prop
    | 0, _ => True
    | m + 1, bnd => ∃ A ∈ As, tA A < bnd ∧ hasAltA m (tA A)
  have hA_mono : ∀ m {u v}, u ≤ v → hasAltA m u → hasAltA m v := by
    intro m; cases m with
    | zero => exact fun _ _ ↦ trivial
    | succ m =>
      rintro u v huv ⟨B, hB, hlt, A, hA, hAB, hrest⟩
      exact ⟨B, hB, lt_of_lt_of_le hlt huv, A, hA, hAB, hrest⟩
  -- Unpack `hasAltA m bnd` into strictly alternating sequences `a : Fin m → Finset X`, `b`.
  have hunpack : ∀ (m bnd : ℕ), hasAltA m bnd →
      ∃ (a : Fin m → Finset X) (b : Fin m → Finset Y),
        (∀ i, a i ∈ As ∧ b i ∈ Bs ∧ tA (a i) < tB (b i) ∧ tB (b i) < bnd) ∧
        (∀ i j : Fin m, i < j → tB (b i) < tA (a j)) := by
    intro m
    induction m with
    | zero => exact fun _ _ ↦ ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ m ih =>
      rintro bnd ⟨B, hB, hBbnd, A, hA, hAB, hprev⟩
      obtain ⟨a₀, b₀, h0, hord0⟩ := ih (tA A) hprev
      refine ⟨Fin.snoc a₀ A, Fin.snoc b₀ B, fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
        · simp only [Fin.snoc_last]; exact ⟨hA, hB, hAB, hBbnd⟩
        · simp only [Fin.snoc_castSucc]
          obtain ⟨h1, h2, h3, h4⟩ := h0 i₀
          exact ⟨h1, h2, h3, lt_trans h4 (lt_trans hAB hBbnd)⟩
      · refine Fin.lastCases (fun hij ↦ ?_) (fun j₀ hij ↦ ?_) j hij
        · have hilt : i.1 < m := by simp only [Fin.lt_def, Fin.val_last] at hij; exact hij
          have hic : i = Fin.castSucc ⟨i.1, hilt⟩ := Fin.ext rfl
          rw [hic, Fin.snoc_castSucc, Fin.snoc_last]
          exact (h0 ⟨i.1, hilt⟩).2.2.2
        · have hilt : i.1 < m :=
            lt_trans (by simp only [Fin.lt_def, Fin.val_castSucc] at hij; exact hij) j₀.2
          have hic : i = Fin.castSucc ⟨i.1, hilt⟩ := Fin.ext rfl
          rw [hic, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hord0 ⟨i.1, hilt⟩ j₀
            (by simp only [Fin.lt_def, Fin.val_castSucc] at hij ⊢; exact hij)
  -- No alternating sequence of length `N = (2 * d + 1) * k + 1` exists!
  have hno_N : ∀ bnd : ℕ, ¬hasAltA N bnd := by
    intro bnd hN
    obtain ⟨a, b, hmem, hord⟩ := hunpack N bnd hN
    have htA_lt : ∀ i j : Fin N, i < j → tA (a i) < tA (a j) := fun i j hij ↦
      lt_trans (hmem i).2.2.1 (hord i j hij)
    have htB_lt : ∀ i j : Fin N, i < j → tB (b i) < tB (b j) := fun i j hij ↦
      lt_trans (hord i j hij) (hmem j).2.2.1
    have ha_inj : Function.Injective a := fun i j heq ↦ by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact False.elim (ne_of_lt (htA_lt i j hlt) (congrArg tA heq))
      · rfl
      · exact False.elim (ne_of_lt (htA_lt j i hgt) (congrArg tA heq.symm))
    have hb_inj : Function.Injective b := fun i j heq ↦ by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact False.elim (ne_of_lt (htB_lt i j hlt) (congrArg tB heq))
      · rfl
      · exact False.elim (ne_of_lt (htB_lt j i hgt) (congrArg tB heq.symm))
    let Bad (i j : Fin N) : Prop :=
      (i < j ∧ (¬G.IsPureCol (!c) (a i : Set X) (b j : Set Y) ∨
        ¬G.IsPureCol c (a j : Set X) (b i : Set Y))) ∨
      (j < i ∧ (¬G.IsPureCol (!c) (a j : Set X) (b i : Set Y) ∨
        ¬G.IsPureCol c (a i : Set X) (b j : Set Y)))
    have hBad_symm : ∀ i j, Bad i j → Bad j i := fun i j h ↦ h.symm
    have hdeg : ∀ j : Fin N,
        (Finset.univ.filter fun i : Fin N ↦ i.1 < j.1 ∧ Bad i j).card < 2 * d + 1 := by
      intro j
      obtain ⟨hAj_DX, tAj, hbAj⟩ := Finset.mem_filter.mp (hmem j).1
      obtain ⟨hBj_DY, tBj, hbBj⟩ := Finset.mem_filter.mp (hmem j).2.1
      have hspecAj := F.bornX_spec (a j) hAj_DX tAj c hbAj
      have hspecBj := F.bornY_spec (b j) hBj_DY tBj (!c) hbBj
      let S₁ := Finset.univ.filter fun i : Fin N ↦
        i < j ∧ ¬G.IsPureCol (!c) (a i : Set X) (b j : Set Y)
      let S₂ := Finset.univ.filter fun i : Fin N ↦
        i < j ∧ ¬G.IsPureCol c (a j : Set X) (b i : Set Y)
      have hsub : (Finset.univ.filter fun i : Fin N ↦ i.1 < j.1 ∧ Bad i j) ⊆ S₁ ∪ S₂ := by
        intro i hi
        obtain ⟨_, hilt, hbad⟩ := Finset.mem_filter.mp hi
        have hij : i < j := hilt
        rcases hbad with ⟨_, h1 | h2⟩ | ⟨hji, _⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, h2⟩)
        · exact False.elim (lt_asymm hij hji)
      have hS1_le : S₁.card ≤ d := by
        have hpick : ∀ i ∈ S₁, ∃ U ∈ (S.div tBj.castSucc).1, U ⊆ a i ∧
            G.IsMixedBip (U : Set X) (F.parentY (b j) : Set Y) := by
          intro i hi
          obtain ⟨_, hij, hnp⟩ := Finset.mem_filter.mp hi
          obtain ⟨hAi_DX, tAi, hbAi⟩ := Finset.mem_filter.mp (hmem i).1
          have hlt_t : tAi.1 < tBj.1 := by
            have := lt_trans (hmem i).2.2.1 (lt_trans (hord i j hij) (hmem j).2.2.1)
            simpa [tA, tB, hbAi, hbBj] using this
          exact exists_mixed_subpart_left_of_not_pureCol F hAi_DX hBj_DY hbAi hbBj hlt_t hnp
        choose fU hfU using hpick
        let Mset := (S.div tBj.castSucc).1.filter fun U : Finset X ↦
          G.IsMixedBip (U : Set X) (F.parentY (b j) : Set Y)
        have hle_M : S₁.card ≤ Mset.card := by
          refine Finset.card_le_card_of_injOn (fun i ↦ if hi : i ∈ S₁ then fU i hi else ∅) ?_ ?_
          · intro i hi
            have hi' : i ∈ S₁ := Finset.mem_coe.mp hi
            rw [Finset.mem_coe]
            dsimp only
            rw [dite_eq_left hi']
            exact Finset.mem_filter.mpr ⟨(hfU i hi').1, (hfU i hi').2.2⟩
          · intro i₁ hi₁ i₂ hi₂ heq
            have hi₁' : i₁ ∈ S₁ := Finset.mem_coe.mp hi₁
            have hi₂' : i₂ ∈ S₁ := Finset.mem_coe.mp hi₂
            dsimp only at heq
            rw [dite_eq_left hi₁', dite_eq_left hi₂'] at heq
            by_contra hne
            have hneA : a i₁ ≠ a i₂ := ha_inj.ne hne
            obtain ⟨x, hx⟩ := (S.convex tBj.castSucc).1.1 (fU i₁ hi₁') (hfU i₁ hi₁').1
            have hAi1 := (Finset.mem_filter.mp (hmem i₁).1).1
            have hAi2 := (Finset.mem_filter.mp (hmem i₂).1).1
            exact Finset.disjoint_left.mp (F.convex.1.2.1 hAi1 hAi2 hneA)
              ((hfU i₁ hi₁').2.1 hx) ((hfU i₂ hi₂').2.1 (heq ▸ hx))
        exact hle_M.trans (card_mixedX_le_of_divisionWidth_le (S.width_le tBj.castSucc)
          hspecBj.2.2.1 ((S.convex tBj.castSucc).2.1.1 _ hspecBj.2.2.1))
      have hS2_le : S₂.card ≤ d := by
        have hpick : ∀ i ∈ S₂, ∃ W ∈ (S.div tAj.castSucc).2, W ⊆ b i ∧
            G.IsMixedBip (F.parentX (a j) : Set X) (W : Set Y) := by
          intro i hi
          obtain ⟨_, hij, hnp⟩ := Finset.mem_filter.mp hi
          obtain ⟨hBi_DY, tBi, hbBi⟩ := Finset.mem_filter.mp (hmem i).2.1
          have hlt_t : tBi.1 < tAj.1 := by
            have := hord i j hij
            simpa [tA, tB, hbAj, hbBi] using this
          exact exists_mixed_subpart_right_of_not_pureCol F hAj_DX hBi_DY hbAj hbBi hlt_t hnp
        choose fW hfW using hpick
        let Mset := (S.div tAj.castSucc).2.filter fun W : Finset Y ↦
          G.IsMixedBip (F.parentX (a j) : Set X) (W : Set Y)
        have hle_M : S₂.card ≤ Mset.card := by
          refine Finset.card_le_card_of_injOn (fun i ↦ if hi : i ∈ S₂ then fW i hi else ∅) ?_ ?_
          · intro i hi
            have hi' : i ∈ S₂ := Finset.mem_coe.mp hi
            rw [Finset.mem_coe]
            dsimp only
            rw [dite_eq_left hi']
            exact Finset.mem_filter.mpr ⟨(hfW i hi').1, (hfW i hi').2.2⟩
          · intro i₁ hi₁ i₂ hi₂ heq
            have hi₁' : i₁ ∈ S₂ := Finset.mem_coe.mp hi₁
            have hi₂' : i₂ ∈ S₂ := Finset.mem_coe.mp hi₂
            dsimp only at heq
            rw [dite_eq_left hi₁', dite_eq_left hi₂'] at heq
            by_contra hne
            have hneB : b i₁ ≠ b i₂ := hb_inj.ne hne
            obtain ⟨y, hy⟩ := (S.convex tAj.castSucc).2.1.1 (fW i₁ hi₁') (hfW i₁ hi₁').1
            have hBi1 := (Finset.mem_filter.mp (hmem i₁).2.1).1
            have hBi2 := (Finset.mem_filter.mp (hmem i₂).2.1).1
            exact Finset.disjoint_left.mp (F.convex.2.1.2.1 hBi1 hBi2 hneB)
              ((hfW i₁ hi₁').2.1 hy) ((hfW i₂ hi₂').2.1 (heq ▸ hy))
        exact hle_M.trans (card_mixedY_le_of_divisionWidth_le (S.width_le tAj.castSucc)
          hspecAj.2.2.1 ((S.convex tAj.castSucc).1.1 _ hspecAj.2.2.1))
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le S₁ S₂)
      omega
    obtain ⟨col, hcol⟩ := exists_properColoring_of_backDeg_lt Bad hBad_symm Fin.val
      Fin.val_injective (2 * d + 1) (by convert hdeg)
    have ⟨c₀, _, hc₀⟩ : ∃ c₀ ∈ (Finset.univ : Finset (Fin (2 * d + 1))),
        k < (Finset.univ.filter fun i : Fin N ↦ col i = c₀).card := by
      by_contra hall
      push Not at hall
      have hsum : (Finset.univ : Finset (Fin N)).card =
          ∑ c₀ : Fin (2 * d + 1), (Finset.univ.filter fun i : Fin N ↦ col i = c₀).card :=
        Finset.card_eq_sum_card_fiberwise (f := col) fun _ _ ↦ Finset.mem_univ _
      have hle : ∑ c₀ : Fin (2 * d + 1), (Finset.univ.filter fun i : Fin N ↦ col i = c₀).card ≤
          ∑ _c₀ : Fin (2 * d + 1), k := Finset.sum_le_sum fun c₀ hc ↦ hall c₀ hc
      simp [N] at hsum hle; omega
    set I := Finset.univ.filter fun i : Fin N ↦ col i = c₀
    have hI_ge : k + 1 ≤ I.card := by omega
    let emb := I.orderEmbOfFin rfl
    let idx (r : Fin (k + 1)) : Fin N := emb ⟨r.1, by omega⟩
    have hx_ne : ∀ r : Fin (k + 1), (a (idx r)).Nonempty := fun r ↦
      F.convex.1.1 _ (Finset.mem_filter.mp (hmem (idx r)).1).1
    have hy_ne : ∀ r : Fin (k + 1), (b (idx r)).Nonempty := fun r ↦
      F.convex.2.1.1 _ (Finset.mem_filter.mp (hmem (idx r)).2.1).1
    let xv (r : Fin (k + 1)) : X := Classical.choose (hx_ne r)
    let yv (r : Fin (k + 1)) : Y := Classical.choose (hy_ne r)
    have hxv (r : Fin (k + 1)) : xv r ∈ a (idx r) := Classical.choose_spec (hx_ne r)
    have hyv (r : Fin (k + 1)) : yv r ∈ b (idx r) := Classical.choose_spec (hy_ne r)
    have hqc : G.HasQuasiChainOfLength (k + 1) := by
      refine ⟨xv, yv, fun r ↦ ?_⟩
      have hnbad : ∀ s : Fin (k + 1), s < r →
          G.IsPureCol (!c) (a (idx s) : Set X) (b (idx r) : Set Y) ∧
          G.IsPureCol c (a (idx r) : Set X) (b (idx s) : Set Y) := by
        intro s hsr
        have hlt_idx : idx s < idx r := emb.strictMono hsr
        have hcs : col (idx s) = c₀ :=
          (Finset.mem_filter.mp (I.orderEmbOfFin_mem rfl ⟨s.1, by omega⟩)).2
        have hcr : col (idx r) = c₀ :=
          (Finset.mem_filter.mp (I.orderEmbOfFin_mem rfl ⟨r.1, by omega⟩)).2
        have hnb : ¬Bad (idx s) (idx r) := fun hb ↦
          hcol (idx s) (idx r) (ne_of_lt hlt_idx) hb (hcs.trans hcr.symm)
        by_contra hnot
        apply hnb
        left
        refine ⟨hlt_idx, ?_⟩
        tauto
      cases c with
      | true =>
        refine Or.inl fun s hsr ↦ ?_
        obtain ⟨h0, h1⟩ := hnbad s hsr
        exact ⟨h1 (xv r) (hxv r) (yv s) (hyv s), h0 (xv s) (hxv s) (yv r) (hyv r)⟩
      | false =>
        refine Or.inr fun s hsr ↦ ?_
        obtain ⟨h1, h0⟩ := hnbad s hsr
        exact ⟨h0 (xv r) (hxv r) (yv s) (hyv s), h1 (xv s) (hxv s) (yv r) (hyv r)⟩
    have hle := le_quasiChainNumber_iff.mpr hqc
    omega
  have hA_anti : ∀ m t, hasAltA (m + 1) t → hasAltA m t := by
    intro m
    induction m with
    | zero => exact fun _ _ ↦ trivial
    | succ m ih =>
      rintro t ⟨B, hB, hlt, A, hA, hAB, hrest⟩
      exact ⟨B, hB, hlt, A, hA, hAB, ih (tA A) hrest⟩
  have hA_bound : ∀ m t, hasAltA m t → m < N := by
    intro m t hm
    by_contra hge
    have hle : N ≤ m := by omega
    have hrec : ∀ d : ℕ, hasAltA (N + d) t → hasAltA N t := by
      intro d; induction d with
      | zero => exact id
      | succ d ih => exact fun h ↦ ih (hA_anti (N + d) t h)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact hno_N t (hrec d hm)
  have hB_bound : ∀ m t, hasAltB m t → m < N + 1 := by
    intro m t hm
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨A, _, _, hmA⟩ := hm
      have := hA_bound m (tA A) hmA
      omega
  let rA_nat (A : Finset X) : ℕ := sSup {m : ℕ | hasAltA m (tA A)}
  let rB_nat (B : Finset Y) : ℕ := sSup {m : ℕ | hasAltB m (tB B)}
  have hrA_lt (A : Finset X) : rA_nat A < N := by
    have hne : {m : ℕ | hasAltA m (tA A)}.Nonempty := ⟨0, trivial⟩
    have hbdd : BddAbove {m : ℕ | hasAltA m (tA A)} := ⟨N, fun m hm ↦ le_of_lt (hA_bound m _ hm)⟩
    exact hA_bound _ _ (Nat.sSup_mem hne hbdd)
  have hrB_lt (B : Finset Y) : rB_nat B < N + 1 := by
    have hne : {m : ℕ | hasAltB m (tB B)}.Nonempty := ⟨0, trivial⟩
    have hbdd : BddAbove {m : ℕ | hasAltB m (tB B)} :=
      ⟨N + 1, fun m hm ↦ le_of_lt (hB_bound m _ hm)⟩
    exact hB_bound _ _ (Nat.sSup_mem hne hbdd)
  refine ⟨fun A ↦ ⟨rA_nat A, hrA_lt A⟩, fun B ↦ ⟨rB_nat B, hrB_lt B⟩,
    fun A hA B hB tA₀ tB₀ hbA hbB ↦ ?_⟩
  have hA_in : A ∈ As := Finset.mem_filter.mpr ⟨hA, tA₀, hbA⟩
  have hB_in : B ∈ Bs := Finset.mem_filter.mpr ⟨hB, tB₀, hbB⟩
  have htA_eq : tA A = tA₀.1 := by simp [tA, hbA]
  have htB_eq : tB B = tB₀.1 := by simp [tB, hbB]
  have hne_t : tA₀.1 ≠ tB₀.1 := fun h ↦ F.birth_ne A hA B hB tA₀ c tB₀ (!c) hbA hbB (Fin.ext h)
  have hbddA : BddAbove {m : ℕ | hasAltA m (tA A)} := ⟨N, fun m hm ↦ le_of_lt (hA_bound m _ hm)⟩
  have hbddB : BddAbove {m : ℕ | hasAltB m (tB B)} :=
    ⟨N + 1, fun m hm ↦ le_of_lt (hB_bound m _ hm)⟩
  have hrA_mem : hasAltA (rA_nat A) (tA A) := Nat.sSup_mem ⟨0, trivial⟩ hbddA
  have hrB_mem : hasAltB (rB_nat B) (tB B) := Nat.sSup_mem ⟨0, trivial⟩ hbddB
  constructor
  · intro hlt
    have hB_ge : rA_nat A + 1 ≤ rB_nat B := by
      refine le_csSup hbddB ?_
      exact ⟨A, hA_in, by rw [htA_eq, htB_eq]; exact hlt, hrA_mem⟩
    simpa only [Fin.val_mk] using (by omega : rA_nat A < rB_nat B)
  · intro hlt_r
    by_contra hge
    have hBA : tB B < tA A := by rw [htA_eq, htB_eq]; omega
    cases hr : rB_nat B with
    | zero => simp only [hr] at hlt_r; omega
    | succ m =>
      rw [hr] at hrB_mem
      obtain ⟨A', hA', hA'B, hmA'⟩ := hrB_mem
      have hA_ge : m + 1 ≤ rA_nat A := le_csSup hbddA ⟨B, hB_in, hBA, A', hA', hA'B, hmA'⟩
      simp only [hr] at hlt_r
      omega

/-! ### 3. Leaf-Splitting Lemma for Stars -/

/-- Given a part `A ∈ F.DX` and a set `Bs : Set F.DY` of non-top right parts such that every
`B ∈ Bs` satisfies:
- if `B` was born strictly after `F.freezeX A`, then `(A, W)` is mixed for the unique `W ∈ PY_s`
  containing `B` (`s := F.freezeX A`);
then `Bs` can be partitioned into `2 * d + 1` buckets such that for every bucket `j`, the subgraph
of `G` induced on `A` and `⋃ {B ∈ Bs | bkt B = j}` has quasi-chain number at most `k - 1`. -/
theorem exists_leaf_buckets_left {G : ColoredBipartiteGraph X Y} {d k : ℕ}
    (hk : 3 ≤ k) {S : BipartiteUncontractionSeq G d} {t₀ : Fin (S.len + 1)}
    (F : FreezeDivision S t₀ k) {A : Finset X} (hA : A ∈ F.DX)
    (Bs : Set F.DY)
    (hBs_body : ∀ B : F.DY, B ∈ Bs → ∃ tB cB, F.birthY B.1 = some (tB, cB))
    (hBs_after : ∀ B : F.DY, B ∈ Bs → ∀ tB cB, F.birthY B.1 = some (tB, cB) →
      (F.freezeX A).1 < tB.1 →
      ∀ W ∈ (S.div (F.freezeX A)).2, B.1 ⊆ W → G.IsMixedBip (A : Set X) (W : Set Y)) :
    ∃ bkt : F.DY → Fin (2 * d + 1),
      ∀ j : Fin (2 * d + 1),
        (G.induce (A : Set X) {y : Y | ∃ B : F.DY, B ∈ Bs ∧ bkt B = j ∧ y ∈ B.1}).quasiChainNumber
          ≤ k - 1 := by
  classical
  let s := F.freezeX A
  obtain ⟨_, hA_in_s, hfrzA, hne_birth⟩ := F.freezeX_spec A hA
  let mixedPY := (S.div s).2.filter fun W : Finset Y ↦ G.IsMixedBip (A : Set X) (W : Set Y)
  have hmixed_le : mixedPY.card ≤ d :=
    card_mixedY_le_of_divisionWidth_le (S.width_le s) hA_in_s (F.convex.1.1 A hA)
  let eqvM : mixedPY ≃ Fin mixedPY.card := mixedPY.equivFin
  let bkt (B : F.DY) : Fin (2 * d + 1) :=
    if h : ∃ tB cB, F.birthY B.1 = some (tB, cB) ∧ s.1 < tB.1 then
      if hm : ∃ W : mixedPY, B.1 ⊆ W.1 then
        let idx := eqvM (Classical.choose hm)
        ⟨idx.1, by have := idx.2; omega⟩
      else ⟨2 * d, by omega⟩
    else
      if hm : ∃ W : mixedPY, W.1 ⊆ B.1 then
        let idx := eqvM (Classical.choose hm)
        ⟨d + idx.1, by have := idx.2; omega⟩
      else ⟨2 * d, by omega⟩
  refine ⟨bkt, fun j ↦ ?_⟩
  set Yj : Set Y := {y : Y | ∃ B : F.DY, B ∈ Bs ∧ bkt B = j ∧ y ∈ B.1}
  by_cases hj1 : j.1 < d
  · -- Bucket `0 .. d - 1`: every `B ∈ Bs` with `bkt B = j` lies inside the single part `W_j`!
    by_cases hj_card : j.1 < mixedPY.card
    · let Wj : mixedPY := eqvM.symm ⟨j.1, hj_card⟩
      have hsubY : Yj ⊆ (Wj.1 : Set Y) := by
        rintro y ⟨B, hB_Bs, hbkt, hyB⟩
        dsimp only [bkt] at hbkt
        by_cases h1 : ∃ tB cB, F.birthY B.1 = some (tB, cB) ∧ s.1 < tB.1
        · rw [dite_eq_left h1] at hbkt
          by_cases hm : ∃ W : mixedPY, B.1 ⊆ W.1
          · rw [dite_eq_left hm] at hbkt
            have heq_idx : eqvM (Classical.choose hm) = ⟨j.1, hj_card⟩ :=
              Fin.ext (by have := congrArg Fin.val hbkt; dsimp at this; exact this)
            have hW_eq : Classical.choose hm = Wj := by
              rw [← eqvM.symm_apply_apply (Classical.choose hm), heq_idx]
            exact Finset.mem_coe.mpr ((hW_eq ▸ Classical.choose_spec hm) hyB)
          · rw [dite_eq_right hm] at hbkt
            have := congrArg Fin.val hbkt; dsimp at this; omega
        · rw [dite_eq_right h1] at hbkt
          split_ifs at hbkt with hm
          · have := congrArg Fin.val hbkt; dsimp at this; omega
          · have := congrArg Fin.val hbkt; dsimp at this; omega
      exact (quasiChainNumber_induce_mono G Subset.rfl hsubY).trans
        (hfrzA Wj.1 (Finset.mem_filter.mp Wj.2).1)
    · have hYj_empty : Yj = ∅ := by
        ext y; simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨B, _, hbkt, _⟩
        dsimp only [bkt] at hbkt
        by_cases h1 : ∃ tB cB, F.birthY B.1 = some (tB, cB) ∧ s.1 < tB.1
        · rw [dite_eq_left h1] at hbkt
          split_ifs at hbkt with hm
          · have hlt := (eqvM (Classical.choose hm)).2
            have := congrArg Fin.val hbkt; dsimp at this; omega
          · have := congrArg Fin.val hbkt; dsimp at this; omega
        · rw [dite_eq_right h1] at hbkt
          split_ifs at hbkt with hm
          · have := congrArg Fin.val hbkt; dsimp at this; omega
          · have := congrArg Fin.val hbkt; dsimp at this; omega
      rw [hYj_empty]
      have h0 : (G.induce (A : Set X) (∅ : Set Y)).quasiChainNumber ≤ 2 :=
        quasiChainNumber_le_two_of_left_twins fun _ _ y ↦ False.elim y.2
      omega
  · by_cases hj2 : j.1 < 2 * d
    · -- Bucket `d .. 2d - 1`: at most ONE `B ∈ Bs` contains `W_{j - d}` → single-pair bound!
      by_cases hj_card : j.1 - d < mixedPY.card
      · let Wj : mixedPY := eqvM.symm ⟨j.1 - d, hj_card⟩
        by_cases hexB : ∃ B : F.DY, B ∈ Bs ∧ bkt B = j
        · obtain ⟨B₀, hB₀_Bs, hbkt₀⟩ := hexB
          have hW_in_B : ∀ B : F.DY, bkt B = j → Wj.1 ⊆ B.1 := by
            intro B hbkt
            dsimp only [bkt] at hbkt
            by_cases h1 : ∃ tB cB, F.birthY B.1 = some (tB, cB) ∧ s.1 < tB.1
            · rw [dite_eq_left h1] at hbkt
              split_ifs at hbkt with hm
              · have hlt := (eqvM (Classical.choose hm)).2
                have := congrArg Fin.val hbkt; dsimp at this; omega
              · have := congrArg Fin.val hbkt; dsimp at this; omega
            · rw [dite_eq_right h1] at hbkt
              by_cases hm : ∃ W : mixedPY, W.1 ⊆ B.1
              · rw [dite_eq_left hm] at hbkt
                have heq_idx : eqvM (Classical.choose hm) = ⟨j.1 - d, hj_card⟩ :=
                  Fin.ext (by have := congrArg Fin.val hbkt; dsimp at this ⊢; omega)
                have hW_eq : Classical.choose hm = Wj := by
                  rw [← eqvM.symm_apply_apply (Classical.choose hm), heq_idx]
                exact hW_eq ▸ Classical.choose_spec hm
              · rw [dite_eq_right hm] at hbkt
                have := congrArg Fin.val hbkt; dsimp at this; omega
          have hsubY : Yj ⊆ (B₀.1 : Set Y) := by
            rintro y ⟨B, _, hbkt, hyB⟩
            have hB_eq : B = B₀ := by
              by_contra hne
              obtain ⟨y₀, hy₀⟩ := (S.convex s).2.1.1 Wj.1 (Finset.mem_filter.mp Wj.2).1
              exact Finset.disjoint_left.mp
                (F.convex.2.1.2.1 B.2 B₀.2 (Subtype.ext_iff.not.mp hne))
                (hW_in_B B hbkt hy₀) (hW_in_B B₀ hbkt₀ hy₀)
            exact Finset.mem_coe.mpr (hB_eq ▸ hyB)
          exact (quasiChainNumber_induce_mono G Subset.rfl hsubY).trans
            (F.pair_qch_le A hA B₀.1 B₀.2)
        · have hYj_empty : Yj = ∅ := by
            ext y; simp only [Set.mem_empty_iff_false, iff_false]
            rintro ⟨B, hB, hbkt, _⟩; exact hexB ⟨B, hB, hbkt⟩
          rw [hYj_empty]
          have h0 : (G.induce (A : Set X) (∅ : Set Y)).quasiChainNumber ≤ 2 :=
            quasiChainNumber_le_two_of_left_twins fun _ _ y ↦ False.elim y.2
          omega
      · have hYj_empty : Yj = ∅ := by
          ext y; simp only [Set.mem_empty_iff_false, iff_false]
          rintro ⟨B, _, hbkt, _⟩
          dsimp only [bkt] at hbkt
          by_cases h1 : ∃ tB cB, F.birthY B.1 = some (tB, cB) ∧ s.1 < tB.1
          · rw [dite_eq_left h1] at hbkt
            split_ifs at hbkt with hm
            · have hlt := (eqvM (Classical.choose hm)).2
              have := congrArg Fin.val hbkt; dsimp at this; omega
            · have := congrArg Fin.val hbkt; dsimp at this; omega
          · rw [dite_eq_right h1] at hbkt
            split_ifs at hbkt with hm
            · have hlt := (eqvM (Classical.choose hm)).2
              have := congrArg Fin.val hbkt; dsimp at this; omega
            · have := congrArg Fin.val hbkt; dsimp at this; omega
        rw [hYj_empty]
        have h0 : (G.induce (A : Set X) (∅ : Set Y)).quasiChainNumber ≤ 2 :=
          quasiChainNumber_le_two_of_left_twins fun _ _ y ↦ False.elim y.2
        omega
    · -- Bucket `2 * d`: all vertices of `A` are twins on `Yj`, so `qch ≤ 2 ≤ k - 1`!
      have htwins : (G.induce (A : Set X) Yj).quasiChainNumber ≤ 2 := by
        refine quasiChainNumber_le_two_of_left_twins fun x₁ x₂ y ↦ ?_
        obtain ⟨B, hB_Bs, hbkt, hyB⟩ := y.2
        obtain ⟨tB, cB, hbB⟩ := hBs_body B hB_Bs
        have hspecB := F.bornY_spec B.1 B.2 tB cB hbB
        have hne_ts : tB.1 ≠ s.1 := hne_birth B.1 B.2 tB cB hbB
        have hnot_after : ¬(s.1 < tB.1) := by
          intro hgt
          have h1 : ∃ t c, F.birthY B.1 = some (t, c) ∧ s.1 < t.1 := ⟨tB, cB, hbB, hgt⟩
          have hle_s : s ≤ tB.succ := by
            simp only [Fin.le_def, Fin.val_succ]; omega
          obtain ⟨W, ⟨hW, hBW⟩, _⟩ := S.exists_unique_superset_right hle_s hspecB.2.1
          have hmix := hBs_after B hB_Bs tB cB hbB hgt W hW hBW
          have hm : ∃ W' : mixedPY, B.1 ⊆ W'.1 := ⟨⟨W, Finset.mem_filter.mpr ⟨hW, hmix⟩⟩, hBW⟩
          dsimp only [bkt] at hbkt
          rw [dite_eq_left h1, dite_eq_left hm] at hbkt
          have hlt := (eqvM (Classical.choose hm)).2
          have := congrArg Fin.val hbkt; dsimp at this; omega
        have hle_tB : tB.succ ≤ s := by
          simp only [Fin.le_def, Fin.val_succ]; omega
        obtain ⟨W, hW, hWB, hyW⟩ := S.exists_subpart_mem_right hle_tB hspecB.2.1 hyB
        have hnot_mix : ¬G.IsMixedBip (A : Set X) (W : Set Y) := by
          intro hmix
          have h1 : ¬∃ t c, F.birthY B.1 = some (t, c) ∧ s.1 < t.1 := by
            rintro ⟨t', c', hb', hgt⟩
            rw [hbB, Option.some.injEq, Prod.mk.injEq] at hb'
            exact hnot_after (hb'.1 ▸ hgt)
          have hm : ∃ W' : mixedPY, W'.1 ⊆ B.1 := ⟨⟨W, Finset.mem_filter.mpr ⟨hW, hmix⟩⟩, hWB⟩
          dsimp only [bkt] at hbkt
          rw [dite_eq_right h1, dite_eq_left hm] at hbkt
          have hlt := (eqvM (Classical.choose hm)).2
          have := congrArg Fin.val hbkt; dsimp at this; omega
        have hpure := not_not.mp (isMixedBip_iff_not_isPureBip.not.mp hnot_mix)
        rcases hpure with h0 | h1
        · exact ⟨fun h ↦ False.elim (h0 x₁.1 x₁.2 y.1 hyW h),
            fun h ↦ False.elim (h0 x₂.1 x₂.2 y.1 hyW h)⟩
        · exact ⟨fun _ ↦ h1 x₂.1 x₂.2 y.1 hyW, fun _ ↦ h1 x₁.1 x₁.2 y.1 hyW⟩
      omega

/-- Symmetric leaf-splitting lemma for right centers `B ∈ F.DY`. -/
theorem exists_leaf_buckets_right {G : ColoredBipartiteGraph X Y} {d k : ℕ}
    (hk : 3 ≤ k) {S : BipartiteUncontractionSeq G d} {t₀ : Fin (S.len + 1)}
    (F : FreezeDivision S t₀ k) {B : Finset Y} (hB : B ∈ F.DY)
    (As : Set F.DX)
    (hAs_body : ∀ A : F.DX, A ∈ As → ∃ tA cA, F.birthX A.1 = some (tA, cA))
    (hAs_after : ∀ A : F.DX, A ∈ As → ∀ tA cA, F.birthX A.1 = some (tA, cA) →
      (F.freezeY B).1 < tA.1 →
      ∀ U ∈ (S.div (F.freezeY B)).1, A.1 ⊆ U → G.IsMixedBip (U : Set X) (B : Set Y)) :
    ∃ bkt : F.DX → Fin (2 * d + 1),
      ∀ j : Fin (2 * d + 1),
        (G.induce {x : X | ∃ A : F.DX, A ∈ As ∧ bkt A = j ∧ x ∈ A.1} (B : Set Y)).quasiChainNumber
          ≤ k - 1 := by
  let Fswap : FreezeDivision S.swap t₀ k :=
    { DX := F.DY
      DY := F.DX
      convex := ⟨F.convex.2.1, F.convex.1, F.convex.2.2.2, F.convex.2.2.1⟩
      pair_qch_le := fun B' hB' A' hA' ↦ by
        have heq : G.swap.induce (B' : Set Y) (A' : Set X) =
            (G.induce (A' : Set X) (B' : Set Y)).swap := rfl
        rw [heq, quasiChainNumber_swap]
        exact F.pair_qch_le A' hA' B' hB'
      birthX := F.birthY
      birthY := F.birthX
      parentX := F.parentY
      parentY := F.parentX
      freezeX := F.freezeY
      freezeY := F.freezeX
      topX_mem := F.topY_mem
      topY_mem := F.topX_mem
      bornX_spec := fun B' hB' t c hb ↦ by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := F.bornY_spec B' hB' t c hb
        refine ⟨h1, h2, h3, h4, fun U hU hp ↦ h5 U hU ?_, h6⟩
        cases c <;> exact fun x hx y hy ↦ hp y hy x hx
      bornY_spec := fun A' hA' t c hb ↦ by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := F.bornX_spec A' hA' t c hb
        refine ⟨h1, h2, h3, h4, fun W hW hp ↦ h5 W hW ?_, h6⟩
        cases c <;> exact fun x hx y hy ↦ hp y hy x hx
      birth_ne := fun B' hB' A' hA' tB cB tA cA hbB hbA ↦
        (F.birth_ne A' hA' B' hB' tA cA tB cB hbA hbB).symm
      bornX_parent_not_succ := F.bornY_parent_not_succ
      bornY_parent_not_succ := F.bornX_parent_not_succ
      freezeX_spec := fun B' hB' ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := F.freezeY_spec B' hB'
        refine ⟨h1, h2, fun U hU ↦ ?_, h4⟩
        have heq : G.swap.induce (B' : Set Y) (U : Set X) =
            (G.induce (U : Set X) (B' : Set Y)).swap := rfl
        rw [heq, quasiChainNumber_swap]
        exact h3 U hU
      freezeY_spec := fun A' hA' ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := F.freezeX_spec A' hA'
        refine ⟨h1, h2, fun W hW ↦ ?_, h4⟩
        have heq : G.swap.induce (W : Set Y) (A' : Set X) =
            (G.induce (A' : Set X) (W : Set Y)).swap := rfl
        rw [heq, quasiChainNumber_swap]
        exact h3 W hW }
  obtain ⟨bkt, hbkt⟩ := exists_leaf_buckets_left hk Fswap hB As hAs_body
    (fun A hA tA cA hbA hgt U hU hAU ↦ by
      obtain ⟨⟨x₁, hx₁, y₁, hy₁, h1⟩, ⟨x₂, hx₂, y₂, hy₂, h2⟩⟩ :=
        hAs_after A hA tA cA hbA hgt U hU hAU
      exact ⟨⟨y₁, hy₁, x₁, hx₁, h1⟩, ⟨y₂, hy₂, x₂, hx₂, h2⟩⟩)
  refine ⟨bkt, fun j ↦ ?_⟩
  have heq : (G.induce {x : X | ∃ A : F.DX, A ∈ As ∧ bkt A = j ∧ x ∈ A.1} (B : Set Y)).swap =
      G.swap.induce (B : Set Y) {x : X | ∃ A : F.DX, A ∈ As ∧ bkt A = j ∧ x ∈ A.1} := rfl
  rw [← quasiChainNumber_swap, heq]
  exact hbkt j

end CoreDecomposition

/-! ### 4. Core Decomposition When `3 ≤ k` and `(S.div t₀).2.card = 2 * d + 1` -/

/-- Explicit flip budget function `q_bound k d`. -/
@[expose]
def flipDecompositionQBound (k d : ℕ) : ℕ :=
  (2 * d + 1) + d * (2 * d + 1) * (2 * d + 1) + d * (2 * d + 1) + (2 * d + 1) + 1 +
    2 * ((2 * d + 1) * k + 1) * ((2 * d + 1) * k + 2) + 2 * d + 2

/-- `flipDecompositionQBound k d` is at least `2`. -/
theorem two_le_flipDecompositionQBound (k d : ℕ) : 2 ≤ flipDecompositionQBound k d := by
  simp only [flipDecompositionQBound]; omega

/-- `flipDecompositionQBound k d` is at least `2 * d`. -/
theorem two_mul_le_flipDecompositionQBound (k d : ℕ) : 2 * d ≤ flipDecompositionQBound k d := by
  simp only [flipDecompositionQBound]; omega

/-- `flipDecompositionQBound k d` dominates the sum of the seven rectangular flip-block budgets. -/
theorem seven_blocks_le_flipDecompositionQBound (k d : ℕ) :
    (2 * d + 1) + d * (2 * d + 1) * (2 * d + 1) + d * (2 * d + 1) + (2 * d + 1) + 1 +
      2 * ((2 * d + 1) * k + 1) * ((2 * d + 1) * k + 2) ≤ flipDecompositionQBound k d := by
  simp only [flipDecompositionQBound]; omega

/-- Explicit star-forest budget function `r_bound d`. -/
@[expose]
def flipDecompositionRBound (d : ℕ) : ℕ :=
  (2 * d * d + d + 2) * (2 * d * d + d + 2) * (4 * d + 3) +
    d * (2 * d + 1) * (2 * d + 1) + (2 * d + 1) * (2 * d + 1) + d * (2 * d + 1) * (2 * d + 1)

/-- `flipDecompositionRBound d` dominates the sum of the four star-forest block budgets. -/
theorem four_blocks_le_flipDecompositionRBound (d : ℕ) :
    (2 * d * d + d + 2) * (2 * d * d + d + 2) * (4 * d + 3) +
      d * (2 * d + 1) * (2 * d + 1) + (2 * d + 1) * (2 * d + 1) + d * (2 * d + 1) * (2 * d + 1) ≤
      flipDecompositionRBound d :=
  le_rfl

/-- Convert a list of at most `r` star-forest pairs `(UX, UY)` into `Fin r`-indexed functions by
padding unused indices with `(∅, ∅)`. -/
theorem exists_fin_forests_of_list {X Y : Type*} {DX : Finset (Finset X)} {DY : Finset (Finset Y)}
    {G G' : ColoredBipartiteGraph X Y} {k r : ℕ}
    (L : List (Set DX × Set DY)) (hlen : L.length ≤ r)
    (hcov : ∀ (A : DX) (B : DY), (G'.quotientGraph DX DY).Adj A B →
      ∃ p ∈ L, A ∈ p.1 ∧ B ∈ p.2)
    (hsf : ∀ p ∈ L, ((G'.quotientGraph DX DY).induce p.1 p.2).IsBipartiteStarForest)
    (hdrop : ∀ p ∈ L,
      ∀ S : ((G'.quotientGraph DX DY).induce p.1 p.2).toSimpleGraph.ConnectedComponent,
      (G.induce
        {x : X | ∃ A : p.1, Sum.inl A ∈ S.supp ∧ x ∈ A.1.1}
        {y : Y | ∃ B : p.2, Sum.inr B ∈ S.supp ∧ y ∈ B.1.1}).quasiChainNumber ≤ k - 1) :
    ∃ (UX : Fin r → Set DX) (UY : Fin r → Set DY),
      let H := G'.quotientGraph DX DY
      (∀ (A : DX) (B : DY), H.Adj A B → ∃ i : Fin r, A ∈ UX i ∧ B ∈ UY i) ∧
      (∀ i : Fin r, (H.induce (UX i) (UY i)).IsBipartiteStarForest) ∧
      (∀ (i : Fin r) (S : (H.induce (UX i) (UY i)).toSimpleGraph.ConnectedComponent),
        (G.induce
          {x : X | ∃ A : UX i, Sum.inl A ∈ S.supp ∧ x ∈ A.1.1}
          {y : Y | ∃ B : UY i, Sum.inr B ∈ S.supp ∧ y ∈ B.1.1}).quasiChainNumber ≤ k - 1) := by
  let UX (i : Fin r) : Set DX := if h : i.1 < L.length then (L[i.1]'h).1 else ∅
  let UY (i : Fin r) : Set DY := if h : i.1 < L.length then (L[i.1]'h).2 else ∅
  refine ⟨UX, UY, ?_, ?_, ?_⟩
  · intro A B hadj
    obtain ⟨p, hpL, hA, hB⟩ := hcov A B hadj
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hpL
    refine ⟨⟨idx, lt_of_lt_of_le hidx hlen⟩, ?_, ?_⟩
    · dsimp only [UX]; rw [dite_eq_left hidx]; exact hA
    · dsimp only [UY]; rw [dite_eq_left hidx]; exact hB
  · intro i
    by_cases hi : i.1 < L.length
    · have h1 : UX i = (L[i.1]'hi).1 := dite_eq_left hi
      have h2 : UY i = (L[i.1]'hi).2 := dite_eq_left hi
      rw [h1, h2]
      exact hsf _ (List.getElem_mem hi)
    · have h1 : UX i = ∅ := dite_eq_right hi
      have h2 : UY i = ∅ := dite_eq_right hi
      rw [h1, h2, isBipartiteStarForest_iff_forall_adj_unique]
      intro u; exact False.elim u.2
  · intro i S
    by_cases hi : i.1 < L.length
    · have h1 : UX i = (L[i.1]'hi).1 := dite_eq_left hi
      have h2 : UY i = (L[i.1]'hi).2 := dite_eq_left hi
      have hsub : ∀ {A₁ A₂ : Set DX} {B₁ B₂ : Set DY} (he1 : A₁ = A₂) (he2 : B₁ = B₂)
          (S₁ : ((G'.quotientGraph DX DY).induce A₁ B₁).toSimpleGraph.ConnectedComponent),
          (∀ S₂ : ((G'.quotientGraph DX DY).induce A₂ B₂).toSimpleGraph.ConnectedComponent,
            (G.induce
              {x : X | ∃ A : A₂, Sum.inl A ∈ S₂.supp ∧ x ∈ A.1.1}
              {y : Y | ∃ B : B₂, Sum.inr B ∈ S₂.supp ∧ y ∈ B.1.1}).quasiChainNumber ≤ k - 1) →
          (G.induce
            {x : X | ∃ A : A₁, Sum.inl A ∈ S₁.supp ∧ x ∈ A.1.1}
            {y : Y | ∃ B : B₁, Sum.inr B ∈ S₁.supp ∧ y ∈ B.1.1}).quasiChainNumber ≤ k - 1 := by
        intro A₁ A₂ B₁ B₂ he1 he2 S₁ h2'; subst he1; subst he2; exact h2' S₁
      exact hsub h1 h2 S (hdrop _ (List.getElem_mem hi))
    · have h1 : UX i = ∅ := dite_eq_right hi
      have hSX : {x : X | ∃ A : UX i, Sum.inl A ∈ S.supp ∧ x ∈ A.1.1} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        intro A; rw [h1] at A; exact False.elim A.2
      rw [hSX]
      rw [quasiChainNumber_le_iff]
      intro l hl
      cases l with
      | zero => exact Nat.zero_le _
      | succ l => obtain ⟨a, _, _⟩ := hl; exact False.elim (a 0).2

/-- Helper: component of an induced bipartite star forest centered on one side (either a single
vertex, a single edge, or a star with one `X`-part / one `Y`-part). -/
theorem star_component_sides {U V : Type*} {F : ColoredBipartiteGraph U V}
    (hsf : F.IsBipartiteStarForest) (S : F.toSimpleGraph.ConnectedComponent) :
    (∀ u₁ u₂ : U, Sum.inl u₁ ∈ S.supp → Sum.inl u₂ ∈ S.supp → u₁ = u₂) ∨
    (∀ v₁ v₂ : V, Sum.inr v₁ ∈ S.supp → Sum.inr v₂ ∈ S.supp → v₁ = v₂) := by
  obtain ⟨z, hzS, hstar⟩ := hsf S
  rcases z with u₀ | v₀
  · left
    intro u₁ u₂ h1 h2
    have heq1 : u₁ = u₀ := by
      by_contra hne
      exact (hstar (Sum.inl u₁) h1 (Sum.inl u₀) hzS).mpr (Or.inr ⟨rfl, fun h ↦ hne (Sum.inl.inj h)⟩)
    have heq2 : u₂ = u₀ := by
      by_contra hne
      exact (hstar (Sum.inl u₂) h2 (Sum.inl u₀) hzS).mpr (Or.inr ⟨rfl, fun h ↦ hne (Sum.inl.inj h)⟩)
    exact heq1.trans heq2.symm
  · right
    intro v₁ v₂ h1 h2
    have heq1 : v₁ = v₀ := by
      by_contra hne
      exact (hstar (Sum.inr v₁) h1 (Sum.inr v₀) hzS).mpr (Or.inr ⟨rfl, fun h ↦ hne (Sum.inr.inj h)⟩)
    have heq2 : v₂ = v₀ := by
      by_contra hne
      exact (hstar (Sum.inr v₂) h2 (Sum.inr v₀) hzS).mpr (Or.inr ⟨rfl, fun h ↦ hne (Sum.inr.inj h)⟩)
    exact heq1.trans heq2.symm

end ColoredBipartiteGraph

end PaperLib.SimpleGraph
