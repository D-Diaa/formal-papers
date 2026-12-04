module

public import PaperLib.Combinatorics.SimpleGraph.CopsAndRobber.Basic
public import PaperLib.Combinatorics.SimpleGraph.CliqueCover
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic.FinCases

/-!
# Domination Bounds, Clique-Cover Bounds, and Corner Reduction for Cop Number

This module extends `PaperLib.Combinatorics.SimpleGraph.CopsAndRobber.Basic` with domination,
independence, and clique-cover upper bounds on `PaperLib.SimpleGraph.classicalCopNumber`, together
with dominated-vertex (corner) invariance and clique-deletion bounds, all proved under standard
Lean axioms:

1. **Domination, independence, and clique-cover bounds**:
   every dominating set `S` captures in one round
   (`PaperLib.SimpleGraph.classicalCopNumber_le_ncard_of_isDominating`), yielding `c(G) ≤ α(G)`
   (`PaperLib.SimpleGraph.classicalCopNumber_le_indepNum`),
   `PaperLib.SimpleGraph.IsCliqueCoverable.classicalCopNumber_le`,
   and `c(G) ≤ θ(G)` (`PaperLib.SimpleGraph.classicalCopNumber_le_cliqueCoverNumber`).
2. **Corner invariance and clique deletion**:
   if `u ≠ v` satisfies `N_G[u] ⊆ N_G[v]` (`PaperLib.SimpleGraph.IsCorner G u v`), then retraction
   onto `{u}ᶜ` exhibits `G.induce {u}ᶜ` as a reflexive retract
   (`PaperLib.SimpleGraph.IsCorner.isRetract`) and preserves the classical cop number
   (`PaperLib.SimpleGraph.IsCorner.classicalCopNumber_induce_compl_singleton`).
   Moreover, deleting any clique `S` increases `c(G)` by at most `1`:
  `PaperLib.SimpleGraph.classicalCopNumber_le_classicalCopNumber_induce_compl_add_one_of_isClique`,
  `PaperLib.SimpleGraph.classicalCopNumber_le_classicalCopNumber_induce_compl_singleton_add_one`.
3. **Concrete benchmarks and witnesses**:
   graphs with a universal vertex satisfy `c(G) = 1`
   (`PaperLib.SimpleGraph.classicalCopNumber_eq_one_of_exists_universal`),
   the `4`-cycle satisfies `c(C_4) = 2` (`PaperLib.SimpleGraph.classicalCopNumber_cycleGraph_four`),
   and concrete positive and negative witnesses calibrate `PaperLib.SimpleGraph.IsCorner`.

## Main definitions

- `PaperLib.SimpleGraph.IsCorner`

## Main results

- `PaperLib.SimpleGraph.classicalCopNumber_le_ncard_of_isDominating`,
  `PaperLib.SimpleGraph.classicalCopNumber_le_indepNum`,
  `PaperLib.SimpleGraph.IsCliqueCoverable.classicalCopNumber_le`,
  `PaperLib.SimpleGraph.classicalCopNumber_le_cliqueCoverNumber`
- `PaperLib.SimpleGraph.isCorner_def`, `PaperLib.SimpleGraph.isCorner_iff`,
  `PaperLib.SimpleGraph.IsCorner.adj`, `PaperLib.SimpleGraph.IsCorner.isRetract`,
  `PaperLib.SimpleGraph.IsCorner.classicalCopNumber_induce_compl_singleton`
- `PaperLib.SimpleGraph.classicalCopNumber_le_classicalCopNumber_induce_compl_add_one_of_isClique`,
  `PaperLib.SimpleGraph.classicalCopNumber_le_classicalCopNumber_induce_compl_singleton_add_one`
- `PaperLib.SimpleGraph.classicalCopNumber_eq_one_of_exists_universal`,
  `PaperLib.SimpleGraph.classicalCopNumber_cycleGraph_four`

## References

- R. Nowakowski and P. Winkler, *Vertex-to-vertex pursuit in a graph*, Discrete Math. **43**
  (1983), 235–239, doi:10.1016/0012-365x(83)90160-7.
- M. Aigner and M. Fromme, *A game of cops and robbers*, Discrete Appl. Math. **8** (1984), no. 1,
  1–12, doi:10.1016/0166-218x(84)90073-8.
- A. Bonato and R. Nowakowski, *The Game of Cops and Robbers on Graphs*, Student Mathematical
  Library, vol. 61, American Mathematical Society, 2011, doi:10.1090/stml/061.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Domination, Independence, and Clique-Cover Upper Bounds -/

section Bounds
variable {V : Type*}

/-- Placing one cop on each vertex of a dominating set `S` captures any robber in at most one
round, giving `classicalCopNumber G ≤ S.ncard`. -/
theorem classicalCopNumber_le_ncard_of_isDominating [Finite V] {G : SimpleGraph V} {S : Set V}
    (hdom : ∀ v : V, v ∈ S ∨ ∃ u ∈ S, G.Adj u v) :
    classicalCopNumber G ≤ S.ncard := by
  classical
  have _ := Fintype.ofFinite V
  by_cases hV : IsEmpty V
  · rw [classicalCopNumber_eq_zero_of_isEmpty]; exact Nat.zero_le _
  rw [not_isEmpty_iff] at hV
  let sF : Finset V := S.toFinite.toFinset
  have hsF_coe : (sF : Set V) = S := Set.Finite.coe_toFinset _
  have hsF_card : sF.card = S.ncard := by rw [← hsF_coe, Set.ncard_coe_finset]
  rw [← hsF_card]
  let e : Fin sF.card ≃ sF := (Fintype.equivFinOfCardEq (Fintype.card_coe sF)).symm
  refine classicalCopNumber_le_of_isClassicalCopWin ⟨fun i ↦ (e i).1, fun r₀ ↦ ?_⟩
  rcases hdom r₀ with hrS | ⟨u, huS, hur⟩
  · have hru : r₀ ∈ sF := Finset.mem_coe.mp (by rw [hsF_coe]; exact hrS)
    exact CopCapturesFrom.of_mem_range ⟨e.symm ⟨r₀, hru⟩, by simp⟩
  · have huF : u ∈ sF := Finset.mem_coe.mp (by rw [hsF_coe]; exact huS)
    let i₀ : Fin sF.card := e.symm ⟨u, huF⟩
    have hi₀ : (e i₀).1 = u := by simp [i₀]
    refine CopCapturesFrom.of_copMove_capture
      (c' := Function.update (fun i ↦ (e i).1) i₀ r₀) (fun i ↦ ?_) ⟨i₀, by simp⟩
    by_cases hi : i = i₀
    · subst hi; simp [hi₀, hur]
    · simp [hi]

/-- For every finite simple graph `G`, `c(G) ≤ α(G)`. -/
theorem classicalCopNumber_le_indepNum [Finite V] (G : SimpleGraph V) :
    classicalCopNumber G ≤ G.indepNum := by
  classical
  have _ := Fintype.ofFinite V
  obtain ⟨S, hSindep, hScard⟩ := G.exists_isNIndepSet_indepNum
  rw [← hScard, ← Set.ncard_coe_finset]
  refine classicalCopNumber_le_ncard_of_isDominating (G := G) (S := (S : Set V)) fun v ↦ ?_
  by_cases hv : v ∈ S
  · exact .inl hv
  · refine .inr ?_
    by_contra hno
    push Not at hno
    have hinsert : G.IsIndepSet (insert v S : Finset V) := by
      intro x hx y hy hxy
      rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
      · exact (hxy rfl).elim
      · exact fun hadj ↦ hno y hyS hadj.symm
      · exact fun hadj ↦ hno x hxS hadj
      · exact hSindep hxS hyS hxy
    have hlt : S.card < (insert v S).card := Finset.card_lt_card (Finset.ssubset_insert hv)
    have hle := hinsert.card_le_indepNum
    omega

/-- Every `k`-clique-coverable finite simple graph satisfies `c(G) ≤ k`. -/
theorem IsCliqueCoverable.classicalCopNumber_le [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : IsCliqueCoverable G k) : classicalCopNumber G ≤ k :=
  (classicalCopNumber_le_indepNum G).trans h.indepNum_le

/-- For every finite simple graph `G`, `c(G) ≤ θ(G)`. -/
theorem classicalCopNumber_le_cliqueCoverNumber [Finite V] (G : SimpleGraph V) :
    (classicalCopNumber G : ℕ∞) ≤ cliqueCoverNumber G := by
  rw [← ENat.natCast_toNat (cliqueCoverNumber_ne_top_of_finite G)]
  exact Nat.cast_le.mpr
    (IsCliqueCoverable.classicalCopNumber_le (isCliqueCoverable_toNat_cliqueCoverNumber G))

end Bounds

/-! ### 2. Corner Invariance and Clique Deletion -/

section CornerAndDeletion
variable {V : Type*}

/-- A vertex `u` is a **corner** dominated by `v` in `G` if `u ≠ v` and every vertex in the closed
neighborhood `N_G[u]` lies in `N_G[v]`. -/
@[expose] def IsCorner (G : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ ∀ w : V, (w = u ∨ G.Adj u w) → (w = v ∨ G.Adj v w)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsCorner`. -/
lemma isCorner_def (G : SimpleGraph V) (u v : V) :
    IsCorner G u v = (u ≠ v ∧ ∀ w : V, (w = u ∨ G.Adj u w) → (w = v ∨ G.Adj v w)) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsCorner`. -/
@[grind =]
theorem isCorner_iff {G : SimpleGraph V} {u v : V} :
    IsCorner G u v ↔ u ≠ v ∧ ∀ w : V, (w = u ∨ G.Adj u w) → (w = v ∨ G.Adj v w) := Iff.rfl

/-- If `u` is a corner dominated by `v`, then `u` and `v` are adjacent. -/
theorem IsCorner.adj {G : SimpleGraph V} {u v : V} (h : IsCorner G u v) : G.Adj u v := by
  rcases h.2 u (.inl rfl) with rfl | hvu
  · exact (h.1 rfl).elim
  · exact hvu.symm

private noncomputable def cornerRetractMap {V : Type*} (u v : V) (huv : u ≠ v) :
    V → ({u}ᶜ : Set V) := by
  classical
  exact fun w ↦ if hw : w ∈ ({u}ᶜ : Set V) then ⟨w, hw⟩ else ⟨v, huv.symm⟩

private lemma cornerRetractMap_of_ne {V : Type*} {u v : V} (huv : u ≠ v)
    {w : V} (hw : w ≠ u) : cornerRetractMap u v huv w = ⟨w, hw⟩ := by
  classical
  dsimp [cornerRetractMap]
  split_ifs with h
  · rfl
  · exact (h hw).elim

private lemma cornerRetractMap_self {V : Type*} {u v : V} (huv : u ≠ v) :
    cornerRetractMap u v huv u = ⟨v, huv.symm⟩ := by
  classical
  dsimp [cornerRetractMap]
  split_ifs with h
  · exact (h rfl).elim
  · rfl

private lemma cornerRetractMap_isLegalMove {G : SimpleGraph V} {u v : V} (h : IsCorner G u v)
    {a b : V} (hab : IsLegalMove G a b) :
    IsLegalMove (G.induce ({u}ᶜ : Set V))
      (cornerRetractMap u v h.1 a) (cornerRetractMap u v h.1 b) := by
  rcases hab with rfl | hab'
  · exact .inl rfl
  · by_cases ha : a = u
    · have hbu : b ≠ u := (ha ▸ hab').ne.symm
      rw [ha, cornerRetractMap_self, cornerRetractMap_of_ne h.1 hbu]
      rcases h.2 b (.inr (ha ▸ hab')) with hbv | hvb
      · exact .inl (Subtype.ext hbv.symm)
      · exact .inr hvb
    · rw [cornerRetractMap_of_ne h.1 ha]
      by_cases hb : b = u
      · rw [hb, cornerRetractMap_self]
        rcases h.2 a (.inr (hb ▸ hab'.symm)) with hbv | hva
        · exact .inl (Subtype.ext hbv)
        · exact .inr hva.symm
      · rw [cornerRetractMap_of_ne h.1 hb]
        exact .inr hab'

/-- If `u` is a corner dominated by `v`, then `G.induce {u}ᶜ` is a reflexive retract of `G` via
the map sending `u` to `v`. -/
theorem IsCorner.isRetract {G : SimpleGraph V} {u v : V} (h : IsCorner G u v) :
    IsRetract G (G.induce ({u}ᶜ : Set V)) :=
  ⟨cornerRetractMap u v h.1, Embedding.induce ({u}ᶜ : Set V),
    fun w ↦ cornerRetractMap_of_ne h.1 w.2,
    fun _ _ hadj ↦ cornerRetractMap_isLegalMove h (.inr hadj)⟩

/-- **Corner invariance**: removing a corner `u` preserves the classical cop number
(`c(G - u) = c(G)`). -/
theorem IsCorner.classicalCopNumber_induce_compl_singleton [Finite V] {G : SimpleGraph V}
    {u v : V} (h : IsCorner G u v) :
    classicalCopNumber (G.induce ({u}ᶜ : Set V)) = classicalCopNumber G := by
  classical
  have _ := Fintype.ofFinite V
  let U := ({u}ᶜ : Set V)
  let Gu := G.induce U
  have hvU : v ∈ U := h.1.symm
  let π : V → U := cornerRetractMap u v h.1
  refine le_antisymm h.isRetract.classicalCopNumber_le ?_
  obtain ⟨c₀, hc₀⟩ := isClassicalCopWin_classicalCopNumber Gu
  refine classicalCopNumber_le_of_isClassicalCopWin ⟨fun i ↦ (c₀ i).1, fun r₀ ↦ ?_⟩
  suffices ∀ {c : Fin (classicalCopNumber Gu) → U} {r : U},
      CopCapturesFrom Gu c r →
      ∀ w : V, π w = r → CopCapturesFrom G (fun i ↦ (c i).1) w from
    this (hc₀ (π r₀)) r₀ rfl
  intro c r hcap
  induction hcap with
  | @step c r c' hmove _ ih =>
    intro w hw
    have hmoveG : IsLegalCopMove G (fun i ↦ (c i).1) (fun i ↦ (c' i).1) := fun i ↦ by
      rcases hmove i with hEq | hAdj
      · exact .inl (congrArg Subtype.val hEq)
      · exact .inr hAdj
    refine .step (fun i ↦ (c' i).1) hmoveG fun hw_cap w' hw' ↦ ?_
    by_cases hv_range : (⟨v, hvU⟩ : U) ∈ Set.range c'
    · obtain ⟨i₀, hi₀⟩ := hv_range
      have hc'v : (c' i₀).1 = v := congrArg Subtype.val hi₀
      by_cases hwu : w = u
      · have hadj_u : w' = u ∨ G.Adj u w' := (hwu ▸ hw').imp Eq.symm id
        rcases h.2 w' hadj_u with hvu | hvw'
        · exact CopCapturesFrom.of_mem_range ⟨i₀, hc'v.trans hvu.symm⟩
        · refine CopCapturesFrom.of_copMove_capture
            (c' := Function.update (fun i ↦ (c' i).1) i₀ w') (fun i ↦ ?_) ⟨i₀, by simp⟩
          by_cases hi : i = i₀
          · subst hi; simp [hc'v, hvw']
          · simp [hi]
      · have hr_not : r ∉ Set.range c' := by
          rintro ⟨i, hi⟩
          have hπw : π w = ⟨w, hwu⟩ := cornerRetractMap_of_ne h.1 hwu
          exact hw_cap ⟨i, congrArg Subtype.val ((hi.trans hw.symm).trans hπw)⟩
        by_cases hw'u : w' = u
        · refine CopCapturesFrom.of_copMove_capture
            (c' := Function.update (fun i ↦ (c' i).1) i₀ w') (fun i ↦ ?_) ⟨i₀, by simp⟩
          by_cases hi : i = i₀
          · subst hi; simp [hc'v, hw'u, h.adj.symm]
          · simp [hi]
        · have hπ_step' : IsLegalMove Gu r (π w') := by
            dsimp only [π, Gu, U]; rw [← hw]
            exact cornerRetractMap_isLegalMove h hw'
          exact ih hr_not (π w') hπ_step' w' rfl
    · have hr_not : r ∉ Set.range c' := by
        rintro ⟨i, hi⟩
        by_cases hwu : w = u
        · have hπw : π w = ⟨v, hvU⟩ := hwu ▸ cornerRetractMap_self h.1
          exact hv_range ⟨i, (hi.trans hw.symm).trans hπw⟩
        · have hπw : π w = ⟨w, hwu⟩ := cornerRetractMap_of_ne h.1 hwu
          exact hw_cap ⟨i, congrArg Subtype.val ((hi.trans hw.symm).trans hπw)⟩
      have hπ_step' : IsLegalMove Gu r (π w') := by
        dsimp only [π, Gu, U]; rw [← hw]
        exact cornerRetractMap_isLegalMove h hw'
      exact ih hr_not (π w') hπ_step' w' rfl

/-- Deleting a clique `S` increases the classical cop number by at most `1`: one guard cop
stationed on `S` prevents the robber from entering `S` while `classicalCopNumber (G.induce Sᶜ)`
cops capture on `Sᶜ`. -/
theorem classicalCopNumber_le_classicalCopNumber_induce_compl_add_one_of_isClique [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : G.IsClique S) :
    classicalCopNumber G ≤ classicalCopNumber (G.induce Sᶜ) + 1 := by
  classical
  have _ := Fintype.ofFinite V
  by_cases hV : IsEmpty V
  · rw [classicalCopNumber_eq_zero_of_isEmpty]; exact Nat.zero_le _
  rw [not_isEmpty_iff] at hV
  by_cases hS_empty : S = ∅
  · subst hS_empty
    have e : G.induce (∅ : Set V)ᶜ ≃g G :=
      { toFun := Subtype.val
        invFun := fun v ↦ ⟨v, Set.notMem_empty v⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    rw [Iso.classicalCopNumber_eq e]
    exact Nat.le_add_right _ 1
  obtain ⟨s₀, hs₀⟩ := Set.nonempty_iff_ne_empty.mpr hS_empty
  by_cases hSc_empty : IsEmpty (Sᶜ : Set V)
  · have hdom : ∀ v : V, v ∈ ({s₀} : Set V) ∨ ∃ u ∈ ({s₀} : Set V), G.Adj u v := fun v ↦ by
      have hvS : v ∈ S := by
        by_contra hvSc
        exact hSc_empty.false ⟨v, hvSc⟩
      by_cases hvs : v = s₀
      · exact .inl hvs
      · exact .inr ⟨s₀, rfl, hS hs₀ hvS (Ne.symm hvs)⟩
    calc classicalCopNumber G ≤ ({s₀} : Set V).ncard :=
          classicalCopNumber_le_ncard_of_isDominating hdom
      _ = 1 := Set.ncard_singleton s₀
      _ ≤ classicalCopNumber (G.induce Sᶜ) + 1 := Nat.le_add_left 1 _
  rw [not_isEmpty_iff] at hSc_empty
  let k := classicalCopNumber (G.induce Sᶜ)
  obtain ⟨c₀, hc₀⟩ := isClassicalCopWin_classicalCopNumber (G.induce Sᶜ)
  let lift (c : Fin k → (Sᶜ : Set V)) : Fin (k + 1) → V :=
    Fin.snoc (fun i ↦ (c i).1) s₀
  refine classicalCopNumber_le_of_isClassicalCopWin ⟨lift c₀, fun r₀ ↦ ?_⟩
  by_cases hr₀S : r₀ ∈ S
  · by_cases hr₀_eq : r₀ = s₀
    · exact CopCapturesFrom.of_mem_range ⟨Fin.last k, by simp [lift, hr₀_eq]⟩
    · refine CopCapturesFrom.of_copMove_capture
        (c' := Function.update (lift c₀) (Fin.last k) r₀) (fun i ↦ ?_) ⟨Fin.last k, by simp⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [lift, hS hs₀ hr₀S (Ne.symm hr₀_eq)]
      · simp [lift]
  · suffices ∀ {c : Fin k → (Sᶜ : Set V)} {r : (Sᶜ : Set V)},
        CopCapturesFrom (G.induce Sᶜ) c r →
        CopCapturesFrom G (lift c) r.1 from
      this (hc₀ ⟨r₀, hr₀S⟩)
    intro c r hcap
    induction hcap with
    | @step c r c' hmove _ ih =>
      have hmove' : IsLegalCopMove G (lift c) (lift c') := fun i ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · exact .inl (by simp [lift])
        · rcases hmove j with hEq | hAdj
          · exact .inl (by simp [lift, hEq])
          · exact .inr (by simp only [lift, Fin.snoc_castSucc]; exact hAdj)
      refine .step (lift c') hmove' fun hr_not w' hw' ↦ ?_
      by_cases hw'S : w' ∈ S
      · by_cases hw'_eq : w' = s₀
        · exact CopCapturesFrom.of_mem_range ⟨Fin.last k, by simp [lift, hw'_eq]⟩
        · refine CopCapturesFrom.of_copMove_capture
            (c' := Function.update (lift c') (Fin.last k) w')
            (fun i ↦ ?_) ⟨Fin.last k, by simp⟩
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp [lift, hS hs₀ hw'S (Ne.symm hw'_eq)]
          · simp [lift]
      · have hr_not_c' : r ∉ Set.range c' := by
          rintro ⟨j, rfl⟩
          exact hr_not ⟨j.castSucc, by simp [lift]⟩
        have hadj' : IsLegalMove (G.induce Sᶜ) r ⟨w', hw'S⟩ := by
          rcases hw' with hEq | hAdj
          · exact .inl (Subtype.ext hEq)
          · exact .inr hAdj
        exact ih hr_not_c' ⟨w', hw'S⟩ hadj'

/-- Deleting a single vertex increases the classical cop number by at most `1`. -/
theorem classicalCopNumber_le_classicalCopNumber_induce_compl_singleton_add_one [Finite V]
    (G : SimpleGraph V) (v : V) :
    classicalCopNumber G ≤ classicalCopNumber (G.induce ({v}ᶜ : Set V)) + 1 :=
  classicalCopNumber_le_classicalCopNumber_induce_compl_add_one_of_isClique
    (G.isClique_singleton v)

end CornerAndDeletion

/-! ### 3. Concrete Benchmarks and Witnesses -/

section Benchmarks
variable {V : Type*}

/-- Any finite simple graph possessing a universal vertex has classical cop number `1`. -/
theorem classicalCopNumber_eq_one_of_exists_universal [Finite V] {G : SimpleGraph V}
    (huniv : ∃ v₀ : V, ∀ v : V, v ≠ v₀ → G.Adj v₀ v) :
    classicalCopNumber G = 1 := by
  obtain ⟨v₀, hv₀⟩ := huniv
  have _ : Nonempty V := ⟨v₀⟩
  refine le_antisymm ?_ (one_le_classicalCopNumber G)
  have hdom : ∀ v : V, v ∈ ({v₀} : Set V) ∨ ∃ u ∈ ({v₀} : Set V), G.Adj u v := fun v ↦ by
    by_cases hv : v = v₀
    · exact .inl hv
    · exact .inr ⟨v₀, rfl, hv₀ v hv⟩
  calc classicalCopNumber G ≤ ({v₀} : Set V).ncard :=
        classicalCopNumber_le_ncard_of_isDominating hdom
    _ = 1 := Set.ncard_singleton v₀

/-- The `4`-cycle `cycleGraph 4` has classical cop number `2`. -/
theorem classicalCopNumber_cycleGraph_four : classicalCopNumber (cycleGraph 4) = 2 := by
  refine le_antisymm ?_ (two_le_classicalCopNumber_cycleGraph (by decide))
  refine classicalCopNumber_le_of_isClassicalCopWin ⟨![0, 2], fun r₀ ↦ ?_⟩
  fin_cases r₀
  · exact CopCapturesFrom.of_mem_range ⟨0, rfl⟩
  · refine CopCapturesFrom.of_copMove_capture (c' := ![1, 2]) (fun i ↦ ?_) ⟨0, rfl⟩
    fin_cases i; exacts [.inr (by decide), .inl rfl]
  · exact CopCapturesFrom.of_mem_range ⟨1, rfl⟩
  · refine CopCapturesFrom.of_copMove_capture (c' := ![3, 2]) (fun i ↦ ?_) ⟨0, rfl⟩
    fin_cases i; exacts [.inr (by decide), .inl rfl]

/-- Witness: there exists a non-complete finite simple graph possessing a corner vertex. -/
theorem exists_isCorner_non_complete :
    ∃ (G : SimpleGraph (Fin 4)), G ≠ ⊤ ∧ ∃ u v : Fin 4, IsCorner G u v := by
  let G : SimpleGraph (Fin 4) :=
    fromEdgeSet {s(0, 1), s(1, 2), s(2, 3)}
  refine ⟨G, ?_, 0, 1, by decide, fun w hw ↦ ?_⟩
  · intro htop
    have hadj : G.Adj 0 2 := htop ▸ (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 2)
    revert hadj; decide
  · fin_cases w <;> revert hw <;> decide

/-- Sharpness witness: the `4`-cycle `cycleGraph 4` has no corner vertex. -/
theorem not_exists_isCorner_cycleGraph_four :
    ¬ ∃ u v : Fin 4, IsCorner (cycleGraph 4) u v := by
  rintro ⟨u, v, huv, hdom⟩
  have hall : ∀ x y : Fin 4, x ≠ y →
      ∃ w : Fin 4, (w = x ∨ (cycleGraph 4).Adj x w) ∧ ¬ (w = y ∨ (cycleGraph 4).Adj y w) := by
    decide
  obtain ⟨w, hwx, hwy⟩ := hall u v huv
  exact hwy (hdom w hwx)

end Benchmarks

end PaperLib.SimpleGraph
