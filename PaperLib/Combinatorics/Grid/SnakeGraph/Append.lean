module

public import PaperLib.Combinatorics.Grid.SnakeGraph.Orientation

/-!
# Inductive Tile-Extension Bijections for Snake Graphs

Canonical decompositions of perfect matchings of a snake graph $\mathcal{G}(dirs ++ [dr])$
($dr \in \{\mathrm{north}, \mathrm{east}\}$) into extensions matching the two new boundary vertices
with each other (`extendNorthFree`, `extendEastFree`) and extensions splicing the former boundary
edge into the two parallel sides of the appended tile (`extendNorthShared`, `extendEastShared`),
together with the induced edge-set transformation formulas.

## Main declarations

- `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.extendNorthFree`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.extendNorthShared`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.extendEastFree`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.extendEastShared`
- `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.appendNorthEquiv`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.appendEastEquiv`
- `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.edgeSet_extendNorthFree`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.edgeSet_extendNorthShared`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.edgeSet_extendEastFree`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.edgeSet_extendEastShared`
-/

public section

open Finset
open Combinatorics.Grid

namespace PaperLib.Combinatorics.SnakeGraph

namespace SnakePerfectMatching

/-! ### 1. Generic Two-Vertex Extension and Splice Operations -/

section VertexPairOps

private lemma eq_of_mem_insert_insert {α : Type*} [DecidableEq α] {x u v : α} {S : Finset α}
    (hx : x ∈ (insert u (insert v S) : Finset α)) (hxu : x ≠ u) (hxv : x ≠ v) : x ∈ S := by
  rcases Finset.mem_insert.mp hx with rfl | hx1
  · exact (hxu rfl).elim
  · rcases Finset.mem_insert.mp hx1 with rfl | hx2
    · exact (hxv rfl).elim
    · exact hx2

private def insertPairFun {α : Type*} [DecidableEq α] {S : Finset α} {u v : α}
    (P : TauCeti.PerfectMatching S) (x : (insert u (insert v S) : Finset α)) :
    (insert u (insert v S) : Finset α) :=
  if hxu : x.1 = u then ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_self v S)⟩
  else if hxv : x.1 = v then ⟨u, Finset.mem_insert_self u (insert v S)⟩
  else
    let hxS : x.1 ∈ S := eq_of_mem_insert_insert x.2 hxu hxv
    ⟨(P.val ⟨x.1, hxS⟩).1,
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (P.val ⟨x.1, hxS⟩).2)⟩

private def insertPairPM {α : Type*} [DecidableEq α] {S : Finset α} {u v : α}
    (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) (P : TauCeti.PerfectMatching S) :
    TauCeti.PerfectMatching (insert u (insert v S) : Finset α) :=
  TauCeti.PerfectMatching.ofInvolutive (f := insertPairFun P)
    (fun x ↦ by
      by_cases h1 : x.1 = u
      · simp only [insertPairFun, h1, ↓reduceDIte, huv.symm]
        exact Subtype.ext h1.symm
      · by_cases h2 : x.1 = v
        · simp only [insertPairFun, h2, ↓reduceDIte, huv.symm]
          exact Subtype.ext h2.symm
        · have hmem := eq_of_mem_insert_insert x.2 h1 h2
          have hp := (P.val ⟨x.1, hmem⟩).2
          have hpu : (P.val ⟨x.1, hmem⟩).1 ≠ u := fun h ↦ hu (h ▸ hp)
          have hpv : (P.val ⟨x.1, hmem⟩).1 ≠ v := fun h ↦ hv (h ▸ hp)
          have hstep : insertPairFun P x =
              ⟨(P.val ⟨x.1, hmem⟩).1,
                Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)⟩ := by
            simp only [insertPairFun, h1, h2, ↓reduceDIte]
          rw [hstep]
          apply Subtype.ext
          simp only [insertPairFun, hpu, hpv, ↓reduceDIte]
          exact congrArg Subtype.val (P.apply_apply ⟨x.1, hmem⟩))
    (fun x h ↦ by
      by_cases h1 : x.1 = u
      · simp only [insertPairFun, h1, ↓reduceDIte] at h
        exact huv (h1.symm.trans (congrArg Subtype.val h).symm)
      · by_cases h2 : x.1 = v
        · simp only [insertPairFun, h2, ↓reduceDIte, huv.symm] at h
          exact huv ((congrArg Subtype.val h).trans h2)
        · simp only [insertPairFun, h1, h2, ↓reduceDIte] at h
          have hval : (P.val ⟨x.1, eq_of_mem_insert_insert x.2 h1 h2⟩).1 = x.1 :=
            congrArg Subtype.val h
          exact P.apply_ne ⟨x.1, eq_of_mem_insert_insert x.2 h1 h2⟩ (Subtype.ext hval))

private lemma insertPairPM_val_apply {α : Type*} [DecidableEq α] {S : Finset α} {u v : α}
    (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) (P : TauCeti.PerfectMatching S)
    (x : (insert u (insert v S) : Finset α)) :
    ((insertPairPM hu hv huv P).val x).1 = (insertPairFun P x).1 :=
  congrArg Subtype.val (TauCeti.PerfectMatching.ofInvolutive_apply (f := insertPairFun P) _ _ x)

private def restrictPairFun {α : Type*} [DecidableEq α] {S : Finset α} {u v : α}
    (hu : u ∉ S) (hv : v ∉ S)
    (Q : TauCeti.PerfectMatching (insert u (insert v S) : Finset α))
    (hq : Q.val ⟨u, Finset.mem_insert_self u (insert v S)⟩ =
      ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_self v S)⟩)
    (x : S) : S :=
  ⟨(Q.val ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x.2)⟩).1, by
    have hmem := (Q.val ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x.2)⟩).2
    refine eq_of_mem_insert_insert hmem ?_ ?_
    · intro hxu
      have hx1 : Q.val ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x.2)⟩ =
          ⟨u, Finset.mem_insert_self u (insert v S)⟩ := Subtype.ext hxu
      have hback : x.1 = v := by
        have h := congrArg (fun z ↦ (Q.val z).1) hx1
        rw [Q.apply_apply, hq] at h
        exact h
      exact hv (hback ▸ x.2)
    · intro hxv
      have hx1 : Q.val ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x.2)⟩ =
          ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_self v S)⟩ := Subtype.ext hxv
      have hq' := Q.apply_eq_of_apply_eq hq
      have hback : x.1 = u := by
        have h := congrArg (fun z ↦ (Q.val z).1) hx1
        rw [Q.apply_apply, hq'] at h
        exact h
      exact hu (hback ▸ x.2)⟩

private def restrictPairPM {α : Type*} [DecidableEq α] {S : Finset α} {u v : α}
    (hu : u ∉ S) (hv : v ∉ S)
    (Q : TauCeti.PerfectMatching (insert u (insert v S) : Finset α))
    (hq : Q.val ⟨u, Finset.mem_insert_self u (insert v S)⟩ =
      ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_self v S)⟩) :
    TauCeti.PerfectMatching S :=
  TauCeti.PerfectMatching.ofInvolutive (f := restrictPairFun hu hv Q hq)
    (fun x ↦ by
      apply Subtype.ext
      dsimp only [restrictPairFun]
      exact congrArg Subtype.val
        (Q.apply_apply ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x.2)⟩))
    (fun x h ↦ by
      have hval : (Q.val ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x.2)⟩).1 = x.1 :=
        congrArg Subtype.val h
      exact Q.apply_ne ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x.2)⟩
        (Subtype.ext hval))

private lemma restrictPairPM_val_apply {α : Type*} [DecidableEq α] {S : Finset α} {u v : α}
    (hu : u ∉ S) (hv : v ∉ S) (Q : TauCeti.PerfectMatching (insert u (insert v S) : Finset α))
    (hq : Q.val ⟨u, Finset.mem_insert_self u (insert v S)⟩ =
      ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_self v S)⟩) (x : S) :
    ((restrictPairPM hu hv Q hq).val x).1 =
      (Q.val ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x.2)⟩).1 :=
  congrArg Subtype.val
    (TauCeti.PerfectMatching.ofInvolutive_apply (f := restrictPairFun hu hv Q hq) _ _ x)

private def splicePairFun {α : Type*} [DecidableEq α] {S : Finset α} {w t u v : α}
    (hw : w ∈ S) (ht : t ∈ S)
    (P : TauCeti.PerfectMatching S) (x : (insert u (insert v S) : Finset α)) :
    (insert u (insert v S) : Finset α) :=
  if hxu : x.1 = u then ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)⟩
  else if hxv : x.1 = v then ⟨t, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)⟩
  else if x.1 = w then ⟨u, Finset.mem_insert_self u (insert v S)⟩
  else if x.1 = t then ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_self v S)⟩
  else
    let hxS : x.1 ∈ S := eq_of_mem_insert_insert x.2 hxu hxv
    ⟨(P.val ⟨x.1, hxS⟩).1,
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (P.val ⟨x.1, hxS⟩).2)⟩

private def splicePairPM {α : Type*} [DecidableEq α] {S : Finset α} {w t u v : α}
    (hw : w ∈ S) (ht : t ∈ S) (hwt : w ≠ t) (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v)
    (P : TauCeti.PerfectMatching S) (hmatch : P.val ⟨w, hw⟩ = ⟨t, ht⟩) :
    TauCeti.PerfectMatching (insert u (insert v S) : Finset α) :=
  TauCeti.PerfectMatching.ofInvolutive (f := splicePairFun hw ht P)
    (fun x ↦ by
      have hwu : w ≠ u := fun h ↦ hu (h ▸ hw)
      have hwv : w ≠ v := fun h ↦ hv (h ▸ hw)
      have htu : t ≠ u := fun h ↦ hu (h ▸ ht)
      have htv : t ≠ v := fun h ↦ hv (h ▸ ht)
      have htw : t ≠ w := hwt.symm
      by_cases h1 : x.1 = u
      · simp only [splicePairFun, h1, ↓reduceDIte, hwu, hwv, ↓reduceIte]
        exact Subtype.ext h1.symm
      · by_cases h2 : x.1 = v
        · simp only [splicePairFun, h2, ↓reduceDIte, huv.symm, htu, htv, htw, ↓reduceIte]
          exact Subtype.ext h2.symm
        · by_cases h3 : x.1 = w
          · simp only [splicePairFun, h3, ↓reduceDIte, hwu, hwv, ↓reduceIte]
            exact Subtype.ext h3.symm
          · by_cases h4 : x.1 = t
            · simp only [splicePairFun, h4, ↓reduceDIte, htu, htv, htw, huv.symm, ↓reduceIte]
              exact Subtype.ext h4.symm
            · have hxS := eq_of_mem_insert_insert x.2 h1 h2
              have hp := (P.val ⟨x.1, hxS⟩).2
              have hpu : (P.val ⟨x.1, hxS⟩).1 ≠ u := fun h ↦ hu (h ▸ hp)
              have hpv : (P.val ⟨x.1, hxS⟩).1 ≠ v := fun h ↦ hv (h ▸ hp)
              have hpw : (P.val ⟨x.1, hxS⟩).1 ≠ w := fun h ↦ by
                have h1' : P.val ⟨x.1, hxS⟩ = ⟨w, hw⟩ := Subtype.ext h
                have h2' := congrArg (fun z ↦ (P.val z).1) h1'
                rw [P.apply_apply, hmatch] at h2'
                exact h4 h2'
              have hpt : (P.val ⟨x.1, hxS⟩).1 ≠ t := fun h ↦ by
                have h1' : P.val ⟨x.1, hxS⟩ = ⟨t, ht⟩ := Subtype.ext h
                have h2' := congrArg (fun z ↦ (P.val z).1) h1'
                rw [P.apply_apply, P.apply_eq_of_apply_eq hmatch] at h2'
                exact h3 h2'
              have hstep : splicePairFun hw ht P x =
                  ⟨(P.val ⟨x.1, hxS⟩).1,
                    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)⟩ := by
                simp only [splicePairFun, h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte]
              rw [hstep]
              apply Subtype.ext
              simp only [splicePairFun, hpu, hpv, hpw, hpt, ↓reduceDIte, ↓reduceIte]
              exact congrArg Subtype.val (P.apply_apply ⟨x.1, hxS⟩))
    (fun x h ↦ by
      have hwu : w ≠ u := fun h' ↦ hu (h' ▸ hw)
      have hwv : w ≠ v := fun h' ↦ hv (h' ▸ hw)
      have htu : t ≠ u := fun h' ↦ hu (h' ▸ ht)
      have htv : t ≠ v := fun h' ↦ hv (h' ▸ ht)
      have htw : t ≠ w := hwt.symm
      by_cases h1 : x.1 = u
      · simp only [splicePairFun, h1, ↓reduceDIte] at h
        exact hwu ((congrArg Subtype.val h).trans h1)
      · by_cases h2 : x.1 = v
        · simp only [splicePairFun, h2, ↓reduceDIte, huv.symm] at h
          exact htv ((congrArg Subtype.val h).trans h2)
        · by_cases h3 : x.1 = w
          · simp only [splicePairFun, h3, ↓reduceDIte, hwu, hwv, ↓reduceIte] at h
            exact hwu (h3.symm.trans (congrArg Subtype.val h).symm)
          · by_cases h4 : x.1 = t
            · simp only [splicePairFun, h4, ↓reduceDIte, htu, htv, htw, ↓reduceIte] at h
              exact htv (h4.symm.trans (congrArg Subtype.val h).symm)
            · simp only [splicePairFun, h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte] at h
              have hval : (P.val ⟨x.1, eq_of_mem_insert_insert x.2 h1 h2⟩).1 = x.1 :=
                congrArg Subtype.val h
              exact P.apply_ne ⟨x.1, eq_of_mem_insert_insert x.2 h1 h2⟩ (Subtype.ext hval))

private lemma splicePairPM_val_apply {α : Type*} [DecidableEq α] {S : Finset α} {w t u v : α}
    (hw : w ∈ S) (ht : t ∈ S) (hwt : w ≠ t) (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v)
    (P : TauCeti.PerfectMatching S) (hmatch : P.val ⟨w, hw⟩ = ⟨t, ht⟩)
    (x : (insert u (insert v S) : Finset α)) :
    ((splicePairPM hw ht hwt hu hv huv P hmatch).val x).1 =
      (splicePairFun hw ht P x).1 :=
  congrArg Subtype.val
    (TauCeti.PerfectMatching.ofInvolutive_apply (f := splicePairFun hw ht P) _ _ x)

private def unsplicePairFun {α : Type*} [DecidableEq α] {S : Finset α} {w t u v : α}
    (hw : w ∈ S) (ht : t ∈ S)
    (Q : TauCeti.PerfectMatching (insert u (insert v S) : Finset α))
    (huw : Q.val ⟨u, Finset.mem_insert_self u (insert v S)⟩ =
      ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)⟩)
    (hvt : Q.val ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_self v S)⟩ =
      ⟨t, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)⟩)
    (x : S) : S :=
  if hxw : x.1 = w then ⟨t, ht⟩
  else if hxt : x.1 = t then ⟨w, hw⟩
  else
    ⟨(Q.val ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x.2)⟩).1, by
      have hmem := (Q.val ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x.2)⟩).2
      refine eq_of_mem_insert_insert hmem ?_ ?_
      · intro hxu
        have hx1 : Q.val ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x.2)⟩ =
            ⟨u, Finset.mem_insert_self u (insert v S)⟩ := Subtype.ext hxu
        have hback : x.1 = w := by
          have h := congrArg (fun z ↦ (Q.val z).1) hx1
          rw [Q.apply_apply, huw] at h
          exact h
        exact hxw hback
      · intro hxv
        have hx1 : Q.val ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x.2)⟩ =
            ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_self v S)⟩ := Subtype.ext hxv
        have hback : x.1 = t := by
          have h := congrArg (fun z ↦ (Q.val z).1) hx1
          rw [Q.apply_apply, hvt] at h
          exact h
        exact hxt hback⟩

private def unsplicePairPM {α : Type*} [DecidableEq α] {S : Finset α} {w t u v : α}
    (hw : w ∈ S) (ht : t ∈ S) (hwt : w ≠ t) (hu : u ∉ S) (hv : v ∉ S)
    (Q : TauCeti.PerfectMatching (insert u (insert v S) : Finset α))
    (huw : Q.val ⟨u, Finset.mem_insert_self u (insert v S)⟩ =
      ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)⟩)
    (hvt : Q.val ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_self v S)⟩ =
      ⟨t, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)⟩) :
    TauCeti.PerfectMatching S :=
  TauCeti.PerfectMatching.ofInvolutive (f := unsplicePairFun hw ht Q huw hvt)
    (fun x ↦ by
      by_cases h1 : x.1 = w
      · simp only [unsplicePairFun, h1, ↓reduceDIte, hwt.symm]
        exact Subtype.ext h1.symm
      · by_cases h2 : x.1 = t
        · simp only [unsplicePairFun, h2, ↓reduceDIte, hwt.symm]
          exact Subtype.ext h2.symm
        · have hqx :
              (Q.val ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x.2)⟩).1 ≠ w :=
            fun h ↦ by
              have hx1 : Q.val ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x.2)⟩ =
                  ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)⟩ := Subtype.ext h
              have hback : x.1 = u := by
                have h' := congrArg (fun z ↦ (Q.val z).1) hx1
                rw [Q.apply_apply, Q.apply_eq_of_apply_eq huw] at h'
                exact h'
              exact hu (hback ▸ x.2)
          have hqt :
              (Q.val ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x.2)⟩).1 ≠ t :=
            fun h ↦ by
              have hx1 : Q.val ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x.2)⟩ =
                  ⟨t, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)⟩ := Subtype.ext h
              have hback : x.1 = v := by
                have h' := congrArg (fun z ↦ (Q.val z).1) hx1
                rw [Q.apply_apply, Q.apply_eq_of_apply_eq hvt] at h'
                exact h'
              exact hv (hback ▸ x.2)
          have hstep : (unsplicePairFun hw ht Q huw hvt x).1 =
              (Q.val ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x.2)⟩).1 := by
            simp only [unsplicePairFun, h1, h2, ↓reduceDIte]
          have hstepW : (unsplicePairFun hw ht Q huw hvt x).1 ≠ w := by rw [hstep]; exact hqx
          have hstepT : (unsplicePairFun hw ht Q huw hvt x).1 ≠ t := by rw [hstep]; exact hqt
          apply Subtype.ext
          rw [unsplicePairFun]
          simp only [hstepW, hstepT, ↓reduceDIte]
          have heq : (⟨(unsplicePairFun hw ht Q huw hvt x).1,
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (unsplicePairFun hw ht Q huw hvt x).2)⟩ :
              (insert u (insert v S) : Finset α)) =
              Q.val ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x.2)⟩ :=
            Subtype.ext hstep
          change (Q.val _).1 = x.1
          rw [heq]
          exact congrArg Subtype.val
            (Q.apply_apply ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x.2)⟩))
    (fun x h ↦ by
      by_cases h1 : x.1 = w
      · simp only [unsplicePairFun, h1, ↓reduceDIte] at h
        exact hwt (h1.symm.trans (congrArg Subtype.val h).symm)
      · by_cases h2 : x.1 = t
        · simp only [unsplicePairFun, h2, ↓reduceDIte, hwt.symm] at h
          exact hwt ((congrArg Subtype.val h).trans h2)
        · simp only [unsplicePairFun, h1, h2, ↓reduceDIte] at h
          have hval :
              (Q.val ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x.2)⟩).1 = x.1 :=
            congrArg Subtype.val h
          exact Q.apply_ne ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x.2)⟩
            (Subtype.ext hval))

private lemma unsplicePairPM_val_apply {α : Type*} [DecidableEq α] {S : Finset α} {w t u v : α}
    (hw : w ∈ S) (ht : t ∈ S) (hwt : w ≠ t) (hu : u ∉ S) (hv : v ∉ S)
    (Q : TauCeti.PerfectMatching (insert u (insert v S) : Finset α))
    (huw : Q.val ⟨u, Finset.mem_insert_self u (insert v S)⟩ =
      ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)⟩)
    (hvt : Q.val ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_self v S)⟩ =
      ⟨t, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)⟩) (x : S) :
    ((unsplicePairPM hw ht hwt hu hv Q huw hvt).val x).1 =
      (unsplicePairFun hw ht Q huw hvt x).1 :=
  congrArg Subtype.val
    (TauCeti.PerfectMatching.ofInvolutive_apply (f := unsplicePairFun hw ht Q huw hvt) _ _ x)

private def congPM {α : Type*} {S₁ S₂ : Finset α} (h : S₁ = S₂) :
    TauCeti.PerfectMatching S₁ ≃ TauCeti.PerfectMatching S₂ :=
  TauCeti.PerfectMatching.congr (Equiv.subtypeEquivRight fun _ ↦ by rw [h])

@[simp]
private theorem congPM_apply_val {α : Type*} {S₁ S₂ : Finset α} (h : S₁ = S₂)
    (P : TauCeti.PerfectMatching S₁) (x : S₂) :
    ((congPM h P).val x).1 = (P.val ⟨x.1, h ▸ x.2⟩).1 := by
  subst h
  dsimp [congPM]
  rw [TauCeti.PerfectMatching.congr_val_apply]
  rfl

@[simp]
private theorem congPM_symm_apply_val {α : Type*} {S₁ S₂ : Finset α} (h : S₁ = S₂)
    (Q : TauCeti.PerfectMatching S₂) (x : S₁) :
    (((congPM h).symm Q).val x).1 = (Q.val ⟨x.1, h ▸ x.2⟩).1 := by
  subst h
  dsimp [congPM]
  rw [TauCeti.PerfectMatching.congr_symm, TauCeti.PerfectMatching.congr_val_apply]
  rfl

private def edgeSetPM {S : Finset (ℤ × ℤ)} (P : TauCeti.PerfectMatching S) :
    Finset (Sym2 (ℤ × ℤ)) :=
  (Finset.univ : Finset S).image fun v ↦ s(v.1, (P.val v).1)

private lemma mem_edgeSetPM_iff {S : Finset (ℤ × ℤ)} {P : TauCeti.PerfectMatching S}
    {a b : ℤ × ℤ} :
    s(a, b) ∈ edgeSetPM P ↔ ∃ ha : a ∈ S, (P.val ⟨a, ha⟩).1 = b := by
  rw [edgeSetPM, Finset.mem_image]
  constructor
  · rintro ⟨w, _, hw⟩
    rw [Sym2.eq_iff] at hw
    rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨w.2, rfl⟩
    · exact ⟨(P.val w).2, congrArg Subtype.val (P.apply_apply w)⟩
  · rintro ⟨ha, hb⟩
    exact ⟨⟨a, ha⟩, Finset.mem_univ _, by rw [hb, Sym2.eq_swap]⟩

private lemma edgeSetPM_congPM {S₁ S₂ : Finset (ℤ × ℤ)} (h : S₁ = S₂)
    (P : TauCeti.PerfectMatching S₁) :
    edgeSetPM (congPM h P) = edgeSetPM P := by
  subst h
  ext e
  induction e using Sym2.ind with
  | h a b =>
    simp only [mem_edgeSetPM_iff, congPM_apply_val]

private lemma edgeSetPM_insertPairPM {S : Finset (ℤ × ℤ)} {u v : ℤ × ℤ}
    (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) (P : TauCeti.PerfectMatching S) :
    edgeSetPM (insertPairPM hu hv huv P) = insert s(u, v) (edgeSetPM P) := by
  ext e
  induction e using Sym2.ind with
  | h a b =>
    rw [Finset.mem_insert, mem_edgeSetPM_iff, mem_edgeSetPM_iff]
    constructor
    · rintro ⟨ha, hval⟩
      rw [insertPairPM_val_apply] at hval
      dsimp [insertPairFun] at hval
      split_ifs at hval with h1 h2
      · left; subst h1 hval; rfl
      · left; subst h2 hval; rw [Sym2.eq_swap]
      · right; exact ⟨eq_of_mem_insert_insert ha h1 h2, hval⟩
    · rintro (heq | ⟨ha, hval⟩)
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨Finset.mem_insert_self _ _, ?_⟩
          rw [insertPairPM_val_apply]; dsimp [insertPairFun]; simp
        · refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
          rw [insertPairPM_val_apply]; dsimp [insertPairFun]; simp [huv.symm]
      · refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha), ?_⟩
        rw [insertPairPM_val_apply]; dsimp [insertPairFun]
        have h1 : a ≠ u := fun h ↦ hu (h ▸ ha)
        have h2 : a ≠ v := fun h ↦ hv (h ▸ ha)
        simp [h1, h2, hval]

private lemma edgeSetPM_splicePairPM {S : Finset (ℤ × ℤ)} {w t u v : ℤ × ℤ}
    (hw : w ∈ S) (ht : t ∈ S) (hwt : w ≠ t) (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v)
    (P : TauCeti.PerfectMatching S) (hmatch : P.val ⟨w, hw⟩ = ⟨t, ht⟩) :
    edgeSetPM (splicePairPM hw ht hwt hu hv huv P hmatch) =
      insert s(u, w) (insert s(v, t) ((edgeSetPM P).erase s(w, t))) := by
  have hpwt : (P.val ⟨w, hw⟩).1 = t := congrArg Subtype.val hmatch
  have hptw : (P.val ⟨t, ht⟩).1 = w := congrArg Subtype.val (P.apply_eq_of_apply_eq hmatch)
  ext e
  induction e using Sym2.ind with
  | h a b =>
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_erase, mem_edgeSetPM_iff,
      mem_edgeSetPM_iff]
    constructor
    · rintro ⟨ha, hval⟩
      rw [splicePairPM_val_apply] at hval; dsimp [splicePairFun] at hval
      split_ifs at hval with h1 h2 h3 h4
      · left; subst h1 hval; rfl
      · right; left; subst h2 hval; rfl
      · left; subst h3 hval; rw [Sym2.eq_swap]
      · right; left; subst h4 hval; rw [Sym2.eq_swap]
      · right; right; refine ⟨?_, eq_of_mem_insert_insert ha h1 h2, hval⟩
        intro heq; rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
    · rintro (heq | heq | ⟨hne, ha, hval⟩)
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨Finset.mem_insert_self _ _, ?_⟩
          rw [splicePairPM_val_apply]; dsimp [splicePairFun]; simp
        · refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw), ?_⟩
          rw [splicePairPM_val_apply]; dsimp [splicePairFun]
          have h1 : a ≠ b := fun h ↦ hu (h ▸ hw)
          have h2 : a ≠ v := fun h ↦ hv (h ▸ hw)
          simp [h1, h2]
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
          rw [splicePairPM_val_apply]; dsimp [splicePairFun]; simp [huv.symm]
        · refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht), ?_⟩
          rw [splicePairPM_val_apply]; dsimp [splicePairFun]
          have h1 : a ≠ u := fun h ↦ hu (h ▸ ht)
          have h2 : a ≠ b := fun h ↦ hv (h ▸ ht)
          simp [h1, h2, hwt.symm]
      · refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha), ?_⟩
        rw [splicePairPM_val_apply]; dsimp [splicePairFun]
        have h1 : a ≠ u := fun h ↦ hu (h ▸ ha)
        have h2 : a ≠ v := fun h ↦ hv (h ▸ ha)
        have h3 : a ≠ w := fun h ↦ by subst h; exact hne (by rw [← hval, hpwt])
        have h4 : a ≠ t := fun h ↦ by subst h; exact hne (by rw [← hval, hptw, Sym2.eq_swap])
        simp [h1, h2, h3, h4, hval]

/-- Transported restriction of a perfect matching across `insert u (insert v S) = T`. -/
private def restrictPairViaEq {α : Type*} [DecidableEq α] {S T : Finset α} {u v : α}
    (hEq : insert u (insert v S) = T) (hu : u ∉ S) (hv : v ∉ S)
    (Q : TauCeti.PerfectMatching T)
    (huvQ : (Q.val ⟨u, hEq ▸ Finset.mem_insert_self u (insert v S)⟩).1 = v) :
    TauCeti.PerfectMatching S :=
  restrictPairPM hu hv ((congPM hEq).symm Q) (by
    apply Subtype.ext
    rw [congPM_symm_apply_val]
    exact huvQ)

private lemma restrictPairViaEq_val_apply {α : Type*} [DecidableEq α] {S T : Finset α} {u v : α}
    (hEq : insert u (insert v S) = T) (hu : u ∉ S) (hv : v ∉ S)
    (Q : TauCeti.PerfectMatching T)
    (huvQ : (Q.val ⟨u, hEq ▸ Finset.mem_insert_self u (insert v S)⟩).1 = v) (x : S) :
    ((restrictPairViaEq hEq hu hv Q huvQ).val x).1 =
      (Q.val ⟨x.1, hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x.2)⟩).1 := by
  dsimp [restrictPairViaEq]
  rw [restrictPairPM_val_apply, congPM_symm_apply_val]

/-- Transported unsplicing of a perfect matching across `insert u (insert v S) = T`. -/
private def unsplicePairViaEq {α : Type*} [DecidableEq α] {S T : Finset α} {w t u v : α}
    (hEq : insert u (insert v S) = T) (hw : w ∈ S) (ht : t ∈ S) (hwt : w ≠ t)
    (hu : u ∉ S) (hv : v ∉ S) (Q : TauCeti.PerfectMatching T)
    (huw : (Q.val ⟨u, hEq ▸ Finset.mem_insert_self u (insert v S)⟩).1 = w)
    (hvt : (Q.val ⟨v, hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self v S)⟩).1 = t) :
    TauCeti.PerfectMatching S :=
  unsplicePairPM hw ht hwt hu hv ((congPM hEq).symm Q)
    (by apply Subtype.ext; rw [congPM_symm_apply_val]; exact huw)
    (by apply Subtype.ext; rw [congPM_symm_apply_val]; exact hvt)

private lemma unsplicePairViaEq_val_apply {α : Type*} [DecidableEq α] {S T : Finset α}
    {w t u v : α} (hEq : insert u (insert v S) = T) (hw : w ∈ S) (ht : t ∈ S) (hwt : w ≠ t)
    (hu : u ∉ S) (hv : v ∉ S) (Q : TauCeti.PerfectMatching T)
    (huw : (Q.val ⟨u, hEq ▸ Finset.mem_insert_self u (insert v S)⟩).1 = w)
    (hvt : (Q.val ⟨v, hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self v S)⟩).1 = t)
    (x : S) :
    ((unsplicePairViaEq hEq hw ht hwt hu hv Q huw hvt).val x).1 =
      if x.1 = w then t
      else if x.1 = t then w
      else (Q.val ⟨x.1, hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x.2)⟩).1 := by
  dsimp [unsplicePairViaEq]
  rw [unsplicePairPM_val_apply]
  dsimp only [unsplicePairFun]
  split_ifs with h1 h2
  · rfl
  · rfl
  · rw [congPM_symm_apply_val]

end VertexPairOps

/-! ### 2. Append Extensions and Restrictions (`north` and `east`) -/

section AppendDecomp

private lemma mem_snakeVertices_bound {dirs : List SnakeDir} {v : ℤ × ℤ}
    (hv : v ∈ snakeVertices dirs) :
    v.1 ≤ (tileCoord dirs dirs.length).1 + 1 ∧ v.2 ≤ (tileCoord dirs dirs.length).2 + 1 := by
  rcases mem_snakeVertices.mp hv with ⟨k, hk, hmem⟩
  have h1 := tileCoord_fst_le_of_le (dirs := dirs) hk
  have h2 := tileCoord_snd_le_of_le (dirs := dirs) hk
  simp only [mem_tileCorners, tileSW_def, tileSE_def, tileNW_def, tileNE_def] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> omega

lemma snakeVertices_append_north_notin (dirs : List SnakeDir) :
    tileNW (dirs ++ [.north]) (dirs.length + 1) ∉ snakeVertices dirs ∧
      tileNE (dirs ++ [.north]) (dirs.length + 1) ∉ snakeVertices dirs ∧
      tileNW (dirs ++ [.north]) (dirs.length + 1) ≠
        tileNE (dirs ++ [.north]) (dirs.length + 1) := by
  have hc : tileCoord (dirs ++ [.north]) (dirs.length + 1) =
      ((tileCoord dirs dirs.length).1, (tileCoord dirs dirs.length).2 + 1) := by
    simpa [SnakeDir.step_north] using tileCoord_append_last dirs .north
  refine ⟨?_, ?_, ?_⟩
  · intro h; have hb := mem_snakeVertices_bound h; rw [tileNW_def, hc] at hb; omega
  · intro h; have hb := mem_snakeVertices_bound h; rw [tileNE_def, hc] at hb; omega
  · simp [tileNW_def, tileNE_def, Prod.ext_iff]

lemma snakeVertices_append_east_notin (dirs : List SnakeDir) :
    tileSE (dirs ++ [.east]) (dirs.length + 1) ∉ snakeVertices dirs ∧
      tileNE (dirs ++ [.east]) (dirs.length + 1) ∉ snakeVertices dirs ∧
      tileSE (dirs ++ [.east]) (dirs.length + 1) ≠
        tileNE (dirs ++ [.east]) (dirs.length + 1) := by
  have hc : tileCoord (dirs ++ [.east]) (dirs.length + 1) =
      ((tileCoord dirs dirs.length).1 + 1, (tileCoord dirs dirs.length).2) := by
    simpa [SnakeDir.step_east] using tileCoord_append_last dirs .east
  refine ⟨?_, ?_, ?_⟩
  · intro h; have hb := mem_snakeVertices_bound h; rw [tileSE_def, hc] at hb; omega
  · intro h; have hb := mem_snakeVertices_bound h; rw [tileNE_def, hc] at hb; omega
  · simp [tileSE_def, tileNE_def, Prod.ext_iff]

lemma tileCorner_append_left (dirs : List SnakeDir) (dr : SnakeDir) {k : ℕ}
    (hk : k ≤ dirs.length) :
    tileSW (dirs ++ [dr]) k = tileSW dirs k ∧
      tileSE (dirs ++ [dr]) k = tileSE dirs k ∧
      tileNW (dirs ++ [dr]) k = tileNW dirs k ∧
      tileNE (dirs ++ [dr]) k = tileNE dirs k := by
  have hc := tileCoord_append_left dr hk
  simp [tileSW_def, tileSE_def, tileNW_def, tileNE_def, hc]

private lemma snakeEdges_subset_append (dirs : List SnakeDir) (dr : SnakeDir) :
    snakeEdges dirs ⊆ snakeEdges (dirs ++ [dr]) := by
  intro e he
  rcases mem_snakeEdges.mp he with ⟨k, hk, hmem⟩
  refine mem_snakeEdges.mpr ⟨k, by simp; omega, ?_⟩
  have hc := tileCorner_append_left dirs dr hk
  simpa [tileEdgeFinset_def, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2] using hmem

lemma snakeVertices_subset_append (dirs : List SnakeDir) (dr : SnakeDir) :
    snakeVertices dirs ⊆ snakeVertices (dirs ++ [dr]) := by
  intro v hv
  rcases mem_snakeVertices.mp hv with ⟨k, hk, hmem⟩
  refine mem_snakeVertices.mpr ⟨k, by simp; omega, ?_⟩
  have hc := tileCorner_append_left dirs dr hk
  simpa [tileCorners_def, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2] using hmem

private lemma mem_snakeEdges_of_subset_append {dirs : List SnakeDir} {dr : SnakeDir}
    {u v : ℤ × ℤ} (hu : u ∈ snakeVertices dirs) (hv : v ∈ snakeVertices dirs)
    (he : s(u, v) ∈ snakeEdges (dirs ++ [dr])) : s(u, v) ∈ snakeEdges dirs := by
  rcases mem_snakeEdges.mp he with ⟨k, hk, hmem⟩
  have hk_lt : k ≤ dirs.length ∨ k = dirs.length + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hk; omega
  rcases hk_lt with hkle | rfl
  · refine mem_snakeEdges.mpr ⟨k, hkle, ?_⟩
    have hc := tileCorner_append_left dirs dr hkle
    simpa [tileEdgeFinset_def, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2] using hmem
  · cases dr
    · have hn := snakeVertices_append_north_notin dirs
      have hc : tileCoord (dirs ++ [.north]) (dirs.length + 1) =
          ((tileCoord dirs dirs.length).1, (tileCoord dirs dirs.length).2 + 1) := by
        simpa [SnakeDir.step_north] using tileCoord_append_last dirs .north
      simp only [mem_tileEdgeFinset, Sym2.eq_iff] at hmem
      rcases hmem with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
          (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact mem_snakeEdges.mpr ⟨dirs.length, le_rfl, by
          simp [tileEdgeFinset_def, tileSW_def, tileSE_def, tileNW_def, tileNE_def, hc]⟩
      · exact mem_snakeEdges.mpr ⟨dirs.length, le_rfl, by
          simp [tileEdgeFinset_def, tileSW_def, tileSE_def, tileNW_def, tileNE_def, hc]⟩
      all_goals first
        | exact (hn.1 hu).elim | exact (hn.1 hv).elim
        | exact (hn.2.1 hu).elim | exact (hn.2.1 hv).elim
    · have he' := snakeVertices_append_east_notin dirs
      have hc : tileCoord (dirs ++ [.east]) (dirs.length + 1) =
          ((tileCoord dirs dirs.length).1 + 1, (tileCoord dirs dirs.length).2) := by
        simpa [SnakeDir.step_east] using tileCoord_append_last dirs .east
      simp only [mem_tileEdgeFinset, Sym2.eq_iff] at hmem
      rcases hmem with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
          (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      all_goals first
        | exact (he'.1 hu).elim | exact (he'.1 hv).elim
        | exact (he'.2.1 hu).elim | exact (he'.2.1 hv).elim
        | exact mem_snakeEdges.mpr ⟨dirs.length, le_rfl, by
            simp [tileEdgeFinset_def, tileSW_def, tileSE_def, tileNW_def, tileNE_def, hc]⟩

private lemma tileNW_ne_tileNE (dirs : List SnakeDir) (k : ℕ) :
    tileNW dirs k ≠ tileNE dirs k := by
  simp [tileNW_def, tileNE_def]

private lemma tileSE_ne_tileNE (dirs : List SnakeDir) (k : ℕ) :
    tileSE dirs k ≠ tileNE dirs k := by
  simp [tileSE_def, tileNE_def]

/-- Extend a perfect matching `P` of `dirs` to `dirs ++ [.north]` by pairing the two new top
vertices `tileNW (dirs ++ [.north]) (dirs.length + 1)` and
`tileNE (dirs ++ [.north]) (dirs.length + 1)`. -/
def extendNorthFree (dirs : List SnakeDir) (P : SnakePerfectMatching dirs) :
    SnakePerfectMatching (dirs ++ [.north]) where
  toPerfectMatching :=
    let hn := snakeVertices_append_north_notin dirs
    congPM (snakeVertices_append_north dirs).symm
      (insertPairPM hn.1 hn.2.1 hn.2.2 P.toPerfectMatching)
  mem_edges := fun v ↦ by
    have hEq := (snakeVertices_append_north dirs).symm
    rw [congPM_apply_val, insertPairPM_val_apply]
    dsimp only [insertPairFun]
    split_ifs with h1 h2
    · dsimp only; rw [h1]
      exact mem_snakeEdges.mpr ⟨dirs.length + 1, by simp, by simp [tileEdgeFinset_def]⟩
    · dsimp only; rw [h2, Sym2.eq_swap]
      exact mem_snakeEdges.mpr ⟨dirs.length + 1, by simp, by simp [tileEdgeFinset_def]⟩
    · have hv : v.1 ∈ insert (tileNW (dirs ++ [.north]) (dirs.length + 1))
          (insert (tileNE (dirs ++ [.north]) (dirs.length + 1)) (snakeVertices dirs)) := by
        rw [hEq]; exact v.2
      exact snakeEdges_subset_append dirs .north
        (P.mem_edges ⟨v.1, eq_of_mem_insert_insert hv h1 h2⟩)

/-- Extend a perfect matching `P` of `dirs` that uses the top edge `s(tileNW m, tileNE m)` to
`dirs ++ [.north]` by splicing that edge into the west and east edges of the new tile. -/
def extendNorthShared (dirs : List SnakeDir) (P : SnakePerfectMatching dirs)
    (hP : s(tileNW dirs dirs.length, tileNE dirs dirs.length) ∈ P.edgeSet) :
    SnakePerfectMatching (dirs ++ [.north]) where
  toPerfectMatching :=
    let hn := snakeVertices_append_north_notin dirs
    congPM (snakeVertices_append_north dirs).symm
      (splicePairPM (tileNW_mem_snakeVertices le_rfl) (tileNE_mem_snakeVertices le_rfl)
        (tileNW_ne_tileNE dirs dirs.length) hn.1 hn.2.1 hn.2.2 P.toPerfectMatching
        (Subtype.ext (by rw [← partner_def]; exact
          P.partner_eq_of_mem_edgeSet (tileNW_mem_snakeVertices le_rfl) hP)))
  mem_edges := fun v ↦ by
    have hEq := (snakeVertices_append_north dirs).symm
    rw [congPM_apply_val, splicePairPM_val_apply]
    dsimp only [splicePairFun]
    have hc : tileCoord (dirs ++ [.north]) (dirs.length + 1) =
        ((tileCoord dirs dirs.length).1, (tileCoord dirs dirs.length).2 + 1) := by
      simpa [SnakeDir.step_north] using tileCoord_append_last dirs .north
    have hSW : tileSW (dirs ++ [.north]) (dirs.length + 1) = tileNW dirs dirs.length := by
      simp [tileSW_def, tileNW_def, hc]
    have hSE : tileSE (dirs ++ [.north]) (dirs.length + 1) = tileNE dirs dirs.length := by
      simp [tileSE_def, tileNE_def, hc]
    split_ifs with h1 h2 h3 h4
    · dsimp only; rw [h1, Sym2.eq_swap, ← hSW]
      exact mem_snakeEdges.mpr ⟨dirs.length + 1, by simp, by simp [tileEdgeFinset_def]⟩
    · dsimp only; rw [h2, Sym2.eq_swap, ← hSE]
      exact mem_snakeEdges.mpr ⟨dirs.length + 1, by simp, by simp [tileEdgeFinset_def]⟩
    · dsimp only; rw [h3, ← hSW]
      exact mem_snakeEdges.mpr ⟨dirs.length + 1, by simp, by simp [tileEdgeFinset_def]⟩
    · dsimp only; rw [h4, ← hSE]
      exact mem_snakeEdges.mpr ⟨dirs.length + 1, by simp, by simp [tileEdgeFinset_def]⟩
    · have hv : v.1 ∈ insert (tileNW (dirs ++ [.north]) (dirs.length + 1))
          (insert (tileNE (dirs ++ [.north]) (dirs.length + 1)) (snakeVertices dirs)) := by
        rw [hEq]; exact v.2
      exact snakeEdges_subset_append dirs .north
        (P.mem_edges ⟨v.1, eq_of_mem_insert_insert hv h1 h2⟩)

/-- Extend a perfect matching `P` of `dirs` to `dirs ++ [.east]` by pairing the two new right
vertices `tileSE (dirs ++ [.east]) (dirs.length + 1)` and
`tileNE (dirs ++ [.east]) (dirs.length + 1)`. -/
def extendEastFree (dirs : List SnakeDir) (P : SnakePerfectMatching dirs) :
    SnakePerfectMatching (dirs ++ [.east]) where
  toPerfectMatching :=
    let he := snakeVertices_append_east_notin dirs
    congPM (snakeVertices_append_east dirs).symm
      (insertPairPM he.1 he.2.1 he.2.2 P.toPerfectMatching)
  mem_edges := fun v ↦ by
    have hEq := (snakeVertices_append_east dirs).symm
    rw [congPM_apply_val, insertPairPM_val_apply]
    dsimp only [insertPairFun]
    split_ifs with h1 h2
    · dsimp only; rw [h1]
      exact mem_snakeEdges.mpr ⟨dirs.length + 1, by simp, by simp [tileEdgeFinset_def]⟩
    · dsimp only; rw [h2, Sym2.eq_swap]
      exact mem_snakeEdges.mpr ⟨dirs.length + 1, by simp, by simp [tileEdgeFinset_def]⟩
    · have hv : v.1 ∈ insert (tileSE (dirs ++ [.east]) (dirs.length + 1))
          (insert (tileNE (dirs ++ [.east]) (dirs.length + 1)) (snakeVertices dirs)) := by
        rw [hEq]; exact v.2
      exact snakeEdges_subset_append dirs .east
        (P.mem_edges ⟨v.1, eq_of_mem_insert_insert hv h1 h2⟩)

/-- Extend a perfect matching `P` of `dirs` that uses the right edge `s(tileSE m, tileNE m)` to
`dirs ++ [.east]` by splicing that edge into the south and north edges of the new tile. -/
def extendEastShared (dirs : List SnakeDir) (P : SnakePerfectMatching dirs)
    (hP : s(tileSE dirs dirs.length, tileNE dirs dirs.length) ∈ P.edgeSet) :
    SnakePerfectMatching (dirs ++ [.east]) where
  toPerfectMatching :=
    let he := snakeVertices_append_east_notin dirs
    congPM (snakeVertices_append_east dirs).symm
      (splicePairPM (tileSE_mem_snakeVertices le_rfl) (tileNE_mem_snakeVertices le_rfl)
        (tileSE_ne_tileNE dirs dirs.length) he.1 he.2.1 he.2.2 P.toPerfectMatching
        (Subtype.ext (by rw [← partner_def]; exact
          P.partner_eq_of_mem_edgeSet (tileSE_mem_snakeVertices le_rfl) hP)))
  mem_edges := fun v ↦ by
    have hEq := (snakeVertices_append_east dirs).symm
    rw [congPM_apply_val, splicePairPM_val_apply]
    dsimp only [splicePairFun]
    have hc : tileCoord (dirs ++ [.east]) (dirs.length + 1) =
        ((tileCoord dirs dirs.length).1 + 1, (tileCoord dirs dirs.length).2) := by
      simpa [SnakeDir.step_east] using tileCoord_append_last dirs .east
    have hSW : tileSW (dirs ++ [.east]) (dirs.length + 1) = tileSE dirs dirs.length := by
      simp [tileSW_def, tileSE_def, hc]
    have hNW : tileNW (dirs ++ [.east]) (dirs.length + 1) = tileNE dirs dirs.length := by
      simp [tileNW_def, tileNE_def, hc]
    split_ifs with h1 h2 h3 h4
    · dsimp only; rw [h1, Sym2.eq_swap, ← hSW]
      exact mem_snakeEdges.mpr ⟨dirs.length + 1, by simp, by simp [tileEdgeFinset_def]⟩
    · dsimp only; rw [h2, Sym2.eq_swap, ← hNW]
      exact mem_snakeEdges.mpr ⟨dirs.length + 1, by simp, by simp [tileEdgeFinset_def]⟩
    · dsimp only; rw [h3, ← hSW]
      exact mem_snakeEdges.mpr ⟨dirs.length + 1, by simp, by simp [tileEdgeFinset_def]⟩
    · dsimp only; rw [h4, ← hNW]
      exact mem_snakeEdges.mpr ⟨dirs.length + 1, by simp, by simp [tileEdgeFinset_def]⟩
    · have hv : v.1 ∈ insert (tileSE (dirs ++ [.east]) (dirs.length + 1))
          (insert (tileNE (dirs ++ [.east]) (dirs.length + 1)) (snakeVertices dirs)) := by
        rw [hEq]; exact v.2
      exact snakeEdges_subset_append dirs .east
        (P.mem_edges ⟨v.1, eq_of_mem_insert_insert hv h1 h2⟩)

lemma partner_extendNorthFree_of_mem {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    {v : ℤ × ℤ} (hv : v ∈ snakeVertices dirs) :
    (extendNorthFree dirs P).partner v (snakeVertices_subset_append dirs .north hv) =
      P.partner v hv := by
  have hn := snakeVertices_append_north_notin dirs
  rw [partner_def, partner_def]
  dsimp only [extendNorthFree]
  rw [congPM_apply_val, insertPairPM_val_apply]
  dsimp only [insertPairFun]
  have h1 : v ≠ tileNW (dirs ++ [.north]) (dirs.length + 1) := fun h ↦ hn.1 (h ▸ hv)
  have h2 : v ≠ tileNE (dirs ++ [.north]) (dirs.length + 1) := fun h ↦ hn.2.1 (h ▸ hv)
  simp only [h1, h2, ↓reduceDIte]

lemma partner_extendNorthShared_of_mem {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    (hP : s(tileNW dirs dirs.length, tileNE dirs dirs.length) ∈ P.edgeSet)
    {v : ℤ × ℤ} (hv : v ∈ snakeVertices dirs)
    (hNW : v ≠ tileNW dirs dirs.length) (hNE : v ≠ tileNE dirs dirs.length) :
    (extendNorthShared dirs P hP).partner v (snakeVertices_subset_append dirs .north hv) =
      P.partner v hv := by
  have hn := snakeVertices_append_north_notin dirs
  rw [partner_def, partner_def]
  dsimp only [extendNorthShared]
  rw [congPM_apply_val, splicePairPM_val_apply]
  dsimp only [splicePairFun]
  have h1 : v ≠ tileNW (dirs ++ [.north]) (dirs.length + 1) := fun h ↦ hn.1 (h ▸ hv)
  have h2 : v ≠ tileNE (dirs ++ [.north]) (dirs.length + 1) := fun h ↦ hn.2.1 (h ▸ hv)
  simp only [h1, h2, hNW, hNE, ↓reduceDIte, ↓reduceIte]

lemma partner_extendEastFree_of_mem {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    {v : ℤ × ℤ} (hv : v ∈ snakeVertices dirs) :
    (extendEastFree dirs P).partner v (snakeVertices_subset_append dirs .east hv) =
      P.partner v hv := by
  have he := snakeVertices_append_east_notin dirs
  rw [partner_def, partner_def]
  dsimp only [extendEastFree]
  rw [congPM_apply_val, insertPairPM_val_apply]
  dsimp only [insertPairFun]
  have h1 : v ≠ tileSE (dirs ++ [.east]) (dirs.length + 1) := fun h ↦ he.1 (h ▸ hv)
  have h2 : v ≠ tileNE (dirs ++ [.east]) (dirs.length + 1) := fun h ↦ he.2.1 (h ▸ hv)
  simp only [h1, h2, ↓reduceDIte]

lemma partner_extendEastShared_of_mem {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    (hP : s(tileSE dirs dirs.length, tileNE dirs dirs.length) ∈ P.edgeSet)
    {v : ℤ × ℤ} (hv : v ∈ snakeVertices dirs)
    (hSE : v ≠ tileSE dirs dirs.length) (hNE : v ≠ tileNE dirs dirs.length) :
    (extendEastShared dirs P hP).partner v (snakeVertices_subset_append dirs .east hv) =
      P.partner v hv := by
  have he := snakeVertices_append_east_notin dirs
  rw [partner_def, partner_def]
  dsimp only [extendEastShared]
  rw [congPM_apply_val, splicePairPM_val_apply]
  dsimp only [splicePairFun]
  have h1 : v ≠ tileSE (dirs ++ [.east]) (dirs.length + 1) := fun h ↦ he.1 (h ▸ hv)
  have h2 : v ≠ tileNE (dirs ++ [.east]) (dirs.length + 1) := fun h ↦ he.2.1 (h ▸ hv)
  simp only [h1, h2, hSE, hNE, ↓reduceDIte, ↓reduceIte]

private lemma partner_north_top_cases (dirs : List SnakeDir)
    (Q : SnakePerfectMatching (dirs ++ [.north])) :
    s(tileNW (dirs ++ [.north]) (dirs.length + 1),
        tileNE (dirs ++ [.north]) (dirs.length + 1)) ∈ Q.edgeSet ∨
      (s(tileNW (dirs ++ [.north]) (dirs.length + 1), tileNW dirs dirs.length) ∈ Q.edgeSet ∧
        s(tileNE (dirs ++ [.north]) (dirs.length + 1), tileNE dirs dirs.length) ∈ Q.edgeSet) := by
  let uN := tileNW (dirs ++ [.north]) (dirs.length + 1)
  let vN := tileNE (dirs ++ [.north]) (dirs.length + 1)
  have huN : uN ∈ snakeVertices (dirs ++ [.north]) := tileNW_mem_snakeVertices (by simp)
  have hvN : vN ∈ snakeVertices (dirs ++ [.north]) := tileNE_mem_snakeVertices (by simp)
  have hc : tileCoord (dirs ++ [.north]) (dirs.length + 1) =
      ((tileCoord dirs dirs.length).1, (tileCoord dirs dirs.length).2 + 1) := by
    simpa [SnakeDir.step_north] using tileCoord_append_last dirs .north
  have huN_c : uN = ((tileCoord dirs dirs.length).1, (tileCoord dirs dirs.length).2 + 2) := by
    dsimp [uN]; rw [tileNW_def, hc]; ext <;> simp; omega
  have hvN_c : vN = ((tileCoord dirs dirs.length).1 + 1, (tileCoord dirs dirs.length).2 + 2) := by
    dsimp [vN]; rw [tileNE_def, hc]; ext <;> simp; omega
  have hn := snakeVertices_append_north_notin dirs
  have hmem_u := Q.partner_mem_snakeVertices huN
  rw [snakeVertices_append_north] at hmem_u
  rcases Finset.mem_insert.mp hmem_u with h1 | h2
  · exact (Q.partner_ne huN h1).elim
  · rcases Finset.mem_insert.mp h2 with h3 | hS
    · left; rw [← h3]; exact Q.partner_mem_edgeSet huN
    · right
      have hp_u : Q.partner uN huN = tileNW dirs dirs.length := by
        set p := Q.partner uN huN
        have hadj : gridGraphZ2.Adj uN p := Q.partner_adj huN
        have hb := mem_snakeVertices_bound hS
        rw [gridGraphZ2_adj_iff, huN_c] at hadj
        dsimp only at hadj
        rcases hadj with ⟨_hx, _hy | _hy⟩ | ⟨_hy, _hx | _hx⟩
        · ext <;> simp [tileNW_def] <;> omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
      have hp_v : Q.partner vN hvN = tileNE dirs dirs.length := by
        have hmem_v := Q.partner_mem_snakeVertices hvN
        rw [snakeVertices_append_north] at hmem_v
        rcases Finset.mem_insert.mp hmem_v with h1v | h2v
        · exfalso
          have hvu := (Q.partner_eq_iff hvN huN).mp h1v
          rw [hp_u] at hvu
          exact hn.2.1 (by change vN ∈ _; rw [← hvu]; exact tileNW_mem_snakeVertices le_rfl)
        · rcases Finset.mem_insert.mp h2v with h3v | hSv
          · exact (Q.partner_ne hvN h3v).elim
          · set q := Q.partner vN hvN
            have hadj : gridGraphZ2.Adj vN q := Q.partner_adj hvN
            have hb := mem_snakeVertices_bound hSv
            rw [gridGraphZ2_adj_iff, hvN_c] at hadj
            dsimp only at hadj
            rcases hadj with ⟨_hx, _hy | _hy⟩ | ⟨_hy, _hx | _hx⟩
            · ext <;> simp [tileNE_def] <;> omega
            · exfalso; omega
            · exfalso; omega
            · exfalso; omega
      exact ⟨by rw [← hp_u]; exact Q.partner_mem_edgeSet huN,
             by rw [← hp_v]; exact Q.partner_mem_edgeSet hvN⟩

private lemma partner_east_right_cases (dirs : List SnakeDir)
    (Q : SnakePerfectMatching (dirs ++ [.east])) :
    s(tileSE (dirs ++ [.east]) (dirs.length + 1),
        tileNE (dirs ++ [.east]) (dirs.length + 1)) ∈ Q.edgeSet ∨
      (s(tileSE (dirs ++ [.east]) (dirs.length + 1), tileSE dirs dirs.length) ∈ Q.edgeSet ∧
        s(tileNE (dirs ++ [.east]) (dirs.length + 1), tileNE dirs dirs.length) ∈ Q.edgeSet) := by
  let uE := tileSE (dirs ++ [.east]) (dirs.length + 1)
  let vE := tileNE (dirs ++ [.east]) (dirs.length + 1)
  have huE : uE ∈ snakeVertices (dirs ++ [.east]) := tileSE_mem_snakeVertices (by simp)
  have hvE : vE ∈ snakeVertices (dirs ++ [.east]) := tileNE_mem_snakeVertices (by simp)
  have hc : tileCoord (dirs ++ [.east]) (dirs.length + 1) =
      ((tileCoord dirs dirs.length).1 + 1, (tileCoord dirs dirs.length).2) := by
    simpa [SnakeDir.step_east] using tileCoord_append_last dirs .east
  have huE_c : uE = ((tileCoord dirs dirs.length).1 + 2, (tileCoord dirs dirs.length).2) := by
    dsimp [uE]; rw [tileSE_def, hc]; ext <;> simp; omega
  have hvE_c : vE = ((tileCoord dirs dirs.length).1 + 2, (tileCoord dirs dirs.length).2 + 1) := by
    dsimp [vE]; rw [tileNE_def, hc]; ext <;> simp; omega
  have he := snakeVertices_append_east_notin dirs
  have hmem_u := Q.partner_mem_snakeVertices huE
  rw [snakeVertices_append_east] at hmem_u
  rcases Finset.mem_insert.mp hmem_u with h1 | h2
  · exact (Q.partner_ne huE h1).elim
  · rcases Finset.mem_insert.mp h2 with h3 | hS
    · left; rw [← h3]; exact Q.partner_mem_edgeSet huE
    · right
      have hp_u : Q.partner uE huE = tileSE dirs dirs.length := by
        set p := Q.partner uE huE
        have hadj : gridGraphZ2.Adj uE p := Q.partner_adj huE
        have hb := mem_snakeVertices_bound hS
        rw [gridGraphZ2_adj_iff, huE_c] at hadj
        dsimp only at hadj
        rcases hadj with ⟨_hx, _hy | _hy⟩ | ⟨_hy, _hx | _hx⟩
        · exfalso; omega
        · exfalso; omega
        · ext <;> simp [tileSE_def] <;> omega
        · exfalso; omega
      have hp_v : Q.partner vE hvE = tileNE dirs dirs.length := by
        have hmem_v := Q.partner_mem_snakeVertices hvE
        rw [snakeVertices_append_east] at hmem_v
        rcases Finset.mem_insert.mp hmem_v with h1v | h2v
        · exfalso
          have hvu := (Q.partner_eq_iff hvE huE).mp h1v
          rw [hp_u] at hvu
          exact he.2.1 (by change vE ∈ _; rw [← hvu]; exact tileSE_mem_snakeVertices le_rfl)
        · rcases Finset.mem_insert.mp h2v with h3v | hSv
          · exact (Q.partner_ne hvE h3v).elim
          · set q := Q.partner vE hvE
            have hadj : gridGraphZ2.Adj vE q := Q.partner_adj hvE
            have hb := mem_snakeVertices_bound hSv
            rw [gridGraphZ2_adj_iff, hvE_c] at hadj
            dsimp only at hadj
            rcases hadj with ⟨_hx, _hy | _hy⟩ | ⟨_hy, _hx | _hx⟩
            · exfalso; omega
            · exfalso; omega
            · ext <;> simp [tileNE_def] <;> omega
            · exfalso; omega
      exact ⟨by rw [← hp_u]; exact Q.partner_mem_edgeSet huE,
             by rw [← hp_v]; exact Q.partner_mem_edgeSet hvE⟩

private noncomputable def restrictNorthFree (dirs : List SnakeDir)
    (Q : SnakePerfectMatching (dirs ++ [.north]))
    (htop : s(tileNW (dirs ++ [.north]) (dirs.length + 1),
      tileNE (dirs ++ [.north]) (dirs.length + 1)) ∈ Q.edgeSet) :
    SnakePerfectMatching dirs :=
  let hn := snakeVertices_append_north_notin dirs
  let huv : (Q.toPerfectMatching.val ⟨tileNW (dirs ++ [.north]) (dirs.length + 1),
      (snakeVertices_append_north dirs).symm ▸ Finset.mem_insert_self _ _⟩).1 =
      tileNE (dirs ++ [.north]) (dirs.length + 1) := by
    rw [← partner_def]
    exact Q.partner_eq_of_mem_edgeSet (tileNW_mem_snakeVertices (by simp)) htop
  let pm := restrictPairViaEq (snakeVertices_append_north dirs).symm hn.1 hn.2.1
    Q.toPerfectMatching huv
  { toPerfectMatching := pm
    mem_edges := fun x ↦ by
      have hval := restrictPairViaEq_val_apply (snakeVertices_append_north dirs).symm hn.1 hn.2.1
        Q.toPerfectMatching huv x
      exact mem_snakeEdges_of_subset_append x.2 (pm.val x).2 (by
        rw [show (pm.val x).1 = _ from hval]
        exact Q.mem_edges ⟨x.1, snakeVertices_subset_append dirs .north x.2⟩) }

private lemma restrictNorthFree_val_apply (dirs : List SnakeDir)
    (Q : SnakePerfectMatching (dirs ++ [.north]))
    (htop : s(tileNW (dirs ++ [.north]) (dirs.length + 1),
      tileNE (dirs ++ [.north]) (dirs.length + 1)) ∈ Q.edgeSet) (x : snakeVertices dirs) :
    ((restrictNorthFree dirs Q htop).toPerfectMatching.val x).1 =
      (Q.toPerfectMatching.val ⟨x.1, snakeVertices_subset_append dirs .north x.2⟩).1 := by
  dsimp only [restrictNorthFree]
  exact restrictPairViaEq_val_apply _ _ _ _ _ x

private noncomputable def restrictNorthShared (dirs : List SnakeDir)
    (Q : SnakePerfectMatching (dirs ++ [.north]))
    (hnot : s(tileNW (dirs ++ [.north]) (dirs.length + 1),
      tileNE (dirs ++ [.north]) (dirs.length + 1)) ∉ Q.edgeSet) :
    { P : SnakePerfectMatching dirs //
      s(tileNW dirs dirs.length, tileNE dirs dirs.length) ∈ P.edgeSet } :=
  let hn := snakeVertices_append_north_notin dirs
  let hcases := (partner_north_top_cases dirs Q).resolve_left hnot
  let huw : (Q.toPerfectMatching.val ⟨tileNW (dirs ++ [.north]) (dirs.length + 1),
      (snakeVertices_append_north dirs).symm ▸ Finset.mem_insert_self _ _⟩).1 =
      tileNW dirs dirs.length := by
    rw [← partner_def]
    exact Q.partner_eq_of_mem_edgeSet (tileNW_mem_snakeVertices (by simp)) hcases.1
  let hvt : (Q.toPerfectMatching.val ⟨tileNE (dirs ++ [.north]) (dirs.length + 1),
      (snakeVertices_append_north dirs).symm ▸
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩).1 =
      tileNE dirs dirs.length := by
    rw [← partner_def]
    exact Q.partner_eq_of_mem_edgeSet (tileNE_mem_snakeVertices (by simp)) hcases.2
  let pm := unsplicePairViaEq (snakeVertices_append_north dirs).symm
    (tileNW_mem_snakeVertices le_rfl) (tileNE_mem_snakeVertices le_rfl)
    (tileNW_ne_tileNE dirs dirs.length) hn.1 hn.2.1 Q.toPerfectMatching huw hvt
  have hmem : ∀ x : snakeVertices dirs, s(x.1, (pm.val x).1) ∈ snakeEdges dirs := fun x ↦ by
    have hval := unsplicePairViaEq_val_apply (snakeVertices_append_north dirs).symm
      (tileNW_mem_snakeVertices le_rfl) (tileNE_mem_snakeVertices le_rfl)
      (tileNW_ne_tileNE dirs dirs.length) hn.1 hn.2.1 Q.toPerfectMatching huw hvt x
    change s(x.1, (pm.val x).1) ∈ snakeEdges dirs
    by_cases h1 : x.1 = tileNW dirs dirs.length
    · rw [show (pm.val x).1 = _ from hval]; simp only [h1, ↓reduceIte]
      exact mem_snakeEdges.mpr ⟨dirs.length, le_rfl, by simp [tileEdgeFinset_def]⟩
    · by_cases h2 : x.1 = tileNE dirs dirs.length
      · have hne := (tileNW_ne_tileNE dirs dirs.length).symm
        rw [show (pm.val x).1 = _ from hval]; simp only [h2, hne, ↓reduceIte]
        rw [Sym2.eq_swap]
        exact mem_snakeEdges.mpr ⟨dirs.length, le_rfl, by simp [tileEdgeFinset_def]⟩
      · exact mem_snakeEdges_of_subset_append x.2 (pm.val x).2 (by
          rw [show (pm.val x).1 = _ from hval]; simp only [h1, h2, ↓reduceIte]
          exact Q.mem_edges ⟨x.1, snakeVertices_subset_append dirs .north x.2⟩)
  ⟨⟨pm, hmem⟩, mem_edgeSet_iff.mpr ⟨tileNW_mem_snakeVertices le_rfl, by
    change (pm.val ⟨tileNW dirs dirs.length, _⟩).1 = _
    rw [show (pm.val _).1 = _ from unsplicePairViaEq_val_apply _ _ _ _ _ _ _ _ _ _]
    simp⟩⟩

private lemma restrictNorthShared_val_apply (dirs : List SnakeDir)
    (Q : SnakePerfectMatching (dirs ++ [.north]))
    (hnot : s(tileNW (dirs ++ [.north]) (dirs.length + 1),
      tileNE (dirs ++ [.north]) (dirs.length + 1)) ∉ Q.edgeSet) (x : snakeVertices dirs) :
    ((restrictNorthShared dirs Q hnot).1.toPerfectMatching.val x).1 =
      if x.1 = tileNW dirs dirs.length then tileNE dirs dirs.length
      else if x.1 = tileNE dirs dirs.length then tileNW dirs dirs.length
      else (Q.toPerfectMatching.val ⟨x.1, snakeVertices_subset_append dirs .north x.2⟩).1 := by
  dsimp only [restrictNorthShared]
  exact unsplicePairViaEq_val_apply _ _ _ _ _ _ _ _ _ x

private noncomputable def restrictEastFree (dirs : List SnakeDir)
    (Q : SnakePerfectMatching (dirs ++ [.east]))
    (hright : s(tileSE (dirs ++ [.east]) (dirs.length + 1),
      tileNE (dirs ++ [.east]) (dirs.length + 1)) ∈ Q.edgeSet) :
    SnakePerfectMatching dirs :=
  let he := snakeVertices_append_east_notin dirs
  let huv : (Q.toPerfectMatching.val ⟨tileSE (dirs ++ [.east]) (dirs.length + 1),
      (snakeVertices_append_east dirs).symm ▸ Finset.mem_insert_self _ _⟩).1 =
      tileNE (dirs ++ [.east]) (dirs.length + 1) := by
    rw [← partner_def]
    exact Q.partner_eq_of_mem_edgeSet (tileSE_mem_snakeVertices (by simp)) hright
  let pm := restrictPairViaEq (snakeVertices_append_east dirs).symm he.1 he.2.1
    Q.toPerfectMatching huv
  { toPerfectMatching := pm
    mem_edges := fun x ↦ by
      have hval := restrictPairViaEq_val_apply (snakeVertices_append_east dirs).symm he.1 he.2.1
        Q.toPerfectMatching huv x
      exact mem_snakeEdges_of_subset_append x.2 (pm.val x).2 (by
        rw [show (pm.val x).1 = _ from hval]
        exact Q.mem_edges ⟨x.1, snakeVertices_subset_append dirs .east x.2⟩) }

private lemma restrictEastFree_val_apply (dirs : List SnakeDir)
    (Q : SnakePerfectMatching (dirs ++ [.east]))
    (hright : s(tileSE (dirs ++ [.east]) (dirs.length + 1),
      tileNE (dirs ++ [.east]) (dirs.length + 1)) ∈ Q.edgeSet) (x : snakeVertices dirs) :
    ((restrictEastFree dirs Q hright).toPerfectMatching.val x).1 =
      (Q.toPerfectMatching.val ⟨x.1, snakeVertices_subset_append dirs .east x.2⟩).1 := by
  dsimp only [restrictEastFree]
  exact restrictPairViaEq_val_apply _ _ _ _ _ x

private noncomputable def restrictEastShared (dirs : List SnakeDir)
    (Q : SnakePerfectMatching (dirs ++ [.east]))
    (hnot : s(tileSE (dirs ++ [.east]) (dirs.length + 1),
      tileNE (dirs ++ [.east]) (dirs.length + 1)) ∉ Q.edgeSet) :
    { P : SnakePerfectMatching dirs //
      s(tileSE dirs dirs.length, tileNE dirs dirs.length) ∈ P.edgeSet } :=
  let he := snakeVertices_append_east_notin dirs
  let hcases := (partner_east_right_cases dirs Q).resolve_left hnot
  let huw : (Q.toPerfectMatching.val ⟨tileSE (dirs ++ [.east]) (dirs.length + 1),
      (snakeVertices_append_east dirs).symm ▸ Finset.mem_insert_self _ _⟩).1 =
      tileSE dirs dirs.length := by
    rw [← partner_def]
    exact Q.partner_eq_of_mem_edgeSet (tileSE_mem_snakeVertices (by simp)) hcases.1
  let hvt : (Q.toPerfectMatching.val ⟨tileNE (dirs ++ [.east]) (dirs.length + 1),
      (snakeVertices_append_east dirs).symm ▸
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩).1 =
      tileNE dirs dirs.length := by
    rw [← partner_def]
    exact Q.partner_eq_of_mem_edgeSet (tileNE_mem_snakeVertices (by simp)) hcases.2
  let pm := unsplicePairViaEq (snakeVertices_append_east dirs).symm
    (tileSE_mem_snakeVertices le_rfl) (tileNE_mem_snakeVertices le_rfl)
    (tileSE_ne_tileNE dirs dirs.length) he.1 he.2.1 Q.toPerfectMatching huw hvt
  have hmem : ∀ x : snakeVertices dirs, s(x.1, (pm.val x).1) ∈ snakeEdges dirs := fun x ↦ by
    have hval := unsplicePairViaEq_val_apply (snakeVertices_append_east dirs).symm
      (tileSE_mem_snakeVertices le_rfl) (tileNE_mem_snakeVertices le_rfl)
      (tileSE_ne_tileNE dirs dirs.length) he.1 he.2.1 Q.toPerfectMatching huw hvt x
    change s(x.1, (pm.val x).1) ∈ snakeEdges dirs
    by_cases h1 : x.1 = tileSE dirs dirs.length
    · rw [show (pm.val x).1 = _ from hval]; simp only [h1, ↓reduceIte]
      exact mem_snakeEdges.mpr ⟨dirs.length, le_rfl, by simp [tileEdgeFinset_def]⟩
    · by_cases h2 : x.1 = tileNE dirs dirs.length
      · have hne := (tileSE_ne_tileNE dirs dirs.length).symm
        rw [show (pm.val x).1 = _ from hval]; simp only [h2, hne, ↓reduceIte]
        rw [Sym2.eq_swap]
        exact mem_snakeEdges.mpr ⟨dirs.length, le_rfl, by simp [tileEdgeFinset_def]⟩
      · exact mem_snakeEdges_of_subset_append x.2 (pm.val x).2 (by
          rw [show (pm.val x).1 = _ from hval]; simp only [h1, h2, ↓reduceIte]
          exact Q.mem_edges ⟨x.1, snakeVertices_subset_append dirs .east x.2⟩)
  ⟨⟨pm, hmem⟩, mem_edgeSet_iff.mpr ⟨tileSE_mem_snakeVertices le_rfl, by
    change (pm.val ⟨tileSE dirs dirs.length, _⟩).1 = _
    rw [show (pm.val _).1 = _ from unsplicePairViaEq_val_apply _ _ _ _ _ _ _ _ _ _]
    simp⟩⟩

private lemma restrictEastShared_val_apply (dirs : List SnakeDir)
    (Q : SnakePerfectMatching (dirs ++ [.east]))
    (hnot : s(tileSE (dirs ++ [.east]) (dirs.length + 1),
      tileNE (dirs ++ [.east]) (dirs.length + 1)) ∉ Q.edgeSet) (x : snakeVertices dirs) :
    ((restrictEastShared dirs Q hnot).1.toPerfectMatching.val x).1 =
      if x.1 = tileSE dirs dirs.length then tileNE dirs dirs.length
      else if x.1 = tileNE dirs dirs.length then tileSE dirs dirs.length
      else (Q.toPerfectMatching.val ⟨x.1, snakeVertices_subset_append dirs .east x.2⟩).1 := by
  dsimp only [restrictEastShared]
  exact unsplicePairViaEq_val_apply _ _ _ _ _ _ _ _ _ x

/-- Canonical equivalence decomposing perfect matchings of `dirs ++ [.north]` into extensions
using the free top edge (`Sum.inl`) and extensions splicing the shared north edge of tile
`dirs.length` (`Sum.inr`). -/
noncomputable def appendNorthEquiv (dirs : List SnakeDir) :
    SnakePerfectMatching (dirs ++ [.north]) ≃
      SnakePerfectMatching dirs ⊕
        { P : SnakePerfectMatching dirs //
          s(tileNW dirs dirs.length, tileNE dirs dirs.length) ∈ P.edgeSet } := by
  classical
  exact
    { toFun := fun Q ↦
        if h : s(tileNW (dirs ++ [.north]) (dirs.length + 1),
            tileNE (dirs ++ [.north]) (dirs.length + 1)) ∈ Q.edgeSet then
          Sum.inl (restrictNorthFree dirs Q h)
        else
          Sum.inr (restrictNorthShared dirs Q h)
      invFun := fun s ↦ match s with
        | .inl P => extendNorthFree dirs P
        | .inr P => extendNorthShared dirs P.1 P.2
      left_inv := fun Q ↦ by
        by_cases h : s(tileNW (dirs ++ [.north]) (dirs.length + 1),
            tileNE (dirs ++ [.north]) (dirs.length + 1)) ∈ Q.edgeSet
        · simp only [h, ↓reduceDIte]
          refine SnakePerfectMatching.ext (Subtype.ext (Equiv.ext fun x ↦ Subtype.ext ?_))
          rcases x with ⟨x, hx⟩
          dsimp only [extendNorthFree]
          rw [congPM_apply_val, insertPairPM_val_apply]; dsimp only [insertPairFun]
          split_ifs with h1 h2
          · dsimp only at h1 ⊢; subst h1
            rw [← partner_def]; exact (Q.partner_eq_of_mem_edgeSet hx h).symm
          · dsimp only at h2 ⊢; subst h2
            have hsw : s(tileNE (dirs ++ [.north]) (dirs.length + 1),
                tileNW (dirs ++ [.north]) (dirs.length + 1)) ∈ Q.edgeSet := by rwa [Sym2.eq_swap]
            rw [← partner_def]; exact (Q.partner_eq_of_mem_edgeSet hx hsw).symm
          · exact restrictNorthFree_val_apply dirs Q h _
        · simp only [h, ↓reduceDIte]
          have hcases := (partner_north_top_cases dirs Q).resolve_left h
          refine SnakePerfectMatching.ext (Subtype.ext (Equiv.ext fun x ↦ Subtype.ext ?_))
          rcases x with ⟨x, hx⟩
          dsimp only [extendNorthShared]
          rw [congPM_apply_val, splicePairPM_val_apply]; dsimp only [splicePairFun]
          split_ifs with h1 h2 h3 h4
          · dsimp only at h1 ⊢; subst h1
            rw [← partner_def]; exact (Q.partner_eq_of_mem_edgeSet hx hcases.1).symm
          · dsimp only at h2 ⊢; subst h2
            rw [← partner_def]; exact (Q.partner_eq_of_mem_edgeSet hx hcases.2).symm
          · dsimp only at h3 ⊢; subst h3
            have hsw : s(tileNW dirs dirs.length, tileNW (dirs ++ [.north]) (dirs.length + 1)) ∈
                Q.edgeSet := by rw [Sym2.eq_swap]; exact hcases.1
            rw [← partner_def]; exact (Q.partner_eq_of_mem_edgeSet hx hsw).symm
          · dsimp only at h4 ⊢; subst h4
            have hsw : s(tileNE dirs dirs.length, tileNE (dirs ++ [.north]) (dirs.length + 1)) ∈
                Q.edgeSet := by rw [Sym2.eq_swap]; exact hcases.2
            rw [← partner_def]; exact (Q.partner_eq_of_mem_edgeSet hx hsw).symm
          · dsimp only
            rw [restrictNorthShared_val_apply dirs Q h]
            simp only [h3, h4, ↓reduceIte]
      right_inv := fun s ↦ by
        have hn := snakeVertices_append_north_notin dirs
        rcases s with P | ⟨P, hP⟩
        · have hin : s(tileNW (dirs ++ [.north]) (dirs.length + 1),
              tileNE (dirs ++ [.north]) (dirs.length + 1)) ∈ (extendNorthFree dirs P).edgeSet := by
            rw [mem_edgeSet_iff]; refine ⟨tileNW_mem_snakeVertices (by simp), ?_⟩
            dsimp only [extendNorthFree]; rw [congPM_apply_val, insertPairPM_val_apply]
            dsimp only [insertPairFun]; simp
          simp only [hin, ↓reduceDIte]; congr 1
          refine SnakePerfectMatching.ext (Subtype.ext (Equiv.ext fun x ↦ Subtype.ext ?_))
          rw [restrictNorthFree_val_apply]
          simpa only [partner_def] using partner_extendNorthFree_of_mem P x.2
        · have hnot : s(tileNW (dirs ++ [.north]) (dirs.length + 1),
              tileNE (dirs ++ [.north]) (dirs.length + 1)) ∉
              (extendNorthShared dirs P hP).edgeSet := by
            rw [mem_edgeSet_iff]; rintro ⟨_, hval⟩
            change ((extendNorthShared dirs P hP).toPerfectMatching.val ⟨_, _⟩).1 = _ at hval
            dsimp only [extendNorthShared] at hval
            rw [congPM_apply_val, splicePairPM_val_apply] at hval
            dsimp only [splicePairFun] at hval; simp only [↓reduceDIte] at hval
            exact hn.2.1 (hval ▸ tileNW_mem_snakeVertices le_rfl)
          simp only [hnot, ↓reduceDIte]; congr 1; apply Subtype.ext
          refine SnakePerfectMatching.ext (Subtype.ext (Equiv.ext fun x ↦ Subtype.ext ?_))
          rcases x with ⟨x, hx⟩
          rw [restrictNorthShared_val_apply]
          split_ifs with h1 h2
          · dsimp only at h1 ⊢; subst h1
            rw [← partner_def]; exact (P.partner_eq_of_mem_edgeSet hx hP).symm
          · dsimp only at h2 ⊢; subst h2
            have hsw : s(tileNE dirs dirs.length, tileNW dirs dirs.length) ∈ P.edgeSet := by
              rwa [Sym2.eq_swap]
            rw [← partner_def]; exact (P.partner_eq_of_mem_edgeSet hx hsw).symm
          · simpa only [partner_def] using partner_extendNorthShared_of_mem P hP hx h1 h2 }

/-- Canonical equivalence decomposing perfect matchings of `dirs ++ [.east]` into extensions
using the free right edge (`Sum.inl`) and extensions splicing the shared east edge of tile
`dirs.length` (`Sum.inr`). -/
noncomputable def appendEastEquiv (dirs : List SnakeDir) :
    SnakePerfectMatching (dirs ++ [.east]) ≃
      SnakePerfectMatching dirs ⊕
        { P : SnakePerfectMatching dirs //
          s(tileSE dirs dirs.length, tileNE dirs dirs.length) ∈ P.edgeSet } := by
  classical
  exact
    { toFun := fun Q ↦
        if h : s(tileSE (dirs ++ [.east]) (dirs.length + 1),
            tileNE (dirs ++ [.east]) (dirs.length + 1)) ∈ Q.edgeSet then
          Sum.inl (restrictEastFree dirs Q h)
        else
          Sum.inr (restrictEastShared dirs Q h)
      invFun := fun s ↦ match s with
        | .inl P => extendEastFree dirs P
        | .inr P => extendEastShared dirs P.1 P.2
      left_inv := fun Q ↦ by
        by_cases h : s(tileSE (dirs ++ [.east]) (dirs.length + 1),
            tileNE (dirs ++ [.east]) (dirs.length + 1)) ∈ Q.edgeSet
        · simp only [h, ↓reduceDIte]
          refine SnakePerfectMatching.ext (Subtype.ext (Equiv.ext fun x ↦ Subtype.ext ?_))
          rcases x with ⟨x, hx⟩
          dsimp only [extendEastFree]
          rw [congPM_apply_val, insertPairPM_val_apply]; dsimp only [insertPairFun]
          split_ifs with h1 h2
          · dsimp only at h1 ⊢; subst h1
            rw [← partner_def]; exact (Q.partner_eq_of_mem_edgeSet hx h).symm
          · dsimp only at h2 ⊢; subst h2
            have hsw : s(tileNE (dirs ++ [.east]) (dirs.length + 1),
                tileSE (dirs ++ [.east]) (dirs.length + 1)) ∈ Q.edgeSet := by rwa [Sym2.eq_swap]
            rw [← partner_def]; exact (Q.partner_eq_of_mem_edgeSet hx hsw).symm
          · exact restrictEastFree_val_apply dirs Q h _
        · simp only [h, ↓reduceDIte]
          have hcases := (partner_east_right_cases dirs Q).resolve_left h
          refine SnakePerfectMatching.ext (Subtype.ext (Equiv.ext fun x ↦ Subtype.ext ?_))
          rcases x with ⟨x, hx⟩
          dsimp only [extendEastShared]
          rw [congPM_apply_val, splicePairPM_val_apply]; dsimp only [splicePairFun]
          split_ifs with h1 h2 h3 h4
          · dsimp only at h1 ⊢; subst h1
            rw [← partner_def]; exact (Q.partner_eq_of_mem_edgeSet hx hcases.1).symm
          · dsimp only at h2 ⊢; subst h2
            rw [← partner_def]; exact (Q.partner_eq_of_mem_edgeSet hx hcases.2).symm
          · dsimp only at h3 ⊢; subst h3
            have hsw : s(tileSE dirs dirs.length, tileSE (dirs ++ [.east]) (dirs.length + 1)) ∈
                Q.edgeSet := by rw [Sym2.eq_swap]; exact hcases.1
            rw [← partner_def]; exact (Q.partner_eq_of_mem_edgeSet hx hsw).symm
          · dsimp only at h4 ⊢; subst h4
            have hsw : s(tileNE dirs dirs.length, tileNE (dirs ++ [.east]) (dirs.length + 1)) ∈
                Q.edgeSet := by rw [Sym2.eq_swap]; exact hcases.2
            rw [← partner_def]; exact (Q.partner_eq_of_mem_edgeSet hx hsw).symm
          · dsimp only
            rw [restrictEastShared_val_apply dirs Q h]
            simp only [h3, h4, ↓reduceIte]
      right_inv := fun s ↦ by
        have he := snakeVertices_append_east_notin dirs
        rcases s with P | ⟨P, hP⟩
        · have hin : s(tileSE (dirs ++ [.east]) (dirs.length + 1),
              tileNE (dirs ++ [.east]) (dirs.length + 1)) ∈ (extendEastFree dirs P).edgeSet := by
            rw [mem_edgeSet_iff]; refine ⟨tileSE_mem_snakeVertices (by simp), ?_⟩
            dsimp only [extendEastFree]; rw [congPM_apply_val, insertPairPM_val_apply]
            dsimp only [insertPairFun]; simp
          simp only [hin, ↓reduceDIte]; congr 1
          refine SnakePerfectMatching.ext (Subtype.ext (Equiv.ext fun x ↦ Subtype.ext ?_))
          rw [restrictEastFree_val_apply]
          simpa only [partner_def] using partner_extendEastFree_of_mem P x.2
        · have hnot : s(tileSE (dirs ++ [.east]) (dirs.length + 1),
              tileNE (dirs ++ [.east]) (dirs.length + 1)) ∉
              (extendEastShared dirs P hP).edgeSet := by
            rw [mem_edgeSet_iff]; rintro ⟨_, hval⟩
            change ((extendEastShared dirs P hP).toPerfectMatching.val ⟨_, _⟩).1 = _ at hval
            dsimp only [extendEastShared] at hval
            rw [congPM_apply_val, splicePairPM_val_apply] at hval
            dsimp only [splicePairFun] at hval; simp only [↓reduceDIte] at hval
            exact he.2.1 (hval ▸ tileSE_mem_snakeVertices le_rfl)
          simp only [hnot, ↓reduceDIte]; congr 1; apply Subtype.ext
          refine SnakePerfectMatching.ext (Subtype.ext (Equiv.ext fun x ↦ Subtype.ext ?_))
          rcases x with ⟨x, hx⟩
          rw [restrictEastShared_val_apply]
          split_ifs with h1 h2
          · dsimp only at h1 ⊢; subst h1
            rw [← partner_def]; exact (P.partner_eq_of_mem_edgeSet hx hP).symm
          · dsimp only at h2 ⊢; subst h2
            have hsw : s(tileNE dirs dirs.length, tileSE dirs dirs.length) ∈ P.edgeSet := by
              rwa [Sym2.eq_swap]
            rw [← partner_def]; exact (P.partner_eq_of_mem_edgeSet hx hsw).symm
          · simpa only [partner_def] using partner_extendEastShared_of_mem P hP hx h1 h2 }

@[simp, grind =]
theorem appendNorthEquiv_symm_inl (dirs : List SnakeDir) (P : SnakePerfectMatching dirs) :
    (appendNorthEquiv dirs).symm (.inl P) = extendNorthFree dirs P := by
  dsimp [appendNorthEquiv]

@[simp, grind =]
theorem appendNorthEquiv_symm_inr (dirs : List SnakeDir)
    (P : { P : SnakePerfectMatching dirs //
      s(tileNW dirs dirs.length, tileNE dirs dirs.length) ∈ P.edgeSet }) :
    (appendNorthEquiv dirs).symm (.inr P) = extendNorthShared dirs P.1 P.2 := by
  dsimp [appendNorthEquiv]

@[simp, grind =]
theorem appendEastEquiv_symm_inl (dirs : List SnakeDir) (P : SnakePerfectMatching dirs) :
    (appendEastEquiv dirs).symm (.inl P) = extendEastFree dirs P := by
  dsimp [appendEastEquiv]

@[simp, grind =]
theorem appendEastEquiv_symm_inr (dirs : List SnakeDir)
    (P : { P : SnakePerfectMatching dirs //
      s(tileSE dirs dirs.length, tileNE dirs dirs.length) ∈ P.edgeSet }) :
    (appendEastEquiv dirs).symm (.inr P) = extendEastShared dirs P.1 P.2 := by
  dsimp [appendEastEquiv]

end AppendDecomp

/-! ### 3. Edge-Set Formulas Under Appending -/

section AppendEdgeSet

private lemma edgeSet_eq_edgeSetPM {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) :
    P.edgeSet = edgeSetPM P.toPerfectMatching := by
  rw [edgeSet_def]; rfl

theorem edgeSet_extendNorthFree (dirs : List SnakeDir) (P : SnakePerfectMatching dirs) :
    (extendNorthFree dirs P).edgeSet =
      insert s(tileNW (dirs ++ [.north]) (dirs.length + 1),
        tileNE (dirs ++ [.north]) (dirs.length + 1)) P.edgeSet := by
  have hn := snakeVertices_append_north_notin dirs
  rw [edgeSet_eq_edgeSetPM, extendNorthFree, edgeSetPM_congPM,
    edgeSetPM_insertPairPM hn.1 hn.2.1 hn.2.2, edgeSet_eq_edgeSetPM]

theorem edgeSet_extendNorthShared (dirs : List SnakeDir) (P : SnakePerfectMatching dirs)
    (hP : s(tileNW dirs dirs.length, tileNE dirs dirs.length) ∈ P.edgeSet) :
    (extendNorthShared dirs P hP).edgeSet =
      insert s(tileNW (dirs ++ [.north]) (dirs.length + 1), tileNW dirs dirs.length)
        (insert s(tileNE (dirs ++ [.north]) (dirs.length + 1), tileNE dirs dirs.length)
          (P.edgeSet.erase s(tileNW dirs dirs.length, tileNE dirs dirs.length))) := by
  have hn := snakeVertices_append_north_notin dirs
  rw [edgeSet_eq_edgeSetPM, extendNorthShared, edgeSetPM_congPM,
    edgeSetPM_splicePairPM _ _ _ hn.1 hn.2.1 hn.2.2, edgeSet_eq_edgeSetPM]

theorem edgeSet_extendEastFree (dirs : List SnakeDir) (P : SnakePerfectMatching dirs) :
    (extendEastFree dirs P).edgeSet =
      insert s(tileSE (dirs ++ [.east]) (dirs.length + 1),
        tileNE (dirs ++ [.east]) (dirs.length + 1)) P.edgeSet := by
  have he := snakeVertices_append_east_notin dirs
  rw [edgeSet_eq_edgeSetPM, extendEastFree, edgeSetPM_congPM,
    edgeSetPM_insertPairPM he.1 he.2.1 he.2.2, edgeSet_eq_edgeSetPM]

theorem edgeSet_extendEastShared (dirs : List SnakeDir) (P : SnakePerfectMatching dirs)
    (hP : s(tileSE dirs dirs.length, tileNE dirs dirs.length) ∈ P.edgeSet) :
    (extendEastShared dirs P hP).edgeSet =
      insert s(tileSE (dirs ++ [.east]) (dirs.length + 1), tileSE dirs dirs.length)
        (insert s(tileNE (dirs ++ [.east]) (dirs.length + 1), tileNE dirs dirs.length)
          (P.edgeSet.erase s(tileSE dirs dirs.length, tileNE dirs dirs.length))) := by
  have he := snakeVertices_append_east_notin dirs
  rw [edgeSet_eq_edgeSetPM, extendEastShared, edgeSetPM_congPM,
    edgeSetPM_splicePairPM _ _ _ he.1 he.2.1 he.2.2, edgeSet_eq_edgeSetPM]

end AppendEdgeSet

end SnakePerfectMatching

end PaperLib.Combinatorics.SnakeGraph
