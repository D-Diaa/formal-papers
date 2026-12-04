module

public import PaperLib.Algebra.ClusterAlgebra.DirectedContraction

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Linear Span of Tree Extensions

This module proves that in any skew-symmetric, mutation-1-bounded exchange matrix `B`, if
removing a vertex `v₀` leaves a tree `T = diagramGraph B \ {v₀}` and `v₀` has at least two
neighbors, then all neighbors of `v₀` lie on a single simple path in `T` whose endpoints are
neighbors of `v₀`:

* `PaperLib.ClusterAlgebra.linear_span_of_tree_extension`

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras. II. Finite type classification*, Invent. Math.
  **154** (2003), no. 1, 63–121, Section 9 (Lemmas 9.6–9.8).
  DOI: `10.1007/s00222-003-0302-y`.
-/

public section

open Matrix TauCeti

namespace PaperLib.ClusterAlgebra

private lemma skew_symm_span {K : Type*} {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (i j : K) :
    B j i = -B i j := by
  have h := congrFun (congrFun hSkew i) j; simpa using h

private def finPathToWalk {V : Type*} {G : SimpleGraph V} :
    ∀ {m : ℕ} (p : Fin (m + 1) → V),
      (∀ i : Fin m, G.Adj (p i.castSucc) (p i.succ)) →
      G.Walk (p ⟨0, by omega⟩) (p ⟨m, by omega⟩)
  | 0, _, _ => SimpleGraph.Walk.nil
  | _ + 1, p, hadj =>
    SimpleGraph.Walk.cons (hadj ⟨0, by omega⟩)
      (finPathToWalk (fun i ↦ p i.succ) (fun i ↦ hadj i.succ))

private lemma finPathToWalk_length {V : Type*} {G : SimpleGraph V} :
    ∀ {m : ℕ} (p : Fin (m + 1) → V)
      (hadj : ∀ i : Fin m, G.Adj (p i.castSucc) (p i.succ)),
      (finPathToWalk p hadj).length = m
  | 0, _, _ => rfl
  | _ + 1, p, hadj => by
    simp only [finPathToWalk, SimpleGraph.Walk.length_cons,
      finPathToWalk_length (fun i ↦ p i.succ) (fun i ↦ hadj i.succ)]

private lemma mem_finPathToWalk_support {V : Type*} {G : SimpleGraph V} :
    ∀ {m : ℕ} (p : Fin (m + 1) → V)
      (hadj : ∀ i : Fin m, G.Adj (p i.castSucc) (p i.succ)) (v : V),
      v ∈ (finPathToWalk p hadj).support ↔ ∃ i : Fin (m + 1), p i = v
  | 0, p, _, v => by
    simp only [finPathToWalk, SimpleGraph.Walk.support_nil, List.mem_singleton]
    constructor
    · intro h; exact ⟨0, h.symm⟩
    · rintro ⟨i, rfl⟩; fin_cases i; rfl
  | _ + 1, p, hadj, v => by
    simp only [finPathToWalk, SimpleGraph.Walk.support_cons, List.mem_cons,
      mem_finPathToWalk_support (fun i ↦ p i.succ) (fun i ↦ hadj i.succ)]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨i.succ, rfl⟩
    · rintro ⟨i, rfl⟩
      refine Fin.cases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i

private lemma finPathToWalk_isPath {V : Type*} {G : SimpleGraph V} :
    ∀ {m : ℕ} (p : Fin (m + 1) → V) (_ : Function.Injective p)
      (hadj : ∀ i : Fin m, G.Adj (p i.castSucc) (p i.succ)),
      (finPathToWalk p hadj).IsPath
  | 0, _, _, _ => SimpleGraph.Walk.IsPath.nil
  | _ + 1, p, hinj, hadj => by
    rw [SimpleGraph.Walk.isPath_def]
    simp only [finPathToWalk, SimpleGraph.Walk.support_cons, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · rw [mem_finPathToWalk_support]
      rintro ⟨i, hi⟩
      have := congrArg Fin.val (hinj hi); simp at this
    · rw [← SimpleGraph.Walk.isPath_def]
      exact finPathToWalk_isPath (fun i ↦ p i.succ)
        (hinj.comp (Fin.succ_injective _)) (fun i ↦ hadj i.succ)

private lemma tree_finPath_no_chords {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    {m : ℕ} (p : Fin (m + 1) → V) (hinj : Function.Injective p)
    (hadj : ∀ i : Fin m, T.Adj (p i.castSucc) (p i.succ))
    {a b : Fin (m + 1)} (hab : T.Adj (p a) (p b)) :
    a.val + 1 = b.val ∨ b.val + 1 = a.val := by
  have hlt_case : ∀ {x y : Fin (m + 1)}, x.val < y.val → T.Adj (p x) (p y) → x.val + 1 = y.val := by
    intro x y hxy hA
    let d := y.val - x.val
    let sub : Fin (d + 1) → V := fun i ↦ p ⟨x.val + i.val, by omega⟩
    have hsub_inj : Function.Injective sub := fun i j h ↦ by
      have := congrArg Fin.val (hinj h); ext; dsimp at this; omega
    have hsub_adj : ∀ i : Fin d, T.Adj (sub i.castSucc) (sub i.succ) := fun i ↦ by
      have hst := hadj ⟨x.val + i.val, by omega⟩
      have hidx : (⟨x.val + i.val, by omega⟩ : Fin m).succ = ⟨x.val + (i.val + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simpa [sub, hidx] using hst
    have hsub0 : sub ⟨0, by omega⟩ = p x := by simp [sub]
    have hsubd : sub ⟨d, by omega⟩ = p y := by
      dsimp [sub, d]; congr 1; exact Fin.ext (by dsimp; omega)
    let P1 : T.Path (p x) (p y) :=
      ⟨(finPathToWalk sub hsub_adj).copy hsub0 hsubd,
        (SimpleGraph.Walk.isPath_copy _ hsub0 hsubd).mpr
          (finPathToWalk_isPath sub hsub_inj hsub_adj)⟩
    let P2 : T.Path (p x) (p y) :=
      ⟨SimpleGraph.Walk.cons hA SimpleGraph.Walk.nil,
        SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hA.ne])⟩
    have hEq : P1 = P2 :=
      (SimpleGraph.isAcyclic_iff_subsingleton_path.mp hTree.isAcyclic (p x) (p y)).elim P1 P2
    have hlen := congrArg (fun q : T.Path (p x) (p y) ↦ q.1.length) hEq
    simp only [P1, P2, SimpleGraph.Walk.length_copy, finPathToWalk_length,
      SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
    omega
  rcases lt_trichotomy a.val b.val with hlt | heq | hgt
  · exact Or.inl (hlt_case hlt hab)
  · exact absurd (congrArg p (Fin.ext heq)) hab.ne
  · exact Or.inr (hlt_case hgt hab.symm)

private lemma walk_getVert_inj {V : Type*} {G : SimpleGraph V} {u v : V}
    {w : G.Walk u v} (hw : w.IsPath) :
    Function.Injective (fun i : Fin (w.length + 1) ↦ w.getVert i.val) :=
  fun a b hab ↦ Fin.ext (hw.getVert_injOn (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt) hab)

private lemma two_leg_opp_sign {K : Type*} [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B)
    {v₀ : K} {q : {x : K // x ≠ v₀}} (hvq : B v₀ q.val = 0)
    {aL bL : ℕ}
    (L₁ : Fin (aL + 1) → {x : K // x ≠ v₀}) (L₂ : Fin (bL + 1) → {x : K // x ≠ v₀})
    (hI1 : Function.Injective L₁) (hI2 : Function.Injective L₂)
    (hq1 : ∀ i, L₁ i ≠ q) (hq2 : ∀ i, L₂ i ≠ q) (h12 : ∀ i j, L₁ i ≠ L₂ j)
    (hAq1 : B q.val (L₁ ⟨0, by omega⟩).val ≠ 0)
    (hAq2 : B q.val (L₂ ⟨0, by omega⟩).val ≠ 0)
    (hA1 : ∀ i : Fin aL, B (L₁ i.castSucc).val (L₁ i.succ).val ≠ 0)
    (hA2 : ∀ i : Fin bL, B (L₂ i.castSucc).val (L₂ i.succ).val ≠ 0)
    (hnq1 : ∀ i : Fin aL, B q.val (L₁ i.succ).val = 0)
    (hnq2 : ∀ i : Fin bL, B q.val (L₂ i.succ).val = 0)
    (hn11 : ∀ i j : Fin (aL + 1), i.val + 1 < j.val → B (L₁ i).val (L₁ j).val = 0)
    (hn22 : ∀ i j : Fin (bL + 1), i.val + 1 < j.val → B (L₂ i).val (L₂ j).val = 0)
    (hn12 : ∀ i j, B (L₁ i).val (L₂ j).val = 0)
    (hnv1 : ∀ i : Fin aL, B v₀ (L₁ i.castSucc).val = 0)
    (hnv2 : ∀ i : Fin bL, B v₀ (L₂ i.castSucc).val = 0)
    (hN1 : B v₀ (L₁ ⟨aL, by omega⟩).val ≠ 0)
    (hN2 : B v₀ (L₂ ⟨bL, by omega⟩).val ≠ 0) :
    B q.val (L₁ ⟨0, by omega⟩).val = -B q.val (L₂ ⟨0, by omega⟩).val := by
  have hdiag : ∀ x : K, B x x = 0 := fun x ↦ by have := skew_symm_span hSkew x x; omega
  have hsymm_ne : ∀ u w : K, B u w ≠ 0 ↔ B w u ≠ 0 := fun u w ↦ by
    rw [skew_symm_span hSkew]; exact neg_ne_zero
  have hsymm_z : ∀ u w : K, B u w = 0 → B w u = 0 := fun u w h ↦ by
    rw [skew_symm_span hSkew, h]; rfl
  let L := aL + bL + 4
  let c : Fin L → K := fun i ↦
    if h0 : i.val = 0 then v₀
    else if h1 : i.val ≤ aL + 1 then (L₁ ⟨aL + 1 - i.val, by omega⟩).val
    else if h2 : i.val = aL + 2 then q.val
    else (L₂ ⟨i.val - (aL + 3), by omega⟩).val
  have hc_inj : Function.Injective c := by
    intro x y hxy
    dsimp [c] at hxy
    split_ifs at hxy with hx0 hy0 hy1 hy2 hx1 hy1' hy2' hx2 hy1'' hy2''
    · exact Fin.ext (by omega)
    · exact absurd hxy.symm (L₁ _).2
    · exact absurd hxy.symm q.2
    · exact absurd hxy.symm (L₂ _).2
    · exact absurd hxy (L₁ _).2
    · have := congrArg Fin.val (hI1 (Subtype.ext hxy)); ext; dsimp at this; omega
    · exact absurd (Subtype.ext hxy) (hq1 _)
    · exact absurd (Subtype.ext hxy) (h12 _ _)
    · exact absurd hxy q.2
    · exact absurd (Subtype.ext hxy.symm) (hq1 _)
    · exact Fin.ext (by omega)
    · exact absurd (Subtype.ext hxy.symm) (hq2 _)
    · exact absurd hxy (L₂ _).2
    · exact absurd (Subtype.ext hxy.symm) (h12 _ _)
    · exact absurd (Subtype.ext hxy) (hq2 _)
    · have := congrArg Fin.val (hI2 (Subtype.ext hxy)); ext; dsimp at this; omega
  have hch_le : ∀ i j : Fin L, i.val ≤ j.val →
      (B (c i) (c j) ≠ 0 ↔ (i.val + 1) % L = j.val ∨ (j.val + 1) % L = i.val) := by
    intro i j hij
    have hnot_cyc : i.val + 1 ≠ j.val → (i.val = 0 → j.val ≠ L - 1) →
        ¬((i.val + 1) % L = j.val ∨ (j.val + 1) % L = i.val) := by
      intro h1 h2; rintro (h | h)
      · by_cases hil : i.val + 1 = L
        · rw [hil, Nat.mod_self] at h; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h; exact h1 h
      · by_cases hjl : j.val + 1 = L
        · rw [hjl, Nat.mod_self] at h; exact h2 h.symm (by omega)
        · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
    dsimp only [c]
    by_cases hi0 : i.val = 0
    · rw [dite_eq_left hi0]
      by_cases hj0 : j.val = 0
      · rw [dite_eq_left hj0, hdiag]
        exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h (hnot_cyc (by omega) (by omega))⟩
      · rw [dite_eq_right hj0]
        by_cases hj1 : j.val ≤ aL + 1
        · rw [dite_eq_left hj1]
          by_cases hjeq1 : j.val = 1
          · have hmod : (i.val + 1) % L = j.val := by rw [hi0, hjeq1, Nat.mod_eq_of_lt (by omega)]
            rw [iff_true_intro (Or.inl hmod), iff_true]
            have hidx : (⟨aL + 1 - j.val, by omega⟩ : Fin (aL + 1)) = ⟨aL, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx]; exact hN1
          · exact ⟨fun h ↦ (h (hnv1 ⟨aL + 1 - j.val, by omega⟩)).elim,
              fun h ↦ absurd h (hnot_cyc (by omega) (by omega))⟩
        · rw [dite_eq_right hj1]
          by_cases hj2 : j.val = aL + 2
          · rw [dite_eq_left hj2, hvq]
            exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h (hnot_cyc (by omega) (by omega))⟩
          · rw [dite_eq_right hj2]
            by_cases hjlast : j.val = L - 1
            · have hmod : (j.val + 1) % L = i.val := by
                rw [hi0, show j.val + 1 = L by omega, Nat.mod_self]
              rw [iff_true_intro (Or.inr hmod), iff_true]
              have hidx : (⟨j.val - (aL + 3), by omega⟩ : Fin (bL + 1)) = ⟨bL, by omega⟩ :=
                Fin.ext (by dsimp [L]; omega)
              rw [hidx]; exact hN2
            · exact ⟨fun h ↦ (h (hnv2 ⟨j.val - (aL + 3), by omega⟩)).elim,
                fun h ↦ absurd h (hnot_cyc (by omega) (by omega))⟩
    · rw [dite_eq_right hi0, dite_eq_right (show j.val ≠ 0 by omega)]
      by_cases hi1 : i.val ≤ aL + 1
      · rw [dite_eq_left hi1]
        by_cases hj1 : j.val ≤ aL + 1
        · rw [dite_eq_left hj1]
          by_cases hconsec : i.val + 1 = j.val
          · have hmod : (i.val + 1) % L = j.val := by rw [hconsec, Nat.mod_eq_of_lt j.isLt]
            rw [iff_true_intro (Or.inl hmod), iff_true, hsymm_ne]
            have hstep := hA1 ⟨aL + 1 - j.val, by omega⟩
            have hidx : (⟨aL + 1 - j.val, by omega⟩ : Fin aL).succ = ⟨aL + 1 - i.val, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rwa [hidx] at hstep
          · have hzero : B (L₁ ⟨aL + 1 - i.val, by omega⟩).val
                (L₁ ⟨aL + 1 - j.val, by omega⟩).val = 0 := by
              by_cases heq : i.val = j.val
              · simp [heq, hdiag]
              · exact hsymm_z _ _ (hn11 ⟨aL + 1 - j.val, by omega⟩
                  ⟨aL + 1 - i.val, by omega⟩ (by dsimp; omega))
            rw [hzero]
            exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h (hnot_cyc hconsec (by omega))⟩
        · rw [dite_eq_right hj1]
          by_cases hj2 : j.val = aL + 2
          · rw [dite_eq_left hj2]
            by_cases hil : i.val = aL + 1
            · have hmod : (i.val + 1) % L = j.val := by
                rw [hil, hj2, Nat.mod_eq_of_lt (by omega)]
              rw [iff_true_intro (Or.inl hmod), iff_true, hsymm_ne]
              have hidx : (⟨aL + 1 - i.val, by omega⟩ : Fin (aL + 1)) = ⟨0, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx]; exact hAq1
            · have hzero : B (L₁ ⟨aL + 1 - i.val, by omega⟩).val q.val = 0 := by
                have h0 := hsymm_z _ _ (hnq1 ⟨aL - i.val, by omega⟩)
                have hidx : (⟨aL - i.val, by omega⟩ : Fin aL).succ = ⟨aL + 1 - i.val, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rwa [hidx] at h0
              rw [hzero]
              exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h (hnot_cyc (by omega) (by omega))⟩
          · rw [dite_eq_right hj2, hn12]
            exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h (hnot_cyc (by omega) (by omega))⟩
      · rw [dite_eq_right hi1, dite_eq_right (show ¬(j.val ≤ aL + 1) by omega)]
        by_cases hi2 : i.val = aL + 2
        · rw [dite_eq_left hi2]
          by_cases hj2 : j.val = aL + 2
          · rw [dite_eq_left hj2, hdiag]
            exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h (hnot_cyc (by omega) (by omega))⟩
          · rw [dite_eq_right hj2]
            by_cases hj3 : j.val = aL + 3
            · have hmod : (i.val + 1) % L = j.val := by
                rw [hi2, hj3, Nat.mod_eq_of_lt (by omega)]
              rw [iff_true_intro (Or.inl hmod), iff_true]
              have hidx : (⟨j.val - (aL + 3), by omega⟩ : Fin (bL + 1)) = ⟨0, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx]; exact hAq2
            · have hzero : B q.val (L₂ ⟨j.val - (aL + 3), by omega⟩).val = 0 := by
                have h0 := hnq2 ⟨j.val - (aL + 4), by omega⟩
                have hidx : (⟨j.val - (aL + 4), by omega⟩ : Fin bL).succ =
                    ⟨j.val - (aL + 3), by omega⟩ := Fin.ext (by dsimp; omega)
                rwa [hidx] at h0
              rw [hzero]
              exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h (hnot_cyc (by omega) (by omega))⟩
        · rw [dite_eq_right hi2, dite_eq_right (show j.val ≠ aL + 2 by omega)]
          by_cases hconsec : i.val + 1 = j.val
          · have hmod : (i.val + 1) % L = j.val := by rw [hconsec, Nat.mod_eq_of_lt j.isLt]
            rw [iff_true_intro (Or.inl hmod), iff_true]
            have hstep := hA2 ⟨i.val - (aL + 3), by omega⟩
            have hidx : (⟨i.val - (aL + 3), by omega⟩ : Fin bL).succ =
                ⟨j.val - (aL + 3), by omega⟩ := Fin.ext (by dsimp; omega)
            rwa [hidx] at hstep
          · have hzero : B (L₂ ⟨i.val - (aL + 3), by omega⟩).val
                (L₂ ⟨j.val - (aL + 3), by omega⟩).val = 0 := by
              by_cases heq : i.val = j.val
              · simp [heq, hdiag]
              · exact hn22 ⟨i.val - (aL + 3), by omega⟩
                  ⟨j.val - (aL + 3), by omega⟩ (by dsimp; omega)
            rw [hzero]
            exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h (hnot_cyc hconsec (by omega))⟩
  have hch : ∀ i j : Fin L,
      B (c i) (c j) ≠ 0 ↔ (i.val + 1) % L = j.val ∨ (j.val + 1) % L = i.val := fun i j ↦ by
    rcases le_total i.val j.val with hij | hji
    · exact hch_le i j hij
    · rw [hsymm_ne, hch_le j i hji, or_comm]
  have hcyc := chordless_cycle_cyclic hSkew h1b (by omega : 3 ≤ L) c hc_inj hch
  have h12_eq := (hcyc ⟨aL + 1, by omega⟩).trans (hcyc ⟨aL + 2, by omega⟩).symm
  have hc1 : c ⟨aL + 1, by omega⟩ = (L₁ ⟨0, by omega⟩).val := by simp [c]
  have hc2 : c ⟨(aL + 1 + 1) % L, Nat.mod_lt _ (by omega)⟩ = q.val := by
    have hmod : (aL + 1 + 1) % L = aL + 2 := Nat.mod_eq_of_lt (by omega)
    simp [c, hmod]
  have hc2' : c ⟨aL + 2, by omega⟩ = q.val := by simp [c]
  have hc3 : c ⟨(aL + 2 + 1) % L, Nat.mod_lt _ (by omega)⟩ = (L₂ ⟨0, by omega⟩).val := by
    have hmod : (aL + 2 + 1) % L = aL + 3 := Nat.mod_eq_of_lt (by omega)
    simp [c, hmod]
  dsimp only at h12_eq
  rw [hc1, hc2, hc2', hc3, skew_symm_span hSkew q.val (L₁ ⟨0, by omega⟩).val] at h12_eq
  omega

private lemma one_leg_cyclic {K : Type*} [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B)
    {v₀ : K} {q : {x : K // x ≠ v₀}} (hvq : B v₀ q.val ≠ 0)
    {aL : ℕ} (L₁ : Fin (aL + 1) → {x : K // x ≠ v₀})
    (hI1 : Function.Injective L₁) (hq1 : ∀ i, L₁ i ≠ q)
    (hAq1 : B q.val (L₁ ⟨0, by omega⟩).val ≠ 0)
    (hA1 : ∀ i : Fin aL, B (L₁ i.castSucc).val (L₁ i.succ).val ≠ 0)
    (hnq1 : ∀ i : Fin aL, B q.val (L₁ i.succ).val = 0)
    (hn11 : ∀ i j : Fin (aL + 1), i.val + 1 < j.val → B (L₁ i).val (L₁ j).val = 0)
    (hnv1 : ∀ i : Fin aL, B v₀ (L₁ i.castSucc).val = 0)
    (hN1 : B v₀ (L₁ ⟨aL, by omega⟩).val ≠ 0) :
    B q.val (L₁ ⟨0, by omega⟩).val = B v₀ q.val ∧
    B (L₁ ⟨aL, by omega⟩).val v₀ = B v₀ q.val ∧
    ∀ i : Fin aL, B (L₁ i.castSucc).val (L₁ i.succ).val = B v₀ q.val := by
  have hdiag : ∀ x : K, B x x = 0 := fun x ↦ by have := skew_symm_span hSkew x x; omega
  have hsymm_ne : ∀ u w : K, B u w ≠ 0 ↔ B w u ≠ 0 := fun u w ↦ by
    rw [skew_symm_span hSkew]; exact neg_ne_zero
  let L := aL + 3
  let c : Fin L → K := fun i ↦
    if h0 : i.val = 0 then v₀
    else if h1 : i.val = 1 then q.val
    else (L₁ ⟨i.val - 2, by omega⟩).val
  have hc_inj : Function.Injective c := by
    intro x y hxy
    dsimp [c] at hxy
    split_ifs at hxy with hx0 hy0 hy1 hx1 hy1'
    · exact Fin.ext (by omega)
    · exact absurd hxy.symm q.2
    · exact absurd hxy.symm (L₁ _).2
    · exact absurd hxy q.2
    · exact Fin.ext (by omega)
    · exact absurd (Subtype.ext hxy.symm) (hq1 _)
    · exact absurd hxy (L₁ _).2
    · exact absurd (Subtype.ext hxy) (hq1 _)
    · have := congrArg Fin.val (hI1 (Subtype.ext hxy)); ext; dsimp at this; omega
  have hch_le : ∀ i j : Fin L, i.val ≤ j.val →
      (B (c i) (c j) ≠ 0 ↔ (i.val + 1) % L = j.val ∨ (j.val + 1) % L = i.val) := by
    intro i j hij
    have hnot_cyc : i.val + 1 ≠ j.val → (i.val = 0 → j.val ≠ L - 1) →
        ¬((i.val + 1) % L = j.val ∨ (j.val + 1) % L = i.val) := by
      intro h1 h2; rintro (h | h)
      · by_cases hil : i.val + 1 = L
        · rw [hil, Nat.mod_self] at h; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h; exact h1 h
      · by_cases hjl : j.val + 1 = L
        · rw [hjl, Nat.mod_self] at h; exact h2 h.symm (by omega)
        · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
    dsimp only [c]
    by_cases hi0 : i.val = 0
    · rw [dite_eq_left hi0]
      by_cases hj0 : j.val = 0
      · rw [dite_eq_left hj0, hdiag]
        exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h (hnot_cyc (by omega) (by omega))⟩
      · rw [dite_eq_right hj0]
        by_cases hj1 : j.val = 1
        · rw [dite_eq_left hj1]
          have hmod : (i.val + 1) % L = j.val := by rw [hi0, hj1, Nat.mod_eq_of_lt (by omega)]
          rw [iff_true_intro (Or.inl hmod), iff_true]; exact hvq
        · rw [dite_eq_right hj1]
          by_cases hjlast : j.val = L - 1
          · have hmod : (j.val + 1) % L = i.val := by
              rw [hi0, show j.val + 1 = L by omega, Nat.mod_self]
            rw [iff_true_intro (Or.inr hmod), iff_true]
            have hidx : (⟨j.val - 2, by omega⟩ : Fin (aL + 1)) = ⟨aL, by omega⟩ :=
              Fin.ext (by dsimp [L]; omega)
            rw [hidx]; exact hN1
          · exact ⟨fun h ↦ (h (hnv1 ⟨j.val - 2, by omega⟩)).elim,
              fun h ↦ absurd h (hnot_cyc (by omega) (by omega))⟩
    · rw [dite_eq_right hi0, dite_eq_right (show j.val ≠ 0 by omega)]
      by_cases hi1 : i.val = 1
      · rw [dite_eq_left hi1]
        by_cases hj1 : j.val = 1
        · rw [dite_eq_left hj1, hdiag]
          exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h (hnot_cyc (by omega) (by omega))⟩
        · rw [dite_eq_right hj1]
          by_cases hj2 : j.val = 2
          · have hmod : (i.val + 1) % L = j.val := by rw [hi1, hj2, Nat.mod_eq_of_lt (by omega)]
            rw [iff_true_intro (Or.inl hmod), iff_true]
            have hidx : (⟨j.val - 2, by omega⟩ : Fin (aL + 1)) = ⟨0, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx]; exact hAq1
          · have hzero : B q.val (L₁ ⟨j.val - 2, by omega⟩).val = 0 := by
              have h0 := hnq1 ⟨j.val - 3, by omega⟩
              have hidx : (⟨j.val - 3, by omega⟩ : Fin aL).succ = ⟨j.val - 2, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rwa [hidx] at h0
            rw [hzero]
            exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h (hnot_cyc (by omega) (by omega))⟩
      · rw [dite_eq_right hi1, dite_eq_right (show j.val ≠ 1 by omega)]
        by_cases hconsec : i.val + 1 = j.val
        · have hmod : (i.val + 1) % L = j.val := by rw [hconsec, Nat.mod_eq_of_lt j.isLt]
          rw [iff_true_intro (Or.inl hmod), iff_true]
          have hstep := hA1 ⟨i.val - 2, by omega⟩
          have hidx : (⟨i.val - 2, by omega⟩ : Fin aL).succ = ⟨j.val - 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [hidx] at hstep
        · have hzero : B (L₁ ⟨i.val - 2, by omega⟩).val (L₁ ⟨j.val - 2, by omega⟩).val = 0 := by
            by_cases heq : i.val = j.val
            · simp [heq, hdiag]
            · exact hn11 ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩ (by dsimp; omega)
          rw [hzero]
          exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h (hnot_cyc hconsec (by omega))⟩
  have hch : ∀ i j : Fin L,
      B (c i) (c j) ≠ 0 ↔ (i.val + 1) % L = j.val ∨ (j.val + 1) % L = i.val := fun i j ↦ by
    rcases le_total i.val j.val with hij | hji
    · exact hch_le i j hij
    · rw [hsymm_ne, hch_le j i hji, or_comm]
  have hcyc := chordless_cycle_cyclic hSkew h1b (by omega : 3 ≤ L) c hc_inj hch
  have h01 : c ⟨0, by omega⟩ = v₀ ∧ c ⟨1 % L, Nat.mod_lt _ (by omega)⟩ = q.val := by
    have h1m : 1 % L = 1 := Nat.mod_eq_of_lt (by omega)
    simp only [c, h1m, one_ne_zero, ↓reduceDIte, and_self]
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · have h := hcyc ⟨1, by omega⟩
    rw [h01.1, h01.2] at h
    have h1 : c ⟨1, by omega⟩ = q.val := by simp only [c, one_ne_zero, ↓reduceDIte]
    have h2 : c ⟨(1 + 1) % L, Nat.mod_lt _ (by omega)⟩ = (L₁ ⟨0, by omega⟩).val := by
      have h2m : (1 + 1) % L = 2 := Nat.mod_eq_of_lt (by omega)
      simp only [c, h2m, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceDIte]
    dsimp only at h; rwa [h1, h2] at h
  · have h := hcyc ⟨aL + 2, by omega⟩
    rw [h01.1, h01.2] at h
    have h1 : c ⟨aL + 2, by omega⟩ = (L₁ ⟨aL, by omega⟩).val := by simp [c]
    have h2 : c ⟨(aL + 2 + 1) % L, Nat.mod_lt _ (by omega)⟩ = v₀ := by
      have : (aL + 2 + 1) % L = 0 := by rw [show aL + 2 + 1 = L by omega, Nat.mod_self]
      simp [c, this]
    dsimp only at h; rwa [h1, h2] at h
  · have h := hcyc ⟨i.val + 2, by omega⟩
    rw [h01.1, h01.2] at h
    have h1 : c ⟨i.val + 2, by omega⟩ = (L₁ i.castSucc).val := by
      simp only [c, show i.val + 2 ≠ 0 by omega, show i.val + 2 ≠ 1 by omega, ↓reduceDIte]
      congr 2
    have h2 : c ⟨(i.val + 2 + 1) % L, Nat.mod_lt _ (by omega)⟩ = (L₁ i.succ).val := by
      have hmod : (i.val + 2 + 1) % L = i.val + 3 := Nat.mod_eq_of_lt (by omega)
      simp only [c, hmod, show i.val + 3 ≠ 0 by omega, show i.val + 3 ≠ 1 by omega, ↓reduceDIte]
      congr 2
    dsimp only at h; rwa [h1, h2] at h

/-- **Linear Span of Tree Extensions**: If removing `v₀` from `diagramGraph B` leaves a tree `T`
and `v₀` has at least two neighbors, then all neighbors of `v₀` lie on a single simple path in `T`
whose endpoints are neighbors of `v₀`. -/
theorem linear_span_of_tree_extension {K : Type*} [Finite K] [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B)
    (v₀ : K) (hTree : ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).IsTree)
    (h2 : ∃ a b : K, a ≠ b ∧ B v₀ a ≠ 0 ∧ B v₀ b ≠ 0) :
    ∃ (m : ℕ) (p : Fin (m + 1) → K),
      1 ≤ m ∧ Function.Injective p ∧
      (∀ i : Fin (m + 1), p i ≠ v₀) ∧
      (∀ i : Fin m, B (p i.castSucc) (p i.succ) ≠ 0) ∧
      B v₀ (p ⟨0, by omega⟩) ≠ 0 ∧ B v₀ (p ⟨m, by omega⟩) ≠ 0 ∧
      ∀ z : K, B v₀ z ≠ 0 → z ∈ Set.range p := by
  rcases nonempty_fintype K with ⟨_⟩
  let V := {x : K // x ≠ v₀}
  let T : SimpleGraph V := (TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}
  have hT_adj : ∀ x y : V, T.Adj x y ↔ B x.val y.val ≠ 0 := fun x y ↦
    diagramGraph_adj_iff_ne_zero hSkew
  have hdiag : ∀ x : K, B x x = 0 := fun x ↦ by have := skew_symm_span hSkew x x; omega
  have hne_v0 : ∀ x : K, B v₀ x ≠ 0 → x ≠ v₀ := fun x hx h ↦ hx (h ▸ hdiag v₀)
  let walkOf : ∀ u v : V, T.Walk u v := fun u v ↦ (hTree.existsUnique_path u v).choose
  have hwalkOf_isPath : ∀ u v : V, (walkOf u v).IsPath :=
    fun u v ↦ (hTree.existsUnique_path u v).choose_spec.1
  let N_fin : Finset V := Finset.univ.filter (fun x : V ↦ B v₀ x.val ≠ 0)
  have hN_nonempty : (N_fin ×ˢ N_fin).Nonempty := by
    obtain ⟨a, _, _, ha, _⟩ := h2
    let aV : V := ⟨a, hne_v0 a ha⟩
    have haN : aV ∈ N_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    exact ⟨(aV, aV), Finset.mem_product.mpr ⟨haN, haN⟩⟩
  obtain ⟨⟨a, b⟩, hab_mem, hab_max⟩ :=
    Finset.exists_max_image (N_fin ×ˢ N_fin) (fun uv ↦ (walkOf uv.1 uv.2).length) hN_nonempty
  have haN : B v₀ a.val ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hab_mem).1).2
  have hbN : B v₀ b.val ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hab_mem).2).2
  let w : T.Walk a b := walkOf a b
  have hw_path : w.IsPath := hwalkOf_isPath a b
  let m := w.length
  have hm_ge1 : 1 ≤ m := by
    obtain ⟨x₀, y₀, hxy, hx₀, hy₀⟩ := h2
    let xV : V := ⟨x₀, hne_v0 x₀ hx₀⟩
    let yV : V := ⟨y₀, hne_v0 y₀ hy₀⟩
    have hxyV : xV ≠ yV := fun h ↦ hxy (congrArg Subtype.val h)
    have hlen_pos : 1 ≤ (walkOf xV yV).length := by
      by_contra h0
      have hl0 : (walkOf xV yV).length = 0 := by omega
      exact hxyV (SimpleGraph.Walk.eq_of_length_eq_zero hl0)
    have hxy_mem : (xV, yV) ∈ N_fin ×ˢ N_fin := Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀⟩⟩
    exact le_trans hlen_pos (hab_max (xV, yV) hxy_mem)
  let pV : Fin (m + 1) → V := fun i ↦ w.getVert i.val
  have hpV_inj : Function.Injective pV := walk_getVert_inj hw_path
  have hpV_adj : ∀ i : Fin m, T.Adj (pV i.castSucc) (pV i.succ) := fun i ↦ w.adj_getVert_succ i.isLt
  have hpV_0 : pV ⟨0, by omega⟩ = a := w.getVert_zero
  have hpV_m : pV ⟨m, by omega⟩ = b := w.getVert_length
  refine ⟨m, fun i ↦ (pV i).val, hm_ge1, Subtype.val_injective.comp hpV_inj,
    fun i ↦ (pV i).2, fun i ↦ (hT_adj _ _).mp (hpV_adj i),
    by dsimp; rw [show pV 0 = a from hpV_0]; exact haN, by dsimp; rw [hpV_m]; exact hbN, ?_⟩
  intro z hz
  by_contra hz_not
  let zV : V := ⟨z, hne_v0 z hz⟩
  have hz_not_pV : ∀ i : Fin (m + 1), pV i ≠ zV := fun i h ↦
    hz_not ⟨i, congrArg Subtype.val h⟩
  let u : T.Walk zV a := walkOf zV a
  have hu_path : u.IsPath := hwalkOf_isPath zV a
  let kLen := u.length
  let uV : Fin (kLen + 1) → V := fun i ↦ u.getVert i.val
  have huV_inj : Function.Injective uV := walk_getVert_inj hu_path
  have huV_adj : ∀ i : Fin kLen, T.Adj (uV i.castSucc) (uV i.succ) :=
    fun i ↦ u.adj_getVert_succ i.isLt
  have huV_0 : uV ⟨0, by omega⟩ = zV := u.getVert_zero
  have huV_end : uV ⟨kLen, by omega⟩ = a := u.getVert_length
  let hits : Finset (Fin (kLen + 1)) :=
    Finset.univ.filter (fun k ↦ ∃ j : Fin (m + 1), pV j = uV k)
  have hhits_ne : hits.Nonempty := ⟨⟨kLen, by omega⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ⟨⟨0, by omega⟩, hpV_0.trans huV_end.symm⟩⟩⟩
  let k₀ : Fin (kLen + 1) := hits.min' hhits_ne
  obtain ⟨j₀, hj₀_eq⟩ := (Finset.mem_filter.mp (Finset.min'_mem hits hhits_ne)).2
  change pV j₀ = uV k₀ at hj₀_eq
  have hk₀_min : ∀ k : Fin (kLen + 1), k.val < k₀.val → ∀ j : Fin (m + 1), pV j ≠ uV k := by
    intro k hk j hj
    have hle := Finset.min'_le hits k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hj⟩⟩)
    exact absurd hk (not_lt_of_ge hle)
  have hk₀_pos : 0 < k₀.val := by
    by_contra h0
    have hk0 : k₀ = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hk0, huV_0] at hj₀_eq
    exact hz_not_pV j₀ hj₀_eq
  have hk₀_le : k₀.val ≤ kLen := Nat.le_of_lt_succ k₀.isLt
  have hj₀_pos : 0 < j₀.val := by
    by_contra h0
    have hj0 : j₀ = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hj0, hpV_0] at hj₀_eq
    let comb : Fin (k₀.val + m + 1) → V := fun i ↦
      if h : i.val < k₀.val then uV ⟨i.val, by omega⟩ else pV ⟨i.val - k₀.val, by omega⟩
    have hcomb_inj : Function.Injective comb := by
      intro x y hxy
      dsimp [comb] at hxy
      split_ifs at hxy with hx hy hy'
      · exact Fin.ext (by simpa using congrArg Fin.val (huV_inj hxy))
      · exact absurd hxy.symm (hk₀_min ⟨x.val, by omega⟩ hx _)
      · exact absurd hxy (hk₀_min ⟨y.val, by omega⟩ hy' _)
      · have := congrArg Fin.val (hpV_inj hxy); exact Fin.ext (by dsimp at this; omega)
    have hcomb_adj : ∀ i : Fin (k₀.val + m), T.Adj (comb i.castSucc) (comb i.succ) := fun i ↦ by
      dsimp only [comb, Fin.val_castSucc, Fin.val_succ]
      by_cases hi : i.val + 1 < k₀.val
      · simp only [show i.val < k₀.val by omega, hi, ↓reduceDIte]
        exact huV_adj ⟨i.val, by omega⟩
      · by_cases hi' : i.val < k₀.val
        · simp only [hi', hi, ↓reduceDIte]
          have hr : pV ⟨i.val + 1 - k₀.val, by omega⟩ = uV k₀ := by
            have hidx : (⟨i.val + 1 - k₀.val, by omega⟩ : Fin (m + 1)) = ⟨0, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx, hpV_0, hj₀_eq]
          rw [hr]
          have hstep := huV_adj ⟨i.val, by omega⟩
          have hidx : (⟨i.val, by omega⟩ : Fin kLen).succ = k₀ := Fin.ext (by dsimp; omega)
          rwa [hidx] at hstep
        · simp only [hi', hi, ↓reduceDIte]
          have hstep := hpV_adj ⟨i.val - k₀.val, by omega⟩
          have hidx : (⟨i.val - k₀.val, by omega⟩ : Fin m).succ =
              ⟨i.val + 1 - k₀.val, by omega⟩ := Fin.ext (by dsimp; omega)
          rwa [hidx] at hstep
    have hc0 : comb ⟨0, by omega⟩ = zV := by
      simp only [comb, hk₀_pos, ↓reduceDIte]; exact huV_0
    have hcm : comb ⟨k₀.val + m, by omega⟩ = b := by
      simp only [comb, show ¬(k₀.val + m < k₀.val) by omega, ↓reduceDIte]
      have hidx : (⟨k₀.val + m - k₀.val, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]; exact hpV_m
    let Pzb : T.Path zV b :=
      ⟨(finPathToWalk comb hcomb_adj).copy hc0 hcm,
        (SimpleGraph.Walk.isPath_copy _ hc0 hcm).mpr
          (finPathToWalk_isPath comb hcomb_inj hcomb_adj)⟩
    have hEq : Pzb = ⟨walkOf zV b, hwalkOf_isPath zV b⟩ :=
      (SimpleGraph.isAcyclic_iff_subsingleton_path.mp hTree.isAcyclic zV b).elim _ _
    have hlen : (walkOf zV b).length = k₀.val + m := by
      have h := congrArg (fun q : T.Path zV b ↦ q.1.length) hEq
      simp only [Pzb, SimpleGraph.Walk.length_copy, finPathToWalk_length] at h
      exact h.symm
    have hzb_mem : (zV, b) ∈ N_fin ×ˢ N_fin := Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbN⟩⟩
    have hle := hab_max (zV, b) hzb_mem
    dsimp only [m, w] at hlen hle
    omega
  have hj₀_lt : j₀.val < m := by
    by_contra hge
    have hj₀_le : j₀.val ≤ m := Nat.le_of_lt_succ j₀.isLt
    have hjm : j₀ = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hjm, hpV_m] at hj₀_eq
    let comb : Fin (k₀.val + m + 1) → V := fun i ↦
      if h : i.val < k₀.val then uV ⟨i.val, by omega⟩ else pV ⟨k₀.val + m - i.val, by omega⟩
    have hcomb_inj : Function.Injective comb := by
      intro x y hxy
      dsimp [comb] at hxy
      split_ifs at hxy with hx hy hy'
      · exact Fin.ext (by simpa using congrArg Fin.val (huV_inj hxy))
      · exact absurd hxy.symm (hk₀_min ⟨x.val, by omega⟩ hx _)
      · exact absurd hxy (hk₀_min ⟨y.val, by omega⟩ hy' _)
      · have := congrArg Fin.val (hpV_inj hxy); exact Fin.ext (by dsimp at this; omega)
    have hcomb_adj : ∀ i : Fin (k₀.val + m), T.Adj (comb i.castSucc) (comb i.succ) := fun i ↦ by
      dsimp only [comb, Fin.val_castSucc, Fin.val_succ]
      by_cases hi : i.val + 1 < k₀.val
      · simp only [show i.val < k₀.val by omega, hi, ↓reduceDIte]
        exact huV_adj ⟨i.val, by omega⟩
      · by_cases hi' : i.val < k₀.val
        · simp only [hi', hi, ↓reduceDIte]
          have hr : pV ⟨k₀.val + m - (i.val + 1), by omega⟩ = uV k₀ := by
            have hidx : (⟨k₀.val + m - (i.val + 1), by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx, hpV_m, hj₀_eq]
          rw [hr]
          have hstep := huV_adj ⟨i.val, by omega⟩
          have hidx : (⟨i.val, by omega⟩ : Fin kLen).succ = k₀ := Fin.ext (by dsimp; omega)
          rwa [hidx] at hstep
        · simp only [hi', hi, ↓reduceDIte]
          have hstep := (hpV_adj ⟨k₀.val + m - (i.val + 1), by omega⟩).symm
          have hidx : (⟨k₀.val + m - (i.val + 1), by omega⟩ : Fin m).succ =
              ⟨k₀.val + m - i.val, by omega⟩ := Fin.ext (by dsimp; omega)
          rwa [hidx] at hstep
    have hc0 : comb ⟨0, by omega⟩ = zV := by
      simp only [comb, hk₀_pos, ↓reduceDIte]; exact huV_0
    have hcm : comb ⟨k₀.val + m, by omega⟩ = a := by
      simp only [comb, show ¬(k₀.val + m < k₀.val) by omega, ↓reduceDIte]
      have hidx : (⟨k₀.val + m - (k₀.val + m), by omega⟩ : Fin (m + 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]; exact hpV_0
    let Pza : T.Path zV a :=
      ⟨(finPathToWalk comb hcomb_adj).copy hc0 hcm,
        (SimpleGraph.Walk.isPath_copy _ hc0 hcm).mpr
          (finPathToWalk_isPath comb hcomb_inj hcomb_adj)⟩
    have hEq : Pza = ⟨walkOf zV a, hwalkOf_isPath zV a⟩ :=
      (SimpleGraph.isAcyclic_iff_subsingleton_path.mp hTree.isAcyclic zV a).elim _ _
    have hlen : (walkOf zV a).length = k₀.val + m := by
      have h := congrArg (fun q : T.Path zV a ↦ q.1.length) hEq
      simp only [Pza, SimpleGraph.Walk.length_copy, finPathToWalk_length] at h
      exact h.symm
    have hza_mem : (zV, a) ∈ N_fin ×ˢ N_fin := Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, haN⟩⟩
    have hle := hab_max (zV, a) hza_mem
    dsimp only [m, w] at hlen hle
    omega
  -- Extract the 3 legs from q = pV j₀ = uV k₀ to nearest neighbors of v₀.
  let q := pV j₀
  let S0 : Finset (Fin (m + 1)) :=
    Finset.univ.filter (fun j ↦ j.val < j₀.val ∧ B v₀ (pV j).val ≠ 0)
  have hS0_ne : S0.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hj₀_pos, by rw [hpV_0]; exact haN⟩⟩
  let j₁ : Fin (m + 1) := S0.max' hS0_ne
  have hj₁_lt : j₁.val < j₀.val := (Finset.mem_filter.mp (Finset.max'_mem S0 hS0_ne)).2.1
  have hj₁_N : B v₀ (pV j₁).val ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S0 hS0_ne)).2.2
  have hj₁_max : ∀ j : Fin (m + 1), j₁.val < j.val → j.val < j₀.val → B v₀ (pV j).val = 0 := by
    intro j h1 h2; by_contra hne
    have hle := Finset.le_max' S0 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hne⟩)
    exact absurd h1 (not_lt_of_ge hle)
  let S1 : Finset (Fin (m + 1)) :=
    Finset.univ.filter (fun j ↦ j₀.val < j.val ∧ B v₀ (pV j).val ≠ 0)
  have hS1_ne : S1.Nonempty := ⟨⟨m, by omega⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hj₀_lt, by rw [hpV_m]; exact hbN⟩⟩
  let j₂ : Fin (m + 1) := S1.min' hS1_ne
  have hj₂_gt : j₀.val < j₂.val := (Finset.mem_filter.mp (Finset.min'_mem S1 hS1_ne)).2.1
  have hj₂_N : B v₀ (pV j₂).val ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S1 hS1_ne)).2.2
  have hj₂_min : ∀ j : Fin (m + 1), j₀.val < j.val → j.val < j₂.val → B v₀ (pV j).val = 0 := by
    intro j h1 h2; by_contra hne
    have hle := Finset.min'_le S1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hne⟩)
    exact absurd h2 (not_lt_of_ge hle)
  let S2 : Finset (Fin (kLen + 1)) :=
    Finset.univ.filter (fun k ↦ k.val < k₀.val ∧ B v₀ (uV k).val ≠ 0)
  have hS2_ne : S2.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hk₀_pos, by rw [huV_0]; exact hz⟩⟩
  let k₁ : Fin (kLen + 1) := S2.max' hS2_ne
  have hk₁_lt : k₁.val < k₀.val := (Finset.mem_filter.mp (Finset.max'_mem S2 hS2_ne)).2.1
  have hk₁_N : B v₀ (uV k₁).val ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S2 hS2_ne)).2.2
  have hk₁_max : ∀ k : Fin (kLen + 1), k₁.val < k.val → k.val < k₀.val → B v₀ (uV k).val = 0 := by
    intro k h1 h2; by_contra hne
    have hle := Finset.le_max' S2 k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hne⟩)
    exact absurd h1 (not_lt_of_ge hle)
  let m0 := j₀.val - j₁.val - 1
  let m1 := j₂.val - j₀.val - 1
  let m2 := k₀.val - k₁.val - 1
  have hj₂_le : j₂.val ≤ m := Nat.le_of_lt_succ j₂.isLt
  let leg0 : Fin (m0 + 1) → V := fun i ↦ pV ⟨j₀.val - 1 - i.val, by omega⟩
  let leg1 : Fin (m1 + 1) → V := fun i ↦ pV ⟨j₀.val + 1 + i.val, by omega⟩
  let leg2 : Fin (m2 + 1) → V := fun i ↦ uV ⟨k₀.val - 1 - i.val, by omega⟩
  have hleg0_inj : Function.Injective leg0 := fun x y h ↦
    Fin.ext (by have := congrArg Fin.val (hpV_inj h); dsimp at this; omega)
  have hleg1_inj : Function.Injective leg1 := fun x y h ↦
    Fin.ext (by have := congrArg Fin.val (hpV_inj h); dsimp at this; omega)
  have hleg2_inj : Function.Injective leg2 := fun x y h ↦
    Fin.ext (by have := congrArg Fin.val (huV_inj h); dsimp at this; omega)
  have hleg0_q : ∀ i, leg0 i ≠ q := fun i h ↦ by
    have := congrArg Fin.val (hpV_inj h); dsimp at this; omega
  have hleg1_q : ∀ i, leg1 i ≠ q := fun i h ↦ by
    have := congrArg Fin.val (hpV_inj h); dsimp at this; omega
  have hleg2_q : ∀ i, leg2 i ≠ q := fun i h ↦ by
    have h' : uV ⟨k₀.val - 1 - i.val, by omega⟩ = uV k₀ := h.trans hj₀_eq
    have := congrArg Fin.val (huV_inj h'); dsimp at this; omega
  have hdisj01 : ∀ i j, leg0 i ≠ leg1 j := fun i j h ↦ by
    have := congrArg Fin.val (hpV_inj h); dsimp at this; omega
  have hdisj02 : ∀ i j, leg0 i ≠ leg2 j := fun i j h ↦
    hk₀_min ⟨k₀.val - 1 - j.val, by omega⟩ (by dsimp; omega) _ h
  have hdisj12 : ∀ i j, leg1 i ≠ leg2 j := fun i j h ↦
    hk₀_min ⟨k₀.val - 1 - j.val, by omega⟩ (by dsimp; omega) _ h
  have hadj_q0 : T.Adj q (leg0 ⟨0, by omega⟩) := by
    have hstep := (hpV_adj ⟨j₀.val - 1, by omega⟩).symm
    have h1 : (⟨j₀.val - 1, by omega⟩ : Fin m).succ = j₀ := Fin.ext (by dsimp; omega)
    have h2 : (⟨j₀.val - 1, by omega⟩ : Fin m).castSucc = ⟨j₀.val - 1 - 0, by omega⟩ :=
      Fin.ext (by simp)
    rwa [h1, h2] at hstep
  have hadj_q1 : T.Adj q (leg1 ⟨0, by omega⟩) := by
    have hstep := hpV_adj ⟨j₀.val, by omega⟩
    have h1 : (⟨j₀.val, by omega⟩ : Fin m).castSucc = j₀ := Fin.ext rfl
    have h2 : (⟨j₀.val, by omega⟩ : Fin m).succ = ⟨j₀.val + 1 + 0, by omega⟩ :=
      Fin.ext (by simp)
    rwa [h1, h2] at hstep
  have hadj_q2 : T.Adj q (leg2 ⟨0, by omega⟩) := by
    have hstep := (huV_adj ⟨k₀.val - 1, by omega⟩).symm
    have h1 : (⟨k₀.val - 1, by omega⟩ : Fin kLen).succ = k₀ := Fin.ext (by dsimp; omega)
    have h2 : (⟨k₀.val - 1, by omega⟩ : Fin kLen).castSucc = ⟨k₀.val - 1 - 0, by omega⟩ :=
      Fin.ext (by simp)
    rw [h1, h2] at hstep
    simpa [q, hj₀_eq, leg2] using hstep
  have hadj_0s : ∀ i : Fin m0, T.Adj (leg0 i.castSucc) (leg0 i.succ) := fun i ↦ by
    have hstep := (hpV_adj ⟨j₀.val - 1 - (i.val + 1), by omega⟩).symm
    have h1 : (⟨j₀.val - 1 - (i.val + 1), by omega⟩ : Fin m).succ =
        ⟨j₀.val - 1 - i.val, by omega⟩ := Fin.ext (by dsimp; omega)
    rwa [h1] at hstep
  have hadj_1s : ∀ i : Fin m1, T.Adj (leg1 i.castSucc) (leg1 i.succ) := fun i ↦ by
    have hstep := hpV_adj ⟨j₀.val + 1 + i.val, by omega⟩
    have h1 : (⟨j₀.val + 1 + i.val, by omega⟩ : Fin m).succ =
        ⟨j₀.val + 1 + (i.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
    rwa [h1] at hstep
  have hadj_2s : ∀ i : Fin m2, T.Adj (leg2 i.castSucc) (leg2 i.succ) := fun i ↦ by
    have hstep := (huV_adj ⟨k₀.val - 1 - (i.val + 1), by omega⟩).symm
    have h1 : (⟨k₀.val - 1 - (i.val + 1), by omega⟩ : Fin kLen).succ =
        ⟨k₀.val - 1 - i.val, by omega⟩ := Fin.ext (by dsimp; omega)
    rwa [h1] at hstep
  have hpair_no_chord : ∀ {aL bL : ℕ} (L₁ : Fin (aL + 1) → V) (L₂ : Fin (bL + 1) → V),
      Function.Injective L₁ → Function.Injective L₂ →
      (∀ i, L₁ i ≠ q) → (∀ i, L₂ i ≠ q) → (∀ i j, L₁ i ≠ L₂ j) →
      T.Adj q (L₁ ⟨0, by omega⟩) → T.Adj q (L₂ ⟨0, by omega⟩) →
      (∀ i : Fin aL, T.Adj (L₁ i.castSucc) (L₁ i.succ)) →
      (∀ i : Fin bL, T.Adj (L₂ i.castSucc) (L₂ i.succ)) →
      (∀ i : Fin aL, ¬T.Adj q (L₁ i.succ)) ∧
      (∀ i j : Fin (aL + 1), i.val + 1 < j.val → ¬T.Adj (L₁ i) (L₁ j)) ∧
      (∀ i : Fin (aL + 1), ∀ j : Fin (bL + 1), ¬T.Adj (L₁ i) (L₂ j)) := by
    intro aL bL L₁ L₂ hI1 hI2 hq1 hq2 h12 hAq1 hAq2 hA1 hA2
    let P : Fin (aL + bL + 3) → V := fun i ↦
      if h1 : i.val ≤ aL then L₁ ⟨aL - i.val, by omega⟩
      else if h2 : i.val = aL + 1 then q
      else L₂ ⟨i.val - (aL + 2), by omega⟩
    have hP_inj : Function.Injective P := by
      intro x y hxy
      dsimp [P] at hxy
      split_ifs at hxy with hx1 hy1 hy2 hx2 hy1' hy2'
      · have := congrArg Fin.val (hI1 hxy); ext; dsimp at this; omega
      · exact absurd hxy (hq1 _)
      · exact absurd hxy (h12 _ _)
      · exact absurd hxy.symm (hq1 _)
      · exact Fin.ext (by omega)
      · exact absurd hxy.symm (hq2 _)
      · exact absurd hxy.symm (h12 _ _)
      · exact absurd hxy (hq2 _)
      · have := congrArg Fin.val (hI2 hxy); ext; dsimp at this; omega
    have hP_adj : ∀ i : Fin (aL + bL + 2), T.Adj (P i.castSucc) (P i.succ) := fun i ↦ by
      dsimp only [P, Fin.val_castSucc, Fin.val_succ]
      by_cases h1 : i.val + 1 ≤ aL
      · simp only [show i.val ≤ aL by omega, h1, ↓reduceDIte]
        have hstep := (hA1 ⟨aL - (i.val + 1), by omega⟩).symm
        have hidx : (⟨aL - (i.val + 1), by omega⟩ : Fin aL).succ = ⟨aL - i.val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [hidx] at hstep
      · by_cases h2 : i.val = aL
        · simp only [h2, le_refl, show ¬(aL + 1 ≤ aL) by omega, ↓reduceDIte]
          have hidx : (⟨aL - aL, by omega⟩ : Fin (aL + 1)) = ⟨0, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx]; exact hAq1.symm
        · by_cases h3 : i.val = aL + 1
          · simp only [h3, show ¬(aL + 1 ≤ aL) by omega, show ¬(aL + 1 + 1 ≤ aL) by omega,
              show aL + 1 + 1 ≠ aL + 1 by omega, ↓reduceDIte]
            have hidx : (⟨aL + 1 + 1 - (aL + 2), by omega⟩ : Fin (bL + 1)) = ⟨0, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx]; exact hAq2
          · simp only [show ¬(i.val ≤ aL) by omega, show i.val ≠ aL + 1 by omega,
              show ¬(i.val + 1 ≤ aL) by omega, show i.val + 1 ≠ aL + 1 by omega, ↓reduceDIte]
            have hstep := hA2 ⟨i.val - (aL + 2), by omega⟩
            have hidx : (⟨i.val - (aL + 2), by omega⟩ : Fin bL).succ =
                ⟨i.val + 1 - (aL + 2), by omega⟩ := Fin.ext (by dsimp; omega)
            rwa [hidx] at hstep
    refine ⟨fun i hA ↦ ?_, fun i j hlt hA ↦ ?_, fun i j hA ↦ ?_⟩
    · have hP1 : P ⟨aL + 1, by omega⟩ = q := by simp [P]
      have hP2 : P ⟨aL - (i.val + 1), by omega⟩ = L₁ i.succ := by
        simp only [P, show aL - (i.val + 1) ≤ aL by omega, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      rw [← hP1, ← hP2] at hA
      have := tree_finPath_no_chords hTree P hP_inj hP_adj hA
      dsimp at this; omega
    · have hP1 : P ⟨aL - i.val, by omega⟩ = L₁ i := by
        simp only [P, show aL - i.val ≤ aL by omega, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      have hP2 : P ⟨aL - j.val, by omega⟩ = L₁ j := by
        simp only [P, show aL - j.val ≤ aL by omega, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      rw [← hP1, ← hP2] at hA
      have := tree_finPath_no_chords hTree P hP_inj hP_adj hA
      dsimp at this; omega
    · have hP1 : P ⟨aL - i.val, by omega⟩ = L₁ i := by
        simp only [P, show aL - i.val ≤ aL by omega, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      have hP2 : P ⟨aL + 2 + j.val, by omega⟩ = L₂ j := by
        simp only [P, show ¬(aL + 2 + j.val ≤ aL) by omega,
          show aL + 2 + j.val ≠ aL + 1 by omega, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      rw [← hP1, ← hP2] at hA
      have := tree_finPath_no_chords hTree P hP_inj hP_adj hA
      dsimp at this; omega
  obtain ⟨hno_q0, hno_00, hno_01⟩ := hpair_no_chord leg0 leg1 hleg0_inj hleg1_inj
    hleg0_q hleg1_q hdisj01 hadj_q0 hadj_q1 hadj_0s hadj_1s
  obtain ⟨hno_q1, hno_11, hno_12⟩ := hpair_no_chord leg1 leg2 hleg1_inj hleg2_inj
    hleg1_q hleg2_q hdisj12 hadj_q1 hadj_q2 hadj_1s hadj_2s
  obtain ⟨hno_q2, hno_22, hno_20⟩ := hpair_no_chord leg2 leg0 hleg2_inj hleg0_inj
    hleg2_q hleg0_q (fun i j ↦ (hdisj02 j i).symm) hadj_q2 hadj_q0 hadj_2s hadj_0s
  have hno_02 : ∀ i j, ¬T.Adj (leg0 i) (leg2 j) := fun i j h ↦ hno_20 j i h.symm
  have h0_of_not : ∀ x y : V, ¬T.Adj x y → B x.val y.val = 0 := fun x y h ↦ by
    by_contra hne; exact h ((hT_adj x y).mpr hne)
  have hno_v0_0 : ∀ i : Fin m0, B v₀ (leg0 i.castSucc).val = 0 := fun i ↦
    hj₁_max ⟨j₀.val - 1 - i.val, by omega⟩ (by dsimp [m0]; omega) (by dsimp; omega)
  have hno_v0_1 : ∀ i : Fin m1, B v₀ (leg1 i.castSucc).val = 0 := fun i ↦
    hj₂_min ⟨j₀.val + 1 + i.val, by omega⟩ (by dsimp; omega) (by dsimp [m1]; omega)
  have hno_v0_2 : ∀ i : Fin m2, B v₀ (leg2 i.castSucc).val = 0 := fun i ↦
    hk₁_max ⟨k₀.val - 1 - i.val, by omega⟩ (by dsimp [m2]; omega) (by dsimp; omega)
  have hN_end0 : B v₀ (leg0 ⟨m0, by omega⟩).val ≠ 0 := by
    have : leg0 ⟨m0, by omega⟩ = pV j₁ := by
      dsimp [leg0]; congr 1; exact Fin.ext (by dsimp [m0]; omega)
    rw [this]; exact hj₁_N
  have hN_end1 : B v₀ (leg1 ⟨m1, by omega⟩).val ≠ 0 := by
    have : leg1 ⟨m1, by omega⟩ = pV j₂ := by
      dsimp [leg1]; congr 1; exact Fin.ext (by dsimp [m1]; omega)
    rw [this]; exact hj₂_N
  have hN_end2 : B v₀ (leg2 ⟨m2, by omega⟩).val ≠ 0 := by
    have : leg2 ⟨m2, by omega⟩ = uV k₁ := by
      dsimp [leg2]; congr 1; exact Fin.ext (by dsimp [m2]; omega)
    rw [this]; exact hk₁_N
  by_cases hvq : B v₀ q.val = 0
  · have h01 := two_leg_opp_sign hSkew h1b hvq leg0 leg1 hleg0_inj hleg1_inj
      hleg0_q hleg1_q hdisj01 ((hT_adj _ _).mp hadj_q0) ((hT_adj _ _).mp hadj_q1)
      (fun i ↦ (hT_adj _ _).mp (hadj_0s i)) (fun i ↦ (hT_adj _ _).mp (hadj_1s i))
      (fun i ↦ h0_of_not _ _ (hno_q0 i)) (fun i ↦ h0_of_not _ _ (hno_q1 i))
      (fun i j h ↦ h0_of_not _ _ (hno_00 i j h)) (fun i j h ↦ h0_of_not _ _ (hno_11 i j h))
      (fun i j ↦ h0_of_not _ _ (hno_01 i j)) hno_v0_0 hno_v0_1 hN_end0 hN_end1
    have h12 := two_leg_opp_sign hSkew h1b hvq leg1 leg2 hleg1_inj hleg2_inj
      hleg1_q hleg2_q hdisj12 ((hT_adj _ _).mp hadj_q1) ((hT_adj _ _).mp hadj_q2)
      (fun i ↦ (hT_adj _ _).mp (hadj_1s i)) (fun i ↦ (hT_adj _ _).mp (hadj_2s i))
      (fun i ↦ h0_of_not _ _ (hno_q1 i)) (fun i ↦ h0_of_not _ _ (hno_q2 i))
      (fun i j h ↦ h0_of_not _ _ (hno_11 i j h)) (fun i j h ↦ h0_of_not _ _ (hno_22 i j h))
      (fun i j ↦ h0_of_not _ _ (hno_12 i j)) hno_v0_1 hno_v0_2 hN_end1 hN_end2
    have h20 := two_leg_opp_sign hSkew h1b hvq leg2 leg0 hleg2_inj hleg0_inj
      hleg2_q hleg0_q (fun i j ↦ (hdisj02 j i).symm)
      ((hT_adj _ _).mp hadj_q2) ((hT_adj _ _).mp hadj_q0)
      (fun i ↦ (hT_adj _ _).mp (hadj_2s i)) (fun i ↦ (hT_adj _ _).mp (hadj_0s i))
      (fun i ↦ h0_of_not _ _ (hno_q2 i)) (fun i ↦ h0_of_not _ _ (hno_q0 i))
      (fun i j h ↦ h0_of_not _ _ (hno_22 i j h)) (fun i j h ↦ h0_of_not _ _ (hno_00 i j h))
      (fun i j ↦ h0_of_not _ _ (hno_20 i j)) hno_v0_2 hno_v0_0 hN_end2 hN_end0
    have hne0 : B q.val (leg0 ⟨0, by omega⟩).val ≠ 0 := (hT_adj _ _).mp hadj_q0
    omega
  · have hσ : B v₀ q.val = 1 ∨ B v₀ q.val = -1 := by
      have h1 := abs_le.mp (by simpa [matMutWord_nil] using h1b [] v₀ q.val)
      omega
    obtain ⟨hB_q0, hB_0v, hB_0s⟩ := one_leg_cyclic hSkew h1b hvq leg0 hleg0_inj hleg0_q
      ((hT_adj _ _).mp hadj_q0) (fun i ↦ (hT_adj _ _).mp (hadj_0s i))
      (fun i ↦ h0_of_not _ _ (hno_q0 i)) (fun i j h ↦ h0_of_not _ _ (hno_00 i j h))
      hno_v0_0 hN_end0
    obtain ⟨hB_q1, hB_1v, hB_1s⟩ := one_leg_cyclic hSkew h1b hvq leg1 hleg1_inj hleg1_q
      ((hT_adj _ _).mp hadj_q1) (fun i ↦ (hT_adj _ _).mp (hadj_1s i))
      (fun i ↦ h0_of_not _ _ (hno_q1 i)) (fun i j h ↦ h0_of_not _ _ (hno_11 i j h))
      hno_v0_1 hN_end1
    obtain ⟨hB_q2, hB_2v, hB_2s⟩ := one_leg_cyclic hSkew h1b hvq leg2 hleg2_inj hleg2_q
      ((hT_adj _ _).mp hadj_q2) (fun i ↦ (hT_adj _ _).mp (hadj_2s i))
      (fun i ↦ h0_of_not _ _ (hno_q2 i)) (fun i j h ↦ h0_of_not _ _ (hno_22 i j h))
      hno_v0_2 hN_end2
    exact not_isMutationOneBounded_three_cycle_fan hSkew h1b q.2.symm hσ rfl
      (fun i ↦ (leg0 i).val) (fun i ↦ (leg1 i).val) (fun i ↦ (leg2 i).val)
      (Subtype.val_injective.comp hleg0_inj) (Subtype.val_injective.comp hleg1_inj)
      (Subtype.val_injective.comp hleg2_inj)
      (fun i ↦ ⟨(leg0 i).2, fun h ↦ hleg0_q i (Subtype.ext h)⟩)
      (fun i ↦ ⟨(leg1 i).2, fun h ↦ hleg1_q i (Subtype.ext h)⟩)
      (fun i ↦ ⟨(leg2 i).2, fun h ↦ hleg2_q i (Subtype.ext h)⟩)
      (fun i j h ↦ hdisj01 i j (Subtype.ext h))
      (fun i j h ↦ hdisj02 i j (Subtype.ext h))
      (fun i j h ↦ hdisj12 i j (Subtype.ext h))
      hB_q0 hB_0v hB_0s hB_q1 hB_1v hB_1s hB_q2 hB_2v hB_2s
      hno_v0_0 hno_v0_1 hno_v0_2
      (fun i ↦ h0_of_not q (leg0 i.succ) (hno_q0 i))
      (fun i ↦ h0_of_not q (leg1 i.succ) (hno_q1 i))
      (fun i ↦ h0_of_not q (leg2 i.succ) (hno_q2 i))
      (fun i j h ↦ h0_of_not _ _ (hno_00 i j h))
      (fun i j h ↦ h0_of_not _ _ (hno_11 i j h))
      (fun i j h ↦ h0_of_not _ _ (hno_22 i j h))
      (fun i j ↦ h0_of_not _ _ (hno_01 i j))
      (fun i j ↦ h0_of_not _ _ (hno_02 i j))
      (fun i j ↦ h0_of_not _ _ (hno_12 i j))

end PaperLib.ClusterAlgebra
