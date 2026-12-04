module

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring

import PaperLib.Combinatorics.StructuralDecomposition.KuratowskiSeparators
import PaperLib.Combinatorics.StructuralDecomposition.PlanarLensGluing

/-!
# Near-Triangulation `(2, 1)`-Splitting and Planar `(2, 1)`-Decomposition

Formalizes the near-triangulation `(2, 1)`-splitting lemma and Gonçalves's `(2, 1)`-decomposition
of every finite planar simple graph into an edge-disjoint `2`-degenerate spanning subgraph and an
acyclic spanning subgraph (forest), and hence into two `2`-degenerate spanning subgraphs, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All public declarations live in `namespace PaperLib.SimpleGraph`.

## Main results

- `PaperLib.SimpleGraph.exists_twoDegenerate_and_laterOne_of_nearTriangulation`: canonical
  `(2, 1)`-splitting of a finite `2`-vertex-connected plane near-triangulation.
- `PaperLib.SimpleGraph.IsWagnerPlanar.exists_sup_isDegenerate_two_and_isAcyclic`,
  `PaperLib.SimpleGraph.IsTopologicallyPlanar.exists_sup_isDegenerate_two_and_isAcyclic`,
  `PaperLib.SimpleGraph.IsWagnerPlanar.exists_sup_isDegenerate_two`,
  `PaperLib.SimpleGraph.IsTopologicallyPlanar.exists_sup_isDegenerate_two`: decomposition of
  finite planar graphs into a `2`-degenerate spanning subgraph and a forest (and hence into two
  `2`-degenerate spanning subgraphs).

## References

* D. Gonçalves (2005), *Edge partition of planar graphs into two outerplanar graphs*,
  Proc. 37th Annual ACM Symposium on Theory of Computing (STOC 2005), pp. 504–512,
  doi:10.1145/1060590.1060666.
* J. A. Bondy and U. S. R. Murty (2007), *Graph Theory*, Graduate Texts in Mathematics **244**,
  Springer, doi:10.1007/978-1-84628-970-5.
* R. Diestel (2017), *Graph Theory*, 5th ed., Graduate Texts in Mathematics **173**, Springer,
  doi:10.1007/978-3-662-53622-3.

## Tags

simple graph, planar graph, near-triangulation, degeneracy, forest, decomposition
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

private lemma isDegeneracyOrdering_one_rev_of_laterOne {V : Type*} {H : SimpleGraph V} {n : ℕ}
    {ord : Fin n ≃ V}
    (hlater : ∀ i : Fin n, ({j : Fin n | i < j ∧ H.Adj (ord i) (ord j)} : Set (Fin n)).ncard ≤ 1) :
    H.IsDegeneracyOrdering 1 (Fin.revPerm.trans ord) := by
  intro i
  have himg : ({j : Fin n | j < i ∧ H.Adj ((Fin.revPerm.trans ord) j)
      ((Fin.revPerm.trans ord) i)} : Set (Fin n)) =
      Fin.rev '' {k : Fin n | Fin.rev i < k ∧ H.Adj (ord (Fin.rev i)) (ord k)} := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_image, Equiv.trans_apply, Fin.revPerm_apply]
    exact ⟨fun ⟨hji, hadj⟩ ↦ ⟨Fin.rev j, ⟨Fin.rev_lt_rev.mpr hji, hadj.symm⟩, Fin.rev_rev j⟩,
      fun ⟨k, ⟨hik, hadj⟩, h⟩ ↦ by subst h; exact ⟨Fin.rev_lt_rev.mp (by simpa using hik),
        by simpa using hadj.symm⟩⟩
  rw [himg, Set.ncard_image_of_injective _ Fin.rev_injective]
  exact hlater (Fin.rev i)

private def extendLastEquiv {V : Type*} [DecidableEq V] (v₂ : V) {m n : ℕ} (hm : m + 1 = n)
    (ord' : Fin m ≃ ({v₂}ᶜ : Set V)) : Fin n ≃ V where
  toFun i := if h : i.1 < m then (ord' ⟨i.1, h⟩).1 else v₂
  invFun x := if hx : x = v₂ then ⟨m, by omega⟩ else ⟨(ord'.symm ⟨x, hx⟩).1, by omega⟩
  left_inv i := by
    by_cases h : i.1 < m
    · have hne : (ord' ⟨i.1, h⟩).1 ≠ v₂ := (ord' ⟨i.1, h⟩).2
      dsimp only; rw [dite_eq_left h, dite_eq_right hne]
      have hsymm : ord'.symm ⟨(ord' ⟨i.1, h⟩).1, hne⟩ = ⟨i.1, h⟩ := ord'.symm_apply_apply _
      exact Fin.ext (by simp [hsymm])
    · have him : i.1 = m := by omega
      dsimp only; rw [dite_eq_right h, dite_eq_left rfl]; exact Fin.ext him.symm
  right_inv x := by
    by_cases hx : x = v₂
    · subst hx; dsimp only; rw [dite_eq_left rfl, dite_eq_right (Nat.lt_irrefl m)]
    · dsimp only; rw [dite_eq_right hx, dite_eq_left (ord'.symm ⟨x, hx⟩).isLt]
      exact congrArg Subtype.val (ord'.apply_symm_apply ⟨x, hx⟩)

private lemma extendLastEquiv_lt {V : Type*} [DecidableEq V] (v₂ : V) {m n : ℕ} (hm : m + 1 = n)
    (ord' : Fin m ≃ ({v₂}ᶜ : Set V)) {i : Fin n} (hi : i.1 < m) :
    extendLastEquiv v₂ hm ord' i = (ord' ⟨i.1, hi⟩).1 :=
  dite_eq_left hi

private lemma extendLastEquiv_last {V : Type*} [DecidableEq V] (v₂ : V) {m n : ℕ} (hm : m + 1 = n)
    (ord' : Fin m ≃ ({v₂}ᶜ : Set V)) {i : Fin n} (hi : i.1 = m) :
    extendLastEquiv v₂ hm ord' i = v₂ :=
  dite_eq_right (by omega)

private def concatSndTailEquiv {V : Type*} {Va Vb : Set V} [DecidablePred (· ∈ Va)]
    {na nb n : ℕ} (hb2 : 2 ≤ nb) (hsum : na + (nb - 2) = n)
    (orda : Fin na ≃ Va) (ordb : Fin nb ≃ Vb) (hcov : Va ∪ Vb = Set.univ)
    (hinter : ∀ x : V, x ∈ Va ∩ Vb ↔
      x = (ordb ⟨0, by omega⟩).1 ∨ x = (ordb ⟨1, by omega⟩).1) :
    Fin n ≃ V where
  toFun i :=
    if h : i.1 < na then (orda ⟨i.1, h⟩).1 else (ordb ⟨2 + (i.1 - na), by omega⟩).1
  invFun x :=
    if hx : x ∈ Va then ⟨(orda.symm ⟨x, hx⟩).1, by omega⟩
    else
      have hxb : x ∈ Vb := (Set.mem_union _ _ _ |>.mp (hcov ▸ Set.mem_univ x)).resolve_left hx
      have hge2 : 2 ≤ (ordb.symm ⟨x, hxb⟩).1 := by
        by_contra hlt
        have hlt2 : (ordb.symm ⟨x, hxb⟩).1 = 0 ∨ (ordb.symm ⟨x, hxb⟩).1 = 1 := by omega
        exact hx ((hinter x).mpr (hlt2.imp
          (fun h0 ↦ by have heq : ordb.symm ⟨x, hxb⟩ = ⟨0, by omega⟩ := Fin.ext h0
                       have := congrArg (fun t : Vb ↦ t.1) (ordb.apply_symm_apply ⟨x, hxb⟩)
                       rw [heq] at this; exact this.symm)
          (fun h1 ↦ by have heq : ordb.symm ⟨x, hxb⟩ = ⟨1, by omega⟩ := Fin.ext h1
                       have := congrArg (fun t : Vb ↦ t.1) (ordb.apply_symm_apply ⟨x, hxb⟩)
                       rw [heq] at this; exact this.symm))).1
      ⟨na + ((ordb.symm ⟨x, hxb⟩).1 - 2), by omega⟩
  left_inv i := by
    by_cases h : i.1 < na
    · dsimp only; rw [dite_eq_left h, dite_eq_left (orda ⟨i.1, h⟩).2]
      have hsymm : orda.symm ⟨(orda ⟨i.1, h⟩).1, (orda ⟨i.1, h⟩).2⟩ = ⟨i.1, h⟩ :=
        orda.symm_apply_apply _
      exact Fin.ext (by simp [hsymm])
    · have hnot : (ordb ⟨2 + (i.1 - na), by omega⟩).1 ∉ Va := fun hmem ↦ by
        rcases (hinter _).mp ⟨hmem, (ordb ⟨2 + (i.1 - na), by omega⟩).2⟩ with h0 | h1
        · have := congrArg Fin.val (ordb.injective (Subtype.ext h0)); dsimp at this; omega
        · have := congrArg Fin.val (ordb.injective (Subtype.ext h1)); dsimp at this; omega
      dsimp only; rw [dite_eq_right h, dite_eq_right hnot]
      have hsymm : ordb.symm ⟨(ordb ⟨2 + (i.1 - na), by omega⟩).1,
          (ordb ⟨2 + (i.1 - na), by omega⟩).2⟩ = ⟨2 + (i.1 - na), by omega⟩ := by
        rw [Subtype.coe_eta, ordb.symm_apply_apply]
      apply Fin.ext; dsimp only; rw [hsymm]; dsimp only; omega
  right_inv x := by
    by_cases hx : x ∈ Va
    · dsimp only; rw [dite_eq_left hx, dite_eq_left (orda.symm ⟨x, hx⟩).isLt]
      exact congrArg Subtype.val (orda.apply_symm_apply ⟨x, hx⟩)
    · dsimp only; rw [dite_eq_right hx]
      have hxb : x ∈ Vb := (Set.mem_union _ _ _ |>.mp (hcov ▸ Set.mem_univ x)).resolve_left hx
      have hge2 : 2 ≤ (ordb.symm ⟨x, hxb⟩).1 := by
        by_contra hlt
        have hlt2 : (ordb.symm ⟨x, hxb⟩).1 = 0 ∨ (ordb.symm ⟨x, hxb⟩).1 = 1 := by omega
        exact hx ((hinter x).mpr (hlt2.imp
          (fun h0 ↦ by have heq : ordb.symm ⟨x, hxb⟩ = ⟨0, by omega⟩ := Fin.ext h0
                       have := congrArg (fun t : Vb ↦ t.1) (ordb.apply_symm_apply ⟨x, hxb⟩)
                       rw [heq] at this; exact this.symm)
          (fun h1 ↦ by have heq : ordb.symm ⟨x, hxb⟩ = ⟨1, by omega⟩ := Fin.ext h1
                       have := congrArg (fun t : Vb ↦ t.1) (ordb.apply_symm_apply ⟨x, hxb⟩)
                       rw [heq] at this; exact this.symm))).1
      have hnlt : ¬ na + ((ordb.symm ⟨x, hxb⟩).1 - 2) < na := by omega
      rw [dite_eq_right hnlt]
      have heq : (⟨2 + (na + ((ordb.symm ⟨x, hxb⟩).1 - 2) - na), by omega⟩ : Fin nb) =
          ordb.symm ⟨x, hxb⟩ := Fin.ext (by dsimp; omega)
      rw [heq]; exact congrArg Subtype.val (ordb.apply_symm_apply ⟨x, hxb⟩)

private lemma concatSndTailEquiv_lt {V : Type*} {Va Vb : Set V} [DecidablePred (· ∈ Va)]
    {na nb n : ℕ} (hb2 : 2 ≤ nb) (hsum : na + (nb - 2) = n)
    (orda : Fin na ≃ Va) (ordb : Fin nb ≃ Vb) (hcov : Va ∪ Vb = Set.univ)
    (hinter : ∀ x : V, x ∈ Va ∩ Vb ↔
      x = (ordb ⟨0, by omega⟩).1 ∨ x = (ordb ⟨1, by omega⟩).1)
    {i : Fin n} (hi : i.1 < na) :
    concatSndTailEquiv hb2 hsum orda ordb hcov hinter i = (orda ⟨i.1, hi⟩).1 :=
  dite_eq_left hi

private lemma concatSndTailEquiv_ge {V : Type*} {Va Vb : Set V} [DecidablePred (· ∈ Va)]
    {na nb n : ℕ} (hb2 : 2 ≤ nb) (hsum : na + (nb - 2) = n)
    (orda : Fin na ≃ Va) (ordb : Fin nb ≃ Vb) (hcov : Va ∪ Vb = Set.univ)
    (hinter : ∀ x : V, x ∈ Va ∩ Vb ↔
      x = (ordb ⟨0, by omega⟩).1 ∨ x = (ordb ⟨1, by omega⟩).1)
    {i : Fin n} (hi : na ≤ i.1) :
    concatSndTailEquiv hb2 hsum orda ordb hcov hinter i = (ordb ⟨2 + (i.1 - na), by omega⟩).1 :=
  dite_eq_right (not_lt.mpr hi)

private lemma exists_twoDegenerate_and_laterOne_of_nearTriangulation_aux.{u} :
    ∀ (n : ℕ) (V : Type u) [Finite V] (G : SimpleGraph V),
      Nat.card V = n → G.IsVertexConnected 2 →
      ∀ (M : PlanarMap G) (d_out : G.Dart),
      (∀ d : G.Dart, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d) →
      ∃ (ord : Fin n ≃ V) (H₁ H₂ : SimpleGraph V),
        Disjoint H₁ H₂ ∧ H₁ ⊔ H₂ = G ∧
        (∀ h0 : 0 < n, ord ⟨0, h0⟩ = d_out.fst) ∧
        (∀ h1 : 1 < n, ord ⟨1, h1⟩ = d_out.snd) ∧
        H₁.Adj d_out.fst d_out.snd ∧ H₁.IsDegeneracyOrdering 2 ord ∧
        (∀ i : Fin n, ({j : Fin n | i < j ∧ H₂.Adj (ord i) (ord j)} : Set (Fin n)).ncard ≤ 1) ∧
        (∀ i : Fin n, onOuter M d_out (ord i) →
          ∀ j : Fin n, i < j → ¬ H₂.Adj (ord i) (ord j)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard h2 M d_out htri
    classical
    let _ := Fintype.ofFinite V
    have hcard_ge3 : 3 ≤ n := by
      have h3 := ((isVertexConnected_two_iff_card G).mp h2).1
      rw [← Nat.card_eq_fintype_card, hcard] at h3; exact h3
    by_cases hn3 : n = 3
    · obtain ⟨m, hm3, _, _, hc_inj, _, _⟩ := M.exists_faceCycle_enum h2 d_out
      let v₁ := d_out.fst; let v₂ := d_out.snd; let v₃ := ((M.facePerm ^ 2) d_out).fst
      have hv₂_eq : ((M.facePerm ^ 1) d_out).fst = v₂ := by simpa [v₂] using M.facePerm_fst d_out
      have hv₁₂ : v₁ ≠ v₂ := d_out.adj.ne
      have hv₃₁ : v₃ ≠ v₁ := fun h ↦ by
        have hEq : (⟨2, by omega⟩ : Fin m) = ⟨0, by omega⟩ := hc_inj (by simpa [v₃] using h)
        have : (2 : ℕ) = 0 := congrArg Fin.val hEq; omega
      have hv₃₂ : v₃ ≠ v₂ := fun h ↦ by
        have hEq : (⟨2, by omega⟩ : Fin m) = ⟨1, by omega⟩ :=
          hc_inj (by dsimp only; rw [hv₂_eq]; exact h)
        have : (2 : ℕ) = 1 := congrArg Fin.val hEq; omega
      have hall : ∀ w : V, w = v₁ ∨ w = v₂ ∨ w = v₃ := fun w ↦ by
        by_contra hnone; push Not at hnone
        have hc4 : ({v₁, v₂, v₃, w} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton] <;>
            simp [hv₁₂, hv₃₁.symm, hv₃₂.symm, Ne.symm hnone.1, Ne.symm hnone.2.1, Ne.symm hnone.2.2]
        have hcard4 : 4 ≤ Fintype.card V :=
          hc4 ▸ (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_univ])
        rw [← Nat.card_eq_fintype_card, hcard] at hcard4; omega
      let f : Fin n → V := fun i ↦ if i.1 = 0 then v₁ else if i.1 = 1 then v₂ else v₃
      have hf_inj : Function.Injective f := fun a b hab ↦ Fin.ext (by
        rcases (by omega : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2) with ha | ha | ha <;>
          rcases (by omega : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2) with hb | hb | hb <;>
          simp only [f, ha, hb, ↓reduceIte] at hab
        · omega
        · exact (hv₁₂ hab).elim
        · exact (hv₃₁.symm hab).elim
        · exact (hv₁₂.symm hab).elim
        · omega
        · exact (hv₃₂.symm hab).elim
        · exact (hv₃₁ hab).elim
        · exact (hv₃₂ hab).elim
        · omega)
      have hf_surj : Function.Surjective f := fun w ↦ by
        rcases hall w with rfl | rfl | rfl
        · exact ⟨⟨0, by omega⟩, by simp [f]⟩
        · exact ⟨⟨1, by omega⟩, by simp [f]⟩
        · exact ⟨⟨2, by omega⟩, by simp [f]⟩
      let ord : Fin n ≃ V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
      refine ⟨ord, G, ⊥, disjoint_bot_right, sup_bot_eq G,
        fun _ ↦ by simp [ord, f, v₁], fun _ ↦ by simp [ord, f, v₂], d_out.adj, ?_, ?_, ?_⟩
      · rw [isDegeneracyOrdering_iff_card_earlierNeighborFinset_le]
        intro i; exact (G.card_earlierNeighborFinset_le ord i).trans (by omega)
      · intro i; simp
      · intro i _ j _; simp
    have hcard4 : 4 ≤ n := by omega
    by_cases hnochord : ∀ a b : G.Dart, M.SameFace d_out a → M.SameFace d_out b →
        ∀ e : G.Dart, e.fst = a.fst → e.snd = b.fst →
          M.SameFace d_out e ∨ M.SameFace d_out e.symm
    · let d_prev := M.facePerm⁻¹ d_out; let v₂ := d_prev.fst
      have hfp_prev : M.facePerm d_prev = d_out := Equiv.apply_symm_apply M.facePerm d_out
      have hsf_prev : M.SameFace d_out d_prev := M.sameFace_symm ⟨1, by simpa using hfp_prev⟩
      have hv₂_ne1 : v₂ ≠ d_out.fst := by
        have h := d_prev.adj.ne; rwa [← M.facePerm_fst d_prev, hfp_prev] at h
      have hv₂_ne2 : v₂ ≠ d_out.snd := fun heq ↦ by
        obtain ⟨m, hm3, hper, _, hc_inj, _, _⟩ := M.exists_faceCycle_enum h2 d_out
        have hd_eq : (M.facePerm ^ (m - 1)) d_out = d_prev := by
          apply M.facePerm.injective
          rw [hfp_prev, ← Equiv.Perm.mul_apply, ← pow_succ', show m - 1 + 1 = m by omega]
          exact hper
        have hEq : (⟨m - 1, by omega⟩ : Fin m) = ⟨1, by omega⟩ := hc_inj (by
          change ((M.facePerm ^ (m - 1)) d_out).fst = ((M.facePerm ^ 1) d_out).fst
          rw [hd_eq, pow_one, M.facePerm_fst]; exact heq)
        have : m - 1 = 1 := congrArg Fin.val hEq; omega
      let d_prev2 := M.facePerm⁻¹ d_prev; let v₃ := d_prev2.fst
      have hfp_prev2 : M.facePerm d_prev2 = d_prev := Equiv.apply_symm_apply M.facePerm d_prev
      let S : Set V := ({v₂}ᶜ : Set V)
      have h2' : (G.induce S).IsVertexConnected 2 :=
        deleteVertex_outer_isVertexConnected_two h2 (hcard.symm ▸ hcard4) M d_out htri hnochord
      let M' := M.deleteVertex h2 v₂
      let hdisj := M.facePerm_disjoint_of_fst_eq h2 (e := d_prev) rfl
      let d_out' := dartLiftCompl v₂ (M.facePerm d_prev) hdisj.1 hdisj.2
      obtain ⟨hd'_fst, hd'_snd, houter', htri'⟩ := deleteVertex_outer_char h2 M d_out htri
      have hcard_S : Nat.card S + 1 = n := by
        have hadd := Set.ncard_add_ncard_compl ({v₂} : Set V)
        rw [Set.ncard_singleton, ← Nat.card_coe_set_eq] at hadd
        change 1 + Nat.card S = Nat.card V at hadd; omega
      obtain ⟨ord', H₁', H₂', hdisj', hsup', hord0', hord1', hadj_d', hdeg1', hlater2', hout2'⟩ :=
        ih (Nat.card S) (by omega) S (G.induce S) rfl h2' M' d_out' htri'
      let ord : Fin n ≃ V := extendLastEquiv v₂ hcard_S ord'
      let mkGraph (H' : SimpleGraph S) (P : V → Prop) : SimpleGraph V :=
        { Adj := fun x y ↦
            (∃ (hx : x ∈ S) (hy : y ∈ S), H'.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
            (x = v₂ ∧ G.Adj v₂ y ∧ P y) ∨ (y = v₂ ∧ G.Adj v₂ x ∧ P x)
          symm := ⟨fun _ _ h ↦ by
            rcases h with ⟨hx, hy, h⟩ | ⟨rfl, h, hp⟩ | ⟨rfl, h, hp⟩
            · exact Or.inl ⟨hy, hx, h.symm⟩
            · exact Or.inr (Or.inr ⟨rfl, h, hp⟩)
            · exact Or.inr (Or.inl ⟨rfl, h, hp⟩)⟩
          loopless := ⟨fun _ h ↦ by
            rcases h with ⟨_, _, h⟩ | ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩
            · exact H'.loopless.irrefl _ h
            · exact G.loopless.irrefl _ h
            · exact G.loopless.irrefl _ h⟩ }
      let H₁ := mkGraph H₁' (onOuter M d_out)
      let H₂ := mkGraph H₂' (fun w ↦ ¬ onOuter M d_out w)
      have hH₁_disj_H₂ : Disjoint H₁ H₂ := by
        rw [disjoint_iff]; ext x y; simp only [inf_adj, bot_adj, iff_false, not_and]
        intro h1 h2_
        rcases h1 with ⟨hx, hy, h1⟩ | ⟨rfl, _, ho1⟩ | ⟨rfl, _, ho1⟩ <;>
          rcases h2_ with ⟨hx', hy', h2_⟩ | ⟨hxv, _, ho2⟩ | ⟨hyv, _, ho2⟩
        · have hinf : (H₁' ⊓ H₂').Adj ⟨x, hx⟩ ⟨y, hy⟩ := ⟨h1, h2_⟩
          rw [hdisj'.eq_bot] at hinf; exact hinf
        · exact (hx hxv).elim
        · exact (hy hyv).elim
        · exact (hx' rfl).elim
        · exact ho2 ho1
        · exact G.loopless.irrefl _ (hyv ▸ ‹G.Adj v₂ y›)
        · exact (hy' rfl).elim
        · exact G.loopless.irrefl _ (hxv ▸ ‹G.Adj v₂ x›)
        · exact ho2 ho1
      have hH_sup : H₁ ⊔ H₂ = G := by
        ext x y; simp only [sup_adj]; constructor
        · rintro ((⟨hx, hy, h⟩ | ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩) |
              (⟨hx, hy, h⟩ | ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩))
          · have hs : (H₁' ⊔ H₂').Adj ⟨x, hx⟩ ⟨y, hy⟩ := Or.inl h; rwa [hsup'] at hs
          · exact h
          · exact h.symm
          · have hs : (H₁' ⊔ H₂').Adj ⟨x, hx⟩ ⟨y, hy⟩ := Or.inr h; rwa [hsup'] at hs
          · exact h
          · exact h.symm
        · intro hxy
          by_cases hx : x = v₂
          · subst hx; by_cases ho : onOuter M d_out y
            · exact Or.inl (Or.inr (Or.inl ⟨rfl, hxy, ho⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, hxy, ho⟩))
          · by_cases hy : y = v₂
            · subst hy; by_cases ho : onOuter M d_out x
              · exact Or.inl (Or.inr (Or.inr ⟨rfl, hxy.symm, ho⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨rfl, hxy.symm, ho⟩))
            · have hxy' : (G.induce S).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
              rw [← hsup', sup_adj] at hxy'
              exact hxy'.elim (fun h1 ↦ Or.inl (Or.inl ⟨hx, hy, h1⟩))
                (fun h2_ ↦ Or.inr (Or.inl ⟨hx, hy, h2_⟩))
      have houter_v₂_sub : ∀ w : V, G.Adj v₂ w → onOuter M d_out w →
          w = d_out.fst ∨ w = v₃ := fun w hadj hout ↦ by
        obtain ⟨bw, hbw_sf, hbw_fst⟩ := (onOuter_iff M d_out w).mp hout
        let e : G.Dart := ⟨(v₂, w), hadj⟩
        rcases hnochord d_prev bw hsf_prev hbw_sf e rfl hbw_fst.symm with hs1 | hs2
        · left
          have heq := M.eq_of_sameFace_of_fst_eq h2 (hs1.symm.trans hsf_prev) rfl
          calc w = e.snd := rfl
            _ = d_prev.snd := congrArg (fun d : G.Dart ↦ d.snd) heq
            _ = d_out.fst := by rw [← M.facePerm_fst d_prev, hfp_prev]
        · right
          have hfp_sf : M.SameFace d_out (M.facePerm e.symm) := hs2.trans ⟨1, by simp⟩
          have hfp_eq := M.eq_of_sameFace_of_fst_eq h2 (hfp_sf.symm.trans hsf_prev)
            (by rw [M.facePerm_fst]; rfl)
          exact congrArg (fun d : G.Dart ↦ d.fst)
            (M.facePerm.injective (hfp_eq.trans hfp_prev2.symm))
      refine ⟨ord, H₁, H₂, hH₁_disj_H₂, hH_sup, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h0; rw [extendLastEquiv_lt v₂ hcard_S ord' (by dsimp only; omega), hord0' (by omega),
          hd'_fst]
      · intro h1; rw [extendLastEquiv_lt v₂ hcard_S ord' (by dsimp only; omega), hord1' (by omega),
          hd'_snd]
      · refine Or.inl ⟨hv₂_ne1.symm, hv₂_ne2.symm, ?_⟩
        have h1 : (⟨d_out.fst, hv₂_ne1.symm⟩ : S) = d_out'.fst := Subtype.ext hd'_fst.symm
        have h2_ : (⟨d_out.snd, hv₂_ne2.symm⟩ : S) = d_out'.snd := Subtype.ext hd'_snd.symm
        rw [h1, h2_]; exact hadj_d'
      · intro i
        by_cases hi : i.1 < Nat.card S
        · have himg : ({j : Fin n | j < i ∧ H₁.Adj (ord j) (ord i)} : Set (Fin n)) =
              (fun k : Fin (Nat.card S) ↦ (⟨k.1, by omega⟩ : Fin n)) ''
                {k : Fin (Nat.card S) | k < ⟨i.1, hi⟩ ∧ H₁'.Adj (ord' k) (ord' ⟨i.1, hi⟩)} := by
            ext j; simp only [Set.mem_ofPred_eq, Set.mem_image]; constructor
            · rintro ⟨hji, hadj⟩
              have hj : j.1 < Nat.card S := by have := Fin.lt_def.mp hji; omega
              refine ⟨⟨j.1, hj⟩, ⟨Fin.lt_def.mpr (Fin.lt_def.mp hji), ?_⟩, Fin.ext rfl⟩
              rw [extendLastEquiv_lt v₂ hcard_S ord' hj,
                extendLastEquiv_lt v₂ hcard_S ord' hi] at hadj
              rcases hadj with ⟨_, _, hadj⟩ | ⟨hxv, _⟩ | ⟨hyv, _⟩
              · exact hadj
              · exact ((ord' ⟨j.1, hj⟩).2 hxv).elim
              · exact ((ord' ⟨i.1, hi⟩).2 hyv).elim
            · rintro ⟨k, ⟨hki, hadj⟩, rfl⟩
              refine ⟨Fin.lt_def.mpr hki, ?_⟩
              rw [extendLastEquiv_lt v₂ hcard_S ord' hi, extendLastEquiv_lt v₂ hcard_S ord' k.isLt]
              exact Or.inl ⟨(ord' k).2, (ord' ⟨i.1, hi⟩).2, hadj⟩
          have hinj : Function.Injective (fun k : Fin (Nat.card S) ↦ (⟨k.1, by omega⟩ : Fin n)) :=
            fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
          rw [himg, Set.ncard_image_of_injective _ hinj]; exact hdeg1' ⟨i.1, hi⟩
        · have hord_i : ord i = v₂ := extendLastEquiv_last v₂ hcard_S ord' (by omega)
          have hsub : ord '' {j : Fin n | j < i ∧ H₁.Adj (ord j) (ord i)} ⊆
              ({d_out.fst, v₃} : Set V) := by
            rintro w ⟨j, ⟨_, hadj⟩, rfl⟩; rw [hord_i] at hadj
            rcases hadj with ⟨_, hy, _⟩ | ⟨hxv, hxy, _⟩ | ⟨_, hxy, hox⟩
            · exact (hy rfl).elim
            · exact (G.loopless.irrefl _ (hxv ▸ hxy)).elim
            · exact houter_v₂_sub (ord j) hxy hox
          rw [← Set.ncard_image_of_injective _ ord.injective]
          exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
            ((Set.ncard_insert_le _ _).trans (by simp))
      · intro i
        by_cases hi : i.1 < Nat.card S
        · have hord_i : ord i = (ord' ⟨i.1, hi⟩).1 := extendLastEquiv_lt v₂ hcard_S ord' hi
          by_cases hlast : H₂.Adj (ord i) v₂
          · have hadj_v₂ : G.Adj v₂ (ord' ⟨i.1, hi⟩).1 ∧
                ¬ onOuter M d_out (ord' ⟨i.1, hi⟩).1 := by
              rw [hord_i] at hlast
              rcases hlast with ⟨_, hy, _⟩ | ⟨hxv, _, _⟩ | ⟨_, hxy, hnox⟩
              · exact (hy rfl).elim
              · exact ((ord' ⟨i.1, hi⟩).2 hxv).elim
              · exact ⟨hxy, hnox⟩
            have hout' : onOuter M' d_out' (ord' ⟨i.1, hi⟩) := (houter' _).mpr (Or.inr hadj_v₂.1)
            have hsingleton : ({j : Fin n | i < j ∧ H₂.Adj (ord i) (ord j)} : Set (Fin n)) =
                {⟨Nat.card S, by omega⟩} := by
              ext j; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor
              · rintro ⟨hij, hadj⟩
                by_cases hj : j.1 < Nat.card S
                · rw [hord_i, extendLastEquiv_lt v₂ hcard_S ord' hj] at hadj
                  have hadj' : H₂'.Adj (ord' ⟨i.1, hi⟩) (ord' ⟨j.1, hj⟩) := by
                    rcases hadj with ⟨_, _, hadj⟩ | ⟨hxv, _⟩ | ⟨hyv, _⟩
                    · exact hadj
                    · exact ((ord' ⟨i.1, hi⟩).2 hxv).elim
                    · exact ((ord' ⟨j.1, hj⟩).2 hyv).elim
                  exact (hout2' ⟨i.1, hi⟩ hout' ⟨j.1, hj⟩ (Fin.lt_def.mp hij) hadj').elim
                · exact Fin.ext (by dsimp only; omega)
              · rintro rfl
                refine ⟨Fin.lt_def.mpr (by dsimp only; omega), ?_⟩
                rw [extendLastEquiv_last v₂ hcard_S ord' (i := ⟨Nat.card S, by omega⟩) rfl]
                exact hlast
            rw [hsingleton, Set.ncard_singleton]
          · have himg : ({j : Fin n | i < j ∧ H₂.Adj (ord i) (ord j)} : Set (Fin n)) =
                (fun k : Fin (Nat.card S) ↦ (⟨k.1, by omega⟩ : Fin n)) ''
                  {k : Fin (Nat.card S) | ⟨i.1, hi⟩ < k ∧ H₂'.Adj (ord' ⟨i.1, hi⟩) (ord' k)} := by
              ext j; simp only [Set.mem_ofPred_eq, Set.mem_image]; constructor
              · rintro ⟨hij, hadj⟩
                by_cases hj : j.1 < Nat.card S
                · refine ⟨⟨j.1, hj⟩, ⟨Fin.lt_def.mpr (Fin.lt_def.mp hij), ?_⟩, Fin.ext rfl⟩
                  rw [hord_i, extendLastEquiv_lt v₂ hcard_S ord' hj] at hadj
                  rcases hadj with ⟨_, _, hadj⟩ | ⟨hxv, _⟩ | ⟨hyv, _⟩
                  · exact hadj
                  · exact ((ord' ⟨i.1, hi⟩).2 hxv).elim
                  · exact ((ord' ⟨j.1, hj⟩).2 hyv).elim
                · have hjm : j.1 = Nat.card S := by omega
                  rw [extendLastEquiv_last v₂ hcard_S ord' hjm] at hadj
                  exact (hlast hadj).elim
              · rintro ⟨k, ⟨hik, hadj⟩, rfl⟩
                refine ⟨Fin.lt_def.mpr hik, ?_⟩
                rw [hord_i, extendLastEquiv_lt v₂ hcard_S ord' k.isLt]
                exact Or.inl ⟨(ord' ⟨i.1, hi⟩).2, (ord' k).2, hadj⟩
            have hinj : Function.Injective (fun k : Fin (Nat.card S) ↦ (⟨k.1, by omega⟩ : Fin n)) :=
              fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
            rw [himg, Set.ncard_image_of_injective _ hinj]; exact hlater2' ⟨i.1, hi⟩
        · have hempty : ({j : Fin n | i < j ∧ H₂.Adj (ord i) (ord j)} : Set (Fin n)) = ∅ := by
            ext j; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro hij; have := Fin.lt_def.mp hij; omega
          rw [hempty, Set.ncard_empty]; exact zero_le_one
      · intro i hout j hij hadj
        by_cases hj : j.1 < Nat.card S
        · have hi : i.1 < Nat.card S := by have := Fin.lt_def.mp hij; omega
          have hord_i : ord i = (ord' ⟨i.1, hi⟩).1 := extendLastEquiv_lt v₂ hcard_S ord' hi
          rw [hord_i] at hout
          rw [hord_i, extendLastEquiv_lt v₂ hcard_S ord' hj] at hadj
          rcases hadj with ⟨_, _, hadj⟩ | ⟨hxv, _⟩ | ⟨hyv, _⟩
          · exact hout2' ⟨i.1, hi⟩ ((houter' _).mpr (Or.inl hout)) ⟨j.1, hj⟩
              (Fin.lt_def.mp hij) hadj
          · exact (ord' ⟨i.1, hi⟩).2 hxv
          · exact (ord' ⟨j.1, hj⟩).2 hyv
        · have hi : i.1 < Nat.card S := by have := Fin.lt_def.mp hij; omega
          rw [extendLastEquiv_lt v₂ hcard_S ord' hi] at hout
          rw [extendLastEquiv_lt v₂ hcard_S ord' hi,
            extendLastEquiv_last v₂ hcard_S ord' (by omega)] at hadj
          rcases hadj with ⟨_, hy, _⟩ | ⟨hxv, _⟩ | ⟨_, _, hnox⟩
          · exact hy rfl
          · exact (ord' ⟨i.1, hi⟩).2 hxv
          · exact hnox hout
    · push Not at hnochord
      obtain ⟨b_u, b_w, hbu_sf, hbw_sf, e, he_fst, he_snd, hnot_e, hnot_es⟩ := hnochord
      have hbu_bw : M.SameFace b_u b_w := hbu_sf.symm.trans hbw_sf
      obtain ⟨cs⟩ := M.splitAlongChord h2 hbu_bw he_fst.symm he_snd.symm
        (fun h ↦ hnot_e (hbu_sf.trans h)) (fun h ↦ hnot_es (hbu_sf.trans h))
      let e₁ : (G.induce cs.V₁).Dart :=
        ⟨(⟨e.snd, cs.e_snd_mem₁⟩, ⟨e.fst, cs.e_fst_mem₁⟩), e.adj.symm⟩
      let e₂ : (G.induce cs.V₂).Dart :=
        ⟨(⟨e.fst, cs.e_fst_mem₂⟩, ⟨e.snd, cs.e_snd_mem₂⟩), e.adj⟩
      have hcard₁ : Nat.card cs.V₁ < n := by
        rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have hss : (Finset.univ.filter (· ∈ cs.V₁)) ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ cs.bw_snd_mem.2 (by
            have hm : b_w.snd ∈ Finset.univ.filter (· ∈ cs.V₁) := by rw [h]; exact Finset.mem_univ _
            simpa using hm)⟩
        simpa [Fintype.card_subtype] using Finset.card_lt_card hss
      have hcard₂ : Nat.card cs.V₂ < n := by
        rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have hss : (Finset.univ.filter (· ∈ cs.V₂)) ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ cs.bu_snd_mem.2 (by
            have hm : b_u.snd ∈ Finset.univ.filter (· ∈ cs.V₂) := by rw [h]; exact Finset.mem_univ _
            simpa using hm)⟩
        simpa [Fintype.card_subtype] using Finset.card_lt_card hss
      have hout₁ : ∀ v : cs.V₁, onOuter cs.M₁ e₁ v ↔ onOuter M d_out v.1 := fun v ↦
        (chordSplit_onOuter_iff₁ hbu_bw he_fst.symm he_snd.symm cs v).trans
          (onOuter_congr_sameFace hbu_sf.symm v.1)
      have hout₂ : ∀ v : cs.V₂, onOuter cs.M₂ e₂ v ↔ onOuter M d_out v.1 := fun v ↦
        (chordSplit_onOuter_iff₂ hbu_bw he_fst.symm he_snd.symm cs v).trans
          (onOuter_congr_sameFace hbu_sf.symm v.1)
      have htri₁ : ∀ d : (G.induce cs.V₁).Dart,
          ¬ cs.M₁.SameFace d e₁ → (cs.M₁.facePerm ^ 3) d = d := fun d hnot ↦ by
        obtain ⟨hnotM, hpow⟩ := cs.inner₁_pow_eq d hnot
        apply dartIncl_injective G cs.V₁; rw [hpow 3]
        exact htri (dartIncl G cs.V₁ d) (fun hs ↦ hnotM (hs.trans hbu_sf))
      have htri₂ : ∀ d : (G.induce cs.V₂).Dart,
          ¬ cs.M₂.SameFace d e₂ → (cs.M₂.facePerm ^ 3) d = d := fun d hnot ↦ by
        obtain ⟨hnotM, hpow⟩ := cs.inner₂_pow_eq d hnot
        apply dartIncl_injective G cs.V₂; rw [hpow 3]
        exact htri (dartIncl G cs.V₂ d) (fun hs ↦ hnotM (hs.trans hbu_sf))
      have hglue : ∀ {Va Vb : Set V}
          (Ma : PlanarMap (G.induce Va)) (Mb : PlanarMap (G.induce Vb))
          (ha_conn : (G.induce Va).IsVertexConnected 2)
          (hb_conn : (G.induce Vb).IsVertexConnected 2)
          (ha_card : Nat.card Va < n) (hb_card : Nat.card Vb < n)
          (hcov : Va ∪ Vb = Set.univ)
          (hadj_sub : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ Va ∧ y ∈ Va) ∨ (x ∈ Vb ∧ y ∈ Vb))
          (da_out ea : (G.induce Va).Dart) (eb : (G.induce Vb).Dart),
          dartIncl G Va da_out = d_out → Ma.SameFace da_out ea →
          (∀ v : Va, onOuter Ma ea v ↔ onOuter M d_out v.1) →
          (∀ v : Vb, onOuter Mb eb v ↔ onOuter M d_out v.1) →
          (∀ d : (G.induce Va).Dart, ¬ Ma.SameFace d ea → (Ma.facePerm ^ 3) d = d) →
          (∀ d : (G.induce Vb).Dart, ¬ Mb.SameFace d eb → (Mb.facePerm ^ 3) d = d) →
          (∀ x : V, x ∈ Va ∩ Vb ↔ x = eb.fst.1 ∨ x = eb.snd.1) →
          ∃ (ord : Fin n ≃ V) (H₁ H₂ : SimpleGraph V),
            Disjoint H₁ H₂ ∧ H₁ ⊔ H₂ = G ∧
            (∀ h0 : 0 < n, ord ⟨0, h0⟩ = d_out.fst) ∧
            (∀ h1 : 1 < n, ord ⟨1, h1⟩ = d_out.snd) ∧
            H₁.Adj d_out.fst d_out.snd ∧ H₁.IsDegeneracyOrdering 2 ord ∧
            (∀ i : Fin n, ({j : Fin n | i < j ∧ H₂.Adj (ord i) (ord j)} : Set (Fin n)).ncard ≤ 1) ∧
            (∀ i : Fin n, onOuter M d_out (ord i) →
              ∀ j : Fin n, i < j → ¬ H₂.Adj (ord i) (ord j)) := by
        intro Va Vb Ma Mb ha_conn hb_conn ha_card hb_card hcov hadj_sub
          da_out ea eb hda_eq hda_sf houta houtb htria htrib hinter
        have hda_fst : da_out.fst.1 = d_out.fst := congrArg (fun d : G.Dart ↦ d.fst) hda_eq
        have hda_snd : da_out.snd.1 = d_out.snd := congrArg (fun d : G.Dart ↦ d.snd) hda_eq
        have houta' : ∀ v : Va, onOuter Ma da_out v ↔ onOuter M d_out v.1 := fun v ↦
          (onOuter_congr_sameFace hda_sf v).trans (houta v)
        have hna3 : 3 ≤ Nat.card Va := by
          simpa [Nat.card_eq_fintype_card] using
            ((isVertexConnected_two_iff_card (G.induce Va)).mp ha_conn).1
        have hnb3 : 3 ≤ Nat.card Vb := by
          simpa [Nat.card_eq_fintype_card] using
            ((isVertexConnected_two_iff_card (G.induce Vb)).mp hb_conn).1
        obtain ⟨orda, H₁a, H₂a, hdisja, hsupa, hord0a, hord1a, hadj_da, hdeg1a, hlater2a, hout2a⟩ :=
          ih (Nat.card Va) ha_card Va (G.induce Va) rfl ha_conn Ma da_out
            (fun d hn ↦ htria d (fun hs ↦ hn (hs.trans hda_sf.symm)))
        obtain ⟨ordb, H₁b, H₂b, hdisjb, hsupb, hord0b, hord1b, hadj_db, hdeg1b, hlater2b, hout2b⟩ :=
          ih (Nat.card Vb) hb_card Vb (G.induce Vb) rfl hb_conn Mb eb htrib
        have hsum_card : Nat.card Va + (Nat.card Vb - 2) = n := by
          have hun := Set.ncard_union_add_ncard_inter Va Vb (Set.toFinite Va)
          have hinter_set : Va ∩ Vb = {eb.fst.1, eb.snd.1} := Set.ext hinter
          have hinter_card : (Va ∩ Vb).ncard = 2 := by
            rw [hinter_set, Set.ncard_pair (Subtype.val_injective.ne eb.adj.ne)]
          rw [hcov, Set.ncard_univ, hcard, hinter_card,
            ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at hun
          omega
        have hinter' : ∀ x : V, x ∈ Va ∩ Vb ↔
            x = (ordb ⟨0, by omega⟩).1 ∨ x = (ordb ⟨1, by omega⟩).1 := fun x ↦ by
          rw [hinter x, hord0b (by omega), hord1b (by omega)]
        let ord : Fin n ≃ V :=
          concatSndTailEquiv (by omega : 2 ≤ Nat.card Vb) hsum_card orda ordb hcov hinter'
        let H₁b' : SimpleGraph Vb := H₁b.deleteEdges {s(eb.fst, eb.snd)}
        have hH₁b'_disj_H₂b : Disjoint H₁b' H₂b := hdisjb.mono_left (deleteEdges_le _)
        let liftSpan (Ha : SimpleGraph Va) (Hb : SimpleGraph Vb) : SimpleGraph V :=
          { Adj := fun x y ↦
              (∃ (hx : x ∈ Va) (hy : y ∈ Va), Ha.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
              (∃ (hx : x ∈ Vb) (hy : y ∈ Vb), Hb.Adj ⟨x, hx⟩ ⟨y, hy⟩)
            symm := ⟨fun _ _ h ↦ h.elim (fun ⟨hx, hy, h⟩ ↦ Or.inl ⟨hy, hx, h.symm⟩)
              (fun ⟨hx, hy, h⟩ ↦ Or.inr ⟨hy, hx, h.symm⟩)⟩
            loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, _, h⟩ ↦ Ha.loopless.irrefl _ h)
              (fun ⟨_, _, h⟩ ↦ Hb.loopless.irrefl _ h)⟩ }
        let H₁ := liftSpan H₁a H₁b'; let H₂ := liftSpan H₂a H₂b
        have hnot_H₂b_eb : ¬ H₂b.Adj eb.fst eb.snd := fun h ↦ by
          have hinf : (H₁b ⊓ H₂b).Adj eb.fst eb.snd := ⟨hadj_db, h⟩
          rw [hdisjb.eq_bot] at hinf; exact hinf
        have hno_inter_adj : ∀ {Hb : SimpleGraph Vb}, ¬ Hb.Adj eb.fst eb.snd →
            ∀ {x y : V} (_ : x ∈ Va) (_ : y ∈ Va) (hx2 : x ∈ Vb) (hy2 : y ∈ Vb),
              ¬ Hb.Adj ⟨x, hx2⟩ ⟨y, hy2⟩ := fun {Hb} hneb x y hx1 hy1 hx2 hy2 hadj ↦ by
          rcases (hinter x).mp ⟨hx1, hx2⟩ with hxe | hxe <;>
            rcases (hinter y).mp ⟨hy1, hy2⟩ with hye | hye
          · exact Hb.loopless.irrefl _ (by
              have heq : (⟨x, hx2⟩ : Vb) = ⟨y, hy2⟩ := Subtype.ext (hxe.trans hye.symm)
              rwa [heq] at hadj)
          · rw [show (⟨x, hx2⟩ : Vb) = eb.fst from Subtype.ext hxe,
              show (⟨y, hy2⟩ : Vb) = eb.snd from Subtype.ext hye] at hadj; exact hneb hadj
          · rw [show (⟨x, hx2⟩ : Vb) = eb.snd from Subtype.ext hxe,
              show (⟨y, hy2⟩ : Vb) = eb.fst from Subtype.ext hye] at hadj; exact hneb hadj.symm
          · exact Hb.loopless.irrefl _ (by
              have heq : (⟨x, hx2⟩ : Vb) = ⟨y, hy2⟩ := Subtype.ext (hxe.trans hye.symm)
              rwa [heq] at hadj)
        have hnot_H₁b'_eb : ¬ H₁b'.Adj eb.fst eb.snd := fun h ↦
          (deleteEdges_adj.mp h).2 (Set.mem_singleton _)
        have h_no_H₂b_out_to_tail : ∀ (u : Vb), u = eb.fst ∨ u = eb.snd →
            ∀ (v : Vb), 2 ≤ (ordb.symm v).1 → ¬ H₂b.Adj u v := fun u hu v hv hadj ↦ by
          have hidx_lt : ∀ k : Fin (Nat.card Vb), k.1 = 0 ∨ k.1 = 1 → k < ordb.symm v :=
            fun k hk ↦ Fin.lt_def.mpr (by rcases hk with h0 | h1 <;> omega)
          rcases hu with rfl | rfl
          · have h0 : eb.fst = ordb ⟨0, by omega⟩ := (hord0b (by omega)).symm
            rw [h0, ← ordb.apply_symm_apply v] at hadj
            exact hout2b ⟨0, by omega⟩ (h0 ▸ onOuter_fst Mb eb) (ordb.symm v)
              (hidx_lt _ (Or.inl rfl)) hadj
          · have h1 : eb.snd = ordb ⟨1, by omega⟩ := (hord1b (by omega)).symm
            rw [h1, ← ordb.apply_symm_apply v] at hadj
            exact hout2b ⟨1, by omega⟩ (h1 ▸ onOuter_snd Mb eb) (ordb.symm v)
              (hidx_lt _ (Or.inr rfl)) hadj
        have hH₁_disj_H₂ : Disjoint H₁ H₂ := by
          rw [disjoint_iff]; ext x y; simp only [inf_adj, bot_adj, iff_false, not_and]
          rintro (⟨hx1, hy1, h1⟩ | ⟨hx1, hy1, h1⟩) (⟨hx2, hy2, h2_⟩ | ⟨hx2, hy2, h2_⟩)
          · have hinf : (H₁a ⊓ H₂a).Adj ⟨x, hx1⟩ ⟨y, hy1⟩ := ⟨h1, h2_⟩
            rw [hdisja.eq_bot] at hinf; exact hinf
          · exact hno_inter_adj hnot_H₂b_eb hx1 hy1 hx2 hy2 h2_
          · exact hno_inter_adj hnot_H₁b'_eb hx2 hy2 hx1 hy1 h1
          · have hinf : (H₁b' ⊓ H₂b).Adj ⟨x, hx1⟩ ⟨y, hy1⟩ := ⟨h1, h2_⟩
            rw [hH₁b'_disj_H₂b.eq_bot] at hinf; exact hinf
        have hH_sup : H₁ ⊔ H₂ = G := by
          ext x y; simp only [sup_adj]; constructor
          · rintro ((⟨hx, hy, h1⟩ | ⟨hx, hy, h1⟩) | (⟨hx, hy, h2_⟩ | ⟨hx, hy, h2_⟩))
            · have hs : (H₁a ⊔ H₂a).Adj ⟨x, hx⟩ ⟨y, hy⟩ := Or.inl h1; rwa [hsupa] at hs
            · have hs : (H₁b ⊔ H₂b).Adj ⟨x, hx⟩ ⟨y, hy⟩ := Or.inl (deleteEdges_le _ h1)
              rwa [hsupb] at hs
            · have hs : (H₁a ⊔ H₂a).Adj ⟨x, hx⟩ ⟨y, hy⟩ := Or.inr h2_; rwa [hsupa] at hs
            · have hs : (H₁b ⊔ H₂b).Adj ⟨x, hx⟩ ⟨y, hy⟩ := Or.inr h2_; rwa [hsupb] at hs
          · intro hxy
            rcases hadj_sub hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · have hxy' : (G.induce Va).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
              rw [← hsupa, sup_adj] at hxy'
              exact hxy'.elim (fun h1 ↦ Or.inl (Or.inl ⟨hx, hy, h1⟩))
                (fun h2_ ↦ Or.inr (Or.inl ⟨hx, hy, h2_⟩))
            · by_cases hpair : s(⟨x, hx⟩, ⟨y, hy⟩) = s(eb.fst, eb.snd)
              · have hxa : x ∈ Va := (Sym2.eq_iff.mp hpair).elim
                  (fun ⟨h, _⟩ ↦ ((hinter x).mpr (Or.inl (congrArg Subtype.val h))).1)
                  (fun ⟨h, _⟩ ↦ ((hinter x).mpr (Or.inr (congrArg Subtype.val h))).1)
                have hya : y ∈ Va := (Sym2.eq_iff.mp hpair).elim
                  (fun ⟨_, h⟩ ↦ ((hinter y).mpr (Or.inr (congrArg Subtype.val h))).1)
                  (fun ⟨_, h⟩ ↦ ((hinter y).mpr (Or.inl (congrArg Subtype.val h))).1)
                have hxy' : (G.induce Va).Adj ⟨x, hxa⟩ ⟨y, hya⟩ := hxy
                rw [← hsupa, sup_adj] at hxy'
                exact hxy'.elim (fun h1 ↦ Or.inl (Or.inl ⟨hxa, hya, h1⟩))
                  (fun h2_ ↦ Or.inr (Or.inl ⟨hxa, hya, h2_⟩))
              · have hxy' : (G.induce Vb).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
                rw [← hsupb, sup_adj] at hxy'
                exact hxy'.elim
                  (fun h1 ↦ Or.inl (Or.inr ⟨hx, hy, deleteEdges_adj.mpr ⟨h1, hpair⟩⟩))
                  (fun h2_ ↦ Or.inr (Or.inr ⟨hx, hy, h2_⟩))
        have hnot_Va_of_ge : ∀ {i : Fin n} (_ : Nat.card Va ≤ i.1), ord i ∉ Va := by
          intro i hi hmem
          rw [concatSndTailEquiv_ge _ hsum_card orda ordb hcov hinter' hi] at hmem
          rcases (hinter _).mp ⟨hmem, (ordb _).2⟩ with h0 | h1
          · have := congrArg Fin.val (ordb.injective (Subtype.ext
              (h0.trans (congrArg Subtype.val (hord0b (by omega)).symm)))); dsimp at this; omega
          · have := congrArg Fin.val (ordb.injective (Subtype.ext
              (h1.trans (congrArg Subtype.val (hord1b (by omega)).symm)))); dsimp at this; omega
        have heb1_Va : eb.fst.1 ∈ Va := ((hinter eb.fst.1).mpr (Or.inl rfl)).1
        have heb2_Va : eb.snd.1 ∈ Va := ((hinter eb.snd.1).mpr (Or.inr rfl)).1
        refine ⟨ord, H₁, H₂, hH₁_disj_H₂, hH_sup, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h0
          rw [concatSndTailEquiv_lt (by omega : 2 ≤ Nat.card Vb) hsum_card orda ordb hcov hinter'
            (by dsimp only; omega), hord0a (by omega), hda_fst]
        · intro h1
          rw [concatSndTailEquiv_lt (by omega : 2 ≤ Nat.card Vb) hsum_card orda ordb hcov hinter'
            (by dsimp only; omega), hord1a (by omega), hda_snd]
        · refine Or.inl ⟨hda_fst ▸ da_out.fst.2, hda_snd ▸ da_out.snd.2, ?_⟩
          convert hadj_da using 1 <;> exact Subtype.ext (by simp [hda_fst, hda_snd])
        · intro i
          by_cases hi : i.1 < Nat.card Va
          · have himg : ({j : Fin n | j < i ∧ H₁.Adj (ord j) (ord i)} : Set (Fin n)) =
                (fun k : Fin (Nat.card Va) ↦ (⟨k.1, by omega⟩ : Fin n)) ''
                  {k : Fin (Nat.card Va) | k < ⟨i.1, hi⟩ ∧ H₁a.Adj (orda k) (orda ⟨i.1, hi⟩)} := by
              ext j; simp only [Set.mem_ofPred_eq, Set.mem_image]; constructor
              · rintro ⟨hji, hadj⟩
                have hj : j.1 < Nat.card Va := by have := Fin.lt_def.mp hji; omega
                refine ⟨⟨j.1, hj⟩, ⟨Fin.lt_def.mpr (Fin.lt_def.mp hji), ?_⟩, Fin.ext rfl⟩
                rw [concatSndTailEquiv_lt _ hsum_card orda ordb hcov hinter' hj,
                  concatSndTailEquiv_lt _ hsum_card orda ordb hcov hinter' hi] at hadj
                exact hadj.elim (fun ⟨_, _, h⟩ ↦ h) (fun ⟨hx, hy, h⟩ ↦
                  (hno_inter_adj hnot_H₁b'_eb (orda ⟨j.1, hj⟩).2 (orda ⟨i.1, hi⟩).2 hx hy h).elim)
              · rintro ⟨k, ⟨hki, hadj⟩, rfl⟩
                refine ⟨Fin.lt_def.mpr hki, ?_⟩
                rw [concatSndTailEquiv_lt _ hsum_card orda ordb hcov hinter' hi,
                  concatSndTailEquiv_lt _ hsum_card orda ordb hcov hinter' k.isLt]
                exact Or.inl ⟨(orda k).2, (orda ⟨i.1, hi⟩).2, hadj⟩
            have hinj : Function.Injective
                (fun k : Fin (Nat.card Va) ↦ (⟨k.1, by omega⟩ : Fin n)) :=
              fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
            rw [himg, Set.ncard_image_of_injective _ hinj]; exact hdeg1a ⟨i.1, hi⟩
          · have hi_ge : Nat.card Va ≤ i.1 := by omega
            have hord_i : ord i = (ordb ⟨2 + (i.1 - Nat.card Va), by omega⟩).1 :=
              concatSndTailEquiv_ge _ hsum_card orda ordb hcov hinter' hi_ge
            let liftB : Fin (Nat.card Vb) → Fin n := fun k ↦
              if k.1 = 0 then ⟨(orda.symm ⟨eb.fst.1, heb1_Va⟩).1, by omega⟩
              else if k.1 = 1 then ⟨(orda.symm ⟨eb.snd.1, heb2_Va⟩).1, by omega⟩
              else ⟨Nat.card Va + (k.1 - 2), by omega⟩
            have hord_liftB : ∀ k : Fin (Nat.card Vb), ord (liftB k) = (ordb k).1 := fun k ↦ by
              dsimp only [liftB]
              by_cases hk0 : k.1 = 0
              · rw [ite_eq_left hk0,
                  concatSndTailEquiv_lt _ hsum_card orda ordb hcov hinter' (by dsimp; omega),
                  show k = ⟨0, by omega⟩ from Fin.ext hk0, hord0b (by omega)]
                exact congrArg Subtype.val (orda.apply_symm_apply ⟨eb.fst.1, heb1_Va⟩)
              · by_cases hk1 : k.1 = 1
                · rw [ite_eq_right hk0, ite_eq_left hk1,
                    concatSndTailEquiv_lt _ hsum_card orda ordb hcov hinter' (by dsimp; omega),
                    show k = ⟨1, by omega⟩ from Fin.ext hk1, hord1b (by omega)]
                  exact congrArg Subtype.val (orda.apply_symm_apply ⟨eb.snd.1, heb2_Va⟩)
                · rw [ite_eq_right hk0, ite_eq_right hk1,
                    concatSndTailEquiv_ge _ hsum_card orda ordb hcov hinter' (by dsimp; omega)]
                  congr 2; exact Fin.ext (by dsimp; omega)
            have hsub : {j : Fin n | j < i ∧ H₁.Adj (ord j) (ord i)} ⊆
                liftB '' {k : Fin (Nat.card Vb) | k < ⟨2 + (i.1 - Nat.card Va), by omega⟩ ∧
                  H₁b.Adj (ordb k) (ordb ⟨2 + (i.1 - Nat.card Va), by omega⟩)} := by
              intro j ⟨hji, hadj⟩
              obtain ⟨hx, hy, hadj_b'⟩ : ∃ (hx : ord j ∈ Vb) (hy : ord i ∈ Vb),
                  H₁b'.Adj ⟨ord j, hx⟩ ⟨ord i, hy⟩ :=
                hadj.resolve_left fun ⟨_, hy, _⟩ ↦ hnot_Va_of_ge hi_ge hy
              let k : Fin (Nat.card Vb) := ordb.symm ⟨ord j, hx⟩
              have hk_val : (ordb k).1 = ord j :=
                congrArg Subtype.val (ordb.apply_symm_apply ⟨ord j, hx⟩)
              have hk_adj : H₁b.Adj (ordb k) (ordb ⟨2 + (i.1 - Nat.card Va), by omega⟩) := by
                rw [ordb.apply_symm_apply ⟨ord j, hx⟩,
                  show ordb ⟨2 + (i.1 - Nat.card Va), by omega⟩ = ⟨ord i, hy⟩ from
                    Subtype.ext hord_i.symm]
                exact deleteEdges_le _ hadj_b'
              have hk_lt : k < ⟨2 + (i.1 - Nat.card Va), by omega⟩ := by
                rw [Fin.lt_def]
                by_cases hk0 : k.1 = 0; · dsimp only; omega
                by_cases hk1 : k.1 = 1; · dsimp only; omega
                have hj_not_Va : ord j ∉ Va := fun hmem ↦ by
                  rcases (hinter _).mp ⟨hk_val.symm ▸ hmem, (ordb k).2⟩ with h0 | h1
                  · exact hk0 (congrArg Fin.val (ordb.injective
                      (Subtype.ext (h0.trans (congrArg Subtype.val (hord0b (by omega)).symm)))))
                  · exact hk1 (congrArg Fin.val (ordb.injective
                      (Subtype.ext (h1.trans (congrArg Subtype.val (hord1b (by omega)).symm)))))
                have hj_ge : Nat.card Va ≤ j.1 := by
                  by_contra hj_lt; have hj_lt' : j.1 < Nat.card Va := by omega
                  have hord_j := concatSndTailEquiv_lt (by omega : 2 ≤ Nat.card Vb)
                    hsum_card orda ordb hcov hinter' hj_lt'
                  exact hj_not_Va (hord_j ▸ (orda ⟨j.1, hj_lt'⟩).2)
                rw [concatSndTailEquiv_ge _ hsum_card orda ordb hcov hinter' hj_ge] at hk_val
                have hk_eq := congrArg Fin.val (ordb.injective (Subtype.ext hk_val))
                have _hji' := Fin.lt_def.mp hji; dsimp only at hk_eq ⊢; omega
              exact ⟨k, ⟨hk_lt, hk_adj⟩, ord.injective ((hord_liftB k).trans hk_val)⟩
            exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
              ((Set.ncard_image_le (Set.toFinite _)).trans (hdeg1b _))
        · intro i
          by_cases hi : i.1 < Nat.card Va
          · have hord_i : ord i = (orda ⟨i.1, hi⟩).1 :=
              concatSndTailEquiv_lt _ hsum_card orda ordb hcov hinter' hi
            have himg : ({j : Fin n | i < j ∧ H₂.Adj (ord i) (ord j)} : Set (Fin n)) =
                (fun k : Fin (Nat.card Va) ↦ (⟨k.1, by omega⟩ : Fin n)) ''
                  {k : Fin (Nat.card Va) | ⟨i.1, hi⟩ < k ∧ H₂a.Adj (orda ⟨i.1, hi⟩) (orda k)} := by
              ext j; simp only [Set.mem_ofPred_eq, Set.mem_image]; constructor
              · rintro ⟨hij, hadj⟩
                have hj : j.1 < Nat.card Va := by
                  by_contra hj_ge; have hj_ge' : Nat.card Va ≤ j.1 := by omega
                  obtain ⟨hx, hy, hadj_b⟩ : ∃ (hx : ord i ∈ Vb) (hy : ord j ∈ Vb),
                      H₂b.Adj ⟨ord i, hx⟩ ⟨ord j, hy⟩ :=
                    hadj.resolve_left fun ⟨_, hy, _⟩ ↦ hnot_Va_of_ge hj_ge' hy
                  have hxi : ⟨ord i, hx⟩ = eb.fst ∨ ⟨ord i, hx⟩ = eb.snd :=
                    ((hinter _).mp ⟨hord_i ▸ (orda ⟨i.1, hi⟩).2, hx⟩).imp Subtype.ext Subtype.ext
                  have hy_eq : (⟨ord j, hy⟩ : Vb) = ordb ⟨2 + (j.1 - Nat.card Va), by omega⟩ :=
                    Subtype.ext (concatSndTailEquiv_ge _ hsum_card orda ordb hcov hinter' hj_ge')
                  exact h_no_H₂b_out_to_tail ⟨ord i, hx⟩ hxi ⟨ord j, hy⟩
                    (by rw [hy_eq, ordb.symm_apply_apply]; dsimp only; omega) hadj_b
                refine ⟨⟨j.1, hj⟩, ⟨Fin.lt_def.mpr (Fin.lt_def.mp hij), ?_⟩, Fin.ext rfl⟩
                rw [hord_i, concatSndTailEquiv_lt _ hsum_card orda ordb hcov hinter' hj] at hadj
                exact hadj.elim (fun ⟨_, _, h⟩ ↦ h) (fun ⟨hx, hy, h⟩ ↦
                  (hno_inter_adj hnot_H₂b_eb (orda ⟨i.1, hi⟩).2 (orda ⟨j.1, hj⟩).2 hx hy h).elim)
              · rintro ⟨k, ⟨hik, hadj⟩, rfl⟩
                refine ⟨Fin.lt_def.mpr hik, ?_⟩
                rw [hord_i, concatSndTailEquiv_lt _ hsum_card orda ordb hcov hinter' k.isLt]
                exact Or.inl ⟨(orda ⟨i.1, hi⟩).2, (orda k).2, hadj⟩
            have hinj : Function.Injective
                (fun k : Fin (Nat.card Va) ↦ (⟨k.1, by omega⟩ : Fin n)) :=
              fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
            rw [himg, Set.ncard_image_of_injective _ hinj]; exact hlater2a ⟨i.1, hi⟩
          · have hi_ge : Nat.card Va ≤ i.1 := by omega
            have hord_i : ord i = (ordb ⟨2 + (i.1 - Nat.card Va), by omega⟩).1 :=
              concatSndTailEquiv_ge _ hsum_card orda ordb hcov hinter' hi_ge
            have himg : ({j : Fin n | i < j ∧ H₂.Adj (ord i) (ord j)} : Set (Fin n)) =
                (fun k : Fin (Nat.card Vb) ↦ ⟨Nat.card Va + (k.1 - 2), by omega⟩) ''
                  {k : Fin (Nat.card Vb) | ⟨2 + (i.1 - Nat.card Va), by omega⟩ < k ∧
                    H₂b.Adj (ordb ⟨2 + (i.1 - Nat.card Va), by omega⟩) (ordb k)} := by
              ext j; simp only [Set.mem_ofPred_eq, Set.mem_image]; constructor
              · rintro ⟨hij, hadj⟩
                have hj_ge : Nat.card Va ≤ j.1 := by have := Fin.lt_def.mp hij; omega
                have hord_j : ord j = (ordb ⟨2 + (j.1 - Nat.card Va), by omega⟩).1 :=
                  concatSndTailEquiv_ge _ hsum_card orda ordb hcov hinter' hj_ge
                have hadj_b : H₂b.Adj (ordb ⟨2 + (i.1 - Nat.card Va), by omega⟩)
                    (ordb ⟨2 + (j.1 - Nat.card Va), by omega⟩) := by
                  rcases hadj with ⟨hx, _, _⟩ | ⟨hx, hy, hadj⟩
                  · exact (hnot_Va_of_ge hi_ge hx).elim
                  · convert hadj using 1 <;>
                      exact Subtype.ext (by first | exact hord_i.symm | exact hord_j.symm)
                exact ⟨⟨2 + (j.1 - Nat.card Va), by omega⟩,
                  ⟨Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; dsimp only; omega), hadj_b⟩,
                  Fin.ext (by dsimp only; omega)⟩
              · rintro ⟨k, ⟨hik, hadj⟩, rfl⟩
                have hk2 : 2 ≤ k.1 := by have := Fin.lt_def.mp hik; dsimp only at this; omega
                have hord_k : ord ⟨Nat.card Va + (k.1 - 2), by omega⟩ = (ordb k).1 := by
                  rw [concatSndTailEquiv_ge _ hsum_card orda ordb hcov hinter'
                    (by dsimp only; omega)]
                  congr 2; exact Fin.ext (by dsimp only; omega)
                refine ⟨Fin.lt_def.mpr (by have := Fin.lt_def.mp hik; dsimp only at this ⊢; omega),
                  Or.inr ⟨hord_i ▸ (ordb _).2, hord_k ▸ (ordb k).2, ?_⟩⟩
                convert hadj using 1 <;> exact Subtype.ext (by first | exact hord_i | exact hord_k)
            have hinj : Set.InjOn
                (fun k : Fin (Nat.card Vb) ↦ (⟨Nat.card Va + (k.1 - 2), by omega⟩ : Fin n))
                {k : Fin (Nat.card Vb) | ⟨2 + (i.1 - Nat.card Va), by omega⟩ < k ∧
                  H₂b.Adj (ordb ⟨2 + (i.1 - Nat.card Va), by omega⟩) (ordb k)} := by
              intro a ha b hb heq
              have := Fin.lt_def.mp ha.1; have := Fin.lt_def.mp hb.1
              have hval := congrArg Fin.val heq; dsimp only at *; exact Fin.ext (by omega)
            rw [himg, Set.InjOn.ncard_image hinj]
            exact hlater2b ⟨2 + (i.1 - Nat.card Va), by omega⟩
        · intro i hout j hij hadj
          by_cases hj : j.1 < Nat.card Va
          · have hi : i.1 < Nat.card Va := by have := Fin.lt_def.mp hij; omega
            rw [concatSndTailEquiv_lt _ hsum_card orda ordb hcov hinter' hi] at hout
            rw [concatSndTailEquiv_lt _ hsum_card orda ordb hcov hinter' hi,
              concatSndTailEquiv_lt _ hsum_card orda ordb hcov hinter' hj] at hadj
            exact hadj.elim
              (fun ⟨_, _, h⟩ ↦ hout2a ⟨i.1, hi⟩ ((houta' _).mpr hout) ⟨j.1, hj⟩
                (Fin.lt_def.mp hij) h)
              (fun ⟨hx, hy, h⟩ ↦
                hno_inter_adj hnot_H₂b_eb (orda ⟨i.1, hi⟩).2 (orda ⟨j.1, hj⟩).2 hx hy h)
          · have hj_ge : Nat.card Va ≤ j.1 := by omega
            obtain ⟨hx, hy, hadj_b⟩ : ∃ (hx : ord i ∈ Vb) (hy : ord j ∈ Vb),
                H₂b.Adj ⟨ord i, hx⟩ ⟨ord j, hy⟩ :=
              hadj.resolve_left fun ⟨_, hy, _⟩ ↦ hnot_Va_of_ge hj_ge hy
            have hout' : onOuter Mb eb ⟨ord i, hx⟩ := (houtb _).mpr hout
            have hord_j : ord j = (ordb ⟨2 + (j.1 - Nat.card Va), by omega⟩).1 :=
              concatSndTailEquiv_ge _ hsum_card orda ordb hcov hinter' hj_ge
            by_cases hi : i.1 < Nat.card Va
            · have hord_i : ord i = (orda ⟨i.1, hi⟩).1 :=
                concatSndTailEquiv_lt _ hsum_card orda ordb hcov hinter' hi
              have hxi : ⟨ord i, hx⟩ = eb.fst ∨ ⟨ord i, hx⟩ = eb.snd :=
                ((hinter _).mp ⟨hord_i ▸ (orda ⟨i.1, hi⟩).2, hx⟩).imp Subtype.ext Subtype.ext
              have hy_eq : (⟨ord j, hy⟩ : Vb) = ordb ⟨2 + (j.1 - Nat.card Va), by omega⟩ :=
                Subtype.ext hord_j
              exact h_no_H₂b_out_to_tail ⟨ord i, hx⟩ hxi ⟨ord j, hy⟩
                (by rw [hy_eq, ordb.symm_apply_apply]; dsimp only; omega) hadj_b
            · have hi_ge : Nat.card Va ≤ i.1 := by omega
              have hord_i : ord i = (ordb ⟨2 + (i.1 - Nat.card Va), by omega⟩).1 :=
                concatSndTailEquiv_ge _ hsum_card orda ordb hcov hinter' hi_ge
              have hadj_b' : H₂b.Adj (ordb ⟨2 + (i.1 - Nat.card Va), by omega⟩)
                  (ordb ⟨2 + (j.1 - Nat.card Va), by omega⟩) := by
                convert hadj_b using 1 <;>
                  exact Subtype.ext (by first | exact hord_i.symm | exact hord_j.symm)
              have hout_b' : onOuter Mb eb (ordb ⟨2 + (i.1 - Nat.card Va), by omega⟩) := by
                convert hout' using 1; exact Subtype.ext hord_i.symm
              exact hout2b ⟨2 + (i.1 - Nat.card Va), by omega⟩ hout_b'
                ⟨2 + (j.1 - Nat.card Va), by omega⟩
                (Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; dsimp only; omega)) hadj_b'
      rcases cs.outer_mem_or d_out hbu_sf with ⟨d₁, hd₁_eq, hd₁_sf⟩ | ⟨d₂, hd₂_eq, hd₂_sf⟩
      · exact hglue cs.M₁ cs.M₂ cs.conn₁ cs.conn₂ hcard₁ hcard₂
          cs.union_eq cs.adj_subset d₁ e₁ e₂ hd₁_eq hd₁_sf hout₁ hout₂ htri₁ htri₂
          (fun x ↦ by rw [cs.inter_eq]; simp [e₂])
      · exact hglue cs.M₂ cs.M₁ cs.conn₂ cs.conn₁ hcard₂ hcard₁
          (by rw [Set.union_comm, cs.union_eq]) (fun _ _ h ↦ (cs.adj_subset h).symm)
          d₂ e₂ e₁ hd₂_eq hd₂_sf hout₂ hout₁ htri₂ htri₁
          (fun x ↦ by rw [Set.inter_comm, cs.inter_eq]; simp [e₁, or_comm])

/-- Every finite `2`-vertex-connected plane near-triangulation `(G, M, d_out)` admits a vertex
ordering `ord` starting with `(d_out.fst, d_out.snd)` and an edge-disjoint decomposition
`H₁ ⊔ H₂ = G` such that `d_out` lies in `H₁`, `ord` is a `2`-degeneracy ordering of `H₁`,
every vertex has at most `1` later neighbor in `H₂` (and `0` if on the outer face), and
consequently `H₂` is `1`-degenerate and acyclic. -/
theorem exists_twoDegenerate_and_laterOne_of_nearTriangulation {V : Type*} [Finite V]
    {G : SimpleGraph V} (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d_out : G.Dart)
    (htri : ∀ d : G.Dart, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d) :
    ∃ (ord : Fin (Nat.card V) ≃ V) (H₁ H₂ : SimpleGraph V),
      Disjoint H₁ H₂ ∧ H₁ ⊔ H₂ = G ∧
      (∀ h0 : 0 < Nat.card V, ord ⟨0, h0⟩ = d_out.fst) ∧
      (∀ h1 : 1 < Nat.card V, ord ⟨1, h1⟩ = d_out.snd) ∧
      H₁.Adj d_out.fst d_out.snd ∧
      H₁.IsDegeneracyOrdering 2 ord ∧
      (∀ i : Fin (Nat.card V),
        ({j : Fin (Nat.card V) | i < j ∧ H₂.Adj (ord i) (ord j)} : Set (Fin (Nat.card V))).ncard ≤
          1) ∧
      (∀ i : Fin (Nat.card V), onOuter M d_out (ord i) →
        ∀ j : Fin (Nat.card V), i < j → ¬ H₂.Adj (ord i) (ord j)) :=
  exists_twoDegenerate_and_laterOne_of_nearTriangulation_aux (Nat.card V) V G rfl h2 M d_out htri

private lemma exists_planarMap_of_maximal_isKuratowskiPlanar {V : Type*} [Finite V]
    {M : SimpleGraph V} (hn4 : 4 ≤ Nat.card V) (hMK : M.IsKuratowskiPlanar)
    (hmax : ∀ u v : V, u ≠ v → ¬ M.Adj u v →
      ¬ (M ⊔ _root_.SimpleGraph.fromEdgeSet {s(u, v)}).IsKuratowskiPlanar) :
    Nonempty (PlanarMap M) := by
  let _ := Fintype.ofFinite V
  classical
  by_cases h3 : M.IsVertexConnected 3
  · exact hMK.isWagnerPlanar.exists_planarMap_of_isVertexConnected_three h3
  · have h2 : M.IsVertexConnected 2 :=
      isVertexConnected_two_of_maximal_isKuratowskiPlanar hMK hn4 hmax
    have hcard4 : 4 ≤ Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
    rw [isVertexConnected_three_iff_pair] at h3; push Not at h3
    obtain ⟨x, y, hdisc⟩ := h3 hcard4
    have hxy_ne : x ≠ y := by
      rintro rfl
      have hc2 := ((isVertexConnected_two_iff_card M).mp h2).2 x
      have hset : ({x, x}ᶜ : Set V) = ({x}ᶜ : Set V) := by simp
      rw [hset] at hdisc; exact hdisc hc2
    have hnotpre : ¬ (M.induce ({x, y}ᶜ : Set V)).Preconnected := fun hpre ↦ by
      have hpos : 0 < (Finset.univ \ ({x, y} : Finset V)).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair hxy_ne]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hz
      exact hdisc ((connected_iff _).mpr ⟨hpre, ⟨⟨z, hz.2⟩⟩⟩)
    obtain ⟨hxy_adj, A, B, hAne, hBne, hdisj, hxA, hyA, hxB, hyB, hcover, hsep⟩ :=
      adj_of_two_separator_of_maximal_isKuratowskiPlanar hMK hn4 hmax hxy_ne hnotpre
    have hcov' : A ∪ B ∪ ({x, y} : Set V) = Set.univ := by
      ext v; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_univ, iff_true]
      rcases hcover v with h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hMA_K : (M.induce (A ∪ {x, y})).IsKuratowskiPlanar :=
      ((isWagnerPlanar_iff_isKuratowskiPlanar M).mpr hMK).of_isMinor
        (IsMinor.of_injective_of_adj Subtype.val_injective fun _ _ h ↦ h) |>.isKuratowskiPlanar
    have hMB_K : (M.induce (B ∪ {x, y})).IsKuratowskiPlanar :=
      ((isWagnerPlanar_iff_isKuratowskiPlanar M).mpr hMK).of_isMinor
        (IsMinor.of_injective_of_adj Subtype.val_injective fun _ _ h ↦ h) |>.isKuratowskiPlanar
    obtain ⟨ν₁, hD₁⟩ := hMA_K.isStraightLinePlanar
    obtain ⟨ν₂, hD₂⟩ := hMB_K.isStraightLinePlanar
    obtain ⟨a, haA, b, hbB, htop⟩ := exists_isTopologicallyPlanar_sup_edge_of_two_separator
      hxy_adj hAne hBne hdisj hxA hyA hxB hyB hcov' (fun _ ha _ hb h ↦ hsep h ha hb)
      ⟨ν₁, hD₁⟩ ⟨ν₂, hD₂⟩
    have hab_ne : a ≠ b := fun h ↦ Set.disjoint_left.mp hdisj haA (h ▸ hbB)
    exact (hmax a b hab_ne (fun h ↦ hsep h haA hbB) htop.isKuratowskiPlanar).elim

/-- **Planar `(2, 1)`-Decomposition Theorem** (Wagner-planar formulation): every finite
Wagner-planar simple graph `G` decomposes into an edge-disjoint spanning `2`-degenerate subgraph
`H₁` and an acyclic spanning subgraph (forest) `H₂`. -/
theorem IsWagnerPlanar.exists_sup_isDegenerate_two_and_isAcyclic {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsWagnerPlanar) :
    ∃ H₁ H₂ : SimpleGraph V,
      Disjoint H₁ H₂ ∧ H₁ ⊔ H₂ = G ∧ H₁.IsDegenerate 2 ∧ H₂.IsAcyclic := by
  let _ := Fintype.ofFinite V
  by_cases hn3 : Nat.card V ≤ 3
  · refine ⟨G, ⊥, disjoint_bot_right, sup_bot_eq G, ?_, isAcyclic_bot⟩
    exact G.isSubgraphDegenerate_card_sub_one_of_finite.isDegenerate.mono (by omega)
  · have hn4 : 4 ≤ Nat.card V := by omega
    obtain ⟨M, hGM, hMK, hmax⟩ := exists_maximal_isKuratowskiPlanar hG.isKuratowskiPlanar
    have h2M : M.IsVertexConnected 2 :=
      isVertexConnected_two_of_maximal_isKuratowskiPlanar hMK hn4 hmax
    obtain ⟨PM⟩ := exists_planarMap_of_maximal_isKuratowskiPlanar hn4 hMK hmax
    have hne_V : Nonempty V := (Nat.card_pos_iff.mp (by omega)).1
    obtain ⟨v₀⟩ := hne_V
    obtain ⟨w₀, _, hvw⟩ := h2M.exists_adj_compl_of_two v₀ v₀
    obtain ⟨K, MK, d_outK, hMK_le, h2K, _, _, _, htriK⟩ :=
      exists_nearTriangulation h2M PM ⟨(v₀, w₀), hvw⟩
    obtain ⟨ord, K₁, K₂, hdisjK, hsupK, _, _, _, hdeg1, hlater2, _⟩ :=
      exists_twoDegenerate_and_laterOne_of_nearTriangulation h2K MK d_outK htriK
    refine ⟨G ⊓ K₁, G ⊓ K₂, hdisjK.mono inf_le_right inf_le_right,
      by rw [← inf_sup_left, hsupK, inf_eq_left.mpr (hGM.trans hMK_le)],
      isDegenerate_iff_exists_equiv_fin.mpr ⟨Nat.card V, ord, hdeg1.mono_graph inf_le_right⟩,
      isDegenerate_one_iff_isAcyclic.mp (isDegenerate_iff_exists_equiv_fin.mpr
        ⟨Nat.card V, Fin.revPerm.trans ord,
          (isDegeneracyOrdering_one_rev_of_laterOne hlater2).mono_graph inf_le_right⟩)⟩

/-- **Planar `(2, 1)`-Decomposition Theorem** (topologically planar formulation): every finite
topologically planar simple graph `G` decomposes into an edge-disjoint spanning `2`-degenerate
subgraph `H₁` and an acyclic spanning subgraph (forest) `H₂`. -/
theorem IsTopologicallyPlanar.exists_sup_isDegenerate_two_and_isAcyclic {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) :
    ∃ H₁ H₂ : SimpleGraph V,
      Disjoint H₁ H₂ ∧ H₁ ⊔ H₂ = G ∧ H₁.IsDegenerate 2 ∧ H₂.IsAcyclic :=
  IsWagnerPlanar.exists_sup_isDegenerate_two_and_isAcyclic
    ((isTopologicallyPlanar_iff_isWagnerPlanar G).mp hG)

/-- Every finite Wagner-planar simple graph `G` decomposes into two edge-disjoint spanning
`2`-degenerate subgraphs `H₁, H₂` with `H₁ ⊔ H₂ = G`. -/
theorem IsWagnerPlanar.exists_sup_isDegenerate_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsWagnerPlanar) :
    ∃ H₁ H₂ : SimpleGraph V,
      Disjoint H₁ H₂ ∧ H₁ ⊔ H₂ = G ∧ H₁.IsDegenerate 2 ∧ H₂.IsDegenerate 2 := by
  obtain ⟨H₁, H₂, hdisj, hsup, h1, h2⟩ :=
    IsWagnerPlanar.exists_sup_isDegenerate_two_and_isAcyclic hG
  exact ⟨H₁, H₂, hdisj, hsup, h1, h2.isDegenerate_one.mono (by decide)⟩

/-- Every finite topologically planar simple graph `G` decomposes into two edge-disjoint spanning
`2`-degenerate subgraphs `H₁, H₂` with `H₁ ⊔ H₂ = G`. -/
theorem IsTopologicallyPlanar.exists_sup_isDegenerate_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) :
    ∃ H₁ H₂ : SimpleGraph V,
      Disjoint H₁ H₂ ∧ H₁ ⊔ H₂ = G ∧ H₁.IsDegenerate 2 ∧ H₂.IsDegenerate 2 :=
  IsWagnerPlanar.exists_sup_isDegenerate_two
    ((isTopologicallyPlanar_iff_isWagnerPlanar G).mp hG)

end PaperLib.SimpleGraph
