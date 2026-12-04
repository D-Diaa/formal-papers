/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteSwitch

/-!
# Greedy Clique Cleanup

Defines `SimpleGraph.deleteInside` and proves `SimpleGraph.exists_greedy_clique_cleanup`, which
extends every edge of a sparse `A`-internal leftover graph `L` to an edge-disjoint `K_r` using
`H_cd` (`A`–`B_clean`) and `G_B` (inside `B_clean`), capping vertex usage in `B_clean` at `D_cap`.
-/

namespace SimpleGraph

section LinkDefs

/-- Remove all edges of `G` with both endpoints in `C`. -/
@[expose] public def deleteInside {V : Type*} (G : SimpleGraph V) (C : Finset V) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ (u ∈ C ∧ v ∈ C)
  symm := ⟨fun _ _ ⟨h, hC⟩ ↦ ⟨h.symm, fun ⟨hv, hu⟩ ↦ hC ⟨hu, hv⟩⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩

public instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) : DecidableRel (deleteInside G C).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

public lemma deleteInside_adj {V : Type*} (G : SimpleGraph V) (C : Finset V)
    (u v : V) :
    (deleteInside G C).Adj u v ↔ G.Adj u v ∧ ¬ (u ∈ C ∧ v ∈ C) := Iff.rfl

public lemma deleteInside_le {V : Type*} (G : SimpleGraph V) (C : Finset V) :
    deleteInside G C ≤ G := fun _ _ h ↦ h.1

end LinkDefs


section CleanupHelpers

/-- For a family of `r`-partite transversal cliques `cl e` (`e ∈ E`), the cross-degree of any
vertex `x` into `multipartitePart r n j` in `E.sup (cliqueGraph ∘ cl)` is bounded by the number
of `e ∈ E` whose clique contains `x`. -/
private lemma sup_cliqueGraph_crossDegree_le {r n : ℕ} {ι : Type*}
    (E : Finset ι) (cl : ι → Finset (Fin r × Fin n))
    (hpart : ∀ e ∈ E, ∀ k : Fin r, (cl e ∩ multipartitePart r n k).card = 1)
    (x : Fin r × Fin n) (j : Fin r)
    [DecidableRel (E.sup fun e ↦ cliqueGraph (cl e)).Adj] :
    (E.sup fun e ↦ cliqueGraph (cl e)).crossDegree (multipartitePart r n j) x ≤
      (E.filter fun e ↦ x ∈ cl e).card := by
  classical
  let D := E.sup fun e ↦ cliqueGraph (cl e)
  rw [crossDegree_def]
  have hsub : D.crossNeighbors (multipartitePart r n j) x ⊆
      (E.filter fun e ↦ x ∈ cl e).biUnion (fun e ↦ cl e ∩ multipartitePart r n j) := by
    intro y hy
    rcases (mem_crossNeighbors_iff _ _ _ _).mp hy with ⟨hyP, hadj⟩
    rcases (finsetSup_adj _ _ _ _).mp hadj with ⟨e, heE, ⟨_, hx, hycl⟩⟩
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨heE, hx⟩,
      Finset.mem_inter.mpr ⟨hycl, hyP⟩⟩
  calc (D.crossNeighbors (multipartitePart r n j) x).card
      ≤ ((E.filter fun e ↦ x ∈ cl e).biUnion
          (fun e ↦ cl e ∩ multipartitePart r n j)).card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ E.filter (fun e ↦ x ∈ cl e), (cl e ∩ multipartitePart r n j).card :=
        Finset.card_biUnion_le
    _ = ∑ _e ∈ E.filter (fun e ↦ x ∈ cl e), 1 :=
        Finset.sum_congr rfl fun e he ↦ hpart e (Finset.mem_filter.mp he).1 j
    _ = (E.filter fun e ↦ x ∈ cl e).card := by simp

/-- Number of edges of `L` incident to a vertex `x` is bounded by `(r - 1) * Δ_L` when `L` is
`r`-partite with cross-degrees at most `Δ_L`. -/
private lemma card_incident_edges_le {r n Δ_L : ℕ}
    (L : SimpleGraph (Fin r × Fin n)) [DecidableRel L.Adj]
    (hL_mp : ∀ u v, L.Adj u v → u.1 ≠ v.1)
    (x : Fin r × Fin n)
    (hL_deg : ∀ j : Fin r, j ≠ x.1 → L.crossDegree (multipartitePart r n j) x ≤ Δ_L)
    {E : Finset (Sym2 (Fin r × Fin n))} (hE : E ⊆ L.edgeFinset) :
    (E.filter fun e ↦ x ∈ e).card ≤ (r - 1) * Δ_L := by
  classical
  let N := (Finset.univ.erase x.1).biUnion fun j ↦ L.crossNeighbors (multipartitePart r n j) x
  have hcardN : N.card ≤ (r - 1) * Δ_L := by
    calc N.card
        ≤ ∑ j ∈ Finset.univ.erase x.1,
            (L.crossNeighbors (multipartitePart r n j) x).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.univ.erase x.1, Δ_L :=
          Finset.sum_le_sum fun j hj ↦ by
            rw [← crossDegree_def]
            exact hL_deg j (Finset.mem_erase.mp hj).1
      _ = (Finset.univ.erase x.1).card * Δ_L := by simp
      _ = (r - 1) * Δ_L := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hsub : E.filter (fun e ↦ x ∈ e) ⊆ N.image (fun y ↦ s(x, y)) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heE, hxe⟩
    have heL : e ∈ L.edgeFinset := hE heE
    induction e with | _ a b =>
    have hab : L.Adj a b := mem_edgeFinset.mp heL
    rcases Sym2.mem_iff.mp hxe with rfl | rfl
    · refine Finset.mem_image.mpr ⟨b, Finset.mem_biUnion.mpr ⟨b.1,
        Finset.mem_erase.mpr ⟨(hL_mp x b hab).symm, Finset.mem_univ _⟩,
        (mem_crossNeighbors_iff _ _ _ _).mpr ⟨mem_multipartitePart_iff.mpr rfl, hab⟩⟩, rfl⟩
    · refine Finset.mem_image.mpr ⟨a, Finset.mem_biUnion.mpr ⟨a.1,
        Finset.mem_erase.mpr ⟨hL_mp a x hab, Finset.mem_univ _⟩,
        (mem_crossNeighbors_iff _ _ _ _).mpr ⟨mem_multipartitePart_iff.mpr rfl, hab.symm⟩⟩,
        Sym2.eq_swap⟩
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hcardN

end CleanupHelpers

public section

/-- **Greedy clique cleanup (`D_A`)**: extends every edge of a sparse `r`-partite graph `L`
supported on `A` into an edge-disjoint `K_r` using `H_cd` (`A`–`B_clean`) and `G_B` (inside
`B_clean`), capping per-vertex usage in `B_clean` at `D_cap` and touching no vertices outside
`A ∪ B_clean`. -/
theorem exists_greedy_clique_cleanup {r n : ℕ} (hr : 3 ≤ r)
    (A B_clean : Finset (Fin r × Fin n)) (hdisj_AB : Disjoint A B_clean)
    (L H_cd G_B : SimpleGraph (Fin r × Fin n))
    [DecidableRel L.Adj] [DecidableRel H_cd.Adj] [DecidableRel G_B.Adj]
    (hL_mp : ∀ u v, L.Adj u v → u.1 ≠ v.1)
    (hL_supp : ∀ u v, L.Adj u v → u ∈ A ∧ v ∈ A)
    (hH_bip : ∀ u v, H_cd.Adj u v → (u ∈ A ∧ v ∈ B_clean) ∨ (u ∈ B_clean ∧ v ∈ A))
    (hG_supp : ∀ u v, G_B.Adj u v → u ∈ B_clean ∧ v ∈ B_clean)
    {Δ_L D_cap N_cn N_nn : ℕ} (hD_cap : 1 ≤ D_cap)
    (hL_deg : ∀ x ∈ A, ∀ j : Fin r, j ≠ x.1 →
      L.crossDegree (multipartitePart r n j) x ≤ Δ_L)
    (hH_cn : ∀ u ∈ A, ∀ v ∈ A, L.Adj u v → ∀ k : Fin r, k ≠ u.1 → k ≠ v.1 →
      N_cn ≤ ((B_clean ∩ multipartitePart r n k).filter
        fun w ↦ H_cd.Adj u w ∧ H_cd.Adj v w).card)
    (hG_nn : ∀ u ∈ A, ∀ v ∈ A, L.Adj u v → ∀ k : Fin r, k ≠ u.1 → k ≠ v.1 →
      ∀ w' ∈ B_clean, w'.1 ≠ k →
        ((B_clean ∩ multipartitePart r n k).filter
          fun w ↦ H_cd.Adj u w ∧ H_cd.Adj v w ∧ ¬ G_B.Adj w' w).card ≤ N_nn)
    (hslack : L.edgeFinset.card / D_cap + 2 * (r - 1) * Δ_L +
      (r - 3) * (N_nn + D_cap) < N_cn) :
    ∃ D_A : SimpleGraph (Fin r × Fin n),
      D_A ≤ L ⊔ H_cd ⊔ G_B ∧
      L ≤ D_A ∧
      D_A.HasPureCliqueDecomp r ∧
      (∀ u v, D_A.Adj u v → u ∈ A ∪ B_clean ∧ v ∈ A ∪ B_clean) ∧
      (∀ u ∈ A, ∀ v ∈ A, D_A.Adj u v ↔ L.Adj u v) ∧
      (∀ [DecidableRel D_A.Adj], ∀ x ∈ A, ∀ j : Fin r, j ≠ x.1 →
        D_A.crossDegree (B_clean ∩ multipartitePart r n j) x ≤ (r - 1) * Δ_L) ∧
      (∀ [DecidableRel D_A.Adj], ∀ w ∈ B_clean, ∀ j : Fin r, j ≠ w.1 →
        D_A.crossDegree (multipartitePart r n j) w ≤ D_cap) := by
  classical
  have hind : ∀ E : Finset (Sym2 (Fin r × Fin n)), E ⊆ L.edgeFinset →
      ∃ cl : Sym2 (Fin r × Fin n) → Finset (Fin r × Fin n),
        (∀ e ∈ E, (cl e).card = r ∧
          (∀ k : Fin r, (cl e ∩ multipartitePart r n k).card = 1) ∧
          cliqueGraph (cl e) ≤ L ⊔ H_cd ⊔ G_B ∧
          (∀ a ∈ e, a ∈ cl e) ∧
          (∀ a ∈ cl e, a ∈ e ∨ a ∈ B_clean)) ∧
        (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
          Disjoint (cliqueGraph (cl e₁)) (cliqueGraph (cl e₂))) ∧
        (∀ w ∈ B_clean, (E.filter fun e ↦ w ∈ cl e).card ≤ D_cap) := by
    intro E
    induction E using Finset.induction with
    | empty =>
      intro _
      exact ⟨fun _ ↦ ∅, fun _ h ↦ (Finset.notMem_empty _ h).elim,
        fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ _ ↦ by simp⟩
    | insert e E heE ih =>
      intro hsub
      have hE_sub : E ⊆ L.edgeFinset :=
        (Finset.subset_insert e E).trans hsub
      obtain ⟨cl, hcl, hdisj, hcap⟩ := ih hE_sub
      have heL : e ∈ L.edgeFinset := hsub (Finset.mem_insert_self e E)
      induction e with | _ u v =>
      have huvL : L.Adj u v := mem_edgeFinset.mp heL
      have huA : u ∈ A := (hL_supp u v huvL).1
      have hvA : v ∈ A := (hL_supp u v huvL).2
      have huv_fst : u.1 ≠ v.1 := hL_mp u v huvL
      have huv_ne : u ≠ v := L.ne_of_adj huvL
      let D : SimpleGraph (Fin r × Fin n) := E.sup fun e' ↦ cliqueGraph (cl e')
      have hA_cl_iff : ∀ x ∈ A, ∀ e' ∈ E, x ∈ cl e' ↔ x ∈ e' :=
        fun x hxA e' he' ↦ by
        constructor
        · intro hxcl
          rcases (hcl e' he').2.2.2.2 x hxcl with h1 | h2
          · exact h1
          · exact (Finset.disjoint_left.mp hdisj_AB hxA h2).elim
        · exact (hcl e' he').2.2.2.1 x
      have hD_degA : ∀ x ∈ A, ∀ j : Fin r,
          D.crossDegree (multipartitePart r n j) x ≤ (r - 1) * Δ_L := fun x hxA j ↦ by
        calc D.crossDegree (multipartitePart r n j) x
            ≤ (E.filter fun e' ↦ x ∈ cl e').card :=
              sup_cliqueGraph_crossDegree_le E cl (fun e' he' ↦ (hcl e' he').2.1) x j
          _ = (E.filter fun e' ↦ x ∈ e').card := by
              congr 1; ext e'; simp only [Finset.mem_filter]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (hA_cl_iff x hxA e' h1).mp h2⟩,
                fun ⟨h1, h2⟩ ↦ ⟨h1, (hA_cl_iff x hxA e' h1).mpr h2⟩⟩
          _ ≤ (r - 1) * Δ_L := card_incident_edges_le L hL_mp x (hL_deg x hxA) hE_sub
      have hD_degB : ∀ w ∈ B_clean, ∀ j : Fin r,
          D.crossDegree (multipartitePart r n j) w ≤ D_cap := fun w hwB j ↦
        (sup_cliqueGraph_crossDegree_le E cl (fun e' he' ↦ (hcl e' he').2.1) w j).trans
          (hcap w hwB)
      let Sat (k : Fin r) : Finset (Fin r × Fin n) :=
        (B_clean ∩ multipartitePart r n k).filter fun w ↦
          D_cap ≤ (E.filter fun e' ↦ w ∈ cl e').card
      have hSat_card : ∀ k : Fin r, (Sat k).card ≤ L.edgeFinset.card / D_cap := fun k ↦ by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < D_cap)]
        have h1 : (Sat k).card * D_cap ≤
            ∑ w ∈ Sat k, (E.filter fun e' ↦ w ∈ cl e').card := by
          calc (Sat k).card * D_cap = ∑ _w ∈ Sat k, D_cap := by simp
            _ ≤ ∑ w ∈ Sat k, (E.filter fun e' ↦ w ∈ cl e').card :=
                Finset.sum_le_sum fun w hw ↦ (Finset.mem_filter.mp hw).2
        have h2 : ∑ w ∈ Sat k, (E.filter fun e' ↦ w ∈ cl e').card =
            ∑ e' ∈ E, (Sat k ∩ cl e').card := by
          simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e' _ ↦ ?_
          rw [← Finset.sum_filter]
          rfl
        have h3 : ∑ e' ∈ E, (Sat k ∩ cl e').card ≤ E.card := by
          calc ∑ e' ∈ E, (Sat k ∩ cl e').card
              ≤ ∑ e' ∈ E, (cl e' ∩ multipartitePart r n k).card :=
                Finset.sum_le_sum fun e' _ ↦ Finset.card_le_card fun w hw ↦ by
                  rcases Finset.mem_inter.mp hw with ⟨hwS, hwcl⟩
                  exact Finset.mem_inter.mpr ⟨hwcl,
                    (Finset.mem_inter.mp (Finset.mem_filter.mp hwS).1).2⟩
            _ = ∑ _e' ∈ E, 1 := Finset.sum_congr rfl fun e' he' ↦ (hcl e' he').2.1 k
            _ = E.card := by simp
        exact h1.trans (h2 ▸ h3.trans (Finset.card_le_card hE_sub))
      let Rem : Finset (Fin r) := (Finset.univ.erase u.1).erase v.1
      have hRem_card : Rem.card = r - 2 := by
        have hv_mem : v.1 ∈ Finset.univ.erase u.1 :=
          Finset.mem_erase.mpr ⟨huv_fst.symm, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        omega
      have hpick : ∀ S : Finset (Fin r), S ⊆ Rem →
          ∃ f : Fin r → Fin r × Fin n,
            (∀ k ∈ S, f k ∈ B_clean ∩ multipartitePart r n k ∧
              H_cd.Adj u (f k) ∧ H_cd.Adj v (f k) ∧
              ¬ D.Adj u (f k) ∧ ¬ D.Adj v (f k) ∧
              (E.filter fun e' ↦ f k ∈ cl e').card < D_cap) ∧
            (∀ k₁ ∈ S, ∀ k₂ ∈ S, k₁ ≠ k₂ →
              G_B.Adj (f k₁) (f k₂) ∧ ¬ D.Adj (f k₁) (f k₂)) := by
        intro S
        induction S using Finset.induction with
        | empty =>
          intro _
          exact ⟨fun _ ↦ u, fun _ h ↦ (Finset.notMem_empty _ h).elim,
            fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
        | insert k S hkS ihS =>
          intro hS_sub
          have hkRem : k ∈ Rem := hS_sub (Finset.mem_insert_self k S)
          have hku : k ≠ u.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hkRem).2).1
          have hkv : k ≠ v.1 := (Finset.mem_erase.mp hkRem).1
          obtain ⟨f, hf, hf_pair⟩ := ihS ((Finset.subset_insert k S).trans hS_sub)
          have hS_card : S.card ≤ r - 3 := by
            have h1 : S.card + 1 = (insert k S).card := (Finset.card_insert_of_notMem hkS).symm
            have h2 : (insert k S).card ≤ Rem.card := Finset.card_le_card hS_sub
            omega
          let Cand : Finset (Fin r × Fin n) :=
            (B_clean ∩ multipartitePart r n k).filter fun w ↦ H_cd.Adj u w ∧ H_cd.Adj v w
          have hCand_card : N_cn ≤ Cand.card := hH_cn u huA v hvA huvL k hku hkv
          let Forb : Finset (Fin r × Fin n) :=
            Sat k ∪ D.crossNeighbors (multipartitePart r n k) u ∪
            D.crossNeighbors (multipartitePart r n k) v ∪
            S.biUnion fun k' ↦
              (Cand.filter fun w ↦ ¬ G_B.Adj (f k') w) ∪
              D.crossNeighbors (multipartitePart r n k) (f k')
          have hForb_card : Forb.card < Cand.card := by
            have hbi : (S.biUnion fun k' ↦
                (Cand.filter fun w ↦ ¬ G_B.Adj (f k') w) ∪
                D.crossNeighbors (multipartitePart r n k) (f k')).card ≤
                (r - 3) * (N_nn + D_cap) := by
              calc _ ≤ ∑ k' ∈ S, ((Cand.filter fun w ↦ ¬ G_B.Adj (f k') w) ∪
                    D.crossNeighbors (multipartitePart r n k) (f k')).card :=
                      Finset.card_biUnion_le
                _ ≤ ∑ _k' ∈ S, (N_nn + D_cap) := Finset.sum_le_sum fun k' hk' ↦ by
                    have hfk' := hf k' hk'
                    have hfk'B : f k' ∈ B_clean := (Finset.mem_inter.mp hfk'.1).1
                    have hfk'k : (f k').1 ≠ k := by
                      rw [mem_multipartitePart_iff.mp (Finset.mem_inter.mp hfk'.1).2]
                      exact fun h ↦ hkS (h ▸ hk')
                    have h1 : (Cand.filter fun w ↦ ¬ G_B.Adj (f k') w).card ≤ N_nn := by
                      have hfeq : Cand.filter (fun w ↦ ¬ G_B.Adj (f k') w) =
                          (B_clean ∩ multipartitePart r n k).filter
                            fun w ↦ H_cd.Adj u w ∧ H_cd.Adj v w ∧ ¬ G_B.Adj (f k') w := by
                        ext w; simp [Cand, and_assoc]
                      rw [hfeq]
                      exact hG_nn u huA v hvA huvL k hku hkv (f k') hfk'B hfk'k
                    have h2 :
                        (D.crossNeighbors (multipartitePart r n k) (f k')).card ≤ D_cap := by
                      rw [← crossDegree_def]; exact hD_degB (f k') hfk'B k
                    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
                _ = S.card * (N_nn + D_cap) := by simp
                _ ≤ (r - 3) * (N_nn + D_cap) := Nat.mul_le_mul_right _ hS_card
            have hDu : (D.crossNeighbors (multipartitePart r n k) u).card ≤ (r - 1) * Δ_L := by
              rw [← crossDegree_def]; exact hD_degA u huA k
            have hDv : (D.crossNeighbors (multipartitePart r n k) v).card ≤ (r - 1) * Δ_L := by
              rw [← crossDegree_def]; exact hD_degA v hvA k
            have hU1 := Finset.card_union_le
              (Sat k ∪ D.crossNeighbors (multipartitePart r n k) u ∪
                D.crossNeighbors (multipartitePart r n k) v)
              (S.biUnion fun k' ↦ (Cand.filter fun w ↦ ¬ G_B.Adj (f k') w) ∪
                D.crossNeighbors (multipartitePart r n k) (f k'))
            have hU2 := Finset.card_union_le
              (Sat k ∪ D.crossNeighbors (multipartitePart r n k) u)
              (D.crossNeighbors (multipartitePart r n k) v)
            have hU3 := Finset.card_union_le (Sat k)
              (D.crossNeighbors (multipartitePart r n k) u)
            have hSat := hSat_card k
            have h2mul : 2 * (r - 1) * Δ_L = (r - 1) * Δ_L + (r - 1) * Δ_L := by ring
            have hForb_le : Forb.card ≤ (Sat k).card + (r - 1) * Δ_L + (r - 1) * Δ_L +
                (r - 3) * (N_nn + D_cap) := by
              dsimp only [Forb]; omega
            omega
          have hne : (Cand \ Forb).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have hle : Cand.card ≤ Forb.card :=
              Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
            omega
          rcases hne with ⟨w, hw⟩
          rcases Finset.mem_sdiff.mp hw with ⟨hwC, hwF⟩
          rcases Finset.mem_filter.mp hwC with ⟨hwBP, huw, hvw⟩
          have hw_notSat : w ∉ Sat k := fun h ↦
            hwF (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
          have hw_notDu : ¬ D.Adj u w := fun h ↦
            hwF (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              ((mem_crossNeighbors_iff _ _ _ _).mpr ⟨(Finset.mem_inter.mp hwBP).2, h⟩))))
          have hw_notDv : ¬ D.Adj v w := fun h ↦
            hwF (Finset.mem_union_left _ (Finset.mem_union_right _
              ((mem_crossNeighbors_iff _ _ _ _).mpr ⟨(Finset.mem_inter.mp hwBP).2, h⟩)))
          have hw_cap : (E.filter fun e' ↦ w ∈ cl e').card < D_cap := by
            by_contra hge; push Not at hge
            exact hw_notSat (Finset.mem_filter.mpr ⟨hwBP, hge⟩)
          have hw_pair : ∀ k' ∈ S, G_B.Adj (f k') w ∧ ¬ D.Adj (f k') w := fun k' hk' ↦ by
            have hnot_bi : w ∉ (Cand.filter fun z ↦ ¬ G_B.Adj (f k') z) ∪
                D.crossNeighbors (multipartitePart r n k) (f k') := fun h ↦
              hwF (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k', hk', h⟩))
            constructor
            · by_contra hna
              exact hnot_bi (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hwBP, huw, hvw⟩, hna⟩))
            · intro hDadj
              exact hnot_bi (Finset.mem_union_right _
                ((mem_crossNeighbors_iff _ _ _ _).mpr ⟨(Finset.mem_inter.mp hwBP).2, hDadj⟩))
          refine ⟨Function.update f k w, ?_, ?_⟩
          · intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hjS
            · simp only [Function.update_self]
              exact ⟨hwBP, huw, hvw, hw_notDu, hw_notDv, hw_cap⟩
            · have hjk : j ≠ k := fun h ↦ hkS (h ▸ hjS)
              simp only [Function.update_of_ne hjk]
              exact hf j hjS
          · intro k₁ hk₁ k₂ hk₂ hne12
            rcases Finset.mem_insert.mp hk₁ with h1 | h1S <;>
              rcases Finset.mem_insert.mp hk₂ with h2 | h2S
            · exact (hne12 (h1.trans h2.symm)).elim
            · have h2k : k₂ ≠ k := fun h ↦ hkS (h ▸ h2S)
              rw [h1]
              simp only [Function.update_self, Function.update_of_ne h2k]
              exact ⟨(hw_pair k₂ h2S).1.symm, fun h ↦ (hw_pair k₂ h2S).2 h.symm⟩
            · have h1k : k₁ ≠ k := fun h ↦ hkS (h ▸ h1S)
              rw [h2]
              simp only [Function.update_self, Function.update_of_ne h1k]
              exact hw_pair k₁ h1S
            · have h1k : k₁ ≠ k := fun h ↦ hkS (h ▸ h1S)
              have h2k : k₂ ≠ k := fun h ↦ hkS (h ▸ h2S)
              simp only [Function.update_of_ne h1k, Function.update_of_ne h2k]
              exact hf_pair k₁ h1S k₂ h2S hne12
      obtain ⟨f, hf, hf_pair⟩ := hpick Rem subset_rfl
      let K_e : Finset (Fin r × Fin n) := {u, v} ∪ Rem.image f
      have hK_part : ∀ k : Fin r, (K_e ∩ multipartitePart r n k).card = 1 := fun k ↦ by
        by_cases hku : k = u.1
        · subst hku
          have hEq : K_e ∩ multipartitePart r n u.1 = {u} := by
            ext x
            simp only [K_e, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton, Finset.mem_image, mem_multipartitePart_iff]
            constructor
            · rintro ⟨(rfl | rfl) | ⟨j, hjRem, rfl⟩, hxf⟩
              · rfl
              · exact (huv_fst hxf.symm).elim
              · have hju : j ≠ u.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hjRem).2).1
                have hfj : (f j).1 = j :=
                  mem_multipartitePart_iff.mp (Finset.mem_inter.mp (hf j hjRem).1).2
                exact (hju (hfj.symm.trans hxf)).elim
            · rintro rfl; exact ⟨Or.inl (Or.inl rfl), rfl⟩
          rw [hEq, Finset.card_singleton]
        · by_cases hkv : k = v.1
          · subst hkv
            have hEq : K_e ∩ multipartitePart r n v.1 = {v} := by
              ext x
              simp only [K_e, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
                Finset.mem_singleton, Finset.mem_image, mem_multipartitePart_iff]
              constructor
              · rintro ⟨(rfl | rfl) | ⟨j, hjRem, rfl⟩, hxf⟩
                · exact (huv_fst hxf).elim
                · rfl
                · have hjv : j ≠ v.1 := (Finset.mem_erase.mp hjRem).1
                  have hfj : (f j).1 = j :=
                    mem_multipartitePart_iff.mp (Finset.mem_inter.mp (hf j hjRem).1).2
                  exact (hjv (hfj.symm.trans hxf)).elim
              · rintro rfl; exact ⟨Or.inl (Or.inr rfl), rfl⟩
            rw [hEq, Finset.card_singleton]
          · have hkRem : k ∈ Rem :=
              Finset.mem_erase.mpr ⟨hkv, Finset.mem_erase.mpr ⟨hku, Finset.mem_univ _⟩⟩
            have hEq : K_e ∩ multipartitePart r n k = {f k} := by
              ext x
              simp only [K_e, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
                Finset.mem_singleton, Finset.mem_image, mem_multipartitePart_iff]
              constructor
              · rintro ⟨(rfl | rfl) | ⟨j, hjRem, rfl⟩, hxf⟩
                · exact (hku hxf.symm).elim
                · exact (hkv hxf.symm).elim
                · have hfj : (f j).1 = j :=
                    mem_multipartitePart_iff.mp (Finset.mem_inter.mp (hf j hjRem).1).2
                  rw [hfj.symm.trans hxf]
              · rintro rfl
                exact ⟨Or.inr ⟨k, hkRem, rfl⟩,
                  mem_multipartitePart_iff.mp (Finset.mem_inter.mp (hf k hkRem).1).2⟩
            rw [hEq, Finset.card_singleton]
      have hK_card : K_e.card = r := by
        have hcov : K_e = Finset.univ.biUnion fun k : Fin r ↦ K_e ∩ multipartitePart r n k := by
          ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter,
            mem_multipartitePart_iff, true_and]
          exact ⟨fun hx ↦ ⟨x.1, hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
        rw [hcov, Finset.card_biUnion]
        · simp [hK_part]
        · intro k₁ _ k₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact hne ((mem_multipartitePart_iff.mp (Finset.mem_inter.mp hx1).2).symm.trans
            (mem_multipartitePart_iff.mp (Finset.mem_inter.mp hx2).2))
      have hK_le : cliqueGraph K_e ≤ L ⊔ H_cd ⊔ G_B := by
        intro a b ⟨hab, ha, hb⟩
        simp only [K_e, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image] at ha hb
        rcases ha with (rfl | rfl) | ⟨k₁, hk₁, rfl⟩ <;>
          rcases hb with (rfl | rfl) | ⟨k₂, hk₂, rfl⟩
        · exact (hab rfl).elim
        · exact Or.inl (Or.inl huvL)
        · exact Or.inl (Or.inr (hf k₂ hk₂).2.1)
        · exact Or.inl (Or.inl huvL.symm)
        · exact (hab rfl).elim
        · exact Or.inl (Or.inr (hf k₂ hk₂).2.2.1)
        · exact Or.inl (Or.inr (hf k₁ hk₁).2.1.symm)
        · exact Or.inl (Or.inr (hf k₁ hk₁).2.2.1.symm)
        · have hne12 : k₁ ≠ k₂ := fun h ↦ hab (by rw [h])
          exact Or.inr (hf_pair k₁ hk₁ k₂ hk₂ hne12).1
      have hD_not_uv : ¬ D.Adj u v := by
        intro hDuv
        rcases (finsetSup_adj _ _ _ _).mp hDuv with ⟨e', he'E, ⟨_, hucl, hvcl⟩⟩
        have hu' : u ∈ e' := (hA_cl_iff u huA e' he'E).mp hucl
        have hv' : v ∈ e' := (hA_cl_iff v hvA e' he'E).mp hvcl
        have heq : e' = s(u, v) := by
          induction e' with | _ x y =>
          rcases Sym2.mem_iff.mp hu' with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hv' with rfl | rfl
          · exact (huv_ne rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (huv_ne rfl).elim
        exact heE (heq ▸ he'E)
      have hK_disj : Disjoint (cliqueGraph K_e) D := by
        rw [disjoint_iff_not_adj]
        intro a b ⟨⟨hab, ha, hb⟩, hDab⟩
        simp only [K_e, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image] at ha hb
        rcases ha with (rfl | rfl) | ⟨k₁, hk₁, rfl⟩ <;>
          rcases hb with (rfl | rfl) | ⟨k₂, hk₂, rfl⟩
        · exact hab rfl
        · exact hD_not_uv hDab
        · exact (hf k₂ hk₂).2.2.2.1 hDab
        · exact hD_not_uv hDab.symm
        · exact hab rfl
        · exact (hf k₂ hk₂).2.2.2.2.1 hDab
        · exact (hf k₁ hk₁).2.2.2.1 hDab.symm
        · exact (hf k₁ hk₁).2.2.2.2.1 hDab.symm
        · have hne12 : k₁ ≠ k₂ := fun h ↦ hab (by rw [h])
          exact (hf_pair k₁ hk₁ k₂ hk₂ hne12).2 hDab
      let cl' := Function.update cl s(u, v) K_e
      refine ⟨cl', ?_, ?_, ?_⟩
      · intro e' he'
        rcases Finset.mem_insert.mp he' with rfl | he'E
        · refine ⟨by simpa [cl'] using hK_card, fun k ↦ by simpa [cl'] using hK_part k,
            by simpa [cl'] using hK_le, ?_, ?_⟩
          · intro a ha
            simp only [cl', Function.update_self, K_e, Finset.mem_union,
              Finset.mem_insert, Finset.mem_singleton]
            rcases Sym2.mem_iff.mp ha with rfl | rfl
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr rfl)
          · intro a ha
            simp only [cl', Function.update_self, K_e, Finset.mem_union,
              Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at ha
            rcases ha with (rfl | rfl) | ⟨k, hk, rfl⟩
            · exact Or.inl (Sym2.mem_mk_left _ _)
            · exact Or.inl (Sym2.mem_mk_right _ _)
            · exact Or.inr (Finset.mem_inter.mp (hf k hk).1).1
        · have hne' : e' ≠ s(u, v) := fun h ↦ heE (h ▸ he'E)
          simpa [cl', hne'] using hcl e' he'E
      · intro e₁ he₁ e₂ he₂ hne12
        rcases Finset.mem_insert.mp he₁ with rfl | h1E <;>
          rcases Finset.mem_insert.mp he₂ with rfl | h2E
        · exact (hne12 rfl).elim
        · have h2ne : e₂ ≠ s(u, v) := hne12.symm
          simp only [cl', Function.update_self, Function.update_of_ne h2ne]
          exact hK_disj.mono_right (Finset.le_sup (f := fun e' ↦ cliqueGraph (cl e')) h2E)
        · have h1ne : e₁ ≠ s(u, v) := hne12
          simp only [cl', Function.update_self, Function.update_of_ne h1ne]
          exact (hK_disj.mono_right (Finset.le_sup (f := fun e' ↦ cliqueGraph (cl e')) h1E)).symm
        · have h1ne : e₁ ≠ s(u, v) := fun h ↦ heE (h ▸ h1E)
          have h2ne : e₂ ≠ s(u, v) := fun h ↦ heE (h ▸ h2E)
          simp only [cl', Function.update_of_ne h1ne, Function.update_of_ne h2ne]
          exact hdisj e₁ h1E e₂ h2E hne12
      · intro w hwB
        have hfilt : (insert s(u, v) E).filter (fun e' ↦ w ∈ cl' e') =
            (if w ∈ K_e then {s(u, v)} else ∅) ∪ E.filter (fun e' ↦ w ∈ cl e') := by
          ext e'
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
          constructor
          · rintro ⟨rfl | he'E, hw'⟩
            · simp only [cl', Function.update_self] at hw'
              exact Or.inl (by simp [hw'])
            · have hne' : e' ≠ s(u, v) := fun h ↦ heE (h ▸ he'E)
              simp only [cl', Function.update_of_ne hne'] at hw'
              exact Or.inr ⟨he'E, hw'⟩
          · rintro (h1 | ⟨he'E, hw'⟩)
            · split_ifs at h1 with hwK
              · rcases Finset.mem_singleton.mp h1 with rfl
                exact ⟨Or.inl rfl, by simpa [cl'] using hwK⟩
              · exact (Finset.notMem_empty _ h1).elim
            · have hne' : e' ≠ s(u, v) := fun h ↦ heE (h ▸ he'E)
              exact ⟨Or.inr he'E, by simpa [cl', hne'] using hw'⟩
        rw [hfilt]
        split_ifs with hwK
        · have hnot : s(u, v) ∉ E.filter (fun e' ↦ w ∈ cl e') := fun h ↦
            heE (Finset.mem_filter.mp h).1
          rw [Finset.singleton_union, Finset.card_insert_of_notMem hnot]
          simp only [K_e, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_image] at hwK
          rcases hwK with (rfl | rfl) | ⟨k, hk, rfl⟩
          · exact (Finset.disjoint_left.mp hdisj_AB huA hwB).elim
          · exact (Finset.disjoint_left.mp hdisj_AB hvA hwB).elim
          · exact Nat.succ_le_of_lt (hf k hk).2.2.2.2.2
        · rw [Finset.empty_union]; exact hcap w hwB
  obtain ⟨cl, hcl, hdisj, hcap⟩ := hind L.edgeFinset subset_rfl
  let D_A : SimpleGraph (Fin r × Fin n) := L.edgeFinset.sup fun e ↦ cliqueGraph (cl e)
  refine ⟨D_A, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.sup_le fun e he ↦ (hcl e he).2.2.1
  · intro u v huv
    exact (finsetSup_adj _ _ _ _).mpr ⟨s(u, v), mem_edgeFinset.mpr huv, L.ne_of_adj huv,
      (hcl _ (mem_edgeFinset.mpr huv)).2.2.2.1 u (Sym2.mem_mk_left _ _),
      (hcl _ (mem_edgeFinset.mpr huv)).2.2.2.1 v (Sym2.mem_mk_right _ _)⟩
  · refine hasPureCliqueDecomp_finsetSup L.edgeFinset (fun e ↦ cliqueGraph (cl e))
      (fun e he ↦ hasPureCliqueDecomp_cliqueGraph (hcl e he).1) ?_
    intro e₁ he₁ e₂ he₂ hne
    exact hdisj e₁ he₁ e₂ he₂ hne
  · intro u v huv
    have hle : (L ⊔ H_cd ⊔ G_B).Adj u v :=
      Finset.sup_le (fun e he ↦ (hcl e he).2.2.1) huv
    rcases hle with (hL | hH) | hG
    · exact ⟨Finset.mem_union_left _ (hL_supp u v hL).1,
        Finset.mem_union_left _ (hL_supp u v hL).2⟩
    · rcases hH_bip u v hH with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨Finset.mem_union_left _ h1, Finset.mem_union_right _ h2⟩
      · exact ⟨Finset.mem_union_right _ h1, Finset.mem_union_left _ h2⟩
    · exact ⟨Finset.mem_union_right _ (hG_supp u v hG).1,
        Finset.mem_union_right _ (hG_supp u v hG).2⟩
  · intro u huA v hvA
    constructor
    · intro huv
      rcases Finset.sup_le (fun e he ↦ (hcl e he).2.2.1) huv with (hL | hH) | hG
      · exact hL
      · rcases hH_bip u v hH with ⟨_, hvB⟩ | ⟨huB, _⟩
        · exact (Finset.disjoint_left.mp hdisj_AB hvA hvB).elim
        · exact (Finset.disjoint_left.mp hdisj_AB huA huB).elim
      · exact (Finset.disjoint_left.mp hdisj_AB huA (hG_supp u v hG).1).elim
    · intro huv
      exact (finsetSup_adj _ _ _ _).mpr ⟨s(u, v), mem_edgeFinset.mpr huv, L.ne_of_adj huv,
        (hcl _ (mem_edgeFinset.mpr huv)).2.2.2.1 u (Sym2.mem_mk_left _ _),
        (hcl _ (mem_edgeFinset.mpr huv)).2.2.2.1 v (Sym2.mem_mk_right _ _)⟩
  · intro _ x hxA j _
    have hsub_cn : D_A.crossNeighbors (B_clean ∩ multipartitePart r n j) x ⊆
        D_A.crossNeighbors (multipartitePart r n j) x := fun y hy ↦ by
      rcases (mem_crossNeighbors_iff _ _ _ _).mp hy with ⟨hyBP, hadj⟩
      exact (mem_crossNeighbors_iff _ _ _ _).mpr ⟨(Finset.mem_inter.mp hyBP).2, hadj⟩
    have hA_iff : ∀ e ∈ L.edgeFinset, x ∈ cl e ↔ x ∈ e := fun e he ↦
      ⟨fun hxcl ↦ (hcl e he).2.2.2.2 x hxcl |>.elim id
        fun hxB ↦ (Finset.disjoint_left.mp hdisj_AB hxA hxB).elim,
      (hcl e he).2.2.2.1 x⟩
    calc D_A.crossDegree (B_clean ∩ multipartitePart r n j) x
        ≤ D_A.crossDegree (multipartitePart r n j) x := by
          rw [crossDegree_def, crossDegree_def]; exact Finset.card_le_card hsub_cn
      _ ≤ (L.edgeFinset.filter fun e ↦ x ∈ cl e).card :=
          sup_cliqueGraph_crossDegree_le L.edgeFinset cl (fun e he ↦ (hcl e he).2.1) x j
      _ = (L.edgeFinset.filter fun e ↦ x ∈ e).card := by
          congr 1; ext e; simp only [Finset.mem_filter]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (hA_iff e h1).mp h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, (hA_iff e h1).mpr h2⟩⟩
      _ ≤ (r - 1) * Δ_L := card_incident_edges_le L hL_mp x (hL_deg x hxA) subset_rfl
  · intro _ w hwB j _
    exact (sup_cliqueGraph_crossDegree_le L.edgeFinset cl
      (fun e he ↦ (hcl e he).2.1) w j).trans (hcap w hwB)


end

end SimpleGraph
