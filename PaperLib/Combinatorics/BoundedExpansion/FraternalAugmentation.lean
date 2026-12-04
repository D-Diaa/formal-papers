module

public import PaperLib.Combinatorics.BoundedExpansion.PolynomialAugmentation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Complexity Bound and Transitive Fraternal Augmentations

This module establishes the polynomial complexity bound $\nabla_r^c(G) \le P_r(c, \nabla_r(G))$ on
`SimpleGraph` and develops `1`-transitive fraternal augmentations and `1`-indexed transitive
fraternal augmentation sequences on `Digraph`:

1. **Polynomial complexity bound and lexicographic product stability**:
   `SimpleGraph.exists_poly_gradWithComplexity_le` proves that for each radius `r : ℕ`, there exists
   a bivariate polynomial `P : MvPolynomial (Fin 2) ℝ` nonnegative and monotone on `ℝ_{\ge 0}^2`
   bounding `G.gradWithComplexity r c ≤ P(c, G.grad r)` for every finite graph `G` and every
   `c : ℕ`; `SimpleGraph.HasBoundedExpansion.classLexComplete` deduces stability of bounded
   expansion under lexicographic products with `completeGraph (Fin c)`.
2. **Transitive fraternal augmentations (`Digraph.IsOneTransFratAug`,
   `Digraph.IsTightOneTransFratAug`, `Digraph.IsTransFratAugSeq`)**:
   stability of `gradWithComplexity` under tight `1`-transitive fraternal augmentations
   (`Digraph.IsTightOneTransFratAug.gradWithComplexity_le`), polynomial indegree bounds along
   transitive fraternal augmentation sequences (`Digraph.exists_poly_transFratAugSeq`), and uniform
   indegree bounds on classes with bounded expansion
   (`SimpleGraph.HasBoundedExpansion.exists_transFratAugSeq`).

## Main declarations

- `SimpleGraph.exists_poly_gradWithComplexity_le`,
  `SimpleGraph.HasBoundedExpansion.classLexComplete`
- `Digraph.IsOneTransFratAug`, `Digraph.IsTightOneTransFratAug`,
  `Digraph.IsTransFratAugSeq`, `Digraph.IsTightTransFratAugSeq`
- `Digraph.IsTightOneTransFratAug.gradWithComplexity_le`,
  `Digraph.exists_poly_gradWithComplexity_le_of_isTightOneTransFratAug`,
  `Digraph.exists_poly_transFratAugSeq`,
  `SimpleGraph.HasBoundedExpansion.exists_transFratAugSeq`
-/

@[expose] public section

open Finset Function Relation

namespace SimpleGraph

private lemma walk_unsnoc_aux {W : Type*} {H : SimpleGraph W} {u x : W} {m : ℕ}
    (w : H.Walk u x) (hw : w.length = m + 1) :
    ∃ (y : W) (w' : H.Walk u y), H.Adj y x ∧ w'.length = m := by
  induction w generalizing m with
  | nil => simp at hw
  | @cons a b c hadj w_rest ih =>
    cases w_rest with
    | nil =>
      simp only [Walk.length_cons, Walk.length_nil, zero_add] at hw
      have hm0 : m = 0 := by omega
      subst hm0
      exact ⟨a, Walk.nil, hadj, rfl⟩
    | @cons _ d _ hadj₂ w_tail =>
      have hlen : (Walk.cons hadj₂ w_tail).length = m := by
        simpa [Walk.length_cons] using hw
      cases m with
      | zero => simp [Walk.length_cons] at hlen
      | succ m' =>
        obtain ⟨y, w', hyx, hw'⟩ := ih hlen
        exact ⟨y, Walk.cons hadj w', hyx, by simp [hw']⟩

private lemma eval_compPair_aux (P Q₀ Q₁ : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    MvPolynomial.eval ![x, y] (MvPolynomial.eval₂ MvPolynomial.C ![Q₀, Q₁] P) =
      MvPolynomial.eval ![MvPolynomial.eval ![x, y] Q₀, MvPolynomial.eval ![x, y] Q₁] P := by
  rw [MvPolynomial.eval_eval₂]
  have hcomp : (MvPolynomial.eval ![x, y]).comp MvPolynomial.C = RingHom.id ℝ := by
    ext c; exact MvPolynomial.eval_C c
  have hfun : (fun i : Fin 2 ↦ MvPolynomial.eval ![x, y] (![Q₀, Q₁] i)) =
      ![MvPolynomial.eval ![x, y] Q₀, MvPolynomial.eval ![x, y] Q₁] := by
    ext i; fin_cases i <;> rfl
  rw [hcomp, hfun]
  rfl

private lemma exists_dirPath_of_parent_step {V : Type*} {p r : ℕ}
    {P_fam : Fin p → Set V} (rc : ∀ i : Fin p, P_fam i)
    (dist_fn : ∀ i : Fin p, P_fam i → ℕ)
    (hdist_zero : ∀ i x, dist_fn i x = 0 → x = rc i)
    (hdist_le : ∀ i x, dist_fn i x ≤ r)
    (par : ∀ (i : Fin p) (x : P_fam i), x ≠ rc i → P_fam i)
    (hpar_lt : ∀ i x (hne : x ≠ rc i), dist_fn i (par i x hne) < dist_fn i x)
    {D : Digraph V}
    (hpar_adj : ∀ i x (hne : x ≠ rc i), D.Adj (par i x hne).1 x.1) :
    ∀ (i : Fin p) (x : P_fam i),
      ∃ (ℓ : ℕ) (Q : Fin (ℓ + 1) → V), ℓ ≤ r ∧ D.IsDirPath Q ∧
        Q 0 = (rc i).1 ∧ Q (Fin.last ℓ) = x.1 ∧ ∀ t : Fin (ℓ + 1), Q t ∈ P_fam i := by
  classical
  have hdir_ball : ∀ (i : Fin p) (k : ℕ) (x : P_fam i), dist_fn i x ≤ k →
      ∃ (ℓ : ℕ) (Q : Fin (ℓ + 1) → V), ℓ ≤ k ∧ D.IsDirPath Q ∧
        Q 0 = (rc i).1 ∧ Q (Fin.last ℓ) = x.1 ∧ ∀ t : Fin (ℓ + 1), Q t ∈ P_fam i := by
    intro i k
    induction k with
    | zero =>
      intro x hlen0
      have hx_eq : x = rc i := hdist_zero i x (Nat.eq_zero_of_le_zero hlen0)
      subst hx_eq
      refine ⟨0, fun _ ↦ (rc i).1, le_rfl, ?_, rfl, rfl, fun _ ↦ (rc i).2⟩
      rw [D.isDirPath_def]
      exact ⟨fun a b _ ↦ Fin.ext (by omega), fun a ↦ a.elim0⟩
    | succ k ih =>
      intro x hlen_succ
      by_cases hne : x = rc i
      · subst hne
        refine ⟨0, fun _ ↦ (rc i).1, Nat.zero_le _, ?_, rfl, rfl, fun _ ↦ (rc i).2⟩
        rw [D.isDirPath_def]
        exact ⟨fun a b _ ↦ Fin.ext (by omega), fun a ↦ a.elim0⟩
      · have hlt := hpar_lt i x hne
        obtain ⟨ℓ, Q, hℓk, hQ_path, hQ0, hQlast, hQmem⟩ := ih (par i x hne) (by omega)
        by_cases hx_on : ∃ t : Fin (ℓ + 1), Q t = x.1
        · obtain ⟨t, ht⟩ := hx_on
          let Q' : Fin (t.1 + 1) → V :=
            fun s ↦ Q (Fin.castLE (Nat.add_le_add_right (Nat.le_of_lt_succ t.isLt) 1) s)
          have hQ'_path : D.IsDirPath Q' := hQ_path.prefix (Nat.le_of_lt_succ t.isLt)
          have hlast' : Q' (Fin.last t.1) = x.1 := by
            have hcast : Fin.castLE
                (Nat.add_le_add_right (Nat.le_of_lt_succ t.isLt) 1) (Fin.last t.1) = t := by
              ext; rfl
            dsimp only [Q']; rw [hcast, ht]
          exact ⟨t.1, Q', (Nat.le_of_lt_succ t.isLt).trans (hℓk.trans (Nat.le_succ k)),
            hQ'_path, hQ0, hlast', fun _ ↦ hQmem _⟩
        · push Not at hx_on
          let Q' : Fin (ℓ + 1 + 1) → V := fun s ↦
            if hs : s.1 < ℓ + 1 then Q ⟨s.1, hs⟩ else x.1
          have hQ_unpack := (D.isDirPath_def Q) ▸ hQ_path
          have hQ'_path : D.IsDirPath Q' := by
            rw [D.isDirPath_def]
            refine ⟨fun s₁ s₂ hs_eq ↦ ?_, fun s ↦ ?_⟩
            · by_cases h1 : s₁.1 < ℓ + 1 <;> by_cases h2 : s₂.1 < ℓ + 1
              · simp only [Q', h1, h2, ↓reduceDIte] at hs_eq
                exact Fin.ext (Fin.mk.inj_iff.mp (hQ_unpack.1 hs_eq))
              · simp only [Q', h1, h2, ↓reduceDIte] at hs_eq
                exact (hx_on ⟨s₁.1, h1⟩ hs_eq).elim
              · simp only [Q', h1, h2, ↓reduceDIte] at hs_eq
                exact (hx_on ⟨s₂.1, h2⟩ hs_eq.symm).elim
              · exact Fin.ext (by omega)
            · by_cases hs : s.1 < ℓ
              · have hc : s.castSucc.1 < ℓ + 1 := by simp only [Fin.val_castSucc]; omega
                have hsu : s.succ.1 < ℓ + 1 := by simp only [Fin.val_succ]; omega
                simp only [Q', hc, hsu, ↓reduceDIte]
                exact hQ_unpack.2 ⟨s.1, hs⟩
              · have hs_eq : s.1 = ℓ := by omega
                have hc : s.castSucc.1 < ℓ + 1 := by simp only [Fin.val_castSucc]; omega
                have hsu : ¬ (s.succ.1 < ℓ + 1) := by simp only [Fin.val_succ]; omega
                simp only [Q', hc, hsu, ↓reduceDIte]
                have hlast_eq : (⟨s.castSucc.1, hc⟩ : Fin (ℓ + 1)) = Fin.last ℓ := Fin.ext hs_eq
                rw [hlast_eq, hQlast]
                exact hpar_adj i x hne
          have hQ'0 : Q' 0 = (rc i).1 := by
            have h0 : (0 : Fin (ℓ + 1 + 1)).1 < ℓ + 1 := by simp
            simp only [Q', h0, ↓reduceDIte]; exact hQ0
          have hQ'last : Q' (Fin.last (ℓ + 1)) = x.1 := by
            have hnl : ¬ ((Fin.last (ℓ + 1)).1 < ℓ + 1) := by simp
            simp only [Q', hnl, ↓reduceDIte]
          refine ⟨ℓ + 1, Q', Nat.add_le_add_right hℓk 1, hQ'_path, hQ'0, hQ'last, fun s ↦ ?_⟩
          by_cases hs : s.1 < ℓ + 1
          · simp only [Q', hs, ↓reduceDIte]; exact hQmem _
          · simp only [Q', hs, ↓reduceDIte]; exact x.2
  exact fun i x ↦ hdir_ball i r x (hdist_le i x)

private lemma exists_bfs_orientation_and_paths {V : Type*} [Fintype V] {G : SimpleGraph V}
    {r c p : ℕ} {P_fam : Fin p → Set V} (hconn : ∀ i, (G.induce (P_fam i)).Connected)
    (hrad : ∀ i, (G.induce (P_fam i)).radius ≤ (r : ℕ∞))
    (hcomp : ∀ v : V, {i : Fin p | v ∈ P_fam i}.ncard ≤ c) :
    ∃ (rc : ∀ i : Fin p, P_fam i) (D₀ D : Digraph V),
      D₀.IsOrientationOf G ∧ D₀ ≤ D ∧ D.IsLoopless ∧ D.toSimpleGraphInclusive = G ∧
      (D.maxInDegree : ℝ) ≤ (c : ℝ) + G.grad r + 1 ∧
      ∀ (i : Fin p) (x : P_fam i),
        ∃ (ℓ : ℕ) (Q : Fin (ℓ + 1) → V), ℓ ≤ r ∧ D.IsDirPath Q ∧
          Q 0 = (rc i).1 ∧ Q (Fin.last ℓ) = x.1 ∧ ∀ t : Fin (ℓ + 1), Q t ∈ P_fam i := by
  classical
  have hex_rc : ∀ i : Fin p, ∃ u : P_fam i, (G.induce (P_fam i)).eccent u ≤ (r : ℕ∞) := by
    intro i
    have : Nonempty (P_fam i) := (hconn i).nonempty
    obtain ⟨u, hu⟩ := (G.induce (P_fam i)).exists_eccent_eq_radius
    exact ⟨u, hu.trans_le (hrad i)⟩
  let rc : ∀ i : Fin p, P_fam i := fun i ↦ Classical.choose (hex_rc i)
  have hrc_ecc : ∀ i : Fin p, (G.induce (P_fam i)).eccent (rc i) ≤ (r : ℕ∞) :=
    fun i ↦ Classical.choose_spec (hex_rc i)
  -- Shortest walk length and parent in each ball P_fam i
  have hex_walk : ∀ (i : Fin p) (x : P_fam i),
      ∃ w : (G.induce (P_fam i)).Walk (rc i) x,
        (w.length : ℕ∞) = (G.induce (P_fam i)).edist (rc i) x ∧ w.length ≤ r := by
    intro i x
    obtain ⟨w, hw⟩ := ((hconn i) (rc i) x).exists_walk_length_eq_edist
    have hed : (G.induce (P_fam i)).edist (rc i) x ≤ (r : ℕ∞) :=
      ((SimpleGraph.eccent_le_iff _ _).mp (hrc_ecc i)) x
    exact ⟨w, hw, Nat.cast_le.mp (hw.trans_le hed)⟩
  let w_opt (i : Fin p) (x : P_fam i) := Classical.choose (hex_walk i x)
  have hw_opt (i : Fin p) (x : P_fam i) := Classical.choose_spec (hex_walk i x)
  have hex_par : ∀ (i : Fin p) (x : P_fam i), x ≠ rc i →
      ∃ y : P_fam i, (G.induce (P_fam i)).Adj y x ∧
        (w_opt i y).length < (w_opt i x).length := by
    intro i x hne
    have hlen_pos : 0 < (w_opt i x).length := by
      by_contra h0
      have hz : (w_opt i x).length = 0 := by omega
      exact hne ((Walk.eq_of_length_eq_zero hz).symm)
    obtain ⟨y, w', hyx, hw'⟩ :=
      walk_unsnoc_aux (w_opt i x) (m := (w_opt i x).length - 1) (by omega)
    have hed_le : (G.induce (P_fam i)).edist (rc i) y ≤ (w'.length : ℕ∞) :=
      (G.induce (P_fam i)).edist_le w'
    have hwy_le : (w_opt i y).length ≤ w'.length := by
      exact Nat.cast_le.mp (((hw_opt i y).1).trans_le hed_le)
    exact ⟨y, hyx, by omega⟩
  let par (i : Fin p) (x : P_fam i) (hne : x ≠ rc i) : P_fam i :=
    Classical.choose (hex_par i x hne)
  have hpar_spec (i : Fin p) (x : P_fam i) (hne : x ≠ rc i) :=
    Classical.choose_spec (hex_par i x hne)
  -- Orient G via Hakimi and add shortest-path tree parent arcs
  obtain ⟨D₀, hD₀_orient, hD₀_deg⟩ :=
    (G.exists_isOrientationOf_maxInDegree_le_iff_grad_zero_le ⌈G.grad 0⌉₊).mpr
      (Nat.le_ceil (G.grad 0))
  let E_bfs : Digraph V :=
    ⟨fun u v ↦ ∃ (i : Fin p) (x : P_fam i) (hne : x ≠ rc i),
      (par i x hne).1 = u ∧ x.1 = v⟩
  let D : Digraph V := D₀ ⊔ E_bfs
  have hD_sub_G : ∀ {u v : V}, D.Adj u v → G.Adj u v := by
    rintro u v (h0 | ⟨i, x, hne, rfl, rfl⟩)
    · rw [← hD₀_orient.2]
      exact ⟨hD₀_orient.1.isLoopless.ne_of_adj h0, .inl h0⟩
    · exact induce_adj.mp (hpar_spec i x hne).1
  have hD_loopless : D.IsLoopless := fun v hv ↦ G.ne_of_adj (hD_sub_G hv) rfl
  have hD_undir : D.toSimpleGraphInclusive = G := by
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, fromRel_adj]
    refine ⟨fun ⟨_, hor⟩ ↦ hor.elim hD_sub_G fun hvu ↦ (hD_sub_G hvu).symm, fun huv ↦ ?_⟩
    refine ⟨G.ne_of_adj huv, ?_⟩
    rcases hD₀_orient.adj_or_adj_of_adj huv with h1 | h2
    · exact .inl (.inl h1)
    · exact .inr (.inl h2)
  have hE_deg : E_bfs.maxInDegree ≤ c := by
    rw [Digraph.maxInDegree_le_iff]
    intro v
    rw [E_bfs.inDegree_eq_ncard]
    let Fib : Set (Fin p) := {i : Fin p | v ∈ P_fam i}
    let f_par : Fib → V := fun ⟨i, hv⟩ ↦
      if hne : (⟨v, hv⟩ : P_fam i) ≠ rc i then (par i ⟨v, hv⟩ hne).1 else v
    have hsub_in : E_bfs.inNeighborSet v ⊆ f_par '' Set.univ := by
      rintro u ⟨i, ⟨x_val, hx_mem⟩, hne, rfl, rfl⟩
      refine ⟨⟨i, hx_mem⟩, Set.mem_univ _, ?_⟩
      dsimp only [f_par]
      split_ifs with hif
      · rfl
      · exact (hif hne).elim
    calc (E_bfs.inNeighborSet v).ncard
        ≤ (f_par '' Set.univ).ncard := Set.ncard_le_ncard hsub_in (Set.toFinite _)
      _ ≤ (Set.univ : Set Fib).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = Fib.ncard := by rw [Set.ncard_univ, Nat.card_coe_set_eq]
      _ ≤ c := hcomp v
  have hD_deg : (D.maxInDegree : ℝ) ≤ (c : ℝ) + G.grad r + 1 := by
    have hnat : D.maxInDegree ≤ ⌈G.grad 0⌉₊ + c := by
      rw [Digraph.maxInDegree_le_iff]
      intro v
      rw [D.inDegree_eq_ncard]
      have hsub : D.inNeighborSet v ⊆ D₀.inNeighborSet v ∪ E_bfs.inNeighborSet v :=
        fun _ hu ↦ hu
      calc (D.inNeighborSet v).ncard
          ≤ (D₀.inNeighborSet v ∪ E_bfs.inNeighborSet v).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ (D₀.inNeighborSet v).ncard + (E_bfs.inNeighborSet v).ncard :=
            Set.ncard_union_le _ _
        _ = D₀.inDegree v + E_bfs.inDegree v := by
            rw [D₀.inDegree_eq_ncard, E_bfs.inDegree_eq_ncard]
        _ ≤ D₀.maxInDegree + E_bfs.maxInDegree :=
            Nat.add_le_add (D₀.inDegree_le_maxInDegree v) (E_bfs.inDegree_le_maxInDegree v)
        _ ≤ ⌈G.grad 0⌉₊ + c := Nat.add_le_add hD₀_deg hE_deg
    have hceil : (⌈G.grad 0⌉₊ : ℝ) ≤ G.grad r + 1 := by
      linarith [Nat.ceil_lt_add_one (G.grad_nonneg 0), G.grad_mono_rank (Nat.zero_le r)]
    have hcast : (D.maxInDegree : ℝ) ≤ (⌈G.grad 0⌉₊ : ℝ) + (c : ℝ) := by exact_mod_cast hnat
    linarith
  refine ⟨rc, D₀, D, hD₀_orient, fun _ _ h ↦ .inl h, hD_loopless, hD_undir, hD_deg, ?_⟩
  exact exists_dirPath_of_parent_step rc (fun i x ↦ (w_opt i x).length)
    (fun i x hz ↦ (Walk.eq_of_length_eq_zero hz).symm)
    (fun i x ↦ (hw_opt i x).2) par (fun i x hne ↦ (hpar_spec i x hne).2)
    (fun i x hne ↦ .inr ⟨i, x, hne, rfl, rfl⟩)

private lemma ballQuotient_edgeSet_ncard_le_of_abAug {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c p : ℕ} {P_fam : Fin p → Set V}
    (hcomp : ∀ v : V, {i : Fin p | v ∈ P_fam i}.ncard ≤ c)
    (rc : ∀ i : Fin p, P_fam i) (Λ : Digraph V)
    (hquot_arc : ∀ {i j : Fin p}, (G.ballQuotient P_fam).Adj i j → (rc i).1 ≠ (rc j).1 →
      Λ.Adj (rc i).1 (rc j).1 ∨ Λ.Adj (rc j).1 (rc i).1) :
    (G.ballQuotient P_fam).edgeSet.ncard ≤ p * c + p * (Λ.maxInDegree * c) := by
  classical
  -- Count edges of Q := G.ballQuotient P_fam via ordered pairs in Fin p × Fin p
  let Q := G.ballQuotient P_fam
  have hedge_witness : ∀ e : Q.edgeSet, ∃ ij : Fin p × Fin p,
      e.1 = s(ij.1, ij.2) ∧ ((rc ij.1).1 = (rc ij.2).1 ∨ Λ.Adj (rc ij.1).1 (rc ij.2).1) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ i j =>
      have hadj : Q.Adj i j := Q.mem_edgeSet.mp he
      by_cases hsame : (rc i).1 = (rc j).1
      · exact ⟨(i, j), rfl, .inl hsame⟩
      · rcases hquot_arc hadj hsame with h12 | h21
        · exact ⟨(i, j), rfl, .inr h12⟩
        · exact ⟨(j, i), Sym2.eq_swap, .inr h21⟩
  let pairOf (e : Q.edgeSet) : Fin p × Fin p := Classical.choose (hedge_witness e)
  have hpair_spec (e : Q.edgeSet) := Classical.choose_spec (hedge_witness e)
  have hpair_inj : Function.Injective pairOf := by
    intro e₁ e₂ heq
    apply Subtype.ext
    have h1 : e₁.1 = s((pairOf e₁).1, (pairOf e₁).2) := (hpair_spec e₁).1
    have h2 : e₂.1 = s((pairOf e₂).1, (pairOf e₂).2) := (hpair_spec e₂).1
    rw [h1, h2, heq]
  let fibFin (v : V) : Finset (Fin p) := Finset.univ.filter fun i : Fin p ↦ (rc i).1 = v
  have hfib_card : ∀ v : V, (fibFin v).card ≤ c := by
    intro v
    have hsub : (fibFin v : Set (Fin p)) ⊆ {i : Fin p | v ∈ P_fam i} := by
      intro i hi
      have heq : (rc i).1 = v := (Finset.mem_filter.mp hi).2
      exact heq ▸ (rc i).2
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hcomp v)
  let S_same : Finset (Fin p × Fin p) :=
    Finset.univ.biUnion fun j : Fin p ↦ (fibFin (rc j).1).map
      ⟨fun i ↦ (i, j), fun a b h ↦ (Prod.mk.inj h).1⟩
  let inΛ (v : V) : Finset V := Finset.univ.filter fun u : V ↦ Λ.Adj u v
  have hinΛ_card : ∀ v : V, (inΛ v).card ≤ Λ.maxInDegree := by
    intro v
    have hset : (inΛ v : Set V) = Λ.inNeighborSet v := by
      ext u; simp [inΛ, Digraph.mem_inNeighborSet_iff]
    rw [← Set.ncard_coe_finset, hset, ← Λ.inDegree_eq_ncard]
    exact Λ.inDegree_le_maxInDegree v
  let S_aug : Finset (Fin p × Fin p) :=
    Finset.univ.biUnion fun j : Fin p ↦
      (inΛ (rc j).1).biUnion fun u : V ↦
        (fibFin u).map ⟨fun i ↦ (i, j), fun a b h ↦ (Prod.mk.inj h).1⟩
  have himg_sub : Finset.univ.image pairOf ⊆ S_same ∪ S_aug := by
    intro ij hij
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hij
    rcases (hpair_spec e).2 with hsame | haug
    · refine Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨(pairOf e).2, Finset.mem_univ _, ?_⟩)
      exact Finset.mem_map.mpr ⟨(pairOf e).1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame⟩, rfl⟩
    · refine Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨(pairOf e).2, Finset.mem_univ _, ?_⟩)
      refine Finset.mem_biUnion.mpr ⟨(rc (pairOf e).1).1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, haug⟩, ?_⟩
      exact Finset.mem_map.mpr ⟨(pairOf e).1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  have hsame_card : S_same.card ≤ p * c := by
    calc S_same.card
        ≤ ∑ j : Fin p, ((fibFin (rc j).1).map
            ⟨fun i ↦ (i, j), fun a b h ↦ (Prod.mk.inj h).1⟩).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin p, c := Finset.sum_le_sum fun j _ ↦ by
          rw [Finset.card_map]; exact hfib_card (rc j).1
      _ = p * c := by simp [Finset.sum_const, Finset.card_univ]
  have haug_card : S_aug.card ≤ p * (Λ.maxInDegree * c) := by
    calc S_aug.card
        ≤ ∑ j : Fin p, ((inΛ (rc j).1).biUnion fun u : V ↦
            (fibFin u).map ⟨fun i ↦ (i, j), fun a b h ↦ (Prod.mk.inj h).1⟩).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin p, Λ.maxInDegree * c := Finset.sum_le_sum fun j _ ↦ by
          calc ((inΛ (rc j).1).biUnion fun u : V ↦
                  (fibFin u).map ⟨fun i ↦ (i, j), fun a b h ↦ (Prod.mk.inj h).1⟩).card
              ≤ ∑ u ∈ inΛ (rc j).1, ((fibFin u).map
                  ⟨fun i ↦ (i, j), fun a b h ↦ (Prod.mk.inj h).1⟩).card := Finset.card_biUnion_le
            _ ≤ ∑ _u ∈ inΛ (rc j).1, c := Finset.sum_le_sum fun u _ ↦ by
                rw [Finset.card_map]; exact hfib_card u
            _ = (inΛ (rc j).1).card * c := by simp [Finset.sum_const]
            _ ≤ Λ.maxInDegree * c := Nat.mul_le_mul_right c (hinΛ_card (rc j).1)
      _ = p * (Λ.maxInDegree * c) := by simp [Finset.sum_const, Finset.card_univ]
  have hedge_nat : Q.edgeSet.ncard ≤ p * c + p * (Λ.maxInDegree * c) := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Finset.card_univ,
      ← Finset.card_image_of_injective _ hpair_inj]
    exact (Finset.card_le_card himg_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hsame_card haug_card))
  exact hedge_nat

private lemma isABReachable_of_disjoint_ball_edge {V : Type*} {D : Digraph V} {r p : ℕ}
    {P_fam : Fin p → Set V} {rc : ∀ i : Fin p, P_fam i}
    (hdir_path : ∀ (i : Fin p) (x : P_fam i),
      ∃ (ℓ : ℕ) (Q : Fin (ℓ + 1) → V), ℓ ≤ r ∧ D.IsDirPath Q ∧
        Q 0 = (rc i).1 ∧ Q (Fin.last ℓ) = x.1 ∧ ∀ t : Fin (ℓ + 1), Q t ∈ P_fam i)
    {a b : Fin p} {xa ya : V} (hne_ab : (rc a).1 ≠ (rc b).1)
    (hdisj : ∀ z, z ∈ P_fam a → z ∉ P_fam b)
    (hxa : xa ∈ P_fam a) (hya : ya ∈ P_fam b) (hadj_D : D.Adj xa ya) :
    D.IsABReachable (r + 1) r (rc a).1 (rc b).1 := by
  classical
  obtain ⟨ℓ₁, Q₁, hℓ₁, hQ₁, hQ₁0, hQ₁last, hQ₁mem⟩ := hdir_path a ⟨xa, hxa⟩
  obtain ⟨ℓ₂, Q₂, hℓ₂, hQ₂, hQ₂0, hQ₂last, -⟩ := hdir_path b ⟨ya, hya⟩
  let Q₁' : Fin (ℓ₁ + 1 + 1) → V := fun s ↦ if hs : s.1 < ℓ₁ + 1 then Q₁ ⟨s.1, hs⟩ else ya
  have hQ₁_un := (D.isDirPath_def Q₁) ▸ hQ₁
  have hQ₁'_path : D.IsDirPath Q₁' := by
    rw [D.isDirPath_def]
    refine ⟨fun s₁ s₂ h_eq ↦ ?_, fun s ↦ ?_⟩
    · by_cases h1 : s₁.1 < ℓ₁ + 1 <;> by_cases h2 : s₂.1 < ℓ₁ + 1
      · simp only [Q₁', h1, h2, ↓reduceDIte] at h_eq
        exact Fin.ext (Fin.mk.inj_iff.mp (hQ₁_un.1 h_eq))
      · simp only [Q₁', h1, h2, ↓reduceDIte] at h_eq
        exact (hdisj _ (hQ₁mem ⟨s₁.1, h1⟩) (h_eq ▸ hya)).elim
      · simp only [Q₁', h1, h2, ↓reduceDIte] at h_eq
        exact (hdisj _ (hQ₁mem ⟨s₂.1, h2⟩) (h_eq.symm ▸ hya)).elim
      · exact Fin.ext (by omega)
    · by_cases hs : s.1 < ℓ₁
      · have hc : s.castSucc.1 < ℓ₁ + 1 := by simp only [Fin.val_castSucc]; omega
        have hsu : s.succ.1 < ℓ₁ + 1 := by simp only [Fin.val_succ]; omega
        simp only [Q₁', hc, hsu, ↓reduceDIte]; exact hQ₁_un.2 ⟨s.1, hs⟩
      · have hs_eq : s.1 = ℓ₁ := by omega
        have hc : s.castSucc.1 < ℓ₁ + 1 := by simp only [Fin.val_castSucc]; omega
        have hsu : ¬ (s.succ.1 < ℓ₁ + 1) := by simp only [Fin.val_succ]; omega
        simp only [Q₁', hc, hsu, ↓reduceDIte]
        rw [show (⟨s.castSucc.1, hc⟩ : Fin (ℓ₁ + 1)) = Fin.last ℓ₁ from Fin.ext hs_eq, hQ₁last]
        exact hadj_D
  have hQ₁'0 : Q₁' 0 = (rc a).1 := by
    have h0 : (0 : Fin (ℓ₁ + 1 + 1)).1 < ℓ₁ + 1 := by simp
    simp only [Q₁', h0, ↓reduceDIte]; exact hQ₁0
  have hQ₁'last : Q₁' (Fin.last (ℓ₁ + 1)) = ya := by
    have hnl : ¬ ((Fin.last (ℓ₁ + 1)).1 < ℓ₁ + 1) := by simp
    simp only [Q₁', hnl, ↓reduceDIte]
  have hreach := (Digraph.exists_isABReachable_of_common_end hQ₁'_path hQ₂
    (hQ₁'last.trans hQ₂last.symm) (by rw [hQ₁'0, hQ₂0]; exact hne_ab)).mono
    (Nat.add_le_add_right hℓ₁ 1) hℓ₂
  rwa [hQ₁'0, hQ₂0] at hreach

/-- For every radius `r : ℕ`, there exists a bivariate polynomial
`P : MvPolynomial (Fin 2) ℝ` nonnegative and monotone on `ℝ_{\ge 0}^2` such that every finite
simple graph `G` and complexity `c : ℕ` satisfy
`G.gradWithComplexity r c ≤ P(c, G.grad r)`. -/
theorem exists_poly_gradWithComplexity_le.{u} (r : ℕ) :
    ∃ P : MvPolynomial (Fin 2) ℝ,
      MvPolyNonnegMono P ∧
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (c : ℕ),
        G.gradWithComplexity r c ≤ MvPolynomial.eval ![(c : ℝ), G.grad r] P := by
  obtain ⟨Φ, hΦ_mono, hΦ_spec⟩ := Digraph.exists_poly_abAugmentation.{u} r
  let X0 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
  let Q₀ : MvPolynomial (Fin 2) ℝ := X0 + X1 + MvPolynomial.C 1
  let P : MvPolynomial (Fin 2) ℝ :=
    X0 + X0 * MvPolynomial.eval₂ MvPolynomial.C ![Q₀, X1] Φ
  have hQ₀_mono : MvPolyNonnegMono Q₀ :=
    ((mvPolyNonnegMono_X 0).add (mvPolyNonnegMono_X 1)).add (mvPolyNonnegMono_C zero_le_one)
  have hP_mono : MvPolyNonnegMono P :=
    (mvPolyNonnegMono_X 0).add
      ((mvPolyNonnegMono_X 0).mul (hΦ_mono.compPair hQ₀_mono (mvPolyNonnegMono_X 1)))
  have hΦ_m := (mvPolyNonnegMono_def Φ) ▸ hΦ_mono
  have hP_m := (mvPolyNonnegMono_def P) ▸ hP_mono
  refine ⟨P, hP_mono, fun {V} _ G c ↦ ?_⟩
  classical
  let instFT3 : Fintype V := Fintype.ofFinite _
  refine (G.gradWithComplexity_le_iff
    (hP_m.1 (c : ℝ) (G.grad r) (Nat.cast_nonneg _) (G.grad_nonneg r))).mpr ?_
  intro p P_fam hP_rc
  have hP_unpack := (G.isRCBallFamily_def r c P_fam) ▸ hP_rc
  obtain ⟨hp1, hconn, hrad, hcomp⟩ := hP_unpack
  by_cases hc0 : c = 0
  · exfalso
    subst hc0
    let i0 : Fin p := ⟨0, by omega⟩
    have hne_i0 : (P_fam i0).Nonempty := by
      obtain ⟨x⟩ := (hconn i0).nonempty
      exact ⟨x.1, x.2⟩
    obtain ⟨v0, hv0⟩ := hne_i0
    have hpos : 0 < {j : Fin p | v0 ∈ P_fam j}.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨i0, hv0⟩
    have hle0 := hcomp v0
    omega
  · -- Pick a center rc i ∈ P_fam i of eccentricity ≤ r in G.induce (P_fam i)
    obtain ⟨rc, D₀, D, hD₀_orient, hD₀_le, hD_loopless, hD_undir, hD_deg, hdir_path⟩ :=
      exists_bfs_orientation_and_paths hconn hrad hcomp
    -- Apply polynomial (r + 1, r)-augmentation to D
    obtain ⟨Λ, hΛ_aug, hΛ_deg⟩ := hΦ_spec D hD_loopless
    rw [hD_undir] at hΛ_deg
    have hΛ_unpack := (D.isABAugmentation_def Λ (r + 1) r) ▸ hΛ_aug
    -- Every adjacent pair (i, j) in ballQuotient with distinct centers has an arc in Λ
    have hquot_arc : ∀ {i j : Fin p}, (G.ballQuotient P_fam).Adj i j → (rc i).1 ≠ (rc j).1 →
        Λ.Adj (rc i).1 (rc j).1 ∨ Λ.Adj (rc j).1 (rc i).1 := by
      intro i j hadj hrc_ne
      rw [ballQuotient_adj] at hadj
      obtain ⟨_, x, hx, y, hy, hxy_eq | hxy_adj⟩ := hadj
      · subst hxy_eq
        obtain ⟨ℓ₁, Q₁, hℓ₁, hQ₁, hQ₁0, hQ₁last, -⟩ :=
          hdir_path i ⟨x, hx⟩
        obtain ⟨ℓ₂, Q₂, hℓ₂, hQ₂, hQ₂0, hQ₂last, -⟩ :=
          hdir_path j ⟨x, hy⟩
        have hne0 : Q₁ 0 ≠ Q₂ 0 := by rwa [hQ₁0, hQ₂0]
        have hreach := (Digraph.exists_isABReachable_of_common_end hQ₁ hQ₂
          (hQ₁last.trans hQ₂last.symm) hne0).mono (hℓ₁.trans (Nat.le_succ r)) hℓ₂
        rw [hQ₁0, hQ₂0] at hreach
        exact hΛ_unpack hreach
      · by_cases hinter : ∃ z, z ∈ P_fam i ∧ z ∈ P_fam j
        · obtain ⟨z, hzi, hzj⟩ := hinter
          obtain ⟨ℓ₁, Q₁, hℓ₁, hQ₁, hQ₁0, hQ₁last, -⟩ :=
            hdir_path i ⟨z, hzi⟩
          obtain ⟨ℓ₂, Q₂, hℓ₂, hQ₂, hQ₂0, hQ₂last, -⟩ :=
            hdir_path j ⟨z, hzj⟩
          have hne0 : Q₁ 0 ≠ Q₂ 0 := by rwa [hQ₁0, hQ₂0]
          have hreach := (Digraph.exists_isABReachable_of_common_end hQ₁ hQ₂
            (hQ₁last.trans hQ₂last.symm) hne0).mono (hℓ₁.trans (Nat.le_succ r)) hℓ₂
          rw [hQ₁0, hQ₂0] at hreach
          exact hΛ_unpack hreach
        · push Not at hinter
          -- Disjoint balls P_fam i and P_fam j connected by G-edge (x, y) oriented in D₀ ≤ D
          have hstep_disj : ∀ {a b : Fin p} {xa ya : V},
              (rc a).1 ≠ (rc b).1 → (∀ z, z ∈ P_fam a → z ∉ P_fam b) →
              xa ∈ P_fam a → ya ∈ P_fam b → D.Adj xa ya →
              D.IsABReachable (r + 1) r (rc a).1 (rc b).1 :=
            fun hne_ab hdisj hxa hya hadj_D ↦
              isABReachable_of_disjoint_ball_edge hdir_path hne_ab hdisj hxa hya hadj_D
          rcases hD₀_orient.adj_or_adj_of_adj hxy_adj with hd_xy | hd_yx
          · exact hΛ_unpack (hstep_disj hrc_ne hinter hx hy (hD₀_le hd_xy))
          · exact (hΛ_unpack (hstep_disj hrc_ne.symm (fun z hz hza ↦ hinter z hza hz)
              hy hx (hD₀_le hd_yx))).symm
    let Q := G.ballQuotient P_fam
    have hedge_nat : Q.edgeSet.ncard ≤ p * c + p * (Λ.maxInDegree * c) :=
      ballQuotient_edgeSet_ncard_le_of_abAug hcomp rc Λ hquot_arc
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hp_pos]
    have hΦ_eval_le : (Λ.maxInDegree : ℝ) ≤
        MvPolynomial.eval ![(c : ℝ) + G.grad r + 1, G.grad r] Φ :=
      hΛ_deg.trans (hΦ_m.2 _ _ _ _ (Nat.cast_nonneg _) hD_deg (G.grad_nonneg r) le_rfl)
    have hP_eval : MvPolynomial.eval ![(c : ℝ), G.grad r] P =
        (c : ℝ) + (c : ℝ) * MvPolynomial.eval ![(c : ℝ) + G.grad r + 1, G.grad r] Φ := by
      simp only [P, X0, map_add, map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero]
      rw [eval_compPair_aux]
      simp only [Q₀, X0, X1, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hP_eval]
    have hedge_real : (Q.edgeSet.ncard : ℝ) ≤
        (p : ℝ) * (c : ℝ) + (p : ℝ) * ((Λ.maxInDegree : ℝ) * (c : ℝ)) := by
      exact_mod_cast hedge_nat
    have hmul_c : (c : ℝ) * (Λ.maxInDegree : ℝ) ≤
        (c : ℝ) * MvPolynomial.eval ![(c : ℝ) + G.grad r + 1, G.grad r] Φ :=
      mul_le_mul_of_nonneg_left hΦ_eval_le (Nat.cast_nonneg _)
    have hmul_p : (p : ℝ) * ((c : ℝ) + (c : ℝ) * (Λ.maxInDegree : ℝ)) ≤
        ((c : ℝ) + (c : ℝ) *
          MvPolynomial.eval ![(c : ℝ) + G.grad r + 1, G.grad r] Φ) * (p : ℝ) := by
      have h1 : (c : ℝ) + (c : ℝ) * (Λ.maxInDegree : ℝ) ≤
          (c : ℝ) + (c : ℝ) * MvPolynomial.eval ![(c : ℝ) + G.grad r + 1, G.grad r] Φ :=
        add_le_add_right hmul_c _
      have h2 := mul_le_mul_of_nonneg_right h1 hp_pos.le
      linarith
    linarith

/-- Bounded expansion is preserved under lexicographic products with `completeGraph (Fin c)`. -/
theorem HasBoundedExpansion.classLexComplete {𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))}
    (h𝒞 : HasBoundedExpansion 𝒞) (c : ℕ) :
    HasBoundedExpansion (SimpleGraph.classLexComplete 𝒞 c) := by
  rw [hasBoundedExpansion_def] at h𝒞 ⊢
  choose f hf using h𝒞
  intro r
  refine ⟨MvPolynomial.eval ![(c : ℝ), max (f r) 0]
    (Classical.choose (exists_poly_gradWithComplexity_le.{0} r)), fun H hH ↦ ?_⟩
  let P_r := Classical.choose (exists_poly_gradWithComplexity_le.{0} r)
  have hP_spec := Classical.choose_spec (exists_poly_gradWithComplexity_le.{0} r)
  have hP_m := (mvPolyNonnegMono_def P_r) ▸ hP_spec.1
  rw [SimpleGraph.classLexComplete_def] at hH
  obtain ⟨G, hG, hiso⟩ := hH
  obtain ⟨e⟩ := hiso
  rw [e.grad_eq r, ← G.2.gradWithComplexity_eq_grad_lexProd_completeGraph r c]
  exact (hP_spec.2 G.2 c).trans (hP_m.2 _ _ _ _ (Nat.cast_nonneg _) le_rfl (G.2.grad_nonneg r)
    ((hf r G hG).trans (le_max_left _ _)))

end SimpleGraph

namespace Digraph

section TransitiveFraternalAugmentation

universe u

variable {V : Type u}

/-- A digraph `H` is a *`1`-transitive fraternal augmentation* of `D` if `D ≤ H`, every distinct
pair `x ≠ y` linked by a directed `2`-path `x → z → y` in `D` satisfies `H.Adj x y`, and every
distinct pair `x ≠ y` sharing a common out-neighbor `z` in `D` satisfies `H.Adj x y ∨ H.Adj y x`. -/
def IsOneTransFratAug (D H : Digraph V) : Prop :=
  D ≤ H ∧
    (∀ ⦃x y z : V⦄, x ≠ y → D.Adj x z → D.Adj z y → H.Adj x y) ∧
    (∀ ⦃x y z : V⦄, x ≠ y → D.Adj x z → D.Adj y z → H.Adj x y ∨ H.Adj y x)

/-- Definitional unfolding of `Digraph.IsOneTransFratAug`. -/
lemma isOneTransFratAug_def (D H : Digraph V) :
    D.IsOneTransFratAug H =
      (D ≤ H ∧
        (∀ ⦃x y z : V⦄, x ≠ y → D.Adj x z → D.Adj z y → H.Adj x y) ∧
        (∀ ⦃x y z : V⦄, x ≠ y → D.Adj x z → D.Adj y z → H.Adj x y ∨ H.Adj y x)) := rfl

/-- Every digraph is a `1`-transitive fraternal augmentation of the empty digraph. -/
@[simp]
theorem bot_isOneTransFratAug (H : Digraph V) : (⊥ : Digraph V).IsOneTransFratAug H :=
  ⟨bot_le, fun _ _ _ _ h ↦ h.elim, fun _ _ _ _ h ↦ h.elim⟩

/-- Inducing on any vertex subset `S : Set V` preserves `Digraph.IsOneTransFratAug`. -/
theorem IsOneTransFratAug.induce {D H : Digraph V} (h : D.IsOneTransFratAug H) (S : Set V) :
    (D.induce S).IsOneTransFratAug (H.induce S) := by
  refine ⟨fun u v huv ↦ induce_adj.mpr (h.1 (induce_adj.mp huv)),
    fun x y z hne hxz hzy ↦ induce_adj.mpr
      (h.2.1 (fun heq ↦ hne (Subtype.ext heq)) (induce_adj.mp hxz) (induce_adj.mp hzy)),
    fun x y z hne hxz hyz ↦
      (h.2.2 (fun heq ↦ hne (Subtype.ext heq)) (induce_adj.mp hxz) (induce_adj.mp hyz)).imp
        induce_adj.mpr induce_adj.mpr⟩

/-- A `1`-transitive fraternal augmentation `H` of `D` is *tight* (`IsTightOneTransFratAug`) if
every arc of `H` arises from `D`, transitivity in `D`, or fraternity in `D`. -/
def IsTightOneTransFratAug (D H : Digraph V) : Prop :=
  D.IsOneTransFratAug H ∧
    ∀ ⦃x y : V⦄, H.Adj x y →
      D.Adj x y ∨
        (x ≠ y ∧ ∃ z : V, D.Adj x z ∧ D.Adj z y) ∨
        (x ≠ y ∧ ∃ z : V, D.Adj x z ∧ D.Adj y z)

/-- Definitional unfolding of `Digraph.IsTightOneTransFratAug`. -/
lemma isTightOneTransFratAug_def (D H : Digraph V) :
    D.IsTightOneTransFratAug H =
      (D.IsOneTransFratAug H ∧
        ∀ ⦃x y : V⦄, H.Adj x y →
          D.Adj x y ∨
            (x ≠ y ∧ ∃ z : V, D.Adj x z ∧ D.Adj z y) ∨
            (x ≠ y ∧ ∃ z : V, D.Adj x z ∧ D.Adj y z)) := rfl

/-- The empty digraph is a tight `1`-transitive fraternal augmentation of itself. -/
@[simp]
theorem bot_isTightOneTransFratAug : (⊥ : Digraph V).IsTightOneTransFratAug (⊥ : Digraph V) :=
  ⟨bot_isOneTransFratAug ⊥, fun _ _ h ↦ .inl h⟩

/-- Every tight `1`-transitive fraternal augmentation of a loopless digraph is loopless. -/
theorem IsTightOneTransFratAug.isLoopless {D H : Digraph V} (hD : D.IsLoopless)
    (h : D.IsTightOneTransFratAug H) : H.IsLoopless := by
  intro v hv
  rcases h.2 hv with hd | ⟨hne, _⟩ | ⟨hne, _⟩
  · exact hD v hd
  · exact hne rfl
  · exact hne rfl

/-- A `1`-indexed *transitive fraternal augmentation sequence* of `D` (`seq 1 = D` and
`seq (i + 1)` is a `1`-transitive fraternal augmentation of `seq i` for all `i ≥ 1`). -/
def IsTransFratAugSeq (D : Digraph V) (seq : ℕ → Digraph V) : Prop :=
  seq 1 = D ∧ ∀ i : ℕ, 1 ≤ i → (seq i).IsOneTransFratAug (seq (i + 1))

/-- Definitional unfolding of `Digraph.IsTransFratAugSeq`. -/
lemma isTransFratAugSeq_def (D : Digraph V) (seq : ℕ → Digraph V) :
    D.IsTransFratAugSeq seq =
      (seq 1 = D ∧ ∀ i : ℕ, 1 ≤ i → (seq i).IsOneTransFratAug (seq (i + 1))) := rfl

/-- Inducing a transitive fraternal augmentation sequence on `S : Set V` yields a transitive
fraternal augmentation sequence of `D.induce S`. -/
theorem IsTransFratAugSeq.induce {D : Digraph V} {seq : ℕ → Digraph V}
    (h : D.IsTransFratAugSeq seq) (S : Set V) :
    (D.induce S).IsTransFratAugSeq (fun i ↦ (seq i).induce S) :=
  ⟨congrArg (fun E ↦ E.induce S) h.1, fun i hi ↦ (h.2 i hi).induce S⟩

/-- Monotonicity along a `1`-indexed transitive fraternal augmentation sequence:
`seq i ≤ seq j` whenever `1 ≤ i ≤ j`. -/
theorem IsTransFratAugSeq.mono {D : Digraph V} {seq : ℕ → Digraph V}
    (h : D.IsTransFratAugSeq seq) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    seq i ≤ seq j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    exact (ih (Nat.le_add_right i d)).trans (h.2 (i + d) (by omega)).1

/-- A `1`-indexed *tight* transitive fraternal augmentation sequence of `D`. -/
def IsTightTransFratAugSeq (D : Digraph V) (seq : ℕ → Digraph V) : Prop :=
  seq 1 = D ∧ ∀ i : ℕ, 1 ≤ i → (seq i).IsTightOneTransFratAug (seq (i + 1))

/-- Definitional unfolding of `Digraph.IsTightTransFratAugSeq`. -/
lemma isTightTransFratAugSeq_def (D : Digraph V) (seq : ℕ → Digraph V) :
    D.IsTightTransFratAugSeq seq =
      (seq 1 = D ∧ ∀ i : ℕ, 1 ≤ i → (seq i).IsTightOneTransFratAug (seq (i + 1))) := rfl

/-- Every tight transitive fraternal augmentation sequence is a transitive fraternal augmentation
sequence. -/
theorem IsTightTransFratAugSeq.isTransFratAugSeq {D : Digraph V} {seq : ℕ → Digraph V}
    (h : D.IsTightTransFratAugSeq seq) : D.IsTransFratAugSeq seq :=
  ⟨h.1, fun i hi ↦ (h.2 i hi).1⟩

private lemma walk_expand_two_aux {W : Type*} {G GH : SimpleGraph W} {S S' : Set W}
    (hsub : S ⊆ S')
    (hstep : ∀ {x y : S}, (GH.induce S).Adj x y →
      ∃ w : (G.induce S').Walk ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩, w.length ≤ 2)
    {u v : S} (w : (GH.induce S).Walk u v) :
    ∃ w' : (G.induce S').Walk ⟨u.1, hsub u.2⟩ ⟨v.1, hsub v.2⟩, w'.length ≤ 2 * w.length := by
  induction w with
  | nil => exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | cons hadj w_rest ih =>
    obtain ⟨w₁, hw₁⟩ := hstep hadj
    obtain ⟨w₂, hw₂⟩ := ih
    refine ⟨w₁.append w₂, ?_⟩
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
    omega

/-- For any finite loopless digraph `D` and any *tight*
`1`-transitive fraternal augmentation `H` of `D`,
`H.toSimpleGraphInclusive.gradWithComplexity r c ≤
  D.toSimpleGraphInclusive.gradWithComplexity (2 * r + 1) (c * (D.maxInDegree + 1))`. -/
theorem IsTightOneTransFratAug.gradWithComplexity_le [Fintype V] {D H : Digraph V}
    (hD : D.IsLoopless) (hH : D.IsTightOneTransFratAug H) (r c : ℕ) :
    H.toSimpleGraphInclusive.gradWithComplexity r c ≤
      D.toSimpleGraphInclusive.gradWithComplexity (2 * r + 1) (c * (D.maxInDegree + 1)) := by
  classical
  let G := D.toSimpleGraphInclusive
  let GH := H.toSimpleGraphInclusive
  refine (GH.gradWithComplexity_le_iff (G.gradWithComplexity_nonneg _ _)).mpr ?_
  intro p P_fam hP_rc
  obtain ⟨hp1, hconn, hrad, hcomp⟩ := (GH.isRCBallFamily_def r c P_fam) ▸ hP_rc
  let P' : Fin p → Set V := fun i ↦ P_fam i ∪ {z : V | ∃ x ∈ P_fam i, D.Adj x z}
  have hsub : ∀ i : Fin p, P_fam i ⊆ P' i := fun _ _ hx ↦ .inl hx
  have hadj_D_G : ∀ {a b : V}, D.Adj a b → G.Adj a b := fun {a b} hab ↦ by
    simp [G, toSimpleGraphInclusive, SimpleGraph.fromRel_adj, hD.ne_of_adj hab, hab]
  have hstep_two : ∀ (i : Fin p) {x y : P_fam i}, (GH.induce (P_fam i)).Adj x y →
      ∃ w : (G.induce (P' i)).Walk ⟨x.1, .inl x.2⟩ ⟨y.1, .inl y.2⟩, w.length ≤ 2 := by
    intro i x y hxy
    have hxy_GH : GH.Adj x.1 y.1 := SimpleGraph.induce_adj.mp hxy
    have hxy_or : H.Adj x.1 y.1 ∨ H.Adj y.1 x.1 :=
      ((SimpleGraph.fromRel_adj _ _ _).mp hxy_GH).2
    have hdir : ∀ (a b : P_fam i), H.Adj a.1 b.1 →
        ∃ w : (G.induce (P' i)).Walk ⟨a.1, .inl a.2⟩ ⟨b.1, .inl b.2⟩, w.length ≤ 2 := by
      intro a b hab
      rcases hH.2 hab with hd | ⟨_, z, haz, hzb⟩ | ⟨_, z, haz, hbz⟩
      · have hg : (G.induce (P' i)).Adj ⟨a.1, .inl a.2⟩ ⟨b.1, .inl b.2⟩ :=
          SimpleGraph.induce_adj.mpr (hadj_D_G hd)
        exact ⟨SimpleGraph.Walk.cons hg SimpleGraph.Walk.nil, by simp⟩
      · let zp : P' i := ⟨z, .inr ⟨a.1, a.2, haz⟩⟩
        have hg1 : (G.induce (P' i)).Adj ⟨a.1, .inl a.2⟩ zp :=
          SimpleGraph.induce_adj.mpr (hadj_D_G haz)
        have hg2 : (G.induce (P' i)).Adj zp ⟨b.1, .inl b.2⟩ :=
          SimpleGraph.induce_adj.mpr (hadj_D_G hzb)
        exact ⟨SimpleGraph.Walk.cons hg1
          (SimpleGraph.Walk.cons hg2 SimpleGraph.Walk.nil), by simp⟩
      · let zp : P' i := ⟨z, .inr ⟨a.1, a.2, haz⟩⟩
        have hg1 : (G.induce (P' i)).Adj ⟨a.1, .inl a.2⟩ zp :=
          SimpleGraph.induce_adj.mpr (hadj_D_G haz)
        have hg2 : (G.induce (P' i)).Adj zp ⟨b.1, .inl b.2⟩ :=
          SimpleGraph.induce_adj.mpr (hadj_D_G hbz).symm
        exact ⟨SimpleGraph.Walk.cons hg1
          (SimpleGraph.Walk.cons hg2 SimpleGraph.Walk.nil), by simp⟩
    rcases hxy_or with h1 | h2
    · exact hdir x y h1
    · obtain ⟨w, hw⟩ := hdir y x h2
      exact ⟨w.reverse, by simpa using hw⟩
  have hP'_rc : G.IsRCBallFamily (2 * r + 1) (c * (D.maxInDegree + 1)) P' := by
    rw [G.isRCBallFamily_def]
    refine ⟨hp1, fun i ↦ ?_, fun i ↦ ?_, fun v ↦ ?_⟩
    · have : Nonempty (P_fam i) := (hconn i).nonempty
      obtain ⟨rc, _⟩ := (GH.induce (P_fam i)).exists_eccent_eq_radius
      refine (G.induce (P' i)).connected_iff_exists_forall_reachable.mpr
        ⟨⟨rc.1, .inl rc.2⟩, fun ⟨v, hv⟩ ↦ ?_⟩
      rcases hv with hmem | ⟨x, hx, hxz⟩
      · obtain ⟨w₀⟩ := (hconn i) rc ⟨v, hmem⟩
        obtain ⟨w', _⟩ := walk_expand_two_aux (hsub i) (hstep_two i) w₀
        exact ⟨w'⟩
      · obtain ⟨w₀⟩ := (hconn i) rc ⟨x, hx⟩
        obtain ⟨w', _⟩ := walk_expand_two_aux (hsub i) (hstep_two i) w₀
        have hg : (G.induce (P' i)).Adj ⟨x, .inl hx⟩ ⟨v, .inr ⟨x, hx, hxz⟩⟩ :=
          SimpleGraph.induce_adj.mpr (hadj_D_G hxz)
        exact ⟨w'.append (SimpleGraph.Walk.cons hg SimpleGraph.Walk.nil)⟩
    · have : Nonempty (P_fam i) := (hconn i).nonempty
      obtain ⟨rc, hrc⟩ := (GH.induce (P_fam i)).exists_eccent_eq_radius
      have hecc : (GH.induce (P_fam i)).eccent rc ≤ (r : ℕ∞) := hrc.trans_le (hrad i)
      calc (G.induce (P' i)).radius
          ≤ (G.induce (P' i)).eccent ⟨rc.1, .inl rc.2⟩ := SimpleGraph.radius_le_eccent
        _ ≤ ((2 * r + 1 : ℕ) : ℕ∞) := by
            rw [SimpleGraph.eccent_le_iff]
            rintro ⟨v, hv⟩
            rcases hv with hmem | ⟨x, hx, hxz⟩
            · obtain ⟨w₀, hw₀⟩ := ((hconn i) rc ⟨v, hmem⟩).exists_walk_length_eq_edist
              have hlen : w₀.length ≤ r :=
                Nat.cast_le.mp (hw₀.trans_le (((SimpleGraph.eccent_le_iff _ _).mp hecc) _))
              obtain ⟨w', hw'⟩ := walk_expand_two_aux (hsub i) (hstep_two i) w₀
              exact ((G.induce (P' i)).edist_le w').trans (Nat.cast_le.mpr (by omega))
            · obtain ⟨w₀, hw₀⟩ := ((hconn i) rc ⟨x, hx⟩).exists_walk_length_eq_edist
              have hlen : w₀.length ≤ r :=
                Nat.cast_le.mp (hw₀.trans_le (((SimpleGraph.eccent_le_iff _ _).mp hecc) _))
              obtain ⟨w', hw'⟩ := walk_expand_two_aux (hsub i) (hstep_two i) w₀
              have hg : (G.induce (P' i)).Adj ⟨x, .inl hx⟩ ⟨v, .inr ⟨x, hx, hxz⟩⟩ :=
                SimpleGraph.induce_adj.mpr (hadj_D_G hxz)
              let w_tot := w'.append (SimpleGraph.Walk.cons hg SimpleGraph.Walk.nil)
              have htot : w_tot.length ≤ 2 * r + 1 := by
                simp only [w_tot, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
                  SimpleGraph.Walk.length_nil]; omega
              exact ((G.induce (P' i)).edist_le w_tot).trans (Nat.cast_le.mpr htot)
    · let fMem (u : V) : Finset (Fin p) := Finset.univ.filter fun i : Fin p ↦ u ∈ P_fam i
      have hfMem : ∀ u : V, (fMem u).card ≤ c := by
        intro u
        have hset : (fMem u : Set (Fin p)) = {i : Fin p | u ∈ P_fam i} := by
          ext i; simp [fMem]
        rw [← Set.ncard_coe_finset, hset]
        exact hcomp u
      let inD : Finset V := Finset.univ.filter fun x : V ↦ D.Adj x v
      have hinD : inD.card ≤ D.maxInDegree := by
        have hset : (inD : Set V) = D.inNeighborSet v := by
          ext x; simp [inD, mem_inNeighborSet_iff]
        rw [← Set.ncard_coe_finset, hset, ← D.inDegree_eq_ncard]
        exact D.inDegree_le_maxInDegree v
      let fP' : Finset (Fin p) := Finset.univ.filter fun i : Fin p ↦ v ∈ P' i
      have hsetP' : (fP' : Set (Fin p)) = {i : Fin p | v ∈ P' i} := by ext i; simp [fP']
      have hsub_fin : fP' ⊆ fMem v ∪ inD.biUnion fMem := by
        intro i hi
        rcases (Finset.mem_filter.mp hi).2 with hv_mem | ⟨x, hx_mem, hxv⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_mem⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_mem⟩⟩)
      rw [← hsetP', Set.ncard_coe_finset]
      calc fP'.card
          ≤ (fMem v ∪ inD.biUnion fMem).card := Finset.card_le_card hsub_fin
        _ ≤ (fMem v).card + (inD.biUnion fMem).card := Finset.card_union_le _ _
        _ ≤ c + ∑ x ∈ inD, (fMem x).card := Nat.add_le_add (hfMem v) Finset.card_biUnion_le
        _ ≤ c + ∑ _x ∈ inD, c := Nat.add_le_add_left (Finset.sum_le_sum fun x _ ↦ hfMem x) c
        _ = c + inD.card * c := by simp [Finset.sum_const]
        _ ≤ c + D.maxInDegree * c := Nat.add_le_add_left (Nat.mul_le_mul_right c hinD) c
        _ = c * (D.maxInDegree + 1) := by ring
  have hquot_sub : (GH.ballQuotient P_fam).edgeSet ⊆ (G.ballQuotient P').edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ i j =>
      rw [SimpleGraph.mem_edgeSet] at he ⊢
      rw [SimpleGraph.ballQuotient_adj] at he ⊢
      obtain ⟨hne_ij, x, hx, y, hy, rfl | hxy_GH⟩ := he
      · exact ⟨hne_ij, x, .inl hx, x, .inl hy, .inl rfl⟩
      · have hxy_or : H.Adj x y ∨ H.Adj y x :=
          ((SimpleGraph.fromRel_adj _ _ _).mp hxy_GH).2
        rcases hxy_or with hxy_H | hyx_H
        · rcases hH.2 hxy_H with hd | ⟨_, z, hxz, hzy⟩ | ⟨_, z, hxz, hyz⟩
          · exact ⟨hne_ij, x, .inl hx, y, .inl hy, .inr (hadj_D_G hd)⟩
          · by_cases hzy_eq : z = y
            · subst hzy_eq
              exact ⟨hne_ij, z, .inr ⟨x, hx, hxz⟩, z, .inl hy, .inl rfl⟩
            · exact ⟨hne_ij, z, .inr ⟨x, hx, hxz⟩, y, .inl hy, .inr (hadj_D_G hzy)⟩
          · exact ⟨hne_ij, z, .inr ⟨x, hx, hxz⟩, z, .inr ⟨y, hy, hyz⟩, .inl rfl⟩
        · rcases hH.2 hyx_H with hd | ⟨_, z, hyz, hzx⟩ | ⟨_, z, hyz, hxz⟩
          · exact ⟨hne_ij, x, .inl hx, y, .inl hy, .inr (hadj_D_G hd).symm⟩
          · by_cases hzx_eq : z = x
            · subst hzx_eq
              exact ⟨hne_ij, z, .inl hx, z, .inr ⟨y, hy, hyz⟩, .inl rfl⟩
            · exact ⟨hne_ij, x, .inl hx, z, .inr ⟨y, hy, hyz⟩, .inr (hadj_D_G hzx).symm⟩
          · exact ⟨hne_ij, z, .inr ⟨x, hx, hxz⟩, z, .inr ⟨y, hy, hyz⟩, .inl rfl⟩
  have hcard_le : ((GH.ballQuotient P_fam).edgeSet.ncard : ℝ) ≤
      ((G.ballQuotient P').edgeSet.ncard : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard hquot_sub (Set.toFinite _))
  exact (div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg p)).trans
    (SimpleGraph.le_gradWithComplexity_of_isRCBallFamily hP'_rc)

/-- Chained polynomial grad bound for tight `1`-transitive fraternal augmentations: for each rank
`r : ℕ`, there exists a bivariate nonnegative monotone polynomial `P` bounding
`H.toSimpleGraphInclusive.gradWithComplexity r c ≤
  D.toSimpleGraphInclusive.gradWithComplexity (2 * r + 1) (c * (D.maxInDegree + 1)) ≤
  P(c * (D.maxInDegree + 1), D.toSimpleGraphInclusive.grad (2 * r + 1))`. -/
theorem exists_poly_gradWithComplexity_le_of_isTightOneTransFratAug (r : ℕ) :
    ∃ P : MvPolynomial (Fin 2) ℝ,
      SimpleGraph.MvPolyNonnegMono P ∧
      ∀ {W : Type u} [Fintype W] {D H : Digraph W},
        D.IsLoopless → D.IsTightOneTransFratAug H → ∀ c : ℕ,
          H.toSimpleGraphInclusive.gradWithComplexity r c ≤
            D.toSimpleGraphInclusive.gradWithComplexity
              (2 * r + 1) (c * (D.maxInDegree + 1)) ∧
          D.toSimpleGraphInclusive.gradWithComplexity
              (2 * r + 1) (c * (D.maxInDegree + 1)) ≤
            MvPolynomial.eval ![((c * (D.maxInDegree + 1) : ℕ) : ℝ),
              D.toSimpleGraphInclusive.grad (2 * r + 1)] P := by
  obtain ⟨P, hP_mono, hP_spec⟩ := SimpleGraph.exists_poly_gradWithComplexity_le.{u} (2 * r + 1)
  exact ⟨P, hP_mono, fun {_} _ {D _} hD hH c ↦ ⟨hH.gradWithComplexity_le hD r c,
    hP_spec D.toSimpleGraphInclusive (c * (D.maxInDegree + 1))⟩⟩

/-- Canonical single tight `1`-transitive fraternal augmentation step with polynomial maximum
indegree control. -/
private noncomputable def canonicalTightStep [Fintype V] (D : Digraph V) : Digraph V :=
  @dite _ D.IsLoopless (Classical.dec _)
    (fun hD ↦
      let Λ := Classical.choose
        ((Classical.choose_spec (exists_poly_abAugmentation.{u} 1)).2 D hD)
      let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
      let Λ₀ : Digraph V :=
        ⟨fun u v ↦ u ≠ v ∧ ((Λ.Adj u v ∧ ¬ Λ.Adj v u) ∨ (Λ.Adj u v ∧ Λ.Adj v u ∧ e u < e v))⟩
      ⟨fun x y ↦ D.Adj x y ∨
        (x ≠ y ∧ ∃ z : V, D.Adj x z ∧ D.Adj z y) ∨
        (x ≠ y ∧ (∃ z : V, D.Adj x z ∧ D.Adj y z) ∧ Λ₀.Adj x y)⟩)
    (fun _ ↦ ⊥)

private lemma canonicalTightStep_spec [Fintype V] {D : Digraph V} (hD : D.IsLoopless) :
    let H := canonicalTightStep D
    let Φ₁ := Classical.choose (exists_poly_abAugmentation.{u} 1)
    D.IsTightOneTransFratAug H ∧ H.IsLoopless ∧
      (H.maxInDegree : ℝ) ≤ (D.maxInDegree : ℝ) + (D.maxInDegree : ℝ) ^ 2 +
        MvPolynomial.eval ![(D.maxInDegree : ℝ), D.toSimpleGraphInclusive.grad 1] Φ₁ := by
  classical
  dsimp only
  let Φ₁ := Classical.choose (exists_poly_abAugmentation.{u} 1)
  have hΦ₁ := Classical.choose_spec (exists_poly_abAugmentation.{u} 1)
  let Λ := Classical.choose (hΦ₁.2 D hD)
  have hΛ := Classical.choose_spec (hΦ₁.2 D hD)
  have hΛ_un := (D.isABAugmentation_def Λ 2 1) ▸ hΛ.1
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let Λ₀ : Digraph V :=
    ⟨fun u v ↦ u ≠ v ∧ ((Λ.Adj u v ∧ ¬ Λ.Adj v u) ∨ (Λ.Adj u v ∧ Λ.Adj v u ∧ e u < e v))⟩
  have hΛ₀_or : ∀ {x y : V}, x ≠ y → (Λ.Adj x y ∨ Λ.Adj y x) → Λ₀.Adj x y ∨ Λ₀.Adj y x := by
    intro x y hne hor
    rcases hor with hxy | hyx
    · by_cases hyx' : Λ.Adj y x
      · rcases lt_trichotomy (e x) (e y) with hlt | heq | hgt
        · exact .inl ⟨hne, .inr ⟨hxy, hyx', hlt⟩⟩
        · exact (hne (e.injective heq)).elim
        · exact .inr ⟨hne.symm, .inr ⟨hyx', hxy, hgt⟩⟩
      · exact .inl ⟨hne, .inl ⟨hxy, hyx'⟩⟩
    · by_cases hxy' : Λ.Adj x y
      · rcases lt_trichotomy (e x) (e y) with hlt | heq | hgt
        · exact .inl ⟨hne, .inr ⟨hxy', hyx, hlt⟩⟩
        · exact (hne (e.injective heq)).elim
        · exact .inr ⟨hne.symm, .inr ⟨hyx, hxy', hgt⟩⟩
      · exact .inr ⟨hne.symm, .inl ⟨hyx, hxy'⟩⟩
  have hH_eq : canonicalTightStep D =
      ⟨fun x y ↦ D.Adj x y ∨
        (x ≠ y ∧ ∃ z : V, D.Adj x z ∧ D.Adj z y) ∨
        (x ≠ y ∧ (∃ z : V, D.Adj x z ∧ D.Adj y z) ∧ Λ₀.Adj x y)⟩ := by
    dsimp only [canonicalTightStep]
    split_ifs
    rfl
  have htight : D.IsTightOneTransFratAug (canonicalTightStep D) := by
    rw [isTightOneTransFratAug_def, isOneTransFratAug_def, hH_eq]
    refine ⟨⟨fun x y hxy ↦ .inl hxy, fun x y z hne hxz hzy ↦ .inr (.inl ⟨hne, z, hxz, hzy⟩),
      fun x y z hne hxz hyz ↦ ?_⟩, fun x y hxy ↦ ?_⟩
    · -- Fraternity: (x → z) and (y → z) give (1, 1)-reachability, hence (2, 1)-reachability
      let P₁ : Fin 2 → V := ![x, z]
      let P₂ : Fin 2 → V := ![y, z]
      have hP₁ : D.IsDirPath P₁ := by
        rw [D.isDirPath_def]
        refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
        · fin_cases i <;> fin_cases j
          · rfl
          · exact (hD.ne_of_adj hxz hij).elim
          · exact (hD.ne_of_adj hxz hij.symm).elim
          · rfl
        · fin_cases i; exact hxz
      have hP₂ : D.IsDirPath P₂ := by
        rw [D.isDirPath_def]
        refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
        · fin_cases i <;> fin_cases j
          · rfl
          · exact (hD.ne_of_adj hyz hij).elim
          · exact (hD.ne_of_adj hyz hij.symm).elim
          · rfl
        · fin_cases i; exact hyz
      have hreach : D.IsABReachable 2 1 x y :=
        (exists_isABReachable_of_common_end hP₁ hP₂ rfl hne).mono (by omega) le_rfl
      rcases hΛ₀_or hne (hΛ_un hreach) with h1 | h2
      · exact .inl (.inr (.inr ⟨hne, ⟨z, hxz, hyz⟩, h1⟩))
      · exact .inr (.inr (.inr ⟨hne.symm, ⟨z, hyz, hxz⟩, h2⟩))
    · rcases hxy with hd | htr | ⟨hne, hfr, _⟩
      · exact .inl hd
      · exact .inr (.inl htr)
      · exact .inr (.inr ⟨hne, hfr⟩)
  refine ⟨htight, htight.isLoopless hD, ?_⟩
  have hdeg_nat : (canonicalTightStep D).maxInDegree ≤
      D.maxInDegree + D.maxInDegree * D.maxInDegree + Λ.maxInDegree := by
    rw [maxInDegree_le_iff]
    intro y
    rw [(canonicalTightStep D).inDegree_eq_ncard]
    let inD (v : V) : Finset V := Finset.univ.filter fun u : V ↦ D.Adj u v
    have hinD : ∀ v : V, (inD v).card ≤ D.maxInDegree := by
      intro v
      have hset : (inD v : Set V) = D.inNeighborSet v := by
        ext u; simp [inD, mem_inNeighborSet_iff]
      rw [← Set.ncard_coe_finset, hset, ← D.inDegree_eq_ncard]
      exact D.inDegree_le_maxInDegree v
    let inΛ : Finset V := Finset.univ.filter fun u : V ↦ Λ.Adj u y
    have hinΛ : inΛ.card ≤ Λ.maxInDegree := by
      have hset : (inΛ : Set V) = Λ.inNeighborSet y := by
        ext u; simp [inΛ, mem_inNeighborSet_iff]
      rw [← Set.ncard_coe_finset, hset, ← Λ.inDegree_eq_ncard]
      exact Λ.inDegree_le_maxInDegree y
    let inH : Finset V := Finset.univ.filter fun u : V ↦ (canonicalTightStep D).Adj u y
    have hsetH : (inH : Set V) = (canonicalTightStep D).inNeighborSet y := by
      ext u; simp [inH, mem_inNeighborSet_iff]
    have hsub : inH ⊆ inD y ∪ ((inD y).biUnion inD ∪ inΛ) := by
      intro x hx
      have hadj : (canonicalTightStep D).Adj x y := (Finset.mem_filter.mp hx).2
      rw [hH_eq] at hadj
      rcases hadj with hd | ⟨_, z, hxz, hzy⟩ | ⟨_, _, _, h1 | h2⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzy⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.1⟩))
    have hbiU : ((inD y).biUnion inD).card ≤ D.maxInDegree * D.maxInDegree := by
      calc ((inD y).biUnion inD).card
          ≤ ∑ z ∈ inD y, (inD z).card := Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ inD y, D.maxInDegree := Finset.sum_le_sum fun z _ ↦ hinD z
        _ = (inD y).card * D.maxInDegree := by simp [Finset.sum_const]
        _ ≤ D.maxInDegree * D.maxInDegree := Nat.mul_le_mul_right _ (hinD y)
    rw [← hsetH, Set.ncard_coe_finset]
    calc inH.card
        ≤ (inD y ∪ ((inD y).biUnion inD ∪ inΛ)).card := Finset.card_le_card hsub
      _ ≤ (inD y).card + ((inD y).biUnion inD ∪ inΛ).card := Finset.card_union_le _ _
      _ ≤ (inD y).card + (((inD y).biUnion inD).card + inΛ.card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ D.maxInDegree + (D.maxInDegree * D.maxInDegree + Λ.maxInDegree) :=
          Nat.add_le_add (hinD y) (Nat.add_le_add hbiU hinΛ)
      _ = D.maxInDegree + D.maxInDegree * D.maxInDegree + Λ.maxInDegree := by omega
  have hreal : ((canonicalTightStep D).maxInDegree : ℝ) ≤
      (D.maxInDegree : ℝ) + (D.maxInDegree : ℝ) ^ 2 + (Λ.maxInDegree : ℝ) := by
    have hc : ((canonicalTightStep D).maxInDegree : ℝ) ≤
        (D.maxInDegree : ℝ) + (D.maxInDegree : ℝ) * (D.maxInDegree : ℝ) +
          (Λ.maxInDegree : ℝ) := by exact_mod_cast hdeg_nat
    linarith [sq (D.maxInDegree : ℝ)]
  have hΛ_bound : (Λ.maxInDegree : ℝ) ≤
      MvPolynomial.eval ![(D.maxInDegree : ℝ), D.toSimpleGraphInclusive.grad 1] Φ₁ := hΛ.2
  linarith

private noncomputable def canonicalTFASeq [Fintype V] (D : Digraph V) : ℕ → Digraph V
  | 0 => D
  | 1 => D
  | m + 2 => canonicalTightStep (canonicalTFASeq D (m + 1))

private lemma canonicalTFASeq_succ [Fintype V] (D : Digraph V) {i : ℕ} (hi : 1 ≤ i) :
    canonicalTFASeq D (i + 1) = canonicalTightStep (canonicalTFASeq D i) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  rfl

private lemma canonicalTFASeq_tight_and_loopless [Fintype V] {D : Digraph V} (hD : D.IsLoopless) :
    D.IsTightTransFratAugSeq (canonicalTFASeq D) ∧
      ∀ m : ℕ, (canonicalTFASeq D (m + 1)).IsLoopless := by
  have hloop : ∀ m : ℕ, (canonicalTFASeq D (m + 1)).IsLoopless := by
    intro m
    induction m with
    | zero => exact hD
    | succ m ih => exact (canonicalTightStep_spec ih).2.1
  refine ⟨⟨rfl, fun i hi ↦ ?_⟩, hloop⟩
  rw [canonicalTFASeq_succ D hi]
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  exact (canonicalTightStep_spec (hloop m)).1

private lemma exists_poly_canonicalTFASeq_step (m : ℕ) :
    (∃ Qd : MvPolynomial (Fin 2) ℝ,
      SimpleGraph.MvPolyNonnegMono Qd ∧
      ∀ {W : Type u} [Fintype W] (D : Digraph W), D.IsLoopless →
        ((canonicalTFASeq D (m + 1)).maxInDegree : ℝ) ≤
          MvPolynomial.eval ![(D.maxInDegree : ℝ),
            D.toSimpleGraphInclusive.grad (2 ^ m - 1)] Qd) ∧
    (∀ r : ℕ, ∃ Qg : MvPolynomial (Fin 2) ℝ,
      SimpleGraph.MvPolyNonnegMono Qg ∧
      ∀ {W : Type u} [Fintype W] (D : Digraph W), D.IsLoopless →
        (canonicalTFASeq D (m + 1)).toSimpleGraphInclusive.grad r ≤
          MvPolynomial.eval ![(D.maxInDegree : ℝ),
            D.toSimpleGraphInclusive.grad (2 ^ m * (r + 1) - 1)] Qg) := by
  induction m with
  | zero =>
    refine ⟨⟨MvPolynomial.X 0, SimpleGraph.mvPolyNonnegMono_X 0, fun D _ ↦ ?_⟩,
      fun r ↦ ⟨MvPolynomial.X 1, SimpleGraph.mvPolyNonnegMono_X 1, fun D _ ↦ ?_⟩⟩
    · simp [canonicalTFASeq]
    · simp [canonicalTFASeq]
  | succ m ih =>
    obtain ⟨⟨Qd, hQd_mono, hQd_spec⟩, hQg_all⟩ := ih
    let Φ₁ := Classical.choose (exists_poly_abAugmentation.{u} 1)
    have hΦ₁_mono := (Classical.choose_spec (exists_poly_abAugmentation.{u} 1)).1
    have hΦ₁_m := (SimpleGraph.mvPolyNonnegMono_def Φ₁) ▸ hΦ₁_mono
    have hQd_m := (SimpleGraph.mvPolyNonnegMono_def Qd) ▸ hQd_mono
    obtain ⟨Qg₁, hQg₁_mono, hQg₁_spec⟩ := hQg_all 1
    let Qd_next : MvPolynomial (Fin 2) ℝ :=
      Qd + Qd ^ 2 + MvPolynomial.eval₂ MvPolynomial.C ![Qd, Qg₁] Φ₁
    have hQd_next_mono : SimpleGraph.MvPolyNonnegMono Qd_next :=
      (hQd_mono.add (hQd_mono.pow 2)).add (hΦ₁_mono.compPair hQd_mono hQg₁_mono)
    refine ⟨⟨Qd_next, hQd_next_mono, fun {V} _ D hD ↦ ?_⟩, fun r ↦ ?_⟩
    · have hloop_m := (canonicalTFASeq_tight_and_loopless hD).2 m
      have hstep := canonicalTightStep_spec hloop_m
      let Dm := canonicalTFASeq D (m + 1)
      let d0 : ℝ := (D.maxInDegree : ℝ)
      let g_next : ℝ := D.toSimpleGraphInclusive.grad (2 ^ (m + 1) - 1)
      have hle_rad1 : 2 ^ m - 1 ≤ 2 ^ (m + 1) - 1 := by
        have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
        omega
      have hrad_eq1 : 2 ^ m * (1 + 1) - 1 = 2 ^ (m + 1) - 1 := by
        rw [pow_succ]
      have hdm_le : (Dm.maxInDegree : ℝ) ≤ MvPolynomial.eval ![d0, g_next] Qd :=
        (hQd_spec D hD).trans (hQd_m.2 _ _ _ _ (Nat.cast_nonneg _) le_rfl
          (D.toSimpleGraphInclusive.grad_nonneg _)
          (D.toSimpleGraphInclusive.grad_mono_rank hle_rad1))
      have hgm_le : Dm.toSimpleGraphInclusive.grad 1 ≤ MvPolynomial.eval ![d0, g_next] Qg₁ := by
        simpa [d0, g_next, hrad_eq1] using hQg₁_spec D hD
      have hcomp_le : MvPolynomial.eval ![(Dm.maxInDegree : ℝ),
          Dm.toSimpleGraphInclusive.grad 1] Φ₁ ≤
          MvPolynomial.eval ![d0, g_next] (MvPolynomial.eval₂ MvPolynomial.C ![Qd, Qg₁] Φ₁) := by
        rw [SimpleGraph.eval_compPair_aux]
        exact hΦ₁_m.2 _ _ _ _ (Nat.cast_nonneg _) hdm_le
          (Dm.toSimpleGraphInclusive.grad_nonneg 1) hgm_le
      have hsq_le : (Dm.maxInDegree : ℝ) ^ 2 ≤ (MvPolynomial.eval ![d0, g_next] Qd) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hdm_le 2
      change ((canonicalTightStep Dm).maxInDegree : ℝ) ≤ MvPolynomial.eval ![d0, g_next] Qd_next
      simp only [Qd_next, map_add, map_pow]
      exact hstep.2.2.trans (add_le_add (add_le_add hdm_le hsq_le) hcomp_le)
    · obtain ⟨P_comp, hP_mono, hP_spec⟩ :=
        SimpleGraph.exists_poly_gradWithComplexity_le.{u} (2 * r + 1)
      have hP_m := (SimpleGraph.mvPolyNonnegMono_def P_comp) ▸ hP_mono
      obtain ⟨Qg_sub, hQg_sub_mono, hQg_sub_spec⟩ := hQg_all (2 * r + 1)
      let Qg_next : MvPolynomial (Fin 2) ℝ :=
        MvPolynomial.eval₂ MvPolynomial.C ![Qd + MvPolynomial.C 1, Qg_sub] P_comp
      have hQg_next_mono : SimpleGraph.MvPolyNonnegMono Qg_next :=
        hP_mono.compPair (hQd_mono.add (SimpleGraph.mvPolyNonnegMono_C zero_le_one)) hQg_sub_mono
      refine ⟨Qg_next, hQg_next_mono, fun {V} _ D hD ↦ ?_⟩
      have hloop_m := (canonicalTFASeq_tight_and_loopless hD).2 m
      have htight_m := (canonicalTightStep_spec hloop_m).1
      let Dm := canonicalTFASeq D (m + 1)
      let d0 : ℝ := (D.maxInDegree : ℝ)
      let g_rad : ℝ := D.toSimpleGraphInclusive.grad (2 ^ (m + 1) * (r + 1) - 1)
      have hrad_sub_eq : 2 ^ m * (2 * r + 1 + 1) - 1 = 2 ^ (m + 1) * (r + 1) - 1 := by
        have hmul : 2 ^ m * (2 * r + 1 + 1) = 2 ^ (m + 1) * (r + 1) := by ring
        rw [hmul]
      have hle_rad_d : 2 ^ m - 1 ≤ 2 ^ (m + 1) * (r + 1) - 1 := by
        have h1 : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
        have h2 : 2 ^ (m + 1) * 1 ≤ 2 ^ (m + 1) * (r + 1) :=
          Nat.mul_le_mul_left _ (Nat.succ_pos r)
        omega
      have hdm1_le : ((1 * (Dm.maxInDegree + 1) : ℕ) : ℝ) ≤
          MvPolynomial.eval ![d0, g_rad] (Qd + MvPolynomial.C 1) := by
        have hdm_le : (Dm.maxInDegree : ℝ) ≤ MvPolynomial.eval ![d0, g_rad] Qd :=
          (hQd_spec D hD).trans (hQd_m.2 _ _ _ _ (Nat.cast_nonneg _) le_rfl
            (D.toSimpleGraphInclusive.grad_nonneg _)
            (D.toSimpleGraphInclusive.grad_mono_rank hle_rad_d))
        simp only [one_mul, Nat.cast_add, Nat.cast_one, map_add, MvPolynomial.eval_C]
        linarith
      have hgm_sub_le : Dm.toSimpleGraphInclusive.grad (2 * r + 1) ≤
          MvPolynomial.eval ![d0, g_rad] Qg_sub := by
        simpa [d0, g_rad, hrad_sub_eq] using hQg_sub_spec D hD
      change (canonicalTightStep Dm).toSimpleGraphInclusive.grad r ≤
        MvPolynomial.eval ![d0, g_rad] Qg_next
      rw [(canonicalTightStep Dm).toSimpleGraphInclusive.grad_def r]
      calc (canonicalTightStep Dm).toSimpleGraphInclusive.gradWithComplexity r 1
          ≤ Dm.toSimpleGraphInclusive.gradWithComplexity
              (2 * r + 1) (1 * (Dm.maxInDegree + 1)) :=
            htight_m.gradWithComplexity_le hloop_m r 1
        _ ≤ MvPolynomial.eval ![((1 * (Dm.maxInDegree + 1) : ℕ) : ℝ),
              Dm.toSimpleGraphInclusive.grad (2 * r + 1)] P_comp :=
            hP_spec Dm.toSimpleGraphInclusive (1 * (Dm.maxInDegree + 1))
        _ ≤ MvPolynomial.eval ![d0, g_rad] Qg_next := by
            dsimp only [Qg_next]
            rw [SimpleGraph.eval_compPair_aux]
            exact hP_m.2 _ _ _ _ (Nat.cast_nonneg _) hdm1_le
              (Dm.toSimpleGraphInclusive.grad_nonneg _) hgm_sub_le

/-- There exist bivariate polynomials `Q : ℕ → MvPolynomial (Fin 2) ℝ`
nonnegative and monotone on `ℝ_{\ge 0}^2` such that every finite loopless digraph `D` admits a
tight `1`-indexed transitive fraternal augmentation sequence `seq` satisfying
`((seq i).maxInDegree : ℝ) ≤ Q i (D.maxInDegree, D.toSimpleGraphInclusive.grad (2 ^ (i + 1) - 1))`
for all `i ≥ 1`. -/
theorem exists_poly_transFratAugSeq :
    ∃ Q : ℕ → MvPolynomial (Fin 2) ℝ,
      (∀ i : ℕ, 1 ≤ i → SimpleGraph.MvPolyNonnegMono (Q i)) ∧
      ∀ {W : Type u} [Fintype W] (D : Digraph W), D.IsLoopless →
        ∃ seq : ℕ → Digraph W, D.IsTightTransFratAugSeq seq ∧
          ∀ i : ℕ, 1 ≤ i →
            ((seq i).maxInDegree : ℝ) ≤
              MvPolynomial.eval ![(D.maxInDegree : ℝ),
                D.toSimpleGraphInclusive.grad (2 ^ (i + 1) - 1)] (Q i) := by
  let Q : ℕ → MvPolynomial (Fin 2) ℝ := fun i ↦
    Classical.choose (exists_poly_canonicalTFASeq_step.{u} (i - 1)).1
  refine ⟨Q, fun i _ ↦ (Classical.choose_spec (exists_poly_canonicalTFASeq_step.{u} (i - 1)).1).1,
    fun {W} _ D hD ↦ ⟨canonicalTFASeq D,
      (canonicalTFASeq_tight_and_loopless hD).1, fun i hi ↦ ?_⟩⟩
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  dsimp only [Q, Nat.add_sub_cancel]
  have hspec := Classical.choose_spec (exists_poly_canonicalTFASeq_step.{u} m).1
  have hQd_m := (SimpleGraph.mvPolyNonnegMono_def _) ▸ hspec.1
  have hle_rad : 2 ^ m - 1 ≤ 2 ^ (m + 1 + 1) - 1 := by
    have : 2 ^ m ≤ 2 ^ (m + 1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact (hspec.2 D hD).trans (hQd_m.2 _ _ _ _ (Nat.cast_nonneg _) le_rfl
    (D.toSimpleGraphInclusive.grad_nonneg _)
    (D.toSimpleGraphInclusive.grad_mono_rank hle_rad))

end TransitiveFraternalAugmentation

end Digraph

namespace SimpleGraph

/-- If a graph class `𝒞` has bounded expansion, then there exists a function
`g : ℕ → ℕ` such that every `G ∈ 𝒞` admits an orientation `D` (`D.IsOrientationOf G.2`) and a
tight `1`-indexed transitive fraternal augmentation sequence `seq` of `D` with
`(seq i).maxInDegree ≤ g i` for every `i ≥ 1`. -/
theorem HasBoundedExpansion.exists_transFratAugSeq {𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))}
    (h𝒞 : HasBoundedExpansion 𝒞) :
    ∃ g : ℕ → ℕ, ∀ G ∈ 𝒞, ∃ (D : Digraph (Fin G.1)) (seq : ℕ → Digraph (Fin G.1)),
      D.IsOrientationOf G.2 ∧ D.IsTightTransFratAugSeq seq ∧
      ∀ i : ℕ, 1 ≤ i → (seq i).maxInDegree ≤ g i := by
  rw [hasBoundedExpansion_def] at h𝒞
  choose f hf using h𝒞
  obtain ⟨Q, hQ_mono, hQ_spec⟩ := Digraph.exists_poly_transFratAugSeq.{0}
  let f₀ : ℝ := max (f 0) 0
  let g : ℕ → ℕ := fun i ↦
    if hi : 1 ≤ i then
      ⌈MvPolynomial.eval ![(⌈f₀⌉₊ : ℝ), max (f (2 ^ (i + 1) - 1)) 0] (Q i)⌉₊
    else 0
  refine ⟨g, fun G hG ↦ ?_⟩
  have hgrad0 : G.2.grad 0 ≤ (⌈f₀⌉₊ : ℝ) :=
    ((hf 0 G hG).trans (le_max_left _ _)).trans (Nat.le_ceil f₀)
  obtain ⟨D, hD_orient, hD_deg⟩ :=
    (G.2.exists_isOrientationOf_maxInDegree_le_iff_grad_zero_le ⌈f₀⌉₊).mpr hgrad0
  have hD_loop : D.IsLoopless :=
    hD_orient.1.isLoopless
  obtain ⟨seq, hseq_tight, hseq_deg⟩ := hQ_spec D hD_loop
  refine ⟨D, seq, hD_orient, hseq_tight, fun i hi ↦ ?_⟩
  have hQi_m := (mvPolyNonnegMono_def (Q i)) ▸ hQ_mono i hi
  have hundir : D.toSimpleGraphInclusive = G.2 := hD_orient.2
  have hdeg_real : ((seq i).maxInDegree : ℝ) ≤
      MvPolynomial.eval ![(⌈f₀⌉₊ : ℝ), max (f (2 ^ (i + 1) - 1)) 0] (Q i) := by
    have h1 := hseq_deg i hi
    rw [hundir] at h1
    exact h1.trans (hQi_m.2 _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_le.mpr hD_deg)
      (G.2.grad_nonneg _) ((hf _ G hG).trans (le_max_left _ _)))
  simp only [g, hi, ↓reduceDIte]
  exact Nat.cast_le.mp (hdeg_real.trans (Nat.le_ceil _))

end SimpleGraph
