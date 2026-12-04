module

public import PaperLib.Combinatorics.MinDegreeThreshold.Removal

import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Bipartite Supersaturation and Polynomial Graph Removal at Zero Minimum Degree

This module proves the forward direction of Alon's (2002) bipartite characterization of
unrestricted polynomial graph removal (`γ = 0`) on canonical `SimpleGraph` carriers under standard
Lean axioms: every finite `2`-colorable simple graph `H` on a nonempty vertex set satisfies
`H.IsPolyRemovalAdmissible 0`.

## Proof outline

1. When `H = ⊥`, any host graph `G` on `Fin n` containing a copy of `H` satisfies `|W| ≤ n` and
   has at least `n.choose |W| ≥ n ^ |W| / (|W| ^ |W| * |W|!)` edgeless subgraphs of order `|W|`.
2. When `H ≠ ⊥` (`|W| ≥ 2`), `2`-colorability embeds `H` into the balanced complete bipartite
   graph `K_{|W|, |W|}`. Passing to the bipartite double cover of any `H`-free graph `F` on `q ≥ 1`
   vertices and applying the Kővári–Sós–Turán Zarankiewicz bound yields
   `#F.edgeFinset ≤ |W| * q ^ (2 - 1 / |W|)`.
3. Averaging `#(G.induce S).edgeFinset` over `q`-element vertex subsets `S` of `G` with
   `q = ⌈(4 * |W| / ε) ^ |W|⌉₊` forces at least `(ε / 4) * n.choose q` subsets `S` to contain a
   copy of `H`; double-counting `H`-subgraphs across `q`-subsets yields
   `Ω_{|W|}(ε ^ (|W| ^ 2 + 1) * n ^ |W|)` unlabelled copies of `H` in `G`.

## Main declarations

* `SimpleGraph.isPolyRemovalAdmissible_zero_of_colorable_two`: `H.Colorable 2 →
  H.IsPolyRemovalAdmissible 0` for every finite simple graph `H` on a nonempty vertex set `W`.
-/

public section

open scoped Finset

namespace SimpleGraph

private lemma pow_le_pow_mul_factorial_mul_choose {m n : ℕ} (hmn : m ≤ n) :
    n ^ m ≤ m ^ m * m.factorial * n.choose m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    calc
      n ^ m = ∏ _i ∈ Finset.range m, n := by simp
      _ ≤ ∏ i ∈ Finset.range m, (m * (n - i)) := by
        refine Finset.prod_le_prod fun i hi ↦ ?_
        have hi_lt : i < m := Finset.mem_range.mp hi
        have h1 : n + m * i ≤ m * n := by
          calc
            n + m * i ≤ n + (m - 1) * n := by
              refine Nat.add_le_add_left ?_ n
              calc
                m * i = i * m := Nat.mul_comm m i
                _ ≤ (m - 1) * m := Nat.mul_le_mul_right m (by omega)
                _ ≤ (m - 1) * n := Nat.mul_le_mul_left (m - 1) hmn
            _ = (1 + (m - 1)) * n := by rw [Nat.add_mul, Nat.one_mul]
            _ = m * n := by rw [show 1 + (m - 1) = m by omega]
        rw [Nat.mul_sub]
        exact Nat.le_sub_of_add_le h1
      _ = m ^ m * ∏ i ∈ Finset.range m, (n - i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

private lemma choose_le_copyCount_bot {W : Type*} [Fintype W] (n : ℕ) (G : SimpleGraph (Fin n)) :
    n.choose (Fintype.card W) ≤ G.copyCount (⊥ : SimpleGraph W) := by
  classical
  let m := Fintype.card W
  let P := (Finset.univ : Finset (Fin n)).powersetCard m
  let eW := Fintype.equivFin W
  let copyOf : P → (⊥ : SimpleGraph W).Copy G := fun S ↦
    let hS : #S.1 = m := (Finset.mem_powersetCard.mp S.2).2
    let embS : Fin m ≃ S.1 := (S.1.equivFinOfCardEq hS).symm
    Copy.bot ⟨fun w ↦ (embS (eW w)).1,
      fun u v heq ↦ eW.injective (embS.injective (Subtype.ext heq))⟩
  have hverts : ∀ S : P, (copyOf S).toSubgraph.verts = (S.1 : Set (Fin n)) := fun S ↦ by
    ext x
    simp only [Copy.toSubgraph, Subgraph.map_verts, Finset.mem_coe]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨w, _, rfl⟩
      exact ((S.1.equivFinOfCardEq (Finset.mem_powersetCard.mp S.2).2).symm (eW w)).2
    · let hS : #S.1 = m := (Finset.mem_powersetCard.mp S.2).2
      let idx := (S.1.equivFinOfCardEq hS) ⟨x, hx⟩
      refine ⟨eW.symm idx, trivial, ?_⟩
      change ((S.1.equivFinOfCardEq hS).symm (eW (eW.symm idx))).1 = x
      simp [idx]
  have hinj : Function.Injective (fun S : P ↦ (copyOf S).toSubgraph) := fun S₁ S₂ h ↦ by
    have hsub_eq : (copyOf S₁).toSubgraph = (copyOf S₂).toSubgraph := h
    have hv : (S₁.1 : Set (Fin n)) = (S₂.1 : Set (Fin n)) := by
      rw [← hverts S₁, ← hverts S₂, hsub_eq]
    exact Subtype.ext (Finset.coe_injective hv)
  have hsub : Finset.univ.image (fun S : P ↦ (copyOf S).toSubgraph) ⊆
      (Finset.univ : Finset ((⊥ : SimpleGraph W).Copy G)).image Copy.toSubgraph := by
    intro G' hG'
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hG'
    exact Finset.mem_image_of_mem Copy.toSubgraph (Finset.mem_univ (copyOf S))
  calc
    n.choose m = Fintype.card P := by
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ = #(Finset.univ.image fun S : P ↦ (copyOf S).toSubgraph) := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ #((Finset.univ : Finset ((⊥ : SimpleGraph W).Copy G)).image Copy.toSubgraph) :=
      Finset.card_le_card hsub
    _ = G.copyCount (⊥ : SimpleGraph W) :=
      (copyCount_eq_card_image_copyToSubgraph (G := G) (H := (⊥ : SimpleGraph W))).symm

private lemma isPolyRemovalAdmissible_zero_of_eq_bot {W : Type*} [Fintype W] [Nonempty W]
    {H : SimpleGraph W} (hbot : H = ⊥) :
    H.IsPolyRemovalAdmissible 0 := by
  subst hbot
  let m := Fintype.card W
  have hm_pos : 1 ≤ m := Fintype.card_pos
  have hden_ge : (1 : ℝ) ≤ (m : ℝ) ^ m * (m.factorial : ℝ) := by
    have hm1 : 1 ≤ m ^ m * m.factorial :=
      Nat.mul_pos (Nat.pow_pos hm_pos) (Nat.factorial_pos m)
    exact_mod_cast hm1
  have hden_pos : (0 : ℝ) < (m : ℝ) ^ m * (m.factorial : ℝ) := lt_of_lt_of_le zero_lt_one hden_ge
  let μ : ℝ := 1 / ((m : ℝ) ^ m * (m.factorial : ℝ))
  have hμ_pos : 0 < μ := div_pos zero_lt_one hden_pos
  have hμ_le_one : μ ≤ 1 := div_le_one_of_le₀ hden_ge hden_pos.le
  refine ⟨le_rfl, μ, hμ_pos, fun ε hε0 hε1 ↦ ?_⟩
  have hrpow_le : ε ^ (1 / μ) ≤ 1 := Real.rpow_le_one hε0.le hε1 (by positivity)
  have hmul_le : μ * ε ^ (1 / μ) ≤ μ := mul_le_of_le_one_right hμ_pos.le hrpow_le
  refine hmul_le.trans (((⊥ : SimpleGraph W).isGreatest_isRemovalDelta ε 0).2 ?_)
  refine ⟨hμ_pos.le, hμ_le_one, fun n G _ _ ⟨k, hk, f, _⟩ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hm0 : m ≠ 0 := by omega
    simp [m, zero_pow hm0]
  · have hk_pos_R : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk
    have hk_pos : 0 < k := Nat.cast_pos.mp hk_pos_R
    have hmn : m ≤ n := by
      have hle := Fintype.card_le_of_injective (f ⟨0, hk_pos⟩) (f ⟨0, hk_pos⟩).injective
      simpa [m] using hle
    have hchoose : (n : ℝ) ^ m ≤
        ((m : ℝ) ^ m * (m.factorial : ℝ)) * (n.choose m : ℝ) := by
      exact_mod_cast pow_le_pow_mul_factorial_mul_choose hmn
    have hdiv : μ * (n : ℝ) ^ m ≤ (n.choose m : ℝ) := by
      dsimp only [μ]
      rw [one_div_mul_eq_div, div_le_iff₀ hden_pos]
      linarith
    exact hdiv.trans (Nat.cast_le.mpr (choose_le_copyCount_bot n G))

private lemma isContained_completeBipartiteGraph_of_colorable_two {W : Type*} [Fintype W]
    {H : SimpleGraph W} (hc : H.Colorable 2) :
    H ⊑ completeBipartiteGraph (Fin (Fintype.card W)) (Fin (Fintype.card W)) := by
  obtain ⟨C⟩ := hc
  let eW := Fintype.equivFin W
  refine ⟨⟨⟨fun w ↦ if C w = 0 then Sum.inl (eW w) else Sum.inr (eW w), ?_⟩, ?_⟩⟩
  · intro u v huv
    have hne : C u ≠ C v := C.valid huv
    have hfin2 : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0) := by decide
    rcases hfin2 (C u) (C v) hne with ⟨hu0, hv0⟩ | ⟨hu0, hv0⟩ <;> simp [hu0, hv0]
  · intro u v heq
    change (if C u = 0 then Sum.inl (eW u) else Sum.inr (eW u)) =
      (if C v = 0 then Sum.inl (eW v) else Sum.inr (eW v)) at heq
    by_cases hu0 : C u = 0 <;> by_cases hv0 : C v = 0 <;>
      simp only [hu0, hv0, ↓reduceIte] at heq
    · exact eW.injective (Sum.inl.inj heq)
    · nomatch heq
    · nomatch heq
    · exact eW.injective (Sum.inr.inj heq)

private lemma card_edgeFinset_le_of_colorable_two_of_free {W U : Type*} [Fintype W] [Fintype U]
    {H : SimpleGraph W} {F : SimpleGraph U} [DecidableRel F.Adj]
    (hc : H.Colorable 2) (hm : 2 ≤ Fintype.card W) (hq : 1 ≤ Fintype.card U)
    (hfree : H.Free F) :
    (#F.edgeFinset : ℝ) ≤
      (Fintype.card W : ℝ) * (Fintype.card U : ℝ) ^ (2 - (1 : ℝ) / (Fintype.card W : ℝ)) := by
  classical
  let m := Fintype.card W
  let q := Fintype.card U
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hfreeK : (completeBipartiteGraph (Fin m) (Fin m)).Free F := fun hcont ↦
    hfree ((isContained_completeBipartiteGraph_of_colorable_two hc).trans hcont)
  have hfreeDC : (completeBipartiteGraph (Fin m) (Fin m)).Free F.bipartiteDoubleCover :=
    completeBipartiteGraph_isContained_bipartiteDoubleCover.not.mpr hfreeK
  have hkst := card_edgeFinset_le_of_free_completeBipartiteGraph (s := m) (t := m)
    (by omega) (by omega) F.bipartiteDoubleCover_le hfreeDC
  rw [card_edgeFinset_bipartiteDoubleCover, Nat.cast_mul, Nat.cast_ofNat] at hkst
  have hmR : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
  have hqR : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hm1_ge : (1 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have hinv_le : (1 : ℝ) / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hroot_le : ((m : ℝ) - 1) ^ ((1 : ℝ) / (m : ℝ)) ≤ (m : ℝ) := by
    calc
      ((m : ℝ) - 1) ^ ((1 : ℝ) / (m : ℝ)) ≤ ((m : ℝ) - 1) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hm1_ge hinv_le
      _ = (m : ℝ) - 1 := Real.rpow_one _
      _ ≤ (m : ℝ) := by linarith
  have hq_prod : (q : ℝ) * (q : ℝ) ^ (1 - (1 : ℝ) / (m : ℝ)) =
      (q : ℝ) ^ (2 - (1 : ℝ) / (m : ℝ)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (q : ℝ)]
    rw [← Real.rpow_add (by positivity)]
    congr 1; ring
  have hq_le_pow : (q : ℝ) ≤ (q : ℝ) ^ (2 - (1 : ℝ) / (m : ℝ)) := by
    conv_lhs => rw [← Real.rpow_one (q : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hqR (by linarith)
  have hterm1 : ((m : ℝ) - 1) ^ ((1 : ℝ) / (m : ℝ)) * (q : ℝ) *
      (q : ℝ) ^ (1 - (1 : ℝ) / (m : ℝ)) ≤
      (m : ℝ) * (q : ℝ) ^ (2 - (1 : ℝ) / (m : ℝ)) := by
    rw [mul_assoc, hq_prod]
    exact mul_le_mul_of_nonneg_right hroot_le (by positivity)
  have hterm2 : ((m : ℝ) - 1) * (q : ℝ) ≤ (m : ℝ) * (q : ℝ) ^ (2 - (1 : ℝ) / (m : ℝ)) :=
    mul_le_mul (by linarith) hq_le_pow (by positivity) (by positivity)
  change (#F.edgeFinset : ℝ) ≤ (m : ℝ) * (q : ℝ) ^ (2 - (1 : ℝ) / (m : ℝ))
  linarith

private lemma card_filter_subset_powersetCard {n q : ℕ} (A : Finset (Fin n)) (hq : #A ≤ q) :
    #(((Finset.univ : Finset (Fin n)).powersetCard q).filter fun S ↦ A ⊆ S) =
      (n - #A).choose (q - #A) := by
  have hcard_compl : #(Finset.univ \ A) = n - #A := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
  rw [← hcard_compl, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun S _ ↦ S \ A) ?_ ?_ ?_
  · intro S hS
    obtain ⟨hSp, hAS⟩ := Finset.mem_filter.mp hS
    rw [Finset.mem_powersetCard] at hSp ⊢
    exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) le_rfl,
      by rw [Finset.card_sdiff_of_subset hAS, hSp.2]⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have hAS₁ := (Finset.mem_filter.mp hS₁).2
    have hAS₂ := (Finset.mem_filter.mp hS₂).2
    rw [← Finset.sdiff_union_of_subset hAS₁, ← Finset.sdiff_union_of_subset hAS₂, heq]
  · intro T hT
    obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
    have hdisj : Disjoint T A :=
      Finset.disjoint_left.mpr fun x hxT hxA ↦ (Finset.mem_sdiff.mp (hTsub hxT)).2 hxA
    refine ⟨T ∪ A, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩
    rw [Finset.card_union_of_disjoint hdisj, hTcard, Nat.sub_add_cancel hq]

private lemma sum_card_edgeFinset_induce_powersetCard {n q : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hq : 2 ≤ q) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard q,
      #(G.induce (S : Set (Fin n))).edgeFinset) =
      #G.edgeFinset * (n - 2).choose (q - 2) := by
  classical
  let P := (Finset.univ : Finset (Fin n)).powersetCard q
  have hind : ∀ S ∈ P, #(G.induce (S : Set (Fin n))).edgeFinset =
      #(G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S) := fun S _ ↦ by
    refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter, mem_edgeFinset]
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with | _ a b =>
      refine ⟨he, fun v hv ↦ ?_⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact a.2
      · exact b.2
    · exact fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h
    · intro e he
      obtain ⟨heG, heS⟩ := Finset.mem_filter.mp he
      rw [mem_edgeFinset] at heG
      induction e using Sym2.ind with | _ u v =>
      have hu : u ∈ S := heS u (Sym2.mem_mk_left u v)
      have hv : v ∈ S := heS v (Sym2.mem_mk_right u v)
      exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), mem_edgeFinset.mpr heG, rfl⟩
  rw [Finset.sum_congr rfl hind]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have h_edge : ∀ e ∈ G.edgeFinset,
      (∑ S ∈ P, if ∀ v ∈ e, v ∈ S then 1 else 0) = (n - 2).choose (q - 2) := fun e he ↦ by
    rw [← Finset.card_filter]
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := G.ne_of_adj he
    have hfilt : (P.filter fun S ↦ ∀ x ∈ s(u, v), x ∈ S) =
        P.filter fun S ↦ ({u, v} : Finset _) ⊆ S := by
      ext S; simp [Finset.insert_subset_iff]
    rw [hfilt, card_filter_subset_powersetCard ({u, v} : Finset (Fin n))
      (by rw [Finset.card_pair huv]; exact hq), Finset.card_pair huv]
  rw [Finset.sum_congr rfl h_edge, Finset.sum_const, smul_eq_mul]

private lemma card_nonFree_powersetCard_le_copyCount_mul {W : Type*} [Fintype W] {n q : ℕ}
    (H : SimpleGraph W) (G : SimpleGraph (Fin n))
    [DecidablePred fun S : Finset (Fin n) ↦ ¬ H.Free (G.induce (S : Set (Fin n)))]
    (hmq : Fintype.card W ≤ q) :
    #(((Finset.univ : Finset (Fin n)).powersetCard q).filter
      fun S : Finset (Fin n) ↦ ¬ H.Free (G.induce (S : Set (Fin n)))) ≤
      G.copyCount H * (n - Fintype.card W).choose (q - Fintype.card W) := by
  let m := Fintype.card W
  let P := (Finset.univ : Finset (Fin n)).powersetCard q
  let Hset := P.filter fun S : Finset (Fin n) ↦ ¬ H.Free (G.induce (S : Set (Fin n)))
  change #Hset ≤ G.copyCount H * (n - m).choose (q - m)
  classical
  let Cset := (Finset.univ : Finset (H.Copy G)).image Copy.toSubgraph
  have hsub : Hset ⊆ Cset.biUnion fun G' ↦
      P.filter fun S : Finset (Fin n) ↦ G'.verts.toFinset ⊆ S := by
    intro S hS
    obtain ⟨hSP, hnotfree⟩ := Finset.mem_filter.mp hS
    rw [not_free] at hnotfree
    obtain ⟨φ⟩ := hnotfree
    let ψ : H.Copy G := (Embedding.induce (S : Set (Fin n))).toCopy.comp φ
    refine Finset.mem_biUnion.mpr ⟨ψ.toSubgraph,
      Finset.mem_image_of_mem Copy.toSubgraph (Finset.mem_univ ψ),
      Finset.mem_filter.mpr ⟨hSP, fun v hv ↦ ?_⟩⟩
    rw [Set.mem_toFinset] at hv
    obtain ⟨w, _, rfl⟩ := hv
    exact (φ w).2
  have hcard_C : #Cset = G.copyCount H :=
    (copyCount_eq_card_image_copyToSubgraph (G := G) (H := H)).symm
  calc
    #Hset ≤ #(Cset.biUnion fun G' ↦ P.filter fun S : Finset (Fin n) ↦ G'.verts.toFinset ⊆ S) :=
      Finset.card_le_card hsub
    _ ≤ ∑ G' ∈ Cset, #(P.filter fun S : Finset (Fin n) ↦ G'.verts.toFinset ⊆ S) :=
      Finset.card_biUnion_le
    _ = ∑ _G' ∈ Cset, (n - m).choose (q - m) := by
      refine Finset.sum_congr rfl fun G' hG' ↦ ?_
      obtain ⟨ψ, _, rfl⟩ := Finset.mem_image.mp hG'
      have hcard_verts : #ψ.toSubgraph.verts.toFinset = m := by
        rw [Set.toFinset_card]
        simpa [m] using (Fintype.card_congr ψ.isoToSubgraph.toEquiv).symm
      rw [card_filter_subset_powersetCard ψ.toSubgraph.verts.toFinset (hcard_verts ▸ hmq),
        hcard_verts]
    _ = G.copyCount H * (n - m).choose (q - m) := by
      rw [Finset.sum_const, smul_eq_mul, hcard_C]

private lemma mul_choose_le_copyCount_mul_choose_of_colorable_two {W : Type*} [Fintype W]
    {H : SimpleGraph W} (hc : H.Colorable 2) (hm2 : 2 ≤ Fintype.card W)
    {n q : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hq2 : 2 ≤ q) (hmq : Fintype.card W ≤ q) (hnq : q ≤ n)
    (hq_ge_pow : (4 * (Fintype.card W : ℝ) / ε) ^ Fintype.card W ≤ (q : ℝ))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG_edges : ε * (n : ℝ) ^ 2 ≤ (#G.edgeFinset : ℝ)) :
    (ε / 4) * (n.choose (Fintype.card W) : ℝ) ≤
      (G.copyCount H : ℝ) * (q.choose (Fintype.card W) : ℝ) := by
  classical
  let m := Fintype.card W
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let P := (Finset.univ : Finset (Fin n)).powersetCard q
  let Hset := P.filter fun S : Finset (Fin n) ↦ ¬ H.Free (G.induce (S : Set (Fin n)))
  have hP_card : #P = n.choose q := by simp [P]
  have hchoose_q_pos : (0 : ℝ) < (n.choose q : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnq)
  have hsum_edges_ge :
      (ε / 2) * (q : ℝ) ^ 2 * (n.choose q : ℝ) ≤
        ∑ S ∈ P, (#(G.induce (S : Set (Fin n))).edgeFinset : ℝ) := by
    have hsum_id : (∑ S ∈ P, (#(G.induce (S : Set (Fin n))).edgeFinset : ℝ)) =
        (#G.edgeFinset : ℝ) * ((n - 2).choose (q - 2) : ℝ) := by
      exact_mod_cast sum_card_edgeFinset_induce_powersetCard G hq2
    rw [hsum_id]
    have hcmul : (n.choose q : ℝ) * (q.choose 2 : ℝ) =
        (n.choose 2 : ℝ) * ((n - 2).choose (q - 2) : ℝ) := by
      exact_mod_cast Nat.choose_mul (n := n) hq2
    have hq2_ge : (q : ℝ) ^ 2 ≤ 4 * (q.choose 2 : ℝ) := by
      have hnat : q ^ 2 ≤ 4 * q.choose 2 := by
        rw [Nat.choose_two_right]
        have hq_even : 2 * ((q * (q - 1)) / 2) = q * (q - 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd
        have hq_sq : q ^ 2 ≤ 2 * (q * (q - 1)) := by
          have hsub : q * 2 ≤ q * q := Nat.mul_le_mul_left q hq2
          rw [sq, Nat.mul_sub_left_distrib, Nat.mul_one]; omega
        omega
      exact_mod_cast hnat
    have hn2_le : 2 * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hnat : 2 * n.choose 2 ≤ n ^ 2 := by
        rw [Nat.choose_two_right, sq]
        exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
      exact_mod_cast hnat
    have hn2_pos : (0 : ℝ) < (n.choose 2 : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (hq2.trans hnq))
    rw [← mul_le_mul_iff_left₀ hn2_pos]
    calc
      (ε / 2) * (q : ℝ) ^ 2 * (n.choose q : ℝ) * (n.choose 2 : ℝ)
        = (ε * (2 * (n.choose 2 : ℝ))) * ((1 / 4 : ℝ) * (q : ℝ) ^ 2) *
            (n.choose q : ℝ) := by ring
      _ ≤ (ε * (n : ℝ) ^ 2) * (q.choose 2 : ℝ) * (n.choose q : ℝ) := by
        gcongr
        · linarith
      _ ≤ (#G.edgeFinset : ℝ) * (q.choose 2 : ℝ) * (n.choose q : ℝ) := by gcongr
      _ = (#G.edgeFinset : ℝ) * ((n.choose q : ℝ) * (q.choose 2 : ℝ)) := by ring
      _ = (#G.edgeFinset : ℝ) * ((n - 2).choose (q - 2) : ℝ) * (n.choose 2 : ℝ) := by
        rw [hcmul]; ring
  have hkst_q : (m : ℝ) * (q : ℝ) ^ (2 - (1 : ℝ) / (m : ℝ)) ≤ (ε / 4) * (q : ℝ) ^ 2 := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have h1m : (4 * (m : ℝ) / ε) ≤ (q : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
      have hr := Real.rpow_le_rpow (by positivity) hq_ge_pow (by positivity : 0 ≤ (1 : ℝ) / m)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hm_pos.ne', Real.rpow_one] at hr
    have hmul : (m : ℝ) ≤ (ε / 4) * (q : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
      have := (div_le_iff₀ hε0).mp (by linarith [h1m] : (4 * (m : ℝ)) / ε ≤
        (q : ℝ) ^ ((1 : ℝ) / (m : ℝ)))
      linarith
    calc
      (m : ℝ) * (q : ℝ) ^ (2 - (1 : ℝ) / (m : ℝ))
        ≤ ((ε / 4) * (q : ℝ) ^ ((1 : ℝ) / (m : ℝ))) *
            (q : ℝ) ^ (2 - (1 : ℝ) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = (ε / 4) * ((q : ℝ) ^ ((1 : ℝ) / (m : ℝ)) *
            (q : ℝ) ^ (2 - (1 : ℝ) / (m : ℝ))) := by ring
      _ = (ε / 4) * (q : ℝ) ^ 2 := by
        rw [← Real.rpow_add hq_pos, add_sub_cancel, Real.rpow_two]
  have hsum_edges_le :
      (∑ S ∈ P, (#(G.induce (S : Set (Fin n))).edgeFinset : ℝ)) ≤
        (ε / 4) * (q : ℝ) ^ 2 * (n.choose q : ℝ) + (q : ℝ) ^ 2 * (#Hset : ℝ) := by
    have hterm : ∀ S ∈ P, (#(G.induce (S : Set (Fin n))).edgeFinset : ℝ) ≤
        (ε / 4) * (q : ℝ) ^ 2 + (if S ∈ Hset then (q : ℝ) ^ 2 else 0) := fun S hSP ↦ by
      have hcardS : Fintype.card (S : Set (Fin n)) = q := by
        simpa using (Finset.mem_powersetCard.mp hSP).2
      by_cases hSH : S ∈ Hset
      · simp only [hSH, ↓reduceIte]
        have hle_q2 : #(G.induce (S : Set (Fin n))).edgeFinset ≤ q ^ 2 := by
          have h1 := (G.induce (S : Set (Fin n))).card_edgeFinset_le_card_choose_two
          rw [hcardS, Nat.choose_two_right] at h1
          exact h1.trans ((Nat.div_le_self _ 2).trans
            (by rw [sq]; exact Nat.mul_le_mul_left q (Nat.sub_le q 1)))
        have hle_R : (#(G.induce (S : Set (Fin n))).edgeFinset : ℝ) ≤ (q : ℝ) ^ 2 := by
          exact_mod_cast hle_q2
        linarith [show (0 : ℝ) ≤ (ε / 4) * (q : ℝ) ^ 2 by positivity]
      · simp only [hSH, ↓reduceIte, add_zero]
        have hfreeS : H.Free (G.induce (S : Set (Fin n))) := fun hcont ↦
          hSH (Finset.mem_filter.mpr ⟨hSP, not_free.mpr hcont⟩)
        have hk := card_edgeFinset_le_of_colorable_two_of_free hc hm2
          (by omega : 1 ≤ Fintype.card (S : Set (Fin n))) hfreeS
        rw [hcardS] at hk
        exact hk.trans hkst_q
    calc
      (∑ S ∈ P, (#(G.induce (S : Set (Fin n))).edgeFinset : ℝ))
        ≤ ∑ S ∈ P, ((ε / 4) * (q : ℝ) ^ 2 + (if S ∈ Hset then (q : ℝ) ^ 2 else 0)) :=
          Finset.sum_le_sum hterm
      _ = (ε / 4) * (q : ℝ) ^ 2 * (#P : ℝ) +
            ∑ S ∈ P, (if S ∈ Hset then (q : ℝ) ^ 2 else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (#P : ℝ)]
      _ = (ε / 4) * (q : ℝ) ^ 2 * (n.choose q : ℝ) + (q : ℝ) ^ 2 * (#Hset : ℝ) := by
        rw [hP_card, ← Finset.sum_filter]
        have hHP : P.filter (· ∈ Hset) = Hset := by
          ext S; simp only [Finset.mem_filter, Hset, and_self_left]
        rw [hHP, Finset.sum_const, nsmul_eq_mul, mul_comm (#Hset : ℝ)]
  have hHset_ge : (ε / 4) * (n.choose q : ℝ) ≤ (#Hset : ℝ) := by
    have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
    nlinarith [hsum_edges_ge, hsum_edges_le]
  have hHset_le : (#Hset : ℝ) ≤
      (G.copyCount H : ℝ) * ((n - m).choose (q - m) : ℝ) := by
    exact_mod_cast card_nonFree_powersetCard_le_copyCount_mul H G hmq
  have hcmul_m : (n.choose q : ℝ) * (q.choose m : ℝ) =
      (n.choose m : ℝ) * ((n - m).choose (q - m) : ℝ) := by
    exact_mod_cast Nat.choose_mul hmq
  change (ε / 4) * (n.choose m : ℝ) ≤ (G.copyCount H : ℝ) * (q.choose m : ℝ)
  rw [← mul_le_mul_iff_left₀ hchoose_q_pos]
  calc
    (ε / 4) * (n.choose m : ℝ) * (n.choose q : ℝ)
      = ((ε / 4) * (n.choose q : ℝ)) * (n.choose m : ℝ) := by ring
    _ ≤ (#Hset : ℝ) * (n.choose m : ℝ) :=
      mul_le_mul_of_nonneg_right hHset_ge (Nat.cast_nonneg _)
    _ ≤ (G.copyCount H : ℝ) * ((n - m).choose (q - m) : ℝ) * (n.choose m : ℝ) :=
      mul_le_mul_of_nonneg_right hHset_le (Nat.cast_nonneg _)
    _ = (G.copyCount H : ℝ) * ((n.choose m : ℝ) * ((n - m).choose (q - m) : ℝ)) := by ring
    _ = (G.copyCount H : ℝ) * (q.choose m : ℝ) * (n.choose q : ℝ) := by
      rw [← hcmul_m]; ring

/-- **Bipartite polynomial removal upper bound (Alon 2002, forward direction)**: for every
`2`-colorable finite simple graph `H` on a nonempty vertex set `W`, `0` is polynomial-removal
admissible for `H`. -/
theorem isPolyRemovalAdmissible_zero_of_colorable_two {W : Type*} [Fintype W] [Nonempty W]
    {H : SimpleGraph W} (hc : H.Colorable 2) :
    H.IsPolyRemovalAdmissible 0 := by
  classical
  by_cases hbot : H = ⊥
  · exact isPolyRemovalAdmissible_zero_of_eq_bot hbot
  · have hH_edge : H.edgeSet.Nonempty := edgeSet_nonempty.mpr hbot
    let m := Fintype.card W
    have hm2 : 2 ≤ m := by
      obtain ⟨e, he⟩ := hH_edge
      induction e using Sym2.ind with | _ u v =>
      exact Fintype.one_lt_card_iff.mpr ⟨u, v, H.ne_of_adj he⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    let C₀ : ℝ := 4 * (8 * (m : ℝ)) ^ (m ^ 2) * (m : ℝ) ^ m * (m.factorial : ℝ)
    have hC₀_ge1 : 1 ≤ C₀ := by
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (by omega)
      have hp1 : (1 : ℝ) ≤ (8 * (m : ℝ)) ^ (m ^ 2) := one_le_pow₀ (by linarith)
      have hp2 : (1 : ℝ) ≤ (m : ℝ) ^ m := one_le_pow₀ hm1R
      have hf : (1 : ℝ) ≤ (m.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos m)
      have h12 : (1 : ℝ) ≤ (8 * (m : ℝ)) ^ (m ^ 2) * (m : ℝ) ^ m :=
        one_le_mul_of_one_le_of_one_le hp1 hp2
      have h123 : (1 : ℝ) ≤ (8 * (m : ℝ)) ^ (m ^ 2) * (m : ℝ) ^ m * (m.factorial : ℝ) :=
        one_le_mul_of_one_le_of_one_le h12 hf
      dsimp [C₀]; linarith
    have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀_ge1
    let E : ℕ := m ^ 2 + 1
    let μ : ℝ := min (1 / C₀) (1 / (E : ℝ))
    have hμ_pos : 0 < μ :=
      lt_min (div_pos zero_lt_one hC₀_pos) (div_pos zero_lt_one (by positivity))
    refine ⟨le_rfl, μ, hμ_pos, fun ε hε0 hε1 ↦ ?_⟩
    have hexp_ge : (E : ℝ) ≤ 1 / μ := by
      have hμ_le : μ ≤ 1 / (E : ℝ) := min_le_right _ _
      exact (le_div_iff₀ hμ_pos).mpr ((mul_le_mul_of_nonneg_left hμ_le (by positivity)).trans_eq
        (mul_one_div_cancel (by positivity)))
    have hrpow_le : ε ^ (1 / μ) ≤ ε ^ E := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hexp_ge
    have hδ_le_one : (1 / C₀) * ε ^ E ≤ 1 := by
      calc
        (1 / C₀) * ε ^ E ≤ 1 * 1 :=
          mul_le_mul (div_le_one_of_le₀ hC₀_ge1 hC₀_pos.le) (pow_le_one₀ hε0.le hε1)
            (by positivity) zero_le_one
        _ = 1 := one_mul 1
    have hμ_rpow : μ * ε ^ (1 / μ) ≤ (1 / C₀) * ε ^ E :=
      mul_le_mul (min_le_left _ _) hrpow_le (by positivity) (by positivity)
    refine hμ_rpow.trans ((H.isGreatest_isRemovalDelta ε 0).2 ?_)
    refine ⟨by positivity, hδ_le_one, fun n G _ _ ⟨k, hk, hcopies⟩ ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hm0 : m ≠ 0 := by omega
      simp [m, zero_pow hm0]
    · have hk_pos : 0 < k := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hk)
      let q : ℕ := ⌈(4 * (m : ℝ) / ε) ^ m⌉₊
      have hq_ge_pow : (4 * (m : ℝ) / ε) ^ m ≤ (q : ℝ) := Nat.le_ceil _
      have hmq : m ≤ q := by
        have hm_le_base : (m : ℝ) ≤ 4 * (m : ℝ) / ε := by
          rw [le_div_iff₀ hε0]; nlinarith
        have hm_le_pow : (m : ℝ) ≤ (4 * (m : ℝ) / ε) ^ m := by
          calc
            (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (m : ℝ) ^ m := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ m)) (by omega)
            _ ≤ (4 * (m : ℝ) / ε) ^ m := pow_le_pow_left₀ hm_pos.le hm_le_base m
        exact_mod_cast hm_le_pow.trans hq_ge_pow
      have hq_upper : (q : ℝ) ≤ (8 * (m : ℝ) / ε) ^ m := by
        have hlt1 : (q : ℝ) < (4 * (m : ℝ) / ε) ^ m + 1 := Nat.ceil_lt_add_one (by positivity)
        have hbase_ge1 : (1 : ℝ) ≤ (4 * (m : ℝ) / ε) ^ m :=
          one_le_pow₀ (by
            rw [le_div_iff₀ hε0]
            nlinarith [show (2 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm2])
        have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
        calc
          (q : ℝ) ≤ 2 * (4 * (m : ℝ) / ε) ^ m := by linarith
          _ ≤ (2 : ℝ) ^ m * (4 * (m : ℝ) / ε) ^ m :=
            mul_le_mul_of_nonneg_right h2pow (by positivity)
          _ = (8 * (m : ℝ) / ε) ^ m := by rw [← mul_pow]; congr 1; ring
      have hqm_upper : (q : ℝ) ^ m ≤ (8 * (m : ℝ)) ^ (m ^ 2) / ε ^ (m ^ 2) := by
        calc
          (q : ℝ) ^ m ≤ ((8 * (m : ℝ) / ε) ^ m) ^ m :=
            pow_le_pow_left₀ (Nat.cast_nonneg q) hq_upper m
          _ = (8 * (m : ℝ) / ε) ^ (m ^ 2) := by rw [← pow_mul, sq]
          _ = (8 * (m : ℝ)) ^ (m ^ 2) / ε ^ (m ^ 2) := div_pow _ _ _
      by_cases hnq : n < q
      · have hcop_ge1 : (1 : ℝ) ≤ (G.copyCount H : ℝ) := by
          exact_mod_cast hk_pos.trans_le (hcopies.le_copyCount hH_edge)
        have hnm_le : (n : ℝ) ^ m ≤ (q : ℝ) ^ m :=
          pow_le_pow_left₀ (Nat.cast_nonneg n) (Nat.cast_le.mpr hnq.le) m
        have hprod : (n : ℝ) ^ m * ε ^ (m ^ 2) ≤ (8 * (m : ℝ)) ^ (m ^ 2) :=
          (le_div_iff₀ (pow_pos hε0 _)).mp (hnm_le.trans hqm_upper)
        have h1_ge : (1 / C₀) * ε ^ E * (n : ℝ) ^ m ≤ 1 := by
          rw [one_div_mul_eq_div, div_mul_eq_mul_div, div_le_one hC₀_pos]
          have hεE : ε ^ E = ε * ε ^ (m ^ 2) := by dsimp [E]; rw [pow_add, pow_one, mul_comm]
          rw [hεE]
          calc
            ε * ε ^ (m ^ 2) * (n : ℝ) ^ m = ε * ((n : ℝ) ^ m * ε ^ (m ^ 2)) := by ring
            _ ≤ 1 * (8 * (m : ℝ)) ^ (m ^ 2) := mul_le_mul hε1 hprod (by positivity) zero_le_one
            _ ≤ C₀ := by
              dsimp [C₀]
              have hm_fac : (1 : ℝ) ≤ (m : ℝ) ^ m * (m.factorial : ℝ) := by
                exact_mod_cast Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.factorial_pos m)
              nlinarith [show (0 : ℝ) < (8 * (m : ℝ)) ^ (m ^ 2) by positivity]
        exact h1_ge.trans hcop_ge1
      · push Not at hnq
        have hG_edges : ε * (n : ℝ) ^ 2 ≤ (#G.edgeFinset : ℝ) := by
          have h1 : k ≤ #G.edgeFinset :=
            (le_mul_of_one_le_right (Nat.zero_le k)
              (Finset.card_pos.mpr (by simpa using hH_edge))).trans hcopies.mul_card_edgeFinset_le
          exact hk.trans (Nat.cast_le.mpr h1)
        have hcop_choose := mul_choose_le_copyCount_mul_choose_of_colorable_two hc hm2 hε0
          (hm2.trans hmq) hmq hnq hq_ge_pow G hG_edges
        have hq_choose_le : (q.choose m : ℝ) ≤ (q : ℝ) ^ m := by
          have hnat : q.choose m ≤ q ^ m :=
            (Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)).trans
              ((Nat.descFactorial_eq_factorial_mul_choose q m).symm.trans_le
                (Nat.descFactorial_le_pow q m))
          exact_mod_cast hnat
        have hn_choose_ge :
            (n : ℝ) ^ m ≤ ((m : ℝ) ^ m * (m.factorial : ℝ)) * (n.choose m : ℝ) := by
          exact_mod_cast pow_le_pow_mul_factorial_mul_choose (hmq.trans hnq)
        have hfinal : (n : ℝ) ^ m * (ε * ε ^ (m ^ 2)) ≤ C₀ * (G.copyCount H : ℝ) := by
          have h1 : (ε / 4) * (n : ℝ) ^ m ≤
              ((m : ℝ) ^ m * (m.factorial : ℝ)) * ((G.copyCount H : ℝ) * (q : ℝ) ^ m) := by
            calc
              (ε / 4) * (n : ℝ) ^ m
                ≤ (ε / 4) * (((m : ℝ) ^ m * (m.factorial : ℝ)) * (n.choose m : ℝ)) :=
                  mul_le_mul_of_nonneg_left hn_choose_ge (by positivity)
              _ = ((m : ℝ) ^ m * (m.factorial : ℝ)) * ((ε / 4) * (n.choose m : ℝ)) := by ring
              _ ≤ ((m : ℝ) ^ m * (m.factorial : ℝ)) *
                    ((G.copyCount H : ℝ) * (q.choose m : ℝ)) :=
                  mul_le_mul_of_nonneg_left hcop_choose (by positivity)
              _ ≤ ((m : ℝ) ^ m * (m.factorial : ℝ)) * ((G.copyCount H : ℝ) * (q : ℝ) ^ m) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hq_choose_le (Nat.cast_nonneg _)) (by positivity)
          have h2 : (ε / 4) * (n : ℝ) ^ m * ε ^ (m ^ 2) ≤
              ((m : ℝ) ^ m * (m.factorial : ℝ)) *
                ((G.copyCount H : ℝ) * (8 * (m : ℝ)) ^ (m ^ 2)) := by
            calc
              (ε / 4) * (n : ℝ) ^ m * ε ^ (m ^ 2)
                ≤ ((m : ℝ) ^ m * (m.factorial : ℝ)) * ((G.copyCount H : ℝ) * (q : ℝ) ^ m) *
                    ε ^ (m ^ 2) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = ((m : ℝ) ^ m * (m.factorial : ℝ)) *
                    ((G.copyCount H : ℝ) * ((q : ℝ) ^ m * ε ^ (m ^ 2))) := by ring
              _ ≤ ((m : ℝ) ^ m * (m.factorial : ℝ)) *
                    ((G.copyCount H : ℝ) * (8 * (m : ℝ)) ^ (m ^ 2)) := by
                gcongr
                exact (le_div_iff₀ (pow_pos hε0 _)).mp hqm_upper
          dsimp [C₀]
          linarith
        rw [one_div_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ hC₀_pos]
        have hεE : ε ^ E = ε * ε ^ (m ^ 2) := by dsimp [E]; rw [pow_add, pow_one, mul_comm]
        rw [hεE]
        linarith

end SimpleGraph
