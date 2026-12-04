/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Dimension.Product

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Fin.Tuple

/-!
# Direct Products of Standard Examples and Exact Absorbency

This module proves Trotter's 1985 exact product-dimension formula for standard examples and
determines their exact chain-product absorbency under standard Lean axioms:

1. **Upper bound via Boolean hypercube embedding and two-chain absorption**: for $m \ge 3$, $S_m$
   order-embeds into the Boolean hypercube $\mathbf{2}^m \simeq_o (\mathbf{2} \times \mathbf{2})
   \times \mathbf{2}^{m - 2}$ by sending minimal elements $a_i$ to singletons and maximal
   elements $b_j$ to co-singletons, yielding $\dim(S_n \times S_m) \le n + m - 2$ for $n, m \ge 3$
   from two-chain absorption (`Order.posetDim_fin_two_prod_fin_two_prod_standardExample`).
2. **Trotter's lower bound and exact dimension of $S_n \times S_m$**: classifying each linear
   extension in a $d$-realizer of $S_n \times S_m$ according to the subgrid pairs $(i, j)$ whose
   diagonal inversion $(b_i, b_j) <_{L_r} (a_i, a_j)$ it realizes partitions `[d] = R ⊔ C ⊔ W`, and
   either an uncovered subgrid yields $n + m - 1 \le d$ or a fully covered coordinate feeds a
   double-counting bound over off-diagonal triples `(i, k, j)` forcing $n + m - 2 \le d$.
3. **Bergman's absorbency bound and exact absorbency of $S_n$**: whenever a finite partial order
   $P$ absorbs $k$ finite nonempty chains, any finite nonempty partial order $Q$ satisfies
   $\dim(P \times Q) \le \dim(P) + \max(\dim(Q) - k, 0)$, whence $\dim(S_n \times S_n) = 2n - 2$
   forces $\mathrm{abs}(S_n) = 2$ for every $n \ge 3$.

## Main results

- `Order.posetDim_standardExample_prod`: Trotter's theorem $\dim(S_n \times S_m) = n + m - 2$ for
  all $n, m \ge 3$.
- `Order.posetDim_standardExample_prod_self`: self-product formula $\dim(S_n \times S_n) = 2n - 2$
  for $n \ge 3$.
- `Order.posetDim_prod_le_add_sub_of_absorbsChainArity`,
  `Order.posetDim_prod_le_add_sub_posetAbsorbency`: Bergman's absorbency upper bound
  $\dim(P \times Q) \le \dim(P) + \max(\dim(Q) - k, 0)$ and its specialization to
  `posetAbsorbency P`.
- `Order.posetAbsorbency_standardExample`: exact absorbency $\mathrm{abs}(S_n) = 2$ for $n \ge 3$.

## References

* W. T. Trotter, *The dimension of the Cartesian product of partial orders*, Discrete Math. 53
  (1985), 255–263, `doi:10.1016/0012-365x(85)90146-3`.
* W. T. Trotter, *Combinatorics and Partially Ordered Sets: Dimension Theory*, Johns Hopkins
  University Press, Baltimore, MD, 1992, `ISBN 0-8018-4425-8`, `Zbl 0764.05001`.
* G. M. Bergman, *Some frustrating questions on dimensions of products of posets*,
  `arXiv:2312.12615`, `doi:10.48550/arxiv.2312.12615`, 2023.

## Tags

order dimension, standard example, direct product, absorbency
-/

public section

namespace Order

/-! ### Private upper-bound embeddings and coordinate splitting -/

section UpperBound

private lemma exists_fin_ne_ne {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  by_cases h0 : (⟨0, by omega⟩ : Fin n) ≠ i ∧ (⟨0, by omega⟩ : Fin n) ≠ j
  · exact ⟨⟨0, by omega⟩, h0⟩
  · by_cases h1 : (⟨1, by omega⟩ : Fin n) ≠ i ∧ (⟨1, by omega⟩ : Fin n) ≠ j
    · exact ⟨⟨1, by omega⟩, h1⟩
    · refine ⟨⟨2, by omega⟩, ?_⟩
      simp only [ne_eq, Fin.ext_iff] at h0 h1 ⊢; omega

private def standardExampleEmbedPiFinTwo {m : ℕ} (hm : 3 ≤ m) :
    StandardExample m ↪o (Fin m → Fin 2) := by
  let f : StandardExample m → Fin m → Fin 2 := fun x k ↦
    if x.upper then (if x.idx = k then 0 else 1) else (if x.idx = k then 1 else 0)
  refine OrderEmbedding.ofMapLEIff f fun x y ↦ ?_
  rcases StandardExample.eq_atom_or_coatom x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases StandardExample.eq_atom_or_coatom y with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp only [StandardExample.atom_le_atom_iff]
    refine ⟨fun h ↦ by_contra fun hij ↦ ?_, fun h ↦ h ▸ le_rfl⟩
    have hi := h i; have hji : j ≠ i := Ne.symm hij
    simp only [f, StandardExample.upper_atom, StandardExample.idx_atom, Bool.false_eq_true,
      ↓reduceIte, hji] at hi; omega
  · simp only [StandardExample.atom_le_coatom_iff]
    refine ⟨fun h hij ↦ ?_, fun hij k ↦ ?_⟩
    · subst hij; have hi := h i
      simp only [f, StandardExample.upper_atom, StandardExample.idx_atom,
        StandardExample.upper_coatom, StandardExample.idx_coatom, Bool.false_eq_true,
        ↓reduceIte] at hi; omega
    · by_cases hik : i = k
      · subst hik; simp [f, hij.symm]
      · by_cases hjk : j = k <;> simp [f, hik, hjk]
  · simp only [StandardExample.not_coatom_le_atom, iff_false]; intro h
    obtain ⟨k, hki, hkj⟩ := exists_fin_ne_ne hm i j; have hk := h k
    simp only [f, StandardExample.upper_coatom, StandardExample.idx_coatom,
      StandardExample.upper_atom, StandardExample.idx_atom, Bool.false_eq_true, ↓reduceIte,
      hki.symm, hkj.symm] at hk; omega
  · simp only [StandardExample.coatom_le_coatom_iff]
    refine ⟨fun h ↦ by_contra fun hij ↦ ?_, fun h ↦ h ▸ le_rfl⟩
    have hj := h j
    simp only [f, StandardExample.upper_coatom, StandardExample.idx_coatom, ↓reduceIte,
      hij] at hj; omega

private def piFinAddOrderIso {a b d : ℕ} (h : a + b = d) (α : Type*) [Preorder α] :
    (Fin d → α) ≃o (Fin a → α) × (Fin b → α) where
  toFun f := (fun i ↦ f ⟨i.val, by omega⟩, fun j ↦ f ⟨a + j.val, by omega⟩)
  invFun p k := if hk : k.val < a then p.1 ⟨k.val, hk⟩ else p.2 ⟨k.val - a, by omega⟩
  left_inv f := funext fun k ↦ by
    dsimp only; split_ifs with hk
    · rfl
    · congr 1; exact Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hk))
  right_inv p := Prod.ext (funext fun i ↦ by simp [i.isLt]) (funext fun j ↦ by
    have hj : ¬ a + j.val < a := by omega
    dsimp only; simp only [hj, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta])
  map_rel_iff' := fun {f g} ↦ ⟨fun ⟨h1, h2⟩ k ↦ by
    by_cases hk : k.val < a
    · exact h1 ⟨k.val, hk⟩
    · have hk' : k = ⟨a + (k.val - a), by omega⟩ :=
        Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hk)).symm
      rw [hk']
      exact h2 ⟨k.val - a, by omega⟩,
    fun hle ↦ ⟨fun i ↦ hle _, fun j ↦ hle _⟩⟩

private def prodCongrOrderEmbedding {A B C D : Type*} [PartialOrder A] [Preorder B]
    [PartialOrder C] [Preorder D] (f : A ↪o B) (g : C ↪o D) : A × C ↪o B × D :=
  OrderEmbedding.ofMapLEIff (fun (ac : A × C) ↦ (f ac.1, g ac.2)) fun _ _ ↦
    Prod.mk_le_mk.trans ((and_congr f.le_iff_le g.le_iff_le).trans Prod.mk_le_mk.symm)

private lemma posetDim_standardExample_prod_le {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    posetDim (StandardExample n × StandardExample m) ≤ n + m - 2 := by
  let isoM : (Fin m → Fin 2) ≃o (Fin 2 × Fin 2) × (Fin (m - 2) → Fin 2) :=
    (piFinAddOrderIso (by omega : 2 + (m - 2) = m) (Fin 2)).trans
      (OrderIso.prodCongr (OrderIso.piFinTwoIso fun _ ↦ Fin 2) (OrderIso.refl _))
  let embM : StandardExample m ↪o (Fin 2 × Fin 2) × (Fin (m - 2) → Fin 2) :=
    (standardExampleEmbedPiFinTwo hm).trans isoM.toOrderEmbedding
  let assoc := (OrderIso.prodAssoc (StandardExample n) (Fin 2 × Fin 2)
    (Fin (m - 2) → Fin 2)).symm
  let swap := OrderIso.prodCongr
    (OrderIso.prodComm (α := StandardExample n) (β := Fin 2 × Fin 2))
    (OrderIso.refl (Fin (m - 2) → Fin 2))
  let emb : StandardExample n × StandardExample m ↪o
      ((Fin 2 × Fin 2) × StandardExample n) × (Fin (m - 2) → Fin 2) :=
    (prodCongrOrderEmbedding (OrderIso.refl (StandardExample n)).toOrderEmbedding embM).trans
      (assoc.trans swap).toOrderEmbedding
  have hle := emb.posetDim_le.trans (posetDim_prod_le _ _)
  rw [posetDim_fin_two_prod_fin_two_prod_standardExample hn, posetDim_pi_fin_two] at hle
  omega

end UpperBound

/-! ### Private lower-bound machinery for Trotter's theorem -/

section LowerBound

private abbrev ProdRel (n m d : ℕ) : Type :=
  Fin d → StandardExample n × StandardExample m → StandardExample n × StandardExample m → Prop

private lemma not_two_pair_cycle {n m d : ℕ} {L : ProdRel n m d} (hL : IsRealizer L)
    {r : Fin d} {i₁ k₁ i₂ k₂ : Fin n} {j₁ j₂ : Fin m}
    (h1 : L r (StandardExample.coatom k₁, StandardExample.coatom j₁)
      (StandardExample.atom i₁, StandardExample.atom j₁))
    (h2 : L r (StandardExample.coatom k₂, StandardExample.coatom j₂)
      (StandardExample.atom i₂, StandardExample.atom j₂))
    (h12 : i₁ ≠ k₂) (h21 : i₂ ≠ k₁) (hj : j₁ ≠ j₂) : False := by
  have hle1 : (StandardExample.atom i₁, StandardExample.atom j₁) ≤
      (StandardExample.coatom k₂, StandardExample.coatom j₂) := by simp [h12, hj]
  have hle2 : (StandardExample.atom i₂, StandardExample.atom j₂) ≤
      (StandardExample.coatom k₁, StandardExample.coatom j₁) := by simp [h21, hj.symm]
  have hlin := hL.isLinearOrder r
  have hcyc : L r (StandardExample.atom i₁, StandardExample.atom j₁)
      (StandardExample.coatom k₁, StandardExample.coatom j₁) :=
    hlin.trans _ _ _ (hL.le_of_le r hle1) (hlin.trans _ _ _ h2 (hL.le_of_le r hle2))
  exact StandardExample.atom_ne_coatom i₁ k₁
    (congrArg Prod.fst (hlin.antisymm _ _ hcyc h1))

private lemma not_three_pair_cycle {n m d : ℕ} {L : ProdRel n m d} (hL : IsRealizer L)
    {r : Fin d} {i₁ k₁ i₂ k₂ i₃ k₃ : Fin n} {j₁ j₂ j₃ : Fin m}
    (h1 : L r (StandardExample.coatom k₁, StandardExample.coatom j₁)
      (StandardExample.atom i₁, StandardExample.atom j₁))
    (h2 : L r (StandardExample.coatom k₂, StandardExample.coatom j₂)
      (StandardExample.atom i₂, StandardExample.atom j₂))
    (h3 : L r (StandardExample.coatom k₃, StandardExample.coatom j₃)
      (StandardExample.atom i₃, StandardExample.atom j₃))
    (h12 : i₁ ≠ k₂) (h23 : i₂ ≠ k₃) (h31 : i₃ ≠ k₁)
    (hj12 : j₁ ≠ j₂) (hj23 : j₂ ≠ j₃) (hj31 : j₃ ≠ j₁) : False := by
  have hle12 : (StandardExample.atom i₁, StandardExample.atom j₁) ≤
      (StandardExample.coatom k₂, StandardExample.coatom j₂) := by simp [h12, hj12]
  have hle23 : (StandardExample.atom i₂, StandardExample.atom j₂) ≤
      (StandardExample.coatom k₃, StandardExample.coatom j₃) := by simp [h23, hj23]
  have hle31 : (StandardExample.atom i₃, StandardExample.atom j₃) ≤
      (StandardExample.coatom k₁, StandardExample.coatom j₁) := by simp [h31, hj31]
  have hlin := hL.isLinearOrder r
  have hcyc : L r (StandardExample.atom i₁, StandardExample.atom j₁)
      (StandardExample.coatom k₁, StandardExample.coatom j₁) :=
    hlin.trans _ _ _ (hL.le_of_le r hle12)
      (hlin.trans _ _ _ h2 (hlin.trans _ _ _ (hL.le_of_le r hle23)
        (hlin.trans _ _ _ h3 (hL.le_of_le r hle31))))
  exact StandardExample.atom_ne_coatom i₁ k₁
    (congrArg Prod.fst (hlin.antisymm _ _ hcyc h1))

private noncomputable def diagRev {n m d : ℕ} (L : ProdRel n m d) (r : Fin d) :
    Finset (Fin n × Fin m) := by
  classical
  exact Finset.univ.filter fun p ↦
    L r (StandardExample.coatom p.1, StandardExample.coatom p.2)
      (StandardExample.atom p.1, StandardExample.atom p.2)

private lemma mem_diagRev {n m d : ℕ} {L : ProdRel n m d} {r : Fin d} {p : Fin n × Fin m} :
    p ∈ diagRev L r ↔
      L r (StandardExample.coatom p.1, StandardExample.coatom p.2)
        (StandardExample.atom p.1, StandardExample.atom p.2) := by
  classical simp [diagRev]

private lemma exists_mem_diagRev {n m d : ℕ} {L : ProdRel n m d}
    (hL : IsRealizer L) (i : Fin n) (j : Fin m) : ∃ r : Fin d, (i, j) ∈ diagRev L r := by
  have hnot : ¬ (StandardExample.atom i, StandardExample.atom j) ≤
      (StandardExample.coatom i, StandardExample.coatom j) := by simp
  obtain ⟨r, hr, -⟩ := hL.exists_swap_of_not_le hnot
  exact ⟨r, mem_diagRev.mpr hr⟩

private lemma diagRev_fst_eq_or_snd_eq {n m d : ℕ} {L : ProdRel n m d}
    (hL : IsRealizer L) {r : Fin d} {p q : Fin n × Fin m}
    (hp : p ∈ diagRev L r) (hq : q ∈ diagRev L r) : p.1 = q.1 ∨ p.2 = q.2 := by
  by_contra h
  push Not at h
  exact not_two_pair_cycle hL (mem_diagRev.mp hp) (mem_diagRev.mp hq) h.1 h.1.symm h.2

private def IsRowCoord {n m d : ℕ} (L : ProdRel n m d) (r : Fin d) : Prop :=
  ∃ i₀ : Fin n, 2 ≤ (diagRev L r).card ∧ ∀ p ∈ diagRev L r, p.1 = i₀

private def IsColCoord {n m d : ℕ} (L : ProdRel n m d) (r : Fin d) : Prop :=
  ∃ j₀ : Fin m, 2 ≤ (diagRev L r).card ∧ ∀ p ∈ diagRev L r, p.2 = j₀

private lemma not_isRowCoord_and_isColCoord {n m d : ℕ} {L : ProdRel n m d}
    {r : Fin d} (hr₁ : IsRowCoord L r) (hr₂ : IsColCoord L r) : False := by
  rcases hr₁ with ⟨i₀, hcard, hi₀⟩
  rcases hr₂ with ⟨j₀, -, hj₀⟩
  have hsub : diagRev L r ⊆ {(i₀, j₀)} := fun p hp ↦ by
    simp only [Finset.mem_singleton]
    exact Prod.ext (hi₀ p hp) (hj₀ p hp)
  have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton (i₀, j₀))
  omega

private lemma card_diagRev_le_one_of_not {n m d : ℕ} {L : ProdRel n m d}
    (hL : IsRealizer L) {r : Fin d} (hr₁ : ¬ IsRowCoord L r) (hr₂ : ¬ IsColCoord L r) :
    (diagRev L r).card ≤ 1 := by
  by_contra hlt
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (diagRev L r).card)
  rcases diagRev_fst_eq_or_snd_eq hL hp hq with hfst | hsnd
  · have hsnd_ne : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext hfst h)
    refine hr₁ ⟨p.1, by omega, fun z hz ↦ by_contra fun hzne ↦ ?_⟩
    exact hsnd_ne ((diagRev_fst_eq_or_snd_eq hL hz hp).resolve_left hzne |>.symm.trans
      ((diagRev_fst_eq_or_snd_eq hL hz hq).resolve_left (hfst ▸ hzne)))
  · have hfst_ne : p.1 ≠ q.1 := fun h ↦ hpq (Prod.ext h hsnd)
    refine hr₂ ⟨p.2, by omega, fun z hz ↦ by_contra fun hzne ↦ ?_⟩
    exact hfst_ne ((diagRev_fst_eq_or_snd_eq hL hz hp).resolve_right hzne |>.symm.trans
      ((diagRev_fst_eq_or_snd_eq hL hz hq).resolve_right (hsnd ▸ hzne)))

private noncomputable def rowCoords {n m d : ℕ} (L : ProdRel n m d) : Finset (Fin d) := by
  classical exact Finset.univ.filter fun r ↦ IsRowCoord L r

private noncomputable def colCoords {n m d : ℕ} (L : ProdRel n m d) : Finset (Fin d) := by
  classical exact Finset.univ.filter fun r ↦ IsColCoord L r

private noncomputable def remCoords {n m d : ℕ} (L : ProdRel n m d) : Finset (Fin d) := by
  classical exact Finset.univ.filter fun r ↦ ¬ IsRowCoord L r ∧ ¬ IsColCoord L r

private lemma mem_rowCoords_iff {n m d : ℕ} {L : ProdRel n m d} {r : Fin d} :
    r ∈ rowCoords L ↔ IsRowCoord L r := by classical simp [rowCoords]

private lemma mem_colCoords_iff {n m d : ℕ} {L : ProdRel n m d} {r : Fin d} :
    r ∈ colCoords L ↔ IsColCoord L r := by classical simp [colCoords]

private lemma mem_remCoords_iff {n m d : ℕ} {L : ProdRel n m d} {r : Fin d} :
    r ∈ remCoords L ↔ ¬ IsRowCoord L r ∧ ¬ IsColCoord L r := by classical simp [remCoords]

private lemma card_rowCoords_add_colCoords_add_remCoords {n m d : ℕ} (L : ProdRel n m d) :
    (rowCoords L).card + (colCoords L).card + (remCoords L).card = d := by
  have hdRC : Disjoint (rowCoords L) (colCoords L) := Finset.disjoint_left.mpr fun r hR hC ↦
    not_isRowCoord_and_isColCoord (mem_rowCoords_iff.mp hR) (mem_colCoords_iff.mp hC)
  have hdRW : Disjoint (rowCoords L) (remCoords L) := Finset.disjoint_left.mpr fun r hR hW ↦
    (mem_remCoords_iff.mp hW).1 (mem_rowCoords_iff.mp hR)
  have hdCW : Disjoint (colCoords L) (remCoords L) := Finset.disjoint_left.mpr fun r hC hW ↦
    (mem_remCoords_iff.mp hW).2 (mem_colCoords_iff.mp hC)
  have hunion : rowCoords L ∪ colCoords L ∪ remCoords L = Finset.univ := by
    ext r; simp only [Finset.mem_union, mem_rowCoords_iff, mem_colCoords_iff, mem_remCoords_iff,
      Finset.mem_univ, iff_true]; tauto
  rw [← Finset.card_union_of_disjoint hdRC,
    ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdRW, hdCW⟩),
    hunion, Finset.card_univ, Fintype.card_fin]

private noncomputable def rowIdx {n m d : ℕ} (hn : 0 < n) (L : ProdRel n m d) (r : Fin d) :
    Fin n := by classical exact if h : IsRowCoord L r then h.choose else ⟨0, hn⟩

private noncomputable def colIdx {n m d : ℕ} (hm : 0 < m) (L : ProdRel n m d) (r : Fin d) :
    Fin m := by classical exact if h : IsColCoord L r then h.choose else ⟨0, hm⟩

private lemma rowIdx_spec {n m d : ℕ} (hn : 0 < n) {L : ProdRel n m d} {r : Fin d}
    (hr : r ∈ rowCoords L) :
    2 ≤ (diagRev L r).card ∧ ∀ p ∈ diagRev L r, p.1 = rowIdx hn L r := by
  classical dsimp only [rowIdx]; split_ifs with h
  · exact h.choose_spec
  · exact (h (mem_rowCoords_iff.mp hr)).elim

private lemma colIdx_spec {n m d : ℕ} (hm : 0 < m) {L : ProdRel n m d} {r : Fin d}
    (hr : r ∈ colCoords L) :
    2 ≤ (diagRev L r).card ∧ ∀ p ∈ diagRev L r, p.2 = colIdx hm L r := by
  classical dsimp only [colIdx]; split_ifs with h
  · exact h.choose_spec
  · exact (h (mem_colCoords_iff.mp hr)).elim

private noncomputable def coveredRows {n m d : ℕ} (hn : 0 < n) (L : ProdRel n m d) :
    Finset (Fin n) := (rowCoords L).image (rowIdx hn L)

private noncomputable def coveredCols {n m d : ℕ} (hm : 0 < m) (L : ProdRel n m d) :
    Finset (Fin m) := (colCoords L).image (colIdx hm L)

private lemma uncovered_subgrid_bound {n m d : ℕ} (hn : 0 < n) (hm : 0 < m) {L : ProdRel n m d}
    (hL : IsRealizer L) :
    (n - (coveredRows hn L).card) * (m - (coveredCols hm L).card) ≤ (remCoords L).card := by
  let UR : Finset (Fin n) := Finset.univ \ coveredRows hn L
  let UC : Finset (Fin m) := Finset.univ \ coveredCols hm L
  have hUR : UR.card = n - (coveredRows hn L).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hUC : UC.card = m - (coveredCols hm L).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hsub : UR ×ˢ UC ⊆ (remCoords L).biUnion (diagRev L) := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hpR, hpC⟩
    obtain ⟨r, hr⟩ := exists_mem_diagRev hL p.1 p.2
    refine Finset.mem_biUnion.mpr ⟨r, mem_remCoords_iff.mpr ⟨?_, ?_⟩, hr⟩
    · intro hR
      have hrR : r ∈ rowCoords L := mem_rowCoords_iff.mpr hR
      exact (Finset.mem_sdiff.mp hpR).2
        (Finset.mem_image.mpr ⟨r, hrR, ((rowIdx_spec hn hrR).2 p hr).symm⟩)
    · intro hC
      have hrC : r ∈ colCoords L := mem_colCoords_iff.mpr hC
      exact (Finset.mem_sdiff.mp hpC).2
        (Finset.mem_image.mpr ⟨r, hrC, ((colIdx_spec hm hrC).2 p hr).symm⟩)
  calc
    (n - (coveredRows hn L).card) * (m - (coveredCols hm L).card) = (UR ×ˢ UC).card := by
      rw [Finset.card_product, hUR, hUC]
    _ ≤ ((remCoords L).biUnion (diagRev L)).card := Finset.card_le_card hsub
    _ ≤ ∑ r ∈ remCoords L, (diagRev L r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ remCoords L, 1 := Finset.sum_le_sum fun r hr ↦
      card_diagRev_le_one_of_not hL (mem_remCoords_iff.mp hr).1 (mem_remCoords_iff.mp hr).2
    _ = (remCoords L).card := by simp

private lemma add_sub_one_le_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a + b - 1 ≤ a * b := by
  rcases a with _ | a; · omega
  rcases b with _ | b; · omega
  simp only [Nat.succ_mul, Nat.mul_succ]; omega

private noncomputable def offDiagTriples (n m : ℕ) : Finset (Fin n × Fin n × Fin m) := by
  classical exact Finset.univ.filter fun t ↦ t.1 ≠ t.2.1

private lemma card_offDiagTriples (n m : ℕ) :
    (offDiagTriples n m).card = m * (n * (n - 1)) := by
  classical
  have hbij : (offDiagTriples n m).card =
      ((Finset.univ : Finset (Fin n)).offDiag ×ˢ (Finset.univ : Finset (Fin m))).card := by
    refine Finset.card_bij (fun t _ ↦ ((t.1, t.2.1), t.2.2))
      (fun t ht ↦ Finset.mem_product.mpr ⟨Finset.mem_offDiag.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _⟩)
      ?_ ?_
    · rintro ⟨i₁, k₁, j₁⟩ _ ⟨i₂, k₂, j₂⟩ _ h
      simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
    · rintro ⟨⟨i, k⟩, j⟩ hp
      exact ⟨(i, k, j), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_offDiag.mp (Finset.mem_product.mp hp).1).2.2⟩, rfl⟩
  rw [hbij, Finset.card_product, Finset.offDiag_card, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, ← Nat.mul_sub_one, Nat.mul_comm]

private noncomputable def colPairs {n m d : ℕ} (L : ProdRel n m d) (r : Fin d) :
    Finset (Fin n × Fin n × Fin m) := by
  classical
  exact (offDiagTriples n m).filter fun t ↦
    L r (StandardExample.coatom t.2.1, StandardExample.coatom t.2.2)
      (StandardExample.atom t.1, StandardExample.atom t.2.2)

private lemma mem_colPairs_iff {n m d : ℕ} {L : ProdRel n m d} {r : Fin d}
    {t : Fin n × Fin n × Fin m} :
    t ∈ colPairs L r ↔
      t.1 ≠ t.2.1 ∧
        L r (StandardExample.coatom t.2.1, StandardExample.coatom t.2.2)
          (StandardExample.atom t.1, StandardExample.atom t.2.2) := by
  classical simp [colPairs, offDiagTriples]

private lemma exists_mem_colPairs {n m d : ℕ} {L : ProdRel n m d}
    (hL : IsRealizer L) {t : Fin n × Fin n × Fin m} (ht : t ∈ offDiagTriples n m) :
    ∃ r : Fin d, t ∈ colPairs L r := by
  classical
  have hnot : ¬ (StandardExample.atom t.1, StandardExample.atom t.2.2) ≤
      (StandardExample.coatom t.2.1, StandardExample.coatom t.2.2) := by simp
  obtain ⟨r, hr, -⟩ := hL.exists_swap_of_not_le hnot
  exact ⟨r, mem_colPairs_iff.mpr ⟨(Finset.mem_filter.mp ht).2, hr⟩⟩

private lemma card_colPairs_le_of_mem_rowCoords {n m d : ℕ} (hn : 0 < n)
    {L : ProdRel n m d} (hL : IsRealizer L) {r : Fin d} (hr : r ∈ rowCoords L) :
    (colPairs L r).card ≤ 2 * (n - 1) := by
  classical
  -- Step 1: Pick two distinct diagonal reversals on the common row `i₀`.
  let i₀ : Fin n := rowIdx hn L r
  obtain ⟨hcard, hi₀⟩ := rowIdx_spec hn hr
  obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := Finset.one_lt_card.mp (by omega : 1 < (diagRev L r).card)
  have hp1_fst : p₁.1 = i₀ := hi₀ p₁ hp₁
  have hp2_fst : p₂.1 = i₀ := hi₀ p₂ hp₂
  have hjne : p₁.2 ≠ p₂.2 := fun h ↦ hpne (Prod.ext (hp1_fst.trans hp2_fst.symm) h)
  -- Step 2: Every triple in `colPairs L r` hits `i₀` in its first or second coordinate.
  have hmem_or : ∀ t ∈ colPairs L r, t.1 = i₀ ∨ t.2.1 = i₀ := fun t ht ↦ by_contra fun hnot ↦ by
    push Not at hnot
    have hex : ∃ j' : Fin m, (i₀, j') ∈ diagRev L r ∧ t.2.2 ≠ j' := by
      by_cases hj1 : t.2.2 ≠ p₁.2
      · exact ⟨p₁.2, hp1_fst ▸ hp₁, hj1⟩
      · exact ⟨p₂.2, hp2_fst ▸ hp₂, fun h ↦ hjne ((not_not.mp hj1).symm.trans h)⟩
    obtain ⟨j', hj', hjj'⟩ := hex
    exact not_two_pair_cycle hL (mem_colPairs_iff.mp ht).2 (mem_diagRev.mp hj')
      hnot.1 hnot.2.symm hjj'
  -- Step 3: Within `colPairs L r`, `(t.1, t.2.1)` uniquely determines `t.2.2`.
  have hcard_erase : (Finset.univ.erase i₀).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have huniq : ∀ {t₁ t₂ : Fin n × Fin n × Fin m}, t₁ ∈ colPairs L r → t₂ ∈ colPairs L r →
      t₁.1 = t₂.1 → t₁.2.1 = t₂.2.1 → t₁ = t₂ := by
    intro t₁ t₂ h₁ h₂ hf1 hf2
    by_cases hj : t₁.2.2 = t₂.2.2
    · exact Prod.ext hf1 (Prod.ext hf2 hj)
    · exfalso
      exact not_two_pair_cycle hL (mem_colPairs_iff.mp h₁).2 (mem_colPairs_iff.mp h₂).2
        (hf1 ▸ (mem_colPairs_iff.mp h₂).1) (hf2 ▸ (mem_colPairs_iff.mp h₂).1) hj
  -- Step 4: Bound the two coordinate-pinned subsets `S₁`, `S₂` by `n - 1` each.
  let S₁ := (colPairs L r).filter fun t ↦ t.1 = i₀
  let S₂ := (colPairs L r).filter fun t ↦ t.2.1 = i₀
  have hS₁ : S₁.card ≤ n - 1 := by
    rw [← hcard_erase]
    refine Finset.card_le_card_of_injOn (fun t ↦ t.2.1)
      (fun t ht ↦ Finset.mem_erase.mpr ⟨((Finset.mem_filter.mp ht).2 ▸
        (mem_colPairs_iff.mp (Finset.mem_filter.mp ht).1).1).symm, Finset.mem_univ _⟩)
      (fun t₁ ht₁ t₂ ht₂ hEq ↦ huniq (Finset.mem_filter.mp ht₁).1 (Finset.mem_filter.mp ht₂).1
        ((Finset.mem_filter.mp ht₁).2.trans (Finset.mem_filter.mp ht₂).2.symm) hEq)
  have hS₂ : S₂.card ≤ n - 1 := by
    rw [← hcard_erase]
    refine Finset.card_le_card_of_injOn (fun t ↦ t.1)
      (fun t ht ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp ht).2 ▸
        (mem_colPairs_iff.mp (Finset.mem_filter.mp ht).1).1, Finset.mem_univ _⟩)
      (fun t₁ ht₁ t₂ ht₂ hEq ↦ huniq (Finset.mem_filter.mp ht₁).1 (Finset.mem_filter.mp ht₂).1
        hEq ((Finset.mem_filter.mp ht₁).2.trans (Finset.mem_filter.mp ht₂).2.symm))
  have hsub : colPairs L r ⊆ S₁ ∪ S₂ := fun t ht ↦ by
    rcases hmem_or t ht with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, h2⟩)
  calc
    (colPairs L r).card ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
    _ ≤ S₁.card + S₂.card := Finset.card_union_le _ _
    _ ≤ (n - 1) + (n - 1) := Nat.add_le_add hS₁ hS₂
    _ = 2 * (n - 1) := by omega

private lemma colPairs_pair_eq_or_eq {n m d : ℕ} {L : ProdRel n m d}
    (hL : IsRealizer L) {r : Fin d} {t₁ t₂ : Fin n × Fin n × Fin m}
    (h₁ : t₁ ∈ colPairs L r) (h₂ : t₂ ∈ colPairs L r) (hj : t₁.2.2 ≠ t₂.2.2) :
    t₁.1 = t₂.2.1 ∨ t₂.1 = t₁.2.1 := by_contra fun hnot ↦ by
  push Not at hnot
  exact not_two_pair_cycle hL (mem_colPairs_iff.mp h₁).2 (mem_colPairs_iff.mp h₂).2
    hnot.1 hnot.2 hj

private lemma not_colPairs_three_distinct_snd {n m d : ℕ} {L : ProdRel n m d}
    (hL : IsRealizer L) {r : Fin d} {t₁ t₂ t₃ : Fin n × Fin n × Fin m}
    (h₁ : t₁ ∈ colPairs L r) (h₂ : t₂ ∈ colPairs L r) (h₃ : t₃ ∈ colPairs L r)
    (h₁₂ : t₁.2.2 ≠ t₂.2.2) (h₂₃ : t₂.2.2 ≠ t₃.2.2) (h₁₃ : t₁.2.2 ≠ t₃.2.2) : False := by
  have hne₁ := (mem_colPairs_iff.mp h₁).1
  have hne₂ := (mem_colPairs_iff.mp h₂).1
  have hne₃ := (mem_colPairs_iff.mp h₃).1
  have hr₁ := (mem_colPairs_iff.mp h₁).2
  have hr₂ := (mem_colPairs_iff.mp h₂).2
  have hr₃ := (mem_colPairs_iff.mp h₃).2
  rcases colPairs_pair_eq_or_eq hL h₁ h₂ h₁₂ with a | a <;>
    rcases colPairs_pair_eq_or_eq hL h₂ h₃ h₂₃ with b | b <;>
    rcases colPairs_pair_eq_or_eq hL h₁ h₃ h₁₃ with c | c
  · exact hne₂ (b.trans (c.symm.trans a))
  · exact not_three_pair_cycle hL hr₁ hr₃ hr₂
      (fun h ↦ hne₂ (b.trans (h.symm.trans a)))
      (fun h ↦ hne₁ (a.trans (h.symm.trans c)))
      (fun h ↦ hne₃ (c.trans (h.symm.trans b))) h₁₃ h₂₃.symm h₁₂.symm
  · exact hne₃ (b.trans (a.symm.trans c))
  · exact hne₁ (a.trans (b.symm.trans c))
  · exact hne₁ (c.trans (b.symm.trans a))
  · exact hne₃ (c.trans (a.symm.trans b))
  · exact not_three_pair_cycle hL hr₁ hr₂ hr₃
      (fun h ↦ hne₃ (b.trans (h.symm.trans c)))
      (fun h ↦ hne₁ (c.trans (h.symm.trans a)))
      (fun h ↦ hne₂ (a.trans (h.symm.trans b))) h₁₂ h₂₃ h₁₃.symm
  · exact hne₂ (a.trans (c.symm.trans b))

private lemma card_colPairs_le_mul_pred {n m d : ℕ} {L : ProdRel n m d}
    (hL : IsRealizer L) (r : Fin d) :
    (colPairs L r).card ≤ n * (n - 1) := by
  classical
  -- Step 1: At most two distinct `Fin m` coordinates occur in `colPairs L r`.
  let J : Finset (Fin m) := (colPairs L r).image fun t ↦ t.2.2
  have hJ : J.card ≤ 2 := by_contra fun hlt ↦ by
    obtain ⟨j₁, hj₁, j₂, hj₂, j₃, hj₃, h₁₂, h₁₃, h₂₃⟩ :=
      Finset.two_lt_card.mp (by omega : 2 < J.card)
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hj₁
    obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hj₂
    obtain ⟨t₃, ht₃, rfl⟩ := Finset.mem_image.mp hj₃
    exact not_colPairs_three_distinct_snd hL ht₁ ht₂ ht₃ h₁₂ h₂₃ h₁₃
  -- Step 2: Project each `j`-fiber injectively into off-diagonal pairs of `Fin n`.
  have hcard_off : (Finset.univ : Finset (Fin n)).offDiag.card = n * (n - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, ← Nat.mul_sub_one]
  let slice := fun j : Fin m ↦ (colPairs L r).filter fun t ↦ t.2.2 = j
  let proj := fun j : Fin m ↦ (slice j).image fun t ↦ (t.1, t.2.1)
  have hproj_sub : ∀ j, proj j ⊆ (Finset.univ : Finset (Fin n)).offDiag := fun j p hp ↦ by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
      (mem_colPairs_iff.mp (Finset.mem_filter.mp ht).1).1⟩
  have hslice_le_proj : ∀ j, (slice j).card ≤ (proj j).card := fun j ↦
    Finset.card_le_card_of_injOn (fun t ↦ (t.1, t.2.1))
      (fun t ht ↦ Finset.mem_image.mpr ⟨t, ht, rfl⟩)
      (fun t₁ ht₁ t₂ ht₂ hEq ↦ Prod.ext (Prod.mk.inj hEq).1 (Prod.ext (Prod.mk.inj hEq).2
        ((Finset.mem_filter.mp ht₁).2.trans (Finset.mem_filter.mp ht₂).2.symm)))
  -- Step 3: Split on `J.card ∈ {0, 1, 2}`; when `J.card = 2`, the two projections are disjoint.
  have hJ_cases : J.card = 0 ∨ J.card = 1 ∨ J.card = 2 := by omega
  rcases hJ_cases with h0 | h1 | h2
  · have hJempty := Finset.card_eq_zero.mp h0
    have hcol : colPairs L r = ∅ := Finset.eq_empty_of_forall_notMem fun t ht ↦ by
      have htJ : t.2.2 ∈ J := Finset.mem_image.mpr ⟨t, ht, rfl⟩
      simp [hJempty] at htJ
    simp [hcol]
  · obtain ⟨j₁, hJ1⟩ := Finset.card_eq_one.mp h1
    have hsub : colPairs L r ⊆ slice j₁ := fun t ht ↦ by
      have htJ : t.2.2 ∈ J := Finset.mem_image.mpr ⟨t, ht, rfl⟩
      rw [hJ1, Finset.mem_singleton] at htJ
      exact Finset.mem_filter.mpr ⟨ht, htJ⟩
    exact (Finset.card_le_card hsub).trans ((hslice_le_proj j₁).trans
      ((Finset.card_le_card (hproj_sub j₁)).trans_eq hcard_off))
  · obtain ⟨j₁, j₂, hjne, hJ2⟩ := Finset.card_eq_two.mp h2
    have hdisj : Disjoint (proj j₁) (proj j₂) := Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨t₂, ht₂, hEq⟩ := Finset.mem_image.mp hp₂
      have ht₁' := Finset.mem_filter.mp ht₁
      have ht₂' := Finset.mem_filter.mp ht₂
      have hj_ne : t₁.2.2 ≠ t₂.2.2 := fun h ↦ hjne (ht₁'.2.symm.trans (h.trans ht₂'.2))
      have hne : t₁.1 ≠ t₁.2.1 := (mem_colPairs_iff.mp ht₁'.1).1
      rcases colPairs_pair_eq_or_eq hL ht₁'.1 ht₂'.1 hj_ne with h | h
      · exact hne (h.trans (Prod.mk.inj hEq).2)
      · exact hne ((Prod.mk.inj hEq).1.symm.trans h)
    have hsub : colPairs L r ⊆ slice j₁ ∪ slice j₂ := fun t ht ↦ by
      have htJ : t.2.2 ∈ J := Finset.mem_image.mpr ⟨t, ht, rfl⟩
      rw [hJ2, Finset.mem_insert, Finset.mem_singleton] at htJ
      rcases htJ with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, h⟩)
    calc
      (colPairs L r).card ≤ (slice j₁ ∪ slice j₂).card := Finset.card_le_card hsub
      _ ≤ (slice j₁).card + (slice j₂).card := Finset.card_union_le _ _
      _ ≤ (proj j₁).card + (proj j₂).card :=
        Nat.add_le_add (hslice_le_proj j₁) (hslice_le_proj j₂)
      _ = (proj j₁ ∪ proj j₂).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ n * (n - 1) :=
        (Finset.card_le_card (Finset.union_subset (hproj_sub j₁) (hproj_sub j₂))).trans_eq
          hcard_off

private lemma le_posetDim_of_coveredRows_eq {n m d : ℕ} (hn : 3 ≤ n)
    {L : ProdRel n m d} (hL : IsRealizer L) (hfull : (coveredRows (by omega) L).card = n) :
    n + m - 2 ≤ d := by
  classical
  -- Step 1: Double-count all off-diagonal triples across coordinates `r : Fin d`.
  have hnpos : 0 < n := by omega
  have hR_ge : n ≤ (rowCoords L).card := hfull.symm.trans_le Finset.card_image_le
  have hR_le : (rowCoords L).card ≤ d :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
  have hsub : offDiagTriples n m ⊆ Finset.univ.biUnion (colPairs L) := fun t ht ↦
    let ⟨r, hr⟩ := exists_mem_colPairs hL ht
    Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hr⟩
  have hsum_le : m * (n * (n - 1)) ≤ ∑ r : Fin d, (colPairs L r).card := by
    rw [← card_offDiagTriples n m]
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  -- Step 2: Split the sum over `rowCoords L` (cap `2(n - 1)`) and its complement (cap `n(n - 1)`).
  have hsplit : ∑ r : Fin d, (colPairs L r).card =
      (∑ r ∈ rowCoords L, (colPairs L r).card) +
        ∑ r ∈ (rowCoords L)ᶜ, (colPairs L r).card :=
    (Finset.sum_add_sum_compl (rowCoords L) (fun r ↦ (colPairs L r).card)).symm
  have hR_sum : ∑ r ∈ rowCoords L, (colPairs L r).card ≤ (rowCoords L).card * (2 * (n - 1)) :=
    (Finset.sum_le_sum fun r hr ↦ card_colPairs_le_of_mem_rowCoords hnpos hL hr).trans_eq
      (by simp)
  have hRc_sum : ∑ r ∈ (rowCoords L)ᶜ, (colPairs L r).card ≤
      (d - (rowCoords L).card) * (n * (n - 1)) :=
    (Finset.sum_le_sum fun r _ ↦ card_colPairs_le_mul_pred hL r).trans_eq
      (by simp [Finset.card_compl, Fintype.card_fin])
  -- Step 3: Cancel the positive factor `n * (n - 1)` to obtain `n + m - 2 ≤ d`.
  let k : ℕ := (rowCoords L).card - n
  let s : ℕ := d - (rowCoords L).card
  have hR_eq : (rowCoords L).card = n + k := by omega
  have hd_eq : d = n + k + s := by omega
  have hmul_le : (rowCoords L).card * (2 * (n - 1)) +
      (d - (rowCoords L).card) * (n * (n - 1)) ≤ (k + s + 2) * (n * (n - 1)) := by
    have hk_le : k * (2 * (n - 1)) ≤ k * (n * (n - 1)) :=
      Nat.mul_le_mul_left k (Nat.mul_le_mul_right (n - 1) (by omega))
    have hn_eq : n * (2 * (n - 1)) = 2 * (n * (n - 1)) := Nat.mul_left_comm n 2 (n - 1)
    have hks_eq : 2 * (n * (n - 1)) + k * (n * (n - 1)) + s * (n * (n - 1)) =
        (k + s + 2) * (n * (n - 1)) := by simp only [Nat.add_mul]; omega
    calc
      (rowCoords L).card * (2 * (n - 1)) + (d - (rowCoords L).card) * (n * (n - 1)) =
          n * (2 * (n - 1)) + k * (2 * (n - 1)) + s * (n * (n - 1)) := by
        have hs_eq : d - (rowCoords L).card = s := rfl
        rw [hs_eq, hR_eq, Nat.add_mul]
      _ ≤ 2 * (n * (n - 1)) + k * (n * (n - 1)) + s * (n * (n - 1)) := by
        rw [hn_eq]; exact Nat.add_le_add_right (Nat.add_le_add_left hk_le _) _
      _ = (k + s + 2) * (n * (n - 1)) := hks_eq
  have htotal : m * (n * (n - 1)) ≤ (k + s + 2) * (n * (n - 1)) :=
    hsum_le.trans ((hsplit ▸ Nat.add_le_add hR_sum hRc_sum).trans hmul_le)
  have hm_le : m ≤ k + s + 2 :=
    Nat.le_of_mul_le_mul_right htotal (Nat.mul_pos (by omega) (by omega))
  omega

private lemma coveredRows_swap {n m d : ℕ} (hm : 0 < m) (L : ProdRel n m d) :
    coveredRows hm (fun r x y ↦ L r x.swap y.swap) = coveredCols hm L := by
  classical
  let L' : ProdRel m n d := fun r x y ↦ L r x.swap y.swap
  change coveredRows hm L' = coveredCols hm L
  have hswap : ∀ r (p : Fin m × Fin n), p ∈ diagRev L' r ↔ p.swap ∈ diagRev L r := fun r p ↦ by
    simp only [mem_diagRev, L', Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap]
  have hcard_swap : ∀ r, (diagRev L' r).card = (diagRev L r).card := fun r ↦
    Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ (hswap r p).mp hp)
      (fun _ _ _ _ h ↦ Prod.swap_inj.mp h) fun q hq ↦
        ⟨q.swap, (hswap r q.swap).mpr (by simpa using hq), Prod.swap_swap q⟩
  have hrow_eq_col : ∀ r, IsRowCoord L' r ↔ IsColCoord L r := fun r ↦
    ⟨fun ⟨j₀, hc, h⟩ ↦ ⟨j₀, hcard_swap r ▸ hc, fun q hq ↦
      h q.swap ((hswap r q.swap).mpr (by simpa using hq))⟩,
     fun ⟨j₀, hc, h⟩ ↦ ⟨j₀, (hcard_swap r).symm ▸ hc, fun p hp ↦
       h p.swap ((hswap r p).mp hp)⟩⟩
  ext j; simp only [coveredRows, coveredCols, Finset.mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hrC := mem_colCoords_iff.mpr ((hrow_eq_col r).mp (mem_rowCoords_iff.mp hr))
    obtain ⟨hc, hspec⟩ := rowIdx_spec hm hr
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (diagRev L' r).card)
    exact ⟨r, hrC, ((colIdx_spec hm hrC).2 p.swap ((hswap r p).mp hp)).symm.trans (hspec p hp)⟩
  · rintro ⟨r, hr, rfl⟩
    have hrR := mem_rowCoords_iff.mpr ((hrow_eq_col r).mpr (mem_colCoords_iff.mp hr))
    obtain ⟨hc, hspec⟩ := colIdx_spec hm hr
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (diagRev L r).card)
    exact ⟨r, hrR, ((rowIdx_spec hm hrR).2 q.swap
      ((hswap r q.swap).mpr (by simpa using hq))).symm.trans (hspec q hq)⟩

private lemma le_posetDim_standardExample_prod {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    n + m - 2 ≤ posetDim (StandardExample n × StandardExample m) := by
  classical
  obtain ⟨L, hL⟩ := exists_isRealizer_posetDim (StandardExample n × StandardExample m)
  have hnpos : 0 < n := by omega
  have hmpos : 0 < m := by omega
  have hR_le : (coveredRows hnpos L).card ≤ n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hC_le : (coveredCols hmpos L).card ≤ m :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  by_cases hlt : (coveredRows hnpos L).card < n ∧ (coveredCols hmpos L).card < m
  · have hunc := uncovered_subgrid_bound hnpos hmpos hL
    have hmul := (add_sub_one_le_mul (by omega : 1 ≤ n - (coveredRows hnpos L).card)
      (by omega : 1 ≤ m - (coveredCols hmpos L).card)).trans hunc
    have h1 : (coveredRows hnpos L).card ≤ (rowCoords L).card := Finset.card_image_le
    have h2 : (coveredCols hmpos L).card ≤ (colCoords L).card := Finset.card_image_le
    have h3 := card_rowCoords_add_colCoords_add_remCoords L
    omega
  · have hor : (coveredRows hnpos L).card = n ∨ (coveredCols hmpos L).card = m := by omega
    rcases hor with hRfull | hCfull
    · exact le_posetDim_of_coveredRows_eq hn hL hRfull
    · have hL' : IsRealizer (fun r x y ↦ L r x.swap y.swap :
          ProdRel m n (posetDim (StandardExample n × StandardExample m))) :=
        hL.comap OrderIso.prodComm.toOrderEmbedding
      have hres := le_posetDim_of_coveredRows_eq hm hL' (coveredRows_swap hmpos L ▸ hCfull)
      omega

end LowerBound

/-! ### Trotter's theorem for products of standard examples -/

section StandardExampleProduct

/-- **Trotter's standard-example product dimension theorem**: for all integers $n, m \ge 3$,
$\dim(S_n \times S_m) = n + m - 2$. -/
theorem posetDim_standardExample_prod {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    posetDim (StandardExample n × StandardExample m) = n + m - 2 :=
  le_antisymm (posetDim_standardExample_prod_le hn hm) (le_posetDim_standardExample_prod hn hm)

/-- Self-product dimension of standard examples: for every $n \ge 3$,
$\dim(S_n \times S_n) = 2n - 2$. -/
theorem posetDim_standardExample_prod_self {n : ℕ} (hn : 3 ≤ n) :
    posetDim (StandardExample n × StandardExample n) = 2 * n - 2 := by
  rw [posetDim_standardExample_prod hn hn]
  omega

end StandardExampleProduct

/-! ### Bergman's absorbency bound and exact absorbency of $S_n$ -/

section AbsorbencyExact

private lemma exists_orderEmbedding_pi_fin {Q : Type*} [PartialOrder Q] [Finite Q] [Nonempty Q] :
    ∃ m : ℕ, 1 ≤ m ∧ Nonempty (Q ↪o (Fin (posetDim Q) → Fin m)) := by
  classical
  have := Fintype.ofFinite Q
  obtain ⟨L, hL⟩ := exists_isRealizer_posetDim Q
  let m : ℕ := Fintype.card Q
  have hm : 1 ≤ m := Fintype.card_pos
  let S : Fin (posetDim Q) → Q → Finset Q := fun r x ↦
    Finset.univ.filter fun z ↦ L r z x ∧ z ≠ x
  have hlt : ∀ r x, (S r x).card < m := fun r x ↦ Finset.card_lt_card
    (Finset.ssubset_univ_iff.mpr fun huniv ↦
      (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ x)).2.2 rfl)
  let φ : Q → Fin (posetDim Q) → Fin m := fun x r ↦ ⟨(S r x).card, hlt r x⟩
  have hiff : ∀ x y : Q, φ x ≤ φ y ↔ x ≤ y := fun x y ↦ by
    refine ⟨fun hxy ↦ hL.le_iff.mpr fun r ↦ by_contra fun hnot ↦ ?_,
      fun hxy r ↦ Finset.card_le_card fun z hz ↦ ?_⟩
    · have hyx : L r y x := ((hL.isLinearOrder r).total x y).resolve_left hnot
      have hy_ne : y ≠ x := fun heq ↦ hnot (heq ▸ (hL.isLinearOrder r).refl x)
      have hsub : S r y ⊆ S r x := fun z hz ↦ by
        have hz' := (Finset.mem_filter.mp hz).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,
          (hL.isLinearOrder r).trans _ _ _ hz'.1 hyx, fun hzx ↦ hnot (hzx ▸ hz'.1)⟩
      have hne : S r y ≠ S r x := fun heq ↦ by
        have hy_in : y ∈ S r y := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyx, hy_ne⟩
        exact (Finset.mem_filter.mp hy_in).2.2 rfl
      have hlt_card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      have hr : (S r x).card ≤ (S r y).card := hxy r
      omega
    · have hz' := (Finset.mem_filter.mp hz).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ z,
        (hL.isLinearOrder r).trans _ _ _ hz'.1 (hL.le_of_le r hxy), fun hzy ↦ ?_⟩
      have heq := (hL.isLinearOrder r).antisymm x y (hL.le_of_le r hxy) (hzy ▸ hz'.1)
      exact hz'.2 (hzy.trans heq.symm)
  refine ⟨m, hm, ⟨OrderEmbedding.ofMapLEIff φ hiff⟩⟩

/-- **Bergman's absorbency bound**: if a finite partial order $P$ absorbs $k$ finite nonempty
chains, then for every finite nonempty partial order $Q$,
$\dim(P \times Q) \le \dim(P) + \max(\dim(Q) - k, 0)$. -/
theorem posetDim_prod_le_add_sub_of_absorbsChainArity (P Q : Type*) [PartialOrder P] [Finite P]
    [PartialOrder Q] [Finite Q] [Nonempty Q] {k : ℕ} (hk : AbsorbsChainArity P k) :
    posetDim (P × Q) ≤ posetDim P + (posetDim Q - k) := by
  obtain ⟨m, hm, ⟨embQ⟩⟩ := exists_orderEmbedding_pi_fin (Q := Q)
  let d : ℕ := posetDim Q
  let k' : ℕ := min d k
  have hk' : AbsorbsChainArity P k' := hk.antitone (Nat.min_le_right d k)
  let isoFin : (Fin d → Fin m) ≃o (Fin k' → Fin m) × (Fin (d - k) → Fin m) :=
    piFinAddOrderIso (by omega : k' + (d - k) = d) (Fin m)
  let emb : P × Q ↪o (P × (Fin k' → Fin m)) × (Fin (d - k) → Fin m) :=
    (prodCongrOrderEmbedding (OrderIso.refl P).toOrderEmbedding
      (embQ.trans isoFin.toOrderEmbedding)).trans
      (OrderIso.prodAssoc P (Fin k' → Fin m) (Fin (d - k) → Fin m)).symm.toOrderEmbedding
  have h1 : posetDim (P × (Fin k' → Fin m)) = posetDim P := hk' (fun _ ↦ m) (fun _ ↦ hm)
  have h2 : posetDim (Fin (d - k) → Fin m) ≤ d - k := by
    have hfin : posetDim (Fin m) ≤ 1 := posetDim_le_one_iff.mpr ⟨fun a b ↦ le_total a b⟩
    calc
      posetDim (Fin (d - k) → Fin m) ≤ ∑ _ : Fin (d - k), posetDim (Fin m) :=
        posetDim_pi_le _
      _ ≤ ∑ _ : Fin (d - k), 1 := Finset.sum_le_sum fun _ _ ↦ hfin
      _ = d - k := by simp
  calc
    posetDim (P × Q) ≤ posetDim ((P × (Fin k' → Fin m)) × (Fin (d - k) → Fin m)) :=
      emb.posetDim_le
    _ ≤ posetDim (P × (Fin k' → Fin m)) + posetDim (Fin (d - k) → Fin m) :=
      posetDim_prod_le _ _
    _ ≤ posetDim P + (d - k) := by rw [h1]; exact Nat.add_le_add_left h2 _

/-- Absorbency product bound: for any finite nonempty partial orders $P$ and $Q$,
$\dim(P \times Q) \le \dim(P) + \max(\dim(Q) - \mathrm{abs}(P), 0)$. -/
theorem posetDim_prod_le_add_sub_posetAbsorbency (P Q : Type*) [PartialOrder P] [Finite P]
    [Nonempty P] [PartialOrder Q] [Finite Q] [Nonempty Q] :
    posetDim (P × Q) ≤ posetDim P + (posetDim Q - posetAbsorbency P) :=
  posetDim_prod_le_add_sub_of_absorbsChainArity P Q (absorbsChainArity_posetAbsorbency P)

/-- Exact chain-product absorbency of the standard examples: for every $n \ge 3$,
$\mathrm{abs}(S_n) = 2$. -/
theorem posetAbsorbency_standardExample {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    posetAbsorbency (StandardExample n) = 2 := by
  refine le_antisymm ?_ (two_le_posetAbsorbency_standardExample hn)
  by_contra hlt
  have hbound :=
    posetDim_prod_le_add_sub_posetAbsorbency (StandardExample n) (StandardExample n)
  rw [posetDim_standardExample_prod_self hn, posetDim_standardExample (by omega)] at hbound
  omega

end AbsorbencyExact

end Order
