module

public import PaperLib.Combinatorics.PlanarIncidence.GeometricDrawing
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Three Pairwise Disjoint Edges in Straight-Line Drawings

Proves the Goddard–Katchalski–Kleitman (1996) extremal threshold under standard Lean axioms: every
straight-line drawing in general position of a finite simple graph with at least `3 * |V| + 1`
edges contains three pairwise disconnected edges (equivalently, three pairwise disjoint closed
edge segments).

## Main declarations

- `SimpleGraph.exists_three_pairwise_edgesDisconnected_of_three_mul_add_one`: any general-position
  straight-line drawing of a finite graph `G` with `3 * Fintype.card V + 1 ≤ G.edgeSet.ncard`
  contains three pairwise `EdgesDisconnected` edges.
-/

public section

namespace SimpleGraph

universe u

/-! ### 1. Planar Orientation Determinant and Separation Lemmas -/

section Orientation

/-- Twice the signed area of the triangle `(p, q, r)` in `EuclideanSpace ℝ (Fin 2)`. -/
private def orient2D (p q r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

private lemma orient2D_cyclic (p q r : EuclideanSpace ℝ (Fin 2)) :
    orient2D p q r = orient2D q r p := by
  dsimp [orient2D]; ring

private lemma orient2D_swap23 (p q r : EuclideanSpace ℝ (Fin 2)) :
    orient2D p r q = -orient2D p q r := by
  dsimp [orient2D]; ring

private lemma orient2D_swap12 (p q r : EuclideanSpace ℝ (Fin 2)) :
    orient2D q p r = -orient2D p q r := by
  dsimp [orient2D]; ring

private lemma orient2D_swap13 (p q r : EuclideanSpace ℝ (Fin 2)) :
    orient2D r q p = -orient2D p q r := by
  dsimp [orient2D]; ring

private lemma orient2D_self_left (p q : EuclideanSpace ℝ (Fin 2)) :
    orient2D p q p = 0 := by
  dsimp [orient2D]; ring

private lemma orient2D_self_right (p q : EuclideanSpace ℝ (Fin 2)) :
    orient2D p q q = 0 := by
  dsimp [orient2D]; ring

private lemma orient2D_boundary_sum (u v w₁ z₁ : EuclideanSpace ℝ (Fin 2)) :
    orient2D w₁ u z₁ + orient2D z₁ v w₁ = orient2D u v w₁ + orient2D v u z₁ := by
  dsimp [orient2D]; ring

private lemma orient2D_plucker (u y w₁ w₂ w₃ : EuclideanSpace ℝ (Fin 2)) :
    orient2D u y w₂ * orient2D u w₁ w₃ =
      orient2D u y w₁ * orient2D u w₂ w₃ + orient2D u y w₃ * orient2D u w₁ w₂ := by
  dsimp [orient2D]; ring

private lemma orient2D_affineComb (a b p q : EuclideanSpace ℝ (Fin 2)) {t₁ t₂ : ℝ}
    (ht : t₁ + t₂ = 1) :
    orient2D a b (t₁ • p + t₂ • q) = t₁ * orient2D a b p + t₂ * orient2D a b q := by
  dsimp [orient2D]
  have ha0 : a 0 = (t₁ + t₂) * a 0 := by rw [ht, one_mul]
  have ha1 : a 1 = (t₁ + t₂) * a 1 := by rw [ht, one_mul]
  calc (b 0 - a 0) * (t₁ * p 1 + t₂ * q 1 - a 1) -
        (b 1 - a 1) * (t₁ * p 0 + t₂ * q 0 - a 0)
      = (b 0 - a 0) * (t₁ * p 1 + t₂ * q 1 - (t₁ + t₂) * a 1) -
        (b 1 - a 1) * (t₁ * p 0 + t₂ * q 0 - (t₁ + t₂) * a 0) := by rw [← ha0, ← ha1]
    _ = t₁ * ((b 0 - a 0) * (p 1 - a 1) - (b 1 - a 1) * (p 0 - a 0)) +
        t₂ * ((b 0 - a 0) * (q 1 - a 1) - (b 1 - a 1) * (q 0 - a 0)) := by ring

private lemma orient2D_ne_zero_of_adj {V : Type u} {G : SimpleGraph V}
    {ν : V → EuclideanSpace ℝ (Fin 2)} (hD : G.IsGeneralPositionDrawing ν)
    {u v w : V} (huv : G.Adj u v) (hwu : w ≠ u) (hwv : w ≠ v) :
    orient2D (ν u) (ν v) (ν w) ≠ 0 := by
  intro hzero
  have hne : ν u ≠ ν v := hD.injective_vertex.ne (G.ne_of_adj huv)
  have hcoord : ν v 0 - ν u 0 ≠ 0 ∨ ν v 1 - ν u 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext i
    fin_cases i
    · change ν u 0 = ν v 0; linarith [h.1]
    · change ν u 1 = ν v 1; linarith [h.2]
  have hdet : (ν v 0 - ν u 0) * (ν w 1 - ν u 1) = (ν v 1 - ν u 1) * (ν w 0 - ν u 0) := by
    dsimp [orient2D] at hzero; linarith
  have hmem : ν w ∈ affineSpan ℝ {ν u, ν v} := by
    rcases hcoord with hx | hy
    · let r : ℝ := (ν w 0 - ν u 0) / (ν v 0 - ν u 0)
      have hcomb : ν w = AffineMap.lineMap (ν u) (ν v) r := by
        rw [AffineMap.lineMap_apply_module]
        ext i; fin_cases i
        · simp only [Fin.zero_eta, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, r]
          field_simp [hx]; ring
        · simp only [Fin.mk_one, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, r]
          field_simp [hx]; linarith
      exact hcomb ▸ AffineMap.lineMap_mem_affineSpan_pair r (ν u) (ν v)
    · let r : ℝ := (ν w 1 - ν u 1) / (ν v 1 - ν u 1)
      have hcomb : ν w = AffineMap.lineMap (ν u) (ν v) r := by
        rw [AffineMap.lineMap_apply_module]
        ext i; fin_cases i
        · simp only [Fin.zero_eta, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, r]
          field_simp [hy]; linarith
        · simp only [Fin.mk_one, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, r]
          field_simp [hy]; ring
      exact hcomb ▸ AffineMap.lineMap_mem_affineSpan_pair r (ν u) (ν v)
  exact hD.notMem_affineSpan huv hwu hwv hmem

private lemma disjoint_segment_of_orient2D_pos_neg {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) (hc : 0 < orient2D a b c) (hd : orient2D a b d < 0) :
    Disjoint (segment ℝ a c) (segment ℝ b d) := by
  rw [Set.disjoint_left]
  rintro x ⟨t₁, t₂, ht₁, ht₂, ht, rfl⟩ ⟨s₁, s₂, hs₁, hs₂, hs, hx⟩
  have h1 : orient2D a b (t₁ • a + t₂ • c) = t₂ * orient2D a b c := by
    rw [orient2D_affineComb a b a c ht, orient2D_self_left, mul_zero, zero_add]
  have h2 : orient2D a b (t₁ • a + t₂ • c) = s₂ * orient2D a b d := by
    rw [← hx, orient2D_affineComb a b b d hs, orient2D_self_right, mul_zero, zero_add]
  have hge : 0 ≤ t₂ * orient2D a b c := mul_nonneg ht₂ hc.le
  have hle : s₂ * orient2D a b d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs₂ hd.le
  have ht2 : t₂ = 0 := by nlinarith
  have hs2 : s₂ = 0 := by nlinarith
  have ht1 : t₁ = 1 := by linarith
  have hs1 : s₁ = 1 := by linarith
  apply hab
  calc a = t₁ • a + t₂ • c := by simp [ht1, ht2]
    _ = s₁ • b + s₂ • d := hx.symm
    _ = b := by simp [hs1, hs2]

private lemma disjoint_segment_of_orient2D_neg_pos {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) (hc : orient2D a b c < 0) (hd : 0 < orient2D a b d) :
    Disjoint (segment ℝ a c) (segment ℝ b d) := by
  rw [Set.disjoint_left]
  rintro x ⟨t₁, t₂, ht₁, ht₂, ht, rfl⟩ ⟨s₁, s₂, hs₁, hs₂, hs, hx⟩
  have h1 : orient2D a b (t₁ • a + t₂ • c) = t₂ * orient2D a b c := by
    rw [orient2D_affineComb a b a c ht, orient2D_self_left, mul_zero, zero_add]
  have h2 : orient2D a b (t₁ • a + t₂ • c) = s₂ * orient2D a b d := by
    rw [← hx, orient2D_affineComb a b b d hs, orient2D_self_right, mul_zero, zero_add]
  have hle : t₂ * orient2D a b c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht₂ hc.le
  have hge : 0 ≤ s₂ * orient2D a b d := mul_nonneg hs₂ hd.le
  have ht2 : t₂ = 0 := by nlinarith
  have hs2 : s₂ = 0 := by nlinarith
  have ht1 : t₁ = 1 := by linarith
  have hs1 : s₁ = 1 := by linarith
  apply hab
  calc a = t₁ • a + t₂ • c := by simp [ht1, ht2]
    _ = s₁ • b + s₂ • d := hx.symm
    _ = b := by simp [hs1, hs2]

private lemma disjoint_segment_of_orient2D_neg_pos_pos {a b c d e : EuclideanSpace ℝ (Fin 2)}
    (hc : orient2D a b c < 0) (hd : 0 < orient2D a b d) (he : 0 < orient2D a b e) :
    Disjoint (segment ℝ a c) (segment ℝ d e) := by
  rw [Set.disjoint_left]
  rintro x ⟨t₁, t₂, _, ht₂, ht, rfl⟩ ⟨s₁, s₂, hs₁, hs₂, hs, hx⟩
  have h1 : orient2D a b (t₁ • a + t₂ • c) = t₂ * orient2D a b c := by
    rw [orient2D_affineComb a b a c ht, orient2D_self_left, mul_zero, zero_add]
  have h2 : orient2D a b (t₁ • a + t₂ • c) = s₁ * orient2D a b d + s₂ * orient2D a b e := by
    rw [← hx, orient2D_affineComb a b d e hs]
  have hle : t₂ * orient2D a b c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht₂ hc.le
  have hpos : 0 < s₁ * orient2D a b d + s₂ * orient2D a b e := by
    rcases lt_or_eq_of_le hs₁ with hs₁_pos | hs₁_zero
    · have : 0 ≤ s₂ * orient2D a b e := mul_nonneg hs₂ he.le
      nlinarith
    · have hs₂_eq : s₂ = 1 := by linarith
      rw [← hs₁_zero, hs₂_eq]; linarith
  linarith

end Orientation

/-! ### 2. Directional Neighbor Sets and Subgraph Stripping -/

section Counting

variable {V : Type u} [Fintype V]

private noncomputable def leftNbrs (H : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2))
    (u v : V) : Finset V := by
  classical exact (H.neighborFinset u).filter (fun w ↦ 0 < orient2D (ν u) (ν v) (ν w))

private noncomputable def rightNbrs (H : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2))
    (u v : V) : Finset V := by
  classical exact (H.neighborFinset u).filter (fun w ↦ orient2D (ν u) (ν v) (ν w) < 0)

private lemma mem_leftNbrs {H : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)} {u v w : V} :
    w ∈ leftNbrs H ν u v ↔ H.Adj u w ∧ 0 < orient2D (ν u) (ν v) (ν w) := by
  classical simp [leftNbrs]

private lemma mem_rightNbrs {H : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)} {u v w : V} :
    w ∈ rightNbrs H ν u v ↔ H.Adj u w ∧ orient2D (ν u) (ν v) (ν w) < 0 := by
  classical simp [rightNbrs]

private noncomputable def bad1 (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2))
    (u : V) : Finset V := by
  classical exact (G.neighborFinset u).filter (fun v ↦ rightNbrs G ν u v = ∅)

private lemma mem_bad1 {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)} {u v : V} :
    v ∈ bad1 G ν u ↔ G.Adj u v ∧ rightNbrs G ν u v = ∅ := by
  classical simp [bad1]

private lemma card_bad1_le_one {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    (hD : G.IsGeneralPositionDrawing ν) (u : V) : (bad1 G ν u).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ ?_
  by_contra hne
  obtain ⟨h₁, he₁⟩ := mem_bad1.mp hv₁
  obtain ⟨h₂, he₂⟩ := mem_bad1.mp hv₂
  have hor := orient2D_ne_zero_of_adj hD h₁ (G.ne_of_adj h₂).symm (Ne.symm hne)
  rcases lt_or_gt_of_ne hor with hneg | hpos
  · have hmem : v₂ ∈ rightNbrs G ν u v₁ := mem_rightNbrs.mpr ⟨h₂, hneg⟩
    rw [he₁] at hmem
    exact Finset.notMem_empty v₂ hmem
  · have hneg' : orient2D (ν u) (ν v₂) (ν v₁) < 0 := by
      rw [orient2D_swap23]; linarith
    have hmem : v₁ ∈ rightNbrs G ν u v₂ := mem_rightNbrs.mpr ⟨h₁, hneg'⟩
    rw [he₂] at hmem
    exact Finset.notMem_empty v₁ hmem

private def stripGraph (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2)) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (rightNbrs G ν u v).Nonempty ∧ (rightNbrs G ν v u).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

private lemma stripGraph_le (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2)) :
    stripGraph G ν ≤ G := fun _ _ h ↦ h.1

private lemma card_edgeSet_ncard_le_stripGraph (G : SimpleGraph V)
    (ν : V → EuclideanSpace ℝ (Fin 2)) :
    G.edgeSet.ncard ≤ (stripGraph G ν).edgeSet.ncard + ∑ u : V, (bad1 G ν u).card := by
  classical
  have hncardG : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1
  have hncardS : (stripGraph G ν).edgeSet.ncard = (stripGraph G ν).edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1
  rw [hncardG, hncardS]
  have hsub : (stripGraph G ν).edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [mem_edgeFinset] at he ⊢
    exact edgeSet_mono (stripGraph_le G ν) he
  have hsplit : (G.edgeFinset \ (stripGraph G ν).edgeFinset).card +
      (stripGraph G ν).edgeFinset.card = G.edgeFinset.card :=
    Finset.card_sdiff_add_card_eq_card hsub
  let S : Finset ((u : V) × V) := Finset.univ.sigma (bad1 G ν)
  let f : ((u : V) × V) → Sym2 V := fun p ↦ s(p.1, p.2)
  have hsdiff : G.edgeFinset \ (stripGraph G ν).edgeFinset ⊆ S.image f := by
    intro e he
    rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := he.1
      have hnot : ¬ (stripGraph G ν).Adj u v := he.2
      rw [Finset.mem_image]
      by_cases hr1 : (rightNbrs G ν u v).Nonempty
      · have hr2 : rightNbrs G ν v u = ∅ := by
          rw [← Finset.not_nonempty_iff_eq_empty]
          exact fun h2 ↦ hnot ⟨hadj, hr1, h2⟩
        exact ⟨⟨v, u⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ v, mem_bad1.mpr ⟨hadj.symm, hr2⟩⟩,
          Sym2.eq_swap⟩
      · have hr1' : rightNbrs G ν u v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hr1
        exact ⟨⟨u, v⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ u, mem_bad1.mpr ⟨hadj, hr1'⟩⟩, rfl⟩
  have hle : (G.edgeFinset \ (stripGraph G ν).edgeFinset).card ≤ ∑ u : V, (bad1 G ν u).card := by
    calc (G.edgeFinset \ (stripGraph G ν).edgeFinset).card
        ≤ (S.image f).card := Finset.card_le_card hsdiff
      _ ≤ S.card := Finset.card_image_le
      _ = ∑ u : V, (bad1 G ν u).card := by simp [S]
  omega

private noncomputable def bad2 (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2))
    (u : V) : Finset V := by
  classical
  exact ((stripGraph G ν).neighborFinset u).filter
    (fun v ↦ (leftNbrs (stripGraph G ν) ν u v).card ≤ 1)

private lemma mem_bad2 {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)} {u v : V} :
    v ∈ bad2 G ν u ↔ (stripGraph G ν).Adj u v ∧ (leftNbrs (stripGraph G ν) ν u v).card ≤ 1 := by
  classical simp [bad2]

private lemma card_bad2_le_three {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    (hD : G.IsGeneralPositionDrawing ν) (u : V) : (bad2 G ν u).card ≤ 3 := by
  classical
  let B := bad2 G ν u
  let P : Finset (V × V) := (B ×ˢ B).filter (fun p ↦ 0 < orient2D (ν u) (ν p.1) (ν p.2))
  have hP_card_le : P.card ≤ B.card := by
    have hP_eq : P.card =
      ∑ v₁ ∈ B, (B.filter (fun v₂ ↦ 0 < orient2D (ν u) (ν v₁) (ν v₂))).card := by
      simp only [P, Finset.card_filter, Finset.sum_product]
    rw [hP_eq]
    calc ∑ v₁ ∈ B, (B.filter (fun v₂ ↦ 0 < orient2D (ν u) (ν v₁) (ν v₂))).card
        ≤ ∑ v₁ ∈ B, 1 := by
          refine Finset.sum_le_sum fun v₁ hv₁ ↦ ?_
          have hsub : B.filter (fun v₂ ↦ 0 < orient2D (ν u) (ν v₁) (ν v₂)) ⊆
              leftNbrs (stripGraph G ν) ν u v₁ := by
            intro v₂ hv₂
            rw [Finset.mem_filter] at hv₂
            exact mem_leftNbrs.mpr ⟨(mem_bad2.mp hv₂.1).1, hv₂.2⟩
          exact (Finset.card_le_card hsub).trans (mem_bad2.mp hv₁).2
      _ = B.card := by simp
  have hoff_eq : B.offDiag = P ∪ P.image Prod.swap := by
    ext ⟨v₁, v₂⟩
    simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq, P]
    constructor
    · rintro ⟨hv₁, hv₂, hne⟩
      have h₁ : G.Adj u v₁ := stripGraph_le G ν (mem_bad2.mp hv₁).1
      have h₂ : G.Adj u v₂ := stripGraph_le G ν (mem_bad2.mp hv₂).1
      have hor := orient2D_ne_zero_of_adj hD h₁ (G.ne_of_adj h₂).symm (Ne.symm hne)
      rcases lt_or_gt_of_ne hor with hneg | hpos
      · right
        refine ⟨v₂, v₁, ⟨⟨hv₂, hv₁⟩, ?_⟩, rfl, rfl⟩
        rw [orient2D_swap23]; linarith
      · left; exact ⟨⟨hv₁, hv₂⟩, hpos⟩
    · rintro (⟨⟨hv₁, hv₂⟩, hpos⟩ | ⟨a, b, ⟨⟨ha, hb⟩, hpos⟩, rfl, rfl⟩)
      · refine ⟨hv₁, hv₂, fun h ↦ ?_⟩
        subst h
        rw [orient2D_self_right] at hpos
        exact lt_irrefl 0 hpos
      · refine ⟨hb, ha, fun h ↦ ?_⟩
        subst h
        rw [orient2D_self_right] at hpos
        exact lt_irrefl 0 hpos
  have hdisj : Disjoint P (P.image Prod.swap) := by
    rw [Finset.disjoint_left]
    rintro ⟨v₁, v₂⟩ hp hswap
    simp only [Finset.mem_filter, Finset.mem_product, P] at hp
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq, P] at hswap
    rcases hswap with ⟨a, b, ⟨_, hpos⟩, rfl, rfl⟩
    rw [orient2D_swap23] at hpos
    linarith [hp.2]
  have hoff_card : B.offDiag.card = 2 * P.card := by
    rw [hoff_eq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective P Prod.swap_injective, two_mul]
  have hsq : B.card * B.card - B.card ≤ 2 * B.card := by
    rw [← Finset.offDiag_card, hoff_card]
    omega
  have hsq' : B.card * B.card ≤ 3 * B.card := by omega
  nlinarith

private lemma card_bad2_le_two_of_bad1_nonempty {G : SimpleGraph V}
    {ν : V → EuclideanSpace ℝ (Fin 2)} (hD : G.IsGeneralPositionDrawing ν) (u : V)
    (hne : (bad1 G ν u).Nonempty) : (bad2 G ν u).card ≤ 2 := by
  classical
  obtain ⟨y, hy⟩ := hne
  obtain ⟨huy, hright_y⟩ := mem_bad1.mp hy
  have hy_pos : ∀ w ∈ bad2 G ν u, 0 < orient2D (ν u) (ν y) (ν w) := by
    intro w hw
    obtain ⟨huw_s, _⟩ := mem_bad2.mp hw
    have huw : G.Adj u w := stripGraph_le G ν huw_s
    have hwy : w ≠ y := by
      intro h
      subst h
      have hne_w : (rightNbrs G ν u w).Nonempty := huw_s.2.1
      rw [hright_y] at hne_w
      exact Finset.not_nonempty_empty hne_w
    have hor := orient2D_ne_zero_of_adj hD huy (G.ne_of_adj huw).symm hwy
    rcases lt_or_gt_of_ne hor with hneg | hpos
    · exfalso
      have hmem : w ∈ rightNbrs G ν u y := mem_rightNbrs.mpr ⟨huw, hneg⟩
      rw [hright_y] at hmem
      exact Finset.notMem_empty w hmem
    · exact hpos
  have htrans : ∀ a b c : V, a ∈ bad2 G ν u → b ∈ bad2 G ν u → c ∈ bad2 G ν u →
      0 < orient2D (ν u) (ν a) (ν b) → 0 < orient2D (ν u) (ν b) (ν c) →
      0 < orient2D (ν u) (ν a) (ν c) := by
    intro a b c ha hb hc hab hbc
    have hya := hy_pos a ha
    have hyb := hy_pos b hb
    have hyc := hy_pos c hc
    have hpl := orient2D_plucker (ν u) (ν y) (ν a) (ν b) (ν c)
    nlinarith
  have htot : ∀ a b : V, a ∈ bad2 G ν u → b ∈ bad2 G ν u → a ≠ b →
      0 < orient2D (ν u) (ν a) (ν b) ∨ 0 < orient2D (ν u) (ν b) (ν a) := by
    intro a b ha hb hab
    have hua : G.Adj u a := stripGraph_le G ν (mem_bad2.mp ha).1
    have hub : G.Adj u b := stripGraph_le G ν (mem_bad2.mp hb).1
    have hor := orient2D_ne_zero_of_adj hD hua (G.ne_of_adj hub).symm (Ne.symm hab)
    rcases lt_or_gt_of_ne hor with hneg | hpos
    · right; rw [orient2D_swap23]; linarith
    · left; exact hpos
  have hno_two : ∀ x a b : V, x ∈ bad2 G ν u → a ∈ bad2 G ν u → b ∈ bad2 G ν u → a ≠ b →
      0 < orient2D (ν u) (ν x) (ν a) → 0 < orient2D (ν u) (ν x) (ν b) → False := by
    intro x a b hx ha hb hab hxa hxb
    have ha_mem : a ∈ leftNbrs (stripGraph G ν) ν u x :=
      mem_leftNbrs.mpr ⟨(mem_bad2.mp ha).1, hxa⟩
    have hb_mem : b ∈ leftNbrs (stripGraph G ν) ν u x :=
      mem_leftNbrs.mpr ⟨(mem_bad2.mp hb).1, hxb⟩
    have hcard : 2 ≤ (leftNbrs (stripGraph G ν) ν u x).card := by
      have hsub : ({a, b} : Finset V) ⊆ leftNbrs (stripGraph G ν) ν u x := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      calc 2 = ({a, b} : Finset V).card := (Finset.card_pair hab).symm
        _ ≤ (leftNbrs (stripGraph G ν) ν u x).card := Finset.card_le_card hsub
    have hle := (mem_bad2.mp hx).2
    omega
  by_contra hgt
  have h2lt : 2 < (bad2 G ν u).card := by omega
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h2lt
  rcases htot a b ha hb hab with h_ab | h_ba
  · rcases htot b c hb hc hbc with h_bc | h_cb
    · exact hno_two a b c ha hb hc hbc h_ab (htrans a b c ha hb hc h_ab h_bc)
    · rcases htot a c ha hc hac with h_ac | h_ca
      · exact hno_two a b c ha hb hc hbc h_ab h_ac
      · exact hno_two c a b hc ha hb hab h_ca h_cb
  · rcases htot a c ha hc hac with h_ac | h_ca
    · exact hno_two b a c hb ha hc hac h_ba (htrans b a c hb ha hc h_ba h_ac)
    · rcases htot b c hb hc hbc with h_bc | h_cb
      · exact hno_two b a c hb ha hc hac h_ba h_bc
      · exact hno_two c a b hc ha hb hab h_ca h_cb

private lemma card_bad1_add_bad2_le_three {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    (hD : G.IsGeneralPositionDrawing ν) (u : V) :
    (bad1 G ν u).card + (bad2 G ν u).card ≤ 3 := by
  by_cases h : (bad1 G ν u).Nonempty
  · have h1 := card_bad1_le_one hD u
    have h2 := card_bad2_le_two_of_bad1_nonempty hD u h
    omega
  · have h1 : (bad1 G ν u).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
    have h2 := card_bad2_le_three hD u
    omega

private lemma exists_good_stripGraph_edge {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    (hD : G.IsGeneralPositionDrawing ν)
    (hedges : 3 * Fintype.card V + 1 ≤ G.edgeSet.ncard) :
    ∃ u v : V, (stripGraph G ν).Adj u v ∧
      2 ≤ (leftNbrs (stripGraph G ν) ν u v).card ∧
      2 ≤ (leftNbrs (stripGraph G ν) ν v u).card := by
  classical
  have hncardS : (stripGraph G ν).edgeSet.ncard = (stripGraph G ν).edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1
  have hsum_bad : ∑ u : V, (bad1 G ν u).card + ∑ u : V, (bad2 G ν u).card ≤
      3 * Fintype.card V := by
    calc ∑ u : V, (bad1 G ν u).card + ∑ u : V, (bad2 G ν u).card
        = ∑ u : V, ((bad1 G ν u).card + (bad2 G ν u).card) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ _u : V, 3 := Finset.sum_le_sum fun u _ ↦ card_bad1_add_bad2_le_three hD u
      _ = 3 * Fintype.card V := by simp [mul_comm]
  have hstrip := card_edgeSet_ncard_le_stripGraph G ν
  have hlt : ∑ u : V, (bad2 G ν u).card < (stripGraph G ν).edgeFinset.card := by omega
  let S₂ : Finset ((u : V) × V) := Finset.univ.sigma (bad2 G ν)
  let f : ((u : V) × V) → Sym2 V := fun p ↦ s(p.1, p.2)
  have hnot_sub : ¬ (stripGraph G ν).edgeFinset ⊆ S₂.image f := by
    intro hsub
    have hle : (stripGraph G ν).edgeFinset.card ≤ ∑ u : V, (bad2 G ν u).card := by
      calc (stripGraph G ν).edgeFinset.card ≤ (S₂.image f).card := Finset.card_le_card hsub
        _ ≤ S₂.card := Finset.card_image_le
        _ = ∑ u : V, (bad2 G ν u).card := by simp [S₂]
    omega
  obtain ⟨e, he_in, he_not⟩ := Finset.not_subset.mp hnot_sub
  rw [mem_edgeFinset] at he_in
  induction e using Sym2.ind with
  | _ u v =>
    have huv : (stripGraph G ν).Adj u v := he_in
    have hv_not : v ∉ bad2 G ν u := by
      intro hv
      apply he_not
      exact Finset.mem_image.mpr ⟨⟨u, v⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ u, hv⟩, rfl⟩
    have hu_not : u ∉ bad2 G ν v := by
      intro hu
      apply he_not
      exact Finset.mem_image.mpr ⟨⟨v, u⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ v, hu⟩,
        Sym2.eq_swap⟩
    have hlv : 2 ≤ (leftNbrs (stripGraph G ν) ν u v).card := by
      by_contra hle
      exact hv_not (mem_bad2.mpr ⟨huv, by omega⟩)
    have hlu : 2 ≤ (leftNbrs (stripGraph G ν) ν v u).card := by
      by_contra hle
      exact hu_not (mem_bad2.mpr ⟨huv.symm, by omega⟩)
    exact ⟨u, v, huv, hlv, hlu⟩

private lemma exists_ordered_leftNbrs {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    (hD : G.IsGeneralPositionDrawing ν) {u v : V}
    (hcard : 2 ≤ (leftNbrs (stripGraph G ν) ν u v).card) :
    ∃ w₁ w₁' : V, w₁ ∈ leftNbrs (stripGraph G ν) ν u v ∧
      w₁' ∈ leftNbrs (stripGraph G ν) ν u v ∧ 0 < orient2D (ν w₁) (ν u) (ν w₁') := by
  have h1lt : 1 < (leftNbrs (stripGraph G ν) ν u v).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
  have hua : G.Adj u a := stripGraph_le G ν (mem_leftNbrs.mp ha).1
  have hub : G.Adj u b := stripGraph_le G ν (mem_leftNbrs.mp hb).1
  have hor := orient2D_ne_zero_of_adj hD hua (G.ne_of_adj hub).symm (Ne.symm hab)
  have hor' : orient2D (ν a) (ν u) (ν b) ≠ 0 := by
    rw [orient2D_swap12]; exact neg_ne_zero.mpr hor
  rcases lt_or_gt_of_ne hor' with hneg | hpos
  · refine ⟨b, a, hb, ha, ?_⟩
    rw [orient2D_swap13]; linarith
  · exact ⟨a, b, ha, hb, hpos⟩

private lemma exists_three_of_orient_pos {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    (hD : G.IsGeneralPositionDrawing ν) {u v w₁ w₁' z₁ : V}
    (huv : (stripGraph G ν).Adj u v)
    (hw₁ : w₁ ∈ leftNbrs (stripGraph G ν) ν u v)
    (hw₁' : w₁' ∈ leftNbrs (stripGraph G ν) ν u v)
    (hz₁ : z₁ ∈ leftNbrs (stripGraph G ν) ν v u)
    (hw_ord : 0 < orient2D (ν w₁) (ν u) (ν w₁'))
    (hwz : 0 < orient2D (ν w₁) (ν u) (ν z₁)) :
    ∃ e₁ e₂ e₃ : Sym2 V,
      G.EdgesDisconnected ν e₁ e₂ ∧ G.EdgesDisconnected ν e₁ e₃ ∧ G.EdgesDisconnected ν e₂ e₃ := by
  obtain ⟨huw₁_s, huw₁_or⟩ := mem_leftNbrs.mp hw₁
  obtain ⟨huw₁'_s, huw₁'_or⟩ := mem_leftNbrs.mp hw₁'
  obtain ⟨hvz₁_s, hvz₁_or⟩ := mem_leftNbrs.mp hz₁
  obtain ⟨w₂, hw₂⟩ := huw₁_s.2.2
  obtain ⟨hw₁w₂, hw₂_or⟩ := mem_rightNbrs.mp hw₂
  have huw₁ : G.Adj u w₁ := stripGraph_le G ν huw₁_s
  have huw₁' : G.Adj u w₁' := stripGraph_le G ν huw₁'_s
  have hvz₁ : G.Adj v z₁ := stripGraph_le G ν hvz₁_s
  have huv_G : G.Adj u v := stripGraph_le G ν huv
  refine ⟨s(w₁, w₂), s(u, w₁'), s(v, z₁), ?_, ?_, ?_⟩
  · rw [hD.edgesDisconnected_mk_iff_disjoint_segment hw₁w₂ huw₁']
    exact disjoint_segment_of_orient2D_neg_pos
      (hD.injective_vertex.ne (G.ne_of_adj huw₁).symm) hw₂_or hw_ord
  · rw [hD.edgesDisconnected_mk_iff_disjoint_segment hw₁w₂ hvz₁]
    have hv_or : 0 < orient2D (ν w₁) (ν u) (ν v) := by
      rw [orient2D_cyclic]; exact huw₁_or
    exact disjoint_segment_of_orient2D_neg_pos_pos hw₂_or hv_or hwz
  · rw [hD.edgesDisconnected_mk_iff_disjoint_segment huw₁' hvz₁]
    have hz_or : orient2D (ν u) (ν v) (ν z₁) < 0 := by
      rw [orient2D_swap12]; linarith
    exact disjoint_segment_of_orient2D_pos_neg
      (hD.injective_vertex.ne (G.ne_of_adj huv_G)) huw₁'_or hz_or

end Counting

/-! ### 3. Main Theorem (Goddard–Katchalski–Kleitman Threshold) -/

/-- **Goddard–Katchalski–Kleitman (1996) three-disjoint-edges threshold**: every general-position
straight-line drawing of a finite simple graph `G` on `V` with at least `3 * |V| + 1` edges
contains three pairwise disconnected edges (equivalently, three pairwise disjoint closed edge
segments). -/
theorem exists_three_pairwise_edgesDisconnected_of_three_mul_add_one
    {V : Type u} [Fintype V] (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2))
    (hD : G.IsGeneralPositionDrawing ν)
    (hedges : 3 * Fintype.card V + 1 ≤ G.edgeSet.ncard) :
    ∃ e₁ e₂ e₃ : Sym2 V,
      G.EdgesDisconnected ν e₁ e₂ ∧ G.EdgesDisconnected ν e₁ e₃ ∧ G.EdgesDisconnected ν e₂ e₃ := by
  obtain ⟨u, v, huv, hlu, hlv⟩ := exists_good_stripGraph_edge hD hedges
  obtain ⟨w₁, w₁', hw₁, hw₁', hw_ord⟩ := exists_ordered_leftNbrs hD hlu
  obtain ⟨z₁, z₁', hz₁, hz₁', hz_ord⟩ := exists_ordered_leftNbrs hD hlv
  have hsum : 0 < orient2D (ν w₁) (ν u) (ν z₁) + orient2D (ν z₁) (ν v) (ν w₁) := by
    rw [orient2D_boundary_sum]
    linarith [(mem_leftNbrs.mp hw₁).2, (mem_leftNbrs.mp hz₁).2]
  by_cases h : 0 < orient2D (ν w₁) (ν u) (ν z₁)
  · exact exists_three_of_orient_pos hD huv hw₁ hw₁' hz₁ hw_ord h
  · exact exists_three_of_orient_pos hD huv.symm hz₁ hz₁' hw₁ hz_ord (by linarith)

end SimpleGraph

end
