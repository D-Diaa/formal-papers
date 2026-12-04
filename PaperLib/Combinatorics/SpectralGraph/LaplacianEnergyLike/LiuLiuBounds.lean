module

public import PaperLib.Combinatorics.SpectralGraph.LaplacianEnergyLike.Spectrum

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Second Laplacian Moment and Sharp Liu–Liu Bounds for `LEL(G)`

This module establishes the second combinatorial Laplacian spectral moment
$\sum_i \mu_i(G)^2 = \sum_v d_v^2 + 2|E(G)|$ and proves the sharp Liu–Liu lower and upper bounds
$\sqrt{2|E(G)|} \le \mathrm{LEL}(G) \le \sqrt{2}\,|E(G)|$ together with their exact equality
characterizations (`|E(G)| ≤ 1` and `∀ v, G.degree v ≤ 1`).

## Main declarations

- `PaperLib.SimpleGraph.trace_lapMatrix_sq_eq_sum_degree_sq_add_two_mul_card_edgeFinset`,
  `PaperLib.SimpleGraph.sum_lapMatrixEigenvalues_sq_eq_sum_degree_sq_add_two_mul_card_edgeFinset`.
- `PaperLib.SimpleGraph.sqrt_two_mul_card_edgeFinset_le_laplacianEnergyLike`,
  `PaperLib.SimpleGraph.laplacianEnergyLike_eq_sqrt_two_mul_card_edgeFinset_iff`.
- `PaperLib.SimpleGraph.laplacianEnergyLike_le_sqrt_two_mul_card_edgeFinset`,
  `PaperLib.SimpleGraph.laplacianEnergyLike_eq_sqrt_two_mul_iff_forall_degree_le_one`.
- `PaperLib.SimpleGraph.laplacianEnergyLike_le_two_mul_card_edgeFinset`,
  `PaperLib.SimpleGraph.laplacianEnergyLike_lt_two_mul_card_edgeFinset_of_ne_bot`,
  `PaperLib.SimpleGraph.laplacianEnergyLike_top_fin_two`,
  `PaperLib.SimpleGraph.laplacianEnergyLike_top_fin_three`.
-/

public section

noncomputable section

open Module Matrix
open scoped InnerProductSpace Matrix

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section LiuLiuBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 1. Second Laplacian Spectral Moment -/

/-- The trace of `(G.lapMatrix ℝ) ^ 2` equals `∑ v, (G.degree v) ^ 2 + 2 * card E(G)`. -/
theorem trace_lapMatrix_sq_eq_sum_degree_sq_add_two_mul_card_edgeFinset (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] :
    ((G.lapMatrix ℝ) ^ 2).trace =
      (∑ v : V, (G.degree v : ℝ) ^ 2) + 2 * (G.edgeFinset.card : ℝ) := by
  have hdiag (u : V) :
      ((G.lapMatrix ℝ) ^ 2) u u = (G.degree u : ℝ) ^ 2 + (G.degree u : ℝ) := by
    rw [sq, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    have huu : G.lapMatrix ℝ u u * G.lapMatrix ℝ u u = (G.degree u : ℝ) ^ 2 := by
      simp [_root_.SimpleGraph.lapMatrix, _root_.SimpleGraph.degMatrix,
        _root_.SimpleGraph.irrefl, sq]
    have hoff :
        ∑ v ∈ Finset.univ.erase u, G.lapMatrix ℝ u v * G.lapMatrix ℝ v u = (G.degree u : ℝ) := by
      have hterm (v : V) (hv : v ∈ Finset.univ.erase u) :
          G.lapMatrix ℝ u v * G.lapMatrix ℝ v u = if G.Adj u v then 1 else 0 := by
        have hne : u ≠ v := (Finset.mem_erase.mp hv).1.symm
        simp only [_root_.SimpleGraph.lapMatrix, Matrix.sub_apply, _root_.SimpleGraph.degMatrix,
          Matrix.diagonal_apply, _root_.SimpleGraph.adjMatrix_apply, hne, hne.symm, ↓reduceIte,
          zero_sub]
        by_cases hadj : G.Adj u v
        · simp [hadj, hadj.symm]
        · have hnot : ¬ G.Adj v u := fun h ↦ hadj h.symm
          simp [hadj, hnot]
      rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
      have hfilt :
          (Finset.univ.erase u).filter (G.Adj u) = G.neighborFinset u := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          mem_neighborFinset]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩
      rw [hfilt, G.card_neighborFinset_eq_degree]
    rw [huu, hoff]
  rw [Matrix.trace, show (∑ u : V, Matrix.diag ((G.lapMatrix ℝ) ^ 2) u) =
      ∑ u : V, ((G.degree u : ℝ) ^ 2 + (G.degree u : ℝ)) from
    Finset.sum_congr rfl fun u _ ↦ hdiag u, Finset.sum_add_distrib]
  congr 1
  rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]

/-- The sum of squares of the combinatorial Laplacian eigenvalues of `G` equals
`∑ v, (G.degree v) ^ 2 + 2 * card E(G)`. -/
theorem sum_lapMatrixEigenvalues_sq_eq_sum_degree_sq_add_two_mul_card_edgeFinset
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), lapMatrixEigenvalues G i ^ 2 =
      (∑ v : V, (G.degree v : ℝ) ^ 2) + 2 * (G.edgeFinset.card : ℝ) := by
  let hH := G.isHermitian_lapMatrix (R := ℝ)
  have hsum :
      ∑ i : Fin (Fintype.card V), lapMatrixEigenvalues G i ^ 2 =
        ∑ v : V, hH.eigenvalues v ^ 2 := by
    refine Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) _ _
      fun i ↦ ?_
    simp [lapMatrixEigenvalues_def, Matrix.IsHermitian.eigenvalues]
  have htr : ((G.lapMatrix ℝ) ^ 2).trace = ∑ v : V, hH.eigenvalues v ^ 2 := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hH.trace_pow_eq_sum_eigenvalues_pow 2
  rw [hsum, ← htr, trace_lapMatrix_sq_eq_sum_degree_sq_add_two_mul_card_edgeFinset]

/-! ### 2. Sharp Liu--Liu Lower Bound and Equality Characterization -/

/-- **Liu--Liu lower bound on `LEL`**: for any finite simple graph `G` with `m = card E(G)` edges,
`√(2 * m) ≤ laplacianEnergyLike G`. -/
theorem sqrt_two_mul_card_edgeFinset_le_laplacianEnergyLike (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] :
    √(2 * (G.edgeFinset.card : ℝ)) ≤ laplacianEnergyLike G := by
  refine Real.sqrt_le_iff.mpr ⟨laplacianEnergyLike_nonneg G, ?_⟩
  rw [← sum_lapMatrixEigenvalues_eq_two_mul_card_edgeFinset G, laplacianEnergyLike_def]
  have hle :
      ∑ i : Fin (Fintype.card V), (√(lapMatrixEigenvalues G i)) ^ 2 ≤
        (∑ i : Fin (Fintype.card V), √(lapMatrixEigenvalues G i)) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ Real.sqrt_nonneg _
  refine (le_of_eq ?_).trans hle
  exact Finset.sum_congr rfl fun i _ ↦ (Real.sq_sqrt (lapMatrixEigenvalues_nonneg G i)).symm

private lemma sum_lapMatrixEigenvalues_sq_eq_sq_sum_iff_card_edgeFinset_le_one
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (∑ i : Fin (Fintype.card V), lapMatrixEigenvalues G i ^ 2 =
      (∑ i : Fin (Fintype.card V), lapMatrixEigenvalues G i) ^ 2) ↔ G.edgeFinset.card ≤ 1 := by
  rw [sum_lapMatrixEigenvalues_sq_eq_sum_degree_sq_add_two_mul_card_edgeFinset G,
    sum_lapMatrixEigenvalues_eq_two_mul_card_edgeFinset G]
  constructor
  · intro heq
    have hdeg_le :
        ∑ u : V, (G.degree u : ℝ) ^ 2 ≤
          (G.edgeFinset.card : ℝ) * ∑ u : V, (G.degree u : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.degree_le_card_edgeFinset u))
        (Nat.cast_nonneg _)
    have hsum_deg : ∑ u : V, (G.degree u : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
      rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
    rw [hsum_deg] at hdeg_le
    have hquad : 2 * (G.edgeFinset.card : ℝ) ^ 2 ≤ 2 * (G.edgeFinset.card : ℝ) := by linarith
    by_contra! hgt
    have hm2 : (2 : ℝ) ≤ (G.edgeFinset.card : ℝ) := Nat.ofNat_le_cast.mpr hgt
    nlinarith only [hquad, hm2]
  · intro hle1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hsum_deg : ∑ u : V, G.degree u = 0 := by
        rw [G.sum_degrees_eq_twice_card_edges, h0, mul_zero]
      have hall0 : ∀ u : V, G.degree u = 0 := fun u ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hsum_deg u
          (Finset.mem_univ u)
      simp [h0, hall0]
    · have hdeg_le1 : ∀ u : V, G.degree u ≤ 1 := fun u ↦
        (G.degree_le_card_edgeFinset u).trans (le_of_eq h1)
      have hdeg_sq : ∀ u : V, (G.degree u : ℝ) ^ 2 = (G.degree u : ℝ) := fun u ↦ by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hdeg_le1 u) with hu0 | hu1
        · simp [hu0]
        · simp [hu1]
      rw [Finset.sum_congr rfl fun u _ ↦ hdeg_sq u, ← Nat.cast_sum,
        G.sum_degrees_eq_twice_card_edges, h1]
      norm_num

/-- **Sharp lower-equality characterization**: `laplacianEnergyLike G = √(2 * card E(G))` holds if
and only if `card E(G) ≤ 1` (i.e., `G` is either edgeless or has a single edge). -/
theorem laplacianEnergyLike_eq_sqrt_two_mul_card_edgeFinset_iff (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] :
    laplacianEnergyLike G = √(2 * (G.edgeFinset.card : ℝ)) ↔ G.edgeFinset.card ≤ 1 := by
  rw [← sum_lapMatrixEigenvalues_sq_eq_sq_sum_iff_card_edgeFinset_le_one G]
  have hsq_eq :
      laplacianEnergyLike G = √(2 * (G.edgeFinset.card : ℝ)) ↔
        laplacianEnergyLike G ^ 2 = 2 * (G.edgeFinset.card : ℝ) := by
    refine ⟨fun h ↦ by rw [h, Real.sq_sqrt (by positivity)], fun h ↦ ?_⟩
    have h1 := Real.sqrt_sq (laplacianEnergyLike_nonneg G)
    rw [h] at h1
    exact h1.symm
  rw [hsq_eq, ← sum_lapMatrixEigenvalues_eq_two_mul_card_edgeFinset G, laplacianEnergyLike_def]
  have hsplit_sqrt :
      (∑ i : Fin (Fintype.card V), √(lapMatrixEigenvalues G i)) ^ 2 =
        (∑ i : Fin (Fintype.card V), lapMatrixEigenvalues G i) +
          ∑ i : Fin (Fintype.card V), ∑ j ∈ Finset.univ.erase i,
            √(lapMatrixEigenvalues G i) * √(lapMatrixEigenvalues G j) := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← sq,
      Real.sq_sqrt (lapMatrixEigenvalues_nonneg G a)]
  have hsplit_mu :
      (∑ i : Fin (Fintype.card V), lapMatrixEigenvalues G i) ^ 2 =
        (∑ i : Fin (Fintype.card V), lapMatrixEigenvalues G i ^ 2) +
          ∑ i : Fin (Fintype.card V), ∑ j ∈ Finset.univ.erase i,
            lapMatrixEigenvalues G i * lapMatrixEigenvalues G j := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), sq]
  rw [hsplit_sqrt, hsplit_mu]
  constructor
  · intro heq
    have hoff0 :
        ∑ i : Fin (Fintype.card V), ∑ j ∈ Finset.univ.erase i,
          √(lapMatrixEigenvalues G i) * √(lapMatrixEigenvalues G j) = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ by positivity).mp hoff0
    have hoff_mu :
        ∑ i : Fin (Fintype.card V), ∑ j ∈ Finset.univ.erase i,
          lapMatrixEigenvalues G i * lapMatrixEigenvalues G j = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      have hprod := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp (hall i hi) j hj
      have hsq := congrArg (· ^ 2) hprod
      simpa [mul_pow, Real.sq_sqrt (lapMatrixEigenvalues_nonneg G i),
        Real.sq_sqrt (lapMatrixEigenvalues_nonneg G j)] using hsq
    linarith
  · intro heq
    have hoff_mu :
        ∑ i : Fin (Fintype.card V), ∑ j ∈ Finset.univ.erase i,
          lapMatrixEigenvalues G i * lapMatrixEigenvalues G j = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (lapMatrixEigenvalues_nonneg G i)
        (lapMatrixEigenvalues_nonneg G j)).mp hoff_mu
    have hoff0 :
        ∑ i : Fin (Fintype.card V), ∑ j ∈ Finset.univ.erase i,
          √(lapMatrixEigenvalues G i) * √(lapMatrixEigenvalues G j) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      have hprod := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        mul_nonneg (lapMatrixEigenvalues_nonneg G i)
          (lapMatrixEigenvalues_nonneg G b)).mp (hall i hi) j hj
      rw [← Real.sqrt_mul (lapMatrixEigenvalues_nonneg G i), hprod, Real.sqrt_zero]
    linarith

/-! ### 3. Sharp Liu--Liu Upper Bound and Equality Characterization -/

private def singleEdgeGraph (e : Sym2 V) : _root_.SimpleGraph V where
  Adj x y := x ≠ y ∧ s(x, y) = e
  symm := ⟨fun _ _ ⟨hne, he⟩ ↦ ⟨hne.symm, Sym2.eq_swap.trans he⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private instance instDecidableRelSingleEdgeGraph (e : Sym2 V) :
    DecidableRel (singleEdgeGraph e).Adj := fun x y ↦
  inferInstanceAs (Decidable (x ≠ y ∧ s(x, y) = e))

omit [Fintype V] [DecidableEq V] in
@[simp]
private lemma singleEdgeGraph_adj (e : Sym2 V) (x y : V) :
    (singleEdgeGraph e).Adj x y ↔ x ≠ y ∧ s(x, y) = e :=
  Iff.rfl

/-- **Liu--Liu upper bound on `LEL`**: for any finite simple graph `G` with `m = card E(G)` edges,
`laplacianEnergyLike G ≤ √2 * m`. -/
theorem laplacianEnergyLike_le_sqrt_two_mul_card_edgeFinset (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] :
    laplacianEnergyLike G ≤ √2 * (G.edgeFinset.card : ℝ) := by
  have hgeneral : ∀ m : ℕ, ∀ (H : _root_.SimpleGraph V) [DecidableRel H.Adj],
      H.edgeFinset.card = m → laplacianEnergyLike H ≤ √2 * (m : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro H _ h0
      have hbot : H = ⊥ := edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp h0)
      subst hbot
      simp [laplacianEnergyLike_bot]
    | succ k ih =>
      intro H _ hk
      have hne : H.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e, he⟩ := hne
      have hle_He : singleEdgeGraph e ≤ H := by
        rintro u v ⟨_, rfl⟩
        simpa using he
      have hHe_edges : (singleEdgeGraph e).edgeFinset = {e} := by
        ext f
        induction f using Sym2.ind with
        | _ u v =>
        rw [mem_edgeFinset, mem_edgeSet, singleEdgeGraph_adj, Finset.mem_singleton]
        refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
        have hadj : H.Adj u v := by simpa using (h ▸ he : s(u, v) ∈ H.edgeFinset)
        exact H.ne_of_adj hadj
      have hHe_card : (singleEdgeGraph e).edgeFinset.card = 1 := by
        rw [hHe_edges, Finset.card_singleton]
      have hHe_lel : laplacianEnergyLike (singleEdgeGraph e) = √2 := by
        have heq := (laplacianEnergyLike_eq_sqrt_two_mul_card_edgeFinset_iff
          (singleEdgeGraph e)).mpr (le_of_eq hHe_card)
        rw [hHe_card, Nat.cast_one, mul_one] at heq
        exact heq
      let _ : DecidableRel (H \ singleEdgeGraph e).Adj := inferInstance
      have hdiff_edges :
          (@edgeFinset V (H \ singleEdgeGraph e) (H \ singleEdgeGraph e).fintypeEdgeSet) =
            H.edgeFinset.erase e := by
        ext f
        induction f using Sym2.ind with
        | _ u v =>
        dsimp only [edgeFinset]
        rw [@Set.mem_toFinset _ _ (H \ singleEdgeGraph e).fintypeEdgeSet, mem_edgeSet, sdiff_adj,
          singleEdgeGraph_adj, not_and, Finset.mem_erase,
          @Set.mem_toFinset _ _ H.fintypeEdgeSet, mem_edgeSet]
        exact ⟨fun ⟨hH, hnot⟩ ↦ ⟨fun h ↦ hnot (H.ne_of_adj hH) h, hH⟩,
          fun ⟨hne_e, hH⟩ ↦ ⟨hH, fun _ ↦ hne_e⟩⟩
      have hdiff_card :
          (@edgeFinset V (H \ singleEdgeGraph e) (H \ singleEdgeGraph e).fintypeEdgeSet).card =
            k := by
        rw [hdiff_edges, Finset.card_erase_of_mem he, hk]
        rfl
      calc
        laplacianEnergyLike H
          ≤ laplacianEnergyLike (singleEdgeGraph e) +
              laplacianEnergyLike (H \ singleEdgeGraph e) :=
            laplacianEnergyLike_le_add_sdiff hle_He
        _ ≤ √2 + √2 * (k : ℝ) :=
            add_le_add (le_of_eq hHe_lel) (ih (H \ singleEdgeGraph e) hdiff_card)
        _ = √2 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  exact hgeneral G.edgeFinset.card G rfl

private def twoEdgeStar (v u w : V) (hvu : v ≠ u) (hvw : v ≠ w) : _root_.SimpleGraph V where
  Adj x y := (x = v ∧ y = u) ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = w) ∨ (x = w ∧ y = v)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact hvu h2
    · exact hvu h2.symm
    · exact hvw h2
    · exact hvw h2.symm⟩

private instance instDecidableRelTwoEdgeStar (v u w : V) (hvu : v ≠ u) (hvw : v ≠ w) :
    DecidableRel (twoEdgeStar v u w hvu hvw).Adj := fun x y ↦
  inferInstanceAs
    (Decidable ((x = v ∧ y = u) ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = w) ∨ (x = w ∧ y = v)))

omit [Fintype V] in
@[simp]
private lemma twoEdgeStar_adj (v u w : V) (hvu : v ≠ u) (hvw : v ≠ w) (x y : V) :
    (twoEdgeStar v u w hvu hvw).Adj x y ↔
      (x = v ∧ y = u) ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = w) ∨ (x = w ∧ y = v) :=
  Iff.rfl

private lemma twoEdgeStar_degrees_and_card {v u w : V}
    (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w) :
    (twoEdgeStar v u w hvu hvw).degree v = 2 ∧
      (twoEdgeStar v u w hvu hvw).degree u = 1 ∧
      (twoEdgeStar v u w hvu hvw).degree w = 1 ∧
      (∀ z, z ≠ v → z ≠ u → z ≠ w → (twoEdgeStar v u w hvu hvw).degree z = 0) ∧
      (twoEdgeStar v u w hvu hvw).edgeFinset.card = 2 := by
  let P := twoEdgeStar v u w hvu hvw
  have hdeg_v : P.degree v = 2 := by
    rw [← P.card_neighborFinset_eq_degree]
    have hnb : P.neighborFinset v = {u, w} := by
      ext z
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      dsimp only [P]
      rw [twoEdgeStar_adj]
      exact ⟨fun h ↦ by rcases h with ⟨-, rfl⟩ | ⟨h1, -⟩ | ⟨-, rfl⟩ | ⟨h1, -⟩
                        · exact Or.inl rfl
                        · exact absurd h1 hvu
                        · exact Or.inr rfl
                        · exact absurd h1 hvw,
        fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨rfl, h1⟩) (fun h2 ↦ Or.inr (Or.inr (Or.inl ⟨rfl, h2⟩)))⟩
    rw [hnb, Finset.card_pair huw]
  have hdeg_u : P.degree u = 1 := by
    rw [← P.card_neighborFinset_eq_degree]
    have hnb : P.neighborFinset u = {v} := by
      ext z
      rw [mem_neighborFinset, Finset.mem_singleton]
      dsimp only [P]
      rw [twoEdgeStar_adj]
      exact ⟨fun h ↦ by rcases h with ⟨h1, -⟩ | ⟨-, rfl⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
                        · exact absurd h1 hvu.symm
                        · rfl
                        · exact absurd h1 hvu.symm
                        · exact absurd h1 huw,
        fun h ↦ Or.inr (Or.inl ⟨rfl, h⟩)⟩
    rw [hnb, Finset.card_singleton]
  have hdeg_w : P.degree w = 1 := by
    rw [← P.card_neighborFinset_eq_degree]
    have hnb : P.neighborFinset w = {v} := by
      ext z
      rw [mem_neighborFinset, Finset.mem_singleton]
      dsimp only [P]
      rw [twoEdgeStar_adj]
      exact ⟨fun h ↦ by rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, rfl⟩
                        · exact absurd h1 hvw.symm
                        · exact absurd h1 huw.symm
                        · exact absurd h1 hvw.symm
                        · rfl,
        fun h ↦ Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))⟩
    rw [hnb, Finset.card_singleton]
  have hdeg_other : ∀ z, z ≠ v → z ≠ u → z ≠ w → P.degree z = 0 := fun z hzv hzu hzw ↦ by
    rw [← P.card_neighborFinset_eq_degree]
    have hnb : P.neighborFinset z = ∅ := by
      ext q
      simp only [mem_neighborFinset, Finset.notMem_empty, iff_false]
      dsimp only [P]
      rw [twoEdgeStar_adj]
      rintro (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩)
      · exact hzv h1
      · exact hzu h1
      · exact hzv h1
      · exact hzw h1
    rw [hnb, Finset.card_empty]
  have hP_card : P.edgeFinset.card = 2 := by
    have hsum := P.sum_degrees_eq_twice_card_edges
    rw [← Finset.sum_subset (s₁ := {v, u, w}) (Finset.subset_univ _)
      (fun z _ hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        exact hdeg_other z hz.1 hz.2.1 hz.2.2),
      Finset.sum_insert (by simp [hvu, hvw]), Finset.sum_pair huw, hdeg_v, hdeg_u, hdeg_w] at hsum
    omega
  exact ⟨hdeg_v, hdeg_u, hdeg_w, hdeg_other, hP_card⟩

private lemma laplacianEnergyLike_twoEdgeStar_lt {v u w : V}
    (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w) :
    laplacianEnergyLike (twoEdgeStar v u w hvu hvw) < 2 * √2 := by
  let P := twoEdgeStar v u w hvu hvw
  have hcard3 : 3 ≤ Fintype.card V := by
    have hc : ({v, u, w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hvu, hvw]),
        Finset.card_insert_of_notMem (by simp [huw]), Finset.card_singleton]
    exact hc ▸ Finset.card_le_univ _
  obtain ⟨hdeg_v, hdeg_u, hdeg_w, hdeg_other, hP_card⟩ :
      P.degree v = 2 ∧ P.degree u = 1 ∧ P.degree w = 1 ∧
        (∀ z, z ≠ v → z ≠ u → z ≠ w → P.degree z = 0) ∧ P.edgeFinset.card = 2 :=
    twoEdgeStar_degrees_and_card hvu hvw huw
  have hrk_le2 : (P.lapMatrix ℝ).rank ≤ 2 := by
    let g1 : V → ℝ := Pi.single v 1 - Pi.single u 1
    let g2 : V → ℝ := Pi.single v 1 - Pi.single w 1
    have hLP : P.lapMatrix ℝ = Matrix.vecMulVec g1 g1 + Matrix.vecMulVec g2 g2 := by
      refine Matrix.ext fun a b ↦ ?_
      simp only [_root_.SimpleGraph.lapMatrix, Matrix.sub_apply, _root_.SimpleGraph.degMatrix,
        Matrix.diagonal_apply, _root_.SimpleGraph.adjMatrix_apply, Matrix.add_apply,
        Matrix.vecMulVec_apply, g1, g2, Pi.sub_apply]
      by_cases hav : a = v
      · subst hav
        rw [hdeg_v]
        by_cases hbv : b = a
        · subst hbv; simp [P, hvu, hvw]; ring
        · by_cases hbu : b = u
          · subst hbu; simp [P, hbv, hvu, huw]
          · by_cases hbw : b = w
            · subst hbw; simp [P, hbv, hbu, hvw]
            · simp [P, hbv, hbu, hbw, Ne.symm hbv]
      · by_cases hau : a = u
        · subst hau
          rw [hdeg_u]
          by_cases hbv : b = v
          · subst hbv; simp [P, hav, huw, hvw]
          · by_cases hbu : b = a
            · subst hbu; simp [P, hav, huw]
            · simp [P, hav, hbv, hbu, huw, Ne.symm hbu]
        · by_cases haw : a = w
          · subst haw
            rw [hdeg_w]
            by_cases hbv : b = v
            · subst hbv; simp [P, hav, hau]
            · by_cases hbw : b = a
              · subst hbw; simp [P, hav, hau]
              · simp [P, hav, hau, hbv, hbw, Ne.symm hbw]
          · rw [hdeg_other a hav hau haw]
            by_cases hab : a = b
            · subst hab; simp [P, hav, hau, haw]
            · simp [P, hav, hau, haw, hab]
    have hlin :
        (Matrix.vecMulVec g1 g1 + Matrix.vecMulVec g2 g2).mulVecLin =
          (Matrix.vecMulVec g1 g1).mulVecLin + (Matrix.vecMulVec g2 g2).mulVecLin := by
      ext x
      simp
    rw [hLP, Matrix.rank, hlin]
    have hmono := Submodule.finrank_mono
      (LinearMap.range_add_le (Matrix.vecMulVec g1 g1).mulVecLin
        (Matrix.vecMulVec g2 g2).mulVecLin)
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (Matrix.vecMulVec g1 g1).mulVecLin)
      (LinearMap.range (Matrix.vecMulVec g2 g2).mulVecLin)
    have hr1 : finrank ℝ (LinearMap.range (Matrix.vecMulVec g1 g1).mulVecLin) ≤ 1 :=
      Matrix.rank_vecMulVec_le g1 g1
    have hr2 : finrank ℝ (LinearMap.range (Matrix.vecMulVec g2 g2).mulVecLin) ≤ 1 :=
      Matrix.rank_vecMulVec_le g2 g2
    omega
  have hk_zero : ∀ k : Fin (Fintype.card V), 2 ≤ k.val → lapMatrixEigenvalues P k = 0 :=
    fun k hk ↦ lapMatrixEigenvalues_eq_zero_of_rank_le P hrk_le2 hk
  let i0 : Fin (Fintype.card V) := ⟨0, by omega⟩
  let i1 : Fin (Fintype.card V) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by simpa [i0, i1] using congrArg Fin.val h
  have hnot01 : ∀ k : Fin (Fintype.card V), k ∉ ({i0, i1} : Finset _) → 2 ≤ k.val := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have h0 : k.val ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
    have h1 : k.val ≠ 1 := fun h ↦ hk.2 (Fin.ext h)
    omega
  have hsum_mu : lapMatrixEigenvalues P i0 + lapMatrixEigenvalues P i1 = 4 := by
    have hs := sum_lapMatrixEigenvalues_eq_two_mul_card_edgeFinset P
    rw [hP_card, ← Finset.sum_subset (s₁ := {i0, i1}) (Finset.subset_univ _)
      (fun k _ hk ↦ hk_zero k (hnot01 k hk)), Finset.sum_pair hi01] at hs
    norm_num at hs
    exact hs
  have hsum_sq : lapMatrixEigenvalues P i0 ^ 2 + lapMatrixEigenvalues P i1 ^ 2 = 10 := by
    have hs := sum_lapMatrixEigenvalues_sq_eq_sum_degree_sq_add_two_mul_card_edgeFinset P
    rw [hP_card, ← Finset.sum_subset (s₁ := {i0, i1}) (Finset.subset_univ _)
      (fun k _ hk ↦ by simp [hk_zero k (hnot01 k hk)]), Finset.sum_pair hi01,
      ← Finset.sum_subset (s₁ := {v, u, w}) (Finset.subset_univ _)
      (fun z _ hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        simp [hdeg_other z hz.1 hz.2.1 hz.2.2]),
      Finset.sum_insert (by simp [hvu, hvw]), Finset.sum_pair huw,
      hdeg_v, hdeg_u, hdeg_w] at hs
    norm_num at hs
    exact hs
  have hlel_eq : laplacianEnergyLike P =
      √(lapMatrixEigenvalues P i0) + √(lapMatrixEigenvalues P i1) := by
    rw [laplacianEnergyLike_def, ← Finset.sum_subset (s₁ := {i0, i1}) (Finset.subset_univ _)
      (fun k _ hk ↦ by rw [hk_zero k (hnot01 k hk), Real.sqrt_zero])]
    exact Finset.sum_pair hi01
  have hprod_mu : lapMatrixEigenvalues P i0 * lapMatrixEigenvalues P i1 = 3 := by nlinarith
  have hsqrt_prod : √(lapMatrixEigenvalues P i0) * √(lapMatrixEigenvalues P i1) = √3 := by
    rw [← Real.sqrt_mul (lapMatrixEigenvalues_nonneg P i0), hprod_mu]
  have hsqrt3_lt : √3 < (2 : ℝ) := by
    rw [Real.sqrt_lt' (by positivity)]
    norm_num
  have hsq_lt : (√(lapMatrixEigenvalues P i0) + √(lapMatrixEigenvalues P i1)) ^ 2 <
      (2 * √2) ^ 2 := by
    have h1 : (√(lapMatrixEigenvalues P i0) + √(lapMatrixEigenvalues P i1)) ^ 2 =
        lapMatrixEigenvalues P i0 + lapMatrixEigenvalues P i1 +
          2 * (√(lapMatrixEigenvalues P i0) * √(lapMatrixEigenvalues P i1)) := by
      nlinarith [Real.sq_sqrt (lapMatrixEigenvalues_nonneg P i0),
        Real.sq_sqrt (lapMatrixEigenvalues_nonneg P i1)]
    have h2 : (2 * √2) ^ 2 = 8 := by nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
    linarith
  rw [hlel_eq]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt

private lemma laplacianEnergyLike_eq_sqrt_two_mul_of_forall_degree_le_one
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (hdeg1 : ∀ v : V, G.degree v ≤ 1) :
    laplacianEnergyLike G = √2 * (G.edgeFinset.card : ℝ) := by
  have hL_sq : (G.lapMatrix ℝ) ^ 2 = (2 : ℝ) • G.lapMatrix ℝ := by
    ext u v
    rw [sq, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hdeg1 u) with h0 | h1
    · have hrow0 : ∀ w : V, G.lapMatrix ℝ u w = 0 := fun w ↦ by
        simp only [_root_.SimpleGraph.lapMatrix, Matrix.sub_apply, _root_.SimpleGraph.degMatrix,
          Matrix.diagonal_apply, _root_.SimpleGraph.adjMatrix_apply]
        by_cases huw : u = w
        · subst huw; simp [h0]
        · have hnot : ¬ G.Adj u w := fun hadj ↦ by
            have hw : w ∈ G.neighborFinset u := by simpa using hadj
            have : 1 ≤ G.degree u := by
              rw [← G.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨w, hw⟩
            omega
          simp [huw, hnot]
      simp [hrow0]
    · rw [← G.card_neighborFinset_eq_degree] at h1
      obtain ⟨u', hu'⟩ := Finset.card_eq_one.mp h1
      have hadj_uu' : G.Adj u u' := by
        simpa using (hu' ▸ Finset.mem_singleton_self u' : u' ∈ G.neighborFinset u)
      have hu_ne_u' : u ≠ u' := G.ne_of_adj hadj_uu'
      have hdeg_u' : G.degree u' = 1 := by
        have hle := hdeg1 u'
        have hu_mem : u ∈ G.neighborFinset u' := by simpa using hadj_uu'.symm
        have hge : 1 ≤ G.degree u' := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨u, hu_mem⟩
        omega
      have hu'_nb : G.neighborFinset u' = {u} := by
        rw [← G.card_neighborFinset_eq_degree] at hdeg_u'
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdeg_u'
        have hmem : u ∈ G.neighborFinset u' := by simpa using hadj_uu'.symm
        rw [hz, Finset.mem_singleton] at hmem
        subst hmem
        exact hz
      have hrow_u : ∀ w : V,
          G.lapMatrix ℝ u w = if w = u then 1 else if w = u' then -1 else 0 := by
        intro w
        simp only [_root_.SimpleGraph.lapMatrix, Matrix.sub_apply, _root_.SimpleGraph.degMatrix,
          Matrix.diagonal_apply, _root_.SimpleGraph.adjMatrix_apply]
        by_cases hwu : w = u
        · subst hwu
          have hdu : G.degree w = 1 := by rw [← G.card_neighborFinset_eq_degree]; exact h1
          simp [hdu, _root_.SimpleGraph.irrefl]
        · have hwu_iff : G.Adj u w ↔ w = u' := by
            rw [← mem_neighborFinset, hu', Finset.mem_singleton]
          by_cases hwu' : w = u'
          · subst hwu'; simp [hwu, Ne.symm hwu, hadj_uu']
          · simp [hwu, Ne.symm hwu, hwu_iff, hwu']
      have hcol_u : G.lapMatrix ℝ u v = if v = u then 1 else if v = u' then -1 else 0 :=
        hrow_u v
      have hcol_u' : G.lapMatrix ℝ u' v = if v = u' then 1 else if v = u then -1 else 0 := by
        simp only [_root_.SimpleGraph.lapMatrix, Matrix.sub_apply, _root_.SimpleGraph.degMatrix,
          Matrix.diagonal_apply, _root_.SimpleGraph.adjMatrix_apply]
        by_cases hvu' : v = u'
        · subst hvu'; simp [hdeg_u', _root_.SimpleGraph.irrefl]
        · have hvu_iff : G.Adj u' v ↔ v = u := by
            rw [← mem_neighborFinset, hu'_nb, Finset.mem_singleton]
          by_cases hvu : v = u
          · subst hvu; simp [hvu', hu_ne_u'.symm, hadj_uu'.symm]
          · simp [hvu', Ne.symm hvu', hvu_iff, hvu]
      have hsum_split :
          ∑ x : V, G.lapMatrix ℝ u x * G.lapMatrix ℝ x v =
            G.lapMatrix ℝ u u * G.lapMatrix ℝ u v +
              G.lapMatrix ℝ u u' * G.lapMatrix ℝ u' v := by
        rw [← Finset.sum_subset (s₁ := {u, u'}) (Finset.subset_univ _)
          (fun x _ hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp [hrow_u x, hx.1, hx.2])]
        exact Finset.sum_pair hu_ne_u'
      rw [hsum_split, hrow_u u, hrow_u u', hcol_u, hcol_u']
      by_cases hvu : v = u
      · subst hvu; simp [hu_ne_u', hu_ne_u'.symm]; ring
      · by_cases hvu' : v = u'
        · subst hvu'; simp [hvu]; ring
        · simp [hvu, hvu']
  have hmu_zero_or_two (i : Fin (Fintype.card V)) :
      lapMatrixEigenvalues G i = 0 ∨ lapMatrixEigenvalues G i = 2 := by
    let hH := G.isHermitian_lapMatrix (R := ℝ)
    let b := hH.eigenvectorBasis
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    have hv_ne : (b (e i) : V → ℝ) ≠ 0 := by
      intro h0
      have hn : ‖b (e i)‖ = 1 := b.orthonormal.1 (e i)
      have hlp0 : b (e i) = 0 := by ext x; exact congr_fun h0 x
      rw [hlp0, norm_zero] at hn
      norm_num at hn
    have hmul1 : (G.lapMatrix ℝ) *ᵥ (b (e i) : V → ℝ) =
        (lapMatrixEigenvalues G i) • (b (e i) : V → ℝ) := by
      rw [hH.mulVec_eigenvectorBasis]
      congr 1
      simp [lapMatrixEigenvalues_def, Matrix.IsHermitian.eigenvalues, e]
    have hmul2 : ((G.lapMatrix ℝ) ^ 2) *ᵥ (b (e i) : V → ℝ) =
        (lapMatrixEigenvalues G i ^ 2) • (b (e i) : V → ℝ) := by
      rw [sq, ← Matrix.mulVec_mulVec, hmul1, Matrix.mulVec_smul, hmul1, smul_smul, sq]
    rw [hL_sq, Matrix.smul_mulVec, hmul1, smul_smul] at hmul2
    have hsub0 :
        (lapMatrixEigenvalues G i ^ 2 - 2 * lapMatrixEigenvalues G i) • (b (e i) : V → ℝ) = 0 := by
      rw [sub_smul, hmul2, sub_self]
    have hscal := (smul_eq_zero.mp hsub0).resolve_right hv_ne
    have hfac : lapMatrixEigenvalues G i * (lapMatrixEigenvalues G i - 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h2
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  have hsqrt_lin (i : Fin (Fintype.card V)) :
      √(lapMatrixEigenvalues G i) = (√2 / 2) * lapMatrixEigenvalues G i := by
    rcases hmu_zero_or_two i with h0 | h2
    · simp [h0]
    · rw [h2]; ring
  rw [laplacianEnergyLike_def,
    show (∑ i : Fin (Fintype.card V), √(lapMatrixEigenvalues G i)) =
        ∑ i : Fin (Fintype.card V), (√2 / 2) * lapMatrixEigenvalues G i from
      Finset.sum_congr rfl fun i _ ↦ hsqrt_lin i,
    ← Finset.mul_sum, sum_lapMatrixEigenvalues_eq_two_mul_card_edgeFinset G]
  ring

/-- **Sharp upper-equality characterization**: `laplacianEnergyLike G = √2 * card E(G)` holds if
and only if every vertex of `G` has degree at most `1` (i.e., `G` consists of pairwise disjoint
edges and isolated vertices). -/
theorem laplacianEnergyLike_eq_sqrt_two_mul_iff_forall_degree_le_one (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] :
    laplacianEnergyLike G = √2 * (G.edgeFinset.card : ℝ) ↔ ∀ v : V, G.degree v ≤ 1 := by
  refine ⟨fun heq ↦ ?_, laplacianEnergyLike_eq_sqrt_two_mul_of_forall_degree_le_one G⟩
  by_contra! hdeg
  obtain ⟨v, hv⟩ := hdeg
  rw [← G.card_neighborFinset_eq_degree] at hv
  obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp hv
  have hvu : G.Adj v u := by simpa using hu
  have hvw : G.Adj v w := by simpa using hw
  have hvu_ne : v ≠ u := G.ne_of_adj hvu
  have hvw_ne : v ≠ w := G.ne_of_adj hvw
  let P : _root_.SimpleGraph V := twoEdgeStar v u w hvu_ne hvw_ne
  have hP_le : P ≤ G := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hvu
    · exact hvu.symm
    · exact hvw
    · exact hvw.symm
  have he_ne : (s(v, u) : Sym2 V) ≠ s(v, w) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨-, rfl⟩ | ⟨h1, -⟩)
    · exact huw rfl
    · exact hvw_ne h1
  have hP_edges : P.edgeFinset = {s(v, u), s(v, w)} := by
    ext f
    induction f using Sym2.ind with
    | _ x y =>
    rw [mem_edgeFinset, mem_edgeSet, Finset.mem_insert, Finset.mem_singleton,
      Sym2.eq_iff, Sym2.eq_iff]
    dsimp only [P]
    rw [twoEdgeStar_adj]
    tauto
  have hP_card : P.edgeFinset.card = 2 := by rw [hP_edges, Finset.card_pair he_ne]
  have hP_lt : laplacianEnergyLike P < 2 * √2 :=
    laplacianEnergyLike_twoEdgeStar_lt hvu_ne hvw_ne huw
  let _ : DecidableRel (G \ P).Adj := inferInstance
  have hdiff_edges :
      (@edgeFinset V (G \ P) (G \ P).fintypeEdgeSet) = G.edgeFinset \ P.edgeFinset := by
    ext f
    induction f using Sym2.ind with
    | _ x y =>
    dsimp only [edgeFinset]
    rw [@Set.mem_toFinset _ _ (G \ P).fintypeEdgeSet, Finset.mem_sdiff,
      @Set.mem_toFinset _ _ G.fintypeEdgeSet, @Set.mem_toFinset _ _ P.fintypeEdgeSet,
      mem_edgeSet, mem_edgeSet, mem_edgeSet, sdiff_adj]
  have hP_sub_edges : P.edgeFinset ⊆ G.edgeFinset := by
    intro f hf
    induction f using Sym2.ind with
    | _ x y =>
    have hadjP : P.Adj x y := by simpa using hf
    simpa using hP_le hadjP
  have hdiff_card :
      (@edgeFinset V (G \ P) (G \ P).fintypeEdgeSet).card + 2 = G.edgeFinset.card := by
    rw [hdiff_edges, Finset.card_sdiff_of_subset hP_sub_edges, hP_card]
    have hge2 : 2 ≤ G.edgeFinset.card := hP_card ▸ Finset.card_le_card hP_sub_edges
    omega
  have hG_le : laplacianEnergyLike G ≤ laplacianEnergyLike P + laplacianEnergyLike (G \ P) :=
    laplacianEnergyLike_le_add_sdiff hP_le
  have hRP_le :
      laplacianEnergyLike (G \ P) ≤
        √2 * ((@edgeFinset V (G \ P) (G \ P).fintypeEdgeSet).card : ℝ) :=
    laplacianEnergyLike_le_sqrt_two_mul_card_edgeFinset (G \ P)
  have hcast : √2 * (G.edgeFinset.card : ℝ) =
      2 * √2 + √2 * ((@edgeFinset V (G \ P) (G \ P).fintypeEdgeSet).card : ℝ) := by
    have hc : G.edgeFinset.card =
        (@edgeFinset V (G \ P) (G \ P).fintypeEdgeSet).card + 2 := hdiff_card.symm
    rw [hc]; push_cast; ring
  linarith

/-! ### 4. Comparison with `2 * card E(G)` and Domain-Authentic Witnesses -/

/-- Unconditionally for every finite simple graph `G`,
`laplacianEnergyLike G ≤ √2 * card E(G) ≤ 2 * card E(G)`. -/
theorem laplacianEnergyLike_le_two_mul_card_edgeFinset (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] :
    laplacianEnergyLike G ≤ √2 * (G.edgeFinset.card : ℝ) ∧
      √2 * (G.edgeFinset.card : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
  refine ⟨laplacianEnergyLike_le_sqrt_two_mul_card_edgeFinset G, ?_⟩
  have hsqrt2 : √2 ≤ (2 : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    norm_num
  exact mul_le_mul_of_nonneg_right hsqrt2 (Nat.cast_nonneg _)

/-- Whenever `G ≠ ⊥` (`1 ≤ card E(G)`),
`laplacianEnergyLike G ≤ √2 * card E(G) < 2 * card E(G)`. -/
theorem laplacianEnergyLike_lt_two_mul_card_edgeFinset_of_ne_bot {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    laplacianEnergyLike G ≤ √2 * (G.edgeFinset.card : ℝ) ∧
      √2 * (G.edgeFinset.card : ℝ) < 2 * (G.edgeFinset.card : ℝ) := by
  refine ⟨laplacianEnergyLike_le_sqrt_two_mul_card_edgeFinset G, ?_⟩
  have hpos : 0 < (G.edgeFinset.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (edgeFinset_nonempty.mpr hG))
  have hsqrt2_lt : √2 < (2 : ℝ) := by
    rw [Real.sqrt_lt' (by positivity)]
    norm_num
  exact mul_lt_mul_of_pos_right hsqrt2_lt hpos

/-- On `SimpleGraph (Fin 2)`, the complete graph `K₂ = ⊤` has `LEL(K₂) = √2`. -/
theorem laplacianEnergyLike_top_fin_two :
    laplacianEnergyLike (⊤ : _root_.SimpleGraph (Fin 2)) = √2 := by
  have hcard : (⊤ : _root_.SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
  have heq := (laplacianEnergyLike_eq_sqrt_two_mul_card_edgeFinset_iff
    (⊤ : _root_.SimpleGraph (Fin 2))).mpr (by omega)
  rw [hcard, Nat.cast_one, mul_one] at heq
  exact heq

/-- On `SimpleGraph (Fin 3)`, the complete graph `K₃ = ⊤` has `3` edges and strictly satisfies
`√6 < LEL(K₃) < 3 * √2` (`LEL(K₃) = 2 * √3`). -/
theorem laplacianEnergyLike_top_fin_three :
    √6 < laplacianEnergyLike (⊤ : _root_.SimpleGraph (Fin 3)) ∧
      laplacianEnergyLike (⊤ : _root_.SimpleGraph (Fin 3)) < 3 * √2 := by
  let K₃ : _root_.SimpleGraph (Fin 3) := ⊤
  have hcard : K₃.edgeFinset.card = 3 := by decide
  have hle1 := sqrt_two_mul_card_edgeFinset_le_laplacianEnergyLike K₃
  have hne1 : laplacianEnergyLike K₃ ≠ √(2 * (K₃.edgeFinset.card : ℝ)) := by
    intro h
    have := (laplacianEnergyLike_eq_sqrt_two_mul_card_edgeFinset_iff K₃).mp h
    omega
  have hle2 := laplacianEnergyLike_le_sqrt_two_mul_card_edgeFinset K₃
  have hne2 : laplacianEnergyLike K₃ ≠ √2 * (K₃.edgeFinset.card : ℝ) := by
    intro h
    have hdeg := (laplacianEnergyLike_eq_sqrt_two_mul_iff_forall_degree_le_one K₃).mp h 0
    have hdeg0 : K₃.degree 0 = 2 := by decide
    omega
  rw [hcard] at hle1 hne1 hle2 hne2
  refine ⟨?_, ?_⟩
  · have h6 : (2 * (3 : ℕ) : ℝ) = 6 := by norm_num
    rw [h6] at hle1 hne1
    exact lt_of_le_of_ne hle1 hne1.symm
  · have hrw : √2 * ((3 : ℕ) : ℝ) = 3 * √2 := by push_cast; ring
    rw [hrw] at hle2 hne2
    exact lt_of_le_of_ne hle2 hne2

end LiuLiuBounds

end PaperLib.SimpleGraph

end
