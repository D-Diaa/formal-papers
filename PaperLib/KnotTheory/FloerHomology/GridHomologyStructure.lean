module

public import PaperLib.KnotTheory.FloerHomology.GridCrossingChange
public import PaperLib.KnotTheory.FloerHomology.PolynomialTorsionOrder
public import TauCeti.KnotTheory.Grid.Homology.Series.SimplyBlocked

import PaperLib.KnotTheory.Grid.GridNumber
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.KnotTheory.Grid.Homology.ExactSequence
import TauCeti.KnotTheory.Grid.Homology.Finite
import TauCeti.KnotTheory.Grid.Homology.FullyBlockedBigraded
import TauCeti.KnotTheory.Grid.Homology.PartiallyBlocked
import TauCeti.KnotTheory.Grid.Rectangle.Count
import TauCeti.KnotTheory.Grid.TorusLink.EulerCharacteristic

/-!
# Universal Unknotting Finiteness, Rank-One Grid Homology Structure, and Trefoil Torsion Order

Under standard Lean axioms, structural theorems for knot grid homology and crossing-change
geometry on toroidal grids:

1. **Universal finiteness of unknotting number and Gordian distance on grid knots**: orientation
   reversal is a `GridLink.gordianEdist` isometry, every knot grid admits a finite crossing-change
   sequence to `GridLink.unknot`, and the Alishahi--Eftekhary bounds become finite-valued
   `|(t_K(L) : ℤ) - t_K(L')| ≤ d_G(L, L').toNat` and `t_K(L) ≤ u(L).toNat`.
2. **Rank-one PID structure theorem for `GH⁻(G; K)`**: over any `[Field K] [CharP K 2]`,
   `GH⁻(unknot 0; K) ≃ₗ[K[X]] K[X]`, and walking along a finite unknotting sequence gives
   `dim_{Frac(K[X])}(Frac(K[X]) ⊗_{K[X]} GH⁻(G; K)) = 1`, unconditional non-torsion,
   free-plus-torsion splitting, the `X`-primary PID decomposition
   `GH⁻(G; K) ≃ₗ[K[X]] K[X] × ∏_{i : Fin k} K[X] / (X^{m_i})` (`m_i ≥ 1`, `t_K(G) = sup_i m_i`),
   and `t_K(G) ≤ 1 ↔ GH⁻(G; K) ≃ K[X] × (K[X]/(X))^k`.
3. **Simply blocked rank formula `1 + 2k` and exact trefoil torsion order**: from the
   specialization exact sequence, `totalDim(GH-hat(G, i; K)) = 1 + 2k` and
   `t_K(G) = 0 ↔ totalDim(GH-hat(G, i; K)) = 1`. Together with the `ZMod 2` Euler-characteristic
   bound on `torusLink 1 2` and scalar retraction `t_{ZMod 2}(G) ≤ t_K(G)`, this gives
   `t_K(torusLink 1 2) = 1` over every field `K` of characteristic two.

## Main declarations

* `TauCeti.GridLink.isCrossingChange_reverse`, `TauCeti.GridLink.gordianEdist_reverse`,
  `TauCeti.GridLink.unknottingNumber_reverse`, `TauCeti.GridLink.IsKnot.unknottingNumber_ne_top`,
  `TauCeti.GridLink.IsKnot.gordianEdist_ne_top`,
  `TauCeti.GridLink.IsKnot.exists_walk_length_eq_gordianEdist`,
  `TauCeti.GridLink.IsKnot.exists_walk_length_eq_unknottingNumber`,
  `TauCeti.GridLink.IsKnot.abs_torsionOrder_sub_le_gordianEdist_toNat`,
  `TauCeti.GridLink.IsKnot.torsionOrder_le_unknottingNumber_toNat`.
* `TauCeti.GridDiagram.unblockedHomologyEquivUnknotZero`,
  `TauCeti.GridDiagram.IsKnot.finrank_baseChange_unblockedHomology_eq_one`,
  `TauCeti.GridDiagram.IsKnot.unblockedHomology_not_isTorsion`,
  `TauCeti.GridDiagram.IsKnot.exists_unblockedHomology_equiv_free_prod_torsion`,
  `TauCeti.GridDiagram.IsKnot.exists_unblockedHomology_pid_decomposition`,
  `TauCeti.GridDiagram.IsKnot.torsionOrder_le_one_iff_exists_unblockedHomology_equiv_quotient_X`.
* `TauCeti.GridDiagram.IsKnot.totalDim_bigradedSimplyBlockedHomologyPoincareSeries_eq`,
  `TauCeti.GridDiagram.IsKnot.torsionOrder_eq_zero_iff_totalDim_simplyBlocked_eq_one`,
  `TauCeti.GridDiagram.IsKnot.torsionOrder_zmod_two_le`,
  `TauCeti.GridDiagram.IsKnot.torsionOrder_torusLink_one_two`,
  `TauCeti.GridLink.IsKnot.torsionOrder_toGridLink_torusLink_one_two`,
  `TauCeti.GridDiagram.IsKnot.exists_unblockedHomology_torusLink_one_two_equiv_quotient_X`.
-/

public section

open MvPolynomial Polynomial LaurentPolynomial
open scoped TensorProduct

namespace TauCeti

/-! ### Part 1: Reversal isometry and universal finiteness of unknotting number -/

section ReversalIsometry

private theorem GridDiagram.columnsInterleaving_swapMarkings {n : ℕ} (G : GridDiagram n)
    (a b : Fin n) : G.swapMarkings.ColumnsInterleaving a b ↔ G.ColumnsInterleaving a b := by
  simp only [GridDiagram.columnsInterleaving_iff, GridDiagram.columnArc,
    GridDiagram.swapMarkings_O, GridDiagram.swapMarkings_X]; tauto

private theorem GridDiagram.isColumnCrossCommutation_swapMarkings {n : ℕ} (G G' : GridDiagram n) :
    G.swapMarkings.IsColumnCrossCommutation G'.swapMarkings ↔ G.IsColumnCrossCommutation G' := by
  simp only [GridDiagram.isColumnCrossCommutation_iff, GridDiagram.columnsInterleaving_swapMarkings]
  constructor <;> rintro ⟨a, h, heq⟩ <;> refine ⟨a, h, ?_⟩
  · simpa only [GridDiagram.swapMarkings_swapMarkings, GridDiagram.swapColumns_swapMarkings] using
      congrArg GridDiagram.swapMarkings heq
  · rw [heq, GridDiagram.swapColumns_swapMarkings]

private theorem GridDiagram.isCrossCommutation_swapMarkings {n : ℕ} (G G' : GridDiagram n) :
    G.swapMarkings.IsCrossCommutation G'.swapMarkings ↔ G.IsCrossCommutation G' := by
  rw [GridDiagram.isCrossCommutation_iff, GridDiagram.isCrossCommutation_iff,
    ← GridDiagram.isColumnCrossCommutation_transpose G.swapMarkings G'.swapMarkings,
    ← GridDiagram.isColumnCrossCommutation_transpose G G', GridDiagram.swapMarkings_transpose G,
    GridDiagram.swapMarkings_transpose G', GridDiagram.isColumnCrossCommutation_swapMarkings,
    GridDiagram.isColumnCrossCommutation_swapMarkings]

namespace GridLink

/-- Orientation reversal transports a crossing change between grid links. -/
theorem IsCrossingChange.reverse {L L' : GridLink} (h : IsCrossingChange L L') :
    IsCrossingChange L.reverse L'.reverse := by
  obtain ⟨n, G, G', hcross, rfl, rfl⟩ := (isCrossingChange_iff _ _).mp h
  simpa only [reverse_toGridLink] using
    ((GridDiagram.isCrossCommutation_swapMarkings G G').mpr hcross).isCrossingChange

/-- Orientation reversal preserves and reflects the crossing-change relation. -/
@[simp]
theorem isCrossingChange_reverse {L L' : GridLink} :
    IsCrossingChange L.reverse L'.reverse ↔ IsCrossingChange L L' :=
  ⟨fun h ↦ by simpa only [reverse_reverse] using h.reverse, IsCrossingChange.reverse⟩

/-- Orientation reversal is an isometry of the extended Gordian distance on grid links. -/
@[simp]
theorem gordianEdist_reverse (L L' : GridLink) :
    gordianEdist L.reverse L'.reverse = gordianEdist L L' := by
  let e : crossingChangeGraph ≃g crossingChangeGraph :=
    { toEquiv := reverseEquiv
      map_rel_iff' := by intro A B; simp [crossingChangeGraph_adj, reverseEquiv_apply] }
  rw [gordianEdist_def, gordianEdist_def, ← reverseEquiv_apply L, ← reverseEquiv_apply L']
  exact e.edist_eq L L'

/-- Orientation reversal preserves the unknotting number of any grid link. -/
@[simp]
theorem unknottingNumber_reverse (L : GridLink) :
    L.reverse.unknottingNumber = L.unknottingNumber := by
  simpa only [gordianEdist_unknot_right, reverse_unknot] using gordianEdist_reverse L unknot

end GridLink

end ReversalIsometry

section UnknottingFiniteness

namespace GridDiagram

private theorem movesTo_relabelColumns_finRotate_pow' {n : ℕ} (G : GridDiagram n) :
    ∀ k : ℕ, G.MovesTo (G.relabelColumns (finRotate n ^ k))
  | 0 => by rw [pow_zero, Equiv.Perm.one_def, relabelColumns_refl]
  | k + 1 => by
    rw [show finRotate n ^ (k + 1) = (finRotate n ^ k).trans (finRotate n) by rw [pow_succ']; rfl,
      ← relabelColumns_relabelColumns]
    exact (movesTo_relabelColumns_finRotate_pow' G k).trans (cyclicColumns_movesTo _)

private theorem exists_movesTo_adjacent_O_eq_X {m : ℕ} :
    ∀ d : ℕ, ∀ (D : GridDiagram (m + 1)) (a b : Fin (m + 1)),
      (a : ℕ) < (b : ℕ) → (b : ℕ) - (a : ℕ) - 1 = d →
      D.X a = finRotate (m + 1) (D.O a) → D.O b = D.X a →
      ∃ (D' : GridDiagram (m + 1)) (s : Fin m), D.MovesTo D' ∧
        D'.X s.castSucc = finRotate (m + 1) (D'.O s.castSucc) ∧ D'.O s.succ = D'.X s.castSucc
  | 0, D, a, b, hab, hd, hXa, hOb => by
    let s : Fin m := ⟨a, by have := b.isLt; omega⟩
    exact ⟨D, s, .refl D, (Fin.ext rfl : s.castSucc = a).symm ▸ hXa, by
      rw [show s.castSucc = a from Fin.ext rfl, show s.succ = b from Fin.ext (by simp [s]; omega),
        hOb]⟩
  | d + 1, D, a, b, hab, hd, hXa, hOb => by
    let a' : Fin (m + 1) := finRotate (m + 1) a
    have ha'_val : (a' : ℕ) = (a : ℕ) + 1 := by
      have := b.isLt; change ((finRotate (m + 1) a : Fin (m + 1)) : ℕ) = _
      rw [← pow_one (finRotate (m + 1)), Fin.coe_finRotate_pow, Nat.mod_eq_of_lt (by omega)]
    have hXa' : (D.swapColumns a a').X a' = finRotate (m + 1) ((D.swapColumns a a').O a') := by
      simpa [swapColumns_O, swapColumns_X, GridState.swapColumns_apply] using hXa
    have hOb' : (D.swapColumns a a').O b = (D.swapColumns a a').X a' := by
      rw [swapColumns_O, swapColumns_X, GridState.swapColumns_apply, GridState.swapColumns_apply,
        Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_gt hab)
          (fun h ↦ by have := congrArg Fin.val h; omega), Equiv.swap_apply_right, hOb]
    obtain ⟨D', s, hm', h1, h2⟩ :=
      exists_movesTo_adjacent_O_eq_X d (D.swapColumns a a') a' b (by omega) (by omega) hXa' hOb'
    exact ⟨D', s,
      (D.movesTo_swapColumns a (D.columnsNoninterleaving_of_X_eq_finRotate_O hXa a')).trans hm',
      h1, h2⟩

private theorem exists_movesTo_pred_of_X_eq_finRotate_O {m : ℕ} (hm : 2 ≤ m)
    {G : GridDiagram (m + 1)} (hG : G.IsKnot) {c : Fin (m + 1)}
    (hX : G.X c = finRotate (m + 1) (G.O c)) : ∃ H : GridDiagram m, G.MovesTo H := by
  let k : ℕ := m + 1 - (c : ℕ)
  let G₁ := G.relabelColumns (finRotate (m + 1) ^ k)
  have hm₁ : G.MovesTo G₁ := movesTo_relabelColumns_finRotate_pow' G k
  have hsymm : (finRotate (m + 1) ^ k).symm 0 = c := by
    apply (finRotate (m + 1) ^ k).injective
    rw [Equiv.apply_symm_apply, Fin.ext_iff, Fin.coe_finRotate_pow]
    have := c.isLt; rw [show (c : ℕ) + k = m + 1 by omega, Nat.mod_self, Fin.val_zero]
  have hX0 : G₁.X 0 = finRotate (m + 1) (G₁.O 0) := by
    simp only [G₁, relabelColumns_O_apply, relabelColumns_X_apply, hsymm, hX]
  let b : Fin (m + 1) := G₁.O.transpose (G₁.X 0)
  have hOb : G₁.O b = G₁.X 0 := G₁.O.apply_transpose_apply (G₁.X 0)
  obtain ⟨G₂, s, hm₂, h2X, h2O⟩ := exists_movesTo_adjacent_O_eq_X ((b : ℕ) - 1) G₁ 0 b
    (Fin.pos_of_ne_zero fun h ↦ G₁.disjoint 0 (by rw [← hOb, h])) (by simp) hX0 hOb
  have hG₂ : G₂.IsKnot := by
    rw [isKnot_def, (hm₁.trans hm₂).componentCount_eq, ← isKnot_def]; exact hG
  have hOX : G₂.O s.castSucc ≠ G₂.X s.succ := fun heq ↦ by
    have hpow2 : (G₂.componentPerm ^ 2) s.castSucc = s.castSucc := by
      rw [sq, Equiv.Perm.mul_apply, G₂.componentPerm_apply_eq_iff.mpr heq.symm,
        G₂.componentPerm_apply_eq_iff.mpr h2O.symm]
    have hv := congrArg Fin.val ((hG₂.traversal s.castSucc).injective
      (a₁ := ⟨2, by omega⟩) (a₂ := ⟨0, by omega⟩)
      (by simp only [IsKnot.traversal_apply, pow_zero, Equiv.Perm.coe_one, id_eq, hpow2]))
    dsimp only at hv; omega
  set t := G₂.O s.succ
  obtain ⟨hO, hhO⟩ := GridState.exists_insertPoint_eq (y := G₂.O) (rfl : G₂.O s.succ = t)
  obtain ⟨hX', hhX⟩ := GridState.exists_insertPoint_eq (y := G₂.X) (h2O.symm : G₂.X s.castSucc = t)
  have hdisj : ∀ i : Fin m, hO i ≠ hX' i := fun i hi ↦ by
    rcases eq_or_ne i s with rfl | his
    · exact hOX (by
        rw [show G₂.O i.castSucc = t.succAbove (hO i) by
          rw [← hhO, ← Fin.succAbove_succ_self i, GridState.insertPoint_apply_succAbove],
          show G₂.X i.succ = t.succAbove (hX' i) by
          rw [← hhX, ← Fin.succAbove_castSucc_self i, GridState.insertPoint_apply_succAbove], hi])
    · have hs_eq : s.succ.succAbove i = s.castSucc.succAbove i := by
        rcases lt_or_gt_of_ne his with hlt | hgt
        · rw [Fin.succAbove_succ_of_le _ _ hlt.le, Fin.succAbove_castSucc_of_lt _ _ hlt]
        · rw [Fin.succAbove_succ_of_lt _ _ hgt, Fin.succAbove_castSucc_of_le _ _ hgt.le]
      apply G₂.disjoint (s.succ.succAbove i)
      rw [← hhO, GridState.insertPoint_apply_succAbove, hs_eq, ← hhX,
        GridState.insertPoint_apply_succAbove, hi]
  let H : GridDiagram m := ⟨hO, hX', hdisj⟩
  have hG₂_eq : G₂ = H.stabilizeO s.castSucc t s := by
    rw [H.stabilizeO_castSucc_eq_stabilizeX_succ s t]
    exact GridDiagram.ext (by rw [stabilizeX_O]; exact hhO.symm)
      (by rw [stabilizeX_succ_X]; exact hhX.symm)
  have hrow : finRotate (m + 1) (t.succAbove (H.O s)) = t := by
    rw [show t.succAbove (H.O s) = G₂.O s.castSucc by
      rw [← hhO, ← Fin.succAbove_succ_self s, GridState.insertPoint_apply_succAbove], ← h2X, h2O]
  exact ⟨H, (hm₁.trans hm₂).trans (IsStabilization.movesTo ((isStabilization_iff H G₂).mpr (.inl
    (hG₂_eq ▸ H.isOStabilization_stabilizeO s.castSucc t s
      (.inl (by rw [Fin.succAbove_castSucc_self, Fin.finRotate_castSucc])) (.inr hrow))))).symm⟩

private lemma cyclicDist_step_lt {N o x : ℕ} (ho : o < N) (hx : x < N) (hne : x ≠ o)
    (hne' : x ≠ (o + 1) % N) : (x + N - (o + 1) % N) % N < (x + N - o) % N := by
  by_cases hlt : o + 1 < N
  · rw [Nat.mod_eq_of_lt hlt] at hne' ⊢
    by_cases hox : o < x
    · rw [show x + N - o = (x - o) + N by omega,
        show x + N - (o + 1) = (x - (o + 1)) + N by omega, Nat.add_mod_right, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show o + 1 = N by omega, Nat.mod_self] at hne' ⊢
    rw [show x + N - o = x + 1 by omega, show x + N - 0 = x + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem unknottingNumber_toGridLink_ne_top_aux :
    ∀ n : ℕ, ∀ G : GridDiagram n, G.IsKnot → G.toGridLink.unknottingNumber ≠ ⊤ := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih_n =>
    match n with
    | 0 | 1 =>
      intro G hG; have h2 := G.two_mul_componentCount_le; rw [G.isKnot_def.mp hG] at h2; omega
    | 2 =>
      intro G _; rw [G.toGridLink_of_two, GridLink.unknottingNumber_unknot]
      exact WithTop.coe_ne_top
    | m + 3 =>
      have inner : ∀ d : ℕ, ∀ G : GridDiagram (m + 3), G.IsKnot →
          ((G.X 0 : ℕ) + (m + 3) - (G.O 0 : ℕ)) % (m + 3) = d →
          G.toGridLink.unknottingNumber ≠ ⊤ := by
        intro d; induction d using Nat.strong_induction_on with
        | ind d ih_d =>
          intro G hG hd
          by_cases hA : ∃ c : Fin (m + 3), G.X c = finRotate (m + 3) (G.O c)
          · obtain ⟨c, hc⟩ := hA
            obtain ⟨H, hmove⟩ := exists_movesTo_pred_of_X_eq_finRotate_O (by omega) hG hc
            rw [(G.toGridLink_eq_iff_movesTo).mpr hmove]
            exact ih_n (m + 2) (by omega) H
              (by rw [isKnot_def, hmove.componentCount_eq, ← isKnot_def]; exact hG)
          · by_cases hB : ∃ c : Fin (m + 3), G.O c = finRotate (m + 3) (G.X c)
            · obtain ⟨c, hc⟩ := hB
              have hGrev := G.isKnot_swapMarkings.mpr hG
              obtain ⟨H, hmove⟩ := exists_movesTo_pred_of_X_eq_finRotate_O (by omega) hGrev hc
              have hfin : G.swapMarkings.toGridLink.unknottingNumber ≠ ⊤ := by
                rw [(G.swapMarkings.toGridLink_eq_iff_movesTo).mpr hmove]
                exact ih_n (m + 2) (by omega) H
                  (by rw [isKnot_def, hmove.componentCount_eq, ← isKnot_def]; exact hGrev)
              rwa [← GridLink.reverse_toGridLink, GridLink.unknottingNumber_reverse] at hfin
            · push Not at hA hB
              let r := G.O 0; let r' := finRotate (m + 3) r; let G' := G.swapRows r r'
              have hOX : G.O.transpose r ≠ G.X.transpose r' := fun heq ↦ by
                rw [G.O.transpose_apply_apply 0] at heq
                have hX0 := congrArg G.X heq; rw [G.X.apply_transpose_apply] at hX0; exact hA 0 hX0
              have hXO : G.X.transpose r ≠ G.O.transpose r' := fun heq ↦
                hB (G.O.transpose r') (by
                  rw [G.O.apply_transpose_apply, ← heq, G.X.apply_transpose_apply])
              have hdist : GridLink.gordianEdist G.toGridLink G'.toGridLink ≤ 1 := by
                by_cases hNI : G.RowsNoninterleaving r r'
                · rw [(G.toGridLink_eq_iff_movesTo).mpr (G.movesTo_swapRows r hNI),
                    GridLink.gordianEdist_self]; exact bot_le
                · exact ((isCrossCommutation_iff G G').mpr (Or.inl
                    ((isRowCrossCommutation_iff G G').mpr
                      ⟨r, (G.rowsInterleaving_iff_not_rowsNoninterleaving r r').mpr
                        ⟨hNI, hOX, hXO⟩, rfl⟩))).gordianEdist_toGridLink_le_one
              have hr'_val : (r' : ℕ) = ((G.O 0 : ℕ) + 1) % (m + 3) := by
                change ((finRotate (m + 3) (G.O 0) : Fin (m + 3)) : ℕ) = _
                rw [← pow_one (finRotate (m + 3)), Fin.coe_finRotate_pow]
              have hlt : ((G'.X 0 : ℕ) + (m + 3) - (G'.O 0 : ℕ)) % (m + 3) < d := by
                rw [← hd, show G'.O 0 = r' by simp [G', swapRows_O, GridState.swapRows_apply, r],
                  show G'.X 0 = G.X 0 by
                    rw [swapRows_X, GridState.swapRows_apply,
                      Equiv.swap_apply_of_ne_of_ne (G.disjoint 0).symm (hA 0)], hr'_val]
                exact cyclicDist_step_lt (G.O 0).isLt (G.X 0).isLt
                  (fun h ↦ G.disjoint 0 (Fin.ext h.symm))
                  (fun h ↦ hA 0 (Fin.ext (h.trans hr'_val.symm)))
              have hle : G.toGridLink.unknottingNumber ≤ 1 + G'.toGridLink.unknottingNumber :=
                (GridLink.unknottingNumber_le_gordianEdist_add _ _).trans (add_le_add_left hdist _)
              intro htop; rw [htop, top_le_iff] at hle
              exact (WithTop.add_eq_top.mp hle).elim WithTop.one_ne_top
                (ih_d _ hlt G' ((G.isKnot_relabelRows (Equiv.swap r r')).mpr hG) rfl)
      exact fun G hG ↦ inner _ G hG rfl

end GridDiagram

namespace GridLink.IsKnot

/-- **Universal finiteness of unknotting number on grid knots**: every single-component grid knot
admits a finite sequence of crossing changes to `GridLink.unknot`. -/
theorem unknottingNumber_ne_top {L : GridLink} (hL : L.IsKnot) : L.unknottingNumber ≠ ⊤ := by
  obtain ⟨⟨n, G⟩, rfl⟩ := L.exists_gridDiagram
  exact GridDiagram.unknottingNumber_toGridLink_ne_top_aux n G ((isKnot_toGridLink G).mp hL)

/-- **Universal finiteness of Gordian distance on grid knots**: any two single-component grid knots
have finite extended Gordian distance. -/
theorem gordianEdist_ne_top {L L' : GridLink} (hL : L.IsKnot) (hL' : L'.IsKnot) :
    gordianEdist L L' ≠ ⊤ := by
  have hle : gordianEdist L L' ≤ L.unknottingNumber + L'.unknottingNumber := by
    rw [← gordianEdist_unknot_right L, ← gordianEdist_unknot_left L']
    exact gordianEdist_triangle L unknot L'
  intro htop; rw [htop, top_le_iff] at hle
  exact (WithTop.add_eq_top.mp hle).elim hL.unknottingNumber_ne_top hL'.unknottingNumber_ne_top

/-- Every pair of grid knots is joined by a crossing-change walk of exact length
`(gordianEdist L L').toNat`. -/
theorem exists_walk_length_eq_gordianEdist {L L' : GridLink} (hL : L.IsKnot) (hL' : L'.IsKnot) :
    ∃ p : crossingChangeGraph.Walk L L', p.length = (gordianEdist L L').toNat := by
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (gordianEdist_def L L' ▸ hL.gordianEdist_ne_top hL')
  exact ⟨p, by rw [gordianEdist_def, ← hp, ENat.toNat_natCast]⟩

/-- Every grid knot admits a crossing-change walk to `GridLink.unknot` of exact length
`L.unknottingNumber.toNat`. -/
theorem exists_walk_length_eq_unknottingNumber {L : GridLink} (hL : L.IsKnot) :
    ∃ p : crossingChangeGraph.Walk L unknot, p.length = L.unknottingNumber.toNat := by
  simpa only [gordianEdist_unknot_right] using hL.exists_walk_length_eq_gordianEdist isKnot_unknot

/-- Finite-valued Alishahi--Eftekhary Gordian distance lower bound on grid knots over any field
`K` of characteristic two. -/
theorem abs_torsionOrder_sub_le_gordianEdist_toNat {L L' : GridLink} (hL : L.IsKnot)
    (hL' : L'.IsKnot) (K : Type*) [Field K] [CharP K 2] :
    |(hL.torsionOrder K : ℤ) - (hL'.torsionOrder K : ℤ)| ≤ ((gordianEdist L L').toNat : ℤ) := by
  have h := hL.abs_torsionOrder_sub_le_gordianEdist hL' K
  rw [← ENat.natCast_toNat (hL.gordianEdist_ne_top hL'), Nat.cast_le] at h
  have h' : (((hL.torsionOrder K : ℤ) - (hL'.torsionOrder K : ℤ)).natAbs : ℤ) ≤
      ((gordianEdist L L').toNat : ℤ) := by exact_mod_cast h
  rwa [Int.natCast_natAbs] at h'

/-- Finite-valued Alishahi--Eftekhary unknotting-number lower bound on grid knots over any field
`K` of characteristic two. -/
theorem torsionOrder_le_unknottingNumber_toNat {L : GridLink} (hL : L.IsKnot)
    (K : Type*) [Field K] [CharP K 2] : hL.torsionOrder K ≤ L.unknottingNumber.toNat := by
  have h := hL.torsionOrder_le_unknottingNumber K
  rwa [← ENat.natCast_toNat hL.unknottingNumber_ne_top, Nat.cast_le] at h

end GridLink.IsKnot

end UnknottingFiniteness

/-! ### Part 2: Rank-one PID structure theorem for knot grid homology `GH⁻(G; K)` -/

section RankOneStructure

namespace GridDiagram

section UnknotZeroEquiv

private theorem eq_unknot_zero_O_or_X' (x : GridState 2) :
    x = (unknot 0).O ∨ x = (unknot 0).X := by
  rcases GridState.eq_twoByTwoId_or_eq_twoByTwoSwap x with rfl | rfl
  · exact Or.inl (by rw [unknot_zero, twoByTwo_O])
  · exact Or.inr (by rw [unknot_zero, twoByTwo_X])

private theorem unblockedDifferential_unknot_zero' (K : Type*) [CommRing K]
    (c : GridChainMinus K 2) :
    (unknot 0).unblockedDifferential K c =
      Finsupp.single (unknot 0).X
        (c (unknot 0).O * (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) := by
  have hneOX : (unknot 0).O ≠ (unknot 0).X :=
    fun h ↦ (unknot 0).disjoint 0 (congrArg (fun s : GridState 2 ↦ s 0) h)
  have hcoeff : (unknot 0).unblockedCoefficient K (unknot 0).O (unknot 0).X =
      (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) K) := by
    rw [unblockedCoefficient_def,
      (unknot 0).unblockedRectangles_X_of_X_toPerm_eq_finRotate_pow (k := 1) _ (by simp)]
    let r0 : GridRectangleBetween (unknot 0).O (unknot 0).X :=
      GridRectangleBetween.ofSwapColumns (unknot 0).O (unknot 0).X 0 1 (by decide)
        (GridState.ext fun c ↦ by
          simp only [unknot_X_apply, GridState.swapColumns_apply, unknot_O_apply]
          fin_cases c <;> decide)
    have hO : (unknot 0).OColumns r0.toGridRectangle = {0} ∧
        (unknot 0).OColumns r0.swapSides.toGridRectangle = {1} := by
      constructor <;> (ext c; simp only [mem_OColumns, GridRectangle.mem_coveredSquares,
        GridRectangle.mem_coveredColumns, GridRectangle.mem_coveredRows,
        GridRectangleBetween.toGridRectangle_left, GridRectangleBetween.toGridRectangle_right,
        GridRectangleBetween.toGridRectangle_bottom, GridRectangleBetween.toGridRectangle_top,
        GridRectangleBetween.bottom_def, GridRectangleBetween.top_def,
        GridRectangleBetween.swapSides_left, GridRectangleBetween.swapSides_right,
        GridRectangleBetween.ofSwapColumns_left, GridRectangleBetween.ofSwapColumns_right,
        unknot_O_apply, Finset.mem_singleton, Grid.mem_cIco, r0]; fin_cases c <;> decide)
    rw [r0.univ_eq_pair, Finset.sum_pair (GridRectangleBetween.swapSides_ne_self r0).symm,
      OMonomial_eq_prod_OColumns, OMonomial_eq_prod_OColumns, hO.1, hO.2, Finset.prod_singleton,
      Finset.prod_singleton]
  refine Finsupp.ext fun y ↦ ?_
  rw [unblockedDifferential_apply_apply]
  have hsum : (c.sum fun x a ↦ a * (unknot 0).unblockedCoefficient K x y) =
      ∑ x ∈ (Finset.univ : Finset (GridState 2)), c x * (unknot 0).unblockedCoefficient K x y :=
    Finsupp.sum_fintype c _ (fun _ ↦ zero_mul _)
  have hsupp : (Finset.univ : Finset (GridState 2)) = {(unknot 0).O, (unknot 0).X} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact eq_unknot_zero_O_or_X' x
  rw [hsum, hsupp, Finset.sum_pair hneOX,
    show (unknot 0).unblockedCoefficient K (unknot 0).X y = 0 by
      rw [unblockedCoefficient_def, unblockedRectangles_X_eq_empty, Finset.sum_empty],
    mul_zero, add_zero]
  rcases eq_unknot_zero_O_or_X' y with rfl | rfl
  · simp [hneOX]
  · simp [hcoeff]

/-- Over any field `K` of characteristic two, `GH⁻(unknot 0; K) ≃ₗ[K[X]] K[X]`, with inverse
sending `f ↦ f • (unknot 0).XMarkingClass K`. -/
noncomputable def unblockedHomologyEquivUnknotZero (K : Type*) [Field K] [CharP K 2] :
    let _ := (isKnot_unknot 0).unblockedHomologyModule K
    (unknot 0).unblockedHomology K ≃ₗ[Polynomial K] Polynomial K := by
  let _ := (isKnot_unknot 0).unblockedHomologyModule K
  let φ : Polynomial K →ₗ[Polynomial K] (unknot 0).unblockedHomology K :=
    LinearMap.toSpanSingleton (Polynomial K) ((unknot 0).unblockedHomology K)
      ((unknot 0).XMarkingClass K)
  refine (LinearEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).mpr fun f hf ↦ ?_,
    fun y ↦ ?_⟩).symm
  · change f • (unknot 0).XMarkingClass K = 0 at hf
    let p : MvPolynomial (Fin 2) K := Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) f
    have hp : MvPolynomial.aeval (fun _ : Fin 2 ↦ (Polynomial.X : Polynomial K)) p = f :=
      AlgHom.congr_fun (by ext; simp :
        (MvPolynomial.aeval (fun _ : Fin 2 ↦ (Polynomial.X : Polynomial K))).comp
          (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K)) =
          AlgHom.id K (Polynomial K)) f
    have hpm : p • (unknot 0).XMarkingClass K = 0 := by
      rw [← (isKnot_unknot 0).aeval_smul_unblockedHomology, hp]; exact hf
    rw [XMarkingClass_def, ← map_smul, unblockedHomologyClass_eq_zero_iff] at hpm
    obtain ⟨c, hc⟩ := hpm
    have hcoeff := congrArg (fun d : GridChainMinus K 2 ↦ d (unknot 0).X) hc
    rw [unblockedDifferential_unknot_zero', Finsupp.single_eq_same, Submodule.coe_smul,
      coe_XMarkingCycle, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hcoeff
    have hev := congrArg (MvPolynomial.aeval (fun _ : Fin 2 ↦ (Polynomial.X : Polynomial K))) hcoeff
    rw [map_mul, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X, CharTwo.add_self_eq_zero,
      mul_zero, hp] at hev; exact hev.symm
  · obtain ⟨z, rfl⟩ := (unknot 0).unblockedHomologyClass_surjective K y
    have hker : (unknot 0).unblockedDifferential K z.1 = 0 := LinearMap.mem_ker.mp z.2
    rw [unblockedDifferential_unknot_zero', Finsupp.single_eq_zero] at hker
    have hzO : z.1 (unknot 0).O = 0 := (mul_eq_zero.mp hker).resolve_right fun h ↦ by
      have := congrArg (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (1 : K) else 0)) h
      simp at this
    have hneOX : (unknot 0).O ≠ (unknot 0).X :=
      fun h ↦ (unknot 0).disjoint 0 (congrArg (fun s : GridState 2 ↦ s 0) h)
    have hz_eq : z = z.1 (unknot 0).X • (unknot 0).XMarkingCycle K := by
      apply Subtype.ext; refine Finsupp.ext fun x ↦ ?_
      rcases eq_unknot_zero_O_or_X' x with rfl | rfl
      · simp [hzO, coe_XMarkingCycle, hneOX]
      · simp [coe_XMarkingCycle]
    refine ⟨MvPolynomial.aeval (fun _ : Fin 2 ↦ (Polynomial.X : Polynomial K))
      (z.1 (unknot 0).X), ?_⟩
    change (MvPolynomial.aeval (fun _ : Fin 2 ↦ (Polynomial.X : Polynomial K))
        (z.1 (unknot 0).X)) • (unknot 0).XMarkingClass K = (unknot 0).unblockedHomologyClass K z
    rw [(isKnot_unknot 0).aeval_smul_unblockedHomology, XMarkingClass_def, ← map_smul, ← hz_eq]

/-- The inverse of `unblockedHomologyEquivUnknotZero K` sends `f` to `f • XMarkingClass`. -/
@[simp]
theorem unblockedHomologyEquivUnknotZero_symm_apply (K : Type*) [Field K] [CharP K 2]
    (f : Polynomial K) :
    let _ := (isKnot_unknot 0).unblockedHomologyModule K
    (unblockedHomologyEquivUnknotZero K).symm f = f • (unknot 0).XMarkingClass K := by rfl

/-- `unblockedHomologyEquivUnknotZero K` sends `(unknot 0).XMarkingClass K` to `1`. -/
@[simp]
theorem unblockedHomologyEquivUnknotZero_XMarkingClass (K : Type*) [Field K] [CharP K 2] :
    let _ := (isKnot_unknot 0).unblockedHomologyModule K
    unblockedHomologyEquivUnknotZero K ((unknot 0).XMarkingClass K) = 1 := by
  let _ := (isKnot_unknot 0).unblockedHomologyModule K
  apply (unblockedHomologyEquivUnknotZero K).symm.injective
  rw [LinearEquiv.symm_apply_apply, unblockedHomologyEquivUnknotZero_symm_apply, one_smul]

end UnknotZeroEquiv

namespace IsKnot

private noncomputable def unblockedFracRank {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)
    (K : Type*) [Field K] [CharP K 2] : ℕ :=
  let _ := hG.unblockedHomologyModule K
  Module.finrank (FractionRing (Polynomial K))
    (FractionRing (Polynomial K) ⊗[Polynomial K] G.unblockedHomology K)

private theorem unblockedFracRank_eq_of_iso {n m : ℕ} {G : GridDiagram n} {G' : GridDiagram m}
    {hG : G.IsKnot} {hG' : G'.IsKnot} {K : Type*} [Field K] [CharP K 2]
    (h : hG.UnblockedHomologyIsomorphic hG' K) :
    unblockedFracRank hG K = unblockedFracRank hG' K := by
  let _ := hG.unblockedHomologyModule K; let _ := hG'.unblockedHomologyModule K
  obtain ⟨e, -⟩ := unblockedHomologyIsomorphic_def.mp h
  exact (Module.HasMutualXPowMaps.of_linearEquiv e).finrank_baseChange_fractionRing_eq

private theorem unblockedFracRank_eq_of_isCrossingChange {n m : ℕ} {G : GridDiagram n}
    {G' : GridDiagram m} (hG : G.IsKnot) (hG' : G'.IsKnot) (K : Type*) [Field K] [CharP K 2]
    (h : GridLink.IsCrossingChange G.toGridLink G'.toGridLink) :
    unblockedFracRank hG K = unblockedFracRank hG' K := by
  obtain ⟨k, H, H', hcross, hHL, hH'L⟩ := (GridLink.isCrossingChange_iff _ _).mp h
  have hH : H.IsKnot := (GridLink.isKnot_toGridLink H).mp
    (hHL.symm ▸ (GridLink.isKnot_toGridLink G).mpr hG)
  have hH' : H'.IsKnot := (GridLink.isKnot_toGridLink H').mp
    (hH'L.symm ▸ (GridLink.isKnot_toGridLink G').mpr hG')
  refine (unblockedFracRank_eq_of_iso (hG.unblockedHomologyIsomorphic_of_movesTo K hH
    ((G.toGridLink_eq_iff_movesTo).mp hHL.symm))).trans (.trans ?_ (unblockedFracRank_eq_of_iso
      (hH'.unblockedHomologyIsomorphic_of_movesTo K hG'
        ((H'.toGridLink_eq_iff_movesTo).mp hH'L))))
  rcases (GridDiagram.isCrossCommutation_iff H H').mp hcross with hrow | hcol
  · obtain ⟨a, hinter, hswap⟩ := (GridDiagram.isColumnCrossCommutation_iff _ _).mp
      ((GridDiagram.isColumnCrossCommutation_transpose H H').mpr hrow)
    have hHt := H.isKnot_transpose.mpr hH; have hHt' := H'.isKnot_transpose.mpr hH'
    let _ := hHt.unblockedHomologyModule K
    let _ := (hHt.swapColumns a (finRotate k a)).unblockedHomologyModule K
    have hsub : ∀ {D₁ D₂ : GridDiagram k} (h₁ : D₁.IsKnot) (h₂ : D₂.IsKnot), D₁ = D₂ →
        unblockedFracRank h₁ K = unblockedFracRank h₂ K := by rintro _ _ _ _ rfl; rfl
    exact (unblockedFracRank_eq_of_iso (hH.unblockedHomologyIsomorphic_transpose K)).trans
      (((hHt.hasMutualXPowMaps_swapColumns_one K hinter).finrank_baseChange_fractionRing_eq.trans
        (hsub _ hHt' hswap.symm)).trans
        (unblockedFracRank_eq_of_iso (hH'.unblockedHomologyIsomorphic_transpose K)).symm)
  · obtain ⟨a, hinter, rfl⟩ := (GridDiagram.isColumnCrossCommutation_iff H H').mp hcol
    let _ := hH.unblockedHomologyModule K
    let _ := (hH.swapColumns a (finRotate k a)).unblockedHomologyModule K
    exact (hH.hasMutualXPowMaps_swapColumns_one K hinter).finrank_baseChange_fractionRing_eq

/-- **Rank-one theorem for knot grid homology**: over any field `K` of characteristic two, for
every knot grid diagram `G`, the base change of `GH⁻(G; K)` to `FractionRing K[X]` has
dimension `1`. -/
theorem finrank_baseChange_unblockedHomology_eq_one {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)
    (K : Type*) [Field K] [CharP K 2] :
    let _ := hG.unblockedHomologyModule K
    Module.finrank (FractionRing (Polynomial K))
      (FractionRing (Polynomial K) ⊗[Polynomial K] G.unblockedHomology K) = 1 := by
  change unblockedFracRank hG K = 1
  obtain ⟨p, -⟩ := ((GridLink.isKnot_toGridLink G).mpr hG).exists_walk_length_eq_unknottingNumber
  suffices hwalk : ∀ {A B : GridLink} (q : GridLink.crossingChangeGraph.Walk A B)
      {nA nB : ℕ} {GA : GridDiagram nA} {GB : GridDiagram nB} (hGA : GA.IsKnot) (hGB : GB.IsKnot),
      GA.toGridLink = A → GB.toGridLink = B → unblockedFracRank hGA K = unblockedFracRank hGB K by
    let _ := (GridDiagram.isKnot_unknot 0).unblockedHomologyModule K
    exact (hwalk p hG (GridDiagram.isKnot_unknot 0) rfl (GridDiagram.toGridLink_unknot 0)).trans
      ((Module.HasMutualXPowMaps.of_linearEquiv
        (unblockedHomologyEquivUnknotZero K)).finrank_baseChange_fractionRing_eq.trans
        (Module.finrank_baseChange_fractionRing_self K))
  intro A B q; induction q with
  | nil =>
    intro _ _ GA GB hGA hGB hA hB
    exact unblockedFracRank_eq_of_iso (hGA.unblockedHomologyIsomorphic_of_movesTo
      K hGB ((GA.toGridLink_eq_iff_movesTo).mp (hA.trans hB.symm)))
  | @cons u v w hadj q ih =>
    intro _ _ GA GB hGA hGB hA hB
    obtain ⟨⟨nv, Gv⟩, hGv_eq⟩ := v.exists_gridDiagram
    have hcc := (GridLink.crossingChangeGraph_adj.mp hadj).2
    have hGv : Gv.IsKnot := by
      rw [← GridLink.isKnot_toGridLink, hGv_eq, GridLink.isKnot_def, hcc.componentCount_eq,
        ← GridLink.isKnot_def, ← hA, GridLink.isKnot_toGridLink]; exact hGA
    exact (unblockedFracRank_eq_of_isCrossingChange hGA hGv K (by rwa [hA, hGv_eq])).trans
      (ih hGv hGB hGv_eq hB)

/-- **Unconditional non-torsion of knot grid homology**: over any field `K` of characteristic two,
`GH⁻(G; K)` is not a torsion `K[X]`-module for any knot grid `G`. -/
theorem unblockedHomology_not_isTorsion {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)
    (K : Type*) [Field K] [CharP K 2] :
    let _ := hG.unblockedHomologyModule K
    ¬ Module.IsTorsion (Polynomial K) (G.unblockedHomology K) :=
  hG.not_isTorsion_unblockedHomology_of_unknottingNumber_ne_top K
    ((GridLink.isKnot_toGridLink G).mpr hG).unknottingNumber_ne_top

/-- **Free-plus-torsion splitting of knot grid homology**: `GH⁻(G; K)` splits as
`K[X] × Submodule.torsion K[X] (GH⁻(G; K))`. -/
theorem exists_unblockedHomology_equiv_free_prod_torsion {n : ℕ} {G : GridDiagram n}
    (hG : G.IsKnot) (K : Type*) [Field K] [CharP K 2] :
    let _ := hG.unblockedHomologyModule K
    Nonempty (G.unblockedHomology K ≃ₗ[Polynomial K]
      Polynomial K × Submodule.torsion (Polynomial K) (G.unblockedHomology K)) := by
  let _ := hG.unblockedHomologyModule K; have _ := finite_unblockedHomology G K hG
  exact Module.exists_equiv_self_prod_torsion_of_finrank_eq_one
    (hG.finrank_baseChange_unblockedHomology_eq_one K)

/-- **PID structure theorem for knot grid homology**: `GH⁻(G; K)` decomposes over `K[X]` as
`K[X] × ∏_{i : Fin k} K[X] / (X^{m_i})` with `1 ≤ m_i` and `hG.torsionOrder K = sup m`. -/
theorem exists_unblockedHomology_pid_decomposition {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)
    (K : Type*) [Field K] [CharP K 2] :
    let _ := hG.unblockedHomologyModule K
    ∃ (k : ℕ) (m : Fin k → ℕ), (∀ i, 1 ≤ m i) ∧ hG.torsionOrder K = Finset.univ.sup m ∧
      Nonempty (G.unblockedHomology K ≃ₗ[Polynomial K]
        Polynomial K ×
          (∀ i : Fin k, Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ m i})) := by
  let _ := hG.unblockedHomologyModule K; have _ := finite_unblockedHomology G K hG
  simpa only [torsionOrder_def] using
    Module.exists_pid_decomposition_of_finrank_eq_one (hG.hasBoundedXPowTorsion_unblockedHomology K)
      (hG.finrank_baseChange_unblockedHomology_eq_one K)

/-- **Torsion-order-at-most-one classification**: `hG.torsionOrder K ≤ 1` if and only if
`GH⁻(G; K) ≃ₗ[K[X]] K[X] × (K[X] / (X))^k` for some `k : ℕ`. -/
theorem torsionOrder_le_one_iff_exists_unblockedHomology_equiv_quotient_X {n : ℕ}
    {G : GridDiagram n} (hG : G.IsKnot) (K : Type*) [Field K] [CharP K 2] :
    let _ := hG.unblockedHomologyModule K
    hG.torsionOrder K ≤ 1 ↔
      ∃ k : ℕ, Nonempty (G.unblockedHomology K ≃ₗ[Polynomial K]
        Polynomial K × (Fin k → Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K)})) := by
  let _ := hG.unblockedHomologyModule K; have _ := finite_unblockedHomology G K hG
  simpa only [torsionOrder_def] using
    Module.polyTorsionOrder_le_one_iff_exists_equiv_self_prod_quotient_X
      (hG.hasBoundedXPowTorsion_unblockedHomology K)
      (hG.finrank_baseChange_unblockedHomology_eq_one K)

end IsKnot

end GridDiagram

end RankOneStructure

/-! ### Part 3: Simply blocked rank formula `1 + 2k` and exact trefoil torsion order -/

section SimplyBlockedAndTrefoil

section AlgebraicMulX

variable (K : Type*) [Field K]

private abbrev PolyQuot (m : ℕ) := Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ m}

private noncomputable def mulXLinearMap (M : Type*) [AddCommGroup M] [Module K M]
    [Module (Polynomial K) M] [IsScalarTower K (Polynomial K) M] : M →ₗ[K] M where
  toFun x := (Polynomial.X : Polynomial K) • x
  map_add' x y := smul_add _ x y
  map_smul' a x := by
    simp only [RingHom.id_apply]
    rw [← algebraMap_smul (Polynomial K) a, ← mul_smul, mul_comm, mul_smul, algebraMap_smul]

private lemma ker_mulX_self_eq_bot : LinearMap.ker (mulXLinearMap K (Polynomial K)) = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun _ hp ↦ (mul_eq_zero.mp hp).resolve_left Polynomial.X_ne_zero

private lemma finrank_quot_range_mulX_self :
    Module.finrank K (Polynomial K ⧸ LinearMap.range (mulXLinearMap K (Polynomial K))) = 1 := by
  let ev : Polynomial K →ₗ[K] K := Polynomial.lcoeff K 0
  have hker : LinearMap.ker ev = LinearMap.range (mulXLinearMap K (Polynomial K)) := by
    ext p; simp only [LinearMap.mem_ker, LinearMap.mem_range, ev, Polynomial.lcoeff_apply]
    exact ⟨fun h0 ↦ let ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0; ⟨q, hq.symm⟩,
      fun ⟨q, hq⟩ ↦ by rw [← hq]; exact Polynomial.coeff_X_mul_zero q⟩
  rw [((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (ev.quotKerEquivOfSurjective fun a ↦ ⟨Polynomial.C a, by simp [ev]⟩)).finrank_eq,
    Module.finrank_self]

private lemma finrank_quot_range_mulX_quotient_span_X_pow {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank K (PolyQuot K m ⧸ LinearMap.range (mulXLinearMap K (PolyQuot K m))) = 1 := by
  let I : Submodule K (Polynomial K) :=
    (Ideal.span {(Polynomial.X : Polynomial K) ^ m}).restrictScalars K
  let ev0 : Polynomial K →ₗ[K] K := Polynomial.lcoeff K 0
  have hle : I ≤ LinearMap.ker ev0 := fun p hp ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    exact Polynomial.X_dvd_iff.mp (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) q)
  let evQ : PolyQuot K m →ₗ[K] K := Submodule.liftQ I ev0 hle
  have hker : LinearMap.ker evQ = LinearMap.range (mulXLinearMap K (PolyQuot K m)) := by
    ext y; induction y using Submodule.Quotient.induction_on with
    | H p =>
      simp only [LinearMap.mem_ker, LinearMap.mem_range]
      refine ⟨fun hp ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
      · obtain ⟨q, rfl⟩ := Polynomial.X_dvd_iff.mpr (hp : p.coeff 0 = 0)
        refine ⟨(Submodule.Quotient.mk q : PolyQuot K m), ?_⟩
        dsimp only [mulXLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul]
      · induction w using Submodule.Quotient.induction_on with
        | H q =>
          dsimp only [mulXLinearMap, LinearMap.coe_mk, AddHom.coe_mk] at hw
          have hsub : p - Polynomial.X * q ∈ Ideal.span {(Polynomial.X : Polynomial K) ^ m} := by
            rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
            rw [← Submodule.Quotient.mk_smul, smul_eq_mul] at hw; exact hw.symm
          have h0 : (p - Polynomial.X * q).coeff 0 = 0 := hle hsub
          change p.coeff 0 = 0
          simpa only [Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, sub_zero] using h0
  rw [((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (evQ.quotKerEquivOfSurjective fun a ↦ ⟨Submodule.Quotient.mk (Polynomial.C a),
      by change ev0 (Polynomial.C a) = a; simp [ev0]⟩)).finrank_eq, Module.finrank_self]

private lemma finrank_ker_mulX_quotient_span_X_pow {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank K (LinearMap.ker (mulXLinearMap K (PolyQuot K m))) = 1 := by
  have _ : Module.Finite K (PolyQuot K m) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasisAux' (Polynomial.monic_X_pow (R := K) m))
  have h1 := LinearMap.finrank_range_add_finrank_ker (mulXLinearMap K (PolyQuot K m))
  have h2 := Submodule.finrank_quotient_add_finrank
    (LinearMap.range (mulXLinearMap K (PolyQuot K m)))
  rw [finrank_quot_range_mulX_quotient_span_X_pow K hm] at h2; omega

private lemma finrank_ker_mulX_model {k : ℕ} (m : Fin k → ℕ) (hm : ∀ j, 1 ≤ m j) :
    Module.finrank K
      (LinearMap.ker (mulXLinearMap K (Polynomial K × (∀ j : Fin k, PolyQuot K (m j))))) = k := by
  let e : LinearMap.ker (mulXLinearMap K (Polynomial K × (∀ j : Fin k, PolyQuot K (m j)))) ≃ₗ[K]
      LinearMap.ker (mulXLinearMap K (Polynomial K)) ×
        (∀ j : Fin k, LinearMap.ker (mulXLinearMap K (PolyQuot K (m j)))) :=
    { toFun := fun x ↦
        (⟨x.1.1, congrArg Prod.fst x.2⟩, fun j ↦ ⟨x.1.2 j, congrFun (congrArg Prod.snd x.2) j⟩)
      invFun := fun y ↦ ⟨(y.1.1, fun j ↦ (y.2 j).1), Prod.ext y.1.2 (funext fun j ↦ (y.2 j).2)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have _ : Module.Finite K (LinearMap.ker (mulXLinearMap K (Polynomial K))) := by
    rw [ker_mulX_self_eq_bot]; infer_instance
  have _ : ∀ j, Module.Finite K (LinearMap.ker (mulXLinearMap K (PolyQuot K (m j)))) := fun j ↦
    Module.finite_of_finrank_pos (by rw [finrank_ker_mulX_quotient_span_X_pow K (hm j)]; omega)
  rw [e.finrank_eq, Module.finrank_prod, ker_mulX_self_eq_bot, finrank_bot, zero_add,
    Module.finrank_pi_fintype,
    Finset.sum_congr rfl fun j _ ↦ finrank_ker_mulX_quotient_span_X_pow K (hm j)]; simp

private lemma finrank_quot_range_mulX_model {k : ℕ} (m : Fin k → ℕ) (hm : ∀ j, 1 ≤ m j) :
    Module.finrank K ((Polynomial K × (∀ j : Fin k, PolyQuot K (m j))) ⧸
      LinearMap.range (mulXLinearMap K (Polynomial K × (∀ j : Fin k, PolyQuot K (m j))))) =
      1 + k := by
  let M := Polynomial K × (∀ j : Fin k, PolyQuot K (m j))
  let N := (Polynomial K ⧸ LinearMap.range (mulXLinearMap K (Polynomial K))) ×
      (∀ j : Fin k, PolyQuot K (m j) ⧸ LinearMap.range (mulXLinearMap K (PolyQuot K (m j))))
  let π : M →ₗ[K] N :=
    { toFun := fun x ↦ (Submodule.Quotient.mk x.1, fun j ↦ Submodule.Quotient.mk (x.2 j))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective π := fun ⟨a, b⟩ ↦ by
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    choose q hq using fun j ↦ Submodule.Quotient.mk_surjective _ (b j)
    exact ⟨(p, q), Prod.ext rfl (funext hq)⟩
  have hker : LinearMap.ker π = LinearMap.range (mulXLinearMap K M) := by
    ext ⟨p, q⟩; rw [LinearMap.mem_ker, LinearMap.mem_range]
    refine ⟨fun h ↦ ?_, fun ⟨⟨p', q'⟩, h⟩ ↦ ?_⟩
    · obtain ⟨p', hp'⟩ := (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst h)
      choose q' hq' using fun j ↦
        (Submodule.Quotient.mk_eq_zero _).mp (congrFun (congrArg Prod.snd h) j)
      exact ⟨(p', q'), Prod.ext hp' (funext hq')⟩
    · exact Prod.ext ((Submodule.Quotient.mk_eq_zero _).mpr ⟨p', congrArg Prod.fst h⟩)
        (funext fun j ↦
          (Submodule.Quotient.mk_eq_zero _).mpr ⟨q' j, congrFun (congrArg Prod.snd h) j⟩)
  have _ : Module.Finite K (Polynomial K ⧸ LinearMap.range (mulXLinearMap K (Polynomial K))) :=
    Module.finite_of_finrank_pos (by rw [finrank_quot_range_mulX_self K]; omega)
  have _ : ∀ j, Module.Finite K (PolyQuot K (m j) ⧸
      LinearMap.range (mulXLinearMap K (PolyQuot K (m j)))) := fun j ↦
    Module.finite_of_finrank_pos
      (by rw [finrank_quot_range_mulX_quotient_span_X_pow K (hm j)]; omega)
  rw [((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (π.quotKerEquivOfSurjective hsurj)).finrank_eq, Module.finrank_prod,
    finrank_quot_range_mulX_self, Module.finrank_pi_fintype,
    Finset.sum_congr rfl fun j _ ↦ finrank_quot_range_mulX_quotient_span_X_pow K (hm j)]
  simp

end AlgebraicMulX

namespace GridDiagram.IsKnot

/-- **Simply blocked rank formula `dim_K GH-hat = 1 + 2k`**: if `GH⁻(G; K)` decomposes over `K[X]`
as `K[X] × ∏_{j : Fin k} K[X] / (X^{m_j})` with every `m_j ≥ 1`, then for every blocked column
`i : Fin n`, the total dimension of `hG.bigradedSimplyBlockedHomologyPoincareSeries K i` is
`1 + 2 * k`. -/
theorem totalDim_bigradedSimplyBlockedHomologyPoincareSeries_eq {n : ℕ} {G : GridDiagram n}
    (hG : G.IsKnot) (K : Type*) [Field K] [CharP K 2] (i : Fin n) {k : ℕ} {m : Fin k → ℕ}
    (hm : ∀ j, 1 ≤ m j)
    (e : let _ := hG.unblockedHomologyModule K
      G.unblockedHomology K ≃ₗ[Polynomial K]
        Polynomial K ×
          (∀ j : Fin k, Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ m j})) :
    Bigraded.totalDim (hG.bigradedSimplyBlockedHomologyPoincareSeries K i) = 1 + 2 * k := by
  let _ := hG.unblockedHomologyModule K
  let _ : Module K (G.unblockedHomology K) := Module.compHom (G.unblockedHomology K) Polynomial.C
  have _ : IsScalarTower K (Polynomial K) (G.unblockedHomology K) :=
    ⟨fun a p x ↦ by
      rw [Algebra.smul_def]
      change (Polynomial.C a * p) • x = (Polynomial.C a : Polynomial K) • (p • x); rw [mul_smul]⟩
  have hsmul_C : ∀ (a : K) (x : G.unblockedHomology K),
      a • x = (MvPolynomial.C a : MvPolynomial (Fin n) K) • x := fun a x ↦ by
    change (Polynomial.C a : Polynomial K) • x = _
    rw [← show MvPolynomial.aeval (fun _ : Fin n ↦ (Polynomial.X : Polynomial K))
      (MvPolynomial.C a : MvPolynomial (Fin n) K) = Polynomial.C a by simp,
      hG.aeval_smul_unblockedHomology]
  let H := (ModuleCat.restrictScalars (MvPolynomial.C :
    K →+* MvPolynomial {c : Fin n // c ≠ i} K)).obj (hG.simplyBlockedHomology K i)
  have _ : Module.Finite K H := hG.finite_restrictScalars_simplyBlockedHomology K i
  let fK : G.unblockedHomology K →ₗ[K] H :=
    { toFun := fun x ↦ (G.simplyBlockedHomologyMap K i).hom x
      map_add' := fun x y ↦ map_add (G.simplyBlockedHomologyMap K i).hom x y
      map_smul' := fun a x ↦ by
        simp only [RingHom.id_apply]; rw [hsmul_C, map_smul]
        change (simplyBlockedRingHom K i (MvPolynomial.C a)) •
            (G.simplyBlockedHomologyMap K i).hom x =
          (MvPolynomial.C a : MvPolynomial {c : Fin n // c ≠ i} K) •
            (G.simplyBlockedHomologyMap K i).hom x; simp }
  let δK : H →ₗ[K] G.unblockedHomology K :=
    { toFun := fun y ↦ (G.simplyBlockedHomologyδ K i).hom y
      map_add' := fun x y ↦ map_add (G.simplyBlockedHomologyδ K i).hom x y
      map_smul' := fun a y ↦ by
        simp only [RingHom.id_apply]; rw [hsmul_C]
        let y' : (ModuleCat.restrictScalars (simplyBlockedRingHom K i)).obj
            (hG.simplyBlockedHomology K i) := y
        have hy : (a • y : hG.simplyBlockedHomology K i) =
            (MvPolynomial.C a : MvPolynomial (Fin n) K) • y' := by
          change (MvPolynomial.C a : MvPolynomial {c : Fin n // c ≠ i} K) • y =
            (simplyBlockedRingHom K i (MvPolynomial.C a)) • y; simp
        change (G.simplyBlockedHomologyδ K i).hom (a • y : hG.simplyBlockedHomology K i) = _
        rw [hy]; exact map_smul (G.simplyBlockedHomologyδ K i).hom _ y' }
  let M := Polynomial K × (∀ j : Fin k, PolyQuot K (m j))
  let eK := e.restrictScalars K
  have hker_eq :
      Module.finrank K (LinearMap.ker (mulXLinearMap K (G.unblockedHomology K))) = k := by
    rw [(eK.ofSubmodules _ (LinearMap.ker (mulXLinearMap K M)) (by
      ext y; simp only [Submodule.mem_map, LinearMap.mem_ker]
      refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
      · subst hxy; change (Polynomial.X : Polynomial K) • x = 0 at hx
        change (Polynomial.X : Polynomial K) • e x = 0; rw [← map_smul, hx, map_zero]
      · change (Polynomial.X : Polynomial K) • y = 0 at hy
        change (Polynomial.X : Polynomial K) • e.symm y = 0
        rw [← map_smul, hy, map_zero])).finrank_eq, finrank_ker_mulX_model K m hm]
  have hcoker_eq : Module.finrank K
      (G.unblockedHomology K ⧸ LinearMap.range (mulXLinearMap K (G.unblockedHomology K))) =
      1 + k := by
    rw [(Submodule.Quotient.equiv _ (LinearMap.range (mulXLinearMap K M)) eK (by
      ext y; simp only [Submodule.mem_map, LinearMap.mem_range]
      refine ⟨fun ⟨_, ⟨x, rfl⟩, hxy⟩ ↦ ⟨e x, ?_⟩,
        fun ⟨z, hz⟩ ↦ ⟨(Polynomial.X : Polynomial K) • e.symm z, ⟨e.symm z, rfl⟩, ?_⟩⟩
      · subst hxy
        change (Polynomial.X : Polynomial K) • e x = e ((Polynomial.X : Polynomial K) • x)
        rw [map_smul]
      · subst hz
        change e ((Polynomial.X : Polynomial K) • e.symm z) = (Polynomial.X : Polynomial K) • z
        rw [map_smul, e.apply_symm_apply])).finrank_eq, finrank_quot_range_mulX_model K m hm]
  have hker_f : LinearMap.ker fK = LinearMap.range (mulXLinearMap K (G.unblockedHomology K)) :=
    Submodule.ext fun x ↦ hG.exact_X_smul_simplyBlockedHomologyMap i x
  have hker_δ : LinearMap.ker δK = LinearMap.range fK :=
    Submodule.ext fun y ↦ G.exact_simplyBlockedHomologyMap_δ K i y
  have hrange_δ : LinearMap.range δK = LinearMap.ker (mulXLinearMap K (G.unblockedHomology K)) :=
    Submodule.ext fun x ↦ (hG.exact_simplyBlockedHomologyδ_X_smul i x).symm
  have hrange_f : Module.finrank K (LinearMap.ker δK) = 1 + k := by
    rw [hker_δ, ← fK.quotKerEquivRange.finrank_eq,
      (Submodule.quotEquivOfEq _ _ hker_f).finrank_eq, hcoker_eq]
  rw [totalDim_bigradedSimplyBlockedHomologyPoincareSeries]
  have hrank := LinearMap.finrank_range_add_finrank_ker δK
  change Module.finrank K H = 1 + 2 * k
  rw [← hrank, hrange_δ, hker_eq, hrange_f]; omega

/-- Over any field `K` of characteristic two, `hG.torsionOrder K = 0` holds if and only if
`GH-hat(G, i; K)` has total dimension `1`. -/
theorem torsionOrder_eq_zero_iff_totalDim_simplyBlocked_eq_one {n : ℕ} {G : GridDiagram n}
    (hG : G.IsKnot) (K : Type*) [Field K] [CharP K 2] (i : Fin n) :
    hG.torsionOrder K = 0 ↔
      Bigraded.totalDim (hG.bigradedSimplyBlockedHomologyPoincareSeries K i) = 1 := by
  let _ := hG.unblockedHomologyModule K
  obtain ⟨k, m, hm, hord, ⟨e⟩⟩ := hG.exists_unblockedHomology_pid_decomposition K
  rw [hG.totalDim_bigradedSimplyBlockedHomologyPoincareSeries_eq K i hm e, hord]
  refine ⟨fun hsup ↦ ?_, fun h1 ↦ by obtain rfl : k = 0 := (by omega); simp⟩
  have hk : k = 0 := by
    by_contra hk0
    have := hm ⟨0, Nat.pos_of_ne_zero hk0⟩
    have := Finset.le_sup (f := m) (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hk0⟩); omega
  omega

/-! #### Coefficient extension monotonicity `t_{ZMod 2}(G) ≤ t_K(G)` -/

section ZModTwoRetraction

private noncomputable def mapMvPolyAdd {n : ℕ} {K : Type*} [Field K]
    (ρ : K →+ ZMod 2) : MvPolynomial (Fin n) K →+ MvPolynomial (Fin n) (ZMod 2) :=
  AddMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom ρ).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom)

private lemma mapMvPolyAdd_mul_map_castHom {n : ℕ} {K : Type*} [Field K] [CharP K 2]
    (ρ : K →+ ZMod 2)
    (hρmul : ∀ (a : ZMod 2) (b : K), ρ (ZMod.castHom dvd_rfl K a * b) = a * ρ b)
    (p : MvPolynomial (Fin n) K) (q : MvPolynomial (Fin n) (ZMod 2)) :
    mapMvPolyAdd ρ (p * MvPolynomial.map (ZMod.castHom dvd_rfl K) q) = mapMvPolyAdd ρ p * q := by
  induction q using MvPolynomial.induction_on' with
  | monomial d a =>
    ext e; change ρ ((p * MvPolynomial.map (ZMod.castHom dvd_rfl K) (monomial d a)).coeff e) = _
    rw [MvPolynomial.map_monomial, mul_comm p, MvPolynomial.coeff_monomial_mul',
      mul_comm (mapMvPolyAdd ρ p), MvPolynomial.coeff_monomial_mul']
    split_ifs
    · exact hρmul a (p.coeff (e - d))
    · exact map_zero ρ
  | add q₁ q₂ hq₁ hq₂ => rw [map_add, mul_add, map_add, hq₁, hq₂, mul_add]

private lemma map_castHom_unblockedCoefficient {n : ℕ} (G : GridDiagram n) (K : Type*)
    [Field K] [CharP K 2] (x y : GridState n) :
    MvPolynomial.map (ZMod.castHom dvd_rfl K) (G.unblockedCoefficient (ZMod 2) x y) =
      G.unblockedCoefficient K x y := by
  rw [unblockedCoefficient_def, unblockedCoefficient_def, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [OMonomial_eq_prod_OColumns, OMonomial_eq_prod_OColumns, map_prod]
    exact Finset.prod_congr rfl fun c _ ↦ MvPolynomial.map_X _ c

private lemma X_pow_smul_unblockedHomologyClass_eq_zero_iff {n : ℕ} {G : GridDiagram n}
    (hG : G.IsKnot) (R : Type*) [Field R] [CharP R 2] (i0 : Fin n) (r : ℕ)
    (w : LinearMap.ker (G.unblockedDifferential R)) :
    let _ := hG.unblockedHomologyModule R
    (Polynomial.X ^ r : Polynomial R) • G.unblockedHomologyClass R w = 0 ↔
      ∃ u, G.unblockedDifferential R u =
        (MvPolynomial.X i0 : MvPolynomial (Fin n) R) ^ r • w.1 := by
  dsimp only; let _ := hG.unblockedHomologyModule R
  rw [← show MvPolynomial.aeval (fun _ : Fin n ↦ (Polynomial.X : Polynomial R))
      ((MvPolynomial.X i0 : MvPolynomial (Fin n) R) ^ r) = Polynomial.X ^ r by simp,
    hG.aeval_smul_unblockedHomology, ← map_smul, unblockedHomologyClass_eq_zero_iff]; rfl

/-- Over any field `K` of characteristic two, extending scalars from `ZMod 2` to `K` does not
decrease the polynomial torsion order of a knot grid diagram: `t_{ZMod 2}(G) ≤ t_K(G)`. -/
theorem torsionOrder_zmod_two_le {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)
    (K : Type*) [Field K] [CharP K 2] :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    hG.torsionOrder (ZMod 2) ≤ hG.torsionOrder K := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Algebra (ZMod 2) K := (ZMod.castHom dvd_rfl K).toAlgebra
  obtain ⟨ρL, hρcomp⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap (ZMod 2) K)
    (LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap (ZMod 2) K)))
  let ρ := ρL.toAddMonoidHom
  let ιPoly : MvPolynomial (Fin n) (ZMod 2) →+* MvPolynomial (Fin n) K :=
    MvPolynomial.map (ZMod.castHom dvd_rfl K)
  let fC : GridChainMinus (ZMod 2) n → GridChainMinus K n := Finsupp.mapRange ιPoly (map_zero _)
  let gC : GridChainMinus K n → GridChainMinus (ZMod 2) n :=
    Finsupp.mapRange (mapMvPolyAdd ρ) (map_zero _)
  have hgf : ∀ c, gC (fC c) = c := fun c ↦ Finsupp.ext fun x ↦ MvPolynomial.ext _ _ fun d ↦ by
    change ρ ((ιPoly (c x)).coeff d) = (c x).coeff d
    rw [MvPolynomial.coeff_map]; exact LinearMap.congr_fun hρcomp _
  have hf_smul : ∀ p c, fC (p • c) = ιPoly p • fC c := fun p c ↦
    Finsupp.ext fun x ↦ by simp [fC, Finsupp.smul_apply]
  have hf_diff : ∀ c, fC (G.unblockedDifferential (ZMod 2) c) = G.unblockedDifferential K (fC c) :=
    fun c ↦ Finsupp.ext fun y ↦ by
      simp only [fC, Finsupp.mapRange_apply, unblockedDifferential_apply_apply]
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _),
        Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _), map_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [map_mul, Finsupp.mapRange_apply, map_castHom_unblockedCoefficient]
  have hg_diff : ∀ c, gC (G.unblockedDifferential K c) = G.unblockedDifferential (ZMod 2) (gC c) :=
    fun c ↦ Finsupp.ext fun y ↦ by
      simp only [gC, Finsupp.mapRange_apply, unblockedDifferential_apply_apply]
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _),
        Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _), map_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [← map_castHom_unblockedCoefficient G K x y,
          mapMvPolyAdd_mul_map_castHom ρ (fun a b ↦ ρL.map_smul a b), Finsupp.mapRange_apply]
  let _ := hG.unblockedHomologyModule (ZMod 2); let _ := hG.unblockedHomologyModule K
  let i0 : Fin n :=
    ⟨0, by have h2 := G.two_mul_componentCount_le; rw [G.isKnot_def.mp hG] at h2; omega⟩
  have hiff := hG.torsionOrder_le_iff (ZMod 2) (hG.torsionOrder K)
  dsimp only at hiff; rw [hiff, Module.isXPowTorsionBoundedBy_iff]
  intro y hy; obtain ⟨z, rfl⟩ := G.unblockedHomologyClass_surjective (ZMod 2) y
  have htor2 :=
    (hG.hasBoundedXPowTorsion_unblockedHomology (ZMod 2)).hasXPowTorsion_of_mem_torsion hy
  let M := Module.polyTorsionElemOrder (ZMod 2) (G.unblockedHomologyClass (ZMod 2) z)
  let zK : LinearMap.ker (G.unblockedDifferential K) :=
    ⟨fC z.1, by
      rw [LinearMap.mem_ker, ← hf_diff, LinearMap.mem_ker.mp z.2]
      exact Finsupp.ext fun x ↦ by simp [fC]⟩
  obtain ⟨uM, huM⟩ := (X_pow_smul_unblockedHomologyClass_eq_zero_iff hG (ZMod 2) i0 M z).mp
    (Module.X_pow_polyTorsionElemOrder_smul htor2)
  have htorK : G.unblockedHomologyClass K zK ∈
      Submodule.torsion (Polynomial K) (G.unblockedHomology K) :=
    Module.HasXPowTorsion.mem_torsion (Module.hasXPowTorsion_iff.mpr ⟨M,
      (X_pow_smul_unblockedHomologyClass_eq_zero_iff hG K i0 M zK).mpr ⟨fC uM, by
        rw [← hf_diff, huM, hf_smul]; simp [zK, ιPoly]⟩⟩)
  have hiffK := hG.torsionOrder_le_iff K (hG.torsionOrder K); dsimp only at hiffK
  obtain ⟨um, hum⟩ :=
    (X_pow_smul_unblockedHomologyClass_eq_zero_iff hG K i0 (hG.torsionOrder K) zK).mp
      (Module.isXPowTorsionBoundedBy_iff.mp (hiffK.mp le_rfl) _ htorK)
  refine (X_pow_smul_unblockedHomologyClass_eq_zero_iff hG (ZMod 2) i0
    (hG.torsionOrder K) z).mpr ⟨gC um, ?_⟩
  rw [← hg_diff, hum,
    show (MvPolynomial.X i0 : MvPolynomial (Fin n) K) ^ hG.torsionOrder K =
      ιPoly ((MvPolynomial.X i0 : MvPolynomial (Fin n) (ZMod 2)) ^ hG.torsionOrder K) by
      simp [ιPoly], ← hf_smul, hgf]

end ZModTwoRetraction

/-! #### Euler-characteristic lower bound on `GH~` and exact trefoil torsion order -/

section TrefoilTorsion

private lemma finite_bigradedChainPiece {n : ℕ} (G : OddComponentGridDiagram n) (g : ℤ × ℤ) :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Module.Finite (ZMod 2) (G.BigradedChainPiece (ZMod 2) g) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Module.Finite.equiv (DirectSum.linearEquivFunOnFintype (ZMod 2) _ _).symm

private lemma finrank_bigradedChainPiece_sub_homology {n : ℕ} (G : OddComponentGridDiagram n)
    (a k : ℤ) :
    (Module.finrank (ZMod 2) (G.BigradedChainPiece (ZMod 2) (k + 1, a)) : ℤ) -
        (Module.finrank (ZMod 2) (G.bigradedFullyBlockedHomologyPiece (k + 1, a)) : ℤ) =
      (Module.finrank (ZMod 2) (LinearMap.range (G.gradedFullyBlockedDifferential a k)) : ℤ) +
        (Module.finrank (ZMod 2)
          (LinearMap.range (G.gradedFullyBlockedDifferential a (k + 1))) : ℤ) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ := finite_bigradedChainPiece G (k + 1, a)
  let dPrev := G.gradedFullyBlockedDifferential a k
  let dCurr := G.gradedFullyBlockedDifferential a (k + 1)
  have hker_cyc : ∀ z : G.BigradedChainPiece (ZMod 2) (k + 1, a),
      z ∈ LinearMap.ker dPrev ↔
        G.bigradedChainInclusion (ZMod 2) (k + 1, a) z ∈ G.1.fullyBlockedCycles := fun z ↦ by
    rw [LinearMap.mem_ker, GridDiagram.mem_fullyBlockedCycles]
    exact ⟨fun hz ↦ by
        rw [← G.bigradedChainInclusion_gradedFullyBlockedDifferential a k z, hz, map_zero],
      fun hz ↦ G.bigradedChainInclusion_injective (ZMod 2) (k, a)
        (by rw [G.bigradedChainInclusion_gradedFullyBlockedDifferential, hz, map_zero])⟩
  let qMap : LinearMap.ker dPrev →ₗ[ZMod 2] G.bigradedFullyBlockedHomologyPiece (k + 1, a) :=
    { toFun := fun z ↦
        ⟨Submodule.Quotient.mk ⟨G.bigradedChainInclusion (ZMod 2) (k + 1, a) z.1,
            (hker_cyc z.1).mp z.2⟩,
          (G.mem_bigradedFullyBlockedHomologyPiece_iff_exists (g := (k + 1, a))).mpr
            ⟨⟨G.bigradedChainInclusion (ZMod 2) (k + 1, a) z.1, (hker_cyc z.1).mp z.2⟩,
              ⟨z.1, rfl⟩, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_add]; congr 1; exact Subtype.ext (map_add _ _ _))
      map_smul' := fun _ _ ↦ Subtype.ext (by
        change Submodule.Quotient.mk _ = _ • Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_smul]; congr 1; exact Subtype.ext (map_smul _ _ _)) }
  have hq_surj : Function.Surjective qMap := fun ⟨_, hy⟩ ↦ by
    obtain ⟨z, ⟨c, hc⟩, rfl⟩ :=
      (G.mem_bigradedFullyBlockedHomologyPiece_iff_exists (g := (k + 1, a))).mp hy
    refine ⟨⟨c, (hker_cyc c).mpr (hc ▸ z.2)⟩, Subtype.ext ?_⟩
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk z; congr 1; exact Subtype.ext hc
  let hker_q : LinearMap.ker qMap ≃ₗ[ZMod 2] LinearMap.range dCurr :=
    { toFun := fun z ↦ ⟨z.1.1, by
        have hz := congrArg Subtype.val (LinearMap.mem_ker.mp z.2)
        change Submodule.Quotient.mk _ = (0 : G.1.fullyBlockedHomology) at hz
        rw [GridDiagram.fullyBlockedHomology_mk_eq_zero_iff,
          GridDiagram.mem_fullyBlockedBoundaries] at hz
        obtain ⟨c, hc⟩ := hz
        refine ⟨G.bigradedChainProjection (ZMod 2) (k + 1 + 1, a) c,
          G.bigradedChainInclusion_injective (ZMod 2) (k + 1, a) ?_⟩
        rw [G.bigradedChainInclusion_gradedFullyBlockedDifferential,
          G.fullyBlockedDifferential_bigradedChainInclusion_bigradedChainProjection,
          show (k + 1 + 1, a) - (1, 0) = (k + 1, a) from by ext <;> simp, hc,
          G.bigradedChainProjection_bigradedChainInclusion]⟩
      invFun := fun y ↦ ⟨⟨y.1, by
        obtain ⟨w, hw⟩ := y.2
        rw [hker_cyc, ← hw, G.bigradedChainInclusion_gradedFullyBlockedDifferential,
          GridDiagram.mem_fullyBlockedCycles]
        exact LinearMap.congr_fun G.1.fullyBlockedDifferential_comp_self_eq_zero _⟩, by
        obtain ⟨w, hw⟩ := y.2; rw [LinearMap.mem_ker, Subtype.ext_iff]
        change Submodule.Quotient.mk _ = (0 : G.1.fullyBlockedHomology)
        rw [GridDiagram.fullyBlockedHomology_mk_eq_zero_iff, GridDiagram.mem_fullyBlockedBoundaries]
        exact ⟨G.bigradedChainInclusion (ZMod 2) (k + 1 + 1, a) w,
          by rw [← G.bigradedChainInclusion_gradedFullyBlockedDifferential, hw]⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hr1 := LinearMap.finrank_range_add_finrank_ker qMap
  rw [LinearMap.range_eq_top.mpr hq_surj, finrank_top, hker_q.finrank_eq] at hr1
  have hr2 := LinearMap.finrank_range_add_finrank_ker dPrev
  dsimp only [dPrev, dCurr] at hr1 hr2; omega

private lemma natAbs_alexanderEulerChar_le_sum {n : ℕ} (G : OddComponentGridDiagram n) (a : ℤ) :
    (G.alexanderEulerChar (ZMod 2) a).natAbs ≤
      ∑ m ∈ G.maslovSupport a,
        Module.finrank (ZMod 2) (G.bigradedFullyBlockedHomologyPiece (m, a)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  suffices hsum_eq : G.alexanderEulerChar (ZMod 2) a =
      ∑ m ∈ G.maslovSupport a, (m.negOnePow : ℤ) *
        (Module.finrank (ZMod 2) (G.bigradedFullyBlockedHomologyPiece (m, a)) : ℤ) by
    rw [hsum_eq]
    have h1 : (∑ m ∈ G.maslovSupport a, (m.negOnePow : ℤ) *
          (Module.finrank (ZMod 2) (G.bigradedFullyBlockedHomologyPiece (m, a)) : ℤ)).natAbs ≤
        ∑ m ∈ G.maslovSupport a, ((m.negOnePow : ℤ) *
          (Module.finrank (ZMod 2) (G.bigradedFullyBlockedHomologyPiece (m, a)) : ℤ)).natAbs := by
      rw [← Int.ofNat_le, Int.natCast_natAbs, Nat.cast_sum]
      simpa only [Int.natCast_natAbs] using Finset.abs_sum_le_sum_abs (s := G.maslovSupport a)
        (f := fun m ↦ (m.negOnePow : ℤ) *
          (Module.finrank (ZMod 2) (G.bigradedFullyBlockedHomologyPiece (m, a)) : ℤ))
    refine h1.trans_eq (Finset.sum_congr rfl fun m _ ↦ ?_)
    rw [Int.natAbs_mul, Int.natAbs_natCast, show (m.negOnePow : ℤ).natAbs = 1 by
      rcases Int.units_eq_one_or m.negOnePow with h | h <;> simp [h], one_mul]
  by_cases hne : (G.maslovSupport a).Nonempty
  · let lo := (G.maslovSupport a).min' hne; let hi := (G.maslovSupport a).max' hne
    have hlo_le : lo ≤ hi := Finset.min'_le _ hi (Finset.max'_mem _ hne)
    let N : ℕ := (hi - lo).toNat; have hhi : hi = lo + (N : ℤ) := by omega
    let S : Finset ℤ := (Finset.range (N + 1)).image fun j : ℕ ↦ (lo - 1 + (j : ℤ)) + 1
    have hsub : G.maslovSupport a ⊆ S := fun m hm ↦ by
      have := Finset.min'_le _ m hm; have := Finset.le_max' _ m hm
      exact Finset.mem_image.mpr ⟨(m - lo).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    have hzeroC : ∀ m, m ∉ G.maslovSupport a →
        Module.finrank (ZMod 2) (G.BigradedChainPiece (ZMod 2) (m, a)) = 0 := fun m hm ↦ by
      rw [G.finrank_bigradedChainPiece, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun x _ hx ↦ hm ((G.mem_maslovSupport_iff a m).mpr ⟨x, hx⟩)
    have hzeroH : ∀ m, m ∉ G.maslovSupport a →
        Module.finrank (ZMod 2) (G.bigradedFullyBlockedHomologyPiece (m, a)) = 0 := fun m hm ↦ by
      rw [G.bigradedFullyBlockedHomologyPiece_eq_bot fun h ↦
        hm ((G.mem_maslovSupport_iff a m).mpr ((G.mem_bidegreeSupport_iff (m, a)).mp h)),
        finrank_bot]
    have hC : G.alexanderEulerChar (ZMod 2) a = ∑ m ∈ S, (m.negOnePow : ℤ) *
        (Module.finrank (ZMod 2) (G.BigradedChainPiece (ZMod 2) (m, a)) : ℤ) := by
      rw [G.alexanderEulerChar_eq_sum_maslovSupport (ZMod 2) a]
      have hcongr : ∑ m ∈ G.maslovSupport a, (m.negOnePow : ℤ) *
            ((Finset.univ.filter fun x : GridState n ↦ G.bidegree x = (m, a)).card : ℤ) =
          ∑ m ∈ G.maslovSupport a, (m.negOnePow : ℤ) *
            (Module.finrank (ZMod 2) (G.BigradedChainPiece (ZMod 2) (m, a)) : ℤ) :=
        Finset.sum_congr rfl fun m _ ↦ by rw [G.finrank_bigradedChainPiece]
      rw [hcongr]; exact Finset.sum_subset hsub fun m _ hm ↦ by rw [hzeroC m hm]; simp
    rw [hC, Finset.sum_subset hsub fun m _ hm ↦ by rw [hzeroH m hm]; simp, ← sub_eq_zero,
      ← Finset.sum_sub_distrib, Finset.sum_image (fun j₁ _ j₂ _ h ↦ by omega)]
    let r : ℤ → ℤ := fun m ↦
      (Module.finrank (ZMod 2) (LinearMap.range (G.gradedFullyBlockedDifferential a m)) : ℤ)
    have hterm : ∀ k : ℤ,
        ((k + 1).negOnePow : ℤ) *
            (Module.finrank (ZMod 2) (G.BigradedChainPiece (ZMod 2) (k + 1, a)) : ℤ) -
          ((k + 1).negOnePow : ℤ) *
            (Module.finrank (ZMod 2) (G.bigradedFullyBlockedHomologyPiece (k + 1, a)) : ℤ) =
        ((k + 1).negOnePow : ℤ) * r (k + 1) - (k.negOnePow : ℤ) * r k := fun k ↦ by
      rw [← mul_sub, finrank_bigradedChainPiece_sub_homology G a k, mul_add, Int.negOnePow_succ]
      push_cast; ring
    simp_rw [hterm]
    have htel : ∀ k : ℕ,
        ∑ j ∈ Finset.range (k + 1),
          (((lo - 1 + (j : ℤ) + 1).negOnePow : ℤ) * r (lo - 1 + (j : ℤ) + 1) -
            ((lo - 1 + (j : ℤ)).negOnePow : ℤ) * r (lo - 1 + (j : ℤ))) =
        ((lo + (k : ℤ)).negOnePow : ℤ) * r (lo + (k : ℤ)) -
          ((lo - 1).negOnePow : ℤ) * r (lo - 1) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih,
          show lo - 1 + ((k + 1 : ℕ) : ℤ) = lo + (k : ℤ) by push_cast; omega,
          show lo + (k : ℤ) + 1 = lo + ((k + 1 : ℕ) : ℤ) by push_cast; omega]; ring
    rw [htel N, ← hhi]
    have _ := finite_bigradedChainPiece G (hi + 1, a)
    have _ := finite_bigradedChainPiece G (lo - 1, a)
    have hr_hi : r hi = 0 := by
      have hsub0 := Module.finrank_zero_iff.mp (hzeroC (hi + 1) fun hm ↦ by
        have := Finset.le_max' _ (hi + 1) hm; omega)
      have hrg : LinearMap.range (G.gradedFullyBlockedDifferential a hi) = ⊥ :=
        (Submodule.eq_bot_iff _).mpr fun _ ⟨x, hx⟩ ↦ by rw [← hx, hsub0.elim x 0, map_zero]
      simp [r, hrg]
    have hr_lo : r (lo - 1) = 0 := by
      have hsub0 := Module.finrank_zero_iff.mp (hzeroC (lo - 1) fun hm ↦ by
        have := Finset.min'_le _ (lo - 1) hm; omega)
      have hrg : LinearMap.range (G.gradedFullyBlockedDifferential a (lo - 1)) = ⊥ :=
        (Submodule.eq_bot_iff _).mpr fun x _ ↦ hsub0.elim x 0
      simp [r, hrg]
    rw [hr_hi, hr_lo, mul_zero, mul_zero, sub_zero]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [G.alexanderEulerChar_eq_sum_maslovSupport (ZMod 2) a, hne, Finset.sum_empty,
      Finset.sum_empty]

private lemma two_le_totalDim_simplyBlocked_torusLink_one_two_zmod_two :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    2 ≤ Bigraded.totalDim
      (GridDiagram.isKnot_torusLink_one_two.bigradedSimplyBlockedHomologyPoincareSeries
        (ZMod 2) 0) := by
  dsimp only; let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let G := GridDiagram.isKnot_torusLink_one_two.toOddComponentGridDiagram
  have hcoeff_T : ∀ (k j : ℤ), (T k : ℤ[T;T⁻¹]).coeff j = if k = j then 1 else 0 := fun k j ↦ by
    change (AddMonoidAlgebra.single k (1 : ℤ)).coeff j = _
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hcoeff_smul_T : ∀ (c k j : ℤ),
      ((c : ℤ) • (T k : ℤ[T;T⁻¹])).coeff j = if k = j then c else 0 := fun c k j ↦ by
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hcoeff_T]; split_ifs <;> simp
  have hcoeff : ∀ a : ℤ,
      (G.gradedEulerChar (ZMod 2)).coeff (2 * a) = G.alexanderEulerChar (ZMod 2) a := fun a ↦ by
    rw [G.gradedEulerChar_eq_sum_alexanderSupport (ZMod 2), AddMonoidAlgebra.coeff_sum]
    change Finsupp.applyAddHom (2 * a) _ = _; rw [map_sum]
    change ∑ i ∈ G.alexanderSupport, (G.alexanderEulerChar (ZMod 2) i • T (2 * i)).coeff (2 * a) = _
    simp_rw [hcoeff_smul_T]
    by_cases ha : a ∈ G.alexanderSupport
    · rw [Finset.sum_eq_single a (fun _ _ h ↦ ite_eq_right (by omega)) (fun h ↦ (h ha).elim),
        ite_eq_left rfl]
    · rw [G.alexanderEulerChar_eq_zero_of_notMem (ZMod 2) ha]
      exact Finset.sum_eq_zero fun b hb ↦
        ite_eq_right fun h ↦ ha (by have : b = a := (by omega); rwa [← this])
  have heuler : G.gradedEulerChar (ZMod 2) =
      T 2 - (5 : ℤ) • T 0 + (11 : ℤ) • T (-2) - (14 : ℤ) • T (-4) +
        (11 : ℤ) • T (-6) - (5 : ℤ) • T (-8) + T (-10) := by
    rw [G.gradedEulerChar_eq_stateSum, GridDiagram.stateSum_torusLink_one_two]
    have h2m2 : (T 2 : ℤ[T;T⁻¹]) * T (-2) = 1 := by rw [← T_add]; norm_num
    have hpow : ∀ n : ℕ, (T (-2) : ℤ[T;T⁻¹]) ^ n = T (-(2 * (n : ℤ))) := fun n ↦ by
      rw [T_pow]; congr 1; ring
    have hexp : ((1 - T (-2)) ^ 4 * (T 2 - 1 + T (-2)) : ℤ[T;T⁻¹]) =
        T 2 - 5 * 1 + 11 * T (-2) - 14 * T (-2) ^ 2 + 11 * T (-2) ^ 3 -
          5 * T (-2) ^ 4 + T (-2) ^ 5 := by
      calc ((1 - T (-2)) ^ 4 * (T 2 - 1 + T (-2)) : ℤ[T;T⁻¹])
          = T 2 + (-4 * (T 2 * T (-2)) - 1) + (6 * (T 2 * T (-2)) + 5) * T (-2) +
              (-4 * (T 2 * T (-2)) - 10) * T (-2) ^ 2 + (T 2 * T (-2) + 10) * T (-2) ^ 3 -
              5 * T (-2) ^ 4 + T (-2) ^ 5 := by ring
        _ = _ := by rw [h2m2]; ring
    rw [hexp, hpow 2, hpow 3, hpow 4, hpow 5, ← T_zero]
    simp only [zsmul_eq_mul, Int.cast_ofNat]; norm_num
  have h14 : 14 ≤ ∑ m ∈ G.maslovSupport (-2),
      Module.finrank (ZMod 2) (G.bigradedFullyBlockedHomologyPiece (m, -2)) := by
    have ha : G.alexanderEulerChar (ZMod 2) (-2) = -14 := by
      rw [← hcoeff (-2), heuler]
      simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
        Finsupp.sub_apply, hcoeff_T, hcoeff_smul_T]; norm_num
    simpa [ha] using natAbs_alexanderEulerChar_le_sum G (-2)
  have h11 : 11 ≤ ∑ m ∈ G.maslovSupport (-1),
      Module.finrank (ZMod 2) (G.bigradedFullyBlockedHomologyPiece (m, -1)) := by
    have ha : G.alexanderEulerChar (ZMod 2) (-1) = 11 := by
      rw [← hcoeff (-1), heuler]
      simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
        Finsupp.sub_apply, hcoeff_T, hcoeff_smul_T]; norm_num
    simpa [ha] using natAbs_alexanderEulerChar_le_sum G (-1)
  let s1 := (G.maslovSupport (-2)).image fun m ↦ (m, (-2 : ℤ))
  let s2 := (G.maslovSupport (-1)).image fun m ↦ (m, (-1 : ℤ))
  have hdisj : Disjoint s1 s2 := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2; have := congrArg Prod.snd h2; omega
  have hsub : s1 ∪ s2 ⊆ G.bidegreeSupport := fun p hp ↦ by
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · obtain ⟨_, hm, rfl⟩ := Finset.mem_image.mp hp1
      exact (G.mem_bidegreeSupport_iff _).mpr ((G.mem_maslovSupport_iff _ _).mp hm)
    · obtain ⟨_, hm, rfl⟩ := Finset.mem_image.mp hp2
      exact (G.mem_bidegreeSupport_iff _).mpr ((G.mem_maslovSupport_iff _ _).mp hm)
  have hsum_le :
      (∑ m ∈ G.maslovSupport (-2),
          Module.finrank (ZMod 2) (G.bigradedFullyBlockedHomologyPiece (m, -2))) +
        (∑ m ∈ G.maslovSupport (-1),
          Module.finrank (ZMod 2) (G.bigradedFullyBlockedHomologyPiece (m, -1))) ≤
      Module.finrank (ZMod 2) (GridDiagram.torusLink 1 2).fullyBlockedHomology := by
    change _ ≤ Module.finrank (ZMod 2) G.1.fullyBlockedHomology
    let dimH : ℤ × ℤ → ℕ := fun g ↦
      Module.finrank (ZMod 2) (G.bigradedFullyBlockedHomologyPiece g)
    rw [← G.sum_finrank_bigradedFullyBlockedHomologyPiece,
      ← Finset.sum_image (f := dimH) (g := fun m ↦ (m, (-2 : ℤ)))
        (fun _ _ _ _ h ↦ congrArg Prod.fst h),
      ← Finset.sum_image (f := dimH) (g := fun m ↦ (m, (-1 : ℤ)))
        (fun _ _ _ _ h ↦ congrArg Prod.fst h),
      ← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset hsub
  have hfull := GridDiagram.isKnot_torusLink_one_two.finrank_fullyBlockedHomology 0
  rw [totalDim_bigradedSimplyBlockedHomologyPoincareSeries]
  rw [show (2 : ℕ) ^ (1 + 1 + (2 + 1) - 1) = 16 by norm_num] at hfull; omega

/-- **Exact trefoil torsion order**: over every field `K` of characteristic two, the `5 × 5`
trefoil grid `GridDiagram.torusLink 1 2` has exact polynomial torsion order `1`. -/
theorem torsionOrder_torusLink_one_two (K : Type*) [Field K] [CharP K 2] :
    GridDiagram.isKnot_torusLink_one_two.torsionOrder K = 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle1 : GridDiagram.isKnot_torusLink_one_two.torsionOrder K ≤ 1 := by
    have hbound :=
      (GridLink.isKnot_toGridLink_torusLink_one_two_mul 1).torsionOrder_le_unknottingNumber_toNat K
    rwa [GridLink.IsKnot.torsionOrder_toGridLink,
      GridLink.unknottingNumber_toGridLink_torusLink_one_two] at hbound
  have hne0 : GridDiagram.isKnot_torusLink_one_two.torsionOrder (ZMod 2) ≠ 0 := fun h0 ↦ by
    have hdim1 :=
      (GridDiagram.isKnot_torusLink_one_two.torsionOrder_eq_zero_iff_totalDim_simplyBlocked_eq_one
        (ZMod 2) 0).mp h0
    have hge2 := two_le_totalDim_simplyBlocked_torusLink_one_two_zmod_two; omega
  have hge1 : 1 ≤ GridDiagram.isKnot_torusLink_one_two.torsionOrder K :=
    (Nat.one_le_iff_ne_zero.mpr hne0).trans
      (GridDiagram.isKnot_torusLink_one_two.torsionOrder_zmod_two_le K)
  omega

/-- Over every field `K` of characteristic two, `GH⁻(torusLink 1 2; K)` decomposes as
`K[X] × (K[X] / (X))^k` with `k ≥ 1`. -/
theorem exists_unblockedHomology_torusLink_one_two_equiv_quotient_X (K : Type*) [Field K]
    [CharP K 2] :
    let _ := GridDiagram.isKnot_torusLink_one_two.unblockedHomologyModule K
    ∃ k : ℕ, 1 ≤ k ∧
      Nonempty ((GridDiagram.torusLink 1 2).unblockedHomology K ≃ₗ[Polynomial K]
        Polynomial K × (Fin k → Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K)})) := by
  let _ := GridDiagram.isKnot_torusLink_one_two.unblockedHomologyModule K
  have h1 : GridDiagram.isKnot_torusLink_one_two.torsionOrder K = 1 :=
    torsionOrder_torusLink_one_two K
  obtain ⟨k, ⟨e⟩⟩ := (torsionOrder_le_one_iff_exists_unblockedHomology_equiv_quotient_X
    GridDiagram.isKnot_torusLink_one_two K).mp h1.le
  refine ⟨k, ?_, ⟨e⟩⟩
  by_contra hk0; obtain rfl : k = 0 := by omega
  have hord0 : GridDiagram.isKnot_torusLink_one_two.torsionOrder K = 0 := by
    rw [torsionOrder_def, Module.polyTorsionOrder_eq_of_linearEquiv e,
      Module.polyTorsionOrder_prod (Module.hasBoundedXPowTorsion_self K)
        (Module.hasBoundedXPowTorsion_pi_iff.mpr fun j ↦ Fin.elim0 j),
      Module.polyTorsionOrder_self,
      Module.polyTorsionOrder_pi (fun j : Fin 0 ↦ Fin.elim0 j)]; simp
  omega

end TrefoilTorsion

end GridDiagram.IsKnot

namespace GridLink.IsKnot

/-- **Exact trefoil torsion order at the grid-link level**: over every field `K` of characteristic
two, the `(2, 3)` torus knot grid link has exact polynomial torsion order `1`. -/
theorem torsionOrder_toGridLink_torusLink_one_two (K : Type*) [Field K] [CharP K 2] :
    (GridLink.isKnot_toGridLink_torusLink_one_two_mul 1).torsionOrder K = 1 := by
  rw [torsionOrder_toGridLink]; exact GridDiagram.IsKnot.torsionOrder_torusLink_one_two K

end GridLink.IsKnot

end SimplyBlockedAndTrefoil

end TauCeti
