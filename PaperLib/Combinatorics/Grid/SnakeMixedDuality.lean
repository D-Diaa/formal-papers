module

public import PaperLib.Combinatorics.Grid.SnakeMixedPaths
public import PaperLib.Combinatorics.Grid.SnakeDimerLattice

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Duality, Distributive Lattice, Straight Decomposition, and Permutation Embeddings for Mixed
Lattice Paths

This module connects mixed dimer covers on `Combinatorics.Grid.snakeGraph w` (`1 ≤ w.length`)
with mixed lattice paths on the dual snake graph `snakeGraph (dualWord w)`:

1. **Tile-flip duality (`bipartiteTwistDelta_false_eq_latticeFlipDelta_dual`)**: the edge-duality
   bijection `snakeDualEdge w` maps the `false`-oriented bipartite face-twist delta at tile $T_k$
   of `snakeGraph w` to the unit $RU \mapsto UR$ lattice-flip delta at tile $T_k$ of
   `snakeGraph (dualWord w)`.
2. **Duality bijection & poset isomorphism**: `mixedDimerToMixedLatticePathEquiv` and
   `mixedDimerToMixedLatticePathOrderIso` identify
   `SnakeBipartiteDimerPoset w (snakeStandardLabeling w hw) false` order-isomorphically with
   `MixedLatticePath (dualWord w) hw'`.
3. **Distributive lattice & canonical-prefix embedding**: transfers `DistribLattice` along duality
   to `MixedLatticePath w hw`, records pointwise flip-coordinate join/meet identities, and embeds
   `MixedLatticePath w hw` into constant-weight path tuples sharing canonical prefixes.
4. **Straight-snake weakly increasing path decomposition**: proves that every mixed lattice path
   on `straightSnakeWord n` (`1 ≤ n`) admits a weakly increasing decomposition
   `L₀ ≤ L₁ ≤ ⋯ ≤ L_{n+1}` in the single-path $RU \mapsto UR$ flip order.
5. **Left middle order embeddings**: embeds both sub-standard `SnakeBipartiteDimerPoset w d false`
   and `MixedLatticePath w hw` as finite subposets of `Equiv.Perm.LeftMiddle (w.length + 2)`,
   together with concrete non-vacuity witnesses on straight and zigzag snakes.

All results are proved under standard Lean axioms.
-/

public section

namespace Combinatorics.Grid

section FlipDuality

/-- Edge duality maps `bipartiteTwistDelta w false k` to `latticeFlipDelta (dualWord w) k'`. -/
theorem bipartiteTwistDelta_false_eq_latticeFlipDelta_dual (w : List SnakeStep)
    (k : Fin (w.length + 1)) (e : (snakeGraph w).edgeSet) :
    bipartiteTwistDelta w false k e =
      latticeFlipDelta (dualWord w) ⟨k.val, by rw [length_dualWord]; exact k.isLt⟩
        (snakeDualEdge w e) := by
  let k' : Fin ((dualWord w).length + 1) := ⟨k.val, by rw [length_dualWord]; exact k.isLt⟩
  let eB : (snakeGraph w).edgeSet := ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩
  let eT : (snakeGraph w).edgeSet := ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩
  let eL : (snakeGraph w).edgeSet := ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩
  let eR : (snakeGraph w).edgeSet := ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩
  have hcorr := snakeDualEdge_bipartiteTwist_correspondence w k
  by_cases hev : Even k.val
  · have hnot : ¬ Odd k.val := Nat.not_odd_iff_even.mpr hev
    simp only [Bool.false_xor, decide_eq_true_eq, hnot, ↓reduceIte] at hcorr
    by_cases hB : e = eB
    · subst hB; rw [show eB = ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩
        from rfl, bipartiteTwistDelta_bottom, hcorr.1.1, latticeFlipDelta_bottom]; simp [hnot]
    · by_cases hT : e = eT
      · subst hT; rw [show eT = ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩
          from rfl, bipartiteTwistDelta_top, hcorr.1.2, latticeFlipDelta_right]; simp [hnot]
      · by_cases hL : e = eL
        · subst hL; rw [show eL = ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩
            from rfl, bipartiteTwistDelta_left, hcorr.2.1, latticeFlipDelta_left]; simp [hnot]
        · by_cases hR : e = eR
          · subst hR; rw [show eR = ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩
              from rfl, bipartiteTwistDelta_right, hcorr.2.2, latticeFlipDelta_top]; simp [hnot]
          · rw [bipartiteTwistDelta_of_ne w false k e (fun h ↦ hB (Subtype.ext h))
              (fun h ↦ hT (Subtype.ext h)) (fun h ↦ hL (Subtype.ext h))
              (fun h ↦ hR (Subtype.ext h)),
              latticeFlipDelta_of_ne (dualWord w) k' (snakeDualEdge w e)
                (fun h ↦ hB ((snakeDualEdge w).injective (hcorr.1.1 ▸ Subtype.ext h)))
                (fun h ↦ hR ((snakeDualEdge w).injective (hcorr.2.2 ▸ Subtype.ext h)))
                (fun h ↦ hL ((snakeDualEdge w).injective (hcorr.2.1 ▸ Subtype.ext h)))
                (fun h ↦ hT ((snakeDualEdge w).injective (hcorr.1.2 ▸ Subtype.ext h)))]
  · have hodd : Odd k.val := Nat.not_even_iff_odd.mp hev
    simp only [Bool.false_xor, decide_eq_true_eq, hodd, ↓reduceIte] at hcorr
    by_cases hB : e = eB
    · subst hB; rw [show eB = ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩
        from rfl, bipartiteTwistDelta_bottom, hcorr.2.1, latticeFlipDelta_left]; simp [hodd]
    · by_cases hT : e = eT
      · subst hT; rw [show eT = ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩
          from rfl, bipartiteTwistDelta_top, hcorr.2.2, latticeFlipDelta_top]; simp [hodd]
      · by_cases hL : e = eL
        · subst hL; rw [show eL = ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩
            from rfl, bipartiteTwistDelta_left, hcorr.1.1, latticeFlipDelta_bottom]; simp [hodd]
        · by_cases hR : e = eR
          · subst hR; rw [show eR = ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩
              from rfl, bipartiteTwistDelta_right, hcorr.1.2, latticeFlipDelta_right]; simp [hodd]
          · rw [bipartiteTwistDelta_of_ne w false k e (fun h ↦ hB (Subtype.ext h))
              (fun h ↦ hT (Subtype.ext h)) (fun h ↦ hL (Subtype.ext h))
              (fun h ↦ hR (Subtype.ext h)),
              latticeFlipDelta_of_ne (dualWord w) k' (snakeDualEdge w e)
                (fun h ↦ hL ((snakeDualEdge w).injective (hcorr.1.1 ▸ Subtype.ext h)))
                (fun h ↦ hT ((snakeDualEdge w).injective (hcorr.2.2 ▸ Subtype.ext h)))
                (fun h ↦ hB ((snakeDualEdge w).injective (hcorr.2.1 ▸ Subtype.ext h)))
                (fun h ↦ hR ((snakeDualEdge w).injective (hcorr.1.2 ▸ Subtype.ext h)))]

/-- Dual-side flip identity: pulling back `latticeFlipDelta (dualWord w) k'` across
`snakeDualEdge w` gives `bipartiteTwistDelta w false k`. -/
theorem latticeFlipDelta_dual_symm (w : List SnakeStep) (k : Fin ((dualWord w).length + 1))
    (e' : (snakeGraph (dualWord w)).edgeSet) :
    latticeFlipDelta (dualWord w) k e' =
      bipartiteTwistDelta w false ⟨k.val, by rw [← length_dualWord w]; exact k.isLt⟩
        ((snakeDualEdge w).symm e') := by
  let k₀ : Fin (w.length + 1) := ⟨k.val, by rw [← length_dualWord w]; exact k.isLt⟩
  have h := bipartiteTwistDelta_false_eq_latticeFlipDelta_dual w k₀ ((snakeDualEdge w).symm e')
  rw [(snakeDualEdge w).apply_symm_apply] at h
  rw [show (⟨k₀.val, by rw [length_dualWord]; exact k₀.isLt⟩ :
      Fin ((dualWord w).length + 1)) = k from Fin.ext rfl] at h
  exact h.symm

private lemma edgeNetFlow_eq (w : List SnakeStep) (g : (snakeGraph w).edgeSet → ℤ)
    (u : snakeVertices w) :
    edgeNetFlow w g u = ∑ e : (snakeGraph w).edgeSet,
      if u ∈ (e : Sym2 (snakeVertices w)) then
        let v := otherEndpoint (snakeVertices w) e.1 u
        if (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 < (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 then g e
        else if (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 < (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 then -g e else 0
      else 0 := rfl

private lemma edgeNetFlow_add (w : List SnakeStep) (g₁ g₂ : (snakeGraph w).edgeSet → ℤ)
    (u : snakeVertices w) :
    edgeNetFlow w (fun e ↦ g₁ e + g₂ e) u = edgeNetFlow w g₁ u + edgeNetFlow w g₂ u := by
  simp only [edgeNetFlow_eq, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hu : u ∈ e.1 <;> simp only [hu, ↓reduceIte] <;> [split_ifs <;> ring; rfl]

private lemma edgeNetFlow_smul (w : List SnakeStep) (c : ℤ) (g : (snakeGraph w).edgeSet → ℤ)
    (u : snakeVertices w) :
    edgeNetFlow w (fun e ↦ c * g e) u = c * edgeNetFlow w g u := by
  simp only [edgeNetFlow_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hu : u ∈ e.1 <;> simp only [hu, ↓reduceIte] <;> [split_ifs <;> ring; ring]

private lemma edgeNetFlow_sum_fin {ι : Type*} [Fintype ι] (w : List SnakeStep)
    (g : ι → (snakeGraph w).edgeSet → ℤ) (u : snakeVertices w) :
    edgeNetFlow w (fun e ↦ ∑ i : ι, g i e) u = ∑ i : ι, edgeNetFlow w (g i) u := by
  classical
  suffices h : ∀ s : Finset ι, edgeNetFlow w (fun e ↦ ∑ i ∈ s, g i e) u =
      ∑ i ∈ s, edgeNetFlow w (g i) u from h Finset.univ
  intro s; induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, edgeNetFlow_eq]
    exact Finset.sum_eq_zero fun e _ ↦ by
      by_cases hu : u ∈ e.1 <;> simp only [hu, ↓reduceIte]; split_ifs <;> rfl
  | insert a s ha ih => simp only [Finset.sum_insert ha]; rw [edgeNetFlow_add, ih]

private lemma neOutDeg_sub_neInDeg_eq (w : List SnakeStep) (f : (snakeGraph w).edgeSet → ℕ)
    (u : snakeVertices w) :
    (neOutDeg w f u : ℤ) - (neInDeg w f u : ℤ) = edgeNetFlow w (fun e ↦ (f e : ℤ)) u := by
  classical
  have hsum_inc : ∀ h : (e : Sym2 (snakeVertices w)) → e ∈ (snakeGraph w).edgeSet → ℤ,
      (∑ e : (snakeGraph w).incidenceSet u, h e.1 ((snakeGraph w).incidenceSet_subset u e.2)) =
        ∑ e : (snakeGraph w).edgeSet,
          if u ∈ (e : Sym2 (snakeVertices w)) then h e.1 e.2 else 0 := fun h ↦ by
    rw [← Finset.sum_filter]
    exact Finset.sum_bij
      (fun e _ ↦ (⟨e.1, (snakeGraph w).incidenceSet_subset u e.2⟩ : (snakeGraph w).edgeSet))
      (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2.2⟩)
      (fun _ _ _ _ heq ↦ Subtype.ext (congrArg (Subtype.val : (snakeGraph w).edgeSet → _) heq))
      (fun e he ↦ ⟨⟨e.1, e.2, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [neOutDeg, neInDeg, Nat.cast_sum, Nat.cast_sum]; simp_rw [Nat.cast_ite, Nat.cast_zero]
  rw [hsum_inc (fun e he ↦
      let v := otherEndpoint (snakeVertices w) e u
      if (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 < (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 then (f ⟨e, he⟩ : ℤ) else 0),
    hsum_inc (fun e he ↦
      let v := otherEndpoint (snakeVertices w) e u
      if (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 < (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 then (f ⟨e, he⟩ : ℤ) else 0),
    ← Finset.sum_sub_distrib, edgeNetFlow_eq]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hu : u ∈ (e : Sym2 (snakeVertices w))
  · simp only [hu, ↓reduceIte]; have hfe : (f ⟨e.1, e.2⟩ : ℤ) = (f e : ℤ) := rfl
    rw [hfe]; split_ifs <;> omega
  · simp [hu]

private lemma canonicalMixedDimerCover_dual_pushforward (w : List SnakeStep) (hw : 1 ≤ w.length)
    (e' : (snakeGraph (dualWord w)).edgeSet) :
    (canonicalMixedDimerCover w hw).mult ((snakeDualEdge w).symm e') =
      (canonicalMixedLatticePath (dualWord w) (by simpa using hw)).mult e' := by
  by_cases hmem : ∃ j : Fin (w.length + 2), snakeDualEdge w (canonicalDimerEdge w hw j) = e'
  · obtain ⟨j, rfl⟩ := hmem
    rw [(snakeDualEdge w).symm_apply_apply,
      canonicalMixedDimerCover_mult_canonicalDimerEdge w hw j,
      snakeDualEdge_canonicalDimerEdge w hw j,
      canonicalMixedLatticePath_mult_canonicalPathEdge]
  · have hnoD : ∀ j : Fin (w.length + 2),
        canonicalDimerEdge w hw j ≠ (snakeDualEdge w).symm e' := fun j hj ↦
      hmem ⟨j, (snakeDualEdge w).eq_symm_apply.mp hj⟩
    have hnoP : ∀ j' : Fin ((dualWord w).length + 2),
        canonicalPathEdge (dualWord w) (by simpa using hw) j' ≠ e' := by
      intro j' hj'
      let j : Fin (w.length + 2) := ⟨j'.val, by rw [← length_dualWord w]; exact j'.isLt⟩
      have heq := snakeDualEdge_canonicalDimerEdge w hw j
      rw [show (⟨j.val, by rw [length_dualWord]; exact j.isLt⟩ : Fin ((dualWord w).length + 2)) =
        j' from Fin.ext rfl] at heq
      exact hmem ⟨j, heq.trans hj'⟩
    rw [canonicalMixedDimerCover_mult_of_notMem w hw _ hnoD,
      canonicalMixedLatticePath_mult_of_notMem _ (by simpa using hw) e' hnoP]

end FlipDuality

section DimerPathDuality

/-- **Duality bijection**: edge duality `snakeDualEdge w` induces an explicit bijection between
mixed dimer covers of `snakeGraph w` with standard vertex weights and mixed lattice paths on the
dual snake graph `snakeGraph (dualWord w)`. -/
@[expose] noncomputable def mixedDimerToMixedLatticePathEquiv (w : List SnakeStep)
    (hw : 1 ≤ w.length) :
    (snakeGraph w).MixedDimerCover (snakeStandardLabeling w hw) ≃
      MixedLatticePath (dualWord w) (by simpa using hw) where
  toFun D :=
    { mult := fun e' ↦ D.mult ((snakeDualEdge w).symm e')
      isMixed := by
        let hw' : 1 ≤ (dualWord w).length := by simpa using hw
        let P₀ := canonicalMixedLatticePath (dualWord w) hw'
        rw [isMixedLatticePath_iff_flow]; intro u
        have hflowP₀ : edgeNetFlow (dualWord w) (fun e' ↦ (P₀.mult e' : ℤ)) u =
            canonicalFlowNet (dualWord w) hw' u := by
          rw [← neOutDeg_sub_neInDeg_eq]
          exact (isMixedLatticePath_iff_flow (dualWord w) hw' P₀.mult).mp P₀.isMixed u
        have hdecomp : (fun e' : (snakeGraph (dualWord w)).edgeSet ↦
              ((D.mult ((snakeDualEdge w).symm e') : ℕ) : ℤ)) =
            fun e' ↦ (P₀.mult e' : ℤ) + ∑ k : Fin ((dualWord w).length + 1),
              snakeTwistCoord w (snakeStandardLabeling w hw) false (canonicalMixedDimerCover w hw)
                D ⟨k.val, by rw [← length_dualWord w]; exact k.isLt⟩ *
                latticeFlipDelta (dualWord w) k e' := by
          ext e'
          have hm := mult_eq_add_sum_snakeTwistCoord w (snakeStandardLabeling w hw) false
            (canonicalMixedDimerCover w hw) D ((snakeDualEdge w).symm e')
          rw [canonicalMixedDimerCover_dual_pushforward w hw e'] at hm
          rw [hm]; congr 1
          exact Fintype.sum_equiv
            (Fin.castOrderIso (congrArg (· + 1) (length_dualWord w).symm)).toEquiv _ _ fun k ↦ by
              rw [bipartiteTwistDelta_false_eq_latticeFlipDelta_dual w k
                  ((snakeDualEdge w).symm e'), (snakeDualEdge w).apply_symm_apply]; rfl
        rw [neOutDeg_sub_neInDeg_eq, hdecomp, edgeNetFlow_add, edgeNetFlow_sum_fin,
          Finset.sum_eq_zero fun k _ ↦ by rw [edgeNetFlow_smul, netFlow_latticeFlipDelta, mul_zero],
          add_zero, hflowP₀] }
  invFun P :=
    { mult := fun e ↦ P.mult (snakeDualEdge w e)
      sum_incidence := fun v ↦ by
        let hw' : 1 ≤ (dualWord w).length := by simpa using hw
        let D₀ := canonicalMixedDimerCover w hw
        zify
        have hcast : ∀ inc : (snakeGraph w).incidenceSet v,
            ((P.mult (snakeDualEdge w ⟨inc.1,
              (snakeGraph w).incidenceSet_subset v inc.2⟩) : ℕ) : ℤ) =
            (D₀.mult ⟨inc.1, (snakeGraph w).incidenceSet_subset v inc.2⟩ : ℤ) +
              ∑ k : Fin (w.length + 1),
                mixedLatticeFlipCoord (dualWord w) hw' (canonicalMixedLatticePath (dualWord w) hw')
                  P ⟨k.val, by rw [length_dualWord]; exact k.isLt⟩ *
                  bipartiteTwistDelta w false k
                    ⟨inc.1, (snakeGraph w).incidenceSet_subset v inc.2⟩ := fun inc ↦ by
          let e : (snakeGraph w).edgeSet := ⟨inc.1, (snakeGraph w).incidenceSet_subset v inc.2⟩
          have hm := mixedLatticePath_mult_eq_add_sum (dualWord w) hw'
            (canonicalMixedLatticePath (dualWord w) hw') P (snakeDualEdge w e)
          have hcan := canonicalMixedDimerCover_dual_pushforward w hw (snakeDualEdge w e)
          rw [(snakeDualEdge w).symm_apply_apply] at hcan; rw [← hcan] at hm; rw [hm]; congr 1
          exact (Fintype.sum_equiv
            (Fin.castOrderIso (congrArg (· + 1) (length_dualWord w).symm)).toEquiv _ _ fun k ↦ by
              rw [bipartiteTwistDelta_false_eq_latticeFlipDelta_dual]; rfl).symm
        simp_rw [hcast, Finset.sum_add_distrib]
        have hD₀ : (∑ inc : (snakeGraph w).incidenceSet v,
            (D₀.mult ⟨inc.1, (snakeGraph w).incidenceSet_subset v inc.2⟩ : ℤ)) =
            (snakeStandardLabeling w hw v : ℤ) := by exact_mod_cast D₀.sum_incidence_eq v
        rw [hD₀, Finset.sum_comm, Finset.sum_eq_zero fun k _ ↦ by
          rw [← Finset.mul_sum, sum_bipartiteTwistDelta_incidence, mul_zero], add_zero] }
  left_inv _ := SimpleGraph.MixedDimerCover.ext_mult fun _ ↦ by
    dsimp; rw [(snakeDualEdge w).symm_apply_apply]
  right_inv _ := MixedLatticePath.ext_mult fun _ ↦ by
    dsimp; rw [(snakeDualEdge w).apply_symm_apply]

@[simp]
theorem mixedDimerToMixedLatticePathEquiv_apply_mult (w : List SnakeStep) (hw : 1 ≤ w.length)
    (D : (snakeGraph w).MixedDimerCover (snakeStandardLabeling w hw))
    (e' : (snakeGraph (dualWord w)).edgeSet) :
    (mixedDimerToMixedLatticePathEquiv w hw D).mult e' = D.mult ((snakeDualEdge w).symm e') :=
  rfl

@[simp]
theorem mixedDimerToMixedLatticePathEquiv_symm_apply_mult (w : List SnakeStep)
    (hw : 1 ≤ w.length) (P : MixedLatticePath (dualWord w) (by simpa using hw))
    (e : (snakeGraph w).edgeSet) :
    ((mixedDimerToMixedLatticePathEquiv w hw).symm P).mult e = P.mult (snakeDualEdge w e) :=
  rfl

private lemma mixedDimerToMixedLatticePathEquiv_step_iff (w : List SnakeStep) (hw : 1 ≤ w.length)
    (D₁ D₂ : (snakeGraph w).MixedDimerCover (snakeStandardLabeling w hw)) :
    snakeBipartiteFaceTwistStep w (snakeStandardLabeling w hw) false D₁ D₂ ↔
      mixedLatticePathFlipStep (dualWord w) (by simpa using hw)
        (mixedDimerToMixedLatticePathEquiv w hw D₁)
        (mixedDimerToMixedLatticePathEquiv w hw D₂) := by
  constructor
  · intro hstep
    obtain ⟨k, hk⟩ := (snakeBipartiteFaceTwistStep_iff w _ false D₁ D₂).mp hstep
    let k' : Fin ((dualWord w).length + 1) := ⟨k.val, by rw [length_dualWord]; exact k.isLt⟩
    have hcorr := snakeDualEdge_bipartiteTwist_correspondence w k
    have hmul : ∀ e', ((mixedDimerToMixedLatticePathEquiv w hw D₂).mult e' : ℤ) =
        ((mixedDimerToMixedLatticePathEquiv w hw D₁).mult e' : ℤ) +
          latticeFlipDelta (dualWord w) k' e' := fun e' ↦ by
      rw [mixedDimerToMixedLatticePathEquiv_apply_mult,
        mixedDimerToMixedLatticePathEquiv_apply_mult,
        bipartiteTwistDelta_of_step w _ false hk,
        bipartiteTwistDelta_false_eq_latticeFlipDelta_dual w k, (snakeDualEdge w).apply_symm_apply]
    by_cases hev : Even k.val
    · have hnot : ¬ Odd k.val := Nat.not_odd_iff_even.mpr hev
      simp only [Bool.false_xor, decide_eq_true_eq, hnot, ↓reduceIte] at hcorr
      simp only [snakeBipartiteFaceTwistAt_def, Bool.false_xor, decide_eq_true_eq, hnot,
        ↓reduceIte] at hk
      obtain ⟨hB, hT, _⟩ := hk
      refine ⟨k', ?_, ?_, hmul⟩
      · rw [mixedDimerToMixedLatticePathEquiv_apply_mult, ← hcorr.1.1,
          (snakeDualEdge w).symm_apply_apply]; exact hB
      · rw [mixedDimerToMixedLatticePathEquiv_apply_mult, ← hcorr.1.2,
          (snakeDualEdge w).symm_apply_apply]; exact hT
    · have hodd : Odd k.val := Nat.not_even_iff_odd.mp hev
      simp only [Bool.false_xor, decide_eq_true_eq, hodd, ↓reduceIte] at hcorr
      simp only [snakeBipartiteFaceTwistAt_def, Bool.false_xor, decide_eq_true_eq, hodd,
        ↓reduceIte] at hk
      obtain ⟨hL, hR, _⟩ := hk
      refine ⟨k', ?_, ?_, hmul⟩
      · rw [mixedDimerToMixedLatticePathEquiv_apply_mult, ← hcorr.1.1,
          (snakeDualEdge w).symm_apply_apply]; exact hL
      · rw [mixedDimerToMixedLatticePathEquiv_apply_mult, ← hcorr.1.2,
          (snakeDualEdge w).symm_apply_apply]; exact hR
  · rintro ⟨k', hB', hR', hΔ'⟩
    let k : Fin (w.length + 1) := ⟨k'.val, by rw [← length_dualWord w]; exact k'.isLt⟩
    have hcorr := snakeDualEdge_bipartiteTwist_correspondence w k
    have hk'eq : (⟨k.val, by rw [length_dualWord]; exact k.isLt⟩ :
        Fin ((dualWord w).length + 1)) = k' := Fin.ext rfl
    have hΔ : ∀ e : (snakeGraph w).edgeSet,
        (D₂.mult e : ℤ) = (D₁.mult e : ℤ) + bipartiteTwistDelta w false k e := fun e ↦ by
      have he' := hΔ' (snakeDualEdge w e)
      rwa [mixedDimerToMixedLatticePathEquiv_apply_mult,
        mixedDimerToMixedLatticePathEquiv_apply_mult, (snakeDualEdge w).symm_apply_apply,
        ← hk'eq, ← bipartiteTwistDelta_false_eq_latticeFlipDelta_dual w k e] at he'
    rw [snakeBipartiteFaceTwistStep_iff]; refine ⟨k, ?_⟩
    by_cases hev : Even k.val
    · have hnot : ¬ Odd k.val := Nat.not_odd_iff_even.mpr hev
      simp only [Bool.false_xor, decide_eq_true_eq, hnot, ↓reduceIte] at hcorr
      have hB : 1 ≤ D₁.mult ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩ := by
        simpa only [mixedDimerToMixedLatticePathEquiv_apply_mult, ← hk'eq, ← hcorr.1.1,
          (snakeDualEdge w).symm_apply_apply] using hB'
      have hT : 1 ≤ D₁.mult ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩ := by
        simpa only [mixedDimerToMixedLatticePathEquiv_apply_mult, ← hk'eq, ← hcorr.1.2,
          (snakeDualEdge w).symm_apply_apply] using hR'
      let D' := snakeReverseFaceTwist w (snakeStandardLabeling w hw) k D₁ hB hT
      have hstep' : snakeBipartiteFaceTwistAt w (snakeStandardLabeling w hw) false k D₁ D' := by
        rw [snakeBipartiteFaceTwistAt_def]
        simp only [Bool.false_xor, decide_eq_true_eq, hnot, ↓reduceIte]; exact ⟨hB, hT, rfl⟩
      have hEq : D₂ = D' := SimpleGraph.MixedDimerCover.ext_mult fun e ↦ by
        have h1 := hΔ e; have h2 := bipartiteTwistDelta_of_step w _ false hstep' e; omega
      exact hEq ▸ hstep'
    · have hodd : Odd k.val := Nat.not_even_iff_odd.mp hev
      simp only [Bool.false_xor, decide_eq_true_eq, hodd, ↓reduceIte] at hcorr
      have hL : 1 ≤ D₁.mult ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩ := by
        simpa only [mixedDimerToMixedLatticePathEquiv_apply_mult, ← hk'eq, ← hcorr.1.1,
          (snakeDualEdge w).symm_apply_apply] using hB'
      have hR : 1 ≤ D₁.mult ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩ := by
        simpa only [mixedDimerToMixedLatticePathEquiv_apply_mult, ← hk'eq, ← hcorr.1.2,
          (snakeDualEdge w).symm_apply_apply] using hR'
      let D' := snakeFaceTwist w (snakeStandardLabeling w hw) k D₁ hL hR
      have hstep' : snakeBipartiteFaceTwistAt w (snakeStandardLabeling w hw) false k D₁ D' := by
        rw [snakeBipartiteFaceTwistAt_def]
        simp only [Bool.false_xor, decide_eq_true_eq, hodd, ↓reduceIte]; exact ⟨hL, hR, rfl⟩
      have hEq : D₂ = D' := SimpleGraph.MixedDimerCover.ext_mult fun e ↦ by
        have h1 := hΔ e; have h2 := bipartiteTwistDelta_of_step w _ false hstep' e; omega
      exact hEq ▸ hstep'

/-- **Duality poset isomorphism**: `mixedDimerToMixedLatticePathEquiv` induces a poset isomorphism
between `SnakeBipartiteDimerPoset w (snakeStandardLabeling w hw) false` and
`MixedLatticePath (dualWord w) hw'`. -/
@[expose] noncomputable def mixedDimerToMixedLatticePathOrderIso (w : List SnakeStep)
    (hw : 1 ≤ w.length) :
    SnakeBipartiteDimerPoset w (snakeStandardLabeling w hw) false ≃o
      MixedLatticePath (dualWord w) (by simpa using hw) where
  toEquiv := (SnakeBipartiteDimerPoset.equiv w (snakeStandardLabeling w hw) false).trans
    (mixedDimerToMixedLatticePathEquiv w hw)
  map_rel_iff' {x y} := by
    let φ := mixedDimerToMixedLatticePathEquiv w hw
    change φ x.cover ≤ φ y.cover ↔ x ≤ y
    rw [MixedLatticePath.le_iff, mixedLatticePathLE_def,
      SnakeBipartiteDimerPoset.le_iff, snakeBipartiteFaceTwistLE_def]
    refine ⟨fun h ↦ ?_, fun h ↦ Relation.ReflTransGen.lift φ
      (fun _ _ hbc ↦ (mixedDimerToMixedLatticePathEquiv_step_iff w hw _ _).mp hbc) _ _ h⟩
    simpa only [Function.onFun, Equiv.symm_apply_apply] using Relation.ReflTransGen.lift φ.symm
      (fun b c hbc ↦ (mixedDimerToMixedLatticePathEquiv_step_iff w hw _ _).mpr (by
        rwa [Equiv.apply_symm_apply φ b, Equiv.apply_symm_apply φ c])) _ _ h

@[simp]
theorem mixedDimerToMixedLatticePathOrderIso_apply_mult (w : List SnakeStep) (hw : 1 ≤ w.length)
    (x : SnakeBipartiteDimerPoset w (snakeStandardLabeling w hw) false)
    (e' : (snakeGraph (dualWord w)).edgeSet) :
    (mixedDimerToMixedLatticePathOrderIso w hw x).mult e' =
      x.cover.mult ((snakeDualEdge w).symm e') := rfl

end DimerPathDuality

section DistributiveLatticeAndPrefixEmbedding

private def snakeVertexDualDual (w : List SnakeStep) :
    snakeVertices (dualWord (dualWord w)) ≃ snakeVertices w where
  toFun v := ⟨v.1, by simpa only [dualWord_dualWord w] using v.2⟩
  invFun v := ⟨v.1, by simpa only [dualWord_dualWord w] using v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def snakeEdgeDualDual (w : List SnakeStep) :
    (snakeGraph (dualWord (dualWord w))).edgeSet ≃ (snakeGraph w).edgeSet where
  toFun e := ⟨e.1.map (snakeVertexDualDual w), by
    rcases e with ⟨x, hx⟩; revert hx; induction x using Sym2.ind with
    | _ a b =>
      intro hx; rw [SimpleGraph.mem_edgeSet, snakeGraph_adj] at hx
      rw [Sym2.map_mk, SimpleGraph.mem_edgeSet, snakeGraph_adj]; exact hx⟩
  invFun e := ⟨e.1.map (snakeVertexDualDual w).symm, by
    rcases e with ⟨x, hx⟩; revert hx; induction x using Sym2.ind with
    | _ a b =>
      intro hx; rw [SimpleGraph.mem_edgeSet, snakeGraph_adj] at hx
      rw [Sym2.map_mk, SimpleGraph.mem_edgeSet, snakeGraph_adj]; exact hx⟩
  left_inv e := by
    rcases e with ⟨x, hx⟩; apply Subtype.ext; revert hx; induction x using Sym2.ind with
    | _ a b => intro _; simp [Sym2.map_mk]
  right_inv e := by
    rcases e with ⟨x, hx⟩; apply Subtype.ext; revert hx; induction x using Sym2.ind with
    | _ a b => intro _; simp [Sym2.map_mk]

private lemma snakeEdgeDualDual_map_val (w : List SnakeStep)
    (e : (snakeGraph (dualWord (dualWord w))).edgeSet) :
    ((snakeEdgeDualDual w e : (snakeGraph w).edgeSet) : Sym2 (snakeVertices w)).map Subtype.val =
      (e : Sym2 (snakeVertices (dualWord (dualWord w)))).map Subtype.val := by
  rcases e with ⟨x, hx⟩; revert hx; induction x using Sym2.ind with
  | _ a b => intro _; simp only [snakeEdgeDualDual, Equiv.coe_fn_mk, Sym2.map_mk]; rfl

private lemma isMixed_transport {u v : List SnakeStep} {hu : 1 ≤ u.length} {hv : 1 ≤ v.length}
    (h : u = v) (Q : MixedLatticePath u hu) (eqE : (snakeGraph v).edgeSet ≃ (snakeGraph u).edgeSet)
    (heq : ∀ e, ((eqE e : (snakeGraph u).edgeSet) : Sym2 (snakeVertices u)).map Subtype.val =
      (e : Sym2 (snakeVertices v)).map Subtype.val) :
    IsMixedLatticePath v hv (fun e ↦ Q.mult (eqE e)) := by
  subst h
  have heq' : ∀ e, eqE e = e := fun e ↦
    Subtype.ext (Sym2.map.injective Subtype.val_injective (heq e))
  simpa [heq'] using Q.isMixed

private def dualWordTransportEquiv (w : List SnakeStep) (hw : 1 ≤ w.length) :
    MixedLatticePath (dualWord (dualWord w)) (by simpa using hw) ≃o MixedLatticePath w hw where
  toFun P :=
    { mult := fun e ↦ P.mult ((snakeEdgeDualDual w).symm e)
      isMixed := isMixed_transport (dualWord_dualWord w) P (snakeEdgeDualDual w).symm fun e ↦ by
        have h := snakeEdgeDualDual_map_val w ((snakeEdgeDualDual w).symm e)
        rw [(snakeEdgeDualDual w).apply_symm_apply] at h; exact h.symm }
  invFun P :=
    { mult := fun e ↦ P.mult (snakeEdgeDualDual w e)
      isMixed := isMixed_transport (dualWord_dualWord w).symm P (snakeEdgeDualDual w)
        (snakeEdgeDualDual_map_val w) }
  left_inv P := MixedLatticePath.ext_mult fun e ↦ by
    dsimp; rw [(snakeEdgeDualDual w).symm_apply_apply]
  right_inv P := MixedLatticePath.ext_mult fun e ↦ by
    dsimp; rw [(snakeEdgeDualDual w).apply_symm_apply]
  map_rel_iff' {P₁ P₂} := by
    have hcast : ∀ (u : List SnakeStep) (hu : 1 ≤ u.length) (h : u = w)
        (Q₁ Q₂ : MixedLatticePath u hu) (eqE : (snakeGraph w).edgeSet ≃ (snakeGraph u).edgeSet)
        (heq : ∀ e, ((eqE e : (snakeGraph u).edgeSet) : Sym2 (snakeVertices u)).map Subtype.val =
          (e : Sym2 (snakeVertices w)).map Subtype.val)
        (hm₁ : IsMixedLatticePath w hw fun e ↦ Q₁.mult (eqE e))
        (hm₂ : IsMixedLatticePath w hw fun e ↦ Q₂.mult (eqE e)),
        ({ mult := fun e ↦ Q₁.mult (eqE e), isMixed := hm₁ } : MixedLatticePath w hw) ≤
        { mult := fun e ↦ Q₂.mult (eqE e), isMixed := hm₂ } ↔ Q₁ ≤ Q₂ := by
      rintro u hu rfl Q₁ Q₂ eqE heq hm₁ hm₂
      have heq' : ∀ e, eqE e = e := fun e ↦
        Subtype.ext (Sym2.map.injective Subtype.val_injective (heq e))
      rw [show ({ mult := fun e ↦ Q₁.mult (eqE e), isMixed := hm₁ } : MixedLatticePath u hu) = Q₁
            from MixedLatticePath.ext_mult fun e ↦ by dsimp only; rw [heq'],
          show ({ mult := fun e ↦ Q₂.mult (eqE e), isMixed := hm₂ } : MixedLatticePath u hu) = Q₂
            from MixedLatticePath.ext_mult fun e ↦ by dsimp only; rw [heq']]
    exact hcast (dualWord (dualWord w)) (by simpa using hw) (dualWord_dualWord w) P₁ P₂
      (snakeEdgeDualDual w).symm (fun e ↦ by
        have h := snakeEdgeDualDual_map_val w ((snakeEdgeDualDual w).symm e)
        rw [(snakeEdgeDualDual w).apply_symm_apply] at h; exact h.symm) _ _

/-- Order isomorphism identifying `MixedLatticePath w hw` with the bipartite dimer poset on
`dualWord w` under standard labeling. -/
noncomputable def mixedLatticePathOrderIsoDualDimer (w : List SnakeStep)
    (hw : 1 ≤ w.length) :
    MixedLatticePath w hw ≃o
      SnakeBipartiteDimerPoset (dualWord w) (snakeStandardLabeling (dualWord w) (by simpa using hw))
        false :=
  (dualWordTransportEquiv w hw).symm.trans
    (mixedDimerToMixedLatticePathOrderIso (dualWord w) (by simpa using hw)).symm

private lemma mixedLatticeFlipCoord_orderIsoDualDimer (w : List SnakeStep) (hw : 1 ≤ w.length)
    (P₀ P : MixedLatticePath w hw) (k' : Fin ((dualWord w).length + 1)) :
    snakeTwistCoord (dualWord w) (snakeStandardLabeling (dualWord w) (by simpa using hw)) false
      (SnakeBipartiteDimerPoset.cover (mixedLatticePathOrderIsoDualDimer w hw P₀))
      (SnakeBipartiteDimerPoset.cover (mixedLatticePathOrderIsoDualDimer w hw P)) k' =
    mixedLatticeFlipCoord w hw P₀ P ⟨k'.val, by rw [← length_dualWord w]; exact k'.isLt⟩ := by
  let hw' : 1 ≤ (dualWord w).length := by simpa using hw
  let φ := mixedDimerToMixedLatticePathEquiv (dualWord w) hw'
  let τ := dualWordTransportEquiv w hw
  let toD : MixedLatticePath w hw →
      (snakeGraph (dualWord w)).MixedDimerCover (snakeStandardLabeling (dualWord w) hw') :=
    fun Q ↦ φ.symm (τ.symm Q)
  have hcover : ∀ Q,
      SnakeBipartiteDimerPoset.cover (mixedLatticePathOrderIsoDualDimer w hw Q) = toD Q :=
    fun _ ↦ rfl
  rw [hcover P₀, hcover P]
  let k : Fin (w.length + 1) := ⟨k'.val, by rw [← length_dualWord w]; exact k'.isLt⟩
  have hdiff : ∀ e' : (snakeGraph (dualWord w)).edgeSet,
      ((toD P).mult e' : ℤ) - ((toD P₀).mult e' : ℤ) =
      ∑ j : Fin (w.length + 1),
        mixedLatticeFlipCoord w hw P₀ P j *
          bipartiteTwistDelta (dualWord w) false
            ⟨j.val, by rw [length_dualWord]; exact j.isLt⟩ e' := by
    intro e'
    let e'' : (snakeGraph (dualWord (dualWord w))).edgeSet := snakeDualEdge (dualWord w) e'
    let e : (snakeGraph w).edgeSet := snakeEdgeDualDual w e''
    have hcast : ∀ R : MixedLatticePath w hw, (toD R).mult e' = R.mult e := fun R ↦ by
      change (φ.symm (τ.symm R)).mult e' = R.mult e
      rw [mixedDimerToMixedLatticePathEquiv_symm_apply_mult]; rfl
    rw [hcast P, hcast P₀, mixedLatticePath_mult_eq_add_sum w hw P₀ P e]
    rw [show (P₀.mult e : ℤ) + (∑ j : Fin (w.length + 1),
        mixedLatticeFlipCoord w hw P₀ P j * latticeFlipDelta w j e) - (P₀.mult e : ℤ) =
        ∑ j : Fin (w.length + 1),
          mixedLatticeFlipCoord w hw P₀ P j * latticeFlipDelta w j e from by ring]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    rw [bipartiteTwistDelta_false_eq_latticeFlipDelta_dual (dualWord w)
      ⟨j.val, by rw [length_dualWord]; exact j.isLt⟩ e']
    have hld : ∀ (u : List SnakeStep) (h : dualWord (dualWord w) = u)
        (j' : Fin ((dualWord (dualWord w)).length + 1)) (j₀ : Fin (u.length + 1))
        (hj : j'.val = j₀.val) (x' : (snakeGraph (dualWord (dualWord w))).edgeSet)
        (x₀ : (snakeGraph u).edgeSet)
        (hx : (x₀ : Sym2 (snakeVertices u)).map Subtype.val =
          (x' : Sym2 (snakeVertices (dualWord (dualWord w)))).map Subtype.val),
        latticeFlipDelta (dualWord (dualWord w)) j' x' = latticeFlipDelta u j₀ x₀ := by
      rintro u rfl j' j₀ hj x' x₀ hx
      obtain rfl : j' = j₀ := Fin.ext hj
      obtain rfl : x' = x₀ := Subtype.ext (Sym2.map.injective Subtype.val_injective hx.symm)
      rfl
    refine (hld w (dualWord_dualWord w) _ j ?_ e'' e (snakeEdgeDualDual_map_val w e'')).symm
    rfl
  rw [snakeTwistCoord_def, hdiff (tileBoundaryProbeEdge (dualWord w) k')]
  have hsum : (∑ j : Fin (w.length + 1), mixedLatticeFlipCoord w hw P₀ P j *
      bipartiteTwistDelta (dualWord w) false
        ⟨j.val, by rw [length_dualWord]; exact j.isLt⟩ (tileBoundaryProbeEdge (dualWord w) k')) =
      mixedLatticeFlipCoord w hw P₀ P k *
        bipartiteTwistDelta (dualWord w) false k' (tileBoundaryProbeEdge (dualWord w) k') := by
    rw [Finset.sum_eq_single k]
    · intro j _ hjk
      have hne : (⟨j.val, by rw [length_dualWord]; exact j.isLt⟩ :
          Fin ((dualWord w).length + 1)) ≠ k' := fun heq ↦
        hjk (Fin.ext (by have := congrArg Fin.val heq; simpa using this))
      rw [bipartiteTwistDelta_tileBoundaryProbeEdge_of_ne (dualWord w) false hne, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ k)).elim
  rw [hsum, show (⟨k'.val, by rw [← length_dualWord w]; exact k'.isLt⟩ : Fin (w.length + 1)) = k
    from Fin.ext rfl]
  have hsq := bipartiteTwistDelta_tileBoundaryProbeEdge_sq (dualWord w) false k'
  have hmul : ∀ a b : ℤ, a * a = 1 → a * (b * a) = b := fun a b ha ↦ by
    calc a * (b * a) = (a * a) * b := by ring
      _ = b := by rw [ha, one_mul]
  exact hmul _ _ hsq

/-- Coordinate characterization of `MixedLatticePath` order relative to a base path `P₀`. -/
theorem mixedLatticePathLE_iff_coord_le (w : List SnakeStep) (hw : 1 ≤ w.length)
    (P₀ P₁ P₂ : MixedLatticePath w hw) :
    P₁ ≤ P₂ ↔ ∀ k : Fin (w.length + 1),
      mixedLatticeFlipCoord w hw P₀ P₁ k ≤ mixedLatticeFlipCoord w hw P₀ P₂ k := by
  have hle : P₁ ≤ P₂ ↔
      mixedLatticePathOrderIsoDualDimer w hw P₁ ≤ mixedLatticePathOrderIsoDualDimer w hw P₂ :=
    (OrderIso.le_iff_le (mixedLatticePathOrderIsoDualDimer w hw)).symm
  rw [hle, SnakeBipartiteDimerPoset.le_iff_coord_le
    (SnakeBipartiteDimerPoset.cover (mixedLatticePathOrderIsoDualDimer w hw P₀))]
  constructor
  · intro h k
    have hk := h ⟨k.val, by rw [length_dualWord]; exact k.isLt⟩
    rwa [mixedLatticeFlipCoord_orderIsoDualDimer, mixedLatticeFlipCoord_orderIsoDualDimer] at hk
  · intro h k'
    rw [mixedLatticeFlipCoord_orderIsoDualDimer, mixedLatticeFlipCoord_orderIsoDualDimer]
    exact h ⟨k'.val, by rw [← length_dualWord w]; exact k'.isLt⟩

/-- Distributive lattice structure on `MixedLatticePath w hw` transferred along duality. -/
noncomputable instance MixedLatticePath.instDistribLattice (w : List SnakeStep)
    (hw : 1 ≤ w.length) : DistribLattice (MixedLatticePath w hw) :=
  let e := mixedLatticePathOrderIsoDualDimer w hw
  { sup := fun P₁ P₂ ↦ e.symm (e P₁ ⊔ e P₂)
    inf := fun P₁ P₂ ↦ e.symm (e P₁ ⊓ e P₂)
    le_sup_left := fun _ _ ↦ (e.le_iff_le).mp (by simp [le_sup_left])
    le_sup_right := fun _ _ ↦ (e.le_iff_le).mp (by simp [le_sup_right])
    sup_le := fun _ _ _ h₁ h₂ ↦ (e.le_iff_le).mp (by simp [sup_le (e.le_iff_le.mpr h₁)
      (e.le_iff_le.mpr h₂)])
    inf_le_left := fun _ _ ↦ (e.le_iff_le).mp (by simp [inf_le_left])
    inf_le_right := fun _ _ ↦ (e.le_iff_le).mp (by simp [inf_le_right])
    le_inf := fun _ _ _ h₁ h₂ ↦ (e.le_iff_le).mp (by simp [le_inf (e.le_iff_le.mpr h₁)
      (e.le_iff_le.mpr h₂)])
    le_sup_inf := fun _ _ _ ↦ (e.le_iff_le).mp (by simp [le_sup_inf]) }

/-- Join in `MixedLatticePath w hw` takes the pointwise maximum of flip coordinates. -/
@[simp]
theorem mixedLatticeFlipCoord_sup (w : List SnakeStep) (hw : 1 ≤ w.length)
    (P₀ P₁ P₂ : MixedLatticePath w hw) (k : Fin (w.length + 1)) :
    mixedLatticeFlipCoord w hw P₀ (P₁ ⊔ P₂) k =
      max (mixedLatticeFlipCoord w hw P₀ P₁ k) (mixedLatticeFlipCoord w hw P₀ P₂ k) := by
  let k' : Fin ((dualWord w).length + 1) := ⟨k.val, by rw [length_dualWord]; exact k.isLt⟩
  rw [← mixedLatticeFlipCoord_orderIsoDualDimer w hw P₀ (P₁ ⊔ P₂) k',
    show mixedLatticePathOrderIsoDualDimer w hw (P₁ ⊔ P₂) = _ from
      (mixedLatticePathOrderIsoDualDimer w hw).apply_symm_apply _,
    SnakeBipartiteDimerPoset.sup_cover, snakeTwistCoord_supCover,
    mixedLatticeFlipCoord_orderIsoDualDimer w hw P₀ P₁ k',
    mixedLatticeFlipCoord_orderIsoDualDimer w hw P₀ P₂ k']

/-- Meet in `MixedLatticePath w hw` takes the pointwise minimum of flip coordinates. -/
@[simp]
theorem mixedLatticeFlipCoord_inf (w : List SnakeStep) (hw : 1 ≤ w.length)
    (P₀ P₁ P₂ : MixedLatticePath w hw) (k : Fin (w.length + 1)) :
    mixedLatticeFlipCoord w hw P₀ (P₁ ⊓ P₂) k =
      min (mixedLatticeFlipCoord w hw P₀ P₁ k) (mixedLatticeFlipCoord w hw P₀ P₂ k) := by
  let k' : Fin ((dualWord w).length + 1) := ⟨k.val, by rw [length_dualWord]; exact k.isLt⟩
  rw [← mixedLatticeFlipCoord_orderIsoDualDimer w hw P₀ (P₁ ⊓ P₂) k',
    show mixedLatticePathOrderIsoDualDimer w hw (P₁ ⊓ P₂) = _ from
      (mixedLatticePathOrderIsoDualDimer w hw).apply_symm_apply _,
    SnakeBipartiteDimerPoset.inf_cover, snakeTwistCoord_infCover,
    mixedLatticeFlipCoord_orderIsoDualDimer w hw P₀ P₁ k',
    mixedLatticeFlipCoord_orderIsoDualDimer w hw P₀ P₂ k']

private lemma fullPath_len_eq (w : List SnakeStep)
    (q : SnakeNEPath w (snakeTileBL w 0) (snakeTileTR w (Fin.last w.length))) :
    q.len = w.length + 2 := by
  have hlen := q.len_eq; have h0 := fst_add_snd_snakeTileOrigin w (Fin.last w.length)
  rw [Fin.val_last] at h0; rw [snakeTileTR_val, snakeTileBL_val, snakeTileOrigin_zero] at hlen
  exact Int.ofNat.inj (by change (q.len : ℤ) = (w.length : ℤ) + 2; omega)

/-- **Canonical-prefix extension**: every `MixedLatticePath w hw` embeds into a
`(w.length + 2)`-tuple of full NE paths from `snakeTileBL w 0` to
`snakeTileTR w (Fin.last w.length)` whose `i`-th component agrees with the canonical path for the
first `w.length + 1 - i` steps and whose edge multiplicities sum to `P.mult` plus the canonical
prefix contribution. -/
theorem exists_canonicalPrefixTuple_of_mixedLatticePath (w : List SnakeStep) (hw : 1 ≤ w.length)
    (P : MixedLatticePath w hw) :
    ∃ Q : Fin (w.length + 2) →
        SnakeNEPath w (snakeTileBL w 0) (snakeTileTR w (Fin.last w.length)),
      (∀ (i : Fin (w.length + 2)) (s : ℕ) (hs : s ≤ w.length + 1 - i.val),
        (Q i).verts ⟨s, by rw [fullPath_len_eq]; have := i.isLt; omega⟩ =
          canonicalPathVertex w hw ⟨s, by have := i.isLt; omega⟩) ∧
      (∀ e : (snakeGraph w).edgeSet,
        (∑ i : Fin (w.length + 2), (Q i).edgeMult e) =
          P.mult e + ∑ i : Fin (w.length + 2),
            (canonicalPrefixNEPath w hw ⟨w.length + 1 - i.val, by omega⟩).edgeMult e) := by
  obtain ⟨L, hL⟩ := P.isMixed
  refine ⟨fun i ↦ (canonicalPrefixNEPath w hw ⟨w.length + 1 - i.val, by omega⟩).append (L i),
    fun i s hs ↦ ?_, fun e ↦ ?_⟩
  · let p := canonicalPrefixNEPath w hw ⟨w.length + 1 - i.val, by omega⟩
    have hplen : p.len = w.length + 1 - i.val := rfl
    have happ := SnakeNEPath.append_verts_of_le p (L i) (show s ≤ p.len from hs)
    have hidx : (⟨s, by rw [fullPath_len_eq]; have := i.isLt; omega⟩ :
        Fin ((p.append (L i)).len + 1)) =
        ⟨s, by rw [SnakeNEPath.append_len, hplen]; omega⟩ := Fin.ext rfl
    exact (congrArg (p.append (L i)).verts hidx).trans happ
  · simp_rw [SnakeNEPath.append_edgeMult, Finset.sum_add_distrib, ← hL e, add_comm]

end DistributiveLatticeAndPrefixEmbedding

section StraightDecomposition

/-- Single-path height order on full NE paths of `snakeGraph w`: `p ≤ q` iff at every step index
`s`, `p` lies weakly below `q` (`(p.verts s).2 ≤ (q.verts s).2`). -/
@[expose] def SnakeNEPath.HeightLE {w : List SnakeStep}
    (p q : SnakeNEPath w (snakeTileBL w 0) (snakeTileTR w (Fin.last w.length))) : Prop :=
  ∀ (s : ℕ) (hs₁ : s < p.len + 1) (hs₂ : s < q.len + 1),
    (p.verts ⟨s, hs₁⟩ : ℤ × ℤ).2 ≤ (q.verts ⟨s, hs₂⟩ : ℤ × ℤ).2

private lemma straightSnake_vertex_mem {n : ℕ} {p : ℤ × ℤ} (h0 : 0 ≤ p.1) (h1 : p.1 ≤ n + 1)
    (hy : p.2 = 0 ∨ p.2 = 1) : p ∈ snakeVertices (straightSnakeWord n) := by
  rw [← straightSnakeVertices_succ_eq_snakeVertices, mem_straightSnakeVertices]
  exact ⟨h0, by omega, hy⟩

private lemma straightSnake_vertex_bounds (n : ℕ) (v : snakeVertices (straightSnakeWord n)) :
    0 ≤ (v : ℤ × ℤ).1 ∧ (v : ℤ × ℤ).1 ≤ n + 1 ∧ ((v : ℤ × ℤ).2 = 0 ∨ (v : ℤ × ℤ).2 = 1) := by
  have hv_mem : (v : ℤ × ℤ) ∈ straightSnakeVertices (n + 1) := by
    rw [straightSnakeVertices_succ_eq_snakeVertices]; exact v.2
  have hv := mem_straightSnakeVertices.mp hv_mem
  exact ⟨hv.1, by omega, hv.2.2⟩

private lemma straightSnake_canonicalPathVertex (n : ℕ)
    (hn : 1 ≤ (straightSnakeWord n).length) (j : Fin ((straightSnakeWord n).length + 3)) :
    (canonicalPathVertex (straightSnakeWord n) hn j : ℤ × ℤ) =
      if j.val ≤ n + 1 then ((j.val : ℤ), 0) else ((n + 1 : ℤ), 1) := by
  have hlen : (straightSnakeWord n).length = n := length_straightSnakeWord n
  have hlast : lastTileStep (straightSnakeWord n) hn = .right := by
    rw [lastTileStep_def]; split_ifs with h2
    · exact getElem_straightSnakeWord n _ (by rw [hlen]; omega)
    · rfl
  rw [canonicalPathVertex_def]
  by_cases hj0 : j.val ≤ (straightSnakeWord n).length
  · rw [dite_eq_left hj0, snakeTileBL_val, snakeTileOrigin_straightSnakeWord,
      ite_eq_left (by omega)]
  · by_cases hj1 : j.val = (straightSnakeWord n).length + 1
    · rw [dite_eq_right hj0, ite_eq_left hj1, ite_eq_left hlast, snakeTileBR_val,
        snakeTileOrigin_straightSnakeWord, ite_eq_left (by omega)]
      simp [hlen, hj1]
    · have hj_last : j.val = n + 2 := by have := j.isLt; omega
      rw [dite_eq_right hj0, ite_eq_right hj1, snakeTileTR_val, snakeTileOrigin_straightSnakeWord,
        ite_eq_right (by omega)]
      simp [hlen]

private def straightCornerXY (k s : ℕ) : ℤ × ℤ :=
  if s ≤ k then ((s : ℤ), 0) else ((s : ℤ) - 1, 1)

private def straightCornerPath (n k : ℕ) (hk : k ≤ n + 1) :
    SnakeNEPath (straightSnakeWord n) (snakeTileBL (straightSnakeWord n) 0)
      (snakeTileTR (straightSnakeWord n) (Fin.last (straightSnakeWord n).length)) where
  len := n + 2
  verts s :=
    ⟨straightCornerXY k s.val,
      straightSnake_vertex_mem (by dsimp [straightCornerXY]; split_ifs <;> omega)
        (by dsimp [straightCornerXY]; split_ifs <;> omega)
        (by dsimp [straightCornerXY]; split_ifs <;> simp)⟩
  start_eq := by
    apply Subtype.ext; simp only [straightCornerXY, Fin.val_zero, Nat.zero_le, ↓reduceIte,
      CharP.cast_eq_zero, snakeTileBL_val, snakeTileOrigin_straightSnakeWord]
  end_eq := by
    apply Subtype.ext
    have hnot : ¬ n + 2 ≤ k := by omega
    simp only [straightCornerXY, Fin.val_last, hnot, ↓reduceIte, snakeTileTR_val,
      snakeTileOrigin_straightSnakeWord, length_straightSnakeWord]
    exact Prod.ext (by simp; omega) (by simp)
  step_ne s := by
    dsimp only [straightCornerXY, Fin.val_succ, Fin.val_castSucc]
    by_cases h1 : s.val + 1 ≤ k
    · left; simp [h1, show s.val ≤ k by omega]
    · by_cases h0 : s.val ≤ k
      · right; simp only [h1, h0, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        exact ⟨by omega, by omega⟩
      · left; simp only [h1, h0, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        exact ⟨by omega, trivial⟩

private lemma straightCornerPath_verts (n k : ℕ) (hk : k ≤ n + 1) (s : Fin (n + 3)) :
    ((straightCornerPath n k hk).verts s : ℤ × ℤ) =
      if s.val ≤ k then ((s.val : ℤ), 0) else ((s.val : ℤ) - 1, 1) := rfl

private lemma straightCornerPath_heightLE_iff (n k₁ k₂ : ℕ) (hk₁ : k₁ ≤ n + 1)
    (hk₂ : k₂ ≤ n + 1) :
    SnakeNEPath.HeightLE (straightCornerPath n k₁ hk₁) (straightCornerPath n k₂ hk₂) ↔
      k₂ ≤ k₁ := by
  have hvt : ∀ (k : ℕ) (hk : k ≤ n + 1) (s : ℕ) (hs : s < (straightCornerPath n k hk).len + 1),
      ((straightCornerPath n k hk).verts ⟨s, hs⟩ : ℤ × ℤ).2 = if s ≤ k then 0 else 1 := by
    intro k hk s hs
    change (if s ≤ k then ((s : ℤ), 0) else ((s : ℤ) - 1, 1)).2 = if s ≤ k then 0 else 1
    split_ifs <;> rfl
  constructor
  · intro h
    by_contra hlt; have hk12 : k₁ + 1 ≤ k₂ := by omega
    have hle := h (k₁ + 1) (by change k₁ + 1 < n + 3; omega) (by change k₁ + 1 < n + 3; omega)
    rw [hvt k₁ hk₁ (k₁ + 1) _, hvt k₂ hk₂ (k₁ + 1) _] at hle
    simp only [show ¬ k₁ + 1 ≤ k₁ by omega, hk12, ↓reduceIte] at hle; omega
  · intro hle s hs₁ hs₂
    rw [hvt k₁ hk₁ s hs₁, hvt k₂ hk₂ s hs₂]; split_ifs <;> omega

private lemma straightCornerPath_edgeMult_eq (n k : ℕ) (hk : k ≤ n + 1)
    (e : (snakeGraph (straightSnakeWord n)).edgeSet) :
    (straightCornerPath n k hk).edgeMult e =
      if ∃ s : Fin (n + 2),
          (e : Sym2 (snakeVertices (straightSnakeWord n))).map Subtype.val =
            s(((straightCornerPath n k hk).verts s.castSucc : ℤ × ℤ),
              ((straightCornerPath n k hk).verts s.succ : ℤ × ℤ)) then 1 else 0 := by
  by_cases hex : ∃ s : Fin (n + 2),
      (e : Sym2 (snakeVertices (straightSnakeWord n))).map Subtype.val =
        s(((straightCornerPath n k hk).verts s.castSucc : ℤ × ℤ),
          ((straightCornerPath n k hk).verts s.succ : ℤ × ℤ))
  · rw [ite_eq_left hex, SnakeNEPath.edgeMult_eq_one_iff]
    obtain ⟨s, hs⟩ := hex
    refine ⟨s, Subtype.ext (Sym2.map.injective Subtype.val_injective ?_)⟩
    change ((straightCornerPath n k hk).stepEdge ⟨s.val, by change s.val < n + 2; exact s.isLt⟩ :
      Sym2 (snakeVertices (straightSnakeWord n))).map Subtype.val = _
    rw [SnakeNEPath.stepEdge_def, Sym2.map_mk]; exact hs.symm
  · rw [ite_eq_right hex, SnakeNEPath.edgeMult_eq_zero_iff]
    intro s hs; apply hex; refine ⟨⟨s.val, s.isLt⟩, ?_⟩
    rw [← hs, SnakeNEPath.stepEdge_def, Sym2.map_mk]; rfl

private def straightVertEdge (n : ℕ) (c : Fin (n + 2)) :
    (snakeGraph (straightSnakeWord n)).edgeSet :=
  ⟨s(⟨((c.val : ℤ), 0), straightSnake_vertex_mem (by omega) (by omega) (Or.inl rfl)⟩,
     ⟨((c.val : ℤ), 1), straightSnake_vertex_mem (by omega) (by omega) (Or.inr rfl)⟩),
    by rw [SimpleGraph.mem_edgeSet, snakeGraph_adj, gridGraphZ2_adj]; simp⟩

private def straightBotEdge (n : ℕ) (m : Fin (n + 1)) :
    (snakeGraph (straightSnakeWord n)).edgeSet :=
  ⟨s(⟨((m.val : ℤ), 0), straightSnake_vertex_mem (by omega) (by omega) (Or.inl rfl)⟩,
     ⟨((m.val : ℤ) + 1, 0), straightSnake_vertex_mem (by omega) (by omega) (Or.inl rfl)⟩),
    by rw [SimpleGraph.mem_edgeSet, snakeGraph_adj, gridGraphZ2_adj]; simp⟩

private def straightTopEdge (n : ℕ) (m : Fin (n + 1)) :
    (snakeGraph (straightSnakeWord n)).edgeSet :=
  ⟨s(⟨((m.val : ℤ), 1), straightSnake_vertex_mem (by omega) (by omega) (Or.inr rfl)⟩,
     ⟨((m.val : ℤ) + 1, 1), straightSnake_vertex_mem (by omega) (by omega) (Or.inr rfl)⟩),
    by rw [SimpleGraph.mem_edgeSet, snakeGraph_adj, gridGraphZ2_adj]; simp⟩

private lemma straightSnake_edge_classification (n : ℕ)
    (e : (snakeGraph (straightSnakeWord n)).edgeSet) :
    (∃ m : Fin (n + 1), e = straightBotEdge n m) ∨
    (∃ m : Fin (n + 1), e = straightTopEdge n m) ∨
    (∃ c : Fin (n + 2), e = straightVertEdge n c) := by
  have heq_map : ∀ {e₁ e₂ : (snakeGraph (straightSnakeWord n)).edgeSet},
      (e₁ : Sym2 (snakeVertices (straightSnakeWord n))).map Subtype.val =
      (e₂ : Sym2 (snakeVertices (straightSnakeWord n))).map Subtype.val → e₁ = e₂ := fun h ↦
    Subtype.ext (Sym2.map.injective Subtype.val_injective h)
  rcases e with ⟨x, hx⟩; revert hx; induction x using Sym2.ind with
  | _ a b =>
    intro hx
    have hadj : gridGraphZ2.Adj (a : ℤ × ℤ) (b : ℤ × ℤ) := by
      rw [← snakeGraph_adj, ← SimpleGraph.mem_edgeSet]; exact hx
    have ha := straightSnake_vertex_bounds n a; have hb := straightSnake_vertex_bounds n b
    rw [gridGraphZ2_adj_iff] at hadj
    rcases hadj with ⟨hxab, hy | hy⟩ | ⟨hyab, hx | hx⟩
    · right; right; refine ⟨⟨(a : ℤ × ℤ).1.toNat, by omega⟩, heq_map ?_⟩
      rw [Sym2.map_mk, straightVertEdge, Sym2.map_mk, Sym2.eq_iff]
      rcases ha.2.2 with ha0 | ha1
      · left; constructor <;> ext <;> simp <;> omega
      · right; constructor <;> ext <;> simp <;> omega
    · right; right; refine ⟨⟨(a : ℤ × ℤ).1.toNat, by omega⟩, heq_map ?_⟩
      rw [Sym2.map_mk, straightVertEdge, Sym2.map_mk, Sym2.eq_iff]
      rcases ha.2.2 with ha0 | ha1
      · left; constructor <;> ext <;> simp <;> omega
      · right; constructor <;> ext <;> simp <;> omega
    · rcases ha.2.2 with ha0 | ha1
      · left; refine ⟨⟨(b : ℤ × ℤ).1.toNat, by omega⟩, heq_map ?_⟩
        rw [Sym2.map_mk, straightBotEdge, Sym2.map_mk, Sym2.eq_iff]
        right; constructor <;> ext <;> simp <;> omega
      · right; left; refine ⟨⟨(b : ℤ × ℤ).1.toNat, by omega⟩, heq_map ?_⟩
        rw [Sym2.map_mk, straightTopEdge, Sym2.map_mk, Sym2.eq_iff]
        right; constructor <;> ext <;> simp <;> omega
    · rcases ha.2.2 with ha0 | ha1
      · left; refine ⟨⟨(a : ℤ × ℤ).1.toNat, by omega⟩, heq_map ?_⟩
        rw [Sym2.map_mk, straightBotEdge, Sym2.map_mk, Sym2.eq_iff]
        left; constructor <;> ext <;> simp <;> omega
      · right; left; refine ⟨⟨(a : ℤ × ℤ).1.toNat, by omega⟩, heq_map ?_⟩
        rw [Sym2.map_mk, straightTopEdge, Sym2.map_mk, Sym2.eq_iff]
        left; constructor <;> ext <;> simp <;> omega

private noncomputable def straightEdgeEquiv (n : ℕ) :
    Fin (n + 2) ⊕ Fin (n + 1) ⊕ Fin (n + 1) ≃ (snakeGraph (straightSnakeWord n)).edgeSet :=
  Equiv.ofBijective
    (Sum.elim (straightVertEdge n) (Sum.elim (straightBotEdge n) (straightTopEdge n)))
    ⟨by
      rintro (a | a | a) (b | b | b) h <;>
        (have hm := congrArg (fun z : (snakeGraph (straightSnakeWord n)).edgeSet ↦
            (z : Sym2 (snakeVertices (straightSnakeWord n))).map Subtype.val) h
         simp only [Sum.elim_inl, Sum.elim_inr, straightVertEdge, straightBotEdge, straightTopEdge,
           Sym2.map_mk, Sym2.eq_iff, Prod.mk.injEq] at hm)
      all_goals rcases hm with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      all_goals try omega
      all_goals (have : a = b := Fin.ext (by omega); subst this; rfl),
     fun e ↦ by
      rcases straightSnake_edge_classification n e with ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨c, rfl⟩
      · exact ⟨.inr (.inl m), rfl⟩
      · exact ⟨.inr (.inr m), rfl⟩
      · exact ⟨.inl c, rfl⟩⟩

private lemma straightCornerPath_mult_eVert (n k : ℕ) (hk : k ≤ n + 1) (c : Fin (n + 2)) :
    (straightCornerPath n k hk).edgeMult (straightVertEdge n c) = if k = c.val then 1 else 0 := by
  rw [straightCornerPath_edgeMult_eq]
  have he : (straightVertEdge n c : Sym2 (snakeVertices (straightSnakeWord n))).map Subtype.val =
      s(((c.val : ℤ), 0), ((c.val : ℤ), 1)) := rfl
  by_cases hkc : k = c.val
  · rw [ite_eq_left hkc]
    refine ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨⟨k, by omega⟩, ?_⟩)
    rw [he, straightCornerPath_verts, straightCornerPath_verts]
    simp only [Fin.val_castSucc, Fin.val_succ, le_refl, ↓reduceIte, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_right, hkc, show ¬ (c.val + 1 ≤ c.val) by omega]
  · rw [ite_eq_right hkc]; refine ite_eq_right_iff.mpr ?_; rintro ⟨s, hs⟩
    rw [he, straightCornerPath_verts, straightCornerPath_verts, Sym2.eq_iff] at hs
    simp only [Fin.val_castSucc, Fin.val_succ] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs at h1 h2 <;>
      simp only [Prod.mk.injEq] at h1 h2 <;> omega

private lemma straightCornerPath_mult_eHorizBot (n k : ℕ) (hk : k ≤ n + 1) (m : Fin (n + 1)) :
    (straightCornerPath n k hk).edgeMult (straightBotEdge n m) =
      if m.val + 1 ≤ k then 1 else 0 := by
  rw [straightCornerPath_edgeMult_eq]
  have he : (straightBotEdge n m : Sym2 (snakeVertices (straightSnakeWord n))).map Subtype.val =
      s(((m.val : ℤ), 0), ((m.val : ℤ) + 1, 0)) := rfl
  by_cases hmk : m.val + 1 ≤ k
  · rw [ite_eq_left hmk]
    refine ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨⟨m.val, by omega⟩, ?_⟩)
    rw [he, straightCornerPath_verts, straightCornerPath_verts]
    simp only [Fin.val_castSucc, Fin.val_succ, show m.val ≤ k by omega, hmk, ↓reduceIte,
      Nat.cast_add, Nat.cast_one]
  · rw [ite_eq_right hmk]; refine ite_eq_right_iff.mpr ?_; rintro ⟨s, hs⟩
    rw [he, straightCornerPath_verts, straightCornerPath_verts, Sym2.eq_iff] at hs
    simp only [Fin.val_castSucc, Fin.val_succ] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs at h1 h2 <;>
      simp only [Prod.mk.injEq] at h1 h2 <;> omega

private lemma straightCornerPath_mult_eHorizTop (n k : ℕ) (hk : k ≤ n + 1) (m : Fin (n + 1)) :
    (straightCornerPath n k hk).edgeMult (straightTopEdge n m) = if k ≤ m.val then 1 else 0 := by
  rw [straightCornerPath_edgeMult_eq]
  have he : (straightTopEdge n m : Sym2 (snakeVertices (straightSnakeWord n))).map Subtype.val =
      s(((m.val : ℤ), 1), ((m.val : ℤ) + 1, 1)) := rfl
  by_cases hkm : k ≤ m.val
  · rw [ite_eq_left hkm]
    refine ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨⟨m.val + 1, by omega⟩, ?_⟩)
    rw [he, straightCornerPath_verts, straightCornerPath_verts]
    simp only [Fin.val_castSucc, Fin.val_succ, show ¬ (m.val + 1 ≤ k) by omega,
      show ¬ (m.val + 1 + 1 ≤ k) by omega, ↓reduceIte, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_right]
  · rw [ite_eq_right hkm]; refine ite_eq_right_iff.mpr ?_; rintro ⟨s, hs⟩
    rw [he, straightCornerPath_verts, straightCornerPath_verts, Sym2.eq_iff] at hs
    simp only [Fin.val_castSucc, Fin.val_succ] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs at h1 h2 <;>
      simp only [Prod.mk.injEq] at h1 h2 <;> omega

private lemma edgeNetFlow_term_of_lt {w : List SnakeStep} (g : (snakeGraph w).edgeSet → ℤ)
    (u : snakeVertices w) (e : (snakeGraph w).edgeSet) {a b : snakeVertices w}
    (he : (e : Sym2 (snakeVertices w)) = s(a, b))
    (hlt : (a : ℤ × ℤ).1 + (a : ℤ × ℤ).2 < (b : ℤ × ℤ).1 + (b : ℤ × ℤ).2) :
    (if u ∈ (e : Sym2 (snakeVertices w)) then
      let v := otherEndpoint (snakeVertices w) e.1 u
      if (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 < (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 then g e
      else if (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 < (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 then -g e else 0
     else 0) =
    (if (u : ℤ × ℤ) = (a : ℤ × ℤ) then g e else 0) -
    (if (u : ℤ × ℤ) = (b : ℤ × ℤ) then g e else 0) := by
  have hne : a ≠ b := fun h ↦ by subst h; omega
  rw [he]; simp only [← Subtype.ext_iff]
  by_cases hua : u = a
  · subst hua
    have hoe : otherEndpoint (snakeVertices w) s(u, b) u = b := by
      change (if u = u then b else if b = u then u else u) = b; simp
    simp only [Sym2.mem_mk_left, ↓reduceIte, hoe, hlt, hne, sub_zero]
  · by_cases hub : u = b
    · subst hub
      have hoe : otherEndpoint (snakeVertices w) s(a, u) u = a := by
        change (if a = u then u else if u = u then a else u) = a; simp [hne]
      have hnot : ¬ ((u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 < (a : ℤ × ℤ).1 + (a : ℤ × ℤ).2) := by omega
      simp only [Sym2.mem_mk_right, ↓reduceIte, hoe, hnot, hlt, hua, zero_sub]
    · have hu_not : u ∉ s(a, b) := by rw [Sym2.mem_iff]; tauto
      simp [hu_not, hua, hub]

private lemma straight_edgeNetFlow_split (n : ℕ)
    (g : (snakeGraph (straightSnakeWord n)).edgeSet → ℤ)
    (u : snakeVertices (straightSnakeWord n)) :
    edgeNetFlow (straightSnakeWord n) g u =
      (∑ c : Fin (n + 2),
        ((if (u : ℤ × ℤ) = ((c.val : ℤ), 0) then g (straightVertEdge n c) else 0) -
         (if (u : ℤ × ℤ) = ((c.val : ℤ), 1) then g (straightVertEdge n c) else 0))) +
      (∑ m : Fin (n + 1),
        ((if (u : ℤ × ℤ) = ((m.val : ℤ), 0) then g (straightBotEdge n m) else 0) -
         (if (u : ℤ × ℤ) = ((m.val : ℤ) + 1, 0) then g (straightBotEdge n m) else 0))) +
      (∑ m : Fin (n + 1),
        ((if (u : ℤ × ℤ) = ((m.val : ℤ), 1) then g (straightTopEdge n m) else 0) -
         (if (u : ℤ × ℤ) = ((m.val : ℤ) + 1, 1) then g (straightTopEdge n m) else 0))) := by
  rw [edgeNetFlow_eq, ← Fintype.sum_equiv (straightEdgeEquiv n) _ _ (fun _ ↦ rfl),
    Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun c _ ↦
      edgeNetFlow_term_of_lt g u (straightVertEdge n c) rfl (by dsimp; omega))
    (Finset.sum_congr rfl fun m _ ↦
      edgeNetFlow_term_of_lt g u (straightBotEdge n m) rfl (by dsimp; omega)))
    (Finset.sum_congr rfl fun m _ ↦
      edgeNetFlow_term_of_lt g u (straightTopEdge n m) rfl (by dsimp; omega))

private lemma sum_ite_fin_eq {N : ℕ} (f : Fin N → ℤ) (a : ℕ) :
    (∑ m : Fin N, if ((a : ℤ) = (m.val : ℤ)) then f m else 0) =
      if ha : a < N then f ⟨a, ha⟩ else 0 := by
  by_cases ha : a < N
  · rw [dite_eq_left ha, Finset.sum_eq_single ⟨a, ha⟩]
    · simp
    · intro m _ hm; simp [show (a : ℤ) ≠ (m.val : ℤ) from fun h ↦ hm (Fin.ext (by dsimp; omega))]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · rw [dite_eq_right ha]
    exact Finset.sum_eq_zero fun m _ ↦ by
      simp [show (a : ℤ) ≠ (m.val : ℤ) from by have := m.isLt; omega]

private lemma sum_ite_fin_add_one {N : ℕ} (f : Fin N → ℤ) (a : ℕ) :
    (∑ m : Fin N, if ((a : ℤ) = (m.val : ℤ) + 1) then f m else 0) =
      if ha : 0 < a ∧ a - 1 < N then f ⟨a - 1, ha.2⟩ else 0 := by
  by_cases ha : 0 < a ∧ a - 1 < N
  · rw [dite_eq_left ha, Finset.sum_eq_single ⟨a - 1, ha.2⟩]
    · simp [show ((a - 1 : ℕ) : ℤ) + 1 = (a : ℤ) by omega]
    · intro m _ hm
      simp [show (a : ℤ) ≠ (m.val : ℤ) + 1 from fun h ↦ hm (Fin.ext (by dsimp; omega))]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · rw [dite_eq_right ha]
    exact Finset.sum_eq_zero fun m _ ↦ by
      simp [show (a : ℤ) ≠ (m.val : ℤ) + 1 from by have := m.isLt; omega]

private lemma card_fin_filter_lt (N M : ℕ) (hM : M ≤ N) :
    (Finset.univ.filter fun c : Fin N ↦ c.val < M).card = M := by
  have heq := Finset.card_bij
    (s := Finset.univ.filter fun c : Fin N ↦ c.val < M) (t := Finset.range M) (fun c _ ↦ c.val)
    (fun c hc ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc; simp [hc])
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun r hr ↦ by simp only [Finset.mem_range] at hr; exact ⟨⟨r, by omega⟩, by simp [hr], rfl⟩)
  rwa [Finset.card_range] at heq

/-- For a straight snake graph `straightSnakeWord n` (`1 ≤ n`), every mixed lattice path `P`
admits a **weakly increasing** canonical-prefix decomposition `Q₀ ≤ Q₁ ≤ ⋯ ≤ Q_{n+1}` in the
single-path height order `SnakeNEPath.HeightLE`. -/
theorem straightSnake_weaklyIncreasing_decomposition (n : ℕ) (hn : 1 ≤ n)
    (P : MixedLatticePath (straightSnakeWord n) (by simpa [length_straightSnakeWord] using hn)) :
    ∃ Q : Fin ((straightSnakeWord n).length + 2) →
        SnakeNEPath (straightSnakeWord n) (snakeTileBL (straightSnakeWord n) 0)
          (snakeTileTR (straightSnakeWord n) (Fin.last (straightSnakeWord n).length)),
      (∀ (i : Fin ((straightSnakeWord n).length + 2)) (s : ℕ)
          (hs : s ≤ (straightSnakeWord n).length + 1 - i.val),
        (Q i).verts ⟨s, by rw [fullPath_len_eq]; have := i.isLt; omega⟩ =
          canonicalPathVertex (straightSnakeWord n)
            (by simpa [length_straightSnakeWord] using hn) ⟨s, by have := i.isLt; omega⟩) ∧
      (∀ e : (snakeGraph (straightSnakeWord n)).edgeSet,
        (∑ i : Fin ((straightSnakeWord n).length + 2), (Q i).edgeMult e) =
          P.mult e + ∑ i : Fin ((straightSnakeWord n).length + 2),
            (canonicalPrefixNEPath (straightSnakeWord n)
              (by simpa [length_straightSnakeWord] using hn)
              ⟨(straightSnakeWord n).length + 1 - i.val, by omega⟩).edgeMult e) ∧
      (∀ i j : Fin ((straightSnakeWord n).length + 2), i ≤ j →
        SnakeNEPath.HeightLE (Q i) (Q j)) := by
  let hn' : 1 ≤ (straightSnakeWord n).length := by simpa [length_straightSnakeWord] using hn
  have hlen : (straightSnakeWord n).length = n := length_straightSnakeWord n
  have hnet_eq : ∀ u : snakeVertices (straightSnakeWord n),
      edgeNetFlow (straightSnakeWord n) (fun e ↦ (P.mult e : ℤ)) u =
        canonicalFlowNet (straightSnakeWord n) hn' u := fun u ↦ by
    rw [← neOutDeg_sub_neInDeg_eq]
    exact (isMixedLatticePath_iff_flow (straightSnakeWord n) hn' P.mult).mp P.isMixed u
  have hcanon_flow_bot : ∀ x : Fin (n + 2),
      canonicalFlowNet (straightSnakeWord n) hn'
        ⟨((x.val : ℤ), 0), straightSnake_vertex_mem (by omega) (by omega) (Or.inl rfl)⟩ = 1 := by
    intro x
    let ux : snakeVertices (straightSnakeWord n) :=
      ⟨((x.val : ℤ), 0), straightSnake_vertex_mem (by omega) (by omega) (Or.inl rfl)⟩
    have htr_ne : ux ≠
        snakeTileTR (straightSnakeWord n) (Fin.last (straightSnakeWord n).length) := fun heq ↦ by
      have hs := congrArg (fun v : snakeVertices (straightSnakeWord n) ↦ (v : ℤ × ℤ).2) heq
      rw [snakeTileTR_val, snakeTileOrigin_straightSnakeWord] at hs; simp [ux] at hs
    rw [canonicalFlowNet_def, ite_eq_right htr_ne, sub_zero]
    let x' : Fin ((straightSnakeWord n).length + 2) := ⟨x.val, by rw [hlen]; exact x.isLt⟩
    have hx_eq : ux = canonicalPathVertex (straightSnakeWord n) hn' x'.castSucc := by
      apply Subtype.ext; rw [straightSnake_canonicalPathVertex n hn' x'.castSucc]
      simp only [Fin.val_castSucc, show x'.val ≤ n + 1 by dsimp [x']; omega, ↓reduceIte]; rfl
    rw [Finset.sum_eq_single x']
    · change (if ux = canonicalPathVertex (straightSnakeWord n) hn' x'.castSucc then (1 : ℤ)
        else 0) = 1; simp [hx_eq]
    · intro j _ hjne
      have hinj : ux ≠ canonicalPathVertex (straightSnakeWord n) hn' j.castSucc := by
        rw [hx_eq]; intro heq; exact hjne (Fin.ext (congrArg Fin.val
          (canonicalPathVertex_injective (straightSnakeWord n) hn' heq)).symm)
      change (if ux = canonicalPathVertex (straightSnakeWord n) hn' j.castSucc then (1 : ℤ)
        else 0) = 0; simp [hinj]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hcanon_flow_top : ∀ x : Fin (n + 1),
      canonicalFlowNet (straightSnakeWord n) hn'
        ⟨((x.val : ℤ), 1), straightSnake_vertex_mem (by omega) (by omega) (Or.inr rfl)⟩ = 0 := by
    intro x
    let ux : snakeVertices (straightSnakeWord n) :=
      ⟨((x.val : ℤ), 1), straightSnake_vertex_mem (by omega) (by omega) (Or.inr rfl)⟩
    have htr_ne : ux ≠
        snakeTileTR (straightSnakeWord n) (Fin.last (straightSnakeWord n).length) := fun heq ↦ by
      have hs := congrArg (fun v : snakeVertices (straightSnakeWord n) ↦ (v : ℤ × ℤ).1) heq
      rw [snakeTileTR_val, snakeTileOrigin_straightSnakeWord] at hs
      dsimp [ux] at hs; simp only [hlen] at hs; omega
    rw [canonicalFlowNet_def, ite_eq_right htr_ne, sub_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : ux ≠ canonicalPathVertex (straightSnakeWord n) hn' j.castSucc := fun heq ↦ by
      have hs := congrArg (fun v : snakeVertices (straightSnakeWord n) ↦ (v : ℤ × ℤ).2) heq
      rw [straightSnake_canonicalPathVertex n hn' j.castSucc] at hs
      have hj : j.castSucc.val ≤ n + 1 := by simp only [Fin.val_castSucc]; have := j.isLt; omega
      simp only [hj, ↓reduceIte] at hs; simp [ux] at hs
    change (if ux = canonicalPathVertex (straightSnakeWord n) hn' j.castSucc then (1 : ℤ)
      else 0) = 0; simp [hne]
  have hedgeNetFlow_bot : ∀ x : Fin (n + 2),
      edgeNetFlow (straightSnakeWord n) (fun e ↦ (P.mult e : ℤ))
        ⟨((x.val : ℤ), 0), straightSnake_vertex_mem (by omega) (by omega) (Or.inl rfl)⟩ =
      (P.mult (straightVertEdge n x) : ℤ) +
        (if hx : x.val < n + 1 then (P.mult (straightBotEdge n ⟨x.val, hx⟩) : ℤ) else 0) -
        (if hx0 : 0 < x.val then
          (P.mult (straightBotEdge n ⟨x.val - 1, by omega⟩) : ℤ) else 0) := by
    intro x; rw [straight_edgeNetFlow_split]
    simp only [Prod.mk.injEq, and_true, zero_ne_one, and_false, ↓reduceIte, sub_zero,
      Finset.sum_const_zero, add_zero, Finset.sum_sub_distrib,
      sum_ite_fin_eq (fun c : Fin (n + 2) ↦ (P.mult (straightVertEdge n c) : ℤ)),
      sum_ite_fin_eq (fun m : Fin (n + 1) ↦ (P.mult (straightBotEdge n m) : ℤ)),
      sum_ite_fin_add_one (fun m : Fin (n + 1) ↦ (P.mult (straightBotEdge n m) : ℤ)),
      x.isLt, ↓reduceDIte, Fin.eta]
    by_cases hx0 : 0 < x.val
    · have hlt : x.val - 1 < n + 1 := by have := x.isLt; omega
      simp only [hx0, hlt, and_self, ↓reduceDIte]; ring
    · simp only [hx0, false_and, ↓reduceDIte]; ring
  have hedgeNetFlow_top : ∀ x : Fin (n + 1),
      edgeNetFlow (straightSnakeWord n) (fun e ↦ (P.mult e : ℤ))
        ⟨((x.val : ℤ), 1), straightSnake_vertex_mem (by omega) (by omega) (Or.inr rfl)⟩ =
      (P.mult (straightTopEdge n x) : ℤ) - (P.mult (straightVertEdge n ⟨x.val, by omega⟩) : ℤ) -
        (if hx0 : 0 < x.val then
          (P.mult (straightTopEdge n ⟨x.val - 1, by omega⟩) : ℤ) else 0) := by
    intro x; rw [straight_edgeNetFlow_split]
    simp only [Prod.mk.injEq, and_true, one_ne_zero, and_false, ↓reduceIte, zero_sub, sub_zero,
      Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
      sum_ite_fin_eq (fun c : Fin (n + 2) ↦ (P.mult (straightVertEdge n c) : ℤ)),
      sum_ite_fin_eq (fun m : Fin (n + 1) ↦ (P.mult (straightTopEdge n m) : ℤ)),
      sum_ite_fin_add_one (fun m : Fin (n + 1) ↦ (P.mult (straightTopEdge n m) : ℤ)),
      show x.val < n + 2 by have := x.isLt; omega, x.isLt, ↓reduceDIte, Fin.eta]
    by_cases hx0 : 0 < x.val
    · have hlt : x.val - 1 < n + 1 := by have := x.isLt; omega
      simp only [hx0, hlt, and_self, ↓reduceDIte]; ring
    · simp only [hx0, false_and, ↓reduceDIte]; ring
  let cumVert : ℕ → ℕ := fun x ↦
    ∑ c : Fin (n + 2), if c.val ≤ x then P.mult (straightVertEdge n c) else 0
  have hcumVert_zero : cumVert 0 = P.mult (straightVertEdge n 0) := by
    simp only [cumVert]; rw [Finset.sum_eq_single 0]
    · simp
    · intro c _ hc; simp [show ¬ c.val ≤ 0 from fun h ↦ hc (Fin.ext (Nat.le_zero.mp h))]
    · intro hm; exact (hm (Finset.mem_univ 0)).elim
  have hcumVert_succ : ∀ (x : ℕ) (hx : x < n + 1),
      cumVert (x + 1) = cumVert x + P.mult (straightVertEdge n ⟨x + 1, by omega⟩) := by
    intro x hx; simp only [cumVert]
    have hsplit : ∀ c : Fin (n + 2),
        (if c.val ≤ x + 1 then P.mult (straightVertEdge n c) else 0) =
          (if c.val ≤ x then P.mult (straightVertEdge n c) else 0) +
            (if c = ⟨x + 1, by omega⟩ then P.mult (straightVertEdge n ⟨x + 1, by omega⟩) else 0) :=
      fun c ↦ by
        by_cases h1 : c.val ≤ x
        · have hne : c ≠ ⟨x + 1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [h1, show c.val ≤ x + 1 by omega, hne]
        · by_cases h2 : c = ⟨x + 1, by omega⟩
          · rw [h2]; simp [show ¬ x + 1 ≤ x by omega]
          · simp [h1, show ¬ c.val ≤ x + 1 from fun h ↦ h2 (Fin.ext (by dsimp; omega)), h2]
    simp_rw [hsplit]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
  have hcumVert_mono : ∀ {a b : ℕ}, a ≤ b → cumVert a ≤ cumVert b := fun hab ↦
    Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
  have hbot_bal : ∀ (x : ℕ) (hx : x ≤ n),
      P.mult (straightBotEdge n ⟨x, by omega⟩) + cumVert x = x + 1 := by
    intro x; induction x with
    | zero =>
      intro _
      have h0 := hnet_eq ⟨(((0 : Fin (n + 2)).val : ℤ), 0),
        straightSnake_vertex_mem (by omega) (by omega) (Or.inl rfl)⟩
      rw [hedgeNetFlow_bot 0, hcanon_flow_bot 0] at h0
      simp only [Fin.val_zero, show (0 : ℕ) < n + 1 by omega, ↓reduceDIte, Nat.lt_irrefl,
        sub_zero] at h0
      rw [hcumVert_zero]; omega
    | succ x ih =>
      intro hx; have hih := ih (by omega)
      have hx1 := hnet_eq
        ⟨(((x + 1 : ℕ) : ℤ), 0), straightSnake_vertex_mem (by omega) (by omega) (Or.inl rfl)⟩
      have hb := hedgeNetFlow_bot ⟨x + 1, by omega⟩
      rw [hx1, hcanon_flow_bot ⟨x + 1, by omega⟩] at hb
      simp only [show x + 1 < n + 1 by omega, show 0 < x + 1 by omega, ↓reduceDIte,
        Nat.add_sub_cancel] at hb
      rw [hcumVert_succ x (by omega)]; omega
  have hcumVert_last : cumVert (n + 1) = n + 2 := by
    have hlast := hnet_eq ⟨(((Fin.last (n + 1)).val : ℤ), 0),
      straightSnake_vertex_mem (by omega) (by omega) (Or.inl rfl)⟩
    have hb := hedgeNetFlow_bot (Fin.last (n + 1))
    have hbotn := hbot_bal n le_rfl
    rw [hlast, hcanon_flow_bot (Fin.last (n + 1))] at hb
    simp only [lt_self_iff_false, ↓reduceDIte, show 0 < n + 1 by omega, Nat.add_sub_cancel,
      show (Fin.last (n + 1) : Fin (n + 2)) = ⟨n + 1, by omega⟩ from Fin.ext rfl] at hb
    rw [hcumVert_succ n (by omega)]; omega
  have htop_bal : ∀ (x : ℕ) (hx : x ≤ n),
      P.mult (straightTopEdge n ⟨x, by omega⟩) = cumVert x := by
    intro x; induction x with
    | zero =>
      intro _
      have h0 := hnet_eq ⟨(((0 : Fin (n + 1)).val : ℤ), 1),
        straightSnake_vertex_mem (by omega) (by omega) (Or.inr rfl)⟩
      rw [hedgeNetFlow_top 0, hcanon_flow_top 0] at h0
      simp only [Nat.lt_irrefl, ↓reduceDIte, sub_zero,
        show (⟨0, by omega⟩ : Fin (n + 2)) = 0 from Fin.ext rfl,
        show (0 : Fin (n + 1)) = ⟨0, by omega⟩ from Fin.ext rfl] at h0
      rw [hcumVert_zero]; omega
    | succ x ih =>
      intro hx; have hih := ih (by omega)
      have hx1 := hnet_eq
        ⟨(((x + 1 : ℕ) : ℤ), 1), straightSnake_vertex_mem (by omega) (by omega) (Or.inr rfl)⟩
      have ht := hedgeNetFlow_top ⟨x + 1, by omega⟩
      rw [hx1, hcanon_flow_top ⟨x + 1, by omega⟩] at ht
      simp only [show 0 < x + 1 by omega, ↓reduceDIte, Nat.add_sub_cancel] at ht
      rw [hcumVert_succ x (by omega)]; omega
  let turnCol : Fin (n + 2) → ℕ := fun i ↦
    (Finset.univ.filter fun c : Fin (n + 2) ↦ cumVert c.val < n + 2 - i.val).card
  have hturn_le : ∀ i : Fin (n + 2), turnCol i ≤ n + 1 := fun i ↦ by
    have hlt : (Finset.univ.filter fun c : Fin (n + 2) ↦ cumVert c.val < n + 2 - i.val).card <
        (Finset.univ : Finset (Fin (n + 2))).card := by
      refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
      have hmem := hsub (Finset.mem_univ (Fin.last (n + 1)))
      simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_last, hcumVert_last, true_and] at hmem
      omega
    rw [Finset.card_univ, Fintype.card_fin] at hlt; exact Nat.lt_succ_iff.mp hlt
  have hturn_mono : ∀ {i j : Fin (n + 2)}, i ≤ j → turnCol j ≤ turnCol i := fun hij ↦
    Finset.card_le_card fun c hc ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; omega
  have hturn_le_iff : ∀ (i : Fin (n + 2)) (m : ℕ), m ≤ n + 1 →
      (turnCol i ≤ m ↔ n + 2 - i.val ≤ cumVert m) := fun i m hm ↦ by
    constructor
    · intro hle; by_contra hlt; push Not at hlt
      have hsub : (Finset.univ.filter fun c : Fin (n + 2) ↦ c.val < m + 1) ⊆
          Finset.univ.filter fun c : Fin (n + 2) ↦ cumVert c.val < n + 2 - i.val := fun c hc ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact lt_of_le_of_lt (hcumVert_mono (by omega)) hlt
      have hle' := (card_fin_filter_lt (n + 2) (m + 1) (by omega)).symm.trans_le
        (Finset.card_le_card hsub)
      change m + 1 ≤ turnCol i at hle'; omega
    · intro hle
      have hsub : (Finset.univ.filter fun c : Fin (n + 2) ↦ cumVert c.val < n + 2 - i.val) ⊆
          Finset.univ.filter fun c : Fin (n + 2) ↦ c.val < m := fun c hc ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        by_contra hcm; push Not at hcm; have := (hcumVert_mono hcm).trans' hle; omega
      exact (Finset.card_le_card hsub).trans (card_fin_filter_lt (n + 2) m (by omega)).le
  have hfilter_turnCol_le : ∀ m : ℕ, m ≤ n + 1 →
      (Finset.univ.filter fun i : Fin (n + 2) ↦ turnCol i ≤ m).card = cumVert m := fun m hm ↦ by
    have hcm_le : cumVert m ≤ n + 2 := (hcumVert_mono hm).trans hcumVert_last.le
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + 2))))
      (fun i ↦ i.val < n + 2 - cumVert m)
    have hfilt : (Finset.univ.filter fun i : Fin (n + 2) ↦ turnCol i ≤ m) =
        Finset.univ.filter fun i : Fin (n + 2) ↦ ¬ i.val < n + 2 - cumVert m := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hturn_le_iff i m hm]
      have := i.isLt; omega
    rw [hfilt]; rw [card_fin_filter_lt (n + 2) (n + 2 - cumVert m) (by omega),
      Finset.card_univ, Fintype.card_fin] at hcomp; omega
  let Q : Fin ((straightSnakeWord n).length + 2) →
      SnakeNEPath (straightSnakeWord n) (snakeTileBL (straightSnakeWord n) 0)
        (snakeTileTR (straightSnakeWord n) (Fin.last (straightSnakeWord n).length)) := fun i ↦
    straightCornerPath n (turnCol (Fin.cast (by rw [hlen]) i)) (hturn_le _)
  refine ⟨Q, ?_, ?_, fun i j hij ↦ (straightCornerPath_heightLE_iff ..).mpr (hturn_mono hij)⟩
  · intro i s hs
    have hi' : (Fin.cast (by rw [hlen]) i : Fin (n + 2)).val = i.val := rfl
    have hs_turn : s ≤ turnCol (Fin.cast (by rw [hlen]) i) := by
      by_cases hs0 : s = 0
      · subst hs0; exact Nat.zero_le _
      · have hcm_le : cumVert (s - 1) ≤ s := by have := hbot_bal (s - 1) (by omega); omega
        have hnot : ¬ turnCol (Fin.cast (by rw [hlen]) i) ≤ s - 1 := by
          rw [hturn_le_iff _ (s - 1) (by omega), hi']; omega
        omega
    apply Subtype.ext
    change (if s ≤ turnCol (Fin.cast (by rw [hlen]) i) then ((s : ℤ), 0) else ((s : ℤ) - 1, 1)) =
      (canonicalPathVertex (straightSnakeWord n) hn' ⟨s, _⟩ : ℤ × ℤ)
    rw [straightSnake_canonicalPathVertex, ite_eq_left hs_turn, ite_eq_left (by dsimp; omega)]
  · intro e
    let castF := (Fin.castOrderIso (congrArg (· + 2) hlen)).toEquiv
    have hsumQ : (∑ i : Fin ((straightSnakeWord n).length + 2), (Q i).edgeMult e) =
        ∑ i : Fin (n + 2), (straightCornerPath n (turnCol i) (hturn_le i)).edgeMult e :=
      Fintype.sum_equiv castF _ _ fun _ ↦ rfl
    have hpref_eq : ∀ (i : Fin ((straightSnakeWord n).length + 2))
        (s : Fin (canonicalPrefixNEPath (straightSnakeWord n) hn'
          ⟨(straightSnakeWord n).length + 1 - i.val, by omega⟩).len),
        ((canonicalPrefixNEPath (straightSnakeWord n) hn'
            ⟨(straightSnakeWord n).length + 1 - i.val, by omega⟩).stepEdge s :
          Sym2 (snakeVertices (straightSnakeWord n))).map Subtype.val =
          s(((s.val : ℤ), 0), ((s.val : ℤ) + 1, 0)) := fun i s ↦ by
      rw [SnakeNEPath.stepEdge_def, Sym2.map_mk]
      have hs_lt : s.val < (straightSnakeWord n).length + 1 - i.val := by
        simpa [canonicalPrefixNEPath_len] using s.isLt
      have h1 : (canonicalPathVertex (straightSnakeWord n) hn' ⟨s.val, by omega⟩ :
          ℤ × ℤ) = ((s.val : ℤ), 0) := by
        rw [straightSnake_canonicalPathVertex, ite_eq_left (by dsimp; omega)]
      have h2 : (canonicalPathVertex (straightSnakeWord n) hn' ⟨s.val + 1, by omega⟩ :
          ℤ × ℤ) = ((s.val : ℤ) + 1, 0) := by
        rw [straightSnake_canonicalPathVertex, ite_eq_left (by dsimp; omega)]; simp
      change s((canonicalPathVertex _ hn' ⟨s.val, _⟩ : ℤ × ℤ),
          (canonicalPathVertex _ hn' ⟨s.val + 1, _⟩ : ℤ × ℤ)) = _
      rw [h1, h2]
    rcases straightSnake_edge_classification n e with ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨c, rfl⟩
    · have hsumQ_bot : (∑ i : Fin (n + 2),
          (straightCornerPath n (turnCol i) (hturn_le i)).edgeMult (straightBotEdge n m)) =
          (n + 2) - cumVert m.val := by
        simp_rw [straightCornerPath_mult_eHorizBot n _ (hturn_le _) m, Finset.sum_boole,
          Nat.cast_id]
        have hcomp := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (n + 2)))) (fun i ↦ turnCol i ≤ m.val)
        have heq_f : (Finset.univ.filter fun i : Fin (n + 2) ↦ m.val + 1 ≤ turnCol i) =
            Finset.univ.filter fun i : Fin (n + 2) ↦ ¬ turnCol i ≤ m.val := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [← heq_f, hfilter_turnCol_le m.val (by omega), Finset.card_univ,
          Fintype.card_fin] at hcomp; omega
      have hsumPref_bot : (∑ i : Fin ((straightSnakeWord n).length + 2),
          (canonicalPrefixNEPath (straightSnakeWord n) hn'
            ⟨(straightSnakeWord n).length + 1 - i.val, by omega⟩).edgeMult (straightBotEdge n m)) =
          n + 1 - m.val := by
        have hterm : ∀ i : Fin ((straightSnakeWord n).length + 2),
            (canonicalPrefixNEPath (straightSnakeWord n) hn'
              ⟨(straightSnakeWord n).length + 1 - i.val, by omega⟩).edgeMult
                (straightBotEdge n m) =
            if m.val + 1 ≤ (straightSnakeWord n).length + 1 - i.val then 1 else 0 := fun i ↦ by
          by_cases hmi : m.val + 1 ≤ (straightSnakeWord n).length + 1 - i.val
          · rw [ite_eq_left hmi, SnakeNEPath.edgeMult_eq_one_iff]
            refine ⟨⟨m.val, by rw [canonicalPrefixNEPath_len]; dsimp; omega⟩, Subtype.ext
              (Sym2.map.injective Subtype.val_injective (hpref_eq i _))⟩
          · rw [ite_eq_right hmi, SnakeNEPath.edgeMult_eq_zero_iff]; intro s hs
            have hse := congrArg (fun z : (snakeGraph (straightSnakeWord n)).edgeSet ↦
              (z : Sym2 (snakeVertices (straightSnakeWord n))).map Subtype.val) hs
            rw [hpref_eq, straightBotEdge, Sym2.map_mk, Sym2.eq_iff] at hse
            have hs_lt : s.val < (straightSnakeWord n).length + 1 - i.val := by
              simpa [canonicalPrefixNEPath_len] using s.isLt
            rcases hse with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Prod.mk.injEq] at h1 h2 <;> omega
        simp_rw [hterm]
        rw [Fintype.sum_equiv castF _ (fun i : Fin (n + 2) ↦
          if m.val + 1 ≤ n + 1 - i.val then 1 else 0) (fun i ↦ by simp [castF, hlen]),
          Finset.sum_boole, Nat.cast_id]
        have hfilt : (Finset.univ.filter fun i : Fin (n + 2) ↦ m.val + 1 ≤ n + 1 - i.val) =
            Finset.univ.filter fun i : Fin (n + 2) ↦ i.val < n + 1 - m.val := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hfilt, card_fin_filter_lt (n + 2) (n + 1 - m.val) (by omega)]
      have hbal := hbot_bal m.val (by omega)
      rw [show (⟨m.val, by omega⟩ : Fin (n + 1)) = m from Fin.ext rfl] at hbal
      rw [hsumQ, hsumQ_bot, hsumPref_bot]; omega
    · have hsumQ_top : (∑ i : Fin (n + 2),
          (straightCornerPath n (turnCol i) (hturn_le i)).edgeMult (straightTopEdge n m)) =
          cumVert m.val := by
        simp_rw [straightCornerPath_mult_eHorizTop n _ (hturn_le _) m, Finset.sum_boole,
          Nat.cast_id, hfilter_turnCol_le m.val (by omega)]
      have hsumPref_top : (∑ i : Fin ((straightSnakeWord n).length + 2),
          (canonicalPrefixNEPath (straightSnakeWord n) hn'
            ⟨(straightSnakeWord n).length + 1 - i.val, by omega⟩).edgeMult (straightTopEdge n m)) =
          0 := Finset.sum_eq_zero fun i _ ↦ (SnakeNEPath.edgeMult_eq_zero_iff ..).mpr fun s hs ↦ by
        have hse := congrArg (fun z : (snakeGraph (straightSnakeWord n)).edgeSet ↦
          (z : Sym2 (snakeVertices (straightSnakeWord n))).map Subtype.val) hs
        rw [hpref_eq, straightTopEdge, Sym2.map_mk, Sym2.eq_iff] at hse
        rcases hse with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
      rw [hsumQ, hsumQ_top, hsumPref_top, add_zero, htop_bal m.val (by omega)]
    · have hsumPref_vert : (∑ i : Fin ((straightSnakeWord n).length + 2),
          (canonicalPrefixNEPath (straightSnakeWord n) hn'
            ⟨(straightSnakeWord n).length + 1 - i.val, by omega⟩).edgeMult (straightVertEdge n c)) =
          0 := Finset.sum_eq_zero fun i _ ↦ (SnakeNEPath.edgeMult_eq_zero_iff ..).mpr fun s hs ↦ by
        have hse := congrArg (fun z : (snakeGraph (straightSnakeWord n)).edgeSet ↦
          (z : Sym2 (snakeVertices (straightSnakeWord n))).map Subtype.val) hs
        rw [hpref_eq, straightVertEdge, Sym2.map_mk, Sym2.eq_iff] at hse
        rcases hse with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp at *
      have hsumQ_vert : (∑ i : Fin (n + 2),
          (straightCornerPath n (turnCol i) (hturn_le i)).edgeMult (straightVertEdge n c)) =
          P.mult (straightVertEdge n c) := by
        simp_rw [straightCornerPath_mult_eVert n _ (hturn_le _) c, Finset.sum_boole, Nat.cast_id]
        rcases Nat.eq_zero_or_pos c.val with hc0 | hcp
        · obtain rfl : c = 0 := Fin.ext hc0
          have heqf : (Finset.univ.filter fun i : Fin (n + 2) ↦ turnCol i = (0 : Fin (n + 2)).val) =
              Finset.univ.filter fun i : Fin (n + 2) ↦ turnCol i ≤ 0 :=
            Finset.filter_congr fun _ _ ↦ by simp only [Fin.val_zero, Nat.le_zero]
          rw [heqf, hfilter_turnCol_le 0 (by omega), hcumVert_zero]
        · obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, c.val = m + 1 := ⟨c.val - 1, by omega⟩
          have hpart : (Finset.univ.filter fun i : Fin (n + 2) ↦ turnCol i ≤ m + 1).card =
              (Finset.univ.filter fun i : Fin (n + 2) ↦ turnCol i ≤ m).card +
              (Finset.univ.filter fun i : Fin (n + 2) ↦ turnCol i = m + 1).card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_union]; omega
            · rw [Finset.disjoint_left]; intro i hi1 hi2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
          rw [hfilter_turnCol_le (m + 1) (by omega), hfilter_turnCol_le m (by omega),
            hcumVert_succ m (by omega)] at hpart
          have h1 : (⟨m + 1, by omega⟩ : Fin (n + 2)) = c := Fin.ext hm_eq.symm
          have h2 : (Finset.univ.filter fun i : Fin (n + 2) ↦ turnCol i = m + 1) =
              Finset.univ.filter fun i : Fin (n + 2) ↦ turnCol i = c.val := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hm_eq]
          rw [h1, h2] at hpart; omega
      rw [hsumQ, hsumQ_vert, hsumPref_vert, add_zero]

end StraightDecomposition

section PermutationEmbeddings

/-- Every `MixedLatticePath w hw` poset admits a unique minimum element `P_min`. -/
theorem exists_min_mixedLatticePath (w : List SnakeStep) (hw : 1 ≤ w.length) :
    ∃ P_min : MixedLatticePath w hw, ∀ Q : MixedLatticePath w hw, P_min ≤ Q := by
  let hw' : 1 ≤ (dualWord w).length := by simpa using hw
  have : Nonempty (SnakeBipartiteDimerPoset (dualWord w)
      (snakeStandardLabeling (dualWord w) hw') false) := ⟨⟨canonicalMixedDimerCover _ hw'⟩⟩
  obtain ⟨D_min, hmin⟩ := SnakeBipartiteDimerPoset.exists_min_of_nonempty
    (dualWord w) (snakeStandardLabeling (dualWord w) hw') false
  let e := mixedLatticePathOrderIsoDualDimer w hw
  exact ⟨e.symm ⟨D_min⟩, fun Q ↦ (e.le_iff_le).mp (by
    rw [e.apply_symm_apply]
    exact (SnakeBipartiteDimerPoset.le_iff (dualWord w) _).mpr (hmin (e Q).cover))⟩

/-- Relative to the minimum mixed lattice path `P_min`, every tile flip coordinate of `P`
satisfies `0 ≤ mixedLatticeFlipCoord w hw P_min P k ≤ k.val + 1`. -/
theorem mixedLatticeFlipCoord_nonneg_and_le (w : List SnakeStep) (hw : 1 ≤ w.length)
    (P_min P : MixedLatticePath w hw) (hmin : ∀ Q : MixedLatticePath w hw, P_min ≤ Q)
    (k : Fin (w.length + 1)) :
    0 ≤ mixedLatticeFlipCoord w hw P_min P k ∧
      mixedLatticeFlipCoord w hw P_min P k ≤ (k.val + 1 : ℤ) := by
  let hw' : 1 ≤ (dualWord w).length := by simpa using hw
  let k' : Fin ((dualWord w).length + 1) := ⟨k.val, by rw [length_dualWord]; exact k.isLt⟩
  have hnn : 0 ≤ mixedLatticeFlipCoord w hw P_min P k := by
    have h := (mixedLatticePathLE_iff_coord_le w hw P_min P_min P).mp (hmin P) k
    rwa [mixedLatticeFlipCoord_def, sub_self, mul_zero] at h
  have hcoord := mixedLatticeFlipCoord_orderIsoDualDimer w hw P_min P k'
  rw [show (⟨k'.val, by rw [← length_dualWord w]; exact k'.isLt⟩ : Fin (w.length + 1)) = k from
    Fin.ext rfl] at hcoord
  have hle := (snakeFlipCount_le_tileBL (dualWord w) (snakeStandardLabeling (dualWord w) hw')
    false (mixedLatticePathOrderIsoDualDimer w hw P_min).cover
    (mixedLatticePathOrderIsoDualDimer w hw P).cover k').trans
    (snakeStandardLabeling_tileBL (dualWord w) hw' k').le
  rw [snakeFlipCount_def, hcoord] at hle; dsimp [k'] at hle; exact ⟨hnn, by omega⟩

/-- **Left middle order embedding for mixed lattice paths**: `MixedLatticePath w hw` is
order-isomorphic to a finite subposet of `Equiv.Perm.LeftMiddle (w.length + 2)` whose Lehmer code
at index `j` (`j < w.length + 1`) records the tile-flip count at tile `w.length - j` relative to
the minimum mixed lattice path. -/
theorem mixedLatticePath_orderIsoLeftMiddleSubtype (w : List SnakeStep) (hw : 1 ≤ w.length) :
    ∃ S : Finset (Equiv.Perm (Fin (w.length + 2))),
      Nonempty (MixedLatticePath w hw ≃o
        { x : Equiv.Perm.LeftMiddle (w.length + 2) // x.elem ∈ S }) := by
  let hw' : 1 ≤ (dualWord w).length := by simpa using hw
  have : Nonempty (SnakeBipartiteDimerPoset (dualWord w)
      (snakeStandardLabeling (dualWord w) hw') false) := ⟨⟨canonicalMixedDimerCover _ hw'⟩⟩
  obtain ⟨S', ⟨hiso⟩⟩ := SnakeBipartiteDimerPoset.orderIsoLeftMiddleSubtype_of_le_tileBL
    (dualWord w) (snakeStandardLabeling (dualWord w) hw') false
    (fun k ↦ (snakeStandardLabeling_tileBL (dualWord w) hw' k).le)
  let hlen : (dualWord w).length + 2 = w.length + 2 := by rw [length_dualWord]
  let codeIso : { c : Fin ((dualWord w).length + 2) → ℕ //
        ∀ i : Fin ((dualWord w).length + 2), c i < (dualWord w).length + 2 - i.val } ≃o
      { c : Fin (w.length + 2) → ℕ // ∀ i : Fin (w.length + 2), c i < w.length + 2 - i.val } :=
    { toFun := fun c ↦ ⟨fun j ↦ c.1 (Fin.cast hlen.symm j), fun j ↦ by
        have := c.2 (Fin.cast hlen.symm j); dsimp at this ⊢; omega⟩
      invFun := fun c ↦ ⟨fun j ↦ c.1 (Fin.cast hlen j), fun j ↦ by
        have := c.2 (Fin.cast hlen j); dsimp at this ⊢; omega⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)
      map_rel_iff' := ⟨fun h j ↦ h (Fin.cast hlen j), fun h j ↦ h (Fin.cast hlen.symm j)⟩ }
  let castLM : Equiv.Perm.LeftMiddle ((dualWord w).length + 2) ≃o
      Equiv.Perm.LeftMiddle (w.length + 2) :=
    ((Equiv.Perm.LeftMiddle.lehmerCodeOrderIso _).trans codeIso).trans
      (Equiv.Perm.LeftMiddle.lehmerCodeOrderIso _).symm
  refine ⟨S'.image fun σ ↦ (castLM ⟨σ⟩).elem, ⟨(mixedLatticePathOrderIsoDualDimer w hw).trans
    (hiso.trans
    { toFun := fun y ↦ ⟨castLM y.1, Finset.mem_image_of_mem _ y.2⟩
      invFun := fun z ↦ ⟨castLM.symm z.1, by
        obtain ⟨σ, hσ, hEq⟩ := Finset.mem_image.mp z.2
        rwa [show castLM.symm z.1 = ⟨σ⟩ from
          (castLM.symm_apply_eq).mpr (Equiv.Perm.LeftMiddle.ext hEq.symm)]⟩
      left_inv := fun _ ↦ Subtype.ext (castLM.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (castLM.apply_symm_apply _)
      map_rel_iff' := castLM.le_iff_le })⟩⟩

/-- **Sub-standard vertex labeling embedding**: for any vertex labeling
`d ≤ snakeStandardLabeling w hw` with `Nonempty (SnakeBipartiteDimerPoset w d false)`,
`SnakeBipartiteDimerPoset w d false` embeds order-isomorphically as a finite subposet of
`Equiv.Perm.LeftMiddle (w.length + 2)`. -/
theorem subStandard_dimerPoset_orderIsoLeftMiddleSubtype (w : List SnakeStep)
    (hw : 1 ≤ w.length) (d : snakeVertices w → ℕ)
    (hd : ∀ v : snakeVertices w, d v ≤ snakeStandardLabeling w hw v)
    [Nonempty (SnakeBipartiteDimerPoset w d false)] :
    ∃ S : Finset (Equiv.Perm (Fin (w.length + 2))),
      Nonempty (SnakeBipartiteDimerPoset w d false ≃o
        { x : Equiv.Perm.LeftMiddle (w.length + 2) // x.elem ∈ S }) :=
  SnakeBipartiteDimerPoset.orderIsoLeftMiddleSubtype_of_le_tileBL w d false
    (fun k ↦ (hd (snakeTileBL w k)).trans (snakeStandardLabeling_tileBL w hw k).le)

end PermutationEmbeddings

section ConcreteWitnesses

/-- Concrete $3$-tile witness for `w = [.right, .right]` (`straightSnakeWord 2`): verifies duality
between `SnakeBipartiteDimerPoset w (snakeStandardLabeling w hw) false` and
`MixedLatticePath (zigzagSnakeWord 2) _` as well as `LeftMiddle 4` embedding. -/
theorem snakeMixedDuality_straightThree_witness :
    let w : List SnakeStep := straightSnakeWord 2
    let hw : 1 ≤ w.length := by rw [length_straightSnakeWord]; omega
    dualWord w = zigzagSnakeWord 2 ∧
    (mixedDimerToMixedLatticePathOrderIso w hw ⟨canonicalMixedDimerCover w hw⟩).mult
      (canonicalPathEdge (dualWord w) (by simpa using hw) ⟨0, by decide⟩) = 1 ∧
    (∃ S : Finset (Equiv.Perm (Fin (w.length + 2))),
      Nonempty (MixedLatticePath w hw ≃o
        { x : Equiv.Perm.LeftMiddle (w.length + 2) // x.elem ∈ S })) := by
  intro w hw
  refine ⟨dualWord_straightSnakeWord 2, ?_, mixedLatticePath_orderIsoLeftMiddleSubtype w hw⟩
  rw [mixedDimerToMixedLatticePathOrderIso_apply_mult,
    ← snakeDualEdge_canonicalDimerEdge w hw ⟨0, by rw [length_straightSnakeWord]; omega⟩,
    (snakeDualEdge w).symm_apply_apply, canonicalMixedDimerCover_mult_canonicalDimerEdge w hw _]

/-- Concrete $3$-tile sub-standard witness for `w = [.up, .right]` (`zigzagSnakeWord 2`) with
constant $1$-dimer weight `d = fun _ ↦ 1 ≤ snakeStandardLabeling w hw`: verifies
`subStandard_dimerPoset_orderIsoLeftMiddleSubtype`. -/
theorem snakeMixedDuality_zigzagThree_substandard_witness :
    let w : List SnakeStep := zigzagSnakeWord 2
    let hw : 1 ≤ w.length := by rw [length_zigzagSnakeWord]; omega
    (∀ v : snakeVertices w, 1 ≤ snakeStandardLabeling w hw v) ∧
    (∃ S : Finset (Equiv.Perm (Fin (w.length + 2))),
      Nonempty (SnakeBipartiteDimerPoset w (fun _ ↦ 1) false ≃o
        { x : Equiv.Perm.LeftMiddle (w.length + 2) // x.elem ∈ S })) := by
  intro w hw
  have hd : ∀ v : snakeVertices w, 1 ≤ snakeStandardLabeling w hw v := fun v ↦ by
    obtain ⟨j, hvj, _⟩ := existsUnique_canonicalDimerEdge_mem w hw v
    rw [snakeStandardLabeling_endpoint w hw hvj]; omega
  have : Nonempty (SnakeBipartiteDimerPoset w (fun _ ↦ 1) false) := ⟨⟨canonicalDimerCover w hw⟩⟩
  exact ⟨hd, subStandard_dimerPoset_orderIsoLeftMiddleSubtype w hw (fun _ ↦ 1) hd⟩

end ConcreteWitnesses
end Combinatorics.Grid
