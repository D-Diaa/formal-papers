module

public import TauCeti.KnotTheory.Grid.Determinant
public import TauCeti.KnotTheory.Grid.Move.Tau

/-!
# Symmetries of Grid Links and the Alternating Alexander State Sum

This module develops the dihedral and orientation symmetries of toroidal grid diagrams across grid
moves together with the symmetry identities of the alternating Alexander state sum:

1. **Descent of orientation reversal, half-turn rotation, and planar mirroring to `GridLink`**:
   marking exchange (`swapMarkings`), row reflection (`relabelRows Fin.revPerm`), column reflection
   (`relabelColumns Fin.revPerm`), and coordinate half-turn rotation (`rotate`) carry every
   elementary grid move to a finite sequence of grid moves, hence preserve and reflect move
   equivalence (`MovesTo`) and descend to `GridLink.reverse`, `GridLink.rotate`, and
   `GridLink.mirror` (with equivalences `reverseEquiv`, `rotateEquiv`, `mirrorEquiv`), fixing
   `GridLink.unknot`, preserving `componentCount` and `IsKnot`, satisfying their dihedral
   commutation laws, and preserving `τ` under `rotate` and `transpose`.
2. **Symmetries of the alternating Alexander state sum**: cyclic shifts, diagonal transposition,
   and half-turn rotation fix `GridDiagram.stateSum`, whereas marking exchange transforms
   `G.stateSum` by `LaurentPolynomial.invert` up to `((n : ℤ) + G.componentCount).negOnePow` and
   `T (-2 * ((n : ℤ) - 1))` (`stateSum_swapMarkings`), specializing on odd-component diagrams to
   `((n : ℤ) - 1).negOnePow` (`stateSum_swapMarkings_of_odd_componentCount`) and witnessed to
   require the component-count parity factor on `torusLink 1 1`.

## Main declarations

* `TauCeti.GridDiagram.MovesTo.swapMarkings`, `TauCeti.GridDiagram.movesTo_swapMarkings`,
  `TauCeti.GridDiagram.MovesTo.relabelRows_revPerm`,
  `TauCeti.GridDiagram.movesTo_relabelRows_revPerm`,
  `TauCeti.GridDiagram.MovesTo.relabelColumns_revPerm`,
  `TauCeti.GridDiagram.movesTo_relabelColumns_revPerm`,
  `TauCeti.GridDiagram.MovesTo.rotate`, `TauCeti.GridDiagram.movesTo_rotate`: preservation and
  reflection of `MovesTo` under marking exchange, row/column reflections, and half-turn rotation.
* `TauCeti.GridLink.reverse`, `TauCeti.GridLink.reverseEquiv`,
  `TauCeti.GridLink.rotate`, `TauCeti.GridLink.rotateEquiv`,
  `TauCeti.GridLink.mirror`, `TauCeti.GridLink.mirrorEquiv`,
  `TauCeti.GridLink.IsKnot.tau_rotate`: quotient
  involutions on `GridLink`, dihedral commutation laws, and concordance invariance.
* `TauCeti.GridDiagram.stateSum_relabelRows_finRotate`,
  `TauCeti.GridDiagram.stateSum_relabelColumns_finRotate`,
  `TauCeti.GridDiagram.stateSum_transpose`, `TauCeti.GridDiagram.stateSum_rotate`,
  `TauCeti.GridDiagram.stateSum_swapMarkings`,
  `TauCeti.GridDiagram.stateSum_swapMarkings_of_odd_componentCount`,
  `TauCeti.GridDiagram.stateSum_torusLink_one_one`,
  `TauCeti.GridDiagram.stateSum_swapMarkings_ne_negOnePow_sub_one_smul_torusLink_one_one`:
  state-sum symmetries and Hopf-link parity sharpness witness.
-/

public section

open LaurentPolynomial

namespace TauCeti

private theorem rev_finRotate_eq_symm_rev {n : ℕ} (i : Fin n) :
    (finRotate n i).rev = (finRotate n).symm i.rev := by
  rcases n with _ | n; · exact i.elim0
  simpa [Fin.rev_rev, finRotate_apply] using Fin.rev_finRotate_rev (n := n + 1) i.rev

private theorem revPerm_trans_swap_trans_revPerm {n : ℕ} (a b : Fin n) :
    Fin.revPerm.trans ((Equiv.swap a b).trans Fin.revPerm) = Equiv.swap a.rev b.rev := by
  ext c; rcases eq_or_ne c a.rev with rfl | hca; · simp
  rcases eq_or_ne c b.rev with rfl | hcb; · simp
  simp [Equiv.swap_apply_of_ne_of_ne hca hcb, Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ hca (Fin.rev_eq_iff.mp h)) (fun h ↦ hcb (Fin.rev_eq_iff.mp h)), Fin.rev_rev]

private theorem finRotate_rev_finRotate {n : ℕ} (i : Fin n) :
    finRotate n (finRotate n i).rev = i.rev := by
  simpa only [Fin.rev_rev] using Fin.finRotate_rev_finRotate_rev i.rev

namespace GridState

private theorem relabelRows_revPerm_insertPoint {n : ℕ} (x : GridState n) (c r : Fin (n + 1)) :
    (x.insertPoint c r).relabelRows Fin.revPerm =
      (x.relabelRows Fin.revPerm).insertPoint c r.rev :=
  GridState.ext fun i ↦ Fin.succAboveCases c (by simp) (fun _ ↦ by simp [Fin.rev_succAbove]) i

private theorem relabelRows_revPerm_splitPoint {n : ℕ} (x : GridState n) (c r : Fin (n + 1))
    (s : Fin n) :
    (x.splitPoint c r s).relabelRows Fin.revPerm =
      (x.relabelRows Fin.revPerm).splitPoint c r.rev s := by
  refine GridState.ext fun i ↦ Fin.succAboveCases c (by simp [Fin.rev_succAbove]) (fun _ ↦ ?_) i
  simp only [relabelRows_apply, Fin.revPerm_apply, splitPoint_apply_succAbove]
  split_ifs <;> simp [Fin.rev_succAbove]

end GridState

/-! ### Preservation of grid moves under marking swap, reflections, and rotation -/

namespace GridDiagram

private theorem commutationMovesTo_of_le_aux {n m : ℕ} (D : Fin (n + 1) → GridDiagram m)
    {p q : Fin (n + 1)} (hpq : p ≤ q)
    (h : ∀ k : Fin n, p ≤ k.castSucc → k.succ ≤ q → CommutationMovesTo (D k.castSucc) (D k.succ)) :
    CommutationMovesTo (D p) (D q) := by
  have hstep (i : Fin (n + 1)) (hi : i ∈ Set.Ico p q) :
      CommutationMovesTo (D i) (D (Order.succ i)) := by
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt hi.2)
    simpa only [Fin.orderSucc_castSucc] using h k hi.1 (Fin.castSucc_lt_iff_succ_le.mp hi.2)
  have hrel := reflTransGen_of_succ_of_le (fun i j ↦ CommutationMovesTo (D i) (D j)) hstep hpq
  clear hstep h hpq; induction hrel with | refl => rfl | tail _ hjk ih => exact ih.trans hjk

private theorem movesTo_stabilizeX_succ_of_O_notMem {n : ℕ} (H : GridDiagram n) (s : Fin n)
    (t : Fin (n + 1)) (ht : t.succAbove (H.O s) ∉ Grid.cIoo (t.succAbove (H.X s)) t) :
    MovesTo (H.stabilizeX s.succ t s) H := by
  let D : Fin (n + 1) → GridDiagram (n + 1) := fun r ↦ H.stabilizeX s.succ r s
  have step {k : Fin n} (hO : H.O s ≠ k) (hX : H.X s ≠ k) :
      CommutationMovesTo (D k.castSucc) (D k.succ) :=
    (H.isRowCommutation_stabilizeX_succ s hO hX).commutationMovesTo
  have hlast : CommutationMovesTo (D (Fin.last n)) (D 0) := by
    simpa only [D, stabilizeX_last_relabelRows] using
      commutationMovesTo_relabelRows_finRotate (H.stabilizeX s.succ (Fin.last n) s)
  have hcs : finRotate (n + 1) (s.succ.succAbove s) = s.succ := by
    rw [Fin.succAbove_succ_self, Fin.finRotate_castSucc]
  have hdestab_succ : MovesTo (D (H.X s).succ) H :=
    (IsStabilization.movesTo ((isStabilization_iff _ _).mpr (.inr
      (H.isXStabilization_stabilizeX s.succ (H.X s).succ s (.inr hcs)
        (.inr (by rw [Fin.succAbove_succ_self, Fin.finRotate_castSucc])))))).symm
  have ht_val : ¬ ((t.succAbove (H.X s) : ℕ) ≠ (t : ℕ) ∧
      if (t.succAbove (H.X s) : ℕ) < (t : ℕ) then
        (t.succAbove (H.X s) : ℕ) < (t.succAbove (H.O s) : ℕ) ∧ (t.succAbove (H.O s) : ℕ) < (t : ℕ)
      else (t.succAbove (H.X s) : ℕ) < (t.succAbove (H.O s) : ℕ) ∨
        (t.succAbove (H.O s) : ℕ) < (t : ℕ)) := by
    simpa only [Grid.mem_cIoo, ne_eq, ← Fin.val_inj] using ht
  have hvO := Fin.val_succAbove t (H.O s); have hvX := Fin.val_succAbove t (H.X s)
  have hdisj := Fin.val_ne_of_ne (H.disjoint s)
  have hOs := (H.O s).isLt; have hXs := (H.X s).isLt; have hts := t.isLt
  rcases eq_or_ne t (H.X s).castSucc with rfl | htX
  · exact (IsStabilization.movesTo ((isStabilization_iff _ _).mpr (.inr
      (H.isXStabilization_stabilizeX s.succ (H.X s).castSucc s (.inr hcs)
        (.inl (by rw [Fin.finRotate_castSucc, Fin.succAbove_castSucc_self])))))).symm
  · rcases le_or_gt (H.X s).succ t with hle | hgt
    · refine (commutationMovesTo_of_le_aux D hle fun k hk1 hk2 ↦ step ?_ ?_).symm.movesTo.trans
        hdestab_succ
      · intro rfl; rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hk1
        rw [Fin.le_def, Fin.val_succ] at hk2 hle; split_ifs at hvO hvX ht_val <;> omega
      · rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hk1; rintro rfl; omega
    · have hlt : t < (H.X s).castSucc := lt_of_le_of_ne (Fin.le_castSucc_iff.mpr hgt) htX
      rw [Fin.lt_def, Fin.val_castSucc] at hlt
      refine (((commutationMovesTo_of_le_aux D (Fin.le_last (H.X s).succ)
        fun k hk1 _ ↦ step ?_ ?_).trans hlast).trans
          (commutationMovesTo_of_le_aux D (Fin.zero_le t)
            fun k _ hk2 ↦ step ?_ ?_)).symm.movesTo.trans hdestab_succ
      · intro rfl; rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hk1
        split_ifs at hvO hvX ht_val <;> omega
      · rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hk1; rintro rfl; omega
      · intro rfl; rw [Fin.le_def, Fin.val_succ] at hk2; split_ifs at hvO hvX ht_val <;> omega
      · rw [Fin.le_def, Fin.val_succ] at hk2; rintro rfl; omega

private theorem exists_stabilizeX_succ_of_X_castSucc_eq_O_succ {m : ℕ} (D : GridDiagram (m + 1))
    (s : Fin m) (hXO : D.X s.castSucc = D.O s.succ) (hOX : D.O s.castSucc ≠ D.X s.succ) :
    ∃ H : GridDiagram m, D = H.stabilizeX s.succ (D.O s.succ) s := by
  set t := D.O s.succ
  obtain ⟨hO, hhO⟩ := GridState.exists_insertPoint_eq (y := D.O) (rfl : D.O s.succ = t)
  obtain ⟨hX, hhX⟩ := GridState.exists_insertPoint_eq (y := D.X) (hXO : D.X s.castSucc = t)
  refine ⟨⟨hO, hX, fun i hi ↦ ?_⟩, GridDiagram.ext (by rw [stabilizeX_O]; exact hhO.symm)
    (by rw [stabilizeX_succ_X]; exact hhX.symm)⟩
  rcases eq_or_ne i s with rfl | his
  · have h1 : D.O i.castSucc = t.succAbove (hO i) := by
      rw [← hhO, ← Fin.succAbove_succ_self i, GridState.insertPoint_apply_succAbove]
    have h2 : D.X i.succ = t.succAbove (hX i) := by
      rw [← hhX, ← Fin.succAbove_castSucc_self i, GridState.insertPoint_apply_succAbove]
    exact hOX (by rw [h1, h2, hi])
  · have hs_eq : s.succ.succAbove i = s.castSucc.succAbove i := by
      rcases lt_or_gt_of_ne his with hlt | hgt
      · rw [Fin.succAbove_succ_of_le _ _ hlt.le, Fin.succAbove_castSucc_of_lt _ _ hlt]
      · rw [Fin.succAbove_succ_of_lt _ _ hgt, Fin.succAbove_castSucc_of_le _ _ hgt.le]
    apply D.disjoint (s.succ.succAbove i)
    rw [← hhO, GridState.insertPoint_apply_succAbove, hs_eq, ← hhX,
      GridState.insertPoint_apply_succAbove, hi]

private theorem movesTo_swapMarkings_swapColumns_castSucc_of_O_eq_X {m : ℕ}
    (G : GridDiagram (m + 1)) (s : Fin m) (hnon : G.ColumnsNoninterleaving s.castSucc s.succ)
    (hOX : G.O s.castSucc = G.X s.succ) (hXO : G.X s.castSucc ≠ G.O s.succ) :
    MovesTo G.swapMarkings (G.swapColumns s.castSucc s.succ).swapMarkings := by
  obtain ⟨H, hH⟩ := exists_stabilizeX_succ_of_X_castSucc_eq_O_succ G.swapMarkings s
    (by simpa using hOX) (by simpa using hXO)
  set t := G.swapMarkings.O s.succ
  have hp1 : t.succAbove (H.O s) = G.X s.castSucc := by
    have := congrArg (fun D : GridDiagram (m + 1) ↦ D.O s.castSucc) hH
    rwa [swapMarkings_O, stabilizeX_O, ← Fin.succAbove_succ_self s,
      GridState.insertPoint_apply_succAbove, Fin.succAbove_succ_self, eq_comm] at this
  have hp2 : t.succAbove (H.X s) = G.O s.succ := by
    have := congrArg (fun D : GridDiagram (m + 1) ↦ D.X s.succ) hH
    rwa [swapMarkings_X, stabilizeX_X, GridState.splitPoint_apply_newColumn, eq_comm] at this
  have hswap : (G.swapColumns s.castSucc s.succ).swapMarkings = H.stabilizeX s.castSucc t s := by
    rw [G.swapColumns_swapMarkings, hH, ← H.stabilizeX_castSucc_swapColumns s t,
      swapColumns_swapColumns]
  rw [hH, hswap]
  exact (movesTo_stabilizeX_succ_of_O_notMem H s t (by
    rw [hp1, hp2]; exact mt ((G.columnsNoninterleaving_iff s.castSucc s.succ).mp hnon).1.mpr
      (hOX ▸ Grid.right_notMem_cIoo _ _))).trans (H.movesTo_stabilizeX_castSucc s t).symm

private theorem relabelColumns_finRotate_swapColumns_last {k : ℕ} (G : GridDiagram (k + 2)) :
    (G.swapColumns (Fin.last (k + 1)) (finRotate (k + 2) (Fin.last (k + 1)))).relabelColumns
        (finRotate (k + 2)) = (G.relabelColumns (finRotate (k + 2))).swapColumns 0 1 := by
  have hfl : finRotate (k + 2) (Fin.last (k + 1)) = 0 := finRotate_last
  have hf0 : finRotate (k + 2) 0 = 1 := Fin.finRotate_castSucc (0 : Fin (k + 1))
  have hs1 : (finRotate (k + 2)).symm 1 = 0 := (finRotate (k + 2)).symm_apply_eq.mpr hf0.symm
  have key (c : Fin (k + 2)) : Equiv.swap (Fin.last (k + 1)) 0 ((finRotate (k + 2)).symm c) =
      (finRotate (k + 2)).symm (Equiv.swap 0 1 c) := by
    rcases eq_or_ne c 0 with rfl | hc0
    · rw [Fin.finRotate_symm_zero, Equiv.swap_apply_left, Equiv.swap_apply_left, hs1]
    · rcases eq_or_ne c 1 with rfl | hc1
      · rw [hs1, Equiv.swap_apply_right, Equiv.swap_apply_right, Fin.finRotate_symm_zero]
      · rw [Equiv.swap_apply_of_ne_of_ne
          (fun hL ↦ hc0 (by simpa [hfl] using congrArg (finRotate (k + 2)) hL))
          (fun h0 ↦ hc1 (by simpa [hf0] using congrArg (finRotate (k + 2)) h0)),
          Equiv.swap_apply_of_ne_of_ne hc0 hc1]
  ext c <;> simp only [relabelColumns_O_apply, relabelColumns_X_apply, swapColumns_O,
    swapColumns_X, GridState.swapColumns_apply, hfl, key]

private theorem movesTo_swapMarkings_swapColumns_of_O_eq_X {n : ℕ} (G : GridDiagram n) (a : Fin n)
    (ha : a ≠ finRotate n a) (hnon : G.ColumnsNoninterleaving a (finRotate n a))
    (hOX : G.O a = G.X (finRotate n a)) (hXO : G.X a ≠ G.O (finRotate n a)) :
    MovesTo G.swapMarkings (G.swapColumns a (finRotate n a)).swapMarkings := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := a.pos; omega⟩
  by_cases halast : a = Fin.last m
  · subst halast; rcases m with _ | k; · exact (ha rfl).elim
    let G₁ := G.relabelColumns (finRotate (k + 2))
    have hfl : finRotate (k + 2) (Fin.last (k + 1)) = 0 := finRotate_last
    have hs1 : (finRotate (k + 2)).symm 1 = 0 :=
      (finRotate (k + 2)).symm_apply_eq.mpr (Fin.finRotate_castSucc (0 : Fin (k + 1))).symm
    have h1 : MovesTo G.swapMarkings G₁.swapMarkings := by
      dsimp only [G₁]; rw [relabelColumns_swapMarkings]; exact cyclicColumns_movesTo _
    have h2 : MovesTo
        (G₁.swapColumns (0 : Fin (k + 1)).castSucc (0 : Fin (k + 1)).succ).swapMarkings
        (G.swapColumns (Fin.last (k + 1)) (finRotate (k + 2) (Fin.last (k + 1)))).swapMarkings := by
      change MovesTo (G₁.swapColumns 0 1).swapMarkings _
      rw [← relabelColumns_finRotate_swapColumns_last G, relabelColumns_swapMarkings]
      exact (cyclicColumns_movesTo _).symm
    refine (h1.trans (movesTo_swapMarkings_swapColumns_castSucc_of_O_eq_X G₁ 0 ?_ ?_ ?_)).trans h2
    · change G₁.ColumnsNoninterleaving 0 1
      rw [columnsNoninterleaving_relabelColumns, Fin.finRotate_symm_zero, hs1]; rwa [hfl] at hnon
    · change G₁.O 0 = G₁.X 1
      rw [relabelColumns_O_apply, relabelColumns_X_apply, Fin.finRotate_symm_zero, hs1]
      rwa [hfl] at hOX
    · change G₁.X 0 ≠ G₁.O 1
      rw [relabelColumns_X_apply, relabelColumns_O_apply, Fin.finRotate_symm_zero, hs1]
      rwa [hfl] at hXO
  · obtain ⟨s, rfl⟩ := Fin.exists_castSucc_eq.mpr halast
    rw [Fin.finRotate_castSucc] at hnon hOX hXO ⊢
    exact movesTo_swapMarkings_swapColumns_castSucc_of_O_eq_X G s hnon hOX hXO

/-- Exchanging `O`- and `X`-markings sends an elementary column commutation to a grid-move
equivalence (factoring through a local destabilization and stabilization when opposite markings
share one row coordinate). -/
theorem IsColumnCommutation.movesTo_swapMarkings {n : ℕ} {G G' : GridDiagram n}
    (h : IsColumnCommutation G G') : MovesTo G.swapMarkings G'.swapMarkings := by
  obtain ⟨a, ha, hnon, rfl⟩ := (isColumnCommutation_iff G G').mp h
  have hOO : G.O a ≠ G.O (finRotate n a) := fun e ↦ ha (G.O.toPerm.injective e)
  have hXX : G.X a ≠ G.X (finRotate n a) := fun e ↦ ha (G.X.toPerm.injective e)
  by_cases hOX : G.O a = G.X (finRotate n a)
  · by_cases hXO : G.X a = G.O (finRotate n a)
    · rw [G.swapColumns_swapMarkings]
      exact G.swapMarkings.movesTo_swapColumns a
        ((G.swapMarkings.columnsNoninterleaving_iff a (finRotate n a)).mpr
          ⟨iff_of_false (hXO ▸ Grid.right_notMem_cIoo _ _) (hOX ▸ Grid.left_notMem_cIoo _ _),
            iff_of_false (hOX.symm ▸ Grid.right_notMem_cIoo _ _)
              (hXO.symm ▸ Grid.left_notMem_cIoo _ _)⟩)
    · exact movesTo_swapMarkings_swapColumns_of_O_eq_X G a ha hnon hOX hXO
  · by_cases hXO : G.X a = G.O (finRotate n a)
    · let H := G.swapColumns a (finRotate n a)
      simpa only [H, swapColumns_swapColumns] using
        (movesTo_swapMarkings_swapColumns_of_O_eq_X H a ha
          (by simpa [H, columnsNoninterleaving_comm] using hnon)
          (by simp [H, hXO]) (by simpa [H, eq_comm] using hOX)).symm
    · obtain ⟨h1, h2⟩ := (G.columnsNoninterleaving_iff a (finRotate n a)).mp hnon
      simp only [mem_columnArc] at h1 h2
      have side {x₀ x₁ y₀ y₁ : Fin n} (hy : y₀ ≠ y₁) (h00 : x₀ ≠ y₀) (h11 : x₁ ≠ y₁)
          (h01 : x₀ ≠ y₁) (h10 : x₁ ≠ y₀) (hxy : x₀ ∈ Grid.cIoo y₀ y₁ ↔ x₁ ∈ Grid.cIoo y₀ y₁) :
          x₁ ∈ Grid.cIoo y₁ y₀ ↔ x₀ ∈ Grid.cIoo y₁ y₀ := by
        rw [show (x₁ ∈ Grid.cIoo y₁ y₀ ↔ x₁ ∉ Grid.cIoo y₀ y₁) from
            ⟨fun hx' ↦ Finset.disjoint_left.mp (Grid.disjoint_cIoo_swap y₁ y₀) hx',
              Grid.mem_cIoo_swap_of_notMem hy h10 h11⟩,
          show (x₀ ∈ Grid.cIoo y₁ y₀ ↔ x₀ ∉ Grid.cIoo y₀ y₁) from
            ⟨fun hx' ↦ Finset.disjoint_left.mp (Grid.disjoint_cIoo_swap y₁ y₀) hx',
              Grid.mem_cIoo_swap_of_notMem hy h00 h01⟩]
        exact hxy.symm.not
      rw [G.swapColumns_swapMarkings]
      exact G.swapMarkings.movesTo_swapColumns a
        ((G.swapMarkings.columnsNoninterleaving_iff a (finRotate n a)).mpr
          ⟨side (G.disjoint _) hOO hXX hOX hXO h1,
            side (G.disjoint _) hOO.symm hXX.symm (Ne.symm hXO) (Ne.symm hOX) h2⟩)

/-- Exchanging `O`- and `X`-markings sends an elementary row commutation to a grid-move
equivalence. -/
theorem IsRowCommutation.movesTo_swapMarkings {n : ℕ} {G G' : GridDiagram n}
    (h : IsRowCommutation G G') : MovesTo G.swapMarkings G'.swapMarkings := by
  rw [← movesTo_transpose, swapMarkings_transpose, swapMarkings_transpose]
  exact ((isColumnCommutation_transpose G G').mpr h).movesTo_swapMarkings

/-- Exchanging `O`- and `X`-markings sends any elementary commutation to a grid-move equivalence. -/
theorem IsCommutation.movesTo_swapMarkings {n : ℕ} {G G' : GridDiagram n}
    (h : IsCommutation G G') : MovesTo G.swapMarkings G'.swapMarkings :=
  ((isCommutation_iff G G').mp h).elim IsRowCommutation.movesTo_swapMarkings
    IsColumnCommutation.movesTo_swapMarkings

/-- Exchanging `O`- and `X`-markings sends any elementary grid move to a grid-move equivalence. -/
theorem IsMove.movesTo_swapMarkings {A B : Σ n, GridDiagram n} (h : IsMove A B) :
    MovesTo A.2.swapMarkings B.2.swapMarkings := by
  cases h with
  | cyclicRows h =>
    rcases h with rfl | rfl <;> rw [relabelRows_swapMarkings]
    · exact cyclicRows_movesTo _
    · exact (cyclicRows_movesTo _).symm
  | cyclicColumns h =>
    rcases h with rfl | rfl <;> rw [relabelColumns_swapMarkings]
    · exact cyclicColumns_movesTo _
    · exact (cyclicColumns_movesTo _).symm
  | commutation h => exact h.movesTo_swapMarkings
  | stabilization h => exact IsStabilization.movesTo ((isStabilization_swapMarkings _ _).mpr h)
  | destabilization h =>
    exact IsDestabilization.movesTo ((isDestabilization_swapMarkings _ _).mpr h)

/-- Exchanging `O`- and `X`-markings transports arbitrary sequences of grid moves. -/
theorem MovesTo.swapMarkings {n m : ℕ} {G : GridDiagram n} {G' : GridDiagram m}
    (h : MovesTo G G') : MovesTo G.swapMarkings G'.swapMarkings :=
  h.induction_on (motive := fun A B ↦ MovesTo A.2.swapMarkings B.2.swapMarkings)
    (fun hm ↦ hm.movesTo_swapMarkings) (fun _ ↦ .refl _) (fun _ ih ↦ ih.symm)
    (fun _ _ ih ih' ↦ ih.trans ih')

/-- Two marking-exchanged diagrams are move-equivalent if and only if the original diagrams are. -/
@[simp] theorem movesTo_swapMarkings {n m : ℕ} {G : GridDiagram n} {G' : GridDiagram m} :
    MovesTo G.swapMarkings G'.swapMarkings ↔ MovesTo G G' :=
  ⟨fun h ↦ by simpa only [swapMarkings_swapMarkings] using h.swapMarkings, MovesTo.swapMarkings⟩

/-- Reversing row coordinates of an `O`-stabilization reverses the inserted row. -/
theorem relabelRows_revPerm_stabilizeO {n : ℕ} (G : GridDiagram n) (c r : Fin (n + 1)) (s : Fin n) :
    (G.stabilizeO c r s).relabelRows Fin.revPerm =
      (G.relabelRows Fin.revPerm).stabilizeO c r.rev s := by
  ext1 <;> simp [relabelRows_O, relabelRows_X, GridState.relabelRows_revPerm_splitPoint,
    GridState.relabelRows_revPerm_insertPoint]

/-- Reversing row coordinates of an `X`-stabilization reverses the inserted row. -/
theorem relabelRows_revPerm_stabilizeX {n : ℕ} (G : GridDiagram n) (c r : Fin (n + 1)) (s : Fin n) :
    (G.stabilizeX c r s).relabelRows Fin.revPerm =
      (G.relabelRows Fin.revPerm).stabilizeX c r.rev s := by
  ext1 <;> simp [relabelRows_O, relabelRows_X, GridState.relabelRows_revPerm_splitPoint,
    GridState.relabelRows_revPerm_insertPoint]

private theorem relabelRows_revPerm_involutive {n : ℕ} (D : GridDiagram n) :
    (D.relabelRows Fin.revPerm).relabelRows Fin.revPerm = D := by ext c <;> simp [Fin.rev_rev]

private theorem relabelColumns_revPerm_involutive {n : ℕ} (D : GridDiagram n) :
    (D.relabelColumns Fin.revPerm).relabelColumns Fin.revPerm = D := by ext c <;> simp [Fin.rev_rev]

/-- Row reflection preserves `IsOStabilization`. -/
@[simp] theorem isOStabilization_relabelRows_revPerm {n : ℕ} (G : GridDiagram n)
    (G' : GridDiagram (n + 1)) :
    IsOStabilization (G.relabelRows Fin.revPerm) (G'.relabelRows Fin.revPerm) ↔
      IsOStabilization G G' := by
  have fwd {H : GridDiagram n} {H' : GridDiagram (n + 1)} (h : IsOStabilization H H') :
      IsOStabilization (H.relabelRows Fin.revPerm) (H'.relabelRows Fin.revPerm) := by
    obtain ⟨c, r, s, hc, hr, rfl⟩ := (isOStabilization_iff H H').mp h
    refine (isOStabilization_iff _ _).mpr
      ⟨c, r.rev, s, hc, ?_, H.relabelRows_revPerm_stabilizeO c r s⟩
    rw [relabelRows_O_apply, Fin.revPerm_apply, ← Fin.rev_succAbove]
    rcases hr with hr | hr
    · exact .inr (hr ▸ finRotate_rev_finRotate r)
    · left; conv_lhs => rw [← hr]; exact finRotate_rev_finRotate (r.succAbove (H.O s))
  exact ⟨fun h ↦ by simpa only [relabelRows_revPerm_involutive] using fwd h, fwd⟩

/-- Row reflection preserves `IsXStabilization`. -/
@[simp] theorem isXStabilization_relabelRows_revPerm {n : ℕ} (G : GridDiagram n)
    (G' : GridDiagram (n + 1)) :
    IsXStabilization (G.relabelRows Fin.revPerm) (G'.relabelRows Fin.revPerm) ↔
      IsXStabilization G G' := by
  simpa only [← relabelRows_swapMarkings, isOStabilization_swapMarkings] using
    isOStabilization_relabelRows_revPerm G.swapMarkings G'.swapMarkings

/-- Row reflection preserves `IsStabilization`. -/
@[simp] theorem isStabilization_relabelRows_revPerm {n : ℕ} (G : GridDiagram n)
    (G' : GridDiagram (n + 1)) :
    IsStabilization (G.relabelRows Fin.revPerm) (G'.relabelRows Fin.revPerm) ↔
      IsStabilization G G' := by
  simp only [isStabilization_iff, isOStabilization_relabelRows_revPerm,
    isXStabilization_relabelRows_revPerm]

/-- Row reflection preserves `IsDestabilization`. -/
@[simp] theorem isDestabilization_relabelRows_revPerm {n : ℕ} (G' : GridDiagram (n + 1))
    (G : GridDiagram n) :
    IsDestabilization (G'.relabelRows Fin.revPerm) (G.relabelRows Fin.revPerm) ↔
      IsDestabilization G' G := by
  simp only [isDestabilization_iff_isStabilization, isStabilization_relabelRows_revPerm]

/-- Row reflection preserves `IsRowCommutation`. -/
@[simp] theorem isRowCommutation_relabelRows_revPerm {n : ℕ} (G G' : GridDiagram n) :
    IsRowCommutation (G.relabelRows Fin.revPerm) (G'.relabelRows Fin.revPerm) ↔
      IsRowCommutation G G' := by
  have fwd {H H' : GridDiagram n} (h : IsRowCommutation H H') :
      IsRowCommutation (H.relabelRows Fin.revPerm) (H'.relabelRows Fin.revPerm) := by
    obtain ⟨a, ha, hnon, rfl⟩ := (isRowCommutation_iff H H').mp h
    let b := (finRotate n a).rev
    have hb_rot : finRotate n b = a.rev := finRotate_rev_finRotate a
    refine (isRowCommutation_iff _ _).mpr
      ⟨b, hb_rot ▸ fun h' ↦ ha (Fin.rev_injective h'.symm), ?_, ?_⟩
    · rw [hb_rot, rowsNoninterleaving_relabelRows, Fin.revPerm_symm, Fin.revPerm_apply,
        Fin.revPerm_apply, Fin.rev_rev, Fin.rev_rev, rowsNoninterleaving_comm]; exact hnon
    · have hperm (r : Fin n) : (Equiv.swap a (finRotate n a) r).rev =
          Equiv.swap b a.rev r.rev := by
        rw [Equiv.swap_comm b a.rev]
        simpa only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev, b] using
          congrArg (fun e : Equiv.Perm (Fin n) ↦ e r.rev)
            (revPerm_trans_swap_trans_revPerm a (finRotate n a))
      refine GridDiagram.ext (GridState.ext fun c ↦ ?_) (GridState.ext fun c ↦ ?_) <;>
        simp only [relabelRows_O_apply, relabelRows_X_apply, swapRows_O, swapRows_X,
          GridState.swapRows_apply, Fin.revPerm_apply, hb_rot, hperm]
  exact ⟨fun h ↦ by simpa only [relabelRows_revPerm_involutive] using fwd h, fwd⟩

/-- Column non-interleaving after row reflection is equivalent to column non-interleaving after
exchanging markings. -/
@[simp] theorem columnsNoninterleaving_relabelRows_revPerm {n : ℕ} (G : GridDiagram n)
    (a b : Fin n) : (G.relabelRows Fin.revPerm).ColumnsNoninterleaving a b ↔
      G.swapMarkings.ColumnsNoninterleaving a b := by
  rw [columnsNoninterleaving_iff, columnsNoninterleaving_iff]
  simpa only [mem_columnArc, relabelRows_O_apply, relabelRows_X_apply, swapMarkings_O,
    swapMarkings_X, Fin.revPerm_apply, Grid.noninterleaving_iff] using
    Grid.noninterleaving_rev (G.O a) (G.X a) (G.O b) (G.X b)

/-- Column commutation after row reflection is equivalent to column commutation after exchanging
markings. -/
@[simp] theorem isColumnCommutation_relabelRows_revPerm {n : ℕ} (G G' : GridDiagram n) :
    IsColumnCommutation (G.relabelRows Fin.revPerm) (G'.relabelRows Fin.revPerm) ↔
      IsColumnCommutation G.swapMarkings G'.swapMarkings := by
  rw [isColumnCommutation_iff, isColumnCommutation_iff]
  constructor
  · rintro ⟨a, ha, hnon, hs⟩
    refine ⟨a, ha, (G.columnsNoninterleaving_relabelRows_revPerm a _).mp hnon, ?_⟩
    have hcomm : (G.relabelRows Fin.revPerm).swapColumns a (finRotate n a) =
        (G.swapColumns a (finRotate n a)).relabelRows Fin.revPerm := by ext c <;> simp
    have h1 := congrArg (relabelRows Fin.revPerm) hs
    rw [hcomm, relabelRows_revPerm_involutive, relabelRows_revPerm_involutive] at h1
    rw [h1, ← G.swapColumns_swapMarkings]
  · rintro ⟨a, ha, hnon, hs⟩
    refine ⟨a, ha, (G.columnsNoninterleaving_relabelRows_revPerm a _).mpr hnon, ?_⟩
    have h1 := congrArg GridDiagram.swapMarkings hs
    rw [swapMarkings_swapMarkings, ← G.swapColumns_swapMarkings, swapMarkings_swapMarkings] at h1
    rw [h1]; rfl

/-- Row reflection sends any elementary commutation to a grid-move equivalence. -/
theorem IsCommutation.movesTo_relabelRows_revPerm {n : ℕ} {G G' : GridDiagram n}
    (h : IsCommutation G G') :
    MovesTo (G.relabelRows Fin.revPerm) (G'.relabelRows Fin.revPerm) := by
  rcases (isCommutation_iff G G').mp h with hrow | hcol
  · exact IsCommutation.movesTo
      ((isCommutation_iff _ _).mpr (.inl ((isRowCommutation_relabelRows_revPerm G G').mpr hrow)))
  · rw [← GridDiagram.movesTo_swapMarkings, relabelRows_swapMarkings, relabelRows_swapMarkings]
    refine IsCommutation.movesTo ((isCommutation_iff _ _).mpr (.inr ?_))
    rwa [isColumnCommutation_relabelRows_revPerm, swapMarkings_swapMarkings,
      swapMarkings_swapMarkings]

/-- Row reflection sends any elementary grid move to a grid-move equivalence. -/
theorem IsMove.movesTo_relabelRows_revPerm {A B : Σ n, GridDiagram n} (h : IsMove A B) :
    MovesTo (A.2.relabelRows Fin.revPerm) (B.2.relabelRows Fin.revPerm) := by
  have hcyc {n : ℕ} (H : GridDiagram n) :
      (H.relabelRows (finRotate n)).relabelRows Fin.revPerm =
        (H.relabelRows Fin.revPerm).relabelRows (finRotate n).symm := by
    ext c <;> simp only [relabelRows_O_apply, relabelRows_X_apply, Fin.revPerm_apply,
      rev_finRotate_eq_symm_rev]
  have hrot_symm {n : ℕ} (D : GridDiagram n) :
      (D.relabelRows (finRotate n).symm).relabelRows (finRotate n) = D := by
    rw [relabelRows_relabelRows, Equiv.symm_trans_self, relabelRows_refl]
  cases h with
  | cyclicRows h =>
    rcases h with rfl | rfl <;> rw [hcyc]
    · exact IsMove.movesTo (.cyclicRows (.inr (hrot_symm _).symm))
    · exact IsMove.movesTo (.cyclicRows (.inl (hrot_symm _).symm))
  | cyclicColumns h =>
    rcases h with rfl | rfl <;> rw [← relabelRows_relabelColumns]
    · exact cyclicColumns_movesTo _
    · exact (cyclicColumns_movesTo _).symm
  | commutation h => exact h.movesTo_relabelRows_revPerm
  | stabilization h =>
    exact IsStabilization.movesTo ((isStabilization_relabelRows_revPerm _ _).mpr h)
  | destabilization h =>
    exact IsDestabilization.movesTo ((isDestabilization_relabelRows_revPerm _ _).mpr h)

/-- Row reflection transports arbitrary sequences of grid moves. -/
theorem MovesTo.relabelRows_revPerm {n m : ℕ} {G : GridDiagram n} {G' : GridDiagram m}
    (h : MovesTo G G') : MovesTo (G.relabelRows Fin.revPerm) (G'.relabelRows Fin.revPerm) :=
  h.induction_on
    (motive := fun A B ↦ MovesTo (A.2.relabelRows Fin.revPerm) (B.2.relabelRows Fin.revPerm))
    (fun hm ↦ hm.movesTo_relabelRows_revPerm) (fun _ ↦ .refl _) (fun _ ih ↦ ih.symm)
    (fun _ _ ih ih' ↦ ih.trans ih')

/-- Two row-reflected diagrams are move-equivalent if and only if the original diagrams are. -/
@[simp] theorem movesTo_relabelRows_revPerm {n m : ℕ} {G : GridDiagram n} {G' : GridDiagram m} :
    MovesTo (G.relabelRows Fin.revPerm) (G'.relabelRows Fin.revPerm) ↔ MovesTo G G' :=
  ⟨fun h ↦ by simpa only [relabelRows_revPerm_involutive] using h.relabelRows_revPerm,
    MovesTo.relabelRows_revPerm⟩

/-- Column reflection transports arbitrary sequences of grid moves. -/
theorem MovesTo.relabelColumns_revPerm {n m : ℕ} {G : GridDiagram n} {G' : GridDiagram m}
    (h : MovesTo G G') :
    MovesTo (G.relabelColumns Fin.revPerm) (G'.relabelColumns Fin.revPerm) := by
  have htr {k} (D : GridDiagram k) :
      D.relabelColumns Fin.revPerm = (D.transpose.relabelRows Fin.revPerm).transpose := by
    rw [relabelRows_transpose, transpose_transpose]
  rw [htr G, htr G']; exact h.transpose.relabelRows_revPerm.transpose

/-- Column reflection sends any elementary grid move to a grid-move equivalence. -/
theorem IsMove.movesTo_relabelColumns_revPerm {A B : Σ n, GridDiagram n} (h : IsMove A B) :
    MovesTo (A.2.relabelColumns Fin.revPerm) (B.2.relabelColumns Fin.revPerm) :=
  h.movesTo.relabelColumns_revPerm

/-- Two column-reflected diagrams are move-equivalent if and only if the original diagrams are. -/
@[simp] theorem movesTo_relabelColumns_revPerm {n m : ℕ} {G : GridDiagram n} {G' : GridDiagram m} :
    MovesTo (G.relabelColumns Fin.revPerm) (G'.relabelColumns Fin.revPerm) ↔ MovesTo G G' :=
  ⟨fun h ↦ by simpa only [relabelColumns_revPerm_involutive] using h.relabelColumns_revPerm,
    MovesTo.relabelColumns_revPerm⟩

/-- Coordinate half-turn rotation transports arbitrary sequences of grid moves. -/
theorem MovesTo.rotate {n m : ℕ} {G : GridDiagram n} {G' : GridDiagram m}
    (h : MovesTo G G') : MovesTo G.rotate G'.rotate :=
  h.relabelColumns_revPerm.relabelRows_revPerm

/-- Coordinate half-turn rotation sends any elementary grid move to a grid-move equivalence. -/
theorem IsMove.movesTo_rotate {A B : Σ n, GridDiagram n} (h : IsMove A B) :
    MovesTo A.2.rotate B.2.rotate :=
  h.movesTo.rotate

/-- Two half-turn-rotated diagrams are move-equivalent if and only if the original diagrams are. -/
@[simp] theorem movesTo_rotate {n m : ℕ} {G : GridDiagram n} {G' : GridDiagram m} :
    MovesTo G.rotate G'.rotate ↔ MovesTo G G' :=
  ⟨fun h ↦ by simpa only [rotate_rotate] using h.rotate, MovesTo.rotate⟩

end GridDiagram

/-! ### Orientation reversal, half-turn rotation, and mirroring on `GridLink` -/

namespace GridLink

private theorem liftInvolution_rows (f : ∀ {k}, GridDiagram k → GridDiagram k)
    (hf : ∀ {n m} {G : GridDiagram n} {G' : GridDiagram m},
      G.MovesTo G' → (f G).MovesTo (f G')) {n : ℕ} (G : GridDiagram n) :
    (f G).toGridLink = (f (G.relabelRows (finRotate n))).toGridLink :=
  ((f G).toGridLink_eq_iff_movesTo).mpr (hf G.cyclicRows_movesTo)

private theorem liftInvolution_cols (f : ∀ {k}, GridDiagram k → GridDiagram k)
    (hf : ∀ {n m} {G : GridDiagram n} {G' : GridDiagram m},
      G.MovesTo G' → (f G).MovesTo (f G')) {n : ℕ} (G : GridDiagram n) :
    (f G).toGridLink = (f (G.relabelColumns (finRotate n))).toGridLink :=
  ((f G).toGridLink_eq_iff_movesTo).mpr (hf G.cyclicColumns_movesTo)

private theorem liftInvolution_comm (f : ∀ {k}, GridDiagram k → GridDiagram k)
    (hf : ∀ {n m} {G : GridDiagram n} {G' : GridDiagram m},
      G.MovesTo G' → (f G).MovesTo (f G')) {n : ℕ} {G G' : GridDiagram n}
    (h : G.IsCommutation G') : (f G).toGridLink = (f G').toGridLink :=
  ((f G).toGridLink_eq_iff_movesTo).mpr (hf h.movesTo)

private theorem liftInvolution_stab (f : ∀ {k}, GridDiagram k → GridDiagram k)
    (hf : ∀ {n m} {G : GridDiagram n} {G' : GridDiagram m},
      G.MovesTo G' → (f G).MovesTo (f G')) {n : ℕ} {G : GridDiagram n}
    {G' : GridDiagram (n + 1)} (h : G.IsStabilization G') :
    (f G).toGridLink = (f G').toGridLink :=
  ((f G).toGridLink_eq_iff_movesTo).mpr (hf h.movesTo)

/-- Orientation reversal of a grid link, induced by exchanging `O`- and `X`-markings on any
presenting grid diagram. -/
def reverse : GridLink → GridLink :=
  GridLink.lift (fun _ G ↦ G.swapMarkings.toGridLink)
    (liftInvolution_rows GridDiagram.swapMarkings fun h ↦ h.swapMarkings)
    (liftInvolution_cols GridDiagram.swapMarkings fun h ↦ h.swapMarkings)
    (liftInvolution_comm GridDiagram.swapMarkings fun h ↦ h.swapMarkings)
    (liftInvolution_stab GridDiagram.swapMarkings fun h ↦ h.swapMarkings)

/-- Evaluating `GridLink.reverse` on a presenting diagram exchanges its markings. -/
@[simp] theorem reverse_toGridLink {n : ℕ} (G : GridDiagram n) :
    G.toGridLink.reverse = G.swapMarkings.toGridLink :=
  lift_toGridLink _
    (liftInvolution_rows GridDiagram.swapMarkings fun h ↦ h.swapMarkings)
    (liftInvolution_cols GridDiagram.swapMarkings fun h ↦ h.swapMarkings)
    (liftInvolution_comm GridDiagram.swapMarkings fun h ↦ h.swapMarkings)
    (liftInvolution_stab GridDiagram.swapMarkings fun h ↦ h.swapMarkings) G

/-- Orientation reversal on `GridLink` is involutive. -/
@[simp] theorem reverse_reverse (L : GridLink) : L.reverse.reverse = L := by
  induction L using GridLink.ind with | h G => simp

/-- Orientation reversal preserves the link component count. -/
@[simp] theorem componentCount_reverse (L : GridLink) :
    L.reverse.componentCount = L.componentCount := by
  induction L using GridLink.ind with | h G => simp [GridDiagram.componentCount_swapMarkings]

/-- Orientation reversal preserves being a knot. -/
@[simp] theorem isKnot_reverse {L : GridLink} : L.reverse.IsKnot ↔ L.IsKnot := by
  simp only [isKnot_def, componentCount_reverse]

/-- Orientation reversal packaged as an equivalence on `GridLink`. -/
def reverseEquiv : GridLink ≃ GridLink := Function.Involutive.toPerm reverse reverse_reverse

/-- Forward application of `GridLink.reverseEquiv`. -/
@[simp] theorem reverseEquiv_apply (L : GridLink) : reverseEquiv L = L.reverse := (rfl)

/-- Inverse application of `GridLink.reverseEquiv`. -/
@[simp] theorem reverseEquiv_symm_apply (L : GridLink) : reverseEquiv.symm L = L.reverse := (rfl)

/-- Orientation reversal on `GridLink` is injective. -/
@[simp] theorem reverse_inj {L L' : GridLink} : L.reverse = L'.reverse ↔ L = L' :=
  reverseEquiv.injective.eq_iff

/-- Orientation reversal fixes `GridLink.unknot`. -/
@[simp] theorem reverse_unknot : unknot.reverse = unknot := by
  have h : (GridDiagram.unknot 0).swapMarkings =
      (GridDiagram.unknot 0).relabelColumns (finRotate 2) :=
    GridDiagram.ext (GridState.ext fun c ↦ by
      rw [GridDiagram.swapMarkings_O, GridDiagram.relabelColumns_O_apply,
        GridDiagram.unknot_O_apply, GridDiagram.unknot_X_apply]; fin_cases c <;> decide)
      (GridState.ext fun c ↦ by
        rw [GridDiagram.swapMarkings_X, GridDiagram.relabelColumns_X_apply,
          GridDiagram.unknot_O_apply, GridDiagram.unknot_X_apply]; fin_cases c <;> decide)
  rw [← GridDiagram.toGridLink_unknot 0, reverse_toGridLink, h,
    ← (GridDiagram.unknot 0).cyclicColumns_toGridLink_eq]

/-- Coordinate half-turn rotation of a grid link, induced by `GridDiagram.rotate` on any
presenting grid diagram. -/
def rotate : GridLink → GridLink :=
  GridLink.lift (fun _ G ↦ G.rotate.toGridLink)
    (liftInvolution_rows GridDiagram.rotate fun h ↦ h.rotate)
    (liftInvolution_cols GridDiagram.rotate fun h ↦ h.rotate)
    (liftInvolution_comm GridDiagram.rotate fun h ↦ h.rotate)
    (liftInvolution_stab GridDiagram.rotate fun h ↦ h.rotate)

/-- Evaluating `GridLink.rotate` on a presenting diagram rotates the diagram by a half turn. -/
@[simp] theorem rotate_toGridLink {n : ℕ} (G : GridDiagram n) :
    G.toGridLink.rotate = G.rotate.toGridLink :=
  lift_toGridLink _
    (liftInvolution_rows GridDiagram.rotate fun h ↦ h.rotate)
    (liftInvolution_cols GridDiagram.rotate fun h ↦ h.rotate)
    (liftInvolution_comm GridDiagram.rotate fun h ↦ h.rotate)
    (liftInvolution_stab GridDiagram.rotate fun h ↦ h.rotate) G

/-- Coordinate half-turn rotation on `GridLink` is involutive. -/
@[simp] theorem rotate_rotate (L : GridLink) : L.rotate.rotate = L := by
  induction L using GridLink.ind with | h G => simp

/-- Coordinate half-turn rotation preserves the link component count. -/
@[simp] theorem componentCount_rotate (L : GridLink) :
    L.rotate.componentCount = L.componentCount := by
  induction L using GridLink.ind with | h G => simp [GridDiagram.componentCount_rotate]

/-- Coordinate half-turn rotation preserves being a knot. -/
@[simp] theorem isKnot_rotate {L : GridLink} : L.rotate.IsKnot ↔ L.IsKnot := by
  simp only [isKnot_def, componentCount_rotate]

/-- Half-turn rotation packaged as an equivalence on `GridLink`. -/
def rotateEquiv : GridLink ≃ GridLink := Function.Involutive.toPerm rotate rotate_rotate

/-- Forward application of `GridLink.rotateEquiv`. -/
@[simp] theorem rotateEquiv_apply (L : GridLink) : rotateEquiv L = L.rotate := (rfl)

/-- Inverse application of `GridLink.rotateEquiv`. -/
@[simp] theorem rotateEquiv_symm_apply (L : GridLink) : rotateEquiv.symm L = L.rotate := (rfl)

/-- Coordinate half-turn rotation on `GridLink` is injective. -/
@[simp] theorem rotate_inj {L L' : GridLink} : L.rotate = L'.rotate ↔ L = L' :=
  rotateEquiv.injective.eq_iff

/-- Coordinate half-turn rotation fixes `GridLink.unknot`. -/
@[simp] theorem rotate_unknot : unknot.rotate = unknot := by
  have h : (GridDiagram.unknot 0).rotate = GridDiagram.unknot 0 :=
    GridDiagram.ext (GridState.ext fun c ↦ by
      rw [GridDiagram.rotate_O, GridState.rotate_apply, GridDiagram.unknot_O_apply,
        GridDiagram.unknot_O_apply, Fin.rev_rev])
      (GridState.ext fun c ↦ by
        rw [GridDiagram.rotate_X, GridState.rotate_apply, GridDiagram.unknot_X_apply,
          GridDiagram.unknot_X_apply]; fin_cases c <;> decide)
  rw [← GridDiagram.toGridLink_unknot 0, rotate_toGridLink, h]

/-- Planar mirroring of a grid link, induced by reversing row coordinates
`G.relabelRows Fin.revPerm` on any presenting grid diagram. -/
def mirror : GridLink → GridLink :=
  GridLink.lift (fun _ G ↦ (G.relabelRows Fin.revPerm).toGridLink)
    (liftInvolution_rows (GridDiagram.relabelRows Fin.revPerm) fun h ↦ h.relabelRows_revPerm)
    (liftInvolution_cols (GridDiagram.relabelRows Fin.revPerm) fun h ↦ h.relabelRows_revPerm)
    (liftInvolution_comm (GridDiagram.relabelRows Fin.revPerm) fun h ↦ h.relabelRows_revPerm)
    (liftInvolution_stab (GridDiagram.relabelRows Fin.revPerm) fun h ↦ h.relabelRows_revPerm)

/-- Evaluating `GridLink.mirror` on a presenting diagram reverses its row coordinates. -/
@[simp] theorem mirror_toGridLink {n : ℕ} (G : GridDiagram n) :
    G.toGridLink.mirror = (G.relabelRows Fin.revPerm).toGridLink :=
  lift_toGridLink _
    (liftInvolution_rows (GridDiagram.relabelRows Fin.revPerm) fun h ↦ h.relabelRows_revPerm)
    (liftInvolution_cols (GridDiagram.relabelRows Fin.revPerm) fun h ↦ h.relabelRows_revPerm)
    (liftInvolution_comm (GridDiagram.relabelRows Fin.revPerm) fun h ↦ h.relabelRows_revPerm)
    (liftInvolution_stab (GridDiagram.relabelRows Fin.revPerm) fun h ↦ h.relabelRows_revPerm) G

/-- Planar mirroring on `GridLink` is involutive. -/
@[simp] theorem mirror_mirror (L : GridLink) : L.mirror.mirror = L := by
  induction L using GridLink.ind with
  | h G =>
    have hid : (G.relabelRows Fin.revPerm).relabelRows Fin.revPerm = G := by
      ext c <;> simp [Fin.rev_rev]
    simp [hid]

/-- Planar mirroring preserves the link component count. -/
@[simp] theorem componentCount_mirror (L : GridLink) :
    L.mirror.componentCount = L.componentCount := by
  induction L using GridLink.ind with | h G => simp [GridDiagram.componentCount_relabelRows]

/-- Planar mirroring preserves being a knot. -/
@[simp] theorem isKnot_mirror {L : GridLink} : L.mirror.IsKnot ↔ L.IsKnot := by
  simp only [isKnot_def, componentCount_mirror]

/-- Planar mirroring packaged as an equivalence on `GridLink`. -/
def mirrorEquiv : GridLink ≃ GridLink := Function.Involutive.toPerm mirror mirror_mirror

/-- Forward application of `GridLink.mirrorEquiv`. -/
@[simp] theorem mirrorEquiv_apply (L : GridLink) : mirrorEquiv L = L.mirror := (rfl)

/-- Inverse application of `GridLink.mirrorEquiv`. -/
@[simp] theorem mirrorEquiv_symm_apply (L : GridLink) : mirrorEquiv.symm L = L.mirror := (rfl)

/-- Planar mirroring on `GridLink` is injective. -/
@[simp] theorem mirror_inj {L L' : GridLink} : L.mirror = L'.mirror ↔ L = L' :=
  mirrorEquiv.injective.eq_iff

/-- Planar mirroring fixes `GridLink.unknot`. -/
@[simp] theorem mirror_unknot : unknot.mirror = unknot := by
  have h : (GridDiagram.unknot 0).relabelRows Fin.revPerm =
      (GridDiagram.unknot 0).relabelRows (finRotate 2) :=
    GridDiagram.ext (GridState.ext fun c ↦ by
      rw [GridDiagram.relabelRows_O_apply, GridDiagram.relabelRows_O_apply,
        GridDiagram.unknot_O_apply]; fin_cases c <;> decide)
      (GridState.ext fun c ↦ by
        rw [GridDiagram.relabelRows_X_apply, GridDiagram.relabelRows_X_apply,
          GridDiagram.unknot_X_apply]; fin_cases c <;> decide)
  rw [← GridDiagram.toGridLink_unknot 0, mirror_toGridLink, h,
    ← (GridDiagram.unknot 0).cyclicRows_toGridLink_eq]

/-- Column reflection on a grid diagram represents the rotated mirror of its grid link. -/
theorem toGridLink_relabelColumns_revPerm {n : ℕ} (G : GridDiagram n) :
    (G.relabelColumns Fin.revPerm).toGridLink = G.toGridLink.mirror.rotate := by
  rw [mirror_toGridLink, rotate_toGridLink]
  congr 1; ext c <;> simp [Fin.rev_rev]

/-- Orientation reversal commutes with diagonal transposition on `GridLink`. -/
theorem reverse_transpose (L : GridLink) : L.transpose.reverse = L.reverse.transpose := by
  induction L using GridLink.ind with | h G => simp [GridDiagram.swapMarkings_transpose]

/-- Half-turn rotation commutes with diagonal transposition on `GridLink`. -/
theorem rotate_transpose (L : GridLink) : L.transpose.rotate = L.rotate.transpose := by
  induction L using GridLink.ind with | h G => simp [GridDiagram.transpose_rotate]

/-- Half-turn rotation commutes with orientation reversal on `GridLink`. -/
theorem rotate_reverse (L : GridLink) : L.reverse.rotate = L.rotate.reverse := by
  induction L using GridLink.ind with | h G => simp [GridDiagram.swapMarkings_rotate]

/-- Planar mirroring commutes with orientation reversal on `GridLink`. -/
theorem mirror_reverse (L : GridLink) : L.reverse.mirror = L.mirror.reverse := by
  induction L using GridLink.ind with | h G => simp [GridDiagram.relabelRows_swapMarkings]

/-- Planar mirroring commutes with half-turn rotation on `GridLink`. -/
theorem mirror_rotate (L : GridLink) : L.rotate.mirror = L.mirror.rotate := by
  induction L using GridLink.ind with
  | h G =>
    simp only [rotate_toGridLink, mirror_toGridLink]
    have heq : G.rotate.relabelRows Fin.revPerm = (G.relabelRows Fin.revPerm).rotate := by
      ext c <;> simp [Fin.rev_rev]
    rw [heq]

/-- Transposing the planar mirror of a grid link equals rotating the planar mirror of its
transpose: `(L.mirror).transpose = L.transpose.mirror.rotate`. -/
theorem mirror_transpose (L : GridLink) : L.mirror.transpose = L.transpose.mirror.rotate := by
  induction L using GridLink.ind with
  | h G =>
    rw [mirror_toGridLink, transpose_toGridLink, GridDiagram.relabelRows_transpose,
      toGridLink_relabelColumns_revPerm, transpose_toGridLink]

end GridLink

namespace GridLink.IsKnot

variable {L : GridLink} (hL : L.IsKnot) (K : Type*) [CommRing K] [CharP K 2]

/-- Half-turn rotation preserves the concordance invariant `τ` of a grid knot over any commutative
ring of characteristic two. -/
@[simp] theorem tau_rotate : (GridLink.isKnot_rotate.mpr hL).tau K = hL.tau K := by
  obtain ⟨⟨n, G⟩, rfl⟩ := L.exists_gridDiagram
  have hG : G.IsKnot := (isKnot_toGridLink G).mp hL
  rw [tau_eq_of_toGridLink_eq _ K ((G.isKnot_rotate).mpr hG) (rotate_toGridLink G).symm,
    tau_eq_of_toGridLink_eq hL K hG rfl]
  exact (hG.unblockedHomologyIsomorphic_rotate K).tau_eq.symm

end GridLink.IsKnot

/-! ### Symmetries of the alternating Alexander state sum -/

namespace GridDiagram

section StateSum

variable {n : ℕ} (G : GridDiagram n)

/-- Cyclic row shift leaves the alternating Alexander state sum invariant. -/
@[simp] theorem stateSum_relabelRows_finRotate :
    (G.relabelRows (finRotate n)).stateSum = G.stateSum := by
  rw [stateSum_def, stateSum_def]
  let e : GridState n ≃ GridState n :=
    ⟨GridState.relabelRows (finRotate n), GridState.relabelRows (finRotate n).symm,
      fun x ↦ by ext c; simp, fun x ↦ by ext c; simp⟩
  refine (Fintype.sum_equiv e _ _ fun x ↦ ?_).symm
  have hm :
      (G.relabelRows (finRotate n)).maslovOℤ (x.relabelRows (finRotate n)) = G.maslovOℤ x := by
    have h := G.maslovO_relabelRows_finRotate x
    rw [maslovO_eq_intCast, maslovO_eq_intCast] at h; exact_mod_cast h
  have ha : (G.relabelRows (finRotate n)).alexanderTwoℤ (x.relabelRows (finRotate n)) =
      G.alexanderTwoℤ x := by
    have h := congrArg (2 * ·) (G.alexander_relabelRows_finRotate x)
    rw [two_mul_alexander_eq_intCast, two_mul_alexander_eq_intCast] at h; exact_mod_cast h
  simp only [e, Equiv.coe_fn_mk, hm, ha]

/-- Cyclic column shift leaves the alternating Alexander state sum invariant. -/
@[simp] theorem stateSum_relabelColumns_finRotate :
    (G.relabelColumns (finRotate n)).stateSum = G.stateSum := by
  rw [stateSum_def, stateSum_def]
  let e : GridState n ≃ GridState n :=
    ⟨GridState.relabelColumns (finRotate n), GridState.relabelColumns (finRotate n).symm,
      fun x ↦ by ext c; simp, fun x ↦ by ext c; simp⟩
  refine (Fintype.sum_equiv e _ _ fun x ↦ ?_).symm
  have hm : (G.relabelColumns (finRotate n)).maslovOℤ (x.relabelColumns (finRotate n)) =
      G.maslovOℤ x := by
    have h := G.maslovO_relabelColumns_finRotate x
    rw [maslovO_eq_intCast, maslovO_eq_intCast] at h; exact_mod_cast h
  have ha : (G.relabelColumns (finRotate n)).alexanderTwoℤ (x.relabelColumns (finRotate n)) =
      G.alexanderTwoℤ x := by
    have h := congrArg (2 * ·) (G.alexander_relabelColumns_finRotate x)
    rw [two_mul_alexander_eq_intCast, two_mul_alexander_eq_intCast] at h; exact_mod_cast h
  simp only [e, Equiv.coe_fn_mk, hm, ha]

/-- Diagonal transposition leaves the alternating Alexander state sum invariant. -/
@[simp] theorem stateSum_transpose : G.transpose.stateSum = G.stateSum := by
  rw [stateSum_def, stateSum_def]
  let e : GridState n ≃ GridState n :=
    Function.Involutive.toPerm GridState.transpose fun x ↦ x.transpose_transpose
  refine (Fintype.sum_equiv e _ _ fun x ↦ ?_).symm
  have he : e x = x.transpose := rfl
  rw [he, maslovOℤ_transpose, alexanderTwoℤ_transpose]

/-- Coordinate half-turn rotation leaves the alternating Alexander state sum invariant. -/
@[simp] theorem stateSum_rotate : G.rotate.stateSum = G.stateSum := by
  rw [stateSum_def, stateSum_def]
  let e := Function.Involutive.toPerm (GridState.halfTurn (n := n)) GridState.halfTurn_involutive
  refine (Fintype.sum_equiv e _ _ fun x ↦ ?_).symm
  have ha : G.rotate.alexanderTwoℤ x.halfTurn = G.alexanderTwoℤ x := by
    have h := congrArg (2 * ·) (G.alexander_rotate_halfTurn x)
    rw [two_mul_alexander_eq_intCast, two_mul_alexander_eq_intCast] at h; exact_mod_cast h
  have he : e x = x.halfTurn := rfl
  rw [he, maslovOℤ_rotate_halfTurn, ha]

/-- Marking exchange transforms the alternating Alexander state sum by `LaurentPolynomial.invert`
(`T k ↦ T (-k)`) up to `((n : ℤ) + G.componentCount).negOnePow` and `T (-2 * ((n : ℤ) - 1))`. -/
theorem stateSum_swapMarkings :
    G.swapMarkings.stateSum =
      ((n : ℤ) + G.componentCount).negOnePow •
        (T (-2 * ((n : ℤ) - 1)) * invert G.stateSum) := by
  rw [stateSum_def, stateSum_def, map_sum, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsign : (G.swapMarkings.maslovOℤ x).negOnePow =
      ((n : ℤ) + G.componentCount).negOnePow * (G.maslovOℤ x).negOnePow := by
    rw [maslovOℤ_swapMarkings, negOnePow_maslovXℤ, negOnePow_maslovOℤ, ← G.sign_O_mul_sign_X]
    calc Equiv.Perm.sign x.toPerm * Equiv.Perm.sign G.X.toPerm * ((n : ℤ) + 1).negOnePow
        = (Equiv.Perm.sign G.O.toPerm * Equiv.Perm.sign G.O.toPerm) *
            Equiv.Perm.sign x.toPerm * Equiv.Perm.sign G.X.toPerm * ((n : ℤ) + 1).negOnePow := by
          rw [Int.units_mul_self, one_mul]
      _ = (Equiv.Perm.sign G.O.toPerm * Equiv.Perm.sign G.X.toPerm) *
            (Equiv.Perm.sign x.toPerm * Equiv.Perm.sign G.O.toPerm * ((n : ℤ) + 1).negOnePow) := by
          ac_rfl
  rw [hsign, alexanderTwoℤ_swapMarkings,
    show -G.alexanderTwoℤ x - 2 * ((n : ℤ) - 1) = -2 * ((n : ℤ) - 1) + -G.alexanderTwoℤ x by ring,
    T_add, Units.smul_def, Units.smul_def, Units.smul_def, map_zsmul, invert_T, zsmul_eq_mul,
    zsmul_eq_mul, zsmul_eq_mul, Units.val_mul, Int.cast_mul]; ring

/-- On any grid diagram with an odd number of link components, marking exchange transforms
`G.stateSum` by `((n : ℤ) - 1).negOnePow • (T (-2 * ((n : ℤ) - 1)) * invert G.stateSum)`. -/
theorem stateSum_swapMarkings_of_odd_componentCount {G : GridDiagram n}
    (hG : Odd G.componentCount) :
    G.swapMarkings.stateSum =
      ((n : ℤ) - 1).negOnePow • (T (-2 * ((n : ℤ) - 1)) * invert G.stateSum) := by
  obtain ⟨k, hk⟩ := hG
  rw [G.stateSum_swapMarkings, show ((n : ℤ) + G.componentCount).negOnePow =
    ((n : ℤ) - 1).negOnePow from (Int.negOnePow_eq_iff _ _).mpr ⟨k + 1, by push_cast [hk]; ring⟩]

/-- Specialization of `stateSum_swapMarkings_of_odd_componentCount` to knot grid diagrams. -/
theorem IsKnot.stateSum_swapMarkings {G : GridDiagram n} (hG : G.IsKnot) :
    G.swapMarkings.stateSum =
      ((n : ℤ) - 1).negOnePow • (T (-2 * ((n : ℤ) - 1)) * invert G.stateSum) :=
  stateSum_swapMarkings_of_odd_componentCount hG.toOddComponentGridDiagram.2

end StateSum

/-- Factored alternating Alexander state sum of the `4 × 4` Hopf link grid `torusLink 1 1`. -/
theorem stateSum_torusLink_one_one :
    (torusLink 1 1).stateSum = -T 1 * (1 - T (-2)) ^ 4 := by
  have hw : (torusLink 1 1).weightMatrix = Matrix.of
      ![![1, 1, 1, 1], ![1, T (-2), T (-2), 1],
        ![1, T (-2), T (-2) ^ 2, T (-2)], ![1, 1, T (-2), T (-2)]] := by
    ext c r
    have hval : (torusLink 1 1).alexanderTwoWeight c r = Matrix.of
        ![![0, 0, 0, 0], ![0, -2, -2, 0], ![0, -2, -4, -2], ![0, 0, -2, -2]] c r := by
      simp only [alexanderTwoWeight_def, GridState.JNumCenterAt_eq_card, torusLink_O_apply,
        torusLink_X_apply, Matrix.of_apply]; fin_cases c <;> fin_cases r <;> decide
    rw [weightMatrix_apply, hval]; fin_cases c <;> fin_cases r <;> norm_num [T_pow]
  have hsh : (torusLink 1 1).alexanderTwoShift = 1 := by
    simp only [alexanderTwoShift_def, OSet_def, XSet_def, GridState.I_self_pointSet_eq_card,
      torusLink_O_apply, torusLink_X_apply]; decide
  have hsign : Equiv.Perm.sign (torusLink 1 1).O.toPerm *
      (((1 + 1 + (1 + 1) : ℕ) : ℤ) + 1).negOnePow = -1 := by
    rw [torusLink_O_toPerm, Equiv.Perm.sign_one, one_mul]; decide
  rw [stateSum_eq_smul_T_mul_det_weightMatrix, hsign, Units.neg_smul, one_smul, hsh, hw]
  have hdet : (Matrix.of ![![1, 1, 1, 1], ![1, T (-2), T (-2), 1],
      ![1, T (-2), T (-2) ^ 2, T (-2)], ![1, 1, T (-2), T (-2)]] :
      Matrix (Fin 4) (Fin 4) ℤ[T;T⁻¹]).det = (1 - T (-2)) ^ 4 := by
    generalize (T (-2) : ℤ[T;T⁻¹]) = z
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove]; ring
  rw [hdet, neg_mul]

/-- Sharpness witness for the component-count parity factor in `stateSum_swapMarkings`: on the
two-component `4 × 4` Hopf link grid `torusLink 1 1`, replacing `((n : ℤ) + G.componentCount)` by
`((n : ℤ) - 1)` flips the sign of a nonzero state sum and fails. -/
theorem stateSum_swapMarkings_ne_negOnePow_sub_one_smul_torusLink_one_one :
    (torusLink 1 1).swapMarkings.stateSum ≠
      (((1 + 1 + (1 + 1) : ℕ) : ℤ) - 1).negOnePow •
        (T (-2 * (((1 + 1 + (1 + 1) : ℕ) : ℤ) - 1)) * invert (torusLink 1 1).stateSum) := by
  intro h
  have h1 : (((1 + 1 + (1 + 1) : ℕ) : ℤ) + (2 : ℕ)).negOnePow = (1 : ℤˣ) := by decide
  have h2 : (((1 + 1 + (1 + 1) : ℕ) : ℤ) - 1).negOnePow = (-1 : ℤˣ) := by decide
  rw [stateSum_swapMarkings, componentCount_torusLink_one_one, h1, h2, one_smul,
    Units.neg_smul, one_smul] at h
  have hss_ne : (torusLink 1 1).stateSum ≠ 0 := by
    rw [stateSum_torusLink_one_one]
    exact mul_ne_zero (neg_ne_zero.mpr (IsUnit.ne_zero (isUnit_T 1)))
      (pow_ne_zero 4 (by rw [← T_zero]; exact T_sub_T_ne_zero (by decide)))
  set P := T (-2 * (((1 + 1 + (1 + 1) : ℕ) : ℤ) - 1)) * invert (torusLink 1 1).stateSum
  have hP_ne : P ≠ 0 := mul_ne_zero (IsUnit.ne_zero (isUnit_T _))
    ((map_ne_zero_iff invert invert.injective).mpr hss_ne)
  obtain ⟨k, hk⟩ : ∃ k, P.coeff k ≠ 0 := by
    by_contra! hall; exact hP_ne (AddMonoidAlgebra.coeff_injective (Finsupp.ext hall))
  have hck := congrArg (fun q : ℤ[T;T⁻¹] ↦ q.coeff k) h
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply] at hck; omega

end GridDiagram

end TauCeti
