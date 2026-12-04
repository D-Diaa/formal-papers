module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import PaperLib.Optimization.Conic.GraphSparsity

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Chordal Semidefinite Matrix Decomposition and Sharpness Witnesses

This module proves the Agler–Helton–McCullough–Rodman / Zheng chordal positive-semidefinite (and
negative-semidefinite) matrix decomposition theorem on canonical `SimpleGraph` and `Matrix`
carriers, together with a concrete decomposition witness on `SimpleGraph.diamondGraph` and the
classic four-cycle counterexample establishing sharpness of the chordality hypothesis:

1. **Agler–Helton–McCullough–Rodman / Zheng chordal decomposition
   (`thm:opt-cd-agler-decomposition`)**:
   - `Optimization.isGraphSparse_and_posSemidef_iff_exists_sum_cliqueProj`: for a finite chordal
     simple graph `G`, `X` is `G`-sparse and positive semidefinite iff `X` decomposes as a sum of
     clique projections of positive-semidefinite matrices indexed by `G.maximalCliquesFinset`.
   - `Optimization.isGraphSparse_and_negSemidef_iff_exists_sum_cliqueProj`: dual
     negative-semidefinite decomposition (`(-X).PosSemidef`).
   - `Optimization.isGraphSparse_and_posSemidef_iff_exists_sum_orderedCliqueProj` and
     `Optimization.isGraphSparse_and_negSemidef_iff_exists_sum_orderedCliqueProj`: reindexed
     decompositions along injective enumerations of `G.maximalCliquesFinset` on linearly ordered
     vertex types.
   - `Optimization.isEdgeSparse_and_posSemidef_iff_exists_sum_orderedCliqueProj` and
     `Optimization.isEdgeSparse_and_negSemidef_iff_exists_sum_orderedCliqueProj`: specializations
     to reflexive symmetric edge patterns `E : Set (V × V)` with chordal support graph
     `Optimization.edgeSimpleGraph E hE`.
2. **Concrete decomposition witness and four-cycle sharpness counterexample
   (`prop:opt-cd-witnesses-sharpness`)**:
   - `Optimization.diamondGraphWitnessMatrix`: explicit `4 × 4` positive-semidefinite matrix
     supported on `SimpleGraph.diamondGraph` decomposing into rank-one positive-semidefinite
     summands on maximal cliques `{0, 1, 2}` and `{1, 2, 3}`.
   - `Optimization.cycleGraphFourCounterexampleMatrix`: explicit `4 × 4` positive-semidefinite
     matrix supported on the non-chordal four-cycle `cycleGraph 4` admitting no
     positive-semidefinite decomposition over `(cycleGraph 4).maximalCliquesFinset`.

All results are proved under standard Lean axioms.

## Main declarations

- `Optimization.isGraphSparse_and_posSemidef_iff_exists_sum_cliqueProj`,
  `Optimization.isGraphSparse_and_negSemidef_iff_exists_sum_cliqueProj`
- `Optimization.isGraphSparse_and_posSemidef_iff_exists_sum_orderedCliqueProj`,
  `Optimization.isGraphSparse_and_negSemidef_iff_exists_sum_orderedCliqueProj`
- `Optimization.isEdgeSparse_and_posSemidef_iff_exists_sum_orderedCliqueProj`,
  `Optimization.isEdgeSparse_and_negSemidef_iff_exists_sum_orderedCliqueProj`
- `Optimization.diamondGraphWitnessMatrix`, `Optimization.posSemidef_diamondGraphWitnessMatrix`,
  `Optimization.diamondGraphWitnessMatrix_eq_sum_orderedCliqueProj`
- `Optimization.cycleGraphFourCounterexampleMatrix`,
  `Optimization.posSemidef_cycleGraphFourCounterexampleMatrix`,
  `Optimization.not_exists_clique_decomp_cycleGraphFourCounterexampleMatrix`
-/

public section

open Matrix SimpleGraph
open scoped BigOperators

namespace Optimization

section ChordalDecomposition

/-! ### 1. Agler–Helton–McCullough–Rodman / Zheng Chordal Decomposition -/

/-- Entrywise evaluation of `List.sum` of matrices. -/
private lemma list_sum_matrix_apply {α V : Type*} (l : List α) (f : α → Matrix V V ℝ) (u w : V) :
    (l.map f).sum u w = (l.map fun p ↦ f p u w).sum := by
  induction l with
  | nil => simp
  | cons p ps ih => simp [ih]

/-- Closed neighborhood of a simplicial vertex `v` is a clique in `G`. -/
private lemma isClique_insert_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (hv : G.IsSimplicial v) :
    G.IsClique ((insert v (G.neighborFinset v) : Finset V) : Set V) := by
  intro a ha b hb hab
  simp only [Finset.coe_insert, coe_neighborFinset, Set.mem_insert_iff,
    mem_neighborSet] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact (hab rfl).elim
  · exact hb
  · exact ha.symm
  · exact hv ha hb hab

/-- Lifting a clique-supported PSD summand from an induced subgraph `G.induce U` back to `G`. -/
private def liftInducedSummand {V : Type*} (U : Set V)
    (p : Σ S : Finset U, Matrix (S : Set U) (S : Set U) ℝ) :
    Σ S' : Finset V, Matrix (S' : Set V) (S' : Set V) ℝ :=
  let emb : U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let S' : Finset V := p.1.map emb
  let eS : (S' : Set V) ≃ (p.1 : Set U) :=
    { toFun := fun x ↦
        ⟨⟨x.1, by
          obtain ⟨u, _, hux⟩ := Finset.mem_map.mp x.2
          exact hux ▸ u.2⟩,
         by
          obtain ⟨u, huS, hux⟩ := Finset.mem_map.mp x.2
          have hu_eq :
              (⟨x.1, by obtain ⟨w, _, hwx⟩ := Finset.mem_map.mp x.2; exact hwx ▸ w.2⟩ : U) = u :=
            Subtype.ext hux.symm
          rw [hu_eq]
          exact huS⟩
      invFun := fun y ↦ ⟨y.1.1, Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  ⟨S', p.2.submatrix eS eS⟩

/-- Specification of `liftInducedSummand`. -/
private lemma liftInducedSummand_spec {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {U : Set V} [DecidablePred (· ∈ U)]
    (p : Σ S : Finset U, Matrix (S : Set U) (S : Set U) ℝ)
    (hp_cl : (G.induce U).IsClique (p.1 : Set U)) (hp_psd : p.2.PosSemidef) :
    G.IsClique ((liftInducedSummand U p).1 : Set V) ∧
    (liftInducedSummand U p).2.PosSemidef ∧
    ∀ u w : V,
      ((cliqueProj ((liftInducedSummand U p).1 : Set V))ᵀ * (liftInducedSummand U p).2 *
        cliqueProj ((liftInducedSummand U p).1 : Set V)) u w =
      if hu : u ∈ U then
        if hw : w ∈ U then
          ((cliqueProj (p.1 : Set U))ᵀ * p.2 * cliqueProj (p.1 : Set U)) ⟨u, hu⟩ ⟨w, hw⟩
        else 0
      else 0 := by
  let _ : DecidablePred (· ∈ ((liftInducedSummand U p).1 : Set V)) := Classical.decPred _
  let _ : DecidablePred (· ∈ (p.1 : Set U)) := Classical.decPred _
  refine ⟨?_, hp_psd.submatrix _, fun u w ↦ ?_⟩
  · intro x hx y hy hxy
    obtain ⟨ux, huxS, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨uy, huyS, rfl⟩ := Finset.mem_map.mp hy
    exact hp_cl huxS huyS (Subtype.coe_ne_coe.mp hxy)
  · simp only [cliqueProj_transpose_mul_mul_apply]
    have hmem (x : V) (hx : x ∈ U) :
        x ∈ ((liftInducedSummand U p).1 : Set V) ↔ ⟨x, hx⟩ ∈ (p.1 : Set U) := by
      simp only [liftInducedSummand, Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by subst hyx; exact hy, fun h ↦ ⟨⟨x, hx⟩, h, rfl⟩⟩
    have hnotU (x : V) (hx : x ∉ U) : x ∉ ((liftInducedSummand U p).1 : Set V) := by
      intro h
      obtain ⟨y, _, hyx⟩ := Finset.mem_map.mp h
      exact hx (hyx ▸ y.2)
    by_cases hu : u ∈ U
    · by_cases hw : w ∈ U
      · simp only [hu, hw, ↓reduceDIte]
        by_cases hu' : ⟨u, hu⟩ ∈ (p.1 : Set U)
        · by_cases hw' : ⟨w, hw⟩ ∈ (p.1 : Set U)
          · have huS : u ∈ ((liftInducedSummand U p).1 : Set V) := (hmem u hu).mpr hu'
            have hwS : w ∈ ((liftInducedSummand U p).1 : Set V) := (hmem w hw).mpr hw'
            simp only [huS, hwS, hu', hw', ↓reduceDIte]
            rfl
          · have hwS : w ∉ ((liftInducedSummand U p).1 : Set V) := fun h ↦ hw' ((hmem w hw).mp h)
            by_cases huS : u ∈ ((liftInducedSummand U p).1 : Set V) <;>
              simp [huS, hwS, hu', hw']
        · have huS : u ∉ ((liftInducedSummand U p).1 : Set V) := fun h ↦ hu' ((hmem u hu).mp h)
          simp [huS, hu']
      · have hwS : w ∉ ((liftInducedSummand U p).1 : Set V) := hnotU w hw
        by_cases huS : u ∈ ((liftInducedSummand U p).1 : Set V) <;>
          simp [hu, hw, huS, hwS]
    · have huS : u ∉ ((liftInducedSummand U p).1 : Set V) := hnotU u hu
      simp [hu, huS]

/-- Inductive decomposition of a `G`-sparse positive-semidefinite matrix into a finite list of
clique-supported positive-semidefinite matrices. -/
private theorem exists_clique_list_decomp_of_isChordal :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = n → G.IsChordal →
      ∀ X : Matrix V V ℝ, IsGraphSparse G X → X.PosSemidef →
      ∃ L : List (Σ S : Finset V, Matrix (S : Set V) (S : Set V) ℝ),
        (∀ p ∈ L, G.IsClique (p.1 : Set V)) ∧
        (∀ p ∈ L, p.2.PosSemidef) ∧
        X = (L.map fun p ↦ (cliqueProj (p.1 : Set V))ᵀ * p.2 * cliqueProj (p.1 : Set V)).sum
  | 0, V, _, _, G, hcard, _, X, _, _ => by
    have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    refine ⟨[], by simp, by simp, ?_⟩
    ext i
    exact IsEmpty.elim hempty i
  | m + 1, V, _, _, G, hcard, hG, X, hsp, hX => by
    let _ : DecidableRel G.Adj := Classical.decRel _
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v, hv⟩ := hG.exists_isSimplicial
    let U : Set V := {u : V | u ≠ v}
    let _ : DecidablePred (· ∈ U) := Classical.decPred _
    have hU_compl : U = ({v} : Set V)ᶜ := by
      ext u
      simp [U]
    have hcardU : Fintype.card U = m := by
      have h1 : Fintype.card U = Fintype.card V - 1 := by
        simpa [hU_compl] using Fintype.card_compl_set ({v} : Set V)
      omega
    let GU : SimpleGraph U := G.induce U
    have hGU : GU.IsChordal := hG.induce U
    let e : U ⊕ Unit ≃ V :=
      { toFun := fun s ↦ s.elim Subtype.val fun _ ↦ v
        invFun := fun u ↦ if hu : u = v then .inr () else .inl ⟨u, hu⟩
        left_inv := fun s ↦ by
          rcases s with u | ⟨⟩
          · have hu : u.1 ≠ v := u.2
            simp [hu]
          · simp
        right_inv := fun u ↦ by
          by_cases hu : u = v <;> simp [hu] }
    let M : Matrix (U ⊕ Unit) (U ⊕ Unit) ℝ := X.submatrix e e
    have hM : M.PosSemidef := hX.submatrix e
    have hdiag_nonneg : 0 ≤ X v v := by
      have h1 :=
        (hX.submatrix (fun _ : Unit ↦ v)).dotProduct_mulVec_nonneg (fun _ : Unit ↦ (1 : ℝ))
      simpa [dotProduct, Matrix.mulVec] using h1
    by_cases hd0 : X v v = 0
    · have h22 : M.toBlocks₂₂ = 0 := by
        ext ⟨⟩ ⟨⟩
        simp [M, Matrix.toBlocks₂₂, e, hd0]
      have h12 : M.toBlocks₁₂ = 0 := hM.toBlocks₁₂_eq_zero_of_toBlocks₂₂_eq_zero h22
      have hrow0 (u : V) : X u v = 0 := by
        by_cases huv : u = v
        · subst huv; exact hd0
        · simpa [M, Matrix.toBlocks₁₂, e, huv] using congrFun₂ h12 ⟨u, huv⟩ ()
      have hcol0 (u : V) : X v u = 0 := by
        rw [(hsp.isSymm.apply v u).symm]
        exact hrow0 u
      let XU : Matrix U U ℝ := X.submatrix Subtype.val Subtype.val
      have hXU_sp : IsGraphSparse GU XU := hsp.induce U
      have hXU_psd : XU.PosSemidef := hX.submatrix Subtype.val
      obtain ⟨LU, hLU_cl, hLU_psd, hLU_sum⟩ :=
        exists_clique_list_decomp_of_isChordal m GU hcardU hGU XU hXU_sp hXU_psd
      refine ⟨LU.map (liftInducedSummand U), ?_, ?_, ?_⟩
      · intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        exact (liftInducedSummand_spec p (hLU_cl p hp) (hLU_psd p hp)).1
      · intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        exact (liftInducedSummand_spec p (hLU_cl p hp) (hLU_psd p hp)).2.1
      · ext u w
        rw [List.map_map, list_sum_matrix_apply]
        have hcongr :
            (LU.map fun p ↦
              ((fun q ↦ (cliqueProj (q.1 : Set V))ᵀ * q.2 * cliqueProj (q.1 : Set V)) ∘
                liftInducedSummand U) p u w) =
            (LU.map fun p ↦
              if hu : u ∈ U then
                if hw : w ∈ U then
                  ((cliqueProj (p.1 : Set U))ᵀ * p.2 * cliqueProj (p.1 : Set U))
                    ⟨u, hu⟩ ⟨w, hw⟩
                else 0
              else 0) :=
          List.map_congr_left fun p hp ↦
            (liftInducedSummand_spec p (hLU_cl p hp) (hLU_psd p hp)).2.2 u w
        rw [hcongr]
        by_cases hu : u ∈ U
        · by_cases hw : w ∈ U
          · have hmap_eq :
                (LU.map fun p ↦
                  if hu : u ∈ U then
                    if hw : w ∈ U then
                      ((cliqueProj (p.1 : Set U))ᵀ * p.2 * cliqueProj (p.1 : Set U))
                        ⟨u, hu⟩ ⟨w, hw⟩
                    else 0
                  else 0) =
                (LU.map fun p ↦
                  ((cliqueProj (p.1 : Set U))ᵀ * p.2 * cliqueProj (p.1 : Set U))
                    ⟨u, hu⟩ ⟨w, hw⟩) :=
              List.map_congr_left fun p _ ↦ by
                simp only [hu, hw, ↓reduceDIte]
            rw [hmap_eq, ← list_sum_matrix_apply LU
              (fun p ↦ (cliqueProj (p.1 : Set U))ᵀ * p.2 * cliqueProj (p.1 : Set U))
              ⟨u, hu⟩ ⟨w, hw⟩, ← hLU_sum]
            rfl
          · have hwv : w = v := by
              by_contra hne'
              exact hw hne'
            subst hwv
            rw [hrow0 u]
            have h0 :
                (LU.map fun p ↦
                  if hu : u ∈ U then
                    if hw : w ∈ U then
                      ((cliqueProj (p.1 : Set U))ᵀ * p.2 * cliqueProj (p.1 : Set U))
                        ⟨u, hu⟩ ⟨w, hw⟩
                    else 0
                  else 0) = LU.map fun _ ↦ 0 :=
              List.map_congr_left fun p _ ↦ by simp [hu, hw]
            rw [h0, List.map_const', List.sum_replicate, nsmul_zero]
        · have huv : u = v := by
            by_contra hne'
            exact hu hne'
          subst huv
          rw [hcol0 w]
          have h0 :
              (LU.map fun p ↦
                if hu : u ∈ U then
                  if hw : w ∈ U then
                    ((cliqueProj (p.1 : Set U))ᵀ * p.2 * cliqueProj (p.1 : Set U))
                      ⟨u, hu⟩ ⟨w, hw⟩
                  else 0
                else 0) = LU.map fun _ ↦ 0 :=
            List.map_congr_left fun p _ ↦ by simp [hu]
          rw [h0, List.map_const', List.sum_replicate, nsmul_zero]
    · have hd_pos : 0 < X v v := lt_of_le_of_ne hdiag_nonneg (Ne.symm hd0)
      let d : ℝ := X v v
      let Cv : Finset V := insert v (G.neighborFinset v)
      let _ : DecidablePred (· ∈ (Cv : Set V)) := Classical.decPred _
      have hCv_cl : G.IsClique (Cv : Set V) := isClique_insert_neighborFinset hv
      let w : V → ℝ := fun u ↦ X u v
      have hw_supp : ∀ u : V, u ∉ Cv → w u = 0 := by
        intro u hu
        have huv : u ≠ v := fun h ↦ hu (Finset.mem_insert.mpr (.inl h))
        have hnadj : ¬ G.Adj u v := fun hadj ↦
          hu (Finset.mem_insert.mpr (.inr ((G.mem_neighborFinset v u).mpr hadj.symm)))
        exact hsp.apply_eq_zero huv hnadj
      let RC : Matrix (Cv : Set V) (Cv : Set V) ℝ :=
        Matrix.of fun a b ↦ (w a.1 / √d) * (w b.1 / √d)
      have hRC_eq : RC = fun a b : (Cv : Set V) ↦ star (w a.1 / √d) * (w b.1 / √d) := by
        ext a b
        simp [RC]
      have hRC_psd : RC.PosSemidef := by
        rw [hRC_eq]
        exact TauCeti.posSemidef_rankOne _
      let R : Matrix V V ℝ := (cliqueProj (Cv : Set V))ᵀ * RC * cliqueProj (Cv : Set V)
      have hR_apply (a b : V) : R a b = w a * w b / d := by
        simp only [R, cliqueProj_transpose_mul_mul_apply, RC]
        have hsqrt : √d * √d = d := Real.mul_self_sqrt hd_pos.le
        split_ifs with ha hb
        · change (w a / √d) * (w b / √d) = w a * w b / d
          rw [div_mul_div_comm, hsqrt]
        · rw [hw_supp b hb]
          simp
        · rw [hw_supp a ha]
          simp
      let X' : Matrix V V ℝ := X - R
      have hX'_row (u : V) : X' u v = 0 := by
        simp only [X', R, Matrix.sub_apply, hR_apply]
        have hwv : w v = d := rfl
        rw [hwv, mul_div_cancel_right₀ _ hd_pos.ne']
        exact sub_self (w u)
      have hX'_col (u : V) : X' v u = 0 := by
        simp only [X', R, Matrix.sub_apply, hR_apply]
        have hwv : w v = d := rfl
        have hsym : X v u = w u := (hsp.isSymm.apply v u).symm
        rw [hwv, hsym, mul_comm d (w u), mul_div_cancel_right₀ _ hd_pos.ne']
        exact sub_self (w u)
      let XU : Matrix U U ℝ := X.submatrix Subtype.val Subtype.val
      let B : Matrix U Unit ℝ := Matrix.of fun u _ ↦ w u.1
      let D : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ d
      let P : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ d⁻¹
      have hM_blocks : M = fromBlocks XU B Bᴴ D := by
        ext (u | ⟨⟩) (u' | ⟨⟩)
        · rfl
        · simp [M, e, XU, B, w]
        · simp only [M, e, fromBlocks_apply₂₁, Matrix.conjTranspose_apply, B, Matrix.of_apply,
            star_trivial]
          change X v u'.1 = w u'.1
          exact (hsp.isSymm.apply v u'.1).symm
        · simp [M, e, D, d]
      have hP_herm : P.IsHermitian := by
        ext ⟨⟩ ⟨⟩
        simp [P]
      have hPDP : P * D * P = P := by
        ext ⟨⟩ ⟨⟩
        simp only [P, D, Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton,
          Matrix.of_apply]
        rw [inv_mul_cancel₀ hd_pos.ne', one_mul]
      have hSchur : (XU - B * P * Bᴴ).PosSemidef := by
        have hM' : (fromBlocks XU B Bᴴ D).PosSemidef := hM_blocks ▸ hM
        exact hM'.schur_complement₂₂ hP_herm hPDP
      let X'U : Matrix U U ℝ := X'.submatrix Subtype.val Subtype.val
      have hX'U_eq : X'U = XU - B * P * Bᴴ := by
        ext u₁ u₂
        simp only [X'U, X', Matrix.submatrix_apply, Matrix.sub_apply, hR_apply,
          XU, B, P, Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton,
          Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, div_eq_mul_inv]
        ring
      have hX'U_psd : X'U.PosSemidef := hX'U_eq ▸ hSchur
      have hX'U_sp : IsGraphSparse GU X'U := by
        rw [isGraphSparse_iff]
        refine ⟨hX'U_psd.isHermitian.isSymm, fun u₁ u₂ hu₁₂ hnadj ↦ ?_⟩
        simp only [X'U, X', Matrix.submatrix_apply, Matrix.sub_apply, hR_apply]
        have h1 : X u₁.1 u₂.1 = 0 := hsp.apply_eq_zero (Subtype.coe_ne_coe.mpr hu₁₂) hnadj
        have h2 : w u₁.1 * w u₂.1 / d = 0 := by
          by_cases hu₁ : u₁.1 ∈ Cv
          · by_cases hu₂ : u₂.1 ∈ Cv
            · exact (hnadj (hCv_cl hu₁ hu₂ (Subtype.coe_ne_coe.mpr hu₁₂))).elim
            · rw [hw_supp u₂.1 hu₂]
              simp
          · rw [hw_supp u₁.1 hu₁]
            simp
        rw [h1, h2, sub_zero]
      obtain ⟨LU, hLU_cl, hLU_psd, hLU_sum⟩ :=
        exists_clique_list_decomp_of_isChordal m GU hcardU hGU X'U hX'U_sp hX'U_psd
      refine ⟨⟨Cv, RC⟩ :: LU.map (liftInducedSummand U), ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hCv_cl
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq'
          exact (liftInducedSummand_spec p (hLU_cl p hp) (hLU_psd p hp)).1
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hRC_psd
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq'
          exact (liftInducedSummand_spec p (hLU_cl p hp) (hLU_psd p hp)).2.1
      · simp only [List.map_cons, List.sum_cons]
        have hX'_decomp :
            X' = ((LU.map (liftInducedSummand U)).map fun q ↦
              (cliqueProj (q.1 : Set V))ᵀ * q.2 * cliqueProj (q.1 : Set V)).sum := by
          ext u w'
          rw [List.map_map, list_sum_matrix_apply]
          have hcongr :
              (LU.map fun p ↦
                ((fun q ↦ (cliqueProj (q.1 : Set V))ᵀ * q.2 * cliqueProj (q.1 : Set V)) ∘
                  liftInducedSummand U) p u w') =
              (LU.map fun p ↦
                if hu : u ∈ U then
                  if hw' : w' ∈ U then
                    ((cliqueProj (p.1 : Set U))ᵀ * p.2 * cliqueProj (p.1 : Set U))
                      ⟨u, hu⟩ ⟨w', hw'⟩
                  else 0
                else 0) :=
            List.map_congr_left fun p hp ↦
              (liftInducedSummand_spec p (hLU_cl p hp) (hLU_psd p hp)).2.2 u w'
          rw [hcongr]
          by_cases hu : u ∈ U
          · by_cases hw' : w' ∈ U
            · have hmap_eq :
                  (LU.map fun p ↦
                    if hu : u ∈ U then
                      if hw' : w' ∈ U then
                        ((cliqueProj (p.1 : Set U))ᵀ * p.2 * cliqueProj (p.1 : Set U))
                          ⟨u, hu⟩ ⟨w', hw'⟩
                      else 0
                    else 0) =
                  (LU.map fun p ↦
                    ((cliqueProj (p.1 : Set U))ᵀ * p.2 * cliqueProj (p.1 : Set U))
                      ⟨u, hu⟩ ⟨w', hw'⟩) :=
                List.map_congr_left fun p _ ↦ by
                  simp only [hu, hw', ↓reduceDIte]
              rw [hmap_eq, ← list_sum_matrix_apply LU
                (fun p ↦ (cliqueProj (p.1 : Set U))ᵀ * p.2 * cliqueProj (p.1 : Set U))
                ⟨u, hu⟩ ⟨w', hw'⟩, ← hLU_sum]
              rfl
            · have hwv : w' = v := by
                by_contra hne'
                exact hw' hne'
              subst hwv
              rw [hX'_row u]
              have h0 :
                  (LU.map fun p ↦
                    if hu : u ∈ U then
                      if hw' : w' ∈ U then
                        ((cliqueProj (p.1 : Set U))ᵀ * p.2 * cliqueProj (p.1 : Set U))
                          ⟨u, hu⟩ ⟨w', hw'⟩
                      else 0
                    else 0) = LU.map fun _ ↦ 0 :=
                List.map_congr_left fun p _ ↦ by simp [hu, hw']
              rw [h0, List.map_const', List.sum_replicate, nsmul_zero]
          · have huv : u = v := by
              by_contra hne'
              exact hu hne'
            subst huv
            rw [hX'_col w']
            have h0 :
                (LU.map fun p ↦
                  if hu : u ∈ U then
                    if hw' : w' ∈ U then
                      ((cliqueProj (p.1 : Set U))ᵀ * p.2 * cliqueProj (p.1 : Set U))
                        ⟨u, hu⟩ ⟨w', hw'⟩
                    else 0
                  else 0) = LU.map fun _ ↦ 0 :=
              List.map_congr_left fun p _ ↦ by simp [hu]
            rw [h0, List.map_const', List.sum_replicate, nsmul_zero]
        rw [← hX'_decomp]
        change X = R + (X - R)
        abel

/-- **Agler–Helton–McCullough–Rodman / Zheng Chordal PSD Decomposition Theorem**:
on a finite chordal simple graph `G`, a real symmetric matrix `X` is `G`-sparse and positive
semidefinite if and only if `X` decomposes as a sum of clique projections of positive-semidefinite
matrices indexed by the inclusion-maximal cliques of `G`. -/
theorem isGraphSparse_and_posSemidef_iff_exists_sum_cliqueProj {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.IsChordal) (X : Matrix V V ℝ) :
    IsGraphSparse G X ∧ X.PosSemidef ↔
      ∃ Z : (C : G.maximalCliquesFinset) → Matrix (C.1 : Set V) (C.1 : Set V) ℝ,
        (∀ C : G.maximalCliquesFinset, (Z C).PosSemidef) ∧
        X = ∑ C : G.maximalCliquesFinset,
          (cliqueProj (C.1 : Set V))ᵀ * Z C * cliqueProj (C.1 : Set V) := by
  let _ : DecidablePred (· ∈ G.maximalCliquesFinset) := Classical.decPred _
  let _ : DecidablePred (fun S : Finset V ↦ G.IsClique (S : Set V)) := Classical.decPred _
  constructor
  · rintro ⟨hsp, hX⟩
    obtain ⟨L, hL_cl, hL_psd, hL_sum⟩ :=
      exists_clique_list_decomp_of_isChordal (Fintype.card V) G rfl hG X hsp hX
    let maxCl (S : Finset V) (hS : G.IsClique (S : Set V)) : G.maximalCliquesFinset :=
      let ex := G.exists_mem_maximalCliquesFinset_of_isClique hS
      ⟨Classical.choose ex, (Classical.choose_spec ex).1⟩
    have hmaxCl_sub (S : Finset V) (hS : G.IsClique (S : Set V)) :
        (S : Set V) ⊆ ((maxCl S hS).1 : Set V) :=
      Finset.coe_subset.mpr
        (Classical.choose_spec (G.exists_mem_maximalCliquesFinset_of_isClique hS)).2
    let termFor (C : G.maximalCliquesFinset)
        (p : Σ S : Finset V, Matrix (S : Set V) (S : Set V) ℝ) :
        Matrix (C.1 : Set V) (C.1 : Set V) ℝ :=
      if hp : G.IsClique (p.1 : Set V) then
        if hC : maxCl p.1 hp = C then
          padClique ((hmaxCl_sub p.1 hp).trans (by rw [hC])) p.2
        else 0
      else 0
    let Z (C : G.maximalCliquesFinset) : Matrix (C.1 : Set V) (C.1 : Set V) ℝ :=
      (L.map (termFor C)).sum
    refine ⟨Z, fun C ↦ ?_, ?_⟩
    · have hterm_psd (p : Σ S : Finset V, Matrix (S : Set V) (S : Set V) ℝ)
          (hpL : p ∈ L) : (termFor C p).PosSemidef := by
        simp only [termFor]
        split_ifs with hp hC
        · exact PosSemidef.padClique _ (hL_psd p hpL)
        · exact Matrix.PosSemidef.zero
        · exact Matrix.PosSemidef.zero
      have hlist_psd : ∀ l : List (Σ S : Finset V, Matrix (S : Set V) (S : Set V) ℝ),
          (∀ p ∈ l, (termFor C p).PosSemidef) → (l.map (termFor C)).sum.PosSemidef := by
        intro l hl
        induction l with
        | nil => simp [Matrix.PosSemidef.zero]
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons]
          exact (hl p (List.mem_cons_self ..)).add
            (ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq))
      exact hlist_psd L hterm_psd
    · rw [hL_sum]
      have hsingle (p : Σ S : Finset V, Matrix (S : Set V) (S : Set V) ℝ)
          (hp : G.IsClique (p.1 : Set V)) :
          (cliqueProj (p.1 : Set V))ᵀ * p.2 * cliqueProj (p.1 : Set V) =
            ∑ C : G.maximalCliquesFinset,
              (cliqueProj (C.1 : Set V))ᵀ * termFor C p * cliqueProj (C.1 : Set V) := by
        rw [Finset.sum_eq_single (maxCl p.1 hp)]
        · simp only [termFor, hp, ↓reduceDIte]
          exact (cliqueProj_padClique _ p.2).symm
        · intro C _ hne
          simp [termFor, hp, Ne.symm hne]
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      have hswap :
          ∀ l : List (Σ S : Finset V, Matrix (S : Set V) (S : Set V) ℝ),
            (∀ p ∈ l, G.IsClique (p.1 : Set V)) →
            (l.map fun p ↦ (cliqueProj (p.1 : Set V))ᵀ * p.2 * cliqueProj (p.1 : Set V)).sum =
              ∑ C : G.maximalCliquesFinset,
                (cliqueProj (C.1 : Set V))ᵀ * (l.map (termFor C)).sum *
                  cliqueProj (C.1 : Set V) := by
        intro l hl
        induction l with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.add_mul,
            Finset.sum_add_distrib]
          rw [hsingle p (hl p (List.mem_cons_self ..)),
            ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)]
      exact hswap L hL_cl
  · rintro ⟨Z, hZ, rfl⟩
    refine ⟨?_, ?_⟩
    · exact isGraphSparse_sum G Finset.univ fun C _ ↦
        isGraphSparse_cliqueProj_transpose_mul_mul
          (G.isClique_of_mem_maximalCliquesFinset C.2) (hZ C).isHermitian.isSymm
    · have hsum_psd : ∀ s : Finset G.maximalCliquesFinset,
          (∑ C ∈ s, (cliqueProj (C.1 : Set V))ᵀ * Z C * cliqueProj (C.1 : Set V)).PosSemidef := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [Matrix.PosSemidef.zero]
        | insert C s hCs ih =>
          rw [Finset.sum_insert hCs]
          exact (posSemidef_cliqueProj_transpose_mul_mul (C.1 : Set V) (hZ C)).add ih
      exact hsum_psd Finset.univ

/-- **Chordal Negative-Semidefinite Decomposition**: on a finite chordal simple graph `G`, a real
symmetric matrix `X` is `G`-sparse and negative semidefinite (`(-X).PosSemidef`) if and only if
`X` decomposes as a sum of clique projections of negative-semidefinite matrices indexed by
`G.maximalCliquesFinset`. -/
theorem isGraphSparse_and_negSemidef_iff_exists_sum_cliqueProj {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.IsChordal) (X : Matrix V V ℝ) :
    IsGraphSparse G X ∧ (-X).PosSemidef ↔
      ∃ Z : (C : G.maximalCliquesFinset) → Matrix (C.1 : Set V) (C.1 : Set V) ℝ,
        (∀ C : G.maximalCliquesFinset, (-Z C).PosSemidef) ∧
        X = ∑ C : G.maximalCliquesFinset,
          (cliqueProj (C.1 : Set V))ᵀ * Z C * cliqueProj (C.1 : Set V) := by
  have h := isGraphSparse_and_posSemidef_iff_exists_sum_cliqueProj hG (-X)
  rw [isGraphSparse_neg_iff] at h
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨Z, hZ, hsum⟩
    refine ⟨fun C ↦ -Z C, fun C ↦ by simpa using hZ C, ?_⟩
    have hneg := congrArg Neg.neg hsum
    simpa [Finset.sum_neg_distrib, Matrix.mul_neg, Matrix.neg_mul] using hneg
  · rintro ⟨Z, hZ, hsum⟩
    refine ⟨fun C ↦ -Z C, hZ, ?_⟩
    rw [hsum]
    simp [Finset.sum_neg_distrib, Matrix.mul_neg, Matrix.neg_mul]

/-- Dependent transport of a matrix indexed by `Fin S.card` along an equality `S = T`. -/
private def castFinsetMat {α : Type*} {S T : Finset α} (h : S = T)
    (M : Matrix (Fin S.card) (Fin S.card) ℝ) : Matrix (Fin T.card) (Fin T.card) ℝ :=
  h ▸ M

private lemma castFinsetMat_posSemidef {α : Type*} {S T : Finset α} (h : S = T)
    {M : Matrix (Fin S.card) (Fin S.card) ℝ} (hM : M.PosSemidef) :
    (castFinsetMat h M).PosSemidef := by
  subst h
  exact hM

/-- **Indexed Ordered-Clique Chordal PSD Decomposition**: given a finite chordal simple graph `G`
on a linearly ordered vertex type `V` and an injective family `C : ι → Finset V` enumerating
`G.maximalCliquesFinset`, `X` is `G`-sparse and positive semidefinite iff
`X = ∑ i, (orderedCliqueProj (C i))ᵀ * Z i * orderedCliqueProj (C i)` for some `Z i ⪰ 0`. -/
theorem isGraphSparse_and_posSemidef_iff_exists_sum_orderedCliqueProj {V ι : Type*}
    [Fintype V] [LinearOrder V] [Fintype ι] {G : SimpleGraph V} (hG : G.IsChordal)
    (C : ι → Finset V) (hC_inj : Function.Injective C)
    (hC_img : Finset.univ.image C = G.maximalCliquesFinset) (X : Matrix V V ℝ) :
    IsGraphSparse G X ∧ X.PosSemidef ↔
      ∃ Z : ∀ i : ι, Matrix (Fin (C i).card) (Fin (C i).card) ℝ,
        (∀ i : ι, (Z i).PosSemidef) ∧
        X = ∑ i : ι, (orderedCliqueProj (C i))ᵀ * Z i * orderedCliqueProj (C i) := by
  let _ : DecidablePred (· ∈ G.maximalCliquesFinset) := Classical.decPred _
  have hmem (i : ι) : C i ∈ G.maximalCliquesFinset := by
    rw [← hC_img]
    exact Finset.mem_image_of_mem C (Finset.mem_univ i)
  have hmem_img (K : G.maximalCliquesFinset) : K.1 ∈ Finset.univ.image C := by
    rw [hC_img]
    exact K.2
  let e : ι ≃ G.maximalCliquesFinset :=
    { toFun := fun i ↦ ⟨C i, hmem i⟩
      invFun := fun K ↦ Classical.choose (Finset.mem_image.mp (hmem_img K))
      left_inv := fun i ↦ by
        have hspec := Classical.choose_spec
          (Finset.mem_image.mp (hmem_img ⟨C i, hmem i⟩))
        exact hC_inj hspec.2
      right_inv := fun K ↦ by
        have hspec := Classical.choose_spec (Finset.mem_image.mp (hmem_img K))
        exact Subtype.ext hspec.2 }
  rw [isGraphSparse_and_posSemidef_iff_exists_sum_cliqueProj hG X]
  constructor
  · rintro ⟨Z, hZ, hsum⟩
    refine ⟨fun i ↦ (Z (e i)).submatrix ((C i).orderIsoOfFin rfl) ((C i).orderIsoOfFin rfl),
      fun i ↦ (hZ (e i)).submatrix _, ?_⟩
    rw [hsum, ← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact cliqueProj_transpose_mul_mul_eq_orderedCliqueProj (C i) (Z (e i))
  · rintro ⟨Z, hZ, hsum⟩
    refine ⟨fun K ↦ (castFinsetMat (congrArg Subtype.val (e.apply_symm_apply K))
          (Z (e.symm K))).submatrix ((K.1).orderIsoOfFin rfl).symm
        ((K.1).orderIsoOfFin rfl).symm,
      fun K ↦ (castFinsetMat_posSemidef _ (hZ (e.symm K))).submatrix _, ?_⟩
    rw [hsum, ← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hei : e.symm (e i) = i := e.symm_apply_apply i
    change (orderedCliqueProj (C i))ᵀ * Z i * orderedCliqueProj (C i) =
      (cliqueProj (C i : Set V))ᵀ *
        ((castFinsetMat (congrArg Subtype.val (e.apply_symm_apply (e i)))
          (Z (e.symm (e i)))).submatrix ((C i).orderIsoOfFin rfl).symm
          ((C i).orderIsoOfFin rfl).symm) *
        cliqueProj (C i : Set V)
    generalize_proofs hpf
    have hcast : castFinsetMat hpf (Z (e.symm (e i))) = Z i := by
      revert hpf
      rw [hei]
      intro _
      rfl
    rw [hcast]
    exact orderedCliqueProj_transpose_mul_mul_eq_cliqueProj (C i) (Z i)

/-- **Indexed Ordered-Clique Chordal NSD Decomposition**: negative-semidefinite dual of
`Optimization.isGraphSparse_and_posSemidef_iff_exists_sum_orderedCliqueProj`. -/
theorem isGraphSparse_and_negSemidef_iff_exists_sum_orderedCliqueProj {V ι : Type*}
    [Fintype V] [LinearOrder V] [Fintype ι] {G : SimpleGraph V} (hG : G.IsChordal)
    (C : ι → Finset V) (hC_inj : Function.Injective C)
    (hC_img : Finset.univ.image C = G.maximalCliquesFinset) (X : Matrix V V ℝ) :
    IsGraphSparse G X ∧ (-X).PosSemidef ↔
      ∃ Z : ∀ i : ι, Matrix (Fin (C i).card) (Fin (C i).card) ℝ,
        (∀ i : ι, (-Z i).PosSemidef) ∧
        X = ∑ i : ι, (orderedCliqueProj (C i))ᵀ * Z i * orderedCliqueProj (C i) := by
  have h := isGraphSparse_and_posSemidef_iff_exists_sum_orderedCliqueProj hG C hC_inj hC_img (-X)
  rw [isGraphSparse_neg_iff] at h
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨Z, hZ, hsum⟩
    refine ⟨fun i ↦ -Z i, fun i ↦ by simpa using hZ i, ?_⟩
    have hneg := congrArg Neg.neg hsum
    simpa [Finset.sum_neg_distrib, Matrix.mul_neg, Matrix.neg_mul] using hneg
  · rintro ⟨Z, hZ, hsum⟩
    refine ⟨fun i ↦ -Z i, hZ, ?_⟩
    rw [hsum]
    simp [Finset.sum_neg_distrib, Matrix.mul_neg, Matrix.neg_mul]

/-- **Reflexive Edge-Pattern Chordal PSD Decomposition**:
if `E : Set (V × V)` is reflexive and symmetric and `edgeSimpleGraph E hE` is chordal with
maximal cliques enumerated injectively by `C : ι → Finset V`, then `X` is `E`-sparse and
positive semidefinite iff
`X = ∑ i, (orderedCliqueProj (C i))ᵀ * Z i * orderedCliqueProj (C i)` for some `Z i ⪰ 0`. -/
theorem isEdgeSparse_and_posSemidef_iff_exists_sum_orderedCliqueProj {V ι : Type*}
    [Fintype V] [LinearOrder V] [Fintype ι] {E : Set (V × V)}
    (hE : ∀ i j : V, (i, j) ∈ E → (j, i) ∈ E) (hRefl : ∀ i : V, (i, i) ∈ E)
    (hChord : (edgeSimpleGraph E hE).IsChordal)
    (C : ι → Finset V) (hC_inj : Function.Injective C)
    (hC_img : Finset.univ.image C = (edgeSimpleGraph E hE).maximalCliquesFinset)
    (X : Matrix V V ℝ) :
    IsEdgeSparse E X ∧ X.PosSemidef ↔
      ∃ Z : ∀ i : ι, Matrix (Fin (C i).card) (Fin (C i).card) ℝ,
        (∀ i : ι, (Z i).PosSemidef) ∧
        X = ∑ i : ι, (orderedCliqueProj (C i))ᵀ * Z i * orderedCliqueProj (C i) := by
  rw [isEdgeSparse_iff_isGraphSparse hE hRefl]
  exact isGraphSparse_and_posSemidef_iff_exists_sum_orderedCliqueProj hChord C hC_inj hC_img X

/-- **Reflexive Edge-Pattern Chordal NSD Decomposition**: negative-semidefinite dual of
`Optimization.isEdgeSparse_and_posSemidef_iff_exists_sum_orderedCliqueProj`. -/
theorem isEdgeSparse_and_negSemidef_iff_exists_sum_orderedCliqueProj {V ι : Type*}
    [Fintype V] [LinearOrder V] [Fintype ι] {E : Set (V × V)}
    (hE : ∀ i j : V, (i, j) ∈ E → (j, i) ∈ E) (hRefl : ∀ i : V, (i, i) ∈ E)
    (hChord : (edgeSimpleGraph E hE).IsChordal)
    (C : ι → Finset V) (hC_inj : Function.Injective C)
    (hC_img : Finset.univ.image C = (edgeSimpleGraph E hE).maximalCliquesFinset)
    (X : Matrix V V ℝ) :
    IsEdgeSparse E X ∧ (-X).PosSemidef ↔
      ∃ Z : ∀ i : ι, Matrix (Fin (C i).card) (Fin (C i).card) ℝ,
        (∀ i : ι, (-Z i).PosSemidef) ∧
        X = ∑ i : ι, (orderedCliqueProj (C i))ᵀ * Z i * orderedCliqueProj (C i) := by
  rw [isEdgeSparse_iff_isGraphSparse hE hRefl]
  exact isGraphSparse_and_negSemidef_iff_exists_sum_orderedCliqueProj hChord C hC_inj hC_img X

end ChordalDecomposition

section WitnessesAndSharpness

/-! ### 2. Concrete Positive Witness and Four-Cycle Sharpness Counterexample -/

/-- The `4 × 4` symmetric witness matrix supported on `SimpleGraph.diamondGraph`, obtained as the
sum of all-ones rank-one blocks on `{0, 1, 2}` and `{1, 2, 3}`. -/
def diamondGraphWitnessMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 3 ∨ i = 3 ∧ j = 0 then 0
    else if (i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2) then 2
    else 1

/-- Definitional expansion of `Optimization.diamondGraphWitnessMatrix`. -/
lemma diamondGraphWitnessMatrix_def :
    diamondGraphWitnessMatrix = Matrix.of fun i j ↦
      if i = 0 ∧ j = 3 ∨ i = 3 ∧ j = 0 then 0
      else if (i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2) then 2
      else 1 := by
  rfl

/-- Entrywise evaluation of `Optimization.diamondGraphWitnessMatrix`. -/
@[simp, grind =]
theorem diamondGraphWitnessMatrix_apply (i j : Fin 4) :
    diamondGraphWitnessMatrix i j =
      if i = 0 ∧ j = 3 ∨ i = 3 ∧ j = 0 then 0
      else if (i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2) then 2
      else 1 := by
  rfl

/-- `diamondGraphWitnessMatrix` is `diamondGraph`-sparse. -/
theorem isGraphSparse_diamondGraphWitnessMatrix :
    IsGraphSparse diamondGraph diamondGraphWitnessMatrix := by
  rw [isGraphSparse_iff]
  refine ⟨?_, fun i j hij hnadj ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [diamondGraph_adj] at hnadj
    fin_cases i <;> fin_cases j <;> simp_all

/-- Explicit decomposition of `diamondGraphWitnessMatrix` into rank-one positive-semidefinite
matrices supported on `{0, 1, 2}` and `{1, 2, 3}`. -/
theorem diamondGraphWitnessMatrix_eq_sum_orderedCliqueProj :
    let J₁ : Matrix (Fin ({0, 1, 2} : Finset (Fin 4)).card)
      (Fin ({0, 1, 2} : Finset (Fin 4)).card) ℝ := Matrix.of fun _ _ ↦ 1
    let J₂ : Matrix (Fin ({1, 2, 3} : Finset (Fin 4)).card)
      (Fin ({1, 2, 3} : Finset (Fin 4)).card) ℝ := Matrix.of fun _ _ ↦ 1
    diamondGraphWitnessMatrix =
      (orderedCliqueProj ({0, 1, 2} : Finset (Fin 4)))ᵀ * J₁ *
        orderedCliqueProj ({0, 1, 2} : Finset (Fin 4)) +
      (orderedCliqueProj ({1, 2, 3} : Finset (Fin 4)))ᵀ * J₂ *
        orderedCliqueProj ({1, 2, 3} : Finset (Fin 4)) := by
  let _ : DecidablePred (· ∈ (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))) := Classical.decPred _
  let _ : DecidablePred (· ∈ (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4))) := Classical.decPred _
  intro J₁ J₂
  have h1 : (orderedCliqueProj ({0, 1, 2} : Finset (Fin 4)))ᵀ * J₁ *
      orderedCliqueProj ({0, 1, 2} : Finset (Fin 4)) =
      (cliqueProj (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)))ᵀ *
        (Matrix.of fun _ _ ↦ (1 : ℝ)) *
        cliqueProj (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    rw [orderedCliqueProj_transpose_mul_mul_eq_cliqueProj]
    rfl
  have h2 : (orderedCliqueProj ({1, 2, 3} : Finset (Fin 4)))ᵀ * J₂ *
      orderedCliqueProj ({1, 2, 3} : Finset (Fin 4)) =
      (cliqueProj (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)))ᵀ *
        (Matrix.of fun _ _ ↦ (1 : ℝ)) *
        cliqueProj (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    rw [orderedCliqueProj_transpose_mul_mul_eq_cliqueProj]
    rfl
  rw [h1, h2]
  ext i j
  simp only [Matrix.add_apply, cliqueProj_transpose_mul_mul_apply,
    diamondGraphWitnessMatrix_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- `diamondGraphWitnessMatrix` is positive semidefinite. -/
theorem posSemidef_diamondGraphWitnessMatrix :
    diamondGraphWitnessMatrix.PosSemidef := by
  rw [diamondGraphWitnessMatrix_eq_sum_orderedCliqueProj]
  have hJ1 : (Matrix.of fun _ _ : Fin ({0, 1, 2} : Finset (Fin 4)).card ↦ (1 : ℝ)).PosSemidef :=
    TauCeti.posSemidef_const_one
  have hJ2 : (Matrix.of fun _ _ : Fin ({1, 2, 3} : Finset (Fin 4)).card ↦ (1 : ℝ)).PosSemidef :=
    TauCeti.posSemidef_const_one
  have hp1 := hJ1.mul_mul_conjTranspose_same (orderedCliqueProj ({0, 1, 2} : Finset (Fin 4)))ᵀ
  have hp2 := hJ2.mul_mul_conjTranspose_same (orderedCliqueProj ({1, 2, 3} : Finset (Fin 4)))ᵀ
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    hp1.add hp2

/-- Classic `4 × 4` positive-semidefinite matrix supported on the non-chordal `4`-cycle
`cycleGraph 4` that admits no positive-semidefinite clique decomposition. -/
noncomputable def cycleGraphFourCounterexampleMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 3 / 2
    else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then -1
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 0
    else 1

/-- Definitional expansion of `Optimization.cycleGraphFourCounterexampleMatrix`. -/
lemma cycleGraphFourCounterexampleMatrix_def :
    cycleGraphFourCounterexampleMatrix = Matrix.of fun i j ↦
      if i = j then 3 / 2
      else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then -1
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 0
      else 1 := by
  rfl

/-- Entrywise evaluation of `Optimization.cycleGraphFourCounterexampleMatrix`. -/
@[simp, grind =]
theorem cycleGraphFourCounterexampleMatrix_apply (i j : Fin 4) :
    cycleGraphFourCounterexampleMatrix i j =
      if i = j then 3 / 2
      else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then -1
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 0
      else 1 := by
  rfl

/-- `cycleGraphFourCounterexampleMatrix` is sparse with respect to `cycleGraph 4`. -/
theorem isGraphSparse_cycleGraphFourCounterexampleMatrix :
    IsGraphSparse (cycleGraph 4) cycleGraphFourCounterexampleMatrix := by
  rw [isGraphSparse_iff]
  refine ⟨?_, fun i j hij hnadj ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> fin_cases j <;>
      first
      | exact (hnadj (by decide)).elim
      | exact (hij rfl).elim
      | simp

/-- `cycleGraphFourCounterexampleMatrix` is positive semidefinite via an exact sum of squares. -/
theorem posSemidef_cycleGraphFourCounterexampleMatrix :
    cycleGraphFourCounterexampleMatrix.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simpa [Matrix.conjTranspose_apply, star_trivial] using
      congrFun₂ isGraphSparse_cycleGraphFourCounterexampleMatrix.isSymm i j
  · simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_four,
      cycleGraphFourCounterexampleMatrix_apply]
    norm_num
    linarith [sq_nonneg (x 1 + (2 / 3) * (x 0 + x 2)),
      sq_nonneg (x 3 + (2 / 3) * (x 2 - x 0)),
      sq_nonneg (x 0), sq_nonneg (x 2),
      show (3 / 2 : ℝ) * (x 1 + (2 / 3) * (x 0 + x 2)) ^ 2 +
        (3 / 2 : ℝ) * (x 3 + (2 / 3) * (x 2 - x 0)) ^ 2 +
        (1 / 6 : ℝ) * x 0 ^ 2 + (1 / 6 : ℝ) * x 2 ^ 2 =
        x 0 * (3 / 2 * x 0 + x 1 - x 3) +
        x 1 * (x 0 + 3 / 2 * x 1 + x 2) +
        x 2 * (x 1 + 3 / 2 * x 2 + x 3) +
        x 3 * (-x 0 + x 2 + 3 / 2 * x 3) by ring]

/-- Any `2 × 2` principal submatrix of a positive-semidefinite matrix satisfies
`2 * |M a b| ≤ M a a + M b b`. -/
private lemma two_mul_abs_le_diag_add_of_posSemidef {V : Type*}
    {M : Matrix V V ℝ} (hM : M.PosSemidef) (a b : V) :
    2 * |M a b| ≤ M a a + M b b := by
  let idx : Bool → V := fun t ↦ if t then a else b
  have h2 : (M.submatrix idx idx).PosSemidef := hM.submatrix idx
  have hsym : M b a = M a b := by
    simpa [Matrix.conjTranspose_apply, star_trivial] using hM.isHermitian.apply a b
  have hq (s : ℝ) : 0 ≤ M a a + 2 * s * M a b + s ^ 2 * M b b := by
    have h0 :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp h2).2 (fun t : Bool ↦ if t then 1 else s)
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_bool, Matrix.submatrix_apply, idx,
      ↓reduceIte, Bool.false_eq_true, star_trivial] at h0
    rw [hsym] at h0
    ring_nf at h0 ⊢
    linarith
  have hpos := hq 1
  have hneg := hq (-1)
  rcases abs_cases (M a b) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> linarith

/-- Every clique of `cycleGraph 4` has cardinality at most `2`, so any clique-projected PSD matrix
`Y = (cliqueProj S)ᵀ * Z * cliqueProj S` satisfies
`2 * (|Y 0 1| + |Y 1 2| + |Y 2 3| + |Y 3 0|) ≤ Y 0 0 + Y 1 1 + Y 2 2 + Y 3 3`. -/
private lemma trace_ge_two_mul_cycle_edges_of_clique {S : Set (Fin 4)} [Fintype S]
    (hS : (cycleGraph 4).IsClique S) {Z : Matrix S S ℝ} (hZ : Z.PosSemidef) :
    let Y := (cliqueProj S)ᵀ * Z * cliqueProj S
    2 * (|Y 0 1| + |Y 1 2| + |Y 2 3| + |Y 3 0|) ≤ Y 0 0 + Y 1 1 + Y 2 2 + Y 3 3 := by
  let _ : DecidablePred (· ∈ S) := Classical.decPred _
  intro Y
  have hY : Y.PosSemidef := posSemidef_cliqueProj_transpose_mul_mul S hZ
  have hdiag (i : Fin 4) : 0 ≤ Y i i := by
    have := two_mul_abs_le_diag_add_of_posSemidef hY i i
    have habs : 0 ≤ |Y i i| := abs_nonneg _
    linarith
  have hzero {i j : Fin 4} (hi : i ∉ S ∨ j ∉ S) : Y i j = 0 := by
    dsimp only [Y]
    rw [cliqueProj_transpose_mul_mul_apply]
    split_ifs with hiS hjS
    · rcases hi with hi | hj
      · exact (hi hiS).elim
      · exact (hj hjS).elim
    · rfl
    · rfl
  have hno02 : ¬ (0 ∈ S ∧ 2 ∈ S) := fun ⟨h0, h2⟩ ↦ by
    have : (cycleGraph 4).Adj 0 2 := hS h0 h2 (by decide)
    revert this; decide
  have hno13 : ¬ (1 ∈ S ∧ 3 ∈ S) := fun ⟨h1, h3⟩ ↦ by
    have : (cycleGraph 4).Adj 1 3 := hS h1 h3 (by decide)
    revert this; decide
  by_cases h0 : 0 ∈ S
  · have h2 : 2 ∉ S := fun h2 ↦ hno02 ⟨h0, h2⟩
    have hY12 : Y 1 2 = 0 := hzero (.inr h2)
    have hY23 : Y 2 3 = 0 := hzero (.inl h2)
    by_cases h1 : 1 ∈ S
    · have h3 : 3 ∉ S := fun h3 ↦ hno13 ⟨h1, h3⟩
      have hY30 : Y 3 0 = 0 := hzero (.inl h3)
      have h01 := two_mul_abs_le_diag_add_of_posSemidef hY 0 1
      simp only [hY12, hY23, hY30, abs_zero, add_zero]
      linarith [hdiag 2, hdiag 3]
    · have hY01 : Y 0 1 = 0 := hzero (.inr h1)
      have h30 := two_mul_abs_le_diag_add_of_posSemidef hY 3 0
      simp only [hY01, hY12, hY23, abs_zero, zero_add]
      linarith [hdiag 1, hdiag 2]
  · have hY01 : Y 0 1 = 0 := hzero (.inl h0)
    have hY30 : Y 3 0 = 0 := hzero (.inr h0)
    by_cases h1 : 1 ∈ S
    · have h3 : 3 ∉ S := fun h3 ↦ hno13 ⟨h1, h3⟩
      have hY23 : Y 2 3 = 0 := hzero (.inr h3)
      have h12 := two_mul_abs_le_diag_add_of_posSemidef hY 1 2
      simp only [hY01, hY23, hY30, abs_zero, zero_add, add_zero]
      linarith [hdiag 0, hdiag 3]
    · have hY12 : Y 1 2 = 0 := hzero (.inl h1)
      have h23 := two_mul_abs_le_diag_add_of_posSemidef hY 2 3
      simp only [hY01, hY12, hY30, abs_zero, zero_add, add_zero]
      linarith [hdiag 0, hdiag 1]

/-- **Sharpness of Chordality**: `cycleGraphFourCounterexampleMatrix` is `cycleGraph 4`-sparse and
positive semidefinite, yet admits no positive-semidefinite decomposition over the maximal cliques
of `cycleGraph 4`. -/
theorem not_exists_clique_decomp_cycleGraphFourCounterexampleMatrix :
    ¬ ∃ Z : (C : (cycleGraph 4).maximalCliquesFinset) →
        Matrix (C.1 : Set (Fin 4)) (C.1 : Set (Fin 4)) ℝ,
        (∀ C : (cycleGraph 4).maximalCliquesFinset, (Z C).PosSemidef) ∧
        cycleGraphFourCounterexampleMatrix =
          ∑ C : (cycleGraph 4).maximalCliquesFinset,
            (cliqueProj (C.1 : Set (Fin 4)))ᵀ * Z C * cliqueProj (C.1 : Set (Fin 4)) := by
  rintro ⟨Z, hZ, hsum⟩
  let Y (C : (cycleGraph 4).maximalCliquesFinset) : Matrix (Fin 4) (Fin 4) ℝ :=
    (cliqueProj (C.1 : Set (Fin 4)))ᵀ * Z C * cliqueProj (C.1 : Set (Fin 4))
  have hbound :
      2 * (|∑ C, Y C 0 1| + |∑ C, Y C 1 2| + |∑ C, Y C 2 3| + |∑ C, Y C 3 0|) ≤
        ∑ C, (Y C 0 0 + Y C 1 1 + Y C 2 2 + Y C 3 3) := by
    have htri01 : |∑ C, Y C 0 1| ≤ ∑ C, |Y C 0 1| := Finset.abs_sum_le_sum_abs _ _
    have htri12 : |∑ C, Y C 1 2| ≤ ∑ C, |Y C 1 2| := Finset.abs_sum_le_sum_abs _ _
    have htri23 : |∑ C, Y C 2 3| ≤ ∑ C, |Y C 2 3| := Finset.abs_sum_le_sum_abs _ _
    have htri30 : |∑ C, Y C 3 0| ≤ ∑ C, |Y C 3 0| := Finset.abs_sum_le_sum_abs _ _
    have hsum_cl :
        ∑ C : (cycleGraph 4).maximalCliquesFinset,
          2 * (|Y C 0 1| + |Y C 1 2| + |Y C 2 3| + |Y C 3 0|) ≤
          ∑ C : (cycleGraph 4).maximalCliquesFinset,
            (Y C 0 0 + Y C 1 1 + Y C 2 2 + Y C 3 3) :=
      Finset.sum_le_sum fun C _ ↦ trace_ge_two_mul_cycle_edges_of_clique
        ((cycleGraph 4).isClique_of_mem_maximalCliquesFinset C.2) (hZ C)
    have hdist :
        ∑ C : (cycleGraph 4).maximalCliquesFinset,
          2 * (|Y C 0 1| + |Y C 1 2| + |Y C 2 3| + |Y C 3 0|) =
          2 * ((∑ C, |Y C 0 1|) + (∑ C, |Y C 1 2|) + (∑ C, |Y C 2 3|) + (∑ C, |Y C 3 0|)) := by
      rw [← Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
    linarith
  have hentry (i j : Fin 4) : (∑ C, Y C i j) = cycleGraphFourCounterexampleMatrix i j := by
    have h := congrFun₂ hsum i j
    simpa [Y, Matrix.sum_apply] using h.symm
  have hdiag_sum :
      (∑ C, (Y C 0 0 + Y C 1 1 + Y C 2 2 + Y C 3 3)) =
        cycleGraphFourCounterexampleMatrix 0 0 + cycleGraphFourCounterexampleMatrix 1 1 +
        cycleGraphFourCounterexampleMatrix 2 2 + cycleGraphFourCounterexampleMatrix 3 3 := by
    simp only [Finset.sum_add_distrib, hentry]
  rw [hentry 0 1, hentry 1 2, hentry 2 3, hentry 3 0, hdiag_sum] at hbound
  norm_num [cycleGraphFourCounterexampleMatrix_apply] at hbound

end WitnessesAndSharpness

end Optimization
