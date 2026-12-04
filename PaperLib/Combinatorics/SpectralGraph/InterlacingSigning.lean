/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.HalfPlaneStability.MixedCharpoly
public import PaperLib.Combinatorics.MatchingEnumeration.RootBound
public import PaperLib.Combinatorics.SpectralGraph.EdgeSigning

import PaperLib.Analysis.Complex.HalfPlaneStability.InterlacingFamily
import PaperLib.Combinatorics.SpectralGraph.GodsilGutman

/-!
# Rank-One Decomposition and Marcus–Spielman–Srivastava Bipartite Signing

This module combines the interlacing-family min-max selection theorem and the Godsil–Gutman
expected characteristic polynomial identity to prove Marcus–Spielman–Srivastava's one-sided
Ramanujan signing bound and bipartite good-signing theorem under standard Lean axioms, together
with concrete non-degenerate witnesses on `K_{3,3}` and a non-bipartite spectral contrast on `K₃`.

## Main declarations

- `SimpleGraph.exists_rankOneVec_binaryMixedCharpoly_eq_matchingPoly`.
- `SimpleGraph.exists_maxEigenvalue_signingAdjMatrix_le_matchingPoly_root`,
  `SimpleGraph.exists_maxEigenvalue_signingAdjMatrix_lt_two_mul_sqrt`,
  `SimpleGraph.exists_maxEigenvalue_signingAdjMatrix_le_two_mul_sqrt`,
  `SimpleGraph.IsBipartite.exists_signedSpectralRadius_lt_two_mul_sqrt`,
  `SimpleGraph.IsBipartite.exists_signedSpectralRadius_le_two_mul_sqrt`,
  `SimpleGraph.IsBipartite.exists_isGoodSigning`,
  `SimpleGraph.IsBipartite.exists_isGoodSigning_of_isRegularOfDegree`.
- `SimpleGraph.exists_isGoodSigning_completeBipartiteGraph_fin_three`,
  `SimpleGraph.maxEigenvalue_signingAdjMatrix_negOne_completeGraph_fin_three`,
  `SimpleGraph.minEigenvalue_signingAdjMatrix_negOne_completeGraph_fin_three`,
  `SimpleGraph.signedSpectralRadius_negOne_completeGraph_fin_three`.
-/

public section

open scoped Finset Matrix

namespace SimpleGraph

/-! ### 3. Signed Adjacency Rank-One Decomposition and Uniform Mixed Charpoly -/

section RankOneDecomposition

private noncomputable def edgeEndpoints {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    (e : G.edgeFinset) : V × V :=
  (show ∃ p : V × V, G.Adj p.1 p.2 ∧ s(p.1, p.2) = e.1 from by
    have he : e.1 ∈ G.edgeSet := G.mem_edgeFinset.mp e.2
    revert he; induction e.1 using Sym2.ind with | _ a b => exact fun h ↦ ⟨(a, b), h, rfl⟩).choose

private lemma edgeEndpoints_spec {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    (e : G.edgeFinset) : G.Adj (edgeEndpoints e).1 (edgeEndpoints e).2 ∧
      s((edgeEndpoints e).1, (edgeEndpoints e).2) = e.1 :=
  (show ∃ p : V × V, G.Adj p.1 p.2 ∧ s(p.1, p.2) = e.1 from by
    have he : e.1 ∈ G.edgeSet := G.mem_edgeFinset.mp e.2
    revert he
    induction e.1 using Sym2.ind with | _ a b => exact fun h ↦ ⟨(a, b), h, rfl⟩).choose_spec

private noncomputable def edgeRankOneVec {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (e : G.edgeFinset) (b : Bool) : V → ℝ :=
  Pi.single (edgeEndpoints e).1 1 + (if b then (1 : ℝ) else -1) • Pi.single (edgeEndpoints e).2 1

private lemma edgeRankOneVec_apply {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (e : G.edgeFinset) (b : Bool) (x : V) : edgeRankOneVec e b x =
      (if x = (edgeEndpoints e).1 then (1 : ℝ) else 0) +
        (if b then (1 : ℝ) else -1) * (if x = (edgeEndpoints e).2 then 1 else 0) := by
  rw [edgeRankOneVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.single_apply]

private lemma vecMulVec_edgeRankOneVec_diag {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (e : G.edgeFinset) (b : Bool) (x : V) :
    Matrix.vecMulVec (edgeRankOneVec e b) (edgeRankOneVec e b) x x =
      if x ∈ e.1 then (1 : ℝ) else 0 := by
  obtain ⟨hadj, heq⟩ := edgeEndpoints_spec e
  have huv : (edgeEndpoints e).1 ≠ (edgeEndpoints e).2 := hadj.ne
  rw [← heq, Matrix.vecMulVec_apply, edgeRankOneVec_apply]
  by_cases hxu : x = (edgeEndpoints e).1
  · subst hxu; simp [huv]
  · by_cases hxv : x = (edgeEndpoints e).2
    · subst hxv; cases b <;> simp [Ne.symm huv]
    · simp [hxu, hxv]

private lemma vecMulVec_edgeRankOneVec_offdiag {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (e : G.edgeFinset) (b : Bool) {x y : V} (hxy : x ≠ y) :
    Matrix.vecMulVec (edgeRankOneVec e b) (edgeRankOneVec e b) x y =
      if e.1 = s(x, y) then (if b then (1 : ℝ) else -1) else 0 := by
  obtain ⟨hadj, heq⟩ := edgeEndpoints_spec e
  let u := (edgeEndpoints e).1; let v := (edgeEndpoints e).2
  rw [← heq, Matrix.vecMulVec_apply, edgeRankOneVec_apply, edgeRankOneVec_apply]
  change ((if x = u then (1 : ℝ) else 0) + (if b then 1 else -1) * (if x = v then 1 else 0)) *
    ((if y = u then 1 else 0) + (if b then 1 else -1) * (if y = v then 1 else 0)) =
    if s(u, v) = s(x, y) then (if b then 1 else -1) else 0
  by_cases h1 : u = x ∧ v = y
  · rcases h1 with ⟨hu, hv⟩; rw [hu, hv]; simp [hxy, hxy.symm]
  · by_cases h2 : u = y ∧ v = x
    · rcases h2 with ⟨hu, hv⟩; rw [hu, hv]; simp [hxy, hxy.symm, Sym2.eq_swap]
    · have hne : s(u, v) ≠ s(x, y) := fun h ↦ (Sym2.eq_iff.mp h).elim h1 h2
      simp only [hne, ↓reduceIte]
      by_cases hxu : x = u
      · have hyu : y ≠ u := fun h ↦ hxy (hxu.trans h.symm)
        have hyv : y ≠ v := fun h ↦ h1 ⟨hxu.symm, h.symm⟩; simp [hyu, hyv]
      · by_cases hxv : x = v
        · have hyv : y ≠ v := fun h ↦ hxy (hxv.trans h.symm)
          have hyu : y ≠ u := fun h ↦ h2 ⟨h.symm, hxv.symm⟩; simp [hyu, hyv]
        · simp [hxu, hxv]

private lemma neg_diagonal_degree_add_sum_vecMulVec_eq_signingAdjMatrix {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (σ : EdgeSigning G) :
    -Matrix.diagonal (fun v : V ↦ (G.degree v : ℝ)) + ∑ e : G.edgeFinset, Matrix.vecMulVec
      (edgeRankOneVec e (EdgeSigning.edgeSigningEquivFunBool G σ ⟨e.1, G.mem_edgeFinset.mp e.2⟩))
      (edgeRankOneVec e (EdgeSigning.edgeSigningEquivFunBool G σ ⟨e.1, G.mem_edgeFinset.mp e.2⟩)) =
      G.signingAdjMatrix σ ℝ := by
  ext x y; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply, Matrix.sum_apply,
    signingAdjMatrix_apply]
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte, vecMulVec_edgeRankOneVec_diag]
    rw [Finset.sum_coe_sort G.edgeFinset (fun e ↦ if x ∈ e then (1 : ℝ) else 0), Finset.sum_boole]
    have hfilt : G.edgeFinset.filter (fun e ↦ x ∈ e) = G.incidenceFinset x := by
      ext e; simp only [Finset.mem_filter, G.mem_edgeFinset, mem_incidenceFinset]; exact Iff.rfl
    rw [hfilt, G.card_incidenceFinset_eq_degree, neg_add_cancel, σ.apply_self, Int.cast_zero]
  · simp only [hxy, ↓reduceIte, neg_zero, zero_add,
      vecMulVec_edgeRankOneVec_offdiag _ _ hxy, EdgeSigning.edgeSigningEquivFunBool_apply]
    rw [Finset.sum_coe_sort G.edgeFinset (fun e ↦ if e = s(x, y) then
      (if @decide (σ e = 1) (Classical.propDecidable _) then (1 : ℝ) else -1) else 0)]
    by_cases hadj : G.Adj x y
    · have hmem : s(x, y) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
      rw [Finset.sum_eq_single s(x, y) (fun e _ he ↦ by simp [he]) (fun hnot ↦ absurd hmem hnot)]
      simp only [↓reduceIte]; rcases σ.apply_adj_pm_one hadj with h | h <;> simp [h]
    · have hnot : s(x, y) ∉ G.edgeFinset := fun h ↦ hadj (G.mem_edgeFinset.mp h)
      rw [Finset.sum_eq_zero fun e he ↦ by
        have hne : e ≠ s(x, y) := fun h ↦ hnot (h ▸ he); simp [hne],
        σ.apply_of_not_adj hadj, Int.cast_zero]

private lemma isSymm_maxEigenvalue_eq_of_eq {n : Type*} [Fintype n] {A₁ A₂ : Matrix n n ℝ}
    (h₁ : A₁.IsSymm) (h₂ : A₂.IsSymm) (heq : A₁ = A₂) : h₁.maxEigenvalue = h₂.maxEigenvalue := by
  subst heq; rfl

end RankOneDecomposition

/-- **Rank-one outer-product decomposition and uniform mixed characteristic polynomial**:
every finite simple graph `G` admits rank-one vector pairs `r : G.edgeFinset → Bool → V → ℝ`
realizing every signed adjacency matrix as `-diag(deg) + ∑ e, r_e(σ(e)) r_e(σ(e))ᵀ` and
identifying `Matrix.binaryMixedCharpoly (-diag(deg)) r (fun _ ↦ 1/2) Finset.univ` with
`G.matchingPoly`. -/
theorem exists_rankOneVec_binaryMixedCharpoly_eq_matchingPoly {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ r : G.edgeFinset → Bool → V → ℝ,
      (∀ e : G.edgeFinset, ∃ u v : V, e.1 = s(u, v) ∧ G.Adj u v ∧
        ∀ b : Bool, r e b = Pi.single u 1 + (if b then (1 : ℝ) else -1) • Pi.single v 1) ∧
      (∀ σ : EdgeSigning G,
        -Matrix.diagonal (fun v : V ↦ (G.degree v : ℝ)) +
          ∑ e : G.edgeFinset,
            Matrix.vecMulVec
              (r e (EdgeSigning.edgeSigningEquivFunBool G σ ⟨e.1, G.mem_edgeFinset.mp e.2⟩))
              (r e (EdgeSigning.edgeSigningEquivFunBool G σ ⟨e.1, G.mem_edgeFinset.mp e.2⟩)) =
          G.signingAdjMatrix σ ℝ) ∧
      Matrix.binaryMixedCharpoly (-Matrix.diagonal (fun v : V ↦ (G.degree v : ℝ))) r
        (fun _ ↦ (1 / 2 : ℝ)) Finset.univ = G.matchingPoly := by
  refine ⟨edgeRankOneVec, fun e ↦ ?_,
    neg_diagonal_degree_add_sum_vecMulVec_eq_signingAdjMatrix G, ?_⟩
  · obtain ⟨hadj, heq⟩ := edgeEndpoints_spec e
    exact ⟨(edgeEndpoints e).1, (edgeEndpoints e).2, heq.symm, hadj, fun _ ↦ rfl⟩
  · let eqvUniv : ↥(Finset.univ : Finset G.edgeFinset) ≃ G.edgeFinset :=
      { toFun := Subtype.val
        invFun := fun e ↦ ⟨e, Finset.mem_univ e⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ rfl }
    let eqv : (↥(Finset.univ : Finset G.edgeFinset) → Bool) ≃ EdgeSigning G :=
      (Equiv.arrowCongr
        (eqvUniv.trans (Equiv.subtypeEquivRight fun _ ↦ G.mem_edgeFinset)) (Equiv.refl Bool)).trans
        (EdgeSigning.edgeSigningEquivFunBool G).symm
    rw [Matrix.binaryMixedCharpoly_def]
    have hprod : ∀ b : (↥(Finset.univ : Finset G.edgeFinset) → Bool),
        (∏ e : ↥(Finset.univ : Finset G.edgeFinset),
          if b e then (1 / 2 : ℝ) else 1 - 1 / 2) = (2 : ℝ)⁻¹ ^ G.edgeFinset.card := fun b ↦ by
      have hconst : ∀ e : ↥(Finset.univ : Finset G.edgeFinset),
          (if b e then (1 / 2 : ℝ) else 1 - 1 / 2) = (2 : ℝ)⁻¹ := fun e ↦ by
        cases b e <;> norm_num
      simp_rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        Finset.card_univ, Fintype.card_coe]
    simp_rw [hprod, ← Finset.mul_sum, ← Polynomial.smul_eq_C_mul]
    rw [← G.avg_charpoly_signingAdjMatrix_eq_matchingPoly]
    congr 1
    refine Fintype.sum_equiv eqv _ (fun σ ↦ (G.signingAdjMatrix σ ℝ).charpoly) fun b ↦ ?_
    congr 1
    have hsum_eq :
        (∑ e : ↥(Finset.univ : Finset G.edgeFinset),
          Matrix.vecMulVec (edgeRankOneVec e.1 (b e)) (edgeRankOneVec e.1 (b e))) =
        ∑ e : G.edgeFinset, Matrix.vecMulVec
          (edgeRankOneVec e (EdgeSigning.edgeSigningEquivFunBool G (eqv b)
            ⟨e.1, G.mem_edgeFinset.mp e.2⟩))
          (edgeRankOneVec e (EdgeSigning.edgeSigningEquivFunBool G (eqv b)
            ⟨e.1, G.mem_edgeFinset.mp e.2⟩)) := by
      refine Fintype.sum_equiv eqvUniv _ _ fun e ↦ ?_
      have hbool : b e = EdgeSigning.edgeSigningEquivFunBool G (eqv b)
          ⟨e.1.1, G.mem_edgeFinset.mp e.1.2⟩ := by
        let f := Equiv.arrowCongr
          (eqvUniv.trans (Equiv.subtypeEquivRight fun _ ↦ G.mem_edgeFinset)) (Equiv.refl Bool)
        have happ := congrFun ((EdgeSigning.edgeSigningEquivFunBool G).apply_symm_apply (f b))
          ⟨e.1.1, G.mem_edgeFinset.mp e.1.2⟩
        rw [show eqv b = (EdgeSigning.edgeSigningEquivFunBool G).symm (f b) from rfl, happ]
        have hsymm : (eqvUniv.trans (Equiv.subtypeEquivRight fun _ ↦ G.mem_edgeFinset)).symm
            ⟨e.1.1, G.mem_edgeFinset.mp e.1.2⟩ = e := rfl
        rw [Equiv.arrowCongr_apply]
        simp only [Function.comp_apply, Equiv.refl_apply, hsymm]
      exact congrArg (fun c ↦ Matrix.vecMulVec (edgeRankOneVec e.1 c) (edgeRankOneVec e.1 c)) hbool
    rw [hsum_eq]
    exact neg_diagonal_degree_add_sum_vecMulVec_eq_signingAdjMatrix G (eqv b)

/-! ### 4. Marcus–Spielman–Srivastava One-Sided and Bipartite Good Signing Theorems -/

/-- **Marcus–Spielman–Srivastava One-Sided Root Bound**: every nonempty finite simple graph `G`
admits an edge signing `σ` whose largest signed eigenvalue is bounded above by some root `μ` of
`G.matchingPoly`. -/
theorem exists_maxEigenvalue_signingAdjMatrix_le_matchingPoly_root {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) :
    ∃ σ : EdgeSigning G, ∃ μ ∈ G.matchingPoly.roots,
      (G.isSymm_signingAdjMatrix σ ℝ).maxEigenvalue ≤ μ := by
  classical
  let B : Matrix V V ℝ := -Matrix.diagonal (fun v : V ↦ (G.degree v : ℝ))
  have hB : B.IsSymm := (Matrix.isSymm_diagonal (fun v : V ↦ (G.degree v : ℝ))).neg
  obtain ⟨r, _, hdecomp, hmix⟩ := G.exists_rankOneVec_binaryMixedCharpoly_eq_matchingPoly
  have hp : ∀ e ∈ (Finset.univ : Finset G.edgeFinset),
      0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1 := fun _ _ ↦ by norm_num
  obtain ⟨b, μ, hμ, hmax⟩ := hB.exists_bool_maxEigenvalue_le_root_binaryMixedCharpoly r hp
  rw [hmix] at hμ
  let eqvUniv : ↥(Finset.univ : Finset G.edgeFinset) ≃ G.edgeFinset :=
    { toFun := Subtype.val
      invFun := fun e ↦ ⟨e, Finset.mem_univ e⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  let σ : EdgeSigning G := (EdgeSigning.edgeSigningEquivFunBool G).symm
    (fun e ↦ b ⟨⟨e.1, G.mem_edgeFinset.mpr e.2⟩, Finset.mem_univ _⟩)
  refine ⟨σ, μ, hμ, ?_⟩
  have hmat : B + ∑ e : ↥(Finset.univ : Finset G.edgeFinset),
      Matrix.vecMulVec (r e.1 (b e)) (r e.1 (b e)) = G.signingAdjMatrix σ ℝ := by
    have hsum : (∑ e : ↥(Finset.univ : Finset G.edgeFinset),
        Matrix.vecMulVec (r e.1 (b e)) (r e.1 (b e))) =
        ∑ e : G.edgeFinset, Matrix.vecMulVec
          (r e (EdgeSigning.edgeSigningEquivFunBool G σ ⟨e.1, G.mem_edgeFinset.mp e.2⟩))
          (r e (EdgeSigning.edgeSigningEquivFunBool G σ ⟨e.1, G.mem_edgeFinset.mp e.2⟩)) := by
      refine Fintype.sum_equiv eqvUniv _ _ fun e ↦ ?_
      have hbool : b e = EdgeSigning.edgeSigningEquivFunBool G σ
          ⟨e.1.1, G.mem_edgeFinset.mp e.1.2⟩ := by
        have happ := congrFun ((EdgeSigning.edgeSigningEquivFunBool G).apply_symm_apply
          (fun x ↦ b ⟨⟨x.1, G.mem_edgeFinset.mpr x.2⟩, Finset.mem_univ _⟩))
          ⟨e.1.1, G.mem_edgeFinset.mp e.1.2⟩
        exact happ.symm
      exact congrArg (fun c ↦ Matrix.vecMulVec (r e.1 c) (r e.1 c)) hbool
    rw [hsum]; exact hdecomp σ
  rwa [← isSymm_maxEigenvalue_eq_of_eq _ (G.isSymm_signingAdjMatrix σ ℝ) hmat]

/-- **Marcus–Spielman–Srivastava One-Sided Ramanujan Bound (strict)**: if `G` is nonempty and
every vertex has degree at most `d ≥ 2`, there exists `σ : EdgeSigning G` with
`λ_max(A(G^σ)) < 2 √(d - 1)`. -/
theorem exists_maxEigenvalue_signingAdjMatrix_lt_two_mul_sqrt {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v : V, G.degree v ≤ d) :
    ∃ σ : EdgeSigning G,
      (G.isSymm_signingAdjMatrix σ ℝ).maxEigenvalue < 2 * Real.sqrt ((d : ℝ) - 1) := by
  classical
  obtain ⟨σ, μ, hμ, hle⟩ := G.exists_maxEigenvalue_signingAdjMatrix_le_matchingPoly_root
  have hlt := G.abs_lt_two_mul_sqrt_sub_one_of_mem_roots_matchingPoly hd hdeg hμ
  exact ⟨σ, hle.trans_lt ((le_abs_self μ).trans_lt hlt)⟩

/-- **Marcus–Spielman–Srivastava One-Sided Ramanujan Bound (non-strict)**: if `G` is nonempty and
every vertex has degree at most `d ≥ 2`, there exists `σ : EdgeSigning G` with
`λ_max(A(G^σ)) ≤ 2 √(d - 1)`. -/
theorem exists_maxEigenvalue_signingAdjMatrix_le_two_mul_sqrt {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v : V, G.degree v ≤ d) :
    ∃ σ : EdgeSigning G,
      (G.isSymm_signingAdjMatrix σ ℝ).maxEigenvalue ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by
  obtain ⟨σ, hlt⟩ := G.exists_maxEigenvalue_signingAdjMatrix_lt_two_mul_sqrt hd hdeg
  exact ⟨σ, hlt.le⟩

/-- **Marcus–Spielman–Srivastava Bipartite Ramanujan Signing Theorem (strict)**: every finite
bipartite simple graph `G` with all degrees at most `d ≥ 2` admits an edge signing `σ` satisfying
`G.signedSpectralRadius σ < 2 √(d - 1)`. -/
theorem IsBipartite.exists_signedSpectralRadius_lt_two_mul_sqrt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBipartite) {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v : V, G.degree v ≤ d) :
    ∃ σ : EdgeSigning G, G.signedSpectralRadius σ < 2 * Real.sqrt ((d : ℝ) - 1) := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · refine ⟨1, ?_⟩
    rw [G.signedSpectralRadius_isEmpty]
    have hd_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    positivity
  · obtain ⟨σ, hlt⟩ := G.exists_maxEigenvalue_signingAdjMatrix_lt_two_mul_sqrt hd hdeg
    exact ⟨σ, (hG.signedSpectralRadius_eq_maxEigenvalue σ).symm ▸ hlt⟩

/-- **Marcus–Spielman–Srivastava Bipartite Ramanujan Signing Theorem (non-strict)**: every finite
bipartite simple graph `G` with all degrees at most `d ≥ 2` admits an edge signing `σ` satisfying
`G.signedSpectralRadius σ ≤ 2 √(d - 1)`. -/
theorem IsBipartite.exists_signedSpectralRadius_le_two_mul_sqrt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBipartite) {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v : V, G.degree v ≤ d) :
    ∃ σ : EdgeSigning G, G.signedSpectralRadius σ ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by
  obtain ⟨σ, hlt⟩ := hG.exists_signedSpectralRadius_lt_two_mul_sqrt hd hdeg
  exact ⟨σ, hlt.le⟩

/-- **Marcus–Spielman–Srivastava Bipartite Good Signing Theorem (Gregory's Conjecture for
Bipartite Graphs)**: every finite bipartite simple graph `G` with `1 < G.maxDegree` admits a good
signing (`G.IsGoodSigning σ`). -/
theorem IsBipartite.exists_isGoodSigning {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsBipartite) (hd : 1 < G.maxDegree) :
    ∃ σ : EdgeSigning G, G.IsGoodSigning σ := by
  obtain ⟨σ, hlt⟩ := hG.exists_signedSpectralRadius_lt_two_mul_sqrt (by omega : 2 ≤ G.maxDegree)
    G.degree_le_maxDegree
  exact ⟨σ, (isGoodSigning_iff).mpr ⟨by omega, hlt.le⟩⟩

/-- **Marcus–Spielman–Srivastava Bipartite Regular Good Signing Theorem (Bilu–Linial Conjecture
for Bipartite Graphs)**: every nonempty finite `d`-regular bipartite graph with `d > 1` admits a
good signing satisfying `G.signedSpectralRadius σ ≤ 2 √(d - 1)`. -/
theorem IsBipartite.exists_isGoodSigning_of_isRegularOfDegree {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hG : G.IsBipartite) (hd : 1 < d) (hreg : G.IsRegularOfDegree d) :
    ∃ σ : EdgeSigning G,
      G.IsGoodSigning σ ∧ G.signedSpectralRadius σ ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by
  have hmax : 1 < G.maxDegree := by rwa [hreg.maxDegree_eq]
  obtain ⟨σ, hσ⟩ := hG.exists_isGoodSigning hmax
  exact ⟨σ, hσ, ((hreg.isGoodSigning_iff σ).mp hσ).2⟩

/-! ### 5. Concrete Non-Degenerate and Non-Bipartite Contrast Witnesses -/

section Witnesses

/-- Non-degenerate bipartite witness on `K_{3,3} = completeBipartiteGraph (Fin 3) (Fin 3)`:
`K_{3,3}` is `3`-regular and admits a good signing with strict bound `ρ(K_{3,3}^σ) < 2 √2`. -/
theorem exists_isGoodSigning_completeBipartiteGraph_fin_three :
    ∃ σ : EdgeSigning (completeBipartiteGraph (Fin 3) (Fin 3)),
      @IsGoodSigning (Fin 3 ⊕ Fin 3) _ (completeBipartiteGraph (Fin 3) (Fin 3))
          (Classical.decRel _) σ ∧
        (completeBipartiteGraph (Fin 3) (Fin 3)).signedSpectralRadius σ < 2 * Real.sqrt 2 := by
  classical
  let K := completeBipartiteGraph (Fin 3) (Fin 3)
  have hbip : K.IsBipartite := SimpleGraph.IsBipartite.completeBipartiteGraph (Fin 3) (Fin 3)
  have hreg : K.IsRegularOfDegree 3 := fun v ↦ by
    rcases v with a | b
    · have hset : K.neighborFinset (Sum.inl a) = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext w; rcases w with x | y <;> simp [K, mem_neighborFinset, completeBipartiteGraph_adj]
      rw [← card_neighborFinset_eq_degree, hset, Finset.card_map, Finset.card_univ,
        Fintype.card_fin]
    · have hset : K.neighborFinset (Sum.inr b) = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext w; rcases w with x | y <;> simp [K, mem_neighborFinset, completeBipartiteGraph_adj]
      rw [← card_neighborFinset_eq_degree, hset, Finset.card_map, Finset.card_univ,
        Fintype.card_fin]
  have hdeg : ∀ v, K.degree v ≤ 3 := fun v ↦ (hreg.degree_eq v).le
  obtain ⟨σ, hlt⟩ := hbip.exists_signedSpectralRadius_lt_two_mul_sqrt (d := 3) (by omega) hdeg
  have hgood : @IsGoodSigning (Fin 3 ⊕ Fin 3) _ K (Classical.decRel _) σ :=
    (hreg.isGoodSigning_iff σ).mpr ⟨by omega, hlt.le⟩
  have h3 : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  rw [h3] at hlt
  exact ⟨σ, hgood, hlt⟩

private lemma signingAdjMatrix_negOne_completeGraph_fin_three_apply (i j : Fin 3) :
    (completeGraph (Fin 3)).signingAdjMatrix (EdgeSigning.negOne (completeGraph (Fin 3))) ℝ i j =
      if i = j then 0 else -1 := by
  by_cases hij : i = j
  · subst hij; simp
  · have hadj : (completeGraph (Fin 3)).Adj i j := hij
    simp [hij, EdgeSigning.negOne_apply_adj hadj]

private lemma quad_signingAdjMatrix_negOne_completeGraph_fin_three (c : Fin 3 → ℝ) :
    let A := (completeGraph (Fin 3)).signingAdjMatrix
      (EdgeSigning.negOne (completeGraph (Fin 3))) ℝ
    c ⬝ᵥ (A *ᵥ c) = -2 * (c 0 * c 1 + c 1 * c 2 + c 2 * c 0) := by
  intro A
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, A,
    signingAdjMatrix_negOne_completeGraph_fin_three_apply]
  norm_num
  ring

/-- On the non-bipartite graph `K₃` with `σ = negOne K₃`, `λ_max(A(K₃^σ)) = 1 < 2`. -/
theorem maxEigenvalue_signingAdjMatrix_negOne_completeGraph_fin_three :
    ((completeGraph (Fin 3)).isSymm_signingAdjMatrix
      (EdgeSigning.negOne (completeGraph (Fin 3))) ℝ).maxEigenvalue = 1 := by
  let G := completeGraph (Fin 3)
  let σ := EdgeSigning.negOne G
  let hsym := G.isSymm_signingAdjMatrix σ ℝ
  let A := G.signingAdjMatrix σ ℝ
  have hle : hsym.maxEigenvalue ≤ 1 := by
    refine hsym.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    have hq := quad_signingAdjMatrix_negOne_completeGraph_fin_three c
    have hcc : c ⬝ᵥ c = c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three, sq]
    have hsq : 0 ≤ (c 0 + c 1 + c 2) ^ 2 := sq_nonneg _
    change c ⬝ᵥ (A *ᵥ c) ≤ 1 * (c ⬝ᵥ c)
    rw [hq, hcc]
    linarith
  have hge : 1 ≤ hsym.maxEigenvalue := by
    let v : Fin 3 → ℝ := ![1, -1, 0]
    have hv : v ≠ 0 := fun h0 ↦ by have hv0 := congrFun h0 0; norm_num [v] at hv0
    have hAv : A *ᵥ v = (1 : ℝ) • v := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, A, G, σ, v]
    exact (hsym.eigenvalue_mem_Icc_of_mulVec_eq_smul hv hAv).2
  exact le_antisymm hle hge

/-- On the non-bipartite graph `K₃` with `σ = negOne K₃`, `λ_min(A(K₃^σ)) = -2 ≠ -λ_max`. -/
theorem minEigenvalue_signingAdjMatrix_negOne_completeGraph_fin_three :
    ((completeGraph (Fin 3)).isSymm_signingAdjMatrix
      (EdgeSigning.negOne (completeGraph (Fin 3))) ℝ).minEigenvalue = -2 := by
  let G := completeGraph (Fin 3)
  let σ := EdgeSigning.negOne G
  let hsym := G.isSymm_signingAdjMatrix σ ℝ
  let A := G.signingAdjMatrix σ ℝ
  have hge : -2 ≤ hsym.minEigenvalue := by
    refine hsym.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    have hq := quad_signingAdjMatrix_negOne_completeGraph_fin_three c
    have hcc : c ⬝ᵥ c = c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three, sq]
    have hsq₁ : 0 ≤ (c 0 - c 1) ^ 2 := sq_nonneg _
    have hsq₂ : 0 ≤ (c 1 - c 2) ^ 2 := sq_nonneg _
    have hsq₃ : 0 ≤ (c 2 - c 0) ^ 2 := sq_nonneg _
    change -2 * (c ⬝ᵥ c) ≤ c ⬝ᵥ (A *ᵥ c)
    rw [hq, hcc]
    linarith
  have hle : hsym.minEigenvalue ≤ -2 := by
    let w : Fin 3 → ℝ := ![1, 1, 1]
    have hw : w ≠ 0 := fun h0 ↦ by have hw0 := congrFun h0 0; norm_num [w] at hw0
    have hAw : A *ᵥ w = (-2 : ℝ) • w := by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, A, G, σ, w] <;> norm_num
    exact (hsym.eigenvalue_mem_Icc_of_mulVec_eq_smul hw hAw).1
  exact le_antisymm hle hge

/-- On the non-bipartite graph `K₃` with `σ = negOne K₃`, `ρ(K₃^σ) = 2` (driven by `|λ_min| = 2`
while `λ_max = 1`), contrasting with the bipartite symmetry `ρ = λ_max`. -/
theorem signedSpectralRadius_negOne_completeGraph_fin_three :
    (completeGraph (Fin 3)).signedSpectralRadius
      (EdgeSigning.negOne (completeGraph (Fin 3))) = 2 := by
  rw [signedSpectralRadius_eq_max_maxEigenvalue_neg_minEigenvalue,
    maxEigenvalue_signingAdjMatrix_negOne_completeGraph_fin_three,
    minEigenvalue_signingAdjMatrix_negOne_completeGraph_fin_three]
  norm_num

end Witnesses

end SimpleGraph
