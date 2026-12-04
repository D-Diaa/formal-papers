module

public import PaperLib.Combinatorics.SpectralGraph.AlgebraicDegree
public import PaperLib.Combinatorics.SimpleGraph.MooreBound

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Spectral Finiteness of Bounded-Degree Graphs of Bounded Algebraic Degree

This module proves that for any fixed bounds `Δ, k : ℕ`, there are only finitely many finite
connected simple graphs (up to isomorphism) with maximum vertex degree at most `Δ` and algebraic
degree at most `k` over `ℚ`, via explicit constructive upper bounds and completely elementary
spectral-combinatorial arguments under standard Lean axioms:

1. **Degree bound on eigenvalues**: Every real adjacency eigenvalue of `G` (and hence every
   complex root of `(G.adjMatrix ℚ).charpoly`) has absolute value at most `Δ` whenever every
   vertex of `G` has degree at most `Δ`.
2. **Vieta coefficient bounds & distinct eigenvalue count**: Applying Vieta's formula to linear
   factorizations `(l.map fun r ↦ X - C r).prod` bounds the coefficients of the minimal
   polynomial `minpoly ℤ z` of every algebraic-integer eigenvalue `z` in terms of `k` and `Δ`,
   yielding an explicit finite upper bound `SimpleGraph.distinctEigenvalueBound k Δ` on the
   number of distinct eigenvalues `(((G.adjMatrix ℚ).charpoly).rootSet ℂ).ncard`.
3. **Diameter–eigenvalue inequality & Moore order bound**: For every connected graph `G`, its
   graph distance satisfies `G.dist u v < (((G.adjMatrix ℚ).charpoly).rootSet ℂ).ncard`, while
   breadth-first distance balls of radius `t` contain at most `SimpleGraph.mooreBoundOdd Δ t`
   vertices. Combining these yields an explicit vertex-count bound
   `SimpleGraph.graphOrderBound k Δ`, finiteness of connected bounded-degree graphs of bounded
   algebraic degree up to isomorphism, and concrete positive and unbounded-order witnesses.

## Main declarations

- **Eigenvalue degree bounds**: `SimpleGraph.abs_adjEigenvalues_le_maxDegree`,
  `SimpleGraph.norm_rootSet_adjMatrix_le_maxDegree`.
- **Vieta bounds & distinct eigenvalue count**: `SimpleGraph.norm_coeff_prod_X_sub_C_le`,
  `SimpleGraph.distinctEigenvalueBound`, `SimpleGraph.distinctEigenvalueBound_def`,
  `SimpleGraph.distinctEigenvalueBound_pos`, `SimpleGraph.ncard_rootSet_charpoly_adjMatrix_le`.
- **Diameter bound, BFS ball bound, and finiteness**:
  `SimpleGraph.dist_lt_ncard_rootSet_of_connected`, `SimpleGraph.card_ball_le_mooreBoundOdd`,
  `SimpleGraph.graphOrderBound`, `SimpleGraph.graphOrderBound_def`,
  `SimpleGraph.card_le_of_connected_algebraicDegree_le`,
  `SimpleGraph.finite_connected_algebraicDegree_le_of_maxDegree_le`,
  `SimpleGraph.exists_iso_connected_algebraicDegree_le_of_maxDegree_le`.
- **Concrete witnesses**: `SimpleGraph.connected_pathGraph_three_witness`,
  `SimpleGraph.degree_pathGraph_three_le`, `SimpleGraph.card_pathGraph_three_le_graphOrderBound`,
  `SimpleGraph.exists_iso_pathGraph_three_connected_algebraicDegree_le`,
  `SimpleGraph.algebraicDegree_completeBipartiteGraph_one_four_mul_add_two`,
  `SimpleGraph.connected_completeBipartiteGraph_witness`.
-/

public section

open scoped BigOperators Finset Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Degree Bound on Adjacency Eigenvalues -/

section EigenvalueDegreeBound

variable {V : Type*} [Fintype V]

/-- **Maximum-degree eigenvalue bound**: if every vertex of a finite simple graph `G` has degree
at most `Δ`, then every real adjacency eigenvalue `G.adjEigenvalues i` satisfies
`|G.adjEigenvalues i| ≤ Δ`. -/
theorem abs_adjEigenvalues_le_maxDegree [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hmax : ∀ v : V, G.degree v ≤ Δ)
    (i : Fin (Fintype.card V)) : |G.adjEigenvalues i| ≤ (Δ : ℝ) := by
  let e : V ≃ Fin (Fintype.card V) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  let v₀ : V := e.symm i
  have hH : (G.adjMatrix ℝ).IsHermitian := G.isHermitian_adjMatrix_real
  have hlam : G.adjEigenvalues i = hH.eigenvalues v₀ := by
    rw [adjEigenvalues_def, Matrix.IsHermitian.eigenvalues]
    simp [v₀, e]
  let x : V → ℝ := ⇑(hH.eigenvectorBasis v₀)
  have hx_ne : x ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero v₀)
  have hV_nonempty : (Finset.univ : Finset V).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact ⟨v₀⟩
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image (Finset.univ : Finset V) (fun w ↦ |x w|)
    hV_nonempty
  have hxu_pos : 0 < |x u| := by
    obtain ⟨w, hw⟩ := Function.ne_iff.mp hx_ne
    exact lt_of_lt_of_le (abs_pos.mpr hw) (hu_max w (Finset.mem_univ w))
  have heig : G.adjMatrix ℝ *ᵥ x = hH.eigenvalues v₀ • x := hH.mulVec_eigenvectorBasis v₀
  have hcoord : ∑ w ∈ G.neighborFinset u, x w = G.adjEigenvalues i * x u := by
    have h0 := congrFun heig u
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, ← hlam] at h0
    exact h0
  have hbound : |G.adjEigenvalues i| * |x u| ≤ (Δ : ℝ) * |x u| := by
    calc |G.adjEigenvalues i| * |x u|
      _ = |G.adjEigenvalues i * x u| := (abs_mul _ _).symm
      _ = |∑ w ∈ G.neighborFinset u, x w| := by rw [hcoord]
      _ ≤ ∑ w ∈ G.neighborFinset u, |x w| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w ∈ G.neighborFinset u, |x u| :=
          Finset.sum_le_sum fun w _ ↦ hu_max w (Finset.mem_univ w)
      _ = (G.degree u : ℝ) * |x u| := by
          rw [Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]
      _ ≤ (Δ : ℝ) * |x u| :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hmax u)) hxu_pos.le
  exact le_of_mul_le_mul_right hbound hxu_pos

/-- **Complex eigenvalue norm bound**: if every vertex of `G` has degree at most `Δ`, then every
complex root `z` of `(G.adjMatrix ℚ).charpoly` satisfies `‖z‖ ≤ Δ`. -/
theorem norm_rootSet_adjMatrix_le_maxDegree [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hmax : ∀ v : V, G.degree v ≤ Δ) {z : ℂ}
    (hz : z ∈ ((G.adjMatrix ℚ).charpoly).rootSet ℂ) : ‖z‖ ≤ (Δ : ℝ) := by
  obtain ⟨i, rfl⟩ := (G.mem_rootSet_charpoly_adjMatrix_iff_exists_adjEigenvalues z).mp hz
  simpa [Complex.norm_real, Real.norm_eq_abs] using G.abs_adjEigenvalues_le_maxDegree hmax i

end EigenvalueDegreeBound

/-! ### 2. Vieta Coefficient Bounds and Explicit Distinct Eigenvalue Count -/

section VietaAndEigenvalueCount

private lemma natDegree_list_prod_X_sub_C_le (l : List ℂ) :
    (l.map fun r : ℂ ↦ Polynomial.X - Polynomial.C r).prod.natDegree ≤ l.length := by
  refine (Polynomial.natDegree_list_prod_le _).trans ?_
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Polynomial.natDegree_X_sub_C, List.length_cons]
    omega

/-- **Vieta coefficient bound**: if every root `r` in a list `l : List ℂ` has norm at most
`M ≥ 0`, then for `j ≤ l.length`, the degree-`j` coefficient of `∏ r ∈ l, (X - C r)` satisfies
`‖p.coeff j‖ ≤ (l.length.choose (l.length - j) : ℝ) * M ^ (l.length - j)`. -/
theorem norm_coeff_prod_X_sub_C_le {M : ℝ} (hM : 0 ≤ M) :
    ∀ (l : List ℂ) (_ : ∀ r ∈ l, ‖r‖ ≤ M) (j : ℕ), j ≤ l.length →
      ‖((l.map fun r : ℂ ↦ Polynomial.X - Polynomial.C r).prod).coeff j‖ ≤
        ((l.length.choose (l.length - j) : ℕ) : ℝ) * M ^ (l.length - j)
  | [], _, j, hj => by
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    simp
  | a :: l, hr, j, hj => by
    have ha : ‖a‖ ≤ M := hr a (List.mem_cons_self ..)
    have hrl : ∀ r ∈ l, ‖r‖ ≤ M := fun r hr' ↦ hr r (List.mem_cons_of_mem _ hr')
    set q : ℂ[X] := (l.map fun r : ℂ ↦ Polynomial.X - Polynomial.C r).prod
    have hq_deg : q.natDegree ≤ l.length := natDegree_list_prod_X_sub_C_le l
    have hprod_eq :
        ((a :: l).map fun r : ℂ ↦ Polynomial.X - Polynomial.C r).prod =
          (Polynomial.X - Polynomial.C a) * q := by
      simp [q]
    rw [hprod_eq, List.length_cons]
    cases j with
    | zero =>
      rw [Nat.sub_zero, Nat.choose_self, Nat.cast_one, one_mul,
        show (Polynomial.X - Polynomial.C a) * q = Polynomial.X * q - Polynomial.C a * q by ring,
        Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, zero_sub, norm_neg,
        Polynomial.coeff_C_mul, norm_mul, pow_succ']
      have ih0 := norm_coeff_prod_X_sub_C_le hM l hrl 0 (Nat.zero_le l.length)
      rw [Nat.sub_zero, Nat.choose_self, Nat.cast_one, one_mul] at ih0
      exact mul_le_mul ha ih0 (norm_nonneg _) hM
    | succ m =>
      have hm_le : m ≤ l.length := Nat.succ_le_succ_iff.mp hj
      rw [Polynomial.coeff_X_sub_C_mul]
      by_cases hm_eq : m = l.length
      · subst hm_eq
        have hq_succ : q.coeff (l.length + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq_deg (Nat.lt_succ_self _))
        rw [hq_succ, mul_zero, sub_zero, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one,
          pow_zero, mul_one]
        have ih_m := norm_coeff_prod_X_sub_C_le hM l hrl l.length le_rfl
        simpa using ih_m
      · have hm_lt : m < l.length := lt_of_le_of_ne hm_le hm_eq
        have hsub : l.length + 1 - (m + 1) = l.length - m := by omega
        have hsub' : l.length - m = (l.length - (m + 1)) + 1 := by omega
        have ih1 := norm_coeff_prod_X_sub_C_le hM l hrl m hm_le
        have ih2 := norm_coeff_prod_X_sub_C_le hM l hrl (m + 1) hm_lt
        rw [hsub]
        calc ‖q.coeff m - a * q.coeff (m + 1)‖
          _ ≤ ‖q.coeff m‖ + ‖a * q.coeff (m + 1)‖ := norm_sub_le _ _
          _ = ‖q.coeff m‖ + ‖a‖ * ‖q.coeff (m + 1)‖ := by rw [norm_mul]
          _ ≤ ((l.length.choose (l.length - m) : ℕ) : ℝ) * M ^ (l.length - m) +
              M * (((l.length.choose (l.length - (m + 1)) : ℕ) : ℝ) *
                M ^ (l.length - (m + 1))) := by
              refine add_le_add ih1 ?_
              exact mul_le_mul ha ih2 (norm_nonneg _) hM
          _ = (((l.length.choose (l.length - m) +
                l.length.choose (l.length - (m + 1)) : ℕ) : ℝ) * M ^ (l.length - m)) := by
              rw [hsub', pow_succ']
              push_cast
              ring
          _ = (((l.length + 1).choose (l.length - m) : ℕ) : ℝ) * M ^ (l.length - m) := by
              have hpas : l.length.choose (l.length - (m + 1)) + l.length.choose (l.length - m) =
                  (l.length + 1).choose (l.length - m) := by
                rw [hsub']
                exact (Nat.choose_succ_succ l.length (l.length - (m + 1))).symm
              rw [add_comm (l.length.choose (l.length - m)), hpas]

/-- Explicit upper bound on the number of distinct adjacency eigenvalues of any finite simple
graph of algebraic degree at most `k` and maximum vertex degree at most `Δ`:
`k * (2 * (2 ^ k * (Δ + 1) ^ k) + 1) ^ (k + 1)`. -/
def distinctEigenvalueBound (k Δ : ℕ) : ℕ :=
  k * (2 * (2 ^ k * (Δ + 1) ^ k) + 1) ^ (k + 1)

/-- Definitional unfolding of `SimpleGraph.distinctEigenvalueBound`. -/
theorem distinctEigenvalueBound_def (k Δ : ℕ) :
    distinctEigenvalueBound k Δ = k * (2 * (2 ^ k * (Δ + 1) ^ k) + 1) ^ (k + 1) := by
  rfl

/-- `SimpleGraph.distinctEigenvalueBound k Δ` is strictly positive whenever `1 ≤ k`. -/
theorem distinctEigenvalueBound_pos {k : ℕ} (hk : 1 ≤ k) (Δ : ℕ) :
    0 < distinctEigenvalueBound k Δ := by
  rw [distinctEigenvalueBound_def]
  positivity

private lemma natDegree_minpoly_int_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hdeg : G.algebraicDegree ≤ k)
    {z : ℂ} (hz : z ∈ ((G.adjMatrix ℚ).charpoly).rootSet ℂ) :
    1 ≤ (minpoly ℤ z).natDegree ∧ (minpoly ℤ z).natDegree ≤ k := by
  have hz_int : _root_.IsIntegral ℤ z := G.forall_rootSet_adjMatrix_isIntegral_int hz
  have hz_rat : _root_.IsIntegral ℚ z := hz_int.tower_top
  have hmap : (minpoly ℤ z).map (algebraMap ℤ ℚ) = minpoly ℚ z :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz_int).symm
  have hdeg_eq : (minpoly ℤ z).natDegree = (minpoly ℚ z).natDegree := by
    rw [← hmap, Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)]
  have hpos : 1 ≤ (minpoly ℤ z).natDegree :=
    hdeg_eq ▸ Nat.succ_le_of_lt (minpoly.natDegree_pos hz_rat)
  have hz_mem_sf : z ∈ G.splittingField := by
    rw [G.splittingField_eq_adjoin]
    exact IntermediateField.subset_adjoin ℚ _ hz
  have hle_sf : IntermediateField.adjoin ℚ {z} ≤ G.splittingField :=
    IntermediateField.adjoin_le_iff.mpr (by simpa using hz_mem_sf)
  have hdvd : (minpoly ℚ z).natDegree ∣ G.algebraicDegree := by
    rw [← IntermediateField.adjoin.finrank hz_rat]
    exact G.algebraicDegree_dvd_of_splittingField_le hle_sf
  have hle_deg : (minpoly ℤ z).natDegree ≤ k := by
    rw [hdeg_eq]
    exact (Nat.le_of_dvd G.algebraicDegree_pos hdvd).trans hdeg
  exact ⟨hpos, hle_deg⟩

private lemma natAbs_coeff_minpoly_int_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k Δ : ℕ}
    (hdeg : G.algebraicDegree ≤ k) (hmax : ∀ v : V, G.degree v ≤ Δ)
    {z : ℂ} (hz : z ∈ ((G.adjMatrix ℚ).charpoly).rootSet ℂ) (j : ℕ) :
    ((minpoly ℤ z).coeff j).natAbs ≤ 2 ^ k * (Δ + 1) ^ k := by
  have hz_int : _root_.IsIntegral ℤ z := G.forall_rootSet_adjMatrix_isIntegral_int hz
  let q : ℤ[X] := minpoly ℤ z
  have hdeg_q : q.natDegree ≤ k := (natDegree_minpoly_int_le G hdeg hz).2
  by_cases hj : q.natDegree < j
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, Int.natAbs_zero]
    exact Nat.zero_le _
  have hj_le : j ≤ q.natDegree := Nat.le_of_not_lt hj
  let qC : ℂ[X] := q.map (algebraMap ℤ ℂ)
  have hqC_monic : qC.Monic := (minpoly.monic hz_int).map _
  have hqC_deg : qC.natDegree = q.natDegree := by
    dsimp [qC]
    exact Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ) q
  have hqC_splits : qC.Splits := IsAlgClosed.splits qC
  have hqC_prod : qC = (qC.roots.map fun r : ℂ ↦ Polynomial.X - Polynomial.C r).prod :=
    hqC_splits.eq_prod_roots_of_monic hqC_monic
  have hcard_roots : Multiset.card qC.roots = q.natDegree := by
    rw [← hqC_deg]
    exact ((Polynomial.splits_iff_card_roots).mp hqC_splits)
  have hq_rat : q.map (algebraMap ℤ ℚ) = minpoly ℚ z :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz_int).symm
  have hdiv_char : minpoly ℚ z ∣ (G.adjMatrix ℚ).charpoly := by
    refine minpoly.dvd ℚ z ?_
    exact (Polynomial.mem_rootSet.mp hz).2
  have hroot_bound : ∀ r ∈ qC.roots, ‖r‖ ≤ (Δ : ℝ) := by
    intro r hr
    have hr_eval : qC.eval r = 0 := Polynomial.isRoot_of_mem_roots hr
    have hcomp : (algebraMap ℤ ℂ) = (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) := by ext; simp
    have hr_aeval_Q : Polynomial.aeval r (minpoly ℚ z) = 0 := by
      rw [← hq_rat, Polynomial.aeval_map_algebraMap]
      change Polynomial.eval₂ ((algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ)) r q = 0
      rw [← hcomp, ← Polynomial.eval_map]
      exact hr_eval
    have hr_char : Polynomial.aeval r (G.adjMatrix ℚ).charpoly = 0 :=
      Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdiv_char hr_aeval_Q
    have hr_rootSet : r ∈ ((G.adjMatrix ℚ).charpoly).rootSet ℂ :=
      Polynomial.mem_rootSet.mpr ⟨(Matrix.charpoly_monic _).ne_zero, hr_char⟩
    exact G.norm_rootSet_adjMatrix_le_maxDegree hmax hr_rootSet
  obtain ⟨l, hl⟩ := Quotient.exists_rep qC.roots
  have hl_coe : (l : Multiset ℂ) = qC.roots := hl
  have hl_len : l.length = q.natDegree := by
    rw [← Multiset.coe_card, hl_coe, hcard_roots]
  have hqC_list : qC = (l.map fun r : ℂ ↦ Polynomial.X - Polynomial.C r).prod := by
    rw [hqC_prod, ← hl_coe, Multiset.map_coe, Multiset.prod_coe]
  have hrl : ∀ r ∈ l, ‖r‖ ≤ (Δ : ℝ) := fun r hr ↦ hroot_bound r (hl_coe ▸ Multiset.mem_coe.mpr hr)
  have hnorm := norm_coeff_prod_X_sub_C_le (Nat.cast_nonneg Δ) l hrl j (hl_len ▸ hj_le)
  rw [← hqC_list, hl_len] at hnorm
  have hcoeff_eq : ‖qC.coeff j‖ = ((q.coeff j).natAbs : ℝ) := by
    simp [qC, Polynomial.coeff_map, Complex.norm_intCast]
  rw [hcoeff_eq] at hnorm
  have hbound_R : ((q.coeff j).natAbs : ℝ) ≤ ((2 ^ k * (Δ + 1) ^ k : ℕ) : ℝ) := by
    calc ((q.coeff j).natAbs : ℝ)
      _ ≤ ((q.natDegree.choose (q.natDegree - j) : ℕ) : ℝ) * (Δ : ℝ) ^ (q.natDegree - j) :=
          hnorm
      _ ≤ ((2 ^ k : ℕ) : ℝ) * (((Δ + 1 : ℕ) : ℝ) ^ k) := by
          have hc : q.natDegree.choose (q.natDegree - j) ≤ 2 ^ k :=
            (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hdeg_q)
          have hpow : (Δ : ℝ) ^ (q.natDegree - j) ≤ ((Δ + 1 : ℕ) : ℝ) ^ k := by
            have hd1 : (1 : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) := by norm_cast; omega
            calc (Δ : ℝ) ^ (q.natDegree - j)
              _ ≤ ((Δ + 1 : ℕ) : ℝ) ^ (q.natDegree - j) := by
                  gcongr; exact Nat.le_succ Δ
              _ ≤ ((Δ + 1 : ℕ) : ℝ) ^ k :=
                  pow_le_pow_right₀ hd1 (Nat.sub_le_of_le_add (by omega))
          exact mul_le_mul (Nat.cast_le.mpr hc) hpow (by positivity) (by positivity)
      _ = ((2 ^ k * (Δ + 1) ^ k : ℕ) : ℝ) := by push_cast; rfl
  exact Nat.cast_le.mp hbound_R

/-- **Explicit distinct eigenvalue count bound**: if a finite simple graph `G` satisfies
`G.algebraicDegree ≤ k` and `∀ v, G.degree v ≤ Δ`, then the number of distinct complex roots of
`(G.adjMatrix ℚ).charpoly` is at most `distinctEigenvalueBound k Δ`. -/
theorem ncard_rootSet_charpoly_adjMatrix_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k Δ : ℕ}
    (hdeg : G.algebraicDegree ≤ k) (hmax : ∀ v : V, G.degree v ≤ Δ) :
    (((G.adjMatrix ℚ).charpoly).rootSet ℂ).ncard ≤ distinctEigenvalueBound k Δ := by
  classical
  let R : Set ℂ := ((G.adjMatrix ℚ).charpoly).rootSet ℂ
  let B : ℕ := 2 ^ k * (Δ + 1) ^ k
  let I : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
  let Φ : Finset (Fin (k + 1) → I) := Finset.univ
  let polys : Finset ℤ[X] :=
    Φ.image fun f ↦ ∑ i : Fin (k + 1), Polynomial.C (f i : ℤ) * Polynomial.X ^ (i : ℕ)
  have hmem_polys : ∀ z ∈ R, minpoly ℤ z ∈ polys := by
    intro z hz
    have hcoeff : ∀ i : Fin (k + 1), (minpoly ℤ z).coeff i ∈ I := fun i ↦ by
      rw [Finset.mem_Icc]
      have hna : ((minpoly ℤ z).coeff i).natAbs ≤ B :=
        natAbs_coeff_minpoly_int_le G hdeg hmax hz i
      have hna_z : (((minpoly ℤ z).coeff i).natAbs : ℤ) ≤ (B : ℤ) := by exact_mod_cast hna
      omega
    let f : Fin (k + 1) → I := fun i ↦ ⟨(minpoly ℤ z).coeff i, hcoeff i⟩
    refine Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩
    have hdeg_lt : (minpoly ℤ z).natDegree < k + 1 :=
      Nat.lt_succ_of_le (natDegree_minpoly_int_le G hdeg hz).2
    have hsum := (minpoly ℤ z).as_sum_range' (k + 1) hdeg_lt
    rw [← Fin.sum_univ_eq_sum_range] at hsum
    conv_rhs => rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.C_mul_X_pow_eq_monomial]
  let target : Finset ℂ := polys.biUnion fun q ↦ (q.map (algebraMap ℤ ℂ)).roots.toFinset
  have hR_sub : R ⊆ (target : Set ℂ) := by
    intro z hz
    have hq_mem : minpoly ℤ z ∈ polys := hmem_polys z hz
    have hz_int : _root_.IsIntegral ℤ z := G.forall_rootSet_adjMatrix_isIntegral_int hz
    have hz_root : z ∈ ((minpoly ℤ z).map (algebraMap ℤ ℂ)).roots := by
      rw [Polynomial.mem_roots ((minpoly.monic hz_int).map _).ne_zero, Polynomial.IsRoot,
        Polynomial.eval_map]
      exact minpoly.aeval ℤ z
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨minpoly ℤ z, hq_mem,
      Multiset.mem_toFinset.mpr hz_root⟩)
  have hcard_target : target.card ≤ distinctEigenvalueBound k Δ := by
    have hdeg_polys : ∀ q ∈ polys, q.natDegree ≤ k := by
      intro q hq
      obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hq
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.isLt)
    have hI_card : I.card = 2 * B + 1 := by
      have hle : (-(B : ℤ)) ≤ (B : ℤ) + 1 := by omega
      have hZ : (I.card : ℤ) = (B : ℤ) + 1 - (-(B : ℤ)) := Int.card_Icc_of_le _ _ hle
      omega
    have hpolys_card : polys.card ≤ (2 * B + 1) ^ (k + 1) := by
      calc polys.card
        _ ≤ Φ.card := Finset.card_image_le
        _ = Fintype.card (Fin (k + 1) → I) := Finset.card_univ
        _ = I.card ^ (k + 1) := by simp
        _ = (2 * B + 1) ^ (k + 1) := by rw [hI_card]
    calc target.card
      _ ≤ ∑ q ∈ polys, ((q.map (algebraMap ℤ ℂ)).roots.toFinset).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ polys, k := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          exact (Multiset.toFinset_card_le _).trans
            ((Polynomial.card_roots' _).trans
              (Polynomial.natDegree_map_le.trans (hdeg_polys q hq)))
      _ = polys.card * k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * B + 1) ^ (k + 1) * k := Nat.mul_le_mul_right k hpolys_card
      _ = distinctEigenvalueBound k Δ := by
          rw [distinctEigenvalueBound_def, mul_comm]
  calc R.ncard
    _ ≤ (target : Set ℂ).ncard := Set.ncard_le_ncard hR_sub target.finite_toSet
    _ = target.card := Set.ncard_coe_finset target
    _ ≤ distinctEigenvalueBound k Δ := hcard_target

end VietaAndEigenvalueCount

/-! ### 3. Diameter–Eigenvalue Inequality, BFS Ball Bound, and Spectral Finiteness -/

section DiameterAndFiniteness

/-- **Diameter–eigenvalue inequality**: in any connected finite simple graph `G`, the graph
distance between any two vertices is strictly less than the number of distinct eigenvalues
`(((G.adjMatrix ℚ).charpoly).rootSet ℂ).ncard`. -/
theorem dist_lt_ncard_rootSet_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (u v : V) :
    G.dist u v < (((G.adjMatrix ℚ).charpoly).rootSet ℂ).ncard := by
  classical
  let hH := G.isHermitian_adjMatrix_real
  let S : Finset ℝ := Finset.univ.image G.adjEigenvalues
  have hncard : (((G.adjMatrix ℚ).charpoly).rootSet ℂ).ncard = S.card := by
    have himg : ((↑) : ℝ → ℂ) '' (S : Set ℝ) = ((G.adjMatrix ℚ).charpoly).rootSet ℂ := by
      ext z
      rw [G.mem_rootSet_charpoly_adjMatrix_iff_exists_adjEigenvalues]
      simp [S, eq_comm]
    rw [← himg, Set.ncard_image_of_injective _ Complex.ofReal_injective, Set.ncard_coe_finset]
  rw [hncard]
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  let p : ℝ[X] := ∏ μ ∈ S, (Polynomial.X - Polynomial.C μ)
  have hp_eval : Polynomial.aeval A p = 0 := by
    apply Matrix.toEuclideanLin.injective
    apply hH.eigenvectorBasis.toBasis.ext
    intro j
    let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
    let i : Fin (Fintype.card V) := e.symm j
    have hlam : hH.eigenvalues j = G.adjEigenvalues i := by
      rw [adjEigenvalues_def, Matrix.IsHermitian.eigenvalues]
    have hiS : G.adjEigenvalues i ∈ S :=
      Finset.mem_image_of_mem G.adjEigenvalues (Finset.mem_univ i)
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun μ ↦ Polynomial.X - Polynomial.C μ) hiS
    have hmul_eig : (A - G.adjEigenvalues i • (1 : Matrix V V ℝ)) *ᵥ
        ⇑(hH.eigenvectorBasis j) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        hH.mulVec_eigenvectorBasis j, hlam, sub_self]
    have hpa : Polynomial.aeval A p *ᵥ ⇑(hH.eigenvectorBasis j) = 0 := by
      dsimp [p]
      rw [hq, mul_comm, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, ← Matrix.mulVec_mulVec, hmul_eig, Matrix.mulVec_zero]
    simpa [Matrix.toLpLin_apply, OrthonormalBasis.coe_toBasis] using congrArg (WithLp.toLp 2) hpa
  have hp_monic : p.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun μ _ ↦ Polynomial.monic_X_sub_C μ
  have hp_deg : p.natDegree = S.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun μ _ ↦ Polynomial.monic_X_sub_C μ]
    simp
  have hp_sum : p = Polynomial.X ^ S.card + ∑ m ∈ Finset.range S.card,
      Polynomial.C (p.coeff m) * Polynomial.X ^ m := by
    have hsplit := p.as_sum_range' (S.card + 1) (Nat.lt_succ_of_le hp_deg.le)
    rw [Finset.sum_range_succ,
      show p.coeff S.card = 1 from hp_deg ▸ hp_monic.coeff_natDegree] at hsplit
    calc p
      _ = ∑ m ∈ Finset.range S.card, Polynomial.monomial m (p.coeff m) +
          Polynomial.monomial S.card (1 : ℝ) := hsplit
      _ = Polynomial.X ^ S.card +
          ∑ m ∈ Finset.range S.card, Polynomial.C (p.coeff m) * Polynomial.X ^ m := by
          rw [add_comm, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_1, one_mul]
          congr 1
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          exact (Polynomial.C_mul_X_pow_eq_monomial).symm
  by_contra! hle
  set d : ℕ := G.dist u v
  have hd_eq : A ^ d = - ∑ m ∈ Finset.range S.card,
      p.coeff m • A ^ (m + (d - S.card)) := by
    have hmul : A ^ (d - S.card) * Polynomial.aeval A p = 0 := by
      rw [hp_eval, Matrix.mul_zero]
    rw [hp_sum, map_add, map_pow, Polynomial.aeval_X, map_sum, Matrix.mul_add] at hmul
    have hpow : A ^ (d - S.card) * A ^ S.card = A ^ d := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have hterms : A ^ (d - S.card) *
        ∑ m ∈ Finset.range S.card,
          Polynomial.aeval A (Polynomial.C (p.coeff m) * Polynomial.X ^ m) =
        ∑ m ∈ Finset.range S.card, p.coeff m • A ^ (m + (d - S.card)) := by
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, ← pow_add, add_comm]
    rw [hpow, hterms] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  have hzero : ∀ m < d, (A ^ m) u v = 0 := fun m hm ↦ by
    rw [adjMatrix_pow_apply_eq_card_walk]
    have hempty : IsEmpty { w : G.Walk u v | w.length = m } := ⟨fun ⟨w, hw⟩ ↦ by
      change w.length = m at hw
      have hdw : d ≤ w.length := G.dist_le w
      omega⟩
    simp [Fintype.card_eq_zero]
  have hRHS : (A ^ d) u v = 0 := by
    rw [hd_eq, Matrix.neg_apply, Matrix.sum_apply]
    have hsum0 : ∑ m ∈ Finset.range S.card, (p.coeff m • A ^ (m + (d - S.card))) u v = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_lt : m < S.card := Finset.mem_range.mp hm
      have hmd : m + (d - S.card) < d := by omega
      simp [Matrix.smul_apply, hzero _ hmd]
    rw [hsum0, neg_zero]
  have hpos : 0 < (A ^ d) u v := by
    rw [adjMatrix_pow_apply_eq_card_walk]
    by_cases hd0 : d = 0
    · have huv : u = v := hG.dist_eq_zero_iff.mp hd0
      subst huv
      rw [hd0, Nat.cast_pos, Fintype.card_pos_iff]
      exact ⟨⟨.nil, rfl⟩⟩
    · obtain ⟨w, hw⟩ := exists_walk_of_dist_ne_zero hd0
      rw [Nat.cast_pos, Fintype.card_pos_iff]
      exact ⟨⟨w, hw⟩⟩
  exact hpos.ne' hRHS

private noncomputable def bfsSphere {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v₀ : V) (m : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun v : V ↦ G.dist v₀ v = m

private lemma mem_bfsSphere {V : Type*} [Fintype V] {G : SimpleGraph V} {v₀ v : V} {m : ℕ} :
    v ∈ bfsSphere G v₀ m ↔ G.dist v₀ v = m := by
  classical simp [bfsSphere]

private lemma card_bfsSphere_zero {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (v₀ : V) : (bfsSphere G v₀ 0).card = 1 := by
  have heq : bfsSphere G v₀ 0 = {v₀} := by
    ext v
    rw [mem_bfsSphere, hG.dist_eq_zero_iff, Finset.mem_singleton, eq_comm]
  rw [heq, Finset.card_singleton]

private lemma card_bfsSphere_one_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hmax : ∀ v : V, G.degree v ≤ Δ) (v₀ : V) :
    (bfsSphere G v₀ 1).card ≤ Δ := by
  have hsub : bfsSphere G v₀ 1 ⊆ G.neighborFinset v₀ := by
    intro v hv
    rw [mem_bfsSphere, dist_eq_one_iff_adj] at hv
    exact (mem_neighborFinset G v₀ v).mpr hv
  exact (Finset.card_le_card hsub).trans
    ((card_neighborFinset_eq_degree G v₀).symm ▸ hmax v₀)

private lemma exists_pred_in_bfsSphere {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {v₀ v : V} {m : ℕ} (hm : 1 ≤ m) (hv : v ∈ bfsSphere G v₀ m) :
    ∃ u ∈ bfsSphere G v₀ (m - 1), G.Adj u v := by
  have hdist : G.dist v₀ v = m := mem_bfsSphere.mp hv
  obtain ⟨p, -, hplen⟩ := hG.exists_path_of_dist v₀ v
  have hne : ¬ p.Nil := fun hnil ↦ by
    have hz := Walk.Nil.length_eq_zero hnil
    omega
  refine ⟨p.penultimate, mem_bfsSphere.mpr ?_, p.adj_penultimate hne⟩
  have hadj : G.Adj p.penultimate v := p.adj_penultimate hne
  have hdrop_len : p.dropLast.length = m - 1 := by
    rw [Walk.length_dropLast, hplen, hdist]
  have hle : G.dist v₀ p.penultimate ≤ m - 1 := hdrop_len ▸ G.dist_le p.dropLast
  have htri : G.dist v₀ v ≤ G.dist v₀ p.penultimate + G.dist p.penultimate v := hG.dist_triangle
  have h1 : G.dist p.penultimate v = 1 := dist_eq_one_iff_adj.mpr hadj
  omega

private lemma card_bfsSphere_succ_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) {Δ : ℕ} (hmax : ∀ v : V, G.degree v ≤ Δ) (v₀ : V) :
    ∀ m : ℕ, (bfsSphere G v₀ (m + 1)).card ≤ Δ * (Δ - 1) ^ m
  | 0 => by simpa using card_bfsSphere_one_le G hmax v₀
  | m + 1 => by
    classical
    have ih := card_bfsSphere_succ_le G hG hmax v₀ m
    let fwd : V → Finset V := fun v ↦
      if hv : v ∈ bfsSphere G v₀ (m + 1) then
        (G.neighborFinset v).erase
          (Classical.choose (exists_pred_in_bfsSphere hG (Nat.succ_pos m) hv))
      else ∅
    have hcov : bfsSphere G v₀ (m + 2) ⊆ (bfsSphere G v₀ (m + 1)).biUnion fwd := by
      intro w hw
      have hw' : w ∈ bfsSphere G v₀ (m + 1 + 1) := hw
      obtain ⟨v, hv, hvw⟩ := exists_pred_in_bfsSphere hG (Nat.succ_pos (m + 1)) hw'
      have hv' : v ∈ bfsSphere G v₀ (m + 1) := by simpa using hv
      rw [Finset.mem_biUnion]
      refine ⟨v, hv', ?_⟩
      dsimp [fwd]
      rw [dite_eq_left hv', Finset.mem_erase, mem_neighborFinset]
      refine ⟨fun heq ↦ ?_, hvw⟩
      have hu := (Classical.choose_spec (exists_pred_in_bfsSphere hG (Nat.succ_pos m) hv')).1
      rw [mem_bfsSphere] at hu
      rw [mem_bfsSphere] at hw'
      have hne : G.dist v₀ w ≠ G.dist v₀
          (Classical.choose (exists_pred_in_bfsSphere hG (Nat.succ_pos m) hv')) := by
        omega
      exact hne (congrArg (G.dist v₀) heq)
    have hcard_fwd : ∀ v ∈ bfsSphere G v₀ (m + 1), (fwd v).card ≤ Δ - 1 := fun v hv ↦ by
      dsimp [fwd]
      rw [dite_eq_left hv]
      have hspec := Classical.choose_spec (exists_pred_in_bfsSphere hG (Nat.succ_pos m) hv)
      have hmem : Classical.choose (exists_pred_in_bfsSphere hG (Nat.succ_pos m) hv) ∈
          G.neighborFinset v :=
        (mem_neighborFinset G v _).mpr hspec.2.symm
      rw [Finset.card_erase_of_mem hmem, card_neighborFinset_eq_degree]
      exact Nat.sub_le_sub_right (hmax v) 1
    calc (bfsSphere G v₀ (m + 2)).card
      _ ≤ ((bfsSphere G v₀ (m + 1)).biUnion fwd).card := Finset.card_le_card hcov
      _ ≤ ∑ v ∈ bfsSphere G v₀ (m + 1), (fwd v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ bfsSphere G v₀ (m + 1), (Δ - 1) := Finset.sum_le_sum hcard_fwd
      _ = (bfsSphere G v₀ (m + 1)).card * (Δ - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (Δ * (Δ - 1) ^ m) * (Δ - 1) := Nat.mul_le_mul_right _ ih
      _ = Δ * (Δ - 1) ^ (m + 1) := by rw [pow_succ, mul_assoc]

/-- **BFS Moore upper bound**: in any connected finite simple graph `G` where every vertex has
degree at most `Δ`, the closed distance ball of radius `t` centered at `v₀` contains at most
`SimpleGraph.mooreBoundOdd Δ t` vertices. -/
theorem card_ball_le_mooreBoundOdd {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) {Δ : ℕ} (hmax : ∀ v : V, G.degree v ≤ Δ)
    (v₀ : V) (t : ℕ) :
    let _ := Classical.decEq V
    (Finset.univ.filter fun v : V ↦ G.dist v₀ v ≤ t).card ≤ mooreBoundOdd Δ t := by
  classical
  let ball : Finset V := Finset.univ.filter fun v : V ↦ G.dist v₀ v ≤ t
  change ball.card ≤ mooreBoundOdd Δ t
  have hsub : ball ⊆ (Finset.range (t + 1)).biUnion (bfsSphere G v₀) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rw [Finset.mem_biUnion]
    exact ⟨G.dist v₀ v, Finset.mem_range.mpr (Nat.lt_succ_of_le hv.2), mem_bfsSphere.mpr rfl⟩
  have hle_sum : ball.card ≤ ∑ m ∈ Finset.range (t + 1), (bfsSphere G v₀ m).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum_split : ∑ m ∈ Finset.range (t + 1), (bfsSphere G v₀ m).card =
      (bfsSphere G v₀ 0).card + ∑ m ∈ Finset.range t, (bfsSphere G v₀ (m + 1)).card := by
    rw [Finset.sum_range_succ']
    omega
  have hsum_bound : ∑ m ∈ Finset.range t, (bfsSphere G v₀ (m + 1)).card ≤
      Δ * ∑ m ∈ Finset.range t, (Δ - 1) ^ m := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ ↦ card_bfsSphere_succ_le G hG hmax v₀ m
  have hzero : (bfsSphere G v₀ 0).card = 1 := card_bfsSphere_zero G hG v₀
  calc ball.card
    _ ≤ ∑ m ∈ Finset.range (t + 1), (bfsSphere G v₀ m).card := hle_sum
    _ = 1 + ∑ m ∈ Finset.range t, (bfsSphere G v₀ (m + 1)).card := by rw [hsum_split, hzero]
    _ ≤ 1 + Δ * ∑ m ∈ Finset.range t, (Δ - 1) ^ m := Nat.add_le_add_left hsum_bound 1
    _ = mooreBoundOdd Δ t := (mooreBoundOdd_def Δ t).symm

/-- Explicit upper bound on the number of vertices of any connected finite simple graph of
algebraic degree at most `k` and maximum vertex degree at most `Δ`:
`mooreBoundOdd Δ (distinctEigenvalueBound k Δ - 1)`. -/
def graphOrderBound (k Δ : ℕ) : ℕ :=
  mooreBoundOdd Δ (distinctEigenvalueBound k Δ - 1)

/-- Definitional unfolding of `SimpleGraph.graphOrderBound`. -/
theorem graphOrderBound_def (k Δ : ℕ) :
    graphOrderBound k Δ = mooreBoundOdd Δ (distinctEigenvalueBound k Δ - 1) := by
  rfl

/-- **Order bound for bounded algebraic degree**: any connected finite simple graph `G` with
`G.algebraicDegree ≤ k` and `∀ v, G.degree v ≤ Δ` has at most `graphOrderBound k Δ` vertices. -/
theorem card_le_of_connected_algebraicDegree_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) {k Δ : ℕ}
    (hdeg : G.algebraicDegree ≤ k) (hmax : ∀ v : V, G.degree v ≤ Δ) :
    Fintype.card V ≤ graphOrderBound k Δ := by
  classical
  obtain ⟨v₀⟩ := hG.nonempty
  have hdist_le : ∀ v : V, G.dist v₀ v ≤ distinctEigenvalueBound k Δ - 1 := fun v ↦ by
    have hlt := G.dist_lt_ncard_rootSet_of_connected hG v₀ v
    have hnc := G.ncard_rootSet_charpoly_adjMatrix_le hdeg hmax
    have hk : 1 ≤ distinctEigenvalueBound k Δ :=
      distinctEigenvalueBound_pos (G.algebraicDegree_pos.trans_le hdeg) Δ
    have hlt' : G.dist v₀ v < distinctEigenvalueBound k Δ := lt_of_lt_of_le hlt hnc
    omega
  have huniv_eq : (Finset.univ : Finset V) =
      Finset.univ.filter fun v : V ↦ G.dist v₀ v ≤ distinctEigenvalueBound k Δ - 1 := by
    ext v
    simp [hdist_le v]
  rw [← Finset.card_univ, huniv_eq, graphOrderBound_def]
  exact G.card_ball_le_mooreBoundOdd hG hmax v₀ (distinctEigenvalueBound k Δ - 1)

/-- **Spectral finiteness theorem (finite canonical representatives)**: for any `k, Δ : ℕ`, the
subtype of connected simple graphs on `Fin n` with `n ≤ graphOrderBound k Δ`,
`algebraicDegree ≤ k`, and maximum degree at most `Δ` is finite. -/
theorem finite_connected_algebraicDegree_le_of_maxDegree_le (k Δ : ℕ) :
    Finite { P : Σ n : Fin (graphOrderBound k Δ + 1), SimpleGraph (Fin n) //
      P.2.Connected ∧ P.2.algebraicDegree ≤ k ∧
        let _ := Classical.decRel P.2.Adj
        ∀ v : Fin P.1, P.2.degree v ≤ Δ } := by
  infer_instance

/-- **Isomorphism coverage**: every finite connected simple graph `G` with `G.algebraicDegree ≤ k`
and `∀ v, G.degree v ≤ Δ` is isomorphic to an element of the finite canonical collection of
bounded-order representatives on `Fin n` (`n ≤ graphOrderBound k Δ`). -/
theorem exists_iso_connected_algebraicDegree_le_of_maxDegree_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) {k Δ : ℕ}
    (hdeg : G.algebraicDegree ≤ k) (hmax : ∀ v : V, G.degree v ≤ Δ) :
    ∃ P : { P : Σ n : Fin (graphOrderBound k Δ + 1), SimpleGraph (Fin n) //
      P.2.Connected ∧ P.2.algebraicDegree ≤ k ∧
        let _ := Classical.decRel P.2.Adj
        ∀ v : Fin P.1, P.2.degree v ≤ Δ },
      Nonempty (G ≃g P.1.2) := by
  classical
  have hcard : Fintype.card V ≤ graphOrderBound k Δ :=
    G.card_le_of_connected_algebraicDegree_le hG hdeg hmax
  let n : Fin (graphOrderBound k Δ + 1) := ⟨Fintype.card V, Nat.lt_succ_of_le hcard⟩
  let e : G ≃g G.overFin (rfl : Fintype.card V = n.1) := G.overFinIso rfl
  refine ⟨⟨⟨n, G.overFin rfl⟩, e.connected_iff.mp hG,
    (e.algebraicDegree_eq).symm.trans_le hdeg, fun v ↦ ?_⟩, ⟨e⟩⟩
  have hv_eq : (G.overFin rfl).degree v = G.degree (e.symm v) := by
    simp
  rw [hv_eq]
  exact hmax (e.symm v)

end DiameterAndFiniteness

/-! ### 4. Concrete Witnesses and Degree-Bounded Separation -/

section ConcreteWitnesses

/-- The path graph `pathGraph 3` is connected. -/
theorem connected_pathGraph_three_witness : (pathGraph 3).Connected := by
  rw [connected_iff]
  refine ⟨fun u v ↦ ?_, ⟨0⟩⟩
  fin_cases u <;> fin_cases v
  · exact Reachable.refl 0
  · exact Adj.reachable (by simp [pathGraph_adj])
  · exact (Adj.reachable (by simp [pathGraph_adj] : (pathGraph 3).Adj 0 1)).trans
      (Adj.reachable (by simp [pathGraph_adj] : (pathGraph 3).Adj 1 2))
  · exact Adj.reachable (by simp [pathGraph_adj])
  · exact Reachable.refl 1
  · exact Adj.reachable (by simp [pathGraph_adj])
  · exact (Adj.reachable (by simp [pathGraph_adj] : (pathGraph 3).Adj 2 1)).trans
      (Adj.reachable (by simp [pathGraph_adj] : (pathGraph 3).Adj 1 0))
  · exact Adj.reachable (by simp [pathGraph_adj])
  · exact Reachable.refl 2

/-- Every vertex of `pathGraph 3` has degree at most `2`. -/
theorem degree_pathGraph_three_le (v : Fin 3) : (pathGraph 3).degree v ≤ 2 :=
  Nat.le_of_lt_succ (by simpa using (pathGraph 3).degree_lt_card_verts v)

/-- Positive non-vacuity witness: `pathGraph 3` is connected with `algebraicDegree ≤ 2` and
maximum degree at most `2`, and indeed `Fintype.card (Fin 3) ≤ graphOrderBound 2 2`. -/
theorem card_pathGraph_three_le_graphOrderBound :
    Fintype.card (Fin 3) ≤ graphOrderBound 2 2 :=
  (pathGraph 3).card_le_of_connected_algebraicDegree_le connected_pathGraph_three_witness
    algebraicDegree_pathGraph_three.le degree_pathGraph_three_le

/-- Concrete representative witness: `pathGraph 3` lies in the finite canonical class of connected
graphs with `algebraicDegree ≤ 2` and maximum degree at most `2`. -/
theorem exists_iso_pathGraph_three_connected_algebraicDegree_le :
    ∃ P : { P : Σ n : Fin (graphOrderBound 2 2 + 1), SimpleGraph (Fin n) //
      P.2.Connected ∧ P.2.algebraicDegree ≤ 2 ∧
        let _ := Classical.decRel P.2.Adj
        ∀ v : Fin P.1, P.2.degree v ≤ 2 },
      Nonempty (pathGraph 3 ≃g P.1.2) :=
  (pathGraph 3).exists_iso_connected_algebraicDegree_le_of_maxDegree_le
    connected_pathGraph_three_witness
    algebraicDegree_pathGraph_three.le degree_pathGraph_three_le

/-- Connectedness of `completeBipartiteGraph α β` for nonempty vertex parts. -/
theorem connected_completeBipartiteGraph_witness {α β : Type*} [Nonempty α] [Nonempty β] :
    (completeBipartiteGraph α β).Connected := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨b₀⟩ := ‹Nonempty β›
  rw [connected_iff]
  refine ⟨fun u v ↦ ?_, ⟨.inl a₀⟩⟩
  rcases u with a₁ | b₁ <;> rcases v with a₂ | b₂
  · exact (Adj.reachable (by simp : (completeBipartiteGraph α β).Adj (.inl a₁) (.inr b₀))).trans
      (Adj.reachable (by simp : (completeBipartiteGraph α β).Adj (.inr b₀) (.inl a₂)))
  · exact Adj.reachable (by simp)
  · exact Adj.reachable (by simp)
  · exact (Adj.reachable (by simp : (completeBipartiteGraph α β).Adj (.inr b₁) (.inl a₀))).trans
      (Adj.reachable (by simp : (completeBipartiteGraph α β).Adj (.inl a₀) (.inr b₂)))

/-- Sharpness witness for the maximum-degree hypothesis: for every `m : ℕ`, the star graph
$K_{1, 4m+2}$ is connected with algebraic degree `2` (so infinitely many non-isomorphic connected
$2$-integral graphs exist once the maximum-degree bound `Δ` is dropped). -/
theorem algebraicDegree_completeBipartiteGraph_one_four_mul_add_two (m : ℕ) :
    (completeBipartiteGraph (Fin 1) (Fin (4 * m + 2))).algebraicDegree = 2 := by
  refine algebraicDegree_completeBipartiteGraph_eq_two ?_
  simp only [Fintype.card_fin, one_mul]
  rintro ⟨r, hr⟩
  have heven : Even (r * r) := ⟨2 * m + 1, by omega⟩
  have hr_even : Even r := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    exact Nat.not_even_iff_odd.mpr (hodd.mul hodd) heven
  obtain ⟨s, rfl⟩ := hr_even
  have hsq : (s + s) * (s + s) = 4 * m + 2 := hr.symm
  have hs : 4 * (s * s) = 4 * m + 2 := by
    calc 4 * (s * s)
      _ = (s + s) * (s + s) := by ring
      _ = 4 * m + 2 := hsq
  let x := s * s
  change 4 * x = 4 * m + 2 at hs
  omega

end ConcreteWitnesses

end SimpleGraph
