module

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct

import Mathlib.Algebra.Order.Star.Real

/-!
# Complement-Degree Algebraic Connectivity Bounds and Spectral PSD Certificates

This module establishes the complement-degree lower bound on the combinatorial Laplacian algebraic
connectivity `SimpleGraph.algebraicConnectivity`, a rank-one perturbation certificate for the
second ascending eigenvalue `Matrix.IsHermitian.eigenvaluesInc` of a real symmetric matrix,
row-diagonally dominant and LDLT-residual positive semidefiniteness criteria, and concrete
witnesses on `Fin 2` and `Fin 3`.

## Main results

- **Complement-degree algebraic connectivity bounds**:
  `PaperLib.SimpleGraph.two_mul_minDeg_sub_card_add_two_le_algebraicConnectivity`,
  `PaperLib.SimpleGraph.two_mul_minDegree_sub_card_add_two_le_algebraicConnectivity`.
- **Rank-one second eigenvalue and diagonally dominant LDLT PSD certificates**:
  `PaperLib.Matrix.IsHermitian.eigenvaluesInc_one_le_of_add_vecMulVec_posSemidef`,
  `PaperLib.Matrix.IsHermitian.posSemidef_of_isRowDiagDominant_real`,
  `PaperLib.Matrix.IsHermitian.posSemidef_of_sub_ldlt_diagDom`.
- **Concrete witnesses**:
  `PaperLib.SimpleGraph.three_le_algebraicConnectivity_top_fin_three`,
  `PaperLib.Matrix.eigenvaluesInc_one_witness_fin_two`,
  `PaperLib.Matrix.posSemidef_sub_ldlt_diagDom_witness_fin_two`.

## References

- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2011.
  DOI: 10.1007/978-1-4614-1939-6
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985.
  DOI: 10.1017/cbo9780511810817
- M. Fiedler, *Algebraic connectivity of graphs*, Czechoslovak Mathematical Journal 23 (1973),
  298–305. DOI: 10.21136/cmj.1973.101168
- U. Miekkala, *Graph properties for splitting with grounded Laplacian matrices*, BIT 33 (1993),
  485–495. DOI: 10.1007/bf01990530
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section AlgebraicConnectivityBounds

/-- **Complement-degree algebraic connectivity lower bound**: for any finite simple graph `H` on
a nontrivial vertex set `V` and any `δ : ℕ` with `δ ≤ H.degree v` for every vertex `v`,
`2 * δ - |V| + 2 ≤ H.algebraicConnectivity`. -/
theorem two_mul_minDeg_sub_card_add_two_le_algebraicConnectivity
    {V : Type*} [Fintype V] [Nontrivial V] (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (δ : ℕ) (hδ : ∀ v : V, δ ≤ H.degree v) :
    2 * (δ : ℝ) - (Fintype.card V : ℝ) + 2 ≤ H.algebraicConnectivity := by
  obtain ⟨hmem, -⟩ := H.isLeast_algebraicConnectivity
  rw [H.algebraicConnectivity_def]
  refine le_csInf ⟨H.algebraicConnectivity, hmem⟩ ?_
  rintro _ ⟨y, hy1, hy0, rfl⟩
  classical
  have hsum_all : (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (y u - y v) ^ 2 = (Fintype.card V : ℝ) := by
    have hexp : ∑ u : V, ∑ v : V, (y u - y v) ^ 2 =
        ∑ u : V, ∑ v : V, (y u ^ 2 - 2 * (y u * y v) + y v ^ 2) :=
      Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hexp]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hy1, hy0]
    ring
  have hsplit : (∑ u : V, ∑ v : V, if H.Adj u v then (y u - y v) ^ 2 else 0) +
      (∑ u : V, ∑ v : V, if Hᶜ.Adj u v then (y u - y v) ^ 2 else 0) =
      ∑ u : V, ∑ v : V, (y u - y v) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hadj : H.Adj u v
      · have hnot : ¬ Hᶜ.Adj u v := by simp [_root_.SimpleGraph.compl_adj, hadj]
        simp [hadj, hnot]
      · have hcomp : Hᶜ.Adj u v := (_root_.SimpleGraph.compl_adj H u v).mpr ⟨huv, hadj⟩
        simp [hadj, hcomp]
  have hcompl_le : (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      (if Hᶜ.Adj u v then (y u - y v) ^ 2 else 0) ≤
      2 * ((Fintype.card V : ℝ) - 1 - (δ : ℝ)) := by
    have hsq : ∑ u : V, ∑ v : V, (if Hᶜ.Adj u v then (y u - y v) ^ 2 else 0) ≤
        2 * ∑ u : V, ∑ v : V, (if Hᶜ.Adj u v then (y u ^ 2 + y v ^ 2) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      split_ifs
      · nlinarith [sq_nonneg (y u + y v)]
      · norm_num
    have hdeg_sum : ∑ u : V, ∑ v : V, (if Hᶜ.Adj u v then (y u ^ 2 + y v ^ 2) else 0) =
        2 * ∑ u : V, (Hᶜ.degree u : ℝ) * y u ^ 2 := by
      have hite : ∀ u v : V, (if Hᶜ.Adj u v then y u ^ 2 + y v ^ 2 else (0 : ℝ)) =
          (if Hᶜ.Adj u v then y u ^ 2 else 0) + (if Hᶜ.Adj v u then y v ^ 2 else 0) := by
        intro u v
        by_cases hadj : Hᶜ.Adj u v
        · have hadj' : Hᶜ.Adj v u := hadj.symm
          simp only [hadj, hadj', ↓reduceIte]
        · have hadj' : ¬ Hᶜ.Adj v u := fun h ↦ hadj h.symm
          simp only [hadj, hadj', ↓reduceIte, add_zero]
      simp_rw [hite, Finset.sum_add_distrib]
      have h1 : ∑ u : V, ∑ v : V, (if Hᶜ.Adj u v then y u ^ 2 else (0 : ℝ)) =
          ∑ u : V, (Hᶜ.degree u : ℝ) * y u ^ 2 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hdeg : (Hᶜ.degree u : ℝ) = ∑ v : V, if Hᶜ.Adj u v then (1 : ℝ) else 0 :=
          Hᶜ.degree_eq_sum_if_adj u
        rw [hdeg, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs <;> ring
      have h2 : ∑ u : V, ∑ v : V, (if Hᶜ.Adj v u then y v ^ 2 else (0 : ℝ)) =
          ∑ u : V, (Hᶜ.degree u : ℝ) * y u ^ 2 := by
        rw [Finset.sum_comm]
        exact h1
      rw [h1, h2, two_mul]
    have hdeg_le : ∀ u : V, (Hᶜ.degree u : ℝ) ≤ (Fintype.card V : ℝ) - 1 - (δ : ℝ) := by
      intro u
      have hlt : H.degree u < Fintype.card V := H.degree_lt_card_verts u
      have hleδ : δ ≤ H.degree u := hδ u
      have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos
      rw [_root_.SimpleGraph.degree_compl, Nat.cast_sub (by omega), Nat.cast_sub hcard_pos]
      push_cast
      have hcast : (δ : ℝ) ≤ (H.degree u : ℝ) := Nat.cast_le.mpr hleδ
      linarith only [hcast]
    have hsum_deg : ∑ u : V, (Hᶜ.degree u : ℝ) * y u ^ 2 ≤
        (Fintype.card V : ℝ) - 1 - (δ : ℝ) := by
      calc
        ∑ u : V, (Hᶜ.degree u : ℝ) * y u ^ 2
            ≤ ∑ u : V, ((Fintype.card V : ℝ) - 1 - (δ : ℝ)) * y u ^ 2 :=
              Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right (hdeg_le u) (sq_nonneg _)
        _ = ((Fintype.card V : ℝ) - 1 - (δ : ℝ)) * ∑ u : V, y u ^ 2 :=
              (Finset.mul_sum _ _ _).symm
        _ = (Fintype.card V : ℝ) - 1 - (δ : ℝ) := by rw [hy1, mul_one]
    linarith only [hsq, hdeg_sum, hsum_deg]
  linarith only [hsum_all, hsplit, hcompl_le]

/-- Corollary of `PaperLib.SimpleGraph.two_mul_minDeg_sub_card_add_two_le_algebraicConnectivity`
using the graph minimum degree `H.minDegree`:
`2 * H.minDegree - |V| + 2 ≤ H.algebraicConnectivity`. -/
theorem two_mul_minDegree_sub_card_add_two_le_algebraicConnectivity
    {V : Type*} [Fintype V] [Nontrivial V] (H : _root_.SimpleGraph V) [DecidableRel H.Adj] :
    2 * (H.minDegree : ℝ) - (Fintype.card V : ℝ) + 2 ≤ H.algebraicConnectivity :=
  two_mul_minDeg_sub_card_add_two_le_algebraicConnectivity H H.minDegree H.minDegree_le_degree

/-- Concrete witness on `Fin 3`: the complete graph on `Fin 3` satisfies
`3 ≤ (⊤ : SimpleGraph (Fin 3)).algebraicConnectivity`. -/
theorem three_le_algebraicConnectivity_top_fin_three :
    (3 : ℝ) ≤ (⊤ : _root_.SimpleGraph (Fin 3)).algebraicConnectivity := by
  have h := two_mul_minDeg_sub_card_add_two_le_algebraicConnectivity
    (⊤ : _root_.SimpleGraph (Fin 3)) 2 (fun v ↦ by simp)
  simp only [Fintype.card_fin] at h
  norm_num at h
  exact h

end AlgebraicConnectivityBounds

end PaperLib.SimpleGraph

namespace PaperLib.Matrix

open _root_.Matrix
open scoped _root_.Matrix

section SpectralAndDiagDomBounds

open scoped InnerProductSpace

private lemma dotProduct_ofLp_eq_inner {V : Type*} [Fintype V] (a b : EuclideanSpace ℝ V) :
    (WithLp.ofLp a) ⬝ᵥ (WithLp.ofLp b) = ⟪a, b⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp [dotProduct, RCLike.inner_apply, mul_comm]

/-- **Rank-one second eigenvalue certificate**: for a real symmetric matrix `M` on a nontrivial
finite index type `V`, if `M + c • Matrix.vecMulVec u u - α • 1` is positive semidefinite with
`0 ≤ c`, then `α` is at most the second ascending eigenvalue `hM.eigenvaluesInc 1`. -/
theorem IsHermitian.eigenvaluesInc_one_le_of_add_vecMulVec_posSemidef
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {M : _root_.Matrix V V ℝ} (hM : M.IsHermitian) {u : V → ℝ} {c α : ℝ} (hc : 0 ≤ c)
    (hpsd : (M + c • _root_.Matrix.vecMulVec u u - α • (1 : _root_.Matrix V V ℝ)).PosSemidef) :
    α ≤ hM.eigenvaluesInc ⟨1, Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial V›⟩ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let k₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let k₁ : Fin (Fintype.card V) := ⟨1, Fintype.one_lt_card⟩
  let j₀ : V := e k₀.rev
  let j₁ : V := e k₁.rev
  have hj_ne : j₀ ≠ j₁ := by
    intro h
    have hrev : k₀.rev = k₁.rev := e.injective h
    have hk : k₀ = k₁ := Fin.rev_injective hrev
    have h01 : (0 : ℕ) = 1 := congrArg Fin.val hk
    omega
  let q₁ : V → ℝ := ⇑(hM.eigenvectorBasis j₀)
  let q₂ : V → ℝ := ⇑(hM.eigenvectorBasis j₁)
  let μ₁ : ℝ := hM.eigenvaluesInc k₀
  let μ₂ : ℝ := hM.eigenvaluesInc k₁
  have hμ₁_eq : hM.eigenvalues j₀ = μ₁ := by
    simp [μ₁, _root_.Matrix.IsHermitian.eigenvaluesInc_def,
      _root_.Matrix.IsHermitian.eigenvalues, j₀, e]
  have hμ₂_eq : hM.eigenvalues j₁ = μ₂ := by
    simp [μ₂, _root_.Matrix.IsHermitian.eigenvaluesInc_def,
      _root_.Matrix.IsHermitian.eigenvalues, j₁, e]
  have hMq₁ : M *ᵥ q₁ = μ₁ • q₁ := by
    simpa [q₁, hμ₁_eq] using hM.mulVec_eigenvectorBasis j₀
  have hMq₂ : M *ᵥ q₂ = μ₂ • q₂ := by
    simpa [q₂, hμ₂_eq] using hM.mulVec_eigenvectorBasis j₁
  have hμ_le : μ₁ ≤ μ₂ := hM.eigenvaluesInc_mono (by simp [k₀, k₁])
  have hq₁_sq : q₁ ⬝ᵥ q₁ = 1 := by
    rw [dotProduct_ofLp_eq_inner, inner_self_eq_norm_sq_to_K,
      hM.eigenvectorBasis.orthonormal.1 j₀]
    norm_num
  have hq₂_sq : q₂ ⬝ᵥ q₂ = 1 := by
    rw [dotProduct_ofLp_eq_inner, inner_self_eq_norm_sq_to_K,
      hM.eigenvectorBasis.orthonormal.1 j₁]
    norm_num
  have hq₁₂ : q₁ ⬝ᵥ q₂ = 0 := by
    rw [dotProduct_ofLp_eq_inner]
    exact hM.eigenvectorBasis.orthonormal.2 hj_ne
  have hq₂₁ : q₂ ⬝ᵥ q₁ = 0 := by rw [dotProduct_comm, hq₁₂]
  rcases hc.eq_or_lt with rfl | _
  · have hnonneg := hpsd.dotProduct_mulVec_nonneg q₁
    simp only [zero_smul, add_zero, star_trivial, _root_.Matrix.sub_mulVec,
      _root_.Matrix.smul_mulVec, _root_.Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hMq₁, hq₁_sq, mul_one, sub_nonneg] at hnonneg
    exact hnonneg.trans hμ_le
  · let b₁ : ℝ := u ⬝ᵥ q₂
    let b₂ : ℝ := -(u ⬝ᵥ q₁)
    have hex : ∃ x : V → ℝ, 0 < x ⬝ᵥ x ∧ u ⬝ᵥ x = 0 ∧ x ⬝ᵥ (M *ᵥ x) ≤ μ₂ * (x ⬝ᵥ x) := by
      by_cases hb : b₁ = 0 ∧ b₂ = 0
      · refine ⟨q₂, by rw [hq₂_sq]; norm_num, hb.1, ?_⟩
        rw [hMq₂, dotProduct_smul, smul_eq_mul, hq₂_sq]
      · refine ⟨b₁ • q₁ + b₂ • q₂, ?_, ?_, ?_⟩
        · have hnorm : (b₁ • q₁ + b₂ • q₂) ⬝ᵥ (b₁ • q₁ + b₂ • q₂) = b₁ ^ 2 + b₂ ^ 2 := by
            simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, hq₁_sq, hq₂_sq, hq₁₂, hq₂₁]
            ring
          rw [hnorm]
          rcases not_and_or.mp hb with hb₁ | hb₂
          · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hb₁) (sq_nonneg _)
          · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb₂)
        · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, b₁, b₂]
          ring
        · have hnorm : (b₁ • q₁ + b₂ • q₂) ⬝ᵥ (b₁ • q₁ + b₂ • q₂) = b₁ ^ 2 + b₂ ^ 2 := by
            simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, hq₁_sq, hq₂_sq, hq₁₂, hq₂₁]
            ring
          have hquad : (b₁ • q₁ + b₂ • q₂) ⬝ᵥ (M *ᵥ (b₁ • q₁ + b₂ • q₂)) =
              μ₁ * b₁ ^ 2 + μ₂ * b₂ ^ 2 := by
            simp only [mulVec_add, mulVec_smul, hMq₁, hMq₂, add_dotProduct, dotProduct_add,
              smul_dotProduct, dotProduct_smul, smul_eq_mul, hq₁_sq, hq₂_sq, hq₁₂, hq₂₁]
            ring
          rw [hnorm, hquad]
          nlinarith [sq_nonneg b₁]
    obtain ⟨x, hx_pos, hux, hxMx⟩ := hex
    have hnonneg := hpsd.dotProduct_mulVec_nonneg x
    have hrank1 : x ⬝ᵥ (_root_.Matrix.vecMulVec u u *ᵥ x) = 0 := by
      have hmul : _root_.Matrix.vecMulVec u u *ᵥ x = (u ⬝ᵥ x) • u := by
        ext i
        simp only [_root_.Matrix.mulVec, dotProduct, _root_.Matrix.vecMulVec_apply,
          Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmul, hux, zero_smul, dotProduct_zero]
    have hsub : x ⬝ᵥ ((M + c • _root_.Matrix.vecMulVec u u -
        α • (1 : _root_.Matrix V V ℝ)) *ᵥ x) =
        x ⬝ᵥ (M *ᵥ x) - α * (x ⬝ᵥ x) := by
      rw [_root_.Matrix.sub_mulVec, _root_.Matrix.add_mulVec, _root_.Matrix.smul_mulVec,
        _root_.Matrix.smul_mulVec, _root_.Matrix.one_mulVec, dotProduct_sub, dotProduct_add,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hrank1, mul_zero, add_zero]
    rw [star_trivial, hsub, sub_nonneg] at hnonneg
    have hmul : α * (x ⬝ᵥ x) ≤ μ₂ * (x ⬝ᵥ x) := hnonneg.trans hxMx
    exact le_of_mul_le_mul_right hmul hx_pos

/-- **Real row diagonally dominant PSD criterion**: every real symmetric matrix `R` satisfying
`∑ j ∈ Finset.univ.erase i, |R i j| ≤ R i i` for all `i` is positive semidefinite. -/
theorem IsHermitian.posSemidef_of_isRowDiagDominant_real
    {V : Type*} [Fintype V] [DecidableEq V] {R : _root_.Matrix V V ℝ} (hR : R.IsHermitian)
    (hdom : ∀ i : V, ∑ j ∈ Finset.univ.erase i, |R i j| ≤ R i i) :
    R.PosSemidef := by
  rw [_root_.Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hR, fun v ↦ ?_⟩
  rw [star_trivial]
  have hsym : ∀ i j : V, R j i = R i j := fun i j ↦ by
    simpa [_root_.Matrix.conjTranspose_apply] using congrFun (congrFun hR.eq i) j
  have hquad : v ⬝ᵥ (R *ᵥ v) = ∑ i : V, R i i * v i ^ 2 +
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, R i j * (v i * v j) := by
    have hsplit : ∀ i : V, v i * (R *ᵥ v) i = R i i * v i ^ 2 +
        ∑ j ∈ Finset.univ.erase i, R i j * (v i * v j) := fun i ↦ by
      simp only [_root_.Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ v i * (R i j * v j)) (Finset.mem_univ i)]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [dotProduct, hsplit, Finset.sum_add_distrib]
  have hoff_le : ∑ i : V, ∑ j ∈ Finset.univ.erase i, -(R i j * (v i * v j)) ≤
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, |R i j| * ((v i ^ 2 + v j ^ 2) / 2) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : -(R i j * (v i * v j)) ≤ |R i j| * |v i * v j| := by
      rw [← abs_mul]
      exact neg_le_abs _
    have h2 : |v i * v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  have hsum_abs : ∑ i : V, ∑ j ∈ Finset.univ.erase i, |R i j| * ((v i ^ 2 + v j ^ 2) / 2) =
      ∑ i : V, (∑ j ∈ Finset.univ.erase i, |R i j|) * v i ^ 2 := by
    have hexp : ∑ i : V, ∑ j ∈ Finset.univ.erase i, |R i j| * ((v i ^ 2 + v j ^ 2) / 2) =
        (∑ i : V, (∑ j ∈ Finset.univ.erase i, |R i j|) * v i ^ 2) / 2 +
        (∑ i : V, ∑ j ∈ Finset.univ.erase i, |R i j| * v j ^ 2) / 2 := by
      simp_rw [show ∀ i j : V, |R i j| * ((v i ^ 2 + v j ^ 2) / 2) =
        |R i j| * v i ^ 2 / 2 + |R i j| * v j ^ 2 / 2 from fun _ _ ↦ by ring,
        Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
    have hswap : ∑ i : V, ∑ j ∈ Finset.univ.erase i, |R i j| * v j ^ 2 =
        ∑ i : V, (∑ j ∈ Finset.univ.erase i, |R i j|) * v i ^ 2 := by
      have h1 : ∀ i : V, ∑ j ∈ Finset.univ.erase i, |R i j| * v j ^ 2 =
          (∑ j : V, |R i j| * v j ^ 2) - |R i i| * v i ^ 2 := fun i ↦
        Finset.sum_erase_eq_sub (Finset.mem_univ i)
      have h2 : ∀ i : V, (∑ j ∈ Finset.univ.erase i, |R i j|) * v i ^ 2 =
          (∑ j : V, |R i j| * v i ^ 2) - |R i i| * v i ^ 2 := fun i ↦ by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), sub_mul, Finset.sum_mul]
      simp_rw [h1, h2, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsym j i]
    rw [hexp, hswap]
    ring
  have hdiag_ge : ∑ i : V, (∑ j ∈ Finset.univ.erase i, |R i j|) * v i ^ 2 ≤
      ∑ i : V, R i i * v i ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hdom i) (sq_nonneg _)
  have hneg_sum : -(∑ i : V, ∑ j ∈ Finset.univ.erase i, R i j * (v i * v j)) =
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, -(R i j * (v i * v j)) := by
    simp [Finset.sum_neg_distrib]
  linarith only [hquad, hoff_le, hsum_abs, hdiag_ge, hneg_sum]

/-- **Diagonally dominant LDLT residual PSD certificate**: if `B` is a real symmetric matrix and
`R := B - L * diagonal d * Lᵀ` satisfies `∑ j ∈ Finset.univ.erase i, |R i j| ≤ R i i` for every
`i`, with `0 ≤ d k` for all `k`, then `B` is positive semidefinite. -/
theorem IsHermitian.posSemidef_of_sub_ldlt_diagDom
    {V : Type*} [Fintype V] [DecidableEq V] {B : _root_.Matrix V V ℝ} (hB : B.IsHermitian)
    (L : _root_.Matrix V V ℝ) (d : V → ℝ) (hd : ∀ k : V, 0 ≤ d k)
    (hdom : ∀ i : V,
      ∑ j ∈ Finset.univ.erase i, |(B - L * diagonal d * Lᵀ) i j| ≤
        (B - L * diagonal d * Lᵀ) i i) :
    B.PosSemidef := by
  have hldlt_psd : (L * diagonal d * Lᵀ).PosSemidef := by
    have hdiag_psd : (diagonal d).PosSemidef := PosSemidef.diagonal hd
    simpa [_root_.Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiag_psd.mul_mul_conjTranspose_same L
  have hR_herm : (B - L * diagonal d * Lᵀ).IsHermitian := hB.sub hldlt_psd.isHermitian
  have hR_psd : (B - L * diagonal d * Lᵀ).PosSemidef :=
    IsHermitian.posSemidef_of_isRowDiagDominant_real hR_herm hdom
  simpa [sub_add_cancel] using hR_psd.add hldlt_psd

/-- Concrete witness on `Fin 2`: the rank-one perturbation certificate yields
`2 ≤ λ₁(L(K₂))` for the complete graph Laplacian on `Fin 2`. -/
theorem eigenvaluesInc_one_witness_fin_two :
    (2 : ℝ) ≤ ((⊤ : _root_.SimpleGraph (Fin 2)).isHermitian_lapMatrix ℝ).eigenvaluesInc
      ⟨1, Fintype.one_lt_card⟩ := by
  have hM : ((⊤ : _root_.SimpleGraph (Fin 2)).lapMatrix ℝ).IsHermitian :=
    (⊤ : _root_.SimpleGraph (Fin 2)).isHermitian_lapMatrix ℝ
  have hzero : (⊤ : _root_.SimpleGraph (Fin 2)).lapMatrix ℝ +
      (1 : ℝ) • _root_.Matrix.vecMulVec (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) -
      (2 : ℝ) • (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    ext i j
    simp only [_root_.SimpleGraph.lapMatrix_top, Fintype.card_fin, Nat.cast_ofNat,
      _root_.Matrix.sub_apply, _root_.Matrix.add_apply, _root_.Matrix.of_apply,
      _root_.Matrix.smul_apply, _root_.Matrix.vecMulVec_apply, _root_.Matrix.one_apply,
      _root_.Matrix.ofNat_apply, smul_eq_mul, _root_.Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  exact IsHermitian.eigenvaluesInc_one_le_of_add_vecMulVec_posSemidef hM (by norm_num)
    (hzero ▸ _root_.Matrix.PosSemidef.zero)

/-- Concrete witness on `Fin 2`: `B = [[2, 3], [3, 8]]` is not itself row diagonally dominant,
but `B - L * diagonal d * Lᵀ` with `L = [[1, 0], [2, 1]]` and `d = ![1, 2]` equals
`[[1, 1], [1, 2]]`, certifying `B.PosSemidef` via
`PaperLib.Matrix.IsHermitian.posSemidef_of_sub_ldlt_diagDom`. -/
theorem posSemidef_sub_ldlt_diagDom_witness_fin_two :
    (_root_.Matrix.of fun i j : Fin 2 ↦
      if i = j then (if i = 0 then (2 : ℝ) else 8) else 3).PosSemidef := by
  let B : _root_.Matrix (Fin 2) (Fin 2) ℝ :=
    _root_.Matrix.of fun i j ↦ if i = j then (if i = 0 then (2 : ℝ) else 8) else 3
  let L : _root_.Matrix (Fin 2) (Fin 2) ℝ :=
    _root_.Matrix.of fun i j ↦ if i = j then 1 else if i = 1 then 2 else 0
  let d : Fin 2 → ℝ := ![1, 2]
  have hB : B.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hd : ∀ k : Fin 2, 0 ≤ d k := fun k ↦ by fin_cases k <;> norm_num [d]
  have hdom : ∀ i : Fin 2,
      ∑ j ∈ Finset.univ.erase i, |(B - L * diagonal d * Lᵀ) i j| ≤
        (B - L * diagonal d * Lᵀ) i i := fun i ↦ by
    fin_cases i
    · simp only [Finset.sum_erase_eq_sub, Finset.mem_univ, Fin.sum_univ_two]
      norm_num [B, L, d, _root_.Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [Finset.sum_erase_eq_sub, Finset.mem_univ, Fin.sum_univ_two]
      norm_num [B, L, d, _root_.Matrix.mul_apply, Fin.sum_univ_two]
  exact IsHermitian.posSemidef_of_sub_ldlt_diagDom hB L d hd hdom

end SpectralAndDiagDomBounds

end PaperLib.Matrix
