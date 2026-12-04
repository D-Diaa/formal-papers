/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.CoulsonIntegral
public import PaperLib.Combinatorics.SkewSpectrum.MatchingSachs
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Skew Energy, Coulson Integral Formula, Coefficient Quasi-Order, and Vertex Switching

This module develops the **skew energy** $\mathcal{E}_s(S) = \sum_{\lambda \in \mathrm{Sp}(S)}
|\lambda|$ of real skew-symmetric matrices and oriented graphs (`Matrix.skewEnergy`), proves
nonnegativity and edge-count evaluation of `Matrix.skewCharpolyCoeff`, derives the Coulson-type
logarithmic integral formula on both $(0, \infty)$ and $\mathbb{R}$, establishes monotonicity and
strict equality rigidity for the coefficientwise skew quasi-order (`Matrix.SkewCoeffLe`,
`Matrix.SkewCoeffLt`), and proves switching-equivalence invariance (`Matrix.SwitchingEquiv`) via
sign-diagonal conjugation.

## Main declarations

* **Skew characteristic polynomial coefficients**:
  `Matrix.IsAlternating.skewCharpolyCoeff_nonneg`,
  `Matrix.skewCharpolyCoeff_nonneg_of_transpose_eq_neg`,
  `SimpleGraph.IsSkewAdjMatrix.skewCharpolyCoeff_nonneg`,
  `SimpleGraph.IsSkewAdjMatrix.skewCharpolyCoeff_two`.
* **Skew energy and Coulson integral formula**:
  `Matrix.skewEnergy`, `Matrix.skewEnergy_def`, `Matrix.skewEnergy_nonneg`,
  `Matrix.skewEnergy_of_charpoly_eq`, `Matrix.skewEnergy_reindex`,
  `Matrix.skewEnergy_conj_of_mul_eq_one`, `Matrix.skewEnergy_sign_diagonal_conj`,
  `Matrix.skewEnergy_neg`, `Matrix.skewEnergy_zero`, `Matrix.skewEnergy_isEmpty`,
  `Matrix.skewEnergy_eq_sum_abs_eigenvalues`, `Matrix.integrableOn_skewEnergy_Ioi`,
  `Matrix.integrable_skewEnergy`, `Matrix.two_div_pi_mul_integral_Ioi_skewEnergy`,
  `Matrix.one_div_pi_mul_integral_skewEnergy`, `Matrix.skewEnergy_eq_two_mul_sqrt_of_quartic`.
* **Coefficientwise skew quasi-order**:
  `Matrix.SkewCoeffLe`, `Matrix.skewCoeffLe_def`, `Matrix.skewCoeffLe_iff`,
  `Matrix.SkewCoeffLt`, `Matrix.skewCoeffLt_def`, `Matrix.skewCoeffLt_iff`,
  `Matrix.SkewCoeffLe.refl`, `Matrix.SkewCoeffLe.trans`,
  `Matrix.SkewCoeffLe.trans_skewCoeffLt`, `Matrix.SkewCoeffLt.trans_skewCoeffLe`,
  `Matrix.SkewCoeffLt.trans`, `Matrix.SkewCoeffLe.skewEnergy_le`,
  `Matrix.SkewCoeffLt.skewEnergy_lt`, `Matrix.eq_of_skewCoeffLe_of_skewEnergy_eq`.
* **Vertex switching and switching equivalence**:
  `Matrix.switchVerts`, `Matrix.switchVerts_def`, `Matrix.switchVerts_apply`,
  `Matrix.SwitchingEquiv`, `Matrix.switchingEquiv_def`, `Matrix.switchingEquiv_iff`,
  `Matrix.switchingEquiv_iff_exists_switchVerts`,
  `Matrix.switchingEquiv_iff_reflTransGen_switchVerts`,
  `Matrix.SwitchingEquiv.refl`, `Matrix.SwitchingEquiv.symm`, `Matrix.SwitchingEquiv.trans`,
  `SimpleGraph.IsSkewAdjMatrix.switchVerts`, `SimpleGraph.IsSkewAdjMatrix.switchingEquiv`,
  `Matrix.SwitchingEquiv.charpoly_eq`, `Matrix.SwitchingEquiv.skewEnergy_eq`,
  `SimpleGraph.Iso.skewEnergy_reindex`.
* **Concrete witnesses**:
  `SimpleGraph.skewAdjMatrixCycleGraphFourNeg`,
  `SimpleGraph.skewAdjMatrixCycleGraphFourPos`,
  `SimpleGraph.isSkewAdjMatrix_cycleGraph_four_neg`,
  `SimpleGraph.isSkewAdjMatrix_cycleGraph_four_pos`,
  `SimpleGraph.charpoly_cycleGraph_four_neg`, `SimpleGraph.charpoly_cycleGraph_four_pos`,
  `SimpleGraph.skewEnergy_cycleGraph_four_neg`, `SimpleGraph.skewEnergy_cycleGraph_four_pos`,
  `SimpleGraph.not_switchingEquiv_cycleGraph_four`.
-/

@[expose] public section

open Matrix Polynomial MeasureTheory Filter Set
open scoped Finset

/-! ### 1. Nonnegativity and Second Coefficient of `skewCharpolyCoeff` -/

namespace Matrix

section SkewCharpolyProps

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every skew characteristic polynomial coefficient of a real alternating matrix is
nonnegative. -/
theorem IsAlternating.skewCharpolyCoeff_nonneg {S : Matrix V V ℝ} (hS : S.IsAlternating)
    (k : ℕ) : 0 ≤ S.skewCharpolyCoeff k := by
  rcases Nat.even_or_odd k with hev | hodd
  · by_cases hle : k ≤ Fintype.card V
    · rw [skewCharpolyCoeff_eq_sum_minors S hle, hev.neg_one_pow, one_mul]
      refine Finset.sum_nonneg fun s hs ↦ ?_
      have hcard : Even (Fintype.card s) := by
        rw [Fintype.card_coe, (Finset.mem_powersetCard.mp hs).2]
        exact hev
      exact ((hS.submatrix Subtype.val).isSquare_det_of_even hcard).nonneg
    · rw [skewCharpolyCoeff_of_gt S (Nat.lt_of_not_le hle)]
  · rw [hS.skewCharpolyCoeff_eq_zero_of_odd hodd]

/-- Every skew characteristic polynomial coefficient of a real skew-symmetric matrix `Sᵀ = -S` is
nonnegative. -/
theorem skewCharpolyCoeff_nonneg_of_transpose_eq_neg {S : Matrix V V ℝ} (hS : Sᵀ = -S) (k : ℕ) :
    0 ≤ S.skewCharpolyCoeff k :=
  ((isAlternating_iff_transpose_eq_neg (fun _ hx ↦ by linarith) S).mpr hS).skewCharpolyCoeff_nonneg
    k

end SkewCharpolyProps

end Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every skew characteristic polynomial coefficient of a skew adjacency matrix of a finite simple
graph is nonnegative. -/
theorem IsSkewAdjMatrix.skewCharpolyCoeff_nonneg {G : SimpleGraph V} {S : Matrix V V ℝ}
    (hS : G.IsSkewAdjMatrix S) (k : ℕ) : 0 ≤ S.skewCharpolyCoeff k :=
  hS.isAlternating.skewCharpolyCoeff_nonneg k

/-- The second skew characteristic polynomial coefficient of any skew adjacency matrix of `G`
equals the number of edges `#G.edgeFinset`. -/
theorem IsSkewAdjMatrix.skewCharpolyCoeff_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Matrix V V ℝ} (hS : G.IsSkewAdjMatrix S) :
    S.skewCharpolyCoeff 2 = (G.edgeFinset.card : ℝ) := by
  classical
  rw [hS.skewCharpolyCoeff_eq_matchingCount_add_sum_of_even even_two]
  have hfilt : (G.elemEvenSubgraphs 2).filter (fun U ↦ 0 < U.cycleCount) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro U hU
    obtain ⟨hUm, hUc⟩ := Finset.mem_filter.mp hU
    have hU' := mem_elemEvenSubgraphs_iff.mp hUm
    rw [ElemEvenSubgraph.cycleCount_def] at hUc
    obtain ⟨C, hC⟩ := Finset.card_pos.mp hUc
    obtain ⟨c, hc, rfl⟩ := hU'.2.1 C hC
    have hsub : cycleSupport s(c, c⁻¹) ⊆
        U.edges.biUnion Sym2.toFinset ∪ U.cycles.biUnion cycleSupport :=
      Finset.subset_union_right.trans' (Finset.subset_biUnion_of_mem cycleSupport hC)
    have hcard := Finset.card_le_card hsub
    rw [cycleSupport_pair_inv, hU'.2.2.2.2.2] at hcard
    linarith [hc.four_le_card_support]
  have hm : G.matchingCount 2 = G.edgeFinset.card := by
    rw [matchingCount_def]
    refine (Finset.card_bij (fun e _ ↦ ({e} : Finset (Sym2 V)))
      (fun e he ↦ mem_kMatchings_iff.mpr ?_)
      (fun _ _ _ _ h ↦ Finset.singleton_injective h)
      (fun M hM ↦ ?_)).symm
    · have he' : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
      have hcard : #(Sym2.toFinset e) = 2 :=
        Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet he')
      exact ⟨fun _ hx ↦ by rw [Finset.mem_singleton.mp hx]; exact he',
        fun _ h₁ _ h₂ hne ↦ absurd ((Finset.mem_singleton.mp h₁).trans
          (Finset.mem_singleton.mp h₂).symm) hne,
        by simpa using hcard⟩
    · have hM' := mem_kMatchings_iff.mp hM
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (by linarith [hM'.two_mul_card_eq])
      exact ⟨e, G.mem_edgeFinset.mpr (hM'.mem_edgeSet (Finset.mem_singleton_self e)), rfl⟩
  rw [hfilt, Finset.sum_empty, add_zero, hm]

end SimpleGraph

/-! ### 2. Skew Energy and Coulson Integral Formula -/

namespace Matrix

section SkewEnergyDefs

variable {V W : Type*} [Fintype V] [DecidableEq V]

/-- The **skew energy** of a finite real matrix `S : Matrix V V ℝ`, defined as the sum of norms
of the complex roots (counted with multiplicity) of its characteristic polynomial:
`((S.charpoly.map (algebraMap ℝ ℂ)).roots.map norm).sum`. -/
noncomputable def skewEnergy (S : Matrix V V ℝ) : ℝ :=
  ((S.charpoly.map (algebraMap ℝ ℂ)).roots.map norm).sum

/-- Definitional unfolding of `Matrix.skewEnergy`. -/
theorem skewEnergy_def (S : Matrix V V ℝ) :
    S.skewEnergy = ((S.charpoly.map (algebraMap ℝ ℂ)).roots.map norm).sum :=
  rfl

/-- The skew energy of any finite real square matrix is nonnegative. -/
theorem skewEnergy_nonneg (S : Matrix V V ℝ) : 0 ≤ S.skewEnergy := by
  rw [skewEnergy_def]
  refine Multiset.sum_nonneg fun x hx ↦ ?_
  obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx
  exact norm_nonneg z

/-- Two finite real square matrices with equal characteristic polynomials have equal skew
energy. -/
theorem skewEnergy_of_charpoly_eq [Fintype W] [DecidableEq W]
    {S : Matrix V V ℝ} {T : Matrix W W ℝ} (h : S.charpoly = T.charpoly) :
    S.skewEnergy = T.skewEnergy := by
  simp only [skewEnergy_def, h]

/-- Reindexing a square matrix along an equivalence preserves its skew energy. -/
theorem skewEnergy_reindex [Fintype W] [DecidableEq W] (e : V ≃ W) (S : Matrix V V ℝ) :
    (Matrix.reindex e e S).skewEnergy = S.skewEnergy :=
  skewEnergy_of_charpoly_eq (Matrix.charpoly_reindex e S)

/-- Similarity invariance of `Matrix.skewEnergy`: if `P * Q = 1`, then
`(P * S * Q).skewEnergy = S.skewEnergy`. -/
theorem skewEnergy_conj_of_mul_eq_one (S : Matrix V V ℝ) {P Q : Matrix V V ℝ}
    (hPQ : P * Q = 1) :
    (P * S * Q).skewEnergy = S.skewEnergy := by
  have hQP : Q * P = 1 := mul_eq_one_comm.mp hPQ
  refine skewEnergy_of_charpoly_eq ?_
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQP, Matrix.one_mul]

/-- Sign-diagonal similarity invariance of `Matrix.skewEnergy`: for `d : V → ℝ` with
`d v ∈ {1, -1}`, `(diagonal d * S * diagonal d).skewEnergy = S.skewEnergy`. -/
theorem skewEnergy_sign_diagonal_conj (S : Matrix V V ℝ) {d : V → ℝ}
    (hd : ∀ v, d v = 1 ∨ d v = -1) :
    (diagonal d * S * diagonal d).skewEnergy = S.skewEnergy :=
  skewEnergy_conj_of_mul_eq_one S (diagonal_mul_diagonal_eq_one hd)

/-- Negating a matrix preserves its skew energy. -/
@[simp]
theorem skewEnergy_neg (S : Matrix V V ℝ) : (-S).skewEnergy = S.skewEnergy := by
  let p : Polynomial ℂ := S.charpoly.map (algebraMap ℝ ℂ)
  let q : Polynomial ℂ := (-S).charpoly.map (algebraMap ℝ ℂ)
  have hp_monic : p.Monic := S.charpoly_monic.map (algebraMap ℝ ℂ)
  have hsplit : p.Splits := IsAlgClosed.splits p
  have hdeg : p.natDegree = Fintype.card V := by
    dsimp [p]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      S.charpoly_natDegree_eq_dim]
  have hcard : p.roots.card = Fintype.card V :=
    (Polynomial.splits_iff_card_roots.mp hsplit).trans hdeg
  have hp_prod : p = (p.roots.map fun z ↦ X - C z).prod :=
    hsplit.eq_prod_roots_of_monic hp_monic
  have hq_prod : q = ((p.roots.map Neg.neg).map fun z ↦ X - C z).prod := by
    apply Polynomial.funext
    intro x
    dsimp [q]
    rw [← Matrix.charpoly_map, Matrix.eval_charpoly]
    have hmat : Matrix.scalar V x - (-S).map (algebraMap ℝ ℂ) =
        (-1 : ℂ) • (Matrix.scalar V (-x) - S.map (algebraMap ℝ ℂ)) := by
      ext i j
      by_cases hij : i = j
      · simp [hij, Matrix.scalar_apply]; ring
      · simp [hij, Matrix.scalar_apply]
    rw [hmat, Matrix.det_smul, ← Matrix.eval_charpoly, Matrix.charpoly_map]
    change (-1 : ℂ) ^ Fintype.card V * p.eval (-x) = _
    nth_rw 1 [hp_prod]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_multiset_prod, Multiset.map_map]
    have hneg := Multiset.prod_map_neg (p.roots.map fun z ↦ -x - z)
    rw [Multiset.card_map, hcard, Multiset.map_map] at hneg
    rw [← hneg]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun z _ ↦ ?_)
    dsimp only [Function.comp_def]
    ring
  have hroots : q.roots = p.roots.map Neg.neg := by
    rw [hq_prod, Polynomial.roots_multiset_prod_X_sub_C]
  rw [skewEnergy_def, skewEnergy_def]
  change (q.roots.map norm).sum = (p.roots.map norm).sum
  rw [hroots, Multiset.map_map]
  simp only [Function.comp_def, norm_neg]

/-- The zero matrix has skew energy `0`. -/
@[simp]
theorem skewEnergy_zero : (0 : Matrix V V ℝ).skewEnergy = 0 := by
  rw [skewEnergy_def]
  have hchar : ((0 : Matrix V V ℝ).charpoly.map (algebraMap ℝ ℂ)) = X ^ Fintype.card V := by
    rw [Matrix.charpoly_zero, Polynomial.map_pow, Polynomial.map_X]
  rw [hchar, Polynomial.roots_X_pow, Multiset.map_nsmul, Multiset.sum_nsmul]
  simp

/-- Any matrix on an empty vertex type has skew energy `0`. -/
@[simp]
theorem skewEnergy_isEmpty [IsEmpty V] (S : Matrix V V ℝ) : S.skewEnergy = 0 := by
  have h0 : S = 0 := Matrix.ext fun i _ ↦ isEmptyElim i
  rw [h0, skewEnergy_zero]

end SkewEnergyDefs

section SkewHermitianLift

variable {V : Type*}

/-- The complex Hermitian lift `i • S` of a real matrix `S : Matrix V V ℝ`. -/
noncomputable def skewHermitianLift (S : Matrix V V ℝ) : Matrix V V ℂ :=
  Complex.I • S.map (algebraMap ℝ ℂ)

/-- Definitional unfolding of `Matrix.skewHermitianLift`. -/
theorem skewHermitianLift_def (S : Matrix V V ℝ) :
    skewHermitianLift S = Complex.I • S.map (algebraMap ℝ ℂ) :=
  rfl

/-- For any real skew-symmetric matrix `Sᵀ = -S`, its lift `i • S` is Hermitian. -/
theorem isHermitian_skewHermitianLift {S : Matrix V V ℝ} (hS : Sᵀ = -S) :
    (skewHermitianLift S).IsHermitian := by
  ext i j
  have hji : S j i = -S i j := by
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hS i) j
  simp [skewHermitianLift, Matrix.conjTranspose_apply, hji]

end SkewHermitianLift

section CoulsonFormula

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma charpoly_map_complex_eq_prod_eigenvalues {S : Matrix V V ℝ} (hS : Sᵀ = -S) :
    let hH := isHermitian_skewHermitianLift hS
    S.charpoly.map (algebraMap ℝ ℂ) =
      ∏ j : V, (X - C (-(Complex.I * (hH.eigenvalues j : ℂ)))) := by
  intro hH
  apply Polynomial.funext
  intro z
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_neg_eq_add]
  have hmat : Matrix.scalar V z - S.map (algebraMap ℝ ℂ) =
      (-Complex.I) • (Matrix.scalar V (Complex.I * z) - skewHermitianLift S) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
        Matrix.map_apply, Matrix.smul_apply, skewHermitianLift, smul_eq_mul,
        Complex.coe_algebraMap]
      calc z - (S i i : ℂ) = (-Complex.I * Complex.I) * (z - (S i i : ℂ)) := by simp
        _ = (-Complex.I) * (Complex.I * z - Complex.I * (S i i : ℂ)) := by ring
    · simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.map_apply, Matrix.smul_apply, skewHermitianLift, smul_eq_mul,
        Complex.coe_algebraMap]
      calc 0 - (S i j : ℂ) = (-Complex.I * Complex.I) * -(S i j : ℂ) := by simp
        _ = (-Complex.I) * (0 - Complex.I * (S i j : ℂ)) := by ring
  rw [← Matrix.charpoly_map, Matrix.eval_charpoly, hmat,
    Matrix.det_smul, ← Matrix.eval_charpoly, hH.charpoly_eq, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  calc (-Complex.I) * (Complex.I * z - (hH.eigenvalues j : ℂ))
      = (-Complex.I * Complex.I) * z + Complex.I * (hH.eigenvalues j : ℂ) := by ring
    _ = z + Complex.I * (hH.eigenvalues j : ℂ) := by simp

/-- For any real skew-symmetric matrix `Sᵀ = -S`, its skew energy equals the sum of absolute
values of the real eigenvalues of the Hermitian lift `I • S`. -/
theorem skewEnergy_eq_sum_abs_eigenvalues {S : Matrix V V ℝ} (hS : Sᵀ = -S) :
    S.skewEnergy = ∑ j : V, |(isHermitian_skewHermitianLift hS).eigenvalues j| := by
  rw [skewEnergy_def, charpoly_map_complex_eq_prod_eigenvalues hS, Finset.prod_eq_multiset_prod,
    show (Finset.univ.val.map fun j : V ↦ X - C (-(Complex.I *
        ((isHermitian_skewHermitianLift hS).eigenvalues j : ℂ)))) =
      ((Finset.univ.val.map fun j : V ↦
        -(Complex.I * ((isHermitian_skewHermitianLift hS).eigenvalues j : ℂ))).map
        fun a : ℂ ↦ X - C a) by rw [Multiset.map_map]; rfl,
    Polynomial.roots_multiset_prod_X_sub_C, Multiset.map_map]
  simp only [Function.comp_def, norm_neg, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  rfl

private lemma one_le_skewCoeffSum {S : Matrix V V ℝ} (hS : Sᵀ = -S) (N : ℕ) (t : ℝ) :
    (1 : ℝ) ≤ ∑ k ∈ Finset.range (N + 1), S.skewCharpolyCoeff (2 * k) * t ^ (2 * k) := by
  have h0 : (0 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
  have hterm := Finset.single_le_sum
    (f := fun k ↦ S.skewCharpolyCoeff (2 * k) * t ^ (2 * k))
    (fun k _ ↦ mul_nonneg (skewCharpolyCoeff_nonneg_of_transpose_eq_neg hS (2 * k))
      (by rw [pow_mul]; exact pow_nonneg (sq_nonneg t) k))
    h0
  simpa using hterm

private lemma skewCoeffSum_eq_of_le {S : Matrix V V ℝ} {N : ℕ}
    (hN : Fintype.card V / 2 ≤ N) (t : ℝ) :
    ∑ k ∈ Finset.range (Fintype.card V / 2 + 1), S.skewCharpolyCoeff (2 * k) * t ^ (2 * k) =
      ∑ k ∈ Finset.range (N + 1), S.skewCharpolyCoeff (2 * k) * t ^ (2 * k) := by
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [skewCharpolyCoeff_of_gt S (by omega), zero_mul]

private lemma skewCoeffSum_eq_one_add_Icc (S : Matrix V V ℝ) (t : ℝ) :
    ∑ k ∈ Finset.range (Fintype.card V / 2 + 1), S.skewCharpolyCoeff (2 * k) * t ^ (2 * k) =
      1 + ∑ k ∈ Finset.Icc 1 (Fintype.card V / 2), S.skewCharpolyCoeff (2 * k) * t ^ (2 * k) := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _),
    Nat.mul_zero, skewCharpolyCoeff_zero, pow_zero, mul_one, zero_add,
    Nat.succ_eq_add_one, ← Order.succ_eq_add_one, Finset.Ico_succ_right_eq_Icc]

private lemma sq_skewCoeffSum_eq_prod_eigenvalues {S : Matrix V V ℝ} (hS : Sᵀ = -S) (t : ℝ) :
    let hH := isHermitian_skewHermitianLift hS
    (∑ k ∈ Finset.range (Fintype.card V / 2 + 1),
        S.skewCharpolyCoeff (2 * k) * t ^ (2 * k)) ^ 2 =
      ((Finset.univ.val.map hH.eigenvalues).map fun μ ↦ 1 + μ ^ 2 * t ^ 2).prod := by
  intro hH
  have hodd : ∀ m : ℕ, Odd m → S.skewCharpolyCoeff m = 0 := fun m hm ↦
    ((isAlternating_iff_transpose_eq_neg (fun _ hx ↦ by linarith) S).mpr
      hS).skewCharpolyCoeff_eq_zero_of_odd hm
  by_cases ht : t = 0
  · subst ht
    rw [skewCoeffSum_eq_one_add_Icc]
    have h0 : ∑ k ∈ Finset.Icc 1 (Fintype.card V / 2),
        S.skewCharpolyCoeff (2 * k) * (0 : ℝ) ^ (2 * k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [zero_pow (by omega), mul_zero]
    rw [h0, add_zero, one_pow]
    symm
    refine Multiset.prod_eq_one fun x hx ↦ ?_
    obtain ⟨μ, _, rfl⟩ := Multiset.mem_map.mp hx
    ring
  · let n := Fintype.card V
    have hsum_full :
        ∑ k ∈ Finset.range (n + 1), S.skewCharpolyCoeff k * t ^ k =
          ∑ k ∈ Finset.range (n / 2 + 1), S.skewCharpolyCoeff (2 * k) * t ^ (2 * k) := by
      have hsub : (Finset.range (n / 2 + 1)).image (2 * ·) ⊆ Finset.range (n + 1) := by
        intro m hm
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        rw [Finset.mem_range] at hk ⊢
        omega
      rw [← Finset.sum_sdiff hsub]
      have hzero : ∑ m ∈ Finset.range (n + 1) \ (Finset.range (n / 2 + 1)).image (2 * ·),
          S.skewCharpolyCoeff m * t ^ m = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_image] at hm
        have hm_odd : Odd m := by
          rw [Nat.odd_iff]
          by_contra hev
          have hm2 : m % 2 = 0 := by omega
          exact hm.2 ⟨m / 2, Finset.mem_range.mpr (by omega), by omega⟩
        rw [hodd m hm_odd, zero_mul]
      rw [hzero, zero_add, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    have hC :
        ((∑ k ∈ Finset.range (n / 2 + 1), S.skewCharpolyCoeff (2 * k) * t ^ (2 * k) : ℝ) : ℂ) =
          ∏ j : V, (1 + Complex.I * ((hH.eigenvalues j : ℂ) * (t : ℂ))) := by
      have h1 : ((∑ k ∈ Finset.range (n + 1), S.skewCharpolyCoeff k * t ^ k : ℝ) : ℂ) =
          (t : ℂ) ^ n * (S.charpoly.map (algebraMap ℝ ℂ)).eval ((t : ℂ)⁻¹) := by
        nth_rw 1 [S.charpoly_eq_sum_skewCharpolyCoeff]
        rw [Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
        push_cast
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp only [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        have hpow : (t : ℂ) ^ n * ((t : ℂ)⁻¹) ^ (n - k) = (t : ℂ) ^ k := by
          have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
          rw [inv_pow, ← div_eq_mul_inv]
          conv_lhs =>
            lhs
            rw [show n = k + (n - k) by omega, pow_add]
          exact mul_div_cancel_right₀ _ (pow_ne_zero _ htC)
        rw [mul_left_comm, hpow]
        rfl
      rw [← hsum_full, h1, charpoly_map_complex_eq_prod_eigenvalues hS, Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_neg_eq_add]
      change (t : ℂ) ^ Fintype.card V * _ = _
      rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
      rw [mul_add, mul_inv_cancel₀ htC]
      ring
    have hns := congrArg Complex.normSq hC
    rw [Complex.normSq_ofReal, ← sq] at hns
    rw [hns]
    have hprod_ns :
        ∀ (s : Finset V) (f : V → ℂ),
          Complex.normSq (∏ j ∈ s, f j) = ∏ j ∈ s, Complex.normSq (f j) :=
      fun s f ↦ map_prod Complex.normSq f s
    rw [hprod_ns, Finset.prod_eq_multiset_prod]
    congr 1
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun j _ ↦ ?_
    have hre : (1 + Complex.I * ((hH.eigenvalues j : ℂ) * (t : ℂ))).re = 1 := by
      simp [Complex.mul_re]
    have him : (1 + Complex.I * ((hH.eigenvalues j : ℂ) * (t : ℂ))).im = hH.eigenvalues j * t := by
      simp [Complex.mul_im]
    rw [Complex.normSq_apply, hre, him]
    dsimp only [Function.comp_def]
    ring

/-- Integrability on `(0, ∞)` of the Coulson integrand associated to any real skew-symmetric
matrix `Sᵀ = -S`. -/
theorem integrableOn_skewEnergy_Ioi {S : Matrix V V ℝ} (hS : Sᵀ = -S) :
    IntegrableOn
      (fun t : ℝ ↦
        Real.log (∑ k ∈ Finset.range (Fintype.card V / 2 + 1),
          S.skewCharpolyCoeff (2 * k) * t ^ (2 * k)) / t ^ 2)
      (Ioi 0) :=
  Real.integrableOn_log_div_sq_of_sq_eq_prod
    (fun t _ ↦ lt_of_lt_of_le zero_lt_one (one_le_skewCoeffSum hS _ t))
    (fun t _ ↦ sq_skewCoeffSum_eq_prod_eigenvalues hS t)

/-- Coulson integral formula on `(0, ∞)` for the skew energy of a real skew-symmetric matrix
`Sᵀ = -S`:
`(2 / π) * ∫ t in Ioi 0, log (∑ k, c_{2k}(S) * t ^ (2 * k)) / t ^ 2 = S.skewEnergy`. -/
theorem two_div_pi_mul_integral_Ioi_skewEnergy {S : Matrix V V ℝ} (hS : Sᵀ = -S) :
    (2 / Real.pi) *
        ∫ t in Ioi (0 : ℝ),
          Real.log (∑ k ∈ Finset.range (Fintype.card V / 2 + 1),
            S.skewCharpolyCoeff (2 * k) * t ^ (2 * k)) / t ^ 2 =
      S.skewEnergy := by
  have hint := Real.two_div_pi_mul_integral_Ioi_log_div_sq_eq_sum_abs
    (fun t _ ↦ lt_of_lt_of_le zero_lt_one (one_le_skewCoeffSum hS _ t))
    (fun t _ ↦ sq_skewCoeffSum_eq_prod_eigenvalues hS t)
  rw [hint, Multiset.map_map, skewEnergy_eq_sum_abs_eigenvalues hS]
  rfl

/-- Integrability on all of `ℝ` of the Coulson integrand associated to any real skew-symmetric
matrix `Sᵀ = -S`. -/
theorem integrable_skewEnergy {S : Matrix V V ℝ} (hS : Sᵀ = -S) :
    Integrable
      (fun t : ℝ ↦
        Real.log (1 + ∑ k ∈ Finset.Icc 1 (Fintype.card V / 2),
          S.skewCharpolyCoeff (2 * k) * t ^ (2 * k)) / t ^ 2) := by
  let g : ℝ → ℝ := fun t ↦
    Real.log (1 + ∑ k ∈ Finset.Icc 1 (Fintype.card V / 2),
      S.skewCharpolyCoeff (2 * k) * t ^ (2 * k)) / t ^ 2
  have hIoi : IntegrableOn g (Ioi 0) := by
    simpa only [g, ← skewCoeffSum_eq_one_add_Icc S] using integrableOn_skewEnergy_Ioi hS
  have heven : ∀ t : ℝ, g (-t) = g t := fun t ↦ by
    simp only [g, neg_sq]
    congr 3
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_mul, neg_sq, ← pow_mul]
  have hIic : IntegrableOn g (Iic 0) := by
    have hm : MeasurableEmbedding (fun x : ℝ ↦ -x) := (Homeomorph.neg ℝ).measurableEmbedding
    have hpre : IntegrableOn (g ∘ fun x ↦ -x) ((fun x ↦ -x) ⁻¹' Ioi 0) :=
      (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg _) hm).mpr hIoi
    have hpre_eq : ((fun x : ℝ ↦ -x) ⁻¹' Ioi (0 : ℝ)) = Iio 0 := by ext x; simp
    have hIio : IntegrableOn g (Iio 0) := by
      rw [hpre_eq] at hpre
      exact hpre.congr_fun (fun t _ ↦ heven t) measurableSet_Iio
    exact hIio.congr_set_ae MeasureTheory.Iio_ae_eq_Iic.symm
  have hU : IntegrableOn g (Iic 0 ∪ Ioi 0) := integrableOn_union.mpr ⟨hIic, hIoi⟩
  rwa [Iic_union_Ioi, integrableOn_univ] at hU

/-- Coulson integral formula on `ℝ` for the skew energy of a real skew-symmetric matrix
`Sᵀ = -S`:
`(1 / π) * ∫ t : ℝ, log (1 + ∑_{k=1}^{⌊n/2⌋} c_{2k}(S) * t ^ (2k)) / t ^ 2 = S.skewEnergy`. -/
theorem one_div_pi_mul_integral_skewEnergy {S : Matrix V V ℝ} (hS : Sᵀ = -S) :
    (1 / Real.pi) *
        ∫ t : ℝ,
          Real.log (1 + ∑ k ∈ Finset.Icc 1 (Fintype.card V / 2),
            S.skewCharpolyCoeff (2 * k) * t ^ (2 * k)) / t ^ 2 =
      S.skewEnergy := by
  let f : ℝ → ℝ := fun t ↦
    Real.log (1 + ∑ k ∈ Finset.Icc 1 (Fintype.card V / 2),
      S.skewCharpolyCoeff (2 * k) * t ^ (2 * k)) / t ^ 2
  have hf_abs : ∀ t : ℝ, f t = f |t| := fun t ↦ by
    simp only [f, sq_abs]
    congr 3
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_mul, ← sq_abs t, ← pow_mul]
  have hint : ∫ t : ℝ, f t = 2 * ∫ t in Ioi (0 : ℝ), f t := by
    calc ∫ t : ℝ, f t
        = ∫ t : ℝ, f |t| := by simp_rw [← hf_abs]
      _ = 2 * ∫ t in Ioi (0 : ℝ), f t := _root_.integral_comp_abs
  rw [hint, ← mul_assoc, show (1 / Real.pi) * 2 = 2 / Real.pi by ring]
  simpa only [f, ← skewCoeffSum_eq_one_add_Icc S] using two_div_pi_mul_integral_Ioi_skewEnergy hS

/-- Exact quartic evaluation of `Matrix.skewEnergy`: if `Sᵀ = -S`, every coefficient `c_{2k}(S)`
for `3 ≤ k` vanishes (so at most `1`, `c_2`, and `c_4` contribute), and `4 * c_4 ≤ c_2 ^ 2`,
then `S.skewEnergy = 2 * √(c_2 + 2 * √c_4)`. -/
theorem skewEnergy_eq_two_mul_sqrt_of_quartic {S : Matrix V V ℝ} (hS : Sᵀ = -S)
    (hvanish : ∀ k, 3 ≤ k → S.skewCharpolyCoeff (2 * k) = 0)
    (hdisc : 4 * S.skewCharpolyCoeff 4 ≤ S.skewCharpolyCoeff 2 ^ 2) :
    S.skewEnergy =
      2 * Real.sqrt (S.skewCharpolyCoeff 2 + 2 * Real.sqrt (S.skewCharpolyCoeff 4)) := by
  let a : ℝ := S.skewCharpolyCoeff 2
  let b : ℝ := S.skewCharpolyCoeff 4
  have ha0 : 0 ≤ a := skewCharpolyCoeff_nonneg_of_transpose_eq_neg hS 2
  have hb0 : 0 ≤ b := skewCharpolyCoeff_nonneg_of_transpose_eq_neg hS 4
  have hdisc0 : 0 ≤ a ^ 2 - 4 * b := sub_nonneg.mpr hdisc
  have hsqrt_le : Real.sqrt (a ^ 2 - 4 * b) ≤ a := by
    rw [Real.sqrt_le_iff]
    exact ⟨ha0, by linarith⟩
  let r1 : ℝ := (a + Real.sqrt (a ^ 2 - 4 * b)) / 2
  let r2 : ℝ := (a - Real.sqrt (a ^ 2 - 4 * b)) / 2
  have hr1 : 0 ≤ r1 := by dsimp [r1]; positivity
  have hr2 : 0 ≤ r2 := by dsimp [r2]; linarith
  let μ1 : ℝ := Real.sqrt r1
  let μ2 : ℝ := Real.sqrt r2
  have hμ1_sq : μ1 ^ 2 = r1 := Real.sq_sqrt hr1
  have hμ2_sq : μ2 ^ 2 = r2 := Real.sq_sqrt hr2
  have hsum_r : r1 + r2 = a := by dsimp [r1, r2]; ring
  have hprod_r : r1 * r2 = b := by
    dsimp [r1, r2]
    have hsq : Real.sqrt (a ^ 2 - 4 * b) ^ 2 = a ^ 2 - 4 * b := Real.sq_sqrt hdisc0
    linarith
  have hsum_eq : ∀ t : ℝ,
      ∑ k ∈ Finset.range (Fintype.card V / 2 + 1), S.skewCharpolyCoeff (2 * k) * t ^ (2 * k) =
        1 + a * t ^ 2 + b * t ^ 4 := by
    intro t
    have hN : Fintype.card V / 2 ≤ max (Fintype.card V / 2) 2 := le_max_left _ _
    rw [skewCoeffSum_eq_of_le hN t]
    have h2 : 2 ≤ max (Fintype.card V / 2) 2 := le_max_right _ _
    rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right h2 1))]
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.mul_zero, skewCharpolyCoeff_zero, pow_zero, mul_one]
      rfl
    · intro k hk hnot
      rw [Finset.mem_range, not_lt] at hnot
      rw [hvanish k hnot, zero_mul]
  let f : ℝ → ℝ := fun t ↦ 1 + a * t ^ 2 + b * t ^ 4
  have hf_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < f t := fun t _ ↦ by dsimp [f]; positivity
  have hf_sq : ∀ t ∈ Ioi (0 : ℝ),
      f t ^ 2 = (({μ1, -μ1, μ2, -μ2} : Multiset ℝ).map fun μ ↦ 1 + μ ^ 2 * t ^ 2).prod := by
    intro t _
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, neg_sq, hμ1_sq, hμ2_sq]
    have hfactor : (1 + r1 * t ^ 2) * (1 + r2 * t ^ 2) = f t := by
      dsimp [f]
      calc (1 + r1 * t ^ 2) * (1 + r2 * t ^ 2)
          = 1 + (r1 + r2) * t ^ 2 + (r1 * r2) * t ^ 4 := by ring
        _ = 1 + a * t ^ 2 + b * t ^ 4 := by rw [hsum_r, hprod_r]
    rw [show (1 + r1 * t ^ 2) * ((1 + r1 * t ^ 2) * ((1 + r2 * t ^ 2) * (1 + r2 * t ^ 2))) =
        ((1 + r1 * t ^ 2) * (1 + r2 * t ^ 2)) ^ 2 by ring, hfactor]
  have hcoul := Real.two_div_pi_mul_integral_Ioi_log_div_sq_eq_sum_abs hf_pos hf_sq
  have hS_int := two_div_pi_mul_integral_Ioi_skewEnergy hS
  simp_rw [hsum_eq] at hS_int
  rw [← hS_int, hcoul]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, abs_neg]
  have hμ1_nn : 0 ≤ μ1 := Real.sqrt_nonneg _
  have hμ2_nn : 0 ≤ μ2 := Real.sqrt_nonneg _
  rw [abs_of_nonneg hμ1_nn, abs_of_nonneg hμ2_nn]
  have hsum_μ : μ1 + μ2 = Real.sqrt (a + 2 * Real.sqrt b) := by
    have hnn : 0 ≤ μ1 + μ2 := add_nonneg hμ1_nn hμ2_nn
    rw [← Real.sqrt_sq hnn]
    congr 1
    have hprod_μ : (μ1 * μ2) ^ 2 = b := by
      rw [mul_pow, hμ1_sq, hμ2_sq, hprod_r]
    have hprod_eq : μ1 * μ2 = Real.sqrt b :=
      ((Real.sqrt_eq_iff_eq_sq hb0 (mul_nonneg hμ1_nn hμ2_nn)).mpr hprod_μ.symm).symm
    calc (μ1 + μ2) ^ 2
        = μ1 ^ 2 + μ2 ^ 2 + 2 * (μ1 * μ2) := by ring
      _ = r1 + r2 + 2 * Real.sqrt b := by rw [hμ1_sq, hμ2_sq, hprod_eq]
      _ = a + 2 * Real.sqrt b := by rw [hsum_r]
  linarith

end CoulsonFormula

/-! ### 3. Coefficientwise Skew Quasi-Order -/

section SkewQuasiOrder

variable {V W U : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U]

/-- The **skew coefficient quasi-order** `S₁ ≼ S₂`: every even-indexed skew characteristic
polynomial coefficient of `S₁` is at most that of `S₂`. -/
def SkewCoeffLe (S₁ : Matrix V V ℝ) (S₂ : Matrix W W ℝ) : Prop :=
  ∀ k : ℕ, S₁.skewCharpolyCoeff (2 * k) ≤ S₂.skewCharpolyCoeff (2 * k)

/-- Definitional unfolding of `Matrix.SkewCoeffLe`. -/
theorem skewCoeffLe_def (S₁ : Matrix V V ℝ) (S₂ : Matrix W W ℝ) :
    S₁.SkewCoeffLe S₂ =
      (∀ k : ℕ, S₁.skewCharpolyCoeff (2 * k) ≤ S₂.skewCharpolyCoeff (2 * k)) :=
  rfl

/-- Characterization of `Matrix.SkewCoeffLe`. -/
@[grind =]
theorem skewCoeffLe_iff {S₁ : Matrix V V ℝ} {S₂ : Matrix W W ℝ} :
    S₁.SkewCoeffLe S₂ ↔ ∀ k : ℕ, S₁.skewCharpolyCoeff (2 * k) ≤ S₂.skewCharpolyCoeff (2 * k) :=
  Iff.rfl

/-- The **strict skew coefficient quasi-order** `S₁ ≺ S₂`: `S₁.SkewCoeffLe S₂` with strict
inequality at least one even index `2 * k`. -/
def SkewCoeffLt (S₁ : Matrix V V ℝ) (S₂ : Matrix W W ℝ) : Prop :=
  S₁.SkewCoeffLe S₂ ∧ ∃ k : ℕ, S₁.skewCharpolyCoeff (2 * k) < S₂.skewCharpolyCoeff (2 * k)

/-- Definitional unfolding of `Matrix.SkewCoeffLt`. -/
theorem skewCoeffLt_def (S₁ : Matrix V V ℝ) (S₂ : Matrix W W ℝ) :
    S₁.SkewCoeffLt S₂ =
      (S₁.SkewCoeffLe S₂ ∧
        ∃ k : ℕ, S₁.skewCharpolyCoeff (2 * k) < S₂.skewCharpolyCoeff (2 * k)) :=
  rfl

/-- Characterization of `Matrix.SkewCoeffLt`. -/
@[grind =]
theorem skewCoeffLt_iff {S₁ : Matrix V V ℝ} {S₂ : Matrix W W ℝ} :
    S₁.SkewCoeffLt S₂ ↔
      S₁.SkewCoeffLe S₂ ∧ ∃ k : ℕ, S₁.skewCharpolyCoeff (2 * k) < S₂.skewCharpolyCoeff (2 * k) :=
  Iff.rfl

/-- Reflexivity of `Matrix.SkewCoeffLe`. -/
@[refl]
theorem SkewCoeffLe.refl (S : Matrix V V ℝ) : S.SkewCoeffLe S := fun _ ↦ le_rfl

/-- Transitivity of `Matrix.SkewCoeffLe`. -/
theorem SkewCoeffLe.trans {S₁ : Matrix V V ℝ} {S₂ : Matrix W W ℝ} {S₃ : Matrix U U ℝ}
    (h₁₂ : S₁.SkewCoeffLe S₂) (h₂₃ : S₂.SkewCoeffLe S₃) : S₁.SkewCoeffLe S₃ :=
  fun k ↦ (h₁₂ k).trans (h₂₃ k)

/-- Mixed transitivity: `S₁ ≼ S₂` and `S₂ ≺ S₃` imply `S₁ ≺ S₃`. -/
theorem SkewCoeffLe.trans_skewCoeffLt {S₁ : Matrix V V ℝ} {S₂ : Matrix W W ℝ} {S₃ : Matrix U U ℝ}
    (h₁₂ : S₁.SkewCoeffLe S₂) (h₂₃ : S₂.SkewCoeffLt S₃) : S₁.SkewCoeffLt S₃ :=
  ⟨h₁₂.trans h₂₃.1, let ⟨k, hk⟩ := h₂₃.2; ⟨k, (h₁₂ k).trans_lt hk⟩⟩

/-- Mixed transitivity: `S₁ ≺ S₂` and `S₂ ≼ S₃` imply `S₁ ≺ S₃`. -/
theorem SkewCoeffLt.trans_skewCoeffLe {S₁ : Matrix V V ℝ} {S₂ : Matrix W W ℝ} {S₃ : Matrix U U ℝ}
    (h₁₂ : S₁.SkewCoeffLt S₂) (h₂₃ : S₂.SkewCoeffLe S₃) : S₁.SkewCoeffLt S₃ :=
  ⟨h₁₂.1.trans h₂₃, let ⟨k, hk⟩ := h₁₂.2; ⟨k, hk.trans_le (h₂₃ k)⟩⟩

/-- Transitivity of `Matrix.SkewCoeffLt`. -/
theorem SkewCoeffLt.trans {S₁ : Matrix V V ℝ} {S₂ : Matrix W W ℝ} {S₃ : Matrix U U ℝ}
    (h₁₂ : S₁.SkewCoeffLt S₂) (h₂₃ : S₂.SkewCoeffLt S₃) : S₁.SkewCoeffLt S₃ :=
  h₁₂.trans_skewCoeffLe h₂₃.1

/-- Cospectrality implies `SkewCoeffLe`. -/
theorem skewCoeffLe_of_charpoly_eq {S₁ : Matrix V V ℝ} {S₂ : Matrix W W ℝ}
    (h : S₁.charpoly = S₂.charpoly) (hcard : Fintype.card V = Fintype.card W) :
    S₁.SkewCoeffLe S₂ := by
  intro k
  by_cases hk : 2 * k ≤ Fintype.card V
  · rw [skewCharpolyCoeff_of_le S₁ hk, skewCharpolyCoeff_of_le S₂ (hcard ▸ hk), h, hcard]
  · have hgt : Fintype.card V < 2 * k := Nat.lt_of_not_le hk
    rw [skewCharpolyCoeff_of_gt S₁ hgt, skewCharpolyCoeff_of_gt S₂ (hcard ▸ hgt)]

/-- Strict monotonicity of `Matrix.skewEnergy` with respect to `Matrix.SkewCoeffLt` for real
skew-symmetric matrices. -/
theorem SkewCoeffLt.skewEnergy_lt {S₁ : Matrix V V ℝ} {S₂ : Matrix W W ℝ}
    (hS₁ : S₁ᵀ = -S₁) (hS₂ : S₂ᵀ = -S₂) (h : S₁.SkewCoeffLt S₂) :
    S₁.skewEnergy < S₂.skewEnergy := by
  obtain ⟨hle, k₀, hk₀⟩ := h
  set N := max (Fintype.card V / 2) (Fintype.card W / 2)
  have hN₁ : Fintype.card V / 2 ≤ N := le_max_left _ _
  have hN₂ : Fintype.card W / 2 ≤ N := le_max_right _ _
  have hk₀_ge1 : 1 ≤ k₀ := by
    by_contra h0
    have hkz : k₀ = 0 := by omega
    subst hkz
    simp at hk₀
  have hk₀_leN : k₀ ≤ N := by
    by_contra hgt
    have hw : Fintype.card W < 2 * k₀ := by omega
    rw [skewCharpolyCoeff_of_gt S₂ hw] at hk₀
    linarith [skewCharpolyCoeff_nonneg_of_transpose_eq_neg hS₁ (2 * k₀)]
  have hint₁ : IntegrableOn
      (fun t : ℝ ↦ Real.log (∑ k ∈ Finset.range (N + 1),
        S₁.skewCharpolyCoeff (2 * k) * t ^ (2 * k)) / t ^ 2)
      (Ioi 0) := by
    simpa only [skewCoeffSum_eq_of_le hN₁] using integrableOn_skewEnergy_Ioi hS₁
  have hint₂ : IntegrableOn
      (fun t : ℝ ↦ Real.log (∑ k ∈ Finset.range (N + 1),
        S₂.skewCharpolyCoeff (2 * k) * t ^ (2 * k)) / t ^ 2)
      (Ioi 0) := by
    simpa only [skewCoeffSum_eq_of_le hN₂] using integrableOn_skewEnergy_Ioi hS₂
  rw [← two_div_pi_mul_integral_Ioi_skewEnergy hS₁,
    ← two_div_pi_mul_integral_Ioi_skewEnergy hS₂]
  simp_rw [skewCoeffSum_eq_of_le hN₁, skewCoeffSum_eq_of_le hN₂]
  exact Real.two_div_pi_mul_integral_Ioi_log_sum_div_sq_lt
    (by simp)
    (fun k _ ↦ skewCharpolyCoeff_nonneg_of_transpose_eq_neg hS₁ (2 * k))
    (fun k _ ↦ hle k)
    ⟨k₀, Finset.mem_Icc.mpr ⟨hk₀_ge1, hk₀_leN⟩, hk₀⟩
    hint₁ hint₂

/-- Monotonicity of `Matrix.skewEnergy` with respect to `Matrix.SkewCoeffLe` for real
skew-symmetric matrices. -/
theorem SkewCoeffLe.skewEnergy_le {S₁ : Matrix V V ℝ} {S₂ : Matrix W W ℝ}
    (hS₁ : S₁ᵀ = -S₁) (hS₂ : S₂ᵀ = -S₂) (h : S₁.SkewCoeffLe S₂) :
    S₁.skewEnergy ≤ S₂.skewEnergy := by
  by_cases hlt : ∃ k : ℕ, S₁.skewCharpolyCoeff (2 * k) < S₂.skewCharpolyCoeff (2 * k)
  · exact (SkewCoeffLt.skewEnergy_lt hS₁ hS₂ ⟨h, hlt⟩).le
  · push Not at hlt
    have heq : ∀ k : ℕ, S₁.skewCharpolyCoeff (2 * k) = S₂.skewCharpolyCoeff (2 * k) :=
      fun k ↦ le_antisymm (h k) (hlt k)
    set N := max (Fintype.card V / 2) (Fintype.card W / 2)
    have hN₁ : Fintype.card V / 2 ≤ N := le_max_left _ _
    have hN₂ : Fintype.card W / 2 ≤ N := le_max_right _ _
    rw [← two_div_pi_mul_integral_Ioi_skewEnergy hS₁,
      ← two_div_pi_mul_integral_Ioi_skewEnergy hS₂]
    simp_rw [skewCoeffSum_eq_of_le hN₁, skewCoeffSum_eq_of_le hN₂, heq]
    exact le_rfl

/-- Equality rigidity in the skew coefficient quasi-order: if `S₁ ≼ S₂` and
`S₁.skewEnergy = S₂.skewEnergy`, then all even skew characteristic coefficients coincide. -/
theorem eq_of_skewCoeffLe_of_skewEnergy_eq {S₁ : Matrix V V ℝ} {S₂ : Matrix W W ℝ}
    (hS₁ : S₁ᵀ = -S₁) (hS₂ : S₂ᵀ = -S₂)
    (hle : S₁.SkewCoeffLe S₂) (heq : S₁.skewEnergy = S₂.skewEnergy) (k : ℕ) :
    S₁.skewCharpolyCoeff (2 * k) = S₂.skewCharpolyCoeff (2 * k) := by
  by_contra hne
  have hlt : S₁.skewCharpolyCoeff (2 * k) < S₂.skewCharpolyCoeff (2 * k) :=
    lt_of_le_of_ne (hle k) hne
  exact absurd heq (SkewCoeffLt.skewEnergy_lt hS₁ hS₂ ⟨hle, k, hlt⟩).ne

end SkewQuasiOrder

/-! ### 4. Vertex Switching and Switching Equivalence -/

section VertexSwitching

variable {V W : Type*}

/-- Vertex switching of a matrix `S : Matrix V V ℝ` with respect to a vertex subset `W : Set V`:
reverses the sign of `S i j` whenever exactly one of `i, j` lies in `W`. -/
noncomputable def switchVerts (S : Matrix V V ℝ) (W : Set V) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun i j ↦ if (i ∈ W ↔ j ∈ W) then S i j else -S i j

/-- Definitional unfolding of `Matrix.switchVerts`. -/
theorem switchVerts_def (S : Matrix V V ℝ) (W : Set V) :
    S.switchVerts W =
      by classical exact Matrix.of fun i j ↦ if (i ∈ W ↔ j ∈ W) then S i j else -S i j :=
  rfl

/-- Entrywise evaluation of `Matrix.switchVerts` when both endpoints agree with respect to `W`. -/
@[simp, grind =]
theorem switchVerts_apply_of_iff {S : Matrix V V ℝ} {W : Set V} {i j : V}
    (h : i ∈ W ↔ j ∈ W) : S.switchVerts W i j = S i j := by
  classical
  dsimp [switchVerts]
  simp [h]

/-- Entrywise evaluation of `Matrix.switchVerts` when exactly one endpoint lies in `W`. -/
@[simp, grind =]
theorem switchVerts_apply_of_not_iff {S : Matrix V V ℝ} {W : Set V} {i j : V}
    (h : ¬ (i ∈ W ↔ j ∈ W)) : S.switchVerts W i j = -S i j := by
  classical
  dsimp [switchVerts]
  simp [h]

/-- Entrywise evaluation of `Matrix.switchVerts` with a `Decidable` instance in scope. -/
theorem switchVerts_apply (S : Matrix V V ℝ) (W : Set V) (i j : V)
    [Decidable (i ∈ W ↔ j ∈ W)] :
    S.switchVerts W i j = if (i ∈ W ↔ j ∈ W) then S i j else -S i j := by
  by_cases h : i ∈ W ↔ j ∈ W
  · simp [h]
  · simp [h]

/-- Vertex switching with respect to `W` coincides with sign-diagonal conjugation by
`d v = if v ∈ W then -1 else 1`. -/
theorem switchVerts_eq_diagonal_conj [Fintype V] [DecidableEq V]
    (S : Matrix V V ℝ) (W : Set V) :
    ∃ d : V → ℝ, (∀ v, d v = 1 ∨ d v = -1) ∧ S.switchVerts W = diagonal d * S * diagonal d := by
  classical
  let d : V → ℝ := fun v ↦ if v ∈ W then -1 else 1
  refine ⟨d, fun v ↦ by dsimp [d]; split_ifs <;> simp, ?_⟩
  ext i j
  rw [switchVerts_apply, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hi : i ∈ W <;> by_cases hj : j ∈ W <;> simp [d, hi, hj]

/-- Two matrices `S₁, S₂ : Matrix V V ℝ` are **switching-equivalent** if there exists a sign vector
`d : V → ℝ` with entries in `{1, -1}` such that `S₂ = diagonal d * S₁ * diagonal d`. -/
def SwitchingEquiv [Fintype V] [DecidableEq V] (S₁ S₂ : Matrix V V ℝ) : Prop :=
  ∃ d : V → ℝ, (∀ v, d v = 1 ∨ d v = -1) ∧ S₂ = diagonal d * S₁ * diagonal d

/-- Definitional unfolding of `Matrix.SwitchingEquiv`. -/
theorem switchingEquiv_def [Fintype V] [DecidableEq V] (S₁ S₂ : Matrix V V ℝ) :
    S₁.SwitchingEquiv S₂ =
      (∃ d : V → ℝ, (∀ v, d v = 1 ∨ d v = -1) ∧ S₂ = diagonal d * S₁ * diagonal d) :=
  rfl

/-- Characterization of `Matrix.SwitchingEquiv`. -/
@[grind =]
theorem switchingEquiv_iff [Fintype V] [DecidableEq V] {S₁ S₂ : Matrix V V ℝ} :
    S₁.SwitchingEquiv S₂ ↔
      ∃ d : V → ℝ, (∀ v, d v = 1 ∨ d v = -1) ∧ S₂ = diagonal d * S₁ * diagonal d :=
  Iff.rfl

/-- `S₁.SwitchingEquiv S₂` holds if and only if `S₂` is obtained from `S₁` by a single vertex
switching `S₁.switchVerts W`. -/
theorem switchingEquiv_iff_exists_switchVerts [Fintype V] [DecidableEq V] {S₁ S₂ : Matrix V V ℝ} :
    S₁.SwitchingEquiv S₂ ↔ ∃ W : Set V, S₂ = S₁.switchVerts W := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨{v : V | d v = -1}, ?_⟩
    classical
    ext i j
    rw [switchVerts_apply, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rcases hd i with hi | hi <;> rcases hd j with hj | hj <;>
      simp [hi, hj, show (1 : ℝ) ≠ -1 by norm_num]
  · rintro ⟨W, rfl⟩
    obtain ⟨d, hd, hEq⟩ := switchVerts_eq_diagonal_conj S₁ W
    exact ⟨d, hd, hEq⟩

/-- Reflexivity of `Matrix.SwitchingEquiv`. -/
@[refl]
theorem SwitchingEquiv.refl [Fintype V] [DecidableEq V] (S : Matrix V V ℝ) :
    S.SwitchingEquiv S :=
  ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, by simp⟩

/-- Symmetry of `Matrix.SwitchingEquiv`. -/
theorem SwitchingEquiv.symm [Fintype V] [DecidableEq V] {S₁ S₂ : Matrix V V ℝ}
    (h : S₁.SwitchingEquiv S₂) : S₂.SwitchingEquiv S₁ := by
  obtain ⟨d, hd, rfl⟩ := h
  refine ⟨d, hd, ?_⟩
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, diagonal_mul_diagonal_eq_one hd, Matrix.one_mul,
    Matrix.mul_assoc, diagonal_mul_diagonal_eq_one hd, Matrix.mul_one]

/-- Transitivity of `Matrix.SwitchingEquiv`. -/
theorem SwitchingEquiv.trans [Fintype V] [DecidableEq V] {S₁ S₂ S₃ : Matrix V V ℝ}
    (h₁₂ : S₁.SwitchingEquiv S₂) (h₂₃ : S₂.SwitchingEquiv S₃) :
    S₁.SwitchingEquiv S₃ := by
  obtain ⟨d₁, hd₁, rfl⟩ := h₁₂
  obtain ⟨d₂, hd₂, rfl⟩ := h₂₃
  refine ⟨fun v ↦ d₂ v * d₁ v, fun v ↦ ?_, ?_⟩
  · rcases hd₁ v with h1 | h1 <;> rcases hd₂ v with h2 | h2 <;> simp [h1, h2]
  · have hmul : diagonal (fun v ↦ d₂ v * d₁ v) = diagonal d₂ * diagonal d₁ :=
      (diagonal_mul_diagonal d₂ d₁).symm
    have hmul' : diagonal (fun v ↦ d₂ v * d₁ v) = diagonal d₁ * diagonal d₂ := by
      rw [hmul, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; ext v; exact mul_comm _ _
    calc diagonal d₂ * (diagonal d₁ * S₁ * diagonal d₁) * diagonal d₂
        = (diagonal d₂ * diagonal d₁) * S₁ * (diagonal d₁ * diagonal d₂) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal (fun v ↦ d₂ v * d₁ v) * S₁ * diagonal (fun v ↦ d₂ v * d₁ v) := by
          rw [← hmul, ← hmul']

/-- `S₁.SwitchingEquiv S₂` holds if and only if `S₂` is obtained from `S₁` by a finite sequence
of vertex switchings. -/
theorem switchingEquiv_iff_reflTransGen_switchVerts [Fintype V] [DecidableEq V]
    {S₁ S₂ : Matrix V V ℝ} :
    S₁.SwitchingEquiv S₂ ↔
      Relation.ReflTransGen (fun A B : Matrix V V ℝ ↦ ∃ W : Set V, B = A.switchVerts W) S₁ S₂ := by
  refine ⟨fun h ↦ Relation.ReflTransGen.single (switchingEquiv_iff_exists_switchVerts.mp h),
    fun h ↦ ?_⟩
  induction h with
  | refl => exact SwitchingEquiv.refl S₁
  | @tail b c _ hbc ih => exact ih.trans (switchingEquiv_iff_exists_switchVerts.mpr hbc)

/-- Switching-equivalent matrices have equal characteristic polynomials. -/
theorem SwitchingEquiv.charpoly_eq [Fintype V] [DecidableEq V] {S₁ S₂ : Matrix V V ℝ}
    (h : S₁.SwitchingEquiv S₂) : S₁.charpoly = S₂.charpoly := by
  obtain ⟨d, hd, rfl⟩ := h
  symm
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, diagonal_mul_diagonal_eq_one hd, Matrix.one_mul]

/-- Switching-equivalent matrices have equal skew energy (`Lemma \label{switch}`). -/
theorem SwitchingEquiv.skewEnergy_eq [Fintype V] [DecidableEq V] {S₁ S₂ : Matrix V V ℝ}
    (h : S₁.SwitchingEquiv S₂) : S₁.skewEnergy = S₂.skewEnergy :=
  skewEnergy_of_charpoly_eq h.charpoly_eq

end VertexSwitching

end Matrix

namespace SimpleGraph

variable {V W : Type*}

/-- Vertex switching preserves `SimpleGraph.IsSkewAdjMatrix`. -/
theorem IsSkewAdjMatrix.switchVerts {G : SimpleGraph V}
    {S : Matrix V V ℝ} (hS : G.IsSkewAdjMatrix S) (U : Set V) :
    G.IsSkewAdjMatrix (S.switchVerts U) := by
  classical
  refine ⟨?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · ext i j
    rw [Matrix.transpose_apply, Matrix.neg_apply]
    by_cases h : i ∈ U ↔ j ∈ U
    · have h' : j ∈ U ↔ i ∈ U := h.symm
      rw [Matrix.switchVerts_apply_of_iff h', Matrix.switchVerts_apply_of_iff h, hS.apply_symm]
    · have h' : ¬ (j ∈ U ↔ i ∈ U) := fun hc ↦ h hc.symm
      rw [Matrix.switchVerts_apply_of_not_iff h', Matrix.switchVerts_apply_of_not_iff h,
        hS.apply_symm]
  · by_cases h : i ∈ U ↔ j ∈ U
    · rw [Matrix.switchVerts_apply_of_iff h]
      exact hS.eq_one_or_neg_one_of_adj hij
    · rw [Matrix.switchVerts_apply_of_not_iff h]
      rcases hS.eq_one_or_neg_one_of_adj hij with hs | hs <;> simp [hs]
  · by_cases h : i ∈ U ↔ j ∈ U
    · rw [Matrix.switchVerts_apply_of_iff h, hS.eq_zero_of_not_adj hij]
    · rw [Matrix.switchVerts_apply_of_not_iff h, hS.eq_zero_of_not_adj hij, neg_zero]

/-- Switching equivalence preserves `SimpleGraph.IsSkewAdjMatrix`. -/
theorem IsSkewAdjMatrix.switchingEquiv [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S₁ S₂ : Matrix V V ℝ} (hS₁ : G.IsSkewAdjMatrix S₁) (hEq : S₁.SwitchingEquiv S₂) :
    G.IsSkewAdjMatrix S₂ := by
  obtain ⟨d, hd, rfl⟩ := hEq
  exact hS₁.sign_diagonal_conj hd

/-- Reindexing along a graph isomorphism preserves skew energy. -/
theorem Iso.skewEnergy_reindex [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Matrix V V ℝ) :
    (Matrix.reindex e.toEquiv e.toEquiv S).skewEnergy = S.skewEnergy :=
  Matrix.skewEnergy_reindex e.toEquiv S

/-! ### 5. Concrete `[Nontrivial]` Witnesses on `C₄` -/

section Witnesses

/-- Skew adjacency matrix of `C_4^-` on `Fin 4` (all edges oriented in the same cyclic
direction). -/
def skewAdjMatrixCycleGraphFourNeg : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i + 1 = j then 1 else if j + 1 = i then -1 else 0

/-- Skew adjacency matrix of `C_4^+` on `Fin 4` (one edge reversed relative to the cyclic
direction). -/
def skewAdjMatrixCycleGraphFourPos : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if s(i, j) = s((0 : Fin 4), 3) then -skewAdjMatrixCycleGraphFourNeg i j
    else skewAdjMatrixCycleGraphFourNeg i j

/-- `skewAdjMatrixCycleGraphFourNeg` is a skew adjacency matrix of `cycleGraph 4`. -/
theorem isSkewAdjMatrix_cycleGraph_four_neg :
    (cycleGraph 4).IsSkewAdjMatrix skewAdjMatrixCycleGraphFourNeg := by
  refine ⟨?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [skewAdjMatrixCycleGraphFourNeg]
  · fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | simp [skewAdjMatrixCycleGraphFourNeg]
  · fin_cases i <;> fin_cases j <;>
      first
      | exact absurd (by decide : (cycleGraph 4).Adj _ _) hij
      | simp [skewAdjMatrixCycleGraphFourNeg]

/-- `skewAdjMatrixCycleGraphFourPos` is a skew adjacency matrix of `cycleGraph 4`. -/
theorem isSkewAdjMatrix_cycleGraph_four_pos :
    (cycleGraph 4).IsSkewAdjMatrix skewAdjMatrixCycleGraphFourPos := by
  refine ⟨?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [skewAdjMatrixCycleGraphFourPos, skewAdjMatrixCycleGraphFourNeg]
  · fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | simp [skewAdjMatrixCycleGraphFourPos, skewAdjMatrixCycleGraphFourNeg]
  · fin_cases i <;> fin_cases j <;>
      first
      | exact absurd (by decide : (cycleGraph 4).Adj _ _) hij
      | simp [skewAdjMatrixCycleGraphFourPos, skewAdjMatrixCycleGraphFourNeg]

/-- Characteristic polynomial of `C_4^-`: `X ^ 4 + 4 * X ^ 2`. -/
theorem charpoly_cycleGraph_four_neg :
    skewAdjMatrixCycleGraphFourNeg.charpoly = X ^ 4 + 4 * X ^ 2 := by
  have h0 : skewAdjMatrixCycleGraphFourNeg.skewCharpolyCoeff 0 = 1 :=
    skewCharpolyCoeff_zero _
  have h1 : skewAdjMatrixCycleGraphFourNeg.skewCharpolyCoeff 1 = 0 :=
    isSkewAdjMatrix_cycleGraph_four_neg.skewCharpolyCoeff_eq_zero_of_odd (by decide)
  have h2 : skewAdjMatrixCycleGraphFourNeg.skewCharpolyCoeff 2 = 4 := by
    rw [isSkewAdjMatrix_cycleGraph_four_neg.skewCharpolyCoeff_two]
    have hc : (cycleGraph 4).edgeFinset.card = 4 := by decide
    rw [hc]; norm_num
  have h3 : skewAdjMatrixCycleGraphFourNeg.skewCharpolyCoeff 3 = 0 :=
    isSkewAdjMatrix_cycleGraph_four_neg.skewCharpolyCoeff_eq_zero_of_odd (by decide)
  have h4 : skewAdjMatrixCycleGraphFourNeg.skewCharpolyCoeff 4 = 0 := by
    rw [Matrix.skewCharpolyCoeff_eq_sum_minors _ (by simp)]
    have hdet : skewAdjMatrixCycleGraphFourNeg.det = 0 := by
      have hsub : skewAdjMatrixCycleGraphFourNeg *ᵥ ![1, 0, 1, 0] = 0 := by
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          skewAdjMatrixCycleGraphFourNeg]
      by_contra hne
      have hvec : (![1, 0, 1, 0] : Fin 4 → ℝ) = 0 :=
        Matrix.eq_zero_of_mulVec_eq_zero hne hsub
      have h00 := congrFun hvec 0
      norm_num at h00
    have hpow : (-1 : ℝ) ^ 4 = 1 := by norm_num
    rw [hpow, one_mul, show (Finset.univ : Finset (Fin 4)).powersetCard 4 = {Finset.univ} by
      decide, Finset.sum_singleton]
    let e : (Finset.univ : Finset (Fin 4)) ≃ Fin 4 :=
      { toFun := Subtype.val
        invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Matrix.det_reindex_self e]
    have hre : Matrix.reindex e e
        (skewAdjMatrixCycleGraphFourNeg.submatrix Subtype.val Subtype.val) =
        skewAdjMatrixCycleGraphFourNeg := by
      ext i j; rfl
    rw [hre, hdet]
  rw [skewAdjMatrixCycleGraphFourNeg.charpoly_eq_sum_skewCharpolyCoeff, Fintype.card_fin]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    h0, h1, h2, h3, h4]
  simp only [map_one, map_zero, map_ofNat, Nat.reduceSub, pow_zero, one_mul, zero_mul, add_zero,
    mul_one]

/-- Characteristic polynomial of `C_4^+`: `X ^ 4 + 4 * X ^ 2 + 4`. -/
theorem charpoly_cycleGraph_four_pos :
    skewAdjMatrixCycleGraphFourPos.charpoly = X ^ 4 + 4 * X ^ 2 + 4 := by
  have h0 : skewAdjMatrixCycleGraphFourPos.skewCharpolyCoeff 0 = 1 :=
    skewCharpolyCoeff_zero _
  have h1 : skewAdjMatrixCycleGraphFourPos.skewCharpolyCoeff 1 = 0 :=
    isSkewAdjMatrix_cycleGraph_four_pos.skewCharpolyCoeff_eq_zero_of_odd (by decide)
  have h2 : skewAdjMatrixCycleGraphFourPos.skewCharpolyCoeff 2 = 4 := by
    rw [isSkewAdjMatrix_cycleGraph_four_pos.skewCharpolyCoeff_two]
    have hc : (cycleGraph 4).edgeFinset.card = 4 := by decide
    rw [hc]; norm_num
  have h3 : skewAdjMatrixCycleGraphFourPos.skewCharpolyCoeff 3 = 0 :=
    isSkewAdjMatrix_cycleGraph_four_pos.skewCharpolyCoeff_eq_zero_of_odd (by decide)
  have h4 : skewAdjMatrixCycleGraphFourPos.skewCharpolyCoeff 4 = 4 := by
    rw [Matrix.skewCharpolyCoeff_eq_sum_minors _ (by simp)]
    have hdet : skewAdjMatrixCycleGraphFourPos.det = 4 := by
      let S := skewAdjMatrixCycleGraphFourPos
      have hmul : S * Sᵀ = (2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [S, skewAdjMatrixCycleGraphFourPos, skewAdjMatrixCycleGraphFourNeg,
            Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
      have hsq : S.det ^ 2 = 16 := by
        calc S.det ^ 2 = S.det * S.det := sq _
          _ = S.det * Sᵀ.det := by rw [Matrix.det_transpose]
          _ = (S * Sᵀ).det := (Matrix.det_mul S Sᵀ).symm
          _ = ((2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det := by rw [hmul]
          _ = 16 := by rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]; norm_num
      have hnn : 0 ≤ S.det :=
        ((isSkewAdjMatrix_cycleGraph_four_pos.isAlternating).isSquare_det_of_even
          (by decide : Even (Fintype.card (Fin 4)))).nonneg
      nlinarith
    have hpow : (-1 : ℝ) ^ 4 = 1 := by norm_num
    rw [hpow, one_mul, show (Finset.univ : Finset (Fin 4)).powersetCard 4 = {Finset.univ} by
      decide, Finset.sum_singleton]
    let e : (Finset.univ : Finset (Fin 4)) ≃ Fin 4 :=
      { toFun := Subtype.val
        invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hre : Matrix.reindex e e
        (skewAdjMatrixCycleGraphFourPos.submatrix Subtype.val Subtype.val) =
        skewAdjMatrixCycleGraphFourPos := by
      ext i j; rfl
    rw [← Matrix.det_reindex_self e, hre, hdet]
  rw [skewAdjMatrixCycleGraphFourPos.charpoly_eq_sum_skewCharpolyCoeff, Fintype.card_fin]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    h0, h1, h2, h3, h4]
  simp only [map_one, map_zero, map_ofNat, Nat.reduceSub, pow_zero, one_mul, zero_mul, add_zero,
    mul_one]

/-- Concrete example witness: the evenly oriented 4-cycle `C_4^-` has skew energy `4`. -/
theorem skewEnergy_cycleGraph_four_neg :
    skewAdjMatrixCycleGraphFourNeg.skewEnergy = 4 := by
  have h := Matrix.skewEnergy_eq_two_mul_sqrt_of_quartic
    isSkewAdjMatrix_cycleGraph_four_neg.transpose_eq_neg
    (fun k hk ↦ Matrix.skewCharpolyCoeff_of_gt _ (by rw [Fintype.card_fin]; omega))
    (by
      rw [Matrix.skewCharpolyCoeff_of_le _ (by simp), Matrix.skewCharpolyCoeff_of_le _ (by simp),
        Fintype.card_fin, charpoly_cycleGraph_four_neg]
      norm_num [Polynomial.coeff_X_pow])
  rw [Matrix.skewCharpolyCoeff_of_le _ (by simp), Matrix.skewCharpolyCoeff_of_le _ (by simp),
    Fintype.card_fin, charpoly_cycleGraph_four_neg] at h
  norm_num [Polynomial.coeff_X_pow] at h
  rw [h, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Concrete example witness: the oddly oriented 4-cycle `C_4^+` has skew energy `4 * √2`. -/
theorem skewEnergy_cycleGraph_four_pos :
    skewAdjMatrixCycleGraphFourPos.skewEnergy = 4 * Real.sqrt 2 := by
  have h := Matrix.skewEnergy_eq_two_mul_sqrt_of_quartic
    isSkewAdjMatrix_cycleGraph_four_pos.transpose_eq_neg
    (fun k hk ↦ Matrix.skewCharpolyCoeff_of_gt _ (by rw [Fintype.card_fin]; omega))
    (by
      rw [Matrix.skewCharpolyCoeff_of_le _ (by simp), Matrix.skewCharpolyCoeff_of_le _ (by simp),
        Fintype.card_fin, charpoly_cycleGraph_four_pos]
      norm_num [Polynomial.coeff_X_pow])
  rw [Matrix.skewCharpolyCoeff_of_le _ (by simp), Matrix.skewCharpolyCoeff_of_le _ (by simp),
    Fintype.card_fin, charpoly_cycleGraph_four_pos] at h
  norm_num [Polynomial.coeff_X_pow] at h
  rw [h, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    show (2 : ℝ) ^ 2 + 2 * 2 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  ring

/-- Negative witness for switching equivalence: `C_4^-` and `C_4^+` are not switching-equivalent
(since their skew energies differ: `4 < 4 * √2`). -/
theorem not_switchingEquiv_cycleGraph_four :
    ¬ skewAdjMatrixCycleGraphFourNeg.SwitchingEquiv skewAdjMatrixCycleGraphFourPos := by
  intro h
  have heq := h.skewEnergy_eq
  rw [skewEnergy_cycleGraph_four_neg, skewEnergy_cycleGraph_four_pos] at heq
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

end Witnesses

end SimpleGraph
