module

public import PaperLib.Probability.MarkovChain.Kemeny.ForestFormula

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Laplacian Spectral Trace Identities and Witnesses

For a finite simple graph `G = (V, E)` equipped with symmetric edge weights `ω : Sym2 V → ℝ`,
this module defines the weighted normalized Laplacian
`𝓛_{G, ω} = D_{G, ω}^{-1/2} L_{G, ω} D_{G, ω}^{-1/2}` (with `0⁻¹ = 0` at isolated vertices),
establishes its symmetry, positive semidefiniteness, kernel, and rank on connected graphs with
positive edge weights, and defines ascending eigenvalue enumerations
`PaperLib.Matrix.IsHermitian.ascendingEigenvalues`, `PaperLib.SimpleGraph.weightLapEigenvalues`,
and `PaperLib.SimpleGraph.normalizedWeightLapEigenvalues`.

Using the commute-time bridge to `ElectricalNetwork.ResistorNetwork.mpEffectiveResistance` and the
spectral trace of `Matrix.hermitianPseudoInverse`, we prove the Laplacian spectral trace formulas
for the average hitting time `α(G, ω)` and Kemeny's constant `κ(G, ω)`, and verify concrete
evaluations on `K_2`, `P_3`, `⊥ : SimpleGraph (Fin 2)`, and `K_1`.

## Main declarations

- `PaperLib.Matrix.IsHermitian.ascendingEigenvalues`,
  `PaperLib.Matrix.IsHermitian.ascendingEigenvalues_monotone`,
  `PaperLib.Matrix.IsHermitian.ascendingEigenvalues_nonneg`,
  `PaperLib.Matrix.IsHermitian.trace_hermitianPseudoInverse_eq_sum_inv_ascendingEigenvalues`,
  `PaperLib.Matrix.IsHermitian.trace_hermitianPseudoInverse_eq_sum_inv_succ`,
  `PaperLib.Matrix.IsHermitian.ascendingEigenvalues_eq_of_charpoly`: ascending eigenvalue
  enumeration and reciprocal spectral trace of the Moore–Penrose pseudoinverse.
- `PaperLib.SimpleGraph.weightedDegreeInvSqrt`,
  `PaperLib.SimpleGraph.normalizedWeightLapMatrix`,
  `PaperLib.SimpleGraph.isSymm_normalizedWeightLapMatrix`,
  `PaperLib.SimpleGraph.isHermitian_normalizedWeightLapMatrix`,
  `PaperLib.SimpleGraph.posSemidef_weightLapMatrix`,
  `PaperLib.SimpleGraph.posSemidef_normalizedWeightLapMatrix`,
  `PaperLib.SimpleGraph.normalizedWeightLapMatrix_mulVec_sqrt_const`,
  `PaperLib.SimpleGraph.ker_weightLapMatrix_of_connected`,
  `PaperLib.SimpleGraph.rank_weightLapMatrix_of_connected`,
  `PaperLib.SimpleGraph.ker_normalizedWeightLapMatrix_of_connected`,
  `PaperLib.SimpleGraph.rank_normalizedWeightLapMatrix_of_connected`,
  `PaperLib.SimpleGraph.weightLapEigenvalues`,
  `PaperLib.SimpleGraph.normalizedWeightLapEigenvalues`: normalized weighted Laplacian, positive
  semidefiniteness, kernels, ranks, and ascending graph Laplacian spectra.
- `meanHittingTimeReal_add_comm_eq_totalEdgeWeightVolume_mul_mpEffectiveResistance` (in
  `PaperLib.SimpleGraph`),
  `PaperLib.SimpleGraph.averageHittingTime_eq_trace_hermitianPseudoInverse`,
  `PaperLib.SimpleGraph.averageHittingTime_eq_sum_inv_eigenvalues`,
  `PaperLib.SimpleGraph.weightedKemenyConstant_eq_trace_hermitianPseudoInverse`,
  `PaperLib.SimpleGraph.weightedKemenyConstant_eq_sum_inv_eigenvalues`: weighted commute-time
  bridge and spectral trace formulas for `α(G, ω)` and `κ(G, ω)`.
- `PaperLib.SimpleGraph.spectralWitness_k2`, `PaperLib.SimpleGraph.spectralWitness_p3`,
  `PaperLib.SimpleGraph.spectralWitness_bot_and_k1`: concrete evaluations on `K_2` and `P_3` and
  hypothesis-sharpness witnesses on `⊥` (`Fin 2`) and `K_1`.

## References

- M. Catral, S. Kirkland, M. Neumann, and N.-S. Sze, *The Kemeny Constant for Finite Homogeneous
  Ergodic Markov Chains*, J. Sci. Comput. **45** (2010), 151–166,
  DOI `10.1007/s10915-010-9382-1`.
- X. Wang, J. L. A. Dubbeldam, and P. Van Mieghem, *Kemeny's constant and the effective graph
  resistance*, Linear Algebra Appl. **535** (2017), 231–244, DOI `10.1016/j.laa.2017.09.003`.
- J. Pitman and W. Tang, *Tree formulas, mean first passage times and Kemeny's constant of a Markov
  chain*, Bernoulli **24** (2018), 1942–1972, DOI `10.3150/16-bej916`.
- R. B. Bapat, *Graphs and Matrices*, Springer, 2010, DOI `10.1007/978-1-4471-6569-9`.
-/

public section

open Matrix MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators Matrix

/-! ### 1. Ascending Eigenvalue Enumeration and Pseudoinverse Trace -/

namespace PaperLib.Matrix.IsHermitian

section AscendingEigenvalues

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ascending enumeration of the real eigenvalues of a Hermitian matrix `A : Matrix V V ℝ`,
obtained by reversing Mathlib's antitone enumeration `Matrix.IsHermitian.eigenvalues₀`. -/
noncomputable def ascendingEigenvalues {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (i : Fin (Fintype.card V)) : ℝ :=
  hA.eigenvalues₀ i.rev

/-- Definitional expansion of `PaperLib.Matrix.IsHermitian.ascendingEigenvalues`. -/
theorem ascendingEigenvalues_def {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (i : Fin (Fintype.card V)) :
    ascendingEigenvalues hA i = hA.eigenvalues₀ i.rev := by rfl

/-- `ascendingEigenvalues hA` is monotone nondecreasing (`λ₀ ≤ λ₁ ≤ ⋯ ≤ λ_{n-1}`). -/
theorem ascendingEigenvalues_monotone {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    Monotone (ascendingEigenvalues hA) := fun _ _ hij ↦
  hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- Every sorted eigenvalue of a positive-semidefinite matrix is nonnegative. -/
theorem ascendingEigenvalues_nonneg {A : Matrix V V ℝ} (hA : A.PosSemidef)
    (i : Fin (Fintype.card V)) : 0 ≤ ascendingEigenvalues hA.isHermitian i :=
  hA.eigenvalues₀_nonneg i.rev

/-- Summing any function over `ascendingEigenvalues hA` agrees with summing over
`hA.eigenvalues`. -/
theorem sum_comp_ascendingEigenvalues {M : Type*} [AddCommMonoid M] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (g : ℝ → M) :
    ∑ i : Fin (Fintype.card V), g (ascendingEigenvalues hA i) = ∑ v : V, g (hA.eigenvalues v) := by
  simp_rw [ascendingEigenvalues_def]
  refine (Fintype.sum_equiv Fin.revPerm (fun i ↦ g (hA.eigenvalues₀ i.rev))
    (fun i ↦ g (hA.eigenvalues₀ i)) (fun _ ↦ rfl)).trans ?_
  refine Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) _ _
    fun i ↦ ?_
  rw [hA.eigenvalues_apply_equivOfCardEq]

/-- The trace of `A.hermitianPseudoInverse` equals the sum of the reciprocals of the ascending
eigenvalues (under `0⁻¹ = 0`). -/
theorem trace_hermitianPseudoInverse_eq_sum_inv_ascendingEigenvalues {A : Matrix V V ℝ}
    (hA : A.IsHermitian) :
    A.hermitianPseudoInverse.trace =
      ∑ i : Fin (Fintype.card V), (ascendingEigenvalues hA i)⁻¹ := by
  rw [Matrix.hermitianPseudoInverse_def, hA.trace_cfc (fun x : ℝ ↦ x⁻¹),
    sum_comp_ascendingEigenvalues hA (fun x : ℝ ↦ x⁻¹)]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-- If `A` is positive semidefinite on a nonempty index type and `A.rank ≤ Fintype.card V - 1`,
then its smallest ascending eigenvalue `ascendingEigenvalues hA.isHermitian 0` vanishes. -/
theorem ascendingEigenvalues_zero_eq_zero_of_rank_le [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.PosSemidef) (hrank : A.rank ≤ Fintype.card V - 1) :
    ascendingEigenvalues hA.isHermitian 0 = 0 := by
  rw [ascendingEigenvalues_def]
  have hrev : ((0 : Fin (Fintype.card V)).rev : ℕ) = Fintype.card V - 1 := by
    simp [Fin.val_rev]
  exact (hA.rank_le_iff_eigenvalues₀_eq_zero (Fintype.card V - 1)).mp hrank _ (le_of_eq hrev.symm)

/-- If `A` is positive semidefinite on a nontrivial index type (`|V| ≥ 2`) and
`A.rank = Fintype.card V - 1`, then every ascending eigenvalue with positive index is strictly
positive. -/
theorem ascendingEigenvalues_pos_of_rank_eq [Nontrivial V] {A : Matrix V V ℝ} (hA : A.PosSemidef)
    (hrank : A.rank = Fintype.card V - 1) {i : Fin (Fintype.card V)} (hi : i ≠ 0) :
    0 < ascendingEigenvalues hA.isHermitian i := by
  by_contra hle
  push Not at hle
  have h0 : ascendingEigenvalues hA.isHermitian i = 0 :=
    le_antisymm hle (ascendingEigenvalues_nonneg hA i)
  rw [ascendingEigenvalues_def] at h0
  have hzero_ge : ∀ k : Fin (Fintype.card V), (i.rev : ℕ) ≤ (k : ℕ) →
      hA.isHermitian.eigenvalues₀ k = 0 := fun k hk ↦ by
    have hle_k : hA.isHermitian.eigenvalues₀ k ≤ hA.isHermitian.eigenvalues₀ i.rev :=
      hA.isHermitian.eigenvalues₀_antitone hk
    exact le_antisymm (h0 ▸ hle_k) (hA.eigenvalues₀_nonneg k)
  have hrank_le : A.rank ≤ (i.rev : ℕ) :=
    (hA.rank_le_iff_eigenvalues₀_eq_zero (i.rev : ℕ)).mpr hzero_ge
  have hival : 0 < (i : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hi (Fin.ext h))
  have hrev_lt : (i.rev : ℕ) < Fintype.card V - 1 := by
    rw [Fin.val_rev]
    omega
  omega

/-- For a positive-semidefinite matrix `A` on a nontrivial index type (`|V| ≥ 2`) with
`A.rank = Fintype.card V - 1`, `tr(A⁺) = ∑ i : Fin (|V| - 1), (λ_{i+1})⁻¹`. -/
theorem trace_hermitianPseudoInverse_eq_sum_inv_succ [Nontrivial V] {A : Matrix V V ℝ}
    (hA : A.PosSemidef) (hrank : A.rank = Fintype.card V - 1) :
    A.hermitianPseudoInverse.trace =
      ∑ i : Fin (Fintype.card V - 1),
        (ascendingEigenvalues hA.isHermitian
          (Fin.cast (Nat.sub_add_cancel Fintype.card_pos) i.succ))⁻¹ := by
  rw [trace_hermitianPseudoInverse_eq_sum_inv_ascendingEigenvalues hA.isHermitian]
  let e : Fin (Fintype.card V - 1 + 1) ≃ Fin (Fintype.card V) :=
    finCongr (Nat.sub_add_cancel Fintype.card_pos)
  rw [← Fintype.sum_equiv e (fun j ↦ (ascendingEigenvalues hA.isHermitian (e j))⁻¹)
    (fun i ↦ (ascendingEigenvalues hA.isHermitian i)⁻¹) (fun _ ↦ rfl),
    Fin.sum_univ_succ]
  have he0 : e 0 = 0 := Fin.ext rfl
  rw [he0, ascendingEigenvalues_zero_eq_zero_of_rank_le hA hrank.le]
  simp [e]

/-- Characteristic-polynomial identification for `ascendingEigenvalues`: if `μ : Fin n → ℝ` is
monotone nondecreasing and `A.charpoly = ∏ i, (X - C (μ i))`, then `ascendingEigenvalues hA` agrees
with `μ`. -/
theorem ascendingEigenvalues_eq_of_charpoly {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {μ : Fin n → ℝ} (hμ : Monotone μ)
    (hchar : A.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (μ i)))
    (i : Fin (Fintype.card (Fin n))) :
    ascendingEigenvalues hA i = μ (Fin.cast (Fintype.card_fin n) i) := by
  let μ' : Fin (Fintype.card (Fin n)) → ℝ := fun j ↦ μ (Fin.cast (Fintype.card_fin n) j)
  have hμ' : Monotone μ' := fun _ _ hab ↦ hμ hab
  have hchar' : A.charpoly =
      ∏ j : Fin (Fintype.card (Fin n)), (Polynomial.X - Polynomial.C (μ' j)) := by
    rw [hchar]
    exact (Fintype.prod_equiv (finCongr (Fintype.card_fin n))
      (fun j ↦ Polynomial.X - Polynomial.C (μ' j))
      (fun j ↦ Polynomial.X - Polynomial.C (μ j)) (fun _ ↦ rfl)).symm
  have hroots : A.charpoly.roots = Multiset.map μ' Finset.univ.val := by
    rw [hchar', Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦
      Polynomial.X_sub_C_ne_zero _)]
    simp [Polynomial.roots_X_sub_C]
  have hsort := hA.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots] at hsort
  have hperm : Multiset.map μ' Finset.univ.val = Multiset.map (μ' ∘ Fin.rev) Finset.univ.val := by
    rw [← Multiset.map_map]
    congr 1
    exact congrArg Finset.val (Finset.map_univ_equiv Fin.revPerm).symm
  have hsort_μ :
      ((Multiset.map μ' Finset.univ.val).map RCLike.re).sort (· ≥ ·) =
        List.ofFn (μ' ∘ Fin.rev) := by
    have hre : (Multiset.map μ' Finset.univ.val).map RCLike.re =
        Multiset.map (μ' ∘ Fin.rev) Finset.univ.val := by
      rw [hperm, Multiset.map_map]
      rfl
    rw [hre, Fin.univ_val_map, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp only [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact (hμ'.comp_antitone Fin.rev_anti).sortedGE_ofFn
  have hlist : List.ofFn hA.eigenvalues₀ = List.ofFn (μ' ∘ Fin.rev) := by
    rw [← hsort, hsort_μ]
  have hfun := List.ofFn_injective hlist
  have hrev := congrFun hfun i.rev
  simpa only [ascendingEigenvalues_def, Function.comp_apply, Fin.rev_rev] using hrev

end AscendingEigenvalues

end PaperLib.Matrix.IsHermitian

/-! ### 2. Normalized Weighted Laplacian, Kernel, Rank, and Graph Spectra -/

namespace PaperLib.SimpleGraph

section NormalizedLaplacian

variable {V : Type*}

/-- Inverse square root `d_G(v)^{-1/2}` of the weighted degree, taking value `0` when
`edgeWeightDegree G ω v ≤ 0` (in particular at isolated vertices) under Lean's `0⁻¹ = 0` convention.
-/
noncomputable def weightedDegreeInvSqrt [Fintype V] (G : SimpleGraph V) (ω : Sym2 V → ℝ)
    (v : V) : ℝ :=
  (Real.sqrt (edgeWeightDegree G ω v))⁻¹

/-- Definitional expansion of `PaperLib.SimpleGraph.weightedDegreeInvSqrt`. -/
theorem weightedDegreeInvSqrt_def [Fintype V] (G : SimpleGraph V) (ω : Sym2 V → ℝ) (v : V) :
    weightedDegreeInvSqrt G ω v = (Real.sqrt (edgeWeightDegree G ω v))⁻¹ := by rfl

/-- `weightedDegreeInvSqrt G ω v` is always nonnegative. -/
theorem weightedDegreeInvSqrt_nonneg [Fintype V] (G : SimpleGraph V) (ω : Sym2 V → ℝ) (v : V) :
    0 ≤ weightedDegreeInvSqrt G ω v := by
  rw [weightedDegreeInvSqrt_def]
  exact inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- On a nontrivial connected graph with strictly positive edge weights on `G.edgeSet`,
`weightedDegreeInvSqrt G ω v` is strictly positive for every vertex `v`. -/
theorem weightedDegreeInvSqrt_pos [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 < ω e) (v : V) :
    0 < weightedDegreeInvSqrt G ω v := by
  rw [weightedDegreeInvSqrt_def, inv_pos, Real.sqrt_pos]
  exact edgeWeightDegree_pos hG hω v

@[simp, grind =] theorem weightedDegreeInvSqrt_bot [Fintype V] (ω : Sym2 V → ℝ) (v : V) :
    weightedDegreeInvSqrt (⊥ : SimpleGraph V) ω v = 0 := by
  classical
  rw [weightedDegreeInvSqrt_def, edgeWeightDegree_def]
  simp

/-- Squaring `weightedDegreeInvSqrt G ω v` yields `(edgeWeightDegree G ω v)⁻¹` whenever the weighted
degree is nonnegative (including `0⁻¹ = 0` at isolated vertices). -/
theorem weightedDegreeInvSqrt_mul_self [Fintype V] {G : SimpleGraph V} {ω : Sym2 V → ℝ} {v : V}
    (hd : 0 ≤ edgeWeightDegree G ω v) :
    weightedDegreeInvSqrt G ω v * weightedDegreeInvSqrt G ω v = (edgeWeightDegree G ω v)⁻¹ := by
  rw [weightedDegreeInvSqrt_def, ← mul_inv, Real.mul_self_sqrt hd]

/-- Multiplying `weightedDegreeInvSqrt G ω v` by `Real.sqrt (edgeWeightDegree G ω v)` yields `1`
when the weighted degree is strictly positive. -/
theorem weightedDegreeInvSqrt_mul_sqrt [Fintype V] {G : SimpleGraph V} {ω : Sym2 V → ℝ} {v : V}
    (hd : 0 < edgeWeightDegree G ω v) :
    weightedDegreeInvSqrt G ω v * Real.sqrt (edgeWeightDegree G ω v) = 1 := by
  rw [weightedDegreeInvSqrt_def, inv_mul_cancel₀ (Real.sqrt_pos.mpr hd).ne']

/-- Weighted normalized Laplacian `𝓛_{G, ω} := D_{G, ω}^{-1/2} L_{G, ω} D_{G, ω}^{-1/2}`, where
`D_{G, ω}^{-1/2}` is diagonal with entries `weightedDegreeInvSqrt G ω v`. -/
noncomputable def normalizedWeightLapMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ω : Sym2 V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (weightedDegreeInvSqrt G ω) *
    weightLapMatrix G (fun i j ↦ ω s(i, j)) *
    Matrix.diagonal (weightedDegreeInvSqrt G ω)

/-- Definitional expansion of `PaperLib.SimpleGraph.normalizedWeightLapMatrix`. -/
theorem normalizedWeightLapMatrix_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ω : Sym2 V → ℝ) :
    normalizedWeightLapMatrix G ω =
      Matrix.diagonal (weightedDegreeInvSqrt G ω) *
        weightLapMatrix G (fun i j ↦ ω s(i, j)) *
        Matrix.diagonal (weightedDegreeInvSqrt G ω) := by rfl

/-- Entrywise formula for `PaperLib.SimpleGraph.normalizedWeightLapMatrix`. -/
@[simp, grind =] theorem normalizedWeightLapMatrix_apply [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (ω : Sym2 V → ℝ) (i j : V) :
    normalizedWeightLapMatrix G ω i j =
      weightedDegreeInvSqrt G ω i * weightLapMatrix G (fun a b ↦ ω s(a, b)) i j *
        weightedDegreeInvSqrt G ω j := by
  simp only [normalizedWeightLapMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]

@[simp, grind =] theorem normalizedWeightLapMatrix_bot [Fintype V] [DecidableEq V]
    (ω : Sym2 V → ℝ) : normalizedWeightLapMatrix (⊥ : SimpleGraph V) ω = 0 := by
  ext i j
  simp

/-- `weightLapMatrix G (fun i j ↦ ω s(i, j))` is Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_weightLapMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ω : Sym2 V → ℝ) : (weightLapMatrix G (fun i j ↦ ω s(i, j))).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_weightLapMatrix G (fun _ _ ↦ congrArg ω Sym2.eq_swap))

/-- `normalizedWeightLapMatrix G ω` is symmetric (`IsSymm`). -/
theorem isSymm_normalizedWeightLapMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ω : Sym2 V → ℝ) : (normalizedWeightLapMatrix G ω).IsSymm := by
  rw [Matrix.IsSymm, normalizedWeightLapMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, (isSymm_weightLapMatrix G (fun _ _ ↦ congrArg ω Sym2.eq_swap)).eq,
    Matrix.mul_assoc]

/-- `normalizedWeightLapMatrix G ω` is Hermitian. -/
theorem isHermitian_normalizedWeightLapMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ω : Sym2 V → ℝ) : (normalizedWeightLapMatrix G ω).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_normalizedWeightLapMatrix G ω)

/-- For nonnegative weights on `G.edgeSet`, the weighted combinatorial Laplacian
`weightLapMatrix G (fun i j ↦ ω s(i, j))` is positive semidefinite. -/
theorem posSemidef_weightLapMatrix [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 ≤ ω e) :
    (weightLapMatrix G (fun i j ↦ ω s(i, j))).PosSemidef := by
  rw [weightLapMatrix_weightedResistorNetwork_eq_laplacianMatrix hω]
  exact (weightedResistorNetwork G ω).posSemidef_laplacianMatrix

/-- For nonnegative weights on `G.edgeSet`, the weighted normalized Laplacian
`normalizedWeightLapMatrix G ω` is positive semidefinite. -/
theorem posSemidef_normalizedWeightLapMatrix [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 ≤ ω e) :
    (normalizedWeightLapMatrix G ω).PosSemidef := by
  rw [normalizedWeightLapMatrix_def]
  have hdiag : (Matrix.diagonal (weightedDegreeInvSqrt G ω))ᴴ =
      Matrix.diagonal (weightedDegreeInvSqrt G ω) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  simpa only [hdiag] using
    (posSemidef_weightLapMatrix hω).mul_mul_conjTranspose_same
      (Matrix.diagonal (weightedDegreeInvSqrt G ω))

/-- For nonnegative weights on `G.edgeSet`, every scalar multiple of `v ↦ √(d_G(v))` lies in
the kernel of `normalizedWeightLapMatrix G ω`. -/
theorem normalizedWeightLapMatrix_mulVec_sqrt_const [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 ≤ ω e) (c : ℝ) :
    (normalizedWeightLapMatrix G ω).mulVec (fun v ↦ c * Real.sqrt (edgeWeightDegree G ω v)) =
      0 := by
  classical
  have hy_eq : ∀ v : V,
      (Matrix.diagonal (weightedDegreeInvSqrt G ω) *ᵥ
        (fun u ↦ c * Real.sqrt (edgeWeightDegree G ω u))) v =
        if edgeWeightDegree G ω v = 0 then 0 else c := fun v ↦ by
    simp only [Matrix.mulVec_diagonal, weightedDegreeInvSqrt_def]
    by_cases hv : edgeWeightDegree G ω v = 0
    · simp [hv]
    · have hv_pos : 0 < edgeWeightDegree G ω v :=
        lt_of_le_of_ne (edgeWeightDegree_nonneg hω v) (Ne.symm hv)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv, mul_left_comm,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr hv_pos).ne', mul_one]
  have hzero_adj : ∀ u v : V, G.Adj u v → edgeWeightDegree G ω u = 0 → ω s(u, v) = 0 := by
    intro u v huv hu0
    have hle : ω s(u, v) ≤ edgeWeightDegree G ω u := by
      rw [edgeWeightDegree_def]
      refine le_trans (by simp [huv])
        (Finset.single_le_sum (fun k _ ↦ by
          split_ifs with h
          · exact hω _ (G.mem_edgeSet.mpr h)
          · exact le_rfl) (Finset.mem_univ v))
    exact le_antisymm (hu0 ▸ hle) (hω _ (G.mem_edgeSet.mpr huv))
  have hL : (weightLapMatrix G (fun i j ↦ ω s(i, j))).mulVec
      (Matrix.diagonal (weightedDegreeInvSqrt G ω) *ᵥ
        (fun v ↦ c * Real.sqrt (edgeWeightDegree G ω v))) = 0 := by
    funext i
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    by_cases hi : edgeWeightDegree G ω i = 0
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; rw [hy_eq]; simp [hi]
      · rw [weightLapMatrix_apply_of_ne G _ hij]
        split_ifs with hadj
        · rw [hzero_adj i j hadj hi, neg_zero, zero_mul]
        · rw [zero_mul]
    · have hsum_one : ∑ j : V, weightLapMatrix G (fun a b ↦ ω s(a, b)) i j * c = 0 := by
        rw [← Finset.sum_mul, sum_row_weightLapMatrix_eq_zero G
          (fun _ _ ↦ congrArg ω Sym2.eq_swap) i, zero_mul]
      rw [← hsum_one]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : edgeWeightDegree G ω j = 0
      · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
        rw [weightLapMatrix_apply_of_ne G _ hij]
        split_ifs with hadj
        · have h0 : ω s(i, j) = 0 := by
            rw [Sym2.eq_swap]
            exact hzero_adj j i hadj.symm hj
          simp [h0]
        · simp
      · rw [hy_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
  rw [normalizedWeightLapMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hL,
    Matrix.mulVec_zero]

/-- On a connected graph with strictly positive edge weights on `G.edgeSet`, a vector lies in
`ker(L_{G, ω})` iff it is constant. -/
theorem weightLapMatrix_mulVec_eq_zero_iff_const_of_connected [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 < ω e)
    (x : V → ℝ) :
    (weightLapMatrix G (fun i j ↦ ω s(i, j))).mulVec x = 0 ↔ ∃ c : ℝ, ∀ v : V, x v = c := by
  have hω0 : ∀ e ∈ G.edgeSet, 0 ≤ ω e := fun e he ↦ (hω e he).le
  rw [weightLapMatrix_weightedResistorNetwork_eq_laplacianMatrix hω0]
  exact ElectricalNetwork.ResistorNetwork.laplacianMatrix_mulVec_eq_zero_iff_const_of_connected
    ((connected_weightedResistorNetwork_iff G hω).mpr hG) x

/-- On a connected graph with strictly positive edge weights on `G.edgeSet`, the kernel of
`L_{G, ω}` is the 1-dimensional span of the all-ones vector. -/
theorem ker_weightLapMatrix_of_connected [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 < ω e) :
    LinearMap.ker (weightLapMatrix G (fun i j ↦ ω s(i, j))).mulVecLin =
      Submodule.span ℝ {fun _ : V ↦ (1 : ℝ)} := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton,
    weightLapMatrix_mulVec_eq_zero_iff_const_of_connected hG hω]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, funext fun v ↦ by simp [hc v]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, fun _ ↦ by simp⟩

/-- On a connected graph with strictly positive edge weights on `G.edgeSet`, `rank(L_{G, ω}) =
|V| - 1`. -/
theorem rank_weightLapMatrix_of_connected [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 < ω e) :
    (weightLapMatrix G (fun i j ↦ ω s(i, j))).rank = Fintype.card V - 1 := by
  have hω0 : ∀ e ∈ G.edgeSet, 0 ≤ ω e := fun e he ↦ (hω e he).le
  rw [weightLapMatrix_weightedResistorNetwork_eq_laplacianMatrix hω0]
  exact (weightedResistorNetwork G ω).rank_laplacianMatrix_of_connected
    ((connected_weightedResistorNetwork_iff G hω).mpr hG)

private lemma diagonal_weightedDegreeInvSqrt_mul_sqrt [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 < ω e) :
    Matrix.diagonal (weightedDegreeInvSqrt G ω) *
        Matrix.diagonal (fun v ↦ Real.sqrt (edgeWeightDegree G ω v)) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    exact weightedDegreeInvSqrt_mul_sqrt (edgeWeightDegree_pos hG hω i)
  · simp [hij]

private lemma diagonal_sqrt_mul_weightedDegreeInvSqrt [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 < ω e) :
    Matrix.diagonal (fun v ↦ Real.sqrt (edgeWeightDegree G ω v)) *
        Matrix.diagonal (weightedDegreeInvSqrt G ω) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    rw [mul_comm]
    exact weightedDegreeInvSqrt_mul_sqrt (edgeWeightDegree_pos hG hω i)
  · simp [hij]

/-- On a nontrivial connected graph with strictly positive edge weights on `G.edgeSet`, a vector
lies in `ker(𝓛_{G, ω})` iff it is a scalar multiple of `v ↦ √(d_G(v))`. -/
theorem normalizedWeightLapMatrix_mulVec_eq_zero_iff_of_connected [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) {ω : Sym2 V → ℝ}
    (hω : ∀ e ∈ G.edgeSet, 0 < ω e) (x : V → ℝ) :
    (normalizedWeightLapMatrix G ω).mulVec x = 0 ↔
      ∃ c : ℝ, ∀ v : V, x v = c * Real.sqrt (edgeWeightDegree G ω v) := by
  let Dinv := Matrix.diagonal (weightedDegreeInvSqrt G ω)
  let Dsqrt := Matrix.diagonal (fun v ↦ Real.sqrt (edgeWeightDegree G ω v))
  have hD_mul : Dsqrt * Dinv = 1 := diagonal_sqrt_mul_weightedDegreeInvSqrt hG hω
  have hL_iff : (normalizedWeightLapMatrix G ω).mulVec x = 0 ↔
      (weightLapMatrix G (fun i j ↦ ω s(i, j))).mulVec (Dinv.mulVec x) = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · calc weightLapMatrix G (fun i j ↦ ω s(i, j)) *ᵥ Dinv.mulVec x
          = (1 : Matrix V V ℝ) *ᵥ
              (weightLapMatrix G (fun i j ↦ ω s(i, j)) *ᵥ (Dinv *ᵥ x)) := by
            rw [Matrix.one_mulVec]
        _ = (Dsqrt * Dinv) *ᵥ (weightLapMatrix G (fun i j ↦ ω s(i, j)) *ᵥ (Dinv *ᵥ x)) := by
            rw [hD_mul]
        _ = Dsqrt *ᵥ (Dinv *ᵥ (weightLapMatrix G (fun i j ↦ ω s(i, j)) *ᵥ (Dinv *ᵥ x))) := by
            rw [← Matrix.mulVec_mulVec]
        _ = Dsqrt *ᵥ (normalizedWeightLapMatrix G ω *ᵥ x) := by
            rw [normalizedWeightLapMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = Dsqrt *ᵥ 0 := by rw [h]
        _ = 0 := Matrix.mulVec_zero _
    · rw [normalizedWeightLapMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change Dinv *ᵥ (weightLapMatrix G (fun i j ↦ ω s(i, j)) *ᵥ (Dinv *ᵥ x)) = 0
      rw [h, Matrix.mulVec_zero]
  rw [hL_iff, weightLapMatrix_mulVec_eq_zero_iff_const_of_connected hG hω]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun v ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, fun v ↦ ?_⟩⟩
  · have hv := hc v
    simp only [Dinv, Matrix.mulVec_diagonal, weightedDegreeInvSqrt_def] at hv
    have hs : 0 < Real.sqrt (edgeWeightDegree G ω v) :=
      Real.sqrt_pos.mpr (edgeWeightDegree_pos hG hω v)
    calc x v = Real.sqrt (edgeWeightDegree G ω v) *
          ((Real.sqrt (edgeWeightDegree G ω v))⁻¹ * x v) :=
          by rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
      _ = c * Real.sqrt (edgeWeightDegree G ω v) := by rw [hv, mul_comm]
  · simp only [Dinv, Matrix.mulVec_diagonal, hc v]
    rw [mul_left_comm, weightedDegreeInvSqrt_mul_sqrt (edgeWeightDegree_pos hG hω v), mul_one]

/-- On a nontrivial connected graph with strictly positive edge weights on `G.edgeSet`, the kernel
of `𝓛_{G, ω}` is the 1-dimensional span of `v ↦ √(d_G(v))`. -/
theorem ker_normalizedWeightLapMatrix_of_connected [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 < ω e) :
    LinearMap.ker (normalizedWeightLapMatrix G ω).mulVecLin =
      Submodule.span ℝ {fun v : V ↦ Real.sqrt (edgeWeightDegree G ω v)} := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton,
    normalizedWeightLapMatrix_mulVec_eq_zero_iff_of_connected hG hω]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, funext fun v ↦ by simp [hc v]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, fun _ ↦ by simp⟩

/-- On a connected graph with strictly positive edge weights on `G.edgeSet`, `rank(𝓛_{G, ω}) =
|V| - 1`. -/
theorem rank_normalizedWeightLapMatrix_of_connected [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 < ω e) :
    (normalizedWeightLapMatrix G ω).rank = Fintype.card V - 1 := by
  classical
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · have : Nonempty V := hG.nonempty
    have hcard : Fintype.card V = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary V, fun x ↦ Subsingleton.elim x _⟩
    have hL0 : normalizedWeightLapMatrix G ω = 0 := by
      ext i j
      rw [Subsingleton.elim i j, normalizedWeightLapMatrix_apply]
      have hdeg0 : edgeWeightDegree G ω j = 0 := by
        rw [edgeWeightDegree_def]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [Subsingleton.elim j k]; simp
      simp [weightedDegreeInvSqrt_def, hdeg0]
    rw [hL0, Matrix.rank_zero, hcard]
  · let Dinv := Matrix.diagonal (weightedDegreeInvSqrt G ω)
    let Dsqrt := Matrix.diagonal (fun v ↦ Real.sqrt (edgeWeightDegree G ω v))
    have hD_left : Dsqrt * Dinv = 1 := diagonal_sqrt_mul_weightedDegreeInvSqrt hG hω
    have hD_right : Dinv * Dsqrt = 1 := diagonal_weightedDegreeInvSqrt_mul_sqrt hG hω
    have hrank_left : ∀ M : Matrix V V ℝ, (Dinv * M).rank = M.rank := fun M ↦
      le_antisymm (Matrix.rank_mul_le_right Dinv M) <| by
        nth_rw 1 [← Matrix.one_mul M, ← hD_left, Matrix.mul_assoc]
        exact Matrix.rank_mul_le_right Dsqrt (Dinv * M)
    have hrank_right : ∀ M : Matrix V V ℝ, (M * Dinv).rank = M.rank := fun M ↦
      le_antisymm (Matrix.rank_mul_le_left M Dinv) <| by
        nth_rw 1 [← Matrix.mul_one M, ← hD_right, ← Matrix.mul_assoc]
        exact Matrix.rank_mul_le_left (M * Dinv) Dsqrt
    rw [normalizedWeightLapMatrix_def, hrank_right, hrank_left,
      rank_weightLapMatrix_of_connected hG hω]

end NormalizedLaplacian

section GraphEigenvalues

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ascending eigenvalues `λ₀ ≤ λ₁ ≤ ⋯ ≤ λ_{n-1}` of the weighted combinatorial Laplacian
`weightLapMatrix G (fun i j ↦ ω s(i, j))`. -/
noncomputable def weightLapEigenvalues (G : SimpleGraph V) (ω : Sym2 V → ℝ)
    (i : Fin (Fintype.card V)) : ℝ :=
  PaperLib.Matrix.IsHermitian.ascendingEigenvalues (isHermitian_weightLapMatrix G ω) i

/-- Definitional expansion of `PaperLib.SimpleGraph.weightLapEigenvalues`. -/
theorem weightLapEigenvalues_def (G : SimpleGraph V) (ω : Sym2 V → ℝ)
    (i : Fin (Fintype.card V)) :
    weightLapEigenvalues G ω i =
      PaperLib.Matrix.IsHermitian.ascendingEigenvalues
        (isHermitian_weightLapMatrix G ω) i := by rfl

/-- `weightLapEigenvalues G ω` is monotone nondecreasing. -/
theorem weightLapEigenvalues_monotone (G : SimpleGraph V) (ω : Sym2 V → ℝ) :
    Monotone (weightLapEigenvalues G ω) :=
  PaperLib.Matrix.IsHermitian.ascendingEigenvalues_monotone (isHermitian_weightLapMatrix G ω)

/-- For nonnegative weights on `G.edgeSet`, all eigenvalues of `L_{G, ω}` are nonnegative. -/
theorem weightLapEigenvalues_nonneg {G : SimpleGraph V} {ω : Sym2 V → ℝ}
    (hω : ∀ e ∈ G.edgeSet, 0 ≤ ω e) (i : Fin (Fintype.card V)) :
    0 ≤ weightLapEigenvalues G ω i :=
  PaperLib.Matrix.IsHermitian.ascendingEigenvalues_nonneg (posSemidef_weightLapMatrix hω) i

/-- On a nonempty graph with nonnegative weights on `G.edgeSet`, the smallest eigenvalue
`weightLapEigenvalues G ω 0` is `0`. -/
theorem weightLapEigenvalues_zero_eq_zero [Nonempty V] {G : SimpleGraph V} {ω : Sym2 V → ℝ}
    (hω : ∀ e ∈ G.edgeSet, 0 ≤ ω e) : weightLapEigenvalues G ω 0 = 0 := by
  have hrank : (weightLapMatrix G (fun i j ↦ ω s(i, j))).rank ≤ Fintype.card V - 1 := by
    rw [weightLapMatrix_weightedResistorNetwork_eq_laplacianMatrix hω]
    exact (weightedResistorNetwork G ω).rank_laplacianMatrix_le
  exact PaperLib.Matrix.IsHermitian.ascendingEigenvalues_zero_eq_zero_of_rank_le
    (posSemidef_weightLapMatrix hω) hrank

/-- On a nontrivial connected graph with strictly positive edge weights on `G.edgeSet`, every
non-initial eigenvalue `weightLapEigenvalues G ω i` (`i ≠ 0`) is strictly positive. -/
theorem weightLapEigenvalues_pos_of_connected [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 < ω e) {i : Fin (Fintype.card V)} (hi : i ≠ 0) :
    0 < weightLapEigenvalues G ω i :=
  PaperLib.Matrix.IsHermitian.ascendingEigenvalues_pos_of_rank_eq
    (posSemidef_weightLapMatrix fun e he ↦ (hω e he).le)
    (rank_weightLapMatrix_of_connected hG hω) hi

/-- Ascending eigenvalues `μ₀ ≤ μ₁ ≤ ⋯ ≤ μ_{n-1}` of the weighted normalized Laplacian
`normalizedWeightLapMatrix G ω`. -/
noncomputable def normalizedWeightLapEigenvalues (G : SimpleGraph V) (ω : Sym2 V → ℝ)
    (i : Fin (Fintype.card V)) : ℝ :=
  PaperLib.Matrix.IsHermitian.ascendingEigenvalues (isHermitian_normalizedWeightLapMatrix G ω) i

/-- Definitional expansion of `PaperLib.SimpleGraph.normalizedWeightLapEigenvalues`. -/
theorem normalizedWeightLapEigenvalues_def (G : SimpleGraph V) (ω : Sym2 V → ℝ)
    (i : Fin (Fintype.card V)) :
    normalizedWeightLapEigenvalues G ω i =
      PaperLib.Matrix.IsHermitian.ascendingEigenvalues
        (isHermitian_normalizedWeightLapMatrix G ω) i := by rfl

/-- `normalizedWeightLapEigenvalues G ω` is monotone nondecreasing. -/
theorem normalizedWeightLapEigenvalues_monotone (G : SimpleGraph V) (ω : Sym2 V → ℝ) :
    Monotone (normalizedWeightLapEigenvalues G ω) :=
  PaperLib.Matrix.IsHermitian.ascendingEigenvalues_monotone
    (isHermitian_normalizedWeightLapMatrix G ω)

/-- For nonnegative weights on `G.edgeSet`, all eigenvalues of `𝓛_{G, ω}` are nonnegative. -/
theorem normalizedWeightLapEigenvalues_nonneg {G : SimpleGraph V} {ω : Sym2 V → ℝ}
    (hω : ∀ e ∈ G.edgeSet, 0 ≤ ω e) (i : Fin (Fintype.card V)) :
    0 ≤ normalizedWeightLapEigenvalues G ω i :=
  PaperLib.Matrix.IsHermitian.ascendingEigenvalues_nonneg
    (posSemidef_normalizedWeightLapMatrix hω) i

/-- On a nonempty graph with nonnegative weights on `G.edgeSet`, the smallest eigenvalue
`normalizedWeightLapEigenvalues G ω 0` is `0`. -/
theorem normalizedWeightLapEigenvalues_zero_eq_zero [Nonempty V] {G : SimpleGraph V}
    {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 ≤ ω e) :
    normalizedWeightLapEigenvalues G ω 0 = 0 := by
  have hrankL : (weightLapMatrix G (fun i j ↦ ω s(i, j))).rank ≤ Fintype.card V - 1 := by
    rw [weightLapMatrix_weightedResistorNetwork_eq_laplacianMatrix hω]
    exact (weightedResistorNetwork G ω).rank_laplacianMatrix_le
  have hrank : (normalizedWeightLapMatrix G ω).rank ≤ Fintype.card V - 1 := by
    rw [normalizedWeightLapMatrix_def]
    exact le_trans (Matrix.rank_mul_le_left _ _)
      (le_trans (Matrix.rank_mul_le_right _ _) hrankL)
  exact PaperLib.Matrix.IsHermitian.ascendingEigenvalues_zero_eq_zero_of_rank_le
    (posSemidef_normalizedWeightLapMatrix hω) hrank

/-- On a nontrivial connected graph with strictly positive edge weights on `G.edgeSet`, every
non-initial eigenvalue `normalizedWeightLapEigenvalues G ω i` (`i ≠ 0`) is strictly positive. -/
theorem normalizedWeightLapEigenvalues_pos_of_connected [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 < ω e)
    {i : Fin (Fintype.card V)} (hi : i ≠ 0) :
    0 < normalizedWeightLapEigenvalues G ω i :=
  PaperLib.Matrix.IsHermitian.ascendingEigenvalues_pos_of_rank_eq
    (posSemidef_normalizedWeightLapMatrix fun e he ↦ (hω e he).le)
    (rank_normalizedWeightLapMatrix_of_connected hG hω) hi

end GraphEigenvalues

/-! ### 3. Spectral Trace Formulas (`thm:kemeny-spectral-trace`) -/

section SpectralTraceFormulas

variable {V : Type*}

/-- **Weighted commute-time identity**: on a connected finite simple graph with strictly positive
edge weights on `G.edgeSet`, `H_G(u, v) + H_G(v, u) = vol_G(G) * R_eff(u, v)` expressed via
`(weightedResistorNetwork G ω).mpEffectiveResistance u v`. -/
theorem meanHittingTimeReal_add_comm_eq_totalEdgeWeightVolume_mul_mpEffectiveResistance
    [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} (hG : G.Connected) {ω : Sym2 V → ℝ}
    (hω : ∀ e ∈ G.edgeSet, 0 < ω e) (u v : V) :
    meanHittingTimeReal G ω u v + meanHittingTimeReal G ω v u =
      totalEdgeWeightVolume G ω * (weightedResistorNetwork G ω).mpEffectiveResistance u v := by
  by_cases huv : u = v
  · subst huv
    simp
  · let N := weightedResistorNetwork G ω
    have hω0 : ∀ e ∈ G.edgeSet, 0 ≤ ω e := fun e he ↦ (hω e he).le
    have hconn : N.Connected := (connected_weightedResistorNetwork_iff G hω).mpr hG
    have ha : ∀ x, (conductanceKernel N.toConductance).meanHittingTime x u ≠ ⊤ := fun x ↦
      meanHittingTime_weightedResistorNetwork_ne_top hG hω x u
    have hb : ∀ x, (conductanceKernel N.toConductance).meanHittingTime x v ≠ ⊤ := fun x ↦
      meanHittingTime_weightedResistorNetwork_ne_top hG hω x v
    have hcomm_toReal :
        ((conductanceKernel N.toConductance).commuteTime u v).toReal =
          meanHittingTimeReal G ω u v + meanHittingTimeReal G ω v u := by
      rw [Kernel.commuteTime_def, ENNReal.toReal_add (hb u) (ha v), meanHittingTimeReal_def,
        meanHittingTimeReal_def]
    rw [← hcomm_toReal,
      commuteTime_toReal_eq_totalConductance_mul_effectiveResistance
        N.isConductanceNetwork_toConductance huv ha hb,
      totalConductance_weightedResistorNetwork_eq_totalEdgeWeightVolume hω0,
      N.effectiveResistance_toConductance huv (hconn.preconnected u v),
      ← N.mpEffectiveResistance_eq_effectiveResistance_of_connected hconn u v]

/-- **Pseudoinverse trace formula for average hitting time**: on a nontrivial connected finite
simple graph with strictly positive edge weights on `G.edgeSet`,
`(|V| / vol_G(G)) * α(G, ω) = tr(L_{G, ω}⁺)`. -/
theorem averageHittingTime_eq_trace_hermitianPseudoInverse [Fintype V] [DecidableEq V]
    [Nontrivial V] [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V}
    (hG : G.Connected) {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 < ω e) :
    ((Fintype.card V : ℝ) / totalEdgeWeightVolume G ω) * averageHittingTime G ω =
      (weightLapMatrix G (fun i j ↦ ω s(i, j))).hermitianPseudoInverse.trace := by
  let N := weightedResistorNetwork G ω
  have hω0 : ∀ e ∈ G.edgeSet, 0 ≤ ω e := fun e he ↦ (hω e he).le
  have hL : weightLapMatrix G (fun i j ↦ ω s(i, j)) = N.laplacianMatrix :=
    weightLapMatrix_weightedResistorNetwork_eq_laplacianMatrix hω0
  set P := N.laplacianMatrix.hermitianPseudoInverse
  have hrow_sum : ∀ u : V, ∑ v : V, P u v = 0 := fun u ↦ by
    have h0 := congrFun (congrFun N.hermitianPseudoInverse_laplacianMatrix_mul_allOnes u) u
    simpa [P, Matrix.mul_apply, ElectricalNetwork.allOnesMatrix_apply] using h0
  have hdouble : 2 * ∑ u : V, ∑ v : V, meanHittingTimeReal G ω u v =
      2 * (Fintype.card V : ℝ) * totalEdgeWeightVolume G ω * P.trace := by
    calc 2 * ∑ u : V, ∑ v : V, meanHittingTimeReal G ω u v
        = (∑ u : V, ∑ v : V, meanHittingTimeReal G ω u v) +
            ∑ u : V, ∑ v : V, meanHittingTimeReal G ω v u := by
          rw [two_mul]
          congr 1
          exact Finset.sum_comm
      _ = ∑ u : V, ∑ v : V, (meanHittingTimeReal G ω u v + meanHittingTimeReal G ω v u) := by
          simp_rw [← Finset.sum_add_distrib]
      _ = ∑ u : V, ∑ v : V, totalEdgeWeightVolume G ω * N.mpEffectiveResistance u v := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          exact meanHittingTimeReal_add_comm_eq_totalEdgeWeightVolume_mul_mpEffectiveResistance
            hG hω u v
      _ = totalEdgeWeightVolume G ω * ∑ u : V, ∑ v : V, (P u u + P v v - 2 * P u v) := by
          simp_rw [← Finset.mul_sum, N.mpEffectiveResistance_eq_entry]; rfl
      _ = totalEdgeWeightVolume G ω *
            ((Fintype.card V : ℝ) * P.trace + (Fintype.card V : ℝ) * P.trace - 2 * 0) := by
          congr 1
          simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
          have htr : ∑ i : V, P i i = P.trace := rfl
          have hsum_zero : ∑ u : V, ∑ v : V, P u v = 0 :=
            Finset.sum_eq_zero fun u _ ↦ hrow_sum u
          rw [htr, hsum_zero]
      _ = 2 * (Fintype.card V : ℝ) * totalEdgeWeightVolume G ω * P.trace := by ring
  have hsum : ∑ u : V, ∑ v : V, meanHittingTimeReal G ω u v =
      (Fintype.card V : ℝ) * totalEdgeWeightVolume G ω * P.trace := by linarith
  have hV_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hvol_ne : totalEdgeWeightVolume G ω ≠ 0 := (totalEdgeWeightVolume_pos hG hω).ne'
  rw [averageHittingTime_def, hsum, hL]
  dsimp only [P]
  field_simp [hV_ne, hvol_ne]

/-- **Spectral trace formula for average hitting time**: on a nontrivial connected finite simple
graph with strictly positive edge weights on `G.edgeSet`,
`(|V| / vol_G(G)) * α(G, ω) = ∑ i : Fin (|V| - 1), (λ_{i+1})⁻¹`. -/
theorem averageHittingTime_eq_sum_inv_eigenvalues [Fintype V] [DecidableEq V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 < ω e) :
    ((Fintype.card V : ℝ) / totalEdgeWeightVolume G ω) * averageHittingTime G ω =
      ∑ i : Fin (Fintype.card V - 1),
        (weightLapEigenvalues G ω
          (Fin.cast (Nat.sub_add_cancel Fintype.card_pos) i.succ))⁻¹ := by
  rw [averageHittingTime_eq_trace_hermitianPseudoInverse hG hω]
  exact PaperLib.Matrix.IsHermitian.trace_hermitianPseudoInverse_eq_sum_inv_succ
    (posSemidef_weightLapMatrix fun e he ↦ (hω e he).le)
    (rank_weightLapMatrix_of_connected hG hω)

private lemma hermitianRangeProj_normalizedWeightLapMatrix_add [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) {ω : Sym2 V → ℝ}
    (hω : ∀ e ∈ G.edgeSet, 0 < ω e) :
    let q0 : V → ℝ := fun v ↦
      (Real.sqrt (totalEdgeWeightVolume G ω))⁻¹ * Real.sqrt (edgeWeightDegree G ω v)
    (normalizedWeightLapMatrix G ω).hermitianRangeProj + Matrix.vecMulVec q0 q0 = 1 := by
  intro q0
  let N := weightedResistorNetwork G ω
  have hω0 : ∀ e ∈ G.edgeSet, 0 ≤ ω e := fun e he ↦ (hω e he).le
  have hconn : N.Connected := (connected_weightedResistorNetwork_iff G hω).mpr hG
  have hvol_pos : 0 < totalEdgeWeightVolume G ω := totalEdgeWeightVolume_pos hG hω
  have hq0_norm : q0 ⬝ᵥ q0 = 1 := by
    simp only [q0, dotProduct]
    calc ∑ v : V,
          ((Real.sqrt (totalEdgeWeightVolume G ω))⁻¹ * Real.sqrt (edgeWeightDegree G ω v)) *
            ((Real.sqrt (totalEdgeWeightVolume G ω))⁻¹ * Real.sqrt (edgeWeightDegree G ω v))
        = (totalEdgeWeightVolume G ω)⁻¹ * ∑ v : V, edgeWeightDegree G ω v := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have h1 : (Real.sqrt (totalEdgeWeightVolume G ω))⁻¹ *
              (Real.sqrt (totalEdgeWeightVolume G ω))⁻¹ = (totalEdgeWeightVolume G ω)⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt hvol_pos.le]
          have h2 : Real.sqrt (edgeWeightDegree G ω v) * Real.sqrt (edgeWeightDegree G ω v) =
              edgeWeightDegree G ω v :=
            Real.mul_self_sqrt (edgeWeightDegree_nonneg hω0 v)
          calc ((Real.sqrt (totalEdgeWeightVolume G ω))⁻¹ * Real.sqrt (edgeWeightDegree G ω v)) *
                ((Real.sqrt (totalEdgeWeightVolume G ω))⁻¹ * Real.sqrt (edgeWeightDegree G ω v))
              = ((Real.sqrt (totalEdgeWeightVolume G ω))⁻¹ *
                  (Real.sqrt (totalEdgeWeightVolume G ω))⁻¹) *
                  (Real.sqrt (edgeWeightDegree G ω v) *
                    Real.sqrt (edgeWeightDegree G ω v)) := by ring
            _ = (totalEdgeWeightVolume G ω)⁻¹ * edgeWeightDegree G ω v := by rw [h1, h2]
      _ = 1 := by
          rw [← edgeWeightVolume_def, ← totalEdgeWeightVolume_def, inv_mul_cancel₀ hvol_pos.ne']
  apply Matrix.mulVec_injective
  funext x
  rw [Matrix.one_mulVec, Matrix.add_mulVec]
  set c : ℝ := q0 ⬝ᵥ x
  let y : V → ℝ := x - c • q0
  let z : V → ℝ := c • q0
  have hx : x = y + z := funext fun v ↦ by simp [y, z]
  have hq0_y : q0 ⬝ᵥ y = 0 := by
    simp only [y, dotProduct_sub, dotProduct_smul, smul_eq_mul, hq0_norm, mul_one]
    exact sub_self c
  have hscaled_sum : ∑ v : V, Real.sqrt (edgeWeightDegree G ω v) * y v = 0 := by
    have hmul : (Real.sqrt (totalEdgeWeightVolume G ω))⁻¹ *
        ∑ v : V, Real.sqrt (edgeWeightDegree G ω v) * y v = 0 := by
      simpa only [q0, dotProduct, Finset.mul_sum, mul_assoc] using hq0_y
    exact (mul_eq_zero.mp hmul).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr hvol_pos).ne')
  let yScaled : V → ℝ := fun v ↦ Real.sqrt (edgeWeightDegree G ω v) * y v
  obtain ⟨ψ, hψ⟩ := (N.exists_netCurrent_eq_iff yScaled).mpr fun φ hφ ↦ by
    obtain ⟨k, hk⟩ := (N.netCurrent_eq_zero_iff_const_of_connected hconn φ).mp hφ
    simp_rw [hk, ← Finset.mul_sum]
    dsimp only [yScaled]
    rw [hscaled_sum, mul_zero]
  have hLψ : (weightLapMatrix G (fun i j ↦ ω s(i, j))).mulVec ψ = yScaled := by
    rw [weightLapMatrix_weightedResistorNetwork_eq_laplacianMatrix hω0,
      N.laplacianMatrix_mulVec_eq_netCurrent]
    exact funext hψ
  let φ : V → ℝ := fun v ↦ Real.sqrt (edgeWeightDegree G ω v) * ψ v
  have hDinv_φ : (Matrix.diagonal (weightedDegreeInvSqrt G ω)).mulVec φ = ψ := by
    funext v
    rw [Matrix.mulVec_diagonal, ← mul_assoc,
      weightedDegreeInvSqrt_mul_sqrt (edgeWeightDegree_pos hG hω v), one_mul]
  have hL_φ : (normalizedWeightLapMatrix G ω).mulVec φ = y := by
    rw [normalizedWeightLapMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hDinv_φ, hLψ]
    funext v
    have hyScaled : yScaled v = Real.sqrt (edgeWeightDegree G ω v) * y v := rfl
    rw [Matrix.mulVec_diagonal, hyScaled, ← mul_assoc,
      weightedDegreeInvSqrt_mul_sqrt (edgeWeightDegree_pos hG hω v), one_mul]
  have hPy : (normalizedWeightLapMatrix G ω).hermitianRangeProj.mulVec y = y := by
    rw [← hL_φ, Matrix.hermitianRangeProj_def, Matrix.mulVec_mulVec,
      Matrix.mul_hermitianPseudoInverse_mul (isHermitian_normalizedWeightLapMatrix G ω)]
  have hLz : (normalizedWeightLapMatrix G ω).mulVec z = 0 := by
    have hz : z = fun v ↦
        (c * (Real.sqrt (totalEdgeWeightVolume G ω))⁻¹) * Real.sqrt (edgeWeightDegree G ω v) :=
      funext fun v ↦ by simp [z, q0, mul_assoc]
    rw [hz, normalizedWeightLapMatrix_mulVec_sqrt_const hω0]
  have hPz : (normalizedWeightLapMatrix G ω).hermitianRangeProj.mulVec z = 0 := by
    rw [Matrix.hermitianRangeProj_def,
      (Matrix.commute_hermitianPseudoInverse (normalizedWeightLapMatrix G ω)).eq,
      ← Matrix.mulVec_mulVec, hLz, Matrix.mulVec_zero]
  have hQy : (Matrix.vecMulVec q0 q0).mulVec y = 0 := by
    funext v
    have hdot : ∑ j : V, q0 v * q0 j * y j = q0 v * (q0 ⬝ᵥ y) := by
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    rw [Matrix.mulVec, dotProduct]
    simp only [Matrix.vecMulVec_apply]
    rw [hdot, hq0_y, mul_zero, Pi.zero_apply]
  have hQz : (Matrix.vecMulVec q0 q0).mulVec z = z := by
    funext v
    have hdot : ∑ j : V, q0 v * q0 j * z j = q0 v * (c * (q0 ⬝ᵥ q0)) := by
      rw [dotProduct, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [z, Pi.smul_apply, smul_eq_mul]
      ring
    rw [Matrix.mulVec, dotProduct]
    simp only [Matrix.vecMulVec_apply]
    rw [hdot, hq0_norm, mul_one, mul_comm]
    rfl
  rw [hx, Matrix.mulVec_add, hPy, hPz, add_zero, Matrix.mulVec_add, hQy, hQz, zero_add]

private lemma greenMatrix_mul_weightLapMatrix [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 < ω e) :
    let Dinv := Matrix.diagonal (weightedDegreeInvSqrt G ω)
    let Lnorm := normalizedWeightLapMatrix G ω
    let L := weightLapMatrix G (fun i j ↦ ω s(i, j))
    (Dinv * Lnorm.hermitianPseudoInverse * Dinv) * L =
      1 - Matrix.of (fun _ j ↦ (totalEdgeWeightVolume G ω)⁻¹ * edgeWeightDegree G ω j) := by
  intro Dinv Lnorm L
  have hω0 : ∀ e ∈ G.edgeSet, 0 ≤ ω e := fun e he ↦ (hω e he).le
  have hvol_pos : 0 < totalEdgeWeightVolume G ω := totalEdgeWeightVolume_pos hG hω
  let Dsqrt := Matrix.diagonal (fun v ↦ Real.sqrt (edgeWeightDegree G ω v))
  let q0 : V → ℝ := fun v ↦
    (Real.sqrt (totalEdgeWeightVolume G ω))⁻¹ * Real.sqrt (edgeWeightDegree G ω v)
  have hD_inv_sqrt : Dinv * Dsqrt = 1 := diagonal_weightedDegreeInvSqrt_mul_sqrt hG hω
  have hD_sqrt_inv : Dsqrt * Dinv = 1 := diagonal_sqrt_mul_weightedDegreeInvSqrt hG hω
  have hL_eq : L = Dsqrt * Lnorm * Dsqrt := by
    calc L = (Dsqrt * Dinv) * L * (Dinv * Dsqrt) := by
          rw [hD_sqrt_inv, hD_inv_sqrt, Matrix.one_mul, Matrix.mul_one]
      _ = Dsqrt * (Dinv * L * Dinv) * Dsqrt := by simp only [Matrix.mul_assoc]
      _ = Dsqrt * Lnorm * Dsqrt := rfl
  have hproj : Lnorm.hermitianPseudoInverse * Lnorm = 1 - Matrix.vecMulVec q0 q0 := by
    have hr := hermitianRangeProj_normalizedWeightLapMatrix_add hG hω
    rw [Matrix.hermitianRangeProj_def, (Matrix.commute_hermitianPseudoInverse Lnorm).eq] at hr
    exact eq_sub_of_add_eq hr
  have hGmat_L : (Dinv * Lnorm.hermitianPseudoInverse * Dinv) * L =
      1 - Dinv * Matrix.vecMulVec q0 q0 * Dsqrt := by
    calc (Dinv * Lnorm.hermitianPseudoInverse * Dinv) * L
        = (Dinv * Lnorm.hermitianPseudoInverse * Dinv) * (Dsqrt * Lnorm * Dsqrt) := by rw [hL_eq]
      _ = Dinv * Lnorm.hermitianPseudoInverse * (Dinv * Dsqrt) * Lnorm * Dsqrt := by
          simp only [Matrix.mul_assoc]
      _ = Dinv * (Lnorm.hermitianPseudoInverse * Lnorm) * Dsqrt := by
          rw [hD_inv_sqrt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Dinv * (1 - Matrix.vecMulVec q0 q0) * Dsqrt := by rw [hproj]
      _ = Dinv * Dsqrt - Dinv * Matrix.vecMulVec q0 q0 * Dsqrt := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
      _ = 1 - Dinv * Matrix.vecMulVec q0 q0 * Dsqrt := by rw [hD_inv_sqrt]
  rw [hGmat_L]
  congr 1
  ext i j
  simp only [Dinv, Dsqrt, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.vecMulVec_apply, q0,
    Matrix.of_apply]
  have h1 : weightedDegreeInvSqrt G ω i *
      ((Real.sqrt (totalEdgeWeightVolume G ω))⁻¹ * Real.sqrt (edgeWeightDegree G ω i)) =
      (Real.sqrt (totalEdgeWeightVolume G ω))⁻¹ := by
    rw [mul_left_comm, weightedDegreeInvSqrt_mul_sqrt (edgeWeightDegree_pos hG hω i), mul_one]
  have h2 : (Real.sqrt (totalEdgeWeightVolume G ω))⁻¹ *
      ((Real.sqrt (edgeWeightDegree G ω j)) * Real.sqrt (edgeWeightDegree G ω j)) =
      (Real.sqrt (totalEdgeWeightVolume G ω))⁻¹ * edgeWeightDegree G ω j := by
    rw [Real.mul_self_sqrt (edgeWeightDegree_nonneg hω0 j)]
  calc weightedDegreeInvSqrt G ω i *
        (((Real.sqrt (totalEdgeWeightVolume G ω))⁻¹ * Real.sqrt (edgeWeightDegree G ω i)) *
          ((Real.sqrt (totalEdgeWeightVolume G ω))⁻¹ * Real.sqrt (edgeWeightDegree G ω j))) *
        Real.sqrt (edgeWeightDegree G ω j)
      = (weightedDegreeInvSqrt G ω i *
          ((Real.sqrt (totalEdgeWeightVolume G ω))⁻¹ * Real.sqrt (edgeWeightDegree G ω i))) *
        ((Real.sqrt (totalEdgeWeightVolume G ω))⁻¹ *
          (Real.sqrt (edgeWeightDegree G ω j) * Real.sqrt (edgeWeightDegree G ω j))) := by ring
    _ = ((Real.sqrt (totalEdgeWeightVolume G ω))⁻¹ * (Real.sqrt (totalEdgeWeightVolume G ω))⁻¹) *
          edgeWeightDegree G ω j := by rw [h1, h2]; ring
    _ = (totalEdgeWeightVolume G ω)⁻¹ * edgeWeightDegree G ω j := by
        rw [← mul_inv, Real.mul_self_sqrt hvol_pos.le]

private lemma mpEffectiveResistance_eq_entry_greenMatrix [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 < ω e) :
    (∀ u v : V, (weightedResistorNetwork G ω).mpEffectiveResistance u v =
        (Matrix.diagonal (weightedDegreeInvSqrt G ω) *
            (normalizedWeightLapMatrix G ω).hermitianPseudoInverse *
            Matrix.diagonal (weightedDegreeInvSqrt G ω)) u u +
          (Matrix.diagonal (weightedDegreeInvSqrt G ω) *
            (normalizedWeightLapMatrix G ω).hermitianPseudoInverse *
            Matrix.diagonal (weightedDegreeInvSqrt G ω)) v v -
          2 * (Matrix.diagonal (weightedDegreeInvSqrt G ω) *
            (normalizedWeightLapMatrix G ω).hermitianPseudoInverse *
            Matrix.diagonal (weightedDegreeInvSqrt G ω)) u v) ∧
      (Matrix.diagonal (weightedDegreeInvSqrt G ω) *
        (normalizedWeightLapMatrix G ω).hermitianPseudoInverse *
        Matrix.diagonal (weightedDegreeInvSqrt G ω)).mulVec (edgeWeightDegree G ω) = 0 := by
  let Dinv := Matrix.diagonal (weightedDegreeInvSqrt G ω)
  let Gmat := Dinv * (normalizedWeightLapMatrix G ω).hermitianPseudoInverse * Dinv
  let N := weightedResistorNetwork G ω
  have hω0 : ∀ e ∈ G.edgeSet, 0 ≤ ω e := fun e he ↦ (hω e he).le
  have hconn : N.Connected := (connected_weightedResistorNetwork_iff G hω).mpr hG
  let L := weightLapMatrix G (fun i j ↦ ω s(i, j))
  let Lnorm := normalizedWeightLapMatrix G ω
  have hGmat_L := greenMatrix_mul_weightLapMatrix hG hω
  change Gmat * L = 1 - Matrix.of (fun _ j ↦ (totalEdgeWeightVolume G ω)⁻¹ * edgeWeightDegree G ω j)
    at hGmat_L
  have hR_eq : ∀ u v : V,
      N.mpEffectiveResistance u v =
        ElectricalNetwork.unitDemand u v ⬝ᵥ
          Gmat.mulVec (ElectricalNetwork.unitDemand u v) := fun u v ↦ by
    let φ : V → ℝ := N.laplacianMatrix.hermitianPseudoInverse.mulVec
      (ElectricalNetwork.unitDemand u v)
    have hpot := N.isUnitPotential_hermitianPseudoInverse_mulVec (hconn.preconnected u v)
    have hLφ : L.mulVec φ = ElectricalNetwork.unitDemand u v := by
      change (weightLapMatrix G (fun i j ↦ ω s(i, j))).mulVec φ = _
      rw [weightLapMatrix_weightedResistorNetwork_eq_laplacianMatrix hω0,
        N.laplacianMatrix_mulVec_eq_netCurrent]
      exact funext hpot
    have hDQD_const : ∀ i : V,
        ((Matrix.of (fun (_ : V) (j : V) ↦ (totalEdgeWeightVolume G ω)⁻¹ *
          edgeWeightDegree G ω j)).mulVec φ) i =
        ∑ j : V, (totalEdgeWeightVolume G ω)⁻¹ * edgeWeightDegree G ω j * φ j := fun i ↦ by
      rw [Matrix.mulVec, dotProduct]
      simp [Matrix.of_apply]
    have hzero : ElectricalNetwork.unitDemand u v ⬝ᵥ
        ((Matrix.of (fun (_ : V) (j : V) ↦ (totalEdgeWeightVolume G ω)⁻¹ *
          edgeWeightDegree G ω j)).mulVec φ) = 0 := by
      set C : ℝ := ∑ j : V, (totalEdgeWeightVolume G ω)⁻¹ * edgeWeightDegree G ω j * φ j
      have hconst : (Matrix.of (fun (_ : V) (j : V) ↦ (totalEdgeWeightVolume G ω)⁻¹ *
          edgeWeightDegree G ω j)).mulVec φ = fun _ ↦ C := funext hDQD_const
      rw [hconst, dotProduct, ← Finset.sum_mul, ElectricalNetwork.sum_unitDemand, zero_mul]
    calc N.mpEffectiveResistance u v
        = ElectricalNetwork.unitDemand u v ⬝ᵥ φ := rfl
      _ = ElectricalNetwork.unitDemand u v ⬝ᵥ
            (1 - Matrix.of (fun _ j ↦
              (totalEdgeWeightVolume G ω)⁻¹ * edgeWeightDegree G ω j)).mulVec φ := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hzero, sub_zero]
      _ = ElectricalNetwork.unitDemand u v ⬝ᵥ Gmat.mulVec (ElectricalNetwork.unitDemand u v) := by
          rw [← hGmat_L, ← Matrix.mulVec_mulVec, hLφ]
  have hGmat_symm : Gmat.IsSymm := by
    have hLP := Matrix.isHermitian_hermitianPseudoInverse Lnorm
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hLP
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
      hLP, ← Matrix.mul_assoc]
  refine ⟨fun u v ↦ ?_, ?_⟩
  · rw [hR_eq u v, ElectricalNetwork.unitDemand_eq_single_sub_single, Matrix.mulVec_sub,
      dotProduct_sub, sub_dotProduct, sub_dotProduct]
    have hmul : ∀ a b : V,
        (Pi.single a (1 : ℝ) : V → ℝ) ⬝ᵥ Gmat.mulVec (Pi.single b (1 : ℝ)) = Gmat a b :=
      fun a b ↦ by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hsym : Gmat v u = Gmat u v := congrFun (congrFun hGmat_symm.eq u) v
    rw [hmul u u, hmul v u, hmul u v, hmul v v, hsym]
    ring
  · have hD_deg :
        Dinv.mulVec (edgeWeightDegree G ω) = fun v ↦ Real.sqrt (edgeWeightDegree G ω v) := by
      funext v
      rw [Matrix.mulVec_diagonal]
      have hsq : edgeWeightDegree G ω v =
          Real.sqrt (edgeWeightDegree G ω v) * Real.sqrt (edgeWeightDegree G ω v) :=
        (Real.mul_self_sqrt (edgeWeightDegree_nonneg hω0 v)).symm
      conv_lhs => rw [hsq]
      rw [← mul_assoc, weightedDegreeInvSqrt_mul_sqrt (edgeWeightDegree_pos hG hω v), one_mul]
    have hLnorm_pinv : Lnorm.hermitianPseudoInverse.mulVec
        (fun v ↦ Real.sqrt (edgeWeightDegree G ω v)) = 0 := by
      have hker0 := normalizedWeightLapMatrix_mulVec_sqrt_const hω0 1
      simp only [one_mul] at hker0
      calc Lnorm.hermitianPseudoInverse.mulVec (fun v ↦ Real.sqrt (edgeWeightDegree G ω v))
          = (Lnorm.hermitianPseudoInverse * Lnorm * Lnorm.hermitianPseudoInverse).mulVec
              (fun v ↦ Real.sqrt (edgeWeightDegree G ω v)) := by
            rw [Matrix.hermitianPseudoInverse_mul_self_mul]
        _ = (Lnorm.hermitianPseudoInverse * Lnorm.hermitianPseudoInverse * Lnorm).mulVec
              (fun v ↦ Real.sqrt (edgeWeightDegree G ω v)) := by
            rw [Matrix.mul_assoc, (Matrix.commute_hermitianPseudoInverse Lnorm).eq,
              ← Matrix.mul_assoc]
        _ = (Lnorm.hermitianPseudoInverse * Lnorm.hermitianPseudoInverse).mulVec
              (Lnorm.mulVec (fun v ↦ Real.sqrt (edgeWeightDegree G ω v))) := by
            rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hker0, Matrix.mulVec_zero]
    change (Dinv * Lnorm.hermitianPseudoInverse * Dinv).mulVec (edgeWeightDegree G ω) = 0
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hD_deg, hLnorm_pinv, Matrix.mulVec_zero]

/-- **Pseudoinverse trace formula for Kemeny's constant**: on a nontrivial connected finite simple
graph with strictly positive edge weights on `G.edgeSet`,
`κ(G, ω) = tr(𝓛_{G, ω}⁺)`. -/
theorem weightedKemenyConstant_eq_trace_hermitianPseudoInverse [Fintype V] [DecidableEq V]
    [Nontrivial V] [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V}
    (hG : G.Connected) {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 < ω e) :
    weightedKemenyConstant G ω = (normalizedWeightLapMatrix G ω).hermitianPseudoInverse.trace := by
  let N := weightedResistorNetwork G ω
  have hω0 : ∀ e ∈ G.edgeSet, 0 ≤ ω e := fun e he ↦ (hω e he).le
  have hvol_pos : 0 < totalEdgeWeightVolume G ω := totalEdgeWeightVolume_pos hG hω
  set Dinv := Matrix.diagonal (weightedDegreeInvSqrt G ω)
  set Lnorm := normalizedWeightLapMatrix G ω
  set Gmat := Dinv * Lnorm.hermitianPseudoInverse * Dinv
  set π := weightStationaryDist G ω
  obtain ⟨hR_entry, hGmat_deg⟩ := mpEffectiveResistance_eq_entry_greenMatrix hG hω
  change ∀ u v : V, N.mpEffectiveResistance u v = Gmat u u + Gmat v v - 2 * Gmat u v at hR_entry
  change Gmat.mulVec (edgeWeightDegree G ω) = 0 at hGmat_deg
  have hGmat_pi : ∀ u : V, ∑ v : V, Gmat u v * π v = 0 := fun u ↦ by
    dsimp only [π]
    simp_rw [weightStationaryDist_of_nontrivial, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
    have hu := congrFun hGmat_deg u
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hu
    rw [hu, zero_mul]
  have hsum_pi : ∑ v : V, π v = 1 := sum_weightStationaryDist_eq_one hG hω
  have hκ_double : 2 * weightedKemenyConstant G ω =
      totalEdgeWeightVolume G ω *
        ∑ u : V, ∑ v : V, π u * π v * N.mpEffectiveResistance u v := by
    have h1 : weightedKemenyConstant G ω =
        ∑ u : V, ∑ v : V, π u * π v * meanHittingTimeReal G ω u v := by
      have hinner : ∀ u : V, π u * weightedKemenyConstant G ω =
          ∑ v : V, π u * π v * meanHittingTimeReal G ω u v := fun u ↦ by
        rw [weightedKemenyConstant_eq_kemenySum hG hω u, kemenySum_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ ↦ by dsimp only [π]; ring
      calc weightedKemenyConstant G ω
          = (∑ u : V, π u) * weightedKemenyConstant G ω := by rw [hsum_pi, one_mul]
        _ = ∑ u : V, π u * weightedKemenyConstant G ω := Finset.sum_mul _ _ _
        _ = ∑ u : V, ∑ v : V, π u * π v * meanHittingTimeReal G ω u v :=
            Finset.sum_congr rfl fun u _ ↦ hinner u
    have h2 : weightedKemenyConstant G ω =
        ∑ u : V, ∑ v : V, π u * π v * meanHittingTimeReal G ω v u := by
      conv_lhs => rw [h1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    calc 2 * weightedKemenyConstant G ω
        = (∑ u : V, ∑ v : V, π u * π v * meanHittingTimeReal G ω u v) +
            (∑ u : V, ∑ v : V, π u * π v * meanHittingTimeReal G ω v u) := by
          rw [two_mul]; conv_lhs => congr; exact h1; exact h2
      _ = ∑ u : V, ∑ v : V,
            π u * π v * (meanHittingTimeReal G ω u v + meanHittingTimeReal G ω v u) := by
          simp_rw [← Finset.sum_add_distrib, ← mul_add]
      _ = totalEdgeWeightVolume G ω *
            ∑ u : V, ∑ v : V, π u * π v * N.mpEffectiveResistance u v := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [meanHittingTimeReal_add_comm_eq_totalEdgeWeightVolume_mul_mpEffectiveResistance
            hG hω u v]
          ring
  have hR_avg : ∑ u : V, ∑ v : V, π u * π v * N.mpEffectiveResistance u v =
      2 * ∑ u : V, π u * Gmat u u := by
    have hsplit : ∀ u v : V,
        π u * π v * (Gmat u u + Gmat v v - 2 * Gmat u v) =
          (π u * Gmat u u) * π v + π u * (π v * Gmat v v) -
            2 * (π u * (Gmat u v * π v)) := fun _ _ ↦ by ring
    simp_rw [hR_entry, hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : ∑ u : V, ∑ v : V, (π u * Gmat u u) * π v = ∑ u : V, π u * Gmat u u := by
      simp_rw [← Finset.mul_sum, hsum_pi, mul_one]
    have hs2 : ∑ u : V, ∑ v : V, π u * (π v * Gmat v v) = ∑ v : V, π v * Gmat v v := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_pi, one_mul]
    have hs3 : ∑ u : V, ∑ v : V, 2 * (π u * (Gmat u v * π v)) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      simp_rw [← Finset.mul_sum, hGmat_pi, mul_zero]
    rw [hs1, hs2, hs3, sub_zero, two_mul]
  have hdiag_trace : totalEdgeWeightVolume G ω * ∑ u : V, π u * Gmat u u =
      Lnorm.hermitianPseudoInverse.trace := by
    rw [Finset.mul_sum, Matrix.trace]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [π]
    rw [weightStationaryDist_of_nontrivial, Matrix.diag_apply]
    have hvol_cancel : totalEdgeWeightVolume G ω *
        (edgeWeightDegree G ω u / totalEdgeWeightVolume G ω) = edgeWeightDegree G ω u :=
      mul_div_cancel₀ _ hvol_pos.ne'
    have hGmat_uu : Gmat u u = (edgeWeightDegree G ω u)⁻¹ * Lnorm.hermitianPseudoInverse u u := by
      simp only [Gmat, Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal]
      rw [mul_comm _ (Lnorm.hermitianPseudoInverse u u), mul_assoc,
        weightedDegreeInvSqrt_mul_self (edgeWeightDegree_nonneg hω0 u), mul_comm]
    rw [← mul_assoc, hvol_cancel, hGmat_uu, ← mul_assoc,
      mul_inv_cancel₀ (edgeWeightDegree_pos hG hω u).ne', one_mul]
  rw [hR_avg, mul_left_comm, hdiag_trace] at hκ_double
  linarith

/-- **Spectral trace formula for Kemeny's constant**: on a nontrivial connected finite simple graph
with strictly positive edge weights on `G.edgeSet`,
`κ(G, ω) = ∑ i : Fin (|V| - 1), (μ_{i+1})⁻¹`. -/
theorem weightedKemenyConstant_eq_sum_inv_eigenvalues [Fintype V] [DecidableEq V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 < ω e) :
    weightedKemenyConstant G ω =
      ∑ i : Fin (Fintype.card V - 1),
        (normalizedWeightLapEigenvalues G ω
          (Fin.cast (Nat.sub_add_cancel Fintype.card_pos) i.succ))⁻¹ := by
  rw [weightedKemenyConstant_eq_trace_hermitianPseudoInverse hG hω]
  exact PaperLib.Matrix.IsHermitian.trace_hermitianPseudoInverse_eq_sum_inv_succ
    (posSemidef_normalizedWeightLapMatrix fun e he ↦ (hω e he).le)
    (rank_normalizedWeightLapMatrix_of_connected hG hω)

end SpectralTraceFormulas

/-! ### 4. Concrete Evaluations and Hypothesis-Sharpness Witnesses (`prop:kemeny-witnesses`) -/

section Witnesses

/-- Concrete `K_2` (`⊤ : SimpleGraph (Fin 2)`) spectral witness: for any positive single-edge
weight `w = ω s(0, 1) > 0`, `α(K_2, ω) = 1 / 2`, `κ(K_2, ω) = 1 / 2`, `L_{K_2, ω}` has ascending
eigenvalues `0 < 2 * w` whose reciprocal sum equals `(2 / vol) * α = (2 * w)⁻¹`, and
`𝓛_{K_2, ω}` has ascending eigenvalues `0 < 2` whose reciprocal sum equals `κ = 1 / 2`. -/
theorem spectralWitness_k2 {ω : Sym2 (Fin 2) → ℝ} (hω : 0 < ω s(0, 1)) :
    let K2 : SimpleGraph (Fin 2) := ⊤
    let w : ℝ := ω s(0, 1)
    averageHittingTime K2 ω = 1 / 2 ∧
    weightedKemenyConstant K2 ω = 1 / 2 ∧
    weightLapEigenvalues K2 ω 0 = 0 ∧
    weightLapEigenvalues K2 ω 1 = 2 * w ∧
    (∑ i : Fin 1, (weightLapEigenvalues K2 ω i.succ)⁻¹) = (2 * w)⁻¹ ∧
    (2 * w)⁻¹ = ((Fintype.card (Fin 2) : ℝ) / totalEdgeWeightVolume K2 ω) *
      averageHittingTime K2 ω ∧
    normalizedWeightLapEigenvalues K2 ω 0 = 0 ∧
    normalizedWeightLapEigenvalues K2 ω 1 = 2 ∧
    (∑ i : Fin 1, (normalizedWeightLapEigenvalues K2 ω i.succ)⁻¹) = 1 / 2 ∧
    (1 / 2 : ℝ) = weightedKemenyConstant K2 ω := by
  intro K2 w
  have hα : averageHittingTime K2 ω = 1 / 2 := averageHittingTime_top_fin_two hω
  have hκ : weightedKemenyConstant K2 ω = 1 / 2 := weightedKemenyConstant_top_fin_two hω
  have hdeg0 : edgeWeightDegree K2 ω 0 = w := by
    rw [edgeWeightDegree_def, Fin.sum_univ_two]; simp [K2, w]
  have hdeg1 : edgeWeightDegree K2 ω 1 = w := by
    rw [edgeWeightDegree_def, Fin.sum_univ_two]; simp [K2, w, Sym2.eq_swap]
  have hvol : totalEdgeWeightVolume K2 ω = 2 * w := by
    rw [totalEdgeWeightVolume_def, edgeWeightVolume_def, Fin.sum_univ_two, hdeg0, hdeg1, two_mul]
  let L := weightLapMatrix K2 (fun i j ↦ ω s(i, j))
  have hL : ∀ i j : Fin 2, L i j = if i = j then w else -w := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [L, K2, w, weightLapMatrix_def, Fin.sum_univ_two, Sym2.eq_swap]
  have hμL_mono : Monotone (![0, 2 * w] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; linarith
  have hcharL : L.charpoly = ∏ i : Fin 2, (Polynomial.X - Polynomial.C (![0, 2 * w] i)) := by
    rw [Matrix.charpoly, Matrix.det_fin_two, Fin.prod_univ_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), hL]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, map_neg, neg_neg, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_zero, sub_zero, map_mul, Polynomial.C_ofNat]
    ring
  have heigL0 : weightLapEigenvalues K2 ω 0 = 0 := by
    rw [weightLapEigenvalues_def (i := 0)]
    exact PaperLib.Matrix.IsHermitian.ascendingEigenvalues_eq_of_charpoly
      (isHermitian_weightLapMatrix K2 ω) hμL_mono hcharL 0
  have heigL1 : weightLapEigenvalues K2 ω 1 = 2 * w := by
    rw [weightLapEigenvalues_def (i := 1)]
    exact PaperLib.Matrix.IsHermitian.ascendingEigenvalues_eq_of_charpoly
      (isHermitian_weightLapMatrix K2 ω) hμL_mono hcharL 1
  let Lnorm := normalizedWeightLapMatrix K2 ω
  have hsq : (Real.sqrt w)⁻¹ * (Real.sqrt w)⁻¹ = w⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hω.le]
  have hinv_w : (Real.sqrt w)⁻¹ * w * (Real.sqrt w)⁻¹ = 1 := by
    rw [mul_assoc, mul_comm w, ← mul_assoc, hsq, inv_mul_cancel₀ hω.ne']
  have hLnorm : ∀ i j : Fin 2, Lnorm i j = if i = j then 1 else -1 := fun i j ↦ by
    dsimp only [Lnorm]
    rw [normalizedWeightLapMatrix_apply, weightedDegreeInvSqrt_def, weightedDegreeInvSqrt_def]
    have hdi : edgeWeightDegree K2 ω i = w := by fin_cases i <;> assumption
    have hdj : edgeWeightDegree K2 ω j = w := by fin_cases j <;> assumption
    change (Real.sqrt (edgeWeightDegree K2 ω i))⁻¹ * L i j *
        (Real.sqrt (edgeWeightDegree K2 ω j))⁻¹ = _
    rw [hdi, hdj, hL]
    split_ifs <;> simp [hinv_w]
  have hμN_mono : Monotone (![0, (2 : ℝ)] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hcharN : Lnorm.charpoly = ∏ i : Fin 2, (Polynomial.X - Polynomial.C (![0, (2 : ℝ)] i)) := by
    rw [Matrix.charpoly, Matrix.det_fin_two, Fin.prod_univ_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), hLnorm]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, map_one, neg_neg, map_neg,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, sub_zero, Polynomial.C_ofNat]
    ring
  have heigN0 : normalizedWeightLapEigenvalues K2 ω 0 = 0 := by
    rw [normalizedWeightLapEigenvalues_def (i := 0)]
    exact PaperLib.Matrix.IsHermitian.ascendingEigenvalues_eq_of_charpoly
      (isHermitian_normalizedWeightLapMatrix K2 ω) hμN_mono hcharN 0
  have heigN1 : normalizedWeightLapEigenvalues K2 ω 1 = 2 := by
    rw [normalizedWeightLapEigenvalues_def (i := 1)]
    exact PaperLib.Matrix.IsHermitian.ascendingEigenvalues_eq_of_charpoly
      (isHermitian_normalizedWeightLapMatrix K2 ω) hμN_mono hcharN 1
  refine ⟨hα, hκ, heigL0, heigL1, ?_, ?_, heigN0, heigN1, ?_, hκ.symm⟩
  · rw [Fin.sum_univ_one]
    change (weightLapEigenvalues K2 ω 1)⁻¹ = (2 * w)⁻¹
    rw [heigL1]
  · rw [hvol, hα, Fintype.card_fin]
    push_cast
    field_simp [hω.ne']
  · rw [Fin.sum_univ_one]
    change (normalizedWeightLapEigenvalues K2 ω 1)⁻¹ = 1 / 2
    rw [heigN1]
    norm_num

/-- Concrete `P_3` (`pathGraph 3`) spectral witness with unit edge weights: `α(P_3) = 16 / 9`,
`κ(P_3) = 3 / 2`, `L_{P_3}` has ascending eigenvalues `0 < 1 < 3` whose nonzero reciprocals sum
to `4 / 3 = (3 / 4) * α(P_3)`, and `𝓛_{P_3}` has ascending eigenvalues `0 < 1 < 2` whose nonzero
reciprocals sum to `3 / 2 = κ(P_3)`. -/
theorem spectralWitness_p3 :
    let P3 : SimpleGraph (Fin 3) := pathGraph 3
    let ω : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
    averageHittingTime P3 ω = 16 / 9 ∧
    weightedKemenyConstant P3 ω = 3 / 2 ∧
    weightLapEigenvalues P3 ω 0 = 0 ∧
    weightLapEigenvalues P3 ω 1 = 1 ∧
    weightLapEigenvalues P3 ω 2 = 3 ∧
    (∑ i : Fin 2, (weightLapEigenvalues P3 ω i.succ)⁻¹) = 4 / 3 ∧
    (4 / 3 : ℝ) = (3 / 4 : ℝ) * averageHittingTime P3 ω ∧
    normalizedWeightLapEigenvalues P3 ω 0 = 0 ∧
    normalizedWeightLapEigenvalues P3 ω 1 = 1 ∧
    normalizedWeightLapEigenvalues P3 ω 2 = 2 ∧
    (∑ i : Fin 2, (normalizedWeightLapEigenvalues P3 ω i.succ)⁻¹) = 3 / 2 ∧
    (3 / 2 : ℝ) = weightedKemenyConstant P3 ω := by
  intro P3 ω
  have hα : averageHittingTime P3 ω = 16 / 9 := averageHittingTime_pathGraph_three
  have hκ : weightedKemenyConstant P3 ω = 3 / 2 := weightedKemenyConstant_pathGraph_three
  have hP3_adj : ∀ a b : Fin 3, P3.Adj a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  have hdeg0 : edgeWeightDegree P3 ω 0 = 1 := by
    rw [edgeWeightDegree_def, Fin.sum_univ_three]
    simp [ω, hP3_adj]
  have hdeg1 : edgeWeightDegree P3 ω 1 = 2 := by
    rw [edgeWeightDegree_def, Fin.sum_univ_three]
    simp [ω, hP3_adj]; norm_num
  have hdeg2 : edgeWeightDegree P3 ω 2 = 1 := by
    rw [edgeWeightDegree_def, Fin.sum_univ_three]
    simp [ω, hP3_adj]
  let L := weightLapMatrix P3 (fun i j ↦ ω s(i, j))
  have hL : ∀ i j : Fin 3, L i j =
      if i = j then (if i = 1 then 2 else 1)
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -1
      else 0 := fun i j ↦ by
    dsimp only [L]
    rw [weightLapMatrix_def]
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.of_apply, Fin.sum_univ_three]; simp [ω, hP3_adj])
    norm_num
  have hμL_mono : Monotone (![0, (1 : ℝ), 3] : Fin 3 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hcharL : L.charpoly =
      ∏ i : Fin 3, (Polynomial.X - Polynomial.C (![0, (1 : ℝ), 3] i)) := by
    rw [Matrix.charpoly, Matrix.det_fin_three, Fin.prod_univ_three]
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, hL,
      Fin.isValue, ne_eq, not_false_eq_true, one_ne_zero, zero_ne_one, ↓reduceIte,
      Fin.reduceEq, false_and, or_self, or_true, true_or, and_self,
      and_false, map_zero, map_one, map_neg, neg_zero, zero_mul, mul_zero, add_zero, sub_zero,
      Polynomial.C_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    ring
  have heigL0 : weightLapEigenvalues P3 ω 0 = 0 := by
    rw [weightLapEigenvalues_def (i := 0)]
    exact PaperLib.Matrix.IsHermitian.ascendingEigenvalues_eq_of_charpoly
      (isHermitian_weightLapMatrix P3 ω) hμL_mono hcharL 0
  have heigL1 : weightLapEigenvalues P3 ω 1 = 1 := by
    rw [weightLapEigenvalues_def (i := 1)]
    exact PaperLib.Matrix.IsHermitian.ascendingEigenvalues_eq_of_charpoly
      (isHermitian_weightLapMatrix P3 ω) hμL_mono hcharL 1
  have heigL2 : weightLapEigenvalues P3 ω 2 = 3 := by
    rw [weightLapEigenvalues_def (i := 2)]
    exact PaperLib.Matrix.IsHermitian.ascendingEigenvalues_eq_of_charpoly
      (isHermitian_weightLapMatrix P3 ω) hμL_mono hcharL 2
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs_sq : s * s = 2⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have h2s_sq : s * 2 * s = 1 := by
    rw [mul_right_comm, hs_sq]; norm_num
  let Lnorm := normalizedWeightLapMatrix P3 ω
  have hLnorm : ∀ i j : Fin 3, Lnorm i j =
      if i = j then 1
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -s
      else 0 := fun i j ↦ by
    dsimp only [Lnorm]
    rw [normalizedWeightLapMatrix_apply, weightedDegreeInvSqrt_def, weightedDegreeInvSqrt_def]
    change (Real.sqrt (edgeWeightDegree P3 ω i))⁻¹ * L i j *
        (Real.sqrt (edgeWeightDegree P3 ω j))⁻¹ = _
    fin_cases i <;> fin_cases j <;>
      simp [hdeg0, hdeg1, hdeg2, hL, s, h2s_sq]
  have hμN_mono : Monotone (![0, (1 : ℝ), 2] : Fin 3 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hcharN : Lnorm.charpoly =
      ∏ i : Fin 3, (Polynomial.X - Polynomial.C (![0, (1 : ℝ), 2] i)) := by
    rw [Matrix.charpoly, Matrix.det_fin_three, Fin.prod_univ_three]
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, hLnorm,
      Fin.isValue, ne_eq, not_false_eq_true, one_ne_zero, zero_ne_one, ↓reduceIte,
      Fin.reduceEq, false_and, or_self, or_true, true_or, and_self,
      and_false, map_zero, map_one, map_neg, neg_neg, neg_zero, zero_mul, mul_zero, add_zero,
      sub_zero, Polynomial.C_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    ring_nf
    rw [← map_pow, sq, hs_sq]
    have hC2 : Polynomial.C (2⁻¹ : ℝ) * (2 : Polynomial ℝ) = 1 := by
      rw [← Polynomial.C_ofNat 2, ← Polynomial.C_mul]
      norm_num
    rw [mul_assoc Polynomial.X, hC2, mul_one]
    ring
  have heigN0 : normalizedWeightLapEigenvalues P3 ω 0 = 0 := by
    rw [normalizedWeightLapEigenvalues_def (i := 0)]
    exact PaperLib.Matrix.IsHermitian.ascendingEigenvalues_eq_of_charpoly
      (isHermitian_normalizedWeightLapMatrix P3 ω) hμN_mono hcharN 0
  have heigN1 : normalizedWeightLapEigenvalues P3 ω 1 = 1 := by
    rw [normalizedWeightLapEigenvalues_def (i := 1)]
    exact PaperLib.Matrix.IsHermitian.ascendingEigenvalues_eq_of_charpoly
      (isHermitian_normalizedWeightLapMatrix P3 ω) hμN_mono hcharN 1
  have heigN2 : normalizedWeightLapEigenvalues P3 ω 2 = 2 := by
    rw [normalizedWeightLapEigenvalues_def (i := 2)]
    exact PaperLib.Matrix.IsHermitian.ascendingEigenvalues_eq_of_charpoly
      (isHermitian_normalizedWeightLapMatrix P3 ω) hμN_mono hcharN 2
  refine ⟨hα, hκ, heigL0, heigL1, heigL2, ?_, ?_, heigN0, heigN1, heigN2, ?_, hκ.symm⟩
  · rw [Fin.sum_univ_two]
    change (weightLapEigenvalues P3 ω 1)⁻¹ + (weightLapEigenvalues P3 ω 2)⁻¹ = 4 / 3
    rw [heigL1, heigL2]; norm_num
  · rw [hα]; norm_num
  · rw [Fin.sum_univ_two]
    change (normalizedWeightLapEigenvalues P3 ω 1)⁻¹ +
      (normalizedWeightLapEigenvalues P3 ω 2)⁻¹ = 3 / 2
    rw [heigN1, heigN2]; norm_num

/-- Hypothesis-sharpness spectral witnesses: on the disconnected `2`-vertex graph
`⊥ : SimpleGraph (Fin 2)`, `spanningTreeSum = 0`, `totalEdgeWeightVolume = 0`, and both
`L_{⊥, ω}` and `𝓛_{⊥, ω}` have repeated eigenvalue `0` and rank `0`; on the single-vertex
connected graph `K_1 = (⊤ : SimpleGraph (Fin 1))`, `spanningTreeSum = 1`, yet `|V| < 2`,
`totalEdgeWeightVolume = 0`, and both Laplacians have single eigenvalue `0`. -/
theorem spectralWitness_bot_and_k1 (ω2 : Sym2 (Fin 2) → ℝ) (ω1 : Sym2 (Fin 1) → ℝ) :
    let bot2 : SimpleGraph (Fin 2) := ⊥
    let k1 : SimpleGraph (Fin 1) := ⊤
    spanningTreeSum bot2 ω2 = 0 ∧
    totalEdgeWeightVolume bot2 ω2 = 0 ∧
    weightLapEigenvalues bot2 ω2 0 = 0 ∧
    weightLapEigenvalues bot2 ω2 1 = 0 ∧
    (weightLapMatrix bot2 (fun i j ↦ ω2 s(i, j))).rank = 0 ∧
    normalizedWeightLapEigenvalues bot2 ω2 0 = 0 ∧
    normalizedWeightLapEigenvalues bot2 ω2 1 = 0 ∧
    (normalizedWeightLapMatrix bot2 ω2).rank = 0 ∧
    k1.Connected ∧
    spanningTreeSum k1 ω1 = 1 ∧
    totalEdgeWeightVolume k1 ω1 = 0 ∧
    Fintype.card (Fin 1) < 2 ∧
    weightLapEigenvalues k1 ω1 0 = 0 ∧
    normalizedWeightLapEigenvalues k1 ω1 0 = 0 := by
  intro bot2 k1
  have hbot_L0 : weightLapMatrix bot2 (fun i j ↦ ω2 s(i, j)) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bot2, weightLapMatrix_def]
  have hbot_N0 : normalizedWeightLapMatrix bot2 ω2 = 0 :=
    normalizedWeightLapMatrix_bot ω2
  have hbot_eigL : ∀ i : Fin 2, weightLapEigenvalues bot2 ω2 i = 0 := fun i ↦ by
    have hchar : (weightLapMatrix bot2 (fun a b ↦ ω2 s(a, b))).charpoly =
        ∏ j : Fin 2, (Polynomial.X - Polynomial.C (0 : ℝ)) := by
      rw [hbot_L0, Matrix.charpoly_zero, Fintype.card_fin, Fin.prod_univ_two, map_zero, sub_zero,
        sq]
    change PaperLib.Matrix.IsHermitian.ascendingEigenvalues
      (isHermitian_weightLapMatrix bot2 ω2) i = 0
    exact PaperLib.Matrix.IsHermitian.ascendingEigenvalues_eq_of_charpoly
      (isHermitian_weightLapMatrix bot2 ω2) monotone_const hchar i
  have hbot_eigN : ∀ i : Fin 2, normalizedWeightLapEigenvalues bot2 ω2 i = 0 := fun i ↦ by
    have hchar : (normalizedWeightLapMatrix bot2 ω2).charpoly =
        ∏ j : Fin 2, (Polynomial.X - Polynomial.C (0 : ℝ)) := by
      rw [hbot_N0, Matrix.charpoly_zero, Fintype.card_fin, Fin.prod_univ_two, map_zero, sub_zero,
        sq]
    change PaperLib.Matrix.IsHermitian.ascendingEigenvalues
      (isHermitian_normalizedWeightLapMatrix bot2 ω2) i = 0
    exact PaperLib.Matrix.IsHermitian.ascendingEigenvalues_eq_of_charpoly
      (isHermitian_normalizedWeightLapMatrix bot2 ω2) monotone_const hchar i
  have hk1_tree : k1.IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨connected_top, ?_⟩
    have hedg : k1.edgeSet = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ a b => rw [Subsingleton.elim a b]; simp [k1]
    simp [hedg]
  have hk1_τ : spanningTreeSum k1 ω1 = 1 := by
    rw [spanningTreeSum_isTree hk1_tree ω1, subgraphWeight_def]
    have hedg : k1.edgeSet.toFinset = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ a b => rw [Subsingleton.elim a b]; simp [k1]
    rw [hedg, Finset.prod_empty]
  have hk1_L0 : weightLapMatrix k1 (fun i j ↦ ω1 s(i, j)) = 0 := by
    ext i j
    fin_cases i; fin_cases j
    simp [k1]
  have hk1_N0 : normalizedWeightLapMatrix k1 ω1 = 0 := by
    ext i j
    rw [Subsingleton.elim i j, normalizedWeightLapMatrix_apply, hk1_L0]
    simp
  have hk1_eigL : weightLapEigenvalues k1 ω1 0 = 0 := by
    have hchar : (weightLapMatrix k1 (fun a b ↦ ω1 s(a, b))).charpoly =
        ∏ j : Fin 1, (Polynomial.X - Polynomial.C (0 : ℝ)) := by
      rw [hk1_L0, Matrix.charpoly_zero, Fintype.card_fin, Fin.prod_univ_one, map_zero, sub_zero,
        pow_one]
    rw [weightLapEigenvalues_def (i := 0)]
    exact PaperLib.Matrix.IsHermitian.ascendingEigenvalues_eq_of_charpoly
      (isHermitian_weightLapMatrix k1 ω1) monotone_const hchar 0
  have hk1_eigN : normalizedWeightLapEigenvalues k1 ω1 0 = 0 := by
    have hchar : (normalizedWeightLapMatrix k1 ω1).charpoly =
        ∏ j : Fin 1, (Polynomial.X - Polynomial.C (0 : ℝ)) := by
      rw [hk1_N0, Matrix.charpoly_zero, Fintype.card_fin, Fin.prod_univ_one, map_zero, sub_zero,
        pow_one]
    rw [normalizedWeightLapEigenvalues_def (i := 0)]
    exact PaperLib.Matrix.IsHermitian.ascendingEigenvalues_eq_of_charpoly
      (isHermitian_normalizedWeightLapMatrix k1 ω1) monotone_const hchar 0
  have hbot_τ : spanningTreeSum bot2 ω2 = 0 :=
    spanningTreeSum_eq_zero_of_not_connected not_connected_bot ω2
  have hbot_vol : totalEdgeWeightVolume bot2 ω2 = 0 := by
    rw [totalEdgeWeightVolume_def, edgeWeightVolume_def]; simp [bot2, edgeWeightDegree_def]
  have hk1_vol : totalEdgeWeightVolume k1 ω1 = 0 := by
    rw [totalEdgeWeightVolume_def, edgeWeightVolume_def, Fin.sum_univ_one, edgeWeightDegree_def,
      Fin.sum_univ_one]
    simp [k1]
  refine ⟨hbot_τ, hbot_vol, hbot_eigL 0, hbot_eigL 1,
    ?_, hbot_eigN 0, hbot_eigN 1, ?_, connected_top, hk1_τ, hk1_vol,
    by simp, hk1_eigL, hk1_eigN⟩
  · rw [hbot_L0, Matrix.rank_zero]
  · rw [hbot_N0, Matrix.rank_zero]

end Witnesses

end PaperLib.SimpleGraph

end
