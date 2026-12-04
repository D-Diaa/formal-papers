module

public import PaperLib.Optimization.LinearProgramming.BoxQuadratic.Relaxations

import PaperLib.Optimization.Conic.SymmFrobenius

/-!
# Covariance Perturbations and Pointwise Exactness for RLT and SDP-RLT

This module develops covariance-perturbation decompositions and pointwise exactness
characterizations for the Reformulation–Linearization Technique (`RLT`) and Semidefinite–RLT
(`SDP-RLT`) convex underestimators of box-constrained quadratic programs over an index type `ι`:

1. **Covariance perturbation sets**: `PaperLib.Optimization.rltCovSet` ($\mathcal{M}_R$) and
   `PaperLib.Optimization.sdpRltCovSet` ($\mathcal{M}_{RS}$), fiber decompositions
   `PaperLib.Optimization.mem_rltSlice_iff_exists_rltCovSet` and
   `PaperLib.Optimization.mem_sdpRltSlice_iff_exists_sdpRltCovSet`, off-interior rank-one rigidity
   `PaperLib.Optimization.rltFeasibleSet_apply_eq_mul_of_notMem_interior`, and vertex singleton
   collapse `PaperLib.Optimization.rltSlice_eq_singleton_of_mem_unitBoxVertices` and
   `PaperLib.Optimization.sdpRltSlice_eq_singleton_of_mem_unitBoxVertices`.
2. **Underestimator decompositions and pointwise exactness**:
   `PaperLib.Optimization.rltUnderest_eq_add_cov` and
   `PaperLib.Optimization.sdpRltUnderest_eq_add_cov`, exactness equivalences
   `PaperLib.Optimization.rltUnderest_eq_boxQuadObj_iff`
   ($x \in V \vee Q_{\mathbb{B}\mathbb{B}} = 0$) and
   `PaperLib.Optimization.sdpRltUnderest_eq_boxQuadObj_iff`
   and local-minimizer corollaries
   `PaperLib.Optimization.sdpRltUnderest_eq_boxQuadObj_of_posSemidef` and
   `PaperLib.Optimization.sdpRltUnderest_eq_boxQuadObj_of_isLocalMinOn`.

## Main definitions

- `PaperLib.Optimization.rltCovSet`, `PaperLib.Optimization.sdpRltCovSet`.

## Main results

- `PaperLib.Optimization.zero_mem_rltCovSet`, `PaperLib.Optimization.zero_mem_sdpRltCovSet`,
  `PaperLib.Optimization.mem_rltSlice_iff_exists_rltCovSet`,
  `PaperLib.Optimization.mem_sdpRltSlice_iff_exists_sdpRltCovSet`,
  `PaperLib.Optimization.rltFeasibleSet_apply_eq_mul_of_notMem_interior`,
  `PaperLib.Optimization.rltSlice_eq_singleton_of_mem_unitBoxVertices`,
  `PaperLib.Optimization.sdpRltSlice_eq_singleton_of_mem_unitBoxVertices`.
- `PaperLib.Optimization.rltUnderest_eq_add_cov`,
  `PaperLib.Optimization.sdpRltUnderest_eq_add_cov`,
  `PaperLib.Optimization.rltUnderest_eq_boxQuadObj_iff`,
  `PaperLib.Optimization.sdpRltUnderest_eq_boxQuadObj_iff`,
  `PaperLib.Optimization.sdpRltUnderest_eq_boxQuadObj_of_posSemidef`,
  `PaperLib.Optimization.sdpRltUnderest_eq_boxQuadObj_of_isLocalMinOn`.

## References

- K. M. Anstreicher, *Semidefinite programming versus the reformulation-linearization technique
  for nonconvex quadratically constrained quadratic programming*, J. Global Optim. (2009),
  DOI: 10.1007/s10898-008-9372-0.
- S. Burer and A. N. Letchford, *On nonconvex quadratic programming with box constraints*,
  SIAM J. Optim. (2009), DOI: 10.1137/080729529.
- H. D. Sherali and W. P. Adams, *A Reformulation-Linearization Technique for Solving Discrete and
  Continuous Nonconvex Problems*, Springer (1999), DOI: 10.1007/978-1-4757-4388-3.
- H. Wolkowicz, R. Saigal, and L. Vandenberghe, *Handbook of Semidefinite Programming*,
  Springer (2000), DOI: 10.1007/978-1-4615-4381-7.
-/

public section

open Matrix Set
open scoped BigOperators

namespace PaperLib.Optimization

/-! ### Covariance Perturbation Sets and Point-Exactness Characterizations -/

section CovarianceAndExactness

variable {ι : Type*}

/-- RLT covariance perturbation set $\mathcal{M}_R(x)$ of symmetric matrices `M` satisfying the
shifted McCormick bounds on `𝔹(x) × 𝔹(x)` and vanishing off `𝔹(x) × 𝔹(x)`. -/
@[expose] def rltCovSet (x : ι → ℝ) : Set (Matrix ι ι ℝ) :=
  {M | M.IsSymm ∧
    (∀ i ∈ boxInteriorIdx x, ∀ j ∈ boxInteriorIdx x,
      max (-(x i * x j)) (x i + x j - 1 - x i * x j) ≤ M i j ∧
      M i j ≤ min (x i - x i * x j) (x j - x i * x j)) ∧
    (∀ i j, (i ∉ boxInteriorIdx x ∨ j ∉ boxInteriorIdx x) → M i j = 0)}

/-- SDP-RLT covariance perturbation set $\mathcal{M}_{RS}(x) = \{M \in \mathcal{M}_R(x) :
M \succeq 0\}$. -/
@[expose] def sdpRltCovSet (x : ι → ℝ) : Set (Matrix ι ι ℝ) :=
  {M | M ∈ rltCovSet x ∧ M.PosSemidef}

/-- Definitional equality for `PaperLib.Optimization.rltCovSet`. -/
lemma rltCovSet_def (x : ι → ℝ) :
    rltCovSet x = {M : Matrix ι ι ℝ | M.IsSymm ∧
      (∀ i ∈ boxInteriorIdx x, ∀ j ∈ boxInteriorIdx x,
        max (-(x i * x j)) (x i + x j - 1 - x i * x j) ≤ M i j ∧
        M i j ≤ min (x i - x i * x j) (x j - x i * x j)) ∧
      (∀ i j, (i ∉ boxInteriorIdx x ∨ j ∉ boxInteriorIdx x) → M i j = 0)} := rfl

/-- Definitional equality for `PaperLib.Optimization.sdpRltCovSet`. -/
lemma sdpRltCovSet_def (x : ι → ℝ) :
    sdpRltCovSet x = {M : Matrix ι ι ℝ | M ∈ rltCovSet x ∧ M.PosSemidef} := rfl

/-- Membership in `PaperLib.Optimization.rltCovSet x`. -/
@[grind =] lemma mem_rltCovSet_iff {x : ι → ℝ} {M : Matrix ι ι ℝ} :
    M ∈ rltCovSet x ↔
      M.IsSymm ∧
      (∀ i ∈ boxInteriorIdx x, ∀ j ∈ boxInteriorIdx x,
        max (-(x i * x j)) (x i + x j - 1 - x i * x j) ≤ M i j ∧
        M i j ≤ min (x i - x i * x j) (x j - x i * x j)) ∧
      (∀ i j, (i ∉ boxInteriorIdx x ∨ j ∉ boxInteriorIdx x) → M i j = 0) := .rfl

/-- Membership in `PaperLib.Optimization.sdpRltCovSet x`. -/
@[grind =] lemma mem_sdpRltCovSet_iff {x : ι → ℝ} {M : Matrix ι ι ℝ} :
    M ∈ sdpRltCovSet x ↔ M ∈ rltCovSet x ∧ M.PosSemidef := .rfl

/-- The zero matrix belongs to `PaperLib.Optimization.sdpRltCovSet x` for any
`x ∈ PaperLib.Optimization.unitHypercube ι`. -/
theorem zero_mem_sdpRltCovSet {x : ι → ℝ} (hx : x ∈ unitHypercube ι) :
    (0 : Matrix ι ι ℝ) ∈ sdpRltCovSet x := by
  refine ⟨⟨Matrix.isSymm_zero, fun i _ j _ ↦ ?_, fun _ _ _ ↦ rfl⟩, Matrix.PosSemidef.zero⟩
  obtain ⟨hi0, hi1⟩ := hx i
  obtain ⟨hj0, hj1⟩ := hx j
  simp only [Matrix.zero_apply]
  exact ⟨max_le (by nlinarith) (by nlinarith [sub_nonneg.mpr hi1, sub_nonneg.mpr hj1]),
    le_min (by nlinarith [sub_nonneg.mpr hj1]) (by nlinarith [sub_nonneg.mpr hi1])⟩

/-- The zero matrix belongs to `PaperLib.Optimization.rltCovSet x` for any
`x ∈ PaperLib.Optimization.unitHypercube ι`. -/
theorem zero_mem_rltCovSet {x : ι → ℝ} (hx : x ∈ unitHypercube ι) :
    (0 : Matrix ι ι ℝ) ∈ rltCovSet x :=
  (zero_mem_sdpRltCovSet hx).1

private lemma mccormick_shifted_eq_zero_of_notMem_interior {x : ι → ℝ} (hx : x ∈ unitHypercube ι)
    {i j : ι} (hij : i ∉ boxInteriorIdx x ∨ j ∉ boxInteriorIdx x) :
    max (-(x i * x j)) (x i + x j - 1 - x i * x j) = 0 ∧
      min (x i - x i * x j) (x j - x i * x j) = 0 := by
  have h1 : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → (a = 0 ∨ a = 1) →
      max (-(a * b)) (a + b - 1 - a * b) = 0 ∧ min (a - a * b) (b - a * b) = 0 := by
    rintro a b _ _ hb0 hb1 (rfl | rfl)
    · simp only [zero_mul, neg_zero, zero_add, sub_zero]
      exact ⟨max_eq_left (by linarith), min_eq_left hb0⟩
    · simp only [one_mul, sub_self]
      exact ⟨by rw [show 1 + b - 1 - b = 0 by ring]; exact max_eq_right (neg_nonpos.mpr hb0),
        min_eq_right (by linarith)⟩
  rcases hij with hi | hj
  · rcases mem_boxLowerActive_or_boxInteriorIdx_or_boxUpperActive hx i with hiL | hiB | hiU
    · exact h1 (x i) (x j) (hx i).1 (hx i).2 (hx j).1 (hx j).2 (Or.inl hiL)
    · exact absurd hiB hi
    · exact h1 (x i) (x j) (hx i).1 (hx i).2 (hx j).1 (hx j).2 (Or.inr hiU)
  · rcases mem_boxLowerActive_or_boxInteriorIdx_or_boxUpperActive hx j with hjL | hjB | hjU
    · have := h1 (x j) (x i) (hx j).1 (hx j).2 (hx i).1 (hx i).2 (Or.inl hjL)
      simpa only [mul_comm (x j) (x i), add_comm (x j) (x i), min_comm] using this
    · exact absurd hjB hj
    · have := h1 (x j) (x i) (hx j).1 (hx j).2 (hx i).1 (hx i).2 (Or.inr hjU)
      simpa only [mul_comm (x j) (x i), add_comm (x j) (x i), min_comm] using this

private lemma mem_rltCov_entry_iff (a b m : ℝ) :
    max (-(a * b)) (a + b - 1 - a * b) ≤ m - a * b ∧
      m - a * b ≤ min (a - a * b) (b - a * b) ↔
      max (a + b - 1) 0 ≤ m ∧ m ≤ min a b := by
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩
  · exact max_le (by linarith [le_max_right (-(a * b)) (a + b - 1 - a * b)])
      (by linarith [le_max_left (-(a * b)) (a + b - 1 - a * b)])
  · exact le_min (by linarith [h2.trans (min_le_left (a - a * b) (b - a * b))])
      (by linarith [h2.trans (min_le_right (a - a * b) (b - a * b))])
  · exact max_le (by linarith [le_max_right (a + b - 1) 0])
      (by linarith [le_max_left (a + b - 1) 0])
  · exact le_min (by linarith [h2.trans (min_le_left a b)])
      (by linarith [h2.trans (min_le_right a b)])

/-- **Covariance decomposition of RLT fibers**: for `x ∈ unitHypercube ι`,
`(x, X) ∈ rltSlice x` iff `X = x xᵀ + M` for some `M ∈ rltCovSet x`. -/
theorem mem_rltSlice_iff_exists_rltCovSet {x : ι → ℝ} (hx : x ∈ unitHypercube ι)
    {X : Matrix ι ι ℝ} :
    (x, X) ∈ rltSlice x ↔ ∃ M ∈ rltCovSet x, X = Matrix.vecMulVec x x + M := by
  have hxx_symm : (Matrix.vecMulVec x x).IsSymm := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  refine ⟨fun ⟨⟨_, hsymm, hb⟩, _⟩ ↦ ⟨X - Matrix.vecMulVec x x, ?_, by abel⟩, ?_⟩
  · refine ⟨hsymm.sub hxx_symm, fun i _ j _ ↦ ?_, fun i j hij ↦ ?_⟩
    · exact (mem_rltCov_entry_iff (x i) (x j) (X i j)).mpr (hb i j)
    · obtain ⟨hlo0, hhi0⟩ := mccormick_shifted_eq_zero_of_notMem_interior hx hij
      obtain ⟨hlo, hhi⟩ := (mem_rltCov_entry_iff (x i) (x j) (X i j)).mpr (hb i j)
      simpa only [Matrix.sub_apply, Matrix.vecMulVec_apply] using le_antisymm (hhi.trans_eq hhi0)
        (hlo0.symm.trans_le hlo)
  · rintro ⟨M, ⟨hMsymm, hMb, hMz⟩, rfl⟩
    refine ⟨⟨hx, hxx_symm.add hMsymm, fun i j ↦ ?_⟩, rfl⟩
    refine (mem_rltCov_entry_iff (x i) (x j) ((Matrix.vecMulVec x x + M) i j)).mp ?_
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, add_sub_cancel_left]
    by_cases hij : i ∈ boxInteriorIdx x ∧ j ∈ boxInteriorIdx x
    · exact hMb i hij.1 j hij.2
    · rw [not_and_or] at hij
      obtain ⟨hlo0, hhi0⟩ := mccormick_shifted_eq_zero_of_notMem_interior hx hij
      rw [hMz i j hij, hlo0, hhi0]
      exact ⟨le_rfl, le_rfl⟩

/-- **Covariance decomposition of SDP-RLT fibers**: for `x ∈ unitHypercube ι`,
`(x, X) ∈ sdpRltSlice x` iff `X = x xᵀ + M` for some `M ∈ sdpRltCovSet x`. -/
theorem mem_sdpRltSlice_iff_exists_sdpRltCovSet {x : ι → ℝ} (hx : x ∈ unitHypercube ι)
    {X : Matrix ι ι ℝ} :
    (x, X) ∈ sdpRltSlice x ↔ ∃ M ∈ sdpRltCovSet x, X = Matrix.vecMulVec x x + M := by
  refine ⟨fun ⟨⟨hrlt, hpsd⟩, _⟩ ↦ ?_, ?_⟩
  · obtain ⟨M, hMr, hXeq⟩ := (mem_rltSlice_iff_exists_rltCovSet hx).mp ⟨hrlt, rfl⟩
    refine ⟨M, ⟨hMr, ?_⟩, hXeq⟩
    rw [hXeq, add_sub_cancel_left] at hpsd
    exact hpsd
  · rintro ⟨M, ⟨hMr, hpsd⟩, rfl⟩
    have hr := (mem_rltSlice_iff_exists_rltCovSet hx).mpr ⟨M, hMr, rfl⟩
    exact ⟨⟨hr.1, by simpa only [add_sub_cancel_left] using hpsd⟩, rfl⟩

/-- Fixed off-interior entries: if `(x, X) ∈ rltFeasibleSet ι` and `i ∉ 𝔹(x)` or `j ∉ 𝔹(x)`,
then `X i j = x i * x j`. -/
theorem rltFeasibleSet_apply_eq_mul_of_notMem_interior {x : ι → ℝ} {X : Matrix ι ι ℝ}
    (hp : (x, X) ∈ rltFeasibleSet ι) {i j : ι}
    (hij : i ∉ boxInteriorIdx x ∨ j ∉ boxInteriorIdx x) :
    X i j = x i * x j := by
  obtain ⟨M, ⟨_, _, hMz⟩, hXeq⟩ := (mem_rltSlice_iff_exists_rltCovSet hp.1).mp ⟨hp, rfl⟩
  rw [hXeq]
  simp [Matrix.vecMulVec_apply, hMz i j hij]

/-- Vertex fiber collapse (RLT): for any vertex `v ∈ unitBoxVertices ι`,
`rltSlice v = {(v, v vᵀ)}`. -/
theorem rltSlice_eq_singleton_of_mem_unitBoxVertices {v : ι → ℝ} (hv : v ∈ unitBoxVertices ι) :
    rltSlice v = {(v, Matrix.vecMulVec v v)} := by
  have hvbox := unitBoxVertices_subset_unitHypercube ι hv
  have hemp := (mem_unitBoxVertices_iff_boxInteriorIdx_eq_empty hvbox).mp hv
  ext ⟨y, X⟩
  simp only [mem_singleton_iff, Prod.ext_iff]
  refine ⟨fun ⟨hp, hy⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, hX⟩ ↦ ?_⟩
  · subst hy
    ext i j
    rw [rltFeasibleSet_apply_eq_mul_of_notMem_interior hp (Or.inl (by simp [hemp])),
      Matrix.vecMulVec_apply]
  · rw [hy, hX]
    exact vecMulVec_mem_rltSlice hvbox

/-- Vertex fiber collapse (SDP-RLT): for any vertex `v ∈ unitBoxVertices ι`,
`sdpRltSlice v = {(v, v vᵀ)}`. -/
theorem sdpRltSlice_eq_singleton_of_mem_unitBoxVertices {v : ι → ℝ} (hv : v ∈ unitBoxVertices ι) :
    sdpRltSlice v = {(v, Matrix.vecMulVec v v)} :=
  Subset.antisymm ((sdpRltSlice_subset_rltSlice v).trans
    (rltSlice_eq_singleton_of_mem_unitBoxVertices hv).subset)
    (Set.singleton_subset_iff.mpr
      (vecMulVec_mem_sdpRltSlice (unitBoxVertices_subset_unitHypercube ι hv)))

private lemma isCompact_rltCovSet (x : ι → ℝ) :
    IsCompact (rltCovSet x) := by
  classical
  let boxMat : Set (Matrix ι ι ℝ) := {M : Matrix ι ι ℝ | ∀ i j, -1 ≤ M i j ∧ M i j ≤ 1}
  have hsub : rltCovSet x ⊆ boxMat := by
    intro M ⟨_, hMb, hMz⟩ i j
    by_cases hij : i ∈ boxInteriorIdx x ∧ j ∈ boxInteriorIdx x
    · rcases hij with ⟨hiB, hjB⟩
      exact ⟨(by nlinarith [hiB.1, hiB.2, hjB.1, hjB.2] : (-1 : ℝ) ≤ -(x i * x j)).trans
          ((le_max_left _ _).trans (hMb i hiB j hjB).1),
        (hMb i hiB j hjB).2.trans
          ((min_le_left _ _).trans (by nlinarith [hiB.1, hiB.2, hjB.1, hjB.2]))⟩
    · rw [not_and_or] at hij; rw [hMz i j hij]; norm_num
  have hbox_eq : boxMat =
      Set.univ.pi (fun _ : ι ↦ Set.univ.pi (fun _ : ι ↦ Set.Icc (-1 : ℝ) 1)) :=
    Set.ext fun M ↦ ⟨fun h i _ j _ ↦ h i j, fun h i j ↦ h i trivial j trivial⟩
  have hcont : ∀ a b : ι, Continuous fun M : Matrix ι ι ℝ ↦ M a b :=
    fun a b ↦ (continuous_apply b).comp (continuous_apply a)
  have hclosed : IsClosed (rltCovSet x) := by
    rw [show rltCovSet x =
        (⋂ (i : ι) (j : ι), {M : Matrix ι ι ℝ | M i j = M j i}) ∩
        (⋂ (i : boxInteriorIdx x) (j : boxInteriorIdx x),
          {M : Matrix ι ι ℝ |
            max (-(x i.1 * x j.1)) (x i.1 + x j.1 - 1 - x i.1 * x j.1) ≤ M i.1 j.1 ∧
            M i.1 j.1 ≤ min (x i.1 - x i.1 * x j.1) (x j.1 - x i.1 * x j.1)}) ∩
        (⋂ (i : ι) (j : ι), {M : Matrix ι ι ℝ |
          (i ∉ boxInteriorIdx x ∨ j ∉ boxInteriorIdx x) → M i j = 0}) by
      ext M
      simp only [mem_rltCovSet_iff, mem_inter_iff, mem_iInter, Set.mem_ofPred_eq, Subtype.forall]
      exact ⟨fun ⟨hs, hb, hz⟩ ↦ ⟨⟨fun i j ↦ hs.apply j i, hb⟩, hz⟩,
        fun ⟨⟨hs, hb⟩, hz⟩ ↦ ⟨Matrix.ext fun i j ↦ hs j i, hb, hz⟩⟩]
    refine ((isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_eq (hcont i j) (hcont j i)).inter
      (isClosed_iInter fun i : boxInteriorIdx x ↦ isClosed_iInter fun j : boxInteriorIdx x ↦
        (isClosed_le continuous_const (hcont i.1 j.1)).inter
          (isClosed_le (hcont i.1 j.1) continuous_const))).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_)
    by_cases hij : i ∉ boxInteriorIdx x ∨ j ∉ boxInteriorIdx x
    · have hs : {M : Matrix ι ι ℝ | (i ∉ boxInteriorIdx x ∨ j ∉ boxInteriorIdx x) → M i j = 0} =
          {M : Matrix ι ι ℝ | M i j = 0} :=
        Set.ext fun M ↦ ⟨fun h ↦ h hij, fun h _ ↦ h⟩
      exact hs ▸ isClosed_eq (hcont i j) continuous_const
    · have hs : {M : Matrix ι ι ℝ | (i ∉ boxInteriorIdx x ∨ j ∉ boxInteriorIdx x) → M i j = 0} =
          Set.univ :=
        Set.ext fun M ↦ ⟨fun _ ↦ trivial, fun _ h ↦ absurd h hij⟩
      exact hs ▸ isClosed_univ
  exact (hbox_eq ▸ isCompact_univ_pi fun _ ↦
    isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

private lemma isCompact_sdpRltCovSet (x : ι → ℝ) :
    IsCompact (sdpRltCovSet x) :=
  (isCompact_rltCovSet x).inter_right isClosed_setOfPred_posSemidef

end CovarianceAndExactness

section FiniteCov

variable {ι : Type*} [Fintype ι]

private lemma trace_transpose_mul_cov_eq_submatrix {x : ι → ℝ} {Q M : Matrix ι ι ℝ}
    (hM : M ∈ rltCovSet x) [Fintype (boxInteriorIdx x)] :
    (Qᵀ * M).trace =
      ((Q.submatrix (Subtype.val : boxInteriorIdx x → ι) (Subtype.val : boxInteriorIdx x → ι))ᵀ *
        (M.submatrix (Subtype.val : boxInteriorIdx x → ι)
          (Subtype.val : boxInteriorIdx x → ι))).trace := by
  classical
  let s : Finset ι := Finset.univ.image (Subtype.val : boxInteriorIdx x → ι)
  have hs_mem : ∀ k : ι, k ∈ s ↔ k ∈ boxInteriorIdx x := fun k ↦ by
    simp only [s, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, exists_prop,
      exists_eq_right]
  have hsplit : ∀ f : ι → ℝ, (∑ k : ι, f k) =
      (∑ k : boxInteriorIdx x, f k.1) + ∑ k ∈ Finset.univ \ s, f k := fun f ↦ by
    rw [← Finset.sum_sdiff (Finset.subset_univ s), add_comm,
      Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply]
  have hz₁ : (∑ i ∈ Finset.univ \ s, ∑ j : ι, Q j i * M j i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [hM.2.2 j i (Or.inr ((hs_mem i).not.mp (Finset.mem_sdiff.mp hi).2)), mul_zero]
  rw [hsplit, hz₁, add_zero]
  refine Fintype.sum_congr _ _ fun i ↦ ?_
  have hz₂ : (∑ j ∈ Finset.univ \ s, Q j i.1 * M j i.1) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [hM.2.2 j i.1 (Or.inl ((hs_mem j).not.mp (Finset.mem_sdiff.mp hj).2)), mul_zero]
  rw [hsplit (fun j ↦ Q j i.1 * M j i.1), hz₂, add_zero]

private lemma continuous_trace_transpose_mul (Q : Matrix ι ι ℝ) :
    Continuous (fun M : Matrix ι ι ℝ ↦ (Qᵀ * M).trace) :=
  continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    continuous_const.mul ((continuous_apply i).comp (continuous_apply j))

private lemma underest_eq_add_cov_aux
    (Q : Matrix ι ι ℝ) (c : ι → ℝ) {x : ι → ℝ}
    (S : Set ((ι → ℝ) × Matrix ι ι ℝ)) (Mset : Set (Matrix ι ι ℝ))
    (hM_compact : IsCompact Mset) (hM_zero : (0 : Matrix ι ι ℝ) ∈ Mset)
    (hslice_iff : ∀ X : Matrix ι ι ℝ, (x, X) ∈ S ↔ ∃ M ∈ Mset, X = Matrix.vecMulVec x x + M)
    (hslice_fst : ∀ p ∈ S, p.1 = x) :
    sInf ((fun p : (ι → ℝ) × Matrix ι ι ℝ ↦ liftedQuadObj Q c p.1 p.2) '' S) =
      boxQuadObj Q c x +
        (1 / 2 : ℝ) * sInf ((fun M : Matrix ι ι ℝ ↦ (Qᵀ * M).trace) '' Mset) := by
  have himg : (fun p : (ι → ℝ) × Matrix ι ι ℝ ↦ liftedQuadObj Q c p.1 p.2) '' S =
      (fun t : ℝ ↦ boxQuadObj Q c x + (1 / 2 : ℝ) * t) ''
        ((fun M : Matrix ι ι ℝ ↦ (Qᵀ * M).trace) '' Mset) := by
    ext r
    simp only [Set.mem_image, Prod.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, X, hp, rfl⟩
      have hy : y = x := hslice_fst (y, X) hp
      subst hy
      obtain ⟨M, hM, hXeq⟩ := (hslice_iff X).mp hp
      refine ⟨(Qᵀ * M).trace, ⟨M, hM, rfl⟩, ?_⟩
      rw [hXeq, liftedQuadObj_def, Matrix.mul_add, Matrix.trace_add, mul_add,
        add_right_comm _ ((1 / 2 : ℝ) * (Qᵀ * M).trace), ← liftedQuadObj_def,
        liftedQuadObj_vecMulVec_self]
    · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
      refine ⟨x, Matrix.vecMulVec x x + M, (hslice_iff _).mpr ⟨M, hM, rfl⟩, ?_⟩
      rw [liftedQuadObj_def, Matrix.mul_add, Matrix.trace_add, mul_add,
        add_right_comm _ ((1 / 2 : ℝ) * (Qᵀ * M).trace), ← liftedQuadObj_def,
        liftedQuadObj_vecMulVec_self]
  have hne : ((fun M : Matrix ι ι ℝ ↦ (Qᵀ * M).trace) '' Mset).Nonempty :=
    ⟨_, ⟨0, hM_zero, rfl⟩⟩
  have hbdd : BddBelow ((fun M : Matrix ι ι ℝ ↦ (Qᵀ * M).trace) '' Mset) :=
    (hM_compact.image (continuous_trace_transpose_mul Q)).bddBelow
  rw [himg]
  refine le_antisymm ?_
    (le_csInf (hne.image _) (by rintro _ ⟨t, ht, rfl⟩; linarith [csInf_le hbdd ht]))
  have hle : (sInf ((fun t : ℝ ↦ boxQuadObj Q c x + (1 / 2 : ℝ) * t) ''
      ((fun M : Matrix ι ι ℝ ↦ (Qᵀ * M).trace) '' Mset)) - boxQuadObj Q c x) * 2 ≤
      sInf ((fun M : Matrix ι ι ℝ ↦ (Qᵀ * M).trace) '' Mset) := by
    refine le_csInf hne fun t ht ↦ ?_
    have hmono : Monotone (fun t : ℝ ↦ boxQuadObj Q c x + (1 / 2 : ℝ) * t) :=
      fun a b hab ↦ by linarith
    have h1 := csInf_le (hmono.map_bddBelow hbdd) ⟨t, ht, rfl⟩
    linarith
  linarith

/-- Covariance decomposition of `PaperLib.Optimization.rltUnderest`:
$\ell_R(x) = q(x) + \frac{1}{2} \inf_{M \in \mathcal{M}_R(x)} \langle Q, M \rangle$. -/
theorem rltUnderest_eq_add_cov (Q : Matrix ι ι ℝ) (c : ι → ℝ) {x : ι → ℝ}
    (hx : x ∈ unitHypercube ι) :
    rltUnderest Q c x =
      boxQuadObj Q c x +
        (1 / 2 : ℝ) * sInf ((fun M : Matrix ι ι ℝ ↦ (Qᵀ * M).trace) '' rltCovSet x) :=
  underest_eq_add_cov_aux Q c (rltSlice x) (rltCovSet x) (isCompact_rltCovSet x)
    (zero_mem_rltCovSet hx) (fun _ ↦ mem_rltSlice_iff_exists_rltCovSet hx) (fun _ hp ↦ hp.2)

/-- Covariance decomposition of `PaperLib.Optimization.sdpRltUnderest`:
$\ell_{RS}(x) = q(x) + \frac{1}{2} \inf_{M \in \mathcal{M}_{RS}(x)} \langle Q, M \rangle$. -/
theorem sdpRltUnderest_eq_add_cov (Q : Matrix ι ι ℝ) (c : ι → ℝ) {x : ι → ℝ}
    (hx : x ∈ unitHypercube ι) :
    sdpRltUnderest Q c x =
      boxQuadObj Q c x +
        (1 / 2 : ℝ) * sInf ((fun M : Matrix ι ι ℝ ↦ (Qᵀ * M).trace) '' sdpRltCovSet x) :=
  underest_eq_add_cov_aux Q c (sdpRltSlice x) (sdpRltCovSet x) (isCompact_sdpRltCovSet x)
    (zero_mem_sdpRltCovSet hx) (fun _ ↦ mem_sdpRltSlice_iff_exists_sdpRltCovSet hx)
    (fun _ hp ↦ hp.2)

private lemma inf_cov_nonneg_iff (Q : Matrix ι ι ℝ)
    (Mset : Set (Matrix ι ι ℝ)) (hM_compact : IsCompact Mset)
    (hM_zero : (0 : Matrix ι ι ℝ) ∈ Mset) :
    sInf ((fun M : Matrix ι ι ℝ ↦ (Qᵀ * M).trace) '' Mset) = 0 ↔
      ∀ M ∈ Mset, 0 ≤ (Qᵀ * M).trace := by
  have hbdd : BddBelow ((fun M : Matrix ι ι ℝ ↦ (Qᵀ * M).trace) '' Mset) :=
    (hM_compact.image (continuous_trace_transpose_mul Q)).bddBelow
  have hne : ((fun M : Matrix ι ι ℝ ↦ (Qᵀ * M).trace) '' Mset).Nonempty :=
    ⟨_, ⟨0, hM_zero, rfl⟩⟩
  have hle : sInf ((fun M : Matrix ι ι ℝ ↦ (Qᵀ * M).trace) '' Mset) ≤ 0 :=
    csInf_le hbdd ⟨0, hM_zero, by simp⟩
  refine ⟨fun h M hM ↦ h ▸ csInf_le hbdd ⟨M, hM, rfl⟩, fun h ↦ ?_⟩
  exact le_antisymm hle (le_csInf hne (by rintro _ ⟨M, hM, rfl⟩; exact h M hM))

/-- **Point-exactness of the RLT underestimator**: for symmetric `Q` and `x ∈ unitHypercube ι`,
`rltUnderest Q c x = boxQuadObj Q c x` iff `x ∈ unitBoxVertices ι` or
`Q.submatrix (Subtype.val : boxInteriorIdx x → ι) Subtype.val = 0`. -/
theorem rltUnderest_eq_boxQuadObj_iff {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (c : ι → ℝ)
    {x : ι → ℝ} (hx : x ∈ unitHypercube ι) :
    rltUnderest Q c x = boxQuadObj Q c x ↔
      x ∈ unitBoxVertices ι ∨
        Q.submatrix (Subtype.val : boxInteriorIdx x → ι)
          (Subtype.val : boxInteriorIdx x → ι) = 0 := by
  classical
  have hiff0 : rltUnderest Q c x = boxQuadObj Q c x ↔ ∀ M ∈ rltCovSet x, 0 ≤ (Qᵀ * M).trace := by
    rw [rltUnderest_eq_add_cov Q c hx, ← inf_cov_nonneg_iff Q (rltCovSet x)
      (isCompact_rltCovSet x) (zero_mem_rltCovSet hx)]
    constructor <;> intro h <;> linarith
  rw [hiff0]
  refine ⟨fun h ↦ ?_, fun h M hM ↦ ?_⟩
  · by_cases hv : x ∈ unitBoxVertices ι
    · exact Or.inl hv
    · refine Or.inr (Matrix.ext fun ⟨i, hiB⟩ ⟨j, hjB⟩ ↦ ?_)
      simp only [Matrix.submatrix_apply, Matrix.zero_apply]
      let lo : ℝ := max (-(x i * x j)) (x i + x j - 1 - x i * x j)
      let hi : ℝ := min (x i - x i * x j) (x j - x i * x j)
      have hlo_neg : lo < 0 :=
        max_lt (neg_lt_zero.mpr (mul_pos hiB.1 hjB.1)) (by nlinarith [hiB.2, hjB.2])
      have hhi_pos : 0 < hi :=
        lt_min (by nlinarith [hiB.1, hjB.2]) (by nlinarith [hjB.1, hiB.2])
      have hmin_pos : 0 < min (-lo) hi := lt_min (neg_pos.mpr hlo_neg) hhi_pos
      let ε : ℝ := min (-lo) hi / 2
      have hε_pos : 0 < ε := by positivity
      have hε_lo : ε ≤ -lo := (div_le_self hmin_pos.le one_le_two).trans (min_le_left _ _)
      have hε_hi : ε ≤ hi := (div_le_self hmin_pos.le one_le_two).trans (min_le_right _ _)
      have hmk : ∀ s : ℝ, -ε ≤ s → s ≤ ε →
          (Matrix.of fun a b : ι ↦
            if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then s else 0) ∈ rltCovSet x := by
        intro s hs1 hs2
        refine ⟨by ext a b; simp only [Matrix.transpose_apply, Matrix.of_apply, and_comm, or_comm],
          fun a _ b _ ↦ ?_, fun a b hab ↦ ?_⟩
        · simp only [Matrix.of_apply]
          split_ifs with hmatch
          · have hsame : max (-(x a * x b)) (x a + x b - 1 - x a * x b) = lo ∧
                min (x a - x a * x b) (x b - x a * x b) = hi := by
              rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
              · simp only [lo, hi]
                rw [mul_comm (x a) (x b), add_comm (x a) (x b), min_comm]
                exact ⟨rfl, rfl⟩
            rw [hsame.1, hsame.2]
            exact ⟨by linarith, hs2.trans hε_hi⟩
          · exact (zero_mem_rltCovSet hx).2.1 a (by assumption) b (by assumption)
        · simp only [Matrix.of_apply]
          split_ifs with hmatch
          · exfalso
            rcases hab with ha | hb <;> rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              first | exact ha hiB | exact ha hjB | exact hb hjB | exact hb hiB
          · rfl
      have htrace : ∀ s : ℝ, (Qᵀ * Matrix.of fun a b : ι ↦
          if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then s else 0).trace =
          (if i = j then s else 2 * s) * Q i j := by
        intro s
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply]
        have hsum_pair : ∀ u v : ι,
            ∑ a : ι, ∑ b : ι, (if b = u ∧ a = v then Q b a * s else 0) = Q u v * s := by
          intro u v
          rw [Finset.sum_eq_single v (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦
            ite_eq_right fun h ↦ absurd h.2 ha) (by simp),
            Finset.sum_eq_single u (fun b _ hb ↦ ite_eq_right fun h ↦ absurd h.1 hb) (by simp)]
          simp
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left rfl, mul_comm, ← hsum_pair i i]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          by_cases hba : b = i ∧ a = i
          · rw [ite_eq_left (Or.inl hba), ite_eq_left hba]
          · rw [ite_eq_right fun h ↦ h.elim hba hba, ite_eq_right hba, mul_zero]
        · have hsplit : ∀ b a : ι, Q b a * (if (b = i ∧ a = j) ∨ (b = j ∧ a = i) then s else 0) =
              (if b = i ∧ a = j then Q b a * s else 0) +
              (if b = j ∧ a = i then Q b a * s else 0) := fun b a ↦ by
            by_cases h1 : b = i ∧ a = j
            · have h2 : ¬ (b = j ∧ a = i) := fun h ↦ hij (h1.1.symm.trans h.1)
              rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right h2, add_zero]
            · by_cases h2 : b = j ∧ a = i
              · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, zero_add]
              · rw [ite_eq_right (fun h ↦ h.elim h1 h2), ite_eq_right h1, ite_eq_right h2,
                  mul_zero, add_zero]
          simp_rw [hsplit, Finset.sum_add_distrib, hsum_pair i j, hsum_pair j i, hQ.apply i j,
            ite_eq_right hij]
          ring
      have hpos := h _ (hmk ε (by linarith) le_rfl)
      have hneg := h _ (hmk (-ε) le_rfl (by linarith))
      rw [htrace ε] at hpos
      rw [htrace (-ε)] at hneg
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte] at hpos hneg; nlinarith
      · simp only [hij, ↓reduceIte] at hpos hneg; nlinarith
  · rcases h with hv | hQ0
    · have hmem := (mem_rltSlice_iff_exists_rltCovSet hx).mpr ⟨M, hM, rfl⟩
      rw [rltSlice_eq_singleton_of_mem_unitBoxVertices hv, Set.mem_singleton_iff,
        Prod.ext_iff] at hmem
      have hM0 : M = 0 := by simpa using hmem.2
      simp [hM0]
    · rw [trace_transpose_mul_cov_eq_submatrix hM, hQ0]
      simp

/-- **Point-exactness of the SDP-RLT underestimator**: for symmetric `Q` and `x ∈ unitHypercube ι`,
`sdpRltUnderest Q c x = boxQuadObj Q c x` iff `x ∈ unitBoxVertices ι` or
`(Q.submatrix (Subtype.val : boxInteriorIdx x → ι) Subtype.val).PosSemidef`. -/
theorem sdpRltUnderest_eq_boxQuadObj_iff {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (c : ι → ℝ)
    {x : ι → ℝ} (hx : x ∈ unitHypercube ι) :
    sdpRltUnderest Q c x = boxQuadObj Q c x ↔
      x ∈ unitBoxVertices ι ∨
        (Q.submatrix (Subtype.val : boxInteriorIdx x → ι)
          (Subtype.val : boxInteriorIdx x → ι)).PosSemidef := by
  classical
  have hiff0 : sdpRltUnderest Q c x = boxQuadObj Q c x ↔
      ∀ M ∈ sdpRltCovSet x, 0 ≤ (Qᵀ * M).trace := by
    rw [sdpRltUnderest_eq_add_cov Q c hx, ← inf_cov_nonneg_iff Q (sdpRltCovSet x)
      (isCompact_sdpRltCovSet x) (zero_mem_sdpRltCovSet hx)]
    constructor <;> intro h <;> linarith
  rw [hiff0]
  refine ⟨fun h ↦ ?_, fun h M hM ↦ ?_⟩
  · by_cases hv : x ∈ unitBoxVertices ι
    · exact Or.inl hv
    · refine Or.inr (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y ↦ ?_)
      · ext ⟨i, _⟩ ⟨j, _⟩; simp [Matrix.conjTranspose_apply, hQ.apply j i]
      · let d : ι → ℝ := fun i ↦ if hi : i ∈ boxInteriorIdx x then y ⟨i, hi⟩ else 0
        have hbound : ∀ i ∈ boxInteriorIdx x, ∀ j ∈ boxInteriorIdx x, ∃ δ > 0,
            max (-(x i * x j)) (x i + x j - 1 - x i * x j) ≤ -(δ * |d i * d j|) ∧
            δ * |d i * d j| ≤ min (x i - x i * x j) (x j - x i * x j) := by
          intro i hiB j hjB
          have hlo : max (-(x i * x j)) (x i + x j - 1 - x i * x j) < 0 :=
            max_lt (neg_lt_zero.mpr (mul_pos hiB.1 hjB.1)) (by nlinarith [hiB.2, hjB.2])
          have hhi : 0 < min (x i - x i * x j) (x j - x i * x j) :=
            lt_min (by nlinarith [hiB.1, hjB.2]) (by nlinarith [hjB.1, hiB.2])
          set m := min (-max (-(x i * x j)) (x i + x j - 1 - x i * x j))
            (min (x i - x i * x j) (x j - x i * x j))
          have hm : 0 < m := lt_min (neg_pos.mpr hlo) hhi
          have hle : (m / (|d i * d j| + 1)) * |d i * d j| ≤ m := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith [hm.le, abs_nonneg (d i * d j)]
          exact ⟨m / (|d i * d j| + 1), by positivity,
            by linarith [hle.trans (min_le_left _ _)], hle.trans (min_le_right _ _)⟩
        choose δ hδ_pos hδ_lo hδ_hi using hbound
        let S : Finset ℝ :=
          insert 1 (Finset.univ.image fun p : boxInteriorIdx x × boxInteriorIdx x ↦
            δ p.1.1 p.1.2 p.2.1 p.2.2)
        let ε : ℝ := S.min' (Finset.insert_nonempty _ _)
        have hε_pos : 0 < ε := by
          rw [Finset.lt_min'_iff, Finset.forall_mem_insert]
          refine ⟨zero_lt_one, fun r hr' ↦ ?_⟩
          obtain ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, _, rfl⟩ := Finset.mem_image.mp hr'
          exact hδ_pos i hi j hj
        let M : Matrix ι ι ℝ := ε • Matrix.vecMulVec d d
        have hM_psd : M.PosSemidef := by
          refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
            (by ext a b; simp [M, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm])
            fun v ↦ ?_
          simp only [M, star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
            Matrix.vecMulVec_mulVec]
          rw [dotProduct_comm v d]
          exact mul_nonneg hε_pos.le (mul_self_nonneg (d ⬝ᵥ v))
        have hM_mem : M ∈ sdpRltCovSet x := by
          refine ⟨⟨(by ext a b; simp [M, Matrix.vecMulVec_apply, mul_comm]),
            fun i hi j hj ↦ ?_, fun a b hab ↦ ?_⟩, hM_psd⟩
          · have hε_le : ε ≤ δ i hi j hj := Finset.min'_le S _
              (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨i, hi⟩, ⟨j, hj⟩))))
            simp only [M, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
            have habs : |ε * (d i * d j)| ≤ δ i hi j hj * |d i * d j| := by
              rw [abs_mul, abs_of_pos hε_pos]
              exact mul_le_mul_of_nonneg_right hε_le (abs_nonneg _)
            exact ⟨(hδ_lo i hi j hj).trans (abs_le.mp habs).1,
              (abs_le.mp habs).2.trans (hδ_hi i hi j hj)⟩
          · simp only [M, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
            rcases hab with ha | hb
            · dsimp only [d]; rw [dite_eq_right (fun h ↦ absurd h ha), zero_mul, mul_zero]
            · dsimp only [d]; rw [dite_eq_right (fun h ↦ absurd h hb), mul_zero, mul_zero]
        have htr := h M hM_mem
        have htr_eq : (Qᵀ * M).trace =
            ε * (star y ⬝ᵥ
              ((Q.submatrix (Subtype.val : boxInteriorIdx x → ι)
                (Subtype.val : boxInteriorIdx x → ι)) *ᵥ y)) := by
          rw [trace_transpose_mul_cov_eq_submatrix hM_mem.1]
          dsimp only [M]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.submatrix_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
            dotProduct, mulVec, star_trivial, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Fintype.sum_congr _ _ fun i ↦ Fintype.sum_congr _ _ fun j ↦ ?_
          simp only [d, i.2, j.2, ↓reduceDIte]
          ring
        rw [htr_eq] at htr
        nlinarith
  · rcases h with hv | hQpsd
    · have hmem := (mem_sdpRltSlice_iff_exists_sdpRltCovSet hx).mpr ⟨M, hM, rfl⟩
      rw [sdpRltSlice_eq_singleton_of_mem_unitBoxVertices hv, Set.mem_singleton_iff,
        Prod.ext_iff] at hmem
      have hM0 : M = 0 := by simpa using hmem.2
      simp [hM0]
    · rw [trace_transpose_mul_cov_eq_submatrix hM.1]
      have hQsymm_sub :
          (Q.submatrix (Subtype.val : boxInteriorIdx x → ι)
            (Subtype.val : boxInteriorIdx x → ι)).IsSymm := by
        ext ⟨i, _⟩ ⟨j, _⟩; simp [hQ.apply j i]
      rw [hQsymm_sub.eq]
      exact hQpsd.trace_mul_nonneg (hM.2.submatrix Subtype.val)

/-- For a convex quadratic objective (`Q.PosSemidef`), the SDP-RLT underestimator is exact at every
point `x ∈ PaperLib.Optimization.unitHypercube ι`. -/
theorem sdpRltUnderest_eq_boxQuadObj_of_posSemidef {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (c : ι → ℝ) {x : ι → ℝ} (hx : x ∈ unitHypercube ι) :
    sdpRltUnderest Q c x = boxQuadObj Q c x := by
  have hsymm : Q.IsSymm := by
    ext i j; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hQ.isHermitian.eq i) j
  exact (sdpRltUnderest_eq_boxQuadObj_iff hsymm c hx).mpr (Or.inr (hQ.submatrix Subtype.val))

/-- At any local (or global) minimizer `x` of `(BoxQP)` with symmetric `Q`, the SDP-RLT
underestimator is exact: `sdpRltUnderest Q c x = boxQuadObj Q c x`. -/
theorem sdpRltUnderest_eq_boxQuadObj_of_isLocalMinOn {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    {c x : ι → ℝ} (hx : x ∈ unitHypercube ι)
    (hmin : IsLocalMinOn (boxQuadObj Q c) (unitHypercube ι) x) :
    sdpRltUnderest Q c x = boxQuadObj Q c x :=
  (sdpRltUnderest_eq_boxQuadObj_iff hQ c hx).mpr
    (Or.inr (posSemidef_submatrix_boxInteriorIdx_of_isLocalMinOn hQ hx hmin))

end FiniteCov

end PaperLib.Optimization
