module

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import PaperLib.NumericalAnalysis.Interpolation.SparseGrid.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Chebyshev Sparse-Grid Collocation, Unisolvency, and Affine Rescaling

This module instantiates the abstract Smolyak sparse-grid framework of
`PaperLib.NumericalAnalysis.Interpolation.SparseGrid.Basic` at the nested Clenshaw–Curtis
(Chebyshev–Lobatto) extrema in $[-1, 1]$, constructs the injective hierarchical node sequence
bridging Smolyak sparse grids to downward-closed lower grids (`LowerGrid.lowerGrid`), proves span
equivalence and unconditional nonsingularity of the tensor-product Chebyshev collocation matrix on
`PaperLib.SparseGrid.smolyakPolyIdxSet`, establishes the spectral differentiation factorization
$G_i = D_i M$, and derives the affine hyperrectangle rescaling laws for collocation and
partial-derivative operators.

## Main declarations

* `PaperLib.SparseGrid.ccNodeSet`, `PaperLib.SparseGrid.ccHierarchicalSet`,
  `PaperLib.SparseGrid.ccNodeSet_subset_succ`, `PaperLib.SparseGrid.ccNodeSet_ssubset_succ`,
  `PaperLib.SparseGrid.card_ccNodeSet`, `PaperLib.SparseGrid.card_ccHierarchicalSet`,
  `PaperLib.SparseGrid.ccHierarchicalSet_eq_image_odd_cos`.
* `PaperLib.SparseGrid.ccHierNodeSeq`, `PaperLib.SparseGrid.injective_ccHierNodeSeq`,
  `PaperLib.SparseGrid.image_degBlock_ccHierNodeSeq`,
  `PaperLib.SparseGrid.image_range_clenshawCurtisCount_ccHierNodeSeq`.
* `PaperLib.SparseGrid.ccSmolyakGrid`, `PaperLib.SparseGrid.ccSmolyakNode`,
  `PaperLib.SparseGrid.ccSmolyakGrid_eq_lowerGrid`,
  `PaperLib.SparseGrid.smolyakPolyIdxEquivGrid`, `PaperLib.SparseGrid.card_ccSmolyakGrid`.
* `PaperLib.SparseGrid.mvChebyshev_mem_polySpace`,
  `PaperLib.SparseGrid.linearIndependent_mvChebyshev_finset`,
  `PaperLib.SparseGrid.span_mvChebyshev_eq_polySpace`,
  `PaperLib.SparseGrid.mvChebyshevPolySpaceBasis`,
  `PaperLib.SparseGrid.hasDerivAt_eval_update`, `PaperLib.SparseGrid.deriv_eval_update`.
* `PaperLib.SparseGrid.collocationMatrix`, `PaperLib.SparseGrid.derivCollocationMatrix`,
  `PaperLib.SparseGrid.smolyakLagrangeBasis`, `PaperLib.SparseGrid.nodalDiffMatrix`,
  `PaperLib.SparseGrid.isUnit_collocationMatrix`,
  `PaperLib.SparseGrid.det_collocationMatrix_ne_zero`,
  `PaperLib.SparseGrid.derivCollocationMatrix_eq_nodalDiffMatrix_mul`,
  `PaperLib.SparseGrid.nodalDiffMatrix_eq_derivCollocationMatrix_mul_inv`,
  `PaperLib.SparseGrid.collocationMatrix_ne_one`.
* `PaperLib.SparseGrid.affineBoxToReal`, `PaperLib.SparseGrid.affineRealToBox`,
  `PaperLib.SparseGrid.affineBoxEquiv`, `PaperLib.SparseGrid.bijOn_affineBoxToReal_Icc`,
  `PaperLib.SparseGrid.rescaledSmolyakNode`, `PaperLib.SparseGrid.rescaledChebyshevFun`,
  `PaperLib.SparseGrid.rescaledCollocationMatrix`,
  `PaperLib.SparseGrid.rescaledDerivCollocationMatrix`,
  `PaperLib.SparseGrid.rescaledCollocationMatrix_eq`,
  `PaperLib.SparseGrid.rescaledDerivCollocationMatrix_eq`.

## References

* C. W. Clenshaw and A. R. Curtis, *A method for numerical integration on an automatic computer*,
  Numerische Mathematik 2 (1960), 197–205. DOI: `10.1007/bf01386223`.
* V. Barthelmann, E. Novak, and K. Ritter, *High dimensional polynomial interpolation on sparse
  grids*, Advances in Computational Mathematics 12 (2000), 273–288.
  DOI: `10.1023/a:1018977404843`.
* J. C. Mason and D. C. Handscomb, *Chebyshev Polynomials*, Chapman & Hall/CRC, Boca Raton, FL,
  2003. ISBN: `978-0-8493-0355-5`, DOI: `10.1201/9781420036114`.
* H.-J. Bungartz and M. Griebel, *Sparse grids*, Acta Numerica 13 (2004), 147–269.
  DOI: `10.1017/s0962492904000182`.
* F. Nobile, R. F. Tempone, and C. Webster, *A Sparse Grid Stochastic Collocation Method for
  Partial Differential Equations with Random Input Data*, SIAM Journal on Numerical Analysis 46
  (2008), 2309–2345. DOI: `10.1137/060663660`.
* J. Shen, T. Tang, and L.-L. Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer Series in Computational Mathematics 41, Springer, Berlin, 2011.
  DOI: `10.1007/978-3-540-71041-7`.
* L. N. Trefethen, *Approximation Theory and Approximation Practice*, Extended Edition, Society
  for Industrial and Applied Mathematics, 2019. DOI: `10.1137/1.9781611975949`.
-/

public section

open scoped Polynomial Matrix

namespace PaperLib.SparseGrid

/-! ### 1. Clenshaw–Curtis Chebyshev nested nodal sets and hierarchical sequence -/

/-- Univariate Clenshaw–Curtis Chebyshev nodal sets $\mathcal{N}_i \subset [-1, 1]$. -/
@[expose] noncomputable def ccNodeSet : ℕ → Finset ℝ
  | 0 => ∅
  | 1 => {0}
  | k + 2 => by
      classical
      exact (Finset.univ : Finset (Fin (2 ^ (k + 1) + 1))).image
        (Polynomial.Chebyshev.clenshawCurtisNode (2 ^ (k + 1)))

theorem ccNodeSet_def (i : ℕ) :
    ccNodeSet i = match i with
      | 0 => ∅ | 1 => {0}
      | k + 2 => (by
          classical
          exact (Finset.univ : Finset (Fin (2 ^ (k + 1) + 1))).image
            (Polynomial.Chebyshev.clenshawCurtisNode (2 ^ (k + 1)))) := rfl

@[simp, grind =] theorem ccNodeSet_zero : ccNodeSet 0 = ∅ := rfl

/-- Explicit level-$1$ Clenshaw–Curtis nodal set $\mathcal{N}_1 = \{0\}$. -/
@[simp, grind =] theorem ccNodeSet_one : ccNodeSet 1 = {0} := rfl

/-- Pattern unfolding of `PaperLib.SparseGrid.ccNodeSet` at level $k + 2$. -/
theorem ccNodeSet_add_two (k : ℕ) :
    ccNodeSet (k + 2) = (by
      classical
      exact (Finset.univ : Finset (Fin (2 ^ (k + 1) + 1))).image
        (Polynomial.Chebyshev.clenshawCurtisNode (2 ^ (k + 1)))) := rfl

/-- Cosine membership characterization of `PaperLib.SparseGrid.ccNodeSet` for $i \ge 2$. -/
theorem mem_ccNodeSet {i : ℕ} (hi : 2 ≤ i) {x : ℝ} :
    x ∈ ccNodeSet i ↔
      ∃ j : ℕ, j ≤ 2 ^ (i - 1) ∧ x = Real.cos ((j : ℝ) * Real.pi / (2 ^ (i - 1) : ℕ)) := by
  classical
  match i, hi with
  | k + 2, _ =>
    rw [ccNodeSet_add_two]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, show k + 2 - 1 = k + 1 by omega]
    refine ⟨fun ⟨j, h⟩ ↦ ⟨j.val, Nat.lt_succ_iff.mp j.isLt, h ▸
      Polynomial.Chebyshev.clenshawCurtisNode_eq_cos (2 ^ (k + 1)) j⟩, fun ⟨j, hj, h⟩ ↦ ?_⟩
    subst h; refine ⟨⟨j, Nat.lt_succ_of_le hj⟩, ?_⟩
    simpa using Polynomial.Chebyshev.clenshawCurtisNode_eq_cos (2 ^ (k + 1))
      ⟨j, Nat.lt_succ_of_le hj⟩

/-- Every Clenshaw–Curtis nodal point lies in $[-1, 1]$. -/
theorem ccNodeSet_subset_Icc (i : ℕ) {x : ℝ} (hx : x ∈ ccNodeSet i) :
    x ∈ Set.Icc (-1 : ℝ) 1 := by
  classical
  match i with
  | 0 => simp at hx
  | 1 => obtain rfl := Finset.mem_singleton.mp hx; exact ⟨by norm_num, by norm_num⟩
  | k + 2 =>
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Polynomial.Chebyshev.clenshawCurtisNode_mem_Icc (2 ^ (k + 1)) j

/-- Exact cardinality $|\mathcal{N}_i| = m(i)$ for every $i \in \mathbb{N}$. -/
@[simp, grind =]
theorem card_ccNodeSet (i : ℕ) : (ccNodeSet i).card = clenshawCurtisCount i := by
  classical
  match i with
  | 0 | 1 => rfl
  | k + 2 =>
    rw [ccNodeSet_add_two, Finset.card_image_of_injective _
      (Polynomial.Chebyshev.injective_clenshawCurtisNode (2 ^ (k + 1))),
      Finset.card_univ, Fintype.card_fin, clenshawCurtisCount_add_two]

/-- Explicit level-$2$ Clenshaw–Curtis nodal set $\mathcal{N}_2 = \{0, -1, 1\}$. -/
theorem ccNodeSet_two : ccNodeSet 2 = {0, -1, 1} := by
  classical
  have h2 : Real.cos (((2 : ℕ) : ℝ) * Real.pi / 2) = -1 := by
    rw [show ((2 : ℕ) : ℝ) * Real.pi / 2 = Real.pi by push_cast; ring, Real.cos_pi]
  ext x; rw [mem_ccNodeSet (by omega), show (2 - 1 : ℕ) = 1 by omega, pow_one]
  simp only [Nat.cast_ofNat, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨j, hj, hx⟩ ↦ ?_, ?_⟩
  · subst hx; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · simp
    · exact Or.inl (by simp [Real.cos_pi_div_two])
    · exact Or.inr (Or.inl h2)
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by omega, by simp [Real.cos_pi_div_two]⟩
    · exact ⟨2, by omega, h2.symm⟩
    · exact ⟨0, by omega, by simp⟩

private lemma cos_three_pi_div_four : Real.cos (3 * Real.pi / 4) = -Real.sqrt 2 / 2 := by
  rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_four]; ring

/-- Explicit level-$3$ Clenshaw–Curtis nodal set
$\mathcal{N}_3 = \{0, -1, 1, -\sqrt{2}/2, \sqrt{2}/2\}$. -/
theorem ccNodeSet_three :
    ccNodeSet 3 = {0, -1, 1, -Real.sqrt 2 / 2, Real.sqrt 2 / 2} := by
  classical
  have h2 : Real.cos (((2 : ℕ) : ℝ) * Real.pi / 4) = 0 := by
    rw [show ((2 : ℕ) : ℝ) * Real.pi / 4 = Real.pi / 2 by push_cast; ring, Real.cos_pi_div_two]
  have h3 : Real.cos (((3 : ℕ) : ℝ) * Real.pi / 4) = -Real.sqrt 2 / 2 := by
    simpa using cos_three_pi_div_four
  have h4 : Real.cos (((4 : ℕ) : ℝ) * Real.pi / 4) = -1 := by
    rw [show ((4 : ℕ) : ℝ) * Real.pi / 4 = Real.pi by push_cast; ring, Real.cos_pi]
  ext x; rw [mem_ccNodeSet (by omega), show (3 - 1 : ℕ) = 2 by omega]
  simp only [show (2 ^ 2 : ℕ) = 4 by decide, Nat.cast_ofNat, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨j, hj, hx⟩ ↦ ?_, ?_⟩
  · subst hx
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl (by simp)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp))))
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · exact Or.inr (Or.inl h4)
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨2, by omega, h2.symm⟩
    · exact ⟨4, by omega, h4.symm⟩
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨3, by omega, h3.symm⟩
    · exact ⟨1, by omega, by simp⟩

/-- Nesting $\mathcal{N}_k \subseteq \mathcal{N}_{k + 1}$ for every $k \ge 1$. -/
theorem ccNodeSet_subset_succ (k : ℕ) (hk : 1 ≤ k) : ccNodeSet k ⊆ ccNodeSet (k + 1) := by
  classical
  match k, hk with
  | 1, _ => rw [ccNodeSet_one, ccNodeSet_two]; intro x hx; rw [Finset.mem_singleton.mp hx]; simp
  | m + 2, _ =>
    intro x hx; obtain ⟨j, hj, rfl⟩ := (mem_ccNodeSet (by omega)).mp hx
    refine (mem_ccNodeSet (by omega)).mpr ⟨2 * j, ?_, ?_⟩
    · change 2 * j ≤ 2 ^ (m + 2); change j ≤ 2 ^ (m + 1) at hj
      have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
      omega
    · change Real.cos ((j : ℝ) * Real.pi / (2 ^ (m + 1) : ℕ)) =
        Real.cos (((2 * j : ℕ) : ℝ) * Real.pi / (2 ^ (m + 2) : ℕ))
      rw [show ((2 ^ (m + 2) : ℕ) : ℝ) = 2 * ((2 ^ (m + 1) : ℕ) : ℝ) by push_cast; ring]
      push_cast; field_simp

/-- Strict nesting $\mathcal{N}_k \subsetneq \mathcal{N}_{k + 1}$ for every $k \ge 1$. -/
theorem ccNodeSet_ssubset_succ {k : ℕ} (hk : 1 ≤ k) : ccNodeSet k ⊂ ccNodeSet (k + 1) :=
  ssubset_of_subset_of_ne (ccNodeSet_subset_succ k hk) fun hEq ↦
    (strictMono_clenshawCurtisCount (Nat.lt_add_one k)).ne <| by
      simpa using congr_arg Finset.card hEq

/-- Univariate Clenshaw–Curtis hierarchical nodal increments $\mathcal{A}_i$. -/
@[expose] noncomputable def ccHierarchicalSet (i : ℕ) : Finset ℝ := by
  classical exact hierarchicalDelta ccNodeSet i

theorem ccHierarchicalSet_def (i : ℕ) :
    ccHierarchicalSet i = (by classical exact hierarchicalDelta ccNodeSet i) := rfl

@[simp, grind =] theorem ccHierarchicalSet_zero : ccHierarchicalSet 0 = ∅ := rfl

/-- Explicit level-$1$ hierarchical nodal set $\mathcal{A}_1 = \{0\}$. -/
@[simp, grind =] theorem ccHierarchicalSet_one : ccHierarchicalSet 1 = {0} := rfl

/-- Pairwise disjointness of Clenshaw–Curtis hierarchical nodal increments. -/
theorem disjoint_ccHierarchicalSet {i j : ℕ} (hne : i ≠ j) :
    Disjoint (ccHierarchicalSet i) (ccHierarchicalSet j) := by
  classical exact disjoint_hierarchicalDelta ccNodeSet_subset_succ hne

/-- Disjoint hierarchical partition $\bigsqcup_{k=1}^i \mathcal{A}_k = \mathcal{N}_i$
($i \ge 1$). -/
theorem biUnion_Icc_ccHierarchicalSet {i : ℕ} (hi : 1 ≤ i) :
    (by classical exact (Finset.Icc 1 i).biUnion ccHierarchicalSet) = ccNodeSet i := by
  classical exact biUnion_Icc_hierarchicalDelta ccNodeSet_subset_succ hi

/-- Exact cardinality $|\mathcal{A}_i| = \bar{m}(i)$ for every $i \in \mathbb{N}$. -/
@[simp, grind =]
theorem card_ccHierarchicalSet (i : ℕ) : (ccHierarchicalSet i).card = clenshawCurtisDelta i := by
  classical
  exact card_hierarchicalDelta_eq_clenshawCurtisDelta
    ccNodeSet_subset_succ (fun k _ ↦ card_ccNodeSet k) i

private lemma cos_angle_mem_Icc {j n : ℕ} (hj : j ≤ n) (hn : 0 < n) :
    (j : ℝ) * Real.pi / (n : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨by positivity, (div_le_iff₀ hnR).mpr ?_⟩
  have hjR : (j : ℝ) ≤ n := Nat.cast_le.mpr hj; nlinarith [Real.pi_pos]

/-- Explicit odd-angle cosine characterization of $\mathcal{A}_i$ for $i \ge 3$. -/
theorem ccHierarchicalSet_eq_image_odd_cos {i : ℕ} (hi : 3 ≤ i) :
    ccHierarchicalSet i = (by
      classical
      exact (Finset.range (2 ^ (i - 2))).image
        fun r : ℕ ↦ Real.cos (((2 * r + 1 : ℕ) : ℝ) * Real.pi / (2 ^ (i - 1) : ℕ))) := by
  classical
  match i, hi with
  | m + 3, _ =>
    rw [ccHierarchicalSet_def, hierarchicalDelta_add_two]
    simp only [show m + 3 - 2 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega]
    ext x
    rw [Finset.mem_sdiff, mem_ccNodeSet (by omega), mem_ccNodeSet (by omega), Finset.mem_image]
    simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega, Finset.mem_range]
    have hpow2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
    have hpow2R : ((2 ^ (m + 2) : ℕ) : ℝ) = 2 * ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hpow2
    have hpos1 : (0 : ℝ) < (2 ^ (m + 1) : ℕ) := by positivity
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨j, hj, rfl⟩, hnot⟩
      rcases Nat.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact False.elim <| hnot ⟨r, by omega, by
          rw [hpow2R]; congr 1; push_cast; field_simp; ring⟩
      · exact ⟨r, by omega, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      refine ⟨⟨2 * r + 1, by omega, rfl⟩, fun ⟨s, hs, hcos⟩ ↦ ?_⟩
      have hang := Real.injOn_cos
        (cos_angle_mem_Icc (j := 2 * r + 1) (n := 2 ^ (m + 2)) (by omega) (by positivity))
        (cos_angle_mem_Icc (j := s) (n := 2 ^ (m + 1)) hs (by positivity)) hcos
      have heqR : ((2 * r + 1 : ℕ) : ℝ) = 2 * (s : ℝ) := by
        rw [hpow2R] at hang; field_simp [Real.pi_ne_zero, hpos1.ne'] at hang; linarith
      have heqN : 2 * r + 1 = 2 * s := by exact_mod_cast heqR
      omega

/-- Explicit level-$2$ hierarchical nodal set $\mathcal{A}_2 = \{-1, 1\}$. -/
theorem ccHierarchicalSet_two : ccHierarchicalSet 2 = {-1, 1} := by
  classical
  rw [ccHierarchicalSet_def, hierarchicalDelta_add_two, ccNodeSet_two, ccNodeSet_one]
  ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hx, hne⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hx with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rcases h with rfl | rfl <;> norm_num

/-- Explicit level-$3$ hierarchical nodal set $\mathcal{A}_3 = \{-\sqrt{2}/2, \sqrt{2}/2\}$. -/
theorem ccHierarchicalSet_three :
    ccHierarchicalSet 3 = {-Real.sqrt 2 / 2, Real.sqrt 2 / 2} := by
  classical
  have h3 : Real.cos (((2 * 1 + 1 : ℕ) : ℝ) * Real.pi / 4) = -Real.sqrt 2 / 2 := by
    rw [show ((2 * 1 + 1 : ℕ) : ℝ) * Real.pi / 4 = 3 * Real.pi / 4 by push_cast; ring]
    exact cos_three_pi_div_four
  rw [ccHierarchicalSet_eq_image_odd_cos (by omega)]
  simp only [show 3 - 2 = 1 by omega, show 3 - 1 = 2 by omega, pow_one,
    show ((2 ^ 2 : ℕ) : ℝ) = 4 by norm_num]
  ext x; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨r, hr, hx⟩ ↦ ?_, ?_⟩
  · subst hx; rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · exact Or.inr (by simp)
    · exact Or.inl h3
  · rintro (rfl | rfl)
    · exact ⟨1, by omega, h3⟩
    · exact ⟨0, by omega, by simp⟩

/-- The hierarchical Clenshaw–Curtis node sequence $\xi : \mathbb{N} \to [-1, 1]$. -/
@[expose] noncomputable def ccHierNodeSeq : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => -1
  | k + 3 =>
      let i := Nat.log 2 (k + 2) + 2
      let r := (k + 3) - clenshawCurtisCount (i - 1)
      Real.cos (((2 * r + 1 : ℕ) : ℝ) * Real.pi / (2 ^ (i - 1) : ℕ))

theorem ccHierNodeSeq_def (n : ℕ) :
    ccHierNodeSeq n = match n with
      | 0 => 0 | 1 => 1 | 2 => -1
      | k + 3 =>
          let i := Nat.log 2 (k + 2) + 2
          let r := (k + 3) - clenshawCurtisCount (i - 1)
          Real.cos (((2 * r + 1 : ℕ) : ℝ) * Real.pi / (2 ^ (i - 1) : ℕ)) := rfl

@[simp, grind =] theorem ccHierNodeSeq_zero : ccHierNodeSeq 0 = 0 := rfl

@[simp, grind =] theorem ccHierNodeSeq_one : ccHierNodeSeq 1 = 1 := rfl

@[simp, grind =] theorem ccHierNodeSeq_two : ccHierNodeSeq 2 = -1 := rfl

/-- Block-offset evaluation formula for `PaperLib.SparseGrid.ccHierNodeSeq`: for $i \ge 3$ and
$r < 2^{i - 2}$, $\xi(m(i - 1) + r) = \cos((2r + 1)\pi / 2^{i - 1})$. -/
theorem ccHierNodeSeq_add_of_three_le {i r : ℕ} (hi : 3 ≤ i) (hr : r < 2 ^ (i - 2)) :
    ccHierNodeSeq (clenshawCurtisCount (i - 1) + r) =
      Real.cos (((2 * r + 1 : ℕ) : ℝ) * Real.pi / (2 ^ (i - 1) : ℕ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 3 := ⟨i - 3, by omega⟩
  clear hi; change r < 2 ^ (m + 1) at hr
  have hm : clenshawCurtisCount (m + 3 - 1) = 2 ^ (m + 1) + 1 := clenshawCurtisCount_add_two m
  have hpow_ge : 2 ≤ 2 ^ (m + 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.le_add_left 1 m)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ clenshawCurtisCount (m + 3 - 1) + r by omega)
  rw [hk]
  have hlog : Nat.log 2 (k + 2) = m + 1 := by
    rw [show k + 2 = 2 ^ (m + 1) + r by omega]
    exact (Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)).mpr ⟨by omega, by rw [pow_succ]; omega⟩
  have hr_eq : (k + 3) - clenshawCurtisCount (m + 2) = r := by
    change (k + 3) - clenshawCurtisCount (m + 3 - 1) = r; omega
  dsimp [ccHierNodeSeq]; rw [hlog]
  change Real.cos (((2 * ((k + 3) - clenshawCurtisCount (m + 2)) + 1 : ℕ) : ℝ) *
      Real.pi / (2 ^ (m + 2) : ℕ)) = _
  rw [hr_eq]

/-- Every hierarchical Clenshaw–Curtis node lies in $[-1, 1]$. -/
theorem ccHierNodeSeq_mem_Icc (k : ℕ) : ccHierNodeSeq k ∈ Set.Icc (-1 : ℝ) 1 := by
  match k with
  | 0 | 1 | 2 => exact ⟨by norm_num, by norm_num⟩
  | m + 3 => exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- `PaperLib.SparseGrid.ccHierNodeSeq` maps each degree block $\mathcal{B}_i$ onto
$\mathcal{A}_i$. -/
theorem image_degBlock_ccHierNodeSeq (i : ℕ) :
    (by classical exact (degBlock i).image ccHierNodeSeq) = ccHierarchicalSet i := by
  classical
  match i with
  | 0 | 1 => simp
  | 2 =>
    rw [degBlock_two, ccHierarchicalSet_two]
    ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, rfl | rfl, rfl⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact ⟨2, Or.inr rfl, rfl⟩
      · exact ⟨1, Or.inl rfl, rfl⟩
  | m + 3 =>
    have hi : 3 ≤ m + 3 := by omega
    rw [ccHierarchicalSet_eq_image_odd_cos hi, degBlock_of_pos (by omega)]
    have hcount : clenshawCurtisCount (m + 3) = clenshawCurtisCount (m + 2) + 2 ^ (m + 1) := by
      rw [clenshawCurtisCount_add_two (m + 1), clenshawCurtisCount_add_two m]; ring
    simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
    ext x; simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_range]
    refine ⟨fun ⟨k, ⟨hk1, hk2⟩, hx⟩ ↦ ?_, fun ⟨r, hr, hx⟩ ↦ ?_⟩
    · subst hx
      have hsub_lt : k - clenshawCurtisCount (m + 2) < 2 ^ (m + 1) := by omega
      refine ⟨k - clenshawCurtisCount (m + 2), hsub_lt, ?_⟩
      simpa [show clenshawCurtisCount (m + 2) + (k - clenshawCurtisCount (m + 2)) = k by omega]
        using (ccHierNodeSeq_add_of_three_le (i := m + 3) hi hsub_lt).symm
    · subst hx
      exact ⟨clenshawCurtisCount (m + 2) + r, ⟨by omega, by omega⟩,
        by simpa using ccHierNodeSeq_add_of_three_le (i := m + 3) (r := r) hi hr⟩

/-- `PaperLib.SparseGrid.ccHierNodeSeq` maps $\{0, 1, \dots, m(i) - 1\}$ onto $\mathcal{N}_i$. -/
theorem image_range_clenshawCurtisCount_ccHierNodeSeq (i : ℕ) :
    (by classical exact (Finset.range (clenshawCurtisCount i)).image ccHierNodeSeq) =
      ccNodeSet i := by
  classical
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · rw [← biUnion_Icc_degBlock i, Finset.biUnion_image]
    simp_rw [image_degBlock_ccHierNodeSeq]
    exact biUnion_Icc_ccHierarchicalSet (Nat.one_le_iff_ne_zero.mpr hi0)

private lemma exists_mem_degBlock (k : ℕ) : ∃ i, k ∈ degBlock i := by
  have hmem : k ∈ Finset.range (clenshawCurtisCount (k + 2)) := by
    rw [Finset.mem_range, clenshawCurtisCount_add_two]
    have hlt := Nat.lt_two_pow_self (n := k + 1); omega
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (biUnion_Icc_degBlock (k + 2) ▸ hmem)
  exact ⟨i, hi⟩

/-- The hierarchical Clenshaw–Curtis node sequence $\xi : \mathbb{N} \to [-1, 1]$ is injective. -/
theorem injective_ccHierNodeSeq : Function.Injective ccHierNodeSeq := by
  classical
  have hinj : ∀ i, Set.InjOn ccHierNodeSeq (degBlock i : Set ℕ) := fun i ↦
    Finset.injOn_of_card_image_eq <| by
      rw [image_degBlock_ccHierNodeSeq, card_ccHierarchicalSet, card_degBlock]
  intro a b hab
  obtain ⟨ia, hia⟩ := exists_mem_degBlock a
  obtain ⟨ib, hib⟩ := exists_mem_degBlock b
  have hma : ccHierNodeSeq a ∈ ccHierarchicalSet ia :=
    image_degBlock_ccHierNodeSeq ia ▸ Finset.mem_image_of_mem _ hia
  have hmb : ccHierNodeSeq b ∈ ccHierarchicalSet ib :=
    image_degBlock_ccHierNodeSeq ib ▸ Finset.mem_image_of_mem _ hib
  obtain rfl : ia = ib := by
    by_contra hne
    exact Finset.disjoint_left.mp (disjoint_ccHierarchicalSet hne) hma (hab ▸ hmb)
  exact hinj ia hia hib hab

/-- The $d$-dimensional Clenshaw–Curtis Smolyak sparse grid $\mathcal{H}_{d, \kappa}$ in
$[-1, 1]^d$. -/
@[expose] noncomputable def ccSmolyakGrid (d κ : ℕ) : Finset (Fin d → ℝ) := by
  classical
  exact (smolyakOneIdxSet d κ).biUnion (fun i ↦ Fintype.piFinset fun j ↦ ccNodeSet (i j))

theorem ccSmolyakGrid_def (d κ : ℕ) :
    ccSmolyakGrid d κ = (by
      classical
      exact (smolyakOneIdxSet d κ).biUnion (fun i ↦ Fintype.piFinset fun j ↦ ccNodeSet (i j))) :=
  rfl

/-- The indexed Clenshaw–Curtis sparse grid point $\boldsymbol{\xi}_\nu \in [-1, 1]^d$. -/
@[expose] noncomputable def ccSmolyakNode {d : ℕ} (ν : Fin d → ℕ) : Fin d → ℝ :=
  fun j ↦ ccHierNodeSeq (ν j)

theorem ccSmolyakNode_def {d : ℕ} (ν : Fin d → ℕ) :
    ccSmolyakNode ν = fun j ↦ ccHierNodeSeq (ν j) := rfl

@[simp, grind =] theorem ccSmolyakNode_apply {d : ℕ} (ν : Fin d → ℕ) (j : Fin d) :
    ccSmolyakNode ν j = ccHierNodeSeq (ν j) := rfl

@[simp, grind =] theorem ccSmolyakNode_zero (d : ℕ) : ccSmolyakNode (0 : Fin d → ℕ) = 0 := by
  funext j; simp

/-- Coordinatewise injectivity of `PaperLib.SparseGrid.ccSmolyakNode` on $\mathbb{N}^d$. -/
theorem injective_ccSmolyakNode (d : ℕ) : Function.Injective (ccSmolyakNode (d := d)) :=
  fun _ _ h ↦ funext fun j ↦ injective_ccHierNodeSeq (congr_fun h j)

/-- Every coordinate of `PaperLib.SparseGrid.ccSmolyakNode` lies in $[-1, 1]$. -/
theorem ccSmolyakNode_mem_Icc {d : ℕ} (ν : Fin d → ℕ) (j : Fin d) :
    ccSmolyakNode ν j ∈ Set.Icc (-1 : ℝ) 1 := ccHierNodeSeq_mem_Icc (ν j)

/-- Every point of `PaperLib.SparseGrid.ccSmolyakGrid` has coordinates in $[-1, 1]$. -/
theorem ccSmolyakGrid_subset_Icc {d κ : ℕ} {x : Fin d → ℝ} (hx : x ∈ ccSmolyakGrid d κ)
    (j : Fin d) : x j ∈ Set.Icc (-1 : ℝ) 1 := by
  classical
  obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
  exact ccNodeSet_subset_Icc (i j) ((Fintype.mem_piFinset.mp hxi) j)

/-- Disjoint hierarchical union decomposition of `PaperLib.SparseGrid.ccSmolyakGrid`. -/
theorem ccSmolyakGrid_eq_biUnion_ccHierarchicalSet (d κ : ℕ) :
    ccSmolyakGrid d κ = (by
      classical
      exact (smolyakOneIdxSet d κ).biUnion
        (fun i ↦ Fintype.piFinset fun j ↦ ccHierarchicalSet (i j))) := by
  classical exact biUnion_smolyakOneIdxSet_piFinset_eq_hierarchicalDelta ccNodeSet_subset_succ d κ

/-- Identification of `PaperLib.SparseGrid.ccSmolyakGrid` with the lower grid of
`PaperLib.SparseGrid.ccHierNodeSeq` over `PaperLib.SparseGrid.smolyakPolyIdxSet`. -/
theorem ccSmolyakGrid_eq_lowerGrid (d κ : ℕ) :
    ccSmolyakGrid d κ =
      LowerGrid.lowerGrid (fun _ : Fin d ↦ ccHierNodeSeq) (smolyakPolyIdxSet d κ) := by
  classical
  ext x; rw [LowerGrid.mem_lowerGrid, ccSmolyakGrid_def, Finset.mem_biUnion]
  simp only [Fintype.mem_piFinset, mem_smolyakPolyIdxSet]
  refine ⟨fun ⟨i, hi, hx⟩ ↦ ?_, ?_⟩
  · have hex : ∀ j : Fin d, ∃ m < clenshawCurtisCount (i j), ccHierNodeSeq m = x j := fun j ↦ by
      obtain ⟨m, hm, hmx⟩ := Finset.mem_image.mp
        (image_range_clenshawCurtisCount_ccHierNodeSeq (i j) ▸ hx j)
      exact ⟨m, Finset.mem_range.mp hm, hmx⟩
    choose ν hν hνx using hex; exact ⟨ν, ⟨i, hi, hν⟩, funext hνx⟩
  · rintro ⟨ν, ⟨i, hi, hν⟩, rfl⟩
    exact ⟨i, hi, fun j ↦ image_range_clenshawCurtisCount_ccHierNodeSeq (i j) ▸
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (hν j))⟩

/-- Every degree index $\nu \in \mathcal{P}_{d, \kappa}$ maps to a point of
`PaperLib.SparseGrid.ccSmolyakGrid`. -/
theorem ccSmolyakNode_mem_ccSmolyakGrid {d κ : ℕ} {ν : Fin d → ℕ}
    (hν : ν ∈ smolyakPolyIdxSet d κ) : ccSmolyakNode ν ∈ ccSmolyakGrid d κ := by
  rw [ccSmolyakGrid_eq_lowerGrid, LowerGrid.mem_lowerGrid]; exact ⟨ν, hν, rfl⟩

/-- The origin $0 \in \mathbb{R}^d$ belongs to `PaperLib.SparseGrid.ccSmolyakGrid` for all
$d, \kappa$. -/
theorem zero_mem_ccSmolyakGrid (d κ : ℕ) : (0 : Fin d → ℝ) ∈ ccSmolyakGrid d κ := by
  simpa using ccSmolyakNode_mem_ccSmolyakGrid (zero_mem_smolyakPolyIdxSet d κ)

/-- Explicit bijection $\mathcal{P}_{d, \kappa} \simeq \mathcal{H}_{d, \kappa}$ given by
$\nu \mapsto \boldsymbol{\xi}_\nu$. -/
@[expose] noncomputable def smolyakPolyIdxEquivGrid (d κ : ℕ) :
    smolyakPolyIdxSet d κ ≃ ccSmolyakGrid d κ :=
  Equiv.ofBijective (fun ν ↦ ⟨ccSmolyakNode ν.1, ccSmolyakNode_mem_ccSmolyakGrid ν.2⟩)
    ⟨fun _ _ h ↦ Subtype.ext (injective_ccSmolyakNode d (congr_arg Subtype.val h)),
      fun ⟨x, hx⟩ ↦ by
        rw [ccSmolyakGrid_eq_lowerGrid, LowerGrid.mem_lowerGrid] at hx
        obtain ⟨ν, hν, hνx⟩ := hx; exact ⟨⟨ν, hν⟩, Subtype.ext hνx⟩⟩

@[simp, grind =] theorem coe_smolyakPolyIdxEquivGrid_apply {d κ : ℕ} (ν : smolyakPolyIdxSet d κ) :
    (smolyakPolyIdxEquivGrid d κ ν : Fin d → ℝ) = ccSmolyakNode ν.1 := rfl

@[simp, grind =] theorem ccSmolyakNode_smolyakPolyIdxEquivGrid_symm {d κ : ℕ}
    (x : ccSmolyakGrid d κ) :
    ccSmolyakNode ((smolyakPolyIdxEquivGrid d κ).symm x).1 = (x : Fin d → ℝ) :=
  congr_arg Subtype.val ((smolyakPolyIdxEquivGrid d κ).apply_symm_apply x)

/-- Exact cardinality $|\mathcal{H}_{d, \kappa}| = N(d, \kappa)$. -/
@[simp, grind =] theorem card_ccSmolyakGrid (d κ : ℕ) :
    (ccSmolyakGrid d κ).card = smolyakPointCount d κ := by
  rw [ccSmolyakGrid_eq_lowerGrid,
    LowerGrid.card_lowerGrid_eq (fun _ ↦ injective_ccHierNodeSeq), card_smolyakPolyIdxSet]

/-! ### 2. Tensor-product Chebyshev basis on lower sets and analytic partial derivatives -/

private lemma support_aeval_X_le {d : ℕ} (j : Fin d) (n : ℕ) {p : ℝ[X]}
    (hp : p.degree ≤ (n : WithBot ℕ)) :
    ∀ m ∈ (p.aeval (MvPolynomial.X j : MvPolynomial (Fin d) ℝ)).support,
      m j ≤ n ∧ ∀ l ≠ j, m l = 0 := by
  intro m hm
  have hsum : p.aeval (MvPolynomial.X j : MvPolynomial (Fin d) ℝ) =
      ∑ r ∈ p.support, p.coeff r • (MvPolynomial.X j : MvPolynomial (Fin d) ℝ) ^ r := by
    conv_lhs => rw [p.as_sum_support]
    simp [map_sum, Polynomial.aeval_monomial, Algebra.smul_def]
  rw [hsum] at hm
  obtain ⟨r, hr, hmr⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  have hmr' := MvPolynomial.support_smul hmr
  rw [MvPolynomial.X_pow_eq_monomial] at hmr'
  obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmr')
  have hr_le : r ≤ n := WithBot.coe_le_coe.mp
    ((Polynomial.le_degree_of_ne_zero (Polynomial.mem_support_iff.mp hr)).trans hp)
  exact ⟨by simpa using hr_le, fun l hlj ↦ by simp [Finsupp.single_eq_of_ne hlj]⟩

private lemma support_mvChebyshev_le {d : ℕ} (α : Fin d → ℕ) :
    ∀ m ∈ (Polynomial.Chebyshev.mvChebyshev ℝ α).support, ∀ j : Fin d, m j ≤ α j := by
  classical
  have hprod : ∀ s : Finset (Fin d),
      ∀ m ∈ (∏ j ∈ s, (Polynomial.Chebyshev.T ℝ (α j)).aeval
          (MvPolynomial.X j : MvPolynomial (Fin d) ℝ)).support,
        (∀ j ∈ s, m j ≤ α j) ∧ (∀ j ∉ s, m j = 0) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      intro m hm; rw [Finset.prod_empty] at hm
      obtain rfl : m = 0 := by
        by_contra hm0
        exact MvPolynomial.mem_support_iff.mp hm (by simp [MvPolynomial.coeff_one, Ne.symm hm0])
      exact ⟨fun _ hj ↦ absurd hj (Finset.notMem_empty _), fun _ _ ↦ rfl⟩
    | @insert j s hj ih =>
      intro m hm; rw [Finset.prod_insert hj] at hm
      obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
      have h1 := support_aeval_X_le j (α j) (Polynomial.Chebyshev.degree_T_le (α j)) m₁ hm₁
      have h2 := ih m₂ hm₂
      exact ⟨fun l hl ↦ (Finset.mem_insert.mp hl).elim
          (fun h ↦ by subst h; simpa [h2.2 l hj] using h1.1)
          (fun hls ↦ by simpa [h1.2 l fun h ↦ hj (h ▸ hls)] using h2.1 l hls),
        fun l hl ↦ by simp [h1.2 l fun h ↦ hl (h ▸ Finset.mem_insert_self j s),
          h2.2 l fun h ↦ hl (Finset.mem_insert_of_mem h)]⟩
  intro m hm j; rw [Polynomial.Chebyshev.mvChebyshev_def] at hm
  exact (hprod Finset.univ m hm).1 j (Finset.mem_univ j)

/-- For any finite lower set $A \subset \mathbb{N}^d$ and $\alpha \in A$,
$\Psi_\alpha \in \Pi_A$. -/
theorem mvChebyshev_mem_polySpace {d : ℕ} {A : Finset (Fin d → ℕ)} (hA : LowerGrid.IsLowerFinset A)
    {α : Fin d → ℕ} (hα : α ∈ A) :
    Polynomial.Chebyshev.mvChebyshev ℝ α ∈ LowerGrid.polySpace A :=
  LowerGrid.mem_polySpace.mpr fun m hm ↦ hA.mem_of_le hα (support_mvChebyshev_le α m hm)

/-- Linear independence over $\mathbb{R}$ of $\{\Psi_\alpha\}_{\alpha \in A}$ for any finite set
$A \subset \mathbb{N}^d$. -/
theorem linearIndependent_mvChebyshev_finset {d : ℕ} (A : Finset (Fin d → ℕ)) :
    LinearIndependent ℝ (fun α : A ↦ Polynomial.Chebyshev.mvChebyshev ℝ α.1) := by
  let D : ℕ := A.sup fun α ↦ ∑ j : Fin d, α j
  let emb : A → {β : Fin d → ℕ // ∑ j : Fin d, β j ≤ D} := fun α ↦
    ⟨α.1, Finset.le_sup (f := fun β : Fin d → ℕ ↦ ∑ j : Fin d, β j) α.2⟩
  have hemb : Function.Injective emb := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : {β : Fin d → ℕ // ∑ j : Fin d, β j ≤ D} → Fin d → ℕ) h)
  exact ((Polynomial.Chebyshev.linearIndependent_mvChebyshev (σ := Fin d) ℝ D).comp emb hemb).map'
    (MvPolynomial.restrictTotalDegree (Fin d) ℝ D).subtype (Submodule.ker_subtype _)

/-- **Span equivalence on finite lower sets**: for every finite lower set $A \subset \mathbb{N}^d$,
$\mathrm{span}_{\mathbb{R}}\{\Psi_\alpha : \alpha \in A\} = \Pi_A$. -/
theorem span_mvChebyshev_eq_polySpace {d : ℕ} {A : Finset (Fin d → ℕ)}
    (hA : LowerGrid.IsLowerFinset A) :
    Submodule.span ℝ (Polynomial.Chebyshev.mvChebyshev ℝ '' (A : Set (Fin d → ℕ))) =
      LowerGrid.polySpace A := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨α, hα, rfl⟩; exact mvChebyshev_mem_polySpace hA hα
  rw [LowerGrid.polySpace_eq_span_monomial]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨ν, hν, rfl⟩
  have hdeg_pow : ∀ n : ℕ, (Polynomial.X : ℝ[X]) ^ n ∈ Polynomial.degreeLE ℝ n := fun n ↦
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_X_pow_le n)
  let c : ∀ j : Fin d, Fin (ν j + 1) → ℝ := fun j k ↦
    Polynomial.Chebyshev.chebyshevReprCoeff (ν j) ((Polynomial.X : ℝ[X]) ^ ν j) (hdeg_pow (ν j)) k
  have hfactor : ∀ j : Fin d, (MvPolynomial.X j : MvPolynomial (Fin d) ℝ) ^ ν j =
      ∑ k : Fin (ν j + 1),
        MvPolynomial.C (c j k) * (Polynomial.Chebyshev.T ℝ k).aeval (MvPolynomial.X j) := fun j ↦ by
    have haeval := congr_arg (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin d) ℝ))
      (Polynomial.Chebyshev.eq_sum_chebyshevReprCoeff_mul_T (hdeg_pow (ν j)))
    rw [map_pow, Polynomial.aeval_X, map_sum] at haeval
    exact haeval.trans (Finset.sum_congr rfl fun _ _ ↦ by
      rw [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq])
  have hmon : (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) (1 : ℝ) :
        MvPolynomial (Fin d) ℝ) =
      ∑ β : ∀ j : Fin d, Fin (ν j + 1),
        (∏ j : Fin d, c j (β j)) • Polynomial.Chebyshev.mvChebyshev ℝ (fun j ↦ (β j).val) := calc
    (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) (1 : ℝ) : MvPolynomial (Fin d) ℝ)
        = ∏ j : Fin d, (MvPolynomial.X j : MvPolynomial (Fin d) ℝ) ^ ν j := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
          exact Finset.prod_congr rfl fun _ _ ↦ by simp
    _ = ∏ j : Fin d, ∑ k : Fin (ν j + 1),
          MvPolynomial.C (c j k) * (Polynomial.Chebyshev.T ℝ k).aeval (MvPolynomial.X j) :=
          Finset.prod_congr rfl fun j _ ↦ hfactor j
    _ = ∑ β : ∀ j : Fin d, Fin (ν j + 1),
          ∏ j : Fin d, (MvPolynomial.C (c j (β j)) *
            (Polynomial.Chebyshev.T ℝ (β j)).aeval (MvPolynomial.X j)) := Fintype.prod_sum _
    _ = ∑ β : ∀ j : Fin d, Fin (ν j + 1),
          (∏ j : Fin d, c j (β j)) • Polynomial.Chebyshev.mvChebyshev ℝ (fun j ↦ (β j).val) :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.prod_mul_distrib, ← map_prod, MvPolynomial.smul_eq_C_mul,
              Polynomial.Chebyshev.mvChebyshev_def]
  dsimp only; rw [hmon]
  exact Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _ <|
    Submodule.subset_span ⟨fun j ↦ (β j).val,
      hA.mem_of_le hν fun j ↦ Nat.lt_succ_iff.mp (β j).isLt, rfl⟩

/-- Bundled $\mathbb{R}$-basis of `LowerGrid.polySpace A` formed by $\{\Psi_\alpha\}_{\alpha \in A}$
for any finite lower set $A \subset \mathbb{N}^d$. -/
@[expose] noncomputable def mvChebyshevPolySpaceBasis {d : ℕ} {A : Finset (Fin d → ℕ)}
    (hA : LowerGrid.IsLowerFinset A) : Module.Basis A ℝ (LowerGrid.polySpace A) :=
  Module.Basis.mk
    (v := fun α : A ↦ ⟨Polynomial.Chebyshev.mvChebyshev ℝ α.1, mvChebyshev_mem_polySpace hA α.2⟩)
    (LinearIndependent.of_comp (LowerGrid.polySpace A).subtype
      (linearIndependent_mvChebyshev_finset A))
    (fun q _ ↦ by
      have hq : (q : MvPolynomial (Fin d) ℝ) ∈
          Submodule.span ℝ (Polynomial.Chebyshev.mvChebyshev ℝ '' (A : Set (Fin d → ℕ))) := by
        rw [span_mvChebyshev_eq_polySpace hA]; exact q.2
      have himg : Polynomial.Chebyshev.mvChebyshev ℝ '' (A : Set (Fin d → ℕ)) =
          (LowerGrid.polySpace A).subtype ''
            Set.range (fun α : A ↦
              (⟨Polynomial.Chebyshev.mvChebyshev ℝ α.1, mvChebyshev_mem_polySpace hA α.2⟩ :
                LowerGrid.polySpace A)) := by
        ext p
        simp only [Set.mem_image, Finset.mem_coe, Set.mem_range, Submodule.coe_subtype,
          Subtype.exists]
        exact ⟨fun ⟨α, hα, hp⟩ ↦ ⟨_, mvChebyshev_mem_polySpace hA hα, ⟨α, hα, rfl⟩, hp⟩,
          fun ⟨_, _, ⟨α, hα, hsub⟩, hp⟩ ↦ ⟨α, hα, (congr_arg Subtype.val hsub).trans hp⟩⟩
      rw [himg, ← Submodule.map_span] at hq
      rcases hq with ⟨y, hy, hyq⟩; exact Subtype.ext hyq ▸ hy)

@[simp, grind =]
theorem coe_mvChebyshevPolySpaceBasis_apply {d : ℕ} {A : Finset (Fin d → ℕ)}
    (hA : LowerGrid.IsLowerFinset A) (α : A) :
    ((mvChebyshevPolySpaceBasis hA α : LowerGrid.polySpace A) : MvPolynomial (Fin d) ℝ) =
      Polynomial.Chebyshev.mvChebyshev ℝ α.1 := by simp [mvChebyshevPolySpaceBasis]

/-- Smolyak Chebyshev span equivalence:
$\mathrm{span}_{\mathbb{R}}\{\Psi_\alpha : \alpha \in \mathcal{P}_{d, \kappa}\} =
\Pi_{\mathcal{P}_{d, \kappa}}$. -/
theorem span_mvChebyshev_smolyakPolyIdxSet (d κ : ℕ) :
    Submodule.span ℝ
        (Polynomial.Chebyshev.mvChebyshev ℝ '' (smolyakPolyIdxSet d κ : Set (Fin d → ℕ))) =
      LowerGrid.polySpace (smolyakPolyIdxSet d κ) :=
  span_mvChebyshev_eq_polySpace (isLowerFinset_smolyakPolyIdxSet d κ)

/-- Analytic coordinate partial derivative of a multivariate polynomial: differentiating
$s \mapsto q(x[i \mapsto s])$ at $s = x_i$ yields $(\partial_{X_i} q)(x)$. -/
theorem hasDerivAt_eval_update {d : ℕ} (q : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun s : ℝ ↦ MvPolynomial.eval (Function.update x i s) q)
      (MvPolynomial.eval x (MvPolynomial.pderiv i q)) (x i) := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.eval_C, MvPolynomial.pderiv_C] using hasDerivAt_const (x i) a
  | add p r hp hr => simpa only [map_add] using hp.fun_add hr
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.eval_X, Derivation.leibniz, MvPolynomial.pderiv_X,
      Pi.single_apply, smul_eq_mul, map_add]
    by_cases hji : j = i
    · subst hji
      have hX : HasDerivAt (fun s : ℝ ↦ Function.update x j s j) 1 (x j) := by
        simpa only [Function.update_self] using hasDerivAt_id' (x j)
      have hmul := hp.fun_mul hX
      rw [Function.update_eq_self, show MvPolynomial.eval x (MvPolynomial.pderiv j p) * x j +
          MvPolynomial.eval x p * 1 = MvPolynomial.eval x p * MvPolynomial.eval x 1 +
          x j * MvPolynomial.eval x (MvPolynomial.pderiv j p) by rw [map_one]; ring] at hmul
      simpa only [↓reduceIte, map_mul, MvPolynomial.eval_X] using hmul
    · have hX : HasDerivAt (fun s : ℝ ↦ Function.update x i s j) 0 (x i) := by
        simpa only [Function.update_of_ne hji] using hasDerivAt_const (x i) (x j)
      have hmul := hp.fun_mul hX
      rw [Function.update_eq_self, show MvPolynomial.eval x (MvPolynomial.pderiv i p) * x j +
          MvPolynomial.eval x p * 0 = MvPolynomial.eval x p * MvPolynomial.eval x 0 +
          x j * MvPolynomial.eval x (MvPolynomial.pderiv i p) by rw [map_zero]; ring] at hmul
      simpa only [hji, ↓reduceIte, map_mul, MvPolynomial.eval_X] using hmul

/-- Coordinate `deriv` identity for `MvPolynomial.eval`. -/
theorem deriv_eval_update {d : ℕ} (q : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) (i : Fin d) :
    deriv (fun s : ℝ ↦ MvPolynomial.eval (Function.update x i s) q) (x i) =
      MvPolynomial.eval x (MvPolynomial.pderiv i q) :=
  (hasDerivAt_eval_update q x i).deriv

/-! ### 3. Collocation matrices, unconditional unisolvency, and spectral differentiation -/

/-- The Smolyak Chebyshev collocation matrix $M$ with entries
$M_{\nu, \alpha} = \Psi_\alpha(\boldsymbol{\xi}_\nu)$. -/
@[expose] noncomputable def collocationMatrix (d κ : ℕ) :
    Matrix (smolyakPolyIdxSet d κ) (smolyakPolyIdxSet d κ) ℝ :=
  Matrix.of fun ν α ↦
    MvPolynomial.eval (ccSmolyakNode ν.1) (Polynomial.Chebyshev.mvChebyshev ℝ α.1)

theorem collocationMatrix_def (d κ : ℕ) :
    collocationMatrix d κ = Matrix.of fun ν α ↦
      MvPolynomial.eval (ccSmolyakNode ν.1) (Polynomial.Chebyshev.mvChebyshev ℝ α.1) := rfl

@[simp, grind =] theorem collocationMatrix_apply {d κ : ℕ} (ν α : smolyakPolyIdxSet d κ) :
    collocationMatrix d κ ν α =
      MvPolynomial.eval (ccSmolyakNode ν.1) (Polynomial.Chebyshev.mvChebyshev ℝ α.1) := rfl

/-- The $i$-th Smolyak Chebyshev partial-derivative collocation matrix $G_i$. -/
@[expose] noncomputable def derivCollocationMatrix (d κ : ℕ) (i : Fin d) :
    Matrix (smolyakPolyIdxSet d κ) (smolyakPolyIdxSet d κ) ℝ :=
  Matrix.of fun ν α ↦
    MvPolynomial.eval (ccSmolyakNode ν.1)
      (MvPolynomial.pderiv i (Polynomial.Chebyshev.mvChebyshev ℝ α.1))

theorem derivCollocationMatrix_def (d κ : ℕ) (i : Fin d) :
    derivCollocationMatrix d κ i = Matrix.of fun ν α ↦
      MvPolynomial.eval (ccSmolyakNode ν.1)
        (MvPolynomial.pderiv i (Polynomial.Chebyshev.mvChebyshev ℝ α.1)) := rfl

@[simp, grind =]
theorem derivCollocationMatrix_apply {d κ : ℕ} (i : Fin d) (ν α : smolyakPolyIdxSet d κ) :
    derivCollocationMatrix d κ i ν α =
      MvPolynomial.eval (ccSmolyakNode ν.1)
        (MvPolynomial.pderiv i (Polynomial.Chebyshev.mvChebyshev ℝ α.1)) := rfl

/-- Analytic 1D directional derivative representation of
`PaperLib.SparseGrid.derivCollocationMatrix` entries. -/
theorem derivCollocationMatrix_apply_eq_deriv {d κ : ℕ} (i : Fin d)
    (ν α : smolyakPolyIdxSet d κ) :
    derivCollocationMatrix d κ i ν α =
      deriv (fun s : ℝ ↦ MvPolynomial.eval (Function.update (ccSmolyakNode ν.1) i s)
        (Polynomial.Chebyshev.mvChebyshev ℝ α.1)) (ccSmolyakNode ν.1 i) :=
  (deriv_eval_update _ _ _).symm

/-- The $\beta$-th cardinal Lagrange basis polynomial $\mathcal{L}_\beta \in
\Pi_{\mathcal{P}_{d, \kappa}}$ at the Smolyak sparse grid. -/
@[expose] noncomputable def smolyakLagrangeBasis {d κ : ℕ} (β : smolyakPolyIdxSet d κ) :
    MvPolynomial (Fin d) ℝ := by
  classical
  exact LowerGrid.lowerInterpPoly (fun _ : Fin d ↦ ccHierNodeSeq) (smolyakPolyIdxSet d κ)
    (fun x ↦ if x = ccSmolyakNode β.1 then 1 else 0)

theorem smolyakLagrangeBasis_def {d κ : ℕ} (β : smolyakPolyIdxSet d κ) :
    smolyakLagrangeBasis β = (by
      classical
      exact LowerGrid.lowerInterpPoly (fun _ : Fin d ↦ ccHierNodeSeq) (smolyakPolyIdxSet d κ)
        (fun x ↦ if x = ccSmolyakNode β.1 then 1 else 0)) := rfl

/-- Every cardinal Lagrange basis polynomial `PaperLib.SparseGrid.smolyakLagrangeBasis` belongs to
$\Pi_{\mathcal{P}_{d, \kappa}}$. -/
theorem smolyakLagrangeBasis_mem_polySpace {d κ : ℕ} (β : smolyakPolyIdxSet d κ) :
    smolyakLagrangeBasis β ∈ LowerGrid.polySpace (smolyakPolyIdxSet d κ) := by
  classical
  exact LowerGrid.lowerInterpPoly_mem_polySpace (fun _ : Fin d ↦ ccHierNodeSeq)
    (isLowerFinset_smolyakPolyIdxSet d κ) _

@[simp, grind =]
theorem eval_smolyakLagrangeBasis_node {d κ : ℕ} (β ν : smolyakPolyIdxSet d κ) :
    MvPolynomial.eval (ccSmolyakNode ν.1) (smolyakLagrangeBasis β) =
      if ν = β then 1 else 0 := by
  classical
  rw [smolyakLagrangeBasis_def]
  have heval := LowerGrid.lowerInterpPoly_eval_node (p := fun _ : Fin d ↦ ccHierNodeSeq)
    (fun _ ↦ injective_ccHierNodeSeq) (isLowerFinset_smolyakPolyIdxSet d κ)
    (fun x ↦ if x = ccSmolyakNode β.1 then 1 else 0) ν.2
  change MvPolynomial.eval (fun j ↦ ccHierNodeSeq (ν.1 j)) _ = _
  rw [heval]
  have hiff : (fun j ↦ ccHierNodeSeq (ν.1 j)) = ccSmolyakNode β.1 ↔ ν = β :=
    ⟨fun h ↦ Subtype.ext (injective_ccSmolyakNode d h), fun h ↦ by subst h; rfl⟩
  simp [hiff]

/-- Exact cardinal Lagrange expansion of any $q \in \Pi_{\mathcal{P}_{d, \kappa}}$. -/
theorem eq_sum_eval_smul_smolyakLagrangeBasis {d κ : ℕ} {q : MvPolynomial (Fin d) ℝ}
    (hq : q ∈ LowerGrid.polySpace (smolyakPolyIdxSet d κ)) :
    q = ∑ β : smolyakPolyIdxSet d κ,
      MvPolynomial.eval (ccSmolyakNode β.1) q • smolyakLagrangeBasis β := by
  have hrhs_mem : (∑ β : smolyakPolyIdxSet d κ,
      MvPolynomial.eval (ccSmolyakNode β.1) q • smolyakLagrangeBasis β) ∈
      LowerGrid.polySpace (smolyakPolyIdxSet d κ) :=
    Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _ (smolyakLagrangeBasis_mem_polySpace β)
  exact (LowerGrid.lowerInterpPoly_unique (p := fun _ : Fin d ↦ ccHierNodeSeq)
    (fun _ ↦ injective_ccHierNodeSeq) (isLowerFinset_smolyakPolyIdxSet d κ)
    (f := fun x ↦ MvPolynomial.eval x q) hq (fun _ _ ↦ rfl)).trans
    (LowerGrid.lowerInterpPoly_unique (p := fun _ : Fin d ↦ ccHierNodeSeq)
      (fun _ ↦ injective_ccHierNodeSeq) (isLowerFinset_smolyakPolyIdxSet d κ)
      (f := fun x ↦ MvPolynomial.eval x q) hrhs_mem fun ν hν ↦ by
        let ν' : smolyakPolyIdxSet d κ := ⟨ν, hν⟩
        change MvPolynomial.eval (ccSmolyakNode ν'.1) _ = MvPolynomial.eval (ccSmolyakNode ν'.1) q
        rw [map_sum]; simp [MvPolynomial.smul_eq_C_mul]).symm

/-- The $i$-th nodal spectral differentiation matrix $D_i$. -/
@[expose] noncomputable def nodalDiffMatrix (d κ : ℕ) (i : Fin d) :
    Matrix (smolyakPolyIdxSet d κ) (smolyakPolyIdxSet d κ) ℝ :=
  Matrix.of fun ν β ↦
    MvPolynomial.eval (ccSmolyakNode ν.1) (MvPolynomial.pderiv i (smolyakLagrangeBasis β))

theorem nodalDiffMatrix_def (d κ : ℕ) (i : Fin d) :
    nodalDiffMatrix d κ i = Matrix.of fun ν β ↦
      MvPolynomial.eval (ccSmolyakNode ν.1)
        (MvPolynomial.pderiv i (smolyakLagrangeBasis β)) := rfl

@[simp, grind =] theorem nodalDiffMatrix_apply {d κ : ℕ} (i : Fin d) (ν β : smolyakPolyIdxSet d κ) :
    nodalDiffMatrix d κ i ν β =
      MvPolynomial.eval (ccSmolyakNode ν.1) (MvPolynomial.pderiv i (smolyakLagrangeBasis β)) := rfl

private lemma eval_sum_smul_mvChebyshev {d κ : ℕ} (w : smolyakPolyIdxSet d κ → ℝ)
    (ν : smolyakPolyIdxSet d κ) :
    MvPolynomial.eval (ccSmolyakNode ν.1)
        (∑ α : smolyakPolyIdxSet d κ, w α • Polynomial.Chebyshev.mvChebyshev ℝ α.1) =
      (collocationMatrix d κ *ᵥ w) ν := by
  rw [map_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, collocationMatrix_apply, mul_comm]

/-- Trivial kernel of `PaperLib.SparseGrid.collocationMatrix`: $M w = 0$ implies $w = 0$. -/
theorem eq_zero_of_collocationMatrix_mulVec_eq_zero {d κ : ℕ} {w : smolyakPolyIdxSet d κ → ℝ}
    (hw : collocationMatrix d κ *ᵥ w = 0) : w = 0 := by
  let q : MvPolynomial (Fin d) ℝ :=
    ∑ α : smolyakPolyIdxSet d κ, w α • Polynomial.Chebyshev.mvChebyshev ℝ α.1
  have hq_mem : q ∈ LowerGrid.polySpace (smolyakPolyIdxSet d κ) :=
    Submodule.sum_mem _ fun α _ ↦
      Submodule.smul_mem _ _ (mvChebyshev_mem_polySpace (isLowerFinset_smolyakPolyIdxSet d κ) α.2)
  have hq_eval : ∀ ν ∈ smolyakPolyIdxSet d κ,
      MvPolynomial.eval (fun j ↦ ccHierNodeSeq (ν j)) q = (0 : (Fin d → ℝ) → ℝ)
        (fun j ↦ ccHierNodeSeq (ν j)) := fun ν hν ↦ by
    change MvPolynomial.eval (ccSmolyakNode (⟨ν, hν⟩ : smolyakPolyIdxSet d κ).1) q = 0
    rw [eval_sum_smul_mvChebyshev, hw]; rfl
  have hq0 : q = 0 :=
    (LowerGrid.lowerInterpPoly_unique (p := fun _ : Fin d ↦ ccHierNodeSeq)
      (fun _ ↦ injective_ccHierNodeSeq) (isLowerFinset_smolyakPolyIdxSet d κ)
      (f := 0) hq_mem hq_eval).trans
    (LowerGrid.lowerInterpPoly_unique (p := fun _ : Fin d ↦ ccHierNodeSeq)
      (fun _ ↦ injective_ccHierNodeSeq) (isLowerFinset_smolyakPolyIdxSet d κ)
      (f := 0) (q := 0) (Submodule.zero_mem _) (fun _ _ ↦ by simp)).symm
  exact funext <|
    Fintype.linearIndependent_iff.mp (linearIndependent_mvChebyshev_finset (smolyakPolyIdxSet d κ))
      w hq0

/-- **Unconditional nonsingularity of the Smolyak Chebyshev collocation matrix**. -/
theorem det_collocationMatrix_ne_zero (d κ : ℕ) : (collocationMatrix d κ).det ≠ 0 := by
  classical
  intro hdet; obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hw_ne (eq_zero_of_collocationMatrix_mulVec_eq_zero hw0)

/-- **Unconditional invertibility of `PaperLib.SparseGrid.collocationMatrix`**. -/
theorem isUnit_collocationMatrix (d κ : ℕ) : IsUnit (collocationMatrix d κ) := by
  classical exact (Matrix.isUnit_iff_isUnit_det _).mpr (det_collocationMatrix_ne_zero d κ).isUnit

/-- Unique Chebyshev collocation solver equivalence: $M w = h \iff w = M^{-1} h$. -/
theorem collocationMatrix_mulVec_eq_iff (d κ : ℕ) (w h : smolyakPolyIdxSet d κ → ℝ) :
    collocationMatrix d κ *ᵥ w = h ↔
      w = (by classical exact (collocationMatrix d κ)⁻¹ *ᵥ h) := by
  classical
  have hdet := (det_collocationMatrix_ne_zero d κ).isUnit
  exact ⟨fun hEq ↦ by subst hEq; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec],
    fun hEq ↦ by subst hEq; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]⟩

/-- Nodal interpolation property $q(\boldsymbol{\xi}_\nu) = h_\nu$ of
$q = \sum_\alpha (M^{-1} h)_\alpha \Psi_\alpha$. -/
theorem eval_sum_inv_collocationMatrix_mulVec (d κ : ℕ) (h : smolyakPolyIdxSet d κ → ℝ)
    (ν : smolyakPolyIdxSet d κ) :
    MvPolynomial.eval (ccSmolyakNode ν.1)
        (∑ α : smolyakPolyIdxSet d κ,
          (by classical exact ((collocationMatrix d κ)⁻¹ *ᵥ h) : smolyakPolyIdxSet d κ → ℝ) α •
            Polynomial.Chebyshev.mvChebyshev ℝ α.1) = h ν := by
  classical
  rw [eval_sum_smul_mvChebyshev,
    (collocationMatrix_mulVec_eq_iff d κ ((collocationMatrix d κ)⁻¹ *ᵥ h) h).mpr rfl]

/-- Identification of $\sum_\alpha (M^{-1} (f|_{\mathcal{H}}))_\alpha \Psi_\alpha$ with
`LowerGrid.lowerInterpPoly`. -/
theorem sum_inv_collocationMatrix_mulVec_eq_lowerInterpPoly (d κ : ℕ) (f : (Fin d → ℝ) → ℝ) :
    (∑ α : smolyakPolyIdxSet d κ,
        (by classical exact ((collocationMatrix d κ)⁻¹ *ᵥ (fun ν ↦ f (ccSmolyakNode ν.1))) :
          smolyakPolyIdxSet d κ → ℝ) α • Polynomial.Chebyshev.mvChebyshev ℝ α.1) =
      LowerGrid.lowerInterpPoly (fun _ : Fin d ↦ ccHierNodeSeq) (smolyakPolyIdxSet d κ) f := by
  classical
  refine LowerGrid.lowerInterpPoly_unique (p := fun _ : Fin d ↦ ccHierNodeSeq)
    (fun _ ↦ injective_ccHierNodeSeq) (isLowerFinset_smolyakPolyIdxSet d κ)
    (Submodule.sum_mem _ fun α _ ↦
      Submodule.smul_mem _ _ (mvChebyshev_mem_polySpace (isLowerFinset_smolyakPolyIdxSet d κ) α.2))
    fun ν hν ↦ ?_
  change MvPolynomial.eval (ccSmolyakNode ν) _ = f (ccSmolyakNode ν)
  exact eval_sum_inv_collocationMatrix_mulVec d κ (fun μ ↦ f (ccSmolyakNode μ.1)) ⟨ν, hν⟩

/-- **Spectral differentiation matrix factorization**: $G_i = D_i M$. -/
theorem derivCollocationMatrix_eq_nodalDiffMatrix_mul (d κ : ℕ) (i : Fin d) :
    derivCollocationMatrix d κ i =
      (by classical exact nodalDiffMatrix d κ i * collocationMatrix d κ) := by
  classical
  ext ν α; rw [derivCollocationMatrix_apply, Matrix.mul_apply]
  conv_lhs => rw [eq_sum_eval_smul_smolyakLagrangeBasis
    (mvChebyshev_mem_polySpace (isLowerFinset_smolyakPolyIdxSet d κ) α.2)]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Derivation.map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
    nodalDiffMatrix_apply, collocationMatrix_apply, mul_comm]

/-- Explicit nodal spectral differentiation matrix formula $D_i = G_i M^{-1}$. -/
theorem nodalDiffMatrix_eq_derivCollocationMatrix_mul_inv (d κ : ℕ) (i : Fin d) :
    nodalDiffMatrix d κ i =
      (by classical exact derivCollocationMatrix d κ i * (collocationMatrix d κ)⁻¹) := by
  classical
  rw [derivCollocationMatrix_eq_nodalDiffMatrix_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (det_collocationMatrix_ne_zero d κ).isUnit, Matrix.mul_one]

/-- Nodal evaluation of coordinate partial derivatives: for $q = \sum_\alpha w_\alpha \Psi_\alpha$
and $v = M w$, the nodal values of $\partial_{X_i} q$ equal $G_i w = D_i v$. -/
theorem derivCollocationMatrix_mulVec_apply (d κ : ℕ) (i : Fin d)
    (w : smolyakPolyIdxSet d κ → ℝ) (ν : smolyakPolyIdxSet d κ) :
    (derivCollocationMatrix d κ i *ᵥ w) ν =
      MvPolynomial.eval (ccSmolyakNode ν.1)
        (MvPolynomial.pderiv i
          (∑ α : smolyakPolyIdxSet d κ, w α • Polynomial.Chebyshev.mvChebyshev ℝ α.1)) ∧
      (derivCollocationMatrix d κ i *ᵥ w) ν =
        (by classical exact (nodalDiffMatrix d κ i *ᵥ (collocationMatrix d κ *ᵥ w)) ν) := by
  classical
  refine ⟨?_, by rw [derivCollocationMatrix_eq_nodalDiffMatrix_mul, Matrix.mulVec_mulVec]⟩
  rw [map_sum, map_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Derivation.map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
    derivCollocationMatrix_apply, mul_comm]

/-- Non-degeneracy witness: whenever $d \ge 1$ and $\kappa \ge 1$, `collocationMatrix d κ ≠ 1`. -/
theorem collocationMatrix_ne_one {d κ : ℕ} (hd : 1 ≤ d) (hκ : 1 ≤ κ) :
    collocationMatrix d κ ≠ (by classical exact 1) := by
  classical
  intro hEq
  let α₀ : smolyakPolyIdxSet d κ := ⟨0, zero_mem_smolyakPolyIdxSet d κ⟩
  let ν₁ : smolyakPolyIdxSet d κ :=
    ⟨Pi.single ⟨0, hd⟩ 1, single_one_mem_smolyakPolyIdxSet hκ ⟨0, hd⟩⟩
  have hne : ν₁ ≠ α₀ := fun h ↦ by
    have := congr_fun (congr_arg Subtype.val h) ⟨0, hd⟩; simp [ν₁, α₀] at this
  have hval := congr_fun (congr_fun hEq ν₁) α₀
  rw [collocationMatrix_apply, Matrix.one_apply_ne hne] at hval; simp [α₀] at hval

/-! ### 4. Affine hyperrectangle rescaling of collocation operators -/

/-- Coordinatewise affine map $\phi : \mathbb{R}^d \to \mathbb{R}^d$ mapping $[-1, 1]^d$ onto
$\prod_{i=1}^d [L_i, U_i]$ via $\phi_i(\hat{x}_i) = \frac{U_i - L_i}{2}(\hat{x}_i + 1) + L_i$. -/
@[expose] noncomputable def affineBoxToReal {d : ℕ} (L U xhat : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ (U i - L i) / 2 * (xhat i + 1) + L i

theorem affineBoxToReal_def {d : ℕ} (L U xhat : Fin d → ℝ) :
    affineBoxToReal L U xhat = fun i ↦ (U i - L i) / 2 * (xhat i + 1) + L i := rfl

@[simp, grind =] theorem affineBoxToReal_apply {d : ℕ} (L U xhat : Fin d → ℝ) (i : Fin d) :
    affineBoxToReal L U xhat i = (U i - L i) / 2 * (xhat i + 1) + L i := rfl

/-- Coordinatewise inverse affine map $\phi^{-1} : \mathbb{R}^d \to \mathbb{R}^d$ given by
$\phi_i^{-1}(x_i) = \frac{2(x_i - L_i)}{U_i - L_i} - 1$. -/
@[expose] noncomputable def affineRealToBox {d : ℕ} (L U x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ 2 * (x i - L i) / (U i - L i) - 1

theorem affineRealToBox_def {d : ℕ} (L U x : Fin d → ℝ) :
    affineRealToBox L U x = fun i ↦ 2 * (x i - L i) / (U i - L i) - 1 := rfl

@[simp, grind =] theorem affineRealToBox_apply {d : ℕ} (L U x : Fin d → ℝ) (i : Fin d) :
    affineRealToBox L U x i = 2 * (x i - L i) / (U i - L i) - 1 := rfl

@[simp, grind =]
theorem affineRealToBox_affineBoxToReal {d : ℕ} {L U : Fin d → ℝ} (hLU : ∀ i : Fin d, L i < U i)
    (xhat : Fin d → ℝ) : affineRealToBox L U (affineBoxToReal L U xhat) = xhat := by
  funext i; have hne : U i - L i ≠ 0 := sub_ne_zero.mpr (hLU i).ne'
  simp only [affineRealToBox_apply, affineBoxToReal_apply]; field_simp; ring

@[simp, grind =]
theorem affineBoxToReal_affineRealToBox {d : ℕ} {L U : Fin d → ℝ} (hLU : ∀ i : Fin d, L i < U i)
    (x : Fin d → ℝ) : affineBoxToReal L U (affineRealToBox L U x) = x := by
  funext i; have hne : U i - L i ≠ 0 := sub_ne_zero.mpr (hLU i).ne'
  simp only [affineBoxToReal_apply, affineRealToBox_apply]; field_simp; ring

/-- Bundled bijection $\mathbb{R}^d \simeq \mathbb{R}^d$ induced by
`PaperLib.SparseGrid.affineBoxToReal` and `PaperLib.SparseGrid.affineRealToBox` when $L_i < U_i$
for all $i$. -/
@[expose] noncomputable def affineBoxEquiv {d : ℕ} {L U : Fin d → ℝ}
    (hLU : ∀ i : Fin d, L i < U i) :
    (Fin d → ℝ) ≃ (Fin d → ℝ) where
  toFun := affineBoxToReal L U
  invFun := affineRealToBox L U
  left_inv := affineRealToBox_affineBoxToReal hLU
  right_inv := affineBoxToReal_affineRealToBox hLU

@[simp, grind =] theorem affineBoxEquiv_apply {d : ℕ} {L U : Fin d → ℝ}
    (hLU : ∀ i : Fin d, L i < U i) (xhat : Fin d → ℝ) :
    affineBoxEquiv hLU xhat = affineBoxToReal L U xhat := rfl

@[simp, grind =] theorem affineBoxEquiv_symm_apply {d : ℕ} {L U : Fin d → ℝ}
    (hLU : ∀ i : Fin d, L i < U i) (x : Fin d → ℝ) :
    (affineBoxEquiv hLU).symm x = affineRealToBox L U x := rfl

/-- `PaperLib.SparseGrid.affineBoxToReal` maps $0 \in \mathbb{R}^d$ to the midpoint
$(L + U) / 2$. -/
theorem affineBoxToReal_zero {d : ℕ} (L U : Fin d → ℝ) :
    affineBoxToReal L U 0 = fun i ↦ (L i + U i) / 2 := by
  funext i; simp only [affineBoxToReal_apply, Pi.zero_apply]; ring

/-- On the centered box $[x_0 - r, x_0 + r]$, `PaperLib.SparseGrid.affineBoxToReal` maps $0$ to
$x_0$. -/
theorem affineBoxToReal_sub_add_zero {d : ℕ} (x₀ r : Fin d → ℝ) :
    affineBoxToReal (fun i ↦ x₀ i - r i) (fun i ↦ x₀ i + r i) 0 = x₀ := by
  rw [affineBoxToReal_zero]; funext i; ring

/-- `PaperLib.SparseGrid.affineBoxToReal` maps $[-1, 1]^d$ bijectively onto
$\prod_{i=1}^d [L_i, U_i]$. -/
theorem bijOn_affineBoxToReal_Icc {d : ℕ} {L U : Fin d → ℝ} (hLU : ∀ i : Fin d, L i < U i) :
    Set.BijOn (affineBoxToReal L U)
      {xhat : Fin d → ℝ | ∀ i, xhat i ∈ Set.Icc (-1 : ℝ) 1}
      {x : Fin d → ℝ | ∀ i, x i ∈ Set.Icc (L i) (U i)} := by
  refine ⟨fun xhat hx i ↦ ?_, (affineBoxEquiv hLU).injective.injOn, fun x hx ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hx i; have hpos : 0 < U i - L i := sub_pos.mpr (hLU i)
    refine ⟨?_, ?_⟩ <;> simp only [affineBoxToReal_apply] <;> nlinarith
  · refine ⟨affineRealToBox L U x, fun i ↦ ?_, affineBoxToReal_affineRealToBox hLU x⟩
    obtain ⟨h1, h2⟩ := hx i; have hpos : 0 < U i - L i := sub_pos.mpr (hLU i)
    simp only [affineRealToBox_apply, Set.mem_Icc]
    exact ⟨by rw [le_sub_iff_add_le, neg_add_cancel, div_nonneg_iff]; exact Or.inl ⟨by linarith,
      hpos.le⟩, by rw [sub_le_iff_le_add, div_le_iff₀ hpos]; linarith⟩

/-- Transplanted Smolyak sparse-grid node
$\tilde{\boldsymbol{\xi}}_\nu = \phi(\boldsymbol{\xi}_\nu)$ in $\prod_{i=1}^d [L_i, U_i]$. -/
@[expose] noncomputable def rescaledSmolyakNode {d : ℕ} (L U : Fin d → ℝ) (ν : Fin d → ℕ) :
    Fin d → ℝ :=
  affineBoxToReal L U (ccSmolyakNode ν)

theorem rescaledSmolyakNode_def {d : ℕ} (L U : Fin d → ℝ) (ν : Fin d → ℕ) :
    rescaledSmolyakNode L U ν = affineBoxToReal L U (ccSmolyakNode ν) := rfl

@[simp, grind =] theorem rescaledSmolyakNode_apply {d : ℕ} (L U : Fin d → ℝ) (ν : Fin d → ℕ)
    (i : Fin d) : rescaledSmolyakNode L U ν i = (U i - L i) / 2 * (ccSmolyakNode ν i + 1) + L i :=
  rfl

/-- Every coordinate $i$ of `PaperLib.SparseGrid.rescaledSmolyakNode` lies in $[L_i, U_i]$ when
$L_i < U_i$. -/
theorem rescaledSmolyakNode_mem_Icc {d : ℕ} {L U : Fin d → ℝ} (hLU : ∀ i : Fin d, L i < U i)
    (ν : Fin d → ℕ) (i : Fin d) : rescaledSmolyakNode L U ν i ∈ Set.Icc (L i) (U i) :=
  (bijOn_affineBoxToReal_Icc hLU).mapsTo (fun j ↦ ccSmolyakNode_mem_Icc ν j) i

/-- Transplanted tensor-product Chebyshev basis function
$\widetilde{\Psi}_\alpha(x) = \Psi_\alpha(\phi^{-1}(x))$ on $\mathbb{R}^d$. -/
@[expose] noncomputable def rescaledChebyshevFun {d : ℕ} (L U : Fin d → ℝ) (α : Fin d → ℕ)
    (x : Fin d → ℝ) : ℝ :=
  MvPolynomial.eval (affineRealToBox L U x) (Polynomial.Chebyshev.mvChebyshev ℝ α)

theorem rescaledChebyshevFun_def {d : ℕ} (L U : Fin d → ℝ) (α : Fin d → ℕ) (x : Fin d → ℝ) :
    rescaledChebyshevFun L U α x =
      MvPolynomial.eval (affineRealToBox L U x) (Polynomial.Chebyshev.mvChebyshev ℝ α) := rfl

@[simp, grind =]
theorem rescaledChebyshevFun_apply {d : ℕ} (L U : Fin d → ℝ) (α : Fin d → ℕ) (x : Fin d → ℝ) :
    rescaledChebyshevFun L U α x =
      ∏ j : Fin d, (Polynomial.Chebyshev.T ℝ (α j)).eval (2 * (x j - L j) / (U j - L j) - 1) := by
  rw [rescaledChebyshevFun_def, Polynomial.Chebyshev.eval_mvChebyshev]; rfl

/-- Transplanted Smolyak Chebyshev collocation matrix $\tilde{M}$ on $\prod_{i=1}^d [L_i, U_i]$. -/
@[expose] noncomputable def rescaledCollocationMatrix (d κ : ℕ) (L U : Fin d → ℝ) :
    Matrix (smolyakPolyIdxSet d κ) (smolyakPolyIdxSet d κ) ℝ :=
  Matrix.of fun ν α ↦ rescaledChebyshevFun L U α.1 (rescaledSmolyakNode L U ν.1)

theorem rescaledCollocationMatrix_def (d κ : ℕ) (L U : Fin d → ℝ) :
    rescaledCollocationMatrix d κ L U =
      Matrix.of fun ν α ↦ rescaledChebyshevFun L U α.1 (rescaledSmolyakNode L U ν.1) := rfl

@[simp, grind =] theorem rescaledCollocationMatrix_apply {d κ : ℕ} (L U : Fin d → ℝ)
    (ν α : smolyakPolyIdxSet d κ) : rescaledCollocationMatrix d κ L U ν α =
      rescaledChebyshevFun L U α.1 (rescaledSmolyakNode L U ν.1) := rfl

/-- Transplanted Smolyak Chebyshev partial-derivative collocation matrix $\tilde{G}_i$ on
$\prod_{i=1}^d [L_i, U_i]$. -/
@[expose] noncomputable def rescaledDerivCollocationMatrix (d κ : ℕ) (L U : Fin d → ℝ) (i : Fin d) :
    Matrix (smolyakPolyIdxSet d κ) (smolyakPolyIdxSet d κ) ℝ :=
  Matrix.of fun ν α ↦
    deriv (fun s : ℝ ↦
      rescaledChebyshevFun L U α.1 (Function.update (rescaledSmolyakNode L U ν.1) i s))
      (rescaledSmolyakNode L U ν.1 i)

theorem rescaledDerivCollocationMatrix_def (d κ : ℕ) (L U : Fin d → ℝ) (i : Fin d) :
    rescaledDerivCollocationMatrix d κ L U i = Matrix.of fun ν α ↦
      deriv (fun s : ℝ ↦
        rescaledChebyshevFun L U α.1 (Function.update (rescaledSmolyakNode L U ν.1) i s))
        (rescaledSmolyakNode L U ν.1 i) := rfl

@[simp, grind =] theorem rescaledDerivCollocationMatrix_apply {d κ : ℕ} (L U : Fin d → ℝ)
    (i : Fin d) (ν α : smolyakPolyIdxSet d κ) : rescaledDerivCollocationMatrix d κ L U i ν α =
      deriv (fun s : ℝ ↦
        rescaledChebyshevFun L U α.1 (Function.update (rescaledSmolyakNode L U ν.1) i s))
        (rescaledSmolyakNode L U ν.1 i) := rfl

/-- **Affine invariance of the Chebyshev collocation matrix**: $\tilde{M} = M$. -/
theorem rescaledCollocationMatrix_eq (d κ : ℕ) {L U : Fin d → ℝ}
    (hLU : ∀ i : Fin d, L i < U i) :
    rescaledCollocationMatrix d κ L U = collocationMatrix d κ := by
  ext ν α
  rw [rescaledCollocationMatrix_apply, rescaledChebyshevFun_def, rescaledSmolyakNode_def,
    affineRealToBox_affineBoxToReal hLU, collocationMatrix_apply]

/-- **Affine scaling of Chebyshev partial-derivative collocation matrices**:
$\tilde{G}_i = \frac{2}{U_i - L_i}\, G_i$. -/
theorem rescaledDerivCollocationMatrix_eq (d κ : ℕ) {L U : Fin d → ℝ}
    (hLU : ∀ j : Fin d, L j < U j) (i : Fin d) :
    rescaledDerivCollocationMatrix d κ L U i =
      (2 / (U i - L i)) • derivCollocationMatrix d κ i := by
  ext ν α
  rw [rescaledDerivCollocationMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    derivCollocationMatrix_apply]
  let x := rescaledSmolyakNode L U ν.1
  have hfun : (fun s : ℝ ↦ rescaledChebyshevFun L U α.1 (Function.update x i s)) =
      (fun u : ℝ ↦ MvPolynomial.eval (Function.update (ccSmolyakNode ν.1) i u)
        (Polynomial.Chebyshev.mvChebyshev ℝ α.1)) ∘
        (fun s : ℝ ↦ 2 * (s - L i) / (U i - L i) - 1) := by
    funext s; rw [Function.comp_apply, rescaledChebyshevFun_def]
    have hpt : affineRealToBox L U (Function.update x i s) =
        Function.update (ccSmolyakNode ν.1) i (2 * (s - L i) / (U i - L i) - 1) := by
      funext j; by_cases hji : j = i
      · subst hji; simp
      · simpa only [Function.update_of_ne hji, affineRealToBox_apply, x, rescaledSmolyakNode_def]
          using congr_fun (affineRealToBox_affineBoxToReal hLU (ccSmolyakNode ν.1)) j
    rw [hpt]
  have haff_at : 2 * (x i - L i) / (U i - L i) - 1 = ccSmolyakNode ν.1 i := by
    simpa [x, rescaledSmolyakNode_def] using
      congr_fun (affineRealToBox_affineBoxToReal hLU (ccSmolyakNode ν.1)) i
  have haff_deriv : HasDerivAt (fun s : ℝ ↦ 2 * (s - L i) / (U i - L i) - 1)
      (2 / (U i - L i)) (x i) := by
    rw [show (fun s : ℝ ↦ 2 * (s - L i) / (U i - L i) - 1) =
        fun s : ℝ ↦ (2 / (U i - L i)) * s - (2 * L i / (U i - L i) + 1) by funext s; ring]
    simpa only [mul_one] using ((hasDerivAt_id' (x i)).const_mul (2 / (U i - L i))).sub_const
      (2 * L i / (U i - L i) + 1)
  have hpoly_deriv : HasDerivAt
      (fun u : ℝ ↦ MvPolynomial.eval (Function.update (ccSmolyakNode ν.1) i u)
        (Polynomial.Chebyshev.mvChebyshev ℝ α.1))
      (MvPolynomial.eval (ccSmolyakNode ν.1)
        (MvPolynomial.pderiv i (Polynomial.Chebyshev.mvChebyshev ℝ α.1)))
      (2 * (x i - L i) / (U i - L i) - 1) := by
    rw [haff_at]
    exact hasDerivAt_eval_update (Polynomial.Chebyshev.mvChebyshev ℝ α.1) (ccSmolyakNode ν.1) i
  have hcomp := hpoly_deriv.comp (x i) haff_deriv
  rw [← hfun] at hcomp
  rw [hcomp.deriv, mul_comm]

end PaperLib.SparseGrid
