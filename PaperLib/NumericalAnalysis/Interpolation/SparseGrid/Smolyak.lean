module

public import PaperLib.NumericalAnalysis.Interpolation.SparseGrid.ClenshawCurtis
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Smolyak Sparse Grids and Hierarchical Combination

This module develops multidimensional Smolyak sparse grids over general and nested one-dimensional
node hierarchies, contrasting them against full $m$-point uniform tensor grids on bounded
hyperrectangles $\prod_{r} [a_r, b_r] \subset \mathbb{R}^d$.

Given a one-dimensional node hierarchy $X : \mathbb{N} \to \mathrm{Finset}\,\mathbb{R}$, the
level-$q$ Smolyak sparse grid in dimension $d$ takes the union of anisotropic Cartesian product
cells $\prod_r X(\alpha_r)$ over the total-level multi-index simplex
$\Lambda(d, q) = \{\alpha \in \mathbb{N}^d : \sum_r \alpha_r \le q\}$. Whenever $X$ is nested
(`Monotone X`), the overlapping union partitions canonically into pairwise disjoint Cartesian
products of one-dimensional hierarchical surpluses, yielding an exact algebraic cardinality formula
and closed-form dimension polynomials at low levels for the Clenshaw–Curtis Smolyak hierarchy. On
the operator side, we establish mixed tensor-product exactness and the signed binomial Smolyak
combination formula both for linear operators on $d$-fold tensor products
$\bigotimes_r V_r \to \bigotimes_r W_r$ and for scalar/ring-valued factorizable functionals.

## Main declarations

* `PaperLib.SmolyakCollocation.smolyakSimplex`: the $d$-dimensional total-level multi-index simplex
  $\{\alpha : \mathrm{Fin}\,d \to \mathbb{N} \mid \sum_r \alpha_r \le q\}$, with membership
  characterization `PaperLib.SmolyakCollocation.mem_smolyakSimplex`, monotonicity
  `PaperLib.SmolyakCollocation.smolyakSimplex_mono`, downward closure
  `PaperLib.SmolyakCollocation.smolyakSimplex_downward_closed`, and exact binomial cardinality
  `PaperLib.SmolyakCollocation.card_smolyakSimplex` ($\binom{d + q}{q}$).
* `PaperLib.SmolyakCollocation.tensorNodeCell`, `PaperLib.SmolyakCollocation.smolyakGrid`,
  `PaperLib.SmolyakCollocation.ccSmolyakGrid`: anisotropic Cartesian product cells
  $\prod_r X(\alpha_r)$, general Smolyak sparse grids, and Clenshaw–Curtis Smolyak sparse grids on
  $[-1, 1]^d$.
* `PaperLib.SmolyakCollocation.affineBoxMap`, `PaperLib.SmolyakCollocation.smolyakGridBox`,
  `PaperLib.SmolyakCollocation.ccSmolyakGridBox`: coordinatewise affine pushforward from
  $[-1, 1]^d$ onto $\prod_r [a_r, b_r]$, preserving hyperrectangle containment and exact finite
  cardinality when $a_r < b_r$.
* `PaperLib.SmolyakCollocation.uniformNodesIcc`, `PaperLib.SmolyakCollocation.uniformTensorGrid`:
  $m$-point midpoint uniform grids on $[a_r, b_r]$ and $d$-dimensional uniform tensor grids, with
  exact cardinality $m^d$ (`PaperLib.SmolyakCollocation.card_uniformTensorGrid`) and
  one-dimensional coordinate projection collapse onto $m$ points
  (`PaperLib.SmolyakCollocation.image_coord_uniformTensorGrid`,
  `PaperLib.SmolyakCollocation.card_image_coord_uniformTensorGrid`).
* `PaperLib.SmolyakCollocation.nodeSurplus`: generic one-dimensional hierarchical node surpluses,
  with pairwise disjointness of product surplus cells
  `PaperLib.SmolyakCollocation.disjoint_tensorNodeCell_nodeSurplus`, disjoint union decompositions
  `PaperLib.SmolyakCollocation.smolyakGrid_eq_biUnion_surplus` and
  `PaperLib.SmolyakCollocation.smolyakGrid_eq_disjiUnion_surplus`, and exact cardinality formulas
  `PaperLib.SmolyakCollocation.card_smolyakGrid` and
  `PaperLib.SmolyakCollocation.card_ccSmolyakGrid`.
* `PaperLib.SmolyakCollocation.hierDiff`, `PaperLib.SmolyakCollocation.hierDiffLinear`,
  `PaperLib.SmolyakCollocation.smolyakTensorOp`, `PaperLib.SmolyakCollocation.smolyakProdEval`:
  univariate hierarchical differences, the $d$-fold tensor-product Smolyak linear operator, and the
  factorizable scalar/ring Smolyak functional, with mixed tensor-product exactness
  (`PaperLib.SmolyakCollocation.smolyakTensorOp_tprod_exact`,
  `PaperLib.SmolyakCollocation.smolyakProdEval_exact`) and the signed binomial Smolyak combination
  identities (`PaperLib.SmolyakCollocation.smolyakTensorOp_eq_combSum`,
  `PaperLib.SmolyakCollocation.smolyakProdEval_eq_combSum`,
  `PaperLib.SmolyakCollocation.sum_smolyakSimplex_prod_hierDiff`).
* `PaperLib.SmolyakCollocation.card_ccSmolyakGrid_zero`,
  `PaperLib.SmolyakCollocation.card_ccSmolyakGrid_one`,
  `PaperLib.SmolyakCollocation.card_ccSmolyakGrid_two`,
  `PaperLib.SmolyakCollocation.card_ccSmolyakGrid_two_one`,
  `PaperLib.SmolyakCollocation.card_ccSmolyakGrid_two_two`,
  `PaperLib.SmolyakCollocation.card_ccSmolyakGrid_three_one`,
  `PaperLib.SmolyakCollocation.card_ccSmolyakGrid_three_two`: exact Clenshaw–Curtis Smolyak node
  counts across general dimension $d$ and concrete low-dimensional benchmarks ($5$, $13 < 25$, $7$,
  $25 < 27 < 125$).

## References

* P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*, Academic Press, 1984.
  DOI: `10.1016/c2013-0-10566-1`.
* H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods*, Society for
  Industrial and Applied Mathematics, Philadelphia, PA, 1992. DOI: `10.1137/1.9781611970081`.
* E. Novak and K. Ritter, *High dimensional integration of smooth functions over cubes*,
  Numerische Mathematik 75 (1996), 79–97. DOI: `10.1007/s002110050231`.
* T. Gerstner and M. Griebel, *Numerical integration using sparse grids*, Numerical Algorithms 18
  (1998), 209–232. DOI: `10.1023/a:1019129717644`.
* H.-J. Bungartz and M. Griebel, *Sparse grids*, Acta Numerica 13 (2004), 147–269.
  DOI: `10.1017/s0962492904000182`.
* X. Ma and N. J. Zabaras, *An adaptive hierarchical sparse grid collocation algorithm for the
  solution of stochastic differential equations*, Journal of Computational Physics 228 (2009),
  3084–3113. DOI: `10.1016/j.jcp.2009.01.006`.
-/

public section

open scoped TensorProduct

namespace PaperLib.SmolyakCollocation

/-! ### 1. Total-level multi-index simplex -/

/-- The $d$-dimensional total-level multi-index simplex
$\Lambda(d, q) = \{\alpha : \mathrm{Fin}\,d \to \mathbb{N} \mid \sum_r \alpha_r \le q\}$. -/
def smolyakSimplex (d q : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (q + 1)).filter fun α ↦ ∑ r : Fin d, α r ≤ q

theorem smolyakSimplex_def (d q : ℕ) :
    smolyakSimplex d q =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.range (q + 1)).filter
        fun α ↦ ∑ r : Fin d, α r ≤ q := by rfl

@[simp, grind =]
theorem mem_smolyakSimplex {d q : ℕ} {α : Fin d → ℕ} :
    α ∈ smolyakSimplex d q ↔ ∑ r : Fin d, α r ≤ q := by
  rw [smolyakSimplex_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun r ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have hr := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
  omega

/-- Every coordinate of a multi-index in `smolyakSimplex d q` is bounded above by `q`. -/
theorem coord_le_of_mem_smolyakSimplex {d q : ℕ} {α : Fin d → ℕ}
    (hα : α ∈ smolyakSimplex d q) (r : Fin d) : α r ≤ q :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)).trans
    (mem_smolyakSimplex.mp hα)

/-- The zero multi-index belongs to `smolyakSimplex d q` for all `d, q : ℕ`. -/
theorem zero_mem_smolyakSimplex (d q : ℕ) : (0 : Fin d → ℕ) ∈ smolyakSimplex d q := by simp

/-- The multi-index simplex `smolyakSimplex d q` is nonempty for all `d, q : ℕ`. -/
@[simp]
theorem smolyakSimplex_nonempty (d q : ℕ) : (smolyakSimplex d q).Nonempty :=
  ⟨0, zero_mem_smolyakSimplex d q⟩

/-- At level `q = 0`, the multi-index simplex collapses to `{0}`. -/
@[simp, grind =]
theorem smolyakSimplex_zero_right (d : ℕ) : smolyakSimplex d 0 = {0} := by
  ext α; rw [mem_smolyakSimplex, Finset.mem_singleton, Nat.le_zero, Finset.sum_eq_zero_iff]
  simp [funext_iff]

/-- In dimension `d = 0`, the multi-index simplex equals `{0}` at every level `q`. -/
@[simp, grind =]
theorem smolyakSimplex_zero_left (q : ℕ) : smolyakSimplex 0 q = {0} := by
  ext α; simp [Subsingleton.elim α 0]

/-- Monotonicity of `smolyakSimplex d q` with respect to the total level `q`. -/
theorem smolyakSimplex_mono {d q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) :
    smolyakSimplex d q₁ ⊆ smolyakSimplex d q₂ := by
  intro α hα
  exact mem_smolyakSimplex.mpr ((mem_smolyakSimplex.mp hα).trans hq)

/-- Downward closure of `smolyakSimplex d q` under coordinatewise domination. -/
theorem smolyakSimplex_downward_closed {d q : ℕ} {α β : Fin d → ℕ}
    (hβ : β ∈ smolyakSimplex d q) (hαβ : ∀ r, α r ≤ β r) : α ∈ smolyakSimplex d q := by
  rw [mem_smolyakSimplex] at hβ ⊢
  exact (Finset.sum_le_sum fun r _ ↦ hαβ r).trans hβ

/-- For any `l ∈ smolyakSimplex d q`, the rectangular index box `∏ r, {0, ..., l r}` is contained
in `smolyakSimplex d q`. -/
theorem piFinset_range_subset_smolyakSimplex {d q : ℕ} {l : Fin d → ℕ}
    (hl : l ∈ smolyakSimplex d q) :
    (Fintype.piFinset fun r : Fin d ↦ Finset.range (l r + 1)) ⊆ smolyakSimplex d q := by
  intro α hα
  refine smolyakSimplex_downward_closed hl fun r ↦ ?_
  have hr := Finset.mem_range.mp (Fintype.mem_piFinset.mp hα r)
  omega

private def consSimplexEmbedding (d k : ℕ) : (Fin d → ℕ) ↪ (Fin (d + 1) → ℕ) where
  toFun β := Fin.cons k β
  inj' _ _ h := funext fun i ↦ by simpa only [Fin.cons_succ] using congr_fun h i.succ

@[simp]
private lemma consSimplexEmbedding_apply (d k : ℕ) (β : Fin d → ℕ) :
    consSimplexEmbedding d k β = Fin.cons k β := rfl

private theorem smolyakSimplex_succ_left (d q : ℕ) :
    smolyakSimplex (d + 1) q =
      (Finset.range (q + 1)).biUnion fun k ↦
        (smolyakSimplex d (q - k)).map (consSimplexEmbedding d k) := by
  ext α
  simp only [mem_smolyakSimplex, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map,
    consSimplexEmbedding_apply]
  refine ⟨fun hα ↦ ?_, ?_⟩
  · rw [Fin.sum_univ_succ] at hα
    change α 0 + ∑ r : Fin d, Fin.tail α r ≤ q at hα
    exact ⟨α 0, by omega, Fin.tail α, by omega, Fin.cons_self_tail α⟩
  · rintro ⟨k, hk, β, hβ, rfl⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; omega

private theorem disjoint_map_consSimplexEmbedding {d q : ℕ} :
    (↑(Finset.range (q + 1)) : Set ℕ).PairwiseDisjoint fun k ↦
      (smolyakSimplex d (q - k)).map (consSimplexEmbedding d k) := by
  intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
  intro α h₁ h₂
  rcases Finset.mem_map.mp h₁ with ⟨β₁, _, rfl⟩
  rcases Finset.mem_map.mp h₂ with ⟨β₂, _, hEq⟩
  exact hne (by simpa only [consSimplexEmbedding_apply, Fin.cons_zero] using (congr_fun hEq 0).symm)

private lemma sum_range_choose_add (d q : ℕ) :
    ∑ k ∈ Finset.range (q + 1), Nat.choose (d + k) k = Nat.choose (d + 1 + q) q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : d + 1 + (q + 1) = (d + q + 1) + 1 := by omega
    have h2 : d + 1 + q = d + q + 1 := by omega
    have h3 : d + (q + 1) = d + q + 1 := by omega
    rw [h1, h2, h3, Nat.choose_succ_succ (d + q + 1) q, add_comm]

/-- Exact binomial cardinality of the total-level multi-index simplex:
`#(smolyakSimplex d q) = (d + q).choose q`. -/
theorem card_smolyakSimplex (d q : ℕ) :
    (smolyakSimplex d q).card = Nat.choose (d + q) q := by
  induction d generalizing q with
  | zero => simp
  | succ d ih =>
    rw [smolyakSimplex_succ_left, Finset.card_biUnion disjoint_map_consSimplexEmbedding]
    simp only [Finset.card_map]
    have hrefl : ∑ k ∈ Finset.range (q + 1), (smolyakSimplex d (q - k)).card =
        ∑ k ∈ Finset.range (q + 1), (smolyakSimplex d k).card := by
      simpa only [Nat.add_sub_cancel_right] using
        Finset.sum_range_reflect (fun k ↦ (smolyakSimplex d k).card) (q + 1)
    rw [hrefl]; simp only [ih]; exact sum_range_choose_add d q

/-- At level `q = 0`, `smolyakSimplex d 0` has cardinality `1`. -/
theorem card_smolyakSimplex_zero_right (d : ℕ) : (smolyakSimplex d 0).card = 1 := by
  rw [card_smolyakSimplex, Nat.add_zero, Nat.choose_zero_right]

/-- At level `q = 1`, `smolyakSimplex d 1` has cardinality `d + 1`. -/
theorem card_smolyakSimplex_one_right (d : ℕ) : (smolyakSimplex d 1).card = d + 1 := by
  rw [card_smolyakSimplex, Nat.choose_one_right]

/-- At level `q = 2`, `smolyakSimplex d 2` has cardinality `(d + 2) * (d + 1) / 2`. -/
theorem card_smolyakSimplex_two_right (d : ℕ) :
    (smolyakSimplex d 2).card = (d + 2) * (d + 1) / 2 := by
  rw [card_smolyakSimplex, Nat.choose_two_right]
  have hsub : d + 2 - 1 = d + 1 := by omega
  rw [hsub]

/-! ### 2. Smolyak sparse grids, affine box pushforwards, and uniform tensor grids -/

/-- Anisotropic Cartesian product node cell $\prod_{r : \mathrm{Fin}\,d} X(\alpha_r) \subset
\mathbb{R}^d$ associated with a one-dimensional node family `X` and multi-index `α`. -/
def tensorNodeCell {d : ℕ} (X : ℕ → Finset ℝ) (α : Fin d → ℕ) : Finset (Fin d → ℝ) :=
  Fintype.piFinset fun r ↦ X (α r)

theorem tensorNodeCell_def {d : ℕ} (X : ℕ → Finset ℝ) (α : Fin d → ℕ) :
    tensorNodeCell X α = Fintype.piFinset fun r ↦ X (α r) := by rfl

@[simp, grind =]
theorem mem_tensorNodeCell {d : ℕ} {X : ℕ → Finset ℝ} {α : Fin d → ℕ} {x : Fin d → ℝ} :
    x ∈ tensorNodeCell X α ↔ ∀ r, x r ∈ X (α r) := by exact Fintype.mem_piFinset

@[simp, grind =]
theorem card_tensorNodeCell {d : ℕ} (X : ℕ → Finset ℝ) (α : Fin d → ℕ) :
    (tensorNodeCell X α).card = ∏ r : Fin d, (X (α r)).card := by exact Fintype.card_piFinset _

/-- Monotonicity of `tensorNodeCell` with respect to pointwise inclusion of the 1D node sets. -/
theorem tensorNodeCell_mono {d : ℕ} {X Y : ℕ → Finset ℝ} (hXY : ∀ l, X l ⊆ Y l)
    (α : Fin d → ℕ) : tensorNodeCell X α ⊆ tensorNodeCell Y α := by
  exact Fintype.piFinset_subset _ _ fun r ↦ hXY (α r)

/-- General $d$-dimensional level-$q$ Smolyak sparse grid
$\mathcal{H}(d, q; X) = \bigcup_{\alpha \in \Lambda(d, q)} \prod_r X(\alpha_r)$. -/
noncomputable def smolyakGrid (d q : ℕ) (X : ℕ → Finset ℝ) : Finset (Fin d → ℝ) :=
  (smolyakSimplex d q).biUnion (tensorNodeCell X)

theorem smolyakGrid_def (d q : ℕ) (X : ℕ → Finset ℝ) :
    smolyakGrid d q X = (smolyakSimplex d q).biUnion (tensorNodeCell X) := by rfl

@[grind =]
theorem mem_smolyakGrid {d q : ℕ} {X : ℕ → Finset ℝ} {x : Fin d → ℝ} :
    x ∈ smolyakGrid d q X ↔ ∃ α ∈ smolyakSimplex d q, ∀ r, x r ∈ X (α r) := by
  simp only [smolyakGrid_def, Finset.mem_biUnion, mem_tensorNodeCell]

/-- Every Cartesian product cell indexed by `α ∈ smolyakSimplex d q` is contained in
`smolyakGrid d q X`. -/
theorem tensorNodeCell_subset_smolyakGrid {d q : ℕ} {X : ℕ → Finset ℝ} {α : Fin d → ℕ}
    (hα : α ∈ smolyakSimplex d q) : tensorNodeCell X α ⊆ smolyakGrid d q X := by
  exact Finset.subset_biUnion_of_mem (tensorNodeCell X) hα

/-- At level `q = 0`, the Smolyak sparse grid reduces to the single product cell
`tensorNodeCell X 0`. -/
@[simp, grind =]
theorem smolyakGrid_zero (d : ℕ) (X : ℕ → Finset ℝ) :
    smolyakGrid d 0 X = tensorNodeCell X 0 := by
  rw [smolyakGrid_def, smolyakSimplex_zero_right, Finset.singleton_biUnion]

/-- Monotonicity of `smolyakGrid d q X` with respect to the total level `q`. -/
theorem smolyakGrid_mono {d q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) (X : ℕ → Finset ℝ) :
    smolyakGrid d q₁ X ⊆ smolyakGrid d q₂ X := by
  intro x hx
  rcases mem_smolyakGrid.mp hx with ⟨α, hα, hxα⟩
  exact mem_smolyakGrid.mpr ⟨α, smolyakSimplex_mono hq hα, hxα⟩

/-- When the one-dimensional node family `X` is nested (`Monotone X`), the level-`q` Smolyak
sparse grid is a subset of the isotropic full tensor grid `(X q)^d`. -/
theorem smolyakGrid_subset_fullTensor {d q : ℕ} {X : ℕ → Finset ℝ} (hX : Monotone X) :
    smolyakGrid d q X ⊆ Fintype.piFinset fun _ : Fin d ↦ X q := by
  intro x hx
  rcases mem_smolyakGrid.mp hx with ⟨α, hα, hxα⟩
  exact Fintype.mem_piFinset.mpr fun r ↦
    hX (coord_le_of_mem_smolyakSimplex hα r) (hxα r)

/-- Clenshaw–Curtis Smolyak sparse grid $\mathcal{H}^{\mathrm{CC}}(d, q)$ on $[-1, 1]^d$. -/
noncomputable def ccSmolyakGrid (d q : ℕ) : Finset (Fin d → ℝ) :=
  smolyakGrid d q ccNodes

theorem ccSmolyakGrid_def (d q : ℕ) : ccSmolyakGrid d q = smolyakGrid d q ccNodes := by rfl

@[grind =]
theorem mem_ccSmolyakGrid {d q : ℕ} {x : Fin d → ℝ} :
    x ∈ ccSmolyakGrid d q ↔ ∃ α ∈ smolyakSimplex d q, ∀ r, x r ∈ ccNodes (α r) := by
  exact mem_smolyakGrid

/-- At level `q = 0`, the Clenshaw–Curtis Smolyak sparse grid consists solely of the origin
`0 ∈ ℝ^d`. -/
@[simp, grind =]
theorem ccSmolyakGrid_zero (d : ℕ) : ccSmolyakGrid d 0 = {0} := by
  rw [ccSmolyakGrid_def, smolyakGrid_zero, tensorNodeCell_def]
  simpa only [Pi.zero_apply, ccNodes_zero] using Fintype.piFinset_singleton (0 : Fin d → ℝ)

/-- Every Clenshaw–Curtis Smolyak sparse grid `ccSmolyakGrid d q` contains the origin `0`. -/
theorem zero_mem_ccSmolyakGrid (d q : ℕ) : (0 : Fin d → ℝ) ∈ ccSmolyakGrid d q :=
  mem_ccSmolyakGrid.mpr ⟨0, zero_mem_smolyakSimplex d q, fun _ ↦ zero_mem_ccNodes 0⟩

/-- Every Clenshaw–Curtis Smolyak sparse grid `ccSmolyakGrid d q` is nonempty. -/
@[simp]
theorem ccSmolyakGrid_nonempty (d q : ℕ) : (ccSmolyakGrid d q).Nonempty :=
  ⟨0, zero_mem_ccSmolyakGrid d q⟩

/-- Monotonicity (nestedness) of Clenshaw–Curtis Smolyak sparse grids across levels. -/
theorem ccSmolyakGrid_mono {d q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) :
    ccSmolyakGrid d q₁ ⊆ ccSmolyakGrid d q₂ :=
  smolyakGrid_mono hq ccNodes

/-- Every point of `ccSmolyakGrid d q` lies in the reference hypercube `[-1, 1]^d`. -/
theorem ccSmolyakGrid_subset_Icc {d q : ℕ} {x : Fin d → ℝ} (hx : x ∈ ccSmolyakGrid d q)
    (r : Fin d) : x r ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases mem_ccSmolyakGrid.mp hx with ⟨α, _, hxα⟩
  exact mem_Icc_of_mem_ccNodes (hxα r)

/-- Every Clenshaw–Curtis Smolyak sparse grid is contained in the full tensor Clenshaw–Curtis grid
`(ccNodes q)^d`. -/
theorem ccSmolyakGrid_subset_fullTensor (d q : ℕ) :
    ccSmolyakGrid d q ⊆ Fintype.piFinset fun _ : Fin d ↦ ccNodes q :=
  smolyakGrid_subset_fullTensor ccNodes_mono

/-- Coordinatewise affine map $T_{[a, b]} : \mathbb{R}^d \to \mathbb{R}^d$ sending $[-1, 1]^d$
onto the hyperrectangle $\prod_r [a_r, b_r]$ via `affineUnitToIcc (a r) (b r)` on each coordinate
`r`. -/
noncomputable def affineBoxMap {d : ℕ} (a b t : Fin d → ℝ) : Fin d → ℝ :=
  fun r ↦ affineUnitToIcc (a r) (b r) (t r)

theorem affineBoxMap_def {d : ℕ} (a b t : Fin d → ℝ) :
    affineBoxMap a b t = fun r ↦ affineUnitToIcc (a r) (b r) (t r) := by rfl

@[simp, grind =]
theorem affineBoxMap_apply {d : ℕ} (a b t : Fin d → ℝ) (r : Fin d) :
    affineBoxMap a b t r = affineUnitToIcc (a r) (b r) (t r) := by rfl

@[simp, grind =]
theorem affineBoxMap_neg_one_one {d : ℕ} (t : Fin d → ℝ) :
    affineBoxMap (fun _ ↦ -1) (fun _ ↦ 1) t = t := by ext r; simp

@[simp, grind =]
theorem affineBoxMap_zero {d : ℕ} (a b : Fin d → ℝ) :
    affineBoxMap a b 0 = fun r ↦ (a r + b r) / 2 := by ext r; simp

/-- Whenever `a r ≠ b r` for every coordinate `r`, the coordinatewise affine map
`affineBoxMap a b` is injective on `Fin d → ℝ`. -/
theorem affineBoxMap_injective {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ r, a r ≠ b r) :
    Function.Injective (affineBoxMap a b) := by
  intro t₁ t₂ h; ext r
  exact affineUnitToIcc_injective (hab r) (congr_fun h r)

/-- When `a r ≤ b r` for all `r`, `affineBoxMap a b` maps `[-1, 1]^d` into `∏ r, [a r, b r]`. -/
theorem affineBoxMap_mem_box {d : ℕ} {a b t : Fin d → ℝ} (hab : ∀ r, a r ≤ b r)
    (ht : ∀ r, t r ∈ Set.Icc (-1 : ℝ) 1) (r : Fin d) :
    affineBoxMap a b t r ∈ Set.Icc (a r) (b r) := by
  exact affineUnitToIcc_mem_Icc (hab r) (ht r)

/-- Affine-rescaled Smolyak sparse grid $\mathcal{H}(d, q; X, B) = T_{[a, b]}(\mathcal{H}(d, q; X))$
on the hyperrectangle $B = \prod_r [a_r, b_r]$. -/
noncomputable def smolyakGridBox {d : ℕ} (q : ℕ) (X : ℕ → Finset ℝ) (a b : Fin d → ℝ) :
    Finset (Fin d → ℝ) :=
  (smolyakGrid d q X).image (affineBoxMap a b)

theorem smolyakGridBox_def {d : ℕ} (q : ℕ) (X : ℕ → Finset ℝ) (a b : Fin d → ℝ) :
    smolyakGridBox q X a b = (smolyakGrid d q X).image (affineBoxMap a b) := by rfl

@[grind =]
theorem mem_smolyakGridBox {d q : ℕ} {X : ℕ → Finset ℝ} {a b x : Fin d → ℝ} :
    x ∈ smolyakGridBox q X a b ↔ ∃ t ∈ smolyakGrid d q X, affineBoxMap a b t = x := by
  exact Finset.mem_image

/-- Equivalence between pushing forward the Smolyak sparse grid as a whole under `affineBoxMap a b`
and taking the Smolyak union of coordinatewise rescaled product cells
$\prod_r \tau_{[a_r, b_r]}(X(\alpha_r))$. -/
theorem smolyakGridBox_eq_biUnion_piFinset {d : ℕ} (q : ℕ) (X : ℕ → Finset ℝ)
    (a b : Fin d → ℝ) :
    smolyakGridBox q X a b =
      (smolyakSimplex d q).biUnion fun α ↦
        Fintype.piFinset fun r ↦ (X (α r)).image (affineUnitToIcc (a r) (b r)) := by
  rw [smolyakGridBox_def, smolyakGrid_def, Finset.biUnion_image]
  refine Finset.biUnion_congr rfl fun α _ ↦ ?_
  rw [tensorNodeCell_def, Fintype.piFinset_image]; rfl

/-- Hyperrectangle containment for `smolyakGridBox`: if `a r ≤ b r` for all `r` and
`X l ⊆ [-1, 1]` for all `l ≤ q`, then `smolyakGridBox q X a b` lies inside
`{x | ∀ r, x r ∈ Set.Icc (a r) (b r)}`. -/
theorem smolyakGridBox_subset_box {d q : ℕ} {X : ℕ → Finset ℝ} {a b : Fin d → ℝ}
    (hab : ∀ r, a r ≤ b r) (hX : ∀ l ≤ q, ∀ t ∈ X l, t ∈ Set.Icc (-1 : ℝ) 1) :
    (smolyakGridBox q X a b : Set (Fin d → ℝ)) ⊆ {x | ∀ r, x r ∈ Set.Icc (a r) (b r)} := by
  intro x hx r
  rw [Finset.mem_coe, mem_smolyakGridBox] at hx
  rcases hx with ⟨t, ht, rfl⟩
  rcases mem_smolyakGrid.mp ht with ⟨α, hα, htα⟩
  exact affineUnitToIcc_mem_Icc (hab r) (hX (α r) (coord_le_of_mem_smolyakSimplex hα r) (t r)
    (htα r))

/-- Whenever `a r ≠ b r` for all `r`, affine box rescaling preserves exact Smolyak cardinality. -/
theorem card_smolyakGridBox_of_ne {d : ℕ} (q : ℕ) (X : ℕ → Finset ℝ) {a b : Fin d → ℝ}
    (hab : ∀ r, a r ≠ b r) :
    (smolyakGridBox q X a b).card = (smolyakGrid d q X).card := by
  exact Finset.card_image_of_injective _ (affineBoxMap_injective hab)

/-- For any non-degenerate hyperrectangle (`∀ r, a r < b r`), `smolyakGridBox q X a b` has the same
cardinality as `smolyakGrid d q X`. -/
theorem card_smolyakGridBox {d : ℕ} (q : ℕ) (X : ℕ → Finset ℝ) {a b : Fin d → ℝ}
    (hab : ∀ r, a r < b r) :
    (smolyakGridBox q X a b).card = (smolyakGrid d q X).card := by
  exact card_smolyakGridBox_of_ne q X fun r ↦ (hab r).ne

/-- Affine-rescaled Clenshaw–Curtis Smolyak sparse grid on $\prod_r [a_r, b_r]$. -/
noncomputable def ccSmolyakGridBox {d : ℕ} (q : ℕ) (a b : Fin d → ℝ) : Finset (Fin d → ℝ) :=
  smolyakGridBox q ccNodes a b

theorem ccSmolyakGridBox_def {d : ℕ} (q : ℕ) (a b : Fin d → ℝ) :
    ccSmolyakGridBox q a b = smolyakGridBox q ccNodes a b := by rfl

@[grind =]
theorem mem_ccSmolyakGridBox {d q : ℕ} {a b x : Fin d → ℝ} :
    x ∈ ccSmolyakGridBox q a b ↔ ∃ t ∈ ccSmolyakGrid d q, affineBoxMap a b t = x := by
  simp only [ccSmolyakGridBox_def, mem_smolyakGridBox, ccSmolyakGrid_def]

/-- Representation of `ccSmolyakGridBox q a b` as the Smolyak union of products of univariate
rescaled Clenshaw–Curtis sets `ccNodesIcc (a r) (b r) (α r)`. -/
theorem ccSmolyakGridBox_eq_biUnion_ccNodesIcc {d : ℕ} (q : ℕ) (a b : Fin d → ℝ) :
    ccSmolyakGridBox q a b =
      (smolyakSimplex d q).biUnion fun α ↦
        Fintype.piFinset fun r ↦ ccNodesIcc (a r) (b r) (α r) := by
  rw [ccSmolyakGridBox_def, smolyakGridBox_eq_biUnion_piFinset]
  simp only [ccNodesIcc_def]

/-- When `a r ≤ b r` for all `r`, every point in `ccSmolyakGridBox q a b` belongs to the box
`{x | ∀ r, x r ∈ Set.Icc (a r) (b r)}`. -/
theorem ccSmolyakGridBox_subset_box {d q : ℕ} {a b : Fin d → ℝ} (hab : ∀ r, a r ≤ b r) :
    (ccSmolyakGridBox q a b : Set (Fin d → ℝ)) ⊆ {x | ∀ r, x r ∈ Set.Icc (a r) (b r)} := by
  exact smolyakGridBox_subset_box hab fun _ _ ↦ ccNodes_subset_Icc

/-- For any non-degenerate box (`∀ r, a r < b r`), `ccSmolyakGridBox q a b` has exact cardinality
`(ccSmolyakGrid d q).card`. -/
theorem card_ccSmolyakGridBox {d : ℕ} (q : ℕ) {a b : Fin d → ℝ} (hab : ∀ r, a r < b r) :
    (ccSmolyakGridBox q a b).card = (ccSmolyakGrid d q).card := by
  exact card_smolyakGridBox q ccNodes hab

/-- The $m$-point midpoint uniform grid
$\mathcal{U}_m([a, b]) = \{a + \frac{k + 1/2}{m}(b - a) : 0 \le k < m\}$ on $[a, b]$. -/
noncomputable def uniformNodesIcc (a b : ℝ) (m : ℕ) : Finset ℝ :=
  (Finset.range m).image fun k : ℕ ↦ a + (((k : ℝ) + 1 / 2) / (m : ℝ)) * (b - a)

theorem uniformNodesIcc_def (a b : ℝ) (m : ℕ) :
    uniformNodesIcc a b m =
      (Finset.range m).image fun k : ℕ ↦ a + (((k : ℝ) + 1 / 2) / (m : ℝ)) * (b - a) := by rfl

@[grind =]
theorem mem_uniformNodesIcc {a b x : ℝ} {m : ℕ} :
    x ∈ uniformNodesIcc a b m ↔
      ∃ k < m, a + (((k : ℝ) + 1 / 2) / (m : ℝ)) * (b - a) = x := by simp [uniformNodesIcc_def]

@[simp, grind =]
theorem uniformNodesIcc_zero (a b : ℝ) : uniformNodesIcc a b 0 = ∅ := by simp [uniformNodesIcc_def]

/-- For `1 ≤ m`, the midpoint uniform grid `uniformNodesIcc a b m` is nonempty. -/
theorem uniformNodesIcc_nonempty (a b : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (uniformNodesIcc a b m).Nonempty := by
  rw [uniformNodesIcc_def]
  exact (Finset.nonempty_range_iff.mpr (by omega)).image _

/-- When `a ≤ b`, every point of `uniformNodesIcc a b m` lies in `[a, b]`. -/
theorem uniformNodesIcc_subset_Icc {a b : ℝ} (hab : a ≤ b) (m : ℕ) :
    ∀ x ∈ uniformNodesIcc a b m, x ∈ Set.Icc a b := by
  intro x hx
  rcases mem_uniformNodesIcc.mp hx with ⟨k, hk, rfl⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_le : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
  have hfrac_nonneg : 0 ≤ ((k : ℝ) + 1 / 2) / (m : ℝ) := by positivity
  have hfrac_le_one : ((k : ℝ) + 1 / 2) / (m : ℝ) ≤ 1 := by rw [div_le_one hm_pos]; linarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Full $d$-dimensional $m$-point midpoint uniform tensor grid
$\mathcal{G}_{\mathrm{unif}}(d, m; B) = \prod_r \mathcal{U}_m([a_r, b_r])$ on
$B = \prod_r [a_r, b_r]$. -/
noncomputable def uniformTensorGrid {d : ℕ} (m : ℕ) (a b : Fin d → ℝ) : Finset (Fin d → ℝ) :=
  Fintype.piFinset fun r ↦ uniformNodesIcc (a r) (b r) m

theorem uniformTensorGrid_def {d : ℕ} (m : ℕ) (a b : Fin d → ℝ) :
    uniformTensorGrid m a b = Fintype.piFinset fun r ↦ uniformNodesIcc (a r) (b r) m := by rfl

@[simp, grind =]
theorem mem_uniformTensorGrid {d m : ℕ} {a b x : Fin d → ℝ} :
    x ∈ uniformTensorGrid m a b ↔ ∀ r, x r ∈ uniformNodesIcc (a r) (b r) m := by
  exact Fintype.mem_piFinset

/-- When `a r ≤ b r` for all `r`, every point of `uniformTensorGrid m a b` lies inside
`∏ r, [a r, b r]`. -/
theorem uniformTensorGrid_subset_box {d m : ℕ} {a b : Fin d → ℝ} (hab : ∀ r, a r ≤ b r) :
    (uniformTensorGrid m a b : Set (Fin d → ℝ)) ⊆ {x | ∀ r, x r ∈ Set.Icc (a r) (b r)} := by
  intro x hx r
  rw [Finset.mem_coe, mem_uniformTensorGrid] at hx
  exact uniformNodesIcc_subset_Icc (hab r) m (x r) (hx r)

/-! ### 3. Disjoint hierarchical surplus decomposition and exact Smolyak cardinality -/

/-- Generic one-dimensional level-`l` hierarchical node surplus: `X 0` at `l = 0` and
`X l \ X (l - 1)` for `l ≥ 1`. -/
noncomputable def nodeSurplus (X : ℕ → Finset ℝ) (l : ℕ) : Finset ℝ :=
  if l = 0 then X 0 else X l \ X (l - 1)

theorem nodeSurplus_def (X : ℕ → Finset ℝ) (l : ℕ) :
    nodeSurplus X l = if l = 0 then X 0 else X l \ X (l - 1) := by rfl

@[simp, grind =]
theorem nodeSurplus_zero (X : ℕ → Finset ℝ) : nodeSurplus X 0 = X 0 := by rfl

@[simp, grind =]
theorem nodeSurplus_succ (X : ℕ → Finset ℝ) (l : ℕ) :
    nodeSurplus X (l + 1) = X (l + 1) \ X l := by rfl

/-- Every hierarchical node surplus `nodeSurplus X l` is a subset of `X l`. -/
theorem nodeSurplus_subset (X : ℕ → Finset ℝ) (l : ℕ) : nodeSurplus X l ⊆ X l := by
  rcases l with _ | l
  · exact Finset.Subset.refl _
  · exact Finset.sdiff_subset

/-- Specializing `nodeSurplus` to `ccNodes` recovers `ccSurplus`. -/
@[simp, grind =]
theorem nodeSurplus_ccNodes : nodeSurplus ccNodes = ccSurplus := by
  ext l x
  rw [nodeSurplus_def, ccSurplus_def]

/-- For any nested one-dimensional node family (`Monotone X`), the hierarchical surpluses
`nodeSurplus X l` at distinct levels are pairwise disjoint. -/
theorem disjoint_nodeSurplus {X : ℕ → Finset ℝ} (hX : Monotone X) {l₁ l₂ : ℕ} (hl : l₁ ≠ l₂) :
    Disjoint (nodeSurplus X l₁) (nodeSurplus X l₂) := by
  have aux : ∀ {a b : ℕ}, a < b → Disjoint (nodeSurplus X a) (nodeSurplus X b) := by
    intro a b hab
    rcases b with _ | m
    · omega
    · rw [nodeSurplus_succ]
      have hsub : nodeSurplus X a ⊆ X m :=
        (nodeSurplus_subset X a).trans (hX (by omega))
      exact Disjoint.mono_left hsub Finset.disjoint_sdiff
  rcases Nat.lt_or_gt_of_ne hl with hlt | hgt
  · exact aux hlt
  · exact (aux hgt).symm

/-- For any nested one-dimensional node family (`Monotone X`), the cumulative union of surpluses up
to level `L` reconstructs `X L`. -/
theorem biUnion_nodeSurplus {X : ℕ → Finset ℝ} (hX : Monotone X) (L : ℕ) :
    (Finset.range (L + 1)).biUnion (nodeSurplus X) = X L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih, nodeSurplus_succ]
    exact Finset.sdiff_union_of_subset (hX (Nat.le_succ L))

/-- Pairwise disjointness of surplus Cartesian product cells: for any nested family `X` and any
distinct multi-indices `α ≠ β`, `tensorNodeCell (nodeSurplus X) α` and
`tensorNodeCell (nodeSurplus X) β` are disjoint. -/
theorem disjoint_tensorNodeCell_nodeSurplus {d : ℕ} {X : ℕ → Finset ℝ} (hX : Monotone X)
    {α β : Fin d → ℕ} (hαβ : α ≠ β) :
    Disjoint (tensorNodeCell (nodeSurplus X) α) (tensorNodeCell (nodeSurplus X) β) := by
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hαβ
  exact Fintype.piFinset_disjoint_of_disjoint _ _ (disjoint_nodeSurplus hX hr)

/-- Any finite family of multi-indices indexes pairwise disjoint product surplus cells when `X` is
nested. -/
theorem pairwiseDisjoint_tensorNodeCell_nodeSurplus {d : ℕ} {X : ℕ → Finset ℝ} (hX : Monotone X)
    (s : Finset (Fin d → ℕ)) :
    (s : Set (Fin d → ℕ)).PairwiseDisjoint (tensorNodeCell (nodeSurplus X)) := by
  exact fun _ _ _ _ hne ↦ disjoint_tensorNodeCell_nodeSurplus hX hne

/-- Decomposition of the Smolyak sparse grid of a nested 1D node family `X` as the union of
surplus product cells over `smolyakSimplex d q`. -/
theorem smolyakGrid_eq_biUnion_surplus {d q : ℕ} {X : ℕ → Finset ℝ} (hX : Monotone X) :
    smolyakGrid d q X = (smolyakSimplex d q).biUnion (tensorNodeCell (nodeSurplus X)) := by
  apply Finset.Subset.antisymm
  · intro x hx
    rcases mem_smolyakGrid.mp hx with ⟨β, hβ, hxβ⟩
    have hex : ∀ r : Fin d, ∃ l ≤ β r, x r ∈ nodeSurplus X l := by
      intro r
      have hmem : x r ∈ (Finset.range (β r + 1)).biUnion (nodeSurplus X) := by
        rw [biUnion_nodeSurplus hX]
        exact hxβ r
      rcases Finset.mem_biUnion.mp hmem with ⟨l, hl, hxl⟩
      exact ⟨l, Nat.lt_succ_iff.mp (Finset.mem_range.mp hl), hxl⟩
    choose α hαle hxα using hex
    exact Finset.mem_biUnion.mpr
      ⟨α, smolyakSimplex_downward_closed hβ hαle, mem_tensorNodeCell.mpr hxα⟩
  · exact Finset.biUnion_mono fun α _ ↦ tensorNodeCell_mono (nodeSurplus_subset X) α

/-- Canonical pairwise disjoint union decomposition (`Finset.disjiUnion`) of `smolyakGrid d q X`
into surplus product cells when `X` is nested. -/
theorem smolyakGrid_eq_disjiUnion_surplus {d q : ℕ} {X : ℕ → Finset ℝ} (hX : Monotone X) :
    smolyakGrid d q X =
      (smolyakSimplex d q).disjiUnion (tensorNodeCell (nodeSurplus X))
        (pairwiseDisjoint_tensorNodeCell_nodeSurplus hX (smolyakSimplex d q)) := by
  rw [Finset.disjiUnion_eq_biUnion]
  exact smolyakGrid_eq_biUnion_surplus hX

/-- Exact cardinality formula for the Smolyak sparse grid of any nested one-dimensional node family
`X`: `#(smolyakGrid d q X) = ∑ α ∈ smolyakSimplex d q, ∏ r, #(nodeSurplus X (α r))`. -/
theorem card_smolyakGrid {X : ℕ → Finset ℝ} (hX : Monotone X) (d q : ℕ) :
    (smolyakGrid d q X).card =
      ∑ α ∈ smolyakSimplex d q, ∏ r : Fin d, (nodeSurplus X (α r)).card := by
  rw [smolyakGrid_eq_biUnion_surplus hX,
    Finset.card_biUnion (pairwiseDisjoint_tensorNodeCell_nodeSurplus hX (smolyakSimplex d q))]
  simp only [card_tensorNodeCell]

/-- Disjoint surplus decomposition of the Clenshaw–Curtis Smolyak sparse grid. -/
theorem ccSmolyakGrid_eq_biUnion_ccSurplus (d q : ℕ) :
    ccSmolyakGrid d q = (smolyakSimplex d q).biUnion (tensorNodeCell ccSurplus) := by
  rw [ccSmolyakGrid_def, smolyakGrid_eq_biUnion_surplus ccNodes_mono, nodeSurplus_ccNodes]

/-- Exact cardinality formula for the Clenshaw–Curtis Smolyak sparse grid in terms of univariate
surplus cardinalities `ccSurplus`. -/
theorem card_ccSmolyakGrid (d q : ℕ) :
    (ccSmolyakGrid d q).card =
      ∑ α ∈ smolyakSimplex d q, ∏ r : Fin d, (ccSurplus (α r)).card := by
  rw [ccSmolyakGrid_def, card_smolyakGrid ccNodes_mono, nodeSurplus_ccNodes]

/-! ### 4. Smolyak hierarchical operator, exactness, and combination formula -/

section HierDiff

variable {V W : Type*} [AddCommGroup W]

/-- Univariate hierarchical difference of a sequence of maps `U : ℕ → V → W`: `U 0 v` at `l = 0`
and `U l v - U (l - 1) v` for `l ≥ 1`. -/
def hierDiff (U : ℕ → V → W) (l : ℕ) (v : V) : W :=
  if l = 0 then U 0 v else U l v - U (l - 1) v

theorem hierDiff_def (U : ℕ → V → W) (l : ℕ) (v : V) :
    hierDiff U l v = if l = 0 then U 0 v else U l v - U (l - 1) v := by rfl

@[simp, grind =]
theorem hierDiff_zero (U : ℕ → V → W) (v : V) : hierDiff U 0 v = U 0 v := by rfl

@[simp, grind =]
theorem hierDiff_succ (U : ℕ → V → W) (l : ℕ) (v : V) :
    hierDiff U (l + 1) v = U (l + 1) v - U l v := by rfl

/-- Telescoping identity for univariate hierarchical differences:
`∑ k ∈ Finset.range (L + 1), hierDiff U k v = U L v`. -/
theorem sum_range_hierDiff (U : ℕ → V → W) (L : ℕ) (v : V) :
    ∑ k ∈ Finset.range (L + 1), hierDiff U k v = U L v := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, ih, hierDiff_succ, add_sub_cancel]

/-- Vanishing of `hierDiff U k v` above an exactness threshold `m`: if `U j v = w` for all
`j ≥ m` and `m < k`, then `hierDiff U k v = 0`. -/
theorem hierDiff_eq_zero_of_gt {U : ℕ → V → W} {w : W} {m k : ℕ} {v : V}
    (hU : ∀ j ≥ m, U j v = w) (hk : m < k) : hierDiff U k v = 0 := by
  rcases k with _ | k
  · omega
  · rw [hierDiff_succ, hU (k + 1) (by omega), hU k (by omega), sub_self]

end HierDiff

section HierDiffLinear

variable {R V W : Type*} [Semiring R] [AddCommMonoid V] [AddCommGroup W] [Module R V] [Module R W]

/-- Univariate hierarchical difference of a sequence of `R`-linear maps `U : ℕ → V →ₗ[R] W`. -/
def hierDiffLinear (U : ℕ → V →ₗ[R] W) (l : ℕ) : V →ₗ[R] W :=
  if l = 0 then U 0 else U l - U (l - 1)

theorem hierDiffLinear_def (U : ℕ → V →ₗ[R] W) (l : ℕ) :
    hierDiffLinear U l = if l = 0 then U 0 else U l - U (l - 1) := by rfl

@[simp, grind =]
theorem hierDiffLinear_apply (U : ℕ → V →ₗ[R] W) (l : ℕ) (v : V) :
    hierDiffLinear U l v = hierDiff (fun k ↦ U k) l v := by rcases l with _ | l <;> rfl

@[simp]
theorem hierDiffLinear_zero (U : ℕ → V →ₗ[R] W) : hierDiffLinear U 0 = U 0 := by rfl

@[simp]
theorem hierDiffLinear_succ (U : ℕ → V →ₗ[R] W) (l : ℕ) :
    hierDiffLinear U (l + 1) = U (l + 1) - U l := by rfl

/-- Telescoping sum of `hierDiffLinear U k` for `0 ≤ k ≤ L`. -/
theorem sum_range_hierDiffLinear (U : ℕ → V →ₗ[R] W) (L : ℕ) :
    ∑ k ∈ Finset.range (L + 1), hierDiffLinear U k = U L := by
  ext v; simp only [LinearMap.sum_apply, hierDiffLinear_apply]
  exact sum_range_hierDiff (fun k ↦ U k) L v

end HierDiffLinear

private theorem multilinear_smolyak_exact {d q : ℕ} {R : Type*} [CommSemiring R]
    {M : Fin d → Type*} [∀ r, AddCommGroup (M r)] [∀ r, Module R (M r)]
    {E : Type*} [AddCommMonoid E] [Module R E]
    (Φ : (Π r : Fin d, M r) →ₘₗ[R] E) (u : ∀ r : Fin d, ℕ → M r) (t : ∀ r : Fin d, M r)
    {l : Fin d → ℕ} (hl : l ∈ smolyakSimplex d q) (hu : ∀ r, ∀ k ≥ l r, u r k = t r) :
    (∑ α ∈ smolyakSimplex d q,
        Φ fun r ↦ if α r = 0 then u r 0 else u r (α r) - u r (α r - 1)) = Φ t := by
  rw [← Finset.sum_subset (piFinset_range_subset_smolyakSimplex hl)]
  · rw [← Φ.map_sum_finset (fun r k ↦ if k = 0 then u r 0 else u r k - u r (k - 1))
      (fun r ↦ Finset.range (l r + 1))]
    congr 1; ext r
    simpa only [hierDiff_def, hu r (l r) le_rfl] using
      sum_range_hierDiff (fun k (_ : Unit) ↦ u r k) (l r) ()
  · intro α _ hnotMem
    rw [Fintype.mem_piFinset] at hnotMem; push Not at hnotMem
    rcases hnotMem with ⟨r, hr⟩
    rw [Finset.mem_range, not_lt] at hr
    refine Φ.map_coord_zero r ?_
    simpa only [hierDiff_def] using
      hierDiff_eq_zero_of_gt (U := fun k (_ : Unit) ↦ u r k) (v := ()) (hu r) hr

private lemma sum_alternating_choose_succ {R : Type*} [CommRing R] (m K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), (-1 : R) ^ j * (Nat.choose (m + 1) j : R) =
      (-1 : R) ^ K * (Nat.choose m K : R) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ m K, Nat.cast_add, pow_succ]; ring

private lemma sum_subsets_card_le_neg_one_pow {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    (M : ℕ) :
    (∑ s ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun s ↦ s.card ≤ M),
        (-1 : R) ^ s.card) =
      (-1 : R) ^ M * (Nat.choose (d - 1) M : R) := by
  have hpart : (Finset.univ : Finset (Finset (Fin d))).filter (fun s ↦ s.card ≤ M) =
      (Finset.range (M + 1)).biUnion fun j ↦ (Finset.univ : Finset (Fin d)).powersetCard j := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun hs ↦ ⟨s.card, Nat.lt_succ_of_le hs, rfl⟩,
      fun ⟨j, hj, hcard⟩ ↦ hcard ▸ Nat.lt_succ_iff.mp hj⟩
  have hdisj : (↑(Finset.range (M + 1)) : Set ℕ).PairwiseDisjoint
      fun j ↦ (Finset.univ : Finset (Fin d)).powersetCard j := by
    intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    exact fun s hs₁ hs₂ ↦
      hne ((Finset.mem_powersetCard.mp hs₁).2.symm.trans (Finset.mem_powersetCard.mp hs₂).2)
  rw [hpart, Finset.sum_biUnion hdisj]
  have hinner : ∀ j : ℕ,
      (∑ s ∈ (Finset.univ : Finset (Fin d)).powersetCard j, (-1 : R) ^ s.card) =
        (-1 : R) ^ j * (Nat.choose d j : R) := fun j ↦ by
    rw [Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_powersetCard.mp hs).2],
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm]
  simp_rw [hinner]
  conv_lhs => rw [(Nat.sub_add_cancel hd).symm]
  exact sum_alternating_choose_succ (d - 1) M

private lemma sum_sub_indicator_eq {d : ℕ} {α : Fin d → ℕ} {s : Finset (Fin d)}
    (hαs : ∀ r ∈ s, 1 ≤ α r) :
    (∑ r : Fin d, α r) = (∑ r : Fin d, if r ∈ s then α r - 1 else α r) + s.card := by
  have hpt : ∀ r : Fin d, α r = (if r ∈ s then α r - 1 else α r) + (if r ∈ s then 1 else 0) := by
    intro r; by_cases hr : r ∈ s
    · have h1 := hαs r hr; simp only [hr, ↓reduceIte]; omega
    · simp only [hr, ↓reduceIte, add_zero]
  conv_lhs => enter [2, r]; rw [hpt r]
  rw [Finset.sum_add_distrib]; congr 1; simp

private lemma sum_add_indicator_eq {d : ℕ} (β : Fin d → ℕ) (s : Finset (Fin d)) :
    (∑ r : Fin d, if r ∈ s then β r + 1 else β r) = (∑ r : Fin d, β r) + s.card := by
  have hpt : ∀ r : Fin d, (if r ∈ s then β r + 1 else β r) = β r + (if r ∈ s then 1 else 0) :=
    fun r ↦ by by_cases hr : r ∈ s <;> simp [hr]
  simp_rw [hpt, Finset.sum_add_distrib]; congr 1; simp

private theorem multilinear_smolyak_combSum {d : ℕ} (hd : 1 ≤ d) (q : ℕ) {R : Type*}
    [CommRing R] {M : Fin d → Type*} [∀ r, AddCommGroup (M r)] [∀ r, Module R (M r)]
    {E : Type*} [AddCommGroup E] [Module R E]
    (Φ : (Π r : Fin d, M r) →ₘₗ[R] E) (u : ∀ r : Fin d, ℕ → M r) :
    (∑ α ∈ smolyakSimplex d q,
        Φ fun r ↦ if α r = 0 then u r 0 else u r (α r) - u r (α r - 1)) =
      ∑ β ∈ (smolyakSimplex d q).filter (fun β ↦ q + 1 ≤ ∑ r : Fin d, β r + d),
        ((-1 : R) ^ (q - ∑ r : Fin d, β r) *
            (Nat.choose (d - 1) (q - ∑ r : Fin d, β r) : R)) •
          Φ fun r ↦ u r (β r) := by
  let uPrev : ∀ r : Fin d, ℕ → M r := fun r k ↦ if k = 0 then 0 else -u r (k - 1)
  have hexpand : ∀ α : Fin d → ℕ,
      (Φ fun r ↦ if α r = 0 then u r 0 else u r (α r) - u r (α r - 1)) =
        ∑ s ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun s ↦ ∀ r ∈ s, 1 ≤ α r),
          ((-1 : R) ^ s.card) • Φ fun r ↦ u r (if r ∈ s then α r - 1 else α r) := by
    intro α
    have hfun : (fun r : Fin d ↦ if α r = 0 then u r 0 else u r (α r) - u r (α r - 1)) =
        (fun r ↦ uPrev r (α r)) + (fun r ↦ u r (α r)) := by
      ext r; by_cases h0 : α r = 0 <;> simp [uPrev, h0, sub_eq_add_neg, add_comm]
    rw [hfun, Φ.map_add_univ,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s ↦ ∀ r ∈ s, 1 ≤ α r)]
    have hzero : (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin d) ↦ ¬∀ r ∈ s, 1 ≤ α r),
        Φ (s.piecewise (fun r ↦ uPrev r (α r)) fun r ↦ u r (α r))) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hex := (Finset.mem_filter.mp hs).2; push Not at hex
      rcases hex with ⟨r, hrs, hr0⟩
      have hα0 : α r = 0 := by omega
      exact Φ.map_coord_zero r (by simp [Finset.piecewise, hrs, uPrev, hα0])
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hpw : s.piecewise (fun r ↦ uPrev r (α r)) (fun r ↦ u r (α r)) =
        s.piecewise (fun r ↦ (-1 : R) • u r (if r ∈ s then α r - 1 else α r))
          (fun r ↦ u r (if r ∈ s then α r - 1 else α r)) := by
      ext r; by_cases hr : r ∈ s
      · have h1 : α r ≠ 0 := by have := (Finset.mem_filter.mp hs).2 r hr; omega
        simp [Finset.piecewise, hr, uPrev, h1]
      · simp [Finset.piecewise, hr]
    rw [hpw, Φ.map_piecewise_smul, Finset.prod_const, RingHom.id_apply]
  simp_rw [hexpand, Finset.sum_sigma']
  let S₁ := (smolyakSimplex d q).sigma fun α : Fin d → ℕ ↦
    (Finset.univ : Finset (Finset (Fin d))).filter fun s ↦ ∀ r ∈ s, 1 ≤ α r
  let S₂ := (smolyakSimplex d q).sigma fun β : Fin d → ℕ ↦
    (Finset.univ : Finset (Finset (Fin d))).filter fun s ↦ s.card ≤ q - ∑ r : Fin d, β r
  have hbij : (∑ p ∈ S₁, ((-1 : R) ^ p.2.card) •
        Φ fun r ↦ u r (if r ∈ p.2 then p.1 r - 1 else p.1 r)) =
      ∑ p ∈ S₂, ((-1 : R) ^ p.2.card) • Φ fun r ↦ u r (p.1 r) := by
    refine Finset.sum_bij (fun p _ ↦ ⟨fun r ↦ if r ∈ p.2 then p.1 r - 1 else p.1 r, p.2⟩)
      ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro p hp
      simp only [S₁, S₂, Finset.mem_sigma, mem_smolyakSimplex, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp ⊢
      have hsum := sum_sub_indicator_eq hp.2; omega
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [S₁, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      rcases p₁ with ⟨α₁, s₁⟩; rcases p₂ with ⟨α₂, s₂⟩
      dsimp only at hp₁ hp₂
      have hsEq : s₁ = s₂ := congrArg Sigma.snd hEq; subst hsEq
      have hβEq : (fun r ↦ if r ∈ s₁ then α₁ r - 1 else α₁ r) =
          (fun r ↦ if r ∈ s₁ then α₂ r - 1 else α₂ r) := by simpa using hEq
      congr 1; ext r; have hr := congr_fun hβEq r
      by_cases hrs : r ∈ s₁
      · have h1 := hp₁.2 r hrs; have h2 := hp₂.2 r hrs
        simp only [hrs, ↓reduceIte] at hr; omega
      · simpa only [hrs, ↓reduceIte] using hr
    · intro p hp
      simp only [S₁, S₂, Finset.mem_sigma, mem_smolyakSimplex, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp ⊢
      refine ⟨⟨fun r ↦ if r ∈ p.2 then p.1 r + 1 else p.1 r, p.2⟩,
        ⟨by rw [sum_add_indicator_eq]; omega, fun r hr ↦ by simp only [hr, ↓reduceIte]; omega⟩, ?_⟩
      rcases p with ⟨β, s⟩; congr 1; ext r; by_cases hr : r ∈ s <;> simp [hr]
  change (∑ p ∈ S₁, _) = _
  rw [hbij]; dsimp only [S₂]; rw [Finset.sum_sigma]
  simp_rw [← Finset.sum_smul, sum_subsets_card_le_neg_one_pow hd]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun β hβ hnot ↦ ?_
  have hnot' : ¬(q + 1 ≤ ∑ r : Fin d, β r + d) := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hβ, h⟩)
  have hlt : d - 1 < q - ∑ r : Fin d, β r := by have := mem_smolyakSimplex.mp hβ; omega
  rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_smul]

section SmolyakTensorOpSemiring

variable {d : ℕ} {R : Type*} [CommSemiring R]
  {V W : Fin d → Type*} [∀ r, AddCommMonoid (V r)] [∀ r, Module R (V r)]
  [∀ r, AddCommGroup (W r)] [∀ r, Module R (W r)]

/-- The $d$-dimensional level-$q$ Smolyak hierarchical linear operator
$S_{d, q} : \bigotimes_r V_r \to \bigotimes_r W_r$ associated with univariate `R`-linear operator
sequences `U r : ℕ → V r →ₗ[R] W r`. -/
noncomputable def smolyakTensorOp (q : ℕ) (U : ∀ r : Fin d, ℕ → V r →ₗ[R] W r) :
    (⨂[R] r : Fin d, V r) →ₗ[R] (⨂[R] r : Fin d, W r) :=
  ∑ α ∈ smolyakSimplex d q, PiTensorProduct.map fun r ↦ hierDiffLinear (U r) (α r)

theorem smolyakTensorOp_def (q : ℕ) (U : ∀ r : Fin d, ℕ → V r →ₗ[R] W r) :
    smolyakTensorOp q U =
      ∑ α ∈ smolyakSimplex d q, PiTensorProduct.map fun r ↦ hierDiffLinear (U r) (α r) := by rfl

@[simp]
theorem smolyakTensorOp_zero (U : ∀ r : Fin d, ℕ → V r →ₗ[R] W r) :
    smolyakTensorOp 0 U = PiTensorProduct.map fun r ↦ U r 0 := by
  rw [smolyakTensorOp_def, smolyakSimplex_zero_right, Finset.sum_singleton]
  simp only [Pi.zero_apply, hierDiffLinear_zero]

/-- Mixed tensor-product exactness of `smolyakTensorOp`: if `l ∈ smolyakSimplex d q` and
`U r k (v r) = T r (v r)` for all `r` and all `k ≥ l r`, then `smolyakTensorOp q U` maps the pure
tensor `⨂ₜ[R] r, v r` to `⨂ₜ[R] r, T r (v r)`. -/
theorem smolyakTensorOp_tprod_exact {q : ℕ} (U : ∀ r : Fin d, ℕ → V r →ₗ[R] W r)
    (T : ∀ r : Fin d, V r → W r) {l : Fin d → ℕ} (hl : l ∈ smolyakSimplex d q)
    (v : ∀ r : Fin d, V r) (hU : ∀ r, ∀ k ≥ l r, U r k (v r) = T r (v r)) :
    smolyakTensorOp q U (PiTensorProduct.tprod R v) =
      PiTensorProduct.tprod R fun r ↦ T r (v r) := by
  rw [smolyakTensorOp_def]
  simp only [LinearMap.sum_apply, PiTensorProduct.map_tprod, hierDiffLinear_apply, hierDiff_def]
  exact multilinear_smolyak_exact (PiTensorProduct.tprod R (s := W))
    (fun r k ↦ U r k (v r)) (fun r ↦ T r (v r)) hl hU

end SmolyakTensorOpSemiring

/-- Classical signed binomial Smolyak combination formula for the $d$-fold tensor-product linear
operator `smolyakTensorOp` (`1 ≤ d`). -/
theorem smolyakTensorOp_eq_combSum {d : ℕ} (hd : 1 ≤ d) (q : ℕ) {R : Type*} [CommRing R]
    {V W : Fin d → Type*} [∀ r, AddCommMonoid (V r)] [∀ r, Module R (V r)]
    [∀ r, AddCommGroup (W r)] [∀ r, Module R (W r)]
    (U : ∀ r : Fin d, ℕ → V r →ₗ[R] W r) :
    smolyakTensorOp q U =
      ∑ β ∈ (smolyakSimplex d q).filter (fun β ↦ q + 1 ≤ ∑ r : Fin d, β r + d),
        ((-1 : R) ^ (q - ∑ r : Fin d, β r) *
            (Nat.choose (d - 1) (q - ∑ r : Fin d, β r) : R)) •
          PiTensorProduct.map fun r ↦ U r (β r) := by
  simpa only [smolyakTensorOp_def, hierDiffLinear_def, PiTensorProduct.mapMultilinear_apply] using
    multilinear_smolyak_combSum hd q (PiTensorProduct.mapMultilinear R V W) U

section SmolyakProdEval

variable {d : ℕ} {V R : Type*} [CommRing R]

/-- Factorizable scalar/ring Smolyak functional evaluating
`∑ α ∈ smolyakSimplex d q, ∏ r : Fin d, hierDiff (U r) (α r) (f r)`. -/
def smolyakProdEval (q : ℕ) (U : Fin d → ℕ → V → R) (f : Fin d → V) : R :=
  ∑ α ∈ smolyakSimplex d q, ∏ r : Fin d, hierDiff (U r) (α r) (f r)

theorem smolyakProdEval_def (q : ℕ) (U : Fin d → ℕ → V → R) (f : Fin d → V) :
    smolyakProdEval q U f =
      ∑ α ∈ smolyakSimplex d q, ∏ r : Fin d, hierDiff (U r) (α r) (f r) := by rfl

@[simp, grind =]
theorem smolyakProdEval_zero (U : Fin d → ℕ → V → R) (f : Fin d → V) :
    smolyakProdEval 0 U f = ∏ r : Fin d, U r 0 (f r) := by simp [smolyakProdEval_def]

/-- Tensor-product exactness of `smolyakProdEval`: if `l ∈ smolyakSimplex d q` and
`U r k (f r) = T r (f r)` for all `r` and all `k ≥ l r`, then
`smolyakProdEval q U f = ∏ r : Fin d, T r (f r)`. -/
theorem smolyakProdEval_exact {q : ℕ} (U : Fin d → ℕ → V → R) (T : Fin d → V → R)
    (f : Fin d → V) {l : Fin d → ℕ} (hl : l ∈ smolyakSimplex d q)
    (hU : ∀ r, ∀ k ≥ l r, U r k (f r) = T r (f r)) :
    smolyakProdEval q U f = ∏ r : Fin d, T r (f r) := by
  simpa only [smolyakProdEval_def, hierDiff_def, MultilinearMap.mkPiRing_apply, smul_eq_mul,
    mul_one] using multilinear_smolyak_exact (MultilinearMap.mkPiRing R (Fin d) (1 : R))
      (fun r k ↦ U r k (f r)) (fun r ↦ T r (f r)) hl hU

end SmolyakProdEval

/-- Signed binomial Smolyak combination identity for products of univariate differences over any
commutative ring `R` (`1 ≤ d`). -/
theorem sum_smolyakSimplex_prod_hierDiff {d : ℕ} (hd : 1 ≤ d) (q : ℕ) {R : Type*}
    [CommRing R] (u : Fin d → ℕ → R) :
    (∑ α ∈ smolyakSimplex d q,
        ∏ r : Fin d, (if α r = 0 then u r 0 else u r (α r) - u r (α r - 1))) =
      ∑ β ∈ (smolyakSimplex d q).filter (fun β ↦ q + 1 ≤ ∑ r : Fin d, β r + d),
        (-1 : R) ^ (q - ∑ r : Fin d, β r) *
          (Nat.choose (d - 1) (q - ∑ r : Fin d, β r) : R) *
          ∏ r : Fin d, u r (β r) := by
  simpa only [MultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one] using
    multilinear_smolyak_combSum hd q (MultilinearMap.mkPiRing R (Fin d) (1 : R)) u

/-- Signed binomial Smolyak combination identity for `smolyakProdEval` (`1 ≤ d`). -/
theorem smolyakProdEval_eq_combSum {d : ℕ} (hd : 1 ≤ d) (q : ℕ) {V R : Type*} [CommRing R]
    (U : Fin d → ℕ → V → R) (f : Fin d → V) :
    smolyakProdEval q U f =
      ∑ β ∈ (smolyakSimplex d q).filter (fun β ↦ q + 1 ≤ ∑ r : Fin d, β r + d),
        (-1 : R) ^ (q - ∑ r : Fin d, β r) *
          (Nat.choose (d - 1) (q - ∑ r : Fin d, β r) : R) *
          ∏ r : Fin d, U r (β r) (f r) := by
  rw [smolyakProdEval_def]
  simpa only [hierDiff_def] using sum_smolyakSimplex_prod_hierDiff hd q fun r k ↦ U r k (f r)

/-! ### 5. Uniform tensor grid cardinality and marginal collapse -/

/-- For `1 ≤ m` and `a < b`, the midpoint uniform grid `uniformNodesIcc a b m` has exact
cardinality `m`. -/
theorem card_uniformNodesIcc {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hab : a < b) :
    (uniformNodesIcc a b m).card = m := by
  rw [uniformNodesIcc_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hstrict : StrictMono fun k : ℕ ↦ a + (((k : ℝ) + 1 / 2) / (m : ℝ)) * (b - a) := by
    intro k₁ k₂ hk
    have hk' : (k₁ : ℝ) + 1 / 2 < (k₂ : ℝ) + 1 / 2 := by
      have : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr hk
      linarith
    have hdiv : ((k₁ : ℝ) + 1 / 2) / (m : ℝ) < ((k₂ : ℝ) + 1 / 2) / (m : ℝ) :=
      div_lt_div_of_pos_right hk' hm_pos
    have hmul := mul_lt_mul_of_pos_right hdiv hba_pos
    linarith
  rw [Finset.card_image_of_injective _ hstrict.injective, Finset.card_range]

/-- For `1 ≤ m` and any non-degenerate box (`∀ r, a r < b r`), the $d$-dimensional uniform tensor
grid `uniformTensorGrid m a b` has exact cardinality `m ^ d`. -/
theorem card_uniformTensorGrid {d m : ℕ} (hm : 1 ≤ m) {a b : Fin d → ℝ} (hab : ∀ r, a r < b r) :
    (uniformTensorGrid m a b).card = m ^ d := by
  rw [uniformTensorGrid_def, Fintype.card_piFinset]
  have hcongr : (∏ r : Fin d, (uniformNodesIcc (a r) (b r) m).card) = ∏ _r : Fin d, m :=
    Finset.prod_congr rfl fun r _ ↦ card_uniformNodesIcc hm (hab r)
  rw [hcongr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- One-dimensional marginal coordinate projection collapse of `uniformTensorGrid`: for `1 ≤ m`
and any coordinate `r : Fin d`, projecting `uniformTensorGrid m a b` onto coordinate `r` yields
`uniformNodesIcc (a r) (b r) m`. -/
theorem image_coord_uniformTensorGrid {d m : ℕ} (hm : 1 ≤ m) (a b : Fin d → ℝ) (r : Fin d) :
    (uniformTensorGrid m a b).image (fun x ↦ x r) = uniformNodesIcc (a r) (b r) m := by
  rw [uniformTensorGrid_def]
  exact Fintype.eval_image_piFinset _ r fun s _ ↦ uniformNodesIcc_nonempty (a s) (b s) hm

/-- One-dimensional marginal projection cardinality of `uniformTensorGrid`: for `1 ≤ m` and
`a r < b r`, projecting the $m^d$-point uniform tensor grid onto coordinate `r` produces only `m`
distinct abscissae. -/
theorem card_image_coord_uniformTensorGrid {d m : ℕ} (hm : 1 ≤ m) {a b : Fin d → ℝ}
    (r : Fin d) (hab : a r < b r) :
    ((uniformTensorGrid m a b).image (fun x ↦ x r)).card = m := by
  rw [image_coord_uniformTensorGrid hm a b r, card_uniformNodesIcc hm hab]

/-! ### 6. Exact Clenshaw–Curtis Smolyak node counts -/

/-- Recursive cardinality identity across dimension for any nested 1D node family `X`:
`#(smolyakGrid (d + 1) q X) = ∑ k ≤ q, #(nodeSurplus X k) * #(smolyakGrid d (q - k) X)`. -/
theorem card_smolyakGrid_succ_left {X : ℕ → Finset ℝ} (hX : Monotone X) (d q : ℕ) :
    (smolyakGrid (d + 1) q X).card =
      ∑ k ∈ Finset.range (q + 1),
        (nodeSurplus X k).card * (smolyakGrid d (q - k) X).card := by
  rw [card_smolyakGrid hX (d + 1) q, smolyakSimplex_succ_left,
    Finset.sum_biUnion disjoint_map_consSimplexEmbedding]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_map, card_smolyakGrid hX d (q - k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [consSimplexEmbedding_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- Recursive cardinality identity across dimension for Clenshaw–Curtis Smolyak sparse grids. -/
theorem card_ccSmolyakGrid_succ_left (d q : ℕ) :
    (ccSmolyakGrid (d + 1) q).card =
      ∑ k ∈ Finset.range (q + 1),
        (ccSurplus k).card * (ccSmolyakGrid d (q - k)).card := by
  simpa only [ccSmolyakGrid_def, nodeSurplus_ccNodes] using
    card_smolyakGrid_succ_left ccNodes_mono d q

/-- At level `q = 0`, `(ccSmolyakGrid d 0).card = 1` in every dimension `d : ℕ`. -/
theorem card_ccSmolyakGrid_zero (d : ℕ) : (ccSmolyakGrid d 0).card = 1 := by
  rw [ccSmolyakGrid_zero, Finset.card_singleton]

/-- In dimension `d = 0`, `(ccSmolyakGrid 0 q).card = 1` at every level `q : ℕ`. -/
@[simp, grind =]
theorem card_ccSmolyakGrid_zero_left (q : ℕ) : (ccSmolyakGrid 0 q).card = 1 := by
  rw [card_ccSmolyakGrid, smolyakSimplex_zero_left, Finset.sum_singleton]; simp

/-- At level `q = 1`, the Clenshaw–Curtis Smolyak sparse grid in dimension `d` has exact
cardinality `1 + 2 * d`. -/
theorem card_ccSmolyakGrid_one (d : ℕ) : (ccSmolyakGrid d 1).card = 1 + 2 * d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [card_ccSmolyakGrid_succ_left d 1, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, card_ccSurplus_zero, card_ccSurplus_one,
      card_ccSmolyakGrid_zero, ih]
    ring

/-- At level `q = 2`, the Clenshaw–Curtis Smolyak sparse grid in dimension `d` has exact
cardinality `1 + 2 * d + 2 * d ^ 2`. -/
theorem card_ccSmolyakGrid_two (d : ℕ) :
    (ccSmolyakGrid d 2).card = 1 + 2 * d + 2 * d ^ 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hc2 : (ccSurplus 2).card = 2 := by simp
    have hsub : 2 - 1 = 1 := rfl
    rw [card_ccSmolyakGrid_succ_left d 2, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.sub_zero, hsub, Nat.sub_self, card_ccSurplus_zero, card_ccSurplus_one, hc2,
      card_ccSmolyakGrid_zero, card_ccSmolyakGrid_one, ih]
    ring

/-- Exact Clenshaw–Curtis Smolyak node count in dimension `d = 2` at level `q = 1`: `5` nodes. -/
theorem card_ccSmolyakGrid_two_one : (ccSmolyakGrid 2 1).card = 5 := by rw [card_ccSmolyakGrid_one]

/-- Exact Clenshaw–Curtis Smolyak node count in dimension `d = 2` at level `q = 2`: `13` nodes. -/
theorem card_ccSmolyakGrid_two_two : (ccSmolyakGrid 2 2).card = 13 := by
  rw [card_ccSmolyakGrid_two]; decide

/-- Full 2D level-`2` Clenshaw–Curtis tensor grid size `(ccOrder 2) ^ 2 = 25`, strictly exceeding
`(ccSmolyakGrid 2 2).card = 13`. -/
theorem card_ccSmolyakGrid_two_two_lt_ccOrder_sq :
    (ccSmolyakGrid 2 2).card < (ccOrder 2) ^ 2 ∧ (ccOrder 2) ^ 2 = 25 := by
  rw [card_ccSmolyakGrid_two_two]
  have ho2 : ccOrder 2 = 5 := by rw [ccOrder_succ 1]; decide
  rw [ho2]; decide

/-- Exact Clenshaw–Curtis Smolyak node count in dimension `d = 3` at level `q = 1`: `7` nodes. -/
theorem card_ccSmolyakGrid_three_one : (ccSmolyakGrid 3 1).card = 7 := by
  rw [card_ccSmolyakGrid_one]

/-- Exact Clenshaw–Curtis Smolyak node count in dimension `d = 3` at level `q = 2`: `25` nodes. -/
theorem card_ccSmolyakGrid_three_two : (ccSmolyakGrid 3 2).card = 25 := by
  rw [card_ccSmolyakGrid_two]; decide

/-- Comparison of `(ccSmolyakGrid 3 2).card = 25` against the `3^3 = 27` level-`1` tensor grid
`(ccOrder 1) ^ 3` and the `5^3 = 125` level-`2` tensor grid `(ccOrder 2) ^ 3`. -/
theorem card_ccSmolyakGrid_three_two_lt_ccOrder_cube :
    (ccSmolyakGrid 3 2).card < 3 ^ 3 ∧
      (ccOrder 1) ^ 3 = 3 ^ 3 ∧
      3 ^ 3 = 27 ∧
      3 ^ 3 < (ccOrder 2) ^ 3 ∧
      (ccOrder 2) ^ 3 = 125 := by
  rw [card_ccSmolyakGrid_three_two]
  have ho1 : ccOrder 1 = 3 := by rw [ccOrder_succ 0]; decide
  have ho2 : ccOrder 2 = 5 := by rw [ccOrder_succ 1]; decide
  rw [ho1, ho2]; decide

end PaperLib.SmolyakCollocation
