module

public import PaperLib.NumericalAnalysis.Approximation.HierarchicalSpline.Refinement
public import PaperLib.NumericalAnalysis.Approximation.HierarchicalSpline.WeightedQuadrature

import Mathlib.Topology.Algebra.Polynomial
public import PaperLib.NumericalAnalysis.Approximation.TruncatedHierarchical.Basic

/-!
# Hierarchical B-Spline Spaces, Kraft Linear Independence, and Admissible Meshes

Develops axis-aligned closed hyperrectangles and open/closed support closure equivalences in
`EuclideanSpace ℝ (Fin d)`, local sub-box B-spline linear independence, bundled `d`-dimensional
multilevel hierarchical B-spline spaces (`PaperLib.BSpline.HierarchicalSplineSpace`) with Kraft
active basis selection across arbitrary nested closed subdomains, Kraft's linear independence
theorem, active basis injectivity, active-cell coverage of nonempty open subsets, class-`r` mesh
admissibility and its `|ℓ - m| ≤ r - 1` level-interaction bound, multilevel active quadrature node
bounds for `wqNodes1D`, and a two-level bivariate quadratic admissible hierarchical B-spline
verification witness.

## Main declarations
- `PaperLib.BSpline.mem_closedBox'`, `PaperLib.BSpline.isClosed_closedBox'`,
  `PaperLib.BSpline.openBox_subset_closedBox'`, `PaperLib.BSpline.closure_openBox_eq_closedBox'`,
  `PaperLib.BSpline.openBox_subset_iff_closedBox_subset_of_isClosed`,
  `PaperLib.BSpline.linearIndependent_tensorBasisOn_subbox`
- `PaperLib.BSpline.HierarchicalSplineSpace`, `PaperLib.BSpline.HierarchicalSplineSpace.knot`,
  `PaperLib.BSpline.HierarchicalSplineSpace.lastIndex`,
  `PaperLib.BSpline.HierarchicalSplineSpace.isSimpleOpenKnot_knot`,
  `PaperLib.BSpline.HierarchicalSplineSpace.domain_eq_empty_of_gt`,
  `PaperLib.BSpline.HierarchicalSplineSpace.ndofsUnivar`,
  `PaperLib.BSpline.HierarchicalSplineSpace.ndofsBspline`,
  `PaperLib.BSpline.HierarchicalSplineSpace.fnUnivar`,
  `PaperLib.BSpline.HierarchicalSplineSpace.fnLvl`,
  `PaperLib.BSpline.HierarchicalSplineSpace.openSupp`,
  `PaperLib.BSpline.HierarchicalSplineSpace.closedSupp`,
  `PaperLib.BSpline.HierarchicalSplineSpace.openCell`,
  `PaperLib.BSpline.HierarchicalSplineSpace.closedCell`,
  `PaperLib.BSpline.HierarchicalSplineSpace.IsActiveCell`,
  `PaperLib.BSpline.HierarchicalSplineSpace.activeCells`,
  `PaperLib.BSpline.HierarchicalSplineSpace.IsActiveBasis`,
  `PaperLib.BSpline.HierarchicalSplineSpace.activeFnTids`,
  `PaperLib.BSpline.HierarchicalSplineSpace.ndofsHrLvl`,
  `PaperLib.BSpline.HierarchicalSplineSpace.dofsHr`,
  `PaperLib.BSpline.HierarchicalSplineSpace.ndofsHr`,
  `PaperLib.BSpline.HierarchicalSplineSpace.sum_ndofsHrLvl_eq_ndofsHr`,
  `PaperLib.BSpline.HierarchicalSplineSpace.hierBasisFun`
- `PaperLib.BSpline.HierarchicalSplineSpace.linearIndependent_hierBasisFun_openBox`,
  `PaperLib.BSpline.HierarchicalSplineSpace.linearIndependent_hierBasisFun`,
  `PaperLib.BSpline.HierarchicalSplineSpace.injOn_hierBasisFun_dofsHr`,
  `PaperLib.BSpline.HierarchicalSplineSpace.exists_activeCell_inter_nonempty`,
  `PaperLib.BSpline.HierarchicalSplineSpace.IsAdmissibleOfClass`,
  `PaperLib.BSpline.HierarchicalSplineSpace.dist_level_le_of_isAdmissibleOfClass`
- `PaperLib.BSpline.card_activeNodeIndices_dyadic_wqNodes1D_interior_le`,
  `PaperLib.BSpline.card_activeNodeIndices_dyadic_wqNodes1D_single_boundary_le`,
  `PaperLib.BSpline.card_activeNodeIndices_dyadic_wqNodes1D_le`
-/

public section

open Finset Polynomial BSpline
open scoped BigOperators Polynomial

namespace PaperLib.BSpline

/-! ### 1. Closed Hyperrectangles, Closure Bridges, and Sub-Box Linear Independence -/

@[grind =] theorem mem_closedBox' {d : ℕ} {a b : Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedBox a b ↔ ∀ c, a c ≤ x c ∧ x c ≤ b c := Iff.rfl

/-- Topological openness of axis-aligned open boxes `openBox a b`. -/
theorem isOpen_openBox' {d : ℕ} (a b : Fin d → ℝ) : IsOpen (openBox a b) := by
  rw [show openBox a b = ⋂ c : Fin d, (EuclideanSpace.proj c) ⁻¹' Set.Ioo (a c) (b c) by
    ext x; simp [mem_openBox, Set.mem_Ioo]]
  exact isOpen_iInter_of_finite fun c ↦ isOpen_Ioo.preimage (EuclideanSpace.proj c).continuous

/-- Topological closedness of axis-aligned closed boxes `closedBox a b`. -/
theorem isClosed_closedBox' {d : ℕ} (a b : Fin d → ℝ) : IsClosed (closedBox a b) := by
  rw [show closedBox a b = ⋂ c : Fin d, (EuclideanSpace.proj c) ⁻¹' Set.Icc (a c) (b c) by
    ext x; simp [Set.mem_Icc]]
  exact isClosed_iInter fun c ↦ isClosed_Icc.preimage (EuclideanSpace.proj c).continuous

/-- Inclusion `openBox a b ⊆ closedBox a b`. -/
theorem openBox_subset_closedBox' {d : ℕ} (a b : Fin d → ℝ) : openBox a b ⊆ closedBox a b :=
  fun _ hx c ↦ ⟨(hx c).1.le, (hx c).2.le⟩

/-- Nonemptiness of `openBox a b` whenever `a c < b c` in every coordinate `c`. -/
theorem openBox_nonempty {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ c, a c < b c) :
    (openBox a b).Nonempty :=
  ⟨WithLp.toLp 2 fun c ↦ (a c + b c) / 2, fun c ↦ by
    change a c < (a c + b c) / 2 ∧ (a c + b c) / 2 < b c
    exact ⟨by linarith [hab c], by linarith [hab c]⟩⟩

/-- Closure identity `closure (openBox a b) = closedBox a b` whenever `∀ c, a c < b c`. -/
theorem closure_openBox_eq_closedBox' {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ c, a c < b c) :
    closure (openBox a b) = closedBox a b := by
  refine Set.Subset.antisymm (closure_minimal (openBox_subset_closedBox' a b)
    (isClosed_closedBox' a b)) fun x hx ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  let xm : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun c ↦ (a c + b c) / 2
  let t : ℝ := min (1 / 2) (ε / (2 * (‖x - xm‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let y : EuclideanSpace ℝ (Fin d) := t • xm + (1 - t) • x
  refine ⟨y, fun c ↦ ?_, ?_⟩
  · have hyc : y c = t * ((a c + b c) / 2) + (1 - t) * x c := rfl
    rw [hyc]
    exact ⟨by nlinarith [hab c, (hx c).1], by nlinarith [hab c, (hx c).2]⟩
  · have hdiff : x - y = t • (x - xm) := by
      ext c; change x c - (t * xm c + (1 - t) * x c) = t * (x c - xm c); ring
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have ht_le : t ≤ ε / (2 * (‖x - xm‖ + 1)) := min_le_right _ _
    have hmul : t * ‖x - xm‖ ≤ (ε / (2 * (‖x - xm‖ + 1))) * ‖x - xm‖ :=
      mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
    have hlt_one : ‖x - xm‖ / (2 * (‖x - xm‖ + 1)) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [norm_nonneg (x - xm)])
    calc t * ‖x - xm‖
        ≤ ε * (‖x - xm‖ / (2 * (‖x - xm‖ + 1))) := by
          linarith [show (ε / (2 * (‖x - xm‖ + 1))) * ‖x - xm‖ =
            ε * (‖x - xm‖ / (2 * (‖x - xm‖ + 1))) by ring]
      _ < ε * 1 := mul_lt_mul_of_pos_left hlt_one hε
      _ = ε := mul_one ε

/-- Equivalence `openBox a b ⊆ S ↔ closedBox a b ⊆ S` for any closed set `S` when `∀ c, a c < b
  c`. -/
theorem openBox_subset_iff_closedBox_subset_of_isClosed {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ c, a c < b c) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsClosed S) :
    openBox a b ⊆ S ↔ closedBox a b ⊆ S :=
  ⟨fun h ↦ closure_openBox_eq_closedBox' hab ▸ closure_minimal h hS,
   fun h ↦ (openBox_subset_closedBox' a b).trans h⟩

/-- Local linear independence of the `(p + 1)^d` active tensor-product B-splines of `meshElement k
  (fun _ ↦ p) m e` on any nonempty open sub-hyperrectangle `openBox u v ⊆ meshElement`. -/
theorem linearIndependent_tensorBasisOn_subbox {d p : ℕ} {k : Fin d → ℕ → ℝ} {m : Fin d → ℕ}
    {a b : Fin d → ℝ} (hk : ∀ c, IsSimpleOpenKnot (k c) p (m c) (a c) (b c))
    (e : CellIndex (fun _ ↦ p) m) {u v : Fin d → ℝ}
    (huv : ∀ c, k c (p + (e c).val) ≤ u c ∧ u c < v c ∧ v c ≤ k c (p + (e c).val + 1)) :
    LinearIndependent ℝ (fun (r : LocalIndex (fun _ ↦ p)) (x : openBox u v) ↦
      tensorBasisOn k (fun _ ↦ p) (fun c ↦ (e c).val + (r c).val) x.1) := by
  refine linearIndependent_prod_openBox (I := fun _ ↦ Fin (p + 1)) (u := u) (v := v)
    (φ := fun c r t ↦ basis (k c) p ((e c).val + r.val) t) fun c ↦ ?_
  rw [Fintype.linearIndependent_iff]
  intro α hα
  have hli := linearIndependent_basisPoly (hk c).monotone (Nat.le_add_right p (e c).val)
    ((hk c).strictMono_span (e c).isLt)
  simp only [show p + (e c).val - p = (e c).val by omega] at hli
  refine Fintype.linearIndependent_iff.mp hli α
    (Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite (huv c).2.1).mono fun t ht ↦ ?_))
  have ht_span : t ∈ Set.Ioo (k c (p + (e c).val)) (k c (p + (e c).val + 1)) :=
    ⟨(huv c).1.trans_lt ht.1, ht.2.trans_le (huv c).2.2⟩
  have ht0 := congr_fun hα ⟨t, ht⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht0
  simp only [Set.mem_ofPred_eq, eval_finsetSum, eval_smul, smul_eq_mul, eval_zero]
  rw [← ht0]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [basis_eq_eval_basisPoly
      (fun j ↦ (le_or_gt j (p + (e c).val)).imp ((hk c).monotone ·) ((hk c).monotone ·)) p _
      ht_span]

/-! ### 2. Bundled Hierarchical B-Spline Space and Kraft Active Selection -/

/-- `d`-dimensional multilevel hierarchical B-spline space of refinement depth `L` and uniform
  polynomial degree `p` on a closed hyperrectangle `closedBox a b` with nested closed subdomains
  `domain 0 ⊇ domain 1 ⊇ ⋯ ⊇ domain (L + 1) = ∅`. -/
@[ext]
structure HierarchicalSplineSpace (d L p : ℕ) where
  /-- Lower coordinate bounds of the ambient parametric hyperrectangle. -/
  a : Fin d → ℝ
  /-- Upper coordinate bounds of the ambient parametric hyperrectangle. -/
  b : Fin d → ℝ
  /-- Coarse level-`0` univariate knot sequences in each coordinate direction. -/
  k₀ : Fin d → ℕ → ℝ
  /-- Coarse level-`0` last knot indices in each coordinate direction. -/
  m₀ : Fin d → ℕ
  /-- Simple open `(p + 1)`-clamped knot condition on `[a c, b c]` in every coordinate `c`. -/
  is_simple_open : ∀ c : Fin d, IsSimpleOpenKnot (k₀ c) p (m₀ c) (a c) (b c)
  /-- Nested closed subdomain sequence `Ω^ℓ ⊆ ℝ^d` indexed by `ℓ : ℕ`. -/
  domain : ℕ → Set (EuclideanSpace ℝ (Fin d))
  /-- Full coarse domain condition `Ω^0 = closedBox a b`. -/
  domain_zero : domain 0 = closedBox a b
  /-- Antitone nesting `ℓ₁ ≤ ℓ₂ → Ω^{ℓ₂} ⊆ Ω^{ℓ₁}`. -/
  domain_antitone : Antitone domain
  /-- Topological closedness of each subdomain `Ω^ℓ`. -/
  domain_closed : ∀ ℓ : ℕ, IsClosed (domain ℓ)
  /-- Termination `Ω^{L + 1} = ∅` above maximum refinement level `L`. -/
  domain_top : domain (L + 1) = ∅

namespace HierarchicalSplineSpace

variable {d L p : ℕ} (H : HierarchicalSplineSpace d L p)

/-- Level-`ℓ` dyadic knot sequence in coordinate `c`. -/
@[expose] noncomputable def knot (ℓ : ℕ) (c : Fin d) : ℕ → ℝ := dyadicKnot' (H.k₀ c) p (H.m₀ c) ℓ

theorem knot_def (ℓ : ℕ) (c : Fin d) : H.knot ℓ c = dyadicKnot' (H.k₀ c) p (H.m₀ c) ℓ := rfl

@[simp, grind =] theorem knot_zero (c : Fin d) : H.knot 0 c = H.k₀ c := rfl

/-- Level-`ℓ` last knot index in coordinate `c`. -/
@[expose] def lastIndex (ℓ : ℕ) (c : Fin d) : ℕ := dyadicLastIndex p (H.m₀ c) ℓ

theorem lastIndex_def (ℓ : ℕ) (c : Fin d) : H.lastIndex ℓ c = dyadicLastIndex p (H.m₀ c) ℓ := rfl

@[simp, grind =] theorem lastIndex_zero (c : Fin d) : H.lastIndex 0 c = H.m₀ c := rfl

/-- Simple open `(p + 1)`-clamped knot property of `H.knot ℓ c` at every level `ℓ` and coordinate
  `c`. -/
theorem isSimpleOpenKnot_knot (ℓ : ℕ) (c : Fin d) :
    IsSimpleOpenKnot (H.knot ℓ c) p (H.lastIndex ℓ c) (H.a c) (H.b c) :=
  isSimpleOpenKnot_dyadicKnot' (H.is_simple_open c) ℓ

/-- Emptiness `H.domain ℓ = ∅` for every level `ℓ > L`. -/
theorem domain_eq_empty_of_gt {ℓ : ℕ} (h : L < ℓ) : H.domain ℓ = ∅ :=
  Set.eq_empty_of_subset (H.domain_antitone (Nat.succ_le_of_lt h)) H.domain_top

/-- Multi-index type `∀ c : Fin d, Fin (numBasis p (H.lastIndex ℓ c))` of level-`ℓ` tensor-product
  B-splines. -/
abbrev LevelIndex (ℓ : ℕ) : Type := TensorIndex (fun _ ↦ p) (H.lastIndex ℓ)

/-- Multi-index type `∀ c : Fin d, Fin (numSpans p (H.lastIndex ℓ c))` of level-`ℓ` Cartesian knot
  cells. -/
abbrev LevelCellIndex (ℓ : ℕ) : Type := CellIndex (fun _ ↦ p) (H.lastIndex ℓ)

/-- Univariate B-spline count `numBasis p (H.lastIndex ℓ c)` at level `ℓ` in coordinate `c`. -/
@[expose] def ndofsUnivar (ℓ : ℕ) (c : Fin d) : ℕ := numBasis p (H.lastIndex ℓ c)

theorem ndofsUnivar_def (ℓ : ℕ) (c : Fin d) :
    H.ndofsUnivar ℓ c = numBasis p (H.lastIndex ℓ c) := rfl

/-- Total level-`ℓ` tensor-product B-spline count `∏ c, H.ndofsUnivar ℓ c`. -/
@[expose] def ndofsBspline (ℓ : ℕ) : ℕ := ∏ c : Fin d, H.ndofsUnivar ℓ c

theorem ndofsBspline_def (ℓ : ℕ) : H.ndofsBspline ℓ = ∏ c : Fin d, H.ndofsUnivar ℓ c := rfl

/-- Cardinality of `H.LevelIndex ℓ` equals `H.ndofsBspline ℓ`. -/
theorem card_levelIndex_eq_ndofsBspline (ℓ : ℕ) :
    Fintype.card (H.LevelIndex ℓ) = H.ndofsBspline ℓ := by
  rw [ndofsBspline_def]; simp [ndofsUnivar_def]

/-- Univariate level-`ℓ` B-spline `basis (H.knot ℓ c) p i t` in coordinate `c`. -/
@[expose] noncomputable def fnUnivar (ℓ : ℕ) (c : Fin d) (i : ℕ) (t : ℝ) : ℝ :=
  basis (H.knot ℓ c) p i t

theorem fnUnivar_def (ℓ : ℕ) (c : Fin d) (i : ℕ) (t : ℝ) :
    H.fnUnivar ℓ c i t = basis (H.knot ℓ c) p i t := rfl

@[simp, grind =] theorem fnUnivar_apply (ℓ : ℕ) (c : Fin d) (i : ℕ) (t : ℝ) :
    H.fnUnivar ℓ c i t = basis (H.knot ℓ c) p i t := rfl

/-- Multivariate level-`ℓ` tensor-product B-spline `tensorBasisOn (H.knot ℓ) (fun _ ↦ p) i x`. -/
@[expose] noncomputable def fnLvl (ℓ : ℕ) (i : H.LevelIndex ℓ) (x : EuclideanSpace ℝ (Fin d)) :
    ℝ :=
  tensorBasisOn (H.knot ℓ) (fun _ ↦ p) (fun c ↦ (i c).val) x

theorem fnLvl_def (ℓ : ℕ) (i : H.LevelIndex ℓ) (x : EuclideanSpace ℝ (Fin d)) :
    H.fnLvl ℓ i x = tensorBasisOn (H.knot ℓ) (fun _ ↦ p) (fun c ↦ (i c).val) x := rfl

@[simp, grind =] theorem fnLvl_apply (ℓ : ℕ) (i : H.LevelIndex ℓ)
    (x : EuclideanSpace ℝ (Fin d)) :
    H.fnLvl ℓ i x = ∏ c : Fin d, basis (H.knot ℓ c) p (i c).val (x c) := rfl

/-- Open support hyperrectangle `∏ c, (H.knot ℓ c (i c), H.knot ℓ c (i c + p + 1))` of `H.fnLvl ℓ
  i`. -/
@[expose] noncomputable def openSupp (ℓ : ℕ) (i : H.LevelIndex ℓ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  openBox (fun c ↦ H.knot ℓ c (i c).val) (fun c ↦ H.knot ℓ c ((i c).val + p + 1))

theorem openSupp_def (ℓ : ℕ) (i : H.LevelIndex ℓ) :
    H.openSupp ℓ i =
      openBox (fun c ↦ H.knot ℓ c (i c).val) (fun c ↦ H.knot ℓ c ((i c).val + p + 1)) := rfl

@[simp, grind =] theorem mem_openSupp {ℓ : ℕ} {i : H.LevelIndex ℓ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ H.openSupp ℓ i ↔
      ∀ c, H.knot ℓ c (i c).val < x c ∧ x c < H.knot ℓ c ((i c).val + p + 1) := Iff.rfl

/-- Closed support hyperrectangle `∏ c, [H.knot ℓ c (i c), H.knot ℓ c (i c + p + 1)]` of `H.fnLvl ℓ
  i`. -/
@[expose] noncomputable def closedSupp (ℓ : ℕ) (i : H.LevelIndex ℓ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  closedBox (fun c ↦ H.knot ℓ c (i c).val) (fun c ↦ H.knot ℓ c ((i c).val + p + 1))

theorem closedSupp_def (ℓ : ℕ) (i : H.LevelIndex ℓ) :
    H.closedSupp ℓ i =
      closedBox (fun c ↦ H.knot ℓ c (i c).val) (fun c ↦ H.knot ℓ c ((i c).val + p + 1)) := rfl

@[simp, grind =] theorem mem_closedSupp {ℓ : ℕ} {i : H.LevelIndex ℓ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ H.closedSupp ℓ i ↔
      ∀ c, H.knot ℓ c (i c).val ≤ x c ∧ x c ≤ H.knot ℓ c ((i c).val + p + 1) := Iff.rfl

/-- Open Cartesian knot cell `meshElement (H.knot ℓ) (fun _ ↦ p) (H.lastIndex ℓ) e` at level `ℓ`. -/
@[expose] noncomputable def openCell (ℓ : ℕ) (e : H.LevelCellIndex ℓ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  meshElement (H.knot ℓ) (fun _ ↦ p) (H.lastIndex ℓ) e

theorem openCell_def (ℓ : ℕ) (e : H.LevelCellIndex ℓ) :
    H.openCell ℓ e = meshElement (H.knot ℓ) (fun _ ↦ p) (H.lastIndex ℓ) e := rfl

@[simp, grind =] theorem mem_openCell {ℓ : ℕ} {e : H.LevelCellIndex ℓ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ H.openCell ℓ e ↔
      ∀ c, H.knot ℓ c (p + (e c).val) < x c ∧ x c < H.knot ℓ c (p + (e c).val + 1) := Iff.rfl

/-- Closed Cartesian knot cell `∏ c, [H.knot ℓ c (p + e c), H.knot ℓ c (p + e c + 1)]` at level
  `ℓ`. -/
@[expose] noncomputable def closedCell (ℓ : ℕ) (e : H.LevelCellIndex ℓ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  closedBox (fun c ↦ H.knot ℓ c (p + (e c).val)) (fun c ↦ H.knot ℓ c (p + (e c).val + 1))

theorem closedCell_def (ℓ : ℕ) (e : H.LevelCellIndex ℓ) :
    H.closedCell ℓ e =
      closedBox (fun c ↦ H.knot ℓ c (p + (e c).val))
        (fun c ↦ H.knot ℓ c (p + (e c).val + 1)) := rfl

@[simp, grind =] theorem mem_closedCell {ℓ : ℕ} {e : H.LevelCellIndex ℓ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ H.closedCell ℓ e ↔
      ∀ c, H.knot ℓ c (p + (e c).val) ≤ x c ∧ x c ≤ H.knot ℓ c (p + (e c).val + 1) := Iff.rfl

/-- Active hierarchical cell predicate at level `ℓ`: `H.closedCell ℓ e ⊆ H.domain ℓ` and
  `¬ H.closedCell ℓ e ⊆ H.domain (ℓ + 1)`. -/
@[expose] def IsActiveCell (ℓ : Fin (L + 1)) (e : H.LevelCellIndex ℓ.val) : Prop :=
  H.closedCell ℓ.val e ⊆ H.domain ℓ.val ∧ ¬ H.closedCell ℓ.val e ⊆ H.domain (ℓ.val + 1)

theorem isActiveCell_def (ℓ : Fin (L + 1)) (e : H.LevelCellIndex ℓ.val) :
    H.IsActiveCell ℓ e ↔
      H.closedCell ℓ.val e ⊆ H.domain ℓ.val ∧ ¬ H.closedCell ℓ.val e ⊆ H.domain (ℓ.val + 1) :=
  Iff.rfl

@[simp, grind =] theorem isActiveCell_iff (ℓ : Fin (L + 1)) (e : H.LevelCellIndex ℓ.val) :
    H.IsActiveCell ℓ e ↔
      H.closedCell ℓ.val e ⊆ H.domain ℓ.val ∧ ¬ H.closedCell ℓ.val e ⊆ H.domain (ℓ.val + 1) :=
  Iff.rfl

/-- Finset of active level-`ℓ` hierarchical mesh cells. -/
@[expose] noncomputable def activeCells (ℓ : Fin (L + 1)) : Finset (H.LevelCellIndex ℓ.val) := by
  classical exact Finset.univ.filter (H.IsActiveCell ℓ)

theorem activeCells_def (ℓ : Fin (L + 1)) :
    H.activeCells ℓ = (by classical exact Finset.univ.filter (H.IsActiveCell ℓ)) := rfl

@[simp, grind =] theorem mem_activeCells {ℓ : Fin (L + 1)} {e : H.LevelCellIndex ℓ.val} :
    e ∈ H.activeCells ℓ ↔ H.IsActiveCell ℓ e := by rw [activeCells_def]; classical simp

/-- Kraft active basis multi-index predicate at level `ℓ`: `H.closedSupp ℓ i ⊆ H.domain ℓ` and
  `¬ H.closedSupp ℓ i ⊆ H.domain (ℓ + 1)`. -/
@[expose] def IsActiveBasis (ℓ : Fin (L + 1)) (i : H.LevelIndex ℓ.val) : Prop :=
  H.closedSupp ℓ.val i ⊆ H.domain ℓ.val ∧ ¬ H.closedSupp ℓ.val i ⊆ H.domain (ℓ.val + 1)

theorem isActiveBasis_def (ℓ : Fin (L + 1)) (i : H.LevelIndex ℓ.val) :
    H.IsActiveBasis ℓ i ↔
      H.closedSupp ℓ.val i ⊆ H.domain ℓ.val ∧ ¬ H.closedSupp ℓ.val i ⊆ H.domain (ℓ.val + 1) :=
  Iff.rfl

/-- Equivalence of Kraft's closed-support and open-support active selection criteria on closed
  subdomains. -/
theorem isActiveBasis_iff_openSupp (ℓ : Fin (L + 1)) (i : H.LevelIndex ℓ.val) :
    H.IsActiveBasis ℓ i ↔
      H.openSupp ℓ.val i ⊆ H.domain ℓ.val ∧ ¬ H.openSupp ℓ.val i ⊆ H.domain (ℓ.val + 1) := by
  have hlt : ∀ c : Fin d, H.knot ℓ.val c (i c).val < H.knot ℓ.val c ((i c).val + p + 1) :=
    fun c ↦ (H.isSimpleOpenKnot_knot ℓ.val c).knot_lt_add_succ
      (by rw [← numBasis_def]; exact (i c).isLt)
  rw [isActiveBasis_def, openSupp_def, closedSupp_def,
    openBox_subset_iff_closedBox_subset_of_isClosed hlt (H.domain_closed ℓ.val),
    openBox_subset_iff_closedBox_subset_of_isClosed hlt (H.domain_closed (ℓ.val + 1))]

/-- Finset of Kraft-active level-`ℓ` B-spline multi-indices. -/
@[expose] noncomputable def activeFnTids (ℓ : Fin (L + 1)) : Finset (H.LevelIndex ℓ.val) := by
  classical exact Finset.univ.filter (H.IsActiveBasis ℓ)

theorem activeFnTids_def (ℓ : Fin (L + 1)) :
    H.activeFnTids ℓ = (by classical exact Finset.univ.filter (H.IsActiveBasis ℓ)) := rfl

@[simp, grind =] theorem mem_activeFnTids {ℓ : Fin (L + 1)} {i : H.LevelIndex ℓ.val} :
    i ∈ H.activeFnTids ℓ ↔ H.IsActiveBasis ℓ i := by rw [activeFnTids_def]; classical simp

/-- Number of Kraft-active hierarchical B-splines at level `ℓ`. -/
@[expose] noncomputable def ndofsHrLvl (ℓ : Fin (L + 1)) : ℕ := (H.activeFnTids ℓ).card

theorem ndofsHrLvl_def (ℓ : Fin (L + 1)) : H.ndofsHrLvl ℓ = (H.activeFnTids ℓ).card := rfl

/-- Tagged global identifier type `Σ ℓ : Fin (L + 1), H.LevelIndex ℓ.val` for hierarchical
  B-splines. -/
abbrev BasisId : Type := Σ ℓ : Fin (L + 1), H.LevelIndex ℓ.val

/-- Global finset of Kraft-active hierarchical B-spline identifiers `(ℓ, i)`. -/
@[expose] noncomputable def dofsHr : Finset H.BasisId :=
  Finset.univ.biUnion fun ℓ : Fin (L + 1) ↦
    (H.activeFnTids ℓ).map ⟨fun i ↦ (⟨ℓ, i⟩ : H.BasisId), fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2⟩

theorem dofsHr_def :
    H.dofsHr = Finset.univ.biUnion fun ℓ : Fin (L + 1) ↦
      (H.activeFnTids ℓ).map
        ⟨fun i ↦ (⟨ℓ, i⟩ : H.BasisId), fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2⟩ := rfl

@[simp, grind =] theorem mem_dofsHr {idx : H.BasisId} :
    idx ∈ H.dofsHr ↔ idx.2 ∈ H.activeFnTids idx.1 := by
  rcases idx with ⟨ℓ, i⟩; rw [dofsHr_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨_, _, hmem⟩; obtain ⟨i', hi', heq⟩ := Finset.mem_map.mp hmem; cases heq; exact hi'
  · intro hi; exact ⟨ℓ, Finset.mem_univ ℓ, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩

/-- Total number `H.dofsHr.card` of active hierarchical B-splines across all levels `0 ≤ ℓ ≤ L`. -/
@[expose] noncomputable def ndofsHr : ℕ := H.dofsHr.card

theorem ndofsHr_def : H.ndofsHr = H.dofsHr.card := rfl

/-- Level-wise cardinality decomposition `∑ ℓ, H.ndofsHrLvl ℓ = H.ndofsHr`. -/
theorem sum_ndofsHrLvl_eq_ndofsHr : ∑ ℓ : Fin (L + 1), H.ndofsHrLvl ℓ = H.ndofsHr := by
  have heq : H.dofsHr = Finset.univ.sigma H.activeFnTids := by ext ⟨ℓ, i⟩; simp
  rw [ndofsHr_def, heq, Finset.card_sigma]; rfl

/-- Evaluation function `x ↦ H.fnLvl idx.1.val idx.2 x` of a hierarchical B-spline identifier
  `idx`. -/
@[expose] noncomputable def hierBasisFun (idx : H.BasisId) : EuclideanSpace ℝ (Fin d) → ℝ :=
  H.fnLvl idx.1.val idx.2

theorem hierBasisFun_def (idx : H.BasisId) : H.hierBasisFun idx = H.fnLvl idx.1.val idx.2 := rfl

@[simp, grind =] theorem hierBasisFun_apply (idx : H.BasisId) (x : EuclideanSpace ℝ (Fin d)) :
    H.hierBasisFun idx x = H.fnLvl idx.1.val idx.2 x := rfl

/-! ### 3. Kraft's Linear Independence, Active-Cell Coverage, and Admissible Meshes -/

/-- Pointwise nonnegativity of level-`ℓ` tensor-product B-splines `H.fnLvl ℓ i x`. -/
theorem fnLvl_nonneg (ℓ : ℕ) (i : H.LevelIndex ℓ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ H.fnLvl ℓ i x :=
  tensorBasisOn_nonneg (fun c ↦ (H.isSimpleOpenKnot_knot ℓ c).monotone) _ _ x

/-- Pointwise nonnegativity of every hierarchical B-spline `H.hierBasisFun idx x`. -/
theorem hierBasisFun_nonneg (idx : H.BasisId) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ H.hierBasisFun idx x :=
  H.fnLvl_nonneg idx.1.val idx.2 x

/-- Inclusion `H.openSupp ℓ i ⊆ openBox H.a H.b` for every level-`ℓ` basis multi-index `i`. -/
theorem openSupp_subset_openBox (ℓ : ℕ) (i : H.LevelIndex ℓ) :
    H.openSupp ℓ i ⊆ openBox H.a H.b := fun _ hx c ↦
  ⟨((H.isSimpleOpenKnot_knot ℓ c).mem_Icc (i c).val).1.trans_lt (hx c).1,
   (hx c).2.trans_le ((H.isSimpleOpenKnot_knot ℓ c).mem_Icc ((i c).val + p + 1)).2⟩

/-- Inclusion `H.openCell ℓ e ⊆ openBox H.a H.b` for every level-`ℓ` cell `e`. -/
theorem openCell_subset_openBox (ℓ : ℕ) (e : H.LevelCellIndex ℓ) :
    H.openCell ℓ e ⊆ openBox H.a H.b := fun _ hx c ↦
  ⟨((H.isSimpleOpenKnot_knot ℓ c).mem_Icc (p + (e c).val)).1.trans_lt (hx c).1,
   (hx c).2.trans_le ((H.isSimpleOpenKnot_knot ℓ c).mem_Icc (p + (e c).val + 1)).2⟩

/-- Inclusion `H.closedCell ℓ e ⊆ closedBox H.a H.b` for every level-`ℓ` cell `e`. -/
theorem closedCell_subset_closedBox (ℓ : ℕ) (e : H.LevelCellIndex ℓ) :
    H.closedCell ℓ e ⊆ closedBox H.a H.b := fun _ hx c ↦
  ⟨((H.isSimpleOpenKnot_knot ℓ c).mem_Icc (p + (e c).val)).1.trans (hx c).1,
   (hx c).2.trans ((H.isSimpleOpenKnot_knot ℓ c).mem_Icc (p + (e c).val + 1)).2⟩

private lemma exists_openBox_subset_of_mem_isOpen {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : IsOpen V) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ V) :
    ∃ u v : Fin d → ℝ, (∀ c, u c < x₀ c ∧ x₀ c < v c) ∧ openBox u v ⊆ V := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV x₀ hx₀
  let δ : ℝ := ε / ((d : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  refine ⟨fun c ↦ x₀ c - δ, fun c ↦ x₀ c + δ, fun c ↦ ⟨by linarith, by linarith⟩, fun y hy ↦
    hball (Metric.mem_ball.mpr ?_)⟩
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le, EuclideanSpace.real_norm_sq_eq]
  have hterm : ∀ c ∈ (Finset.univ : Finset (Fin d)), ((y - x₀) c) ^ 2 ≤ δ ^ 2 := fun c _ ↦ by
    have hyc : x₀ c - δ < y c ∧ y c < x₀ c + δ := hy c
    change (y c - x₀ c) ^ 2 ≤ δ ^ 2
    exact sq_le_sq.mpr (by rw [abs_of_pos hδ, abs_le]; exact ⟨by linarith, by linarith⟩)
  have hsum : ∑ c : Fin d, ((y - x₀) c) ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
    simpa using Finset.sum_le_sum hterm
  have hlt : (d : ℝ) * δ ^ 2 < (((d : ℝ) + 1) * δ) ^ 2 := by nlinarith [sq_pos_of_pos hδ]
  have heq : ((d : ℝ) + 1) * δ = ε := mul_div_cancel₀ ε (by positivity)
  rw [heq] at hlt; linarith

private lemma exists_span_of_mem_Ioo_notMem_knots {k : ℕ → ℝ} {m : ℕ} {a₀ b₀ t : ℝ}
    (hk : IsSimpleOpenKnot k p m a₀ b₀) (ht : t ∈ Set.Ioo a₀ b₀)
    (hnot : ∀ s ≤ numSpans p m, t ≠ k (p + s)) :
    ∃ e : Fin (numSpans p m), t ∈ Set.Ioo (k (p + e.val)) (k (p + e.val + 1)) := by
  have hm := hk.two_mul_le
  let S : Finset ℕ := (Finset.range (numSpans p m + 1)).filter fun s ↦ t < k (p + s)
  have hS_mem : numSpans p m ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), by
      rw [numSpans_def, show p + (m - 2 * p - 1) = m - p - 1 by omega, hk.right_clamped le_rfl]
      exact ht.2⟩
  let s₀ := S.min' ⟨numSpans p m, hS_mem⟩
  have hs₀_in : s₀ ∈ S := Finset.min'_mem S ⟨numSpans p m, hS_mem⟩
  have hs₀_lt : s₀ < numSpans p m + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hs₀_in).1
  have ht_hi : t < k (p + s₀) := (Finset.mem_filter.mp hs₀_in).2
  have hs₀_pos : 0 < s₀ := by
    by_contra h0; have hs0 : s₀ = 0 := by omega
    rw [hs0, Nat.add_zero, hk.left_clamped le_rfl] at ht_hi; linarith [ht.1]
  have hprev_not : s₀ - 1 ∉ S := fun hmem ↦
    Nat.not_lt_of_ge (Finset.min'_le S (s₀ - 1) hmem) (by omega)
  have hk_le : k (p + (s₀ - 1)) ≤ t := by
    rw [Finset.mem_filter, Finset.mem_range] at hprev_not; push Not at hprev_not
    exact hprev_not (by omega)
  refine ⟨⟨s₀ - 1, by omega⟩, lt_of_le_of_ne hk_le (hnot (s₀ - 1) (by omega)).symm, ?_⟩
  simpa [show p + (s₀ - 1) + 1 = p + s₀ by omega] using ht_hi

private lemma fnLvl_eq_zero_of_notMem_closedSupp {ℓ : ℕ} {i : H.LevelIndex ℓ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ H.closedSupp ℓ i) :
    H.fnLvl ℓ i x = 0 := by
  by_contra hne; apply hx; intro c
  have hc_ne : basis (H.knot ℓ c) p (i c).val (x c) ≠ 0 := fun h0 ↦ by
    rw [fnLvl_apply, Finset.prod_eq_zero (Finset.mem_univ c) h0] at hne; exact hne rfl
  have hmem := mem_Ico_of_basis_ne_zero (H.isSimpleOpenKnot_knot ℓ c).monotone hc_ne
  exact ⟨hmem.1, hmem.2.le⟩

private lemma exists_subbox_active_cell_avoiding_domain {d L p : ℕ}
    (H : HierarchicalSplineSpace d L p) (ℓFin : Fin (L + 1)) (i₀ : H.LevelIndex ℓFin.val)
    (hact : H.IsActiveBasis ℓFin i₀) :
    ∃ (e : H.LevelCellIndex ℓFin.val) (u₂ v₂ : Fin d → ℝ),
      (∀ c, H.knot ℓFin.val c (p + (e c).val) ≤ u₂ c ∧ u₂ c < v₂ c ∧
        v₂ c ≤ H.knot ℓFin.val c (p + (e c).val + 1)) ∧
      (openBox u₂ v₂).Nonempty ∧
      openBox u₂ v₂ ⊆ H.openSupp ℓFin.val i₀ \ H.domain (ℓFin.val + 1) ∧
      ∀ c, (e c).val ≤ (i₀ c).val ∧ (i₀ c).val ≤ (e c).val + p := by
  obtain ⟨_, hnot_sub⟩ := (H.isActiveBasis_iff_openSupp ℓFin i₀).mp hact
  obtain ⟨x₀, hx₀_supp, hx₀_not⟩ := Set.not_subset.mp hnot_sub
  have hV_open : IsOpen (H.openSupp ℓFin.val i₀ \ H.domain (ℓFin.val + 1)) :=
    (isOpen_openBox' _ _).sdiff (H.domain_closed (ℓFin.val + 1))
  obtain ⟨u₁, v₁, huv₁, hbox₁⟩ :=
    exists_openBox_subset_of_mem_isOpen hV_open ⟨hx₀_supp, hx₀_not⟩
  have hex_tc (c : Fin d) :
      ∃ t ∈ Set.Ioo (u₁ c) (v₁ c),
        ∀ s ≤ numSpans p (H.lastIndex ℓFin.val c), t ≠ H.knot ℓFin.val c (p + s) := by
    let K : Finset ℝ := (Finset.range (numSpans p (H.lastIndex ℓFin.val c) + 1)).image
      fun s ↦ H.knot ℓFin.val c (p + s)
    obtain ⟨t, ht_ioo, ht_not⟩ :=
      ((Set.Ioo_infinite ((huv₁ c).1.trans (huv₁ c).2)).sdiff K.finite_toSet).nonempty
    exact ⟨t, ht_ioo, fun s hs heq ↦ ht_not (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (by omega), heq.symm⟩))⟩
  choose t ht_ioo ht_not using hex_tc
  have ht_supp : (WithLp.toLp 2 t : EuclideanSpace ℝ (Fin d)) ∈ H.openSupp ℓFin.val i₀ :=
    (hbox₁ fun c ↦ ht_ioo c).1
  have hex_e (c : Fin d) := exists_span_of_mem_Ioo_notMem_knots (H.isSimpleOpenKnot_knot ℓFin.val c)
    (H.openSupp_subset_openBox ℓFin.val i₀ ht_supp c) (ht_not c)
  choose e he using hex_e
  let u₂ : Fin d → ℝ := fun c ↦ max (u₁ c) (H.knot ℓFin.val c (p + (e c).val))
  let v₂ : Fin d → ℝ := fun c ↦ min (v₁ c) (H.knot ℓFin.val c (p + (e c).val + 1))
  have huv₂ : ∀ c, H.knot ℓFin.val c (p + (e c).val) ≤ u₂ c ∧ u₂ c < v₂ c ∧
      v₂ c ≤ H.knot ℓFin.val c (p + (e c).val + 1) := fun c ↦
    ⟨le_max_right _ _,
     max_lt (lt_min ((ht_ioo c).1.trans (ht_ioo c).2) ((ht_ioo c).1.trans (he c).2))
       (lt_min ((he c).1.trans (ht_ioo c).2) ((he c).1.trans (he c).2)),
     min_le_right _ _⟩
  have hsub₂ : openBox u₂ v₂ ⊆ H.openSupp ℓFin.val i₀ \ H.domain (ℓFin.val + 1) := fun y hy ↦
    hbox₁ fun c ↦ ⟨(le_max_left _ _).trans_lt (hy c).1, (hy c).2.trans_le (min_le_left _ _)⟩
  have hi₀_local : ∀ c, (e c).val ≤ (i₀ c).val ∧ (i₀ c).val ≤ (e c).val + p := fun c ↦ by
    have hk_mono := (H.isSimpleOpenKnot_knot ℓFin.val c).monotone
    have h1 : p + (e c).val < (i₀ c).val + p + 1 := by
      by_contra hge; push Not at hge; linarith [hk_mono hge, (he c).1, (ht_supp c).2]
    have h2 : (i₀ c).val < p + (e c).val + 1 := by
      by_contra hge; push Not at hge; linarith [hk_mono hge, (he c).2, (ht_supp c).1]
    omega
  exact ⟨e, u₂, v₂, huv₂, openBox_nonempty fun c ↦ (huv₂ c).2.1, hsub₂, hi₀_local⟩

private lemma level_vanish_of_lower_zero {d L p : ℕ} (H : HierarchicalSplineSpace d L p)
    (cFull : H.BasisId → ℝ) (hzero_out : ∀ idx ∉ H.dofsHr, cFull idx = 0)
    (hsum_full : ∀ x ∈ openBox H.a H.b,
      ∑ idx ∈ H.dofsHr, cFull idx * H.hierBasisFun idx x = 0)
    (ℓFin : Fin (L + 1))
    (hlower : ∀ idx : H.BasisId, idx ∈ H.dofsHr → idx.1.val < ℓFin.val → cFull idx = 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx_ab : x ∈ openBox H.a H.b)
    (hx_not_dom : x ∉ H.domain (ℓFin.val + 1)) :
    ∑ j : H.LevelIndex ℓFin.val, cFull ⟨ℓFin, j⟩ * H.fnLvl ℓFin.val j x = 0 := by
  have h2 : (∑ idx ∈ H.dofsHr, cFull idx * H.hierBasisFun idx x) =
      ∑ ℓ : Fin (L + 1), ∑ j ∈ H.activeFnTids ℓ, cFull ⟨ℓ, j⟩ * H.fnLvl ℓ.val j x := by
    have hsig : H.dofsHr = Finset.univ.sigma H.activeFnTids := by ext ⟨ℓ, j⟩; simp
    rw [hsig, Finset.sum_sigma]
    rfl
  have h3 : (∑ ℓ : Fin (L + 1), ∑ j ∈ H.activeFnTids ℓ, cFull ⟨ℓ, j⟩ * H.fnLvl ℓ.val j x) =
      ∑ j ∈ H.activeFnTids ℓFin, cFull ⟨ℓFin, j⟩ * H.fnLvl ℓFin.val j x := by
    refine Finset.sum_eq_single ℓFin (fun ℓ' _ hne ↦ Finset.sum_eq_zero fun j hj ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ ℓFin) h)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · rw [hlower ⟨ℓ', j⟩ (H.mem_dofsHr.mpr hj) hlt, zero_mul]
    · have hact' := H.mem_activeFnTids.mp hj
      have hdom_sub : H.closedSupp ℓ'.val j ⊆ H.domain (ℓFin.val + 1) :=
        hact'.1.trans (H.domain_antitone (Nat.succ_le_of_lt hgt))
      have hx_not_cs : x ∉ H.closedSupp ℓ'.val j := fun hcs ↦ hx_not_dom (hdom_sub hcs)
      rw [fnLvl_eq_zero_of_notMem_closedSupp H hx_not_cs, mul_zero]
  have h4 : (∑ j ∈ H.activeFnTids ℓFin, cFull ⟨ℓFin, j⟩ * H.fnLvl ℓFin.val j x) =
      ∑ j : H.LevelIndex ℓFin.val, cFull ⟨ℓFin, j⟩ * H.fnLvl ℓFin.val j x :=
    Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ by
      rw [hzero_out ⟨ℓFin, j⟩ (by rwa [H.mem_dofsHr]), zero_mul]
  rw [← h4, ← h3, ← h2]
  exact hsum_full x hx_ab

private lemma level_coeff_eq_zero_of_vanish {d L p : ℕ} (H : HierarchicalSplineSpace d L p)
    (ℓFin : Fin (L + 1)) (i₀ : H.LevelIndex ℓFin.val) (hact : H.IsActiveBasis ℓFin i₀)
    (cLvl : H.LevelIndex ℓFin.val → ℝ)
    (hvan : ∀ x ∈ H.openSupp ℓFin.val i₀ \ H.domain (ℓFin.val + 1),
      ∑ j : H.LevelIndex ℓFin.val, cLvl j * H.fnLvl ℓFin.val j x = 0) :
    cLvl i₀ = 0 := by
  obtain ⟨e, u₂, v₂, huv₂, _, hsub₂, hi₀_local⟩ :=
    exists_subbox_active_cell_avoiding_domain H ℓFin i₀ hact
  let r₀ : LocalIndex (fun _ : Fin d ↦ p) :=
    fun c ↦ ⟨(i₀ c).val - (e c).val, by
      change (i₀ c).val - (e c).val < p + 1
      have := hi₀_local c; omega⟩
  have hli := Fintype.linearIndependent_iff.mp
    (linearIndependent_tensorBasisOn_subbox (H.isSimpleOpenKnot_knot ℓFin.val) e huv₂)
    (fun r ↦ cLvl fun c ↦ ⟨(e c).val + (r c).val,
      local_add_lt_numBasis (H.isSimpleOpenKnot_knot ℓFin.val) e r c⟩)
    (by
      ext ⟨x, hx⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hx_cell : x ∈ meshElement (H.knot ℓFin.val) (fun _ ↦ p)
          (H.lastIndex ℓFin.val) e :=
        fun c ↦ ⟨(huv₂ c).1.trans_lt (hx c).1, (hx c).2.trans_le (huv₂ c).2.2⟩
      change ∑ r : LocalIndex (fun _ : Fin d ↦ p),
          cLvl (fun c ↦ ⟨(e c).val + (r c).val,
            local_add_lt_numBasis (H.isSimpleOpenKnot_knot ℓFin.val) e r c⟩) *
            tensorBasisOn (H.knot ℓFin.val) (fun _ ↦ p)
              (fun c ↦ (e c).val + (r c).val) x = 0
      rw [← sum_tensor_eq_local_on_meshElement (H.isSimpleOpenKnot_knot ℓFin.val) e cLvl hx_cell]
      exact hvan x (hsub₂ hx)) r₀
  have hr₀_eq : (fun c ↦ (⟨(e c).val + (r₀ c).val,
      local_add_lt_numBasis (H.isSimpleOpenKnot_knot ℓFin.val) e r₀ c⟩ :
      Fin (numBasis p (H.lastIndex ℓFin.val c)))) = i₀ := by
    ext c; dsimp [r₀]; have := hi₀_local c; omega
  exact hr₀_eq ▸ hli

/-- **Kraft's Linear Independence Theorem** on the ambient open box `openBox H.a H.b` for arbitrary
  nested closed subdomain hierarchies. -/
theorem linearIndependent_hierBasisFun_openBox :
    LinearIndependent ℝ
      (fun (idx : H.dofsHr) (x : openBox H.a H.b) ↦ H.hierBasisFun idx.1 x.1) := by
  rw [Fintype.linearIndependent_iff]
  intro coeff hsum
  let cFull : H.BasisId → ℝ := fun idx ↦ if h : idx ∈ H.dofsHr then coeff ⟨idx, h⟩ else 0
  have hzero_out : ∀ idx ∉ H.dofsHr, cFull idx = 0 := fun idx hnot ↦ by
    dsimp [cFull]; rw [dite_eq_right hnot]
  have hsum_full : ∀ x ∈ openBox H.a H.b,
      ∑ idx ∈ H.dofsHr, cFull idx * H.hierBasisFun idx x = 0 := by
    intro x hx_ab
    have hx_tot := congr_fun hsum ⟨x, hx_ab⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx_tot
    rw [← hx_tot, Finset.univ_eq_attach, ← Finset.sum_attach H.dofsHr
      fun idx ↦ cFull idx * H.hierBasisFun idx x]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    change (if h : idx.1 ∈ H.dofsHr then coeff ⟨idx.1, h⟩ else 0) * H.hierBasisFun idx.1 x =
      coeff idx * H.hierBasisFun idx.1 x
    rw [dite_eq_left idx.2]
  have hmain : ∀ ℓ₀ : ℕ, ∀ idx : H.BasisId, idx ∈ H.dofsHr → idx.1.val = ℓ₀ →
      cFull idx = 0 := by
    intro ℓ₀
    induction ℓ₀ using Nat.strong_induction_on with
    | ind ℓ₀ ih =>
      intro idx hidx hℓ_eq
      have hact : H.IsActiveBasis idx.1 idx.2 := H.mem_activeFnTids.mp (H.mem_dofsHr.mp hidx)
      have hvan : ∀ x ∈ H.openSupp idx.1.val idx.2 \ H.domain (idx.1.val + 1),
          ∑ j : H.LevelIndex idx.1.val, cFull ⟨idx.1, j⟩ * H.fnLvl idx.1.val j x = 0 := by
        intro x ⟨hx_supp, hx_not_dom⟩
        exact level_vanish_of_lower_zero H cFull hzero_out hsum_full idx.1
          (fun idx' hidx' hlt' ↦ by
            have hlt'' : idx'.1.val < ℓ₀ := hℓ_eq ▸ hlt'
            exact ih idx'.1.val hlt'' idx' hidx' rfl)
          (H.openSupp_subset_openBox idx.1.val idx.2 hx_supp) hx_not_dom
      exact level_coeff_eq_zero_of_vanish H idx.1 idx.2 hact (fun j ↦ cFull ⟨idx.1, j⟩) hvan
  rintro ⟨idx, hi₀⟩
  have hc := hmain idx.1.val idx hi₀ rfl
  change (if h : idx ∈ H.dofsHr then coeff ⟨idx, h⟩ else 0) = 0 at hc
  rwa [dite_eq_left hi₀] at hc

/-- **Kraft's Linear Independence Theorem** on `EuclideanSpace ℝ (Fin d)`. -/
theorem linearIndependent_hierBasisFun :
    LinearIndependent ℝ (fun idx : H.dofsHr ↦ H.hierBasisFun idx.1) := by
  rw [Fintype.linearIndependent_iff]
  intro coeff hsum
  exact Fintype.linearIndependent_iff.mp H.linearIndependent_hierBasisFun_openBox coeff (by
    ext ⟨x, _⟩
    have hx := congr_fun hsum x
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hx)

/-- Injectivity of `H.hierBasisFun` on active hierarchical identifiers `H.dofsHr`. -/
theorem injOn_hierBasisFun_dofsHr : Set.InjOn H.hierBasisFun ↑H.dofsHr := by
  intro idx₁ h₁ idx₂ h₂ heq
  exact congrArg Subtype.val
    (H.linearIndependent_hierBasisFun.injective (a₁ := ⟨idx₁, h₁⟩) (a₂ := ⟨idx₂, h₂⟩) heq)

/-- Cardinality of the active hierarchical basis function set equals `H.ndofsHr`. -/
theorem card_image_hierBasisFun_eq_ndofsHr [DecidableEq (EuclideanSpace ℝ (Fin d) → ℝ)] :
    (H.dofsHr.image H.hierBasisFun).card = H.ndofsHr :=
  Finset.card_image_of_injOn H.injOn_hierBasisFun_dofsHr

/-- **Active-cell coverage**: every nonempty open subset `U ⊆ openBox H.a H.b` intersects at least
  one active hierarchical open cell `H.openCell ℓ.val e` (`e ∈ H.activeCells ℓ`). -/
theorem exists_activeCell_inter_nonempty {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hU_sub : U ⊆ openBox H.a H.b) :
    ∃ (ℓ : Fin (L + 1)) (e : H.LevelCellIndex ℓ.val),
      e ∈ H.activeCells ℓ ∧ (U ∩ H.openCell ℓ.val e).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hU_ne
  obtain ⟨u₁, v₁, huv₁, hbox₁⟩ := exists_openBox_subset_of_mem_isOpen hU_open hx₀
  have hex_t (c : Fin d) :
      ∃ t ∈ Set.Ioo (u₁ c) (v₁ c),
        ∀ ℓ ≤ L, ∀ s ≤ numSpans p (H.lastIndex ℓ c), t ≠ H.knot ℓ c (p + s) := by
    let K : Finset ℝ := (Finset.range (L + 1)).biUnion fun ℓ ↦
      (Finset.range (numSpans p (H.lastIndex ℓ c) + 1)).image fun s ↦ H.knot ℓ c (p + s)
    obtain ⟨t, ht_ioo, ht_not⟩ :=
      ((Set.Ioo_infinite ((huv₁ c).1.trans (huv₁ c).2)).sdiff K.finite_toSet).nonempty
    exact ⟨t, ht_ioo, fun ℓ hℓ s hs heq ↦ ht_not (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨ℓ, Finset.mem_range.mpr (by omega),
        Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (by omega), heq.symm⟩⟩))⟩
  choose t ht_ioo ht_not using hex_t
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 t
  have hx_U : x ∈ U := hbox₁ fun c ↦ ht_ioo c
  have hex_cell (ℓ : Fin (L + 1)) : ∃ e : H.LevelCellIndex ℓ.val, x ∈ H.openCell ℓ.val e := by
    have hc (c : Fin d) := exists_span_of_mem_Ioo_notMem_knots (H.isSimpleOpenKnot_knot ℓ.val c)
      (hU_sub hx_U c) (ht_not c ℓ.val (Nat.lt_succ_iff.mp ℓ.isLt))
    choose e he using hc; exact ⟨e, he⟩
  choose e he_mem using hex_cell
  have hnest : ∀ (ℓ : ℕ) (hℓ : ℓ < L),
      H.closedCell (ℓ + 1) (e ⟨ℓ + 1, by omega⟩) ⊆ H.closedCell ℓ (e ⟨ℓ, by omega⟩) := by
    intro ℓ hℓ y hy c
    have hm₀ := (H.is_simple_open c).two_mul_le
    let e_hi := (e ⟨ℓ + 1, by omega⟩ c).val
    have he_hi_lt : e_hi < numSpans p (dyadicLastIndex p (H.m₀ c) (ℓ + 1)) :=
      (e ⟨ℓ + 1, by omega⟩ c).isLt
    have hdiv_lt : e_hi / 2 < numSpans p (H.lastIndex ℓ c) := by
      have hS := numSpans_dyadicLastIndex hm₀ (ℓ + 1)
      have hS0 := numSpans_dyadicLastIndex hm₀ ℓ
      rw [pow_succ', Nat.mul_assoc, ← hS0] at hS; rw [H.lastIndex_def]; omega
    have hspan_sub := dyadicKnot_span_subset_div_two (k := H.k₀ c) hm₀ he_hi_lt
    have hx_in_div := hspan_sub ⟨(he_mem ⟨ℓ + 1, by omega⟩ c).1.le,
      (he_mem ⟨ℓ + 1, by omega⟩ c).2.le⟩
    have hx_ioo_div : x c ∈ Set.Ioo (H.knot ℓ c (p + e_hi / 2))
        (H.knot ℓ c (p + e_hi / 2 + 1)) :=
      ⟨lt_of_le_of_ne hx_in_div.1 (ht_not c ℓ hℓ.le (e_hi / 2) hdiv_lt.le).symm,
       lt_of_le_of_ne hx_in_div.2 (ht_not c ℓ hℓ.le (e_hi / 2 + 1) hdiv_lt)⟩
    have hx_ioo_lo := he_mem ⟨ℓ, by omega⟩ c
    have heq_idx : (e ⟨ℓ, by omega⟩ c).val = e_hi / 2 := by
      have hmono := (H.isSimpleOpenKnot_knot ℓ c).monotone
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hmono (by omega : p + (e ⟨ℓ, by omega⟩ c).val + 1 ≤ p + e_hi / 2),
          hx_ioo_lo.2, hx_ioo_div.1]
      · linarith [hmono (by omega : p + e_hi / 2 + 1 ≤ p + (e ⟨ℓ, by omega⟩ c).val),
          hx_ioo_div.2, hx_ioo_lo.1]
    change H.knot ℓ c (p + (e ⟨ℓ, by omega⟩ c).val) ≤ y c ∧
      y c ≤ H.knot ℓ c (p + (e ⟨ℓ, by omega⟩ c).val + 1)
    rw [heq_idx]; exact hspan_sub (hy c)
  classical
  let Sok : Finset (Fin (L + 1)) :=
    Finset.univ.filter fun ℓ ↦ H.closedCell ℓ.val (e ℓ) ⊆ H.domain ℓ.val
  have h0_mem : (0 : Fin (L + 1)) ∈ Sok := Finset.mem_filter.mpr
    ⟨Finset.mem_univ 0, H.domain_zero ▸ H.closedCell_subset_closedBox 0 (e 0)⟩
  let ℓStar := Sok.max' ⟨0, h0_mem⟩
  have hStar_in : H.closedCell ℓStar.val (e ℓStar) ⊆ H.domain ℓStar.val :=
    (Finset.mem_filter.mp (Finset.max'_mem Sok ⟨0, h0_mem⟩)).2
  have hStar_not : ¬ H.closedCell ℓStar.val (e ℓStar) ⊆ H.domain (ℓStar.val + 1) := by
    intro hsub_next
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ℓStar.isLt) with htop | hlt
    · have hx_dom : x ∈ H.domain (ℓStar.val + 1) :=
        hsub_next fun c ↦ ⟨(he_mem ℓStar c).1.le, (he_mem ℓStar c).2.le⟩
      rw [htop, H.domain_top] at hx_dom; exact hx_dom
    · let ℓNext : Fin (L + 1) := ⟨ℓStar.val + 1, by omega⟩
      have hle := Finset.le_max' Sok ℓNext (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hnest ℓStar.val hlt).trans hsub_next⟩)
      rw [Fin.le_def] at hle; dsimp [ℓNext] at hle; omega
  exact ⟨ℓStar, e ℓStar, H.mem_activeCells.mpr ⟨hStar_in, hStar_not⟩, x, hx_U, he_mem ℓStar⟩

/-- Equivalence between open-support intersection `(H.openCell ℓ_Q e ∩ H.openSupp idx.1.val
  idx.2).Nonempty` and nonvanishing `∃ x ∈ H.openCell ℓ_Q e, H.hierBasisFun idx x ≠ 0` when
  `1 ≤ p`. -/
theorem openCell_inter_openSupp_nonempty_iff (hp : 1 ≤ p) (ℓ_Q : ℕ)
    (e : H.LevelCellIndex ℓ_Q) (idx : H.BasisId) :
    (H.openCell ℓ_Q e ∩ H.openSupp idx.1.val idx.2).Nonempty ↔
      ∃ x ∈ H.openCell ℓ_Q e, H.hierBasisFun idx x ≠ 0 := by
  constructor
  · rintro ⟨x, hx_cell, hx_supp⟩
    refine ⟨x, hx_cell, ?_⟩
    rw [hierBasisFun_apply, fnLvl_apply]
    exact (Finset.prod_pos fun c _ ↦ basis_pos_on_Ioo_of_monotone
      (H.isSimpleOpenKnot_knot idx.1.val c).monotone (hx_supp c)).ne'
  · rintro ⟨x, hx_cell, hne⟩
    have hpos : 0 < H.hierBasisFun idx x :=
      (H.hierBasisFun_nonneg idx x).eq_or_lt.resolve_left hne.symm
    have hx_ab := H.openCell_subset_openBox ℓ_Q e hx_cell
    have hmem := (tensorBasisOn_pos_iff (H.isSimpleOpenKnot_knot idx.1.val)
      (fun _ ↦ hp) idx.2 hx_ab).mp hpos
    exact ⟨x, hx_cell, hmem⟩

/-- Class-`r` mesh admissibility predicate (`Buffa–Giannelli 2016`): on every active hierarchical
  mesh cell `(ℓ_Q, e)`, all Kraft-active hierarchical B-splines whose open supports intersect
  `H.openCell ℓ_Q e` belong to a window `[s, s + r)` of at most `r` consecutive levels. -/
@[expose] def IsAdmissibleOfClass (r : ℕ) : Prop :=
  ∀ (ℓ_Q : Fin (L + 1)) (e : H.LevelCellIndex ℓ_Q.val),
    e ∈ H.activeCells ℓ_Q →
      ∃ s : ℕ, ∀ idx ∈ H.dofsHr,
        (H.openCell ℓ_Q.val e ∩ H.openSupp idx.1.val idx.2).Nonempty →
          s ≤ idx.1.val ∧ idx.1.val < s + r

theorem isAdmissibleOfClass_def (r : ℕ) :
    H.IsAdmissibleOfClass r ↔
      ∀ (ℓ_Q : Fin (L + 1)) (e : H.LevelCellIndex ℓ_Q.val),
        e ∈ H.activeCells ℓ_Q →
          ∃ s : ℕ, ∀ idx ∈ H.dofsHr,
            (H.openCell ℓ_Q.val e ∩ H.openSupp idx.1.val idx.2).Nonempty →
              s ≤ idx.1.val ∧ idx.1.val < s + r := Iff.rfl

@[grind =] theorem isAdmissibleOfClass_iff (r : ℕ) :
    H.IsAdmissibleOfClass r ↔
      ∀ (ℓ_Q : Fin (L + 1)) (e : H.LevelCellIndex ℓ_Q.val),
        e ∈ H.activeCells ℓ_Q →
          ∃ s : ℕ, ∀ idx ∈ H.dofsHr,
            (H.openCell ℓ_Q.val e ∩ H.openSupp idx.1.val idx.2).Nonempty →
              s ≤ idx.1.val ∧ idx.1.val < s + r := Iff.rfl

/-- **Level-interaction bound on class-`r` admissible meshes**: any two Kraft-active hierarchical
  B-splines whose open supports intersect have levels differing by at most `r - 1`. -/
theorem dist_level_le_of_isAdmissibleOfClass {r : ℕ} (hadm : H.IsAdmissibleOfClass r)
    (hr : 1 ≤ r) {idx₁ idx₂ : H.BasisId} (h₁ : idx₁ ∈ H.dofsHr) (h₂ : idx₂ ∈ H.dofsHr)
    (hinter : (H.openSupp idx₁.1.val idx₁.2 ∩ H.openSupp idx₂.1.val idx₂.2).Nonempty) :
    idx₁.1.val ≤ idx₂.1.val + (r - 1) ∧ idx₂.1.val ≤ idx₁.1.val + (r - 1) := by
  have hopen : IsOpen (H.openSupp idx₁.1.val idx₁.2 ∩ H.openSupp idx₂.1.val idx₂.2) :=
    (isOpen_openBox' _ _).inter (isOpen_openBox' _ _)
  have hsub : H.openSupp idx₁.1.val idx₁.2 ∩ H.openSupp idx₂.1.val idx₂.2 ⊆ openBox H.a H.b :=
    Set.inter_subset_left.trans (H.openSupp_subset_openBox idx₁.1.val idx₁.2)
  obtain ⟨ℓ_Q, e, he_act, x, ⟨hx₁, hx₂⟩, hx_cell⟩ :=
    H.exists_activeCell_inter_nonempty hopen hinter hsub
  obtain ⟨s, hs⟩ := hadm ℓ_Q e he_act
  have hb₁ := hs idx₁ h₁ ⟨x, hx_cell, hx₁⟩
  have hb₂ := hs idx₂ h₂ ⟨x, hx_cell, hx₂⟩
  omega

end HierarchicalSplineSpace

/-! ### 4. Multilevel `wqNodes1D` Active Quadrature Bounds and Two-Level Admissible Witness -/

section MultilevelWQBounds

variable {k : ℕ → ℝ} {p m : ℕ} {a b : ℝ}

private lemma dyadic_wqNodes1D_span_reduction (hk : IsSimpleOpenKnot k p m a b) {ℓ n i : ℕ}
    (hℓn : ℓ ≤ n) (hi : i < numBasis p (dyadicLastIndex p m ℓ)) :
    let d := n - ℓ
    let cL := i - p
    let cR := min (numSpans p (dyadicLastIndex p m ℓ)) (i + 1)
    let e₀ := 2 ^ d * cL
    let E := 2 ^ d * (cR - cL)
    (activeNodeIndices (wqNodes1D (dyadicKnot' k p m n) p (dyadicLastIndex p m n))
        (dyadicKnot' k p m ℓ) p i).card =
      ((wqNodeFinset1D (dyadicKnot' k p m n) p (dyadicLastIndex p m n)).filter
        (· ∈ Set.Ioo (dyadicKnot' k p m n (p + e₀)) (dyadicKnot' k p m n (p + e₀ + E)))).card ∧
      E ≤ 2 ^ d * (p + 1) ∧ cL ≤ cR ∧ cR ≤ numSpans p (dyadicLastIndex p m ℓ) ∧
      numSpans p (dyadicLastIndex p m n) = 2 ^ d * numSpans p (dyadicLastIndex p m ℓ) := by
  intro d cL cR e₀ E
  have hkℓ := isSimpleOpenKnot_dyadicKnot' hk ℓ; have hmℓ := hkℓ.two_mul_le
  have hi' : i < dyadicLastIndex p m ℓ - p - 1 := by rwa [numBasis_def] at hi
  have hcL_le_cR : cL ≤ cR := by dsimp [cL, cR]; rw [numSpans_def]; omega
  have hcR_le : cR ≤ numSpans p (dyadicLastIndex p m ℓ) := min_le_left _ _
  have hcL_le : cL ≤ numSpans p (dyadicLastIndex p m ℓ) := hcL_le_cR.trans hcR_le
  have hc_diff : cR - cL ≤ p + 1 := by dsimp [cL, cR]; omega
  have hS_rel : numSpans p (dyadicLastIndex p m n) =
      2 ^ d * numSpans p (dyadicLastIndex p m ℓ) := by
    rw [show n = ℓ + d by omega, ← dyadicLastIndex_add]; exact numSpans_dyadicLastIndex hmℓ d
  have hki_L : dyadicKnot' k p m ℓ i = dyadicKnot' k p m n (p + e₀) := by
    have hcl : dyadicKnot' k p m ℓ i = dyadicKnot' k p m ℓ (p + cL) := by
      rcases le_or_gt i p with hip | hip
      · dsimp [cL]
        rw [Nat.sub_eq_zero_of_le hip, Nat.add_zero, hkℓ.left_clamped hip, hkℓ.left_clamped le_rfl]
      · dsimp [cL]; congr 1; omega
    rw [hcl, show n = ℓ + d by omega, ← dyadicKnot_add, dyadicKnot_mul_two_pow hmℓ hcL_le d]
  have hki_R : dyadicKnot' k p m ℓ (i + p + 1) = dyadicKnot' k p m n (p + e₀ + E) := by
    have hcr : dyadicKnot' k p m ℓ (i + p + 1) = dyadicKnot' k p m ℓ (p + cR) := by
      dsimp [cR]
      rcases le_or_gt (numSpans p (dyadicLastIndex p m ℓ)) (i + 1) with htop | htop
      · rw [min_eq_left htop, numSpans_def,
          show p + (dyadicLastIndex p m ℓ - 2 * p - 1) = dyadicLastIndex p m ℓ - p - 1 by omega,
          hkℓ.right_clamped (by rw [numSpans_def] at htop; omega), hkℓ.right_clamped le_rfl]
      · rw [min_eq_right htop.le]; congr 1; omega
    have hsum_e : p + e₀ + E = p + 2 ^ d * cR := by
      dsimp [e₀, E]; have : 2 ^ d * cL + 2 ^ d * (cR - cL) = 2 ^ d * cR := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hcL_le_cR]
      omega
    rw [hcr, hsum_e, show n = ℓ + d by omega, ← dyadicKnot_add,
      dyadicKnot_mul_two_pow hmℓ hcR_le d]
  refine ⟨?_, Nat.mul_le_mul_left (2 ^ d) hc_diff, hcL_le_cR, hcR_le, hS_rel⟩
  rw [← hki_L, ← hki_R]
  let W := wqNodeFinset1D (dyadicKnot' k p m n) p (dyadicLastIndex p m n)
  refine Finset.card_bij (fun q _ ↦ wqNodes1D (dyadicKnot' k p m n) p (dyadicLastIndex p m n) q)
    (fun q hq ↦
      Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem W rfl q, mem_activeNodeIndices.mp hq⟩)
    (fun _ _ _ _ h ↦ (W.orderEmbOfFin rfl).injective h) fun x hx ↦ ?_
  obtain ⟨hx_wq, hx_ioo⟩ := Finset.mem_filter.mp hx
  have hx_range : x ∈ Set.range (W.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hx_wq
  obtain ⟨q, rfl⟩ := hx_range; exact ⟨q, mem_activeNodeIndices.mpr hx_ioo, rfl⟩

/-- **Interior multilevel `wqNodes1D` bound**: a strictly interior level-`ℓ` B-spline (`p < i` and
  `i + p + 1 < dyadicLastIndex p m ℓ - p - 1`) contains at most `2 ^ (n - ℓ + 1) * (p + 1)` active
  level-`n` `wqNodes1D` quadrature nodes (`ℓ ≤ n`). -/
theorem card_activeNodeIndices_dyadic_wqNodes1D_interior_le
    (hk : IsSimpleOpenKnot k p m a b) {ℓ n i : ℕ} (hℓn : ℓ ≤ n)
    (hlo : p < i) (hhi : i + p + 1 < dyadicLastIndex p m ℓ - p - 1) :
    (activeNodeIndices (wqNodes1D (dyadicKnot' k p m n) p (dyadicLastIndex p m n))
      (dyadicKnot' k p m ℓ) p i).card ≤ 2 ^ (n - ℓ + 1) * (p + 1) := by
  have hi : i < numBasis p (dyadicLastIndex p m ℓ) := by rw [numBasis_def]; omega
  obtain ⟨hcard, hE_le, _, _, hS_rel⟩ := dyadic_wqNodes1D_span_reduction hk hℓn hi
  have hpow_pos : 1 ≤ 2 ^ (n - ℓ) := Nat.one_le_pow (n - ℓ) 2 (by decide)
  have he₀_pos : 0 < 2 ^ (n - ℓ) * (i - p) := Nat.mul_pos hpow_pos (by omega)
  have hi_lt_S : i + 1 < numSpans p (dyadicLastIndex p m ℓ) := by rw [numSpans_def]; omega
  have htop_lt : 2 ^ (n - ℓ) * (i - p) +
      2 ^ (n - ℓ) * (min (numSpans p (dyadicLastIndex p m ℓ)) (i + 1) - (i - p)) <
      numSpans p (dyadicLastIndex p m n) := by
    rw [min_eq_right hi_lt_S.le, ← Nat.mul_add, Nat.add_sub_of_le (by omega : i - p ≤ i + 1),
      hS_rel]
    exact Nat.mul_lt_mul_of_pos_left hi_lt_S hpow_pos
  rw [hcard]
  have hbound := card_filter_wqNodeFinset1D_Ioo_interior_le (isSimpleOpenKnot_dyadicKnot' hk n)
    he₀_pos htop_lt
  have hpow_succ : 2 ^ (n - ℓ + 1) * (p + 1) = 2 * (2 ^ (n - ℓ) * (p + 1)) := by
    rw [pow_succ']; ring
  omega

/-- **Single-boundary multilevel `wqNodes1D` bound**: a level-`ℓ` B-spline avoiding at least one
  clamped boundary (`p < i ∨ i + p + 1 < dyadicLastIndex p m ℓ - p - 1`) contains at most
  `(2 ^ (n - ℓ + 1) + 1) * (p + 1)` active level-`n` `wqNodes1D` quadrature nodes (`ℓ ≤ n`). -/
theorem card_activeNodeIndices_dyadic_wqNodes1D_single_boundary_le
    (hk : IsSimpleOpenKnot k p m a b) {ℓ n i : ℕ} (hℓn : ℓ ≤ n)
    (hi : i < numBasis p (dyadicLastIndex p m ℓ))
    (hbd : p < i ∨ i + p + 1 < dyadicLastIndex p m ℓ - p - 1) :
    (activeNodeIndices (wqNodes1D (dyadicKnot' k p m n) p (dyadicLastIndex p m n))
      (dyadicKnot' k p m ℓ) p i).card ≤ (2 ^ (n - ℓ + 1) + 1) * (p + 1) := by
  obtain ⟨hcard, hE_le, _, _, hS_rel⟩ := dyadic_wqNodes1D_span_reduction hk hℓn hi
  have hkn := isSimpleOpenKnot_dyadicKnot' hk n
  have hpow_pos : 1 ≤ 2 ^ (n - ℓ) := Nat.one_le_pow (n - ℓ) 2 (by decide)
  have hbd' : 0 < 2 ^ (n - ℓ) * (i - p) ∨
      2 ^ (n - ℓ) * (i - p) +
        2 ^ (n - ℓ) * (min (numSpans p (dyadicLastIndex p m ℓ)) (i + 1) - (i - p)) <
        numSpans p (dyadicLastIndex p m n) := by
    rcases hbd with hlo | hhi
    · exact Or.inl (Nat.mul_pos hpow_pos (by omega))
    · right
      have hi_lt_S : i + 1 < numSpans p (dyadicLastIndex p m ℓ) := by rw [numSpans_def]; omega
      rw [min_eq_right hi_lt_S.le, ← Nat.mul_add, Nat.add_sub_of_le (by omega : i - p ≤ i + 1),
        hS_rel]
      exact Nat.mul_lt_mul_of_pos_left hi_lt_S hpow_pos
  rw [hcard]
  have hbound := card_filter_wqNodeFinset1D_Ioo_single_boundary_le hkn hbd'
  have hpow_succ : (2 ^ (n - ℓ + 1) + 1) * (p + 1) = 2 * (2 ^ (n - ℓ) * (p + 1)) + (p + 1) := by
    rw [pow_succ']; ring
  omega

/-- **Unrestricted multilevel `wqNodes1D` bound**: every active level-`ℓ` B-spline (`i < numBasis p
  (dyadicLastIndex p m ℓ)`) contains at most `(2 ^ (n - ℓ + 1) + 2) * (p + 1)` active level-`n`
  `wqNodes1D` quadrature nodes (`ℓ ≤ n`). -/
theorem card_activeNodeIndices_dyadic_wqNodes1D_le
    (hk : IsSimpleOpenKnot k p m a b) {ℓ n i : ℕ} (hℓn : ℓ ≤ n)
    (hi : i < numBasis p (dyadicLastIndex p m ℓ)) :
    (activeNodeIndices (wqNodes1D (dyadicKnot' k p m n) p (dyadicLastIndex p m n))
      (dyadicKnot' k p m ℓ) p i).card ≤ (2 ^ (n - ℓ + 1) + 2) * (p + 1) := by
  obtain ⟨hcard, hE_le, _⟩ := dyadic_wqNodes1D_span_reduction hk hℓn hi
  rw [hcard]
  have hbound := card_filter_wqNodeFinset1D_Ioo_le (isSimpleOpenKnot_dyadicKnot' hk n)
    (2 ^ (n - ℓ) * (i - p))
    (2 ^ (n - ℓ) * (min (numSpans p (dyadicLastIndex p m ℓ)) (i + 1) - (i - p)))
  have hpow_succ : (2 ^ (n - ℓ + 1) + 2) * (p + 1) =
      2 * (2 ^ (n - ℓ) * (p + 1)) + 2 * (p + 1) := by rw [pow_succ']; ring
  omega

end MultilevelWQBounds

/-- Concrete non-degenerate two-level (`d = 2, L = 1, p = 2, r = 2`) bivariate quadratic
  `HierarchicalSplineSpace 2 1 2` on `[0, 1]^2` with refined lower-left quadrant `[0, 1 / 2]^2`,
  satisfying class-`2` admissibility and possessing active hierarchical B-splines at both level `0`
  and level `1`. -/
private theorem exists_twoLevel_admissible_hierarchicalSplineSpace_witness :
    ∃ H : HierarchicalSplineSpace 2 1 2,
      H.IsAdmissibleOfClass 2 ∧
      0 < H.ndofsHrLvl 0 ∧
      0 < H.ndofsHrLvl 1 ∧
      LinearIndependent ℝ (fun idx : H.dofsHr ↦ H.hierBasisFun idx.1) := by
  obtain ⟨hk0, _, _, hk1_3, _, _, _, _, _, _⟩ := exists_quadratic_dyadic_refinement_witness
  let dom : ℕ → Set (EuclideanSpace ℝ (Fin 2))
    | 0 => closedBox (fun _ ↦ 0) (fun _ ↦ 1)
    | 1 => closedBox (fun _ ↦ 0) (fun _ ↦ 1 / 2)
    | _ + 2 => ∅
  have hdom_anti : Antitone dom := fun i j hij ↦ by
    match i, j with
    | 0, 0 => exact Set.Subset.rfl
    | 0, 1 => exact fun x hx c ↦ ⟨(hx c).1, (hx c).2.trans (by norm_num)⟩
    | 0, _ + 2 => exact Set.empty_subset _
    | 1, 0 => omega
    | 1, 1 => exact Set.Subset.rfl
    | 1, _ + 2 => exact Set.empty_subset _
    | _ + 2, 0 | _ + 2, 1 => omega
    | _ + 2, _ + 2 => exact Set.Subset.rfl
  have hdom_closed : ∀ ℓ, IsClosed (dom ℓ)
    | 0 | 1 => isClosed_closedBox' _ _
    | _ + 2 => isClosed_empty
  let H : HierarchicalSplineSpace 2 1 2 :=
    { a := fun _ ↦ 0, b := fun _ ↦ 1, k₀ := fun _ ↦ clampedUniformKnot 3 2 0 1, m₀ := fun _ ↦ 7,
      is_simple_open := fun _ ↦ hk0, domain := dom, domain_zero := rfl,
      domain_antitone := hdom_anti, domain_closed := hdom_closed, domain_top := rfl }
  have hadm : H.IsAdmissibleOfClass 2 :=
    fun _ _ _ ↦ ⟨0, fun idx _ _ ↦ ⟨Nat.zero_le _, idx.1.isLt⟩⟩
  let i0 : H.LevelIndex 0 := fun _ ↦ ⟨3, by change 3 < numBasis 2 7; rw [numBasis_def]; decide⟩
  have hi0_act : i0 ∈ H.activeFnTids 0 := by
    rw [H.mem_activeFnTids, H.isActiveBasis_def]
    refine ⟨fun x hx c ↦ ?_, fun hsub ↦ ?_⟩
    · have hc := hx c
      exact ⟨((H.isSimpleOpenKnot_knot 0 c).mem_Icc 3).1.trans hc.1,
        hc.2.trans ((H.isSimpleOpenKnot_knot 0 c).mem_Icc 6).2⟩
    · let pt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (3 / 4 : ℝ)
      have hpt_in : pt ∈ H.closedSupp 0 i0 := fun c ↦ by
        have hk3 : H.knot 0 c 3 = 1 / 2 := by
          change clampedUniformKnot 3 2 0 1 3 = 1 / 2; norm_num [clampedUniformKnot_def]
        have hk6 : H.knot 0 c 6 = 1 :=
          clampedUniformKnot_of_ge (n := 3) (p := 2) (by decide) 0 1 (j := 6) (by decide)
        change H.knot 0 c 3 ≤ (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) ≤ H.knot 0 c 6; rw [hk3, hk6]; norm_num
      have hpt_dom1 := hsub hpt_in 0
      change (0 : ℝ) ≤ 3 / 4 ∧ (3 / 4 : ℝ) ≤ 1 / 2 at hpt_dom1; norm_num at hpt_dom1
  let i1 : H.LevelIndex 1 := fun _ ↦ ⟨0, by
    change 0 < numBasis 2 (dyadicLastIndex 2 7 1)
    rw [numBasis_def, dyadicLastIndex_succ, dyadicLastIndex_zero, numSpans_def]; decide⟩
  have hi1_act : i1 ∈ H.activeFnTids 1 := by
    rw [H.mem_activeFnTids, H.isActiveBasis_def]
    refine ⟨fun x hx c ↦ ?_, fun hsub ↦ ?_⟩
    · have hc : H.knot 1 c 0 ≤ x c ∧ x c ≤ H.knot 1 c 3 := hx c
      have hk1_0 : H.knot 1 c 0 = 0 := (H.isSimpleOpenKnot_knot 1 c).left_clamped (by decide)
      have hk1_3' : H.knot 1 c 3 = 1 / 4 := hk1_3
      exact ⟨hk1_0 ▸ hc.1, hc.2.trans (by linarith [hk1_3'])⟩
    · let pt0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (0 : ℝ)
      have hpt0_in : pt0 ∈ H.closedSupp 1 i1 := fun c ↦ by
        have hk1_0 : H.knot 1 c 0 = 0 := (H.isSimpleOpenKnot_knot 1 c).left_clamped (by decide)
        have hk1_3' : H.knot 1 c 3 = 1 / 4 := hk1_3
        change H.knot 1 c 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ H.knot 1 c 3; rw [hk1_0, hk1_3']; norm_num
      exact hsub hpt0_in
  exact ⟨H, hadm, Finset.card_pos.mpr ⟨i0, hi0_act⟩, Finset.card_pos.mpr ⟨i1, hi1_act⟩,
    H.linearIndependent_hierBasisFun⟩

end PaperLib.BSpline
