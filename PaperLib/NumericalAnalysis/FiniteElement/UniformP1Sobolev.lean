module

public import PaperLib.NumericalAnalysis.FiniteElement.UniformTriangulation
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convex.Lipschitz
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Conforming `P₁` Lagrange Finite Elements in `H¹((0, 1)²)` on Uniform Triangulations

Bridges the conforming `P₁` Lagrange finite element spaces
`lagrangeFESubmodule unitSquareOpen (uniformTriCells N hN) 1` on uniform `N × N` structured
triangulations of `(0, 1)² ⊂ Vec2 = EuclideanSpace ℝ (Fin 2)` genuinely into
`TauCeti.W1p volume unitSquareOpens 2` (`H¹((0, 1)²)`).

## Main declarations

* Unit-square `Opens Vec2` & measure properties: `unitSquareOpens`, `coe_unitSquareOpens`,
  `mem_unitSquareOpens_iff`, `volume_unitSquareOpen_lt_top`, `volume_unitSquareOpen_pos`,
  `instIsFiniteMeasureRestrictUnitSquareOpens`, `convex_unitSquareClosed`,
  `convex_unitSquareOpen`, `gridPoint_mem_unitSquareClosed`.
* Affine structure & weak gradient: `mem_polyFunSubmodule_one_iff_affine`,
  `contDiff_of_mem_polyFunSubmodule_one`, `hasFDerivAt_const_of_mem_polyFunSubmodule_one`,
  `uniformTriOpenUnion`, `isOpen_uniformTriOpenUnion`, `uniformTriOpenUnion_subset_unitSquareOpen`,
  `volume_unitSquareOpen_sdiff_uniformTriOpenUnion`, `p1WeakGrad`,
  `p1WeakGrad_eq_on_interior_lowerTri`, `p1WeakGrad_eq_on_interior_upperTri`,
  `hasWeakFDerivOn_p1WeakGrad`.
* Genuine `H¹((0, 1)²)` embedding: `p1ToW1pL`, `value_p1ToW1pL_ae`,
  `gradient_p1ToW1pL_ae_eq_p1WeakGrad`, `gradient_p1ToW1pL_ae_eq_lowerTri`,
  `gradient_p1ToW1pL_ae_eq_upperTri`, `ker_p1ToW1pL`.
* Subspaces, nodal uniqueness, finite-dimensionality & completeness: `p1W1pSubmodule`,
  `w1pZeroMeanSubmodule`, `p1W1pZeroMeanSubmodule`,
  `eqOn_zero_unitSquareClosed_of_forall_gridPoint_eq_zero`, `finiteDimensional_p1W1pSubmodule`,
  `completeSpace_p1W1pSubmodule`, `finiteDimensional_p1W1pZeroMeanSubmodule`,
  `completeSpace_p1W1pZeroMeanSubmodule`.
* Dyadic nesting, witnesses & exact `N = 1` discrete Poisson identity: `p1W1pSubmodule_dyadic_le`,
  `p1W1pZeroMeanSubmodule_dyadic_le`, `centeredCoordZeroW1p`, `value_centeredCoordZeroW1p_ae`,
  `gradient_centeredCoordZeroW1p_ae`, `centeredCoordZeroW1p_mem_p1W1pZeroMeanSubmodule`,
  `centeredCoordZeroW1p_ne_zero`, `centeredCoordOneW1p`, `value_centeredCoordOneW1p_ae`,
  `gradient_centeredCoordOneW1p_ae`, `centeredCoordOneW1p_mem_p1W1pZeroMeanSubmodule`,
  `centeredCoordOneW1p_ne_zero`, `constOneW1p`, `constOneW1p_eq_const`,
  `constOneW1p_mem_p1W1pSubmodule_notMem_zeroMean`,
  `integral_inner_gradient_centeredCoordZeroW1p_one`.
-/

@[expose] public section

namespace FiniteElement.TaylorHood

open PaperLib.FiniteElement.TaylorHood

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ContDiff InnerProductSpace NNReal Topology

/-! ### 1. Unit-Square `Opens Vec2` Geometry and Measure Properties -/

section UnitSquareOpens

/-- The open unit square `(0, 1)² ⊂ Vec2` packaged as `TopologicalSpace.Opens Vec2`. -/
def unitSquareOpens : Opens Vec2 := ⟨unitSquareOpen, isOpen_unitSquareOpen⟩

@[simp] theorem coe_unitSquareOpens : (unitSquareOpens : Set Vec2) = unitSquareOpen := rfl

@[simp, grind =] theorem mem_unitSquareOpens_iff (x : Vec2) :
    x ∈ unitSquareOpens ↔ x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1 := Iff.rfl

/-- The open unit square `(0, 1)²` has finite Lebesgue measure. -/
theorem volume_unitSquareOpen_lt_top : (volume : Measure Vec2) unitSquareOpen < ⊤ := by
  rw [volume_unitSquareOpen]; exact ENNReal.one_lt_top

/-- The open unit square `(0, 1)²` has strictly positive real Lebesgue measure. -/
theorem volume_unitSquareOpen_pos : 0 < (volume : Measure Vec2).real unitSquareOpen := by
  rw [measureReal_def, volume_unitSquareOpen, ENNReal.toReal_one]; exact one_pos

/-- Restricted Lebesgue measure on `unitSquareOpens` is a finite measure. -/
instance instIsFiniteMeasureRestrictUnitSquareOpens :
    IsFiniteMeasure ((volume : Measure Vec2).restrict (unitSquareOpens : Set Vec2)) :=
  isFiniteMeasure_restrict.2 volume_unitSquareOpen_lt_top.ne

/-- The closed unit square `[0, 1]²` is convex in `Vec2`. -/
theorem convex_unitSquareClosed : Convex ℝ unitSquareClosed := by
  intro x hx y hy a b ha hb hab
  rw [mem_unitSquareClosed_iff] at hx hy ⊢
  exact ⟨convex_Icc (0 : ℝ) 1 hx.1 hy.1 ha hb hab,
    convex_Icc (0 : ℝ) 1 hx.2 hy.2 ha hb hab⟩

/-- The open unit square `(0, 1)²` is convex in `Vec2`. -/
theorem convex_unitSquareOpen : Convex ℝ unitSquareOpen := by
  intro x hx y hy a b ha hb hab
  rw [mem_unitSquareOpen_iff] at hx hy ⊢
  exact ⟨convex_Ioo (0 : ℝ) 1 hx.1 hy.1 ha hb hab,
    convex_Ioo (0 : ℝ) 1 hx.2 hy.2 ha hb hab⟩

/-- Every lattice vertex `gridPoint N i j` with `i, j : Fin (N + 1)` lies in `unitSquareClosed`. -/
theorem gridPoint_mem_unitSquareClosed {N : ℕ} (hN : 0 < N) (i j : Fin (N + 1)) :
    gridPoint N i j ∈ unitSquareClosed := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [mem_unitSquareClosed_iff, gridPoint_zero, gridPoint_one]
  exact ⟨⟨div_nonneg (Nat.cast_nonneg _) hNpos.le,
      (div_le_one hNpos).mpr (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩,
    ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le,
      (div_le_one hNpos).mpr (by exact_mod_cast Nat.le_of_lt_succ j.isLt)⟩⟩

private lemma biUnion_uniformTriMesh_closedInterior (N : ℕ) (hN : 0 < N) :
    (⋃ T ∈ uniformTriMesh N hN, T.closedInterior) = unitSquareClosed := by
  rw [(isConformingTriangulation2D_uniformTriMesh N hN).1, closure_unitSquareOpen]

end UnitSquareOpens

/-! ### 2. Degree-`≤ 1` Affine Polynomials, Mesh Interiors, and Piecewise-Constant Weak Gradient -/

section WeakGrad

private lemma coord_sub_eval_inner (c : ℝ) (g : Vec2) :
    ∃ q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1,
      ∀ x : Vec2, c + ⟪g, x⟫_ℝ = MvPolynomial.eval x.ofLp q := by
  let q : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C c + MvPolynomial.C (g 0) * MvPolynomial.X 0 +
      MvPolynomial.C (g 1) * MvPolynomial.X 1
  have hX : ∀ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := fun i ↦
    (MvPolynomial.totalDegree_X i).le
  have hq : q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 := by
    rw [MvPolynomial.mem_restrictTotalDegree]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le
        (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1)
        ((MvPolynomial.totalDegree_mul _ _).trans
          (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hX 0))))
      ((MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hX 1)))
  refine ⟨q, hq, fun x ↦ ?_⟩
  rw [inner_eq_coord_sum]
  simp only [q, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]; ring

/-- A function `p : Vec2 → ℝ` belongs to `Module.polyFunSubmodule Vec2 1` if and only if it is
globally affine of the form `x ↦ c + ⟪g, x⟫_ℝ`. -/
theorem mem_polyFunSubmodule_one_iff_affine (p : Vec2 → ℝ) :
    p ∈ Module.polyFunSubmodule Vec2 1 ↔ ∃ (c : ℝ) (g : Vec2), ∀ x : Vec2, p x = c + ⟪g, x⟫_ℝ := by
  rw [Module.mem_polyFunSubmodule_euclidean_iff]
  constructor
  · rintro ⟨q, hq, hp⟩
    rw [MvPolynomial.restrictTotalDegree_eq_span] at hq
    have haff : ∀ r : MvPolynomial (Fin 2) ℝ,
        r ∈ Submodule.span ℝ ((MvPolynomial.monomial · 1) '' {s : Fin 2 →₀ ℕ | s.degree ≤ 1}) →
        ∃ (c : ℝ) (g : Vec2), ∀ x : Vec2, MvPolynomial.eval x.ofLp r = c + ⟪g, x⟫_ℝ := by
      intro r hr
      induction hr using Submodule.span_induction with
      | mem _ hm =>
        obtain ⟨s, hs, rfl⟩ := hm
        have hdeg : s 0 + s 1 ≤ 1 := by simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hs
        have h01 : s = 0 ∨ s = Finsupp.single 0 1 ∨ s = Finsupp.single 1 1 := by
          rcases Nat.eq_zero_or_pos (s 0) with h0 | h0 <;>
          rcases Nat.eq_zero_or_pos (s 1) with h1 | h1
          · exact Or.inl (Finsupp.ext fun i ↦ by fin_cases i <;> assumption)
          · have hs1 : s 1 = 1 := by omega
            exact Or.inr (Or.inr (Finsupp.ext fun i ↦ by fin_cases i <;> simp [h0, hs1]))
          · have hs0 : s 0 = 1 := by omega
            exact Or.inr (Or.inl (Finsupp.ext fun i ↦ by fin_cases i <;> simp [hs0, h1]))
          · omega
        rcases h01 with rfl | rfl | rfl
        · exact ⟨1, 0, fun _ ↦ by simp⟩
        · exact ⟨0, vec2 1 0, fun x ↦ by
            rw [inner_eq_coord_sum, vec2_zero, vec2_one]; simp [MvPolynomial.eval_monomial]⟩
        · exact ⟨0, vec2 0 1, fun x ↦ by
            rw [inner_eq_coord_sum, vec2_zero, vec2_one]; simp [MvPolynomial.eval_monomial]⟩
      | zero => exact ⟨0, 0, fun _ ↦ by simp⟩
      | add _ _ _ _ ha hb =>
        obtain ⟨c₁, g₁, h₁⟩ := ha; obtain ⟨c₂, g₂, h₂⟩ := hb
        exact ⟨c₁ + c₂, g₁ + g₂, fun x ↦ by simp only [map_add, h₁ x, h₂ x, inner_add_left]; ring⟩
      | smul r _ _ ha =>
        obtain ⟨c₁, g₁, h₁⟩ := ha
        exact ⟨r * c₁, r • g₁, fun x ↦ by
          simp only [MvPolynomial.smul_eval, h₁ x, real_inner_smul_left]; ring⟩
    obtain ⟨c, g, hcg⟩ := haff q hq
    exact ⟨c, g, fun x ↦ (hp x).trans (hcg x)⟩
  · rintro ⟨c, g, hcg⟩
    obtain ⟨q, hq, hev⟩ := coord_sub_eval_inner c g
    exact ⟨q, hq, fun x ↦ (hcg x).trans (hev x)⟩

/-- Every degree-`≤ 1` polynomial on `Vec2` is globally smooth (`ContDiff ℝ ∞`). -/
theorem contDiff_of_mem_polyFunSubmodule_one {p : Vec2 → ℝ}
    (hp : p ∈ Module.polyFunSubmodule Vec2 1) : ContDiff ℝ ∞ p := by
  obtain ⟨c, g, hcg⟩ := (mem_polyFunSubmodule_one_iff_affine p).mp hp
  rw [show p = fun y : Vec2 ↦ c + innerSL ℝ g y from funext fun y ↦ by
    rw [hcg y, innerSL_apply_apply]]
  exact contDiff_const.add (innerSL ℝ g).contDiff

/-- Every degree-`≤ 1` polynomial on `Vec2` has constant Fréchet derivative `innerSL ℝ g`. -/
theorem hasFDerivAt_const_of_mem_polyFunSubmodule_one {p : Vec2 → ℝ}
    (hp : p ∈ Module.polyFunSubmodule Vec2 1) :
    ∃ g : Vec2, ∀ x : Vec2, HasFDerivAt p (innerSL ℝ g) x := by
  obtain ⟨c, g, hcg⟩ := (mem_polyFunSubmodule_one_iff_affine p).mp hp
  refine ⟨g, fun x ↦ ?_⟩
  rw [show p = fun y : Vec2 ↦ c + innerSL ℝ g y from funext fun y ↦ by
    rw [hcg y, innerSL_apply_apply]]
  exact ((innerSL ℝ g).hasFDerivAt).const_add c

/-- Open union `⋃ T ∈ uniformTriMesh N hN, interior T.closedInterior` of triangle interiors. -/
noncomputable def uniformTriOpenUnion (N : ℕ) (hN : 0 < N) : Set Vec2 :=
  ⋃ T ∈ uniformTriMesh N hN, interior T.closedInterior

theorem uniformTriOpenUnion_def (N : ℕ) (hN : 0 < N) :
    uniformTriOpenUnion N hN = ⋃ T ∈ uniformTriMesh N hN, interior T.closedInterior := rfl

@[simp, grind =] theorem mem_uniformTriOpenUnion_iff {N : ℕ} (hN : 0 < N) {x : Vec2} :
    x ∈ uniformTriOpenUnion N hN ↔ ∃ T ∈ uniformTriMesh N hN, x ∈ interior T.closedInterior := by
  simp [uniformTriOpenUnion_def]

/-- `uniformTriOpenUnion N hN` is an open subset of `Vec2`. -/
theorem isOpen_uniformTriOpenUnion (N : ℕ) (hN : 0 < N) : IsOpen (uniformTriOpenUnion N hN) := by
  rw [uniformTriOpenUnion_def]; exact isOpen_biUnion fun _ _ ↦ isOpen_interior

private lemma interior_closedInterior_subset_unitSquareOpen {N : ℕ} (hN : 0 < N)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ uniformTriMesh N hN) :
    interior T.closedInterior ⊆ unitSquareOpen := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  intro x hx
  obtain ⟨i, j, rfl | rfl⟩ := (mem_uniformTriMesh_iff hN).mp hT
  · obtain ⟨a, b, c, d, _⟩ := (mem_interior_lowerTri_closedInterior_iff hN i j x).mp hx
    exact ⟨⟨(div_nonneg (Nat.cast_nonneg _) hNpos.le).trans_lt a,
        b.trans_le ((div_le_one hNpos).mpr (by exact_mod_cast i.isLt))⟩,
      ⟨(div_nonneg (Nat.cast_nonneg _) hNpos.le).trans_lt c,
        d.trans_le ((div_le_one hNpos).mpr (by exact_mod_cast j.isLt))⟩⟩
  · obtain ⟨a, b, c, d, _⟩ := (mem_interior_upperTri_closedInterior_iff hN i j x).mp hx
    exact ⟨⟨(div_nonneg (Nat.cast_nonneg _) hNpos.le).trans_lt a,
        b.trans_le ((div_le_one hNpos).mpr (by exact_mod_cast i.isLt))⟩,
      ⟨(div_nonneg (Nat.cast_nonneg _) hNpos.le).trans_lt c,
        d.trans_le ((div_le_one hNpos).mpr (by exact_mod_cast j.isLt))⟩⟩

/-- The open union of triangle interiors lies inside `unitSquareOpen`. -/
theorem uniformTriOpenUnion_subset_unitSquareOpen (N : ℕ) (hN : 0 < N) :
    uniformTriOpenUnion N hN ⊆ unitSquareOpen := by
  rw [uniformTriOpenUnion_def]
  exact iUnion₂_subset fun _ hT ↦ interior_closedInterior_subset_unitSquareOpen hN hT

/-- The mesh skeleton `unitSquareOpen \ uniformTriOpenUnion N hN` has Lebesgue measure zero. -/
theorem volume_unitSquareOpen_sdiff_uniformTriOpenUnion (N : ℕ) (hN : 0 < N) :
    (volume : Measure Vec2) (unitSquareOpen \ uniformTriOpenUnion N hN) = 0 := by
  have hsub : unitSquareOpen \ uniformTriOpenUnion N hN ⊆
      ⋃ T ∈ (uniformTriMesh N hN : Set (Affine.Triangle ℝ Vec2)), frontier T.closedInterior := by
    rintro x ⟨hx_open, hx_not⟩
    have hx_closed : x ∈ unitSquareClosed :=
      ⟨Ioo_subset_Icc_self hx_open.1, Ioo_subset_Icc_self hx_open.2⟩
    rw [← biUnion_uniformTriMesh_closedInterior N hN, mem_iUnion₂] at hx_closed
    obtain ⟨T, hT, hxT⟩ := hx_closed
    refine mem_iUnion₂.mpr ⟨T, hT, ?_⟩
    rw [frontier, T.isCompact_closedInterior.isClosed.closure_eq]
    exact ⟨hxT, fun hx_int ↦ hx_not ((mem_uniformTriOpenUnion_iff hN).mpr ⟨T, hT, hx_int⟩)⟩
  refine measure_mono_null hsub ?_
  rw [measure_biUnion_null_iff (uniformTriMesh N hN).countable_toSet]
  intro T _
  exact (by rw [← T.convexHull_eq_closedInterior]; exact convex_convexHull ℝ _ :
    Convex ℝ T.closedInterior).addHaar_frontier volume

private noncomputable def lowerTriGrad (N : ℕ) (q : Vec2 → ℝ) (i j : Fin N) : Vec2 :=
  vec2 ((N : ℝ) * (q (gridPoint N (i + 1) j) - q (gridPoint N i j)))
    ((N : ℝ) * (q (gridPoint N (i + 1) (j + 1)) - q (gridPoint N (i + 1) j)))

private noncomputable def upperTriGrad (N : ℕ) (q : Vec2 → ℝ) (i j : Fin N) : Vec2 :=
  vec2 ((N : ℝ) * (q (gridPoint N (i + 1) (j + 1)) - q (gridPoint N i (j + 1))))
    ((N : ℝ) * (q (gridPoint N i (j + 1)) - q (gridPoint N i j)))

private lemma eq_on_lowerTri_of_poly {N : ℕ} (hN : 0 < N) (i j : Fin N) {q p : Vec2 → ℝ}
    (hp : p ∈ Module.polyFunSubmodule Vec2 1)
    (hqp : Set.EqOn q p (lowerTri N hN i j).closedInterior) :
    ∀ x : Vec2, p x = q (gridPoint N i j) + ⟪lowerTriGrad N q i j, x - gridPoint N i j⟫_ℝ := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  obtain ⟨c, g, hcg⟩ := (mem_polyFunSubmodule_one_iff_affine p).mp hp
  have hv0 := hqp ((lowerTri N hN i j).point_mem_closedInterior 0)
  have hv1 := hqp ((lowerTri N hN i j).point_mem_closedInterior 1)
  have hv2 := hqp ((lowerTri N hN i j).point_mem_closedInterior 2)
  simp only [lowerTri_points_zero, lowerTri_points_one, lowerTri_points_two] at hv0 hv1 hv2
  have hv0' := hv0
  rw [hcg, inner_eq_coord_sum, gridPoint_zero, gridPoint_one] at hv0' hv1 hv2
  simp only [Nat.cast_add, Nat.cast_one] at hv1 hv2
  have hg : g = lowerTriGrad N q i j := by
    rw [← vec2_eta g]; dsimp only [lowerTriGrad]; refine congrArg₂ vec2 ?_ ?_
    · rw [show q (gridPoint N (i + 1) j) - q (gridPoint N i j) =
        g 0 / N by rw [hv1, hv0']; ring]; field_simp [hNne]
    · rw [show q (gridPoint N (i + 1) (j + 1)) - q (gridPoint N (i + 1) j) =
        g 1 / N by rw [hv2, hv1]; ring]; field_simp [hNne]
  intro x; rw [hcg x, hv0, hcg (gridPoint N i j), hg, inner_sub_right]; ring

private lemma eq_on_upperTri_of_poly {N : ℕ} (hN : 0 < N) (i j : Fin N) {q p : Vec2 → ℝ}
    (hp : p ∈ Module.polyFunSubmodule Vec2 1)
    (hqp : Set.EqOn q p (upperTri N hN i j).closedInterior) :
    ∀ x : Vec2, p x = q (gridPoint N i j) + ⟪upperTriGrad N q i j, x - gridPoint N i j⟫_ℝ := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  obtain ⟨c, g, hcg⟩ := (mem_polyFunSubmodule_one_iff_affine p).mp hp
  have hv0 := hqp ((upperTri N hN i j).point_mem_closedInterior 0)
  have hv1 := hqp ((upperTri N hN i j).point_mem_closedInterior 1)
  have hv2 := hqp ((upperTri N hN i j).point_mem_closedInterior 2)
  simp only [upperTri_points_zero, upperTri_points_one, upperTri_points_two] at hv0 hv1 hv2
  have hv0' := hv0
  rw [hcg, inner_eq_coord_sum, gridPoint_zero, gridPoint_one] at hv0' hv1 hv2
  simp only [Nat.cast_add, Nat.cast_one] at hv1 hv2
  have hg : g = upperTriGrad N q i j := by
    rw [← vec2_eta g]; dsimp only [upperTriGrad]; refine congrArg₂ vec2 ?_ ?_
    · rw [show q (gridPoint N (i + 1) (j + 1)) - q (gridPoint N i (j + 1)) =
        g 0 / N by rw [hv1, hv2]; ring]; field_simp [hNne]
    · rw [show q (gridPoint N i (j + 1)) - q (gridPoint N i j) =
        g 1 / N by rw [hv2, hv0']; ring]; field_simp [hNne]
  intro x; rw [hcg x, hv0, hcg (gridPoint N i j), hg, inner_sub_right]; ring

/-- Piecewise-constant weak gradient of a `P₁` finite element function on the uniform `N × N`
triangulation: given by `(toDual ℝ Vec2).symm (fderiv ℝ q x)` on `uniformTriOpenUnion N hN`,
and `0` on the null mesh skeleton. -/
noncomputable def p1WeakGrad (N : ℕ) (hN : 0 < N) (q : Vec2 → ℝ) : Vec2 → Vec2 :=
  (uniformTriOpenUnion N hN).indicator fun x ↦
    (InnerProductSpace.toDual ℝ Vec2).symm (fderiv ℝ q x)

theorem p1WeakGrad_def (N : ℕ) (hN : 0 < N) (q : Vec2 → ℝ) :
    p1WeakGrad N hN q = (uniformTriOpenUnion N hN).indicator fun x ↦
      (InnerProductSpace.toDual ℝ Vec2).symm (fderiv ℝ q x) := rfl

private lemma hasFDerivAt_on_interior_tri {N : ℕ} (hN : 0 < N) {q : Vec2 → ℝ}
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ uniformTriMesh N hN)
    {g : Vec2} {c : ℝ} {x₀ : Vec2}
    (hqp : Set.EqOn q (fun y ↦ c + ⟪g, y - x₀⟫_ℝ) T.closedInterior)
    {x : Vec2} (hx : x ∈ interior T.closedInterior) :
    HasFDerivAt q (innerSL ℝ g) x ∧ p1WeakGrad N hN q x = g := by
  have hev : q =ᶠ[𝓝 x] fun y ↦ c + ⟪g, y - x₀⟫_ℝ :=
    Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hx) fun y hy ↦ hqp (interior_subset hy)
  have hfd_p : HasFDerivAt (fun y : Vec2 ↦ c + ⟪g, y - x₀⟫_ℝ) (innerSL ℝ g) x := by
    rw [show (fun y : Vec2 ↦ c + ⟪g, y - x₀⟫_ℝ) = fun y ↦ (c - ⟪g, x₀⟫_ℝ) + innerSL ℝ g y from
      funext fun y ↦ by rw [inner_sub_right, innerSL_apply_apply]; ring]
    exact ((innerSL ℝ g).hasFDerivAt).const_add (c - ⟪g, x₀⟫_ℝ)
  have hfd_q : HasFDerivAt q (innerSL ℝ g) x := hfd_p.congr_of_eventuallyEq hev
  refine ⟨hfd_q, ?_⟩
  rw [p1WeakGrad_def, indicator_of_mem ((mem_uniformTriOpenUnion_iff hN).mpr ⟨T, hT, hx⟩),
    hfd_q.fderiv]
  exact (InnerProductSpace.toDual ℝ Vec2).symm_apply_eq.mpr
    (ContinuousLinearMap.ext fun y ↦ by simp)

/-- Explicit constant value of `p1WeakGrad N hN q` on the interior of `lowerTri N hN i j`. -/
theorem p1WeakGrad_eq_on_interior_lowerTri {N : ℕ} (hN : 0 < N) {q : Vec2 → ℝ}
    (hq : q ∈ lagrangeFESubmodule unitSquareOpen (uniformTriCells N hN) 1)
    (i j : Fin N) {x : Vec2} (hx : x ∈ interior (lowerTri N hN i j).closedInterior) :
    p1WeakGrad N hN q x =
      vec2 ((N : ℝ) * (q (gridPoint N (i + 1) j) - q (gridPoint N i j)))
        ((N : ℝ) * (q (gridPoint N (i + 1) (j + 1)) - q (gridPoint N (i + 1) j))) := by
  obtain ⟨p, hp, hqp⟩ := hq.2 _ ⟨lowerTri N hN i j, lowerTri_mem_uniformTriMesh hN i j, rfl⟩
  exact (hasFDerivAt_on_interior_tri hN (lowerTri_mem_uniformTriMesh hN i j)
    (fun y hy ↦ (hqp hy).trans (eq_on_lowerTri_of_poly hN i j hp hqp y)) hx).2

/-- Explicit constant value of `p1WeakGrad N hN q` on the interior of `upperTri N hN i j`. -/
theorem p1WeakGrad_eq_on_interior_upperTri {N : ℕ} (hN : 0 < N) {q : Vec2 → ℝ}
    (hq : q ∈ lagrangeFESubmodule unitSquareOpen (uniformTriCells N hN) 1)
    (i j : Fin N) {x : Vec2} (hx : x ∈ interior (upperTri N hN i j).closedInterior) :
    p1WeakGrad N hN q x =
      vec2 ((N : ℝ) * (q (gridPoint N (i + 1) (j + 1)) - q (gridPoint N i (j + 1))))
        ((N : ℝ) * (q (gridPoint N i (j + 1)) - q (gridPoint N i j))) := by
  obtain ⟨p, hp, hqp⟩ := hq.2 _ ⟨upperTri N hN i j, upperTri_mem_uniformTriMesh hN i j, rfl⟩
  exact (hasFDerivAt_on_interior_tri hN (upperTri_mem_uniformTriMesh hN i j)
    (fun y hy ↦ (hqp hy).trans (eq_on_upperTri_of_poly hN i j hp hqp y)) hx).2

private lemma le_sum_sum_ordered {α : Type*} [AddCommMonoid α] [PartialOrder α]
    [IsOrderedAddMonoid α] {N : ℕ} (f : Fin N → Fin N → α) (hf : ∀ i j, 0 ≤ f i j)
    (i j : Fin N) : f i j ≤ ∑ i' : Fin N, ∑ j' : Fin N, f i' j' :=
  (Finset.single_le_sum (fun j' _ ↦ hf i j') (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hf i' j')
      (Finset.mem_univ i))

private lemma lipschitzOnWith_of_eqOn_affine {s : Set Vec2} {q : Vec2 → ℝ} {c : ℝ} {g x₀ : Vec2}
    {K : ℝ≥0} (hK : ‖g‖₊ ≤ K) (haff : Set.EqOn q (fun y ↦ c + ⟪g, y - x₀⟫_ℝ) s) :
    LipschitzOnWith K q s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, haff hx, haff hy,
    add_sub_add_left_eq_sub, ← inner_sub_right, sub_sub_sub_cancel_right]
  exact (abs_real_inner_le_norm g (x - y)).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))

private lemma lipschitzOn_unitSquareClosed_of_lagrange {N : ℕ} (hN : 0 < N) {q : Vec2 → ℝ}
    (hq : q ∈ lagrangeFESubmodule unitSquareOpen (uniformTriCells N hN) 1) :
    ∃ K : ℝ≥0, LipschitzOnWith K q unitSquareClosed := by
  let f : Fin N → Fin N → ℝ≥0 := fun i j ↦ ‖lowerTriGrad N q i j‖₊ + ‖upperTriGrad N q i j‖₊
  refine ⟨∑ i : Fin N, ∑ j : Fin N, f i j, Convex.lipschitzOnWith_of_finite_closed_cover
    convex_unitSquareClosed (fun T : uniformTriMesh N hN ↦ T.1.closedInterior)
    (fun T ↦ T.1.isCompact_closedInterior.isClosed)
    (fun x hx ↦ by
      rw [← biUnion_uniformTriMesh_closedInterior N hN, mem_iUnion₂] at hx
      obtain ⟨T, hT, hxT⟩ := hx; exact mem_iUnion.mpr ⟨⟨T, hT⟩, hxT⟩)
    fun T ↦ ?_⟩
  obtain ⟨p, hp, hqp⟩ := hq.2 _ ⟨T.1, T.2, rfl⟩
  obtain ⟨i, j, hT | hT⟩ := (mem_uniformTriMesh_iff hN).mp T.2
  · rw [hT] at hqp ⊢
    exact lipschitzOnWith_of_eqOn_affine
      ((le_add_of_nonneg_right bot_le).trans (le_sum_sum_ordered f (fun _ _ ↦ bot_le) i j))
      fun x hx ↦ (hqp hx.2).trans (eq_on_lowerTri_of_poly hN i j hp hqp x)
  · rw [hT] at hqp ⊢
    exact lipschitzOnWith_of_eqOn_affine
      ((le_add_of_nonneg_left bot_le).trans (le_sum_sum_ordered f (fun _ _ ↦ bot_le) i j))
      fun x hx ↦ (hqp hx.2).trans (eq_on_upperTri_of_poly hN i j hp hqp x)

/-- Every conforming `P₁` finite element function on `uniformTriCells N hN` is weakly
differentiable on `unitSquareOpens` with weak derivative `x ↦ innerSL ℝ (p1WeakGrad N hN q x)`. -/
theorem hasWeakFDerivOn_p1WeakGrad {N : ℕ} (hN : 0 < N) {q : Vec2 → ℝ}
    (hq : q ∈ lagrangeFESubmodule unitSquareOpen (uniformTriCells N hN) 1) :
    HasWeakFDerivOn volume unitSquareOpens q
      (fun x ↦ innerSL ℝ (p1WeakGrad N hN q x)) := by
  obtain ⟨K, hK⟩ := lipschitzOn_unitSquareClosed_of_lagrange hN hq
  have hloc : LocallyLipschitzOn unitSquareOpens q := fun x hx ↦
    ⟨K, unitSquareOpen, mem_nhdsWithin_of_mem_nhds (isOpen_unitSquareOpen.mem_nhds hx),
      hK.mono (by rw [← closure_unitSquareOpen]; exact subset_closure)⟩
  have hae : ∀ᵐ x ∂volume, x ∈ (unitSquareOpens : Set Vec2) →
      HasFDerivAt q (innerSL ℝ (p1WeakGrad N hN q x)) x := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (volume_unitSquareOpen_sdiff_uniformTriOpenUnion N hN)] with x hx_not hx_open
    have hxU : x ∈ uniformTriOpenUnion N hN := by by_contra hnot; exact hx_not ⟨hx_open, hnot⟩
    obtain ⟨T, hT, hxT⟩ := (mem_uniformTriOpenUnion_iff hN).mp hxU
    obtain ⟨p, hp, hqp⟩ := hq.2 _ ⟨T, hT, rfl⟩
    obtain ⟨i, j, rfl | rfl⟩ := (mem_uniformTriMesh_iff hN).mp hT
    · have hres := hasFDerivAt_on_interior_tri hN (lowerTri_mem_uniformTriMesh hN i j)
        (fun y hy ↦ (hqp hy).trans (eq_on_lowerTri_of_poly hN i j hp hqp y)) hxT
      rw [hres.2]; exact hres.1
    · have hres := hasFDerivAt_on_interior_tri hN (upperTri_mem_uniformTriMesh hN i j)
        (fun y hy ↦ (hqp hy).trans (eq_on_upperTri_of_poly hN i j hp hqp y)) hxT
      rw [hres.2]; exact hres.1
  exact hloc.hasWeakFDerivOn hae

/-- Every conforming `P₁` finite element function lies in `L²(unitSquareOpens)`. -/
theorem memLp_of_lagrange {N : ℕ} (hN : 0 < N) {q : Vec2 → ℝ}
    (hq : q ∈ lagrangeFESubmodule unitSquareOpen (uniformTriCells N hN) 1) :
    MemLp q 2 (volume.restrict (unitSquareOpens : Set Vec2)) := by
  have hcont : ContinuousOn q unitSquareClosed := by simpa [closure_unitSquareOpen] using hq.1
  obtain ⟨C, hC⟩ := isCompact_unitSquareClosed.exists_bound_of_continuousOn hcont
  exact MemLp.of_bound
    ((hcont.mono (by rw [← closure_unitSquareOpen]; exact subset_closure)).aestronglyMeasurable
      measurableSet_unitSquareOpen) C
    (ae_restrict_of_forall_mem measurableSet_unitSquareOpen
      fun x hx ↦ hC x ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩)

/-- The piecewise-constant weak gradient `p1WeakGrad N hN q` lies in `L²(unitSquareOpens)`. -/
theorem memLp_p1WeakGrad_of_lagrange {N : ℕ} (hN : 0 < N) {q : Vec2 → ℝ}
    (hq : q ∈ lagrangeFESubmodule unitSquareOpen (uniformTriCells N hN) 1) :
    MemLp (p1WeakGrad N hN q) 2 (volume.restrict (unitSquareOpens : Set Vec2)) := by
  have hcontU : ContinuousOn (p1WeakGrad N hN q) (uniformTriOpenUnion N hN) := fun x hx ↦ by
    obtain ⟨T, hT, hxT⟩ := (mem_uniformTriOpenUnion_iff hN).mp hx
    obtain ⟨i, j, rfl | rfl⟩ := (mem_uniformTriMesh_iff hN).mp hT
    · exact (continuousOn_const.congr fun _ hy ↦
        p1WeakGrad_eq_on_interior_lowerTri hN hq i j hy).continuousAt
        (isOpen_interior.mem_nhds hxT) |>.continuousWithinAt
    · exact (continuousOn_const.congr fun _ hy ↦
        p1WeakGrad_eq_on_interior_upperTri hN hq i j hy).continuousAt
        (isOpen_interior.mem_nhds hxT) |>.continuousWithinAt
  have hind : p1WeakGrad N hN q = (uniformTriOpenUnion N hN).indicator (p1WeakGrad N hN q) := by
    ext x; by_cases hx : x ∈ uniformTriOpenUnion N hN
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx, p1WeakGrad_def]
  have haesm : AEStronglyMeasurable (p1WeakGrad N hN q)
      (volume.restrict (unitSquareOpens : Set Vec2)) := by
    rw [hind]
    exact (aestronglyMeasurable_indicator_iff
      (isOpen_uniformTriOpenUnion N hN).measurableSet).mpr
      (hcontU.aestronglyMeasurable (isOpen_uniformTriOpenUnion N hN).measurableSet)
  let f : Fin N → Fin N → ℝ := fun i j ↦ ‖lowerTriGrad N q i j‖ + ‖upperTriGrad N q i j‖
  have hf_nn : ∀ i j, 0 ≤ f i j := fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  refine MemLp.of_bound haesm (∑ i : Fin N, ∑ j : Fin N, f i j) (ae_of_all _ fun x ↦ ?_)
  by_cases hxU : x ∈ uniformTriOpenUnion N hN
  · obtain ⟨T, hT, hxT⟩ := (mem_uniformTriOpenUnion_iff hN).mp hxU
    obtain ⟨i, j, rfl | rfl⟩ := (mem_uniformTriMesh_iff hN).mp hT
    · rw [p1WeakGrad_eq_on_interior_lowerTri hN hq i j hxT]
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_sum_sum_ordered f hf_nn i j)
    · rw [p1WeakGrad_eq_on_interior_upperTri hN hq i j hxT]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_sum_sum_ordered f hf_nn i j)
  · rw [p1WeakGrad_def, indicator_of_notMem hxU, norm_zero]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf_nn _ _

end WeakGrad

/-! ### 3. Genuine `H¹((0, 1)²)` Linear Embedding `p1ToW1pL` -/

section P1ToW1p

/-- Linear map embedding the conforming `P₁` Lagrange finite element space on `uniformTriCells N hN`
into `TauCeti.W1p volume unitSquareOpens 2`. -/
noncomputable def p1ToW1pL (N : ℕ) (hN : 0 < N) :
    lagrangeFESubmodule unitSquareOpen (uniformTriCells N hN) 1 →ₗ[ℝ]
      TauCeti.W1p volume unitSquareOpens 2 where
  toFun q := W1p.mk ((memLp_of_lagrange hN q.2).toLp (q : Vec2 → ℝ))
    ((memLp_p1WeakGrad_of_lagrange hN q.2).toLp (p1WeakGrad N hN q))
    (((hasWeakFDerivOn_p1WeakGrad hN q.2).congr_ae
      (memLp_of_lagrange hN q.2).coeFn_toLp.symm).congr_ae_deriv
      (by
        filter_upwards [(memLp_p1WeakGrad_of_lagrange hN q.2).coeFn_toLp] with x hx
        rw [hx]))
  map_add' q₁ q₂ := by
    apply W1p.ext_value
    conv_rhs => rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
    rw [W1p.value_mk, W1p.value_mk, W1p.value_mk]
    apply Lp.ext
    filter_upwards [(memLp_of_lagrange hN (q₁ + q₂).2).coeFn_toLp,
      Lp.coeFn_add ((memLp_of_lagrange hN q₁.2).toLp (q₁ : Vec2 → ℝ))
        ((memLp_of_lagrange hN q₂.2).toLp (q₂ : Vec2 → ℝ)),
      (memLp_of_lagrange hN q₁.2).coeFn_toLp, (memLp_of_lagrange hN q₂.2).coeFn_toLp] with
      x h12 hadd h1 h2
    rw [h12, hadd, Pi.add_apply, h1, h2]; rfl
  map_smul' c q := by
    apply W1p.ext_value; rw [RingHom.id_apply]
    conv_rhs => rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
    rw [W1p.value_mk, W1p.value_mk]
    apply Lp.ext
    filter_upwards [(memLp_of_lagrange hN (c • q).2).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_of_lagrange hN q.2).toLp (q : Vec2 → ℝ)),
      (memLp_of_lagrange hN q.2).coeFn_toLp] with x hcq hsm hq'
    rw [hcq, hsm, Pi.smul_apply, smul_eq_mul, hq']; rfl

private lemma p1ToW1pL_eq_mk (N : ℕ) (hN : 0 < N)
    (q : lagrangeFESubmodule unitSquareOpen (uniformTriCells N hN) 1) :
    p1ToW1pL N hN q = W1p.mk ((memLp_of_lagrange hN q.2).toLp (q : Vec2 → ℝ))
      ((memLp_p1WeakGrad_of_lagrange hN q.2).toLp (p1WeakGrad N hN q))
      (((hasWeakFDerivOn_p1WeakGrad hN q.2).congr_ae
        (memLp_of_lagrange hN q.2).coeFn_toLp.symm).congr_ae_deriv
        (by
          filter_upwards [(memLp_p1WeakGrad_of_lagrange hN q.2).coeFn_toLp] with x hx
          rw [hx])) := rfl

/-- The `W1p.value` component of `p1ToW1pL N hN q` agrees almost everywhere on `unitSquareOpen`
with `q`. -/
theorem value_p1ToW1pL_ae (N : ℕ) (hN : 0 < N)
    (q : lagrangeFESubmodule unitSquareOpen (uniformTriCells N hN) 1) :
    (W1p.value (p1ToW1pL N hN q) : Vec2 → ℝ) =ᵐ[volume.restrict unitSquareOpen] q := by
  rw [p1ToW1pL_eq_mk, W1p.value_mk]; exact (memLp_of_lagrange hN q.2).coeFn_toLp

/-- The `W1p.gradient` component of `p1ToW1pL N hN q` agrees almost everywhere on `unitSquareOpen`
with `p1WeakGrad N hN q`. -/
theorem gradient_p1ToW1pL_ae_eq_p1WeakGrad (N : ℕ) (hN : 0 < N)
    (q : lagrangeFESubmodule unitSquareOpen (uniformTriCells N hN) 1) :
    (W1p.gradient (p1ToW1pL N hN q) : Vec2 → Vec2) =ᵐ[volume.restrict unitSquareOpen]
      p1WeakGrad N hN q := by
  rw [p1ToW1pL_eq_mk, W1p.gradient_mk]; exact (memLp_p1WeakGrad_of_lagrange hN q.2).coeFn_toLp

/-- Explicit constant weak gradient of `p1ToW1pL N hN q` on the interior of `lowerTri N hN i j`. -/
theorem gradient_p1ToW1pL_ae_eq_lowerTri (N : ℕ) (hN : 0 < N)
    (q : lagrangeFESubmodule unitSquareOpen (uniformTriCells N hN) 1) (i j : Fin N) :
    (W1p.gradient (p1ToW1pL N hN q) : Vec2 → Vec2)
        =ᵐ[volume.restrict (interior (lowerTri N hN i j).closedInterior)]
      fun _ ↦ vec2 ((N : ℝ) * ((q : Vec2 → ℝ) (gridPoint N (i + 1) j) -
          (q : Vec2 → ℝ) (gridPoint N i j)))
        ((N : ℝ) * ((q : Vec2 → ℝ) (gridPoint N (i + 1) (j + 1)) -
          (q : Vec2 → ℝ) (gridPoint N (i + 1) j))) := by
  have hsub := interior_closedInterior_subset_unitSquareOpen hN (lowerTri_mem_uniformTriMesh hN i j)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
    (gradient_p1ToW1pL_ae_eq_p1WeakGrad N hN q),
    ae_restrict_mem isOpen_interior.measurableSet] with x hx hxi
  rw [hx, p1WeakGrad_eq_on_interior_lowerTri hN q.2 i j hxi]

/-- Explicit constant weak gradient of `p1ToW1pL N hN q` on the interior of `upperTri N hN i j`. -/
theorem gradient_p1ToW1pL_ae_eq_upperTri (N : ℕ) (hN : 0 < N)
    (q : lagrangeFESubmodule unitSquareOpen (uniformTriCells N hN) 1) (i j : Fin N) :
    (W1p.gradient (p1ToW1pL N hN q) : Vec2 → Vec2)
        =ᵐ[volume.restrict (interior (upperTri N hN i j).closedInterior)]
      fun _ ↦ vec2 ((N : ℝ) * ((q : Vec2 → ℝ) (gridPoint N (i + 1) (j + 1)) -
          (q : Vec2 → ℝ) (gridPoint N i (j + 1))))
        ((N : ℝ) * ((q : Vec2 → ℝ) (gridPoint N i (j + 1)) -
          (q : Vec2 → ℝ) (gridPoint N i j))) := by
  have hsub := interior_closedInterior_subset_unitSquareOpen hN (upperTri_mem_uniformTriMesh hN i j)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
    (gradient_p1ToW1pL_ae_eq_p1WeakGrad N hN q),
    ae_restrict_mem isOpen_interior.measurableSet] with x hx hxi
  rw [hx, p1WeakGrad_eq_on_interior_upperTri hN q.2 i j hxi]

/-- Kernel characterization of `p1ToW1pL`: `p1ToW1pL N hN q = 0` if and only if `q` vanishes
everywhere on `unitSquareClosed`. -/
theorem ker_p1ToW1pL (N : ℕ) (hN : 0 < N)
    (q : lagrangeFESubmodule unitSquareOpen (uniformTriCells N hN) 1) :
    p1ToW1pL N hN q = 0 ↔ Set.EqOn (q : Vec2 → ℝ) 0 unitSquareClosed := by
  constructor
  · intro h0
    have hval0 : W1p.value (p1ToW1pL N hN q) = 0 := by rw [← W1p.valueL_apply, h0, map_zero]
    have hae : (q : Vec2 → ℝ) =ᵐ[volume.restrict unitSquareOpen] 0 := by
      filter_upwards [value_p1ToW1pL_ae N hN q,
        Lp.coeFn_zero ℝ 2 (volume.restrict (unitSquareOpens : Set Vec2))] with x hx hzero
      rw [← hx, hval0, hzero]
    have hcont : ContinuousOn (q : Vec2 → ℝ) unitSquareClosed := by
      simpa [closure_unitSquareOpen] using q.2.1
    have hopen : Set.EqOn (q : Vec2 → ℝ) 0 unitSquareOpen :=
      Measure.eqOn_open_of_ae_eq hae isOpen_unitSquareOpen
        (hcont.mono (by rw [← closure_unitSquareOpen]; exact subset_closure)) continuousOn_const
    exact hopen.of_subset_closure hcont continuousOn_const
      (by rw [← closure_unitSquareOpen]; exact subset_closure) (by rw [closure_unitSquareOpen])
  · intro hzero
    apply W1p.ext_value; conv_rhs => rw [← W1p.valueL_apply, map_zero]
    apply Lp.ext
    filter_upwards [value_p1ToW1pL_ae N hN q,
      Lp.coeFn_zero ℝ 2 (volume.restrict (unitSquareOpens : Set Vec2)),
      ae_restrict_mem measurableSet_unitSquareOpen] with x hx hlp hx_open
    rw [hx, hlp]; exact hzero ⟨Ioo_subset_Icc_self hx_open.1, Ioo_subset_Icc_self hx_open.2⟩

end P1ToW1p

/-! ### 4. Conforming `W^{1,2}` `P₁` Subspaces, Nodal Uniqueness, and Completeness -/

section SubspacesAndCompleteness

/-- The conforming `P₁` finite element subspace of `TauCeti.W1p volume unitSquareOpens 2` on the
uniform `N × N` triangulation. -/
noncomputable def p1W1pSubmodule (N : ℕ) (hN : 0 < N) :
    Submodule ℝ (TauCeti.W1p volume unitSquareOpens 2) :=
  LinearMap.range (p1ToW1pL N hN)

@[simp, grind =]
theorem mem_p1W1pSubmodule_iff {N : ℕ} {hN : 0 < N} {u : TauCeti.W1p volume unitSquareOpens 2} :
    u ∈ p1W1pSubmodule N hN ↔
      ∃ q : lagrangeFESubmodule unitSquareOpen (uniformTriCells N hN) 1, p1ToW1pL N hN q = u :=
  Iff.rfl

/-- Zero-mean subspace `{u ∈ W^{1,2}((0, 1)²) | ∫_{(0, 1)²} u = 0}` of `TauCeti.W1p`. -/
noncomputable def w1pZeroMeanSubmodule : Submodule ℝ (TauCeti.W1p volume unitSquareOpens 2) where
  carrier := {u | ∫ x in unitSquareOpen, W1p.value u x = 0}
  zero_mem' := by
    change ∫ x in unitSquareOpen, W1p.value (0 : TauCeti.W1p volume unitSquareOpens 2) x = 0
    have h0 : W1p.value (0 : TauCeti.W1p volume unitSquareOpens 2) = 0 := by
      simp only [← W1p.valueL_apply, map_zero]
    rw [← coe_unitSquareOpens, h0,
      integral_congr_ae (Lp.coeFn_zero ℝ 2 (volume.restrict (unitSquareOpens : Set Vec2)))]
    simp
  add_mem' {u v} hu hv := by
    change ∫ x in unitSquareOpen, W1p.value (u + v) x = 0
    have hu' : ∫ x in unitSquareOpen, W1p.value u x = 0 := hu
    have hv' : ∫ x in unitSquareOpen, W1p.value v x = 0 := hv
    rw [← coe_unitSquareOpens, integral_congr_ae ((W1p.value_add_ae u v).mono fun x hx ↦ by
      simpa only [Pi.add_apply] using hx),
      integral_add ((Lp.memLp (W1p.value u)).integrable one_le_two)
        ((Lp.memLp (W1p.value v)).integrable one_le_two)]
    exact (congrArg₂ (· + ·) hu' hv').trans (add_zero 0)
  smul_mem' c {u} hu := by
    change ∫ x in unitSquareOpen, W1p.value (c • u) x = 0
    rw [← coe_unitSquareOpens, integral_congr_ae (W1p.value_smul_ae c u)]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    exact mul_eq_zero_of_right c hu

@[simp, grind =]
theorem mem_w1pZeroMeanSubmodule_iff {u : TauCeti.W1p volume unitSquareOpens 2} :
    u ∈ w1pZeroMeanSubmodule ↔ ∫ x in unitSquareOpen, W1p.value u x = 0 := Iff.rfl

/-- Zero-mean conforming `P₁` subspace `p1W1pSubmodule N hN ⊓ w1pZeroMeanSubmodule` of
`TauCeti.W1p volume unitSquareOpens 2`. -/
noncomputable def p1W1pZeroMeanSubmodule (N : ℕ) (hN : 0 < N) :
    Submodule ℝ (TauCeti.W1p volume unitSquareOpens 2) :=
  p1W1pSubmodule N hN ⊓ w1pZeroMeanSubmodule

@[simp, grind =]
theorem mem_p1W1pZeroMeanSubmodule_iff {N : ℕ} {hN : 0 < N}
    {u : TauCeti.W1p volume unitSquareOpens 2} :
    u ∈ p1W1pZeroMeanSubmodule N hN ↔
      u ∈ p1W1pSubmodule N hN ∧ ∫ x in unitSquareOpen, W1p.value u x = 0 := Iff.rfl

/-- **Nodal uniqueness**: any conforming `P₁` function on `uniformTriCells N hN` that vanishes at
every lattice vertex `gridPoint N i j` (`i, j : Fin (N + 1)`) vanishes identically on
`unitSquareClosed`. -/
theorem eqOn_zero_unitSquareClosed_of_forall_gridPoint_eq_zero {N : ℕ} (hN : 0 < N) {q : Vec2 → ℝ}
    (hq : q ∈ lagrangeFESubmodule unitSquareOpen (uniformTriCells N hN) 1)
    (hzero : ∀ i j : Fin (N + 1), q (gridPoint N i j) = 0) :
    Set.EqOn q 0 unitSquareClosed := by
  intro x hx
  rw [← biUnion_uniformTriMesh_closedInterior N hN, mem_iUnion₂] at hx
  obtain ⟨T, hT, hxT⟩ := hx
  obtain ⟨p, hp, hqp⟩ := hq.2 _ ⟨T, hT, rfl⟩
  obtain ⟨c, g, hcg⟩ := (mem_polyFunSubmodule_one_iff_affine p).mp hp
  have hvert : ∀ k : Fin 3, p (T.points k) = 0 := fun k ↦ by
    rw [← hqp (T.point_mem_closedInterior k)]
    obtain ⟨i, j, rfl | rfl⟩ := (mem_uniformTriMesh_iff hN).mp hT
    · fin_cases k <;> [exact hzero i.castSucc j.castSucc; exact hzero i.succ j.castSucc;
        exact hzero i.succ j.succ]
    · fin_cases k <;> [exact hzero i.castSucc j.castSucc; exact hzero i.succ j.succ;
        exact hzero i.castSucc j.succ]
  have hconv : Convex ℝ {y : Vec2 | p y = 0} := by
    intro y₁ hy₁ y₂ hy₂ a b _ _ hab
    simp only [mem_ofPred_eq] at hy₁ hy₂ ⊢
    rw [hcg (a • y₁ + b • y₂), inner_add_right, inner_smul_right, inner_smul_right]
    have h1 := hcg y₁; have h2 := hcg y₂; rw [hy₁] at h1; rw [hy₂] at h2
    calc c + (a * ⟪g, y₁⟫_ℝ + b * ⟪g, y₂⟫_ℝ)
        = a * (c + ⟪g, y₁⟫_ℝ) + b * (c + ⟪g, y₂⟫_ℝ) := by linear_combination -c * hab
      _ = 0 := by rw [← h1, ← h2, mul_zero, mul_zero, add_zero]
  have hsub : T.closedInterior ⊆ {y : Vec2 | p y = 0} := by
    rw [← T.convexHull_eq_closedInterior]
    exact convexHull_min (by rintro _ ⟨k, rfl⟩; exact hvert k) hconv
  exact (hqp hxT).trans (hsub hxT)

private lemma eq_on_unitSquareClosed_of_p1ToW1pL_eq {N : ℕ} (hN : 0 < N)
    {q₁ q₂ : lagrangeFESubmodule unitSquareOpen (uniformTriCells N hN) 1}
    (h : p1ToW1pL N hN q₁ = p1ToW1pL N hN q₂) :
    Set.EqOn (q₁ : Vec2 → ℝ) (q₂ : Vec2 → ℝ) unitSquareClosed := fun _ hx ↦
  sub_eq_zero.mp ((ker_p1ToW1pL N hN (q₁ - q₂)).mp (by rw [map_sub, h, sub_self]) hx)

private noncomputable def p1Rep {N : ℕ} {hN : 0 < N} (u : p1W1pSubmodule N hN) :
    lagrangeFESubmodule unitSquareOpen (uniformTriCells N hN) 1 := u.2.choose

private lemma p1ToW1pL_p1Rep {N : ℕ} {hN : 0 < N} (u : p1W1pSubmodule N hN) :
    p1ToW1pL N hN (p1Rep u) = u.1 := u.2.choose_spec

private lemma p1Rep_add {N : ℕ} (hN : 0 < N) (u v : p1W1pSubmodule N hN) :
    Set.EqOn (p1Rep (u + v) : Vec2 → ℝ) ((p1Rep u + p1Rep v : _) : Vec2 → ℝ) unitSquareClosed :=
  eq_on_unitSquareClosed_of_p1ToW1pL_eq hN <| by
    rw [p1ToW1pL_p1Rep (u + v), Submodule.coe_add, map_add, p1ToW1pL_p1Rep u, p1ToW1pL_p1Rep v]

private lemma p1Rep_smul {N : ℕ} (hN : 0 < N) (c : ℝ) (u : p1W1pSubmodule N hN) :
    Set.EqOn (p1Rep (c • u) : Vec2 → ℝ) ((c • p1Rep u : _) : Vec2 → ℝ) unitSquareClosed :=
  eq_on_unitSquareClosed_of_p1ToW1pL_eq hN <| by
    rw [p1ToW1pL_p1Rep (c • u), Submodule.coe_smul, map_smul, p1ToW1pL_p1Rep u]

private noncomputable def p1W1pNodalLM (N : ℕ) (hN : 0 < N) :
    p1W1pSubmodule N hN →ₗ[ℝ] (Fin (N + 1) × Fin (N + 1) → ℝ) where
  toFun u ij := (p1Rep u : Vec2 → ℝ) (gridPoint N ij.1 ij.2)
  map_add' u v := by ext ⟨i, j⟩; exact p1Rep_add hN u v (gridPoint_mem_unitSquareClosed hN i j)
  map_smul' c u := by ext ⟨i, j⟩; exact p1Rep_smul hN c u (gridPoint_mem_unitSquareClosed hN i j)

private lemma p1W1pNodalLM_injective (N : ℕ) (hN : 0 < N) :
    Function.Injective (p1W1pNodalLM N hN) := by
  rw [injective_iff_map_eq_zero]; intro u hu
  have hcl := eqOn_zero_unitSquareClosed_of_forall_gridPoint_eq_zero hN (p1Rep u).2
    fun i j ↦ congrFun hu (i, j)
  ext1; rw [← p1ToW1pL_p1Rep u, (ker_p1ToW1pL N hN (p1Rep u)).mpr hcl, Submodule.coe_zero]

/-- `p1W1pSubmodule N hN` is finite-dimensional over `ℝ`. -/
instance finiteDimensional_p1W1pSubmodule (N : ℕ) (hN : 0 < N) :
    FiniteDimensional ℝ (p1W1pSubmodule N hN) :=
  Module.Finite.of_injective (p1W1pNodalLM N hN) (p1W1pNodalLM_injective N hN)

/-- `p1W1pSubmodule N hN` is complete in the `W^{1,2}` graph norm. -/
instance completeSpace_p1W1pSubmodule (N : ℕ) (hN : 0 < N) :
    CompleteSpace (p1W1pSubmodule N hN) :=
  FiniteDimensional.completeSpace ℝ (p1W1pSubmodule N hN)

/-- `p1W1pZeroMeanSubmodule N hN` is finite-dimensional over `ℝ`. -/
instance finiteDimensional_p1W1pZeroMeanSubmodule (N : ℕ) (hN : 0 < N) :
    FiniteDimensional ℝ (p1W1pZeroMeanSubmodule N hN) :=
  Module.Finite.of_injective
    (Submodule.inclusion (inf_le_left : p1W1pZeroMeanSubmodule N hN ≤ p1W1pSubmodule N hN))
    (Submodule.inclusion_injective _)

/-- `p1W1pZeroMeanSubmodule N hN` is complete in the `W^{1,2}` graph norm. -/
instance completeSpace_p1W1pZeroMeanSubmodule (N : ℕ) (hN : 0 < N) :
    CompleteSpace (p1W1pZeroMeanSubmodule N hN) :=
  FiniteDimensional.completeSpace ℝ (p1W1pZeroMeanSubmodule N hN)

end SubspacesAndCompleteness

/-! ### 5. Dyadic Nesting, Benchmark Witnesses, and Exact `N = 1` Discrete Poisson Identity -/

section DyadicAndWitnesses

/-- Conforming `W^{1,2}` `P₁` spaces are nested under dyadic refinement `N ↦ 2 * N`. -/
theorem p1W1pSubmodule_dyadic_le (N : ℕ) (hN : 0 < N) :
    p1W1pSubmodule N hN ≤ p1W1pSubmodule (2 * N) (by omega) := by
  rintro _ ⟨q, rfl⟩
  let q' : lagrangeFESubmodule unitSquareOpen (uniformTriCells (2 * N) (by omega)) 1 :=
    ⟨q.1, lagrangeFESubmodule_uniformTriCells_dyadic_le N hN 1 q.2⟩
  refine ⟨q', W1p.ext_value (Lp.ext ?_)⟩
  filter_upwards [value_p1ToW1pL_ae (2 * N) (by omega) q', value_p1ToW1pL_ae N hN q] with
    _ h1 h2
  exact h1.trans h2.symm

/-- Zero-mean conforming `W^{1,2}` `P₁` spaces are nested under dyadic refinement `N ↦ 2 * N`. -/
theorem p1W1pZeroMeanSubmodule_dyadic_le (N : ℕ) (hN : 0 < N) :
    p1W1pZeroMeanSubmodule N hN ≤ p1W1pZeroMeanSubmodule (2 * N) (by omega) :=
  inf_le_inf_right w1pZeroMeanSubmodule (p1W1pSubmodule_dyadic_le N hN)

/-- Every shifted coordinate function `x ↦ x k - c` belongs to the conforming `P₁` space. -/
theorem coord_mem_lagrange_one (N : ℕ) (hN : 0 < N) (k : Fin 2) (c : ℝ) :
    (fun x : Vec2 ↦ x k - c) ∈ lagrangeFESubmodule unitSquareOpen (uniformTriCells N hN) 1 := by
  refine polyFunSubmodule_le_lagrangeFESubmodule _ _ 1 ((mem_polyFunSubmodule_one_iff_affine _).mpr
    ⟨-c, EuclideanSpace.single k (1 : ℝ), fun x ↦ ?_⟩)
  rw [inner_eq_coord_sum]; fin_cases k <;> simp <;> ring

/-- Every constant function `x ↦ c` belongs to the conforming `P₁` space. -/
theorem const_mem_lagrange_one (N : ℕ) (hN : 0 < N) (c : ℝ) :
    (fun _ : Vec2 ↦ c) ∈ lagrangeFESubmodule unitSquareOpen (uniformTriCells N hN) 1 :=
  polyFunSubmodule_le_lagrangeFESubmodule _ _ 1
    ((mem_polyFunSubmodule_one_iff_affine _).mpr ⟨c, 0, fun _ ↦ by simp⟩)

/-- Positive zero-mean `P₁` Sobolev witness representing `x ↦ x 0 - 1 / 2`. -/
noncomputable def centeredCoordZeroW1p (N : ℕ) (hN : 0 < N) :
    TauCeti.W1p volume unitSquareOpens 2 :=
  p1ToW1pL N hN ⟨fun x ↦ x 0 - 1 / 2, coord_mem_lagrange_one N hN 0 (1 / 2)⟩

/-- Positive zero-mean `P₁` Sobolev witness representing `x ↦ x 1 - 1 / 2`. -/
noncomputable def centeredCoordOneW1p (N : ℕ) (hN : 0 < N) :
    TauCeti.W1p volume unitSquareOpens 2 :=
  p1ToW1pL N hN ⟨fun x ↦ x 1 - 1 / 2, coord_mem_lagrange_one N hN 1 (1 / 2)⟩

/-- Negative constant witness representing `x ↦ 1` in `p1W1pSubmodule N hN`. -/
noncomputable def constOneW1p (N : ℕ) (hN : 0 < N) :
    TauCeti.W1p volume unitSquareOpens 2 :=
  p1ToW1pL N hN ⟨fun _ ↦ 1, const_mem_lagrange_one N hN 1⟩

/-- The `W1p.value` of `centeredCoordZeroW1p N hN` equals `x ↦ x 0 - 1 / 2` a.e. on `(0, 1)²`. -/
theorem value_centeredCoordZeroW1p_ae (N : ℕ) (hN : 0 < N) :
    (W1p.value (centeredCoordZeroW1p N hN) : Vec2 → ℝ) =ᵐ[volume.restrict unitSquareOpen]
      fun x ↦ x 0 - 1 / 2 :=
  value_p1ToW1pL_ae N hN _

/-- The `W1p.value` of `centeredCoordOneW1p N hN` equals `x ↦ x 1 - 1 / 2` a.e. on `(0, 1)²`. -/
theorem value_centeredCoordOneW1p_ae (N : ℕ) (hN : 0 < N) :
    (W1p.value (centeredCoordOneW1p N hN) : Vec2 → ℝ) =ᵐ[volume.restrict unitSquareOpen]
      fun x ↦ x 1 - 1 / 2 :=
  value_p1ToW1pL_ae N hN _

private lemma gradient_coord_sub_ae {u : TauCeti.W1p volume unitSquareOpens 2} (k : Fin 2)
    (hval : (W1p.value u : Vec2 → ℝ) =ᵐ[volume.restrict unitSquareOpen] fun x ↦ x k - 1 / 2) :
    (W1p.gradient u : Vec2 → Vec2) =ᵐ[volume.restrict unitSquareOpen]
      fun _ ↦ EuclideanSpace.single k (1 : ℝ) := by
  let g : Vec2 := EuclideanSpace.single k (1 : ℝ)
  have hfd : ∀ x : Vec2, HasFDerivAt (fun y : Vec2 ↦ y k - 1 / 2) (innerSL ℝ g) x := fun x ↦ by
    rw [show (fun y : Vec2 ↦ y k - 1 / 2) = fun y ↦ (-(1 / 2 : ℝ)) + innerSL ℝ g y from
      funext fun y ↦ by
        rw [innerSL_apply_apply, inner_eq_coord_sum]; fin_cases k <;> simp [g] <;> ring]
    exact ((innerSL ℝ g).hasFDerivAt).const_add (-(1 / 2 : ℝ))
  have hfdeq : fderiv ℝ (fun y : Vec2 ↦ y k - 1 / 2) = fun _ ↦ innerSL ℝ g :=
    funext fun x ↦ (hfd x).fderiv
  have hweak : HasWeakFDerivOn volume unitSquareOpens (fun x : Vec2 ↦ x k - 1 / 2)
      (fun _ ↦ innerSL ℝ g) :=
    (hasWeakFDerivOn_of_differentiableOn
      (by rw [hfdeq]
          exact (continuousOn_const : ContinuousOn (fun _ : Vec2 ↦ innerSL ℝ g)
            (unitSquareOpens : Set Vec2)).locallyIntegrableOn (μ := volume)
            unitSquareOpens.isOpen.measurableSet)
      fun x _ ↦ (hfd x).differentiableAt).congr_ae_deriv (ae_of_all _ fun x ↦ (hfd x).fderiv)
  filter_upwards [(W1p.hasWeakFDerivOn u).ae_eq (hweak.congr_ae hval.symm)] with _ hx
  exact innerSL_inj.mp hx

/-- The weak gradient of `centeredCoordZeroW1p N hN` equals `(1, 0)` a.e. on `(0, 1)²`. -/
theorem gradient_centeredCoordZeroW1p_ae (N : ℕ) (hN : 0 < N) :
    (W1p.gradient (centeredCoordZeroW1p N hN) : Vec2 → Vec2) =ᵐ[volume.restrict unitSquareOpen]
      fun _ ↦ vec2 1 0 := by
  have heq : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = vec2 1 0 := by
    ext k; fin_cases k <;> simp [vec2_zero, vec2_one]
  simpa only [heq] using gradient_coord_sub_ae 0 (value_centeredCoordZeroW1p_ae N hN)

/-- The weak gradient of `centeredCoordOneW1p N hN` equals `(0, 1)` a.e. on `(0, 1)²`. -/
theorem gradient_centeredCoordOneW1p_ae (N : ℕ) (hN : 0 < N) :
    (W1p.gradient (centeredCoordOneW1p N hN) : Vec2 → Vec2) =ᵐ[volume.restrict unitSquareOpen]
      fun _ ↦ vec2 0 1 := by
  have heq : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = vec2 0 1 := by
    ext k; fin_cases k <;> simp [vec2_zero, vec2_one]
  simpa only [heq] using gradient_coord_sub_ae 1 (value_centeredCoordOneW1p_ae N hN)

private noncomputable def unitSquareMeasEquiv : Vec2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))

private lemma measurePreserving_unitSquareMeasEquiv :
    MeasurePreserving unitSquareMeasEquiv (volume : Measure Vec2) (volume.prod volume) :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma setIntegral_unitSquareOpen_eq_iterated (F : ℝ → ℝ → ℝ)
    (hF : IntegrableOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) :
    ∫ x in unitSquareOpen, F (x 0) (x 1) ∂(volume : Measure Vec2) =
      ∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, F x₀ x₁ := by
  have hpre : unitSquareMeasEquiv ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = unitSquareOpen := by
    ext x; simp [unitSquareMeasEquiv, unitSquareOpen_def]
  have hpush : ∫ x in unitSquareMeasEquiv ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1),
        (fun p : ℝ × ℝ ↦ F p.1 p.2) (unitSquareMeasEquiv x) ∂(volume : Measure Vec2) =
      ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, F p.1 p.2 ∂(volume.prod volume) :=
    measurePreserving_unitSquareMeasEquiv.setIntegral_preimage_emb
      unitSquareMeasEquiv.measurableEmbedding (fun p : ℝ × ℝ ↦ F p.1 p.2) _
  rw [show ∫ x in unitSquareOpen, F (x 0) (x 1) ∂(volume : Measure Vec2) =
      ∫ x in unitSquareMeasEquiv ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1),
        (fun p : ℝ × ℝ ↦ F p.1 p.2) (unitSquareMeasEquiv x) ∂(volume : Measure Vec2) by
          rw [hpre]; rfl,
    hpush, setIntegral_prod (fun p : ℝ × ℝ ↦ F p.1 p.2) hF,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  refine intervalIntegral.integral_congr fun x₀ _ ↦ ?_
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]

private lemma integrableOn_prod_Ioo_of_continuousOn {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
  (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

private lemma integral_affine_seg (α β c d : ℝ) :
    ∫ x in c..d, (α + β * x) = α * (d - c) + β * (d ^ 2 - c ^ 2) / 2 := by
  have hi : IntervalIntegrable (fun x : ℝ ↦ β * x) volume c d :=
    (continuous_const.mul continuous_id).intervalIntegrable c d
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable c d) hi,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

/-- `centeredCoordZeroW1p N hN` belongs to `p1W1pZeroMeanSubmodule N hN`. -/
theorem centeredCoordZeroW1p_mem_p1W1pZeroMeanSubmodule (N : ℕ) (hN : 0 < N) :
    centeredCoordZeroW1p N hN ∈ p1W1pZeroMeanSubmodule N hN := by
  refine mem_p1W1pZeroMeanSubmodule_iff.mpr ⟨⟨_, rfl⟩, ?_⟩
  rw [integral_congr_ae (value_centeredCoordZeroW1p_ae N hN),
    setIntegral_unitSquareOpen_eq_iterated (fun x₀ _ ↦ x₀ - 1 / 2)
      (integrableOn_prod_Ioo_of_continuousOn (F := fun x₀ _ ↦ x₀ - 1 / 2)
        (continuous_fst.sub continuous_const).continuousOn)]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
  rw [show (fun x₀ : ℝ ↦ x₀ - 1 / 2) = fun x₀ ↦ (-(1 / 2 : ℝ)) + 1 * x₀ from
    funext fun _ ↦ by ring, integral_affine_seg]
  norm_num

/-- `centeredCoordZeroW1p N hN` is nonzero in `TauCeti.W1p volume unitSquareOpens 2`. -/
theorem centeredCoordZeroW1p_ne_zero (N : ℕ) (hN : 0 < N) : centeredCoordZeroW1p N hN ≠ 0 := by
  intro h0
  have hval := (ker_p1ToW1pL N hN _).mp h0 (show vec2 1 0 ∈ unitSquareClosed by
    rw [mem_unitSquareClosed_iff, vec2_zero, vec2_one]; norm_num)
  simp only [vec2_zero, Pi.zero_apply] at hval; norm_num at hval

/-- `centeredCoordOneW1p N hN` belongs to `p1W1pZeroMeanSubmodule N hN`. -/
theorem centeredCoordOneW1p_mem_p1W1pZeroMeanSubmodule (N : ℕ) (hN : 0 < N) :
    centeredCoordOneW1p N hN ∈ p1W1pZeroMeanSubmodule N hN := by
  refine mem_p1W1pZeroMeanSubmodule_iff.mpr ⟨⟨_, rfl⟩, ?_⟩
  rw [integral_congr_ae (value_centeredCoordOneW1p_ae N hN),
    setIntegral_unitSquareOpen_eq_iterated (fun _ x₁ ↦ x₁ - 1 / 2)
      (integrableOn_prod_Ioo_of_continuousOn (F := fun _ x₁ ↦ x₁ - 1 / 2)
        (continuous_snd.sub continuous_const).continuousOn)]
  have hinner : ∫ x₁ in (0 : ℝ)..1, (x₁ - 1 / 2) = 0 := by
    rw [show (fun x₁ : ℝ ↦ x₁ - 1 / 2) = fun x₁ ↦ (-(1 / 2 : ℝ)) + 1 * x₁ from
      funext fun _ ↦ by ring, integral_affine_seg]
    norm_num
  simp only [hinner, intervalIntegral.integral_zero]

/-- `centeredCoordOneW1p N hN` is nonzero in `TauCeti.W1p volume unitSquareOpens 2`. -/
theorem centeredCoordOneW1p_ne_zero (N : ℕ) (hN : 0 < N) : centeredCoordOneW1p N hN ≠ 0 := by
  intro h0
  have hval := (ker_p1ToW1pL N hN _).mp h0 (show vec2 0 1 ∈ unitSquareClosed by
    rw [mem_unitSquareClosed_iff, vec2_zero, vec2_one]; norm_num)
  simp only [vec2_one, Pi.zero_apply] at hval; norm_num at hval

/-- `constOneW1p N hN` coincides with the constant Sobolev function `W1p.const 1`. -/
@[simp]
theorem constOneW1p_eq_const (N : ℕ) (hN : 0 < N) :
    constOneW1p N hN = (W1p.const 1 : TauCeti.W1p volume unitSquareOpens 2) := by
  apply W1p.ext_value; rw [W1p.value_const]; apply Lp.ext
  have hval : (W1p.value (constOneW1p N hN) : Vec2 → ℝ) =ᵐ[volume.restrict unitSquareOpens]
      fun _ ↦ 1 := value_p1ToW1pL_ae N hN _
  filter_upwards [hval,
    Lp.coeFn_const (2 : ENNReal) (volume.restrict (unitSquareOpens : Set Vec2)) (1 : ℝ)] with
    _ h1 h2
  rw [h1, h2]; rfl

/-- Negative witness: `constOneW1p N hN` lies in `p1W1pSubmodule N hN`, yet fails membership in
`p1W1pZeroMeanSubmodule N hN`. -/
theorem constOneW1p_mem_p1W1pSubmodule_notMem_zeroMean (N : ℕ) (hN : 0 < N) :
    constOneW1p N hN ∈ p1W1pSubmodule N hN ∧ constOneW1p N hN ∉ p1W1pZeroMeanSubmodule N hN := by
  refine ⟨⟨_, rfl⟩, fun hzm ↦ ?_⟩
  rw [mem_p1W1pZeroMeanSubmodule_iff, constOneW1p_eq_const, W1p.value_const] at hzm
  have hint : ∫ x in unitSquareOpen,
      (Lp.const (2 : ENNReal) (volume.restrict (unitSquareOpens : Set Vec2)) (1 : ℝ)) x = 1 := by
    rw [← coe_unitSquareOpens, integral_congr_ae (Lp.coeFn_const (2 : ENNReal)
      (volume.restrict (unitSquareOpens : Set Vec2)) (1 : ℝ)), coe_unitSquareOpens]
    simp only [Function.const_apply]
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, volume_unitSquareOpen,
      ENNReal.toReal_one]
  linarith [hzm.2]

private lemma intervalIntegral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Ioo a b, f x = g x) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma intervalIntegrable_of_eqOn_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) (h : ∀ x ∈ Ioo a b, f x = g x) :
    IntervalIntegrable f volume a b := by
  refine hg.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
  filter_upwards [volume.ae_ne b] with x hxb hx
  rw [uIoc_of_le hab] at hx
  exact (h x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩).symm

private lemma integral_poly_zero_one (c₀ c₁ c₂ c₃ : ℝ) :
    ∫ x in (0 : ℝ)..1, (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) =
      c₀ + c₁ / 2 + c₂ / 3 + c₃ / 4 := by
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun x : ℝ ↦ c₁ * x) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have h3 : IntervalIntegrable (fun x : ℝ ↦ c₂ * x ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
  have h4 : IntervalIntegrable (fun x : ℝ ↦ c₃ * x ^ 3) volume 0 1 :=
    (continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add ((h1.add h2).add h3) h4,
    intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow 2, integral_pow 3]
  ring

private lemma n1_mem_lower_upper_interior {h1 : (0 : ℕ) < 1} {x₀ x₁ : ℝ}
    (hx0 : x₀ ∈ Ioo (0 : ℝ) 1) :
    (x₁ ∈ Ioo 0 x₀ → vec2 x₀ x₁ ∈ interior (lowerTri 1 h1 0 0).closedInterior) ∧
    (x₁ ∈ Ioo x₀ 1 → vec2 x₀ x₁ ∈ interior (upperTri 1 h1 0 0).closedInterior) :=
  ⟨fun hx1 ↦ (mem_interior_lowerTri_closedInterior_iff h1 0 0 (vec2 x₀ x₁)).mpr (by
      simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_one, zero_add, div_one, sub_zero,
        vec2_zero, vec2_one]
      exact ⟨hx0.1, hx0.2, hx1.1, hx1.2.trans hx0.2, hx1.2⟩),
   fun hx1 ↦ (mem_interior_upperTri_closedInterior_iff h1 0 0 (vec2 x₀ x₁)).mpr (by
      simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_one, zero_add, div_one, sub_zero,
        vec2_zero, vec2_one]
      exact ⟨hx0.1, hx0.2, hx0.1.trans hx1.1, hx1.2, hx1.1⟩)⟩

private lemma n1_gridPoint_eq (a b : ℕ) : gridPoint 1 a b = vec2 a b := by
  ext k; fin_cases k <;> simp [gridPoint_zero, gridPoint_one]

private lemma integrableOn_prod_Ioo_of_unitSquareOpen {F : ℝ → ℝ → ℝ}
    (hF : IntegrableOn (fun x : Vec2 ↦ F (x 0) (x 1)) unitSquareOpen) :
    IntegrableOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  have hpre : unitSquareMeasEquiv ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = unitSquareOpen := by
    ext x; simp [unitSquareMeasEquiv, unitSquareOpen_def]
  exact (measurePreserving_unitSquareMeasEquiv.integrableOn_comp_preimage
    unitSquareMeasEquiv.measurableEmbedding).mp
    (by rw [hpre]; exact hF.congr_fun (fun _ _ ↦ rfl) measurableSet_unitSquareOpen)

private lemma n1_q_vals {h1 : (0 : ℕ) < 1}
    (q₀ : lagrangeFESubmodule unitSquareOpen (uniformTriCells 1 h1) 1) :
    let a := (q₀ : Vec2 → ℝ) (vec2 0 0); let b := (q₀ : Vec2 → ℝ) (vec2 1 0)
    let c := (q₀ : Vec2 → ℝ) (vec2 0 1); let d := (q₀ : Vec2 → ℝ) (vec2 1 1)
    (∀ x₀ x₁ : ℝ, x₀ ∈ Ioo (0 : ℝ) 1 → x₁ ∈ Ioo 0 x₀ →
      (q₀ : Vec2 → ℝ) (vec2 x₀ x₁) = a + (b - a) * x₀ + (d - b) * x₁ ∧
        ⟪vec2 1 0, p1WeakGrad 1 h1 q₀ (vec2 x₀ x₁)⟫_ℝ = b - a) ∧
    (∀ x₀ x₁ : ℝ, x₀ ∈ Ioo (0 : ℝ) 1 → x₁ ∈ Ioo x₀ 1 →
      (q₀ : Vec2 → ℝ) (vec2 x₀ x₁) = a + (d - c) * x₀ + (c - a) * x₁ ∧
        ⟪vec2 1 0, p1WeakGrad 1 h1 q₀ (vec2 x₀ x₁)⟫_ℝ = d - c) := by
  intro a b c d
  obtain ⟨pL, hpL, hqpL⟩ := q₀.2.2 _ ⟨lowerTri 1 h1 0 0, lowerTri_mem_uniformTriMesh h1 0 0, rfl⟩
  obtain ⟨pU, hpU, hqpU⟩ := q₀.2.2 _ ⟨upperTri 1 h1 0 0, upperTri_mem_uniformTriMesh h1 0 0, rfl⟩
  refine ⟨fun x₀ x₁ hx0 hx1 ↦ ⟨?_, ?_⟩, fun x₀ x₁ hx0 hx1 ↦ ⟨?_, ?_⟩⟩
  · rw [hqpL (interior_subset ((n1_mem_lower_upper_interior hx0).1 hx1)),
      eq_on_lowerTri_of_poly h1 0 0 hpL hqpL (vec2 x₀ x₁), lowerTriGrad, Fin.val_zero, zero_add,
      n1_gridPoint_eq, n1_gridPoint_eq, n1_gridPoint_eq, Nat.cast_zero, Nat.cast_one, vec2_sub,
      inner_vec2]
    dsimp only [a, b, d]; ring
  · rw [p1WeakGrad_eq_on_interior_lowerTri h1 q₀.2 0 0 ((n1_mem_lower_upper_interior hx0).1 hx1),
      Fin.val_zero, zero_add, n1_gridPoint_eq, n1_gridPoint_eq, n1_gridPoint_eq,
      Nat.cast_zero, Nat.cast_one, inner_vec2]
    dsimp only [a, b]; ring
  · rw [hqpU (interior_subset ((n1_mem_lower_upper_interior hx0).2 hx1)),
      eq_on_upperTri_of_poly h1 0 0 hpU hqpU (vec2 x₀ x₁), upperTriGrad, Fin.val_zero, zero_add,
      n1_gridPoint_eq, n1_gridPoint_eq, n1_gridPoint_eq, Nat.cast_zero, Nat.cast_one, vec2_sub,
      inner_vec2]
    dsimp only [a, c, d]; ring
  · rw [p1WeakGrad_eq_on_interior_upperTri h1 q₀.2 0 0 ((n1_mem_lower_upper_interior hx0).2 hx1),
      Fin.val_zero, zero_add, n1_gridPoint_eq, n1_gridPoint_eq, n1_gridPoint_eq,
      Nat.cast_zero, Nat.cast_one, inner_vec2]
    dsimp only [c, d]; ring

private lemma n1_poisson_lhs {h1 : (0 : ℕ) < 1}
    (q₀ : lagrangeFESubmodule unitSquareOpen (uniformTriCells 1 h1) 1)
    (hL_int : IntegrableOn
      (fun x : Vec2 ↦ ⟪vec2 1 0, p1WeakGrad 1 h1 q₀ (vec2 (x 0) (x 1))⟫_ℝ) unitSquareOpen) :
    ∫ x in unitSquareOpen, ⟪vec2 1 0, p1WeakGrad 1 h1 q₀ x⟫_ℝ =
      ((q₀ : Vec2 → ℝ) (vec2 1 0) + (q₀ : Vec2 → ℝ) (vec2 1 1) -
        (q₀ : Vec2 → ℝ) (vec2 0 0) - (q₀ : Vec2 → ℝ) (vec2 0 1)) / 2 := by
  obtain ⟨hlow, hup⟩ := n1_q_vals q₀
  rw [show (fun x : Vec2 ↦ ⟪vec2 1 0, p1WeakGrad 1 h1 q₀ x⟫_ℝ) =
      fun x ↦ (fun x₀ x₁ ↦ ⟪vec2 1 0, p1WeakGrad 1 h1 q₀ (vec2 x₀ x₁)⟫_ℝ) (x 0) (x 1) from
      funext fun x ↦ by dsimp only; rw [vec2_eta],
    setIntegral_unitSquareOpen_eq_iterated
      (fun x₀ x₁ ↦ ⟪vec2 1 0, p1WeakGrad 1 h1 q₀ (vec2 x₀ x₁)⟫_ℝ)
      (integrableOn_prod_Ioo_of_unitSquareOpen
        (F := fun x₀ x₁ ↦ ⟪vec2 1 0, p1WeakGrad 1 h1 q₀ (vec2 x₀ x₁)⟫_ℝ) hL_int)]
  have hinner : ∀ x₀ ∈ Ioo (0 : ℝ) 1,
      ∫ x₁ in (0 : ℝ)..1, ⟪vec2 1 0, p1WeakGrad 1 h1 q₀ (vec2 x₀ x₁)⟫_ℝ =
        ((q₀ : Vec2 → ℝ) (vec2 1 0) - (q₀ : Vec2 → ℝ) (vec2 0 0)) * x₀ +
          ((q₀ : Vec2 → ℝ) (vec2 1 1) - (q₀ : Vec2 → ℝ) (vec2 0 1)) * (1 - x₀) :=
    fun x₀ hx0 ↦ by
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_eqOn_Ioo hx0.1.le (continuous_const.intervalIntegrable 0 x₀)
            (fun x₁ hx1 ↦ (hlow x₀ x₁ hx0 hx1).2))
          (intervalIntegrable_of_eqOn_Ioo hx0.2.le (continuous_const.intervalIntegrable x₀ 1)
            (fun x₁ hx1 ↦ (hup x₀ x₁ hx0 hx1).2)),
        intervalIntegral_congr_Ioo hx0.1.le (fun x₁ hx1 ↦ (hlow x₀ x₁ hx0 hx1).2),
        intervalIntegral_congr_Ioo hx0.2.le (fun x₁ hx1 ↦ (hup x₀ x₁ hx0 hx1).2),
        intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
      ring
  rw [intervalIntegral_congr_Ioo zero_le_one hinner,
    show (fun x₀ : ℝ ↦ ((q₀ : Vec2 → ℝ) (vec2 1 0) - (q₀ : Vec2 → ℝ) (vec2 0 0)) * x₀ +
          ((q₀ : Vec2 → ℝ) (vec2 1 1) - (q₀ : Vec2 → ℝ) (vec2 0 1)) * (1 - x₀)) =
      fun x₀ ↦ ((q₀ : Vec2 → ℝ) (vec2 1 1) - (q₀ : Vec2 → ℝ) (vec2 0 1)) +
        (((q₀ : Vec2 → ℝ) (vec2 1 0) - (q₀ : Vec2 → ℝ) (vec2 0 0)) -
          ((q₀ : Vec2 → ℝ) (vec2 1 1) - (q₀ : Vec2 → ℝ) (vec2 0 1))) * x₀ +
        0 * x₀ ^ 2 + 0 * x₀ ^ 3 from funext fun _ ↦ by ring,
    integral_poly_zero_one]
  ring

private lemma n1_poisson_rhs {h1 : (0 : ℕ) < 1}
    (q₀ : lagrangeFESubmodule unitSquareOpen (uniformTriCells 1 h1) 1) :
    ∫ x in unitSquareOpen, (12 * (x 0 - 1 / 2)) * (q₀ : Vec2 → ℝ) x =
      ((q₀ : Vec2 → ℝ) (vec2 1 0) + (q₀ : Vec2 → ℝ) (vec2 1 1) -
        (q₀ : Vec2 → ℝ) (vec2 0 0) - (q₀ : Vec2 → ℝ) (vec2 0 1)) / 2 := by
  let a := (q₀ : Vec2 → ℝ) (vec2 0 0); let b := (q₀ : Vec2 → ℝ) (vec2 1 0)
  let c := (q₀ : Vec2 → ℝ) (vec2 0 1); let d := (q₀ : Vec2 → ℝ) (vec2 1 1)
  obtain ⟨hlow, hup⟩ := n1_q_vals q₀
  have hq_cont : ContinuousOn (q₀ : Vec2 → ℝ) unitSquareClosed := by
    simpa [closure_unitSquareOpen] using q₀.2.1
  have hv_cont : Continuous (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun k ↦ by fin_cases k <;> [exact continuous_fst; exact continuous_snd])
  have hRHS_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ (12 * (p.1 - 1 / 2)) * (q₀ : Vec2 → ℝ) (vec2 p.1 p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    ((continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn).mul
      (hq_cont.comp hv_cont.continuousOn fun _ hp ↦ ⟨hp.1, hp.2⟩)
  rw [show (fun x : Vec2 ↦ (12 * (x 0 - 1 / 2)) * (q₀ : Vec2 → ℝ) x) =
      fun x ↦ (fun x₀ x₁ ↦ (12 * (x₀ - 1 / 2)) * (q₀ : Vec2 → ℝ) (vec2 x₀ x₁)) (x 0) (x 1) from
      funext fun x ↦ by dsimp only; rw [vec2_eta],
    setIntegral_unitSquareOpen_eq_iterated
      (fun x₀ x₁ ↦ (12 * (x₀ - 1 / 2)) * (q₀ : Vec2 → ℝ) (vec2 x₀ x₁))
      (integrableOn_prod_Ioo_of_continuousOn
        (F := fun x₀ x₁ ↦ (12 * (x₀ - 1 / 2)) * (q₀ : Vec2 → ℝ) (vec2 x₀ x₁)) hRHS_cont)]
  have hinner : ∀ x₀ ∈ Ioo (0 : ℝ) 1,
      ∫ x₁ in (0 : ℝ)..1, (12 * (x₀ - 1 / 2)) * (q₀ : Vec2 → ℝ) (vec2 x₀ x₁) =
        12 * (x₀ - 1 / 2) * ((a + c) / 2 + (d - c) * x₀ +
          (b - d + c - a) / 2 * x₀ ^ 2) := fun x₀ hx0 ↦ by
    have hint_line : IntervalIntegrable (fun x₁ : ℝ ↦ (q₀ : Vec2 → ℝ) (vec2 x₀ x₁)) volume 0 1 :=
      (hq_cont.comp (hv_cont.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (show MapsTo (fun x₁ : ℝ ↦ (x₀, x₁)) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
          from fun _ hx1 ↦ ⟨Ioo_subset_Icc_self hx0, hx1⟩))
        (fun _ hx1 ↦ ⟨Ioo_subset_Icc_self hx0, hx1⟩)).intervalIntegrable_of_Icc zero_le_one
    have hx0_mem : x₀ ∈ uIcc (0 : ℝ) 1 := uIcc_of_le (zero_le_one' ℝ) ▸ Ioo_subset_Icc_self hx0
    rw [intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint_line.mono_set (uIcc_subset_uIcc left_mem_uIcc hx0_mem))
        (hint_line.mono_set (uIcc_subset_uIcc hx0_mem right_mem_uIcc)),
      intervalIntegral_congr_Ioo hx0.1.le (fun x₁ hx1 ↦ (hlow x₀ x₁ hx0 hx1).1),
      intervalIntegral_congr_Ioo hx0.2.le (fun x₁ hx1 ↦ (hup x₀ x₁ hx0 hx1).1),
      show (fun x₁ : ℝ ↦ a + (b - a) * x₀ + (d - b) * x₁) =
        fun x₁ ↦ (a + (b - a) * x₀) + (d - b) * x₁ from rfl,
      show (fun x₁ : ℝ ↦ a + (d - c) * x₀ + (c - a) * x₁) =
        fun x₁ ↦ (a + (d - c) * x₀) + (c - a) * x₁ from rfl,
      integral_affine_seg, integral_affine_seg]
    ring
  rw [intervalIntegral_congr_Ioo zero_le_one hinner,
    show (fun x₀ : ℝ ↦ 12 * (x₀ - 1 / 2) * ((a + c) / 2 + (d - c) * x₀ +
          (b - d + c - a) / 2 * x₀ ^ 2)) =
      fun x₀ ↦ (-3 * (a + c)) + (6 * (a + c) - 6 * (d - c)) * x₀ +
        (12 * (d - c) - 3 * (b - d + c - a)) * x₀ ^ 2 +
        (6 * (b - d + c - a)) * x₀ ^ 3 from funext fun _ ↦ by ring,
    integral_poly_zero_one]
  ring

/-- **Exact `N = 1` discrete Poisson identity**: for every `q ∈ p1W1pSubmodule 1 (by norm_num)`,
`∫_{(0, 1)²} ⟪∇(x₀ - 1/2), ∇q⟫ = ∫_{(0, 1)²} 12 (x₀ - 1/2) q(x)`. Both integrals equal
`(q(1, 0) + q(1, 1) - q(0, 0) - q(0, 1)) / 2`. -/
theorem integral_inner_gradient_centeredCoordZeroW1p_one
    (q : TauCeti.W1p volume unitSquareOpens 2) (hq : q ∈ p1W1pSubmodule 1 (by norm_num)) :
    ∫ x in unitSquareOpen,
        ⟪W1p.gradient (centeredCoordZeroW1p 1 (by norm_num)) x, W1p.gradient q x⟫_ℝ =
      ∫ x in unitSquareOpen, (12 * (x 0 - 1 / 2)) * W1p.value q x := by
  have h1 : (0 : ℕ) < 1 := by norm_num
  obtain ⟨q₀, hq₀⟩ := hq
  have hq_val : (W1p.value q : Vec2 → ℝ) =ᵐ[volume.restrict unitSquareOpen] q₀ := by
    rw [← hq₀]; exact value_p1ToW1pL_ae 1 h1 q₀
  have hq_grad : (W1p.gradient q : Vec2 → Vec2) =ᵐ[volume.restrict unitSquareOpen]
      p1WeakGrad 1 h1 q₀ := by
    rw [← hq₀]; exact gradient_p1ToW1pL_ae_eq_p1WeakGrad 1 h1 q₀
  have hLHS_ae : ∫ x in unitSquareOpen,
        ⟪W1p.gradient (centeredCoordZeroW1p 1 h1) x, W1p.gradient q x⟫_ℝ =
      ∫ x in unitSquareOpen, ⟪vec2 1 0, p1WeakGrad 1 h1 q₀ x⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [gradient_centeredCoordZeroW1p_ae 1 h1, hq_grad] with x hx1 hx2; rw [hx1, hx2]
  have hRHS_ae : ∫ x in unitSquareOpen, (12 * (x 0 - 1 / 2)) * W1p.value q x =
      ∫ x in unitSquareOpen, (12 * (x 0 - 1 / 2)) * (q₀ : Vec2 → ℝ) x := by
    refine integral_congr_ae ?_; filter_upwards [hq_val] with x hx; rw [hx]
  have hL_int : IntegrableOn (fun x : Vec2 ↦ ⟪vec2 1 0, p1WeakGrad 1 h1 q₀ (vec2 (x 0) (x 1))⟫_ℝ)
      unitSquareOpen :=
    (((Lp.memLp (W1p.gradient q)).const_inner (vec2 1 0)).integrable one_le_two).congr
      (hq_grad.mono fun x hx ↦ by dsimp only; rw [hx, vec2_eta])
  rw [hLHS_ae, hRHS_ae, n1_poisson_lhs q₀ hL_int, n1_poisson_rhs q₀]

end DyadicAndWitnesses

end FiniteElement.TaylorHood
