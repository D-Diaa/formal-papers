module

public import PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.CellProjection

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Logic.Equiv.Fin.Rotate
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Auto-Stabilized Bubbles, Separated Edge Lines, and Gradient Stability in Weak Galerkin

This module develops auto-stabilized interior and nonconvex edge polynomial bubble functions and
cell-wise gradient stability on simple planar polygonal finite elements `T : PolygonalElement N`
(`3 ≤ N`):

1. **Auto-stabilized interior and nonconvex edge bubbles**:
   `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.interiorBubble`
   (degree `2 * N`, vanishing on `∂T` and strictly positive on `B(x₀, ρ h_T / 2)`),
   `nonconvexEdgeBubble` (degree `2 * N - 2`, vanishing on all edges `e_j` with `j ≠ i`), and
   `HasSeparatedEdgeLines poly hT δ`.
2. **Cell-wise gradient stability (Wang 2025, Lemma 4.1)**:
   `exists_cell_grad_le_discreteWeakGrad` bounding `‖∇v_0‖_{T°}^2 ≤ C ‖∇_{w,r,T} v‖_{T°}^2`
   uniformly in `r ≥ 2 * N + k - 1` for `v_0 ∈ P_k(ℝ²)` without convexity assumptions on `T`.
3. **Non-vacuity witness**: `hasSeparatedEdgeLines_dartPolygon` verifying separated edge lines
   on the nonconvex 4-vertex dart quadrilateral `dartPolygon`.

## Main declarations

* `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.interiorBubble`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.interiorBubble_mem_polyFunSubmodule`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.continuous_interiorBubble`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.interiorBubble_eq_zero_on_edge`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.pow_le_interiorBubble_of_mem_half_ball`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.interiorBubble_pos_on_half_ball`.
* `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.nonconvexEdgeBubble`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.nonconvexEdgeBubble_mem_polyFunSubmodule`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.continuous_nonconvexEdgeBubble`,
  `nonconvexEdgeBubble_eq_zero_on_edge_of_ne`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.HasSeparatedEdgeLines`.
* `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.mul_mem_polyFunSubmodule`,
  `edgeSet_subset_closedBall_of_starBallRegular`,
  `normEdgeLinear_sq_le_four_of_mem_closedBall`.
* `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.exists_cell_grad_le_discreteWeakGrad`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.hasSeparatedEdgeLines_dartPolygon`.
-/

public section

open _root_.FiniteElement

namespace PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin

open MeasureTheory Set
open scoped InnerProductSpace

section Helpers

variable {N : ℕ}

private lemma setIntegral_add_fun {s : Set Vec2} {f g : Vec2 → ℝ}
    (hf : IntegrableOn f s volume) (hg : IntegrableOn g s volume) :
    (∫ x in s, f x + g x) = (∫ x in s, f x) + ∫ x in s, g x :=
  integral_add hf hg

private lemma setIntegral_sub_fun {s : Set Vec2} {f g : Vec2 → ℝ}
    (hf : IntegrableOn f s volume) (hg : IntegrableOn g s volume) :
    (∫ x in s, f x - g x) = (∫ x in s, f x) - ∫ x in s, g x :=
  integral_sub hf hg

private lemma intervalIntegral_add_fun {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1) :
    (∫ t in (0 : ℝ)..1, f t + g t) = (∫ t in (0 : ℝ)..1, f t) + ∫ t in (0 : ℝ)..1, g t :=
  intervalIntegral.integral_add hf hg

private lemma intervalIntegral_sub_fun {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1) :
    (∫ t in (0 : ℝ)..1, f t - g t) = (∫ t in (0 : ℝ)..1, f t) - ∫ t in (0 : ℝ)..1, g t :=
  intervalIntegral.integral_sub hf hg

private lemma integrableOn_cell_of_continuous (T : PolygonalElement N) {f : Vec2 → ℝ}
    (hf : Continuous f) : IntegrableOn f T.interiorSet volume :=
  hf.continuousOn.integrableOn_compact T.isBounded_interiorSet.isCompact_closure
    |>.mono_set subset_closure

private lemma continuous_of_mem_poly {k : ℕ} {p : Vec2 → ℝ}
    (hp : p ∈ Module.polyFunSubmodule Vec2 k) : Continuous p :=
  (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1.continuous


private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma continuous_vecPolyCell {T : PolygonalElement N} {hne : T.interiorSet.Nonempty}
    {r : ℕ} (χ : VecPolyCell T hne r) : Continuous χ.toFun := by
  have hmem := mem_vecPolySubmodule_iff.mp χ.mem_vecPoly
  have heq : χ.toFun = fun x ↦ (χ.toFun x 0) • EuclideanSpace.single 0 1 +
      (χ.toFun x 1) • EuclideanSpace.single 1 1 := funext fun x ↦ by
    ext i; fin_cases i <;> simp
  rw [heq]; exact ((continuous_of_mem_poly hmem.1).smul continuous_const).add
    ((continuous_of_mem_poly hmem.2).smul continuous_const)

end Helpers

/-! ### 3. Auto-Stabilized Interior and Nonconvex Edge Bubble Functions -/

section Bubbles

variable {N : ℕ}

/-- Pointwise product of scalar polynomials of degrees `≤ k₁` and `≤ k₂` has degree `≤ k₁ + k₂`. -/
theorem mul_mem_polyFunSubmodule {k₁ k₂ : ℕ} {f g : Vec2 → ℝ}
    (hf : f ∈ Module.polyFunSubmodule Vec2 k₁) (hg : g ∈ Module.polyFunSubmodule Vec2 k₂) :
    (fun x ↦ f x * g x) ∈ Module.polyFunSubmodule Vec2 (k₁ + k₂) := by
  let e := (Module.finBasis ℝ Vec2).equivFun
  obtain ⟨p, hp, hfp⟩ := (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mp hf
  obtain ⟨q, hq, hgq⟩ := (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mp hg
  refine (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mpr ⟨p * q, ?_, fun x ↦ ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree] at hp hq ⊢
    exact (MvPolynomial.totalDegree_mul p q).trans (Nat.add_le_add hp hq)
  · simp [hfp x, hgq x]

private lemma normEdgeLinear_mem_polyFunSubmodule (T : PolygonalElement N) (hT : ℝ) (j : Fin N) :
    T.normEdgeLinear hT j ∈ Module.polyFunSubmodule Vec2 1 := by
  have heq : T.normEdgeLinear hT j = fun x ↦ Polynomial.X.eval (T.normEdgeLinear hT j x) := by
    ext x; simp
  rw [heq]
  refine affine_comp_mem_polyFunSubmodule (Polynomial.mem_degreeLE.mpr Polynomial.degree_X_le)
    (T.normEdgeLinear hT j) ⟨-hT⁻¹ * ⟪T.poly j, T.outNormal j⟫_ℝ, hT⁻¹ • T.outNormal j, fun x ↦ ?_⟩
  rw [PolygonalElement.normEdgeLinear_def, inner_sub_left, inner_smul_right]; ring

private lemma finset_prod_sq_normEdgeLinear_mem_polyFunSubmodule (T : PolygonalElement N)
    (hT : ℝ) (s : Finset (Fin N)) :
    (fun x ↦ ∏ j ∈ s, (T.normEdgeLinear hT j x) ^ 2) ∈
      Module.polyFunSubmodule Vec2 (2 * s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, mul_zero]
    have heq : (fun _ : Vec2 ↦ (1 : ℝ)) = fun _ ↦ (Polynomial.C (1 : ℝ)).eval 0 := by ext; simp
    rw [heq]
    exact affine_comp_mem_polyFunSubmodule (Polynomial.mem_degreeLE.mpr Polynomial.degree_C_le)
      (fun _ ↦ (0 : ℝ)) ⟨0, 0, fun _ ↦ by simp⟩
  | @insert a s ha ih =>
    have h1 : (fun x ↦ (T.normEdgeLinear hT a x) ^ 2) ∈ Module.polyFunSubmodule Vec2 2 := by
      simpa [sq] using mul_mem_polyFunSubmodule
        (normEdgeLinear_mem_polyFunSubmodule T hT a) (normEdgeLinear_mem_polyFunSubmodule T hT a)
    have hprod : (fun x ↦ ∏ j ∈ insert a s, (T.normEdgeLinear hT j x) ^ 2) =
        fun x ↦ (T.normEdgeLinear hT a x) ^ 2 * ∏ j ∈ s, (T.normEdgeLinear hT j x) ^ 2 := by
      ext x; rw [Finset.prod_insert ha]
    rw [hprod, Finset.card_insert_of_notMem ha, show 2 * (s.card + 1) = 2 + 2 * s.card by ring]
    exact mul_mem_polyFunSubmodule h1 ih

/-- Auto-stabilized interior bubble function
`ψ_T(x) = ∏ j : Fin N, (T.normEdgeLinear hT j x)^2` of degree `2 * N`. -/
@[expose] noncomputable def interiorBubble (T : PolygonalElement N) (hT : ℝ) (x : Vec2) : ℝ :=
  ∏ j : Fin N, (T.normEdgeLinear hT j x) ^ 2

theorem interiorBubble_def (T : PolygonalElement N) (hT : ℝ) (x : Vec2) :
    interiorBubble T hT x = ∏ j : Fin N, (T.normEdgeLinear hT j x) ^ 2 := rfl

theorem interiorBubble_nonneg (T : PolygonalElement N) (hT : ℝ) (x : Vec2) :
    0 ≤ interiorBubble T hT x := Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

/-- `interiorBubble T hT` lies in `Module.polyFunSubmodule Vec2 (2 * N)`. -/
theorem interiorBubble_mem_polyFunSubmodule (T : PolygonalElement N) (hT : ℝ) :
    interiorBubble T hT ∈ Module.polyFunSubmodule Vec2 (2 * N) := by
  have heq : interiorBubble T hT = fun x ↦ ∏ j ∈ Finset.univ, (T.normEdgeLinear hT j x) ^ 2 := rfl
  rw [heq]; simpa using finset_prod_sq_normEdgeLinear_mem_polyFunSubmodule T hT Finset.univ

/-- Continuity of the auto-stabilized interior bubble function `interiorBubble T hT`. -/
@[fun_prop]
theorem continuous_interiorBubble (T : PolygonalElement N) (hT : ℝ) :
    Continuous (interiorBubble T hT) :=
  continuous_of_mem_poly (interiorBubble_mem_polyFunSubmodule T hT)

/-- `interiorBubble T hT` vanishes identically on every edge of `T`. -/
theorem interiorBubble_eq_zero_on_edge (T : PolygonalElement N) (hT : ℝ) (i : Fin N)
    {x : Vec2} (hx : x ∈ T.poly.edgeSet ℝ i) :
    interiorBubble T hT x = 0 := by
  rw [interiorBubble_def]
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (by rw [T.normEdgeLinear_eq_zero_on_edge hT i hx, sq, mul_zero])

/-- Quantitative lower bound `(ρ / 2) ^ (2 * N) ≤ interiorBubble T hT x` on
`Metric.ball x₀ ((ρ / 2) * hT)`. -/
theorem pow_le_interiorBubble_of_mem_half_ball {T : PolygonalElement N} {x₀ : Vec2}
    {hT ρ : ℝ} (hreg : IsStarBallRegular T x₀ hT ρ)
    {x : Vec2} (hx : x ∈ Metric.ball x₀ ((ρ / 2) * hT)) :
    (ρ / 2) ^ (2 * N) ≤ interiorBubble T hT x := by
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hhT : 0 < hT := hreg.hT_pos; have hρ : 0 < ρ := hreg.ρ_pos
  have hfactor : ∀ j : Fin N, (ρ / 2) ^ 2 ≤ (T.normEdgeLinear hT j x) ^ 2 := by
    intro j
    have hdecomp : ⟪x - T.poly j, T.outNormal j⟫_ℝ =
        ⟪x - x₀, T.outNormal j⟫_ℝ - ⟪T.poly j - x₀, T.outNormal j⟫_ℝ := by
      have hv : x - T.poly j = (x - x₀) - (T.poly j - x₀) := by abel
      rw [hv, inner_sub_left]
    have hcs : ⟪x - x₀, T.outNormal j⟫_ℝ ≤ (ρ / 2) * hT := by
      calc ⟪x - x₀, T.outNormal j⟫_ℝ ≤ |⟪x - x₀, T.outNormal j⟫_ℝ| := le_abs_self _
        _ ≤ ‖x - x₀‖ * ‖T.outNormal j‖ := abs_real_inner_le_norm _ _
        _ = ‖x - x₀‖ := by rw [T.norm_outNormal j, mul_one]
        _ ≤ (ρ / 2) * hT := hx.le
    have halt : ρ * hT ≤ ⟪T.poly j - x₀, T.outNormal j⟫_ℝ := hreg.edge_altitude_ge j
    have hneg : T.normEdgeLinear hT j x ≤ -(ρ / 2) := by
      rw [PolygonalElement.normEdgeLinear_def, hdecomp]
      have hnum : ⟪x - x₀, T.outNormal j⟫_ℝ - ⟪T.poly j - x₀, T.outNormal j⟫_ℝ ≤
          -((ρ / 2) * hT) := by linarith
      calc hT⁻¹ * (⟪x - x₀, T.outNormal j⟫_ℝ - ⟪T.poly j - x₀, T.outNormal j⟫_ℝ)
        _ ≤ hT⁻¹ * (-((ρ / 2) * hT)) := mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hhT.le)
        _ = -(ρ / 2) := by field_simp [hhT.ne']
    have habs : ρ / 2 ≤ |T.normEdgeLinear hT j x| := le_abs.mpr (Or.inr (by linarith))
    calc (ρ / 2) ^ 2 ≤ |T.normEdgeLinear hT j x| ^ 2 := pow_le_pow_left₀ (by positivity) habs 2
      _ = (T.normEdgeLinear hT j x) ^ 2 := sq_abs _
  rw [interiorBubble_def, show 2 * N = N * 2 by ring, pow_mul]
  have hprod : ∏ _j : Fin N, (ρ / 2) ^ 2 ≤ ∏ j : Fin N, (T.normEdgeLinear hT j x) ^ 2 :=
    finset_prod_le_prod Finset.univ (fun _ _ ↦ by positivity) (fun j _ ↦ hfactor j)
  have hconst : ∏ _j : Fin N, (ρ / 2) ^ 2 = ((ρ / 2) ^ N) ^ 2 := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm N 2]
  exact hconst ▸ hprod

/-- On a star-ball-regular element `T`, `interiorBubble T hT` is strictly positive throughout the
half-inscribed ball `Metric.ball x₀ ((ρ / 2) * hT)`. -/
theorem interiorBubble_pos_on_half_ball {T : PolygonalElement N} {x₀ : Vec2} {hT ρ : ℝ}
    (hreg : IsStarBallRegular T x₀ hT ρ)
    {x : Vec2} (hx : x ∈ Metric.ball x₀ ((ρ / 2) * hT)) :
    0 < interiorBubble T hT x := by
  have hρ : 0 < ρ := hreg.ρ_pos
  exact lt_of_lt_of_le (by positivity) (pow_le_interiorBubble_of_mem_half_ball hreg hx)

/-- Auto-stabilized nonconvex edge bubble function
`ψ_{e_i}(x) = ∏ j ∈ Finset.univ.erase i, (T.normEdgeLinear hT j x)^2` of degree `2 * N - 2`. -/
@[expose] noncomputable def nonconvexEdgeBubble (T : PolygonalElement N) (hT : ℝ)
    (i : Fin N) (x : Vec2) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (T.normEdgeLinear hT j x) ^ 2

theorem nonconvexEdgeBubble_def (T : PolygonalElement N) (hT : ℝ) (i : Fin N) (x : Vec2) :
    nonconvexEdgeBubble T hT i x =
      ∏ j ∈ Finset.univ.erase i, (T.normEdgeLinear hT j x) ^ 2 := rfl

theorem nonconvexEdgeBubble_nonneg (T : PolygonalElement N) (hT : ℝ) (i : Fin N) (x : Vec2) :
    0 ≤ nonconvexEdgeBubble T hT i x := Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

/-- `nonconvexEdgeBubble T hT i` lies in `Module.polyFunSubmodule Vec2 (2 * N - 2)`. -/
theorem nonconvexEdgeBubble_mem_polyFunSubmodule (T : PolygonalElement N) (hT : ℝ) (i : Fin N) :
    nonconvexEdgeBubble T hT i ∈ Module.polyFunSubmodule Vec2 (2 * N - 2) := by
  have hcard : 2 * (Finset.univ.erase i).card = 2 * N - 2 := by
    simp only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have heq : nonconvexEdgeBubble T hT i =
      fun x ↦ ∏ j ∈ Finset.univ.erase i, (T.normEdgeLinear hT j x) ^ 2 := rfl
  rw [← hcard, heq]
  exact finset_prod_sq_normEdgeLinear_mem_polyFunSubmodule T hT (Finset.univ.erase i)

/-- Continuity of the auto-stabilized nonconvex edge bubble function
`nonconvexEdgeBubble T hT i`. -/
@[fun_prop]
theorem continuous_nonconvexEdgeBubble (T : PolygonalElement N) (hT : ℝ) (i : Fin N) :
    Continuous (nonconvexEdgeBubble T hT i) :=
  continuous_of_mem_poly (nonconvexEdgeBubble_mem_polyFunSubmodule T hT i)

/-- `nonconvexEdgeBubble T hT i` vanishes identically on every edge `j ≠ i`. -/
theorem nonconvexEdgeBubble_eq_zero_on_edge_of_ne (T : PolygonalElement N) (hT : ℝ)
    {i j : Fin N} (hij : j ≠ i) {x : Vec2} (hx : x ∈ T.poly.edgeSet ℝ j) :
    nonconvexEdgeBubble T hT i x = 0 := by
  rw [nonconvexEdgeBubble_def]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)
    (by rw [T.normEdgeLinear_eq_zero_on_edge hT j hx, sq, mul_zero])

/-- Non-collinear edge separation condition on a polygon `poly` at scale `hT` with separation
parameter `δ > 0`: for every pair of distinct edges `i ≠ j`, the normalized distance from the
supporting line of edge `j` attains at least `δ` on edge `i`. -/
@[expose] def HasSeparatedEdgeLines (poly : Polygon Vec2 N) (hT δ : ℝ) : Prop :=
  0 < δ ∧ ∀ i j : Fin N, i ≠ j →
    δ ≤ supNormOn (poly.edgeSet ℝ i) (fun x ↦ hT⁻¹ * |edgeLineFunc poly j x|)

theorem hasSeparatedEdgeLines_def (poly : Polygon Vec2 N) (hT δ : ℝ) :
    HasSeparatedEdgeLines poly hT δ ↔
      0 < δ ∧ ∀ i j : Fin N, i ≠ j →
        δ ≤ supNormOn (poly.edgeSet ℝ i) (fun x ↦ hT⁻¹ * |edgeLineFunc poly j x|) := Iff.rfl

end Bubbles

/-! ### 4. Cell-Wise Stability and Discrete Weak Gradient Norm Equivalence -/

section NormEquivalence

variable {N : ℕ}

private lemma mem_edgeSet_segment (poly : Polygon Vec2 N) (i : Fin N) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • poly i + t • poly (finRotate N i) ∈ poly.edgeSet ℝ i := by
  rw [Polygon.edgeSet]; refine ⟨t, ht, ?_⟩; rw [AffineMap.lineMap_apply_module']; module

private lemma fderiv_coord_mem_polyFunSubmodule {k : ℕ} {p : Vec2 → ℝ}
    (hp : p ∈ Module.polyFunSubmodule Vec2 k) (m : Fin 2) :
    (fun x ↦ fderiv ℝ p x (EuclideanSpace.single m 1)) ∈
      Module.polyFunSubmodule Vec2 (k - 1) := by
  obtain ⟨P, hP, hpP⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hp
  rw [MvPolynomial.mem_restrictTotalDegree] at hP
  refine Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨MvPolynomial.pderiv m P, ?_, fun x ↦ ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree]
    exact (MvPolynomial.totalDegree_pderiv_le m P).trans (Nat.sub_le_sub_right hP 1)
  · have hpeq : p = fun y : Vec2 ↦ MvPolynomial.eval y.ofLp P := funext hpP
    rw [hpeq]; exact MvPolynomial.fderiv_eval_euclidean_single P x m

private lemma homothety_image_closedBall (x₀ : Vec2) {hT : ℝ} (hhT : 0 < hT) {R : ℝ} :
    homothetyAffineEquiv x₀ hhT.ne' '' Metric.closedBall 0 R = Metric.closedBall x₀ (R * hT) := by
  ext x; simp only [mem_image, Metric.mem_closedBall, dist_eq_norm, homothetyAffineEquiv_apply]
  constructor
  · rintro ⟨u, hu, rfl⟩; rw [sub_zero] at hu
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hhT.le, mul_comm R]
    exact mul_le_mul_of_nonneg_left hu hhT.le
  · intro hx; refine ⟨hT⁻¹ • (x - x₀), ?_, ?_⟩
    · rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hhT.le)]
      calc hT⁻¹ * ‖x - x₀‖ ≤ hT⁻¹ * (R * hT) := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hhT.le)
        _ = R := by field_simp [hhT.ne']
    · rw [smul_smul, mul_inv_cancel₀ hhT.ne', one_smul, add_sub_cancel]

private lemma volume_real_homothety_image (x₀ : Vec2) {hT : ℝ} (hhT : 0 < hT) (s : Set Vec2) :
    volume.real (homothetyAffineEquiv x₀ hhT.ne' '' s) = hT ^ 2 * volume.real s := by
  let A := homothetyAffineEquiv x₀ hhT.ne'
  rw [Measure.real, Measure.real]
  have htr : A '' s = (fun y ↦ -(A 0) + y) ⁻¹' ((A.linear : Vec2 →ₗ[ℝ] Vec2) '' s) := by
    ext z; constructor
    · rintro ⟨u, hu, rfl⟩; refine ⟨u, hu, ?_⟩
      have hv := A.map_vadd (0 : Vec2) u; rw [vadd_eq_add, add_zero, vadd_eq_add] at hv
      change A.linear u = -(A 0) + A u; rw [hv]; abel
    · rintro ⟨u, hu, hzu⟩; refine ⟨u, hu, ?_⟩
      have hv := A.map_vadd (0 : Vec2) u; rw [vadd_eq_add, add_zero, vadd_eq_add] at hv
      change A.linear u = -(A 0) + z at hzu; rw [hv]
      have : A 0 + A.linear u = A 0 + (-(A 0) + z) := congrArg (A 0 + ·) hzu
      simpa [add_comm] using this
  have hdet : |LinearMap.det (A.linear : Vec2 →ₗ[ℝ] Vec2)| = hT ^ 2 := by
    have hlin : (A.linear : Vec2 →ₗ[ℝ] Vec2) = hT • LinearMap.id := by
      ext u i
      have h0 := A.map_vadd (0 : Vec2) u; rw [vadd_eq_add, add_zero, vadd_eq_add] at h0
      have h2 : A.linear u = A u - A 0 := by rw [h0, add_sub_cancel_right]
      simpa [A, homothetyAffineEquiv_apply] using congrArg (fun v : Vec2 ↦ v i) h2
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      abs_of_nonneg (pow_nonneg hhT.le 2)]
  rw [htr, measure_preimage_add, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), hdet]

private lemma integral_poly_le_integral_half_ball (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C_eq > 0, ∀ {N : ℕ} {T : PolygonalElement N} {x₀ : Vec2} {hT : ℝ},
      IsStarBallRegular T x₀ hT ρ →
      ∀ p ∈ Module.polyFunSubmodule Vec2 k,
        (∫ x in T.interiorSet, p x ^ 2) ≤
          C_eq * ∫ x in Metric.ball x₀ ((ρ / 2) * hT), p x ^ 2 := by
  let KHat : Set Vec2 := Metric.closedBall 0 1
  let Kρ2 : Set Vec2 := Metric.closedBall 0 (ρ / 2)
  have hKρ2_comp : IsCompact Kρ2 := isCompact_closedBall 0 (ρ / 2)
  have hKρ2_int : (interior Kρ2).Nonempty :=
    ⟨0, interior_closedBall (0 : Vec2) (half_pos hρ).ne' ▸ Metric.mem_ball_self (half_pos hρ)⟩
  obtain ⟨C_L1, hC_L1, hsup_L1⟩ :=
    exists_supNormOn_le_integral_abs_polyFunSubmodule_affine (volume : Measure Vec2) (2 * k)
      measurableSet_closedBall hKρ2_comp hKρ2_int
  have _ : CompactSpace KHat := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have _ : CompactSpace Kρ2 := isCompact_iff_compactSpace.mp hKρ2_comp
  let P := Module.polyFunSubmodule Vec2 k
  let e : (Fin (Module.finrank ℝ P) → ℝ) ≃ₗ[ℝ] P := (Module.finBasis ℝ P).equivFun.symm
  let ιρ : (Fin (Module.finrank ℝ P) → ℝ) →ₗ[ℝ] C(Kρ2, ℝ) :=
    (polyFunRestrictLM k Kρ2).comp e.toLinearMap
  let ι1 : (Fin (Module.finrank ℝ P) → ℝ) →ₗ[ℝ] C(KHat, ℝ) :=
    (polyFunRestrictLM k KHat).comp e.toLinearMap
  have hιρ_inj : Function.Injective ιρ := fun v₁ v₂ hv ↦ e.injective <| Subtype.ext <|
    sub_eq_zero.mp <| polyFunSubmodule_eq_zero_of_eqOn_zero hKρ2_int (e v₁ - e v₂).2 fun x hx ↦
      sub_eq_zero.mpr (DFunLike.congr_fun hv ⟨x, hx⟩)
  obtain ⟨cρ, _, hcρ_anti⟩ := ιρ.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hιρ_inj)
  obtain ⟨M1, hM1_pos, hM1_bound⟩ := ι1.toContinuousLinearMap.bound
  let C_ball : ℝ := M1 * (cρ : ℝ)
  let C_eq : ℝ := volume.real KHat * C_ball ^ 2 * C_L1 * (volume.real Kρ2)⁻¹ + 1
  refine ⟨C_eq, by positivity, fun {N} {T} {x₀} {hT} hreg p hp ↦ ?_⟩
  have hhT : 0 < hT := hreg.hT_pos
  let A := homothetyAffineEquiv x₀ hhT.ne'
  have hA_Kρ2 : A '' Kρ2 = Metric.closedBall x₀ ((ρ / 2) * hT) := homothety_image_closedBall x₀ hhT
  have hA_KHat : A '' KHat = Metric.closedBall x₀ hT := by
    simpa [A, KHat] using homothety_image_closedBall x₀ hhT (R := 1)
  let q : Vec2 → ℝ := p ∘ A
  have hq : q ∈ Module.polyFunSubmodule Vec2 k := by
    let e0 := (Module.finBasis ℝ Vec2).equivFun.toAffineEquiv
    obtain ⟨r, hr, hpr⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv e0).mp hp
    exact (Module.mem_polyFunSubmodule_iff_of_affineEquiv (A.trans e0)).mpr
      ⟨r, hr, fun u ↦ hpr (A u)⟩
  have hsup_p_le : supNormOn (Metric.closedBall x₀ hT) p ≤
      C_ball * supNormOn (Metric.closedBall x₀ ((ρ / 2) * hT)) p := by
    rw [← hA_KHat, supNormOn_image_comp, ← hA_Kρ2, supNormOn_image_comp]
    let v := e.symm ⟨q, hq⟩; have hev : e v = ⟨q, hq⟩ := e.apply_symm_apply ⟨q, hq⟩
    have h1 : supNormOn KHat q = ‖ι1 v‖ := by
      simpa [ι1, hev] using
        supNormOn_eq_norm_continuousMap (polyFunRestrictLM k KHat ⟨q, hq⟩) fun _ ↦ rfl
    have h2 : supNormOn Kρ2 q = ‖ιρ v‖ := by
      simpa [ιρ, hev] using
        supNormOn_eq_norm_continuousMap (polyFunRestrictLM k Kρ2 ⟨q, hq⟩) fun _ ↦ rfl
    rw [h1, h2]
    calc ‖ι1 v‖ ≤ M1 * ‖v‖ := by simpa using hM1_bound v
      _ ≤ M1 * ((cρ : ℝ) * ‖ιρ v‖) := by
          have hv := hcρ_anti.le_mul_dist v 0; simp only [dist_zero_right, map_zero] at hv
          exact mul_le_mul_of_nonneg_left hv hM1_pos.le
      _ = C_ball * ‖ιρ v‖ := by ring
  have hp2 : (fun x ↦ p x ^ 2) ∈ Module.polyFunSubmodule Vec2 (2 * k) := by
    rw [show 2 * k = k + k by ring]; simpa [sq] using mul_mem_polyFunSubmodule hp hp
  have hL1_bound := hsup_L1 A (fun x ↦ p x ^ 2) hp2 0
  rw [volume_real_homothety_image x₀ hhT Kρ2, hA_Kρ2] at hL1_bound
  simp only [sub_zero] at hL1_bound
  have hp_cont : Continuous p := continuous_of_mem_poly hp
  have hcb_int : IntegrableOn (fun x ↦ |p x ^ 2|) (Metric.closedBall x₀ ((ρ / 2) * hT)) volume :=
    ((hp_cont.pow 2).abs).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hball_le : (∫ x in Metric.closedBall x₀ ((ρ / 2) * hT), |p x ^ 2|) ≤
      ∫ x in Metric.ball x₀ ((ρ / 2) * hT), p x ^ 2 := by
    have hdisj : Disjoint (Metric.ball x₀ ((ρ / 2) * hT)) (Metric.sphere x₀ ((ρ / 2) * hT)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ (Metric.mem_ball.mp hx1).ne (Metric.mem_sphere.mp hx2)
    rw [← Metric.ball_union_sphere, setIntegral_union hdisj Metric.isClosed_sphere.measurableSet
      (hcb_int.mono_set Metric.ball_subset_closedBall)
      (hcb_int.mono_set Metric.sphere_subset_closedBall),
      setIntegral_measure_zero _ (volume.addHaar_sphere x₀ ((ρ / 2) * hT)), add_zero]
    exact (setIntegral_congr_fun measurableSet_ball fun x _ ↦ abs_of_nonneg (sq_nonneg (p x))).le
  have hsq_sup : (supNormOn (Metric.closedBall x₀ ((ρ / 2) * hT)) p) ^ 2 ≤
      supNormOn (Metric.closedBall x₀ ((ρ / 2) * hT)) (fun x ↦ p x ^ 2) := by
    have hbdd2 : BddAbove ((fun x ↦ |p x ^ 2|) '' Metric.closedBall x₀ ((ρ / 2) * hT)) :=
      ((isCompact_closedBall _ _).image (continuous_abs.comp (hp_cont.pow 2))).bddAbove
    have hle1 : supNormOn (Metric.closedBall x₀ ((ρ / 2) * hT)) p ≤
        Real.sqrt (supNormOn (Metric.closedBall x₀ ((ρ / 2) * hT)) (fun x ↦ p x ^ 2)) :=
      supNormOn_le_of_forall ⟨x₀, Metric.mem_closedBall_self (by positivity)⟩ fun x hx ↦
        Real.le_sqrt_of_sq_le (by simpa [abs_pow] using abs_apply_le_supNormOn hbdd2 hx)
    calc (supNormOn (Metric.closedBall x₀ ((ρ / 2) * hT)) p) ^ 2
      _ ≤ (Real.sqrt (supNormOn (Metric.closedBall x₀ ((ρ / 2) * hT)) (fun x ↦ p x ^ 2))) ^ 2 :=
          pow_le_pow_left₀ (supNormOn_nonneg _) hle1 2
      _ = supNormOn (Metric.closedBall x₀ ((ρ / 2) * hT)) (fun x ↦ p x ^ 2) :=
          Real.sq_sqrt (supNormOn_nonneg _)
  have hsup_L1_cb : supNormOn (Metric.closedBall x₀ ((ρ / 2) * hT)) (fun y ↦ p y ^ 2) ≤
      C_L1 * (hT ^ 2 * volume.real Kρ2)⁻¹ *
        ∫ y in Metric.closedBall x₀ ((ρ / 2) * hT), |p y ^ 2| :=
    supNormOn_le_of_forall ⟨x₀, Metric.mem_closedBall_self (by positivity)⟩ hL1_bound
  have hvol_T : volume.real T.interiorSet ≤ hT ^ 2 * volume.real KHat := by
    calc volume.real T.interiorSet
      _ ≤ volume.real (Metric.closedBall x₀ hT) :=
          measureReal_mono (hreg.subset_ball.trans Metric.ball_subset_closedBall)
            (isCompact_closedBall _ _).measure_lt_top.ne
      _ = hT ^ 2 * volume.real KHat := by
          rw [← hA_KHat]; exact volume_real_homothety_image x₀ hhT KHat
  have hint_ball_nonneg : 0 ≤ ∫ x in Metric.ball x₀ ((ρ / 2) * hT), p x ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  calc ∫ x in T.interiorSet, p x ^ 2
    _ ≤ ∫ _ in T.interiorSet, (C_ball ^ 2 * C_L1 * (hT ^ 2 * volume.real Kρ2)⁻¹ *
          ∫ y in Metric.ball x₀ ((ρ / 2) * hT), p y ^ 2) := by
        refine setIntegral_mono_on (integrableOn_cell_of_continuous T (hp_cont.pow 2))
          (integrableOn_const T.isBounded_interiorSet.measure_lt_top.ne)
          T.isOpen_interiorSet.measurableSet fun x hx ↦ ?_
        have hbdd_cb : BddAbove ((fun y ↦ |p y|) '' Metric.closedBall x₀ hT) :=
          ((isCompact_closedBall _ _).image (continuous_abs.comp hp_cont)).bddAbove
        have hpx : |p x| ≤ supNormOn (Metric.closedBall x₀ hT) p :=
          abs_apply_le_supNormOn hbdd_cb (Metric.ball_subset_closedBall (hreg.subset_ball hx))
        calc p x ^ 2 = |p x| ^ 2 := (sq_abs _).symm
          _ ≤ (supNormOn (Metric.closedBall x₀ hT) p) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hpx 2
          _ ≤ (C_ball * supNormOn (Metric.closedBall x₀ ((ρ / 2) * hT)) p) ^ 2 :=
              pow_le_pow_left₀ (supNormOn_nonneg _) hsup_p_le 2
          _ = C_ball ^ 2 * (supNormOn (Metric.closedBall x₀ ((ρ / 2) * hT)) p) ^ 2 := by ring
          _ ≤ C_ball ^ 2 * supNormOn (Metric.closedBall x₀ ((ρ / 2) * hT)) (fun y ↦ p y ^ 2) :=
              mul_le_mul_of_nonneg_left hsq_sup (sq_nonneg _)
          _ ≤ C_ball ^ 2 * (C_L1 * (hT ^ 2 * volume.real Kρ2)⁻¹ *
                ∫ y in Metric.closedBall x₀ ((ρ / 2) * hT), |p y ^ 2|) :=
              mul_le_mul_of_nonneg_left hsup_L1_cb (sq_nonneg _)
          _ ≤ C_ball ^ 2 * (C_L1 * (hT ^ 2 * volume.real Kρ2)⁻¹ *
                ∫ y in Metric.ball x₀ ((ρ / 2) * hT), p y ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hball_le (by positivity))
                (sq_nonneg _)
          _ = C_ball ^ 2 * C_L1 * (hT ^ 2 * volume.real Kρ2)⁻¹ *
                ∫ y in Metric.ball x₀ ((ρ / 2) * hT), p y ^ 2 := by ring
    _ = volume.real T.interiorSet * (C_ball ^ 2 * C_L1 * (hT ^ 2 * volume.real Kρ2)⁻¹ *
          ∫ y in Metric.ball x₀ ((ρ / 2) * hT), p y ^ 2) := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ (hT ^ 2 * volume.real KHat) * (C_ball ^ 2 * C_L1 * (hT ^ 2 * volume.real Kρ2)⁻¹ *
          ∫ y in Metric.ball x₀ ((ρ / 2) * hT), p y ^ 2) :=
        mul_le_mul_of_nonneg_right hvol_T (by positivity)
    _ ≤ C_eq * ∫ y in Metric.ball x₀ ((ρ / 2) * hT), p y ^ 2 := by
        have hcancel : (hT ^ 2 * volume.real KHat) *
            (C_ball ^ 2 * C_L1 * (hT ^ 2 * volume.real Kρ2)⁻¹) =
            volume.real KHat * C_ball ^ 2 * C_L1 * (volume.real Kρ2)⁻¹ := by
          rw [mul_inv]; calc (hT ^ 2 * volume.real KHat) *
                (C_ball ^ 2 * C_L1 * ((hT ^ 2)⁻¹ * (volume.real Kρ2)⁻¹))
            _ = (hT ^ 2 * (hT ^ 2)⁻¹) *
                  (volume.real KHat * C_ball ^ 2 * C_L1 * (volume.real Kρ2)⁻¹) := by ring
            _ = volume.real KHat * C_ball ^ 2 * C_L1 * (volume.real Kρ2)⁻¹ := by
                rw [mul_inv_cancel₀ (pow_ne_zero 2 hhT.ne'), one_mul]
        dsimp [C_eq]; nlinarith

private lemma lineMap_eq_convexCombo (a b : Vec2) (t : ℝ) :
    AffineMap.lineMap a b t = (1 - t) • a + t • b := by
  rw [AffineMap.lineMap_apply_module']; module

private lemma seg_mem_edgeSet_uIcc (poly : Polygon Vec2 N) (i : Fin N) {t : ℝ}
    (ht : t ∈ uIcc (0 : ℝ) 1) :
    (1 - t) • poly i + t • poly (finRotate N i) ∈ poly.edgeSet ℝ i := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one] at ht
  exact mem_edgeSet_segment poly i ht'

private lemma continuous_edge_seg (T : PolygonalElement N) (i : Fin N) :
    Continuous (fun t : ℝ ↦ (1 - t) • T.poly i + t • T.poly (finRotate N i)) :=
  ((continuous_const.sub continuous_id').smul continuous_const).add
    (continuous_id'.smul continuous_const)

private lemma isCompact_edgeSet (poly : Polygon Vec2 N) (j : Fin N) :
    IsCompact (poly.edgeSet ℝ j) := by
  have heq : poly.edgeSet ℝ j =
      (fun t : ℝ ↦ (1 - t) • poly j + t • poly (finRotate N j)) '' Icc 0 1 := by
    ext y; simp only [Polygon.edgeSet, mem_image]
    exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, by rw [← h, lineMap_eq_convexCombo]⟩,
      fun ⟨t, ht, h⟩ ↦ ⟨t, ht, by rw [← h, lineMap_eq_convexCombo]⟩⟩
  rw [heq]; exact isCompact_Icc.image
    (((continuous_const.sub continuous_id').smul continuous_const).add
      (continuous_id'.smul continuous_const))

/-- Every edge of a star-ball-regular polygon `T` lies inside `Metric.closedBall x₀ hT`. -/
theorem edgeSet_subset_closedBall_of_starBallRegular {T : PolygonalElement N} {x₀ : Vec2}
    {hT ρ : ℝ} (hreg : IsStarBallRegular T x₀ hT ρ) (i : Fin N) :
    T.poly.edgeSet ℝ i ⊆ Metric.closedBall x₀ hT := by
  have hmid_mem : ∀ t ∈ Ioo (0 : ℝ) 1,
      (1 - t) • T.poly i + t • T.poly (finRotate N i) ∈ Metric.closedBall x₀ hT := by
    intro t ht; by_contra hnot
    set z₀ : Vec2 := (1 - t) • T.poly i + t • T.poly (finRotate N i)
    let Kother : Set Vec2 :=
      Metric.closedBall x₀ hT ∪ ⋃ j ∈ Finset.univ.erase i, T.poly.edgeSet ℝ j
    have hKother_closed : IsClosed Kother := Metric.isClosed_closedBall.union
      (isClosed_biUnion_finset fun j _ ↦ (isCompact_edgeSet T.poly j).isClosed)
    have hz₀_not : z₀ ∉ Kother := by
      simp only [Kother, mem_union, Finset.mem_erase, Finset.mem_univ, and_true, mem_iUnion,
        exists_prop, not_or, not_exists, not_and]
      refine ⟨hnot, fun j hji hmem ↦ ?_⟩
      rcases T.isSimple.eq_vertex_of_mem_edgeSet hji.symm
        (mem_edgeSet_segment T.poly i (Ioo_subset_Icc_self ht)) hmem with ⟨hj, hzv⟩ | ⟨_, hzv⟩
      · have hdiff : z₀ - T.poly (finRotate N i) =
            (t - 1) • (T.poly (finRotate N i) - T.poly i) := by simp only [z₀]; module
        have hzv' : z₀ = T.poly (finRotate N i) := hj ▸ hzv
        rw [hzv', sub_self] at hdiff
        rcases smul_eq_zero.mp hdiff.symm with h1 | h2
        · exact (sub_ne_zero.mpr ht.2.ne) h1
        · exact (T.isSimple.hasNondegenerateEdges i).symm (sub_eq_zero.mp h2)
      · have hdiff : z₀ - T.poly i = t • (T.poly (finRotate N i) - T.poly i) := by
          simp only [z₀]; module
        have hzero : z₀ - T.poly i = 0 := sub_eq_zero.mpr hzv
        rw [hzero] at hdiff
        rcases smul_eq_zero.mp hdiff.symm with h1 | h2
        · exact ht.1.ne' h1
        · exact (T.isSimple.hasNondegenerateEdges i).symm (sub_eq_zero.mp h2)
    obtain ⟨ε, hε_pos, hball_disj⟩ := Metric.isOpen_iff.mp hKother_closed.isOpen_compl z₀ hz₀_not
    let b : ContDiffBump z₀ :=
      { rIn := ε / 2, rOut := ε, rIn_pos := half_pos hε_pos, rIn_lt_rOut := half_lt_self hε_pos }
    let Φ : Vec2 → Vec2 := fun x ↦ b x • T.outNormal i
    have hΦ_cd : ContDiff ℝ 1 Φ := b.contDiff.smul contDiff_const
    have hgg := integral_divVec_eq_sum_edgeIntegral T hΦ_cd
    have hzero_vol : (∫ x in T.interiorSet, divVec Φ x) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hev_zero : Φ =ᶠ[nhds x] 0 := by
        filter_upwards [T.isOpen_interiorSet.mem_nhds hx] with y hy
        have hy_not_ball : y ∉ Metric.ball z₀ ε := fun hyb ↦
          hball_disj hyb (Or.inl (Metric.ball_subset_closedBall (hreg.subset_ball hy)))
        have hb0 : b y = 0 := Function.notMem_support.mp (by rw [b.support_eq]; exact hy_not_ball)
        simp only [Φ, hb0, zero_smul, Pi.zero_apply]
      have hev0 : (fun y ↦ Φ y 0) =ᶠ[nhds x] 0 := hev_zero.mono fun y hy ↦ by
        dsimp only; rw [hy]; rfl
      have hev1 : (fun y ↦ Φ y 1) =ᶠ[nhds x] 0 := hev_zero.mono fun y hy ↦ by
        dsimp only; rw [hy]; rfl
      have hd0 : fderiv ℝ (fun y ↦ Φ y 0) x = 0 := hev0.fderiv_eq.trans (fderiv_const_apply 0)
      have hd1 : fderiv ℝ (fun y ↦ Φ y 1) x = 0 := hev1.fderiv_eq.trans (fderiv_const_apply 0)
      simp [divVec_def, hd0, hd1]
    have hpos_edge : 0 < ∑ j : Fin N, edgeIntegral T.poly j (fun x ↦ ⟪Φ x, T.outNormal j⟫_ℝ) := by
      have hother : ∀ j ∈ Finset.univ, j ≠ i →
          edgeIntegral T.poly j (fun x ↦ ⟪Φ x, T.outNormal j⟫_ℝ) = 0 := by
        intro j _ hji; rw [edgeIntegral_def]
        have hint0 : (∫ s in (0 : ℝ)..1,
            ⟪Φ ((1 - s) • T.poly j + s • T.poly (finRotate N j)), T.outNormal j⟫_ℝ) = 0 := by
          rw [intervalIntegral.integral_congr fun s hs ↦ ?_, intervalIntegral.integral_zero]
          have hnot_b : (1 - s) • T.poly j + s • T.poly (finRotate N j) ∉ Metric.ball z₀ ε :=
            fun hxb ↦ hball_disj hxb (Or.inr (mem_iUnion₂.mpr
              ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
               seg_mem_edgeSet_uIcc T.poly j hs⟩))
          have hb0 : b ((1 - s) • T.poly j + s • T.poly (finRotate N j)) = 0 :=
            Function.notMem_support.mp (by rw [b.support_eq]; exact hnot_b)
          dsimp only [Φ]; rw [hb0, zero_smul, inner_zero_left]
        rw [hint0, mul_zero]
      rw [Finset.sum_eq_single i hother (fun hi ↦ absurd (Finset.mem_univ i) hi), edgeIntegral_def]
      refine mul_pos (edgeLength_pos_of_isSimple T.isSimple i) ?_
      have heq_integrand : (fun s : ℝ ↦
          ⟪Φ ((1 - s) • T.poly i + s • T.poly (finRotate N i)), T.outNormal i⟫_ℝ) =
          fun s : ℝ ↦ b ((1 - s) • T.poly i + s • T.poly (finRotate N i)) := by
        ext s; simp only [Φ, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
          T.norm_outNormal i, one_pow, mul_one]
      rw [heq_integrand]
      have hz₀_seg : (1 - t) • T.poly i + t • T.poly (finRotate N i) = z₀ := rfl
      exact intervalIntegral.integral_pos zero_lt_one
        (b.continuous.comp (continuous_edge_seg T i)).continuousOn
        (fun _ _ ↦ b.nonneg) ⟨t, Ioo_subset_Icc_self ht, by
          rw [hz₀_seg]
          exact b.pos_of_mem_ball (Metric.mem_ball_self (by dsimp only [b]; positivity))⟩
    linarith
  intro x hx; rw [Polygon.edgeSet] at hx; rcases hx with ⟨t, ht, rfl⟩
  rw [lineMap_eq_convexCombo, ← closure_Ioo zero_ne_one] at *
  exact (Metric.isClosed_closedBall.preimage (continuous_edge_seg T i)).closure_subset_iff.mpr
    hmid_mem ht

/-- On `Metric.closedBall x₀ hT`, each normalized edge-line function satisfies
`T.normEdgeLinear hT j x ^ 2 ≤ 4`. -/
theorem normEdgeLinear_sq_le_four_of_mem_closedBall {T : PolygonalElement N} {x₀ : Vec2}
    {hT ρ : ℝ} (hreg : IsStarBallRegular T x₀ hT ρ) (j : Fin N)
    {x : Vec2} (hx : x ∈ Metric.closedBall x₀ hT) :
    (T.normEdgeLinear hT j x) ^ 2 ≤ 4 := by
  have hhT : 0 < hT := hreg.hT_pos
  have hpj : T.poly j ∈ Metric.closedBall x₀ hT :=
    edgeSet_subset_closedBall_of_starBallRegular hreg j
      (by simpa using mem_edgeSet_segment T.poly j (left_mem_Icc.mpr zero_le_one))
  rw [Metric.mem_closedBall, dist_eq_norm] at hx hpj
  have hpj' : ‖x₀ - T.poly j‖ ≤ hT := by rwa [norm_sub_rev]
  have habs : |T.normEdgeLinear hT j x| ≤ 2 := by
    rw [PolygonalElement.normEdgeLinear_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr hhT.le)]
    calc hT⁻¹ * |⟪x - T.poly j, T.outNormal j⟫_ℝ|
      _ ≤ hT⁻¹ * (‖x - T.poly j‖ * ‖T.outNormal j‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (inv_nonneg.mpr hhT.le)
      _ = hT⁻¹ * ‖x - T.poly j‖ := by rw [T.norm_outNormal j, mul_one]
      _ ≤ hT⁻¹ * (‖x - x₀‖ + ‖x₀ - T.poly j‖) := by
          gcongr; calc ‖x - T.poly j‖ = ‖(x - x₀) + (x₀ - T.poly j)‖ := by congr 1; abel
            _ ≤ ‖x - x₀‖ + ‖x₀ - T.poly j‖ := norm_add_le _ _
      _ ≤ hT⁻¹ * (hT + hT) := by gcongr
      _ = 2 := by field_simp [hhT.ne']; ring
  calc (T.normEdgeLinear hT j x) ^ 2 = |T.normEdgeLinear hT j x| ^ 2 := (sq_abs _).symm
    _ ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = 4 := by norm_num

private lemma vecPolyCell_inner_le_sqrt_mul_sqrt {T : PolygonalElement N}
    {hne : T.interiorSet.Nonempty} {r : ℕ} (φ ψ : VecPolyCell T hne r) :
    cellVecInner T φ.toFun ψ.toFun ≤
      Real.sqrt (cellVecNormSq T φ.toFun) * Real.sqrt (cellVecNormSq T ψ.toFun) := by
  have hinner := real_inner_le_norm φ ψ
  have hnorm_eq : ∀ χ : VecPolyCell T hne r, ‖χ‖ = Real.sqrt (cellVecNormSq T χ.toFun) := fun χ ↦ by
    rw [norm_eq_sqrt_real_inner, VecPolyCell.inner_eq_cellVecInner, cellVecInner_self_eq_normSq]
  rwa [VecPolyCell.inner_eq_cellVecInner, hnorm_eq, hnorm_eq] at hinner

/-- **Cell-wise gradient stability (Wang 2025, Lemma 4.1)**: for every `N ≥ 3`, `k : ℕ`, and
`ρ > 0`, there exists `C > 0` depending only on `N, k, ρ` such that for all `r ≥ 2 * N + k - 1`,
every star-ball-regular `T` with nonempty interior, and every weak function `v = {v_0, v_b}` with
`v_0 ∈ P_k(ℝ²)` and edge-integrable `v_b`, `‖∇v_0‖_{T°}^2 ≤ C ‖∇_{w,r,T} v‖_{T°}^2`. -/
theorem exists_cell_grad_le_discreteWeakGrad {N : ℕ} (_hN : 3 ≤ N) (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C > 0, ∀ {r : ℕ}, 2 * N + k - 1 ≤ r →
      ∀ {T : PolygonalElement N} {x₀ : Vec2} {hT : ℝ},
        IsStarBallRegular T x₀ hT ρ →
        ∀ (hne : T.interiorSet.Nonempty) {v : WeakFunction},
          v.val₀ ∈ Module.polyFunSubmodule Vec2 k →
          (∀ i : Fin N,
            IntervalIntegrable
              (fun t ↦ v.valB ((1 - t) • T.poly i + t • T.poly (finRotate N i)))
              volume 0 1) →
          cellVecNormSq T (gradVec v.val₀) ≤
            C * cellVecNormSq T (discreteWeakGrad hne r v).toFun := by
  by_cases hk0 : k = 0
  · subst hk0; refine ⟨1, zero_lt_one, fun {r} _ {T} {x₀} {hT} _ hne {v} hv₀ _ ↦ ?_⟩
    have hgrad0 : gradVec v.val₀ = 0 := by
      obtain ⟨Q, hQ, hvQ⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hv₀
      rw [MvPolynomial.mem_restrictTotalDegree] at hQ
      have hc : Q = MvPolynomial.C (Q.coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hQ)
      have hv_const : v.val₀ = fun _ ↦ Q.coeff 0 := funext fun y ↦ by
        rw [hvQ y, hc, MvPolynomial.eval_C]; simp
      ext x m; fin_cases m <;> simp [gradVec_def, hv_const]
    rw [hgrad0, cellVecNormSq_def]
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero, one_mul, ← cellVecInner_self_eq_normSq]
    exact cellVecInner_nonneg_self T (discreteWeakGrad hne r v).toFun
  · obtain ⟨C_eq, hC_eq_pos, hC_eq⟩ := integral_poly_le_integral_half_ball (k - 1) hρ
    let C : ℝ := ((4 : ℝ) ^ N * C_eq / (ρ / 2) ^ (2 * N)) ^ 2 + 1
    refine ⟨C, by positivity, fun {r} hr {T} {x₀} {hT} hreg hne {v} hv₀ hvB ↦ ?_⟩
    have hψ_mem := interiorBubble_mem_polyFunSubmodule T hT
    have hg0_mem := fderiv_coord_mem_polyFunSubmodule hv₀ 0
    have hg1_mem := fderiv_coord_mem_polyFunSubmodule hv₀ 1
    have hdeg_le : 2 * N + (k - 1) ≤ r := by omega
    let φ : VecPolyCell T hne r :=
      ⟨fun x ↦ interiorBubble T hT x • gradVec v.val₀ x,
        mem_vecPolySubmodule_iff.mpr
          ⟨Module.polyFunSubmodule_mono hdeg_le (mul_mem_polyFunSubmodule hψ_mem hg0_mem),
           Module.polyFunSubmodule_mono hdeg_le (mul_mem_polyFunSubmodule hψ_mem hg1_mem)⟩⟩
    have hv₀_cd : ContDiff ℝ 1 v.val₀ := (analyticOnNhd_of_mem_polyFunSubmodule hv₀).contDiff
    have hibp := inner_discreteWeakGrad_eq_grad_add_boundary hne r hv₀_cd hvB φ
    have hbdry_zero : ∑ i : Fin N, edgeIntegral T.poly i
        (fun x ↦ (v.valB x - v.val₀ x) * ⟪φ.toFun x, T.outNormal i⟫_ℝ) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [edgeIntegral_def]
      have hint0 : (∫ t in (0 : ℝ)..1,
          (fun x ↦ (v.valB x - v.val₀ x) * ⟪φ.toFun x, T.outNormal i⟫_ℝ)
            ((1 - t) • T.poly i + t • T.poly (finRotate N i))) = 0 := by
        rw [intervalIntegral.integral_congr fun t ht ↦ ?_, intervalIntegral.integral_zero]
        have hbub0 := interiorBubble_eq_zero_on_edge T hT i (seg_mem_edgeSet_uIcc T.poly i ht)
        dsimp only [φ]; rw [hbub0, zero_smul, inner_zero_left, mul_zero]
      rw [hint0, mul_zero]
    rw [hbdry_zero, add_zero] at hibp
    have hnorm_sq_split : (fun x ↦ ‖gradVec v.val₀ x‖ ^ 2) =
        fun x ↦ gradVec v.val₀ x 0 ^ 2 + gradVec v.val₀ x 1 ^ 2 := by
      ext x; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq]
    have hgrad_le_ball : cellVecNormSq T (gradVec v.val₀) ≤
        C_eq * ∫ x in Metric.ball x₀ ((ρ / 2) * hT), ‖gradVec v.val₀ x‖ ^ 2 := by
      have hiT0 : IntegrableOn (fun x ↦ gradVec v.val₀ x 0 ^ 2) T.interiorSet volume :=
        integrableOn_cell_of_continuous T ((continuous_of_mem_poly hg0_mem).pow 2)
      have hiT1 : IntegrableOn (fun x ↦ gradVec v.val₀ x 1 ^ 2) T.interiorSet volume :=
        integrableOn_cell_of_continuous T ((continuous_of_mem_poly hg1_mem).pow 2)
      have hiB0 : IntegrableOn (fun x ↦ gradVec v.val₀ x 0 ^ 2)
          (Metric.ball x₀ ((ρ / 2) * hT)) volume :=
        ((continuous_of_mem_poly hg0_mem).pow 2).continuousOn.integrableOn_compact
          (isCompact_closedBall _ _) |>.mono_set Metric.ball_subset_closedBall
      have hiB1 : IntegrableOn (fun x ↦ gradVec v.val₀ x 1 ^ 2)
          (Metric.ball x₀ ((ρ / 2) * hT)) volume :=
        ((continuous_of_mem_poly hg1_mem).pow 2).continuousOn.integrableOn_compact
          (isCompact_closedBall _ _) |>.mono_set Metric.ball_subset_closedBall
      rw [cellVecNormSq_def, hnorm_sq_split,
        setIntegral_add_fun hiT0 hiT1, setIntegral_add_fun hiB0 hiB1, mul_add]
      exact add_le_add (hC_eq hreg _ hg0_mem) (hC_eq hreg _ hg1_mem)
    have hball_sub : Metric.ball x₀ ((ρ / 2) * hT) ⊆ T.interiorSet :=
      (Metric.ball_subset_ball (by nlinarith [hreg.hT_pos, hreg.ρ_le_one])).trans hreg.ball_subset
    have hcont_grad_sq : Continuous (fun x ↦ ‖gradVec v.val₀ x‖ ^ 2) := by
      rw [hnorm_sq_split]; exact ((continuous_of_mem_poly hg0_mem).pow 2).add
        ((continuous_of_mem_poly hg1_mem).pow 2)
    have hint_ψgrad := integrableOn_cell_of_continuous T
      ((continuous_interiorBubble T hT).mul hcont_grad_sq)
    have hcoerc : (ρ / 2) ^ (2 * N) *
        (∫ x in Metric.ball x₀ ((ρ / 2) * hT), ‖gradVec v.val₀ x‖ ^ 2) ≤
        cellVecInner T (gradVec v.val₀) φ.toFun := by
      rw [cellVecInner_def]
      have heq : (fun x ↦ ⟪gradVec v.val₀ x, φ.toFun x⟫_ℝ) =
          fun x ↦ interiorBubble T hT x * ‖gradVec v.val₀ x‖ ^ 2 := by
        ext x; simp only [φ, inner_smul_right, real_inner_self_eq_norm_sq]
      rw [heq, ← integral_const_mul]
      refine (setIntegral_mono_on
        ((hcont_grad_sq.const_mul _).continuousOn.integrableOn_compact
          (isCompact_closedBall _ _) |>.mono_set Metric.ball_subset_closedBall)
        (hint_ψgrad.mono_set hball_sub) measurableSet_ball fun x hx ↦
        mul_le_mul_of_nonneg_right (pow_le_interiorBubble_of_mem_half_ball hreg hx)
          (sq_nonneg _)).trans (setIntegral_mono_set hint_ψgrad
        (ae_of_all _ fun x ↦ mul_nonneg (interiorBubble_nonneg T hT x) (sq_nonneg _))
        hball_sub.eventuallySubset)
    have hφ_norm_le : cellVecNormSq T φ.toFun ≤
        ((4 : ℝ) ^ N) ^ 2 * cellVecNormSq T (gradVec v.val₀) := by
      rw [cellVecNormSq_def, cellVecNormSq_def, ← integral_const_mul]
      refine setIntegral_mono_on (integrableOn_cell_of_continuous T
          ((continuous_vecPolyCell φ).norm.pow 2))
        (integrableOn_cell_of_continuous T (hcont_grad_sq.const_mul _))
        T.isOpen_interiorSet.measurableSet fun x hx ↦ ?_
      have hψ_le : interiorBubble T hT x ≤ (4 : ℝ) ^ N := by
        rw [interiorBubble_def]
        have hprod4 : ∏ j : Fin N, (T.normEdgeLinear hT j x) ^ 2 ≤ ∏ _j : Fin N, (4 : ℝ) :=
          finset_prod_le_prod Finset.univ (fun _ _ ↦ sq_nonneg _) fun j _ ↦
            normEdgeLinear_sq_le_four_of_mem_closedBall hreg j
              (Metric.ball_subset_closedBall (hreg.subset_ball hx))
        exact hprod4.trans (by simp)
      have hnorm_φ : ‖φ.toFun x‖ ^ 2 = interiorBubble T hT x ^ 2 * ‖gradVec v.val₀ x‖ ^ 2 := by
        simp only [φ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hnorm_φ]; exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (interiorBubble_nonneg T hT x) hψ_le 2) (sq_nonneg _)
    have hlhs : ((ρ / 2) ^ (2 * N) / C_eq) * cellVecNormSq T (gradVec v.val₀) ≤
        Real.sqrt (cellVecNormSq T (discreteWeakGrad hne r v).toFun) *
          ((4 : ℝ) ^ N * Real.sqrt (cellVecNormSq T (gradVec v.val₀))) := by
      have h1 : ((ρ / 2) ^ (2 * N) / C_eq) * cellVecNormSq T (gradVec v.val₀) ≤
          (ρ / 2) ^ (2 * N) * ∫ x in Metric.ball x₀ ((ρ / 2) * hT), ‖gradVec v.val₀ x‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hC_eq_pos]
        nlinarith [show (0 : ℝ) ≤ (ρ / 2) ^ (2 * N) by positivity]
      have h2 : Real.sqrt (cellVecNormSq T φ.toFun) ≤
          (4 : ℝ) ^ N * Real.sqrt (cellVecNormSq T (gradVec v.val₀)) := by
        calc Real.sqrt (cellVecNormSq T φ.toFun)
          _ ≤ Real.sqrt (((4 : ℝ) ^ N) ^ 2 * cellVecNormSq T (gradVec v.val₀)) :=
              Real.sqrt_le_sqrt hφ_norm_le
          _ = (4 : ℝ) ^ N * Real.sqrt (cellVecNormSq T (gradVec v.val₀)) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      exact h1.trans (hcoerc.trans (hibp.symm ▸ (vecPolyCell_inner_le_sqrt_mul_sqrt _ _).trans
        (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))))
    have hg_nonneg : 0 ≤ cellVecNormSq T (gradVec v.val₀) := by
      rw [← cellVecInner_self_eq_normSq]; exact cellVecInner_nonneg_self T _
    have hdw_nonneg : 0 ≤ cellVecNormSq T (discreteWeakGrad hne r v).toFun := by
      rw [← cellVecInner_self_eq_normSq]; exact cellVecInner_nonneg_self T _
    rcases eq_or_lt_of_le hg_nonneg with hg0 | hg_pos
    · rw [← hg0]; positivity
    · have hsq := pow_le_pow_left₀ (by positivity) hlhs 2
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hdw_nonneg, Real.sq_sqrt hg_nonneg] at hsq
      have hcancel : ((ρ / 2) ^ (2 * N) / C_eq) ^ 2 * cellVecNormSq T (gradVec v.val₀) ≤
          cellVecNormSq T (discreteWeakGrad hne r v).toFun * ((4 : ℝ) ^ N) ^ 2 := by
        nlinarith [sq_pos_of_pos hg_pos]
      have hpos_num : 0 < ((ρ / 2) ^ (2 * N)) ^ 2 := by positivity
      have hpos_den : 0 < C_eq ^ 2 := by positivity
      have hbound : cellVecNormSq T (gradVec v.val₀) ≤
          ((4 : ℝ) ^ N * C_eq / (ρ / 2) ^ (2 * N)) ^ 2 *
            cellVecNormSq T (discreteWeakGrad hne r v).toFun := by
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ hpos_den] at hcancel
        rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hpos_num]
        nlinarith [show ((4 : ℝ) ^ N * C_eq) ^ 2 = ((4 : ℝ) ^ N) ^ 2 * C_eq ^ 2 by ring]
      dsimp [C]; nlinarith


/-! ### 5. Non-Vacuity Witness on the Nonconvex Dart Polygon -/

private lemma dartPolygon_apply_zero : dartPolygon 0 = !₂[0, 0] := rfl

private lemma dartPolygon_apply_one : dartPolygon 1 = !₂[1, 1] := rfl

private lemma dartPolygon_apply_two : dartPolygon 2 = !₂[0, -2] := rfl

private lemma dartPolygon_apply_three : dartPolygon 3 = !₂[-1, 1] := rfl

private lemma dart_edgeLineFunc_formula (j : Fin 4) (x : Vec2) :
    (j = 0 → edgeLineFunc dartPolygon j x = (Real.sqrt 2)⁻¹ * (x 0 - x 1)) ∧
    (j = 1 → edgeLineFunc dartPolygon j x = (Real.sqrt 10)⁻¹ * (-3 * (x 0 - 1) + (x 1 - 1))) ∧
    (j = 2 → edgeLineFunc dartPolygon j x = (Real.sqrt 10)⁻¹ * (3 * x 0 + (x 1 + 2))) ∧
    (j = 3 → edgeLineFunc dartPolygon j x = (Real.sqrt 2)⁻¹ * (-(x 0 + 1) - (x 1 - 1))) := by
  have hr0 : finRotate 4 0 = 1 := by decide
  have hr1 : finRotate 4 1 = 2 := by decide
  have hr2 : finRotate 4 2 = 3 := by decide
  have hr3 : finRotate 4 3 = 0 := by decide
  have hlen0 : edgeLength dartPolygon 0 = Real.sqrt 2 := by
    rw [edgeLength_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [dartPolygon_apply_zero, dartPolygon_apply_one, hr0]; norm_num
  have hlen1 : edgeLength dartPolygon 1 = Real.sqrt 10 := by
    rw [edgeLength_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [dartPolygon_apply_one, dartPolygon_apply_two, hr1, Real.norm_eq_abs, sq_abs]; norm_num
  have hlen2 : edgeLength dartPolygon 2 = Real.sqrt 10 := by
    rw [edgeLength_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [dartPolygon_apply_two, dartPolygon_apply_three, hr2, Real.norm_eq_abs, sq_abs]; norm_num
  have hlen3 : edgeLength dartPolygon 3 = Real.sqrt 2 := by
    rw [edgeLength_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [dartPolygon_apply_zero, dartPolygon_apply_three, hr3]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; rw [edgeLineFunc_def, edgeRawNormal_def, edgeTangent_def, hr0, hlen0]
    simp [dartPolygon_apply_zero, dartPolygon_apply_one,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring
  · rintro rfl; rw [edgeLineFunc_def, edgeRawNormal_def, edgeTangent_def, hr1, hlen1]
    simp [dartPolygon_apply_one, dartPolygon_apply_two,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring
  · rintro rfl; rw [edgeLineFunc_def, edgeRawNormal_def, edgeTangent_def, hr2, hlen2]
    simp [dartPolygon_apply_two, dartPolygon_apply_three,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring
  · rintro rfl; rw [edgeLineFunc_def, edgeRawNormal_def, edgeTangent_def, hr3, hlen3]
    simp [dartPolygon_apply_zero, dartPolygon_apply_three,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring

private lemma four_inv_abs_edgeLineFunc_dartPolygon_ge {i j : Fin 4} (hij : i ≠ j) :
    ∃ v ∈ dartPolygon.edgeSet ℝ i,
      (1 / 10 : ℝ) ≤ (4 : ℝ)⁻¹ * |edgeLineFunc dartPolygon j v| := by
  have hv_start : ∀ m : Fin 4, dartPolygon m ∈ dartPolygon.edgeSet ℝ m := fun m ↦ by
    simpa using mem_edgeSet_segment dartPolygon m (left_mem_Icc.mpr zero_le_one)
  have hv_end : ∀ m : Fin 4, dartPolygon (finRotate 4 m) ∈ dartPolygon.edgeSet ℝ m := fun m ↦ by
    simpa using mem_edgeSet_segment dartPolygon m (right_mem_Icc.mpr zero_le_one)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq10_pos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hsq10_sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hb2 : (1 / 10 : ℝ) ≤ (4 : ℝ)⁻¹ * |(Real.sqrt 2)⁻¹ * 2| := by
    rw [abs_of_pos (by positivity)]; field_simp [hsq2_pos.ne']; nlinarith
  have hbm2 : (1 / 10 : ℝ) ≤ (4 : ℝ)⁻¹ * |(Real.sqrt 2)⁻¹ * (-2)| := by
    rw [abs_of_neg (by nlinarith [inv_pos.mpr hsq2_pos])]; field_simp [hsq2_pos.ne']; nlinarith
  have hb10 : (1 / 10 : ℝ) ≤ (4 : ℝ)⁻¹ * |(Real.sqrt 10)⁻¹ * 2| := by
    rw [abs_of_pos (by positivity)]; field_simp [hsq10_pos.ne']; nlinarith
  have hbm6 : (1 / 10 : ℝ) ≤ (4 : ℝ)⁻¹ * |(Real.sqrt 10)⁻¹ * (-6)| := by
    rw [abs_of_neg (by nlinarith [inv_pos.mpr hsq10_pos])]; field_simp [hsq10_pos.ne']; nlinarith
  have hb6 : (1 / 10 : ℝ) ≤ (4 : ℝ)⁻¹ * |(Real.sqrt 10)⁻¹ * 6| := by
    rw [abs_of_pos (by positivity)]; field_simp [hsq10_pos.ne']; nlinarith
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · refine ⟨dartPolygon 0, hv_start 0, ?_⟩
    rw [(dart_edgeLineFunc_formula _ _).2.1 rfl]; convert hb10 using 2
    simp [dartPolygon_apply_zero]; ring
  · refine ⟨dartPolygon 0, hv_start 0, ?_⟩
    rw [(dart_edgeLineFunc_formula _ _).2.2.1 rfl]; convert hb10 using 2
    simp [dartPolygon_apply_zero]
  · refine ⟨dartPolygon (finRotate 4 0), hv_end 0, ?_⟩
    have hr0 : finRotate 4 0 = 1 := by decide
    rw [hr0, (dart_edgeLineFunc_formula _ _).2.2.2 rfl]; convert hbm2 using 2
    simp [dartPolygon_apply_one]; ring
  · refine ⟨dartPolygon (finRotate 4 1), hv_end 1, ?_⟩
    have hr1 : finRotate 4 1 = 2 := by decide
    rw [hr1, (dart_edgeLineFunc_formula _ _).1 rfl]; convert hb2 using 2
    simp [dartPolygon_apply_two]
  · refine ⟨dartPolygon 1, hv_start 1, ?_⟩
    rw [(dart_edgeLineFunc_formula _ _).2.2.1 rfl]; convert hb6 using 2
    simp [dartPolygon_apply_one]; ring
  · refine ⟨dartPolygon 1, hv_start 1, ?_⟩
    rw [(dart_edgeLineFunc_formula _ _).2.2.2 rfl]; convert hbm2 using 2
    simp [dartPolygon_apply_one]; ring
  · refine ⟨dartPolygon 2, hv_start 2, ?_⟩
    rw [(dart_edgeLineFunc_formula _ _).1 rfl]; convert hb2 using 2
    simp [dartPolygon_apply_two]
  · refine ⟨dartPolygon (finRotate 4 2), hv_end 2, ?_⟩
    have hr2 : finRotate 4 2 = 3 := by decide
    rw [hr2, (dart_edgeLineFunc_formula _ _).2.1 rfl]; convert hb6 using 2
    simp [dartPolygon_apply_three]; ring
  · refine ⟨dartPolygon 2, hv_start 2, ?_⟩
    rw [(dart_edgeLineFunc_formula _ _).2.2.2 rfl]; convert hb2 using 2
    simp [dartPolygon_apply_two]; ring
  · refine ⟨dartPolygon 3, hv_start 3, ?_⟩
    rw [(dart_edgeLineFunc_formula _ _).1 rfl]; convert hbm2 using 2
    simp [dartPolygon_apply_three]; ring
  · refine ⟨dartPolygon (finRotate 4 3), hv_end 3, ?_⟩
    have hr3 : finRotate 4 3 = 0 := by decide
    rw [hr3, (dart_edgeLineFunc_formula _ _).2.1 rfl]; convert hb10 using 2
    simp [dartPolygon_apply_zero]; ring
  · refine ⟨dartPolygon (finRotate 4 3), hv_end 3, ?_⟩
    have hr3 : finRotate 4 3 = 0 := by decide
    rw [hr3, (dart_edgeLineFunc_formula _ _).2.2.1 rfl]; convert hb10 using 2
    simp [dartPolygon_apply_zero]

/-- The nonconvex dart quadrilateral `dartPolygon` (`not_convex_dartPolygon`) satisfies
`HasSeparatedEdgeLines dartPolygon 4 (1 / 10)`. -/
theorem hasSeparatedEdgeLines_dartPolygon :
    HasSeparatedEdgeLines dartPolygon 4 (1 / 10) := by
  refine ⟨by norm_num, fun i j hij ↦ ?_⟩
  obtain ⟨v, hv_mem, hv_ge⟩ := four_inv_abs_edgeLineFunc_dartPolygon_ge hij
  have hcomp : IsCompact (dartPolygon.edgeSet ℝ i) := by
    have heq : dartPolygon.edgeSet ℝ i =
        (fun t : ℝ ↦ (1 - t) • dartPolygon i + t • dartPolygon (finRotate 4 i)) '' Icc 0 1 := by
      ext y; simp only [Polygon.edgeSet, mem_image]
      exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, by rw [← h, AffineMap.lineMap_apply_module']; module⟩,
        fun ⟨t, ht, h⟩ ↦ ⟨t, ht, by rw [← h, AffineMap.lineMap_apply_module']; module⟩⟩
    rw [heq]; refine isCompact_Icc.image
      (((continuous_const.sub continuous_id').smul continuous_const).add
        (continuous_id'.smul continuous_const))
  have hcont : Continuous (fun x : Vec2 ↦ (4 : ℝ)⁻¹ * abs (edgeLineFunc dartPolygon j x)) := by
    have hlin : Continuous (edgeLineFunc dartPolygon j) := by
      rw [funext (edgeLineFunc_def dartPolygon j)]
      exact Continuous.inner (continuous_id'.sub continuous_const) continuous_const
    exact continuous_const.mul (continuous_abs.comp hlin)
  have habs_v : abs ((4 : ℝ)⁻¹ * abs (edgeLineFunc dartPolygon j v)) =
      (4 : ℝ)⁻¹ * abs (edgeLineFunc dartPolygon j v) :=
    abs_of_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
  exact hv_ge.trans (habs_v ▸ abs_apply_le_supNormOn
    (f := fun x : Vec2 ↦ (4 : ℝ)⁻¹ * abs (edgeLineFunc dartPolygon j x))
    (hcomp.image hcont.abs).bddAbove hv_mem)

end NormEquivalence

end PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin
