module

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.NodalAdvection
public import Mathlib.RingTheory.Polynomial.DegreeLT

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Set.Union

/-!
# One-Dimensional Uniform-Mesh LDG Discretizations and Gauss–Legendre Nodal Diagonalization

Reusable infrastructure for 1D Local Discontinuous Galerkin (LDG) discretizations on
uniform partitions of `[a, b]`: uniform cell partitions and affine cell mappings, the broken
polynomial space `E_h` (`BrokenPolySpace`) with exact cellwise `L²` inner product and piecewise
realization, the orthogonal nodal Gauss–Legendre basis with exact mass diagonalization and source
quadrature, scalar Lax–Friedrichs fluxes, and alternating numerical fluxes (`A1` and `A2`).

## Main declarations

* `uniformCellWidth`, `uniformVertex`, `cellAffineMap`, `cellInvAffineMap`, `cellInvAffinePoly`,
  `uniformCellWidth_pos`, `uniformVertex_zero`, `uniformVertex_nat_last`,
  `strictMono_uniformVertex`, `cellInvAffineMap_cellAffineMap`, `cellAffineMap_cellInvAffineMap`,
  `hasDerivAt_cellAffineMap`, `deriv_cellAffineMap`, `intervalIntegral_comp_cellAffineMap`.
* `BrokenPolySpace`, `finrank_brokenPolySpace`, `cellEval`, `cellDeriv`, `leftTrace`,
  `rightTrace`, `brokenPolyInner`, `brokenPolyInner_comm`, `brokenPolyInner_self_nonneg`,
  `brokenPolyInner_pos_of_ne_zero`, `brokenPolyToFun`, `integral_Ioc_brokenPolyToFun_mul`.
* `glRefNodes`, `glRefWeights`, `integral_ref_eq_sum_glRefWeights`, `glCellQuadrature`,
  `glBrokenBasis`, `cellEval_glBrokenBasis_at_node`, `brokenPolyToFun_glBrokenBasis_at_node`,
  `glBrokenBasis_linearIndependent`, `eq_sum_glBrokenBasis`, `brokenPolyInner_glBrokenBasis`.
* `ldgConvCell`, `ldgSourceCell`, `ldgDiffCell`, `ldgGradCell`, `ldgConvGlobal`,
  `ldgSourceGlobal`, `ldgDiffGlobal`, `ldgGradGlobal`, `glCellQuadrature_source_glBrokenBasis`,
  `ldgSourceCell_glBrokenBasis_eq_quad`, `ldgSourceGlobal_glBrokenBasis_of_poly`,
  `scalarLaxFriedrichsFlux`, `scalarLaxFriedrichsFlux_consistent`, `scalarLaxFriedrichsFlux_mono`,
  `leftInterfaceTrace`, `rightInterfaceTrace`, `altLeftRight`, `altRightLeft`,
  `ldgGradCell_eq_deriv_add_jump`, `ldgDiffCell_add_ldgGradCell`,
  `ldgDiffGlobal_add_ldgGradGlobal_altLeftRight`,
  `ldgDiffGlobal_add_ldgGradGlobal_altRightLeft`, `ldgDiffGlobal_nonpos_of_altLeftRight`,
  `ldgDiffGlobal_nonpos_of_altRightLeft`, `ldgDiffGlobal_const_nonpos_of_altLeftRight`,
  `ldgDiffGlobal_const_nonpos_of_altRightLeft`.
* `witness_finrank_two_one`, `witness_mass_diag_two_one`, `witness_alt_cancel_two_one`.
-/

@[expose] public section

open scoped Polynomial

namespace NumericalAnalysis.DiscontinuousGalerkin

private theorem continuous_poly_eval (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

private theorem intervalIntegrable_poly_mul (p q : ℝ[X]) (c d : ℝ) :
    IntervalIntegrable (fun x ↦ p.eval x * q.eval x) MeasureTheory.volume c d :=
  ((continuous_poly_eval p).mul (continuous_poly_eval q)).intervalIntegrable c d

private theorem integral_poly_deriv_mul_add_mul_deriv (p q : ℝ[X]) (c d : ℝ) :
    ∫ x in c..d, (p.derivative.eval x * q.eval x + p.eval x * q.derivative.eval x) =
      p.eval d * q.eval d - p.eval c * q.eval c := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ (p.hasDerivAt x).fun_mul (q.hasDerivAt x)) ?_
  exact (((continuous_poly_eval p.derivative).mul (continuous_poly_eval q)).add
    ((continuous_poly_eval p).mul (continuous_poly_eval q.derivative))).intervalIntegrable c d

private theorem sum_fin_succ_sub_castSucc :
    ∀ {N : ℕ} (F : Fin (N + 1) → ℝ),
      ∑ j : Fin N, (F j.succ - F j.castSucc) = F (Fin.last N) - F 0
  | 0, _ => by simp
  | N + 1, F => by
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.succ_castSucc]
    rw [sum_fin_succ_sub_castSucc (fun i ↦ F i.castSucc), Fin.castSucc_zero, Fin.succ_last]
    ring

/-! ### 1D uniform cell partition and cell affine mappings -/

section UniformCellPartition

/-- Uniform cell width `h = (b - a) / N` for an `N`-cell partition of `[a, b]`. -/
noncomputable def uniformCellWidth (a b : ℝ) (N : ℕ) : ℝ := (b - a) / (N : ℝ)

theorem uniformCellWidth_def (a b : ℝ) :
    uniformCellWidth a b = fun N : ℕ ↦ (b - a) / (N : ℝ) := rfl

@[simp, grind =]
theorem uniformCellWidth_apply (a b : ℝ) (N : ℕ) :
    uniformCellWidth a b N = (b - a) / (N : ℝ) := rfl

/-- For `a < b` and `1 ≤ N`, `uniformCellWidth a b N` is strictly positive. -/
theorem uniformCellWidth_pos {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 1 ≤ N) :
    0 < uniformCellWidth a b N := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)

/-- For `1 ≤ N`, `N * uniformCellWidth a b N = b - a`. -/
theorem natCast_mul_uniformCellWidth {a b : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * uniformCellWidth a b N = b - a := by
  rw [uniformCellWidth_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]

/-- `j`-th vertex `S_j = a + j * ((b - a) / N)` of a uniform `N`-cell partition of `[a, b]`. -/
noncomputable def uniformVertex (a b : ℝ) (N j : ℕ) : ℝ := a + (j : ℝ) * ((b - a) / (N : ℝ))

theorem uniformVertex_def (a b : ℝ) (N : ℕ) :
    uniformVertex a b N = fun j : ℕ ↦ a + (j : ℝ) * ((b - a) / (N : ℝ)) := rfl

@[simp, grind =]
theorem uniformVertex_apply (a b : ℝ) (N j : ℕ) :
    uniformVertex a b N j = a + (j : ℝ) * ((b - a) / (N : ℝ)) := rfl

theorem uniformVertex_zero (a b : ℝ) (N : ℕ) : uniformVertex a b N 0 = a := by
  simp [uniformVertex_apply]

/-- For `1 ≤ N`, the final vertex `uniformVertex a b N N` equals `b`. -/
theorem uniformVertex_nat_last (a b : ℝ) {N : ℕ} (hN : 1 ≤ N) : uniformVertex a b N N = b := by
  rw [uniformVertex_apply, ← uniformCellWidth_apply, natCast_mul_uniformCellWidth hN]; ring

theorem uniformVertex_succ (a b : ℝ) (N j : ℕ) :
    uniformVertex a b N (j + 1) = uniformVertex a b N j + uniformCellWidth a b N := by
  simp only [uniformVertex_apply, uniformCellWidth_apply, Nat.cast_add, Nat.cast_one]; ring

theorem uniformVertex_sub (a b : ℝ) (N j : ℕ) :
    uniformVertex a b N (j + 1) - uniformVertex a b N j = uniformCellWidth a b N := by
  rw [uniformVertex_succ, add_sub_cancel_left]

/-- For `a < b` and `1 ≤ N`, `uniformVertex a b N` is strictly increasing. -/
theorem strictMono_uniformVertex {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 1 ≤ N) :
    StrictMono (uniformVertex a b N) := fun i j hij ↦ by
  have hh := uniformCellWidth_pos hab hN
  simp only [uniformVertex_apply, ← uniformCellWidth_apply]
  have hijR : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  nlinarith

/-- For `a ≤ b`, `uniformVertex a b N` is monotone. -/
theorem monotone_uniformVertex {a b : ℝ} (hab : a ≤ b) (N : ℕ) :
    Monotone (uniformVertex a b N) := fun _ _ hij ↦ by
  have hh : 0 ≤ uniformCellWidth a b N := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
  simp only [uniformVertex_apply, ← uniformCellWidth_apply]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hh) a

/-- For `a ≤ b` and `j ≤ N`, `uniformVertex a b N j` lies in `[a, b]`. -/
theorem uniformVertex_mem_Icc {a b : ℝ} (hab : a ≤ b) {N j : ℕ} (hj : j ≤ N) :
    uniformVertex a b N j ∈ Set.Icc a b := by
  rcases eq_or_lt_of_le (Nat.zero_le N) with hN0 | hNpos
  · have hj0 : j = 0 := by omega
    subst hN0; subst hj0; rw [uniformVertex_zero]; exact ⟨le_rfl, hab⟩
  · refine ⟨?_, ?_⟩
    · calc a = uniformVertex a b N 0 := (uniformVertex_zero a b N).symm
        _ ≤ uniformVertex a b N j := monotone_uniformVertex hab N (Nat.zero_le j)
    · calc uniformVertex a b N j ≤ uniformVertex a b N N := monotone_uniformVertex hab N hj
        _ = b := uniformVertex_nat_last a b hNpos

/-- Affine bijection `T_j : [-1, 1] → [S_j, S_{j+1}]` on cell `j : Fin N`. -/
noncomputable def cellAffineMap (a b : ℝ) (N : ℕ) (j : Fin N) (ξ : ℝ) : ℝ :=
  affineFromRef (uniformVertex a b N j.1) (uniformVertex a b N (j.1 + 1)) ξ

theorem cellAffineMap_def (a b : ℝ) (N : ℕ) (j : Fin N) :
    cellAffineMap a b N j =
      fun ξ ↦ affineFromRef (uniformVertex a b N j.1) (uniformVertex a b N (j.1 + 1)) ξ := rfl

@[simp, grind =]
theorem cellAffineMap_apply (a b : ℝ) (N : ℕ) (j : Fin N) (ξ : ℝ) :
    cellAffineMap a b N j ξ =
      affineFromRef (uniformVertex a b N j.1) (uniformVertex a b N (j.1 + 1)) ξ := rfl

/-- Explicit midpoint-slope form `T_j(ξ) = (S_{j+1} + S_j) / 2 + (h / 2) * ξ`. -/
theorem cellAffineMap_eq (a b : ℝ) (N : ℕ) (j : Fin N) (ξ : ℝ) :
    cellAffineMap a b N j ξ = (uniformVertex a b N (j.1 + 1) + uniformVertex a b N j.1) / 2 +
      (uniformCellWidth a b N / 2) * ξ := by
  rw [cellAffineMap_apply, affineFromRef_apply, ← uniformVertex_sub a b N j.1]; ring

theorem cellAffineMap_neg_one (a b : ℝ) (N : ℕ) (j : Fin N) :
    cellAffineMap a b N j (-1) = uniformVertex a b N j.1 := by
  rw [cellAffineMap_apply, affineFromRef_neg_one]

theorem cellAffineMap_one (a b : ℝ) (N : ℕ) (j : Fin N) :
    cellAffineMap a b N j 1 = uniformVertex a b N (j.1 + 1) := by
  rw [cellAffineMap_apply, affineFromRef_one]

/-- For `a < b`, `cellAffineMap a b N j` is strictly increasing. -/
theorem strictMono_cellAffineMap {a b : ℝ} (hab : a < b) {N : ℕ} (j : Fin N) :
    StrictMono (cellAffineMap a b N j) :=
  strictMono_affineFromRef (strictMono_uniformVertex hab
    (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Fin.pos_iff_nonempty.mpr ⟨j⟩).ne'))
    (Nat.lt_succ_self j.1))

theorem injective_cellAffineMap {a b : ℝ} (hab : a < b) {N : ℕ} (j : Fin N) :
    Function.Injective (cellAffineMap a b N j) := (strictMono_cellAffineMap hab j).injective

theorem cellAffineMap_mem_Icc {a b : ℝ} (hab : a ≤ b) {N : ℕ} (j : Fin N) {ξ : ℝ}
    (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1) :
    cellAffineMap a b N j ξ ∈ Set.Icc (uniformVertex a b N j.1) (uniformVertex a b N (j.1 + 1)) :=
  affineFromRef_mem_Icc (monotone_uniformVertex hab N (Nat.le_succ j.1)) hξ

theorem cellAffineMap_mem_Ioo {a b : ℝ} (hab : a < b) {N : ℕ} (j : Fin N) {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (-1 : ℝ) 1) :
    cellAffineMap a b N j ξ ∈ Set.Ioo (uniformVertex a b N j.1) (uniformVertex a b N (j.1 + 1)) :=
  ⟨by rw [← cellAffineMap_neg_one a b N j]; exact strictMono_cellAffineMap hab j hξ.1,
    by rw [← cellAffineMap_one a b N j]; exact strictMono_cellAffineMap hab j hξ.2⟩

/-- `cellAffineMap a b N j` has derivative `uniformCellWidth a b N / 2` everywhere. -/
theorem hasDerivAt_cellAffineMap (a b : ℝ) (N : ℕ) (j : Fin N) (ξ : ℝ) :
    HasDerivAt (cellAffineMap a b N j) (uniformCellWidth a b N / 2) ξ := by
  rw [show cellAffineMap a b N j = fun t ↦
      (uniformVertex a b N (j.1 + 1) + uniformVertex a b N j.1) / 2 +
        (uniformCellWidth a b N / 2) * t from funext (cellAffineMap_eq a b N j)]
  simpa using (hasDerivAt_const_mul (uniformCellWidth a b N / 2) (x := ξ)).const_add
    ((uniformVertex a b N (j.1 + 1) + uniformVertex a b N j.1) / 2)

/-- Pointwise derivative `deriv (cellAffineMap a b N j) ξ = uniformCellWidth a b N / 2`. -/
theorem deriv_cellAffineMap (a b : ℝ) (N : ℕ) (j : Fin N) (ξ : ℝ) :
    deriv (cellAffineMap a b N j) ξ = uniformCellWidth a b N / 2 :=
  (hasDerivAt_cellAffineMap a b N j ξ).deriv

/-- Inverse affine map `T_j⁻¹ : [S_j, S_{j+1}] → [-1, 1]`. -/
noncomputable def cellInvAffineMap (a b : ℝ) (N : ℕ) (j : Fin N) (x : ℝ) : ℝ :=
  (2 / uniformCellWidth a b N) * (x - (uniformVertex a b N (j.1 + 1) + uniformVertex a b N j.1) / 2)

theorem cellInvAffineMap_def (a b : ℝ) (N : ℕ) (j : Fin N) :
    cellInvAffineMap a b N j = fun x ↦ (2 / uniformCellWidth a b N) *
      (x - (uniformVertex a b N (j.1 + 1) + uniformVertex a b N j.1) / 2) := rfl

@[simp, grind =]
theorem cellInvAffineMap_apply (a b : ℝ) (N : ℕ) (j : Fin N) (x : ℝ) :
    cellInvAffineMap a b N j x = (2 / uniformCellWidth a b N) *
      (x - (uniformVertex a b N (j.1 + 1) + uniformVertex a b N j.1) / 2) := rfl

private theorem uniformCellWidth_ne_zero_of_fin {a b : ℝ} (hab : a < b) {N : ℕ} (j : Fin N) :
    uniformCellWidth a b N ≠ 0 :=
  (uniformCellWidth_pos hab (Nat.succ_le_of_lt (Nat.pos_of_ne_zero
    (Fin.pos_iff_nonempty.mpr ⟨j⟩).ne'))).ne'

/-- Left-inverse law `cellInvAffineMap a b N j (cellAffineMap a b N j ξ) = ξ` for `a < b`. -/
theorem cellInvAffineMap_cellAffineMap {a b : ℝ} (hab : a < b) (N : ℕ) (j : Fin N) (ξ : ℝ) :
    cellInvAffineMap a b N j (cellAffineMap a b N j ξ) = ξ := by
  have hh := uniformCellWidth_ne_zero_of_fin hab j
  rw [cellInvAffineMap_apply, cellAffineMap_eq]; field_simp [hh]; ring

/-- Right-inverse law `cellAffineMap a b N j (cellInvAffineMap a b N j x) = x` for `a < b`. -/
theorem cellAffineMap_cellInvAffineMap {a b : ℝ} (hab : a < b) (N : ℕ) (j : Fin N) (x : ℝ) :
    cellAffineMap a b N j (cellInvAffineMap a b N j x) = x := by
  have hh := uniformCellWidth_ne_zero_of_fin hab j
  rw [cellAffineMap_eq, cellInvAffineMap_apply]; field_simp [hh]; ring

/-- Interval-integral change of variables under `cellAffineMap a b N j` for `a < b`. -/
theorem intervalIntegral_comp_cellAffineMap {a b : ℝ} (hab : a < b) {N : ℕ} (j : Fin N)
    (g : ℝ → ℝ) :
    ∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1), g x =
      (uniformCellWidth a b N / 2) * ∫ ξ in (-1 : ℝ)..1, g (cellAffineMap a b N j ξ) := by
  set c : ℝ := uniformCellWidth a b N / 2
  set d : ℝ := (uniformVertex a b N (j.1 + 1) + uniformVertex a b N j.1) / 2
  have hc : c ≠ 0 := div_ne_zero (uniformCellWidth_ne_zero_of_fin hab j) two_ne_zero
  have hsub := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1) g hc d
  have h_left : c * (-1 : ℝ) + d = uniformVertex a b N j.1 := by
    have h1 := (cellAffineMap_eq a b N j (-1)).symm; rw [cellAffineMap_neg_one] at h1
    dsimp only [c, d]; linarith
  have h_right : c * (1 : ℝ) + d = uniformVertex a b N (j.1 + 1) := by
    have h1 := (cellAffineMap_eq a b N j 1).symm; rw [cellAffineMap_one] at h1
    dsimp only [c, d]; linarith
  have hfun : (fun ξ : ℝ ↦ g (c * ξ + d)) = fun ξ : ℝ ↦ g (cellAffineMap a b N j ξ) := by
    ext ξ; congr 1; rw [cellAffineMap_eq]; dsimp only [c, d]; ring
  rw [hfun, h_left, h_right, smul_eq_mul] at hsub
  rw [hsub, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

end UniformCellPartition

/-! ### Broken polynomial space `E_h` and exact piecewise `L²` inner product -/

section BrokenPolySpace

/-- Broken polynomial space `E_h` of piecewise degree `≤ k` polynomials on `N` cells. -/
abbrev BrokenPolySpace (N k : ℕ) : Type := Fin N → Polynomial.degreeLT ℝ (k + 1)

/-- Dimension of the broken polynomial space `BrokenPolySpace N k`: `N * (k + 1)`. -/
theorem finrank_brokenPolySpace (N k : ℕ) :
    Module.finrank ℝ (BrokenPolySpace N k) = N * (k + 1) := by
  rw [Module.finrank_pi_fintype,
    Module.finrank_eq_card_basis (Polynomial.degreeLT.basis ℝ (k + 1)), Fintype.card_fin]
  simp

/-- Pointwise evaluation `(u j).1.eval x` of `u ∈ BrokenPolySpace N k` on cell `j`. -/
noncomputable def cellEval {N k : ℕ} (u : BrokenPolySpace N k) (j : Fin N) (x : ℝ) : ℝ :=
  (u j).1.eval x

theorem cellEval_def {N k : ℕ} (u : BrokenPolySpace N k) (j : Fin N) :
    cellEval u j = fun x ↦ (u j).1.eval x := rfl

@[simp, grind =]
theorem cellEval_apply {N k : ℕ} (u : BrokenPolySpace N k) (j : Fin N) (x : ℝ) :
    cellEval u j x = (u j).1.eval x := rfl

theorem cellEval_zero {N k : ℕ} (j : Fin N) (x : ℝ) :
    cellEval (0 : BrokenPolySpace N k) j x = 0 := by simp

theorem cellEval_add {N k : ℕ} (u v : BrokenPolySpace N k) (j : Fin N) (x : ℝ) :
    cellEval (u + v) j x = cellEval u j x + cellEval v j x := by simp

theorem cellEval_smul {N k : ℕ} (c : ℝ) (u : BrokenPolySpace N k) (j : Fin N) (x : ℝ) :
    cellEval (c • u) j x = c * cellEval u j x := by simp

theorem continuous_cellEval {N k : ℕ} (u : BrokenPolySpace N k) (j : Fin N) :
    Continuous (cellEval u j) := continuous_poly_eval (u j).1

/-- Pointwise spatial derivative `(u j).1.derivative.eval x` of `u ∈ BrokenPolySpace N k`. -/
noncomputable def cellDeriv {N k : ℕ} (u : BrokenPolySpace N k) (j : Fin N) (x : ℝ) : ℝ :=
  (u j).1.derivative.eval x

theorem cellDeriv_def {N k : ℕ} (u : BrokenPolySpace N k) (j : Fin N) :
    cellDeriv u j = fun x ↦ (u j).1.derivative.eval x := rfl

@[simp, grind =]
theorem cellDeriv_apply {N k : ℕ} (u : BrokenPolySpace N k) (j : Fin N) (x : ℝ) :
    cellDeriv u j x = (u j).1.derivative.eval x := rfl

theorem cellDeriv_smul {N k : ℕ} (c : ℝ) (u : BrokenPolySpace N k) (j : Fin N) (x : ℝ) :
    cellDeriv (c • u) j x = c * cellDeriv u j x := by simp

theorem hasDerivAt_cellEval {N k : ℕ} (u : BrokenPolySpace N k) (j : Fin N) (x : ℝ) :
    HasDerivAt (cellEval u j) (cellDeriv u j x) x := (u j).1.hasDerivAt x

/-- Right-hand trace `u(S_j^+)` at the left endpoint of cell `j`. -/
noncomputable def leftTrace (a b : ℝ) (N : ℕ) {k : ℕ} (u : BrokenPolySpace N k)
    (j : Fin N) : ℝ := cellEval u j (uniformVertex a b N j.1)

theorem leftTrace_def (a b : ℝ) (N : ℕ) {k : ℕ} (u : BrokenPolySpace N k) :
    leftTrace a b N u = fun j ↦ cellEval u j (uniformVertex a b N j.1) := rfl

@[simp, grind =]
theorem leftTrace_apply (a b : ℝ) (N : ℕ) {k : ℕ} (u : BrokenPolySpace N k) (j : Fin N) :
    leftTrace a b N u j = cellEval u j (uniformVertex a b N j.1) := rfl

/-- Left-hand trace `u(S_{j+1}^-)` at the right endpoint of cell `j`. -/
noncomputable def rightTrace (a b : ℝ) (N : ℕ) {k : ℕ} (u : BrokenPolySpace N k)
    (j : Fin N) : ℝ := cellEval u j (uniformVertex a b N (j.1 + 1))

theorem rightTrace_def (a b : ℝ) (N : ℕ) {k : ℕ} (u : BrokenPolySpace N k) :
    rightTrace a b N u = fun j ↦ cellEval u j (uniformVertex a b N (j.1 + 1)) := rfl

@[simp, grind =]
theorem rightTrace_apply (a b : ℝ) (N : ℕ) {k : ℕ} (u : BrokenPolySpace N k) (j : Fin N) :
    rightTrace a b N u j = cellEval u j (uniformVertex a b N (j.1 + 1)) := rfl

/-- Exact cellwise `L²` inner product `∑ j, ∫ x in S_j..S_{j+1}, u_j(x) * v_j(x)` on `E_h`. -/
noncomputable def brokenPolyInner (a b : ℝ) (N : ℕ) {k : ℕ}
    (u v : BrokenPolySpace N k) : ℝ :=
  ∑ j : Fin N, ∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
    cellEval u j x * cellEval v j x

theorem brokenPolyInner_def (a b : ℝ) (N : ℕ) {k : ℕ} (u v : BrokenPolySpace N k) :
    brokenPolyInner a b N u v = ∑ j : Fin N,
      ∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
        cellEval u j x * cellEval v j x := rfl

@[simp, grind =]
theorem brokenPolyInner_apply (a b : ℝ) (N : ℕ) {k : ℕ} (u v : BrokenPolySpace N k) :
    brokenPolyInner a b N u v = ∑ j : Fin N,
      ∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
        cellEval u j x * cellEval v j x := rfl

/-- Symmetry of `brokenPolyInner`. -/
theorem brokenPolyInner_comm (a b : ℝ) (N : ℕ) {k : ℕ} (u v : BrokenPolySpace N k) :
    brokenPolyInner a b N u v = brokenPolyInner a b N v u :=
  Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _

theorem brokenPolyInner_zero_left (a b : ℝ) (N : ℕ) {k : ℕ} (v : BrokenPolySpace N k) :
    brokenPolyInner a b N 0 v = 0 := by simp [brokenPolyInner_apply]

theorem brokenPolyInner_zero_right (a b : ℝ) (N : ℕ) {k : ℕ} (u : BrokenPolySpace N k) :
    brokenPolyInner a b N u 0 = 0 := by rw [brokenPolyInner_comm, brokenPolyInner_zero_left]

/-- Left additivity of `brokenPolyInner`. -/
theorem brokenPolyInner_add_left (a b : ℝ) (N : ℕ) {k : ℕ} (u₁ u₂ v : BrokenPolySpace N k) :
    brokenPolyInner a b N (u₁ + u₂) v =
      brokenPolyInner a b N u₁ v + brokenPolyInner a b N u₂ v := by
  simp only [brokenPolyInner_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [cellEval_add, add_mul]
  exact intervalIntegral.integral_add
    (intervalIntegrable_poly_mul (u₁ j).1 (v j).1 _ _)
    (intervalIntegrable_poly_mul (u₂ j).1 (v j).1 _ _)

/-- Right additivity of `brokenPolyInner`. -/
theorem brokenPolyInner_add_right (a b : ℝ) (N : ℕ) {k : ℕ} (u v₁ v₂ : BrokenPolySpace N k) :
    brokenPolyInner a b N u (v₁ + v₂) =
      brokenPolyInner a b N u v₁ + brokenPolyInner a b N u v₂ := by
  rw [brokenPolyInner_comm, brokenPolyInner_add_left, brokenPolyInner_comm a b N u v₁,
    brokenPolyInner_comm a b N u v₂]

/-- Left scalar homogeneity of `brokenPolyInner`. -/
theorem brokenPolyInner_smul_left (a b : ℝ) (N : ℕ) {k : ℕ} (c : ℝ)
    (u v : BrokenPolySpace N k) :
    brokenPolyInner a b N (c • u) v = c * brokenPolyInner a b N u v := by
  simp only [brokenPolyInner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [cellEval_smul, mul_assoc]; exact intervalIntegral.integral_const_mul c _

/-- Right scalar homogeneity of `brokenPolyInner`. -/
theorem brokenPolyInner_smul_right (a b : ℝ) (N : ℕ) {k : ℕ} (c : ℝ)
    (u v : BrokenPolySpace N k) :
    brokenPolyInner a b N u (c • v) = c * brokenPolyInner a b N u v := by
  rw [brokenPolyInner_comm, brokenPolyInner_smul_left, brokenPolyInner_comm]

/-- Nonnegativity of `brokenPolyInner a b N u u` for `a ≤ b`. -/
theorem brokenPolyInner_self_nonneg {a b : ℝ} (hab : a ≤ b) (N : ℕ) {k : ℕ}
    (u : BrokenPolySpace N k) : 0 ≤ brokenPolyInner a b N u u :=
  Finset.sum_nonneg fun j _ ↦ intervalIntegral.integral_nonneg
    (monotone_uniformVertex hab N (Nat.le_succ j.1)) fun _ _ ↦ mul_self_nonneg _

/-- Strict positivity of `brokenPolyInner a b N u u` for nonzero `u` when `a < b` and `1 ≤ N`. -/
theorem brokenPolyInner_pos_of_ne_zero {a b : ℝ} (hab : a < b) {N k : ℕ} (hN : 1 ≤ N)
    {u : BrokenPolySpace N k} (hu : u ≠ 0) : 0 < brokenPolyInner a b N u u := by
  have hne : ∃ j : Fin N, u j ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
  obtain ⟨j₀, hj₀⟩ := hne
  have hp0 : (u j₀).1 ≠ 0 := fun h ↦ hj₀ (Subtype.ext h)
  have hlt := strictMono_uniformVertex hab hN (Nat.lt_succ_self j₀.1)
  obtain ⟨c, hc_mem, hc_nm⟩ :=
    (Set.Ioo_infinite hlt).exists_notMem_finset (u j₀).1.roots.toFinset
  have hc_ne : (u j₀).1.eval c ≠ 0 := fun h0 ↦
    hc_nm (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr h0))
  have hj₀_pos : 0 < ∫ x in uniformVertex a b N j₀.1..uniformVertex a b N (j₀.1 + 1),
      cellEval u j₀ x * cellEval u j₀ x := by
    simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hlt
      continuousOn_const ((continuous_cellEval u j₀).mul (continuous_cellEval u j₀)).continuousOn
      (fun _ _ ↦ mul_self_nonneg _)
      ⟨c, Set.Ioo_subset_Icc_self hc_mem, mul_self_pos.mpr hc_ne⟩
  rw [brokenPolyInner_apply]
  exact Finset.sum_pos' (fun j _ ↦ intervalIntegral.integral_nonneg
    (monotone_uniformVertex hab.le N (Nat.le_succ j.1)) fun _ _ ↦ mul_self_nonneg _)
    ⟨j₀, Finset.mem_univ j₀, hj₀_pos⟩

/-- Piecewise function realization of `u ∈ BrokenPolySpace N k`, supported on `(a, b]`. -/
noncomputable def brokenPolyToFun (a b : ℝ) (N : ℕ) {k : ℕ}
    (u : BrokenPolySpace N k) (x : ℝ) : ℝ :=
  ∑ j : Fin N, if uniformVertex a b N j.1 < x ∧ x ≤ uniformVertex a b N (j.1 + 1)
    then cellEval u j x else 0

theorem brokenPolyToFun_def (a b : ℝ) (N : ℕ) {k : ℕ} (u : BrokenPolySpace N k) :
    brokenPolyToFun a b N u = fun x ↦ ∑ j : Fin N,
      if uniformVertex a b N j.1 < x ∧ x ≤ uniformVertex a b N (j.1 + 1)
      then cellEval u j x else 0 := rfl

@[simp, grind =]
theorem brokenPolyToFun_apply (a b : ℝ) (N : ℕ) {k : ℕ} (u : BrokenPolySpace N k) (x : ℝ) :
    brokenPolyToFun a b N u x = ∑ j : Fin N,
      if uniformVertex a b N j.1 < x ∧ x ≤ uniformVertex a b N (j.1 + 1)
      then cellEval u j x else 0 := rfl

/-- Outside `(a, b]`, `brokenPolyToFun a b N u` vanishes when `a ≤ b`. -/
theorem brokenPolyToFun_eq_zero_of_notMem_Ioc {a b : ℝ} (hab : a ≤ b) (N : ℕ) {k : ℕ}
    (u : BrokenPolySpace N k) {x : ℝ} (hx : x ∉ Set.Ioc a b) :
    brokenPolyToFun a b N u x = 0 :=
  Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hmem ↦ False.elim (hx
    ⟨lt_of_le_of_lt (uniformVertex_mem_Icc hab (Nat.le_of_lt j.isLt)).1 hmem.1,
      le_trans hmem.2 (uniformVertex_mem_Icc hab (Nat.succ_le_of_lt j.isLt)).2⟩)

/-- On cell `(S_j, S_{j+1}]`, `brokenPolyToFun` agrees with `cellEval u j` when `a < b`. -/
theorem brokenPolyToFun_eq_cellEval_of_mem_Ioc {a b : ℝ} (hab : a < b) (N : ℕ) {k : ℕ}
    (u : BrokenPolySpace N k) (j : Fin N) {x : ℝ}
    (hx : x ∈ Set.Ioc (uniformVertex a b N j.1) (uniformVertex a b N (j.1 + 1))) :
    brokenPolyToFun a b N u x = cellEval u j x := by
  have hmono := strictMono_uniformVertex hab
    (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Fin.pos_iff_nonempty.mpr ⟨j⟩).ne'))
  rw [brokenPolyToFun_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j),
    ite_eq_left (Set.mem_Ioc.mp hx)]
  intro j' _ hne; rw [ite_eq_right]; intro hx'
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := hmono.monotone (Nat.succ_le_of_lt (Fin.lt_def.mp hlt)); linarith [hx.1, hx'.2]
  · have hle := hmono.monotone (Nat.succ_le_of_lt (Fin.lt_def.mp hgt)); linarith [hx.2, hx'.1]

/-- Global piecewise `L²` identification on `Set.Ioc a b` when `a ≤ b`. -/
theorem integral_Ioc_brokenPolyToFun_mul {a b : ℝ} (hab : a ≤ b) (N : ℕ) {k : ℕ}
    (u v : BrokenPolySpace N k) :
    ∫ x in Set.Ioc a b, brokenPolyToFun a b N u x * brokenPolyToFun a b N v x =
      brokenPolyInner a b N u v := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [brokenPolyInner_apply, uniformVertex_apply]
  · rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp [brokenPolyInner_apply]
    · let S : Fin N → Set ℝ := fun j ↦
        Set.Ioc (uniformVertex a b N j.1) (uniformVertex a b N (j.1 + 1))
      have hmono := strictMono_uniformVertex hlt hNpos
      have hS_disj : Pairwise fun j₁ j₂ ↦ Disjoint (S j₁) (S j₂) := fun j₁ j₂ hne ↦ by
        dsimp only
        rw [Set.disjoint_iff]
        intro x ⟨hx₁, hx₂⟩
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have hle := hmono.monotone (Nat.succ_le_of_lt (Fin.lt_def.mp hlt'))
          linarith [hx₁.2, hx₂.1]
        · have hle := hmono.monotone (Nat.succ_le_of_lt (Fin.lt_def.mp hgt'))
          linarith [hx₂.2, hx₁.1]
      have hS_union : (⋃ j : Fin N, S j) = Set.Ioc a b := by
        refine Set.Subset.antisymm (Set.iUnion_subset fun j x hx ↦
          ⟨lt_of_le_of_lt (uniformVertex_mem_Icc hab (Nat.le_of_lt j.isLt)).1 hx.1,
            le_trans hx.2 (uniformVertex_mem_Icc hab (Nat.succ_le_of_lt j.isLt)).2⟩) fun x hx ↦ ?_
        have hsub := Ioc_subset_biUnion_Ioc N (uniformVertex a b N)
        rw [uniformVertex_zero, uniformVertex_nat_last a b hNpos] at hsub
        obtain ⟨j, hj, hx_mem⟩ := Set.mem_iUnion₂.mp (hsub hx)
        exact Set.mem_iUnion.mpr ⟨⟨j, Finset.mem_range.mp hj⟩, hx_mem⟩
      have hInt : ∀ j : Fin N, MeasureTheory.IntegrableOn
          (fun x ↦ brokenPolyToFun a b N u x * brokenPolyToFun a b N v x) (S j) := fun j ↦ by
        have hcont : ContinuousOn (fun x ↦ cellEval u j x * cellEval v j x)
            (Set.Icc (uniformVertex a b N j.1) (uniformVertex a b N (j.1 + 1))) :=
          ((continuous_cellEval u j).mul (continuous_cellEval v j)).continuousOn
        refine (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
          (fun x hx ↦ ?_) measurableSet_Ioc
        rw [brokenPolyToFun_eq_cellEval_of_mem_Ioc hlt N u j hx,
          brokenPolyToFun_eq_cellEval_of_mem_Ioc hlt N v j hx]
      rw [← hS_union,
        MeasureTheory.integral_iUnion_fintype (fun _ ↦ measurableSet_Ioc) hS_disj hInt,
        brokenPolyInner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_of_le (hmono.monotone (Nat.le_succ j.1))]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [brokenPolyToFun_eq_cellEval_of_mem_Ioc hlt N u j hx,
        brokenPolyToFun_eq_cellEval_of_mem_Ioc hlt N v j hx]

end BrokenPolySpace

/-! ### Orthogonal nodal Gauss–Legendre basis and exact mass diagonalization -/

section GaussLegendreBasis

/-- `(k + 1)` Gauss–Legendre nodes mapped onto `[-1, 1]`. -/
noncomputable def glRefNodes (k : ℕ) (i : Fin (k + 1)) : ℝ :=
  2 * Quadrature.gaussLegendreUnitNodes k i - 1

theorem glRefNodes_def (k : ℕ) :
    glRefNodes k = fun i ↦ 2 * Quadrature.gaussLegendreUnitNodes k i - 1 := rfl

@[simp, grind =]
theorem glRefNodes_apply (k : ℕ) (i : Fin (k + 1)) :
    glRefNodes k i = 2 * Quadrature.gaussLegendreUnitNodes k i - 1 := rfl

theorem strictMono_glRefNodes (k : ℕ) : StrictMono (glRefNodes k) := fun _ _ hij ↦ by
  simp only [glRefNodes_apply]; linarith [Quadrature.strictMono_gaussLegendreUnitNodes k hij]

theorem injective_glRefNodes (k : ℕ) : Function.Injective (glRefNodes k) :=
  (strictMono_glRefNodes k).injective

theorem glRefNodes_mem_Ioo (k : ℕ) (i : Fin (k + 1)) : glRefNodes k i ∈ Set.Ioo (-1 : ℝ) 1 := by
  have h := Quadrature.gaussLegendreUnitNodes_mem_Ioo k i
  exact ⟨by simp only [glRefNodes_apply]; linarith [h.1],
    by simp only [glRefNodes_apply]; linarith [h.2]⟩

theorem glRefNodes_mem_Icc (k : ℕ) (i : Fin (k + 1)) : glRefNodes k i ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (glRefNodes_mem_Ioo k i)

/-- `(k + 1)`-point Gauss–Legendre quadrature weights on `[-1, 1]`. -/
noncomputable def glRefWeights (k : ℕ) (i : Fin (k + 1)) : ℝ :=
  2 * (Quadrature.gaussLegendreUnitRule k).weights i

theorem glRefWeights_def (k : ℕ) :
    glRefWeights k = fun i ↦ 2 * (Quadrature.gaussLegendreUnitRule k).weights i := rfl

@[simp, grind =]
theorem glRefWeights_apply (k : ℕ) (i : Fin (k + 1)) :
    glRefWeights k i = 2 * (Quadrature.gaussLegendreUnitRule k).weights i := rfl

theorem glRefWeights_pos (k : ℕ) (i : Fin (k + 1)) : 0 < glRefWeights k i :=
  mul_pos two_pos (Quadrature.isPositive_gaussLegendreUnitRule k i)

theorem sum_glRefWeights (k : ℕ) : ∑ i : Fin (k + 1), glRefWeights k i = 2 := by
  simp_rw [glRefWeights_apply, ← Finset.mul_sum]
  rw [(Quadrature.isExactOfDegree_gaussLegendreUnitRule k).sum_weights, mul_one]

/-- Exactness of the `(k + 1)`-point Gauss–Legendre rule on `[-1, 1]` for degree `≤ 2 * k + 1`. -/
theorem integral_ref_eq_sum_glRefWeights {k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ 2 * k + 1) :
    ∫ ξ in (-1 : ℝ)..1, p.eval ξ =
      ∑ i : Fin (k + 1), glRefWeights k i * p.eval (glRefNodes k i) := by
  let q : ℝ[X] := p.comp (Polynomial.C 2 * Polynomial.X - Polynomial.C 1)
  have hlin_deg : (Polynomial.C (2 : ℝ) * Polynomial.X - Polynomial.C 1).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by
      simp only [Polynomial.natDegree_C, max_eq_left, zero_le]
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
  have hq_exact := Quadrature.isExactOfDegree_gaussLegendreUnitRule k q
    ((Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ hlin_deg)).trans
      (by simpa using hp))
  rw [Quadrature.UnitRule.eval_apply] at hq_exact
  have hquad_eq : ∑ i : Fin (k + 1), glRefWeights k i * p.eval (glRefNodes k i) =
      2 * ∑ i : Fin (k + 1), (Quadrature.gaussLegendreUnitRule k).weights i •
        q.eval ((Quadrature.gaussLegendreUnitRule k).nodes i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [glRefWeights_apply, Quadrature.gaussLegendreUnitRule_nodes, smul_eq_mul, q,
      Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, glRefNodes_apply]; ring
  have hsub := intervalIntegral.integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
    (fun ξ ↦ p.eval ξ) (two_ne_zero : (2 : ℝ) ≠ 0) 1
  simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul] at hsub
  have hq_int : (∫ t in (0 : ℝ)..1, q.eval t) = (2 : ℝ)⁻¹ * ∫ ξ in (-1 : ℝ)..1, p.eval ξ := by
    simpa [q, Polynomial.eval_comp] using hsub
  rw [hquad_eq, hq_exact, hq_int, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]

private theorem natDegree_lagrange_glRefNodes_le (k : ℕ) (i : Fin (k + 1)) :
    (Lagrange.basis Finset.univ (glRefNodes k) i).natDegree ≤ k := by
  have hd := Lagrange.natDegree_basis (injective_glRefNodes k).injOn (Finset.mem_univ i)
  simp only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right] at hd; exact hd.le

/-- Exact `L²(-1, 1)` orthogonality of reference Lagrange basis polynomials at `glRefNodes k`. -/
theorem integral_ref_lagrangeBasis_mul (k : ℕ) (i₁ i₂ : Fin (k + 1)) :
    ∫ ξ in (-1 : ℝ)..1, (Lagrange.basis Finset.univ (glRefNodes k) i₁).eval ξ *
        (Lagrange.basis Finset.univ (glRefNodes k) i₂).eval ξ =
      if i₁ = i₂ then glRefWeights k i₁ else 0 := by
  have hdeg_prod : (Lagrange.basis Finset.univ (glRefNodes k) i₁ *
      Lagrange.basis Finset.univ (glRefNodes k) i₂).natDegree ≤ 2 * k + 1 :=
    Polynomial.natDegree_mul_le.trans (by
      have := natDegree_lagrange_glRefNodes_le k i₁
      have := natDegree_lagrange_glRefNodes_le k i₂; omega)
  have hsum := integral_ref_eq_sum_glRefWeights hdeg_prod
  simp only [Polynomial.eval_mul] at hsum; rw [hsum]
  by_cases heq : i₁ = i₂
  · subst heq
    rw [ite_eq_left rfl, Finset.sum_eq_single_of_mem i₁ (Finset.mem_univ i₁),
      Lagrange.eval_basis_self (injective_glRefNodes k).injOn (Finset.mem_univ i₁),
      mul_one, mul_one]
    intro m _ hm; rw [Lagrange.eval_basis_of_ne hm.symm (Finset.mem_univ m), mul_zero, mul_zero]
  · rw [ite_eq_right heq]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm₁ : i₁ = m
    · subst hm₁
      rw [Lagrange.eval_basis_of_ne (Ne.symm heq) (Finset.mem_univ i₁), mul_zero, mul_zero]
    · rw [Lagrange.eval_basis_of_ne hm₁ (Finset.mem_univ m), zero_mul, mul_zero]

/-- Inverse affine polynomial `T_j⁻¹(X)` on cell `j : Fin N`. -/
noncomputable def cellInvAffinePoly (a b : ℝ) (N : ℕ) (j : Fin N) : ℝ[X] :=
  Polynomial.C (2 / uniformCellWidth a b N) *
    (Polynomial.X - Polynomial.C ((uniformVertex a b N (j.1 + 1) + uniformVertex a b N j.1) / 2))

theorem cellInvAffinePoly_def (a b : ℝ) (N : ℕ) (j : Fin N) :
    cellInvAffinePoly a b N j = Polynomial.C (2 / uniformCellWidth a b N) *
      (Polynomial.X -
        Polynomial.C ((uniformVertex a b N (j.1 + 1) + uniformVertex a b N j.1) / 2)) := rfl

@[simp, grind =]
theorem eval_cellInvAffinePoly (a b : ℝ) (N : ℕ) (j : Fin N) (x : ℝ) :
    (cellInvAffinePoly a b N j).eval x = cellInvAffineMap a b N j x := by
  simp [cellInvAffinePoly_def, cellInvAffineMap_apply]

theorem comp_cellInvAffinePoly_mem_degreeLT (a b : ℝ) (N k : ℕ) (j : Fin N)
    {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLT ℝ (k + 1)) :
    p.comp (cellInvAffinePoly a b N j) ∈ Polynomial.degreeLT ℝ (k + 1) := by
  have hdeg : (cellInvAffinePoly a b N j).natDegree ≤ 1 := by
    rw [cellInvAffinePoly_def]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_sub_C])
  rw [Polynomial.mem_degreeLT] at hp ⊢
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · have hp_nat : p.natDegree ≤ k := by
      rw [Polynomial.degree_eq_natDegree hp0] at hp
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hp)
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      (((Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul hp_nat hdeg)).trans_eq
        (mul_one k)).trans_lt (Nat.lt_succ_self k)))

theorem lagrange_basis_glRefNodes_mem_degreeLT (k : ℕ) (i : Fin (k + 1)) :
    Lagrange.basis Finset.univ (glRefNodes k) i ∈ Polynomial.degreeLT ℝ (k + 1) := by
  rw [Polynomial.mem_degreeLT,
    Lagrange.degree_basis (injective_glRefNodes k).injOn (Finset.mem_univ i)]
  simp only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right]
  exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self k)

/-- Physical Gauss–Legendre nodal basis function `Φ_j^i ∈ BrokenPolySpace N k`. -/
noncomputable def glBrokenBasis (a b : ℝ) (N k : ℕ) (ji : Fin N × Fin (k + 1)) :
    BrokenPolySpace N k :=
  fun j' ↦ if j' = ji.1 then
    ⟨(Lagrange.basis Finset.univ (glRefNodes k) ji.2).comp (cellInvAffinePoly a b N ji.1),
      comp_cellInvAffinePoly_mem_degreeLT a b N k ji.1
        (lagrange_basis_glRefNodes_mem_degreeLT k ji.2)⟩
  else 0

theorem glBrokenBasis_def (a b : ℝ) (N k : ℕ) (ji : Fin N × Fin (k + 1)) :
    glBrokenBasis a b N k ji = fun j' ↦ if j' = ji.1 then
      ⟨(Lagrange.basis Finset.univ (glRefNodes k) ji.2).comp (cellInvAffinePoly a b N ji.1),
        comp_cellInvAffinePoly_mem_degreeLT a b N k ji.1
          (lagrange_basis_glRefNodes_mem_degreeLT k ji.2)⟩
    else 0 := rfl

@[grind =]
theorem cellEval_glBrokenBasis_self (a b : ℝ) (N k : ℕ) (j : Fin N) (i : Fin (k + 1)) (x : ℝ) :
    cellEval (glBrokenBasis a b N k (j, i)) j x =
      (Lagrange.basis Finset.univ (glRefNodes k) i).eval (cellInvAffineMap a b N j x) := by
  simp [cellEval_apply, glBrokenBasis_def]

theorem cellEval_glBrokenBasis_ne (a b : ℝ) (N k : ℕ) {j j' : Fin N} (hne : j' ≠ j)
    (i : Fin (k + 1)) (x : ℝ) : cellEval (glBrokenBasis a b N k (j, i)) j' x = 0 := by
  simp [cellEval_apply, glBrokenBasis_def, hne]

/-- Kronecker delta property of `glBrokenBasis` at physical Gauss–Legendre nodes. -/
theorem cellEval_glBrokenBasis_at_node {a b : ℝ} (hab : a < b) (N k : ℕ)
    (j₁ j₂ : Fin N) (i₁ i₂ : Fin (k + 1)) :
    cellEval (glBrokenBasis a b N k (j₁, i₁)) j₂ (cellAffineMap a b N j₂ (glRefNodes k i₂)) =
      if (j₁, i₁) = (j₂, i₂) then 1 else 0 := by
  by_cases hj : j₂ = j₁
  · subst hj; rw [cellEval_glBrokenBasis_self, cellInvAffineMap_cellAffineMap hab]
    by_cases hi : i₁ = i₂
    · subst hi
      rw [ite_eq_left rfl, Lagrange.eval_basis_self (injective_glRefNodes k).injOn
        (Finset.mem_univ _)]
    · rw [ite_eq_right (fun h ↦ hi (congrArg Prod.snd h)),
        Lagrange.eval_basis_of_ne hi (Finset.mem_univ _)]
  · rw [cellEval_glBrokenBasis_ne a b N k hj,
      ite_eq_right (fun h ↦ hj (congrArg Prod.fst h).symm)]

/-- Kronecker delta property of `brokenPolyToFun (glBrokenBasis ...)` at physical nodes. -/
theorem brokenPolyToFun_glBrokenBasis_at_node {a b : ℝ} (hab : a < b) (N k : ℕ)
    (j₁ j₂ : Fin N) (i₁ i₂ : Fin (k + 1)) :
    brokenPolyToFun a b N (glBrokenBasis a b N k (j₁, i₁))
        (cellAffineMap a b N j₂ (glRefNodes k i₂)) =
      if (j₁, i₁) = (j₂, i₂) then 1 else 0 := by
  rw [brokenPolyToFun_eq_cellEval_of_mem_Ioc hab N _ j₂
      (Set.Ioo_subset_Ioc_self (cellAffineMap_mem_Ioo hab j₂ (glRefNodes_mem_Ioo k i₂))),
    cellEval_glBrokenBasis_at_node hab]

/-- Linear independence of `glBrokenBasis a b N k` in `BrokenPolySpace N k` for `a < b`. -/
theorem glBrokenBasis_linearIndependent {a b : ℝ} (hab : a < b) (N k : ℕ) :
    LinearIndependent ℝ (glBrokenBasis a b N k) := by
  rw [Fintype.linearIndependent_iff]; intro c hc ji₀
  have hpt : cellEval (∑ ji : Fin N × Fin (k + 1), c ji • glBrokenBasis a b N k ji)
      ji₀.1 (cellAffineMap a b N ji₀.1 (glRefNodes k ji₀.2)) = 0 := by rw [hc, cellEval_zero]
  have hsum : cellEval (∑ ji : Fin N × Fin (k + 1), c ji • glBrokenBasis a b N k ji)
      ji₀.1 (cellAffineMap a b N ji₀.1 (glRefNodes k ji₀.2)) =
      ∑ ji : Fin N × Fin (k + 1), c ji *
        cellEval (glBrokenBasis a b N k ji) ji₀.1
          (cellAffineMap a b N ji₀.1 (glRefNodes k ji₀.2)) := by
    simp [cellEval_apply, Finset.sum_apply, Polynomial.eval_finsetSum]
  rcases ji₀ with ⟨j₀, i₀⟩
  rw [hsum, Finset.sum_eq_single_of_mem (j₀, i₀) (Finset.mem_univ (j₀, i₀))] at hpt
  · rw [cellEval_glBrokenBasis_at_node hab, ite_eq_left rfl, mul_one] at hpt; exact hpt
  · intro ji _ hne; rcases ji with ⟨j, i⟩
    rw [cellEval_glBrokenBasis_at_node hab, ite_eq_right hne, mul_zero]

/-- Explicit Gauss–Legendre nodal expansion of any `u ∈ BrokenPolySpace N k` when `a < b`. -/
theorem eq_sum_glBrokenBasis {a b : ℝ} (hab : a < b) {N k : ℕ} (u : BrokenPolySpace N k) :
    u = ∑ ji : Fin N × Fin (k + 1),
      cellEval u ji.1 (cellAffineMap a b N ji.1 (glRefNodes k ji.2)) •
        glBrokenBasis a b N k ji := by
  ext j : 1; apply Subtype.ext
  let rhs := ∑ ji : Fin N × Fin (k + 1),
    cellEval u ji.1 (cellAffineMap a b N ji.1 (glRefNodes k ji.2)) • glBrokenBasis a b N k ji
  have hdeg_u : (u j).1.degree < (Finset.univ : Finset (Fin (k + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact Polynomial.mem_degreeLT.mp (u j).2
  have hdeg_rhs : (rhs j).1.degree < (Finset.univ : Finset (Fin (k + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact Polynomial.mem_degreeLT.mp (rhs j).2
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ
    ((injective_cellAffineMap hab j).comp (injective_glRefNodes k)).injOn hdeg_u hdeg_rhs ?_
  intro m _
  change cellEval u j (cellAffineMap a b N j (glRefNodes k m)) =
    cellEval rhs j (cellAffineMap a b N j (glRefNodes k m))
  have hrhs_eval : cellEval rhs j (cellAffineMap a b N j (glRefNodes k m)) =
      ∑ ji : Fin N × Fin (k + 1),
        cellEval u ji.1 (cellAffineMap a b N ji.1 (glRefNodes k ji.2)) *
          cellEval (glBrokenBasis a b N k ji) j (cellAffineMap a b N j (glRefNodes k m)) := by
    simp [rhs, cellEval_apply, Finset.sum_apply, Polynomial.eval_finsetSum]
  rw [hrhs_eval, Finset.sum_eq_single_of_mem (j, m) (Finset.mem_univ (j, m)),
    cellEval_glBrokenBasis_at_node hab, ite_eq_left rfl, mul_one]
  intro ji _ hne; rw [cellEval_glBrokenBasis_at_node hab, ite_eq_right hne, mul_zero]

/-- **Exact mass matrix diagonalization**: `glBrokenBasis` is `L²`-orthogonal across all cells and
nodes, with diagonal entry `(uniformCellWidth a b N / 2) * glRefWeights k i₁`. -/
theorem brokenPolyInner_glBrokenBasis {a b : ℝ} (hab : a < b) (N k : ℕ)
    (ji₁ ji₂ : Fin N × Fin (k + 1)) :
    brokenPolyInner a b N (glBrokenBasis a b N k ji₁) (glBrokenBasis a b N k ji₂) =
      if ji₁ = ji₂ then (uniformCellWidth a b N / 2) * glRefWeights k ji₁.2 else 0 := by
  rcases ji₁ with ⟨j₁, i₁⟩; rcases ji₂ with ⟨j₂, i₂⟩; rw [brokenPolyInner_apply]
  by_cases hj : j₁ = j₂
  · subst hj; rw [Finset.sum_eq_single_of_mem j₁ (Finset.mem_univ j₁)]
    · rw [intervalIntegral_comp_cellAffineMap hab j₁]
      simp_rw [cellEval_glBrokenBasis_self, cellInvAffineMap_cellAffineMap hab]
      rw [integral_ref_lagrangeBasis_mul]; by_cases hi : i₁ = i₂ <;> simp [hi]
    · intro j _ hne; simp_rw [cellEval_glBrokenBasis_ne a b N k hne]; simp
  · rw [Finset.sum_eq_zero fun j _ ↦ by
        by_cases h1 : j = j₁
        · have hne2 : j ≠ j₂ := h1 ▸ hj
          simp_rw [cellEval_glBrokenBasis_ne a b N k hne2]; simp
        · simp_rw [cellEval_glBrokenBasis_ne a b N k h1]; simp,
      ite_eq_right (fun h ↦ hj (congrArg Prod.fst h))]

/-- Cellwise `(k + 1)`-point Gauss–Legendre quadrature operator mapped onto cell `j : Fin N`. -/
noncomputable def glCellQuadrature (a b : ℝ) (N k : ℕ) (j : Fin N) (g : ℝ → ℝ) : ℝ :=
  (uniformCellWidth a b N / 2) *
    ∑ m : Fin (k + 1), glRefWeights k m * g (cellAffineMap a b N j (glRefNodes k m))

theorem glCellQuadrature_def (a b : ℝ) (N k : ℕ) (j : Fin N) :
    glCellQuadrature a b N k j = fun g ↦ (uniformCellWidth a b N / 2) *
      ∑ m : Fin (k + 1), glRefWeights k m * g (cellAffineMap a b N j (glRefNodes k m)) := rfl

@[simp, grind =]
theorem glCellQuadrature_apply (a b : ℝ) (N k : ℕ) (j : Fin N) (g : ℝ → ℝ) :
    glCellQuadrature a b N k j g = (uniformCellWidth a b N / 2) *
      ∑ m : Fin (k + 1), glRefWeights k m * g (cellAffineMap a b N j (glRefNodes k m)) := rfl

/-- Collapsing property of `glCellQuadrature` against `glBrokenBasis a b N k (j, i)`. -/
theorem glCellQuadrature_mul_glBrokenBasis {a b : ℝ} (hab : a < b) (N k : ℕ)
    (j : Fin N) (i : Fin (k + 1)) (g : ℝ → ℝ) :
    glCellQuadrature a b N k j (fun x ↦ g x * cellEval (glBrokenBasis a b N k (j, i)) j x) =
      (uniformCellWidth a b N / 2) * glRefWeights k i *
        g (cellAffineMap a b N j (glRefNodes k i)) := by
  rw [glCellQuadrature_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
    cellEval_glBrokenBasis_at_node hab, ite_eq_left rfl, mul_one, mul_assoc]
  intro m _ hm
  rw [cellEval_glBrokenBasis_at_node hab, ite_eq_right (fun h ↦ hm (congrArg Prod.snd h).symm),
    mul_zero, mul_zero]

/-- Exact integration of `p.eval x * φ_j^i(x)` over cell `j` for `p.natDegree ≤ k + 1`. -/
theorem integral_cell_poly_mul_glBrokenBasis {a b : ℝ} (hab : a < b) (N k : ℕ)
    (j : Fin N) (i : Fin (k + 1)) {p : ℝ[X]} (hp : p.natDegree ≤ k + 1) :
    ∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
      p.eval x * cellEval (glBrokenBasis a b N k (j, i)) j x =
      (uniformCellWidth a b N / 2) * glRefWeights k i *
        p.eval (cellAffineMap a b N j (glRefNodes k i)) := by
  let pRef : ℝ[X] := p.comp
    (Polynomial.C ((uniformVertex a b N (j.1 + 1) + uniformVertex a b N j.1) / 2) +
      Polynomial.C (uniformCellWidth a b N / 2) * Polynomial.X)
  have haff_deg : (Polynomial.C ((uniformVertex a b N (j.1 + 1) + uniformVertex a b N j.1) / 2) +
      Polynomial.C (uniformCellWidth a b N / 2) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (by
      simp only [Polynomial.natDegree_C, zero_le, max_eq_right]
      exact (Polynomial.natDegree_C_mul_le _ Polynomial.X).trans Polynomial.natDegree_X_le)
  have hpRef_deg : pRef.natDegree ≤ k + 1 :=
    (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ haff_deg)).trans (by simpa using hp)
  have hpRef_eval : ∀ ξ : ℝ, pRef.eval ξ = p.eval (cellAffineMap a b N j ξ) := fun ξ ↦ by
    simp only [pRef, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, cellAffineMap_eq]
  have hprod_deg : (pRef * Lagrange.basis Finset.univ (glRefNodes k) i).natDegree ≤ 2 * k + 1 :=
    Polynomial.natDegree_mul_le.trans
      (by have := natDegree_lagrange_glRefNodes_le k i; omega)
  rw [intervalIntegral_comp_cellAffineMap hab j]
  simp_rw [cellEval_glBrokenBasis_self, cellInvAffineMap_cellAffineMap hab, ← hpRef_eval]
  have hex := integral_ref_eq_sum_glRefWeights hprod_deg
  simp only [Polynomial.eval_mul] at hex
  rw [hex, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Lagrange.eval_basis_self (injective_glRefNodes k).injOn (Finset.mem_univ i),
      mul_one, hpRef_eval, mul_assoc]
  · intro m _ hm; rw [Lagrange.eval_basis_of_ne hm.symm (Finset.mem_univ m), mul_zero, mul_zero]

end GaussLegendreBasis

/-! ### 1D LDG operators, Lax–Friedrichs flux, alternating fluxes, and cancellation -/

section IntervalLDGOperators

/-- Cellwise LDG convection operator. -/
noncomputable def ldgConvCell (a b : ℝ) (N : ℕ) {k : ℕ} (f : ℝ → ℝ → ℝ)
    (fHat : Fin (N + 1) → ℝ) (u v : BrokenPolySpace N k) (j : Fin N) : ℝ :=
  (∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
    f x (cellEval u j x) * cellDeriv v j x) -
    fHat j.succ * rightTrace a b N v j + fHat j.castSucc * leftTrace a b N v j

theorem ldgConvCell_def (a b : ℝ) (N : ℕ) {k : ℕ} (f : ℝ → ℝ → ℝ)
    (fHat : Fin (N + 1) → ℝ) (u v : BrokenPolySpace N k) :
    ldgConvCell a b N f fHat u v = fun j ↦
      (∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
        f x (cellEval u j x) * cellDeriv v j x) -
        fHat j.succ * rightTrace a b N v j + fHat j.castSucc * leftTrace a b N v j := rfl

@[simp, grind =]
theorem ldgConvCell_apply (a b : ℝ) (N : ℕ) {k : ℕ} (f : ℝ → ℝ → ℝ)
    (fHat : Fin (N + 1) → ℝ) (u v : BrokenPolySpace N k) (j : Fin N) :
    ldgConvCell a b N f fHat u v j =
      (∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
        f x (cellEval u j x) * cellDeriv v j x) -
        fHat j.succ * rightTrace a b N v j + fHat j.castSucc * leftTrace a b N v j := rfl

/-- Cellwise LDG source operator. -/
noncomputable def ldgSourceCell (a b : ℝ) (N : ℕ) {k : ℕ} (H : ℝ → ℝ → ℝ)
    (u v : BrokenPolySpace N k) (j : Fin N) : ℝ :=
  ∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
    H x (cellEval u j x) * cellEval v j x

theorem ldgSourceCell_def (a b : ℝ) (N : ℕ) {k : ℕ} (H : ℝ → ℝ → ℝ) (u v : BrokenPolySpace N k) :
    ldgSourceCell a b N H u v = fun j ↦
      ∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
        H x (cellEval u j x) * cellEval v j x := rfl

@[simp, grind =]
theorem ldgSourceCell_apply (a b : ℝ) (N : ℕ) {k : ℕ} (H : ℝ → ℝ → ℝ)
    (u v : BrokenPolySpace N k) (j : Fin N) : ldgSourceCell a b N H u v j =
      ∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
        H x (cellEval u j x) * cellEval v j x := rfl

/-- Cellwise LDG diffusion operator. -/
noncomputable def ldgDiffCell (a b : ℝ) (N : ℕ) {k : ℕ} (G : ℝ → ℝ → ℝ)
    (qHat : Fin (N + 1) → ℝ) (q v : BrokenPolySpace N k) (j : Fin N) : ℝ :=
  -(∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
      G x (cellEval q j x) * cellDeriv v j x) +
    G (uniformVertex a b N (j.1 + 1)) (qHat j.succ) * rightTrace a b N v j -
    G (uniformVertex a b N j.1) (qHat j.castSucc) * leftTrace a b N v j

theorem ldgDiffCell_def (a b : ℝ) (N : ℕ) {k : ℕ} (G : ℝ → ℝ → ℝ)
    (qHat : Fin (N + 1) → ℝ) (q v : BrokenPolySpace N k) :
    ldgDiffCell a b N G qHat q v = fun j ↦
      -(∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
          G x (cellEval q j x) * cellDeriv v j x) +
        G (uniformVertex a b N (j.1 + 1)) (qHat j.succ) * rightTrace a b N v j -
        G (uniformVertex a b N j.1) (qHat j.castSucc) * leftTrace a b N v j := rfl

@[simp, grind =]
theorem ldgDiffCell_apply (a b : ℝ) (N : ℕ) {k : ℕ} (G : ℝ → ℝ → ℝ)
    (qHat : Fin (N + 1) → ℝ) (q v : BrokenPolySpace N k) (j : Fin N) :
    ldgDiffCell a b N G qHat q v j =
      -(∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
          G x (cellEval q j x) * cellDeriv v j x) +
        G (uniformVertex a b N (j.1 + 1)) (qHat j.succ) * rightTrace a b N v j -
        G (uniformVertex a b N j.1) (qHat j.castSucc) * leftTrace a b N v j := rfl

/-- Cellwise LDG auxiliary gradient operator. -/
noncomputable def ldgGradCell (a b : ℝ) (N : ℕ) {k : ℕ}
    (uHat : Fin (N + 1) → ℝ) (u w : BrokenPolySpace N k) (j : Fin N) : ℝ :=
  -(∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
      cellEval u j x * cellDeriv w j x) +
    uHat j.succ * rightTrace a b N w j - uHat j.castSucc * leftTrace a b N w j

theorem ldgGradCell_def (a b : ℝ) (N : ℕ) {k : ℕ}
    (uHat : Fin (N + 1) → ℝ) (u w : BrokenPolySpace N k) :
    ldgGradCell a b N uHat u w = fun j ↦
      -(∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
          cellEval u j x * cellDeriv w j x) +
        uHat j.succ * rightTrace a b N w j - uHat j.castSucc * leftTrace a b N w j := rfl

@[simp, grind =]
theorem ldgGradCell_apply (a b : ℝ) (N : ℕ) {k : ℕ}
    (uHat : Fin (N + 1) → ℝ) (u w : BrokenPolySpace N k) (j : Fin N) :
    ldgGradCell a b N uHat u w j =
      -(∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
          cellEval u j x * cellDeriv w j x) +
        uHat j.succ * rightTrace a b N w j - uHat j.castSucc * leftTrace a b N w j := rfl

/-- Global LDG convection form. -/
noncomputable def ldgConvGlobal (a b : ℝ) (N : ℕ) {k : ℕ} (f : ℝ → ℝ → ℝ)
    (fHat : Fin (N + 1) → ℝ) (u v : BrokenPolySpace N k) : ℝ :=
  ∑ j : Fin N, ldgConvCell a b N f fHat u v j

theorem ldgConvGlobal_def (a b : ℝ) (N : ℕ) {k : ℕ} (f : ℝ → ℝ → ℝ)
    (fHat : Fin (N + 1) → ℝ) (u : BrokenPolySpace N k) :
    ldgConvGlobal a b N f fHat u = fun v ↦ ∑ j : Fin N, ldgConvCell a b N f fHat u v j := rfl

@[simp, grind =]
theorem ldgConvGlobal_apply (a b : ℝ) (N : ℕ) {k : ℕ} (f : ℝ → ℝ → ℝ)
    (fHat : Fin (N + 1) → ℝ) (u v : BrokenPolySpace N k) :
    ldgConvGlobal a b N f fHat u v = ∑ j : Fin N, ldgConvCell a b N f fHat u v j := rfl

/-- Global LDG source form. -/
noncomputable def ldgSourceGlobal (a b : ℝ) (N : ℕ) {k : ℕ} (H : ℝ → ℝ → ℝ)
    (u v : BrokenPolySpace N k) : ℝ := ∑ j : Fin N, ldgSourceCell a b N H u v j

theorem ldgSourceGlobal_def (a b : ℝ) (N : ℕ) {k : ℕ} (H : ℝ → ℝ → ℝ) (u : BrokenPolySpace N k) :
    ldgSourceGlobal a b N H u = fun v ↦ ∑ j : Fin N, ldgSourceCell a b N H u v j := rfl

@[simp, grind =]
theorem ldgSourceGlobal_apply (a b : ℝ) (N : ℕ) {k : ℕ} (H : ℝ → ℝ → ℝ)
    (u v : BrokenPolySpace N k) :
    ldgSourceGlobal a b N H u v = ∑ j : Fin N, ldgSourceCell a b N H u v j := rfl

/-- Global LDG diffusion form. -/
noncomputable def ldgDiffGlobal (a b : ℝ) (N : ℕ) {k : ℕ} (G : ℝ → ℝ → ℝ)
    (qHat : Fin (N + 1) → ℝ) (q v : BrokenPolySpace N k) : ℝ :=
  ∑ j : Fin N, ldgDiffCell a b N G qHat q v j

theorem ldgDiffGlobal_def (a b : ℝ) (N : ℕ) {k : ℕ} (G : ℝ → ℝ → ℝ)
    (qHat : Fin (N + 1) → ℝ) (q : BrokenPolySpace N k) :
    ldgDiffGlobal a b N G qHat q = fun v ↦ ∑ j : Fin N, ldgDiffCell a b N G qHat q v j := rfl

@[simp, grind =]
theorem ldgDiffGlobal_apply (a b : ℝ) (N : ℕ) {k : ℕ} (G : ℝ → ℝ → ℝ)
    (qHat : Fin (N + 1) → ℝ) (q v : BrokenPolySpace N k) :
    ldgDiffGlobal a b N G qHat q v = ∑ j : Fin N, ldgDiffCell a b N G qHat q v j := rfl

/-- Global LDG auxiliary gradient form. -/
noncomputable def ldgGradGlobal (a b : ℝ) (N : ℕ) {k : ℕ}
    (uHat : Fin (N + 1) → ℝ) (u w : BrokenPolySpace N k) : ℝ :=
  ∑ j : Fin N, ldgGradCell a b N uHat u w j

theorem ldgGradGlobal_def (a b : ℝ) (N : ℕ) {k : ℕ}
    (uHat : Fin (N + 1) → ℝ) (u : BrokenPolySpace N k) :
    ldgGradGlobal a b N uHat u = fun w ↦ ∑ j : Fin N, ldgGradCell a b N uHat u w j := rfl

@[simp, grind =]
theorem ldgGradGlobal_apply (a b : ℝ) (N : ℕ) {k : ℕ}
    (uHat : Fin (N + 1) → ℝ) (u w : BrokenPolySpace N k) :
    ldgGradGlobal a b N uHat u w = ∑ j : Fin N, ldgGradCell a b N uHat u w j := rfl

theorem ldgSourceCell_glBrokenBasis_ne (a b : ℝ) (N k : ℕ) (H : ℝ → ℝ → ℝ)
    (u : BrokenPolySpace N k) {j j' : Fin N} (hne : j' ≠ j) (i : Fin (k + 1)) :
    ldgSourceCell a b N H u (glBrokenBasis a b N k (j, i)) j' = 0 := by
  rw [ldgSourceCell_apply]
  simp_rw [cellEval_glBrokenBasis_ne a b N k hne]
  simp

/-- Gauss–Legendre quadrature representation of the cell source term on `glBrokenBasis`. -/
theorem glCellQuadrature_source_glBrokenBasis {a b : ℝ} (hab : a < b) (N k : ℕ)
    (H : ℝ → ℝ → ℝ) (u : BrokenPolySpace N k) (j : Fin N) (i : Fin (k + 1)) :
    glCellQuadrature a b N k j
        (fun x ↦ H x (cellEval u j x) * cellEval (glBrokenBasis a b N k (j, i)) j x) =
      (uniformCellWidth a b N / 2) * glRefWeights k i *
        H (cellAffineMap a b N j (glRefNodes k i))
          (cellEval u j (cellAffineMap a b N j (glRefNodes k i))) :=
  glCellQuadrature_mul_glBrokenBasis hab N k j i (fun x ↦ H x (cellEval u j x))

/-- Exact source evaluation on `glBrokenBasis` when `x ↦ H x (u_j(x))` agrees on `[S_j, S_{j+1}]`
with a polynomial of degree at most `k + 1` (in particular `≤ k`). -/
theorem ldgSourceCell_glBrokenBasis_eq_quad {a b : ℝ} (hab : a < b) (N k : ℕ)
    (H : ℝ → ℝ → ℝ) (u : BrokenPolySpace N k) (j : Fin N) (i : Fin (k + 1))
    {p : ℝ[X]} (hp : p.natDegree ≤ k + 1)
    (hH : ∀ x ∈ Set.Icc (uniformVertex a b N j.1) (uniformVertex a b N (j.1 + 1)),
      H x (cellEval u j x) = p.eval x) :
    ldgSourceCell a b N H u (glBrokenBasis a b N k (j, i)) j =
      (uniformCellWidth a b N / 2) * glRefWeights k i *
        H (cellAffineMap a b N j (glRefNodes k i))
          (cellEval u j (cellAffineMap a b N j (glRefNodes k i))) := by
  have hle := monotone_uniformVertex hab.le N (Nat.le_succ j.1)
  have hcongr : ∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
      H x (cellEval u j x) * cellEval (glBrokenBasis a b N k (j, i)) j x =
      ∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
        p.eval x * cellEval (glBrokenBasis a b N k (j, i)) j x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le hle] at hx; rw [hH x hx]
  have hnode := cellAffineMap_mem_Icc hab.le j (glRefNodes_mem_Icc k i)
  rw [ldgSourceCell_apply, hcongr, integral_cell_poly_mul_glBrokenBasis hab N k j i hp, hH _ hnode]

/-- Global source evaluation on `glBrokenBasis` for polynomial-compatible cell sources. -/
theorem ldgSourceGlobal_glBrokenBasis_of_poly {a b : ℝ} (hab : a < b) (N k : ℕ)
    (H : ℝ → ℝ → ℝ) (u : BrokenPolySpace N k) (j : Fin N) (i : Fin (k + 1))
    {p : ℝ[X]} (hp : p.natDegree ≤ k + 1)
    (hH : ∀ x ∈ Set.Icc (uniformVertex a b N j.1) (uniformVertex a b N (j.1 + 1)),
      H x (cellEval u j x) = p.eval x) :
    ldgSourceGlobal a b N H u (glBrokenBasis a b N k (j, i)) =
      (uniformCellWidth a b N / 2) * glRefWeights k i *
        H (cellAffineMap a b N j (glRefNodes k i))
          (cellEval u j (cellAffineMap a b N j (glRefNodes k i))) := by
  rw [ldgSourceGlobal_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · exact ldgSourceCell_glBrokenBasis_eq_quad hab N k H u j i hp hH
  · intro j' _ hne; exact ldgSourceCell_glBrokenBasis_ne a b N k H u hne i

/-- Scalar Lax–Friedrichs numerical flux `(f x uL + f x uR - alpha * (uR - uL)) / 2`. -/
noncomputable def scalarLaxFriedrichsFlux (f : ℝ → ℝ → ℝ) (alpha x uL uR : ℝ) : ℝ :=
  (f x uL + f x uR - alpha * (uR - uL)) / 2

theorem scalarLaxFriedrichsFlux_def (f : ℝ → ℝ → ℝ) (alpha x : ℝ) :
    scalarLaxFriedrichsFlux f alpha x =
      fun uL uR ↦ (f x uL + f x uR - alpha * (uR - uL)) / 2 := rfl

@[simp, grind =]
theorem scalarLaxFriedrichsFlux_apply (f : ℝ → ℝ → ℝ) (alpha x uL uR : ℝ) :
    scalarLaxFriedrichsFlux f alpha x uL uR = (f x uL + f x uR - alpha * (uR - uL)) / 2 := rfl

/-- Consistency of `scalarLaxFriedrichsFlux`. -/
theorem scalarLaxFriedrichsFlux_consistent (f : ℝ → ℝ → ℝ) (alpha x u : ℝ) :
    scalarLaxFriedrichsFlux f alpha x u u = f x u := by
  rw [scalarLaxFriedrichsFlux_apply]; ring

/-- Left monotonicity of `scalarLaxFriedrichsFlux` under Lipschitz flux bound `L ≤ alpha`. -/
theorem scalarLaxFriedrichsFlux_mono_left {f : ℝ → ℝ → ℝ} {alpha L x : ℝ}
    (hf : ∀ u v, |f x u - f x v| ≤ L * |u - v|) (hL : L ≤ alpha)
    {uL₁ uL₂ : ℝ} (huL : uL₁ ≤ uL₂) (uR : ℝ) :
    scalarLaxFriedrichsFlux f alpha x uL₁ uR ≤ scalarLaxFriedrichsFlux f alpha x uL₂ uR := by
  have h1 := hf uL₁ uL₂
  rw [abs_sub_comm (f x uL₁), abs_sub_comm uL₁, abs_of_nonneg (sub_nonneg.mpr huL)] at h1
  have hsub := neg_le_of_abs_le (h1.trans (mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr huL)))
  rw [scalarLaxFriedrichsFlux_apply, scalarLaxFriedrichsFlux_apply]; linarith

/-- Right antitonicity of `scalarLaxFriedrichsFlux` under Lipschitz flux bound `L ≤ alpha`. -/
theorem scalarLaxFriedrichsFlux_antitone_right {f : ℝ → ℝ → ℝ} {alpha L x : ℝ}
    (hf : ∀ u v, |f x u - f x v| ≤ L * |u - v|) (hL : L ≤ alpha)
    (uL : ℝ) {uR₁ uR₂ : ℝ} (huR : uR₁ ≤ uR₂) :
    scalarLaxFriedrichsFlux f alpha x uL uR₂ ≤ scalarLaxFriedrichsFlux f alpha x uL uR₁ := by
  have h1 := hf uR₂ uR₁; rw [abs_of_nonneg (sub_nonneg.mpr huR)] at h1
  have hsub := (abs_le.mp (h1.trans (mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr huR)))).2
  rw [scalarLaxFriedrichsFlux_apply, scalarLaxFriedrichsFlux_apply]; linarith

/-- Joint monotonicity of `scalarLaxFriedrichsFlux` under Lipschitz flux bound `L ≤ alpha`. -/
theorem scalarLaxFriedrichsFlux_mono {f : ℝ → ℝ → ℝ} {alpha L x : ℝ}
    (hf : ∀ u v, |f x u - f x v| ≤ L * |u - v|) (hL : L ≤ alpha)
    {uL₁ uL₂ uR₁ uR₂ : ℝ} (huL : uL₁ ≤ uL₂) (huR : uR₂ ≤ uR₁) :
    scalarLaxFriedrichsFlux f alpha x uL₁ uR₁ ≤ scalarLaxFriedrichsFlux f alpha x uL₂ uR₂ :=
  (scalarLaxFriedrichsFlux_mono_left hf hL huL uR₁).trans
    (scalarLaxFriedrichsFlux_antitone_right hf hL uL₂ huR)

/-- Left-hand interface trace vector (`u(S_j^-)` for `j > 0`, `uL` at `j = 0`). -/
noncomputable def leftInterfaceTrace (a b : ℝ) (N : ℕ) {k : ℕ} (u : BrokenPolySpace N k)
    (uL : ℝ) (j : Fin (N + 1)) : ℝ :=
  if h : 0 < j.1 then rightTrace a b N u ⟨j.1 - 1, by omega⟩ else uL

theorem leftInterfaceTrace_def (a b : ℝ) (N : ℕ) {k : ℕ} (u : BrokenPolySpace N k) (uL : ℝ) :
    leftInterfaceTrace a b N u uL =
      fun j ↦ if h : 0 < j.1 then rightTrace a b N u ⟨j.1 - 1, by omega⟩ else uL := rfl

@[simp, grind =]
theorem leftInterfaceTrace_apply (a b : ℝ) (N : ℕ) {k : ℕ} (u : BrokenPolySpace N k)
    (uL : ℝ) (j : Fin (N + 1)) : leftInterfaceTrace a b N u uL j =
      if h : 0 < j.1 then rightTrace a b N u ⟨j.1 - 1, by omega⟩ else uL := rfl

theorem leftInterfaceTrace_zero (a b : ℝ) (N : ℕ) {k : ℕ} (u : BrokenPolySpace N k) (uL : ℝ) :
    leftInterfaceTrace a b N u uL 0 = uL := by simp [leftInterfaceTrace_apply]

theorem leftInterfaceTrace_succ (a b : ℝ) (N : ℕ) {k : ℕ} (u : BrokenPolySpace N k)
    (uL : ℝ) (j : Fin N) : leftInterfaceTrace a b N u uL j.succ = rightTrace a b N u j := by
  simp [leftInterfaceTrace_apply]

theorem leftInterfaceTrace_last (a b : ℝ) {N k : ℕ} (hN : 1 ≤ N)
    (u : BrokenPolySpace N k) (uL : ℝ) : leftInterfaceTrace a b N u uL (Fin.last N) =
      rightTrace a b N u ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
  rw [leftInterfaceTrace_apply]
  simp only [Fin.val_last]
  rw [dite_eq_left (Nat.succ_le_iff.mp hN)]

/-- Right-hand interface trace vector (`u(S_j^+)` for `j < N`, `uR` at `j = N`). -/
noncomputable def rightInterfaceTrace (a b : ℝ) (N : ℕ) {k : ℕ} (u : BrokenPolySpace N k)
    (uR : ℝ) (j : Fin (N + 1)) : ℝ :=
  if h : j.1 < N then leftTrace a b N u ⟨j.1, h⟩ else uR

theorem rightInterfaceTrace_def (a b : ℝ) (N : ℕ) {k : ℕ} (u : BrokenPolySpace N k) (uR : ℝ) :
    rightInterfaceTrace a b N u uR =
      fun j ↦ if h : j.1 < N then leftTrace a b N u ⟨j.1, h⟩ else uR := rfl

@[simp, grind =]
theorem rightInterfaceTrace_apply (a b : ℝ) (N : ℕ) {k : ℕ} (u : BrokenPolySpace N k)
    (uR : ℝ) (j : Fin (N + 1)) : rightInterfaceTrace a b N u uR j =
      if h : j.1 < N then leftTrace a b N u ⟨j.1, h⟩ else uR := rfl

theorem rightInterfaceTrace_castSucc (a b : ℝ) (N : ℕ) {k : ℕ} (u : BrokenPolySpace N k)
    (uR : ℝ) (j : Fin N) : rightInterfaceTrace a b N u uR j.castSucc = leftTrace a b N u j := by
  simp [rightInterfaceTrace_apply, j.isLt]

theorem rightInterfaceTrace_last (a b : ℝ) (N : ℕ) {k : ℕ} (u : BrokenPolySpace N k) (uR : ℝ) :
    rightInterfaceTrace a b N u uR (Fin.last N) = uR := by simp [rightInterfaceTrace_apply]

theorem rightInterfaceTrace_zero (a b : ℝ) {N k : ℕ} (hN : 1 ≤ N)
    (u : BrokenPolySpace N k) (uR : ℝ) :
    rightInterfaceTrace a b N u uR 0 = leftTrace a b N u ⟨0, hN⟩ := by
  rw [rightInterfaceTrace_apply]
  split_ifs with h
  · rfl
  · exact absurd (Nat.succ_le_iff.mp hN) (by simpa using h)

/-- Alternating numerical flux **A1**: left-trace `uHat` (`uL` at `0`), right-trace `qHat`
(`qR` at `N`). -/
noncomputable def altLeftRight (a b : ℝ) (N : ℕ) {k : ℕ} (u q : BrokenPolySpace N k)
    (uL qR : ℝ) : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) :=
  (leftInterfaceTrace a b N u uL, rightInterfaceTrace a b N q qR)

theorem altLeftRight_def (a b : ℝ) (N : ℕ) {k : ℕ} (u q : BrokenPolySpace N k) (uL qR : ℝ) :
    altLeftRight a b N u q uL qR =
      (leftInterfaceTrace a b N u uL, rightInterfaceTrace a b N q qR) := rfl

@[simp, grind =]
theorem altLeftRight_fst (a b : ℝ) (N : ℕ) {k : ℕ} (u q : BrokenPolySpace N k) (uL qR : ℝ) :
    (altLeftRight a b N u q uL qR).1 = leftInterfaceTrace a b N u uL := rfl

@[simp, grind =]
theorem altLeftRight_snd (a b : ℝ) (N : ℕ) {k : ℕ} (u q : BrokenPolySpace N k) (uL qR : ℝ) :
    (altLeftRight a b N u q uL qR).2 = rightInterfaceTrace a b N q qR := rfl

/-- Alternating numerical flux **A2**: right-trace `uHat` (`uR` at `N`), left-trace `qHat`
(`qL` at `0`). -/
noncomputable def altRightLeft (a b : ℝ) (N : ℕ) {k : ℕ} (u q : BrokenPolySpace N k)
    (uR qL : ℝ) : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) :=
  (rightInterfaceTrace a b N u uR, leftInterfaceTrace a b N q qL)

theorem altRightLeft_def (a b : ℝ) (N : ℕ) {k : ℕ} (u q : BrokenPolySpace N k) (uR qL : ℝ) :
    altRightLeft a b N u q uR qL =
      (rightInterfaceTrace a b N u uR, leftInterfaceTrace a b N q qL) := rfl

@[simp, grind =]
theorem altRightLeft_fst (a b : ℝ) (N : ℕ) {k : ℕ} (u q : BrokenPolySpace N k) (uR qL : ℝ) :
    (altRightLeft a b N u q uR qL).1 = rightInterfaceTrace a b N u uR := rfl

@[simp, grind =]
theorem altRightLeft_snd (a b : ℝ) (N : ℕ) {k : ℕ} (u q : BrokenPolySpace N k) (uR qL : ℝ) :
    (altRightLeft a b N u q uR qL).2 = leftInterfaceTrace a b N q qL := rfl

/-- Cellwise integration by parts for `ldgGradCell`. -/
theorem ldgGradCell_eq_deriv_add_jump (a b : ℝ) (N : ℕ) {k : ℕ}
    (uHat : Fin (N + 1) → ℝ) (u w : BrokenPolySpace N k) (j : Fin N) :
    ldgGradCell a b N uHat u w j =
      (∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
        cellDeriv u j x * cellEval w j x) +
      (uHat j.succ - rightTrace a b N u j) * rightTrace a b N w j -
      (uHat j.castSucc - leftTrace a b N u j) * leftTrace a b N w j := by
  have hibp := integral_poly_deriv_mul_add_mul_deriv (u j).1 (w j).1
    (uniformVertex a b N j.1) (uniformVertex a b N (j.1 + 1))
  rw [intervalIntegral.integral_add
    (intervalIntegrable_poly_mul (u j).1.derivative (w j).1 _ _)
    (intervalIntegrable_poly_mul (u j).1 (w j).1.derivative _ _)] at hibp
  rw [ldgGradCell_apply]
  simp only [cellEval_apply, cellDeriv_apply, rightTrace_apply, leftTrace_apply]
  linarith

private theorem ldgDiffCell_weighted_add_ldgGradCell {a b : ℝ} (N : ℕ) {k : ℕ}
    (a0 : ℝ → ℝ) (qHat uHat : Fin (N + 1) → ℝ) (q u w : BrokenPolySpace N k) (j : Fin N)
    (hw : ∀ x ∈ Set.uIcc (uniformVertex a b N j.1) (uniformVertex a b N (j.1 + 1)),
      cellEval w j x = a0 x * cellEval q j x) :
    ldgDiffCell a b N (fun x r ↦ a0 x * r) qHat q u j + ldgGradCell a b N uHat u w j =
      (a0 (uniformVertex a b N (j.1 + 1)) * qHat j.succ * rightTrace a b N u j +
        uHat j.succ * a0 (uniformVertex a b N (j.1 + 1)) * rightTrace a b N q j -
        a0 (uniformVertex a b N (j.1 + 1)) * rightTrace a b N q j * rightTrace a b N u j) -
      (a0 (uniformVertex a b N j.1) * qHat j.castSucc * leftTrace a b N u j +
        uHat j.castSucc * a0 (uniformVertex a b N j.1) * leftTrace a b N q j -
        a0 (uniformVertex a b N j.1) * leftTrace a b N q j * leftTrace a b N u j) := by
  have hwL : leftTrace a b N w j = a0 (uniformVertex a b N j.1) * leftTrace a b N q j :=
    hw _ Set.left_mem_uIcc
  have hwR : rightTrace a b N w j = a0 (uniformVertex a b N (j.1 + 1)) * rightTrace a b N q j :=
    hw _ Set.right_mem_uIcc
  have hvol_eq : ∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
        a0 x * cellEval q j x * cellDeriv u j x =
      ∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
        cellEval w j x * cellDeriv u j x :=
    intervalIntegral.integral_congr fun x hx ↦ by rw [hw x hx]
  have hibp := integral_poly_deriv_mul_add_mul_deriv (w j).1 (u j).1
    (uniformVertex a b N j.1) (uniformVertex a b N (j.1 + 1))
  rw [intervalIntegral.integral_add
    (intervalIntegrable_poly_mul (w j).1.derivative (u j).1 _ _)
    (intervalIntegrable_poly_mul (w j).1 (u j).1.derivative _ _)] at hibp
  have hcomm : ∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
        (u j).1.eval x * (w j).1.derivative.eval x =
      ∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
        (w j).1.derivative.eval x * (u j).1.eval x :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [ldgDiffCell_apply, ldgGradCell_apply, hvol_eq]
  change -(∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
      (w j).1.eval x * (u j).1.derivative.eval x) + _ - _ +
    (-(∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
      (u j).1.eval x * (w j).1.derivative.eval x) + _ - _) = _
  rw [hcomm]
  have hL : (w j).1.eval (uniformVertex a b N j.1) = leftTrace a b N w j := rfl
  have hR : (w j).1.eval (uniformVertex a b N (j.1 + 1)) = rightTrace a b N w j := rfl
  have huL : (u j).1.eval (uniformVertex a b N j.1) = leftTrace a b N u j := rfl
  have huR : (u j).1.eval (uniformVertex a b N (j.1 + 1)) = rightTrace a b N u j := rfl
  rw [hL, hR, huL, huR, hwL, hwR] at hibp; rw [hwL, hwR]; linarith

/-- Cellwise integration-by-parts identity relating `ldgDiffCell` (`G(x, r) = r`) and
`ldgGradCell`. -/
theorem ldgDiffCell_add_ldgGradCell (a b : ℝ) (N : ℕ) {k : ℕ}
    (qHat uHat : Fin (N + 1) → ℝ) (q u : BrokenPolySpace N k) (j : Fin N) :
    ldgDiffCell a b N (fun _ r ↦ r) qHat q u j + ldgGradCell a b N uHat u q j =
      (qHat j.succ * rightTrace a b N u j + uHat j.succ * rightTrace a b N q j -
        rightTrace a b N q j * rightTrace a b N u j) -
      (qHat j.castSucc * leftTrace a b N u j + uHat j.castSucc * leftTrace a b N q j -
        leftTrace a b N q j * leftTrace a b N u j) := by
  have h := ldgDiffCell_weighted_add_ldgGradCell (a := a) (b := b) N (fun _ ↦ (1 : ℝ))
    qHat uHat q u q j (fun _ _ ↦ by ring)
  simp only [one_mul, mul_one] at h
  exact h

private theorem telescopic_altLeftRight_weighted (a b : ℝ) (N : ℕ) {k : ℕ}
    (a0 : ℝ → ℝ) (q u w : BrokenPolySpace N k) (uL qR : ℝ)
    (hw : ∀ j : Fin N, ∀ x ∈ Set.uIcc (uniformVertex a b N j.1) (uniformVertex a b N (j.1 + 1)),
      cellEval w j x = a0 x * cellEval q j x) :
    ldgDiffGlobal a b N (fun x r ↦ a0 x * r) (altLeftRight a b N u q uL qR).2 q u +
      ldgGradGlobal a b N (altLeftRight a b N u q uL qR).1 u w =
      a0 (uniformVertex a b N N) * qR * leftInterfaceTrace a b N u uL (Fin.last N) -
      a0 (uniformVertex a b N 0) * rightInterfaceTrace a b N q qR 0 * uL := by
  let F : Fin (N + 1) → ℝ := fun m ↦ a0 (uniformVertex a b N m.1) *
    rightInterfaceTrace a b N q qR m * leftInterfaceTrace a b N u uL m
  rw [ldgDiffGlobal_apply, ldgGradGlobal_apply, ← Finset.sum_add_distrib]
  have hterm : ∀ j : Fin N,
      ldgDiffCell a b N (fun x r ↦ a0 x * r) (altLeftRight a b N u q uL qR).2 q u j +
        ldgGradCell a b N (altLeftRight a b N u q uL qR).1 u w j =
      F j.succ - F j.castSucc := fun j ↦ by
    rw [ldgDiffCell_weighted_add_ldgGradCell N a0 _ _ q u w j (hw j)]
    simp only [altLeftRight_fst, altLeftRight_snd, leftInterfaceTrace_succ,
      rightInterfaceTrace_castSucc, F, Fin.val_succ, Fin.val_castSucc]; ring
  simp_rw [hterm]
  rw [sum_fin_succ_sub_castSucc F]
  simp only [F, Fin.val_last, Fin.val_zero, rightInterfaceTrace_last, leftInterfaceTrace_zero]

private theorem telescopic_altRightLeft_weighted (a b : ℝ) (N : ℕ) {k : ℕ}
    (a0 : ℝ → ℝ) (q u w : BrokenPolySpace N k) (uR qL : ℝ)
    (hw : ∀ j : Fin N, ∀ x ∈ Set.uIcc (uniformVertex a b N j.1) (uniformVertex a b N (j.1 + 1)),
      cellEval w j x = a0 x * cellEval q j x) :
    ldgDiffGlobal a b N (fun x r ↦ a0 x * r) (altRightLeft a b N u q uR qL).2 q u +
      ldgGradGlobal a b N (altRightLeft a b N u q uR qL).1 u w =
      a0 (uniformVertex a b N N) * leftInterfaceTrace a b N q qL (Fin.last N) * uR -
      a0 (uniformVertex a b N 0) * qL * rightInterfaceTrace a b N u uR 0 := by
  let F : Fin (N + 1) → ℝ := fun m ↦ a0 (uniformVertex a b N m.1) *
    leftInterfaceTrace a b N q qL m * rightInterfaceTrace a b N u uR m
  rw [ldgDiffGlobal_apply, ldgGradGlobal_apply, ← Finset.sum_add_distrib]
  have hterm : ∀ j : Fin N,
      ldgDiffCell a b N (fun x r ↦ a0 x * r) (altRightLeft a b N u q uR qL).2 q u j +
        ldgGradCell a b N (altRightLeft a b N u q uR qL).1 u w j =
      F j.succ - F j.castSucc := fun j ↦ by
    rw [ldgDiffCell_weighted_add_ldgGradCell N a0 _ _ q u w j (hw j)]
    simp only [altRightLeft_fst, altRightLeft_snd, leftInterfaceTrace_succ,
      rightInterfaceTrace_castSucc, F, Fin.val_succ, Fin.val_castSucc]; ring
  simp_rw [hterm]
  rw [sum_fin_succ_sub_castSucc F]
  simp only [F, Fin.val_last, Fin.val_zero, rightInterfaceTrace_last, leftInterfaceTrace_zero]

/-- **Global alternating-flux telescopic cancellation (A1)** for `G(x, q) = q` and `1 ≤ N`. -/
theorem ldgDiffGlobal_add_ldgGradGlobal_altLeftRight (a b : ℝ) {N k : ℕ} (hN : 1 ≤ N)
    (u q : BrokenPolySpace N k) (uL qR : ℝ) :
    ldgDiffGlobal a b N (fun _ r ↦ r) (altLeftRight a b N u q uL qR).2 q u +
      ldgGradGlobal a b N (altLeftRight a b N u q uL qR).1 u q =
      qR * rightTrace a b N u ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ -
        uL * leftTrace a b N q ⟨0, hN⟩ := by
  have htel := telescopic_altLeftRight_weighted a b N (fun _ ↦ (1 : ℝ)) q u q uL qR
    (fun _ _ _ ↦ by ring)
  simp only [one_mul] at htel
  rw [leftInterfaceTrace_last a b hN, rightInterfaceTrace_zero a b hN] at htel; linarith

/-- **Global alternating-flux telescopic cancellation (A2)** for `G(x, q) = q` and `1 ≤ N`. -/
theorem ldgDiffGlobal_add_ldgGradGlobal_altRightLeft (a b : ℝ) {N k : ℕ} (hN : 1 ≤ N)
    (u q : BrokenPolySpace N k) (uR qL : ℝ) :
    ldgDiffGlobal a b N (fun _ r ↦ r) (altRightLeft a b N u q uR qL).2 q u +
      ldgGradGlobal a b N (altRightLeft a b N u q uR qL).1 u q =
      uR * rightTrace a b N q ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ -
        qL * leftTrace a b N u ⟨0, hN⟩ := by
  have htel := telescopic_altRightLeft_weighted a b N (fun _ ↦ (1 : ℝ)) q u q uR qL
    (fun _ _ _ ↦ by ring)
  simp only [one_mul] at htel
  rw [leftInterfaceTrace_last a b hN, rightInterfaceTrace_zero a b hN] at htel; linarith

/-- Weighted alternating-flux telescopic cancellation (**A1**) for `G(x, q) = a₀(x) q`. -/
theorem ldgDiffGlobal_weighted_add_ldgGradGlobal_altLeftRight (a b : ℝ) {N k : ℕ} (hN : 1 ≤ N)
    (a0 : ℝ → ℝ) (q u w : BrokenPolySpace N k) (uL qR : ℝ)
    (hw : ∀ j : Fin N, ∀ x ∈ Set.uIcc (uniformVertex a b N j.1) (uniformVertex a b N (j.1 + 1)),
      cellEval w j x = a0 x * cellEval q j x) :
    ldgDiffGlobal a b N (fun x r ↦ a0 x * r) (altLeftRight a b N u q uL qR).2 q u +
      ldgGradGlobal a b N (altLeftRight a b N u q uL qR).1 u w =
      a0 b * qR * rightTrace a b N u ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ -
        a0 a * leftTrace a b N q ⟨0, hN⟩ * uL := by
  have htel := telescopic_altLeftRight_weighted a b N a0 q u w uL qR hw
  rwa [leftInterfaceTrace_last a b hN, rightInterfaceTrace_zero a b hN, uniformVertex_zero,
    uniformVertex_nat_last a b hN] at htel

/-- Weighted alternating-flux telescopic cancellation (**A2**) for `G(x, q) = a₀(x) q`. -/
theorem ldgDiffGlobal_weighted_add_ldgGradGlobal_altRightLeft (a b : ℝ) {N k : ℕ} (hN : 1 ≤ N)
    (a0 : ℝ → ℝ) (q u w : BrokenPolySpace N k) (uR qL : ℝ)
    (hw : ∀ j : Fin N, ∀ x ∈ Set.uIcc (uniformVertex a b N j.1) (uniformVertex a b N (j.1 + 1)),
      cellEval w j x = a0 x * cellEval q j x) :
    ldgDiffGlobal a b N (fun x r ↦ a0 x * r) (altRightLeft a b N u q uR qL).2 q u +
      ldgGradGlobal a b N (altRightLeft a b N u q uR qL).1 u w =
      a0 b * rightTrace a b N q ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ * uR -
        a0 a * qL * leftTrace a b N u ⟨0, hN⟩ := by
  have htel := telescopic_altRightLeft_weighted a b N a0 q u w uR qL hw
  rwa [leftInterfaceTrace_last a b hN, rightInterfaceTrace_zero a b hN, uniformVertex_zero,
    uniformVertex_nat_last a b hN] at htel

private theorem brokenPolyInner_weighted_nonneg {a b : ℝ} (hab : a ≤ b) {N k : ℕ}
    (a0 : ℝ → ℝ) (ha0 : ∀ x, 0 ≤ a0 x) (q w : BrokenPolySpace N k)
    (hw : ∀ j : Fin N, ∀ x ∈ Set.uIcc (uniformVertex a b N j.1) (uniformVertex a b N (j.1 + 1)),
      cellEval w j x = a0 x * cellEval q j x) : 0 ≤ brokenPolyInner a b N q w := by
  rw [brokenPolyInner_apply]
  refine Finset.sum_nonneg fun j _ ↦ intervalIntegral.integral_nonneg
    (monotone_uniformVertex hab N (Nat.le_succ j.1)) fun x hx ↦ ?_
  rw [hw j x (Set.Icc_subset_uIcc hx),
    show cellEval q j x * (a0 x * cellEval q j x) = a0 x * (cellEval q j x * cellEval q j x)
      by ring]
  exact mul_nonneg (ha0 x) (mul_self_nonneg _)

/-- **Energy dissipation under alternating flux A1** for `G(x, q) = a₀(x) q` with `a₀ ≥ 0` and
homogeneous boundary traces `uL = 0, qR = 0`. -/
theorem ldgDiffGlobal_nonpos_of_altLeftRight {a b : ℝ} (hab : a ≤ b) (N k : ℕ)
    (a0 : ℝ → ℝ) (ha0 : ∀ x, 0 ≤ a0 x) (q u w : BrokenPolySpace N k)
    (hw : ∀ j : Fin N, ∀ x ∈ Set.uIcc (uniformVertex a b N j.1) (uniformVertex a b N (j.1 + 1)),
      cellEval w j x = a0 x * cellEval q j x)
    (hq : brokenPolyInner a b N q w = ldgGradGlobal a b N (altLeftRight a b N u q 0 0).1 u w) :
    ldgDiffGlobal a b N (fun x r ↦ a0 x * r) (altLeftRight a b N u q 0 0).2 q u ≤ 0 := by
  have htel := telescopic_altLeftRight_weighted a b N a0 q u w 0 0 hw
  have hnn := brokenPolyInner_weighted_nonneg hab a0 ha0 q w hw
  rw [← hq] at htel; linarith

/-- **Energy dissipation under alternating flux A2** for `G(x, q) = a₀(x) q` with `a₀ ≥ 0` and
homogeneous boundary traces `uR = 0, qL = 0`. -/
theorem ldgDiffGlobal_nonpos_of_altRightLeft {a b : ℝ} (hab : a ≤ b) (N k : ℕ)
    (a0 : ℝ → ℝ) (ha0 : ∀ x, 0 ≤ a0 x) (q u w : BrokenPolySpace N k)
    (hw : ∀ j : Fin N, ∀ x ∈ Set.uIcc (uniformVertex a b N j.1) (uniformVertex a b N (j.1 + 1)),
      cellEval w j x = a0 x * cellEval q j x)
    (hq : brokenPolyInner a b N q w = ldgGradGlobal a b N (altRightLeft a b N u q 0 0).1 u w) :
    ldgDiffGlobal a b N (fun x r ↦ a0 x * r) (altRightLeft a b N u q 0 0).2 q u ≤ 0 := by
  have htel := telescopic_altRightLeft_weighted a b N a0 q u w 0 0 hw
  have hnn := brokenPolyInner_weighted_nonneg hab a0 ha0 q w hw
  rw [← hq] at htel; linarith

private theorem ldgGradGlobal_smul_right (a b c : ℝ) (N k : ℕ)
    (uHat : Fin (N + 1) → ℝ) (u q : BrokenPolySpace N k) :
    ldgGradGlobal a b N uHat u (c • q) = c * ldgGradGlobal a b N uHat u q := by
  rw [ldgGradGlobal_apply, ldgGradGlobal_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ldgGradCell_apply, ldgGradCell_apply]
  have hhmul : ∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
        cellEval u j x * cellDeriv (c • q) j x =
      c * ∫ x in uniformVertex a b N j.1..uniformVertex a b N (j.1 + 1),
        cellEval u j x * cellDeriv q j x := by
    simp_rw [cellDeriv_smul, show ∀ x, cellEval u j x * (c * cellDeriv q j x) =
      c * (cellEval u j x * cellDeriv q j x) from fun _ ↦ by ring]
    exact intervalIntegral.integral_const_mul c _
  have hR : rightTrace a b N (c • q) j = c * rightTrace a b N q j := by simp
  have hL : leftTrace a b N (c • q) j = c * leftTrace a b N q j := by simp
  rw [hhmul, hR, hL]; ring

/-- Constant-diffusivity dissipation under **A1** (`G(x, q) = c * q`, `0 ≤ c`). -/
theorem ldgDiffGlobal_const_nonpos_of_altLeftRight {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c)
    (N k : ℕ) (q u : BrokenPolySpace N k)
    (hq : brokenPolyInner a b N q q = ldgGradGlobal a b N (altLeftRight a b N u q 0 0).1 u q) :
    ldgDiffGlobal a b N (fun _ r ↦ c * r) (altLeftRight a b N u q 0 0).2 q u ≤ 0 := by
  refine ldgDiffGlobal_nonpos_of_altLeftRight hab N k (fun _ ↦ c) (fun _ ↦ hc) q u (c • q)
    (fun _ _ _ ↦ by simp) ?_
  rw [brokenPolyInner_smul_right, hq, ldgGradGlobal_smul_right]

/-- Constant-diffusivity dissipation under **A2** (`G(x, q) = c * q`, `0 ≤ c`). -/
theorem ldgDiffGlobal_const_nonpos_of_altRightLeft {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c)
    (N k : ℕ) (q u : BrokenPolySpace N k)
    (hq : brokenPolyInner a b N q q = ldgGradGlobal a b N (altRightLeft a b N u q 0 0).1 u q) :
    ldgDiffGlobal a b N (fun _ r ↦ c * r) (altRightLeft a b N u q 0 0).2 q u ≤ 0 := by
  refine ldgDiffGlobal_nonpos_of_altRightLeft hab N k (fun _ ↦ c) (fun _ ↦ hc) q u (c • q)
    (fun _ _ _ ↦ by simp) ?_
  rw [brokenPolyInner_smul_right, hq, ldgGradGlobal_smul_right]

end IntervalLDGOperators

/-! ### Concrete `[0, 1]` (`N = 2`, `k = 1`) non-vacuity and non-tautology witness -/

section Witnesses

private theorem degLT_one_of_C (r : ℝ) : Polynomial.C r ∈ Polynomial.degreeLT ℝ 2 := by
  rw [Polynomial.mem_degreeLT]; exact Polynomial.degree_C_le.trans_lt (by decide)

private theorem degLT_X_add_C (r : ℝ) :
    Polynomial.X + Polynomial.C r ∈ Polynomial.degreeLT ℝ 2 := by
  rw [Polynomial.mem_degreeLT]
  exact (Polynomial.degree_add_le _ _).trans_lt (max_lt
    (Polynomial.degree_X_le.trans_lt (by decide))
    (Polynomial.degree_C_le.trans_lt (by decide)))

/-- Dimension count witness on `[0, 1]` with `N = 2`, `k = 1`: `finrank = 4`. -/
theorem witness_finrank_two_one : Module.finrank ℝ (BrokenPolySpace 2 1) = 4 := by
  simpa using finrank_brokenPolySpace 2 1

/-- Exact diagonal mass matrix witness on `[0, 1]` with `N = 2`, `k = 1`: diagonal `1 / 4` and
zero off-diagonal. -/
theorem witness_mass_diag_two_one (j i : Fin 2) :
    brokenPolyInner 0 1 2 (glBrokenBasis 0 1 2 1 (j, i))
        (glBrokenBasis 0 1 2 1 (j, i)) = 1 / 4 ∧
      ∀ j' i', (j, i) ≠ (j', i') →
        brokenPolyInner 0 1 2 (glBrokenBasis 0 1 2 1 (j, i))
          (glBrokenBasis 0 1 2 1 (j', i')) = 0 := by
  have hw : glRefWeights 1 i = 1 := by
    fin_cases i
    · change 2 * (Quadrature.gaussLegendreUnitRule 1).weights 0 = 1
      rw [Quadrature.gaussLegendreUnitRule_one_weights_zero]; norm_num
    · change 2 * (Quadrature.gaussLegendreUnitRule 1).weights 1 = 1
      rw [Quadrature.gaussLegendreUnitRule_one_weights_one]; norm_num
  refine ⟨?_, fun j' i' hne ↦ ?_⟩
  · rw [brokenPolyInner_glBrokenBasis zero_lt_one, ite_eq_left rfl, uniformCellWidth_apply, hw]
    norm_num
  · rw [brokenPolyInner_glBrokenBasis zero_lt_one, ite_eq_right hne]

/-- Concrete discontinuous alternating-flux cancellation witness on `[0, 1]` (`N = 2`, `k = 1`). -/
theorem witness_alt_cancel_two_one :
    ∃ u q : BrokenPolySpace 2 1,
      u ≠ 0 ∧ 0 < brokenPolyInner 0 1 2 u u ∧
      rightTrace 0 1 2 u ⟨0, by decide⟩ ≠ leftTrace 0 1 2 u ⟨1, by decide⟩ ∧
      ldgDiffGlobal 0 1 2 (fun _ r ↦ r) (altLeftRight 0 1 2 u q 0 0).2 q u +
        ldgGradGlobal 0 1 2 (altLeftRight 0 1 2 u q 0 0).1 u q = 0 ∧
      ldgDiffGlobal 0 1 2 (fun _ r ↦ r) (altRightLeft 0 1 2 u q 3 5).2 q u +
        ldgGradGlobal 0 1 2 (altRightLeft 0 1 2 u q 3 5).1 u q = 1 := by
  let u : BrokenPolySpace 2 1 := fun j ↦
    if j.1 = 0 then ⟨Polynomial.X + Polynomial.C 1, degLT_X_add_C 1⟩
    else ⟨Polynomial.X + Polynomial.C 2, degLT_X_add_C 2⟩
  let q : BrokenPolySpace 2 1 := fun j ↦
    if j.1 = 0 then ⟨Polynomial.C 1, degLT_one_of_C 1⟩
    else ⟨Polynomial.C 2, degLT_one_of_C 2⟩
  have hu0 : (u ⟨0, by decide⟩).1 = Polynomial.X + Polynomial.C 1 := rfl
  have hu1 : (u ⟨1, by decide⟩).1 = Polynomial.X + Polynomial.C 2 := rfl
  have hq1 : (q ⟨1, by decide⟩).1 = Polynomial.C 2 := rfl
  have hne : u ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f : BrokenPolySpace 2 1 ↦ (f ⟨0, by decide⟩).1.eval 0) h
    rw [hu0] at h0; simp at h0
  have hpos := brokenPolyInner_pos_of_ne_zero zero_lt_one (by decide) hne
  have hjump : rightTrace 0 1 2 u ⟨0, by decide⟩ ≠ leftTrace 0 1 2 u ⟨1, by decide⟩ := by
    simp only [rightTrace_apply, leftTrace_apply, cellEval_apply, hu0, hu1, uniformVertex_apply]
    norm_num
  have ha1 : ldgDiffGlobal 0 1 2 (fun _ r ↦ r) (altLeftRight 0 1 2 u q 0 0).2 q u +
      ldgGradGlobal 0 1 2 (altLeftRight 0 1 2 u q 0 0).1 u q = 0 := by
    rw [ldgDiffGlobal_add_ldgGradGlobal_altLeftRight 0 1 (by decide)]; ring
  have ha2 : ldgDiffGlobal 0 1 2 (fun _ r ↦ r) (altRightLeft 0 1 2 u q 3 5).2 q u +
      ldgGradGlobal 0 1 2 (altRightLeft 0 1 2 u q 3 5).1 u q = 1 := by
    rw [ldgDiffGlobal_add_ldgGradGlobal_altRightLeft 0 1 (by decide)]
    simp only [rightTrace_apply, leftTrace_apply, cellEval_apply, hq1, hu0, uniformVertex_apply]
    norm_num
  exact ⟨u, q, hne, hpos, hjump, ha1, ha2⟩

end Witnesses

end NumericalAnalysis.DiscontinuousGalerkin
