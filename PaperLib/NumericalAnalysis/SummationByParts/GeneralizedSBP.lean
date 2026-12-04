module

public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
public import PaperLib.NumericalAnalysis.SummationByParts.FluxDifferencing

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalized Summation-by-Parts Operators, Hybridized Block Forms, and Subcell Telescoping

Reusable Layer 3 mathematical infrastructure extending function-space summation-by-parts (FSBP)
and flux differencing to non-closed quadrature grids (in particular Gauss–Legendre collocation)
via polynomial boundary interpolation and hybridized `(N + 2) × (N + 2)` block operators:

1. **Boundary interpolation operators** (`\label{def:sbp-boundary-interp}`):
   `boundaryInterpMatrix`, `refBoundaryInterpMatrix`, polynomial exactness
   `boundaryInterpMatrix_mulVec_eval_poly`, partition-of-unity row sums
   `sum_boundaryInterpMatrix_row`, and collapse `refBoundaryInterpMatrix_gllRefNodes` to
   `boundaryRestriction` on closed GLL grids.
2. **Generalized FSBP operators and Gauss–Legendre collocation**
   (`\label{def:sbp-gen-fsbp-operator}`, `\label{thm:sbp-gl-gsbp}`):
   `genBoundaryOp`, `IsGenFSBPOperator` (with discrete integration by parts, constant
   annihilation, quadrature exactness, and promotion `IsFSBPOperator.toIsGenFSBPOperator`),
   reference Gauss–Legendre differentiation matrix `glDiffMatrix`, polynomial differentiation
   exactness `glDiffMatrix_mulVec_eval_poly`, generalized SBP identity `gl_gsbp_identity`, and
   `isGenFSBPOperator_gl`.
3. **Skew-symmetric stiffness and hybridized block SBP matrices**
   (`\label{def:sbp-hybrid-operator}`):
   `skewStiffnessMatrix` (`S = 2 P D - Vᵀ B V`), skew-symmetry `skewStiffnessMatrix_skew`, row-sum
   identity `skewStiffnessMatrix_row_sum`, hybridized `(N + 2) × (N + 2)` SBP block operator
   `hybridSBPMatrix` (`2Q`), block symmetry `hybridSBPMatrix_add_transpose`, and all-ones nullity
   `hybridSBPMatrix_mulVec_one`.
4. **Hybrid flux-differencing divergence, complementary grids, and subcell telescoping**
   (`\label{def:sbp-hybrid-flux-diff}`, `\label{thm:sbp-hybrid-subcell-telescoping}`):
   `complementaryNodes`, `hybridBlockDiv`, `hybridFluxDiv`, block-to-expanded equivalence
   `hybridBlockDiv_eq_hybridFluxDiv`, arithmetic-mean reduction `hybridFluxDiv_arithmeticMean`,
   telescoping subcell fluxes `hybridSubcellFlux`, algebraic conservation
   `sum_hybridFluxDiv_eq_sub`, right-face recovery `hybridSubcellFlux_last`, uniqueness
   `existsUnique_hybridSubcellFlux`, and closed-grid GLL reduction
   `hybridSubcellFlux_gll_eq_subcellFlux`.
5. **Semi-discrete conservation, entropy balance, and non-vacuity witnesses**
   (`\label{thm:sbp-hybrid-entropy}`, `\label{prop:sbp-gl-witnesses}`):
   `hasDerivAt_discreteMass_hybridFluxDiv`, `sum_dotProduct_hybridFluxDiv_eq`,
   `hasDerivAt_discreteEntropy_hybridFluxDiv`, plus concrete `P = 0` and `P = 1` Gauss–Legendre
   GSBP and Burgers subcell-telescoping witnesses and negative sharpness counterexamples.

## Main declarations

- `NumericalAnalysis.SummationByParts`: `boundaryInterpMatrix`, `refBoundaryInterpMatrix`,
  `boundaryInterpMatrix_mulVec_eval_poly`, `sum_boundaryInterpMatrix_row`,
  `refBoundaryInterpMatrix_mulVec_eval_poly`, `sum_refBoundaryInterpMatrix_row`,
  `refBoundaryInterpMatrix_gllRefNodes`, `genBoundaryOp`, `genBoundaryOp_boundaryRestriction`,
  `IsGenFSBPOperator`, `IsGenFSBPOperator.discrete_ibp`,
  `IsGenFSBPOperator.discrete_ibp_endpoints`, `IsGenFSBPOperator.mulVec_one_eq_zero`,
  `IsGenFSBPOperator.row_sum_eq_zero`, `IsGenFSBPOperator.interp_row_sum_eq_one`,
  `IsGenFSBPOperator.quadrature_exact_deriv_mul`, `IsGenFSBPOperator.sum_weights_eq_length`,
  `IsFSBPOperator.toIsGenFSBPOperator`, `glDiffMatrix`, `sum_glDiffMatrix_row`,
  `glDiffMatrix_mulVec_eval_poly`, `gl_gsbp_identity`, `isGenFSBPOperator_gl`,
  `skewStiffnessMatrix`, `skewStiffnessMatrix_add_transpose`, `skewStiffnessMatrix_skew`,
  `skewStiffnessMatrix_row_sum`, `skewStiffnessMatrix_mulVec_one`, `hybridSBPMatrix`,
  `hybridSBPMatrix_add_transpose`, `hybridSBPMatrix_mulVec_one`, `complementaryNodes`,
  `complementaryNodes_zero`, `complementaryNodes_succ`, `complementaryNodes_last_eq_right`,
  `strictMono_complementaryNodes`, `hybridBlockDiv`, `hybridFluxDiv`,
  `hybridBlockDiv_eq_hybridFluxDiv`, `hybridFluxDiv_arithmeticMean`, `hybridFluxDiv_const_eq_zero`,
  `hybridSubcellFlux`, `hybridSubcellFlux_zero`, `hybridSubcellFlux_succ`,
  `hybridSubcellFlux_sub_eq_hybridFluxDiv`, `sum_hybridFluxDiv_eq_sub`, `hybridSubcellFlux_last`,
  `existsUnique_hybridSubcellFlux`, `existsUnique_hybridSubcellFlux_of_genFSBP`,
  `hybridFluxDiv_gll_eq`, `hybridSubcellFlux_gll_eq_subcellFlux`,
  `hasDerivAt_discreteMass_hybridFluxDiv`, `sum_dotProduct_hybridFluxDiv_eq`,
  `hasDerivAt_discreteEntropy_hybridFluxDiv`, `glRefNodes_zero_zero`, `glRefWeights_zero_zero`,
  `glDiffMatrix_zero`, `isGenFSBPOperator_gl_zero`, `glRefNodes_one_zero`, `glRefNodes_one_one`,
  `glRefWeights_one_zero`, `glRefWeights_one_one`, `glDiffMatrix_one_apply`,
  `isGenFSBPOperator_gl_one`, `burgers_gl_one_subcell_telescoping`,
  `not_hybridSubcellFlux_last_of_nonsymmetric`.
-/

@[expose] public section

namespace NumericalAnalysis.SummationByParts

open scoped Matrix Polynomial

/-! ### 1. Polynomial Boundary Interpolation Matrices -/

section BoundaryInterpolation

/-- Lagrange boundary interpolation matrix `V ∈ ℝ^{2 × N}` evaluating the nodal interpolant at
endpoints `xL` (row `0`) and `xR` (row `1`) from nodes `x : Fin N → ℝ`. -/
noncomputable def boundaryInterpMatrix {N : ℕ} (x : Fin N → ℝ) (xL xR : ℝ) :
    Matrix (Fin 2) (Fin N) ℝ :=
  Matrix.of fun b j ↦
    (Lagrange.basis Finset.univ x j).eval (if b = 0 then xL else xR)

theorem boundaryInterpMatrix_def {N : ℕ} (x : Fin N → ℝ) (xL xR : ℝ) :
    boundaryInterpMatrix x xL xR = Matrix.of fun b j ↦
      (Lagrange.basis Finset.univ x j).eval (if b = 0 then xL else xR) := rfl

@[simp, grind =]
theorem boundaryInterpMatrix_apply {N : ℕ} (x : Fin N → ℝ) (xL xR : ℝ) (b : Fin 2) (j : Fin N) :
    boundaryInterpMatrix x xL xR b j =
      (Lagrange.basis Finset.univ x j).eval (if b = 0 then xL else xR) := rfl

/-- Exact polynomial endpoint evaluation via `boundaryInterpMatrix`: for injective nodes `x` and
any polynomial `p` with `p.natDegree < N`, multiplying `boundaryInterpMatrix x xL xR` by nodal
values of `p` recovers `(p.eval xL, p.eval xR)`. -/
theorem boundaryInterpMatrix_mulVec_eval_poly {N : ℕ} {x : Fin N → ℝ}
    (hx : Function.Injective x) (xL xR : ℝ) {p : ℝ[X]} (hp : p.natDegree < N) :
    (boundaryInterpMatrix x xL xR *ᵥ fun j ↦ p.eval (x j)) 0 = p.eval xL ∧
      (boundaryInterpMatrix x xL xR *ᵥ fun j ↦ p.eval (x j)) 1 = p.eval xR := by
  have hdeg : p.degree < (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hp)
  have hinterp := Lagrange.eq_interpolate hx.injOn hdeg
  constructor
  · have hv := congrArg (fun r : ℝ[X] ↦ r.eval xL) hinterp
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hv
    rw [Matrix.mulVec, dotProduct, hv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [boundaryInterpMatrix_apply, Polynomial.eval_mul, mul_comm]
  · have hv := congrArg (fun r : ℝ[X] ↦ r.eval xR) hinterp
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hv
    rw [Matrix.mulVec, dotProduct, hv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [boundaryInterpMatrix_apply, Polynomial.eval_mul, mul_comm]

/-- For injective nodes `x` with `0 < N`, every row of `boundaryInterpMatrix x xL xR` sums to
`1`. -/
theorem sum_boundaryInterpMatrix_row {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ}
    (hx : Function.Injective x) (xL xR : ℝ) (b : Fin 2) :
    ∑ j : Fin N, boundaryInterpMatrix x xL xR b j = 1 := by
  have hpoly := boundaryInterpMatrix_mulVec_eval_poly hx xL xR (p := (1 : ℝ[X]))
    (by simp [hN])
  fin_cases b
  · simpa [Matrix.mulVec, dotProduct] using hpoly.1
  · simpa [Matrix.mulVec, dotProduct] using hpoly.2

/-- Reference `(P + 1)`-point Gauss–Legendre boundary interpolation matrix on `[-1, 1]`. -/
noncomputable def refBoundaryInterpMatrix (P : ℕ) : Matrix (Fin 2) (Fin (P + 1)) ℝ :=
  boundaryInterpMatrix (glRefNodes P) (-1) 1

theorem refBoundaryInterpMatrix_def (P : ℕ) :
    refBoundaryInterpMatrix P = boundaryInterpMatrix (glRefNodes P) (-1) 1 := rfl

@[simp, grind =]
theorem refBoundaryInterpMatrix_apply (P : ℕ) (b : Fin 2) (j : Fin (P + 1)) :
    refBoundaryInterpMatrix P b j =
      (Lagrange.basis Finset.univ (glRefNodes P) j).eval (if b = 0 then -1 else 1) := rfl

/-- Exact polynomial endpoint evaluation of `refBoundaryInterpMatrix P` for `p.natDegree ≤ P`. -/
theorem refBoundaryInterpMatrix_mulVec_eval_poly {P : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ P) :
    (refBoundaryInterpMatrix P *ᵥ fun j ↦ p.eval (glRefNodes P j)) 0 = p.eval (-1) ∧
      (refBoundaryInterpMatrix P *ᵥ fun j ↦ p.eval (glRefNodes P j)) 1 = p.eval 1 :=
  boundaryInterpMatrix_mulVec_eval_poly (injective_glRefNodes P) (-1) 1 (Nat.lt_succ_of_le hp)

/-- Every row of `refBoundaryInterpMatrix P` sums to `1`. -/
theorem sum_refBoundaryInterpMatrix_row (P : ℕ) (b : Fin 2) :
    ∑ j : Fin (P + 1), refBoundaryInterpMatrix P b j = 1 :=
  sum_boundaryInterpMatrix_row (Nat.succ_pos P) (injective_glRefNodes P) (-1) 1 b

/-- On closed GLL nodes (`1 ≤ P`), `boundaryInterpMatrix (gllRefNodes P) (-1) 1` collapses
identically to the endpoint restriction matrix `boundaryRestriction (P + 1)`. -/
theorem refBoundaryInterpMatrix_gllRefNodes {P : ℕ} (hP : 1 ≤ P) :
    boundaryInterpMatrix (gllRefNodes P) (-1) 1 = boundaryRestriction (P + 1) := by
  have hinj : Set.InjOn (gllRefNodes P) (Finset.univ : Finset (Fin (P + 1))) :=
    (injective_gllRefNodes P).injOn
  ext b j
  rw [boundaryInterpMatrix_apply, boundaryRestriction_apply, Nat.add_sub_cancel]
  fin_cases b
  · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte]
    have hL : (-1 : ℝ) = gllRefNodes P 0 := (gllRefNodes_zero P).symm
    by_cases hj0 : j.1 = 0
    · have hj : j = 0 := Fin.ext hj0
      subst hj
      simp only [Fin.val_zero, ↓reduceIte]
      rw [hL, Lagrange.eval_basis_self hinj (Finset.mem_univ (0 : Fin (P + 1)))]
    · have hne : j ≠ 0 := fun h ↦ hj0 (congrArg Fin.val h)
      simp only [hj0, ↓reduceIte]
      rw [hL, Lagrange.eval_basis_of_ne hne (Finset.mem_univ (0 : Fin (P + 1)))]
  · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte]
    have hR : (1 : ℝ) = gllRefNodes P (Fin.last P) := (gllRefNodes_last hP).symm
    by_cases hjP : j.1 = P
    · have hj : j = Fin.last P := Fin.ext hjP
      subst hj
      simp only [Fin.val_last, ↓reduceIte]
      conv_lhs => rw [hR]
      rw [Lagrange.eval_basis_self hinj (Finset.mem_univ (Fin.last P))]
    · have hne : j ≠ Fin.last P := fun h ↦ hjP (congrArg Fin.val h)
      simp only [hjP, ↓reduceIte]
      conv_lhs => rw [hR]
      rw [Lagrange.eval_basis_of_ne hne (Finset.mem_univ (Fin.last P))]

end BoundaryInterpolation

/-! ### 2. Generalized FSBP Operators and Gauss–Legendre Collocation -/

section GeneralizedFSBP

/-- Generalized lifted boundary operator `Vᵀ B V ∈ ℝ^{N × N}` associated with a boundary
projection matrix `V ∈ ℝ^{2 × N}`. -/
def genBoundaryOp {N : ℕ} (V : Matrix (Fin 2) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Vᵀ * boundaryMatrix * V

theorem genBoundaryOp_def {N : ℕ} (V : Matrix (Fin 2) (Fin N) ℝ) :
    genBoundaryOp V = Vᵀ * boundaryMatrix * V := rfl

@[simp, grind =]
theorem genBoundaryOp_apply {N : ℕ} (V : Matrix (Fin 2) (Fin N) ℝ) (i j : Fin N) :
    genBoundaryOp V i j = V 1 i * V 1 j - V 0 i * V 0 j := by
  rw [genBoundaryOp_def, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    boundaryMatrix_zero_zero, boundaryMatrix_zero_one, boundaryMatrix_one_zero,
    boundaryMatrix_one_one, Fin.isValue]
  ring

/-- Symmetry of the generalized boundary matrix `genBoundaryOp V`. -/
theorem genBoundaryOp_transpose {N : ℕ} (V : Matrix (Fin 2) (Fin N) ℝ) :
    (genBoundaryOp V)ᵀ = genBoundaryOp V := by
  ext i j
  simp only [Matrix.transpose_apply, genBoundaryOp_apply]
  ring

/-- On `V = boundaryRestriction N`, `genBoundaryOp` recovers `sbpBoundaryOp N`. -/
theorem genBoundaryOp_boundaryRestriction (N : ℕ) :
    genBoundaryOp (boundaryRestriction N) = sbpBoundaryOp N := by
  rw [genBoundaryOp_def, sbpBoundaryOp_def]

/-- Quadratic-form identity `uᵀ (Vᵀ B V) v = (V u)ᵀ B (V v)`. -/
theorem genBoundaryOp_dotProduct_mulVec {N : ℕ} (V : Matrix (Fin 2) (Fin N) ℝ) (u v : Fin N → ℝ) :
    u ⬝ᵥ (genBoundaryOp V *ᵥ v) = (V *ᵥ u) ⬝ᵥ (boundaryMatrix *ᵥ (V *ᵥ v)) := by
  rw [genBoundaryOp_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Generalized diagonal-norm `F`-exact FSBP operator predicate on an `N`-node grid `x` in
`[xL, xR]` with boundary projection `V ∈ ℝ^{2 × N}`:
(i) `D (nodalEval x u) = nodalDeriv x u` for all `u ∈ F`,
(ii) `(V *ᵥ nodalEval x u) 0 = u xL` and `(V *ᵥ nodalEval x u) 1 = u xR` for all `u ∈ F`,
(iii) `p i > 0` for all `i`, and
(iv) `Q + Qᵀ = Vᵀ B V` where `Q = diag(p) D`. -/
def IsGenFSBPOperator {N : ℕ} (F : Submodule ℝ (ℝ → ℝ)) (x : Fin N → ℝ) (xL xR : ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin 2) (Fin N) ℝ) : Prop :=
  (∀ u ∈ F, D *ᵥ nodalEval x u = nodalDeriv x u) ∧
    (∀ u ∈ F, (V *ᵥ nodalEval x u) 0 = u xL ∧ (V *ᵥ nodalEval x u) 1 = u xR) ∧
    (∀ i, 0 < p i) ∧
    stiffnessMatrix p D + (stiffnessMatrix p D)ᵀ = genBoundaryOp V

theorem isGenFSBPOperator_def {N : ℕ} (F : Submodule ℝ (ℝ → ℝ)) (x : Fin N → ℝ) (xL xR : ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin 2) (Fin N) ℝ) :
    IsGenFSBPOperator F x xL xR p D V =
      ((∀ u ∈ F, D *ᵥ nodalEval x u = nodalDeriv x u) ∧
        (∀ u ∈ F, (V *ᵥ nodalEval x u) 0 = u xL ∧ (V *ᵥ nodalEval x u) 1 = u xR) ∧
        (∀ i, 0 < p i) ∧
        stiffnessMatrix p D + (stiffnessMatrix p D)ᵀ = genBoundaryOp V) := rfl

@[simp, grind =]
theorem isGenFSBPOperator_iff {N : ℕ} (F : Submodule ℝ (ℝ → ℝ)) (x : Fin N → ℝ) (xL xR : ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin 2) (Fin N) ℝ) :
    IsGenFSBPOperator F x xL xR p D V ↔
      (∀ u ∈ F, D *ᵥ nodalEval x u = nodalDeriv x u) ∧
        (∀ u ∈ F, (V *ᵥ nodalEval x u) 0 = u xL ∧ (V *ᵥ nodalEval x u) 1 = u xR) ∧
        (∀ i, 0 < p i) ∧
        stiffnessMatrix p D + (stiffnessMatrix p D)ᵀ = genBoundaryOp V := Iff.rfl

/-- Any closed-grid FSBP operator promotes to a generalized FSBP operator with boundary projection
`V = boundaryRestriction N`. -/
theorem IsFSBPOperator.toIsGenFSBPOperator {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} {xL xR : ℝ} (hG : IsClosedGrid xL xR x)
    (h : IsFSBPOperator F x p D) :
    IsGenFSBPOperator F x xL xR p D (boundaryRestriction N) := by
  refine ⟨h.1, fun u _ ↦ ?_, h.2.1, ?_⟩
  · rw [boundaryRestriction_mulVec_zero hG.pos, boundaryRestriction_mulVec_one hG.pos,
      nodalEval_apply, nodalEval_apply, hG.left_eq, hG.right_eq]
    exact ⟨rfl, rfl⟩
  · rw [genBoundaryOp_boundaryRestriction]
    exact h.2.2

namespace IsGenFSBPOperator

variable {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x : Fin N → ℝ} {xL xR : ℝ} {p : Fin N → ℝ}
  {D : Matrix (Fin N) (Fin N) ℝ} {V : Matrix (Fin 2) (Fin N) ℝ}

/-- Exact nodal differentiation on `F`. -/
theorem exact (h : IsGenFSBPOperator F x xL xR p D V) {u : ℝ → ℝ} (hu : u ∈ F) :
    D *ᵥ nodalEval x u = nodalDeriv x u := h.1 u hu

/-- Exact boundary endpoint projection on `F`. -/
theorem boundary_eval (h : IsGenFSBPOperator F x xL xR p D V) {u : ℝ → ℝ} (hu : u ∈ F) :
    (V *ᵥ nodalEval x u) 0 = u xL ∧ (V *ᵥ nodalEval x u) 1 = u xR := h.2.1 u hu

/-- Strict positivity of every diagonal quadrature weight `p i > 0`. -/
theorem weight_pos (h : IsGenFSBPOperator F x xL xR p D V) (i : Fin N) : 0 < p i := h.2.2.1 i

/-- Generalized summation-by-parts matrix identity `Q + Qᵀ = Vᵀ B V`. -/
theorem sbp_eq (h : IsGenFSBPOperator F x xL xR p D V) :
    stiffnessMatrix p D + (stiffnessMatrix p D)ᵀ = genBoundaryOp V := h.2.2.2

/-- Monotonicity of `IsGenFSBPOperator` under shrinking the exactness space `F' ≤ F`. -/
theorem mono (h : IsGenFSBPOperator F x xL xR p D V) {F' : Submodule ℝ (ℝ → ℝ)} (hF' : F' ≤ F) :
    IsGenFSBPOperator F' x xL xR p D V :=
  ⟨fun u hu ↦ h.1 u (hF' hu), fun u hu ↦ h.2.1 u (hF' hu), h.weight_pos, h.sbp_eq⟩

/-- Discrete integration by parts: `uᵀ P D v + uᵀ Dᵀ P v = (V u)ᵀ B (V v)`. -/
theorem discrete_ibp (h : IsGenFSBPOperator F x xL xR p D V) (u v : Fin N → ℝ) :
    u ⬝ᵥ (Matrix.diagonal p *ᵥ (D *ᵥ v)) + u ⬝ᵥ (Dᵀ *ᵥ (Matrix.diagonal p *ᵥ v)) =
      (V *ᵥ u) ⬝ᵥ (boundaryMatrix *ᵥ (V *ᵥ v)) := by
  have hQT : (stiffnessMatrix p D)ᵀ = Dᵀ * Matrix.diagonal p := by
    rw [stiffnessMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose]
  calc
    u ⬝ᵥ (Matrix.diagonal p *ᵥ (D *ᵥ v)) + u ⬝ᵥ (Dᵀ *ᵥ (Matrix.diagonal p *ᵥ v))
      = u ⬝ᵥ (stiffnessMatrix p D *ᵥ v) + u ⬝ᵥ ((stiffnessMatrix p D)ᵀ *ᵥ v) := by
          rw [hQT, stiffnessMatrix_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = u ⬝ᵥ ((stiffnessMatrix p D + (stiffnessMatrix p D)ᵀ) *ᵥ v) := by
          rw [Matrix.add_mulVec, dotProduct_add]
    _ = u ⬝ᵥ (genBoundaryOp V *ᵥ v) := by rw [h.sbp_eq]
    _ = (V *ᵥ u) ⬝ᵥ (boundaryMatrix *ᵥ (V *ᵥ v)) := genBoundaryOp_dotProduct_mulVec V u v

/-- Endpoint form of discrete integration by parts on `u, v ∈ F`. -/
theorem discrete_ibp_endpoints (h : IsGenFSBPOperator F x xL xR p D V) {u v : ℝ → ℝ}
    (hu : u ∈ F) (hv : v ∈ F) :
    nodalEval x u ⬝ᵥ (Matrix.diagonal p *ᵥ (D *ᵥ nodalEval x v)) +
        nodalEval x u ⬝ᵥ (Dᵀ *ᵥ (Matrix.diagonal p *ᵥ nodalEval x v)) =
      u xR * v xR - u xL * v xL := by
  rw [h.discrete_ibp]
  have hbu := h.boundary_eval hu
  have hbv := h.boundary_eval hv
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, boundaryMatrix_zero_zero,
    boundaryMatrix_zero_one, boundaryMatrix_one_zero, boundaryMatrix_one_one, Fin.isValue]
  change (V *ᵥ nodalEval x u) 0 * (-1 * (V *ᵥ nodalEval x v) 0 + 0 * (V *ᵥ nodalEval x v) 1) +
      (V *ᵥ nodalEval x u) 1 * (0 * (V *ᵥ nodalEval x v) 0 + 1 * (V *ᵥ nodalEval x v) 1) = _
  rw [hbu.1, hbu.2, hbv.1, hbv.2]
  ring

/-- Differentiation of constants: if `1 ∈ F`, then `D 1 = 0`. -/
theorem mulVec_one_eq_zero (h : IsGenFSBPOperator F x xL xR p D V)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) : D *ᵥ (fun _ ↦ 1) = 0 := by
  simpa [nodalEval_const, nodalDeriv_const] using h.exact h1

/-- Every row sum of `D` vanishes when `1 ∈ F`. -/
theorem row_sum_eq_zero (h : IsGenFSBPOperator F x xL xR p D V)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (i : Fin N) : ∑ j : Fin N, D i j = 0 := by
  have hi := congr_fun (h.mulVec_one_eq_zero h1) i
  simpa [Matrix.mulVec, dotProduct] using hi

/-- Boundary interpolation preserves constants when `1 ∈ F`: `V 1 = 1`. -/
theorem interp_mulVec_one (h : IsGenFSBPOperator F x xL xR p D V)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) : (V *ᵥ fun _ ↦ 1) 0 = 1 ∧ (V *ᵥ fun _ ↦ 1) 1 = 1 := by
  simpa [nodalEval_const] using h.boundary_eval h1

/-- Every row sum of `V` equals `1` when `1 ∈ F`. -/
theorem interp_row_sum_eq_one (h : IsGenFSBPOperator F x xL xR p D V)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (b : Fin 2) : ∑ j : Fin N, V b j = 1 := by
  have hb := h.interp_mulVec_one h1
  fin_cases b
  · simpa [Matrix.mulVec, dotProduct] using hb.1
  · simpa [Matrix.mulVec, dotProduct] using hb.2

/-- Exactness of the `P`-quadrature on product derivatives `(u v)' = u v' + u' v` for all
`u, v ∈ F`. -/
theorem quadrature_exact_deriv_mul (h : IsGenFSBPOperator F x xL xR p D V) {u v : ℝ → ℝ}
    (hu : u ∈ F) (hv : v ∈ F) :
    ∑ i : Fin N, p i * (u (x i) * deriv v (x i) + deriv u (x i) * v (x i)) =
      u xR * v xR - u xL * v xL := by
  have hibp := h.discrete_ibp_endpoints hu hv
  have h1 : nodalEval x u ⬝ᵥ (Matrix.diagonal p *ᵥ (D *ᵥ nodalEval x v)) =
      ∑ i : Fin N, p i * (u (x i) * deriv v (x i)) := by
    rw [h.exact hv]
    simp only [dotProduct, Matrix.mulVec_diagonal, nodalEval_apply, nodalDeriv_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : nodalEval x u ⬝ᵥ (Dᵀ *ᵥ (Matrix.diagonal p *ᵥ nodalEval x v)) =
      ∑ i : Fin N, p i * (deriv u (x i) * v (x i)) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, h.exact hu]
    simp only [dotProduct, Matrix.mulVec_diagonal, nodalEval_apply, nodalDeriv_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2, ← Finset.sum_add_distrib] at hibp
  have hsum :
      ∑ i : Fin N, (p i * (u (x i) * deriv v (x i)) + p i * (deriv u (x i) * v (x i))) =
        ∑ i : Fin N, p i * (u (x i) * deriv v (x i) + deriv u (x i) * v (x i)) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rwa [← hsum]

/-- Exactness of the total quadrature weight: if `1, id ∈ F`, then `∑ i, p i = xR - xL`. -/
theorem sum_weights_eq_length (h : IsGenFSBPOperator F x xL xR p D V)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (hid : (fun t : ℝ ↦ t) ∈ F) :
    ∑ i : Fin N, p i = xR - xL := by
  simpa [deriv_const, deriv_id''] using h.quadrature_exact_deriv_mul h1 hid

end IsGenFSBPOperator

/-- Reference `(P + 1) × (P + 1)` Gauss–Legendre nodal differentiation matrix on `(-1, 1)`. -/
noncomputable def glDiffMatrix (P : ℕ) : Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ :=
  DiscontinuousGalerkin.diffMatrix1D (glRefNodes P)

theorem glDiffMatrix_def (P : ℕ) :
    glDiffMatrix P = DiscontinuousGalerkin.diffMatrix1D (glRefNodes P) := rfl

@[simp, grind =]
theorem glDiffMatrix_apply (P : ℕ) (i j : Fin (P + 1)) :
    glDiffMatrix P i j =
      (Lagrange.basis Finset.univ (glRefNodes P) j).derivative.eval (glRefNodes P i) := rfl

/-- Every row of `glDiffMatrix P` sums to `0`. -/
theorem sum_glDiffMatrix_row (P : ℕ) (i : Fin (P + 1)) :
    ∑ j : Fin (P + 1), glDiffMatrix P i j = 0 :=
  DiscontinuousGalerkin.sum_diffMatrix1D_row (injective_glRefNodes P) i

/-- Polynomial differentiation exactness of `glDiffMatrix P` for `p.natDegree ≤ P`. -/
theorem glDiffMatrix_mulVec_eval_poly {P : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ P) :
    (glDiffMatrix P).mulVec (fun i ↦ p.eval (glRefNodes P i)) =
      fun i ↦ p.derivative.eval (glRefNodes P i) := by
  have hdeg : p.degree < (Finset.univ : Finset (Fin (P + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  have hinterp := Lagrange.eq_interpolate (injective_glRefNodes P).injOn hdeg
  ext i
  have hderiv := congrArg (fun r : ℝ[X] ↦ r.derivative.eval (glRefNodes P i)) hinterp
  rw [Lagrange.interpolate_apply, map_sum, Polynomial.eval_finsetSum] at hderiv
  rw [hderiv, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, glDiffMatrix_apply,
    mul_comm]

/-- **General-degree Gauss–Legendre generalized SBP identity** for every `P : ℕ`:
`Q + Qᵀ = V_fᵀ B V_f` where `Q = diag(glRefWeights P) * glDiffMatrix P` and
`V_f = refBoundaryInterpMatrix P`. -/
theorem gl_gsbp_identity (P : ℕ) :
    stiffnessMatrix (glRefWeights P) (glDiffMatrix P) +
        (stiffnessMatrix (glRefWeights P) (glDiffMatrix P))ᵀ =
      genBoundaryOp (refBoundaryInterpMatrix P) := by
  have hinj : Set.InjOn (glRefNodes P) (Finset.univ : Finset (Fin (P + 1))) :=
    (injective_glRefNodes P).injOn
  have hbasis_deg : ∀ m : Fin (P + 1),
      (Lagrange.basis Finset.univ (glRefNodes P) m).natDegree ≤ P := fun m ↦ by
    have hd := Lagrange.degree_basis hinj (Finset.mem_univ m)
    rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hd
    exact Polynomial.natDegree_le_iff_degree_le.mpr hd.le
  ext j k
  rw [Matrix.add_apply, Matrix.transpose_apply, stiffnessMatrix_apply, stiffnessMatrix_apply,
    genBoundaryOp_apply, refBoundaryInterpMatrix_apply, refBoundaryInterpMatrix_apply,
    refBoundaryInterpMatrix_apply, refBoundaryInterpMatrix_apply]
  set ℓj : ℝ[X] := Lagrange.basis Finset.univ (glRefNodes P) j
  set ℓk : ℝ[X] := Lagrange.basis Finset.univ (glRefNodes P) k
  have hdeg_prod : (ℓj * ℓk).derivative.natDegree ≤ 2 * P + 1 := by
    have hmul : (ℓj * ℓk).natDegree ≤ P + P :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hbasis_deg j) (hbasis_deg k))
    have hder := Polynomial.natDegree_derivative_le (ℓj * ℓk)
    omega
  have hkronecker : glRefWeights P j * glDiffMatrix P j k + glRefWeights P k * glDiffMatrix P k j =
      ∑ i : Fin (P + 1), glRefWeights P i * (ℓj * ℓk).derivative.eval (glRefNodes P i) := by
    have hsingle : ∀ (a : Fin (P + 1)) (q : ℝ[X]),
        ∑ i : Fin (P + 1), glRefWeights P i *
            ((Lagrange.basis Finset.univ (glRefNodes P) a).eval (glRefNodes P i) *
              q.eval (glRefNodes P i)) =
          glRefWeights P a * q.eval (glRefNodes P a) := fun a q ↦ by
      rw [Finset.sum_eq_single a]
      · rw [Lagrange.eval_basis_self hinj (Finset.mem_univ a), one_mul]
      · intro i _ hia
        rw [Lagrange.eval_basis_of_ne hia.symm (Finset.mem_univ i), zero_mul, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ a) hmem
    have h1 := hsingle j ℓk.derivative
    have h2 := hsingle k ℓj.derivative
    change _ = glRefWeights P j * glDiffMatrix P j k at h1
    change _ = glRefWeights P k * glDiffMatrix P k j at h2
    rw [← h1, ← h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul]
    ring
  rw [hkronecker, glRefWeights_exact P hdeg_prod]
  have hftc : ∫ ξ in (-1 : ℝ)..1, (ℓj * ℓk).derivative.eval ξ =
      (ℓj * ℓk).eval 1 - (ℓj * ℓk).eval (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ (ℓj * ℓk).hasDerivAt ξ)
      ((continuous_iff_continuousAt.mpr fun ξ ↦
        ((ℓj * ℓk).derivative.hasDerivAt ξ).continuousAt).intervalIntegrable (-1) 1)
  rw [hftc, Polynomial.eval_mul, Polynomial.eval_mul]
  simp

/-- **General-degree Gauss–Legendre generalized FSBP theorem** for every `P : ℕ`. -/
theorem isGenFSBPOperator_gl (P : ℕ) :
    IsGenFSBPOperator (polySubmodule P) (glRefNodes P) (-1) 1 (glRefWeights P) (glDiffMatrix P)
      (refBoundaryInterpMatrix P) := by
  refine ⟨?_, ?_, glRefWeights_pos P, gl_gsbp_identity P⟩
  · intro u hu
    obtain ⟨p, hp, rfl⟩ := (mem_polySubmodule_iff P u).mp hu
    rw [nodalEval_def, glDiffMatrix_mulVec_eval_poly hp]
    ext i
    rw [nodalDeriv_apply, (p.hasDerivAt (glRefNodes P i)).deriv]
  · intro u hu
    obtain ⟨p, hp, rfl⟩ := (mem_polySubmodule_iff P u).mp hu
    exact refBoundaryInterpMatrix_mulVec_eval_poly hp

end GeneralizedFSBP

/-! ### 3. Skew-Symmetric Stiffness and Hybridized Block SBP Operators -/

section HybridOperator

/-- Skew-symmetric interior stiffness matrix `S = 2 P D - Vᵀ B V ∈ ℝ^{N × N}` associated with
diagonal weights `p`, differentiation matrix `D`, and boundary projection `V`. -/
def skewStiffnessMatrix {N : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (V : Matrix (Fin 2) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (2 : ℝ) • stiffnessMatrix p D - genBoundaryOp V

theorem skewStiffnessMatrix_def {N : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (V : Matrix (Fin 2) (Fin N) ℝ) :
    skewStiffnessMatrix p D V = (2 : ℝ) • stiffnessMatrix p D - genBoundaryOp V := rfl

@[simp, grind =]
theorem skewStiffnessMatrix_apply {N : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (V : Matrix (Fin 2) (Fin N) ℝ) (i j : Fin N) :
    skewStiffnessMatrix p D V i j = 2 * p i * D i j - (V 1 i * V 1 j - V 0 i * V 0 j) := by
  rw [skewStiffnessMatrix_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    stiffnessMatrix_apply, genBoundaryOp_apply]
  ring

/-- Under the generalized SBP relation `Q + Qᵀ = Vᵀ B V`, `S + Sᵀ = 0`. -/
theorem skewStiffnessMatrix_add_transpose {N : ℕ} {p : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} {V : Matrix (Fin 2) (Fin N) ℝ}
    (hsbp : stiffnessMatrix p D + (stiffnessMatrix p D)ᵀ = genBoundaryOp V) :
    skewStiffnessMatrix p D V + (skewStiffnessMatrix p D V)ᵀ = 0 := by
  rw [skewStiffnessMatrix_def, Matrix.transpose_sub, Matrix.transpose_smul,
    genBoundaryOp_transpose]
  ext i j
  have hij := congr_fun (congr_fun hsbp i) j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
    Matrix.zero_apply, smul_eq_mul] at hij ⊢
  linarith

/-- Entrywise skew-symmetry `S j i = -S i j` whenever `stiffnessMatrix p D + (stiffnessMatrix p D)ᵀ
= genBoundaryOp V`. -/
theorem skewStiffnessMatrix_skew {N : ℕ} {p : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} {V : Matrix (Fin 2) (Fin N) ℝ}
    (hsbp : stiffnessMatrix p D + (stiffnessMatrix p D)ᵀ = genBoundaryOp V) (i j : Fin N) :
    skewStiffnessMatrix p D V j i = -skewStiffnessMatrix p D V i j := by
  have hij := congr_fun (congr_fun (skewStiffnessMatrix_add_transpose hsbp) i) j
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at hij
  linarith

/-- Row-sum identity for `skewStiffnessMatrix`: when rows of `D` sum to `0` and rows of `V` sum to
`1`, `∑ j, S i j = V 0 i - V 1 i`. -/
theorem skewStiffnessMatrix_row_sum {N : ℕ} {p : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} {V : Matrix (Fin 2) (Fin N) ℝ}
    (hD : ∀ i, ∑ j : Fin N, D i j = 0) (hV : ∀ b, ∑ j : Fin N, V b j = 1) (i : Fin N) :
    ∑ j : Fin N, skewStiffnessMatrix p D V i j = V 0 i - V 1 i := by
  have hS : ∀ j : Fin N, skewStiffnessMatrix p D V i j =
      2 * p i * D i j - V 1 i * V 1 j + V 0 i * V 0 j := fun j ↦ by
    rw [skewStiffnessMatrix_apply]; ring
  rw [Finset.sum_congr rfl fun j _ ↦ hS j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hD i, hV 0, hV 1]
  ring

/-- Vector form of `skewStiffnessMatrix_row_sum`: `S *ᵥ 1 = fun i ↦ V 0 i - V 1 i`. -/
theorem skewStiffnessMatrix_mulVec_one {N : ℕ} {p : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} {V : Matrix (Fin 2) (Fin N) ℝ}
    (hD : ∀ i, ∑ j : Fin N, D i j = 0) (hV : ∀ b, ∑ j : Fin N, V b j = 1) :
    skewStiffnessMatrix p D V *ᵥ (fun _ ↦ 1) = fun i ↦ V 0 i - V 1 i := by
  ext i
  simpa [Matrix.mulVec, dotProduct] using skewStiffnessMatrix_row_sum hD hV i

/-- Chan's hybridized `(N + 2) × (N + 2)` SBP block matrix
`2Q = [[S, Vᵀ B], [-B V, B]]` indexed on `Fin N ⊕ Fin 2`. -/
def hybridSBPMatrix {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin 2) (Fin N) ℝ) :
    Matrix (Fin N ⊕ Fin 2) (Fin N ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks S (Vᵀ * boundaryMatrix) (-boundaryMatrix * V) boundaryMatrix

theorem hybridSBPMatrix_def {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    (V : Matrix (Fin 2) (Fin N) ℝ) :
    hybridSBPMatrix S V = Matrix.fromBlocks S (Vᵀ * boundaryMatrix) (-boundaryMatrix * V)
      boundaryMatrix := rfl

@[simp, grind =]
theorem hybridSBPMatrix_inl_inl {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    (V : Matrix (Fin 2) (Fin N) ℝ) (i k : Fin N) :
    hybridSBPMatrix S V (Sum.inl i) (Sum.inl k) = S i k := rfl

@[simp, grind =]
theorem hybridSBPMatrix_inl_inr {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    (V : Matrix (Fin 2) (Fin N) ℝ) (i : Fin N) (b : Fin 2) :
    hybridSBPMatrix S V (Sum.inl i) (Sum.inr b) = if b = 0 then -V 0 i else V 1 i := by
  rw [hybridSBPMatrix_def, Matrix.fromBlocks_apply₁₂, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases b
  · simp [boundaryMatrix_zero_zero, boundaryMatrix_one_zero]
  · simp [boundaryMatrix_zero_one, boundaryMatrix_one_one]

@[simp, grind =]
theorem hybridSBPMatrix_inr_inl {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    (V : Matrix (Fin 2) (Fin N) ℝ) (b : Fin 2) (k : Fin N) :
    hybridSBPMatrix S V (Sum.inr b) (Sum.inl k) = if b = 0 then V 0 k else -V 1 k := by
  rw [hybridSBPMatrix_def, Matrix.fromBlocks_apply₂₁, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases b
  · simp [boundaryMatrix_zero_zero, boundaryMatrix_zero_one]
  · simp [boundaryMatrix_one_zero, boundaryMatrix_one_one]

@[simp, grind =]
theorem hybridSBPMatrix_inr_inr {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    (V : Matrix (Fin 2) (Fin N) ℝ) (a b : Fin 2) :
    hybridSBPMatrix S V (Sum.inr a) (Sum.inr b) = boundaryMatrix a b := rfl

/-- Hybridized SBP property `2Q + (2Q)ᵀ = diag(0, 2 B)` whenever `S + Sᵀ = 0`. -/
theorem hybridSBPMatrix_add_transpose {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ}
    (V : Matrix (Fin 2) (Fin N) ℝ) (hS : S + Sᵀ = 0) :
    hybridSBPMatrix S V + (hybridSBPMatrix S V)ᵀ =
      Matrix.fromBlocks 0 0 0 ((2 : ℝ) • boundaryMatrix) := by
  ext a b
  rcases a with i | r <;> rcases b with j | c
  · exact congr_fun (congr_fun hS i) j
  · fin_cases c <;> simp
  · fin_cases r <;> simp
  · fin_cases r <;> fin_cases c <;> simp [two_smul]

/-- When `S *ᵥ 1 = V 0 - V 1` and rows of `V` sum to `1`, the hybridized SBP matrix annihilates
the all-ones vector: `(2Q) *ᵥ 1 = 0`. -/
theorem hybridSBPMatrix_mulVec_one {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ}
    {V : Matrix (Fin 2) (Fin N) ℝ}
    (hS : ∀ i, ∑ k : Fin N, S i k = V 0 i - V 1 i) (hV : ∀ b, ∑ k : Fin N, V b k = 1) :
    hybridSBPMatrix S V *ᵥ (fun _ ↦ 1) = 0 := by
  ext a
  rcases a with i | b
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue,
      hybridSBPMatrix_inl_inl, hybridSBPMatrix_inl_inr, one_ne_zero, ↓reduceIte, mul_one,
      Pi.zero_apply]
    rw [hS i]; ring
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue,
      hybridSBPMatrix_inr_inl, hybridSBPMatrix_inr_inr, mul_one, Pi.zero_apply]
    fin_cases b
    · have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
      simp only [h0, ↓reduceIte, boundaryMatrix_zero_zero, boundaryMatrix_zero_one]
      rw [hV 0]; ring
    · have h1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
      simp only [h1, one_ne_zero, ↓reduceIte, boundaryMatrix_one_zero, boundaryMatrix_one_one,
        Finset.sum_neg_distrib]
      rw [hV 1]; ring

end HybridOperator

/-! ### 4. Hybrid Flux-Differencing Divergence, Complementary Grids, and Subcell Telescoping -/

section HybridFluxDiff

/-- Complementary staggered grid `x̄_k = xL + ∑_{j < k} p_j` (`0 ≤ k ≤ N`) associated with left
endpoint `xL` and positive weights `p : Fin N → ℝ`. -/
def complementaryNodes {N : ℕ} (xL : ℝ) (p : Fin N → ℝ) (k : Fin (N + 1)) : ℝ :=
  xL + ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < k.1), p j

theorem complementaryNodes_def {N : ℕ} (xL : ℝ) (p : Fin N → ℝ) (k : Fin (N + 1)) :
    complementaryNodes xL p k =
      xL + ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < k.1), p j := rfl

/-- Left endpoint of the complementary grid: `x̄_0 = xL`. -/
@[simp, grind =]
theorem complementaryNodes_zero {N : ℕ} (xL : ℝ) (p : Fin N → ℝ) :
    complementaryNodes xL p 0 = xL := by simp [complementaryNodes]

/-- Recurrence `x̄_{i+1} = x̄_i + p_i` along consecutive complementary grid interfaces `i : Fin N`.
-/
theorem complementaryNodes_succ {N : ℕ} (xL : ℝ) (p : Fin N → ℝ) (i : Fin N) :
    complementaryNodes xL p i.succ = complementaryNodes xL p i.castSucc + p i := by
  let s : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ j.1 < i.1)
  have hs_succ : Finset.univ.filter (fun j : Fin N ↦ j.1 < i.1 + 1) = insert i s := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s,
      Fin.ext_iff]; omega
  have hi_not : i ∉ s := by simp [s]
  simp only [complementaryNodes_def, Fin.val_succ, Fin.val_castSucc]
  rw [hs_succ, Finset.sum_insert hi_not]; ring

/-- Final complementary grid node `x̄_N = xR` whenever the weights sum to the interval length
`xR - xL`. -/
theorem complementaryNodes_last_eq_right {N : ℕ} {xL xR : ℝ} {p : Fin N → ℝ}
    (hsum : ∑ j : Fin N, p j = xR - xL) :
    complementaryNodes xL p (Fin.last N) = xR := by
  have huniv : Finset.univ.filter (fun j : Fin N ↦ j.1 < N) = Finset.univ := by ext j; simp
  rw [complementaryNodes_def, Fin.val_last, huniv, hsum]; ring

/-- Strictly positive weights produce a strictly increasing complementary staggered grid. -/
theorem strictMono_complementaryNodes {N : ℕ} (xL : ℝ) {p : Fin N → ℝ} (hp : ∀ i, 0 < p i) :
    StrictMono (complementaryNodes xL p) := by
  have hstep : ∀ k : ℕ, (hk : k < N) →
      complementaryNodes xL p ⟨k, by omega⟩ < complementaryNodes xL p ⟨k + 1, by omega⟩ := by
    intro k hk
    have hsucc := complementaryNodes_succ xL p ⟨k, hk⟩
    exact hsucc ▸ lt_add_of_pos_right _ (hp ⟨k, hk⟩)
  intro a b hab
  obtain ⟨a0, ha0, rfl⟩ : ∃ a0 : ℕ, ∃ ha0 : a0 < N + 1, a = ⟨a0, ha0⟩ := ⟨a.1, a.2, rfl⟩
  obtain ⟨b0, hb0, rfl⟩ : ∃ b0 : ℕ, ∃ hb0 : b0 < N + 1, b = ⟨b0, hb0⟩ := ⟨b.1, b.2, rfl⟩
  change a0 < b0 at hab
  induction b0 with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt | rfl
    · exact (ih (by omega) hlt).trans (hstep b (by omega))
    · exact hstep a0 (by omega)

/-- Hybridized block flux-differencing divergence
`[I, Vᵀ] (2Q ∘ F^S) 1 + Vᵀ B [f*_L - f~_L; f*_R - f~_R]`
at interior node `i : Fin N`, where `2Q = hybridSBPMatrix S V`. -/
def hybridBlockDiv {N m : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin 2) (Fin N) ℝ)
    (fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin m → ℝ)
    (uTL uTR fTL fTR fStarL fStarR : Fin m → ℝ) (i : Fin N) : Fin m → ℝ :=
  let Uext : Fin N ⊕ Fin 2 → Fin m → ℝ := Sum.elim u (fun b ↦ if b = 0 then uTL else uTR)
  let Q2 := hybridSBPMatrix S V
  (∑ a : Fin N ⊕ Fin 2, Q2 (Sum.inl i) a • fVol (Uext (Sum.inl i)) (Uext a)) +
    V 0 i • (∑ a : Fin N ⊕ Fin 2, Q2 (Sum.inr 0) a • fVol (Uext (Sum.inr 0)) (Uext a)) +
    V 1 i • (∑ a : Fin N ⊕ Fin 2, Q2 (Sum.inr 1) a • fVol (Uext (Sum.inr 1)) (Uext a)) +
    (-(V 0 i) • (fStarL - fTL) + V 1 i • (fStarR - fTR))

theorem hybridBlockDiv_def {N m : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    (V : Matrix (Fin 2) (Fin N) ℝ) (fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin m → ℝ) (uTL uTR fTL fTR fStarL fStarR : Fin m → ℝ) (i : Fin N) :
    hybridBlockDiv S V fVol u uTL uTR fTL fTR fStarL fStarR i =
      let Uext : Fin N ⊕ Fin 2 → Fin m → ℝ := Sum.elim u (fun b ↦ if b = 0 then uTL else uTR)
      let Q2 := hybridSBPMatrix S V
      (∑ a : Fin N ⊕ Fin 2, Q2 (Sum.inl i) a • fVol (Uext (Sum.inl i)) (Uext a)) +
        V 0 i • (∑ a : Fin N ⊕ Fin 2, Q2 (Sum.inr 0) a • fVol (Uext (Sum.inr 0)) (Uext a)) +
        V 1 i • (∑ a : Fin N ⊕ Fin 2, Q2 (Sum.inr 1) a • fVol (Uext (Sum.inr 1)) (Uext a)) +
        (-(V 0 i) • (fStarL - fTL) + V 1 i • (fStarR - fTR)) := rfl

/-- Expanded hybrid flux-differencing divergence at node `i : Fin N`:
`∑ k, S i k • fVol (u i) (u k) - V 0 i • (fVol (u i) uTL - ∑ k, V 0 k • fVol uTL (u k) + fStarL)`
`+ V 1 i • (fVol (u i) uTR - ∑ k, V 1 k • fVol uTR (u k) + fStarR)`. -/
def hybridFluxDiv {N m : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin 2) (Fin N) ℝ)
    (fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin m → ℝ)
    (uTL uTR fStarL fStarR : Fin m → ℝ) (i : Fin N) : Fin m → ℝ :=
  (∑ k : Fin N, S i k • fVol (u i) (u k)) -
    V 0 i • (fVol (u i) uTL - (∑ k : Fin N, V 0 k • fVol uTL (u k)) + fStarL) +
    V 1 i • (fVol (u i) uTR - (∑ k : Fin N, V 1 k • fVol uTR (u k)) + fStarR)

theorem hybridFluxDiv_def {N m : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    (V : Matrix (Fin 2) (Fin N) ℝ) (fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin m → ℝ) (uTL uTR fStarL fStarR : Fin m → ℝ) (i : Fin N) :
    hybridFluxDiv S V fVol u uTL uTR fStarL fStarR i =
      (∑ k : Fin N, S i k • fVol (u i) (u k)) -
        V 0 i • (fVol (u i) uTL - (∑ k : Fin N, V 0 k • fVol uTL (u k)) + fStarL) +
        V 1 i • (fVol (u i) uTR - (∑ k : Fin N, V 1 k • fVol uTR (u k)) + fStarR) := rfl

/-- Equivalence between the hybridized block matrix divergence `[I, Vᵀ] (2Q ∘ F^S) 1 +`
`Vᵀ B [f*_L - f~_L; f*_R - f~_R]` and `hybridFluxDiv` whenever `fVol` is consistent at the
entropy-projected interface states `uTL` and `uTR`. -/
theorem hybridBlockDiv_eq_hybridFluxDiv {N m : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    (V : Matrix (Fin 2) (Fin N) ℝ) (fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin m → ℝ) {uTL uTR fTL fTR : Fin m → ℝ}
    (hfTL : fVol uTL uTL = fTL) (hfTR : fVol uTR uTR = fTR)
    (fStarL fStarR : Fin m → ℝ) (i : Fin N) :
    hybridBlockDiv S V fVol u uTL uTR fTL fTR fStarL fStarR i =
      hybridFluxDiv S V fVol u uTL uTR fStarL fStarR i := by
  ext c
  simp only [hybridBlockDiv_def, hybridFluxDiv_def, Fintype.sum_sum_type, Fin.sum_univ_two,
    Fin.isValue, hybridSBPMatrix_inl_inl, hybridSBPMatrix_inl_inr, hybridSBPMatrix_inr_inl,
    hybridSBPMatrix_inr_inr, Sum.elim_inl, Sum.elim_inr, boundaryMatrix_zero_zero,
    boundaryMatrix_zero_one, boundaryMatrix_one_zero, boundaryMatrix_one_one, one_ne_zero,
    ↓reduceIte, hfTL, hfTR, Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, zero_smul, add_zero, zero_add]
  have hneg :
      ∑ x : Fin N, -V 1 x * fVol uTR (u x) c = -(∑ x : Fin N, V 1 x * fVol uTR (u x) c) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ neg_mul _ _
  linear_combination V 1 i * hneg

/-- Arithmetic-mean reduction: when `fVol = arithmeticMeanFlux f` and rows of `D` sum to `0` while
rows of `V` sum to `1`, `hybridFluxDiv (skewStiffnessMatrix p D V)` reduces to the standard weak
Gauss DGSEM divergence. -/
theorem hybridFluxDiv_arithmeticMean {N m : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (V : Matrix (Fin 2) (Fin N) ℝ) (hD : ∀ i, ∑ k : Fin N, D i k = 0)
    (hV : ∀ b, ∑ k : Fin N, V b k = 1) (f : (Fin m → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin m → ℝ) (uTL uTR fStarL fStarR : Fin m → ℝ) (i : Fin N) :
    hybridFluxDiv (skewStiffnessMatrix p D V) V (arithmeticMeanFlux f) u uTL uTR fStarL fStarR i =
      p i • (∑ k : Fin N, D i k • f (u k)) +
        V 0 i • ((∑ k : Fin N, V 0 k • f (u k)) - fStarL) +
        V 1 i • (fStarR - (∑ k : Fin N, V 1 k • f (u k))) := by
  ext c
  rw [hybridFluxDiv_def]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hS_sum :
      ∑ k : Fin N, skewStiffnessMatrix p D V i k * arithmeticMeanFlux f (u i) (u k) c =
        p i * ∑ k : Fin N, D i k * f (u k) c +
          2⁻¹ * V 0 i * f (u i) c + 2⁻¹ * V 0 i * ∑ k : Fin N, V 0 k * f (u k) c -
          2⁻¹ * V 1 i * f (u i) c - 2⁻¹ * V 1 i * ∑ k : Fin N, V 1 k * f (u k) c := by
    have hterm : ∀ k : Fin N,
        skewStiffnessMatrix p D V i k * arithmeticMeanFlux f (u i) (u k) c =
          p i * D i k * f (u i) c + p i * (D i k * f (u k) c) +
            2⁻¹ * V 0 i * f (u i) c * V 0 k + 2⁻¹ * V 0 i * (V 0 k * f (u k) c) -
            (2⁻¹ * V 1 i * f (u i) c * V 1 k + 2⁻¹ * V 1 i * (V 1 k * f (u k) c)) := fun k ↦ by
      rw [skewStiffnessMatrix_apply, arithmeticMeanFlux_apply, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul]; ring
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hD i, hV 0, hV 1]; ring
  have hL_sum : ∑ k : Fin N, V 0 k * arithmeticMeanFlux f uTL (u k) c =
      2⁻¹ * f uTL c + 2⁻¹ * ∑ k : Fin N, V 0 k * f (u k) c := by
    have hterm : ∀ k : Fin N, V 0 k * arithmeticMeanFlux f uTL (u k) c =
        2⁻¹ * f uTL c * V 0 k + 2⁻¹ * (V 0 k * f (u k) c) := fun k ↦ by
      rw [arithmeticMeanFlux_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hV 0]; ring
  have hR_sum : ∑ k : Fin N, V 1 k * arithmeticMeanFlux f uTR (u k) c =
      2⁻¹ * f uTR c + 2⁻¹ * ∑ k : Fin N, V 1 k * f (u k) c := by
    have hterm : ∀ k : Fin N, V 1 k * arithmeticMeanFlux f uTR (u k) c =
        2⁻¹ * f uTR c * V 1 k + 2⁻¹ * (V 1 k * f (u k) c) := fun k ↦ by
      rw [arithmeticMeanFlux_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hV 1]; ring
  have hL_diag : arithmeticMeanFlux f (u i) uTL c = 2⁻¹ * (f (u i) c + f uTL c) := by
    rw [arithmeticMeanFlux_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have hR_diag : arithmeticMeanFlux f (u i) uTR c = 2⁻¹ * (f (u i) c + f uTR c) := by
    rw [arithmeticMeanFlux_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [hS_sum, hL_sum, hR_sum, hL_diag, hR_diag]; ring

/-- Constant-state preservation for `hybridFluxDiv`: if all interior and projected states equal
`u₀`, surface fluxes equal `f₀ = fVol u₀ u₀`, rows of `S` satisfy `∑ k, S i k = V 0 i - V 1 i`,
and rows of `V` sum to `1`, then `hybridFluxDiv` vanishes identically. -/
theorem hybridFluxDiv_const_eq_zero {N m : ℕ} {S : Matrix (Fin N) (Fin N) ℝ}
    {V : Matrix (Fin 2) (Fin N) ℝ} (hS : ∀ i, ∑ k : Fin N, S i k = V 0 i - V 1 i)
    (hV : ∀ b, ∑ k : Fin N, V b k = 1) (fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (u₀ : Fin m → ℝ) :
    hybridFluxDiv S V fVol (fun _ ↦ u₀) u₀ u₀ (fVol u₀ u₀) (fVol u₀ u₀) = 0 := by
  ext i c
  rw [Pi.zero_apply, Pi.zero_apply, hybridFluxDiv_def]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    ← Finset.sum_mul, hS i, hV 0, hV 1]; ring

/-- Cumulative staggered subcell interface flux `f̄_j` (`0 ≤ j ≤ N`) starting at `f̄_0 = fStarL`
and accumulating `hybridFluxDiv` across indices `α < j`. -/
def hybridSubcellFlux {N m : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin 2) (Fin N) ℝ)
    (fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin m → ℝ)
    (uTL uTR fStarL fStarR : Fin m → ℝ) (j : Fin (N + 1)) : Fin m → ℝ :=
  fStarL + ∑ α ∈ Finset.univ.filter (fun α : Fin N ↦ α.1 < j.1),
    hybridFluxDiv S V fVol u uTL uTR fStarL fStarR α

theorem hybridSubcellFlux_def {N m : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    (V : Matrix (Fin 2) (Fin N) ℝ) (fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin m → ℝ) (uTL uTR fStarL fStarR : Fin m → ℝ) (j : Fin (N + 1)) :
    hybridSubcellFlux S V fVol u uTL uTR fStarL fStarR j =
      fStarL + ∑ α ∈ Finset.univ.filter (fun α : Fin N ↦ α.1 < j.1),
        hybridFluxDiv S V fVol u uTL uTR fStarL fStarR α := rfl

/-- Left boundary condition `f̄_0 = fStarL`. -/
@[simp, grind =]
theorem hybridSubcellFlux_zero {N m : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    (V : Matrix (Fin 2) (Fin N) ℝ) (fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin m → ℝ) (uTL uTR fStarL fStarR : Fin m → ℝ) :
    hybridSubcellFlux S V fVol u uTL uTR fStarL fStarR 0 = fStarL := by simp [hybridSubcellFlux]

/-- Single-step telescoping increment `f̄_{i+1} = f̄_i + hybridFluxDiv ... i`. -/
theorem hybridSubcellFlux_succ {N m : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    (V : Matrix (Fin 2) (Fin N) ℝ) (fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin m → ℝ) (uTL uTR fStarL fStarR : Fin m → ℝ) (i : Fin N) :
    hybridSubcellFlux S V fVol u uTL uTR fStarL fStarR i.succ =
      hybridSubcellFlux S V fVol u uTL uTR fStarL fStarR i.castSucc +
        hybridFluxDiv S V fVol u uTL uTR fStarL fStarR i := by
  let s : Finset (Fin N) := Finset.univ.filter (fun α : Fin N ↦ α.1 < i.1)
  have hs_succ : Finset.univ.filter (fun α : Fin N ↦ α.1 < i.1 + 1) = insert i s := by
    ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s,
      Fin.ext_iff]; omega
  have hi_not : i ∉ s := by simp [s]
  simp only [hybridSubcellFlux_def, Fin.val_succ, Fin.val_castSucc]
  rw [hs_succ, Finset.sum_insert hi_not]; abel

/-- Finite-volume flux difference recovery `f̄_{i+1} - f̄_i = hybridFluxDiv ... i`. -/
theorem hybridSubcellFlux_sub_eq_hybridFluxDiv {N m : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    (V : Matrix (Fin 2) (Fin N) ℝ) (fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin m → ℝ) (uTL uTR fStarL fStarR : Fin m → ℝ) (i : Fin N) :
    hybridSubcellFlux S V fVol u uTL uTR fStarL fStarR i.succ -
        hybridSubcellFlux S V fVol u uTL uTR fStarL fStarR i.castSucc =
      hybridFluxDiv S V fVol u uTL uTR fStarL fStarR i := by
  rw [hybridSubcellFlux_succ]; abel

private lemma sum_skew_symm_eq_zero {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : S + Sᵀ = 0)
    {Φ : Fin N → Fin N → ℝ} (hΦ : ∀ i j, Φ i j = Φ j i) :
    ∑ i : Fin N, ∑ j : Fin N, S i j * Φ i j = 0 := by
  have hswap : ∑ i : Fin N, ∑ j : Fin N, S i j * Φ i j =
      ∑ i : Fin N, ∑ j : Fin N, S j i * Φ i j := by
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hΦ j i]
  have hsum : (∑ i : Fin N, ∑ j : Fin N, S i j * Φ i j) +
      (∑ i : Fin N, ∑ j : Fin N, S j i * Φ i j) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hij := congr_fun (congr_fun hS i) j
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at hij
    linear_combination Φ i j * hij
  linarith

/-- **Single-element discrete flux conservation for hybrid flux differencing**: when `S + Sᵀ = 0`,
rows of `V` sum to `1`, and `fVol` is symmetric on `Ω` containing all nodal and projected states,
`∑ i, hybridFluxDiv S V fVol u uTL uTR fStarL fStarR i = fStarR - fStarL`. -/
theorem sum_hybridFluxDiv_eq_sub {N m : ℕ} {S : Matrix (Fin N) (Fin N) ℝ}
    {V : Matrix (Fin 2) (Fin N) ℝ} (hS : S + Sᵀ = 0) (hV : ∀ b, ∑ k : Fin N, V b k = 1)
    {Ω : Set (Fin m → ℝ)} {fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hsym : IsSymmetricFlux Ω fVol) {u : Fin N → Fin m → ℝ} {uTL uTR : Fin m → ℝ}
    (hu : ∀ i, u i ∈ Ω) (huL : uTL ∈ Ω) (huR : uTR ∈ Ω) (fStarL fStarR : Fin m → ℝ) :
    ∑ i : Fin N, hybridFluxDiv S V fVol u uTL uTR fStarL fStarR i = fStarR - fStarL := by
  ext c
  rw [Finset.sum_apply, Pi.sub_apply]
  have hexp : ∑ i : Fin N, hybridFluxDiv S V fVol u uTL uTR fStarL fStarR i c =
      (∑ i : Fin N, ∑ k : Fin N, S i k * fVol (u i) (u k) c) -
        ((∑ i : Fin N, V 0 i * fVol (u i) uTL c) -
          (∑ i : Fin N, V 0 i) * (∑ k : Fin N, V 0 k * fVol uTL (u k) c) +
          (∑ i : Fin N, V 0 i) * fStarL c) +
        ((∑ i : Fin N, V 1 i * fVol (u i) uTR c) -
          (∑ i : Fin N, V 1 i) * (∑ k : Fin N, V 1 k * fVol uTR (u k) c) +
          (∑ i : Fin N, V 1 i) * fStarR c) := by
    simp only [hybridFluxDiv_def, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      mul_add, mul_sub, ← Finset.sum_mul]
  have hS0 : ∑ i : Fin N, ∑ k : Fin N, S i k * fVol (u i) (u k) c = 0 :=
    sum_skew_symm_eq_zero hS fun i k ↦ by rw [hsym.apply (hu i) (hu k)]
  have hL : ∑ i : Fin N, V 0 i * fVol (u i) uTL c = ∑ k : Fin N, V 0 k * fVol uTL (u k) c :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hsym.apply (hu k) huL]
  have hR : ∑ i : Fin N, V 1 i * fVol (u i) uTR c = ∑ k : Fin N, V 1 k * fVol uTR (u k) c :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hsym.apply (hu k) huR]
  rw [hexp, hS0, hL, hR, hV 0, hV 1]
  ring

/-- Right boundary recovery `f̄_N = fStarR` under skew-symmetry `S + Sᵀ = 0`, partition of unity
`∑ k, V b k = 1`, and symmetry of `fVol`. -/
theorem hybridSubcellFlux_last {N m : ℕ} {S : Matrix (Fin N) (Fin N) ℝ}
    {V : Matrix (Fin 2) (Fin N) ℝ} (hS : S + Sᵀ = 0) (hV : ∀ b, ∑ k : Fin N, V b k = 1)
    {Ω : Set (Fin m → ℝ)} {fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hsym : IsSymmetricFlux Ω fVol) {u : Fin N → Fin m → ℝ} {uTL uTR : Fin m → ℝ}
    (hu : ∀ i, u i ∈ Ω) (huL : uTL ∈ Ω) (huR : uTR ∈ Ω) (fStarL fStarR : Fin m → ℝ) :
    hybridSubcellFlux S V fVol u uTL uTR fStarL fStarR (Fin.last N) = fStarR := by
  have huniv : Finset.univ.filter (fun α : Fin N ↦ α.1 < N) = Finset.univ := by ext α; simp
  rw [hybridSubcellFlux_def, Fin.val_last, huniv,
    sum_hybridFluxDiv_eq_sub hS hV hsym hu huL huR fStarL fStarR]
  abel

/-- **Existence and uniqueness of the over-determined subcell flux system** (Mateo-Gabín et al.,
Theorem 1): the `N + 2` equations (`f̄_0 = fStarL`, `f̄_N = fStarR`, and the `N` incremental
flux-difference relations `f̄_{i+1} = f̄_i + hybridFluxDiv ... i`) admit a unique solution
`f̄ : Fin (N + 1) → Fin m → ℝ`, given by `hybridSubcellFlux`. -/
theorem existsUnique_hybridSubcellFlux {N m : ℕ} {S : Matrix (Fin N) (Fin N) ℝ}
    {V : Matrix (Fin 2) (Fin N) ℝ} (hS : S + Sᵀ = 0) (hV : ∀ b, ∑ k : Fin N, V b k = 1)
    {Ω : Set (Fin m → ℝ)} {fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hsym : IsSymmetricFlux Ω fVol) {u : Fin N → Fin m → ℝ} {uTL uTR : Fin m → ℝ}
    (hu : ∀ i, u i ∈ Ω) (huL : uTL ∈ Ω) (huR : uTR ∈ Ω) (fStarL fStarR : Fin m → ℝ) :
    ∃! barF : Fin (N + 1) → Fin m → ℝ,
      barF 0 = fStarL ∧
      barF (Fin.last N) = fStarR ∧
      ∀ i : Fin N, barF i.succ = barF i.castSucc +
        hybridFluxDiv S V fVol u uTL uTR fStarL fStarR i := by
  refine ⟨hybridSubcellFlux S V fVol u uTL uTR fStarL fStarR,
    ⟨hybridSubcellFlux_zero S V fVol u uTL uTR fStarL fStarR,
      hybridSubcellFlux_last hS hV hsym hu huL huR fStarL fStarR,
      hybridSubcellFlux_succ S V fVol u uTL uTR fStarL fStarR⟩, ?_⟩
  rintro barF ⟨h0, _, hstep⟩
  ext k c
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℕ, ∃ hj : j ≤ N, k = ⟨j, Nat.lt_succ_of_le hj⟩ :=
    ⟨k.1, Nat.le_of_lt_succ k.2, Fin.ext rfl⟩
  induction j with
  | zero =>
    change barF 0 c = hybridSubcellFlux S V fVol u uTL uTR fStarL fStarR 0 c
    rw [congrFun h0 c, hybridSubcellFlux_zero]
  | succ j ih =>
    have hjN : j < N := hj
    have hs1 := congrFun (hstep ⟨j, hjN⟩) c
    have hs2 := congrFun (hybridSubcellFlux_succ S V fVol u uTL uTR fStarL fStarR ⟨j, hjN⟩) c
    have hprev := ih hjN.le
    change barF ⟨j, Nat.lt_succ_of_le hjN.le⟩ c = _ at hprev
    change barF ⟨j + 1, Nat.succ_lt_succ hjN⟩ c =
      barF ⟨j, Nat.lt_succ_of_le hjN.le⟩ c +
        hybridFluxDiv S V fVol u uTL uTR fStarL fStarR ⟨j, hjN⟩ c at hs1
    change hybridSubcellFlux S V fVol u uTL uTR fStarL fStarR ⟨j + 1, Nat.succ_lt_succ hjN⟩ c =
      hybridSubcellFlux S V fVol u uTL uTR fStarL fStarR ⟨j, Nat.lt_succ_of_le hjN.le⟩ c +
        hybridFluxDiv S V fVol u uTL uTR fStarL fStarR ⟨j, hjN⟩ c at hs2
    linarith

/-- Specialization of `existsUnique_hybridSubcellFlux` to any generalized FSBP operator with
`1 ∈ F`. -/
theorem existsUnique_hybridSubcellFlux_of_genFSBP {N m : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x : Fin N → ℝ} {xL xR : ℝ} {p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {V : Matrix (Fin 2) (Fin N) ℝ} (hG : IsGenFSBPOperator F x xL xR p D V)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) {Ω : Set (Fin m → ℝ)}
    {fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)} (hsym : IsSymmetricFlux Ω fVol)
    {u : Fin N → Fin m → ℝ} {uTL uTR : Fin m → ℝ}
    (hu : ∀ i, u i ∈ Ω) (huL : uTL ∈ Ω) (huR : uTR ∈ Ω) (fStarL fStarR : Fin m → ℝ) :
    ∃! barF : Fin (N + 1) → Fin m → ℝ,
      barF 0 = fStarL ∧
      barF (Fin.last N) = fStarR ∧
      ∀ i : Fin N, barF i.succ = barF i.castSucc +
        hybridFluxDiv (skewStiffnessMatrix p D V) V fVol u uTL uTR fStarL fStarR i :=
  existsUnique_hybridSubcellFlux (skewStiffnessMatrix_add_transpose hG.sbp_eq)
    (hG.interp_row_sum_eq_one h1) hsym hu huL huR fStarL fStarR

/-- On a closed grid (`2 ≤ N`, `V = boundaryRestriction N`), `hybridFluxDiv` with consistent
symmetric `fVol` equals `- p i • fluxDiffRHS p D f fVol fStarL fStarR u i`, independent of `uTL`
and `uTR`. -/
theorem hybridFluxDiv_gll_eq {N m : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} {Ω : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)} (hN : 2 ≤ N)
    (hFSBP : IsFSBPOperator F x p D) (hcons : IsConsistentFlux Ω f fVol)
    (hsym : IsSymmetricFlux Ω fVol) {u : Fin N → Fin m → ℝ} {uTL uTR : Fin m → ℝ}
    (hu : ∀ i, u i ∈ Ω) (huL : uTL ∈ Ω) (huR : uTR ∈ Ω) (fStarL fStarR : Fin m → ℝ) (i : Fin N) :
    hybridFluxDiv (skewStiffnessMatrix p D (boundaryRestriction N)) (boundaryRestriction N) fVol u
        uTL uTR fStarL fStarR i =
      -(p i • fluxDiffRHS p D f fVol fStarL fStarR u i) := by
  have hpi_ne : p i ≠ 0 := (hFSBP.weight_pos i).ne'
  have h0N : (0 : ℕ) ≠ N - 1 := by omega
  have hBR0 : ∀ v : Fin N → ℝ, (∑ k : Fin N, boundaryRestriction N 0 k * v k) = v ⟨0, by omega⟩ :=
    fun v ↦ boundaryRestriction_mulVec_zero (by omega) v
  have hBR1 : ∀ v : Fin N → ℝ,
      (∑ k : Fin N, boundaryRestriction N 1 k * v k) = v ⟨N - 1, by omega⟩ :=
    fun v ↦ boundaryRestriction_mulVec_one (by omega) v
  ext c
  have hskew :
      (∑ k : Fin N, skewStiffnessMatrix p D (boundaryRestriction N) i k * fVol (u i) (u k) c) =
        p i * fluxDiffVolume D fVol u i c +
          boundaryRestriction N 0 i * f (u ⟨0, by omega⟩) c -
          boundaryRestriction N 1 i * f (u ⟨N - 1, by omega⟩) c := by
    have hterm : ∀ k : Fin N,
        skewStiffnessMatrix p D (boundaryRestriction N) i k * fVol (u i) (u k) c =
          2 * p i * D i k * fVol (u i) (u k) c -
            (boundaryRestriction N 1 i * (boundaryRestriction N 1 k * fVol (u i) (u k) c) -
              boundaryRestriction N 0 i * (boundaryRestriction N 0 k * fVol (u i) (u k) c)) :=
      fun k ↦ by rw [skewStiffnessMatrix_apply]; ring
    have hvol : ∑ k : Fin N, 2 * p i * D i k * fVol (u i) (u k) c =
        p i * fluxDiffVolume D fVol u i c := by
      rw [fluxDiffVolume_apply_coord, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hBR1, hBR0, hvol]
    by_cases hi0 : i = ⟨0, by omega⟩
    · subst hi0; simp [boundaryRestriction_apply, h0N, hcons.apply (hu ⟨0, by omega⟩)]
    · by_cases hiN : i = ⟨N - 1, by omega⟩
      · subst hiN; simp [boundaryRestriction_apply, h0N.symm, hcons.apply (hu ⟨N - 1, by omega⟩)]
      · have hi0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        have hiN' : i.1 ≠ N - 1 := fun h ↦ hiN (Fin.ext h)
        simp [boundaryRestriction_apply, hi0', hiN']
  have hSurf0 : boundaryRestriction N 0 i *
      (fVol (u i) uTL c - (∑ k : Fin N, boundaryRestriction N 0 k * fVol uTL (u k) c) + fStarL c) =
      boundaryRestriction N 0 i * fStarL c := by
    by_cases hi0 : i = ⟨0, by omega⟩
    · subst hi0; rw [hBR0 (fun k ↦ fVol uTL (u k) c), hsym.apply (hu ⟨0, by omega⟩) huL]; ring
    · have hi0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      simp [boundaryRestriction_apply, hi0']
  have hSurf1 : boundaryRestriction N 1 i *
      (fVol (u i) uTR c - (∑ k : Fin N, boundaryRestriction N 1 k * fVol uTR (u k) c) + fStarR c) =
      boundaryRestriction N 1 i * fStarR c := by
    by_cases hiN : i = ⟨N - 1, by omega⟩
    · subst hiN; rw [hBR1 (fun k ↦ fVol uTR (u k) c), hsym.apply (hu ⟨N - 1, by omega⟩) huR]; ring
    · have hiN' : i.1 ≠ N - 1 := fun h ↦ hiN (Fin.ext h)
      simp [boundaryRestriction_apply, hiN']
  have hRHS_pen :
      (((boundaryRestriction N)ᵀ * boundaryMatrix) *ᵥ surfaceDiffVec f fStarL fStarR u c) i =
        -boundaryRestriction N 0 i * (f (u ⟨0, by omega⟩) c - fStarL c) +
          boundaryRestriction N 1 i * (f (u ⟨N - 1, by omega⟩) c - fStarR c) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, boundaryMatrix_zero_zero, boundaryMatrix_zero_one,
      boundaryMatrix_one_zero, boundaryMatrix_one_one, Fin.isValue,
      surfaceDiffVec_zero_of_pos (by omega : 0 < N),
      surfaceDiffVec_one_of_pos (by omega : 0 < N)]
    ring
  have hL_exp :
      hybridFluxDiv (skewStiffnessMatrix p D (boundaryRestriction N)) (boundaryRestriction N)
          fVol u uTL uTR fStarL fStarR i c =
        (∑ k : Fin N, skewStiffnessMatrix p D (boundaryRestriction N) i k * fVol (u i) (u k) c) -
          boundaryRestriction N 0 i *
            (fVol (u i) uTL c - (∑ k : Fin N, boundaryRestriction N 0 k * fVol uTL (u k) c) +
              fStarL c) +
          boundaryRestriction N 1 i *
            (fVol (u i) uTR c - (∑ k : Fin N, boundaryRestriction N 1 k * fVol uTR (u k) c) +
              fStarR c) := by
    simp only [hybridFluxDiv_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul]
  rw [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, fluxDiffRHS_apply, Pi.add_apply, Pi.neg_apply,
    boundaryPenalty_apply, mul_add, mul_neg, ← mul_assoc, mul_inv_cancel₀ hpi_ne, one_mul,
    hRHS_pen, hL_exp, hskew, hSurf0, hSurf1]
  ring

/-- On a closed grid (`2 ≤ N`, `V = boundaryRestriction N`), the interior subcell fluxes
`hybridSubcellFlux ... i.succ` (`i.1 < N - 1`) coincide identically with `subcellFlux p D fVol u i`
from Fisher–Carpenter telescoping. -/
theorem hybridSubcellFlux_gll_eq_subcellFlux {N m : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (hcons : IsConsistentFlux Ω f fVol)
    (hsym : IsSymmetricFlux Ω fVol) {u : Fin N → Fin m → ℝ} {uTL uTR : Fin m → ℝ}
    (hu : ∀ i, u i ∈ Ω) (huL : uTL ∈ Ω) (huR : uTR ∈ Ω) (fStarL fStarR : Fin m → ℝ)
    {i : Fin N} (hiN : i.1 < N - 1) :
    hybridSubcellFlux (skewStiffnessMatrix p D (boundaryRestriction N)) (boundaryRestriction N)
        fVol u uTL uTR fStarL fStarR i.succ =
      subcellFlux p D fVol u i := by
  let S := skewStiffnessMatrix p D (boundaryRestriction N)
  let V := boundaryRestriction N
  have hstep : ∀ (j : ℕ) (hj : j < N - 1),
      hybridSubcellFlux S V fVol u uTL uTR fStarL fStarR ⟨j + 1, by omega⟩ =
        subcellFlux p D fVol u ⟨j, by omega⟩ := by
    intro j hj
    induction j with
    | zero =>
      have hsucc := hybridSubcellFlux_succ S V fVol u uTL uTR fStarL fStarR ⟨0, by omega⟩
      have h0 :
          hybridSubcellFlux S V fVol u uTL uTR fStarL fStarR (⟨0, by omega⟩ : Fin N).castSucc =
            fStarL := hybridSubcellFlux_zero S V fVol u uTL uTR fStarL fStarR
      have hdiv0 := hybridFluxDiv_gll_eq hN hFSBP hcons hsym hu huL huR fStarL fStarR ⟨0, by omega⟩
      have hpen0 := boundaryPenalty_zero hN p f fStarL fStarR u
      have hsub0 : p ⟨0, by omega⟩ • fluxDiffVolume D fVol u ⟨0, by omega⟩ =
          subcellFlux p D fVol u ⟨0, by omega⟩ - f (u ⟨0, by omega⟩) := by
        ext c
        have hdiag0 : 2 * p ⟨0, by omega⟩ * D ⟨0, by omega⟩ ⟨0, by omega⟩ *
              fVol (u ⟨0, by omega⟩) (u ⟨0, by omega⟩) c =
            -(f (u ⟨0, by omega⟩) c) := by
          have hQ00 := hFSBP.stiffness_diag_zero hN
          rw [stiffnessMatrix_apply] at hQ00
          rw [hcons.apply (hu ⟨0, by omega⟩)]
          linear_combination 2 * f (u ⟨0, by omega⟩) c * hQ00
        have hsub : subcellFlux p D fVol u ⟨0, by omega⟩ c =
            ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ 0 < b.1),
              2 * p ⟨0, by omega⟩ * D ⟨0, by omega⟩ b * fVol (u ⟨0, by omega⟩) (u b) c := by
          have hf0 : Finset.univ.filter (fun a : Fin N ↦ a.1 ≤ 0) = {⟨0, by omega⟩} := by
            ext a; simp [Fin.ext_iff]
          rw [subcellFlux_def, hf0, Finset.sum_singleton, Finset.sum_apply]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Pi.smul_apply, smul_eq_mul, stiffnessMatrix_apply]; ring
        have hg0 : (Finset.univ : Finset (Fin N)) =
            insert ⟨0, by omega⟩ (Finset.univ.filter fun b : Fin N ↦ 0 < b.1) := by
          ext b; simp [Fin.ext_iff]; omega
        rw [Pi.smul_apply, smul_eq_mul, fluxDiffVolume_apply_coord, Finset.mul_sum, hg0,
          Finset.sum_insert (by simp)]
        have hmul0 : p ⟨0, by omega⟩ *
              (2 * D ⟨0, by omega⟩ ⟨0, by omega⟩ * fVol (u ⟨0, by omega⟩) (u ⟨0, by omega⟩) c) =
            -(f (u ⟨0, by omega⟩) c) := by linarith [hdiag0]
        have hrest :
            ∑ x ∈ Finset.univ.filter (fun b : Fin N ↦ 0 < b.1),
              p ⟨0, by omega⟩ * (2 * D ⟨0, by omega⟩ x * fVol (u ⟨0, by omega⟩) (u x) c) =
            subcellFlux p D fVol u ⟨0, by omega⟩ c := by
          rw [hsub]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
        rw [Pi.sub_apply, hmul0, hrest]; ring
      change hybridSubcellFlux S V fVol u uTL uTR fStarL fStarR (⟨0, by omega⟩ : Fin N).succ = _
      rw [hsucc, h0, hdiv0, fluxDiffRHS_apply, smul_add, smul_neg, hpen0, smul_smul,
        mul_inv_cancel₀ (hFSBP.weight_pos ⟨0, by omega⟩).ne', one_smul, hsub0]
      abel
    | succ j ih =>
      have hj_prev : j < N - 1 := Nat.lt_of_succ_lt hj
      have hj1_pos : 0 < j + 1 := Nat.succ_pos j
      have hsucc := hybridSubcellFlux_succ S V fVol u uTL uTR fStarL fStarR ⟨j + 1, by omega⟩
      have hdiv := hybridFluxDiv_gll_eq hN hFSBP hcons hsym hu huL huR fStarL fStarR
        ⟨j + 1, by omega⟩
      have hpen := boundaryPenalty_interior p f fStarL fStarR u (i := ⟨j + 1, by omega⟩)
        hj1_pos hj
      have htele := telescoping_interior hN hFSBP hsym hu (i := ⟨j + 1, by omega⟩) hj1_pos hj
      change hybridSubcellFlux S V fVol u uTL uTR fStarL fStarR (⟨j + 1, by omega⟩ : Fin N).succ = _
      rw [hsucc, hdiv, fluxDiffRHS_apply, hpen, add_zero, smul_neg, neg_neg, htele]
      change hybridSubcellFlux S V fVol u uTL uTR fStarL fStarR ⟨j + 1, by omega⟩ +
          (subcellFlux p D fVol u ⟨j + 1, by omega⟩ - subcellFlux p D fVol u ⟨j, by omega⟩) =
        subcellFlux p D fVol u ⟨j + 1, by omega⟩
      rw [ih hj_prev]
      abel
  exact hstep i.1 hiN

end HybridFluxDiff

/-! ### 5. Semi-Discrete Mass Conservation and Chan Entropy Balance -/

section SemiDiscreteProperties

/-- Single-element semi-discrete mass conservation for hybrid Gauss flux differencing:
whenever `p i • u'_i = - hybridFluxDiv ... i` and `S + Sᵀ = 0`, `∑ k, V b k = 1`, and `fVol` is
symmetric on `Ω`, `d/dt (∑ i, p i • u i) = fStarL - fStarR`. -/
theorem hasDerivAt_discreteMass_hybridFluxDiv {N m : ℕ} {p : Fin N → ℝ}
    {S : Matrix (Fin N) (Fin N) ℝ} {V : Matrix (Fin 2) (Fin N) ℝ}
    (hS : S + Sᵀ = 0) (hV : ∀ b, ∑ k : Fin N, V b k = 1) {Ω : Set (Fin m → ℝ)}
    {fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)} (hsym : IsSymmetricFlux Ω fVol)
    {u : ℝ → Fin N → Fin m → ℝ} {u' : Fin N → Fin m → ℝ} {t : ℝ}
    {uTL uTR fStarL fStarR : Fin m → ℝ}
    (hu : ∀ i, u t i ∈ Ω) (huL : uTL ∈ Ω) (huR : uTR ∈ Ω)
    (hderiv : ∀ i, HasDerivAt (fun τ ↦ u τ i) (u' i) t)
    (hode : ∀ i, p i • u' i = -hybridFluxDiv S V fVol (u t) uTL uTR fStarL fStarR i) :
    HasDerivAt (fun τ ↦ discreteMass p (u τ)) (fStarL - fStarR) t := by
  have hsum : ∑ i : Fin N, p i • u' i = fStarL - fStarR := by
    simp_rw [hode, Finset.sum_neg_distrib, sum_hybridFluxDiv_eq_sub hS hV hsym hu huL huR]
    abel
  rw [← hsum]
  exact hasDerivAt_discreteMass hderiv

/-- **Algebraic Chan entropy identity for generalized / hybrid flux differencing**:
under skew-symmetry `S + Sᵀ = 0`, `∑ k, S i k = V 0 i - V 1 i`, `∑ k, V b k = 1`, an EC volume
flux `fVol`, and entropy-projected boundary states `w uTL = (V *ᵥ w(u)) 0` and
`w uTR = (V *ᵥ w(u)) 1`,
`∑ i, w (u i) ⬝ᵥ hybridFluxDiv S V fVol u uTL uTR fStarL fStarR i =`
`(w uTR ⬝ᵥ fStarR - ψ uTR) - (w uTL ⬝ᵥ fStarL - ψ uTL)`. -/
theorem sum_dotProduct_hybridFluxDiv_eq {N m : ℕ} {S : Matrix (Fin N) (Fin N) ℝ}
    {V : Matrix (Fin 2) (Fin N) ℝ} (hS : S + Sᵀ = 0)
    (hSrow : ∀ i, ∑ k : Fin N, S i k = V 0 i - V 1 i) (hV : ∀ b, ∑ k : Fin N, V b k = 1)
    {Ω : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → (Fin m → ℝ)} {F_ent : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)} {fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hEC : IsEntropyConservativeFlux Ω f F_ent w fVol) {u : Fin N → Fin m → ℝ}
    {uTL uTR : Fin m → ℝ} (hu : ∀ i, u i ∈ Ω) (huL : uTL ∈ Ω) (huR : uTR ∈ Ω)
    (hwL : w uTL = ∑ k : Fin N, V 0 k • w (u k))
    (hwR : w uTR = ∑ k : Fin N, V 1 k • w (u k))
    (fStarL fStarR : Fin m → ℝ) :
    ∑ i : Fin N, w (u i) ⬝ᵥ hybridFluxDiv S V fVol u uTL uTR fStarL fStarR i =
      (w uTR ⬝ᵥ fStarR - fluxPotential f F_ent w uTR) -
        (w uTL ⬝ᵥ fStarL - fluxPotential f F_ent w uTL) := by
  let ψ : (Fin m → ℝ) → ℝ := fluxPotential f F_ent w
  have hvol : ∑ i : Fin N, w (u i) ⬝ᵥ (∑ k : Fin N, S i k • fVol (u i) (u k)) =
      ∑ i : Fin N, (V 0 i - V 1 i) * ψ (u i) := by
    have hdbl : ∑ i : Fin N, w (u i) ⬝ᵥ (∑ k : Fin N, S i k • fVol (u i) (u k)) =
        ∑ i : Fin N, ∑ k : Fin N, S i k * (w (u i) ⬝ᵥ fVol (u i) (u k)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dotProduct_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [dotProduct_smul, smul_eq_mul]
    have hswap : ∑ i : Fin N, ∑ k : Fin N, S i k * (w (u i) ⬝ᵥ fVol (u i) (u k)) =
        -(∑ i : Fin N, ∑ k : Fin N, S i k * (w (u k) ⬝ᵥ fVol (u i) (u k))) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [skewStiffnessMatrix_eq_neg_of_add_transpose hS k i,
        hEC.isSymmetric.apply (hu k) (hu i)]
      ring
    have h2 : 2 * (∑ i : Fin N, ∑ k : Fin N, S i k * (w (u i) ⬝ᵥ fVol (u i) (u k))) =
        ∑ i : Fin N, ∑ k : Fin N, S i k * (ψ (u i) - ψ (u k)) := by
      have hsub : ∑ i : Fin N, ∑ k : Fin N, S i k * (ψ (u i) - ψ (u k)) =
          (∑ i : Fin N, ∑ k : Fin N, S i k * (w (u i) ⬝ᵥ fVol (u i) (u k))) -
            (∑ i : Fin N, ∑ k : Fin N, S i k * (w (u k) ⬝ᵥ fVol (u i) (u k))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_sub, ← sub_dotProduct, hEC.tadmor_eq (hu i) (hu k)]
      linarith
    have hrow_col : ∑ i : Fin N, ∑ k : Fin N, S i k * (ψ (u i) - ψ (u k)) =
        2 * ∑ i : Fin N, (V 0 i - V 1 i) * ψ (u i) := by
      have hcol : ∀ k : Fin N, ∑ i : Fin N, S i k = -(V 0 k - V 1 k) := fun k ↦ by
        simp_rw [fun i ↦ skewStiffnessMatrix_eq_neg_of_add_transpose hS i k,
          Finset.sum_neg_distrib, hSrow k]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hSrow]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hcol]
      rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hface : ∀ (b : Fin 2) (uT fStar : Fin m → ℝ),
      uT ∈ Ω → w uT = ∑ k : Fin N, V b k • w (u k) →
      ∑ i : Fin N, V b i * (w (u i) ⬝ᵥ (fVol (u i) uT - (∑ k : Fin N, V b k • fVol uT (u k)) +
          fStar)) =
        (∑ i : Fin N, V b i * ψ (u i)) - ψ uT + w uT ⬝ᵥ fStar := by
    intro b uT fStar huT hwT
    have hsplit :
        ∑ i : Fin N, V b i * (w (u i) ⬝ᵥ (fVol (u i) uT - (∑ k : Fin N, V b k • fVol uT (u k)) +
            fStar)) =
          (∑ i : Fin N, V b i * (w (u i) ⬝ᵥ fVol (u i) uT)) -
            (∑ i : Fin N, V b i • w (u i)) ⬝ᵥ (∑ k : Fin N, V b k • fVol uT (u k)) +
            (∑ i : Fin N, V b i • w (u i)) ⬝ᵥ fStar := by
      have hdot : ∀ i : Fin N,
          V b i * (w (u i) ⬝ᵥ (fVol (u i) uT - (∑ k : Fin N, V b k • fVol uT (u k)) + fStar)) =
            V b i * (w (u i) ⬝ᵥ fVol (u i) uT) -
              (V b i • w (u i)) ⬝ᵥ (∑ k : Fin N, V b k • fVol uT (u k)) +
              (V b i • w (u i)) ⬝ᵥ fStar := fun i ↦ by
        rw [dotProduct_add, dotProduct_sub, smul_dotProduct, smul_dotProduct, smul_eq_mul]
        ring
      simp_rw [hdot, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← sum_dotProduct]
    rw [hsplit, ← hwT]
    have hmid : w uT ⬝ᵥ (∑ k : Fin N, V b k • fVol uT (u k)) =
        ∑ i : Fin N, V b i * (w uT ⬝ᵥ fVol (u i) uT) := by
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dotProduct_smul, smul_eq_mul, hEC.isSymmetric.apply huT (hu i)]
    rw [hmid, ← Finset.sum_sub_distrib]
    have hpsi : ∑ i : Fin N, (V b i * (w (u i) ⬝ᵥ fVol (u i) uT) -
          V b i * (w uT ⬝ᵥ fVol (u i) uT)) =
        (∑ i : Fin N, V b i * ψ (u i)) - ψ uT := by
      have hterm : ∀ i : Fin N,
          V b i * (w (u i) ⬝ᵥ fVol (u i) uT) - V b i * (w uT ⬝ᵥ fVol (u i) uT) =
            V b i * ψ (u i) - V b i * ψ uT := fun i ↦ by
        rw [← mul_sub, ← sub_dotProduct, hEC.tadmor_eq (hu i) huT]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hV b, one_mul]
    rw [hpsi]
  have hmain :
      ∑ i : Fin N, w (u i) ⬝ᵥ hybridFluxDiv S V fVol u uTL uTR fStarL fStarR i =
        (∑ i : Fin N, w (u i) ⬝ᵥ (∑ k : Fin N, S i k • fVol (u i) (u k))) -
          (∑ i : Fin N, V 0 i * (w (u i) ⬝ᵥ
            (fVol (u i) uTL - (∑ k : Fin N, V 0 k • fVol uTL (u k)) + fStarL))) +
          (∑ i : Fin N, V 1 i * (w (u i) ⬝ᵥ
            (fVol (u i) uTR - (∑ k : Fin N, V 1 k • fVol uTR (u k)) + fStarR))) := by
    simp only [hybridFluxDiv_def, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hmain, hvol, hface 0 uTL fStarL huL hwL, hface 1 uTR fStarR huR hwR]
  have hsplit_ψ : ∑ i : Fin N, (V 0 i - V 1 i) * ψ (u i) =
      (∑ i : Fin N, V 0 i * ψ (u i)) - ∑ i : Fin N, V 1 i * ψ (u i) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [hsplit_ψ]
  ring
where
  skewStiffnessMatrix_eq_neg_of_add_transpose {M : Matrix (Fin N) (Fin N) ℝ} (hM : M + Mᵀ = 0)
      (a b : Fin N) : M a b = -M b a := by
    have hab := congr_fun (congr_fun hM a) b
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at hab
    linarith

/-- **Single-element semi-discrete entropy balance for hybrid Gauss flux differencing**:
when `p i • u'_i = - hybridFluxDiv ... i`, `fVol` is entropy-conservative, `S + Sᵀ = 0`,
`∑ k, S i k = V 0 i - V 1 i`, `∑ k, V b k = 1`, and the boundary states `uTL, uTR` realize the
projected entropy variables `w uTL = ∑ k, V 0 k • w (u t k)` and `w uTR = ∑ k, V 1 k • w (u t k)`,
`d/dt (∑ i, p i * S_ent (u i)) = (ψ uTR - w uTR ⬝ᵥ fStarR) - (ψ uTL - w uTL ⬝ᵥ fStarL)`. -/
theorem hasDerivAt_discreteEntropy_hybridFluxDiv {N m : ℕ} {p : Fin N → ℝ}
    {S : Matrix (Fin N) (Fin N) ℝ} {V : Matrix (Fin 2) (Fin N) ℝ}
    (hS : S + Sᵀ = 0) (hSrow : ∀ i, ∑ k : Fin N, S i k = V 0 i - V 1 i)
    (hV : ∀ b, ∑ k : Fin N, V b k = 1) {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {S_ent F_ent : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)} {fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hEC : IsEntropyConservativeFlux Ω f F_ent w fVol)
    {u : ℝ → Fin N → Fin m → ℝ} {u' : Fin N → Fin m → ℝ} {t : ℝ}
    {uTL uTR fStarL fStarR : Fin m → ℝ}
    (hu : ∀ i, u t i ∈ Ω) (huL : uTL ∈ Ω) (huR : uTR ∈ Ω)
    (hSdiff : ∀ i, DifferentiableAt ℝ S_ent (u t i))
    (hw : ∀ i v, fderiv ℝ S_ent (u t i) v = w (u t i) ⬝ᵥ v)
    (hwL : w uTL = ∑ k : Fin N, V 0 k • w (u t k))
    (hwR : w uTR = ∑ k : Fin N, V 1 k • w (u t k))
    (hderiv : ∀ i, HasDerivAt (fun τ ↦ u τ i) (u' i) t)
    (hode : ∀ i, p i • u' i = -hybridFluxDiv S V fVol (u t) uTL uTR fStarL fStarR i) :
    HasDerivAt (fun τ ↦ discreteEntropy p S_ent (u τ))
      ((fluxPotential f F_ent w uTR - w uTR ⬝ᵥ fStarR) -
        (fluxPotential f F_ent w uTL - w uTL ⬝ᵥ fStarL)) t := by
  have hsum :
      ∑ i : Fin N, p i * (w (u t i) ⬝ᵥ u' i) =
        (fluxPotential f F_ent w uTR - w uTR ⬝ᵥ fStarR) -
          (fluxPotential f F_ent w uTL - w uTL ⬝ᵥ fStarL) := by
    have hterm : ∀ i : Fin N, p i * (w (u t i) ⬝ᵥ u' i) =
        -(w (u t i) ⬝ᵥ hybridFluxDiv S V fVol (u t) uTL uTR fStarL fStarR i) := fun i ↦ by
      rw [← smul_eq_mul, ← dotProduct_smul, hode i, dotProduct_neg]
    simp_rw [hterm, Finset.sum_neg_distrib,
      sum_dotProduct_hybridFluxDiv_eq hS hSrow hV hEC hu huL huR hwL hwR fStarL fStarR]
    ring
  rw [← hsum]
  exact hasDerivAt_discreteEntropy hderiv hSdiff hw

end SemiDiscreteProperties

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- At `P = 0` (1-point Gauss–Legendre / midpoint rule), the unique reference GL node is `0`. -/
theorem glRefNodes_zero_zero : glRefNodes 0 0 = 0 := by
  rw [glRefNodes_apply, Quadrature.gaussLegendreUnitNodes_zero_zero,
    DiscontinuousGalerkin.affineFromUnit_apply]
  norm_num

/-- At `P = 0`, the unique reference GL quadrature weight on `[-1, 1]` is `2`. -/
theorem glRefWeights_zero_zero : glRefWeights 0 0 = 2 := by
  rw [glRefWeights_apply, Quadrature.gaussLegendreUnitRule_zero_weights_zero]
  norm_num

/-- At `P = 0`, the 1×1 Gauss–Legendre differentiation matrix is zero. -/
theorem glDiffMatrix_zero : glDiffMatrix 0 = 0 := by
  ext i j; fin_cases i; fin_cases j
  have h := sum_glDiffMatrix_row 0 0
  rwa [Fin.sum_univ_one] at h

/-- Explicit `P = 0` (midpoint) witness for `isGenFSBPOperator_gl`. -/
theorem isGenFSBPOperator_gl_zero :
    IsGenFSBPOperator (polySubmodule 0) (glRefNodes 0) (-1) 1 (glRefWeights 0) (glDiffMatrix 0)
      (refBoundaryInterpMatrix 0) :=
  isGenFSBPOperator_gl 0

/-- At `P = 1` (2-point Gauss–Legendre), the left reference GL node is `-1 / √3`. -/
theorem glRefNodes_one_zero : glRefNodes 1 0 = -1 / Real.sqrt 3 := by
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [glRefNodes_apply, Quadrature.gaussLegendreUnitNodes_one_zero,
    DiscontinuousGalerkin.affineFromUnit_apply]
  field_simp [hpos.ne']; ring

/-- At `P = 1` (2-point Gauss–Legendre), the right reference GL node is `1 / √3`. -/
theorem glRefNodes_one_one : glRefNodes 1 1 = 1 / Real.sqrt 3 := by
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [glRefNodes_apply, Quadrature.gaussLegendreUnitNodes_one_one,
    DiscontinuousGalerkin.affineFromUnit_apply]
  field_simp [hpos.ne']; ring

/-- At `P = 1`, the first reference GL quadrature weight on `[-1, 1]` is `1`. -/
theorem glRefWeights_one_zero : glRefWeights 1 0 = 1 := by
  rw [glRefWeights_apply, Quadrature.gaussLegendreUnitRule_one_weights_zero]; norm_num

/-- At `P = 1`, the second reference GL quadrature weight on `[-1, 1]` is `1`. -/
theorem glRefWeights_one_one : glRefWeights 1 1 = 1 := by
  rw [glRefWeights_apply, Quadrature.gaussLegendreUnitRule_one_weights_one]; norm_num

/-- Explicit entries of the `P = 1` reference Gauss–Legendre differentiation matrix:
`D = (√3 / 2) * [[-1, 1], [-1, 1]]`. -/
theorem glDiffMatrix_one_apply (i j : Fin 2) :
    glDiffMatrix 1 i j = if j = 0 then -(Real.sqrt 3 / 2) else Real.sqrt 3 / 2 := by
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hm : ∑ k : Fin 2, glDiffMatrix 1 i k * glRefNodes 1 k = 1 := by
    simpa [Matrix.mulVec, dotProduct] using
      congr_fun (glDiffMatrix_mulVec_eval_poly (P := 1) Polynomial.natDegree_X_le) i
  have hrow : ∑ k : Fin 2, glDiffMatrix 1 i k = 0 := sum_glDiffMatrix_row 1 i
  rw [Fin.sum_univ_two, glRefNodes_one_zero, glRefNodes_one_one] at hm
  rw [Fin.sum_univ_two] at hrow
  have h0 : glDiffMatrix 1 i 0 = -(Real.sqrt 3 / 2) := by
    have hdiff : glDiffMatrix 1 i 0 * (-2 / Real.sqrt 3) = 1 := by
      linear_combination hm - (1 / Real.sqrt 3) * hrow
    field_simp [hpos.ne'] at hdiff; linarith
  have h1 : glDiffMatrix 1 i 1 = Real.sqrt 3 / 2 := by linarith
  split_ifs with hj
  · subst hj; exact h0
  · fin_cases j
    · exact absurd rfl hj
    · exact h1

/-- Explicit `P = 1` (2-point Gauss–Legendre) witness for `isGenFSBPOperator_gl`. -/
theorem isGenFSBPOperator_gl_one :
    IsGenFSBPOperator (polySubmodule 1) (glRefNodes 1) (-1) 1 (glRefWeights 1) (glDiffMatrix 1)
      (refBoundaryInterpMatrix 1) :=
  isGenFSBPOperator_gl 1

/-- Non-vacuity witness on `P = 1` GL with the Burgers EC flux `burgersECFlux`:
`hybridSubcellFlux` recovers `fStarR` at the right face. -/
theorem burgers_gl_one_subcell_telescoping (u : Fin 2 → Fin 1 → ℝ)
    (uTL uTR fStarL fStarR : Fin 1 → ℝ) :
    hybridSubcellFlux
        (skewStiffnessMatrix (glRefWeights 1) (glDiffMatrix 1) (refBoundaryInterpMatrix 1))
        (refBoundaryInterpMatrix 1) burgersECFlux u uTL uTR fStarL fStarR (Fin.last 2) = fStarR :=
  hybridSubcellFlux_last
    (skewStiffnessMatrix_add_transpose (isGenFSBPOperator_gl_one).sbp_eq)
    (sum_refBoundaryInterpMatrix_row 1)
    isEntropyConservativeFlux_burgersECFlux.isSymmetric
    (fun i ↦ Set.mem_univ (u i)) (Set.mem_univ uTL) (Set.mem_univ uTR) fStarL fStarR

/-- **Sharpness counterexample**: symmetry of the two-point flux is essential for right-boundary
recovery in `hybridSubcellFlux_last`. Using the non-symmetric left-state flux `(a, _) ↦ a` on
`P = 1` GL yields `f̄_2 ≠ fStarR`. -/
theorem not_hybridSubcellFlux_last_of_nonsymmetric :
    hybridSubcellFlux
        (skewStiffnessMatrix (glRefWeights 1) (glDiffMatrix 1) (refBoundaryInterpMatrix 1))
        (refBoundaryInterpMatrix 1) (fun a _ : Fin 1 → ℝ ↦ a)
        (fun i : Fin 2 ↦ fun _ ↦ if i = 0 then 0 else 1)
        (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (Fin.last 2) ≠
      (fun _ ↦ 0) := by
  let S := skewStiffnessMatrix (glRefWeights 1) (glDiffMatrix 1) (refBoundaryInterpMatrix 1)
  let V := refBoundaryInterpMatrix 1
  let u : Fin 2 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 0 else 1
  intro heq
  have hval := congrFun heq 0
  have huniv : Finset.univ.filter (fun α : Fin 2 ↦ α.1 < 2) = Finset.univ := by
    ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact α.2
  have hV1 : ∑ k : Fin 2, V 1 k = 1 := sum_refBoundaryInterpMatrix_row 1 1
  have hterm : ∀ i : Fin 2, hybridFluxDiv S V (fun a _ ↦ a) u
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) i 0 = -V 1 i := fun i ↦ by
    have hSrow : ∑ k : Fin 2, S i k = V 0 i - V 1 i :=
      skewStiffnessMatrix_row_sum (sum_glDiffMatrix_row 1) (sum_refBoundaryInterpMatrix_row 1) i
    simp only [hybridFluxDiv_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, ← Finset.sum_mul]
    rw [hSrow, hV1]; ring
  rw [hybridSubcellFlux_def, Fin.val_last, huniv, Pi.add_apply, Finset.sum_apply] at hval
  change 0 + ∑ α : Fin 2, hybridFluxDiv S V (fun a _ ↦ a) u
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) α 0 = 0 at hval
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_neg_distrib, hV1] at hval
  norm_num at hval

end Witnesses

end NumericalAnalysis.SummationByParts
