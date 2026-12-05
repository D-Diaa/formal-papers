module

public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Kronecker
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.NumericalAnalysis.ModelReduction.PortHamiltonian
public import PaperLib.NumericalAnalysis.ModelReduction.OperatorInference
public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability
public import PaperLib.NumericalAnalysis.TimeIntegration.KahanDiscretization
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Polynomialization, Quadratization, Three-Mode Contraction, and Quadratic-Invariant Time Stepping

Reusable foundation for lifting nonlinear finite-dimensional ordinary differential equations to
polynomial and quadratic vector fields, sequential three-mode tensor assembly of intrusive
Galerkin quadratic operators (`PaperLib.ReducedOrder.galerkinQuad` and
`Matrix.multilinearContract`), and discrete quadratic-invariant conservation of symplectic
Runge–Kutta methods (`implicitMidpointTableau`) versus Kahan's polarized quadratic method
(`QuadraticVectorField`).

## Main declarations

- **Bounded-degree polynomial maps**: `PaperLib.Dynamics.IsPolyVectorMap`,
  `PaperLib.Dynamics.IsPolyVectorMapOfDegreeLE`, with degree monotonicity and closure under
  constants, coordinate projections, linear/affine maps, addition, negation, subtraction, scalar
  multiplication, `Sum.elim` pairing, composition, and entrywise Hadamard multiplication.
- **Polynomialization & quadratization**: `PaperLib.Dynamics.IsTrajectoryPolynomialization`,
  `PaperLib.Dynamics.IsTrajectoryQuadratization`, `PaperLib.Dynamics.IsDiffPolynomialization`,
  `PaperLib.Dynamics.IsDiffQuadratization`, trajectory-differential equivalence theorems,
  `PaperLib.Dynamics.exists_affine_of_mul_coord_eq_eval_degreeLE_two`,
  `PaperLib.Dynamics.IsDiffQuadratization.exists_affine_fderiv_of_positionOnly`,
  `PaperLib.Dynamics.cubic_quadratization_witness_fin_one`.
- **Sequential three-mode contraction & Kronecker-quadratic characterization**:
  `PaperLib.Matrix.threeModeContract1`, `PaperLib.Matrix.threeModeContract2`,
  `PaperLib.Matrix.threeModeContract3`, `PaperLib.Matrix.threeModeContract3_eq_multilinearContract`,
  `PaperLib.Dynamics.isPolyVectorMapOfDegreeLE_lqEval`, `PaperLib.Dynamics.exists_lqEval_iff`,
  `PaperLib.ReducedOrder.threeModeContract3_eq_galerkinQuad`,
  `PaperLib.ReducedOrder.galerkinQuad_apply_of_support`.
- **Quadratic invariants, symplectic Runge–Kutta steps & Kahan's method**:
  `PaperLib.Dynamics.quadFunctional`, `PaperLib.Dynamics.hasFDerivAt_quadFunctional`,
  `PaperLib.Dynamics.quadFunctional_sub_eq_midpoint`, `PaperLib.ButcherTableau.IsStep`,
  `PaperLib.ButcherTableau.isStep_implicitMidpointTableau_iff`,
  `PaperLib.ButcherTableau.IsSymplecticTableau.quadFunctional_stageOut_eq`,
  `PaperLib.ButcherTableau.IsSymplecticTableau.quadFunctional_eq`,
  `PaperLib.ButcherTableau.quadFunctional_eq_of_isStep_implicitMidpointTableau`,
  `PaperLib.Dynamics.quadFunctional_rollout_eq`, `PaperLib.QuadraticVectorField.ofLq`,
  `PaperLib.QuadraticVectorField.ofLq_eval`,
  `PaperLib.QuadraticVectorField.isKahanStep_ofLq_iff_polarize`,
  `PaperLib.QuadraticVectorField.ofLq_jacobianMatrix`,
  `PaperLib.QuadraticVectorField.ofLq_kahanMatrix`,
  `PaperLib.QuadraticVectorField.isKahanStep_ofLq_iff_kahanMatrix_mulVec`,
  `PaperLib.Dynamics.kahanDriftQuadOp`,
  `PaperLib.Dynamics.kahan_quadFunctional_drift_witness_fin_two`.
-/

public section

open Matrix
open scoped Kronecker Matrix

/-! ### 1. Sequential three-mode tensor contractions and `multilinearContract` bridge -/

namespace PaperLib.Matrix

open _root_.Matrix

section ThreeModeContraction
variable {M N S : Type*} [Fintype M] [CommSemiring S]

/-- First sequential mode contraction `calB₁ r j k = ∑ i : M, V i r * calB i j k` along `V`. -/
def threeModeContract1 (V : Matrix M N S) (calB : M → M → M → S) : N → M → M → S :=
  fun r j k ↦ ∑ i : M, V i r * calB i j k

/-- Definitional expansion of `PaperLib.Matrix.threeModeContract1`. -/
theorem threeModeContract1_def (V : Matrix M N S) (calB : M → M → M → S) :
    threeModeContract1 V calB = fun r j k ↦ ∑ i : M, V i r * calB i j k := by rfl

@[simp, grind =] theorem threeModeContract1_apply (V : Matrix M N S) (calB : M → M → M → S)
    (r : N) (j k : M) : threeModeContract1 V calB r j k = ∑ i : M, V i r * calB i j k := by rfl

/-- Second sequential mode contraction `calB₂ r s k = ∑ j : M, V j s * calB₁ r j k` along `V`. -/
def threeModeContract2 (V : Matrix M N S) (calB : M → M → M → S) : N → N → M → S :=
  fun r s k ↦ ∑ j : M, V j s * threeModeContract1 V calB r j k

/-- Definitional expansion of `PaperLib.Matrix.threeModeContract2`. -/
theorem threeModeContract2_def (V : Matrix M N S) (calB : M → M → M → S) :
    threeModeContract2 V calB = fun r s k ↦ ∑ j : M, V j s * threeModeContract1 V calB r j k := by
  rfl

@[simp, grind =] theorem threeModeContract2_apply (V : Matrix M N S) (calB : M → M → M → S)
    (r s : N) (k : M) :
    threeModeContract2 V calB r s k = ∑ j : M, V j s * threeModeContract1 V calB r j k := by rfl

/-- Third sequential mode contraction `calB_R r s t = ∑ k : M, V k t * calB₂ r s k` along `V`. -/
def threeModeContract3 (V : Matrix M N S) (calB : M → M → M → S) : N → N → N → S :=
  fun r s t ↦ ∑ k : M, V k t * threeModeContract2 V calB r s k

/-- Definitional expansion of `PaperLib.Matrix.threeModeContract3`. -/
theorem threeModeContract3_def (V : Matrix M N S) (calB : M → M → M → S) :
    threeModeContract3 V calB = fun r s t ↦ ∑ k : M, V k t * threeModeContract2 V calB r s k := by
  rfl

@[simp, grind =] theorem threeModeContract3_apply (V : Matrix M N S) (calB : M → M → M → S)
    (r s t : N) :
    threeModeContract3 V calB r s t = ∑ k : M, V k t * threeModeContract2 V calB r s k := by rfl

/-- Equivalence between `Fin 3 → M` and `(M × M) × M` used to expand three-mode sums. -/
private def finThreeEquiv (M : Type*) : (Fin 3 → M) ≃ (M × M) × M where
  toFun θ := ((θ 0, θ 1), θ 2)
  invFun p := ![p.1.1, p.1.2, p.2]
  left_inv θ := by ext a; fin_cases a <;> rfl
  right_inv _ := rfl

/-- **Simultaneous multilinear contraction identity**: sequential three-mode contraction
`threeModeContract3 V calB` equals `multilinearContract (fun _ : Fin 3 ↦ Vᵀ)` evaluated at
`![r, s, t]`. -/
theorem threeModeContract3_eq_multilinearContract (V : Matrix M N S) (calB : M → M → M → S)
    (r s t : N) :
    threeModeContract3 V calB r s t =
      multilinearContract (fun _ : Fin 3 ↦ Vᵀ) (fun θ ↦ calB (θ 0) (θ 1) (θ 2)) ![r, s, t] := by
  rw [multilinearContract_apply]
  have heq : (∑ θ : Fin 3 → M, (∏ k : Fin 3, Vᵀ (![r, s, t] k) (θ k)) * calB (θ 0) (θ 1) (θ 2)) =
      ∑ p : (M × M) × M, (V p.1.1 r * V p.1.2 s * V p.2 t) * calB p.1.1 p.1.2 p.2 :=
    Fintype.sum_equiv (finThreeEquiv M) _
      (fun p : (M × M) × M ↦ (V p.1.1 r * V p.1.2 s * V p.2 t) * calB p.1.1 p.1.2 p.2) fun θ ↦ by
      change (∏ k : Fin 3, Vᵀ (![r, s, t] k) (θ k)) * calB (θ 0) (θ 1) (θ 2) =
        (V (θ 0) r * V (θ 1) s * V (θ 2) t) * calB (θ 0) (θ 1) (θ 2)
      simp [Fin.prod_univ_three, mul_assoc]
  rw [heq, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, threeModeContract3_apply, threeModeContract2_apply,
    threeModeContract1_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k j ↦ ∑ i : M, V k t * (V j s * (V i r * calB i j k)))]
  have hswap : (∑ j : M, ∑ k : M, ∑ i : M, V k t * (V j s * (V i r * calB i j k))) =
      ∑ j : M, ∑ i : M, ∑ k : M, V k t * (V j s * (V i r * calB i j k)) :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  rw [hswap, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ by simp only [mul_left_comm, mul_comm]

end ThreeModeContraction
end PaperLib.Matrix

namespace PaperLib.Dynamics
/-! ### 2. Bounded-degree polynomial vector maps and closure calculus -/
section PolyVectorMaps
variable {K M N N₁ N₂ : Type*}
/-- Predicate that `F : (M → ℝ) → (N → ℝ)` is evaluated coordinatewise by polynomials in
`MvPolynomial M ℝ`. -/
def IsPolyVectorMap (F : (M → ℝ) → (N → ℝ)) : Prop :=
  ∃ P : N → MvPolynomial M ℝ, ∀ (x : M → ℝ) (j : N), F x j = MvPolynomial.eval x (P j)

/-- Definitional expansion of `PaperLib.Dynamics.IsPolyVectorMap`. -/
theorem isPolyVectorMap_def (F : (M → ℝ) → (N → ℝ)) : IsPolyVectorMap F =
    (∃ P : N → MvPolynomial M ℝ, ∀ (x : M → ℝ) (j : N), F x j = MvPolynomial.eval x (P j)) := by rfl

theorem isPolyVectorMap_iff {F : (M → ℝ) → (N → ℝ)} : IsPolyVectorMap F ↔
    ∃ P : N → MvPolynomial M ℝ, ∀ (x : M → ℝ) (j : N), F x j = MvPolynomial.eval x (P j) := by rfl

/-- Predicate that `F : (M → ℝ) → (N → ℝ)` is evaluated coordinatewise by polynomials of total
degree at most `d`. -/
def IsPolyVectorMapOfDegreeLE (d : ℕ) (F : (M → ℝ) → (N → ℝ)) : Prop :=
  ∃ P : N → MvPolynomial M ℝ,
    (∀ j : N, (P j).totalDegree ≤ d) ∧ ∀ (x : M → ℝ) (j : N), F x j = MvPolynomial.eval x (P j)

/-- Definitional expansion of `PaperLib.Dynamics.IsPolyVectorMapOfDegreeLE`. -/
theorem isPolyVectorMapOfDegreeLE_def (d : ℕ) (F : (M → ℝ) → (N → ℝ)) :
    IsPolyVectorMapOfDegreeLE d F = (∃ P : N → MvPolynomial M ℝ, (∀ j : N, (P j).totalDegree ≤ d) ∧
      ∀ (x : M → ℝ) (j : N), F x j = MvPolynomial.eval x (P j)) := by rfl

theorem isPolyVectorMapOfDegreeLE_iff {d : ℕ} {F : (M → ℝ) → (N → ℝ)} :
    IsPolyVectorMapOfDegreeLE d F ↔ ∃ P : N → MvPolynomial M ℝ, (∀ j : N, (P j).totalDegree ≤ d) ∧
      ∀ (x : M → ℝ) (j : N), F x j = MvPolynomial.eval x (P j) := by rfl

/-- Any bounded-degree polynomial vector map is a polynomial vector map. -/
theorem IsPolyVectorMapOfDegreeLE.isPolyVectorMap {d : ℕ} {F : (M → ℝ) → (N → ℝ)}
    (h : IsPolyVectorMapOfDegreeLE d F) : IsPolyVectorMap F := let ⟨P, _, hP⟩ := h; ⟨P, hP⟩

/-- Monotonicity of `IsPolyVectorMapOfDegreeLE` in the degree bound `d`. -/
theorem IsPolyVectorMapOfDegreeLE.mono {d₁ d₂ : ℕ} {F : (M → ℝ) → (N → ℝ)}
    (h : IsPolyVectorMapOfDegreeLE d₁ F) (hd : d₁ ≤ d₂) : IsPolyVectorMapOfDegreeLE d₂ F :=
  let ⟨P, hdeg, hP⟩ := h; ⟨P, fun j ↦ (hdeg j).trans hd, hP⟩

/-- Constant vector maps have total degree `0`. -/
theorem isPolyVectorMapOfDegreeLE_const (b : N → ℝ) :
    IsPolyVectorMapOfDegreeLE 0 (fun _ : M → ℝ ↦ b) :=
  ⟨fun j ↦ MvPolynomial.C (b j), fun j ↦ (MvPolynomial.totalDegree_C (b j)).le, fun _ _ ↦ by simp⟩

/-- Coordinate reindexing `x ↦ x ∘ φ` has total degree at most `1`. -/
theorem isPolyVectorMapOfDegreeLE_coord_comp (φ : N → M) :
    IsPolyVectorMapOfDegreeLE 1 (fun (x : M → ℝ) (j : N) ↦ x (φ j)) :=
  ⟨fun j ↦ MvPolynomial.X (φ j), fun j ↦ (MvPolynomial.totalDegree_X (φ j)).le, fun _ _ ↦ by simp⟩

/-- The identity map `x ↦ x` on `M → ℝ` has total degree at most `1`. -/
theorem isPolyVectorMapOfDegreeLE_id : IsPolyVectorMapOfDegreeLE 1 (fun x : M → ℝ ↦ x) :=
  isPolyVectorMapOfDegreeLE_coord_comp id

/-- Matrix-vector multiplication `x ↦ A *ᵥ x` has total degree at most `1`. -/
theorem isPolyVectorMapOfDegreeLE_mulVec [Fintype M] (A : Matrix N M ℝ) :
    IsPolyVectorMapOfDegreeLE 1 (fun x : M → ℝ ↦ A *ᵥ x) :=
  ⟨fun j ↦ ∑ i : M, MvPolynomial.C (A j i) * MvPolynomial.X i,
    fun _ ↦ MvPolynomial.totalDegree_finsetSum_le fun _ _ ↦ (MvPolynomial.totalDegree_mul _ _).trans
      (by simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add, le_rfl]),
    fun _ _ ↦ by simp only [mulVec, dotProduct, map_sum, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X]⟩

/-- Pointwise sum of two polynomial vector maps of degree at most `d` has degree at most `d`. -/
theorem IsPolyVectorMapOfDegreeLE.add {d : ℕ} {F₁ F₂ : (M → ℝ) → (N → ℝ)}
    (h₁ : IsPolyVectorMapOfDegreeLE d F₁) (h₂ : IsPolyVectorMapOfDegreeLE d F₂) :
    IsPolyVectorMapOfDegreeLE d (fun x ↦ F₁ x + F₂ x) := by
  obtain ⟨P₁, hdeg₁, hP₁⟩ := h₁; obtain ⟨P₂, hdeg₂, hP₂⟩ := h₂
  exact ⟨fun j ↦ P₁ j + P₂ j,
    fun j ↦ (MvPolynomial.totalDegree_add _ _).trans (max_le (hdeg₁ j) (hdeg₂ j)),
    fun x j ↦ by simp only [Pi.add_apply, hP₁ x j, hP₂ x j, map_add]⟩

/-- Pointwise sum of two polynomial vector maps is a polynomial vector map. -/
theorem IsPolyVectorMap.add {F₁ F₂ : (M → ℝ) → (N → ℝ)}
    (h₁ : IsPolyVectorMap F₁) (h₂ : IsPolyVectorMap F₂) :
    IsPolyVectorMap (fun x ↦ F₁ x + F₂ x) := by
  obtain ⟨P₁, hP₁⟩ := h₁; obtain ⟨P₂, hP₂⟩ := h₂
  exact ⟨fun j ↦ P₁ j + P₂ j, fun x j ↦ by simp only [Pi.add_apply, hP₁ x j, hP₂ x j, map_add]⟩

/-- Affine vector maps `x ↦ A *ᵥ x + b` have total degree at most `1`. -/
theorem isPolyVectorMapOfDegreeLE_affine [Fintype M] (A : Matrix N M ℝ) (b : N → ℝ) :
    IsPolyVectorMapOfDegreeLE 1 (fun x : M → ℝ ↦ A *ᵥ x + b) :=
  (isPolyVectorMapOfDegreeLE_mulVec A).add ((isPolyVectorMapOfDegreeLE_const b).mono zero_le_one)

/-- Scalar multiplication `x ↦ c • F x` preserves `IsPolyVectorMapOfDegreeLE d`. -/
theorem IsPolyVectorMapOfDegreeLE.smul {d : ℕ} (c : ℝ) {F : (M → ℝ) → (N → ℝ)}
    (h : IsPolyVectorMapOfDegreeLE d F) : IsPolyVectorMapOfDegreeLE d (fun x ↦ c • F x) := by
  obtain ⟨P, hdeg, hP⟩ := h
  refine ⟨fun j ↦ c • P j, fun j ↦ (MvPolynomial.totalDegree_smul_le c (P j)).trans (hdeg j),
    fun x j ↦ ?_⟩
  dsimp only
  rw [Pi.smul_apply, hP x j, Algebra.smul_def c (P j), MvPolynomial.algebraMap_eq, map_mul,
    MvPolynomial.eval_C, smul_eq_mul]

/-- Negation `x ↦ -F x` preserves `IsPolyVectorMapOfDegreeLE d`. -/
theorem IsPolyVectorMapOfDegreeLE.neg {d : ℕ} {F : (M → ℝ) → (N → ℝ)}
    (h : IsPolyVectorMapOfDegreeLE d F) : IsPolyVectorMapOfDegreeLE d (fun x ↦ -F x) := by
  simpa only [neg_one_smul] using h.smul (-1 : ℝ)

/-- Subtraction `x ↦ F₁ x - F₂ x` preserves `IsPolyVectorMapOfDegreeLE d`. -/
theorem IsPolyVectorMapOfDegreeLE.sub {d : ℕ} {F₁ F₂ : (M → ℝ) → (N → ℝ)}
    (h₁ : IsPolyVectorMapOfDegreeLE d F₁) (h₂ : IsPolyVectorMapOfDegreeLE d F₂) :
    IsPolyVectorMapOfDegreeLE d (fun x ↦ F₁ x - F₂ x) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Pairing two polynomial maps of degree at most `d` via `Sum.elim` has degree at most `d`. -/
theorem IsPolyVectorMapOfDegreeLE.sum_elim {d : ℕ}
    {F₁ : (M → ℝ) → (N₁ → ℝ)} {F₂ : (M → ℝ) → (N₂ → ℝ)}
    (h₁ : IsPolyVectorMapOfDegreeLE d F₁) (h₂ : IsPolyVectorMapOfDegreeLE d F₂) :
    IsPolyVectorMapOfDegreeLE d (fun x ↦ Sum.elim (F₁ x) (F₂ x)) := by
  obtain ⟨P₁, hdeg₁, hP₁⟩ := h₁; obtain ⟨P₂, hdeg₂, hP₂⟩ := h₂
  refine ⟨Sum.elim P₁ P₂, fun j ↦ ?_, fun x j ↦ ?_⟩
  · cases j with | inl j₁ => exact hdeg₁ j₁ | inr j₂ => exact hdeg₂ j₂
  · cases j with | inl j₁ => exact hP₁ x j₁ | inr j₂ => exact hP₂ x j₂

/-- Entrywise Hadamard product `x ↦ F₁ x * F₂ x` adds total degree bounds `d₁ + d₂`. -/
theorem IsPolyVectorMapOfDegreeLE.mul {d₁ d₂ : ℕ} {F₁ F₂ : (M → ℝ) → (N → ℝ)}
    (h₁ : IsPolyVectorMapOfDegreeLE d₁ F₁) (h₂ : IsPolyVectorMapOfDegreeLE d₂ F₂) :
    IsPolyVectorMapOfDegreeLE (d₁ + d₂) (fun x ↦ F₁ x * F₂ x) := by
  obtain ⟨P₁, hdeg₁, hP₁⟩ := h₁; obtain ⟨P₂, hdeg₂, hP₂⟩ := h₂
  exact ⟨fun j ↦ P₁ j * P₂ j,
    fun j ↦ (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hdeg₁ j) (hdeg₂ j)),
    fun x j ↦ by simp only [Pi.mul_apply, hP₁ x j, hP₂ x j, map_mul]⟩

/-- Entrywise Hadamard product of two degree-`≤ 1` polynomial vector maps has degree at most `2`. -/
theorem IsPolyVectorMapOfDegreeLE.mul_of_le_one {F₁ F₂ : (M → ℝ) → (N → ℝ)}
    (h₁ : IsPolyVectorMapOfDegreeLE 1 F₁) (h₂ : IsPolyVectorMapOfDegreeLE 1 F₂) :
    IsPolyVectorMapOfDegreeLE 2 (fun x ↦ F₁ x * F₂ x) := h₁.mul h₂

private lemma totalDegree_bind₁_le {σ τ : Type*} (g : σ → MvPolynomial τ ℝ) {d : ℕ}
    (hg : ∀ i : σ, (g i).totalDegree ≤ d) (p : MvPolynomial σ ℝ) :
    (MvPolynomial.bind₁ g p).totalDegree ≤ p.totalDegree * d := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_
  rw [MvPolynomial.bind₁_monomial]
  calc (MvPolynomial.C (p.coeff s) * ∏ i ∈ s.support, g i ^ s i).totalDegree
      ≤ 0 + ∑ i ∈ s.support, (g i ^ s i).totalDegree :=
        (MvPolynomial.totalDegree_mul _ _).trans
          (add_le_add (MvPolynomial.totalDegree_C _).le (MvPolynomial.totalDegree_finsetProd _ _))
    _ ≤ ∑ i ∈ s.support, s i * d := by
        rw [zero_add]
        exact Finset.sum_le_sum fun i _ ↦
          (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (s i) (hg i))
    _ = (s.sum fun _ e ↦ e) * d := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ p.totalDegree * d := Nat.mul_le_mul_right d (MvPolynomial.le_totalDegree hs)

/-- Composition `x ↦ F (G x)` of polynomial vector maps multiplies total degree bounds `d₁ * d₂`. -/
theorem IsPolyVectorMapOfDegreeLE.comp {d₁ d₂ : ℕ}
    {F : (M → ℝ) → (N → ℝ)} {G : (K → ℝ) → (M → ℝ)}
    (hF : IsPolyVectorMapOfDegreeLE d₁ F) (hG : IsPolyVectorMapOfDegreeLE d₂ G) :
    IsPolyVectorMapOfDegreeLE (d₁ * d₂) (fun x ↦ F (G x)) := by
  obtain ⟨P, hdegP, hP⟩ := hF; obtain ⟨Q, hdegQ, hQ⟩ := hG
  refine ⟨fun j ↦ MvPolynomial.bind₁ Q (P j),
    fun j ↦ (totalDegree_bind₁_le Q hdegQ (P j)).trans (Nat.mul_le_mul_right d₂ (hdegP j)),
    fun x j ↦ ?_⟩
  dsimp only
  rw [hP (G x) j, show G x = fun m ↦ MvPolynomial.eval x (Q m) from funext fun m ↦ hQ x m]
  exact (MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℝ) x Q (P j)).symm

/-- Precomposing a degree-`≤ d` polynomial map with a degree-`≤ 1` map preserves degree `≤ d`. -/
theorem IsPolyVectorMapOfDegreeLE.comp_of_degreeLE_one {d : ℕ}
    {F : (M → ℝ) → (N → ℝ)} {G : (K → ℝ) → (M → ℝ)}
    (hF : IsPolyVectorMapOfDegreeLE d F) (hG : IsPolyVectorMapOfDegreeLE 1 G) :
    IsPolyVectorMapOfDegreeLE d (fun x ↦ F (G x)) := by simpa only [mul_one] using hF.comp hG

/-- Precomposing a degree-`≤ d` polynomial vector map with `x ↦ A *ᵥ x` preserves degree `≤ d`. -/
theorem IsPolyVectorMapOfDegreeLE.comp_mulVec [Fintype K] {d : ℕ}
    {F : (M → ℝ) → (N → ℝ)} (hF : IsPolyVectorMapOfDegreeLE d F) (A : Matrix M K ℝ) :
    IsPolyVectorMapOfDegreeLE d (fun x : K → ℝ ↦ F (A *ᵥ x)) :=
  hF.comp_of_degreeLE_one (isPolyVectorMapOfDegreeLE_mulVec A)

end PolyVectorMaps

/-! ### 3. Trajectory and differential polynomialization / quadratization -/
section QuadratizationDefs
variable {I L : Type*}
/-- Auxiliary lifting `w` is a trajectory polynomialization of `ẏ = f(y)` if polynomial maps
`(fBar, fAux)` govern `(y, w ∘ y)` along every global trajectory of `f`. -/
def IsTrajectoryPolynomialization (f : (I → ℝ) → (I → ℝ)) (w : (I → ℝ) → (L → ℝ)) : Prop :=
  ∃ (fBar : (I ⊕ L → ℝ) → (I → ℝ)) (fAux : (I ⊕ L → ℝ) → (L → ℝ)),
    IsPolyVectorMap fBar ∧ IsPolyVectorMap fAux ∧
    ∀ y : ℝ → I → ℝ, (∀ t, HasDerivAt y (f (y t)) t) → ∀ t,
      HasDerivAt y (fBar (Sum.elim (y t) (w (y t)))) t ∧
      HasDerivAt (w ∘ y) (fAux (Sum.elim (y t) (w (y t)))) t

/-- Definitional expansion of `PaperLib.Dynamics.IsTrajectoryPolynomialization`. -/
theorem isTrajectoryPolynomialization_def (f : (I → ℝ) → (I → ℝ)) (w : (I → ℝ) → (L → ℝ)) :
    IsTrajectoryPolynomialization f w =
      (∃ (fBar : (I ⊕ L → ℝ) → (I → ℝ)) (fAux : (I ⊕ L → ℝ) → (L → ℝ)),
        IsPolyVectorMap fBar ∧ IsPolyVectorMap fAux ∧
        ∀ y : ℝ → I → ℝ, (∀ t, HasDerivAt y (f (y t)) t) → ∀ t,
          HasDerivAt y (fBar (Sum.elim (y t) (w (y t)))) t ∧
          HasDerivAt (w ∘ y) (fAux (Sum.elim (y t) (w (y t)))) t) := by rfl

theorem isTrajectoryPolynomialization_iff
    {f : (I → ℝ) → (I → ℝ)} {w : (I → ℝ) → (L → ℝ)} : IsTrajectoryPolynomialization f w ↔
    ∃ (fBar : (I ⊕ L → ℝ) → (I → ℝ)) (fAux : (I ⊕ L → ℝ) → (L → ℝ)),
      IsPolyVectorMap fBar ∧ IsPolyVectorMap fAux ∧
      ∀ y : ℝ → I → ℝ, (∀ t, HasDerivAt y (f (y t)) t) → ∀ t,
        HasDerivAt y (fBar (Sum.elim (y t) (w (y t)))) t ∧
        HasDerivAt (w ∘ y) (fAux (Sum.elim (y t) (w (y t)))) t := by rfl

/-- Auxiliary lifting `w` is a trajectory quadratization of `ẏ = f(y)` if the lifted polynomial
maps `(fBar, fAux)` both have total degree at most `2`. -/
def IsTrajectoryQuadratization (f : (I → ℝ) → (I → ℝ)) (w : (I → ℝ) → (L → ℝ)) : Prop :=
  ∃ (fBar : (I ⊕ L → ℝ) → (I → ℝ)) (fAux : (I ⊕ L → ℝ) → (L → ℝ)),
    IsPolyVectorMapOfDegreeLE 2 fBar ∧ IsPolyVectorMapOfDegreeLE 2 fAux ∧
    ∀ y : ℝ → I → ℝ, (∀ t, HasDerivAt y (f (y t)) t) → ∀ t,
      HasDerivAt y (fBar (Sum.elim (y t) (w (y t)))) t ∧
      HasDerivAt (w ∘ y) (fAux (Sum.elim (y t) (w (y t)))) t

/-- Definitional expansion of `PaperLib.Dynamics.IsTrajectoryQuadratization`. -/
theorem isTrajectoryQuadratization_def (f : (I → ℝ) → (I → ℝ)) (w : (I → ℝ) → (L → ℝ)) :
    IsTrajectoryQuadratization f w =
      (∃ (fBar : (I ⊕ L → ℝ) → (I → ℝ)) (fAux : (I ⊕ L → ℝ) → (L → ℝ)),
        IsPolyVectorMapOfDegreeLE 2 fBar ∧ IsPolyVectorMapOfDegreeLE 2 fAux ∧
        ∀ y : ℝ → I → ℝ, (∀ t, HasDerivAt y (f (y t)) t) → ∀ t,
          HasDerivAt y (fBar (Sum.elim (y t) (w (y t)))) t ∧
          HasDerivAt (w ∘ y) (fAux (Sum.elim (y t) (w (y t)))) t) := by rfl

theorem isTrajectoryQuadratization_iff
    {f : (I → ℝ) → (I → ℝ)} {w : (I → ℝ) → (L → ℝ)} : IsTrajectoryQuadratization f w ↔
    ∃ (fBar : (I ⊕ L → ℝ) → (I → ℝ)) (fAux : (I ⊕ L → ℝ) → (L → ℝ)),
      IsPolyVectorMapOfDegreeLE 2 fBar ∧ IsPolyVectorMapOfDegreeLE 2 fAux ∧
      ∀ y : ℝ → I → ℝ, (∀ t, HasDerivAt y (f (y t)) t) → ∀ t,
        HasDerivAt y (fBar (Sum.elim (y t) (w (y t)))) t ∧
        HasDerivAt (w ∘ y) (fAux (Sum.elim (y t) (w (y t)))) t := by rfl

/-- Every trajectory quadratization is a trajectory polynomialization. -/
theorem IsTrajectoryQuadratization.isTrajectoryPolynomialization
    {f : (I → ℝ) → (I → ℝ)} {w : (I → ℝ) → (L → ℝ)} (h : IsTrajectoryQuadratization f w) :
    IsTrajectoryPolynomialization f w :=
  let ⟨fBar, fAux, hfBar, hfAux, htraj⟩ := h
  ⟨fBar, fAux, hfBar.isPolyVectorMap, hfAux.isPolyVectorMap, htraj⟩

/-- Differential polynomialization: `w` is Fréchet differentiable and polynomial maps `(fBar, fAux)`
satisfy `f y = fBar (y, w y)` and `fderiv ℝ w y (f y) = fAux (y, w y)` for all `y`. -/
def IsDiffPolynomialization (f : (I → ℝ) → (I → ℝ)) (w : (I → ℝ) → (L → ℝ)) : Prop :=
  Differentiable ℝ w ∧ ∃ (fBar : (I ⊕ L → ℝ) → (I → ℝ)) (fAux : (I ⊕ L → ℝ) → (L → ℝ)),
    IsPolyVectorMap fBar ∧ IsPolyVectorMap fAux ∧
    ∀ y : I → ℝ, f y = fBar (Sum.elim y (w y)) ∧ fderiv ℝ w y (f y) = fAux (Sum.elim y (w y))

/-- Definitional expansion of `PaperLib.Dynamics.IsDiffPolynomialization`. -/
theorem isDiffPolynomialization_def (f : (I → ℝ) → (I → ℝ)) (w : (I → ℝ) → (L → ℝ)) :
    IsDiffPolynomialization f w = (Differentiable ℝ w ∧
      ∃ (fBar : (I ⊕ L → ℝ) → (I → ℝ)) (fAux : (I ⊕ L → ℝ) → (L → ℝ)),
        IsPolyVectorMap fBar ∧ IsPolyVectorMap fAux ∧ ∀ y : I → ℝ,
          f y = fBar (Sum.elim y (w y)) ∧ fderiv ℝ w y (f y) = fAux (Sum.elim y (w y))) := by rfl

theorem isDiffPolynomialization_iff
    {f : (I → ℝ) → (I → ℝ)} {w : (I → ℝ) → (L → ℝ)} : IsDiffPolynomialization f w ↔
    Differentiable ℝ w ∧ ∃ (fBar : (I ⊕ L → ℝ) → (I → ℝ)) (fAux : (I ⊕ L → ℝ) → (L → ℝ)),
      IsPolyVectorMap fBar ∧ IsPolyVectorMap fAux ∧ ∀ y : I → ℝ,
        f y = fBar (Sum.elim y (w y)) ∧ fderiv ℝ w y (f y) = fAux (Sum.elim y (w y)) := by rfl

/-- Differential quadratization: `w` is Fréchet differentiable and degree-`≤ 2` polynomial maps
`(fBar, fAux)` satisfy `f y = fBar (y, w y)` and `fderiv ℝ w y (f y) = fAux (y, w y)` for all `y`.
-/
def IsDiffQuadratization (f : (I → ℝ) → (I → ℝ)) (w : (I → ℝ) → (L → ℝ)) : Prop :=
  Differentiable ℝ w ∧ ∃ (fBar : (I ⊕ L → ℝ) → (I → ℝ)) (fAux : (I ⊕ L → ℝ) → (L → ℝ)),
    IsPolyVectorMapOfDegreeLE 2 fBar ∧ IsPolyVectorMapOfDegreeLE 2 fAux ∧
    ∀ y : I → ℝ, f y = fBar (Sum.elim y (w y)) ∧ fderiv ℝ w y (f y) = fAux (Sum.elim y (w y))

/-- Definitional expansion of `PaperLib.Dynamics.IsDiffQuadratization`. -/
theorem isDiffQuadratization_def (f : (I → ℝ) → (I → ℝ)) (w : (I → ℝ) → (L → ℝ)) :
    IsDiffQuadratization f w = (Differentiable ℝ w ∧
      ∃ (fBar : (I ⊕ L → ℝ) → (I → ℝ)) (fAux : (I ⊕ L → ℝ) → (L → ℝ)),
        IsPolyVectorMapOfDegreeLE 2 fBar ∧ IsPolyVectorMapOfDegreeLE 2 fAux ∧ ∀ y : I → ℝ,
          f y = fBar (Sum.elim y (w y)) ∧ fderiv ℝ w y (f y) = fAux (Sum.elim y (w y))) := by rfl

theorem isDiffQuadratization_iff
    {f : (I → ℝ) → (I → ℝ)} {w : (I → ℝ) → (L → ℝ)} : IsDiffQuadratization f w ↔
    Differentiable ℝ w ∧ ∃ (fBar : (I ⊕ L → ℝ) → (I → ℝ)) (fAux : (I ⊕ L → ℝ) → (L → ℝ)),
      IsPolyVectorMapOfDegreeLE 2 fBar ∧ IsPolyVectorMapOfDegreeLE 2 fAux ∧ ∀ y : I → ℝ,
        f y = fBar (Sum.elim y (w y)) ∧ fderiv ℝ w y (f y) = fAux (Sum.elim y (w y)) := by rfl

/-- Every differential quadratization is a differential polynomialization. -/
theorem IsDiffQuadratization.isDiffPolynomialization
    {f : (I → ℝ) → (I → ℝ)} {w : (I → ℝ) → (L → ℝ)} (h : IsDiffQuadratization f w) :
    IsDiffPolynomialization f w :=
  let ⟨hw, fBar, fAux, hfBar, hfAux, hEq⟩ := h
  ⟨hw, fBar, fAux, hfBar.isPolyVectorMap, hfAux.isPolyVectorMap, hEq⟩

/-- Constructor for `IsDiffPolynomialization` from explicit pointwise `HasFDerivAt` witnesses. -/
theorem IsDiffPolynomialization.of_hasFDerivAt
    {f : (I → ℝ) → (I → ℝ)} {w : (I → ℝ) → (L → ℝ)} {dw : (I → ℝ) → (I → ℝ) →L[ℝ] (L → ℝ)}
    {fBar : (I ⊕ L → ℝ) → (I → ℝ)} {fAux : (I ⊕ L → ℝ) → (L → ℝ)}
    (hw : ∀ y, HasFDerivAt w (dw y) y) (hfBar : IsPolyVectorMap fBar)
    (hfAux : IsPolyVectorMap fAux) (hf : ∀ y, f y = fBar (Sum.elim y (w y)))
    (hdw : ∀ y, dw y (f y) = fAux (Sum.elim y (w y))) : IsDiffPolynomialization f w :=
  ⟨fun y ↦ (hw y).differentiableAt, fBar, fAux, hfBar, hfAux, fun y ↦
    ⟨hf y, by rw [(hw y).fderiv, hdw y]⟩⟩

/-- Constructor for `IsDiffQuadratization` from explicit pointwise `HasFDerivAt` witnesses. -/
theorem IsDiffQuadratization.of_hasFDerivAt
    {f : (I → ℝ) → (I → ℝ)} {w : (I → ℝ) → (L → ℝ)} {dw : (I → ℝ) → (I → ℝ) →L[ℝ] (L → ℝ)}
    {fBar : (I ⊕ L → ℝ) → (I → ℝ)} {fAux : (I ⊕ L → ℝ) → (L → ℝ)}
    (hw : ∀ y, HasFDerivAt w (dw y) y) (hfBar : IsPolyVectorMapOfDegreeLE 2 fBar)
    (hfAux : IsPolyVectorMapOfDegreeLE 2 fAux) (hf : ∀ y, f y = fBar (Sum.elim y (w y)))
    (hdw : ∀ y, dw y (f y) = fAux (Sum.elim y (w y))) : IsDiffQuadratization f w :=
  ⟨fun y ↦ (hw y).differentiableAt, fBar, fAux, hfBar, hfAux, fun y ↦
    ⟨hf y, by rw [(hw y).fderiv, hdw y]⟩⟩

end QuadratizationDefs

section QuadratizationEquiv
variable {I L : Type*} [Finite I] [Finite L] {f : (I → ℝ) → (I → ℝ)} {w : (I → ℝ) → (L → ℝ)}

/-- Every differential polynomialization is a trajectory polynomialization via the chain rule. -/
theorem IsDiffPolynomialization.isTrajectoryPolynomialization (h : IsDiffPolynomialization f w) :
    IsTrajectoryPolynomialization f w := by
  have := Fintype.ofFinite I; have := Fintype.ofFinite L
  obtain ⟨hw, fBar, fAux, hfBar, hfAux, hEq⟩ := h
  exact ⟨fBar, fAux, hfBar, hfAux, fun y hy t ↦
    ⟨(hEq (y t)).1 ▸ hy t, (hEq (y t)).2 ▸ (hw (y t)).hasFDerivAt.comp_hasDerivAt t (hy t)⟩⟩

/-- Every differential quadratization is a trajectory quadratization via the chain rule. -/
theorem IsDiffQuadratization.isTrajectoryQuadratization (h : IsDiffQuadratization f w) :
    IsTrajectoryQuadratization f w := by
  have := Fintype.ofFinite I; have := Fintype.ofFinite L
  obtain ⟨hw, fBar, fAux, hfBar, hfAux, hEq⟩ := h
  exact ⟨fBar, fAux, hfBar, hfAux, fun y hy t ↦
    ⟨(hEq (y t)).1 ▸ hy t, (hEq (y t)).2 ▸ (hw (y t)).hasFDerivAt.comp_hasDerivAt t (hy t)⟩⟩

private lemma eq_and_fderiv_eq_of_trajectory
    {fBar : (I ⊕ L → ℝ) → (I → ℝ)} {fAux : (I ⊕ L → ℝ) → (L → ℝ)} (hw : Differentiable ℝ w)
    (hsol : ∀ y₀ : I → ℝ, ∃ γ : ℝ → I → ℝ, γ 0 = y₀ ∧ ∀ t, HasDerivAt γ (f (γ t)) t)
    (htraj : ∀ y : ℝ → I → ℝ, (∀ t, HasDerivAt y (f (y t)) t) → ∀ t,
      HasDerivAt y (fBar (Sum.elim (y t) (w (y t)))) t ∧
      HasDerivAt (w ∘ y) (fAux (Sum.elim (y t) (w (y t)))) t) (y₀ : I → ℝ) :
    f y₀ = fBar (Sum.elim y₀ (w y₀)) ∧ fderiv ℝ w y₀ (f y₀) = fAux (Sum.elim y₀ (w y₀)) := by
  have := Fintype.ofFinite I; have := Fintype.ofFinite L
  obtain ⟨γ, hγ0, hγ⟩ := hsol y₀; obtain ⟨h1, h2⟩ := htraj γ hγ 0
  have hf_eq := (hγ 0).unique h1
  have hdw_eq := ((hw (γ 0)).hasFDerivAt.comp_hasDerivAt 0 (hγ 0)).unique h2
  rw [hγ0] at hf_eq hdw_eq; exact ⟨hf_eq, hdw_eq⟩

/-- Converse: when trajectories exist through every initial state, any differentiable trajectory
polynomialization is a differential polynomialization. -/
theorem IsTrajectoryPolynomialization.isDiffPolynomialization
    (htraj : IsTrajectoryPolynomialization f w) (hw : Differentiable ℝ w)
    (hsol : ∀ y₀ : I → ℝ, ∃ γ : ℝ → I → ℝ, γ 0 = y₀ ∧ ∀ t, HasDerivAt γ (f (γ t)) t) :
    IsDiffPolynomialization f w :=
  let ⟨fBar, fAux, hfBar, hfAux, hEq⟩ := htraj
  ⟨hw, fBar, fAux, hfBar, hfAux, eq_and_fderiv_eq_of_trajectory hw hsol hEq⟩

/-- Converse: when trajectories exist through every initial state, any differentiable trajectory
quadratization is a differential quadratization. -/
theorem IsTrajectoryQuadratization.isDiffQuadratization
    (htraj : IsTrajectoryQuadratization f w) (hw : Differentiable ℝ w)
    (hsol : ∀ y₀ : I → ℝ, ∃ γ : ℝ → I → ℝ, γ 0 = y₀ ∧ ∀ t, HasDerivAt γ (f (γ t)) t) :
    IsDiffQuadratization f w :=
  let ⟨fBar, fAux, hfBar, hfAux, hEq⟩ := htraj
  ⟨hw, fBar, fAux, hfBar, hfAux, eq_and_fderiv_eq_of_trajectory hw hsol hEq⟩

end QuadratizationEquiv

/-! ### 4. Velocity-linear degree-two factorization and position-only second-order liftings -/
section VelocityLinearFactorization
private lemma finsupp_sum_le_two_cases {σ : Type*} {s : σ →₀ ℕ} (hs : (s.sum fun _ e ↦ e) ≤ 2) :
    s = 0 ∨ (∃ a : σ, s = Finsupp.single a 1) ∨
      ∃ a b : σ, s = Finsupp.single a 1 + Finsupp.single b 1 := by
  classical
  have hcard : Multiset.card (Finsupp.toMultiset s) ≤ 2 := by simpa [Function.id_def] using hs
  have hinj : ∀ {t : σ →₀ ℕ}, Finsupp.toMultiset t = Finsupp.toMultiset s → t = s := fun ht ↦ by
    ext x; rw [← Finsupp.count_toMultiset, ← Finsupp.count_toMultiset, ht]
  interval_cases h : Multiset.card (Finsupp.toMultiset s)
  · exact .inl (hinj (by simp [Multiset.card_eq_zero.mp h])).symm
  · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h
    exact .inr (.inl ⟨a, (hinj (by simp [ha])).symm⟩)
  · obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp h
    refine .inr (.inr ⟨a, b, (hinj ?_).symm⟩)
    rw [map_add, Finsupp.toMultiset_single, Finsupp.toMultiset_single, one_nsmul, one_nsmul, hab]
    exact Multiset.singleton_add a {b}

private lemma eval_monomial_single_one {σ : Type*} (z : σ → ℝ) (a : σ) (c : ℝ) :
    MvPolynomial.eval z (MvPolynomial.monomial (Finsupp.single a 1) c) = c * z a := by
  rw [← MvPolynomial.C_mul_X_eq_monomial, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

private lemma eval_monomial_single_add_single {σ : Type*} (z : σ → ℝ) (a b : σ) (c : ℝ) :
    MvPolynomial.eval z (MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) c) =
      c * z a * z b := by
  have hm : (MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) c :
      MvPolynomial σ ℝ) = MvPolynomial.C c * MvPolynomial.X a * MvPolynomial.X b := by
    rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      mul_one]
  rw [hm, map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_X]

private lemma exists_affine_ray_extractor {M N : Type*} [Fintype M]
    {P : MvPolynomial (M ⊕ N) ℝ} (hdeg : P.totalDegree ≤ 2) (n₀ : N) :
    ∃ (c₀ : ℝ) (c : M → ℝ), ∀ (x : M → ℝ) (a : ℝ) (d₀ : N → ℝ),
      (d₀ n₀ = 1 ∧ ∀ n, n ≠ n₀ → d₀ n = 0) →
      a = MvPolynomial.eval (Sum.elim x d₀) P → -a = MvPolynomial.eval (Sum.elim x (-d₀)) P →
      a = c₀ + ∑ m : M, c m * x m := by
  classical
  let e₀ : N → ℝ := fun n ↦ if n = n₀ then 1 else 0
  have he₀ : ∀ {d₀ : N → ℝ}, (d₀ n₀ = 1 ∧ ∀ n, n ≠ n₀ → d₀ n = 0) → d₀ = e₀ := fun ⟨h1, hne⟩ ↦ by
    ext n; by_cases h : n = n₀ <;> simp [e₀, h, h1, hne]
  have hlin : ∀ (u : M ⊕ N) (x : M → ℝ),
      Sum.elim x (0 : N → ℝ) u = ∑ m : M, (if u = Sum.inl m then 1 else 0) * x m := by
    rintro (m | n) x <;> simp
  have hterm : ∀ s ∈ P.support, ∃ (b₀ : ℝ) (b : M → ℝ), ∀ x : M → ℝ,
      (1 / 2 : ℝ) * (MvPolynomial.eval (Sum.elim x e₀) (MvPolynomial.monomial s (P.coeff s)) -
        MvPolynomial.eval (Sum.elim x (-e₀)) (MvPolynomial.monomial s (P.coeff s))) =
        b₀ + ∑ m : M, b m * x m := fun s hs ↦ by
    rcases finsupp_sum_le_two_cases ((MvPolynomial.le_totalDegree hs).trans hdeg) with
      rfl | ⟨u, rfl⟩ | ⟨u, w, rfl⟩
    · exact ⟨0, 0, fun _ ↦ by simp⟩
    · refine ⟨P.coeff (Finsupp.single u 1) * Sum.elim (0 : M → ℝ) e₀ u, 0, fun x ↦ ?_⟩
      cases u; · simp [eval_monomial_single_one]
      · simp [eval_monomial_single_one]; ring
    · let cv := P.coeff (Finsupp.single u 1 + Finsupp.single w 1)
      refine ⟨0, fun m ↦ cv * ((if u = Sum.inl m then 1 else 0) * Sum.elim (0 : M → ℝ) e₀ w +
          Sum.elim (0 : M → ℝ) e₀ u * (if w = Sum.inl m then 1 else 0)), fun x ↦ ?_⟩
      have hquad : (1 / 2 : ℝ) * (cv * Sum.elim x e₀ u * Sum.elim x e₀ w -
          cv * Sum.elim x (-e₀) u * Sum.elim x (-e₀) w) =
          cv * (Sum.elim x (0 : N → ℝ) u * Sum.elim (0 : M → ℝ) e₀ w +
            Sum.elim (0 : M → ℝ) e₀ u * Sum.elim x (0 : N → ℝ) w) := by
        cases u <;> cases w <;> simp <;> ring
      rw [eval_monomial_single_add_single, eval_monomial_single_add_single, hquad,
        hlin u x, hlin w x, zero_add]
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
  choose b₀ b hb using hterm
  refine ⟨∑ s ∈ P.support.attach, b₀ s.1 s.2, fun m ↦ ∑ s ∈ P.support.attach, b s.1 s.2 m,
    fun x a d₀ hd₀ haPos haNeg ↦ ?_⟩
  rw [he₀ hd₀] at haPos haNeg
  have ha : a = (1 / 2 : ℝ) *
      (MvPolynomial.eval (Sum.elim x e₀) P - MvPolynomial.eval (Sum.elim x (-e₀)) P) := by linarith
  rw [ha]
  conv_lhs => rw [P.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_attach P.support]
  rw [Finset.sum_congr rfl fun s _ ↦ hb s.1 s.2 x, Finset.sum_add_distrib]
  congr 1; simp_rw [Finset.sum_mul]; exact Finset.sum_comm

/-- **Degree-two factorization of velocity-linear polynomials**: if `P : MvPolynomial (M ⊕ N) ℝ`
has total degree at most `2` and `ψ(x) * v n₀ = P(x, v)` for all `x, v`, then `ψ` is affine-linear.
-/
theorem exists_affine_of_mul_coord_eq_eval_degreeLE_two {M N : Type*} [Fintype M]
    {P : MvPolynomial (M ⊕ N) ℝ} (hdeg : P.totalDegree ≤ 2) (n₀ : N) {ψ : (M → ℝ) → ℝ}
    (hP : ∀ (x : M → ℝ) (v : N → ℝ), ψ x * v n₀ = MvPolynomial.eval (Sum.elim x v) P) :
    ∃ (c₀ : ℝ) (c : M → ℝ), ∀ x : M → ℝ, ψ x = c₀ + ∑ m : M, c m * x m := by
  classical
  obtain ⟨c₀, c, hc⟩ := exists_affine_ray_extractor hdeg n₀
  refine ⟨c₀, c, fun x ↦ ?_⟩
  let d₀ : N → ℝ := fun n ↦ if n = n₀ then 1 else 0
  have h1 := hP x d₀; simp only [d₀, ↓reduceIte, mul_one] at h1
  have h2 := hP x (-d₀); simp only [d₀, Pi.neg_apply, ↓reduceIte, mul_neg, mul_one] at h2
  exact hc x (ψ x) d₀ ⟨by simp [d₀], fun n hn ↦ by simp [d₀, hn]⟩ h1 h2

/-- **Position-only second-order lifting directional-derivative structure**: if
`fderiv ℝ τ q p ℓ = P ℓ ((q, τ q), p)` with `(P ℓ).totalDegree ≤ 2`, then
`fderiv ℝ τ q (Pi.single i 1) ℓ` is an affine-linear combination of `(q, τ q)`. -/
theorem exists_affine_fderiv_of_eval_degreeLE_two {I L : Type*} [Fintype I] [DecidableEq I]
    [Fintype L] {τ : (I → ℝ) → (L → ℝ)} {P : L → MvPolynomial ((I ⊕ L) ⊕ I) ℝ}
    (hdeg : ∀ ℓ : L, (P ℓ).totalDegree ≤ 2)
    (hP : ∀ (q p : I → ℝ) (ℓ : L),
      fderiv ℝ τ q p ℓ = MvPolynomial.eval (Sum.elim (Sum.elim q (τ q)) p) (P ℓ))
    (ℓ : L) (i : I) :
    ∃ (c₀ : ℝ) (c₁ : I → ℝ) (c₂ : L → ℝ), ∀ q : I → ℝ,
      fderiv ℝ τ q (Pi.single i 1) ℓ = c₀ + (∑ j : I, c₁ j * q j) + (∑ k : L, c₂ k * τ q k) := by
  obtain ⟨c₀, c, hc⟩ := exists_affine_ray_extractor (hdeg ℓ) i
  refine ⟨c₀, c ∘ Sum.inl, c ∘ Sum.inr, fun q ↦ ?_⟩
  let d₀ : I → ℝ := Pi.single i (1 : ℝ)
  have haNeg : -(fderiv ℝ τ q d₀ ℓ) =
      MvPolynomial.eval (Sum.elim (Sum.elim q (τ q)) (-d₀)) (P ℓ) := by
    rw [show -(fderiv ℝ τ q d₀ ℓ) = fderiv ℝ τ q (-d₀) ℓ by simp only [map_neg, Pi.neg_apply]]
    exact hP q (-d₀) ℓ
  have haff := hc (Sum.elim q (τ q)) (fderiv ℝ τ q d₀ ℓ) d₀
    ⟨by simp [d₀], fun j hj ↦ Pi.single_eq_of_ne hj 1⟩ (hP q d₀ ℓ) haNeg
  rw [haff, Fintype.sum_sum_type, add_assoc]; rfl

/-- **Second-order ODE position-only differential quadratization corollary**: if `w(q, p) = τ(q)`
(`Differentiable ℝ τ`) differentially quadratizes `q̇ = p, ṗ = F(q)`, then every
`fderiv ℝ τ q (Pi.single i 1) ℓ` is affine-linear in `(q, τ q)`. -/
theorem IsDiffQuadratization.exists_affine_fderiv_of_positionOnly {I L : Type*}
    [Fintype I] [DecidableEq I] [Fintype L]
    {F : (I → ℝ) → (I → ℝ)} {τ : (I → ℝ) → (L → ℝ)} (hτ : Differentiable ℝ τ)
    (hq : IsDiffQuadratization
      (fun z : I ⊕ I → ℝ ↦ Sum.elim (z ∘ Sum.inr) (F (z ∘ Sum.inl)))
      (fun z : I ⊕ I → ℝ ↦ τ (z ∘ Sum.inl))) (ℓ : L) (i : I) :
    ∃ (c₀ : ℝ) (c₁ : I → ℝ) (c₂ : L → ℝ), ∀ q : I → ℝ,
      fderiv ℝ τ q (Pi.single i 1) ℓ = c₀ + (∑ j : I, c₁ j * q j) + (∑ k : L, c₂ k * τ q k) := by
  obtain ⟨_, _, fAux, _, ⟨Q, hdegQ, hQ⟩, hEq⟩ := hq
  let e : (I ⊕ I) ⊕ L ≃ (I ⊕ L) ⊕ I :=
    { toFun := fun
        | .inl (.inl j) => .inl (.inl j) | .inl (.inr j) => .inr j | .inr k => .inl (.inr k)
      invFun := fun
        | .inl (.inl j) => .inl (.inl j) | .inl (.inr k) => .inr k | .inr j => .inl (.inr j)
      left_inv := fun x ↦ by rcases x with (j | j) | k <;> rfl
      right_inv := fun y ↦ by rcases y with (j | k) | j <;> rfl }
  refine exists_affine_fderiv_of_eval_degreeLE_two
    (P := fun k ↦ MvPolynomial.renameEquiv ℝ e (Q k))
    (fun k ↦ (MvPolynomial.totalDegree_renameEquiv e (Q k)).trans_le (hdegQ k)) (fun q p k ↦ ?_) ℓ i
  let proj₁ : (I ⊕ I → ℝ) →L[ℝ] (I → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ z ∘ Sum.inl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hcomp : HasFDerivAt (fun z : I ⊕ I → ℝ ↦ τ (z ∘ Sum.inl))
      ((fderiv ℝ τ q).comp proj₁) (Sum.elim q p) :=
    (hτ q).hasFDerivAt.comp (Sum.elim q p) proj₁.hasFDerivAt
  have hdf : fderiv ℝ τ q p = fAux (Sum.elim (Sum.elim q p) (τ q)) := by
    have h2 := (hEq (Sum.elim q p)).2; rw [hcomp.fderiv] at h2; exact h2
  rw [congrFun hdf k, hQ _ k]; simp only [MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename]
  rw [show (Sum.elim (Sum.elim q (τ q)) p) ∘ e = Sum.elim (Sum.elim q p) (τ q) by
    ext ((j | j) | k') <;> rfl]

end VelocityLinearFactorization

/-! ### 5. Kronecker-quadratic polynomial equivalence and `PaperLib.ReducedOrder` assembly -/
section KroneckerQuadratic
variable {M : Type*} [Fintype M]

/-- Every `PaperLib.ReducedOrder.lqEval A B` is a polynomial vector map of total degree at most
`2`. -/
theorem isPolyVectorMapOfDegreeLE_lqEval (A : Matrix M M ℝ) (B : Matrix M (M × M) ℝ) :
    IsPolyVectorMapOfDegreeLE 2 (PaperLib.ReducedOrder.lqEval A B) := by
  have hkron : IsPolyVectorMapOfDegreeLE 2 (fun y : M → ℝ ↦ PaperLib.Matrix.kroneckerVec y y) := by
    rw [show (fun y : M → ℝ ↦ PaperLib.Matrix.kroneckerVec y y) =
        fun y : M → ℝ ↦ (fun p : M × M ↦ y p.1) * fun p : M × M ↦ y p.2 by
      ext y ⟨j, k⟩; simp]
    exact (isPolyVectorMapOfDegreeLE_coord_comp (Prod.fst : M × M → M)).mul_of_le_one
      (isPolyVectorMapOfDegreeLE_coord_comp (Prod.snd : M × M → M))
  have hquad :
      IsPolyVectorMapOfDegreeLE 2 (fun y : M → ℝ ↦ B *ᵥ PaperLib.Matrix.kroneckerVec y y) := by
    simpa only [one_mul] using (isPolyVectorMapOfDegreeLE_mulVec B).comp hkron
  have hlq : PaperLib.ReducedOrder.lqEval A B =
      fun x ↦ A *ᵥ x + B *ᵥ PaperLib.Matrix.kroneckerVec x x :=
    funext (PaperLib.ReducedOrder.lqEval_def A B)
  rw [hlq]
  exact ((isPolyVectorMapOfDegreeLE_mulVec A).mono (by norm_num)).add hquad

/-- **Kronecker-quadratic polynomial characterization**: `F : (M → ℝ) → (M → ℝ)` has the form
`PaperLib.ReducedOrder.lqEval A B` if and only if `IsPolyVectorMapOfDegreeLE 2 F ∧ F 0 = 0`. -/
theorem exists_lqEval_iff (F : (M → ℝ) → (M → ℝ)) :
    (∃ (A : Matrix M M ℝ) (B : Matrix M (M × M) ℝ), F = PaperLib.ReducedOrder.lqEval A B) ↔
      (IsPolyVectorMapOfDegreeLE 2 F ∧ F 0 = 0) := by
  refine ⟨fun ⟨A, B, hAB⟩ ↦ hAB ▸
    ⟨isPolyVectorMapOfDegreeLE_lqEval A B, PaperLib.ReducedOrder.lqEval_zero A B⟩, ?_⟩
  rintro ⟨⟨P, hdeg, hF⟩, hF0⟩; classical
  have hterm : ∀ (i : M) (s : M →₀ ℕ), s ∈ (P i).support →
      ∃ (a : M → ℝ) (b : M × M → ℝ), ∀ y : M → ℝ,
        MvPolynomial.eval y (MvPolynomial.monomial s ((P i).coeff s)) =
          a ⬝ᵥ y + b ⬝ᵥ PaperLib.Matrix.kroneckerVec y y := fun i s hs ↦ by
    have hc0 : (P i).coeff 0 = 0 := by
      have h0 : MvPolynomial.eval (0 : M → ℝ) (P i) = 0 := by rw [← hF 0 i, hF0, Pi.zero_apply]
      rwa [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] at h0
    rcases finsupp_sum_le_two_cases ((MvPolynomial.le_totalDegree hs).trans (hdeg i)) with
      rfl | ⟨j, rfl⟩ | ⟨j, k, rfl⟩
    · exact absurd hc0 (MvPolynomial.mem_support_iff.mp hs)
    · exact ⟨Pi.single j ((P i).coeff (Finsupp.single j 1)), 0,
        fun y ↦ by simp [eval_monomial_single_one]⟩
    · exact ⟨0, Pi.single (j, k) ((P i).coeff (Finsupp.single j 1 + Finsupp.single k 1)),
        fun y ↦ by simp [eval_monomial_single_add_single, mul_assoc]⟩
  choose a b hab using hterm
  refine ⟨Matrix.of fun i j ↦ ∑ s ∈ (P i).support.attach, a i s.1 s.2 j,
    Matrix.of fun i jk ↦ ∑ s ∈ (P i).support.attach, b i s.1 s.2 jk, ?_⟩
  ext y i; rw [hF y i]
  conv_lhs => rw [(P i).as_sum, map_sum, ← Finset.sum_attach (P i).support]
  rw [Finset.sum_congr rfl fun s _ ↦ hab i s.1 s.2 y, Finset.sum_add_distrib]
  simp only [PaperLib.ReducedOrder.lqEval_def, Pi.add_apply, mulVec, dotProduct, Matrix.of_apply,
    Finset.sum_mul]
  congr 1 <;> exact Finset.sum_comm

end KroneckerQuadratic
end PaperLib.Dynamics

namespace PaperLib.ReducedOrder
section ThreeModeGalerkin
variable {M N S : Type*} [Fintype M] [CommSemiring S]

/-- **Benner–Gugercin–Willcox three-mode sequential contraction identity**:
`PaperLib.Matrix.threeModeContract3` agrees entrywise with `PaperLib.ReducedOrder.galerkinQuad` of
its mode-$1$ matricization. -/
theorem threeModeContract3_eq_galerkinQuad
    (V : Matrix M N S) (calB : M → M → M → S) (r s t : N) :
    PaperLib.Matrix.threeModeContract3 V calB r s t =
      galerkinQuad V (Matrix.of fun i jk ↦ calB i jk.1 jk.2) r (s, t) := by
  simp only [PaperLib.Matrix.threeModeContract3_apply, PaperLib.Matrix.threeModeContract2_apply,
    PaperLib.Matrix.threeModeContract1_apply, galerkinQuad_def, Matrix.mul_apply, transpose_apply,
    Matrix.of_apply, kroneckerMap_apply, Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun k j ↦ ∑ i : M, V k t * (V j s * (V i r * calB i j k)))]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun i _ ↦ by simp only [mul_left_comm, mul_comm]

/-- **Sparse-column support reduction for `PaperLib.ReducedOrder.galerkinQuad`**: when all columns
of `B` outside `supp : Finset (M × M)` vanish, assembling `galerkinQuad V B` contracts only over
`jk ∈ supp`. -/
theorem galerkinQuad_apply_of_support
    (V : Matrix M N S) (B : Matrix M (M × M) S) (supp : Finset (M × M))
    (hsupp : ∀ (i : M) (jk : M × M), jk ∉ supp → B i jk = 0) (r s t : N) :
    galerkinQuad V B r (s, t) = ∑ jk ∈ supp, (Vᵀ * B) r jk * V jk.1 s * V jk.2 t := by
  rw [galerkinQuad_def, Matrix.mul_apply]; symm
  refine (Finset.sum_subset (Finset.subset_univ supp) fun jk _ hjk ↦ ?_).trans
    (Finset.sum_congr rfl fun jk _ ↦ by rw [kroneckerMap_apply, mul_assoc])
  have hcol : (Vᵀ * B) r jk = 0 := by
    simp only [Matrix.mul_apply, transpose_apply, hsupp _ jk hjk, mul_zero, Finset.sum_const_zero]
  rw [hcol, zero_mul, zero_mul]

end ThreeModeGalerkin
end PaperLib.ReducedOrder

/-! ### 6. Quadratic invariants, symplectic Runge–Kutta steps, and Kahan's polarized method -/

namespace PaperLib.Dynamics

open _root_.Dynamics

section QuadFunctional
variable {M : Type*} [Fintype M]

/-- Inhomogeneous quadratic functional `(1 / 2) * (y ⬝ᵥ Q *ᵥ y) + (c ⬝ᵥ y) + d` on `M → ℝ`. -/
noncomputable def quadFunctional (Q : Matrix M M ℝ) (c : M → ℝ) (d : ℝ) (y : M → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (y ⬝ᵥ (Q *ᵥ y)) + (c ⬝ᵥ y) + d

/-- Definitional expansion of `PaperLib.Dynamics.quadFunctional`. -/
theorem quadFunctional_def (Q : Matrix M M ℝ) (c : M → ℝ) (d : ℝ) (y : M → ℝ) :
    quadFunctional Q c d y = (1 / 2 : ℝ) * (y ⬝ᵥ (Q *ᵥ y)) + (c ⬝ᵥ y) + d := by rfl

@[simp, grind =] theorem quadFunctional_apply
    (Q : Matrix M M ℝ) (c : M → ℝ) (d : ℝ) (y : M → ℝ) :
    quadFunctional Q c d y = (1 / 2 : ℝ) * (y ⬝ᵥ (Q *ᵥ y)) + (c ⬝ᵥ y) + d := by rfl

/-- Evaluating `quadFunctional Q c d` at `0` recovers the constant term `d`. -/
@[grind =] theorem quadFunctional_zero (Q : Matrix M M ℝ) (c : M → ℝ) (d : ℝ) :
    quadFunctional Q c d 0 = d := by
  simp only [quadFunctional_def, mulVec_zero, dotProduct_zero, mul_zero, zero_add]

/-- Fréchet derivative of `quadFunctional Q c d` for symmetric `Q` (`Q.IsSymm`) is
`dotProductCLM (Q *ᵥ y + c)`. -/
theorem hasFDerivAt_quadFunctional {Q : Matrix M M ℝ} (hQ : Q.IsSymm)
    (c : M → ℝ) (d : ℝ) (y : M → ℝ) :
    HasFDerivAt (quadFunctional Q c d) (dotProductCLM (Q *ᵥ y + c)) y := by
  have h2 : HasFDerivAt (fun z : M → ℝ ↦ c ⬝ᵥ z) (dotProductCLM c) y :=
    (dotProductCLM c).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ (dotProductCLM_apply c z).symm)
  refine (((hasFDerivAt_quadraticForm hQ.eq y).add h2).add_const d).congr_fderiv ?_
  ext v; change (dotProductCLM (Q *ᵥ y)) v + (dotProductCLM c) v = _
  simp only [dotProductCLM_apply, add_dotProduct]

/-- **Exact midpoint polarization identity**: for symmetric `Q` (`Q.IsSymm`), the increment of
`quadFunctional Q c d` from `y₀` to `y₁` equals `(Q *ᵥ ((1 / 2) • (y₀ + y₁)) + c) ⬝ᵥ (y₁ - y₀)`. -/
theorem quadFunctional_sub_eq_midpoint {Q : Matrix M M ℝ} (hQ : Q.IsSymm)
    (c : M → ℝ) (d : ℝ) (y₀ y₁ : M → ℝ) :
    quadFunctional Q c d y₁ - quadFunctional Q c d y₀ =
      (Q *ᵥ ((1 / 2 : ℝ) • (y₀ + y₁)) + c) ⬝ᵥ (y₁ - y₀) := by
  have hcross : y₀ ⬝ᵥ (Q *ᵥ y₁) = y₁ ⬝ᵥ (Q *ᵥ y₀) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hQ.eq, dotProduct_comm]
  simp only [quadFunctional_def, mulVec_smul, mulVec_add, add_dotProduct, dotProduct_sub,
    smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm (Q *ᵥ y₀) y₁, dotProduct_comm (Q *ᵥ y₀) y₀,
    dotProduct_comm (Q *ᵥ y₁) y₁, dotProduct_comm (Q *ᵥ y₁) y₀, hcross]; ring

end QuadFunctional
end PaperLib.Dynamics

namespace PaperLib.ButcherTableau

open _root_.ButcherTableau

section StepAndQuadInvariants

/-- Two-point Runge–Kutta step relation: `(y₀, y₁)` is a step of `T : _root_.ButcherTableau s` for
`f` with step size `h` if there exists a stage solution `Y : Fin s → E` of
`T.IsStageSolution f h y₀ Y` with readout `T.stageOut f h y₀ Y = y₁`. -/
def IsStep {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : _root_.ButcherTableau s) (f : E → E) (h : ℝ) (y₀ y₁ : E) : Prop :=
  ∃ Y : Fin s → E, T.IsStageSolution f h y₀ Y ∧ T.stageOut f h y₀ Y = y₁

/-- Definitional expansion of `PaperLib.ButcherTableau.IsStep`. -/
theorem isStep_def {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : _root_.ButcherTableau s) (f : E → E) (h : ℝ) (y₀ y₁ : E) :
    IsStep T f h y₀ y₁ =
      (∃ Y : Fin s → E, T.IsStageSolution f h y₀ Y ∧ T.stageOut f h y₀ Y = y₁) := by rfl

theorem isStep_iff {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {T : _root_.ButcherTableau s} {f : E → E} {h : ℝ} {y₀ y₁ : E} :
    IsStep T f h y₀ y₁ ↔
      ∃ Y : Fin s → E, T.IsStageSolution f h y₀ Y ∧ T.stageOut f h y₀ Y = y₁ := by rfl

/-- **Implicit midpoint Butcher-tableau characterization**: `(y₀, y₁)` is a Runge–Kutta step of the
1-stage Gauss–Legendre `implicitMidpointTableau` if and only if
`y₁ - y₀ = h • f ((1 / 2) • (y₀ + y₁))`. -/
theorem isStep_implicitMidpointTableau_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → E} {h : ℝ} {y₀ y₁ : E} :
    IsStep implicitMidpointTableau f h y₀ y₁ ↔ y₁ - y₀ = h • f ((1 / 2 : ℝ) • (y₀ + y₁)) := by
  rw [isStep_iff]
  constructor
  · rintro ⟨Y, hY, hout⟩
    have h0 := isStageSolution_iff_forall.mp hY 0
    simp only [Fin.sum_univ_one, Fin.isValue, implicitMidpointTableau_matrix_apply] at h0
    simp only [stageOut_apply, Fin.sum_univ_one, Fin.isValue, implicitMidpointTableau_weights_apply,
      one_smul] at hout
    have hdiff : y₁ - y₀ = h • f (Y 0) := sub_eq_iff_eq_add'.mpr hout.symm
    have hmid : Y 0 = (1 / 2 : ℝ) • (y₀ + y₁) := by
      have h1 : Y 0 = y₀ + (1 / 2 : ℝ) • (y₁ - y₀) := by
        rw [← h0, hdiff, smul_comm h (1 / 2 : ℝ)]
      have h2 : y₀ + (1 / 2 : ℝ) • (y₁ - y₀) = (1 / 2 : ℝ) • (y₀ + y₁) := by
        calc
          y₀ + (1 / 2 : ℝ) • (y₁ - y₀)
              = (1 : ℝ) • y₀ + ((1 / 2 : ℝ) • y₁ - (1 / 2 : ℝ) • y₀) := by rw [one_smul, smul_sub]
          _ = ((1 : ℝ) - 1 / 2) • y₀ + (1 / 2 : ℝ) • y₁ := by rw [sub_smul]; abel
          _ = (1 / 2 : ℝ) • (y₀ + y₁) := by norm_num [smul_add]
      exact h1.trans h2
    rwa [← hmid]
  · intro hm
    refine ⟨fun _ ↦ (1 / 2 : ℝ) • (y₀ + y₁), isStageSolution_iff_forall.mpr fun i ↦ ?_, ?_⟩
    · fin_cases i
      simp only [Fin.sum_univ_one, implicitMidpointTableau_matrix_apply]
      rw [smul_comm h (1 / 2 : ℝ), ← hm]
      calc
        y₀ + (1 / 2 : ℝ) • (y₁ - y₀)
            = (1 : ℝ) • y₀ + ((1 / 2 : ℝ) • y₁ - (1 / 2 : ℝ) • y₀) := by rw [one_smul, smul_sub]
        _ = ((1 : ℝ) - 1 / 2) • y₀ + (1 / 2 : ℝ) • y₁ := by rw [sub_smul]; abel
        _ = (1 / 2 : ℝ) • (y₀ + y₁) := by norm_num [smul_add]
    · simp only [stageOut_apply, Fin.sum_univ_one, implicitMidpointTableau_weights_apply, one_smul,
        ← hm, add_sub_cancel]

/-- Homogenized bilinear form on `(M → ℝ) × ℝ` representing `PaperLib.Dynamics.quadFunctional Q c d`
on the affine hyperplane `(y, 1)`. -/
private noncomputable def quadHomogBilin {M : Type*} [Fintype M]
    (Q : Matrix M M ℝ) (c : M → ℝ) (d : ℝ) :
    ((M → ℝ) × ℝ) →ₗ[ℝ] ((M → ℝ) × ℝ) →ₗ[ℝ] ℝ where
  toFun p :=
    { toFun := fun q ↦
        (1 / 2 : ℝ) * (p.1 ⬝ᵥ (Q *ᵥ q.1)) +
          (1 / 2 : ℝ) * (p.2 * (c ⬝ᵥ q.1) + q.2 * (c ⬝ᵥ p.1)) + d * (p.2 * q.2)
      map_add' := fun q₁ q₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, mulVec_add, dotProduct_add]; ring
      map_smul' := fun r q ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, mulVec_smul, dotProduct_smul, smul_eq_mul,
          RingHom.id_apply]; ring }
  map_add' p₁ p₂ := by
    apply LinearMap.ext; intro q
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add,
      add_dotProduct, dotProduct_add]; ring
  map_smul' r p := by
    apply LinearMap.ext; intro q
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring

/-- **Cooper–Sanz-Serna conservation of inhomogeneous quadratic invariants**: for any symplectic
Butcher tableau `T` (`T.IsSymplecticTableau`), symmetric `Q`, and vector field `f` satisfying
`(Q *ᵥ y + c) ⬝ᵥ f y = 0` everywhere, every stage solution preserves
`PaperLib.Dynamics.quadFunctional Q c d` from `y₀` to `T.stageOut f h y₀ Y` (deduced from
`IsSymplecticTableau.bilinear_stageOut_self`). -/
theorem IsSymplecticTableau.quadFunctional_stageOut_eq {s : ℕ} {M : Type*} [Fintype M]
    {T : _root_.ButcherTableau s} (hT : T.IsSymplecticTableau) {Q : Matrix M M ℝ} (hQ : Q.IsSymm)
    {c : M → ℝ} (d : ℝ) {f : (M → ℝ) → (M → ℝ)} (hinv : ∀ y : M → ℝ, (Q *ᵥ y + c) ⬝ᵥ f y = 0)
    {h : ℝ} {y₀ : M → ℝ} {Y : Fin s → M → ℝ} (hY : T.IsStageSolution f h y₀ Y) :
    PaperLib.Dynamics.quadFunctional Q c d (T.stageOut f h y₀ Y) =
      PaperLib.Dynamics.quadFunctional Q c d y₀ := by
  classical
  let B := quadHomogBilin Q c d
  have hB_symm : ∀ u v : (M → ℝ) × ℝ, B u v = B v u := fun u v ↦ by
    have hcross : u.1 ⬝ᵥ (Q *ᵥ v.1) = v.1 ⬝ᵥ (Q *ᵥ u.1) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hQ.eq, dotProduct_comm]
    simp only [B, quadHomogBilin, LinearMap.coe_mk, AddHom.coe_mk, hcross]; ring
  let f' : (M → ℝ) × ℝ → (M → ℝ) × ℝ := fun p ↦ if p.2 = 1 then (f p.1, 0) else 0
  have hfB : ∀ p : (M → ℝ) × ℝ, B p (f' p) = 0 := fun ⟨y, α⟩ ↦ by
    by_cases hα : α = 1
    · subst hα
      have hy : y ⬝ᵥ (Q *ᵥ f y) = (Q *ᵥ y) ⬝ᵥ f y := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hQ.eq]
      have h0 := hinv y; rw [add_dotProduct] at h0
      simp only [f', ↓reduceIte, B, quadHomogBilin, LinearMap.coe_mk, AddHom.coe_mk, hy]
      linarith
    · simp only [f', hα, ↓reduceIte, map_zero]
  let Y' : Fin s → (M → ℝ) × ℝ := fun i ↦ (Y i, 1)
  have hY' : T.IsStageSolution f' h (y₀, 1) Y' := by
    rw [isStageSolution_iff_forall] at hY ⊢
    intro i; apply Prod.ext
    · simpa [Y', f', Prod.fst_sum] using hY i
    · simp [Y', f', Prod.snd_sum]
  have hout : T.stageOut f' h (y₀, 1) Y' = (T.stageOut f h y₀ Y, 1) := by
    apply Prod.ext
    · simp [stageOut_apply, Y', f', Prod.fst_sum]
    · simp [stageOut_apply, Y', f', Prod.snd_sum]
  have hcons := hT.bilinear_stageOut_self B hB_symm hfB hY'
  rw [hout] at hcons
  have eval1 : ∀ y : M → ℝ, B (y, 1) (y, 1) = PaperLib.Dynamics.quadFunctional Q c d y := fun y ↦ by
    simp only [B, quadHomogBilin, LinearMap.coe_mk, AddHom.coe_mk,
      PaperLib.Dynamics.quadFunctional_def]
    ring
  rwa [eval1, eval1] at hcons

/-- Every two-point Runge–Kutta step `IsStep T f h y₀ y₁` of a symplectic Butcher tableau preserves
`PaperLib.Dynamics.quadFunctional Q c d` whenever `(Q *ᵥ y + c) ⬝ᵥ f y = 0` everywhere. -/
theorem IsSymplecticTableau.quadFunctional_eq {s : ℕ} {M : Type*} [Fintype M]
    {T : _root_.ButcherTableau s} (hT : T.IsSymplecticTableau) {Q : Matrix M M ℝ} (hQ : Q.IsSymm)
    {c : M → ℝ} (d : ℝ) {f : (M → ℝ) → (M → ℝ)} (hinv : ∀ y : M → ℝ, (Q *ᵥ y + c) ⬝ᵥ f y = 0)
    {h : ℝ} {y₀ y₁ : M → ℝ} (hstep : IsStep T f h y₀ y₁) :
    PaperLib.Dynamics.quadFunctional Q c d y₁ = PaperLib.Dynamics.quadFunctional Q c d y₀ := by
  rcases hstep with ⟨Y, hY, rfl⟩
  exact IsSymplecticTableau.quadFunctional_stageOut_eq hT hQ d hinv hY

/-- **Single-step exact quadratic-invariant conservation of the implicit midpoint rule**: via
`implicitMidpointTableau_isSymplecticTableau`, every `IsStep implicitMidpointTableau` preserves
`PaperLib.Dynamics.quadFunctional Q c d` identically. -/
theorem quadFunctional_eq_of_isStep_implicitMidpointTableau {M : Type*} [Fintype M]
    {Q : Matrix M M ℝ} (hQ : Q.IsSymm) {c : M → ℝ} (d : ℝ) {f : (M → ℝ) → (M → ℝ)}
    (hinv : ∀ y : M → ℝ, (Q *ᵥ y + c) ⬝ᵥ f y = 0) {h : ℝ} {y₀ y₁ : M → ℝ}
    (hstep : IsStep implicitMidpointTableau f h y₀ y₁) :
    PaperLib.Dynamics.quadFunctional Q c d y₁ = PaperLib.Dynamics.quadFunctional Q c d y₀ :=
  IsSymplecticTableau.quadFunctional_eq implicitMidpointTableau_isSymplecticTableau hQ d hinv hstep

end StepAndQuadInvariants
end PaperLib.ButcherTableau

namespace PaperLib.Dynamics
/-- **Multi-step rollout conservation of the implicit midpoint rule** with arbitrary step sizes
`steps : ℕ → ℝ`. -/
theorem quadFunctional_rollout_eq {M : Type*} [Fintype M] {Q : Matrix M M ℝ} (hQ : Q.IsSymm)
    {c : M → ℝ} (d : ℝ) {f : (M → ℝ) → (M → ℝ)} (hinv : ∀ y : M → ℝ, (Q *ᵥ y + c) ⬝ᵥ f y = 0)
    {steps : ℕ → ℝ} {seq : ℕ → M → ℝ}
    (hseq : ∀ n : ℕ,
      PaperLib.ButcherTableau.IsStep implicitMidpointTableau f (steps n) (seq n) (seq (n + 1)))
    (k : ℕ) :
    quadFunctional Q c d (seq k) = quadFunctional Q c d (seq 0) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    exact (PaperLib.ButcherTableau.quadFunctional_eq_of_isStep_implicitMidpointTableau hQ d hinv
      (hseq n)).trans ih
end PaperLib.Dynamics

namespace PaperLib.QuadraticVectorField

open _root_.QuadraticVectorField

section LqSystem
variable {K M : Type*} [Field K] [Fintype M]

/-- Symmetrized bilinear Kronecker map
`(u, v) ↦ (2 : K)⁻¹ • (B *ᵥ (PaperLib.Matrix.kroneckerVec u v + PaperLib.Matrix.kroneckerVec v u))`.
-/
private def lqSymmBilin (B : Matrix M (M × M) K) : (M → K) →ₗ[K] (M → K) →ₗ[K] (M → K) where
  toFun u :=
    { toFun := fun v ↦
        (2 : K)⁻¹ • (B *ᵥ (PaperLib.Matrix.kroneckerVec u v + PaperLib.Matrix.kroneckerVec v u))
      map_add' := fun v₁ v₂ ↦ by
        rw [PaperLib.Matrix.kroneckerVec_add_right, PaperLib.Matrix.kroneckerVec_add_left,
          add_add_add_comm, mulVec_add, smul_add]
      map_smul' := fun c v ↦ by
        rw [PaperLib.Matrix.kroneckerVec_smul_right, PaperLib.Matrix.kroneckerVec_smul_left,
          ← smul_add, mulVec_smul, RingHom.id_apply, smul_comm] }
  map_add' u₁ u₂ := by
    ext v i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply]
    rw [PaperLib.Matrix.kroneckerVec_add_left, PaperLib.Matrix.kroneckerVec_add_right,
      add_add_add_comm, mulVec_add, smul_add, Pi.add_apply]
  map_smul' c u := by
    ext v i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
    rw [PaperLib.Matrix.kroneckerVec_smul_left, PaperLib.Matrix.kroneckerVec_smul_right,
      ← smul_add, mulVec_smul, smul_comm]

/-- Canonical `QuadraticVectorField K (M → K)` associated with a homogeneous linear-quadratic
system `(A, B)`, with linear part `A.mulVecLin` and symmetrized Kronecker bilinear part. -/
def ofLq (A : Matrix M M K) (B : Matrix M (M × M) K) : _root_.QuadraticVectorField K (M → K) where
  const := 0
  lin := A.mulVecLin
  quad := lqSymmBilin B
  quad_symm u v := by
    simp only [lqSymmBilin, LinearMap.coe_mk, AddHom.coe_mk,
      add_comm (PaperLib.Matrix.kroneckerVec u v) (PaperLib.Matrix.kroneckerVec v u)]

/-- Constant part of `PaperLib.QuadraticVectorField.ofLq A B` vanishes. -/
@[simp, grind =] theorem ofLq_const (A : Matrix M M K) (B : Matrix M (M × M) K) :
    (ofLq A B).const = 0 := by rfl

/-- Linear part of `PaperLib.QuadraticVectorField.ofLq A B` evaluates `A *ᵥ v`. -/
@[simp, grind =] theorem ofLq_lin_apply (A : Matrix M M K) (B : Matrix M (M × M) K) (v : M → K) :
    (ofLq A B).lin v = A *ᵥ v := by rfl

/-- Symmetric bilinear part of `PaperLib.QuadraticVectorField.ofLq A B`. -/
@[simp, grind =] theorem ofLq_quad_apply
    (A : Matrix M M K) (B : Matrix M (M × M) K) (u v : M → K) :
    (ofLq A B).quad u v =
      (2 : K)⁻¹ •
        (B *ᵥ (PaperLib.Matrix.kroneckerVec u v + PaperLib.Matrix.kroneckerVec v u)) := by rfl

/-- When `(2 : K) ≠ 0`, evaluating `PaperLib.QuadraticVectorField.ofLq A B` agrees with
`PaperLib.ReducedOrder.lqEval A B`. -/
theorem ofLq_eval (A : Matrix M M K) (B : Matrix M (M × M) K) (h2 : (2 : K) ≠ 0) (y : M → K) :
    (ofLq A B).eval y = PaperLib.ReducedOrder.lqEval A B y := by
  rw [eval_def, ofLq_const, zero_add, ofLq_lin_apply, ofLq_quad_apply, ← two_smul K, mulVec_smul,
    inv_smul_smul₀ h2, PaperLib.ReducedOrder.lqEval_def]

/-- Polarized vector field of `PaperLib.QuadraticVectorField.ofLq A B`. -/
theorem ofLq_polarize (A : Matrix M M K) (B : Matrix M (M × M) K) (y₀ y₁ : M → K) :
    (ofLq A B).polarize y₀ y₁ =
      (2 : K)⁻¹ • (A *ᵥ (y₁ + y₀)) +
        (2 : K)⁻¹ •
          (B *ᵥ (PaperLib.Matrix.kroneckerVec y₀ y₁ + PaperLib.Matrix.kroneckerVec y₁ y₀)) := by
  simp only [polarize_def, ofLq_const, zero_add, ofLq_lin_apply, ofLq_quad_apply]

/-- When `(2 : K) ≠ 0`, `(ofLq A B).IsKahanStep h y₀ y₁` coincides with the polarized Kronecker
discretization `y₁ - y₀ = h • ((1/2) A (y₁ + y₀) + (1/2) B (y₀ ⊗ y₁ + y₁ ⊗ y₀))`. -/
theorem isKahanStep_ofLq_iff_polarize (A : Matrix M M K) (B : Matrix M (M × M) K)
    (h2 : (2 : K) ≠ 0) (h : K) (y₀ y₁ : M → K) :
    (ofLq A B).IsKahanStep h y₀ y₁ ↔
      y₁ - y₀ = h • ((2 : K)⁻¹ • (A *ᵥ (y₁ + y₀)) +
        (2 : K)⁻¹ •
          (B *ᵥ (PaperLib.Matrix.kroneckerVec y₀ y₁ + PaperLib.Matrix.kroneckerVec y₁ y₀))) := by
  rw [(ofLq A B).isKahanStep_iff_polarize h2, ofLq_polarize]

/-- Jacobian action of `PaperLib.QuadraticVectorField.ofLq A B` when `(2 : K) ≠ 0`. -/
theorem ofLq_jacobian_apply (A : Matrix M M K) (B : Matrix M (M × M) K)
    (h2 : (2 : K) ≠ 0) (y₀ v : M → K) :
    (ofLq A B).jacobian y₀ v =
      A *ᵥ v + B *ᵥ (PaperLib.Matrix.kroneckerVec y₀ v + PaperLib.Matrix.kroneckerVec v y₀) := by
  rw [jacobian_apply, ofLq_lin_apply, ofLq_quad_apply, smul_inv_smul₀ h2]

/-- Explicit matrix formula for `(ofLq A B).jacobianMatrix y₀` when `(2 : K) ≠ 0`:
`A + Matrix.of (fun i j ↦ ∑ k, (B i (j, k) + B i (k, j)) * y₀ k)`. -/
theorem ofLq_jacobianMatrix [DecidableEq M] (A : Matrix M M K) (B : Matrix M (M × M) K)
    (h2 : (2 : K) ≠ 0) (y₀ : M → K) :
    (ofLq A B).jacobianMatrix y₀ =
      A + Matrix.of fun i j ↦ ∑ k : M, (B i (j, k) + B i (k, j)) * y₀ k := by
  ext i j
  rw [jacobianMatrix_def, LinearMap.toMatrix'_apply, ofLq_jacobian_apply A B h2, Pi.add_apply,
    Matrix.add_apply, Matrix.of_apply, mulVec_single_one]
  congr 1
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  have hterm : ∀ k l : M,
      B i (k, l) * (PaperLib.Matrix.kroneckerVec y₀ (Pi.single j 1) +
          PaperLib.Matrix.kroneckerVec (Pi.single j 1) y₀) (k, l) =
        (if l = j then B i (k, l) * y₀ k else 0) +
          (if k = j then B i (k, l) * y₀ l else 0) := fun k l ↦ by
    simp only [Pi.add_apply, PaperLib.Matrix.kroneckerVec_apply, Pi.single_apply]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k l ↦ if k = j then B i (k, l) * y₀ l else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Explicit matrix formula for `(ofLq A B).kahanMatrix h y₀` when `(2 : K) ≠ 0`:
`1 - (h / 2) • A - (h / 2) • Matrix.of (fun i j ↦ ∑ k, (B i (j, k) + B i (k, j)) * y₀ k)`. -/
theorem ofLq_kahanMatrix [DecidableEq M] (A : Matrix M M K) (B : Matrix M (M × M) K)
    (h2 : (2 : K) ≠ 0) (h : K) (y₀ : M → K) :
    (ofLq A B).kahanMatrix h y₀ =
      1 - (h / 2) • A -
        (h / 2) • Matrix.of fun i j ↦ ∑ k : M, (B i (j, k) + B i (k, j)) * y₀ k := by
  rw [kahanMatrix_def, ofLq_jacobianMatrix A B h2, smul_add, sub_add_eq_sub_sub]

/-- **Linearly implicit system characterization of Kahan's method**: when `(2 : K) ≠ 0`,
`(ofLq A B).IsKahanStep h y₀ y₁` holds if and only if
`(ofLq A B).kahanMatrix h y₀ *ᵥ y₁ = (1 + (h / 2) • A) *ᵥ y₀`. -/
theorem isKahanStep_ofLq_iff_kahanMatrix_mulVec [DecidableEq M] (A : Matrix M M K)
    (B : Matrix M (M × M) K) (h2 : (2 : K) ≠ 0) (h : K) (y₀ y₁ : M → K) :
    (ofLq A B).IsKahanStep h y₀ y₁ ↔
      (ofLq A B).kahanMatrix h y₀ *ᵥ y₁ = (1 + (h / 2) • A) *ᵥ y₀ := by
  have hk0 : (ofLq A B).kahanMatrix h y₀ *ᵥ y₀ =
      y₀ - ((h / 2) • (A *ᵥ y₀) + h • (B *ᵥ PaperLib.Matrix.kroneckerVec y₀ y₀)) := by
    rw [kahanMatrix_def, sub_mulVec, one_mulVec, smul_mulVec, mulVec_jacobianMatrix,
      ofLq_jacobian_apply A B h2, smul_add, ← two_smul K (PaperLib.Matrix.kroneckerVec y₀ y₀),
      mulVec_smul, smul_smul, div_mul_cancel₀ h h2]
  rw [(ofLq A B).isKahanStep_iff_kahanOp_sub_eq h2, ← mulVec_kahanMatrix, mulVec_sub, hk0,
    ofLq_eval A B h2, PaperLib.ReducedOrder.lqEval_def, smul_add, add_mulVec, one_mulVec,
    smul_mulVec]
  constructor <;> intro H
  · calc
      (ofLq A B).kahanMatrix h y₀ *ᵥ y₁
          = ((ofLq A B).kahanMatrix h y₀ *ᵥ y₁ -
              (y₀ - ((h / 2) • (A *ᵥ y₀) + h • (B *ᵥ PaperLib.Matrix.kroneckerVec y₀ y₀)))) +
            (y₀ - ((h / 2) • (A *ᵥ y₀) + h • (B *ᵥ PaperLib.Matrix.kroneckerVec y₀ y₀))) := by
          abel
      _ = (h • (A *ᵥ y₀) + h • (B *ᵥ PaperLib.Matrix.kroneckerVec y₀ y₀)) +
            (y₀ - ((h / 2) • (A *ᵥ y₀) + h • (B *ᵥ PaperLib.Matrix.kroneckerVec y₀ y₀))) := by
          rw [H]
      _ = y₀ + (h - h / 2) • (A *ᵥ y₀) := by rw [sub_smul]; abel
      _ = y₀ + (h / 2) • (A *ᵥ y₀) := by
          congr 2; apply (mul_left_injective₀ h2).eq_iff.mp
          rw [sub_mul, div_mul_cancel₀ h h2, mul_two, add_sub_cancel_right]
  · calc
      (ofLq A B).kahanMatrix h y₀ *ᵥ y₁ -
          (y₀ - ((h / 2) • (A *ᵥ y₀) + h • (B *ᵥ PaperLib.Matrix.kroneckerVec y₀ y₀)))
          = (y₀ + (h / 2) • (A *ᵥ y₀)) -
              (y₀ - ((h / 2) • (A *ᵥ y₀) + h • (B *ᵥ PaperLib.Matrix.kroneckerVec y₀ y₀))) := by
          rw [H]
      _ = ((h / 2 + h / 2) • (A *ᵥ y₀)) + h • (B *ᵥ PaperLib.Matrix.kroneckerVec y₀ y₀) := by
          rw [add_smul]; abel
      _ = h • (A *ᵥ y₀) + h • (B *ᵥ PaperLib.Matrix.kroneckerVec y₀ y₀) := by
          congr 2; apply (mul_left_injective₀ h2).eq_iff.mp
          rw [add_mul, div_mul_cancel₀ h h2, mul_two]

end LqSystem
end PaperLib.QuadraticVectorField

/-! ### 7. Concrete quadratization and Kahan quadratic-energy drift sharpness witnesses -/

namespace PaperLib.Dynamics
section Witnesses

/-- Concrete `Fin 1` quadratization witness: `y ↦ -(y 0 ^ 3)` does not have polynomial degree at
most `2`, yet `w(y) = y₀²` is both a differential and trajectory quadratization of `ẏ = -y³`. -/
theorem cubic_quadratization_witness_fin_one :
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun y _ ↦ -(y 0 ^ 3)
    let w : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun y _ ↦ y 0 ^ 2
    ¬ IsPolyVectorMapOfDegreeLE 2 f ∧
      IsDiffQuadratization f w ∧ IsTrajectoryQuadratization f w := by
  dsimp only
  let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun y _ ↦ -(y 0 ^ 3)
  let w : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun y _ ↦ y 0 ^ 2
  have hnot : ¬ IsPolyVectorMapOfDegreeLE 2 f := by
    rintro ⟨P, hdeg, hP⟩; let q := P 0
    have hq : ∀ t : ℝ, -(t ^ 3) = MvPolynomial.eval (fun _ : Fin 1 ↦ t) q :=
      fun t ↦ hP (fun _ : Fin 1 ↦ t) 0
    have hzero : MvPolynomial.eval (fun _ : Fin 1 ↦ (2 : ℝ)) q -
        3 * MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : ℝ)) q +
        3 * MvPolynomial.eval (fun _ : Fin 1 ↦ (0 : ℝ)) q -
        MvPolynomial.eval (fun _ : Fin 1 ↦ (-1 : ℝ)) q = 0 := by
      conv_lhs => rw [q.as_sum]
      simp only [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rcases finsupp_sum_le_two_cases ((MvPolynomial.le_totalDegree hs).trans (hdeg 0)) with
        rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
      · simp only [MvPolynomial.monomial_zero', MvPolynomial.eval_C]; ring
      · simp only [eval_monomial_single_one]; ring
      · simp only [eval_monomial_single_add_single]; ring
    rw [← hq 2, ← hq 1, ← hq 0, ← hq (-1)] at hzero; norm_num at hzero
  let iL : Fin 1 → Fin 1 ⊕ Fin 1 := fun _ ↦ Sum.inl 0
  let iR : Fin 1 → Fin 1 ⊕ Fin 1 := fun _ ↦ Sum.inr 0
  let proj₀ : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hw : ∀ y : Fin 1 → ℝ, HasFDerivAt w (ContinuousLinearMap.pi fun _ ↦ (2 * y 0) • proj₀) y :=
    fun y ↦ hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      have hmul := (proj₀.hasFDerivAt (x := y)).fun_mul (proj₀.hasFDerivAt (x := y))
      refine (hmul.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ sq (z 0))).congr_fderiv ?_
      ext v; change y 0 * v 0 + y 0 * v 0 = (2 * y 0) * v 0; ring
  have hdiff : IsDiffQuadratization f w :=
    IsDiffQuadratization.of_hasFDerivAt hw
      (((isPolyVectorMapOfDegreeLE_coord_comp iL).mul_of_le_one
        (isPolyVectorMapOfDegreeLE_coord_comp iR)).neg)
      (((isPolyVectorMapOfDegreeLE_coord_comp iR).mul_of_le_one
        (isPolyVectorMapOfDegreeLE_coord_comp iR)).smul (-2))
      (fun y ↦ by ext i; fin_cases i; change -(y 0 ^ 3) = -(y 0 * y 0 ^ 2); ring)
      (fun y ↦ by
        ext i; fin_cases i; change (2 * y 0) * -(y 0 ^ 3) = -2 * (y 0 ^ 2 * y 0 ^ 2); ring)
  exact ⟨hnot, hdiff, hdiff.isTrajectoryQuadratization⟩

/-- Quadratic operator `B` on `Fin 2` generating `ẏ₀ = y₀ * y₁`, `ẏ₁ = -(y₀²)`. -/
def kahanDriftQuadOp : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun i jk ↦
    if i = 0 ∧ jk = (0, 1) then 1 else if i = 1 ∧ jk = (0, 0) then -1 else 0

/-- Definitional expansion of `PaperLib.Dynamics.kahanDriftQuadOp`. -/
theorem kahanDriftQuadOp_def : kahanDriftQuadOp = Matrix.of fun i jk ↦
    if i = 0 ∧ jk = (0, 1) then 1 else if i = 1 ∧ jk = (0, 0) then -1 else 0 := by rfl

/-- Evaluating `PaperLib.ReducedOrder.lqEval 0 kahanDriftQuadOp y` produces
`![y 0 * y 1, -(y 0 ^ 2)]`. -/
theorem lqEval_zero_kahanDriftQuadOp (y : Fin 2 → ℝ) :
    PaperLib.ReducedOrder.lqEval 0 kahanDriftQuadOp y = ![y 0 * y 1, -(y 0 ^ 2)] := by
  ext i; fin_cases i <;>
    simp [PaperLib.ReducedOrder.lqEval_def, kahanDriftQuadOp_def, mulVec, dotProduct, sq]

/-- Infinitesimal conservation of `quadFunctional 1 0 0 y = (1 / 2) * (y₀² + y₁²)` by
`PaperLib.ReducedOrder.lqEval 0 kahanDriftQuadOp`. -/
theorem dotProduct_kahanDriftQuadOp_eq_zero (y : Fin 2 → ℝ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y + 0) ⬝ᵥ
      PaperLib.ReducedOrder.lqEval 0 kahanDriftQuadOp y = 0 := by
  rw [add_zero, one_mulVec, lqEval_zero_kahanDriftQuadOp]
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Determinant of Kahan's system matrix at `y₀ = ![1, 0]` and `h = 1` for `kahanDriftQuadOp`
equals `3 / 2`. -/
theorem det_kahanMatrix_kahanDriftQuadOp :
    ((PaperLib.QuadraticVectorField.ofLq 0 kahanDriftQuadOp).kahanMatrix 1
      (![1, 0] : Fin 2 → ℝ)).det = 3 / 2 := by
  rw [PaperLib.QuadraticVectorField.ofLq_kahanMatrix 0 kahanDriftQuadOp two_ne_zero 1
      (![1, 0] : Fin 2 → ℝ), Matrix.det_fin_two]
  simp [kahanDriftQuadOp_def, Fin.sum_univ_two]; norm_num

/-- Kahan's system matrix at `y₀ = ![1, 0]` and `h = 1` for `kahanDriftQuadOp` has unit
determinant (`det = 3 / 2 ≠ 0`). -/
theorem isUnit_det_kahanMatrix_kahanDriftQuadOp :
    IsUnit
      ((PaperLib.QuadraticVectorField.ofLq 0 kahanDriftQuadOp).kahanMatrix 1
        (![1, 0] : Fin 2 → ℝ)).det := by
  rw [det_kahanMatrix_kahanDriftQuadOp]; exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- From `y₀ = ![1, 0]` at `h = 1`, Kahan's method has unique next state `y₁ = ![2 / 3, -2 / 3]`. -/
theorem isKahanStep_kahanDriftQuadOp_iff (y : Fin 2 → ℝ) :
    (PaperLib.QuadraticVectorField.ofLq 0 kahanDriftQuadOp).IsKahanStep 1
        (![1, 0] : Fin 2 → ℝ) y ↔
      y = ![(2 / 3 : ℝ), -(2 / 3 : ℝ)] := by
  rw [PaperLib.QuadraticVectorField.isKahanStep_ofLq_iff_kahanMatrix_mulVec 0 kahanDriftQuadOp
      two_ne_zero,
    PaperLib.QuadraticVectorField.ofLq_kahanMatrix 0 kahanDriftQuadOp two_ne_zero]
  refine ⟨fun H ↦ ?_, ?_⟩
  · have h0 := congrFun H 0; have h1 := congrFun H 1
    simp [kahanDriftQuadOp_def, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    norm_num at h0 h1; ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; linarith
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
  · rintro rfl; ext i; fin_cases i <;>
      (simp [kahanDriftQuadOp_def, mulVec, dotProduct, Fin.sum_univ_two]; norm_num)

/-- **Quadratic-energy drift sharpness of Kahan's method vs. exact conservation of implicit
midpoint**: on `Fin 2`, `PaperLib.ReducedOrder.lqEval 0 kahanDriftQuadOp` conserves
`quadFunctional 1 0 0` along every `PaperLib.ButcherTableau.IsStep implicitMidpointTableau`,
whereas `(PaperLib.QuadraticVectorField.ofLq 0 kahanDriftQuadOp).IsKahanStep` from `![1, 0]` at
`h = 1` is uniquely solvable (`det = 3 / 2`) and drifts from `1 / 2` to `4 / 9`. -/
theorem kahan_quadFunctional_drift_witness_fin_two :
    (∀ (h : ℝ) (z₀ z₁ : Fin 2 → ℝ),
      PaperLib.ButcherTableau.IsStep implicitMidpointTableau
          (PaperLib.ReducedOrder.lqEval 0 kahanDriftQuadOp) h z₀ z₁ →
        quadFunctional 1 0 0 z₁ = quadFunctional 1 0 0 z₀) ∧
    IsUnit
      ((PaperLib.QuadraticVectorField.ofLq 0 kahanDriftQuadOp).kahanMatrix 1
        (![1, 0] : Fin 2 → ℝ)).det ∧
    (∀ y : Fin 2 → ℝ,
      (PaperLib.QuadraticVectorField.ofLq 0 kahanDriftQuadOp).IsKahanStep 1
          (![1, 0] : Fin 2 → ℝ) y ↔
        y = ![(2 / 3 : ℝ), -(2 / 3 : ℝ)]) ∧
    quadFunctional 1 0 0 (![1, 0] : Fin 2 → ℝ) = 1 / 2 ∧
    quadFunctional 1 0 0 (![(2 / 3 : ℝ), -(2 / 3 : ℝ)] : Fin 2 → ℝ) = 4 / 9 ∧
    quadFunctional 1 0 0 (![(2 / 3 : ℝ), -(2 / 3 : ℝ)] : Fin 2 → ℝ) ≠
      quadFunctional 1 0 0 (![1, 0] : Fin 2 → ℝ) := by
  refine ⟨fun h z₀ z₁ hstep ↦
      PaperLib.ButcherTableau.quadFunctional_eq_of_isStep_implicitMidpointTableau Matrix.isSymm_one
        0 dotProduct_kahanDriftQuadOp_eq_zero hstep,
    isUnit_det_kahanMatrix_kahanDriftQuadOp, isKahanStep_kahanDriftQuadOp_iff,
    by simp [dotProduct, Fin.sum_univ_two],
    by simp [dotProduct, Fin.sum_univ_two]; norm_num,
    by simp [dotProduct, Fin.sum_univ_two]; norm_num⟩

end Witnesses
end PaperLib.Dynamics
