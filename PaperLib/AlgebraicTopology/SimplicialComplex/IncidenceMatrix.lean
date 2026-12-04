module

public import Mathlib.Analysis.Matrix.PosDef
public import PaperLib.Geometry.DiscreteDifferential.DiscreteExterior.CochainOperators

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.ZMod.Basic

/-!
# Simplicial Incidence Matrices, Hodge–Laplacian Matrices, and Parity Obstructions

This module develops the matrix-algebraic theory of signed simplicial incidence matrices
`incidenceMatrix K R k` (denoted `B_k` in degree `k`, mapping `(k + 1)`-cochains to `k`-cochains
with transpose `(B_k)ᵀ` representing `d_k`) and combinatorial Hodge–Laplacian matrices
`hodgeLaplacianMatrix K R k` on finite abstract simplicial complexes
`K : AbstractSimplicialComplex ι` under standard Lean axioms.

## Main definitions

- `PaperLib.AbstractSimplicialComplex.hodgeLaplacianMatrix`,
  `PaperLib.AbstractSimplicialComplex.hodgeLaplacianMatrix_def`,
  `PaperLib.AbstractSimplicialComplex.hodgeLaplacianMatrix_zero`,
  `PaperLib.AbstractSimplicialComplex.hodgeLaplacianMatrix_succ`,
  `PaperLib.AbstractSimplicialComplex.hodgeLaplacianMatrix_zero_apply`,
  `PaperLib.AbstractSimplicialComplex.hodgeLaplacianMatrix_succ_apply`: combinatorial
  Hodge–Laplacian matrices `L_0 = B_0 * B_0ᵀ` and `L_{m + 1} = B_mᵀ * B_m + B_{m + 1} * B_{m + 1}ᵀ`
  over a commutative ring `R`.

## Main results

- `PaperLib.AbstractSimplicialComplex.incidenceMatrix_mul_succ`,
  `PaperLib.AbstractSimplicialComplex.transpose_incidenceMatrix_mul_succ`: boundary–boundary matrix
  identities `B_k * B_{k + 1} = 0` and `B_{k + 1}ᵀ * B_kᵀ = 0` over any commutative ring `R`.
- `PaperLib.AbstractSimplicialComplex.hodgeLaplacianMatrix_zero_eq_zero_of_isEmpty`,
  `PaperLib.AbstractSimplicialComplex.hodgeLaplacianMatrix_eq_down_of_isEmpty`,
  `PaperLib.AbstractSimplicialComplex.hodgeLaplacianMatrix_down_mul_up`,
  `PaperLib.AbstractSimplicialComplex.hodgeLaplacianMatrix_up_mul_down`,
  `PaperLib.AbstractSimplicialComplex.hodgeLaplacianMatrix_mulVec_eq_unit_decHodgeLaplacian`:
  top-degree collapse, block orthogonality of down- and up-Laplacian summands, and compatibility
  with unit-weight `HodgeVolumes.decHodgeLaplacian`.
- `PaperLib.AbstractSimplicialComplex.isHermitian_hodgeLaplacianMatrix`,
  `PaperLib.AbstractSimplicialComplex.isSymm_hodgeLaplacianMatrix`,
  `PaperLib.AbstractSimplicialComplex.posSemidef_hodgeLaplacianMatrix`,
  `PaperLib.AbstractSimplicialComplex.eigenvalues_hodgeLaplacianMatrix_nonneg`,
  `PaperLib.AbstractSimplicialComplex.dotProduct_hodgeLaplacianMatrix_zero_mulVec`,
  `PaperLib.AbstractSimplicialComplex.dotProduct_hodgeLaplacianMatrix_succ_mulVec`,
  `PaperLib.AbstractSimplicialComplex.dotProduct_hodgeLaplacianMatrix_mulVec`,
  `PaperLib.AbstractSimplicialComplex.dotProduct_hodgeLaplacianMatrix_mulVec_eq_sum_sq`,
  `PaperLib.AbstractSimplicialComplex.hodgeLaplacianMatrix_zero_mulVec_eq_zero_iff`,
  `PaperLib.AbstractSimplicialComplex.hodgeLaplacianMatrix_succ_mulVec_eq_zero_iff`,
  `PaperLib.AbstractSimplicialComplex.hodgeLaplacianMatrix_mulVec_eq_zero_iff`: Hermitian symmetry,
  positive semidefiniteness, eigenvalue nonnegativity, Dirichlet quadratic form, and kernel
  characterization over `ℝ`.
- `PaperLib.AbstractSimplicialComplex.transpose_incidenceMatrix_zero_mulVec_const`,
  `PaperLib.AbstractSimplicialComplex.hodgeLaplacianMatrix_zero_mulVec_const`: constant `0`-cochain
  kernel identities.
- `PaperLib.AbstractSimplicialComplex.transpose_incidenceMatrix_mulVec_sign_ne_zero_of_odd`,
  `PaperLib.AbstractSimplicialComplex.hodgeLaplacianMatrix_mulVec_sign_ne_zero_of_odd`: parity
  obstruction showing that in odd dimension `k`, no `±1`-valued `k`-cochain lies in `ker (B_kᵀ)`
  or `ker (L_k)` whenever a `(k + 1)`-cell exists, together with concrete `Fin 4` tetrahedron and
  hollow `2`-skeleton sharpness witnesses.

## References

* B. Eckmann, *Harmonische Funktionen und Randwertaufgaben in einem Komplex*, Commentarii
  Mathematici Helvetici 17 (1944), 240–255, doi:10.1007/bf02566245.
* D. Horak and J. Jost, *Spectra of combinatorial Laplace operators on simplicial complexes*,
  Advances in Mathematics 244 (2013), 303–336, doi:10.1016/j.aim.2013.05.007.
* O. Parzanchevski and R. Rosenthal, *Simplicial complexes: Spectrum, homology and random walks*,
  Random Structures and Algorithms 50 (2017), 225–261, doi:10.1002/rsa.20657.
* L.-H. Lim, *Hodge Laplacians on Graphs*, SIAM Review 62 (2020), 685–715, doi:10.1137/18m1223101.
-/

public section

open scoped Matrix
open _root_.AbstractSimplicialComplex

namespace PaperLib.AbstractSimplicialComplex

/-! ### 1. Boundary–boundary matrix identities and Hodge–Laplacian matrices -/

section IncidenceAndHodgeMatrix

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (K : AbstractSimplicialComplex ι)

/-- Boundary–boundary matrix identity `B_k * B_{k + 1} = 0` for signed simplicial incidence
matrices over any commutative ring `R`. -/
theorem incidenceMatrix_mul_succ (R : Type*) [CommRing R] (k : ℕ) :
    incidenceMatrix K R k * incidenceMatrix K R (k + 1) = 0 := by
  classical
  ext τ ρ
  have hcomp :=
    DFunLike.congr_fun (extDerivTranspose_comp_extDerivTranspose K R k) (Pi.single ρ (1 : R))
  have hτ := congrFun hcomp τ
  rw [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply,
    extDerivTranspose_eq_mulVec K R (k + 1), extDerivTranspose_eq_mulVec K R k,
    Matrix.mulVec_mulVec, Matrix.mulVec_single] at hτ
  simpa using hτ

/-- Transpose boundary–boundary matrix identity `B_{k + 1}ᵀ * B_kᵀ = 0` over any commutative
ring `R`. -/
theorem transpose_incidenceMatrix_mul_succ (R : Type*) [CommRing R] (k : ℕ) :
    (incidenceMatrix K R (k + 1))ᵀ * (incidenceMatrix K R k)ᵀ = 0 := by
  rw [← Matrix.transpose_mul, incidenceMatrix_mul_succ K R k, Matrix.transpose_zero]

/-- Combinatorial simplicial Hodge–Laplacian matrix `L_k` on `k`-cells over a commutative ring
`R`, defined by `B_0 * B_0ᵀ` for `k = 0` and `B_mᵀ * B_m + B_{m + 1} * B_{m + 1}ᵀ` for
`k = m + 1`. -/
noncomputable def hodgeLaplacianMatrix (R : Type*) [CommRing R] :
    (k : ℕ) → Matrix (K.RealizationCell k) (K.RealizationCell k) R
  | 0 => incidenceMatrix K R 0 * (incidenceMatrix K R 0)ᵀ
  | m + 1 =>
      (incidenceMatrix K R m)ᵀ * incidenceMatrix K R m +
        incidenceMatrix K R (m + 1) * (incidenceMatrix K R (m + 1))ᵀ

/-- Definitional equation for `PaperLib.AbstractSimplicialComplex.hodgeLaplacianMatrix`. -/
theorem hodgeLaplacianMatrix_def (R : Type*) [CommRing R] (k : ℕ) :
    hodgeLaplacianMatrix K R k =
      match k with
      | 0 => incidenceMatrix K R 0 * (incidenceMatrix K R 0)ᵀ
      | m + 1 =>
          (incidenceMatrix K R m)ᵀ * incidenceMatrix K R m +
            incidenceMatrix K R (m + 1) * (incidenceMatrix K R (m + 1))ᵀ := by rfl

/-- Degree-`0` formula `L_0 = B_0 * B_0ᵀ`. -/
@[simp, grind =]
theorem hodgeLaplacianMatrix_zero (R : Type*) [CommRing R] :
    hodgeLaplacianMatrix K R 0 = incidenceMatrix K R 0 * (incidenceMatrix K R 0)ᵀ := by rfl

/-- Positive-degree formula `L_{m + 1} = B_mᵀ * B_m + B_{m + 1} * B_{m + 1}ᵀ`. -/
@[simp, grind =]
theorem hodgeLaplacianMatrix_succ (R : Type*) [CommRing R] (m : ℕ) :
    hodgeLaplacianMatrix K R (m + 1) =
      (incidenceMatrix K R m)ᵀ * incidenceMatrix K R m +
        incidenceMatrix K R (m + 1) * (incidenceMatrix K R (m + 1))ᵀ := by rfl

/-- Entrywise formula for `hodgeLaplacianMatrix K R 0` at `0`-cells `τ, σ`. -/
theorem hodgeLaplacianMatrix_zero_apply (R : Type*) [CommRing R]
    (τ σ : K.RealizationCell 0) :
    hodgeLaplacianMatrix K R 0 τ σ =
      ∑ e : K.RealizationCell 1, incidenceMatrix K R 0 τ e * incidenceMatrix K R 0 σ e := by
  rw [hodgeLaplacianMatrix_zero, Matrix.mul_apply]
  simp [Matrix.transpose_apply]

/-- Entrywise formula for `hodgeLaplacianMatrix K R (m + 1)` at `(m + 1)`-cells `τ, σ`. -/
theorem hodgeLaplacianMatrix_succ_apply (R : Type*) [CommRing R] (m : ℕ)
    (τ σ : K.RealizationCell (m + 1)) :
    hodgeLaplacianMatrix K R (m + 1) τ σ =
      (∑ ρ : K.RealizationCell m, incidenceMatrix K R m ρ τ * incidenceMatrix K R m ρ σ) +
        ∑ κ : K.RealizationCell (m + 2),
          incidenceMatrix K R (m + 1) τ κ * incidenceMatrix K R (m + 1) σ κ := by
  rw [hodgeLaplacianMatrix_succ, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp [Matrix.transpose_apply]

/-- When `K` has no `1`-cells, `L_0 = 0`. -/
theorem hodgeLaplacianMatrix_zero_eq_zero_of_isEmpty (R : Type*) [CommRing R]
    [IsEmpty (K.RealizationCell 1)] :
    hodgeLaplacianMatrix K R 0 = 0 := by
  ext τ σ
  rw [hodgeLaplacianMatrix_zero_apply K R τ σ, Finset.univ_eq_empty, Finset.sum_empty,
    Matrix.zero_apply]

/-- When `K` has no `(k + 2)`-cells, the `(k + 1)`-st Hodge–Laplacian reduces to the down-Laplacian
`B_kᵀ * B_k`. -/
theorem hodgeLaplacianMatrix_eq_down_of_isEmpty (R : Type*) [CommRing R] (k : ℕ)
    [IsEmpty (K.RealizationCell (k + 2))] :
    hodgeLaplacianMatrix K R (k + 1) = (incidenceMatrix K R k)ᵀ * incidenceMatrix K R k := by
  have hup : incidenceMatrix K R (k + 1) * (incidenceMatrix K R (k + 1))ᵀ = 0 := by
    ext τ σ
    rw [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty, Matrix.zero_apply]
  rw [hodgeLaplacianMatrix_succ, hup, add_zero]

/-- Mutual orthogonality of the down- and up-Laplacian blocks:
`(B_mᵀ * B_m) * (B_{m + 1} * B_{m + 1}ᵀ) = 0`. -/
theorem hodgeLaplacianMatrix_down_mul_up (R : Type*) [CommRing R] (m : ℕ) :
    ((incidenceMatrix K R m)ᵀ * incidenceMatrix K R m) *
        (incidenceMatrix K R (m + 1) * (incidenceMatrix K R (m + 1))ᵀ) = 0 := by
  calc
    ((incidenceMatrix K R m)ᵀ * incidenceMatrix K R m) *
        (incidenceMatrix K R (m + 1) * (incidenceMatrix K R (m + 1))ᵀ)
        = (incidenceMatrix K R m)ᵀ *
            ((incidenceMatrix K R m * incidenceMatrix K R (m + 1)) *
              (incidenceMatrix K R (m + 1))ᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by
          rw [incidenceMatrix_mul_succ K R m, Matrix.zero_mul, Matrix.mul_zero]

/-- Mutual orthogonality of the up- and down-Laplacian blocks:
`(B_{m + 1} * B_{m + 1}ᵀ) * (B_mᵀ * B_m) = 0`. -/
theorem hodgeLaplacianMatrix_up_mul_down (R : Type*) [CommRing R] (m : ℕ) :
    (incidenceMatrix K R (m + 1) * (incidenceMatrix K R (m + 1))ᵀ) *
        ((incidenceMatrix K R m)ᵀ * incidenceMatrix K R m) = 0 := by
  calc
    (incidenceMatrix K R (m + 1) * (incidenceMatrix K R (m + 1))ᵀ) *
        ((incidenceMatrix K R m)ᵀ * incidenceMatrix K R m)
        = incidenceMatrix K R (m + 1) *
            (((incidenceMatrix K R (m + 1))ᵀ * (incidenceMatrix K R m)ᵀ) *
              incidenceMatrix K R m) := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by
          rw [transpose_incidenceMatrix_mul_succ K R m, Matrix.zero_mul, Matrix.mul_zero]

private theorem codiff_unit_eq_extDerivTranspose (m : ℕ) (ω : SimplicialCochain K ℝ (m + 1)) :
    (HodgeVolumes.unit K).codiff m ω = extDerivTranspose K ℝ m ω := by
  ext τ
  simp [HodgeVolumes.codiff_apply, HodgeVolumes.hodgeRatio_apply]

/-- Multiplication by `hodgeLaplacianMatrix K ℝ k` coincides with the unit-volume DEC
Hodge–de Rham Laplacian `(HodgeVolumes.unit K).decHodgeLaplacian k`. -/
theorem hodgeLaplacianMatrix_mulVec_eq_unit_decHodgeLaplacian (k : ℕ)
    (ω : SimplicialCochain K ℝ k) :
    hodgeLaplacianMatrix K ℝ k *ᵥ ω = (HodgeVolumes.unit K).decHodgeLaplacian k ω := by
  cases k with
  | zero =>
    rw [hodgeLaplacianMatrix_zero, ← Matrix.mulVec_mulVec, ← extDeriv_eq_transpose_mulVec K ℝ 0 ω,
      ← extDerivTranspose_eq_mulVec K ℝ 0, HodgeVolumes.decHodgeLaplacian_zero,
      LinearMap.comp_apply, codiff_unit_eq_extDerivTranspose K 0]
  | succ m =>
    rw [hodgeLaplacianMatrix_succ, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← extDerivTranspose_eq_mulVec K ℝ m ω,
      ← extDeriv_eq_transpose_mulVec K ℝ m, ← extDeriv_eq_transpose_mulVec K ℝ (m + 1) ω,
      ← extDerivTranspose_eq_mulVec K ℝ (m + 1), HodgeVolumes.decHodgeLaplacian_succ,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      codiff_unit_eq_extDerivTranspose K m, codiff_unit_eq_extDerivTranspose K (m + 1)]
    exact add_comm _ _

end IncidenceAndHodgeMatrix

/-! ### 2. Real Hermitian symmetry, positive semidefiniteness, and kernel characterization -/

section RealSpectralAndKernel

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (K : AbstractSimplicialComplex ι)

/-- Over `ℝ`, every combinatorial Hodge–Laplacian matrix `hodgeLaplacianMatrix K ℝ k` is
Hermitian. -/
theorem isHermitian_hodgeLaplacianMatrix (k : ℕ) :
    (hodgeLaplacianMatrix K ℝ k).IsHermitian := by
  cases k with
  | zero =>
    rw [hodgeLaplacianMatrix_zero, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.isHermitian_mul_conjTranspose_self _
  | succ m =>
    rw [hodgeLaplacianMatrix_succ, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.isHermitian_conjTranspose_mul_self _).add
      (Matrix.isHermitian_mul_conjTranspose_self _)

/-- Over `ℝ`, every combinatorial Hodge–Laplacian matrix `hodgeLaplacianMatrix K ℝ k` is
symmetric. -/
theorem isSymm_hodgeLaplacianMatrix (k : ℕ) : (hodgeLaplacianMatrix K ℝ k).IsSymm :=
  (isHermitian_hodgeLaplacianMatrix K k).isSymm

/-- Over `ℝ`, every combinatorial Hodge–Laplacian matrix `hodgeLaplacianMatrix K ℝ k` is positive
semidefinite. -/
theorem posSemidef_hodgeLaplacianMatrix (k : ℕ) :
    (hodgeLaplacianMatrix K ℝ k).PosSemidef := by
  cases k with
  | zero =>
    rw [hodgeLaplacianMatrix_zero, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  | succ m =>
    rw [hodgeLaplacianMatrix_succ, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).add
      (Matrix.posSemidef_self_mul_conjTranspose _)

/-- Every eigenvalue of `hodgeLaplacianMatrix K ℝ k` is nonnegative. -/
theorem eigenvalues_hodgeLaplacianMatrix_nonneg [DecidableEq ι] (k : ℕ)
    (i : K.RealizationCell k) :
    0 ≤ (isHermitian_hodgeLaplacianMatrix K k).eigenvalues i :=
  (posSemidef_hodgeLaplacianMatrix K k).eigenvalues_nonneg i

/-- Degree-`0` quadratic form identity `v ⬝ᵥ (L_0 *ᵥ v) = ‖B_0ᵀ *ᵥ v‖₂²`. -/
theorem dotProduct_hodgeLaplacianMatrix_zero_mulVec (v : K.RealizationCell 0 → ℝ) :
    v ⬝ᵥ (hodgeLaplacianMatrix K ℝ 0 *ᵥ v) =
      ((incidenceMatrix K ℝ 0)ᵀ *ᵥ v) ⬝ᵥ ((incidenceMatrix K ℝ 0)ᵀ *ᵥ v) := by
  rw [hodgeLaplacianMatrix_zero, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

/-- Positive-degree quadratic form identity
`v ⬝ᵥ (L_{m + 1} *ᵥ v) = ‖B_m *ᵥ v‖₂² + ‖B_{m + 1}ᵀ *ᵥ v‖₂²`. -/
theorem dotProduct_hodgeLaplacianMatrix_succ_mulVec (m : ℕ)
    (v : K.RealizationCell (m + 1) → ℝ) :
    v ⬝ᵥ (hodgeLaplacianMatrix K ℝ (m + 1) *ᵥ v) =
      (incidenceMatrix K ℝ m *ᵥ v) ⬝ᵥ (incidenceMatrix K ℝ m *ᵥ v) +
        ((incidenceMatrix K ℝ (m + 1))ᵀ *ᵥ v) ⬝ᵥ ((incidenceMatrix K ℝ (m + 1))ᵀ *ᵥ v) := by
  have h1 : v ⬝ᵥ (((incidenceMatrix K ℝ m)ᵀ * incidenceMatrix K ℝ m) *ᵥ v) =
      (incidenceMatrix K ℝ m *ᵥ v) ⬝ᵥ (incidenceMatrix K ℝ m *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h2 : v ⬝ᵥ ((incidenceMatrix K ℝ (m + 1) * (incidenceMatrix K ℝ (m + 1))ᵀ) *ᵥ v) =
      ((incidenceMatrix K ℝ (m + 1))ᵀ *ᵥ v) ⬝ᵥ ((incidenceMatrix K ℝ (m + 1))ᵀ *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hodgeLaplacianMatrix_succ, Matrix.add_mulVec, dotProduct_add, h1, h2]

/-- Unified quadratic form identity for `hodgeLaplacianMatrix K ℝ k` in every degree `k`. -/
theorem dotProduct_hodgeLaplacianMatrix_mulVec (k : ℕ) (v : K.RealizationCell k → ℝ) :
    v ⬝ᵥ (hodgeLaplacianMatrix K ℝ k *ᵥ v) =
      (match k, v with
        | 0, _ => 0
        | m + 1, v => (incidenceMatrix K ℝ m *ᵥ v) ⬝ᵥ (incidenceMatrix K ℝ m *ᵥ v)) +
        ((incidenceMatrix K ℝ k)ᵀ *ᵥ v) ⬝ᵥ ((incidenceMatrix K ℝ k)ᵀ *ᵥ v) := by
  cases k with
  | zero =>
    simpa only [zero_add] using dotProduct_hodgeLaplacianMatrix_zero_mulVec K v
  | succ m =>
    exact dotProduct_hodgeLaplacianMatrix_succ_mulVec K m v

/-- Sum-of-squares form of the quadratic form `v ⬝ᵥ (hodgeLaplacianMatrix K ℝ k *ᵥ v)`. -/
theorem dotProduct_hodgeLaplacianMatrix_mulVec_eq_sum_sq (k : ℕ)
    (v : K.RealizationCell k → ℝ) :
    v ⬝ᵥ (hodgeLaplacianMatrix K ℝ k *ᵥ v) =
      (match k, v with
        | 0, _ => 0
        | m + 1, v =>
            ∑ τ : K.RealizationCell m, ((incidenceMatrix K ℝ m *ᵥ v) τ) ^ 2) +
        ∑ σ : K.RealizationCell (k + 1), (((incidenceMatrix K ℝ k)ᵀ *ᵥ v) σ) ^ 2 := by
  rw [dotProduct_hodgeLaplacianMatrix_mulVec K k v]
  cases k with
  | zero =>
    simp only [zero_add, dotProduct, sq]
  | succ m =>
    simp only [dotProduct, sq]

private theorem real_dotProduct_self_nonneg {n : Type*} [Fintype n] (w : n → ℝ) :
    0 ≤ w ⬝ᵥ w :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Kernel characterization in degree `0`: `L_0 *ᵥ v = 0 ↔ B_0ᵀ *ᵥ v = 0`. -/
theorem hodgeLaplacianMatrix_zero_mulVec_eq_zero_iff (v : K.RealizationCell 0 → ℝ) :
    hodgeLaplacianMatrix K ℝ 0 *ᵥ v = 0 ↔ (incidenceMatrix K ℝ 0)ᵀ *ᵥ v = 0 := by
  have hpsd := (posSemidef_hodgeLaplacianMatrix K 0).dotProduct_mulVec_zero_iff (x := v)
  rw [star_trivial, dotProduct_hodgeLaplacianMatrix_zero_mulVec K v,
    dotProduct_self_eq_zero] at hpsd
  exact hpsd.symm

/-- Kernel characterization in positive degree `m + 1`:
`L_{m + 1} *ᵥ v = 0 ↔ B_m *ᵥ v = 0 ∧ B_{m + 1}ᵀ *ᵥ v = 0`. -/
theorem hodgeLaplacianMatrix_succ_mulVec_eq_zero_iff (m : ℕ)
    (v : K.RealizationCell (m + 1) → ℝ) :
    hodgeLaplacianMatrix K ℝ (m + 1) *ᵥ v = 0 ↔
      incidenceMatrix K ℝ m *ᵥ v = 0 ∧ (incidenceMatrix K ℝ (m + 1))ᵀ *ᵥ v = 0 := by
  have hpsd := (posSemidef_hodgeLaplacianMatrix K (m + 1)).dotProduct_mulVec_zero_iff (x := v)
  rw [star_trivial, dotProduct_hodgeLaplacianMatrix_succ_mulVec K m v,
    add_eq_zero_iff_of_nonneg (real_dotProduct_self_nonneg _) (real_dotProduct_self_nonneg _),
    dotProduct_self_eq_zero, dotProduct_self_eq_zero] at hpsd
  exact hpsd.symm

/-- Unified kernel characterization of `hodgeLaplacianMatrix K ℝ k` in every degree `k`. -/
theorem hodgeLaplacianMatrix_mulVec_eq_zero_iff (k : ℕ) (v : K.RealizationCell k → ℝ) :
    hodgeLaplacianMatrix K ℝ k *ᵥ v = 0 ↔
      (match k, v with
        | 0, _ => True
        | m + 1, v => incidenceMatrix K ℝ m *ᵥ v = 0) ∧
        (incidenceMatrix K ℝ k)ᵀ *ᵥ v = 0 := by
  cases k with
  | zero =>
    simpa only [true_and] using hodgeLaplacianMatrix_zero_mulVec_eq_zero_iff K v
  | succ m =>
    exact hodgeLaplacianMatrix_succ_mulVec_eq_zero_iff K m v

end RealSpectralAndKernel

/-! ### 3. Uniform 0-cochain kernel and odd-dimension sign-vector parity obstruction -/

section ConstantAndParityObstruction

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (K : AbstractSimplicialComplex ι)

/-- Every constant `0`-cochain lies in the kernel of `(incidenceMatrix K R 0)ᵀ`. -/
theorem transpose_incidenceMatrix_zero_mulVec_const (R : Type*) [Ring R] (c : R) :
    (incidenceMatrix K R 0)ᵀ *ᵥ (fun _ : K.RealizationCell 0 ↦ c) = 0 := by
  have heq : (vertexCochainEquiv K R fun _ : ι ↦ c : K.RealizationCell 0 → R) =
      fun _ : K.RealizationCell 0 ↦ c := by
    ext x
    rw [vertexCochainEquiv_apply]
  rw [← extDeriv_eq_transpose_mulVec K R 0, ← heq,
    extDeriv_zero_vertexCochainEquiv_const K R c]

/-- Every constant `0`-cochain lies in the kernel of `hodgeLaplacianMatrix K R 0`. -/
theorem hodgeLaplacianMatrix_zero_mulVec_const (R : Type*) [CommRing R] (c : R) :
    hodgeLaplacianMatrix K R 0 *ᵥ (fun _ : K.RealizationCell 0 ↦ c) = 0 := by
  rw [hodgeLaplacianMatrix_zero, ← Matrix.mulVec_mulVec,
    transpose_incidenceMatrix_zero_mulVec_const K R c, Matrix.mulVec_zero]

/-- Parity obstruction on `B_kᵀ`: if `k` is odd and `σ` is a `(k + 1)`-cell of `K`, then no
`±1`-valued `k`-cochain `v` vanishes at `σ` under `(incidenceMatrix K ℝ k)ᵀ`. -/
theorem transpose_incidenceMatrix_mulVec_sign_ne_zero_of_odd {k : ℕ} (hk : Odd k)
    (σ : K.RealizationCell (k + 1)) {v : K.RealizationCell k → ℝ}
    (hv : ∀ c : K.RealizationCell k, v c = 1 ∨ v c = -1) :
    ((incidenceMatrix K ℝ k)ᵀ *ᵥ v) σ ≠ 0 := by
  rw [← extDeriv_eq_transpose_mulVec K ℝ k v, extDeriv_apply]
  let s : Fin (k + 2) → ℤ := fun j ↦
    (-1 : ℤ) ^ (j : ℕ) * (if v (σ.face j) = 1 then 1 else -1)
  have hcast :
      (∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) • v (σ.face j)) =
        ((∑ j : Fin (k + 2), s j : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [smul_eq_mul, s, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    congr 1
    rcases hv (σ.face j) with h1 | hm1
    · simp [h1]
    · simp [hm1]
  rw [hcast]
  refine Int.cast_ne_zero.mpr ?_
  intro hsum
  have hzmod : ((∑ j : Fin (k + 2), s j : ℤ) : ZMod 2) = 0 := by
    rw [hsum, Int.cast_zero]
  have hterm : ∀ j : Fin (k + 2), (s j : ZMod 2) = 1 := fun j ↦ by
    have hneg : (-1 : ZMod 2) = 1 := by decide
    simp only [s, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, hneg, one_pow,
      one_mul]
    split_ifs <;> simp [hneg]
  have hcard : ((∑ j : Fin (k + 2), s j : ℤ) : ZMod 2) = ((k + 2 : ℕ) : ZMod 2) := by
    rw [Int.cast_sum]
    simp only [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  rw [hcard] at hzmod
  obtain ⟨r, rfl⟩ := hk
  have hodd : (((2 * r + 1 + 2 : ℕ) : ZMod 2)) = 1 := by
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  rw [hodd] at hzmod
  exact one_ne_zero hzmod

/-- Parity obstruction on `L_k`: if `k` is odd and `K` possesses at least one `(k + 1)`-cell, then
no `±1`-valued `k`-cochain lies in the kernel of `hodgeLaplacianMatrix K ℝ k`. -/
theorem hodgeLaplacianMatrix_mulVec_sign_ne_zero_of_odd {k : ℕ} (hk : Odd k)
    (hne : Nonempty (K.RealizationCell (k + 1))) {v : K.RealizationCell k → ℝ}
    (hv : ∀ c : K.RealizationCell k, v c = 1 ∨ v c = -1) :
    hodgeLaplacianMatrix K ℝ k *ᵥ v ≠ 0 := by
  intro hzero
  have hT := (hodgeLaplacianMatrix_mulVec_eq_zero_iff K k v).mp hzero |>.2
  obtain ⟨σ⟩ := hne
  exact transpose_incidenceMatrix_mulVec_sign_ne_zero_of_odd K hk σ hv (congrFun hT σ)

end ConstantAndParityObstruction

/-! ### 4. Concrete non-degenerate witnesses on the `Fin 4` tetrahedron -/

section TetrahedronWitnesses

private def topFinFourTwoCell : (⊤ : AbstractSimplicialComplex (Fin 4)).RealizationCell 2 :=
  ⟨⟨{0, 1, 2}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide)⟩, by decide⟩

private def topFinFourThreeCell : (⊤ : AbstractSimplicialComplex (Fin 4)).RealizationCell 3 :=
  ⟨⟨Finset.univ, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr Finset.univ_nonempty⟩,
    by decide⟩

/-- The full `3`-simplex `⊤ : AbstractSimplicialComplex (Fin 4)` has a nonempty `2`-cell
type. -/
theorem nonempty_realizationCell_two_top_fin_four :
    Nonempty ((⊤ : AbstractSimplicialComplex (Fin 4)).RealizationCell 2) :=
  ⟨topFinFourTwoCell⟩

/-- The full `3`-simplex `⊤ : AbstractSimplicialComplex (Fin 4)` has a nonempty `3`-cell
type. -/
theorem nonempty_realizationCell_three_top_fin_four :
    Nonempty ((⊤ : AbstractSimplicialComplex (Fin 4)).RealizationCell 3) :=
  ⟨topFinFourThreeCell⟩

/-- The full `3`-simplex `⊤ : AbstractSimplicialComplex (Fin 4)` has no `4`-cells. -/
theorem isEmpty_realizationCell_four_top_fin_four :
    IsEmpty ((⊤ : AbstractSimplicialComplex (Fin 4)).RealizationCell 4) :=
  ⟨fun c ↦ by
    have hle := Finset.card_le_card (Finset.subset_univ c.1.1)
    rw [c.2, Finset.card_fin] at hle
    omega⟩

/-- Both `B_0 * B_1 = 0` and `B_1 * B_2 = 0` hold on `⊤ : AbstractSimplicialComplex (Fin 4)`. -/
theorem incidenceMatrix_mul_top_fin_four :
    (incidenceMatrix (⊤ : AbstractSimplicialComplex (Fin 4)) ℝ 0 *
        incidenceMatrix (⊤ : AbstractSimplicialComplex (Fin 4)) ℝ 1 = 0) ∧
      (incidenceMatrix (⊤ : AbstractSimplicialComplex (Fin 4)) ℝ 1 *
        incidenceMatrix (⊤ : AbstractSimplicialComplex (Fin 4)) ℝ 2 = 0) :=
  ⟨incidenceMatrix_mul_succ (⊤ : AbstractSimplicialComplex (Fin 4)) ℝ 0,
    incidenceMatrix_mul_succ (⊤ : AbstractSimplicialComplex (Fin 4)) ℝ 1⟩

/-- Non-degeneracy of the `Fin 4` tetrahedron incidence matrices: `B_0`, `B_1`, and `B_2` are
all nonzero. -/
theorem incidenceMatrix_ne_zero_top_fin_four :
    (incidenceMatrix (⊤ : AbstractSimplicialComplex (Fin 4)) ℝ 0 ≠ 0) ∧
      (incidenceMatrix (⊤ : AbstractSimplicialComplex (Fin 4)) ℝ 1 ≠ 0) ∧
      (incidenceMatrix (⊤ : AbstractSimplicialComplex (Fin 4)) ℝ 2 ≠ 0) := by
  let K : AbstractSimplicialComplex (Fin 4) := ⊤
  let v₀ : K.RealizationCell 0 := RealizationCell.vertex K 0
  let e₀₁ : K.RealizationCell 1 :=
    ⟨⟨{0, 1}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide)⟩, by decide⟩
  have h0 : incidenceMatrix K ℝ 0 ≠ 0 := by
    intro h
    have h01 := congrFun (congrFun h v₀) e₀₁
    rw [incidenceMatrix_apply, Matrix.zero_apply] at h01
    have hsub : v₀.1.1 ⊆ e₀₁.1.1 := by
      dsimp only [v₀, e₀₁]
      rw [RealizationCell.vertex_val]
      decide
    have hne : TauCeti.OrderedSimplicialChain.boundaryCell ℝ e₀₁ v₀ ≠ 0 :=
      (TauCeti.OrderedSimplicialChain.boundaryCell_apply_ne_zero_iff ℝ e₀₁ v₀).mpr hsub
    exact hne h01
  have h1 : incidenceMatrix K ℝ 1 ≠ 0 := by
    intro h
    have h12 := congrFun (congrFun h e₀₁) topFinFourTwoCell
    rw [incidenceMatrix_apply, Matrix.zero_apply] at h12
    have hne : TauCeti.OrderedSimplicialChain.boundaryCell ℝ topFinFourTwoCell e₀₁ ≠ 0 :=
      (TauCeti.OrderedSimplicialChain.boundaryCell_apply_ne_zero_iff ℝ
        topFinFourTwoCell e₀₁).mpr (by decide)
    exact hne h12
  have h2 : incidenceMatrix K ℝ 2 ≠ 0 := by
    intro h
    have h23 := congrFun (congrFun h topFinFourTwoCell) topFinFourThreeCell
    rw [incidenceMatrix_apply, Matrix.zero_apply] at h23
    have hne : TauCeti.OrderedSimplicialChain.boundaryCell ℝ
        topFinFourThreeCell topFinFourTwoCell ≠ 0 :=
      (TauCeti.OrderedSimplicialChain.boundaryCell_apply_ne_zero_iff ℝ
        topFinFourThreeCell topFinFourTwoCell).mpr (Finset.subset_univ _)
    exact hne h23
  exact ⟨h0, h1, h2⟩

/-- The uniform `0`-cochain `fun _ ↦ 1` lies in `ker (L_0)` on
`⊤ : AbstractSimplicialComplex (Fin 4)`. -/
theorem hodgeLaplacianMatrix_zero_mulVec_one_top_fin_four :
    hodgeLaplacianMatrix (⊤ : AbstractSimplicialComplex (Fin 4)) ℝ 0 *ᵥ
        (fun _ : (⊤ : AbstractSimplicialComplex (Fin 4)).RealizationCell 0 ↦ 1) = 0 :=
  hodgeLaplacianMatrix_zero_mulVec_const (⊤ : AbstractSimplicialComplex (Fin 4)) ℝ 1

/-- In degree `k = 1` on `⊤ : AbstractSimplicialComplex (Fin 4)`, no `±1`-valued `1`-cochain
lies in `ker (L_1)`. -/
theorem hodgeLaplacianMatrix_one_mulVec_sign_ne_zero_top_fin_four
    (v : (⊤ : AbstractSimplicialComplex (Fin 4)).RealizationCell 1 → ℝ)
    (hv : ∀ e, v e = 1 ∨ v e = -1) :
    hodgeLaplacianMatrix (⊤ : AbstractSimplicialComplex (Fin 4)) ℝ 1 *ᵥ v ≠ 0 :=
  hodgeLaplacianMatrix_mulVec_sign_ne_zero_of_odd (⊤ : AbstractSimplicialComplex (Fin 4))
    odd_one nonempty_realizationCell_two_top_fin_four hv

private theorem topFinFour_threeCell_face_val
    (σ : (⊤ : AbstractSimplicialComplex (Fin 4)).RealizationCell 3) (j : Fin 4) :
    (σ.face j).1.1 = Finset.univ.erase j := by
  have hσ : σ.1.1 = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [σ.2, Finset.card_fin])
  have hemb : ⇑σ.vertexEmbedding = id := StrictMono.eq_id σ.strictMono_vertexEmbedding
  rw [RealizationCell.face_val, hσ, hemb, id_eq]

/-- Sharpness of the odd-dimension hypothesis in
`transpose_incidenceMatrix_mulVec_sign_ne_zero_of_odd` at even dimension `k = 2`: on
`⊤ : AbstractSimplicialComplex (Fin 4)`, which has a `3`-cell, there exists a balanced
`±1`-valued `2`-cochain `v` with `(B_2ᵀ *ᵥ v) = 0`. -/
theorem exists_sign_transpose_incidenceMatrix_two_mulVec_zero_top_fin_four :
    ∃ v : (⊤ : AbstractSimplicialComplex (Fin 4)).RealizationCell 2 → ℝ,
      (∀ τ, v τ = 1 ∨ v τ = -1) ∧
      (∃ τ₁ τ₂, v τ₁ = 1 ∧ v τ₂ = -1) ∧
      (incidenceMatrix (⊤ : AbstractSimplicialComplex (Fin 4)) ℝ 2)ᵀ *ᵥ v = 0 := by
  classical
  let K : AbstractSimplicialComplex (Fin 4) := ⊤
  let v : K.RealizationCell 2 → ℝ := fun τ ↦
    if ((0 : Fin 4) ∈ τ.1.1 ↔ (1 : Fin 4) ∈ τ.1.1) then 1 else -1
  have hv_sign : ∀ τ, v τ = 1 ∨ v τ = -1 := fun τ ↦ by
    dsimp only [v]
    split_ifs <;> simp
  have hv_bal : ∃ τ₁ τ₂, v τ₁ = 1 ∧ v τ₂ = -1 := by
    refine ⟨topFinFourTwoCell, topFinFourThreeCell.face 0, ?_, ?_⟩
    · have h0 : (0 : Fin 4) ∈ topFinFourTwoCell.1.1 := by decide
      have h1 : (1 : Fin 4) ∈ topFinFourTwoCell.1.1 := by decide
      simp only [v, h0, h1, ite_true]
    · have h0 : (0 : Fin 4) ∉ (topFinFourThreeCell.face 0).1.1 := by
        rw [topFinFour_threeCell_face_val]
        simp
      have h1 : (1 : Fin 4) ∈ (topFinFourThreeCell.face 0).1.1 := by
        rw [topFinFour_threeCell_face_val]
        decide
      simp only [v, h0, h1, false_iff, not_true_eq_false, ite_false]
  have hzero : (incidenceMatrix K ℝ 2)ᵀ *ᵥ v = 0 := by
    rw [← extDeriv_eq_transpose_mulVec K ℝ 2 v]
    ext σ
    rw [extDeriv_apply, Pi.zero_apply, Fin.sum_univ_four]
    have hf0 : v (σ.face 0) = -1 := by
      have ha : (0 : Fin 4) ∉ (σ.face 0).1.1 := by rw [topFinFour_threeCell_face_val]; simp
      have hb : (1 : Fin 4) ∈ (σ.face 0).1.1 := by rw [topFinFour_threeCell_face_val]; decide
      simp only [v, ha, hb, false_iff, not_true_eq_false, ite_false]
    have hf1 : v (σ.face 1) = -1 := by
      have ha : (0 : Fin 4) ∈ (σ.face 1).1.1 := by rw [topFinFour_threeCell_face_val]; decide
      have hb : (1 : Fin 4) ∉ (σ.face 1).1.1 := by rw [topFinFour_threeCell_face_val]; simp
      simp only [v, ha, hb, true_iff, ite_false]
    have hf2 : v (σ.face 2) = 1 := by
      have ha : (0 : Fin 4) ∈ (σ.face 2).1.1 := by rw [topFinFour_threeCell_face_val]; decide
      have hb : (1 : Fin 4) ∈ (σ.face 2).1.1 := by rw [topFinFour_threeCell_face_val]; decide
      simp only [v, ha, hb, ite_true]
    have hf3 : v (σ.face 3) = 1 := by
      have ha : (0 : Fin 4) ∈ (σ.face 3).1.1 := by rw [topFinFour_threeCell_face_val]; decide
      have hb : (1 : Fin 4) ∈ (σ.face 3).1.1 := by rw [topFinFour_threeCell_face_val]; decide
      simp only [v, ha, hb, ite_true]
    have hval3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hval3, smul_eq_mul, hf0, hf1, hf2, hf3]
    norm_num
  exact ⟨v, hv_sign, hv_bal, hzero⟩

private def skeletonCellLift {ι : Type*} (K : AbstractSimplicialComplex ι) {m k : ℕ}
    (c : (K.skeleton m).RealizationCell k) : K.RealizationCell k :=
  ⟨⟨c.1.1, (mem_skeleton.mp c.1.2).1⟩, c.2⟩

private def skeletonCellDrop {ι : Type*} (K : AbstractSimplicialComplex ι) {m k : ℕ}
    (hk : k ≤ m) (c : K.RealizationCell k) : (K.skeleton m).RealizationCell k :=
  ⟨⟨c.1.1, mem_skeleton.mpr ⟨c.1.2, by omega⟩⟩, c.2⟩

private theorem skeletonCellLift_drop {ι : Type*} (K : AbstractSimplicialComplex ι) {m k : ℕ}
    (hk : k ≤ m) (c : K.RealizationCell k) :
    skeletonCellLift K (skeletonCellDrop K hk c) = c := rfl

private theorem skeletonCellDrop_lift {ι : Type*} (K : AbstractSimplicialComplex ι) {m k : ℕ}
    (hk : k ≤ m) (c : (K.skeleton m).RealizationCell k) :
    skeletonCellDrop K hk (skeletonCellLift K c) = c := rfl

private theorem skeletonCellLift_face {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {m k : ℕ}
    (c : (K.skeleton m).RealizationCell (k + 1)) (j : Fin (k + 2)) :
    skeletonCellLift K (c.face j) = (skeletonCellLift K c).face j := by
  refine RealizationCell.ext ?_
  change (c.face j).1.1 = ((skeletonCellLift K c).face j).1.1
  rw [RealizationCell.face_val, RealizationCell.face_val]
  have h1 : ⇑c.vertexEmbedding = ⇑(c.1.1.orderEmbOfFin c.2) :=
    Finset.orderEmbOfFin_unique c.2 c.vertexEmbedding_mem c.strictMono_vertexEmbedding
  have h2 : ⇑(skeletonCellLift K c).vertexEmbedding = ⇑(c.1.1.orderEmbOfFin c.2) :=
    Finset.orderEmbOfFin_unique c.2 (fun i ↦ (skeletonCellLift K c).vertexEmbedding_mem i)
      (skeletonCellLift K c).strictMono_vertexEmbedding
  have hemb : (skeletonCellLift K c).vertexEmbedding j = c.vertexEmbedding j :=
    congrFun (h2.trans h1.symm) j
  have hset : (skeletonCellLift K c).1.1 = c.1.1 := rfl
  rw [hemb, hset]

private theorem incidenceMatrix_skeleton_eq {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {m k : ℕ}
    (τ : (K.skeleton m).RealizationCell k) (σ : (K.skeleton m).RealizationCell (k + 1)) :
    incidenceMatrix (K.skeleton m) ℝ k τ σ =
      incidenceMatrix K ℝ k (skeletonCellLift K τ) (skeletonCellLift K σ) := by
  rw [incidenceMatrix_apply, incidenceMatrix_apply]
  by_cases hsub : τ.1.1 ⊆ σ.1.1
  · obtain ⟨j, hj⟩ := (σ.exists_face_eq_iff_subset τ).mpr hsub
    rw [← hj, skeletonCellLift_face, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face,
      TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
  · have hsub' : ¬ (skeletonCellLift K τ).1.1 ⊆ (skeletonCellLift K σ).1.1 := hsub
    rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℝ σ τ hsub,
      TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℝ
        (skeletonCellLift K σ) (skeletonCellLift K τ) hsub']

/-- Sharpness of the odd-dimension hypothesis in `hodgeLaplacianMatrix_mulVec_sign_ne_zero_of_odd`
at even dimension `k = 2`: on the hollow tetrahedron
`∂Δ³ = (⊤ : AbstractSimplicialComplex (Fin 4)).skeleton 2`, there exists a balanced `±1`-valued
`2`-cochain `v` lying in `ker (L_2)`. -/
theorem exists_sign_hodgeLaplacianMatrix_two_mulVec_zero_skeleton_two_top_fin_four :
    ∃ v : ((⊤ : AbstractSimplicialComplex (Fin 4)).skeleton 2).RealizationCell 2 → ℝ,
      (∀ τ, v τ = 1 ∨ v τ = -1) ∧
      (∃ τ₁ τ₂, v τ₁ = 1 ∧ v τ₂ = -1) ∧
      hodgeLaplacianMatrix ((⊤ : AbstractSimplicialComplex (Fin 4)).skeleton 2) ℝ 2 *ᵥ v = 0 := by
  let K : AbstractSimplicialComplex (Fin 4) := ⊤
  let S : AbstractSimplicialComplex (Fin 4) := K.skeleton 2
  have : IsEmpty (S.RealizationCell 3) :=
    ⟨fun σ ↦ by
      have hcard := (mem_skeleton.mp σ.1.2).2
      have _h4 := σ.2
      omega⟩
  let v : S.RealizationCell 2 → ℝ := fun τ ↦
    incidenceMatrix K ℝ 2 (skeletonCellLift K τ) topFinFourThreeCell
  have hv_sign : ∀ τ, v τ = 1 ∨ v τ = -1 := fun τ ↦ by
    have hsub : (skeletonCellLift K τ).1.1 ⊆ topFinFourThreeCell.1.1 := Finset.subset_univ _
    obtain ⟨j, hj⟩ := (topFinFourThreeCell.exists_face_eq_iff_subset _).mpr hsub
    change incidenceMatrix K ℝ 2 (skeletonCellLift K τ) topFinFourThreeCell = 1 ∨
      incidenceMatrix K ℝ 2 (skeletonCellLift K τ) topFinFourThreeCell = -1
    rw [← hj, incidenceMatrix_apply, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
    exact neg_one_pow_eq_or ℝ (j : ℕ)
  have hv_bal : ∃ τ₁ τ₂, v τ₁ = 1 ∧ v τ₂ = -1 := by
    refine ⟨skeletonCellDrop K (le_refl 2) (topFinFourThreeCell.face 0),
      skeletonCellDrop K (le_refl 2) (topFinFourThreeCell.face 1), ?_, ?_⟩
    · simp only [v, skeletonCellLift_drop, incidenceMatrix_apply,
        TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
      norm_num
    · simp only [v, skeletonCellLift_drop, incidenceMatrix_apply,
        TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
      norm_num
  have hdown : incidenceMatrix S ℝ 1 *ᵥ v = 0 := by
    ext e
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hsum :
        (∑ τ : S.RealizationCell 2, incidenceMatrix S ℝ 1 e τ * v τ) =
          ∑ τ : K.RealizationCell 2,
            incidenceMatrix K ℝ 1 (skeletonCellLift K e) τ *
              incidenceMatrix K ℝ 2 τ topFinFourThreeCell := by
      refine Fintype.sum_equiv
        ⟨skeletonCellLift K, skeletonCellDrop K (le_refl 2),
          skeletonCellDrop_lift K (le_refl 2), skeletonCellLift_drop K (le_refl 2)⟩ _ _ fun τ ↦ ?_
      rw [incidenceMatrix_skeleton_eq]
      rfl
    rw [hsum]
    have hmul := congrFun (congrFun (incidenceMatrix_mul_succ K ℝ 1) (skeletonCellLift K e))
      topFinFourThreeCell
    simpa [Matrix.mul_apply, Matrix.zero_apply] using hmul
  refine ⟨v, hv_sign, hv_bal, ?_⟩
  rw [hodgeLaplacianMatrix_eq_down_of_isEmpty S ℝ 1, ← Matrix.mulVec_mulVec, hdown,
    Matrix.mulVec_zero]

end TetrahedronWitnesses

end PaperLib.AbstractSimplicialComplex
