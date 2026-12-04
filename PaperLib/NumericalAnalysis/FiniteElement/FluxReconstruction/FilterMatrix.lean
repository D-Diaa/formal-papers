module

public import PaperLib.NumericalAnalysis.FiniteVolume.TENO

/-!
# ESFR Broken-Sobolev Filter Matrices, Modified Mass Operators, and Lifting

Reusable mathematical infrastructure for Energy-Stable and Nonlinearly-Stable Flux
Reconstruction (ESFR / NSFR) mass and filter matrices:

1. **Element mass and broken-Sobolev filter matrices**: `elementMassMatrix` and `esfrFilterMatrix`
   defined via quadrature rules `(ξq, wq)` and mapping Jacobians `Jq` on multivariate polynomial
   bases `χ : Fin Np → MvPolynomial (Fin d) ℝ`, using `FiniteVolume.mvPolyMultiPartial`.
2. **Symmetry, positive semidefiniteness, and unconditional invertibility**:
   `elementMassMatrix_isSymm`, `elementMassMatrix_posSemidef`, `elementMassMatrix_posDef`,
   `esfrFilterMatrix_zero` (DG recovery at `c = 0`), `esfrFilterMatrix_smul` (adaptive scaling
   `c = ε • c_+`), `esfrFilterMatrix_isSymm`, `esfrFilterMatrix_posSemidef`,
   `modifiedMassMatrix_posDef` (`Matrix.PosDef (M + K)`), and `isUnit_det_modifiedMassMatrix`.
3. **Constant-mode annihilation (`1̂ K_m = 0`)**: `vecMul_esfrFilterMatrix_one_eq_zero` and
   `esfrFilterMatrix_mulVec_one_eq_zero`, proved unconditionally whenever `1̂` represents the
   constant polynomial `1` in `χ` and every multi-index `α` in the filter set has order
   `1 ≤ ∑ j, α j`.
4. **Modified lifting operator and conservation**: `frLiftingOperator`,
   `vecMul_frLiftingOperator_one` (`1̂ M_m lift = ∑_{f,k} W_{f,k} (n̂_{f,k} · f*_{f,k})`),
   and an explicit non-degenerate 2D tensor-product bilinear (`Q_1`) witness on `[-1, 1]^2`.

## Main declarations

- `PaperLib.NumericalAnalysis.FluxReconstruction.elementMassMatrix`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.esfrFilterMatrix`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.elementMassMatrix_isSymm`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.elementMassMatrix_posSemidef`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.elementMassMatrix_posDef`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.esfrFilterMatrix_zero`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.esfrFilterMatrix_smul`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.esfrFilterMatrix_isSymm`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.esfrFilterMatrix_posSemidef`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.modifiedMassMatrix_posDef`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.isUnit_det_modifiedMassMatrix`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.vecMul_esfrFilterMatrix_one_eq_zero`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.esfrFilterMatrix_mulVec_one_eq_zero`.
- `PaperLib.NumericalAnalysis.FluxReconstruction.frLiftingOperator`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.vecMul_frLiftingOperator_one`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.bilinearRefBasis2D`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.bilinearRefNodes2D`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.bilinearRefMassMatrix2D_posDef`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.vecMul_bilinearFilterMatrix2D_one_eq_zero`.
-/

public section

open NumericalAnalysis
open scoped Matrix

namespace PaperLib.NumericalAnalysis.FluxReconstruction

/-! ### 1. Element Mass Matrix and ESFR Broken-Sobolev Filter Matrix -/

section MassAndFilter

/-- Quadrature-evaluated element mass matrix `(M_m)_{ij} = ∑_q w_q J_q χ_i(ξ_q) χ_j(ξ_q)`
associated with basis functions `χ`, quadrature nodes `ξq`, weights `wq`, and mapping Jacobians
`Jq`. -/
def elementMassMatrix {d Np Nq : ℕ} (χ : Fin Np → MvPolynomial (Fin d) ℝ)
    (ξq : Fin Nq → Fin d → ℝ) (wq Jq : Fin Nq → ℝ) : Matrix (Fin Np) (Fin Np) ℝ :=
  Matrix.of fun i j ↦
    ∑ q : Fin Nq, wq q * Jq q * MvPolynomial.eval (ξq q) (χ i) * MvPolynomial.eval (ξq q) (χ j)

theorem elementMassMatrix_def {d Np Nq : ℕ} (χ : Fin Np → MvPolynomial (Fin d) ℝ)
    (ξq : Fin Nq → Fin d → ℝ) (wq Jq : Fin Nq → ℝ) :
    elementMassMatrix χ ξq wq Jq = Matrix.of fun i j ↦
      ∑ q : Fin Nq,
        wq q * Jq q * MvPolynomial.eval (ξq q) (χ i) * MvPolynomial.eval (ξq q) (χ j) := by
  rfl

@[simp, grind =]
theorem elementMassMatrix_apply {d Np Nq : ℕ} (χ : Fin Np → MvPolynomial (Fin d) ℝ)
    (ξq : Fin Nq → Fin d → ℝ) (wq Jq : Fin Nq → ℝ) (i j : Fin Np) :
    elementMassMatrix χ ξq wq Jq i j =
      ∑ q : Fin Nq,
        wq q * Jq q * MvPolynomial.eval (ξq q) (χ i) * MvPolynomial.eval (ξq q) (χ j) := by
  rfl

/-- ESFR broken-Sobolev filter matrix
`(K_m)_{ij} = ∑_{α ∈ αs} c_α ∑_q w_q J_q (∂^α χ_i)(ξ_q) (∂^α χ_j)(ξ_q)`
with multi-index partial derivatives `FiniteVolume.mvPolyMultiPartial`. -/
noncomputable def esfrFilterMatrix {d Np Nq : ℕ} (χ : Fin Np → MvPolynomial (Fin d) ℝ)
    (αs : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℝ)
    (ξq : Fin Nq → Fin d → ℝ) (wq Jq : Fin Nq → ℝ) : Matrix (Fin Np) (Fin Np) ℝ :=
  Matrix.of fun i j ↦
    ∑ α ∈ αs, c α * ∑ q : Fin Nq, wq q * Jq q *
      MvPolynomial.eval (ξq q) (FiniteVolume.mvPolyMultiPartial α (χ i)) *
      MvPolynomial.eval (ξq q) (FiniteVolume.mvPolyMultiPartial α (χ j))

theorem esfrFilterMatrix_def {d Np Nq : ℕ} (χ : Fin Np → MvPolynomial (Fin d) ℝ)
    (αs : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℝ)
    (ξq : Fin Nq → Fin d → ℝ) (wq Jq : Fin Nq → ℝ) :
    esfrFilterMatrix χ αs c ξq wq Jq = Matrix.of fun i j ↦
      ∑ α ∈ αs, c α * ∑ q : Fin Nq, wq q * Jq q *
        MvPolynomial.eval (ξq q) (FiniteVolume.mvPolyMultiPartial α (χ i)) *
        MvPolynomial.eval (ξq q) (FiniteVolume.mvPolyMultiPartial α (χ j)) := by
  rfl

@[simp, grind =]
theorem esfrFilterMatrix_apply {d Np Nq : ℕ} (χ : Fin Np → MvPolynomial (Fin d) ℝ)
    (αs : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℝ)
    (ξq : Fin Nq → Fin d → ℝ) (wq Jq : Fin Nq → ℝ) (i j : Fin Np) :
    esfrFilterMatrix χ αs c ξq wq Jq i j =
      ∑ α ∈ αs, c α * ∑ q : Fin Nq, wq q * Jq q *
        MvPolynomial.eval (ξq q) (FiniteVolume.mvPolyMultiPartial α (χ i)) *
        MvPolynomial.eval (ξq q) (FiniteVolume.mvPolyMultiPartial α (χ j)) := by
  rfl

/-- Recovery of the unfiltered discontinuous Galerkin scheme when `c = 0`: `K_m(0) = 0`. -/
@[simp, grind =]
theorem esfrFilterMatrix_zero {d Np Nq : ℕ} (χ : Fin Np → MvPolynomial (Fin d) ℝ)
    (αs : Finset (Fin d → ℕ)) (ξq : Fin Nq → Fin d → ℝ) (wq Jq : Fin Nq → ℝ) :
    esfrFilterMatrix χ αs 0 ξq wq Jq = 0 := by
  ext i j
  simp [esfrFilterMatrix_apply]

/-- Homogeneous scaling of the ESFR filter matrix under adaptive sensor modulation `ε • c_+`. -/
theorem esfrFilterMatrix_smul {d Np Nq : ℕ} (χ : Fin Np → MvPolynomial (Fin d) ℝ)
    (αs : Finset (Fin d → ℕ)) (ε : ℝ) (c : (Fin d → ℕ) → ℝ)
    (ξq : Fin Nq → Fin d → ℝ) (wq Jq : Fin Nq → ℝ) :
    esfrFilterMatrix χ αs (ε • c) ξq wq Jq = ε • esfrFilterMatrix χ αs c ξq wq Jq := by
  ext i j
  simp only [esfrFilterMatrix_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by ring

/-- Symmetry of the element mass matrix `elementMassMatrix`. -/
theorem elementMassMatrix_isSymm {d Np Nq : ℕ} (χ : Fin Np → MvPolynomial (Fin d) ℝ)
    (ξq : Fin Nq → Fin d → ℝ) (wq Jq : Fin Nq → ℝ) :
    (elementMassMatrix χ ξq wq Jq).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, elementMassMatrix_apply]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- Symmetry of the ESFR filter matrix `esfrFilterMatrix`. -/
theorem esfrFilterMatrix_isSymm {d Np Nq : ℕ} (χ : Fin Np → MvPolynomial (Fin d) ℝ)
    (αs : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℝ)
    (ξq : Fin Nq → Fin d → ℝ) (wq Jq : Fin Nq → ℝ) :
    (esfrFilterMatrix χ αs c ξq wq Jq).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, esfrFilterMatrix_apply]
  refine Finset.sum_congr rfl fun α _ ↦ congrArg (c α * ·) ?_
  exact Finset.sum_congr rfl fun q _ ↦ by ring

private lemma sum_triple_swap {α β γ M : Type*} [AddCommMonoid M]
    (s1 : Finset α) (s2 : Finset β) (s3 : Finset γ) (f : α → β → γ → M) :
    (∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, f a b c) = ∑ c ∈ s3, ∑ a ∈ s1, ∑ b ∈ s2, f a b c := by
  have h : ∀ a ∈ s1, (∑ b ∈ s2, ∑ c ∈ s3, f a b c) = ∑ c ∈ s3, ∑ b ∈ s2, f a b c :=
    fun a _ ↦ Finset.sum_comm
  rw [Finset.sum_congr rfl h, Finset.sum_comm]

private lemma sum_mul_inner_sum_mul {α β γ : Type*}
    (s2 : Finset β) (s3 : Finset γ) (u : α → ℝ) (A : α → β → γ → ℝ) (w : β → ℝ) (a : α) :
    u a * (∑ b ∈ s2, (∑ c ∈ s3, A a b c) * w b) =
      ∑ b ∈ s2, ∑ c ∈ s3, u a * A a b c * w b := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

private lemma gram_quadratic_eq {Np Nq : ℕ} (ω : Fin Nq → ℝ) (φ : Fin Np → Fin Nq → ℝ)
    (v : Fin Np → ℝ) :
    (∑ i : Fin Np, v i * ∑ j : Fin Np, (∑ q : Fin Nq, ω q * φ i q * φ j q) * v j) =
      ∑ q : Fin Nq, ω q * (∑ i : Fin Np, v i * φ i q) ^ 2 := by
  have h1 : ∀ q : Fin Nq, ω q * (∑ i : Fin Np, v i * φ i q) ^ 2 =
      ∑ i : Fin Np, ∑ j : Fin Np, v i * (ω q * φ i q * φ j q) * v j := fun q ↦ by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  calc
    (∑ i : Fin Np, v i * ∑ j : Fin Np, (∑ q : Fin Nq, ω q * φ i q * φ j q) * v j)
      = ∑ i : Fin Np, ∑ j : Fin Np, ∑ q : Fin Nq, v i * (ω q * φ i q * φ j q) * v j :=
        Finset.sum_congr rfl fun i _ ↦
          sum_mul_inner_sum_mul Finset.univ Finset.univ v (fun i j q ↦ ω q * φ i q * φ j q) v i
    _ = ∑ q : Fin Nq, ∑ i : Fin Np, ∑ j : Fin Np, v i * (ω q * φ i q * φ j q) * v j :=
        sum_triple_swap Finset.univ Finset.univ Finset.univ
          (fun i j q ↦ v i * (ω q * φ i q * φ j q) * v j)
    _ = ∑ q : Fin Nq, ω q * (∑ i : Fin Np, v i * φ i q) ^ 2 :=
        Finset.sum_congr rfl fun q _ ↦ (h1 q).symm

/-- Positive semidefiniteness of `elementMassMatrix` under nonnegative quadrature weights `wq`
and nonnegative mapping Jacobians `Jq`. -/
theorem elementMassMatrix_posSemidef {d Np Nq : ℕ} (χ : Fin Np → MvPolynomial (Fin d) ℝ)
    (ξq : Fin Nq → Fin d → ℝ) {wq Jq : Fin Nq → ℝ}
    (hw : ∀ q, 0 ≤ wq q) (hJ : ∀ q, 0 ≤ Jq q) :
    (elementMassMatrix χ ξq wq Jq).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (elementMassMatrix_isSymm χ ξq wq Jq)) fun v ↦ ?_
  simp only [star_trivial, dotProduct, Matrix.mulVec, elementMassMatrix_apply]
  rw [gram_quadratic_eq (fun q ↦ wq q * Jq q) (fun i q ↦ MvPolynomial.eval (ξq q) (χ i)) v]
  exact Finset.sum_nonneg fun q _ ↦
    mul_nonneg (mul_nonneg (hw q) (hJ q)) (sq_nonneg _)

/-- Positive definiteness of `elementMassMatrix` when quadrature weights `wq` and Jacobians `Jq`
are strictly positive and nodal evaluation `(i, q) ↦ χ_i(ξ_q)` has trivial left kernel. -/
theorem elementMassMatrix_posDef {d Np Nq : ℕ} (χ : Fin Np → MvPolynomial (Fin d) ℝ)
    (ξq : Fin Nq → Fin d → ℝ) {wq Jq : Fin Nq → ℝ}
    (hw : ∀ q, 0 < wq q) (hJ : ∀ q, 0 < Jq q)
    (hinj : ∀ v : Fin Np → ℝ,
      (∀ q : Fin Nq, ∑ i : Fin Np, v i * MvPolynomial.eval (ξq q) (χ i) = 0) → v = 0) :
    (elementMassMatrix χ ξq wq Jq).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (elementMassMatrix_isSymm χ ξq wq Jq)) fun v hv ↦ ?_
  simp only [star_trivial, dotProduct, Matrix.mulVec, elementMassMatrix_apply]
  rw [gram_quadratic_eq (fun q ↦ wq q * Jq q) (fun i q ↦ MvPolynomial.eval (ξq q) (χ i)) v]
  have hex : ∃ q : Fin Nq, ∑ i : Fin Np, v i * MvPolynomial.eval (ξq q) (χ i) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hv (hinj v hnone)
  rcases hex with ⟨q₀, hq₀⟩
  refine Finset.sum_pos' (fun q _ ↦ mul_nonneg (mul_nonneg (hw q).le (hJ q).le) (sq_nonneg _))
    ⟨q₀, Finset.mem_univ q₀, mul_pos (mul_pos (hw q₀) (hJ q₀)) (sq_pos_of_ne_zero hq₀)⟩

/-- Positive semidefiniteness of `esfrFilterMatrix` when quadrature weights `wq`, mapping Jacobians
`Jq`, and filter parameters `c α` (`α ∈ αs`) are nonnegative. -/
theorem esfrFilterMatrix_posSemidef {d Np Nq : ℕ} (χ : Fin Np → MvPolynomial (Fin d) ℝ)
    (αs : Finset (Fin d → ℕ)) {c : (Fin d → ℕ) → ℝ} (hc : ∀ α ∈ αs, 0 ≤ c α)
    (ξq : Fin Nq → Fin d → ℝ) {wq Jq : Fin Nq → ℝ} (hw : ∀ q, 0 ≤ wq q) (hJ : ∀ q, 0 ≤ Jq q) :
    (esfrFilterMatrix χ αs c ξq wq Jq).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (esfrFilterMatrix_isSymm χ αs c ξq wq Jq)) fun v ↦ ?_
  simp only [star_trivial, dotProduct, Matrix.mulVec, esfrFilterMatrix_apply]
  let A : (Fin d → ℕ) → Fin Np → Fin Np → ℝ := fun α i j ↦
    c α * ∑ q : Fin Nq, wq q * Jq q *
      MvPolynomial.eval (ξq q) (FiniteVolume.mvPolyMultiPartial α (χ i)) *
      MvPolynomial.eval (ξq q) (FiniteVolume.mvPolyMultiPartial α (χ j))
  have hinner : ∀ α : Fin d → ℕ,
      (∑ i : Fin Np, v i * ∑ j : Fin Np, A α i j * v j) =
        c α * ∑ q : Fin Nq, wq q * Jq q *
          (∑ i : Fin Np, v i * MvPolynomial.eval (ξq q) (FiniteVolume.mvPolyMultiPartial α (χ i))) ^
            2 := fun α ↦ by
    have hq := gram_quadratic_eq (fun q ↦ wq q * Jq q)
      (fun i q ↦ MvPolynomial.eval (ξq q) (FiniteVolume.mvPolyMultiPartial α (χ i))) v
    rw [← hq]
    have hpull : (∑ i : Fin Np, v i * ∑ j : Fin Np, A α i j * v j) =
        ∑ i : Fin Np, v i * (c α * ∑ j : Fin Np,
          (∑ q : Fin Nq, wq q * Jq q *
            MvPolynomial.eval (ξq q) (FiniteVolume.mvPolyMultiPartial α (χ i)) *
            MvPolynomial.eval (ξq q) (FiniteVolume.mvPolyMultiPartial α (χ j))) * v j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [A]; ring
    rw [hpull, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hswap :
      (∑ i : Fin Np, v i * ∑ j : Fin Np, (∑ α ∈ αs, A α i j) * v j) =
        ∑ α ∈ αs, ∑ i : Fin Np, v i * ∑ j : Fin Np, A α i j * v j := by
    calc
      (∑ i : Fin Np, v i * ∑ j : Fin Np, (∑ α ∈ αs, A α i j) * v j)
        = ∑ i : Fin Np, ∑ j : Fin Np, ∑ α ∈ αs, v i * A α i j * v j :=
          Finset.sum_congr rfl fun i _ ↦
            sum_mul_inner_sum_mul Finset.univ αs v (fun i j α ↦ A α i j) v i
      _ = ∑ α ∈ αs, ∑ i : Fin Np, ∑ j : Fin Np, v i * A α i j * v j :=
          sum_triple_swap Finset.univ Finset.univ αs (fun i j α ↦ v i * A α i j * v j)
      _ = ∑ α ∈ αs, ∑ i : Fin Np, v i * ∑ j : Fin Np, A α i j * v j := by
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  change 0 ≤ ∑ i : Fin Np, v i * ∑ j : Fin Np, (∑ α ∈ αs, A α i j) * v j
  rw [hswap]
  simp_rw [hinner]
  exact Finset.sum_nonneg fun α hα ↦ mul_nonneg (hc α hα)
    (Finset.sum_nonneg fun q _ ↦ mul_nonneg (mul_nonneg (hw q) (hJ q)) (sq_nonneg _))

/-- Positive definiteness of the modified mass matrix `M + K` whenever `M` is positive definite
and `K` is positive semidefinite (in particular for `M_m + K_m(ε • c_+)` with `ε ≥ 0`). -/
theorem modifiedMassMatrix_posDef {Np : ℕ} {M K : Matrix (Fin Np) (Fin Np) ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) : (M + K).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hM.isHermitian.add hK.isHermitian) fun v hv ↦ ?_
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_pos_of_nonneg (hM.dotProduct_mulVec_pos hv) (hK.dotProduct_mulVec_nonneg v)

/-- Unconditional invertibility (`IsUnit (M + K).det`) of the modified mass matrix `M + K` when
`M` is positive definite and `K` is positive semidefinite. -/
theorem isUnit_det_modifiedMassMatrix {Np : ℕ} {M K : Matrix (Fin Np) (Fin Np) ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) : IsUnit (M + K).det :=
  (modifiedMassMatrix_posDef hM hK).det_pos.ne'.isUnit

/-- **Constant-mode annihilation (`1̂ K_m = 0`)**: whenever `oneVec` represents the constant
polynomial `1` in the basis `χ` (`∑ i, oneVec i • χ i = 1`) and every multi-index `α ∈ αs` has
positive order (`1 ≤ ∑ j, α j`), the ESFR filter matrix annihilates `oneVec` on the left. -/
theorem vecMul_esfrFilterMatrix_one_eq_zero {d Np Nq : ℕ} (χ : Fin Np → MvPolynomial (Fin d) ℝ)
    (αs : Finset (Fin d → ℕ)) (hαs : ∀ α ∈ αs, 1 ≤ ∑ j : Fin d, α j)
    (c : (Fin d → ℕ) → ℝ) (ξq : Fin Nq → Fin d → ℝ) (wq Jq : Fin Nq → ℝ)
    (oneVec : Fin Np → ℝ) (hone : ∑ i : Fin Np, oneVec i • χ i = 1) :
    oneVec ᵥ* esfrFilterMatrix χ αs c ξq wq Jq = 0 := by
  ext j
  simp only [Matrix.vecMul, dotProduct, esfrFilterMatrix_apply, Pi.zero_apply]
  have hswap :
      (∑ i : Fin Np, oneVec i * ∑ α ∈ αs, c α * ∑ q : Fin Nq, wq q * Jq q *
          MvPolynomial.eval (ξq q) (FiniteVolume.mvPolyMultiPartial α (χ i)) *
          MvPolynomial.eval (ξq q) (FiniteVolume.mvPolyMultiPartial α (χ j))) =
        ∑ α ∈ αs, c α * ∑ q : Fin Nq, wq q * Jq q *
          MvPolynomial.eval (ξq q)
            (FiniteVolume.mvPolyMultiPartial α (∑ i : Fin Np, oneVec i • χ i)) *
          MvPolynomial.eval (ξq q) (FiniteVolume.mvPolyMultiPartial α (χ j)) := by
    have hterm : ∀ α ∈ αs,
        c α * ∑ q : Fin Nq, wq q * Jq q *
            MvPolynomial.eval (ξq q)
              (FiniteVolume.mvPolyMultiPartial α (∑ i : Fin Np, oneVec i • χ i)) *
            MvPolynomial.eval (ξq q) (FiniteVolume.mvPolyMultiPartial α (χ j)) =
          ∑ i : Fin Np, oneVec i * (c α * ∑ q : Fin Nq, wq q * Jq q *
            MvPolynomial.eval (ξq q) (FiniteVolume.mvPolyMultiPartial α (χ i)) *
            MvPolynomial.eval (ξq q) (FiniteVolume.mvPolyMultiPartial α (χ j))) :=
      fun α _ ↦ by
        rw [FiniteVolume.mvPolyMultiPartial_sum]
        simp_rw [FiniteVolume.mvPolyMultiPartial_smul, MvPolynomial.smul_eq_C_mul, map_sum,
          map_mul, MvPolynomial.eval_C, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [hswap, hone]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  have hzero : FiniteVolume.mvPolyMultiPartial α (1 : MvPolynomial (Fin d) ℝ) = 0 := by
    simpa using FiniteVolume.mvPolyMultiPartial_C (hαs α hα) 1
  simp [hzero]

/-- Right annihilation `K_m *ᵥ 1̂ = 0` by symmetry of `esfrFilterMatrix`. -/
theorem esfrFilterMatrix_mulVec_one_eq_zero {d Np Nq : ℕ} (χ : Fin Np → MvPolynomial (Fin d) ℝ)
    (αs : Finset (Fin d → ℕ)) (hαs : ∀ α ∈ αs, 1 ≤ ∑ j : Fin d, α j)
    (c : (Fin d → ℕ) → ℝ) (ξq : Fin Nq → Fin d → ℝ) (wq Jq : Fin Nq → ℝ)
    (oneVec : Fin Np → ℝ) (hone : ∑ i : Fin Np, oneVec i • χ i = 1) :
    esfrFilterMatrix χ αs c ξq wq Jq *ᵥ oneVec = 0 := by
  rw [← (esfrFilterMatrix_isSymm χ αs c ξq wq Jq).eq, Matrix.mulVec_transpose]
  exact vecMul_esfrFilterMatrix_one_eq_zero χ αs hαs c ξq wq Jq oneVec hone

end MassAndFilter

/-! ### 2. Modified Lifting Operator and Conservation Identity -/

section LiftingOperator

/-- Modified ESFR / NSFR surface lifting operator
`(M_m + K_m)⁻¹ ∑_{f,k} χ(ξ_{f,k}^r)ᵀ W_{f,k} (n̂^r · f_m^{*,r})`. -/
noncomputable def frLiftingOperator {d Np Nf Nfp m : ℕ}
    (M K : Matrix (Fin Np) (Fin Np) ℝ) (χf : Fin Nf → Fin Nfp → Fin Np → ℝ)
    (Wf : Fin Nf → Fin Nfp → ℝ) (nf : Fin Nf → Fin Nfp → Fin d → ℝ)
    (fStar : Fin Nf → Fin Nfp → Fin d → Fin m → ℝ) : Fin m → Fin Np → ℝ :=
  fun s ↦ (M + K)⁻¹ *ᵥ fun i ↦
    ∑ f : Fin Nf, ∑ k : Fin Nfp, Wf f k * χf f k i * ∑ dir : Fin d, nf f k dir * fStar f k dir s

theorem frLiftingOperator_def {d Np Nf Nfp m : ℕ}
    (M K : Matrix (Fin Np) (Fin Np) ℝ) (χf : Fin Nf → Fin Nfp → Fin Np → ℝ)
    (Wf : Fin Nf → Fin Nfp → ℝ) (nf : Fin Nf → Fin Nfp → Fin d → ℝ)
    (fStar : Fin Nf → Fin Nfp → Fin d → Fin m → ℝ) :
    frLiftingOperator M K χf Wf nf fStar = fun s ↦ (M + K)⁻¹ *ᵥ fun i ↦
      ∑ f : Fin Nf, ∑ k : Fin Nfp,
        Wf f k * χf f k i * ∑ dir : Fin d, nf f k dir * fStar f k dir s := by
  rfl

@[simp, grind =]
theorem frLiftingOperator_apply {d Np Nf Nfp m : ℕ}
    (M K : Matrix (Fin Np) (Fin Np) ℝ) (χf : Fin Nf → Fin Nfp → Fin Np → ℝ)
    (Wf : Fin Nf → Fin Nfp → ℝ) (nf : Fin Nf → Fin Nfp → Fin d → ℝ)
    (fStar : Fin Nf → Fin Nfp → Fin d → Fin m → ℝ) (s : Fin m) :
    frLiftingOperator M K χf Wf nf fStar s = (M + K)⁻¹ *ᵥ fun i ↦
      ∑ f : Fin Nf, ∑ k : Fin Nfp,
        Wf f k * χf f k i * ∑ dir : Fin d, nf f k dir * fStar f k dir s := by
  rfl

/-- **Conservative surface flux recovery of the modified lifting operator**: when `oneVec ᵥ* K = 0`,
`M + K` is invertible (`IsUnit (M + K).det`), and `oneVec ⬝ᵥ χf f k = 1` on every facet node,
integrating the lifted surface residual against `oneVec ᵥ* M` recovers the exact boundary flux sum
`∑ f, ∑ k, W_{f,k} (n̂_{f,k} · f*_{f,k})`. -/
theorem vecMul_frLiftingOperator_one {d Np Nf Nfp m : ℕ}
    {M K : Matrix (Fin Np) (Fin Np) ℝ} (hdet : IsUnit (M + K).det)
    {oneVec : Fin Np → ℝ} (hK : oneVec ᵥ* K = 0)
    {χf : Fin Nf → Fin Nfp → Fin Np → ℝ} (hχf : ∀ f k, oneVec ⬝ᵥ χf f k = 1)
    (Wf : Fin Nf → Fin Nfp → ℝ) (nf : Fin Nf → Fin Nfp → Fin d → ℝ)
    (fStar : Fin Nf → Fin Nfp → Fin d → Fin m → ℝ) (s : Fin m) :
    (oneVec ᵥ* M) ⬝ᵥ frLiftingOperator M K χf Wf nf fStar s =
      ∑ f : Fin Nf, ∑ k : Fin Nfp, Wf f k * ∑ dir : Fin d, nf f k dir * fStar f k dir s := by
  have hMK : oneVec ᵥ* (M + K) = oneVec ᵥ* M := by
    rw [Matrix.vecMul_add, hK, add_zero]
  rw [frLiftingOperator_apply, ← hMK, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]
  change (∑ i : Fin Np, oneVec i * ∑ f : Fin Nf, ∑ k : Fin Nfp,
      Wf f k * χf f k i * ∑ dir : Fin d, nf f k dir * fStar f k dir s) =
    ∑ f : Fin Nf, ∑ k : Fin Nfp, Wf f k * ∑ dir : Fin d, nf f k dir * fStar f k dir s
  have hdist :
      (∑ i : Fin Np, oneVec i * ∑ f : Fin Nf, ∑ k : Fin Nfp,
          Wf f k * χf f k i * ∑ dir : Fin d, nf f k dir * fStar f k dir s) =
        ∑ i : Fin Np, ∑ f : Fin Nf, ∑ k : Fin Nfp,
          oneVec i * (Wf f k * χf f k i * ∑ dir : Fin d, nf f k dir * fStar f k dir s) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ Finset.mul_sum _ _ _
  rw [hdist, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hprod :
      (∑ i : Fin Np,
          oneVec i * (Wf f k * χf f k i * ∑ dir : Fin d, nf f k dir * fStar f k dir s)) =
        (∑ i : Fin Np, oneVec i * χf f k i) *
          (Wf f k * ∑ dir : Fin d, nf f k dir * fStar f k dir s) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hprod, show (∑ i : Fin Np, oneVec i * χf f k i) = oneVec ⬝ᵥ χf f k from rfl, hχf f k,
    one_mul]

end LiftingOperator

/-! ### 3. Concrete Non-Degenerate 2D Bilinear (`Q_1`) Witness on `[-1, 1]^2` -/

section BilinearWitness

/-- Standard 2D bilinear (`Q_1`) nodal Lagrange basis on `[-1, 1]^2` ordered over
`Fin 2 × Fin 2` (`(0,0) ↦ (-1,-1)`, `(0,1) ↦ (-1,1)`, `(1,0) ↦ (1,-1)`, `(1,1) ↦ (1,1)`). -/
noncomputable def bilinearRefBasis2D (ij : Fin 2 × Fin 2) : MvPolynomial (Fin 2) ℝ :=
  let φ0 : Fin 2 → MvPolynomial (Fin 2) ℝ :=
    ![(MvPolynomial.C (1 / 2 : ℝ)) * (1 - MvPolynomial.X 0),
      (MvPolynomial.C (1 / 2 : ℝ)) * (1 + MvPolynomial.X 0)]
  let φ1 : Fin 2 → MvPolynomial (Fin 2) ℝ :=
    ![(MvPolynomial.C (1 / 2 : ℝ)) * (1 - MvPolynomial.X 1),
      (MvPolynomial.C (1 / 2 : ℝ)) * (1 + MvPolynomial.X 1)]
  φ0 ij.1 * φ1 ij.2

/-- Reference `2 × 2` GLL quadrature nodes on `[-1, 1]^2`. -/
def bilinearRefNodes2D (q : Fin 2 × Fin 2) : Fin 2 → ℝ :=
  ![if q.1 = 0 then -1 else 1, if q.2 = 0 then -1 else 1]

theorem bilinearRefBasis2D_def (ij : Fin 2 × Fin 2) :
    bilinearRefBasis2D ij =
      let φ0 : Fin 2 → MvPolynomial (Fin 2) ℝ :=
        ![(MvPolynomial.C (1 / 2 : ℝ)) * (1 - MvPolynomial.X 0),
          (MvPolynomial.C (1 / 2 : ℝ)) * (1 + MvPolynomial.X 0)]
      let φ1 : Fin 2 → MvPolynomial (Fin 2) ℝ :=
        ![(MvPolynomial.C (1 / 2 : ℝ)) * (1 - MvPolynomial.X 1),
          (MvPolynomial.C (1 / 2 : ℝ)) * (1 + MvPolynomial.X 1)]
      φ0 ij.1 * φ1 ij.2 := by rfl

theorem bilinearRefNodes2D_def (q : Fin 2 × Fin 2) :
    bilinearRefNodes2D q = ![if q.1 = 0 then -1 else 1, if q.2 = 0 then -1 else 1] := by rfl

/-- Kronecker delta evaluation property of the 2D bilinear Lagrange basis `bilinearRefBasis2D`
at the `2 × 2` Gauss–Lobatto–Legendre reference nodes `bilinearRefNodes2D`. -/
theorem bilinearRefBasis2D_kronecker (ij q : Fin 2 × Fin 2) :
    MvPolynomial.eval (bilinearRefNodes2D q) (bilinearRefBasis2D ij) =
      if ij = q then 1 else 0 := by
  rcases ij with ⟨i, j⟩
  rcases q with ⟨a, b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [bilinearRefBasis2D, bilinearRefNodes2D] <;> norm_num

private lemma sum_bilinearRefBasis2D_eq_one :
    ∑ ij : Fin 2 × Fin 2, bilinearRefBasis2D ij = 1 := by
  have hring : (∑ ij : Fin 2 × Fin 2, bilinearRefBasis2D ij) =
      MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.C (4 : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, bilinearRefBasis2D, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_ofNat]
    ring
  rw [hring, ← MvPolynomial.C_mul, ← MvPolynomial.C_mul]
  norm_num

/-- Non-degenerate 2D `Q_1` witness: the `4 × 4` reference element mass matrix on `[-1, 1]^2`
is strictly positive definite. -/
theorem bilinearRefMassMatrix2D_posDef :
    (elementMassMatrix (bilinearRefBasis2D ∘ (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm)
      (bilinearRefNodes2D ∘ (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm)
      (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))).PosDef := by
  refine elementMassMatrix_posDef _ _ (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) fun v hv ↦ ?_
  ext idx
  have hq := hv idx
  change (∑ i : Fin 4,
      v i * MvPolynomial.eval
        (bilinearRefNodes2D ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm idx))
        (bilinearRefBasis2D ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm i))) = 0 at hq
  have hsum :
      (∑ i : Fin 4,
        v i * MvPolynomial.eval
          (bilinearRefNodes2D ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm idx))
          (bilinearRefBasis2D ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm i))) = v idx := by
    rw [Finset.sum_eq_single idx]
    · simp [bilinearRefBasis2D_kronecker]
    · intro j _ hji
      have hne : (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm j ≠
          (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm idx :=
        fun h ↦ hji ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm.injective h)
      simp [bilinearRefBasis2D_kronecker, hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ idx))
  rw [hsum] at hq
  exact hq

/-- Non-degenerate 2D `Q_1` witness: for any positive-order multi-index set `αs` and any
filter weights `c`, `esfrFilterMatrix` annihilates the constant-mode vector `fun _ ↦ 1` on the
left (`1̂ K_m = 0`). -/
theorem vecMul_bilinearFilterMatrix2D_one_eq_zero
    (αs : Finset (Fin 2 → ℕ)) (hαs : ∀ α ∈ αs, 1 ≤ ∑ j : Fin 2, α j)
    (c : (Fin 2 → ℕ) → ℝ) (Jq : Fin 4 → ℝ) :
    (fun _ : Fin 4 ↦ (1 : ℝ)) ᵥ*
      esfrFilterMatrix (bilinearRefBasis2D ∘ (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm) αs c
        (bilinearRefNodes2D ∘ (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm)
        (fun _ ↦ (1 : ℝ)) Jq = 0 := by
  have hone : (∑ i : Fin 4,
      (1 : ℝ) • (bilinearRefBasis2D ∘ (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm) i) = 1 := by
    simp only [one_smul]
    exact (Equiv.sum_comp (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm bilinearRefBasis2D).trans
      sum_bilinearRefBasis2D_eq_one
  exact vecMul_esfrFilterMatrix_one_eq_zero
    (bilinearRefBasis2D ∘ (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm)
    αs hαs c (bilinearRefNodes2D ∘ (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm)
    (fun _ ↦ (1 : ℝ)) Jq (fun _ ↦ (1 : ℝ)) hone

end BilinearWitness

end PaperLib.NumericalAnalysis.FluxReconstruction
