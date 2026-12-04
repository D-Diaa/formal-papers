module

public import PaperLib.Optimization.Control.Riccati.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Optimization.Conic.SymmFrobenius
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Multiplicative-Noise Second-Moment Operators, Generalized Riccati, and Q-Function Bellman Theory

Operator-algebraic, Lyapunov-theoretic, and quadratic Bellman foundations of discrete-time
linear-quadratic regulation (LQR) under state- and input-multiplicative disturbances over `ℝ`.

## Main declarations

- `Matrix.augStateVec`, `Matrix.blockXX`, `Matrix.blockUX`, `Matrix.blockUU`,
  `Matrix.augCostMatrix`, `Matrix.IsSymm.fromBlocks_blocks`,
  `Matrix.trace_augCostMatrix_mul_vecMulVec`.
- `Matrix.policyMomentMap`, `Matrix.policyMomentAdj`, `Matrix.trace_mul_policyMomentMap`,
  `Matrix.IsSymm.policyMomentAdj_eq`, `Matrix.policyMomentMap_vecMulVec`,
  `Matrix.policyMomentAdj_augCostMatrix`.
- `Matrix.multNoiseStep`, `Matrix.multSampledMomentOp`, `Matrix.multMomentOp`,
  `Matrix.multMomentAdj`, `Matrix.trace_mul_multMomentOp`, `Matrix.PosSemidef.multMomentOp`,
  `Matrix.PosSemidef.multMomentAdj`, `Matrix.multMomentOp_comp_policyMomentMap_apply`,
  `Matrix.policyMomentAdj_comp_multMomentAdj_apply`.
- `Matrix.IsMeanSquareStable`, `Matrix.isMeanSquareStable_of_posDef_lyapunov`,
  `Matrix.isMeanSquareStable_iff_exists_posDef_lyapunov`,
  `Matrix.IsMeanSquareStable.lyapunovLinearEquiv`, `Matrix.multLyapunovSol`,
  `Matrix.IsMeanSquareStable.trace_mul_multLyapunovSol`,
  `Matrix.IsMeanSquareStable.posDef_multLyapunovSol`.
- `Matrix.greedyGain`, `Matrix.policyMomentAdj_eq_completion_of_squares`,
  `Matrix.trace_mul_policyMomentMap_greedyGain_le`,
  `Matrix.trace_mul_policyMomentMap_eq_greedyGain_iff`, `Matrix.multRiccatiStep`,
  `Matrix.policyMomentAdj_greedyGain_augCostMatrix_add_multMomentAdj`,
  `Matrix.IsMeanSquareStable.isMeanSquareStable_greedyGain`,
  `Matrix.greedyGain_unit_one_eq_neg_lqrGain`, `Matrix.multRiccatiStep_unit_one_eq_riccatiStep`,
  `Matrix.isMeanSquareStable_multBenchmark`,
  `Matrix.not_isMeanSquareStable_multBenchmark_highNoise`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix

namespace Matrix

section PrivateHelpers
private lemma trace_mul_vecMulVec {n : Type*} [Fintype n] (M : Matrix n n ℝ) (v w : n → ℝ) :
    (M * vecMulVec v w).trace = w ⬝ᵥ (M *ᵥ v) := by
  simp only [trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec]
  calc ∑ i : n, ∑ j : n, M i j * (v j * w i)
      = ∑ i : n, ∑ j : n, w i * (M i j * v j) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ i : n, w i * ∑ j : n, M i j * v j :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
private lemma mul_vecMulVec_mul_transpose {m n p : Type*} [Fintype n] [Fintype p]
    (L : Matrix m n ℝ) (R : Matrix m p ℝ) (v : n → ℝ) (w : p → ℝ) :
    L * vecMulVec v w * Rᵀ = vecMulVec (L *ᵥ v) (R *ᵥ w) := by
  ext i j; simp only [Matrix.mul_apply, vecMulVec_apply, transpose_apply, mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma isSymm_mul_mul_transpose {m n : Type*} [Fintype n] (L : Matrix m n ℝ)
    {X : Matrix n n ℝ} (hX : X.IsSymm) : (L * X * Lᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hX.eq, Matrix.mul_assoc]
private lemma isSymm_transpose_mul_mul_real {m n : Type*} [Fintype m] (L : Matrix m n ℝ)
    {Z : Matrix m m ℝ} (hZ : Z.IsSymm) : (Lᵀ * Z * L).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hZ.eq, Matrix.mul_assoc]
private lemma posSemidef_mul_mul_transpose {m n : Type*} [Finite m] [Fintype n] (L : Matrix m n ℝ)
    {X : Matrix n n ℝ} (hX : X.PosSemidef) : (L * X * Lᵀ).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact hX.mul_mul_conjTranspose_same L
private lemma posSemidef_transpose_mul_mul_real {m n : Type*} [Finite n] [Fintype m]
    (L : Matrix m n ℝ) {Z : Matrix m m ℝ} (hZ : Z.PosSemidef) : (Lᵀ * Z * L).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact hZ.conjTranspose_mul_mul_same L
private lemma tendsto_finset_sum_zero {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → ℕ → M}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
end PrivateHelpers

/-! ### 1. Block partitioning and augmented state-input matrices (`nx ⊕ nu`) -/

section AugmentedBlocks
variable {nx nu : Type*}
/-- Augmented state-input vector $z(x, u) = (x, u) \in \mathbb{R}^{n_x \oplus n_u}$. -/
def augStateVec (x : nx → ℝ) (u : nu → ℝ) : nx ⊕ nu → ℝ := Sum.elim x u
/-- Definitional formula for `Matrix.augStateVec`. -/
theorem augStateVec_def (x : nx → ℝ) (u : nu → ℝ) : augStateVec x u = Sum.elim x u := rfl
@[simp, grind =] lemma augStateVec_inl (x : nx → ℝ) (u : nu → ℝ) (i : nx) :
    augStateVec x u (Sum.inl i) = x i := rfl
@[simp, grind =] lemma augStateVec_inr (x : nx → ℝ) (u : nu → ℝ) (j : nu) :
    augStateVec x u (Sum.inr j) = u j := rfl
@[simp] lemma augStateVec_comp_inl (x : nx → ℝ) (u : nu → ℝ) : augStateVec x u ∘ Sum.inl = x := rfl
@[simp] lemma augStateVec_comp_inr (x : nx → ℝ) (u : nu → ℝ) : augStateVec x u ∘ Sum.inr = u := rfl
/-- Upper-left state-state block $Z_{xx} \in M_{n_x}(\mathbb{R})$ of `Z`. -/
def blockXX (Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) : Matrix nx nx ℝ := Z.toBlocks₁₁
/-- Lower-left input-state block $Z_{ux} \in M_{n_u \times n_x}(\mathbb{R})$ of `Z`. -/
def blockUX (Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) : Matrix nu nx ℝ := Z.toBlocks₂₁
/-- Lower-right input-input block $Z_{uu} \in M_{n_u}(\mathbb{R})$ of `Z`. -/
def blockUU (Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) : Matrix nu nu ℝ := Z.toBlocks₂₂
/-- Definitional formula for `Matrix.blockXX`. -/
theorem blockXX_def (Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) : blockXX Z = Z.toBlocks₁₁ := rfl
/-- Definitional formula for `Matrix.blockUX`. -/
theorem blockUX_def (Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) : blockUX Z = Z.toBlocks₂₁ := rfl
/-- Definitional formula for `Matrix.blockUU`. -/
theorem blockUU_def (Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) : blockUU Z = Z.toBlocks₂₂ := rfl
@[simp, grind =] lemma blockXX_apply (Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) (i j : nx) :
    blockXX Z i j = Z (Sum.inl i) (Sum.inl j) := rfl
@[simp, grind =] lemma blockUX_apply (Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) (i : nu) (j : nx) :
    blockUX Z i j = Z (Sum.inr i) (Sum.inl j) := rfl
@[simp, grind =] lemma blockUU_apply (Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) (i j : nu) :
    blockUU Z i j = Z (Sum.inr i) (Sum.inr j) := rfl
@[simp, grind =] lemma blockXX_fromBlocks (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (C : Matrix nu nx ℝ) (D : Matrix nu nu ℝ) : blockXX (fromBlocks A B C D) = A := rfl
@[simp, grind =] lemma blockUX_fromBlocks (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (C : Matrix nu nx ℝ) (D : Matrix nu nu ℝ) : blockUX (fromBlocks A B C D) = C := rfl
@[simp, grind =] lemma blockUU_fromBlocks (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (C : Matrix nu nx ℝ) (D : Matrix nu nu ℝ) : blockUU (fromBlocks A B C D) = D := rfl
@[simp] lemma blockXX_add (Z₁ Z₂ : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) :
    blockXX (Z₁ + Z₂) = blockXX Z₁ + blockXX Z₂ := rfl
@[simp] lemma blockUX_add (Z₁ Z₂ : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) :
    blockUX (Z₁ + Z₂) = blockUX Z₁ + blockUX Z₂ := rfl
@[simp] lemma blockUU_add (Z₁ Z₂ : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) :
    blockUU (Z₁ + Z₂) = blockUU Z₁ + blockUU Z₂ := rfl
/-- If `Z` is symmetric, its state-state block `blockXX Z` is symmetric. -/
theorem IsSymm.blockXX {Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ} (hZ : Z.IsSymm) :
    (Matrix.blockXX Z).IsSymm := by
  ext i j; simpa [Matrix.blockXX_apply] using hZ.apply (Sum.inl i) (Sum.inl j)
/-- If `Z` is symmetric, its input-input block `blockUU Z` is symmetric. -/
theorem IsSymm.blockUU {Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ} (hZ : Z.IsSymm) :
    (Matrix.blockUU Z).IsSymm := by
  ext i j; simpa [Matrix.blockUU_apply] using hZ.apply (Sum.inr i) (Sum.inr j)
/-- If `Z` is symmetric, `Z.toBlocks₁₂ = (blockUX Z)ᵀ`. -/
theorem IsSymm.toBlocks₁₂_eq_transpose_blockUX {Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ}
    (hZ : Z.IsSymm) : Z.toBlocks₁₂ = (Matrix.blockUX Z)ᵀ := by
  ext i j; simpa [toBlocks₁₂, Matrix.blockUX_apply] using (hZ.apply (Sum.inl i) (Sum.inr j)).symm
/-- Canonical $2 \times 2$ block reconstruction for symmetric `Z`. -/
theorem IsSymm.fromBlocks_blocks {Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ} (hZ : Z.IsSymm) :
    Matrix.fromBlocks (Matrix.blockXX Z) (Matrix.blockUX Z)ᵀ
      (Matrix.blockUX Z) (Matrix.blockUU Z) = Z := by
  rw [← hZ.toBlocks₁₂_eq_transpose_blockUX, blockXX_def, blockUX_def, blockUU_def,
    fromBlocks_toBlocks]
/-- Principal state-state block inheritance of `PosSemidef`. -/
theorem PosSemidef.blockXX {Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ} (hZ : Z.PosSemidef) :
    (Matrix.blockXX Z).PosSemidef := hZ.submatrix Sum.inl
/-- Principal input-input block inheritance of `PosSemidef`. -/
theorem PosSemidef.blockUU {Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ} (hZ : Z.PosSemidef) :
    (Matrix.blockUU Z).PosSemidef := hZ.submatrix Sum.inr
/-- Principal state-state block inheritance of `PosDef`. -/
theorem PosDef.blockXX {Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ} (hZ : Z.PosDef) :
    (Matrix.blockXX Z).PosDef := hZ.submatrix Sum.inl_injective
/-- Principal input-input block inheritance of `PosDef`. -/
theorem PosDef.blockUU {Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ} (hZ : Z.PosDef) :
    (Matrix.blockUU Z).PosDef := hZ.submatrix Sum.inr_injective
/-- Block-diagonal augmented LQR stage-cost matrix `fromBlocks Q 0 0 R`. -/
def augCostMatrix (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ :=
  fromBlocks Q 0 0 R
/-- Definitional formula for `Matrix.augCostMatrix`. -/
theorem augCostMatrix_def (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) :
    augCostMatrix Q R = fromBlocks Q 0 0 R := rfl
@[simp, grind =] lemma augCostMatrix_inl_inl (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (i j : nx) :
    augCostMatrix Q R (Sum.inl i) (Sum.inl j) = Q i j := rfl
@[simp, grind =] lemma augCostMatrix_inl_inr (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ)
    (i : nx) (j : nu) : augCostMatrix Q R (Sum.inl i) (Sum.inr j) = 0 := rfl
@[simp, grind =] lemma augCostMatrix_inr_inl (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ)
    (i : nu) (j : nx) : augCostMatrix Q R (Sum.inr i) (Sum.inl j) = 0 := rfl
@[simp, grind =] lemma augCostMatrix_inr_inr (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (i j : nu) :
    augCostMatrix Q R (Sum.inr i) (Sum.inr j) = R i j := rfl
@[simp, grind =] lemma blockXX_augCostMatrix (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) :
    blockXX (augCostMatrix Q R) = Q := rfl
@[simp, grind =] lemma blockUX_augCostMatrix (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) :
    blockUX (augCostMatrix Q R) = 0 := rfl
@[simp, grind =] lemma blockUU_augCostMatrix (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) :
    blockUU (augCostMatrix Q R) = R := rfl
@[simp, grind =] lemma isSymm_augCostMatrix_iff {Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} :
    (augCostMatrix Q R).IsSymm ↔ Q.IsSymm ∧ R.IsSymm := by
  refine ⟨fun h ↦ ⟨h.blockXX, h.blockUU⟩, fun ⟨hQ, hR⟩ ↦ ?_⟩
  ext (_ | i) (_ | j) <;> simp [augCostMatrix, hQ.apply, hR.apply]
/-- Symmetry of `augCostMatrix Q R` from `Q.IsSymm` and `R.IsSymm`. -/
theorem IsSymm.augCostMatrix {Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) : (Matrix.augCostMatrix Q R).IsSymm :=
  isSymm_augCostMatrix_iff.mpr ⟨hQ, hR⟩
end AugmentedBlocks

section AugmentedCostQuadratic
/-- Quadratic-form evaluation of `augCostMatrix Q R` on `augStateVec x u`. -/
@[simp, grind =] theorem dotProduct_augCostMatrix_mulVec {nx nu : Type*} [Fintype nx] [Fintype nu]
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (x : nx → ℝ) (u : nu → ℝ) :
    augStateVec x u ⬝ᵥ (augCostMatrix Q R *ᵥ augStateVec x u) = x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) := by
  simp only [augCostMatrix_def, fromBlocks_mulVec, augStateVec_comp_inl, augStateVec_comp_inr,
    zero_mulVec, add_zero, zero_add, dotProduct_block]; rfl
/-- Trace evaluation of `augCostMatrix Q R` against the outer product of `augStateVec x u`. -/
@[simp, grind =] theorem trace_augCostMatrix_mul_vecMulVec {nx nu : Type*} [Fintype nx] [Fintype nu]
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (x : nx → ℝ) (u : nu → ℝ) :
    (augCostMatrix Q R * vecMulVec (augStateVec x u) (augStateVec x u)).trace =
      x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) := by
  rw [trace_mul_vecMulVec, dotProduct_augCostMatrix_mulVec]
@[simp, grind =] lemma posSemidef_augCostMatrix_iff {nx nu : Type*} [Finite nx] [Finite nu]
    {Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} :
    (augCostMatrix Q R).PosSemidef ↔ Q.PosSemidef ∧ R.PosSemidef := by
  have := Fintype.ofFinite nx; have := Fintype.ofFinite nu
  refine ⟨fun h ↦ ⟨h.blockXX, h.blockUU⟩, fun ⟨hQ, hR⟩ ↦ ?_⟩
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (hQ.isHermitian.isSymm.augCostMatrix hR.isHermitian.isSymm))
    fun z ↦ ?_
  have hz : z = augStateVec (z ∘ Sum.inl) (z ∘ Sum.inr) := (Sum.elim_comp_inl_inr z).symm
  rw [star_trivial, hz, dotProduct_augCostMatrix_mulVec]
  exact add_nonneg (by simpa using hQ.dotProduct_mulVec_nonneg (z ∘ Sum.inl))
    (by simpa using hR.dotProduct_mulVec_nonneg (z ∘ Sum.inr))
/-- Positive semidefiniteness of `augCostMatrix Q R` from `Q.PosSemidef` and `R.PosSemidef`. -/
theorem PosSemidef.augCostMatrix {nx nu : Type*} [Finite nx] [Finite nu]
    {Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef) :
    (Matrix.augCostMatrix Q R).PosSemidef := posSemidef_augCostMatrix_iff.mpr ⟨hQ, hR⟩
@[simp, grind =] lemma posDef_augCostMatrix_iff {nx nu : Type*} [Finite nx] [Finite nu]
    {Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} :
    (augCostMatrix Q R).PosDef ↔ Q.PosDef ∧ R.PosDef := by
  have := Fintype.ofFinite nx; have := Fintype.ofFinite nu
  refine ⟨fun h ↦ ⟨h.blockXX, h.blockUU⟩, fun ⟨hQ, hR⟩ ↦ ?_⟩
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (hQ.isHermitian.isSymm.augCostMatrix hR.isHermitian.isSymm))
    fun z hz ↦ ?_
  have hzeq : z = augStateVec (z ∘ Sum.inl) (z ∘ Sum.inr) := (Sum.elim_comp_inl_inr z).symm
  rw [star_trivial, hzeq, dotProduct_augCostMatrix_mulVec]
  by_cases hx : z ∘ Sum.inl = 0
  · have hu : z ∘ Sum.inr ≠ 0 := fun hu ↦ hz <| funext fun
      | Sum.inl i => congr_fun hx i | Sum.inr j => congr_fun hu j
    exact add_pos_of_nonneg_of_pos
      (by simpa using hQ.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inl))
      (by simpa using hR.dotProduct_mulVec_pos hu)
  · exact add_pos_of_pos_of_nonneg (by simpa using hQ.dotProduct_mulVec_pos hx)
      (by simpa using hR.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inr))
/-- Positive definiteness of `augCostMatrix Q R` from `Q.PosDef` and `R.PosDef`. -/
theorem PosDef.augCostMatrix {nx nu : Type*} [Finite nx] [Finite nu]
    {Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} (hQ : Q.PosDef) (hR : R.PosDef) :
    (Matrix.augCostMatrix Q R).PosDef := posDef_augCostMatrix_iff.mpr ⟨hQ, hR⟩
end AugmentedCostQuadratic

/-! ### 2. Linear feedback policy moment lift and Frobenius trace adjoint -/

section PolicyMomentLift
variable {nx nu : Type*} [Fintype nx] [DecidableEq nx]
/-- Linear feedback **policy moment lift** mapping `X` to `fromRows 1 K * X * (fromRows 1 K)ᵀ`. -/
def policyMomentMap (K : Matrix nu nx ℝ) : Matrix nx nx ℝ →ₗ[ℝ] Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ where
  toFun X := fromRows 1 K * X * (fromRows 1 K)ᵀ
  map_add' _ _ := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
/-- Definitional function formula for `Matrix.policyMomentMap`. -/
theorem policyMomentMap_def (K : Matrix nu nx ℝ) :
    ⇑(policyMomentMap K) = fun X ↦ fromRows 1 K * X * (fromRows 1 K)ᵀ := rfl
@[simp, grind =] lemma policyMomentMap_apply (K : Matrix nu nx ℝ) (X : Matrix nx nx ℝ) :
    policyMomentMap K X = fromRows 1 K * X * (fromRows 1 K)ᵀ := rfl
/-- Explicit $2 \times 2$ block representation of `policyMomentMap K X`. -/
theorem policyMomentMap_eq_fromBlocks (K : Matrix nu nx ℝ) (X : Matrix nx nx ℝ) :
    policyMomentMap K X = fromBlocks X (X * Kᵀ) (K * X) (K * X * Kᵀ) := by
  rw [policyMomentMap_apply, fromRows_mul, Matrix.one_mul, transpose_fromRows, transpose_one,
    fromRows_mul_fromCols, Matrix.mul_one, Matrix.mul_one]
/-- Top-left state block of `policyMomentMap K X`. -/
@[grind =] lemma blockXX_policyMomentMap (K : Matrix nu nx ℝ) (X : Matrix nx nx ℝ) :
    blockXX (policyMomentMap K X) = X := by rw [policyMomentMap_eq_fromBlocks, blockXX_fromBlocks]
/-- Bottom-left cross block of `policyMomentMap K X`. -/
@[grind =] lemma blockUX_policyMomentMap (K : Matrix nu nx ℝ) (X : Matrix nx nx ℝ) :
    blockUX (policyMomentMap K X) = K * X := by
  rw [policyMomentMap_eq_fromBlocks, blockUX_fromBlocks]
/-- Bottom-right input block of `policyMomentMap K X`. -/
@[grind =] lemma blockUU_policyMomentMap (K : Matrix nu nx ℝ) (X : Matrix nx nx ℝ) :
    blockUU (policyMomentMap K X) = K * X * Kᵀ := by
  rw [policyMomentMap_eq_fromBlocks, blockUU_fromBlocks]
/-- Outer-product compatibility of `policyMomentMap K` on `vecMulVec x x`. -/
theorem policyMomentMap_vecMulVec (K : Matrix nu nx ℝ) (x : nx → ℝ) :
    policyMomentMap K (vecMulVec x x) =
      vecMulVec (augStateVec x (K *ᵥ x)) (augStateVec x (K *ᵥ x)) := by
  rw [policyMomentMap_apply, mul_vecMulVec_mul_transpose, fromRows_mulVec, one_mulVec,
    augStateVec_def]
/-- `policyMomentMap K` preserves matrix symmetry. -/
theorem IsSymm.policyMomentMap (K : Matrix nu nx ℝ) {X : Matrix nx nx ℝ} (hX : X.IsSymm) :
    (Matrix.policyMomentMap K X).IsSymm := isSymm_mul_mul_transpose (fromRows 1 K) hX
/-- `policyMomentMap K` preserves positive semidefiniteness. -/
theorem PosSemidef.policyMomentMap [Finite nu] (K : Matrix nu nx ℝ) {X : Matrix nx nx ℝ}
    (hX : X.PosSemidef) : (Matrix.policyMomentMap K X).PosSemidef :=
  posSemidef_mul_mul_transpose (fromRows 1 K) hX
end PolicyMomentLift

section PolicyMomentAdjoint
variable {nx nu : Type*} [Fintype nx] [Fintype nu] [DecidableEq nx]
/-- Frobenius trace **adjoint** of `policyMomentMap K`, mapping `Z` to
`(fromRows 1 K)ᵀ * Z * fromRows 1 K`. -/
def policyMomentAdj (K : Matrix nu nx ℝ) : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ →ₗ[ℝ] Matrix nx nx ℝ where
  toFun Z := (fromRows 1 K)ᵀ * Z * fromRows 1 K
  map_add' _ _ := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
/-- Definitional function formula for `Matrix.policyMomentAdj`. -/
theorem policyMomentAdj_def (K : Matrix nu nx ℝ) :
    ⇑(policyMomentAdj K) = fun Z ↦ (fromRows 1 K)ᵀ * Z * fromRows 1 K := rfl
@[simp, grind =] lemma policyMomentAdj_apply (K : Matrix nu nx ℝ)
    (Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) :
    policyMomentAdj K Z = (fromRows 1 K)ᵀ * Z * fromRows 1 K := rfl
/-- Left Frobenius trace adjointness of `policyMomentMap` and `policyMomentAdj`. -/
theorem trace_mul_policyMomentMap (K : Matrix nu nx ℝ) (Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ)
    (X : Matrix nx nx ℝ) : (Z * policyMomentMap K X).trace = (policyMomentAdj K Z * X).trace := by
  rw [policyMomentMap_apply, policyMomentAdj_apply,
    ← Matrix.mul_assoc Z (fromRows 1 K * X) (fromRows 1 K)ᵀ,
    trace_mul_comm (Z * (fromRows 1 K * X)) (fromRows 1 K)ᵀ]
  exact congrArg trace (by simp only [Matrix.mul_assoc])
/-- Right Frobenius trace adjointness of `policyMomentMap` and `policyMomentAdj`. -/
theorem trace_policyMomentMap_mul (K : Matrix nu nx ℝ) (X : Matrix nx nx ℝ)
    (Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) :
    (policyMomentMap K X * Z).trace = (X * policyMomentAdj K Z).trace := by
  rw [trace_mul_comm, trace_mul_policyMomentMap, trace_mul_comm]
/-- General block expansion of `policyMomentAdj K Z`. -/
theorem policyMomentAdj_eq_blocks (K : Matrix nu nx ℝ) (Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) :
    policyMomentAdj K Z =
      blockXX Z + Z.toBlocks₁₂ * K + Kᵀ * blockUX Z + Kᵀ * blockUU Z * K := by
  conv_lhs => rw [← fromBlocks_toBlocks Z]
  rw [policyMomentAdj_apply, transpose_fromRows, transpose_one, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.add_mul, blockXX_def, blockUX_def,
    blockUU_def, Matrix.mul_assoc]; abel
/-- Explicit block expansion of `policyMomentAdj K Θ` for symmetric `Θ`. -/
theorem IsSymm.policyMomentAdj_eq (K : Matrix nu nx ℝ) {Θ : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ}
    (hΘ : Θ.IsSymm) : Matrix.policyMomentAdj K Θ =
      Matrix.blockXX Θ + (Matrix.blockUX Θ)ᵀ * K + Kᵀ * Matrix.blockUX Θ +
        Kᵀ * Matrix.blockUU Θ * K := by
  rw [policyMomentAdj_eq_blocks, hΘ.toBlocks₁₂_eq_transpose_blockUX]
/-- Stage-cost identity `policyMomentAdj K (augCostMatrix Q R) = Q + Kᵀ * R * K`. -/
@[grind =] theorem policyMomentAdj_augCostMatrix (K : Matrix nu nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) :
    policyMomentAdj K (augCostMatrix Q R) = Q + Kᵀ * R * K := by
  rw [policyMomentAdj_eq_blocks]; simp [augCostMatrix_def]
/-- `policyMomentAdj K` preserves matrix symmetry. -/
theorem IsSymm.policyMomentAdj (K : Matrix nu nx ℝ) {Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ}
    (hZ : Z.IsSymm) : (Matrix.policyMomentAdj K Z).IsSymm :=
  isSymm_transpose_mul_mul_real (fromRows 1 K) hZ
/-- `policyMomentAdj K` preserves positive semidefiniteness. -/
theorem PosSemidef.policyMomentAdj (K : Matrix nu nx ℝ) {Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ}
    (hZ : Z.PosSemidef) : (Matrix.policyMomentAdj K Z).PosSemidef :=
  posSemidef_transpose_mul_mul_real (fromRows 1 K) hZ
/-- `policyMomentAdj K` preserves strict positive definiteness. -/
theorem PosDef.policyMomentAdj (K : Matrix nu nx ℝ) {Θ : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ}
    (hΘ : Θ.PosDef) : (Matrix.policyMomentAdj K Θ).PosDef := by
  rw [policyMomentAdj_apply, ← conjTranspose_eq_transpose_of_trivial]
  refine hΘ.conjTranspose_mul_mul_same fun x y hxy ↦ ?_
  ext i; simpa [fromRows_mulVec] using congr_fun hxy (Sum.inl i)
end PolicyMomentAdjoint

/-! ### 3. Multiplicative-noise second-moment completely positive operator and adjoint -/

section MultMomentPrimal
variable {nx nu nw : Type*} [Fintype nx] [Fintype nu] [Fintype nw]
/-- Single-step state transition under multiplicative disturbance `w : nw → ℝ`. -/
def multNoiseStep (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    (w : nw → ℝ) (x : nx → ℝ) (u : nu → ℝ) : nx → ℝ :=
  (∑ l, w l • A l) *ᵥ x + (∑ l, w l • B l) *ᵥ u
/-- Definitional formula for `Matrix.multNoiseStep`. -/
theorem multNoiseStep_def (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    (w : nw → ℝ) (x : nx → ℝ) (u : nu → ℝ) :
    multNoiseStep A B w x u = (∑ l, w l • A l) *ᵥ x + (∑ l, w l • B l) *ᵥ u := rfl
@[simp, grind =] lemma multNoiseStep_apply (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    (w : nw → ℝ) (x : nx → ℝ) (u : nu → ℝ) (i : nx) :
    multNoiseStep A B w x u i = ((∑ l, w l • A l) *ᵥ x + (∑ l, w l • B l) *ᵥ u) i := rfl
/-- Concatenated mode-matrix representation of `multNoiseStep`. -/
theorem multNoiseStep_eq_fromCols_mulVec (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    (w : nw → ℝ) (x : nx → ℝ) (u : nu → ℝ) :
    multNoiseStep A B w x u = (∑ l, w l • fromCols (A l) (B l)) *ᵥ augStateVec x u := by
  have hsmul : ∀ l, w l • fromCols (A l) (B l) = fromCols (w l • A l) (w l • B l) :=
    fun l ↦ by ext i (_ | _) <;> rfl
  rw [multNoiseStep_def, augStateVec_def, sum_mulVec, sum_mulVec, sum_mulVec,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hsmul, fromCols_mulVec_sumElim]
/-- Sampled single-realization second-moment operator $\mathcal{E}_w$. -/
def multSampledMomentOp (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ) (w : nw → ℝ) :
    Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ →ₗ[ℝ] Matrix nx nx ℝ where
  toFun Z := ∑ j, ∑ l, (w j * w l) • (fromCols (A j) (B j) * Z * (fromCols (A l) (B l))ᵀ)
  map_add' _ _ := by simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
/-- Definitional function formula for `Matrix.multSampledMomentOp`. -/
theorem multSampledMomentOp_def (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ) (w : nw → ℝ) :
    ⇑(multSampledMomentOp A B w) =
      fun Z ↦ ∑ j, ∑ l, (w j * w l) • (fromCols (A j) (B j) * Z * (fromCols (A l) (B l))ᵀ) := rfl
@[simp, grind =] lemma multSampledMomentOp_apply (A : nw → Matrix nx nx ℝ)
    (B : nw → Matrix nx nu ℝ) (w : nw → ℝ) (Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) :
    multSampledMomentOp A B w Z =
      ∑ j, ∑ l, (w j * w l) • (fromCols (A j) (B j) * Z * (fromCols (A l) (B l))ᵀ) := rfl
/-- Factored congruence form of `multSampledMomentOp`. -/
theorem multSampledMomentOp_eq_mul_transpose (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    (w : nw → ℝ) (Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) :
    multSampledMomentOp A B w Z =
      (∑ l, w l • fromCols (A l) (B l)) * Z * (∑ l, w l • fromCols (A l) (B l))ᵀ := by
  rw [multSampledMomentOp_apply, transpose_sum, Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
/-- Rank-one augmented outer-product propagation under `multSampledMomentOp`. -/
theorem multSampledMomentOp_vecMulVec_augStateVec (A : nw → Matrix nx nx ℝ)
    (B : nw → Matrix nx nu ℝ) (w : nw → ℝ) (x : nx → ℝ) (u : nu → ℝ) :
    multSampledMomentOp A B w (vecMulVec (augStateVec x u) (augStateVec x u)) =
      vecMulVec (multNoiseStep A B w x u) (multNoiseStep A B w x u) := by
  rw [multSampledMomentOp_eq_mul_transpose, mul_vecMulVec_mul_transpose,
    ← multNoiseStep_eq_fromCols_mulVec]
/-- `multSampledMomentOp A B w` preserves positive semidefiniteness. -/
theorem PosSemidef.multSampledMomentOp (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    (w : nw → ℝ) {Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ} (hZ : Z.PosSemidef) :
    (Matrix.multSampledMomentOp A B w Z).PosSemidef := by
  rw [multSampledMomentOp_eq_mul_transpose]; exact posSemidef_mul_mul_transpose _ hZ
/-- Expected multiplicative-noise second-moment completely positive operator $\mathcal{E}$. -/
def multMomentOp (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ) (W : Matrix nw nw ℝ) :
    Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ →ₗ[ℝ] Matrix nx nx ℝ where
  toFun Z := ∑ i, ∑ j, W i j • (fromCols (A i) (B i) * Z * (fromCols (A j) (B j))ᵀ)
  map_add' _ _ := by simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
/-- Definitional function formula for `Matrix.multMomentOp`. -/
theorem multMomentOp_def (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ) (W : Matrix nw nw ℝ) :
    ⇑(multMomentOp A B W) =
      fun Z ↦ ∑ i, ∑ j, W i j • (fromCols (A i) (B i) * Z * (fromCols (A j) (B j))ᵀ) := rfl
@[simp, grind =] lemma multMomentOp_apply (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    (W : Matrix nw nw ℝ) (Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) :
    multMomentOp A B W Z =
      ∑ i, ∑ j, W i j • (fromCols (A i) (B i) * Z * (fromCols (A j) (B j))ᵀ) := rfl
/-- `multSampledMomentOp A B w` equals `multMomentOp A B (vecMulVec w w)`. -/
theorem multSampledMomentOp_eq_multMomentOp_vecMulVec (A : nw → Matrix nx nx ℝ)
    (B : nw → Matrix nx nu ℝ) (w : nw → ℝ) :
    multSampledMomentOp A B w = multMomentOp A B (vecMulVec w w) := by
  ext Z a b; simp [multSampledMomentOp_apply, multMomentOp_apply, vecMulVec_apply]
/-- Symmetry preservation of `multMomentOp A B W Z` when `Z` and `W` are symmetric. -/
theorem IsSymm.multMomentOp (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    {Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ} {W : Matrix nw nw ℝ} (hZ : Z.IsSymm) (hW : W.IsSymm) :
    (Matrix.multMomentOp A B W Z).IsSymm := by
  rw [IsSymm, Matrix.multMomentOp_apply, transpose_sum]
  simp_rw [transpose_sum, transpose_smul, transpose_mul, transpose_transpose, hZ.eq,
    Matrix.mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hW.apply j i]
end MultMomentPrimal

section MultMomentAdjoint
variable {nx nu nw : Type*} [Fintype nx] [Fintype nw]
/-- Frobenius trace **adjoint** $\mathcal{E}^*(P) = \sum_{i, j} W_{ji} [A_i, B_i]^\top P [A_j, B_j]$
of `multMomentOp A B W`. -/
def multMomentAdj (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ) (W : Matrix nw nw ℝ) :
    Matrix nx nx ℝ →ₗ[ℝ] Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ where
  toFun P := ∑ i, ∑ j, W j i • ((fromCols (A i) (B i))ᵀ * P * fromCols (A j) (B j))
  map_add' _ _ := by simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
/-- Definitional function formula for `Matrix.multMomentAdj`. -/
theorem multMomentAdj_def (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ) (W : Matrix nw nw ℝ) :
    ⇑(multMomentAdj A B W) =
      fun P ↦ ∑ i, ∑ j, W j i • ((fromCols (A i) (B i))ᵀ * P * fromCols (A j) (B j)) := rfl
@[simp, grind =] lemma multMomentAdj_apply (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    (W : Matrix nw nw ℝ) (P : Matrix nx nx ℝ) :
    multMomentAdj A B W P =
      ∑ i, ∑ j, W j i • ((fromCols (A i) (B i))ᵀ * P * fromCols (A j) (B j)) := rfl
/-- When `W.IsSymm`, the weight `W j i` in `multMomentAdj A B W P` simplifies to `W i j`. -/
theorem IsSymm.multMomentAdj_apply (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    {W : Matrix nw nw ℝ} (hW : W.IsSymm) (P : Matrix nx nx ℝ) :
    Matrix.multMomentAdj A B W P =
      ∑ i, ∑ j, W i j • ((fromCols (A i) (B i))ᵀ * P * fromCols (A j) (B j)) := by
  rw [Matrix.multMomentAdj_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hW.apply j i]
/-- State-state block formula for `multMomentAdj A B W P`. -/
theorem blockXX_multMomentAdj (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    (W : Matrix nw nw ℝ) (P : Matrix nx nx ℝ) :
    blockXX (multMomentAdj A B W P) = ∑ i, ∑ j, W j i • ((A i)ᵀ * P * A j) := by
  ext a b; simp [multMomentAdj_apply, transpose_fromCols, Matrix.sum_apply]
/-- Input-state block formula for `multMomentAdj A B W P`. -/
theorem blockUX_multMomentAdj (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    (W : Matrix nw nw ℝ) (P : Matrix nx nx ℝ) :
    blockUX (multMomentAdj A B W P) = ∑ i, ∑ j, W j i • ((B i)ᵀ * P * A j) := by
  ext a b; simp [multMomentAdj_apply, transpose_fromCols, Matrix.sum_apply]
/-- Input-input block formula for `multMomentAdj A B W P`. -/
theorem blockUU_multMomentAdj (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    (W : Matrix nw nw ℝ) (P : Matrix nx nx ℝ) :
    blockUU (multMomentAdj A B W P) = ∑ i, ∑ j, W j i • ((B i)ᵀ * P * B j) := by
  ext a b; simp [multMomentAdj_apply, transpose_fromCols, Matrix.sum_apply]
/-- Symmetry preservation of `multMomentAdj A B W P` when `P` and `W` are symmetric. -/
theorem IsSymm.multMomentAdj (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    {P : Matrix nx nx ℝ} {W : Matrix nw nw ℝ} (hP : P.IsSymm) (hW : W.IsSymm) :
    (Matrix.multMomentAdj A B W P).IsSymm := by
  rw [IsSymm, Matrix.multMomentAdj_apply, transpose_sum]
  simp_rw [transpose_sum, transpose_smul, transpose_mul, transpose_transpose, hP.eq,
    Matrix.mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hW.apply i j]
end MultMomentAdjoint

section MultMomentDualityAndKraus
variable {nx nu nw : Type*} [Fintype nx] [Fintype nu] [Fintype nw]
/-- Unconditional left Frobenius trace adjointness of `multMomentOp` and `multMomentAdj`. -/
theorem trace_mul_multMomentOp (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    (W : Matrix nw nw ℝ) (P : Matrix nx nx ℝ) (Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) :
    (P * multMomentOp A B W Z).trace = (multMomentAdj A B W P * Z).trace := by
  rw [multMomentOp_apply, multMomentAdj_apply, Matrix.mul_sum, trace_sum, Matrix.sum_mul, trace_sum]
  simp_rw [Matrix.mul_sum, trace_sum, Matrix.sum_mul, trace_sum, Matrix.mul_smul, Matrix.smul_mul,
    trace_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg (W j i * ·) ?_
  rw [← Matrix.mul_assoc P (fromCols (A j) (B j) * Z) (fromCols (A i) (B i))ᵀ,
    trace_mul_comm (P * (fromCols (A j) (B j) * Z)) (fromCols (A i) (B i))ᵀ]
  exact congrArg trace (by simp only [Matrix.mul_assoc])
/-- Unconditional right Frobenius trace adjointness of `multMomentOp` and `multMomentAdj`. -/
theorem trace_multMomentOp_mul (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    (W : Matrix nw nw ℝ) (Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) (P : Matrix nx nx ℝ) :
    (multMomentOp A B W Z * P).trace = (Z * multMomentAdj A B W P).trace := by
  rw [trace_mul_comm, trace_mul_multMomentOp, trace_mul_comm]
private lemma exists_kraus_multMomentOp (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    {W : Matrix nw nw ℝ} (hW : W.PosSemidef) :
    ∃ G : nw → Matrix nx (nx ⊕ nu) ℝ, ∀ Z, multMomentOp A B W Z = ∑ k, G k * Z * (G k)ᵀ := by
  classical
  open scoped MatrixOrder in
  let S : Matrix nw nw ℝ := CFC.sqrt W
  have hSsymm : S.IsSymm :=
    isHermitian_iff_isSymm.mp (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg W)).isHermitian
  have hSS : S * S = W := CFC.sqrt_mul_sqrt_self W hW.nonneg
  have hWij : ∀ i j : nw, W i j = ∑ k : nw, S i k * S j k := fun i j ↦ by
    rw [← hSS, Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hSsymm.apply k j]
  refine ⟨fun k ↦ ∑ i, S i k • fromCols (A i) (B i), fun Z ↦ ?_⟩
  simp_rw [← multSampledMomentOp_eq_mul_transpose, multSampledMomentOp_apply]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun k j ↦ (S _ k * S j k) • _)]
  rw [multMomentOp_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [← Finset.sum_smul, ← hWij i j]
/-- **Complete positivity of `multMomentOp`**. -/
theorem PosSemidef.multMomentOp (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    {Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ} {W : Matrix nw nw ℝ}
    (hZ : Z.PosSemidef) (hW : W.PosSemidef) :
    (Matrix.multMomentOp A B W Z).PosSemidef := by
  obtain ⟨G, hG⟩ := exists_kraus_multMomentOp A B hW
  rw [hG Z]; exact posSemidef_sum Finset.univ fun k _ ↦ posSemidef_mul_mul_transpose (G k) hZ
omit [Fintype nu] in
/-- **Complete positivity of `multMomentAdj`**. -/
theorem PosSemidef.multMomentAdj [Finite nu] (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    {P : Matrix nx nx ℝ} {W : Matrix nw nw ℝ} (hP : P.PosSemidef) (hW : W.PosSemidef) :
    (Matrix.multMomentAdj A B W P).PosSemidef := by
  have := Fintype.ofFinite nu
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (hP.isHermitian.isSymm.multMomentAdj A B hW.isHermitian.isSymm))
    fun z ↦ ?_
  rw [star_trivial, ← trace_mul_vecMulVec, ← trace_mul_multMomentOp]
  exact hP.trace_mul_nonneg ((posSemidef_vecMulVec_self_star z).multMomentOp A B hW)
/-- Closed-loop composition formula for `(multMomentOp A B W).comp (policyMomentMap K)`. -/
theorem multMomentOp_comp_policyMomentMap_apply [DecidableEq nx]
    (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    (W : Matrix nw nw ℝ) (K : Matrix nu nx ℝ) (X : Matrix nx nx ℝ) :
    ((multMomentOp A B W).comp (policyMomentMap K)) X =
      ∑ i, ∑ j, W i j • ((A i + B i * K) * X * (A j + B j * K)ᵀ) := by
  rw [LinearMap.comp_apply, policyMomentMap_apply, multMomentOp_apply]
  have hmode : ∀ l, fromCols (A l) (B l) * fromRows 1 K = A l + B l * K := fun l ↦ by
    rw [fromCols_mul_fromRows, Matrix.mul_one]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg (W i j • ·) ?_
  have htr : (fromRows 1 K)ᵀ * (fromCols (A j) (B j))ᵀ = (A j + B j * K)ᵀ := by
    rw [← transpose_mul, hmode]
  calc fromCols (A i) (B i) * (fromRows 1 K * X * (fromRows 1 K)ᵀ) * (fromCols (A j) (B j))ᵀ
      = (fromCols (A i) (B i) * fromRows 1 K) * X *
          ((fromRows 1 K)ᵀ * (fromCols (A j) (B j))ᵀ) := by simp only [Matrix.mul_assoc]
    _ = (A i + B i * K) * X * (A j + B j * K)ᵀ := by rw [hmode, htr]
/-- Closed-loop adjoint composition formula for `(policyMomentAdj K).comp (multMomentAdj A B W)`. -/
theorem policyMomentAdj_comp_multMomentAdj_apply [DecidableEq nx]
    (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    (W : Matrix nw nw ℝ) (K : Matrix nu nx ℝ) (P : Matrix nx nx ℝ) :
    ((policyMomentAdj K).comp (multMomentAdj A B W)) P =
      ∑ i, ∑ j, W j i • ((A i + B i * K)ᵀ * P * (A j + B j * K)) := by
  rw [LinearMap.comp_apply, multMomentAdj_apply, map_sum]
  have hmode : ∀ l, fromCols (A l) (B l) * fromRows 1 K = A l + B l * K := fun l ↦ by
    rw [fromCols_mul_fromRows, Matrix.mul_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, policyMomentAdj_apply]; refine congrArg (W j i • ·) ?_
  have htr : (fromRows 1 K)ᵀ * (fromCols (A i) (B i))ᵀ = (A i + B i * K)ᵀ := by
    rw [← transpose_mul, hmode]
  calc (fromRows 1 K)ᵀ * ((fromCols (A i) (B i))ᵀ * P * fromCols (A j) (B j)) * fromRows 1 K
      = ((fromRows 1 K)ᵀ * (fromCols (A i) (B i))ᵀ) * P *
          (fromCols (A j) (B j) * fromRows 1 K) := by simp only [Matrix.mul_assoc]
    _ = (A i + B i * K)ᵀ * P * (A j + B j * K) := by rw [htr, hmode]
/-- Multi-step Frobenius trace duality between closed-loop primal and adjoint powers. -/
theorem trace_mul_pow_policyMomentAdj_comp_multMomentAdj [DecidableEq nx]
    (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ) (W : Matrix nw nw ℝ)
    (K : Matrix nu nx ℝ) (t : ℕ) (X P : Matrix nx nx ℝ) :
    (X * ((((policyMomentAdj K).comp (multMomentAdj A B W)) ^ t) P)).trace =
      (((((multMomentOp A B W).comp (policyMomentMap K)) ^ t) X) * P).trace := by
  induction t generalizing X P with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, LinearMap.comp_apply,
      ← trace_policyMomentMap_mul, ← trace_multMomentOp_mul, ← LinearMap.comp_apply,
      ih (((multMomentOp A B W).comp (policyMomentMap K)) X) P, pow_succ, mul_apply_eq_comp]
end MultMomentDualityAndKraus

/-! ### 4. Mean-square stability, generalized Lyapunov theorem, and Q-function Riccati theory -/

section MeanSquareStabilityAndLyapunov
open scoped Matrix.Norms.Frobenius
variable {nx nu nw : Type*} [Fintype nx] [Fintype nu] [Fintype nw] [DecidableEq nx]
/-- Closed-loop **mean-square stability** of `(A, B, W, K)`. -/
def IsMeanSquareStable (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    (W : Matrix nw nw ℝ) (K : Matrix nu nx ℝ) : Prop :=
  ∀ X : Matrix nx nx ℝ,
    Tendsto (fun t : ℕ ↦ (((multMomentOp A B W).comp (policyMomentMap K)) ^ t) X) atTop (𝓝 0)
/-- Definitional unfolding of `Matrix.IsMeanSquareStable`. -/
theorem isMeanSquareStable_def (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    (W : Matrix nw nw ℝ) (K : Matrix nu nx ℝ) :
    IsMeanSquareStable A B W K = ∀ X : Matrix nx nx ℝ,
      Tendsto (fun t : ℕ ↦ (((multMomentOp A B W).comp (policyMomentMap K)) ^ t) X) atTop (𝓝 0) :=
  rfl
private lemma matrix_eq_sum_prod_single (Y : Matrix nx nx ℝ) :
    Y = ∑ q : nx × nx, Y q.1 q.2 • single q.1 q.2 (1 : ℝ) := by
  rw [Fintype.sum_prod_type]
  refine (Matrix.matrix_eq_sum_single Y).trans
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  exact Matrix.ext fun r c ↦ by dsimp; by_cases h : i = r ∧ j = c <;> simp [h]
private lemma forall_tendsto_pow_zero_iff_exists_frobenius_bound
    (Φ : Matrix nx nx ℝ →ₗ[ℝ] Matrix nx nx ℝ) :
    (∀ X : Matrix nx nx ℝ, Tendsto (fun t : ℕ ↦ (Φ ^ t) X) atTop (𝓝 0)) ↔
      ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (t : ℕ) (X : Matrix nx nx ℝ), ‖(Φ ^ t) X‖ ≤ C * γ ^ t * ‖X‖ := by
  let vecX : Matrix nx nx ℝ → (nx × nx → ℝ) := fun X p ↦ X p.1 p.2
  let matV : (nx × nx → ℝ) → Matrix nx nx ℝ := fun v ↦ of fun i j ↦ v (i, j)
  let MΦ : Matrix (nx × nx) (nx × nx) ℝ := of fun p q ↦ Φ (single q.1 q.2 (1 : ℝ)) p.1 p.2
  have hnorm : ∀ X : Matrix nx nx ℝ, ‖WithLp.toLp 2 (vecX X)‖ = ‖X‖ := fun X ↦ by
    have hsq : ‖WithLp.toLp 2 (vecX X)‖ ^ 2 = ‖X‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, frobenius_norm_def, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
        Fintype.sum_prod_type]
      simp only [Real.rpow_two]; rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hstep : ∀ Y : Matrix nx nx ℝ, MΦ *ᵥ vecX Y = vecX (Φ Y) := fun Y ↦ by
    ext ⟨a, c⟩; conv_rhs => rw [matrix_eq_sum_prod_single Y]
    simp only [MΦ, vecX, mulVec, dotProduct, of_apply, map_sum, map_smul,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
  have hpow : ∀ (t : ℕ) (X : Matrix nx nx ℝ), (MΦ ^ t) *ᵥ vecX X = vecX ((Φ ^ t) X) := fun t X ↦ by
    induction t with
    | zero => simp [vecX]
    | succ t ih => rw [pow_succ', ← mulVec_mulVec, ih, hstep, pow_succ', mul_apply_eq_comp]
  have hschur : (∀ X : Matrix nx nx ℝ, Tendsto (fun t : ℕ ↦ (Φ ^ t) X) atTop (𝓝 0)) ↔
      MΦ.IsSchurStable := by
    rw [isSchurStable_iff]
    refine ⟨fun h ↦ tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦ ?_,
      fun h X ↦ tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_⟩
    · refine (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (h (single q.1 q.2 (1 : ℝ))) p.1) p.2).congr
        fun t ↦ ?_
      have hv := congr_fun (hpow t (single q.1 q.2 (1 : ℝ))) p
      have hs : vecX (single q.1 q.2 (1 : ℝ)) = Pi.single q 1 := by
        ext ⟨r, c⟩; simp [vecX, single_apply, Pi.single_apply, Prod.ext_iff, eq_comm]
      rw [hs, mulVec_single] at hv; simpa [vecX, col_apply] using hv.symm
    · have hmv : Tendsto (fun t : ℕ ↦ ((MΦ ^ t) *ᵥ vecX X) (i, j)) atTop (𝓝 0) := by
        simp only [mulVec, dotProduct]
        exact tendsto_finset_sum_zero Finset.univ fun q _ ↦ by
          simpa using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h (i, j)) q).mul_const (vecX X q)
      exact hmv.congr fun t ↦ congr_fun (hpow t X) (i, j)
  rw [hschur, isSchurStable_iff_exists_mulVec_norm_bound]
  refine ⟨fun ⟨C, hC, γ, hγ, hbnd⟩ ↦ ⟨C, hC, γ, hγ, fun t X ↦ ?_⟩,
    fun ⟨C, hC, γ, hγ, hbnd⟩ ↦ ⟨C, hC, γ, hγ, fun t v ↦ ?_⟩⟩
  · have h := hbnd t (vecX X); rwa [hpow, hnorm, hnorm] at h
  · have hv : vecX (matV v) = v := by ext ⟨i, j⟩; rfl
    have h := hbnd t (matV v); rwa [← hnorm ((Φ ^ t) (matV v)), ← hpow, ← hnorm (matV v), hv] at h
/-- Infinite-horizon **generalized Lyapunov series solution**. -/
noncomputable def multLyapunovSol (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    (W : Matrix nw nw ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (K : Matrix nu nx ℝ) :
    Matrix nx nx ℝ :=
  ∑' t : ℕ,
    (((policyMomentAdj K).comp (multMomentAdj A B W)) ^ t) (policyMomentAdj K (augCostMatrix Q R))
/-- Definitional formula for `Matrix.multLyapunovSol`. -/
theorem multLyapunovSol_def (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    (W : Matrix nw nw ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (K : Matrix nu nx ℝ) :
    multLyapunovSol A B W Q R K = ∑' t : ℕ,
      (((policyMomentAdj K).comp (multMomentAdj A B W)) ^ t)
        (policyMomentAdj K (augCostMatrix Q R)) := rfl

section MeanSquareProperties
variable {A : nw → Matrix nx nx ℝ} {B : nw → Matrix nx nu ℝ}
  {W : Matrix nw nw ℝ} {K : Matrix nu nx ℝ}
@[simp, grind =] lemma isMeanSquareStable_iff :
    IsMeanSquareStable A B W K ↔ ∀ X : Matrix nx nx ℝ,
      Tendsto (fun t : ℕ ↦ (((multMomentOp A B W).comp (policyMomentMap K)) ^ t) X) atTop (𝓝 0) :=
  Iff.rfl
/-- **Adjoint characterization of mean-square stability**. -/
theorem isMeanSquareStable_iff_adjoint_tendsto :
    IsMeanSquareStable A B W K ↔ ∀ P : Matrix nx nx ℝ,
      Tendsto (fun t : ℕ ↦ (((policyMomentAdj K).comp (multMomentAdj A B W)) ^ t) P) atTop (𝓝 0) :=
  ⟨fun h P ↦ tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      have hcont : Continuous (fun Y : Matrix nx nx ℝ ↦ (Y * P).trace) :=
        LinearMap.continuous_of_finiteDimensional (traceLinearMap nx ℝ ℝ ∘ₗ LinearMap.mulRight ℝ P)
      have hlim := (hcont.tendsto 0).comp (h (single j i (1 : ℝ)))
      rw [Matrix.zero_mul, trace_zero] at hlim
      refine hlim.congr fun t ↦ ?_
      change ((((multMomentOp A B W).comp (policyMomentMap K)) ^ t) (single j i 1) * P).trace = _
      rw [← trace_mul_pow_policyMomentAdj_comp_multMomentAdj, trace_single_mul, one_smul],
    fun h X ↦ tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      have hcont : Continuous (fun Y : Matrix nx nx ℝ ↦ (X * Y).trace) :=
        LinearMap.continuous_of_finiteDimensional (traceLinearMap nx ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ X)
      have hlim := (hcont.tendsto 0).comp (h (single j i (1 : ℝ)))
      rw [Matrix.mul_zero, trace_zero] at hlim
      refine hlim.congr fun t ↦ ?_
      change (X * ((((policyMomentAdj K).comp (multMomentAdj A B W)) ^ t) (single j i 1))).trace = _
      rw [trace_mul_pow_policyMomentAdj_comp_multMomentAdj, trace_mul_single,
        MulOpposite.op_one, one_smul]⟩
/-- Adjoint closed-loop power decay under `IsMeanSquareStable`. -/
theorem IsMeanSquareStable.tendsto_adjoint_pow (hK : IsMeanSquareStable A B W K)
    (P : Matrix nx nx ℝ) :
    Tendsto (fun t : ℕ ↦ (((policyMomentAdj K).comp (multMomentAdj A B W)) ^ t) P) atTop (𝓝 0) :=
  isMeanSquareStable_iff_adjoint_tendsto.mp hK P
/-- **Exponential Frobenius-norm contraction characterization of mean-square stability**. -/
theorem isMeanSquareStable_iff_exists_frobenius_bound :
    IsMeanSquareStable A B W K ↔ ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ (t : ℕ) (X : Matrix nx nx ℝ),
      ‖(((multMomentOp A B W).comp (policyMomentMap K)) ^ t) X‖ ≤ C * γ ^ t * ‖X‖ :=
  forall_tendsto_pow_zero_iff_exists_frobenius_bound _
/-- Exponential Frobenius-norm decay of adjoint closed-loop powers under `IsMeanSquareStable`. -/
theorem IsMeanSquareStable.exists_adjoint_frobenius_bound (hK : IsMeanSquareStable A B W K) :
    ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ (t : ℕ) (P : Matrix nx nx ℝ),
      ‖(((policyMomentAdj K).comp (multMomentAdj A B W)) ^ t) P‖ ≤ C * γ ^ t * ‖P‖ :=
  (forall_tendsto_pow_zero_iff_exists_frobenius_bound _).mp hK.tendsto_adjoint_pow
/-- Unconditional summability of primal closed-loop iterates under `IsMeanSquareStable`. -/
theorem IsMeanSquareStable.summable_pow_apply (hK : IsMeanSquareStable A B W K)
    (X : Matrix nx nx ℝ) :
    Summable (fun t : ℕ ↦ (((multMomentOp A B W).comp (policyMomentMap K)) ^ t) X) := by
  obtain ⟨C, _, γ, hγ, hbnd⟩ := isMeanSquareStable_iff_exists_frobenius_bound.mp hK
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left (C * ‖X‖))
    fun t ↦ (hbnd t X).trans_eq (by ring)
/-- Unconditional summability of adjoint closed-loop iterates under `IsMeanSquareStable`. -/
theorem IsMeanSquareStable.summable_adjoint_pow_apply (hK : IsMeanSquareStable A B W K)
    (Y : Matrix nx nx ℝ) :
    Summable (fun t : ℕ ↦ (((policyMomentAdj K).comp (multMomentAdj A B W)) ^ t) Y) := by
  obtain ⟨C, _, γ, hγ, hbnd⟩ := hK.exists_adjoint_frobenius_bound
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left (C * ‖Y‖))
    fun t ↦ (hbnd t Y).trans_eq (by ring)
/-- Under `IsMeanSquareStable`, `LinearMap.id - (policyMomentAdj K).comp (multMomentAdj A B W)`
upgrades to a `LinearEquiv` with Neumann-series inverse. -/
noncomputable def IsMeanSquareStable.lyapunovLinearEquiv (hK : IsMeanSquareStable A B W K) :
    Matrix nx nx ℝ ≃ₗ[ℝ] Matrix nx nx ℝ where
  toLinearMap := LinearMap.id - (policyMomentAdj K).comp (multMomentAdj A B W)
  invFun Y := ∑' t : ℕ, (((policyMomentAdj K).comp (multMomentAdj A B W)) ^ t) Y
  left_inv P := by
    let Ψ := (policyMomentAdj K).comp (multMomentAdj A B W)
    let L : Matrix nx nx ℝ →ₗ[ℝ] Matrix nx nx ℝ := LinearMap.id - Ψ
    have htele : ∀ N : ℕ, (∑ t ∈ Finset.range N, (Ψ ^ t) (L P)) = P - (Ψ ^ N) P := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]; dsimp [L]; rw [map_sub, ← mul_apply_eq_comp, ← pow_succ]
        abel
    exact tendsto_nhds_unique ((hK.summable_adjoint_pow_apply (L P)).hasSum.tendsto_sum_nat.congr
      htele) (by simpa using tendsto_const_nhds.sub (hK.tendsto_adjoint_pow P))
  right_inv Y := by
    let Ψ := (policyMomentAdj K).comp (multMomentAdj A B W)
    let L : Matrix nx nx ℝ →ₗ[ℝ] Matrix nx nx ℝ := LinearMap.id - Ψ
    have hL := ((LinearMap.continuous_of_finiteDimensional L).tendsto _).comp
      (hK.summable_adjoint_pow_apply Y).hasSum.tendsto_sum_nat
    have htele : ∀ N : ℕ, L (∑ t ∈ Finset.range N, (Ψ ^ t) Y) = Y - (Ψ ^ N) Y := fun N ↦ by
      rw [map_sum]
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]; dsimp [L]; rw [pow_succ', mul_apply_eq_comp]; abel
    exact tendsto_nhds_unique (hL.congr htele)
      (by simpa using tendsto_const_nhds.sub (hK.tendsto_adjoint_pow Y))
@[simp] theorem IsMeanSquareStable.lyapunovLinearEquiv_apply (hK : IsMeanSquareStable A B W K)
    (P : Matrix nx nx ℝ) :
    hK.lyapunovLinearEquiv P = P - policyMomentAdj K (multMomentAdj A B W P) := rfl
@[simp] theorem IsMeanSquareStable.lyapunovLinearEquiv_symm_apply (hK : IsMeanSquareStable A B W K)
    (Y : Matrix nx nx ℝ) : hK.lyapunovLinearEquiv.symm Y =
      ∑' t : ℕ, (((policyMomentAdj K).comp (multMomentAdj A B W)) ^ t) Y := rfl
/-- Summability of the series defining `multLyapunovSol` under `IsMeanSquareStable`. -/
theorem IsMeanSquareStable.summable_multLyapunovSol (hK : IsMeanSquareStable A B W K)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) :
    Summable (fun t : ℕ ↦
      (((policyMomentAdj K).comp (multMomentAdj A B W)) ^ t)
        (policyMomentAdj K (augCostMatrix Q R))) := hK.summable_adjoint_pow_apply _
/-- `HasSum` convergence to `multLyapunovSol A B W Q R K` under `IsMeanSquareStable`. -/
theorem IsMeanSquareStable.hasSum_multLyapunovSol (hK : IsMeanSquareStable A B W K)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) :
    HasSum (fun t : ℕ ↦
      (((policyMomentAdj K).comp (multMomentAdj A B W)) ^ t)
        (policyMomentAdj K (augCostMatrix Q R))) (multLyapunovSol A B W Q R K) :=
  (hK.summable_multLyapunovSol Q R).hasSum
/-- Resolvent identity `hK.lyapunovLinearEquiv.symm (π_K^* H) = multLyapunovSol`. -/
theorem IsMeanSquareStable.lyapunovLinearEquiv_symm_augCostMatrix (hK : IsMeanSquareStable A B W K)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) :
    hK.lyapunovLinearEquiv.symm (policyMomentAdj K (augCostMatrix Q R)) =
      multLyapunovSol A B W Q R K := rfl
/-- `multLyapunovSol A B W Q R K` solves the generalized Lyapunov equation. -/
theorem IsMeanSquareStable.multLyapunovSol_eq (hK : IsMeanSquareStable A B W K)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) :
    multLyapunovSol A B W Q R K = policyMomentAdj K
      (augCostMatrix Q R + multMomentAdj A B W (multLyapunovSol A B W Q R K)) := by
  have hinv := hK.lyapunovLinearEquiv.apply_symm_apply (policyMomentAdj K (augCostMatrix Q R))
  rw [lyapunovLinearEquiv_symm_augCostMatrix, lyapunovLinearEquiv_apply] at hinv
  rw [map_add, ← hinv, sub_add_cancel]
/-- Uniqueness of solutions to the generalized Lyapunov equation under `IsMeanSquareStable`. -/
theorem IsMeanSquareStable.eq_multLyapunovSol_of_eq {Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ}
    {P : Matrix nx nx ℝ} (hK : IsMeanSquareStable A B W K)
    (hP : P = policyMomentAdj K (augCostMatrix Q R + multMomentAdj A B W P)) :
    P = multLyapunovSol A B W Q R K := by
  apply hK.lyapunovLinearEquiv.injective
  rw [lyapunovLinearEquiv_apply, ← hK.lyapunovLinearEquiv_symm_augCostMatrix Q R,
    LinearEquiv.apply_symm_apply]
  conv_lhs => enter [1]; rw [hP]
  rw [map_add, add_sub_cancel_right]
/-- Infinite-horizon quadratic cost evaluation `(X₀ * multLyapunovSol A B W Q R K).trace`. -/
theorem IsMeanSquareStable.trace_mul_multLyapunovSol (hK : IsMeanSquareStable A B W K)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (X₀ : Matrix nx nx ℝ) :
    (X₀ * multLyapunovSol A B W Q R K).trace = ∑' t : ℕ,
      (augCostMatrix Q R *
        policyMomentMap K ((((multMomentOp A B W).comp (policyMomentMap K)) ^ t) X₀)).trace := by
  let ψ : Matrix nx nx ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (traceLinearMap nx ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ X₀)
  refine (ψ.hasSum (hK.hasSum_multLyapunovSol Q R)).tsum_eq.symm.trans (tsum_congr fun t ↦ ?_)
  change (X₀ * ((((policyMomentAdj K).comp (multMomentAdj A B W)) ^ t)
    (policyMomentAdj K (augCostMatrix Q R)))).trace = _
  rw [trace_mul_pow_policyMomentAdj_comp_multMomentAdj, ← trace_policyMomentMap_mul, trace_mul_comm]
private lemma posSemidef_pow_policyMomentAdj_comp_multMomentAdj (hW : W.PosSemidef)
    (t : ℕ) {Y : Matrix nx nx ℝ} (hY : Y.PosSemidef) :
    ((((policyMomentAdj K).comp (multMomentAdj A B W)) ^ t) Y).PosSemidef := by
  induction t generalizing Y with
  | zero => simpa using hY
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, LinearMap.comp_apply]
    exact ((ih hY).multMomentAdj A B hW).policyMomentAdj K
private lemma posSemidef_pow_multMomentOp_comp_policyMomentMap (hW : W.PosSemidef)
    (t : ℕ) {X : Matrix nx nx ℝ} (hX : X.PosSemidef) :
    ((((multMomentOp A B W).comp (policyMomentMap K)) ^ t) X).PosSemidef := by
  induction t generalizing X with
  | zero => simpa using hX
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, LinearMap.comp_apply]
    exact ((ih hX).policyMomentMap K).multMomentOp A B hW
private lemma posSemidef_tsum_adjoint_pow_sub_self {Y : Matrix nx nx ℝ}
    (hK : IsMeanSquareStable A B W K) (hW : W.PosSemidef) (hY : Y.PosSemidef) :
    ((∑' t : ℕ, (((policyMomentAdj K).comp (multMomentAdj A B W)) ^ t) Y) - Y).PosSemidef := by
  set Ψ := (policyMomentAdj K).comp (multMomentAdj A B W)
  have hlim : Tendsto (fun N : ℕ ↦ (∑ t ∈ Finset.range (N + 1), (Ψ ^ t) Y) - Y)
      atTop (𝓝 ((∑' t : ℕ, (Ψ ^ t) Y) - Y)) :=
    ((hK.summable_adjoint_pow_apply Y).hasSum.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
  rw [Finset.sum_range_succ', pow_zero, one_apply_eq_self, add_sub_cancel_right]
  exact posSemidef_sum (Finset.range N) fun t _ ↦
    posSemidef_pow_policyMomentAdj_comp_multMomentAdj hW (t + 1) hY
/-- Positive semidefiniteness of `multLyapunovSol` when `W, Q, R` are `PosSemidef`. -/
theorem IsMeanSquareStable.posSemidef_multLyapunovSol {Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ}
    (hK : IsMeanSquareStable A B W K) (hW : W.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosSemidef) :
    (multLyapunovSol A B W Q R K).PosSemidef := by
  have hY : (policyMomentAdj K (augCostMatrix Q R)).PosSemidef :=
    (hQ.augCostMatrix hR).policyMomentAdj K
  have h := hY.add (posSemidef_tsum_adjoint_pow_sub_self hK hW hY)
  rwa [add_sub_cancel, ← multLyapunovSol_def] at h
/-- Strict positive definiteness of `multLyapunovSol` when `W.PosSemidef`, `Q.PosDef`,
and `R.PosSemidef`. -/
theorem IsMeanSquareStable.posDef_multLyapunovSol {Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ}
    (hK : IsMeanSquareStable A B W K) (hW : W.PosSemidef) (hQ : Q.PosDef) (hR : R.PosSemidef) :
    (multLyapunovSol A B W Q R K).PosDef := by
  have hY : (policyMomentAdj K (augCostMatrix Q R)).PosDef := by
    rw [policyMomentAdj_augCostMatrix]
    exact hQ.add_posSemidef (posSemidef_transpose_mul_mul_real K hR)
  rw [multLyapunovSol_def]
  exact posDef_of_posDef_of_posSemidef_sub hY
    (posSemidef_tsum_adjoint_pow_sub_self hK hW hY.posSemidef)
end MeanSquareProperties

private def krausPathProd (F : nw → Matrix nx nx ℝ) : (t : ℕ) → (Fin t → nw) → Matrix nx nx ℝ
  | 0, _ => 1
  | t + 1, ω => F (ω 0) * krausPathProd F t (fun s ↦ ω s.succ)
private lemma pow_kraus_eq_sum_krausPathProd (F : nw → Matrix nx nx ℝ)
    (Φ : Matrix nx nx ℝ →ₗ[ℝ] Matrix nx nx ℝ) (hΦ : ∀ X, Φ X = ∑ k : nw, F k * X * (F k)ᵀ)
    (t : ℕ) (X : Matrix nx nx ℝ) :
    (Φ ^ t) X = ∑ ω : Fin t → nw, krausPathProd F t ω * X * (krausPathProd F t ω)ᵀ := by
  induction t generalizing X with
  | zero =>
    rw [pow_zero, one_apply_eq_self, Finset.univ_unique, Finset.sum_singleton]
    dsimp [krausPathProd]; rw [Matrix.one_mul, transpose_one, Matrix.mul_one]
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, hΦ]
    have hstep : ∀ k : nw,
        F k * (∑ ω : Fin t → nw, krausPathProd F t ω * X * (krausPathProd F t ω)ᵀ) * (F k)ᵀ =
          ∑ ω : Fin t → nw, (F k * krausPathProd F t ω) * X * (F k * krausPathProd F t ω)ᵀ :=
      fun k ↦ by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_; rw [transpose_mul]; simp only [Matrix.mul_assoc]
    simp_rw [hstep]
    rw [← Fintype.sum_prod_type', ← (Fin.consEquiv (fun _ : Fin (t + 1) ↦ nw)).sum_comp]
    exact Finset.sum_congr rfl fun ⟨_, _⟩ _ ↦ rfl
private lemma abs_mul_single_mul_transpose_le (H : Matrix nx nx ℝ) (a b i j : nx) :
    |(H * single a b (1 : ℝ) * Hᵀ) i j| ≤
      ((H * (1 : Matrix nx nx ℝ) * Hᵀ) i i + (H * (1 : Matrix nx nx ℝ) * Hᵀ) j j) / 2 := by
  have hs : single a b (1 : ℝ) = vecMulVec (Pi.single a 1) (Pi.single b 1) :=
    Matrix.ext fun r c ↦ by
      dsimp [vecMulVec_apply]
      rcases eq_or_ne r a with rfl | hr <;> rcases eq_or_ne c b with rfl | hc
      · simp
      · simp [hc, hc.symm]
      · simp [hr, hr.symm]
      · simp [hr, hr.symm]
  have hentry : (H * single a b (1 : ℝ) * Hᵀ) i j = H i a * H j b := by
    rw [hs, mul_vecMulVec_mul_transpose]; simp [vecMulVec_apply, mulVec_single, col_apply]
  have hdiag : ∀ r c : nx, H r c ^ 2 ≤ (H * (1 : Matrix nx nx ℝ) * Hᵀ) r r := fun r c ↦ by
    rw [Matrix.mul_one]; simp only [Matrix.mul_apply, transpose_apply, ← sq]
    exact Finset.single_le_sum (fun d _ ↦ sq_nonneg (H r d)) (Finset.mem_univ c)
  have habs : 2 * |H i a * H j b| ≤ H i a ^ 2 + H j b ^ 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|H i a| - |H j b|), sq_abs (H i a), sq_abs (H j b)]
  rw [hentry]; linarith [hdiag i a, hdiag j b]
/-- **Generalized Lyapunov sufficiency theorem**: if `W.PosSemidef` and there exists `P.PosDef`
satisfying `(P - policyMomentAdj K (multMomentAdj A B W P)).PosDef`, then `(A, B, W, K)` is
mean-square stable. -/
theorem isMeanSquareStable_of_posDef_lyapunov {A : nw → Matrix nx nx ℝ}
    {B : nw → Matrix nx nu ℝ} {W : Matrix nw nw ℝ} {K : Matrix nu nx ℝ} {P : Matrix nx nx ℝ}
    (hW : W.PosSemidef) (hP : P.PosDef)
    (hΔ : (P - policyMomentAdj K (multMomentAdj A B W P)).PosDef) :
    IsMeanSquareStable A B W K := by
  set Φ := (multMomentOp A B W).comp (policyMomentMap K)
  set Ψ := (policyMomentAdj K).comp (multMomentAdj A B W)
  set Δ := P - Ψ P
  have hnorm_sq : ∀ x : nx → ℝ, ‖(WithLp.toLp 2 x : EuclideanSpace ℝ nx)‖ ^ 2 = x ⬝ᵥ x :=
    fun x ↦ by simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  obtain ⟨α, β, hα_pos, hβ_pos, hP_bds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ P) continuous_const fun _ ↦ hP
  obtain ⟨μ, _, hμ_pos, _, hΔ_bds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ Δ) continuous_const fun _ ↦ hΔ
  have hα : ∀ x : nx → ℝ, α * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P *ᵥ x) := fun x ↦ by
    simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hP_bds () (WithLp.toLp 2 x)).1
  have hβ : ∀ x : nx → ℝ, x ⬝ᵥ (P *ᵥ x) ≤ β * (x ⬝ᵥ x) := fun x ↦ by
    simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hP_bds () (WithLp.toLp 2 x)).2
  have hμ : ∀ x : nx → ℝ, μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Δ *ᵥ x) := fun x ↦ by
    simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hΔ_bds () (WithLp.toLp 2 x)).1
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  have hP_lo : (P - α • (1 : Matrix nx nx ℝ)).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (hPsymm.sub (isSymm_one.smul α))) fun x ↦ ?_
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]; linarith [hα x]
  let r : ℝ := max 0 (1 - μ / β)
  have hr0 : 0 ≤ r := le_max_left 0 _
  have hr1 : r < 1 := max_lt zero_lt_one (by linarith [div_pos hμ_pos hβ_pos])
  have hr_step : (r • P - Ψ P).PosSemidef := by
    have hΨsymm : (Ψ P).IsSymm :=
      (hPsymm.multMomentAdj A B hW.isHermitian.isSymm).policyMomentAdj K
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr ((hPsymm.smul r).sub hΨsymm)) fun x ↦ ?_
    rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have h1 : (1 - μ / β) * (x ⬝ᵥ (P *ᵥ x)) ≤ r * (x ⬝ᵥ (P *ᵥ x)) :=
      mul_le_mul_of_nonneg_right (le_max_right 0 _)
        (by simpa using hP.posSemidef.dotProduct_mulVec_nonneg x)
    have h2 : (μ / β) * (x ⬝ᵥ (P *ᵥ x)) ≤ μ * (x ⬝ᵥ x) := by
      have hm := mul_le_mul_of_nonneg_left (hβ x) (div_nonneg hμ_pos.le hβ_pos.le)
      have hc : (μ / β) * (β * (x ⬝ᵥ x)) = μ * (x ⬝ᵥ x) := by field_simp [hβ_pos.ne']
      rwa [hc] at hm
    have h3 : x ⬝ᵥ (Δ *ᵥ x) = x ⬝ᵥ (P *ᵥ x) - x ⬝ᵥ (Ψ P *ᵥ x) := by
      dsimp [Δ]; rw [sub_mulVec, dotProduct_sub]
    linarith [hμ x]
  have hr_pow : ∀ t : ℕ, ((r ^ t) • P - (Ψ ^ t) P).PosSemidef := fun t ↦ by
    induction t with
    | zero => simpa using PosSemidef.zero
    | succ t ih =>
      have hsplit : (r ^ (t + 1)) • P - (Ψ ^ (t + 1)) P =
          (r ^ t) • (r • P - Ψ P) + Ψ ((r ^ t) • P - (Ψ ^ t) P) := by
        rw [pow_succ, mul_smul, smul_sub, map_sub, map_smul, pow_succ', mul_apply_eq_comp]; abel
      rw [hsplit]
      exact (hr_step.smul (pow_nonneg hr0 t)).add ((ih.multMomentAdj A B hW).policyMomentAdj K)
  have hdiag_tendsto : ∀ i : nx,
      Tendsto (fun t : ℕ ↦ ((Φ ^ t) (1 : Matrix nx nx ℝ)) i i) atTop (𝓝 0) := fun i ↦ by
    have hbound : ∀ t : ℕ, ((Φ ^ t) (1 : Matrix nx nx ℝ)) i i ≤ (P.trace / α) * r ^ t := fun t ↦ by
      have hXt : ((Φ ^ t) (1 : Matrix nx nx ℝ)).PosSemidef :=
        posSemidef_pow_multMomentOp_comp_policyMomentMap hW t PosSemidef.one
      have hii_le : ((Φ ^ t) (1 : Matrix nx nx ℝ)) i i ≤ ((Φ ^ t) (1 : Matrix nx nx ℝ)).trace := by
        simp only [trace, diag_apply]
        exact Finset.single_le_sum (fun j _ ↦ @PosSemidef.diag_nonneg _ _ _ _ _ _ hXt j)
          (Finset.mem_univ i)
      have htr_lo : 0 ≤ ((P - α • (1 : Matrix nx nx ℝ)) * (Φ ^ t) 1).trace :=
        hP_lo.trace_mul_nonneg hXt
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, smul_eq_mul,
        sub_nonneg] at htr_lo
      have hduality : (P * (Φ ^ t) (1 : Matrix nx nx ℝ)).trace = ((Ψ ^ t) P).trace := by
        rw [trace_mul_comm, ← trace_mul_pow_policyMomentAdj_comp_multMomentAdj, Matrix.one_mul]
      have htr_hi : ((Ψ ^ t) P).trace ≤ r ^ t * P.trace := by
        have h0 := (hr_pow t).trace_nonneg
        rwa [trace_sub, trace_smul, smul_eq_mul, sub_nonneg] at h0
      have hdiv := mul_le_mul_of_nonneg_left (by linarith : α * ((Φ ^ t) 1).trace ≤ r ^ t * P.trace)
        (inv_nonneg.mpr hα_pos.le)
      have hl : α⁻¹ * (α * ((Φ ^ t) (1 : Matrix nx nx ℝ)).trace) = ((Φ ^ t) 1).trace := by
        field_simp [hα_pos.ne']
      have hr_eq : α⁻¹ * (r ^ t * P.trace) = (P.trace / α) * r ^ t := by field_simp [hα_pos.ne']
      rw [hl, hr_eq] at hdiv; exact hii_le.trans hdiv
    refine squeeze_zero (fun t ↦ (posSemidef_pow_multMomentOp_comp_policyMomentMap hW t
        PosSemidef.one).diag_nonneg) hbound ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (P.trace / α)
  obtain ⟨G, hG⟩ := exists_kraus_multMomentOp A B hW
  let F : nw → Matrix nx nx ℝ := fun k ↦ G k * fromRows 1 K
  have hΦ_kraus : ∀ X, Φ X = ∑ k : nw, F k * X * (F k)ᵀ := fun X ↦ by
    rw [LinearMap.comp_apply, policyMomentMap_apply, hG]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [F]; rw [transpose_mul]
    simp only [Matrix.mul_assoc]
  have hsingle_tendsto : ∀ a b : nx,
      Tendsto (fun t : ℕ ↦ (Φ ^ t) (single a b (1 : ℝ))) atTop (𝓝 0) := fun a b ↦ by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hbnd : ∀ t : ℕ, |((Φ ^ t) (single a b (1 : ℝ))) i j| ≤
        (((Φ ^ t) (1 : Matrix nx nx ℝ)) i i + ((Φ ^ t) (1 : Matrix nx nx ℝ)) j j) / 2 := fun t ↦ by
      let Eab : Matrix nx nx ℝ := single a b 1
      let I0 : Matrix nx nx ℝ := 1
      change |((Φ ^ t) Eab) i j| ≤ (((Φ ^ t) I0) i i + ((Φ ^ t) I0) j j) / 2
      rw [pow_kraus_eq_sum_krausPathProd F Φ hΦ_kraus t Eab,
        pow_kraus_eq_sum_krausPathProd F Φ hΦ_kraus t I0]
      simp only [Matrix.sum_apply, ← Finset.sum_add_distrib, Finset.sum_div]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun ω _ ↦ abs_mul_single_mul_transpose_le _ a b i j)
    have hrhs : Tendsto (fun t : ℕ ↦
        (((Φ ^ t) (1 : Matrix nx nx ℝ)) i i + ((Φ ^ t) (1 : Matrix nx nx ℝ)) j j) / 2)
        atTop (𝓝 0) := by simpa using ((hdiag_tendsto i).add (hdiag_tendsto j)).div_const 2
    have habs := squeeze_zero (fun _ ↦ abs_nonneg _) hbnd hrhs
    simpa [Pi.zero_apply] using
      (tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs))
  intro X
  have hlin : ∀ t : ℕ, (Φ ^ t) X = ∑ q : nx × nx, X q.1 q.2 • (Φ ^ t) (single q.1 q.2 (1 : ℝ)) :=
    fun t ↦ by
      conv_lhs => rw [matrix_eq_sum_prod_single X]
      rw [map_sum]; exact Finset.sum_congr rfl fun q _ ↦ map_smul _ _ _
  refine (tendsto_finset_sum_zero Finset.univ fun q _ ↦ ?_).congr fun t ↦ (hlin t).symm
  have hq := (hsingle_tendsto q.1 q.2).const_smul (X q.1 q.2); rwa [smul_zero] at hq
/-- **Generalized Lyapunov--Stein theorem**: when `W.PosSemidef`, `(A, B, W, K)` is mean-square
stable iff there exists `P.PosDef` with `(P - policyMomentAdj K (multMomentAdj A B W P)).PosDef`. -/
theorem isMeanSquareStable_iff_exists_posDef_lyapunov {A : nw → Matrix nx nx ℝ}
    {B : nw → Matrix nx nu ℝ} {W : Matrix nw nw ℝ} {K : Matrix nu nx ℝ} (hW : W.PosSemidef) :
    IsMeanSquareStable A B W K ↔ ∃ P : Matrix nx nx ℝ,
      P.PosDef ∧ (P - policyMomentAdj K (multMomentAdj A B W P)).PosDef := by
  refine ⟨fun hK ↦ ⟨multLyapunovSol A B W 1 0 K,
      hK.posDef_multLyapunovSol hW PosDef.one PosSemidef.zero, ?_⟩,
    fun ⟨P, hP, hΔ⟩ ↦ isMeanSquareStable_of_posDef_lyapunov hW hP hΔ⟩
  have heq := hK.lyapunovLinearEquiv.apply_symm_apply (policyMomentAdj K (augCostMatrix 1 0))
  rw [hK.lyapunovLinearEquiv_symm_augCostMatrix, hK.lyapunovLinearEquiv_apply,
    policyMomentAdj_augCostMatrix, Matrix.mul_zero, Matrix.zero_mul, add_zero] at heq
  rw [heq]; exact PosDef.one
end MeanSquareStabilityAndLyapunov

/-! ### Quadratic Q-function completion of squares, greedy gain, and generalized Riccati step -/

section GreedyGain
variable {nx nu : Type*} [Fintype nu] [DecidableEq nu]
/-- **Greedy feedback gain** $G(\Theta) = -\Theta_{uu}^{-1} \Theta_{ux}$. -/
noncomputable def greedyGain (Θ : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) : Matrix nu nx ℝ :=
  -(blockUU Θ)⁻¹ * blockUX Θ
/-- Definitional formula for `Matrix.greedyGain`. -/
theorem greedyGain_def (Θ : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) :
    greedyGain Θ = -(blockUU Θ)⁻¹ * blockUX Θ := rfl
@[simp, grind =] lemma greedyGain_apply (Θ : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) (i : nu) (j : nx) :
    greedyGain Θ i j = (-(blockUU Θ)⁻¹ * blockUX Θ) i j := rfl
/-- Left multiplication `blockUU Θ * greedyGain Θ = -blockUX Θ` when `IsUnit (blockUU Θ)`. -/
theorem blockUU_mul_greedyGain {Θ : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ} (hU : IsUnit (blockUU Θ)) :
    blockUU Θ * greedyGain Θ = -blockUX Θ := by
  rw [greedyGain_def, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hU), Matrix.one_mul]
/-- Right multiplication `(greedyGain Θ)ᵀ * blockUU Θ = -(blockUX Θ)ᵀ` when `Θ.IsSymm`. -/
theorem transpose_greedyGain_mul_blockUU {Θ : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ} (hΘ : Θ.IsSymm)
    (hU : IsUnit (blockUU Θ)) : (greedyGain Θ)ᵀ * blockUU Θ = -(blockUX Θ)ᵀ := by
  have htr := congrArg Matrix.transpose (blockUU_mul_greedyGain hU)
  rwa [transpose_mul, hΘ.blockUU.eq, transpose_neg] at htr
variable [Fintype nx] [DecidableEq nx]
/-- **Exact matrix completion of squares** for `policyMomentAdj K Θ` when `Θ.IsSymm` and
`IsUnit (blockUU Θ)`. -/
theorem policyMomentAdj_eq_completion_of_squares {Θ : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ}
    (hΘ : Θ.IsSymm) (hU : IsUnit (blockUU Θ)) (K : Matrix nu nx ℝ) :
    policyMomentAdj K Θ = (blockXX Θ - (blockUX Θ)ᵀ * (blockUU Θ)⁻¹ * blockUX Θ) +
      (K - greedyGain Θ)ᵀ * blockUU Θ * (K - greedyGain Θ) := by
  have hUG : blockUU Θ * greedyGain Θ = -blockUX Θ := blockUU_mul_greedyGain hU
  have hGTU : (greedyGain Θ)ᵀ * blockUU Θ = -(blockUX Θ)ᵀ := transpose_greedyGain_mul_blockUU hΘ hU
  rw [hΘ.policyMomentAdj_eq K, transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc (Kᵀ) (blockUU Θ) (greedyGain Θ),
    hUG, Matrix.mul_neg, hGTU, Matrix.neg_mul, Matrix.neg_mul]
  rw [greedyGain_def, Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc]; abel
/-- Evaluating `policyMomentAdj` at `greedyGain Θ` yields the Schur complement. -/
theorem policyMomentAdj_greedyGain {Θ : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ} (hΘ : Θ.IsSymm)
    (hU : IsUnit (blockUU Θ)) : policyMomentAdj (greedyGain Θ) Θ =
      blockXX Θ - (blockUX Θ)ᵀ * (blockUU Θ)⁻¹ * blockUX Θ := by
  rw [policyMomentAdj_eq_completion_of_squares hΘ hU (greedyGain Θ), sub_self, transpose_zero,
    Matrix.zero_mul, Matrix.zero_mul, add_zero]
/-- **Greedy Q-function trace minimization** over all `K` for every `X.PosSemidef`. -/
theorem trace_mul_policyMomentMap_greedyGain_le {Θ : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ}
    {X : Matrix nx nx ℝ} (hΘ : Θ.IsSymm) (hUU : (blockUU Θ).PosDef) (hX : X.PosSemidef)
    (K : Matrix nu nx ℝ) :
    (Θ * policyMomentMap (greedyGain Θ) X).trace ≤ (Θ * policyMomentMap K X).trace := by
  rw [trace_mul_policyMomentMap, trace_mul_policyMomentMap,
    policyMomentAdj_eq_completion_of_squares hΘ hUU.isUnit K,
    policyMomentAdj_greedyGain hΘ hUU.isUnit, Matrix.add_mul, trace_add]
  exact le_add_of_nonneg_right
    ((posSemidef_transpose_mul_mul_real (K - greedyGain Θ) hUU.posSemidef).trace_mul_nonneg hX)
/-- **Unique greedy Q-function minimizer** when `X.PosDef`: equality iff `K = greedyGain Θ`. -/
theorem trace_mul_policyMomentMap_eq_greedyGain_iff {Θ : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ}
    {X : Matrix nx nx ℝ} (hΘ : Θ.IsSymm) (hUU : (blockUU Θ).PosDef) (hX : X.PosDef)
    (K : Matrix nu nx ℝ) :
    (Θ * policyMomentMap K X).trace = (Θ * policyMomentMap (greedyGain Θ) X).trace ↔
      K = greedyGain Θ := by
  refine ⟨fun heq ↦ ?_, fun hK ↦ by rw [hK]⟩
  set D := K - greedyGain Θ
  set M := Dᵀ * blockUU Θ * D
  have hM_psd : M.PosSemidef := posSemidef_transpose_mul_mul_real D hUU.posSemidef
  have htr0 : (M * X).trace = 0 := by
    rw [trace_mul_policyMomentMap, trace_mul_policyMomentMap,
      policyMomentAdj_eq_completion_of_squares hΘ hUU.isUnit K,
      policyMomentAdj_greedyGain hΘ hUU.isUnit, Matrix.add_mul, trace_add] at heq; linarith
  have hMX : M * X = 0 := (hM_psd.trace_mul_eq_zero_iff hX.posSemidef).mp htr0
  have hM0 : M = 0 := by
    have hdet : IsUnit X.det := (isUnit_iff_isUnit_det X).mp hX.isUnit
    calc M = M * (X * X⁻¹) := by rw [mul_nonsing_inv X hdet, Matrix.mul_one]
      _ = (M * X) * X⁻¹ := (Matrix.mul_assoc M X X⁻¹).symm
      _ = 0 := by rw [hMX, Matrix.zero_mul]
  have hD0 : D = 0 := by
    ext i j
    have hv : (Pi.single j (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single j 1) = 0 := by rw [hM0]; simp
    have hquad : (D *ᵥ Pi.single j 1) ⬝ᵥ (blockUU Θ *ᵥ (D *ᵥ Pi.single j 1)) = 0 := by
      dsimp [M] at hv
      rwa [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec _ Dᵀ, vecMul_transpose] at hv
    have hDv : D *ᵥ Pi.single j 1 = 0 := hUU.mulVec_injective
      (by simpa using hUU.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using hquad))
    simpa [mulVec_single, mul_one] using congr_fun hDv i
  exact sub_eq_zero.mp hD0
end GreedyGain

section MultRiccati
variable {nx nu nw : Type*} [Fintype nx] [Fintype nu] [Fintype nw]
omit [Fintype nu] in
/-- Strict positive definiteness of `blockUU (augCostMatrix Q R + multMomentAdj A B W P)`. -/
theorem posDef_blockUU_augCostMatrix_add_multMomentAdj [Finite nu]
    (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ) (Q : Matrix nx nx ℝ)
    {W : Matrix nw nw ℝ} {R : Matrix nu nu ℝ} {P : Matrix nx nx ℝ}
    (hW : W.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef) :
    (blockUU (augCostMatrix Q R + multMomentAdj A B W P)).PosDef := by
  rw [blockUU_add, blockUU_augCostMatrix]; exact hR.add_posSemidef (hP.multMomentAdj A B hW).blockUU
/-- **Q-function temporal-difference trace identity** along any Lyapunov solution `P`. -/
theorem trace_augCostMatrix_eq_qFunction_temporal_diff [DecidableEq nx]
    {A : nw → Matrix nx nx ℝ} {B : nw → Matrix nx nu ℝ} {W : Matrix nw nw ℝ}
    {Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} {K : Matrix nu nx ℝ} {P : Matrix nx nx ℝ}
    (hP : P = policyMomentAdj K (augCostMatrix Q R + multMomentAdj A B W P))
    (Z : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) :
    (augCostMatrix Q R * Z).trace =
      ((augCostMatrix Q R + multMomentAdj A B W P) * Z).trace -
        ((augCostMatrix Q R + multMomentAdj A B W P) *
          policyMomentMap K (multMomentOp A B W Z)).trace := by
  rw [trace_mul_policyMomentMap, ← hP, trace_mul_multMomentOp, Matrix.add_mul, trace_add,
    add_sub_cancel_right]
variable [DecidableEq nu]
/-- **Generalized multiplicative-noise discrete-time Riccati operator**. -/
noncomputable def multRiccatiStep (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    (W : Matrix nw nw ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (P : Matrix nx nx ℝ) :
    Matrix nx nx ℝ :=
  Q + blockXX (multMomentAdj A B W P) -
    (blockUX (multMomentAdj A B W P))ᵀ *
      (R + blockUU (multMomentAdj A B W P))⁻¹ * blockUX (multMomentAdj A B W P)
/-- Definitional formula for `Matrix.multRiccatiStep`. -/
theorem multRiccatiStep_def (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    (W : Matrix nw nw ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (P : Matrix nx nx ℝ) :
    multRiccatiStep A B W Q R P = Q + blockXX (multMomentAdj A B W P) -
      (blockUX (multMomentAdj A B W P))ᵀ *
        (R + blockUU (multMomentAdj A B W P))⁻¹ * blockUX (multMomentAdj A B W P) := rfl
@[simp, grind =] lemma multRiccatiStep_apply (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    (W : Matrix nw nw ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (P : Matrix nx nx ℝ)
    (i j : nx) : multRiccatiStep A B W Q R P i j =
      (Q + blockXX (multMomentAdj A B W P) - (blockUX (multMomentAdj A B W P))ᵀ *
        (R + blockUU (multMomentAdj A B W P))⁻¹ * blockUX (multMomentAdj A B W P)) i j := rfl
/-- Formula for `greedyGain (augCostMatrix Q R + multMomentAdj A B W P)`. -/
@[grind =] theorem greedyGain_augCostMatrix_add_multMomentAdj
    (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ) (W : Matrix nw nw ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (P : Matrix nx nx ℝ) :
    greedyGain (augCostMatrix Q R + multMomentAdj A B W P) =
      -(R + blockUU (multMomentAdj A B W P))⁻¹ * blockUX (multMomentAdj A B W P) := by
  rw [greedyGain_def, blockUU_add, blockUU_augCostMatrix, blockUX_add, blockUX_augCostMatrix,
    zero_add]
/-- Evaluating `policyMomentAdj (greedyGain Θ) Θ` at `Θ = augCostMatrix Q R + multMomentAdj A B W P`
recovers `multRiccatiStep A B W Q R P`. -/
theorem policyMomentAdj_greedyGain_augCostMatrix_add_multMomentAdj [DecidableEq nx]
    (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    {W : Matrix nw nw ℝ} {Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} {P : Matrix nx nx ℝ}
    (hW : W.PosSemidef) (hQ : Q.IsSymm) (hR : R.PosDef) (hP : P.PosSemidef) :
    policyMomentAdj (greedyGain (augCostMatrix Q R + multMomentAdj A B W P))
      (augCostMatrix Q R + multMomentAdj A B W P) = multRiccatiStep A B W Q R P := by
  have hΘsymm : (augCostMatrix Q R + multMomentAdj A B W P).IsSymm :=
    (hQ.augCostMatrix hR.isHermitian.isSymm).add
      (hP.isHermitian.isSymm.multMomentAdj A B hW.isHermitian.isSymm)
  have hUU := posDef_blockUU_augCostMatrix_add_multMomentAdj A B Q hW hR hP
  rw [policyMomentAdj_greedyGain hΘsymm hUU.isUnit, blockXX_add, blockXX_augCostMatrix,
    blockUX_add, blockUX_augCostMatrix, zero_add, blockUU_add, blockUU_augCostMatrix,
    multRiccatiStep_def]
/-- Positive semidefiniteness of `multRiccatiStep A B W Q R P`. -/
theorem posSemidef_multRiccatiStep (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    {W : Matrix nw nw ℝ} {Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} {P : Matrix nx nx ℝ}
    (hW : W.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef) :
    (multRiccatiStep A B W Q R P).PosSemidef := by
  classical
  rw [← policyMomentAdj_greedyGain_augCostMatrix_add_multMomentAdj A B hW hQ.isHermitian.isSymm
    hR hP]
  exact ((hQ.augCostMatrix hR.posSemidef).add (hP.multMomentAdj A B hW)).policyMomentAdj _
/-- Strict positive definiteness of `multRiccatiStep A B W Q R P` when `Q.PosDef`. -/
theorem posDef_multRiccatiStep (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    {W : Matrix nw nw ℝ} {Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} {P : Matrix nx nx ℝ}
    (hW : W.PosSemidef) (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosSemidef) :
    (multRiccatiStep A B W Q R P).PosDef := by
  classical
  rw [← policyMomentAdj_greedyGain_augCostMatrix_add_multMomentAdj A B hW hQ.isHermitian.isSymm
    hR hP]
  exact ((hQ.augCostMatrix hR).add_posSemidef (hP.multMomentAdj A B hW)).policyMomentAdj _
/-- **Loewner monotonicity of `multRiccatiStep`**. -/
theorem posSemidef_multRiccatiStep_sub_multRiccatiStep
    (A : nw → Matrix nx nx ℝ) (B : nw → Matrix nx nu ℝ)
    {W : Matrix nw nw ℝ} {Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} {P₁ P₂ : Matrix nx nx ℝ}
    (hW : W.PosSemidef) (hQ : Q.IsSymm) (hR : R.PosDef) (hP₁ : P₁.PosSemidef)
    (hP₂₁ : (P₂ - P₁).PosSemidef) :
    (multRiccatiStep A B W Q R P₂ - multRiccatiStep A B W Q R P₁).PosSemidef := by
  classical
  have hP₂ : P₂.PosSemidef := by have h := hP₁.add hP₂₁; rwa [add_sub_cancel] at h
  let Θ₁ := augCostMatrix Q R + multMomentAdj A B W P₁
  let Θ₂ := augCostMatrix Q R + multMomentAdj A B W P₂
  have hΘ₁symm : Θ₁.IsSymm :=
    (hQ.augCostMatrix hR.isHermitian.isSymm).add
      (hP₁.isHermitian.isSymm.multMomentAdj A B hW.isHermitian.isSymm)
  have hUU₁ : (blockUU Θ₁).PosDef := posDef_blockUU_augCostMatrix_add_multMomentAdj A B Q hW hR hP₁
  have hR₂ := policyMomentAdj_greedyGain_augCostMatrix_add_multMomentAdj A B hW hQ hR hP₂
  have hR₁ := policyMomentAdj_greedyGain_augCostMatrix_add_multMomentAdj A B hW hQ hR hP₁
  have hcomp₁ : policyMomentAdj (greedyGain Θ₂) Θ₁ = multRiccatiStep A B W Q R P₁ +
      (greedyGain Θ₂ - greedyGain Θ₁)ᵀ * blockUU Θ₁ * (greedyGain Θ₂ - greedyGain Θ₁) := by
    rw [policyMomentAdj_eq_completion_of_squares hΘ₁symm hUU₁.isUnit (greedyGain Θ₂),
      ← policyMomentAdj_greedyGain hΘ₁symm hUU₁.isUnit, hR₁]
  have hsub_map : policyMomentAdj (greedyGain Θ₂) (multMomentAdj A B W (P₂ - P₁)) =
      policyMomentAdj (greedyGain Θ₂) Θ₂ - policyMomentAdj (greedyGain Θ₂) Θ₁ := by
    have hdiff_Θ : Θ₂ - Θ₁ = multMomentAdj A B W (P₂ - P₁) := by
      change (augCostMatrix Q R + _) - (augCostMatrix Q R + _) = _
      rw [add_sub_add_left_eq_sub, ← map_sub]
    rw [← hdiff_Θ, map_sub]
  have hdiff : multRiccatiStep A B W Q R P₂ - multRiccatiStep A B W Q R P₁ =
      policyMomentAdj (greedyGain Θ₂) (multMomentAdj A B W (P₂ - P₁)) +
        (greedyGain Θ₂ - greedyGain Θ₁)ᵀ * blockUU Θ₁ * (greedyGain Θ₂ - greedyGain Θ₁) := by
    change policyMomentAdj (greedyGain Θ₂) Θ₂ = _ at hR₂
    rw [hsub_map, hR₂, hcomp₁]; abel
  rw [hdiff]
  exact ((hP₂₁.multMomentAdj A B hW).policyMomentAdj (greedyGain Θ₂)).add
    (posSemidef_transpose_mul_mul_real (greedyGain Θ₂ - greedyGain Θ₁) hUU₁.posSemidef)

section PolicyImprovement
variable [DecidableEq nx] {A : nw → Matrix nx nx ℝ} {B : nw → Matrix nx nu ℝ}
  {W : Matrix nw nw ℝ} {Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} {K : Matrix nu nx ℝ}
omit [Fintype nu] [DecidableEq nx] [DecidableEq nu] in
private noncomputable abbrev qMat (P : Matrix nx nx ℝ) : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ :=
  augCostMatrix Q R + multMomentAdj A B W P
private lemma policy_improvement_lyapunov_decomp (hK : IsMeanSquareStable A B W K)
    (hW : W.PosSemidef) (hQ : Q.PosDef) (hR : R.PosDef) :
    let PK := multLyapunovSol A B W Q R K
    let ΘK := @qMat _ _ _ _ _ A B W Q R PK
    PK.PosDef ∧ (blockUU ΘK).PosDef ∧
      PK - policyMomentAdj (greedyGain ΘK) (multMomentAdj A B W PK) =
        policyMomentAdj (greedyGain ΘK) (augCostMatrix Q R) +
          (K - greedyGain ΘK)ᵀ * blockUU ΘK * (K - greedyGain ΘK) := by
  have hPK : (multLyapunovSol A B W Q R K).PosDef := hK.posDef_multLyapunovSol hW hQ hR.posSemidef
  have hΘsymm : (@qMat _ _ _ _ _ A B W Q R (multLyapunovSol A B W Q R K)).IsSymm :=
    (hQ.isHermitian.isSymm.augCostMatrix hR.isHermitian.isSymm).add
      (hPK.isHermitian.isSymm.multMomentAdj A B hW.isHermitian.isSymm)
  have hUUK := posDef_blockUU_augCostMatrix_add_multMomentAdj A B Q hW hR hPK.posSemidef
  have hlyap := hK.multLyapunovSol_eq Q R
  change multLyapunovSol A B W Q R K = policyMomentAdj K (@qMat _ _ _ _ _ A B W Q R _) at hlyap
  rw [policyMomentAdj_eq_completion_of_squares hΘsymm hUUK.isUnit K,
    ← policyMomentAdj_greedyGain hΘsymm hUUK.isUnit] at hlyap
  have hexp := map_add
    (policyMomentAdj (greedyGain (@qMat _ _ _ _ _ A B W Q R (multLyapunovSol A B W Q R K))))
    (augCostMatrix Q R) (multMomentAdj A B W (multLyapunovSol A B W Q R K))
  refine ⟨hPK, hUUK, ?_⟩
  conv_lhs => enter [1]; rw [hlyap]
  change policyMomentAdj (greedyGain _) (augCostMatrix Q R + multMomentAdj A B W _) + _ - _ = _
  rw [hexp]; abel
/-- **Policy improvement stability**: under `W.PosSemidef`, `Q.PosDef`, `R.PosDef`, and
`IsMeanSquareStable A B W K`, the greedy gain update is also mean-square stabilizing. -/
theorem IsMeanSquareStable.isMeanSquareStable_greedyGain (hK : IsMeanSquareStable A B W K)
    (hW : W.PosSemidef) (hQ : Q.PosDef) (hR : R.PosDef) :
    IsMeanSquareStable A B W
      (greedyGain (augCostMatrix Q R + multMomentAdj A B W (multLyapunovSol A B W Q R K))) := by
  obtain ⟨hPK, hUUK, hdec⟩ := policy_improvement_lyapunov_decomp hK hW hQ hR
  refine isMeanSquareStable_of_posDef_lyapunov hW hPK ?_; rw [hdec]
  refine PosDef.add_posSemidef ?_ (posSemidef_transpose_mul_mul_real _ hUUK.posSemidef)
  rw [policyMomentAdj_augCostMatrix]
  exact hQ.add_posSemidef (posSemidef_transpose_mul_mul_real _ hR.posSemidef)
/-- **Monotone value decrease under greedy policy improvement**. -/
theorem IsMeanSquareStable.posSemidef_multLyapunovSol_sub_greedyGain
    (hK : IsMeanSquareStable A B W K) (hW : W.PosSemidef) (hQ : Q.PosDef) (hR : R.PosDef) :
    (multLyapunovSol A B W Q R K - multLyapunovSol A B W Q R
      (greedyGain (augCostMatrix Q R + multMomentAdj A B W (multLyapunovSol A B W Q R K)))
        ).PosSemidef := by
  obtain ⟨_, hUUK, hdec⟩ := policy_improvement_lyapunov_decomp hK hW hQ hR
  let PK := multLyapunovSol A B W Q R K
  let ΘK := @qMat _ _ _ _ _ A B W Q R PK
  let Knext := greedyGain ΘK
  have hKnext : IsMeanSquareStable A B W Knext := hK.isMeanSquareStable_greedyGain hW hQ hR
  let Pnext := multLyapunovSol A B W Q R Knext
  have hlyapNext : Pnext = policyMomentAdj Knext (augCostMatrix Q R) +
      policyMomentAdj Knext (multMomentAdj A B W Pnext) := by
    simpa [map_add] using hKnext.multLyapunovSol_eq Q R
  let gap : Matrix nx nx ℝ := (K - Knext)ᵀ * blockUU ΘK * (K - Knext)
  have hgap_psd : gap.PosSemidef := posSemidef_transpose_mul_mul_real (K - Knext) hUUK.posSemidef
  have hres : hKnext.lyapunovLinearEquiv (PK - Pnext) = gap := by
    rw [IsMeanSquareStable.lyapunovLinearEquiv_apply, map_sub, map_sub]
    have h1 : PK - policyMomentAdj Knext (multMomentAdj A B W PK) =
        policyMomentAdj Knext (augCostMatrix Q R) + gap := hdec
    have h2 : Pnext - policyMomentAdj Knext (multMomentAdj A B W Pnext) =
        policyMomentAdj Knext (augCostMatrix Q R) := sub_eq_of_eq_add hlyapNext
    calc PK - Pnext - (policyMomentAdj Knext (multMomentAdj A B W PK) -
            policyMomentAdj Knext (multMomentAdj A B W Pnext))
        = (PK - policyMomentAdj Knext (multMomentAdj A B W PK)) -
            (Pnext - policyMomentAdj Knext (multMomentAdj A B W Pnext)) := by abel
      _ = gap := by rw [h1, h2]; abel
  have heq : PK - Pnext = hKnext.lyapunovLinearEquiv.symm gap := by
    rw [← hres, LinearEquiv.symm_apply_apply]
  change (PK - Pnext).PosSemidef; rw [heq, IsMeanSquareStable.lyapunovLinearEquiv_symm_apply]
  have h := hgap_psd.add (posSemidef_tsum_adjoint_pow_sub_self hKnext hW hgap_psd)
  rwa [add_sub_cancel] at h
end PolicyImprovement
end MultRiccati

/-! ### Deterministic single-mode (`nw = Unit`, `W = 1`) LQR recovery -/

section DeterministicRecovery
variable {nx nu : Type*} [Fintype nx] [Fintype nu]
/-- For `nw = Unit` and `W = 1`, `greedyGain` recovers `-Matrix.lqrGain A B R P`. -/
theorem greedyGain_unit_one_eq_neg_lqrGain [DecidableEq nu]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ)
    (P : Matrix nx nx ℝ) :
    greedyGain (augCostMatrix Q R + multMomentAdj (fun _ : Unit ↦ A) (fun _ : Unit ↦ B) 1 P) =
      -lqrGain A B R P := by
  rw [greedyGain_augCostMatrix_add_multMomentAdj, blockUU_multMomentAdj, blockUX_multMomentAdj]
  simp [lqrGain_def, lqrControlHessian_def, Matrix.neg_mul]
/-- For `nw = Unit`, `W = 1`, and symmetric `P`, `multRiccatiStep` recovers `Matrix.riccatiStep`. -/
theorem multRiccatiStep_unit_one_eq_riccatiStep [DecidableEq nu]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ)
    {P : Matrix nx nx ℝ} (hP : P.IsSymm) :
    multRiccatiStep (fun _ : Unit ↦ A) (fun _ : Unit ↦ B) 1 Q R P = riccatiStep A B Q R P := by
  rw [multRiccatiStep_def, blockXX_multMomentAdj, blockUX_multMomentAdj, blockUU_multMomentAdj]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Matrix.one_apply_eq,
    one_smul]
  have htr : (Bᵀ * P * A)ᵀ = Aᵀ * P * B := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hP.eq, Matrix.mul_assoc]
  rw [htr, riccatiStep_def, lqrControlHessian_def]
/-- For `nw = Unit` and `W = 1`, `IsMeanSquareStable` iff `(A + B * K).IsSchurStable`. -/
theorem isMeanSquareStable_unit_one_iff_isSchurStable [DecidableEq nx]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (K : Matrix nu nx ℝ) :
    IsMeanSquareStable (fun _ : Unit ↦ A) (fun _ : Unit ↦ B) 1 K ↔ (A + B * K).IsSchurStable := by
  set M := A + B * K
  have hpow : ∀ (t : ℕ) (X : Matrix nx nx ℝ),
      ((((multMomentOp (fun _ : Unit ↦ A) (fun _ : Unit ↦ B) 1).comp (policyMomentMap K)) ^ t) X) =
        (M ^ t) * X * ((M ^ t)ᵀ) := fun t X ↦ by
    induction t generalizing X with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, multMomentOp_comp_policyMomentMap_apply]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        Matrix.one_apply_eq, one_smul]
      change M * ((M ^ t) * X * (M ^ t)ᵀ) * Mᵀ = (M ^ (t + 1)) * X * (M ^ (t + 1))ᵀ
      rw [pow_succ' M t, transpose_mul]; simp only [Matrix.mul_assoc]
  rw [isMeanSquareStable_iff]
  refine ⟨fun h ↦ isSchurStable_iff.mpr ?_, fun h X ↦ ?_⟩
  · refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have h1 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (h 1) i) i
    have hsq : Tendsto (fun t : ℕ ↦ ((M ^ t) i j) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun t ↦ ?_) h1
      rw [hpow t 1, Matrix.mul_one]; simp only [Matrix.mul_apply, transpose_apply, ← sq]
      exact Finset.single_le_sum (fun c _ ↦ sq_nonneg ((M ^ t) i c)) (Finset.mem_univ j)
    have habs : Tendsto (fun t : ℕ ↦ |(M ^ t) i j|) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
      rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun t ↦ Real.sqrt_sq_eq_abs _
    simpa [Pi.zero_apply] using
      (tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs))
  · have htr : Tendsto (fun t : ℕ ↦ (M ^ t)ᵀ) atTop (𝓝 0) :=
      (isSchurStable_iff.mp h.transpose).congr fun t ↦ (transpose_pow M t).symm
    have hM := isSchurStable_iff.mp h
    simpa using ((hM.mul_const X).mul htr).congr fun t ↦ (hpow t X).symm
end DeterministicRecovery

/-! ### Concrete `Fin 2` multiplicative-noise benchmarks (positive & negative witnesses) -/

section ConcreteBenchmarks
/-- Coupled two-mode state transition family on `Fin 2`. -/
noncomputable def multBenchmarkA : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => of fun i j ↦ match i, j with
      | 0, 0 => 1 / 2 | 0, 1 => 1 / 4 | 1, 0 => 0 | 1, 1 => 1 / 2
  | 1 => of fun i j ↦ match i, j with
      | 0, 0 => 1 / 4 | 0, 1 => 1 / 16 | 1, 0 => 0 | 1, 1 => 1 / 4
/-- Two-mode input matrix family on `Fin 2`: $B_0 = I_2$ and $B_1 = \frac{1}{4} I_2$. -/
noncomputable def multBenchmarkB : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1 | 1 => (1 / 4 : ℝ) • 1
/-- Coupled stabilizing feedback gain on `Fin 2`. -/
noncomputable def multBenchmarkGain : Matrix (Fin 2) (Fin 2) ℝ :=
  of fun i j ↦ match i, j with
    | 0, 0 => -1 / 4 | 0, 1 => -1 / 4 | 1, 0 => 0 | 1, 1 => -1 / 4
/-- Positive-definite generalized Lyapunov certificate at $P = I_2$ for `multBenchmark`. -/
theorem posDef_lyapunov_multBenchmark :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
      policyMomentAdj multBenchmarkGain
        (multMomentAdj multBenchmarkA multBenchmarkB 1 1)).PosDef := by
  have heq : (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      policyMomentAdj multBenchmarkGain (multMomentAdj multBenchmarkA multBenchmarkB 1 1) =
      (231 / 256 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    change (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      ((policyMomentAdj multBenchmarkGain).comp
        (multMomentAdj multBenchmarkA multBenchmarkB 1)) 1 = _
    rw [policyMomentAdj_comp_multMomentAdj_apply]; ext i j; fin_cases i <;> fin_cases j
    all_goals simp [Fin.sum_univ_two, Matrix.mul_apply, Function.swap, multBenchmarkA,
      multBenchmarkB, multBenchmarkGain]
    all_goals norm_num
  rw [heq]; exact PosDef.one.smul (by norm_num)
/-- Mean-square stability of `(multBenchmarkA, multBenchmarkB, 1, multBenchmarkGain)`. -/
theorem isMeanSquareStable_multBenchmark :
    IsMeanSquareStable multBenchmarkA multBenchmarkB 1 multBenchmarkGain :=
  isMeanSquareStable_of_posDef_lyapunov PosSemidef.one PosDef.one posDef_lyapunov_multBenchmark
/-- Strict positive definiteness of `multRiccatiStep` on the coupled `Fin 2` benchmark. -/
theorem posDef_multRiccatiStep_multBenchmark :
    (multRiccatiStep multBenchmarkA multBenchmarkB 1 1 1 1).PosDef :=
  posDef_multRiccatiStep multBenchmarkA multBenchmarkB PosSemidef.one PosDef.one PosDef.one
    PosSemidef.one
/-- Deterministic Schur stability of `multBenchmarkA 0`. -/
theorem isSchurStable_multBenchmarkA_zero : (multBenchmarkA 0).IsSchurStable := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  have hP : P.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hQ : (steinLinearMap (multBenchmarkA 0) P).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr (isSymm_steinLinearMap _ hP.isHermitian.isSymm)) fun x hx ↦ ?_
    have hquad : star x ⬝ᵥ (steinLinearMap (multBenchmarkA 0) P *ᵥ x) =
        (3 / 4) * x 0 ^ 2 - (1 / 4) * x 0 * x 1 + (23 / 16) * x 1 ^ 2 := by
      simp [steinLinearMap_apply, dotProduct, mulVec, Fin.sum_univ_two, Matrix.mul_apply,
        multBenchmarkA, P]; ring
    rw [hquad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h0; exact hx (by ext i; fin_cases i <;> simp [h0])
    rcases hne with h0 | h1
    · have := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg (x 0 - 2 * x 1), sq_nonneg (x 1)]
    · have := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (2 * x 0 - (1 / 4) * x 1), sq_nonneg (x 0)]
  exact isSchurStable_iff_exists_posDef_steinLinearMap.mpr ⟨P, _, hP, hQ, rfl⟩
/-- **Noise-induced destabilization benchmark** under high multiplicative noise variance. -/
theorem not_isMeanSquareStable_multBenchmark_highNoise :
    (diagonal ![1, (16 : ℝ)]).PosSemidef ∧
      ¬ IsMeanSquareStable multBenchmarkA multBenchmarkB (diagonal ![1, (16 : ℝ)]) 0 := by
  refine ⟨PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num, fun hstab ↦ ?_⟩
  let E00 : Matrix (Fin 2) (Fin 2) ℝ := single 0 0 1
  set Φ := (multMomentOp multBenchmarkA multBenchmarkB (diagonal ![1, (16 : ℝ)])).comp
    (policyMomentMap (0 : Matrix (Fin 2) (Fin 2) ℝ))
  have hstep : Φ E00 = (5 / 4 : ℝ) • E00 := by
    change ((multMomentOp multBenchmarkA multBenchmarkB (diagonal ![1, (16 : ℝ)])).comp
      (policyMomentMap (0 : Matrix (Fin 2) (Fin 2) ℝ))) E00 = _
    rw [multMomentOp_comp_policyMomentMap_apply]; ext i j; fin_cases i <;> fin_cases j
    all_goals simp [Fin.sum_univ_two, Matrix.mul_apply, Function.swap, multBenchmarkA,
      multBenchmarkB, E00]
    norm_num
  have hpow : ∀ t : ℕ, (Φ ^ t) E00 = ((5 / 4 : ℝ) ^ t) • E00 := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hstep, smul_smul, pow_succ]
  have hlim00 : Tendsto (fun t : ℕ ↦ ((Φ ^ t) E00) 0 0) atTop (𝓝 0) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hstab E00) 0) 0
  have hpow00 : Tendsto (fun t : ℕ ↦ (5 / 4 : ℝ) ^ t) atTop (𝓝 0) :=
    hlim00.congr fun t ↦ by simp [hpow t, E00]
  linarith [ge_of_tendsto hpow00 (Eventually.of_forall fun _ ↦ one_le_pow₀ (by norm_num))]
end ConcreteBenchmarks
end Matrix
