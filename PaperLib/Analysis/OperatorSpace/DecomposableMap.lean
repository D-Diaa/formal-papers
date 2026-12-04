module

public import PaperLib.Analysis.OperatorSpace.Choi

import PaperLib.Analysis.OperatorSpace.BipartiteSeparability
import PaperLib.Analysis.OperatorSpace.BipartiteSchur
import PaperLib.Analysis.OperatorSpace.RankFiveSeparability
import PaperLib.Analysis.OperatorSpace.RankFourSeparability
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Positive, Completely Copositive, and Decomposable Matrix Maps

Finite-dimensional operator-algebraic theory of positive, completely positive, completely
copositive, and decomposable complex-linear maps $\Phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$,
together with Størmer–Woronowicz low-dimensional decomposability and Choi's $3 \times 3$
indecomposable counterexample:

1. **Definitions and Choi/Kraus characterizations**: `CStarMatrix.IsPositiveMap`,
   `CStarMatrix.IsCompletelyPositiveMap`, `CStarMatrix.IsCompletelyCopositiveMap`, and
   `CStarMatrix.IsDecomposableMap`, characterized via positivity of the Choi matrix $C_\Phi$,
   positivity of the partial transpose $(\mathrm{id}_m \otimes \mathrm{T})(C_\Phi)$, Choi-cone
   decompositions $C_\Phi = Q + (\mathrm{id}_m \otimes \mathrm{T})(R)$, and Kraus/transpose-Kraus
   operator sums, along with the `Matrix` bridge `CStarMatrix.ofMatrixLinearMap`.
2. **Low-dimensional base cases**: automatic complete positivity (hence decomposability) of
   positive maps whenever the domain or codomain index type is subsingleton (`|m| ≤ 1` or
   `|n| ≤ 1`).
3. **Woronowicz–Størmer Low-Dimensional Decomposability Theorem**: proved under standard Lean
   axioms in `CStarMatrix.woronowicz_positive_isDecomposableMap` for $|m| + |n| \le 5$ (from the
   bipartite PPT separability theorem on $\mathbb{C}^2 \otimes \mathbb{C}^3$ and Hahn–Banach
   Choi-cone duality), together with its combined equivalence corollaries.
4. **Choi's $3 \times 3$ sharpness witness**: explicit construction of Choi's positive linear map
   `CStarMatrix.choiIndecomposableMap` on $M_3(\mathbb{C})$ and proof in Lean under standard Lean
   axioms that it is positive yet not decomposable, extending to all $|m|, |n| \ge 3$.

## Main declarations

- `CStarMatrix.IsPositiveMap`, `CStarMatrix.IsCompletelyPositiveMap`,
  `CStarMatrix.IsCompletelyCopositiveMap`, `CStarMatrix.IsDecomposableMap`: core predicates and
  `_def` / `_iff` unfolding lemmas.
- `CStarMatrix.isCompletelyPositiveMap_iff_choiMatrix_nonneg`,
  `CStarMatrix.isCompletelyCopositiveMap_iff_partialTranspose_choiMatrix_nonneg`,
  `CStarMatrix.isDecomposableMap_iff_choiMatrix_mem`,
  `CStarMatrix.isCompletelyPositiveMap_iff_exists_kraus`,
  `CStarMatrix.isCompletelyCopositiveMap_iff_exists_kraus_transpose`: Choi and Kraus
  characterizations.
- `CStarMatrix.IsCompletelyPositiveMap.isPositiveMap`,
  `CStarMatrix.IsCompletelyCopositiveMap.isPositiveMap`,
  `CStarMatrix.IsDecomposableMap.isPositiveMap`,
  `CStarMatrix.IsCompletelyPositiveMap.isDecomposableMap`,
  `CStarMatrix.IsCompletelyCopositiveMap.isDecomposableMap`,
  `CStarMatrix.IsDecomposableMap.add`, `CStarMatrix.IsDecomposableMap.smul`,
  `CStarMatrix.IsPositiveMap.isSelfAdjoint`: cone closure and adjoint preservation.
- `CStarMatrix.ofMatrixLinearMap`: bridge from `Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ` with `@[simp]`
  equivalences.
- `CStarMatrix.isCompletelyPositiveMap_of_isPositiveMap_of_subsingleton_left`,
  `CStarMatrix.isDecomposableMap_of_isPositiveMap_of_subsingleton_left`,
  `CStarMatrix.isCompletelyPositiveMap_of_isPositiveMap_of_subsingleton_right`,
  `CStarMatrix.isDecomposableMap_of_isPositiveMap_of_subsingleton_right`: subsingleton base cases.
- `CStarMatrix.choiIndecomposableMap`, `CStarMatrix.isPositiveMap_choiIndecomposableMap`,
  `CStarMatrix.not_isDecomposableMap_choiIndecomposableMap`,
  `CStarMatrix.exists_isPositiveMap_not_isDecomposableMap_fin_three`,
  `CStarMatrix.exists_isPositiveMap_not_isDecomposableMap_of_three_le_card`: Choi's $3 \times 3$
  counterexample and its extension to $|m|, |n| \ge 3$.
- `CStarMatrix.woronowicz_positive_isDecomposableMap`,
  `CStarMatrix.isDecomposableMap_of_card_le_one_or_sum_le_five`,
  `CStarMatrix.isPositiveMap_iff_isDecomposableMap_of_sum_le_five`,
  `CStarMatrix.isPositiveMap_iff_isDecomposableMap_of_card_le_one_or_sum_le_five`:
  Størmer–Woronowicz low-dimensional decomposability theorem and equivalence corollaries.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix

namespace CStarMatrix

/-! ### Core definitions and unfolding lemmas -/

section Defs

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A complex-linear map $\Phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is *positive* if it sends
positive elements of `CStarMatrix m m ℂ` to positive elements of `CStarMatrix n n ℂ`. -/
def IsPositiveMap (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) : Prop :=
  ∀ M : CStarMatrix m m ℂ, 0 ≤ M → 0 ≤ Φ M

/-- Definitional unfolding of `CStarMatrix.IsPositiveMap`. -/
theorem isPositiveMap_def (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsPositiveMap Φ ↔ ∀ M : CStarMatrix m m ℂ, 0 ≤ M → 0 ≤ Φ M := Iff.rfl

/-- Characterization of `CStarMatrix.IsPositiveMap` by positivity preservation on all matrices. -/
theorem isPositiveMap_iff (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsPositiveMap Φ ↔ ∀ M : CStarMatrix m m ℂ, 0 ≤ M → 0 ≤ Φ M := Iff.rfl

/-- A complex-linear map $\Phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is *completely positive* if
every matrix amplification $\mathrm{id}_k \otimes \Phi$ preserves positivity. -/
def IsCompletelyPositiveMap (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) : Prop :=
  ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix m m ℂ)), 0 ≤ M → 0 ≤ M.map Φ

/-- Definitional unfolding of `CStarMatrix.IsCompletelyPositiveMap`. -/
theorem isCompletelyPositiveMap_def (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsCompletelyPositiveMap Φ ↔
      ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix m m ℂ)), 0 ≤ M → 0 ≤ M.map Φ :=
  Iff.rfl

/-- Characterization of `CStarMatrix.IsCompletelyPositiveMap` via matrix amplifications. -/
theorem isCompletelyPositiveMap_iff (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsCompletelyPositiveMap Φ ↔
      ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix m m ℂ)), 0 ≤ M → 0 ≤ M.map Φ :=
  Iff.rfl

/-- A complex-linear map $\Phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is *completely copositive* if
its composition $\Phi \circ \mathrm{T}_m$ with matrix transposition is completely positive. -/
def IsCompletelyCopositiveMap (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) : Prop :=
  IsCompletelyPositiveMap (Φ.comp (transposeLinearMap m))

/-- Definitional unfolding of `CStarMatrix.IsCompletelyCopositiveMap`. -/
theorem isCompletelyCopositiveMap_def (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsCompletelyCopositiveMap Φ ↔ IsCompletelyPositiveMap (Φ.comp (transposeLinearMap m)) :=
  Iff.rfl

/-- Characterization of `CStarMatrix.IsCompletelyCopositiveMap` via transposed block matrices. -/
theorem isCompletelyCopositiveMap_iff (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsCompletelyCopositiveMap Φ ↔
      ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix m m ℂ)),
        0 ≤ M → 0 ≤ (M.map (transposeLinearMap m)).map Φ := Iff.rfl

/-- A complex-linear map $\Phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is *decomposable* if it
splits as $\Phi = \Phi_1 + \Phi_2$ with $\Phi_1$ completely positive and $\Phi_2$ completely
copositive. -/
def IsDecomposableMap (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) : Prop :=
  ∃ (Φ₁ Φ₂ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ),
    IsCompletelyPositiveMap Φ₁ ∧ IsCompletelyCopositiveMap Φ₂ ∧ Φ = Φ₁ + Φ₂

/-- Definitional unfolding of `CStarMatrix.IsDecomposableMap`. -/
theorem isDecomposableMap_def (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsDecomposableMap Φ ↔
      ∃ (Φ₁ Φ₂ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ),
        IsCompletelyPositiveMap Φ₁ ∧ IsCompletelyCopositiveMap Φ₂ ∧ Φ = Φ₁ + Φ₂ := Iff.rfl

/-- A map $\Phi$ is decomposable iff $\Phi = \Phi_1 + \Psi_2 \circ \mathrm{T}_m$ for two completely
positive maps $\Phi_1, \Psi_2$. -/
theorem isDecomposableMap_iff (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsDecomposableMap Φ ↔
      ∃ (Φ₁ Ψ₂ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ),
        IsCompletelyPositiveMap Φ₁ ∧ IsCompletelyPositiveMap Ψ₂ ∧
          Φ = Φ₁ + Ψ₂.comp (transposeLinearMap m) := by
  constructor
  · rintro ⟨Φ₁, Φ₂, h₁, h₂, rfl⟩
    refine ⟨Φ₁, Φ₂.comp (transposeLinearMap m), h₁, h₂, ?_⟩
    ext M
    simp [transposeLinearMap_apply]
  · rintro ⟨Φ₁, Ψ₂, h₁, h₂, rfl⟩
    refine ⟨Φ₁, Ψ₂.comp (transposeLinearMap m), h₁, ?_, rfl⟩
    rw [isCompletelyCopositiveMap_def]
    have hcomp : (Ψ₂.comp (transposeLinearMap m)).comp (transposeLinearMap m) = Ψ₂ := by
      ext M
      simp [transposeLinearMap_apply]
    rwa [hcomp]

end Defs

/-! ### Choi and Kraus characterizations -/

section ChoiKraus

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Choi's Theorem**: a complex-linear map $\Phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is
completely positive iff its Choi matrix $C_\Phi \in M_m(M_n(\mathbb{C}))$ is positive. -/
theorem isCompletelyPositiveMap_iff_choiMatrix_nonneg [DecidableEq m]
    (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsCompletelyPositiveMap Φ ↔ 0 ≤ choiMatrix Φ := by
  rw [isCompletelyPositiveMap_def]
  exact forall_map_cstarMatrix_nonneg_iff_choiMatrix_nonneg Φ

/-- **Partial-Transpose Choi Characterization**: $\Phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is
completely copositive iff the partial transpose $(\mathrm{id}_m \otimes \mathrm{T}_n)(C_\Phi)$ of
its Choi matrix is positive. -/
theorem isCompletelyCopositiveMap_iff_partialTranspose_choiMatrix_nonneg [DecidableEq m]
    (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsCompletelyCopositiveMap Φ ↔ 0 ≤ (choiMatrix Φ).map (transposeLinearMap n) := by
  have hflat : blockNonUnitalStarAlgEquiv (choiMatrix (Φ.comp (transposeLinearMap m))) =
      (blockNonUnitalStarAlgEquiv ((choiMatrix Φ).map (transposeLinearMap n))).transpose := by
    ext ⟨i, k⟩ ⟨j, l⟩
    have hstd : (stdBasis i j).transpose = stdBasis j i := by
      ext a b
      simp [stdBasis_apply, and_comm]
    simp [blockNonUnitalStarAlgEquiv_apply, choiMatrix_apply, transposeLinearMap_apply, hstd]
  rw [isCompletelyCopositiveMap_def, isCompletelyPositiveMap_iff_choiMatrix_nonneg,
    ← blockNonUnitalStarAlgEquiv_nonneg_iff, hflat, transpose_nonneg_iff,
    blockNonUnitalStarAlgEquiv_nonneg_iff]

/-- **Choi-Cone Characterization of Decomposability**: $\Phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$
is decomposable iff $C_\Phi = Q + (\mathrm{id}_m \otimes \mathrm{T}_n)(R)$ for positive block
matrices $Q, R \in M_m(M_n(\mathbb{C}))$. -/
theorem isDecomposableMap_iff_choiMatrix_mem [DecidableEq m]
    (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsDecomposableMap Φ ↔
      ∃ Q R : CStarMatrix m m (CStarMatrix n n ℂ),
        0 ≤ Q ∧ 0 ≤ R ∧ choiMatrix Φ = Q + R.map (transposeLinearMap n) := by
  constructor
  · rintro ⟨Φ₁, Φ₂, h₁, h₂, rfl⟩
    refine ⟨choiMatrix Φ₁, (choiMatrix Φ₂).map (transposeLinearMap n),
      (isCompletelyPositiveMap_iff_choiMatrix_nonneg Φ₁).mp h₁,
      (isCompletelyCopositiveMap_iff_partialTranspose_choiMatrix_nonneg Φ₂).mp h₂, ?_⟩
    have hinv : ((choiMatrix Φ₂).map (transposeLinearMap n)).map (transposeLinearMap n) =
        choiMatrix Φ₂ := by
      ext i j k l
      simp [transposeLinearMap_apply]
    rw [hinv, ← choiEquiv_apply, map_add, choiEquiv_apply, choiEquiv_apply]
  · rintro ⟨Q, R, hQ, hR, hC⟩
    let Φ₁ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ := choiEquiv.symm Q
    let Φ₂ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ :=
      choiEquiv.symm (R.map (transposeLinearMap n))
    have hC₁ : choiMatrix Φ₁ = Q := by
      rw [← choiEquiv_apply]
      exact choiEquiv.apply_symm_apply Q
    have hC₂ : choiMatrix Φ₂ = R.map (transposeLinearMap n) := by
      rw [← choiEquiv_apply]
      exact choiEquiv.apply_symm_apply _
    have hC₂T : (choiMatrix Φ₂).map (transposeLinearMap n) = R := by
      rw [hC₂]
      ext i j k l
      simp [transposeLinearMap_apply]
    refine ⟨Φ₁, Φ₂, (isCompletelyPositiveMap_iff_choiMatrix_nonneg Φ₁).mpr (hC₁ ▸ hQ),
      (isCompletelyCopositiveMap_iff_partialTranspose_choiMatrix_nonneg Φ₂).mpr (hC₂T ▸ hR), ?_⟩
    have hsum : Φ₁ + Φ₂ = choiEquiv.symm (Q + R.map (transposeLinearMap n)) :=
      (map_add choiEquiv.symm Q (R.map (transposeLinearMap n))).symm
    rw [hsum, ← hC, ← choiEquiv_apply, choiEquiv.symm_apply_apply]

/-- **Kraus Representation of Completely Positive Maps**: $\Phi$ is completely positive iff
$\Phi(X) = \sum_{s \in m \times n} K_s^* X K_s$ for some
$K : m \times n \to M_{m,n}(\mathbb{C})$. -/
theorem isCompletelyPositiveMap_iff_exists_kraus
    (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsCompletelyPositiveMap Φ ↔
      ∃ K : (m × n) → CStarMatrix m n ℂ,
        ∀ X, Φ X = ∑ s : m × n, (K s).conjTranspose * X * K s := by
  classical
  exact (isCompletelyPositiveMap_iff_choiMatrix_nonneg Φ).trans
    (choiMatrix_nonneg_iff_exists_kraus Φ)

/-- **Kraus Representation of Completely Copositive Maps**: $\Phi$ is completely copositive iff
$\Phi(X) = \sum_{s \in m \times n} K_s^* X^{\mathsf{T}} K_s$ for some
$K : m \times n \to M_{m,n}(\mathbb{C})$. -/
theorem isCompletelyCopositiveMap_iff_exists_kraus_transpose
    (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsCompletelyCopositiveMap Φ ↔
      ∃ K : (m × n) → CStarMatrix m n ℂ,
        ∀ X, Φ X = ∑ s : m × n, (K s).conjTranspose * X.transpose * K s := by
  rw [isCompletelyCopositiveMap_def, isCompletelyPositiveMap_iff_exists_kraus]
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K, fun X ↦ ?_⟩
    simpa [transposeLinearMap_apply] using hK X.transpose
  · rintro ⟨K, hK⟩
    refine ⟨K, fun X ↦ ?_⟩
    simpa [transposeLinearMap_apply] using hK X.transpose

/-- **Kraus Characterization of Decomposable Maps**: $\Phi$ is decomposable iff
$\Phi(X) = \sum_s K_{1,s}^* X K_{1,s} + \sum_s K_{2,s}^* X^{\mathsf{T}} K_{2,s}$. -/
theorem isDecomposableMap_iff_exists_kraus
    (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsDecomposableMap Φ ↔
      ∃ (K₁ K₂ : (m × n) → CStarMatrix m n ℂ),
        ∀ X, Φ X = (∑ s : m × n, (K₁ s).conjTranspose * X * K₁ s) +
          (∑ s : m × n, (K₂ s).conjTranspose * X.transpose * K₂ s) := by
  rw [isDecomposableMap_def]
  constructor
  · rintro ⟨Φ₁, Φ₂, h₁, h₂, rfl⟩
    obtain ⟨K₁, hK₁⟩ := (isCompletelyPositiveMap_iff_exists_kraus Φ₁).mp h₁
    obtain ⟨K₂, hK₂⟩ := (isCompletelyCopositiveMap_iff_exists_kraus_transpose Φ₂).mp h₂
    exact ⟨K₁, K₂, fun X ↦ by simp [hK₁ X, hK₂ X]⟩
  · rintro ⟨K₁, K₂, hK⟩
    let Φ₁ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ := krausLinearMap K₁
    let Φ₂ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ :=
      (krausLinearMap K₂).comp (transposeLinearMap m)
    refine ⟨Φ₁, Φ₂, ?_, ?_, ?_⟩
    · exact (isCompletelyPositiveMap_iff_exists_kraus Φ₁).mpr
        ⟨K₁, fun X ↦ krausLinearMap_apply K₁ X⟩
    · exact (isCompletelyCopositiveMap_iff_exists_kraus_transpose Φ₂).mpr
        ⟨K₂, fun X ↦ by simp [Φ₂, krausLinearMap_apply, transposeLinearMap_apply]⟩
    · ext X i j
      simp [Φ₁, Φ₂, hK X, krausLinearMap_apply, transposeLinearMap_apply]

end ChoiKraus

/-! ### Cone closure properties, composition, and adjoint preservation -/

section Closure

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

/-- The zero map is positive. -/
@[simp]
theorem isPositiveMap_zero :
    IsPositiveMap (0 : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) := fun _ _ ↦ le_rfl

/-- The identity map is positive. -/
@[simp]
theorem isPositiveMap_id :
    IsPositiveMap (LinearMap.id : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix m m ℂ) := fun _ hM ↦ hM

/-- Matrix transposition is positive. -/
@[simp]
theorem isPositiveMap_transposeLinearMap : IsPositiveMap (transposeLinearMap m) :=
  fun M hM ↦ by
    simpa [transposeLinearMap_apply] using (transpose_nonneg_iff (M := M)).mpr hM

/-- The zero map is completely positive. -/
@[simp]
theorem isCompletelyPositiveMap_zero :
    IsCompletelyPositiveMap (0 : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) := fun _ M _ ↦ by
  have hmap : M.map (0 : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) = 0 := by ext; rfl
  exact hmap ▸ le_rfl

/-- The identity map is completely positive. -/
@[simp]
theorem isCompletelyPositiveMap_id :
    IsCompletelyPositiveMap (LinearMap.id : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :=
  fun _ M hM ↦ by
    have hmap : M.map (LinearMap.id : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix m m ℂ) = M := by
      ext; rfl
    exact hmap ▸ hM

/-- The zero map is completely copositive. -/
@[simp]
theorem isCompletelyCopositiveMap_zero :
    IsCompletelyCopositiveMap (0 : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) := by
  rw [isCompletelyCopositiveMap_def, LinearMap.zero_comp]
  exact isCompletelyPositiveMap_zero

/-- Matrix transposition is completely copositive. -/
@[simp]
theorem isCompletelyCopositiveMap_transposeLinearMap :
    IsCompletelyCopositiveMap (transposeLinearMap m) := by
  rw [isCompletelyCopositiveMap_def]
  have hid : (transposeLinearMap m).comp (transposeLinearMap m) = LinearMap.id := by
    ext M
    simp [transposeLinearMap_apply]
  rw [hid]
  exact isCompletelyPositiveMap_id

/-- Every completely positive map is positive. -/
theorem IsCompletelyPositiveMap.isPositiveMap
    {Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ}
    (hΦ : IsCompletelyPositiveMap Φ) : IsPositiveMap Φ := by
  intro M hM
  let M₁ : CStarMatrix (Fin 1) (Fin 1) (CStarMatrix m m ℂ) := ofMatrix fun _ _ ↦ M
  have hM₁ : 0 ≤ M₁ := nonneg_iff_forall_sum_nonneg.mpr fun x ↦ by
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    change 0 ≤ star (x 0) * M * x 0
    exact star_left_conjugate_nonneg hM (x 0)
  have hB : 0 ≤ blockNonUnitalStarAlgEquiv (M₁.map Φ) :=
    (blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr (hΦ 1 M₁ hM₁)
  let e : Fin 1 × n ≃ n :=
    { toFun := Prod.snd
      invFun := fun i ↦ (0, i)
      left_inv := fun ⟨r, _⟩ ↦ by rw [Subsingleton.elim r 0]
      right_inv := fun _ ↦ rfl }
  have heq : reindexₐ ℂ ℂ e (blockNonUnitalStarAlgEquiv (M₁.map Φ)) = Φ M := by
    ext i j; rfl
  exact heq ▸ map_nonneg (reindexₐ ℂ ℂ e) hB

/-- Every completely copositive map is positive. -/
theorem IsCompletelyCopositiveMap.isPositiveMap
    {Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ}
    (hΦ : IsCompletelyCopositiveMap Φ) : IsPositiveMap Φ := by
  intro M hM
  have hpos := (isCompletelyCopositiveMap_def Φ |>.mp hΦ).isPositiveMap
  simpa [transposeLinearMap_apply] using hpos M.transpose ((transpose_nonneg_iff (M := M)).mpr hM)

/-- Every decomposable map is positive. -/
theorem IsDecomposableMap.isPositiveMap
    {Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ}
    (hΦ : IsDecomposableMap Φ) : IsPositiveMap Φ := by
  obtain ⟨Φ₁, Φ₂, h₁, h₂, rfl⟩ := hΦ
  intro M hM
  exact add_nonneg (h₁.isPositiveMap M hM) (h₂.isPositiveMap M hM)

/-- Every completely positive map is decomposable. -/
theorem IsCompletelyPositiveMap.isDecomposableMap
    {Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ}
    (hΦ : IsCompletelyPositiveMap Φ) : IsDecomposableMap Φ :=
  ⟨Φ, 0, hΦ, isCompletelyCopositiveMap_zero, (add_zero Φ).symm⟩

/-- Every completely copositive map is decomposable. -/
theorem IsCompletelyCopositiveMap.isDecomposableMap
    {Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ}
    (hΦ : IsCompletelyCopositiveMap Φ) : IsDecomposableMap Φ :=
  ⟨0, Φ, isCompletelyPositiveMap_zero, hΦ, (zero_add Φ).symm⟩

/-- Sums of positive maps are positive. -/
theorem IsPositiveMap.add {Φ Ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ}
    (hΦ : IsPositiveMap Φ) (hΨ : IsPositiveMap Ψ) : IsPositiveMap (Φ + Ψ) :=
  fun M hM ↦ add_nonneg (hΦ M hM) (hΨ M hM)

/-- Sums of completely positive maps are completely positive. -/
theorem IsCompletelyPositiveMap.add {Φ Ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ}
    (hΦ : IsCompletelyPositiveMap Φ) (hΨ : IsCompletelyPositiveMap Ψ) :
    IsCompletelyPositiveMap (Φ + Ψ) := by
  intro k M hM
  have hmap : M.map (Φ + Ψ) = M.map Φ + M.map Ψ := by ext; rfl
  exact hmap ▸ add_nonneg (hΦ k M hM) (hΨ k M hM)

/-- Sums of completely copositive maps are completely copositive. -/
theorem IsCompletelyCopositiveMap.add {Φ Ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ}
    (hΦ : IsCompletelyCopositiveMap Φ) (hΨ : IsCompletelyCopositiveMap Ψ) :
    IsCompletelyCopositiveMap (Φ + Ψ) := by
  rw [isCompletelyCopositiveMap_def, LinearMap.add_comp]
  exact IsCompletelyPositiveMap.add hΦ hΨ

/-- Sums of decomposable maps are decomposable. -/
theorem IsDecomposableMap.add {Φ Ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ}
    (hΦ : IsDecomposableMap Φ) (hΨ : IsDecomposableMap Ψ) : IsDecomposableMap (Φ + Ψ) := by
  obtain ⟨Φ₁, Φ₂, hΦ₁, hΦ₂, rfl⟩ := hΦ
  obtain ⟨Ψ₁, Ψ₂, hΨ₁, hΨ₂, rfl⟩ := hΨ
  exact ⟨Φ₁ + Ψ₁, Φ₂ + Ψ₂, hΦ₁.add hΨ₁, hΦ₂.add hΨ₂, add_add_add_comm Φ₁ Φ₂ Ψ₁ Ψ₂⟩

/-- Nonnegative real scalar multiples of positive maps are positive. -/
theorem IsPositiveMap.smul {Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ}
    (hΦ : IsPositiveMap Φ) {c : ℝ} (hc : 0 ≤ c) : IsPositiveMap (c • Φ) :=
  fun M hM ↦ smul_nonneg hc (hΦ M hM)

/-- Nonnegative real scalar multiples of completely positive maps are completely positive. -/
theorem IsCompletelyPositiveMap.smul {Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ}
    (hΦ : IsCompletelyPositiveMap Φ) {c : ℝ} (hc : 0 ≤ c) :
    IsCompletelyPositiveMap (c • Φ) := by
  intro k M hM
  have hmap : M.map (c • Φ) = c • M.map Φ := by ext; rfl
  exact hmap ▸ smul_nonneg hc (hΦ k M hM)

/-- Nonnegative real scalar multiples of completely copositive maps are completely copositive. -/
theorem IsCompletelyCopositiveMap.smul {Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ}
    (hΦ : IsCompletelyCopositiveMap Φ) {c : ℝ} (hc : 0 ≤ c) :
    IsCompletelyCopositiveMap (c • Φ) := by
  rw [isCompletelyCopositiveMap_def]
  have hcomp : (c • Φ).comp (transposeLinearMap m) = c • Φ.comp (transposeLinearMap m) := by
    ext M; rfl
  rw [hcomp]
  exact IsCompletelyPositiveMap.smul hΦ hc

/-- Nonnegative real scalar multiples of decomposable maps are decomposable. -/
theorem IsDecomposableMap.smul {Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ}
    (hΦ : IsDecomposableMap Φ) {c : ℝ} (hc : 0 ≤ c) : IsDecomposableMap (c • Φ) := by
  obtain ⟨Φ₁, Φ₂, h₁, h₂, rfl⟩ := hΦ
  exact ⟨c • Φ₁, c • Φ₂, h₁.smul hc, h₂.smul hc, smul_add c Φ₁ Φ₂⟩

/-- Compositions of positive maps are positive. -/
theorem IsPositiveMap.comp {Ψ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix p p ℂ}
    {Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ}
    (hΨ : IsPositiveMap Ψ) (hΦ : IsPositiveMap Φ) : IsPositiveMap (Ψ.comp Φ) :=
  fun M hM ↦ hΨ (Φ M) (hΦ M hM)

/-- Compositions of completely positive maps are completely positive. -/
theorem IsCompletelyPositiveMap.comp {Ψ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix p p ℂ}
    {Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ}
    (hΨ : IsCompletelyPositiveMap Ψ) (hΦ : IsCompletelyPositiveMap Φ) :
    IsCompletelyPositiveMap (Ψ.comp Φ) := by
  intro k M hM
  have hmap : M.map (Ψ.comp Φ) = (M.map Φ).map Ψ := by ext; rfl
  exact hmap ▸ hΨ k (M.map Φ) (hΦ k M hM)

/-- Every positive complex-linear map preserves self-adjointness. -/
theorem IsPositiveMap.isSelfAdjoint
    {Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ}
    (hΦ : IsPositiveMap Φ) {M : CStarMatrix m m ℂ} (hM : IsSelfAdjoint M) :
    IsSelfAdjoint (Φ M) := by
  have hdecomp : M = M⁺ - M⁻ := (CFC.posPart_sub_negPart M hM).symm
  have hpos : IsSelfAdjoint (Φ M⁺) := (hΦ M⁺ (CFC.posPart_nonneg M)).isSelfAdjoint
  have hneg : IsSelfAdjoint (Φ M⁻) := (hΦ M⁻ (CFC.negPart_nonneg M)).isSelfAdjoint
  rw [hdecomp, map_sub]
  exact hpos.sub hneg

end Closure

/-! ### Bridge to `Matrix` linear maps -/

section MatrixBridge

/-- Lift a complex-linear map `Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ` to
`CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ` via `CStarMatrix.ofMatrixₗ`. -/
def ofMatrixLinearMap {m n : Type*} (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ :=
  (ofMatrixₗ (R := ℂ) (m := n) (n := n) (A := ℂ)).toLinearMap.comp
    (Φ.comp (ofMatrixₗ (R := ℂ) (m := m) (n := m) (A := ℂ)).symm.toLinearMap)

/-- Entrywise evaluation of `CStarMatrix.ofMatrixLinearMap`. -/
@[simp, grind =]
theorem ofMatrixLinearMap_apply {m n : Type*} (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (M : CStarMatrix m m ℂ) :
    ofMatrixLinearMap Φ M = ofMatrix (Φ (ofMatrix.symm M)) := rfl

variable {m n : Type*} [Fintype m] [Fintype n]

/-- `ofMatrixLinearMap Φ` is positive iff `Φ` sends positive-semidefinite matrices to
positive-semidefinite matrices. -/
@[simp]
theorem isPositiveMap_ofMatrixLinearMap_iff (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsPositiveMap (ofMatrixLinearMap Φ) ↔
      ∀ A : Matrix m m ℂ, A.PosSemidef → (Φ A).PosSemidef := by
  constructor
  · intro hΦ A hA
    exact nonneg_iff_posSemidef.mp (hΦ (ofMatrix A) (nonneg_iff_posSemidef.mpr hA))
  · intro hΦ M hM
    exact nonneg_iff_posSemidef.mpr (hΦ (ofMatrix.symm M) (nonneg_iff_posSemidef.mp hM))

/-- `ofMatrixLinearMap Φ` is completely positive iff `Φ` admits a Kraus sum representation
$\Phi(A) = \sum_{s \in m \times n} K_s^* A K_s$ in `Matrix`. -/
@[simp]
theorem isCompletelyPositiveMap_ofMatrixLinearMap_iff (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsCompletelyPositiveMap (ofMatrixLinearMap Φ) ↔
      ∃ K : (m × n) → Matrix m n ℂ, ∀ A : Matrix m m ℂ, Φ A = ∑ s : m × n, (K s)ᴴ * A * K s := by
  rw [isCompletelyPositiveMap_iff_exists_kraus]
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨fun s ↦ ofMatrix.symm (K s), fun A ↦ ?_⟩
    have hA := congrArg ofMatrix.symm (hK (ofMatrix A))
    simp only [ofMatrixLinearMap_apply, Equiv.symm_apply_apply] at hA
    rw [hA]
    ext i j
    simp only [ofMatrix_symm_apply, sum_apply, Matrix.sum_apply]
    rfl
  · rintro ⟨K, hK⟩
    refine ⟨fun s ↦ ofMatrix (K s), fun X ↦ ?_⟩
    ext i j
    simp only [ofMatrixLinearMap_apply, ofMatrix_apply, hK (ofMatrix.symm X),
      Matrix.sum_apply, sum_apply]
    rfl

/-- `ofMatrixLinearMap Φ` is completely copositive iff `Φ` admits a transposed Kraus sum
representation $\Phi(A) = \sum_{s \in m \times n} K_s^* A^{\mathsf{T}} K_s$ in `Matrix`. -/
@[simp]
theorem isCompletelyCopositiveMap_ofMatrixLinearMap_iff (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsCompletelyCopositiveMap (ofMatrixLinearMap Φ) ↔
      ∃ K : (m × n) → Matrix m n ℂ,
        ∀ A : Matrix m m ℂ, Φ A = ∑ s : m × n, (K s)ᴴ * Aᵀ * K s := by
  rw [isCompletelyCopositiveMap_iff_exists_kraus_transpose]
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨fun s ↦ ofMatrix.symm (K s), fun A ↦ ?_⟩
    have hA := congrArg ofMatrix.symm (hK (ofMatrix A))
    simp only [ofMatrixLinearMap_apply, Equiv.symm_apply_apply] at hA
    rw [hA]
    ext i j
    simp only [ofMatrix_symm_apply, sum_apply, Matrix.sum_apply]
    rfl
  · rintro ⟨K, hK⟩
    refine ⟨fun s ↦ ofMatrix (K s), fun X ↦ ?_⟩
    ext i j
    simp only [ofMatrixLinearMap_apply, ofMatrix_apply, hK (ofMatrix.symm X),
      Matrix.sum_apply, sum_apply]
    rfl

/-- `ofMatrixLinearMap Φ` is decomposable iff `Φ` splits into a Kraus sum plus a transposed
Kraus sum in `Matrix`. -/
@[simp]
theorem isDecomposableMap_ofMatrixLinearMap_iff (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsDecomposableMap (ofMatrixLinearMap Φ) ↔
      ∃ (K₁ K₂ : (m × n) → Matrix m n ℂ),
        ∀ A : Matrix m m ℂ,
          Φ A = (∑ s : m × n, (K₁ s)ᴴ * A * K₁ s) + (∑ s : m × n, (K₂ s)ᴴ * Aᵀ * K₂ s) := by
  rw [isDecomposableMap_iff_exists_kraus]
  constructor
  · rintro ⟨K₁, K₂, hK⟩
    refine ⟨fun s ↦ ofMatrix.symm (K₁ s), fun s ↦ ofMatrix.symm (K₂ s), fun A ↦ ?_⟩
    have hA := congrArg ofMatrix.symm (hK (ofMatrix A))
    simp only [ofMatrixLinearMap_apply, Equiv.symm_apply_apply] at hA
    rw [hA]
    ext i j
    simp only [ofMatrix_symm_apply, add_apply, Matrix.add_apply, sum_apply, Matrix.sum_apply]
    rfl
  · rintro ⟨K₁, K₂, hK⟩
    refine ⟨fun s ↦ ofMatrix (K₁ s), fun s ↦ ofMatrix (K₂ s), fun X ↦ ?_⟩
    ext i j
    simp only [ofMatrixLinearMap_apply, ofMatrix_apply, hK (ofMatrix.symm X),
      Matrix.add_apply, add_apply, Matrix.sum_apply, sum_apply]
    rfl

end MatrixBridge

/-! ### Base cases: subsingleton domain or codomain -/

section SubsingletonBaseCases

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Every positive complex-linear map out of a subsingleton matrix algebra ($|m| \le 1$) is
completely positive. -/
theorem isCompletelyPositiveMap_of_isPositiveMap_of_subsingleton_left [Subsingleton m]
    (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) (hΦ : IsPositiveMap Φ) :
    IsCompletelyPositiveMap Φ := by
  rcases isEmpty_or_nonempty m with hm | ⟨⟨i₀⟩⟩
  · have : IsEmpty m := hm
    intro k M _
    have hzero : M.map Φ = 0 := by
      ext p q
      have hMpq : M p q = 0 := by
        ext a
        exact isEmptyElim a
      simp [hMpq]
    exact hzero ▸ le_rfl
  · let E₀ : CStarMatrix m m ℂ := ofMatrix fun _ _ ↦ (1 : ℂ)
    have hE₀ : 0 ≤ E₀ := nonneg_iff_forall_sum_nonneg.mpr fun x ↦ by
      have hsum : (∑ i : m, ∑ j : m, star (x i) * E₀ i j * x j) =
          star (∑ i : m, x i) * (∑ j : m, x j) := by
        change (∑ i : m, ∑ j : m, star (x i) * (1 : ℂ) * x j) = _
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_one]
      exact hsum ▸ star_mul_self_nonneg (∑ i : m, x i)
    have hΦE₀ : 0 ≤ Φ E₀ := hΦ E₀ hE₀
    intro k M hM
    let e : Fin k × m ≃ Fin k :=
      { toFun := Prod.fst
        invFun := fun p ↦ (p, i₀)
        left_inv := fun ⟨p, i⟩ ↦ by rw [Subsingleton.elim i i₀]
        right_inv := fun _ ↦ rfl }
    let B : CStarMatrix (Fin k) (Fin k) ℂ := reindexₐ ℂ ℂ e (blockNonUnitalStarAlgEquiv M)
    have hB : 0 ≤ B :=
      map_nonneg (reindexₐ ℂ ℂ e) ((blockNonUnitalStarAlgEquiv_nonneg_iff M).mpr hM)
    obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB
    have hM_eq (p q : Fin k) : M p q = B p q • E₀ := by
      ext i j
      rw [Subsingleton.elim i i₀, Subsingleton.elim j i₀]
      exact (mul_one (M p q i₀ i₀)).symm
    refine nonneg_iff_forall_sum_nonneg.mpr fun x ↦ ?_
    have hquad : (∑ p : Fin k, ∑ q : Fin k, star (x p) * (M.map Φ) p q * x q) =
        ∑ r : Fin k, star (∑ p : Fin k, R r p • x p) * Φ E₀ * (∑ q : Fin k, R r q • x q) := by
      have hterm (p q : Fin k) :
          star (x p) * (M.map Φ) p q * x q =
            ∑ r : Fin k, (star (R r p) * R r q) • (star (x p) * Φ E₀ * x q) := by
        have hBp : B p q = ∑ r : Fin k, star (R r p) * R r q := by
          simpa [mul_apply, star_apply] using congrArg (fun Z ↦ Z p q) hR
        rw [map_apply, hM_eq p q, map_smul, hBp, Finset.sum_smul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [mul_smul_comm, smul_mul_assoc]
      simp_rw [hterm]
      refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      symm
      simp only [star_sum, star_smul, Finset.sum_mul, Finset.mul_sum,
        smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [mul_comm (R r q) (star (R r p))]
    rw [hquad]
    exact Finset.sum_nonneg fun r _ ↦ star_left_conjugate_nonneg hΦE₀ _

/-- Every positive complex-linear map out of a subsingleton matrix algebra ($|m| \le 1$) is
decomposable. -/
theorem isDecomposableMap_of_isPositiveMap_of_subsingleton_left [Subsingleton m]
    (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) (hΦ : IsPositiveMap Φ) :
    IsDecomposableMap Φ :=
  (isCompletelyPositiveMap_of_isPositiveMap_of_subsingleton_left Φ hΦ).isDecomposableMap

/-- Every positive complex-linear map into a subsingleton matrix algebra ($|n| \le 1$) is
completely positive. -/
theorem isCompletelyPositiveMap_of_isPositiveMap_of_subsingleton_right [Subsingleton n]
    (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) (hΦ : IsPositiveMap Φ) :
    IsCompletelyPositiveMap Φ := by
  classical
  rcases isEmpty_or_nonempty n with hn | ⟨⟨j₀⟩⟩
  · have : IsEmpty n := hn
    intro k M _
    have hzero : M.map Φ = 0 := by
      ext p q i
      exact isEmptyElim i
    exact hzero ▸ le_rfl
  · intro k M hM
    let e : Fin k × n ≃ Fin k :=
      { toFun := Prod.fst
        invFun := fun p ↦ (p, j₀)
        left_inv := fun ⟨p, j⟩ ↦ by rw [Subsingleton.elim j j₀]
        right_inv := fun _ ↦ rfl }
    let C : CStarMatrix (Fin k) (Fin k) ℂ :=
      reindexₐ ℂ ℂ e (blockNonUnitalStarAlgEquiv (M.map Φ))
    have hC : 0 ≤ C := by
      refine nonneg_iff_forall_sum_nonneg.mpr fun x ↦ ?_
      let y : Fin k → CStarMatrix m m ℂ := fun p ↦ x p • (1 : CStarMatrix m m ℂ)
      have hX_nonneg : 0 ≤ ∑ p : Fin k, ∑ q : Fin k, star (y p) * M p q * y q :=
        (nonneg_iff_forall_sum_nonneg.mp hM) y
      have hX_eq : (∑ p : Fin k, ∑ q : Fin k, star (y p) * M p q * y q) =
          ∑ p : Fin k, ∑ q : Fin k, (star (x p) * x q) • M p q := by
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [y, star_smul, star_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
          smul_smul, mul_comm]
      rw [hX_eq] at hX_nonneg
      have hΦX : 0 ≤ Φ (∑ p : Fin k, ∑ q : Fin k, (star (x p) * x q) • M p q) :=
        hΦ _ hX_nonneg
      let v : n → ℂ := Pi.single j₀ (1 : ℂ)
      have hdiag := (nonneg_iff_forall_sum_nonneg.mp hΦX) v
      have hsingle : (∑ i : n, ∑ j : n, star (v i) *
            Φ (∑ p : Fin k, ∑ q : Fin k, (star (x p) * x q) • M p q) i j * v j) =
          Φ (∑ p : Fin k, ∑ q : Fin k, (star (x p) * x q) • M p q) j₀ j₀ := by
        rw [Fintype.sum_eq_single j₀ (fun i hi ↦ by simp [v, Pi.single_eq_of_ne hi])]
        rw [Fintype.sum_eq_single j₀ (fun j hj ↦ by simp [v, Pi.single_eq_of_ne hj])]
        simp [v]
      rw [hsingle, map_sum] at hdiag
      simp only [sum_apply, map_sum, map_smul, smul_apply, smul_eq_mul] at hdiag ⊢
      refine hdiag.trans_eq ?_
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      change star (x p) * x q * Φ (M p q) j₀ j₀ = star (x p) * Φ (M p q) j₀ j₀ * x q
      ring
    have hreidx : reindexₐ ℂ ℂ e.symm C = blockNonUnitalStarAlgEquiv (M.map Φ) := by
      rw [reindexₐ_symm]
      exact (reindexₐ ℂ ℂ e).symm_apply_apply _
    rw [← blockNonUnitalStarAlgEquiv_nonneg_iff, ← hreidx]
    exact map_nonneg (reindexₐ ℂ ℂ e.symm) hC

/-- Every positive complex-linear map into a subsingleton matrix algebra ($|n| \le 1$) is
decomposable. -/
theorem isDecomposableMap_of_isPositiveMap_of_subsingleton_right [Subsingleton n]
    (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) (hΦ : IsPositiveMap Φ) :
    IsDecomposableMap Φ :=
  (isCompletelyPositiveMap_of_isPositiveMap_of_subsingleton_right Φ hΦ).isDecomposableMap

end SubsingletonBaseCases

/-! ### Choi's $3 \times 3$ indecomposable positive map -/

section ChoiCounterexample

/-- Choi's 1975 positive indecomposable map $\tau_{3,1} : M_3(\mathbb{C}) \to M_3(\mathbb{C})$:
$(\tau_{3,1}(X))_{i,i} = X_{i,i} + X_{i-1,i-1}$ and $(\tau_{3,1}(X))_{i,j} = -X_{i,j}$ for
$i \neq j$. -/
def choiIndecomposableMap :
    CStarMatrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] CStarMatrix (Fin 3) (Fin 3) ℂ where
  toFun X := ofMatrix fun i j ↦
    if i = j then X i i + X ⟨(i.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩
        ⟨(i.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩
    else -X i j
  map_add' X Y := by
    ext i j
    change (if i = j then (X + Y) i i + (X + Y) ⟨(i.1 + 2) % 3, _⟩ ⟨(i.1 + 2) % 3, _⟩
      else -(X + Y) i j) =
      (if i = j then X i i + X ⟨(i.1 + 2) % 3, _⟩ ⟨(i.1 + 2) % 3, _⟩ else -X i j) +
      (if i = j then Y i i + Y ⟨(i.1 + 2) % 3, _⟩ ⟨(i.1 + 2) % 3, _⟩ else -Y i j)
    split_ifs <;> simp only [add_apply] <;> ring
  map_smul' c X := by
    ext i j
    change (if i = j then (c • X) i i + (c • X) ⟨(i.1 + 2) % 3, _⟩ ⟨(i.1 + 2) % 3, _⟩
      else -(c • X) i j) =
      c * (if i = j then X i i + X ⟨(i.1 + 2) % 3, _⟩ ⟨(i.1 + 2) % 3, _⟩ else -X i j)
    split_ifs <;> simp only [smul_apply, smul_eq_mul] <;> ring

/-- Entrywise evaluation of `CStarMatrix.choiIndecomposableMap`. -/
@[simp, grind =]
theorem choiIndecomposableMap_apply (X : CStarMatrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    choiIndecomposableMap X i j =
      if i = j then X i i + X ⟨(i.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩
        ⟨(i.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩
      else -X i j := rfl

private lemma schur_ordered {A B C : ℝ} (hC : 0 ≤ C) (hCB : C ≤ B) (hBA : B ≤ A) :
    A ^ 2 * B + A * B ^ 2 + B ^ 2 * C + B * C ^ 2 + C ^ 2 * A + C * A ^ 2 ≤
      A ^ 3 + B ^ 3 + C ^ 3 + 3 * A * B * C := by
  have hdiff : A ^ 3 + B ^ 3 + C ^ 3 + 3 * A * B * C -
      (A ^ 2 * B + A * B ^ 2 + B ^ 2 * C + B * C ^ 2 + C ^ 2 * A + C * A ^ 2) =
      (A - B) ^ 2 * (A + B - C) + C * (A - C) * (B - C) := by ring
  have h1 : 0 ≤ (A - B) ^ 2 * (A + B - C) := mul_nonneg (sq_nonneg _) (by linarith)
  have h2 : 0 ≤ C * (A - C) * (B - C) := mul_nonneg (mul_nonneg hC (by linarith)) (by linarith)
  linarith

private lemma schur_nonneg {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    A ^ 2 * B + A * B ^ 2 + B ^ 2 * C + B * C ^ 2 + C ^ 2 * A + C * A ^ 2 ≤
      A ^ 3 + B ^ 3 + C ^ 3 + 3 * A * B * C := by
  rcases le_total A B with hAB | hBA
  · rcases le_total B C with hBC | hCB
    · linarith [schur_ordered hA hAB hBC]
    · rcases le_total A C with hAC | hCA
      · linarith [schur_ordered hA hAC hCB]
      · linarith [schur_ordered hC hCA hAB]
  · rcases le_total A C with hAC | hCA
    · linarith [schur_ordered hB hBA hAC]
    · rcases le_total B C with hBC | hCB
      · linarith [schur_ordered hB hBC hCA]
      · linarith [schur_ordered hC hCB hBA]

private lemma choi_biquadratic_nonneg {s₀ s₁ s₂ u₀ u₁ u₂ : ℝ}
    (hs₀ : 0 ≤ s₀) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hu₀ : 0 ≤ u₀) (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
    2 * (s₀ * s₁ * u₀ * u₁ + s₁ * s₂ * u₁ * u₂ + s₂ * s₀ * u₂ * u₀) ≤
      (s₀ ^ 2 + s₂ ^ 2) * u₀ ^ 2 + (s₁ ^ 2 + s₀ ^ 2) * u₁ ^ 2 + (s₂ ^ 2 + s₁ ^ 2) * u₂ ^ 2 := by
  let p₀ := s₀ * u₀
  let p₁ := s₁ * u₁
  let p₂ := s₂ * u₂
  have hp₀ : 0 ≤ p₀ := mul_nonneg hs₀ hu₀
  have hp₁ : 0 ≤ p₁ := mul_nonneg hs₁ hu₁
  have hp₂ : 0 ≤ p₂ := mul_nonneg hs₂ hu₂
  let u := p₀ ^ (1 / 3 : ℝ)
  let v := p₁ ^ (1 / 3 : ℝ)
  let w := p₂ ^ (1 / 3 : ℝ)
  have hu : 0 ≤ u := Real.rpow_nonneg hp₀ _
  have hv : 0 ≤ v := Real.rpow_nonneg hp₁ _
  have hw : 0 ≤ w := Real.rpow_nonneg hp₂ _
  have hu3 : u ^ 3 = p₀ := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hp₀]
    norm_num
  have hv3 : v ^ 3 = p₁ := by
    rw [← Real.rpow_natCast v 3, ← Real.rpow_mul hp₁]
    norm_num
  have hw3 : w ^ 3 = p₂ := by
    rw [← Real.rpow_natCast w 3, ← Real.rpow_mul hp₂]
    norm_num
  have hcyc : 3 * (u ^ 2 * v ^ 2 * w ^ 2) ≤
      s₂ ^ 2 * u₀ ^ 2 + s₀ ^ 2 * u₁ ^ 2 + s₁ ^ 2 * u₂ ^ 2 := by
    have ham := Real.geom_mean_le_arith_mean3_weighted (by norm_num) (by norm_num) (by norm_num)
      (mul_nonneg (sq_nonneg s₂) (sq_nonneg u₀))
      (mul_nonneg (sq_nonneg s₀) (sq_nonneg u₁))
      (mul_nonneg (sq_nonneg s₁) (sq_nonneg u₂)) (by norm_num : (1 / 3 : ℝ) + 1 / 3 + 1 / 3 = 1)
    have hprod : (s₂ ^ 2 * u₀ ^ 2) ^ (1 / 3 : ℝ) * (s₀ ^ 2 * u₁ ^ 2) ^ (1 / 3 : ℝ) *
        (s₁ ^ 2 * u₂ ^ 2) ^ (1 / 3 : ℝ) = u ^ 2 * v ^ 2 * w ^ 2 := by
      rw [← Real.mul_rpow (mul_nonneg (sq_nonneg s₂) (sq_nonneg u₀))
            (mul_nonneg (sq_nonneg s₀) (sq_nonneg u₁)),
        ← Real.mul_rpow (mul_nonneg (mul_nonneg (sq_nonneg s₂) (sq_nonneg u₀))
            (mul_nonneg (sq_nonneg s₀) (sq_nonneg u₁)))
          (mul_nonneg (sq_nonneg s₁) (sq_nonneg u₂))]
      have hring : s₂ ^ 2 * u₀ ^ 2 * (s₀ ^ 2 * u₁ ^ 2) * (s₁ ^ 2 * u₂ ^ 2) =
          (p₀ * p₁ * p₂) ^ 2 := by
        simp only [p₀, p₁, p₂]
        ring
      have huvw : p₀ * p₁ * p₂ = (u * v * w) ^ 3 := by
        rw [← hu3, ← hv3, ← hw3]
        ring
      rw [hring, huvw, ← pow_mul, ← Real.rpow_natCast (u * v * w) 6,
        ← Real.rpow_mul (mul_nonneg (mul_nonneg hu hv) hw)]
      norm_num
      ring
    linarith
  have hschur := schur_nonneg (sq_nonneg u) (sq_nonneg v) (sq_nonneg w)
  have hsq₁ : 0 ≤ (u ^ 2 * v - u * v ^ 2) ^ 2 := sq_nonneg _
  have hsq₂ : 0 ≤ (v ^ 2 * w - v * w ^ 2) ^ 2 := sq_nonneg _
  have hsq₃ : 0 ≤ (w ^ 2 * u - w * u ^ 2) ^ 2 := sq_nonneg _
  have hcross : s₀ * s₁ * u₀ * u₁ + s₁ * s₂ * u₁ * u₂ + s₂ * s₀ * u₂ * u₀ =
      u ^ 3 * v ^ 3 + v ^ 3 * w ^ 3 + w ^ 3 * u ^ 3 := by
    have hp01 : s₀ * s₁ * u₀ * u₁ = p₀ * p₁ := by simp only [p₀, p₁]; ring
    have hp12 : s₁ * s₂ * u₁ * u₂ = p₁ * p₂ := by simp only [p₁, p₂]; ring
    have hp20 : s₂ * s₀ * u₂ * u₀ = p₂ * p₀ := by simp only [p₂, p₀]; ring
    rw [hp01, hp12, hp20, ← hu3, ← hv3, ← hw3]
  have hdiag : (s₀ ^ 2 + s₂ ^ 2) * u₀ ^ 2 + (s₁ ^ 2 + s₀ ^ 2) * u₁ ^ 2 +
      (s₂ ^ 2 + s₁ ^ 2) * u₂ ^ 2 =
      u ^ 6 + v ^ 6 + w ^ 6 + (s₂ ^ 2 * u₀ ^ 2 + s₀ ^ 2 * u₁ ^ 2 + s₁ ^ 2 * u₂ ^ 2) := by
    have h0 : s₀ ^ 2 * u₀ ^ 2 = u ^ 6 := by
      have : s₀ ^ 2 * u₀ ^ 2 = p₀ ^ 2 := by simp only [p₀]; ring
      rw [this, ← hu3]; ring
    have h1 : s₁ ^ 2 * u₁ ^ 2 = v ^ 6 := by
      have : s₁ ^ 2 * u₁ ^ 2 = p₁ ^ 2 := by simp only [p₁]; ring
      rw [this, ← hv3]; ring
    have h2 : s₂ ^ 2 * u₂ ^ 2 = w ^ 6 := by
      have : s₂ ^ 2 * u₂ ^ 2 = p₂ ^ 2 := by simp only [p₂]; ring
      rw [this, ← hw3]; ring
    linarith [show (s₀ ^ 2 + s₂ ^ 2) * u₀ ^ 2 + (s₁ ^ 2 + s₀ ^ 2) * u₁ ^ 2 +
        (s₂ ^ 2 + s₁ ^ 2) * u₂ ^ 2 =
        s₀ ^ 2 * u₀ ^ 2 + s₁ ^ 2 * u₁ ^ 2 + s₂ ^ 2 * u₂ ^ 2 +
          (s₂ ^ 2 * u₀ ^ 2 + s₀ ^ 2 * u₁ ^ 2 + s₁ ^ 2 * u₂ ^ 2) by ring]
  rw [hcross, hdiag]
  nlinarith

/-- Choi's map `choiIndecomposableMap` on $M_3(\mathbb{C})$ is positive. -/
theorem isPositiveMap_choiIndecomposableMap : IsPositiveMap choiIndecomposableMap := by
  intro X hX
  rw [nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
  let A : Matrix (Fin 3) (Fin 3) ℂ := ofMatrix.symm X
  let B : Matrix (Fin 3) (Fin 3) ℂ := ofMatrix.symm (choiIndecomposableMap X)
  have hA : A.PosSemidef := nonneg_iff_posSemidef.mp hX
  have hX_herm (i j : Fin 3) : star (X j i) = X i j := hA.isHermitian.apply i j
  have hB_herm : B.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, choiIndecomposableMap_apply, ofMatrix_symm_apply, hX_herm]
  refine ⟨hB_herm, fun y ↦ ?_⟩
  change 0 ≤ star y ⬝ᵥ (B *ᵥ y)
  have him_zero : (star y ⬝ᵥ (B *ᵥ y)).im = 0 := by
    rw [← Complex.conj_eq_iff_im, ← Complex.star_def]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : star (B j i) = B i j := by
      simpa using congrArg (fun M ↦ M i j) hB_herm.eq
    rw [hij]
    ring
  rw [Complex.nonneg_iff]
  refine ⟨?_, him_zero.symm⟩
  have hdiag_im (i : Fin 3) : (A i i).im = 0 :=
    (Complex.nonneg_iff.mp (hA.diag_nonneg (i := i))).2.symm
  have hdiag_re (i : Fin 3) : 0 ≤ (A i i).re :=
    (Complex.nonneg_iff.mp (hA.diag_nonneg (i := i))).1
  have hA_conj (i j : Fin 3) : A j i = star (A i j) :=
    (hA.isHermitian.apply j i).symm
  have hquad_re : (star y ⬝ᵥ (B *ᵥ y)).re =
      ((A 0 0).re + (A 2 2).re) * ‖y 0‖ ^ 2 + ((A 1 1).re + (A 0 0).re) * ‖y 1‖ ^ 2 +
        ((A 2 2).re + (A 1 1).re) * ‖y 2‖ ^ 2 -
        2 * ((star (y 0) * A 0 1 * y 1).re + (star (y 1) * A 1 2 * y 2).re +
          (star (y 2) * A 2 0 * y 0).re) := by
    have hre_diag (c : ℂ) (hc : c.im = 0) (z : ℂ) : (star z * (c * z)).re = c.re * ‖z‖ ^ 2 := by
      have hzz : star z * z = (‖z‖ ^ 2 : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj']
      have h1 : star z * (c * z) = c * (‖z‖ ^ 2 : ℂ) := by
        calc star z * (c * z) = c * (star z * z) := by ring
          _ = c * (‖z‖ ^ 2 : ℂ) := by rw [hzz]
      rw [h1, Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    have hre_pair (i j : Fin 3) :
        (star (y i) * (A i j * y j) + star (y j) * (A j i * y i)).re =
          2 * (star (y i) * A i j * y j).re := by
      have hconj : star (y j) * (A j i * y i) = star (star (y i) * A i j * y j) := by
        rw [hA_conj i j]
        simp [mul_comm, mul_left_comm]
      rw [hconj, Complex.add_re, Complex.star_def, Complex.conj_re, mul_assoc]
      ring
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply]
    have hB00 : B 0 0 = A 0 0 + A 2 2 := by simp [B, A, choiIndecomposableMap_apply]
    have hB11 : B 1 1 = A 1 1 + A 0 0 := by simp [B, A, choiIndecomposableMap_apply]
    have hB22 : B 2 2 = A 2 2 + A 1 1 := by simp [B, A, choiIndecomposableMap_apply]
    have hB01 : B 0 1 = -A 0 1 := by simp [B, A, choiIndecomposableMap_apply]
    have hB10 : B 1 0 = -A 1 0 := by simp [B, A, choiIndecomposableMap_apply]
    have hB12 : B 1 2 = -A 1 2 := by simp [B, A, choiIndecomposableMap_apply]
    have hB21 : B 2 1 = -A 2 1 := by simp [B, A, choiIndecomposableMap_apply]
    have hB20 : B 2 0 = -A 2 0 := by simp [B, A, choiIndecomposableMap_apply]
    have hB02 : B 0 2 = -A 0 2 := by simp [B, A, choiIndecomposableMap_apply]
    rw [hB00, hB11, hB22, hB01, hB10, hB12, hB21, hB20, hB02]
    have hd0 := hre_diag (A 0 0 + A 2 2) (by simp [hdiag_im 0, hdiag_im 2]) (y 0)
    have hd1 := hre_diag (A 1 1 + A 0 0) (by simp [hdiag_im 1, hdiag_im 0]) (y 1)
    have hd2 := hre_diag (A 2 2 + A 1 1) (by simp [hdiag_im 2, hdiag_im 1]) (y 2)
    have hp01 := hre_pair 0 1
    have hp12 := hre_pair 1 2
    have hp20 := hre_pair 2 0
    simp only [mul_add, mul_neg, neg_mul, Complex.add_re, Complex.neg_re]
      at hd0 hd1 hd2 hp01 hp12 hp20 ⊢
    linarith
  have hcs (i j : Fin 3) :
      (star (y i) * A i j * y j).re ≤ √((A i i).re) * √((A j j).re) * ‖y i‖ * ‖y j‖ := by
    have hnorm : (star (y i) * A i j * y j).re ≤ ‖y i‖ * ‖A i j‖ * ‖y j‖ := by
      calc (star (y i) * A i j * y j).re ≤ ‖star (y i) * A i j * y j‖ := Complex.re_le_norm _
        _ = ‖y i‖ * ‖A i j‖ * ‖y j‖ := by simp
    have hAij : ‖A i j‖ ≤ √((A i i).re) * √((A j j).re) := by
      have hsq : ‖A i j‖ ^ 2 ≤ (√((A i i).re) * √((A j j).re)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (hdiag_re i), Real.sq_sqrt (hdiag_re j),
          ← Complex.normSq_eq_norm_sq]
        simpa using hA.normSq_le i j
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    calc (star (y i) * A i j * y j).re ≤ ‖y i‖ * ‖A i j‖ * ‖y j‖ := hnorm
      _ ≤ ‖y i‖ * (√((A i i).re) * √((A j j).re)) * ‖y j‖ := by
        gcongr
      _ = √((A i i).re) * √((A j j).re) * ‖y i‖ * ‖y j‖ := by ring
  have hbi := choi_biquadratic_nonneg (Real.sqrt_nonneg (A 0 0).re)
    (Real.sqrt_nonneg (A 1 1).re) (Real.sqrt_nonneg (A 2 2).re)
    (norm_nonneg (y 0)) (norm_nonneg (y 1)) (norm_nonneg (y 2))
  rw [Real.sq_sqrt (hdiag_re 0), Real.sq_sqrt (hdiag_re 1), Real.sq_sqrt (hdiag_re 2)] at hbi
  linarith [hquad_re, hcs 0 1, hcs 1 2, hcs 2 0, hbi]

private def rankOneReal (x : Fin 3 → ℝ) : CStarMatrix (Fin 3) (Fin 3) ℂ :=
  ofMatrix fun i j ↦ (x i : ℂ) * (x j : ℂ)

private def quadComplex (M : CStarMatrix (Fin 3) (Fin 3) ℂ) (y : Fin 3 → ℝ) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (y i : ℂ) * M i j * (y j : ℂ)

private def bilinearComplex (V : CStarMatrix (Fin 3) (Fin 3) ℂ) (x y : Fin 3 → ℝ) : ℂ :=
  ∑ a : Fin 3, ∑ i : Fin 3, (x a : ℂ) * V a i * (y i : ℂ)

private def qReal (x y : Fin 3 → ℝ) : ℝ :=
  (x 0 ^ 2 + x 2 ^ 2) * y 0 ^ 2 + (x 1 ^ 2 + x 0 ^ 2) * y 1 ^ 2 + (x 2 ^ 2 + x 1 ^ 2) * y 2 ^ 2 -
    2 * (x 0 * x 1 * y 0 * y 1 + x 1 * x 2 * y 1 * y 2 + x 2 * x 0 * y 2 * y 0)

private lemma rankOneReal_transpose (x : Fin 3 → ℝ) :
    (rankOneReal x).transpose = rankOneReal x := by
  ext i j
  change (x j : ℂ) * (x i : ℂ) = (x i : ℂ) * (x j : ℂ)
  ring

private lemma quadComplex_choiIndecomposableMap (x y : Fin 3 → ℝ) :
    quadComplex (choiIndecomposableMap (rankOneReal x)) y = (qReal x y : ℂ) := by
  simp only [quadComplex, qReal, Fin.sum_univ_three, choiIndecomposableMap_apply]
  change (y 0 : ℂ) * ((x 0 : ℂ) * (x 0 : ℂ) + (x 2 : ℂ) * (x 2 : ℂ)) * (y 0 : ℂ) +
    (y 0 : ℂ) * -((x 0 : ℂ) * (x 1 : ℂ)) * (y 1 : ℂ) +
    (y 0 : ℂ) * -((x 0 : ℂ) * (x 2 : ℂ)) * (y 2 : ℂ) +
    ((y 1 : ℂ) * -((x 1 : ℂ) * (x 0 : ℂ)) * (y 0 : ℂ) +
    (y 1 : ℂ) * ((x 1 : ℂ) * (x 1 : ℂ) + (x 0 : ℂ) * (x 0 : ℂ)) * (y 1 : ℂ) +
    (y 1 : ℂ) * -((x 1 : ℂ) * (x 2 : ℂ)) * (y 2 : ℂ)) +
    ((y 2 : ℂ) * -((x 2 : ℂ) * (x 0 : ℂ)) * (y 0 : ℂ) +
    (y 2 : ℂ) * -((x 2 : ℂ) * (x 1 : ℂ)) * (y 1 : ℂ) +
    (y 2 : ℂ) * ((x 2 : ℂ) * (x 2 : ℂ) + (x 1 : ℂ) * (x 1 : ℂ)) * (y 2 : ℂ)) = _
  push_cast
  ring

private lemma quadComplex_kraus_term (V : CStarMatrix (Fin 3) (Fin 3) ℂ) (x y : Fin 3 → ℝ) :
    quadComplex (V.conjTranspose * rankOneReal x * V) y =
      star (bilinearComplex V x y) * bilinearComplex V x y := by
  have h1 (i j : Fin 3) : (V.conjTranspose * rankOneReal x * V) i j =
      (∑ a : Fin 3, star (V a i) * (x a : ℂ)) * (∑ b : Fin 3, (x b : ℂ) * V b j) := by
    change ∑ b : Fin 3,
      (∑ a : Fin 3, star (V a i) * ((x a : ℂ) * (x b : ℂ))) * V b j = _
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hleft : (∑ i : Fin 3, (y i : ℂ) * ∑ a : Fin 3, star (V a i) * (x a : ℂ)) =
      star (bilinearComplex V x y) := by
    simp only [bilinearComplex, star_sum, star_mul, Complex.star_def,
      Complex.conj_ofReal, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hright : (∑ j : Fin 3, (∑ b : Fin 3, (x b : ℂ) * V b j) * (y j : ℂ)) =
      bilinearComplex V x y := by
    simp only [bilinearComplex, Finset.sum_mul]
    rw [Finset.sum_comm]
  calc quadComplex (V.conjTranspose * rankOneReal x * V) y
      = ∑ i : Fin 3, (y i : ℂ) * ((∑ a : Fin 3, star (V a i) * (x a : ℂ)) *
          (∑ j : Fin 3, (∑ b : Fin 3, (x b : ℂ) * V b j) * (y j : ℂ))) := by
        simp only [quadComplex, h1, mul_assoc]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    _ = (∑ i : Fin 3, (y i : ℂ) * ∑ a : Fin 3, star (V a i) * (x a : ℂ)) *
          (∑ j : Fin 3, (∑ b : Fin 3, (x b : ℂ) * V b j) * (y j : ℂ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ = star (bilinearComplex V x y) * bilinearComplex V x y := by rw [hleft, hright]

private lemma entry_two_zero_eq_zero_of_bilinear (V : CStarMatrix (Fin 3) (Fin 3) ℂ)
    (h02 : bilinearComplex V ![1, 0, 0] ![0, 0, 1] = 0)
    (hs1 : bilinearComplex V ![1, 1, 1] ![1, 1, 1] = 0)
    (hs2 : bilinearComplex V ![1, -1, -1] ![1, -1, -1] = 0)
    (hs3 : bilinearComplex V ![-1, 1, -1] ![-1, 1, -1] = 0)
    (hs4 : bilinearComplex V ![-1, -1, 1] ![-1, -1, 1] = 0) :
    V 2 0 = 0 := by
  have hv0 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
  have hv1 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
  have hv2 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl
  simp only [bilinearComplex, Fin.sum_univ_three, hv0, hv1, hv2,
    Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg,
    one_mul, mul_one, zero_mul, mul_zero, zero_add, add_zero] at *
  linear_combination (1 / 4 : ℂ) * (hs1 + hs3 - hs2 - hs4) - h02

/-- Choi's map `choiIndecomposableMap` on $M_3(\mathbb{C})$ is not decomposable. -/
theorem not_isDecomposableMap_choiIndecomposableMap :
    ¬ IsDecomposableMap choiIndecomposableMap := by
  intro hdec
  obtain ⟨K₁, K₂, hK⟩ := (isDecomposableMap_iff_exists_kraus choiIndecomposableMap).mp hdec
  have hreal (x y : Fin 3 → ℝ) :
      qReal x y = (∑ s : Fin 3 × Fin 3, Complex.normSq (bilinearComplex (K₁ s) x y)) +
        (∑ s : Fin 3 × Fin 3, Complex.normSq (bilinearComplex (K₂ s) x y)) := by
    have hq := congrArg (fun M ↦ (quadComplex M y).re) (hK (rankOneReal x))
    have hsum_quad (F : (Fin 3 × Fin 3) → CStarMatrix (Fin 3) (Fin 3) ℂ) :
        quadComplex (∑ s : Fin 3 × Fin 3, F s) y =
          ∑ s : Fin 3 × Fin 3, quadComplex (F s) y := by
      simp only [quadComplex, sum_apply, Finset.mul_sum, Finset.sum_mul]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))
        (t := (Finset.univ : Finset (Fin 3 × Fin 3)))]
    have hquad_add (A B : CStarMatrix (Fin 3) (Fin 3) ℂ) :
        quadComplex (A + B) y = quadComplex A y + quadComplex B y := by
      simp only [quadComplex, add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    have hnorm (z : ℂ) : (star z * z).re = Complex.normSq z := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [quadComplex_choiIndecomposableMap, Complex.ofReal_re, hquad_add, hsum_quad, hsum_quad,
      rankOneReal_transpose] at hq
    simp only [quadComplex_kraus_term, Complex.add_re, Complex.re_sum, hnorm] at hq
    exact hq
  have hvanish (x y : Fin 3 → ℝ) (hq0 : qReal x y = 0) :
      (∀ s, bilinearComplex (K₁ s) x y = 0) ∧ (∀ s, bilinearComplex (K₂ s) x y = 0) := by
    have hsum0 := (hreal x y).symm.trans hq0
    have h2_nonneg : 0 ≤ ∑ s : Fin 3 × Fin 3, Complex.normSq (bilinearComplex (K₂ s) x y) :=
      Finset.sum_nonneg fun s _ ↦ Complex.normSq_nonneg _
    have h1_nonneg : 0 ≤ ∑ s : Fin 3 × Fin 3, Complex.normSq (bilinearComplex (K₁ s) x y) :=
      Finset.sum_nonneg fun s _ ↦ Complex.normSq_nonneg _
    have h1 : (∑ s : Fin 3 × Fin 3, Complex.normSq (bilinearComplex (K₁ s) x y)) = 0 :=
      le_antisymm (by linarith) h1_nonneg
    have h2 : (∑ s : Fin 3 × Fin 3, Complex.normSq (bilinearComplex (K₂ s) x y)) = 0 :=
      le_antisymm (by linarith) h2_nonneg
    rw [Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ Complex.normSq_nonneg _] at h1 h2
    exact ⟨fun s ↦ Complex.normSq_eq_zero.mp (h1 s (Finset.mem_univ s)),
      fun s ↦ Complex.normSq_eq_zero.mp (h2 s (Finset.mem_univ s))⟩
  have h02 := hvanish ![1, 0, 0] ![0, 0, 1] (by simp [qReal])
  have hs1 := hvanish ![1, 1, 1] ![1, 1, 1] (by simp [qReal]; norm_num)
  have hs2 := hvanish ![1, -1, -1] ![1, -1, -1] (by simp [qReal]; norm_num)
  have hs3 := hvanish ![-1, 1, -1] ![-1, 1, -1] (by simp [qReal]; norm_num)
  have hs4 := hvanish ![-1, -1, 1] ![-1, -1, 1] (by simp [qReal]; norm_num)
  have hK₁_zero (s : Fin 3 × Fin 3) : K₁ s 2 0 = 0 :=
    entry_two_zero_eq_zero_of_bilinear (K₁ s)
      (h02.1 s) (hs1.1 s) (hs2.1 s) (hs3.1 s) (hs4.1 s)
  have hK₂_zero (s : Fin 3 × Fin 3) : K₂ s 2 0 = 0 :=
    entry_two_zero_eq_zero_of_bilinear (K₂ s)
      (h02.2 s) (hs1.2 s) (hs2.2 s) (hs3.2 s) (hs4.2 s)
  have hcontra := hreal ![0, 0, 1] ![1, 0, 0]
  have hbi_eq (V : CStarMatrix (Fin 3) (Fin 3) ℂ) :
      bilinearComplex V ![0, 0, 1] ![1, 0, 0] = V 2 0 := by
    simp [bilinearComplex, Fin.sum_univ_three]
  simp only [hbi_eq, hK₁_zero, hK₂_zero, map_zero, Finset.sum_const_zero, add_zero] at hcontra
  simp [qReal] at hcontra

/-- Sharpness witness on `Fin 3`: there exists a positive complex-linear map on
$M_3(\mathbb{C})$ that is not decomposable. -/
theorem exists_isPositiveMap_not_isDecomposableMap_fin_three :
    ∃ Φ : CStarMatrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] CStarMatrix (Fin 3) (Fin 3) ℂ,
      IsPositiveMap Φ ∧ ¬ IsDecomposableMap Φ :=
  ⟨choiIndecomposableMap, isPositiveMap_choiIndecomposableMap,
    not_isDecomposableMap_choiIndecomposableMap⟩

private def partialIsoMatrix {α : Type*} [DecidableEq α] (e : Fin 3 ↪ α) :
    Matrix α (Fin 3) ℂ :=
  Matrix.of fun a i ↦ if e i = a then 1 else 0

private def restrictEmbLinearMap {α : Type*} (e : Fin 3 ↪ α) :
    CStarMatrix α α ℂ →ₗ[ℂ] CStarMatrix (Fin 3) (Fin 3) ℂ where
  toFun M := ofMatrix ((ofMatrix.symm M).submatrix e e)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

private def extendEmbLinearMap {α : Type*} [DecidableEq α] (e : Fin 3 ↪ α) :
    CStarMatrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] CStarMatrix α α ℂ where
  toFun Y := ofMatrix (partialIsoMatrix e * ofMatrix.symm Y * (partialIsoMatrix e)ᴴ)
  map_add' Y₁ Y₂ := by
    ext a b
    change (partialIsoMatrix e * (ofMatrix.symm Y₁ + ofMatrix.symm Y₂) *
      (partialIsoMatrix e)ᴴ) a b =
      (partialIsoMatrix e * ofMatrix.symm Y₁ * (partialIsoMatrix e)ᴴ) a b +
        (partialIsoMatrix e * ofMatrix.symm Y₂ * (partialIsoMatrix e)ᴴ) a b
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  map_smul' c Y := by
    ext a b
    change (partialIsoMatrix e * (c • ofMatrix.symm Y) * (partialIsoMatrix e)ᴴ) a b =
      c • (partialIsoMatrix e * ofMatrix.symm Y * (partialIsoMatrix e)ᴴ) a b
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply]

private lemma isCompletelyPositiveMap_restrictEmbLinearMap {α : Type*} [Fintype α]
    (e : Fin 3 ↪ α) : IsCompletelyPositiveMap (restrictEmbLinearMap e) := by
  intro k M hM
  rw [← blockNonUnitalStarAlgEquiv_nonneg_iff, nonneg_iff_posSemidef]
  have hM_psd : (ofMatrix.symm (blockNonUnitalStarAlgEquiv M)).PosSemidef :=
    nonneg_iff_posSemidef.mp ((blockNonUnitalStarAlgEquiv_nonneg_iff M).mpr hM)
  have hsub : ofMatrix.symm (blockNonUnitalStarAlgEquiv (M.map (restrictEmbLinearMap e))) =
      (ofMatrix.symm (blockNonUnitalStarAlgEquiv M)).submatrix
        (Prod.map id e) (Prod.map id e) := by
    ext ⟨p, i⟩ ⟨q, j⟩
    rfl
  rw [hsub]
  exact hM_psd.submatrix (Prod.map id e)

private lemma isCompletelyPositiveMap_extendEmbLinearMap {α : Type*} [Fintype α] [DecidableEq α]
    (e : Fin 3 ↪ α) : IsCompletelyPositiveMap (extendEmbLinearMap e) := by
  intro k M hM
  rw [← blockNonUnitalStarAlgEquiv_nonneg_iff, nonneg_iff_posSemidef]
  have hM_psd : (ofMatrix.symm (blockNonUnitalStarAlgEquiv M)).PosSemidef :=
    nonneg_iff_posSemidef.mp ((blockNonUnitalStarAlgEquiv_nonneg_iff M).mpr hM)
  let Q : Matrix (Fin k × Fin 3) (Fin k × α) ℂ :=
    Matrix.of fun p q ↦ if p.1 = q.1 then (partialIsoMatrix e)ᴴ p.2 q.2 else 0
  have hprod : ofMatrix.symm (blockNonUnitalStarAlgEquiv (M.map (extendEmbLinearMap e))) =
      Qᴴ * ofMatrix.symm (blockNonUnitalStarAlgEquiv M) * Q := by
    ext ⟨p, a⟩ ⟨q, b⟩
    simp only [ofMatrix_symm_apply, blockNonUnitalStarAlgEquiv_apply, map_apply,
      extendEmbLinearMap, LinearMap.coe_mk, AddHom.coe_mk, ofMatrix_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Q, Matrix.of_apply]
    symm
    rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem q (Finset.mem_univ q)]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [↓reduceIte]
      congr 1
      rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      · intro r _ hr
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [hr]
    · intro r _ hr
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hr]
  rw [hprod]
  exact hM_psd.conjTranspose_mul_mul_same Q

private lemma restrictEmbLinearMap_extendEmbLinearMap {α : Type*} [DecidableEq α]
    (e : Fin 3 ↪ α) (Y : CStarMatrix (Fin 3) (Fin 3) ℂ) :
    restrictEmbLinearMap e (extendEmbLinearMap e Y) = Y := by
  ext i j
  change ((partialIsoMatrix e * ofMatrix.symm Y * (partialIsoMatrix e)ᴴ).submatrix e e) i j = Y i j
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [partialIsoMatrix, Matrix.conjTranspose_apply]
    · intro l _ hl
      simp [partialIsoMatrix, e.injective.ne hl]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · intro k _ hk
    have hzero : (partialIsoMatrix e)ᴴ k (e j) = 0 := by
      simp [partialIsoMatrix, Matrix.conjTranspose_apply, e.injective.ne hk]
    rw [hzero, mul_zero]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private lemma extendEmbLinearMap_transpose {α : Type*} [DecidableEq α]
    (e : Fin 3 ↪ α) (Y : CStarMatrix (Fin 3) (Fin 3) ℂ) :
    extendEmbLinearMap e Y.transpose = (extendEmbLinearMap e Y).transpose := by
  ext a b
  change (partialIsoMatrix e * (ofMatrix.symm Y)ᵀ * (partialIsoMatrix e)ᴴ) a b =
    (partialIsoMatrix e * ofMatrix.symm Y * (partialIsoMatrix e)ᴴ) b a
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    partialIsoMatrix, Matrix.of_apply, ofMatrix_symm_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h1 : e i = b <;> by_cases h2 : e j = a <;> simp [h1, h2]

/-- For any finite index types `m` and `n` with `3 ≤ Fintype.card m` and `3 ≤ Fintype.card n`,
there exists a positive complex-linear map `CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ` that is
not decomposable. -/
theorem exists_isPositiveMap_not_isDecomposableMap_of_three_le_card
    {m n : Type*} [Fintype m] [Fintype n]
    (hm : 3 ≤ Fintype.card m) (hn : 3 ≤ Fintype.card n) :
    ∃ Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ,
      IsPositiveMap Φ ∧ ¬ IsDecomposableMap Φ := by
  classical
  let ι : Fin 3 ↪ m := (Fin.castLEEmb hm).trans (Fintype.equivFin m).symm.toEmbedding
  let κ : Fin 3 ↪ n := (Fin.castLEEmb hn).trans (Fintype.equivFin n).symm.toEmbedding
  let Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ :=
    (extendEmbLinearMap κ).comp (choiIndecomposableMap.comp (restrictEmbLinearMap ι))
  refine ⟨Φ, ?_, ?_⟩
  · exact (isCompletelyPositiveMap_extendEmbLinearMap κ).isPositiveMap.comp
      (isPositiveMap_choiIndecomposableMap.comp
        (isCompletelyPositiveMap_restrictEmbLinearMap ι).isPositiveMap)
  · intro hΦ
    obtain ⟨Φ₁, Φ₂, h₁, h₂, hsum⟩ := hΦ
    have hcomp_choi :
        (restrictEmbLinearMap κ).comp (Φ.comp (extendEmbLinearMap ι)) = choiIndecomposableMap := by
      ext Y
      simp [Φ, restrictEmbLinearMap_extendEmbLinearMap]
    have hdec_choi : IsDecomposableMap choiIndecomposableMap := by
      refine ⟨(restrictEmbLinearMap κ).comp (Φ₁.comp (extendEmbLinearMap ι)),
        (restrictEmbLinearMap κ).comp (Φ₂.comp (extendEmbLinearMap ι)), ?_, ?_, ?_⟩
      · exact (isCompletelyPositiveMap_restrictEmbLinearMap κ).comp
          (h₁.comp (isCompletelyPositiveMap_extendEmbLinearMap ι))
      · rw [isCompletelyCopositiveMap_def] at h₂ ⊢
        have hcomm : ((restrictEmbLinearMap κ).comp (Φ₂.comp (extendEmbLinearMap ι))).comp
            (transposeLinearMap (Fin 3)) =
            (restrictEmbLinearMap κ).comp
              ((Φ₂.comp (transposeLinearMap m)).comp (extendEmbLinearMap ι)) := by
          ext Y
          simp [transposeLinearMap_apply, extendEmbLinearMap_transpose]
        rw [hcomm]
        exact (isCompletelyPositiveMap_restrictEmbLinearMap κ).comp
          (h₂.comp (isCompletelyPositiveMap_extendEmbLinearMap ι))
      · rw [← hcomp_choi, hsum]
        ext Y
        simp
    exact not_isDecomposableMap_choiIndecomposableMap hdec_choi

end ChoiCounterexample

/-! ### Woronowicz–Størmer Low-Dimensional Decomposability Theorem -/

section Woronowicz

private lemma isPPT_submatrix_equiv {m n m' n' : Type*} {W : Matrix (m × n) (m × n) ℂ}
    (hW : PaperLib.Matrix.IsPPT W) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    PaperLib.Matrix.IsPPT (W.submatrix (Prod.map e₁ e₂) (Prod.map e₁ e₂)) := by
  refine PaperLib.Matrix.isPPT_iff.mpr ⟨hW.posSemidef.submatrix _, ?_⟩
  have hpt :
      PaperLib.Matrix.partialTransposeLeft (W.submatrix (Prod.map e₁ e₂) (Prod.map e₁ e₂)) =
        (PaperLib.Matrix.partialTransposeLeft W).submatrix
          (Prod.map e₁ e₂) (Prod.map e₁ e₂) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [PaperLib.Matrix.partialTransposeLeft_apply]
  exact hpt ▸ hW.posSemidef_partialTransposeLeft.submatrix _

private lemma isSeparableMatrix_of_isPPT_finTwo_finThree
    (W : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) (hW : PaperLib.Matrix.IsPPT W) :
    W.IsSeparableMatrix := by
  suffices h : ∀ k (W : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ),
      PaperLib.Matrix.IsPPT W → Matrix.pptRankSum W = k → W.IsSeparableMatrix from h _ W hW rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro W hW hk
    have hih : ∀ W' : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ,
        PaperLib.Matrix.IsPPT W' → Matrix.pptRankSum W' < Matrix.pptRankSum W →
          W'.IsSeparableMatrix :=
      fun W' hW' hlt ↦ ih _ (hk ▸ hlt) W' hW' rfl
    by_cases h9 : 9 ≤ Matrix.pptRankSum W
    · exact Matrix.isSeparableMatrix_of_isPPT_finTwo_finThree_rank_ge_five W hW h9 hih
    · have hdim : Module.finrank ℂ (Fin 2 × Fin 3 → ℂ) = 6 := by
        rw [Module.finrank_pi_fintype]
        simp
      by_cases hrk3 : W.rank ≤ 3
      · have hkr := LinearMap.finrank_range_add_finrank_ker W.mulVecLin
        rw [← Matrix.rank, hdim] at hkr
        obtain ⟨x, y, hx, hy, hmem⟩ := Matrix.exists_prodVec_mem_of_finrank_ge (by decide)
          (LinearMap.ker W.mulVecLin) (by omega)
        exact Matrix.isSeparableMatrix_of_prodVec_mem_ker_two
          Matrix.isSeparableMatrix_of_isPPT_finTwo_finTwo hW hx hy (LinearMap.mem_ker.mp hmem)
      · by_cases hrkPT3 : (PaperLib.Matrix.partialTransposeLeft W).rank ≤ 3
        · have hkr := LinearMap.finrank_range_add_finrank_ker
            (PaperLib.Matrix.partialTransposeLeft W).mulVecLin
          rw [← Matrix.rank, hdim] at hkr
          obtain ⟨x, y, hx, hy, hmem⟩ := Matrix.exists_prodVec_mem_of_finrank_ge (by decide)
            (LinearMap.ker (PaperLib.Matrix.partialTransposeLeft W).mulVecLin) (by omega)
          exact Matrix.isSeparableMatrix_of_prodVec_mem_ker_partialTransposeLeft_two
            Matrix.isSeparableMatrix_of_isPPT_finTwo_finTwo hW hx hy (LinearMap.mem_ker.mp hmem)
        · rw [Matrix.pptRankSum_def] at h9
          exact Matrix.isSeparableMatrix_of_isPPT_finTwo_finThree_rank_four_four W hW
            (by omega) (by omega) hih

private lemma isSeparableMatrix_of_isPPT_finThree_finTwo
    (W : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) (hW : PaperLib.Matrix.IsPPT W) :
    W.IsSeparableMatrix :=
  Matrix.isSeparableMatrix_blockSwap_iff.mp
    (isSeparableMatrix_of_isPPT_finTwo_finThree (PaperLib.Matrix.blockSwap W) hW.blockSwap)

/-- **Woronowicz–Størmer Low-Dimensional Decomposability Theorem**
(E. Størmer, *Positive linear maps of operator algebras*, Acta Math. 110 (1963), 233–278;
S. L. Woronowicz, *Positive maps of low dimensional matrix algebras*, Rep. Math. Phys. 10
(1976), 165–183): for finite index types `m` and `n` with `Fintype.card m + Fintype.card n ≤ 5`,
every positive complex-linear map `CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ` is decomposable. -/
theorem woronowicz_positive_isDecomposableMap {m n : Type*} [Fintype m] [Fintype n]
    (hdim : Fintype.card m + Fintype.card n ≤ 5)
    (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ)
    (hΦ : IsPositiveMap Φ) : IsDecomposableMap Φ := by
  classical
  by_cases hm1 : Fintype.card m ≤ 1
  · have : Subsingleton m := Fintype.card_le_one_iff_subsingleton.mp hm1
    exact isDecomposableMap_of_isPositiveMap_of_subsingleton_left Φ hΦ
  · by_cases hn1 : Fintype.card n ≤ 1
    · have : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp hn1
      exact isDecomposableMap_of_isPositiveMap_of_subsingleton_right Φ hΦ
    · have hsep : ∀ W : Matrix (m × n) (m × n) ℂ,
          PaperLib.Matrix.IsPPT W → Matrix.IsSeparableMatrix W := by
        intro W hW
        let e₁ : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
        let e₂ : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
        let W₀ := W.submatrix (Prod.map e₁ e₂) (Prod.map e₁ e₂)
        have hW₀ : PaperLib.Matrix.IsPPT W₀ := isPPT_submatrix_equiv hW e₁ e₂
        rw [← Matrix.isSeparableMatrix_submatrix_equiv_iff e₁ e₂]
        change W₀.IsSeparableMatrix
        have hcases : (Fintype.card m ≤ 2 ∧ Fintype.card n ≤ 3) ∨
            (Fintype.card m ≤ 3 ∧ Fintype.card n ≤ 2) := by omega
        rcases hcases with ⟨hm2, hn3⟩ | ⟨hm3, hn2⟩
        · exact Matrix.isSeparableMatrix_of_isPPT_castLE hm2 hn3
            isSeparableMatrix_of_isPPT_finTwo_finThree W₀ hW₀
        · exact Matrix.isSeparableMatrix_of_isPPT_castLE hm3 hn2
            isSeparableMatrix_of_isPPT_finThree_finTwo W₀ hW₀
      exact (isDecomposableMap_iff_choiMatrix_mem Φ).mpr
        (exists_qr_choiMatrix_eq_of_forall_isPositive_of_forall_isPPT_isSeparable hsep Φ hΦ)

/-- Combined low-dimensional decomposability: every positive complex-linear map
`CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ` is decomposable whenever `Fintype.card m ≤ 1`,
`Fintype.card n ≤ 1`, or `Fintype.card m + Fintype.card n ≤ 5`. -/
theorem isDecomposableMap_of_card_le_one_or_sum_le_five {m n : Type*} [Fintype m] [Fintype n]
    (hdim : Fintype.card m ≤ 1 ∨ Fintype.card n ≤ 1 ∨ Fintype.card m + Fintype.card n ≤ 5)
    (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ)
    (hΦ : IsPositiveMap Φ) : IsDecomposableMap Φ := by
  rcases hdim with hm | hn | hsum
  · have : Subsingleton m := Fintype.card_le_one_iff_subsingleton.mp hm
    exact isDecomposableMap_of_isPositiveMap_of_subsingleton_left Φ hΦ
  · have : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp hn
    exact isDecomposableMap_of_isPositiveMap_of_subsingleton_right Φ hΦ
  · exact woronowicz_positive_isDecomposableMap hsum Φ hΦ

/-- When `Fintype.card m + Fintype.card n ≤ 5`, positivity and decomposability coincide for
complex-linear maps `CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ`. -/
theorem isPositiveMap_iff_isDecomposableMap_of_sum_le_five {m n : Type*} [Fintype m] [Fintype n]
    (hdim : Fintype.card m + Fintype.card n ≤ 5)
    (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsPositiveMap Φ ↔ IsDecomposableMap Φ :=
  ⟨woronowicz_positive_isDecomposableMap hdim Φ, IsDecomposableMap.isPositiveMap⟩

/-- When `Fintype.card m ≤ 1`, `Fintype.card n ≤ 1`, or `Fintype.card m + Fintype.card n ≤ 5`,
positivity and decomposability coincide for complex-linear maps
`CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ`. -/
theorem isPositiveMap_iff_isDecomposableMap_of_card_le_one_or_sum_le_five
    {m n : Type*} [Fintype m] [Fintype n]
    (hdim : Fintype.card m ≤ 1 ∨ Fintype.card n ≤ 1 ∨ Fintype.card m + Fintype.card n ≤ 5)
    (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsPositiveMap Φ ↔ IsDecomposableMap Φ :=
  ⟨isDecomposableMap_of_card_le_one_or_sum_le_five hdim Φ, IsDecomposableMap.isPositiveMap⟩

end Woronowicz

end CStarMatrix
