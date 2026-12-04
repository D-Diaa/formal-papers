module

public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.LinearAlgebra.TensorProduct.RealTensor
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Vec
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Multi-Mode Kronecker Products and Co-Lexicographic Tensor Vectorization

Co-lexicographic multi-index linearization, Euclidean and Lebesgue-measure-preserving tensor
vectorization, order-2 matrix-to-tensor bridges, and co-lexicographically linearized multi-mode
Kronecker products `PaperLib.Matrix.piKroneckerMat` over `ℝ` (extending `Matrix.piKronecker`).

## Main declarations

* `PaperLib.RealTensor.piFinEquivColex`: co-lexicographic equivalence
  `((i : Fin d) → Fin (n i)) ≃ Fin (∏ i : Fin d, n i)` where mode `0` varies fastest.
* `PaperLib.RealTensor.vec`, `PaperLib.RealTensor.vecLinearEquiv`,
  `PaperLib.RealTensor.vecMeasurableEquiv`,
  `PaperLib.RealTensor.volume_preserving_vecMeasurableEquiv`: co-lexicographic tensor
  vectorization as a linear equivalence and volume-preserving measurable equivalence onto
  `EuclideanSpace ℝ (Fin (∏ i, n i))`.
* `PaperLib.RealTensor.matrixEquivTensorTwo`, `PaperLib.RealTensor.matrixMeasurableEquivTensorTwo`,
  `PaperLib.RealTensor.volume_preserving_matrixMeasurableEquivTensorTwo`,
  `PaperLib.RealTensor.vec_matrixEquivTensorTwo`: isometric, volume-preserving, and vectorization
  bridges between `Matrix (Fin k) (Fin m) ℝ` and `PaperLib.RealTensor 2 ![k, m]`.
* `PaperLib.Matrix.piKroneckerMat`: co-lexicographically linearized multi-mode Kronecker product on
  `Fin (∏ i, n i)`, together with transposition, scaling, determinant
  (`PaperLib.Matrix.det_piKronecker`, `PaperLib.Matrix.det_piKronecker_of_pos`), unconditional
  nonsingular inverse (`PaperLib.Matrix.inv_piKronecker`, `PaperLib.Matrix.inv_piKroneckerMat`),
  symmetry/Hermitian, positive-semidefinite, and positive-definite preservation laws.
* `PaperLib.Matrix.piKronecker_two_eq`, `PaperLib.Matrix.piKroneckerMat_two_eq`,
  `PaperLib.RealTensor.inner_piKronecker_two_eq_trace`: order-2 Kronecker product and trace-pairing
  bridges.
* `PaperLib.Matrix.orderThreeKronWitness`, `PaperLib.RealTensor.orderThreeKronTensor`: concrete
  `2 × 3 × 2` positive-definite multi-mode Kronecker and vectorization witnesses.
-/

public section

open scoped InnerProductSpace Kronecker Matrix Matrix.Norms.Frobenius

namespace PaperLib.RealTensor

section Colex

/-- Co-lexicographic equivalence linearizing `(i : Fin d) → Fin (n i)` into
`Fin (∏ i : Fin d, n i)`, where index `0` varies fastest and `Fin.last (d - 1)` varies slowest. -/
@[expose] def piFinEquivColex : (d : ℕ) → (n : Fin d → ℕ) →
    ((i : Fin d) → Fin (n i)) ≃ Fin (∏ i : Fin d, n i)
  | 0, n =>
    (Equiv.ofUnique ((i : Fin 0) → Fin (n i)) (Fin 1)).trans
      (finCongr (Fin.prod_univ_zero n)).symm
  | d + 1, n =>
    let split : ((i : Fin (d + 1)) → Fin (n i)) ≃
        Fin (n (Fin.last d)) × ((i : Fin d) → Fin (n i.castSucc)) :=
      { toFun := fun f ↦ (f (Fin.last d), fun i ↦ f i.castSucc)
        invFun := fun p ↦ Fin.snoc (α := fun i ↦ Fin (n i)) p.2 p.1
        left_inv := fun f ↦ Fin.snoc_init_self f
        right_inv := fun ⟨x, p⟩ ↦ Prod.ext (by simp) (funext fun i ↦ by simp) }
    (split.trans
      ((Equiv.refl (Fin (n (Fin.last d)))).prodCongr
        (piFinEquivColex d (fun i ↦ n i.castSucc)))).trans
      (finProdFinEquiv.trans
        (finCongr ((mul_comm _ _).trans (Fin.prod_univ_castSucc n).symm)))

/-- Base case (`d = 0`) of `PaperLib.RealTensor.piFinEquivColex`. -/
theorem piFinEquivColex_zero (n : Fin 0 → ℕ) :
    piFinEquivColex 0 n =
      (Equiv.ofUnique ((i : Fin 0) → Fin (n i)) (Fin 1)).trans
        (finCongr (Fin.prod_univ_zero n)).symm := rfl

/-- In degree `0`, `PaperLib.RealTensor.piFinEquivColex` sends every multi-index to `0`. -/
@[simp, grind =]
theorem piFinEquivColex_zero_val (n : Fin 0 → ℕ) (f : (i : Fin 0) → Fin (n i)) :
    (piFinEquivColex 0 n f : ℕ) = 0 := by
  simp [piFinEquivColex_zero]

/-- Recursive step (`d + 1`) of `PaperLib.RealTensor.piFinEquivColex`. -/
theorem piFinEquivColex_succ (d : ℕ) (n : Fin (d + 1) → ℕ)
    (f : (i : Fin (d + 1)) → Fin (n i)) :
    piFinEquivColex (d + 1) n f =
      Fin.cast ((mul_comm _ _).trans (Fin.prod_univ_castSucc n).symm)
        (finProdFinEquiv (f (Fin.last d),
          piFinEquivColex d (fun i ↦ n i.castSucc) (fun i ↦ f i.castSucc))) := rfl

/-- Natural-number value of `PaperLib.RealTensor.piFinEquivColex (d + 1) n f`. -/
theorem piFinEquivColex_succ_val (d : ℕ) (n : Fin (d + 1) → ℕ)
    (f : (i : Fin (d + 1)) → Fin (n i)) :
    (piFinEquivColex (d + 1) n f : ℕ) =
      (piFinEquivColex d (fun i ↦ n i.castSucc) (fun i ↦ f i.castSucc) : ℕ) +
        (∏ i : Fin d, n i.castSucc) * (f (Fin.last d) : ℕ) := by
  rw [piFinEquivColex_succ, Fin.val_cast]
  rfl

/-- Order-2 co-lexicographic formula for general `n : Fin 2 → ℕ`:
`(piFinEquivColex 2 n f : ℕ) = (f 0 : ℕ) + n 0 * (f 1 : ℕ)`. -/
theorem piFinEquivColex_two_apply_val (n : Fin 2 → ℕ) (f : (i : Fin 2) → Fin (n i)) :
    (piFinEquivColex 2 n f : ℕ) = (f 0 : ℕ) + n 0 * (f 1 : ℕ) := by
  rw [piFinEquivColex_succ_val 1 n f, piFinEquivColex_succ_val 0 (fun i ↦ n i.castSucc)]
  simp

/-- Order-2 co-lexicographic formula for `n = ![k, m]`:
`(piFinEquivColex 2 ![k, m] f : ℕ) = (f 0 : ℕ) + k * (f 1 : ℕ)`. -/
@[simp, grind =]
theorem piFinEquivColex_two (k m : ℕ) (f : (i : Fin 2) → Fin (![k, m] i)) :
    (piFinEquivColex 2 ![k, m] f : ℕ) = (f 0 : ℕ) + k * (f 1 : ℕ) := by
  simpa using piFinEquivColex_two_apply_val ![k, m] f

/-- Order-2 co-lexicographic linearization matches `finProdFinEquiv (f 1, f 0)`. -/
theorem piFinEquivColex_two_eq_finProdFinEquiv (k m : ℕ) (f : (i : Fin 2) → Fin (![k, m] i)) :
    (piFinEquivColex 2 ![k, m] f : ℕ) = (finProdFinEquiv (f 1, f 0) : ℕ) := by
  rw [piFinEquivColex_two]
  rfl

end Colex

section Vectorization

/-- Co-lexicographic vectorization of a real tensor `x : RealTensor d n` into
`Fin (∏ i, n i) → ℝ`. -/
@[expose] def vec {d : ℕ} {n : Fin d → ℕ} (x : RealTensor d n) : Fin (∏ i, n i) → ℝ :=
  x.ofLp ∘ (piFinEquivColex d n).symm

/-- Definitional formula for `PaperLib.RealTensor.vec`. -/
theorem vec_def {d : ℕ} {n : Fin d → ℕ} (x : RealTensor d n) :
    vec x = x.ofLp ∘ (piFinEquivColex d n).symm := rfl

/-- Evaluates coordinate `k` of `PaperLib.RealTensor.vec x`. -/
@[simp, grind =]
theorem vec_apply {d : ℕ} {n : Fin d → ℕ} (x : RealTensor d n) (k : Fin (∏ i, n i)) :
    vec x k = x ((piFinEquivColex d n).symm k) := rfl

/-- Vectorization of the zero tensor vanishes. -/
@[simp]
theorem vec_zero {d : ℕ} {n : Fin d → ℕ} : vec (0 : RealTensor d n) = 0 := rfl

/-- Vectorization commutes with tensor addition. -/
@[simp]
theorem vec_add {d : ℕ} {n : Fin d → ℕ} (x y : RealTensor d n) :
    vec (x + y) = vec x + vec y := rfl

/-- Vectorization commutes with tensor negation. -/
@[simp]
theorem vec_neg {d : ℕ} {n : Fin d → ℕ} (x : RealTensor d n) :
    vec (-x) = -vec x := rfl

/-- Vectorization commutes with tensor subtraction. -/
@[simp]
theorem vec_sub {d : ℕ} {n : Fin d → ℕ} (x y : RealTensor d n) :
    vec (x - y) = vec x - vec y := rfl

/-- Vectorization commutes with real scalar multiplication. -/
@[simp]
theorem vec_smul {d : ℕ} {n : Fin d → ℕ} (c : ℝ) (x : RealTensor d n) :
    vec (c • x) = c • vec x := rfl

/-- Vectorization is injective on `RealTensor d n`. -/
@[simp]
theorem vec_inj {d : ℕ} {n : Fin d → ℕ} {x y : RealTensor d n} :
    vec x = vec y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext I
  have hI := congr_fun h (piFinEquivColex d n I)
  simpa [vec_apply] using hI

/-- Co-lexicographic vectorization as an `ℝ`-linear equivalence
`RealTensor d n ≃ₗ[ℝ] (Fin (∏ i, n i) → ℝ)`. -/
@[expose] def vecLinearEquiv (d : ℕ) (n : Fin d → ℕ) :
    RealTensor d n ≃ₗ[ℝ] (Fin (∏ i, n i) → ℝ) where
  toFun := vec
  invFun v := WithLp.toLp 2 (v ∘ piFinEquivColex d n)
  left_inv x := by ext I; simp [vec_apply]
  right_inv v := by ext k; simp [vec_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional formula for `PaperLib.RealTensor.vecLinearEquiv`. -/
theorem vecLinearEquiv_def (d : ℕ) (n : Fin d → ℕ) (x : RealTensor d n) :
    vecLinearEquiv d n x = x.ofLp ∘ (piFinEquivColex d n).symm := rfl

/-- Forward evaluation of `PaperLib.RealTensor.vecLinearEquiv`. -/
@[simp, grind =]
theorem vecLinearEquiv_apply (d : ℕ) (n : Fin d → ℕ) (x : RealTensor d n) :
    vecLinearEquiv d n x = vec x := rfl

/-- Inverse evaluation of `PaperLib.RealTensor.vecLinearEquiv`. -/
@[simp, grind =]
theorem vecLinearEquiv_symm_apply (d : ℕ) (n : Fin d → ℕ) (v : Fin (∏ i, n i) → ℝ) :
    (vecLinearEquiv d n).symm v = WithLp.toLp 2 (v ∘ piFinEquivColex d n) := rfl

/-- Co-lexicographic vectorization as a measurable equivalence
`RealTensor d n ≃ᵐ EuclideanSpace ℝ (Fin (∏ i, n i))`. -/
@[expose] def vecMeasurableEquiv (d : ℕ) (n : Fin d → ℕ) :
    RealTensor d n ≃ᵐ EuclideanSpace ℝ (Fin (∏ i, n i)) where
  toFun x := WithLp.toLp 2 (vec x)
  invFun y := WithLp.toLp 2 (y.ofLp ∘ piFinEquivColex d n)
  left_inv x := by ext I; simp [vec_apply]
  right_inv y := by ext k; simp [vec_apply]
  measurable_toFun := (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp (WithLp.measurable_ofLp 2 _))
  measurable_invFun := (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp (WithLp.measurable_ofLp 2 _))

/-- Definitional formula for `PaperLib.RealTensor.vecMeasurableEquiv`. -/
theorem vecMeasurableEquiv_def (d : ℕ) (n : Fin d → ℕ) (x : RealTensor d n) :
    vecMeasurableEquiv d n x = WithLp.toLp 2 (vec x) := rfl

/-- Forward evaluation of `PaperLib.RealTensor.vecMeasurableEquiv`. -/
@[simp, grind =]
theorem vecMeasurableEquiv_apply (d : ℕ) (n : Fin d → ℕ) (x : RealTensor d n) :
    vecMeasurableEquiv d n x = WithLp.toLp 2 (vec x) := rfl

/-- Inverse evaluation of `PaperLib.RealTensor.vecMeasurableEquiv`. -/
@[simp, grind =]
theorem vecMeasurableEquiv_symm_apply (d : ℕ) (n : Fin d → ℕ)
    (y : EuclideanSpace ℝ (Fin (∏ i, n i))) :
    (vecMeasurableEquiv d n).symm y = WithLp.toLp 2 (y.ofLp ∘ piFinEquivColex d n) := rfl

/-- Co-lexicographic tensor vectorization `PaperLib.RealTensor.vecMeasurableEquiv d n` preserves
Lebesgue volume. -/
theorem volume_preserving_vecMeasurableEquiv (d : ℕ) (n : Fin d → ℕ) :
    MeasureTheory.MeasurePreserving (vecMeasurableEquiv d n)
      MeasureTheory.volume MeasureTheory.volume := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    ((i : Fin d) → Fin (n i))
  have h2 := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ ↦ (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (piFinEquivColex d n)
  have h3 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin (∏ i, n i))).symm
  refine (h3.comp (h2.comp h1)).congr (vecMeasurableEquiv d n).measurable
    (MeasureTheory.ae_of_all _ fun x ↦ ?_)
  ext k
  change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (piFinEquivColex d n)) x.ofLp k =
    x.ofLp ((piFinEquivColex d n).symm k)
  rw [MeasurableEquiv.coe_piCongrLeft]
  conv_lhs => rw [← (piFinEquivColex d n).apply_symm_apply k]
  exact Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) (piFinEquivColex d n) x.ofLp _

end Vectorization

section OrderTwoBridges

/-- Dependent pair constructor `(i, j) ↦ ![i, j]` on `(a : Fin 2) → Fin (![k, m] a)`. -/
@[expose] def piFinTwo {k m : ℕ} (i : Fin k) (j : Fin m) : (a : Fin 2) → Fin (![k, m] a)
  | ⟨0, _⟩ => i
  | ⟨1, _⟩ => j

@[simp, grind =]
theorem piFinTwo_zero {k m : ℕ} (i : Fin k) (j : Fin m) : piFinTwo i j 0 = i := rfl

@[simp, grind =]
theorem piFinTwo_one {k m : ℕ} (i : Fin k) (j : Fin m) : piFinTwo i j 1 = j := rfl

@[simp]
theorem piFinTwo_eta {k m : ℕ} (idx : (a : Fin 2) → Fin (![k, m] a)) :
    piFinTwo (idx 0) (idx 1) = idx := by
  ext a
  match a with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Canonical equivalence between `Fin m × Fin k` and order-2 dependent multi-indices
`(a : Fin 2) → Fin (![k, m] a)`. -/
@[expose] def prodEquivPiFinTwo (k m : ℕ) :
    Fin m × Fin k ≃ ((a : Fin 2) → Fin (![k, m] a)) where
  toFun p := piFinTwo p.2 p.1
  invFun idx := (idx 1, idx 0)
  left_inv _ := rfl
  right_inv idx := piFinTwo_eta idx

@[simp, grind =]
theorem prodEquivPiFinTwo_apply (k m : ℕ) (p : Fin m × Fin k) :
    prodEquivPiFinTwo k m p = piFinTwo p.2 p.1 := rfl

@[simp, grind =]
theorem prodEquivPiFinTwo_symm_apply (k m : ℕ) (idx : (a : Fin 2) → Fin (![k, m] a)) :
    (prodEquivPiFinTwo k m).symm idx = (idx 1, idx 0) := rfl

/-- Linear isometry equivalence identifying `Matrix (Fin k) (Fin m) ℝ` (equipped with the
Frobenius norm) with `PaperLib.RealTensor 2 ![k, m]`. -/
@[expose] def matrixEquivTensorTwo (k m : ℕ) :
    Matrix (Fin k) (Fin m) ℝ ≃ₗᵢ[ℝ] RealTensor 2 ![k, m] where
  toFun X := WithLp.toLp 2 fun idx ↦ X (idx 0) (idx 1)
  invFun T := Matrix.of fun i j ↦ T (piFinTwo i j)
  left_inv _ := rfl
  right_inv T := by
    ext idx
    exact congrArg T.ofLp (piFinTwo_eta idx)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' X := by
    rw [Matrix.frobenius_norm_def, PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]
    have hsum : (∑ idx : (a : Fin 2) → Fin (![k, m] a),
        ‖(WithLp.toLp 2 fun idx : (a : Fin 2) → Fin (![k, m] a) ↦
          X (idx 0) (idx 1)).ofLp idx‖ ^ 2) =
        ∑ i : Fin k, ∑ j : Fin m, ‖X i j‖ ^ (2 : ℝ) := by
      simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]
      let e : Fin k × Fin m ≃ ((a : Fin 2) → Fin (![k, m] a)) :=
        (Equiv.prodComm (Fin k) (Fin m)).trans (prodEquivPiFinTwo k m)
      rw [← Fintype.sum_equiv e
        (fun p : Fin k × Fin m ↦ X p.1 p.2 ^ 2)
        (fun idx : (a : Fin 2) → Fin (![k, m] a) ↦ X (idx 0) (idx 1) ^ 2)
        fun _ ↦ rfl]
      exact Fintype.sum_prod_type fun p : Fin k × Fin m ↦ X p.1 p.2 ^ 2
    exact congrArg (· ^ (1 / 2 : ℝ)) hsum

/-- Definitional formula for `PaperLib.RealTensor.matrixEquivTensorTwo`. -/
theorem matrixEquivTensorTwo_def (k m : ℕ) (X : Matrix (Fin k) (Fin m) ℝ) :
    matrixEquivTensorTwo k m X = WithLp.toLp 2 fun idx ↦ X (idx 0) (idx 1) := rfl

/-- Forward coordinate evaluation of `PaperLib.RealTensor.matrixEquivTensorTwo`. -/
@[simp, grind =]
theorem matrixEquivTensorTwo_apply (k m : ℕ) (X : Matrix (Fin k) (Fin m) ℝ)
    (idx : (i : Fin 2) → Fin (![k, m] i)) :
    matrixEquivTensorTwo k m X idx = X (idx 0) (idx 1) := rfl

/-- Inverse evaluation of `PaperLib.RealTensor.matrixEquivTensorTwo`. -/
@[simp, grind =]
theorem matrixEquivTensorTwo_symm_apply (k m : ℕ) (T : RealTensor 2 ![k, m]) :
    (matrixEquivTensorTwo k m).symm T = Matrix.of fun i j ↦ T (piFinTwo i j) := rfl

/-- `PaperLib.RealTensor.matrixEquivTensorTwo` preserves the Frobenius norm. -/
theorem norm_matrixEquivTensorTwo (k m : ℕ) (X : Matrix (Fin k) (Fin m) ℝ) :
    ‖matrixEquivTensorTwo k m X‖ = ‖X‖ :=
  (matrixEquivTensorTwo k m).norm_map X

/-- `PaperLib.RealTensor.matrixEquivTensorTwo` preserves the Frobenius inner product. -/
theorem inner_matrixEquivTensorTwo (k m : ℕ) (X Y : Matrix (Fin k) (Fin m) ℝ) :
    ⟪matrixEquivTensorTwo k m X, matrixEquivTensorTwo k m Y⟫_ℝ = ⟪X, Y⟫_ℝ := by
  rw [PiLp.inner_apply, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [matrixEquivTensorTwo_apply, RCLike.inner_apply, conj_trivial]
  let e : Fin k × Fin m ≃ ((a : Fin 2) → Fin (![k, m] a)) :=
    (Equiv.prodComm (Fin k) (Fin m)).trans (prodEquivPiFinTwo k m)
  rw [← Fintype.sum_equiv e
    (fun p : Fin k × Fin m ↦ X p.1 p.2 * Y p.1 p.2)
    (fun idx : (a : Fin 2) → Fin (![k, m] a) ↦ Y (idx 0) (idx 1) * X (idx 0) (idx 1))
    fun _ ↦ mul_comm _ _]
  exact Fintype.sum_prod_type fun p : Fin k × Fin m ↦ X p.1 p.2 * Y p.1 p.2

/-- Measurable equivalence identifying `Matrix (Fin k) (Fin m) ℝ` with
`PaperLib.RealTensor 2 ![k, m]`. -/
@[expose] def matrixMeasurableEquivTensorTwo (k m : ℕ) :
    Matrix (Fin k) (Fin m) ℝ ≃ᵐ RealTensor 2 ![k, m] where
  toFun X := WithLp.toLp 2 fun idx ↦ X (idx 0) (idx 1)
  invFun T := Matrix.of fun i j ↦ T (piFinTwo i j)
  left_inv _ := rfl
  right_inv T := by
    ext idx
    exact congrArg T.ofLp (piFinTwo_eta idx)
  measurable_toFun := (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)
  measurable_invFun := (Matrix.measurable_of (Fin k) (Fin m) ℝ).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply (piFinTwo i j)).comp (WithLp.measurable_ofLp 2 _))

/-- Definitional formula for `PaperLib.RealTensor.matrixMeasurableEquivTensorTwo`. -/
theorem matrixMeasurableEquivTensorTwo_def (k m : ℕ) (X : Matrix (Fin k) (Fin m) ℝ) :
    matrixMeasurableEquivTensorTwo k m X = WithLp.toLp 2 fun idx ↦ X (idx 0) (idx 1) := rfl

/-- Forward coordinate evaluation of `PaperLib.RealTensor.matrixMeasurableEquivTensorTwo`. -/
@[simp, grind =]
theorem matrixMeasurableEquivTensorTwo_apply (k m : ℕ) (X : Matrix (Fin k) (Fin m) ℝ)
    (idx : (i : Fin 2) → Fin (![k, m] i)) :
    matrixMeasurableEquivTensorTwo k m X idx = X (idx 0) (idx 1) := rfl

/-- Inverse evaluation of `PaperLib.RealTensor.matrixMeasurableEquivTensorTwo`. -/
@[simp, grind =]
theorem matrixMeasurableEquivTensorTwo_symm_apply (k m : ℕ) (T : RealTensor 2 ![k, m]) :
    (matrixMeasurableEquivTensorTwo k m).symm T = Matrix.of fun i j ↦ T (piFinTwo i j) := rfl

/-- `PaperLib.RealTensor.matrixMeasurableEquivTensorTwo k m` preserves Lebesgue volume. -/
theorem volume_preserving_matrixMeasurableEquivTensorTwo (k m : ℕ) :
    MeasureTheory.MeasurePreserving (matrixMeasurableEquivTensorTwo k m)
      MeasureTheory.volume MeasureTheory.volume := by
  let e : (Σ _ : Fin k, Fin m) ≃ ((i : Fin 2) → Fin (![k, m] i)) :=
    { toFun := fun p ↦ piFinTwo p.1 p.2
      invFun := fun idx ↦ ⟨idx 0, idx 1⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := piFinTwo_eta }
  have hc := (TauCeti.measurePreserving_piCurry
    (fun _ : Fin k ↦ fun _ : Fin m ↦ (MeasureTheory.volume : MeasureTheory.Measure ℝ))).symm
    (MeasurableEquiv.piCurry _)
  have hr := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : ((i : Fin 2) → Fin (![k, m] i)) ↦ (MeasureTheory.volume : MeasureTheory.Measure ℝ)) e
  have hp := PiLp.volume_preserving_toLp ((i : Fin 2) → Fin (![k, m] i))
  rw [MeasureTheory.volume_pi] at hp
  have h := hp.comp (hr.comp hc)
  have ho := (Matrix.volume_preserving_ofMeasurableEquiv (Fin k) (Fin m) ℝ).symm
    (Matrix.ofMeasurableEquiv (Fin k) (Fin m) ℝ)
  simp only [MeasureTheory.volume_pi] at ho
  refine (h.comp ho).congr (matrixMeasurableEquivTensorTwo k m).measurable
    (MeasureTheory.ae_of_all _ fun X ↦ ?_)
  ext idx
  rw [matrixMeasurableEquivTensorTwo_apply]
  change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e)
      ((MeasurableEquiv.piCurry fun _ _ ↦ ℝ).symm (Matrix.of.symm X)) idx =
    X (idx 0) (idx 1)
  rw [MeasurableEquiv.coe_piCongrLeft e]
  conv_lhs => rw [← e.apply_symm_apply idx]
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

/-- Pointwise bridge relating `PaperLib.RealTensor.vec (matrixEquivTensorTwo k m X)` to `X.vec`
via `finProdFinEquiv`. -/
theorem vec_matrixEquivTensorTwo_apply (k m : ℕ) (X : Matrix (Fin k) (Fin m) ℝ)
    (p : Fin m × Fin k) :
    vec (matrixEquivTensorTwo k m X)
      (Fin.cast (by simp [Fin.prod_univ_two, mul_comm]) (finProdFinEquiv p)) = X.vec p := by
  have hidx : (piFinEquivColex 2 ![k, m]).symm
      (Fin.cast (by simp [Fin.prod_univ_two, mul_comm]) (finProdFinEquiv p)) =
      piFinTwo p.2 p.1 :=
    (Equiv.symm_apply_eq _).mpr (Fin.ext (by
      rw [Fin.val_cast, piFinEquivColex_two_eq_finProdFinEquiv]
      rfl))
  rw [vec_apply, hidx, matrixEquivTensorTwo_apply]
  rfl

/-- Function bridge relating `PaperLib.RealTensor.vec (matrixEquivTensorTwo k m X)` to `X.vec` via
`finProdFinEquiv`. -/
theorem vec_matrixEquivTensorTwo (k m : ℕ) (X : Matrix (Fin k) (Fin m) ℝ) :
    vec (matrixEquivTensorTwo k m X) =
      X.vec ∘ finProdFinEquiv.symm ∘ Fin.cast (by simp [Fin.prod_univ_two, mul_comm]) := by
  ext r
  have h : ∏ i : Fin 2, ![k, m] i = m * k := by simp [Fin.prod_univ_two, mul_comm]
  have hr := vec_matrixEquivTensorTwo_apply k m X (finProdFinEquiv.symm (Fin.cast h r))
  have hp : finProdFinEquiv (finProdFinEquiv.symm (Fin.cast h r)) = Fin.cast h r :=
    Equiv.apply_symm_apply _ _
  rw [hp, Fin.cast_cast, Fin.cast_eq_self] at hr
  exact hr

end OrderTwoBridges

end PaperLib.RealTensor

namespace PaperLib.Matrix

open _root_.Matrix

section MultiModeKronecker

/-- Co-lexicographically linearized matrix of `Matrix.piKronecker A` on `Fin (∏ i, n i)`. -/
@[expose] def piKroneckerMat {d : ℕ} {n : Fin d → ℕ}
    (A : (i : Fin d) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    Matrix (Fin (∏ i, n i)) (Fin (∏ i, n i)) ℝ :=
  (piKronecker A).submatrix
    (RealTensor.piFinEquivColex d n).symm (RealTensor.piFinEquivColex d n).symm

/-- Definitional formula for `PaperLib.Matrix.piKroneckerMat`. -/
theorem piKroneckerMat_def {d : ℕ} {n : Fin d → ℕ}
    (A : (i : Fin d) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    piKroneckerMat A =
      (piKronecker A).submatrix
        (RealTensor.piFinEquivColex d n).symm (RealTensor.piFinEquivColex d n).symm := rfl

/-- Evaluates entry `(r, c)` of `PaperLib.Matrix.piKroneckerMat A`. -/
@[simp, grind =]
theorem piKroneckerMat_apply {d : ℕ} {n : Fin d → ℕ}
    (A : (i : Fin d) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (r c : Fin (∏ i, n i)) :
    piKroneckerMat A r c =
      piKronecker A ((RealTensor.piFinEquivColex d n).symm r)
        ((RealTensor.piFinEquivColex d n).symm c) := rfl

/-- The linearized multi-mode Kronecker product of identity matrices is the identity matrix. -/
@[simp]
theorem piKroneckerMat_one {d : ℕ} {n : Fin d → ℕ} :
    piKroneckerMat (fun i : Fin d ↦ (1 : Matrix (Fin (n i)) (Fin (n i)) ℝ)) = 1 := by
  rw [piKroneckerMat_def, piKronecker_one, Matrix.submatrix_one_equiv]

/-- Transposition distributes over `Matrix.piKronecker`. -/
theorem piKronecker_transpose {d : ℕ} {n : Fin d → ℕ}
    (A : (i : Fin d) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    (piKronecker A)ᵀ = piKronecker (fun i ↦ (A i)ᵀ) := by
  ext α β
  simp [piKronecker_apply]

/-- Transposition distributes over `PaperLib.Matrix.piKroneckerMat`. -/
theorem piKroneckerMat_transpose {d : ℕ} {n : Fin d → ℕ}
    (A : (i : Fin d) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    (piKroneckerMat A)ᵀ = piKroneckerMat (fun i ↦ (A i)ᵀ) := by
  rw [piKroneckerMat_def, piKroneckerMat_def, Matrix.transpose_submatrix, piKronecker_transpose]

/-- Conjugate transposition distributes over `PaperLib.Matrix.piKroneckerMat`. -/
theorem piKroneckerMat_conjTranspose {d : ℕ} {n : Fin d → ℕ}
    (A : (i : Fin d) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    (piKroneckerMat A)ᴴ = piKroneckerMat (fun i ↦ (A i)ᴴ) := by
  rw [piKroneckerMat_def, piKroneckerMat_def, Matrix.conjTranspose_submatrix,
    piKronecker_conjTranspose]

/-- Mixed-product property for `PaperLib.Matrix.piKroneckerMat`. -/
theorem piKroneckerMat_mul {d : ℕ} {n : Fin d → ℕ}
    (A B : (i : Fin d) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    piKroneckerMat (fun i ↦ A i * B i) = piKroneckerMat A * piKroneckerMat B := by
  rw [piKroneckerMat_def, ← piKronecker_mul,
    ← Matrix.submatrix_mul_equiv _ _ _ (RealTensor.piFinEquivColex d n).symm _]
  rfl

/-- Scalar scaling law for `Matrix.piKronecker` across all modes. -/
theorem piKronecker_smul {d : ℕ} {n : Fin d → ℕ} (c : Fin d → ℝ)
    (A : (i : Fin d) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    piKronecker (fun i ↦ c i • A i) = (∏ i : Fin d, c i) • piKronecker A := by
  ext α β
  simp [piKronecker_apply, Finset.prod_mul_distrib]

/-- Scalar scaling law for `PaperLib.Matrix.piKroneckerMat` across all modes. -/
theorem piKroneckerMat_smul {d : ℕ} {n : Fin d → ℕ} (c : Fin d → ℝ)
    (A : (i : Fin d) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    piKroneckerMat (fun i ↦ c i • A i) = (∏ i : Fin d, c i) • piKroneckerMat A := by
  rw [piKroneckerMat_def, piKronecker_smul, Matrix.submatrix_smul]
  rfl

/-- Single-mode scalar scaling for `Matrix.piKronecker`. -/
theorem piKronecker_update_smul {d : ℕ} {n : Fin d → ℕ}
    (A : (i : Fin d) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (i₀ : Fin d) (c : ℝ) :
    piKronecker (Function.update A i₀ (c • A i₀)) = c • piKronecker A := by
  ext α β
  simp only [piKronecker_apply, Matrix.smul_apply, smul_eq_mul]
  conv_lhs =>
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j ↦ Function.update A i₀ (c • A i₀) j (α j) (β j)) (Finset.mem_univ i₀)]
  conv_rhs =>
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ A j (α j) (β j)) (Finset.mem_univ i₀)]
  rw [Function.update_self, Matrix.smul_apply, smul_eq_mul, mul_assoc (c : ℝ)]
  have hprod : ∏ j ∈ Finset.univ.erase i₀, Function.update A i₀ (c • A i₀) j (α j) (β j) =
      ∏ j ∈ Finset.univ.erase i₀, A j (α j) (β j) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod]

/-- Single-mode scalar scaling for `PaperLib.Matrix.piKroneckerMat`. -/
theorem piKroneckerMat_update_smul {d : ℕ} {n : Fin d → ℕ}
    (A : (i : Fin d) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (i₀ : Fin d) (c : ℝ) :
    piKroneckerMat (Function.update A i₀ (c • A i₀)) = c • piKroneckerMat A := by
  rw [piKroneckerMat_def, piKronecker_update_smul, Matrix.submatrix_smul]
  rfl

private def piKroneckerSplitEquiv (d : ℕ) (n : Fin (d + 1) → ℕ) :
    Fin (n (Fin.last d)) × ((i : Fin d) → Fin (n i.castSucc)) ≃
      ((i : Fin (d + 1)) → Fin (n i)) where
  toFun p := Fin.snoc (α := fun i ↦ Fin (n i)) p.2 p.1
  invFun f := (f (Fin.last d), fun i ↦ f i.castSucc)
  left_inv := fun ⟨x, p⟩ ↦ Prod.ext (by simp) (funext fun i ↦ by simp)
  right_inv f := Fin.snoc_init_self f

@[simp]
private theorem piKroneckerSplitEquiv_apply (d : ℕ) (n : Fin (d + 1) → ℕ)
    (p : Fin (n (Fin.last d)) × ((i : Fin d) → Fin (n i.castSucc))) :
    piKroneckerSplitEquiv d n p = Fin.snoc (α := fun i ↦ Fin (n i)) p.2 p.1 := rfl

private theorem piKronecker_submatrix_splitEquiv (d : ℕ) (n : Fin (d + 1) → ℕ)
    (A : (i : Fin (d + 1)) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    (piKronecker A).submatrix (piKroneckerSplitEquiv d n) (piKroneckerSplitEquiv d n) =
      A (Fin.last d) ⊗ₖ piKronecker (fun i : Fin d ↦ A i.castSucc) := by
  ext ⟨i₁, α₁⟩ ⟨i₂, α₂⟩
  simp only [Matrix.submatrix_apply, piKronecker_apply, Matrix.kronecker_apply,
    piKroneckerSplitEquiv_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, mul_comm]

private theorem prod_erase_last_eq (d : ℕ) (n : Fin (d + 1) → ℕ) :
    ∏ j ∈ Finset.univ.erase (Fin.last d), n j = ∏ i : Fin d, n i.castSucc := by
  symm
  refine Finset.prod_bij (fun (i : Fin d) _ ↦ i.castSucc)
    (fun (i : Fin d) _ ↦ Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last i).ne, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨hne, _⟩ := Finset.mem_erase.mp hj
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
  exact ⟨i, Finset.mem_univ i, rfl⟩

private theorem prod_erase_castSucc_eq (d : ℕ) (n : Fin (d + 1) → ℕ) (i : Fin d) :
    ∏ j ∈ Finset.univ.erase i.castSucc, n j =
      (∏ j ∈ Finset.univ.erase i, n j.castSucc) * n (Fin.last d) := by
  have hmem : Fin.last d ∈ Finset.univ.erase i.castSucc :=
    Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last i).ne.symm, Finset.mem_univ _⟩
  rw [← Finset.prod_erase_mul _ n hmem]
  congr 1
  symm
  refine Finset.prod_bij (fun (k : Fin d) _ ↦ k.castSucc) (fun (k : Fin d) hk ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨hk, _⟩ := Finset.mem_erase.mp hk
    exact Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last k).ne,
      Finset.mem_erase.mpr ⟨fun h ↦ hk (Fin.castSucc_inj.mp h), Finset.mem_univ _⟩⟩
  · obtain ⟨hlast, hj'⟩ := Finset.mem_erase.mp hj
    obtain ⟨hi, _⟩ := Finset.mem_erase.mp hj'
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
    exact ⟨k, Finset.mem_erase.mpr ⟨fun h ↦ hi (congrArg Fin.castSucc h), Finset.mem_univ _⟩, rfl⟩

/-- Determinant of a multi-mode Kronecker product:
`(piKronecker A).det = ∏ i : Fin d, (A i).det ^ (∏ j ∈ Finset.univ.erase i, n j)`. -/
theorem det_piKronecker :
    ∀ {d : ℕ} {n : Fin d → ℕ} (A : (i : Fin d) → Matrix (Fin (n i)) (Fin (n i)) ℝ),
      (piKronecker A).det = ∏ i : Fin d, (A i).det ^ (∏ j ∈ Finset.univ.erase i, n j)
  | 0, n, A => by
    have he : Fin 1 ≃ ((i : Fin 0) → Fin (n i)) := Equiv.ofUnique _ _
    rw [← Matrix.det_submatrix_equiv_self he (piKronecker A), Matrix.det_fin_one]
    simp [Finset.univ_eq_empty]
  | d + 1, n, A => by
    rw [← Matrix.det_submatrix_equiv_self (piKroneckerSplitEquiv d n) (piKronecker A),
      piKronecker_submatrix_splitEquiv, Matrix.det_kronecker,
      det_piKronecker (fun i : Fin d ↦ A i.castSucc)]
    simp only [Fintype.card_pi, Fintype.card_fin]
    rw [Fin.prod_univ_castSucc, mul_comm ((A (Fin.last d)).det ^ _)]
    congr 1
    · rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← pow_mul, prod_erase_castSucc_eq]
    · rw [prod_erase_last_eq]

/-- Determinant of a multi-mode Kronecker product when all mode dimensions are positive:
`(piKronecker A).det = ∏ i : Fin d, (A i).det ^ ((∏ j, n j) / n i)`. -/
theorem det_piKronecker_of_pos {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 0 < n i)
    (A : (i : Fin d) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    (piKronecker A).det = ∏ i : Fin d, (A i).det ^ ((∏ j : Fin d, n j) / n i) := by
  rw [det_piKronecker]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hdiv : ∏ j ∈ Finset.univ.erase i, n j = (∏ j : Fin d, n j) / n i :=
    Nat.eq_div_of_mul_eq_left (hn i).ne'
      (Finset.prod_erase_mul Finset.univ n (Finset.mem_univ i))
  rw [hdiv]

/-- Determinant of the co-lexicographically linearized multi-mode Kronecker product. -/
theorem det_piKroneckerMat {d : ℕ} {n : Fin d → ℕ}
    (A : (i : Fin d) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    (piKroneckerMat A).det = ∏ i : Fin d, (A i).det ^ (∏ j ∈ Finset.univ.erase i, n j) := by
  rw [piKroneckerMat_def, Matrix.det_submatrix_equiv_self, det_piKronecker]

/-- Determinant of `PaperLib.Matrix.piKroneckerMat` when all mode dimensions are positive. -/
theorem det_piKroneckerMat_of_pos {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 0 < n i)
    (A : (i : Fin d) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    (piKroneckerMat A).det = ∏ i : Fin d, (A i).det ^ ((∏ j : Fin d, n j) / n i) := by
  rw [piKroneckerMat_def, Matrix.det_submatrix_equiv_self, det_piKronecker_of_pos hn]

/-- Unconditional inverse of a multi-mode Kronecker product over `ℝ`:
`(piKronecker A)⁻¹ = piKronecker (fun i ↦ (A i)⁻¹)`. -/
theorem inv_piKronecker {d : ℕ} {n : Fin d → ℕ}
    (A : (i : Fin d) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    (piKronecker A)⁻¹ = piKronecker (fun i ↦ (A i)⁻¹) := by
  by_cases h : ∀ i, IsUnit (A i).det
  · refine Matrix.inv_eq_right_inv ?_
    rw [piKronecker_mul]
    have h1 : (fun i ↦ A i * (A i)⁻¹) =
        fun i : Fin d ↦ (1 : Matrix (Fin (n i)) (Fin (n i)) ℝ) :=
      funext fun i ↦ Matrix.mul_nonsing_inv (A i) (h i)
    rw [h1, piKronecker_one]
  · push Not at h
    obtain ⟨i₀, hi₀⟩ := h
    rcases isEmpty_or_nonempty ((i : Fin d) → Fin (n i)) with hempty | ⟨⟨f⟩⟩
    · exact Subsingleton.elim _ _
    · have hdet₀ : (A i₀).det = 0 := not_not.mp (isUnit_iff_ne_zero.not.mp hi₀)
      have hexp : ∏ j ∈ Finset.univ.erase i₀, n j ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ (Fin.pos (f j)).ne'
      have hdet : (piKronecker A).det = 0 := by
        rw [det_piKronecker]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hdet₀, zero_pow hexp])
      have hnot : ¬ IsUnit (piKronecker A).det := by rw [hdet]; exact (@not_isUnit_zero ℝ _ _)
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hnot]
      have hinv₀ : (A i₀)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit (A i₀) hi₀
      ext α β
      rw [piKronecker_apply, Matrix.zero_apply]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [hinv₀, Matrix.zero_apply]

/-- Unconditional inverse of the linearized multi-mode Kronecker product over `ℝ`:
`(piKroneckerMat A)⁻¹ = piKroneckerMat (fun i ↦ (A i)⁻¹)`. -/
theorem inv_piKroneckerMat {d : ℕ} {n : Fin d → ℕ}
    (A : (i : Fin d) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    (piKroneckerMat A)⁻¹ = piKroneckerMat (fun i ↦ (A i)⁻¹) := by
  rw [piKroneckerMat_def, Matrix.inv_submatrix_equiv, inv_piKronecker, ← piKroneckerMat_def]

/-- `Matrix.piKronecker` preserves symmetry. -/
theorem IsSymm.piKronecker {d : ℕ} {n : Fin d → ℕ}
    {A : (i : Fin d) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hA : ∀ i, (A i).IsSymm) : (piKronecker A).IsSymm := by
  ext α β
  simp [piKronecker_apply, (hA _).apply]

/-- `PaperLib.Matrix.piKroneckerMat` preserves symmetry. -/
theorem IsSymm.piKroneckerMat {d : ℕ} {n : Fin d → ℕ}
    {A : (i : Fin d) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hA : ∀ i, (A i).IsSymm) : (piKroneckerMat A).IsSymm :=
  (IsSymm.piKronecker hA).submatrix _

/-- `PaperLib.Matrix.piKroneckerMat` preserves Hermitian symmetry. -/
theorem IsHermitian.piKroneckerMat {d : ℕ} {n : Fin d → ℕ}
    {A : (i : Fin d) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hA : ∀ i, (A i).IsHermitian) : (piKroneckerMat A).IsHermitian :=
  (_root_.Matrix.IsHermitian.piKronecker hA).submatrix _

/-- `PaperLib.Matrix.piKroneckerMat` preserves positive semidefiniteness. -/
theorem PosSemidef.piKroneckerMat {d : ℕ} {n : Fin d → ℕ}
    {A : (i : Fin d) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hA : ∀ i, (A i).PosSemidef) : (piKroneckerMat A).PosSemidef :=
  (_root_.Matrix.PosSemidef.piKronecker hA).submatrix _

/-- `PaperLib.Matrix.piKroneckerMat` preserves positive definiteness. -/
theorem PosDef.piKroneckerMat {d : ℕ} {n : Fin d → ℕ}
    {A : (i : Fin d) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hA : ∀ i, (A i).PosDef) : (piKroneckerMat A).PosDef :=
  (_root_.Matrix.PosDef.piKronecker hA).submatrix (Equiv.injective _)

section OrderTwoKronecker

/-- Dependent pair of square matrices `(U, V)` indexed by `i : Fin 2` with mode sizes `![k, m]`. -/
@[expose] def matFinTwo {k m : ℕ} (U : Matrix (Fin k) (Fin k) ℝ) (V : Matrix (Fin m) (Fin m) ℝ) :
    (i : Fin 2) → Matrix (Fin (![k, m] i)) (Fin (![k, m] i)) ℝ
  | ⟨0, _⟩ => U
  | ⟨1, _⟩ => V

@[simp, grind =]
theorem matFinTwo_zero {k m : ℕ} (U : Matrix (Fin k) (Fin k) ℝ)
    (V : Matrix (Fin m) (Fin m) ℝ) : matFinTwo U V 0 = U := rfl

@[simp, grind =]
theorem matFinTwo_one {k m : ℕ} (U : Matrix (Fin k) (Fin k) ℝ)
    (V : Matrix (Fin m) (Fin m) ℝ) : matFinTwo U V 1 = V := rfl

/-- Order-2 `Matrix.piKronecker` bridge: reindexing `piKronecker (matFinTwo U V)` along
`PaperLib.RealTensor.prodEquivPiFinTwo k m` yields the bipartite Kronecker product `V ⊗ₖ U`. -/
theorem piKronecker_two_eq (k m : ℕ) (U : Matrix (Fin k) (Fin k) ℝ)
    (V : Matrix (Fin m) (Fin m) ℝ) :
    (piKronecker (matFinTwo U V)).submatrix
      (RealTensor.prodEquivPiFinTwo k m) (RealTensor.prodEquivPiFinTwo k m) = V ⊗ₖ U := by
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  simp [piKronecker_apply, Fin.prod_univ_two, mul_comm]

/-- Order-2 `Matrix.piKronecker` bridge for arbitrary dependent pairs
`A : (i : Fin 2) → Matrix (Fin (![k, m] i)) (Fin (![k, m] i)) ℝ`. -/
theorem piKronecker_two_pi_eq (k m : ℕ)
    (A : (i : Fin 2) → Matrix (Fin (![k, m] i)) (Fin (![k, m] i)) ℝ) :
    (piKronecker A).submatrix
      (RealTensor.prodEquivPiFinTwo k m) (RealTensor.prodEquivPiFinTwo k m) =
      (A 1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (A 0 : Matrix (Fin k) (Fin k) ℝ) := by
  have hA : A = matFinTwo (A 0) (A 1) := by
    funext i
    fin_cases i <;> rfl
  rw [hA]
  exact piKronecker_two_eq k m (A 0) (A 1)

/-- Order-2 `PaperLib.Matrix.piKroneckerMat` bridge: reindexing `piKroneckerMat (matFinTwo U V)`
along `finProdFinEquiv` yields the bipartite Kronecker product `V ⊗ₖ U`. -/
theorem piKroneckerMat_two_eq (k m : ℕ) (U : Matrix (Fin k) (Fin k) ℝ)
    (V : Matrix (Fin m) (Fin m) ℝ) :
    (piKroneckerMat (matFinTwo U V)).submatrix
      (Fin.cast (by simp [Fin.prod_univ_two, mul_comm]) ∘ finProdFinEquiv)
      (Fin.cast (by simp [Fin.prod_univ_two, mul_comm]) ∘ finProdFinEquiv) = V ⊗ₖ U := by
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  have h1 : (RealTensor.piFinEquivColex 2 ![k, m]).symm
      (Fin.cast (by simp [Fin.prod_univ_two, mul_comm]) (finProdFinEquiv (j₁, i₁))) =
      RealTensor.piFinTwo i₁ j₁ :=
    (Equiv.symm_apply_eq _).mpr (Fin.ext (by
      rw [Fin.val_cast, RealTensor.piFinEquivColex_two_eq_finProdFinEquiv]
      rfl))
  have h2 : (RealTensor.piFinEquivColex 2 ![k, m]).symm
      (Fin.cast (by simp [Fin.prod_univ_two, mul_comm]) (finProdFinEquiv (j₂, i₂))) =
      RealTensor.piFinTwo i₂ j₂ :=
    (Equiv.symm_apply_eq _).mpr (Fin.ext (by
      rw [Fin.val_cast, RealTensor.piFinEquivColex_two_eq_finProdFinEquiv]
      rfl))
  simp [piKroneckerMat_apply, h1, h2, Fin.prod_univ_two, mul_comm]

end OrderTwoKronecker

end MultiModeKronecker

end PaperLib.Matrix

namespace PaperLib.RealTensor

section OrderTwoTrace

/-- Bilinear Kronecker inner-product identity on order-2 tensors:
`⟪matrixEquivTensorTwo k m X, (piKronecker (matFinTwo U V)).toEuclideanLin
(matrixEquivTensorTwo k m Y)⟫_ℝ = (Vᵀ * Xᵀ * U * Y).trace`. -/
theorem inner_piKronecker_two_eq_trace (k m : ℕ) (U : Matrix (Fin k) (Fin k) ℝ)
    (V : Matrix (Fin m) (Fin m) ℝ) (X Y : Matrix (Fin k) (Fin m) ℝ) :
    ⟪matrixEquivTensorTwo k m X,
        (_root_.Matrix.piKronecker (PaperLib.Matrix.matFinTwo U V)).toEuclideanLin
          (matrixEquivTensorTwo k m Y)⟫_ℝ =
      (Vᵀ * Xᵀ * U * Y).trace := by
  have hX : ∀ α : (i : Fin 2) → Fin (![k, m] i),
      (matrixEquivTensorTwo k m X).ofLp α = X (α 0) (α 1) := by
    intro α
    rw [matrixEquivTensorTwo_def]
  have hY : ∀ β : (i : Fin 2) → Fin (![k, m] i),
      (matrixEquivTensorTwo k m Y).ofLp β = Y (β 0) (β 1) := by
    intro β
    rw [matrixEquivTensorTwo_def]
  have hsum :
      ⟪matrixEquivTensorTwo k m X,
          (_root_.Matrix.piKronecker (PaperLib.Matrix.matFinTwo U V)).toEuclideanLin
            (matrixEquivTensorTwo k m Y)⟫_ℝ =
        X.vec ⬝ᵥ ((V ⊗ₖ U) *ᵥ Y.vec) := by
    rw [PiLp.inner_apply]
    have hcoord (α : (i : Fin 2) → Fin (![k, m] i)) :
        ((_root_.Matrix.piKronecker (PaperLib.Matrix.matFinTwo U V)).toEuclideanLin
          (matrixEquivTensorTwo k m Y)) α =
          ∑ β : (i : Fin 2) → Fin (![k, m] i),
            _root_.Matrix.piKronecker (PaperLib.Matrix.matFinTwo U V) α β * Y (β 0) (β 1) := by
      change (_root_.Matrix.piKronecker (PaperLib.Matrix.matFinTwo U V) *ᵥ
        (matrixEquivTensorTwo k m Y).ofLp) α = _
      simp only [_root_.Matrix.mulVec, dotProduct, hY]
    simp_rw [RCLike.inner_apply, conj_trivial, hcoord, hX]
    rw [Fintype.sum_equiv (prodEquivPiFinTwo k m).symm
      (fun α ↦ (∑ β, _root_.Matrix.piKronecker (PaperLib.Matrix.matFinTwo U V) α β *
        Y (β 0) (β 1)) * X (α 0) (α 1))
      (fun p : Fin m × Fin k ↦ X.vec p * ((V ⊗ₖ U) *ᵥ Y.vec) p) fun α ↦ ?_]
    · rfl
    · rw [mul_comm]
      change X (α 0) (α 1) * _ = X (α 0) (α 1) * ((V ⊗ₖ U) *ᵥ Y.vec) (α 1, α 0)
      congr 1
      rw [_root_.Matrix.mulVec, dotProduct]
      refine Fintype.sum_equiv (prodEquivPiFinTwo k m).symm
        (fun β ↦ _root_.Matrix.piKronecker (PaperLib.Matrix.matFinTwo U V) α β * Y (β 0) (β 1))
        (fun q : Fin m × Fin k ↦ (V ⊗ₖ U) (α 1, α 0) q * Y.vec q) fun β ↦ ?_
      simp [_root_.Matrix.piKronecker_apply, Fin.prod_univ_two, mul_comm]
  rw [hsum, _root_.Matrix.vec_dotProduct_kronecker_mulVec_vec, _root_.Matrix.trace_mul_comm]
  simp only [_root_.Matrix.mul_assoc]

/-- Symmetric bipartite Kronecker inner-product identity: when `V` is symmetric,
`⟪matrixEquivTensorTwo k m X, (piKronecker (matFinTwo U V)).toEuclideanLin
(matrixEquivTensorTwo k m Y)⟫_ℝ = (V * Xᵀ * U * Y).trace`. -/
theorem inner_piKronecker_two_eq_trace_of_isSymm (k m : ℕ) (U : Matrix (Fin k) (Fin k) ℝ)
    {V : Matrix (Fin m) (Fin m) ℝ} (hV : V.IsSymm) (X Y : Matrix (Fin k) (Fin m) ℝ) :
    ⟪matrixEquivTensorTwo k m X,
        (_root_.Matrix.piKronecker (PaperLib.Matrix.matFinTwo U V)).toEuclideanLin
          (matrixEquivTensorTwo k m Y)⟫_ℝ =
      (V * Xᵀ * U * Y).trace := by
  rw [inner_piKronecker_two_eq_trace, hV.eq]

end OrderTwoTrace

end PaperLib.RealTensor

section Witnesses

namespace PaperLib.Matrix

open _root_.Matrix

/-- First `2 × 2` symmetric positive-definite witness factor. -/
@[expose] def orderThreeWitnessMat0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

/-- Second `3 × 3` symmetric positive-definite tridiagonal witness factor. -/
@[expose] def orderThreeWitnessMat1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 3 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0

/-- Third `2 × 2` symmetric positive-definite witness factor. -/
@[expose] def orderThreeWitnessMat2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if (i : ℕ) = 0 then 4 else 2) else -1

private theorem posDef_orderThreeWitnessMat0 : orderThreeWitnessMat0.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; simp [orderThreeWitnessMat0, eq_comm]
  · have hq : star x ⬝ᵥ orderThreeWitnessMat0 *ᵥ x =
        (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [orderThreeWitnessMat0, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hq]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    fin_cases i <;> dsimp at hi
    · linarith [sq_nonneg (x 0 + x 1), sq_pos_of_ne_zero hi, sq_nonneg (x 1)]
    · linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_pos_of_ne_zero hi]

private theorem posDef_orderThreeWitnessMat1 : orderThreeWitnessMat1.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; simp [orderThreeWitnessMat1, eq_comm, or_comm]
  · have hq : star x ⬝ᵥ orderThreeWitnessMat1 *ᵥ x =
        (x 0 + x 1) ^ 2 + (x 1 + x 2) ^ 2 + 2 * x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 := by
      simp [orderThreeWitnessMat1, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      ring
    rw [hq]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    fin_cases i <;> dsimp at hi
    · linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2),
        sq_pos_of_ne_zero hi, sq_nonneg (x 1), sq_nonneg (x 2)]
    · linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2),
        sq_nonneg (x 0), sq_pos_of_ne_zero hi, sq_nonneg (x 2)]
    · linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2),
        sq_nonneg (x 0), sq_nonneg (x 1), sq_pos_of_ne_zero hi]

private theorem posDef_orderThreeWitnessMat2 : orderThreeWitnessMat2.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [orderThreeWitnessMat2]
  · have hq : star x ⬝ᵥ orderThreeWitnessMat2 *ᵥ x =
        (x 0 - x 1) ^ 2 + 3 * x 0 ^ 2 + x 1 ^ 2 := by
      simp [orderThreeWitnessMat2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hq]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    fin_cases i <;> dsimp at hi
    · linarith [sq_nonneg (x 0 - x 1), sq_pos_of_ne_zero hi, sq_nonneg (x 1)]
    · linarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_pos_of_ne_zero hi]

/-- Concrete order-3 tuple of nontrivial non-diagonal positive-definite matrices of dimensions
`2 × 2`, `3 × 3`, and `2 × 2` (`n = ![2, 3, 2]`). -/
@[expose] def orderThreeKronWitness :
    (i : Fin 3) → Matrix (Fin (![2, 3, 2] i)) (Fin (![2, 3, 2] i)) ℝ
  | 0 => orderThreeWitnessMat0
  | 1 => orderThreeWitnessMat1
  | 2 => orderThreeWitnessMat2

/-- Each mode matrix in `PaperLib.Matrix.orderThreeKronWitness` is positive definite. -/
theorem posDef_orderThreeKronWitness (i : Fin 3) :
    (orderThreeKronWitness i).PosDef := by
  fin_cases i
  · exact posDef_orderThreeWitnessMat0
  · exact posDef_orderThreeWitnessMat1
  · exact posDef_orderThreeWitnessMat2

/-- The `2 × 3 × 2` multi-mode Kronecker product
`Matrix.piKronecker PaperLib.Matrix.orderThreeKronWitness` is positive definite. -/
theorem posDef_piKronecker_orderThreeKronWitness :
    (piKronecker orderThreeKronWitness).PosDef :=
  _root_.Matrix.PosDef.piKronecker posDef_orderThreeKronWitness

/-- The linearized `12 × 12` multi-mode Kronecker product
`PaperLib.Matrix.piKroneckerMat PaperLib.Matrix.orderThreeKronWitness` is positive definite. -/
theorem posDef_piKroneckerMat_orderThreeKronWitness :
    (piKroneckerMat orderThreeKronWitness).PosDef :=
  PosDef.piKroneckerMat posDef_orderThreeKronWitness

/-- Exact determinant of `Matrix.piKronecker PaperLib.Matrix.orderThreeKronWitness` computed via
`PaperLib.Matrix.det_piKronecker_of_pos`: `3 ^ 6 * 21 ^ 4 * 7 ^ 6`. -/
theorem det_piKronecker_orderThreeKronWitness :
    (piKronecker orderThreeKronWitness).det = 3 ^ 6 * 21 ^ 4 * 7 ^ 6 := by
  have hpos : ∀ i : Fin 3, 0 < (![2, 3, 2] i) := by decide
  rw [det_piKronecker_of_pos hpos, Fin.prod_univ_three]
  have h0 : orderThreeWitnessMat0.det = 3 := by
    simp [orderThreeWitnessMat0, Matrix.det_fin_two]
    norm_num
  have h1 : orderThreeWitnessMat1.det = 21 := by
    simp [orderThreeWitnessMat1, Matrix.det_fin_three]
    norm_num
  have h2 : orderThreeWitnessMat2.det = 7 := by
    simp [orderThreeWitnessMat2, Matrix.det_fin_two]
    norm_num
  have hprod : ∏ j : Fin 3, (![2, 3, 2] j) = 12 := by decide
  change orderThreeWitnessMat0.det ^ ((∏ j : Fin 3, ![2, 3, 2] j) / 2) *
      orderThreeWitnessMat1.det ^ ((∏ j : Fin 3, ![2, 3, 2] j) / 3) *
      orderThreeWitnessMat2.det ^ ((∏ j : Fin 3, ![2, 3, 2] j) / 2) = _
  rw [h0, h1, h2, hprod]

/-- Inverse identity for `PaperLib.Matrix.orderThreeKronWitness` via
`PaperLib.Matrix.inv_piKronecker`:
`(piKronecker orderThreeKronWitness)⁻¹ = piKronecker (fun i ↦ (orderThreeKronWitness i)⁻¹)`
and its right inverse product is `1`. -/
theorem inv_piKronecker_orderThreeKronWitness :
    (piKronecker orderThreeKronWitness)⁻¹ =
      piKronecker (fun i ↦ (orderThreeKronWitness i)⁻¹) ∧
    piKronecker orderThreeKronWitness *
      piKronecker (fun i ↦ (orderThreeKronWitness i)⁻¹) = 1 := by
  refine ⟨inv_piKronecker _, ?_⟩
  have hunit : IsUnit (piKronecker orderThreeKronWitness).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp posDef_piKronecker_orderThreeKronWitness.isUnit
  rw [← inv_piKronecker, Matrix.mul_nonsing_inv _ hunit]

end PaperLib.Matrix

namespace PaperLib.RealTensor

/-- Mode vector tuple for the order-3 tensor witness `PaperLib.RealTensor.orderThreeKronTensor`. -/
@[expose] noncomputable def orderThreeWitnessVec :
    (i : Fin 3) → EuclideanSpace ℝ (Fin (![2, 3, 2] i))
  | 0 => WithLp.toLp 2 ![2, -1]
  | 1 => WithLp.toLp 2 ![1, 3, -2]
  | 2 => WithLp.toLp 2 ![5, 4]

/-- Distinguished multi-index `(1, 2, 1)` in `(i : Fin 3) → Fin (![2, 3, 2] i)`. -/
@[expose] def orderThreeWitnessIdx : (i : Fin 3) → Fin (![2, 3, 2] i)
  | 0 => ⟨1, Nat.one_lt_two⟩
  | 1 => ⟨2, Nat.lt_succ_self 2⟩
  | 2 => ⟨1, Nat.one_lt_two⟩

/-- Concrete order-3 tensor of shape `![2, 3, 2]` built as a rank-1 outer product. -/
@[expose] noncomputable def orderThreeKronTensor : RealTensor 3 ![2, 3, 2] :=
  outerProd (d := 3) (n := ![2, 3, 2]) orderThreeWitnessVec

/-- Co-lexicographic vectorization of `PaperLib.RealTensor.orderThreeKronTensor` evaluates at
linear index `1 + 2 * 2 + 6 * 1 = 11` (corresponding to multi-index `(1, 2, 1)`) to
`(-1) * (-2) * 4 = 8`. -/
theorem vecMeasurableEquiv_orderThreeKronTensor :
    vecMeasurableEquiv 3 ![2, 3, 2] orderThreeKronTensor
      ⟨11, by decide⟩ = 8 := by
  have hcolex : (piFinEquivColex 3 ![2, 3, 2]).symm ⟨11, by decide⟩ =
      orderThreeWitnessIdx := by
    refine (Equiv.symm_apply_eq _).mpr (Fin.ext ?_)
    rw [piFinEquivColex_succ_val 2 ![2, 3, 2],
      piFinEquivColex_succ_val 1
        (fun i : Fin 2 ↦ (![2, 3, 2] : Fin 3 → ℕ) i.castSucc),
      piFinEquivColex_succ_val 0
        (fun i : Fin 1 ↦ (![2, 3, 2] : Fin 3 → ℕ) i.castSucc.castSucc)]
    simp [orderThreeWitnessIdx, Fin.prod_univ_two]
  have hval : vec orderThreeKronTensor ⟨11, by decide⟩ =
      orderThreeKronTensor orderThreeWitnessIdx :=
    congrArg orderThreeKronTensor hcolex
  have h0 : (orderThreeWitnessVec 0).ofLp (orderThreeWitnessIdx 0) = -1 := rfl
  have h1 : (orderThreeWitnessVec 1).ofLp (orderThreeWitnessIdx 1) = -2 := rfl
  have h2 : (orderThreeWitnessVec 2).ofLp (orderThreeWitnessIdx 2) = 4 := rfl
  rw [vecMeasurableEquiv_apply, PiLp.toLp_apply]
  refine hval.trans ?_
  rw [orderThreeKronTensor, outerProd_apply, Fin.prod_univ_three, h0, h1, h2]
  norm_num

/-- Lebesgue volume preservation on the `2 × 3 × 2` tensor space
`PaperLib.RealTensor 3 ![2, 3, 2]`. -/
theorem volume_preserving_vecMeasurableEquiv_orderThree :
    MeasureTheory.MeasurePreserving (vecMeasurableEquiv 3 ![2, 3, 2])
      MeasureTheory.volume MeasureTheory.volume :=
  volume_preserving_vecMeasurableEquiv 3 ![2, 3, 2]

end PaperLib.RealTensor

end Witnesses
