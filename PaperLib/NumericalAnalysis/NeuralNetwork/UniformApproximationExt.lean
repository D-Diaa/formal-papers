module

public import PaperLib.NumericalAnalysis.NeuralNetwork.HatPartition
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Everywhere-Uniform Deep ReLU Approximation via Hat Partitions of Unity

This module establishes everywhere-uniform deep ReLU neural network approximation of multivariate
`λ`-Hölder functions on `[0, 1]^z` and bounded boxes `[-R, R]^z`, eliminating the trifling-set
exceptional region via tensor-product ReLU hat partitions of unity and zero-preserving Yarotsky
multiplication.

## Main definitions and theorems

* `NeuralNetwork.ANN.multiHatRelu`, `NeuralNetwork.ANN.localScaledTaylorRelu`,
  `NeuralNetwork.ANN.localPairBranchRelu`, `NeuralNetwork.ANN.localTaylorHatRelu`: local
  multi-dimensional hat-partition Taylor networks on `unitCube z` with exact inactive-cell
  vanishing `ANN.realizeAt_localTaylorHatRelu_eq_zero_of_multiHatFun_eq_zero` and local accuracy
  `ANN.abs_realizeAt_localTaylorHatRelu_sub_le`.
* `NeuralNetwork.ANN.holderHatApproxRelu`,
  `NeuralNetwork.ANN.abs_realizeEuclidScalar_holderHatApproxRelu_sub_le`: global ReLU hat-partition
  Taylor network and its explicit pointwise error bound everywhere on `unitCube z`.
* `NeuralNetwork.exists_ann_holder_uniform_approx`: everywhere-uniform deep ReLU approximation
  of `InHolderClass z lam B₀` on `unitCube z` to accuracy `ε ∈ (0, 1]` with depth
  `O_{z, lam, B₀}(log (1 / ε) + 1)` and hidden width
  `O_{z, lam, B₀}(ε ^ (-z / lam) * (log (1 / ε) + 1))`.
* `NeuralNetwork.closedBox`, `NeuralNetwork.cubeToBox`, `NeuralNetwork.boxToCube`,
  `NeuralNetwork.ANN.stackBoxScalarNets`, `NeuralNetwork.exists_uniform_relu_arch_approx`:
  uniform-architecture `(D, W)` vector-valued approximation of `m`-tuples of `λ`-Hölder
  functions on `[-R, R]^z`.
* Concrete positive witnesses (`hat1DRelu_partition_witness`, `sqNormFun_inHolderClass`,
  `exists_ann_approx_sqNorm`) and negative failure witnesses
  (`yarotskySquareRelu_failure_outside_unitInterval`, `hatApprox_failure_outside_unitCube`,
  `exists_single_layer_not_uniform_pad_narrow`).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace NeuralNetwork

/-! ### Local Taylor-Hat Networks and Uniform Hölder Approximation -/

namespace ANN

/-- Depth-2 chain realizing `x ↦ (hatReluFun (N * x j - m j))_j : Fin z → ℝ`. -/
def multiHatReluChain (z N : ℕ) (m : Fin z → Fin (N + 1)) : ANNChain z z :=
  ANNChain.cons
    ({ weight := Matrix.of fun row j ↦
        if (finProdFinEquiv.symm row).1 = j then (N : ℝ) else 0
       bias := fun row ↦ -(m (finProdFinEquiv.symm row).1 : ℝ) +
          (![1, 0, -1] : Fin 3 → ℝ) (finProdFinEquiv.symm row).2 } :
      AffineLayer z (z * 3))
    (ANNChain.single
      ({ weight := Matrix.of fun j row ↦
          if (finProdFinEquiv.symm row).1 = j then
            (![1, -2, 1] : Fin 3 → ℝ) (finProdFinEquiv.symm row).2
          else 0
         bias := 0 } : AffineLayer (z * 3) z))

/-- Depth-2 ReLU network `ℝ^z → ℝ^z` of hidden width `3 * z` evaluating all `z` univariate hat
factors `(hatReluFun (N * x j - m j))_j`. -/
def multiHatRelu (z N : ℕ) (m : Fin z → Fin (N + 1)) : ANN :=
  ANN.mk z z (multiHatReluChain z N m)

@[simp, grind =] lemma inDim_multiHatRelu (z N : ℕ) (m : Fin z → Fin (N + 1)) :
    (multiHatRelu z N m).inDim = z := rfl

@[simp, grind =] lemma outDim_multiHatRelu (z N : ℕ) (m : Fin z → Fin (N + 1)) :
    (multiHatRelu z N m).outDim = z := rfl

@[simp, grind =] lemma length_multiHatRelu (z N : ℕ) (m : Fin z → Fin (N + 1)) :
    (multiHatRelu z N m).length = 2 := rfl

lemma maxHiddenWidth_multiHatRelu_le (z N : ℕ) (m : Fin z → Fin (N + 1)) :
    (multiHatRelu z N m).maxHiddenWidth ≤ 3 * z := by
  rw [maxHiddenWidth_le_iff]; intro k _ hk₂; rw [length_multiHatRelu] at hk₂
  have hk : k = 1 := by omega
  subst hk; change z * 3 ≤ 3 * z; omega

@[simp, grind =]
theorem realizeAt_multiHatRelu (z N : ℕ) (m : Fin z → Fin (N + 1)) (x : Fin z → ℝ) :
    (multiHatRelu z N m).realizeAt relu (inDim_multiHatRelu z N m) (outDim_multiHatRelu z N m) x =
      fun j : Fin z ↦ hatReluFun ((N : ℝ) * x j - (m j : ℝ)) := by
  ext j; change (multiHatReluChain z N m).realize relu x j = _
  rw [multiHatReluChain, ANNChain.realize_cons, ANNChain.realize_single]
  simp only [AffineLayer.eval_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
    Pi.zero_apply, multidimAct_apply, add_zero]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hinner : ∀ j' : Fin z,
      (∑ j'' : Fin z, (if j' = j'' then (N : ℝ) else 0) * x j'') = (N : ℝ) * x j' :=
    fun j' ↦ by simp [Finset.sum_ite_eq]
  simp only [Equiv.symm_apply_apply, hinner]
  rw [Finset.sum_eq_single j (fun j' _ hj' ↦ Finset.sum_eq_zero fun b _ ↦ by simp [hj'])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp only [↓reduceIte, Fin.sum_univ_three, Fin.isValue, hatReluFun_def]
  rw [show (![(1 : ℝ), -2, 1] 0) = 1 from rfl, show (![(1 : ℝ), -2, 1] 1) = -2 from rfl,
    show (![(1 : ℝ), -2, 1] 2) = 1 from rfl,
    show (![(1 : ℝ), 0, -1] 0) = 1 from rfl, show (![(1 : ℝ), 0, -1] 1) = 0 from rfl,
    show (![(1 : ℝ), 0, -1] 2) = -1 from rfl]; ring

/-- Affine input layer mapping `x : Fin z → ℝ` to
`Fin.append (fun idx ↦ (taylorTermCount z s : ℝ)⁻¹ * a idx) (fun j ↦ x j - c j)`. -/
noncomputable def taylorScaledInputLayer (z s : ℕ) (a : Fin (taylorTermCount z s) → ℝ)
    (c : Fin z → ℝ) : AffineLayer z (taylorTermCount z s + z) where
  weight := Matrix.of fun row j ↦
    Fin.addCases (fun _ ↦ 0) (fun j' ↦ if j' = j then (1 : ℝ) else 0) row
  bias := Fin.addCases (fun idx ↦ ((taylorTermCount z s : ℝ)⁻¹) * a idx) (fun j ↦ -c j)

@[simp, grind =] lemma eval_taylorScaledInputLayer (z s : ℕ) (a : Fin (taylorTermCount z s) → ℝ)
    (c : Fin z → ℝ) (x : Fin z → ℝ) :
    (taylorScaledInputLayer z s a c).eval x =
      Fin.append (fun idx ↦ ((taylorTermCount z s : ℝ)⁻¹) * a idx) (fun j ↦ x j - c j) := by
  ext row; refine Fin.addCases (fun r ↦ ?_) (fun j ↦ ?_) row
  · simp [taylorScaledInputLayer, Matrix.mulVec, dotProduct, Fin.append_left]
  · simp [taylorScaledInputLayer, Matrix.mulVec, dotProduct, Fin.append_right, sub_eq_add_neg]

/-- Scaled and `[-1, 1]`-clipped local degree-`s` Taylor polynomial ReLU network `ℝ^z → ℝ¹`
centered at `c` with Taylor coefficients `a`: realizes `B₀⁻¹ * taylorEvalRelu (M⁻¹ * a, x - c)`. -/
noncomputable def localScaledTaylorRelu (z s r : ℕ) (B₀ : ℝ)
    (a : Fin (taylorTermCount z s) → ℝ) (c : Fin z → ℝ) : ANN :=
  (scalarMul B₀⁻¹ (taylorEvalRelu z s r B₀)).comp
    (single (taylorScaledInputLayer z s a c))
    ((inDim_scalarMul B₀⁻¹ _).trans
      ((inDim_taylorEvalRelu z s r B₀).trans
        (outDim_single (taylorScaledInputLayer z s a c)).symm))

@[simp, grind =] lemma inDim_localScaledTaylorRelu (z s r : ℕ) (B₀ : ℝ)
    (a : Fin (taylorTermCount z s) → ℝ) (c : Fin z → ℝ) :
    (localScaledTaylorRelu z s r B₀ a c).inDim = z := rfl

@[simp, grind =] lemma outDim_localScaledTaylorRelu (z s r : ℕ) (B₀ : ℝ)
    (a : Fin (taylorTermCount z s) → ℝ) (c : Fin z → ℝ) :
    (localScaledTaylorRelu z s r B₀ a c).outDim = 1 :=
  outDim_taylorEvalRelu z s r B₀

@[simp, grind =] lemma length_localScaledTaylorRelu (z s r : ℕ) (B₀ : ℝ)
    (a : Fin (taylorTermCount z s) → ℝ) (c : Fin z → ℝ) :
    (localScaledTaylorRelu z s r B₀ a c).length = (s + 1) * (r + 2) + 2 := by
  rw [localScaledTaylorRelu, length_comp, length_scalarMul, length_taylorEvalRelu,
    length_single]; omega

lemma maxHiddenWidth_localScaledTaylorRelu_le (z s r : ℕ) (B₀ : ℝ)
    (a : Fin (taylorTermCount z s) → ℝ) (c : Fin z → ℝ) :
    (localScaledTaylorRelu z s r B₀ a c).maxHiddenWidth ≤
      taylorTermCount z s * (2 * s + 12) + 2 := by
  rw [localScaledTaylorRelu, maxHiddenWidth_comp, maxHiddenWidth_scalarMul,
    maxHiddenWidth_single, Nat.max_zero]
  have := maxHiddenWidth_taylorEvalRelu_le z s r B₀; omega

private lemma realizeAt_localScaledTaylorRelu_eq (z s r : ℕ) (B₀ : ℝ)
    (a : Fin (taylorTermCount z s) → ℝ) (c : Fin z → ℝ) (x : Fin z → ℝ) :
    (localScaledTaylorRelu z s r B₀ a c).realizeAt relu
        (inDim_localScaledTaylorRelu z s r B₀ a c)
        (outDim_localScaledTaylorRelu z s r B₀ a c) x 0 =
      B₀⁻¹ * (taylorEvalRelu z s r B₀).realizeAt relu
        (inDim_taylorEvalRelu z s r B₀) (outDim_taylorEvalRelu z s r B₀)
        (Fin.append (fun idx ↦ ((taylorTermCount z s : ℝ)⁻¹) * a idx) (fun j ↦ x j - c j)) 0 := by
  have hin := inDim_localScaledTaylorRelu z s r B₀ a c
  have hout := outDim_localScaledTaylorRelu z s r B₀ a c
  change (localScaledTaylorRelu z s r B₀ a c).realizeAt relu hin hout x 0 = _
  revert hin hout; generalize hΦ : localScaledTaylorRelu z s r B₀ a c = Φ; intro hin hout
  have hdef : Φ = (scalarMul B₀⁻¹ (taylorEvalRelu z s r B₀)).comp
      (single (taylorScaledInputLayer z s a c))
      ((inDim_scalarMul B₀⁻¹ _).trans
        ((inDim_taylorEvalRelu z s r B₀).trans
          (outDim_single (taylorScaledInputLayer z s a c)).symm)) := hΦ.symm
  subst hdef
  rw [congrFun (realizeAt_comp (scalarMul B₀⁻¹ (taylorEvalRelu z s r B₀))
    (single (taylorScaledInputLayer z s a c)) _ relu
    (inDim_single _) (outDim_single _)
    ((inDim_scalarMul B₀⁻¹ _).trans (inDim_taylorEvalRelu z s r B₀))
    ((outDim_scalarMul B₀⁻¹ _).trans (outDim_taylorEvalRelu z s r B₀)) x) 0]
  have h1 : (single (taylorScaledInputLayer z s a c)).realizeAt relu
      (inDim_single _) (outDim_single _) x =
      Fin.append (fun idx ↦ ((taylorTermCount z s : ℝ)⁻¹) * a idx) (fun j ↦ x j - c j) := by
    ext row; exact congrFun (eval_taylorScaledInputLayer z s a c x) row
  rw [h1]
  exact congrFun (realizeAt_scalarMul B₀⁻¹ (taylorEvalRelu z s r B₀) relu
    (inDim_taylorEvalRelu z s r B₀) (outDim_taylorEvalRelu z s r B₀) _) 0

lemma abs_realizeAt_localScaledTaylorRelu_le (z s r : ℕ) {B₀ : ℝ} (hB₀ : 0 < B₀)
    (a : Fin (taylorTermCount z s) → ℝ) (c : Fin z → ℝ) (x : Fin z → ℝ) :
    |(localScaledTaylorRelu z s r B₀ a c).realizeAt relu
        (inDim_localScaledTaylorRelu z s r B₀ a c)
        (outDim_localScaledTaylorRelu z s r B₀ a c) x 0| ≤ 1 := by
  rw [realizeAt_localScaledTaylorRelu_eq, abs_mul, abs_inv, abs_of_pos hB₀,
    inv_mul_le_iff₀ hB₀, mul_one]
  exact abs_realizeAt_taylorEvalRelu_le z s r (le_of_lt hB₀) _

lemma abs_realizeAt_localScaledTaylorRelu_sub_le (z s r : ℕ) {B₀ : ℝ} (hB₀ : 0 < B₀)
    (a : Fin (taylorTermCount z s) → ℝ) (ha : ∀ idx, |a idx| ≤ B₀)
    (c x : Fin z → ℝ) (hΔ : ∀ j, |x j - c j| ≤ 1) :
    let M : ℕ := taylorTermCount z s
    let M_poly : ℝ := (M : ℝ) * B₀
    let P : ℝ := ∑ idx : Fin M,
      a idx * ∏ q : Fin (taylorIndexEquiv z s idx).1.val,
        (x ((taylorIndexEquiv z s idx).2 q) - c ((taylorIndexEquiv z s idx).2 q))
    |(localScaledTaylorRelu z s r B₀ a c).realizeAt relu
        (inDim_localScaledTaylorRelu z s r B₀ a c)
        (outDim_localScaledTaylorRelu z s r B₀ a c) x 0 - M_poly⁻¹ * P| ≤
      (M : ℝ) * ((s + 1 : ℕ) : ℝ) * 2 * (4⁻¹ : ℝ) ^ (r + 1) := by
  intro M M_poly P
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast taylorTermCount_pos z s
  have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast taylorTermCount_pos z s
  let a' : Fin M → ℝ := fun idx ↦ (M : ℝ)⁻¹ * a idx
  have ha' : ∀ idx, |a' idx| ≤ B₀ := fun idx ↦ by
    rw [abs_mul, abs_inv, abs_of_pos hM_pos]
    calc (M : ℝ)⁻¹ * |a idx| ≤ 1 * B₀ :=
          mul_le_mul (inv_le_one_of_one_le₀ hM_ge1) (ha idx) (abs_nonneg _) zero_le_one
      _ = B₀ := one_mul B₀
  let P' : ℝ := ∑ idx : Fin M,
    a' idx * ∏ q : Fin (taylorIndexEquiv z s idx).1.val,
      (x ((taylorIndexEquiv z s idx).2 q) - c ((taylorIndexEquiv z s idx).2 q))
  have hP'_eq : P' = (M : ℝ)⁻¹ * P := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ ↦ by dsimp only [a']; ring
  have hP'_bd : |P'| ≤ B₀ := by
    rw [hP'_eq, abs_mul, abs_inv, abs_of_pos hM_pos, inv_mul_le_iff₀ hM_pos, mul_comm]
    calc |P| ≤ ∑ idx : Fin M, |a idx * ∏ q : Fin (taylorIndexEquiv z s idx).1.val,
            (x ((taylorIndexEquiv z s idx).2 q) - c ((taylorIndexEquiv z s idx).2 q))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _idx : Fin M, B₀ := Finset.sum_le_sum fun idx _ ↦ by
          rw [abs_mul, Finset.abs_prod]
          have h1 : (∏ q : Fin (taylorIndexEquiv z s idx).1.val,
              |x ((taylorIndexEquiv z s idx).2 q) - c ((taylorIndexEquiv z s idx).2 q)|) ≤ 1 :=
            Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ hΔ _)
          calc |a idx| * ∏ q,
                |x ((taylorIndexEquiv z s idx).2 q) - c ((taylorIndexEquiv z s idx).2 q)|
              ≤ B₀ * 1 := mul_le_mul (ha idx) h1 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
                (le_of_lt hB₀)
            _ = B₀ := mul_one B₀
      _ = B₀ * (M : ℝ) := by simp [mul_comm]
  have heval_spec :=
    (realizeAt_taylorEvalRelu_spec z s r hB₀ a' ha' (fun j ↦ x j - c j) hΔ).2 hP'_bd
  have hself : (∑ r_1 : Fin M, a' r_1 * ∏ q : Fin (taylorIndexEquiv z s r_1).1.val,
      (x ((taylorIndexEquiv z s r_1).2 q) - c ((taylorIndexEquiv z s r_1).2 q))) - P' = 0 :=
    sub_self P'
  rw [hself, abs_zero, zero_add] at heval_spec
  have hMpoly_eq : M_poly⁻¹ * P = B₀⁻¹ * P' := by
    rw [hP'_eq]; have hBne : B₀ ≠ 0 := ne_of_gt hB₀; have hMne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    dsimp only [M_poly]; field_simp [hBne, hMne]
  rw [realizeAt_localScaledTaylorRelu_eq, hMpoly_eq, ← mul_sub, abs_mul, abs_inv, abs_of_pos hB₀]
  calc B₀⁻¹ * |(taylorEvalRelu z s r B₀).realizeAt relu
          (inDim_taylorEvalRelu z s r B₀) (outDim_taylorEvalRelu z s r B₀)
          (Fin.append a' (fun j ↦ x j - c j)) 0 - P'|
      ≤ B₀⁻¹ * (B₀ * (M : ℝ) * ((s + 1 : ℕ) : ℝ) * 2 * (4⁻¹ : ℝ) ^ (r + 1)) :=
        mul_le_mul_of_nonneg_left heval_spec (inv_nonneg.mpr (le_of_lt hB₀))
    _ = (M : ℝ) * ((s + 1 : ℕ) : ℝ) * 2 * (4⁻¹ : ℝ) ^ (r + 1) := by
        have hBne : B₀ ≠ 0 := ne_of_gt hB₀; field_simp [hBne]

/-- Input duplication matrix `ℝ^z → ℝ^{z + z}` mapping `x` to `Fin.append x x`. -/
def dupVecMatrix (z : ℕ) : Matrix (Fin (z + z)) (Fin z) ℝ :=
  Matrix.of fun row j ↦
    Fin.addCases (fun j₁ ↦ if j₁ = j then 1 else 0) (fun j₂ ↦ if j₂ = j then 1 else 0) row

@[simp, grind =] lemma mulVec_dupVecMatrix (z : ℕ) (x : Fin z → ℝ) :
    (dupVecMatrix z).mulVec x = Fin.append x x := by
  ext row; refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) row
  · simp [dupVecMatrix, Matrix.mulVec, dotProduct, Fin.append_left]
  · simp only [dupVecMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.addCases_right]
    rw [Fin.append_right]; simp

lemma length_multiHatRelu_le_taylor (z s N r : ℕ) (m : Fin z → Fin (N + 1)) :
    (multiHatRelu z N m).length ≤ (s + 1) * (r + 2) + 2 := by
  rw [length_multiHatRelu]; exact Nat.le_add_left 2 ((s + 1) * (r + 2))

/-- Parallel hat + scaled-Taylor branch `ℝ^z → ℝ^{z + 1}` for cell `m`. -/
noncomputable def localPairBranchRelu (z s N r : ℕ) (B₀ : ℝ)
    (a : Fin (taylorTermCount z s) → ℝ) (m : Fin z → Fin (N + 1)) : ANN :=
  ((extendDepth (multiHatRelu z N m) ((s + 1) * (r + 2) + 2)).parallel₂
    (localScaledTaylorRelu z s r B₀ a (fun j ↦ ((m j : ℕ) : ℝ) / (N : ℝ)))
    ((length_extendDepth (multiHatRelu z N m) (length_multiHatRelu_le_taylor z s N r m)).trans
      (length_localScaledTaylorRelu z s r B₀ a
        (fun j ↦ ((m j : ℕ) : ℝ) / (N : ℝ))).symm)).comp
    (matrixANN (dupVecMatrix z))
    ((inDim_parallel₂ _ _ _).trans (outDim_matrixANN _).symm)

@[simp, grind =] lemma inDim_localPairBranchRelu (z s N r : ℕ) (B₀ : ℝ)
    (a : Fin (taylorTermCount z s) → ℝ) (m : Fin z → Fin (N + 1)) :
    (localPairBranchRelu z s N r B₀ a m).inDim = z := rfl

@[simp, grind =] lemma outDim_localPairBranchRelu (z s N r : ℕ) (B₀ : ℝ)
    (a : Fin (taylorTermCount z s) → ℝ) (m : Fin z → Fin (N + 1)) :
    (localPairBranchRelu z s N r B₀ a m).outDim = z + 1 := by
  rw [localPairBranchRelu, outDim_comp, outDim_parallel₂, outDim_extendDepth,
    outDim_multiHatRelu, outDim_localScaledTaylorRelu]

@[simp, grind =] lemma length_localPairBranchRelu (z s N r : ℕ) (B₀ : ℝ)
    (a : Fin (taylorTermCount z s) → ℝ) (m : Fin z → Fin (N + 1)) :
    (localPairBranchRelu z s N r B₀ a m).length = (s + 1) * (r + 2) + 2 := by
  rw [localPairBranchRelu, length_comp, length_parallel₂, length_extendDepth, length_matrixANN]
  · omega
  · exact length_multiHatRelu_le_taylor z s N r m

lemma maxHiddenWidth_localPairBranchRelu_le (z s N r : ℕ) (B₀ : ℝ)
    (a : Fin (taylorTermCount z s) → ℝ) (m : Fin z → Fin (N + 1)) :
    (localPairBranchRelu z s N r B₀ a m).maxHiddenWidth ≤
      taylorTermCount z s * (2 * s + 12) + 2 + 3 * z := by
  rw [localPairBranchRelu, maxHiddenWidth_comp, maxHiddenWidth_matrixANN, Nat.max_zero]
  have hp := maxHiddenWidth_parallel₂_le
    (extendDepth (multiHatRelu z N m) ((s + 1) * (r + 2) + 2))
    (localScaledTaylorRelu z s r B₀ a (fun j ↦ ((m j : ℕ) : ℝ) / (N : ℝ)))
    ((length_extendDepth (multiHatRelu z N m) (length_multiHatRelu_le_taylor z s N r m)).trans
      (length_localScaledTaylorRelu z s r B₀ a
        (fun j ↦ ((m j : ℕ) : ℝ) / (N : ℝ))).symm)
  have h1 : (extendDepth (multiHatRelu z N m) ((s + 1) * (r + 2) + 2)).maxHiddenWidth ≤ 3 * z := by
    have he := maxHiddenWidth_extendDepth_le (multiHatRelu z N m) ((s + 1) * (r + 2) + 2)
    rw [outDim_multiHatRelu] at he; have hm := maxHiddenWidth_multiHatRelu_le z N m; omega
  have h2 := maxHiddenWidth_localScaledTaylorRelu_le z s r B₀ a
    (fun j ↦ ((m j : ℕ) : ℝ) / (N : ℝ))
  omega

lemma realizeAt_localPairBranchRelu (z s N r : ℕ) (B₀ : ℝ)
    (a : Fin (taylorTermCount z s) → ℝ) (m : Fin z → Fin (N + 1)) (x : Fin z → ℝ) :
    (localPairBranchRelu z s N r B₀ a m).realizeAt relu
        (inDim_localPairBranchRelu z s N r B₀ a m)
        (outDim_localPairBranchRelu z s N r B₀ a m) x =
      Fin.append (fun j : Fin z ↦ hatReluFun ((N : ℝ) * x j - (m j : ℝ)))
        ![(localScaledTaylorRelu z s r B₀ a
          (fun j ↦ ((m j : ℕ) : ℝ) / (N : ℝ))).realizeAt relu
          (inDim_localScaledTaylorRelu z s r B₀ a _)
          (outDim_localScaledTaylorRelu z s r B₀ a _) x 0] := by
  let c : Fin z → ℝ := fun j ↦ ((m j : ℕ) : ℝ) / (N : ℝ)
  let b1 : ANN := extendDepth (multiHatRelu z N m) ((s + 1) * (r + 2) + 2)
  let b2 : ANN := localScaledTaylorRelu z s r B₀ a c
  have hlen : b1.length = b2.length :=
    (length_extendDepth (multiHatRelu z N m) (length_multiHatRelu_le_taylor z s N r m)).trans
      (length_localScaledTaylorRelu z s r B₀ a c).symm
  have hdim : (b1.parallel₂ b2 hlen).inDim = (matrixANN (dupVecMatrix z)).outDim :=
    (inDim_parallel₂ _ _ _).trans (outDim_matrixANN _).symm
  have hb1_in : b1.inDim = z := (inDim_extendDepth _ _).trans (inDim_multiHatRelu z N m)
  have hb1_out : b1.outDim = z := (outDim_extendDepth _ _).trans (outDim_multiHatRelu z N m)
  let par := b1.parallel₂ b2 hlen
  have hin_par : par.inDim = z + z := (inDim_parallel₂ b1 b2 hlen).trans
    (congrArg₂ (· + ·) hb1_in (inDim_localScaledTaylorRelu z s r B₀ a c))
  have hout_par : par.outDim = z + 1 := (outDim_parallel₂ b1 b2 hlen).trans
    (congrArg₂ (· + ·) hb1_out (outDim_localScaledTaylorRelu z s r B₀ a c))
  have h1 : (localPairBranchRelu z s N r B₀ a m).realizeAt relu
      (inDim_localPairBranchRelu z s N r B₀ a m) (outDim_localPairBranchRelu z s N r B₀ a m) x =
      (par.comp (matrixANN (dupVecMatrix z)) hdim).realizeAt relu
        (inDim_matrixANN (dupVecMatrix z)) hout_par x := rfl
  have h2 := realizeAt_comp par (matrixANN (dupVecMatrix z)) hdim relu
    (inDim_matrixANN (dupVecMatrix z)) (outDim_matrixANN (dupVecMatrix z)) hin_par hout_par x
  have hmat : (matrixANN (dupVecMatrix z)).realizeAt relu
      (inDim_matrixANN (dupVecMatrix z)) (outDim_matrixANN (dupVecMatrix z)) x =
      Fin.append x x := by
    ext row; simp [realizeAt_apply]
  have hpar := realizeAt_parallel₂ b1 b2 hlen relu hb1_in hb1_out
    (inDim_localScaledTaylorRelu z s r B₀ a c) (outDim_localScaledTaylorRelu z s r B₀ a c) x x
  have hb1 : b1.realizeAt relu hb1_in hb1_out x = (multiHatRelu z N m).realizeAt relu
      (inDim_multiHatRelu z N m) (outDim_multiHatRelu z N m) x := by
    ext j; exact congrFun (realize_extendDepth (multiHatRelu z N m) ((s + 1) * (r + 2) + 2) x) j
  have hb2 : b2.realizeAt relu (inDim_localScaledTaylorRelu z s r B₀ a c)
      (outDim_localScaledTaylorRelu z s r B₀ a c) x =
      ![(localScaledTaylorRelu z s r B₀ a c).realizeAt relu
        (inDim_localScaledTaylorRelu z s r B₀ a c)
        (outDim_localScaledTaylorRelu z s r B₀ a c) x 0] := by
    ext i; fin_cases i; rfl
  exact h1.trans (h2.trans ((congrArg (par.realizeAt relu hin_par hout_par) hmat).trans
    (hpar.trans (congrArg₂ Fin.append (hb1.trans (realizeAt_multiHatRelu z N m x)) hb2))))

/-- Local Taylor-hat product network `ℝ^z → ℝ¹` for cell `m : Fin z → Fin (N + 1)`:
multiplies the `z` coordinate hat functions by the scaled local Taylor approximation via
`symProdUnitRelu (z + 1) r` and rescales by `M_poly = taylorTermCount z s * B₀`. -/
noncomputable def localTaylorHatRelu (z s N r : ℕ) (B₀ : ℝ)
    (a : Fin (taylorTermCount z s) → ℝ) (m : Fin z → Fin (N + 1)) : ANN :=
  concRelu (scalarMul ((taylorTermCount z s : ℝ) * B₀) (symProdUnitRelu (z + 1) r))
    (localPairBranchRelu z s N r B₀ a m)
    ((inDim_scalarMul _ _).trans (inDim_symProdUnitRelu (z + 1) r))
    (outDim_localPairBranchRelu z s N r B₀ a m)

@[simp, grind =] lemma inDim_localTaylorHatRelu (z s N r : ℕ) (B₀ : ℝ)
    (a : Fin (taylorTermCount z s) → ℝ) (m : Fin z → Fin (N + 1)) :
    (localTaylorHatRelu z s N r B₀ a m).inDim = z := rfl

@[simp, grind =] lemma outDim_localTaylorHatRelu (z s N r : ℕ) (B₀ : ℝ)
    (a : Fin (taylorTermCount z s) → ℝ) (m : Fin z → Fin (N + 1)) :
    (localTaylorHatRelu z s N r B₀ a m).outDim = 1 :=
  outDim_symProdUnitRelu (z + 1) r

@[simp, grind =] lemma length_localTaylorHatRelu (z s N r : ℕ) (B₀ : ℝ)
    (a : Fin (taylorTermCount z s) → ℝ) (m : Fin z → Fin (N + 1)) :
    (localTaylorHatRelu z s N r B₀ a m).length =
      (symProdUnitRelu (z + 1) r).length + ((s + 1) * (r + 2) + 2) := by
  rw [localTaylorHatRelu, length_concRelu, length_scalarMul, length_localPairBranchRelu]

lemma length_localTaylorHatRelu_le (z s N r : ℕ) (B₀ : ℝ)
    (a : Fin (taylorTermCount z s) → ℝ) (m : Fin z → Fin (N + 1)) :
    (localTaylorHatRelu z s N r B₀ a m).length ≤ (z + s + 2) * (r + 2) + 3 := by
  rw [length_localTaylorHatRelu]
  have hprod := length_symProdUnitRelu_le (z + 1) r
  have hmul : (z + 1) * (r + 2) + ((s + 1) * (r + 2) + 2) = (z + s + 2) * (r + 2) + 2 := by ring
  omega

lemma maxHiddenWidth_localTaylorHatRelu_le (z s N r : ℕ) (B₀ : ℝ)
    (a : Fin (taylorTermCount z s) → ℝ) (m : Fin z → Fin (N + 1)) :
    (localTaylorHatRelu z s N r B₀ a m).maxHiddenWidth ≤
      taylorTermCount z s * (2 * s + 12) + 3 * z + 12 := by
  rw [localTaylorHatRelu]
  have hconc := maxHiddenWidth_concRelu_le
    (scalarMul ((taylorTermCount z s : ℝ) * B₀) (symProdUnitRelu (z + 1) r))
    (localPairBranchRelu z s N r B₀ a m)
    ((inDim_scalarMul _ _).trans (inDim_symProdUnitRelu (z + 1) r))
    (outDim_localPairBranchRelu z s N r B₀ a m)
  have hhead : (scalarMul ((taylorTermCount z s : ℝ) * B₀)
      (symProdUnitRelu (z + 1) r)).maxHiddenWidth ≤ 2 * z + 12 := by
    rw [maxHiddenWidth_scalarMul]
    exact le_trans (maxHiddenWidth_symProdUnitRelu_le (z + 1) r) (by omega)
  have hpair := maxHiddenWidth_localPairBranchRelu_le z s N r B₀ a m
  omega

theorem realizeAt_localTaylorHatRelu (z s N r : ℕ) (B₀ : ℝ)
    (a : Fin (taylorTermCount z s) → ℝ) (m : Fin z → Fin (N + 1)) (x : Fin z → ℝ) :
    (localTaylorHatRelu z s N r B₀ a m).realizeAt relu
        (inDim_localTaylorHatRelu z s N r B₀ a m)
        (outDim_localTaylorHatRelu z s N r B₀ a m) x 0 =
      ((taylorTermCount z s : ℝ) * B₀) * (symProdUnitRelu (z + 1) r).realizeAt relu
        (inDim_symProdUnitRelu (z + 1) r) (outDim_symProdUnitRelu (z + 1) r)
        (Fin.append (fun j : Fin z ↦ hatReluFun ((N : ℝ) * x j - (m j : ℝ)))
          ![(localScaledTaylorRelu z s r B₀ a
            (fun j ↦ ((m j : ℕ) : ℝ) / (N : ℝ))).realizeAt relu
            (inDim_localScaledTaylorRelu z s r B₀ a _)
            (outDim_localScaledTaylorRelu z s r B₀ a _) x 0]) 0 := by
  let scale : ℝ := (taylorTermCount z s : ℝ) * B₀
  have hin := inDim_localTaylorHatRelu z s N r B₀ a m
  have hout := outDim_localTaylorHatRelu z s N r B₀ a m
  change (localTaylorHatRelu z s N r B₀ a m).realizeAt relu hin hout x 0 = _
  revert hin hout; generalize hΦ : localTaylorHatRelu z s N r B₀ a m = Φ; intro hin hout
  have hdef : Φ = concRelu (scalarMul scale (symProdUnitRelu (z + 1) r))
      (localPairBranchRelu z s N r B₀ a m)
      ((inDim_scalarMul scale _).trans (inDim_symProdUnitRelu (z + 1) r))
      (outDim_localPairBranchRelu z s N r B₀ a m) := hΦ.symm
  subst hdef
  rw [congrFun (realizeAt_concRelu
    (scalarMul scale (symProdUnitRelu (z + 1) r))
    (localPairBranchRelu z s N r B₀ a m)
    ((inDim_scalarMul scale _).trans (inDim_symProdUnitRelu (z + 1) r))
    ((outDim_scalarMul scale _).trans (outDim_symProdUnitRelu (z + 1) r))
    (inDim_localPairBranchRelu z s N r B₀ a m)
    (outDim_localPairBranchRelu z s N r B₀ a m) x) 0,
    realizeAt_localPairBranchRelu]
  exact congrFun (realizeAt_scalarMul scale (symProdUnitRelu (z + 1) r) relu
    ((inDim_scalarMul scale (symProdUnitRelu (z + 1) r)).trans (inDim_symProdUnitRelu (z + 1) r))
    ((outDim_scalarMul scale (symProdUnitRelu (z + 1) r)).trans
      (outDim_symProdUnitRelu (z + 1) r)) _) 0

/-- Exact vanishing of `localTaylorHatRelu` on inactive cells (`multiHatFun N m x = 0`). -/
theorem realizeAt_localTaylorHatRelu_eq_zero_of_multiHatFun_eq_zero (z s N r : ℕ)
    (B₀ : ℝ) (a : Fin (taylorTermCount z s) → ℝ) (m : Fin z → Fin (N + 1))
    (x : Fin z → ℝ) (hm : multiHatFun N m (WithLp.toLp 2 x) = 0) :
    (localTaylorHatRelu z s N r B₀ a m).realizeAt relu
        (inDim_localTaylorHatRelu z s N r B₀ a m)
        (outDim_localTaylorHatRelu z s N r B₀ a m) x 0 = 0 := by
  rw [realizeAt_localTaylorHatRelu]
  have hex : ∃ j : Fin z, hatReluFun ((N : ℝ) * x j - (m j : ℝ)) = 0 := by
    by_contra hall; push Not at hall
    exact Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hall j) hm
  rcases hex with ⟨j, hj⟩
  have hzero := realizeAt_symProdUnitRelu_eq_zero_of_exists_zero (by omega) r
    (Fin.append (fun j' : Fin z ↦ hatReluFun ((N : ℝ) * x j' - (m j' : ℝ)))
      ![(localScaledTaylorRelu z s r B₀ a
        (fun j' ↦ ((m j' : ℕ) : ℝ) / (N : ℝ))).realizeAt relu
        (inDim_localScaledTaylorRelu z s r B₀ a _)
        (outDim_localScaledTaylorRelu z s r B₀ a _) x 0])
    ⟨Fin.castAdd 1 j, by simpa [Fin.append_left] using hj⟩
  rw [hzero, mul_zero]

/-- Pointwise accuracy of `localTaylorHatRelu` on `unitCube z`. -/
theorem abs_realizeAt_localTaylorHatRelu_sub_le {z s N r : ℕ} (hN : 1 ≤ N)
    {B₀ : ℝ} (hB₀ : 0 < B₀)
    (a : Fin (taylorTermCount z s) → ℝ) (ha : ∀ idx, |a idx| ≤ B₀)
    (m : Fin z → Fin (N + 1)) {x : EuclideanSpace ℝ (Fin z)} (hx : x ∈ unitCube z) :
    let M : ℕ := taylorTermCount z s
    let M_poly : ℝ := (M : ℝ) * B₀
    let c : Fin z → ℝ := fun j ↦ ((m j : ℕ) : ℝ) / (N : ℝ)
    let P : ℝ := ∑ idx : Fin M,
      a idx * ∏ q : Fin (taylorIndexEquiv z s idx).1.val,
        (x ((taylorIndexEquiv z s idx).2 q) - c ((taylorIndexEquiv z s idx).2 q))
    |(localTaylorHatRelu z s N r B₀ a m).realizeAt relu
        (inDim_localTaylorHatRelu z s N r B₀ a m)
        (outDim_localTaylorHatRelu z s N r B₀ a m) x.ofLp 0 -
        multiHatFun N m x * P| ≤
      M_poly * ((z + 1 + M * (s + 1) : ℕ) : ℝ) * 2 * (4⁻¹ : ℝ) ^ (r + 1) := by
  intro M M_poly c P
  have hM_pos : 0 < M_poly := mul_pos (by exact_mod_cast taylorTermCount_pos z s) hB₀
  have hc_mem : gridPoint N m ∈ unitCube z := gridPoint_mem_unitCube hN m
  have hΔ_bd : ∀ j : Fin z, |x.ofLp j - c j| ≤ 1 := fun j ↦ by
    have hxj := hx j; have hcj := hc_mem j; rw [gridPoint_apply] at hcj
    exact abs_le.mpr ⟨by linarith [hxj.1, hcj.2], by linarith [hxj.2, hcj.1]⟩
  rw [realizeAt_localTaylorHatRelu]
  set p : ℝ := (localScaledTaylorRelu z s r B₀ a c).realizeAt relu
    (inDim_localScaledTaylorRelu z s r B₀ a c)
    (outDim_localScaledTaylorRelu z s r B₀ a c) x.ofLp 0
  have hp_le : |p| ≤ 1 := abs_realizeAt_localScaledTaylorRelu_le z s r hB₀ a c x.ofLp
  set v : Fin (z + 1) → ℝ :=
    Fin.append (fun j ↦ hatReluFun ((N : ℝ) * x.ofLp j - (m j : ℝ))) ![p]
  have hv_bd : ∀ i : Fin (z + 1), |v i| ≤ 1 := fun i ↦ by
    refine Fin.addCases (fun j ↦ ?_) (fun i0 ↦ ?_) i
    · simpa [v, Fin.append_left] using abs_hatReluFun_le_one _
    · fin_cases i0; simpa [v, Fin.append_right] using hp_le
  have hprod_spec := (realizeAt_symProdUnitRelu_spec (z + 1) r v hv_bd).2
  have hv_prod : ∏ i : Fin (z + 1), v i = multiHatFun N m x * p := by
    rw [Fin.prod_univ_add]; simp [v, Fin.append_left, Fin.append_right, multiHatFun_def]
  rw [hv_prod] at hprod_spec
  set q : ℝ := (symProdUnitRelu (z + 1) r).realizeAt relu
    (inDim_symProdUnitRelu (z + 1) r) (outDim_symProdUnitRelu (z + 1) r) v 0
  have hstep1 : |M_poly * q - multiHatFun N m x * (M_poly * p)| ≤
      M_poly * ((z + 1 : ℕ) : ℝ) * 2 * (4⁻¹ : ℝ) ^ (r + 1) := by
    rw [show M_poly * q - multiHatFun N m x * (M_poly * p) =
      M_poly * (q - multiHatFun N m x * p) by ring, abs_mul, abs_of_pos hM_pos]
    calc M_poly * |q - multiHatFun N m x * p|
        ≤ M_poly * (((z + 1 : ℕ) : ℝ) * (2 * (4⁻¹ : ℝ) ^ (r + 1))) :=
          mul_le_mul_of_nonneg_left hprod_spec (le_of_lt hM_pos)
      _ = M_poly * ((z + 1 : ℕ) : ℝ) * 2 * (4⁻¹ : ℝ) ^ (r + 1) := by ring
  have htay_err := abs_realizeAt_localScaledTaylorRelu_sub_le z s r hB₀ a ha c x.ofLp hΔ_bd
  have hstep2 : |multiHatFun N m x * (M_poly * p) - multiHatFun N m x * P| ≤
      M_poly * ((M * (s + 1) : ℕ) : ℝ) * 2 * (4⁻¹ : ℝ) ^ (r + 1) := by
    have hMne : M_poly ≠ 0 := ne_of_gt hM_pos
    rw [show multiHatFun N m x * (M_poly * p) - multiHatFun N m x * P =
      multiHatFun N m x * (M_poly * (p - M_poly⁻¹ * P)) by field_simp [hMne],
      abs_mul, abs_mul, abs_of_pos hM_pos]
    have hhat_bd : |multiHatFun N m x| ≤ 1 :=
      abs_le.mpr ⟨by linarith [multiHatFun_nonneg N m x], multiHatFun_le_one N m x⟩
    have hmp_bd : M_poly * |p - M_poly⁻¹ * P| ≤
        M_poly * ((M * (s + 1) : ℕ) : ℝ) * 2 * (4⁻¹ : ℝ) ^ (r + 1) := by
      calc M_poly * |p - M_poly⁻¹ * P|
          ≤ M_poly * ((M : ℝ) * ((s + 1 : ℕ) : ℝ) * 2 * (4⁻¹ : ℝ) ^ (r + 1)) :=
            mul_le_mul_of_nonneg_left htay_err (le_of_lt hM_pos)
        _ = M_poly * ((M * (s + 1) : ℕ) : ℝ) * 2 * (4⁻¹ : ℝ) ^ (r + 1) := by push_cast; ring
    calc |multiHatFun N m x| * (M_poly * |p - M_poly⁻¹ * P|)
        ≤ 1 * (M_poly * ((M * (s + 1) : ℕ) : ℝ) * 2 * (4⁻¹ : ℝ) ^ (r + 1)) :=
          mul_le_mul hhat_bd hmp_bd (by positivity) zero_le_one
      _ = M_poly * ((M * (s + 1) : ℕ) : ℝ) * 2 * (4⁻¹ : ℝ) ^ (r + 1) := one_mul _
  calc |M_poly * q - multiHatFun N m x * P|
      ≤ |M_poly * q - multiHatFun N m x * (M_poly * p)| +
          |multiHatFun N m x * (M_poly * p) - multiHatFun N m x * P| := abs_sub_le _ _ _
    _ ≤ M_poly * ((z + 1 : ℕ) : ℝ) * 2 * (4⁻¹ : ℝ) ^ (r + 1) +
          M_poly * ((M * (s + 1) : ℕ) : ℝ) * 2 * (4⁻¹ : ℝ) ^ (r + 1) := add_le_add hstep1 hstep2
    _ = M_poly * ((z + 1 + M * (s + 1) : ℕ) : ℝ) * 2 * (4⁻¹ : ℝ) ^ (r + 1) := by push_cast; ring

/-- Local Taylor multi-index coefficients of `f` at `gridPoint N m`. -/
noncomputable def localTaylorCoeffs {z : ℕ} (f : EuclideanSpace ℝ (Fin z) → ℝ)
    (s N : ℕ) (m : Fin z → Fin (N + 1)) (idx : Fin (taylorTermCount z s)) : ℝ :=
  let k := (taylorIndexEquiv z s idx).1.val
  let σ := (taylorIndexEquiv z s idx).2
  (k.factorial : ℝ)⁻¹ *
    iteratedFDeriv ℝ k f (gridPoint N m) (fun q ↦ EuclideanSpace.basisFun (Fin z) ℝ (σ q))

lemma abs_localTaylorCoeffs_le {z : ℕ} {lam B₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin z) → ℝ} (hf : InHolderClass z lam B₀ f)
    {N : ℕ} (hN : 1 ≤ N) (m : Fin z → Fin (N + 1))
    (idx : Fin (taylorTermCount z ⌊lam⌋₊)) :
    |localTaylorCoeffs f ⌊lam⌋₊ N m idx| ≤ B₀ := by
  dsimp only [localTaylorCoeffs]
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hfac1 : ((taylorIndexEquiv z ⌊lam⌋₊ idx).1.val.factorial : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _)
  have hbasis := abs_continuousMultilinear_basisFun_le
    (iteratedFDeriv ℝ (taylorIndexEquiv z ⌊lam⌋₊ idx).1.val f (gridPoint N m))
    (taylorIndexEquiv z ⌊lam⌋₊ idx).2
  have hderiv := hf.2.1 (taylorIndexEquiv z ⌊lam⌋₊ idx).1.val
    (Nat.lt_succ_iff.mp (taylorIndexEquiv z ⌊lam⌋₊ idx).1.isLt)
    (gridPoint N m) (gridPoint_mem_unitCube hN m)
  calc ((taylorIndexEquiv z ⌊lam⌋₊ idx).1.val.factorial : ℝ)⁻¹ *
          |iteratedFDeriv ℝ (taylorIndexEquiv z ⌊lam⌋₊ idx).1.val f (gridPoint N m)
            (fun q ↦ EuclideanSpace.basisFun (Fin z) ℝ ((taylorIndexEquiv z ⌊lam⌋₊ idx).2 q))|
      ≤ 1 * B₀ := mul_le_mul hfac1 (le_trans hbasis hderiv) (abs_nonneg _) zero_le_one
    _ = B₀ := one_mul B₀

/-- Global ReLU hat-partition Taylor approximation network `ℝ^z → ℝ¹` for `f` on `unitCube z`. -/
noncomputable def holderHatApproxRelu {z : ℕ} (f : EuclideanSpace ℝ (Fin z) → ℝ)
    (s N r : ℕ) (B₀ : ℝ) : ANN :=
  sumSameLength ((symProdUnitRelu (z + 1) r).length + ((s + 1) * (r + 2) + 2)) 1 z
    (fun k ↦ let m := (Fintype.equivFin (Fin z → Fin (N + 1))).symm k
      localTaylorHatRelu z s N r B₀ (localTaylorCoeffs f s N m) m)
    (fun _ ↦ length_localTaylorHatRelu z s N r B₀ _ _)
    (fun _ ↦ rfl) (fun _ ↦ outDim_localTaylorHatRelu z s N r B₀ _ _)

@[simp, grind =] lemma inDim_holderHatApproxRelu {z : ℕ} (f : EuclideanSpace ℝ (Fin z) → ℝ)
    (s N r : ℕ) (B₀ : ℝ) : (holderHatApproxRelu f s N r B₀).inDim = z :=
  inDim_sumSameLength _ 1 z _ _ _ _

@[simp, grind =] lemma outDim_holderHatApproxRelu {z : ℕ} (f : EuclideanSpace ℝ (Fin z) → ℝ)
    (s N r : ℕ) (B₀ : ℝ) : (holderHatApproxRelu f s N r B₀).outDim = 1 :=
  outDim_sumSameLength _ 1 z _ _ _ _

@[simp, grind =] lemma length_holderHatApproxRelu {z : ℕ} (f : EuclideanSpace ℝ (Fin z) → ℝ)
    (s N r : ℕ) (B₀ : ℝ) :
    (holderHatApproxRelu f s N r B₀).length =
      (symProdUnitRelu (z + 1) r).length + ((s + 1) * (r + 2) + 2) :=
  length_sumSameLength _ 1 z _ _ _ _ (by omega)

lemma two_le_length_holderHatApproxRelu {z : ℕ} (f : EuclideanSpace ℝ (Fin z) → ℝ)
    (s N r : ℕ) (B₀ : ℝ) : 2 ≤ (holderHatApproxRelu f s N r B₀).length := by
  rw [length_holderHatApproxRelu]; omega

lemma length_holderHatApproxRelu_le {z : ℕ} (f : EuclideanSpace ℝ (Fin z) → ℝ)
    (s N r : ℕ) (B₀ : ℝ) :
    (holderHatApproxRelu f s N r B₀).length ≤ (z + s + 2) * (r + 2) + 3 := by
  rw [length_holderHatApproxRelu]
  have hprod := length_symProdUnitRelu_le (z + 1) r
  have hmul : (z + 1) * (r + 2) + ((s + 1) * (r + 2) + 2) = (z + s + 2) * (r + 2) + 2 := by ring
  omega

lemma maxHiddenWidth_holderHatApproxRelu_le {z : ℕ} (f : EuclideanSpace ℝ (Fin z) → ℝ)
    (s N r : ℕ) (B₀ : ℝ) :
    (holderHatApproxRelu f s N r B₀).maxHiddenWidth ≤
      (N + 1) ^ z * (taylorTermCount z s * (2 * s + 12) + 3 * z + 12) := by
  have hsum := maxHiddenWidth_sumSameLength_le
    ((symProdUnitRelu (z + 1) r).length + ((s + 1) * (r + 2) + 2)) 1 z
    (fun k ↦ let m := (Fintype.equivFin (Fin z → Fin (N + 1))).symm k
      localTaylorHatRelu z s N r B₀ (localTaylorCoeffs f s N m) m)
    (fun _ ↦ length_localTaylorHatRelu z s N r B₀ _ _) (fun _ ↦ rfl)
    (fun _ ↦ outDim_localTaylorHatRelu z s N r B₀ _ _) (by omega)
  refine le_trans hsum ?_
  calc ∑ k : Fin (Fintype.card (Fin z → Fin (N + 1))),
          (localTaylorHatRelu z s N r B₀
            (localTaylorCoeffs f s N ((Fintype.equivFin (Fin z → Fin (N + 1))).symm k))
            ((Fintype.equivFin (Fin z → Fin (N + 1))).symm k)).maxHiddenWidth
      ≤ ∑ _k : Fin (Fintype.card (Fin z → Fin (N + 1))),
          (taylorTermCount z s * (2 * s + 12) + 3 * z + 12) :=
        Finset.sum_le_sum fun k _ ↦ maxHiddenWidth_localTaylorHatRelu_le z s N r B₀ _ _
    _ = (N + 1) ^ z * (taylorTermCount z s * (2 * s + 12) + 3 * z + 12) := by
        simp [Fintype.card_fin]

theorem realizeEuclidScalar_holderHatApproxRelu {z : ℕ} (f : EuclideanSpace ℝ (Fin z) → ℝ)
    (s N r : ℕ) (B₀ : ℝ)
    (hin : (holderHatApproxRelu f s N r B₀).inDim = z)
    (hout : (holderHatApproxRelu f s N r B₀).outDim = 1)
    (x : EuclideanSpace ℝ (Fin z)) :
    (holderHatApproxRelu f s N r B₀).realizeEuclidScalar relu hin hout x =
      ∑ m : Fin z → Fin (N + 1),
        (localTaylorHatRelu z s N r B₀ (localTaylorCoeffs f s N m) m).realizeAt relu
          (inDim_localTaylorHatRelu z s N r B₀ _ m)
          (outDim_localTaylorHatRelu z s N r B₀ _ m) x.ofLp 0 := by
  rw [realizeEuclidScalar_def]
  revert hin hout; generalize hΦ : holderHatApproxRelu f s N r B₀ = Φ; intro hin hout
  have hdef : Φ = sumSameLength ((symProdUnitRelu (z + 1) r).length + ((s + 1) * (r + 2) + 2)) 1 z
      (fun k ↦ let m := (Fintype.equivFin (Fin z → Fin (N + 1))).symm k
        localTaylorHatRelu z s N r B₀ (localTaylorCoeffs f s N m) m)
      (fun _ ↦ length_localTaylorHatRelu z s N r B₀ _ _)
      (fun _ ↦ rfl) (fun _ ↦ outDim_localTaylorHatRelu z s N r B₀ _ _) := hΦ.symm
  subst hdef
  rw [congrFun (realizeAt_sumSameLength
      ((symProdUnitRelu (z + 1) r).length + ((s + 1) * (r + 2) + 2)) 1 z
      (fun k ↦ let m := (Fintype.equivFin (Fin z → Fin (N + 1))).symm k
        localTaylorHatRelu z s N r B₀ (localTaylorCoeffs f s N m) m)
      (fun _ ↦ length_localTaylorHatRelu z s N r B₀ _ _) (fun _ ↦ rfl)
      (fun _ ↦ outDim_localTaylorHatRelu z s N r B₀ _ _)
      relu hin hout x.ofLp) 0,
    Finset.sum_apply, ← Equiv.sum_comp (Fintype.equivFin (Fin z → Fin (N + 1))).symm]

private lemma taylorCoordSum_eq_taylorPoly {z s N : ℕ}
    (f : EuclideanSpace ℝ (Fin z) → ℝ) (m : Fin z → Fin (N + 1))
    (x : EuclideanSpace ℝ (Fin z)) :
    (∑ idx : Fin (taylorTermCount z s),
        localTaylorCoeffs f s N m idx *
          ∏ q : Fin (taylorIndexEquiv z s idx).1.val,
            (x ((taylorIndexEquiv z s idx).2 q) -
              gridPoint N m ((taylorIndexEquiv z s idx).2 q))) =
      ∑ k ∈ Finset.range (s + 1),
        (k.factorial : ℝ)⁻¹ *
          iteratedFDeriv ℝ k f (gridPoint N m) (fun _ ↦ x - gridPoint N m) := by
  rw [← Equiv.sum_comp (taylorIndexEquiv z s).symm, Fintype.sum_sigma,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [continuousMultilinear_apply_const_eq_sum
    (iteratedFDeriv ℝ k.val f (gridPoint N m)) (x - gridPoint N m), Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hinv := Equiv.apply_symm_apply (taylorIndexEquiv z s) ⟨k, σ⟩
  dsimp only [localTaylorCoeffs]; rw [hinv]
  simp only [PiLp.sub_apply, gridPoint_apply]; ring

/-- Explicit error bound for `ANN.holderHatApproxRelu` everywhere on `unitCube z`. -/
theorem abs_realizeEuclidScalar_holderHatApproxRelu_sub_le {z N : ℕ} (_hz : 1 ≤ z) (hN : 1 ≤ N)
    {lam B₀ : ℝ} (hlam : 0 < lam) (hB₀ : 0 < B₀)
    {f : EuclideanSpace ℝ (Fin z) → ℝ} (hf : InHolderClass z lam B₀ f)
    (r : ℕ)
    (hin : (holderHatApproxRelu f ⌊lam⌋₊ N r B₀).inDim = z)
    (hout : (holderHatApproxRelu f ⌊lam⌋₊ N r B₀).outDim = 1)
    {x : EuclideanSpace ℝ (Fin z)} (hx : x ∈ unitCube z) :
    let s : ℕ := ⌊lam⌋₊
    let M : ℕ := taylorTermCount z s
    let M_poly : ℝ := (M : ℝ) * B₀
    |(holderHatApproxRelu f s N r B₀).realizeEuclidScalar relu hin hout x - f x| ≤
      B₀ * (z : ℝ) ^ (lam / 2) * (N : ℝ) ^ (-lam) +
        (2 : ℝ) ^ z * M_poly * ((z + 1 + M * (s + 1) : ℕ) : ℝ) * (4⁻¹ : ℝ) ^ r := by
  intro s M M_poly
  rw [realizeEuclidScalar_holderHatApproxRelu]
  have hpou : ∑ m : Fin z → Fin (N + 1), multiHatFun N m x = 1 := sum_multiHatFun_eq_one hN hx
  have hfx_sum : f x = ∑ m : Fin z → Fin (N + 1), multiHatFun N m x * f x := by
    rw [← Finset.sum_mul, hpou, one_mul]
  rw [hfx_sum, ← Finset.sum_sub_distrib]
  set errArith : ℝ := M_poly * ((z + 1 + M * (s + 1) : ℕ) : ℝ) * (4⁻¹ : ℝ) ^ r
  set errTay : ℝ := B₀ * (z : ℝ) ^ (lam / 2) * (N : ℝ) ^ (-lam)
  have herrArith_nonneg : 0 ≤ errArith := by positivity
  have hterm : ∀ m : Fin z → Fin (N + 1),
      |(localTaylorHatRelu z s N r B₀ (localTaylorCoeffs f s N m) m).realizeAt relu
          (inDim_localTaylorHatRelu z s N r B₀ _ m)
          (outDim_localTaylorHatRelu z s N r B₀ _ m) x.ofLp 0 -
          multiHatFun N m x * f x| ≤
        (if multiHatFun N m x ≠ 0 then errArith else 0) + multiHatFun N m x * errTay := by
    intro m
    by_cases hm : multiHatFun N m x = 0
    · have hzero := realizeAt_localTaylorHatRelu_eq_zero_of_multiHatFun_eq_zero z s N r B₀
        (localTaylorCoeffs f s N m) m x.ofLp (by simpa using hm)
      rw [hzero, hm]; simp
    · rw [ite_eq_left hm]
      let c : EuclideanSpace ℝ (Fin z) := gridPoint N m
      let P : ℝ := ∑ idx : Fin M,
        localTaylorCoeffs f s N m idx *
          ∏ q : Fin (taylorIndexEquiv z s idx).1.val,
            (x ((taylorIndexEquiv z s idx).2 q) - c ((taylorIndexEquiv z s idx).2 q))
      have hloc := @abs_realizeAt_localTaylorHatRelu_sub_le z s N r hN B₀ hB₀
        (localTaylorCoeffs f s N m) (fun idx ↦ abs_localTaylorCoeffs_le hf hN m idx) m x hx
      have h4pow : 2 * (4⁻¹ : ℝ) ^ (r + 1) ≤ (4⁻¹ : ℝ) ^ r := by
        rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹) r]
      have hloc' :
          |(localTaylorHatRelu z s N r B₀ (localTaylorCoeffs f s N m) m).realizeAt relu
              (inDim_localTaylorHatRelu z s N r B₀ _ m)
              (outDim_localTaylorHatRelu z s N r B₀ _ m) x.ofLp 0 -
            multiHatFun N m x * P| ≤ errArith := by
        refine le_trans hloc ?_
        calc M_poly * ((z + 1 + M * (s + 1) : ℕ) : ℝ) * 2 * (4⁻¹ : ℝ) ^ (r + 1)
            = M_poly * ((z + 1 + M * (s + 1) : ℕ) : ℝ) * (2 * (4⁻¹ : ℝ) ^ (r + 1)) := by ring
          _ ≤ errArith := mul_le_mul_of_nonneg_left h4pow (by positivity)
      have hrem := taylor_remainder_holder hlam (le_of_lt hB₀) hf (gridPoint_mem_unitCube hN m) hx
      rw [abs_sub_comm] at hrem
      have hrpow_xc : ‖x - c‖ ^ lam ≤ (z : ℝ) ^ (lam / 2) * (N : ℝ) ^ (-lam) := by
        have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        calc ‖x - c‖ ^ lam
            ≤ (Real.sqrt (z : ℝ) / (N : ℝ)) ^ lam :=
              Real.rpow_le_rpow (norm_nonneg _) (norm_sub_gridPoint_le_of_multiHatFun_ne_zero hN hm)
                (le_of_lt hlam)
          _ = (Real.sqrt (z : ℝ)) ^ lam / (N : ℝ) ^ lam :=
              Real.div_rpow (Real.sqrt_nonneg _) (le_of_lt hNpos) lam
          _ = (z : ℝ) ^ (lam / 2) * (N : ℝ) ^ (-lam) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg z), div_eq_mul_inv,
                ← Real.rpow_neg (le_of_lt hNpos)]; ring_nf
      have hfac1 : (s.factorial : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos s)
      have hPf_le : |P - f x| ≤ errTay := by
        dsimp only [P, c]; rw [taylorCoordSum_eq_taylorPoly f m x]
        calc |∑ k ∈ Finset.range (s + 1),
                (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f (gridPoint N m)
                  (fun _ ↦ x - gridPoint N m) - f x|
            ≤ (s.factorial : ℝ)⁻¹ * B₀ * ‖x - gridPoint N m‖ ^ lam := hrem
          _ ≤ 1 * B₀ * ((z : ℝ) ^ (lam / 2) * (N : ℝ) ^ (-lam)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hfac1 (le_of_lt hB₀)) hrpow_xc
                (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
          _ = errTay := by ring
      have hhat_Pf : |multiHatFun N m x * P - multiHatFun N m x * f x| ≤
          multiHatFun N m x * errTay := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (multiHatFun_nonneg N m x)]
        exact mul_le_mul_of_nonneg_left hPf_le (multiHatFun_nonneg N m x)
      exact le_trans (abs_sub_le _ (multiHatFun N m x * P) _) (add_le_add hloc' hhat_Pf)
  have hcard :
      (∑ m : Fin z → Fin (N + 1), if multiHatFun N m x ≠ 0 then errArith else 0) ≤
        (2 : ℝ) ^ z * errArith := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.univ.filter
        (fun m : Fin z → Fin (N + 1) ↦ multiHatFun N m x ≠ 0)).card : ℝ) ≤ (2 : ℝ) ^ z := by
      exact_mod_cast card_filter_multiHatFun_ne_zero_le z N x
    exact mul_le_mul_of_nonneg_right hc herrArith_nonneg
  have hsum_tay : (∑ m : Fin z → Fin (N + 1), multiHatFun N m x * errTay) = errTay := by
    rw [← Finset.sum_mul, hpou, one_mul]
  calc |∑ m : Fin z → Fin (N + 1),
          ((localTaylorHatRelu z s N r B₀ (localTaylorCoeffs f s N m) m).realizeAt relu
              (inDim_localTaylorHatRelu z s N r B₀ _ m)
              (outDim_localTaylorHatRelu z s N r B₀ _ m) x.ofLp 0 -
            multiHatFun N m x * f x)|
      ≤ ∑ m : Fin z → Fin (N + 1),
          |(localTaylorHatRelu z s N r B₀ (localTaylorCoeffs f s N m) m).realizeAt relu
              (inDim_localTaylorHatRelu z s N r B₀ _ m)
              (outDim_localTaylorHatRelu z s N r B₀ _ m) x.ofLp 0 -
            multiHatFun N m x * f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : Fin z → Fin (N + 1),
          ((if multiHatFun N m x ≠ 0 then errArith else 0) + multiHatFun N m x * errTay) :=
        Finset.sum_le_sum fun m _ ↦ hterm m
    _ = (∑ m : Fin z → Fin (N + 1), if multiHatFun N m x ≠ 0 then errArith else 0) +
          (∑ m : Fin z → Fin (N + 1), multiHatFun N m x * errTay) := Finset.sum_add_distrib
    _ ≤ (2 : ℝ) ^ z * errArith + errTay := add_le_add hcard (le_of_eq hsum_tay)
    _ = errTay + (2 : ℝ) ^ z * M_poly * ((z + 1 + M * (s + 1) : ℕ) : ℝ) * (4⁻¹ : ℝ) ^ r := by
        dsimp only [errArith, errTay]; ring

end ANN

private lemma exists_ann_holder_uniform_approx_aux {z : ℕ} (hz : 1 ≤ z)
    {lam B₀ : ℝ} (hlam : 0 < lam) (hB₀ : 0 < B₀) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {f : EuclideanSpace ℝ (Fin z) → ℝ}, InHolderClass z lam B₀ f →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        ∃ (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = 1),
          2 ≤ Φ.length ∧
          (∀ x ∈ unitCube z, |Φ.realizeEuclidScalar relu hin hout x - f x| ≤ ε) ∧
          (Φ.length : ℝ) ≤ C₁ * (Real.log (1 / ε) + 1) ∧
          (Φ.maxHiddenWidth : ℝ) ≤ C₂ * ε ^ (-(z : ℝ) / lam) * (Real.log (1 / ε) + 1) := by
  set s : ℕ := ⌊lam⌋₊; set M : ℕ := taylorTermCount z s; set M_poly : ℝ := (M : ℝ) * B₀
  set A : ℝ := B₀ * (z : ℝ) ^ (lam / 2)
  set B : ℝ := (2 : ℝ) ^ z * M_poly * ((z + 1 + M * (s + 1) : ℕ) : ℝ)
  have hA_pos : 0 < A :=
    mul_pos hB₀ (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < z)) _)
  have hM_pos : 0 < M_poly := mul_pos (by exact_mod_cast taylorTermCount_pos z s) hB₀
  have hB_pos : 0 < B := by positivity
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set K_N : ℝ := (2 * A) ^ (1 / lam) + 2
  set K_r : ℝ := (max 0 (Real.log (2 * B)) + 1) / Real.log 4 + 1
  set W_loc : ℕ := M * (2 * s + 12) + 3 * z + 12
  set C₁ : ℝ := ((z + s + 2 : ℕ) : ℝ) * (K_r + 2) + 3
  set C₂ : ℝ := (2 * K_N) ^ z * (W_loc : ℝ)
  refine ⟨C₁, C₂, by positivity, by positivity, fun {f} hf {ε} hε hε1 ↦ ?_⟩
  have hlog1_ge : 1 ≤ Real.log (1 / ε) + 1 := by
    linarith [Real.log_nonneg ((one_le_div hε).mpr hε1)]
  set N : ℕ := Nat.ceil ((2 * A / ε) ^ (1 / lam)) + 1
  have hN_ge : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_lower : (2 * A / ε) ^ (1 / lam) ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil ((2 * A / ε) ^ (1 / lam)) ≤ N))
  have herrTay : A * (N : ℝ) ^ (-lam) ≤ ε / 2 := by
    have hrpow := Real.rpow_le_rpow (by positivity) hN_lower (le_of_lt hlam)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hlam), Real.rpow_one] at hrpow
    rw [Real.rpow_neg (le_of_lt hN_pos), ← div_eq_mul_inv,
      div_le_iff₀ (Real.rpow_pos_of_pos hN_pos lam)]
    have h2A := mul_le_mul_of_nonneg_left hrpow (le_of_lt hε)
    rw [mul_div_cancel₀ _ (ne_of_gt hε)] at h2A; linarith
  set u : ℝ := max 0 (Real.log (2 * B / ε)) / Real.log 4; set r : ℕ := Nat.ceil u
  have herrArith : B * (4⁻¹ : ℝ) ^ r ≤ ε / 2 := by
    have hlog_le : Real.log (2 * B / ε) ≤ (r : ℝ) * Real.log 4 :=
      calc Real.log (2 * B / ε) ≤ max 0 (Real.log (2 * B / ε)) := le_max_right _ _
        _ = u * Real.log 4 := (div_mul_cancel₀ _ (ne_of_gt hlog4_pos)).symm
        _ ≤ (r : ℝ) * Real.log 4 := mul_le_mul_of_nonneg_right (Nat.le_ceil u) (le_of_lt hlog4_pos)
    have hexp : 2 * B / ε ≤ (4 : ℝ) ^ r := by
      calc 2 * B / ε = Real.exp (Real.log (2 * B / ε)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp ((r : ℝ) * Real.log 4) := Real.exp_le_exp.mpr hlog_le
        _ = (4 : ℝ) ^ r := by
            rw [← Real.rpow_natCast 4 r, Real.rpow_def_of_pos (by norm_num), mul_comm]
    have hinv4 : (4⁻¹ : ℝ) ^ r ≤ ε / (2 * B) := by
      rw [inv_pow]; calc ((4 : ℝ) ^ r)⁻¹ ≤ (2 * B / ε)⁻¹ := inv_anti₀ (by positivity) hexp
        _ = ε / (2 * B) := inv_div (2 * B) ε
    calc B * (4⁻¹ : ℝ) ^ r ≤ B * (ε / (2 * B)) := mul_le_mul_of_nonneg_left hinv4 (le_of_lt hB_pos)
      _ = ε / 2 := by have hBne : B ≠ 0 := ne_of_gt hB_pos; field_simp [hBne]
  let Φ : ANN := ANN.holderHatApproxRelu f s N r B₀
  have hin : Φ.inDim = z := ANN.inDim_holderHatApproxRelu f s N r B₀
  have hout : Φ.outDim = 1 := ANN.outDim_holderHatApproxRelu f s N r B₀
  refine ⟨Φ, hin, hout, ANN.two_le_length_holderHatApproxRelu f s N r B₀,
    fun x hx ↦ le_trans (ANN.abs_realizeEuclidScalar_holderHatApproxRelu_sub_le
      hz hN_ge hlam hB₀ hf r hin hout hx) (by linarith), ?_, ?_⟩
  · have hr_le : (r : ℝ) ≤ K_r * (Real.log (1 / ε) + 1) := by
      have hceil : (r : ℝ) < u + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (le_max_left _ _) (le_of_lt hlog4_pos))
      have hlog_eq : Real.log (2 * B / ε) = Real.log (2 * B) + Real.log (1 / ε) := by
        rw [show 2 * B / ε = (2 * B) * (1 / ε) by ring]
        exact Real.log_mul (by positivity) (by positivity)
      have hmax_le : max 0 (Real.log (2 * B / ε)) ≤
          (max 0 (Real.log (2 * B)) + 1) * (Real.log (1 / ε) + 1) := by
        rw [hlog_eq]
        have hm1 : Real.log (2 * B) ≤ max 0 (Real.log (2 * B)) := le_max_right _ _
        have hm2 : 0 ≤ max 0 (Real.log (2 * B)) := le_max_left _ _
        exact max_le (by positivity) (by nlinarith)
      have hu_le :
          u ≤ ((max 0 (Real.log (2 * B)) + 1) / Real.log 4) * (Real.log (1 / ε) + 1) := by
        dsimp only [u]; rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hmax_le (le_of_lt hlog4_pos)
      calc (r : ℝ) ≤ u + 1 := le_of_lt hceil
        _ ≤ ((max 0 (Real.log (2 * B)) + 1) / Real.log 4) * (Real.log (1 / ε) + 1) +
              1 * (Real.log (1 / ε) + 1) := add_le_add hu_le (by linarith)
        _ = K_r * (Real.log (1 / ε) + 1) := by dsimp only [K_r]; ring
    have hlen_real : (Φ.length : ℝ) ≤ ((z + s + 2 : ℕ) : ℝ) * ((r : ℝ) + 2) + 3 := by
      exact_mod_cast ANN.length_holderHatApproxRelu_le f s N r B₀
    calc (Φ.length : ℝ) ≤ ((z + s + 2 : ℕ) : ℝ) * ((r : ℝ) + 2) + 3 := hlen_real
      _ ≤ ((z + s + 2 : ℕ) : ℝ) * (K_r * (Real.log (1 / ε) + 1) + 2 * (Real.log (1 / ε) + 1)) +
            3 * (Real.log (1 / ε) + 1) := by gcongr <;> linarith
      _ = C₁ * (Real.log (1 / ε) + 1) := by dsimp only [C₁]; ring
  · have hε_rpow : 1 ≤ ε ^ (-(1 : ℝ) / lam) := by
      rw [show -(1 : ℝ) / lam = -(1 / lam) by ring, Real.rpow_neg (le_of_lt hε),
        ← Real.inv_rpow (le_of_lt hε), ← one_div]
      exact Real.one_le_rpow ((one_le_div hε).mpr hε1) (by positivity)
    have hN_upper : (N : ℝ) ≤ K_N * ε ^ (-(1 : ℝ) / lam) := by
      have hceil : (N : ℝ) < (2 * A / ε) ^ (1 / lam) + 2 := by
        have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 * A / ε) ^ (1 / lam))
        have hN_eq : (N : ℝ) = (Nat.ceil ((2 * A / ε) ^ (1 / lam)) : ℝ) + 1 := by
          dsimp only [N]; push_cast; ring
        linarith
      have hsplit : (2 * A / ε) ^ (1 / lam) = (2 * A) ^ (1 / lam) * ε ^ (-(1 : ℝ) / lam) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_neg_one ε, ← Real.rpow_mul (le_of_lt hε), neg_one_mul, neg_div]
      have h2_le : (2 : ℝ) ≤ 2 * ε ^ (-(1 : ℝ) / lam) := by
        calc (2 : ℝ) = 2 * 1 := by ring
          _ ≤ 2 * ε ^ (-(1 : ℝ) / lam) := mul_le_mul_of_nonneg_left hε_rpow zero_le_two
      calc (N : ℝ) ≤ (2 * A / ε) ^ (1 / lam) + 2 := le_of_lt hceil
        _ = (2 * A) ^ (1 / lam) * ε ^ (-(1 : ℝ) / lam) + 2 := by rw [hsplit]
        _ ≤ (2 * A) ^ (1 / lam) * ε ^ (-(1 : ℝ) / lam) + 2 * ε ^ (-(1 : ℝ) / lam) :=
            add_le_add le_rfl h2_le
        _ = K_N * ε ^ (-(1 : ℝ) / lam) := by dsimp only [K_N]; ring
    have hNp1_upper : ((N + 1 : ℕ) : ℝ) ≤ (2 * K_N) * ε ^ (-(1 : ℝ) / lam) := by
      have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
      calc ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
        _ ≤ 2 * (N : ℝ) := by linarith
        _ ≤ 2 * (K_N * ε ^ (-(1 : ℝ) / lam)) := mul_le_mul_of_nonneg_left hN_upper zero_le_two
        _ = (2 * K_N) * ε ^ (-(1 : ℝ) / lam) := by ring
    have hNp1_pow : (((N + 1) ^ z : ℕ) : ℝ) ≤ (2 * K_N) ^ z * ε ^ (-(z : ℝ) / lam) := by
      have hcast : (((N + 1) ^ z : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) ^ z := by push_cast; ring
      rw [hcast]
      calc ((N + 1 : ℕ) : ℝ) ^ z
          ≤ ((2 * K_N) * ε ^ (-(1 : ℝ) / lam)) ^ z :=
            pow_le_pow_left₀ (by positivity) hNp1_upper z
        _ = (2 * K_N) ^ z * (ε ^ (-(1 : ℝ) / lam)) ^ z := mul_pow _ _ z
        _ = (2 * K_N) ^ z * ε ^ (-(z : ℝ) / lam) := by
            congr 1; rw [← Real.rpow_natCast (ε ^ (-(1 : ℝ) / lam)) z,
              ← Real.rpow_mul (le_of_lt hε)]; congr 1; ring
    have hw_real : (Φ.maxHiddenWidth : ℝ) ≤ (((N + 1) ^ z : ℕ) : ℝ) * (W_loc : ℝ) := by
      exact_mod_cast ANN.maxHiddenWidth_holderHatApproxRelu_le f s N r B₀
    calc (Φ.maxHiddenWidth : ℝ) ≤ (((N + 1) ^ z : ℕ) : ℝ) * (W_loc : ℝ) := hw_real
      _ ≤ ((2 * K_N) ^ z * ε ^ (-(z : ℝ) / lam)) * (W_loc : ℝ) :=
          mul_le_mul_of_nonneg_right hNp1_pow (by positivity)
      _ = C₂ * ε ^ (-(z : ℝ) / lam) := by dsimp only [C₂]; ring
      _ ≤ C₂ * ε ^ (-(z : ℝ) / lam) * (Real.log (1 / ε) + 1) :=
          le_mul_of_one_le_right (by positivity) hlog1_ge

/-- **Everywhere-Uniform Deep ReLU Approximation of Multivariate Hölder Functions**:
for every `z ≥ 1`, `lam > 0`, `B₀ > 0`, there exist constants `C₁, C₂ > 0` (depending only on
`z, lam, B₀`) such that for every `f ∈ InHolderClass z lam B₀` and every accuracy `ε ∈ (0, 1]`,
there exists a ReLU network `Φ` (`inDim = z`, `outDim = 1`) satisfying:
1. `∀ x ∈ unitCube z, |Φ.realizeEuclidScalar relu hin hout x - f x| ≤ ε` (everywhere on `[0, 1]^z`),
2. `Φ.length ≤ C₁ * (Real.log (1 / ε) + 1)`,
3. `Φ.maxHiddenWidth ≤ C₂ * ε ^ (-(z : ℝ) / lam) * (Real.log (1 / ε) + 1)`. -/
theorem exists_ann_holder_uniform_approx {z : ℕ} (hz : 1 ≤ z)
    {lam B₀ : ℝ} (hlam : 0 < lam) (hB₀ : 0 < B₀) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {f : EuclideanSpace ℝ (Fin z) → ℝ}, InHolderClass z lam B₀ f →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        ∃ (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = 1),
          (∀ x ∈ unitCube z, |Φ.realizeEuclidScalar relu hin hout x - f x| ≤ ε) ∧
          (Φ.length : ℝ) ≤ C₁ * (Real.log (1 / ε) + 1) ∧
          (Φ.maxHiddenWidth : ℝ) ≤ C₂ * ε ^ (-(z : ℝ) / lam) * (Real.log (1 / ε) + 1) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hmain⟩ := exists_ann_holder_uniform_approx_aux hz hlam hB₀
  refine ⟨C₁, C₂, hC₁, hC₂, fun {f} hf {ε} hε hε1 ↦ ?_⟩
  obtain ⟨Φ, hin, hout, _, h1, h2, h3⟩ := hmain hf hε hε1; exact ⟨Φ, hin, hout, h1, h2, h3⟩

/-! ### Bounded-Domain Vector Extension -/

/-- Closed coordinate box `[-R, R]^z` in `EuclideanSpace ℝ (Fin z)`. -/
def closedBox (z : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin z)) :=
  {x | ∀ j : Fin z, x j ∈ Set.Icc (-R) R}

@[simp, grind =] lemma mem_closedBox_iff {z : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin z)} :
    x ∈ closedBox z R ↔ ∀ j : Fin z, x j ∈ Set.Icc (-R) R := Iff.rfl

/-- Affine bijection mapping `unitCube z = [0, 1]^z` onto `closedBox z R = [-R, R]^z`. -/
noncomputable def cubeToBox (R : ℝ) {z : ℕ} (y : EuclideanSpace ℝ (Fin z)) :
    EuclideanSpace ℝ (Fin z) :=
  WithLp.toLp 2 (fun j : Fin z ↦ 2 * R * y j - R)

@[simp, grind =] lemma cubeToBox_apply (R : ℝ) {z : ℕ} (y : EuclideanSpace ℝ (Fin z)) (j : Fin z) :
    cubeToBox R y j = 2 * R * y j - R := rfl

/-- Inverse affine bijection mapping `closedBox z R = [-R, R]^z` onto `unitCube z = [0, 1]^z`. -/
noncomputable def boxToCube (R : ℝ) {z : ℕ} (x : EuclideanSpace ℝ (Fin z)) :
    EuclideanSpace ℝ (Fin z) :=
  WithLp.toLp 2 (fun j : Fin z ↦ (x j + R) / (2 * R))

@[simp, grind =] lemma boxToCube_apply (R : ℝ) {z : ℕ} (x : EuclideanSpace ℝ (Fin z)) (j : Fin z) :
    boxToCube R x j = (x j + R) / (2 * R) := rfl

lemma boxToCube_mem_unitCube {R : ℝ} (hR : 0 < R) {z : ℕ}
    {x : EuclideanSpace ℝ (Fin z)} (hx : x ∈ closedBox z R) :
    boxToCube R x ∈ unitCube z := fun j ↦ by
  have hxj := hx j; rw [boxToCube_apply]
  exact ⟨div_nonneg (by linarith [hxj.1]) (by linarith),
    (div_le_one (by linarith)).mpr (by linarith [hxj.2])⟩

lemma cubeToBox_boxToCube {R : ℝ} (hR : R ≠ 0) {z : ℕ} (x : EuclideanSpace ℝ (Fin z)) :
    cubeToBox R (boxToCube R x) = x := by
  ext j; rw [cubeToBox_apply, boxToCube_apply]; field_simp [hR]; ring

namespace ANN

/-- Single affine layer `ℝ^z → ℝ^z` realizing `x ↦ (boxToCube R x).ofLp` for `R ≠ 0`. -/
noncomputable def boxToCubeLayer (R : ℝ) (z : ℕ) : AffineLayer z z where
  weight := (2 * R)⁻¹ • (1 : Matrix (Fin z) (Fin z) ℝ)
  bias := fun _ ↦ 2⁻¹

lemma eval_boxToCubeLayer {R : ℝ} (hR : R ≠ 0) (z : ℕ) (x : EuclideanSpace ℝ (Fin z)) :
    (boxToCubeLayer R z).eval x.ofLp = (boxToCube R x).ofLp := by
  ext j
  simp only [boxToCubeLayer, AffineLayer.eval_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, boxToCube_apply]
  field_simp [hR]

/-- Output projection matrix `ℝ^{m * 1} → ℝ^m` for `m`-output parallel networks. -/
def vecOutProjMatrix (m : ℕ) : Matrix (Fin m) (Fin (m * 1)) ℝ :=
  Matrix.of fun i idx ↦ if idx = finProdFinEquiv (i, 0) then 1 else 0

@[simp, grind =] lemma mulVec_vecOutProjMatrix (m : ℕ) (v : Fin m → Fin 1 → ℝ) :
    (vecOutProjMatrix m).mulVec (concatVec v) = fun i : Fin m ↦ v i 0 := by
  ext i; simp [vecOutProjMatrix, Matrix.mulVec, dotProduct]

/-- Combine `m` equal-depth scalar networks `Ψ i : ℝ^z → ℝ¹` with input rescaling
`boxToCubeLayer R z` into a single `ℝ^z → ℝ^m` ReLU network of depth `D` (`2 ≤ D`). -/
noncomputable def stackBoxScalarNets (R : ℝ) {m z D : ℕ} (_hD : 2 ≤ D)
    (Ψ : Fin m → ANN) (hL : ∀ i, (Ψ i).length = D)
    (hin : ∀ i, (Ψ i).inDim = z) (hout : ∀ i, (Ψ i).outDim = 1) : ANN :=
  ((matrixANN (vecOutProjMatrix m)).comp
    ((parallelizeConstInOut D z 1 Ψ hL hin hout).comp (extensionANN z m)
      ((inDim_parallelizeConstInOut D z 1 Ψ hL hin hout).trans
        (outDim_extensionANN z m).symm))
    ((inDim_matrixANN _).trans
      ((outDim_comp _ _ _).trans
        (outDim_parallelizeConstInOut D z 1 Ψ hL hin hout)).symm)).comp
    (single (boxToCubeLayer R z))
    (((inDim_comp _ _ _).trans ((inDim_comp _ _ _).trans (inDim_extensionANN z m))).trans
      (outDim_single _).symm)

lemma inDim_stackBoxScalarNets (R : ℝ) {m z D : ℕ} (hD : 2 ≤ D)
    (Ψ : Fin m → ANN) (hL : ∀ i, (Ψ i).length = D)
    (hin : ∀ i, (Ψ i).inDim = z) (hout : ∀ i, (Ψ i).outDim = 1) :
    (stackBoxScalarNets R hD Ψ hL hin hout).inDim = z := rfl

lemma outDim_stackBoxScalarNets (R : ℝ) {m z D : ℕ} (hD : 2 ≤ D)
    (Ψ : Fin m → ANN) (hL : ∀ i, (Ψ i).length = D)
    (hin : ∀ i, (Ψ i).inDim = z) (hout : ∀ i, (Ψ i).outDim = 1) :
    (stackBoxScalarNets R hD Ψ hL hin hout).outDim = m :=
  outDim_matrixANN (vecOutProjMatrix m)

lemma length_stackBoxScalarNets (R : ℝ) {m z D : ℕ} (hD : 2 ≤ D)
    (Ψ : Fin m → ANN) (hL : ∀ i, (Ψ i).length = D)
    (hin : ∀ i, (Ψ i).inDim = z) (hout : ∀ i, (Ψ i).outDim = 1) :
    (stackBoxScalarNets R hD Ψ hL hin hout).length = D := by
  rw [stackBoxScalarNets, length_comp, length_comp, length_comp, length_matrixANN,
    length_extensionANN, length_single, length_parallelizeConstInOut (by omega)]
  omega

lemma maxHiddenWidth_stackBoxScalarNets_le (R : ℝ) {m z D : ℕ} (hD : 2 ≤ D)
    (Ψ : Fin m → ANN) (hL : ∀ i, (Ψ i).length = D)
    (hin : ∀ i, (Ψ i).inDim = z) (hout : ∀ i, (Ψ i).outDim = 1)
    {W₀ : ℕ} (hW : ∀ i, (Ψ i).maxHiddenWidth ≤ W₀) :
    (stackBoxScalarNets R hD Ψ hL hin hout).maxHiddenWidth ≤ m * W₀ := by
  rw [stackBoxScalarNets, maxHiddenWidth_comp, maxHiddenWidth_comp, maxHiddenWidth_comp,
    maxHiddenWidth_matrixANN, extensionANN_def, maxHiddenWidth_matrixANN, maxHiddenWidth_single,
    Nat.max_zero, zero_max, Nat.max_zero, maxHiddenWidth_le_iff]
  intro k hk₁ hk₂
  rw [length_parallelizeConstInOut (by omega)] at hk₂
  rw [dimAt_parallelizeConstInOut (by omega) z 1 Ψ hL hin hout (le_of_lt hk₂)]
  calc ∑ i : Fin m, (Ψ i).dimAt k
      ≤ ∑ _i : Fin m, W₀ := Finset.sum_le_sum fun i _ ↦
        le_trans ((Ψ i).dimAt_le_maxHiddenWidth hk₁ (by rw [hL i]; exact hk₂)) (hW i)
    _ = m * W₀ := by simp

lemma realizeAt_stackBoxScalarNets {R : ℝ} (hR : R ≠ 0) {m z D : ℕ} (hD : 2 ≤ D)
    (Ψ : Fin m → ANN) (hL : ∀ i, (Ψ i).length = D)
    (hin : ∀ i, (Ψ i).inDim = z) (hout : ∀ i, (Ψ i).outDim = 1)
    (x : EuclideanSpace ℝ (Fin z)) (i : Fin m) :
    (stackBoxScalarNets R hD Ψ hL hin hout).realizeAt relu
        (inDim_stackBoxScalarNets R hD Ψ hL hin hout)
        (outDim_stackBoxScalarNets R hD Ψ hL hin hout) x.ofLp i =
      (Ψ i).realizeAt relu (hin i) (hout i) (boxToCube R x).ofLp 0 := by
  let Lbox := boxToCubeLayer R z
  let midNet : ANN := (parallelizeConstInOut D z 1 Ψ hL hin hout).comp (extensionANN z m)
    ((inDim_parallelizeConstInOut D z 1 Ψ hL hin hout).trans (outDim_extensionANN z m).symm)
  have hmid : (matrixANN (vecOutProjMatrix m)).inDim = midNet.outDim := (inDim_matrixANN _).trans
    ((outDim_comp _ _ _).trans (outDim_parallelizeConstInOut D z 1 Ψ hL hin hout)).symm
  have hbot : ((matrixANN (vecOutProjMatrix m)).comp midNet hmid).inDim = (single Lbox).outDim :=
    ((inDim_comp _ _ _).trans ((inDim_comp _ _ _).trans (inDim_extensionANN z m))).trans
      (outDim_single Lbox).symm
  have h1 : (stackBoxScalarNets R hD Ψ hL hin hout).realizeAt relu
      (inDim_stackBoxScalarNets R hD Ψ hL hin hout)
      (outDim_stackBoxScalarNets R hD Ψ hL hin hout) x.ofLp i =
      (((matrixANN (vecOutProjMatrix m)).comp midNet hmid).comp
        (single Lbox) hbot).realizeAt relu (inDim_single Lbox)
        (outDim_matrixANN (vecOutProjMatrix m)) x.ofLp i := rfl
  have h2 := congrFun (realizeAt_comp ((matrixANN (vecOutProjMatrix m)).comp midNet hmid)
    (single Lbox) hbot relu (inDim_single Lbox) (outDim_single Lbox)
    ((inDim_comp _ _ _).trans ((inDim_comp _ _ _).trans (inDim_extensionANN z m)))
    (outDim_matrixANN (vecOutProjMatrix m)) x.ofLp) i
  have hbox : (single Lbox).realizeAt relu
      (inDim_single Lbox) (outDim_single Lbox) x.ofLp = (boxToCube R x).ofLp := by
    ext j; exact congrFun (eval_boxToCubeLayer hR z x) j
  have h3 := congrFun (realizeAt_comp (matrixANN (vecOutProjMatrix m)) midNet hmid relu
    ((inDim_comp _ _ _).trans (inDim_extensionANN z m))
    ((outDim_comp _ _ _).trans (outDim_parallelizeConstInOut D z 1 Ψ hL hin hout))
    (inDim_matrixANN (vecOutProjMatrix m))
    (outDim_matrixANN (vecOutProjMatrix m)) (boxToCube R x).ofLp) i
  have hcast_id : castVec ((inDim_parallelizeConstInOut D z 1 Ψ hL hin hout).trans
      (outDim_extensionANN z m).symm) (concatVec (fun _ : Fin m ↦ (boxToCube R x).ofLp)) =
      concatVec (fun _ : Fin m ↦ (boxToCube R x).ofLp) := rfl
  have hmid_real : midNet.realize relu (boxToCube R x).ofLp =
      concatVec (fun k : Fin m ↦ (Ψ k).realizeAt relu (hin k) (hout k) (boxToCube R x).ofLp) := by
    change ((parallelizeConstInOut D z 1 Ψ hL hin hout).comp (extensionANN z m) _).realize
      relu (boxToCube R x).ofLp = _
    rw [realize_comp_extensionANN, hcast_id]
    exact realize_parallelizeConstInOut D z 1 Ψ hL hin hout relu _
  have hstep3 : midNet.realizeAt relu ((inDim_comp _ _ _).trans (inDim_extensionANN z m))
      ((outDim_comp _ _ _).trans (outDim_parallelizeConstInOut D z 1 Ψ hL hin hout))
      (boxToCube R x).ofLp =
      concatVec (fun k : Fin m ↦ (Ψ k).realizeAt relu (hin k) (hout k) (boxToCube R x).ofLp) :=
    (show midNet.realizeAt relu _ _ (boxToCube R x).ofLp =
      castVec _ (midNet.realize relu (boxToCube R x).ofLp) from rfl).trans
      (by rw [hmid_real]; ext idx; rfl)
  have hcast_in : castVec (inDim_matrixANN (vecOutProjMatrix m)) (concatVec fun k : Fin m ↦
      (Ψ k).realizeAt relu (hin k) (hout k) (boxToCube R x).ofLp) =
      concatVec (fun k : Fin m ↦ (Ψ k).realizeAt relu (hin k) (hout k) (boxToCube R x).ofLp) := rfl
  have hout_proj : (matrixANN (vecOutProjMatrix m)).realizeAt relu
      (inDim_matrixANN (vecOutProjMatrix m)) (outDim_matrixANN (vecOutProjMatrix m))
      (concatVec fun k : Fin m ↦ (Ψ k).realizeAt relu (hin k) (hout k) (boxToCube R x).ofLp) i =
      (Ψ i).realizeAt relu (hin i) (hout i) (boxToCube R x).ofLp 0 := by
    rw [realizeAt_apply, hcast_in, realize_matrixANN, mulVec_vecOutProjMatrix]; rfl
  exact h1.trans (h2.trans (by rw [hbox]; exact h3.trans (by rw [hstep3]; exact hout_proj)))

end ANN

/-- **Uniform-Architecture Bounded-Domain Vector Extension**:
for every `R > 0`, `m ≥ 1`, `z ≥ 1`, `lam > 0`, `B₀ > 0`, there exist constants `C₁, C₂ > 0`
such that for every accuracy `ε ∈ (0, 1]`, there exist uniform architecture dimensions `(D, W)`
with `D ≤ C₁ * (Real.log (1 / ε) + 1)` and
`W ≤ C₂ * ε ^ (-(z : ℝ) / lam) * (Real.log (1 / ε) + 1)` such that for ANY `m`-tuple of
functions `f : Fin m → EuclideanSpace ℝ (Fin z) → ℝ` whose pullbacks `fun y ↦ f i (cubeToBox R y)`
to `unitCube z` lie in `InHolderClass z lam B₀`, there exists a single ReLU network `Φ`
(`inDim = z`, `outDim = m`) of exact depth `D` and exact hidden width `W` at every hidden layer
`1 ≤ k < D` approximating `(f 0, ..., f (m - 1))` uniformly to within `ε` on `[-R, R]^z`. -/
theorem exists_uniform_relu_arch_approx {R : ℝ} (hR : 0 < R) {m z : ℕ} (hm : 1 ≤ m) (hz : 1 ≤ z)
    {lam B₀ : ℝ} (hlam : 0 < lam) (hB₀ : 0 < B₀) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        ∃ D W : ℕ, 2 ≤ D ∧ 1 ≤ W ∧
          (D : ℝ) ≤ C₁ * (Real.log (1 / ε) + 1) ∧
          (W : ℝ) ≤ C₂ * ε ^ (-(z : ℝ) / lam) * (Real.log (1 / ε) + 1) ∧
          ∀ (f : Fin m → EuclideanSpace ℝ (Fin z) → ℝ),
            (∀ i : Fin m, InHolderClass z lam B₀ (fun y ↦ f i (cubeToBox R y))) →
            ∃ (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = m),
              Φ.length = D ∧
              (∀ k, 1 ≤ k → k < Φ.length → Φ.dimAt k = W) ∧
              Φ.maxHiddenWidth = W ∧
              Φ.HasPosDims ∧
              ∀ x ∈ closedBox z R, ∀ i : Fin m,
                |Φ.realizeAt relu hin hout x.ofLp i - f i x| ≤ ε := by
  obtain ⟨C₁s, C₂s, hC₁s, hC₂s, hscal⟩ := exists_ann_holder_uniform_approx_aux hz hlam hB₀
  refine ⟨C₁s + 2, m * (C₂s + 2) + 1, by positivity, by positivity, fun {ε} hε hε1 ↦ ?_⟩
  have hlog1 : 1 ≤ Real.log (1 / ε) + 1 := by
    linarith [Real.log_nonneg ((one_le_div hε).mpr hε1)]
  have hε_pow : 1 ≤ ε ^ (-(z : ℝ) / lam) := by
    rw [show -(z : ℝ) / lam = -((z : ℝ) / lam) by ring, Real.rpow_neg (le_of_lt hε),
      ← Real.inv_rpow (le_of_lt hε), ← one_div]
    exact Real.one_le_rpow ((one_le_div hε).mpr hε1) (by positivity)
  have hscale_ge : 1 ≤ ε ^ (-(z : ℝ) / lam) * (Real.log (1 / ε) + 1) :=
    one_le_mul_of_one_le_of_one_le hε_pow hlog1
  set B_D : ℝ := C₁s * (Real.log (1 / ε) + 1)
  set B_W : ℝ := C₂s * ε ^ (-(z : ℝ) / lam) * (Real.log (1 / ε) + 1)
  set D : ℕ := max 2 (Nat.floor B_D); set W₀ : ℕ := Nat.floor B_W; set W : ℕ := max 1 (m * (W₀ + 2))
  have hD2 : 2 ≤ D := le_max_left 2 _; have hW1 : 1 ≤ W := le_max_left 1 _
  have hD_le : (D : ℝ) ≤ (C₁s + 2) * (Real.log (1 / ε) + 1) := by
    have hfl : (Nat.floor B_D : ℝ) ≤ B_D := Nat.floor_le (by positivity)
    have hDmax : (D : ℝ) ≤ max 2 B_D := by
      dsimp only [D]; push_cast
      exact max_le (le_max_left 2 B_D) (le_trans hfl (le_max_right 2 B_D))
    exact le_trans hDmax (max_le (by linarith) (by dsimp only [B_D]; nlinarith))
  have hW_le :
      (W : ℝ) ≤ (m * (C₂s + 2) + 1) * ε ^ (-(z : ℝ) / lam) * (Real.log (1 / ε) + 1) := by
    have hfl : (Nat.floor B_W : ℝ) ≤ B_W := Nat.floor_le (by positivity)
    have hWmax : (W : ℝ) ≤ max 1 ((m : ℝ) * (B_W + 2)) := by
      dsimp only [W, W₀]; push_cast
      exact max_le (le_max_left 1 _) (le_trans (by gcongr) (le_max_right 1 _))
    have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hrhs : (m : ℝ) * (B_W + 2) ≤
        (m * (C₂s + 2) + 1) * ε ^ (-(z : ℝ) / lam) * (Real.log (1 / ε) + 1) := by
      dsimp only [B_W]; nlinarith
    exact le_trans hWmax (max_le (by nlinarith) hrhs)
  refine ⟨D, W, hD2, hW1, hD_le, hW_le, fun f hf ↦ ?_⟩
  choose Ψ hinΨ houtΨ _ hΨ_err hΨ_len hΨ_width using fun i : Fin m ↦ hscal (hf i) hε hε1
  have hΨ_lenD : ∀ i : Fin m, (Ψ i).length ≤ D := fun i ↦
    le_trans (Nat.le_floor (hΨ_len i)) (le_max_right 2 _)
  have hΨ_widthW₀ : ∀ i : Fin m, (Ψ i).maxHiddenWidth ≤ W₀ := fun i ↦
    Nat.le_floor (hΨ_width i)
  let Ψext : Fin m → ANN := fun i ↦ ANN.extendDepth (Ψ i) D
  let Φraw : ANN := ANN.stackBoxScalarNets R hD2 Ψext
    (fun i ↦ ANN.length_extendDepth (Ψ i) (hΨ_lenD i))
    (fun i ↦ by rw [ANN.inDim_extendDepth, hinΨ i])
    (fun i ↦ by rw [ANN.outDim_extendDepth, houtΨ i])
  have hraw_len : Φraw.length = D := ANN.length_stackBoxScalarNets R hD2 Ψext _ _ _
  have hraw_2 : 2 ≤ Φraw.length := by rw [hraw_len]; exact hD2
  have hraw_width : Φraw.maxHiddenWidth ≤ W := by
    have hst := ANN.maxHiddenWidth_stackBoxScalarNets_le R hD2 Ψext
      (fun i ↦ ANN.length_extendDepth (Ψ i) (hΨ_lenD i))
      (fun i ↦ by rw [ANN.inDim_extendDepth, hinΨ i])
      (fun i ↦ by rw [ANN.outDim_extendDepth, houtΨ i])
      (W₀ := W₀ + 2) (fun i ↦ by
        have he := ANN.maxHiddenWidth_extendDepth_le (Ψ i) D; rw [houtΨ i] at he
        have hw := hΨ_widthW₀ i
        exact le_trans he (max_le (by omega) (by omega)))
    exact le_trans hst (le_max_right 1 _)
  let Φ : ANN := ANN.padUniformWidthDepth Φraw D W hraw_2 (le_of_eq hraw_len) hraw_width
  have hin : Φ.inDim = z :=
    (ANN.inDim_padUniformWidthDepth Φraw D W hraw_2 (le_of_eq hraw_len) hraw_width).trans
      (ANN.inDim_stackBoxScalarNets R hD2 Ψext _ _ _)
  have hout : Φ.outDim = m :=
    (ANN.outDim_padUniformWidthDepth Φraw D W hraw_2 (le_of_eq hraw_len) hraw_width).trans
      (ANN.outDim_stackBoxScalarNets R hD2 Ψext _ _ _)
  refine ⟨Φ, hin, hout,
    ANN.length_padUniformWidthDepth Φraw D W hraw_2 (le_of_eq hraw_len) hraw_width,
    fun k hk₁ hk₂ ↦ ANN.dimAt_padUniformWidthDepth Φraw D W hraw_2 (le_of_eq hraw_len) hraw_width
      hk₁ (by rwa [ANN.length_padUniformWidthDepth] at hk₂),
    ANN.maxHiddenWidth_padUniformWidthDepth Φraw D W hraw_2 (le_of_eq hraw_len) hraw_width,
    ANN.hasPosDims_padUniformWidthDepth Φraw D W hraw_2 (le_of_eq hraw_len) hraw_width hz hm hW1,
    fun x hx i ↦ ?_⟩
  have hpad_eval :
      Φ.realizeAt relu hin hout x.ofLp i =
        Φraw.realizeAt relu
          (ANN.inDim_stackBoxScalarNets R hD2 Ψext _ _ _)
          (ANN.outDim_stackBoxScalarNets R hD2 Ψext _ _ _) x.ofLp i :=
    congrFun (ANN.realizeAt_padUniformWidthDepth Φraw D W hraw_2 (le_of_eq hraw_len)
      hraw_width x.ofLp) i
  rw [hpad_eval, ANN.realizeAt_stackBoxScalarNets (ne_of_gt hR)]
  have hext_eval :
      (Ψext i).realizeAt relu
          (by rw [ANN.inDim_extendDepth, hinΨ i])
          (by rw [ANN.outDim_extendDepth, houtΨ i]) (boxToCube R x).ofLp 0 =
        (Ψ i).realizeEuclidScalar relu (hinΨ i) (houtΨ i) (boxToCube R x) := by
    rw [ANN.realizeEuclidScalar_def, ANN.realizeAt_apply, ANN.realizeAt_apply]
    simp only [Ψext]
    exact congrFun (ANN.realize_extendDepth (Ψ i) D
      (castVec (hinΨ i) (boxToCube R x).ofLp)) ((0 : Fin 1).cast (houtΨ i).symm)
  rw [hext_eval]
  have hmem : boxToCube R x ∈ unitCube z := boxToCube_mem_unitCube hR hx
  have hcube : f i (cubeToBox R (boxToCube R x)) = f i x := by
    rw [cubeToBox_boxToCube (ne_of_gt hR) x]
  rw [← hcube]; exact hΨ_err i (boxToCube R x) hmem

/-! ### Concrete Positive and Negative Witnesses -/

/-- Positive witness for the 1D ReLU hat partition of unity (`N = 2` on `[0, 1]`), together
with a negative witness at `u = -1 ∉ [0, 1]` where the partition vanishes. -/
theorem hat1DRelu_partition_witness :
    (ANN.hat1DRelu 2 1).inDim = 1 ∧
    (ANN.hat1DRelu 2 1).outDim = 1 ∧
    (ANN.hat1DRelu 2 1).length = 2 ∧
    (ANN.hat1DRelu 2 1).maxHiddenWidth = 3 ∧
    (ANN.hat1DRelu 2 1).HasPosDims ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∑ k : Fin 3, (ANN.hat1DRelu 2 (k : ℝ)).realizeAt relu
        (ANN.inDim_hat1DRelu _ _) (ANN.outDim_hat1DRelu _ _) ![u] 0 = 1) ∧
    (∑ k : Fin 3, (ANN.hat1DRelu 2 (k : ℝ)).realizeAt relu
        (ANN.inDim_hat1DRelu _ _) (ANN.outDim_hat1DRelu _ _) ![(-1 : ℝ)] 0 = 0) := by
  refine ⟨rfl, rfl, rfl, ANN.maxHiddenWidth_hat1DRelu 2 1, ANN.hasPosDims_hat1DRelu 2 1,
    fun u hu ↦ ?_, ?_⟩
  · simp only [ANN.realizeAt_hat1DRelu, Matrix.cons_val_zero]
    exact sum_fin_hatReluFun_eq_one (by decide : 1 ≤ 2) hu
  · simp only [ANN.realizeAt_hat1DRelu, Matrix.cons_val_zero, Fin.sum_univ_three, Fin.isValue,
      Fin.val_zero, CharP.cast_eq_zero, sub_zero, Fin.val_one, Nat.cast_one, Fin.val_two,
      Nat.cast_ofNat]
    rw [hatReluFun_eq_zero_of_one_le_abs (by norm_num : (1 : ℝ) ≤ |2 * (-1 : ℝ)|),
      hatReluFun_eq_zero_of_one_le_abs (by norm_num : (1 : ℝ) ≤ |2 * (-1 : ℝ) - 1|),
      hatReluFun_eq_zero_of_one_le_abs (by norm_num : (1 : ℝ) ≤ |2 * (-1 : ℝ) - 2|)]
    ring

private lemma continuousMultilinearCurryFin1_symm_opNorm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →L[ℝ] ℝ) :
    ‖(continuousMultilinearCurryFin1 ℝ E ℝ).symm L‖ ≤ ‖L‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg L) fun v ↦ ?_
  rw [Fin.prod_univ_one]
  simpa [continuousMultilinearCurryFin1_symm_apply] using L.le_opNorm (v 0)

/-- The squared Euclidean norm `x ↦ ‖x‖^2` belongs to `InHolderClass z 2 (2 * z)` for every
`z ≥ 1`. -/
theorem sqNormFun_inHolderClass {z : ℕ} (hz : 1 ≤ z) :
    InHolderClass z 2 (2 * (z : ℝ)) (fun x : EuclideanSpace ℝ (Fin z) ↦ ‖x‖ ^ 2) := by
  set E := EuclideanSpace ℝ (Fin z); set f : E → ℝ := fun x ↦ ‖x‖ ^ 2
  have hz_ge1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hsqrt_le : Real.sqrt (z : ℝ) ≤ (z : ℝ) := by
    calc Real.sqrt (z : ℝ) ≤ Real.sqrt ((z : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (z : ℝ) := Real.sqrt_sq (Nat.cast_nonneg z)
  have hcont : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_norm_sq ℝ
  let M : E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ E) ℝ :=
    (continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearMap.comp ((2 : ℝ) • innerSL ℝ)
  have hiter1 : iteratedFDeriv ℝ 1 f = M := by
    ext x v; rw [iteratedFDeriv_one_apply, fderiv_norm_sq]; simp [M]
  have hiter2_const : ∀ x y : E, iteratedFDeriv ℝ 2 f x = iteratedFDeriv ℝ 2 f y := fun x y ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedFDeriv_succ_eq_comp_left]; simp [hiter1, M.fderiv]
  have hinner_le : ∀ u : E, ‖innerSL ℝ u‖ ≤ ‖u‖ := fun u ↦
    ContinuousLinearMap.opNorm_le_bound (innerSL ℝ u) (norm_nonneg u) fun y ↦ by
      simpa using abs_real_inner_le_norm u y
  refine ⟨fun x _ ↦ (hcont.of_le (by exact_mod_cast le_top)).contDiffAt,
    fun k hk x hx ↦ ?_, fun x _ y _ ↦ ?_⟩
  · have hk2 : k ≤ 2 := by simpa using hk
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.norm_sq_eq]
      calc ∑ j : Fin z, ‖x j‖ ^ 2 ≤ ∑ _j : Fin z, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            rw [Real.norm_eq_abs, sq_abs]; have hxj := hx j; nlinarith [hxj.1, hxj.2]
        _ = (z : ℝ) := by simp
        _ ≤ 2 * (z : ℝ) := by linarith
    · rw [hiter1]
      have hnx : ‖x‖ ≤ Real.sqrt (z : ℝ) := by
        calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
          _ ≤ Real.sqrt (z : ℝ) := Real.sqrt_le_sqrt (by
              rw [EuclideanSpace.norm_sq_eq]
              calc ∑ j : Fin z, ‖x j‖ ^ 2 ≤ ∑ _j : Fin z, (1 : ℝ) :=
                    Finset.sum_le_sum fun j _ ↦ by
                      rw [Real.norm_eq_abs, sq_abs]; have hxj := hx j; nlinarith [hxj.1, hxj.2]
                _ = (z : ℝ) := by simp)
      calc ‖M x‖ ≤ ‖(2 : ℝ) • innerSL ℝ x‖ := continuousMultilinearCurryFin1_symm_opNorm_le _
        _ = 2 * ‖innerSL ℝ x‖ := by rw [norm_smul]; norm_num
        _ ≤ 2 * ‖x‖ := mul_le_mul_of_nonneg_left (hinner_le x) zero_le_two
        _ ≤ 2 * Real.sqrt (z : ℝ) := mul_le_mul_of_nonneg_left hnx zero_le_two
        _ ≤ 2 * (z : ℝ) := mul_le_mul_of_nonneg_left hsqrt_le zero_le_two
    · rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedFDeriv_succ_eq_comp_left]
      simp only [hiter1, M.fderiv, Function.comp_apply, LinearIsometryEquiv.norm_map]
      have hM_le : ‖M‖ ≤ 2 := by
        refine ContinuousLinearMap.opNorm_le_bound M zero_le_two fun v ↦ ?_
        calc ‖M v‖ ≤ ‖(2 : ℝ) • innerSL ℝ v‖ := continuousMultilinearCurryFin1_symm_opNorm_le _
          _ = 2 * ‖innerSL ℝ v‖ := by rw [norm_smul]; norm_num
          _ ≤ 2 * ‖v‖ := mul_le_mul_of_nonneg_left (hinner_le v) zero_le_two
      linarith
  · have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
    rw [hfl, hiter2_const x y, sub_self, norm_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Concrete positive witness: everywhere-uniform deep ReLU approximation of `x ↦ ‖x‖^2` on
`unitCube z` (`z ≥ 1`) with depth `O(log (1 / ε) + 1)` and width
`O(ε ^ (-z / 2) * (log (1 / ε) + 1))`. -/
theorem exists_ann_approx_sqNorm {z : ℕ} (hz : 1 ≤ z) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        ∃ (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = 1),
          (∀ x ∈ unitCube z, |Φ.realizeEuclidScalar relu hin hout x - ‖x‖ ^ 2| ≤ ε) ∧
          (Φ.length : ℝ) ≤ C₁ * (Real.log (1 / ε) + 1) ∧
          (Φ.maxHiddenWidth : ℝ) ≤ C₂ * ε ^ (-(z : ℝ) / 2) * (Real.log (1 / ε) + 1) := by
  have hB₀ : (0 : ℝ) < 2 * (z : ℝ) := by
    have hz_pos : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
    positivity
  obtain ⟨C₁, C₂, hC₁, hC₂, hmain⟩ :=
    exists_ann_holder_uniform_approx hz (by norm_num : (0 : ℝ) < 2) hB₀
  exact ⟨C₁, C₂, hC₁, hC₂, fun hε hε1 ↦ hmain (sqNormFun_inHolderClass hz) hε hε1⟩

/-- Negative witness 1 (unclipped Yarotsky squaring outside `[0, 1]`): at `x = 2 ∉ [0, 1]`,
`tentMap 2 = 0` and `tentMap 0 = 0`, so `yarotskySquareRelu m` evaluates to `2` for EVERY
depth `m`, incurring constant error `|2 - 2^2| = 2`. -/
theorem yarotskySquareRelu_failure_outside_unitInterval (m : ℕ) :
    (ANN.yarotskySquareRelu m).realizeAt relu
        (ANN.inDim_yarotskySquareRelu m) (ANN.outDim_yarotskySquareRelu m) ![2] 0 = 2 ∧
      |(ANN.yarotskySquareRelu m).realizeAt relu
          (ANN.inDim_yarotskySquareRelu m) (ANN.outDim_yarotskySquareRelu m) ![2] 0 -
        (2 : ℝ) ^ 2| = 2 := by
  have htent2 : tentMap 2 = 0 := by
    rw [tentMap_def, relu_eq_self_of_nonneg (by norm_num),
      relu_eq_self_of_nonneg (by norm_num), relu_eq_self_of_nonneg (by norm_num)]; ring
  have htent0 : tentMap 0 = 0 := by
    rw [tentMap_def, relu_zero, relu_eq_zero_of_nonpos (by norm_num),
      relu_eq_zero_of_nonpos (by norm_num)]; ring
  have hsaw : ∀ k : ℕ, sawtooth (k + 1) 2 = 0 := fun k ↦ by
    induction k with
    | zero => simpa using htent2
    | succ k ih => rw [sawtooth_succ, ih, htent0]
  have hval :
      (ANN.yarotskySquareRelu m).realizeAt relu
          (ANN.inDim_yarotskySquareRelu m) (ANN.outDim_yarotskySquareRelu m) ![2] 0 = 2 := by
    rw [ANN.realizeAt_yarotskySquareRelu]
    have h2 : (![(2 : ℝ)] 0) = 2 := rfl
    rw [h2, Finset.sum_eq_zero fun k _ ↦ by rw [hsaw k, mul_zero]]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Negative witness 2 (hat-partition Taylor approximation outside `[0, 1]^z`):
for any `z ≥ 1` and `N ≥ 1`, at `x_neg = -EuclideanSpace.single j₀ 1 ∉ unitCube z`, every
hat-partition network `holderHatApproxRelu (fun _ ↦ 1) s N r 1` evaluates to `0`, incurring
constant error `1` for all `N, r`. -/
theorem hatApprox_failure_outside_unitCube {z N : ℕ} (hz : 1 ≤ z)
    (hN : 1 ≤ N) (s r : ℕ) :
    let j₀ : Fin z := ⟨0, hz⟩
    let x_neg : EuclideanSpace ℝ (Fin z) := -EuclideanSpace.single j₀ (1 : ℝ)
    let f_const : EuclideanSpace ℝ (Fin z) → ℝ := fun _ ↦ 1
    let hin := ANN.inDim_holderHatApproxRelu f_const s N r 1
    let hout := ANN.outDim_holderHatApproxRelu f_const s N r 1
    (x_neg ∉ unitCube z ∧
      (ANN.holderHatApproxRelu f_const s N r 1).realizeEuclidScalar relu hin hout x_neg = 0 ∧
      |(ANN.holderHatApproxRelu f_const s N r 1).realizeEuclidScalar relu hin hout x_neg -
        f_const x_neg| = 1) := by
  intro j₀ x_neg f_const hin hout
  have hx_not : x_neg ∉ unitCube z := fun hmem ↦ by
    have h0 := (hmem j₀).1; have hval : x_neg j₀ = -1 := by simp [x_neg]
    linarith
  have hhat0 : ∀ m : Fin z → Fin (N + 1), multiHatFun N m x_neg = 0 := fun m ↦ by
    rw [multiHatFun_def]
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) (hatReluFun_eq_zero_of_one_le_abs ?_)
    have hval : x_neg j₀ = -1 := by simp [x_neg]
    rw [hval]
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hm0 : (0 : ℝ) ≤ (m j₀ : ℝ) := Nat.cast_nonneg _
    exact le_trans (by linarith) (neg_le_abs _)
  have hreal0 :
      (ANN.holderHatApproxRelu f_const s N r 1).realizeEuclidScalar relu hin hout x_neg = 0 := by
    rw [ANN.realizeEuclidScalar_holderHatApproxRelu]
    exact Finset.sum_eq_zero fun m _ ↦
      ANN.realizeAt_localTaylorHatRelu_eq_zero_of_multiHatFun_eq_zero z s N r 1
        (ANN.localTaylorCoeffs f_const s N m) m x_neg.ofLp (by simpa using hhat0 m)
  exact ⟨hx_not, hreal0, by rw [hreal0]; norm_num [f_const]⟩

/-- Negative witness 3 (single-layer affine network cannot be padded to depth 2, width 1):
the identity map on `ℝ^2` (`length = 1, maxHiddenWidth = 0`) has no depth-2, width-1 ReLU
realization, showing why padding a `length = 1` network to `D ≥ 2` requires
`2 * min inDim outDim ≤ W`. -/
theorem exists_single_layer_not_uniform_pad_narrow :
    let Φ := ANN.matrixANN (1 : Matrix (Fin 2) (Fin 2) ℝ)
    Φ.inDim = 2 ∧ Φ.outDim = 2 ∧ Φ.length = 1 ∧ Φ.maxHiddenWidth = 0 ∧
      ¬ ∃ (Ψ : ANN) (hin : Ψ.inDim = 2) (hout : Ψ.outDim = 2),
          Ψ.length = 2 ∧ Ψ.dimAt 1 = 1 ∧
          ∀ x : Fin 2 → ℝ, Ψ.realizeAt relu hin hout x = Φ.realize relu x := by
  intro Φ; refine ⟨rfl, rfl, rfl, ANN.maxHiddenWidth_matrixANN _, ?_⟩
  rintro ⟨⟨inD, outD, c⟩, hin, hout, hlen, hdim1, hreal⟩
  dsimp only at hin hout hlen hdim1; subst hin; subst hout
  rcases c with _ | ⟨L₁, tail⟩
  · simp at hlen
  · rcases tail with L₂ | ⟨head', tail'⟩
    · change _ = 1 at hdim1; subst hdim1
      have heval : ∀ x : Fin 2 → ℝ,
          (ANN.mk 2 2 (ANNChain.cons L₁ (ANNChain.single L₂))).realizeAt relu rfl rfl x =
            ![relu (L₁.weight 0 0 * x 0 + L₁.weight 0 1 * x 1 + L₁.bias 0) * L₂.weight 0 0 +
                L₂.bias 0,
              relu (L₁.weight 0 0 * x 0 + L₁.weight 0 1 * x 1 + L₁.bias 0) * L₂.weight 1 0 +
                L₂.bias 1] := fun x ↦ by
        ext i
        simp only [ANN.realizeAt_apply, castVec_rfl, ANN.realize_mk, ANNChain.realize_cons,
          ANNChain.realize_single, AffineLayer.eval_def, Matrix.mulVec, dotProduct,
          Fin.sum_univ_one, Fin.sum_univ_two, Pi.add_apply, multidimAct_apply, Fin.isValue]
        fin_cases i <;> simp [mul_comm]
      have h10 := hreal ![1, 0]; have hm10 := hreal ![-1, 0]; have h01 := hreal ![0, 1]
      rw [heval] at h10 hm10 h01
      have h10_0 := congrFun h10 0; have hm10_0 := congrFun hm10 0
      have h10_1 := congrFun h10 1; have hm10_1 := congrFun hm10 1
      have h01_1 := congrFun h01 1
      dsimp only [Φ] at h10_0 h10_1 hm10_0 hm10_1 h01_1
      simp only [ANN.realize_matrixANN, Matrix.one_mulVec, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, add_zero] at h10_0 h10_1
      simp only [ANN.realize_matrixANN, Matrix.one_mulVec, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, mul_neg, add_zero] at hm10_0 hm10_1
      simp only [ANN.realize_matrixANN, Matrix.one_mulVec, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, zero_add] at h01_1
      let r₁ : ℝ := relu (L₁.weight 0 0 + L₁.bias 0)
      let r₂ : ℝ := relu (-L₁.weight 0 0 + L₁.bias 0)
      have hrdiff : r₁ - r₂ ≠ 0 := fun h ↦ by
        have : (r₁ - r₂) * L₂.weight 0 0 = 2 := by dsimp only [r₁, r₂]; linarith
        rw [h, zero_mul] at this; norm_num at this
      have hw10 : L₂.weight 1 0 = 0 := by
        have : (r₁ - r₂) * L₂.weight 1 0 = 0 := by dsimp only [r₁, r₂]; linarith
        exact (mul_eq_zero.mp this).resolve_left hrdiff
      rw [hw10, mul_zero, zero_add] at h10_1 h01_1; linarith
    · have hlen' : (ANNChain.cons L₁ (ANNChain.cons head' tail')).length = 2 := hlen
      have hpos := ANNChain.length_pos tail'
      rw [ANNChain.length_cons, ANNChain.length_cons] at hlen'; omega

end NeuralNetwork
