module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Spherical Tensor PCA and Pure $p$-Spin Gaussian Hamiltonians

This module formalizes order-$k$ real tensors on $\mathbb{R}^N$, tensor symmetrization,
homogeneous polynomial evaluation, tensor operator norm, pure $k$-spin Gaussian Hamiltonians,
planted unit vectors, spherical overlap, spiked tensors, the spherical tensor PCA Hamiltonian,
and standard Gaussian / symmetric Gaussian tensor measures.

## Main Definitions

- `ProbabilityTheory.OrderKTensor`: order-$k$ real tensor `(Fin k → Fin N) → ℝ`.
- `ProbabilityTheory.tensorInner`: Frobenius inner product on `OrderKTensor k N`.
- `ProbabilityTheory.tensorPower`: symmetric rank-one tensor power $x^{\otimes k}$.
- `ProbabilityTheory.symmetrizeTensor`: permutation symmetrization of an order-$k$ tensor.
- `ProbabilityTheory.tensorEval`: contraction $\langle T, x^{\otimes k} \rangle$.
- `ProbabilityTheory.tensorOpNorm`: injective tensor operator norm on unit vectors.
- `ProbabilityTheory.pureKSpinHamiltonian`: normalized $k$-spin Hamiltonian
  $N^{-(k-1)/2} \langle G, x^{\otimes k} \rangle$.
- `ProbabilityTheory.plantedUnitVec`: normalized planted signal $N^{-1/2} x^*$.
- `ProbabilityTheory.sphericalOverlap`: normalized overlap $N^{-1} \langle x^*, x \rangle$.
- `ProbabilityTheory.spikedTensor`: rank-one spiked tensor $\lambda \sqrt{N} (u^*)^{\otimes k} + G$.
- `ProbabilityTheory.tensorPCAHamiltonian`: spherical tensor PCA Hamiltonian.
- `ProbabilityTheory.stdGaussianTensorMeasure`, `ProbabilityTheory.stdSymGaussianTensorMeasure`:
  i.i.d. $\mathcal{N}(0, 1)$ tensor law and its symmetrized pushforward.

## Main Results

- `ProbabilityTheory.tensorEval_tensorPower`: $\langle v^{\otimes k}, x^{\otimes k} \rangle =
  \langle v, x \rangle^k$.
- `ProbabilityTheory.tensorPCAHamiltonian_eq_signal_add_noise`: exact decomposition of the
  spiked Hamiltonian into $N \lambda \cdot \mathrm{overlap}(x^*, x)^k$ plus the pure noise term.
- `ProbabilityTheory.integral_pureKSpinHamiltonian_eq_zero`: zero mean of the pure $k$-spin
  Hamiltonian under `stdSymGaussianTensorMeasure k N`.
- `ProbabilityTheory.integral_pureKSpinHamiltonian_mul`: exact covariance
  $N (\langle x, y \rangle / N)^k$ of the pure $k$-spin Hamiltonian under
  `stdSymGaussianTensorMeasure k N`.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Real InnerProductSpace

namespace ProbabilityTheory

/-! ### Order-$k$ tensors, inner product, tensor powers, and symmetrization -/

/-- Order-$k$ real tensor on `Fin N`. -/
abbrev OrderKTensor (k N : ℕ) : Type := (Fin k → Fin N) → ℝ

/-- Frobenius inner product of two order-$k$ real tensors. -/
def tensorInner {k N : ℕ} (S T : OrderKTensor k N) : ℝ :=
  ∑ α : Fin k → Fin N, S α * T α

/-- Unfolding equation for `ProbabilityTheory.tensorInner`. -/
theorem tensorInner_def {k N : ℕ} (S T : OrderKTensor k N) :
    tensorInner S T = ∑ α : Fin k → Fin N, S α * T α := by rfl

/-- Symmetry of the Frobenius tensor inner product. -/
theorem tensorInner_comm {k N : ℕ} (S T : OrderKTensor k N) :
    tensorInner S T = tensorInner T S := by
  simp only [tensorInner_def]
  exact Finset.sum_congr rfl fun α _ ↦ mul_comm (S α) (T α)

/-- Left additivity of `ProbabilityTheory.tensorInner`. -/
theorem tensorInner_add_left {k N : ℕ} (R S T : OrderKTensor k N) :
    tensorInner (R + S) T = tensorInner R T + tensorInner S T := by
  simp only [tensorInner_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `ProbabilityTheory.tensorInner`. -/
theorem tensorInner_add_right {k N : ℕ} (R S T : OrderKTensor k N) :
    tensorInner R (S + T) = tensorInner R S + tensorInner R T := by
  simp only [tensorInner_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left scalar homogeneity of `ProbabilityTheory.tensorInner`. -/
theorem tensorInner_smul_left {k N : ℕ} (c : ℝ) (S T : OrderKTensor k N) :
    tensorInner (c • S) T = c * tensorInner S T := by
  simp only [tensorInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Right scalar homogeneity of `ProbabilityTheory.tensorInner`. -/
theorem tensorInner_smul_right {k N : ℕ} (c : ℝ) (S T : OrderKTensor k N) :
    tensorInner S (c • T) = c * tensorInner S T := by
  rw [tensorInner_comm, tensorInner_smul_left, tensorInner_comm]

/-- Zero left argument in `ProbabilityTheory.tensorInner`. -/
@[simp]
theorem tensorInner_zero_left {k N : ℕ} (T : OrderKTensor k N) :
    tensorInner 0 T = 0 := by
  simp [tensorInner_def]

/-- Zero right argument in `ProbabilityTheory.tensorInner`. -/
@[simp]
theorem tensorInner_zero_right {k N : ℕ} (T : OrderKTensor k N) :
    tensorInner T 0 = 0 := by
  simp [tensorInner_def]

/-- Symmetric rank-one $k$-th tensor power $x^{\otimes k}$ of $x \in \mathbb{R}^N$. -/
def tensorPower (k : ℕ) {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : OrderKTensor k N :=
  fun α ↦ ∏ r : Fin k, x.ofLp (α r)

/-- Unfolding equation for `ProbabilityTheory.tensorPower`. -/
theorem tensorPower_def (k : ℕ) {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    tensorPower k x = fun α ↦ ∏ r : Fin k, x.ofLp (α r) := by rfl

/-- Coordinate evaluation of `ProbabilityTheory.tensorPower`. -/
@[simp]
theorem tensorPower_apply (k : ℕ) {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (α : Fin k → Fin N) :
    tensorPower k x α = ∏ r : Fin k, x.ofLp (α r) := by rfl

/-- Scalar homogeneity of degree $k$ for `ProbabilityTheory.tensorPower`. -/
theorem tensorPower_smul (k : ℕ) {N : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    tensorPower k (c • x) = c ^ k • tensorPower k x := by
  ext α
  simp only [tensorPower_apply, PiLp.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Pi.smul_apply]

/-- Sign parity of `ProbabilityTheory.tensorPower` under negation. -/
theorem tensorPower_neg (k : ℕ) {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    tensorPower k (-x) = (-1 : ℝ) ^ k • tensorPower k x := by
  rw [← neg_one_smul ℝ x, tensorPower_smul]

/-- Permutation symmetrization of an order-$k$ real tensor. -/
noncomputable def symmetrizeTensor {k N : ℕ} (T : OrderKTensor k N) : OrderKTensor k N :=
  (Nat.factorial k : ℝ)⁻¹ • fun α ↦ ∑ σ : Equiv.Perm (Fin k), T (α ∘ σ)

/-- Unfolding equation for `ProbabilityTheory.symmetrizeTensor`. -/
theorem symmetrizeTensor_def {k N : ℕ} (T : OrderKTensor k N) :
    symmetrizeTensor T = (Nat.factorial k : ℝ)⁻¹ • fun α ↦ ∑ σ : Equiv.Perm (Fin k), T (α ∘ σ) :=
  by rfl

/-- Coordinate evaluation of `ProbabilityTheory.symmetrizeTensor`. -/
@[simp]
theorem symmetrizeTensor_apply {k N : ℕ} (T : OrderKTensor k N) (α : Fin k → Fin N) :
    symmetrizeTensor T α = (Nat.factorial k : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), T (α ∘ σ) := by
  rfl

/-- Permutation invariance of `ProbabilityTheory.symmetrizeTensor`. -/
theorem symmetrizeTensor_perm {k N : ℕ} (T : OrderKTensor k N) (α : Fin k → Fin N)
    (τ : Equiv.Perm (Fin k)) :
    symmetrizeTensor T (α ∘ τ) = symmetrizeTensor T α := by
  simp only [symmetrizeTensor_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
  rfl

/-- Idempotence of `ProbabilityTheory.symmetrizeTensor`. -/
@[simp]
theorem symmetrizeTensor_idem {k N : ℕ} (T : OrderKTensor k N) :
    symmetrizeTensor (symmetrizeTensor T) = symmetrizeTensor T := by
  ext α
  rw [symmetrizeTensor_apply]
  have hperm : ∀ σ : Equiv.Perm (Fin k), symmetrizeTensor T (α ∘ σ) = symmetrizeTensor T α :=
    fun σ ↦ symmetrizeTensor_perm T α σ
  simp_rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-- Every rank-one tensor power is already symmetric. -/
@[simp]
theorem symmetrizeTensor_tensorPower (k : ℕ) {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    symmetrizeTensor (tensorPower k x) = tensorPower k x := by
  ext α
  rw [symmetrizeTensor_apply]
  have hperm : ∀ σ : Equiv.Perm (Fin k), tensorPower k x (α ∘ σ) = tensorPower k x α :=
    fun σ ↦ by
      simp only [tensorPower_apply, Function.comp_apply]
      exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl
  simp_rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-- Measurability of tensor symmetrization on `OrderKTensor k N`. -/
@[fun_prop]
theorem measurable_symmetrizeTensor (k N : ℕ) :
    Measurable (symmetrizeTensor (k := k) (N := N)) := by
  rw [measurable_pi_iff]
  intro α
  simp only [symmetrizeTensor_apply]
  refine Measurable.const_mul (Finset.measurable_sum _ fun σ _ ↦ ?_) _
  exact measurable_pi_apply (α ∘ σ)

/-! ### Tensor evaluation, smoothness, and operator norm -/

/-- Contraction $\langle T, x^{\otimes k} \rangle$ of an order-$k$ tensor with $x \in \mathbb{R}^N$.
-/
def tensorEval {k N : ℕ} (T : OrderKTensor k N) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  tensorInner T (tensorPower k x)

/-- Unfolding equation for `ProbabilityTheory.tensorEval`. -/
theorem tensorEval_def {k N : ℕ} (T : OrderKTensor k N) (x : EuclideanSpace ℝ (Fin N)) :
    tensorEval T x = tensorInner T (tensorPower k x) := by rfl

/-- Additivity of `ProbabilityTheory.tensorEval` in the tensor argument. -/
theorem tensorEval_add {k N : ℕ} (S T : OrderKTensor k N) (x : EuclideanSpace ℝ (Fin N)) :
    tensorEval (S + T) x = tensorEval S x + tensorEval T x :=
  tensorInner_add_left S T (tensorPower k x)

/-- Scalar homogeneity of `ProbabilityTheory.tensorEval` in the tensor argument. -/
theorem tensorEval_smul {k N : ℕ} (c : ℝ) (T : OrderKTensor k N) (x : EuclideanSpace ℝ (Fin N)) :
    tensorEval (c • T) x = c * tensorEval T x :=
  tensorInner_smul_left c T (tensorPower k x)

/-- Negation of the tensor argument in `ProbabilityTheory.tensorEval`. -/
theorem tensorEval_neg {k N : ℕ} (T : OrderKTensor k N) (x : EuclideanSpace ℝ (Fin N)) :
    tensorEval (-T) x = -tensorEval T x := by
  rw [← neg_one_smul ℝ T, tensorEval_smul, neg_one_mul]

/-- Sign parity of `ProbabilityTheory.tensorEval` under negation of the vector argument. -/
theorem tensorEval_neg_right {k N : ℕ} (T : OrderKTensor k N) (x : EuclideanSpace ℝ (Fin N)) :
    tensorEval T (-x) = (-1 : ℝ) ^ k * tensorEval T x := by
  rw [tensorEval_def, tensorPower_neg, tensorInner_smul_right, tensorEval_def]

/-- Symmetrizing $T$ leaves `tensorEval T x` unchanged. -/
@[simp]
theorem tensorEval_symmetrizeTensor {k N : ℕ} (T : OrderKTensor k N)
    (x : EuclideanSpace ℝ (Fin N)) :
    tensorEval (symmetrizeTensor T) x = tensorEval T x := by
  simp only [tensorEval_def, tensorInner_def, symmetrizeTensor_apply]
  simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      (∑ α : Fin k → Fin N, T (α ∘ σ) * tensorPower k x α) =
        ∑ α : Fin k → Fin N, T α * tensorPower k x α := by
    intro σ
    let e : (Fin k → Fin N) ≃ (Fin k → Fin N) :=
      { toFun := fun α ↦ α ∘ σ
        invFun := fun β ↦ β ∘ σ.symm
        left_inv := fun α ↦ by ext r; simp
        right_inv := fun β ↦ by ext r; simp }
    refine Fintype.sum_equiv e _ _ fun α ↦ ?_
    have hp : tensorPower k x (α ∘ σ) = tensorPower k x α := by
      simp only [tensorPower_apply, Function.comp_apply]
      exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl
    exact congrArg (T (α ∘ σ) * ·) hp.symm
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-- Contraction of two rank-one tensor powers equals the $k$-th power of the inner product. -/
@[simp]
theorem tensorEval_tensorPower (k : ℕ) {N : ℕ} (v x : EuclideanSpace ℝ (Fin N)) :
    tensorEval (tensorPower k v) x = ⟪v, x⟫_ℝ ^ k := by
  rw [tensorEval_def, tensorInner_def]
  simp_rw [tensorPower_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.sum_pow (fun i : Fin N ↦ v.ofLp i * x.ofLp i) k]
  congr 1
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma contDiff_coord_euclideanSpace {N : ℕ} (i : Fin N) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin N) ↦ x.ofLp i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma contDiff_finset_prod {ι : Type*} {N : ℕ} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin N) → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ ⊤ (f i)) :
    ContDiff ℝ ⊤ (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x
      exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Smoothness ($C^\infty$) of `tensorEval T` on `EuclideanSpace ℝ (Fin N)`. -/
@[fun_prop]
theorem contDiff_tensorEval {k N : ℕ} (T : OrderKTensor k N) :
    ContDiff ℝ ⊤ (tensorEval T) := by
  have hfun : tensorEval T =
      fun x ↦ ∑ α : Fin k → Fin N, T α * ∏ r : Fin k, x.ofLp (α r) := by
    ext x
    simp [tensorEval_def, tensorInner_def]
  rw [hfun]
  refine ContDiff.sum fun α _ ↦ ContDiff.mul contDiff_const ?_
  exact contDiff_finset_prod Finset.univ fun r _ ↦ contDiff_coord_euclideanSpace (α r)

/-- Injective operator norm of an order-$k$ tensor over unit vectors in
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def tensorOpNorm {k N : ℕ} (T : OrderKTensor k N) : ℝ :=
  sSup ((fun u : Fin k → EuclideanSpace ℝ (Fin N) ↦
    |∑ α : Fin k → Fin N, T α * ∏ r : Fin k, (u r).ofLp (α r)|) '' {u | ∀ r, ‖u r‖ = 1})

/-- Unfolding equation for `ProbabilityTheory.tensorOpNorm`. -/
theorem tensorOpNorm_def {k N : ℕ} (T : OrderKTensor k N) :
    tensorOpNorm T = sSup ((fun u : Fin k → EuclideanSpace ℝ (Fin N) ↦
      |∑ α : Fin k → Fin N, T α * ∏ r : Fin k, (u r).ofLp (α r)|) '' {u | ∀ r, ‖u r‖ = 1}) :=
  by rfl

/-- Nonnegativity of `ProbabilityTheory.tensorOpNorm`. -/
theorem tensorOpNorm_nonneg {k N : ℕ} (T : OrderKTensor k N) :
    0 ≤ tensorOpNorm T := by
  rw [tensorOpNorm_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨u, _, rfl⟩
  exact abs_nonneg _

/-- The operator norm of the zero tensor is zero. -/
@[simp]
theorem tensorOpNorm_zero (k N : ℕ) :
    tensorOpNorm (0 : OrderKTensor k N) = 0 := by
  refine le_antisymm ?_ (tensorOpNorm_nonneg 0)
  rw [tensorOpNorm_def]
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨u, _, rfl⟩
  simp

/-! ### Pure $k$-spin Hamiltonian, spherical overlap, and tensor PCA Hamiltonian -/

/-- Normalized pure $k$-spin Gaussian Hamiltonian
$N^{-(k-1)/2} \langle G, x^{\otimes k} \rangle$. -/
noncomputable def pureKSpinHamiltonian (k N : ℕ) (G : OrderKTensor k N)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (N : ℝ) ^ (-(((k : ℝ) - 1) / 2)) * tensorEval G x

/-- Unfolding equation for `ProbabilityTheory.pureKSpinHamiltonian`. -/
theorem pureKSpinHamiltonian_def (k N : ℕ) (G : OrderKTensor k N) :
    pureKSpinHamiltonian k N G = fun x ↦ (N : ℝ) ^ (-(((k : ℝ) - 1) / 2)) * tensorEval G x :=
  by rfl

/-- Pointwise evaluation of `ProbabilityTheory.pureKSpinHamiltonian`. -/
@[simp]
theorem pureKSpinHamiltonian_apply (k N : ℕ) (G : OrderKTensor k N)
    (x : EuclideanSpace ℝ (Fin N)) :
    pureKSpinHamiltonian k N G x = (N : ℝ) ^ (-(((k : ℝ) - 1) / 2)) * tensorEval G x := by rfl

/-- Symmetrizing $G$ leaves `pureKSpinHamiltonian k N G x` unchanged. -/
theorem pureKSpinHamiltonian_symmetrizeTensor (k N : ℕ) (G : OrderKTensor k N)
    (x : EuclideanSpace ℝ (Fin N)) :
    pureKSpinHamiltonian k N (symmetrizeTensor G) x = pureKSpinHamiltonian k N G x := by
  rw [pureKSpinHamiltonian_apply, tensorEval_symmetrizeTensor, pureKSpinHamiltonian_apply]

/-- Sign parity of `pureKSpinHamiltonian k N G` under negation of $x$. -/
theorem pureKSpinHamiltonian_neg (k N : ℕ) (G : OrderKTensor k N)
    (x : EuclideanSpace ℝ (Fin N)) :
    pureKSpinHamiltonian k N G (-x) = (-1 : ℝ) ^ k * pureKSpinHamiltonian k N G x := by
  rw [pureKSpinHamiltonian_apply, tensorEval_neg_right, pureKSpinHamiltonian_apply]
  ring

/-- Smoothness ($C^\infty$) of `pureKSpinHamiltonian k N G`. -/
@[fun_prop]
theorem contDiff_pureKSpinHamiltonian (k N : ℕ) (G : OrderKTensor k N) :
    ContDiff ℝ ⊤ (pureKSpinHamiltonian k N G) :=
  contDiff_const.mul (contDiff_tensorEval G)

/-- Unit vector $u^* = N^{-1/2} x^*$ associated with a planted vector $x^* \in \mathbb{R}^N$. -/
noncomputable def plantedUnitVec {N : ℕ} (xStar : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  (Real.sqrt N)⁻¹ • xStar

/-- Unfolding equation for `ProbabilityTheory.plantedUnitVec`. -/
theorem plantedUnitVec_def {N : ℕ} (xStar : EuclideanSpace ℝ (Fin N)) :
    plantedUnitVec xStar = (Real.sqrt N)⁻¹ • xStar := by rfl

/-- Coordinate evaluation of `ProbabilityTheory.plantedUnitVec`. -/
@[simp]
theorem plantedUnitVec_apply {N : ℕ} (xStar : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    plantedUnitVec xStar i = (Real.sqrt N)⁻¹ * xStar i := by rfl

/-- If $0 < N$ and $\|x^*\| = \sqrt{N}$, then `plantedUnitVec xStar` has norm $1$. -/
theorem norm_plantedUnitVec {N : ℕ} (hN : 0 < N) {xStar : EuclideanSpace ℝ (Fin N)}
    (hx : ‖xStar‖ = Real.sqrt N) :
    ‖plantedUnitVec xStar‖ = 1 := by
  rw [plantedUnitVec_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg N)), hx]
  exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hN))

/-- Normalized spherical overlap $N^{-1} \langle x^*, x \rangle$ on $\mathbb{R}^N$. -/
noncomputable def sphericalOverlap {N : ℕ} (xStar x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (N : ℝ)⁻¹ * ⟪xStar, x⟫_ℝ

/-- Unfolding equation for `ProbabilityTheory.sphericalOverlap`. -/
theorem sphericalOverlap_def {N : ℕ} (xStar x : EuclideanSpace ℝ (Fin N)) :
    sphericalOverlap xStar x = (N : ℝ)⁻¹ * ⟪xStar, x⟫_ℝ := by rfl

/-- Symmetry of `ProbabilityTheory.sphericalOverlap`. -/
theorem sphericalOverlap_comm {N : ℕ} (xStar x : EuclideanSpace ℝ (Fin N)) :
    sphericalOverlap xStar x = sphericalOverlap x xStar := by
  rw [sphericalOverlap_def, real_inner_comm, sphericalOverlap_def]

/-- Negation of the second argument in `ProbabilityTheory.sphericalOverlap`. -/
theorem sphericalOverlap_neg_right {N : ℕ} (xStar x : EuclideanSpace ℝ (Fin N)) :
    sphericalOverlap xStar (-x) = -sphericalOverlap xStar x := by
  rw [sphericalOverlap_def, inner_neg_right, mul_neg, sphericalOverlap_def]

/-- Relation between `sphericalOverlap xStar x` and `⟪plantedUnitVec xStar, x⟫_ℝ`. -/
theorem sphericalOverlap_eq_inner_plantedUnitVec {N : ℕ} (hN : 0 < N)
    (xStar x : EuclideanSpace ℝ (Fin N)) :
    sphericalOverlap xStar x = (Real.sqrt N)⁻¹ * ⟪plantedUnitVec xStar, x⟫_ℝ := by
  rw [sphericalOverlap_def, plantedUnitVec_def, real_inner_smul_left, ← mul_assoc]
  congr 1
  rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_pos.mpr hN).le]

/-- Cauchy–Schwarz bound $|N^{-1} \langle x^*, x \rangle| \le 1$ on the sphere of radius
$\sqrt{N}$. -/
theorem abs_sphericalOverlap_le_one {N : ℕ} (hN : 0 < N) {xStar x : EuclideanSpace ℝ (Fin N)}
    (hxStar : ‖xStar‖ = Real.sqrt N) (hx : ‖x‖ = Real.sqrt N) :
    |sphericalOverlap xStar x| ≤ 1 := by
  rw [sphericalOverlap_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  calc
    (N : ℝ)⁻¹ * |⟪xStar, x⟫_ℝ|
        ≤ (N : ℝ)⁻¹ * (‖xStar‖ * ‖x‖) := by
          gcongr
          exact abs_real_inner_le_norm xStar x
    _ = (N : ℝ)⁻¹ * (Real.sqrt N * Real.sqrt N) := by rw [hxStar, hx]
    _ = (N : ℝ)⁻¹ * (N : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]
    _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')

/-- Self-overlap equals $1$ on the sphere of radius $\sqrt{N}$ when $0 < N$. -/
theorem sphericalOverlap_self {N : ℕ} (hN : 0 < N) {xStar : EuclideanSpace ℝ (Fin N)}
    (hxStar : ‖xStar‖ = Real.sqrt N) :
    sphericalOverlap xStar xStar = 1 := by
  rw [sphericalOverlap_def, real_inner_self_eq_norm_sq, hxStar,
    Real.sq_sqrt (Nat.cast_nonneg N)]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')

/-- Spiked order-$k$ tensor $\lambda \sqrt{N} (u^*)^{\otimes k} + G$. -/
noncomputable def spikedTensor (k N : ℕ) (lam : ℝ) (xStar : EuclideanSpace ℝ (Fin N))
    (G : OrderKTensor k N) : OrderKTensor k N :=
  (lam * Real.sqrt N) • tensorPower k (plantedUnitVec xStar) + G

/-- Unfolding equation for `ProbabilityTheory.spikedTensor`. -/
theorem spikedTensor_def (k N : ℕ) (lam : ℝ) (xStar : EuclideanSpace ℝ (Fin N))
    (G : OrderKTensor k N) :
    spikedTensor k N lam xStar G =
      (lam * Real.sqrt N) • tensorPower k (plantedUnitVec xStar) + G := by rfl

/-- Coordinate evaluation of `ProbabilityTheory.spikedTensor`. -/
@[simp]
theorem spikedTensor_apply (k N : ℕ) (lam : ℝ) (xStar : EuclideanSpace ℝ (Fin N))
    (G : OrderKTensor k N) (α : Fin k → Fin N) :
    spikedTensor k N lam xStar G α =
      lam * Real.sqrt N * tensorPower k (plantedUnitVec xStar) α + G α := by rfl

/-- At signal-to-noise ratio $\lambda = 0$, `spikedTensor` reduces to the noise tensor $G$. -/
@[simp]
theorem spikedTensor_zero_lam (k N : ℕ) (xStar : EuclideanSpace ℝ (Fin N))
    (G : OrderKTensor k N) :
    spikedTensor k N 0 xStar G = G := by
  simp [spikedTensor_def]

/-- Spherical tensor PCA Hamiltonian $N^{-(k-1)/2} \langle \lambda \sqrt{N} (u^*)^{\otimes k} + G,
x^{\otimes k} \rangle$. -/
noncomputable def tensorPCAHamiltonian (k N : ℕ) (lam : ℝ) (xStar : EuclideanSpace ℝ (Fin N))
    (G : OrderKTensor k N) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (N : ℝ) ^ (-(((k : ℝ) - 1) / 2)) * tensorEval (spikedTensor k N lam xStar G) x

/-- Unfolding equation for `ProbabilityTheory.tensorPCAHamiltonian`. -/
theorem tensorPCAHamiltonian_def (k N : ℕ) (lam : ℝ) (xStar : EuclideanSpace ℝ (Fin N))
    (G : OrderKTensor k N) :
    tensorPCAHamiltonian k N lam xStar G = fun x ↦
      (N : ℝ) ^ (-(((k : ℝ) - 1) / 2)) * tensorEval (spikedTensor k N lam xStar G) x := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.tensorPCAHamiltonian`. -/
@[simp]
theorem tensorPCAHamiltonian_apply (k N : ℕ) (lam : ℝ) (xStar : EuclideanSpace ℝ (Fin N))
    (G : OrderKTensor k N) (x : EuclideanSpace ℝ (Fin N)) :
    tensorPCAHamiltonian k N lam xStar G x =
      (N : ℝ) ^ (-(((k : ℝ) - 1) / 2)) * tensorEval (spikedTensor k N lam xStar G) x := by rfl

/-- Signal-plus-noise decomposition of `ProbabilityTheory.tensorPCAHamiltonian` for $0 < N$:
$$H_{k,N}(\lambda, x^*, G; x) = N \lambda \cdot \mathrm{overlap}(x^*, x)^k +
H_{k,N}^{\mathrm{pure}}(G; x).$$ -/
theorem tensorPCAHamiltonian_eq_signal_add_noise {k N : ℕ} (hN : 0 < N) (lam : ℝ)
    (xStar : EuclideanSpace ℝ (Fin N)) (G : OrderKTensor k N) (x : EuclideanSpace ℝ (Fin N)) :
    tensorPCAHamiltonian k N lam xStar G x =
      (N : ℝ) * lam * (sphericalOverlap xStar x) ^ k + pureKSpinHamiltonian k N G x := by
  rw [tensorPCAHamiltonian_apply, spikedTensor_def, tensorEval_add, tensorEval_smul,
    tensorEval_tensorPower, mul_add, pureKSpinHamiltonian_apply]
  congr 1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hinner : ⟪plantedUnitVec xStar, x⟫_ℝ = Real.sqrt N * sphericalOverlap xStar x := by
    rw [sphericalOverlap_eq_inner_plantedUnitVec hN, ← mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hNpos), one_mul]
  rw [hinner, mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 : ℝ)) k,
    ← Real.rpow_mul hNpos.le]
  have hpow : (N : ℝ) ^ (-(((k : ℝ) - 1) / 2)) * (lam * (N : ℝ) ^ (1 / 2 : ℝ) *
      ((N : ℝ) ^ ((1 / 2 : ℝ) * (k : ℝ)) * (sphericalOverlap xStar x) ^ k)) =
      lam * ((N : ℝ) ^ (-(((k : ℝ) - 1) / 2)) * (N : ℝ) ^ (1 / 2 : ℝ) *
        (N : ℝ) ^ ((1 / 2 : ℝ) * (k : ℝ))) * (sphericalOverlap xStar x) ^ k := by
    ring
  rw [hpow, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
  have hexp : -(((k : ℝ) - 1) / 2) + 1 / 2 + (1 / 2 : ℝ) * (k : ℝ) = 1 := by ring
  rw [hexp, Real.rpow_one]
  ring

/-- Sign parity of `ProbabilityTheory.tensorPCAHamiltonian` under negation of $x$. -/
theorem tensorPCAHamiltonian_neg (k N : ℕ) (lam : ℝ) (xStar : EuclideanSpace ℝ (Fin N))
    (G : OrderKTensor k N) (x : EuclideanSpace ℝ (Fin N)) :
    tensorPCAHamiltonian k N lam xStar G (-x) =
      (-1 : ℝ) ^ k * tensorPCAHamiltonian k N lam xStar G x := by
  rw [tensorPCAHamiltonian_apply, tensorEval_neg_right, tensorPCAHamiltonian_apply]
  ring

/-- Smoothness ($C^\infty$) of `tensorPCAHamiltonian k N lam xStar G`. -/
@[fun_prop]
theorem contDiff_tensorPCAHamiltonian (k N : ℕ) (lam : ℝ) (xStar : EuclideanSpace ℝ (Fin N))
    (G : OrderKTensor k N) :
    ContDiff ℝ ⊤ (tensorPCAHamiltonian k N lam xStar G) :=
  contDiff_const.mul (contDiff_tensorEval _)

/-! ### Standard Gaussian and symmetric Gaussian tensor measures -/

/-- Standard i.i.d. $\mathcal{N}(0, 1)$ product measure on `OrderKTensor k N`. -/
noncomputable def stdGaussianTensorMeasure (k N : ℕ) : Measure (OrderKTensor k N) :=
  Measure.pi (fun _ : Fin k → Fin N ↦ gaussianReal 0 1)

/-- Unfolding equation for `ProbabilityTheory.stdGaussianTensorMeasure`. -/
theorem stdGaussianTensorMeasure_def (k N : ℕ) :
    stdGaussianTensorMeasure k N =
      Measure.pi (fun _ : Fin k → Fin N ↦ gaussianReal 0 1) := by rfl

/-- Standard symmetric Gaussian tensor measure obtained by pushing `stdGaussianTensorMeasure k N`
forward along `symmetrizeTensor`. -/
noncomputable def stdSymGaussianTensorMeasure (k N : ℕ) : Measure (OrderKTensor k N) :=
  (stdGaussianTensorMeasure k N).map symmetrizeTensor

/-- Unfolding equation for `ProbabilityTheory.stdSymGaussianTensorMeasure`. -/
theorem stdSymGaussianTensorMeasure_def (k N : ℕ) :
    stdSymGaussianTensorMeasure k N =
      (stdGaussianTensorMeasure k N).map symmetrizeTensor := by rfl

/-- `stdGaussianTensorMeasure k N` is a probability measure. -/
instance instIsProbabilityMeasureStdGaussianTensorMeasure (k N : ℕ) :
    IsProbabilityMeasure (stdGaussianTensorMeasure k N) := by
  rw [stdGaussianTensorMeasure_def]
  infer_instance

/-- `stdGaussianTensorMeasure k N` is a probability measure. -/
theorem isProbabilityMeasure_stdGaussianTensorMeasure (k N : ℕ) :
    IsProbabilityMeasure (stdGaussianTensorMeasure k N) :=
  instIsProbabilityMeasureStdGaussianTensorMeasure k N

/-- `stdSymGaussianTensorMeasure k N` is a probability measure. -/
instance instIsProbabilityMeasureStdSymGaussianTensorMeasure (k N : ℕ) :
    IsProbabilityMeasure (stdSymGaussianTensorMeasure k N) := by
  rw [stdSymGaussianTensorMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_symmetrizeTensor k N).aemeasurable).mpr inferInstance

/-- `stdSymGaussianTensorMeasure k N` is a probability measure. -/
theorem isProbabilityMeasure_stdSymGaussianTensorMeasure (k N : ℕ) :
    IsProbabilityMeasure (stdSymGaussianTensorMeasure k N) :=
  instIsProbabilityMeasureStdSymGaussianTensorMeasure k N

private lemma integrable_coord_stdGaussian (k N : ℕ) (α : Fin k → Fin N) :
    Integrable (fun G : OrderKTensor k N ↦ G α) (stdGaussianTensorMeasure k N) := by
  rw [stdGaussianTensorMeasure_def]
  have hmp : MeasurePreserving (Function.eval α)
      (Measure.pi fun _ : Fin k → Fin N ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_eval _ α
  exact hmp.integrable_comp_of_integrable
    ((memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl)

private lemma integral_coord_stdGaussian (k N : ℕ) (α : Fin k → Fin N) :
    ∫ G : OrderKTensor k N, G α ∂stdGaussianTensorMeasure k N = 0 := by
  rw [stdGaussianTensorMeasure_def]
  have hmp := measurePreserving_eval (fun _ : Fin k → Fin N ↦ gaussianReal 0 1) α
  have h1 : (∫ G : (Fin k → Fin N) → ℝ, G α
      ∂Measure.pi fun _ : Fin k → Fin N ↦ gaussianReal 0 1) =
      ∫ z : ℝ, z ∂(Measure.pi fun _ : Fin k → Fin N ↦ gaussianReal 0 1).map
        (Function.eval α) := by
    symm
    exact integral_map (measurable_pi_apply α).aemeasurable aestronglyMeasurable_id
  rw [h1, hmp.map_eq]
  exact integral_id_gaussianReal

private lemma integrable_coord_mul_stdGaussian (k N : ℕ) (α β : Fin k → Fin N) :
    Integrable (fun G : OrderKTensor k N ↦ G α * G β) (stdGaussianTensorMeasure k N) := by
  by_cases h : α = β
  · subst h
    rw [stdGaussianTensorMeasure_def]
    have hmp : MeasurePreserving (Function.eval α)
        (Measure.pi fun _ : Fin k → Fin N ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
      measurePreserving_eval _ α
    have hsq : Integrable (fun z : ℝ ↦ z * z) (gaussianReal 0 1) := by
      have h2 := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_norm_rpow
        (by norm_num) (by simp)
      refine h2.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
      simp [Real.norm_eq_abs, ← sq]
    exact hmp.integrable_comp_of_integrable hsq
  · have hind : iIndepFun (fun (γ : Fin k → Fin N) (G : OrderKTensor k N) ↦ G γ)
        (stdGaussianTensorMeasure k N) := by
      rw [stdGaussianTensorMeasure_def]
      exact iIndepFun_pi fun _ ↦ aemeasurable_id
    exact (hind.indepFun h).integrable_mul
      (integrable_coord_stdGaussian k N α) (integrable_coord_stdGaussian k N β)

private lemma integral_coord_mul_stdGaussian (k N : ℕ) (α β : Fin k → Fin N) :
    ∫ G : OrderKTensor k N, G α * G β ∂stdGaussianTensorMeasure k N =
      if α = β then 1 else 0 := by
  by_cases h : α = β
  · subst h
    rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, stdGaussianTensorMeasure_def]
    have hmp := measurePreserving_eval (fun _ : Fin k → Fin N ↦ gaussianReal 0 1) α
    have hcomp : (∫ G : (Fin k → Fin N) → ℝ, G α * G α
        ∂Measure.pi fun _ : Fin k → Fin N ↦ gaussianReal 0 1) =
        ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 := by
      have h1 : (∫ G : (Fin k → Fin N) → ℝ, G α * G α
          ∂Measure.pi fun _ : Fin k → Fin N ↦ gaussianReal 0 1) =
          ∫ z : ℝ, z ^ 2 ∂(Measure.pi fun _ : Fin k → Fin N ↦ gaussianReal 0 1).map
            (Function.eval α) := by
        rw [integral_map (measurable_pi_apply α).aemeasurable (by fun_prop)]
        simp [sq]
      rw [h1, hmp.map_eq]
    rw [hcomp, TauCeti.Probability.integral_sq_gaussianReal 0 1]
    simp
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h]
    have hind : iIndepFun (fun (γ : Fin k → Fin N) (G : OrderKTensor k N) ↦ G γ)
        (stdGaussianTensorMeasure k N) := by
      rw [stdGaussianTensorMeasure_def]
      exact iIndepFun_pi fun _ ↦ aemeasurable_id
    change (∫ G : OrderKTensor k N,
      ((fun G : OrderKTensor k N ↦ G α) * (fun G : OrderKTensor k N ↦ G β)) G
        ∂stdGaussianTensorMeasure k N) = 0
    rw [(hind.indepFun h).integral_mul_eq_mul_integral
      (integrable_coord_stdGaussian k N α).aestronglyMeasurable
      (integrable_coord_stdGaussian k N β).aestronglyMeasurable,
      integral_coord_stdGaussian, zero_mul]

private lemma measurable_pureKSpinHamiltonian_tensor (k N : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) :
    Measurable (fun G : OrderKTensor k N ↦ pureKSpinHamiltonian k N G x) := by
  simp only [pureKSpinHamiltonian_apply, tensorEval_def, tensorInner_def]
  refine Measurable.const_mul (Finset.measurable_sum _ fun α _ ↦ ?_) _
  exact (measurable_pi_apply α).mul_const _

/-- Mean zero of `pureKSpinHamiltonian k N G x` under `stdSymGaussianTensorMeasure k N`. -/
theorem integral_pureKSpinHamiltonian_eq_zero (k N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    ∫ G, pureKSpinHamiltonian k N G x ∂stdSymGaussianTensorMeasure k N = 0 := by
  rw [stdSymGaussianTensorMeasure_def,
    integral_map (measurable_symmetrizeTensor k N).aemeasurable
      (measurable_pureKSpinHamiltonian_tensor k N x).aestronglyMeasurable]
  simp_rw [pureKSpinHamiltonian_symmetrizeTensor, pureKSpinHamiltonian_apply, tensorEval_def,
    tensorInner_def]
  rw [integral_const_mul, integral_finsetSum _ fun α _ ↦
    (integrable_coord_stdGaussian k N α).mul_const _]
  simp_rw [integral_mul_const, integral_coord_stdGaussian, zero_mul, Finset.sum_const_zero,
    mul_zero]

/-- Exact covariance of `pureKSpinHamiltonian k N` under `stdSymGaussianTensorMeasure k N` for
$0 < N$:
$$\mathbb{E}[H_{k,N}^{\mathrm{pure}}(G; x)\,H_{k,N}^{\mathrm{pure}}(G; y)] =
N \left(\frac{\langle x, y \rangle}{N}\right)^k.$$ -/
theorem integral_pureKSpinHamiltonian_mul (k : ℕ) {N : ℕ} (hN : 0 < N)
    (x y : EuclideanSpace ℝ (Fin N)) :
    ∫ G, pureKSpinHamiltonian k N G x * pureKSpinHamiltonian k N G y
        ∂stdSymGaussianTensorMeasure k N =
      (N : ℝ) * (⟪x, y⟫_ℝ / (N : ℝ)) ^ k := by
  have hmeas : Measurable (fun G : OrderKTensor k N ↦
      pureKSpinHamiltonian k N G x * pureKSpinHamiltonian k N G y) :=
    (measurable_pureKSpinHamiltonian_tensor k N x).mul
      (measurable_pureKSpinHamiltonian_tensor k N y)
  rw [stdSymGaussianTensorMeasure_def,
    integral_map (measurable_symmetrizeTensor k N).aemeasurable hmeas.aestronglyMeasurable]
  simp_rw [pureKSpinHamiltonian_symmetrizeTensor]
  set c : ℝ := (N : ℝ) ^ (-(((k : ℝ) - 1) / 2))
  have hpt : (fun G : OrderKTensor k N ↦
      pureKSpinHamiltonian k N G x * pureKSpinHamiltonian k N G y) =
      fun G : OrderKTensor k N ↦
        (c * c) * ∑ α : Fin k → Fin N, ∑ β : Fin k → Fin N,
          (G α * G β) * (tensorPower k x α * tensorPower k y β) := by
    ext G
    simp only [pureKSpinHamiltonian_apply, tensorEval_def, tensorInner_def, c]
    rw [show (N : ℝ) ^ (-(((k : ℝ) - 1) / 2)) * (∑ α, G α * tensorPower k x α) *
        ((N : ℝ) ^ (-(((k : ℝ) - 1) / 2)) * ∑ β, G β * tensorPower k y β) =
        ((N : ℝ) ^ (-(((k : ℝ) - 1) / 2)) * (N : ℝ) ^ (-(((k : ℝ) - 1) / 2))) *
          ((∑ α, G α * tensorPower k x α) * ∑ β, G β * tensorPower k y β) by ring,
      Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    ring
  rw [hpt, integral_const_mul]
  have hint_outer : ∀ α ∈ (Finset.univ : Finset (Fin k → Fin N)),
      Integrable (fun G : OrderKTensor k N ↦
        ∑ β : Fin k → Fin N, (G α * G β) * (tensorPower k x α * tensorPower k y β))
        (stdGaussianTensorMeasure k N) := fun α _ ↦
    integrable_finsetSum _ fun β _ ↦ (integrable_coord_mul_stdGaussian k N α β).mul_const _
  rw [integral_finsetSum _ hint_outer]
  have hsum_eq : (∑ α : Fin k → Fin N, ∫ G : OrderKTensor k N,
      ∑ β : Fin k → Fin N, (G α * G β) * (tensorPower k x α * tensorPower k y β)
        ∂stdGaussianTensorMeasure k N) = ⟪x, y⟫_ℝ ^ k := by
    have hrow : ∀ α : Fin k → Fin N,
        (∫ G : OrderKTensor k N,
          ∑ β : Fin k → Fin N, (G α * G β) * (tensorPower k x α * tensorPower k y β)
            ∂stdGaussianTensorMeasure k N) = tensorPower k x α * tensorPower k y α := by
      intro α
      rw [integral_finsetSum _ fun β _ ↦
        (integrable_coord_mul_stdGaussian k N α β).mul_const _]
      simp_rw [integral_mul_const, integral_coord_mul_stdGaussian]
      rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hβα
        simp [hβα.symm]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ α))
    simp_rw [hrow, ← tensorInner_def, ← tensorEval_def, tensorEval_tensorPower]
  rw [hsum_eq]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc2 : c * c = (N : ℝ) ^ (1 - (k : ℝ)) := by
    simp only [c, ← Real.rpow_add hNpos]
    congr 1
    ring
  rw [hc2, div_pow, div_eq_mul_inv, ← Real.rpow_natCast (N : ℝ) k,
    ← Real.rpow_neg hNpos.le]
  have hpow : (N : ℝ) * (⟪x, y⟫_ℝ ^ k * (N : ℝ) ^ (-(k : ℝ))) =
      ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(k : ℝ))) * ⟪x, y⟫_ℝ ^ k := by
    rw [Real.rpow_one]
    ring
  rw [hpow, ← Real.rpow_add hNpos]
  congr 2

/-! ### Concrete positive and negative witnesses -/

/-- Concrete $k = 3, N = 3$ positive witness for spherical overlap, odd-spin Hamiltonian
parity, and pure $3$-spin Gaussian covariance. -/
theorem exists_sphericalTensorPCA_odd_witness :
    ∃ xStar : EuclideanSpace ℝ (Fin 3),
      ‖xStar‖ = Real.sqrt 3 ∧
      sphericalOverlap xStar xStar = 1 ∧
      tensorPCAHamiltonian 3 3 2 xStar 0 xStar = 6 ∧
      tensorPCAHamiltonian 3 3 2 xStar 0 (-xStar) = -6 ∧
      ∫ G, pureKSpinHamiltonian 3 3 G xStar * pureKSpinHamiltonian 3 3 G xStar
        ∂stdSymGaussianTensorMeasure 3 3 = 3 := by
  let xStar : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (Real.sqrt 3)
  have hx : ‖xStar‖ = Real.sqrt 3 := by
    simp [xStar, PiLp.norm_single, abs_of_nonneg (Real.sqrt_nonneg 3)]
  have hov : sphericalOverlap xStar xStar = 1 := sphericalOverlap_self (by norm_num) hx
  have hpos : tensorPCAHamiltonian 3 3 2 xStar 0 xStar = 6 := by
    rw [tensorPCAHamiltonian_eq_signal_add_noise (by norm_num), hov, pureKSpinHamiltonian_apply,
      tensorEval_def, tensorInner_zero_left]
    norm_num
  refine ⟨xStar, hx, hov, hpos, ?_, ?_⟩
  · rw [tensorPCAHamiltonian_neg, hpos]
    norm_num
  · rw [integral_pureKSpinHamiltonian_mul 3 (by norm_num), real_inner_self_eq_norm_sq, hx,
      Real.sq_sqrt (by norm_num)]
    norm_num

/-- Negative parity witness at even order $k = 2, N = 3$: the spiked Hamiltonian is even rather
than odd under $x \mapsto -x$. -/
theorem exists_sphericalTensorPCA_even_parity_counterexample :
    ∃ xStar : EuclideanSpace ℝ (Fin 3),
      ‖xStar‖ = Real.sqrt 3 ∧
      tensorPCAHamiltonian 2 3 2 xStar 0 (-xStar) ≠
        -tensorPCAHamiltonian 2 3 2 xStar 0 xStar := by
  let xStar : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (Real.sqrt 3)
  have hx : ‖xStar‖ = Real.sqrt 3 := by
    simp [xStar, PiLp.norm_single, abs_of_nonneg (Real.sqrt_nonneg 3)]
  have hov : sphericalOverlap xStar xStar = 1 := sphericalOverlap_self (by norm_num) hx
  have hval : tensorPCAHamiltonian 2 3 2 xStar 0 xStar = 6 := by
    rw [tensorPCAHamiltonian_eq_signal_add_noise (by norm_num), hov, pureKSpinHamiltonian_apply,
      tensorEval_def, tensorInner_zero_left]
    norm_num
  refine ⟨xStar, hx, ?_⟩
  rw [tensorPCAHamiltonian_neg, hval]
  norm_num

end ProbabilityTheory
