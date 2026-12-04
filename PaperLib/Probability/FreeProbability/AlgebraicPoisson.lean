module

public import PaperLib.Combinatorics.Enumerative.FinpartitionMoments
public import PaperLib.Probability.FreeProbability.StarProbabilitySpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.RingTheory.PiTensorProduct
public import TauCeti.Algebra.Star.StarPolynomial
public import TauCeti.LinearAlgebra.TensorPower.Symmetric
public import TauCeti.Probability.FreeProbability.Cumulant.Basic

import Mathlib.LinearAlgebra.FreeAlgebra
import TauCeti.LinearAlgebra.FreeAlgebra

/-!
# Algebraic Poisson Probability Space and Symmetric-Tensor Quantization

This module develops the algebraic Poisson functional on noncommutative $*$-polynomials over a
unital complex $*$-algebra `A` together with its symmetric-tensor quantization $\lambda_M$,
exponential Fock-Poisson representation, Bernoulli approximation limit, moment-growth bounds, and
concrete matrix witnesses:

1. **Symmetric tensor power star and product weight $\omega^{\otimes M}$**: constructs the
   conjugate-linear involution `tensorPowerStar` on `TensorPower ℂ M A`, proves its involutivity,
   unit, product-reversing, and symmetry-preserving properties, defines the product functional
   `tensorPowerFunctional`, and proves positivity on algebraic squares
   (`tensorPowerFunctional_star_mul_self_nonneg`) for any `TauCeti.StarPositiveFunctional A` via
   Gram matrices and Schur's Hadamard product theorem (`Matrix.PosSemidef.hadamard`).
2. **Symmetric-tensor Poisson quantization $\lambda_M$**: defines `lambdaTensor`, establishes its
   symmetry, $*$-compatibility, normalization, and Lie-homomorphism identity `lambdaTensor_lie`,
   defines `poissonMomentSum`, proves the finite-particle contraction formula
   `tensorPowerFunctional_prod_lambdaTensor` using `Finpartition.sum_fiberPartition_smul`, and
   derives the Poisson exponential series `hasSum_poisson_tensorPowerFunctional_prod_lambdaTensor`.
3. **Bernoulli approximation limit**: defines `bernoulliPoissonMomentApprox` and proves convergence
   to the Poisson moment sum (`tendsto_bernoulliPoissonMomentApprox` and
   `tendsto_bernoulliPoissonMomentApprox_one`) via `Nat.tendsto_descFactorial_div_pow`.
4. **Abstract algebraic Poisson $*$-probability space and moment growth**: constructs
   `poissonWordLinearMap`, proves positivity (`poissonWordLinearMap_star_mul_self_nonneg`) from
   the Fock-Poisson sum, packages `poissonStarProbabilitySpace`, proves the connected two-point
   identity `poissonStarProbabilitySpace_connectedTwoPoint`, and establishes $C^*$-algebra
   triple-norm and Bell-number moment-growth bounds (`norm_poissonMomentSum_le_prod_tripleNorm`,
   `hasMomentGrowth_poissonStarProbabilitySpace_of_cstar`).
5. **Non-vacuity and sharpness witnesses**: verifies noncommutativity, moments, and moment growth
   on $M_2(\mathbb{C})$ (`algebraicPoisson_matrix_witness`) and shows non-traciality for the
   $(0, 0)$-entry vector state (`not_isTracial_poissonStarProbabilitySpace_entryZero`).
-/

public section

noncomputable section

open Filter Finset Matrix PiTensorProduct
open scoped ComplexOrder MatrixOrder Topology

namespace ProbabilityTheory

/-! ### 1. Symmetric Tensor Power Star and Weight $\omega^{\otimes M}$ -/

section TensorPowerStar

variable (M : ℕ) {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

private def tensorPowerStarAddHom :
    TensorPower ℂ M A →+ TensorPower ℂ M A :=
  PiTensorProduct.liftAddHom
    (fun p : ℂ × (Fin M → A) ↦ star p.1 • PiTensorProduct.tprod ℂ fun i ↦ star (p.2 i))
    (fun r f i hf ↦ by
      have hi : (fun j : Fin M ↦ star (f j)) i = 0 := by simp [hf]
      rw [(PiTensorProduct.tprod ℂ).map_coord_zero i hi, smul_zero])
    (fun f ↦ by simp)
    (fun r f i m₁ m₂ ↦ by
      have hupd (m : A) :
          (fun j : Fin M ↦ star (Function.update f i m j)) =
            Function.update (fun j : Fin M ↦ star (f j)) i (star m) := by
        ext j
        by_cases hj : j = i <;> simp [hj]
      dsimp only
      rw [hupd, hupd, hupd, star_add, MultilinearMap.map_update_add, smul_add])
    (fun r r' f ↦ by rw [star_add, add_smul])
    (fun r f i r' ↦ by
      have hupd :
          (fun j : Fin M ↦ star (Function.update f i (r' • f i) j)) =
            Function.update (fun j : Fin M ↦ star (f j)) i (star r' • star (f i)) := by
        ext j
        by_cases hj : j = i <;> simp [hj, star_smul]
      dsimp only
      rw [hupd, MultilinearMap.map_update_smul, RingHom.id_apply, Function.update_eq_self,
        smul_smul, star_mul])

private lemma tensorPowerStarAddHom_tprodCoeff (r : ℂ) (f : Fin M → A) :
    tensorPowerStarAddHom M (tprodCoeff ℂ r f) =
      star r • PiTensorProduct.tprod ℂ (fun i ↦ star (f i)) :=
  rfl

/-- Conjugate-linear involution on `TensorPower ℂ M A` reversing scalars by conjugation and
applying `star` slotwise on pure tensors. -/
def tensorPowerStar :
    TensorPower ℂ M A →ₛₗ[starRingEnd ℂ] TensorPower ℂ M A where
  toFun := tensorPowerStarAddHom M
  map_add' := map_add (tensorPowerStarAddHom M)
  map_smul' c x := by
    induction x using PiTensorProduct.induction_on' with
    | tprodCoeff r f =>
      change tensorPowerStarAddHom M (c • tprodCoeff ℂ r f) =
        starRingEnd ℂ c • tensorPowerStarAddHom M (tprodCoeff ℂ r f)
      rw [smul_tprodCoeff', tensorPowerStarAddHom_tprodCoeff, tensorPowerStarAddHom_tprodCoeff,
        smul_eq_mul, star_mul, starRingEnd_apply, smul_smul, mul_comm (star r) (star c)]
    | add x y hx hy =>
      change tensorPowerStarAddHom M (c • (x + y)) =
        starRingEnd ℂ c • tensorPowerStarAddHom M (x + y)
      rw [smul_add, map_add, map_add, hx, hy, smul_add]

/-- Evaluation of `tensorPowerStar` on a scaled pure tensor. -/
theorem tensorPowerStar_def (c : ℂ) (f : Fin M → A) :
    tensorPowerStar M (c • PiTensorProduct.tprod ℂ f) =
      star c • PiTensorProduct.tprod ℂ (fun i ↦ star (f i)) := by
  rw [← tprodCoeff_eq_smul_tprod]
  exact tensorPowerStarAddHom_tprodCoeff M c f

/-- Evaluation of `tensorPowerStar` on a pure tensor. -/
@[simp, grind =]
theorem tensorPowerStar_tprod (f : Fin M → A) :
    tensorPowerStar M (PiTensorProduct.tprod ℂ f) =
      PiTensorProduct.tprod ℂ (fun i ↦ star (f i)) := by
  simpa using tensorPowerStar_def M 1 f

/-- `tensorPowerStar M` is an involution on `TensorPower ℂ M A`. -/
theorem tensorPowerStar_involutive :
    Function.Involutive (tensorPowerStar M (A := A)) := by
  intro x
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [map_smulₛₗ, starRingEnd_apply, star_star, tensorPowerStar_tprod]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]

/-- `tensorPowerStar M` fixes the multiplicative unit `1`. -/
@[simp, grind =]
theorem tensorPowerStar_one :
    tensorPowerStar M (1 : TensorPower ℂ M A) = 1 := by
  rw [PiTensorProduct.one_def, tensorPowerStar_tprod]
  congr 1
  ext i
  simp

/-- `tensorPowerStar M` reverses multiplication on `TensorPower ℂ M A`. -/
theorem tensorPowerStar_mul (x y : TensorPower ℂ M A) :
    tensorPowerStar M (x * y) = tensorPowerStar M y * tensorPowerStar M x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod s g =>
      rw [PiTensorProduct.smul_tprod_mul_smul_tprod, tensorPowerStar_def, star_mul,
        tensorPowerStar_def, tensorPowerStar_def, PiTensorProduct.smul_tprod_mul_smul_tprod]
      congr 2
      ext i
      rw [Pi.mul_apply, star_mul]
      rfl
    | add y₁ y₂ hy₁ hy₂ =>
      rw [mul_add, map_add, hy₁, hy₂, map_add, add_mul]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [add_mul, map_add, hx₁, hx₂, map_add, mul_add]

/-- `tensorPowerStar M` preserves the submodule of symmetric tensors. -/
theorem tensorPowerStar_mem_symmetricTensors {x : TensorPower ℂ M A}
    (hx : x ∈ TensorPower.symmetricTensors ℂ A M) :
    tensorPowerStar M x ∈ TensorPower.symmetricTensors ℂ A M := by
  rw [TensorPower.mem_symmetricTensors] at hx ⊢
  intro σ
  have hcomm : ∀ z : TensorPower ℂ M A,
      PiTensorProduct.reindex ℂ (fun _ : Fin M ↦ A) σ (tensorPowerStar M z) =
        tensorPowerStar M (PiTensorProduct.reindex ℂ (fun _ : Fin M ↦ A) σ z) := by
    intro z
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      rw [tensorPowerStar_def, map_smul, PiTensorProduct.reindex_tprod,
        map_smul, PiTensorProduct.reindex_tprod, tensorPowerStar_def]
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, map_add, hz₁, hz₂, map_add, map_add]
  rw [hcomm, hx σ]

end TensorPowerStar

section TensorPowerFunctional

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The $M$-fold product linear functional $\omega^{\otimes M}$ on `TensorPower ℂ M A` associated
to a linear functional `ω : A →ₗ[ℂ] ℂ`. -/
def tensorPowerFunctional (ω : A →ₗ[ℂ] ℂ) (M : ℕ) : TensorPower ℂ M A →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiRing ℂ (Fin M) (1 : ℂ)).compLinearMap fun _ ↦ ω)

/-- Definitional unfolding of `tensorPowerFunctional`. -/
theorem tensorPowerFunctional_def (ω : A →ₗ[ℂ] ℂ) (M : ℕ) :
    tensorPowerFunctional ω M =
      PiTensorProduct.lift
        ((MultilinearMap.mkPiRing ℂ (Fin M) (1 : ℂ)).compLinearMap fun _ ↦ ω) := by
  rfl

/-- Evaluation of `tensorPowerFunctional` on a pure tensor. -/
@[simp, grind =]
theorem tensorPowerFunctional_tprod (ω : A →ₗ[ℂ] ℂ) (M : ℕ) (f : Fin M → A) :
    tensorPowerFunctional ω M (PiTensorProduct.tprod ℂ f) = ∏ i : Fin M, ω (f i) := by
  rw [tensorPowerFunctional_def, PiTensorProduct.lift.tprod]
  simp

/-- Value of `tensorPowerFunctional` on the multiplicative unit `1`. -/
@[simp, grind =]
theorem tensorPowerFunctional_one (ω : A →ₗ[ℂ] ℂ) (M : ℕ) :
    tensorPowerFunctional ω M (1 : TensorPower ℂ M A) = ω 1 ^ M := by
  rw [PiTensorProduct.one_def, tensorPowerFunctional_tprod]
  simp

private lemma exists_fin_sum_smul_tprod {M : ℕ} (y : TensorPower ℂ M A) :
    ∃ (k : ℕ) (c : Fin k → ℂ) (f : Fin k → Fin M → A),
      y = ∑ α : Fin k, c α • PiTensorProduct.tprod ℂ (f α) := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    refine ⟨1, fun _ ↦ r, fun _ ↦ f, ?_⟩
    simp
  | add x₁ x₂ hx₁ hx₂ =>
    obtain ⟨k₁, c₁, f₁, rfl⟩ := hx₁
    obtain ⟨k₂, c₂, f₂, rfl⟩ := hx₂
    refine ⟨k₁ + k₂, Fin.append c₁ c₂, Fin.append f₁ f₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun α _ ↦ ?_ <;> simp

private lemma posSemidef_allOnes (k : ℕ) :
    (Matrix.of fun _ _ : Fin k ↦ (1 : ℂ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp
  · have hsum :
        star x ⬝ᵥ ((Matrix.of fun _ _ : Fin k ↦ (1 : ℂ)) *ᵥ x) =
          star (∑ j : Fin k, x j) * (∑ j : Fin k, x j) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, Pi.star_apply, star_sum,
        Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    rw [hsum]
    exact star_mul_self_nonneg _

private lemma posSemidef_finProd_hadamard {k : ℕ} :
    ∀ (M : ℕ) (K : Fin M → Matrix (Fin k) (Fin k) ℂ),
      (∀ m : Fin M, (K m).PosSemidef) →
      (Matrix.of fun α β : Fin k ↦ ∏ m : Fin M, K m α β).PosSemidef
  | 0, _, _ => by
    simpa using posSemidef_allOnes k
  | M + 1, K, hK => by
    have hrest := posSemidef_finProd_hadamard M (fun m ↦ K m.succ) (fun m ↦ hK m.succ)
    have hhad :
        (Matrix.of fun α β : Fin k ↦ ∏ m : Fin (M + 1), K m α β) =
          Matrix.hadamard (K 0) (Matrix.of fun α β : Fin k ↦ ∏ m : Fin M, K m.succ α β) := by
      ext α β
      simp [Fin.prod_univ_succ]
    rw [hhad]
    exact (hK 0).hadamard hrest

private lemma posSemidef_gram_slot [StarRing A] [StarModule ℂ A]
    (ω : TauCeti.StarPositiveFunctional A) (k : ℕ) (g : Fin k → A) :
    (Matrix.of fun α β : Fin k ↦ ω (star (g α) * g β)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext α β
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    exact ω.star_apply_star_mul (g β) (g α)
  · have hquad :
        star x ⬝ᵥ ((Matrix.of fun α β : Fin k ↦ ω (star (g α) * g β)) *ᵥ x) =
          ω (star (∑ α : Fin k, x α • g α) * (∑ β : Fin k, x β • g β)) := by
      rw [star_sum, Finset.sum_mul]
      simp only [Finset.mul_sum, map_sum, star_smul, smul_mul_assoc, mul_smul_comm, map_smul,
        smul_eq_mul, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      ring
    rw [hquad]
    exact ω.square_nonneg _

/-- Positivity of $\omega^{\otimes M}$ on algebraic squares $y^* y$ for any positive functional
`ω : TauCeti.StarPositiveFunctional A`. -/
theorem tensorPowerFunctional_star_mul_self_nonneg [StarRing A] [StarModule ℂ A]
    (ω : TauCeti.StarPositiveFunctional A) (M : ℕ) (y : TensorPower ℂ M A) :
    0 ≤ tensorPowerFunctional ω.toLinearMap M (tensorPowerStar M y * y) := by
  obtain ⟨k, c, f, rfl⟩ := exists_fin_sum_smul_tprod y
  have hstar :
      tensorPowerStar M (∑ α : Fin k, c α • PiTensorProduct.tprod ℂ (f α)) =
        ∑ α : Fin k, star (c α) • PiTensorProduct.tprod ℂ (fun m ↦ star (f α m)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_smulₛₗ, starRingEnd_apply, tensorPowerStar_tprod]
  rw [hstar, Finset.sum_mul]
  simp_rw [Finset.mul_sum, PiTensorProduct.smul_tprod_mul_smul_tprod, map_sum, map_smul,
    tensorPowerFunctional_tprod, smul_eq_mul, Pi.mul_apply,
    TauCeti.StarPositiveFunctional.toLinearMap_apply]
  let K : Fin M → Matrix (Fin k) (Fin k) ℂ := fun m ↦
    Matrix.of fun α β ↦ ω (star (f α m) * f β m)
  have hK : ∀ m : Fin M, (K m).PosSemidef := fun m ↦ posSemidef_gram_slot ω k (fun α ↦ f α m)
  have hG : (Matrix.of fun α β : Fin k ↦ ∏ m : Fin M, K m α β).PosSemidef :=
    posSemidef_finProd_hadamard M K hK
  have hquad := hG.dotProduct_mulVec_nonneg c
  have hsum :
      ∑ α : Fin k, ∑ β : Fin k, star (c α) * c β * ∏ m : Fin M, ω (star (f α m) * f β m) =
        star c ⬝ᵥ ((Matrix.of fun α β : Fin k ↦ ∏ m : Fin M, K m α β) *ᵥ c) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, K, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    ring
  simpa only [hsum] using hquad

end TensorPowerFunctional

/-! ### 2. Symmetric-Tensor Poisson Quantization $\lambda_M$ -/

section LambdaTensor

variable (M : ℕ) {A : Type*} [Ring A] [Algebra ℂ A]

/-- Symmetric-tensor Poisson quantization $\lambda_M(a) = \sum_{j=0}^{M-1} a^{(j)}$ embedding
`A` linearly into `TensorPower ℂ M A`. -/
def lambdaTensor : A →ₗ[ℂ] TensorPower ℂ M A :=
  ∑ j : Fin M, (PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Fin M ↦ A) j).toLinearMap

/-- Definitional unfolding of `lambdaTensor`. -/
theorem lambdaTensor_def :
    lambdaTensor M (A := A) =
      ∑ j : Fin M, (PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Fin M ↦ A) j).toLinearMap :=
  by rfl

/-- Evaluation of `lambdaTensor` at `a : A`. -/
@[simp, grind =]
theorem lambdaTensor_apply (a : A) :
    lambdaTensor M a =
      ∑ j : Fin M, PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Fin M ↦ A) j a := by
  simp [lambdaTensor_def]

/-- Every value of `lambdaTensor M` lies in the symmetric tensor subspace. -/
theorem lambdaTensor_mem_symmetricTensors (a : A) :
    lambdaTensor M a ∈ TensorPower.symmetricTensors ℂ A M := by
  rw [TensorPower.mem_symmetricTensors, lambdaTensor_apply]
  intro σ
  rw [map_sum]
  have hsingle (j : Fin M) :
      PiTensorProduct.reindex ℂ (fun _ : Fin M ↦ A) σ
          (PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Fin M ↦ A) j a) =
        PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Fin M ↦ A) (σ j) a := by
    simp only [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.reindex_tprod]
    congr 1
    ext i
    simp [Pi.mulSingle_apply, Equiv.symm_apply_eq]
  simp_rw [hsingle]
  exact Equiv.sum_comp σ fun j ↦
    PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Fin M ↦ A) j a

/-- `lambdaTensor M` intertwines `star` on `A` with `tensorPowerStar M`. -/
theorem lambdaTensor_star [StarRing A] [StarModule ℂ A] (a : A) :
    lambdaTensor M (star a) = tensorPowerStar M (lambdaTensor M a) := by
  rw [lambdaTensor_apply, lambdaTensor_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [PiTensorProduct.singleAlgHom_apply, tensorPowerStar_tprod]
  congr 1
  ext i
  by_cases hi : i = j <;> simp [hi]

/-- Value of `lambdaTensor M` on the multiplicative unit `1`. -/
theorem lambdaTensor_one :
    lambdaTensor M (1 : A) = (M : ℂ) • (1 : TensorPower ℂ M A) := by
  rw [lambdaTensor_apply]
  simp_rw [map_one]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

/-- `lambdaTensor M` is a Lie algebra homomorphism:
$\lambda_M(a)\lambda_M(b) - \lambda_M(b)\lambda_M(a) = \lambda_M(ab - ba)$. -/
theorem lambdaTensor_lie (a b : A) :
    lambdaTensor M a * lambdaTensor M b - lambdaTensor M b * lambdaTensor M a =
      lambdaTensor M (a * b - b * a) := by
  have hcomm {j k : Fin M} (hjk : j ≠ k) :
      PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Fin M ↦ A) j a *
          PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Fin M ↦ A) k b =
        PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Fin M ↦ A) k b *
          PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Fin M ↦ A) j a := by
    simp only [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
    congr 1
    ext i
    by_cases hij : i = j <;> by_cases hik : i = k <;> simp [hij, hik, hjk]
  rw [lambdaTensor_apply, lambdaTensor_apply, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hswap :
      (∑ j : Fin M, ∑ k : Fin M,
          PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Fin M ↦ A) j b *
            PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Fin M ↦ A) k a) =
        ∑ j : Fin M, ∑ k : Fin M,
          PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Fin M ↦ A) k b *
            PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Fin M ↦ A) j a :=
    Finset.sum_comm
  rw [hswap, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [lambdaTensor_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · rw [← map_mul, ← map_mul, ← map_sub]
  · intro k _ hkj
    rw [hcomm hkj.symm, sub_self]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

end LambdaTensor

section PoissonMomentSum

/-- The algebraic Poisson word moment $\sum_{P \in \mathcal{P}(n)} \omega_P(a_1, \dots, a_n)$. -/
@[expose]
def poissonMomentSum {A : Type*} [Monoid A] (ω : A → ℂ) {n : ℕ} (a : Fin n → A) : ℂ :=
  ∑ P : Finpartition (Finset.univ : Finset (Fin n)), TauCeti.partitionMoment ω a P

/-- Definitional unfolding of `poissonMomentSum`. -/
theorem poissonMomentSum_def {A : Type*} [Monoid A] (ω : A → ℂ) {n : ℕ} (a : Fin n → A) :
    poissonMomentSum ω a =
      ∑ P : Finpartition (Finset.univ : Finset (Fin n)), TauCeti.partitionMoment ω a P :=
  rfl

/-- The empty-word Poisson moment equals `1`. -/
@[simp, grind =]
theorem poissonMomentSum_zero {A : Type*} [Monoid A] (ω : A → ℂ) (a : Fin 0 → A) :
    poissonMomentSum ω a = 1 := by
  rw [poissonMomentSum_def]
  have hsub : Subsingleton (Finpartition (Finset.univ : Finset (Fin 0))) := by
    refine ⟨fun P Q ↦ Finpartition.ext ?_⟩
    have h0 : (Finset.univ : Finset (Fin 0)) = ∅ := Finset.univ_eq_empty
    rw [Finpartition.parts_eq_empty_iff.mpr h0, Finpartition.parts_eq_empty_iff.mpr h0]
  rw [Finset.sum_eq_single (⊥ : Finpartition (Finset.univ : Finset (Fin 0)))]
  · rw [TauCeti.partitionMoment_bot, Finset.univ_eq_empty, Finset.prod_empty]
  · intro P _ hne
    exact absurd (Subsingleton.elim P ⊥) hne
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- The single-letter Poisson moment equals `ω (a 0)`. -/
@[simp, grind =]
theorem poissonMomentSum_one {A : Type*} [Monoid A] (ω : A → ℂ) (a : Fin 1 → A) :
    poissonMomentSum ω a = ω (a 0) := by
  rw [poissonMomentSum_def]
  have hsub : Subsingleton (Finpartition (Finset.univ : Finset (Fin 1))) := by
    refine ⟨fun P Q ↦ Finpartition.ext_of_part fun i hi ↦ ?_⟩
    have hmem (R : Finpartition (Finset.univ : Finset (Fin 1))) :
        R.part i = (Finset.univ : Finset (Fin 1)) := by
      refine Finset.Subset.antisymm (R.part_subset _) fun j _ ↦ ?_
      rw [Subsingleton.elim j i]
      exact R.mem_part hi
    rw [hmem P, hmem Q]
  rw [Finset.sum_eq_single (⊥ : Finpartition (Finset.univ : Finset (Fin 1)))]
  · rw [TauCeti.partitionMoment_bot]
    simp
  · intro P _ hne
    exact absurd (Subsingleton.elim P ⊥) hne
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma finpartition_fin2_univ_eq :
    (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 2)))) = {⊥, ⊤} := by
  have h2 (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  ext P
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases h1 : (1 : Fin 2) ∈ P.part 0
  · right
    refine Finpartition.ext_of_part fun i _ ↦ ?_
    rw [Finpartition.part_top (Finset.mem_univ i)]
    have hpart0 : P.part 0 = Finset.univ := by
      refine Finset.Subset.antisymm (P.part_subset 0) fun j _ ↦ ?_
      rcases h2 j with rfl | rfl
      · exact P.mem_part (Finset.mem_univ 0)
      · exact h1
    rcases h2 i with rfl | rfl
    · exact hpart0
    · have hpart1 : P.part 1 = P.part 0 :=
        P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ (0 : Fin 2))) h1
      rw [hpart1, hpart0]
  · left
    refine Finpartition.ext_of_part fun i _ ↦ ?_
    rw [Finpartition.part_bot (Finset.mem_univ i)]
    rcases h2 i with rfl | rfl
    · refine Finset.Subset.antisymm (fun j hj ↦ ?_) (Finset.singleton_subset_iff.mpr
        (P.mem_part (Finset.mem_univ (0 : Fin 2))))
      rcases h2 j with rfl | rfl
      · exact Finset.mem_singleton_self 0
      · exact absurd hj h1
    · refine Finset.Subset.antisymm (fun j hj ↦ ?_) (Finset.singleton_subset_iff.mpr
        (P.mem_part (Finset.mem_univ (1 : Fin 2))))
      rcases h2 j with rfl | rfl
      · have h01 : P.part 1 = P.part 0 :=
          (P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ (1 : Fin 2))) hj).symm
        have h10 : (1 : Fin 2) ∈ P.part 0 := by
          rw [← h01]
          exact P.mem_part (Finset.mem_univ (1 : Fin 2))
        exact absurd h10 h1
      · exact Finset.mem_singleton_self 1

/-- Two-point Poisson moment identity:
$\sum_{P \in \mathcal{P}(2)} \omega_P(a_0, a_1) = \omega(a_0)\omega(a_1) + \omega(a_0 a_1)$. -/
theorem poissonMomentSum_two {A : Type*} [Monoid A] (ω : A → ℂ) (a : Fin 2 → A) :
    poissonMomentSum ω a = ω (a 0) * ω (a 1) + ω (a 0 * a 1) := by
  rw [poissonMomentSum_def, finpartition_fin2_univ_eq]
  have hne : (⊥ : Finpartition (Finset.univ : Finset (Fin 2))) ≠ ⊤ := by
    intro h
    have hc := congrArg (fun P : Finpartition (Finset.univ : Finset (Fin 2)) ↦ #P.parts) h
    simp only [Finpartition.parts_bot, Finset.card_map, Finset.card_univ, Fintype.card_fin,
      Finpartition.parts_top (Finset.univ_nonempty (α := Fin 2)).ne_empty,
      Finset.card_singleton] at hc
    omega
  rw [Finset.sum_pair hne, TauCeti.partitionMoment_bot,
    TauCeti.partitionMoment_top ω a Finset.univ_nonempty, Fin.sort_univ,
    show List.finRange 2 = [0, 1] by decide]
  simp [Fin.prod_univ_two]

end PoissonMomentSum

section ContractionAndHasSum

private lemma list_prod_ofFn_sum {R : Type*} [Semiring R] {M : ℕ} :
    ∀ {n : ℕ} (F : Fin n → Fin M → R),
      (List.ofFn (fun i : Fin n ↦ ∑ j : Fin M, F i j)).prod =
        ∑ f : Fin n → Fin M, (List.ofFn (fun i : Fin n ↦ F i (f i))).prod
  | 0, _ => by
    simp
  | n + 1, F => by
    rw [List.ofFn_succ, List.prod_cons, list_prod_ofFn_sum (n := n) (fun i j ↦ F i.succ j),
      Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    let e : (Fin M × (Fin n → Fin M)) ≃ (Fin (n + 1) → Fin M) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        left_inv := fun p ↦ by
          ext
          · rfl
          · simp
        right_inv := fun f ↦ by
          ext i
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl }
    refine Fintype.sum_equiv e _ _ fun p ↦ ?_
    simp only [e, List.ofFn_succ, List.prod_cons]
    rfl

private lemma list_prod_ofFn_tprod {M : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] :
    ∀ {n : ℕ} (g : Fin n → Fin M → A),
      (List.ofFn (fun i : Fin n ↦ PiTensorProduct.tprod ℂ (g i))).prod =
        PiTensorProduct.tprod ℂ (fun m : Fin M ↦ (List.ofFn (fun i : Fin n ↦ g i m)).prod)
  | 0, _ => by
    simp [PiTensorProduct.one_def]
    rfl
  | n + 1, g => by
    rw [List.ofFn_succ, List.prod_cons, list_prod_ofFn_tprod (n := n) (fun i ↦ g i.succ),
      PiTensorProduct.tprod_mul_tprod]
    congr 1
    ext m
    simp [List.ofFn_succ]

private lemma list_prod_ofFn_ite_eq_sort_prod {A : Type*} [Monoid A] {n : ℕ}
    (s : Finset (Fin n)) (a : Fin n → A) :
    (List.ofFn (fun i : Fin n ↦ if i ∈ s then a i else 1)).prod = (s.sort.map a).prod := by
  have hsub :
      (s.sort.map fun i : Fin n ↦ if i ∈ s then a i else 1).prod =
        ((Finset.univ : Finset (Fin n)).sort.map fun i : Fin n ↦ if i ∈ s then a i else 1).prod :=
    Finset.prod_map_sort_subset (Finset.subset_univ s) (fun i : Fin n ↦ if i ∈ s then a i else 1)
      fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
  have hs : (s.sort.map fun i : Fin n ↦ if i ∈ s then a i else 1) = s.sort.map a := by
    refine List.map_congr_left fun i hi ↦ ?_
    exact ite_eq_left_iff.mpr fun h ↦ absurd ((Finset.mem_sort _).mp hi) h
  rw [← hs, hsub, Fin.sort_univ, List.ofFn_eq_map]

private lemma tensorPowerFunctional_prod_singleAlgHom {A : Type*} [Ring A] [Algebra ℂ A]
    (ω : A →ₗ[ℂ] ℂ) (M n : ℕ) (a : Fin n → A) (f : Fin n → Fin M) :
    tensorPowerFunctional ω M
        (List.ofFn (fun i : Fin n ↦
          PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Fin M ↦ A) (f i) (a i))).prod =
      ω 1 ^ (M - #(Finpartition.fiberPartition (Finset.univ : Finset (Fin n)) f).parts) *
        TauCeti.partitionMoment ω a
          (Finpartition.fiberPartition (Finset.univ : Finset (Fin n)) f) := by
  simp only [PiTensorProduct.singleAlgHom_apply]
  rw [list_prod_ofFn_tprod, tensorPowerFunctional_tprod]
  let P := Finpartition.fiberPartition (Finset.univ : Finset (Fin n)) f
  have hslot (m : Fin M) :
      ω (List.ofFn (fun i : Fin n ↦
          MonoidHom.mulSingle (fun _ : Fin M ↦ A) (f i) (a i) m)).prod =
        ω (((Finset.univ : Finset (Fin n)).filter fun i ↦ f i = m).sort.map a).prod := by
    congr 1
    rw [← list_prod_ofFn_ite_eq_sort_prod]
    congr 1
    ext i
    simp [Pi.mulSingle_apply, eq_comm]
  simp_rw [hslot]
  let im : Finset (Fin M) := (Finset.univ : Finset (Fin n)).image f
  rw [← Finset.prod_sdiff (Finset.subset_univ im)]
  have hcompl :
      (∏ m ∈ (Finset.univ : Finset (Fin M)) \ im,
          ω (((Finset.univ : Finset (Fin n)).filter fun i ↦ f i = m).sort.map a).prod) =
        ω 1 ^ (M - #P.parts) := by
    have heach : ∀ m ∈ (Finset.univ : Finset (Fin M)) \ im,
        ω (((Finset.univ : Finset (Fin n)).filter fun i ↦ f i = m).sort.map a).prod = ω 1 := by
      intro m hm
      have hm_not : m ∉ im := (Finset.mem_sdiff.mp hm).2
      have hempty : ((Finset.univ : Finset (Fin n)).filter fun i ↦ f i = m) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hfi
        exact hm_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hfi⟩)
      rw [hempty, Finset.sort_empty, List.map_nil, List.prod_nil]
    rw [Finset.prod_congr rfl heach, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ im), Finset.card_univ, Fintype.card_fin,
      Finpartition.card_parts_fiberPartition]
  have him :
      (∏ m ∈ im,
          ω (((Finset.univ : Finset (Fin n)).filter fun i ↦ f i = m).sort.map a).prod) =
        TauCeti.partitionMoment ω a P := by
    rw [TauCeti.partitionMoment_def]
    dsimp only [P]
    rw [Finpartition.parts_fiberPartition]
    have hprod :
        (∏ B ∈ im.image (fun b : Fin M ↦ {x ∈ (Finset.univ : Finset (Fin n)) | f x = b}),
            ω ((B.sort.map a).prod)) =
          ∏ m ∈ im, ω (((Finset.univ : Finset (Fin n)).filter fun i ↦ f i =
            m).sort.map a).prod := by
      rw [Finset.prod_image]
      intro b₁ hb₁ b₂ hb₂ hEq
      dsimp only at hEq
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb₁
      have hi : i ∈ ({x ∈ (Finset.univ : Finset (Fin n)) | f x = b₂} : Finset (Fin n)) := by
        rw [← hEq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      exact (Finset.mem_filter.mp hi).2
    exact hprod.symm
  rw [hcompl, him]

/-- **Symmetric-tensor contraction identity**: the product expectation of $\lambda_M(a_i)$ under
$\omega^{\otimes M}$ decomposes over all set partitions $P \in \mathcal{P}(n)$ with
falling-factorial
weights $M^{\underline{|P|}} \omega(1)^{M - |P|}$. -/
theorem tensorPowerFunctional_prod_lambdaTensor {A : Type*} [Ring A] [Algebra ℂ A]
    (ω : A →ₗ[ℂ] ℂ) (M n : ℕ) (a : Fin n → A) :
    tensorPowerFunctional ω M (List.ofFn (fun i : Fin n ↦ lambdaTensor M (a i))).prod =
      ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        (M.descFactorial #P.parts : ℂ) * ω 1 ^ (M - #P.parts) *
          TauCeti.partitionMoment ω a P := by
  simp_rw [lambdaTensor_apply]
  rw [list_prod_ofFn_sum, map_sum]
  simp_rw [tensorPowerFunctional_prod_singleAlgHom]
  let e : (Fin n → (Finset.univ : Finset (Fin M))) ≃ (Fin n → Fin M) :=
    Equiv.piCongrRight fun _ ↦ Equiv.subtypeUnivEquiv Finset.mem_univ
  have heq :
      (∑ f : Fin n → Fin M,
          ω 1 ^ (M - #(Finpartition.fiberPartition Finset.univ f).parts) *
            TauCeti.partitionMoment ω a (Finpartition.fiberPartition Finset.univ f)) =
        ∑ f : Fin n → (Finset.univ : Finset (Fin M)),
          ω 1 ^ (M - #(Finpartition.fiberPartition Finset.univ fun i ↦ (f i : Fin M)).parts) *
            TauCeti.partitionMoment ω a
              (Finpartition.fiberPartition Finset.univ fun i ↦ (f i : Fin M)) := by
    refine (Fintype.sum_equiv e _ _ fun f ↦ ?_).symm
    rfl
  rw [heq]
  have hsum := Finpartition.sum_fiberPartition_smul (t := (Finset.univ : Finset (Fin M)))
    (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
      ω 1 ^ (M - #P.parts) * TauCeti.partitionMoment ω a P)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  simpa only [mul_assoc] using hsum

private lemma complex_hasSum_exp_neg_mul_descFactorial_div_factorial (z : ℂ) (k : ℕ) :
    HasSum (fun M : ℕ ↦
        Complex.exp (-z) / (M.factorial : ℂ) * (M.descFactorial k : ℂ) * z ^ (M - k)) 1 := by
  rw [← hasSum_nat_add_iff' k]
  have hhead : ∑ i ∈ Finset.range k,
      Complex.exp (-z) / (i.factorial : ℂ) * (i.descFactorial k : ℂ) * z ^ (i - k) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, mul_zero, zero_mul]
  rw [hhead, sub_zero]
  have hexp : HasSum (fun m : ℕ ↦ z ^ m / (m.factorial : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    refine (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).congr_fun fun m ↦ ?_
    rw [smul_eq_mul, inv_mul_eq_div]
  have hbase := hexp.mul_left (Complex.exp (-z))
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero] at hbase
  refine hbase.congr_fun fun m ↦ ?_
  have hkm : k ≤ m + k := Nat.le_add_left k m
  have hdesc : (m + k).descFactorial k * m.factorial = (m + k).factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm k.factorial]
    have hch := Nat.choose_mul_factorial_mul_factorial hkm
    rw [Nat.add_sub_cancel_right] at hch
    simpa [mul_assoc] using hch
  have hmkf : ((m + k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + k))
  have hdescC : ((m + k).descFactorial k : ℂ) * (m.factorial : ℂ) = ((m + k).factorial : ℂ) := by
    exact_mod_cast hdesc
  rw [Nat.add_sub_cancel_right, ← hdescC]
  have hmfc : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hdesc_ne : ((m + k).descFactorial k : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdescC
    exact hmkf hdescC.symm
  field_simp [hmfc, hdesc_ne]

/-- **Exponential Fock-Poisson moment series**:
$\sum_{M=0}^{\infty} \frac{e^{-\omega(1)}}{M!} \omega^{\otimes
M}(\lambda_M(a_1)\cdots\lambda_M(a_n))
= \sum_{P \in \mathcal{P}(n)} \omega_P(a_1, \dots, a_n)$. -/
theorem hasSum_poisson_tensorPowerFunctional_prod_lambdaTensor {A : Type*} [Ring A] [Algebra ℂ A]
    (ω : A →ₗ[ℂ] ℂ) (n : ℕ) (a : Fin n → A) :
    HasSum
      (fun M : ℕ ↦ Complex.exp (-(ω 1)) / (M.factorial : ℂ) *
        tensorPowerFunctional ω M (List.ofFn (fun i : Fin n ↦ lambdaTensor M (a i))).prod)
      (poissonMomentSum ω a) := by
  rw [poissonMomentSum_def]
  have hsum := hasSum_sum (s :=
    (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))))
    fun P _ ↦
      (complex_hasSum_exp_neg_mul_descFactorial_div_factorial (ω 1) #P.parts).mul_right
        (TauCeti.partitionMoment ω a P)
  simp only [one_mul] at hsum
  refine hsum.congr_fun fun M ↦ ?_
  rw [tensorPowerFunctional_prod_lambdaTensor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  ring

end ContractionAndHasSum

/-! ### 3. Bernoulli Approximation Limit -/

section BernoulliApproximation

private lemma tendsto_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) (g : ι → ℂ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun M ↦ ∑ i ∈ s, f i M) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Finite-$M$ Bernoulli approximation to the algebraic Poisson moment sum with intensity `μ : ℂ`:
$\sum_{P \in \mathcal{P}(n)} M^{\underline{|P|}} (\mu / M)^{|P|} \tau_P(a_1, \dots, a_n)$. -/
@[expose]
def bernoulliPoissonMomentApprox {A : Type*} [Monoid A] (τ : A → ℂ) (μ : ℂ) (M : ℕ)
    {n : ℕ} (a : Fin n → A) : ℂ :=
  ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
    (M.descFactorial #P.parts : ℂ) * (μ / (M : ℂ)) ^ #P.parts * TauCeti.partitionMoment τ a P

/-- Definitional unfolding of `bernoulliPoissonMomentApprox`. -/
theorem bernoulliPoissonMomentApprox_def {A : Type*} [Monoid A] (τ : A → ℂ) (μ : ℂ) (M : ℕ)
    {n : ℕ} (a : Fin n → A) :
    bernoulliPoissonMomentApprox τ μ M a =
      ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        (M.descFactorial #P.parts : ℂ) * (μ / (M : ℂ)) ^ #P.parts *
          TauCeti.partitionMoment τ a P :=
  rfl

/-- As $M \to \infty$, the Bernoulli approximation with intensity $\mu$ converges to
$\sum_{P \in \mathcal{P}(n)} \mu^{|P|} \tau_P(a_1, \dots, a_n)$. -/
theorem tendsto_bernoulliPoissonMomentApprox {A : Type*} [Monoid A] (τ : A → ℂ) (μ : ℂ)
    {n : ℕ} (a : Fin n → A) :
    Tendsto (fun M : ℕ ↦ bernoulliPoissonMomentApprox τ μ M a) atTop
      (𝓝 (∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        μ ^ #P.parts * TauCeti.partitionMoment τ a P)) := by
  simp_rw [bernoulliPoissonMomentApprox_def]
  refine tendsto_finset_sum_complex Finset.univ _ _ fun P _ ↦ ?_
  have hreal : Tendsto (fun M : ℕ ↦ ((M.descFactorial #P.parts : ℝ) / (M : ℝ) ^ #P.parts))
      atTop (𝓝 1) := Nat.tendsto_descFactorial_div_pow #P.parts
  have hcpx : Tendsto (fun M : ℕ ↦ (((M.descFactorial #P.parts : ℝ) / (M : ℝ) ^ #P.parts : ℝ) : ℂ))
      atTop (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).comp hreal
  have hlim : Tendsto (fun M : ℕ ↦
      (((M.descFactorial #P.parts : ℝ) / (M : ℝ) ^ #P.parts : ℝ) : ℂ) *
        (μ ^ #P.parts * TauCeti.partitionMoment τ a P))
      atTop (𝓝 (1 * (μ ^ #P.parts * TauCeti.partitionMoment τ a P))) :=
    hcpx.mul tendsto_const_nhds
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  rw [div_pow]
  field_simp [hMne]

/-- At intensity $\mu = 1$, the Bernoulli approximation converges to `poissonMomentSum τ a`. -/
theorem tendsto_bernoulliPoissonMomentApprox_one {A : Type*} [Monoid A] (τ : A → ℂ)
    {n : ℕ} (a : Fin n → A) :
    Tendsto (fun M : ℕ ↦ bernoulliPoissonMomentApprox τ 1 M a) atTop
      (𝓝 (poissonMomentSum τ a)) := by
  rw [poissonMomentSum_def]
  simpa only [one_pow, one_mul] using tendsto_bernoulliPoissonMomentApprox τ 1 a

end BernoulliApproximation

/-! ### 4. Abstract Algebraic Poisson Probability Space and Moment Growth -/

section AlgebraicPoissonSpace

/-- The algebraic Poisson linear functional on `TauCeti.StarPolynomial ℂ A` induced by a linear
functional `ω : A →ₗ[ℂ] ℂ`, mapping each generator word $w_1 \cdots w_n$ to
`poissonMomentSum ω (fun i ↦ withStar id w_i)`. -/
def poissonWordLinearMap {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] (ω : A →ₗ[ℂ] ℂ) :
    TauCeti.StarPolynomial ℂ A →ₗ[ℂ] ℂ :=
  ((FreeAlgebra.basisFreeMonoid ℂ (A × Bool)).constr ℂ fun w : FreeMonoid (A × Bool) ↦
      poissonMomentSum ω (fun i : Fin w.toList.length ↦
        TauCeti.StarPolynomial.withStar id w.toList[i])).comp
    (TauCeti.StarPolynomial.toFreeAlgebra ℂ A).toLinearMap

/-- Definitional unfolding of `poissonWordLinearMap` in terms of the monoid-algebra expansion. -/
theorem poissonWordLinearMap_def {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    (ω : A →ₗ[ℂ] ℂ) (p : TauCeti.StarPolynomial ℂ A) :
    poissonWordLinearMap ω p =
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid
        (TauCeti.StarPolynomial.toFreeAlgebra ℂ A p)).coeff.sum fun w c ↦
          c * poissonMomentSum ω (fun i : Fin w.toList.length ↦
            TauCeti.StarPolynomial.withStar id w.toList[i]) := by
  rw [poissonWordLinearMap, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    Module.Basis.constr_apply]
  have hrepr :
      (FreeAlgebra.basisFreeMonoid ℂ (A × Bool)).repr
          (TauCeti.StarPolynomial.toFreeAlgebra ℂ A p) =
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid
          (TauCeti.StarPolynomial.toFreeAlgebra ℂ A p)).coeff := by
    simp [FreeAlgebra.basisFreeMonoid]
  rw [hrepr]
  simp only [smul_eq_mul]

private lemma toFreeAlgebra_list_prod_withStar {A : Type*}
    (w : List (A × Bool)) :
    TauCeti.StarPolynomial.toFreeAlgebra ℂ A
        (w.map (TauCeti.StarPolynomial.withStar (TauCeti.StarPolynomial.X (R := ℂ)))).prod =
      FreeAlgebra.basisFreeMonoid ℂ (A × Bool) (FreeMonoid.ofList w) := by
  rw [TauCeti.basisFreeMonoid_apply, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ ↦ ?_
  obtain ⟨a, _ | _⟩ := x <;> simp

/-- Evaluation of `poissonWordLinearMap` on any word in the generators $X_a$ and $X_a^*$. -/
theorem poissonWordLinearMap_list_prod_withStar {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    (ω : A →ₗ[ℂ] ℂ) (w : List (A × Bool)) :
    poissonWordLinearMap ω
        (w.map (TauCeti.StarPolynomial.withStar (TauCeti.StarPolynomial.X (R := ℂ)))).prod =
      poissonMomentSum ω (fun i : Fin w.length ↦ TauCeti.StarPolynomial.withStar id w[i]) := by
  simp only [poissonWordLinearMap, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    toFreeAlgebra_list_prod_withStar, Module.Basis.constr_basis]

/-- Value of `poissonWordLinearMap` at the unit `1`. -/
@[simp, grind =]
theorem poissonWordLinearMap_one {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    (ω : A →ₗ[ℂ] ℂ) :
    poissonWordLinearMap ω 1 = 1 := by
  simpa using poissonWordLinearMap_list_prod_withStar ω []

/-- Value of `poissonWordLinearMap` on a generator `X a`. -/
@[simp, grind =]
theorem poissonWordLinearMap_X {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    (ω : A →ₗ[ℂ] ℂ) (a : A) :
    poissonWordLinearMap ω (TauCeti.StarPolynomial.X a) = ω a := by
  have h := poissonWordLinearMap_list_prod_withStar ω [(a, false)]
  simpa using h

/-- Value of `poissonWordLinearMap` on an adjoint generator `star (X a)`. -/
@[simp, grind =]
theorem poissonWordLinearMap_star_X {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    (ω : A →ₗ[ℂ] ℂ) (a : A) :
    poissonWordLinearMap ω (star (TauCeti.StarPolynomial.X a)) = ω (star a) := by
  have h := poissonWordLinearMap_list_prod_withStar ω [(a, true)]
  simpa using h

private lemma poissonMomentSum_congr_cast {A : Type*} [Monoid A] (ω : A → ℂ) {m n : ℕ}
    (h : m = n) (b : Fin m → A) (a : Fin n → A) (hba : ∀ i : Fin m, b i = a (Fin.cast h i)) :
    poissonMomentSum ω b = poissonMomentSum ω a := by
  subst h
  congr 1
  ext i
  exact hba i

/-- Value of `poissonWordLinearMap` on a word of generators `X (a i)`. -/
theorem poissonWordLinearMap_list_prod_X {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    (ω : A →ₗ[ℂ] ℂ) {n : ℕ} (a : Fin n → A) :
    poissonWordLinearMap ω
        (List.ofFn (fun i : Fin n ↦ TauCeti.StarPolynomial.X (R := ℂ) (a i))).prod =
      poissonMomentSum ω a := by
  let w : List (A × Bool) := List.ofFn fun i : Fin n ↦ (a i, false)
  have hmap :
      (w.map (TauCeti.StarPolynomial.withStar (TauCeti.StarPolynomial.X (R := ℂ)))).prod =
        (List.ofFn (fun i : Fin n ↦ TauCeti.StarPolynomial.X (R := ℂ) (a i))).prod := by
    simp [w, List.map_ofFn, Function.comp_def]
  have hw := poissonWordLinearMap_list_prod_withStar ω w
  rw [hmap] at hw
  rw [hw]
  refine poissonMomentSum_congr_cast ω List.length_ofFn _ a fun i ↦ ?_
  simp [w]
  rfl

/-- Two-point evaluation of `poissonWordLinearMap`:
$\varphi(X_a X_b) = \omega(a)\omega(b) + \omega(ab)$. -/
theorem poissonWordLinearMap_X_mul_X {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    (ω : A →ₗ[ℂ] ℂ) (a b : A) :
    poissonWordLinearMap ω (TauCeti.StarPolynomial.X a * TauCeti.StarPolynomial.X b) =
      ω a * ω b + ω (a * b) := by
  have hprod :
      TauCeti.StarPolynomial.X (R := ℂ) a * TauCeti.StarPolynomial.X (R := ℂ) b =
        (List.ofFn (fun i : Fin 2 ↦ TauCeti.StarPolynomial.X (R := ℂ) (![a, b] i))).prod := by
    simp [List.ofFn_succ]
  rw [hprod, poissonWordLinearMap_list_prod_X, poissonMomentSum_two]
  simp

private def evalLambda {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] (M : ℕ) :
    TauCeti.StarPolynomial ℂ A →ₐ[ℂ] TensorPower ℂ M A :=
  (FreeAlgebra.lift ℂ fun x : A × Bool ↦ lambdaTensor M (TauCeti.StarPolynomial.withStar id x)).comp
    (TauCeti.StarPolynomial.toFreeAlgebra ℂ A :
      TauCeti.StarPolynomial ℂ A →ₐ[ℂ] FreeAlgebra ℂ (A × Bool))

private lemma evalLambda_X {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] (M : ℕ) (a : A) :
    evalLambda M (TauCeti.StarPolynomial.X a) = lambdaTensor M a := by
  simp [evalLambda]

private lemma evalLambda_star_X {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] (M : ℕ) (a : A) :
    evalLambda M (star (TauCeti.StarPolynomial.X a)) = lambdaTensor M (star a) := by
  simp [evalLambda]

private lemma evalLambda_star {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (M : ℕ) (p : TauCeti.StarPolynomial ℂ A) :
    evalLambda M (star p) = tensorPowerStar M (evalLambda M p) := by
  induction p using TauCeti.StarPolynomial.induction with
  | algebraMap r =>
    have hstar : star (algebraMap ℂ (TauCeti.StarPolynomial ℂ A) r) =
        algebraMap ℂ (TauCeti.StarPolynomial ℂ A) (star r) := by
      rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one]
    rw [hstar, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, map_smulₛₗ, starRingEnd_apply, tensorPowerStar_one]
  | X a =>
    rw [evalLambda_star_X, evalLambda_X, lambdaTensor_star]
  | star_X a =>
    rw [star_star, evalLambda_X, evalLambda_star_X, lambdaTensor_star, tensorPowerStar_involutive]
  | mul p q hp hq =>
    rw [star_mul, map_mul, map_mul, hp, hq, tensorPowerStar_mul]
  | add p q hp hq =>
    rw [star_add, map_add, map_add, hp, hq, map_add]

/-- **Fock-Poisson representation of `poissonWordLinearMap`**: for every `p : StarPolynomial ℂ A`,
`poissonWordLinearMap ω p` is the sum of the Poisson-weighted tensor-power expectations along
`lambdaTensor M`. -/
theorem poissonWordLinearMap_hasSum_tensorPowerFunctional {A : Type*} [Ring A] [Algebra ℂ A]
    [StarRing A] (ω : A →ₗ[ℂ] ℂ) (p : TauCeti.StarPolynomial ℂ A) :
    HasSum
      (fun M : ℕ ↦ Complex.exp (-(ω 1)) / (M.factorial : ℂ) *
        tensorPowerFunctional ω M
          (FreeAlgebra.lift ℂ (fun x : A × Bool ↦
            lambdaTensor M (TauCeti.StarPolynomial.withStar id x))
            (TauCeti.StarPolynomial.toFreeAlgebra ℂ A p)))
      (poissonWordLinearMap ω p) := by
  let S : Submodule ℂ (TauCeti.StarPolynomial ℂ A) :=
    { carrier := {q | HasSum
        (fun M : ℕ ↦ Complex.exp (-(ω 1)) / (M.factorial : ℂ) *
          tensorPowerFunctional ω M (evalLambda M q))
        (poissonWordLinearMap ω q)}
      zero_mem' := by
        simp
      add_mem' := fun {q₁ q₂} hq₁ hq₂ ↦ by
        change HasSum _ _
        simp only [map_add, mul_add]
        exact hq₁.add hq₂
      smul_mem' := fun c {q} hq ↦ by
        change HasSum _ _
        rw [map_smul, smul_eq_mul]
        refine (hq.mul_left c).congr_fun fun M ↦ ?_
        simp only [map_smul, smul_eq_mul]
        ring }
  have htop : S = ⊤ := by
    rw [eq_top_iff, ← TauCeti.StarPolynomial.span_range_list_prod_withStar]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩
    change HasSum
      (fun M : ℕ ↦ Complex.exp (-(ω 1)) / (M.factorial : ℂ) *
        tensorPowerFunctional ω M
          (evalLambda M (w.map (TauCeti.StarPolynomial.withStar
            (TauCeti.StarPolynomial.X (R := ℂ)))).prod))
      (poissonWordLinearMap ω
        (w.map (TauCeti.StarPolynomial.withStar (TauCeti.StarPolynomial.X (R := ℂ)))).prod)
    rw [poissonWordLinearMap_list_prod_withStar]
    have hword (M : ℕ) :
        evalLambda M
            (w.map (TauCeti.StarPolynomial.withStar (TauCeti.StarPolynomial.X (R := ℂ)))).prod =
          (List.ofFn (fun i : Fin w.length ↦
            lambdaTensor M (TauCeti.StarPolynomial.withStar id w[i]))).prod := by
      rw [map_list_prod, List.map_map]
      congr 1
      refine List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
      have hiw : i < w.length := by simpa using hi₂
      simp only [List.getElem_map, Function.comp_apply, List.getElem_ofFn]
      rcases hw_i : w[i] with ⟨a, _ | _⟩
      · simp [evalLambda_X]
      · simp [evalLambda_star_X]
    simp_rw [hword]
    exact hasSum_poisson_tensorPowerFunctional_prod_lambdaTensor ω w.length
      (fun i : Fin w.length ↦ TauCeti.StarPolynomial.withStar id w[i])
  have hpS : p ∈ S := htop ▸ Submodule.mem_top
  exact hpS

/-- Positivity of `poissonWordLinearMap ω.toLinearMap` on algebraic squares `star p * p` for any
`ω : TauCeti.StarPositiveFunctional A`. -/
theorem poissonWordLinearMap_star_mul_self_nonneg {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] (ω : TauCeti.StarPositiveFunctional A) (p : TauCeti.StarPolynomial ℂ A) :
    0 ≤ poissonWordLinearMap ω.toLinearMap (star p * p) := by
  have hsum :
      HasSum
        (fun M : ℕ ↦ Complex.exp (-(ω.toLinearMap 1)) / (M.factorial : ℂ) *
          tensorPowerFunctional ω.toLinearMap M (evalLambda M (star p * p)))
        (poissonWordLinearMap ω.toLinearMap (star p * p)) :=
    poissonWordLinearMap_hasSum_tensorPowerFunctional ω.toLinearMap (star p * p)
  have h1_nonneg : (0 : ℂ) ≤ ω 1 := by
    have hsq := ω.square_nonneg 1
    simpa using hsq
  obtain ⟨h1_re, h1_im⟩ := Complex.nonneg_iff.mp h1_nonneg
  have hexp_nonneg : (0 : ℂ) ≤ Complex.exp (-(ω.toLinearMap 1)) := by
    have hneg : -(ω.toLinearMap 1) = ((- (ω 1).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [h1_im]
    rw [hneg, ← Complex.ofReal_exp]
    exact Complex.zero_le_real.mpr (Real.exp_pos _).le
  have hterm_nonneg (M : ℕ) :
      0 ≤ Complex.exp (-(ω.toLinearMap 1)) / (M.factorial : ℂ) *
        tensorPowerFunctional ω.toLinearMap M (evalLambda M (star p * p)) := by
    have hfact : (0 : ℂ) ≤ (M.factorial : ℂ) :=
      Complex.zero_le_real.mpr (Nat.cast_nonneg _)
    have hpos : 0 ≤ tensorPowerFunctional ω.toLinearMap M (evalLambda M (star p * p)) := by
      rw [map_mul, evalLambda_star]
      exact tensorPowerFunctional_star_mul_self_nonneg ω M (evalLambda M p)
    exact mul_nonneg (div_nonneg hexp_nonneg hfact) hpos
  have hre : HasSum (fun M : ℕ ↦ (Complex.exp (-(ω.toLinearMap 1)) / (M.factorial : ℂ) *
      tensorPowerFunctional ω.toLinearMap M (evalLambda M (star p * p))).re)
      (poissonWordLinearMap ω.toLinearMap (star p * p)).re :=
    Complex.reCLM.hasSum hsum
  have him : HasSum (fun M : ℕ ↦ (Complex.exp (-(ω.toLinearMap 1)) / (M.factorial : ℂ) *
      tensorPowerFunctional ω.toLinearMap M (evalLambda M (star p * p))).im)
      (poissonWordLinearMap ω.toLinearMap (star p * p)).im :=
    Complex.imCLM.hasSum hsum
  have hre_nonneg : 0 ≤ (poissonWordLinearMap ω.toLinearMap (star p * p)).re :=
    hre.nonneg fun M ↦ (Complex.nonneg_iff.mp (hterm_nonneg M)).1
  have him_zero : (poissonWordLinearMap ω.toLinearMap (star p * p)).im = 0 := by
    have hz : HasSum (fun _ : ℕ ↦ (0 : ℝ)) 0 := hasSum_zero
    have heq : (fun M : ℕ ↦ (Complex.exp (-(ω.toLinearMap 1)) / (M.factorial : ℂ) *
        tensorPowerFunctional ω.toLinearMap M (evalLambda M (star p * p))).im) = fun _ ↦ 0 := by
      ext M
      exact (Complex.nonneg_iff.mp (hterm_nonneg M)).2.symm
    rw [heq] at him
    exact him.unique hz
  exact Complex.nonneg_iff.mpr ⟨hre_nonneg, him_zero.symm⟩

/-- The algebraic Poisson $*$-probability space over `TauCeti.StarPolynomial ℂ A` induced by any
`ω : TauCeti.StarPositiveFunctional A`. -/
def poissonStarProbabilitySpace {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (ω : TauCeti.StarPositiveFunctional A) :
    StarProbabilitySpace (TauCeti.StarPolynomial ℂ A) where
  toLinearMap := poissonWordLinearMap ω.toLinearMap
  map_one' := poissonWordLinearMap_one ω.toLinearMap
  square_nonneg' p := poissonWordLinearMap_star_mul_self_nonneg ω p

/-- Definitional unfolding of `poissonStarProbabilitySpace`. -/
theorem poissonStarProbabilitySpace_def {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] (ω : TauCeti.StarPositiveFunctional A) :
    (poissonStarProbabilitySpace ω).toLinearMap = poissonWordLinearMap ω.toLinearMap := by
  rfl

/-- Pointwise evaluation of `poissonStarProbabilitySpace`. -/
@[simp, grind =]
theorem poissonStarProbabilitySpace_apply {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] (ω : TauCeti.StarPositiveFunctional A) (p : TauCeti.StarPolynomial ℂ A) :
    poissonStarProbabilitySpace ω p = poissonWordLinearMap ω.toLinearMap p := by
  rfl

/-- Connected two-point covariance identity in `poissonStarProbabilitySpace`:
$\varphi(X_a X_b) - \varphi(X_a)\varphi(X_b) = \omega(ab)$. -/
theorem poissonStarProbabilitySpace_connectedTwoPoint {A : Type*} [Ring A] [Algebra ℂ A]
    [StarRing A] [StarModule ℂ A] (ω : TauCeti.StarPositiveFunctional A) (a b : A) :
    poissonStarProbabilitySpace ω (TauCeti.StarPolynomial.X a * TauCeti.StarPolynomial.X b) -
        poissonStarProbabilitySpace ω (TauCeti.StarPolynomial.X a) *
          poissonStarProbabilitySpace ω (TauCeti.StarPolynomial.X b) =
      ω (a * b) := by
  simp only [poissonStarProbabilitySpace_apply, poissonWordLinearMap_X_mul_X,
    poissonWordLinearMap_X, TauCeti.StarPositiveFunctional.toLinearMap_apply]
  ring

private lemma norm_apply_sort_map_le_prod_tripleNorm {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (ω : StarProbabilitySpace A) {n : ℕ} (B : Finset (Fin n)) (a : Fin n → A) :
    ‖ω ((B.sort.map a).prod)‖ ≤ ∏ i ∈ B, tripleNorm ω.toStarPositiveFunctional (a i) := by
  cases hcard : #B with
  | zero =>
    rw [Finset.card_eq_zero.mp hcard]
    simp [ω.map_one]
  | succ k =>
    cases k with
    | zero =>
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
      simp only [Finset.sort_singleton, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, Finset.prod_singleton]
      have hsq : ‖ω (a i)‖ ^ 2 ≤ tripleNorm ω.toStarPositiveFunctional (a i) ^ 2 := by
        have h1 := ω.norm_apply_sq_le (a i)
        have h2 : (ω (star (a i) * a i)).re =
            omegaL2Seminorm ω.toStarPositiveFunctional (a i) ^ 2 := by
          rw [omegaL2Seminorm_sq]
          simp
        have h3 := omegaL2Seminorm_le_tripleNorm ω.toStarPositiveFunctional (a i)
        have hsq3 : omegaL2Seminorm ω.toStarPositiveFunctional (a i) ^ 2 ≤
            tripleNorm ω.toStarPositiveFunctional (a i) ^ 2 :=
          pow_le_pow_left₀ (omegaL2Seminorm_nonneg _ _) h3 2
        exact h1.trans (h2 ▸ hsq3)
      exact le_of_sq_le_sq hsq (tripleNorm_nonneg _ _)
    | succ m =>
      let e : Fin (m + 2) ↪o Fin n := B.orderEmbOfFin hcard
      have hsort : B.sort = List.ofFn e := by
        refine List.SortedLT.eq_of_mem_iff (Finset.sortedLT_sort B) ?_ fun x ↦ ?_
        · rw [List.sortedLT_iff_pairwise, List.pairwise_ofFn]
          exact fun i j hij ↦ e.strictMono hij
        · rw [Finset.mem_sort, List.mem_ofFn]
          constructor
          · intro hx
            have hx' : x ∈ (B : Set (Fin n)) := hx
            rw [← Finset.range_orderEmbOfFin B hcard] at hx'
            exact hx'
          · rintro ⟨k, rfl⟩
            exact Finset.orderEmbOfFin_mem B hcard k
      rw [hsort, List.map_ofFn]
      have hcs := norm_map_word_le_prod_tripleNorm_of_cstar ω (fun k ↦ a (e k))
      have hprod :
          (∏ k : Fin (m + 2), tripleNorm ω.toStarPositiveFunctional (a (e k))) =
            ∏ i ∈ B, tripleNorm ω.toStarPositiveFunctional (a i) := by
        refine Finset.prod_bij (fun k _ ↦ e k) (fun k _ ↦ Finset.orderEmbOfFin_mem B hcard k)
          (fun _ _ _ _ h ↦ e.injective h) ?_ (fun _ _ ↦ rfl)
        intro i hi
        have hi' : i ∈ (B : Set (Fin n)) := hi
        rw [← Finset.range_orderEmbOfFin B hcard] at hi'
        obtain ⟨k, hk⟩ := hi'
        exact ⟨k, Finset.mem_univ k, hk⟩
      exact hcs.trans_eq hprod

private lemma norm_partitionMoment_le_prod_tripleNorm {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (ω : StarProbabilitySpace A) {n : ℕ}
    (a : Fin n → A) (P : Finpartition (Finset.univ : Finset (Fin n))) :
    ‖TauCeti.partitionMoment (⇑ω) a P‖ ≤
      ∏ i : Fin n, tripleNorm ω.toStarPositiveFunctional (a i) := by
  rw [TauCeti.partitionMoment_def, norm_prod]
  have h1 :
      (∏ B ∈ P.parts, ‖ω ((B.sort.map a).prod)‖) ≤
        ∏ B ∈ P.parts, ∏ i ∈ B, tripleNorm ω.toStarPositiveFunctional (a i) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun B _ ↦
      norm_apply_sort_map_le_prod_tripleNorm ω B a
  have h2 :
      (∏ B ∈ P.parts, ∏ i ∈ B, tripleNorm ω.toStarPositiveFunctional (a i)) =
        ∏ i ∈ P.parts.biUnion id, tripleNorm ω.toStarPositiveFunctional (a i) :=
    (Finset.prod_biUnion P.supIndep.pairwiseDisjoint).symm
  have h3 : P.parts.biUnion id = Finset.univ := by
    rw [← Finset.sup_eq_biUnion, P.sup_parts]
  rw [h3] at h2
  exact h1.trans_eq h2

/-- **$C^*$-algebra Bell-number bound for `poissonMomentSum`**:
$\|\sum_{P \in \mathcal{P}(n)} \omega_P(a_1, \dots, a_n)\| \le B_n \prod_{i=0}^{n-1} |||a_i|||$. -/
theorem norm_poissonMomentSum_le_prod_tripleNorm {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (ω : StarProbabilitySpace A) {n : ℕ} (a : Fin n → A) :
    ‖poissonMomentSum ω a‖ ≤
      (n.bell : ℝ) * ∏ i : Fin n, tripleNorm ω.toStarPositiveFunctional (a i) := by
  rw [poissonMomentSum_def]
  have hbell : Fintype.card (Finpartition (Finset.univ : Finset (Fin n))) = n.bell := by
    have h1 := Combinatorics.touchardBellPoly_eq_sum_finpartition
      (s := (Finset.univ : Finset (Fin n))) (R := ℕ) 1
    simp only [Finset.card_univ, Fintype.card_fin, one_pow, Finset.sum_const, smul_eq_mul,
      mul_one, Combinatorics.touchardBellPoly_one] at h1
    exact h1.symm
  calc
    ‖∑ P : Finpartition (Finset.univ : Finset (Fin n)), TauCeti.partitionMoment (⇑ω) a P‖ ≤
        ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
          ‖TauCeti.partitionMoment (⇑ω) a P‖ := norm_sum_le _ _
    _ ≤ ∑ _P : Finpartition (Finset.univ : Finset (Fin n)),
          ∏ i : Fin n, tripleNorm ω.toStarPositiveFunctional (a i) :=
      Finset.sum_le_sum fun P _ ↦ norm_partitionMoment_le_prod_tripleNorm ω a P
    _ = (n.bell : ℝ) * ∏ i : Fin n, tripleNorm ω.toStarPositiveFunctional (a i) := by
      rw [Finset.sum_const, Finset.card_univ, hbell, nsmul_eq_mul]

/-- A unital $C^*$-algebra state `ω : StarProbabilitySpace A` induces an algebraic Poisson
$*$-probability space satisfying `HasMomentGrowth` on the $*$-generators `(X a, X a^*)` with
triple-norm weight `tripleNorm ω.toStarPositiveFunctional x.1 + 1`. -/
theorem hasMomentGrowth_poissonStarProbabilitySpace_of_cstar {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (ω : StarProbabilitySpace A) :
    HasMomentGrowth (poissonStarProbabilitySpace ω.toStarPositiveFunctional).toLinearMap
      (TauCeti.StarPolynomial.withStar (TauCeti.StarPolynomial.X (R := ℂ)))
      (fun x : A × Bool ↦ tripleNorm ω.toStarPositiveFunctional x.1 + 1) := by
  rw [hasMomentGrowth_iff]
  refine ⟨fun x ↦ add_pos_of_nonneg_of_pos (tripleNorm_nonneg _ _) zero_lt_one, 1, zero_lt_one,
    fun n w ↦ ?_⟩
  rw [one_mul, poissonStarProbabilitySpace_def]
  have hword :
      (List.ofFn (fun k : Fin n ↦
          TauCeti.StarPolynomial.withStar (TauCeti.StarPolynomial.X (R := ℂ)) (w k))).prod =
        ((List.ofFn w).map
          (TauCeti.StarPolynomial.withStar (TauCeti.StarPolynomial.X (R := ℂ)))).prod := by
    rw [List.map_ofFn]
    rfl
  rw [hword, poissonWordLinearMap_list_prod_withStar]
  let a : Fin n → A := fun k ↦ TauCeti.StarPolynomial.withStar id (w k)
  have hcongr :
      poissonMomentSum ω.toStarPositiveFunctional.toLinearMap
          (fun i : Fin (List.ofFn w).length ↦
            TauCeti.StarPolynomial.withStar id (List.ofFn w)[i]) =
        poissonMomentSum ω a := by
    rw [StarProbabilitySpace.toLinearMap_toStarPositiveFunctional]
    refine poissonMomentSum_congr_cast ω (List.length_ofFn) _ a fun i ↦ ?_
    simp [a]
    rfl
  rw [hcongr]
  have hnorm := norm_poissonMomentSum_le_prod_tripleNorm ω a
  have hbell : (n.bell : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.bell_le_pow n
  have hprod_le :
      (∏ k : Fin n, tripleNorm ω.toStarPositiveFunctional (a k)) ≤
        ∏ k : Fin n, (tripleNorm ω.toStarPositiveFunctional (w k).1 + 1) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ tripleNorm_nonneg _ _) fun k _ ↦ ?_
    have htriple : tripleNorm ω.toStarPositiveFunctional (a k) =
        tripleNorm ω.toStarPositiveFunctional (w k).1 := by
      rcases hw : w k with ⟨x, _ | _⟩
      · simp [a, hw]
      · simpa [a, hw] using tripleNorm_star_eq ω.toStarPositiveFunctional x
    rw [htriple]
    linarith
  have hprod_nonneg : 0 ≤ ∏ k : Fin n, tripleNorm ω.toStarPositiveFunctional (a k) :=
    Finset.prod_nonneg fun _ _ ↦ tripleNorm_nonneg _ _
  calc
    ‖poissonMomentSum ω a‖ ≤
        (n.bell : ℝ) * ∏ k : Fin n, tripleNorm ω.toStarPositiveFunctional (a k) := hnorm
    _ ≤ (n : ℝ) ^ n * ∏ k : Fin n, tripleNorm ω.toStarPositiveFunctional (a k) :=
      mul_le_mul_of_nonneg_right hbell hprod_nonneg
    _ ≤ (n : ℝ) ^ n * ∏ k : Fin n, (tripleNorm ω.toStarPositiveFunctional (w k).1 + 1) :=
      mul_le_mul_of_nonneg_left hprod_le (pow_nonneg (Nat.cast_nonneg n) n)

end AlgebraicPoissonSpace

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

open scoped Matrix.Norms.L2Operator in
/-- Non-vacuity witness on $M_2(\mathbb{C})$ (`matrixNormalizedTraceSpace`): verifies
`Nontrivial (Matrix (Fin 2) (Fin 2) ℂ)`, noncommutativity of `lambdaTensor 2` via
`lambdaTensor_lie`, 1- and 2-point Poisson moments, and `HasMomentGrowth`. -/
theorem algebraicPoisson_matrix_witness :
    let E₀₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
    let E₁₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
    let φ := poissonStarProbabilitySpace matrixNormalizedTraceSpace.toStarPositiveFunctional
    Nontrivial (Matrix (Fin 2) (Fin 2) ℂ) ∧
      lambdaTensor 2 E₀₁ * lambdaTensor 2 E₁₀ - lambdaTensor 2 E₁₀ * lambdaTensor 2 E₀₁ =
        lambdaTensor 2 (E₀₁ * E₁₀ - E₁₀ * E₀₁) ∧
      lambdaTensor 2 E₀₁ * lambdaTensor 2 E₁₀ ≠ lambdaTensor 2 E₁₀ * lambdaTensor 2 E₀₁ ∧
      φ (TauCeti.StarPolynomial.X E₀₁) = 0 ∧
      φ (TauCeti.StarPolynomial.X (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 ∧
      φ (TauCeti.StarPolynomial.X E₀₁ * TauCeti.StarPolynomial.X E₁₀) = 1 / 2 ∧
      HasMomentGrowth φ.toLinearMap
        (TauCeti.StarPolynomial.withStar (TauCeti.StarPolynomial.X (R := ℂ)))
        (fun x : Matrix (Fin 2) (Fin 2) ℂ × Bool ↦
          tripleNorm matrixNormalizedTraceSpace.toStarPositiveFunctional x.1 + 1) := by
  intro E₀₁ E₁₀ φ
  refine ⟨inferInstance, lambdaTensor_lie 2 E₀₁ E₁₀, ?_, ?_, ?_, ?_,
    hasMomentGrowth_poissonStarProbabilitySpace_of_cstar matrixNormalizedTraceSpace⟩
  · intro hcomm
    have hzero :
        tensorPowerFunctional matrixEntryZeroSpace.toLinearMap 2
            (lambdaTensor 2 (E₀₁ * E₁₀ - E₁₀ * E₀₁)) = 0 := by
      rw [← lambdaTensor_lie, hcomm, sub_self, map_zero]
    have hval :
        tensorPowerFunctional matrixEntryZeroSpace.toLinearMap 2
            (lambdaTensor 2 (E₀₁ * E₁₀ - E₁₀ * E₀₁)) = 2 := by
      rw [lambdaTensor_apply, Fin.sum_univ_two, map_add]
      simp [PiTensorProduct.singleAlgHom_apply, E₀₁, E₁₀]
      norm_num
    rw [hval] at hzero
    exact two_ne_zero hzero
  · simp [φ, E₀₁, matrixNormalizedTraceSpace_apply, Matrix.trace, Matrix.diag, Matrix.single_apply]
  · simp [φ]
  · have htr01 : matrixNormalizedTraceSpace E₀₁ = 0 := by
      simp [E₀₁, matrixNormalizedTraceSpace_apply, Matrix.trace, Matrix.diag, Matrix.single_apply]
    have htr10 : matrixNormalizedTraceSpace E₁₀ = 0 := by
      simp [E₁₀, matrixNormalizedTraceSpace_apply, Matrix.trace, Matrix.diag, Matrix.single_apply]
    have hmul : E₀₁ * E₁₀ = Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) := by
      simp [E₀₁, E₁₀, Matrix.single_mul_single_same]
    have htr00 : matrixNormalizedTraceSpace (E₀₁ * E₁₀) = 1 / 2 := by
      rw [hmul]
      simp [matrixNormalizedTraceSpace_apply, Matrix.trace, Matrix.diag, Matrix.single_apply]
    simp [φ, poissonWordLinearMap_X_mul_X, htr01, htr10, htr00]

/-- Sharpness witness: for a non-tracial state (`matrixEntryZeroSpace` on $M_2(\mathbb{C})$), the
induced algebraic Poisson probability space is not tracial. -/
theorem not_isTracial_poissonStarProbabilitySpace_entryZero :
    ¬ (poissonStarProbabilitySpace matrixEntryZeroSpace.toStarPositiveFunctional).IsTracial := by
  intro htr
  rw [StarProbabilitySpace.isTracial_iff] at htr
  let E₀₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  let E₁₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
  have hcomm := htr (TauCeti.StarPolynomial.X E₀₁) (TauCeti.StarPolynomial.X E₁₀)
  simp only [poissonStarProbabilitySpace_apply, poissonWordLinearMap_X_mul_X,
    TauCeti.StarPositiveFunctional.toLinearMap_apply,
    StarProbabilitySpace.toStarPositiveFunctional_apply, matrixEntryZeroSpace_apply, E₀₁, E₁₀,
    Matrix.single_mul_single_same, Matrix.single_apply, Fin.isValue, Fin.reduceEq, and_self,
    ↓reduceIte, mul_one, and_false, mul_zero, zero_add, and_true] at hcomm
  exact one_ne_zero hcomm

end Witnesses

end ProbabilityTheory

end
