module

public import PaperLib.Algebra.HopfAlgebra.FominKirillov.Nichols

/-!
# Fomin–Kirillov Algebras: Coproduct–Reversal Compatibility and Primitivity Complements

Under standard Lean axioms, development of the twisted word-reversal anti-automorphism
`comulReverseLinear` /
`comulReverseAlgEquiv` on the braided tensor square of the Fomin–Kirillov algebra
$\mathcal{E}_n$, its exact compatibility with the braided coproduct `comul` and bidegree
components `comulDegComp`, the commutator asymmetry distinguishing word reversal from the braided
antipode, and complementary results on homogeneous primitives, commutative-ring binomial
coproducts, and the degree `≤ r + 1` coassociativity primitivity criterion.

## Main declarations

- **Twisted tensor word reversal**: `PaperLib.FominKirillov.tensorReverseLinear`,
  `PaperLib.FominKirillov.comulReverseLinear`,
  `PaperLib.FominKirillov.tensorReverseLinear_tmul_of_mem_weightSpace`,
  `PaperLib.FominKirillov.comulReverseLinear_btmul_of_mem_weightSpace`,
  `PaperLib.FominKirillov.tensorReverseLinear_involutive`,
  `PaperLib.FominKirillov.comulReverseLinear_involutive`,
  `PaperLib.FominKirillov.comulReverseLinear_mul`, `PaperLib.FominKirillov.comulReverseAlgEquiv`,
  `PaperLib.FominKirillov.tensorReverseLinear_map_degProj`,
  `PaperLib.FominKirillov.tensorReverseLinear_map_degSpace`,
  `PaperLib.FominKirillov.comul_reverseLinear`,
  `PaperLib.FominKirillov.comulDegComp_reverseLinear`,
  `PaperLib.FominKirillov.comulDegComp_reverseLinear_eq_zero_iff`,
  `PaperLib.FominKirillov.IsBraidedPrimitive.reverseLinear`,
  `PaperLib.FominKirillov.isBraidedPrimitive_reverseLinear_iff`.
- **Reversal versus antipode asymmetry**: `PaperLib.FominKirillov.mul_gen_sub_gen_mul_mem_degSpace`,
  `PaperLib.FominKirillov.comul_mul_gen_sub_gen_mul`,
  `PaperLib.FominKirillov.comulDegComp_one_mul_gen_sub_gen_mul`,
  `PaperLib.FominKirillov.comulDegComp_right_one_mul_gen_sub_gen_mul`,
  `PaperLib.FominKirillov.comulDegComp_right_one_mul_gen_sub_gen_mul_ne_zero`,
  `PaperLib.FominKirillov.reverseLinear_mul_gen_sub_gen_mul`,
  `PaperLib.FominKirillov.reverseLinear_mul_gen_sub_gen_mul_of_eq`,
  `PaperLib.FominKirillov.reverseLinear_mul_gen_sub_gen_mul_of_eq_neg`.
- **Primitive grading, binomial coproduct, and coassociativity complements**:
  `PaperLib.FominKirillov.IsBraidedPrimitive.degProj_zero`,
  `PaperLib.FominKirillov.IsBraidedPrimitive.degProj`,
  `PaperLib.FominKirillov.isBraidedPrimitive_iff_forall_degProj`,
  `PaperLib.FominKirillov.isBraidedPrimitive_of_mem_degSpace_one`,
  `PaperLib.FominKirillov.commute_btmul_one_of_mem_weightSpace_one`,
  `PaperLib.FominKirillov.comul_pow_of_isBraidedPrimitive_mem_weightSpace_one_commRing`,
  `PaperLib.FominKirillov.isBraidedPrimitive_of_le_succ_of_comulDegComp_one_eq_zero`.
-/

public section

open scoped TensorProduct
open TauCeti.Comodule (weightSpace weightProj weightDecomposition weightDecomposition_sum
  weightDecomposition_apply weightProj_mem_weightSpace mem_weightSpace)
open NicholsAlgebra (BraidedTensor)

namespace PaperLib

namespace FominKirillov

/-! ### 1. Twisted Word-Reversal Anti-Automorphism on the Braided Tensor Square -/

section TwistedTensorReversal

variable {K : Type*} [CommRing K] {n : ℕ}

variable (K n) in
/-- Twisted word-reversal `K`-linear endomorphism on `E_n ⊗[K] E_n` sending a weight-homogeneous
pure tensor `u ⊗ v` (`v ∈ weightSpace h`) to `(h⁻¹ • rev u) ⊗ rev v`. -/
noncomputable def tensorReverseLinear :
    FominKirillovAlgebra K n ⊗[K] FominKirillovAlgebra K n →ₗ[K]
      FominKirillovAlgebra K n ⊗[K] FominKirillovAlgebra K n :=
  let A := FominKirillovAlgebra K n
  let G := Equiv.Perm (Fin n)
  let invHom : MonoidAlgebra K G →ₐ[K] (MonoidAlgebra K G)ᵐᵒᵖ :=
    MonoidAlgebra.lift K (MonoidAlgebra K G)ᵐᵒᵖ G
      { toFun := fun σ ↦ MulOpposite.op (MonoidAlgebra.single σ⁻¹ (1 : K))
        map_one' := by simp [MonoidAlgebra.one_def]
        map_mul' := fun σ τ ↦ by
          rw [← MulOpposite.op_mul, MonoidAlgebra.single_mul_single, one_mul, mul_inv_rev] }
  let invAct : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G :=
    (MulOpposite.opLinearEquiv K).symm.toLinearMap.comp invHom.toLinearMap
  LinearMap.rTensor A
      (NicholsAlgebra.ydActTensorMap K G A ∘ₗ
        (TensorProduct.comm K A (MonoidAlgebra K G)).toLinearMap) ∘ₗ
    (TensorProduct.assoc K A (MonoidAlgebra K G) A).symm.toLinearMap ∘ₗ
    LinearMap.lTensor A (TensorProduct.comm K A (MonoidAlgebra K G)).toLinearMap ∘ₗ
    TensorProduct.map (reverseLinear K n)
      (TensorProduct.map (reverseLinear K n) invAct ∘ₗ
        TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K G) (M := A))

variable (K n) in
/-- Twisted word-reversal `K`-linear endomorphism on the braided tensor square
`BraidedTensor K (Perm (Fin n)) E_n E_n`. -/
noncomputable def comulReverseLinear :
    BraidedTensor K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
        (FominKirillovAlgebra K n) →ₗ[K]
      BraidedTensor K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
        (FominKirillovAlgebra K n) :=
  (BraidedTensor.toTensorEquiv K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
      (FominKirillovAlgebra K n)).symm.toLinearMap ∘ₗ
    tensorReverseLinear K n ∘ₗ
    (BraidedTensor.toTensorEquiv K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
      (FominKirillovAlgebra K n)).toLinearMap

theorem tensorReverseLinear_def (t : FominKirillovAlgebra K n ⊗[K] FominKirillovAlgebra K n) :
    tensorReverseLinear K n t =
      (LinearMap.rTensor (FominKirillovAlgebra K n)
          (NicholsAlgebra.ydActTensorMap K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) ∘ₗ
            (TensorProduct.comm K (FominKirillovAlgebra K n)
              (MonoidAlgebra K (Equiv.Perm (Fin n)))).toLinearMap) ∘ₗ
        (TensorProduct.assoc K (FominKirillovAlgebra K n)
          (MonoidAlgebra K (Equiv.Perm (Fin n))) (FominKirillovAlgebra K n)).symm.toLinearMap ∘ₗ
        LinearMap.lTensor (FominKirillovAlgebra K n)
          (TensorProduct.comm K (FominKirillovAlgebra K n)
            (MonoidAlgebra K (Equiv.Perm (Fin n)))).toLinearMap ∘ₗ
        TensorProduct.map (reverseLinear K n)
          (TensorProduct.map (reverseLinear K n)
              ((MulOpposite.opLinearEquiv K).symm.toLinearMap.comp
                (MonoidAlgebra.lift K (MonoidAlgebra K (Equiv.Perm (Fin n)))ᵐᵒᵖ
                  (Equiv.Perm (Fin n))
                  { toFun := fun σ ↦ MulOpposite.op (MonoidAlgebra.single σ⁻¹ (1 : K))
                    map_one' := by simp [MonoidAlgebra.one_def]
                    map_mul' := fun σ τ ↦ by
                      rw [← MulOpposite.op_mul, MonoidAlgebra.single_mul_single, one_mul,
                        mul_inv_rev] }).toLinearMap) ∘ₗ
            TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K (Equiv.Perm (Fin n)))
              (M := FominKirillovAlgebra K n))) t := by rfl

theorem comulReverseLinear_def
    (z : BraidedTensor K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
      (FominKirillovAlgebra K n)) :
    comulReverseLinear K n z =
      (BraidedTensor.toTensorEquiv K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
          (FominKirillovAlgebra K n)).symm
        (tensorReverseLinear K n
          (BraidedTensor.toTensorEquiv K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
            (FominKirillovAlgebra K n) z)) := by rfl

@[simp] theorem toTensor_comulReverseLinear
    (z : BraidedTensor K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
      (FominKirillovAlgebra K n)) :
    (comulReverseLinear K n z).toTensor = tensorReverseLinear K n z.toTensor := by
  change (BraidedTensor.toTensorEquiv K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
      (FominKirillovAlgebra K n))
    ((BraidedTensor.toTensorEquiv K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
        (FominKirillovAlgebra K n)).symm
      (tensorReverseLinear K n z.toTensor)) = _
  exact (BraidedTensor.toTensorEquiv K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
    (FominKirillovAlgebra K n)).apply_symm_apply _

/-- Evaluation of `tensorReverseLinear` on a pure tensor whose right factor is weight-homogeneous:
`Φ(u ⊗ v) = (h⁻¹ • rev u) ⊗ rev v` for `v ∈ weightSpace h`. -/
theorem tensorReverseLinear_tmul_of_mem_weightSpace {h : Equiv.Perm (Fin n)}
    {u v : FominKirillovAlgebra K n}
    (hv : v ∈ weightSpace K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) h) :
    tensorReverseLinear K n (u ⊗ₜ[K] v) =
      (MonoidAlgebra.single h⁻¹ (1 : K) • reverseLinear K n u) ⊗ₜ[K]
        reverseLinear K n v := by
  simp only [tensorReverseLinear, LinearMap.comp_apply, TensorProduct.map_tmul,
    mem_weightSpace.mp hv, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, NicholsAlgebra.ydActTensorMap_tmul]
  simp

/-- Evaluation of `comulReverseLinear` on a pure braided tensor whose right factor is
weight-homogeneous: `Φ(u ⊗_c v) = (h⁻¹ • rev u) ⊗_c rev v` for `v ∈ weightSpace h`. -/
theorem comulReverseLinear_btmul_of_mem_weightSpace {h : Equiv.Perm (Fin n)}
    {u v : FominKirillovAlgebra K n}
    (hv : v ∈ weightSpace K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) h) :
    comulReverseLinear K n (BraidedTensor.btmul u v) =
      BraidedTensor.btmul (MonoidAlgebra.single h⁻¹ (1 : K) • reverseLinear K n u)
        (reverseLinear K n v) := by
  apply (BraidedTensor.toTensorEquiv K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
    (FominKirillovAlgebra K n)).injective
  rw [BraidedTensor.toTensorEquiv_apply, BraidedTensor.toTensorEquiv_apply,
    toTensor_comulReverseLinear, BraidedTensor.toTensor_btmul, BraidedTensor.toTensor_btmul,
    tensorReverseLinear_tmul_of_mem_weightSpace hv]

@[simp] theorem comulReverseLinear_btmul_one (u : FominKirillovAlgebra K n) :
    comulReverseLinear K n (BraidedTensor.btmul u (1 : FominKirillovAlgebra K n)) =
      BraidedTensor.btmul (reverseLinear K n u) 1 := by
  rw [comulReverseLinear_btmul_of_mem_weightSpace
    (NicholsAlgebra.IsYDAlgebra.one_mem_weightSpace (K := K) (G := Equiv.Perm (Fin n))
      (A := FominKirillovAlgebra K n)),
    inv_one, NicholsAlgebra.single_one_one_smul, reverseLinear_one]

@[simp] theorem comulReverseLinear_one_btmul (v : FominKirillovAlgebra K n) :
    comulReverseLinear K n (BraidedTensor.btmul (1 : FominKirillovAlgebra K n) v) =
      BraidedTensor.btmul 1 (reverseLinear K n v) := by
  let G := Equiv.Perm (Fin n)
  conv_lhs => rw [← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum,
    BraidedTensor.btmul_sum, map_sum]
  conv_rhs => rw [← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum, map_sum,
    BraidedTensor.btmul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [weightDecomposition_apply,
    comulReverseLinear_btmul_of_mem_weightSpace (weightProj_mem_weightSpace h v),
    reverseLinear_one, NicholsAlgebra.IsYDAlgebra.smul_one]

@[simp] theorem tensorReverseLinear_tmul_one (u : FominKirillovAlgebra K n) :
    tensorReverseLinear K n (u ⊗ₜ[K] (1 : FominKirillovAlgebra K n)) =
      reverseLinear K n u ⊗ₜ[K] 1 := by
  rw [tensorReverseLinear_tmul_of_mem_weightSpace
    (NicholsAlgebra.IsYDAlgebra.one_mem_weightSpace (K := K) (G := Equiv.Perm (Fin n))
      (A := FominKirillovAlgebra K n)),
    inv_one, NicholsAlgebra.single_one_one_smul, reverseLinear_one]

@[simp] theorem tensorReverseLinear_one_tmul (v : FominKirillovAlgebra K n) :
    tensorReverseLinear K n ((1 : FominKirillovAlgebra K n) ⊗ₜ[K] v) =
      1 ⊗ₜ[K] reverseLinear K n v := by
  simpa using (toTensor_comulReverseLinear
    (BraidedTensor.btmul (1 : FominKirillovAlgebra K n) v)).symm

@[simp] theorem comulReverseLinear_one :
    comulReverseLinear K n (1 : BraidedTensor K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
      (FominKirillovAlgebra K n)) = 1 := by
  rw [BraidedTensor.one_def, comulReverseLinear_btmul_one, reverseLinear_one]

/-- Involutivity of `tensorReverseLinear`: `Φ(Φ(t)) = t`. -/
@[simp] theorem tensorReverseLinear_tensorReverseLinear
    (t : FominKirillovAlgebra K n ⊗[K] FominKirillovAlgebra K n) :
    tensorReverseLinear K n (tensorReverseLinear K n t) = t := by
  let G := Equiv.Perm (Fin n)
  induction t using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul u v =>
    conv_lhs => rw [← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum,
      TensorProduct.tmul_sum, map_sum, map_sum]
    conv_rhs => rw [← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum,
      TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [weightDecomposition_apply]
    have hvh := weightProj_mem_weightSpace (R := K) (G := G) h v
    rw [tensorReverseLinear_tmul_of_mem_weightSpace hvh,
      tensorReverseLinear_tmul_of_mem_weightSpace (reverseLinear_mem_weightSpace hvh),
      inv_inv, reverseLinear_single_one_smul, reverseLinear_reverseLinear,
      reverseLinear_reverseLinear, ← mul_smul, MonoidAlgebra.single_mul_single, one_mul,
      mul_inv_cancel, NicholsAlgebra.single_one_one_smul]

/-- `tensorReverseLinear K n` is an involution on `E_n ⊗[K] E_n`. -/
theorem tensorReverseLinear_involutive : Function.Involutive (tensorReverseLinear K n) :=
  tensorReverseLinear_tensorReverseLinear

/-- Involutivity of `comulReverseLinear`: `Φ(Φ(z)) = z`. -/
@[simp] theorem comulReverseLinear_comulReverseLinear
    (z : BraidedTensor K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
      (FominKirillovAlgebra K n)) :
    comulReverseLinear K n (comulReverseLinear K n z) = z := by
  apply (BraidedTensor.toTensorEquiv K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
    (FominKirillovAlgebra K n)).injective
  simp only [BraidedTensor.toTensorEquiv_apply, toTensor_comulReverseLinear,
    tensorReverseLinear_tensorReverseLinear]

/-- `comulReverseLinear K n` is an involution on the braided tensor square. -/
theorem comulReverseLinear_involutive : Function.Involutive (comulReverseLinear K n) :=
  comulReverseLinear_comulReverseLinear

/-- Anti-multiplicativity of `comulReverseLinear` on the braided tensor square:
`Φ(z₁ * z₂) = Φ(z₂) * Φ(z₁)`. -/
theorem comulReverseLinear_mul
    (z₁ z₂ : BraidedTensor K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
      (FominKirillovAlgebra K n)) :
    comulReverseLinear K n (z₁ * z₂) =
      comulReverseLinear K n z₂ * comulReverseLinear K n z₁ := by
  let G := Equiv.Perm (Fin n)
  induction z₁ using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [add_mul, mul_add, map_add, h₁, h₂]
  | btmul_case u₁ v₁ =>
    induction z₂ using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [mul_add, add_mul, map_add, h₁, h₂]
    | btmul_case u₂ v₂ =>
      rw [← weightDecomposition_sum (R := K) (G := G) v₁,
        ← weightDecomposition_sum (R := K) (G := G) v₂, Finsupp.sum, Finsupp.sum,
        BraidedTensor.btmul_sum, BraidedTensor.btmul_sum, Finset.sum_mul, map_sum, map_sum,
        map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₂ _ ↦ Finset.sum_congr rfl fun h₁ _ ↦ ?_
      rw [weightDecomposition_apply, weightDecomposition_apply]
      have hv₁' := weightProj_mem_weightSpace (R := K) (G := G) h₁ v₁
      have hv₂' := weightProj_mem_weightSpace (R := K) (G := G) h₂ v₂
      rw [BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hv₁',
        comulReverseLinear_btmul_of_mem_weightSpace
          (NicholsAlgebra.IsYDAlgebra.mul_mem_weightSpace hv₁' hv₂'),
        comulReverseLinear_btmul_of_mem_weightSpace hv₂',
        comulReverseLinear_btmul_of_mem_weightSpace hv₁',
        BraidedTensor.btmul_mul_btmul_of_mem_weightSpace (reverseLinear_mem_weightSpace hv₂'),
        reverseLinear_mul, reverseLinear_mul, reverseLinear_single_one_smul,
        NicholsAlgebra.IsYDAlgebra.smul_mul, mul_inv_rev, ← mul_smul, ← mul_smul,
        MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
        mul_assoc, inv_mul_cancel, mul_one]

variable (K n) in
/-- Twisted word-reversal involutive `K`-algebra anti-automorphism on the braided tensor square,
bundled as `BraidedTensor K (Perm (Fin n)) E_n E_n ≃ₐ[K] (BraidedTensor ...)ᵐᵒᵖ`. -/
noncomputable def comulReverseAlgEquiv :
    BraidedTensor K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
        (FominKirillovAlgebra K n) ≃ₐ[K]
      (BraidedTensor K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
        (FominKirillovAlgebra K n))ᵐᵒᵖ where
  toFun z := MulOpposite.op (comulReverseLinear K n z)
  invFun z := comulReverseLinear K n z.unop
  left_inv z := comulReverseLinear_comulReverseLinear z
  right_inv z := by simp
  map_mul' z₁ z₂ := by rw [comulReverseLinear_mul, MulOpposite.op_mul]
  map_add' z₁ z₂ := by rw [map_add, MulOpposite.op_add]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, comulReverseLinear_one,
      MulOpposite.op_smul, MulOpposite.op_one, Algebra.algebraMap_eq_smul_one]

@[simp] theorem comulReverseAlgEquiv_apply
    (z : BraidedTensor K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
      (FominKirillovAlgebra K n)) :
    comulReverseAlgEquiv K n z = MulOpposite.op (comulReverseLinear K n z) := by rfl

@[simp] theorem comulReverseAlgEquiv_symm_apply
    (z : (BraidedTensor K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
      (FominKirillovAlgebra K n))ᵐᵒᵖ) :
    (comulReverseAlgEquiv K n).symm z = comulReverseLinear K n z.unop := by rfl

/-- `tensorReverseLinear` commutes with every bidegree projection `degProj p ⊗ degProj q`. -/
theorem tensorReverseLinear_map_degProj (p q : ℕ)
    (t : FominKirillovAlgebra K n ⊗[K] FominKirillovAlgebra K n) :
    TensorProduct.map (degProj K n p) (degProj K n q) (tensorReverseLinear K n t) =
      tensorReverseLinear K n (TensorProduct.map (degProj K n p) (degProj K n q) t) := by
  let G := Equiv.Perm (Fin n)
  have hrev_deg : ∀ m (x : FominKirillovAlgebra K n),
      degProj K n m (reverseLinear K n x) = reverseLinear K n (degProj K n m x) := fun m x ↦
    degProj_comm_of_preserves (reverseLinear K n) (fun _ _ h ↦ reverseLinear_mem_degSpace h) m x
  have hact_deg : ∀ m (g : G) (x : FominKirillovAlgebra K n),
      degProj K n m (MonoidAlgebra.single g (1 : K) • x) =
        MonoidAlgebra.single g (1 : K) • degProj K n m x := fun m g x ↦
    degProj_comm_of_preserves (NicholsAlgebra.IsYDAlgebra.actAlgHom (K := K) g).toLinearMap
      (fun _ _ h ↦ single_one_smul_mem_degSpace g h) m x
  induction t using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul u v =>
    conv_lhs => rw [← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum,
      TensorProduct.tmul_sum, map_sum, map_sum]
    conv_rhs => rw [← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum,
      TensorProduct.tmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [weightDecomposition_apply]
    have hvh := weightProj_mem_weightSpace (R := K) (G := G) h v
    rw [tensorReverseLinear_tmul_of_mem_weightSpace hvh, TensorProduct.map_tmul,
      TensorProduct.map_tmul,
      tensorReverseLinear_tmul_of_mem_weightSpace (degProj_mem_weightSpace q hvh),
      hact_deg, hrev_deg p, hrev_deg q]

/-- `tensorReverseLinear` maps every bidegree subspace `E_{n, p} ⊗ E_{n, q}` onto itself. -/
theorem tensorReverseLinear_map_degSpace (p q : ℕ) :
    Submodule.map (tensorReverseLinear K n)
        (Submodule.map₂ (TensorProduct.mk K (FominKirillovAlgebra K n) (FominKirillovAlgebra K n))
          (degSpace K n p) (degSpace K n q)) =
      Submodule.map₂ (TensorProduct.mk K (FominKirillovAlgebra K n) (FominKirillovAlgebra K n))
        (degSpace K n p) (degSpace K n q) := by
  let A := FominKirillovAlgebra K n
  let G := Equiv.Perm (Fin n)
  let S := Submodule.map₂ (TensorProduct.mk K A A) (degSpace K n p) (degSpace K n q)
  have hle : Submodule.map (tensorReverseLinear K n) S ≤ S := by
    rw [Submodule.map_le_iff_le_comap]
    refine Submodule.map₂_le.mpr fun u hu v hv ↦ ?_
    change tensorReverseLinear K n (u ⊗ₜ[K] v) ∈ S
    rw [← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum, TensorProduct.tmul_sum,
      map_sum]
    refine Submodule.sum_mem S fun h _ ↦ ?_
    rw [weightDecomposition_apply,
      tensorReverseLinear_tmul_of_mem_weightSpace (weightProj_mem_weightSpace h v)]
    exact Submodule.apply_mem_map₂ (TensorProduct.mk K A A)
      (single_one_smul_mem_degSpace h⁻¹ (reverseLinear_mem_degSpace hu))
      (reverseLinear_mem_degSpace (weightProj_mem_degSpace h hv))
  refine le_antisymm hle fun t ht ↦
    ⟨tensorReverseLinear K n t, hle ⟨t, ht, rfl⟩, tensorReverseLinear_tensorReverseLinear t⟩

/-- Compatibility of the braided coproduct with word reversal:
`Δ(rev a) = Φ(Δ(a))`. -/
theorem comul_reverseLinear (a : FominKirillovAlgebra K n) :
    comul K n (reverseLinear K n a) = comulReverseLinear K n (comul K n a) := by
  induction a using FominKirillovAlgebra.inductionOn with
  | algebraMap r =>
    rw [reverseLinear_algebraMap, comul_algebraMap, Algebra.algebraMap_eq_smul_one,
      BraidedTensor.smul_btmul, map_smul, comulReverseLinear_btmul_one, reverseLinear_one]
  | gen _ =>
    rw [reverseLinear_gen, comul_gen, map_add, comulReverseLinear_btmul_one,
      comulReverseLinear_one_btmul, reverseLinear_gen]
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ =>
    rw [reverseLinear_mul, map_mul, ih₁, ih₂, map_mul, comulReverseLinear_mul]

/-- Compatibility of every bidegree coproduct component with word reversal:
`Δ_{p, q}(rev a) = Φ(Δ_{p, q}(a))`. -/
theorem comulDegComp_reverseLinear (p q : ℕ) (a : FominKirillovAlgebra K n) :
    comulDegComp K n p q (reverseLinear K n a) =
      tensorReverseLinear K n (comulDegComp K n p q a) := by
  rw [comulDegComp_def, comul_reverseLinear, comulDegComp_def, BraidedTensor.toTensorEquiv_apply,
    BraidedTensor.toTensorEquiv_apply, toTensor_comulReverseLinear,
    tensorReverseLinear_map_degProj]

/-- Vanishing equivalence `Δ_{p, q}(rev a) = 0 ↔ Δ_{p, q}(a) = 0`. -/
@[simp] theorem comulDegComp_reverseLinear_eq_zero_iff (p q : ℕ) (a : FominKirillovAlgebra K n) :
    comulDegComp K n p q (reverseLinear K n a) = 0 ↔ comulDegComp K n p q a = 0 := by
  rw [comulDegComp_reverseLinear]
  exact ⟨fun h ↦ by simpa using congrArg (tensorReverseLinear K n) h,
    fun h ↦ by rw [h, map_zero]⟩

/-- Word reversal preserves braided primitives. -/
theorem IsBraidedPrimitive.reverseLinear {a : FominKirillovAlgebra K n}
    (ha : IsBraidedPrimitive a) : IsBraidedPrimitive (reverseLinear K n a) := by
  rw [isBraidedPrimitive_def, comul_reverseLinear, ha, map_add, comulReverseLinear_btmul_one,
    comulReverseLinear_one_btmul]

@[simp] theorem isBraidedPrimitive_reverseLinear_iff {a : FominKirillovAlgebra K n} :
    IsBraidedPrimitive (reverseLinear K n a) ↔ IsBraidedPrimitive a :=
  ⟨fun h ↦ by simpa using h.reverseLinear, IsBraidedPrimitive.reverseLinear⟩

end TwistedTensorReversal

/-! ### 2. Asymmetry Between Word Reversal and Braided Antipode on Commutators -/

section ReversalVsAntipode

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The commutator `a * gen i j - gen i j * a` of a degree-`d₀` element with a generator lies
in `degSpace (d₀ + 1)`. -/
theorem mul_gen_sub_gen_mul_mem_degSpace {d₀ : ℕ} {a : FominKirillovAlgebra K n}
    (ha_deg : a ∈ degSpace K n d₀) (i j : Fin n) :
    a * gen i j - gen i j * a ∈ degSpace K n (d₀ + 1) := by
  have h1 : a * gen i j ∈ degSpace K n (d₀ + 1) :=
    mul_mem_degSpace ha_deg (gen_mem_degSpace i j)
  have h2 : gen i j * a ∈ degSpace K n (d₀ + 1) := by
    rw [Nat.add_comm]; exact mul_mem_degSpace (gen_mem_degSpace i j) ha_deg
  exact Submodule.sub_mem _ h1 h2

/-- Braided coproduct of the commutator `a * gen i j - gen i j * a` for an identity-weight
braided primitive `a` and `i ≠ j`. -/
theorem comul_mul_gen_sub_gen_mul {a : FominKirillovAlgebra K n}
    (ha_wt : a ∈ weightSpace K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) 1)
    (ha_prim : IsBraidedPrimitive a) {i j : Fin n} (hij : i ≠ j) :
    comul K n (a * gen i j - gen i j * a) =
      BraidedTensor.btmul (a * gen i j - gen i j * a) 1 +
      BraidedTensor.btmul (a - MonoidAlgebra.single (Equiv.swap i j) (1 : K) • a) (gen i j) +
      BraidedTensor.btmul 1 (a * gen i j - gen i j * a) := by
  have h1 := NicholsAlgebra.IsYDAlgebra.one_mem_weightSpace
    (K := K) (G := Equiv.Perm (Fin n)) (A := FominKirillovAlgebra K n)
  have hswap := gen_mem_weightSpace (K := K) hij
  rw [map_sub, map_mul, map_mul, ha_prim, comul_gen]
  simp only [add_mul, mul_add]
  rw [BraidedTensor.btmul_mul_btmul_of_mem_weightSpace h1,
    BraidedTensor.btmul_mul_btmul_of_mem_weightSpace h1,
    BraidedTensor.btmul_mul_btmul_of_mem_weightSpace h1,
    BraidedTensor.btmul_mul_btmul_of_mem_weightSpace h1,
    BraidedTensor.btmul_mul_btmul_of_mem_weightSpace ha_wt,
    BraidedTensor.btmul_mul_btmul_of_mem_weightSpace ha_wt,
    BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hswap,
    BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hswap]
  simp only [NicholsAlgebra.single_one_one_smul, NicholsAlgebra.IsYDAlgebra.smul_one,
    mul_one, one_mul, sub_eq_add_neg, BraidedTensor.add_btmul, BraidedTensor.neg_btmul,
    BraidedTensor.btmul_add, BraidedTensor.btmul_neg]
  abel

/-- The left extremal bidegree component `Δ_{1, d₀}` vanishes on `a * gen i j - gen i j * a`
when `a ∈ degSpace d₀` (`2 ≤ d₀`) is an identity-weight braided primitive and `i ≠ j`. -/
theorem comulDegComp_one_mul_gen_sub_gen_mul {d₀ : ℕ} (hd₀ : 2 ≤ d₀)
    {a : FominKirillovAlgebra K n} (ha_deg : a ∈ degSpace K n d₀)
    (ha_wt : a ∈ weightSpace K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) 1)
    (ha_prim : IsBraidedPrimitive a) {i j : Fin n} (hij : i ≠ j) :
    comulDegComp K n 1 d₀ (a * gen i j - gen i j * a) = 0 := by
  have hcomm_deg := mul_gen_sub_gen_mul_mem_degSpace ha_deg i j
  have hsub_deg : a - MonoidAlgebra.single (Equiv.swap i j) (1 : K) • a ∈ degSpace K n d₀ :=
    Submodule.sub_mem _ ha_deg (single_one_smul_mem_degSpace (Equiv.swap i j) ha_deg)
  rw [comulDegComp_def, comul_mul_gen_sub_gen_mul ha_wt ha_prim hij,
    BraidedTensor.toTensorEquiv_apply, BraidedTensor.toTensor_add, BraidedTensor.toTensor_add,
    BraidedTensor.toTensor_btmul, BraidedTensor.toTensor_btmul, BraidedTensor.toTensor_btmul,
    map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
    degProj_of_mem_of_ne (by omega : 1 ≠ d₀ + 1) hcomm_deg,
    degProj_of_mem_of_ne (by omega : 1 ≠ d₀) hsub_deg,
    degProj_of_mem_of_ne (by decide : (1 : ℕ) ≠ 0) one_mem_degSpace,
    TensorProduct.zero_tmul, TensorProduct.zero_tmul, TensorProduct.zero_tmul,
    add_zero, add_zero]

/-- The right extremal bidegree component `Δ_{d₀, 1}` of `a * gen i j - gen i j * a` equals
`(a - swap i j • a) ⊗ gen i j` for an identity-weight primitive `a ∈ degSpace d₀`
(`1 ≤ d₀`). -/
theorem comulDegComp_right_one_mul_gen_sub_gen_mul {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    {a : FominKirillovAlgebra K n} (ha_deg : a ∈ degSpace K n d₀)
    (ha_wt : a ∈ weightSpace K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) 1)
    (ha_prim : IsBraidedPrimitive a) {i j : Fin n} (hij : i ≠ j) :
    comulDegComp K n d₀ 1 (a * gen i j - gen i j * a) =
      (a - MonoidAlgebra.single (Equiv.swap i j) (1 : K) • a) ⊗ₜ[K] gen i j := by
  have hsub_deg : a - MonoidAlgebra.single (Equiv.swap i j) (1 : K) • a ∈ degSpace K n d₀ :=
    Submodule.sub_mem _ ha_deg (single_one_smul_mem_degSpace (Equiv.swap i j) ha_deg)
  rw [comulDegComp_def, comul_mul_gen_sub_gen_mul ha_wt ha_prim hij,
    BraidedTensor.toTensorEquiv_apply, BraidedTensor.toTensor_add, BraidedTensor.toTensor_add,
    BraidedTensor.toTensor_btmul, BraidedTensor.toTensor_btmul, BraidedTensor.toTensor_btmul,
    map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
    degProj_of_mem_of_ne (by decide : (1 : ℕ) ≠ 0) one_mem_degSpace,
    degProj_of_mem hsub_deg, degProj_of_mem (gen_mem_degSpace i j),
    degProj_of_mem_of_ne (by omega : d₀ ≠ 0) one_mem_degSpace,
    TensorProduct.tmul_zero, TensorProduct.zero_tmul, zero_add, add_zero]

private lemma exists_dual_gen_eq_one {i j : Fin n} (hij : i ≠ j) :
    ∃ φ : FominKirillovAlgebra K n →ₗ[K] K, φ (gen i j) = 1 := by
  rcases lt_or_gt_of_ne hij with h | h
  · let e : Edge n := ⟨i, j, h⟩
    refine ⟨(Finsupp.lapply e) ∘ₗ (GenSpace.equivFinsupp K n).toLinearMap ∘ₗ
      TrivSqZeroExt.sndHom K (GenSpace K n) ∘ₗ (augExt K n).toLinearMap, ?_⟩
    simp [e, GenSpace.gen_of_lt h]
  · let e : Edge n := ⟨j, i, h⟩
    refine ⟨-((Finsupp.lapply e) ∘ₗ (GenSpace.equivFinsupp K n).toLinearMap ∘ₗ
      TrivSqZeroExt.sndHom K (GenSpace K n) ∘ₗ (augExt K n).toLinearMap), ?_⟩
    simp [e, GenSpace.gen_of_gt h]

/-- Nonvanishing of `Δ_{d₀, 1}(a * gen i j - gen i j * a)` over any commutative ring `K` whenever
`swap i j • a ≠ a`, witnessing that word reversal alone cannot exchange `Δ_{1, d₀}` and
`Δ_{d₀, 1}`. -/
theorem comulDegComp_right_one_mul_gen_sub_gen_mul_ne_zero {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    {a : FominKirillovAlgebra K n} (ha_deg : a ∈ degSpace K n d₀)
    (ha_wt : a ∈ weightSpace K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) 1)
    (ha_prim : IsBraidedPrimitive a) {i j : Fin n} (hij : i ≠ j)
    (hne : MonoidAlgebra.single (Equiv.swap i j) (1 : K) • a ≠ a) :
    comulDegComp K n d₀ 1 (a * gen i j - gen i j * a) ≠ 0 := by
  rw [comulDegComp_right_one_mul_gen_sub_gen_mul hd₀ ha_deg ha_wt ha_prim hij]
  intro h0
  obtain ⟨φ, hφ⟩ := exists_dual_gen_eq_one (K := K) hij
  have hval := congrArg
    (fun t ↦ (TensorProduct.rid K (FominKirillovAlgebra K n))
      (LinearMap.lTensor (FominKirillovAlgebra K n) φ t)) h0
  simp only [LinearMap.lTensor_tmul, hφ, TensorProduct.rid_tmul, one_smul, map_zero] at hval
  exact hne (sub_eq_zero.mp hval).symm

/-- Word reversal of the commutator `a * gen i j - gen i j * a`. -/
theorem reverseLinear_mul_gen_sub_gen_mul (a : FominKirillovAlgebra K n) (i j : Fin n) :
    reverseLinear K n (a * gen i j - gen i j * a) =
      gen i j * reverseLinear K n a - reverseLinear K n a * gen i j := by
  rw [map_sub, reverseLinear_mul, reverseLinear_mul, reverseLinear_gen]

/-- If `rev a = a`, then `a * gen i j - gen i j * a` is anti-invariant under word reversal. -/
theorem reverseLinear_mul_gen_sub_gen_mul_of_eq {a : FominKirillovAlgebra K n}
    (hrev : reverseLinear K n a = a) (i j : Fin n) :
    reverseLinear K n (a * gen i j - gen i j * a) = -(a * gen i j - gen i j * a) := by
  rw [reverseLinear_mul_gen_sub_gen_mul, hrev, neg_sub]

/-- If `rev a = -a`, then `a * gen i j - gen i j * a` is invariant under word reversal. -/
theorem reverseLinear_mul_gen_sub_gen_mul_of_eq_neg {a : FominKirillovAlgebra K n}
    (hrev : reverseLinear K n a = -a) (i j : Fin n) :
    reverseLinear K n (a * gen i j - gen i j * a) = a * gen i j - gen i j * a := by
  rw [reverseLinear_mul_gen_sub_gen_mul, hrev, mul_neg, neg_mul, sub_neg_eq_add, neg_add_eq_sub]

end ReversalVsAntipode

/-! ### 3. Primitive Grading, Binomial Coproduct, and Coassociativity Complements -/

section PrimitiveComplementsCommRing

variable {K : Type*} [CommRing K] {n : ℕ}

/-- Every braided primitive has vanishing degree-`0` projection. -/
theorem IsBraidedPrimitive.degProj_zero {a : FominKirillovAlgebra K n}
    (ha : IsBraidedPrimitive a) : degProj K n 0 a = 0 := by
  rw [degProj_zero_eq_counit, ha.counit_eq_zero, map_zero]

/-- Every homogeneous degree projection of a braided primitive is again braided primitive. -/
theorem IsBraidedPrimitive.degProj {a : FominKirillovAlgebra K n}
    (ha : IsBraidedPrimitive a) (d : ℕ) : IsBraidedPrimitive (FominKirillov.degProj K n d a) := by
  by_cases hd : d = 0
  · subst hd; rw [ha.degProj_zero]; exact isBraidedPrimitive_zero
  · rw [isBraidedPrimitive_iff_comulDegComp_eq_zero (by omega) (degProj_mem_degSpace d a)]
    intro k hk1 hkd
    have hproj_eq :
        comulDegComp K n k (d - k) (FominKirillov.degProj K n d a) =
          comulDegComp K n k (d - k) a := by
      obtain ⟨N, hN⟩ := exists_finset_sum_degProj a
      by_cases hle : d ≤ N
      · conv_rhs => rw [hN, map_sum]
        exact (Finset.sum_eq_single d
          (fun m _ hmd ↦ comulDegComp_eq_zero_of_add_ne (by omega) (degProj_mem_degSpace m a))
          (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) h)).symm
      · have h0 : FominKirillov.degProj K n d a = 0 := by
          conv_lhs => rw [hN, map_sum]
          exact Finset.sum_eq_zero fun m hm ↦
            degProj_of_mem_of_ne (by have := Finset.mem_range.mp hm; omega)
              (degProj_mem_degSpace m a)
        rw [h0, map_zero]
        conv_rhs => rw [hN, map_sum]
        exact (Finset.sum_eq_zero fun m hm ↦
          comulDegComp_eq_zero_of_add_ne (by have := Finset.mem_range.mp hm; omega)
            (degProj_mem_degSpace m a)).symm
    rw [hproj_eq, comulDegComp_def, ha, BraidedTensor.toTensorEquiv_apply,
      BraidedTensor.toTensor_add, BraidedTensor.toTensor_btmul, BraidedTensor.toTensor_btmul,
      map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
      degProj_of_mem_of_ne (by omega : d - k ≠ 0) one_mem_degSpace,
      degProj_of_mem_of_ne (by omega : k ≠ 0) one_mem_degSpace,
      TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero]

/-- An element of `FominKirillovAlgebra K n` is braided primitive if and only if each of its
homogeneous degree projections `degProj K n d a` is braided primitive. -/
theorem isBraidedPrimitive_iff_forall_degProj {a : FominKirillovAlgebra K n} :
    IsBraidedPrimitive a ↔ ∀ d : ℕ, IsBraidedPrimitive (degProj K n d a) := by
  refine ⟨fun ha d ↦ ha.degProj d, fun hall ↦ ?_⟩
  obtain ⟨N, ha⟩ := exists_finset_sum_degProj a
  rw [ha]
  classical
  refine Finset.induction_on (Finset.range (N + 1)) isBraidedPrimitive_zero fun d s hs ih ↦ ?_
  rw [Finset.sum_insert hs]
  exact (hall d).add ih

/-- Every degree-`1` homogeneous element of `FominKirillovAlgebra K n` is braided primitive. -/
theorem isBraidedPrimitive_of_mem_degSpace_one {a : FominKirillovAlgebra K n}
    (ha : a ∈ degSpace K n 1) : IsBraidedPrimitive a := by
  rw [isBraidedPrimitive_iff_comulDegComp_eq_zero le_rfl ha]
  intro k hk1 hklt
  omega

/-- For any element `p` of trivial group weight `1`, the pure braided tensors `p ⊗_c 1` and
`1 ⊗_c p` commute in the braided tensor square. -/
theorem commute_btmul_one_of_mem_weightSpace_one {p : FominKirillovAlgebra K n}
    (hwt : p ∈ weightSpace K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) 1) :
    Commute
      (BraidedTensor.btmul (K := K) (G := Equiv.Perm (Fin n)) p (1 : FominKirillovAlgebra K n))
      (BraidedTensor.btmul (1 : FominKirillovAlgebra K n) p) := by
  rw [Commute, SemiconjBy,
    BraidedTensor.btmul_mul_btmul_of_mem_weightSpace
      (NicholsAlgebra.IsYDAlgebra.one_mem_weightSpace (K := K) (G := Equiv.Perm (Fin n))
        (A := FominKirillovAlgebra K n)),
    BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hwt,
    NicholsAlgebra.single_one_one_smul, NicholsAlgebra.single_one_one_smul, mul_one, one_mul]

private lemma btmul_pow_one_right_commRing (a : FominKirillovAlgebra K n) (m : ℕ) :
    (BraidedTensor.btmul (K := K) (G := Equiv.Perm (Fin n)) a (1 : FominKirillovAlgebra K n)) ^ m =
      BraidedTensor.btmul (a ^ m) 1 := by
  induction m with
  | zero => rw [pow_zero, pow_zero, BraidedTensor.one_def]
  | succ m ih =>
    rw [pow_succ, pow_succ, ih, BraidedTensor.btmul_mul_btmul_of_mem_weightSpace
        (NicholsAlgebra.IsYDAlgebra.one_mem_weightSpace (K := K) (G := Equiv.Perm (Fin n))
          (A := FominKirillovAlgebra K n)),
      NicholsAlgebra.single_one_one_smul, mul_one]

private lemma btmul_pow_one_left_commRing (a : FominKirillovAlgebra K n) (m : ℕ) :
    (BraidedTensor.btmul (K := K) (G := Equiv.Perm (Fin n)) (1 : FominKirillovAlgebra K n) a) ^ m =
      BraidedTensor.btmul 1 (a ^ m) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, BraidedTensor.one_def]
  | succ m ih =>
    rw [pow_succ, pow_succ, ih,
      ← weightDecomposition_sum (R := K) (G := Equiv.Perm (Fin n)) (a ^ m), Finsupp.sum,
      BraidedTensor.btmul_sum, Finset.sum_mul, Finset.sum_mul, BraidedTensor.btmul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [weightDecomposition_apply,
      BraidedTensor.btmul_mul_btmul_of_mem_weightSpace
        (weightProj_mem_weightSpace (R := K) (G := Equiv.Perm (Fin n)) g (a ^ m)),
      NicholsAlgebra.IsYDAlgebra.smul_one, mul_one]

/-- Binomial formula for the braided coproduct of powers of an identity-weight braided primitive
over any commutative ring `K`. -/
theorem comul_pow_of_isBraidedPrimitive_mem_weightSpace_one_commRing
    {p : FominKirillovAlgebra K n}
    (hwt : p ∈ weightSpace K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) 1)
    (hprim : IsBraidedPrimitive p) (m : ℕ) :
    comul K n (p ^ m) =
      ∑ r ∈ Finset.range (m + 1),
        (Nat.choose m r : K) • BraidedTensor.btmul (p ^ r) (p ^ (m - r)) := by
  rw [map_pow, hprim, (commute_btmul_one_of_mem_weightSpace_one hwt).add_pow]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [btmul_pow_one_right_commRing, btmul_pow_one_left_commRing,
    BraidedTensor.btmul_mul_btmul_of_mem_weightSpace
      (NicholsAlgebra.IsYDAlgebra.one_mem_weightSpace (K := K) (G := Equiv.Perm (Fin n))
        (A := FominKirillovAlgebra K n)),
    NicholsAlgebra.single_one_one_smul, mul_one, one_mul, ← nsmul_eq_mul',
    ← Nat.cast_smul_eq_nsmul K]

end PrimitiveComplementsCommRing

section CoassocPrimitivityComplement

variable {K : Type*} [Field K] {n : ℕ}

/-- Coassociativity primitivity criterion for degrees `2 ≤ d ≤ r + 1`: if `Δ_{1, k-1}` is
injective on `degSpace k` for all `2 ≤ k ≤ r`, then any `a ∈ degSpace d` with
`Δ_{1, d-1}(a) = 0` is braided primitive. -/
theorem isBraidedPrimitive_of_le_succ_of_comulDegComp_one_eq_zero {r d : ℕ}
    (hd2 : 2 ≤ d) (hdr : d ≤ r + 1)
    (hinj : ∀ k, 2 ≤ k → k ≤ r →
      ∀ u ∈ degSpace K n k, comulDegComp K n 1 (k - 1) u = 0 → u = 0)
    {a : FominKirillovAlgebra K n} (ha : a ∈ degSpace K n d)
    (hleft : comulDegComp K n 1 (d - 1) a = 0) :
    IsBraidedPrimitive a := by
  rw [isBraidedPrimitive_iff_comulDegComp_eq_zero (by omega) ha]
  intro k hk1 hkd
  exact comulDegComp_eq_zero_of_comulDegComp_one_eq_zero hinj hleft hk1 (by omega) hkd

end CoassocPrimitivityComplement

end FominKirillov

end PaperLib
