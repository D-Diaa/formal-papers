module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.HsNicholsGrading
public import TauCeti.Algebra.Coalgebra.Comodule.Transport

/-!
# Braided Tensor Product of Group Yetter–Drinfeld Algebras

Construction and universal property of the braided tensor product `BraidedTensor K G A B`
(`A ⊗_c B`) of two `G`-Yetter–Drinfeld algebras over a commutative ring `K`, with multiplication
`(a₁ ⊗ b₁)(a₂ ⊗ b₂) = a₁ (g • a₂) ⊗ b₁ b₂` for `b₁ ∈ B_g`.

## Main declarations

- `NicholsAlgebra.ydActTensorMap`, `NicholsAlgebra.ydSwap`.
- `NicholsAlgebra.BraidedTensor`, `NicholsAlgebra.BraidedTensor.btmul`,
  `NicholsAlgebra.BraidedTensor.toTensorEquiv`, `NicholsAlgebra.BraidedTensor.instRing`,
  `NicholsAlgebra.BraidedTensor.instAlgebra`.
- `NicholsAlgebra.BraidedTensor.inl`, `NicholsAlgebra.BraidedTensor.inr`,
  `NicholsAlgebra.BraidedTensor.lift`, `NicholsAlgebra.BraidedTensor.counitLeft`,
  `NicholsAlgebra.BraidedTensor.counitRight`, `NicholsAlgebra.BraidedTensor.map`,
  `NicholsAlgebra.BraidedTensor.assoc`.
- `NicholsAlgebra.BraidedTensor.instModuleMonoidAlgebra`,
  `NicholsAlgebra.BraidedTensor.instComodule`,
  `NicholsAlgebra.BraidedTensor.instYetterDrinfeldModule`,
  `NicholsAlgebra.BraidedTensor.instIsYDAlgebra`.

## Source correspondence

- Heckenberger–Schneider, *Proc. London Math. Soc.* (3) 101 (2010), 623–654, §2.
-/

@[expose] public section

open scoped Quandles TensorProduct
open TauCeti.Comodule (weightSpace weightProj weightDecomposition weightDecomposition_sum
  weightDecomposition_apply weightProj_mem_weightSpace mem_weightSpace
  tmul_mem_weightSpace_tensor)

namespace NicholsAlgebra

/-! ### 1. Zero-`Finsupp` Yetter–Drinfeld Braiding Swap -/

section YDSwap

variable (K G A : Type*) [CommSemiring K] [Group G]
variable [AddCommMonoid A] [Module K A] [Module (MonoidAlgebra K G) A]
variable [IsScalarTower K (MonoidAlgebra K G) A]

/-- Linearized group-algebra action `K[G] ⊗[K] A →ₗ[K] A`, `c ⊗ a ↦ c • a`. -/
noncomputable def ydActTensorMap : MonoidAlgebra K G ⊗[K] A →ₗ[K] A :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (c : MonoidAlgebra K G) (a : A) ↦ c • a)
    (fun _ _ _ ↦ add_smul _ _ _)
    (fun _ _ _ ↦ smul_assoc _ _ _)
    (fun _ _ _ ↦ smul_add _ _ _)
    (fun c r a ↦ by
      rw [show c • a = algebraMap K (MonoidAlgebra K G) c • a by
          rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul],
        ← mul_smul, ← Algebra.commutes, mul_smul, Algebra.algebraMap_eq_smul_one,
        smul_assoc, one_smul]))

@[simp] theorem ydActTensorMap_tmul (c : MonoidAlgebra K G) (a : A) :
    ydActTensorMap K G A (c ⊗ₜ[K] a) = c • a := rfl

end YDSwap

section YDSwapMap

variable (K G B A : Type*) [CommSemiring K] [Group G]
variable [AddCommMonoid B] [Module K B] [TauCeti.Comodule K (MonoidAlgebra K G) B]
variable [AddCommMonoid A] [Module K A] [Module (MonoidAlgebra K G) A]
variable [IsScalarTower K (MonoidAlgebra K G) A]

/-- Canonical Yetter–Drinfeld swap `B ⊗[K] A →ₗ[K] A ⊗[K] B`, sending `b ⊗ a ↦ (g • a) ⊗ b`
for `b ∈ weightSpace K G B g`. -/
noncomputable def ydSwap : B ⊗[K] A →ₗ[K] A ⊗[K] B :=
  (TensorProduct.comm K B A).toLinearMap ∘ₗ
    LinearMap.lTensor B (ydActTensorMap K G A) ∘ₗ
    (TensorProduct.assoc K B (MonoidAlgebra K G) A).toLinearMap ∘ₗ
    LinearMap.rTensor A (TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K G) (M := B))

end YDSwapMap

theorem ydSwap_tmul_of_mem_weightSpace {K G B A : Type*} [CommSemiring K] [Group G]
    [AddCommMonoid B] [Module K B] [TauCeti.Comodule K (MonoidAlgebra K G) B]
    [AddCommMonoid A] [Module K A] [Module (MonoidAlgebra K G) A]
    [IsScalarTower K (MonoidAlgebra K G) A]
    {g : G} {b : B} (hb : b ∈ weightSpace K G B g) (a : A) :
    ydSwap K G B A (b ⊗ₜ[K] a) = (MonoidAlgebra.single g (1 : K) • a) ⊗ₜ[K] b := by
  simp [ydSwap, mem_weightSpace.mp hb]

/-! ### 2. Braided Tensor Product Algebra -/

/-- Wrapper around `A ⊗[K] B` carrying the braided tensor product algebra structure for
`G`-Yetter–Drinfeld algebras `A` and `B`. -/
@[ext]
structure BraidedTensor (K G A B : Type*) [CommRing K]
    [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B] where
  /-- Underlying element of `A ⊗[K] B`. -/
  toTensor : A ⊗[K] B

namespace BraidedTensor

section LinearStructure

variable {K G A B : Type*} [CommRing K]
variable [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B]

noncomputable instance instAddCommMonoid : AddCommMonoid (BraidedTensor K G A B) where
  add x y := ⟨x.toTensor + y.toTensor⟩
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  nsmul n x := ⟨n • x.toTensor⟩
  nsmul_zero x := by ext; exact zero_nsmul _
  nsmul_succ n x := by ext; exact succ_nsmul _ _
  add_comm x y := by ext; exact add_comm _ _

noncomputable instance instModule : Module K (BraidedTensor K G A B) where
  smul r x := ⟨r • x.toTensor⟩
  one_smul x := by ext; exact one_smul _ _
  mul_smul r s x := by ext; exact mul_smul _ _ _
  smul_zero r := by ext; exact smul_zero _
  smul_add r x y := by ext; exact smul_add _ _ _
  add_smul r s x := by ext; exact add_smul _ _ _
  zero_smul x := by ext; exact zero_smul _ _

@[simp] theorem toTensor_zero : (0 : BraidedTensor K G A B).toTensor = 0 := rfl

@[simp] theorem toTensor_add (x y : BraidedTensor K G A B) :
    (x + y).toTensor = x.toTensor + y.toTensor := rfl

@[simp] theorem toTensor_smul (r : K) (x : BraidedTensor K G A B) :
    (r • x).toTensor = r • x.toTensor := rfl

variable (K G A B) in
/-- Canonical `K`-linear equivalence `BraidedTensor K G A B ≃ₗ[K] A ⊗[K] B`. -/
noncomputable def toTensorEquiv : BraidedTensor K G A B ≃ₗ[K] A ⊗[K] B where
  toFun := toTensor
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toTensorEquiv_apply (x : BraidedTensor K G A B) :
    toTensorEquiv K G A B x = x.toTensor := rfl

theorem toTensorEquiv_symm_apply (t : A ⊗[K] B) :
    (toTensorEquiv K G A B).symm t = ⟨t⟩ := rfl

@[simp] theorem toTensor_sum {ι : Type*} (s : Finset ι) (f : ι → BraidedTensor K G A B) :
    (∑ i ∈ s, f i).toTensor = ∑ i ∈ s, (f i).toTensor :=
  map_sum (toTensorEquiv K G A B) f s

/-- Pure tensor constructor in `BraidedTensor K G A B`. -/
noncomputable def btmul (a : A) (b : B) : BraidedTensor K G A B := ⟨a ⊗ₜ[K] b⟩

@[simp] theorem toTensor_btmul (a : A) (b : B) :
    (btmul (K := K) (G := G) a b).toTensor = a ⊗ₜ[K] b := rfl

@[simp] theorem toTensorEquiv_symm_tmul (a : A) (b : B) :
    (toTensorEquiv K G A B).symm (a ⊗ₜ[K] b) = btmul a b := rfl

@[simp] theorem btmul_zero (a : A) : (btmul (K := K) (G := G) a (0 : B)) = 0 := by
  ext; simp

@[simp] theorem zero_btmul (b : B) : (btmul (K := K) (G := G) (0 : A) b) = 0 := by
  ext; simp

theorem add_btmul (a₁ a₂ : A) (b : B) :
    (btmul (K := K) (G := G) (a₁ + a₂) b) = btmul a₁ b + btmul a₂ b := by
  ext; simp [TensorProduct.add_tmul]

theorem btmul_add (a : A) (b₁ b₂ : B) :
    (btmul (K := K) (G := G) a (b₁ + b₂)) = btmul a b₁ + btmul a b₂ := by
  ext; simp [TensorProduct.tmul_add]

theorem smul_btmul (r : K) (a : A) (b : B) :
    (btmul (K := K) (G := G) (r • a) b) = r • btmul a b := by
  ext; simp [TensorProduct.smul_tmul']

theorem btmul_smul (r : K) (a : A) (b : B) :
    (btmul (K := K) (G := G) a (r • b)) = r • btmul a b := by
  ext; simp [TensorProduct.tmul_smul]

theorem btmul_sum {ι : Type*} (a : A) (s : Finset ι) (f : ι → B) :
    btmul (K := K) (G := G) a (∑ i ∈ s, f i) = ∑ i ∈ s, btmul a (f i) := by
  ext; simp [TensorProduct.tmul_sum]

theorem sum_btmul {ι : Type*} (s : Finset ι) (f : ι → A) (b : B) :
    btmul (K := K) (G := G) (∑ i ∈ s, f i) b = ∑ i ∈ s, btmul (f i) b := by
  ext; simp [TensorProduct.sum_tmul]

theorem sum_btmul_sum {ι κ : Type*} (sa : Finset ι) (sb : Finset κ) (fa : ι → A) (fb : κ → B) :
    btmul (K := K) (G := G) (∑ i ∈ sa, fa i) (∑ j ∈ sb, fb j) =
      ∑ i ∈ sa, ∑ j ∈ sb, btmul (fa i) (fb j) := by
  rw [sum_btmul]
  exact Finset.sum_congr rfl fun _ _ ↦ btmul_sum _ _ _

/-- Induction principle on `BraidedTensor K G A B` by pure tensors and sums. -/
theorem inductionOn {P : BraidedTensor K G A B → Prop} (x : BraidedTensor K G A B)
    (btmul_case : ∀ a b, P (btmul a b))
    (add_case : ∀ u v, P u → P v → P (u + v)) : P x := by
  rcases x with ⟨t⟩
  induction t using TensorProduct.inductionOn with
  | tmul a b => exact btmul_case a b
  | add u v hu hv => exact add_case ⟨u⟩ ⟨v⟩ hu hv

/-- Extensionality for `K`-linear maps out of `BraidedTensor K G A B`. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module K M]
    {f g : BraidedTensor K G A B →ₗ[K] M}
    (h : ∀ a b, f (btmul a b) = g (btmul a b)) : f = g := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using BraidedTensor.inductionOn with
  | btmul_case a b => exact h a b
  | add_case u v hu hv => rw [map_add, map_add, hu, hv]

end LinearStructure

section AddGroupStructure

variable {K G A B : Type*} [CommRing K]
variable [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B]

noncomputable instance instAddCommGroup : AddCommGroup (BraidedTensor K G A B) :=
  Module.addCommMonoidToAddCommGroup K

theorem neg_btmul {A' : Type*} [AddCommGroup A'] [Module K A'] (a : A') (b : B) :
    btmul (K := K) (G := G) (-a) b = -btmul a b := by
  rw [← neg_one_smul K a, ← neg_one_smul K (btmul a b), smul_btmul]

theorem btmul_neg {B' : Type*} [AddCommGroup B'] [Module K B'] (a : A) (b : B') :
    btmul (K := K) (G := G) a (-b) = -btmul a b := by
  rw [← neg_one_smul K b, ← neg_one_smul K (btmul a b), btmul_smul]

end AddGroupStructure

section BraidedMul

variable (K G A B : Type*) [CommRing K] [Group G]
variable [Ring A] [Algebra K A] [Module (MonoidAlgebra K G) A]
variable [IsScalarTower K (MonoidAlgebra K G) A]
variable [Ring B] [Algebra K B] [TauCeti.Comodule K (MonoidAlgebra K G) B]

/-- Bilinear multiplication map `(A ⊗[K] B) ⊗[K] (A ⊗[K] B) →ₗ[K] A ⊗[K] B` of the braided
tensor product. -/
noncomputable def braidedMulMap : (A ⊗[K] B) ⊗[K] (A ⊗[K] B) →ₗ[K] A ⊗[K] B :=
  TensorProduct.map (LinearMap.mul' K A) (LinearMap.mul' K B) ∘ₗ
    (TensorProduct.assoc K A A (B ⊗[K] B)).symm.toLinearMap ∘ₗ
    LinearMap.lTensor A (TensorProduct.assoc K A B B).toLinearMap ∘ₗ
    LinearMap.lTensor A (LinearMap.rTensor B (ydSwap K G B A)) ∘ₗ
    LinearMap.lTensor A (TensorProduct.assoc K B A B).symm.toLinearMap ∘ₗ
    (TensorProduct.assoc K A B (A ⊗[K] B)).toLinearMap

end BraidedMul

private theorem braidedMulMap_tmul_of_mem_weightSpace {K G A B : Type*} [CommRing K] [Group G]
    [Ring A] [Algebra K A] [Module (MonoidAlgebra K G) A] [IsScalarTower K (MonoidAlgebra K G) A]
    [Ring B] [Algebra K B] [TauCeti.Comodule K (MonoidAlgebra K G) B]
    {g : G} {b₁ : B} (hb₁ : b₁ ∈ weightSpace K G B g) (a₁ a₂ : A) (b₂ : B) :
    braidedMulMap K G A B ((a₁ ⊗ₜ[K] b₁) ⊗ₜ[K] (a₂ ⊗ₜ[K] b₂)) =
      (a₁ * (MonoidAlgebra.single g (1 : K) • a₂)) ⊗ₜ[K] (b₁ * b₂) := by
  simp [braidedMulMap, ydSwap_tmul_of_mem_weightSpace hb₁]

section AlgebraStructure

variable {K G A B : Type*} [CommRing K] [Group G]
variable [Ring A] [Algebra K A] [Module (MonoidAlgebra K G) A]
variable [IsScalarTower K (MonoidAlgebra K G) A] [TauCeti.Comodule K (MonoidAlgebra K G) A]
variable [YetterDrinfeldModule K G A] [IsYDAlgebra K G A]
variable [Ring B] [Algebra K B] [Module (MonoidAlgebra K G) B]
variable [IsScalarTower K (MonoidAlgebra K G) B] [TauCeti.Comodule K (MonoidAlgebra K G) B]
variable [YetterDrinfeldModule K G B] [IsYDAlgebra K G B]

private theorem braidedMulMap_assoc (x y z : A ⊗[K] B) :
    braidedMulMap K G A B (braidedMulMap K G A B (x ⊗ₜ[K] y) ⊗ₜ[K] z) =
      braidedMulMap K G A B (x ⊗ₜ[K] braidedMulMap K G A B (y ⊗ₜ[K] z)) := by
  induction x using TensorProduct.inductionOn with
  | add u v hu hv =>
    simp only [TensorProduct.add_tmul, map_add, hu, hv]
  | tmul a₁ b₁ =>
    induction y using TensorProduct.inductionOn with
    | add u v hu hv =>
      simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hu, hv]
    | tmul a₂ b₂ =>
      induction z using TensorProduct.inductionOn with
      | add u v hu hv =>
        simp only [TensorProduct.tmul_add, map_add, hu, hv]
      | tmul a₃ b₃ =>
        rw [← weightDecomposition_sum (R := K) (G := G) b₁,
          ← weightDecomposition_sum (R := K) (G := G) b₂, Finsupp.sum, Finsupp.sum]
        simp only [TensorProduct.tmul_sum, TensorProduct.sum_tmul, map_sum]
        refine Finset.sum_congr rfl fun g₂ _ ↦ Finset.sum_congr rfl fun g₁ _ ↦ ?_
        rw [weightDecomposition_apply, weightDecomposition_apply]
        have hb₁ := weightProj_mem_weightSpace (R := K) (G := G) g₁ b₁
        have hb₂ := weightProj_mem_weightSpace (R := K) (G := G) g₂ b₂
        have hb₁₂ := IsYDAlgebra.mul_mem_weightSpace hb₁ hb₂
        rw [braidedMulMap_tmul_of_mem_weightSpace hb₁,
          braidedMulMap_tmul_of_mem_weightSpace hb₁₂,
          braidedMulMap_tmul_of_mem_weightSpace hb₂,
          braidedMulMap_tmul_of_mem_weightSpace hb₁,
          IsYDAlgebra.smul_mul, ← mul_smul, MonoidAlgebra.single_mul_single, one_mul,
          mul_assoc, mul_assoc]

omit [TauCeti.Comodule K (MonoidAlgebra K G) A] [YetterDrinfeldModule K G A]
  [IsYDAlgebra K G A] in
private theorem braidedMulMap_one_left (x : A ⊗[K] B) :
    braidedMulMap K G A B ((1 ⊗ₜ[K] 1) ⊗ₜ[K] x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [braidedMulMap_tmul_of_mem_weightSpace (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)),
      single_one_one_smul, one_mul, one_mul]
  | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]

omit [Module (MonoidAlgebra K G) B] [IsScalarTower K (MonoidAlgebra K G) B]
  [YetterDrinfeldModule K G B] [IsYDAlgebra K G B] in
private theorem braidedMulMap_one_right (x : A ⊗[K] B) :
    braidedMulMap K G A B (x ⊗ₜ[K] (1 ⊗ₜ[K] 1)) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    conv_lhs => rw [← weightDecomposition_sum (R := K) (G := G) b, Finsupp.sum]
    conv_rhs => rw [← weightDecomposition_sum (R := K) (G := G) b, Finsupp.sum]
    simp only [TensorProduct.tmul_sum, TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [weightDecomposition_apply,
      braidedMulMap_tmul_of_mem_weightSpace (weightProj_mem_weightSpace (R := K) (G := G) g b),
      IsYDAlgebra.smul_one, mul_one, mul_one]
  | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]

noncomputable instance instRing : Ring (BraidedTensor K G A B) where
  toAddCommGroup := instAddCommGroup
  mul x y := ⟨braidedMulMap K G A B (x.toTensor ⊗ₜ[K] y.toTensor)⟩
  mul_assoc x y z := by ext; exact braidedMulMap_assoc x.toTensor y.toTensor z.toTensor
  one := btmul 1 1
  one_mul x := by ext; exact braidedMulMap_one_left x.toTensor
  mul_one x := by ext; exact braidedMulMap_one_right x.toTensor
  left_distrib x y z := by
    ext
    change braidedMulMap K G A B (x.toTensor ⊗ₜ[K] (y.toTensor + z.toTensor)) =
      braidedMulMap K G A B (x.toTensor ⊗ₜ[K] y.toTensor) +
        braidedMulMap K G A B (x.toTensor ⊗ₜ[K] z.toTensor)
    rw [TensorProduct.tmul_add, map_add]
  right_distrib x y z := by
    ext
    change braidedMulMap K G A B ((x.toTensor + y.toTensor) ⊗ₜ[K] z.toTensor) =
      braidedMulMap K G A B (x.toTensor ⊗ₜ[K] z.toTensor) +
        braidedMulMap K G A B (y.toTensor ⊗ₜ[K] z.toTensor)
    rw [TensorProduct.add_tmul, map_add]
  zero_mul x := by ext; change braidedMulMap K G A B (0 ⊗ₜ[K] _) = 0; simp
  mul_zero x := by ext; change braidedMulMap K G A B (_ ⊗ₜ[K] 0) = 0; simp

theorem one_def : (1 : BraidedTensor K G A B) = btmul 1 1 := rfl

@[simp] theorem btmul_one_one : btmul (K := K) (G := G) (1 : A) (1 : B) = 1 := rfl

@[simp] theorem toTensor_one :
    (1 : BraidedTensor K G A B).toTensor = (1 : A) ⊗ₜ[K] (1 : B) := rfl

theorem btmul_mul_btmul_of_mem_weightSpace {g : G} {b₁ : B}
    (hb₁ : b₁ ∈ weightSpace K G B g) (a₁ a₂ : A) (b₂ : B) :
    (btmul (K := K) (G := G) a₁ b₁) * (btmul a₂ b₂) =
      btmul (a₁ * (MonoidAlgebra.single g (1 : K) • a₂)) (b₁ * b₂) := by
  ext; exact braidedMulMap_tmul_of_mem_weightSpace hb₁ a₁ a₂ b₂

noncomputable instance instAlgebra : Algebra K (BraidedTensor K G A B) where
  smul := (· • ·)
  algebraMap :=
    { toFun r := btmul (algebraMap K A r) 1
      map_one' := by simp
      map_mul' r s := by
        rw [map_mul, btmul_mul_btmul_of_mem_weightSpace (IsYDAlgebra.one_mem_weightSpace
          (K := K) (G := G)), single_one_one_smul, mul_one]
      map_zero' := by simp
      map_add' r s := by rw [map_add, add_btmul] }
  commutes' r x := by
    induction x using BraidedTensor.inductionOn with
    | add_case u v hu hv => rw [mul_add, add_mul, hu, hv]
    | btmul_case a b =>
      conv_lhs => rw [← weightDecomposition_sum (R := K) (G := G) b, Finsupp.sum]
      conv_rhs => rw [← weightDecomposition_sum (R := K) (G := G) b, Finsupp.sum]
      rw [btmul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [weightDecomposition_apply]
      have hbg := weightProj_mem_weightSpace (R := K) (G := G) g b
      change btmul (algebraMap K A r) 1 * btmul a _ = btmul a _ * btmul (algebraMap K A r) 1
      rw [btmul_mul_btmul_of_mem_weightSpace (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)),
        btmul_mul_btmul_of_mem_weightSpace hbg, single_one_one_smul, one_mul, mul_one,
        Algebra.algebraMap_eq_smul_one, single_one_smul_smul, IsYDAlgebra.smul_one,
        ← Algebra.algebraMap_eq_smul_one, Algebra.commutes]
  smul_def' r x := by
    induction x using BraidedTensor.inductionOn with
    | add_case u v hu hv => rw [smul_add, mul_add, hu, hv]
    | btmul_case a b =>
      change r • btmul a b = btmul (algebraMap K A r) 1 * btmul a b
      rw [btmul_mul_btmul_of_mem_weightSpace (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)),
        single_one_one_smul, one_mul, ← Algebra.smul_def, smul_btmul]

@[simp] theorem algebraMap_apply (r : K) :
    algebraMap K (BraidedTensor K G A B) r = btmul (algebraMap K A r) 1 := rfl

variable (K G A B) in
/-- Left algebra inclusion `A →ₐ[K] BraidedTensor K G A B`, `a ↦ a ⊗ 1`. -/
noncomputable def inl : A →ₐ[K] BraidedTensor K G A B where
  toFun a := btmul a 1
  map_one' := rfl
  map_mul' a₁ a₂ := by
    rw [btmul_mul_btmul_of_mem_weightSpace (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)),
      single_one_one_smul, mul_one]
  map_zero' := zero_btmul 1
  map_add' a₁ a₂ := add_btmul a₁ a₂ 1
  commutes' _ := rfl

@[simp] theorem inl_apply (a : A) : inl K G A B a = btmul a 1 := rfl

variable (K G A B) in
/-- Right algebra inclusion `B →ₐ[K] BraidedTensor K G A B`, `b ↦ 1 ⊗ b`. -/
noncomputable def inr : B →ₐ[K] BraidedTensor K G A B where
  toFun b := btmul 1 b
  map_one' := rfl
  map_mul' b₁ b₂ := by
    conv_lhs => rw [← weightDecomposition_sum (R := K) (G := G) b₁, Finsupp.sum]
    conv_rhs => rw [← weightDecomposition_sum (R := K) (G := G) b₁, Finsupp.sum]
    rw [Finset.sum_mul, btmul_sum, btmul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [weightDecomposition_apply,
      btmul_mul_btmul_of_mem_weightSpace (weightProj_mem_weightSpace (R := K) (G := G) g b₁),
      IsYDAlgebra.smul_one, mul_one]
  map_zero' := btmul_zero 1
  map_add' b₁ b₂ := btmul_add 1 b₁ b₂
  commutes' r := by
    change btmul 1 (algebraMap K B r) = btmul (algebraMap K A r) 1
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, btmul_smul, smul_btmul]

@[simp] theorem inr_apply (b : B) : inr K G A B b = btmul 1 b := rfl

theorem btmul_eq_inl_mul_inr (a : A) (b : B) :
    btmul (K := K) (G := G) a b = inl K G A B a * inr K G A B b := by
  rw [inl_apply, inr_apply,
    btmul_mul_btmul_of_mem_weightSpace (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)),
    IsYDAlgebra.smul_one, mul_one, one_mul]

theorem inr_mul_inl_of_mem_weightSpace {g : G} {b : B}
    (hb : b ∈ weightSpace K G B g) (a : A) :
    inr K G A B b * inl K G A B a = btmul (MonoidAlgebra.single g (1 : K) • a) b := by
  rw [inr_apply, inl_apply, btmul_mul_btmul_of_mem_weightSpace hb, one_mul, mul_one]

/-- Extensionality for `K`-algebra homomorphisms out of `BraidedTensor K G A B`. -/
@[ext]
theorem algHom_ext {C : Type*} [Semiring C] [Algebra K C]
    {f g : BraidedTensor K G A B →ₐ[K] C}
    (hl : f.comp (inl K G A B) = g.comp (inl K G A B))
    (hr : f.comp (inr K G A B) = g.comp (inr K G A B)) : f = g := by
  refine AlgHom.ext fun x ↦ ?_
  induction x using BraidedTensor.inductionOn with
  | btmul_case a b =>
    have hl' : f (inl K G A B a) = g (inl K G A B a) := AlgHom.congr_fun hl a
    have hr' : f (inr K G A B b) = g (inr K G A B b) := AlgHom.congr_fun hr b
    rw [btmul_eq_inl_mul_inr, map_mul, map_mul, hl', hr']
  | add_case u v hu hv => rw [map_add, map_add, hu, hv]

/-- Universal property of `BraidedTensor K G A B`: a pair of algebra homs `f : A →ₐ[K] C` and
`h : B →ₐ[K] C` satisfying the braided commutation relation `h b * f a = f (g • a) * h b`
(for `b ∈ B_g`) lifts uniquely to `BraidedTensor K G A B →ₐ[K] C`. -/
noncomputable def lift {C : Type*} [Semiring C] [Algebra K C]
    (f : A →ₐ[K] C) (h : B →ₐ[K] C)
    (hcomm : ∀ (g : G) {b : B} (a : A), b ∈ weightSpace K G B g →
      h b * f a = f (MonoidAlgebra.single g (1 : K) • a) * h b) :
    BraidedTensor K G A B →ₐ[K] C :=
  let lin : BraidedTensor K G A B →ₗ[K] C :=
    TensorProduct.lift (LinearMap.mk₂ K (fun a b ↦ f a * h b)
      (fun _ _ _ ↦ by rw [map_add, add_mul])
      (fun _ _ _ ↦ by rw [map_smul, smul_mul_assoc])
      (fun _ _ _ ↦ by rw [map_add, mul_add])
      (fun _ _ _ ↦ by rw [map_smul, mul_smul_comm])) ∘ₗ (toTensorEquiv K G A B).toLinearMap
  { toFun := lin
    map_one' := by change f 1 * h 1 = 1; simp
    map_mul' x y := by
      induction x using BraidedTensor.inductionOn with
      | add_case u v hu hv => simp only [add_mul, map_add, hu, hv]
      | btmul_case a₁ b₁ =>
        induction y using BraidedTensor.inductionOn with
        | add_case u v hu hv => simp only [mul_add, map_add, hu, hv]
        | btmul_case a₂ b₂ =>
          conv_lhs => rw [← weightDecomposition_sum (R := K) (G := G) b₁, Finsupp.sum]
          conv_rhs => rw [← weightDecomposition_sum (R := K) (G := G) b₁, Finsupp.sum]
          rw [btmul_sum, Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [weightDecomposition_apply]
          have hb₁ := weightProj_mem_weightSpace (R := K) (G := G) g b₁
          rw [btmul_mul_btmul_of_mem_weightSpace hb₁]
          change f (a₁ * (MonoidAlgebra.single g (1 : K) • a₂)) * h (weightProj K G B g b₁ * b₂) =
            (f a₁ * h (weightProj K G B g b₁)) * (f a₂ * h b₂)
          rw [map_mul, map_mul, mul_assoc (f a₁) (h _), ← mul_assoc (h _) (f a₂), hcomm g a₂ hb₁,
            mul_assoc, mul_assoc]
    map_zero' := map_zero lin
    map_add' := map_add lin
    commutes' r := by
      change f (algebraMap K A r) * h 1 = algebraMap K C r
      simp }

@[simp] theorem lift_btmul {C : Type*} [Semiring C] [Algebra K C]
    (f : A →ₐ[K] C) (h : B →ₐ[K] C)
    (hcomm : ∀ (g : G) {b : B} (a : A), b ∈ weightSpace K G B g →
      h b * f a = f (MonoidAlgebra.single g (1 : K) • a) * h b)
    (a : A) (b : B) :
    lift f h hcomm (btmul a b) = f a * h b := rfl

/-- Left counit collapse `BraidedTensor K G A B →ₐ[K] B`, `a ⊗ b ↦ ε a • b`, for a `G`-invariant
character `ε : A →ₐ[K] K`. -/
noncomputable def counitLeft (ε : A →ₐ[K] K)
    (hε : ∀ (g : G) (a : A), ε (MonoidAlgebra.single g (1 : K) • a) = ε a) :
    BraidedTensor K G A B →ₐ[K] B :=
  lift ((Algebra.ofId K B).comp ε) (AlgHom.id K B) fun g _ a _ ↦ by
    simp [hε g a, Algebra.commutes]

@[simp] theorem counitLeft_btmul (ε : A →ₐ[K] K)
    (hε : ∀ (g : G) (a : A), ε (MonoidAlgebra.single g (1 : K) • a) = ε a) (a : A) (b : B) :
    counitLeft (G := G) (B := B) ε hε (btmul a b) = ε a • b := by
  simp [counitLeft, Algebra.smul_def]

/-- Right counit collapse `BraidedTensor K G A B →ₐ[K] A`, `a ⊗ b ↦ ε b • a`, for a character
`ε : B →ₐ[K] K` vanishing on non-identity weights. -/
noncomputable def counitRight (ε : B →ₐ[K] K)
    (hε : ∀ (g : G) {b : B}, g ≠ 1 → b ∈ weightSpace K G B g → ε b = 0) :
    BraidedTensor K G A B →ₐ[K] A :=
  lift (AlgHom.id K A) ((Algebra.ofId K A).comp ε) fun g b a hb ↦ by
    by_cases hg : g = 1
    · subst hg; simp [single_one_one_smul, Algebra.commutes]
    · simp [hε g hg hb]

@[simp] theorem counitRight_btmul (ε : B →ₐ[K] K)
    (hε : ∀ (g : G) {b : B}, g ≠ 1 → b ∈ weightSpace K G B g → ε b = 0) (a : A) (b : B) :
    counitRight (G := G) (A := A) ε hε (btmul a b) = ε b • a := by
  simp [counitRight, Algebra.commutes, Algebra.smul_def]

/-- Functoriality `BraidedTensor K G A B →ₐ[K] BraidedTensor K G A' B'` for a `G`-equivariant
algebra hom `f : A →ₐ[K] A'` and a weight-preserving algebra hom `h : B →ₐ[K] B'`. -/
noncomputable def map {A' B' : Type*} [Ring A'] [Algebra K A']
    [Module (MonoidAlgebra K G) A'] [IsScalarTower K (MonoidAlgebra K G) A']
    [TauCeti.Comodule K (MonoidAlgebra K G) A'] [YetterDrinfeldModule K G A'] [IsYDAlgebra K G A']
    [Ring B'] [Algebra K B'] [Module (MonoidAlgebra K G) B']
    [IsScalarTower K (MonoidAlgebra K G) B'] [TauCeti.Comodule K (MonoidAlgebra K G) B']
    [YetterDrinfeldModule K G B'] [IsYDAlgebra K G B']
    (f : A →ₐ[K] A') (h : B →ₐ[K] B')
    (hf : ∀ (g : G) (a : A), f (MonoidAlgebra.single g (1 : K) • a) =
      MonoidAlgebra.single g (1 : K) • f a)
    (hh : ∀ (g : G) {b : B}, b ∈ weightSpace K G B g → h b ∈ weightSpace K G B' g) :
    BraidedTensor K G A B →ₐ[K] BraidedTensor K G A' B' :=
  lift ((inl K G A' B').comp f) ((inr K G A' B').comp h) fun g _ a hb ↦ by
    simp only [AlgHom.comp_apply, inr_mul_inl_of_mem_weightSpace (hh g hb), hf g a,
      btmul_eq_inl_mul_inr]

@[simp] theorem map_btmul {A' B' : Type*} [Ring A'] [Algebra K A']
    [Module (MonoidAlgebra K G) A'] [IsScalarTower K (MonoidAlgebra K G) A']
    [TauCeti.Comodule K (MonoidAlgebra K G) A'] [YetterDrinfeldModule K G A'] [IsYDAlgebra K G A']
    [Ring B'] [Algebra K B'] [Module (MonoidAlgebra K G) B']
    [IsScalarTower K (MonoidAlgebra K G) B'] [TauCeti.Comodule K (MonoidAlgebra K G) B']
    [YetterDrinfeldModule K G B'] [IsYDAlgebra K G B']
    (f : A →ₐ[K] A') (h : B →ₐ[K] B')
    (hf : ∀ (g : G) (a : A), f (MonoidAlgebra.single g (1 : K) • a) =
      MonoidAlgebra.single g (1 : K) • f a)
    (hh : ∀ (g : G) {b : B}, b ∈ weightSpace K G B g → h b ∈ weightSpace K G B' g)
    (a : A) (b : B) :
    map f h hf hh (btmul a b) = btmul (f a) (h b) := by
  rw [map, lift_btmul, AlgHom.comp_apply, AlgHom.comp_apply, ← btmul_eq_inl_mul_inr]

end AlgebraStructure

/-! ### 3. Yetter–Drinfeld Algebra Structure and Associator on `BraidedTensor` -/

section YDStructure

variable {K G A B : Type*} [CommRing K] [Group G]
variable [AddCommMonoid A] [Module K A] [Module (MonoidAlgebra K G) A]
variable [IsScalarTower K (MonoidAlgebra K G) A]
variable [AddCommMonoid B] [Module K B] [Module (MonoidAlgebra K G) B]
variable [IsScalarTower K (MonoidAlgebra K G) B]

/-- Diagonal group representation `K[G] →ₐ[K] End_K(BraidedTensor K G A B)`. -/
noncomputable def repAlgHom : MonoidAlgebra K G →ₐ[K] Module.End K (BraidedTensor K G A B) :=
  MonoidAlgebra.lift K (Module.End K (BraidedTensor K G A B)) G
    { toFun := fun g ↦
        (toTensorEquiv K G A B).symm.toLinearMap ∘ₗ
          TensorProduct.map (ydActEquiv K G A g).toLinearMap (ydActEquiv K G B g).toLinearMap ∘ₗ
          (toTensorEquiv K G A B).toLinearMap
      map_one' := linearMap_ext fun a b ↦ by simp
      map_mul' := fun g₁ g₂ ↦ linearMap_ext fun a b ↦ by
        simp [← mul_smul, MonoidAlgebra.single_mul_single] }

noncomputable instance instModuleMonoidAlgebra :
    Module (MonoidAlgebra K G) (BraidedTensor K G A B) :=
  Module.compHom (BraidedTensor K G A B) (repAlgHom (K := K) (G := G) (A := A) (B := B)).toRingHom

noncomputable instance instIsScalarTower :
    IsScalarTower K (MonoidAlgebra K G) (BraidedTensor K G A B) where
  smul_assoc r c x := by
    change repAlgHom (r • c) x = r • repAlgHom c x
    rw [map_smul]; rfl

@[simp] theorem single_one_smul_btmul (g : G) (a : A) (b : B) :
    MonoidAlgebra.single g (1 : K) • (btmul (K := K) (G := G) a b) =
      btmul (MonoidAlgebra.single g (1 : K) • a) (MonoidAlgebra.single g (1 : K) • b) := by
  change repAlgHom (MonoidAlgebra.single g (1 : K)) (btmul a b) = _
  simp [repAlgHom, btmul]

variable [TauCeti.Comodule K (MonoidAlgebra K G) A] [TauCeti.Comodule K (MonoidAlgebra K G) B]

noncomputable instance instComodule :
    TauCeti.Comodule K (MonoidAlgebra K G) (BraidedTensor K G A B) :=
  let _ := TauCeti.Comodule.tensor (R := K) (C := MonoidAlgebra K G) (M := A) (N := B)
  TauCeti.Comodule.Transport (toTensorEquiv K G A B).symm

omit [Module (MonoidAlgebra K G) A] [IsScalarTower K (MonoidAlgebra K G) A]
  [Module (MonoidAlgebra K G) B] [IsScalarTower K (MonoidAlgebra K G) B] in
theorem btmul_mem_weightSpace {g h : G} {a : A} {b : B}
    (ha : a ∈ weightSpace K G A g) (hb : b ∈ weightSpace K G B h) :
    btmul (K := K) (G := G) a b ∈ weightSpace K G (BraidedTensor K G A B) (g * h) := by
  let _ := TauCeti.Comodule.tensor (R := K) (C := MonoidAlgebra K G) (M := A) (N := B)
  rw [mem_weightSpace]
  have hco : TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K G) (a ⊗ₜ[K] b) =
      (a ⊗ₜ[K] b) ⊗ₜ[K] MonoidAlgebra.single (g * h) (1 : K) :=
    mem_weightSpace.mp (tmul_mem_weightSpace_tensor ha hb)
  have ht := TauCeti.Comodule.transport_coact_apply (R := K) (C := MonoidAlgebra K G)
    (toTensorEquiv K G A B).symm (btmul a b)
  change TauCeti.Comodule.coact (btmul a b) = _
  rw [ht]
  change TensorProduct.map (toTensorEquiv K G A B).symm.toLinearMap LinearMap.id
    (TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K G) (a ⊗ₜ[K] b)) = _
  rw [hco]
  rfl

variable [YetterDrinfeldModule K G A] [YetterDrinfeldModule K G B]

noncomputable instance instYetterDrinfeldModule :
    YetterDrinfeldModule K G (BraidedTensor K G A B) where
  smul_mem_weightSpace g h x hx := by
    let _ := TauCeti.Comodule.tensor (R := K) (C := MonoidAlgebra K G) (M := A) (N := B)
    have hact_co : ∀ y : BraidedTensor K G A B,
        TauCeti.Comodule.coact (MonoidAlgebra.single g (1 : K) • y) =
          TensorProduct.map
            ((ydActEquiv K G (BraidedTensor K G A B) g).toLinearMap)
            (MonoidAlgebra.mapDomainAlgHom K K
              { toFun := conjAct g
                map_one' := by simp [conjAct_apply]
                map_mul' := fun a c ↦ by simp [conjAct_apply] }).toLinearMap
            (TauCeti.Comodule.coact y) := fun y ↦ by
      induction y using BraidedTensor.inductionOn with
      | add_case u v hu hv => simp only [smul_add, map_add, hu, hv]
      | btmul_case a b =>
        rw [← weightDecomposition_sum (R := K) (G := G) a,
          ← weightDecomposition_sum (R := K) (G := G) b, Finsupp.sum, Finsupp.sum]
        rw [sum_btmul_sum, Finset.smul_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
        rw [Finset.smul_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
        rw [weightDecomposition_apply, weightDecomposition_apply]
        have ha₁ := weightProj_mem_weightSpace (R := K) (G := G) g₁ a
        have hb₂ := weightProj_mem_weightSpace (R := K) (G := G) g₂ b
        rw [single_one_smul_btmul,
          mem_weightSpace.mp (btmul_mem_weightSpace (ydAct_mem_weightSpace g g₁ ha₁)
            (ydAct_mem_weightSpace g g₂ hb₂)),
          mem_weightSpace.mp (btmul_mem_weightSpace ha₁ hb₂),
          TensorProduct.map_tmul]
        simp only [LinearEquiv.coe_coe, ydActEquiv_apply, single_one_smul_btmul,
          AlgHom.toLinearMap_apply, MonoidAlgebra.mapDomainAlgHom_apply,
          MonoidAlgebra.mapDomain_single]
        congr 1
        change MonoidAlgebra.single (conjAct g g₁ * conjAct g g₂) (1 : K) =
          MonoidAlgebra.single (conjAct g (g₁ * g₂)) (1 : K)
        simp [conjAct_apply, mul_assoc]
    rw [mem_weightSpace] at hx ⊢
    rw [hact_co x, hx, TensorProduct.map_tmul]
    simp [MonoidAlgebra.mapDomainAlgHom_apply]; rfl

end YDStructure

section YDAlgebraAndAssoc

variable {K G A B : Type*} [CommRing K] [Group G]
variable [Ring A] [Algebra K A] [Module (MonoidAlgebra K G) A]
variable [IsScalarTower K (MonoidAlgebra K G) A] [TauCeti.Comodule K (MonoidAlgebra K G) A]
variable [YetterDrinfeldModule K G A] [IsYDAlgebra K G A]
variable [Ring B] [Algebra K B] [Module (MonoidAlgebra K G) B]
variable [IsScalarTower K (MonoidAlgebra K G) B] [TauCeti.Comodule K (MonoidAlgebra K G) B]
variable [YetterDrinfeldModule K G B] [IsYDAlgebra K G B]

noncomputable instance instIsYDAlgebra : IsYDAlgebra K G (BraidedTensor K G A B) where
  one_mem_weightSpace := by
    simpa using
      btmul_mem_weightSpace (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G) (A := A))
        (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G) (A := B))
  mul_mem_weightSpace {g h x y} hx hy := by
    have hco_mul : ∀ u v : BraidedTensor K G A B,
        TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K G) (u * v) =
          TensorProduct.map
            ((toTensorEquiv K G A B).symm.toLinearMap ∘ₗ braidedMulMap K G A B ∘ₗ
              TensorProduct.map (toTensorEquiv K G A B).toLinearMap
                (toTensorEquiv K G A B).toLinearMap)
            LinearMap.id
            (TauCeti.Comodule.tensorCombine
              (TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K G) u ⊗ₜ[K]
                TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K G) v)) := fun u v ↦ by
      induction u using BraidedTensor.inductionOn with
      | add_case u₁ u₂ h₁ h₂ =>
        simp only [add_mul, map_add, TensorProduct.add_tmul, h₁, h₂]
      | btmul_case a₁ b₁ =>
        induction v using BraidedTensor.inductionOn with
        | add_case v₁ v₂ h₁ h₂ =>
          simp only [mul_add, map_add, TensorProduct.tmul_add, h₁, h₂]
        | btmul_case a₂ b₂ =>
          rw [← weightDecomposition_sum (R := K) (G := G) a₁,
            ← weightDecomposition_sum (R := K) (G := G) b₁,
            ← weightDecomposition_sum (R := K) (G := G) a₂,
            ← weightDecomposition_sum (R := K) (G := G) b₂,
            Finsupp.sum, Finsupp.sum, Finsupp.sum, Finsupp.sum]
          rw [sum_btmul_sum, sum_btmul_sum, Finset.sum_mul, map_sum, map_sum,
            TensorProduct.sum_tmul, map_sum, map_sum]
          refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
          rw [Finset.sum_mul, map_sum, map_sum, TensorProduct.sum_tmul, map_sum, map_sum]
          refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
          rw [Finset.mul_sum, map_sum, map_sum, TensorProduct.tmul_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
          rw [Finset.mul_sum, map_sum, map_sum, TensorProduct.tmul_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
          simp only [weightDecomposition_apply]
          have ha₁ := weightProj_mem_weightSpace (R := K) (G := G) g₁ a₁
          have hb₁ := weightProj_mem_weightSpace (R := K) (G := G) g₂ b₁
          have ha₂ := weightProj_mem_weightSpace (R := K) (G := G) h₁ a₂
          have hb₂ := weightProj_mem_weightSpace (R := K) (G := G) h₂ b₂
          rw [btmul_mul_btmul_of_mem_weightSpace hb₁,
            mem_weightSpace.mp (btmul_mem_weightSpace
              (IsYDAlgebra.mul_mem_weightSpace ha₁ (ydAct_mem_weightSpace g₂ h₁ ha₂))
              (IsYDAlgebra.mul_mem_weightSpace hb₁ hb₂)),
            mem_weightSpace.mp (btmul_mem_weightSpace ha₁ hb₁),
            mem_weightSpace.mp (btmul_mem_weightSpace ha₂ hb₂)]
          simp only [TauCeti.Comodule.tensorCombine_tmul_tmul, TensorProduct.map_tmul,
            LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe, toTensorEquiv_apply,
            toTensor_btmul, braidedMulMap_tmul_of_mem_weightSpace hb₁, toTensorEquiv_symm_apply,
            MonoidAlgebra.single_mul_single, one_mul]
          congr 1
          simp [conjAct_apply, mul_assoc]
    rw [mem_weightSpace] at hx hy ⊢
    rw [hco_mul x y, hx, hy]
    simp only [TauCeti.Comodule.tensorCombine_tmul_tmul, TensorProduct.map_tmul,
      LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe, toTensorEquiv_apply,
      toTensorEquiv_symm_apply, MonoidAlgebra.single_mul_single, one_mul]
    rfl
  smul_one g := by
    rw [one_def, single_one_smul_btmul, IsYDAlgebra.smul_one, IsYDAlgebra.smul_one]
  smul_mul g x y := by
    induction x using BraidedTensor.inductionOn with
    | add_case u v hu hv => simp only [add_mul, smul_add, hu, hv]
    | btmul_case a₁ b₁ =>
      induction y using BraidedTensor.inductionOn with
      | add_case u v hu hv => simp only [mul_add, smul_add, hu, hv]
      | btmul_case a₂ b₂ =>
        rw [← weightDecomposition_sum (R := K) (G := G) b₁, Finsupp.sum]
        rw [btmul_sum, Finset.sum_mul, Finset.smul_sum, Finset.smul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [weightDecomposition_apply]
        have hb₁ := weightProj_mem_weightSpace (R := K) (G := G) k b₁
        rw [btmul_mul_btmul_of_mem_weightSpace hb₁, single_one_smul_btmul, single_one_smul_btmul,
          single_one_smul_btmul,
          btmul_mul_btmul_of_mem_weightSpace (ydAct_mem_weightSpace g k hb₁),
          IsYDAlgebra.smul_mul, IsYDAlgebra.smul_mul, ← mul_smul, ← mul_smul,
          MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
          conjAct_apply, inv_mul_cancel_right]

variable {C : Type*} [Ring C] [Algebra K C] [Module (MonoidAlgebra K G) C]
variable [IsScalarTower K (MonoidAlgebra K G) C] [TauCeti.Comodule K (MonoidAlgebra K G) C]
variable [YetterDrinfeldModule K G C] [IsYDAlgebra K G C]

variable (K G A B C) in
/-- Associator `K`-algebra isomorphism
`BraidedTensor K G (BraidedTensor K G A B) C ≃ₐ[K] BraidedTensor K G A (BraidedTensor K G B C)`. -/
noncomputable def assoc :
    BraidedTensor K G (BraidedTensor K G A B) C ≃ₐ[K]
      BraidedTensor K G A (BraidedTensor K G B C) :=
  let toL : A →ₐ[K] BraidedTensor K G (BraidedTensor K G A B) C :=
    (inl K G (BraidedTensor K G A B) C).comp (inl K G A B)
  let toR : BraidedTensor K G B C →ₐ[K] BraidedTensor K G (BraidedTensor K G A B) C :=
    lift ((inl K G (BraidedTensor K G A B) C).comp (inr K G A B))
      (inr K G (BraidedTensor K G A B) C) fun g _ b hc ↦ by
        simp only [AlgHom.comp_apply, inr_apply, inl_apply]
        rw [btmul_mul_btmul_of_mem_weightSpace hc, one_mul, mul_one, single_one_smul_btmul,
          IsYDAlgebra.smul_one,
          btmul_mul_btmul_of_mem_weightSpace (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)),
          IsYDAlgebra.smul_one, mul_one, one_mul]
  AlgEquiv.ofAlgHom
    (lift
      (lift (inl K G A (BraidedTensor K G B C))
        ((inr K G A (BraidedTensor K G B C)).comp (inl K G B C)) fun g b a hb ↦ by
          simp only [AlgHom.comp_apply, inr_apply, inl_apply]
          have hbg : btmul (K := K) (G := G) b (1 : C) ∈
              weightSpace K G (BraidedTensor K G B C) g := by
            simpa using btmul_mem_weightSpace hb
              (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G) (A := C))
          rw [btmul_mul_btmul_of_mem_weightSpace hbg, one_mul, mul_one,
            btmul_mul_btmul_of_mem_weightSpace (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)),
            IsYDAlgebra.smul_one, mul_one, one_mul])
      ((inr K G A (BraidedTensor K G B C)).comp (inr K G B C)) fun g c ab hc ↦ by
        induction ab using BraidedTensor.inductionOn with
        | add_case u v hu hv => simp only [map_add, mul_add, smul_add, add_mul, hu, hv]
        | btmul_case a b =>
          simp only [AlgHom.comp_apply, lift_btmul, single_one_smul_btmul, ← btmul_eq_inl_mul_inr]
          have hcg : btmul (K := K) (G := G) (1 : B) c ∈
              weightSpace K G (BraidedTensor K G B C) g := by
            simpa using btmul_mem_weightSpace
              (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G) (A := B)) hc
          rw [inr_apply, inr_apply, inl_apply, inl_apply,
            btmul_mul_btmul_of_mem_weightSpace hcg, one_mul,
            btmul_mul_btmul_of_mem_weightSpace hc, one_mul, mul_one,
            btmul_eq_inl_mul_inr _ (btmul (MonoidAlgebra.single g (1 : K) • b) (1 : C)), mul_assoc,
            ← inr_apply (btmul (1 : B) c), ← map_mul,
            btmul_mul_btmul_of_mem_weightSpace (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)),
            IsYDAlgebra.smul_one, mul_one, one_mul, ← btmul_eq_inl_mul_inr])
    (lift toL toR fun g bc a hbc ↦ by
      have hall : ∀ x : BraidedTensor K G B C,
          toR x * toL a =
            LinearMap.mul' K (BraidedTensor K G (BraidedTensor K G A B) C)
              (TensorProduct.map toL.toLinearMap toR.toLinearMap
                (ydSwap K G (BraidedTensor K G B C) A (x ⊗ₜ[K] a))) := fun x ↦ by
        induction x using BraidedTensor.inductionOn with
        | add_case u v hu hv =>
          simp only [map_add, add_mul, TensorProduct.add_tmul, hu, hv]
        | btmul_case b c =>
          rw [← weightDecomposition_sum (R := K) (G := G) b,
            ← weightDecomposition_sum (R := K) (G := G) c, Finsupp.sum, Finsupp.sum]
          rw [sum_btmul_sum, map_sum, Finset.sum_mul, TensorProduct.sum_tmul, map_sum, map_sum,
            map_sum]
          refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
          rw [map_sum, Finset.sum_mul, TensorProduct.sum_tmul, map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
          rw [weightDecomposition_apply, weightDecomposition_apply]
          have hb := weightProj_mem_weightSpace (R := K) (G := G) g₁ b
          have hc := weightProj_mem_weightSpace (R := K) (G := G) g₂ c
          rw [ydSwap_tmul_of_mem_weightSpace (btmul_mem_weightSpace hb hc),
            TensorProduct.map_tmul, LinearMap.mul'_apply]
          simp only [toL, toR, AlgHom.toLinearMap_apply, lift_btmul, AlgHom.comp_apply,
            ← btmul_eq_inl_mul_inr]
          rw [inl_apply, inl_apply, inr_apply,
            btmul_mul_btmul_of_mem_weightSpace hc, mul_one, single_one_smul_btmul,
            IsYDAlgebra.smul_one, btmul_mul_btmul_of_mem_weightSpace hb, one_mul, mul_one,
            ← mul_smul, MonoidAlgebra.single_mul_single, one_mul, inl_apply, inl_apply,
            btmul_mul_btmul_of_mem_weightSpace (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)),
            single_one_one_smul, one_mul,
            btmul_mul_btmul_of_mem_weightSpace (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)),
            IsYDAlgebra.smul_one, mul_one, one_mul]
      rw [hall bc, ydSwap_tmul_of_mem_weightSpace hbc, TensorProduct.map_tmul,
        LinearMap.mul'_apply]
      rfl)
    (by
      apply algHom_ext
      · ext a; simp [toL]
      · apply algHom_ext <;> ext x <;> simp [toL, toR])
    (by
      apply algHom_ext
      · apply algHom_ext <;> ext x <;> simp [toL, toR]
      · ext c; simp [toR])

@[simp] theorem assoc_btmul (a : A) (b : B) (c : C) :
    assoc K G A B C (btmul (btmul a b) c) = btmul a (btmul b c) := by
  simp only [assoc, AlgEquiv.ofAlgHom_apply, lift_btmul, AlgHom.comp_apply]
  rw [mul_assoc, ← map_mul, ← btmul_eq_inl_mul_inr, ← btmul_eq_inl_mul_inr]

@[simp] theorem assoc_symm_btmul (a : A) (b : B) (c : C) :
    (assoc K G A B C).symm (btmul a (btmul b c)) = btmul (btmul a b) c := by
  simp only [assoc, AlgEquiv.ofAlgHom_symm_apply, lift_btmul, AlgHom.comp_apply]
  rw [← mul_assoc, ← map_mul, ← btmul_eq_inl_mul_inr, ← btmul_eq_inl_mul_inr]

end YDAlgebraAndAssoc

end BraidedTensor

end NicholsAlgebra
