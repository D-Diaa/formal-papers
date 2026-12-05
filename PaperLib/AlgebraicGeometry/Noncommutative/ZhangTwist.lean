module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.Category.GradedModuleCat.Basic

/-!
# Zhang Twists of Graded Algebras and Equivalence of Graded Module Categories

J. J. Zhang's theory of twisted graded algebras, inverse and automorphism twisting systems, domain
permanence, equivalence of graded module categories, and quantum projective coordinate algebras.

## Main declarations

* `GradedAlgebra.IsZhangTwist`, `GradedAlgebra.IsInvertibleZhangTwist`, `GradedAlgebra.ZhangTwist`,
  `GradedAlgebra.toZhangTwist`, `GradedAlgebra.ofZhangTwist`, `GradedAlgebra.zhangTwistPiece`,
  `GradedAlgebra.zhangTwistPieceLinearEquiv`: Zhang twisting systems, `A^τ`, and piece equivalences.
* `GradedAlgebra.isZhangTwist_iterate`, `GradedAlgebra.isInvertibleZhangTwist_zpow`,
  `GradedAlgebra.zhangTwistInv`, `GradedAlgebra.zhangTwistSymmAlgEquiv`,
  `GradedAlgebra.noZeroDivisors_zhangTwist`, `GradedAlgebra.isDomain_zhangTwist`: automorphism and
  inverse twisting systems `(A^τ)^{τ⁻¹} ≃ₐ[R] A` and domain permanence.
* `TauCeti.GradedModuleCat.zhangTwistGradedModuleObj`,
  `TauCeti.GradedModuleCat.zhangTwistGradedModuleFunctor`,
  `TauCeti.GradedModuleCat.zhangTwistGradedModuleEquiv`: Zhang's `k`-linear equivalence of graded
  module categories; `GradedAlgebra.mvPolynomialScaleAlgEquiv`, `GradedAlgebra.QuantumProjCoord`:
  quantum projective coordinate algebras.
-/

@[expose] public section
open scoped DirectSum
namespace GradedAlgebra

/-! ### 1. Zhang Twisting Systems and Twisted Graded Algebras -/
section Defs
variable {R A I : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddMonoid I]
/-- Zhang twisting system on an internally `I`-graded `R`-algebra `(A, 𝒜)`. -/
class IsZhangTwist (𝒜 : I → Submodule R A) (τ : I → (A →ₗ[R] A)) : Prop where
  /-- Each `τ n` maps every homogeneous piece `𝒜 m` into itself. -/
  map_mem : ∀ (n m : I) {x : A}, x ∈ 𝒜 m → τ n x ∈ 𝒜 m
  /-- In degree `0`, `τ 0` is the identity `R`-linear endomorphism of `A`. -/
  zero_eq_id : τ 0 = LinearMap.id
  /-- Each `τ n` fixes the multiplicative identity `1 : A`. -/
  map_one : ∀ n : I, τ n 1 = 1
  /-- Multiplicative cocycle law for homogeneous `y ∈ 𝒜 m` and `z ∈ 𝒜 p`. -/
  cocycle : ∀ (n m p : I) {y z : A}, y ∈ 𝒜 m → z ∈ 𝒜 p → τ n (y * τ m z) = τ n y * τ (n + m) z

/-- Unfolding characterization of `GradedAlgebra.IsZhangTwist`. -/
@[grind =] theorem isZhangTwist_iff (𝒜 : I → Submodule R A) (τ : I → (A →ₗ[R] A)) :
    IsZhangTwist 𝒜 τ ↔ (∀ (n m : I) {x : A}, x ∈ 𝒜 m → τ n x ∈ 𝒜 m) ∧ τ 0 = LinearMap.id ∧
      (∀ n : I, τ n 1 = 1) ∧ (∀ (n m p : I) {y z : A}, y ∈ 𝒜 m → z ∈ 𝒜 p →
        τ n (y * τ m z) = τ n y * τ (n + m) z) :=
  ⟨fun h ↦ ⟨h.map_mem, h.zero_eq_id, h.map_one, h.cocycle⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
namespace IsZhangTwist
variable (𝒜 : I → Submodule R A) (τ : I → (A →ₗ[R] A)) [IsZhangTwist 𝒜 τ]
include 𝒜
/-- In degree `0`, a Zhang twisting system acts as the identity on `A`. -/
theorem zero_apply (x : A) : τ 0 x = x :=
  DFunLike.congr_fun (IsZhangTwist.zero_eq_id (𝒜 := 𝒜) (τ := τ)) x

/-- Each component `τ n` of a Zhang twisting system fixes `1 : A`. -/
theorem map_one_apply (n : I) : τ n 1 = 1 := IsZhangTwist.map_one (𝒜 := 𝒜) n

/-- Each component `τ n` of a Zhang twisting system fixes all elements of `algebraMap R A`. -/
theorem map_algebraMap (n : I) (r : R) : τ n (algebraMap R A r) = algebraMap R A r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one_apply 𝒜 τ]
end IsZhangTwist
/-- Invertible Zhang twisting system `τ : I → (A ≃ₗ[R] A)` preserving `𝒜 m` in both directions. -/
class IsInvertibleZhangTwist (𝒜 : I → Submodule R A) (τ : I → (A ≃ₗ[R] A)) : Prop
    extends IsZhangTwist 𝒜 (fun n ↦ (τ n).toLinearMap) where
  /-- Each inverse `(τ n).symm` preserves every homogeneous piece `𝒜 m`. -/
  symm_map_mem : ∀ (n m : I) {x : A}, x ∈ 𝒜 m → (τ n).symm x ∈ 𝒜 m

/-- Unfolding characterization of `GradedAlgebra.IsInvertibleZhangTwist`. -/
@[grind =] theorem isInvertibleZhangTwist_iff (𝒜 : I → Submodule R A) (τ : I → (A ≃ₗ[R] A)) :
    IsInvertibleZhangTwist 𝒜 τ ↔ IsZhangTwist 𝒜 (fun n ↦ (τ n).toLinearMap) ∧
      (∀ (n m : I) {x : A}, x ∈ 𝒜 m → (τ n).symm x ∈ 𝒜 m) :=
  ⟨fun h ↦ ⟨h.toIsZhangTwist, h.symm_map_mem⟩,
   fun ⟨h1, h2⟩ ↦ @IsInvertibleZhangTwist.mk _ _ _ _ _ _ _ _ _ h1 h2⟩
namespace IsInvertibleZhangTwist
variable (𝒜 : I → Submodule R A) (τ : I → (A ≃ₗ[R] A)) [IsInvertibleZhangTwist 𝒜 τ]
/-- Under an invertible Zhang twist, `τ n x ∈ 𝒜 m` iff `x ∈ 𝒜 m`. -/
@[simp] theorem map_mem_iff (n m : I) {x : A} : τ n x ∈ 𝒜 m ↔ x ∈ 𝒜 m :=
  ⟨fun hx ↦ by simpa using symm_map_mem (𝒜 := 𝒜) (τ := τ) n m hx,
   fun hx ↦ IsZhangTwist.map_mem (𝒜 := 𝒜) (τ := fun k ↦ (τ k).toLinearMap) n m hx⟩

/-- Under an invertible Zhang twist, `(τ n).symm x ∈ 𝒜 m` iff `x ∈ 𝒜 m`. -/
@[simp] theorem symm_map_mem_iff (n m : I) {x : A} : (τ n).symm x ∈ 𝒜 m ↔ x ∈ 𝒜 m :=
  ⟨fun hx ↦ by simpa using IsZhangTwist.map_mem (𝒜 := 𝒜) (τ := fun k ↦ (τ k).toLinearMap) n m hx,
   fun hx ↦ symm_map_mem (𝒜 := 𝒜) (τ := τ) n m hx⟩

/-- Under an invertible Zhang twisting system, each automorphism `τ n` maps `𝒜 m` onto `𝒜 m`. -/
@[simp] theorem image_piece_eq (n m : I) : (τ n) '' (𝒜 m : Set A) = (𝒜 m : Set A) := by
  ext x; simp only [Set.mem_image, SetLike.mem_coe]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ IsZhangTwist.map_mem (𝒜 := 𝒜)
      (τ := fun k ↦ (τ k).toLinearMap) n m hy,
    fun hx ↦ ⟨(τ n).symm x, symm_map_mem (𝒜 := 𝒜) (τ := τ) n m hx, (τ n).apply_symm_apply x⟩⟩

include 𝒜 in
/-- In degree `0`, the inverse `(τ 0).symm` of an invertible Zhang twist acts as the identity. -/
theorem zero_symm_apply (x : A) : (τ 0).symm x = x :=
  (τ 0).injective <| ((τ 0).apply_symm_apply x).trans
    (IsZhangTwist.zero_apply 𝒜 (fun k ↦ (τ k).toLinearMap) x).symm

include 𝒜 in
/-- Each inverse `(τ n).symm` of an invertible Zhang twist fixes `1 : A`. -/
theorem symm_map_one (n : I) : (τ n).symm 1 = 1 :=
  (τ n).injective <| ((τ n).apply_symm_apply 1).trans
    (IsZhangTwist.map_one_apply 𝒜 (fun k ↦ (τ k).toLinearMap) n).symm
end IsInvertibleZhangTwist
end Defs
section ZhangTwistCarrier
variable {R A I : Type*} [CommSemiring R]
/-- The Zhang twist `A^τ` of `(A, 𝒜)` along `τ`, with product `x *_τ y = ∑ n, x_n * τ n y`. -/
def ZhangTwist [Semiring A] [Algebra R A] (_ : I → Submodule R A) (_ : I → (A →ₗ[R] A)) :
    Type _ := A
section Semiring
variable [Semiring A] [Algebra R A] (𝒜 : I → Submodule R A) (τ : I → (A →ₗ[R] A))
/-- Additive commutative monoid structure on `ZhangTwist 𝒜 τ` inherited from `A`. -/
instance instAddCommMonoidZhangTwist : AddCommMonoid (ZhangTwist 𝒜 τ) :=
  inferInstanceAs (AddCommMonoid A)

/-- `R`-module structure on `ZhangTwist 𝒜 τ` inherited from `A`. -/
instance instModuleZhangTwist : Module R (ZhangTwist 𝒜 τ) := inferInstanceAs (Module R A)

/-- Canonical `R`-linear equivalence `A ≃ₗ[R] ZhangTwist 𝒜 τ` identifying underlying elements. -/
def toZhangTwist : A ≃ₗ[R] ZhangTwist 𝒜 τ := LinearEquiv.refl R A

/-- Canonical `R`-linear equivalence `ZhangTwist 𝒜 τ ≃ₗ[R] A` inverse to `toZhangTwist`. -/
def ofZhangTwist : ZhangTwist 𝒜 τ ≃ₗ[R] A := (toZhangTwist 𝒜 τ).symm

/-- Definitional formula for `GradedAlgebra.toZhangTwist`. -/
theorem toZhangTwist_def : toZhangTwist 𝒜 τ = LinearEquiv.refl R A := rfl

/-- Definitional formula for `GradedAlgebra.ofZhangTwist`. -/
theorem ofZhangTwist_def : ofZhangTwist 𝒜 τ = (toZhangTwist 𝒜 τ).symm := rfl

/-- Left inverse cancellation `ofZhangTwist 𝒜 τ (toZhangTwist 𝒜 τ x) = x`. -/
@[simp, grind =] theorem ofZhangTwist_toZhangTwist (x : A) :
    ofZhangTwist 𝒜 τ (toZhangTwist 𝒜 τ x) = x := rfl

/-- Right inverse cancellation `toZhangTwist 𝒜 τ (ofZhangTwist 𝒜 τ x) = x`. -/
@[simp, grind =] theorem toZhangTwist_ofZhangTwist (x : ZhangTwist 𝒜 τ) :
    toZhangTwist 𝒜 τ (ofZhangTwist 𝒜 τ x) = x := rfl

/-- The inverse of `toZhangTwist 𝒜 τ` is `ofZhangTwist 𝒜 τ`. -/
@[simp, grind =] theorem toZhangTwist_symm : (toZhangTwist 𝒜 τ).symm = ofZhangTwist 𝒜 τ := rfl

/-- The inverse of `ofZhangTwist 𝒜 τ` is `toZhangTwist 𝒜 τ`. -/
@[simp, grind =] theorem ofZhangTwist_symm : (ofZhangTwist 𝒜 τ).symm = toZhangTwist 𝒜 τ := rfl

/-- Multiplicative identity `1` of `ZhangTwist 𝒜 τ`, equal to `toZhangTwist 𝒜 τ 1`. -/
instance instOneZhangTwist : One (ZhangTwist 𝒜 τ) where one := toZhangTwist 𝒜 τ 1

/-- `toZhangTwist 𝒜 τ` sends `1 : A` to `1 : ZhangTwist 𝒜 τ`. -/
@[simp, grind =] theorem toZhangTwist_one : toZhangTwist 𝒜 τ 1 = 1 := rfl

/-- `ofZhangTwist 𝒜 τ` sends `1 : ZhangTwist 𝒜 τ` to `1 : A`. -/
@[simp, grind =] theorem ofZhangTwist_one : ofZhangTwist 𝒜 τ 1 = 1 := rfl
variable [DecidableEq I] [DirectSum.Decomposition 𝒜]
/-- Zhang-twisted multiplication `x * y = ∑ n, x_n * τ n y` on `ZhangTwist 𝒜 τ`. -/
noncomputable instance instMulZhangTwist : Mul (ZhangTwist 𝒜 τ) where
  mul x y := by
    classical exact toZhangTwist 𝒜 τ (∑ n ∈ (DirectSum.decompose 𝒜 (ofZhangTwist 𝒜 τ x)).support,
      (DirectSum.decompose 𝒜 (ofZhangTwist 𝒜 τ x) n : A) * τ n (ofZhangTwist 𝒜 τ y))

/-- Explicit homogeneous-sum formula for multiplication in `ZhangTwist 𝒜 τ`. -/
theorem mul_def [∀ (i : I) (x : 𝒜 i), Decidable (x ≠ 0)] (x y : ZhangTwist 𝒜 τ) :
    x * y = toZhangTwist 𝒜 τ (∑ n ∈ (DirectSum.decompose 𝒜 (ofZhangTwist 𝒜 τ x)).support,
      (DirectSum.decompose 𝒜 (ofZhangTwist 𝒜 τ x) n : A) * τ n (ofZhangTwist 𝒜 τ y)) :=
  congrArg (toZhangTwist 𝒜 τ) (Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl)

/-- Unwrapping a product in `ZhangTwist 𝒜 τ` via `ofZhangTwist 𝒜 τ` expands the twisted sum. -/
@[grind =] theorem ofZhangTwist_mul [∀ (i : I) (x : 𝒜 i), Decidable (x ≠ 0)]
    (x y : ZhangTwist 𝒜 τ) :
    ofZhangTwist 𝒜 τ (x * y) = ∑ n ∈ (DirectSum.decompose 𝒜 (ofZhangTwist 𝒜 τ x)).support,
      (DirectSum.decompose 𝒜 (ofZhangTwist 𝒜 τ x) n : A) * τ n (ofZhangTwist 𝒜 τ y) := by
  rw [mul_def, ofZhangTwist_toZhangTwist]

/-- On a homogeneous left factor `x ∈ 𝒜 n`, the Zhang-twisted product evaluates to `x * τ n y`. -/
theorem ofZhangTwist_mul_of_mem {n : I} {x : A} (hx : x ∈ 𝒜 n) (y : A) :
    ofZhangTwist 𝒜 τ (toZhangTwist 𝒜 τ x * toZhangTwist 𝒜 τ y) = x * τ n y := by
  let _ : ∀ (i : I) (x : 𝒜 i), Decidable (x ≠ 0) := fun _ _ ↦ Classical.dec _
  rw [ofZhangTwist_mul, ofZhangTwist_toZhangTwist, ofZhangTwist_toZhangTwist]
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hmem := (DFinsupp.mem_support_toFun _ _).2 <|
      Submodule.coe_eq_zero.not.1 (by rwa [DirectSum.decompose_of_mem_same 𝒜 hx])
    rw [Finset.sum_eq_single n (fun m _ hmn ↦ by
        rw [DirectSum.decompose_of_mem_ne 𝒜 hx hmn.symm, zero_mul])
      (fun hn ↦ False.elim (hn hmem)), DirectSum.decompose_of_mem_same 𝒜 hx]

/-- On a homogeneous left factor `x ∈ 𝒜 n`, multiplying in `ZhangTwist 𝒜 τ` gives `x * τ n y`. -/
theorem toZhangTwist_mul_of_mem {n : I} {x : A} (hx : x ∈ 𝒜 n) (y : A) :
    toZhangTwist 𝒜 τ x * toZhangTwist 𝒜 τ y = toZhangTwist 𝒜 τ (x * τ n y) :=
  (ofZhangTwist 𝒜 τ).injective <| by rw [ofZhangTwist_toZhangTwist, ofZhangTwist_mul_of_mem 𝒜 τ hx]
end Semiring
section AddGroup
variable {R A I : Type*} [CommSemiring R] [Ring A] [Algebra R A]
  (𝒜 : I → Submodule R A) (τ : I → (A →ₗ[R] A))
/-- Additive commutative group structure on `ZhangTwist 𝒜 τ` when `A` is a ring. -/
instance instAddCommGroupZhangTwist : AddCommGroup (ZhangTwist 𝒜 τ) :=
  inferInstanceAs (AddCommGroup A)
end AddGroup
end ZhangTwistCarrier

/-! ### 2. Associativity, Internal Grading, and Automorphism Twisting Systems -/
section AlgebraAndGrading
variable {R A I : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [DecidableEq I] (𝒜 : I → Submodule R A) (τ : I → (A →ₗ[R] A)) [DirectSum.Decomposition 𝒜]
private noncomputable def zhangTwistMulBilinear :
    ZhangTwist 𝒜 τ →ₗ[R] ZhangTwist 𝒜 τ →ₗ[R] ZhangTwist 𝒜 τ :=
  (DirectSum.toModule R I (ZhangTwist 𝒜 τ →ₗ[R] ZhangTwist 𝒜 τ) fun n ↦
    { toFun := fun x : 𝒜 n ↦ (toZhangTwist 𝒜 τ).toLinearMap.comp
        ((LinearMap.mulLeft R (x : A)).comp ((τ n).comp (ofZhangTwist 𝒜 τ).toLinearMap))
      map_add' := fun _ _ ↦ by ext; simp [add_mul]
      map_smul' := fun _ _ ↦ by ext; simp }).comp
    ((DirectSum.decomposeLinearEquiv 𝒜).toLinearMap.comp (ofZhangTwist 𝒜 τ).toLinearMap)

private theorem zhangTwist_mul_eq_bilinear (x y : ZhangTwist 𝒜 τ) :
    x * y = zhangTwistMulBilinear 𝒜 τ x y := by
  let _ : ∀ (i : I) (x : 𝒜 i), Decidable (x ≠ 0) := fun _ _ ↦ Classical.dec _
  apply (ofZhangTwist 𝒜 τ).injective; rw [ofZhangTwist_mul]
  have hsum := DirectSum.sum_support_of (DirectSum.decompose 𝒜 (ofZhangTwist 𝒜 τ x))
  dsimp [zhangTwistMulBilinear]
  conv_rhs =>
    rw [DirectSum.decomposeLinearEquiv_apply, ← hsum, map_sum, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof]; rfl
variable [AddMonoid I] [IsZhangTwist 𝒜 τ] [SetLike.GradedMonoid 𝒜]
private theorem mul_assoc_zhangTwist (x y z : ZhangTwist 𝒜 τ) : (x * y) * z = x * (y * z) := by
  obtain ⟨a, rfl⟩ := (toZhangTwist 𝒜 τ).surjective x
  obtain ⟨b, rfl⟩ := (toZhangTwist 𝒜 τ).surjective y
  obtain ⟨c, rfl⟩ := (toZhangTwist 𝒜 τ).surjective z
  simp only [zhangTwist_mul_eq_bilinear]
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous n a =>
    induction b using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous m b =>
      induction c using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | @homogeneous p c =>
        simp only [← zhangTwist_mul_eq_bilinear]
        have hab := SetLike.GradedMul.mul_mem a.2 (IsZhangTwist.map_mem (𝒜 := 𝒜) (τ := τ) n m b.2)
        rw [toZhangTwist_mul_of_mem 𝒜 τ a.2, toZhangTwist_mul_of_mem 𝒜 τ hab,
          toZhangTwist_mul_of_mem 𝒜 τ b.2, toZhangTwist_mul_of_mem 𝒜 τ a.2,
          IsZhangTwist.cocycle (𝒜 := 𝒜) (τ := τ) n m p b.2 c.2, mul_assoc]
      | add _ _ hc₁ hc₂ => simp only [map_add, hc₁, hc₂]
    | add _ _ hb₁ hb₂ => simp only [map_add, LinearMap.add_apply, hb₁, hb₂]
  | add _ _ ha₁ ha₂ => simp only [map_add, LinearMap.add_apply, ha₁, ha₂]

/-- Associative unital semiring structure on the Zhang twist `ZhangTwist 𝒜 τ`. -/
noncomputable instance instSemiringZhangTwist : Semiring (ZhangTwist 𝒜 τ) where
  left_distrib _ _ _ := by simp [zhangTwist_mul_eq_bilinear, map_add]
  right_distrib _ _ _ := by simp [zhangTwist_mul_eq_bilinear, map_add]
  zero_mul _ := by simp [zhangTwist_mul_eq_bilinear]
  mul_zero _ := by simp [zhangTwist_mul_eq_bilinear]
  mul_assoc := by exact mul_assoc_zhangTwist 𝒜 τ
  one_mul y := (ofZhangTwist 𝒜 τ).injective <| by
    change ofZhangTwist 𝒜 τ (toZhangTwist 𝒜 τ 1 * y) = ofZhangTwist 𝒜 τ y
    rw [← toZhangTwist_ofZhangTwist 𝒜 τ y, ofZhangTwist_mul_of_mem 𝒜 τ SetLike.GradedOne.one_mem,
      IsZhangTwist.zero_apply 𝒜 τ, one_mul, ofZhangTwist_toZhangTwist]
  mul_one x := by
    let _ : ∀ (i : I) (x : 𝒜 i), Decidable (x ≠ 0) := fun _ _ ↦ Classical.dec _
    apply (ofZhangTwist 𝒜 τ).injective; rw [ofZhangTwist_mul, ofZhangTwist_one]
    simp only [IsZhangTwist.map_one_apply 𝒜 τ, mul_one]
    exact DirectSum.sum_support_decompose 𝒜 (ofZhangTwist 𝒜 τ x)
  natCast n := toZhangTwist 𝒜 τ n; natCast_zero := by simp
  natCast_succ _ := by simp [toZhangTwist_one]

/-- `R`-algebra structure on the Zhang twist `ZhangTwist 𝒜 τ` with the same scalar action. -/
noncomputable instance instAlgebraZhangTwist : Algebra R (ZhangTwist 𝒜 τ) :=
  Algebra.ofModule (fun _ _ _ ↦ by simp [zhangTwist_mul_eq_bilinear, map_smul])
    (fun _ _ _ ↦ by simp [zhangTwist_mul_eq_bilinear, map_smul])

/-- The structure map `algebraMap R (ZhangTwist 𝒜 τ)` agrees with `toZhangTwist 𝒜 τ` on `R`. -/
@[simp] theorem algebraMap_zhangTwist_apply (r : R) :
    algebraMap R (ZhangTwist 𝒜 τ) r = toZhangTwist 𝒜 τ (algebraMap R A r) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, toZhangTwist_one]

/-- Unwrapping `algebraMap R (ZhangTwist 𝒜 τ) r` recovers `algebraMap R A r`. -/
@[grind =] theorem ofZhangTwist_algebraMap (r : R) :
    ofZhangTwist 𝒜 τ (algebraMap R (ZhangTwist 𝒜 τ) r) = algebraMap R A r := by
  rw [algebraMap_zhangTwist_apply, ofZhangTwist_toZhangTwist]
end AlgebraAndGrading
section RingInstance
variable {R A I : Type*} [CommRing R] [Ring A] [Algebra R A] [DecidableEq I] [AddMonoid I]
  (𝒜 : I → Submodule R A) (τ : I → (A →ₗ[R] A))
  [DirectSum.Decomposition 𝒜] [SetLike.GradedMonoid 𝒜] [IsZhangTwist 𝒜 τ]
/-- Associative unital ring structure on `ZhangTwist 𝒜 τ` when `A` is a ring over `CommRing R`. -/
noncomputable instance instRingZhangTwist : Ring (ZhangTwist 𝒜 τ) where
  __ := (inferInstance : Semiring (ZhangTwist 𝒜 τ))
  __ := (inferInstance : AddCommGroup (ZhangTwist 𝒜 τ))
  intCast z := toZhangTwist 𝒜 τ z
  intCast_ofNat n := (ofZhangTwist 𝒜 τ).injective (Int.cast_natCast n)
  intCast_negSucc n := (ofZhangTwist 𝒜 τ).injective (Int.cast_negSucc n)
end RingInstance
section Grading
variable {R A I : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  (𝒜 : I → Submodule R A) (τ : I → (A →ₗ[R] A))
/-- Degree-`n` homogeneous `R`-submodule of `ZhangTwist 𝒜 τ`, equal to the image of `𝒜 n`. -/
def zhangTwistPiece (n : I) : Submodule R (ZhangTwist 𝒜 τ) :=
  (𝒜 n).map (toZhangTwist 𝒜 τ).toLinearMap

/-- Definitional formula for `GradedAlgebra.zhangTwistPiece`. -/
theorem zhangTwistPiece_def (n : I) :
    zhangTwistPiece 𝒜 τ n = (𝒜 n).map (toZhangTwist 𝒜 τ).toLinearMap := rfl

/-- Membership in `zhangTwistPiece 𝒜 τ n` holds iff `ofZhangTwist 𝒜 τ x ∈ 𝒜 n`. -/
@[simp, grind =] theorem mem_zhangTwistPiece_iff {n : I} {x : ZhangTwist 𝒜 τ} :
    x ∈ zhangTwistPiece 𝒜 τ n ↔ ofZhangTwist 𝒜 τ x ∈ 𝒜 n :=
  Submodule.mem_map_equiv (p := 𝒜 n) (e := toZhangTwist 𝒜 τ)

/-- `toZhangTwist 𝒜 τ x` belongs to `zhangTwistPiece 𝒜 τ n` iff `x ∈ 𝒜 n`. -/
@[grind =] theorem toZhangTwist_mem_zhangTwistPiece_iff {n : I} {x : A} :
    toZhangTwist 𝒜 τ x ∈ zhangTwistPiece 𝒜 τ n ↔ x ∈ 𝒜 n := mem_zhangTwistPiece_iff 𝒜 τ

/-- Explicit `R`-linear equivalence between the degree-`n` piece of `ZhangTwist 𝒜 τ` and `𝒜 n`. -/
def zhangTwistPieceLinearEquiv (n : I) : zhangTwistPiece 𝒜 τ n ≃ₗ[R] 𝒜 n where
  toFun x := ⟨ofZhangTwist 𝒜 τ x.1, (mem_zhangTwistPiece_iff 𝒜 τ).1 x.2⟩
  invFun x := ⟨toZhangTwist 𝒜 τ x.1, (toZhangTwist_mem_zhangTwistPiece_iff 𝒜 τ).2 x.2⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl

/-- Underlying element of `zhangTwistPieceLinearEquiv 𝒜 τ n x` is `ofZhangTwist 𝒜 τ x`. -/
@[simp, grind =] theorem coe_zhangTwistPieceLinearEquiv_apply (n : I) (x : zhangTwistPiece 𝒜 τ n) :
    (zhangTwistPieceLinearEquiv 𝒜 τ n x : A) = ofZhangTwist 𝒜 τ x := rfl

/-- Underlying element of `(zhangTwistPieceLinearEquiv 𝒜 τ n).symm x` is `toZhangTwist 𝒜 τ x`. -/
@[simp, grind =] theorem coe_zhangTwistPieceLinearEquiv_symm_apply (n : I) (x : 𝒜 n) :
    ((zhangTwistPieceLinearEquiv 𝒜 τ n).symm x : ZhangTwist 𝒜 τ) = toZhangTwist 𝒜 τ x := rfl

/-- Finiteness of homogeneous pieces is preserved under Zhang twisting. -/
theorem finite_zhangTwistPiece_iff (n : I) :
    Module.Finite R (zhangTwistPiece 𝒜 τ n) ↔ Module.Finite R (𝒜 n) :=
  Module.Finite.equiv_iff (zhangTwistPieceLinearEquiv 𝒜 τ n)
section Field
variable {K B J : Type*} [Field K] [Semiring B] [Algebra K B]
  (ℬ : J → Submodule K B) (σ : J → (B →ₗ[K] B)) (n : J)
/-- Over a field `K`, every homogeneous piece of `ZhangTwist` has the same `K`-rank as `ℬ n`. -/
@[simp] theorem rank_zhangTwistPiece_eq :
    Module.rank K (zhangTwistPiece ℬ σ n) = Module.rank K (ℬ n) :=
  (zhangTwistPieceLinearEquiv ℬ σ n).rank_eq

/-- Over a field `K`, every homogeneous piece of `ZhangTwist` has the same `finrank` as `ℬ n`. -/
@[simp] theorem finrank_zhangTwistPiece_eq :
    Module.finrank K (zhangTwistPiece ℬ σ n) = Module.finrank K (ℬ n) :=
  (zhangTwistPieceLinearEquiv ℬ σ n).finrank_eq
end Field
variable [DecidableEq I] [DirectSum.Decomposition 𝒜]
/-- Direct-sum decomposition of `ZhangTwist 𝒜 τ` into its homogeneous pieces `zhangTwistPiece`. -/
noncomputable instance instDecompositionZhangTwistPiece :
    DirectSum.Decomposition (zhangTwistPiece 𝒜 τ) :=
  ((DirectSum.Decomposition.isInternal 𝒜).map_linearEquiv (toZhangTwist 𝒜 τ)).chooseDecomposition

/-- Homogeneous decomposition in `ZhangTwist 𝒜 τ` agrees with that in `A` via `ofZhangTwist`. -/
@[simp] theorem ofZhangTwist_decompose_zhangTwistPiece (x : ZhangTwist 𝒜 τ) (n : I) :
    ofZhangTwist 𝒜 τ (DirectSum.decompose (zhangTwistPiece 𝒜 τ) x n : ZhangTwist 𝒜 τ) =
      (DirectSum.decompose 𝒜 (ofZhangTwist 𝒜 τ x) n : A) :=
  TauCeti.DirectSum.map_decompose_restrict 𝒜 (zhangTwistPiece 𝒜 τ)
    (ofZhangTwist 𝒜 τ).toLinearMap (fun _ _ ↦ mem_zhangTwistPiece_iff 𝒜 τ) n x
variable [AddMonoid I] [SetLike.GradedMonoid 𝒜] [IsZhangTwist 𝒜 τ]
/-- `1` lies in the degree-`0` piece of `ZhangTwist 𝒜 τ`. -/
instance instGradedOneZhangTwistPiece : SetLike.GradedOne (zhangTwistPiece 𝒜 τ) where
  one_mem := (mem_zhangTwistPiece_iff 𝒜 τ).2 SetLike.GradedOne.one_mem

/-- Twisted multiplication respects degrees: `zhangTwistPiece n * zhangTwistPiece m ⊆ n + m`. -/
instance instGradedMulZhangTwistPiece : SetLike.GradedMul (zhangTwistPiece 𝒜 τ) where
  mul_mem {n m} x y hx hy := by
    rw [mem_zhangTwistPiece_iff] at hx hy ⊢
    rw [← toZhangTwist_ofZhangTwist 𝒜 τ x, ← toZhangTwist_ofZhangTwist 𝒜 τ y,
      ofZhangTwist_mul_of_mem 𝒜 τ hx]
    exact SetLike.GradedMul.mul_mem hx (IsZhangTwist.map_mem (𝒜 := 𝒜) (τ := τ) n m hy)

/-- Graded multiplicative monoid instance on `zhangTwistPiece 𝒜 τ`. -/
instance instGradedMonoidZhangTwistPiece : SetLike.GradedMonoid (zhangTwistPiece 𝒜 τ) where

/-- Internal `I`-graded `R`-algebra structure on `ZhangTwist 𝒜 τ`. -/
noncomputable instance instGradedAlgebraZhangTwistPiece : GradedAlgebra (zhangTwistPiece 𝒜 τ) where
end Grading
section AutomorphismTwistingSystems
variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
/-- Iterates `σ ^ n` of a degree-preserving algebra endomorphism form a Zhang twisting system. -/
theorem isZhangTwist_iterate (𝒜 : ℕ → Submodule R A) (σ : A →ₐ[R] A)
    (hσ : ∀ (m : ℕ) {x : A}, x ∈ 𝒜 m → σ x ∈ 𝒜 m) :
    IsZhangTwist 𝒜 (fun n ↦ (σ ^ n).toLinearMap) where
  map_mem n m _ hx := by
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ', AlgHom.coe_toLinearMap, AlgHom.mul_apply]; exact hσ m ih
  zero_eq_id := rfl; map_one n := map_one (σ ^ n)
  cocycle _ _ _ _ _ _ _ := by
    simp only [AlgHom.coe_toLinearMap, map_mul, ← AlgHom.mul_apply, ← pow_add]

private theorem zpow_algEquiv_mem (𝒜 : ℤ → Submodule R A) (σ : A ≃ₐ[R] A)
    (hσ : ∀ (m : ℤ) {x : A}, x ∈ 𝒜 m → σ x ∈ 𝒜 m)
    (hσ_symm : ∀ (m : ℤ) {x : A}, x ∈ 𝒜 m → σ.symm x ∈ 𝒜 m)
    (n m : ℤ) {x : A} (hx : x ∈ 𝒜 m) : (σ ^ n) x ∈ 𝒜 m := by
  induction n using Int.induction_on with
  | zero => simpa using hx
  | succ k ih =>
    rw [show σ ^ ((k : ℤ) + 1) = σ * σ ^ (k : ℤ) by rw [add_comm, zpow_add, zpow_one],
      AlgEquiv.mul_apply]; exact hσ m ih
  | pred k ih =>
    rw [show σ ^ (-(k : ℤ) - 1) = σ⁻¹ * σ ^ (-(k : ℤ)) by
      rw [sub_eq_neg_add (-k : ℤ) 1, zpow_add, zpow_neg_one], AlgEquiv.mul_apply]
    exact hσ_symm m ih

/-- Integer powers `σ ^ n` of a degree-preserving automorphism form an invertible Zhang twist. -/
theorem isInvertibleZhangTwist_zpow (𝒜 : ℤ → Submodule R A) (σ : A ≃ₐ[R] A)
    (hσ : ∀ (m : ℤ) {x : A}, x ∈ 𝒜 m → σ x ∈ 𝒜 m)
    (hσ_symm : ∀ (m : ℤ) {x : A}, x ∈ 𝒜 m → σ.symm x ∈ 𝒜 m) :
    IsInvertibleZhangTwist 𝒜 (fun n ↦ (σ ^ n).toLinearEquiv) where
  map_mem n m _ hx := by exact zpow_algEquiv_mem 𝒜 σ hσ hσ_symm n m hx
  zero_eq_id := rfl; map_one n := map_one (σ ^ n)
  cocycle n m _ y z _ _ := by
    change (σ ^ n) (y * (σ ^ m) z) = (σ ^ n) y * (σ ^ (n + m)) z
    rw [map_mul, zpow_add, AlgEquiv.mul_apply]
  symm_map_mem n m x hx := by
    rw [show ((σ ^ n).toLinearEquiv.symm : A → A) x = (σ ^ (-n)) x by rw [zpow_neg]; rfl]
    exact zpow_algEquiv_mem 𝒜 σ hσ hσ_symm (-n) m hx
end AutomorphismTwistingSystems

/-! ### 3. Inverse Twisting Systems and Domain Permanence -/
section InverseTwist
variable {R A I : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  (𝒜 : I → Submodule R A) (τ : I → (A ≃ₗ[R] A))
local macro "τₗ" : term => `(fun k ↦ LinearEquiv.toLinearMap (τ k))
/-- The inverse family `τ⁻¹` transported to `R`-linear automorphisms of `ZhangTwist 𝒜 τ`. -/
def zhangTwistInv (n : I) : ZhangTwist 𝒜 τₗ ≃ₗ[R] ZhangTwist 𝒜 τₗ :=
  (toZhangTwist 𝒜 τₗ).symm.trans ((τ n).symm.trans (toZhangTwist 𝒜 τₗ))

/-- Definitional formula for `GradedAlgebra.zhangTwistInv`. -/
theorem zhangTwistInv_def (n : I) : zhangTwistInv 𝒜 τ n =
    (toZhangTwist 𝒜 τₗ).symm.trans ((τ n).symm.trans (toZhangTwist 𝒜 τₗ)) := rfl

/-- Evaluation formula for `GradedAlgebra.zhangTwistInv`. -/
@[simp, grind =] theorem zhangTwistInv_apply (n : I) (x : ZhangTwist 𝒜 τₗ) :
    zhangTwistInv 𝒜 τ n x = toZhangTwist 𝒜 τₗ ((τ n).symm (ofZhangTwist 𝒜 τₗ x)) := rfl

/-- Evaluation formula for the inverse of `GradedAlgebra.zhangTwistInv`. -/
@[simp, grind =] theorem zhangTwistInv_symm_apply (n : I) (x : ZhangTwist 𝒜 τₗ) :
    (zhangTwistInv 𝒜 τ n).symm x = toZhangTwist 𝒜 τₗ (τ n (ofZhangTwist 𝒜 τₗ x)) := rfl

/-- Evaluation of `zhangTwistInv 𝒜 τ n` on `toZhangTwist 𝒜 τₗ x`. -/
@[grind =] theorem zhangTwistInv_toZhangTwist (n : I) (x : A) :
    zhangTwistInv 𝒜 τ n (toZhangTwist 𝒜 τₗ x) = toZhangTwist 𝒜 τₗ ((τ n).symm x) := rfl
section InvSystem
variable [DecidableEq I] [AddMonoid I] [DirectSum.Decomposition 𝒜]
  [SetLike.GradedMonoid 𝒜] [IsInvertibleZhangTwist 𝒜 τ]
/-- Underlying `IsZhangTwist` instance of an invertible Zhang twisting system. -/
instance instIsZhangTwistOfInvertible : IsZhangTwist 𝒜 τₗ :=
  IsInvertibleZhangTwist.toIsZhangTwist (𝒜 := 𝒜) (τ := τ)

/-- For an invertible Zhang twist `τ`, `zhangTwistInv 𝒜 τ` is an invertible twist on `A^τ`. -/
theorem isInvertibleZhangTwist_zhangTwistInv :
    IsInvertibleZhangTwist (zhangTwistPiece 𝒜 τₗ) (zhangTwistInv 𝒜 τ) where
  map_mem n m _ hx := (mem_zhangTwistPiece_iff _ _).2 <|
    IsInvertibleZhangTwist.symm_map_mem (𝒜 := 𝒜) (τ := τ) n m ((mem_zhangTwistPiece_iff _ _).1 hx)
  zero_eq_id := LinearMap.ext fun _ ↦ (ofZhangTwist 𝒜 τₗ).injective
    (by simp [IsInvertibleZhangTwist.zero_symm_apply 𝒜 τ])
  map_one n := (ofZhangTwist 𝒜 τₗ).injective (by simp [IsInvertibleZhangTwist.symm_map_one 𝒜 τ])
  cocycle n m p y z hy hz := by
    obtain ⟨y, rfl⟩ := (toZhangTwist 𝒜 τₗ).surjective y
    obtain ⟨z, rfl⟩ := (toZhangTwist 𝒜 τₗ).surjective z
    rw [toZhangTwist_mem_zhangTwistPiece_iff] at hy hz
    have hny := IsInvertibleZhangTwist.symm_map_mem (𝒜 := 𝒜) (τ := τ) n m hy
    have hnmz := IsInvertibleZhangTwist.symm_map_mem (𝒜 := 𝒜) (τ := τ) (n + m) p hz
    refine (ofZhangTwist 𝒜 τₗ).injective ((τ n).injective ?_)
    have hcoc := IsZhangTwist.cocycle (𝒜 := 𝒜) (τ := τₗ) n m p hny hnmz
    change τ n (ofZhangTwist 𝒜 τₗ
        (zhangTwistInv 𝒜 τ n (toZhangTwist 𝒜 τₗ y * zhangTwistInv 𝒜 τ m (toZhangTwist 𝒜 τₗ z)))) =
      τ n (ofZhangTwist 𝒜 τₗ (zhangTwistInv 𝒜 τ n (toZhangTwist 𝒜 τₗ y) *
        zhangTwistInv 𝒜 τ (n + m) (toZhangTwist 𝒜 τₗ z)))
    dsimp at hcoc
    simp only [zhangTwistInv_toZhangTwist, toZhangTwist_mul_of_mem 𝒜 τₗ hy,
      toZhangTwist_mul_of_mem 𝒜 τₗ hny, ofZhangTwist_toZhangTwist, LinearEquiv.coe_toLinearMap]
    rw [(τ n).apply_symm_apply, hcoc, (τ n).apply_symm_apply, (τ (n + m)).apply_symm_apply,
      (τ m).apply_symm_apply]
  symm_map_mem n m _ hx := (mem_zhangTwistPiece_iff _ _).2 <|
    IsZhangTwist.map_mem (𝒜 := 𝒜) (τ := τₗ) n m ((mem_zhangTwistPiece_iff _ _).1 hx)

/-- Typeclass instance for the inverse Zhang twisting system on `ZhangTwist`. -/
instance instIsInvertibleZhangTwistInv :
    IsInvertibleZhangTwist (zhangTwistPiece 𝒜 τₗ) (zhangTwistInv 𝒜 τ) :=
  isInvertibleZhangTwist_zhangTwistInv 𝒜 τ

/-- Degree-preserving `R`-algebra isomorphism `(A^τ)^{τ⁻¹} ≃ₐ[R] A` acting as the identity. -/
noncomputable def zhangTwistSymmAlgEquiv :
    ZhangTwist (zhangTwistPiece 𝒜 τₗ) (fun n ↦ (zhangTwistInv 𝒜 τ n).toLinearMap) ≃ₐ[R] A :=
  let ℬ := zhangTwistPiece 𝒜 τₗ
  let τInv : I → (ZhangTwist 𝒜 τₗ →ₗ[R] ZhangTwist 𝒜 τₗ) :=
    fun n ↦ (zhangTwistInv 𝒜 τ n).toLinearMap
  AlgEquiv.ofLinearEquiv ((ofZhangTwist ℬ τInv).trans (ofZhangTwist 𝒜 τₗ)) rfl fun x y ↦ by
    obtain ⟨x, rfl⟩ := (toZhangTwist ℬ τInv).surjective x
    obtain ⟨y, rfl⟩ := (toZhangTwist ℬ τInv).surjective y
    obtain ⟨x, rfl⟩ := (toZhangTwist 𝒜 τₗ).surjective x
    obtain ⟨y, rfl⟩ := (toZhangTwist 𝒜 τₗ).surjective y
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp [map_zero]
    | @homogeneous n x =>
      simp only [LinearEquiv.trans_apply,
        toZhangTwist_mul_of_mem ℬ τInv ((toZhangTwist_mem_zhangTwistPiece_iff 𝒜 τₗ).2 x.2),
        ofZhangTwist_toZhangTwist]
      change ofZhangTwist 𝒜 τₗ
        (toZhangTwist 𝒜 τₗ (x : A) * zhangTwistInv 𝒜 τ n (toZhangTwist 𝒜 τₗ y)) = (x : A) * y
      rw [zhangTwistInv_toZhangTwist, ofZhangTwist_mul_of_mem 𝒜 τₗ x.2,
        LinearEquiv.coe_toLinearMap, (τ n).apply_symm_apply]
    | add _ _ hx₁ hx₂ => simp only [map_add, add_mul] at hx₁ hx₂ ⊢; rw [hx₁, hx₂]

/-- Evaluation formula for `GradedAlgebra.zhangTwistSymmAlgEquiv`. -/
@[simp, grind =] theorem zhangTwistSymmAlgEquiv_apply
    (x : ZhangTwist (zhangTwistPiece 𝒜 τₗ) (fun n ↦ (zhangTwistInv 𝒜 τ n).toLinearMap)) :
    zhangTwistSymmAlgEquiv 𝒜 τ x = ofZhangTwist 𝒜 τₗ
      (ofZhangTwist (zhangTwistPiece 𝒜 τₗ) (fun n ↦ (zhangTwistInv 𝒜 τ n).toLinearMap) x) := rfl

/-- Evaluation formula for `(GradedAlgebra.zhangTwistSymmAlgEquiv 𝒜 τ).symm`. -/
@[simp, grind =] theorem zhangTwistSymmAlgEquiv_symm_apply (x : A) :
    (zhangTwistSymmAlgEquiv 𝒜 τ).symm x = toZhangTwist (zhangTwistPiece 𝒜 τₗ)
      (fun n ↦ (zhangTwistInv 𝒜 τ n).toLinearMap) (toZhangTwist 𝒜 τₗ x) := rfl

/-- `zhangTwistSymmAlgEquiv` preserves and reflects homogeneous pieces in every degree `n`. -/
theorem zhangTwistSymmAlgEquiv_mem_piece_iff (n : I)
    (x : ZhangTwist (zhangTwistPiece 𝒜 τₗ) (fun n ↦ (zhangTwistInv 𝒜 τ n).toLinearMap)) :
    zhangTwistSymmAlgEquiv 𝒜 τ x ∈ 𝒜 n ↔
      x ∈ zhangTwistPiece (zhangTwistPiece 𝒜 τₗ) (fun m ↦ (zhangTwistInv 𝒜 τ m).toLinearMap) n := by
  rw [mem_zhangTwistPiece_iff, mem_zhangTwistPiece_iff, zhangTwistSymmAlgEquiv_apply]
end InvSystem
end InverseTwist
section DomainPermanence
variable {R A I : Type*} [CommRing R] [Ring A] [Algebra R A]
  [DecidableEq I] [AddCommMonoid I] [LinearOrder I] [IsOrderedCancelAddMonoid I]
  (𝒜 : I → Submodule R A) (τ : I → (A →ₗ[R] A))
  [DirectSum.Decomposition 𝒜] [SetLike.GradedMonoid 𝒜] [IsZhangTwist 𝒜 τ]
/-- Piecewise injective Zhang twists over ordered cancel monoids preserve `NoZeroDivisors`. -/
theorem noZeroDivisors_zhangTwist [NoZeroDivisors A]
    (hτ_inj : ∀ (n m : I) ⦃x : A⦄, x ∈ 𝒜 m → τ n x = 0 → x = 0) :
    NoZeroDivisors (ZhangTwist 𝒜 τ) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    let _ : ∀ (i : I) (x : 𝒜 i), Decidable (x ≠ 0) := fun _ _ ↦ Classical.dec _
    by_contra! h; rcases h with ⟨hx, hy⟩
    have hne {z : ZhangTwist 𝒜 τ} (hz : z ≠ 0) :
        (DirectSum.decompose 𝒜 (ofZhangTwist 𝒜 τ z)).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.2 fun e ↦ hz <| (ofZhangTwist 𝒜 τ).injective <| by
        simpa [e] using (DirectSum.sum_support_decompose 𝒜 (ofZhangTwist 𝒜 τ z)).symm
    let da := DirectSum.decompose 𝒜 (ofZhangTwist 𝒜 τ x)
    let db := DirectSum.decompose 𝒜 (ofZhangTwist 𝒜 τ y)
    let n₀ := da.support.min' (hne hx); let m₀ := db.support.min' (hne hy)
    have ha₀ : (da n₀ : A) ≠ 0 :=
      Submodule.coe_eq_zero.not.2 ((DFinsupp.mem_support_toFun _ _).1 (da.support.min'_mem _))
    have hb₀ : (db m₀ : A) ≠ 0 :=
      Submodule.coe_eq_zero.not.2 ((DFinsupp.mem_support_toFun _ _).1 (db.support.min'_mem _))
    have hp0 : (DirectSum.decompose 𝒜 (∑ n ∈ da.support, ∑ m ∈ db.support,
        (da n : A) * τ n (db m : A)) (n₀ + m₀) : A) = 0 := by
      have hexp : ofZhangTwist 𝒜 τ (x * y) = ∑ n ∈ da.support, ∑ m ∈ db.support,
          (da n : A) * τ n (db m : A) := by
        rw [ofZhangTwist_mul]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        change (da n : A) * τ n (ofZhangTwist 𝒜 τ y) = _
        conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 (ofZhangTwist 𝒜 τ y)]
        rw [map_sum, Finset.mul_sum]
      rw [← hexp, hxy, map_zero, DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero]
    simp only [DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum] at hp0
    have hmem (n m : I) := SetLike.GradedMul.mul_mem (da n).2
      (IsZhangTwist.map_mem (𝒜 := 𝒜) (τ := τ) n m (db m).2)
    rw [Finset.sum_eq_single n₀
        (fun n hn hne' ↦ Finset.sum_eq_zero fun m hm ↦ DirectSum.decompose_of_mem_ne 𝒜 (hmem n m)
          (add_lt_add_of_lt_of_le (lt_of_le_of_ne (Finset.min'_le _ n hn) hne'.symm)
            (Finset.min'_le _ m hm)).ne')
        (fun hn₀ ↦ False.elim (hn₀ (da.support.min'_mem _))),
      Finset.sum_eq_single m₀
        (fun m hm hne' ↦ DirectSum.decompose_of_mem_ne 𝒜 (hmem n₀ m)
          (add_lt_add_right (lt_of_le_of_ne (Finset.min'_le _ m hm) hne'.symm) n₀).ne')
        (fun hm₀ ↦ False.elim (hm₀ (db.support.min'_mem _))),
      DirectSum.decompose_of_mem_same 𝒜 (hmem n₀ m₀)] at hp0
    exact (mul_eq_zero.1 hp0).elim ha₀ (fun h2 ↦ hb₀ (hτ_inj n₀ m₀ (db m₀).2 h2))

/-- Domain permanence of Zhang twists over a linearly ordered cancellative additive monoid `I`. -/
theorem isDomain_zhangTwist [NoZeroDivisors A] [Nontrivial A]
    (hτ_inj : ∀ (n m : I) ⦃x : A⦄, x ∈ 𝒜 m → τ n x = 0 → x = 0) :
    IsDomain (ZhangTwist 𝒜 τ) :=
  let _ : NoZeroDivisors (ZhangTwist 𝒜 τ) := noZeroDivisors_zhangTwist 𝒜 τ hτ_inj
  have : Nontrivial (ZhangTwist 𝒜 τ) := (toZhangTwist 𝒜 τ).symm.toEquiv.nontrivial
  NoZeroDivisors.to_isDomain (ZhangTwist 𝒜 τ)
end DomainPermanence
end GradedAlgebra

/-! ### 4. Zhang's Equivalence of Graded Module Categories -/
namespace TauCeti.GradedModuleCat
open CategoryTheory GradedAlgebra
section ZhangEquiv
universe v uk uA
variable {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A]
variable {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] (τ : ℤ → (A ≃ₗ[k] A))
local macro "τₗ" : term => `(fun n ↦ LinearEquiv.toLinearMap (τ n))
/-- `k`-bilinear twisted action map sending `a ∈ 𝒜 n` and `x ∈ M_p` to `τ (-n - p) a • x`. -/
noncomputable def zhangTwistActionMap (M : GradedModuleCat.{v} 𝒜) :
    ZhangTwist 𝒜 τₗ →ₗ[k] M →ₗ[k] M :=
  (DirectSum.toModule k ℤ (M →ₗ[k] M) fun n ↦
    { toFun := fun a : 𝒜 n ↦ (DirectSum.toModule k ℤ M fun p ↦
          { toFun := fun x : M.grading.piece p ↦ τ (-n - p) (a : A) • (x : M)
            map_add' := fun x₁ x₂ ↦ smul_add _ (x₁ : M) (x₂ : M)
            map_smul' := fun r x ↦ smul_comm _ r (x : M) }).comp
          (DirectSum.decomposeLinearEquiv M.grading.piece).toLinearMap
      map_add' := fun _ _ ↦ M.grading.linearMap_ext fun p x hx ↦ by
        have hdec := DirectSum.decomposeLinearEquiv_apply_coe M.grading.piece p ⟨x, hx⟩
        change DirectSum.toModule k ℤ M _ (DirectSum.decomposeLinearEquiv M.grading.piece x) =
          DirectSum.toModule k ℤ M _ (DirectSum.decomposeLinearEquiv M.grading.piece x) +
            DirectSum.toModule k ℤ M _ (DirectSum.decomposeLinearEquiv M.grading.piece x)
        rw [hdec, DirectSum.toModule_lof, DirectSum.toModule_lof, DirectSum.toModule_lof]
        dsimp; rw [map_add, add_smul]
      map_smul' := fun r _ ↦ M.grading.linearMap_ext fun p x hx ↦ by
        have hdec := DirectSum.decomposeLinearEquiv_apply_coe M.grading.piece p ⟨x, hx⟩
        change DirectSum.toModule k ℤ M _ (DirectSum.decomposeLinearEquiv M.grading.piece x) =
          r • DirectSum.toModule k ℤ M _ (DirectSum.decomposeLinearEquiv M.grading.piece x)
        rw [hdec, DirectSum.toModule_lof, DirectSum.toModule_lof]
        dsimp; rw [map_smul, smul_assoc] }).comp
    ((DirectSum.decomposeLinearEquiv 𝒜).toLinearMap.comp (ofZhangTwist 𝒜 τₗ).toLinearMap)

/-- On homogeneous `a ∈ 𝒜 n` and `x ∈ M.grading.piece p`, `zhangTwistActionMap` gives
`τ (-n - p) a • x`. -/
theorem zhangTwistActionMap_apply_of_mem (M : GradedModuleCat.{v} 𝒜)
    {n p : ℤ} {a : A} (ha : a ∈ 𝒜 n) {x : M} (hx : x ∈ M.grading.piece p) :
    zhangTwistActionMap τ M (toZhangTwist 𝒜 τₗ a) x = τ (-n - p) a • x := by
  change ((DirectSum.toModule k ℤ (M →ₗ[k] M) _) (DirectSum.decomposeLinearEquiv 𝒜 a)) x = _
  rw [DirectSum.decomposeLinearEquiv_apply_coe 𝒜 n ⟨a, ha⟩, DirectSum.toModule_lof]
  change (DirectSum.toModule k ℤ M _) (DirectSum.decomposeLinearEquiv M.grading.piece x) = _
  rw [DirectSum.decomposeLinearEquiv_apply_coe M.grading.piece p ⟨x, hx⟩, DirectSum.toModule_lof]
  rfl

private def moduleToLinearAction {B : Type*} [Ring B] [Algebra k B] {M : Type v} [AddCommGroup M]
    [Module k M] (inst : Module B M) (ht : @IsScalarTower k B M _ inst.toSMul _) :
    B →ₗ[k] M →ₗ[k] M :=
  let _ : Module B M := inst; have : IsScalarTower k B M := ht
  { toFun := fun c ↦
      { toFun := fun y ↦ c • y, map_add' := smul_add c, map_smul' := fun r y ↦ by
          dsimp
          rw [← algebraMap_smul B r y, ← mul_smul, ← Algebra.commutes, mul_smul, algebraMap_smul] }
    map_add' := fun c₁ c₂ ↦ LinearMap.ext fun y ↦ add_smul c₁ c₂ y
    map_smul' := fun r c ↦ LinearMap.ext fun y ↦ smul_assoc r c y }
variable [IsInvertibleZhangTwist 𝒜 τ]
private theorem zhangTwistActionMap_one (M : GradedModuleCat.{v} 𝒜) :
    zhangTwistActionMap τ M 1 = LinearMap.id :=
  M.grading.linearMap_ext fun p y hy ↦ by
    change zhangTwistActionMap τ M (toZhangTwist 𝒜 τₗ 1) y = y
    rw [zhangTwistActionMap_apply_of_mem τ M SetLike.GradedOne.one_mem hy,
      show τ (-0 - p) 1 = 1 from IsZhangTwist.map_one_apply 𝒜 τₗ (-0 - p), one_smul]

private theorem zhangTwistActionMap_mul (M : GradedModuleCat.{v} 𝒜) (a b : ZhangTwist 𝒜 τₗ) :
    zhangTwistActionMap τ M (a * b) =
      (zhangTwistActionMap τ M a).comp (zhangTwistActionMap τ M b) := by
  obtain ⟨a, rfl⟩ := (toZhangTwist 𝒜 τₗ).surjective a
  obtain ⟨b, rfl⟩ := (toZhangTwist 𝒜 τₗ).surjective b
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp [map_zero]
  | @homogeneous n a =>
    induction b using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp [map_zero]
    | @homogeneous m b =>
      refine M.grading.linearMap_ext fun p y hy ↦ ?_
      have hab := SetLike.GradedMul.mul_mem a.2 (IsZhangTwist.map_mem (𝒜 := 𝒜) (τ := τₗ) n m b.2)
      have hby := SetLike.GradedSMul.smul_mem
        (IsZhangTwist.map_mem (𝒜 := 𝒜) (τ := τₗ) (-m - p) m b.2) hy
      dsimp at hab hby
      rw [toZhangTwist_mul_of_mem 𝒜 τₗ a.2]
      change zhangTwistActionMap τ M (toZhangTwist 𝒜 τₗ ((a : A) * τ n (b : A))) y =
        zhangTwistActionMap τ M (toZhangTwist 𝒜 τₗ (a : A))
          (zhangTwistActionMap τ M (toZhangTwist 𝒜 τₗ (b : A)) y)
      rw [zhangTwistActionMap_apply_of_mem τ M hab hy,
        zhangTwistActionMap_apply_of_mem τ M b.2 hy, zhangTwistActionMap_apply_of_mem τ M a.2 hby]
      have hcoc := IsZhangTwist.cocycle (𝒜 := 𝒜) (τ := τₗ) (-(n + m) - p) n m a.2 b.2
      dsimp at hcoc
      rw [hcoc, show -(n + m) - p + n = -m - p by omega,
        show -n - (m + p) = -(n + m) - p by omega, mul_smul]
    | add _ _ hb₁ hb₂ =>
      simp only [map_add, mul_add, LinearMap.comp_add] at hb₁ hb₂ ⊢; rw [hb₁, hb₂]
  | add _ _ ha₁ ha₂ =>
    simp only [map_add, add_mul, LinearMap.add_comp] at ha₁ ha₂ ⊢; rw [ha₁, ha₂]

/-- `k`-algebra homomorphism from `ZhangTwist 𝒜 τ` into `Module.End k M` defining `M^τ`. -/
noncomputable def zhangTwistActionAlgHom (M : GradedModuleCat.{v} 𝒜) :
    ZhangTwist 𝒜 τₗ →ₐ[k] Module.End k M :=
  AlgHom.ofLinearMap (zhangTwistActionMap τ M)
    (by exact zhangTwistActionMap_one τ M) (by exact zhangTwistActionMap_mul τ M)

/-- Left `ZhangTwist 𝒜 τ`-module structure on `M` with `a •_τ x = τ (-n - p) a • x`. -/
@[instance_reducible] noncomputable def zhangTwistModule (M : GradedModuleCat.{v} 𝒜) :
    Module (ZhangTwist 𝒜 τₗ) M :=
  Module.compHom M (zhangTwistActionAlgHom τ M).toRingHom

/-- Uniqueness of the `k`-compatible `A^τ`-module action `a •_τ x = τ (-n - p) a • x`. -/
theorem zhangTwistModule_unique (M : GradedModuleCat.{v} 𝒜)
    (inst₁ inst₂ : Module (ZhangTwist 𝒜 τₗ) M)
    (ht₁ : @IsScalarTower k (ZhangTwist 𝒜 τₗ) M _ inst₁.toSMul _)
    (ht₂ : @IsScalarTower k (ZhangTwist 𝒜 τₗ) M _ inst₂.toSMul _)
    (h₁ : ∀ (n p : ℤ) {a : A} (_ : a ∈ 𝒜 n) {x : M} (_ : x ∈ M.grading.piece p),
      @SMul.smul _ M inst₁.toSMul (toZhangTwist 𝒜 τₗ a) x = τ (-n - p) a • x)
    (h₂ : ∀ (n p : ℤ) {a : A} (_ : a ∈ 𝒜 n) {x : M} (_ : x ∈ M.grading.piece p),
      @SMul.smul _ M inst₂.toSMul (toZhangTwist 𝒜 τₗ a) x = τ (-n - p) a • x) : inst₁ = inst₂ := by
  refine Module.ext' inst₁ inst₂ fun b x ↦ ?_
  have hcomp : (moduleToLinearAction (k := k) inst₁ ht₁).comp (toZhangTwist 𝒜 τₗ).toLinearMap =
      (moduleToLinearAction (k := k) inst₂ ht₂).comp (toZhangTwist 𝒜 τₗ).toLinearMap :=
    DirectSum.decompose_lhom_ext 𝒜 fun n ↦ LinearMap.ext fun ⟨_, ha⟩ ↦
      M.grading.linearMap_ext fun p _ hy ↦ (h₁ n p ha hy).trans (h₂ n p ha hy).symm
  obtain ⟨a, rfl⟩ := (toZhangTwist 𝒜 τₗ).surjective b
  exact DFunLike.congr_fun (DFunLike.congr_fun hcomp a) x

/-- Zhang-twisted `ℤ`-graded left `A^τ`-module `M^τ` sharing the `k`-module and pieces of `M`. -/
noncomputable abbrev zhangTwistGradedModuleObj (M : GradedModuleCat.{v} 𝒜) :
    GradedModuleCat.{v} (zhangTwistPiece 𝒜 τₗ) :=
  let _ : Module (ZhangTwist 𝒜 τₗ) M := zhangTwistModule τ M
  have : IsScalarTower k (ZhangTwist 𝒜 τₗ) M :=
    ⟨fun r b x ↦ DFunLike.congr_fun ((zhangTwistActionMap τ M).map_smul r b) x⟩
  { carrier := M, grading := M.grading,
    gradedSMul := ⟨fun {n p} b x hb hx ↦ by
      obtain ⟨a, rfl⟩ := (toZhangTwist 𝒜 τₗ).surjective b
      rw [toZhangTwist_mem_zhangTwistPiece_iff] at hb
      change zhangTwistActionMap τ M (toZhangTwist 𝒜 τₗ a) x ∈ M.grading.piece (n + p)
      rw [zhangTwistActionMap_apply_of_mem τ M hb hx]
      exact SetLike.GradedSMul.smul_mem
        (IsZhangTwist.map_mem (𝒜 := 𝒜) (τ := τₗ) (-n - p) n hb) hx⟩ }

/-- Homogeneous pieces of `zhangTwistGradedModuleObj τ M` coincide with those of `M`. -/
theorem zhangTwistGradedModuleObj_piece (M : GradedModuleCat.{v} 𝒜) (p : ℤ) :
    (zhangTwistGradedModuleObj τ M).grading.piece p = M.grading.piece p := rfl

/-- Scalar action of homogeneous `a ∈ 𝒜 n` on `x ∈ M_p` in `zhangTwistGradedModuleObj τ M`. -/
theorem zhangTwistGradedModuleObj_smul_of_mem (M : GradedModuleCat.{v} 𝒜)
    {n p : ℤ} {a : A} (ha : a ∈ 𝒜 n) (x : zhangTwistGradedModuleObj τ M)
    (hx : (x : M) ∈ M.grading.piece p) :
    ((toZhangTwist 𝒜 τₗ a • x : zhangTwistGradedModuleObj τ M) : M) = τ (-n - p) a • (x : M) :=
  zhangTwistActionMap_apply_of_mem τ M ha hx

/-- Every degree-zero `A`-linear map `f : M ⟶ N` is `ZhangTwist 𝒜 τ`-linear from `M^τ` to `N^τ`. -/
noncomputable def zhangTwistLinearMap {M N : GradedModuleCat.{v} 𝒜} (f : M ⟶ N) :
    zhangTwistGradedModuleObj τ M →ₗ[ZhangTwist 𝒜 τₗ] zhangTwistGradedModuleObj τ N where
  toFun := f.hom; map_add' := f.hom.map_add
  map_smul' b x := by
    let fk : M →ₗ[k] N := f.hom.restrictScalars k
    have heq : ((LinearMap.llcomp k M M N fk).comp (zhangTwistActionMap τ M)).comp
          (toZhangTwist 𝒜 τₗ).toLinearMap =
        ((LinearMap.llcomp k M N N).flip fk ∘ₗ zhangTwistActionMap τ N).comp
          (toZhangTwist 𝒜 τₗ).toLinearMap :=
      DirectSum.decompose_lhom_ext 𝒜 fun n ↦ LinearMap.ext fun ⟨_, ha⟩ ↦
        M.grading.linearMap_ext fun p _ hy ↦ by
          dsimp [fk]
          rw [zhangTwistActionMap_apply_of_mem τ M ha hy, f.hom.map_smul,
            zhangTwistActionMap_apply_of_mem τ N ha (GradedModuleCat.map_mem f hy)]
    obtain ⟨a, rfl⟩ := (toZhangTwist 𝒜 τₗ).surjective b
    exact DFunLike.congr_fun (DFunLike.congr_fun heq a) x

/-- Evaluation formula for `TauCeti.GradedModuleCat.zhangTwistLinearMap`. -/
@[simp, grind =] theorem zhangTwistLinearMap_apply {M N : GradedModuleCat.{v} 𝒜} (f : M ⟶ N)
    (x : zhangTwistGradedModuleObj τ M) : (zhangTwistLinearMap τ f x : N) = f.hom x := rfl

/-- The `k`-linear Zhang twist functor `(-)^τ : GradedModuleCat 𝒜 ⥤ GradedModuleCat (A^τ)`. -/
noncomputable def zhangTwistGradedModuleFunctor :
    GradedModuleCat.{v} 𝒜 ⥤ GradedModuleCat.{v} (zhangTwistPiece 𝒜 τₗ) where
  obj := zhangTwistGradedModuleObj τ
  map f := ofHom (zhangTwistLinearMap τ f) (LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by
    rw [add_zero]; exact GradedModuleCat.map_mem f hx)

/-- Object action of `zhangTwistGradedModuleFunctor τ` is `zhangTwistGradedModuleObj τ`. -/
@[simp, grind =] theorem zhangTwistGradedModuleFunctor_obj (M : GradedModuleCat.{v} 𝒜) :
    (zhangTwistGradedModuleFunctor.{v} τ).obj M = zhangTwistGradedModuleObj τ M := rfl

/-- Underlying linear map of `(zhangTwistGradedModuleFunctor τ).map f` is `zhangTwistLinearMap`. -/
@[simp, grind =] theorem zhangTwistGradedModuleFunctor_map_hom {M N : GradedModuleCat.{v} 𝒜}
    (f : M ⟶ N) : ((zhangTwistGradedModuleFunctor.{v} τ).map f).hom = zhangTwistLinearMap τ f := rfl

/-- Evaluation of `(zhangTwistGradedModuleFunctor τ).map f` agrees with `f.hom`. -/
theorem zhangTwistGradedModuleFunctor_map_apply {M N : GradedModuleCat.{v} 𝒜}
    (f : M ⟶ N) (x : zhangTwistGradedModuleObj τ M) :
    (((zhangTwistGradedModuleFunctor.{v} τ).map f).hom x : N) = f.hom x := rfl

include 𝒜 in
/-- Additivity of `zhangTwistGradedModuleFunctor`. -/
instance instAdditiveZhangTwistGradedModuleFunctor :
    (zhangTwistGradedModuleFunctor.{v} (𝒜 := 𝒜) τ).Additive := ⟨by intros; ext; rfl⟩

include 𝒜 in
/-- `k`-linearity of `zhangTwistGradedModuleFunctor`. -/
instance instLinearZhangTwistGradedModuleFunctor :
    (zhangTwistGradedModuleFunctor.{v} (𝒜 := 𝒜) τ).Linear k := ⟨by intros; ext; rfl⟩

/-- Quasi-inverse object assignment transporting `N^{τ⁻¹}` back along `(A^τ)^{τ⁻¹} ≃ₐ[k] A`. -/
noncomputable abbrev zhangTwistGradedModuleInverseObj
    (N : GradedModuleCat.{v} (zhangTwistPiece 𝒜 τₗ)) : GradedModuleCat.{v} 𝒜 :=
  let e := (zhangTwistSymmAlgEquiv 𝒜 τ).symm
  let N' := zhangTwistGradedModuleObj (𝒜 := zhangTwistPiece 𝒜 τₗ) (zhangTwistInv 𝒜 τ) N
  let _ : Module A N' := Module.compHom N' e.toRingHom
  have : IsScalarTower k A N' :=
    ⟨fun r a y ↦ by change e (r • a) • y = r • (e a • y); rw [map_smul, smul_assoc]⟩
  { carrier := N', grading := N'.grading,
    gradedSMul := ⟨fun {n _} a _ ha hy ↦ N'.gradedSMul.smul_mem
      ((zhangTwistSymmAlgEquiv_mem_piece_iff 𝒜 τ n (e a)).1 (by simpa [e] using ha)) hy⟩ }

/-- Quasi-inverse functor `(-)^{τ⁻¹}` from graded `A^τ`-modules back to graded `A`-modules. -/
noncomputable def zhangTwistGradedModuleInverseFunctor :
    GradedModuleCat.{v} (zhangTwistPiece 𝒜 τₗ) ⥤ GradedModuleCat.{v} 𝒜 where
  obj := zhangTwistGradedModuleInverseObj τ
  map {M N} g :=
    let g' := zhangTwistLinearMap (𝒜 := zhangTwistPiece 𝒜 τₗ) (zhangTwistInv 𝒜 τ) g
    ofHom (M := zhangTwistGradedModuleInverseObj τ M) (N := zhangTwistGradedModuleInverseObj τ N)
      { toFun := g', map_add' := g'.map_add,
        map_smul' := fun a x ↦ g'.map_smul ((zhangTwistSymmAlgEquiv 𝒜 τ).symm a) x }
      (LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by
        rw [add_zero]; exact GradedModuleCat.map_mem g hx)

private theorem zhangTwistGradedModule_unit_smul (M : GradedModuleCat.{v} 𝒜) (a : A) (x : M) :
    zhangTwistActionMap (𝒜 := zhangTwistPiece 𝒜 τₗ) (zhangTwistInv 𝒜 τ)
        (zhangTwistGradedModuleObj τ M) ((zhangTwistSymmAlgEquiv 𝒜 τ).symm a) x = a • x := by
  let ℬ := zhangTwistPiece 𝒜 τₗ; let τInv := zhangTwistInv 𝒜 τ
  let M₁ := zhangTwistGradedModuleObj τ M
  have heq : (zhangTwistActionMap (𝒜 := ℬ) τInv M₁).comp
        (zhangTwistSymmAlgEquiv 𝒜 τ).symm.toLinearMap =
      moduleToLinearAction (k := k) (inferInstance : Module A M) inferInstance :=
    DirectSum.decompose_lhom_ext 𝒜 fun n ↦ LinearMap.ext fun ⟨c, hc⟩ ↦
      M.grading.linearMap_ext fun p y hy ↦ by
        dsimp [moduleToLinearAction]
        change zhangTwistActionMap (𝒜 := ℬ) τInv M₁
          (toZhangTwist ℬ (fun m ↦ (τInv m).toLinearMap) (toZhangTwist 𝒜 τₗ c)) y = c • y
        rw [zhangTwistActionMap_apply_of_mem (𝒜 := ℬ) τInv M₁
          ((toZhangTwist_mem_zhangTwistPiece_iff 𝒜 τₗ).2 hc) hy]
        change zhangTwistActionMap τ M (zhangTwistInv 𝒜 τ (-n - p) (toZhangTwist 𝒜 τₗ c)) y = c • y
        rw [zhangTwistInv_toZhangTwist, zhangTwistActionMap_apply_of_mem τ M
          (IsInvertibleZhangTwist.symm_map_mem (𝒜 := 𝒜) (τ := τ) (-n - p) n hc) hy,
          (τ (-n - p)).apply_symm_apply]
  exact DFunLike.congr_fun (DFunLike.congr_fun heq a) x

private theorem zhangTwistGradedModule_counit_smul
    (N : GradedModuleCat.{v} (zhangTwistPiece 𝒜 τₗ)) (b : ZhangTwist 𝒜 τₗ) (x : N) :
    zhangTwistActionMap τ (zhangTwistGradedModuleInverseObj τ N) b x = b • x := by
  let ℬ := zhangTwistPiece 𝒜 τₗ; let τInv := zhangTwistInv 𝒜 τ
  have heq : (zhangTwistActionMap τ (zhangTwistGradedModuleInverseObj τ N)).comp
        (toZhangTwist 𝒜 τₗ).toLinearMap =
      (moduleToLinearAction (k := k) (inferInstance : Module (ZhangTwist 𝒜 τₗ) N)
        inferInstance).comp (toZhangTwist 𝒜 τₗ).toLinearMap :=
    DirectSum.decompose_lhom_ext 𝒜 fun n ↦ LinearMap.ext fun ⟨c, hc⟩ ↦
      N.grading.linearMap_ext fun p y hy ↦ by
        dsimp [moduleToLinearAction]
        have htcB : toZhangTwist 𝒜 τₗ (τ (-n - p) c) ∈ ℬ n :=
          (toZhangTwist_mem_zhangTwistPiece_iff 𝒜 τₗ).2
            (IsZhangTwist.map_mem (𝒜 := 𝒜) (τ := τₗ) (-n - p) n hc)
        rw [zhangTwistActionMap_apply_of_mem τ (zhangTwistGradedModuleInverseObj τ N) hc hy]
        change zhangTwistActionMap (𝒜 := ℬ) τInv N
            (toZhangTwist ℬ (fun m ↦ (τInv m).toLinearMap) (toZhangTwist 𝒜 τₗ (τ (-n - p) c))) y =
          toZhangTwist 𝒜 τₗ c • y
        rw [zhangTwistActionMap_apply_of_mem (𝒜 := ℬ) τInv N htcB hy]
        change zhangTwistInv 𝒜 τ (-n - p) (toZhangTwist 𝒜 τₗ (τ (-n - p) c)) • y =
          toZhangTwist 𝒜 τₗ c • y
        rw [zhangTwistInv_toZhangTwist, (τ (-n - p)).symm_apply_apply]
  obtain ⟨c, rfl⟩ := (toZhangTwist 𝒜 τₗ).surjective b
  exact DFunLike.congr_fun (DFunLike.congr_fun heq c) x

/-- **Zhang's Equivalence of Graded Module Categories**: `k`-linear equivalence
`GradedModuleCat 𝒜 ≌ GradedModuleCat (zhangTwistPiece 𝒜 τ')` preserving homogeneous pieces. -/
noncomputable def zhangTwistGradedModuleEquiv :
    GradedModuleCat.{v} 𝒜 ≌ GradedModuleCat.{v} (zhangTwistPiece 𝒜 τₗ) where
  functor := zhangTwistGradedModuleFunctor.{v} τ
  inverse := zhangTwistGradedModuleInverseFunctor.{v} τ
  unitIso := NatIso.ofComponents (fun M ↦ isoMk
    { toFun := id, invFun := id, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun a x ↦ by exact (zhangTwistGradedModule_unit_smul τ M a x).symm,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } fun _ _ ↦ Iff.rfl) fun _ ↦ by ext; rfl
  counitIso := NatIso.ofComponents (fun N ↦ isoMk
    { toFun := id, invFun := id, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun b x ↦ by exact zhangTwistGradedModule_counit_smul τ N b x,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } fun _ _ ↦ Iff.rfl) fun _ ↦ by ext; rfl
  functor_unitIso_comp _ := by ext; rfl

/-- The forward functor of `zhangTwistGradedModuleEquiv τ` is `zhangTwistGradedModuleFunctor τ`. -/
@[simp, grind =] theorem zhangTwistGradedModuleEquiv_functor :
    (zhangTwistGradedModuleEquiv.{v} (𝒜 := 𝒜) τ).functor =
      zhangTwistGradedModuleFunctor.{v} (𝒜 := 𝒜) τ := rfl

/-- The inverse functor of `zhangTwistGradedModuleEquiv τ` is the quasi-inverse functor. -/
@[simp, grind =] theorem zhangTwistGradedModuleEquiv_inverse :
    (zhangTwistGradedModuleEquiv.{v} (𝒜 := 𝒜) τ).inverse =
      zhangTwistGradedModuleInverseFunctor.{v} (𝒜 := 𝒜) τ := rfl

/-- The forward functor of `zhangTwistGradedModuleEquiv τ` preserves all homogeneous pieces. -/
theorem zhangTwistGradedModuleEquiv_functor_piece (M : GradedModuleCat.{v} 𝒜) (p : ℤ) :
    ((zhangTwistGradedModuleEquiv.{v} τ).functor.obj M).grading.piece p = M.grading.piece p := rfl

/-- The inverse functor of `zhangTwistGradedModuleEquiv τ` preserves all homogeneous pieces. -/
theorem zhangTwistGradedModuleEquiv_inverse_piece
    (N : GradedModuleCat.{v} (zhangTwistPiece 𝒜 τₗ)) (p : ℤ) :
    ((zhangTwistGradedModuleEquiv.{v} τ).inverse.obj N).grading.piece p = N.grading.piece p := rfl

include 𝒜 in
/-- Additivity of the quasi-inverse `zhangTwistGradedModuleInverseFunctor`. -/
instance instAdditiveZhangTwistGradedModuleInverseFunctor :
    (zhangTwistGradedModuleInverseFunctor.{v} (𝒜 := 𝒜) τ).Additive := ⟨by intros; ext; rfl⟩

include 𝒜 in
/-- `k`-linearity of the quasi-inverse `zhangTwistGradedModuleInverseFunctor`. -/
instance instLinearZhangTwistGradedModuleInverseFunctor :
    (zhangTwistGradedModuleInverseFunctor.{v} (𝒜 := 𝒜) τ).Linear k := ⟨by intros; ext; rfl⟩
end ZhangEquiv
end TauCeti.GradedModuleCat

/-! ### 5. Quantum Projective Coordinate Algebras and Non-Vacuity Witnesses -/
namespace GradedAlgebra
section QuantumProjCoord
section CommSemiring
variable {R : Type*} [CommSemiring R] {d : ℕ}
local macro "P" : term => `(MvPolynomial (Fin (d + 1)) R)
local macro "𝒜ₚ" : term => `(MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R)
/-- Degree-preserving `R`-algebra automorphism of `R[X_0, ..., X_d]` scaling `X_j ↦ q_j • X_j`. -/
noncomputable def mvPolynomialScaleAlgEquiv (q : Fin (d + 1) → Rˣ) : P ≃ₐ[R] P :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval fun j ↦ ((q j : R) • MvPolynomial.X j : P))
    (MvPolynomial.aeval fun j ↦ (((q j)⁻¹ : Rˣ) : R) • (MvPolynomial.X j : P))
    (by ext j; simp [MvPolynomial.aeval_X, smul_smul])
    (by ext j; simp [MvPolynomial.aeval_X, smul_smul])
local macro "τₚ" q:term:max : term =>
  `(fun n ↦ AlgHom.toLinearMap (AlgEquiv.toAlgHom (mvPolynomialScaleAlgEquiv $q) ^ n))
/-- Definitional algebra homomorphism formula for `GradedAlgebra.mvPolynomialScaleAlgEquiv`. -/
theorem mvPolynomialScaleAlgEquiv_def (q : Fin (d + 1) → Rˣ) :
    (mvPolynomialScaleAlgEquiv q).toAlgHom =
      MvPolynomial.aeval fun j ↦ ((q j : R) • MvPolynomial.X j : P) := rfl

/-- Action of `mvPolynomialScaleAlgEquiv q` on the variable `MvPolynomial.X j`. -/
@[simp, grind =] theorem mvPolynomialScaleAlgEquiv_X (q : Fin (d + 1) → Rˣ) (j : Fin (d + 1)) :
    mvPolynomialScaleAlgEquiv q (MvPolynomial.X j) = (q j : R) • MvPolynomial.X j := by
  change (MvPolynomial.aeval _) (MvPolynomial.X j) = _; rw [MvPolynomial.aeval_X]

/-- Action of `(mvPolynomialScaleAlgEquiv q).symm` on the variable `MvPolynomial.X j`. -/
@[simp, grind =] theorem mvPolynomialScaleAlgEquiv_symm_X (q : Fin (d + 1) → Rˣ) (j : Fin (d + 1)) :
    (mvPolynomialScaleAlgEquiv q).symm (MvPolynomial.X j) =
      (((q j)⁻¹ : Rˣ) : R) • MvPolynomial.X j := by
  change (MvPolynomial.aeval _) (MvPolynomial.X j) = _; rw [MvPolynomial.aeval_X]

/-- At unit scaling parameter `1`, `mvPolynomialScaleAlgEquiv 1` is the identity equivalence. -/
@[simp] theorem mvPolynomialScaleAlgEquiv_one :
    mvPolynomialScaleAlgEquiv (1 : Fin (d + 1) → Rˣ) = AlgEquiv.refl := by
  have hhom : (mvPolynomialScaleAlgEquiv (1 : Fin (d + 1) → Rˣ)).toAlgHom = AlgHom.id R _ :=
    MvPolynomial.algHom_ext fun j ↦ by
      change mvPolynomialScaleAlgEquiv (1 : Fin (d + 1) → Rˣ) (MvPolynomial.X j) = MvPolynomial.X j
      rw [mvPolynomialScaleAlgEquiv_X, Pi.one_apply, Units.val_one, one_smul]
  exact AlgEquiv.ext fun p ↦ DFunLike.congr_fun hhom p

/-- `mvPolynomialScaleAlgEquiv q` preserves every homogeneous degree-`m` submodule. -/
theorem mvPolynomialScaleAlgEquiv_mem_homogeneousSubmodule (q : Fin (d + 1) → Rˣ) (m : ℕ) {p : P}
    (hp : p ∈ 𝒜ₚ m) : mvPolynomialScaleAlgEquiv q p ∈ 𝒜ₚ m := by
  rw [MvPolynomial.mem_homogeneousSubmodule] at hp ⊢
  have hg (j : Fin (d + 1)) : MvPolynomial.IsHomogeneous ((q j : R) • MvPolynomial.X j : P) 1 := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]; exact MvPolynomial.isHomogeneous_C_mul_X _ j
  change MvPolynomial.IsHomogeneous
    ((MvPolynomial.aeval fun j ↦ ((q j : R) • MvPolynomial.X j : P)) p) m
  simpa only [one_mul] using hp.aeval _ hg

/-- Iterates of `mvPolynomialScaleAlgEquiv q` form a Zhang twisting system on `R[X_0, ..., X_d]`. -/
theorem isZhangTwist_mvPolynomialScale (q : Fin (d + 1) → Rˣ) : IsZhangTwist 𝒜ₚ (τₚ q) :=
  isZhangTwist_iterate _ _ (mvPolynomialScaleAlgEquiv_mem_homogeneousSubmodule q)

/-- Zhang twisting system instance for `mvPolynomialScaleAlgEquiv q`. -/
instance instIsZhangTwistMvPolynomialScale (q : Fin (d + 1) → Rˣ) : IsZhangTwist 𝒜ₚ (τₚ q) :=
  isZhangTwist_mvPolynomialScale q
attribute [local instance] MvPolynomial.gradedAlgebra
variable (R) in
/-- Quantum projective coordinate algebra `R_q[X_0, ..., X_d]` twisting `R[X_0, ..., X_d]`. -/
abbrev QuantumProjCoord (q : Fin (d + 1) → Rˣ) : Type _ := ZhangTwist 𝒜ₚ (τₚ q)

/-- Semiring structure on `QuantumProjCoord R q`. -/
noncomputable instance instSemiringQuantumProjCoord (q : Fin (d + 1) → Rˣ) :
    Semiring (QuantumProjCoord R q) :=
  inferInstanceAs (Semiring (ZhangTwist 𝒜ₚ (τₚ q)))

/-- `R`-algebra structure on `QuantumProjCoord R q`. -/
noncomputable instance instAlgebraQuantumProjCoord (q : Fin (d + 1) → Rˣ) :
    Algebra R (QuantumProjCoord R q) :=
  inferInstanceAs (Algebra R (ZhangTwist 𝒜ₚ (τₚ q)))

/-- Direct-sum decomposition of `QuantumProjCoord R q` into homogeneous pieces. -/
noncomputable instance instDecompositionQuantumProjCoord (q : Fin (d + 1) → Rˣ) :
    DirectSum.Decomposition (zhangTwistPiece 𝒜ₚ (τₚ q)) := inferInstance

/-- Internal `ℕ`-graded `R`-algebra structure on `QuantumProjCoord R q`. -/
noncomputable instance instGradedAlgebraQuantumProjCoord (q : Fin (d + 1) → Rˣ) :
    GradedAlgebra (zhangTwistPiece 𝒜ₚ (τₚ q)) := inferInstance

/-- Canonical `R`-linear equivalence from `R[X_0, ..., X_d]` to `QuantumProjCoord R q`. -/
noncomputable abbrev toQuantumProjCoord (q : Fin (d + 1) → Rˣ) : P ≃ₗ[R] QuantumProjCoord R q :=
  toZhangTwist 𝒜ₚ (τₚ q)

/-- Canonical `R`-linear equivalence from `QuantumProjCoord R q` back to `R[X_0, ..., X_d]`. -/
noncomputable abbrev ofQuantumProjCoord (q : Fin (d + 1) → Rˣ) : QuantumProjCoord R q ≃ₗ[R] P :=
  ofZhangTwist 𝒜ₚ (τₚ q)

/-- Coordinate generator `X_i` inside `QuantumProjCoord R q`. -/
noncomputable def quantumProjVar (q : Fin (d + 1) → Rˣ) (i : Fin (d + 1)) : QuantumProjCoord R q :=
  toQuantumProjCoord q (MvPolynomial.X i)

/-- Definitional formula for `GradedAlgebra.quantumProjVar`. -/
theorem quantumProjVar_def (q : Fin (d + 1) → Rˣ) (i : Fin (d + 1)) :
    quantumProjVar q i = toQuantumProjCoord q (MvPolynomial.X i) := rfl

/-- Unwrapping `quantumProjVar q i` via `ofQuantumProjCoord q` yields `MvPolynomial.X i`. -/
@[simp, grind =] theorem ofQuantumProjCoord_quantumProjVar (q : Fin (d + 1) → Rˣ)
    (i : Fin (d + 1)) : ofQuantumProjCoord q (quantumProjVar q i) = MvPolynomial.X i := rfl

/-- Twisted product of coordinate generators: `X_i *_τ X_j = q_j • (X_i * X_j)`. -/
@[simp] theorem ofQuantumProjCoord_quantumProjVar_mul (q : Fin (d + 1) → Rˣ) (i j : Fin (d + 1)) :
    ofQuantumProjCoord q (quantumProjVar q i * quantumProjVar q j) =
      (q j : R) • (MvPolynomial.X i * MvPolynomial.X j) := by
  rw [quantumProjVar, quantumProjVar,
    ofZhangTwist_mul_of_mem _ _ (MvPolynomial.isHomogeneous_X R i : (MvPolynomial.X i : P) ∈ 𝒜ₚ 1)]
  simp only [pow_one, AlgHom.coe_toLinearMap]
  change MvPolynomial.X i * mvPolynomialScaleAlgEquiv q (MvPolynomial.X j) = _
  rw [mvPolynomialScaleAlgEquiv_X, mul_smul_comm]

/-- In `QuantumProjCoord R q`, `X_i *_τ X_j = q_j • toQuantumProjCoord (X_i * X_j)`. -/
theorem quantumProjVar_mul (q : Fin (d + 1) → Rˣ) (i j : Fin (d + 1)) :
    quantumProjVar q i * quantumProjVar q j =
      (q j : R) • toQuantumProjCoord q (MvPolynomial.X i * MvPolynomial.X j) :=
  (ofQuantumProjCoord q).injective <| by
    rw [ofQuantumProjCoord_quantumProjVar_mul, map_smul, ofZhangTwist_toZhangTwist]

/-- Quantum commutation relation: whenever `q i = 1`, `X_i *_τ X_j = q_j • (X_j *_τ X_i)`. -/
theorem quantumProjVar_comm_of_eq_one (q : Fin (d + 1) → Rˣ) {i : Fin (d + 1)} (hi : q i = 1)
    (j : Fin (d + 1)) :
    quantumProjVar q i * quantumProjVar q j =
      (q j : R) • (quantumProjVar q j * quantumProjVar q i) :=
  (ofQuantumProjCoord q).injective <| by
    rw [ofQuantumProjCoord_quantumProjVar_mul, map_smul,
      ofQuantumProjCoord_quantumProjVar_mul, hi, Units.val_one, one_smul, mul_comm]
end CommSemiring
section CommRing
variable {R : Type*} [CommRing R] {d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
local macro "P" : term => `(MvPolynomial (Fin (d + 1)) R)
local macro "𝒜ₚ" : term => `(MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R)
local macro "τₚ" q:term:max : term =>
  `(fun n ↦ AlgHom.toLinearMap (AlgEquiv.toAlgHom (mvPolynomialScaleAlgEquiv $q) ^ n))
/-- Ring structure on `QuantumProjCoord R q` over a commutative ring `R`. -/
noncomputable instance instRingQuantumProjCoord (q : Fin (d + 1) → Rˣ) :
    Ring (QuantumProjCoord R q) :=
  inferInstanceAs (Ring (ZhangTwist 𝒜ₚ (τₚ q)))

/-- When `q = 1`, `QuantumProjCoord R 1` is commutative. -/
theorem quantumProjCoord_mul_comm_of_eq_one (x y : QuantumProjCoord R (1 : Fin (d + 1) → Rˣ)) :
    x * y = y * x := by
  have hτ (n : ℕ) (p : P) : ((τₚ (1 : Fin (d + 1) → Rˣ)) n) p = p := by
    dsimp; rw [mvPolynomialScaleAlgEquiv_one,
      show ((AlgEquiv.refl : P ≃ₐ[R] P).toAlgHom ^ n) = 1 from one_pow n]; rfl
  let _ : ∀ (i : ℕ) (x : 𝒜ₚ i), Decidable (x ≠ 0) := fun _ _ ↦ Classical.dec _
  apply (ofQuantumProjCoord (1 : Fin (d + 1) → Rˣ)).injective
  rw [ofZhangTwist_mul, ofZhangTwist_mul]; simp_rw [hτ]
  rw [← Finset.sum_mul, DirectSum.sum_support_decompose,
    ← Finset.sum_mul, DirectSum.sum_support_decompose, mul_comm]

/-- Commutative ring structure on `QuantumProjCoord R 1`. -/
@[instance_reducible] noncomputable def quantumProjCoordCommRingOfOne :
    CommRing (QuantumProjCoord R (1 : Fin (d + 1) → Rˣ)) where
  __ := (inferInstance : Ring (QuantumProjCoord R (1 : Fin (d + 1) → Rˣ)))
  mul_comm := quantumProjCoord_mul_comm_of_eq_one

/-- Over an integral domain `R`, `QuantumProjCoord R q` is a domain for all unit tuples `q`. -/
theorem isDomain_quantumProjCoord [IsDomain R] (q : Fin (d + 1) → Rˣ) :
    IsDomain (QuantumProjCoord R q) := by
  have hzero (k : ℕ) : ∀ p : P, ((mvPolynomialScaleAlgEquiv q).toAlgHom ^ k) p = 0 → p = 0 := by
    induction k with
    | zero => exact fun _ hp ↦ hp
    | succ k ih =>
      intro p hp; rw [pow_succ', AlgHom.mul_apply] at hp
      exact ih _ ((map_eq_zero_iff (mvPolynomialScaleAlgEquiv q)
        (mvPolynomialScaleAlgEquiv q).injective).1 hp)
  exact isDomain_zhangTwist 𝒜ₚ (τₚ q) fun n _ x _ h0 ↦ hzero n x h0

/-- For `d = 1`, `q 0 = 1`, and `(q 1 : R) ≠ 1`, the generators `X_0` and `X_1` do not commute. -/
theorem quantumProjVar_mul_ne_of_ne_one {q : Fin 2 → Rˣ} (hq0 : q 0 = 1) (hq1 : (q 1 : R) ≠ 1) :
    quantumProjVar q 0 * quantumProjVar q 1 ≠ quantumProjVar q 1 * quantumProjVar q 0 := by
  intro heq; have h := congrArg (ofQuantumProjCoord q) heq
  rw [ofQuantumProjCoord_quantumProjVar_mul, ofQuantumProjCoord_quantumProjVar_mul,
    hq0, Units.val_one, one_smul, mul_comm (MvPolynomial.X 1) (MvPolynomial.X 0)] at h
  have hc := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : R))) h
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X, mul_one] at hc
  exact hq1 hc

/-- Noncommutativity witness for `QuantumProjCoord R q` when `q 0 = 1` and `(q 1 : R) ≠ 1`. -/
theorem exists_mul_ne_comm_quantumProjCoord {q : Fin 2 → Rˣ}
    (hq0 : q 0 = 1) (hq1 : (q 1 : R) ≠ 1) : ∃ x y : QuantumProjCoord R q, x * y ≠ y * x :=
  ⟨quantumProjVar q 0, quantumProjVar q 1, quantumProjVar_mul_ne_of_ne_one hq0 hq1⟩
end CommRing
section Witnesses
local macro "ℚXY" : term => `(MvPolynomial (Fin 2) ℚ)
local macro "𝒜ℚ" : term => `(MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)
/-- Concrete unit parameter `(1, 2)` on `Fin 2` over `ℚ` for the quantum projective line. -/
def ratQuantumPlaneParam : Fin 2 → ℚˣ | 0 => 1 | 1 => Units.mk0 2 (by norm_num)

/-- Positive `[Nontrivial]` witness for `IsZhangTwist` on `ℚ[X_0, X_1]`. -/
theorem exists_nontrivial_isZhangTwist_rat :
    ∃ τ : ℕ → (ℚXY →ₗ[ℚ] ℚXY), Nontrivial ℚXY ∧ IsZhangTwist 𝒜ℚ τ :=
  ⟨fun n ↦ ((mvPolynomialScaleAlgEquiv ratQuantumPlaneParam).toAlgHom ^ n).toLinearMap,
   inferInstance, isZhangTwist_mvPolynomialScale ratQuantumPlaneParam⟩

/-- Negative `[Nontrivial]` witness failing `IsZhangTwist` on `ℚ[X_0, X_1]`. -/
theorem exists_nontrivial_not_isZhangTwist_rat :
    ∃ τ : ℕ → (ℚXY →ₗ[ℚ] ℚXY), Nontrivial ℚXY ∧ ¬ IsZhangTwist 𝒜ℚ τ :=
  ⟨fun _ ↦ 0, inferInstance, fun _ ↦ zero_ne_one <|
    IsZhangTwist.map_one_apply 𝒜ℚ (fun _ : ℕ ↦ (0 : ℚXY →ₗ[ℚ] ℚXY)) 0⟩

/-- Positive `[Nontrivial]` witness for `IsInvertibleZhangTwist` on `ℚ[X_0, X_1]`. -/
theorem exists_nontrivial_isInvertibleZhangTwist_rat :
    ∃ τ : ℤ → (ℚXY ≃ₗ[ℚ] ℚXY), Nontrivial ℚXY ∧
      IsInvertibleZhangTwist (fun m : ℤ ↦ if 0 ≤ m then 𝒜ℚ m.toNat else ⊥) τ := by
  let 𝒜ℤ : ℤ → Submodule ℚ ℚXY := fun m ↦ if 0 ≤ m then 𝒜ℚ m.toNat else ⊥
  have hhom : (mvPolynomialScaleAlgEquiv ratQuantumPlaneParam).symm.toAlgHom =
      (mvPolynomialScaleAlgEquiv (ratQuantumPlaneParam⁻¹)).toAlgHom :=
    MvPolynomial.algHom_ext fun j ↦ by
      change (mvPolynomialScaleAlgEquiv ratQuantumPlaneParam).symm (MvPolynomial.X j) =
        mvPolynomialScaleAlgEquiv (ratQuantumPlaneParam⁻¹) (MvPolynomial.X j)
      rw [mvPolynomialScaleAlgEquiv_symm_X, mvPolynomialScaleAlgEquiv_X, Pi.inv_apply]
  have hmem (q : Fin 2 → ℚˣ) (m : ℤ) {x : ℚXY} (hx : x ∈ 𝒜ℤ m) :
      mvPolynomialScaleAlgEquiv q x ∈ 𝒜ℤ m := by
    dsimp [𝒜ℤ] at hx ⊢; split_ifs at hx ⊢
    · exact mvPolynomialScaleAlgEquiv_mem_homogeneousSubmodule q m.toNat hx
    · rw [Submodule.mem_bot] at hx; rw [hx, map_zero]; exact Submodule.zero_mem _
  exact ⟨fun n ↦ ((mvPolynomialScaleAlgEquiv ratQuantumPlaneParam) ^ n).toLinearEquiv,
    inferInstance, isInvertibleZhangTwist_zpow 𝒜ℤ (mvPolynomialScaleAlgEquiv ratQuantumPlaneParam)
      (hmem ratQuantumPlaneParam) fun m x hx ↦
        (DFunLike.congr_fun hhom x).symm ▸ hmem (ratQuantumPlaneParam⁻¹) m hx⟩

/-- Negative `[Nontrivial]` witness failing `IsInvertibleZhangTwist` on `ℚ[X_0, X_1]`. -/
theorem exists_nontrivial_not_isInvertibleZhangTwist_rat :
    ∃ τ : ℕ → (ℚXY ≃ₗ[ℚ] ℚXY), Nontrivial ℚXY ∧ ¬ IsInvertibleZhangTwist 𝒜ℚ τ := by
  let negEquiv : ℚXY ≃ₗ[ℚ] ℚXY :=
    { toFun := Neg.neg, invFun := Neg.neg, map_add' := neg_add,
      map_smul' := fun r p ↦ (smul_neg r p).symm, left_inv := neg_neg, right_inv := neg_neg }
  refine ⟨fun _ ↦ negEquiv, inferInstance, fun _ ↦ ?_⟩
  have hc := congrArg MvPolynomial.constantCoeff <|
    IsInvertibleZhangTwist.zero_symm_apply 𝒜ℚ (fun _ : ℕ ↦ negEquiv) 1
  change MvPolynomial.constantCoeff (-1 : ℚXY) = MvPolynomial.constantCoeff (1 : ℚXY) at hc
  simp only [map_neg, map_one] at hc; norm_num at hc

/-- Commutativity of `QuantumProjCoord ℚ 1` vs noncommutativity at `ratQuantumPlaneParam`. -/
theorem quantumProjCoord_rat_commutativity_separation :
    (∀ x y : QuantumProjCoord ℚ (1 : Fin 2 → ℚˣ), x * y = y * x) ∧
      (∃ x y : QuantumProjCoord ℚ ratQuantumPlaneParam, x * y ≠ y * x) :=
  ⟨quantumProjCoord_mul_comm_of_eq_one,
   exists_mul_ne_comm_quantumProjCoord rfl (by change (2 : ℚ) ≠ 1; norm_num)⟩

/-- Explicit noncommutativity witness for `QuantumProjCoord ℚ ratQuantumPlaneParam`. -/
theorem quantumProjCoord_rat_noncommutative :
    ∃ x y : QuantumProjCoord ℚ ratQuantumPlaneParam, x * y ≠ y * x :=
  quantumProjCoord_rat_commutativity_separation.2
end Witnesses
end QuantumProjCoord
end GradedAlgebra
