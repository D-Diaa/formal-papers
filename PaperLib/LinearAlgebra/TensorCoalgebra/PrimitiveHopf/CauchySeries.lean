module

public import Mathlib.RingTheory.Coalgebra.Convolution
public import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Basic

/-!
# Graded Cauchy Series Algebra and Convolution Isomorphism

Given a commutative semiring `R`, an `R`-module `M`, and an `R`-algebra `A`, this module constructs
the graded Cauchy series algebra `TensorWords.CauchySeries R M A` and identifies it canonically
with the convolution algebra `WithConv (TauCeti.TensorWords R M →ₗ[R] A)` of the coaugmented
deconcatenation tensor coalgebra:

- `TensorWords.CauchySeries R M A` bundles graded families
  `∀ n : ℕ, TauCeti.TensorPower R n M →ₗ[R] A` with graded Cauchy multiplication along
  `TauCeti.TensorPower.splitAt` and scalar unit in degree `0`.
- `TensorWords.convToCauchyLinearEquiv` and `TensorWords.convAlgEquivCauchySeries` establish the
  canonical `R`-algebra isomorphism
  `WithConv (TauCeti.TensorWords R M →ₗ[R] A) ≃ₐ[R] TensorWords.CauchySeries R M A`.

## Main declarations

- `TensorWords.CauchySeries`, `TensorWords.CauchySeries.instSemiring`,
  `TensorWords.CauchySeries.instRing`, `TensorWords.CauchySeries.instAlgebra`:
  graded Cauchy series carrier and semiring/ring/algebra structures.
- `TensorWords.convToCauchyLinearEquiv`, `TensorWords.convAlgEquivCauchySeries`:
  canonical `R`-linear and `R`-algebra equivalences with the convolution algebra of
  `TauCeti.TensorWords R M`.
-/

@[expose] public section

open scoped DirectSum TensorProduct
open WithConv

namespace TensorWords

open TauCeti TauCeti.TensorWords

section CauchySeries

/-- Graded Cauchy series `∏_{n ≥ 0} Hom_R(M^{⊗ n}, A)` of `R`-linear maps on tensor powers of `M`
with values in `A`. -/
@[ext]
structure CauchySeries (R M A : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid A] [Module R A] where
  /-- Homogeneous degree-`n` linear component `TensorPower R n M →ₗ[R] A`. -/
  coeff : ∀ n : ℕ, TensorPower R n M →ₗ[R] A

namespace CauchySeries

section AddCommMonoid

variable {R M A : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid A] [Module R A]

/-- Zero Cauchy series. -/
instance instZero : Zero (CauchySeries R M A) := ⟨⟨0⟩⟩

/-- Pointwise addition of Cauchy series. -/
instance instAdd : Add (CauchySeries R M A) := ⟨fun F G ↦ ⟨F.coeff + G.coeff⟩⟩

/-- Scalar multiplication by `R` on Cauchy series. -/
instance instSMul : SMul R (CauchySeries R M A) := ⟨fun r F ↦ ⟨r • F.coeff⟩⟩

/-- Natural-number scalar multiplication on Cauchy series. -/
instance instNSMul : SMul ℕ (CauchySeries R M A) := ⟨fun n F ↦ ⟨n • F.coeff⟩⟩

/-- Degree-`n` coefficient of the zero Cauchy series `0`. -/
@[simp, grind =]
theorem zero_coeff (n : ℕ) : (0 : CauchySeries R M A).coeff n = 0 :=
  rfl

/-- Degree-`n` coefficient of the sum `F + G` of two Cauchy series. -/
@[simp, grind =]
theorem add_coeff (F G : CauchySeries R M A) (n : ℕ) :
    (F + G).coeff n = F.coeff n + G.coeff n :=
  rfl

/-- Degree-`n` coefficient of an `R`-scalar multiple `r • F` of a Cauchy series. -/
@[simp, grind =]
theorem smul_coeff (r : R) (F : CauchySeries R M A) (n : ℕ) :
    (r • F).coeff n = r • F.coeff n :=
  rfl

/-- Degree-`n` coefficient of a natural-number scalar multiple `k • F` of a Cauchy series. -/
@[simp, grind =]
theorem nsmul_coeff (k : ℕ) (F : CauchySeries R M A) (n : ℕ) :
    (k • F).coeff n = k • F.coeff n :=
  rfl

/-- `CauchySeries.coeff` is injective. -/
theorem coeff_injective :
    Function.Injective (CauchySeries.coeff : CauchySeries R M A → ∀ n, TensorPower R n M →ₗ[R] A) :=
  fun _ _ h ↦ CauchySeries.ext h

/-- Additive commutative monoid structure on `CauchySeries R M A`. -/
instance instAddCommMonoid : AddCommMonoid (CauchySeries R M A) :=
  coeff_injective.addCommMonoid CauchySeries.coeff rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `CauchySeries R M A`. -/
instance instModule : Module R (CauchySeries R M A) where
  add_smul r s F := CauchySeries.ext <| funext fun n ↦ add_smul r s (F.coeff n)
  zero_smul F := CauchySeries.ext <| funext fun n ↦ zero_smul R (F.coeff n)
  one_smul F := CauchySeries.ext <| funext fun n ↦ one_smul R (F.coeff n)
  mul_smul r s F := CauchySeries.ext <| funext fun n ↦ mul_smul r s (F.coeff n)
  smul_zero r := CauchySeries.ext <| funext fun _ ↦ smul_zero r
  smul_add r F G := CauchySeries.ext <| funext fun n ↦ smul_add r (F.coeff n) (G.coeff n)

end AddCommMonoid

section AddCommGroup

variable {R M A : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommGroup A] [Module R A]

/-- Pointwise negation of Cauchy series when `A` is an additive group. -/
instance instNeg : Neg (CauchySeries R M A) := ⟨fun F ↦ ⟨-F.coeff⟩⟩

/-- Pointwise subtraction of Cauchy series when `A` is an additive group. -/
instance instSub : Sub (CauchySeries R M A) := ⟨fun F G ↦ ⟨F.coeff - G.coeff⟩⟩

/-- Integer scalar multiplication on Cauchy series when `A` is an additive group. -/
instance instZSMul : SMul ℤ (CauchySeries R M A) := ⟨fun z F ↦ ⟨z • F.coeff⟩⟩

/-- Degree-`n` coefficient of the negation `-F` of a Cauchy series. -/
@[simp, grind =]
theorem neg_coeff (F : CauchySeries R M A) (n : ℕ) :
    (-F).coeff n = -F.coeff n :=
  rfl

/-- Degree-`n` coefficient of the difference `F - G` of two Cauchy series. -/
@[simp, grind =]
theorem sub_coeff (F G : CauchySeries R M A) (n : ℕ) :
    (F - G).coeff n = F.coeff n - G.coeff n :=
  rfl

/-- Degree-`n` coefficient of an integer scalar multiple `z • F` of a Cauchy series. -/
@[simp, grind =]
theorem zsmul_coeff (z : ℤ) (F : CauchySeries R M A) (n : ℕ) :
    (z • F).coeff n = z • F.coeff n :=
  rfl

/-- Additive commutative group structure on `CauchySeries R M A` when `A` is an additive group. -/
instance instAddCommGroup : AddCommGroup (CauchySeries R M A) :=
  coeff_injective.addCommGroup CauchySeries.coeff rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end AddCommGroup

section MulOne

variable {R M A : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [Semiring A] [Algebra R A]

/-- Unit Cauchy series concentrated in degree `0` via `TensorPower.algebraMap₀.symm` and
`Algebra.linearMap R A`. -/
noncomputable instance instOne : One (CauchySeries R M A) where
  one := ⟨fun
    | 0 => Algebra.linearMap R A ∘ₗ (TensorPower.algebraMap₀ (R := R) (M := M)).symm.toLinearMap
    | _ + 1 => 0⟩

/-- Graded Cauchy multiplication on `CauchySeries R M A`: degree `n` sums over cuts
`0 ≤ i ≤ n` via `TensorPower.splitAt`. -/
noncomputable instance instMul : Mul (CauchySeries R M A) where
  mul F G := ⟨fun n ↦
    ∑ i : Fin (n + 1),
      LinearMap.mul' R A ∘ₗ TensorProduct.map (F.coeff i.1) (G.coeff (n - i.1)) ∘ₗ
        TensorPower.splitAt R M n i.1 (by omega)⟩

/-- Definitional degree-`0` component of `1 : CauchySeries R M A`. -/
@[simp, grind =]
theorem one_coeff_zero :
    (1 : CauchySeries R M A).coeff 0 =
      Algebra.linearMap R A ∘ₗ (TensorPower.algebraMap₀ (R := R) (M := M)).symm.toLinearMap :=
  rfl

/-- Definitional vanishing of `(1 : CauchySeries R M A)` in positive degrees `n + 1`. -/
@[simp, grind =]
theorem one_coeff_succ (n : ℕ) :
    (1 : CauchySeries R M A).coeff (n + 1) = 0 :=
  rfl

/-- Vanishing of `(1 : CauchySeries R M A)` in any nonzero degree `n ≠ 0`. -/
theorem one_coeff_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    (1 : CauchySeries R M A).coeff n = 0 := by
  cases n with
  | zero => exact absurd rfl hn
  | succ m => rfl

/-- Definitional graded Cauchy product formula in degree `n`. -/
@[simp, grind =]
theorem mul_coeff (F G : CauchySeries R M A) (n : ℕ) :
    (F * G).coeff n =
      ∑ i : Fin (n + 1),
        LinearMap.mul' R A ∘ₗ TensorProduct.map (F.coeff i.1) (G.coeff (n - i.1)) ∘ₗ
          TensorPower.splitAt R M n i.1 (by omega) :=
  rfl

/-- Pointwise evaluation of `(F * G).coeff n` on `w : TensorPower R n M`. -/
theorem mul_coeff_apply (F G : CauchySeries R M A) (n : ℕ) (w : TensorPower R n M) :
    (F * G).coeff n w =
      ∑ i : Fin (n + 1),
        LinearMap.mul' R A
          (TensorProduct.map (F.coeff i.1) (G.coeff (n - i.1))
            (TensorPower.splitAt R M n i.1 (by omega) w)) :=
  LinearMap.sum_apply _ _ _

end MulOne

end CauchySeries

section ConvEquiv

section ModuleEquiv

variable (R M A : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid A] [Module R A]

/-- Canonical `R`-linear isomorphism from `WithConv (TensorWords R M →ₗ[R] A)` onto
`CauchySeries R M A`, restricting each map `φ` to the homogeneous summands `of R M n`. -/
noncomputable def convToCauchyLinearEquiv :
    WithConv (TensorWords R M →ₗ[R] A) ≃ₗ[R] CauchySeries R M A where
  toFun φ := ⟨fun n ↦ φ.ofConv ∘ₗ of R M n⟩
  invFun F := toConv (DirectSum.toModule R ℕ A F.coeff)
  left_inv φ := WithConv.ext <| by
    apply DirectSum.linearMap_ext R
    intro n
    ext z
    simp [of_def]
  right_inv F := by
    ext n z
    simp
  map_add' φ ψ := by
    apply CauchySeries.ext
    funext n
    ext z
    rfl
  map_smul' r φ := by
    apply CauchySeries.ext
    funext n
    ext z
    rfl

variable {R M A}

/-- Definitional degree-`n` component of `convToCauchyLinearEquiv R M A φ`. -/
@[simp, grind =]
theorem convToCauchyLinearEquiv_apply_coeff (φ : WithConv (TensorWords R M →ₗ[R] A)) (n : ℕ) :
    (convToCauchyLinearEquiv R M A φ).coeff n = φ.ofConv ∘ₗ of R M n :=
  rfl

/-- Underlying linear map of `(convToCauchyLinearEquiv R M A).symm F`, assembled via
`DirectSum.toModule` from `F.coeff`. -/
@[simp, grind =]
theorem convToCauchyLinearEquiv_symm_apply (F : CauchySeries R M A) :
    ((convToCauchyLinearEquiv R M A).symm F).ofConv = DirectSum.toModule R ℕ A F.coeff :=
  rfl

/-- Evaluating `(convToCauchyLinearEquiv R M A).symm F` on `of R M n w` recovers `F.coeff n w`. -/
@[grind =]
theorem convToCauchyLinearEquiv_symm_apply_of (F : CauchySeries R M A) (n : ℕ)
    (w : TensorPower R n M) :
    ((convToCauchyLinearEquiv R M A).symm F).ofConv (of R M n w) = F.coeff n w :=
  toModule_of R M F.coeff n w

end ModuleEquiv

section SemiringEquiv

variable (R M A : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
  [Semiring A] [Algebra R A]

/-- `convToCauchyLinearEquiv` sends the convolution unit `1` to `1 : CauchySeries R M A`. -/
@[simp]
theorem convToCauchyLinearEquiv_one :
    convToCauchyLinearEquiv R M A 1 = 1 := by
  ext n z
  cases n with
  | zero => simp
  | succ m => simp

/-- `convToCauchyLinearEquiv` intertwines deconcatenation convolution with graded Cauchy
multiplication. -/
@[simp]
theorem convToCauchyLinearEquiv_mul (φ ψ : WithConv (TensorWords R M →ₗ[R] A)) :
    convToCauchyLinearEquiv R M A (φ * ψ) =
      convToCauchyLinearEquiv R M A φ * convToCauchyLinearEquiv R M A ψ := by
  apply CauchySeries.ext
  funext n
  apply PiTensorProduct.ext
  ext m
  simp only [convToCauchyLinearEquiv_apply_coeff, CauchySeries.mul_coeff,
    LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.convMul_apply,
    comul_eq_deconcatenation, deconcatenation_of, deconcatenationComponent_tprod, map_sum,
    TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.sum_apply, TensorPower.splitAt_tprod]

variable {R M A} in
/-- `(convToCauchyLinearEquiv R M A).symm` intertwines graded Cauchy multiplication with
deconcatenation convolution. -/
theorem convToCauchyLinearEquiv_symm_mul (X Y : CauchySeries R M A) :
    (convToCauchyLinearEquiv R M A).symm (X * Y) =
      (convToCauchyLinearEquiv R M A).symm X * (convToCauchyLinearEquiv R M A).symm Y :=
  (convToCauchyLinearEquiv R M A).injective <| by
    rw [LinearEquiv.apply_symm_apply, convToCauchyLinearEquiv_mul,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

namespace CauchySeries

/-- Associative unital `Semiring` structure on `CauchySeries R M A` under graded Cauchy
multiplication. -/
noncomputable instance instSemiring : Semiring (CauchySeries R M A) where
  __ := instAddCommMonoid
  __ := instOne
  __ := instMul
  left_distrib F G H := (convToCauchyLinearEquiv R M A).symm.injective <| by
    rw [map_add, convToCauchyLinearEquiv_symm_mul, map_add, left_distrib,
      ← convToCauchyLinearEquiv_symm_mul, ← convToCauchyLinearEquiv_symm_mul]
  right_distrib F G H := (convToCauchyLinearEquiv R M A).symm.injective <| by
    rw [map_add, convToCauchyLinearEquiv_symm_mul, map_add, right_distrib,
      ← convToCauchyLinearEquiv_symm_mul, ← convToCauchyLinearEquiv_symm_mul]
  zero_mul F := (convToCauchyLinearEquiv R M A).symm.injective <| by
    rw [convToCauchyLinearEquiv_symm_mul, map_zero, zero_mul]
  mul_zero F := (convToCauchyLinearEquiv R M A).symm.injective <| by
    rw [convToCauchyLinearEquiv_symm_mul, map_zero, mul_zero]
  mul_assoc F G H := (convToCauchyLinearEquiv R M A).symm.injective <| by
    rw [convToCauchyLinearEquiv_symm_mul, convToCauchyLinearEquiv_symm_mul,
      convToCauchyLinearEquiv_symm_mul, convToCauchyLinearEquiv_symm_mul, mul_assoc]
  one_mul F := (convToCauchyLinearEquiv R M A).symm.injective <| by
    have h1 : (convToCauchyLinearEquiv R M A).symm 1 = 1 :=
      (convToCauchyLinearEquiv R M A).symm_apply_eq.mpr (convToCauchyLinearEquiv_one R M A).symm
    rw [convToCauchyLinearEquiv_symm_mul, h1, one_mul]
  mul_one F := (convToCauchyLinearEquiv R M A).symm.injective <| by
    have h1 : (convToCauchyLinearEquiv R M A).symm 1 = 1 :=
      (convToCauchyLinearEquiv R M A).symm_apply_eq.mpr (convToCauchyLinearEquiv_one R M A).symm
    rw [convToCauchyLinearEquiv_symm_mul, h1, mul_one]

/-- `R`-algebra structure on `CauchySeries R M A`. -/
noncomputable instance instAlgebra : Algebra R (CauchySeries R M A) :=
  Algebra.ofModule
    (fun r F G ↦ (convToCauchyLinearEquiv R M A).symm.injective <| by
      rw [map_smul, convToCauchyLinearEquiv_symm_mul, map_smul, smul_mul_assoc,
        ← convToCauchyLinearEquiv_symm_mul])
    (fun r F G ↦ (convToCauchyLinearEquiv R M A).symm.injective <| by
      rw [map_smul, convToCauchyLinearEquiv_symm_mul, map_smul, mul_smul_comm,
        ← convToCauchyLinearEquiv_symm_mul])

end CauchySeries

/-- Canonical `R`-algebra isomorphism between the convolution algebra
`WithConv (TensorWords R M →ₗ[R] A)` of `TensorWords R M` and the graded Cauchy series algebra
`CauchySeries R M A`. -/
noncomputable def convAlgEquivCauchySeries :
    WithConv (TensorWords R M →ₗ[R] A) ≃ₐ[R] CauchySeries R M A :=
  AlgEquiv.ofLinearEquiv (convToCauchyLinearEquiv R M A)
    (convToCauchyLinearEquiv_one R M A)
    (convToCauchyLinearEquiv_mul R M A)

variable {R M A}

/-- Definitional underlying linear equivalence of `convAlgEquivCauchySeries`. -/
@[simp]
theorem convAlgEquivCauchySeries_toLinearEquiv :
    (convAlgEquivCauchySeries R M A).toLinearEquiv = convToCauchyLinearEquiv R M A :=
  rfl

/-- Degree-`n` component of `convAlgEquivCauchySeries R M A φ`, restricting `φ.ofConv` along
`of R M n`. -/
@[simp, grind =]
theorem convAlgEquivCauchySeries_apply_coeff (φ : WithConv (TensorWords R M →ₗ[R] A)) (n : ℕ) :
    (convAlgEquivCauchySeries R M A φ).coeff n = φ.ofConv ∘ₗ of R M n :=
  rfl

/-- Underlying linear map of `(convAlgEquivCauchySeries R M A).symm F`, assembled via
`DirectSum.toModule` from `F.coeff`. -/
@[simp, grind =]
theorem convAlgEquivCauchySeries_symm_apply (F : CauchySeries R M A) :
    ((convAlgEquivCauchySeries R M A).symm F).ofConv = DirectSum.toModule R ℕ A F.coeff :=
  rfl

/-- Evaluating `(convAlgEquivCauchySeries R M A).symm F` on `of R M n w` recovers
`F.coeff n w`. -/
@[grind =]
theorem convAlgEquivCauchySeries_symm_apply_of (F : CauchySeries R M A) (n : ℕ)
    (w : TensorPower R n M) :
    ((convAlgEquivCauchySeries R M A).symm F).ofConv (of R M n w) = F.coeff n w :=
  toModule_of R M F.coeff n w

end SemiringEquiv

section RingInstance

variable (R M A : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
  [Ring A] [Algebra R A]

namespace CauchySeries

/-- Associative unital `Ring` structure on `CauchySeries R M A` when `A` is a ring. -/
noncomputable instance instRing : Ring (CauchySeries R M A) where
  __ := instSemiring R M A
  __ := instAddCommGroup

end CauchySeries

end RingInstance

end ConvEquiv

end CauchySeries

end TensorWords
