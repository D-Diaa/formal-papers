module

public import PaperLib.RingTheory.NoncommutativeGeometry.FoxPairing

import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.Algebra.HopfAlgebra.Cancellation

/-!
# Hopf Shears, Fox Coaction Maps, Quasi-Derivations, and Necklace Cobrackets

For an associative unital algebra, bialgebra, or Hopf algebra `A` over a commutative ring `R`,
this module develops the Hopf shear automorphisms `hopfAlpha` and `hopfBeta`, coaction maps
`IsCoactionMap` and quasi-derivations `IsQuasiDerivation` with respect to double brackets and Fox
pairings, the reduced coaction `reducedCoaction`, the Massuyeau lift `coactionOfQuasiDeriv` from
quasi-derivations to coaction maps on involutive Hopf algebras, the descended skew-symmetric
necklace cobracket `necklaceCobracket` and `quasiDerivNecklaceCobracket` on `cyclicQuotient R A`,
and the conversion of right and left Fox derivatives into `DoubleDerivation`s.

## Main declarations

* `TauCeti.hopfAlpha`, `TauCeti.hopfBeta`: Hopf shear automorphisms on `A ⊗[R] A` with explicit
  inverse and Sweedler-sum formulas.
* `TauCeti.IsCoactionMap`, `TauCeti.IsQuasiDerivation`: coaction maps with respect to a bilinear
  map `B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)` and quasi-derivations with respect to
  `ρ : A →ₗ[R] A →ₗ[R] A`.
* `TauCeti.cyclicCounit`, `TauCeti.reducedCoaction`, `TauCeti.isQuasiDerivation_reducedCoaction`,
  `TauCeti.counitLeftTensor_eq_of_isCoactionMap`: cyclic counit descent and reduction of coaction
  maps to quasi-derivations.
* `TauCeti.quasiDerivLift`, `TauCeti.coactionOfQuasiDeriv`,
  `TauCeti.reducedCoaction_coactionOfQuasiDeriv`, `TauCeti.isCoactionMap_coactionOfQuasiDeriv`:
  Massuyeau lift from quasi-derivations to coaction maps for `foxDoubleBracket R ρ`.
* `TauCeti.coactionCyclicAlt`, `TauCeti.commutatorSubmodule_le_ker_coactionCyclicAlt`,
  `TauCeti.necklaceCobracket`, `TauCeti.necklaceCobracket_skew`,
  `TauCeti.quasiDerivNecklaceCobracket`, `TauCeti.quasiDerivNecklaceCobracket_mk`,
  `TauCeti.quasiDerivNecklaceCobracket_skew`: general necklace cobracket on `cyclicQuotient R A`
  descended from coaction maps with skew-symmetric brackets and its explicit specialization to
  quasi-derivations.
* `TauCeti.doubleDerivOfRightFox`, `TauCeti.doubleDerivOfLeftFox`: double derivations induced by
  right Fox derivatives on arbitrary Hopf algebras and left Fox derivatives on cocommutative Hopf
  algebras.
* `TauCeti.laurentQuasiDeriv`, `TauCeti.laurentEulerDeriv`: nontrivial positive and negative
  witnesses on `MonoidAlgebra ℤ (Multiplicative ℤ)` for quasi-derivations, coaction maps,
  necklace cobrackets, and Fox-to-double-derivation maps.
-/

public section

open Coalgebra HopfAlgebra
open scoped TensorProduct

namespace TauCeti

universe u v

/-! ### 1. Hopf shear automorphisms -/

section HopfShears

variable (R : Type u) (A : Type v) [CommRing R] [Ring A] [HopfAlgebra R A]

/-- The Hopf shear automorphism `α : A ⊗[R] A ≃ₗ[R] A ⊗[R] A` sending `a ⊗ₜ b ↦ a * S(b') ⊗ₜ b''`,
with inverse `c ⊗ₜ d ↦ c * d' ⊗ₜ d''`. -/
noncomputable def hopfAlpha : (A ⊗[R] A) ≃ₗ[R] (A ⊗[R] A) :=
  (TauCeti.HopfAlgebra.leftMulComulEquiv (R := R) (H := A)).symm

@[simp, grind =] theorem hopfAlpha_tmul (a b : A) :
    hopfAlpha R A (a ⊗ₜ[R] b) =
      (a ⊗ₜ[R] (1 : A)) *
        TensorProduct.map (HopfAlgebra.antipode R) LinearMap.id (Coalgebra.comul b) :=
  TauCeti.HopfAlgebra.leftMulComulEquiv_symm_tmul a b

@[simp, grind =] theorem hopfAlpha_symm_tmul (c d : A) :
    (hopfAlpha R A).symm (c ⊗ₜ[R] d) = (c ⊗ₜ[R] (1 : A)) * Coalgebra.comul d :=
  TauCeti.HopfAlgebra.leftMulComulEquiv_tmul c d

/-- Explicit Sweedler-sum expansion of `TauCeti.hopfAlpha`. -/
theorem hopfAlpha_tmul_eq_sum {ι : Type*} (a b : A) (rb : Coalgebra.Repr R b ι) :
    hopfAlpha R A (a ⊗ₜ[R] b) =
      ∑ i ∈ rb.index, (a * HopfAlgebra.antipode R (rb.left i)) ⊗ₜ[R] rb.right i := by
  rw [hopfAlpha_tmul, ← rb.eq, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- The Hopf shear automorphism `β : A ⊗[R] A ≃ₗ[R] A ⊗[R] A` sending `a ⊗ₜ b ↦ b' ⊗ₜ S(b'') * a`,
with inverse `c ⊗ₜ d ↦ c'' * d ⊗ₜ c'`. -/
noncomputable def hopfBeta : (A ⊗[R] A) ≃ₗ[R] (A ⊗[R] A) :=
  (TensorProduct.comm R A A).trans (TauCeti.HopfAlgebra.comulMulRightEquiv (R := R) (H := A)).symm

@[simp, grind =] theorem hopfBeta_tmul (a b : A) :
    hopfBeta R A (a ⊗ₜ[R] b) =
      TensorProduct.map LinearMap.id (HopfAlgebra.antipode R) (Coalgebra.comul b) *
        ((1 : A) ⊗ₜ[R] a) :=
  TauCeti.HopfAlgebra.comulMulRightEquiv_symm_tmul b a

@[simp, grind =] theorem hopfBeta_symm_tmul (c d : A) :
    (hopfBeta R A).symm (c ⊗ₜ[R] d) =
      algTensorSwap R A (Coalgebra.comul c * ((1 : A) ⊗ₜ[R] d)) := by
  change TensorProduct.comm R A A
      (TauCeti.HopfAlgebra.comulMulRightEquiv (R := R) (H := A) (c ⊗ₜ[R] d)) = _
  rw [TauCeti.HopfAlgebra.comulMulRightEquiv_tmul, tensorSwap_def]; rfl

/-- Explicit Sweedler-sum expansion of `TauCeti.hopfBeta`. -/
theorem hopfBeta_tmul_eq_sum {ι : Type*} (a b : A) (rb : Coalgebra.Repr R b ι) :
    hopfBeta R A (a ⊗ₜ[R] b) =
      ∑ i ∈ rb.index, rb.left i ⊗ₜ[R] (HopfAlgebra.antipode R (rb.right i) * a) := by
  rw [hopfBeta_tmul, ← rb.eq, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul]

end HopfShears

/-! ### 2. Coaction maps and quasi-derivations -/

section CoactionAlgebra

variable (R : Type u) {A : Type v} [CommRing R] [Ring A] [Algebra R A]

/-- `μ : A →ₗ[R] (cyclicQuotient R A ⊗[R] A)` is a **coaction map** with respect to `B` if
`μ (a * b) = μ a * (1 ⊗ₜ b) + (1 ⊗ₜ a) * μ b + (mkQ ⊗ id) (B a b)`. -/
def IsCoactionMap (B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A))
    (μ : A →ₗ[R] (cyclicQuotient R A ⊗[R] A)) : Prop :=
  ∀ a b : A, μ (a * b) = (LinearMap.mulRight R b).lTensor (cyclicQuotient R A) (μ a) +
    (LinearMap.mulLeft R a).lTensor (cyclicQuotient R A) (μ b) +
    ((commutatorSubmodule R A).mkQ.rTensor A) (B a b)

/-- Definitional unfolding of `IsCoactionMap`. -/
theorem isCoactionMap_def (B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A))
    (μ : A →ₗ[R] (cyclicQuotient R A ⊗[R] A)) :
    IsCoactionMap R B μ = (∀ a b : A,
      μ (a * b) = (LinearMap.mulRight R b).lTensor (cyclicQuotient R A) (μ a) +
        (LinearMap.mulLeft R a).lTensor (cyclicQuotient R A) (μ b) +
        ((commutatorSubmodule R A).mkQ.rTensor A) (B a b)) := (rfl)

theorem isCoactionMap_iff (B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A))
    (μ : A →ₗ[R] (cyclicQuotient R A ⊗[R] A)) :
    IsCoactionMap R B μ ↔ ∀ a b : A,
      μ (a * b) = (LinearMap.mulRight R b).lTensor (cyclicQuotient R A) (μ a) +
        (LinearMap.mulLeft R a).lTensor (cyclicQuotient R A) (μ b) +
        ((commutatorSubmodule R A).mkQ.rTensor A) (B a b) := Iff.rfl

/-- The zero linear map is a coaction map with respect to the zero bilinear map. -/
theorem isCoactionMap_zero :
    IsCoactionMap R (0 : A →ₗ[R] A →ₗ[R] (A ⊗[R] A))
      (0 : A →ₗ[R] (cyclicQuotient R A ⊗[R] A)) := fun _ _ ↦ by simp

/-- `μBar : A →ₗ[R] A` is a **quasi-derivation** with respect to `ρ` if
`μBar (a * b) = μBar a * b + a * μBar b + ρ a b`. -/
def IsQuasiDerivation (ρ : A →ₗ[R] A →ₗ[R] A) (μBar : A →ₗ[R] A) : Prop :=
  ∀ a b : A, μBar (a * b) = μBar a * b + a * μBar b + ρ a b

/-- Definitional unfolding of `IsQuasiDerivation`. -/
theorem isQuasiDerivation_def (ρ : A →ₗ[R] A →ₗ[R] A) (μBar : A →ₗ[R] A) :
    IsQuasiDerivation R ρ μBar = (∀ a b : A, μBar (a * b) = μBar a * b + a * μBar b + ρ a b) :=
  (rfl)

theorem isQuasiDerivation_iff (ρ : A →ₗ[R] A →ₗ[R] A) (μBar : A →ₗ[R] A) :
    IsQuasiDerivation R ρ μBar ↔ ∀ a b : A, μBar (a * b) = μBar a * b + a * μBar b + ρ a b :=
  Iff.rfl

/-- The zero linear map is a quasi-derivation with respect to the zero pairing. -/
theorem isQuasiDerivation_zero :
    IsQuasiDerivation R (0 : A →ₗ[R] A →ₗ[R] A) (0 : A →ₗ[R] A) := fun _ _ ↦ by simp

variable {R}

/-- The sum of two coaction maps is a coaction map for the sum of their double brackets. -/
theorem IsCoactionMap.add {B₁ B₂ : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)}
    {μ₁ μ₂ : A →ₗ[R] (cyclicQuotient R A ⊗[R] A)}
    (h₁ : IsCoactionMap R B₁ μ₁) (h₂ : IsCoactionMap R B₂ μ₂) :
    IsCoactionMap R (B₁ + B₂) (μ₁ + μ₂) := fun a b ↦ by
  simp only [LinearMap.add_apply, h₁ a b, h₂ a b, map_add]; abel

/-- An `R`-scalar multiple of a coaction map is a coaction map for the scaled double bracket. -/
theorem IsCoactionMap.smul {B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)}
    {μ : A →ₗ[R] (cyclicQuotient R A ⊗[R] A)} (r : R) (h : IsCoactionMap R B μ) :
    IsCoactionMap R (r • B) (r • μ) := fun a b ↦ by
  simp only [LinearMap.smul_apply, h a b, map_smul, smul_add]

/-- The negation of a coaction map is a coaction map for `-B`. -/
theorem IsCoactionMap.neg {B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)}
    {μ : A →ₗ[R] (cyclicQuotient R A ⊗[R] A)} (h : IsCoactionMap R B μ) :
    IsCoactionMap R (-B) (-μ) := fun a b ↦ by
  simp only [LinearMap.neg_apply, h a b, map_neg, neg_add]

/-- The sum of two quasi-derivations is a quasi-derivation for the sum of their pairings. -/
theorem IsQuasiDerivation.add {ρ₁ ρ₂ : A →ₗ[R] A →ₗ[R] A} {μ₁ μ₂ : A →ₗ[R] A}
    (h₁ : IsQuasiDerivation R ρ₁ μ₁) (h₂ : IsQuasiDerivation R ρ₂ μ₂) :
    IsQuasiDerivation R (ρ₁ + ρ₂) (μ₁ + μ₂) := fun a b ↦ by
  simp only [LinearMap.add_apply, h₁ a b, h₂ a b, add_mul, mul_add]; abel

/-- An `R`-scalar multiple of a quasi-derivation is a quasi-derivation for the scaled pairing. -/
theorem IsQuasiDerivation.smul {ρ : A →ₗ[R] A →ₗ[R] A} {μ : A →ₗ[R] A} (r : R)
    (h : IsQuasiDerivation R ρ μ) : IsQuasiDerivation R (r • ρ) (r • μ) := fun a b ↦ by
  simp only [LinearMap.smul_apply, h a b, smul_add, smul_mul_assoc, mul_smul_comm]

/-- The negation of a quasi-derivation is a quasi-derivation for `-ρ`. -/
theorem IsQuasiDerivation.neg {ρ : A →ₗ[R] A →ₗ[R] A} {μ : A →ₗ[R] A}
    (h : IsQuasiDerivation R ρ μ) : IsQuasiDerivation R (-ρ) (-μ) := fun a b ↦ by
  simp only [LinearMap.neg_apply, h a b, neg_mul, mul_neg, neg_add]

end CoactionAlgebra

section CoactionBialgebra

variable (R : Type u) (A : Type v) [CommRing R] [Ring A] [Bialgebra R A]

/-- Canonical descent of `ε : A →ₗ[R] R` to the cyclic quotient `cyclicQuotient R A`. -/
def cyclicCounit : cyclicQuotient R A →ₗ[R] R :=
  Submodule.liftQ (commutatorSubmodule R A) (Coalgebra.counit (R := R) (A := A))
    ((commutatorSubmodule_le_ker_iff _).mpr fun x y ↦ by
      rw [Bialgebra.counit_mul, Bialgebra.counit_mul, mul_comm])

@[simp, grind =] theorem cyclicCounit_mk (a : A) :
    cyclicCounit R A (Submodule.Quotient.mk a) = Coalgebra.counit a := (rfl)

variable {A}

/-- The **reduced coaction** `(cyclicCounit ⊗ id) ∘ μ : A →ₗ[R] A`. -/
def reducedCoaction (μ : A →ₗ[R] (cyclicQuotient R A ⊗[R] A)) : A →ₗ[R] A :=
  ((TensorProduct.lid R A).toLinearMap.comp ((cyclicCounit R A).rTensor A)).comp μ

@[simp, grind =] theorem reducedCoaction_apply (μ : A →ₗ[R] (cyclicQuotient R A ⊗[R] A)) (a : A) :
    reducedCoaction R μ a = TensorProduct.lid R A ((cyclicCounit R A).rTensor A (μ a)) := (rfl)

/-- Every coaction map `μ` with respect to `B` induces a quasi-derivation `reducedCoaction R μ`
with respect to `counitLeftTensor B`. -/
theorem isQuasiDerivation_reducedCoaction {B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)}
    {μ : A →ₗ[R] (cyclicQuotient R A ⊗[R] A)} (hμ : IsCoactionMap R B μ) :
    IsQuasiDerivation R (counitLeftTensor B) (reducedCoaction R μ) := by
  let φ : (cyclicQuotient R A ⊗[R] A) →ₗ[R] A :=
    (TensorProduct.lid R A).toLinearMap.comp ((cyclicCounit R A).rTensor A)
  have hR (b : A) (z) : φ ((LinearMap.mulRight R b).lTensor (cyclicQuotient R A) z) = φ z * b :=
    DFunLike.congr_fun (show φ.comp ((LinearMap.mulRight R b).lTensor (cyclicQuotient R A)) =
      (LinearMap.mulRight R b).comp φ from TensorProduct.ext' fun _ _ ↦ by simp [φ]) z
  have hL (a : A) (z) : φ ((LinearMap.mulLeft R a).lTensor (cyclicQuotient R A) z) = a * φ z :=
    DFunLike.congr_fun (show φ.comp ((LinearMap.mulLeft R a).lTensor (cyclicQuotient R A)) =
      (LinearMap.mulLeft R a).comp φ from TensorProduct.ext' fun _ _ ↦ by simp [φ]) z
  have hQ (w) : φ (((commutatorSubmodule R A).mkQ.rTensor A) w) =
      TensorProduct.lid R A ((Coalgebra.counit (R := R) (A := A)).rTensor A w) :=
    DFunLike.congr_fun (show φ.comp ((commutatorSubmodule R A).mkQ.rTensor A) =
      (TensorProduct.lid R A).toLinearMap.comp ((Coalgebra.counit (R := R) (A := A)).rTensor A) from
      TensorProduct.ext' fun _ _ ↦ by simp [φ]) w
  intro a b
  have h := congrArg φ (hμ a b)
  simp only [map_add, hR, hL, hQ] at h
  simpa only [φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, reducedCoaction_apply,
    counitLeftTensor_apply] using h

/-- Explicit recovery of `counitLeftTensor B` as the derivation defect of `reducedCoaction R μ`. -/
theorem counitLeftTensor_eq_of_isCoactionMap {B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)}
    {μ : A →ₗ[R] (cyclicQuotient R A ⊗[R] A)} (hμ : IsCoactionMap R B μ) (a b : A) :
    counitLeftTensor B a b =
      reducedCoaction R μ (a * b) - a * reducedCoaction R μ b - reducedCoaction R μ a * b := by
  have h := isQuasiDerivation_reducedCoaction R hμ a b
  rw [h]; abel

end CoactionBialgebra

section CoactionHopf

variable (R : Type u) {A : Type v} [CommRing R] [Ring A] [HopfAlgebra R A]

/-- Lift `d_{μ̄}(a) = a' * S(μ̄(a'')') ⊗ₜ μ̄(a'')''` of `μBar : A →ₗ[R] A` via `hopfAlpha`. -/
noncomputable def quasiDerivLift (μBar : A →ₗ[R] A) : A →ₗ[R] (A ⊗[R] A) :=
  (hopfAlpha R A).toLinearMap.comp ((μBar.lTensor A).comp (Coalgebra.comul (R := R)))

/-- Explicit Sweedler-sum expansion of `TauCeti.quasiDerivLift`. -/
theorem quasiDerivLift_eq_sum (μBar : A →ₗ[R] A) {ι : Type*} {a : A}
    (ra : Coalgebra.Repr R a ι) :
    quasiDerivLift R μBar a =
      ∑ i ∈ ra.index, outerLeftMul R A (ra.left i)
        ((HopfAlgebra.antipode R).rTensor A (Coalgebra.comul (μBar (ra.right i)))) := by
  change hopfAlpha R A ((μBar.lTensor A) (Coalgebra.comul a)) = _
  rw [← ra.eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.lTensor_tmul, hopfAlpha_tmul_eq_sum R A _ _ (ℛ R (μBar (ra.right i))),
    ← (ℛ R (μBar (ra.right i))).eq, map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- The coaction map `A →ₗ[R] (cyclicQuotient R A ⊗[R] A)` induced by `μBar : A →ₗ[R] A`. -/
noncomputable def coactionOfQuasiDeriv (μBar : A →ₗ[R] A) :
    A →ₗ[R] (cyclicQuotient R A ⊗[R] A) :=
  ((commutatorSubmodule R A).mkQ.rTensor A).comp (quasiDerivLift R μBar)

@[simp, grind =] theorem coactionOfQuasiDeriv_apply (μBar : A →ₗ[R] A) (a : A) :
    coactionOfQuasiDeriv R μBar a =
      ((commutatorSubmodule R A).mkQ.rTensor A) (quasiDerivLift R μBar a) := (rfl)

/-- Applying `reducedCoaction R` to `coactionOfQuasiDeriv R μBar` recovers `μBar` pointwise. -/
@[grind =] theorem reducedCoaction_coactionOfQuasiDeriv_apply (μBar : A →ₗ[R] A) (a : A) :
    reducedCoaction R (coactionOfQuasiDeriv R μBar) a = μBar a := by
  let φ : (A ⊗[R] A) →ₗ[R] A :=
    (TensorProduct.lid R A).toLinearMap.comp ((Coalgebra.counit (R := R) (A := A)).rTensor A)
  have hq : ((TensorProduct.lid R A).toLinearMap.comp ((cyclicCounit R A).rTensor A)).comp
      ((commutatorSubmodule R A).mkQ.rTensor A) = φ :=
    TensorProduct.ext' fun _ _ ↦ by simp [φ]
  have haux (x y : A) :
      φ (outerLeftMul R A x ((HopfAlgebra.antipode R).rTensor A (Coalgebra.comul y))) =
        Coalgebra.counit (R := R) x • y := by
    have hEq : φ.comp ((outerLeftMul R A x).comp ((HopfAlgebra.antipode R).rTensor A)) =
        Coalgebra.counit (R := R) x • φ :=
      TensorProduct.ext' fun _ _ ↦ by
        simp only [φ, LinearMap.comp_apply, LinearMap.rTensor_tmul, outerLeftMul_tmul,
          LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, Bialgebra.counit_mul,
          HopfAlgebra.counit_antipode, LinearMap.smul_apply, smul_smul]
    have hεy : φ (Coalgebra.comul (R := R) y) = y := by
      rw [← (ℛ R y).eq, map_sum]; simp [φ, Coalgebra.sum_counit_smul (ℛ R y)]
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, hεy] using
      DFunLike.congr_fun hEq (Coalgebra.comul (R := R) y)
  have h0 : reducedCoaction R (coactionOfQuasiDeriv R μBar) a = φ (quasiDerivLift R μBar a) := by
    simpa only [reducedCoaction_apply, coactionOfQuasiDeriv_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap] using DFunLike.congr_fun hq (quasiDerivLift R μBar a)
  rw [h0, quasiDerivLift_eq_sum R μBar (ℛ R a), map_sum]
  simp_rw [haux, ← map_smul, ← map_sum, Coalgebra.sum_counit_smul (ℛ R a)]

/-- `reducedCoaction R` is a left inverse to `coactionOfQuasiDeriv R`. -/
theorem reducedCoaction_coactionOfQuasiDeriv (μBar : A →ₗ[R] A) :
    reducedCoaction R (coactionOfQuasiDeriv R μBar) = μBar :=
  LinearMap.ext (reducedCoaction_coactionOfQuasiDeriv_apply R μBar)

/-- On an involutive Hopf algebra, every quasi-derivation `μBar` with respect to `ρ` induces a
coaction map `coactionOfQuasiDeriv R μBar` with respect to `foxDoubleBracket R ρ`. -/
theorem isCoactionMap_coactionOfQuasiDeriv
    (hS : Function.Involutive (HopfAlgebra.antipode R (A := A)))
    {ρ : A →ₗ[R] A →ₗ[R] A} {μBar : A →ₗ[R] A} (hμ : IsQuasiDerivation R ρ μBar) :
    IsCoactionMap R (foxDoubleBracket R ρ) (coactionOfQuasiDeriv R μBar) := by
  let q : (A ⊗[R] A) →ₗ[R] (cyclicQuotient R A ⊗[R] A) := (commutatorSubmodule R A).mkQ.rTensor A
  have hq_rot (x : A) (w) : q (outerLeftMul R A x w) = q (innerRightMul R A x w) :=
    DFunLike.congr_fun (show q.comp (outerLeftMul R A x) = q.comp (innerRightMul R A x) from
      TensorProduct.ext' fun u _ ↦ by
        simp only [q, LinearMap.comp_apply, outerLeftMul_tmul, innerRightMul_tmul,
          LinearMap.rTensor_tmul, Submodule.mkQ_apply]
        congr 1; rw [Submodule.Quotient.eq]; exact mul_sub_mul_mem_commutatorSubmodule R A x u) w
  have hq_outerRight (b : A) (w) :
      q (outerRightMul R A b w) = (LinearMap.mulRight R b).lTensor (cyclicQuotient R A) (q w) :=
    DFunLike.congr_fun (show q.comp (outerRightMul R A b) =
      ((LinearMap.mulRight R b).lTensor (cyclicQuotient R A)).comp q from
        TensorProduct.ext' fun _ _ ↦ by simp [q]) w
  have hq_innerLeft (a : A) (w) :
      q (innerLeftMul R A a w) = (LinearMap.mulLeft R a).lTensor (cyclicQuotient R A) (q w) :=
    DFunLike.congr_fun (show q.comp (innerLeftMul R A a) =
      ((LinearMap.mulLeft R a).lTensor (cyclicQuotient R A)).comp q from
        TensorProduct.ext' fun _ _ ↦ by simp [q]) w
  have hμ' (x y : A) : μBar (x * y) = μBar x * y + x * μBar y + ρ x y := hμ x y
  intro a b
  rw [coactionOfQuasiDeriv_apply, quasiDerivLift_eq_sum R μBar ((ℛ R a).mul (ℛ R b))]
  simp only [Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left, Coalgebra.Repr.mul_right,
    Finset.sum_product, hμ', map_sum, map_add, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · rw [coactionOfQuasiDeriv_apply, quasiDerivLift_eq_sum R μBar (ℛ R a), map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ∑ j ∈ (ℛ R b).index, q (outerLeftMul R A ((ℛ R a).left i * (ℛ R b).left j)
          ((HopfAlgebra.antipode R).rTensor A
            (Coalgebra.comul (μBar ((ℛ R a).right i) * (ℛ R b).right j)))) = _
      simp_rw [outerLeftMul_mul, ← map_sum q, ← map_sum (outerLeftMul R A ((ℛ R a).left i)),
        sum_outerLeftMul_antipode_rTensor_comul_mul, outerLeftMul_outerRightMul, hq_outerRight]
      rfl
    · rw [coactionOfQuasiDeriv_apply, quasiDerivLift_eq_sum R μBar (ℛ R b), map_sum, map_sum,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ∑ i ∈ (ℛ R a).index, q (outerLeftMul R A ((ℛ R a).left i * (ℛ R b).left j)
          ((HopfAlgebra.antipode R).rTensor A
            (Coalgebra.comul ((ℛ R a).right i * μBar ((ℛ R b).right j))))) = _
      simp_rw [outerLeftMul_mul, hq_rot, innerRightMul_outerLeftMul, ← map_sum q,
        ← map_sum (outerLeftMul R A ((ℛ R b).left j)),
        sum_innerRightMul_antipode_rTensor_comul_mul hS, ← innerLeftMul_outerLeftMul,
        hq_innerLeft]
      rfl
  · rw [foxDoubleBracket_eq_sum R ρ (ℛ R a) (ℛ R b), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      change q _ = q _; rw [outerLeftMul_mul, hq_rot, innerRightMul_outerLeftMul]

end CoactionHopf

/-! ### 3. General necklace cobracket on `cyclicQuotient R A` -/

section NecklaceCobracket

variable (R : Type u) {A : Type v} [CommRing R] [Ring A] [Algebra R A]

/-- Antisymmetrized cyclic projection `A →ₗ[R] (cyclicQuotient R A ⊗[R] cyclicQuotient R A)`
sending `a ↦ (id ⊗ mkQ) (μ a) - τ ((id ⊗ mkQ) (μ a))`. -/
def coactionCyclicAlt (μ : A →ₗ[R] (cyclicQuotient R A ⊗[R] A)) :
    A →ₗ[R] (cyclicQuotient R A ⊗[R] cyclicQuotient R A) :=
  let q : (cyclicQuotient R A ⊗[R] A) →ₗ[R] (cyclicQuotient R A ⊗[R] cyclicQuotient R A) :=
    (commutatorSubmodule R A).mkQ.lTensor (cyclicQuotient R A)
  (LinearMap.id - (TensorProduct.comm R (cyclicQuotient R A) (cyclicQuotient R A)).toLinearMap).comp
    (q.comp μ)

@[simp, grind =] theorem coactionCyclicAlt_apply (μ : A →ₗ[R] (cyclicQuotient R A ⊗[R] A)) (a : A) :
    coactionCyclicAlt R μ a =
      (commutatorSubmodule R A).mkQ.lTensor (cyclicQuotient R A) (μ a) -
        TensorProduct.comm R (cyclicQuotient R A) (cyclicQuotient R A)
          ((commutatorSubmodule R A).mkQ.lTensor (cyclicQuotient R A) (μ a)) := (rfl)

/-- For every coaction map `μ` with respect to a skew-symmetric bracket `B`, `coactionCyclicAlt R μ`
vanishes on `commutatorSubmodule R A`. -/
theorem commutatorSubmodule_le_ker_coactionCyclicAlt {B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)}
    (hB_skew : ∀ a b : A, B b a = -algTensorSwap R A (B a b))
    {μ : A →ₗ[R] (cyclicQuotient R A ⊗[R] A)} (hμ : IsCoactionMap R B μ) :
    commutatorSubmodule R A ≤ LinearMap.ker (coactionCyclicAlt R μ) := by
  let qR : (cyclicQuotient R A ⊗[R] A) →ₗ[R] (cyclicQuotient R A ⊗[R] cyclicQuotient R A) :=
    (commutatorSubmodule R A).mkQ.lTensor (cyclicQuotient R A)
  let q₂ : (A ⊗[R] A) →ₗ[R] (cyclicQuotient R A ⊗[R] cyclicQuotient R A) :=
    TensorProduct.map (commutatorSubmodule R A).mkQ (commutatorSubmodule R A).mkQ
  have hqR_comm (x : A) (w : cyclicQuotient R A ⊗[R] A) :
      qR ((LinearMap.mulRight R x).lTensor (cyclicQuotient R A) w) =
        qR ((LinearMap.mulLeft R x).lTensor (cyclicQuotient R A) w) :=
    DFunLike.congr_fun
      (show qR.comp ((LinearMap.mulRight R x).lTensor (cyclicQuotient R A)) =
        qR.comp ((LinearMap.mulLeft R x).lTensor (cyclicQuotient R A)) from
        TensorProduct.ext' fun _ y ↦ by
          simp only [qR, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.mulRight_apply,
            LinearMap.mulLeft_apply, Submodule.mkQ_apply]
          congr 1; rw [Submodule.Quotient.eq]; exact mul_sub_mul_mem_commutatorSubmodule R A y x) w
  have hq₂ (z : A ⊗[R] A) : qR (((commutatorSubmodule R A).mkQ.rTensor A) z) = q₂ z :=
    DFunLike.congr_fun (show qR.comp ((commutatorSubmodule R A).mkQ.rTensor A) = q₂ from
      TensorProduct.ext' fun _ _ ↦ by simp [qR, q₂]) z
  have hcomm_q₂ (z : A ⊗[R] A) :
      TensorProduct.comm R (cyclicQuotient R A) (cyclicQuotient R A) (q₂ z) =
        q₂ (algTensorSwap R A z) :=
    DFunLike.congr_fun
      (show (TensorProduct.comm R (cyclicQuotient R A) (cyclicQuotient R A)).toLinearMap.comp q₂ =
        q₂.comp (algTensorSwap R A) from TensorProduct.ext' fun _ _ ↦ by simp [q₂]) z
  refine (commutatorSubmodule_le_ker_iff (coactionCyclicAlt R μ)).mpr fun a b ↦ ?_
  have hab : qR (μ (a * b)) - qR (μ (b * a)) = q₂ (B a b) + q₂ (algTensorSwap R A (B a b)) := by
    rw [hμ a b, hμ b a, map_add, map_add, map_add, map_add, hqR_comm b (μ a), hqR_comm a (μ b),
      hq₂, hq₂, hB_skew a b, map_neg]
    abel
  rw [coactionCyclicAlt_apply, coactionCyclicAlt_apply]
  have h1 : qR (μ (a * b)) - TensorProduct.comm R _ _ (qR (μ (a * b))) -
      (qR (μ (b * a)) - TensorProduct.comm R _ _ (qR (μ (b * a)))) = 0 := by
    calc qR (μ (a * b)) - TensorProduct.comm R _ _ (qR (μ (a * b))) -
          (qR (μ (b * a)) - TensorProduct.comm R _ _ (qR (μ (b * a))))
        = (qR (μ (a * b)) - qR (μ (b * a))) -
            TensorProduct.comm R _ _ (qR (μ (a * b)) - qR (μ (b * a))) := by rw [map_sub]; abel
      _ = (q₂ (B a b) + q₂ (algTensorSwap R A (B a b))) -
            TensorProduct.comm R _ _ (q₂ (B a b) + q₂ (algTensorSwap R A (B a b))) := by rw [hab]
      _ = 0 := by rw [map_add, hcomm_q₂, hcomm_q₂, algTensorSwap_algTensorSwap]; abel
  exact sub_eq_zero.mp h1

/-- The **necklace cobracket** on `cyclicQuotient R A = A / [A, A]` descended from a coaction map
`μ` with respect to a skew-symmetric bracket `B`:
`necklaceCobracket R hB_skew hμ (mk a) = (id ⊗ mkQ) (μ a) - τ ((id ⊗ mkQ) (μ a))`. -/
def necklaceCobracket {B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)}
    (hB_skew : ∀ a b : A, B b a = -algTensorSwap R A (B a b))
    {μ : A →ₗ[R] (cyclicQuotient R A ⊗[R] A)} (hμ : IsCoactionMap R B μ) :
    cyclicQuotient R A →ₗ[R] (cyclicQuotient R A ⊗[R] cyclicQuotient R A) :=
  Submodule.liftQ (commutatorSubmodule R A) (coactionCyclicAlt R μ)
    (commutatorSubmodule_le_ker_coactionCyclicAlt R hB_skew hμ)

/-- Definitional unfolding of `necklaceCobracket`. -/
theorem necklaceCobracket_def {B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)}
    (hB_skew : ∀ a b : A, B b a = -algTensorSwap R A (B a b))
    {μ : A →ₗ[R] (cyclicQuotient R A ⊗[R] A)} (hμ : IsCoactionMap R B μ) :
    necklaceCobracket R hB_skew hμ =
      Submodule.liftQ (commutatorSubmodule R A) (coactionCyclicAlt R μ)
        (commutatorSubmodule_le_ker_coactionCyclicAlt R hB_skew hμ) := (rfl)

@[simp, grind =] theorem necklaceCobracket_mk {B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)}
    (hB_skew : ∀ a b : A, B b a = -algTensorSwap R A (B a b))
    {μ : A →ₗ[R] (cyclicQuotient R A ⊗[R] A)} (hμ : IsCoactionMap R B μ) (a : A) :
    necklaceCobracket R hB_skew hμ (Submodule.Quotient.mk a) = coactionCyclicAlt R μ a := (rfl)

/-- Every necklace cobracket is skew-symmetric under the tensor swap on `cyclicQuotient R A`. -/
theorem necklaceCobracket_skew {B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)}
    (hB_skew : ∀ a b : A, B b a = -algTensorSwap R A (B a b))
    {μ : A →ₗ[R] (cyclicQuotient R A ⊗[R] A)} (hμ : IsCoactionMap R B μ)
    (x : cyclicQuotient R A) :
    TensorProduct.comm R (cyclicQuotient R A) (cyclicQuotient R A)
        (necklaceCobracket R hB_skew hμ x) =
      -necklaceCobracket R hB_skew hμ x := by
  have hcomm (z : cyclicQuotient R A ⊗[R] cyclicQuotient R A) :
      TensorProduct.comm R (cyclicQuotient R A) (cyclicQuotient R A)
        (TensorProduct.comm R (cyclicQuotient R A) (cyclicQuotient R A) z) = z := by
    conv_lhs => arg 2; rw [← TensorProduct.comm_symm]
    exact LinearEquiv.apply_symm_apply _ z
  induction x using Submodule.Quotient.induction_on with
  | _ a =>
    simp only [necklaceCobracket_mk, coactionCyclicAlt_apply, map_sub, hcomm, neg_sub]

end NecklaceCobracket

section QuasiDerivNecklaceCobracket

variable (R : Type u) {A : Type v} [CommRing R] [Ring A] [HopfAlgebra R A]

/-- On an involutive Hopf algebra, the necklace cobracket on `cyclicQuotient R A` induced by a
quasi-derivation `μBar` with respect to a skew-symmetric Fox pairing `ρ`. -/
noncomputable def quasiDerivNecklaceCobracket
    (hS : Function.Involutive (HopfAlgebra.antipode R (A := A)))
    {ρ : A →ₗ[R] A →ₗ[R] A} (hρ : IsSkewFoxPairing R ρ)
    {μBar : A →ₗ[R] A} (hμ : IsQuasiDerivation R ρ μBar) :
    cyclicQuotient R A →ₗ[R] (cyclicQuotient R A ⊗[R] cyclicQuotient R A) :=
  necklaceCobracket R (isDoubleBracket_foxDoubleBracket R hS hρ).skew
    (isCoactionMap_coactionOfQuasiDeriv R hS hμ)

/-- Definitional unfolding of `quasiDerivNecklaceCobracket`. -/
theorem quasiDerivNecklaceCobracket_def
    (hS : Function.Involutive (HopfAlgebra.antipode R (A := A)))
    {ρ : A →ₗ[R] A →ₗ[R] A} (hρ : IsSkewFoxPairing R ρ)
    {μBar : A →ₗ[R] A} (hμ : IsQuasiDerivation R ρ μBar) :
    quasiDerivNecklaceCobracket R hS hρ hμ =
      necklaceCobracket R (isDoubleBracket_foxDoubleBracket R hS hρ).skew
        (isCoactionMap_coactionOfQuasiDeriv R hS hμ) := (rfl)

/-- Explicit formula `|d_{μ̄}(a)| - |P_{21} d_{μ̄}(a)|` for `quasiDerivNecklaceCobracket`. -/
@[simp, grind =] theorem quasiDerivNecklaceCobracket_mk
    (hS : Function.Involutive (HopfAlgebra.antipode R (A := A)))
    {ρ : A →ₗ[R] A →ₗ[R] A} (hρ : IsSkewFoxPairing R ρ)
    {μBar : A →ₗ[R] A} (hμ : IsQuasiDerivation R ρ μBar) (a : A) :
    quasiDerivNecklaceCobracket R hS hρ hμ (Submodule.Quotient.mk a) =
      TensorProduct.map (commutatorSubmodule R A).mkQ (commutatorSubmodule R A).mkQ
        (quasiDerivLift R μBar a - algTensorSwap R A (quasiDerivLift R μBar a)) := by
  let q₂ : (A ⊗[R] A) →ₗ[R] (cyclicQuotient R A ⊗[R] cyclicQuotient R A) :=
    TensorProduct.map (commutatorSubmodule R A).mkQ (commutatorSubmodule R A).mkQ
  have h1 (z : A ⊗[R] A) :
      ((commutatorSubmodule R A).mkQ.lTensor (cyclicQuotient R A))
        (((commutatorSubmodule R A).mkQ.rTensor A) z) = q₂ z :=
    DFunLike.congr_fun (show ((commutatorSubmodule R A).mkQ.lTensor (cyclicQuotient R A)).comp
      ((commutatorSubmodule R A).mkQ.rTensor A) = q₂ from
        TensorProduct.ext' fun _ _ ↦ by simp [q₂]) z
  have h2 (z : A ⊗[R] A) :
      TensorProduct.comm R (cyclicQuotient R A) (cyclicQuotient R A) (q₂ z) =
        q₂ (algTensorSwap R A z) :=
    DFunLike.congr_fun
      (show (TensorProduct.comm R (cyclicQuotient R A) (cyclicQuotient R A)).toLinearMap.comp q₂ =
        q₂.comp (algTensorSwap R A) from TensorProduct.ext' fun _ _ ↦ by simp [q₂]) z
  rw [quasiDerivNecklaceCobracket_def, necklaceCobracket_mk, coactionCyclicAlt_apply,
    coactionOfQuasiDeriv_apply, h1, h2, map_sub]

/-- Skew-symmetry of `quasiDerivNecklaceCobracket` under the tensor swap. -/
theorem quasiDerivNecklaceCobracket_skew
    (hS : Function.Involutive (HopfAlgebra.antipode R (A := A)))
    {ρ : A →ₗ[R] A →ₗ[R] A} (hρ : IsSkewFoxPairing R ρ)
    {μBar : A →ₗ[R] A} (hμ : IsQuasiDerivation R ρ μBar) (x : cyclicQuotient R A) :
    TensorProduct.comm R (cyclicQuotient R A) (cyclicQuotient R A)
        (quasiDerivNecklaceCobracket R hS hρ hμ x) =
      -quasiDerivNecklaceCobracket R hS hρ hμ x :=
  necklaceCobracket_skew R (isDoubleBracket_foxDoubleBracket R hS hρ).skew
    (isCoactionMap_coactionOfQuasiDeriv R hS hμ) x

end QuasiDerivNecklaceCobracket

/-! ### 4. Fox derivatives to double derivations -/

section FoxToDoubleDeriv

variable (R : Type u) {A : Type v} [CommRing R] [Ring A] [HopfAlgebra R A]

/-- The double derivation `D δ_R := hopfAlpha ∘ (id ⊗ δ_R) ∘ Δ` induced by a right Fox derivative
`δR` on an arbitrary Hopf algebra `A`. -/
noncomputable def doubleDerivOfRightFox (δR : A →ₗ[R] A) (hδ : IsRightFoxDeriv R δR) :
    DoubleDerivation R A where
  toLinearMap := quasiDerivLift R δR
  map_one_eq_zero' := by
    change hopfAlpha R A ((δR.lTensor A) (Coalgebra.comul (1 : A))) = 0
    rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul, hδ.map_one,
      TensorProduct.tmul_zero, map_zero]
  leibniz' a b := by
    rw [quasiDerivLift_eq_sum R δR ((ℛ R a).mul (ℛ R b))]
    simp only [Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left, Coalgebra.Repr.mul_right,
      Finset.sum_product, hδ.map_mul, map_add, map_smul, Finset.sum_add_distrib]
    rw [add_comm]; congr 1
    · rw [quasiDerivLift_eq_sum R δR (ℛ R b), map_sum, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [outerLeftMul_mul, sum_counit_outerLeftMul]
    · rw [quasiDerivLift_eq_sum R δR (ℛ R a), map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [outerLeftMul_mul, ← map_sum (outerLeftMul R A ((ℛ R a).left i)),
        sum_outerLeftMul_antipode_rTensor_comul_mul, outerLeftMul_outerRightMul]

@[simp, grind =] theorem doubleDerivOfRightFox_apply (δR : A →ₗ[R] A) (hδ : IsRightFoxDeriv R δR)
    (a : A) :
    doubleDerivOfRightFox R δR hδ a = hopfAlpha R A ((δR.lTensor A) (Coalgebra.comul a)) := (rfl)

private noncomputable def leftFoxLift (δL : A →ₗ[R] A) : A →ₗ[R] (A ⊗[R] A) :=
  (hopfBeta R A).toLinearMap.comp ((δL.lTensor A).comp (Coalgebra.comul (R := R)))

private theorem leftFoxLift_eq_sum (δL : A →ₗ[R] A) {ι : Type*} {a : A}
    (ra : Coalgebra.Repr R a ι) :
    leftFoxLift R δL a =
      ∑ i ∈ ra.index, outerRightMul R A (ra.left i)
        ((HopfAlgebra.antipode R).lTensor A (Coalgebra.comul (δL (ra.right i)))) := by
  change hopfBeta R A ((δL.lTensor A) (Coalgebra.comul a)) = _
  rw [← ra.eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.lTensor_tmul, hopfBeta_tmul_eq_sum R A _ _ (ℛ R (δL (ra.right i))),
    ← (ℛ R (δL (ra.right i))).eq, map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

private theorem sum_cocomm_outerRightMul_antipode_lTensor_comul_mul
    [Coalgebra.IsCocomm R A] (a y : A) :
    ∑ i ∈ (ℛ R a).index, outerRightMul R A ((ℛ R a).left i)
        ((HopfAlgebra.antipode R).lTensor A (Coalgebra.comul ((ℛ R a).right i * y))) =
      outerLeftMul R A a ((HopfAlgebra.antipode R).lTensor A (Coalgebra.comul y)) := by
  have hswap (z : A) :
      algTensorSwap R A ((HopfAlgebra.antipode R).rTensor A (Coalgebra.comul z)) =
        (HopfAlgebra.antipode R).lTensor A (Coalgebra.comul z) := by
    simpa only [LinearMap.comp_apply, tensorSwap_def, LinearEquiv.coe_toLinearMap,
      Coalgebra.comm_comul R z] using DFunLike.congr_fun
      (show (algTensorSwap R A).comp ((HopfAlgebra.antipode R).rTensor A) =
        ((HopfAlgebra.antipode R).lTensor A).comp (algTensorSwap R A) from
        TensorProduct.ext' fun _ _ ↦ by simp) (Coalgebra.comul (R := R) z)
  simpa only [map_sum, tensorSwap_innerRightMul, tensorSwap_innerLeftMul, hswap] using
    congrArg (algTensorSwap R A) (sum_cocomm_innerRightMul_antipode_rTensor_comul_mul (R := R) a y)

/-- The double derivation `D δ_L := hopfBeta ∘ (id ⊗ δ_L) ∘ Δ` induced by a left Fox derivative
`δL` on a cocommutative Hopf algebra `A`. -/
noncomputable def doubleDerivOfLeftFox [Coalgebra.IsCocomm R A] (δL : A →ₗ[R] A)
    (hδ : IsLeftFoxDeriv R δL) : DoubleDerivation R A where
  toLinearMap := leftFoxLift R δL
  map_one_eq_zero' := by
    change hopfBeta R A ((δL.lTensor A) (Coalgebra.comul (1 : A))) = 0
    rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul, hδ.map_one,
      TensorProduct.tmul_zero, map_zero]
  leibniz' a b := by
    rw [leftFoxLift_eq_sum R δL ((ℛ R a).mul (ℛ R b))]
    simp only [Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left, Coalgebra.Repr.mul_right,
      Finset.sum_product, hδ.map_mul, map_add, map_smul, Finset.sum_add_distrib]
    congr 1
    · rw [leftFoxLift_eq_sum R δL (ℛ R b), map_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [outerRightMul_mul, ← map_sum (outerRightMul R A ((ℛ R b).left j)),
        sum_cocomm_outerRightMul_antipode_lTensor_comul_mul, outerLeftMul_outerRightMul]
    · rw [leftFoxLift_eq_sum R δL (ℛ R a), map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [outerRightMul_mul, sum_counit_outerRightMul]

@[simp, grind =] theorem doubleDerivOfLeftFox_apply [Coalgebra.IsCocomm R A] (δL : A →ₗ[R] A)
    (hδ : IsLeftFoxDeriv R δL) (a : A) :
    doubleDerivOfLeftFox R δL hδ a = hopfBeta R A ((δL.lTensor A) (Coalgebra.comul a)) := (rfl)

end FoxToDoubleDeriv

/-! ### 5. Nontrivial witnesses on `MonoidAlgebra ℤ (Multiplicative ℤ)` -/

section Witnesses

local notation "LaurentZ" => MonoidAlgebra ℤ (Multiplicative ℤ)

private noncomputable def laurentGen : LaurentZ :=
  MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℤ)

private noncomputable def laurentSkewElem : LaurentZ :=
  MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℤ) -
    MonoidAlgebra.single (Multiplicative.ofAdd (-1 : ℤ)) (1 : ℤ)

private theorem counit_laurentGen : Coalgebra.counit (R := ℤ) laurentGen = 1 := by
  simp [laurentGen]

/-- Nonzero quasi-derivation `a ↦ -(a - ε(a)) * (t - t⁻¹)` for `laurentSkewInnerFoxPairing`. -/
noncomputable def laurentQuasiDeriv : LaurentZ →ₗ[ℤ] LaurentZ :=
  -(LinearMap.mulRight ℤ laurentSkewElem).comp laurentAugFoxDeriv

@[simp, grind =] theorem laurentQuasiDeriv_apply (a : LaurentZ) :
    laurentQuasiDeriv a =
      -((a - algebraMap ℤ LaurentZ (Coalgebra.counit a)) *
        (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℤ) -
          MonoidAlgebra.single (Multiplicative.ofAdd (-1 : ℤ)) (1 : ℤ))) := by
  simp [laurentQuasiDeriv, laurentSkewElem]

/-- Positive witness: `laurentQuasiDeriv` is a nonzero quasi-derivation for
`laurentSkewInnerFoxPairing` and induces a coaction map for its double bracket. -/
theorem isQuasiDerivation_laurentQuasiDeriv :
    IsQuasiDerivation ℤ laurentSkewInnerFoxPairing laurentQuasiDeriv ∧
      IsCoactionMap ℤ (foxDoubleBracket ℤ laurentSkewInnerFoxPairing)
        (coactionOfQuasiDeriv ℤ laurentQuasiDeriv) ∧ laurentQuasiDeriv ≠ 0 := by
  have hS : Function.Involutive (HopfAlgebra.antipode ℤ (A := LaurentZ)) :=
    fun x ↦ TauCeti.HopfAlgebra.antipode_antipode x
  have hq : IsQuasiDerivation ℤ laurentSkewInnerFoxPairing laurentQuasiDeriv := fun a b ↦ by
    simp only [laurentQuasiDeriv_apply, laurentSkewInnerFoxPairing_apply, Bialgebra.counit_mul,
      map_mul]
    ring
  refine ⟨hq, isCoactionMap_coactionOfQuasiDeriv ℤ hS hq, fun h ↦ ?_⟩
  have hc := congrArg (fun f : LaurentZ ↦ f.coeff (Multiplicative.ofAdd (2 : ℤ)))
    (DFunLike.congr_fun h laurentGen)
  rw [laurentQuasiDeriv_apply, counit_laurentGen, map_one] at hc
  simp only [laurentGen, LinearMap.zero_apply, MonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    MonoidAlgebra.coeff_neg, Finsupp.neg_apply, sub_mul, mul_sub, mul_one, one_mul,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, ← ofAdd_add, Equiv.apply_eq_iff_eq] at hc
  norm_num at hc

/-- Euler degree derivation `t^k ↦ k • t^k` on `MonoidAlgebra ℤ (Multiplicative ℤ)`, serving as a
nonzero quasi-derivation with respect to the zero Fox pairing. -/
noncomputable def laurentEulerDeriv : LaurentZ →ₗ[ℤ] LaurentZ :=
  (Finsupp.lsum ℤ fun g : Multiplicative ℤ ↦
    Multiplicative.toAdd g • MonoidAlgebra.lsingle (R := ℤ) g).comp
      (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

@[simp, grind =] theorem laurentEulerDeriv_single (g : Multiplicative ℤ) (c : ℤ) :
    laurentEulerDeriv (MonoidAlgebra.single g c) =
      MonoidAlgebra.single g (Multiplicative.toAdd g * c) := by
  have h1 : (MonoidAlgebra.coeffLinearEquiv ℤ) (MonoidAlgebra.single g c) = Finsupp.single g c :=
    Finsupp.ext fun x ↦ by simp [MonoidAlgebra.coeff_single]
  simp only [laurentEulerDeriv, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h1,
    Finsupp.lsum_single, LinearMap.smul_apply, MonoidAlgebra.lsingle_apply,
    MonoidAlgebra.smul_single, smul_eq_mul]

/-- Positive witness: `laurentEulerDeriv` is a quasi-derivation with respect to `0`. -/
theorem isQuasiDerivation_zero_laurentEulerDeriv :
    IsQuasiDerivation ℤ (0 : LaurentZ →ₗ[ℤ] LaurentZ →ₗ[ℤ] LaurentZ) laurentEulerDeriv := by
  let lhs : LaurentZ →ₗ[ℤ] LaurentZ →ₗ[ℤ] LaurentZ :=
    { toFun a := laurentEulerDeriv.comp (LinearMap.mulLeft ℤ a)
      map_add' _ _ := LinearMap.ext fun _ ↦ by simp [add_mul]
      map_smul' r a := LinearMap.ext fun b ↦ by
        change laurentEulerDeriv ((r • a) * b) = r • laurentEulerDeriv (a * b)
        rw [smul_mul_assoc, map_smul] }
  let rhs : LaurentZ →ₗ[ℤ] LaurentZ →ₗ[ℤ] LaurentZ :=
    (LinearMap.mul ℤ LaurentZ).compl₁₂ laurentEulerDeriv LinearMap.id +
      (LinearMap.mul ℤ LaurentZ).compl₁₂ LinearMap.id laurentEulerDeriv
  have hbil : lhs = rhs := by
    refine MonoidAlgebra.lhom_ext' fun g₁ ↦ LinearMap.ext fun c₁ ↦
      MonoidAlgebra.lhom_ext' fun g₂ ↦ LinearMap.ext fun c₂ ↦ ?_
    simp only [lhs, rhs, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.id_apply,
      MonoidAlgebra.lsingle_apply, LinearMap.mul_apply', MonoidAlgebra.single_mul_single,
      laurentEulerDeriv_single, toAdd_mul, ← MonoidAlgebra.single_add]
    congr 1; ring
  intro a b
  have h := DFunLike.congr_fun (DFunLike.congr_fun hbil a) b
  simpa only [lhs, rhs, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.id_apply,
    LinearMap.mul_apply', LinearMap.zero_apply, add_zero] using h

/-- Positive witness: the necklace cobracket `quasiDerivNecklaceCobracket` induced by
`laurentEulerDeriv` is nonzero on `cyclicQuotient ℤ (MonoidAlgebra ℤ (Multiplicative ℤ))`. -/
theorem exists_quasiDerivNecklaceCobracket_laurentEulerDeriv_ne_zero :
    ∃ hS : Function.Involutive (HopfAlgebra.antipode ℤ (A := LaurentZ)),
      quasiDerivNecklaceCobracket ℤ hS (isSkewFoxPairing_zero ℤ)
        isQuasiDerivation_zero_laurentEulerDeriv ≠ 0 := by
  have hS : Function.Involutive (HopfAlgebra.antipode ℤ (A := LaurentZ)) :=
    fun x ↦ TauCeti.HopfAlgebra.antipode_antipode x
  refine ⟨hS, ?_⟩
  let coeff1 : LaurentZ →ₗ[ℤ] ℤ :=
    (Finsupp.lapply (Multiplicative.ofAdd (1 : ℤ))).comp
      (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap
  have hker : commutatorSubmodule ℤ LaurentZ ≤ LinearMap.ker coeff1 :=
    (commutatorSubmodule_le_ker_iff coeff1).mpr fun x y ↦ by rw [mul_comm]
  let qCoeff1 : cyclicQuotient ℤ LaurentZ →ₗ[ℤ] ℤ := Submodule.liftQ _ coeff1 hker
  let evalBilin : cyclicQuotient ℤ LaurentZ →ₗ[ℤ] cyclicQuotient ℤ LaurentZ →ₗ[ℤ] ℤ :=
    { toFun x := cyclicCounit ℤ LaurentZ x • qCoeff1
      map_add' _ _ := by ext; simp [add_smul]
      map_smul' _ _ := by ext; simp [mul_smul] }
  let eval : (cyclicQuotient ℤ LaurentZ ⊗[ℤ] cyclicQuotient ℤ LaurentZ) →ₗ[ℤ] ℤ :=
    TensorProduct.lift evalBilin
  have hlift : quasiDerivLift ℤ laurentEulerDeriv laurentGen = (1 : LaurentZ) ⊗ₜ[ℤ] laurentGen := by
    have hcomul : Coalgebra.comul (R := ℤ) laurentGen = laurentGen ⊗ₜ[ℤ] laurentGen := by
      simp [laurentGen]
    have hval : laurentEulerDeriv laurentGen = laurentGen := by
      simp [laurentGen]
    change hopfAlpha ℤ LaurentZ
      ((laurentEulerDeriv.lTensor LaurentZ) (Coalgebra.comul laurentGen)) = _
    rw [hcomul, LinearMap.lTensor_tmul, hval, hopfAlpha_tmul, hcomul, TensorProduct.map_tmul,
      LinearMap.id_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    simp [laurentGen, MonoidAlgebra.antipode_single, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.one_def]
  intro h0
  have hmk := quasiDerivNecklaceCobracket_mk ℤ hS (isSkewFoxPairing_zero ℤ)
    isQuasiDerivation_zero_laurentEulerDeriv laurentGen
  have hev := congrArg eval ((DFunLike.congr_fun h0 (Submodule.Quotient.mk laurentGen)).symm.trans
    hmk).symm
  rw [hlift, tensorSwap_tmul, map_sub, TensorProduct.map_tmul, TensorProduct.map_tmul,
    Submodule.mkQ_apply, Submodule.mkQ_apply, LinearMap.zero_apply, map_zero, map_sub] at hev
  have h1 : eval (Submodule.Quotient.mk (1 : LaurentZ) ⊗ₜ[ℤ] Submodule.Quotient.mk laurentGen) =
      1 := by
    change evalBilin (Submodule.Quotient.mk 1) (Submodule.Quotient.mk laurentGen) = 1
    simp [evalBilin, qCoeff1, coeff1, laurentGen]
  have h2 : eval (Submodule.Quotient.mk laurentGen ⊗ₜ[ℤ] Submodule.Quotient.mk (1 : LaurentZ)) =
      0 := by
    change evalBilin (Submodule.Quotient.mk laurentGen) (Submodule.Quotient.mk 1) = 0
    simp [evalBilin, qCoeff1, coeff1, MonoidAlgebra.one_def, ← ofAdd_zero]
  rw [h1, h2] at hev
  norm_num at hev

/-- Positive witnesses: `doubleDerivOfRightFox` and `doubleDerivOfLeftFox` applied to
`laurentAugFoxDeriv` are both nonzero double derivations. -/
theorem doubleDerivOfFox_laurentAugFoxDeriv_ne_zero :
    doubleDerivOfRightFox ℤ laurentAugFoxDeriv isRightFoxDeriv_laurentAugFoxDeriv.1 ≠ 0 ∧
      doubleDerivOfLeftFox ℤ laurentAugFoxDeriv isLeftFoxDeriv_laurentAugFoxDeriv.1 ≠ 0 := by
  have hcomul : Coalgebra.comul (R := ℤ) laurentGen = laurentGen ⊗ₜ[ℤ] laurentGen := by
    simp [laurentGen]
  have hcomul1 : Coalgebra.comul (R := ℤ) (1 : LaurentZ) = (1 : LaurentZ) ⊗ₜ[ℤ] (1 : LaurentZ) := by
    rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  have haug : laurentAugFoxDeriv laurentGen = laurentGen - 1 := by
    rw [laurentAugFoxDeriv_apply, counit_laurentGen, map_one]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hval : doubleDerivOfRightFox ℤ laurentAugFoxDeriv isRightFoxDeriv_laurentAugFoxDeriv.1
        laurentGen = 0 := by rw [h]; rfl
    rw [doubleDerivOfRightFox_apply, hcomul, LinearMap.lTensor_tmul, haug, TensorProduct.tmul_sub,
      map_sub, hopfAlpha_tmul, hopfAlpha_tmul, hcomul, hcomul1, TensorProduct.map_tmul,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul,
      HopfAlgebra.antipode_one, mul_one] at hval
    have hc := congrArg
      (fun w : LaurentZ ⊗[ℤ] LaurentZ ↦
        (TensorProduct.lid ℤ LaurentZ ((Coalgebra.counit (R := ℤ)).rTensor LaurentZ w)).coeff
          (Multiplicative.ofAdd (1 : ℤ))) hval
    simp only [map_sub, LinearMap.rTensor_tmul, Bialgebra.counit_mul, HopfAlgebra.counit_antipode,
      counit_laurentGen, mul_one, TensorProduct.lid_tmul, one_smul, map_zero,
      MonoidAlgebra.coeff_zero, Finsupp.zero_apply, MonoidAlgebra.coeff_sub, Finsupp.sub_apply]
      at hc
    simp only [laurentGen, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      ← ofAdd_zero, Equiv.apply_eq_iff_eq] at hc
    norm_num at hc
  · have hval : doubleDerivOfLeftFox ℤ laurentAugFoxDeriv isLeftFoxDeriv_laurentAugFoxDeriv.1
        laurentGen = 0 := by rw [h]; rfl
    rw [doubleDerivOfLeftFox_apply, hcomul, LinearMap.lTensor_tmul, haug, TensorProduct.tmul_sub,
      map_sub, hopfBeta_tmul, hopfBeta_tmul, hcomul, hcomul1, TensorProduct.map_tmul,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one,
      HopfAlgebra.antipode_one, one_mul] at hval
    have hc := congrArg
      (fun w : LaurentZ ⊗[ℤ] LaurentZ ↦
        (TensorProduct.rid ℤ LaurentZ ((Coalgebra.counit (R := ℤ)).lTensor LaurentZ w)).coeff
          (Multiplicative.ofAdd (1 : ℤ))) hval
    simp only [map_sub, LinearMap.lTensor_tmul, Bialgebra.counit_mul, HopfAlgebra.counit_antipode,
      counit_laurentGen, mul_one, TensorProduct.rid_tmul, one_smul, map_zero,
      MonoidAlgebra.coeff_zero, Finsupp.zero_apply, MonoidAlgebra.coeff_sub, Finsupp.sub_apply]
      at hc
    simp only [laurentGen, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      ← ofAdd_zero, Equiv.apply_eq_iff_eq] at hc
    norm_num at hc

/-- Negative witnesses: `LinearMap.id` fails `IsQuasiDerivation ℤ 0`, and
`a ↦ mk 1 ⊗ₜ a` fails `IsCoactionMap ℤ 0`. -/
theorem not_isQuasiDerivation_and_not_isCoactionMap_laurent :
    ¬ IsQuasiDerivation ℤ (0 : LaurentZ →ₗ[ℤ] LaurentZ →ₗ[ℤ] LaurentZ) LinearMap.id ∧
      ¬ IsCoactionMap ℤ (0 : LaurentZ →ₗ[ℤ] LaurentZ →ₗ[ℤ] (LaurentZ ⊗[ℤ] LaurentZ))
        (TensorProduct.mk ℤ (cyclicQuotient ℤ LaurentZ) LaurentZ (Submodule.Quotient.mk 1)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h 1 1; simp only [mul_one, LinearMap.id_apply, LinearMap.zero_apply, add_zero] at h1
    have hc := congrArg (fun f : LaurentZ ↦ f.coeff (1 : Multiplicative ℤ)) h1
    simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single] at hc
  · have h1 := isQuasiDerivation_reducedCoaction ℤ h 1 1
    have h0 : counitLeftTensor (R := ℤ) (A := LaurentZ) 0 1 1 = 0 := by
      rw [counitLeftTensor_apply]; simp
    have h1' : reducedCoaction ℤ
        (TensorProduct.mk ℤ (cyclicQuotient ℤ LaurentZ) LaurentZ (Submodule.Quotient.mk 1))
        (1 * 1) =
        reducedCoaction ℤ
          (TensorProduct.mk ℤ (cyclicQuotient ℤ LaurentZ) LaurentZ (Submodule.Quotient.mk 1)) 1 *
            1 +
          1 * reducedCoaction ℤ
            (TensorProduct.mk ℤ (cyclicQuotient ℤ LaurentZ) LaurentZ (Submodule.Quotient.mk 1)) 1 +
          0 := h1.trans (congrArg _ h0)
    simp only [mul_one, reducedCoaction_apply, TensorProduct.mk_apply, LinearMap.rTensor_tmul,
      cyclicCounit_mk, Bialgebra.counit_one, TensorProduct.lid_tmul, one_smul, add_zero] at h1'
    have hc := congrArg (fun f : LaurentZ ↦ f.coeff (1 : Multiplicative ℤ)) h1'
    simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single] at hc

end Witnesses

end TauCeti
