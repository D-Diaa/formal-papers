module

public import PaperLib.Algebra.AntiDendriform.Coalgebra

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Coboundary Anti-Dendriform Coalgebras and the Anti-Dendriform Yang-Baxter Equation

This module develops tensor-leg bilinear operations in `A ⊗[R] (A ⊗[R] A)`, proves the exact
coboundary coalgebra characterizations `(CD7)`–`(CD10)` and anti-dendriform D-bialgebra
characterization `(CD3)`–`(CD10)` over an arbitrary commutative ring `R`, introduces the
anti-dendriform Yang-Baxter equation (`adYBETensor`, `IsADYBESolution`), proves its cyclic
symmetries and skew-symmetric coboundary specializations, and provides nontrivial `ℚ`-witnesses.

## Main declarations

- `AntiDendriform.cyclicPerm123`, `AntiDendriform.cyclicPerm132`, `AntiDendriform.mapLeg1`,
  `AntiDendriform.mapLeg2`, `AntiDendriform.mapLeg3`: cyclic permutations and slot maps.
- `AntiDendriform.leg12Op13`, `AntiDendriform.leg23Op12`, `AntiDendriform.leg13Op23`, together with
  `leg12Succ13`, `leg12Prec13`, `leg12Dot13`, `leg23Succ12`, `leg23Prec12`, `leg23Dot12`,
  `leg13Succ23`, `leg13Prec23`, `leg13Dot23`: general and anti-dendriform tensor-leg bilinear maps.
- `AntiDendriform.IsCoboundaryCD7`–`AntiDendriform.IsCoboundaryCD10`,
  `AntiDendriform.isCoalgebra_coboundary_iff`, `AntiDendriform.isDBialgebra_coboundary_iff`:
  explicit difference/sum formulas and exact `(CD7)`–`(CD10)` and `(CD3)`–`(CD10)` criteria.
- `AntiDendriform.adYBETensor`, `AntiDendriform.IsADYBESolution`,
  `AntiDendriform.cyclicPerm123_adYBETensor_of_skewSymm`,
  `AntiDendriform.cyclicPerm132_adYBETensor_of_skewSymm`,
  `AntiDendriform.isDBialgebra_coboundary_skewSymm_iff`,
  `AntiDendriform.IsADYBESolution.isDBialgebra_coboundary_of_skewSymm`: the anti-dendriform
  Yang-Baxter equation, cyclic symmetries, and skew-symmetric coboundary D-bialgebra theory.
- `AntiDendriform.exists_nonzero_skewSymm_isADYBESolution`,
  `AntiDendriform.exists_skewSymm_not_isADYBESolution`,
  `AntiDendriform.TruncatedCubic.isDBialgebra_and_not_isADYBESolution`: nontrivial `ℚ`-witnesses.
-/

@[expose] public section

open scoped TensorProduct

namespace AntiDendriform

open AntiDendriformModule

/-! ### 1. Triple-tensor permutations, slot maps, and tensor-leg operations -/

section TensorLegs
variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

private lemma tripleTensor_ext {P : Type*} [AddCommMonoid P] [Module R P]
    {f g : A ⊗[R] (A ⊗[R] A) →ₗ[R] P}
    (h : ∀ x y z : A, f (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = g (x ⊗ₜ[R] (y ⊗ₜ[R] z))) : f = g := by
  have hc : TensorProduct.curry f = TensorProduct.curry g :=
    LinearMap.ext fun x ↦ TensorProduct.ext' fun y z ↦ h x y z
  exact TensorProduct.ext' fun x yz ↦ LinearMap.congr_fun (LinearMap.congr_fun hc x) yz

private lemma eq_of_bilin_tmul {P : Type*} [AddCommMonoid P] [Module R P]
    (B₁ B₂ : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] P)
    (h : ∀ a b c d : A, B₁ (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = B₂ (a ⊗ₜ[R] b) (c ⊗ₜ[R] d))
    (s t : A ⊗[R] A) : B₁ s t = B₂ s t :=
  LinearMap.congr_fun
    (LinearMap.congr_fun (TensorProduct.ext' fun a b ↦ TensorProduct.ext' fun c d ↦ h a b c d) s) t

/-- Cyclic permutation `σ₁₂₃` on `A ⊗[R] (A ⊗[R] A)` sending `x ⊗ₜ (y ⊗ₜ z)` to `z ⊗ₜ (x ⊗ₜ y)`. -/
def cyclicPerm123 : A ⊗[R] (A ⊗[R] A) ≃ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  (TensorProduct.assoc R A A A).symm.trans (TensorProduct.comm R (A ⊗[R] A) A)

/-- Definitional formula for `AntiDendriform.cyclicPerm123`. -/
theorem cyclicPerm123_def : cyclicPerm123 (R := R) (A := A) =
    (TensorProduct.assoc R A A A).symm.trans (TensorProduct.comm R (A ⊗[R] A) A) := rfl

@[simp, grind =] theorem cyclicPerm123_tmul (x y z : A) :
    cyclicPerm123 (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = z ⊗ₜ[R] (x ⊗ₜ[R] y) := rfl

/-- Cyclic permutation `σ₁₃₂` on `A ⊗[R] (A ⊗[R] A)` sending `x ⊗ₜ (y ⊗ₜ z)` to `y ⊗ₜ (z ⊗ₜ x)`. -/
def cyclicPerm132 : A ⊗[R] (A ⊗[R] A) ≃ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  (TensorProduct.comm R A (A ⊗[R] A)).trans (TensorProduct.assoc R A A A)

/-- Definitional formula for `AntiDendriform.cyclicPerm132`. -/
theorem cyclicPerm132_def : cyclicPerm132 (R := R) (A := A) =
    (TensorProduct.comm R A (A ⊗[R] A)).trans (TensorProduct.assoc R A A A) := rfl

@[simp, grind =] theorem cyclicPerm132_tmul (x y z : A) :
    cyclicPerm132 (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = y ⊗ₜ[R] (z ⊗ₜ[R] x) := rfl

/-- The inverse of `cyclicPerm123` is `cyclicPerm132`. -/
@[simp, grind =] theorem cyclicPerm123_symm :
    (cyclicPerm123 (R := R) (A := A)).symm = cyclicPerm132 :=
  LinearEquiv.toLinearMap_injective <| tripleTensor_ext fun _ _ _ ↦ rfl

/-- The inverse of `cyclicPerm132` is `cyclicPerm123`. -/
@[simp, grind =] theorem cyclicPerm132_symm :
    (cyclicPerm132 (R := R) (A := A)).symm = cyclicPerm123 :=
  LinearEquiv.toLinearMap_injective <| tripleTensor_ext fun _ _ _ ↦ rfl

@[simp, grind =] theorem cyclicPerm123_cyclicPerm132 (t : A ⊗[R] (A ⊗[R] A)) :
    cyclicPerm123 (cyclicPerm132 t) = t := by
  rw [← cyclicPerm123_symm, LinearEquiv.apply_symm_apply]

@[simp, grind =] theorem cyclicPerm132_cyclicPerm123 (t : A ⊗[R] (A ⊗[R] A)) :
    cyclicPerm132 (cyclicPerm123 t) = t := by
  rw [← cyclicPerm123_symm, LinearEquiv.symm_apply_apply]

/-- Squaring `cyclicPerm123` yields `cyclicPerm132`. -/
theorem cyclicPerm123_trans_cyclicPerm123 :
    (cyclicPerm123 (R := R) (A := A)).trans cyclicPerm123 = cyclicPerm132 :=
  LinearEquiv.toLinearMap_injective <| tripleTensor_ext fun _ _ _ ↦ rfl

/-- Action of `f : A →ₗ[R] A` on the first factor of `A ⊗[R] (A ⊗[R] A)` (`f ⊗ id ⊗ id`). -/
def mapLeg1 (f : A →ₗ[R] A) : A ⊗[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  LinearMap.rTensor (A ⊗[R] A) f

/-- Definitional formula for `AntiDendriform.mapLeg1`. -/
theorem mapLeg1_def (f : A →ₗ[R] A) : mapLeg1 f = LinearMap.rTensor (A ⊗[R] A) f := rfl

@[simp, grind =] theorem mapLeg1_tmul (f : A →ₗ[R] A) (x y z : A) :
    mapLeg1 f (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = f x ⊗ₜ[R] (y ⊗ₜ[R] z) := rfl

/-- Additivity of `mapLeg1` in the linear endomorphism. -/
theorem mapLeg1_add (f g : A →ₗ[R] A) : mapLeg1 (f + g) = mapLeg1 f + mapLeg1 g :=
  LinearMap.rTensor_add (A ⊗[R] A) f g

/-- Action of `f : A →ₗ[R] A` on the second factor of `A ⊗[R] (A ⊗[R] A)` (`id ⊗ f ⊗ id`). -/
def mapLeg2 (f : A →ₗ[R] A) : A ⊗[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  LinearMap.lTensor A (LinearMap.rTensor A f)

/-- Definitional formula for `AntiDendriform.mapLeg2`. -/
theorem mapLeg2_def (f : A →ₗ[R] A) : mapLeg2 f = LinearMap.lTensor A (LinearMap.rTensor A f) := rfl

@[simp, grind =] theorem mapLeg2_tmul (f : A →ₗ[R] A) (x y z : A) :
    mapLeg2 f (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = x ⊗ₜ[R] (f y ⊗ₜ[R] z) := rfl

/-- Additivity of `mapLeg2` in the linear endomorphism. -/
theorem mapLeg2_add (f g : A →ₗ[R] A) : mapLeg2 (f + g) = mapLeg2 f + mapLeg2 g := by
  rw [mapLeg2_def, LinearMap.rTensor_add, LinearMap.lTensor_add]; rfl

/-- Action of `f : A →ₗ[R] A` on the third factor of `A ⊗[R] (A ⊗[R] A)` (`id ⊗ id ⊗ f`). -/
def mapLeg3 (f : A →ₗ[R] A) : A ⊗[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  LinearMap.lTensor A (LinearMap.lTensor A f)

/-- Definitional formula for `AntiDendriform.mapLeg3`. -/
theorem mapLeg3_def (f : A →ₗ[R] A) : mapLeg3 f = LinearMap.lTensor A (LinearMap.lTensor A f) := rfl

@[simp, grind =] theorem mapLeg3_tmul (f : A →ₗ[R] A) (x y z : A) :
    mapLeg3 f (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = x ⊗ₜ[R] (y ⊗ₜ[R] f z) := rfl

/-- Additivity of `mapLeg3` in the linear endomorphism. -/
theorem mapLeg3_add (f g : A →ₗ[R] A) : mapLeg3 (f + g) = mapLeg3 f + mapLeg3 g := by
  rw [mapLeg3_def, LinearMap.lTensor_add, LinearMap.lTensor_add]; rfl

/-- Tensor-leg bilinear map `r₁₂ * s₁₃` sending `a ⊗ₜ b` and `c ⊗ₜ d` to `op a c ⊗ₜ (b ⊗ₜ d)`. -/
def leg12Op13 (op : A →ₗ[R] A →ₗ[R] A) : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  TensorProduct.curry ((TensorProduct.lift op).rTensor (A ⊗[R] A) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R A A A A).toLinearMap)

/-- Definitional formula for `AntiDendriform.leg12Op13`. -/
theorem leg12Op13_def (op : A →ₗ[R] A →ₗ[R] A) :
    leg12Op13 op = TensorProduct.curry ((TensorProduct.lift op).rTensor (A ⊗[R] A) ∘ₗ
      (TensorProduct.tensorTensorTensorComm R A A A A).toLinearMap) := rfl

@[simp, grind =] theorem leg12Op13_tmul (op : A →ₗ[R] A →ₗ[R] A) (a b c d : A) :
    leg12Op13 op (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = op a c ⊗ₜ[R] (b ⊗ₜ[R] d) := rfl

/-- Additivity of `leg12Op13` in `op`. -/
theorem leg12Op13_add (op₁ op₂ : A →ₗ[R] A →ₗ[R] A) :
    leg12Op13 (op₁ + op₂) = leg12Op13 op₁ + leg12Op13 op₂ :=
  TensorProduct.ext' fun a b ↦ TensorProduct.ext' fun c d ↦ by simp [TensorProduct.add_tmul]

/-- Tensor-leg bilinear map `r₂₃ * s₁₂` sending `a ⊗ₜ b` and `c ⊗ₜ d` to `c ⊗ₜ (op a d ⊗ₜ b)`. -/
def leg23Op12 (op : A →ₗ[R] A →ₗ[R] A) : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  ((leg12Op13 op).compl₂ (TensorProduct.comm R A A).toLinearMap).compr₂
    (cyclicPerm123 (R := R) (A := A)).toLinearMap

/-- Definitional formula for `AntiDendriform.leg23Op12`. -/
theorem leg23Op12_def (op : A →ₗ[R] A →ₗ[R] A) :
    leg23Op12 op = ((leg12Op13 op).compl₂ (TensorProduct.comm R A A).toLinearMap).compr₂
      (cyclicPerm123 (R := R) (A := A)).toLinearMap := rfl

@[simp, grind =] theorem leg23Op12_tmul (op : A →ₗ[R] A →ₗ[R] A) (a b c d : A) :
    leg23Op12 op (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = c ⊗ₜ[R] (op a d ⊗ₜ[R] b) := rfl

/-- Additivity of `leg23Op12` in `op`. -/
theorem leg23Op12_add (op₁ op₂ : A →ₗ[R] A →ₗ[R] A) :
    leg23Op12 (op₁ + op₂) = leg23Op12 op₁ + leg23Op12 op₂ :=
  TensorProduct.ext' fun a b ↦ TensorProduct.ext' fun c d ↦ by
    simp [TensorProduct.add_tmul, TensorProduct.tmul_add]

/-- Tensor-leg bilinear map `r₁₃ * s₂₃` sending `a ⊗ₜ b` and `c ⊗ₜ d` to `a ⊗ₜ (c ⊗ₜ op b d)`. -/
def leg13Op23 (op : A →ₗ[R] A →ₗ[R] A) : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  TensorProduct.curry ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
    (TensorProduct.lift op).lTensor (A ⊗[R] A) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R A A A A).toLinearMap)

/-- Definitional formula for `AntiDendriform.leg13Op23`. -/
theorem leg13Op23_def (op : A →ₗ[R] A →ₗ[R] A) :
    leg13Op23 op = TensorProduct.curry ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
      (TensorProduct.lift op).lTensor (A ⊗[R] A) ∘ₗ
      (TensorProduct.tensorTensorTensorComm R A A A A).toLinearMap) := rfl

@[simp, grind =] theorem leg13Op23_tmul (op : A →ₗ[R] A →ₗ[R] A) (a b c d : A) :
    leg13Op23 op (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = a ⊗ₜ[R] (c ⊗ₜ[R] op b d) := rfl

/-- Additivity of `leg13Op23` in `op`. -/
theorem leg13Op23_add (op₁ op₂ : A →ₗ[R] A →ₗ[R] A) :
    leg13Op23 (op₁ + op₂) = leg13Op23 op₁ + leg13Op23 op₂ :=
  TensorProduct.ext' fun a b ↦ TensorProduct.ext' fun c d ↦ by simp [TensorProduct.tmul_add]

/-- Action of `cyclicPerm123` on `leg12Op13 op u v`. -/
theorem cyclicPerm123_leg12Op13 (op : A →ₗ[R] A →ₗ[R] A) (u v : A ⊗[R] A) :
    cyclicPerm123 (leg12Op13 op u v) = leg23Op12 op u (TensorProduct.comm R A A v) :=
  eq_of_bilin_tmul ((leg12Op13 op).compr₂ (cyclicPerm123 (R := R) (A := A)).toLinearMap)
    ((leg23Op12 op).compl₂ (TensorProduct.comm R A A).toLinearMap) (fun _ _ _ _ ↦ rfl) u v

/-- Action of `cyclicPerm123` on `leg23Op12 op u v`. -/
theorem cyclicPerm123_leg23Op12 (op : A →ₗ[R] A →ₗ[R] A) (u v : A ⊗[R] A) :
    cyclicPerm123 (leg23Op12 op u v) = leg13Op23 op (TensorProduct.comm R A A u) v :=
  eq_of_bilin_tmul ((leg23Op12 op).compr₂ (cyclicPerm123 (R := R) (A := A)).toLinearMap)
    ((leg13Op23 op).comp (TensorProduct.comm R A A).toLinearMap) (fun _ _ _ _ ↦ rfl) u v

/-- Action of `cyclicPerm123` on `leg13Op23 op u v`. -/
theorem cyclicPerm123_leg13Op23 (op : A →ₗ[R] A →ₗ[R] A) (u v : A ⊗[R] A) :
    cyclicPerm123 (leg13Op23 op u v) =
      leg12Op13 op (TensorProduct.comm R A A u) (TensorProduct.comm R A A v) :=
  eq_of_bilin_tmul ((leg13Op23 op).compr₂ (cyclicPerm123 (R := R) (A := A)).toLinearMap)
    (((leg12Op13 op).comp (TensorProduct.comm R A A).toLinearMap).compl₂
      (TensorProduct.comm R A A).toLinearMap) (fun _ _ _ _ ↦ rfl) u v

/-- Action of `cyclicPerm132` on `leg12Op13 op u v`. -/
theorem cyclicPerm132_leg12Op13 (op : A →ₗ[R] A →ₗ[R] A) (u v : A ⊗[R] A) :
    cyclicPerm132 (leg12Op13 op u v) =
      leg13Op23 op (TensorProduct.comm R A A u) (TensorProduct.comm R A A v) :=
  eq_of_bilin_tmul ((leg12Op13 op).compr₂ (cyclicPerm132 (R := R) (A := A)).toLinearMap)
    (((leg13Op23 op).comp (TensorProduct.comm R A A).toLinearMap).compl₂
      (TensorProduct.comm R A A).toLinearMap) (fun _ _ _ _ ↦ rfl) u v

/-- Action of `cyclicPerm132` on `leg23Op12 op u v`. -/
theorem cyclicPerm132_leg23Op12 (op : A →ₗ[R] A →ₗ[R] A) (u v : A ⊗[R] A) :
    cyclicPerm132 (leg23Op12 op u v) = leg12Op13 op u (TensorProduct.comm R A A v) :=
  eq_of_bilin_tmul ((leg23Op12 op).compr₂ (cyclicPerm132 (R := R) (A := A)).toLinearMap)
    ((leg12Op13 op).compl₂ (TensorProduct.comm R A A).toLinearMap) (fun _ _ _ _ ↦ rfl) u v

/-- Action of `cyclicPerm132` on `leg13Op23 op u v`. -/
theorem cyclicPerm132_leg13Op23 (op : A →ₗ[R] A →ₗ[R] A) (u v : A ⊗[R] A) :
    cyclicPerm132 (leg13Op23 op u v) = leg23Op12 op (TensorProduct.comm R A A u) v :=
  eq_of_bilin_tmul ((leg13Op23 op).compr₂ (cyclicPerm132 (R := R) (A := A)).toLinearMap)
    ((leg23Op12 op).comp (TensorProduct.comm R A A).toLinearMap) (fun _ _ _ _ ↦ rfl) u v

end TensorLegs

/-! ### 2. Anti-dendriform tensor-leg operations -/

section AntiDendriformLegs
variable {R A : Type*} [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A]

/-- Tensor-leg bilinear operation `r₁₂ ≻ s₁₃` on `A ⊗[R] A`. -/
def leg12Succ13 : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) := leg12Op13 (lSucc R)

/-- Definitional formula for `AntiDendriform.leg12Succ13`. -/
theorem leg12Succ13_def : leg12Succ13 (R := R) (A := A) = leg12Op13 (lSucc R) := rfl

@[simp, grind =] theorem leg12Succ13_tmul (a b c d : A) :
    leg12Succ13 (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = AntiDendriformRing.succ a c ⊗ₜ[R] (b ⊗ₜ[R] d) := rfl

/-- Tensor-leg bilinear operation `r₁₂ ≺ s₁₃` on `A ⊗[R] A`. -/
def leg12Prec13 : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) := leg12Op13 (lPrec R)

/-- Definitional formula for `AntiDendriform.leg12Prec13`. -/
theorem leg12Prec13_def : leg12Prec13 (R := R) (A := A) = leg12Op13 (lPrec R) := rfl

@[simp, grind =] theorem leg12Prec13_tmul (a b c d : A) :
    leg12Prec13 (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = AntiDendriformRing.prec a c ⊗ₜ[R] (b ⊗ₜ[R] d) := rfl

/-- Tensor-leg bilinear operation `r₁₂ · s₁₃` on `A ⊗[R] A`. -/
def leg12Dot13 : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) := leg12Op13 (lDot R)

/-- Definitional formula for `AntiDendriform.leg12Dot13`. -/
theorem leg12Dot13_def : leg12Dot13 (R := R) (A := A) = leg12Op13 (lDot R) := rfl

@[simp, grind =] theorem leg12Dot13_tmul (a b c d : A) :
    leg12Dot13 (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = AntiDendriformRing.dot a c ⊗ₜ[R] (b ⊗ₜ[R] d) := rfl

/-- Decomposition `leg12Dot13 u v = leg12Succ13 u v + leg12Prec13 u v`. -/
theorem leg12Dot13_apply_eq_add (u v : A ⊗[R] A) :
    leg12Dot13 u v = leg12Succ13 u v + leg12Prec13 u v := by
  rw [leg12Dot13_def, lDot_eq_lSucc_add_lPrec, leg12Op13_add]; rfl

/-- Tensor-leg bilinear operation `r₂₃ ≻ s₁₂` on `A ⊗[R] A`. -/
def leg23Succ12 : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) := leg23Op12 (lSucc R)

/-- Definitional formula for `AntiDendriform.leg23Succ12`. -/
theorem leg23Succ12_def : leg23Succ12 (R := R) (A := A) = leg23Op12 (lSucc R) := rfl

@[simp, grind =] theorem leg23Succ12_tmul (a b c d : A) :
    leg23Succ12 (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = c ⊗ₜ[R] (AntiDendriformRing.succ a d ⊗ₜ[R] b) := rfl

/-- Tensor-leg bilinear operation `r₂₃ ≺ s₁₂` on `A ⊗[R] A`. -/
def leg23Prec12 : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) := leg23Op12 (lPrec R)

/-- Definitional formula for `AntiDendriform.leg23Prec12`. -/
theorem leg23Prec12_def : leg23Prec12 (R := R) (A := A) = leg23Op12 (lPrec R) := rfl

@[simp, grind =] theorem leg23Prec12_tmul (a b c d : A) :
    leg23Prec12 (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = c ⊗ₜ[R] (AntiDendriformRing.prec a d ⊗ₜ[R] b) := rfl

/-- Tensor-leg bilinear operation `r₂₃ · s₁₂` on `A ⊗[R] A`. -/
def leg23Dot12 : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) := leg23Op12 (lDot R)

/-- Definitional formula for `AntiDendriform.leg23Dot12`. -/
theorem leg23Dot12_def : leg23Dot12 (R := R) (A := A) = leg23Op12 (lDot R) := rfl

@[simp, grind =] theorem leg23Dot12_tmul (a b c d : A) :
    leg23Dot12 (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = c ⊗ₜ[R] (AntiDendriformRing.dot a d ⊗ₜ[R] b) := rfl

/-- Decomposition `leg23Dot12 u v = leg23Succ12 u v + leg23Prec12 u v`. -/
theorem leg23Dot12_apply_eq_add (u v : A ⊗[R] A) :
    leg23Dot12 u v = leg23Succ12 u v + leg23Prec12 u v := by
  rw [leg23Dot12_def, lDot_eq_lSucc_add_lPrec, leg23Op12_add]; rfl

/-- Tensor-leg bilinear operation `r₁₃ ≻ s₂₃` on `A ⊗[R] A`. -/
def leg13Succ23 : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) := leg13Op23 (lSucc R)

/-- Definitional formula for `AntiDendriform.leg13Succ23`. -/
theorem leg13Succ23_def : leg13Succ23 (R := R) (A := A) = leg13Op23 (lSucc R) := rfl

@[simp, grind =] theorem leg13Succ23_tmul (a b c d : A) :
    leg13Succ23 (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = a ⊗ₜ[R] (c ⊗ₜ[R] AntiDendriformRing.succ b d) := rfl

/-- Tensor-leg bilinear operation `r₁₃ ≺ s₂₃` on `A ⊗[R] A`. -/
def leg13Prec23 : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) := leg13Op23 (lPrec R)

/-- Definitional formula for `AntiDendriform.leg13Prec23`. -/
theorem leg13Prec23_def : leg13Prec23 (R := R) (A := A) = leg13Op23 (lPrec R) := rfl

@[simp, grind =] theorem leg13Prec23_tmul (a b c d : A) :
    leg13Prec23 (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = a ⊗ₜ[R] (c ⊗ₜ[R] AntiDendriformRing.prec b d) := rfl

/-- Tensor-leg bilinear operation `r₁₃ · s₂₃` on `A ⊗[R] A`. -/
def leg13Dot23 : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) := leg13Op23 (lDot R)

/-- Definitional formula for `AntiDendriform.leg13Dot23`. -/
theorem leg13Dot23_def : leg13Dot23 (R := R) (A := A) = leg13Op23 (lDot R) := rfl

@[simp, grind =] theorem leg13Dot23_tmul (a b c d : A) :
    leg13Dot23 (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = a ⊗ₜ[R] (c ⊗ₜ[R] AntiDendriformRing.dot b d) := rfl

/-- Decomposition `leg13Dot23 u v = leg13Succ23 u v + leg13Prec23 u v`. -/
theorem leg13Dot23_apply_eq_add (u v : A ⊗[R] A) :
    leg13Dot23 u v = leg13Succ23 u v + leg13Prec23 u v := by
  rw [leg13Dot23_def, lDot_eq_lSucc_add_lPrec, leg13Op23_add]; rfl

/-- Third-slot `(A1)` cancellation for `s₁₃ · t₂₃` and `s₁₃ ≻ t₂₃`. -/
theorem mapLeg3_lPrec_leg13Dot23_add_lSucc_leg13Succ23 (x : A) (s t : A ⊗[R] A) :
    mapLeg3 (lPrec R x) (leg13Dot23 s t) + mapLeg3 (lSucc R x) (leg13Succ23 s t) = 0 :=
  eq_of_bilin_tmul
    (leg13Dot23.compr₂ (mapLeg3 (lPrec R x)) + leg13Succ23.compr₂ (mapLeg3 (lSucc R x))) 0
    (fun _ _ _ _ ↦ by simp [AntiDendriformRing.prec_dot, TensorProduct.tmul_neg]) s t

/-- First-slot `(A1)` cancellation for `s₁₂ · t₁₃` and `s₁₂ ≺ t₁₃`. -/
theorem mapLeg1_rSucc_leg12Dot13_add_rPrec_leg12Prec13 (x : A) (s t : A ⊗[R] A) :
    mapLeg1 (rSucc R x) (leg12Dot13 s t) + mapLeg1 (rPrec R x) (leg12Prec13 s t) = 0 :=
  eq_of_bilin_tmul
    (leg12Dot13.compr₂ (mapLeg1 (rSucc R x)) + leg12Prec13.compr₂ (mapLeg1 (rPrec R x))) 0
    (fun _ _ _ _ ↦ by simp [AntiDendriformRing.succ_dot_eq_neg_prec_prec, TensorProduct.neg_tmul])
    s t

end AntiDendriformLegs

/-! ### 3. Coboundary coalgebra characterizations `(CD7)`–`(CD10)` -/

section CoboundaryCoalgebra
variable {R A : Type*} [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A]

private lemma coboundaryComulSucc_smul (c : R) (rSucc : A ⊗[R] A) :
    coboundaryComulSucc (c • rSucc) = c • coboundaryComulSucc rSucc := by
  ext x; simp [coboundaryComulSucc_apply, smul_add]

private lemma coboundaryComulPrec_smul (c : R) (rPrec : A ⊗[R] A) :
    coboundaryComulPrec (c • rPrec) = c • coboundaryComulPrec rPrec := by
  ext x; simp [coboundaryComulPrec_apply, smul_add]

private def coboundarySuccLinear : (A ⊗[R] A) →ₗ[R] A →ₗ[R] A ⊗[R] A :=
  { toFun := coboundaryComulSucc, map_add' := coboundaryComulSucc_add,
    map_smul' := coboundaryComulSucc_smul }

@[simp] private lemma coboundarySuccLinear_apply (s : A ⊗[R] A) :
    coboundarySuccLinear s = coboundaryComulSucc s := rfl

private def coboundaryPrecLinear : (A ⊗[R] A) →ₗ[R] A →ₗ[R] A ⊗[R] A :=
  { toFun := coboundaryComulPrec, map_add' := coboundaryComulPrec_add,
    map_smul' := coboundaryComulPrec_smul }

@[simp] private lemma coboundaryPrecLinear_apply (s : A ⊗[R] A) :
    coboundaryPrecLinear s = coboundaryComulPrec s := rfl

private def iterAssocLeft (Φ Ψ : (A ⊗[R] A) →ₗ[R] A →ₗ[R] A ⊗[R] A) (x : A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  LinearMap.mk₂ R (fun s t ↦ (TensorProduct.assoc R A A A).toLinearMap ((Φ s).rTensor A (Ψ t x)))
    (fun _ _ _ ↦ by simp [LinearMap.rTensor_add]) (fun _ _ _ ↦ by simp [LinearMap.rTensor_smul])
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

@[simp] private lemma iterAssocLeft_apply (Φ Ψ : (A ⊗[R] A) →ₗ[R] A →ₗ[R] A ⊗[R] A)
    (x : A) (s t : A ⊗[R] A) : iterAssocLeft Φ Ψ x s t =
      (TensorProduct.assoc R A A A).toLinearMap ((Φ s).rTensor A (Ψ t x)) := rfl

private def iterRight (Φ Ψ : (A ⊗[R] A) →ₗ[R] A →ₗ[R] A ⊗[R] A) (x : A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  LinearMap.mk₂ R (fun s t ↦ (Φ s).lTensor A (Ψ t x))
    (fun _ _ _ ↦ by simp [LinearMap.lTensor_add]) (fun _ _ _ ↦ by simp [LinearMap.lTensor_smul])
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

@[simp] private lemma iterRight_apply (Φ Ψ : (A ⊗[R] A) →ₗ[R] A →ₗ[R] A ⊗[R] A)
    (x : A) (s t : A ⊗[R] A) : iterRight Φ Ψ x s t = (Φ s).lTensor A (Ψ t x) := rfl

private lemma lTensor_coboundaryComulSucc_eq (s t : A ⊗[R] A) (x : A) :
    (coboundaryComulSucc s).lTensor A (coboundaryComulSucc t x) =
      mapLeg1 (rPrec R x) (leg23Prec12 s t + leg13Dot23 t s) -
        leg23Prec12 ((rPrec R x).rTensor A s) t + mapLeg3 (lDot R x) (leg13Dot23 t s) := by
  let B₂ := (leg23Prec12 (R := R) + leg13Dot23.flip).compr₂ (mapLeg1 (rPrec R x)) -
    leg23Prec12.comp ((rPrec R x).rTensor A) + leg13Dot23.flip.compr₂ (mapLeg3 (lDot R x))
  refine eq_of_bilin_tmul (iterRight coboundarySuccLinear coboundarySuccLinear x) B₂
    (fun c d a b ↦ ?_) s t
  simp only [B₂, iterRight_apply, coboundarySuccLinear_apply, coboundaryComulSucc_apply, map_neg,
    map_add, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, rPrec_apply, lDot_apply,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.compr₂_apply, LinearMap.comp_apply,
    LinearMap.flip_apply, mapLeg1_tmul, mapLeg3_tmul, leg23Prec12_tmul, leg13Dot23_tmul]
  rw [AntiDendriformRing.prec_dot_eq_neg_prec_prec c x b, AntiDendriformRing.dot_assoc x b d]
  simp only [TensorProduct.neg_tmul, TensorProduct.tmul_add, TensorProduct.tmul_neg]; abel

private lemma assoc_rTensor_coboundaryComulSucc_eq (s t : A ⊗[R] A) (x : A) :
    (TensorProduct.assoc R A A A).toLinearMap
        ((coboundaryComulSucc s).rTensor A (coboundaryComulSucc t x)) =
      leg12Prec13 s ((rPrec R x).rTensor A t) + leg23Dot12 ((rPrec R x).rTensor A t) s +
        mapLeg3 (lDot R x) (leg12Prec13 s t + leg23Dot12 t s) := by
  let B₂ := leg12Prec13.compl₂ ((rPrec R x).rTensor A) +
    leg23Dot12.flip.compl₂ ((rPrec R x).rTensor A) +
    (leg12Prec13 (R := R) + leg23Dot12.flip).compr₂ (mapLeg3 (lDot R x))
  refine eq_of_bilin_tmul (iterAssocLeft coboundarySuccLinear coboundarySuccLinear x) B₂
    (fun c d a b ↦ ?_) s t
  simp only [B₂, iterAssocLeft_apply, coboundarySuccLinear_apply, coboundaryComulSucc_apply,
    map_neg, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    rPrec_apply, lDot_apply, LinearMap.add_apply, LinearMap.compr₂_apply, LinearMap.compl₂_apply,
    LinearMap.flip_apply, mapLeg3_tmul, leg12Prec13_tmul, leg23Dot12_tmul, TensorProduct.add_tmul,
    TensorProduct.neg_tmul, TensorProduct.assoc_tmul]; abel

private lemma assoc_rTensor_coboundaryComulPrec_succ_eq (s t : A ⊗[R] A) (x : A) :
    (TensorProduct.assoc R A A A).toLinearMap
        ((coboundaryComulPrec s).rTensor A (coboundaryComulSucc t x)) =
      -mapLeg1 (rPrec R x) (leg12Succ13 s t) - leg12Prec13 s ((rPrec R x).rTensor A t) -
        leg23Succ12 ((rPrec R x).rTensor A t) s -
        mapLeg3 (lDot R x) (leg12Dot13 s t + leg23Succ12 t s) := by
  let B₂ := -leg12Succ13.compr₂ (mapLeg1 (rPrec R x)) -
    leg12Prec13.compl₂ ((rPrec R x).rTensor A) - leg23Succ12.flip.compl₂ ((rPrec R x).rTensor A) -
    (leg12Dot13 (R := R) + leg23Succ12.flip).compr₂ (mapLeg3 (lDot R x))
  refine eq_of_bilin_tmul (iterAssocLeft coboundaryPrecLinear coboundarySuccLinear x) B₂
    (fun a b c d ↦ ?_) s t
  simp only [B₂, iterAssocLeft_apply, coboundaryPrecLinear_apply, coboundarySuccLinear_apply,
    coboundaryComulPrec_apply, coboundaryComulSucc_apply, map_neg, map_add, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, LinearEquiv.coe_coe, rDot_apply, lSucc_apply, rPrec_apply, lDot_apply,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.compr₂_apply,
    LinearMap.compl₂_apply, LinearMap.flip_apply, mapLeg1_tmul, mapLeg3_tmul, leg12Succ13_tmul,
    leg12Prec13_tmul, leg23Succ12_tmul, leg12Dot13_tmul]
  rw [AntiDendriformRing.dot_def a (AntiDendriformRing.prec c x),
    ← AntiDendriformRing.succ_prec a c x]
  simp only [TensorProduct.add_tmul, map_add, TensorProduct.assoc_tmul]; abel

private lemma assoc_rTensor_coboundaryComulPrec_eq (s t : A ⊗[R] A) (x : A) :
    (TensorProduct.assoc R A A A).toLinearMap
        ((coboundaryComulPrec s).rTensor A (coboundaryComulPrec t x)) =
      mapLeg1 (rDot R x) (leg12Dot13 s t) + leg23Succ12 ((rDot R x).rTensor A t) s +
        mapLeg3 (lSucc R x) (leg12Dot13 s t + leg23Succ12 t s) := by
  let B₂ := leg12Dot13.compr₂ (mapLeg1 (rDot R x)) +
    leg23Succ12.flip.compl₂ ((rDot R x).rTensor A) +
    (leg12Dot13 (R := R) + leg23Succ12.flip).compr₂ (mapLeg3 (lSucc R x))
  refine eq_of_bilin_tmul (iterAssocLeft coboundaryPrecLinear coboundaryPrecLinear x) B₂
    (fun c d a b ↦ ?_) s t
  simp only [B₂, iterAssocLeft_apply, coboundaryPrecLinear_apply, coboundaryComulPrec_apply,
    map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, rDot_apply,
    lSucc_apply, LinearMap.add_apply, LinearMap.compr₂_apply, LinearMap.compl₂_apply,
    LinearMap.flip_apply, mapLeg1_tmul, mapLeg3_tmul, leg12Dot13_tmul, leg23Succ12_tmul,
    TensorProduct.add_tmul, TensorProduct.assoc_tmul]
  rw [← AntiDendriformRing.dot_assoc c a x]

private lemma lTensor_coboundaryComulPrec_eq (s t : A ⊗[R] A) (x : A) :
    (coboundaryComulPrec s).lTensor A (coboundaryComulPrec t x) =
      mapLeg1 (rDot R x) (leg23Dot12 s t + leg13Succ23 t s) -
        leg23Succ12 ((rDot R x).rTensor A s) t + leg23Prec12 s ((lSucc R x).lTensor A t) +
        leg13Succ23 ((lSucc R x).lTensor A t) s := by
  let B₂ := (leg23Dot12 (R := R) + leg13Succ23.flip).compr₂ (mapLeg1 (rDot R x)) -
    leg23Succ12.comp ((rDot R x).rTensor A) + leg23Prec12.compl₂ ((lSucc R x).lTensor A) +
    leg13Succ23.flip.compl₂ ((lSucc R x).lTensor A)
  refine eq_of_bilin_tmul (iterRight coboundaryPrecLinear coboundaryPrecLinear x) B₂
    (fun c d a b ↦ ?_) s t
  simp only [B₂, iterRight_apply, coboundaryPrecLinear_apply, coboundaryComulPrec_apply, map_add,
    LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, rDot_apply, lSucc_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.compr₂_apply, LinearMap.comp_apply, LinearMap.compl₂_apply,
    LinearMap.flip_apply, mapLeg1_tmul, leg23Dot12_tmul, leg13Succ23_tmul, leg23Succ12_tmul,
    leg23Prec12_tmul]
  rw [AntiDendriformRing.dot_def c (AntiDendriformRing.succ x b),
    AntiDendriformRing.succ_succ_eq_neg_succ_dot c x b]
  simp only [TensorProduct.add_tmul, TensorProduct.neg_tmul, TensorProduct.tmul_add,
    TensorProduct.tmul_neg]; abel

private lemma lTensor_coboundaryComulSucc_prec_eq (s t : A ⊗[R] A) (x : A) :
    (coboundaryComulSucc s).lTensor A (coboundaryComulPrec t x) =
      -mapLeg1 (rDot R x) (leg23Prec12 s t + leg13Dot23 t s) -
        leg23Prec12 s ((lSucc R x).lTensor A t) - mapLeg3 (lSucc R x) (leg13Prec23 t s) -
        leg13Succ23 ((lSucc R x).lTensor A t) s := by
  let B₂ := -(leg23Prec12 (R := R) + leg13Dot23.flip).compr₂ (mapLeg1 (rDot R x)) -
    leg23Prec12.compl₂ ((lSucc R x).lTensor A) - leg13Prec23.flip.compr₂ (mapLeg3 (lSucc R x)) -
    leg13Succ23.flip.compl₂ ((lSucc R x).lTensor A)
  refine eq_of_bilin_tmul (iterRight coboundarySuccLinear coboundaryPrecLinear x) B₂
    (fun c d a b ↦ ?_) s t
  simp only [B₂, iterRight_apply, coboundarySuccLinear_apply, coboundaryPrecLinear_apply,
    coboundaryComulSucc_apply, coboundaryComulPrec_apply, map_add, LinearMap.lTensor_tmul,
    LinearMap.rTensor_tmul, rPrec_apply, lDot_apply, rDot_apply, lSucc_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.compr₂_apply, LinearMap.compl₂_apply,
    LinearMap.flip_apply, mapLeg1_tmul, mapLeg3_tmul, leg23Prec12_tmul, leg13Dot23_tmul,
    leg13Prec23_tmul, leg13Succ23_tmul]
  rw [AntiDendriformRing.dot_def (AntiDendriformRing.succ x b) d,
    AntiDendriformRing.succ_prec x b d]
  simp only [TensorProduct.tmul_neg, TensorProduct.tmul_add]; abel

/-- Condition `(CD7)` characterizing `(Ca1)` for coboundary comultiplications. -/
def IsCoboundaryCD7 (s t : A ⊗[R] A) : Prop := ∀ x : A,
  (mapLeg1 (rPrec R x) - mapLeg3 (lSucc R x))
    (leg12Prec13 s t + leg23Dot12 t s + leg13Succ23 s t) = 0

@[simp, grind =] theorem isCoboundaryCD7_iff (s t : A ⊗[R] A) :
    IsCoboundaryCD7 s t ↔ ∀ x : A, (mapLeg1 (rPrec R x) - mapLeg3 (lSucc R x))
      (leg12Prec13 s t + leg23Dot12 t s + leg13Succ23 s t) = 0 := Iff.rfl

/-- Explicit difference formula expanding `assoc ∘ (Δ_≻ ⊗ id) ∘ Δ_≺ - (id ⊗ Δ_≺) ∘ Δ_≻` into
`(CD7)`. -/
theorem coboundary_ca1_diff_eq (s t : A ⊗[R] A) (x : A) :
    ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        (coboundaryComulSucc s).rTensor A ∘ₗ coboundaryComulPrec t) x -
      ((coboundaryComulPrec t).lTensor A ∘ₗ coboundaryComulSucc s) x =
      (mapLeg1 (rPrec R x) - mapLeg3 (lSucc R x))
        (leg12Prec13 s t + leg23Dot12 t s + leg13Succ23 s t) := by
  let B₂ := (leg12Prec13 (R := R) + leg23Dot12.flip + leg13Succ23).compr₂
    (mapLeg1 (rPrec R x) - mapLeg3 (lSucc R x))
  refine eq_of_bilin_tmul
    (iterAssocLeft coboundarySuccLinear coboundaryPrecLinear x -
      (iterRight coboundaryPrecLinear coboundarySuccLinear x).flip) B₂ (fun c d a b ↦ ?_) s t
  simp only [B₂, iterAssocLeft_apply, iterRight_apply, coboundarySuccLinear_apply,
    coboundaryPrecLinear_apply, coboundaryComulSucc_apply, coboundaryComulPrec_apply, map_neg,
    map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, rPrec_apply,
    lDot_apply, rDot_apply, lSucc_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.compr₂_apply, LinearMap.flip_apply, mapLeg1_tmul, mapLeg3_tmul, leg12Prec13_tmul,
    leg23Dot12_tmul, leg13Succ23_tmul]
  rw [AntiDendriformRing.prec_dot_eq_neg_prec_prec c a x,
    AntiDendriformRing.dot_assoc a x d, AntiDendriformRing.succ_dot x d b]
  simp only [TensorProduct.add_tmul, TensorProduct.neg_tmul, TensorProduct.tmul_add,
    TensorProduct.tmul_neg, map_add, map_neg, TensorProduct.assoc_tmul]; abel

/-- Coboundary characterization `(CD7)` of the first coalgebra identity `(Ca1)`. -/
theorem coboundary_ca1_iff (s t : A ⊗[R] A) :
    (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        (coboundaryComulSucc s).rTensor A ∘ₗ coboundaryComulPrec t =
      (coboundaryComulPrec t).lTensor A ∘ₗ coboundaryComulSucc s ↔ IsCoboundaryCD7 s t := by
  rw [LinearMap.ext_iff, isCoboundaryCD7_iff]
  exact forall_congr' fun x ↦ by rw [← sub_eq_zero, coboundary_ca1_diff_eq]

/-- Condition `(CD8)` characterizing `(id ⊗ Δ_≻) ∘ Δ_≻ = -(assoc ∘ (Δ ⊗ id) ∘ Δ_≻)`. -/
def IsCoboundaryCD8 (s t : A ⊗[R] A) : Prop := ∀ x : A,
  leg12Prec13 (s - t) ((rPrec R x).rTensor A s) + leg23Succ12 ((rPrec R x).rTensor A s) (s - t) +
    mapLeg3 (lDot R x) (leg13Dot23 s s - leg12Dot13 t s - leg23Succ12 s t + leg12Prec13 s s +
      leg23Dot12 s s) +
    mapLeg1 (rPrec R x) (leg23Prec12 s s + leg13Dot23 s s - leg12Succ13 t s) = 0

@[simp, grind =] theorem isCoboundaryCD8_iff (s t : A ⊗[R] A) :
    IsCoboundaryCD8 s t ↔ ∀ x : A,
      leg12Prec13 (s - t) ((rPrec R x).rTensor A s) +
        leg23Succ12 ((rPrec R x).rTensor A s) (s - t) +
        mapLeg3 (lDot R x) (leg13Dot23 s s - leg12Dot13 t s - leg23Succ12 s t + leg12Prec13 s s +
          leg23Dot12 s s) +
        mapLeg1 (rPrec R x) (leg23Prec12 s s + leg13Dot23 s s - leg12Succ13 t s) = 0 := Iff.rfl

/-- Explicit sum formula expanding `(id ⊗ Δ_≻) ∘ Δ_≻ + assoc ∘ (Δ ⊗ id) ∘ Δ_≻` into `(CD8)`. -/
theorem coboundary_ca2_succ_sum_eq (s t : A ⊗[R] A) (x : A) :
    ((coboundaryComulSucc s).lTensor A ∘ₗ coboundaryComulSucc s) x +
      ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        (coboundaryComulSucc s + coboundaryComulPrec t).rTensor A ∘ₗ coboundaryComulSucc s) x =
      leg12Prec13 (s - t) ((rPrec R x).rTensor A s) +
        leg23Succ12 ((rPrec R x).rTensor A s) (s - t) +
        mapLeg3 (lDot R x) (leg13Dot23 s s - leg12Dot13 t s - leg23Succ12 s t + leg12Prec13 s s +
          leg23Dot12 s s) +
        mapLeg1 (rPrec R x) (leg23Prec12 s s + leg13Dot23 s s - leg12Succ13 t s) := by
  simp only [LinearMap.comp_apply, LinearMap.rTensor_add, LinearMap.add_apply, map_add]
  rw [lTensor_coboundaryComulSucc_eq, assoc_rTensor_coboundaryComulSucc_eq,
    assoc_rTensor_coboundaryComulPrec_succ_eq,
    leg23Dot12_apply_eq_add ((rPrec R x).rTensor A s) s, LinearMap.map_sub₂ leg12Prec13, map_sub]
  simp only [map_add, map_sub]; abel

/-- Coboundary characterization `(CD8)` of `(id ⊗ Δ_≻) ∘ Δ_≻ = -(assoc ∘ (Δ ⊗ id) ∘ Δ_≻)`. -/
theorem coboundary_ca2_succ_iff (s t : A ⊗[R] A) :
    (coboundaryComulSucc s).lTensor A ∘ₗ coboundaryComulSucc s =
      -((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        (coboundaryComulSucc s + coboundaryComulPrec t).rTensor A ∘ₗ coboundaryComulSucc s) ↔
      IsCoboundaryCD8 s t := by
  rw [LinearMap.ext_iff, isCoboundaryCD8_iff]
  exact forall_congr' fun x ↦ by
    rw [LinearMap.neg_apply, ← add_eq_zero_iff_eq_neg, coboundary_ca2_succ_sum_eq]

/-- Condition `(CD9)` characterizing `assoc ∘ (Δ_≺ ⊗ id) ∘ Δ_≺ = -((id ⊗ Δ) ∘ Δ_≺)`. -/
def IsCoboundaryCD9 (s t : A ⊗[R] A) : Prop := ∀ x : A,
  mapLeg1 (rDot R x) (leg12Dot13 t t - leg23Prec12 s t - leg13Dot23 t s + leg23Dot12 t t +
      leg13Succ23 t t) +
    mapLeg3 (lSucc R x) (leg12Dot13 t t + leg23Succ12 t t - leg13Prec23 t s) +
    leg13Succ23 ((lSucc R x).lTensor A t) (t - s) +
    leg23Prec12 (t - s) ((lSucc R x).lTensor A t) = 0

@[simp, grind =] theorem isCoboundaryCD9_iff (s t : A ⊗[R] A) :
    IsCoboundaryCD9 s t ↔ ∀ x : A,
      mapLeg1 (rDot R x) (leg12Dot13 t t - leg23Prec12 s t - leg13Dot23 t s + leg23Dot12 t t +
          leg13Succ23 t t) +
        mapLeg3 (lSucc R x) (leg12Dot13 t t + leg23Succ12 t t - leg13Prec23 t s) +
        leg13Succ23 ((lSucc R x).lTensor A t) (t - s) +
        leg23Prec12 (t - s) ((lSucc R x).lTensor A t) = 0 := Iff.rfl

/-- Explicit sum formula expanding `assoc ∘ (Δ_≺ ⊗ id) ∘ Δ_≺ + (id ⊗ Δ) ∘ Δ_≺` into `(CD9)`. -/
theorem coboundary_ca2_prec_sum_eq (s t : A ⊗[R] A) (x : A) :
    ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        (coboundaryComulPrec t).rTensor A ∘ₗ coboundaryComulPrec t) x +
      ((coboundaryComulSucc s + coboundaryComulPrec t).lTensor A ∘ₗ coboundaryComulPrec t) x =
      mapLeg1 (rDot R x) (leg12Dot13 t t - leg23Prec12 s t - leg13Dot23 t s + leg23Dot12 t t +
          leg13Succ23 t t) +
        mapLeg3 (lSucc R x) (leg12Dot13 t t + leg23Succ12 t t - leg13Prec23 t s) +
        leg13Succ23 ((lSucc R x).lTensor A t) (t - s) +
        leg23Prec12 (t - s) ((lSucc R x).lTensor A t) := by
  simp only [LinearMap.comp_apply, LinearMap.lTensor_add, LinearMap.add_apply]
  rw [assoc_rTensor_coboundaryComulPrec_eq, lTensor_coboundaryComulSucc_prec_eq,
    lTensor_coboundaryComulPrec_eq, map_sub, LinearMap.map_sub₂ leg23Prec12]
  simp only [map_add, map_sub]; abel

/-- Coboundary characterization `(CD9)` of `assoc ∘ (Δ_≺ ⊗ id) ∘ Δ_≺ = -((id ⊗ Δ) ∘ Δ_≺)`. -/
theorem coboundary_ca2_prec_iff (s t : A ⊗[R] A) :
    (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        (coboundaryComulPrec t).rTensor A ∘ₗ coboundaryComulPrec t =
      -((coboundaryComulSucc s + coboundaryComulPrec t).lTensor A ∘ₗ coboundaryComulPrec t) ↔
      IsCoboundaryCD9 s t := by
  rw [LinearMap.ext_iff, isCoboundaryCD9_iff]
  exact forall_congr' fun x ↦ by
    rw [LinearMap.neg_apply, ← add_eq_zero_iff_eq_neg, coboundary_ca2_prec_sum_eq]

/-- Condition `(CD10)` characterizing `(id ⊗ Δ_≻) ∘ Δ_≻ = assoc ∘ (Δ_≺ ⊗ id) ∘ Δ_≺`. -/
def IsCoboundaryCD10 (s t : A ⊗[R] A) : Prop := ∀ x : A,
  mapLeg1 (rPrec R x) (leg23Prec12 s s + leg13Dot23 s s - leg12Succ13 t t) -
    mapLeg3 (lSucc R x) (leg12Dot13 t t + leg23Succ12 t t - leg13Prec23 s s) -
    leg23Prec12 ((rPrec R x).rTensor A s) s + leg23Prec12 ((rPrec R x).rTensor A t) t = 0

@[simp, grind =] theorem isCoboundaryCD10_iff (s t : A ⊗[R] A) :
    IsCoboundaryCD10 s t ↔ ∀ x : A,
      mapLeg1 (rPrec R x) (leg23Prec12 s s + leg13Dot23 s s - leg12Succ13 t t) -
        mapLeg3 (lSucc R x) (leg12Dot13 t t + leg23Succ12 t t - leg13Prec23 s s) -
        leg23Prec12 ((rPrec R x).rTensor A s) s + leg23Prec12 ((rPrec R x).rTensor A t) t = 0 :=
  Iff.rfl

private lemma leg23Succ12_rDot_eq_neg_leg23Prec12_rPrec (x : A) (s t : A ⊗[R] A) :
    leg23Succ12 ((rDot R x).rTensor A s) t = -leg23Prec12 ((rPrec R x).rTensor A s) t :=
  eq_of_bilin_tmul
    (leg23Succ12.comp ((rDot R x).rTensor A)) (-leg23Prec12.comp ((rPrec R x).rTensor A))
    (fun _ _ _ _ ↦ by
      simp [AntiDendriformRing.succ_dot_eq_neg_prec_prec, TensorProduct.neg_tmul,
        TensorProduct.tmul_neg]) s t

/-- Explicit difference formula expanding `(id ⊗ Δ_≻) ∘ Δ_≻ - assoc ∘ (Δ_≺ ⊗ id) ∘ Δ_≺` into
`(CD10)`. -/
theorem coboundary_ca2_succ_prec_diff_eq (s t : A ⊗[R] A) (x : A) :
    ((coboundaryComulSucc s).lTensor A ∘ₗ coboundaryComulSucc s) x -
      ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        (coboundaryComulPrec t).rTensor A ∘ₗ coboundaryComulPrec t) x =
      mapLeg1 (rPrec R x) (leg23Prec12 s s + leg13Dot23 s s - leg12Succ13 t t) -
        mapLeg3 (lSucc R x) (leg12Dot13 t t + leg23Succ12 t t - leg13Prec23 s s) -
        leg23Prec12 ((rPrec R x).rTensor A s) s + leg23Prec12 ((rPrec R x).rTensor A t) t := by
  simp only [LinearMap.comp_apply]
  rw [lTensor_coboundaryComulSucc_eq, assoc_rTensor_coboundaryComulPrec_eq,
    leg23Succ12_rDot_eq_neg_leg23Prec12_rPrec]
  have hlDot : mapLeg3 (lDot R x) (leg13Dot23 s s) = mapLeg3 (lSucc R x) (leg13Prec23 s s) := by
    rw [lDot_eq_lSucc_add_lPrec, LinearMap.add_apply, mapLeg3_add, LinearMap.add_apply,
      eq_neg_of_add_eq_zero_left (mapLeg3_lPrec_leg13Dot23_add_lSucc_leg13Succ23 x s s),
      leg13Dot23_apply_eq_add s s, map_add]; abel
  have hrDot : mapLeg1 (rDot R x) (leg12Dot13 t t) = mapLeg1 (rPrec R x) (leg12Succ13 t t) := by
    rw [rDot_eq_rSucc_add_rPrec, LinearMap.add_apply, mapLeg1_add, LinearMap.add_apply,
      eq_neg_of_add_eq_zero_left (mapLeg1_rSucc_leg12Dot13_add_rPrec_leg12Prec13 x t t),
      leg12Dot13_apply_eq_add t t, map_add]; abel
  rw [hlDot, hrDot]; simp only [map_add, map_sub]; abel

/-- Coboundary characterization `(CD10)` of `(id ⊗ Δ_≻) ∘ Δ_≻ = assoc ∘ (Δ_≺ ⊗ id) ∘ Δ_≺`. -/
theorem coboundary_ca2_succ_prec_iff (s t : A ⊗[R] A) :
    (coboundaryComulSucc s).lTensor A ∘ₗ coboundaryComulSucc s =
      (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        (coboundaryComulPrec t).rTensor A ∘ₗ coboundaryComulPrec t ↔ IsCoboundaryCD10 s t := by
  rw [LinearMap.ext_iff, isCoboundaryCD10_iff]
  exact forall_congr' fun x ↦ by rw [← sub_eq_zero, coboundary_ca2_succ_prec_diff_eq]

/-- A coboundary pair `(coboundaryComulSucc s, coboundaryComulPrec t)` forms an anti-dendriform
coalgebra if and only if `(CD7)`–`(CD10)` hold. -/
theorem isCoalgebra_coboundary_iff (s t : A ⊗[R] A) :
    IsCoalgebra (coboundaryComulSucc s) (coboundaryComulPrec t) ↔
      IsCoboundaryCD7 s t ∧ IsCoboundaryCD8 s t ∧ IsCoboundaryCD9 s t ∧ IsCoboundaryCD10 s t := by
  rw [isCoalgebra_iff, ← coboundary_ca1_iff, ← coboundary_ca2_succ_iff,
    ← coboundary_ca2_prec_iff, ← coboundary_ca2_succ_prec_iff]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h4, h2.trans h3⟩,
    fun ⟨h1, h2, h4, h10⟩ ↦ ⟨h1, h2, h2.symm.trans h10, h4⟩⟩

/-- A coboundary pair `(coboundaryComulSucc s, coboundaryComulPrec t)` forms an anti-dendriform
D-bialgebra if and only if `(CD3)`–`(CD10)` hold. -/
theorem isDBialgebra_coboundary_iff (s t : A ⊗[R] A) :
    IsDBialgebra (coboundaryComulSucc s) (coboundaryComulPrec t) ↔
      (∀ x y : A, ((rPrec R x).rTensor A + (lDot R x).lTensor A)
        (((lSucc R y).rTensor A + (rDot R y).lTensor A)
          (s + TensorProduct.comm R A A t)) = 0) ∧
      (∀ x y : A, ((lSucc R (AntiDendriformRing.prec x y)).lTensor A -
          TensorProduct.map (rPrec R y) (lSucc R x) +
          (rPrec R (AntiDendriformRing.prec x y + AntiDendriformRing.dot x y)).rTensor A)
        (s - t) = 0) ∧
      (∀ x y : A, ((lSucc R (AntiDendriformRing.succ x y + AntiDendriformRing.dot x y)).lTensor A +
          (rPrec R (AntiDendriformRing.succ x y)).rTensor A -
          TensorProduct.map (rPrec R y) (lSucc R x)) (s - t) = 0) ∧
      (∀ x y : A,
        (((lSucc R x).comp (rSucc R y)).rTensor A - TensorProduct.map (rSucc R y) (rPrec R x))
          (t + TensorProduct.comm R A A s) +
        (((rPrec R x).comp (lPrec R y)).lTensor A - TensorProduct.map (lSucc R x) (lPrec R y))
          (s + TensorProduct.comm R A A t) -
        (((lSucc R x).comp (rPrec R y)).rTensor A - TensorProduct.map (rPrec R y) (rPrec R x) +
            TensorProduct.map (lSucc R x) (lSucc R y) - ((rPrec R x).comp (lSucc R y)).lTensor A)
          (s - t) = 0) ∧
      IsCoboundaryCD7 s t ∧ IsCoboundaryCD8 s t ∧ IsCoboundaryCD9 s t ∧ IsCoboundaryCD10 s t := by
  rw [isDBialgebra_iff, isCoalgebra_coboundary_iff, isBialgebraCompat_iff,
    ← isCompatD3_coboundary_iff, ← isCompatD4_coboundary_iff,
    ← isCompatD5_coboundary_iff, ← isCompatD6_coboundary_iff]
  have := isCompatD1_coboundaryComulPrec t; have := isCompatD2_coboundaryComulSucc s; tauto

end CoboundaryCoalgebra

/-! ### 4. The anti-dendriform Yang-Baxter equation and skew-symmetric specialization -/

section ADYBE
variable {R A : Type*} [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A]

/-- The anti-dendriform Yang-Baxter tensor `r₁₂ · r₁₃ + r₂₃ ≻ r₁₂ - r₁₃ ≺ r₂₃` for
`r : A ⊗[R] A`. -/
def adYBETensor (r : A ⊗[R] A) : A ⊗[R] (A ⊗[R] A) :=
  leg12Dot13 r r + leg23Succ12 r r - leg13Prec23 r r

/-- Definitional formula for `AntiDendriform.adYBETensor`. -/
theorem adYBETensor_def (r : A ⊗[R] A) :
    adYBETensor r = leg12Dot13 r r + leg23Succ12 r r - leg13Prec23 r r := rfl

@[simp, grind =] theorem adYBETensor_zero : adYBETensor (0 : A ⊗[R] A) = 0 := by
  simp [adYBETensor_def]

@[simp, grind =] theorem adYBETensor_neg (r : A ⊗[R] A) : adYBETensor (-r) = adYBETensor r := by
  simp [adYBETensor_def]

/-- A tensor `r : A ⊗[R] A` solves the *anti-dendriform Yang-Baxter equation* (*AD-YBE*) if
`r₁₂ · r₁₃ + r₂₃ ≻ r₁₂ - r₁₃ ≺ r₂₃ = 0`. -/
def IsADYBESolution (r : A ⊗[R] A) : Prop := adYBETensor r = 0

/-- Definitional formula for `AntiDendriform.IsADYBESolution`. -/
theorem isADYBESolution_def (r : A ⊗[R] A) : IsADYBESolution r = (adYBETensor r = 0) := rfl

@[simp, grind =] theorem isADYBESolution_iff (r : A ⊗[R] A) :
    IsADYBESolution r ↔ adYBETensor r = 0 := Iff.rfl

/-- The zero tensor satisfies the anti-dendriform Yang-Baxter equation. -/
theorem isADYBESolution_zero : IsADYBESolution (0 : A ⊗[R] A) := adYBETensor_zero

/-- Negating `r` preserves solutions of the anti-dendriform Yang-Baxter equation. -/
theorem isADYBESolution_neg_iff (r : A ⊗[R] A) :
    IsADYBESolution (-r) ↔ IsADYBESolution r := by simp

/-- For skew-symmetric `r : A ⊗[R] A` (`r + τ r = 0`), applying `cyclicPerm123` (`σ₁₂₃`) to the
AD-YBE tensor yields `-(r₁₂ ≺ r₁₃ + r₂₃ · r₁₂ + r₁₃ ≻ r₂₃)`. -/
theorem cyclicPerm123_adYBETensor_of_skewSymm {r : A ⊗[R] A}
    (hr : r + TensorProduct.comm R A A r = 0) :
    cyclicPerm123 (adYBETensor r) = -(leg12Prec13 r r + leg23Dot12 r r + leg13Succ23 r r) := by
  have hcomm : TensorProduct.comm R A A r = -r := eq_neg_of_add_eq_zero_right hr
  rw [adYBETensor_def, map_sub, map_add, leg12Dot13_def, leg23Succ12_def, leg13Prec23_def,
    cyclicPerm123_leg12Op13, cyclicPerm123_leg23Op12, cyclicPerm123_leg13Op23, hcomm,
    ← leg23Dot12_def, ← leg13Succ23_def, ← leg12Prec13_def]
  simp only [map_neg, LinearMap.neg_apply]; abel

/-- For skew-symmetric `r : A ⊗[R] A` (`r + τ r = 0`), applying `cyclicPerm132` (`σ₁₃₂`) to the
AD-YBE tensor yields `r₂₃ ≺ r₁₂ + r₁₃ · r₂₃ - r₁₂ ≻ r₁₃`. -/
theorem cyclicPerm132_adYBETensor_of_skewSymm {r : A ⊗[R] A}
    (hr : r + TensorProduct.comm R A A r = 0) :
    cyclicPerm132 (adYBETensor r) = leg23Prec12 r r + leg13Dot23 r r - leg12Succ13 r r := by
  have hcomm : TensorProduct.comm R A A r = -r := eq_neg_of_add_eq_zero_right hr
  rw [adYBETensor_def, map_sub, map_add, leg12Dot13_def, leg23Succ12_def, leg13Prec23_def,
    cyclicPerm132_leg12Op13, cyclicPerm132_leg23Op12, cyclicPerm132_leg13Op23, hcomm,
    ← leg13Dot23_def, ← leg12Succ13_def, ← leg23Prec12_def]
  simp only [map_neg, LinearMap.neg_apply]; abel

/-- Skew-symmetric `(Ca1)` difference formula in terms of `cyclicPerm123 (adYBETensor r)`. -/
theorem coboundary_ca1_diff_eq_of_skewSymm {r : A ⊗[R] A}
    (hr : r + TensorProduct.comm R A A r = 0) (x : A) :
    ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        (coboundaryComulSucc r).rTensor A ∘ₗ coboundaryComulPrec r) x -
      ((coboundaryComulPrec r).lTensor A ∘ₗ coboundaryComulSucc r) x =
      -((mapLeg1 (rPrec R x) - mapLeg3 (lSucc R x)) (cyclicPerm123 (adYBETensor r))) := by
  rw [coboundary_ca1_diff_eq, cyclicPerm123_adYBETensor_of_skewSymm hr, map_neg, neg_neg]

/-- Skew-symmetric `(CD8)` sum formula in terms of `cyclicPerm132 (adYBETensor r)`. -/
theorem coboundary_ca2_succ_sum_eq_of_skewSymm {r : A ⊗[R] A}
    (hr : r + TensorProduct.comm R A A r = 0) (x : A) :
    ((coboundaryComulSucc r).lTensor A ∘ₗ coboundaryComulSucc r) x +
      ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        (coboundaryComulSucc r + coboundaryComulPrec r).rTensor A ∘ₗ coboundaryComulSucc r) x =
      (mapLeg1 (rPrec R x) + mapLeg3 (lDot R x)) (cyclicPerm132 (adYBETensor r)) := by
  have hinner : leg13Dot23 r r - leg12Dot13 r r - leg23Succ12 r r + leg12Prec13 r r +
      leg23Dot12 r r = leg23Prec12 r r + leg13Dot23 r r - leg12Succ13 r r := by
    rw [leg12Dot13_apply_eq_add r r, leg23Dot12_apply_eq_add r r]; abel
  rw [coboundary_ca2_succ_sum_eq, cyclicPerm132_adYBETensor_of_skewSymm hr]
  simp only [sub_self, LinearMap.zero_apply, map_zero, zero_add, hinner, LinearMap.add_apply]; abel

/-- Equal-tensor `(CD9)` sum formula in terms of `adYBETensor r`. -/
theorem coboundary_ca2_prec_sum_eq_self (r : A ⊗[R] A) (x : A) :
    ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        (coboundaryComulPrec r).rTensor A ∘ₗ coboundaryComulPrec r) x +
      ((coboundaryComulSucc r + coboundaryComulPrec r).lTensor A ∘ₗ coboundaryComulPrec r) x =
      (mapLeg1 (rDot R x) + mapLeg3 (lSucc R x)) (adYBETensor r) := by
  have hinner : leg12Dot13 r r - leg23Prec12 r r - leg13Dot23 r r + leg23Dot12 r r +
      leg13Succ23 r r = adYBETensor r := by
    rw [adYBETensor_def, leg23Dot12_apply_eq_add r r, leg13Dot23_apply_eq_add r r]; abel
  rw [coboundary_ca2_prec_sum_eq]
  simp only [sub_self, map_zero, LinearMap.zero_apply, add_zero, hinner, ← adYBETensor_def,
    LinearMap.add_apply]

/-- Skew-symmetric `(CD10)` difference formula in terms of `cyclicPerm132 (adYBETensor r)` and
`adYBETensor r`. -/
theorem coboundary_ca2_succ_prec_diff_eq_of_skewSymm {r : A ⊗[R] A}
    (hr : r + TensorProduct.comm R A A r = 0) (x : A) :
    ((coboundaryComulSucc r).lTensor A ∘ₗ coboundaryComulSucc r) x -
      ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        (coboundaryComulPrec r).rTensor A ∘ₗ coboundaryComulPrec r) x =
      mapLeg1 (rPrec R x) (cyclicPerm132 (adYBETensor r)) -
        mapLeg3 (lSucc R x) (adYBETensor r) := by
  rw [coboundary_ca2_succ_prec_diff_eq, cyclicPerm132_adYBETensor_of_skewSymm hr,
    ← adYBETensor_def, sub_add_cancel]

/-- Skew-symmetric `(CD7)` criterion in terms of `cyclicPerm123 (adYBETensor r)`. -/
theorem isCoboundaryCD7_skewSymm_iff {r : A ⊗[R] A}
    (hr : r + TensorProduct.comm R A A r = 0) :
    IsCoboundaryCD7 r r ↔ ∀ x : A,
      (mapLeg1 (rPrec R x) - mapLeg3 (lSucc R x)) (cyclicPerm123 (adYBETensor r)) = 0 := by
  rw [← coboundary_ca1_iff, LinearMap.ext_iff]
  exact forall_congr' fun x ↦ by
    rw [← sub_eq_zero, coboundary_ca1_diff_eq_of_skewSymm hr, neg_eq_zero]

/-- Skew-symmetric `(CD8)` criterion in terms of `cyclicPerm132 (adYBETensor r)`. -/
theorem isCoboundaryCD8_skewSymm_iff {r : A ⊗[R] A}
    (hr : r + TensorProduct.comm R A A r = 0) :
    IsCoboundaryCD8 r r ↔ ∀ x : A,
      (mapLeg1 (rPrec R x) + mapLeg3 (lDot R x)) (cyclicPerm132 (adYBETensor r)) = 0 := by
  rw [← coboundary_ca2_succ_iff, LinearMap.ext_iff]
  exact forall_congr' fun x ↦ by
    rw [LinearMap.neg_apply, ← add_eq_zero_iff_eq_neg, coboundary_ca2_succ_sum_eq_of_skewSymm hr]

/-- Equal-tensor specialization of `(CD9)` in terms of `adYBETensor r`. -/
theorem isCoboundaryCD9_self_iff (r : A ⊗[R] A) :
    IsCoboundaryCD9 r r ↔ ∀ x : A,
      (mapLeg1 (rDot R x) + mapLeg3 (lSucc R x)) (adYBETensor r) = 0 := by
  rw [← coboundary_ca2_prec_iff, LinearMap.ext_iff]
  exact forall_congr' fun x ↦ by
    rw [LinearMap.neg_apply, ← add_eq_zero_iff_eq_neg, coboundary_ca2_prec_sum_eq_self]

/-- Skew-symmetric `(CD10)` criterion via `cyclicPerm132 (adYBETensor r)` and `adYBETensor r`. -/
theorem isCoboundaryCD10_skewSymm_iff {r : A ⊗[R] A}
    (hr : r + TensorProduct.comm R A A r = 0) :
    IsCoboundaryCD10 r r ↔ ∀ x : A,
      mapLeg1 (rPrec R x) (cyclicPerm132 (adYBETensor r)) =
        mapLeg3 (lSucc R x) (adYBETensor r) := by
  rw [← coboundary_ca2_succ_prec_iff, LinearMap.ext_iff]
  exact forall_congr' fun x ↦ by
    rw [← sub_eq_zero, coboundary_ca2_succ_prec_diff_eq_of_skewSymm hr, sub_eq_zero]

/-- Exact characterization of coboundary anti-dendriform D-bialgebras associated to a
skew-symmetric tensor `r : A ⊗[R] A` (`r + τ r = 0`) via `adYBETensor r` and its cyclic shifts. -/
theorem isDBialgebra_coboundary_skewSymm_iff {r : A ⊗[R] A}
    (hr : r + TensorProduct.comm R A A r = 0) :
    IsDBialgebra (coboundaryComulSucc r) (coboundaryComulPrec r) ↔
      (∀ x : A, (mapLeg1 (rPrec R x) - mapLeg3 (lSucc R x)) (cyclicPerm123 (adYBETensor r)) = 0) ∧
      (∀ x : A, (mapLeg1 (rPrec R x) + mapLeg3 (lDot R x)) (cyclicPerm132 (adYBETensor r)) = 0) ∧
      (∀ x : A, (mapLeg1 (rDot R x) + mapLeg3 (lSucc R x)) (adYBETensor r) = 0) ∧
      (∀ x : A,
        mapLeg1 (rPrec R x) (cyclicPerm132 (adYBETensor r)) =
          mapLeg3 (lSucc R x) (adYBETensor r)) := by
  rw [isDBialgebra_coboundary_iff_isCoalgebra_of_skewSymm hr, isCoalgebra_coboundary_iff,
    isCoboundaryCD7_skewSymm_iff hr, isCoboundaryCD8_skewSymm_iff hr, isCoboundaryCD9_self_iff,
    isCoboundaryCD10_skewSymm_iff hr]

/-- Every skew-symmetric (`r + τ r = 0`) AD-YBE solution defines a coboundary coalgebra. -/
theorem IsADYBESolution.isCoalgebra_coboundary_of_skewSymm {r : A ⊗[R] A}
    (had : IsADYBESolution r) (hr : r + TensorProduct.comm R A A r = 0) :
    IsCoalgebra (coboundaryComulSucc r) (coboundaryComulPrec r) := by
  rw [isADYBESolution_iff] at had
  rw [isCoalgebra_coboundary_iff, isCoboundaryCD7_skewSymm_iff hr,
    isCoboundaryCD8_skewSymm_iff hr, isCoboundaryCD9_self_iff, isCoboundaryCD10_skewSymm_iff hr,
    had]; simp

/-- Every skew-symmetric (`r + τ r = 0`) AD-YBE solution defines a coboundary D-bialgebra. -/
theorem IsADYBESolution.isDBialgebra_coboundary_of_skewSymm {r : A ⊗[R] A}
    (had : IsADYBESolution r) (hr : r + TensorProduct.comm R A A r = 0) :
    IsDBialgebra (coboundaryComulSucc r) (coboundaryComulPrec r) :=
  (isDBialgebra_coboundary_iff_isCoalgebra_of_skewSymm hr).mpr
    (had.isCoalgebra_coboundary_of_skewSymm hr)

end ADYBE

/-! ### 5. Nontrivial positive and negative witnesses -/

section Witnesses

private lemma quadraticNilpotent_prec_zero (x y : QuadraticNilpotent) :
    AntiDendriformRing.prec x y = 0 := rfl

private lemma quadraticNilpotent_succ_e₁_left (y : QuadraticNilpotent) :
    AntiDendriformRing.succ QuadraticNilpotent.e₁ y = 0 := by
  ext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => exact zero_mul _

private lemma quadraticNilpotent_succ_e₁_right (x : QuadraticNilpotent) :
    AntiDendriformRing.succ x QuadraticNilpotent.e₁ = 0 := by
  ext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => exact mul_zero _

private lemma quadraticNilpotent_succ_e₀_e₀ :
    AntiDendriformRing.succ QuadraticNilpotent.e₀ QuadraticNilpotent.e₀ =
      QuadraticNilpotent.e₁ := by
  ext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => exact mul_one 1

/-- On `QuadraticNilpotent`, `e₀ ⊗ e₁ - e₁ ⊗ e₀` is a nonzero skew-symmetric AD-YBE solution. -/
theorem QuadraticNilpotent.isADYBESolution_skew :
    let r : QuadraticNilpotent ⊗[ℚ] QuadraticNilpotent :=
      QuadraticNilpotent.e₀ ⊗ₜ[ℚ] QuadraticNilpotent.e₁ -
        QuadraticNilpotent.e₁ ⊗ₜ[ℚ] QuadraticNilpotent.e₀
    r ≠ 0 ∧ r + TensorProduct.comm ℚ QuadraticNilpotent QuadraticNilpotent r = 0 ∧
      IsADYBESolution r := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := congr_arg
      ((TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
        TensorProduct.map QuadraticNilpotent.coord₀ QuadraticNilpotent.coord₁) h
    simp at h0
  · simp only [map_sub, TensorProduct.comm_tmul]; abel
  · rw [isADYBESolution_iff, adYBETensor_def]
    simp only [map_sub, LinearMap.sub_apply, leg12Dot13_tmul, leg23Succ12_tmul, leg13Prec23_tmul,
      AntiDendriformRing.dot_def, quadraticNilpotent_prec_zero, add_zero,
      quadraticNilpotent_succ_e₁_left, quadraticNilpotent_succ_e₁_right,
      quadraticNilpotent_succ_e₀_e₀, TensorProduct.zero_tmul, TensorProduct.tmul_zero, sub_zero]
    abel

/-- Positive `[Nontrivial]` witness: there exists a nontrivial anti-dendriform `ℚ`-algebra and a
nonzero skew-symmetric AD-YBE solution with nonzero induced coboundary comultiplication. -/
theorem exists_nonzero_skewSymm_isADYBESolution :
    ∃ (A : Type) (_ : AntiDendriformRing A) (_ : AntiDendriformModule ℚ A) (_ : Nontrivial A)
      (r : A ⊗[ℚ] A),
      r ≠ 0 ∧ r + TensorProduct.comm ℚ A A r = 0 ∧
      IsADYBESolution r ∧ coboundaryComulSucc r ≠ 0 := by
  refine ⟨QuadraticNilpotent, inferInstance, inferInstance, inferInstance,
    QuadraticNilpotent.e₀ ⊗ₜ[ℚ] QuadraticNilpotent.e₁ -
      QuadraticNilpotent.e₁ ⊗ₜ[ℚ] QuadraticNilpotent.e₀, ?_⟩
  rcases QuadraticNilpotent.isADYBESolution_skew with ⟨hne, hskew, had⟩
  rcases QuadraticNilpotent.coboundary_skew_eq_comulSucc with ⟨hcomul, -⟩
  exact ⟨hne, hskew, had, hcomul.symm ▸ QuadraticNilpotent.isDBialgebra_comulSucc.1⟩

/-- Coordinate functional `x ↦ x i` on `TruncatedCubic`. -/
def TruncatedCubic.coord (i : Fin 3) : TruncatedCubic →ₗ[ℚ] ℚ :=
  { toFun := fun x ↦ x i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem TruncatedCubic.coord_apply (i : Fin 3) (x : TruncatedCubic) :
    TruncatedCubic.coord i x = x i := rfl

private def truncatedCubicTripleCoord (i j k : Fin 3) :
    TruncatedCubic ⊗[ℚ] (TruncatedCubic ⊗[ℚ] TruncatedCubic) →ₗ[ℚ] ℚ :=
  TensorProduct.lift ((TruncatedCubic.coord i).smulRight
    (TensorProduct.lift ((TruncatedCubic.coord j).smulRight (TruncatedCubic.coord k))))

private lemma truncatedCubic_succ_eq (x y : TruncatedCubic) :
    AntiDendriformRing.succ x y =
      ((1 / 2 : ℚ) * TruncatedCubic.coord 0 x * TruncatedCubic.coord 0 y) • TruncatedCubic.e₁ +
        (2 * TruncatedCubic.coord 0 x * TruncatedCubic.coord 1 y -
          TruncatedCubic.coord 1 x * TruncatedCubic.coord 0 y) • TruncatedCubic.e₂ := by
  ext ⟨i, hi⟩
  match i, hi with
  | 0, _ => change (0 : ℚ) = _ * 0 + _ * 0; ring
  | 1, _ =>
    change (1 / 2 : ℚ) * x 0 * y 0 = _ * 1 + _ * 0
    simp only [TruncatedCubic.coord_apply]; ring
  | 2, _ =>
    change 2 * x 0 * y 1 - x 1 * y 0 = _ * 0 + _ * 1
    simp only [TruncatedCubic.coord_apply]; ring

private lemma truncatedCubic_prec_eq (x y : TruncatedCubic) :
    AntiDendriformRing.prec x y =
      ((1 / 2 : ℚ) * TruncatedCubic.coord 0 x * TruncatedCubic.coord 0 y) • TruncatedCubic.e₁ +
        (-TruncatedCubic.coord 0 x * TruncatedCubic.coord 1 y +
          2 * TruncatedCubic.coord 1 x * TruncatedCubic.coord 0 y) • TruncatedCubic.e₂ := by
  ext ⟨i, hi⟩
  match i, hi with
  | 0, _ => change (0 : ℚ) = _ * 0 + _ * 0; ring
  | 1, _ =>
    change (1 / 2 : ℚ) * x 0 * y 0 = _ * 1 + _ * 0
    simp only [TruncatedCubic.coord_apply]; ring
  | 2, _ =>
    change -x 0 * y 1 + 2 * x 1 * y 0 = _ * 0 + _ * 1
    simp only [TruncatedCubic.coord_apply]; ring

private lemma truncatedCubic_e₂_mul (x : TruncatedCubic) :
    AntiDendriformRing.succ TruncatedCubic.e₂ x = 0 ∧
    AntiDendriformRing.succ x TruncatedCubic.e₂ = 0 ∧
    AntiDendriformRing.prec TruncatedCubic.e₂ x = 0 ∧
    AntiDendriformRing.prec x TruncatedCubic.e₂ = 0 ∧
    AntiDendriformRing.dot TruncatedCubic.e₂ x = 0 ∧
    AntiDendriformRing.dot x TruncatedCubic.e₂ = 0 := by
  simp [AntiDendriformRing.dot_def, truncatedCubic_succ_eq, truncatedCubic_prec_eq]

private lemma truncatedCubic_e₀_e₀_mul :
    AntiDendriformRing.succ TruncatedCubic.e₀ TruncatedCubic.e₀ =
      (1 / 2 : ℚ) • TruncatedCubic.e₁ ∧
    AntiDendriformRing.prec TruncatedCubic.e₀ TruncatedCubic.e₀ =
      (1 / 2 : ℚ) • TruncatedCubic.e₁ := by
  simp [truncatedCubic_succ_eq, truncatedCubic_prec_eq]

/-- Explicit AD-YBE tensor of `e₀ ⊗ e₂ - e₂ ⊗ e₀` on `TruncatedCubic`. -/
theorem TruncatedCubic.adYBETensor_e₀_e₂ :
    adYBETensor
        (TruncatedCubic.e₀ ⊗ₜ[ℚ] TruncatedCubic.e₂ -
          TruncatedCubic.e₂ ⊗ₜ[ℚ] TruncatedCubic.e₀) =
      TruncatedCubic.e₁ ⊗ₜ[ℚ] (TruncatedCubic.e₂ ⊗ₜ[ℚ] TruncatedCubic.e₂) -
        (1 / 2 : ℚ) • (TruncatedCubic.e₂ ⊗ₜ[ℚ] (TruncatedCubic.e₁ ⊗ₜ[ℚ] TruncatedCubic.e₂)) -
        (1 / 2 : ℚ) • (TruncatedCubic.e₂ ⊗ₜ[ℚ] (TruncatedCubic.e₂ ⊗ₜ[ℚ] TruncatedCubic.e₁)) := by
  rcases truncatedCubic_e₂_mul TruncatedCubic.e₀ with ⟨hs20, hs02, hp20, hp02, hd20, hd02⟩
  rcases truncatedCubic_e₂_mul TruncatedCubic.e₂ with ⟨hs22, -, hp22, -, hd22, -⟩
  rcases truncatedCubic_e₀_e₀_mul with ⟨hs00, hp00⟩
  rw [adYBETensor_def]
  simp only [map_sub, LinearMap.sub_apply, leg12Dot13_tmul, leg23Succ12_tmul, leg13Prec23_tmul,
    TruncatedCubic.dot_e₀_e₀_ne_zero.1, hd02, hd20, hd22, hs02, hs20, hs22, hs00, hp02, hp20,
    hp22, hp00, TensorProduct.zero_tmul, TensorProduct.tmul_zero, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, sub_zero, zero_sub]
  abel

/-- Counterexample to the converse of sufficiency in the skew-symmetric case: on `TruncatedCubic`,
`r = e₀ ⊗ e₂ - e₂ ⊗ e₀` is skew-symmetric and defines a nonzero coboundary anti-dendriform
D-bialgebra, yet does not satisfy the AD-YBE (`adYBETensor r ≠ 0`). -/
theorem TruncatedCubic.isDBialgebra_and_not_isADYBESolution :
    let r : TruncatedCubic ⊗[ℚ] TruncatedCubic :=
      TruncatedCubic.e₀ ⊗ₜ[ℚ] TruncatedCubic.e₂ - TruncatedCubic.e₂ ⊗ₜ[ℚ] TruncatedCubic.e₀
    r + TensorProduct.comm ℚ TruncatedCubic TruncatedCubic r = 0 ∧
      coboundaryComulSucc r ≠ 0 ∧
      IsDBialgebra (coboundaryComulSucc r) (coboundaryComulPrec r) ∧
      ¬ IsADYBESolution r := by
  dsimp only
  have hr : (TruncatedCubic.e₀ ⊗ₜ[ℚ] TruncatedCubic.e₂ -
      TruncatedCubic.e₂ ⊗ₜ[ℚ] TruncatedCubic.e₀) +
      TensorProduct.comm ℚ TruncatedCubic TruncatedCubic
        (TruncatedCubic.e₀ ⊗ₜ[ℚ] TruncatedCubic.e₂ -
          TruncatedCubic.e₂ ⊗ₜ[ℚ] TruncatedCubic.e₀) = 0 := by
    simp only [map_sub, TensorProduct.comm_tmul]; abel
  refine ⟨hr, ?_, ?_, ?_⟩
  · intro hzero
    have hproj := congr_arg
      ((TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
        TensorProduct.map (TruncatedCubic.coord 2) (TruncatedCubic.coord 1))
      (LinearMap.congr_fun hzero TruncatedCubic.e₀)
    simp [truncatedCubic_succ_eq, truncatedCubic_prec_eq, AntiDendriformRing.dot_def] at hproj
  · rw [isDBialgebra_coboundary_skewSymm_iff hr]
    have he₁ (x : TruncatedCubic) :
        AntiDendriformRing.prec TruncatedCubic.e₁ x =
          (2 * TruncatedCubic.coord 0 x) • TruncatedCubic.e₂ ∧
        AntiDendriformRing.succ x TruncatedCubic.e₁ =
          (2 * TruncatedCubic.coord 0 x) • TruncatedCubic.e₂ ∧
        AntiDendriformRing.dot TruncatedCubic.e₁ x =
          TruncatedCubic.coord 0 x • TruncatedCubic.e₂ ∧
        AntiDendriformRing.dot x TruncatedCubic.e₁ =
          TruncatedCubic.coord 0 x • TruncatedCubic.e₂ := by
      have hc0 : TruncatedCubic.coord 0 TruncatedCubic.e₁ = 0 := rfl
      have hc1 : TruncatedCubic.coord 1 TruncatedCubic.e₁ = 1 := rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [truncatedCubic_prec_eq, hc0, hc1]
        simp only [mul_zero, zero_mul, zero_smul, zero_add, neg_zero, mul_one]
      · rw [truncatedCubic_succ_eq, hc0, hc1]
        simp only [mul_zero, zero_smul, zero_add, mul_one, sub_zero]
      · rw [AntiDendriformRing.dot_def, truncatedCubic_prec_eq, truncatedCubic_succ_eq, hc0, hc1]
        simp only [mul_zero, zero_mul, zero_smul, zero_add, neg_zero, mul_one, one_mul, ← add_smul]
        congr 1; ring
      · rw [AntiDendriformRing.dot_def, truncatedCubic_prec_eq, truncatedCubic_succ_eq, hc0, hc1]
        simp only [mul_zero, zero_smul, zero_add, mul_one, sub_zero, ← add_smul]
        congr 1; ring
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    all_goals
      rcases truncatedCubic_e₂_mul x with ⟨-, hsx2, hp2x, -, hd2x, hdx2⟩
      rcases he₁ x with ⟨hp1x, hsx1, hd1x, hdx1⟩
      rw [TruncatedCubic.adYBETensor_e₀_e₂]
      simp only [LinearMap.sub_apply, LinearMap.add_apply, map_sub, map_smul, cyclicPerm123_tmul,
        cyclicPerm132_tmul, mapLeg1_tmul, mapLeg3_tmul, rPrec_apply, lSucc_apply, rDot_apply,
        lDot_apply, hsx2, hp2x, hd2x, hdx2, hp1x, hsx1, hd1x, hdx1, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_zero,
        sub_zero, zero_sub, add_zero, zero_add, smul_neg, smul_smul]
    all_goals
      rw [show (1 / 2 : ℚ) * (2 * TruncatedCubic.coord 0 x) = TruncatedCubic.coord 0 x by ring]
    all_goals abel
  · intro had
    rw [isADYBESolution_iff] at had
    have hval := congr_arg (truncatedCubicTripleCoord 1 2 2)
      (had.symm.trans TruncatedCubic.adYBETensor_e₀_e₂)
    simp [truncatedCubicTripleCoord] at hval

/-- Negative `[Nontrivial]` witness: there exists a nontrivial anti-dendriform `ℚ`-algebra and a
skew-symmetric tensor `r` that does not satisfy the anti-dendriform Yang-Baxter equation. -/
theorem exists_skewSymm_not_isADYBESolution :
    ∃ (A : Type) (_ : AntiDendriformRing A) (_ : AntiDendriformModule ℚ A) (_ : Nontrivial A)
      (r : A ⊗[ℚ] A),
      r + TensorProduct.comm ℚ A A r = 0 ∧ ¬ IsADYBESolution r := by
  rcases TruncatedCubic.isDBialgebra_and_not_isADYBESolution with ⟨hr, -, -, hnot⟩
  exact ⟨TruncatedCubic, inferInstance, inferInstance, inferInstance,
    TruncatedCubic.e₀ ⊗ₜ[ℚ] TruncatedCubic.e₂ - TruncatedCubic.e₂ ⊗ₜ[ℚ] TruncatedCubic.e₀,
    hr, hnot⟩

end Witnesses

end AntiDendriform
