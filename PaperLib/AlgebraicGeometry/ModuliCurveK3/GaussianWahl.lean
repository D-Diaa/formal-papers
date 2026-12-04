module

public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import TauCeti.LinearAlgebra.BilinearMap.Multilinear

import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Wahl's Gaussian Wronskian Map, Veronese Surjectivity, and Hyperelliptic Eigenspace Model

This module develops the differential-algebraic theory of Wahl's first Gaussian (Wronskian) map
over arbitrary commutative rings and fields of characteristic zero:

* **Algebraic Wronskian, exterior-square Gaussian map, and universal Kähler factorization**:
  `Derivation.wronskianBilin`, `Derivation.wronskianAlt`, `Derivation.gaussianMap`,
  `KaehlerDifferential.gaussianMap`, the universal lift factorization
  `Derivation.gaussianMap_eq_liftKaehlerDifferential_comp`, line-bundle gauge-twist covariance
  `Derivation.wronskianBilin_mul_same`, the three-term Plücker–Jacobi syzygy
  `Derivation.wronskianBilin_jacobi`, the multiplication-kernel Gaussian differential
  `Algebra.mulKernelGaussianPreMap` / `Derivation.mulKernelGaussianMap` with skew-symmetry under
  tensor swap, and the submodule restriction `Derivation.subspaceGaussianMap`.
* **Veronese rational-normal-curve Gaussian surjectivity and syzygies**:
  the degree cancellation `Polynomial.wronskian_mem_degreeLT` on `Polynomial.degreeLT k (m + 2)`,
  the Veronese Gaussian map `Polynomial.veroneseGaussianMap`, monomial wedge evaluation
  `Polynomial.coe_veroneseGaussianMap_monomial`, characteristic-zero surjectivity
  `Polynomial.veroneseGaussianMap_surjective`, kernel dimension `m.choose 2`
  (`Polynomial.finrank_ker_veroneseGaussianMap`), bijectivity in degrees `1` and `2` (`m = 0, 1`),
  and the explicit nonzero twisted-cubic Wahl syzygy `Polynomial.twistedCubicWahlSyzygy` at `m = 2`.
* **Split eigenspace model for hyperelliptic canonical Gaussian corank**:
  the algebraic model `Polynomial.hyperellipticCanonicalGaussianMap`, which embeds
  `Polynomial.veroneseGaussianMap k m` into the second factor of the split target
  `Polynomial.degreeLT k (3 * m + 4) × Polynomial.degreeLT k (2 * m + 1)` modeling the
  $\mathbb{Z}/2\mathbb{Z}$-eigenspace decomposition of $H^0(C, \omega_C^{\otimes 3})$ for
  hyperelliptic genus `g = m + 2` (taking the eigenspace splitting and vanishing on the
  $-1$-eigenspace as input rather than constructing a hyperelliptic curve or involution).
  As a linear-algebraic corollary of Veronese surjectivity, this model has image dimension
  `2 * m + 1 = 2 * g - 3`, kernel dimension `m.choose 2`, target dimension `5 * (m + 2) - 5`,
  cokernel dimension `3 * (m + 2) - 2`, and is never surjective
  (`Polynomial.not_surjective_hyperellipticCanonicalGaussianMap`).

## Main declarations

* `Derivation.wronskianBilin`, `Derivation.wronskianAlt`, `Derivation.gaussianMap`,
  `KaehlerDifferential.gaussianMap`, `Derivation.gaussianMap_eq_liftKaehlerDifferential_comp`.
* `Derivation.wronskianBilin_mul_same`, `Derivation.wronskianBilin_jacobi`,
  `Derivation.wronskianBilin_mul_right`, `Derivation.wronskianBilin_mul_left`.
* `Algebra.mulKernelGaussianPreMap`, `Derivation.mulKernelGaussianMap`,
  `Algebra.mulKernelGaussianPreMap_add_comm`, `Derivation.mulKernelGaussianMap_comm`,
  `Derivation.mulKernelGaussianMap_skew`.
* `Derivation.subspaceGaussianMap`, `Derivation.subtype_comp_subspaceGaussianMap`.
* `Polynomial.veroneseGaussianMap`, `Polynomial.veroneseGaussianMap_surjective`,
  `Polynomial.finrank_ker_veroneseGaussianMap`, `Polynomial.veroneseGaussianMap_bijective_zero`,
  `Polynomial.veroneseGaussianMap_bijective_one`, `Polynomial.twistedCubicWahlSyzygy`,
  `Polynomial.veroneseGaussianMap_twistedCubicWahlSyzygy`,
  `Polynomial.twistedCubicWahlSyzygy_ne_zero`.
* `Polynomial.hyperellipticCanonicalGaussianMap`,
  `Polynomial.finrank_range_hyperellipticCanonicalGaussianMap`,
  `Polynomial.finrank_ker_hyperellipticCanonicalGaussianMap`,
  `Polynomial.finrank_codomain_hyperellipticCanonicalGaussianMap`,
  `Polynomial.finrank_coker_hyperellipticCanonicalGaussianMap`,
  `Polynomial.not_surjective_hyperellipticCanonicalGaussianMap`.
-/

public section

open scoped TensorProduct
open Polynomial

/-! ### Algebraic Wronskian, Exterior-Square Gaussian Map, and Universal Kähler Factorization -/

namespace Derivation

section WronskianAndGaussian

variable {k A Ω : Type*} [CommRing k] [CommRing A] [Algebra k A]
  [AddCommGroup Ω] [Module k Ω] [Module A Ω] [IsScalarTower k A Ω]

/-- The algebraic Wronskian `k`-bilinear map `W_δ : A →ₗ[k] A →ₗ[k] Ω` attached to a `k`-derivation
`δ : Derivation k A Ω`, sending `(f, g)` to `f • δ g - g • δ f`. -/
@[expose]
def wronskianBilin (δ : Derivation k A Ω) : A →ₗ[k] A →ₗ[k] Ω :=
  LinearMap.mk₂ k (fun f g ↦ f • δ g - g • δ f)
    (fun f₁ f₂ g ↦ by rw [add_smul, δ.map_add, smul_add, sub_add_sub_comm])
    (fun c f g ↦ by rw [smul_assoc, δ.map_smul, smul_comm g c (δ f), smul_sub])
    (fun f g₁ g₂ ↦ by rw [δ.map_add, smul_add, add_smul, sub_add_sub_comm])
    (fun c f g ↦ by rw [δ.map_smul, smul_comm f c (δ g), smul_assoc, smul_sub])

/-- Definitional unfolding of `Derivation.wronskianBilin` as a `LinearMap.mk₂` bilinear map. -/
theorem wronskianBilin_def (δ : Derivation k A Ω) :
    δ.wronskianBilin =
      LinearMap.mk₂ k (fun f g ↦ f • δ g - g • δ f)
        (fun f₁ f₂ g ↦ by rw [add_smul, δ.map_add, smul_add, sub_add_sub_comm])
        (fun c f g ↦ by rw [smul_assoc, δ.map_smul, smul_comm g c (δ f), smul_sub])
        (fun f g₁ g₂ ↦ by rw [δ.map_add, smul_add, add_smul, sub_add_sub_comm])
        (fun c f g ↦ by rw [δ.map_smul, smul_comm f c (δ g), smul_assoc, smul_sub]) :=
  rfl

/-- Evaluation formula for `Derivation.wronskianBilin`:
`δ.wronskianBilin f g = f • δ g - g • δ f`. -/
@[simp, grind =]
theorem wronskianBilin_apply (δ : Derivation k A Ω) (f g : A) :
    δ.wronskianBilin f g = f • δ g - g • δ f :=
  rfl

/-- The Wronskian bilinear map vanishes on the diagonal `W_δ(f, f) = 0`. -/
theorem wronskianBilin_self (δ : Derivation k A Ω) (f : A) :
    δ.wronskianBilin f f = 0 :=
  sub_self (f • δ f)

/-- The Wronskian bilinear map of any derivation is alternating. -/
theorem isAlt_wronskianBilin (δ : Derivation k A Ω) :
    δ.wronskianBilin.IsAlt :=
  δ.wronskianBilin_self

/-- Skew-symmetry of the Wronskian bilinear map: `W_δ(f, g) = -W_δ(g, f)`. -/
theorem wronskianBilin_swap (δ : Derivation k A Ω) (f g : A) :
    δ.wronskianBilin f g = -δ.wronskianBilin g f := by
  simp only [wronskianBilin_apply, neg_sub]

/-- Evaluating the Wronskian at `1` on the left recovers the derivation `δ`: `W_δ(1, g) = δ g`. -/
theorem wronskianBilin_one_left (δ : Derivation k A Ω) (g : A) :
    δ.wronskianBilin 1 g = δ g := by
  simp [wronskianBilin_apply]

/-- Evaluating the Wronskian at `1` on the right gives `-δ f`: `W_δ(f, 1) = -δ f`. -/
theorem wronskianBilin_one_right (δ : Derivation k A Ω) (f : A) :
    δ.wronskianBilin f 1 = -δ f := by
  simp [wronskianBilin_apply]

/-- Evaluating the Wronskian against a base scalar `algebraMap k A c` on the right gives
`-c • δ f`. -/
theorem wronskianBilin_algebraMap_right (δ : Derivation k A Ω) (f : A) (c : k) :
    δ.wronskianBilin f (algebraMap k A c) = -(c • δ f) := by
  rw [wronskianBilin_apply, δ.map_algebraMap, smul_zero, zero_sub, algebraMap_smul]

/-- Evaluating the Wronskian against a base scalar `algebraMap k A c` on the left gives
`c • δ g`. -/
theorem wronskianBilin_algebraMap_left (δ : Derivation k A Ω) (c : k) (g : A) :
    δ.wronskianBilin (algebraMap k A c) g = c • δ g := by
  rw [wronskianBilin_apply, δ.map_algebraMap, smul_zero, sub_zero, algebraMap_smul]

/-- Right Leibniz product expansion for the Wronskian:
`W_δ(f, g * h) = g • W_δ(f, h) + h • W_δ(f, g) + (g * h) • δ f`. -/
theorem wronskianBilin_mul_right (δ : Derivation k A Ω) (f g h : A) :
    δ.wronskianBilin f (g * h) =
      g • δ.wronskianBilin f h + h • δ.wronskianBilin f g + (g * h) • δ f := by
  simp only [wronskianBilin_apply, δ.leibniz, smul_add, smul_sub, smul_smul]
  have h1 : f * g = g * f := mul_comm f g
  have h2 : f * h = h * f := mul_comm f h
  have h3 : h * g = g * h := mul_comm h g
  rw [h1, h2, h3]
  abel

/-- Left Leibniz product expansion for the Wronskian:
`W_δ(f * g, h) = f • W_δ(g, h) + g • W_δ(f, h) - (f * g) • δ h`. -/
theorem wronskianBilin_mul_left (δ : Derivation k A Ω) (f g h : A) :
    δ.wronskianBilin (f * g) h =
      f • δ.wronskianBilin g h + g • δ.wronskianBilin f h - (f * g) • δ h := by
  simp only [wronskianBilin_apply, δ.leibniz, smul_add, smul_sub, smul_smul]
  have h1 : h * f = f * h := mul_comm h f
  have h2 : h * g = g * h := mul_comm h g
  have h3 : g * f = f * g := mul_comm g f
  rw [h1, h2, h3]
  abel

/-- **Line-bundle gauge-twist covariance** of the Wronskian: rescaling both sections by `u ∈ A`
multiplies the Wronskian by `u ^ 2`, ensuring well-definedness of Wahl's first Gaussian map across
local trivializations of a line bundle. -/
theorem wronskianBilin_mul_same (δ : Derivation k A Ω) (u f g : A) :
    δ.wronskianBilin (u * f) (u * g) = (u ^ 2) • δ.wronskianBilin f g := by
  simp only [wronskianBilin_apply, δ.leibniz, smul_add, smul_sub, smul_smul, sq]
  have h1 : (u * f) * u = (u * u) * f := by ring
  have h2 : (u * g) * u = (u * u) * g := by ring
  have h3 : (u * f) * g = (u * g) * f := by ring
  rw [h1, h2, h3]
  abel

/-- **Plücker–Jacobi three-term cyclic syzygy** for the Wronskian:
`f • W_δ(g, h) + g • W_δ(h, f) + h • W_δ(f, g) = 0`. -/
theorem wronskianBilin_jacobi (δ : Derivation k A Ω) (f g h : A) :
    f • δ.wronskianBilin g h + g • δ.wronskianBilin h f + h • δ.wronskianBilin f g = 0 := by
  simp only [wronskianBilin_apply, smul_sub, smul_smul]
  have h1 : g * f = f * g := mul_comm g f
  have h2 : h * f = f * h := mul_comm h f
  have h3 : h * g = g * h := mul_comm h g
  rw [h1, h2, h3]
  abel

/-- The `2`-argument `k`-alternating Wronskian map `A [⋀^Fin 2]→ₗ[k] Ω` attached to `δ`. -/
@[expose]
def wronskianAlt (δ : Derivation k A Ω) : A [⋀^Fin 2]→ₗ[k] Ω :=
  δ.isAlt_wronskianBilin.toAlternatingMap

/-- Definitional unfolding of `Derivation.wronskianAlt` via `isAlt_wronskianBilin`. -/
theorem wronskianAlt_def (δ : Derivation k A Ω) :
    δ.wronskianAlt = δ.isAlt_wronskianBilin.toAlternatingMap :=
  rfl

/-- Evaluation formula for `Derivation.wronskianAlt` on a pair `v : Fin 2 → A`:
`δ.wronskianAlt v = v 0 • δ (v 1) - v 1 • δ (v 0)`. -/
@[simp, grind =]
theorem wronskianAlt_apply (δ : Derivation k A Ω) (v : Fin 2 → A) :
    δ.wronskianAlt v = v 0 • δ (v 1) - v 1 • δ (v 0) := by
  simp [wronskianAlt]

/-- The **exterior-square Gaussian map** `γ_δ : (⋀[k]^2 A) →ₗ[k] Ω` induced by `δ` via the
universal property of the second exterior power, sending `f ∧ g` to `f • δ g - g • δ f`. -/
@[expose]
noncomputable def gaussianMap (δ : Derivation k A Ω) : (⋀[k]^2 A) →ₗ[k] Ω :=
  exteriorPower.alternatingMapLinearEquiv δ.wronskianAlt

/-- Definitional unfolding of `Derivation.gaussianMap` via
`exteriorPower.alternatingMapLinearEquiv`. -/
theorem gaussianMap_def (δ : Derivation k A Ω) :
    δ.gaussianMap = exteriorPower.alternatingMapLinearEquiv δ.wronskianAlt :=
  rfl

/-- Evaluation of `Derivation.gaussianMap` on a decomposable `2`-wedge
`exteriorPower.ιMulti k 2 v`. -/
@[simp, grind =]
theorem gaussianMap_ιMulti (δ : Derivation k A Ω) (v : Fin 2 → A) :
    δ.gaussianMap (exteriorPower.ιMulti k 2 v) = v 0 • δ (v 1) - v 1 • δ (v 0) := by
  simp [gaussianMap]

end WronskianAndGaussian

end Derivation

namespace KaehlerDifferential

/-- The **universal Kähler Gaussian map** `γ_{A/k} : (⋀[k]^2 A) →ₗ[k] Ω[A⁄k]`, defined as the
exterior-square Gaussian map of the universal Kähler derivation `KaehlerDifferential.D k A`. -/
@[expose]
noncomputable def gaussianMap (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] :
    (⋀[k]^2 A) →ₗ[k] Ω[A⁄k] :=
  (KaehlerDifferential.D k A).gaussianMap

/-- Definitional unfolding of `KaehlerDifferential.gaussianMap` as the Gaussian map of
`KaehlerDifferential.D k A`. -/
theorem gaussianMap_def (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] :
    gaussianMap k A = (KaehlerDifferential.D k A).gaussianMap :=
  rfl

/-- Evaluation of the universal Kähler Gaussian map `KaehlerDifferential.gaussianMap` on a
decomposable `2`-wedge `exteriorPower.ιMulti k 2 v`. -/
@[simp, grind =]
theorem gaussianMap_ιMulti {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (v : Fin 2 → A) :
    gaussianMap k A (exteriorPower.ιMulti k 2 v) =
      v 0 • KaehlerDifferential.D k A (v 1) - v 1 • KaehlerDifferential.D k A (v 0) :=
  (KaehlerDifferential.D k A).gaussianMap_ιMulti v

end KaehlerDifferential

namespace Derivation

section UniversalFactorization

variable {k A Ω : Type*} [CommRing k] [CommRing A] [Algebra k A]
  [AddCommGroup Ω] [Module k Ω] [Module A Ω] [IsScalarTower k A Ω]

/-- **Universal Kähler factorization** of the exterior-square Gaussian map: for every `k`-derivation
`δ : Derivation k A Ω`, `δ.gaussianMap` factors through `KaehlerDifferential.gaussianMap k A` via
the unique `A`-linear lift `δ.liftKaehlerDifferential : Ω[A⁄k] →ₗ[A] Ω`. -/
theorem gaussianMap_eq_liftKaehlerDifferential_comp (δ : Derivation k A Ω) :
    δ.gaussianMap =
      (δ.liftKaehlerDifferential.restrictScalars k).comp (KaehlerDifferential.gaussianMap k A) := by
  ext v
  simp

/-- Pointwise universal Kähler factorization: `δ.liftKaehlerDifferential` sends
`KaehlerDifferential.gaussianMap k A w` to `δ.gaussianMap w`. -/
@[simp, grind =]
theorem liftKaehlerDifferential_gaussianMap_apply (δ : Derivation k A Ω) (w : ⋀[k]^2 A) :
    δ.liftKaehlerDifferential (KaehlerDifferential.gaussianMap k A w) = δ.gaussianMap w :=
  congr($((δ.gaussianMap_eq_liftKaehlerDifferential_comp).symm) w)

end UniversalFactorization

end Derivation

/-! ### Multiplication-Kernel Gaussian Differential and Skew-Symmetry -/

namespace Algebra

section MulKernelPreMap

variable {k A Ω : Type*} [CommRing k] [CommRing A] [Algebra k A]
  [AddCommGroup Ω] [Module k Ω] [Module A Ω] [IsScalarTower k A Ω]

/-- The `k`-linear pre-Gaussian map `A ⊗[k] A →ₗ[k] Ω` induced by `f ⊗ₜ g ↦ f • δ g`. -/
@[expose]
noncomputable def mulKernelGaussianPreMap (δ : Derivation k A Ω) : (A ⊗[k] A) →ₗ[k] Ω :=
  δ.tensorProductTo.restrictScalars k

/-- Definitional unfolding of `Algebra.mulKernelGaussianPreMap` as the `k`-linear restriction of
`δ.tensorProductTo`. -/
theorem mulKernelGaussianPreMap_def (δ : Derivation k A Ω) :
    mulKernelGaussianPreMap δ = δ.tensorProductTo.restrictScalars k :=
  rfl

/-- Evaluation of `Algebra.mulKernelGaussianPreMap δ` on a pure tensor `f ⊗ₜ[k] g`. -/
@[simp, grind =]
theorem mulKernelGaussianPreMap_tmul (δ : Derivation k A Ω) (f g : A) :
    mulKernelGaussianPreMap δ (f ⊗ₜ[k] g) = f • δ g :=
  rfl

/-- Symmetric sum Leibniz identity on `A ⊗[k] A`: adding `mulKernelGaussianPreMap δ` to its
composition with the tensor swap `_root_.TensorProduct.comm k A A` yields `δ ∘ μ_{A/k}`. -/
theorem mulKernelGaussianPreMap_add_comm (δ : Derivation k A Ω) (z : A ⊗[k] A) :
    mulKernelGaussianPreMap δ z + mulKernelGaussianPreMap δ (_root_.TensorProduct.comm k A A z) =
      δ (Algebra.TensorProduct.lmul' k z) := by
  refine _root_.TensorProduct.inductionOn z ?_ ?_
  · intro f g
    simp [Algebra.TensorProduct.lmul'_apply_tmul, δ.leibniz]
  · intro x y hx hy
    simp only [map_add]
    rw [add_add_add_comm, hx, hy]

end MulKernelPreMap

section MulKernelSwap

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Commutativity of multiplication under `_root_.TensorProduct.comm k A A`. -/
theorem lmul'_comm (z : A ⊗[k] A) :
    Algebra.TensorProduct.lmul' k (_root_.TensorProduct.comm k A A z) =
      Algebra.TensorProduct.lmul' k z := by
  refine _root_.TensorProduct.inductionOn z ?_ ?_
  · intro f g
    simp [Algebra.TensorProduct.lmul'_apply_tmul, mul_comm]
  · intro x y hx hy
    simp [map_add, hx, hy]

/-- The tensor swap `_root_.TensorProduct.comm k A A` preserves the multiplication kernel
`LinearMap.ker (Algebra.TensorProduct.lmul' k (S := A)).toLinearMap`. -/
theorem comm_mem_ker_lmul' {z : A ⊗[k] A}
    (hz : z ∈ LinearMap.ker (Algebra.TensorProduct.lmul' k (S := A)).toLinearMap) :
    _root_.TensorProduct.comm k A A z ∈
      LinearMap.ker (Algebra.TensorProduct.lmul' k (S := A)).toLinearMap := by
  rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply] at hz ⊢
  rw [lmul'_comm, hz]

/-- Every skew tensor `f ⊗ₜ g - g ⊗ₜ f` lies in the kernel of algebra multiplication. -/
theorem sub_tmul_mem_ker_lmul' (f g : A) :
    f ⊗ₜ[k] g - g ⊗ₜ[k] f ∈
      LinearMap.ker (Algebra.TensorProduct.lmul' k (S := A)).toLinearMap := by
  rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_sub,
    Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul, mul_comm,
    sub_self]

variable (k A) in
/-- The involutive `k`-linear equivalence induced by `_root_.TensorProduct.comm k A A` on the
multiplication kernel `LinearMap.ker (Algebra.TensorProduct.lmul' k (S := A)).toLinearMap`. -/
@[expose]
def mulKernelSwapEquiv :
    LinearMap.ker (Algebra.TensorProduct.lmul' k (S := A)).toLinearMap ≃ₗ[k]
      LinearMap.ker (Algebra.TensorProduct.lmul' k (S := A)).toLinearMap :=
  LinearEquiv.ofLinearMap
    ((_root_.TensorProduct.comm k A A).toLinearMap.restrict (fun _ hz ↦ comm_mem_ker_lmul' hz))
    ((_root_.TensorProduct.comm k A A).toLinearMap.restrict (fun _ hz ↦ comm_mem_ker_lmul' hz))
    (LinearMap.ext fun z ↦ Subtype.ext <| _root_.TensorProduct.comm_comm k A A z.1)
    (LinearMap.ext fun z ↦ Subtype.ext <| _root_.TensorProduct.comm_comm k A A z.1)

/-- Coercion of `Algebra.mulKernelSwapEquiv k A z` to `A ⊗[k] A` equals
`TensorProduct.comm k A A z.1`. -/
@[simp, grind =]
theorem coe_mulKernelSwapEquiv_apply (z :
    LinearMap.ker (Algebra.TensorProduct.lmul' k (S := A)).toLinearMap) :
    (mulKernelSwapEquiv k A z : A ⊗[k] A) = _root_.TensorProduct.comm k A A z.1 :=
  rfl

/-- `Algebra.mulKernelSwapEquiv k A` is its own inverse. -/
@[simp, grind =]
theorem mulKernelSwapEquiv_symm :
    (mulKernelSwapEquiv k A).symm = mulKernelSwapEquiv k A :=
  rfl

end MulKernelSwap

end Algebra

namespace Derivation

section MulKernelGaussian

variable {k A Ω : Type*} [CommRing k] [CommRing A] [Algebra k A]
  [AddCommGroup Ω] [Module k Ω] [Module A Ω] [IsScalarTower k A Ω]

/-- The **multiplication-kernel Gaussian map**
`Φ_δ : ker(μ_{A/k}) →ₗ[k] Ω`, restricting `Algebra.mulKernelGaussianPreMap δ` to the kernel of
the multiplication map `Algebra.TensorProduct.lmul' k : A ⊗[k] A →ₐ[k] A`. -/
@[expose]
noncomputable def mulKernelGaussianMap (δ : Derivation k A Ω) :
    LinearMap.ker (Algebra.TensorProduct.lmul' k (S := A)).toLinearMap →ₗ[k] Ω :=
  (Algebra.mulKernelGaussianPreMap δ).comp
    (LinearMap.ker (Algebra.TensorProduct.lmul' k (S := A)).toLinearMap).subtype

/-- Definitional unfolding of `Derivation.mulKernelGaussianMap` as the restriction of
`Algebra.mulKernelGaussianPreMap δ` to the multiplication kernel. -/
theorem mulKernelGaussianMap_def (δ : Derivation k A Ω) :
    δ.mulKernelGaussianMap =
      (Algebra.mulKernelGaussianPreMap δ).comp
        (LinearMap.ker (Algebra.TensorProduct.lmul' k (S := A)).toLinearMap).subtype :=
  rfl

/-- Evaluation of `Derivation.mulKernelGaussianMap` on an element of the multiplication
kernel. -/
@[simp, grind =]
theorem mulKernelGaussianMap_apply (δ : Derivation k A Ω)
    (z : LinearMap.ker (Algebra.TensorProduct.lmul' k (S := A)).toLinearMap) :
    δ.mulKernelGaussianMap z = Algebra.mulKernelGaussianPreMap δ z.1 :=
  rfl

/-- **Skew-symmetry of `mulKernelGaussianMap`** under the tensor swap involution on `ker(μ_{A/k})`:
`Φ_δ(τ(z)) = -Φ_δ(z)` for every `z ∈ ker(μ_{A/k})`. -/
theorem mulKernelGaussianMap_comm (δ : Derivation k A Ω)
    (z : LinearMap.ker (Algebra.TensorProduct.lmul' k (S := A)).toLinearMap) :
    δ.mulKernelGaussianMap ⟨TensorProduct.comm k A A z.1, Algebra.comm_mem_ker_lmul' z.2⟩ =
      -δ.mulKernelGaussianMap z := by
  have hsum := Algebra.mulKernelGaussianPreMap_add_comm δ z.1
  have hz0 : Algebra.TensorProduct.lmul' k z.1 = 0 := z.2
  rw [hz0, map_zero] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

/-- Skew-symmetry of `mulKernelGaussianMap` under `Algebra.mulKernelSwapEquiv`. -/
theorem mulKernelGaussianMap_swapEquiv (δ : Derivation k A Ω)
    (z : LinearMap.ker (Algebra.TensorProduct.lmul' k (S := A)).toLinearMap) :
    δ.mulKernelGaussianMap (Algebra.mulKernelSwapEquiv k A z) = -δ.mulKernelGaussianMap z := by
  have hswap : Algebra.mulKernelSwapEquiv k A z =
      ⟨TensorProduct.comm k A A z.1, Algebra.comm_mem_ker_lmul' z.2⟩ := by
    ext
    simp
  rw [hswap]
  exact δ.mulKernelGaussianMap_comm z

/-- Evaluating `mulKernelGaussianMap` on the skew tensor `f ⊗ₜ g - g ⊗ₜ f ∈ ker(μ_{A/k})` recovers
the Wronskian `δ.wronskianBilin f g = f • δ g - g • δ f`. -/
theorem mulKernelGaussianMap_skew (δ : Derivation k A Ω) (f g : A) :
    δ.mulKernelGaussianMap ⟨f ⊗ₜ[k] g - g ⊗ₜ[k] f, Algebra.sub_tmul_mem_ker_lmul' f g⟩ =
      δ.wronskianBilin f g := by
  simp [mulKernelGaussianMap_apply, wronskianBilin_apply]

end MulKernelGaussian

/-! ### Subspace Gaussian Map -/

section SubspaceGaussian

variable {k A Ω : Type*} [CommRing k] [CommRing A] [Algebra k A]
  [AddCommGroup Ω] [Module k Ω] [Module A Ω] [IsScalarTower k A Ω]

/-- Restricted Wronskian `k`-bilinear map `U →ₗ[k] U →ₗ[k] M` for `k`-submodules `U ≤ A` and
`M ≤ Ω` closed under `δ.wronskianBilin`. -/
@[expose]
def subspaceWronskianBilin (δ : Derivation k A Ω) (U : Submodule k A) (M : Submodule k Ω)
    (hUM : ∀ f ∈ U, ∀ g ∈ U, δ.wronskianBilin f g ∈ M) :
    U →ₗ[k] U →ₗ[k] M :=
  LinearMap.mk₂ k (fun f g ↦ ⟨δ.wronskianBilin f.1 g.1, hUM f.1 f.2 g.1 g.2⟩)
    (fun f₁ f₂ g ↦ Subtype.ext <| δ.wronskianBilin.map_add₂ f₁.1 f₂.1 g.1)
    (fun c f g ↦ Subtype.ext <| δ.wronskianBilin.map_smul₂ c f.1 g.1)
    (fun f g₁ g₂ ↦ Subtype.ext <| (δ.wronskianBilin f.1).map_add g₁.1 g₂.1)
    (fun c f g ↦ Subtype.ext <| (δ.wronskianBilin f.1).map_smul c g.1)

/-- Definitional unfolding of `Derivation.subspaceWronskianBilin` as a `LinearMap.mk₂`
bilinear map. -/
theorem subspaceWronskianBilin_def (δ : Derivation k A Ω) (U : Submodule k A) (M : Submodule k Ω)
    (hUM : ∀ f ∈ U, ∀ g ∈ U, δ.wronskianBilin f g ∈ M) :
    δ.subspaceWronskianBilin U M hUM =
      LinearMap.mk₂ k (fun f g ↦ ⟨δ.wronskianBilin f.1 g.1, hUM f.1 f.2 g.1 g.2⟩)
        (fun f₁ f₂ g ↦ Subtype.ext <| δ.wronskianBilin.map_add₂ f₁.1 f₂.1 g.1)
        (fun c f g ↦ Subtype.ext <| δ.wronskianBilin.map_smul₂ c f.1 g.1)
        (fun f g₁ g₂ ↦ Subtype.ext <| (δ.wronskianBilin f.1).map_add g₁.1 g₂.1)
        (fun c f g ↦ Subtype.ext <| (δ.wronskianBilin f.1).map_smul c g.1) :=
  rfl

/-- Coercion of `Derivation.subspaceWronskianBilin` agrees with `Derivation.wronskianBilin` on
underlying elements. -/
@[simp, grind =]
theorem coe_subspaceWronskianBilin_apply (δ : Derivation k A Ω) (U : Submodule k A)
    (M : Submodule k Ω) (hUM : ∀ f ∈ U, ∀ g ∈ U, δ.wronskianBilin f g ∈ M) (f g : U) :
    (δ.subspaceWronskianBilin U M hUM f g : Ω) = δ.wronskianBilin f.1 g.1 :=
  rfl

/-- The restricted Wronskian bilinear map on a submodule is alternating. -/
theorem isAlt_subspaceWronskianBilin (δ : Derivation k A Ω) (U : Submodule k A)
    (M : Submodule k Ω) (hUM : ∀ f ∈ U, ∀ g ∈ U, δ.wronskianBilin f g ∈ M) :
    (δ.subspaceWronskianBilin U M hUM).IsAlt :=
  fun f ↦ Subtype.ext <| δ.wronskianBilin_self f.1

/-- The **subspace Gaussian map** `γ_{δ, U, M} : (⋀[k]^2 U) →ₗ[k] M` induced on `k`-submodules
`U ≤ A` and `M ≤ Ω` whenever `W_δ(U, U) ⊆ M`. -/
@[expose]
noncomputable def subspaceGaussianMap (δ : Derivation k A Ω) (U : Submodule k A)
    (M : Submodule k Ω) (hUM : ∀ f ∈ U, ∀ g ∈ U, δ.wronskianBilin f g ∈ M) :
    (⋀[k]^2 U) →ₗ[k] M :=
  exteriorPower.alternatingMapLinearEquiv
    (δ.isAlt_subspaceWronskianBilin U M hUM).toAlternatingMap

/-- Definitional unfolding of `Derivation.subspaceGaussianMap` via
`exteriorPower.alternatingMapLinearEquiv`. -/
theorem subspaceGaussianMap_def (δ : Derivation k A Ω) (U : Submodule k A)
    (M : Submodule k Ω) (hUM : ∀ f ∈ U, ∀ g ∈ U, δ.wronskianBilin f g ∈ M) :
    δ.subspaceGaussianMap U M hUM =
      exteriorPower.alternatingMapLinearEquiv
        (δ.isAlt_subspaceWronskianBilin U M hUM).toAlternatingMap :=
  rfl

/-- Coercion of `Derivation.subspaceGaussianMap` evaluated on a decomposable `2`-wedge
`exteriorPower.ιMulti k 2 v`. -/
@[simp, grind =]
theorem coe_subspaceGaussianMap_ιMulti (δ : Derivation k A Ω) (U : Submodule k A)
    (M : Submodule k Ω) (hUM : ∀ f ∈ U, ∀ g ∈ U, δ.wronskianBilin f g ∈ M) (v : Fin 2 → U) :
    (δ.subspaceGaussianMap U M hUM (exteriorPower.ιMulti k 2 v) : Ω) =
      (v 0 : A) • δ (v 1 : A) - (v 1 : A) • δ (v 0 : A) := by
  simp [subspaceGaussianMap, subspaceWronskianBilin]

/-- Compatibility of `subspaceGaussianMap` with submodule inclusions and functoriality of
`⋀[k]^2`. -/
theorem subtype_comp_subspaceGaussianMap (δ : Derivation k A Ω) (U : Submodule k A)
    (M : Submodule k Ω) (hUM : ∀ f ∈ U, ∀ g ∈ U, δ.wronskianBilin f g ∈ M) :
    M.subtype.comp (δ.subspaceGaussianMap U M hUM) =
      δ.gaussianMap.comp (exteriorPower.map 2 U.subtype) := by
  ext v
  simp

/-- Pointwise compatibility of `subspaceGaussianMap` with `exteriorPower.map 2 U.subtype`. -/
theorem coe_subspaceGaussianMap_apply (δ : Derivation k A Ω) (U : Submodule k A)
    (M : Submodule k Ω) (hUM : ∀ f ∈ U, ∀ g ∈ U, δ.wronskianBilin f g ∈ M) (w : ⋀[k]^2 U) :
    (δ.subspaceGaussianMap U M hUM w : Ω) = δ.gaussianMap (exteriorPower.map 2 U.subtype w) :=
  congr($(δ.subtype_comp_subspaceGaussianMap U M hUM) w)

end SubspaceGaussian

end Derivation

/-! ### Veronese Rational-Normal-Curve Surjectivity and Twisted-Cubic Wahl Syzygy -/

namespace Polynomial

section VeroneseCommRing

variable {k : Type*} [CommRing k]

/-- Monomial Wronskian identity in `k[X]`: for `1 ≤ i + j`,
`X^i * (X^j)' - X^j * (X^i)' = (j - i) • X^(i + j - 1)`. -/
theorem wronskian_X_pow_X_pow (i j : ℕ) (hij : 1 ≤ i + j) :
    (X : k[X]) ^ i * derivative ((X : k[X]) ^ j) -
        (X : k[X]) ^ j * derivative ((X : k[X]) ^ i) =
      ((j : ℤ) - (i : ℤ)) • (X : k[X]) ^ (i + j - 1) := by
  rcases i with _ | i <;> rcases j with _ | j
  · omega
  · simp only [pow_zero, one_mul, derivative_one, mul_zero, sub_zero, derivative_X_pow,
      zero_add, Nat.add_sub_cancel, zsmul_eq_mul, C_eq_natCast]
    push_cast
    ring
  · simp only [pow_zero, one_mul, derivative_one, mul_zero, zero_sub, derivative_X_pow,
      add_zero, Nat.add_sub_cancel, zsmul_eq_mul, C_eq_natCast]
    push_cast
    ring
  · simp only [derivative_X_pow, Nat.add_sub_cancel, C_eq_natCast, zsmul_eq_mul]
    have hexp1 : i + 1 + j = i + 1 + (j + 1) - 1 := by omega
    have hexp2 : j + 1 + i = i + 1 + (j + 1) - 1 := by omega
    calc
      (X : k[X]) ^ (i + 1) * (↑(j + 1) * X ^ j) -
          (X : k[X]) ^ (j + 1) * (↑(i + 1) * X ^ i)
        = (↑(j + 1) : k[X]) * (X ^ (i + 1) * X ^ j) -
            (↑(i + 1) : k[X]) * (X ^ (j + 1) * X ^ i) := by ring
      _ = (↑(j + 1) : k[X]) * X ^ (i + 1 + (j + 1) - 1) -
            (↑(i + 1) : k[X]) * X ^ (i + 1 + (j + 1) - 1) := by
            rw [← pow_add, ← pow_add, hexp1, hexp2]
      _ = ↑((↑(j + 1) : ℤ) - ↑(i + 1)) * (X : k[X]) ^ (i + 1 + (j + 1) - 1) := by
            push_cast; ring

/-- **Top-monomial Wronskian cancellation**: if `f, g ∈ k[X]_{< m + 2}` (representing sections of
`𝒪_{ℙ¹}(m + 1)`), then `f * g' - g * f' ∈ k[X]_{< 2m + 1}` because the degree-`(2m + 1)` terms
`(m + 1) a_{m+1} b_{m+1} X^{2m+1}` cancel identically. -/
theorem wronskian_mem_degreeLT (m : ℕ) {f g : k[X]}
    (hf : f ∈ degreeLT k (m + 2)) (hg : g ∈ degreeLT k (m + 2)) :
    f * derivative g - g * derivative f ∈ degreeLT k (2 * m + 1) := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]
  intro s hs
  rw [coeff_sub, coeff_mul, coeff_mul]
  have hf0 : ∀ a : ℕ, m + 2 ≤ a → f.coeff a = 0 :=
    (degree_lt_iff_coeff_zero f (m + 2)).mp (mem_degreeLT.mp hf)
  have hg0 : ∀ b : ℕ, m + 2 ≤ b → g.coeff b = 0 :=
    (degree_lt_iff_coeff_zero g (m + 2)).mp (mem_degreeLT.mp hg)
  have hterm (p q : k[X]) (hp : ∀ a, m + 2 ≤ a → p.coeff a = 0)
      (hq : ∀ b, m + 2 ≤ b → q.coeff b = 0) :
      ∑ x ∈ Finset.antidiagonal s, p.coeff x.1 * (derivative q).coeff x.2 =
        if s = 2 * m + 1 then p.coeff (m + 1) * (q.coeff (m + 1) * (m + 1)) else 0 := by
    split_ifs with hseq
    · subst hseq
      rw [Finset.sum_eq_single (m + 1, m)]
      · simp [coeff_derivative]
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        rw [coeff_derivative]
        by_cases hx1 : m + 2 ≤ x.1
        · simp [hp x.1 hx1]
        · have hx2 : m + 2 ≤ x.2 + 1 := by
            have hxne : x.1 ≠ m + 1 := fun h ↦ hne (Prod.ext h (by omega))
            omega
          simp [hq (x.2 + 1) hx2]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_antidiagonal.mpr (by omega))
    · refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx
      rw [coeff_derivative]
      by_cases hx1 : m + 2 ≤ x.1
      · simp [hp x.1 hx1]
      · have hx2 : m + 2 ≤ x.2 + 1 := by omega
        simp [hq (x.2 + 1) hx2]
  rw [hterm f g hf0 hg0, hterm g f hg0 hf0]
  split_ifs <;> ring

/-- Every monomial `X ^ i` with `i : Fin n` has degree strictly less than `n`. -/
theorem X_pow_mem_degreeLT {n : ℕ} (i : Fin n) : (X : k[X]) ^ (i : ℕ) ∈ degreeLT k n :=
  mem_degreeLT.mpr <| (degree_X_pow_le (i : ℕ)).trans_lt (Nat.cast_lt.mpr i.2)

variable (k) in
/-- The **degree-`(m + 1)` Veronese Gaussian map**
`γ^{Ver}_{m+1} : (⋀[k]^2 (degreeLT k (m + 2))) →ₗ[k] degreeLT k (2 * m + 1)` on `ℙ¹`, modeling
`⋀^2 H^0(ℙ¹, 𝒪(m + 1)) → H^0(ℙ¹, Ω^1_{ℙ¹} ⊗ 𝒪(2m + 2)) ≅ H^0(ℙ¹, 𝒪(2m))`. -/
@[expose]
noncomputable def veroneseGaussianMap (m : ℕ) :
    (⋀[k]^2 (degreeLT k (m + 2))) →ₗ[k] degreeLT k (2 * m + 1) :=
  (derivative' : Derivation k k[X] k[X]).subspaceGaussianMap
    (degreeLT k (m + 2)) (degreeLT k (2 * m + 1))
    (fun f hf g hg ↦ by
      simpa [Derivation.wronskianBilin_apply] using wronskian_mem_degreeLT m hf hg)

variable (k) in
/-- Definitional unfolding of `Polynomial.veroneseGaussianMap` as a subspace Gaussian map of
`Polynomial.derivative'`. -/
theorem veroneseGaussianMap_def (m : ℕ) :
    veroneseGaussianMap k m =
      (derivative' : Derivation k k[X] k[X]).subspaceGaussianMap
        (degreeLT k (m + 2)) (degreeLT k (2 * m + 1))
        (fun f hf g hg ↦ by
          simpa [Derivation.wronskianBilin_apply] using wronskian_mem_degreeLT m hf hg) :=
  rfl

/-- Coercion of `Polynomial.veroneseGaussianMap` evaluated on a decomposable `2`-wedge
`exteriorPower.ιMulti k 2 v`. -/
@[simp, grind =]
theorem coe_veroneseGaussianMap_ιMulti (m : ℕ) (v : Fin 2 → degreeLT k (m + 2)) :
    (veroneseGaussianMap k m (exteriorPower.ιMulti k 2 v) : k[X]) =
      (v 0 : k[X]) * derivative (v 1 : k[X]) - (v 1 : k[X]) * derivative (v 0 : k[X]) := by
  simp [veroneseGaussianMap]

/-- Monomial wedge formula for the Veronese Gaussian map: for `i, j : Fin (m + 2)` with
`1 ≤ i.1 + j.1`, `γ^{Ver}_{m+1}(X^i ∧ X^j) = (j - i) • X^(i + j - 1)`. -/
theorem coe_veroneseGaussianMap_monomial (m : ℕ) (i j : Fin (m + 2)) (hij : 1 ≤ i.1 + j.1) :
    (veroneseGaussianMap k m
        (exteriorPower.ιMulti k 2
          ![⟨(X : k[X]) ^ i.1, X_pow_mem_degreeLT i⟩,
            ⟨(X : k[X]) ^ j.1, X_pow_mem_degreeLT j⟩]) : k[X]) =
      ((j.1 : ℤ) - (i.1 : ℤ)) • (X : k[X]) ^ (i.1 + j.1 - 1) := by
  rw [coe_veroneseGaussianMap_ιMulti]
  exact wronskian_X_pow_X_pow i.1 j.1 hij

/-- Monomial wedge formula in the canonical basis `degreeLT.basis k (m + 2)`. -/
theorem coe_veroneseGaussianMap_basis (m : ℕ) (i j : Fin (m + 2)) (hij : 1 ≤ i.1 + j.1) :
    (veroneseGaussianMap k m
        (exteriorPower.ιMulti k 2 ![degreeLT.basis k (m + 2) i, degreeLT.basis k (m + 2) j]) :
        k[X]) =
      ((j.1 : ℤ) - (i.1 : ℤ)) • (X : k[X]) ^ (i.1 + j.1 - 1) := by
  simp only [coe_veroneseGaussianMap_ιMulti, Matrix.cons_val_zero, Matrix.cons_val_one,
    degreeLT.basis_val]
  exact wronskian_X_pow_X_pow i.1 j.1 hij

variable (k) in
/-- The explicit **twisted-cubic Wahl syzygy** `1 ∧ X^3 - 3 • (X ∧ X^2)` inside
`⋀[k]^2 (degreeLT k 4)` (corresponding to Veronese degree `d = m + 1 = 3` at `m = 2`). -/
@[expose]
noncomputable def twistedCubicWahlSyzygy :
    ⋀[k]^2 (degreeLT k 4) :=
  exteriorPower.ιMulti k 2 ![degreeLT.basis k 4 0, degreeLT.basis k 4 3] -
    (3 : k) • exteriorPower.ιMulti k 2 ![degreeLT.basis k 4 1, degreeLT.basis k 4 2]

variable (k) in
/-- Definitional unfolding of `Polynomial.twistedCubicWahlSyzygy`. -/
theorem twistedCubicWahlSyzygy_def :
    twistedCubicWahlSyzygy k =
      exteriorPower.ιMulti k 2 ![degreeLT.basis k 4 0, degreeLT.basis k 4 3] -
        (3 : k) • exteriorPower.ιMulti k 2 ![degreeLT.basis k 4 1, degreeLT.basis k 4 2] :=
  rfl

variable (k) in
/-- The twisted-cubic Wahl syzygy `1 ∧ X^3 - 3 • (X ∧ X^2)` lies in the kernel of
`veroneseGaussianMap k 2` over any commutative ring `k`. -/
@[simp, grind =]
theorem veroneseGaussianMap_twistedCubicWahlSyzygy :
    veroneseGaussianMap k 2 (twistedCubicWahlSyzygy k) = 0 := by
  apply Subtype.ext
  rw [twistedCubicWahlSyzygy_def, map_sub, map_smul, Submodule.coe_sub,
    Submodule.coe_smul_of_tower, Submodule.coe_zero]
  have h03 : (veroneseGaussianMap k 2
      (exteriorPower.ιMulti k 2 ![degreeLT.basis k 4 0, degreeLT.basis k 4 3]) : k[X]) =
      (3 : ℤ) • (X : k[X]) ^ 2 := by
    simpa using coe_veroneseGaussianMap_basis (k := k) 2 0 3 (by decide)
  have h12 : (veroneseGaussianMap k 2
      (exteriorPower.ιMulti k 2 ![degreeLT.basis k 4 1, degreeLT.basis k 4 2]) : k[X]) =
      (1 : ℤ) • (X : k[X]) ^ 2 := by
    simpa using coe_veroneseGaussianMap_basis (k := k) 2 1 2 (by decide)
  rw [h03, h12, one_zsmul, zsmul_eq_mul, Algebra.smul_def, map_ofNat]
  ring

variable (k) in
/-- Membership of `twistedCubicWahlSyzygy k` in `LinearMap.ker (veroneseGaussianMap k 2)`. -/
theorem mem_ker_twistedCubicWahlSyzygy :
    twistedCubicWahlSyzygy k ∈ LinearMap.ker (veroneseGaussianMap k 2) :=
  veroneseGaussianMap_twistedCubicWahlSyzygy k

variable (k) in
/-- Over any nontrivial commutative ring `k`, the twisted-cubic Wahl syzygy
`1 ∧ X^3 - 3 • (X ∧ X^2)` is nonzero in `⋀[k]^2 (degreeLT k 4)`. -/
theorem twistedCubicWahlSyzygy_ne_zero [Nontrivial k] :
    twistedCubicWahlSyzygy k ≠ 0 := by
  let b := degreeLT.basis k 4
  let ω : degreeLT k 4 →ₗ[k] degreeLT k 4 →ₗ[k] k :=
    LinearMap.mk₂ k (fun p q ↦ b.coord 0 p * b.coord 3 q - b.coord 3 p * b.coord 0 q)
      (fun p₁ p₂ q ↦ by simp only [map_add]; ring)
      (fun c p q ↦ by simp only [map_smul, smul_eq_mul]; ring)
      (fun p q₁ q₂ ↦ by simp only [map_add]; ring)
      (fun c p q ↦ by simp only [map_smul, smul_eq_mul]; ring)
  have hω : ω.IsAlt := fun p ↦ by simp [ω]; ring
  let Φ : (⋀[k]^2 (degreeLT k 4)) →ₗ[k] k :=
    exteriorPower.alternatingMapLinearEquiv hω.toAlternatingMap
  intro h0
  have hΦ : Φ (twistedCubicWahlSyzygy k) = 0 := by rw [h0, map_zero]
  have hval : Φ (twistedCubicWahlSyzygy k) = 1 := by
    simp [Φ, ω, b, twistedCubicWahlSyzygy, Module.Basis.coord_apply]
  rw [hval] at hΦ
  exact one_ne_zero hΦ

end VeroneseCommRing

section VeroneseCharZero

private theorem choose_add_two_two (m : ℕ) : (m + 2).choose 2 = 2 * m + 1 + m.choose 2 := by
  have h1 := Nat.choose_succ_succ (m + 1) 1
  have h2 := Nat.choose_succ_succ m 1
  rw [Nat.choose_one_right] at h1 h2
  change (m + 2).choose 2 = (m + 1) + (m + 1).choose 2 at h1
  change (m + 1).choose 2 = m + m.choose 2 at h2
  omega

/-- Over a field `k` of characteristic zero, the degree-`(m + 1)` Veronese Gaussian map
`veroneseGaussianMap k m` on `ℙ¹` is surjective for every `m : ℕ`. -/
theorem veroneseGaussianMap_surjective (k : Type*) [Field k] [CharZero k] (m : ℕ) :
    Function.Surjective (veroneseGaussianMap k m) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (degreeLT.basis k (2 * m + 1)).span_eq,
    Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  let b := degreeLT.basis k (m + 2)
  by_cases hs : s.1 ≤ m
  · let i : Fin (m + 2) := ⟨0, by omega⟩
    let j : Fin (m + 2) := ⟨s.1 + 1, by omega⟩
    have hc : ((s.1 + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨((s.1 + 1 : ℕ) : k)⁻¹ • exteriorPower.ιMulti k 2 ![b i, b j], ?_⟩
    rw [map_smul]
    apply Subtype.ext
    rw [Submodule.coe_smul_of_tower, degreeLT.basis_val,
      coe_veroneseGaussianMap_basis m i j (by dsimp [i, j]; omega)]
    have hexp : (i : ℕ) + (j : ℕ) - 1 = s.1 := by dsimp [i, j]; omega
    have hcoef : ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = ((s.1 + 1 : ℕ) : ℤ) := by
      dsimp [i, j]; omega
    rw [hexp, hcoef, zsmul_eq_mul, Int.cast_natCast, smul_eq_C_mul, ← C_eq_natCast,
      ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
  · let i : Fin (m + 2) := ⟨s.1 - m, by omega⟩
    let j : Fin (m + 2) := ⟨m + 1, by omega⟩
    have hc : ((2 * m + 1 - s.1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨((2 * m + 1 - s.1 : ℕ) : k)⁻¹ • exteriorPower.ιMulti k 2 ![b i, b j], ?_⟩
    rw [map_smul]
    apply Subtype.ext
    rw [Submodule.coe_smul_of_tower, degreeLT.basis_val,
      coe_veroneseGaussianMap_basis m i j (by dsimp [i, j]; omega)]
    have hexp : (i : ℕ) + (j : ℕ) - 1 = s.1 := by dsimp [i, j]; omega
    have hcoef : ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = ((2 * m + 1 - s.1 : ℕ) : ℤ) := by
      dsimp [i, j]; omega
    rw [hexp, hcoef, zsmul_eq_mul, Int.cast_natCast, smul_eq_C_mul, ← C_eq_natCast,
      ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]

/-- Over a field `k` of characteristic zero, the kernel of `veroneseGaussianMap k m` has dimension
`m.choose 2`. -/
theorem finrank_ker_veroneseGaussianMap (k : Type*) [Field k] [CharZero k] (m : ℕ) :
    Module.finrank k (LinearMap.ker (veroneseGaussianMap k m)) = m.choose 2 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (veroneseGaussianMap k m)
  have hrange : LinearMap.range (veroneseGaussianMap k m) = ⊤ :=
    LinearMap.range_eq_top.mpr (veroneseGaussianMap_surjective k m)
  have hdom : Module.finrank k (⋀[k]^2 (degreeLT k (m + 2))) = (m + 2).choose 2 := by
    rw [exteriorPower.finrank_eq, Module.finrank_eq_card_basis (degreeLT.basis k (m + 2)),
      Fintype.card_fin]
  have hcod : Module.finrank k (degreeLT k (2 * m + 1)) = 2 * m + 1 := by
    rw [Module.finrank_eq_card_basis (degreeLT.basis k (2 * m + 1)), Fintype.card_fin]
  rw [hrange, finrank_top, hcod, hdom, choose_add_two_two] at hrn
  omega

/-- At `m = 0` (degree `d = 1`, `𝒪_{ℙ¹}(1)`), `veroneseGaussianMap k 0` is a linear bijection. -/
theorem veroneseGaussianMap_bijective_zero (k : Type*) [Field k] [CharZero k] :
    Function.Bijective (veroneseGaussianMap k 0) := by
  refine ⟨?_, veroneseGaussianMap_surjective k 0⟩
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  simp [finrank_ker_veroneseGaussianMap]

/-- At `m = 1` (degree `d = 2`, plane conic `𝒪_{ℙ¹}(2)`), `veroneseGaussianMap k 1` is a linear
bijection. -/
theorem veroneseGaussianMap_bijective_one (k : Type*) [Field k] [CharZero k] :
    Function.Bijective (veroneseGaussianMap k 1) := by
  refine ⟨?_, veroneseGaussianMap_surjective k 1⟩
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  simp [finrank_ker_veroneseGaussianMap]

/-- At `m = 2` (degree `d = 3`, the twisted cubic), `ker (veroneseGaussianMap k 2)` is spanned over
any characteristic-zero field `k` by `twistedCubicWahlSyzygy k`. -/
theorem ker_veroneseGaussianMap_two_eq_span (k : Type*) [Field k] [CharZero k] :
    LinearMap.ker (veroneseGaussianMap k 2) =
      Submodule.span k {twistedCubicWahlSyzygy k} := by
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rw [Submodule.span_singleton_le_iff_mem]
    exact mem_ker_twistedCubicWahlSyzygy k
  · rw [finrank_ker_veroneseGaussianMap, finrank_span_singleton (twistedCubicWahlSyzygy_ne_zero k)]
    decide

end VeroneseCharZero

/-! ### Split Eigenspace Model for Hyperelliptic Canonical Corank -/

section HyperellipticCanonical

/-- Split eigenspace algebraic model for the hyperelliptic canonical Gaussian map in genus
`g = m + 2 ≥ 2`, embedding `veroneseGaussianMap k m` into the second factor of
`degreeLT k (3 * m + 4) × degreeLT k (2 * m + 1)`. This models the
`ℤ/2ℤ`-eigenspace decomposition `H^0(ω_C^{⊗ 3})⁻ × H^0(ω_C^{⊗ 3})⁺` by taking the vanishing on
the `-1`-eigenspace as input rather than constructing a hyperelliptic curve or involution. -/
@[expose]
noncomputable def hyperellipticCanonicalGaussianMap (k : Type*) [CommRing k] (m : ℕ) :
    (⋀[k]^2 (degreeLT k (m + 2))) →ₗ[k]
      degreeLT k (3 * m + 4) × degreeLT k (2 * m + 1) :=
  (LinearMap.inr k (degreeLT k (3 * m + 4)) (degreeLT k (2 * m + 1))).comp
    (veroneseGaussianMap k m)

/-- Definitional unfolding of `Polynomial.hyperellipticCanonicalGaussianMap` as the composite of
`LinearMap.inr` with `Polynomial.veroneseGaussianMap`. -/
theorem hyperellipticCanonicalGaussianMap_def (k : Type*) [CommRing k] (m : ℕ) :
    hyperellipticCanonicalGaussianMap k m =
      (LinearMap.inr k (degreeLT k (3 * m + 4)) (degreeLT k (2 * m + 1))).comp
        (veroneseGaussianMap k m) :=
  rfl

/-- Pointwise formula for `Polynomial.hyperellipticCanonicalGaussianMap`: it sends `w` to
`(0, veroneseGaussianMap k m w)`. -/
@[simp, grind =]
theorem hyperellipticCanonicalGaussianMap_apply {k : Type*} [CommRing k] (m : ℕ)
    (w : ⋀[k]^2 (degreeLT k (m + 2))) :
    hyperellipticCanonicalGaussianMap k m w = (0, veroneseGaussianMap k m w) :=
  rfl

/-- Over any commutative ring `k`, `hyperellipticCanonicalGaussianMap k m` has the same kernel as
`veroneseGaussianMap k m`. -/
@[simp, grind =]
theorem ker_hyperellipticCanonicalGaussianMap (k : Type*) [CommRing k] (m : ℕ) :
    LinearMap.ker (hyperellipticCanonicalGaussianMap k m) =
      LinearMap.ker (veroneseGaussianMap k m) := by
  ext w
  simp [hyperellipticCanonicalGaussianMap]

/-- Over a field `k` of characteristic zero, the image of `hyperellipticCanonicalGaussianMap k m`
for genus `g = m + 2` has dimension `2 * m + 1 = 2 * g - 3`. -/
theorem finrank_range_hyperellipticCanonicalGaussianMap (k : Type*) [Field k] [CharZero k]
    (m : ℕ) :
    Module.finrank k (LinearMap.range (hyperellipticCanonicalGaussianMap k m)) = 2 * m + 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (hyperellipticCanonicalGaussianMap k m)
  have hdom : Module.finrank k (⋀[k]^2 (degreeLT k (m + 2))) = (m + 2).choose 2 := by
    rw [exteriorPower.finrank_eq, Module.finrank_eq_card_basis (degreeLT.basis k (m + 2)),
      Fintype.card_fin]
  rw [ker_hyperellipticCanonicalGaussianMap, finrank_ker_veroneseGaussianMap, hdom,
    choose_add_two_two] at hrn
  omega

/-- Over a field `k` of characteristic zero, the kernel of `hyperellipticCanonicalGaussianMap k m`
for genus `g = m + 2` has dimension `m.choose 2 = (g - 2).choose 2`. -/
theorem finrank_ker_hyperellipticCanonicalGaussianMap (k : Type*) [Field k] [CharZero k]
    (m : ℕ) :
    Module.finrank k (LinearMap.ker (hyperellipticCanonicalGaussianMap k m)) = m.choose 2 := by
  rw [ker_hyperellipticCanonicalGaussianMap, finrank_ker_veroneseGaussianMap]

/-- Over any field `k`, the split target space `degreeLT k (3 * m + 4) × degreeLT k (2 * m + 1)`
(modeling `H^0(ω_C^{⊗ 3})` for genus `g = m + 2`) has dimension `5 * (m + 2) - 5 = 5 * m + 5`. -/
theorem finrank_codomain_hyperellipticCanonicalGaussianMap (k : Type*) [Field k] (m : ℕ) :
    Module.finrank k (degreeLT k (3 * m + 4) × degreeLT k (2 * m + 1)) = 5 * (m + 2) - 5 := by
  rw [Module.finrank_prod,
    Module.finrank_eq_card_basis (degreeLT.basis k (3 * m + 4)),
    Module.finrank_eq_card_basis (degreeLT.basis k (2 * m + 1)),
    Fintype.card_fin, Fintype.card_fin]
  omega

/-- Over a field `k` of characteristic zero, the cokernel of the split eigenspace model
`hyperellipticCanonicalGaussianMap k m` has dimension `3 * (m + 2) - 2 = 3 * m + 4`
(matching Wahl's `3g - 2` corank formula for hyperelliptic curves of genus `g = m + 2 ≥ 2`). -/
theorem finrank_coker_hyperellipticCanonicalGaussianMap (k : Type*) [Field k] [CharZero k]
    (m : ℕ) :
    Module.finrank k
        ((degreeLT k (3 * m + 4) × degreeLT k (2 * m + 1)) ⧸
          LinearMap.range (hyperellipticCanonicalGaussianMap k m)) =
      3 * (m + 2) - 2 := by
  have hquot := Submodule.finrank_quotient_add_finrank
    (LinearMap.range (hyperellipticCanonicalGaussianMap k m))
  rw [finrank_range_hyperellipticCanonicalGaussianMap,
    finrank_codomain_hyperellipticCanonicalGaussianMap] at hquot
  omega

/-- Over any nontrivial commutative ring `k`, the split eigenspace model
`hyperellipticCanonicalGaussianMap k m` is never surjective for any `m : ℕ` (including `m ≥ 10`,
where the domain dimension `(m + 2).choose 2` exceeds the target dimension `5 * (m + 2) - 5`). -/
theorem not_surjective_hyperellipticCanonicalGaussianMap (k : Type*) [CommRing k] [Nontrivial k]
    (m : ℕ) :
    ¬ Function.Surjective (hyperellipticCanonicalGaussianMap k m) := by
  intro hsurj
  obtain ⟨w, hw⟩ := hsurj (degreeLT.basis k (3 * m + 4) ⟨0, by omega⟩, 0)
  have hfst := congr_arg Prod.fst hw
  simp only [hyperellipticCanonicalGaussianMap_apply] at hfst
  have hval := congr_arg Subtype.val hfst
  simp only [Submodule.coe_zero, degreeLT.basis_val, pow_zero] at hval
  exact zero_ne_one hval

private theorem choose_two_gt_five_mul_add_five {m : ℕ} (hm : 10 ≤ m) :
    5 * (m + 2) - 5 < (m + 2).choose 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => decide
  | succ d ih =>
    have hstep := Nat.choose_succ_succ (10 + d + 2) 1
    rw [Nat.choose_one_right] at hstep
    change (10 + (d + 1) + 2).choose 2 = (10 + d + 2) + (10 + d + 2).choose 2 at hstep
    omega

/-- For `m ≥ 10` (hyperelliptic genus `g = m + 2 ≥ 12`), the exterior-square domain dimension of
`hyperellipticCanonicalGaussianMap k m` strictly exceeds its target dimension `5 * (m + 2) - 5`,
yet the map still fails to be surjective by `not_surjective_hyperellipticCanonicalGaussianMap`. -/
theorem finrank_codomain_lt_domain_hyperellipticCanonicalGaussianMap (k : Type*) [Field k]
    {m : ℕ} (hm : 10 ≤ m) :
    Module.finrank k (degreeLT k (3 * m + 4) × degreeLT k (2 * m + 1)) <
      Module.finrank k (⋀[k]^2 (degreeLT k (m + 2))) := by
  rw [finrank_codomain_hyperellipticCanonicalGaussianMap, exteriorPower.finrank_eq,
    Module.finrank_eq_card_basis (degreeLT.basis k (m + 2)), Fintype.card_fin]
  exact choose_two_gt_five_mul_add_five hm

end HyperellipticCanonical

end Polynomial
