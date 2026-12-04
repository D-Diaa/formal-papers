/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuadraticAlgebra.Frobenius
public import Mathlib.Algebra.QuadraticAlgebra.BaseChange
public import TauCeti.Algebra.QuadraticAlgebra.Split

import TauCeti.Algebra.QuadraticAlgebra.Star

/-!
# Tensor Products, Étale Self-Splitting, Kummer Composition, and Arf–Baer Composition

This module develops the tensor-product theory of quadratic algebras `QuadraticAlgebra R a b`
over an arbitrary commutative ring `R`, without inverting `2` unless mathematically necessary.
All results are proved unconditionally under standard Lean axioms.

1. **Étale self-splitting**: `PaperLib.QuadraticAlgebra.tensorSelfToProd a b : A ⊗[R] A →ₐ[A] A × A`
   (`x ⊗ₜ[R] y ↦ (x * y, x * star y)`) factors unconditionally as
   `PaperLib.QuadraticAlgebra.evalRootsAlgHom a b` composed with `QuadraticAlgebra.baseChangeEquiv`,
   is injective iff `discr a b` is regular, and is bijective (equivalently surjective) iff
   `discr a b` is a unit, upgrading to `PaperLib.QuadraticAlgebra.tensorSelfAlgEquivProd` with an
   explicit inverse sending `(1, 0)` to `QuadraticAlgebra.separabilityIdempotent hΔ` and agreeing
   with `QuadraticAlgebra.baseChangeEquiv` composed with `QuadraticAlgebra.algEquivProdOfRoots` at
   `ω` and `star ω`.
2. **Diagonal involution and Kummer composition**: `PaperLib.QuadraticAlgebra.tensorStarEquiv`
   (`starAlgEquiv ⊗ starAlgEquiv`) cuts out `PaperLib.QuadraticAlgebra.tensorStarFixedSubalgebra`.
   At `b₁ = b₂ = 0`, `PaperLib.QuadraticAlgebra.kummerCompHom d₁ d₂` (`ω ↦ ω ⊗ₜ[R] ω`) embeds
   `QuadraticAlgebra R (d₁ * d₂) 0` into the fixed subalgebra unconditionally, yielding
   `PaperLib.QuadraticAlgebra.kummerCompAlgEquiv` whenever `IsRegular (2 : R)` (shown sharp over
   `ZMod 2`).
3. **Characteristic-free Baer and normalized Arf–Baer composition**: for arbitrary `(a₁, b₁)` and
   `(a₂, b₂)`, `PaperLib.QuadraticAlgebra.baerGen` satisfies the Kummer-form identity
   `PaperLib.QuadraticAlgebra.two_smul_baerGen_sub_baerParamB`, is fixed by
   `PaperLib.QuadraticAlgebra.tensorStarEquiv`, and induces
   `PaperLib.QuadraticAlgebra.baerCompHom` from `(baerParamA, baerParamB)` of multiplicative
   discriminant `discr a₁ b₁ * discr a₂ b₂`. At `b₁ = b₂ = 1`, `baerParamA` reduces to
   `PaperLib.QuadraticAlgebra.arfAdd a₁ a₂ = a₁ + a₂ + 4 * a₁ * a₂` (ordinary addition in
   characteristic `2`), yielding an unconditional isomorphism
   `PaperLib.QuadraticAlgebra.baerCompOneAlgEquiv a₁ a₂` over every commutative ring `R` and the
   order-two self-splitting `PaperLib.QuadraticAlgebra.algEquivProdOfArfAddSelf a hΔ` whenever
   `IsUnit (discr a 1)`.

## Main definitions

* `PaperLib.QuadraticAlgebra.tensorSelfToProd`, `PaperLib.QuadraticAlgebra.tensorSelfAlgEquivProd`,
  `PaperLib.QuadraticAlgebra.evalRootsAlgHom`: self-tensor Galois homomorphism, étale splitting
  isomorphism, and base-change root-evaluation map.
* `PaperLib.QuadraticAlgebra.tensorStarEquiv`,
  `PaperLib.QuadraticAlgebra.tensorStarFixedSubalgebra`: diagonal conjugation involution and its
  invariant subalgebra.
* `PaperLib.QuadraticAlgebra.kummerCompHom`, `PaperLib.QuadraticAlgebra.kummerCompAlgEquiv`:
  Kummer composition homomorphism and fixed-subalgebra isomorphism when `2` is regular.
* `PaperLib.QuadraticAlgebra.baerParamA`, `PaperLib.QuadraticAlgebra.baerParamB`,
  `PaperLib.QuadraticAlgebra.arfAdd`, `PaperLib.QuadraticAlgebra.baerGen`,
  `PaperLib.QuadraticAlgebra.baerCompHom`, `PaperLib.QuadraticAlgebra.baerCompOneAlgEquiv`,
  `PaperLib.QuadraticAlgebra.algEquivProdOfArfAddSelf`: characteristic-free Baer parameters,
  normalized Arf–Baer addition, Baer generator, fixed-subalgebra isomorphism, and order-two
  self-splitting.

## Main results

* `PaperLib.QuadraticAlgebra.isUnit_omega_sub_star_omega_iff`,
  `PaperLib.QuadraticAlgebra.isRegular_omega_sub_star_omega_iff`,
  `PaperLib.QuadraticAlgebra.tensorSelfToProd_injective_iff`,
  `PaperLib.QuadraticAlgebra.tensorSelfToProd_surjective_iff`,
  `PaperLib.QuadraticAlgebra.tensorSelfToProd_bijective_iff`,
  `PaperLib.QuadraticAlgebra.tensorSelfToProd_separabilityIdempotent`,
  `PaperLib.QuadraticAlgebra.tensorSelfAlgEquivProd_symm_one_zero`,
  `PaperLib.QuadraticAlgebra.tensorSelfToProd_eq_evalRootsAlgHom_comp_baseChange`,
  `PaperLib.QuadraticAlgebra.tensorSelfAlgEquivProd_eq_baseChange_trans_roots`:
  regularity, étale self-splitting criteria, separability idempotent image, and base-change
  factorizations.
* `PaperLib.QuadraticAlgebra.kummerCompHom_injective`,
  `PaperLib.QuadraticAlgebra.kummerCompHom_mem_fixed`,
  `PaperLib.QuadraticAlgebra.range_kummerCompHom_eq_fixed`: Kummer embedding and range
  characterization.
* `PaperLib.QuadraticAlgebra.discr_baerParam`, `PaperLib.QuadraticAlgebra.discr_arfAdd`,
  `PaperLib.QuadraticAlgebra.arfAdd_comm`, `PaperLib.QuadraticAlgebra.arfAdd_assoc`,
  `PaperLib.QuadraticAlgebra.arfAdd_zero`, `PaperLib.QuadraticAlgebra.zero_arfAdd`,
  `PaperLib.QuadraticAlgebra.arfAdd_eq_add_of_char_two`,
  `PaperLib.QuadraticAlgebra.baerGen_mul_baerGen`,
  `PaperLib.QuadraticAlgebra.tensorStarEquiv_baerGen`,
  `PaperLib.QuadraticAlgebra.two_smul_baerGen_sub_baerParamB`,
  `PaperLib.QuadraticAlgebra.baerCompHom_mem_fixed`,
  `PaperLib.QuadraticAlgebra.baerCompHom_injective_iff`,
  `PaperLib.QuadraticAlgebra.baerCompOneHom_injective`,
  `PaperLib.QuadraticAlgebra.range_baerCompOneHom_eq_fixed`,
  `PaperLib.QuadraticAlgebra.tensorSelfToProd_baerGen_one`,
  `PaperLib.QuadraticAlgebra.tensorSelfToProd_coe_baerCompOneAlgEquiv`:
  discriminant multiplicativity, Arf monoid laws, Kummer relation, injectivity criterion,
  unconditional fixed-subalgebra coverage at `b₁ = b₂ = 1`, and self-splitting compatibility.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. III,
  Section 2, ISBN 3-540-64243-9, Zbl 0904.00001.
* [R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic
  Forms*][elman-karpenko-merkurjev-2008] (2008), AMS Colloquium Publications 56, Ch. II–III,
  doi:10.1090/coll/056, ISBN 978-0-8218-4329-1, MR2427530.

## Tags

quadratic algebra, tensor product, étale algebra, separability idempotent, Kummer composition,
Baer composition, Arf addition
-/

public section

namespace PaperLib.QuadraticAlgebra

open _root_.QuadraticAlgebra
open TensorProduct

section Coordinates

variable {R : Type*} [CommRing R]

private def tensorCoordMap (a₁ b₁ a₂ b₂ : R) :
    QuadraticAlgebra R a₁ b₁ ⊗[R] QuadraticAlgebra R a₂ b₂ →ₗ[R] (R × R) × (R × R) :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun x y ↦ ((x.re * y.re, x.im * y.re), (x.re * y.im, x.im * y.im)))
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)

private theorem tensorCoordMap_tmul (a₁ b₁ a₂ b₂ : R)
    (x : QuadraticAlgebra R a₁ b₁) (y : QuadraticAlgebra R a₂ b₂) :
    tensorCoordMap a₁ b₁ a₂ b₂ (x ⊗ₜ[R] y) =
      ((x.re * y.re, x.im * y.re), (x.re * y.im, x.im * y.im)) :=
  rfl

private def tensorCoordEquiv (a₁ b₁ a₂ b₂ : R) :
    QuadraticAlgebra R a₁ b₁ ⊗[R] QuadraticAlgebra R a₂ b₂ ≃ₗ[R] (R × R) × (R × R) where
  toLinearMap := tensorCoordMap a₁ b₁ a₂ b₂
  invFun c :=
    c.1.1 • (1 ⊗ₜ[R] 1) + c.1.2 • (ω ⊗ₜ[R] 1) +
      c.2.1 • (1 ⊗ₜ[R] ω) + c.2.2 • (ω ⊗ₜ[R] ω)
  left_inv z := by
    change (tensorCoordMap a₁ b₁ a₂ b₂ z).1.1 • (1 ⊗ₜ[R] 1) +
        (tensorCoordMap a₁ b₁ a₂ b₂ z).1.2 • (ω ⊗ₜ[R] 1) +
        (tensorCoordMap a₁ b₁ a₂ b₂ z).2.1 • (1 ⊗ₜ[R] ω) +
        (tensorCoordMap a₁ b₁ a₂ b₂ z).2.2 • (ω ⊗ₜ[R] ω) = z
    induction z with
    | tmul x y =>
      rw [tensorCoordMap_tmul]
      conv_rhs => rw [← re_smul_add_im_smul x, ← re_smul_add_im_smul y]
      simp only [add_tmul, tmul_add, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      module
    | add z₁ z₂ h₁ h₂ =>
      simp only [map_add, Prod.fst_add, Prod.snd_add, add_smul]
      conv_rhs => rw [← h₁, ← h₂]
      abel
  right_inv c := by
    rcases c with ⟨⟨c₀₀, c₁₀⟩, ⟨c₀₁, c₁₁⟩⟩
    change tensorCoordMap a₁ b₁ a₂ b₂ _ = _
    simp only [map_add, map_smul, tensorCoordMap_tmul]
    ext <;> simp

private theorem tensorCoordEquiv_tmul (a₁ b₁ a₂ b₂ : R)
    (x : QuadraticAlgebra R a₁ b₁) (y : QuadraticAlgebra R a₂ b₂) :
    tensorCoordEquiv a₁ b₁ a₂ b₂ (x ⊗ₜ[R] y) =
      ((x.re * y.re, x.im * y.re), (x.re * y.im, x.im * y.im)) :=
  rfl

private theorem tensorCoordEquiv_one (a₁ b₁ a₂ b₂ : R) :
    tensorCoordEquiv a₁ b₁ a₂ b₂ 1 = ((1, 0), (0, 0)) := by
  change tensorCoordEquiv a₁ b₁ a₂ b₂ (1 ⊗ₜ[R] 1) = _
  simp [tensorCoordEquiv_tmul]

end Coordinates

/-! ### Self-tensor product and étale splitting -/

section SelfSplitting

variable {R : Type*} [CommRing R]

/-- The different `ω - star ω` is a unit in `QuadraticAlgebra R a b` if and only if the
discriminant `discr a b` is a unit in `R`. -/
theorem isUnit_omega_sub_star_omega_iff (a b : R) :
    IsUnit (ω - star ω : QuadraticAlgebra R a b) ↔ IsUnit (discr a b) := by
  rw [← different_def, isUnit_different_iff]

/-- The different `ω - star ω` is regular in `QuadraticAlgebra R a b` if and only if the
discriminant `discr a b` is regular in `R`. -/
theorem isRegular_omega_sub_star_omega_iff (a b : R) :
    IsRegular (ω - star ω : QuadraticAlgebra R a b) ↔ IsRegular (discr a b) := by
  rw [← different_def, isRegular_different_iff]

private theorem selfTensor_decomp {a b : R}
    (z : QuadraticAlgebra R a b ⊗[R] QuadraticAlgebra R a b) :
    ∃ u v : QuadraticAlgebra R a b, z = u ⊗ₜ[R] 1 + v ⊗ₜ[R] ω := by
  induction z with
  | tmul x y =>
    refine ⟨x * algebraMap R _ y.re, x * algebraMap R _ y.im, ?_⟩
    conv_lhs => rw [← re_smul_add_im_smul y]
    rw [tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
      Algebra.smul_def, Algebra.smul_def, mul_comm (algebraMap R _ y.re),
      mul_comm (algebraMap R _ y.im)]
  | add z₁ z₂ h₁ h₂ =>
    rcases h₁ with ⟨u₁, v₁, rfl⟩
    rcases h₂ with ⟨u₂, v₂, rfl⟩
    exact ⟨u₁ + u₂, v₁ + v₂, by simp only [add_tmul]; abel⟩

private theorem inv_omega_sub_star_omega_mul {a b : R} (hΔ : IsUnit (discr a b)) :
    (((hΔ.unit⁻¹ : Rˣ) : R) • (ω - star ω : QuadraticAlgebra R a b)) * (ω - star ω) = 1 := by
  simpa [different_def] using (differentUnit hΔ).inv_mul

/-- Canonical `QuadraticAlgebra R a b`-algebra homomorphism
`A ⊗[R] A →ₐ[A] A × A` sending `x ⊗ₜ[R] y` to `(x * y, x * star y)`. -/
def tensorSelfToProd (a b : R) :
    QuadraticAlgebra R a b ⊗[R] QuadraticAlgebra R a b →ₐ[QuadraticAlgebra R a b]
      QuadraticAlgebra R a b × QuadraticAlgebra R a b :=
  Algebra.TensorProduct.lift
    (Algebra.ofId (QuadraticAlgebra R a b) (QuadraticAlgebra R a b × QuadraticAlgebra R a b))
    ((AlgHom.id R (QuadraticAlgebra R a b)).prod starAlgEquiv.toAlgHom)
    (fun _ _ ↦ Commute.all _ _)

/-- Explicit universal-property definition of `PaperLib.QuadraticAlgebra.tensorSelfToProd`. -/
theorem tensorSelfToProd_def (a b : R) :
    tensorSelfToProd a b =
      Algebra.TensorProduct.lift
        (Algebra.ofId (QuadraticAlgebra R a b) (QuadraticAlgebra R a b × QuadraticAlgebra R a b))
        ((AlgHom.id R (QuadraticAlgebra R a b)).prod starAlgEquiv.toAlgHom)
        (fun _ _ ↦ Commute.all _ _) := by rfl

/-- Evaluation of `PaperLib.QuadraticAlgebra.tensorSelfToProd` on a pure tensor `x ⊗ₜ[R] y`. -/
@[simp, grind =]
theorem tensorSelfToProd_tmul (a b : R) (x y : QuadraticAlgebra R a b) :
    tensorSelfToProd a b (x ⊗ₜ[R] y) = (x * y, x * star y) := by rfl

private theorem tensorSelfToProd_invAux {a b : R} (hΔ : IsUnit (discr a b))
    (p : QuadraticAlgebra R a b × QuadraticAlgebra R a b) :
    tensorSelfToProd a b
        ((((hΔ.unit⁻¹ : Rˣ) : R) • (ω - star ω : QuadraticAlgebra R a b)) •
          ((p.2 * ω - p.1 * star ω) ⊗ₜ[R] (1 : QuadraticAlgebra R a b) +
            (p.1 - p.2) ⊗ₜ[R] ω)) = p := by
  have hmul := inv_omega_sub_star_omega_mul hΔ
  rw [map_smul, map_add, tensorSelfToProd_tmul, tensorSelfToProd_tmul]
  simp only [star_one, mul_one, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
  apply Prod.ext
  · linear_combination p.1 * hmul
  · linear_combination p.2 * hmul

/-- `PaperLib.QuadraticAlgebra.tensorSelfToProd a b` is injective if and only if `discr a b` is
regular. -/
theorem tensorSelfToProd_injective_iff (a b : R) :
    Function.Injective (tensorSelfToProd a b) ↔ IsRegular (discr a b) := by
  rw [← isRegular_omega_sub_star_omega_iff a b, injective_iff_map_eq_zero]
  constructor
  · intro hinj
    have hmul : ∀ v : QuadraticAlgebra R a b, v * (ω - star ω) = 0 → v = 0 := by
      intro v hv
      have hzero : tensorSelfToProd a b ((-(v * ω)) ⊗ₜ[R] 1 + v ⊗ₜ[R] ω) = 0 := by
        simp only [map_add, tensorSelfToProd_tmul, star_one, mul_one]
        apply Prod.ext
        · simp
        · change -(v * ω) + v * star ω = 0; linear_combination -hv
      have hbc := congrArg (baseChangeEquiv (QuadraticAlgebra R a b) a b) (hinj _ hzero)
      simp only [map_add, map_zero, baseChangeEquiv_tmul, map_one, mapRingHom_omega] at hbc
      simpa using congrArg _root_.QuadraticAlgebra.im hbc
    refine ⟨fun x y hxy ↦ sub_eq_zero.mp (hmul (x - y) (by linear_combination hxy)),
      fun x y hxy ↦ sub_eq_zero.mp (hmul (x - y) (by linear_combination hxy))⟩
  · intro hreg z hz
    rcases selfTensor_decomp z with ⟨u, v, rfl⟩
    simp only [map_add, tensorSelfToProd_tmul, star_one, mul_one, Prod.mk_add_mk,
      Prod.mk_eq_zero] at hz
    have hv : v = 0 := hreg.right (by
      change v * (ω - star ω) = 0 * (ω - star ω); linear_combination hz.1 - hz.2)
    have hu : u = 0 := by simpa [hv] using hz.1
    simp [hu, hv]

/-- `PaperLib.QuadraticAlgebra.tensorSelfToProd a b` is surjective if and only if `discr a b` is a
unit. -/
theorem tensorSelfToProd_surjective_iff (a b : R) :
    Function.Surjective (tensorSelfToProd a b) ↔ IsUnit (discr a b) := by
  constructor
  · intro hsurj
    rcases hsurj (1, 0) with ⟨z, hz⟩
    rcases selfTensor_decomp z with ⟨u, v, rfl⟩
    simp only [map_add, tensorSelfToProd_tmul, star_one, mul_one, Prod.mk_add_mk,
      Prod.mk.injEq] at hz
    have hunit : IsUnit (ω - star ω : QuadraticAlgebra R a b) :=
      ⟨⟨ω - star ω, v, by linear_combination hz.1 - hz.2, by linear_combination hz.1 - hz.2⟩, rfl⟩
    exact (isUnit_omega_sub_star_omega_iff a b).mp hunit
  · exact fun hΔ p ↦ ⟨_, tensorSelfToProd_invAux hΔ p⟩

/-- **Étale self-splitting criterion**: `PaperLib.QuadraticAlgebra.tensorSelfToProd a b` is
bijective if and only if `discr a b` is a unit in `R`. -/
theorem tensorSelfToProd_bijective_iff (a b : R) :
    Function.Bijective (tensorSelfToProd a b) ↔ IsUnit (discr a b) :=
  ⟨fun hbij ↦ (tensorSelfToProd_surjective_iff a b).mp hbij.surjective,
    fun hΔ ↦ ⟨(tensorSelfToProd_injective_iff a b).mpr hΔ.isRegular,
      (tensorSelfToProd_surjective_iff a b).mpr hΔ⟩⟩

/-- When `discr a b` is a unit in `R`, `QuadraticAlgebra R a b ⊗[R] QuadraticAlgebra R a b` splits
as `QuadraticAlgebra R a b × QuadraticAlgebra R a b` via `x ⊗ₜ[R] y ↦ (x * y, x * star y)`, with
explicit inverse using `(ω - star ω)⁻¹ = (discr a b)⁻¹ • (ω - star ω)`. -/
noncomputable def tensorSelfAlgEquivProd (a b : R) (hΔ : IsUnit (discr a b)) :
    QuadraticAlgebra R a b ⊗[R] QuadraticAlgebra R a b ≃ₐ[QuadraticAlgebra R a b]
      QuadraticAlgebra R a b × QuadraticAlgebra R a b where
  __ := tensorSelfToProd a b
  invFun p :=
    (((hΔ.unit⁻¹ : Rˣ) : R) • (ω - star ω : QuadraticAlgebra R a b)) •
      ((p.2 * ω - p.1 * star ω) ⊗ₜ[R] (1 : QuadraticAlgebra R a b) + (p.1 - p.2) ⊗ₜ[R] ω)
  left_inv z :=
    (tensorSelfToProd_injective_iff a b).mpr hΔ.isRegular
      (tensorSelfToProd_invAux hΔ (tensorSelfToProd a b z))
  right_inv p := tensorSelfToProd_invAux hΔ p

/-- Pointwise definition of `PaperLib.QuadraticAlgebra.tensorSelfAlgEquivProd`. -/
theorem tensorSelfAlgEquivProd_def (a b : R) (hΔ : IsUnit (discr a b))
    (z : QuadraticAlgebra R a b ⊗[R] QuadraticAlgebra R a b) :
    tensorSelfAlgEquivProd a b hΔ z = tensorSelfToProd a b z := by rfl

/-- The underlying algebra homomorphism of `PaperLib.QuadraticAlgebra.tensorSelfAlgEquivProd` is
`PaperLib.QuadraticAlgebra.tensorSelfToProd`. -/
@[simp]
theorem tensorSelfAlgEquivProd_toAlgHom (a b : R) (hΔ : IsUnit (discr a b)) :
    (tensorSelfAlgEquivProd a b hΔ).toAlgHom = tensorSelfToProd a b := by rfl

/-- Evaluation of `PaperLib.QuadraticAlgebra.tensorSelfAlgEquivProd` on a pure tensor
`x ⊗ₜ[R] y`. -/
@[simp, grind =]
theorem tensorSelfAlgEquivProd_tmul (a b : R) (hΔ : IsUnit (discr a b))
    (x y : QuadraticAlgebra R a b) :
    tensorSelfAlgEquivProd a b hΔ (x ⊗ₜ[R] y) = (x * y, x * star y) := by rfl

/-- Explicit inverse formula for `PaperLib.QuadraticAlgebra.tensorSelfAlgEquivProd`. -/
@[simp, grind =]
theorem tensorSelfAlgEquivProd_symm_apply (a b : R) (hΔ : IsUnit (discr a b))
    (p : QuadraticAlgebra R a b × QuadraticAlgebra R a b) :
    (tensorSelfAlgEquivProd a b hΔ).symm p =
      (((hΔ.unit⁻¹ : Rˣ) : R) • (ω - star ω : QuadraticAlgebra R a b)) •
        ((p.2 * ω - p.1 * star ω) ⊗ₜ[R] (1 : QuadraticAlgebra R a b) + (p.1 - p.2) ⊗ₜ[R] ω) := by
  rfl

/-- Under `PaperLib.QuadraticAlgebra.tensorSelfToProd a b`, the canonical separability idempotent
`QuadraticAlgebra.separabilityIdempotent hΔ` maps to `(1, 0)`. -/
@[simp]
theorem tensorSelfToProd_separabilityIdempotent {a b : R} (hΔ : IsUnit (discr a b)) :
    tensorSelfToProd a b (separabilityIdempotent hΔ) = (1, 0) := by
  have h1 := lmul'_separabilityIdempotent hΔ
  rw [separabilityIdempotent_eq_sum_traceDualBasis hΔ, Fin.sum_univ_two, basis_apply_zero,
    basis_apply_one, map_add, Algebra.TensorProduct.lmul'_apply_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul] at h1
  rw [separabilityIdempotent_eq_sum_traceDualBasis hΔ, Fin.sum_univ_two, basis_apply_zero,
    basis_apply_one, map_add, tensorSelfToProd_tmul, tensorSelfToProd_tmul]
  refine Prod.ext h1 ?_
  rw [traceDualBasis_zero, traceDualBasis_one]
  ext <;> (simp only [Prod.snd_add, re_add, im_add, one_mul, re_mul, im_mul, re_omega, im_omega,
    re_star, im_star, re_zero, im_zero, Units.smul_def, re_smul, im_smul, smul_eq_mul]; ring)

/-- Under `PaperLib.QuadraticAlgebra.tensorSelfAlgEquivProd`, `(1, 0)` pulls back to the canonical
separability idempotent `QuadraticAlgebra.separabilityIdempotent hΔ`. -/
theorem tensorSelfAlgEquivProd_symm_one_zero {a b : R} (hΔ : IsUnit (discr a b)) :
    (tensorSelfAlgEquivProd a b hΔ).symm (1, 0) = separabilityIdempotent hΔ := by
  rw [AlgEquiv.symm_apply_eq, tensorSelfAlgEquivProd_def, tensorSelfToProd_separabilityIdempotent]

/-- Unconditional root-evaluation `QuadraticAlgebra R a b`-algebra homomorphism
`QuadraticAlgebra A (algebraMap R A a) (algebraMap R A b) →ₐ[A] A × A` sending
`u + v * ω` to `(u + v * ω, u + v * star ω)`. -/
def evalRootsAlgHom (a b : R) :
    QuadraticAlgebra (QuadraticAlgebra R a b) (algebraMap R (QuadraticAlgebra R a b) a)
        (algebraMap R (QuadraticAlgebra R a b) b) →ₐ[QuadraticAlgebra R a b]
      QuadraticAlgebra R a b × QuadraticAlgebra R a b :=
  _root_.QuadraticAlgebra.lift ⟨((ω : QuadraticAlgebra R a b), star (ω : QuadraticAlgebra R a b)),
    Prod.ext (by ext <;> simp)
      (by change star ω * star ω = _; rw [← star_mul, omega_mul_omega_eq_add]; ext <;> simp)⟩

/-- Explicit universal-property definition of `PaperLib.QuadraticAlgebra.evalRootsAlgHom`. -/
theorem evalRootsAlgHom_def (a b : R) :
    evalRootsAlgHom a b =
      _root_.QuadraticAlgebra.lift
        ⟨((ω : QuadraticAlgebra R a b), star (ω : QuadraticAlgebra R a b)),
          Prod.ext (by ext <;> simp)
            (by change star ω * star ω = _; rw [← star_mul, omega_mul_omega_eq_add]
                ext <;> simp)⟩ := by rfl

/-- Evaluation formula for `PaperLib.QuadraticAlgebra.evalRootsAlgHom`. -/
@[simp, grind =]
theorem evalRootsAlgHom_apply (a b : R)
    (z : QuadraticAlgebra (QuadraticAlgebra R a b) (algebraMap R (QuadraticAlgebra R a b) a)
      (algebraMap R (QuadraticAlgebra R a b) b)) :
    evalRootsAlgHom a b z = (z.re + z.im * ω, z.re + z.im * star ω) := by
  change (z.re * 1 + z.im * ω, z.re * 1 + z.im * star ω) = _; simp only [mul_one]

/-- `PaperLib.QuadraticAlgebra.evalRootsAlgHom` sends the generator `ω` to `(ω, star ω)`. -/
theorem evalRootsAlgHom_omega (a b : R) : evalRootsAlgHom a b ω = (ω, star ω) := by
  simp only [evalRootsAlgHom_apply, re_omega, im_omega, one_mul, zero_add]

/-- Unconditional factorization of `PaperLib.QuadraticAlgebra.tensorSelfToProd` as Mathlib's
`QuadraticAlgebra.baseChangeEquiv` followed by `PaperLib.QuadraticAlgebra.evalRootsAlgHom`, over
every commutative ring. -/
theorem tensorSelfToProd_eq_evalRootsAlgHom_comp_baseChange (a b : R) :
    tensorSelfToProd a b =
      (evalRootsAlgHom a b).comp (baseChangeEquiv (QuadraticAlgebra R a b) a b).toAlgHom := by
  refine Algebra.TensorProduct.ext' fun x y ↦ ?_
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, tensorSelfToProd_tmul, baseChangeEquiv_tmul,
    evalRootsAlgHom_apply, re_smul, im_smul, smul_eq_mul]
  change (x * y, x * star y) =
    (x * algebraMap R (QuadraticAlgebra R a b) y.re +
        x * algebraMap R (QuadraticAlgebra R a b) y.im * ω,
      x * algebraMap R (QuadraticAlgebra R a b) y.re +
        x * algebraMap R (QuadraticAlgebra R a b) y.im * star ω)
  have hy : algebraMap R (QuadraticAlgebra R a b) y.re +
      algebraMap R (QuadraticAlgebra R a b) y.im * ω = y := by ext <;> simp
  have hsy : algebraMap R (QuadraticAlgebra R a b) y.re +
      algebraMap R (QuadraticAlgebra R a b) y.im * star ω = star y := by ext <;> simp [mul_comm]
  exact Prod.ext (by linear_combination -x * hy) (by linear_combination -x * hsy)

/-- `PaperLib.QuadraticAlgebra.tensorSelfAlgEquivProd` factors as Mathlib's
`QuadraticAlgebra.baseChangeEquiv` followed by `QuadraticAlgebra.algEquivProdOfRoots` at the
conjugate roots `ω` and `star ω`. -/
theorem tensorSelfAlgEquivProd_eq_baseChange_trans_roots (a b : R) (hΔ : IsUnit (discr a b)) :
    tensorSelfAlgEquivProd a b hΔ =
      (baseChangeEquiv (QuadraticAlgebra R a b) a b).trans
        (algEquivProdOfRoots (ω : QuadraticAlgebra R a b) (star ω)
          ((isUnit_omega_sub_star_omega_iff a b).mpr hΔ)
          (by rw [← algebraMap_norm_eq_mul_star]; simp [norm_def])
          (by simpa using algebraMap_trace_eq_add_star (ω : QuadraticAlgebra R a b))) := by
  apply AlgEquiv.coe_toAlgHom_injective
  rw [tensorSelfAlgEquivProd_toAlgHom, tensorSelfToProd_eq_evalRootsAlgHom_comp_baseChange]
  exact AlgHom.ext fun z ↦ by simp [AlgEquiv.trans_apply, mul_comm]

end SelfSplitting

/-! ### Diagonal involution and Kummer composition -/

section DiagInvolution

variable {R : Type*} [CommRing R]

/-- The diagonal conjugation involution `starAlgEquiv ⊗ starAlgEquiv` on
`QuadraticAlgebra R a₁ b₁ ⊗[R] QuadraticAlgebra R a₂ b₂`. -/
def tensorStarEquiv (a₁ b₁ a₂ b₂ : R) :
    QuadraticAlgebra R a₁ b₁ ⊗[R] QuadraticAlgebra R a₂ b₂ ≃ₐ[R]
      QuadraticAlgebra R a₁ b₁ ⊗[R] QuadraticAlgebra R a₂ b₂ :=
  Algebra.TensorProduct.congr starAlgEquiv starAlgEquiv

/-- Explicit tensor-congruence definition of `PaperLib.QuadraticAlgebra.tensorStarEquiv`. -/
theorem tensorStarEquiv_def (a₁ b₁ a₂ b₂ : R) :
    tensorStarEquiv a₁ b₁ a₂ b₂ = Algebra.TensorProduct.congr starAlgEquiv starAlgEquiv := by rfl

/-- Evaluation of `PaperLib.QuadraticAlgebra.tensorStarEquiv` on a pure tensor `x ⊗ₜ[R] y`. -/
@[simp, grind =]
theorem tensorStarEquiv_tmul (a₁ b₁ a₂ b₂ : R)
    (x : QuadraticAlgebra R a₁ b₁) (y : QuadraticAlgebra R a₂ b₂) :
    tensorStarEquiv a₁ b₁ a₂ b₂ (x ⊗ₜ[R] y) = star x ⊗ₜ[R] star y := by rfl

/-- `PaperLib.QuadraticAlgebra.tensorStarEquiv` is its own inverse. -/
@[simp]
theorem tensorStarEquiv_symm (a₁ b₁ a₂ b₂ : R) :
    (tensorStarEquiv a₁ b₁ a₂ b₂).symm = tensorStarEquiv a₁ b₁ a₂ b₂ := by
  rw [tensorStarEquiv_def, ← Algebra.TensorProduct.congr_symm, starAlgEquiv_symm,
    starAlgEquiv_symm]

/-- `PaperLib.QuadraticAlgebra.tensorStarEquiv` is an involution. -/
@[simp]
theorem tensorStarEquiv_apply_apply (a₁ b₁ a₂ b₂ : R)
    (z : QuadraticAlgebra R a₁ b₁ ⊗[R] QuadraticAlgebra R a₂ b₂) :
    tensorStarEquiv a₁ b₁ a₂ b₂ (tensorStarEquiv a₁ b₁ a₂ b₂ z) = z := by
  have h := (tensorStarEquiv a₁ b₁ a₂ b₂).apply_symm_apply z
  rwa [tensorStarEquiv_symm] at h

/-- The fixed `R`-subalgebra of `PaperLib.QuadraticAlgebra.tensorStarEquiv` inside
`QuadraticAlgebra R a₁ b₁ ⊗[R] QuadraticAlgebra R a₂ b₂`. -/
def tensorStarFixedSubalgebra (a₁ b₁ a₂ b₂ : R) :
    Subalgebra R (QuadraticAlgebra R a₁ b₁ ⊗[R] QuadraticAlgebra R a₂ b₂) :=
  AlgHom.equalizer (tensorStarEquiv a₁ b₁ a₂ b₂).toAlgHom (AlgHom.id R _)

/-- Explicit equalizer definition of `PaperLib.QuadraticAlgebra.tensorStarFixedSubalgebra`. -/
theorem tensorStarFixedSubalgebra_def (a₁ b₁ a₂ b₂ : R) :
    tensorStarFixedSubalgebra a₁ b₁ a₂ b₂ =
      AlgHom.equalizer (tensorStarEquiv a₁ b₁ a₂ b₂).toAlgHom (AlgHom.id R _) := by rfl

/-- An element lies in `PaperLib.QuadraticAlgebra.tensorStarFixedSubalgebra` iff it is fixed by
`PaperLib.QuadraticAlgebra.tensorStarEquiv`. -/
@[simp, grind =]
theorem mem_tensorStarFixedSubalgebra_iff (a₁ b₁ a₂ b₂ : R)
    (z : QuadraticAlgebra R a₁ b₁ ⊗[R] QuadraticAlgebra R a₂ b₂) :
    z ∈ tensorStarFixedSubalgebra a₁ b₁ a₂ b₂ ↔ tensorStarEquiv a₁ b₁ a₂ b₂ z = z :=
  Iff.rfl

private theorem tensorCoordEquiv_tensorStarEquiv (a₁ b₁ a₂ b₂ : R)
    (z : QuadraticAlgebra R a₁ b₁ ⊗[R] QuadraticAlgebra R a₂ b₂) :
    let c := tensorCoordEquiv a₁ b₁ a₂ b₂ z
    tensorCoordEquiv a₁ b₁ a₂ b₂ (tensorStarEquiv a₁ b₁ a₂ b₂ z) =
      ((c.1.1 + b₁ * c.1.2 + b₂ * c.2.1 + b₁ * b₂ * c.2.2, -c.1.2 - b₂ * c.2.2),
       (-c.2.1 - b₁ * c.2.2, c.2.2)) := by
  induction z with
  | tmul x y =>
    simp only [tensorStarEquiv_tmul, tensorCoordEquiv_tmul, re_star, im_star]
    ext <;> ring
  | add z₁ z₂ h₁ h₂ =>
    simp only [map_add]
    rw [h₁, h₂]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

private theorem mem_tensorStarFixedSubalgebra_coord_iff (a₁ b₁ a₂ b₂ : R)
    (z : QuadraticAlgebra R a₁ b₁ ⊗[R] QuadraticAlgebra R a₂ b₂) :
    z ∈ tensorStarFixedSubalgebra a₁ b₁ a₂ b₂ ↔
      let c := tensorCoordEquiv a₁ b₁ a₂ b₂ z
      b₁ * c.1.2 + b₂ * c.2.1 + b₁ * b₂ * c.2.2 = 0 ∧
        2 * c.1.2 + b₂ * c.2.2 = 0 ∧ 2 * c.2.1 + b₁ * c.2.2 = 0 := by
  rw [mem_tensorStarFixedSubalgebra_iff, ← (tensorCoordEquiv a₁ b₁ a₂ b₂).injective.eq_iff,
    tensorCoordEquiv_tensorStarEquiv]
  set c := tensorCoordEquiv a₁ b₁ a₂ b₂ z
  constructor
  · intro h
    exact ⟨by linear_combination congrArg (fun p ↦ p.1.1) h,
      by linear_combination -congrArg (fun p ↦ p.1.2) h,
      by linear_combination -congrArg (fun p ↦ p.2.1) h⟩
  · rintro ⟨h00, h10, h01⟩
    ext
    · linear_combination h00
    · linear_combination -h10
    · linear_combination -h01
    · rfl

end DiagInvolution

section Kummer

variable {R : Type*} [CommRing R]

private theorem omega_tmul_omega_sq (d₁ d₂ : R) :
    ((ω : QuadraticAlgebra R d₁ 0) ⊗ₜ[R] (ω : QuadraticAlgebra R d₂ 0)) * (ω ⊗ₜ[R] ω) =
      (d₁ * d₂) • (1 : QuadraticAlgebra R d₁ 0 ⊗[R] QuadraticAlgebra R d₂ 0) +
        (0 : R) • (ω ⊗ₜ[R] ω) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, omega_mul_omega_eq_add, omega_mul_omega_eq_add,
    zero_smul, zero_smul, add_zero, add_zero, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    smul_smul, zero_smul, add_zero, Algebra.TensorProduct.one_def, mul_comm]

/-- The Kummer composition `R`-algebra homomorphism
`QuadraticAlgebra R (d₁ * d₂) 0 →ₐ[R] QuadraticAlgebra R d₁ 0 ⊗[R] QuadraticAlgebra R d₂ 0`
sending `ω` to `ω ⊗ₜ[R] ω`. -/
def kummerCompHom (d₁ d₂ : R) :
    QuadraticAlgebra R (d₁ * d₂) 0 →ₐ[R]
      QuadraticAlgebra R d₁ 0 ⊗[R] QuadraticAlgebra R d₂ 0 :=
  _root_.QuadraticAlgebra.lift ⟨ω ⊗ₜ[R] ω, omega_tmul_omega_sq d₁ d₂⟩

/-- Explicit lift definition of `PaperLib.QuadraticAlgebra.kummerCompHom`. -/
theorem kummerCompHom_def (d₁ d₂ : R) :
    kummerCompHom d₁ d₂ =
      _root_.QuadraticAlgebra.lift ⟨ω ⊗ₜ[R] ω, by
        rw [Algebra.TensorProduct.tmul_mul_tmul, omega_mul_omega_eq_add, omega_mul_omega_eq_add,
          zero_smul, zero_smul, add_zero, add_zero, ← TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, smul_smul, zero_smul, add_zero,
          Algebra.TensorProduct.one_def, mul_comm]⟩ := by rfl

/-- `PaperLib.QuadraticAlgebra.kummerCompHom` sends the generator `ω` to `ω ⊗ₜ[R] ω`. -/
@[simp, grind =]
theorem kummerCompHom_omega (d₁ d₂ : R) : kummerCompHom d₁ d₂ ω = ω ⊗ₜ[R] ω := by
  simp [kummerCompHom]

/-- Explicit basis expansion of `PaperLib.QuadraticAlgebra.kummerCompHom`. -/
theorem kummerCompHom_apply (d₁ d₂ : R) (z : QuadraticAlgebra R (d₁ * d₂) 0) :
    kummerCompHom d₁ d₂ z = z.re • 1 + z.im • (ω ⊗ₜ[R] ω) := by rfl

private theorem tensorCoordEquiv_kummerCompHom (d₁ d₂ : R) (z : QuadraticAlgebra R (d₁ * d₂) 0) :
    tensorCoordEquiv d₁ 0 d₂ 0 (kummerCompHom d₁ d₂ z) = ((z.re, 0), (0, z.im)) := by
  rw [kummerCompHom_apply, map_add, map_smul, map_smul, tensorCoordEquiv_one,
    tensorCoordEquiv_tmul]
  ext <;> simp

/-- `PaperLib.QuadraticAlgebra.kummerCompHom` is unconditionally injective over every commutative
ring. -/
theorem kummerCompHom_injective (d₁ d₂ : R) : Function.Injective (kummerCompHom d₁ d₂) := by
  intro z w h
  have hc := congrArg (tensorCoordEquiv d₁ 0 d₂ 0) h
  rw [tensorCoordEquiv_kummerCompHom, tensorCoordEquiv_kummerCompHom] at hc
  exact _root_.QuadraticAlgebra.ext (congrArg (fun p ↦ p.1.1) hc) (congrArg (fun p ↦ p.2.2) hc)

/-- Every value of `PaperLib.QuadraticAlgebra.kummerCompHom` is fixed by the diagonal
involution. -/
theorem kummerCompHom_mem_fixed (d₁ d₂ : R) (z : QuadraticAlgebra R (d₁ * d₂) 0) :
    kummerCompHom d₁ d₂ z ∈ tensorStarFixedSubalgebra d₁ 0 d₂ 0 := by
  rw [mem_tensorStarFixedSubalgebra_iff, kummerCompHom_apply, map_add, map_smul, map_smul,
    map_one, tensorStarEquiv_tmul]
  have h1 : star (ω : QuadraticAlgebra R d₁ 0) = -ω := by ext <;> simp
  have h2 : star (ω : QuadraticAlgebra R d₂ 0) = -ω := by ext <;> simp
  rw [h1, h2, neg_tmul, tmul_neg, neg_neg]

/-- When `2` is regular in `R`, the range of `PaperLib.QuadraticAlgebra.kummerCompHom d₁ d₂`
equals the full fixed subalgebra `PaperLib.QuadraticAlgebra.tensorStarFixedSubalgebra d₁ 0 d₂ 0`.
-/
theorem range_kummerCompHom_eq_fixed {d₁ d₂ : R} (h2 : IsRegular (2 : R)) :
    (kummerCompHom d₁ d₂).range = tensorStarFixedSubalgebra d₁ 0 d₂ 0 := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩; exact kummerCompHom_mem_fixed d₁ d₂ z
  · intro z hz
    rw [mem_tensorStarFixedSubalgebra_coord_iff] at hz
    set c := tensorCoordEquiv d₁ 0 d₂ 0 z
    have h10 : c.1.2 = 0 := h2.left (by simpa using hz.2.1)
    have h01 : c.2.1 = 0 := h2.left (by simpa using hz.2.2)
    rw [AlgHom.mem_range]
    refine ⟨⟨c.1.1, c.2.2⟩, (tensorCoordEquiv d₁ 0 d₂ 0).injective ?_⟩
    rw [tensorCoordEquiv_kummerCompHom]
    ext <;> simp [c, h10, h01]

/-- **Kummer composition isomorphism**: when `2` is regular in `R`, `QuadraticAlgebra R (d₁ * d₂) 0`
is isomorphic to `PaperLib.QuadraticAlgebra.tensorStarFixedSubalgebra d₁ 0 d₂ 0`. -/
def kummerCompAlgEquiv {d₁ d₂ : R} (h2 : IsRegular (2 : R)) :
    QuadraticAlgebra R (d₁ * d₂) 0 ≃ₐ[R] tensorStarFixedSubalgebra d₁ 0 d₂ 0 where
  __ := (kummerCompHom d₁ d₂).codRestrict (tensorStarFixedSubalgebra d₁ 0 d₂ 0)
    (kummerCompHom_mem_fixed d₁ d₂)
  invFun w := ⟨(tensorCoordEquiv d₁ 0 d₂ 0 w.1).1.1, (tensorCoordEquiv d₁ 0 d₂ 0 w.1).2.2⟩
  left_inv z := by
    change _root_.QuadraticAlgebra.mk
        (tensorCoordEquiv d₁ 0 d₂ 0 (kummerCompHom d₁ d₂ z)).1.1
        (tensorCoordEquiv d₁ 0 d₂ 0 (kummerCompHom d₁ d₂ z)).2.2 = z
    rw [tensorCoordEquiv_kummerCompHom]
  right_inv w := by
    have hmem : w.1 ∈ (kummerCompHom d₁ d₂).range := (range_kummerCompHom_eq_fixed h2).symm ▸ w.2
    rw [AlgHom.mem_range] at hmem
    rcases hmem with ⟨z, hz⟩
    apply Subtype.ext
    change kummerCompHom d₁ d₂ ⟨(tensorCoordEquiv d₁ 0 d₂ 0 w.1).1.1,
      (tensorCoordEquiv d₁ 0 d₂ 0 w.1).2.2⟩ = w.1
    rw [← hz, tensorCoordEquiv_kummerCompHom]

/-- Underlying `AlgHom` definition of `PaperLib.QuadraticAlgebra.kummerCompAlgEquiv`. -/
theorem kummerCompAlgEquiv_def {d₁ d₂ : R} (h2 : IsRegular (2 : R)) :
    (kummerCompAlgEquiv (d₁ := d₁) (d₂ := d₂) h2).toAlgHom =
      (kummerCompHom d₁ d₂).codRestrict (tensorStarFixedSubalgebra d₁ 0 d₂ 0)
        (kummerCompHom_mem_fixed d₁ d₂) := by rfl

/-- Coercing `kummerCompAlgEquiv h2 z` to the ambient tensor product gives
`PaperLib.QuadraticAlgebra.kummerCompHom`. -/
@[simp, grind =]
theorem coe_kummerCompAlgEquiv_apply {d₁ d₂ : R} (h2 : IsRegular (2 : R))
    (z : QuadraticAlgebra R (d₁ * d₂) 0) :
    (kummerCompAlgEquiv (d₁ := d₁) (d₂ := d₂) h2 z :
        QuadraticAlgebra R d₁ 0 ⊗[R] QuadraticAlgebra R d₂ 0) =
      kummerCompHom d₁ d₂ z := by rfl

end Kummer

/-! ### Characteristic-free Baer and normalized Arf–Baer composition -/

section BaerParameters

variable {R : Type*} [CommSemiring R]

/-- Constant-term parameter `b₂² a₁ + b₁² a₂ + 4 a₁ a₂` of characteristic-free Baer composition. -/
@[expose] def baerParamA (a₁ b₁ a₂ b₂ : R) : R := b₂ ^ 2 * a₁ + b₁ ^ 2 * a₂ + 4 * a₁ * a₂

/-- Explicit formula for `PaperLib.QuadraticAlgebra.baerParamA`. -/
theorem baerParamA_def (a₁ b₁ a₂ b₂ : R) :
    baerParamA a₁ b₁ a₂ b₂ = b₂ ^ 2 * a₁ + b₁ ^ 2 * a₂ + 4 * a₁ * a₂ := by rfl

/-- Linear-term parameter `b₁ * b₂` of characteristic-free Baer composition. -/
@[expose] def baerParamB (b₁ b₂ : R) : R := b₁ * b₂

/-- Explicit formula for `PaperLib.QuadraticAlgebra.baerParamB`. -/
theorem baerParamB_def (b₁ b₂ : R) : baerParamB b₁ b₂ = b₁ * b₂ := by rfl

/-- Multiplicativity of the discriminant under general Baer composition. -/
theorem discr_baerParam (a₁ b₁ a₂ b₂ : R) :
    discr (baerParamA a₁ b₁ a₂ b₂) (baerParamB b₁ b₂) = discr a₁ b₁ * discr a₂ b₂ := by
  rw [discr_def, discr_def, discr_def, baerParamA_def, baerParamB_def]; ring

/-- Normalized `b = 1` Arf–Baer addition `a₁ + a₂ + 4 * a₁ * a₂` on a commutative semiring. -/
@[expose] def arfAdd (a₁ a₂ : R) : R := a₁ + a₂ + 4 * a₁ * a₂

/-- Explicit formula for `PaperLib.QuadraticAlgebra.arfAdd`. -/
theorem arfAdd_def (a₁ a₂ : R) : arfAdd a₁ a₂ = a₁ + a₂ + 4 * a₁ * a₂ := by rfl

/-- At `b₁ = b₂ = 1`, `PaperLib.QuadraticAlgebra.baerParamA` reduces to
`PaperLib.QuadraticAlgebra.arfAdd`. -/
@[simp, grind =]
theorem baerParamA_one_one (a₁ a₂ : R) : baerParamA a₁ 1 a₂ 1 = arfAdd a₁ a₂ := by
  rw [baerParamA_def, arfAdd_def]; ring

/-- At `b₁ = b₂ = 1`, `PaperLib.QuadraticAlgebra.baerParamB` equals `1`. -/
@[simp, grind =]
theorem baerParamB_one_one : baerParamB (1 : R) 1 = 1 := mul_one 1

/-- `PaperLib.QuadraticAlgebra.arfAdd` is commutative. -/
theorem arfAdd_comm (a₁ a₂ : R) : arfAdd a₁ a₂ = arfAdd a₂ a₁ := by
  rw [arfAdd_def, arfAdd_def]; ring

/-- `PaperLib.QuadraticAlgebra.arfAdd` is associative. -/
theorem arfAdd_assoc (a₁ a₂ a₃ : R) : arfAdd (arfAdd a₁ a₂) a₃ = arfAdd a₁ (arfAdd a₂ a₃) := by
  rw [arfAdd_def, arfAdd_def, arfAdd_def, arfAdd_def]; ring

/-- `0` is a right identity for `PaperLib.QuadraticAlgebra.arfAdd`. -/
@[simp, grind =]
theorem arfAdd_zero (a : R) : arfAdd a 0 = a := by rw [arfAdd_def]; ring

/-- `0` is a left identity for `PaperLib.QuadraticAlgebra.arfAdd`. -/
@[simp, grind =]
theorem zero_arfAdd (a : R) : arfAdd 0 a = a := by rw [arfAdd_def]; ring

/-- Multiplicativity of the normalized discriminant under `PaperLib.QuadraticAlgebra.arfAdd`. -/
theorem discr_arfAdd (a₁ a₂ : R) : discr (arfAdd a₁ a₂) 1 = discr a₁ 1 * discr a₂ 1 := by
  simpa using discr_baerParam a₁ 1 a₂ 1

/-- In characteristic `2`, `PaperLib.QuadraticAlgebra.arfAdd` coincides with ordinary addition. -/
theorem arfAdd_eq_add_of_char_two [CharP R 2] (a₁ a₂ : R) : arfAdd a₁ a₂ = a₁ + a₂ := by
  have h2 : (2 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 2
  have h4 : (4 : R) = 0 := by rw [show (4 : R) = 2 * 2 by norm_num, h2, mul_zero]
  rw [arfAdd_def, h4, zero_mul, zero_mul, add_zero]

end BaerParameters

section BaerComposition

variable {R : Type*} [CommRing R]

/-- The characteristic-free Baer generator
`b₂ • (ω ⊗ₜ[R] 1) + b₁ • (1 ⊗ₜ[R] ω) - 2 • (ω ⊗ₜ[R] ω)` in
`QuadraticAlgebra R a₁ b₁ ⊗[R] QuadraticAlgebra R a₂ b₂`. -/
def baerGen (a₁ b₁ a₂ b₂ : R) : QuadraticAlgebra R a₁ b₁ ⊗[R] QuadraticAlgebra R a₂ b₂ :=
  b₂ • (ω ⊗ₜ[R] 1) + b₁ • (1 ⊗ₜ[R] ω) - 2 • (ω ⊗ₜ[R] ω)

/-- Explicit formula for `PaperLib.QuadraticAlgebra.baerGen`. -/
theorem baerGen_def (a₁ b₁ a₂ b₂ : R) :
    baerGen a₁ b₁ a₂ b₂ = b₂ • (ω ⊗ₜ[R] 1) + b₁ • (1 ⊗ₜ[R] ω) - 2 • (ω ⊗ₜ[R] ω) := by rfl

private theorem tensorCoordEquiv_baerGen (a₁ b₁ a₂ b₂ : R) :
    tensorCoordEquiv a₁ b₁ a₂ b₂ (baerGen a₁ b₁ a₂ b₂) = ((0, b₂), (b₁, -2)) := by
  rw [baerGen_def, map_sub, map_add, map_smul, map_smul, map_nsmul,
    tensorCoordEquiv_tmul, tensorCoordEquiv_tmul, tensorCoordEquiv_tmul]
  ext <;> simp

/-- The characteristic-free Baer generator satisfies
`g * g = baerParamA a₁ b₁ a₂ b₂ • 1 + baerParamB b₁ b₂ • g`. -/
theorem baerGen_mul_baerGen (a₁ b₁ a₂ b₂ : R) :
    baerGen a₁ b₁ a₂ b₂ * baerGen a₁ b₁ a₂ b₂ =
      baerParamA a₁ b₁ a₂ b₂ • (1 : QuadraticAlgebra R a₁ b₁ ⊗[R] QuadraticAlgebra R a₂ b₂) +
        baerParamB b₁ b₂ • baerGen a₁ b₁ a₂ b₂ := by
  rw [baerGen_def, baerParamA_def, baerParamB_def, Algebra.TensorProduct.one_def,
    ← Nat.cast_smul_eq_nsmul R 2]
  simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, omega_mul_omega_eq_add,
    add_tmul, tmul_add]
  simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  module

/-- `PaperLib.QuadraticAlgebra.baerGen` is fixed by the diagonal involution
`PaperLib.QuadraticAlgebra.tensorStarEquiv`. -/
@[simp]
theorem tensorStarEquiv_baerGen (a₁ b₁ a₂ b₂ : R) :
    tensorStarEquiv a₁ b₁ a₂ b₂ (baerGen a₁ b₁ a₂ b₂) = baerGen a₁ b₁ a₂ b₂ := by
  apply (tensorCoordEquiv a₁ b₁ a₂ b₂).injective
  rw [tensorCoordEquiv_tensorStarEquiv, tensorCoordEquiv_baerGen]
  ext <;> simp <;> ring

/-- Kummer-form identity relating `PaperLib.QuadraticAlgebra.baerGen` to the completed-square
generators `2 • ω - algebraMap R _ bᵢ` in
`QuadraticAlgebra R a₁ b₁ ⊗[R] QuadraticAlgebra R a₂ b₂`. -/
theorem two_smul_baerGen_sub_baerParamB (a₁ b₁ a₂ b₂ : R) :
    2 • baerGen a₁ b₁ a₂ b₂ -
        baerParamB b₁ b₂ • (1 : QuadraticAlgebra R a₁ b₁ ⊗[R] QuadraticAlgebra R a₂ b₂) =
      -((2 • (ω : QuadraticAlgebra R a₁ b₁) - algebraMap R _ b₁) ⊗ₜ[R]
        (2 • (ω : QuadraticAlgebra R a₂ b₂) - algebraMap R _ b₂)) := by
  rw [baerGen_def, baerParamB_def, Algebra.TensorProduct.one_def,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  simp only [sub_tmul, tmul_sub, ← Nat.cast_smul_eq_nsmul R 2,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  module

/-- The characteristic-free Baer composition `R`-algebra homomorphism sending `ω` to `baerGen`. -/
def baerCompHom (a₁ b₁ a₂ b₂ : R) :
    QuadraticAlgebra R (baerParamA a₁ b₁ a₂ b₂) (baerParamB b₁ b₂) →ₐ[R]
      QuadraticAlgebra R a₁ b₁ ⊗[R] QuadraticAlgebra R a₂ b₂ :=
  _root_.QuadraticAlgebra.lift ⟨baerGen a₁ b₁ a₂ b₂, baerGen_mul_baerGen a₁ b₁ a₂ b₂⟩

/-- Explicit lift definition of `PaperLib.QuadraticAlgebra.baerCompHom`. -/
theorem baerCompHom_def (a₁ b₁ a₂ b₂ : R) :
    baerCompHom a₁ b₁ a₂ b₂ =
      _root_.QuadraticAlgebra.lift ⟨baerGen a₁ b₁ a₂ b₂, baerGen_mul_baerGen a₁ b₁ a₂ b₂⟩ := by
  rfl

/-- `PaperLib.QuadraticAlgebra.baerCompHom` sends the generator `ω` to `baerGen a₁ b₁ a₂ b₂`. -/
@[simp, grind =]
theorem baerCompHom_omega (a₁ b₁ a₂ b₂ : R) :
    baerCompHom a₁ b₁ a₂ b₂ ω = baerGen a₁ b₁ a₂ b₂ := by simp [baerCompHom]

/-- Explicit basis expansion of `PaperLib.QuadraticAlgebra.baerCompHom`. -/
theorem baerCompHom_apply (a₁ b₁ a₂ b₂ : R)
    (z : QuadraticAlgebra R (baerParamA a₁ b₁ a₂ b₂) (baerParamB b₁ b₂)) :
    baerCompHom a₁ b₁ a₂ b₂ z = z.re • 1 + z.im • baerGen a₁ b₁ a₂ b₂ := by rfl

private theorem tensorCoordEquiv_baerCompHom (a₁ b₁ a₂ b₂ : R)
    (z : QuadraticAlgebra R (baerParamA a₁ b₁ a₂ b₂) (baerParamB b₁ b₂)) :
    tensorCoordEquiv a₁ b₁ a₂ b₂ (baerCompHom a₁ b₁ a₂ b₂ z) =
      ((z.re, z.im * b₂), (z.im * b₁, -(2 * z.im))) := by
  rw [baerCompHom_apply, map_add, map_smul, map_smul, tensorCoordEquiv_one,
    tensorCoordEquiv_baerGen]
  ext <;> simp; ring

/-- Every value of `PaperLib.QuadraticAlgebra.baerCompHom` is fixed by the diagonal
involution. -/
theorem baerCompHom_mem_fixed (a₁ b₁ a₂ b₂ : R)
    (z : QuadraticAlgebra R (baerParamA a₁ b₁ a₂ b₂) (baerParamB b₁ b₂)) :
    baerCompHom a₁ b₁ a₂ b₂ z ∈ tensorStarFixedSubalgebra a₁ b₁ a₂ b₂ := by
  rw [mem_tensorStarFixedSubalgebra_iff, baerCompHom_apply, map_add, map_smul, map_smul,
    map_one, tensorStarEquiv_baerGen]

/-- Exact injectivity criterion for `PaperLib.QuadraticAlgebra.baerCompHom`: it is injective if
and only if `b₁`, `b₂`, and `2` have no common nonzero annihilator in `R`. -/
theorem baerCompHom_injective_iff (a₁ b₁ a₂ b₂ : R) :
    Function.Injective (baerCompHom a₁ b₁ a₂ b₂) ↔
      ∀ y : R, b₁ * y = 0 → b₂ * y = 0 → 2 * y = 0 → y = 0 := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro hinj y hb₁ hb₂ h2
    have hzero : baerCompHom a₁ b₁ a₂ b₂ ⟨0, y⟩ = 0 := by
      apply (tensorCoordEquiv a₁ b₁ a₂ b₂).injective
      rw [tensorCoordEquiv_baerCompHom, map_zero]
      ext
      · rfl
      · simpa [mul_comm] using hb₂
      · simpa [mul_comm] using hb₁
      · simpa using congrArg Neg.neg h2
    exact congrArg _root_.QuadraticAlgebra.im (hinj ⟨0, y⟩ hzero)
  · intro h y hy
    have hc := congrArg (tensorCoordEquiv a₁ b₁ a₂ b₂) hy
    rw [tensorCoordEquiv_baerCompHom, map_zero] at hc
    exact _root_.QuadraticAlgebra.ext (congrArg (fun p ↦ p.1.1) hc)
      (h y.im (by simpa [mul_comm] using congrArg (fun p ↦ p.2.1) hc)
        (by simpa [mul_comm] using congrArg (fun p ↦ p.1.2) hc)
        (by simpa using congrArg (fun p ↦ -p.2.2) hc))

/-- At `b₁ = b₂ = 1`, `PaperLib.QuadraticAlgebra.baerCompHom a₁ 1 a₂ 1` is unconditionally
injective. -/
theorem baerCompOneHom_injective (a₁ a₂ : R) : Function.Injective (baerCompHom a₁ 1 a₂ 1) :=
  (baerCompHom_injective_iff a₁ 1 a₂ 1).mpr fun _ h1 _ _ ↦ by simpa using h1

/-- **Unconditional normalized Arf–Baer fixed subalgebra**: over every commutative ring `R`, the
range of `PaperLib.QuadraticAlgebra.baerCompHom a₁ 1 a₂ 1` equals
`PaperLib.QuadraticAlgebra.tensorStarFixedSubalgebra a₁ 1 a₂ 1`. -/
theorem range_baerCompOneHom_eq_fixed (a₁ a₂ : R) :
    (baerCompHom a₁ 1 a₂ 1).range = tensorStarFixedSubalgebra a₁ 1 a₂ 1 := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩; exact baerCompHom_mem_fixed a₁ 1 a₂ 1 z
  · intro z hz
    rw [mem_tensorStarFixedSubalgebra_coord_iff] at hz
    set c := tensorCoordEquiv a₁ 1 a₂ 1 z
    have h11 : c.2.2 = -(2 * c.1.2) := by linear_combination hz.2.1
    have h01 : c.2.1 = c.1.2 := by linear_combination hz.1 - hz.2.1
    rw [AlgHom.mem_range]
    refine ⟨⟨c.1.1, c.1.2⟩, (tensorCoordEquiv a₁ 1 a₂ 1).injective ?_⟩
    rw [tensorCoordEquiv_baerCompHom]
    ext <;> simp [c, h01, h11]

/-- **Normalized Arf–Baer composition isomorphism**: over every commutative ring `R`,
`QuadraticAlgebra R (arfAdd a₁ a₂) 1` is isomorphic to
`PaperLib.QuadraticAlgebra.tensorStarFixedSubalgebra a₁ 1 a₂ 1`. -/
def baerCompOneAlgEquiv (a₁ a₂ : R) :
    QuadraticAlgebra R (arfAdd a₁ a₂) 1 ≃ₐ[R] tensorStarFixedSubalgebra a₁ 1 a₂ 1 where
  __ :=
    (_root_.QuadraticAlgebra.lift ⟨baerGen a₁ 1 a₂ 1, by
      rw [baerGen_mul_baerGen, baerParamA_one_one, baerParamB_one_one]⟩).codRestrict
      (tensorStarFixedSubalgebra a₁ 1 a₂ 1)
      (fun z ↦ by
        have h := baerCompHom_mem_fixed a₁ 1 a₂ 1 ⟨z.re, z.im⟩
        rwa [baerCompHom_apply] at h)
  invFun w := ⟨(tensorCoordEquiv a₁ 1 a₂ 1 w.1).1.1, (tensorCoordEquiv a₁ 1 a₂ 1 w.1).1.2⟩
  left_inv z := by
    change _root_.QuadraticAlgebra.mk
        (tensorCoordEquiv a₁ 1 a₂ 1 (baerCompHom a₁ 1 a₂ 1 ⟨z.re, z.im⟩)).1.1
        (tensorCoordEquiv a₁ 1 a₂ 1 (baerCompHom a₁ 1 a₂ 1 ⟨z.re, z.im⟩)).1.2 = z
    rw [tensorCoordEquiv_baerCompHom]; ext <;> simp
  right_inv w := by
    have hmem : w.1 ∈ (baerCompHom a₁ 1 a₂ 1).range :=
      (range_baerCompOneHom_eq_fixed a₁ a₂).symm ▸ w.2
    rw [AlgHom.mem_range] at hmem
    rcases hmem with ⟨z, hz⟩
    apply Subtype.ext
    change baerCompHom a₁ 1 a₂ 1 ⟨(tensorCoordEquiv a₁ 1 a₂ 1 w.1).1.1,
      (tensorCoordEquiv a₁ 1 a₂ 1 w.1).1.2⟩ = w.1
    rw [← hz, tensorCoordEquiv_baerCompHom]
    simp

/-- Underlying `AlgHom` definition of `PaperLib.QuadraticAlgebra.baerCompOneAlgEquiv`. -/
theorem baerCompOneAlgEquiv_def (a₁ a₂ : R) :
    (baerCompOneAlgEquiv a₁ a₂).toAlgHom =
      (_root_.QuadraticAlgebra.lift ⟨baerGen a₁ 1 a₂ 1, by
        rw [baerGen_mul_baerGen, baerParamA_one_one, baerParamB_one_one]⟩).codRestrict
        (tensorStarFixedSubalgebra a₁ 1 a₂ 1)
        (fun z ↦ by
          have h := baerCompHom_mem_fixed a₁ 1 a₂ 1 ⟨z.re, z.im⟩
          rwa [baerCompHom_apply] at h) := by rfl

/-- Coercing `baerCompOneAlgEquiv a₁ a₂ z` to the tensor product yields
`z.re • 1 + z.im • baerGen a₁ 1 a₂ 1`. -/
@[simp, grind =]
theorem coe_baerCompOneAlgEquiv_apply (a₁ a₂ : R) (z : QuadraticAlgebra R (arfAdd a₁ a₂) 1) :
    (baerCompOneAlgEquiv a₁ a₂ z : QuadraticAlgebra R a₁ 1 ⊗[R] QuadraticAlgebra R a₂ 1) =
      z.re • 1 + z.im • baerGen a₁ 1 a₂ 1 := by rfl

/-- **Order-two self-splitting under Arf–Baer addition**: when `discr a 1` is a unit in `R`,
`QuadraticAlgebra R (arfAdd a a) 1` splits as `R × R` via the roots `1 + 2 * a` and `-2 * a`. -/
noncomputable def algEquivProdOfArfAddSelf (a : R) (hΔ : IsUnit (discr a 1)) :
    QuadraticAlgebra R (arfAdd a a) 1 ≃ₐ[R] R × R :=
  algEquivProdOfRoots (1 + 2 * a) (-2 * a)
    (by convert hΔ using 1; rw [discr_def]; ring) (by rw [arfAdd_def]; ring) (by ring)

/-- Explicit root-splitting definition of `PaperLib.QuadraticAlgebra.algEquivProdOfArfAddSelf`. -/
theorem algEquivProdOfArfAddSelf_def (a : R) (hΔ : IsUnit (discr a 1)) :
    algEquivProdOfArfAddSelf a hΔ =
      algEquivProdOfRoots (1 + 2 * a) (-2 * a)
        (by convert hΔ using 1; rw [discr_def]; ring)
        (by rw [arfAdd_def]; ring) (by ring) := by rfl

/-- Evaluation formula for `PaperLib.QuadraticAlgebra.algEquivProdOfArfAddSelf`. -/
@[simp, grind =]
theorem algEquivProdOfArfAddSelf_apply (a : R) (hΔ : IsUnit (discr a 1))
    (z : QuadraticAlgebra R (arfAdd a a) 1) :
    algEquivProdOfArfAddSelf a hΔ z = (z.re + (1 + 2 * a) * z.im, z.re - 2 * a * z.im) := by
  rw [algEquivProdOfArfAddSelf_def, algEquivProdOfRoots_apply]; ext <;> ring

/-- Inverse formula for `PaperLib.QuadraticAlgebra.algEquivProdOfArfAddSelf`. -/
@[simp, grind =]
theorem algEquivProdOfArfAddSelf_symm_apply (a : R) (hΔ : IsUnit (discr a 1)) (p : R × R) :
    (algEquivProdOfArfAddSelf a hΔ).symm p =
      ⟨((1 + 2 * a) * p.2 + 2 * a * p.1) * (hΔ.unit⁻¹ : Rˣ),
        (p.1 - p.2) * (hΔ.unit⁻¹ : Rˣ)⟩ := by
  rw [AlgEquiv.symm_apply_eq, algEquivProdOfArfAddSelf_apply]
  have hinv : (1 + 4 * a) * ((hΔ.unit⁻¹ : Rˣ) : R) = 1 := by
    rw [show (1 + 4 * a : R) = discr a 1 by rw [discr_def]; ring, hΔ.mul_val_inv]
  ext
  · linear_combination -p.1 * hinv
  · linear_combination -p.2 * hinv

/-- Under `PaperLib.QuadraticAlgebra.tensorSelfToProd a 1`, `baerGen a 1 a 1` evaluates to
`(-2 * a, 1 + 2 * a)`. -/
theorem tensorSelfToProd_baerGen_one (a : R) :
    tensorSelfToProd a 1 (baerGen a 1 a 1) =
      (algebraMap R (QuadraticAlgebra R a 1) (-2 * a),
        algebraMap R (QuadraticAlgebra R a 1) (1 + 2 * a)) := by
  rw [baerGen_def, one_smul, one_smul, map_sub, map_add, map_nsmul,
    tensorSelfToProd_tmul, tensorSelfToProd_tmul, tensorSelfToProd_tmul]
  simp only [star_one, mul_one, one_mul, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.smul_mk]
  ext <;> simp; ring

/-- `PaperLib.QuadraticAlgebra.tensorSelfToProd a 1` restricted to
`PaperLib.QuadraticAlgebra.baerCompOneAlgEquiv a a` agrees with the swapped scalar embedding of
`PaperLib.QuadraticAlgebra.algEquivProdOfArfAddSelf a hΔ`. -/
theorem tensorSelfToProd_coe_baerCompOneAlgEquiv (a : R) (hΔ : IsUnit (discr a 1))
    (z : QuadraticAlgebra R (arfAdd a a) 1) :
    tensorSelfToProd a 1
        (baerCompOneAlgEquiv a a z : QuadraticAlgebra R a 1 ⊗[R] QuadraticAlgebra R a 1) =
      (algebraMap R (QuadraticAlgebra R a 1) (algEquivProdOfArfAddSelf a hΔ z).2,
        algebraMap R (QuadraticAlgebra R a 1) (algEquivProdOfArfAddSelf a hΔ z).1) := by
  rw [coe_baerCompOneAlgEquiv_apply]
  change ((tensorSelfToProd a 1).restrictScalars R)
      (z.re • 1 + z.im • baerGen a 1 a 1) = _
  rw [map_add, map_smul, map_smul, map_one]
  change z.re • (1, 1) + z.im • tensorSelfToProd a 1 (baerGen a 1 a 1) = _
  rw [tensorSelfToProd_baerGen_one, algEquivProdOfArfAddSelf_apply]
  ext <;> simp <;> ring

end BaerComposition

/-! ### Concrete sharpness and evaluation examples over `ℤ`, `ℚ`, and `ZMod 2` -/

section Examples

-- Over `ℤ`, `QuadraticAlgebra ℤ 0 1` splits over itself (`discr = 1`), whereas the Gaussian
-- integers `QuadraticAlgebra ℤ (-1) 0` (`discr = -4`) give an injective yet non-bijective
-- `tensorSelfToProd`.
private theorem tensorSelfToProd_int_witness :
    Function.Bijective (tensorSelfToProd (0 : ℤ) 1) ∧
      Function.Injective (tensorSelfToProd (-1 : ℤ) 0) ∧
      ¬ Function.Bijective (tensorSelfToProd (-1 : ℤ) 0) := by
  rw [tensorSelfToProd_bijective_iff, tensorSelfToProd_injective_iff,
    tensorSelfToProd_bijective_iff, discr_def, discr_def]
  exact ⟨by norm_num, IsRegular.of_ne_zero (by norm_num), by norm_num [Int.isUnit_iff]⟩

-- Over `ℚ`, `QuadraticAlgebra ℚ (-1) 0` splits over itself while `QuadraticAlgebra ℚ 0 0` does
-- not; over `ZMod 2`, `QuadraticAlgebra (ZMod 2) 1 1` splits while `QuadraticAlgebra (ZMod 2) 1 0`
-- does not.
private theorem tensorSelfToProd_rat_and_zmod_two_witness :
    (Function.Bijective (tensorSelfToProd (-1 : ℚ) 0) ∧
      ¬ Function.Bijective (tensorSelfToProd (0 : ℚ) 0)) ∧
    (Function.Bijective (tensorSelfToProd (1 : ZMod 2) 1) ∧
      ¬ Function.Bijective (tensorSelfToProd (1 : ZMod 2) 0)) := by
  simp only [tensorSelfToProd_bijective_iff, discr_def]
  exact ⟨by norm_num, by decide⟩

-- Kummer composition covers `tensorStarFixedSubalgebra 2 0 3 0` over `ℤ`, whereas over `ZMod 2`
-- it fails (`ω ⊗ₜ[ZMod 2] 1` is fixed yet outside `(kummerCompHom 1 1).range`), witnessing the
-- sharpness of `IsRegular (2 : R)`.
private theorem kummerCompHom_int_and_zmod_two_witness :
    (kummerCompHom (2 : ℤ) 3).range = tensorStarFixedSubalgebra 2 0 3 0 ∧
      (kummerCompHom (1 : ZMod 2) 1).range ≠ tensorStarFixedSubalgebra 1 0 1 0 := by
  refine ⟨range_kummerCompHom_eq_fixed (IsRegular.of_ne_zero (by norm_num)), fun h ↦ ?_⟩
  have hmem :
      ((ω : QuadraticAlgebra (ZMod 2) 1 0) ⊗ₜ[ZMod 2] (1 : QuadraticAlgebra (ZMod 2) 1 0)) ∈
        tensorStarFixedSubalgebra 1 0 1 0 := by
    rw [mem_tensorStarFixedSubalgebra_iff, tensorStarEquiv_tmul, star_one]
    have hstar : star (ω : QuadraticAlgebra (ZMod 2) 1 0) = ω := by ext <;> decide
    rw [hstar]
  rw [← h, AlgHom.mem_range] at hmem
  rcases hmem with ⟨z, hz⟩
  have hc := congrArg (tensorCoordEquiv (1 : ZMod 2) 0 1 0) hz
  rw [tensorCoordEquiv_kummerCompHom, tensorCoordEquiv_tmul] at hc
  exact zero_ne_one (by simpa using congrArg (fun p ↦ p.1.2) hc : (0 : ZMod 2) = 1)

-- Normalized Arf–Baer composition over `ℤ` (`arfAdd 1 1 = 6`) and `ℚ` (splitting `ω ↦ (3, -2)`),
-- together with `ZMod 2` (`arfAdd 1 1 = 0`, unconditional coverage of the proper fixed subalgebra,
-- and self-splitting `ω ↦ (1, 0)`).
private theorem baerCompOne_int_rat_zmod_two_witness :
    (arfAdd (1 : ℤ) 1 = 6 ∧
      (baerCompHom (1 : ℤ) 1 1 1).range = tensorStarFixedSubalgebra 1 1 1 1) ∧
    (∃ hΔ : IsUnit (discr (1 : ℚ) 1), algEquivProdOfArfAddSelf (1 : ℚ) hΔ ω = (3, -2)) ∧
    (arfAdd (1 : ZMod 2) 1 = 0 ∧
      (baerCompHom (1 : ZMod 2) 1 1 1).range = tensorStarFixedSubalgebra 1 1 1 1 ∧
      (∃ hΔ : IsUnit (discr (1 : ZMod 2) 1),
        algEquivProdOfArfAddSelf (1 : ZMod 2) hΔ ω = (1, 0)) ∧
      ((ω : QuadraticAlgebra (ZMod 2) 1 1) ⊗ₜ[ZMod 2] (1 : QuadraticAlgebra (ZMod 2) 1 1)) ∉
        tensorStarFixedSubalgebra 1 1 1 1) := by
  refine ⟨⟨by rw [arfAdd_def]; norm_num, range_baerCompOneHom_eq_fixed 1 1⟩,
    ⟨by rw [discr_def]; norm_num, by rw [algEquivProdOfArfAddSelf_apply]; norm_num⟩,
    by rw [arfAdd_eq_add_of_char_two]; decide, range_baerCompOneHom_eq_fixed 1 1,
    ⟨by rw [discr_def]; decide, by rw [algEquivProdOfArfAddSelf_apply]; decide⟩, ?_⟩
  rw [mem_tensorStarFixedSubalgebra_coord_iff]
  simp only [tensorCoordEquiv_tmul, re_omega, im_omega, re_one, im_one, mul_one, mul_zero,
    add_zero]
  decide

end Examples

end PaperLib.QuadraticAlgebra
