module

public import TauCeti.Algebra.QuadraticAlgebra.Trichotomy
public import TauCeti.KnotTheory.Khovanov.Frobenius

/-!
# Bar-Natan–Lee Quadratic Frobenius Algebras

This module formalizes Bar-Natan's universal rank-two quadratic Frobenius coalgebra
`QuadraticAlgebra R a b = R[X]/(X² - b X - a)` (`ω ^ 2 = a + b * ω`), Lee's semisimple
deformation `QuadraticAlgebra R 1 0 = R[X]/(X² - 1)` with its diagonal eigenclasses and orthogonal
idempotents, and the algebraic non-isomorphism between reduced quadratic Frobenius algebras and the
nilpotent Khovanov circle algebra `R[ε]`:

1. **Bar-Natan Frobenius coalgebra on `QuadraticAlgebra R a b` (`QuadraticAlgebra.barNatanCounit`,
   `QuadraticAlgebra.barNatanComul`, `QuadraticAlgebra.barNatanCoalgebra`,
   `QuadraticAlgebra.barNatanCoalgEquivDualNumber`)**: the imaginary-coordinate counit
   `ε_{a,b}(x + y ω) = y` and dual comultiplication
   `Δ_{a,b}(x + y ω) = x • (1 ⊗ ω + ω ⊗ 1 - b • (1 ⊗ 1)) + y • (ω ⊗ ω + a • (1 ⊗ 1))`,
   installed as a cocommutative Frobenius `R`-coalgebra in scope `QuadraticAlgebra.BarNatan`,
   together with its nondegenerate associative Frobenius bilinear pairing, dual-basis Kronecker
   orthogonality between `![ω - b, 1]` and `![1, ω]`, the `R`-coalgebra isomorphism
   `QuadraticAlgebra R 0 0 ≃ₗc[R] R[ε]` onto `TauCeti.Khovanov.coalgebra`, and a group-like
   coalgebra witness on `QuadraticAlgebra ℤ 1 0` showing `Coalgebra.IsFrobenius` is
   non-tautological on rank-two free algebras.
2. **Lee algebra eigenclasses, orthogonal idempotents, and non-isomorphism with `R[ε]`
   (`QuadraticAlgebra.leePos`, `QuadraticAlgebra.leeNeg`, `QuadraticAlgebra.leeIdemPos`,
   `QuadraticAlgebra.leeIdemNeg`, `QuadraticAlgebra.isEmpty_ringEquiv_dualNumber`)**: diagonal
   comultiplication `Δ_{1,0}(1 + ω) = (1 + ω) ⊗ (1 + ω)` and
   `Δ_{1,0}(1 - ω) = -(1 - ω) ⊗ (1 - ω)`, normalized orthogonal idempotents when `Invertible 2`,
   emptiness of `R[ε] ≃+* QuadraticAlgebra R a b` and `R[ε] ≃ₐ[R] QuadraticAlgebra R a b` whenever
   `R` is nontrivial and `QuadraticAlgebra R a b` is reduced, and specializations to fields of
   characteristic `≠ 2`, `ℚ`, and `ℤ`, contrasted with `ZMod 2`.

## Main declarations

- `QuadraticAlgebra.barNatanCounit`, `QuadraticAlgebra.barNatanComul`: Bar-Natan counit and
  comultiplication on `QuadraticAlgebra R a b`.
- `QuadraticAlgebra.barNatanCoalgebra`, `QuadraticAlgebra.barNatanIsCocomm`,
  `QuadraticAlgebra.barNatanIsFrobenius`: scoped cocommutative Frobenius coalgebra instances in
  `QuadraticAlgebra.BarNatan`.
- `QuadraticAlgebra.barNatanPairing`, `QuadraticAlgebra.barNatanCounit_dualBasis_mul_basis`,
  `QuadraticAlgebra.barNatan_counit_omega_sub_mul_smul_one_add_counit_smul_omega`: Frobenius
  bilinear pairing and dual-basis expansion on `QuadraticAlgebra R a b`.
- `QuadraticAlgebra.barNatanCoalgEquivDualNumber`: explicit `R`-coalgebra isomorphism
  `QuadraticAlgebra R 0 0 ≃ₗc[R] R[ε]` onto the Khovanov dual-number coalgebra.
- `QuadraticAlgebra.exists_isFrobenius_and_not_isFrobenius_coalgebra_int`: positive and negative
  `Coalgebra.IsFrobenius` witnesses on `QuadraticAlgebra ℤ 1 0`.
- `QuadraticAlgebra.leePos`, `QuadraticAlgebra.leeNeg`, `QuadraticAlgebra.leeIdemPos`,
  `QuadraticAlgebra.leeIdemNeg`: Lee eigenclasses and normalized orthogonal idempotents in
  `QuadraticAlgebra R 1 0`, with diagonal comultiplication identities.
- `QuadraticAlgebra.isEmpty_ringEquiv_dualNumber`,
  `QuadraticAlgebra.isEmpty_algEquiv_dualNumber`,
  `QuadraticAlgebra.isEmpty_algEquiv_dualNumber_of_ne_zero`,
  `QuadraticAlgebra.isEmpty_algEquiv_dualNumber_rat_lee`,
  `QuadraticAlgebra.isEmpty_algEquiv_dualNumber_int_lee`,
  `QuadraticAlgebra.nonempty_algEquiv_dualNumber_zmod_two_lee`: non-isomorphism between `R[ε]` and
  reduced quadratic / Lee algebras, contrasted with characteristic `2`.
-/

public section

open DualNumber TrivSqZeroExt TensorProduct

namespace QuadraticAlgebra

/-! ### 1. Bar-Natan comultiplication, counit, and cocommutative Frobenius coalgebra -/

section LinearMapExt

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {a b : R}

/-- Two `R`-linear maps out of `QuadraticAlgebra R a b` agree whenever they agree on `1` and `ω`. -/
theorem linearMap_ext {f g : QuadraticAlgebra R a b →ₗ[R] M}
    (h1 : f 1 = g 1) (hω : f ω = g ω) : f = g := by
  ext z
  rw [← re_smul_add_im_smul z, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, hω]

end LinearMapExt

section BarNatanCoalgebra

variable {R : Type*} [CommRing R]

/-- The Bar-Natan counit `ε_{a,b} : QuadraticAlgebra R a b →ₗ[R] R` reading off the coefficient of
`ω` (`x + y ω ↦ y`). -/
def barNatanCounit (a b : R) : QuadraticAlgebra R a b →ₗ[R] R :=
  imₗ a b

/-- Defining identity `barNatanCounit a b = imₗ a b`. -/
theorem barNatanCounit_def (a b : R) : barNatanCounit a b = imₗ a b := by
  rfl

/-- Evaluating `barNatanCounit a b` on `z` returns its imaginary coordinate `z.im`. -/
@[simp, grind =]
theorem barNatanCounit_apply (a b : R) (z : QuadraticAlgebra R a b) :
    barNatanCounit a b z = z.im := by
  rfl

/-- The Bar-Natan counit vanishes on `1`. -/
theorem barNatanCounit_one (a b : R) : barNatanCounit a b 1 = 0 := by
  rfl

/-- The Bar-Natan counit evaluates to `1` on the generator `ω`. -/
theorem barNatanCounit_omega (a b : R) : barNatanCounit a b ω = 1 := by
  rfl

/-- The Bar-Natan counit vanishes on scalar elements `algebraMap R (QuadraticAlgebra R a b) r`. -/
theorem barNatanCounit_algebraMap (a b r : R) :
    barNatanCounit a b (algebraMap R (QuadraticAlgebra R a b) r) = 0 := by
  rfl

/-- The Bar-Natan comultiplication
`Δ_{a,b} : QuadraticAlgebra R a b →ₗ[R] QuadraticAlgebra R a b ⊗[R] QuadraticAlgebra R a b`
sending `z = x + y ω` to
`x • (1 ⊗ₜ ω + ω ⊗ₜ 1 - b • (1 ⊗ₜ 1)) + y • (ω ⊗ₜ ω + a • (1 ⊗ₜ 1))`. -/
noncomputable def barNatanComul (a b : R) :
    QuadraticAlgebra R a b →ₗ[R] QuadraticAlgebra R a b ⊗[R] QuadraticAlgebra R a b :=
  (reₗ a b).smulRight (1 ⊗ₜ[R] ω + ω ⊗ₜ[R] 1 - b • (1 ⊗ₜ[R] 1)) +
    (imₗ a b).smulRight (ω ⊗ₜ[R] ω + a • (1 ⊗ₜ[R] 1))

/-- Defining presentation of `barNatanComul` in terms of `reₗ` and `imₗ`. -/
theorem barNatanComul_def (a b : R) :
    barNatanComul a b =
      (reₗ a b).smulRight (1 ⊗ₜ[R] ω + ω ⊗ₜ[R] 1 - b • (1 ⊗ₜ[R] 1)) +
        (imₗ a b).smulRight (ω ⊗ₜ[R] ω + a • (1 ⊗ₜ[R] 1)) := by
  rfl

/-- Coordinate formula for `barNatanComul a b z`. -/
theorem barNatanComul_apply (a b : R) (z : QuadraticAlgebra R a b) :
    barNatanComul a b z =
      z.re • (1 ⊗ₜ[R] ω + ω ⊗ₜ[R] 1 - b • (1 ⊗ₜ[R] 1)) +
        z.im • (ω ⊗ₜ[R] ω + a • (1 ⊗ₜ[R] 1)) := by
  rfl

/-- Bar-Natan comultiplication of `1`: `Δ_{a,b}(1) = 1 ⊗ₜ ω + ω ⊗ₜ 1 - b • (1 ⊗ₜ 1)`. -/
@[simp, grind =]
theorem barNatanComul_one (a b : R) :
    barNatanComul a b 1 = 1 ⊗ₜ[R] ω + ω ⊗ₜ[R] 1 - b • (1 ⊗ₜ[R] 1) := by
  simp [barNatanComul_apply]

/-- Bar-Natan comultiplication of `ω`: `Δ_{a,b}(ω) = ω ⊗ₜ ω + a • (1 ⊗ₜ 1)`. -/
@[simp, grind =]
theorem barNatanComul_omega (a b : R) :
    barNatanComul a b ω = ω ⊗ₜ[R] ω + a • (1 ⊗ₜ[R] 1) := by
  simp [barNatanComul_apply]

/-- Bar-Natan comultiplication of a scalar `algebraMap R _ r`. -/
@[simp, grind =]
theorem barNatanComul_algebraMap (a b r : R) :
    barNatanComul a b (algebraMap R (QuadraticAlgebra R a b) r) =
      r • (1 ⊗ₜ[R] ω + ω ⊗ₜ[R] 1 - b • (1 ⊗ₜ[R] 1)) := by
  simp [barNatanComul_apply]

/-- The Bar-Natan `R`-coalgebra structure on `QuadraticAlgebra R a b` with comultiplication
`barNatanComul a b` and counit `barNatanCounit a b`. Installed as a scoped instance in
`QuadraticAlgebra.BarNatan`. -/
@[instance_reducible]
noncomputable def barNatanCoalgebra (a b : R) :
    Coalgebra R (QuadraticAlgebra R a b) where
  comul := barNatanComul a b
  counit := barNatanCounit a b
  coassoc := by
    refine linearMap_ext ?_ ?_
    · simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        barNatanComul_one, map_sub, map_add, map_smul, LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul, barNatanComul_omega, tmul_sub, sub_tmul, tmul_add, add_tmul,
        assoc_tmul, smul_sub, smul_add, smul_tmul, tmul_smul, smul_smul]
      abel
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        barNatanComul_omega, map_add, map_add, map_smul, map_smul, map_add, map_smul,
        LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        LinearMap.lTensor_tmul, barNatanComul_omega, barNatanComul_one]
      simp only [LinearEquiv.coe_coe, tmul_sub, sub_tmul, tmul_add, add_tmul, map_sub, map_add,
        map_smul, assoc_tmul, smul_sub, smul_add, smul_tmul, tmul_smul, smul_smul]
      abel
  rTensor_counit_comp_comul := by
    refine linearMap_ext ?_ ?_ <;> simp
  lTensor_counit_comp_comul := by
    refine linearMap_ext ?_ ?_ <;> simp

scoped[QuadraticAlgebra.BarNatan] attribute [instance] barNatanCoalgebra

section ScopedCoalgebra

open scoped QuadraticAlgebra.BarNatan

/-- Under `QuadraticAlgebra.BarNatan`, `Coalgebra.comul` on `QuadraticAlgebra R a b` is
`barNatanComul a b`. -/
theorem barNatan_comul_eq (a b : R) :
    Coalgebra.comul (R := R) (A := QuadraticAlgebra R a b) = barNatanComul a b := by
  rfl

/-- Under `QuadraticAlgebra.BarNatan`, `Coalgebra.counit` on `QuadraticAlgebra R a b` is
`barNatanCounit a b`. -/
theorem barNatan_counit_eq (a b : R) :
    Coalgebra.counit (R := R) (A := QuadraticAlgebra R a b) = barNatanCounit a b := by
  rfl

/-- The Bar-Natan comultiplication on `QuadraticAlgebra R a b` is cocommutative. -/
theorem barNatanIsCocomm (a b : R) :
    Coalgebra.IsCocomm R (QuadraticAlgebra R a b) where
  comm_comp_comul := by
    refine linearMap_ext ?_ ?_
    · simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        barNatan_comul_eq, barNatanComul_one, map_sub, map_add, map_smul, comm_tmul]
      rw [add_comm]
    · simp [barNatan_comul_eq]

scoped[QuadraticAlgebra.BarNatan] attribute [instance] barNatanIsCocomm

/-- `QuadraticAlgebra R a b` equipped with `barNatanComul a b` and `barNatanCounit a b` satisfies
the Frobenius coalgebra equations over any commutative ring `R`. -/
theorem barNatanIsFrobenius (a b : R) :
    Coalgebra.IsFrobenius R (QuadraticAlgebra R a b) where
  left_eq_right := by
    have hpt (x y : QuadraticAlgebra R a b) :
        Coalgebra.IsFrobenius.left R (QuadraticAlgebra R a b) (x ⊗ₜ[R] y) =
          Coalgebra.IsFrobenius.right R (QuadraticAlgebra R a b) (x ⊗ₜ[R] y) := by
      rw [← re_smul_add_im_smul x, ← re_smul_add_im_smul y]
      simp only [add_tmul, tmul_add, smul_tmul, tmul_smul, map_add, map_smul]
      have h11 :
          Coalgebra.IsFrobenius.left R (QuadraticAlgebra R a b) (1 ⊗ₜ[R] 1) =
            Coalgebra.IsFrobenius.right R (QuadraticAlgebra R a b) (1 ⊗ₜ[R] 1) := by
        simp [Coalgebra.IsFrobenius.left_def, Coalgebra.IsFrobenius.right_def, barNatan_comul_eq,
          sub_tmul, tmul_sub, add_tmul, tmul_add, smul_tmul, tmul_smul]
      have h1ω :
          Coalgebra.IsFrobenius.left R (QuadraticAlgebra R a b) (1 ⊗ₜ[R] ω) =
            Coalgebra.IsFrobenius.right R (QuadraticAlgebra R a b) (1 ⊗ₜ[R] ω) := by
        simp only [Coalgebra.IsFrobenius.left_def, Coalgebra.IsFrobenius.right_def,
          LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.rTensor_tmul,
          LinearMap.lTensor_tmul, barNatan_comul_eq, barNatanComul_one, barNatanComul_omega,
          sub_tmul, add_tmul, tmul_add, smul_tmul', tmul_smul, map_sub, map_add,
          assoc_tmul, assoc_symm_tmul, LinearMap.mul'_apply, one_mul, mul_one,
          omega_mul_omega_eq_add]
        abel
      have hω1 :
          Coalgebra.IsFrobenius.left R (QuadraticAlgebra R a b) (ω ⊗ₜ[R] 1) =
            Coalgebra.IsFrobenius.right R (QuadraticAlgebra R a b) (ω ⊗ₜ[R] 1) := by
        simp only [Coalgebra.IsFrobenius.left_def, Coalgebra.IsFrobenius.right_def,
          LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.rTensor_tmul,
          LinearMap.lTensor_tmul, barNatan_comul_eq, barNatanComul_omega, barNatanComul_one,
          tmul_sub, add_tmul, tmul_add, smul_tmul', tmul_smul, map_sub, map_add,
          assoc_tmul, assoc_symm_tmul, LinearMap.mul'_apply, mul_one,
          omega_mul_omega_eq_add]
        simp only [smul_tmul]
        abel
      have hωω :
          Coalgebra.IsFrobenius.left R (QuadraticAlgebra R a b) (ω ⊗ₜ[R] ω) =
            Coalgebra.IsFrobenius.right R (QuadraticAlgebra R a b) (ω ⊗ₜ[R] ω) := by
        simp only [Coalgebra.IsFrobenius.left_def, Coalgebra.IsFrobenius.right_def,
          LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.rTensor_tmul,
          LinearMap.lTensor_tmul, barNatan_comul_eq, barNatanComul_omega, add_tmul, tmul_add,
          smul_tmul', tmul_smul, map_add, assoc_tmul, assoc_symm_tmul,
          LinearMap.mul'_apply, one_mul, mul_one, omega_mul_omega_eq_add]
        simp only [smul_tmul, tmul_smul]
        abel
      rw [h11, h1ω, hω1, hωω]
    ext x y
    exact hpt x y

scoped[QuadraticAlgebra.BarNatan] attribute [instance] barNatanIsFrobenius

/-- Explicit right-module Frobenius compatibility on `QuadraticAlgebra R a b`:
`Δ_{a,b}(z * w) = (id ⊗ μ)(assoc(Δ_{a,b}(z) ⊗ w))`. -/
theorem barNatanComul_mul_eq_left (a b : R) (z w : QuadraticAlgebra R a b) :
    barNatanComul a b (z * w) =
      LinearMap.lTensor (QuadraticAlgebra R a b) (LinearMap.mul' R (QuadraticAlgebra R a b))
        ((TensorProduct.assoc R (QuadraticAlgebra R a b) (QuadraticAlgebra R a b)
          (QuadraticAlgebra R a b)) (barNatanComul a b z ⊗ₜ[R] w)) := by
  have h := DFunLike.congr_fun
    (Coalgebra.IsFrobenius.left_eq_comul_comp_mul' (R := R) (A := QuadraticAlgebra R a b))
    (z ⊗ₜ[R] w)
  exact h.symm

/-- Explicit left-module Frobenius compatibility on `QuadraticAlgebra R a b`:
`Δ_{a,b}(z * w) = (μ ⊗ id)(assoc⁻¹(z ⊗ Δ_{a,b}(w)))`. -/
theorem barNatanComul_mul_eq_right (a b : R) (z w : QuadraticAlgebra R a b) :
    barNatanComul a b (z * w) =
      LinearMap.rTensor (QuadraticAlgebra R a b) (LinearMap.mul' R (QuadraticAlgebra R a b))
        ((TensorProduct.assoc R (QuadraticAlgebra R a b) (QuadraticAlgebra R a b)
          (QuadraticAlgebra R a b)).symm (z ⊗ₜ[R] barNatanComul a b w)) := by
  have h := DFunLike.congr_fun
    (Coalgebra.IsFrobenius.right_eq_comul_comp_mul' (R := R) (A := QuadraticAlgebra R a b))
    (z ⊗ₜ[R] w)
  exact h.symm

/-- The symmetric associative Frobenius bilinear pairing `(x, y) ↦ barNatanCounit a b (x * y)` on
`QuadraticAlgebra R a b`. -/
def barNatanPairing (a b : R) : LinearMap.BilinForm R (QuadraticAlgebra R a b) :=
  (LinearMap.mul R (QuadraticAlgebra R a b)).compr₂ (barNatanCounit a b)

/-- Defining formula for `barNatanPairing`. -/
theorem barNatanPairing_def (a b : R) :
    barNatanPairing a b =
      (LinearMap.mul R (QuadraticAlgebra R a b)).compr₂ (barNatanCounit a b) := by
  rfl

/-- Evaluating `barNatanPairing a b` on `(x, y)` gives `barNatanCounit a b (x * y)`. -/
@[simp, grind =]
theorem barNatanPairing_apply (a b : R) (x y : QuadraticAlgebra R a b) :
    barNatanPairing a b x y = barNatanCounit a b (x * y) := by
  rfl

/-- Explicit coordinate expansion of `barNatanPairing a b x y`. -/
theorem barNatanPairing_eq_coords (a b : R) (x y : QuadraticAlgebra R a b) :
    barNatanPairing a b x y = x.re * y.im + x.im * y.re + b * x.im * y.im := by
  simp

/-- `barNatanPairing a b` is symmetric. -/
theorem barNatanPairing_isSymm (a b : R) : (barNatanPairing a b).IsSymm :=
  ⟨fun x y ↦ by rw [barNatanPairing_apply, barNatanPairing_apply, mul_comm]⟩

/-- `barNatanPairing a b` is associative with multiplication (`⟨x * y, z⟩ = ⟨x, y * z⟩`). -/
theorem barNatanPairing_mul_assoc (a b : R) (x y z : QuadraticAlgebra R a b) :
    barNatanPairing a b (x * y) z = barNatanPairing a b x (y * z) := by
  rw [barNatanPairing_apply, barNatanPairing_apply, mul_assoc]

/-- `barNatanPairing a b` is nondegenerate. -/
theorem nondegenerate_barNatanPairing (a b : R) : (barNatanPairing a b).Nondegenerate := by
  rw [barNatanPairing_def, ← barNatan_counit_eq]
  exact Coalgebra.IsFrobenius.nondegenerate_compr₂_mul_counit

/-- `barNatanPairing a b` induces a bijective map to the linear dual. -/
theorem bijective_barNatanPairing (a b : R) : Function.Bijective (barNatanPairing a b) := by
  rw [barNatanPairing_def, ← barNatan_counit_eq]
  exact Coalgebra.IsFrobenius.compr₂_mul_counit_bijective

/-- `barNatanPairing a b` is a perfect bilinear pairing on `QuadraticAlgebra R a b`. -/
instance barNatanPairing_isPerfPair (a b : R) : (barNatanPairing a b).IsPerfPair where
  bijective_left := bijective_barNatanPairing a b
  bijective_right := by
    have hflip : LinearMap.flip (barNatanPairing a b) = barNatanPairing a b := by
      ext x y
      exact (barNatanPairing_isSymm a b).eq y x
    rw [hflip]
    exact bijective_barNatanPairing a b

/-- Dual-basis Kronecker orthogonality for the Bar-Natan Frobenius pairing: the ordered pair
`![ω - algebraMap R _ b, 1]` is dual to `![1, ω]` under `(x, y) ↦ barNatanCounit a b (x * y)`. -/
theorem barNatanCounit_dualBasis_mul_basis (a b : R) (i j : Fin 2) :
    barNatanCounit a b
        (![(ω : QuadraticAlgebra R a b) - algebraMap R _ b, 1] i *
          ![(1 : QuadraticAlgebra R a b), ω] j) =
      if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp

/-- Every element `z : QuadraticAlgebra R a b` expands in the basis `(1, ω)` with coefficients
given by `barNatanCounit a b` paired against the dual basis `(ω - b, 1)`. -/
theorem barNatan_counit_omega_sub_mul_smul_one_add_counit_smul_omega
    (a b : R) (z : QuadraticAlgebra R a b) :
    barNatanCounit a b (((ω : QuadraticAlgebra R a b) - algebraMap R _ b) * z) •
        (1 : QuadraticAlgebra R a b) +
      barNatanCounit a b z • ω = z := by
  ext
  · simp
  · simp

end ScopedCoalgebra

section DualNumberBridge

open scoped TauCeti.Khovanov QuadraticAlgebra.BarNatan

/-- At `(a, b) = (0, 0)`, the canonical `R`-algebra isomorphism
`algEquivDualNumber : QuadraticAlgebra R 0 0 ≃ₐ[R] R[ε]` sending `ω ↦ ε` is an isomorphism of
`R`-coalgebras from the Bar-Natan coalgebra to the Khovanov dual-number coalgebra. -/
noncomputable def barNatanCoalgEquivDualNumber : QuadraticAlgebra R 0 0 ≃ₗc[R] R[ε] where
  __ := (algEquivDualNumber (R := R)).toLinearEquiv
  counit_comp := by
    refine linearMap_ext ?_ ?_ <;> simp [barNatan_counit_eq]
  map_comp_comul := by
    refine linearMap_ext ?_ ?_
    · simp [barNatan_comul_eq]
    · simp [barNatan_comul_eq]

/-- Forward evaluation of `barNatanCoalgEquivDualNumber` agrees with `algEquivDualNumber`. -/
@[simp, grind =]
theorem barNatanCoalgEquivDualNumber_apply (z : QuadraticAlgebra R 0 0) :
    barNatanCoalgEquivDualNumber z = algEquivDualNumber z := by
  rfl

/-- Inverse evaluation of `barNatanCoalgEquivDualNumber` agrees with `algEquivDualNumber.symm`. -/
@[simp, grind =]
theorem barNatanCoalgEquivDualNumber_symm_apply (x : R[ε]) :
    (barNatanCoalgEquivDualNumber (R := R)).symm x = algEquivDualNumber.symm x := by
  rfl

/-- Explicit counit intertwining identity `ε_Kh (algEquivDualNumber z) = barNatanCounit 0 0 z`. -/
theorem khovanov_counit_algEquivDualNumber (z : QuadraticAlgebra R 0 0) :
    Coalgebra.counit (R := R) (algEquivDualNumber z) = barNatanCounit 0 0 z := by
  simp

/-- Explicit comultiplication intertwining identity
`(algEquivDualNumber ⊗ algEquivDualNumber) (barNatanComul 0 0 z) = Δ_Kh (algEquivDualNumber z)`. -/
theorem map_algEquivDualNumber_barNatanComul (z : QuadraticAlgebra R 0 0) :
    TensorProduct.map (algEquivDualNumber (R := R)).toLinearMap
        (algEquivDualNumber (R := R)).toLinearMap (barNatanComul 0 0 z) =
      Coalgebra.comul (R := R) (algEquivDualNumber z) :=
  DFunLike.congr_fun (barNatanCoalgEquivDualNumber (R := R)).map_comp_comul z

end DualNumberBridge

end BarNatanCoalgebra

section NonFrobeniusWitness

private noncomputable def groupLikeComul (R : Type*) [CommRing R] :
    QuadraticAlgebra R 1 0 →ₗ[R] QuadraticAlgebra R 1 0 ⊗[R] QuadraticAlgebra R 1 0 :=
  (reₗ 1 0).smulRight (1 ⊗ₜ[R] 1) + (imₗ 1 0).smulRight (ω ⊗ₜ[R] ω)

private theorem groupLikeComul_one (R : Type*) [CommRing R] :
    groupLikeComul R 1 = 1 ⊗ₜ[R] 1 := by
  simp [groupLikeComul]

private theorem groupLikeComul_omega (R : Type*) [CommRing R] :
    groupLikeComul R ω = ω ⊗ₜ[R] ω := by
  simp [groupLikeComul]

/-- Group-like coalgebra on `QuadraticAlgebra R 1 0` in which `1` and `ω` are group-like elements
(`Δ(x + y ω) = x • (1 ⊗ 1) + y • (ω ⊗ ω)`, `ε(x + y ω) = x + y`). Used to show that
`Coalgebra.IsFrobenius` is non-tautological on rank-two free commutative algebras. -/
@[instance_reducible]
private noncomputable def groupLikeCoalgebra (R : Type*) [CommRing R] :
    Coalgebra R (QuadraticAlgebra R 1 0) where
  comul := groupLikeComul R
  counit := reₗ 1 0 + imₗ 1 0
  coassoc := by
    refine linearMap_ext ?_ ?_ <;> simp [groupLikeComul]
  rTensor_counit_comp_comul := by
    refine linearMap_ext ?_ ?_ <;> simp [groupLikeComul]
  lTensor_counit_comp_comul := by
    refine linearMap_ext ?_ ?_ <;> simp [groupLikeComul]

/-- Over any nontrivial commutative ring `R`, the group-like coalgebra on `QuadraticAlgebra R 1 0`
does not satisfy the Frobenius coalgebra equations. -/
private theorem not_isFrobenius_groupLikeCoalgebra {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ @Coalgebra.IsFrobenius R (QuadraticAlgebra R 1 0) _ _ _ _ _
      (groupLikeCoalgebra R).toCoalgebraStruct := by
  let _ : Coalgebra R (QuadraticAlgebra R 1 0) := groupLikeCoalgebra R
  intro hFrob
  have h1ω := DFunLike.congr_fun hFrob.left_eq_right ((1 : QuadraticAlgebra R 1 0) ⊗ₜ[R] ω)
  have hcomul1 : Coalgebra.comul (R := R) (1 : QuadraticAlgebra R 1 0) = 1 ⊗ₜ[R] 1 :=
    groupLikeComul_one R
  have hcomulω : Coalgebra.comul (R := R) (ω : QuadraticAlgebra R 1 0) = ω ⊗ₜ[R] ω :=
    groupLikeComul_omega R
  have hleft :
      Coalgebra.IsFrobenius.left R (QuadraticAlgebra R 1 0) (1 ⊗ₜ[R] ω) = 1 ⊗ₜ[R] ω := by
    simp [Coalgebra.IsFrobenius.left_def, hcomul1]
  have hright :
      Coalgebra.IsFrobenius.right R (QuadraticAlgebra R 1 0) (1 ⊗ₜ[R] ω) = ω ⊗ₜ[R] ω := by
    simp [Coalgebra.IsFrobenius.right_def, hcomulω]
  rw [hleft, hright] at h1ω
  have hproj := congrArg
    (fun t ↦ TensorProduct.lid R R (TensorProduct.map (reₗ (R := R) 1 0) (imₗ (R := R) 1 0) t))
    h1ω
  simp at hproj

/-- Non-vacuity and non-tautology witness on `QuadraticAlgebra ℤ 1 0`: the rank-two free `ℤ`-algebra
`ℤ[X]/(X² - 1)` admits both a Frobenius `ℤ`-coalgebra structure (the Bar-Natan TQFT coalgebra) and
a non-Frobenius `ℤ`-coalgebra structure (the group-ring coalgebra). -/
theorem exists_isFrobenius_and_not_isFrobenius_coalgebra_int :
    (∃ c : Coalgebra ℤ (QuadraticAlgebra ℤ 1 0),
      @Coalgebra.IsFrobenius ℤ (QuadraticAlgebra ℤ 1 0) _ _ _ _ _ c.toCoalgebraStruct) ∧
    (∃ c : Coalgebra ℤ (QuadraticAlgebra ℤ 1 0),
      ¬ @Coalgebra.IsFrobenius ℤ (QuadraticAlgebra ℤ 1 0) _ _ _ _ _ c.toCoalgebraStruct) :=
  ⟨⟨barNatanCoalgebra 1 0, barNatanIsFrobenius 1 0⟩,
    ⟨groupLikeCoalgebra ℤ, not_isFrobenius_groupLikeCoalgebra⟩⟩

end NonFrobeniusWitness

/-! ### 2. Lee algebra `QuadraticAlgebra R 1 0`, diagonal eigenclasses, and non-isomorphism -/

section LeeEigenclasses

variable (R : Type*) [CommRing R]

/-- The positive unnormalized Lee eigenclass `1 + ω` in `QuadraticAlgebra R 1 0 = R[X]/(X² - 1)`. -/
def leePos : QuadraticAlgebra R 1 0 :=
  1 + ω

/-- Defining equation `leePos R = 1 + ω`. -/
theorem leePos_def : leePos R = 1 + ω := by
  rfl

/-- The negative unnormalized Lee eigenclass `1 - ω` in `QuadraticAlgebra R 1 0 = R[X]/(X² - 1)`. -/
def leeNeg : QuadraticAlgebra R 1 0 :=
  1 - ω

/-- Defining equation `leeNeg R = 1 - ω`. -/
theorem leeNeg_def : leeNeg R = 1 - ω := by
  rfl

variable {R}

/-- Real coordinate of `leePos R`. -/
@[simp, grind =]
theorem re_leePos : (leePos R).re = 1 := by
  simp [leePos_def]

/-- Imaginary coordinate of `leePos R`. -/
@[simp, grind =]
theorem im_leePos : (leePos R).im = 1 := by
  simp [leePos_def]

/-- Real coordinate of `leeNeg R`. -/
@[simp, grind =]
theorem re_leeNeg : (leeNeg R).re = 1 := by
  simp [leeNeg_def]

/-- Imaginary coordinate of `leeNeg R`. -/
@[simp, grind =]
theorem im_leeNeg : (leeNeg R).im = -1 := by
  simp [leeNeg_def]

/-- Conjugation sends `leePos R` to `leeNeg R`. -/
@[simp, grind =]
theorem star_leePos : star (leePos R) = leeNeg R := by
  ext <;> simp

/-- Conjugation sends `leeNeg R` to `leePos R`. -/
@[simp, grind =]
theorem star_leeNeg : star (leeNeg R) = leePos R := by
  ext <;> simp

/-- `ω` acts on `leePos R` with eigenvalue `+1`. -/
@[simp, grind =]
theorem omega_mul_leePos : (ω : QuadraticAlgebra R 1 0) * leePos R = leePos R := by
  ext <;> simp

/-- `ω` acts on `leePos R` from the right with eigenvalue `+1`. -/
@[simp, grind =]
theorem leePos_mul_omega : leePos R * (ω : QuadraticAlgebra R 1 0) = leePos R := by
  rw [mul_comm, omega_mul_leePos]

/-- `ω` acts on `leeNeg R` with eigenvalue `-1`. -/
@[simp, grind =]
theorem omega_mul_leeNeg : (ω : QuadraticAlgebra R 1 0) * leeNeg R = -leeNeg R := by
  ext <;> simp

/-- `ω` acts on `leeNeg R` from the right with eigenvalue `-1`. -/
@[simp, grind =]
theorem leeNeg_mul_omega : leeNeg R * (ω : QuadraticAlgebra R 1 0) = -leeNeg R := by
  rw [mul_comm, omega_mul_leeNeg]

/-- The Lee eigenclasses `leePos R` and `leeNeg R` are orthogonal (`(1 + ω)(1 - ω) = 0`). -/
@[simp, grind =]
theorem leePos_mul_leeNeg : leePos R * leeNeg R = 0 := by
  ext <;> simp

/-- Reversed orthogonality `(1 - ω)(1 + ω) = 0`. -/
@[simp, grind =]
theorem leeNeg_mul_leePos : leeNeg R * leePos R = 0 := by
  rw [mul_comm, leePos_mul_leeNeg]

/-- Self-multiplication `(1 + ω) * (1 + ω) = 2 • (1 + ω)` in the Lee algebra. -/
theorem leePos_mul_self : leePos R * leePos R = (2 : R) • leePos R := by
  ext <;> simp <;> ring

/-- Square identity `leePos R ^ 2 = 2 • leePos R` in the Lee algebra. -/
theorem leePos_sq : leePos R ^ 2 = (2 : R) • leePos R := by
  rw [sq, leePos_mul_self]

/-- Self-multiplication `(1 - ω) * (1 - ω) = 2 • (1 - ω)` in the Lee algebra. -/
theorem leeNeg_mul_self : leeNeg R * leeNeg R = (2 : R) • leeNeg R := by
  ext <;> simp <;> ring

/-- Square identity `leeNeg R ^ 2 = 2 • leeNeg R` in the Lee algebra. -/
theorem leeNeg_sq : leeNeg R ^ 2 = (2 : R) • leeNeg R := by
  rw [sq, leeNeg_mul_self]

/-- Sum decomposition `leePos R + leeNeg R = 2`. -/
@[simp, grind =]
theorem leePos_add_leeNeg : leePos R + leeNeg R = 2 := by
  ext
  · simp [one_add_one_eq_two]
  · simp

/-- Difference decomposition `leePos R - leeNeg R = 2 • ω`. -/
theorem leePos_sub_leeNeg : leePos R - leeNeg R = (2 : R) • (ω : QuadraticAlgebra R 1 0) := by
  ext <;> simp [one_add_one_eq_two]

/-- Diagonal Bar-Natan comultiplication of `leePos R`:
`Δ_{1,0}(1 + ω) = (1 + ω) ⊗ₜ (1 + ω)`. -/
@[simp, grind =]
theorem barNatanComul_leePos :
    barNatanComul 1 0 (leePos R) = leePos R ⊗ₜ[R] leePos R := by
  rw [leePos_def, map_add, barNatanComul_one, barNatanComul_omega]
  simp only [zero_smul, sub_zero, one_smul, add_tmul, tmul_add]
  abel

/-- Diagonal Bar-Natan comultiplication of `leeNeg R`:
`Δ_{1,0}(1 - ω) = -((1 - ω) ⊗ₜ (1 - ω))`. -/
@[simp, grind =]
theorem barNatanComul_leeNeg :
    barNatanComul 1 0 (leeNeg R) = -(leeNeg R ⊗ₜ[R] leeNeg R) := by
  rw [leeNeg_def, map_sub, barNatanComul_one, barNatanComul_omega]
  simp only [zero_smul, sub_zero, one_smul, sub_tmul, tmul_sub]
  abel

/-- The Bar-Natan counit evaluates to `1` on `leePos R`. -/
theorem barNatanCounit_leePos : barNatanCounit 1 0 (leePos R) = 1 := by
  simp

/-- The Bar-Natan counit evaluates to `-1` on `leeNeg R`. -/
theorem barNatanCounit_leeNeg : barNatanCounit 1 0 (leeNeg R) = -1 := by
  simp

end LeeEigenclasses

section LeeIdempotents

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- The positive normalized Lee idempotent `(1 + ω) / 2 = ⅟2 • leePos R` in
`QuadraticAlgebra R 1 0` when `2` is invertible in `R`. -/
def leeIdemPos : QuadraticAlgebra R 1 0 :=
  ⅟(2 : R) • leePos R

/-- Defining equation `leeIdemPos R = ⅟2 • leePos R`. -/
theorem leeIdemPos_def : leeIdemPos R = ⅟(2 : R) • leePos R := by
  rfl

/-- The negative normalized Lee idempotent `(1 - ω) / 2 = ⅟2 • leeNeg R` in
`QuadraticAlgebra R 1 0` when `2` is invertible in `R`. -/
def leeIdemNeg : QuadraticAlgebra R 1 0 :=
  ⅟(2 : R) • leeNeg R

/-- Defining equation `leeIdemNeg R = ⅟2 • leeNeg R`. -/
theorem leeIdemNeg_def : leeIdemNeg R = ⅟(2 : R) • leeNeg R := by
  rfl

variable {R}

/-- Real coordinate of `leeIdemPos R`. -/
@[simp, grind =]
theorem re_leeIdemPos : (leeIdemPos R).re = ⅟(2 : R) := by
  simp [leeIdemPos_def]

/-- Imaginary coordinate of `leeIdemPos R`. -/
@[simp, grind =]
theorem im_leeIdemPos : (leeIdemPos R).im = ⅟(2 : R) := by
  simp [leeIdemPos_def]

/-- Real coordinate of `leeIdemNeg R`. -/
@[simp, grind =]
theorem re_leeIdemNeg : (leeIdemNeg R).re = ⅟(2 : R) := by
  simp [leeIdemNeg_def]

/-- Imaginary coordinate of `leeIdemNeg R`. -/
@[simp, grind =]
theorem im_leeIdemNeg : (leeIdemNeg R).im = -⅟(2 : R) := by
  simp [leeIdemNeg_def]

/-- `leeIdemPos R` is an idempotent element of `QuadraticAlgebra R 1 0`. -/
theorem isIdempotentElem_leeIdemPos : IsIdempotentElem (leeIdemPos R) := by
  rw [IsIdempotentElem, leeIdemPos_def, smul_mul_smul_comm, leePos_mul_self, ← mul_smul,
    mul_assoc, invOf_mul_self, mul_one]

/-- `leeIdemNeg R` is an idempotent element of `QuadraticAlgebra R 1 0`. -/
theorem isIdempotentElem_leeIdemNeg : IsIdempotentElem (leeIdemNeg R) := by
  rw [IsIdempotentElem, leeIdemNeg_def, smul_mul_smul_comm, leeNeg_mul_self, ← mul_smul,
    mul_assoc, invOf_mul_self, mul_one]

/-- Idempotent self-multiplication `leeIdemPos R * leeIdemPos R = leeIdemPos R`. -/
@[simp, grind =]
theorem leeIdemPos_mul_self : leeIdemPos R * leeIdemPos R = leeIdemPos R :=
  isIdempotentElem_leeIdemPos

/-- Idempotent self-multiplication `leeIdemNeg R * leeIdemNeg R = leeIdemNeg R`. -/
@[simp, grind =]
theorem leeIdemNeg_mul_self : leeIdemNeg R * leeIdemNeg R = leeIdemNeg R :=
  isIdempotentElem_leeIdemNeg

/-- Square identity `leeIdemPos R ^ 2 = leeIdemPos R`. -/
@[simp, grind =]
theorem leeIdemPos_sq : leeIdemPos R ^ 2 = leeIdemPos R := by
  rw [sq, leeIdemPos_mul_self]

/-- Square identity `leeIdemNeg R ^ 2 = leeIdemNeg R`. -/
@[simp, grind =]
theorem leeIdemNeg_sq : leeIdemNeg R ^ 2 = leeIdemNeg R := by
  rw [sq, leeIdemNeg_mul_self]

/-- Complete orthogonal idempotent decomposition `leeIdemPos R + leeIdemNeg R = 1`. -/
@[simp, grind =]
theorem leeIdemPos_add_leeIdemNeg : leeIdemPos R + leeIdemNeg R = 1 := by
  rw [leeIdemPos_def, leeIdemNeg_def, ← smul_add, leePos_add_leeNeg]
  ext <;> simp

/-- Orthogonality `leeIdemPos R * leeIdemNeg R = 0`. -/
@[simp, grind =]
theorem leeIdemPos_mul_leeIdemNeg : leeIdemPos R * leeIdemNeg R = 0 := by
  rw [leeIdemPos_def, leeIdemNeg_def, smul_mul_smul_comm, leePos_mul_leeNeg, smul_zero]

/-- Reversed orthogonality `leeIdemNeg R * leeIdemPos R = 0`. -/
@[simp, grind =]
theorem leeIdemNeg_mul_leeIdemPos : leeIdemNeg R * leeIdemPos R = 0 := by
  rw [mul_comm, leeIdemPos_mul_leeIdemNeg]

/-- Diagonal Bar-Natan comultiplication of the normalized positive Lee idempotent:
`Δ_{1,0}(leeIdemPos R) = 2 • (leeIdemPos R ⊗ₜ leeIdemPos R)`. -/
@[simp, grind =]
theorem barNatanComul_leeIdemPos :
    barNatanComul 1 0 (leeIdemPos R) = (2 : R) • (leeIdemPos R ⊗ₜ[R] leeIdemPos R) := by
  rw [leeIdemPos_def, map_smul, barNatanComul_leePos, tmul_smul, smul_tmul',
    smul_smul, mul_invOf_self, one_smul]

/-- Diagonal Bar-Natan comultiplication of the normalized negative Lee idempotent:
`Δ_{1,0}(leeIdemNeg R) = -((2 : R) • (leeIdemNeg R ⊗ₜ leeIdemNeg R))`. -/
@[simp, grind =]
theorem barNatanComul_leeIdemNeg :
    barNatanComul 1 0 (leeIdemNeg R) = -((2 : R) • (leeIdemNeg R ⊗ₜ[R] leeIdemNeg R)) := by
  rw [leeIdemNeg_def, map_smul, barNatanComul_leeNeg, smul_neg, tmul_smul, smul_tmul',
    smul_smul, mul_invOf_self, one_smul]

end LeeIdempotents

section LeeNonIsomorphism

/-- Over any nontrivial commutative ring `R`, if `QuadraticAlgebra R a b` is reduced, there exists
no ring isomorphism between the nilpotent Khovanov dual-number ring `R[ε]` and
`QuadraticAlgebra R a b`. -/
theorem isEmpty_ringEquiv_dualNumber {R : Type*} [CommRing R] [Nontrivial R] {a b : R}
    [IsReduced (QuadraticAlgebra R a b)] :
    IsEmpty (R[ε] ≃+* QuadraticAlgebra R a b) :=
  ⟨fun e ↦ DualNumber.not_isReduced (isReduced_of_injective e e.injective)⟩

/-- Over any nontrivial commutative ring `R`, if `QuadraticAlgebra R a b` is reduced, there exists
no `R`-algebra isomorphism between `R[ε]` and `QuadraticAlgebra R a b`. -/
theorem isEmpty_algEquiv_dualNumber {R : Type*} [CommRing R] [Nontrivial R] {a b : R}
    [IsReduced (QuadraticAlgebra R a b)] :
    IsEmpty (R[ε] ≃ₐ[R] QuadraticAlgebra R a b) :=
  ⟨fun e ↦ isEmpty_ringEquiv_dualNumber.false e.toRingEquiv⟩

/-- Over a reduced commutative ring `R` in which `2` is left-regular, the Lee algebra
`QuadraticAlgebra R 1 0` is reduced (as `z ↦ (z.re + z.im, z.re - z.im)` embeds it into `R × R`). -/
theorem isReduced_lee_of_isLeftRegular_two {R : Type*} [CommRing R] [IsReduced R]
    (h2 : IsLeftRegular (2 : R)) : IsReduced (QuadraticAlgebra R 1 0) := by
  let f : QuadraticAlgebra R 1 0 →ₐ[R] R × R :=
    (lift ⟨1, by simp⟩).prod (lift ⟨-1, by simp⟩)
  refine isReduced_of_injective f fun z w hzw ↦ ?_
  have h1 : z.re + z.im = w.re + w.im := by simpa [f] using congrArg Prod.fst hzw
  have h2' : z.re - z.im = w.re - w.im := by simpa [f, sub_eq_add_neg] using congrArg Prod.snd hzw
  ext
  · exact h2 (by linear_combination h1 + h2')
  · exact h2 (by linear_combination h1 - h2')

/-- Over any field `K` of characteristic `≠ 2` and any `a ≠ 0`, `QuadraticAlgebra K a 0` is not
ring-isomorphic to the Khovanov dual-number algebra `K[ε]`. -/
theorem isEmpty_ringEquiv_dualNumber_of_ne_zero {K : Type*} [Field K] {a : K}
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) : IsEmpty (K[ε] ≃+* QuadraticAlgebra K a 0) := by
  have : NeZero (2 : K) := ⟨h2⟩
  have : IsReduced (QuadraticAlgebra K a 0) := by
    by_cases hsq : IsSquare a
    · obtain ⟨e⟩ := nonempty_algEquiv_prod_iff.mpr ⟨hsq, ha⟩
      exact isReduced_of_injective e e.injective
    · have : Fact (¬ IsSquare a) := ⟨hsq⟩
      infer_instance
  exact isEmpty_ringEquiv_dualNumber

/-- Over any field `K` of characteristic `≠ 2` and any `a ≠ 0`, `QuadraticAlgebra K a 0` is not
`K`-algebra isomorphic to the Khovanov dual-number algebra `K[ε]`. -/
theorem isEmpty_algEquiv_dualNumber_of_ne_zero {K : Type*} [Field K] {a : K}
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) : IsEmpty (K[ε] ≃ₐ[K] QuadraticAlgebra K a 0) :=
  ⟨fun e ↦ (isEmpty_ringEquiv_dualNumber_of_ne_zero h2 ha).false e.toRingEquiv⟩

/-- The rational Lee algebra `QuadraticAlgebra ℚ 1 0` is not `ℚ`-algebra isomorphic to `ℚ[ε]`. -/
theorem isEmpty_algEquiv_dualNumber_rat_lee :
    IsEmpty (ℚ[ε] ≃ₐ[ℚ] QuadraticAlgebra ℚ 1 0) :=
  isEmpty_algEquiv_dualNumber_of_ne_zero two_ne_zero one_ne_zero

/-- The integral Lee algebra `QuadraticAlgebra ℤ 1 0` is not ring-isomorphic to `ℤ[ε]`. -/
theorem isEmpty_ringEquiv_dualNumber_int_lee :
    IsEmpty (ℤ[ε] ≃+* QuadraticAlgebra ℤ 1 0) := by
  have : IsReduced (QuadraticAlgebra ℤ 1 0) :=
    isReduced_lee_of_isLeftRegular_two (fun x y hxy ↦ mul_left_cancel₀ (by decide) hxy)
  exact isEmpty_ringEquiv_dualNumber

/-- The integral Lee algebra `QuadraticAlgebra ℤ 1 0` is not `ℤ`-algebra isomorphic to `ℤ[ε]`. -/
theorem isEmpty_algEquiv_dualNumber_int_lee :
    IsEmpty (ℤ[ε] ≃ₐ[ℤ] QuadraticAlgebra ℤ 1 0) :=
  ⟨fun e ↦ isEmpty_ringEquiv_dualNumber_int_lee.false e.toRingEquiv⟩

/-- Sharpness in characteristic `2`: over `ZMod 2`, `(ZMod 2)[ε]` *is* `ZMod 2`-algebra isomorphic
to the mod-`2` Lee algebra `QuadraticAlgebra (ZMod 2) 1 0 = 𝔽₂[X]/(X² - 1) = 𝔽₂[X]/((X - 1)²)`. -/
theorem nonempty_algEquiv_dualNumber_zmod_two_lee :
    Nonempty ((ZMod 2)[ε] ≃ₐ[ZMod 2] QuadraticAlgebra (ZMod 2) 1 0) :=
  ⟨(algEquivDualNumberOfDoubleRoot (1 : ZMod 2) (by decide) (by decide)).symm⟩

end LeeNonIsomorphism

end QuadraticAlgebra

