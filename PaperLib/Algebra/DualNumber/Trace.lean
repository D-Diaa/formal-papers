module

public import PaperLib.Algebra.QuadraticAlgebra.Frobenius
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.Algebra.DualNumber.Trace
public import TauCeti.Algebra.QuadraticAlgebra.DualNumber

import Mathlib.RingTheory.DualNumber

/-!
# Explicit Frobenius Duality, Dual Basis, Casimir Element, and Self-Orthogonality on Dual Numbers

This module extends `TauCeti.Algebra.DualNumber.Trace` (which constructs the symmetric associative
perfect Frobenius pairing `TauCeti.dualNumberTracePairing` sending `(x, y)` to `(x * y).snd`) with
explicit duality formulas, basis transport, Frobenius Casimir structure, isotropic submodule
identities over any commutative semiring `R`, and an exact comparison with the Frobenius theory of
`QuadraticAlgebra R 0 0` over any commutative ring `R`:

1. **Explicit Frobenius self-duality (`DualNumber.frobeniusDualEquiv`)**: constructive inverse
   formula `f ↦ inl (f ε) + inr (f 1)` for `R[ε] ≃ₗ[R] Module.Dual R R[ε]`, bridge to Mathlib's
   non-constructive `LinearMap.toPerfPair`, and coordinate/functional reconstruction identities.
   Unlike `QuadraticAlgebra.traceDualEquiv` (which uses the endomorphism trace pairing
   `(x, y) ↦ trace (x * y)` and requires `IsUnit (discr a b)` over a commutative ring — failing
   identically for `R[ε] ≃ₐ[R] QuadraticAlgebra R 0 0` since `discr 0 0 = 0`),
   `DualNumber.frobeniusDualEquiv` uses the infinitesimal-coordinate Frobenius pairing
   `TauCeti.dualNumberTracePairing` and holds unconditionally over every commutative semiring `R`.
2. **Pairing-dual basis (`DualNumber.dualTraceBasis`)**: the swapped basis `(ε, 1)` dual to
   `TauCeti.dualNumberBasis R = (1, ε)` under `dualNumberTracePairing`, identifying
   `frobeniusDualEquiv ∘ dualTraceBasis` with `(dualNumberBasis R).dualBasis` and factoring
   `(dualNumberBasis R).toDualEquiv`.
3. **Frobenius Casimir element (`DualNumber.casimir`)**: the symmetric Casimir tensor
   `c = 1 ⊗ₜ ε + ε ⊗ₜ 1 ∈ R[ε] ⊗[R] R[ε]`, its `R[ε]`-bimodule centrality
   `(z ⊗ 1) c = (1 ⊗ z) c`, counit-comultiplication (snake) identities under `TensorProduct.lid`
   and `TensorProduct.rid`, tensor-algebra powers `c * c = 2 • (ε ⊗ₜ ε)` and `c ^ 3 = 0`, and
   non-separability (`μ(c) = 2 • ε` is nilpotent of square zero and `μ(c) ≠ 1` when `Nontrivial R`).
4. **Lagrangian self-orthogonality**: both `ker fstHom = R · ε` (the scalar-restricted ideal
   `(Ideal.span {ε}).restrictScalars R`) and `ker sndHom = R · 1` equal their own orthogonal
   complements under `dualNumberTracePairing`.
5. **Comparison with `QuadraticAlgebra.Frobenius`**: over any commutative ring `R`, transport along
   `QuadraticAlgebra.algEquivDualNumber : QuadraticAlgebra R 0 0 ≃ₐ[R] R[ε]` identifies
   `TauCeti.dualNumberTracePairing`, `DualNumber.frobeniusDualEquiv`, `DualNumber.dualTraceBasis`,
   and `DualNumber.casimir` with `QuadraticAlgebra.imPairing 0 0`,
   `QuadraticAlgebra.imDualEquiv 0 0`, `QuadraticAlgebra.imDualBasis 0 0`, and
   `QuadraticAlgebra.imCasimir 0 0`, while over any nontrivial commutative ring `R` the
   endomorphism trace pairing `QuadraticAlgebra.tracePairing 0 0` is neither Frobenius nor perfect
   (`discr 0 0 = 0` is never a unit), distinguishing `DualNumber.frobeniusDualEquiv` sharply from
   `QuadraticAlgebra.traceDualEquiv`.

## Main declarations

* `DualNumber.frobeniusDualEquiv`: explicit `R`-linear equivalence `R[ε] ≃ₗ[R] Module.Dual R R[ε]`
  induced by `TauCeti.dualNumberTracePairing R`, with inverse `f ↦ inl (f ε) + inr (f 1)`.
* `DualNumber.frobeniusDualEquiv_eq_toPerfPair`, `DualNumber.eq_tracePairing_smul_add`,
  `DualNumber.dual_eq_apply_smul_frobeniusDualEquiv`: agreement with `LinearMap.toPerfPair` and
  reconstruction formulas in `R[ε]` and `Module.Dual R R[ε]`.
* `DualNumber.dualTraceBasis`, `DualNumber.dualNumberTracePairing_basis_dualTraceBasis`,
  `DualNumber.frobeniusDualEquiv_dualTraceBasis`,
  `DualNumber.basis_equiv_dualTraceBasis_trans_frobeniusDualEquiv`: the Frobenius-dual basis
  `(ε, 1)` and its compatibility with `dualBasis` and `toDualEquiv`.
* `DualNumber.casimir`, `DualNumber.comm_casimir`,
  `DualNumber.rTensor_mulLeft_casimir_eq_lTensor`,
  `DualNumber.lid_rTensor_tracePairing_casimir`, `DualNumber.rid_lTensor_tracePairing_casimir`,
  `DualNumber.casimir_sq`, `DualNumber.casimir_pow_three`, `DualNumber.mul'_casimir`,
  `DualNumber.isNilpotent_mul'_casimir`, `DualNumber.mul'_casimir_ne_one`: Casimir symmetry,
  centrality, snake identities, tensor-algebra nilpotency, and failure of separability.
* `DualNumber.orthogonal_ker_fstHom_eq_self`, `DualNumber.orthogonal_ker_sndHom_eq_self`,
  `DualNumber.orthogonal_span_eps_eq_self`,
  `DualNumber.setOf_forall_mem_span_eps_tracePairing_eq_zero`: self-orthogonality of `(ε)` and the
  scalar subalgebra.
* `DualNumber.dualNumberTracePairing_algEquivDualNumber`,
  `DualNumber.frobeniusDualEquiv_algEquivDualNumber`,
  `DualNumber.frobeniusDualEquiv_eq_trans_imDualEquiv`,
  `DualNumber.algEquivDualNumber_imDualBasis`, `DualNumber.map_imCasimir_eq_casimir`,
  `DualNumber.not_isPerfPair_quadraticAlgebra_tracePairing_zero`: exact identification with the
  imaginary-part Frobenius structure on `QuadraticAlgebra R 0 0` and contrast with the degenerate
  endomorphism trace pairing `QuadraticAlgebra.tracePairing 0 0`.
* `DualNumber.exists_mem_and_not_mem_orthogonal_span_eps_int`,
  `DualNumber.casimir_frob_not_separable_int`: concrete witnesses over `ℤ[ε]`.
-/

public section

universe u

open scoped TensorProduct
open TrivSqZeroExt

namespace DualNumber

section FrobeniusDualEquiv

variable (R : Type u) [CommSemiring R]

/-- Explicit `R`-linear self-duality `R[ε] ≃ₗ[R] Module.Dual R R[ε]` induced by the Frobenius
infinitesimal-coordinate pairing `TauCeti.dualNumberTracePairing R`, with explicit inverse
`f ↦ inl (f ε) + inr (f 1)`.

Over a commutative ring `R`, this coincides via `QuadraticAlgebra.algEquivDualNumber` with
`QuadraticAlgebra.imDualEquiv (0 : R) 0`, and is mathematically distinct from the endomorphism
trace duality `QuadraticAlgebra.traceDualEquiv` (which requires `IsUnit (discr a b)` and fails
for `QuadraticAlgebra R 0 0` over every nontrivial ring). -/
noncomputable def frobeniusDualEquiv : R[ε] ≃ₗ[R] Module.Dual R R[ε] :=
  LinearEquiv.ofLinearMap
    (TauCeti.dualNumberTracePairing R)
    { toFun := fun f ↦ inl (f ε) + inr (f 1)
      map_add' := fun f g ↦ by ext <;> simp
      map_smul' := fun r f ↦ by ext <;> simp }
    (LinearMap.ext fun f ↦ LinearMap.ext fun y ↦ by
      have hy : y.fst • (1 : R[ε]) + y.snd • (ε : R[ε]) = y := by ext <;> simp
      calc
        TauCeti.dualNumberTracePairing R (inl (f ε) + inr (f 1)) y
            = y.fst * f 1 + y.snd * f ε := by
              rw [TauCeti.dualNumberTracePairing_apply]
              simp only [fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add]
              ring
        _ = f (y.fst • (1 : R[ε]) + y.snd • (ε : R[ε])) := by
              rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        _ = f y := congrArg f hy)
    (LinearMap.ext fun x ↦ by ext <;> simp)

/-- Structural definition of `DualNumber.frobeniusDualEquiv` on elements. -/
theorem frobeniusDualEquiv_def (x : R[ε]) :
    frobeniusDualEquiv R x = TauCeti.dualNumberTracePairing R x :=
  by rfl

/-- Evaluation of `DualNumber.frobeniusDualEquiv` in coordinates. -/
@[simp, grind =]
theorem frobeniusDualEquiv_apply (x y : R[ε]) :
    frobeniusDualEquiv R x y = x.fst * y.snd + x.snd * y.fst :=
  TauCeti.dualNumberTracePairing_apply R x y

/-- Explicit coordinate formula for the inverse of `DualNumber.frobeniusDualEquiv`. -/
theorem frobeniusDualEquiv_symm_apply (f : Module.Dual R R[ε]) :
    (frobeniusDualEquiv R).symm f = inl (f ε) + inr (f 1) :=
  by rfl

/-- Scalar coordinate of `(frobeniusDualEquiv R).symm f`. -/
@[simp, grind =]
theorem fst_frobeniusDualEquiv_symm (f : Module.Dual R R[ε]) :
    ((frobeniusDualEquiv R).symm f).fst = f ε := by
  simp [frobeniusDualEquiv_symm_apply]

/-- Infinitesimal coordinate of `(frobeniusDualEquiv R).symm f`. -/
@[simp, grind =]
theorem snd_frobeniusDualEquiv_symm (f : Module.Dual R R[ε]) :
    ((frobeniusDualEquiv R).symm f).snd = f 1 := by
  simp [frobeniusDualEquiv_symm_apply]

/-- Under `frobeniusDualEquiv`, `1 : R[ε]` corresponds to the infinitesimal coordinate functional
`sndHom R R`. -/
theorem frobeniusDualEquiv_one :
    frobeniusDualEquiv R 1 = sndHom R R := by
  ext y
  simp

/-- Under `frobeniusDualEquiv`, `ε : R[ε]` corresponds to the scalar coordinate functional
`fstHom R R R`. -/
theorem frobeniusDualEquiv_eps :
    frobeniusDualEquiv R ε = (fstHom R R R).toLinearMap := by
  ext y
  simp

/-- `DualNumber.frobeniusDualEquiv` agrees with the non-constructive equivalence
`LinearMap.toPerfPair` attached to `TauCeti.dualNumberTracePairing R`. -/
theorem frobeniusDualEquiv_eq_toPerfPair :
    frobeniusDualEquiv R = (TauCeti.dualNumberTracePairing R).toPerfPair := by
  ext x y
  rfl

/-- Explicit inverse formula for `(TauCeti.dualNumberTracePairing R).toPerfPair`. -/
theorem toPerfPair_dualNumberTracePairing_symm_apply (f : Module.Dual R R[ε]) :
    (TauCeti.dualNumberTracePairing R).toPerfPair.symm f = inl (f ε) + inr (f 1) := by
  rw [← frobeniusDualEquiv_eq_toPerfPair, frobeniusDualEquiv_symm_apply]

variable {R}

/-- Every dual number is reconstructed from its Frobenius trace pairings with `ε` and `1`. -/
theorem eq_tracePairing_smul_add (x : R[ε]) :
    x = TauCeti.dualNumberTracePairing R x ε • (1 : R[ε]) +
      TauCeti.dualNumberTracePairing R x 1 • (ε : R[ε]) := by
  ext <;> simp

/-- Every `R`-linear functional on `R[ε]` decomposes in the Frobenius-dual functionals
`frobeniusDualEquiv R ε` and `frobeniusDualEquiv R 1` with coefficients `f 1` and `f ε`. -/
theorem dual_eq_apply_smul_frobeniusDualEquiv (f : Module.Dual R R[ε]) :
    f = f 1 • frobeniusDualEquiv R ε + f ε • frobeniusDualEquiv R 1 := by
  apply (frobeniusDualEquiv R).symm.injective
  ext <;> simp [mul_comm]

end FrobeniusDualEquiv

section DualTraceBasis

section Semiring

variable (R : Type u) [Semiring R]

/-- The basis `(ε, 1)` of `R[ε]` obtained by swapping the standard basis
`TauCeti.dualNumberBasis R = (1, ε)`; over a commutative semiring this is the basis dual to
`dualNumberBasis R` under `TauCeti.dualNumberTracePairing R`. -/
noncomputable def dualTraceBasis : Module.Basis (Fin 2) R R[ε] :=
  (TauCeti.dualNumberBasis R).reindex (Equiv.swap 0 1)

/-- Structural definition of `DualNumber.dualTraceBasis`. -/
theorem dualTraceBasis_def :
    dualTraceBasis R = (TauCeti.dualNumberBasis R).reindex (Equiv.swap 0 1) :=
  by rfl

/-- Zeroth vector of `DualNumber.dualTraceBasis` is `ε`. -/
@[simp, grind =]
theorem dualTraceBasis_zero : dualTraceBasis R 0 = ε := by
  simp [dualTraceBasis]

/-- First vector of `DualNumber.dualTraceBasis` is `1`. -/
@[simp, grind =]
theorem dualTraceBasis_one : dualTraceBasis R 1 = 1 := by
  simp [dualTraceBasis]

variable {R}

/-- Coordinate `0` in `DualNumber.dualTraceBasis` is the infinitesimal part `snd`. -/
@[simp, grind =]
theorem dualTraceBasis_repr_zero (x : R[ε]) :
    (dualTraceBasis R).repr x 0 = x.snd := by
  simp [dualTraceBasis]

/-- Coordinate `1` in `DualNumber.dualTraceBasis` is the scalar part `fst`. -/
@[simp, grind =]
theorem dualTraceBasis_repr_one (x : R[ε]) :
    (dualTraceBasis R).repr x 1 = x.fst := by
  simp [dualTraceBasis]

end Semiring

section CommSemiring

variable (R : Type u) [CommSemiring R]

/-- Biorthogonality of `TauCeti.dualNumberBasis R = (1, ε)` and `DualNumber.dualTraceBasis R =
(ε, 1)` with respect to `TauCeti.dualNumberTracePairing R`. -/
@[grind =]
theorem dualNumberTracePairing_basis_dualTraceBasis (i j : Fin 2) :
    TauCeti.dualNumberTracePairing R (TauCeti.dualNumberBasis R i) (dualTraceBasis R j) =
      if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp

/-- `DualNumber.frobeniusDualEquiv` carries `dualTraceBasis R` vectorwise to the algebraic dual
basis `(TauCeti.dualNumberBasis R).dualBasis`. -/
theorem frobeniusDualEquiv_dualTraceBasis (i : Fin 2) :
    frobeniusDualEquiv R (dualTraceBasis R i) = (TauCeti.dualNumberBasis R).dualBasis i := by
  ext x
  fin_cases i <;> simp

/-- Transporting `dualTraceBasis R` across `frobeniusDualEquiv R` yields
`(TauCeti.dualNumberBasis R).dualBasis`. -/
theorem map_frobeniusDualEquiv_dualTraceBasis :
    (dualTraceBasis R).map (frobeniusDualEquiv R) = (TauCeti.dualNumberBasis R).dualBasis :=
  DFunLike.ext _ _ fun i ↦ by
    rw [Module.Basis.map_apply, frobeniusDualEquiv_dualTraceBasis]

/-- Composing the basis-swap equivalence `(1, ε) ↦ (ε, 1)` with `frobeniusDualEquiv R` recovers the
basis duality equivalence `(TauCeti.dualNumberBasis R).toDualEquiv`. -/
theorem basis_equiv_dualTraceBasis_trans_frobeniusDualEquiv :
    ((TauCeti.dualNumberBasis R).equiv (dualTraceBasis R) (Equiv.refl (Fin 2))).trans
        (frobeniusDualEquiv R) =
      (TauCeti.dualNumberBasis R).toDualEquiv := by
  apply LinearEquiv.toLinearMap_injective
  refine (TauCeti.dualNumberBasis R).ext fun i ↦ ?_
  simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, Module.Basis.equiv_apply,
    Equiv.refl_apply, frobeniusDualEquiv_dualTraceBasis, Module.Basis.toDualEquiv_apply,
    Module.Basis.coe_toDual_self, Module.Basis.coe_dualBasis]

end CommSemiring

end DualTraceBasis

section Casimir

variable (R : Type u) [CommSemiring R]

/-- The Frobenius Casimir element `c = 1 ⊗ₜ ε + ε ⊗ₜ 1` in `R[ε] ⊗[R] R[ε]` associated to the
biorthogonal pair `((1, ε), (ε, 1))`. -/
noncomputable def casimir : R[ε] ⊗[R] R[ε] :=
  (1 : R[ε]) ⊗ₜ[R] (ε : R[ε]) + (ε : R[ε]) ⊗ₜ[R] (1 : R[ε])

/-- Structural definition of `DualNumber.casimir`. -/
theorem casimir_def :
    casimir R = (1 : R[ε]) ⊗ₜ[R] (ε : R[ε]) + (ε : R[ε]) ⊗ₜ[R] (1 : R[ε]) :=
  by rfl

/-- `DualNumber.casimir` is the canonical sum `∑ i, b i ⊗ₜ b* i` over `Fin 2`. -/
theorem casimir_eq_sum_basis :
    casimir R =
      ∑ i : Fin 2, TauCeti.dualNumberBasis R i ⊗ₜ[R] dualTraceBasis R i := by
  rw [Fin.sum_univ_two]
  simp [casimir_def]

/-- The Frobenius Casimir element is symmetric under `TensorProduct.comm`. -/
@[simp, grind =]
theorem comm_casimir :
    TensorProduct.comm R R[ε] R[ε] (casimir R) = casimir R := by
  rw [casimir_def, map_add, TensorProduct.comm_tmul, TensorProduct.comm_tmul, add_comm]

/-- Left-factor multiplication by `z : R[ε]` on `casimir R` decomposes into `z.fst • casimir R` plus
`z.snd • (ε ⊗ₜ ε)`. -/
theorem rTensor_mulLeft_casimir (z : R[ε]) :
    LinearMap.rTensor R[ε] (LinearMap.mulLeft R z) (casimir R) =
      z.fst • casimir R + z.snd • ((ε : R[ε]) ⊗ₜ[R] (ε : R[ε])) := by
  have hz1 : z * (1 : R[ε]) = z.fst • (1 : R[ε]) + z.snd • (ε : R[ε]) := by ext <;> simp
  have hzε : z * (ε : R[ε]) = z.fst • (ε : R[ε]) := by ext <;> simp
  rw [casimir_def, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
    LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, hz1, hzε, TensorProduct.add_tmul,
    ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', smul_add]
  abel

/-- Right-factor multiplication by `z : R[ε]` on `casimir R` decomposes into `z.fst • casimir R`
plus `z.snd • (ε ⊗ₜ ε)`. -/
theorem lTensor_mulLeft_casimir (z : R[ε]) :
    LinearMap.lTensor R[ε] (LinearMap.mulLeft R z) (casimir R) =
      z.fst • casimir R + z.snd • ((ε : R[ε]) ⊗ₜ[R] (ε : R[ε])) := by
  have hz1 : z * (1 : R[ε]) = z.fst • (1 : R[ε]) + z.snd • (ε : R[ε]) := by ext <;> simp
  have hzε : z * (ε : R[ε]) = z.fst • (ε : R[ε]) := by ext <;> simp
  rw [casimir_def, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
    LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, hz1, hzε, TensorProduct.tmul_add,
    TensorProduct.tmul_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul, smul_add]
  abel

/-- Casimir centrality (`R[ε]`-bimodule invariance): left-factor and right-factor multiplication by
any `z : R[ε]` agree on `casimir R`. -/
theorem rTensor_mulLeft_casimir_eq_lTensor (z : R[ε]) :
    LinearMap.rTensor R[ε] (LinearMap.mulLeft R z) (casimir R) =
      LinearMap.lTensor R[ε] (LinearMap.mulLeft R z) (casimir R) := by
  rw [rTensor_mulLeft_casimir, lTensor_mulLeft_casimir]

/-- Left Frobenius snake identity: pairing the left factor of `casimir R` against `z` via
`dualNumberTracePairing` and applying `TensorProduct.lid` recovers `z`. -/
@[simp]
theorem lid_rTensor_tracePairing_casimir (z : R[ε]) :
    TensorProduct.lid R R[ε]
      (LinearMap.rTensor R[ε] (TauCeti.dualNumberTracePairing R z) (casimir R)) = z := by
  rw [casimir_def, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, map_add,
    TensorProduct.lid_tmul, TensorProduct.lid_tmul]
  ext <;> simp

/-- Right Frobenius snake identity: pairing the right factor of `casimir R` against `z` via
`dualNumberTracePairing` and applying `TensorProduct.rid` recovers `z`. -/
@[simp]
theorem rid_lTensor_tracePairing_casimir (z : R[ε]) :
    TensorProduct.rid R R[ε]
      (LinearMap.lTensor R[ε] (TauCeti.dualNumberTracePairing R z) (casimir R)) = z := by
  rw [casimir_def, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, map_add,
    TensorProduct.rid_tmul, TensorProduct.rid_tmul]
  ext <;> simp

/-- Contracting `casimir R` along multiplication `LinearMap.mul'` yields `2 • ε`. -/
@[simp, grind =]
theorem mul'_casimir :
    LinearMap.mul' R R[ε] (casimir R) = 2 • (ε : R[ε]) := by
  rw [casimir_def, map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, one_mul, mul_one, two_smul]

/-- The contracted Casimir image `LinearMap.mul' R R[ε] (casimir R)` squares to `0`. -/
theorem sq_mul'_casimir :
    (LinearMap.mul' R R[ε] (casimir R)) ^ 2 = 0 := by
  rw [mul'_casimir, sq, two_smul]
  ext <;> simp

/-- The contracted Casimir image `LinearMap.mul' R R[ε] (casimir R)` is nilpotent. -/
theorem isNilpotent_mul'_casimir :
    IsNilpotent (LinearMap.mul' R R[ε] (casimir R)) :=
  ⟨2, sq_mul'_casimir R⟩

/-- Over a nontrivial commutative semiring `R`, `R[ε]` is never Frobenius-separable: contracting
`casimir R` never yields `1`. -/
theorem mul'_casimir_ne_one [Nontrivial R] :
    LinearMap.mul' R R[ε] (casimir R) ≠ 1 := by
  intro h
  have hfst := congrArg TrivSqZeroExt.fst h
  simp [two_smul] at hfst

/-- In the tensor-product algebra `R[ε] ⊗[R] R[ε]`, the square of `casimir R` is `2 • (ε ⊗ₜ ε)`. -/
theorem casimir_sq :
    casimir R * casimir R = 2 • ((ε : R[ε]) ⊗ₜ[R] (ε : R[ε])) := by
  change Algebra.TensorProduct.mul (casimir R) (casimir R) = _
  rw [casimir_def, two_smul]
  simp [eps_mul_eps]

/-- Power-two form of `DualNumber.casimir_sq` in `R[ε] ⊗[R] R[ε]`. -/
theorem casimir_pow_two :
    casimir R ^ 2 = 2 • ((ε : R[ε]) ⊗ₜ[R] (ε : R[ε])) := by
  rw [sq, casimir_sq]

/-- In the tensor-product algebra `R[ε] ⊗[R] R[ε]`, `casimir R` is nilpotent of index at most `3`:
`casimir R ^ 3 = 0`. -/
theorem casimir_pow_three :
    casimir R ^ 3 = 0 := by
  rw [pow_succ, casimir_pow_two, casimir_def, two_smul]
  change Algebra.TensorProduct.mul _ _ = 0
  simp [eps_mul_eps]

end Casimir

section Orthogonal

variable (R : Type u) [CommSemiring R]

private lemma mem_span_eps_iff {z : R[ε]} :
    z ∈ Ideal.span ({ε} : Set R[ε]) ↔ z.fst = 0 := by
  rw [Ideal.mem_span_singleton, fst_eq_zero_iff_eps_dvd]

/-- Membership in the `R`-submodule `(Ideal.span {ε}).restrictScalars R` is vanishing of `fst`. -/
@[grind =]
theorem mem_restrictScalars_span_eps_iff {z : R[ε]} :
    z ∈ (Ideal.span ({ε} : Set R[ε])).restrictScalars R ↔ z.fst = 0 :=
  mem_span_eps_iff R

/-- As an `R`-submodule of `R[ε]`, `Ideal.span {ε}` coincides with `ker (fstHom R R R)`. -/
theorem restrictScalars_span_eps_eq_ker_fstHom :
    (Ideal.span ({ε} : Set R[ε])).restrictScalars R =
      LinearMap.ker (fstHom R R R).toLinearMap := by
  ext z
  simpa using mem_restrictScalars_span_eps_iff R

/-- The infinitesimal submodule `ker (fstHom R R R) = R · ε` is Lagrangian (equal to its own
orthogonal complement) under `TauCeti.dualNumberTracePairing R`. -/
@[simp]
theorem orthogonal_ker_fstHom_eq_self :
    (TauCeti.dualNumberTracePairing R).orthogonal (LinearMap.ker (fstHom R R R).toLinearMap) =
      LinearMap.ker (fstHom R R R).toLinearMap := by
  ext z
  rw [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_ker, AlgHom.toLinearMap_apply,
    fstHom_apply]
  refine ⟨fun hz ↦ ?_, fun hz y hy ↦ ?_⟩
  · have hε : (ε : R[ε]) ∈ LinearMap.ker (fstHom R R R).toLinearMap := by simp
    simpa using hz ε hε
  · have hy' : y.fst = 0 := by simpa using hy
    simp [hy', hz]

/-- The scalar submodule `ker (sndHom R R) = R · 1` is likewise Lagrangian (equal to its own
orthogonal complement) under `TauCeti.dualNumberTracePairing R`. -/
@[simp]
theorem orthogonal_ker_sndHom_eq_self :
    (TauCeti.dualNumberTracePairing R).orthogonal (LinearMap.ker (sndHom R R)) =
      LinearMap.ker (sndHom R R) := by
  ext z
  rw [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_ker, sndHom_apply]
  refine ⟨fun hz ↦ ?_, fun hz y hy ↦ ?_⟩
  · have h1 : (1 : R[ε]) ∈ LinearMap.ker (sndHom R R) := by simp
    simpa using hz 1 h1
  · have hy' : y.snd = 0 := by simpa using hy
    simp [hy', hz]

/-- The infinitesimal ideal `(ε)` (restricted to `R`-scalars) equals its own orthogonal complement
under the Frobenius trace pairing `TauCeti.dualNumberTracePairing R`. -/
@[simp]
theorem orthogonal_span_eps_eq_self :
    (TauCeti.dualNumberTracePairing R).orthogonal
        ((Ideal.span ({ε} : Set R[ε])).restrictScalars R) =
      (Ideal.span ({ε} : Set R[ε])).restrictScalars R := by
  rw [restrictScalars_span_eps_eq_ker_fstHom, orthogonal_ker_fstHom_eq_self]

/-- Set-level self-orthogonality of `Ideal.span {ε}` under `TauCeti.dualNumberTracePairing R`. -/
theorem setOf_forall_mem_span_eps_tracePairing_eq_zero :
    {z : R[ε] | ∀ y ∈ Ideal.span ({ε} : Set R[ε]), TauCeti.dualNumberTracePairing R y z = 0} =
      (Ideal.span ({ε} : Set R[ε]) : Set R[ε]) := by
  ext z
  change z ∈ (TauCeti.dualNumberTracePairing R).orthogonal
      ((Ideal.span ({ε} : Set R[ε])).restrictScalars R) ↔
    z ∈ (Ideal.span ({ε} : Set R[ε])).restrictScalars R
  rw [orthogonal_span_eps_eq_self]

end Orthogonal

section QuadraticAlgebraComparison

variable (R : Type u) [CommRing R]

/-- Over any commutative ring `R`, transporting `TauCeti.dualNumberTracePairing R` along
`QuadraticAlgebra.algEquivDualNumber : QuadraticAlgebra R 0 0 ≃ₐ[R] R[ε]` recovers the
imaginary-part Frobenius pairing `QuadraticAlgebra.imPairing (0 : R) 0`. -/
theorem dualNumberTracePairing_algEquivDualNumber (x y : QuadraticAlgebra R 0 0) :
    TauCeti.dualNumberTracePairing R
        (QuadraticAlgebra.algEquivDualNumber x) (QuadraticAlgebra.algEquivDualNumber y) =
      QuadraticAlgebra.imPairing (0 : R) 0 x y := by
  rw [TauCeti.dualNumberTracePairing_apply, QuadraticAlgebra.imPairing_coords]
  simp

/-- Elementwise identification of `DualNumber.frobeniusDualEquiv R` with
`QuadraticAlgebra.imDualEquiv (0 : R) 0` along `QuadraticAlgebra.algEquivDualNumber`. -/
theorem frobeniusDualEquiv_algEquivDualNumber (x y : QuadraticAlgebra R 0 0) :
    frobeniusDualEquiv R
        (QuadraticAlgebra.algEquivDualNumber x) (QuadraticAlgebra.algEquivDualNumber y) =
      QuadraticAlgebra.imDualEquiv (0 : R) 0 x y := by
  simpa only [frobeniusDualEquiv_def, QuadraticAlgebra.imDualEquiv_def] using
    dualNumberTracePairing_algEquivDualNumber R x y

/-- Over any commutative ring `R`, `DualNumber.frobeniusDualEquiv R` is the transport of the
unconditional imaginary-part Frobenius duality `QuadraticAlgebra.imDualEquiv (0 : R) 0` along
the canonical algebra isomorphism `QuadraticAlgebra.algEquivDualNumber`. -/
theorem frobeniusDualEquiv_eq_trans_imDualEquiv :
    frobeniusDualEquiv R =
      (QuadraticAlgebra.algEquivDualNumber (R := R)).toLinearEquiv.symm.trans
        ((QuadraticAlgebra.imDualEquiv (0 : R) 0).trans
          (QuadraticAlgebra.algEquivDualNumber (R := R)).toLinearEquiv.symm.dualMap) := by
  ext x y
  simp

/-- Under `QuadraticAlgebra.algEquivDualNumber`, the imaginary-part dual basis
`QuadraticAlgebra.imDualBasis (0 : R) 0` maps to `DualNumber.dualTraceBasis R`. -/
theorem algEquivDualNumber_imDualBasis (i : Fin 2) :
    QuadraticAlgebra.algEquivDualNumber (QuadraticAlgebra.imDualBasis (0 : R) 0 i) =
      dualTraceBasis R i := by
  fin_cases i
  · ext <;> simp
  · simp

/-- Under the tensor square of `QuadraticAlgebra.algEquivDualNumber`, the imaginary-part
Casimir tensor `QuadraticAlgebra.imCasimir (0 : R) 0` maps to `DualNumber.casimir R`. -/
theorem map_imCasimir_eq_casimir :
    Algebra.TensorProduct.map
        (QuadraticAlgebra.algEquivDualNumber (R := R)).toAlgHom
        (QuadraticAlgebra.algEquivDualNumber (R := R)).toAlgHom
        (QuadraticAlgebra.imCasimir (0 : R) 0) =
      casimir R := by
  rw [QuadraticAlgebra.imCasimir_def, casimir_def, zero_smul, sub_zero, map_add,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
  simp [QuadraticAlgebra.algEquivDualNumber_omega]

/-- Over any nontrivial commutative ring `R`, the endomorphism trace pairing
`QuadraticAlgebra.tracePairing (0 : R) 0` on `QuadraticAlgebra R 0 0 ≃ₐ[R] R[ε]` is neither a
Frobenius functional nor a perfect pairing (since `discr 0 0 = 0` is never a unit), proving that
`QuadraticAlgebra.traceDualEquiv` does not apply to `R[ε]` and is genuinely distinct from
`DualNumber.frobeniusDualEquiv`. -/
theorem not_isPerfPair_quadraticAlgebra_tracePairing_zero [Nontrivial R] :
    ¬ IsUnit (QuadraticAlgebra.discr (0 : R) 0) ∧
      ¬ (QuadraticAlgebra.tracePairing (0 : R) 0).IsPerfPair ∧
      ¬ (QuadraticAlgebra.trace : QuadraticAlgebra R 0 0 →ₗ[R] R).IsFrobeniusFunctional := by
  have hd : QuadraticAlgebra.discr (0 : R) 0 = 0 := by
    rw [QuadraticAlgebra.discr_def]
    simp
  have hnu : ¬ IsUnit (QuadraticAlgebra.discr (0 : R) 0) := by
    rw [hd]
    exact not_isUnit_zero
  refine ⟨hnu, ?_, ?_⟩
  · rwa [QuadraticAlgebra.isPerfPair_tracePairing_iff]
  · rw [QuadraticAlgebra.isFrobeniusFunctional_trace_iff, hd]
    intro hreg
    exact zero_ne_one (hreg.right (by simp : (0 : R) * 0 = 1 * 0))

end QuadraticAlgebraComparison

section Witnesses

/-- Concrete witness on `ℤ[ε]`: `ε` is a nonzero element in the trace-orthogonal complement of
`(ε)`, whereas `1` does not lie in that orthogonal complement. -/
theorem exists_mem_and_not_mem_orthogonal_span_eps_int :
    (∃ x : ℤ[ε],
        x ∈ (TauCeti.dualNumberTracePairing ℤ).orthogonal
          ((Ideal.span ({ε} : Set ℤ[ε])).restrictScalars ℤ) ∧ x ≠ 0) ∧
      (∃ y : ℤ[ε],
        y ∉ (TauCeti.dualNumberTracePairing ℤ).orthogonal
          ((Ideal.span ({ε} : Set ℤ[ε])).restrictScalars ℤ)) :=
  ⟨⟨ε, by simp, DualNumber.eps_ne_zero⟩, ⟨1, by simp [mem_span_eps_iff]⟩⟩

/-- Concrete witness on `ℤ[ε]`: `ℤ[ε]` carries a perfect Frobenius trace pairing, yet its Casimir
element `casimir ℤ` satisfies `mul' (casimir ℤ) ≠ 1`, `IsNilpotent (mul' (casimir ℤ))`, and
`casimir ℤ ^ 3 = 0`, witnessing Frobenius non-separability over `ℤ`. -/
theorem casimir_frob_not_separable_int :
    (TauCeti.dualNumberTracePairing ℤ).IsPerfPair ∧
      LinearMap.mul' ℤ ℤ[ε] (casimir ℤ) ≠ 1 ∧
      IsNilpotent (LinearMap.mul' ℤ ℤ[ε] (casimir ℤ)) ∧
      casimir ℤ ^ 3 = 0 :=
  ⟨TauCeti.dualNumberTracePairing_isPerfPair ℤ, mul'_casimir_ne_one ℤ,
    isNilpotent_mul'_casimir ℤ, casimir_pow_three ℤ⟩

end Witnesses

end DualNumber
