module

public import PaperLib.Algebra.NonAssociative.Module
public import TauCeti.Algebra.CayleyDickson.Quaternion

/-!
# Standard Fano Basis and Tensor-Product Left Octonionic Modules

Coordinate isomorphism `OctonionModule.tupleLinearEquiv` and standard `R`-basis
`OctonionModule.fanoBasis` (`e₀, e₁, …, e₇`) of `TauCeti.CayleyDickson ℍ[R]` over an arbitrary
commutative ring `R`, norm/trace/real-part orthogonality, conjugation and anticommutativity of
imaginary Fano units, the seven oriented cyclic Fano multiplication triples, scalar-tower
compatibility on `NonAssocModule.ConjModule`, and canonical left `CayleyDickson ℍ[S]`-module
structures on tensor products `M ⊗[R] N` under standard Lean axioms.

## Main declarations

* `OctonionModule.tupleLinearEquiv`, `OctonionModule.fanoBasis`: canonical `R`-linear coordinate
  equivalence `(Fin 8 → R) ≃ₗ[R] CayleyDickson ℍ[R]` and the standard Fano `R`-basis
  `e₀ = 1, e₁, …, e₇`.
* `OctonionModule.re_mul_star_eq`, `OctonionModule.normSq_fanoBasis`,
  `OctonionModule.trace_fanoBasis_of_ne_zero`, `OctonionModule.re_fanoBasis_mul_star_of_ne`,
  `OctonionModule.star_fanoBasis_of_ne_zero`, `OctonionModule.fanoBasis_mul_self_of_ne_zero`,
  `OctonionModule.fanoBasis_mul_anticomm`: norm, trace, real-part orthogonality, conjugation, and
  Clifford-type square and anticommutation identities for Fano basis elements.
* `OctonionModule.fanoBasis_triple_123`, `OctonionModule.fanoBasis_triple_145`,
  `OctonionModule.fanoBasis_triple_176`, `OctonionModule.fanoBasis_triple_246`,
  `OctonionModule.fanoBasis_triple_257`, `OctonionModule.fanoBasis_triple_347`,
  `OctonionModule.fanoBasis_triple_365`: cyclic multiplication rules along the seven oriented lines
  of the Fano plane.
* `OctonionModule.instIsScalarTowerConjModule`, `OctonionModule.instSMulTensorProduct`,
  `OctonionModule.tensor_smul_tmul`, `OctonionModule.instIsNonAssocModuleTensorProduct`,
  `OctonionModule.instSMulCommClassTensorProduct`, `OctonionModule.instIsScalarTowerTensorProduct`,
  `OctonionModule.instIsLeftAltModuleTensorProduct`: scalar-tower compatibility on
  `NonAssocModule.ConjModule` and canonical left `CayleyDickson ℍ[S]`-module instances on
  `M ⊗[R] N`.
-/

@[expose] public section

open scoped Quaternion TensorProduct

namespace OctonionModule

open NonAssocModule TauCeti TauCeti.CayleyDickson

/-! ### 1. Standard Fano basis of `CayleyDickson ℍ[R]` -/

section FanoBasis

variable (R : Type*) [CommRing R]

/-- Canonical `R`-linear equivalence `(Fin 8 → R) ≃ₗ[R] CayleyDickson ℍ[R]`. -/
def tupleLinearEquiv : (Fin 8 → R) ≃ₗ[R] CayleyDickson ℍ[R] where
  toFun v := ⟨⟨v 0, v 1, v 2, v 3⟩, ⟨v 4, v 5, v 6, v 7⟩⟩
  invFun x := ![x.fst.re, x.fst.imI, x.fst.imJ, x.fst.imK,
    x.snd.re, x.snd.imI, x.snd.imJ, x.snd.imK]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem tupleLinearEquiv_apply (v : Fin 8 → R) :
    tupleLinearEquiv R v = ⟨⟨v 0, v 1, v 2, v 3⟩, ⟨v 4, v 5, v 6, v 7⟩⟩ := rfl

@[simp] theorem tupleLinearEquiv_symm_apply (x : CayleyDickson ℍ[R]) :
    (tupleLinearEquiv R).symm x = ![x.fst.re, x.fst.imI, x.fst.imJ, x.fst.imK,
      x.snd.re, x.snd.imI, x.snd.imJ, x.snd.imK] := rfl

/-- The standard Fano basis `e₀, e₁, …, e₇` of `CayleyDickson ℍ[R]` over `R`. -/
noncomputable def fanoBasis : Module.Basis (Fin 8) R (CayleyDickson ℍ[R]) :=
  Module.Basis.ofEquivFun (tupleLinearEquiv R).symm

/-- Definitional unfolding of `fanoBasis`. -/
theorem fanoBasis_def :
    fanoBasis R = Module.Basis.ofEquivFun (tupleLinearEquiv R).symm := rfl

/-- Coordinate formula for `fanoBasis R i`. -/
theorem fanoBasis_apply (i : Fin 8) :
    fanoBasis R i = tupleLinearEquiv R (Pi.single i 1) := by
  simp [fanoBasis_def, Module.Basis.coe_ofEquivFun]

@[simp] theorem fanoBasis_zero : fanoBasis R 0 = 1 := by
  ext <;> simp [fanoBasis_apply]

/-- Explicit coordinate formula for `(x * star y).fst.re` in `CayleyDickson ℍ[R]`. -/
theorem re_mul_star_eq (x y : CayleyDickson ℍ[R]) :
    (x * star y).fst.re = x.fst.re * y.fst.re + x.fst.imI * y.fst.imI +
      x.fst.imJ * y.fst.imJ + x.fst.imK * y.fst.imK + x.snd.re * y.snd.re +
      x.snd.imI * y.snd.imI + x.snd.imJ * y.snd.imJ + x.snd.imK * y.snd.imK := by
  simp; ring

/-- Every Fano basis vector has unit octonion norm. -/
@[simp] theorem normSq_fanoBasis (i : Fin 8) : normSq (fanoBasis R i) = 1 := by
  rw [fanoBasis_apply, normSq_def, Quaternion.normSq_def', Quaternion.normSq_def']
  fin_cases i <;> simp

/-- Every imaginary Fano basis vector (`i ≠ 0`) has zero trace. -/
theorem trace_fanoBasis_of_ne_zero {i : Fin 8} (hi : i ≠ 0) :
    trace (fanoBasis R i) = 0 := by
  rw [fanoBasis_apply, trace_apply]; simp [Pi.single_apply, hi.symm]

/-- Distinct Fano basis vectors satisfy `((fanoBasis R i) * star (fanoBasis R j)).fst.re = 0`. -/
theorem re_fanoBasis_mul_star_of_ne {i j : Fin 8} (hij : i ≠ j) :
    (fanoBasis R i * star (fanoBasis R j)).fst.re = 0 := by
  rw [re_mul_star_eq, fanoBasis_apply, fanoBasis_apply]
  have hpi (k : Fin 8) : (Pi.single i (1 : R) : Fin 8 → R) k *
      (Pi.single j (1 : R) : Fin 8 → R) k = 0 := by
    rcases eq_or_ne k i with rfl | hki <;> simp [*]
  simp [hpi 0, hpi 1, hpi 2, hpi 3, hpi 4, hpi 5, hpi 6, hpi 7]

/-- Conjugation negates every imaginary Fano basis vector (`i ≠ 0`). -/
theorem star_fanoBasis_of_ne_zero {i : Fin 8} (hi : i ≠ 0) :
    star (fanoBasis R i) = -fanoBasis R i := by
  rw [star_eq_trace_smul_one_sub, trace_fanoBasis_of_ne_zero R hi, zero_smul, zero_sub]

/-- Every imaginary Fano basis vector squares to `-1`. -/
theorem fanoBasis_mul_self_of_ne_zero {i : Fin 8} (hi : i ≠ 0) :
    fanoBasis R i * fanoBasis R i = -1 := by
  rw [CayleyDickson.mul_self, trace_fanoBasis_of_ne_zero R hi, normSq_fanoBasis, zero_smul,
    one_smul, zero_sub]

/-- Distinct imaginary Fano basis vectors anticommute. -/
theorem fanoBasis_mul_anticomm {i j : Fin 8} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    fanoBasis R i * fanoBasis R j = -(fanoBasis R j * fanoBasis R i) := by
  have hnorm : normSq (fanoBasis R i + fanoBasis R j) = 2 := by
    rw [normSq_add, normSq_fanoBasis, normSq_fanoBasis, re_fanoBasis_mul_star_of_ne R hij,
      mul_zero, add_zero, one_add_one_eq_two]
  have hadd := CayleyDickson.mul_add_mul_comm (fanoBasis R i) (fanoBasis R j)
  rw [trace_fanoBasis_of_ne_zero R hi, trace_fanoBasis_of_ne_zero R hj,
    normSq_fanoBasis, normSq_fanoBasis, hnorm] at hadd
  exact eq_neg_of_add_eq_zero_left (by simpa [one_add_one_eq_two] using hadd)

/-- Cyclic Fano multiplication triple `(1, 2, 3)`. -/
theorem fanoBasis_triple_123 : fanoBasis R 1 * fanoBasis R 2 = fanoBasis R 3 ∧
    fanoBasis R 2 * fanoBasis R 3 = fanoBasis R 1 ∧
    fanoBasis R 3 * fanoBasis R 1 = fanoBasis R 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [fanoBasis_apply]

/-- Cyclic Fano multiplication triple `(1, 4, 5)`. -/
theorem fanoBasis_triple_145 : fanoBasis R 1 * fanoBasis R 4 = fanoBasis R 5 ∧
    fanoBasis R 4 * fanoBasis R 5 = fanoBasis R 1 ∧
    fanoBasis R 5 * fanoBasis R 1 = fanoBasis R 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [fanoBasis_apply]

/-- Cyclic Fano multiplication triple `(1, 7, 6)`. -/
theorem fanoBasis_triple_176 : fanoBasis R 1 * fanoBasis R 7 = fanoBasis R 6 ∧
    fanoBasis R 7 * fanoBasis R 6 = fanoBasis R 1 ∧
    fanoBasis R 6 * fanoBasis R 1 = fanoBasis R 7 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [fanoBasis_apply]

/-- Cyclic Fano multiplication triple `(2, 4, 6)`. -/
theorem fanoBasis_triple_246 : fanoBasis R 2 * fanoBasis R 4 = fanoBasis R 6 ∧
    fanoBasis R 4 * fanoBasis R 6 = fanoBasis R 2 ∧
    fanoBasis R 6 * fanoBasis R 2 = fanoBasis R 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [fanoBasis_apply]

/-- Cyclic Fano multiplication triple `(2, 5, 7)`. -/
theorem fanoBasis_triple_257 : fanoBasis R 2 * fanoBasis R 5 = fanoBasis R 7 ∧
    fanoBasis R 5 * fanoBasis R 7 = fanoBasis R 2 ∧
    fanoBasis R 7 * fanoBasis R 2 = fanoBasis R 5 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [fanoBasis_apply]

/-- Cyclic Fano multiplication triple `(3, 4, 7)`. -/
theorem fanoBasis_triple_347 : fanoBasis R 3 * fanoBasis R 4 = fanoBasis R 7 ∧
    fanoBasis R 4 * fanoBasis R 7 = fanoBasis R 3 ∧
    fanoBasis R 7 * fanoBasis R 3 = fanoBasis R 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [fanoBasis_apply]

/-- Cyclic Fano multiplication triple `(3, 6, 5)`. -/
theorem fanoBasis_triple_365 : fanoBasis R 3 * fanoBasis R 6 = fanoBasis R 5 ∧
    fanoBasis R 6 * fanoBasis R 5 = fanoBasis R 3 ∧
    fanoBasis R 5 * fanoBasis R 3 = fanoBasis R 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [fanoBasis_apply]

end FanoBasis

/-! ### 2. Conjugate module tower and tensor-product actions -/

section ConjModuleCayleyDickson

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Scalar tower `IsScalarTower R (CayleyDickson ℍ[R]) (ConjModule R (CayleyDickson ℍ[R]) M)`
over an arbitrary commutative ring `R`. -/
instance instIsScalarTowerConjModule [SMul (CayleyDickson ℍ[R]) M]
    [IsScalarTower R (CayleyDickson ℍ[R]) M] :
    IsScalarTower R (CayleyDickson ℍ[R]) (ConjModule R (CayleyDickson ℍ[R]) M) where
  smul_assoc _ _ _ := by
    ext
    simp only [ConjModule.val_smul, ConjModule.val_smul_base, CayleyDickson.star_smul, smul_assoc]

end ConjModuleCayleyDickson

section TensorModule

variable {R S M N : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N] [SMul (CayleyDickson ℍ[S]) M]
  [IsNonAssocModule (CayleyDickson ℍ[S]) M] [SMulCommClass R (CayleyDickson ℍ[S]) M]

/-- Left `CayleyDickson ℍ[S]`-action on `M ⊗[R] N`: `p • (m ⊗ₜ[R] n) = (p • m) ⊗ₜ[R] n`. -/
scoped instance instSMulTensorProduct : SMul (CayleyDickson ℍ[S]) (M ⊗[R] N) where
  smul p z := LinearMap.rTensor N (leftMulEnd R (CayleyDickson ℍ[S]) M p) z

/-- Action of `CayleyDickson ℍ[S]` on an elementary tensor in `M ⊗[R] N`. -/
@[scoped simp] theorem tensor_smul_tmul (p : CayleyDickson ℍ[S]) (m : M) (n : N) :
    p • (m ⊗ₜ[R] n) = (p • m) ⊗ₜ[R] n := rfl

/-- `IsNonAssocModule` structure for left `CayleyDickson ℍ[S]`-action on `M ⊗[R] N`. -/
scoped instance instIsNonAssocModuleTensorProduct :
    IsNonAssocModule (CayleyDickson ℍ[S]) (M ⊗[R] N) where
  add_smul a b z := by
    have hadd (c : CayleyDickson ℍ[S]) (u v : M ⊗[R] N) : c • (u + v) = c • u + c • v :=
      map_add (LinearMap.rTensor N (leftMulEnd R (CayleyDickson ℍ[S]) M c)) u v
    induction z using TensorProduct.inductionOn with
    | tmul m n =>
      rw [tensor_smul_tmul, IsNonAssocModule.add_smul, TensorProduct.add_tmul,
        tensor_smul_tmul, tensor_smul_tmul]
    | add x y hx hy => rw [hadd (a + b), hx, hy, hadd a, hadd b]; abel
  smul_add _ x y := map_add _ x y
  one_smul z := by
    have hadd (u v : M ⊗[R] N) : (1 : CayleyDickson ℍ[S]) • (u + v) =
        (1 : CayleyDickson ℍ[S]) • u + (1 : CayleyDickson ℍ[S]) • v :=
      map_add (LinearMap.rTensor N (leftMulEnd R (CayleyDickson ℍ[S]) M 1)) u v
    induction z using TensorProduct.inductionOn with
    | tmul m n => rw [tensor_smul_tmul, IsNonAssocModule.one_smul]
    | add x y hx hy => rw [hadd, hx, hy]

/-- Base scalars commute with the left `CayleyDickson ℍ[S]`-action on `M ⊗[R] N`. -/
scoped instance instSMulCommClassTensorProduct :
    SMulCommClass R (CayleyDickson ℍ[S]) (M ⊗[R] N) where
  smul_comm r a z := by
    induction z using TensorProduct.inductionOn with
    | tmul m n =>
      rw [tensor_smul_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        tensor_smul_tmul, smul_comm r a m]
    | add _ _ hx hy => simp only [IsNonAssocModule.smul_add, _root_.smul_add, hx, hy]

/-- Compatibility tower between `R`, `CayleyDickson ℍ[S]`, and `M ⊗[R] N`. -/
scoped instance instIsScalarTowerTensorProduct [SMul R (CayleyDickson ℍ[S])]
    [IsScalarTower R (CayleyDickson ℍ[S]) M] :
    IsScalarTower R (CayleyDickson ℍ[S]) (M ⊗[R] N) where
  smul_assoc r a z := by
    induction z using TensorProduct.inductionOn with
    | tmul m n =>
      rw [tensor_smul_tmul, tensor_smul_tmul, smul_assoc, ← TensorProduct.smul_tmul']
    | add _ _ hx hy => simp only [IsNonAssocModule.smul_add, _root_.smul_add, hx, hy]

end TensorModule

section TensorModuleAlt

variable {R S M N : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N] [SMul (CayleyDickson ℍ[S]) M]
  [IsLeftAltModule (CayleyDickson ℍ[S]) M] [SMulCommClass R (CayleyDickson ℍ[S]) M]

/-- `M ⊗[R] N` inherits `IsLeftAltModule (CayleyDickson ℍ[S])` from `M`. -/
scoped instance instIsLeftAltModuleTensorProduct :
    IsLeftAltModule (CayleyDickson ℍ[S]) (M ⊗[R] N) where
  smul_self_smul a z := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ =>
      rw [tensor_smul_tmul, tensor_smul_tmul, tensor_smul_tmul, IsLeftAltModule.smul_self_smul]
    | add _ _ hx hy =>
      rw [IsNonAssocModule.smul_add, IsNonAssocModule.smul_add,
        IsNonAssocModule.smul_add, hx, hy]

end TensorModuleAlt

end OctonionModule
