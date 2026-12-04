/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Quaternion.QuaternionicMap
public import TauCeti.Analysis.InnerProductSpace.QuaternionicStructure.Standard
public import TauCeti.RepresentationTheory.QuaternionicStructure

import TauCeti.Algebra.Quaternion.Basis
import TauCeti.LinearAlgebra.Complex.Finrank

/-!
# Semilinear Quaternionic Structures, Commutants, Left Quaternionic Modules, and Kramers Degeneracy

Let `k` be a commutative ring equipped with an involutive ring automorphism `starRingEnd k`, and
let `V` be an additive commutative group with a left `k`-module structure. Building directly on
`PaperLib.LinearMap.IsQuaternionicMap` from `PaperLib.LinearAlgebra.Quaternion.QuaternionicMap`
(`∀ v, J (J v) = -v`), this module develops the general-ring theory, quaternionic commutant,
left `ℍ[ℝ]`-module dictionary, and Kramers degeneracy extensions under standard Lean axioms:

1. **General-ring extensions and bridges**: composition identity `comp_self`, inverse map
   `toLinearMap_toLinearEquiv_symm`, equivalence-conjugation invariance
   `isQuaternionicMap_conjLinearEquiv_iff`, fixed-point triviality
   `apply_eq_self_iff_of_isTorsionFree` over cancellative rings with `2 ≠ 0`, a characteristic-two
   counterexample on `ZMod 2 × ZMod 2`, and bridges to `TauCeti.stdQuaternionicStructure` and
   `Representation.IsQuaternionicStructure`.
2. **Quaternionic commutant**: the `ℝ`-subalgebra `LinearMap.quaternionicCommutant J` of
   `J`-commuting `ℂ`-linear endomorphisms in `Module.End ℂ V`, inverse closure for automorphisms,
   and the complex homothety criterion `smul_id_mem_quaternionicCommutant_iff`.
3. **Dictionary with left `ℍ[ℝ]`-modules**: the unique `ℝ`-algebra homomorphism
   `LinearMap.IsQuaternionicMap.quatAlgHom : ℍ[ℝ] →ₐ[ℝ] Module.End ℝ V` extending
   `(Complex.I • ·, J)`, its injectivity on nontrivial spaces, its commutant characterization, and
   the converse passage (`Quaternion.complexModule`, `LinearMap.quatLeftJ`,
   `LinearMap.isLinearMap_quaternion_iff`, `Quaternion.finrank_complex_eq_two_mul_finrank`,
   `Quaternion.finrank_real_eq_four_mul_finrank`).
4. **Kramers degeneracy extensions**: self-reproduction `map_kramersPlane` of Kramers planes,
   conjugate eigenvalue symmetry `hasEigenvalue_star_iff`, self-conjugate eigenspace evenness
   `even_finrank_eigenspace_of_star_eq`, and multiplicity-at-least-two Kramers degeneracy
   `two_le_finrank_eigenspace_of_hasEigenvalue`.

## Main definitions

- `LinearMap.quaternionicCommutant`: the `ℝ`-subalgebra of `Module.End ℂ V` consisting of
  `ℂ`-linear endomorphisms commuting with `J`.
- `LinearMap.IsQuaternionicMap.quatAlgHom`: the canonical `ℝ`-algebra homomorphism
  `ℍ[ℝ] →ₐ[ℝ] Module.End ℝ V` induced by a complex quaternionic map `J`.
- `Quaternion.complexModule`: the complex vector space structure on a left `ℍ[ℝ]`-module
  obtained by restricting scalars along `Quaternion.ofComplex`.
- `LinearMap.quatLeftJ`: left scalar multiplication by `j = ⟨0, 0, 1, 0⟩ ∈ ℍ[ℝ]` as a
  conjugate-linear endomorphism `W →ₗ⋆[ℂ] W`.
- `LinearMap.toQuatLinearMap`: promotion of a `ℂ`-linear endomorphism in
  `(quatLeftJ hcompat).quaternionicCommutant` to an `ℍ[ℝ]`-linear endomorphism `W →ₗ[ℍ[ℝ]] W`.

## Main results

- `LinearMap.IsQuaternionicMap.comp_self`,
  `LinearMap.IsQuaternionicMap.toLinearMap_toLinearEquiv_symm`,
  `LinearMap.isQuaternionicMap_conjLinearEquiv_iff`,
  `LinearMap.IsQuaternionicMap.apply_eq_self_iff_of_isTorsionFree`,
  `LinearMap.IsQuaternionicMap.apply_ne_self_of_isTorsionFree`,
  `LinearMap.exists_isQuaternionicMap_fixed_point_zmodTwo`,
  `TauCeti.stdQuaternionicStructure_isQuaternionicMap`,
  `Representation.isQuaternionicStructure_iff`.
- `LinearMap.symm_mem_quaternionicCommutant`,
  `LinearMap.smul_id_mem_quaternionicCommutant_iff`,
  `LinearMap.IsQuaternionicMap.smul_id_mem_quaternionicCommutant_iff`.
- `LinearMap.IsQuaternionicMap.existsUnique_quatAlgHom`,
  `LinearMap.IsQuaternionicMap.quatAlgHom_injective`,
  `LinearMap.IsQuaternionicMap.forall_commute_quatAlgHom_iff`,
  `LinearMap.IsQuaternionicMap.mem_quaternionicCommutant_iff_forall_commute_quatAlgHom`,
  `LinearMap.quatLeftJ_isQuaternionicMap`, `LinearMap.quatAlgHom_quatLeftJ_apply`,
  `LinearMap.isLinearMap_quaternion_iff`,
  `LinearMap.forall_quat_smul_map_iff_mem_quaternionicCommutant`,
  `Quaternion.finite_complex_of_quat`, `Quaternion.finrank_complex_eq_two_mul_finrank`,
  `Quaternion.finrank_real_eq_four_mul_finrank`.
- `LinearMap.IsQuaternionicMap.map_kramersPlane`,
  `LinearMap.IsQuaternionicMap.hasEigenvalue_star_iff`,
  `LinearMap.IsQuaternionicMap.even_finrank_eigenspace_of_star_eq`,
  `LinearMap.IsQuaternionicMap.two_le_finrank_eigenspace_of_hasEigenvalue`,
  `LinearMap.IsQuaternionicMap.two_le_finrank_eigenspace_real_of_hasEigenvalue`.

## References

- F. Zhang, *Quaternions and matrices of quaternions*, Linear Algebra Appl. **251** (1997),
  21–57, doi:10.1016/0024-3795(95)00543-9.
- L. Rodman, *Topics in Quaternion Linear Algebra*, Princeton Univ. Press, Princeton, NJ, 2014,
  ISBN 978-0-691-16185-3, doi:10.23943/princeton/9780691161853.001.0001.
- N. Bourbaki, *Algèbre. Chapitre 9*, Springer-Verlag, Berlin, 2007, ISBN 978-3-540-35338-6.
- J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in
  Mathematics **9**, Springer-Verlag, New York, 1972, doi:10.1007/978-1-4612-6398-2.
-/

public section

open scoped Quaternion

/-! ### 1. General-ring extensions, characteristic-two dichotomy, and bridges -/

namespace LinearMap

section Semilinear

variable {k V W : Type*} [CommRing k] [StarRing k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

namespace IsQuaternionicMap

variable {J : V →ₛₗ[starRingEnd k] V}

/-- Composing a quaternionic map `J` with itself yields `-LinearMap.id : V →ₗ[k] V`. -/
theorem comp_self (hJ : PaperLib.LinearMap.IsQuaternionicMap J) : J.comp J = -LinearMap.id := by
  ext v; exact hJ.apply_apply v

/-- The underlying semilinear map of `hJ.toLinearEquiv.symm` is `-J`. -/
@[simp]
theorem toLinearMap_toLinearEquiv_symm (hJ : PaperLib.LinearMap.IsQuaternionicMap J) :
    (hJ.toLinearEquiv.symm : V →ₛₗ[starRingEnd k] V) = -J := by
  ext v; rfl

/-- When `k` has cancellative multiplication with zero, `2 ≠ 0` in `k`, and `V` is `k`-torsion-free,
a quaternionic map `J` has no nonzero fixed points: `J v = v ↔ v = 0`. -/
theorem apply_eq_self_iff_of_isTorsionFree (hJ : PaperLib.LinearMap.IsQuaternionicMap J)
    [IsCancelMulZero k] [NeZero (2 : k)] [Module.IsTorsionFree k V] {v : V} :
    J v = v ↔ v = 0 := by
  refine ⟨fun hv ↦ (smul_eq_zero_iff_right (two_ne_zero' k)).mp ?_, fun hv ↦ by simp [hv]⟩
  have hneg : v = -v := by simpa [hv] using hJ.apply_apply v
  rw [two_smul]
  nth_rw 2 [hneg]
  exact add_neg_cancel v

/-- Over a cancellative ring `k` with `2 ≠ 0` acting torsion-freely on `V`, `J v ≠ v` for every
nonzero vector `v ≠ 0`. -/
theorem apply_ne_self_of_isTorsionFree (hJ : PaperLib.LinearMap.IsQuaternionicMap J)
    [IsCancelMulZero k] [NeZero (2 : k)] [Module.IsTorsionFree k V] {v : V} (hv : v ≠ 0) :
    J v ≠ v :=
  mt (apply_eq_self_iff_of_isTorsionFree hJ).mp hv

end IsQuaternionicMap

/-- Conjugating a `starRingEnd k`-semilinear endomorphism by a `k`-linear equivalence preserves
`IsQuaternionicMap` in both directions. -/
theorem isQuaternionicMap_conjLinearEquiv_iff (J : V →ₛₗ[starRingEnd k] V) (e : V ≃ₗ[k] W) :
    PaperLib.LinearMap.IsQuaternionicMap ((e : V →ₗ[k] W) ∘ₛₗ J ∘ₛₗ (e.symm : W →ₗ[k] V)) ↔
      PaperLib.LinearMap.IsQuaternionicMap J := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conjLinearEquiv e⟩
  convert h.conjLinearEquiv e.symm using 1
  ext v; simp

end Semilinear

section CharTwo

attribute [local instance] starRingOfComm

/-- Over `ZMod 2` with trivial involution, the coordinate swap `(x, y) ↦ (y, x)` on
`ZMod 2 × ZMod 2` is a quaternionic map. -/
theorem isQuaternionicMap_prodComm_zmodTwo :
    PaperLib.LinearMap.IsQuaternionicMap
      ((LinearEquiv.prodComm (ZMod 2) (ZMod 2) (ZMod 2)).toLinearMap :
        (ZMod 2 × ZMod 2) →ₛₗ[starRingEnd (ZMod 2)] (ZMod 2 × ZMod 2)) := by
  rintro ⟨x, y⟩; ext <;> fin_cases x <;> fin_cases y <;> decide

/-- Over `ZMod 2` with trivial involution, the coordinate swap on `ZMod 2 × ZMod 2` fixes the
nonzero vector `(1, 1) ≠ 0`, showing the necessity of `2 ≠ 0` in
`LinearMap.IsQuaternionicMap.apply_eq_self_iff_of_isTorsionFree`. -/
theorem prodComm_zmodTwo_fixed_one_one :
    ((LinearEquiv.prodComm (ZMod 2) (ZMod 2) (ZMod 2)).toLinearMap :
      (ZMod 2 × ZMod 2) →ₛₗ[starRingEnd (ZMod 2)] (ZMod 2 × ZMod 2)) (1, 1) = (1, 1) ∧
      ((1, 1) : ZMod 2 × ZMod 2) ≠ 0 := ⟨rfl, by decide⟩

/-- Characteristic-two counterexample to fixed-point triviality: on `ZMod 2 × ZMod 2` with trivial
star, there exists a quaternionic map fixing a nonzero vector. -/
theorem exists_isQuaternionicMap_fixed_point_zmodTwo :
    ∃ J : (ZMod 2 × ZMod 2) →ₛₗ[starRingEnd (ZMod 2)] (ZMod 2 × ZMod 2),
      PaperLib.LinearMap.IsQuaternionicMap J ∧ ∃ v : ZMod 2 × ZMod 2, v ≠ 0 ∧ J v = v :=
  ⟨(LinearEquiv.prodComm (ZMod 2) (ZMod 2) (ZMod 2)).toLinearMap,
    isQuaternionicMap_prodComm_zmodTwo, (1, 1), by decide, rfl⟩

end CharTwo

end LinearMap

/-- The standard antiunitary quaternionic map `TauCeti.stdQuaternionicStructure` on
`EuclideanSpace ℂ (Fin 2)` satisfies `PaperLib.LinearMap.IsQuaternionicMap`. -/
theorem TauCeti.stdQuaternionicStructure_isQuaternionicMap :
    PaperLib.LinearMap.IsQuaternionicMap TauCeti.stdQuaternionicStructure.toLinearMap :=
  TauCeti.stdQuaternionicStructure_stdQuaternionicStructure

namespace Representation

variable {k G V : Type*} [CommRing k] [StarRing k] [Monoid G] [AddCommGroup V] [Module k V]

/-- A `starRingEnd k`-semilinear map `J` is an equivariant quaternionic structure for a
representation `ρ : Representation k G V` if and only if `J` is a quaternionic map on `V` and
intertwines `ρ g` for every `g : G`. -/
theorem isQuaternionicStructure_iff (ρ : Representation k G V) (J : V →ₛₗ[starRingEnd k] V) :
    Representation.IsQuaternionicStructure ρ J ↔
      PaperLib.LinearMap.IsQuaternionicMap J ∧ ∀ g v, J (ρ g v) = ρ g (J v) :=
  ⟨fun h ↦ ⟨h.sq_eq_neg, h.isIntertwining⟩, fun ⟨hsq, hint⟩ ↦ ⟨hsq, hint⟩⟩

end Representation

/-! ### 2. The quaternionic commutant as a real subalgebra -/

namespace LinearMap

section Commutant

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]

/-- The **quaternionic commutant** of a conjugate-linear endomorphism `J : V →ₗ⋆[ℂ] V` on a
complex vector space `V` with compatible real scalar action: the `ℝ`-subalgebra of `Module.End ℂ V`
consisting of all `ℂ`-linear endomorphisms commuting with `J`. -/
@[expose]
def quaternionicCommutant (J : V →ₗ⋆[ℂ] V) : Subalgebra ℝ (Module.End ℂ V) where
  carrier := {T : Module.End ℂ V | ∀ v, T (J v) = J (T v)}
  mul_mem' {T₁ T₂} h₁ h₂ v := by rw [mul_apply_eq_comp, h₂ v, h₁ (T₂ v), mul_apply_eq_comp]
  one_mem' _ := rfl
  add_mem' {T₁ T₂} h₁ h₂ v := by
    rw [LinearMap.add_apply, h₁ v, h₂ v, ← map_add, LinearMap.add_apply]
  zero_mem' _ := by simp
  algebraMap_mem' r v := by
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
      LinearMap.smul_apply, one_apply_eq_self, ← algebraMap_smul ℂ r v, map_smulₛₗ,
      Complex.coe_algebraMap, Complex.conj_ofReal, ← Complex.coe_algebraMap, algebraMap_smul]

/-- Defining carrier formula for `LinearMap.quaternionicCommutant`. -/
theorem quaternionicCommutant_def (J : V →ₗ⋆[ℂ] V) :
    (J.quaternionicCommutant : Set (Module.End ℂ V)) =
      {T : Module.End ℂ V | ∀ v, T (J v) = J (T v)} := (rfl)

/-- A `ℂ`-linear endomorphism `T` belongs to `J.quaternionicCommutant` if and only if `T` commutes
with `J` pointwise. -/
@[simp, grind =]
theorem mem_quaternionicCommutant_iff {J : V →ₗ⋆[ℂ] V} {T : Module.End ℂ V} :
    T ∈ J.quaternionicCommutant ↔ ∀ v, T (J v) = J (T v) := Iff.rfl

/-- If a `ℂ`-linear automorphism `e : V ≃ₗ[ℂ] V` belongs to `J.quaternionicCommutant`, then its
inverse `e.symm` also belongs to `J.quaternionicCommutant`. -/
theorem symm_mem_quaternionicCommutant {J : V →ₗ⋆[ℂ] V} {e : V ≃ₗ[ℂ] V}
    (he : (e : Module.End ℂ V) ∈ J.quaternionicCommutant) :
    (e.symm : Module.End ℂ V) ∈ J.quaternionicCommutant := by
  rw [mem_quaternionicCommutant_iff] at he ⊢
  intro v
  apply e.injective
  calc
    e (e.symm (J v)) = J v := e.apply_symm_apply (J v)
    _ = J (e (e.symm v)) := by rw [e.apply_symm_apply]
    _ = e (J (e.symm v)) := (he (e.symm v)).symm

/-- A `ℂ`-linear automorphism `e` commutes with `J` if and only if `e.symm` commutes with `J`. -/
theorem symm_mem_quaternionicCommutant_iff {J : V →ₗ⋆[ℂ] V} (e : V ≃ₗ[ℂ] V) :
    (e.symm : Module.End ℂ V) ∈ J.quaternionicCommutant ↔
      (e : Module.End ℂ V) ∈ J.quaternionicCommutant :=
  ⟨symm_mem_quaternionicCommutant, symm_mem_quaternionicCommutant⟩

/-- Every self-conjugate complex scalar multiple `c • id` (`star c = c`) belongs to
`J.quaternionicCommutant`. -/
theorem smul_id_mem_quaternionicCommutant_of_star_eq {J : V →ₗ⋆[ℂ] V} {c : ℂ}
    (hc : star c = c) : (c • LinearMap.id : Module.End ℂ V) ∈ J.quaternionicCommutant := by
  intro v
  rw [LinearMap.smul_apply, id_apply, LinearMap.smul_apply, id_apply, map_smulₛₗ,
    starRingEnd_apply, hc]

/-- On a nontrivial complex vector space `V`, if `J : V →ₗ⋆[ℂ] V` is injective, a complex homothety
`c • LinearMap.id` belongs to `J.quaternionicCommutant` if and only if `star c = c`. -/
theorem smul_id_mem_quaternionicCommutant_iff [Nontrivial V] {J : V →ₗ⋆[ℂ] V}
    (hJ : Function.Injective J) {c : ℂ} :
    (c • LinearMap.id : Module.End ℂ V) ∈ J.quaternionicCommutant ↔ star c = c := by
  refine ⟨fun hc ↦ ?_, smul_id_mem_quaternionicCommutant_of_star_eq⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hJv₀ : J v₀ ≠ 0 := fun h0 ↦ hv₀ (hJ (h0.trans J.map_zero.symm))
  have hev := mem_quaternionicCommutant_iff.mp hc v₀
  rw [LinearMap.smul_apply, id_apply, LinearMap.smul_apply, id_apply, map_smulₛₗ,
    starRingEnd_apply] at hev
  have hsub : (c - star c) • J v₀ = 0 := by rw [sub_smul, hev, sub_self]
  exact (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hJv₀)).symm

/-- For a quaternionic map `J` on a nontrivial complex vector space `V`, a complex homothety
`c • LinearMap.id` commutes with `J` if and only if `star c = c`. -/
theorem IsQuaternionicMap.smul_id_mem_quaternionicCommutant_iff [Nontrivial V]
    {J : V →ₗ⋆[ℂ] V} (hJ : PaperLib.LinearMap.IsQuaternionicMap J) {c : ℂ} :
    (c • LinearMap.id : Module.End ℂ V) ∈ J.quaternionicCommutant ↔ star c = c :=
  LinearMap.smul_id_mem_quaternionicCommutant_iff hJ.injective

/-- Non-tautology witness for `quaternionicCommutant`: multiplication by `Complex.I` on `ℂ × ℂ` is
a `ℂ`-linear endomorphism not belonging to `stdQuaternionicMap.quaternionicCommutant`. -/
theorem I_smul_id_notMem_quaternionicCommutant_std :
    (Complex.I • LinearMap.id : Module.End ℂ (ℂ × ℂ)) ∉
      PaperLib.LinearMap.stdQuaternionicMap.quaternionicCommutant := by
  rw [IsQuaternionicMap.smul_id_mem_quaternionicCommutant_iff
    PaperLib.LinearMap.isQuaternionicMap_stdQuaternionicMap]
  intro hI
  have him := congrArg Complex.im hI
  norm_num at him

/-- Non-vacuity witness for `quaternionicCommutant`: every quaternionic endomorphism
`stdQuaternionicEnd a b` belongs to `stdQuaternionicMap.quaternionicCommutant` on `ℂ × ℂ`. -/
theorem stdQuaternionicEnd_mem_quaternionicCommutant_std (a b : ℂ) :
    PaperLib.LinearMap.stdQuaternionicEnd a b ∈
      PaperLib.LinearMap.stdQuaternionicMap.quaternionicCommutant :=
  PaperLib.LinearMap.stdQuaternionicEnd_comm_stdQuaternionicMap a b

end Commutant

/-! ### 3. Dictionary between complex quaternionic maps and left `ℍ[ℝ]`-modules -/

namespace IsQuaternionicMap

section Dictionary

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
  {J : V →ₗ⋆[ℂ] V}

private noncomputable def quatEndBasis (hJ : PaperLib.LinearMap.IsQuaternionicMap J) :
    QuaternionAlgebra.Basis (Module.End ℝ V) (-1 : ℝ) 0 (-1) where
  i := DistribSMul.toLinearMap ℝ V Complex.I
  j := (hJ.toLinearEquiv.restrictScalarsₛₗ ℝ).toLinearMap
  k := (DistribSMul.toLinearMap ℝ V Complex.I).comp
    (hJ.toLinearEquiv.restrictScalarsₛₗ ℝ).toLinearMap
  i_mul_i := by ext v; simp [smul_smul]
  j_mul_j := by ext v; simp [hJ.apply_apply]
  i_mul_j := rfl
  j_mul_i := by ext v; simp

/-- The canonical `ℝ`-algebra homomorphism `ρ_J : ℍ[ℝ] →ₐ[ℝ] Module.End ℝ V` induced by a complex
quaternionic map `J`, sending `1 ↦ id`, `i ↦ (Complex.I • ·)`, `j ↦ J`, and
`k ↦ (Complex.I • J ·)`. -/
noncomputable def quatAlgHom (hJ : PaperLib.LinearMap.IsQuaternionicMap J) :
    ℍ[ℝ] →ₐ[ℝ] Module.End ℝ V :=
  (quatEndBasis hJ).liftHom

/-- Coordinate formula for `quatAlgHom hJ`: for `q = a + b i + c j + d k ∈ ℍ[ℝ]` and `v ∈ V`,
`quatAlgHom hJ q v = (a + b I) • v + (c + d I) • J v`. -/
theorem quatAlgHom_apply (hJ : PaperLib.LinearMap.IsQuaternionicMap J) (q : ℍ[ℝ]) (v : V) :
    quatAlgHom hJ q v =
      ((q.re : ℂ) + q.imI * Complex.I) • v + ((q.imJ : ℂ) + q.imK * Complex.I) • J v := by
  simp only [quatAlgHom, QuaternionAlgebra.Basis.liftHom_apply, QuaternionAlgebra.Basis.lift,
    quatEndBasis, Algebra.algebraMap_eq_smul_one, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self, DistribSMul.toLinearMap_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_restrictScalarsₛₗ,
    PaperLib.LinearMap.IsQuaternionicMap.toLinearEquiv_apply]
  rw [add_smul, add_smul, mul_smul, mul_smul, ← Complex.coe_algebraMap, algebraMap_smul,
    algebraMap_smul, algebraMap_smul, algebraMap_smul]
  abel_nf

/-- Evaluating `quatAlgHom hJ` at the quaternion generator `i = ⟨0, 1, 0, 0⟩` acts by
`Complex.I • ·`. -/
@[simp, grind =]
theorem quatAlgHom_i_apply (hJ : PaperLib.LinearMap.IsQuaternionicMap J) (v : V) :
    quatAlgHom hJ ⟨0, 1, 0, 0⟩ v = Complex.I • v := by rw [quatAlgHom_apply hJ]; simp

/-- Evaluating `quatAlgHom hJ` at the quaternion generator `j = ⟨0, 0, 1, 0⟩` acts by `J`. -/
@[simp, grind =]
theorem quatAlgHom_j_apply (hJ : PaperLib.LinearMap.IsQuaternionicMap J) (v : V) :
    quatAlgHom hJ ⟨0, 0, 1, 0⟩ v = J v := by rw [quatAlgHom_apply hJ]; simp

/-- Evaluating `quatAlgHom hJ` at the quaternion generator `k = ⟨0, 0, 0, 1⟩` acts by
`Complex.I • J ·`. -/
@[simp, grind =]
theorem quatAlgHom_k_apply (hJ : PaperLib.LinearMap.IsQuaternionicMap J) (v : V) :
    quatAlgHom hJ ⟨0, 0, 0, 1⟩ v = Complex.I • J v := by rw [quatAlgHom_apply hJ]; simp

/-- Evaluating `quatAlgHom hJ` at an embedded complex scalar `(z : ℍ[ℝ])` acts by `z • ·`. -/
@[simp, grind =]
theorem quatAlgHom_coeComplex_apply (hJ : PaperLib.LinearMap.IsQuaternionicMap J) (z : ℂ) (v : V) :
    quatAlgHom hJ (z : ℍ[ℝ]) v = z • v := by rw [quatAlgHom_apply hJ]; simp [Complex.re_add_im]

/-- Uniqueness characterization of `quatAlgHom hJ`: an `ℝ`-algebra homomorphism
`φ : ℍ[ℝ] →ₐ[ℝ] Module.End ℝ V` equals `quatAlgHom hJ` if and only if it sends `i` to
`Complex.I • ·` and `j` to `J`. -/
theorem eq_quatAlgHom_iff (hJ : PaperLib.LinearMap.IsQuaternionicMap J)
    (φ : ℍ[ℝ] →ₐ[ℝ] Module.End ℝ V) :
    φ = quatAlgHom hJ ↔
      (∀ v, φ ⟨0, 1, 0, 0⟩ v = Complex.I • v) ∧ (∀ v, φ ⟨0, 0, 1, 0⟩ v = J v) := by
  refine ⟨fun h ↦ by subst h; exact ⟨quatAlgHom_i_apply hJ, quatAlgHom_j_apply hJ⟩,
    fun ⟨hi, hj⟩ ↦ Quaternion.hom_ext ?_ ?_⟩
  · ext v; simpa using hi v
  · ext v; simpa using hj v

/-- Existence and uniqueness of the `ℝ`-algebra homomorphism `ℍ[ℝ] →ₐ[ℝ] Module.End ℝ V` extending
`(Complex.I • ·, J)`. -/
theorem existsUnique_quatAlgHom (hJ : PaperLib.LinearMap.IsQuaternionicMap J) :
    ∃! φ : ℍ[ℝ] →ₐ[ℝ] Module.End ℝ V,
      (∀ v, φ ⟨0, 1, 0, 0⟩ v = Complex.I • v) ∧ (∀ v, φ ⟨0, 0, 1, 0⟩ v = J v) :=
  ⟨quatAlgHom hJ, ⟨quatAlgHom_i_apply hJ, quatAlgHom_j_apply hJ⟩,
    fun φ hφ ↦ (eq_quatAlgHom_iff hJ φ).mpr hφ⟩

/-- On a nontrivial complex vector space `V`, `quatAlgHom hJ : ℍ[ℝ] →ₐ[ℝ] Module.End ℝ V` is
injective. -/
theorem quatAlgHom_injective [Nontrivial V] (hJ : PaperLib.LinearMap.IsQuaternionicMap J) :
    Function.Injective (quatAlgHom hJ) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have : Nontrivial (Module.End ℝ V) :=
    ⟨⟨0, 1, fun h ↦ hv₀ (by simpa using (LinearMap.congr_fun h v₀).symm)⟩⟩
  exact (quatAlgHom hJ).toRingHom.injective

/-- An `ℝ`-linear endomorphism `f : Module.End ℝ V` commutes with `quatAlgHom hJ q` for every
`q ∈ ℍ[ℝ]` if and only if `f` commutes with `Complex.I • ·` and with `J`. -/
theorem forall_commute_quatAlgHom_iff (hJ : PaperLib.LinearMap.IsQuaternionicMap J)
    (f : Module.End ℝ V) :
    (∀ q : ℍ[ℝ], Commute f (quatAlgHom hJ q)) ↔
      (∀ v, f (Complex.I • v) = Complex.I • f v) ∧ (∀ v, f (J v) = J (f v)) := by
  refine ⟨fun h ↦ ⟨fun v ↦ ?_, fun v ↦ ?_⟩, fun ⟨hi, hj⟩ q ↦ ?_⟩
  · simpa using LinearMap.congr_fun (h ⟨0, 1, 0, 0⟩).eq v
  · simpa using LinearMap.congr_fun (h ⟨0, 0, 1, 0⟩).eq v
  · refine (quatEndBasis hJ).commute_liftHom_of_commute ?_ ?_ q
    · ext v; simpa [quatEndBasis] using hi v
    · ext v; simpa [quatEndBasis] using hj v

/-- A `ℂ`-linear endomorphism `T : Module.End ℂ V` belongs to `J.quaternionicCommutant` if and only
if its underlying `ℝ`-linear map commutes with `quatAlgHom hJ q` for all `q ∈ ℍ[ℝ]`. -/
theorem mem_quaternionicCommutant_iff_forall_commute_quatAlgHom
    (hJ : PaperLib.LinearMap.IsQuaternionicMap J) (T : Module.End ℂ V) :
    T ∈ J.quaternionicCommutant ↔
      ∀ q : ℍ[ℝ], Commute (T.restrictScalars ℝ) (quatAlgHom hJ q) := by
  rw [forall_commute_quatAlgHom_iff hJ, mem_quaternionicCommutant_iff]
  exact ⟨fun hJ' ↦ ⟨fun v ↦ T.map_smul Complex.I v, hJ'⟩, fun h ↦ h.2⟩

/-- Lifting a `quatAlgHom hJ`-commuting `ℝ`-linear endomorphism `f` via
`LinearMap.complexOfMapISmul` produces an element of `J.quaternionicCommutant`. -/
theorem complexOfMapISmul_mem_quaternionicCommutant (hJ : PaperLib.LinearMap.IsQuaternionicMap J)
    {f : Module.End ℝ V} (h : ∀ q : ℍ[ℝ], Commute f (quatAlgHom hJ q)) :
    f.complexOfMapISmul ((forall_commute_quatAlgHom_iff hJ f).mp h).1 ∈
      J.quaternionicCommutant := by
  rw [mem_quaternionicCommutant_iff]
  intro v; simpa using ((forall_commute_quatAlgHom_iff hJ f).mp h).2 v

/-- An `ℝ`-linear endomorphism `f : Module.End ℝ V` commutes with `quatAlgHom hJ` if and only if
`f` is the restriction of scalars of an operator in `J.quaternionicCommutant`. -/
theorem forall_commute_quatAlgHom_iff_exists_mem_quaternionicCommutant
    (hJ : PaperLib.LinearMap.IsQuaternionicMap J) (f : Module.End ℝ V) :
    (∀ q : ℍ[ℝ], Commute f (quatAlgHom hJ q)) ↔
      ∃ T ∈ J.quaternionicCommutant, T.restrictScalars ℝ = f := by
  refine ⟨fun h ↦ ⟨f.complexOfMapISmul ((forall_commute_quatAlgHom_iff hJ f).mp h).1,
    complexOfMapISmul_mem_quaternionicCommutant hJ h,
    f.restrictScalars_complexOfMapISmul _⟩, ?_⟩
  rintro ⟨T, hT, rfl⟩
  exact (mem_quaternionicCommutant_iff_forall_commute_quatAlgHom hJ T).mp hT

end Dictionary

end IsQuaternionicMap

end LinearMap

/-! ### 4. Converse dictionary: left `ℍ[ℝ]`-modules as complex spaces with `quatLeftJ` -/

namespace Quaternion

/-- Canonical complex vector space structure on any left `ℍ[ℝ]`-module `W` obtained by restricting
scalars along `Quaternion.ofComplex : ℂ →ₐ[ℝ] ℍ[ℝ]`. Defined as an explicit `def` rather than a
global `instance` to avoid scalar-action diamonds on types already carrying `Module ℂ`. -/
@[expose, instance_reducible]
noncomputable def complexModule (W : Type*) [AddCommGroup W] [Module ℍ[ℝ] W] : Module ℂ W :=
  Module.compHom W Quaternion.ofComplex.toRingHom

/-- Defining formula for `Quaternion.complexModule`. -/
theorem complexModule_def (W : Type*) [AddCommGroup W] [Module ℍ[ℝ] W] :
    complexModule W = Module.compHom W Quaternion.ofComplex.toRingHom := (rfl)

/-- Scalar compatibility of `Quaternion.complexModule W` with `Quaternion.ofComplex`. -/
theorem ofComplex_smul_complexModule {W : Type*} [AddCommGroup W] [Module ℍ[ℝ] W]
    (z : ℂ) (w : W) :
    Quaternion.ofComplex z • w = @SMul.smul ℂ W (complexModule W).toSMul z w := (rfl)

/-- In `ℍ[ℝ]`, multiplying `Quaternion.ofComplex z` on the left by `j = ⟨0, 0, 1, 0⟩` conjugates
`z`: `j * ofComplex z = ofComplex (star z) * j`. -/
theorem j_mul_ofComplex (z : ℂ) :
    (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * Quaternion.ofComplex z =
      Quaternion.ofComplex (star z) * (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) := by
  ext <;> simp [coe_ofComplex, coeComplex]

/-- Every quaternion `q ∈ ℍ[ℝ]` decomposes in left complex coordinates as
`(q.re + q.imI * I) + (q.imJ + q.imK * I) * j`. -/
theorem eq_ofComplex_add_ofComplex_mul_j (q : ℍ[ℝ]) :
    q = Quaternion.ofComplex ((q.re : ℂ) + q.imI * Complex.I) +
      Quaternion.ofComplex ((q.imJ : ℂ) + q.imK * Complex.I) * (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) := by
  ext <;> simp [coe_ofComplex, coeComplex]

/-- For any left `ℍ[ℝ]`-module `W` with compatible real scalar action,
`Module.finrank ℝ W = 4 * Module.finrank ℍ[ℝ] W`. -/
theorem finrank_real_eq_four_mul_finrank {W : Type*} [AddCommGroup W] [Module ℝ W] [Module ℍ[ℝ] W]
    [IsScalarTower ℝ ℍ[ℝ] W] :
    Module.finrank ℝ W = 4 * Module.finrank ℍ[ℝ] W := by
  rw [← Module.finrank_mul_finrank ℝ ℍ[ℝ] W, Quaternion.finrank_eq_four]

end Quaternion

namespace LinearMap

section LeftQuatModule

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℍ[ℝ] W]

/-- On a left `ℍ[ℝ]`-module `W` carrying a complex module structure compatible with
`Quaternion.ofComplex`, left scalar multiplication by `j = ⟨0, 0, 1, 0⟩ ∈ ℍ[ℝ]` defines a
conjugate-linear endomorphism `quatLeftJ : W →ₗ⋆[ℂ] W`. -/
@[expose]
def quatLeftJ
    (hcompat : ∀ (z : ℂ) (w : W), Quaternion.ofComplex z • w = z • w) : W →ₗ⋆[ℂ] W where
  toFun w := (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) • w
  map_add' w₁ w₂ := smul_add _ w₁ w₂
  map_smul' z w := by
    rw [← hcompat z w, ← mul_smul, Quaternion.j_mul_ofComplex, mul_smul,
      hcompat (star z) _, Complex.star_def]

/-- Evaluation formula for `LinearMap.quatLeftJ`: it acts by left scalar multiplication by
`j = ⟨0, 0, 1, 0⟩ ∈ ℍ[ℝ]`. -/
@[simp, grind =]
theorem quatLeftJ_apply (hcompat : ∀ (z : ℂ) (w : W), Quaternion.ofComplex z • w = z • w) (w : W) :
    quatLeftJ hcompat w = (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) • w := (rfl)

/-- Left multiplication by `j = ⟨0, 0, 1, 0⟩ ∈ ℍ[ℝ]` is a quaternionic map on `W`. -/
theorem quatLeftJ_isQuaternionicMap
    (hcompat : ∀ (z : ℂ) (w : W), Quaternion.ofComplex z • w = z • w) :
    PaperLib.LinearMap.IsQuaternionicMap (quatLeftJ hcompat) := by
  intro w
  have hj2 : (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) = -1 := by ext <;> simp
  rw [quatLeftJ_apply, quatLeftJ_apply, ← mul_smul, hj2, neg_one_smul]

/-- Round-trip identity: applying `quatAlgHom` of `quatLeftJ hcompat` recovers the original left
`ℍ[ℝ]`-action on `W`. -/
theorem quatAlgHom_quatLeftJ_apply [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (hcompat : ∀ (z : ℂ) (w : W), Quaternion.ofComplex z • w = z • w) (q : ℍ[ℝ]) (w : W) :
    IsQuaternionicMap.quatAlgHom (quatLeftJ_isQuaternionicMap hcompat) q w = q • w := by
  rw [IsQuaternionicMap.quatAlgHom_apply (quatLeftJ_isQuaternionicMap hcompat), quatLeftJ_apply,
    ← hcompat, ← hcompat, ← mul_smul, ← add_smul, ← Quaternion.eq_ofComplex_add_ofComplex_mul_j]

/-- A map `f : W → W` on a left `ℍ[ℝ]`-module with compatible `ℂ`-action is `ℍ[ℝ]`-linear if and
only if it is `ℂ`-linear and commutes with `quatLeftJ hcompat`. -/
theorem isLinearMap_quaternion_iff
    (hcompat : ∀ (z : ℂ) (w : W), Quaternion.ofComplex z • w = z • w) (f : W → W) :
    IsLinearMap ℍ[ℝ] f ↔
      IsLinearMap ℂ f ∧ ∀ w, f (quatLeftJ hcompat w) = quatLeftJ hcompat (f w) := by
  refine ⟨fun hf ↦ ⟨⟨hf.map_add, fun z w ↦ ?_⟩, fun w ↦ hf.map_smul _ w⟩,
    fun ⟨hfC, hfJ⟩ ↦ ⟨hfC.map_add, fun q w ↦ ?_⟩⟩
  · rw [← hcompat, hf.map_smul, hcompat]
  · rw [Quaternion.eq_ofComplex_add_ofComplex_mul_j q, add_smul, mul_smul, hfC.map_add,
      hcompat, hcompat, hfC.map_smul, hfC.map_smul, ← quatLeftJ_apply hcompat, hfJ w,
      quatLeftJ_apply, ← hcompat, ← hcompat, ← mul_smul, ← add_smul]

/-- For a `ℂ`-linear endomorphism `T : Module.End ℂ W`, `T` commutes with all quaternionic scalars
`q ∈ ℍ[ℝ]` if and only if `T` belongs to `(quatLeftJ hcompat).quaternionicCommutant`. -/
theorem forall_quat_smul_map_iff_mem_quaternionicCommutant [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (hcompat : ∀ (z : ℂ) (w : W), Quaternion.ofComplex z • w = z • w) (T : Module.End ℂ W) :
    (∀ (q : ℍ[ℝ]) (w : W), T (q • w) = q • T w) ↔
      T ∈ (quatLeftJ hcompat).quaternionicCommutant := by
  have hlin : IsLinearMap ℂ (T : W → W) := ⟨T.map_add, T.map_smul⟩
  exact ⟨fun hq w ↦ hq _ w,
    fun hT q w ↦ ((isLinearMap_quaternion_iff hcompat T).mpr ⟨hlin, hT⟩).map_smul q w⟩

/-- Promote a `ℂ`-linear endomorphism `T ∈ (quatLeftJ hcompat).quaternionicCommutant` to a bundled
`ℍ[ℝ]`-linear endomorphism `W →ₗ[ℍ[ℝ]] W`. -/
@[expose]
def toQuatLinearMap [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (hcompat : ∀ (z : ℂ) (w : W), Quaternion.ofComplex z • w = z • w)
    (T : Module.End ℂ W) (hT : T ∈ (quatLeftJ hcompat).quaternionicCommutant) :
    W →ₗ[ℍ[ℝ]] W where
  toFun := T
  map_add' := T.map_add
  map_smul' q w := (forall_quat_smul_map_iff_mem_quaternionicCommutant hcompat T).mpr hT q w

/-- Evaluation formula for `LinearMap.toQuatLinearMap`: its underlying function agrees with `T`. -/
@[simp, grind =]
theorem toQuatLinearMap_apply [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (hcompat : ∀ (z : ℂ) (w : W), Quaternion.ofComplex z • w = z • w)
    (T : Module.End ℂ W) (hT : T ∈ (quatLeftJ hcompat).quaternionicCommutant) (w : W) :
    toQuatLinearMap hcompat T hT w = T w := (rfl)

end LeftQuatModule

end LinearMap

namespace Quaternion

section ComplexDimension

private def CompatCarrier {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℍ[ℝ] W]
    (_hcompat : ∀ (z : ℂ) (w : W), Quaternion.ofComplex z • w = z • w) := W

section CompatInstances
variable {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℍ[ℝ] W]
  (hcompat : ∀ (z : ℂ) (w : W), Quaternion.ofComplex z • w = z • w)

private instance instAddCommGroupCompatCarrier :
    AddCommGroup (CompatCarrier hcompat) := ‹AddCommGroup W›

private noncomputable instance instModuleComplexCompatCarrier :
    Module ℂ (CompatCarrier hcompat) := ‹Module ℂ W›

private noncomputable instance instModuleRealCompatCarrier :
    Module ℝ (CompatCarrier hcompat) :=
  Module.complexToReal (CompatCarrier hcompat)

private instance instIsScalarTowerRealComplexCompatCarrier :
    IsScalarTower ℝ ℂ (CompatCarrier hcompat) := IsScalarTower.complexToReal

private instance instModuleQuaternionCompatCarrier :
    Module ℍ[ℝ] (CompatCarrier hcompat) := ‹Module ℍ[ℝ] W›

private instance instIsScalarTowerRealQuaternionCompatCarrier :
    IsScalarTower ℝ ℍ[ℝ] (CompatCarrier hcompat) where
  smul_assoc r q w := by
    let w₀ : W := w
    change (r • q) • w₀ = (r : ℂ) • (q • w₀)
    rw [← hcompat (r : ℂ) (q • w₀), Algebra.smul_def, mul_smul]
    rfl

end CompatInstances

/-- Any finite-dimensional left `ℍ[ℝ]`-module `W` with compatible `ℂ`-action is finite-dimensional
over `ℂ`. -/
theorem finite_complex_of_quat {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℍ[ℝ] W]
    (hcompat : ∀ (z : ℂ) (w : W), Quaternion.ofComplex z • w = z • w) [Module.Finite ℍ[ℝ] W] :
    Module.Finite ℂ W := by
  have : Module.Finite ℍ[ℝ] (CompatCarrier hcompat) := ‹Module.Finite ℍ[ℝ] W›
  have : Module.Finite ℝ (CompatCarrier hcompat) :=
    Module.Finite.trans ℍ[ℝ] (CompatCarrier hcompat)
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ (CompatCarrier hcompat)

/-- For any left `ℍ[ℝ]`-module `W` with `Quaternion.ofComplex`-compatible complex scalar action,
`Module.finrank ℂ W = 2 * Module.finrank ℍ[ℝ] W`. -/
theorem finrank_complex_eq_two_mul_finrank {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℍ[ℝ] W]
    (hcompat : ∀ (z : ℂ) (w : W), Quaternion.ofComplex z • w = z • w) :
    Module.finrank ℂ W = 2 * Module.finrank ℍ[ℝ] W := by
  have hR2 : Module.finrank ℝ (CompatCarrier hcompat) =
      2 * Module.finrank ℂ (CompatCarrier hcompat) :=
    TauCeti.finrank_real_eq_two_mul_finrank_complex
  have hR4 : Module.finrank ℝ (CompatCarrier hcompat) =
      4 * Module.finrank ℍ[ℝ] (CompatCarrier hcompat) :=
    finrank_real_eq_four_mul_finrank
  have hC : Module.finrank ℂ (CompatCarrier hcompat) = Module.finrank ℂ W := rfl
  have hH : Module.finrank ℍ[ℝ] (CompatCarrier hcompat) = Module.finrank ℍ[ℝ] W := rfl
  omega

end ComplexDimension

end Quaternion

/-! ### 5. Kramers plane self-reproduction and Kramers degeneracy extensions -/

namespace LinearMap.IsQuaternionicMap

section KramersPlane

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {J : V →ₗ⋆[ℂ] V}

/-- Mapping the Kramers plane `PaperLib.LinearMap.kramersPlane J v` under `J` reproduces itself. -/
theorem map_kramersPlane (hJ : PaperLib.LinearMap.IsQuaternionicMap J) (v : V) :
    (PaperLib.LinearMap.kramersPlane J v).map J = PaperLib.LinearMap.kramersPlane J v := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩; exact hJ.mapsTo_kramersPlane v x hx
  · intro x hx
    exact ⟨-J x, neg_mem (hJ.mapsTo_kramersPlane v x hx), by simp [hJ.apply_apply]⟩

end KramersPlane

section KramersDegeneracy

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
  {J : V →ₗ⋆[ℂ] V}

/-- For `T ∈ J.quaternionicCommutant`, `star μ` is an eigenvalue of `T` if and only if `μ` is an
eigenvalue of `T`. -/
theorem hasEigenvalue_star_iff (hJ : PaperLib.LinearMap.IsQuaternionicMap J) {T : Module.End ℂ V}
    (hT : T ∈ J.quaternionicCommutant) (μ : ℂ) :
    T.HasEigenvalue (star μ) ↔ T.HasEigenvalue μ := by
  rw [Complex.star_def]
  simp only [Module.End.hasEigenvalue_iff, ← Submodule.nontrivial_iff_ne_bot]
  exact (hJ.eigenspaceEquiv (mem_quaternionicCommutant_iff.mp hT) μ).toEquiv.symm.nontrivial_congr

/-- **Kramers degeneracy (evenness)**: on a finite-dimensional complex vector space `V`, every
self-conjugate eigenspace (`star μ = μ`) of an operator `T ∈ J.quaternionicCommutant` has even
complex dimension. -/
theorem even_finrank_eigenspace_of_star_eq [Module.Finite ℂ V]
    (hJ : PaperLib.LinearMap.IsQuaternionicMap J) {T : Module.End ℂ V}
    (hT : T ∈ J.quaternionicCommutant) {μ : ℂ} (hμ : star μ = μ) :
    Even (Module.finrank ℂ (T.eigenspace μ)) :=
  hJ.even_finrank_of_invariant fun v hv ↦ by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [mem_quaternionicCommutant_iff.mp hT v, hv, map_smulₛₗ, starRingEnd_apply, hμ]

/-- **Kramers degeneracy (multiplicity at least two)**: if `V` is finite-dimensional over `ℂ`,
`T ∈ J.quaternionicCommutant`, `star μ = μ`, and `μ` is an eigenvalue of `T`, then
`2 ≤ Module.finrank ℂ (T.eigenspace μ)`. -/
theorem two_le_finrank_eigenspace_of_hasEigenvalue [Module.Finite ℂ V]
    (hJ : PaperLib.LinearMap.IsQuaternionicMap J) {T : Module.End ℂ V}
    (hT : T ∈ J.quaternionicCommutant) {μ : ℂ} (hμ : star μ = μ) (heig : T.HasEigenvalue μ) :
    2 ≤ Module.finrank ℂ (T.eigenspace μ) := by
  obtain ⟨m, hm⟩ := even_finrank_eigenspace_of_star_eq hJ hT hμ
  have : Nontrivial (T.eigenspace μ) :=
    Submodule.nontrivial_iff_ne_bot.mpr (Module.End.hasEigenvalue_iff.mp heig)
  have hpos : 0 < Module.finrank ℂ (T.eigenspace μ) := Module.finrank_pos
  omega

/-- Real-eigenvalue specialization of `two_le_finrank_eigenspace_of_hasEigenvalue`: every real
eigenvalue `(r : ℂ)` of `T ∈ J.quaternionicCommutant` on a finite-dimensional complex vector space
has geometric multiplicity at least `2`. -/
theorem two_le_finrank_eigenspace_real_of_hasEigenvalue [Module.Finite ℂ V]
    (hJ : PaperLib.LinearMap.IsQuaternionicMap J) {T : Module.End ℂ V}
    (hT : T ∈ J.quaternionicCommutant) {r : ℝ} (heig : T.HasEigenvalue (r : ℂ)) :
    2 ≤ Module.finrank ℂ (T.eigenspace (r : ℂ)) :=
  two_le_finrank_eigenspace_of_hasEigenvalue hJ hT (Complex.conj_ofReal r) heig

end KramersDegeneracy

end LinearMap.IsQuaternionicMap

end
