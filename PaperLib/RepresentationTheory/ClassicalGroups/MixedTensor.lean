/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Algebra.BrauerAlgebra.Walled
public import PaperLib.LinearAlgebra.Matrix.PartialTranspose.Basic
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.RepresentationTheory.ClassicalGroups.BrauerGenerators.Orthogonal.Action
public import TauCeti.RepresentationTheory.ClassicalGroups.BrauerGenerators.Orthogonal.Faithful
public import TauCeti.RepresentationTheory.ClassicalGroups.Rational
public import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.GeneralLinear

import Mathlib.LinearAlgebra.Trace

/-!
# Mixed Tensor Representations, Walled Brauer Actions, and Schur–Weyl Duality

This module develops the representation theory of mixed tensor space
`MixedTensor.MixedTensorSpace R N m n := (⨂[R]^m (Fin N → R)) ⊗[R] (⨂[R]^n (Dual R (Fin N → R)))`
under the diagonal general-linear action `MixedTensor.mixedTensorRep` and the walled Brauer action
`MixedTensor.walledBrauerAction`.

## Main declarations

* `MixedTensor.MixedTensorSpace`, `MixedTensor.mixedTensorRep`, `MixedTensor.mixedTensorBasis`,
  `MixedTensor.mixedTensorEquivTensorPower`, `MixedTensor.mixedTensorUnitaryRep`: mixed tensor
  space of contravariant rank `m` and covariant rank `n`, its monomial–dual basis, its
  `GL_N` and `U(N)` representations, rationality over `ℂ`, and rank `N ^ (m + n)`.
* `MixedTensor.walledBrauerAction`, `MixedTensor.partialTransposeEndEquiv`: the action of
  `PaperLib.WalledBrauer.walledSubalgebra R (N : R) m n` on `MixedTensorSpace R N m n` and the
  partial transposition linear equivalence intertwining
  `walledBrauerAction ∘ partialTransposeGroupAlg` with `TauCeti.permTensorActionAlgHom` (and
  conjugating `mixedTensorRep` to `tensorPowerRep`).
* `MixedTensor.trace_mixedMap_mul_walledBrauerAction`: trace identity under partial
  transposition at arbitrary matrix dimension `M`.
* `MixedTensor.centralizer_range_mixedTensorRep_eq_range_walledBrauerAction`,
  `MixedTensor.centralizer_range_mixedTensorUnitaryRep_eq_range_walledBrauerAction`: mixed-tensor
  Schur–Weyl duality over infinite fields with `NeZero ((m + n)! : k)` and for `U(N)` over `ℂ`.
* `MixedTensor.walledBrauerAction_partialTransposeGroupAlg_eq_zero_iff`,
  `MixedTensor.walledBrauerAction_injective_of_le`: kernel equivalence with `S_{m+n}` on
  `(R^N)^{⊗(m+n)}` and faithfulness for `m + n ≤ N`.
-/

public section

open Matrix PiTensorProduct TauCeti PaperLib.WalledBrauer
open scoped Kronecker Nat TensorProduct

universe u

namespace MixedTensor

/-! ### 1. Mixed Tensor Space, Basis, and General-Linear / Unitary Representations -/

section MixedSpace

/-- Mixed tensor space `(R^N)^{⊗ m} ⊗ ((R^N)^*)^{⊗ n}` of contravariant rank `m` and covariant
rank `n` over a commutative semiring `R`. -/
abbrev MixedTensorSpace (R : Type u) (N m n : ℕ) [CommSemiring R] : Type u :=
  (⨂[R]^m (Fin N → R)) ⊗[R] (⨂[R]^n (Module.Dual R (Fin N → R)))

/-- The diagonal action of `GL(N, R)` on `MixedTensorSpace R N m n`, acting by `stdRep` on the
first `m` tensor factors and `stdDualRep` on the last `n` dual factors. -/
noncomputable def mixedTensorRep (R : Type u) (N m n : ℕ) [CommRing R] :
    Representation R (GL (Fin N) R) (MixedTensorSpace R N m n) :=
  ((stdRep R N).tensorPower m).tprod ((stdDualRep R N).tensorPower n)

/-- Definitional expansion of `MixedTensor.mixedTensorRep`. -/
theorem mixedTensorRep_def (R : Type u) (N m n : ℕ) [CommRing R] :
    mixedTensorRep R N m n = ((stdRep R N).tensorPower m).tprod ((stdDualRep R N).tensorPower n) :=
  by rfl

/-- Evaluation of `MixedTensor.mixedTensorRep` as a tensor product of endomorphisms. -/
@[simp]
theorem mixedTensorRep_apply (R : Type u) (N m n : ℕ) [CommRing R] (g : GL (Fin N) R) :
    mixedTensorRep R N m n g =
      TensorProduct.map (tensorPowerRep R N m g) (((stdDualRep R N).tensorPower n) g) := by
  rfl

/-- Action of `MixedTensor.mixedTensorRep` on a pure tensor `x ⊗ₜ y`. -/
theorem mixedTensorRep_tmul (R : Type u) (N m n : ℕ) [CommRing R] (g : GL (Fin N) R)
    (x : ⨂[R]^m (Fin N → R)) (y : ⨂[R]^n (Module.Dual R (Fin N → R))) :
    mixedTensorRep R N m n g (x ⊗ₜ y) =
      tensorPowerRep R N m g x ⊗ₜ ((stdDualRep R N).tensorPower n g y) := by
  rfl

/-- Canonical monomial–dual basis of `MixedTensorSpace R N m n`, indexed by pairs
`(Fin m → Fin N) × (Fin n → Fin N)`. -/
noncomputable def mixedTensorBasis (R : Type u) (N m n : ℕ) [CommSemiring R] :
    Module.Basis ((Fin m → Fin N) × (Fin n → Fin N)) R (MixedTensorSpace R N m n) :=
  (tensorPowerBasis R N m).tensorProduct
    (Basis.piTensorProduct fun _ : Fin n ↦ (Pi.basisFun R (Fin N)).dualBasis)

/-- Definitional expansion of `MixedTensor.mixedTensorBasis`. -/
theorem mixedTensorBasis_def (R : Type u) (N m n : ℕ) [CommSemiring R] :
    mixedTensorBasis R N m n =
      (tensorPowerBasis R N m).tensorProduct
        (Basis.piTensorProduct fun _ : Fin n ↦ (Pi.basisFun R (Fin N)).dualBasis) := by
  rfl

/-- Applying `MixedTensor.mixedTensorBasis` to `(u, v)` gives the tensor product of the
corresponding covariant and contravariant pure basis tensors. -/
@[simp]
theorem mixedTensorBasis_apply (R : Type u) (N m n : ℕ) [CommSemiring R]
    (u : Fin m → Fin N) (v : Fin n → Fin N) :
    mixedTensorBasis R N m n (u, v) =
      tensorPowerBasis R N m u ⊗ₜ
        PiTensorProduct.tprod R (fun j : Fin n ↦ (Pi.basisFun R (Fin N)).dualBasis (v j)) := by
  rw [mixedTensorBasis_def, Module.Basis.tensorProduct_apply, Basis.piTensorProduct_apply]

/-- `MixedTensorSpace R N m n` is a free `R`-module. -/
scoped instance instModuleFreeMixedTensorSpace (R : Type u) (N m n : ℕ) [CommSemiring R] :
    Module.Free R (MixedTensorSpace R N m n) :=
  .of_basis (mixedTensorBasis R N m n)

/-- `MixedTensorSpace R N m n` is a finitely generated `R`-module. -/
scoped instance instModuleFiniteMixedTensorSpace (R : Type u) (N m n : ℕ) [CommSemiring R] :
    Module.Finite R (MixedTensorSpace R N m n) :=
  .of_basis (mixedTensorBasis R N m n)

/-- Over a commutative semiring satisfying `StrongRankCondition`, `MixedTensorSpace R N m n` has
rank `N ^ (m + n)`. -/
theorem finrank_mixedTensorSpace (R : Type u) (N m n : ℕ) [CommSemiring R]
    [StrongRankCondition R] :
    Module.finrank R (MixedTensorSpace R N m n) = N ^ (m + n) := by
  rw [Module.finrank_eq_card_basis (mixedTensorBasis R N m n), Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    pow_add]

/-- Canonical equivalence concatenating `(Fin m → α) × (Fin n → α)` into `Fin (m + n) → α` via
`finSumFinEquiv`. -/
def splitIndexEquiv (m n : ℕ) (α : Type*) : (Fin m → α) × (Fin n → α) ≃ (Fin (m + n) → α) where
  toFun p := Sum.elim p.1 p.2 ∘ finSumFinEquiv.symm
  invFun w := (w ∘ Fin.castAdd n, w ∘ Fin.natAdd m)
  left_inv p := by
    ext i <;> simp
  right_inv w := by
    ext k
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
    rcases s with i | j <;> simp

/-- Definitional expansion of `MixedTensor.splitIndexEquiv`. -/
theorem splitIndexEquiv_def (m n : ℕ) (α : Type*) (p : (Fin m → α) × (Fin n → α)) :
    splitIndexEquiv m n α p = Sum.elim p.1 p.2 ∘ finSumFinEquiv.symm := by
  rfl

/-- Evaluating `MixedTensor.splitIndexEquiv` on `(u, v)`. -/
@[simp]
theorem splitIndexEquiv_apply (m n : ℕ) {α : Type*} (u : Fin m → α) (v : Fin n → α)
    (k : Fin (m + n)) :
    splitIndexEquiv m n α (u, v) k = Sum.elim u v (finSumFinEquiv.symm k) := by
  rfl

/-- Evaluating `(MixedTensor.splitIndexEquiv m n α).symm` on `w`. -/
@[simp]
theorem splitIndexEquiv_symm_apply (m n : ℕ) {α : Type*} (w : Fin (m + n) → α) :
    (splitIndexEquiv m n α).symm w = (w ∘ Fin.castAdd n, w ∘ Fin.natAdd m) := by
  rfl

theorem splitIndexEquiv_castAdd (m n : ℕ) {α : Type*} (u : Fin m → α) (v : Fin n → α)
    (i : Fin m) :
    splitIndexEquiv m n α (u, v) (Fin.castAdd n i) = u i := by
  simp [splitIndexEquiv_apply]

theorem splitIndexEquiv_natAdd (m n : ℕ) {α : Type*} (u : Fin m → α) (v : Fin n → α)
    (j : Fin n) :
    splitIndexEquiv m n α (u, v) (Fin.natAdd m j) = v j := by
  simp [splitIndexEquiv_apply]

/-- Canonical linear equivalence identifying `MixedTensorSpace R N m n` with `(R^N)^{⊗ (m + n)}`
by transporting `mixedTensorBasis` to `tensorPowerBasis` along `splitIndexEquiv`. -/
noncomputable def mixedTensorEquivTensorPower (R : Type u) (N m n : ℕ) [CommSemiring R] :
    MixedTensorSpace R N m n ≃ₗ[R] (⨂[R]^(m + n) (Fin N → R)) :=
  (mixedTensorBasis R N m n).equiv (tensorPowerBasis R N (m + n)) (splitIndexEquiv m n (Fin N))

/-- Definitional expansion of `MixedTensor.mixedTensorEquivTensorPower`. -/
theorem mixedTensorEquivTensorPower_def (R : Type u) (N m n : ℕ) [CommSemiring R] :
    mixedTensorEquivTensorPower R N m n =
      (mixedTensorBasis R N m n).equiv (tensorPowerBasis R N (m + n))
        (splitIndexEquiv m n (Fin N)) := by
  rfl

theorem mixedTensorEquivTensorPower_apply_basis (R : Type u) (N m n : ℕ) [CommSemiring R]
    (u : Fin m → Fin N) (v : Fin n → Fin N) :
    mixedTensorEquivTensorPower R N m n (mixedTensorBasis R N m n (u, v)) =
      tensorPowerBasis R N (m + n) (splitIndexEquiv m n (Fin N) (u, v)) := by
  rw [mixedTensorEquivTensorPower_def, Module.Basis.equiv_apply]

theorem mixedTensorEquivTensorPower_symm_apply_basis (R : Type u) (N m n : ℕ) [CommSemiring R]
    (w : Fin (m + n) → Fin N) :
    (mixedTensorEquivTensorPower R N m n).symm (tensorPowerBasis R N (m + n) w) =
      mixedTensorBasis R N m n ((splitIndexEquiv m n (Fin N)).symm w) := by
  apply (mixedTensorEquivTensorPower R N m n).injective
  rw [LinearEquiv.apply_symm_apply, mixedTensorEquivTensorPower_apply_basis, Equiv.apply_symm_apply]

private theorem toMatrix_tensorProduct_map {α β M₁ M₂ : Type*} (R : Type u) [CommSemiring R]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    (b₁ : Module.Basis α R M₁) (b₂ : Module.Basis β R M₂)
    (f₁ : Module.End R M₁) (f₂ : Module.End R M₂) :
    LinearMap.toMatrix (b₁.tensorProduct b₂) (b₁.tensorProduct b₂) (TensorProduct.map f₁ f₂) =
      LinearMap.toMatrix b₁ b₁ f₁ ⊗ₖ LinearMap.toMatrix b₂ b₂ f₂ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [LinearMap.toMatrix_apply, smul_eq_mul, mul_comm]

private theorem toMatrix_dualBasis_transpose {M : Type*} {ι : Type*} (R : Type u)
    [CommSemiring R] [Fintype ι] [DecidableEq ι] [AddCommMonoid M] [Module R M]
    (b : Module.Basis ι R M) (f : Module.End R M) :
    LinearMap.toMatrix b.dualBasis b.dualBasis (Module.Dual.transpose (R := R) f) =
      (LinearMap.toMatrix b b f)ᵀ := by
  ext i j
  simp [LinearMap.toMatrix_apply, Module.Dual.transpose_apply]

private theorem toMatrix_piTensorProductMap_dualBasis {M : Type*} {ι : Type*} (R : Type u)
    [CommSemiring R] [Fintype ι] [DecidableEq ι] [AddCommMonoid M] [Module R M]
    (b : Module.Basis ι R M) (n : ℕ) (f : Fin n → Module.End R M) :
    LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin n ↦ b.dualBasis)
        (Basis.piTensorProduct fun _ : Fin n ↦ b.dualBasis)
        (PiTensorProduct.map fun j ↦ Module.Dual.transpose (R := R) (f j)) =
      Matrix.of fun v u : Fin n → ι ↦ ∏ j : Fin n, (LinearMap.toMatrix b b (f j)) (u j) (v j) := by
  ext v u
  simp [LinearMap.toMatrix_apply, Basis.piTensorProduct_repr_tprod_apply,
    Module.Dual.transpose_apply]

private theorem toMatrix_stdRep_eq (R : Type u) [CommSemiring R] (N : ℕ)
    (A : Matrix (Fin N) (Fin N) R) :
    LinearMap.toMatrix (Pi.basisFun R (Fin N)) (Pi.basisFun R (Fin N))
        (Matrix.mulVecLin A) = A := by
  ext i j
  simp

/-- In `MixedTensor.mixedTensorBasis`, the diagonal action `mixedTensorRep R N m n g` has matrix
`g^{⊗ m} ⊗ₖ ((g⁻¹)^{⊗ n})ᵀ`. -/
theorem toMatrix_mixedTensorRep (R : Type u) (N m n : ℕ) [CommRing R] (g : GL (Fin N) R) :
    LinearMap.toMatrix (mixedTensorBasis R N m n) (mixedTensorBasis R N m n)
        (mixedTensorRep R N m n g) =
      (g : Matrix (Fin N) (Fin N) R).kroneckerPower (Fin m) ⊗ₖ
        (((g⁻¹ : GL (Fin N) R) : Matrix (Fin N) (Fin N) R).kroneckerPower (Fin n))ᵀ := by
  rw [mixedTensorBasis_def, mixedTensorRep_apply, toMatrix_tensorProduct_map]
  congr 1
  · rw [tensorPowerRep, Representation.tensorPower_apply]
    simp_rw [stdRep_apply]
    exact (g : Matrix (Fin N) (Fin N) R).toMatrix_piTensorProductMap_tensorPowerBasis
  · rw [Representation.tensorPower_apply]
    simp_rw [stdDualRep_apply]
    rw [toMatrix_piTensorProductMap_dualBasis, toMatrix_stdRep_eq]
    ext v u
    simp [Matrix.kroneckerPower_apply]

private theorem isRationalRep_stdDualRep (N : ℕ) : IsRationalRep (stdDualRep ℂ N) := by
  refine (isRationalRep_iff_forall_mem_rationalFunctions
    (Pi.basisFun ℂ (Fin N)).dualBasis).mpr fun i j ↦ ?_
  have hentry :
      (fun g : GL (Fin N) ℂ ↦
        LinearMap.toMatrix (Pi.basisFun ℂ (Fin N)).dualBasis (Pi.basisFun ℂ (Fin N)).dualBasis
          (stdDualRep ℂ N g) i j) =
        fun g : GL (Fin N) ℂ ↦
          ((g⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) j i := by
    funext g
    rw [stdDualRep_apply, toMatrix_dualBasis_transpose, toMatrix_stdRep_eq]
    rfl
  rw [hentry]
  exact TauCeti.Matrix.GeneralLinearGroup.entry_inv_mem_rationalFunctions j i

/-- Over `ℂ`, the mixed tensor representation `mixedTensorRep ℂ N m n` is a rational
representation of `GL(N, ℂ)`. -/
theorem isRationalRep_mixedTensorRep (N m n : ℕ) : IsRationalRep (mixedTensorRep ℂ N m n) :=
  ((isPolynomialRep_stdRep N).isRationalRep.tensorPower m).tprod
    ((isRationalRep_stdDualRep N).tensorPower n)

/-- Restriction of `mixedTensorRep ℂ N m n` along `Unitary.toUnits` to the compact unitary group
`U(N)`. -/
noncomputable def mixedTensorUnitaryRep (N m n : ℕ) :
    Representation ℂ (Matrix.unitaryGroup (Fin N) ℂ) (MixedTensorSpace ℂ N m n) :=
  (mixedTensorRep ℂ N m n).comp Unitary.toUnits

/-- Definitional expansion of `MixedTensor.mixedTensorUnitaryRep`. -/
theorem mixedTensorUnitaryRep_def (N m n : ℕ) :
    mixedTensorUnitaryRep N m n = (mixedTensorRep ℂ N m n).comp Unitary.toUnits := by
  rfl

@[simp]
theorem mixedTensorUnitaryRep_apply (N m n : ℕ) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    mixedTensorUnitaryRep N m n U = mixedTensorRep ℂ N m n (Unitary.toUnits U) := by
  rfl

end MixedSpace

/-! ### 2. Walled Brauer Action, Partial Transposition, and Trace Identity -/

section WalledActionAndPartialTranspose

/-- The algebra homomorphism from `PaperLib.WalledBrauer.walledSubalgebra R (N : R) m n` to
`Module.End R (MixedTensorSpace R N m n)`, obtained by conjugating `TauCeti.brauerActionOrth`
by `mixedTensorEquivTensorPower`. -/
noncomputable def walledBrauerAction (R : Type u) (N m n : ℕ) [CommSemiring R] :
    walledSubalgebra R (N : R) m n →ₐ[R] Module.End R (MixedTensorSpace R N m n) :=
  ((mixedTensorEquivTensorPower R N m n).symm.conjAlgEquiv R).toAlgHom.comp
    ((brauerActionOrth R N (m + n)).comp (walledSubalgebra R (N : R) m n).val)

/-- Definitional expansion of `MixedTensor.walledBrauerAction`. -/
theorem walledBrauerAction_def (R : Type u) (N m n : ℕ) [CommSemiring R] :
    walledBrauerAction R N m n =
      ((mixedTensorEquivTensorPower R N m n).symm.conjAlgEquiv R).toAlgHom.comp
        ((brauerActionOrth R N (m + n)).comp (walledSubalgebra R (N : R) m n).val) := by
  rfl

/-- Applying `MixedTensor.walledBrauerAction` conjugates `TauCeti.brauerActionOrth` by
`mixedTensorEquivTensorPower`. -/
theorem walledBrauerAction_apply (R : Type u) (N m n : ℕ) [CommSemiring R]
    (x : walledSubalgebra R (N : R) m n) :
    walledBrauerAction R N m n x =
      (mixedTensorEquivTensorPower R N m n).symm.toLinearMap ∘ₗ
        brauerActionOrth R N (m + n) x.1 ∘ₗ
        (mixedTensorEquivTensorPower R N m n).toLinearMap := by
  rfl

private theorem mixedTensorBasis_repr_symm (R : Type u) (N m n : ℕ) [CommSemiring R]
    (y : ⨂[R]^(m + n) (Fin N → R)) (p : (Fin m → Fin N) × (Fin n → Fin N)) :
    (mixedTensorBasis R N m n).repr ((mixedTensorEquivTensorPower R N m n).symm y) p =
      (tensorPowerBasis R N (m + n)).repr y (splitIndexEquiv m n (Fin N) p) := by
  rw [← Module.Basis.coord_apply]
  conv_lhs => rw [← (tensorPowerBasis R N (m + n)).sum_repr y]
  rw [map_sum, map_sum]
  simp_rw [map_smul, smul_eq_mul, mixedTensorEquivTensorPower_symm_apply_basis,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single (splitIndexEquiv m n (Fin N) p) (fun w _ hw ↦ by
    have hne : (splitIndexEquiv m n (Fin N)).symm w ≠ p := fun h ↦
      hw ((Equiv.symm_apply_eq (splitIndexEquiv m n (Fin N))).mp h)
    simp only [hne, ↓reduceIte, mul_zero]) (by simp)]
  simp only [Equiv.symm_apply_apply, ↓reduceIte, mul_one]

private theorem toMatrix_conj_mixedTensorEquiv (R : Type u) (N m n : ℕ) [CommSemiring R]
    (T : Module.End R (⨂[R]^(m + n) (Fin N → R))) :
    LinearMap.toMatrix (mixedTensorBasis R N m n) (mixedTensorBasis R N m n)
        ((mixedTensorEquivTensorPower R N m n).symm.toLinearMap ∘ₗ T ∘ₗ
          (mixedTensorEquivTensorPower R N m n).toLinearMap) =
      (LinearMap.toMatrix (tensorPowerBasis R N (m + n)) (tensorPowerBasis R N (m + n)) T).submatrix
        (splitIndexEquiv m n (Fin N)) (splitIndexEquiv m n (Fin N)) := by
  ext p q
  rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    mixedTensorEquivTensorPower_apply_basis, Matrix.submatrix_apply, LinearMap.toMatrix_apply]
  exact mixedTensorBasis_repr_symm R N m n (T (tensorPowerBasis R N (m + n)
    (splitIndexEquiv m n (Fin N) q))) p

/-- Matrix of `walledBrauerAction R N m n ⟨of D, hD⟩` in `mixedTensorBasis R N m n`. -/
theorem toMatrix_walledBrauerAction_of (R : Type u) (N m n : ℕ) [CommSemiring R]
    {D : BrauerDiagram (m + n)} (hD : IsWalled m n D) :
    LinearMap.toMatrix (mixedTensorBasis R N m n) (mixedTensorBasis R N m n)
        (walledBrauerAction R N m n ⟨BrauerAlgebra.of D, of_mem_walledSubalgebra hD⟩) =
      (D.orthogonalActionMatrix R (Fin N)).submatrix
        (splitIndexEquiv m n (Fin N)) (splitIndexEquiv m n (Fin N)) := by
  rw [walledBrauerAction_apply, toMatrix_conj_mixedTensorEquiv, brauerActionOrth_of,
    LinearMap.toMatrix_toLin]

private theorem elim_splitIndexEquiv_comp_wallRightSwap (m n : ℕ) {α : Type*}
    (u₁ v₁ : Fin m → α) (u₂ v₂ : Fin n → α) :
    Sum.elim (splitIndexEquiv m n α (u₁, u₂)) (splitIndexEquiv m n α (v₁, v₂)) ∘
        wallRightSwap m n =
      Sum.elim (splitIndexEquiv m n α (u₁, v₂)) (splitIndexEquiv m n α (v₁, u₂)) := by
  funext x
  obtain ⟨k, rfl⟩ := (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).surjective x
  rcases k with (i | j) | (i | j)
  · rw [Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left,
      wallRightSwap_inl_of_lt m n (by simp)]
    simp
  · rw [Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_right,
      wallRightSwap_inl_of_le m n (by simp)]
    simp
  · rw [Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_left,
      wallRightSwap_inr_of_lt m n (by simp)]
    simp
  · rw [Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right,
      wallRightSwap_inr_of_le m n (by simp)]
    simp

private theorem partialTransposeRight_submatrix_orthogonalActionMatrix (R : Type u) [CommSemiring R]
    (N m n : ℕ) (D : BrauerDiagram (m + n)) :
    PaperLib.Matrix.partialTransposeRight
        ((D.orthogonalActionMatrix R (Fin N)).submatrix
          (splitIndexEquiv m n (Fin N)) (splitIndexEquiv m n (Fin N))) =
      ((partialTransposeDiagram m n D).orthogonalActionMatrix R (Fin N)).submatrix
        (splitIndexEquiv m n (Fin N)) (splitIndexEquiv m n (Fin N)) := by
  ext ⟨v₁, v₂⟩ ⟨u₁, u₂⟩
  simp only [PaperLib.Matrix.partialTransposeRight_apply, Matrix.submatrix_apply,
    BrauerDiagram.orthogonalActionMatrix_apply,
    isConstantOnArcs_partialTransposeDiagram_iff, elim_splitIndexEquiv_comp_wallRightSwap]

/-- Linear equivalence performing partial transposition on the right `n` tensor factors of
`End_R (MixedTensorSpace R N m n)`, mapping into `End_R ((R^N)^{⊗ (m + n)})`. -/
noncomputable def partialTransposeEndEquiv (R : Type u) (N m n : ℕ) [CommSemiring R] :
    Module.End R (MixedTensorSpace R N m n) ≃ₗ[R] Module.End R (⨂[R]^(m + n) (Fin N → R)) :=
  (LinearMap.toMatrix (mixedTensorBasis R N m n) (mixedTensorBasis R N m n)).trans
    ((PaperLib.Matrix.partialTransposeRightLinearEquiv
        (Fin m → Fin N) (Fin n → Fin N) R R).trans
      ((Matrix.reindexLinearEquiv R R
          (splitIndexEquiv m n (Fin N)) (splitIndexEquiv m n (Fin N))).trans
        (LinearMap.toMatrix (tensorPowerBasis R N (m + n)) (tensorPowerBasis R N (m + n))).symm))

/-- Definitional expansion of `MixedTensor.partialTransposeEndEquiv`. -/
theorem partialTransposeEndEquiv_def (R : Type u) (N m n : ℕ) [CommSemiring R] :
    partialTransposeEndEquiv R N m n =
      (LinearMap.toMatrix (mixedTensorBasis R N m n) (mixedTensorBasis R N m n)).trans
        ((PaperLib.Matrix.partialTransposeRightLinearEquiv
            (Fin m → Fin N) (Fin n → Fin N) R R).trans
          ((Matrix.reindexLinearEquiv R R
              (splitIndexEquiv m n (Fin N)) (splitIndexEquiv m n (Fin N))).trans
            (LinearMap.toMatrix
              (tensorPowerBasis R N (m + n)) (tensorPowerBasis R N (m + n))).symm)) := by
  rfl

/-- Matrix of `partialTransposeEndEquiv R N m n f` in `tensorPowerBasis`. -/
@[simp]
theorem toMatrix_partialTransposeEndEquiv (R : Type u) (N m n : ℕ) [CommSemiring R]
    (f : Module.End R (MixedTensorSpace R N m n)) :
    LinearMap.toMatrix (tensorPowerBasis R N (m + n)) (tensorPowerBasis R N (m + n))
        (partialTransposeEndEquiv R N m n f) =
      (PaperLib.Matrix.partialTransposeRight
        (LinearMap.toMatrix (mixedTensorBasis R N m n) (mixedTensorBasis R N m n) f)).submatrix
        (splitIndexEquiv m n (Fin N)).symm (splitIndexEquiv m n (Fin N)).symm := by
  rw [partialTransposeEndEquiv_def]
  simp [Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply]

private theorem partialTransposeEndEquiv_walledBrauerAction_of_perm (R : Type u) (N m n : ℕ)
    [CommSemiring R] (σ : Equiv.Perm (Fin (m + n))) :
    partialTransposeEndEquiv R N m n
        (walledBrauerAction R N m n
          ⟨BrauerAlgebra.of (permToWalled m n σ),
            of_mem_walledSubalgebra (isWalled_permToWalled m n σ)⟩) =
      permTensorAction R N (m + n) σ := by
  apply (LinearMap.toMatrix (tensorPowerBasis R N (m + n))
    (tensorPowerBasis R N (m + n))).injective
  rw [toMatrix_partialTransposeEndEquiv,
    toMatrix_walledBrauerAction_of R N m n (isWalled_permToWalled m n σ),
    partialTransposeRight_submatrix_orthogonalActionMatrix]
  have hsub :
      (((partialTransposeDiagram m n (permToWalled m n σ)).orthogonalActionMatrix R
          (Fin N)).submatrix (splitIndexEquiv m n (Fin N)) (splitIndexEquiv m n (Fin N))).submatrix
        (splitIndexEquiv m n (Fin N)).symm (splitIndexEquiv m n (Fin N)).symm =
        (permToBrauer σ).orthogonalActionMatrix R (Fin N) := by
    rw [permToWalled_def, partialTransposeDiagram_partialTransposeDiagram]
    ext v u
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  rw [hsub, ← brauerActionOrth_of_permToBrauer, brauerActionOrth_of, LinearMap.toMatrix_toLin]

/-- **Commutative square relating `S_{m+n}`, `B(m, n)`, `End(V^{⊗ (m+n)})`, and
`End(V^{⊗ m} ⊗ (V^*)^{⊗ n})`**: partial transposition on endomorphisms intertwines
`walledBrauerAction ∘ partialTransposeGroupAlg` with `permTensorActionAlgHom`. -/
@[simp]
theorem partialTransposeEndEquiv_walledBrauerAction_partialTransposeGroupAlg
    (R : Type u) (N m n : ℕ) [CommSemiring R]
    (a : MonoidAlgebra R (Equiv.Perm (Fin (m + n)))) :
    partialTransposeEndEquiv R N m n
        (walledBrauerAction R N m n (partialTransposeGroupAlg R (N : R) m n a)) =
      permTensorActionAlgHom R N (m + n) a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ r =>
    have hs : MonoidAlgebra.single σ r = r • MonoidAlgebra.single σ (1 : R) := by simp
    rw [hs, map_smul, map_smul, map_smul, map_smul, permTensorActionAlgHom_def,
      Representation.asAlgebraHom_single_one]
    congr 1
    have hpt : (partialTransposeGroupAlg R (N : R) m n (MonoidAlgebra.single σ 1) :
        walledSubalgebra R (N : R) m n) =
        ⟨BrauerAlgebra.of (permToWalled m n σ),
          of_mem_walledSubalgebra (isWalled_permToWalled m n σ)⟩ := by
      apply Subtype.ext
      simp [partialTransposeGroupAlg_single]
    rw [hpt]
    exact partialTransposeEndEquiv_walledBrauerAction_of_perm R N m n σ

/-- Inverse form of the partial-transpose commutativity square: applying `partialTransposeEndEquiv`
to `walledBrauerAction x` gives `permTensorActionAlgHom ((partialTransposeGroupAlg).symm x)`. -/
theorem partialTransposeEndEquiv_walledBrauerAction (R : Type u) (N m n : ℕ) [CommSemiring R]
    (x : walledSubalgebra R (N : R) m n) :
    partialTransposeEndEquiv R N m n (walledBrauerAction R N m n x) =
      permTensorActionAlgHom R N (m + n)
        ((partialTransposeGroupAlg R (N : R) m n).symm x) := by
  have hx :=
    partialTransposeEndEquiv_walledBrauerAction_partialTransposeGroupAlg R N m n
      ((partialTransposeGroupAlg R (N : R) m n).symm x)
  simpa using hx

/-- Partial transposition preserves matrix trace of products:
`trace (A.partialTransposeRight * B.partialTransposeRight) = trace (A * B)`. -/
theorem trace_partialTransposeRight_mul_partialTransposeRight {R α β : Type*} [CommSemiring R]
    [Fintype α] [Fintype β] (A B : Matrix (α × β) (α × β) R) :
    (PaperLib.Matrix.partialTransposeRight A * PaperLib.Matrix.partialTransposeRight B).trace =
      (A * B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    PaperLib.Matrix.partialTransposeRight_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ∑ j : β, ∑ a : α, ∑ b : β, A (i, b) (a, j) * B (a, j) (i, b)
      = ∑ j : β, ∑ b : β, ∑ a : α, A (i, b) (a, j) * B (a, j) (i, b) :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ b : β, ∑ j : β, ∑ a : α, A (i, b) (a, j) * B (a, j) (i, b) := Finset.sum_comm
    _ = ∑ b : β, ∑ a : α, ∑ j : β, A (i, b) (a, j) * B (a, j) (i, b) :=
        Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm

/-- Kronecker-transpose trace identity: `((P ⊗ₖ Qᵀ) * A).trace = ((P ⊗ₖ Q) *
A.partialTransposeRight).trace`. -/
theorem trace_kronecker_transpose_mul {R α β : Type*} [CommSemiring R] [Fintype α] [Fintype β]
    (P : Matrix α α R) (Q : Matrix β β R) (A : Matrix (α × β) (α × β) R) :
    ((P ⊗ₖ Qᵀ) * A).trace = ((P ⊗ₖ Q) * PaperLib.Matrix.partialTransposeRight A).trace := by
  have h := trace_partialTransposeRight_mul_partialTransposeRight (P ⊗ₖ Q)
    (PaperLib.Matrix.partialTransposeRight A)
  simpa [PaperLib.Matrix.partialTransposeRight_kronecker,
    PaperLib.Matrix.partialTransposeRight_partialTransposeRight] using h

private theorem kronecker_split_submatrix_piTensorProductMap {R : Type u} [CommSemiring R]
    (N m n : ℕ) (X : Fin m → ((Fin N → R) →ₗ[R] (Fin N → R)))
    (Y : Fin n → ((Fin N → R) →ₗ[R] (Fin N → R))) :
    (((LinearMap.toMatrix (tensorPowerBasis R N m) (tensorPowerBasis R N m)
          (PiTensorProduct.map X)) ⊗ₖ
        (LinearMap.toMatrix (tensorPowerBasis R N n) (tensorPowerBasis R N n)
          (PiTensorProduct.map Y))).submatrix
        (splitIndexEquiv m n (Fin N)).symm (splitIndexEquiv m n (Fin N)).symm) =
      LinearMap.toMatrix (tensorPowerBasis R N (m + n)) (tensorPowerBasis R N (m + n))
        (PiTensorProduct.map fun k : Fin (m + n) ↦
          Sum.elim X Y (finSumFinEquiv.symm k)) := by
  ext v u
  simp only [Matrix.submatrix_apply, Matrix.kronecker_apply, splitIndexEquiv_symm_apply,
    LinearMap.toMatrix_apply, tensorPowerBasis_def, Basis.piTensorProduct_apply,
    PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply, Pi.basisFun_repr]
  symm
  rw [Fin.prod_univ_add]
  simp only [Function.comp_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr]

/-- **Partial-transposition trace identity** on mixed vs. pure tensor spaces for any dimension `M`
and arbitrary local endomorphisms `X_1, ..., X_m`, `Y_1, ..., Y_n`:
`tr((X^{⊗} ⊗ (Y^*)^{⊗}) ∘ walledBrauerAction (P^t a)) = tr((X^{⊗} ⊗ Y^{⊗}) ∘ permAction a)`. -/
theorem trace_mixedMap_mul_walledBrauerAction (R : Type u) (M m n : ℕ) [CommRing R]
    (X : Fin m → ((Fin M → R) →ₗ[R] (Fin M → R)))
    (Y : Fin n → ((Fin M → R) →ₗ[R] (Fin M → R)))
    (a : MonoidAlgebra R (Equiv.Perm (Fin (m + n)))) :
    LinearMap.trace R (MixedTensorSpace R M m n)
        ((TensorProduct.map (PiTensorProduct.map X)
            (PiTensorProduct.map fun j ↦ Module.Dual.transpose (R := R) (Y j))) *
          walledBrauerAction R M m n (partialTransposeGroupAlg R (M : R) m n a)) =
      LinearMap.trace R (⨂[R]^(m + n) (Fin M → R))
        ((PiTensorProduct.map fun k : Fin (m + n) ↦
            Sum.elim X Y (finSumFinEquiv.symm k)) *
          permTensorActionAlgHom R M (m + n) a) := by
  let bM := mixedTensorBasis R M m n
  let bP := tensorPowerBasis R M (m + n)
  let P : Matrix (Fin m → Fin M) (Fin m → Fin M) R :=
    LinearMap.toMatrix (tensorPowerBasis R M m) (tensorPowerBasis R M m) (PiTensorProduct.map X)
  let Q : Matrix (Fin n → Fin M) (Fin n → Fin M) R :=
    LinearMap.toMatrix (tensorPowerBasis R M n) (tensorPowerBasis R M n) (PiTensorProduct.map Y)
  let A : Matrix ((Fin m → Fin M) × (Fin n → Fin M)) ((Fin m → Fin M) × (Fin n → Fin M)) R :=
    LinearMap.toMatrix bM bM (walledBrauerAction R M m n (partialTransposeGroupAlg R (M : R) m n a))
  have hLHS :
      LinearMap.trace R (MixedTensorSpace R M m n)
          ((TensorProduct.map (PiTensorProduct.map X)
              (PiTensorProduct.map fun j ↦ Module.Dual.transpose (R := R) (Y j))) *
            walledBrauerAction R M m n (partialTransposeGroupAlg R (M : R) m n a)) =
        ((P ⊗ₖ Qᵀ) * A).trace := by
    rw [LinearMap.trace_eq_matrix_trace R bM]
    change ((LinearMap.toMatrixAlgEquiv bM) (_ * _)).trace = _
    rw [map_mul]
    congr 1
    congr 1
    dsimp only [bM]
    change LinearMap.toMatrix _ _ _ = _
    rw [mixedTensorBasis_def, toMatrix_tensorProduct_map]
    congr 1
    rw [toMatrix_piTensorProductMap_dualBasis]
    ext v u
    simp [Q, LinearMap.toMatrix_apply, tensorPowerBasis_def,
      Basis.piTensorProduct_apply, Basis.piTensorProduct_repr_tprod_apply]
  have hRHS :
      LinearMap.trace R (⨂[R]^(m + n) (Fin M → R))
          ((PiTensorProduct.map fun k : Fin (m + n) ↦
              Sum.elim X Y (finSumFinEquiv.symm k)) *
            permTensorActionAlgHom R M (m + n) a) =
        ((P ⊗ₖ Q) * PaperLib.Matrix.partialTransposeRight A).trace := by
    let e := splitIndexEquiv m n (Fin M)
    rw [LinearMap.trace_eq_matrix_trace R bP]
    change ((LinearMap.toMatrixAlgEquiv bP) (_ * _)).trace = _
    rw [map_mul]
    change (LinearMap.toMatrix bP bP _ * LinearMap.toMatrix bP bP _).trace = _
    rw [← partialTransposeEndEquiv_walledBrauerAction_partialTransposeGroupAlg R M m n a,
      toMatrix_partialTransposeEndEquiv, ← kronecker_split_submatrix_piTensorProductMap]
    change (Matrix.reindex e e (P ⊗ₖ Q) *
        Matrix.reindex e e (PaperLib.Matrix.partialTransposeRight A)).trace = _
    rw [← Matrix.coe_reindexLinearEquiv R R e e,
      Matrix.reindexLinearEquiv_mul, Matrix.coe_reindexLinearEquiv]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  rw [hLHS, hRHS, trace_kronecker_transpose_mul]

end WalledActionAndPartialTranspose

/-! ### 3. Commutation, Double Centralizer, and Kernel Characterization -/

section SchurWeylAndKernel

/-- Matrix partial-transpose commutation equivalence: if `Y * Y' = 1` and `Y' * Y = 1`, then
`Commute A (X ⊗ₖ Y'ᵀ) ↔ Commute A.partialTransposeRight (X ⊗ₖ Y)`. -/
theorem commute_kronecker_transpose_iff {R α β : Type*} [CommSemiring R] [Fintype α] [Fintype β]
    [DecidableEq β] (A : Matrix (α × β) (α × β) R) (X : Matrix α α R)
    {Y Y' : Matrix β β R} (hYY' : Y * Y' = 1) (hY'Y : Y' * Y = 1) :
    Commute A (X ⊗ₖ Y'ᵀ) ↔ Commute (PaperLib.Matrix.partialTransposeRight A) (X ⊗ₖ Y) := by
  classical
  have h1 :
      ∀ (a₁ a₂ : α) (b₁ b₂ : β),
        (((1 ⊗ₖ Y') * PaperLib.Matrix.partialTransposeRight A * (X ⊗ₖ 1) :
            Matrix (α × β) (α × β) R)) (a₁, b₁) (a₂, b₂) =
          (A * (X ⊗ₖ Y'ᵀ)) (a₁, b₂) (a₂, b₁) := by
    intro a₁ a₂ b₁ b₂
    simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.transpose_apply,
      Fintype.sum_prod_type]
    have hL :
        (∑ c₁ : α, ∑ c₂ : β,
          (∑ d₁ : α, ∑ d₂ : β, (1 : Matrix α α R) a₁ d₁ * Y' b₁ d₂ *
            PaperLib.Matrix.partialTransposeRight A (d₁, d₂) (c₁, c₂)) *
            (X c₁ a₂ * (1 : Matrix β β R) c₂ b₂)) =
          ∑ c₁ : α, ∑ d₂ : β, Y' b₁ d₂ * A (a₁, b₂) (c₁, d₂) * X c₁ a₂ := by
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single b₂ (fun c₂ _ hc ↦ by
        refine Finset.sum_eq_zero fun c₁ _ ↦ ?_; simp [Matrix.one_apply, hc]) (by simp)]
      refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
      rw [Finset.sum_eq_single a₁ (fun d₁ _ hd ↦ by
        refine Finset.sum_eq_zero fun d₂ _ ↦ ?_
        simp [hd.symm]) (by simp)]
      simp [PaperLib.Matrix.partialTransposeRight_apply, Finset.sum_mul]
    rw [hL]
    refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ by ring
  have h2 :
      ∀ (a₁ a₂ : α) (b₁ b₂ : β),
        (((X ⊗ₖ 1) * PaperLib.Matrix.partialTransposeRight A * (1 ⊗ₖ Y') :
            Matrix (α × β) (α × β) R)) (a₁, b₁) (a₂, b₂) =
          ((X ⊗ₖ Y'ᵀ) * A) (a₁, b₂) (a₂, b₁) := by
    intro a₁ a₂ b₁ b₂
    simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.transpose_apply,
      Fintype.sum_prod_type]
    have hR :
        (∑ c₁ : α, ∑ c₂ : β,
          (∑ d₁ : α, ∑ d₂ : β, X a₁ d₁ * (1 : Matrix β β R) b₁ d₂ *
            PaperLib.Matrix.partialTransposeRight A (d₁, d₂) (c₁, c₂)) *
            ((1 : Matrix α α R) c₁ a₂ * Y' c₂ b₂)) =
          ∑ d₁ : α, ∑ c₂ : β, X a₁ d₁ * A (d₁, c₂) (a₂, b₁) * Y' c₂ b₂ := by
      rw [Finset.sum_eq_single a₂ (fun c₁ _ hc ↦ by
        refine Finset.sum_eq_zero fun c₂ _ ↦ ?_; simp [Matrix.one_apply, hc]) (by simp)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
      simp only [Matrix.one_apply, ↓reduceIte, one_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      rw [Finset.sum_eq_single b₁ (fun d₂ _ hd ↦ by simp [hd.symm]) (by simp)]
      simp [PaperLib.Matrix.partialTransposeRight_apply]
    rw [hR]
    refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦ by ring
  have hconj :
      A * (X ⊗ₖ Y'ᵀ) = (X ⊗ₖ Y'ᵀ) * A ↔
        (1 ⊗ₖ Y') * PaperLib.Matrix.partialTransposeRight A * (X ⊗ₖ 1) =
          (X ⊗ₖ 1) * PaperLib.Matrix.partialTransposeRight A * (1 ⊗ₖ Y') := by
    constructor
    · intro h
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      rw [h1, h2]
      exact congrFun (congrFun h (a₁, b₂)) (a₂, b₁)
    · intro h
      ext ⟨a₁, b₂⟩ ⟨a₂, b₁⟩
      rw [← h1 a₁ a₂ b₁ b₂, ← h2 a₁ a₂ b₁ b₂]
      exact congrFun (congrFun h (a₁, b₁)) (a₂, b₂)
  rw [Commute, SemiconjBy, hconj, Commute, SemiconjBy]
  constructor
  · intro h
    have hm := congrArg (fun M : Matrix (α × β) (α × β) R ↦ (1 ⊗ₖ Y) * M * (1 ⊗ₖ Y)) h
    have hL :
        (1 ⊗ₖ Y) * ((1 ⊗ₖ Y') * PaperLib.Matrix.partialTransposeRight A * (X ⊗ₖ 1)) * (1 ⊗ₖ Y) =
          PaperLib.Matrix.partialTransposeRight A * (X ⊗ₖ Y) := by
      calc
        (1 ⊗ₖ Y) * ((1 ⊗ₖ Y') * PaperLib.Matrix.partialTransposeRight A * (X ⊗ₖ 1)) * (1 ⊗ₖ Y)
          = ((1 ⊗ₖ Y) * (1 ⊗ₖ Y')) * PaperLib.Matrix.partialTransposeRight A *
              ((X ⊗ₖ 1) * (1 ⊗ₖ Y)) := by
            simp only [Matrix.mul_assoc]
        _ = PaperLib.Matrix.partialTransposeRight A * (X ⊗ₖ Y) := by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hYY', Matrix.one_kronecker_one,
              Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have hR :
        (1 ⊗ₖ Y) * ((X ⊗ₖ 1) * PaperLib.Matrix.partialTransposeRight A * (1 ⊗ₖ Y')) * (1 ⊗ₖ Y) =
          (X ⊗ₖ Y) * PaperLib.Matrix.partialTransposeRight A := by
      calc
        (1 ⊗ₖ Y) * ((X ⊗ₖ 1) * PaperLib.Matrix.partialTransposeRight A * (1 ⊗ₖ Y')) * (1 ⊗ₖ Y)
          = ((1 ⊗ₖ Y) * (X ⊗ₖ 1)) * PaperLib.Matrix.partialTransposeRight A *
              ((1 ⊗ₖ Y') * (1 ⊗ₖ Y)) := by
            simp only [Matrix.mul_assoc]
        _ = (X ⊗ₖ Y) * PaperLib.Matrix.partialTransposeRight A := by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
              ← Matrix.mul_kronecker_mul, Matrix.one_mul, hY'Y, Matrix.one_kronecker_one,
              Matrix.mul_one]
    rwa [hL, hR] at hm
  · intro h
    have hm := congrArg (fun M : Matrix (α × β) (α × β) R ↦ (1 ⊗ₖ Y') * M * (1 ⊗ₖ Y')) h
    have hL :
        (1 ⊗ₖ Y') * (PaperLib.Matrix.partialTransposeRight A * (X ⊗ₖ Y)) * (1 ⊗ₖ Y') =
          (1 ⊗ₖ Y') * PaperLib.Matrix.partialTransposeRight A * (X ⊗ₖ 1) := by
      calc
        (1 ⊗ₖ Y') * (PaperLib.Matrix.partialTransposeRight A * (X ⊗ₖ Y)) * (1 ⊗ₖ Y')
          = (1 ⊗ₖ Y') * PaperLib.Matrix.partialTransposeRight A * ((X ⊗ₖ Y) * (1 ⊗ₖ Y')) := by
            simp only [Matrix.mul_assoc]
        _ = (1 ⊗ₖ Y') * PaperLib.Matrix.partialTransposeRight A * (X ⊗ₖ 1) := by
            rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hYY']
    have hR :
        (1 ⊗ₖ Y') * ((X ⊗ₖ Y) * PaperLib.Matrix.partialTransposeRight A) * (1 ⊗ₖ Y') =
          (X ⊗ₖ 1) * PaperLib.Matrix.partialTransposeRight A * (1 ⊗ₖ Y') := by
      calc
        (1 ⊗ₖ Y') * ((X ⊗ₖ Y) * PaperLib.Matrix.partialTransposeRight A) * (1 ⊗ₖ Y')
          = ((1 ⊗ₖ Y') * (X ⊗ₖ Y)) * PaperLib.Matrix.partialTransposeRight A * (1 ⊗ₖ Y') := by
            simp only [Matrix.mul_assoc]
        _ = (X ⊗ₖ 1) * PaperLib.Matrix.partialTransposeRight A * (1 ⊗ₖ Y') := by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hY'Y]
    rwa [hL, hR] at hm

private theorem kroneckerPower_split_submatrix (R : Type u) [CommSemiring R] (N m n : ℕ)
    (A : Matrix (Fin N) (Fin N) R) :
    ((A.kroneckerPower (Fin m) ⊗ₖ A.kroneckerPower (Fin n)).submatrix
        (splitIndexEquiv m n (Fin N)).symm (splitIndexEquiv m n (Fin N)).symm) =
      A.kroneckerPower (Fin (m + n)) := by
  ext v u
  simp only [Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.kroneckerPower_apply,
    splitIndexEquiv_symm_apply, Function.comp_apply]
  exact (Fin.prod_univ_add (fun i : Fin (m + n) ↦ A (v i) (u i))).symm

/-- An endomorphism `f` of `MixedTensorSpace R N m n` commutes with `mixedTensorRep R N m n g`
if and only if its partial transpose commutes with `tensorPowerRep R N (m + n) g`. -/
theorem commute_mixedTensorRep_iff_commute_tensorPowerRep (R : Type u) (N m n : ℕ) [CommRing R]
    (f : Module.End R (MixedTensorSpace R N m n)) (g : GL (Fin N) R) :
    Commute f (mixedTensorRep R N m n g) ↔
      Commute (partialTransposeEndEquiv R N m n f) (tensorPowerRep R N (m + n) g) := by
  let bM := mixedTensorBasis R N m n
  let bP := tensorPowerBasis R N (m + n)
  let G : Matrix (Fin N) (Fin N) R := (g : Matrix (Fin N) (Fin N) R)
  let G' : Matrix (Fin N) (Fin N) R := ((g⁻¹ : GL (Fin N) R) : Matrix (Fin N) (Fin N) R)
  have hGG' : G.kroneckerPower (Fin n) * G'.kroneckerPower (Fin n) = 1 := by
    rw [← Matrix.kroneckerPower_mul]
    have hmul : G * G' = 1 := by simp [G, G']
    rw [hmul, Matrix.kroneckerPower_one]
  have hG'G : G'.kroneckerPower (Fin n) * G.kroneckerPower (Fin n) = 1 := by
    rw [← Matrix.kroneckerPower_mul]
    have hmul : G' * G = 1 := by simp [G, G']
    rw [hmul, Matrix.kroneckerPower_one]
  have hcomm_M :
      Commute f (mixedTensorRep R N m n g) ↔
        Commute (LinearMap.toMatrix bM bM f)
          (G.kroneckerPower (Fin m) ⊗ₖ (G'.kroneckerPower (Fin n))ᵀ) := by
    rw [← toMatrix_mixedTensorRep R N m n g, Commute, SemiconjBy, Commute, SemiconjBy,
      ← (LinearMap.toMatrixAlgEquiv bM).injective.eq_iff, map_mul, map_mul]
    rfl
  have hcomm_P :
      Commute (partialTransposeEndEquiv R N m n f) (tensorPowerRep R N (m + n) g) ↔
        Commute (PaperLib.Matrix.partialTransposeRight (LinearMap.toMatrix bM bM f))
          (G.kroneckerPower (Fin m) ⊗ₖ G.kroneckerPower (Fin n)) := by
    let e := splitIndexEquiv m n (Fin N)
    let r : Matrix ((Fin m → Fin N) × (Fin n → Fin N)) ((Fin m → Fin N) × (Fin n → Fin N)) R ≃ₐ[R]
        Matrix (Fin (m + n) → Fin N) (Fin (m + n) → Fin N) R :=
      { toEquiv := (Matrix.reindexLinearEquiv R R e e).toEquiv
        map_mul' A B := by
          change Matrix.reindexLinearEquiv R R e e (A * B) =
            Matrix.reindexLinearEquiv R R e e A * Matrix.reindexLinearEquiv R R e e B
          exact (Matrix.reindexLinearEquiv_mul R R e e e A B).symm
        map_add' A B := by
          change Matrix.reindexLinearEquiv R R e e (A + B) =
            Matrix.reindexLinearEquiv R R e e A + Matrix.reindexLinearEquiv R R e e B
          exact map_add (Matrix.reindexLinearEquiv R R e e) A B
        commutes' c := by
          ext v u
          simp [Algebra.algebraMap_eq_smul_one, Matrix.coe_reindexLinearEquiv] }
    have h1 :
        Commute (partialTransposeEndEquiv R N m n f) (tensorPowerRep R N (m + n) g) ↔
          Commute (LinearMap.toMatrix bP bP (partialTransposeEndEquiv R N m n f))
            (LinearMap.toMatrix bP bP (tensorPowerRep R N (m + n) g)) := by
      rw [Commute, SemiconjBy, Commute, SemiconjBy,
        ← (LinearMap.toMatrixAlgEquiv bP).injective.eq_iff, map_mul, map_mul]
      rfl
    have h2 : LinearMap.toMatrix bP bP (tensorPowerRep R N (m + n) g) =
        G.kroneckerPower (Fin (m + n)) := by
      rw [tensorPowerRep, Representation.tensorPower_apply, stdRep_apply]
      exact G.toMatrix_piTensorProductMap_tensorPowerBasis
    rw [h1, h2, toMatrix_partialTransposeEndEquiv, ← kroneckerPower_split_submatrix]
    change Commute (r (PaperLib.Matrix.partialTransposeRight (LinearMap.toMatrix bM bM f)))
        (r (G.kroneckerPower (Fin m) ⊗ₖ G.kroneckerPower (Fin n))) ↔ _
    rw [Commute, SemiconjBy, Commute, SemiconjBy, ← map_mul, ← map_mul, r.injective.eq_iff]
  rw [hcomm_M, hcomm_P]
  exact commute_kronecker_transpose_iff (LinearMap.toMatrix bM bM f)
    (G.kroneckerPower (Fin m)) hGG' hG'G

/-- **Commuting actions on mixed tensor space**: over any commutative ring `R`, the walled Brauer
action commutes with the diagonal `GL(N, R)` action. -/
theorem commute_walledBrauerAction_mixedTensorRep (R : Type u) (N m n : ℕ) [CommRing R]
    (x : walledSubalgebra R (N : R) m n) (g : GL (Fin N) R) :
    Commute (walledBrauerAction R N m n x) (mixedTensorRep R N m n g) := by
  rw [commute_mixedTensorRep_iff_commute_tensorPowerRep,
    partialTransposeEndEquiv_walledBrauerAction]
  exact commute_permTensorActionAlgHom_tensorPowerRep R N (m + n)
    ((partialTransposeGroupAlg R (N : R) m n).symm x) g

/-- Membership criterion for mixed Schur–Weyl duality over an infinite field `k` with
`NeZero ((m + n)! : k)`. -/
theorem mem_range_walledBrauerAction_iff_forall_commute_mixedTensorRep {k : Type u} [Field k]
    [Infinite k] {N m n : ℕ} [NeZero ((m + n)! : k)]
    (f : Module.End k (MixedTensorSpace k N m n)) :
    f ∈ (walledBrauerAction k N m n).range ↔
      ∀ g : GL (Fin N) k, Commute f (mixedTensorRep k N m n g) := by
  have hcomm :
      (∀ g : GL (Fin N) k, Commute f (mixedTensorRep k N m n g)) ↔
        ∀ g : GL (Fin N) k,
          Commute (partialTransposeEndEquiv k N m n f) (tensorPowerRep k N (m + n) g) :=
    forall_congr' fun g ↦ commute_mixedTensorRep_iff_commute_tensorPowerRep k N m n f g
  rw [hcomm, ← mem_range_permTensorActionAlgHom_iff_forall_commute_tensorPowerRep]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(partialTransposeGroupAlg k (N : k) m n).symm x, ?_⟩
    exact (partialTransposeEndEquiv_walledBrauerAction k N m n x).symm
  · rintro ⟨a, ha⟩
    refine ⟨partialTransposeGroupAlg k (N : k) m n a, ?_⟩
    apply (partialTransposeEndEquiv k N m n).injective
    exact (partialTransposeEndEquiv_walledBrauerAction_partialTransposeGroupAlg k N m n a).trans ha

/-- **Mixed Schur–Weyl duality (commutant of `GL(N, k)`)**: over an infinite field `k` with
`NeZero ((m + n)! : k)`, the centralizer of `GL(N, k)` on `MixedTensorSpace k N m n` equals the
image of `PaperLib.WalledBrauer.walledSubalgebra k (N : k) m n`. -/
@[simp]
theorem centralizer_range_mixedTensorRep_eq_range_walledBrauerAction (k : Type u) [Field k]
    [Infinite k] (N m n : ℕ) [NeZero ((m + n)! : k)] :
    Subalgebra.centralizer k (Set.range (mixedTensorRep k N m n)) =
      (walledBrauerAction k N m n).range := by
  ext f
  rw [mem_range_walledBrauerAction_iff_forall_commute_mixedTensorRep,
    Subalgebra.mem_centralizer_iff]
  refine ⟨fun hx g ↦ (hx _ ⟨g, rfl⟩).symm, fun hx _ hg ↦ ?_⟩
  obtain ⟨g, rfl⟩ := hg
  exact (hx g).symm

/-- **Unitary mixed Schur–Weyl duality**: over `ℂ`, the centralizer of `U(N)` on
`MixedTensorSpace ℂ N m n` equals the image of
`PaperLib.WalledBrauer.walledSubalgebra ℂ (N : ℂ) m n`. -/
@[simp]
theorem centralizer_range_mixedTensorUnitaryRep_eq_range_walledBrauerAction (N m n : ℕ) :
    Subalgebra.centralizer ℂ (Set.range (mixedTensorUnitaryRep N m n)) =
      (walledBrauerAction ℂ N m n).range := by
  have _ : NeZero ((m + n)! : ℂ) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_pos (m + n)).ne'⟩
  ext f
  rw [Subalgebra.mem_centralizer_iff,
    mem_range_walledBrauerAction_iff_forall_commute_mixedTensorRep]
  have hrat := isRationalRep_mixedTensorRep N m n
  constructor
  · intro hf
    have hf_gl : (mixedTensorRep ℂ N m n).IsIntertwiningMap (mixedTensorRep ℂ N m n) f :=
      hrat.isIntertwiningMap_of_comp_toUnits hrat ⟨fun u w ↦ by
        have h := congrArg (fun T : Module.End ℂ (MixedTensorSpace ℂ N m n) ↦ T w)
          (hf _ ⟨u, rfl⟩)
        simpa [mixedTensorUnitaryRep_apply] using h.symm⟩
    exact fun g ↦ LinearMap.ext fun w ↦ hf_gl.isIntertwining g w
  · rintro hf _ ⟨u, rfl⟩
    exact (hf (Unitary.toUnits u)).symm

/-- Kernel equivalence under partial transposition: `P^t_{m, n}(a)` lies in the kernel of
`walledBrauerAction` iff `a` lies in the kernel of `permTensorActionAlgHom`. -/
theorem walledBrauerAction_partialTransposeGroupAlg_eq_zero_iff (R : Type u) (N m n : ℕ)
    [CommSemiring R] (a : MonoidAlgebra R (Equiv.Perm (Fin (m + n)))) :
    walledBrauerAction R N m n (partialTransposeGroupAlg R (N : R) m n a) = 0 ↔
      permTensorActionAlgHom R N (m + n) a = 0 := by
  rw [← partialTransposeEndEquiv_walledBrauerAction_partialTransposeGroupAlg R N m n a,
    map_eq_zero_iff _ (partialTransposeEndEquiv R N m n).injective]

/-- `RingHom.ker` formulation of the partial-transpose kernel equivalence. -/
theorem mem_ker_walledBrauerAction_partialTransposeGroupAlg_iff (R : Type u) (N m n : ℕ)
    [CommRing R] (a : MonoidAlgebra R (Equiv.Perm (Fin (m + n)))) :
    partialTransposeGroupAlg R (N : R) m n a ∈ RingHom.ker (walledBrauerAction R N m n) ↔
      a ∈ RingHom.ker (permTensorActionAlgHom R N (m + n)) := by
  simp only [RingHom.mem_ker]
  exact walledBrauerAction_partialTransposeGroupAlg_eq_zero_iff R N m n a

/-- Linear equivalence transporting the image of `walledBrauerAction R N m n` to the image of
`permTensorActionAlgHom R N (m + n)` via `partialTransposeEndEquiv`. -/
noncomputable def rangeWalledBrauerEquivRangePermAction
    (R : Type u) (N m n : ℕ) [CommSemiring R] :
    (walledBrauerAction R N m n).range.toSubmodule ≃ₗ[R]
      (permTensorActionAlgHom R N (m + n)).range.toSubmodule :=
  (partialTransposeEndEquiv R N m n).ofSubmodules
    (walledBrauerAction R N m n).range.toSubmodule
    (permTensorActionAlgHom R N (m + n)).range.toSubmodule <| by
      ext T
      simp only [Submodule.mem_map, LinearEquiv.coe_coe, Subalgebra.mem_toSubmodule,
        AlgHom.mem_range]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨(partialTransposeGroupAlg R (N : R) m n).symm x,
          (partialTransposeEndEquiv_walledBrauerAction R N m n x).symm⟩
      · rintro ⟨a, rfl⟩
        exact ⟨walledBrauerAction R N m n (partialTransposeGroupAlg R (N : R) m n a),
          ⟨partialTransposeGroupAlg R (N : R) m n a, rfl⟩,
          partialTransposeEndEquiv_walledBrauerAction_partialTransposeGroupAlg R N m n a⟩

/-- The images of `walledBrauerAction` and `permTensorActionAlgHom` have equal `R`-rank. -/
theorem finrank_range_walledBrauerAction_eq_finrank_range_permTensorActionAlgHom
    (R : Type u) (N m n : ℕ) [CommSemiring R] :
    Module.finrank R (walledBrauerAction R N m n).range =
      Module.finrank R (permTensorActionAlgHom R N (m + n)).range :=
  (rangeWalledBrauerEquivRangePermAction R N m n).finrank_eq

/-- Over a field `F`, the kernels of `walledBrauerAction` and `permTensorActionAlgHom` have equal
dimension. -/
theorem finrank_ker_walledBrauerAction_eq_finrank_ker_permTensorActionAlgHom
    (F : Type u) [Field F] (N m n : ℕ) :
    Module.finrank F (LinearMap.ker (walledBrauerAction F N m n).toLinearMap) =
      Module.finrank F (LinearMap.ker (permTensorActionAlgHom F N (m + n)).toLinearMap) := by
  let K₁ := LinearMap.ker (permTensorActionAlgHom F N (m + n)).toLinearMap
  let K₂ := LinearMap.ker (walledBrauerAction F N m n).toLinearMap
  let e : K₁ ≃ₗ[F] K₂ :=
    (partialTransposeGroupAlg F (N : F) m n).ofSubmodules K₁ K₂ <| by
      ext x
      simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearMap.mem_ker,
        AlgHom.toLinearMap_apply, K₁, K₂]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact (walledBrauerAction_partialTransposeGroupAlg_eq_zero_iff F N m n a).mpr ha
      · intro hx
        refine ⟨(partialTransposeGroupAlg F (N : F) m n).symm x, ?_, by simp⟩
        rw [← walledBrauerAction_partialTransposeGroupAlg_eq_zero_iff F N m n]
        simpa using hx
  exact e.finrank_eq.symm

/-- Over any commutative semiring `R`, `walledBrauerAction R N m n` is injective whenever
`m + n ≤ N`. -/
theorem walledBrauerAction_injective_of_le (R : Type u) [CommSemiring R] {N m n : ℕ}
    (hmn : m + n ≤ N) :
    Function.Injective (walledBrauerAction R N m n) := by
  intro x y hxy
  apply Subtype.ext
  apply brauerActionOrth_injective R N (m + n) hmn
  have h1 := congrArg (fun f ↦
    (mixedTensorEquivTensorPower R N m n).toLinearMap ∘ₗ f ∘ₗ
      (mixedTensorEquivTensorPower R N m n).symm.toLinearMap) hxy
  simpa [walledBrauerAction_apply, LinearMap.comp_assoc] using h1

end SchurWeylAndKernel

end MixedTensor
