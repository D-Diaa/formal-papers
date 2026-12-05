module

public import TauCeti.Algebra.Lie.HighestWeight.Weyl.Inversion
public import TauCeti.Algebra.Lie.Sl2.HighestWeight
public import TauCeti.Algebra.Lie.Weights.WeightLattice

import TauCeti.Algebra.Lie.Weights.Basic
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# Iterated Lie Module Tensor Powers, Fundamental Weights, and Weyl Multiplicity Formulas

We build three layers of algebraic infrastructure on top of `TauCeti`'s formal-character,
weight-lattice, and Weyl-character APIs:

1. **Iterated Lie module tensor powers (`LieModule.TensorPower`)**: recursive tensor powers
   `0 ↦ TrivialLieModule K L (ULift K)` and `n + 1 ↦ V ⊗[K] TensorPower K L V n`, equipped with
   module, Lie module, finiteness, triangularizability, and linear-weights instances, bundled
   equivalences, and `LieModule.formalCharacter_tensorPower`.
2. **Canonical fundamental-weight coordinates (`namespace LieAlgebra`)**:
   `LieAlgebra.fundamentalWeight b i` (`b.toCoweightBasis.dualBasis i`), dominance and integrality,
   `LieAlgebra.integralWeightBasis`, `LieAlgebra.integralWeightLatticeEquiv`,
   `LieAlgebra.integralWeightAlgebraEquiv`, `LieAlgebra.formalCharacterToLaurent`,
   `LieAlgebra.weylDenominatorToLaurent`, and `LieAlgebra.singleWeightToLaurent`.
3. **Algebraic Weyl multiplicity constant-term formulas (`AddMonoidAlgebra`, `LieAlgebra`)**:
   exponent involution `AddMonoidAlgebra.invertWeightAlgebra`, Weyl-alternating inversion
   (`TauCeti.coeff_formalCharacter_mul_weylDenominator_eq_isotypicMultiplicity`),
   `LieAlgebra.isotypicMultiplicity_eq_constantTerm`,
   `LieAlgebra.card_weylGroup_mul_isotypicMultiplicity_eq_constantTerm`, and
   `LieAlgebra.card_weylGroup_mul_isotypicMultiplicity_tensorPower_eq_constantTerm`.
4. **Concrete `sl₂` witness (`namespace LieAlgebra.Sl2Std`)**: evaluation on
   `SpecialLinear.sl (Fin 2) K` (and `AlgebraicClosure ℚ`) with `slTwoDiagonalCartan`,
   `slTwoPositiveBase`, and `Sl2Std _ 1`, computing the tensor-square multiplicities of `L(0)` and
   `L(2)` via constant terms.

## Main declarations

* `LieModule.TensorPower`, `LieModule.tensorPowerZeroEquiv`, `LieModule.tensorPowerZeroLinearEquiv`,
  `LieModule.tensorPowerSuccEquiv`, `LieModule.tensorPowerTmul`, `LieModule.finrank_tensorPower`,
  `LieModule.formalCharacter_tensorPower`.
* `AddMonoidAlgebra.invertWeightAlgebra`, `LieAlgebra.fundamentalWeight`,
  `LieAlgebra.isDominantIntegral_fundamentalWeight`,
  `LieAlgebra.fundamentalWeight_mem_integralWeightLattice`,
  `LieAlgebra.span_fundamentalWeight_eq_integralWeightLattice`, `LieAlgebra.integralWeightBasis`,
  `LieAlgebra.integralWeightLatticeEquiv`, `LieAlgebra.integralWeightAlgebraEquiv`,
  `LieAlgebra.weightAlgebraToLaurent`, `LieAlgebra.singleWeightToLaurent`,
  `LieAlgebra.weylDenominatorToLaurent`, `LieAlgebra.formalCharacterToLaurent`,
  `LieAlgebra.irreducibleFormalCharacterToLaurent`.
* `LieAlgebra.isotypicMultiplicity_eq_constantTerm`,
  `LieAlgebra.card_weylGroup_mul_isotypicMultiplicity_eq_constantTerm`,
  `LieAlgebra.card_weylGroup_mul_isotypicMultiplicity_tensorPower_eq_constantTerm`.
* `LieAlgebra.Sl2Std.slTwo_support_card`, `LieAlgebra.Sl2Std.slTwo_weylGroup_card`,
  `LieAlgebra.Sl2Std.slTwo_isotypicMultiplicity_tensorPower_two`,
  `LieAlgebra.Sl2Std.slTwo_card_weylGroup_mul_tensorPower_two_two`,
  `LieAlgebra.Sl2Std.algebraicClosureRat_slTwo_tensorPower_two_witness`.
-/

public section

open scoped TensorProduct

universe u v w

/-! ### 1. Iterated Lie module tensor powers -/

namespace LieModule

section TensorPowerDef

variable (K : Type u) (L : Type v) (V : Type w) [CommRing K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]

/-- Internal recursive bundle defining `LieModule.TensorPower` together with its module and Lie
module instances. -/
@[expose] def tensorPowerAux :
    ℕ → Σ' (T : Type (max u w)) (_ : AddCommGroup T) (_ : Module K T) (_ : LieRingModule L T),
      LieModule K L T
  | 0 => ⟨TrivialLieModule K L (ULift.{w} K), inferInstance, inferInstance, inferInstance,
      inferInstance⟩
  | n + 1 =>
    let ⟨T, _instAdd, _instMod, _instLRM, _instLM⟩ := tensorPowerAux n
    ⟨V ⊗[K] T, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- The `n`-th **iterated tensor power** of a Lie module `V` over `(K, L)`, defined recursively by
`0 ↦ TrivialLieModule K L (ULift K)` and `n + 1 ↦ V ⊗[K] TensorPower K L V n`. -/
@[expose] def TensorPower (n : ℕ) : Type (max u w) := (tensorPowerAux K L V n).1

instance instAddCommGroupTensorPower (n : ℕ) : AddCommGroup (TensorPower K L V n) :=
  (tensorPowerAux K L V n).2.1

instance instModuleTensorPower (n : ℕ) : Module K (TensorPower K L V n) :=
  (tensorPowerAux K L V n).2.2.1

instance instLieRingModuleTensorPower (n : ℕ) : LieRingModule L (TensorPower K L V n) :=
  (tensorPowerAux K L V n).2.2.2.1

instance instLieModuleTensorPower (n : ℕ) : LieModule K L (TensorPower K L V n) :=
  (tensorPowerAux K L V n).2.2.2.2

/-- Definitional unfolding of `LieModule.TensorPower` at `0`. -/
theorem tensorPower_zero_def :
    TensorPower K L V 0 = TrivialLieModule K L (ULift.{w} K) := rfl

/-- Definitional unfolding of `LieModule.TensorPower` at `n + 1`. -/
theorem tensorPower_succ_def (n : ℕ) :
    TensorPower K L V (n + 1) = (V ⊗[K] TensorPower K L V n) := rfl

/-- Canonical Lie module equivalence
`TensorPower K L V 0 ≃ₗ⁅K,L⁆ TrivialLieModule K L (ULift K)`. -/
def tensorPowerZeroEquiv : TensorPower K L V 0 ≃ₗ⁅K,L⁆ TrivialLieModule K L (ULift.{w} K) :=
  { LinearEquiv.refl K (TrivialLieModule K L (ULift.{w} K)) with
    map_lie' := fun {_ _} ↦ rfl }

/-- Canonical `K`-linear equivalence `TensorPower K L V 0 ≃ₗ[K] K`. -/
def tensorPowerZeroLinearEquiv : TensorPower K L V 0 ≃ₗ[K] K :=
  (tensorPowerZeroEquiv K L V).toLinearEquiv.trans
    ((TrivialLieModule.equiv K L (ULift.{w} K)).trans ULift.moduleEquiv)

/-- The `0`-th tensor power is a trivial Lie module. -/
instance instIsTrivialTensorPowerZero : IsTrivial L (TensorPower K L V 0) where
  trivial _ _ := rfl

/-- Canonical Lie module equivalence
`TensorPower K L V (n + 1) ≃ₗ⁅K,L⁆ V ⊗[K] TensorPower K L V n`. -/
def tensorPowerSuccEquiv (n : ℕ) :
    TensorPower K L V (n + 1) ≃ₗ⁅K,L⁆ V ⊗[K] TensorPower K L V n :=
  { LinearEquiv.refl K (V ⊗[K] TensorPower K L V n) with
    map_lie' := fun {_ _} ↦ rfl }

variable {K L V}

/-- Pure tensor constructor `V → TensorPower K L V n → TensorPower K L V (n + 1)`. -/
def tensorPowerTmul {n : ℕ} (v : V) (t : TensorPower K L V n) : TensorPower K L V (n + 1) :=
  (tensorPowerSuccEquiv K L V n).symm (v ⊗ₜ[K] t)

private theorem tensorPowerTmul_def_aux {n : ℕ} (v : V) (t : TensorPower K L V n) :
    tensorPowerTmul v t = (tensorPowerSuccEquiv K L V n).symm (v ⊗ₜ[K] t) := rfl

/-- Definitional equation for `LieModule.tensorPowerTmul`. -/
theorem tensorPowerTmul_def {n : ℕ} (v : V) (t : TensorPower K L V n) :
    tensorPowerTmul v t = (tensorPowerSuccEquiv K L V n).symm (v ⊗ₜ[K] t) :=
  tensorPowerTmul_def_aux v t

@[simp] theorem tensorPowerSuccEquiv_tmul {n : ℕ} (v : V) (t : TensorPower K L V n) :
    tensorPowerSuccEquiv K L V n (tensorPowerTmul v t) = v ⊗ₜ[K] t := by
  simp [tensorPowerTmul_def]

@[simp] theorem tensorPowerSuccEquiv_symm_tmul {n : ℕ} (v : V) (t : TensorPower K L V n) :
    (tensorPowerSuccEquiv K L V n).symm (v ⊗ₜ[K] t) = tensorPowerTmul v t :=
  (tensorPowerTmul_def v t).symm

@[simp] theorem lie_tensorPower_zero (x : L) (t : TensorPower K L V 0) : ⁅x, t⁆ = 0 :=
  IsTrivial.trivial x t

@[simp] theorem lie_tensorPowerTmul (x : L) {n : ℕ} (v : V) (t : TensorPower K L V n) :
    ⁅x, tensorPowerTmul v t⁆ = tensorPowerTmul ⁅x, v⁆ t + tensorPowerTmul v ⁅x, t⁆ := by
  rw [tensorPowerTmul_def, tensorPowerTmul_def, tensorPowerTmul_def]
  apply (tensorPowerSuccEquiv K L V n).injective
  rw [map_add, LieModuleEquiv.apply_symm_apply, LieModuleEquiv.apply_symm_apply,
    ← LieModuleEquiv.coe_coe, LieModuleHom.map_lie, LieModuleEquiv.coe_coe,
    LieModuleEquiv.apply_symm_apply, TensorProduct.LieModule.lie_tmul_right]

/-- Finite generation passes to all tensor powers `LieModule.TensorPower K L V n`. -/
instance instModuleFiniteTensorPower [Module.Finite K V] (n : ℕ) :
    Module.Finite K (TensorPower K L V n) := by
  induction n with
  | zero => exact Module.Finite.equiv (tensorPowerZeroLinearEquiv K L V).symm
  | succ n ih =>
    let _ := ih
    exact Module.Finite.equiv (tensorPowerSuccEquiv K L V n).toLinearEquiv.symm

/-- `TensorPower K L V 0` is always finitely generated over `K`. -/
instance instModuleFiniteTensorPowerZero : Module.Finite K (TensorPower K L V 0) :=
  Module.Finite.equiv (tensorPowerZeroLinearEquiv K L V).symm
end TensorPowerDef
section TensorPowerFinrank
variable {K : Type u} {L : Type v} {V : Type w} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
/-- `TensorPower K L V 0` has rank `1` over a field `K`. -/
@[simp] theorem finrank_tensorPower_zero : Module.finrank K (TensorPower K L V 0) = 1 := by
  rw [(tensorPowerZeroLinearEquiv K L V).finrank_eq, Module.finrank_self]

/-- The dimension of `TensorPower K L V n` over a field `K` is `(finrank K V) ^ n`. -/
@[simp] theorem finrank_tensorPower [FiniteDimensional K V] (n : ℕ) :
    Module.finrank K (TensorPower K L V n) = Module.finrank K V ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [(tensorPowerSuccEquiv K L V n).toLinearEquiv.finrank_eq, Module.finrank_tensorProduct,
      ih, pow_succ']
end TensorPowerFinrank

section TensorPowerWeights

variable {K : Type u} {L : Type v} {V : Type w} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]

private theorem isTriangularizable_of_lieModuleEquiv {L' M N : Type*} [LieRing L']
    [LieAlgebra K L'] [AddCommGroup M] [Module K M] [LieRingModule L' M] [LieModule K L' M]
    [AddCommGroup N] [Module K N] [LieRingModule L' N] [LieModule K L' N]
    (e : M ≃ₗ⁅K,L'⁆ N) [IsTriangularizable K L' N] : IsTriangularizable K L' M :=
  LieModuleHom.isTriangularizable_of_surjective (e.symm : N →ₗ⁅K,L'⁆ M) e.symm.surjective

private theorem isTriangularizable_of_isTrivial {L' M : Type*} [LieRing L'] [LieAlgebra K L']
    [AddCommGroup M] [Module K M] [LieRingModule L' M] [LieModule K L' M] [IsTrivial L' M] :
    IsTriangularizable K L' M where
  maxGenEigenspace_eq_top x := eq_top_iff.mpr fun m _ ↦
    Submodule.mem_iSup_of_mem 0 <| (Module.End.mem_maxGenEigenspace _ _ _).mpr
      ⟨1, by simp [LieModule.toEnd_eq_zero_of_isTrivial]⟩

private theorem linearWeights_of_lieModuleEquiv {L' M N : Type*} [LieRing L']
    [LieAlgebra K L'] [LieRing.IsNilpotent L']
    [AddCommGroup M] [Module K M] [LieRingModule L' M] [LieModule K L' M]
    [AddCommGroup N] [Module K N] [LieRingModule L' N] [LieModule K L' N]
    (e : M ≃ₗ⁅K,L'⁆ N) [LinearWeights K L' N] : LinearWeights K L' M := by
  have hiff (χ : L' → K) : genWeightSpace M χ ≠ ⊥ ↔ genWeightSpace N χ ≠ ⊥ := by
    rw [ne_eq, ne_eq, not_iff_not]
    refine ⟨fun hM ↦ (LieSubmodule.eq_bot_iff _).mpr fun n hn ↦ ?_,
      fun hN ↦ (LieSubmodule.eq_bot_iff _).mpr fun m hm ↦ ?_⟩
    · have hmem : e.symm n ∈ genWeightSpace M χ :=
        (map_genWeightSpace_eq e.symm ▸ (LieSubmodule.mem_map _).mpr ⟨n, hn, rfl⟩)
      rw [hM, LieSubmodule.mem_bot] at hmem
      exact e.symm.injective (hmem.trans (map_zero _).symm)
    · have hmem : e m ∈ genWeightSpace N χ :=
        (map_genWeightSpace_eq e ▸ (LieSubmodule.mem_map _).mpr ⟨m, hm, rfl⟩)
      rw [hN, LieSubmodule.mem_bot] at hmem
      exact e.injective (hmem.trans (map_zero _).symm)
  exact ⟨fun χ hχ ↦ LinearWeights.map_add χ ((hiff χ).mp hχ),
    fun χ hχ ↦ LinearWeights.map_smul χ ((hiff χ).mp hχ),
    fun χ hχ ↦ LinearWeights.map_lie χ ((hiff χ).mp hχ)⟩

private theorem linearWeights_of_isTrivial {L' M : Type*} [LieRing L'] [LieAlgebra K L']
    [LieRing.IsNilpotent L'] [AddCommGroup M] [Module K M] [LieRingModule L' M]
    [LieModule K L' M] [IsTrivial L' M] : LinearWeights K L' M := by
  have hz : ∀ χ : L' → K, genWeightSpace M χ ≠ ⊥ → χ = 0 :=
    fun _ hχ ↦ TauCeti.eq_zero_of_genWeightSpace_ne_bot_of_isTrivial hχ
  exact ⟨fun χ hχ _ _ ↦ by simp [hz χ hχ],
    fun χ hχ _ _ ↦ by simp [hz χ hχ],
    fun χ hχ _ _ ↦ by simp [hz χ hχ]⟩

/-- Private type synonym isolating a restricted `H`-action so `TensorProduct` carries a unique
`LieModule K H` instance. -/
private def RestrictLie (_H : LieSubalgebra K L) (M : Type*) : Type _ := M

private instance (H : LieSubalgebra K L) (M : Type*) [AddCommGroup M] :
    AddCommGroup (RestrictLie H M) := inferInstanceAs (AddCommGroup M)

private instance (H : LieSubalgebra K L) (M : Type*) [AddCommGroup M] [Module K M] :
    Module K (RestrictLie H M) := inferInstanceAs (Module K M)

private instance (H : LieSubalgebra K L) (M : Type*) [AddCommGroup M]
    [LieRingModule L M] : LieRingModule H (RestrictLie H M) := inferInstanceAs (LieRingModule H M)

private instance (H : LieSubalgebra K L) (M : Type*) [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] : LieModule K H (RestrictLie H M) :=
  inferInstanceAs (LieModule K H M)

private instance (H : LieSubalgebra K L) (M : Type*) [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] : FiniteDimensional K (RestrictLie H M) :=
  inferInstanceAs (FiniteDimensional K M)

private noncomputable def restrictLieEquiv (H : LieSubalgebra K L) (M : Type*) [AddCommGroup M]
    [Module K M] [LieRingModule L M] : RestrictLie H M ≃ₗ⁅K,H⁆ M :=
  { LinearEquiv.refl K M with map_lie' := fun {_ _} ↦ rfl }

private instance (H : LieSubalgebra K L) (M : Type*) [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] [IsTriangularizable K H M] :
    IsTriangularizable K H (RestrictLie H M) :=
  isTriangularizable_of_lieModuleEquiv (restrictLieEquiv H M)

private instance (H : LieSubalgebra K L) [LieRing.IsNilpotent H] (M : Type*) [AddCommGroup M]
    [Module K M] [LieRingModule L M] [LieModule K L M] [LinearWeights K H M] :
    LinearWeights K H (RestrictLie H M) :=
  linearWeights_of_lieModuleEquiv (restrictLieEquiv H M)

private noncomputable def tensorPowerSuccEquivSubalgebra (H : LieSubalgebra K L) (n : ℕ) :
    TensorPower K L V (n + 1) ≃ₗ⁅K,H⁆ RestrictLie H V ⊗[K] RestrictLie H (TensorPower K L V n) :=
  let e := (tensorPowerSuccEquiv K L V n).toLinearEquiv.trans
    (TensorProduct.congr (restrictLieEquiv H V).symm.toLinearEquiv
      (restrictLieEquiv H (TensorPower K L V n)).symm.toLinearEquiv)
  { e with
    map_lie' := fun {x t} ↦ by
      have hl : ⁅(x : L), t⁆ =
          (tensorPowerSuccEquiv K L V n).symm ⁅(x : L), tensorPowerSuccEquiv K L V n t⁆ := by
        apply (tensorPowerSuccEquiv K L V n).injective
        rw [LieModuleEquiv.apply_symm_apply, ← LieModuleEquiv.coe_coe, LieModuleHom.map_lie]
      have h1 (z : V ⊗[K] TensorPower K L V n) :
          e ((tensorPowerSuccEquiv K L V n).symm z) =
            TensorProduct.congr (restrictLieEquiv H V).symm.toLinearEquiv
              (restrictLieEquiv H (TensorPower K L V n)).symm.toLinearEquiv z := by simp [e]
      have hcompat : ∀ z : V ⊗[K] TensorPower K L V n,
          TensorProduct.congr (restrictLieEquiv H V).symm.toLinearEquiv
              (restrictLieEquiv H (TensorPower K L V n)).symm.toLinearEquiv ⁅(x : L), z⁆ =
            ⁅x, TensorProduct.congr (restrictLieEquiv H V).symm.toLinearEquiv
              (restrictLieEquiv H (TensorPower K L V n)).symm.toLinearEquiv z⁆ := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul v w =>
          rw [TensorProduct.LieModule.lie_tmul_right, map_add, TensorProduct.congr_tmul,
            TensorProduct.congr_tmul, TensorProduct.congr_tmul,
            TensorProduct.LieModule.lie_tmul_right]
          rfl
        | add z₁ z₂ h₁ h₂ => simp only [lie_add, map_add, h₁, h₂]
      change e ⁅(x : L), t⁆ = ⁅x, e t⁆
      set u := tensorPowerSuccEquiv K L V n t
      have ht : t = (tensorPowerSuccEquiv K L V n).symm u :=
        ((tensorPowerSuccEquiv K L V n).symm_apply_apply t).symm
      rw [hl, h1]
      conv_rhs => rw [ht, h1]
      exact hcompat u }

/-- `TensorPower K L V 0` is trivial over every Lie subalgebra `H`. -/
instance instIsTrivialTensorPowerZeroSubalgebra (H : LieSubalgebra K L) :
    IsTrivial H (TensorPower K L V 0) :=
  ⟨fun x t ↦ lie_tensorPower_zero (x : L) t⟩

/-- Triangularizability passes from `V` to every `TensorPower K L V n`. -/
instance instIsTriangularizableTensorPower [IsTriangularizable K L V] (n : ℕ) :
    IsTriangularizable K L (TensorPower K L V n) := by
  induction n with
  | zero => exact isTriangularizable_of_isTrivial
  | succ n ih =>
    let _ := ih; exact isTriangularizable_of_lieModuleEquiv (tensorPowerSuccEquiv K L V n)

/-- Triangularizability over a Lie subalgebra `H` passes from `V` to `TensorPower K L V n`. -/
instance instIsTriangularizableTensorPowerSubalgebra (H : LieSubalgebra K L)
    [IsTriangularizable K H V] (n : ℕ) :
    IsTriangularizable K H (TensorPower K L V n) := by
  induction n with
  | zero => exact isTriangularizable_of_isTrivial
  | succ n ih =>
    let _ := ih; exact isTriangularizable_of_lieModuleEquiv (tensorPowerSuccEquivSubalgebra H n)

/-- `LinearWeights` holds for `TensorPower K L V 0` when `L` is nilpotent. -/
instance instLinearWeightsTensorPowerZero [LieRing.IsNilpotent L] :
    LinearWeights K L (TensorPower K L V 0) := linearWeights_of_isTrivial

/-- `LinearWeights` holds for `TensorPower K L V 0` over any nilpotent Lie subalgebra `H`. -/
instance instLinearWeightsTensorPowerZeroSubalgebra (H : LieSubalgebra K L)
    [LieRing.IsNilpotent H] : LinearWeights K H (TensorPower K L V 0) :=
  linearWeights_of_isTrivial

/-- `LinearWeights` passes from `V` to every `TensorPower K L V n` when `L` is nilpotent. -/
instance instLinearWeightsTensorPower [LieRing.IsNilpotent L] [FiniteDimensional K V]
    [IsTriangularizable K L V] [LinearWeights K L V] (n : ℕ) :
    LinearWeights K L (TensorPower K L V n) := by
  induction n with
  | zero => exact linearWeights_of_isTrivial
  | succ n ih => let _ := ih; exact linearWeights_of_lieModuleEquiv (tensorPowerSuccEquiv K L V n)

/-- `LinearWeights` over a nilpotent Lie subalgebra `H` passes from `V` to
`TensorPower K L V n`. -/
instance instLinearWeightsTensorPowerSubalgebra (H : LieSubalgebra K L) [LieRing.IsNilpotent H]
    [FiniteDimensional K V] [IsTriangularizable K H V] [LinearWeights K H V] (n : ℕ) :
    LinearWeights K H (TensorPower K L V n) := by
  induction n with
  | zero => exact linearWeights_of_isTrivial
  | succ n ih =>
    let _ := ih; exact linearWeights_of_lieModuleEquiv (tensorPowerSuccEquivSubalgebra H n)

end TensorPowerWeights

/-! ### 2. Formal characters of tensor powers and exponent involution -/

open TauCeti LieAlgebra Module

section TensorPowerCharacter

variable {K : Type u} {L : Type v} {V : Type w} [Field K] [LieRing L] [LieAlgebra K L]
  {H : LieSubalgebra K L} [LieRing.IsNilpotent H]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]

/-- **The formal character of the `0`-th tensor power is `1`.** -/
theorem formalCharacter_tensorPower_zero :
    formalCharacter K H (LieModule.TensorPower K L V 0) = 1 := by
  classical
  refine AddMonoidAlgebra.ext (Finsupp.ext fun χ ↦ ?_)
  rw [formalCharacter_coeff, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
  by_cases hχ : χ = 0
  · subst hχ
    have htop : genWeightSpace (LieModule.TensorPower K L V 0) ((0 : Dual K H) : H → K) = ⊤ :=
      eq_top_iff.mpr fun m _ ↦ weightSpace_le_genWeightSpace _ _ <|
        (mem_weightSpace _ _).mpr fun x ↦ by simp [IsTrivial.trivial]
    rw [htop, ← LieSubmodule.finrank_toSubmodule, LieSubmodule.top_toSubmodule, finrank_top,
      LieModule.finrank_tensorPower_zero]
    simp
  · have hbot : genWeightSpace (LieModule.TensorPower K L V 0) (χ : H → K) = ⊥ := by
      by_contra hne
      exact hχ (DFunLike.coe_injective (eq_zero_of_genWeightSpace_ne_bot_of_isTrivial hne))
    rw [hbot, Finsupp.single_eq_of_ne hχ]
    simp

/-- **Multiplicativity of formal characters on iterated tensor powers.** -/
@[simp]
theorem formalCharacter_tensorPower [FiniteDimensional K V] [IsTriangularizable K H V]
    [LinearWeights K H V] (n : ℕ) :
    formalCharacter K H (LieModule.TensorPower K L V n) = (formalCharacter K H V) ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact formalCharacter_tensorPower_zero
  | succ n ih =>
    have hcongr : formalCharacter K H (LieModule.TensorPower K L V (n + 1)) =
        formalCharacter K H (LieModule.RestrictLie H V ⊗[K]
          LieModule.RestrictLie H (LieModule.TensorPower K L V n)) :=
      formalCharacter_congr (LieModule.tensorPowerSuccEquivSubalgebra H n)
    have hmul : formalCharacter K H (LieModule.RestrictLie H V ⊗[K]
          LieModule.RestrictLie H (LieModule.TensorPower K L V n)) =
        formalCharacter K H (LieModule.RestrictLie H V) *
          formalCharacter K H (LieModule.RestrictLie H (LieModule.TensorPower K L V n)) :=
      formalCharacter_tensor
    have hL : formalCharacter K H (LieModule.RestrictLie H V) = formalCharacter K H V :=
      formalCharacter_congr (LieModule.restrictLieEquiv H V)
    have hR : formalCharacter K H (LieModule.RestrictLie H (LieModule.TensorPower K L V n)) =
        formalCharacter K H (LieModule.TensorPower K L V n) :=
      formalCharacter_congr (LieModule.restrictLieEquiv H (LieModule.TensorPower K L V n))
    rw [hcongr, hmul, hL, hR, ih, pow_succ']

end TensorPowerCharacter

end LieModule

namespace AddMonoidAlgebra

section InvertWeightAlgebra

variable {R M : Type*} [Semiring R] [AddCommGroup M]

/-- The **exponent-inversion involution** on an additive monoid algebra `R[M]`, sending
`single x c ↦ single (-x) c`. -/
@[expose] noncomputable def invertWeightAlgebra : AddMonoidAlgebra R M →+* AddMonoidAlgebra R M :=
  (AddMonoidAlgebra.mapDomainRingEquiv R (AddEquiv.neg M)).toRingHom

/-- Definitional unfolding of `AddMonoidAlgebra.invertWeightAlgebra`. -/
theorem invertWeightAlgebra_def :
    (invertWeightAlgebra : AddMonoidAlgebra R M →+* AddMonoidAlgebra R M) =
      (AddMonoidAlgebra.mapDomainRingEquiv R (AddEquiv.neg M)).toRingHom := rfl

@[simp]
theorem invertWeightAlgebra_single (x : M) (c : R) :
    invertWeightAlgebra (AddMonoidAlgebra.single x c) = AddMonoidAlgebra.single (-x) c := by
  simp [invertWeightAlgebra_def]

@[simp]
theorem coeff_invertWeightAlgebra (f : AddMonoidAlgebra R M) (x : M) :
    (invertWeightAlgebra f).coeff x = f.coeff (-x) := by
  simp [invertWeightAlgebra_def]

@[simp]
theorem invertWeightAlgebra_invertWeightAlgebra (f : AddMonoidAlgebra R M) :
    invertWeightAlgebra (invertWeightAlgebra f) = f := by
  ext x; simp

theorem invertWeightAlgebra_injective :
    Function.Injective (invertWeightAlgebra : AddMonoidAlgebra R M →+* AddMonoidAlgebra R M) :=
  (AddMonoidAlgebra.mapDomainRingEquiv R (AddEquiv.neg M)).injective

/-- The constant term of `f * invertWeightAlgebra g` is
`∑ x ∈ f.coeff.support, f.coeff x * g.coeff x`. -/
theorem coeff_mul_invertWeightAlgebra_zero (f g : AddMonoidAlgebra R M) :
    (f * invertWeightAlgebra g).coeff 0 = ∑ x ∈ f.coeff.support, f.coeff x * g.coeff x := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change ∑ b ∈ (invertWeightAlgebra g).coeff.support,
      (if a + b = 0 then f.coeff a * (invertWeightAlgebra g).coeff b else 0) =
    f.coeff a * g.coeff a
  rw [Finset.sum_eq_single (-a)]
  · simp
  · intro b _ hba
    exact ite_eq_right fun hab ↦ absurd (eq_neg_of_add_eq_zero_right hab) hba
  · intro hna
    have hga : g.coeff a = 0 := by simpa using Finsupp.notMem_support_iff.mp hna
    simp [hga]

end InvertWeightAlgebra

end AddMonoidAlgebra

/-! ### 3. Canonical fundamental-weight coordinates on `TauCeti.integralWeightLattice` -/

namespace LieAlgebra

open TauCeti _root_.LieModule Module AddMonoidAlgebra

section FundamentalWeights

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L]

/-- The **fundamental weight** `ϖᵢ` associated to a simple root `i : b.support`, defined as the
dual basis vector to the simple coroot basis `b.toCoweightBasis`. -/
noncomputable def fundamentalWeight (b : (IsKilling.rootSystem H).Base)
    (i : b.support) : Dual K H :=
  let _ := Classical.decEq b.support
  b.toCoweightBasis.dualBasis i

private theorem fundamentalWeight_eq_coord_aux (b : (IsKilling.rootSystem H).Base)
    (i : b.support) : fundamentalWeight b i = b.toCoweightBasis.coord i := by
  let _ := Classical.decEq b.support
  rw [fundamentalWeight, b.toCoweightBasis.coe_dualBasis]

/-- Definitional characterization of `LieAlgebra.fundamentalWeight` via
`b.toCoweightBasis.dualBasis`. -/
theorem fundamentalWeight_def (b : (IsKilling.rootSystem H).Base) [DecidableEq b.support]
    (i : b.support) : fundamentalWeight b i = b.toCoweightBasis.dualBasis i := by
  rw [fundamentalWeight_eq_coord_aux, b.toCoweightBasis.coe_dualBasis]

@[simp]
theorem fundamentalWeight_apply_coroot_self (b : (IsKilling.rootSystem H).Base) (i : b.support) :
    fundamentalWeight b i (IsKilling.coroot (i : H.root)) = 1 := by
  classical
  rw [← IsKilling.rootSystem_coroot_apply, fundamentalWeight_def, ← b.toCoweightBasis_apply i,
    b.toCoweightBasis.dualBasis_apply_self]
  simp

@[simp]
theorem fundamentalWeight_apply_coroot_of_ne (b : (IsKilling.rootSystem H).Base)
    {i j : b.support} (hne : i ≠ j) :
    fundamentalWeight b i (IsKilling.coroot (j : H.root)) = 0 := by
  classical
  rw [← IsKilling.rootSystem_coroot_apply, fundamentalWeight_def, ← b.toCoweightBasis_apply j,
    b.toCoweightBasis.dualBasis_apply_self]
  simp [hne.symm]

theorem fundamentalWeight_apply_coroot (b : (IsKilling.rootSystem H).Base) [DecidableEq b.support]
    (i j : b.support) :
    fundamentalWeight b i ((IsKilling.rootSystem H).coroot j) = if j = i then 1 else 0 := by
  rw [IsKilling.rootSystem_coroot_apply]
  split_ifs with h
  · subst h; exact fundamentalWeight_apply_coroot_self b j
  · exact fundamentalWeight_apply_coroot_of_ne b (Ne.symm h)

/-- Every fundamental weight `ϖᵢ` is dominant integral. -/
theorem isDominantIntegral_fundamentalWeight (b : (IsKilling.rootSystem H).Base)
    (i : b.support) : IsDominantIntegral b (fundamentalWeight b i) := by
  classical
  rw [isDominantIntegral_iff]
  intro j hj
  by_cases hji : j = i.1
  · subst hji; exact ⟨1, by simp⟩
  · have hne : i ≠ ⟨j, hj⟩ := fun he ↦ hji (congrArg Subtype.val he).symm
    exact ⟨0, by
      rw [IsKilling.rootSystem_coroot_apply]
      exact (fundamentalWeight_apply_coroot_of_ne b hne).trans (by simp)⟩

/-- Every fundamental weight lies in the integral weight lattice. -/
theorem fundamentalWeight_mem_integralWeightLattice (b : (IsKilling.rootSystem H).Base)
    (i : b.support) : fundamentalWeight b i ∈ integralWeightLattice H :=
  mem_integralWeightLattice_iff.mpr (isDominantIntegral_fundamentalWeight b i).isIntegralWeight

private theorem sum_coweightPairing_smul_fundamentalWeight (b : (IsKilling.rootSystem H).Base)
    {lam : Dual K H} (hlam : IsIntegralWeight lam) :
    ∑ i : b.support, coweightPairing lam i • fundamentalWeight b i = lam := by
  classical
  conv_rhs => rw [← b.toCoweightBasis.sum_dual_apply_smul_coord lam]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [b.toCoweightBasis_apply i, ← intCast_coweightPairing hlam i,
    ← fundamentalWeight_eq_coord_aux b i]
  exact (Int.cast_smul_eq_zsmul K _ _).symm

/-- **The fundamental weights span the integral weight lattice over `ℤ`.** -/
theorem span_fundamentalWeight_eq_integralWeightLattice (b : (IsKilling.rootSystem H).Base) :
    Submodule.span ℤ (Set.range (fundamentalWeight b)) = integralWeightLattice H := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun lam hlam ↦ ?_
  · rintro _ ⟨i, rfl⟩; exact fundamentalWeight_mem_integralWeightLattice b i
  rw [← sum_coweightPairing_smul_fundamentalWeight b (mem_integralWeightLattice_iff.mp hlam)]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The fundamental weights are `ℤ`-linearly independent in `Dual K H`. -/
theorem linearIndependent_fundamentalWeight (b : (IsKilling.rootSystem H).Base) :
    LinearIndependent ℤ (fundamentalWeight b) := by
  let _ := Classical.decEq b.support
  have hlin : LinearIndependent ℤ (fun i : b.support ↦ b.toCoweightBasis.coord i) := by
    rw [← b.toCoweightBasis.coe_dualBasis]
    exact b.toCoweightBasis.dualBasis.linearIndependent.restrict_scalars' ℤ
  have heq : fundamentalWeight b = b.toCoweightBasis.coord :=
    funext fun i ↦ fundamentalWeight_eq_coord_aux b i
  rwa [heq]

/-- **The fundamental-weight `ℤ`-basis** of `TauCeti.integralWeightLattice H`. -/
noncomputable def integralWeightBasis (b : (IsKilling.rootSystem H).Base) :
    Basis b.support ℤ (integralWeightLattice H) :=
  Basis.mk (v := fun i : b.support ↦
      ⟨fundamentalWeight b i, fundamentalWeight_mem_integralWeightLattice b i⟩)
    (LinearIndependent.of_comp (integralWeightLattice H).subtype
      (linearIndependent_fundamentalWeight b))
    (by
      intro lam _
      have hmem : (lam : Dual K H) ∈ Submodule.span ℤ (Set.range (fundamentalWeight b)) := by
        rw [span_fundamentalWeight_eq_integralWeightLattice b]; exact lam.2
      have hset : ((integralWeightLattice H).subtype '' Set.range fun i : b.support ↦
          (⟨fundamentalWeight b i, fundamentalWeight_mem_integralWeightLattice b i⟩ :
            integralWeightLattice H)) = Set.range (fundamentalWeight b) := by
        ext x
        exact ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ ↦ ⟨i, h⟩, fun ⟨i, h⟩ ↦
          ⟨⟨fundamentalWeight b i, fundamentalWeight_mem_integralWeightLattice b i⟩, ⟨i, rfl⟩, h⟩⟩
      have hmem' : (lam : Dual K H) ∈ Submodule.map (integralWeightLattice H).subtype
          (Submodule.span ℤ (Set.range fun i : b.support ↦
            (⟨fundamentalWeight b i, fundamentalWeight_mem_integralWeightLattice b i⟩ :
              integralWeightLattice H))) := by rw [Submodule.map_span, hset]; exact hmem
      obtain ⟨w, hw, hweq⟩ := hmem'
      rwa [← Subtype.ext hweq])

@[simp] theorem coe_integralWeightBasis_apply (b : (IsKilling.rootSystem H).Base)
    (i : b.support) : (integralWeightBasis b i : Dual K H) = fundamentalWeight b i := by
  rw [integralWeightBasis, Basis.mk_apply]

@[simp] theorem integralWeightBasis_repr_apply (b : (IsKilling.rootSystem H).Base)
    (lam : integralWeightLattice H) (i : b.support) :
    (integralWeightBasis b).repr lam i = coweightPairing (lam : Dual K H) i := by
  classical
  have hsum : ∑ j : b.support, coweightPairing (lam : Dual K H) j • integralWeightBasis b j =
      lam := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    simp_rw [SetLike.val_smul, coe_integralWeightBasis_apply]
    exact sum_coweightPairing_smul_fundamentalWeight b (mem_integralWeightLattice_iff.mp lam.2)
  conv_lhs => rw [← hsum, map_sum]
  simp [Finsupp.single_apply]

/-- **The canonical fundamental-weight coordinate equivalence**
`TauCeti.integralWeightLattice H ≃ₗ[ℤ] (Fin (Fintype.card b.support) → ℤ)`. -/
noncomputable def integralWeightLatticeEquiv (b : (IsKilling.rootSystem H).Base) :
    integralWeightLattice H ≃ₗ[ℤ] (Fin (Fintype.card b.support) → ℤ) :=
  (integralWeightBasis b).equivFun.trans
    (LinearEquiv.funCongrLeft ℤ ℤ (Fintype.equivFin b.support).symm)

@[simp] theorem integralWeightLatticeEquiv_apply (b : (IsKilling.rootSystem H).Base)
    (lam : integralWeightLattice H) (k : Fin (Fintype.card b.support)) :
    integralWeightLatticeEquiv b lam k =
      coweightPairing (lam : Dual K H) ((Fintype.equivFin b.support).symm k) := by
  change (integralWeightBasis b).equivFun lam ((Fintype.equivFin b.support).symm k) = _
  simp [Basis.equivFun_apply]

theorem coe_integralWeightLatticeEquiv_symm (b : (IsKilling.rootSystem H).Base)
    (f : Fin (Fintype.card b.support) → ℤ) :
    ((integralWeightLatticeEquiv b).symm f : Dual K H) =
      ∑ i : b.support, f (Fintype.equivFin b.support i) • fundamentalWeight b i := by
  have hsum : (integralWeightLatticeEquiv b).symm f =
      ∑ i : b.support, f (Fintype.equivFin b.support i) • integralWeightBasis b i := by
    rw [integralWeightLatticeEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.funCongrLeft_symm,
      LinearEquiv.funCongrLeft_apply]
    simp [Basis.equivFun_symm_apply]
  rw [hsum, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp

/-- **The Laurent polynomial ring isomorphism** on the integral weight lattice induced by
fundamental-weight coordinates. -/
noncomputable def integralWeightAlgebraEquiv (b : (IsKilling.rootSystem H).Base) :
    AddMonoidAlgebra ℤ (integralWeightLattice H) ≃+*
      AddMonoidAlgebra ℤ (Fin (Fintype.card b.support) → ℤ) :=
  AddMonoidAlgebra.mapDomainRingEquiv ℤ (integralWeightLatticeEquiv b).toAddEquiv

@[simp] theorem integralWeightAlgebraEquiv_single (b : (IsKilling.rootSystem H).Base)
    (lam : integralWeightLattice H) (c : ℤ) :
    integralWeightAlgebraEquiv b (AddMonoidAlgebra.single lam c) =
      AddMonoidAlgebra.single (integralWeightLatticeEquiv b lam) c := by
  simp [integralWeightAlgebraEquiv]

@[simp] theorem coeff_integralWeightAlgebraEquiv (b : (IsKilling.rootSystem H).Base)
    (f : AddMonoidAlgebra ℤ (integralWeightLattice H)) (v : Fin (Fintype.card b.support) → ℤ) :
    (integralWeightAlgebraEquiv b f).coeff v = f.coeff ((integralWeightLatticeEquiv b).symm v) := by
  simp [integralWeightAlgebraEquiv]

theorem coeff_integralWeightAlgebraEquiv_zero (b : (IsKilling.rootSystem H).Base)
    (f : AddMonoidAlgebra ℤ (integralWeightLattice H)) :
    (integralWeightAlgebraEquiv b f).coeff 0 = f.coeff 0 := by simp

theorem coeff_integralWeightAlgebraEquiv_apply (b : (IsKilling.rootSystem H).Base)
    (f : AddMonoidAlgebra ℤ (integralWeightLattice H)) (lam : integralWeightLattice H) :
    (integralWeightAlgebraEquiv b f).coeff (integralWeightLatticeEquiv b lam) = f.coeff lam := by
  simp

/-! ### 4. Transport to Laurent polynomials -/

/-- Additive transport from `AddMonoidAlgebra ℤ (Dual K H)` to the Laurent polynomial ring
`AddMonoidAlgebra ℤ (Fin (Fintype.card b.support) → ℤ)` by restricting to `integralWeightLattice H`
and applying `TauCeti.integralWeightAlgebraEquiv`. -/
noncomputable def weightAlgebraToLaurent (b : (IsKilling.rootSystem H).Base) :
    AddMonoidAlgebra ℤ (Dual K H) →+ AddMonoidAlgebra ℤ (Fin (Fintype.card b.support) → ℤ) :=
  (integralWeightAlgebraEquiv b).toAddMonoidHom.comp
    (AddMonoidAlgebra.comapDomainAddMonoidHom Subtype.val Subtype.val_injective)

@[simp] theorem coeff_weightAlgebraToLaurent_apply (b : (IsKilling.rootSystem H).Base)
    (x : AddMonoidAlgebra ℤ (Dual K H)) (lam : integralWeightLattice H) :
    (weightAlgebraToLaurent b x).coeff (integralWeightLatticeEquiv b lam) =
      x.coeff (lam : Dual K H) := by simp [weightAlgebraToLaurent]

@[simp] theorem coeff_weightAlgebraToLaurent_zero (b : (IsKilling.rootSystem H).Base)
    (x : AddMonoidAlgebra ℤ (Dual K H)) : (weightAlgebraToLaurent b x).coeff 0 = x.coeff 0 := by
  simpa using coeff_weightAlgebraToLaurent_apply b x 0

@[simp] theorem weightAlgebraToLaurent_one (b : (IsKilling.rootSystem H).Base) :
    weightAlgebraToLaurent b 1 = 1 := by
  simp only [weightAlgebraToLaurent, AddMonoidHom.comp_apply,
    AddMonoidAlgebra.comapDomainAddMonoidHom_apply, AddMonoidAlgebra.one_def]
  change (integralWeightAlgebraEquiv b) (AddMonoidAlgebra.comapDomain Subtype.val
    Subtype.val_injective (AddMonoidAlgebra.single ((0 : integralWeightLattice H) : Dual K H) 1)) =
    AddMonoidAlgebra.single 0 1
  rw [AddMonoidAlgebra.comapDomain_single_map, integralWeightAlgebraEquiv_single, map_zero]

theorem weightAlgebraToLaurent_single (b : (IsKilling.rootSystem H).Base) {lam : Dual K H}
    (hlam : IsIntegralWeight lam) (c : ℤ) :
    weightAlgebraToLaurent b (AddMonoidAlgebra.single lam c) =
      AddMonoidAlgebra.single
        (integralWeightLatticeEquiv b ⟨lam, mem_integralWeightLattice_iff.mpr hlam⟩) c := by
  simp only [weightAlgebraToLaurent, AddMonoidHom.comp_apply,
    AddMonoidAlgebra.comapDomainAddMonoidHom_apply]
  change (integralWeightAlgebraEquiv b) (AddMonoidAlgebra.comapDomain Subtype.val
    Subtype.val_injective (AddMonoidAlgebra.single
      ((⟨lam, mem_integralWeightLattice_iff.mpr hlam⟩ : integralWeightLattice H) : Dual K H) c)) =
    _
  rw [AddMonoidAlgebra.comapDomain_single_map, integralWeightAlgebraEquiv_single]

omit [CharZero K] [IsTriangularizable K H L] in
private theorem mapDomain_comapDomain_of_isIntegral (x : AddMonoidAlgebra ℤ (Dual K H))
    (hx : ∀ χ, x.coeff χ ≠ 0 → IsIntegralWeight χ) :
    AddMonoidAlgebra.mapDomain (Subtype.val : integralWeightLattice H → Dual K H)
        (AddMonoidAlgebra.comapDomain Subtype.val Subtype.val_injective x) = x := by
  refine AddMonoidAlgebra.mapDomain_comapDomain ?_ Subtype.val_injective
  intro χ hχ
  exact ⟨⟨χ, mem_integralWeightLattice_iff.mpr (hx χ (Finsupp.mem_support_iff.mp hχ))⟩, rfl⟩

theorem weightAlgebraToLaurent_mul (b : (IsKilling.rootSystem H).Base)
    {x y : AddMonoidAlgebra ℤ (Dual K H)}
    (hx : ∀ χ, x.coeff χ ≠ 0 → IsIntegralWeight χ)
    (hy : ∀ χ, y.coeff χ ≠ 0 → IsIntegralWeight χ) :
    weightAlgebraToLaurent b (x * y) = weightAlgebraToLaurent b x * weightAlgebraToLaurent b y := by
  let inclHom : integralWeightLattice H →+ Dual K H :=
    (integralWeightLattice H).subtype.toAddMonoidHom
  let mapRing : AddMonoidAlgebra ℤ (integralWeightLattice H) →+* AddMonoidAlgebra ℤ (Dual K H) :=
    AddMonoidAlgebra.mapDomainRingHom ℤ inclHom
  let cx := AddMonoidAlgebra.comapDomain (Subtype.val : integralWeightLattice H → Dual K H)
    Subtype.val_injective x
  let cy := AddMonoidAlgebra.comapDomain (Subtype.val : integralWeightLattice H → Dual K H)
    Subtype.val_injective y
  have hmx : mapRing cx = x := mapDomain_comapDomain_of_isIntegral x hx
  have hmy : mapRing cy = y := mapDomain_comapDomain_of_isIntegral y hy
  have hprod : AddMonoidAlgebra.comapDomain (Subtype.val : integralWeightLattice H → Dual K H)
      Subtype.val_injective (x * y) = cx * cy := by
    rw [← hmx, ← hmy, ← map_mul]; ext a; simp [mapRing, inclHom]
  change (integralWeightAlgebraEquiv b)
    (AddMonoidAlgebra.comapDomain Subtype.val Subtype.val_injective (x * y)) = _
  rw [hprod, map_mul]; rfl

omit [CharZero K] [IsTriangularizable K H L] in
private theorem isIntegral_of_coeff_mul_ne_zero {x y : AddMonoidAlgebra ℤ (Dual K H)}
    (hx : ∀ χ, x.coeff χ ≠ 0 → IsIntegralWeight χ)
    (hy : ∀ χ, y.coeff χ ≠ 0 → IsIntegralWeight χ)
    {χ : Dual K H} (hχ : (x * y).coeff χ ≠ 0) : IsIntegralWeight χ := by
  classical
  by_contra hnot; refine hχ ?_; rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun hab ↦ ?_
  exact absurd (hab ▸ (hx a (Finsupp.mem_support_iff.mp ha)).add
    (hy b (Finsupp.mem_support_iff.mp hb))) hnot

omit [CharZero K] [IsTriangularizable K H L] in
private theorem isIntegral_single_ne_zero {lam : Dual K H} (hlam : IsIntegralWeight lam) (c : ℤ)
    {χ : Dual K H} (hχ : (AddMonoidAlgebra.single lam c).coeff χ ≠ 0) : IsIntegralWeight χ := by
  classical
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hχ
  rcases eq_or_ne lam χ with rfl | hne
  · exact hlam
  · simp [hne] at hχ

omit [CharZero K] [IsTriangularizable K H L] in
private theorem isIntegral_of_coeff_pow_ne_zero {x : AddMonoidAlgebra ℤ (Dual K H)}
    (hx : ∀ χ, x.coeff χ ≠ 0 → IsIntegralWeight χ) (n : ℕ)
    {χ : Dual K H} (hχ : (x ^ n).coeff χ ≠ 0) : IsIntegralWeight χ := by
  induction n generalizing χ with
  | zero =>
    rw [pow_zero, AddMonoidAlgebra.one_def] at hχ
    exact isIntegral_single_ne_zero isIntegralWeight_zero 1 hχ
  | succ n ih => rw [pow_succ'] at hχ; exact isIntegral_of_coeff_mul_ne_zero hx (fun _ ↦ ih) hχ

theorem weightAlgebraToLaurent_pow (b : (IsKilling.rootSystem H).Base)
    {x : AddMonoidAlgebra ℤ (Dual K H)}
    (hx : ∀ χ, x.coeff χ ≠ 0 → IsIntegralWeight χ) (n : ℕ) :
    weightAlgebraToLaurent b (x ^ n) = (weightAlgebraToLaurent b x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', weightAlgebraToLaurent_mul b hx
      (fun _ ↦ isIntegral_of_coeff_pow_ne_zero hx n), ih]

theorem weightAlgebraToLaurent_invertWeightAlgebra (b : (IsKilling.rootSystem H).Base)
    (x : AddMonoidAlgebra ℤ (Dual K H)) :
    weightAlgebraToLaurent b (invertWeightAlgebra x) =
      invertWeightAlgebra (weightAlgebraToLaurent b x) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun v ↦ ?_)
  set lam := (integralWeightLatticeEquiv b).symm v
  have hv : v = integralWeightLatticeEquiv b lam :=
    ((integralWeightLatticeEquiv b).apply_symm_apply v).symm
  rw [hv, coeff_weightAlgebraToLaurent_apply, coeff_invertWeightAlgebra,
    coeff_invertWeightAlgebra, ← map_neg, coeff_weightAlgebraToLaurent_apply]; rfl

/-- An integral weight `lam` transported to a Laurent monomial in `ℤ[ℤ^{rank}]`. -/
@[expose] noncomputable def singleWeightToLaurent (b : (IsKilling.rootSystem H).Base)
    (lam : Dual K H) (hlam : IsIntegralWeight lam) :
    AddMonoidAlgebra ℤ (Fin (Fintype.card b.support) → ℤ) :=
  AddMonoidAlgebra.single
    (integralWeightLatticeEquiv b ⟨lam, mem_integralWeightLattice_iff.mpr hlam⟩) 1

/-- Definitional unfolding of `LieAlgebra.singleWeightToLaurent`. -/
theorem singleWeightToLaurent_def (b : (IsKilling.rootSystem H).Base)
    (lam : Dual K H) (hlam : IsIntegralWeight lam) : singleWeightToLaurent b lam hlam =
      AddMonoidAlgebra.single (integralWeightLatticeEquiv b
        ⟨lam, mem_integralWeightLattice_iff.mpr hlam⟩) 1 := rfl

theorem weightAlgebraToLaurent_single_one (b : (IsKilling.rootSystem H).Base)
    {lam : Dual K H} (hlam : IsIntegralWeight lam) :
    weightAlgebraToLaurent b (AddMonoidAlgebra.single lam 1) = singleWeightToLaurent b lam hlam :=
  (weightAlgebraToLaurent_single b hlam 1).trans (singleWeightToLaurent_def b lam hlam).symm

@[simp] theorem singleWeightToLaurent_zero (b : (IsKilling.rootSystem H).Base) :
    singleWeightToLaurent b 0 isIntegralWeight_zero = 1 := by
  rw [singleWeightToLaurent_def]
  change AddMonoidAlgebra.single (integralWeightLatticeEquiv b 0) 1 = 1
  simp [AddMonoidAlgebra.one_def]

theorem singleWeightToLaurent_add (b : (IsKilling.rootSystem H).Base) {lam mu : Dual K H}
    (hlam : IsIntegralWeight lam) (hmu : IsIntegralWeight mu) :
    singleWeightToLaurent b (lam + mu) (hlam.add hmu) =
      singleWeightToLaurent b lam hlam * singleWeightToLaurent b mu hmu := by
  rw [singleWeightToLaurent_def, singleWeightToLaurent_def, singleWeightToLaurent_def,
    AddMonoidAlgebra.single_mul_single, one_mul]
  have hsum : (⟨lam, mem_integralWeightLattice_iff.mpr hlam⟩ : integralWeightLattice H) +
      ⟨mu, mem_integralWeightLattice_iff.mpr hmu⟩ =
      ⟨lam + mu, mem_integralWeightLattice_iff.mpr (hlam.add hmu)⟩ := Subtype.ext rfl
  rw [← hsum, map_add]

@[simp] theorem singleWeightToLaurent_neg (b : (IsKilling.rootSystem H).Base) {lam : Dual K H}
    (hlam : IsIntegralWeight lam) :
    singleWeightToLaurent b (-lam) hlam.neg =
      invertWeightAlgebra (singleWeightToLaurent b lam hlam) := by
  rw [singleWeightToLaurent_def, singleWeightToLaurent_def, invertWeightAlgebra_single]
  have hneg : -(⟨lam, mem_integralWeightLattice_iff.mpr hlam⟩ : integralWeightLattice H) =
      ⟨-lam, mem_integralWeightLattice_iff.mpr hlam.neg⟩ := Subtype.ext rfl
  rw [← hneg, map_neg]

/-- The Weyl denominator `Δ` transported to the fundamental-weight Laurent polynomial ring. -/
@[expose] noncomputable def weylDenominatorToLaurent (b : (IsKilling.rootSystem H).Base) :
    AddMonoidAlgebra ℤ (Fin (Fintype.card b.support) → ℤ) :=
  weightAlgebraToLaurent b (weylDenominator (IsKilling.rootSystem H) b)

/-- Definitional unfolding of `LieAlgebra.weylDenominatorToLaurent`. -/
theorem weylDenominatorToLaurent_def (b : (IsKilling.rootSystem H).Base) :
    weylDenominatorToLaurent b =
      weightAlgebraToLaurent b (weylDenominator (IsKilling.rootSystem H) b) := rfl

private theorem isIntegral_one_sub_single_neg_root (i : H.root) {χ : Dual K H}
    (hχ : (1 - AddMonoidAlgebra.single (-(IsKilling.rootSystem H).root i) (1 : ℤ)).coeff χ ≠ 0) :
    IsIntegralWeight χ := by
  classical
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finsupp.single_apply] at hχ
  rcases eq_or_ne 0 χ with rfl | h0
  · exact isIntegralWeight_zero
  · rcases eq_or_ne (-(IsKilling.rootSystem H).root i) χ with rfl | hne
    · exact (mem_integralWeightLattice_iff.mp (root_mem_integralWeightLattice i)).neg
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne), sub_self] at hχ
      exact absurd rfl hχ

private theorem isIntegral_prod_one_sub_single_neg_root (s : Finset H.root) {χ : Dual K H}
    (hχ : (∏ i ∈ s,
      (1 - AddMonoidAlgebra.single (-(IsKilling.rootSystem H).root i) (1 : ℤ))).coeff χ ≠ 0) :
    IsIntegralWeight χ := by
  classical
  induction s using Finset.induction_on generalizing χ with
  | empty =>
    rw [Finset.prod_empty, AddMonoidAlgebra.one_def] at hχ
    exact isIntegral_single_ne_zero isIntegralWeight_zero 1 hχ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hχ
    exact isIntegral_of_coeff_mul_ne_zero (fun _ ↦ isIntegral_one_sub_single_neg_root a)
      (fun _ ↦ ih) hχ

private theorem isIntegral_of_coeff_weylDenominator_ne_zero (b : (IsKilling.rootSystem H).Base)
    {χ : Dual K H} (hχ : (weylDenominator (IsKilling.rootSystem H) b).coeff χ ≠ 0) :
    IsIntegralWeight χ := by
  rw [weylDenominator_def] at hχ
  exact isIntegral_prod_one_sub_single_neg_root (posRootsFinset (IsKilling.rootSystem H) b) hχ

theorem weylDenominatorToLaurent_eq_prod (b : (IsKilling.rootSystem H).Base) :
    weylDenominatorToLaurent b =
      ∏ i ∈ posRootsFinset (IsKilling.rootSystem H) b,
        (1 - singleWeightToLaurent b (-(IsKilling.rootSystem H).root i)
          (mem_integralWeightLattice_iff.mp (root_mem_integralWeightLattice i)).neg) := by
  classical
  have hfactor : ∀ s : Finset H.root,
      weightAlgebraToLaurent b (∏ i ∈ s,
        (1 - AddMonoidAlgebra.single (-(IsKilling.rootSystem H).root i) 1)) =
      ∏ i ∈ s, (1 - singleWeightToLaurent b (-(IsKilling.rootSystem H).root i)
        (mem_integralWeightLattice_iff.mp (root_mem_integralWeightLattice i)).neg) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        weightAlgebraToLaurent_mul b (fun _ ↦ isIntegral_one_sub_single_neg_root a)
          (fun _ ↦ isIntegral_prod_one_sub_single_neg_root s),
        ih, map_sub, weightAlgebraToLaurent_one, weightAlgebraToLaurent_single_one]
  rw [weylDenominatorToLaurent_def, weylDenominator_def, hfactor]

@[simp] theorem coeff_weylDenominatorToLaurent_zero (b : (IsKilling.rootSystem H).Base) :
    (weylDenominatorToLaurent b).coeff 0 = 1 := by
  rw [weylDenominatorToLaurent_def, coeff_weightAlgebraToLaurent_zero, coeff_weylDenominator_zero]

/-- The formal character of `M` transported to the fundamental-weight Laurent polynomial ring. -/
@[expose] noncomputable def formalCharacterToLaurent (b : (IsKilling.rootSystem H).Base)
    (M : Type w) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] :
    AddMonoidAlgebra ℤ (Fin (Fintype.card b.support) → ℤ) :=
  weightAlgebraToLaurent b (formalCharacter K H M)

/-- Definitional unfolding of `LieAlgebra.formalCharacterToLaurent`. -/
theorem formalCharacterToLaurent_def (b : (IsKilling.rootSystem H).Base)
    (M : Type w) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] :
    formalCharacterToLaurent b M = weightAlgebraToLaurent b (formalCharacter K H M) := rfl

theorem coeff_formalCharacterToLaurent (b : (IsKilling.rootSystem H).Base)
    {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] (lam : Dual K H) (hlam : IsIntegralWeight lam) :
    (formalCharacterToLaurent b M).coeff
        (integralWeightLatticeEquiv b ⟨lam, mem_integralWeightLattice_iff.mpr hlam⟩) =
      (formalCharacter K H M).coeff lam := by
  rw [formalCharacterToLaurent_def]
  exact coeff_weightAlgebraToLaurent_apply b (formalCharacter K H M)
    ⟨lam, mem_integralWeightLattice_iff.mpr hlam⟩

@[simp] theorem coeff_formalCharacterToLaurent_zero (b : (IsKilling.rootSystem H).Base)
    (M : Type w) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] :
    (formalCharacterToLaurent b M).coeff 0 = (formalCharacter K H M).coeff 0 := by
  rw [formalCharacterToLaurent_def, coeff_weightAlgebraToLaurent_zero]

@[simp] theorem formalCharacterToLaurent_prod (b : (IsKilling.rootSystem H).Base)
    {M N : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N]
    [FiniteDimensional K N] : formalCharacterToLaurent b (M × N) =
      formalCharacterToLaurent b M + formalCharacterToLaurent b N := by
  rw [formalCharacterToLaurent_def, formalCharacterToLaurent_def, formalCharacterToLaurent_def,
    formalCharacter_prod, map_add]

@[simp] theorem formalCharacterToLaurent_tensor (b : (IsKilling.rootSystem H).Base)
    {M N : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N]
    [FiniteDimensional K N] : formalCharacterToLaurent b (M ⊗[K] N) =
      formalCharacterToLaurent b M * formalCharacterToLaurent b N := by
  have htensor : formalCharacter K H (M ⊗[K] N) =
      formalCharacter K H M * formalCharacter K H N := formalCharacter_tensor
  rw [formalCharacterToLaurent_def, formalCharacterToLaurent_def, formalCharacterToLaurent_def,
    htensor, weightAlgebraToLaurent_mul b
      (fun _ h ↦ isIntegralWeight_of_formalCharacter_coeff_ne_zero h)
      (fun _ h ↦ isIntegralWeight_of_formalCharacter_coeff_ne_zero h)]

theorem formalCharacterToLaurent_tensorPower_zero (b : (IsKilling.rootSystem H).Base)
    (V : Type w) [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V] :
    formalCharacterToLaurent b (LieModule.TensorPower K L V 0) = 1 := by
  rw [formalCharacterToLaurent_def, formalCharacter_tensorPower_zero, weightAlgebraToLaurent_one]

@[simp] theorem formalCharacterToLaurent_tensorPower (b : (IsKilling.rootSystem H).Base)
    (V : Type w) [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    [FiniteDimensional K V] (n : ℕ) : formalCharacterToLaurent b (LieModule.TensorPower K L V n) =
      (formalCharacterToLaurent b V) ^ n := by
  rw [formalCharacterToLaurent_def, formalCharacterToLaurent_def, formalCharacter_tensorPower,
    weightAlgebraToLaurent_pow b
      (fun _ h ↦ isIntegralWeight_of_formalCharacter_coeff_ne_zero h) n]

/-- The formal character of `L(lam)` transported to the fundamental-weight Laurent
polynomial ring. -/
@[expose] noncomputable def irreducibleFormalCharacterToLaurent [IsAlgClosed K]
    (b : (IsKilling.rootSystem H).Base) (lam : {l : Dual K H // IsDominantIntegral b l}) :
    AddMonoidAlgebra ℤ (Fin (Fintype.card b.support) → ℤ) :=
  weightAlgebraToLaurent b (irreducibleFormalCharacter b lam)

/-- Definitional unfolding of `LieAlgebra.irreducibleFormalCharacterToLaurent`. -/
theorem irreducibleFormalCharacterToLaurent_def [IsAlgClosed K]
    (b : (IsKilling.rootSystem H).Base) (lam : {l : Dual K H // IsDominantIntegral b l}) :
    irreducibleFormalCharacterToLaurent b lam =
      weightAlgebraToLaurent b (irreducibleFormalCharacter b lam) := rfl

theorem irreducibleFormalCharacterToLaurent_eq_formalCharacterToLaurent [IsAlgClosed K]
    (b : (IsKilling.rootSystem H).Base) (lam : {l : Dual K H // IsDominantIntegral b l})
    [FiniteDimensional K (irreducibleQuotient b lam.1)] :
    irreducibleFormalCharacterToLaurent b lam =
      formalCharacterToLaurent b (irreducibleQuotient b lam.1) := by
  rw [irreducibleFormalCharacterToLaurent_def, formalCharacterToLaurent_def,
    irreducibleFormalCharacter_def]

end FundamentalWeights

/-! ### 5. Algebraic Weyl multiplicity constant-term formulas -/

section ConstantTermFormulas

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]

/-- **Constant-term multiplicity formula** for an arbitrary finite-dimensional `L`-module `M`, in
fundamental-weight Laurent polynomial coordinates. -/
theorem isotypicMultiplicity_eq_laurent_constantTerm (b : (IsKilling.rootSystem H).Base)
    {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] {lam : Dual K H} (hlam : IsDominantIntegral b lam) :
    (LieModule.isotypicMultiplicity K L M (irreducibleQuotient b lam) : ℤ) =
      (formalCharacterToLaurent b M *
        (singleWeightToLaurent b (-lam) hlam.isIntegralWeight.neg *
          weylDenominatorToLaurent b)).coeff 0 := by
  have hinv := coeff_formalCharacter_mul_weylDenominator_eq_isotypicMultiplicity (M := M) b hlam
  have hshift :
      (formalCharacter K H M * weylDenominator (IsKilling.rootSystem H) b).coeff lam =
      (formalCharacter K H M *
        (AddMonoidAlgebra.single (-lam) 1 *
          weylDenominator (IsKilling.rootSystem H) b)).coeff 0 := by
    rw [mul_left_comm, mul_comm (AddMonoidAlgebra.single (-lam) 1),
      AddMonoidAlgebra.coeff_mul_single_apply]; simp
  rw [← hinv, hshift, ← coeff_weightAlgebraToLaurent_zero b]
  have h1 : ∀ χ, (formalCharacter K H M).coeff χ ≠ 0 → IsIntegralWeight χ :=
    fun _ h ↦ isIntegralWeight_of_formalCharacter_coeff_ne_zero h
  have h2 : ∀ χ, (AddMonoidAlgebra.single (-lam) (1 : ℤ)).coeff χ ≠ 0 → IsIntegralWeight χ :=
    fun _ h ↦ isIntegral_single_ne_zero hlam.isIntegralWeight.neg 1 h
  have h3 : ∀ χ, (weylDenominator (IsKilling.rootSystem H) b).coeff χ ≠ 0 →
      IsIntegralWeight χ := fun _ h ↦ isIntegral_of_coeff_weylDenominator_ne_zero b h
  rw [weightAlgebraToLaurent_mul b h1 (fun _ ↦ isIntegral_of_coeff_mul_ne_zero h2 h3),
    weightAlgebraToLaurent_mul b h2 h3,
    weightAlgebraToLaurent_single_one b hlam.isIntegralWeight.neg,
    ← formalCharacterToLaurent_def, ← weylDenominatorToLaurent_def]

/-- **Constant-term multiplicity formula for tensor powers**: in
`AddMonoidAlgebra ℤ (Fin (Fintype.card b.support) → ℤ)`, the multiplicity of `L(lam)` in
`LieModule.TensorPower K L V n` equals the constant term of
`formalCharacterToLaurent b V ^ n * (singleWeightToLaurent b (-lam) _ * Δ₀)`. -/
theorem isotypicMultiplicity_eq_constantTerm (b : (IsKilling.rootSystem H).Base)
    {V : Type w} [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    [FiniteDimensional K V] (n : ℕ) {lam : Dual K H} (hlam : IsDominantIntegral b lam) :
    (LieModule.isotypicMultiplicity K L (LieModule.TensorPower K L V n)
        (irreducibleQuotient b lam) : ℤ) =
      (formalCharacterToLaurent b V ^ n *
        (singleWeightToLaurent b (-lam) hlam.isIntegralWeight.neg *
          weylDenominatorToLaurent b)).coeff 0 := by
  rw [isotypicMultiplicity_eq_laurent_constantTerm b hlam, formalCharacterToLaurent_tensorPower]

private lemma finite_weylGroup_of_isRootSystem
    {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [Finite ι] [P.IsRootSystem] : Finite P.weylGroup := by
  refine Finite.of_injective P.weylGroupToPerm fun g₁ g₂ h ↦ ?_
  have h1 : P.weylGroupToPerm (g₁ * g₂⁻¹) = 1 := by simp [map_mul, map_inv, h]
  suffices g₁ * g₂⁻¹ = 1 from eq_of_mul_inv_eq_one this
  ext m
  have hm : m ∈ Submodule.span R (Set.range P.root) := by
    rw [RootPairing.IsRootSystem.span_root_eq_top]; exact Submodule.mem_top
  induction hm using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul c _ _ ha => rw [smul_comm, ha, one_smul, one_smul]
  | mem _ hmem =>
    obtain ⟨i, rfl⟩ := hmem
    rw [P.weylGroup_apply_root, DFunLike.congr_fun h1 i]; simp

/-- **Weyl-group constant-term multiplicity formula** in `AddMonoidAlgebra ℤ (Dual K H)`:
`|W| * m_lam = ((ch M · Δ) * invertWeightAlgebra (ch L(lam) · Δ)).coeff 0`. -/
theorem card_weylGroup_mul_isotypicMultiplicity_eq_constantTerm
    (b : (IsKilling.rootSystem H).Base)
    {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] {lam : Dual K H} (hlam : IsDominantIntegral b lam) :
    ((Nat.card (IsKilling.rootSystem H).weylGroup : ℤ) *
        LieModule.isotypicMultiplicity K L M (irreducibleQuotient b lam)) =
      ((formalCharacter K H M * weylDenominator (IsKilling.rootSystem H) b) *
        invertWeightAlgebra (irreducibleFormalCharacter b ⟨lam, hlam⟩ *
          weylDenominator (IsKilling.rootSystem H) b)).coeff 0 := by
  have _ : Finite (IsKilling.rootSystem H).weylGroup :=
    finite_weylGroup_of_isRootSystem (IsKilling.rootSystem H)
  let _ := Fintype.ofFinite (IsKilling.rootSystem H).weylGroup
  have _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hlam
  have hweyl : irreducibleFormalCharacter b ⟨lam, hlam⟩ *
      weylDenominator (IsKilling.rootSystem H) b =
      weylNumerator (IsKilling.rootSystem H) b lam := by
    rw [irreducibleFormalCharacter_def]
    exact formalCharacter_mul_weylDenominator_eq_weylNumerator
      (isHighestWeightVector_irreducibleQuotientGenerator b lam)
      (lieSpan_irreducibleQuotientGenerator_eq_top b lam)
  have halt := isDotAlternating_formalCharacter_mul_weylDenominator (M := M) b
  rw [hweyl, weylNumerator_def, map_sum, Finset.mul_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  have hterm : ∀ w : (IsKilling.rootSystem H).weylGroup,
      ((formalCharacter K H M * weylDenominator (IsKilling.rootSystem H) b) *
        invertWeightAlgebra (AddMonoidAlgebra.single
          (dotAction (IsKilling.rootSystem H) b w lam)
          (weylSign (IsKilling.rootSystem H) b w : ℤ))).coeff 0 =
        (LieModule.isotypicMultiplicity K L M (irreducibleQuotient b lam) : ℤ) := by
    intro w
    rw [invertWeightAlgebra_single, AddMonoidAlgebra.coeff_mul_single_apply]
    simp only [neg_neg, zero_add]
    rw [halt.coeff_dotAction w lam,
      coeff_formalCharacter_mul_weylDenominator_eq_isotypicMultiplicity b hlam,
      mul_right_comm, Int.units_coe_mul_self, one_mul]
  rw [Finset.sum_congr rfl fun w _ ↦ hterm w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]

/-- **Transported Laurent polynomial Weyl-group constant-term multiplicity formula** for any
finite-dimensional `L`-module `M`:
`|W| * m_lam = ct[(ch₀ M) * (invert(ch₀ L(lam)) * (Δ₀ * invert Δ₀))]`. -/
theorem card_weylGroup_mul_isotypicMultiplicity_eq_laurent_constantTerm
    (b : (IsKilling.rootSystem H).Base)
    {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] {lam : Dual K H} (hlam : IsDominantIntegral b lam) :
    ((Nat.card (IsKilling.rootSystem H).weylGroup : ℤ) *
        LieModule.isotypicMultiplicity K L M (irreducibleQuotient b lam)) =
      (formalCharacterToLaurent b M *
        (invertWeightAlgebra (irreducibleFormalCharacterToLaurent b ⟨lam, hlam⟩) *
          (weylDenominatorToLaurent b * invertWeightAlgebra (weylDenominatorToLaurent b)))).coeff
        0 := by
  have _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hlam
  rw [card_weylGroup_mul_isotypicMultiplicity_eq_constantTerm b hlam,
    ← coeff_weightAlgebraToLaurent_zero b]
  have hM : ∀ χ, (formalCharacter K H M).coeff χ ≠ 0 → IsIntegralWeight χ :=
    fun _ h ↦ isIntegralWeight_of_formalCharacter_coeff_ne_zero h
  have hL : ∀ χ, (irreducibleFormalCharacter b ⟨lam, hlam⟩).coeff χ ≠ 0 →
      IsIntegralWeight χ := by
    intro χ hχ; rw [irreducibleFormalCharacter_def] at hχ
    exact isIntegralWeight_of_formalCharacter_coeff_ne_zero hχ
  have hΔ : ∀ χ, (weylDenominator (IsKilling.rootSystem H) b).coeff χ ≠ 0 →
      IsIntegralWeight χ :=
    fun _ h ↦ isIntegral_of_coeff_weylDenominator_ne_zero b h
  have hinv : ∀ {x : AddMonoidAlgebra ℤ (Dual K H)},
      (∀ χ, x.coeff χ ≠ 0 → IsIntegralWeight χ) →
      ∀ χ, (invertWeightAlgebra x).coeff χ ≠ 0 → IsIntegralWeight χ := by
    intro x hx χ hχ; rw [coeff_invertWeightAlgebra] at hχ; simpa using (hx (-χ) hχ).neg
  have hstep1 := weightAlgebraToLaurent_mul b
    (fun _ ↦ isIntegral_of_coeff_mul_ne_zero hM hΔ)
    (fun _ ↦ hinv (fun _ ↦ isIntegral_of_coeff_mul_ne_zero hL hΔ) _)
  have hstep2 : weightAlgebraToLaurent b (invertWeightAlgebra
      (irreducibleFormalCharacter b ⟨lam, hlam⟩ * weylDenominator (IsKilling.rootSystem H) b)) =
      invertWeightAlgebra (irreducibleFormalCharacterToLaurent b ⟨lam, hlam⟩) *
        invertWeightAlgebra (weylDenominatorToLaurent b) := by
    rw [map_mul, weightAlgebraToLaurent_mul b (hinv hL) (hinv hΔ),
      weightAlgebraToLaurent_invertWeightAlgebra, weightAlgebraToLaurent_invertWeightAlgebra,
      ← irreducibleFormalCharacterToLaurent_def, ← weylDenominatorToLaurent_def]
  rw [hstep1, weightAlgebraToLaurent_mul b hM hΔ, ← formalCharacterToLaurent_def,
    ← weylDenominatorToLaurent_def, hstep2]
  congr 2
  rw [mul_assoc, mul_left_comm (weylDenominatorToLaurent b)]

/-- **Transported Laurent polynomial Weyl-group constant-term multiplicity formula for tensor
powers**: `|W| * a_{lam, n} = ct[P^n * (invert(ch L(lam)) * (Δ₀ * invert Δ₀))]`. -/
theorem card_weylGroup_mul_isotypicMultiplicity_tensorPower_eq_constantTerm
    (b : (IsKilling.rootSystem H).Base)
    {V : Type w} [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    [FiniteDimensional K V] (n : ℕ) {lam : Dual K H} (hlam : IsDominantIntegral b lam) :
    ((Nat.card (IsKilling.rootSystem H).weylGroup : ℤ) *
        LieModule.isotypicMultiplicity K L (LieModule.TensorPower K L V n)
          (irreducibleQuotient b lam)) =
      (formalCharacterToLaurent b V ^ n *
        (invertWeightAlgebra (irreducibleFormalCharacterToLaurent b ⟨lam, hlam⟩) *
          (weylDenominatorToLaurent b *
            invertWeightAlgebra (weylDenominatorToLaurent b)))).coeff 0 := by
  rw [card_weylGroup_mul_isotypicMultiplicity_eq_laurent_constantTerm b hlam,
    formalCharacterToLaurent_tensorPower]

end ConstantTermFormulas

/-! ### 6. Concrete `sl₂` witness -/

namespace Sl2Std

open TauCeti.Sl2Std

section Sl2Coordinates

private theorem weylGroup_card_eq_two_of_support_eq_singleton
    {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [Finite ι] [CharZero R] [IsDomain R]
    [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) (i₀ : ι) (hb : b.support = {i₀}) :
    Nat.card P.weylGroup = 2 := by
  classical
  let s : P.weylGroup := RootPairing.weylGroup.ofIdx P i₀
  have hs_ne : s ≠ 1 := RootPairing.weylGroup.ofIdx_ne_one P i₀
  have hs_sq : s * s = 1 := RootPairing.weylGroup.ofIdx_mul_self P i₀
  have hmem : ∀ w : P.weylGroup, w = 1 ∨ w = s := by
    intro w
    obtain ⟨l, rfl⟩ := exists_wordProd_eq P b w
    induction l with
    | nil => left; simp
    | cons i l ih =>
      have h : (i : ι) ∈ ({i₀} : Finset ι) := hb ▸ i.2
      have hi : (i : ι) = i₀ := Finset.mem_singleton.mp h
      rw [wordProd_cons, hi]
      rcases ih with h | h
      · right; rw [h, mul_one]
      · left; rw [h, hs_sq]
  let e : P.weylGroup ≃ Bool :=
    { toFun := fun w ↦ if w = 1 then false else true
      invFun := fun b ↦ if b then s else 1
      left_inv := fun w ↦ by rcases hmem w with rfl | rfl <;> simp [hs_ne]
      right_inv := fun b ↦ by cases b <;> simp [hs_ne] }
  exact (Nat.card_congr e).trans (by simp)

private noncomputable def constMonomial (α : Type*) (m : ℤ) : AddMonoidAlgebra ℤ (α → ℤ) :=
  AddMonoidAlgebra.single (fun _ ↦ m) 1

private theorem constMonomial_zero (α : Type*) : constMonomial α 0 = 1 := by
  unfold constMonomial; rw [AddMonoidAlgebra.one_def]; rfl

private theorem constMonomial_mul (α : Type*) (a b : ℤ) :
    constMonomial α a * constMonomial α b = constMonomial α (a + b) := by
  unfold constMonomial; rw [AddMonoidAlgebra.single_mul_single, one_mul]; rfl

private theorem invertWeightAlgebra_constMonomial (α : Type*) (a : ℤ) :
    invertWeightAlgebra (constMonomial α a) = constMonomial α (-a) := by
  unfold constMonomial; rw [invertWeightAlgebra_single]; rfl

private theorem coeff_constMonomial_zero (α : Type*) [Nonempty α] (m : ℤ) :
    (constMonomial α m).coeff 0 = if m = 0 then 1 else 0 := by
  classical
  unfold constMonomial
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  obtain ⟨a₀⟩ := ‹Nonempty α›
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (congrFun h1 a₀) h2
  · exact absurd (funext fun _ ↦ h2) h1
  · rfl

private theorem constTerm_slTwo_tensorSquare (α : Type*) [Nonempty α] (p : ℕ) :
    ((constMonomial α 1 + constMonomial α (-1)) ^ 2 *
      (constMonomial α (-(p : ℤ)) * (1 - constMonomial α (-2)))).coeff 0 =
      (if p = 2 then 1 else 0) + (if p = 0 then (1 : ℤ) else 0) := by
  have hP2 : (constMonomial α 1 + constMonomial α (-1)) ^ 2 =
      constMonomial α 2 + (1 + 1) + constMonomial α (-2) := by
    rw [sq, add_mul, mul_add, mul_add]
    simp only [constMonomial_mul]
    rw [show (1 : ℤ) + 1 = 2 by omega, show (1 : ℤ) + -1 = 0 by omega,
      show (-1 : ℤ) + 1 = 0 by omega, show (-1 : ℤ) + -1 = -2 by omega,
      constMonomial_zero]
    abel
  rw [hP2, mul_sub, mul_one, mul_sub, add_mul, add_mul, add_mul, add_mul,
    add_mul, add_mul, one_mul, one_mul]
  simp only [constMonomial_mul, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add,
    Finsupp.sub_apply, Finsupp.add_apply, coeff_constMonomial_zero]
  simp only [show (2 + -(p : ℤ) = 0) ↔ p = 2 by omega, show (-(p : ℤ) = 0) ↔ p = 0 by omega,
    show ¬ (-2 + -(p : ℤ) = 0) by omega, show (2 + (-(p : ℤ) + -2) = 0) ↔ p = 0 by omega,
    show ¬ (-(p : ℤ) + -2 = 0) by omega, show ¬ (-2 + (-(p : ℤ) + -2) = 0) by omega, ↓reduceIte]
  omega

private theorem constTerm_slTwo_weylGroup_two (α : Type*) [Nonempty α] :
    ((constMonomial α 1 + constMonomial α (-1)) ^ 2 *
      (invertWeightAlgebra (constMonomial α 2 + 1 + constMonomial α (-2)) *
        ((1 - constMonomial α (-2)) * invertWeightAlgebra (1 - constMonomial α (-2))))).coeff 0 =
      2 := by
  simp only [map_sub, map_add, map_one, invertWeightAlgebra_constMonomial, neg_neg, sq,
    add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, constMonomial_mul]
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
    Finsupp.sub_apply, coeff_constMonomial_zero]
  norm_num

variable {K : Type*} [Field K] [CharZero K]

/-- In `sl₂`, the support of `slTwoPositiveBase K` has cardinality `1`. -/
theorem slTwo_support_card : Fintype.card (slTwoPositiveBase K).support = 1 := by
  rw [slTwoPositiveBase_support, Fintype.card_coe, Finset.card_singleton]

private instance instNonemptyFinSlTwoSupport :
    Nonempty (Fin (Fintype.card (slTwoPositiveBase K).support)) :=
  Fin.pos_iff_nonempty.mp (by rw [slTwo_support_card]; exact Nat.zero_lt_one)

/-- In `sl₂`, the Weyl group has order `2`. -/
theorem slTwo_weylGroup_card :
    Nat.card (IsKilling.rootSystem (slTwoDiagonalCartan K)).weylGroup = 2 :=
  weylGroup_card_eq_two_of_support_eq_singleton
    (IsKilling.rootSystem (slTwoDiagonalCartan K)) (slTwoPositiveBase K) (slTwoRootIndex K)
    slTwoPositiveBase_support

/-- Every integer multiple `slTwoWeight (m : K)` lies in
`integralWeightLattice (slTwoDiagonalCartan K)`. -/
theorem slTwoWeight_mem_integralWeightLattice (m : ℤ) :
    slTwoWeight (m : K) ∈ integralWeightLattice (slTwoDiagonalCartan K) := by
  rw [mem_integralWeightLattice_iff]
  refine isIntegralWeight_of_forall_exists_int_apply_coroot fun α ↦ ?_
  by_cases hα : α.IsNonZero
  · rcases eq_slTwoRoot_or_eq_neg_slTwoRoot hα with rfl | rfl
    · exact ⟨m, by rw [coroot_slTwoRoot, slTwoWeight_slTwoCartanGenerator]⟩
    · refine ⟨-m, ?_⟩
      rw [IsKilling.coroot_neg, map_neg, coroot_slTwoRoot,
        slTwoWeight_slTwoCartanGenerator, Int.cast_neg]
  · exact ⟨0, by rw [IsKilling.coroot_eq_zero_iff.mpr (not_not.mp hα)]; simp⟩

/-- For `n : ℕ`, `slTwoWeight (n : K)` is dominant integral for `slTwoPositiveBase K`. -/
theorem isDominantIntegral_slTwoWeight_natCast (n : ℕ) :
    IsDominantIntegral (slTwoPositiveBase K) (slTwoWeight (n : K)) := by
  rw [isDominantIntegral_iff]
  intro i hi; rw [slTwoPositiveBase_support, Finset.mem_singleton] at hi; subst hi
  exact ⟨n, by rw [IsKilling.rootSystem_coroot_apply, coe_slTwoRootIndex, coroot_slTwoRoot,
    slTwoWeight_slTwoCartanGenerator]⟩

/-- In `sl₂`, `integralWeightLatticeEquiv` sends `slTwoWeight (m : K)` to `fun _ ↦ m`. -/
theorem integralWeightLatticeEquiv_slTwoWeight (m : ℤ) :
    integralWeightLatticeEquiv (slTwoPositiveBase K)
        ⟨slTwoWeight (m : K), slTwoWeight_mem_integralWeightLattice m⟩ = fun _ ↦ m := by
  ext k; rw [integralWeightLatticeEquiv_apply]
  have hi : ((Fintype.equivFin (slTwoPositiveBase K).support).symm k :
      (slTwoDiagonalCartan K).root) = slTwoRootIndex K := by
    have hp := ((Fintype.equivFin (slTwoPositiveBase K).support).symm k).2
    simpa [slTwoPositiveBase_support] using hp
  refine coweightPairing_eq_of_apply_coroot_eq_intCast ?_
  rw [IsKilling.rootSystem_coroot_apply, hi, coe_slTwoRootIndex, coroot_slTwoRoot,
    slTwoWeight_slTwoCartanGenerator]

variable (K) in
/-- Single Laurent monomial for `sl₂` at integer weight `m : ℤ`. -/
@[expose] noncomputable def slTwoMonomial (m : ℤ) :
    AddMonoidAlgebra ℤ (Fin (Fintype.card (slTwoPositiveBase K).support) → ℤ) :=
  AddMonoidAlgebra.single (fun _ ↦ m) 1

private theorem slTwoMonomial_eq_constMonomial (m : ℤ) :
    slTwoMonomial K m = constMonomial (Fin (Fintype.card (slTwoPositiveBase K).support)) m := rfl

private theorem singleWeightToLaurent_slTwoWeight (m : ℤ) :
    singleWeightToLaurent (slTwoPositiveBase K) (slTwoWeight (m : K))
        (mem_integralWeightLattice_iff.mp (slTwoWeight_mem_integralWeightLattice m)) =
      slTwoMonomial K m := by
  unfold singleWeightToLaurent slTwoMonomial
  exact congrArg (fun v ↦ AddMonoidAlgebra.single v (1 : ℤ))
    (integralWeightLatticeEquiv_slTwoWeight m)

private theorem weightAlgebraToLaurent_single_slTwoWeight (m : ℤ) :
    weightAlgebraToLaurent (slTwoPositiveBase K)
        (AddMonoidAlgebra.single (slTwoWeight (m : K)) 1) =
      slTwoMonomial K m := by
  rw [weightAlgebraToLaurent_single_one _
      (mem_integralWeightLattice_iff.mp (slTwoWeight_mem_integralWeightLattice m)),
    singleWeightToLaurent_slTwoWeight]

theorem weylDenominatorToLaurent_slTwoPositiveBase :
    weylDenominatorToLaurent (slTwoPositiveBase K) = 1 - slTwoMonomial K (-2) := by
  have hwd := weylDenominator_slTwoPositiveBase (K := K)
  rw [show (-2 : K) = ((-2 : ℤ) : K) by norm_num] at hwd
  exact (weylDenominatorToLaurent_def _).trans ((congrArg (weightAlgebraToLaurent _) hwd).trans
    (((weightAlgebraToLaurent _).map_sub _ _).trans (congrArg₂ (· - ·)
      (weightAlgebraToLaurent_one _) (weightAlgebraToLaurent_single_slTwoWeight (-2)))))

theorem formalCharacterToLaurent_sl2Std_one :
    formalCharacterToLaurent (slTwoPositiveBase K) (Sl2Std K 1) =
      slTwoMonomial K 1 + slTwoMonomial K (-1) := by
  have h := formalCharacter_eq_sum K 1
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
    Nat.cast_add, Nat.cast_zero, Nat.cast_one] at h
  rw [show (1 : K) - 2 * 0 = ((1 : ℤ) : K) by norm_num,
    show (1 : K) - 2 * (0 + 1) = ((-1 : ℤ) : K) by norm_num] at h
  exact (formalCharacterToLaurent_def _ _).trans ((congrArg (weightAlgebraToLaurent _) h).trans
    (((weightAlgebraToLaurent _).map_add _ _).trans (congrArg₂ (· + ·)
      (weightAlgebraToLaurent_single_slTwoWeight 1)
      (weightAlgebraToLaurent_single_slTwoWeight (-1)))))

theorem formalCharacterToLaurent_sl2Std_two :
    formalCharacterToLaurent (slTwoPositiveBase K) (Sl2Std K 2) =
      slTwoMonomial K 2 + 1 + slTwoMonomial K (-2) := by
  have h := formalCharacter_eq_sum K 2
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
    Nat.cast_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h
  rw [show (2 : K) - 2 * 0 = ((2 : ℤ) : K) by norm_num,
    show (2 : K) - 2 * (0 + 1) = ((0 : ℤ) : K) by norm_num,
    show (2 : K) - 2 * (0 + 1 + 1) = ((-2 : ℤ) : K) by norm_num] at h
  have hf := (formalCharacterToLaurent_def _ _).trans ((congrArg (weightAlgebraToLaurent _) h).trans
    (((weightAlgebraToLaurent _).map_add _ _).trans (congrArg₂ (· + ·)
      (weightAlgebraToLaurent_single_slTwoWeight 2)
      (((weightAlgebraToLaurent _).map_add _ _).trans (congrArg₂ (· + ·)
        ((weightAlgebraToLaurent_single_slTwoWeight 0).trans
          ((slTwoMonomial_eq_constMonomial 0).trans (constMonomial_zero _)))
        (weightAlgebraToLaurent_single_slTwoWeight (-2)))))))
  exact hf.trans (add_assoc _ _ _).symm

section AlgClosedWitness

variable [IsAlgClosed K]

private theorem irreducibleFormalCharacterToLaurent_slTwoWeight (n : ℕ) :
    irreducibleFormalCharacterToLaurent (slTwoPositiveBase K)
        ⟨slTwoWeight (n : K), isDominantIntegral_slTwoWeight_natCast n⟩ =
      formalCharacterToLaurent (slTwoPositiveBase K) (Sl2Std K n) := by
  obtain ⟨e⟩ := nonempty_lieModuleEquiv_irreducibleQuotient (K := K) (n := n)
  have _ := finiteDimensional_irreducibleQuotient_slTwoWeight (K := K) n
  have h1 := congrArg (weightAlgebraToLaurent (slTwoPositiveBase K))
    (formalCharacter_congr (e.restrictLie (slTwoDiagonalCartan K)))
  exact (irreducibleFormalCharacterToLaurent_eq_formalCharacterToLaurent _ _).trans
    ((formalCharacterToLaurent_def _ _).trans
      (h1.symm.trans (formalCharacterToLaurent_def _ _).symm))

/-- **Concrete `sl₂` tensor-square constant-term multiplicity witness**: for `V = Sl2Std K 1` over
any characteristic-zero algebraically closed field `K`, the constant-term formulas compute
`m(L(0)) = 1`, `m(L(2)) = 1`, and `m(L(1)) = 0` in `V ⊗ V`. -/
theorem slTwo_isotypicMultiplicity_tensorPower_two :
    LieModule.isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K)
        (LieModule.TensorPower K (SpecialLinear.sl (Fin 2) K) (Sl2Std K 1) 2)
        (irreducibleQuotient (slTwoPositiveBase K) (slTwoWeight (0 : K))) = 1 ∧
      LieModule.isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K)
          (LieModule.TensorPower K (SpecialLinear.sl (Fin 2) K) (Sl2Std K 1) 2)
          (irreducibleQuotient (slTwoPositiveBase K) (slTwoWeight (2 : K))) = 1 ∧
      LieModule.isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K)
          (LieModule.TensorPower K (SpecialLinear.sl (Fin 2) K) (Sl2Std K 1) 2)
          (irreducibleQuotient (slTwoPositiveBase K) (slTwoWeight (1 : K))) = 0 := by
  have hmult (p : ℕ) (r : K) (hr : (p : K) = r) :
      (LieModule.isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K)
        (LieModule.TensorPower K (SpecialLinear.sl (Fin 2) K) (Sl2Std K 1) 2)
        (irreducibleQuotient (slTwoPositiveBase K) (slTwoWeight r)) : ℤ) =
      (if p = 2 then 1 else 0) + (if p = 0 then (1 : ℤ) else 0) := by
    rw [← hr]
    have heq := isotypicMultiplicity_eq_constantTerm (slTwoPositiveBase K) 2
      (V := Sl2Std K 1) (isDominantIntegral_slTwoWeight_natCast p)
    have hsw : singleWeightToLaurent (slTwoPositiveBase K) (-slTwoWeight (p : K))
        (isDominantIntegral_slTwoWeight_natCast p).isIntegralWeight.neg =
        constMonomial (Fin (Fintype.card (slTwoPositiveBase K).support)) (-(p : ℤ)) := by
      have h' := singleWeightToLaurent_slTwoWeight (K := K) (-(p : ℤ))
      rw [← slTwoMonomial_eq_constMonomial]
      convert h' using 2
      exact dual_ext_slTwoCartanGenerator <| by simp
    have hprod := congrArg (fun x ↦ (x.coeff 0 : ℤ)) <| congrArg₂ (· * ·)
      (congrArg (· ^ 2) (formalCharacterToLaurent_sl2Std_one (K := K)))
      (congrArg₂ (· * ·) hsw (weylDenominatorToLaurent_slTwoPositiveBase (K := K)))
    exact heq.trans (hprod.trans
      (constTerm_slTwo_tensorSquare (Fin (Fintype.card (slTwoPositiveBase K).support)) p))
  have h0 := hmult 0 0 Nat.cast_zero
  have h2 := hmult 2 2 Nat.cast_ofNat
  have h1 := hmult 1 1 Nat.cast_one
  norm_num at h0 h2 h1
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h2, by exact_mod_cast h1⟩

/-- Verifies the Weyl-group constant-term identity on `sl₂` (`|W| = 2`, `|W| * m(L(2)) = 2`)
by direct Laurent polynomial computation over any characteristic-zero algebraically closed
field `K`. -/
theorem slTwo_card_weylGroup_mul_tensorPower_two_two :
    (Nat.card (IsKilling.rootSystem (slTwoDiagonalCartan K)).weylGroup : ℤ) *
        LieModule.isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K)
          (LieModule.TensorPower K (SpecialLinear.sl (Fin 2) K) (Sl2Std K 1) 2)
          (irreducibleQuotient (slTwoPositiveBase K) (slTwoWeight (2 : K))) = 2 ∧
      (formalCharacterToLaurent (slTwoPositiveBase K) (Sl2Std K 1) ^ 2 *
        (invertWeightAlgebra (irreducibleFormalCharacterToLaurent (slTwoPositiveBase K)
          ⟨slTwoWeight (2 : K), isDominantIntegral_slTwoWeight_natCast 2⟩) *
          (weylDenominatorToLaurent (slTwoPositiveBase K) *
            invertWeightAlgebra (weylDenominatorToLaurent (slTwoPositiveBase K))))).coeff 0 =
        2 := by
  have hmul : (Nat.card (IsKilling.rootSystem (slTwoDiagonalCartan K)).weylGroup : ℤ) *
      LieModule.isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K)
        (LieModule.TensorPower K (SpecialLinear.sl (Fin 2) K) (Sl2Std K 1) 2)
        (irreducibleQuotient (slTwoPositiveBase K) (slTwoWeight (2 : K))) = 2 := by
    rw [slTwo_weylGroup_card, slTwo_isotypicMultiplicity_tensorPower_two.2.1]; norm_num
  have hΔ := weylDenominatorToLaurent_slTwoPositiveBase (K := K)
  have hL2 := (irreducibleFormalCharacterToLaurent_slTwoWeight (K := K) 2).trans
    (formalCharacterToLaurent_sl2Std_two (K := K))
  have hct := congrArg (fun x ↦ (x.coeff 0 : ℤ)) <| congrArg₂ (· * ·)
    (congrArg (· ^ 2) (formalCharacterToLaurent_sl2Std_one (K := K)))
    (congrArg₂ (· * ·) (congrArg invertWeightAlgebra hL2)
      (congrArg₂ (· * ·) hΔ (congrArg invertWeightAlgebra hΔ)))
  exact ⟨hmul, hct.trans
    (constTerm_slTwo_weylGroup_two (Fin (Fintype.card (slTwoPositiveBase K).support)))⟩

end AlgClosedWitness

/-- **Concrete `AlgebraicClosure ℚ` witness**: instantiates
`SpecialLinear.sl (Fin 2) (AlgebraicClosure ℚ)` with `slTwoDiagonalCartan`,
`slTwoPositiveBase`, and `V = Sl2Std (AlgebraicClosure ℚ) 1`, proving the tensor-square
multiplicities `m(L(0)) = 1`, `m(L(2)) = 1`, and `m(L(1)) = 0`. -/
theorem algebraicClosureRat_slTwo_tensorPower_two_witness :
    let K := AlgebraicClosure ℚ; let L := SpecialLinear.sl (Fin 2) K
    LieModule.isotypicMultiplicity K L (LieModule.TensorPower K L (Sl2Std K 1) 2)
        (irreducibleQuotient (slTwoPositiveBase K) (slTwoWeight (0 : K))) = 1 ∧
      LieModule.isotypicMultiplicity K L (LieModule.TensorPower K L (Sl2Std K 1) 2)
          (irreducibleQuotient (slTwoPositiveBase K) (slTwoWeight (2 : K))) = 1 ∧
      LieModule.isotypicMultiplicity K L (LieModule.TensorPower K L (Sl2Std K 1) 2)
          (irreducibleQuotient (slTwoPositiveBase K) (slTwoWeight (1 : K))) = 0 :=
  slTwo_isotypicMultiplicity_tensorPower_two

end Sl2Coordinates

end Sl2Std

end LieAlgebra
