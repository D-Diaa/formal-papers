module

public import PaperLib.RepresentationTheory.NilpotentOrbit.BalaCarter
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import TauCeti.Algebra.Lie.UniversalEnveloping.Casimir
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis
public import TauCeti.Algebra.Lie.Sl2.Killing

import Mathlib.Order.Sum.Order
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.Lie.Sl2.Center
import TauCeti.Algebra.Lie.Sl2.EigenspaceMap
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Finite W-Algebras, Generalized Gelfand--Graev Modules, and Kazhdan Symplectic Forms

Algebraic construction and foundational structure theory of finite W-algebras attached to
nilpotent elements and `sl₂`-triples in finite-dimensional semisimple Lie algebras over
characteristic-zero fields, developed under standard Lean axioms:

1. **General Whittaker ideals, modules, and Skryabin action**: shifted embeddings, Whittaker
   left ideals, Whittaker modules `Q_χ`, invariants `Wh_χ(M)`, algebras `W(L, 𝔪, χ)`,
   functoriality, central maps, and `W(L, ⊥, χ) ≃ₐ[R] U(L)`.
2. **PBW basis theorem and non-triviality**: character lifts `ε_χ`, PBW projections with kernel
   `I_χ`, `Q_χ ≃ₗ K^{(ι_C →₀ ℕ)}`, and basis-free non-triviality of `Q_χ` and `W(L, 𝔪, χ)`.
3. **Kazhdan symplectic form and Lagrangian subalgebras**: nondegenerate alternating form
   `(x, y) ↦ κ(e, [x, y])` on `𝔤(-1)`, Lagrangian existence, and `χ_e([𝔪_𝔩, 𝔪_𝔩]) = 0`.
4. **Finite W-algebras of `sl₂`-triples**: specialization to `(𝔪_𝔩, χ_e)` and non-triviality.
5. **Concrete witness on `𝔰𝔩₂(ℚ)`**: `κ(e, f) = 4`, `dim 𝔪 = 1`, non-triviality of `Q_χ` and
   `W(𝔰𝔩₂(ℚ), e)`, and non-scalar image of the quadratic Casimir element.

## Main declarations

* `LieAlgebra.whittakerCharacter`, `LieAlgebra.whittakerShiftMap`,
  `LieAlgebra.whittakerLeftIdeal`, `LieAlgebra.WhittakerModule`, `LieAlgebra.whittakerGenerator`,
  `LieAlgebra.whittakerInvariants`, `LieAlgebra.whittakerHomEquivInvariants`,
  `LieAlgebra.WhittakerAlgebra`, `LieAlgebra.whittakerAlgebraEquivInvariants`,
  `LieAlgebra.whittakerInvariantsAction`, `LieAlgebra.whittakerInvariantsModule`,
  `LieAlgebra.whittakerInvariantsMap`, `LieAlgebra.centerToWhittakerAlgebra`,
  `LieAlgebra.whittakerAlgebraBotEquiv`
* `LieAlgebra.whittakerCharacterLift`, `LieAlgebra.whittakerPBWMap`,
  `LieAlgebra.ker_whittakerPBWMap_eq_whittakerLeftIdeal`, `LieAlgebra.whittakerModulePBWEquiv`,
  `LieAlgebra.one_notMem_whittakerLeftIdeal`, `LieAlgebra.nontrivial_whittakerModule`,
  `LieAlgebra.nontrivial_whittakerAlgebra`
* `IsSl2Triple.dynkinMinusOneSymplecticForm`,
  `IsSl2Triple.nondegenerate_dynkinMinusOneSymplecticForm`,
  `IsSl2Triple.IsIsotropicDynkinMinusOne`, `IsSl2Triple.IsLagrangianDynkinMinusOne`,
  `IsSl2Triple.exists_lagrangian_dynkinPiece_neg_one`, `IsSl2Triple.dynkinTwoSubNil`,
  `IsSl2Triple.whittakerSubalgebra`, `IsSl2Triple.whittakerCharacter_lie_eq_zero`
* `IsSl2Triple.GelfandGraevModule`, `IsSl2Triple.FiniteWAlgebra`,
  `IsSl2Triple.finiteWAlgebraEquivWhittakerInvariants`, `IsSl2Triple.centerToFiniteWAlgebra`,
  `IsSl2Triple.finiteWAlgebraAction`, `IsSl2Triple.one_notMem_whittakerLeftIdeal`,
  `IsSl2Triple.nontrivial_gelfandGraevModule`, `IsSl2Triple.nontrivial_finiteWAlgebra`
* `IsSl2Triple.killingForm_slFinTwoSingle_e_f`, `IsSl2Triple.isLagrangian_slFinTwoSingle_bot`,
  `IsSl2Triple.whittakerSubalgebra_slFinTwoSingle_bot`,
  `IsSl2Triple.finrank_whittakerSubalgebra_slFinTwoSingle_bot`,
  `IsSl2Triple.nontrivial_gelfandGraevModule_slFinTwoSingle`,
  `IsSl2Triple.nontrivial_finiteWAlgebra_slFinTwoSingle`,
  `IsSl2Triple.casimir_nonScalar_finiteWAlgebra_slFinTwoSingle`

## References
* A. Premet, *Special transverse slices and their enveloping algebras*, Adv. Math. **170**
  (2002), 1--55.
* W. L. Gan and V. Ginzburg, *Quantization of Slodowy slices*, Int. Math. Res. Not. **2002**
  (2002), 243--255.
* S. Skryabin, *A category equivalence*, Appendix to Premet (2002), Adv. Math. **170** (2002),
  49--55.
-/

public section

open LieAlgebra LieModule Module
open scoped DirectSum

/-! ### 1. General Whittaker Left Ideals, Modules, Algebras, and Skryabin Action -/

namespace LieAlgebra
section GeneralWhittaker

variable (R : Type*) (L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The Killing-form character `x ↦ κ(e, x)` attached to an element `e` of a Lie algebra `L`. -/
noncomputable def whittakerCharacter (e : L) : L →ₗ[R] R := killingForm R L e

/-- Definitional expansion of `LieAlgebra.whittakerCharacter`. -/
theorem whittakerCharacter_def (e : L) :
    whittakerCharacter R L e = killingForm R L e := by rw [whittakerCharacter]

/-- Pointwise evaluation of `LieAlgebra.whittakerCharacter`. -/
@[simp, grind =] theorem whittakerCharacter_apply (e x : L) :
    whittakerCharacter R L e x = killingForm R L e x := by rw [whittakerCharacter_def]

variable (𝔪 : LieSubalgebra R L) (χ : L →ₗ[R] R)

/-- The shifted embedding `x ↦ ι(x) - χ(x)·1` from a Lie subalgebra `𝔪 ≤ L` into `U(L)`. -/
def whittakerShiftMap : 𝔪 →ₗ[R] UniversalEnvelopingAlgebra R L where
  toFun x :=
    UniversalEnvelopingAlgebra.ι R (x : L) -
      algebraMap R (UniversalEnvelopingAlgebra R L) (χ x)
  map_add' x y := by
    change UniversalEnvelopingAlgebra.ι R ((x : L) + (y : L)) -
        algebraMap R (UniversalEnvelopingAlgebra R L) (χ ((x : L) + (y : L))) = _
    simp only [map_add]; abel
  map_smul' r x := by
    simp only [SetLike.val_smul, map_smul, RingHom.id_apply, Algebra.smul_def,
      Algebra.algebraMap_self, map_mul, mul_sub]

/-- Pointwise evaluation of `LieAlgebra.whittakerShiftMap`. -/
@[simp, grind =] theorem whittakerShiftMap_apply (x : 𝔪) :
    whittakerShiftMap R L 𝔪 χ x =
      UniversalEnvelopingAlgebra.ι R (x : L) -
        algebraMap R (UniversalEnvelopingAlgebra R L) (χ x) := by rw [whittakerShiftMap]; rfl

/-- The Whittaker left ideal `I_χ = U(L) · {ι(x) - χ(x) | x ∈ 𝔪}` in `U(L)`. -/
def whittakerLeftIdeal :
    Submodule (UniversalEnvelopingAlgebra R L) (UniversalEnvelopingAlgebra R L) :=
  Submodule.span (UniversalEnvelopingAlgebra R L) (Set.range (whittakerShiftMap R L 𝔪 χ))

/-- Definitional expansion of `LieAlgebra.whittakerLeftIdeal`. -/
theorem whittakerLeftIdeal_def : whittakerLeftIdeal R L 𝔪 χ =
    Submodule.span (UniversalEnvelopingAlgebra R L)
      (Set.range (whittakerShiftMap R L 𝔪 χ)) := by rw [whittakerLeftIdeal]

/-- Every shifted generator `σ_χ(x)` belongs to the Whittaker left ideal `I_χ`. -/
theorem whittakerShiftMap_mem_whittakerLeftIdeal (x : 𝔪) :
    whittakerShiftMap R L 𝔪 χ x ∈ whittakerLeftIdeal R L 𝔪 χ :=
  Submodule.subset_span ⟨x, rfl⟩

/-- Any left `U(L)`-multiple of `σ_χ(x)` belongs to the Whittaker left ideal `I_χ`. -/
theorem mul_whittakerShiftMap_mem_whittakerLeftIdeal
    (u : UniversalEnvelopingAlgebra R L) (x : 𝔪) :
    u * whittakerShiftMap R L 𝔪 χ x ∈ whittakerLeftIdeal R L 𝔪 χ :=
  Submodule.smul_mem _ u (whittakerShiftMap_mem_whittakerLeftIdeal R L 𝔪 χ x)

/-- When `𝔪 = ⊥`, the Whittaker left ideal `I_χ` vanishes. -/
@[simp] theorem whittakerLeftIdeal_bot : whittakerLeftIdeal R L ⊥ χ = ⊥ := by
  rw [whittakerLeftIdeal_def, Submodule.span_eq_bot]
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  rw [← LieSubalgebra.mem_toSubmodule, LieSubalgebra.bot_toSubmodule, Submodule.mem_bot] at hx
  subst hx; simp

/-- The generalized Whittaker (Gelfand--Graev) left `U(L)`-module `Q_χ = U(L) ⧸ I_χ`. -/
abbrev WhittakerModule : Type _ :=
  UniversalEnvelopingAlgebra R L ⧸ whittakerLeftIdeal R L 𝔪 χ

/-- The canonical cyclic generator `[1] ∈ Q_χ = U(L) ⧸ I_χ`. -/
def whittakerGenerator : WhittakerModule R L 𝔪 χ := Submodule.Quotient.mk 1

/-- Definitional expansion of `LieAlgebra.whittakerGenerator`. -/
theorem whittakerGenerator_def :
    whittakerGenerator R L 𝔪 χ = Submodule.Quotient.mk 1 := by rw [whittakerGenerator]

/-- Acting on `[1]` by `u ∈ U(L)` yields `[u] ∈ Q_χ`. -/
@[simp, grind =] theorem smul_whittakerGenerator_eq_mk (u : UniversalEnvelopingAlgebra R L) :
    u • whittakerGenerator R L 𝔪 χ = Submodule.Quotient.mk u := by
  rw [whittakerGenerator_def, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

/-- Every shifted element `σ_χ(x)` annihilates the cyclic generator `[1] ∈ Q_χ`. -/
theorem whittakerShiftMap_smul_whittakerGenerator (x : 𝔪) :
    whittakerShiftMap R L 𝔪 χ x • whittakerGenerator R L 𝔪 χ = 0 := by
  rw [smul_whittakerGenerator_eq_mk, Submodule.Quotient.mk_eq_zero]
  exact whittakerShiftMap_mem_whittakerLeftIdeal R L 𝔪 χ x

/-- Extensionality for `U(L)`-module maps out of `Q_χ`: agreement at `[1]` suffices. -/
theorem whittakerHom_ext {M : Type*} [AddCommGroup M]
    [Module (UniversalEnvelopingAlgebra R L) M]
    {f g : WhittakerModule R L 𝔪 χ →ₗ[UniversalEnvelopingAlgebra R L] M}
    (h : f (whittakerGenerator R L 𝔪 χ) = g (whittakerGenerator R L 𝔪 χ)) : f = g := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← smul_whittakerGenerator_eq_mk, map_smul, map_smul, h]

section Invariants

variable (M : Type*) [AddCommGroup M] [Module (UniversalEnvelopingAlgebra R L) M]
  [Module R M] [IsScalarTower R (UniversalEnvelopingAlgebra R L) M]

/-- The `R`-submodule `Wh_χ(M) = {v ∈ M | ∀ x ∈ 𝔪, (ι(x) - χ(x)) • v = 0}` of Whittaker
invariants in a `U(L)`-module `M`. -/
def whittakerInvariants : Submodule R M where
  carrier := {v : M | ∀ x : 𝔪, whittakerShiftMap R L 𝔪 χ x • v = 0}
  zero_mem' x := smul_zero _
  add_mem' {v w} hv hw x := by rw [smul_add, hv x, hw x, add_zero]
  smul_mem' r {v} hv x := by
    rw [← algebraMap_smul (UniversalEnvelopingAlgebra R L) r v, smul_smul, ← Algebra.commutes,
      mul_smul, hv x, smul_zero]

/-- Membership characterization for `LieAlgebra.whittakerInvariants`. -/
@[simp, grind =] theorem mem_whittakerInvariants_iff {v : M} :
    v ∈ whittakerInvariants R L 𝔪 χ M ↔
      ∀ x : 𝔪, whittakerShiftMap R L 𝔪 χ x • v = 0 := by rw [whittakerInvariants]; rfl

/-- Every element of `I_χ` annihilates every Whittaker invariant in `Wh_χ(M)`. -/
theorem smul_eq_zero_of_mem_whittakerLeftIdeal {u : UniversalEnvelopingAlgebra R L}
    (hu : u ∈ whittakerLeftIdeal R L 𝔪 χ) {v : M} (hv : v ∈ whittakerInvariants R L 𝔪 χ M) :
    u • v = 0 := by
  rw [whittakerLeftIdeal_def] at hu
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨x, rfl⟩; exact (mem_whittakerInvariants_iff R L 𝔪 χ M).mp hv x
  · exact zero_smul _ _
  · intro a b _ _ ha hb; rw [add_smul, ha, hb, add_zero]
  · intro a b _ hb; rw [smul_eq_mul, mul_smul, hb, smul_zero]

/-- The canonical adjunction `Hom_{U(L)}(Q_χ, M) ≃ₗ[R] Wh_χ(M)` evaluating a `U(L)`-module
homomorphism at the cyclic generator `[1]`. -/
def whittakerHomEquivInvariants :
    (WhittakerModule R L 𝔪 χ →ₗ[UniversalEnvelopingAlgebra R L] M) ≃ₗ[R]
      whittakerInvariants R L 𝔪 χ M where
  toFun φ := ⟨φ (whittakerGenerator R L 𝔪 χ), (mem_whittakerInvariants_iff R L 𝔪 χ M).mpr
    fun x ↦ by rw [← map_smul, whittakerShiftMap_smul_whittakerGenerator, map_zero]⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)
  invFun v := Submodule.liftQ (whittakerLeftIdeal R L 𝔪 χ)
    (LinearMap.toSpanSingleton (UniversalEnvelopingAlgebra R L) M v.1)
    (fun u hu ↦ LinearMap.mem_ker.mpr (by
      simpa using smul_eq_zero_of_mem_whittakerLeftIdeal R L 𝔪 χ M hu v.2))
  left_inv φ := whittakerHom_ext R L 𝔪 χ (by
    change Submodule.liftQ _ _ _ (Submodule.Quotient.mk 1) = φ (whittakerGenerator R L 𝔪 χ)
    rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul])
  right_inv v := Subtype.ext (by
    change Submodule.liftQ _ _ _ (Submodule.Quotient.mk 1) = v.1
    rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul])

/-- Forward evaluation of `LieAlgebra.whittakerHomEquivInvariants` at `[1]`. -/
@[simp, grind =] theorem whittakerHomEquivInvariants_apply
    (φ : WhittakerModule R L 𝔪 χ →ₗ[UniversalEnvelopingAlgebra R L] M) :
    (whittakerHomEquivInvariants R L 𝔪 χ M φ : M) =
      φ (whittakerGenerator R L 𝔪 χ) := by rw [whittakerHomEquivInvariants]; rfl

/-- Inverse evaluation of `LieAlgebra.whittakerHomEquivInvariants` on `[u]`. -/
@[simp, grind =] theorem whittakerHomEquivInvariants_symm_apply_mk
    (v : whittakerInvariants R L 𝔪 χ M) (u : UniversalEnvelopingAlgebra R L) :
    (whittakerHomEquivInvariants R L 𝔪 χ M).symm v (Submodule.Quotient.mk u) = u • (v : M) := by
  rw [whittakerHomEquivInvariants]
  change Submodule.liftQ _ _ _ (Submodule.Quotient.mk u) = _
  rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply]

end Invariants

/-- The Whittaker endomorphism algebra (finite W-algebra) `W(L, 𝔪, χ) = End_{U(L)}(Q_χ)ᵐᵒᵖ`. -/
abbrev WhittakerAlgebra : Type _ :=
  (WhittakerModule R L 𝔪 χ →ₗ[UniversalEnvelopingAlgebra R L] WhittakerModule R L 𝔪 χ)ᵐᵒᵖ

/-- The canonical `R`-linear equivalence `W(L, 𝔪, χ) ≃ₗ[R] Wh_χ(Q_χ)` sending `w ↦ w.unop [1]`. -/
def whittakerAlgebraEquivInvariants :
    WhittakerAlgebra R L 𝔪 χ ≃ₗ[R] whittakerInvariants R L 𝔪 χ (WhittakerModule R L 𝔪 χ) :=
  (MulOpposite.opLinearEquiv R).symm.trans
    (whittakerHomEquivInvariants R L 𝔪 χ (WhittakerModule R L 𝔪 χ))

/-- Forward evaluation of `LieAlgebra.whittakerAlgebraEquivInvariants`. -/
@[simp, grind =] theorem whittakerAlgebraEquivInvariants_apply (w : WhittakerAlgebra R L 𝔪 χ) :
    (whittakerAlgebraEquivInvariants R L 𝔪 χ w : WhittakerModule R L 𝔪 χ) =
      w.unop (whittakerGenerator R L 𝔪 χ) := by rw [whittakerAlgebraEquivInvariants]; simp

/-- `LieAlgebra.whittakerAlgebraEquivInvariants` maps `1` to `[1]`. -/
theorem whittakerAlgebraEquivInvariants_one :
    (whittakerAlgebraEquivInvariants R L 𝔪 χ 1 : WhittakerModule R L 𝔪 χ) =
      whittakerGenerator R L 𝔪 χ := by simp [whittakerAlgebraEquivInvariants_apply]

/-- Compatibility of `whittakerAlgebraEquivInvariants` with multiplication on `[1]`. -/
theorem whittakerAlgebraEquivInvariants_mul_of_eq
    {w₁ w₂ : WhittakerAlgebra R L 𝔪 χ} {u₁ u₂ : UniversalEnvelopingAlgebra R L}
    (h₁ : (whittakerAlgebraEquivInvariants R L 𝔪 χ w₁ : WhittakerModule R L 𝔪 χ) =
      Submodule.Quotient.mk u₁)
    (h₂ : (whittakerAlgebraEquivInvariants R L 𝔪 χ w₂ : WhittakerModule R L 𝔪 χ) =
      Submodule.Quotient.mk u₂) :
    (whittakerAlgebraEquivInvariants R L 𝔪 χ (w₁ * w₂) : WhittakerModule R L 𝔪 χ) =
      Submodule.Quotient.mk (u₁ * u₂) := by
  simp only [whittakerAlgebraEquivInvariants_apply] at h₁ h₂ ⊢
  change w₂.unop (w₁.unop (whittakerGenerator R L 𝔪 χ)) = _
  rw [h₁, ← smul_whittakerGenerator_eq_mk, map_smul, h₂, ← Submodule.Quotient.mk_smul,
    smul_eq_mul]

section SkryabinAction

variable (M : Type*) [AddCommGroup M] [Module (UniversalEnvelopingAlgebra R L) M]
  [Module R M] [IsScalarTower R (UniversalEnvelopingAlgebra R L) M]

/-- The Skryabin left `W(L, 𝔪, χ)`-action on `Wh_χ(M)` as an `R`-algebra homomorphism
`W(L, 𝔪, χ) →ₐ[R] End_R(Wh_χ(M))`. -/
def whittakerInvariantsAction :
    WhittakerAlgebra R L 𝔪 χ →ₐ[R] Module.End R (whittakerInvariants R L 𝔪 χ M) where
  toFun w :=
    { toFun := fun v ↦ whittakerHomEquivInvariants R L 𝔪 χ M
        (((whittakerHomEquivInvariants R L 𝔪 χ M).symm v).comp w.unop)
      map_add' := fun _ _ ↦ Subtype.ext (by simp [LinearMap.comp_apply])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [LinearMap.comp_apply]) }
  map_one' := by
    ext v
    change ((whittakerHomEquivInvariants R L 𝔪 χ M).symm v) (whittakerGenerator R L 𝔪 χ) = v.1
    rw [whittakerGenerator_def, whittakerHomEquivInvariants_symm_apply_mk, one_smul]
  map_mul' w₁ w₂ := by
    ext v
    have hcomp := (whittakerHomEquivInvariants R L 𝔪 χ M).symm_apply_apply
      (((whittakerHomEquivInvariants R L 𝔪 χ M).symm v).comp w₂.unop)
    change ((whittakerHomEquivInvariants R L 𝔪 χ M).symm v)
      (w₂.unop (w₁.unop (whittakerGenerator R L 𝔪 χ))) =
      ((whittakerHomEquivInvariants R L 𝔪 χ M).symm
        (whittakerHomEquivInvariants R L 𝔪 χ M
          (((whittakerHomEquivInvariants R L 𝔪 χ M).symm v).comp w₂.unop)))
        (w₁.unop (whittakerGenerator R L 𝔪 χ))
    rw [hcomp]; rfl
  map_zero' := by ext v; exact map_zero ((whittakerHomEquivInvariants R L 𝔪 χ M).symm v)
  map_add' _ _ := by ext v; exact map_add ((whittakerHomEquivInvariants R L 𝔪 χ M).symm v) _ _
  commutes' r := by
    ext v
    change ((whittakerHomEquivInvariants R L 𝔪 χ M).symm v)
      (r • whittakerGenerator R L 𝔪 χ) = r • v.1
    rw [← algebraMap_smul (UniversalEnvelopingAlgebra R L) r, map_smul, algebraMap_smul,
      whittakerGenerator_def, whittakerHomEquivInvariants_symm_apply_mk, one_smul]

/-- Explicit Skryabin action formula when `w.unop [1] = [u]`. -/
theorem whittakerInvariantsAction_apply_of_eq (w : WhittakerAlgebra R L 𝔪 χ)
    {u : UniversalEnvelopingAlgebra R L}
    (hu : w.unop (whittakerGenerator R L 𝔪 χ) = Submodule.Quotient.mk u)
    (v : whittakerInvariants R L 𝔪 χ M) :
    (whittakerInvariantsAction R L 𝔪 χ M w v : M) = u • (v : M) := by
  rw [whittakerInvariantsAction]
  change ((whittakerHomEquivInvariants R L 𝔪 χ M).symm v)
    (w.unop (whittakerGenerator R L 𝔪 χ)) = _
  rw [hu, whittakerHomEquivInvariants_symm_apply_mk]

/-- The Skryabin left `W(L, 𝔪, χ)`-module structure on `Wh_χ(M)`. -/
@[instance_reducible]
def whittakerInvariantsModule :
    Module (WhittakerAlgebra R L 𝔪 χ) (whittakerInvariants R L 𝔪 χ M) :=
  Module.compHom (whittakerInvariants R L 𝔪 χ M)
    (whittakerInvariantsAction R L 𝔪 χ M).toRingHom

/-- Functorial action of a `U(L)`-linear map `F : M →ₗ[U(L)] N` on Whittaker invariants. -/
def whittakerInvariantsMap {N : Type*} [AddCommGroup N]
    [Module (UniversalEnvelopingAlgebra R L) N] [Module R N]
    [IsScalarTower R (UniversalEnvelopingAlgebra R L) N]
    (F : M →ₗ[UniversalEnvelopingAlgebra R L] N) :
    whittakerInvariants R L 𝔪 χ M →ₗ[R] whittakerInvariants R L 𝔪 χ N where
  toFun v := ⟨F v.1, (mem_whittakerInvariants_iff R L 𝔪 χ N).mpr fun x ↦ by
    rw [← map_smul, (mem_whittakerInvariants_iff R L 𝔪 χ M).mp v.2 x, map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add F _ _)
  map_smul' r v := Subtype.ext (by
    change F (r • v.1) = r • F v.1
    rw [← algebraMap_smul (UniversalEnvelopingAlgebra R L) r v.1, map_smul, algebraMap_smul])

/-- Pointwise evaluation of `LieAlgebra.whittakerInvariantsMap`. -/
@[simp, grind =] theorem whittakerInvariantsMap_apply {N : Type*} [AddCommGroup N]
    [Module (UniversalEnvelopingAlgebra R L) N] [Module R N]
    [IsScalarTower R (UniversalEnvelopingAlgebra R L) N]
    (F : M →ₗ[UniversalEnvelopingAlgebra R L] N) (v : whittakerInvariants R L 𝔪 χ M) :
    (whittakerInvariantsMap R L 𝔪 χ M F v : N) = F (v : M) := by rw [whittakerInvariantsMap]; rfl

/-- `LieAlgebra.whittakerInvariantsMap` preserves the identity map. -/
@[simp] theorem whittakerInvariantsMap_id :
    whittakerInvariantsMap R L 𝔪 χ M LinearMap.id = LinearMap.id := by ext v; simp

/-- `LieAlgebra.whittakerInvariantsMap` preserves composition of `U(L)`-linear maps. -/
theorem whittakerInvariantsMap_comp {N P : Type*} [AddCommGroup N] [AddCommGroup P]
    [Module (UniversalEnvelopingAlgebra R L) N] [Module R N]
    [IsScalarTower R (UniversalEnvelopingAlgebra R L) N]
    [Module (UniversalEnvelopingAlgebra R L) P] [Module R P]
    [IsScalarTower R (UniversalEnvelopingAlgebra R L) P]
    (G : N →ₗ[UniversalEnvelopingAlgebra R L] P)
    (F : M →ₗ[UniversalEnvelopingAlgebra R L] N) :
    whittakerInvariantsMap R L 𝔪 χ M (G.comp F) =
      (whittakerInvariantsMap R L 𝔪 χ N G).comp (whittakerInvariantsMap R L 𝔪 χ M F) := by
  ext v; simp

/-- Functoriality `Wh_χ(F)` is `W(L, 𝔪, χ)`-equivariant for the Skryabin action. -/
theorem whittakerInvariantsMap_action {N : Type*} [AddCommGroup N]
    [Module (UniversalEnvelopingAlgebra R L) N] [Module R N]
    [IsScalarTower R (UniversalEnvelopingAlgebra R L) N]
    (F : M →ₗ[UniversalEnvelopingAlgebra R L] N) (w : WhittakerAlgebra R L 𝔪 χ)
    (v : whittakerInvariants R L 𝔪 χ M) :
    whittakerInvariantsMap R L 𝔪 χ M F (whittakerInvariantsAction R L 𝔪 χ M w v) =
      whittakerInvariantsAction R L 𝔪 χ N w (whittakerInvariantsMap R L 𝔪 χ M F v) := by
  obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ (w.unop (whittakerGenerator R L 𝔪 χ))
  apply Subtype.ext
  rw [whittakerInvariantsMap_apply, whittakerInvariantsAction_apply_of_eq R L 𝔪 χ M w hu.symm,
    whittakerInvariantsAction_apply_of_eq R L 𝔪 χ N w hu.symm, whittakerInvariantsMap_apply,
    map_smul]

end SkryabinAction

/-- The canonical `R`-algebra homomorphism `Z(U(L)) →ₐ[R] W(L, 𝔪, χ)` sending a central
element to left multiplication on `Q_χ`. -/
def centerToWhittakerAlgebra :
    Subalgebra.center R (UniversalEnvelopingAlgebra R L) →ₐ[R] WhittakerAlgebra R L 𝔪 χ where
  toFun z := MulOpposite.op
    { toFun := fun q ↦ z.1 • q
      map_add' := fun _ _ ↦ smul_add _ _ _
      map_smul' := fun u q ↦ by
        simp only [RingHom.id_apply]
        rw [smul_smul, ← Subalgebra.mem_center_iff.mp z.2 u, mul_smul] }
  map_one' := MulOpposite.unop_injective (LinearMap.ext fun q ↦ one_smul _ q)
  map_mul' z₁ z₂ := MulOpposite.unop_injective (LinearMap.ext fun q ↦ by
    change (z₁.1 * z₂.1) • q = z₂.1 • (z₁.1 • q)
    rw [← Subalgebra.mem_center_iff.mp z₁.2 z₂.1, mul_smul])
  map_zero' := MulOpposite.unop_injective (LinearMap.ext fun q ↦ zero_smul _ q)
  map_add' z₁ z₂ := MulOpposite.unop_injective (LinearMap.ext fun q ↦ add_smul _ _ q)
  commutes' r := MulOpposite.unop_injective (LinearMap.ext fun q ↦ by
    change (algebraMap R (UniversalEnvelopingAlgebra R L) r) • q = r • q
    exact algebraMap_smul _ r q)

/-- A central element `z ∈ Z(U(L))` acts on `[1] ∈ Q_χ` by `[z]`. -/
@[simp, grind =] theorem centerToWhittakerAlgebra_apply_generator
    (z : Subalgebra.center R (UniversalEnvelopingAlgebra R L)) :
    (centerToWhittakerAlgebra R L 𝔪 χ z).unop (whittakerGenerator R L 𝔪 χ) =
      Submodule.Quotient.mk z.1 := by
  rw [centerToWhittakerAlgebra]
  change z.1 • whittakerGenerator R L 𝔪 χ = _
  exact smul_whittakerGenerator_eq_mk R L 𝔪 χ z.1

/-- When `𝔪 = ⊥`, the Whittaker algebra `W(L, ⊥, χ)` is canonically `R`-algebra isomorphic to
the full universal enveloping algebra `U(L)`. -/
def whittakerAlgebraBotEquiv :
    WhittakerAlgebra R L ⊥ χ ≃ₐ[R] UniversalEnvelopingAlgebra R L :=
  let eQ : WhittakerModule R L ⊥ χ ≃ₗ[UniversalEnvelopingAlgebra R L]
      UniversalEnvelopingAlgebra R L :=
    Submodule.quotEquivOfEqBot (whittakerLeftIdeal R L ⊥ χ) (whittakerLeftIdeal_bot R L χ)
  have h1 : eQ (whittakerGenerator R L ⊥ χ) = 1 := by rw [whittakerGenerator_def]; rfl
  { toFun := fun w ↦ eQ (w.unop (whittakerGenerator R L ⊥ χ))
    invFun := fun u ↦ MulOpposite.op
      (eQ.symm.toLinearMap.comp
        ((LinearMap.mulRight (UniversalEnvelopingAlgebra R L) u).comp eQ.toLinearMap))
    left_inv := fun w ↦ MulOpposite.unop_injective (whittakerHom_ext R L ⊥ χ (by
      change eQ.symm (eQ (whittakerGenerator R L ⊥ χ) *
        eQ (w.unop (whittakerGenerator R L ⊥ χ))) = w.unop (whittakerGenerator R L ⊥ χ)
      rw [h1, one_mul, eQ.symm_apply_apply]))
    right_inv := fun u ↦ by
      change eQ (eQ.symm (eQ (whittakerGenerator R L ⊥ χ) * u)) = u
      rw [eQ.apply_symm_apply, h1, one_mul]
    map_mul' := fun w₁ w₂ ↦ by
      change eQ (w₂.unop (w₁.unop (whittakerGenerator R L ⊥ χ))) =
        eQ (w₁.unop (whittakerGenerator R L ⊥ χ)) * eQ (w₂.unop (whittakerGenerator R L ⊥ χ))
      obtain ⟨u₁, hu₁⟩ := Submodule.Quotient.mk_surjective _ (w₁.unop (whittakerGenerator R L ⊥ χ))
      obtain ⟨u₂, hu₂⟩ := Submodule.Quotient.mk_surjective _ (w₂.unop (whittakerGenerator R L ⊥ χ))
      rw [show w₂.unop (w₁.unop (whittakerGenerator R L ⊥ χ)) =
        Submodule.Quotient.mk (u₁ * u₂) by
        rw [← hu₁, ← smul_whittakerGenerator_eq_mk, map_smul, ← hu₂,
          ← Submodule.Quotient.mk_smul, smul_eq_mul], ← hu₁, ← hu₂]; rfl
    map_add' := fun _ _ ↦ map_add eQ _ _
    commutes' := fun r ↦ by
      change eQ (r • whittakerGenerator R L ⊥ χ) = algebraMap R _ r
      rw [← algebraMap_smul (UniversalEnvelopingAlgebra R L) r, map_smul, h1, smul_eq_mul,
        mul_one] }

/-- Evaluation of `LieAlgebra.whittakerAlgebraBotEquiv` on `w : W(L, ⊥, χ)`. -/
@[simp, grind =] theorem whittakerAlgebraBotEquiv_apply (w : WhittakerAlgebra R L ⊥ χ) :
    whittakerAlgebraBotEquiv R L χ w =
      Submodule.quotEquivOfEqBot (whittakerLeftIdeal R L ⊥ χ) (whittakerLeftIdeal_bot R L χ)
        (w.unop (whittakerGenerator R L ⊥ χ)) := by rw [whittakerAlgebraBotEquiv]; rfl

/-- Under `W(L, ⊥, χ) ≃ₐ U(L)`, the inverse image of `u` sends `[1]` to `[u]`. -/
@[simp, grind =] theorem whittakerAlgebraBotEquiv_symm_apply_generator
    (u : UniversalEnvelopingAlgebra R L) :
    ((whittakerAlgebraBotEquiv R L χ).symm u).unop (whittakerGenerator R L ⊥ χ) =
      Submodule.Quotient.mk u := by
  rw [whittakerAlgebraBotEquiv]
  change (Submodule.quotEquivOfEqBot _ (whittakerLeftIdeal_bot R L χ)).symm (1 * u) = _
  rw [one_mul]; rfl

end GeneralWhittaker

/-! ### 2. PBW Basis Theorem and Non-Triviality for Whittaker Modules and Algebras -/

section WhittakerPBW

variable (K : Type*) (L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
  (𝔪 : LieSubalgebra K L) (χ : L →ₗ[K] K)

/-- The `K`-algebra character `ε_χ : U(𝔪) →ₐ[K] K` induced by a linear functional `χ` vanishing
on `[𝔪, 𝔪]`. -/
def whittakerCharacterLift (hχ : ∀ x ∈ 𝔪, ∀ y ∈ 𝔪, χ ⁅x, y⁆ = 0) :
    UniversalEnvelopingAlgebra K 𝔪 →ₐ[K] K :=
  let _ : LieRing K := LieRing.ofAssociativeRing
  let _ : LieAlgebra K K := LieAlgebra.ofAssociativeAlgebra
  UniversalEnvelopingAlgebra.lift K
    { toLinearMap := χ.comp 𝔪.toSubmodule.subtype
      map_lie' := fun {x y} ↦ by
        change χ ⁅(x : L), (y : L)⁆ = χ x * χ y - χ y * χ x
        rw [hχ x x.2 y y.2, mul_comm, sub_self] }

/-- On generators `ι(x)` of `U(𝔪)`, the lifted character `ε_χ` evaluates to `χ(x)`. -/
@[grind =] theorem whittakerCharacterLift_ι (hχ : ∀ x ∈ 𝔪, ∀ y ∈ 𝔪, χ ⁅x, y⁆ = 0) (x : 𝔪) :
    whittakerCharacterLift K L 𝔪 χ hχ (UniversalEnvelopingAlgebra.ι K x) = χ x := by
  rw [whittakerCharacterLift, UniversalEnvelopingAlgebra.lift_ι_apply]; rfl

section PBWBasisSplit

variable {K L 𝔪 χ}
variable {C : Submodule K L} {ιC ιM : Type*} [LinearOrder ιC] [LinearOrder ιM]

private def lexInlOrderEmb : ιC ↪o (ιC ⊕ₗ ιM) where
  toFun := toLex ∘ Sum.inl
  inj' _ _ h := Sum.inl.inj (toLex.injective h)
  map_rel_iff' := fun {_ _} ↦ Sum.lex_inl_inl

private def lexInrOrderEmb : ιM ↪o (ιC ⊕ₗ ιM) where
  toFun := toLex ∘ Sum.inr
  inj' _ _ h := Sum.inr.inj (toLex.injective h)
  map_rel_iff' := fun {_ _} ↦ Sum.lex_inr_inr

private lemma lexInl_notMem_range {i : ιC} :
    lexInlOrderEmb (ιM := ιM) i ∉ Set.range (lexInrOrderEmb (ιC := ιC)) :=
  fun ⟨_, hk⟩ ↦ by cases toLex.injective hk

private lemma lexInr_notMem_range {j : ιM} :
    lexInrOrderEmb (ιC := ιC) j ∉ Set.range (lexInlOrderEmb (ιM := ιM)) :=
  fun ⟨_, hk⟩ ↦ by cases toLex.injective hk

private noncomputable def splitBasis (hC : IsCompl C (𝔪 : Submodule K L))
    (bC : Module.Basis ιC K C) (bM : Module.Basis ιM K 𝔪) :
    Module.Basis (ιC ⊕ₗ ιM) K L :=
  ((bC.prod bM).map (Submodule.prodEquivOfIsCompl C (𝔪 : Submodule K L) hC)).reindex toLex

private lemma splitBasis_inl (hC : IsCompl C (𝔪 : Submodule K L))
    (bC : Module.Basis ιC K C) (bM : Module.Basis ιM K 𝔪) (i : ιC) :
    splitBasis hC bC bM (lexInlOrderEmb i) = (bC i : L) := by
  simp only [splitBasis, Module.Basis.coe_reindex, toLex_symm_eq, Function.comp_apply,
    Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inl]
  change (C.prodEquivOfIsCompl (𝔪 : Submodule K L) hC) (bC i, 0) = _
  rw [Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]

private lemma splitBasis_inr (hC : IsCompl C (𝔪 : Submodule K L))
    (bC : Module.Basis ιC K C) (bM : Module.Basis ιM K 𝔪) (j : ιM) :
    splitBasis hC bC bM (lexInrOrderEmb j) = (bM j : L) := by
  simp only [splitBasis, Module.Basis.coe_reindex, toLex_symm_eq, Function.comp_apply,
    Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inr]
  change (C.prodEquivOfIsCompl (𝔪 : Submodule K L) hC) (0, bM j) = _
  rw [Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, zero_add]

private lemma finsupp_eq_mapDomain_add_mapDomain (n : (ιC ⊕ₗ ιM) →₀ ℕ) :
    n = (n.comapDomain lexInlOrderEmb lexInlOrderEmb.injective.injOn).mapDomain lexInlOrderEmb +
      (n.comapDomain lexInrOrderEmb lexInrOrderEmb.injective.injOn).mapDomain lexInrOrderEmb := by
  ext x
  obtain ⟨i | j, rfl⟩ := toLex.surjective x
  · have hl : toLex (Sum.inl i : ιC ⊕ ιM) = lexInlOrderEmb i := rfl
    rw [Finsupp.add_apply, hl, Finsupp.mapDomain_apply_of_injective lexInlOrderEmb.injective,
      Finsupp.comapDomain_apply, Finsupp.mapDomain_of_notMem_range _ _ lexInl_notMem_range,
      add_zero]
  · have hr : toLex (Sum.inr j : ιC ⊕ ιM) = lexInrOrderEmb j := rfl
    rw [Finsupp.add_apply, hr, Finsupp.mapDomain_apply_of_injective lexInrOrderEmb.injective,
      Finsupp.comapDomain_apply, Finsupp.mapDomain_of_notMem_range _ _ lexInr_notMem_range,
      zero_add]

private lemma sort_toMultiset_lex_eq_append (nC : ιC →₀ ℕ) (nM : ιM →₀ ℕ) :
    (nC.mapDomain (lexInlOrderEmb (ιM := ιM)) +
      nM.mapDomain (lexInrOrderEmb (ιC := ιC))).toMultiset.sort (· ≤ ·) =
      (nC.mapDomain (lexInlOrderEmb (ιM := ιM))).toMultiset.sort (· ≤ ·) ++
        (nM.mapDomain (lexInrOrderEmb (ιC := ιC))).toMultiset.sort (· ≤ ·) := by
  set wC := (nC.mapDomain (lexInlOrderEmb (ιM := ιM))).toMultiset.sort (· ≤ ·)
  set wM := (nM.mapDomain (lexInrOrderEmb (ιC := ιC))).toMultiset.sort (· ≤ ·)
  have hperm :
      ((nC.mapDomain (lexInlOrderEmb (ιM := ιM)) +
        nM.mapDomain (lexInrOrderEmb (ιC := ιC))).toMultiset.sort (· ≤ ·)).Perm (wC ++ wM) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, Finsupp.toMultiset_add, ← Multiset.coe_add,
      Multiset.sort_eq, Multiset.sort_eq]
  have hsorted : (wC ++ wM).Pairwise (· ≤ ·) := by
    refine List.pairwise_append.mpr ⟨Multiset.pairwise_sort _ _, Multiset.pairwise_sort _ _, ?_⟩
    intro a ha b hb
    have ha' := (Multiset.mem_sort (· ≤ ·)).mp ha
    have hb' := (Multiset.mem_sort (· ≤ ·)).mp hb
    rw [Finsupp.mem_toMultiset, Finsupp.mem_support_iff] at ha' hb'
    obtain ⟨i, rfl⟩ : ∃ i, a = lexInlOrderEmb i := by
      by_contra h
      exact ha' (Finsupp.mapDomain_of_notMem_range _ _ (by simpa [Set.mem_range, eq_comm] using h))
    obtain ⟨j, rfl⟩ : ∃ j, b = lexInrOrderEmb j := by
      by_contra h
      exact hb' (Finsupp.mapDomain_of_notMem_range _ _ (by simpa [Set.mem_range, eq_comm] using h))
    exact le_of_lt (Sum.Lex.sep i j)
  exact hperm.eq_of_pairwise (fun _ _ _ _ ↦ le_antisymm) (Multiset.pairwise_sort _ _) hsorted

private lemma pbwBasis_split_eq (hC : IsCompl C (𝔪 : Submodule K L))
    (bC : Module.Basis ιC K C) (bM : Module.Basis ιM K 𝔪)
    (nC : ιC →₀ ℕ) (nM : ιM →₀ ℕ) :
    (splitBasis hC bC bM).pbwBasis
      (nC.mapDomain lexInlOrderEmb + nM.mapDomain lexInrOrderEmb) =
      TauCeti.UniversalEnvelopingAlgebra.pbwMonomial K L (Subtype.val ∘ bC)
        (nC.toMultiset.sort (· ≤ ·)) *
        TauCeti.UniversalEnvelopingAlgebra.map K 𝔪.incl (bM.pbwBasis nM) := by
  rw [Module.Basis.pbwBasis_apply, sort_toMultiset_lex_eq_append,
    TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_append,
    TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_sort_toMultiset_mapDomain,
    TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_sort_toMultiset_mapDomain,
    Module.Basis.pbwBasis_apply, TauCeti.UniversalEnvelopingAlgebra.map_pbwMonomial]
  have h1 : (⇑(splitBasis hC bC bM) ∘ ⇑lexInlOrderEmb) = Subtype.val ∘ bC :=
    funext (splitBasis_inl hC bC bM)
  have h2 : (⇑(splitBasis hC bC bM) ∘ ⇑lexInrOrderEmb) = fun j ↦ 𝔪.incl (bM j) :=
    funext (splitBasis_inr hC bC bM)
  rw [h1, h2]

/-- The PBW evaluation projection `U(L) →ₗ[K] (ιC →₀ ℕ) →₀ K` attached to a complementary basis
`bC` of `C` and a basis `bM` of `𝔪`, collapsing the right `U(𝔪)`-factor via `ε_χ`. -/
noncomputable def whittakerPBWMap (hχ : ∀ x ∈ 𝔪, ∀ y ∈ 𝔪, χ ⁅x, y⁆ = 0)
    (hC : IsCompl C (𝔪 : Submodule K L))
    (bC : Module.Basis ιC K C) (bM : Module.Basis ιM K 𝔪) :
    UniversalEnvelopingAlgebra K L →ₗ[K] ((ιC →₀ ℕ) →₀ K) :=
  (splitBasis hC bC bM).pbwBasis.constr K fun n ↦
    Finsupp.single (n.comapDomain lexInlOrderEmb lexInlOrderEmb.injective.injOn)
      (whittakerCharacterLift K L 𝔪 χ hχ
        (bM.pbwBasis (n.comapDomain lexInrOrderEmb lexInrOrderEmb.injective.injOn)))

private lemma comapDomain_mapDomain_add_inl (nC : ιC →₀ ℕ) (nM : ιM →₀ ℕ) :
    (nC.mapDomain (lexInlOrderEmb (ιM := ιM)) +
      nM.mapDomain (lexInrOrderEmb (ιC := ιC))).comapDomain
      lexInlOrderEmb lexInlOrderEmb.injective.injOn = nC := by
  ext i
  rw [Finsupp.comapDomain_apply, Finsupp.add_apply,
    Finsupp.mapDomain_apply_of_injective lexInlOrderEmb.injective,
    Finsupp.mapDomain_of_notMem_range _ _ lexInl_notMem_range, add_zero]

private lemma comapDomain_mapDomain_add_inr (nC : ιC →₀ ℕ) (nM : ιM →₀ ℕ) :
    (nC.mapDomain (lexInlOrderEmb (ιM := ιM)) +
      nM.mapDomain (lexInrOrderEmb (ιC := ιC))).comapDomain
      lexInrOrderEmb lexInrOrderEmb.injective.injOn = nM := by
  ext j
  rw [Finsupp.comapDomain_apply, Finsupp.add_apply,
    Finsupp.mapDomain_apply_of_injective lexInrOrderEmb.injective,
    Finsupp.mapDomain_of_notMem_range _ _ lexInr_notMem_range, zero_add]

private lemma whittakerPBWMap_cMon_mul_map (hχ : ∀ x ∈ 𝔪, ∀ y ∈ 𝔪, χ ⁅x, y⁆ = 0)
    (hC : IsCompl C (𝔪 : Submodule K L)) (bC : Module.Basis ιC K C) (bM : Module.Basis ιM K 𝔪)
    (nC : ιC →₀ ℕ) (w : UniversalEnvelopingAlgebra K 𝔪) :
    whittakerPBWMap hχ hC bC bM
        (TauCeti.UniversalEnvelopingAlgebra.pbwMonomial K L (Subtype.val ∘ bC)
            (nC.toMultiset.sort (· ≤ ·)) *
          TauCeti.UniversalEnvelopingAlgebra.map K 𝔪.incl w) =
      Finsupp.single nC (whittakerCharacterLift K L 𝔪 χ hχ w) := by
  let f : UniversalEnvelopingAlgebra K 𝔪 →ₗ[K] ((ιC →₀ ℕ) →₀ K) :=
    (whittakerPBWMap hχ hC bC bM).comp
      ((LinearMap.mulLeft K (TauCeti.UniversalEnvelopingAlgebra.pbwMonomial K L
          (Subtype.val ∘ bC) (nC.toMultiset.sort (· ≤ ·)))).comp
        (TauCeti.UniversalEnvelopingAlgebra.map K 𝔪.incl).toLinearMap)
  let g : UniversalEnvelopingAlgebra K 𝔪 →ₗ[K] ((ιC →₀ ℕ) →₀ K) :=
    (Finsupp.lsingle nC).comp (whittakerCharacterLift K L 𝔪 χ hχ).toLinearMap
  suffices h : f = g from DFunLike.congr_fun h w
  refine bM.pbwBasis.ext fun nM ↦ ?_
  change whittakerPBWMap hχ hC bC bM (TauCeti.UniversalEnvelopingAlgebra.pbwMonomial K L
      (Subtype.val ∘ bC) (nC.toMultiset.sort (· ≤ ·)) *
    TauCeti.UniversalEnvelopingAlgebra.map K 𝔪.incl (bM.pbwBasis nM)) = _
  rw [← pbwBasis_split_eq hC bC bM nC nM, whittakerPBWMap, Module.Basis.constr_basis,
    comapDomain_mapDomain_add_inl, comapDomain_mapDomain_add_inr]; rfl

/-- `whittakerPBWMap` sends `1 ∈ U(L)` to the zero-index basis vector `e₀`. -/
@[simp] theorem whittakerPBWMap_one (hχ : ∀ x ∈ 𝔪, ∀ y ∈ 𝔪, χ ⁅x, y⁆ = 0)
    (hC : IsCompl C (𝔪 : Submodule K L))
    (bC : Module.Basis ιC K C) (bM : Module.Basis ιM K 𝔪) :
    whittakerPBWMap hχ hC bC bM 1 = Finsupp.single 0 1 := by
  simpa [TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_nil] using
    whittakerPBWMap_cMon_mul_map hχ hC bC bM 0 1

/-- On a `C`-PBW monomial `b^α`, `whittakerPBWMap` returns the basis vector `e_α`. -/
theorem whittakerPBWMap_pbwMonomial (hχ : ∀ x ∈ 𝔪, ∀ y ∈ 𝔪, χ ⁅x, y⁆ = 0)
    (hC : IsCompl C (𝔪 : Submodule K L))
    (bC : Module.Basis ιC K C) (bM : Module.Basis ιM K 𝔪) (nC : ιC →₀ ℕ) :
    whittakerPBWMap hχ hC bC bM
        (TauCeti.UniversalEnvelopingAlgebra.pbwMonomial K L (Subtype.val ∘ bC)
          (nC.toMultiset.sort (· ≤ ·))) =
      Finsupp.single nC 1 := by
  simpa using whittakerPBWMap_cMon_mul_map hχ hC bC bM nC 1

/-- Right multiplication by `U(𝔪)` scales `whittakerPBWMap` by `ε_χ`. -/
theorem whittakerPBWMap_mul_map (hχ : ∀ x ∈ 𝔪, ∀ y ∈ 𝔪, χ ⁅x, y⁆ = 0)
    (hC : IsCompl C (𝔪 : Submodule K L))
    (bC : Module.Basis ιC K C) (bM : Module.Basis ιM K 𝔪)
    (u : UniversalEnvelopingAlgebra K L) (w : UniversalEnvelopingAlgebra K 𝔪) :
    whittakerPBWMap hχ hC bC bM (u * TauCeti.UniversalEnvelopingAlgebra.map K 𝔪.incl w) =
      whittakerCharacterLift K L 𝔪 χ hχ w • whittakerPBWMap hχ hC bC bM u := by
  let f : UniversalEnvelopingAlgebra K L →ₗ[K] ((ιC →₀ ℕ) →₀ K) :=
    (whittakerPBWMap hχ hC bC bM).comp
      (LinearMap.mulRight K (TauCeti.UniversalEnvelopingAlgebra.map K 𝔪.incl w))
  let g : UniversalEnvelopingAlgebra K L →ₗ[K] ((ιC →₀ ℕ) →₀ K) :=
    whittakerCharacterLift K L 𝔪 χ hχ w • whittakerPBWMap hχ hC bC bM
  suffices h : f = g from DFunLike.congr_fun h u
  refine (splitBasis hC bC bM).pbwBasis.ext fun n ↦ ?_
  set nC := n.comapDomain lexInlOrderEmb lexInlOrderEmb.injective.injOn
  set nM := n.comapDomain lexInrOrderEmb lexInrOrderEmb.injective.injOn
  change whittakerPBWMap hχ hC bC bM ((splitBasis hC bC bM).pbwBasis n *
      TauCeti.UniversalEnvelopingAlgebra.map K 𝔪.incl w) =
    whittakerCharacterLift K L 𝔪 χ hχ w •
      whittakerPBWMap hχ hC bC bM ((splitBasis hC bC bM).pbwBasis n)
  rw [finsupp_eq_mapDomain_add_mapDomain n, pbwBasis_split_eq hC bC bM nC nM, mul_assoc, ← map_mul,
    whittakerPBWMap_cMon_mul_map hχ hC bC bM nC (bM.pbwBasis nM * w),
    whittakerPBWMap_cMon_mul_map hχ hC bC bM nC (bM.pbwBasis nM),
    map_mul, Finsupp.smul_single, smul_eq_mul, mul_comm]

private lemma map_sub_characterLift_mem_whittakerLeftIdeal
    (hχ : ∀ x ∈ 𝔪, ∀ y ∈ 𝔪, χ ⁅x, y⁆ = 0) (w : UniversalEnvelopingAlgebra K 𝔪) :
    TauCeti.UniversalEnvelopingAlgebra.map K 𝔪.incl w -
        algebraMap K (UniversalEnvelopingAlgebra K L) (whittakerCharacterLift K L 𝔪 χ hχ w) ∈
      whittakerLeftIdeal K L 𝔪 χ := by
  refine TauCeti.UniversalEnvelopingAlgebra.induction_ι (R := K) (L := 𝔪)
    (p := fun w ↦ TauCeti.UniversalEnvelopingAlgebra.map K 𝔪.incl w -
      algebraMap K (UniversalEnvelopingAlgebra K L) (whittakerCharacterLift K L 𝔪 χ hχ w) ∈
        whittakerLeftIdeal K L 𝔪 χ) ?_ ?_ ?_ ?_ w
  · intro x
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, whittakerCharacterLift_ι]
    exact whittakerShiftMap_mem_whittakerLeftIdeal K L 𝔪 χ x
  · intro r
    simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    exact Submodule.zero_mem _
  · intro a b ha hb; convert Submodule.add_mem _ ha hb using 1; simp only [map_add]; abel
  · intro a b ha hb
    convert Submodule.add_mem _
      (Submodule.smul_mem _ (TauCeti.UniversalEnvelopingAlgebra.map K 𝔪.incl a) hb)
      (Submodule.smul_mem _ (algebraMap K (UniversalEnvelopingAlgebra K L)
        (whittakerCharacterLift K L 𝔪 χ hχ b)) ha) using 1
    simp only [map_mul, smul_eq_mul]
    rw [Algebra.commutes (whittakerCharacterLift K L 𝔪 χ hχ b)]; noncomm_ring

private noncomputable def pbwComplSection (bC : Module.Basis ιC K C) :
    ((ιC →₀ ℕ) →₀ K) →ₗ[K] UniversalEnvelopingAlgebra K L :=
  Finsupp.linearCombination K fun nC ↦
    TauCeti.UniversalEnvelopingAlgebra.pbwMonomial K L (Subtype.val ∘ bC)
      (nC.toMultiset.sort (· ≤ ·))

private lemma whittakerPBWMap_pbwComplSection (hχ : ∀ x ∈ 𝔪, ∀ y ∈ 𝔪, χ ⁅x, y⁆ = 0)
    (hC : IsCompl C (𝔪 : Submodule K L)) (bC : Module.Basis ιC K C) (bM : Module.Basis ιM K 𝔪)
    (f : (ιC →₀ ℕ) →₀ K) :
    whittakerPBWMap hχ hC bC bM (pbwComplSection bC f) = f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single nC c =>
    simp only [pbwComplSection, Finsupp.linearCombination_single, map_smul,
      whittakerPBWMap_pbwMonomial, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- **PBW kernel theorem**: `ker(whittakerPBWMap) = I_χ` over any field `K`. -/
theorem ker_whittakerPBWMap_eq_whittakerLeftIdeal
    (hχ : ∀ x ∈ 𝔪, ∀ y ∈ 𝔪, χ ⁅x, y⁆ = 0)
    (hC : IsCompl C (𝔪 : Submodule K L))
    (bC : Module.Basis ιC K C) (bM : Module.Basis ιM K 𝔪) :
    LinearMap.ker (whittakerPBWMap hχ hC bC bM) =
      (whittakerLeftIdeal K L 𝔪 χ).restrictScalars K := by
  apply le_antisymm
  · intro u hu; rw [LinearMap.mem_ker] at hu
    suffices hsub : ∀ v : UniversalEnvelopingAlgebra K L,
        v - pbwComplSection bC (whittakerPBWMap hχ hC bC bM v) ∈
          whittakerLeftIdeal K L 𝔪 χ by simpa [hu] using hsub u
    let P : Submodule K (UniversalEnvelopingAlgebra K L) :=
      LinearMap.ker ((whittakerLeftIdeal K L 𝔪 χ).mkQ.restrictScalars K ∘ₗ
        (LinearMap.id - (pbwComplSection bC).comp (whittakerPBWMap hχ hC bC bM)))
    suffices htop : P = ⊤ from fun v ↦ by
      have hv : v ∈ P := htop.symm ▸ Submodule.mem_top
      simpa [P, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero] using hv
    rw [eq_top_iff, ← (splitBasis hC bC bM).pbwBasis.span_eq, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    set nC := n.comapDomain lexInlOrderEmb lexInlOrderEmb.injective.injOn
    set nM := n.comapDomain lexInrOrderEmb lexInrOrderEmb.injective.injOn
    change (Submodule.Quotient.mk ((splitBasis hC bC bM).pbwBasis n -
      pbwComplSection bC (whittakerPBWMap hχ hC bC bM ((splitBasis hC bC bM).pbwBasis n))) :
      WhittakerModule K L 𝔪 χ) = 0
    rw [Submodule.Quotient.mk_eq_zero, finsupp_eq_mapDomain_add_mapDomain n,
      pbwBasis_split_eq hC bC bM nC nM, whittakerPBWMap_cMon_mul_map hχ hC bC bM nC _]
    have hs : pbwComplSection bC (Finsupp.single nC
        (whittakerCharacterLift K L 𝔪 χ hχ (bM.pbwBasis nM))) =
        TauCeti.UniversalEnvelopingAlgebra.pbwMonomial K L (Subtype.val ∘ bC)
          (nC.toMultiset.sort (· ≤ ·)) * algebraMap K (UniversalEnvelopingAlgebra K L)
          (whittakerCharacterLift K L 𝔪 χ hχ (bM.pbwBasis nM)) := by
      simp [pbwComplSection, Algebra.smul_def, Algebra.commutes]
    rw [hs, ← mul_sub]
    exact Submodule.smul_mem _ _ (map_sub_characterLift_mem_whittakerLeftIdeal hχ _)
  · let J : Submodule (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L) :=
      { carrier := {v | ∀ a : UniversalEnvelopingAlgebra K L,
          whittakerPBWMap hχ hC bC bM (a * v) = 0}
        zero_mem' := fun _ ↦ by simp
        add_mem' := fun hv₁ hv₂ a ↦ by simp [mul_add, hv₁ a, hv₂ a]
        smul_mem' := fun c {v} hv a ↦ by
          change whittakerPBWMap hχ hC bC bM (a * (c * v)) = 0
          rw [← mul_assoc]; exact hv (a * c) }
    have hle : whittakerLeftIdeal K L 𝔪 χ ≤ J := by
      rw [whittakerLeftIdeal_def, Submodule.span_le]
      rintro _ ⟨x, rfl⟩ a
      have hx : whittakerShiftMap K L 𝔪 χ x = TauCeti.UniversalEnvelopingAlgebra.map K 𝔪.incl
          (UniversalEnvelopingAlgebra.ι K x - algebraMap K _ (χ x)) := by
        simp [whittakerShiftMap_apply, map_sub]
      change whittakerPBWMap hχ hC bC bM (a * whittakerShiftMap K L 𝔪 χ x) = 0
      rw [hx, whittakerPBWMap_mul_map, map_sub, whittakerCharacterLift_ι, AlgHom.commutes,
        Algebra.algebraMap_self, RingHom.id_apply, sub_self, zero_smul]
    intro u hu; rw [LinearMap.mem_ker]; simpa using hle hu 1

/-- The PBW `K`-linear equivalence `Q_χ ≃ₗ[K] (ιC →₀ ℕ) →₀ K` identifying a generalized Whittaker
module `U(L) ⧸ I_χ` with the symmetric algebra on a vector space complement `C` of `𝔪` in `L`. -/
noncomputable def whittakerModulePBWEquiv
    (hχ : ∀ x ∈ 𝔪, ∀ y ∈ 𝔪, χ ⁅x, y⁆ = 0) (hC : IsCompl C (𝔪 : Submodule K L))
    (bC : Module.Basis ιC K C) (bM : Module.Basis ιM K 𝔪) :
    WhittakerModule K L 𝔪 χ ≃ₗ[K] ((ιC →₀ ℕ) →₀ K) :=
  let toF : WhittakerModule K L 𝔪 χ →ₗ[K] ((ιC →₀ ℕ) →₀ K) :=
    { toFun := Quotient.lift (whittakerPBWMap hχ hC bC bM) fun a b hab ↦ by
        have hker : b - a ∈ LinearMap.ker (whittakerPBWMap hχ hC bC bM) := by
          rw [ker_whittakerPBWMap_eq_whittakerLeftIdeal]
          simpa [sub_eq_neg_add] using QuotientAddGroup.leftRel_apply.mp hab
        exact (sub_eq_zero.mp (by simpa [map_sub] using LinearMap.mem_ker.mp hker)).symm
      map_add' := fun q₁ q₂ ↦ by
        obtain ⟨u₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
        obtain ⟨u₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
        exact map_add (whittakerPBWMap hχ hC bC bM) u₁ u₂
      map_smul' := fun c q ↦ by
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact map_smul (whittakerPBWMap hχ hC bC bM) c u }
  { toLinearMap := toF
    invFun := fun f ↦ Submodule.Quotient.mk (pbwComplSection bC f)
    left_inv := fun q ↦ by
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk (pbwComplSection bC (whittakerPBWMap hχ hC bC bM u)) =
        Submodule.Quotient.mk u
      rw [eq_comm, Submodule.Quotient.eq]
      change u - pbwComplSection bC (whittakerPBWMap hχ hC bC bM u) ∈
        (whittakerLeftIdeal K L 𝔪 χ).restrictScalars K
      rw [← ker_whittakerPBWMap_eq_whittakerLeftIdeal hχ hC bC bM, LinearMap.mem_ker, map_sub,
        whittakerPBWMap_pbwComplSection, sub_self]
    right_inv := whittakerPBWMap_pbwComplSection hχ hC bC bM }

/-- On `[u] ∈ Q_χ`, `whittakerModulePBWEquiv` agrees with `whittakerPBWMap`. -/
@[simp, grind =] theorem whittakerModulePBWEquiv_mk (hχ : ∀ x ∈ 𝔪, ∀ y ∈ 𝔪, χ ⁅x, y⁆ = 0)
    (hC : IsCompl C (𝔪 : Submodule K L))
    (bC : Module.Basis ιC K C) (bM : Module.Basis ιM K 𝔪)
    (u : UniversalEnvelopingAlgebra K L) :
    whittakerModulePBWEquiv hχ hC bC bM (Submodule.Quotient.mk u) =
      whittakerPBWMap hχ hC bC bM u := by rw [whittakerModulePBWEquiv]; rfl

end PBWBasisSplit

section NonTriviality

variable {K L 𝔪 χ}

/-- **PBW non-triviality of the Whittaker left ideal**: over any field `K`, if a linear functional
`χ` vanishes on `[𝔪, 𝔪]`, then `1 ∉ I_χ`. -/
theorem one_notMem_whittakerLeftIdeal (hχ : ∀ x ∈ 𝔪, ∀ y ∈ 𝔪, χ ⁅x, y⁆ = 0) :
    (1 : UniversalEnvelopingAlgebra K L) ∉ whittakerLeftIdeal K L 𝔪 χ := by
  classical
  obtain ⟨C, hC⟩ := (𝔪 : Submodule K L).exists_isCompl
  let bC := Module.Basis.ofVectorSpace K C
  let bM := Module.Basis.ofVectorSpace K 𝔪
  let _ : LinearOrder (Module.Basis.ofVectorSpaceIndex K C) := linearOrderOfSTO WellOrderingRel
  let _ : LinearOrder (Module.Basis.ofVectorSpaceIndex K 𝔪) := linearOrderOfSTO WellOrderingRel
  intro h1
  have hker : (1 : UniversalEnvelopingAlgebra K L) ∈
      LinearMap.ker (whittakerPBWMap hχ hC.symm bC bM) :=
    (ker_whittakerPBWMap_eq_whittakerLeftIdeal hχ hC.symm bC bM).symm ▸ h1
  rw [LinearMap.mem_ker, whittakerPBWMap_one] at hker
  exact (Finsupp.single_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)) hker

/-- Any Whittaker module `Q_χ = U(L) ⧸ I_χ` associated with a character vanishing on `[𝔪, 𝔪]`
is non-trivial. -/
theorem nontrivial_whittakerModule (hχ : ∀ x ∈ 𝔪, ∀ y ∈ 𝔪, χ ⁅x, y⁆ = 0) :
    Nontrivial (WhittakerModule K L 𝔪 χ) :=
  ⟨⟨whittakerGenerator K L 𝔪 χ, 0, fun h ↦ one_notMem_whittakerLeftIdeal hχ (by
    rwa [whittakerGenerator_def, Submodule.Quotient.mk_eq_zero] at h)⟩⟩

/-- Any Whittaker algebra `W(L, 𝔪, χ)` associated with a character vanishing on `[𝔪, 𝔪]`
is non-trivial. -/
theorem nontrivial_whittakerAlgebra (hχ : ∀ x ∈ 𝔪, ∀ y ∈ 𝔪, χ ⁅x, y⁆ = 0) :
    Nontrivial (WhittakerAlgebra K L 𝔪 χ) := by
  refine ⟨⟨1, 0, fun h ↦ one_notMem_whittakerLeftIdeal hχ ?_⟩⟩
  simpa [whittakerGenerator_def, Submodule.Quotient.mk_eq_zero] using
    congrArg (fun w : WhittakerAlgebra K L 𝔪 χ ↦ w.unop (whittakerGenerator K L 𝔪 χ)) h

end NonTriviality
end WhittakerPBW
end LieAlgebra

/-! ### 3. Kazhdan Symplectic Form and Lagrangian Whittaker Subalgebras -/

namespace IsSl2Triple

section KazhdanForm

variable {L : Type*} [LieRing L] {h e f : L} (t : IsSl2Triple h e f)
variable (K : Type*) [Field K] [LieAlgebra K L]

/-- The Kazhdan alternating bilinear form `(x, y) ↦ κ(e, [x, y])` on `𝔤(-1)`. -/
noncomputable def dynkinMinusOneSymplecticForm :
    LinearMap.BilinForm K (t.dynkinPiece K (-1)) :=
  LinearMap.mk₂ K (fun x y ↦ killingForm K L e ⁅(x : L), (y : L)⁆)
    (fun _ _ _ ↦ by simp [add_lie, map_add]) (fun _ _ _ ↦ by simp [smul_lie, map_smul])
    (fun _ _ _ ↦ by simp [lie_add, map_add]) (fun _ _ _ ↦ by simp [lie_smul, map_smul])

section ImplicitKazhdan

variable {K}

/-- Pointwise evaluation of `IsSl2Triple.dynkinMinusOneSymplecticForm`. -/
@[simp, grind =] theorem dynkinMinusOneSymplecticForm_apply (x y : t.dynkinPiece K (-1)) :
    t.dynkinMinusOneSymplecticForm K x y = killingForm K L e ⁅(x : L), (y : L)⁆ := by
  rw [dynkinMinusOneSymplecticForm]; simp only [LinearMap.mk₂_apply]

/-- The Kazhdan bilinear form `ω_{-1}` on `𝔤(-1)` is alternating. -/
theorem isAlt_dynkinMinusOneSymplecticForm : (t.dynkinMinusOneSymplecticForm K).IsAlt :=
  fun _ ↦ by simp [dynkinMinusOneSymplecticForm_apply]

/-- When `L` has a nondegenerate Killing form over a characteristic-zero field, the Kazhdan
form `(x, y) ↦ κ(e, [x, y])` on `𝔤(-1)` is symplectic (alternating and nondegenerate). -/
theorem nondegenerate_dynkinMinusOneSymplecticForm [CharZero K] [FiniteDimensional K L]
    [IsKilling K L] : (t.dynkinMinusOneSymplecticForm K).Nondegenerate := by
  have hleft : (t.dynkinMinusOneSymplecticForm K).SeparatingLeft :=
    fun x hx ↦ by_contra fun hx0 ↦ by
      obtain ⟨w, hw, hwx⟩ :=
        (IsKilling.killingForm_nondegenerate K L).exists_mem_apply_ne_zero_of_iSup_eq_top
          neg_neg (t.iSup_dynkinPiece_eq_top K)
          (fun _ _ hij _ hv _ hw ↦ t.killingForm_eq_zero_of_mem_dynkinPiece (by omega) hv hw)
          x.2 (Subtype.coe_ne_coe.mpr hx0)
      have hmape : (t.dynkinPiece K (-1)).map (ad K L e) = t.dynkinPiece K 1 := by
        have h2 : ((-1 : ℤ) : K) + 2 = ((1 : ℤ) : K) := by norm_num
        rw [t.dynkinPiece_def, t.dynkinPiece_def, LieAlgebra.ad_eq_toEnd, ← h2]
        exact t.map_toEnd_e_eigenspace (M := L) (μ := ((-1 : ℤ) : K)) fun n hn ↦
          Nat.cast_ne_zero.mpr (by omega : 1 + n ≠ 0) (by push_cast; linear_combination hn)
      obtain ⟨y, hy, hye⟩ := Submodule.mem_map.mp (hmape ▸ hw)
      have hzero := (dynkinMinusOneSymplecticForm_apply t x ⟨y, hy⟩).symm.trans (hx ⟨y, hy⟩)
      have hcalc : killingForm K L e ⁅(x : L), y⁆ = -killingForm K L w (x : L) := by
        rw [LieModule.traceForm_comm K L L e,
          LieModule.traceForm_apply_lie_apply' K L L (x : L) y e,
          ← lie_skew (x : L) e, map_neg, neg_neg, LieModule.traceForm_comm K L L y,
          LieModule.traceForm_apply_lie_apply' K L L e (x : L) y,
          LieModule.traceForm_comm K L L (x : L), show ⁅e, y⁆ = ad K L e y from rfl, hye]
      exact hwx (by linear_combination -hzero + hcalc)
  exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ by
    have hxy := hy x
    simp only [dynkinMinusOneSymplecticForm_apply] at hxy ⊢
    rw [← lie_skew (y : L), map_neg, hxy, neg_zero]⟩

/-- Over a characteristic-zero field with nondegenerate Killing form, `dim 𝔤(-1)` is even. -/
theorem even_finrank_dynkinPiece_neg_one [CharZero K] [FiniteDimensional K L] [IsKilling K L] :
    Even (finrank K (t.dynkinPiece K (-1))) :=
  (t.isAlt_dynkinMinusOneSymplecticForm (K := K)).even_finrank
    t.nondegenerate_dynkinMinusOneSymplecticForm

end ImplicitKazhdan

/-- A subspace `𝔩 ≤ 𝔤(-1)` is *isotropic* for the Kazhdan symplectic form if
`κ(e, [x, y]) = 0` for all `x, y ∈ 𝔩`. -/
def IsIsotropicDynkinMinusOne (𝔩 : Submodule K (t.dynkinPiece K (-1))) : Prop :=
  ∀ x ∈ 𝔩, ∀ y ∈ 𝔩, t.dynkinMinusOneSymplecticForm K x y = 0

/-- Characterization of `IsSl2Triple.IsIsotropicDynkinMinusOne`. -/
@[simp, grind =] theorem isIsotropicDynkinMinusOne_iff (𝔩 : Submodule K (t.dynkinPiece K (-1))) :
    t.IsIsotropicDynkinMinusOne K 𝔩 ↔
      ∀ x ∈ 𝔩, ∀ y ∈ 𝔩, t.dynkinMinusOneSymplecticForm K x y = 0 := Iff.rfl

/-- The zero subspace `⊥ ≤ 𝔤(-1)` is isotropic for the Kazhdan form `ω_{-1}`. -/
theorem bot_isIsotropicDynkinMinusOne : t.IsIsotropicDynkinMinusOne K ⊥ := by
  intro x hx y hy; rw [Submodule.mem_bot] at hx hy; subst hx; subst hy; simp

/-- A subspace `𝔩 ≤ 𝔤(-1)` is *Lagrangian* if it is isotropic for the Kazhdan symplectic form and
has half the dimension of `𝔤(-1)`. -/
def IsLagrangianDynkinMinusOne (𝔩 : Submodule K (t.dynkinPiece K (-1))) : Prop :=
  t.IsIsotropicDynkinMinusOne K 𝔩 ∧
    2 * finrank K 𝔩 = finrank K (t.dynkinPiece K (-1))

/-- Characterization of `IsSl2Triple.IsLagrangianDynkinMinusOne`. -/
@[simp, grind =] theorem isLagrangianDynkinMinusOne_iff (𝔩 : Submodule K (t.dynkinPiece K (-1))) :
    t.IsLagrangianDynkinMinusOne K 𝔩 ↔
      t.IsIsotropicDynkinMinusOne K 𝔩 ∧ 2 * finrank K 𝔩 = finrank K (t.dynkinPiece K (-1)) :=
  Iff.rfl

/-- Every `sl₂`-triple in a finite-dimensional Lie algebra with nondegenerate Killing form over a
characteristic-zero field admits a Lagrangian subspace `𝔩 ≤ 𝔤(-1)`. -/
theorem exists_lagrangian_dynkinPiece_neg_one [CharZero K] [FiniteDimensional K L] [IsKilling K L] :
    ∃ 𝔩 : Submodule K (t.dynkinPiece K (-1)), t.IsLagrangianDynkinMinusOne K 𝔩 := by
  obtain ⟨m, b, hb⟩ :=
    (t.isAlt_dynkinMinusOneSymplecticForm (K := K)).exists_basis_toMatrix_eq_J
      t.nondegenerate_dynkinMinusOneSymplecticForm
  refine ⟨Submodule.span K (Set.range fun i : Fin m ↦ b (Sum.inl i)), ?_, ?_⟩
  · intro x hx y hy
    refine Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ ?_) (by simp)
      (fun _ _ _ _ ha₁ ha₂ ↦ by rw [map_add, LinearMap.add_apply, ha₁, ha₂, add_zero])
      (fun _ _ _ ha ↦ by rw [map_smul, LinearMap.smul_apply, ha, smul_zero]) hx
    refine Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ hj ▸ ?_) (by simp)
      (fun _ _ _ _ ha₁ ha₂ ↦ by rw [map_add, ha₁, ha₂, add_zero])
      (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hy
    rw [show t.dynkinMinusOneSymplecticForm K (b (Sum.inl i)) (b (Sum.inl j)) =
      Matrix.J (Fin m) K (Sum.inl i) (Sum.inl j) by rw [← hb, LinearMap.BilinForm.toMatrix_apply]]
    simp [Matrix.J]
  · have hli : LinearIndependent K (fun i : Fin m ↦ b (Sum.inl i)) :=
      b.linearIndependent.comp Sum.inl Sum.inl_injective
    rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_eq_card_basis b,
      Fintype.card_sum, Fintype.card_fin]
    omega

/-- For an even `sl₂`-triple (`CharZero K`, `FiniteDimensional K L`), `⊥ ≤ 𝔤(-1)` is Lagrangian. -/
theorem isLagrangian_bot_of_isEven [CharZero K] [FiniteDimensional K L]
    (heven : t.IsEven) : t.IsLagrangianDynkinMinusOne K ⊥ := by
  refine ⟨t.bot_isIsotropicDynkinMinusOne K, ?_⟩
  rw [finrank_bot, mul_zero, t.finrank_dynkinPiece_neg K 1,
    (t.dynkinPiece_one_eq_bot_iff K).mpr heven, finrank_bot]

private lemma lie_mem_iSup_dynkinPiece_le {a b : ℤ} {x y : L}
    (hx : x ∈ ⨆ (i : ℤ) (_ : i ≤ a), t.dynkinPiece K i)
    (hy : y ∈ ⨆ (j : ℤ) (_ : j ≤ b), t.dynkinPiece K j) :
    ⁅x, y⁆ ∈ ⨆ (k : ℤ) (_ : k ≤ a + b), t.dynkinPiece K k := by
  let P := ⨆ (k : ℤ) (_ : k ≤ a + b), t.dynkinPiece K k
  have hm := IsConcreteLE.le_iff.mp (iSup₂_le fun i hi x' hx' ↦ by
    rw [Submodule.mem_comap, LinearMap.neg_apply, ad_apply, lie_skew]
    exact IsConcreteLE.le_iff.mp (iSup₂_le fun j hj y' hy' ↦ Submodule.mem_iSup_of_mem (i + j)
      (Submodule.mem_iSup_of_mem (add_le_add hi hj) (t.lie_mem_dynkinPiece hx' hy')) :
      _ ≤ P.comap (ad K L x')) hy : _ ≤ P.comap (-ad K L y)) hx
  rwa [Submodule.mem_comap, LinearMap.neg_apply, ad_apply, lie_skew] at hm

/-- The nilpotent graded Lie subalgebra `𝔤(≤ -2) = ⨁_{i ≤ -2} 𝔤(i)` of an `sl₂`-triple. -/
def dynkinTwoSubNil : LieSubalgebra K L where
  __ := ⨆ (i : ℤ) (_ : i ≤ -2), t.dynkinPiece K i
  lie_mem' {x y} hx hy := by
    have hmem := t.lie_mem_iSup_dynkinPiece_le K hx hy
    have hle : (⨆ (k : ℤ) (_ : k ≤ -2 + -2), t.dynkinPiece K k) ≤
        ⨆ (i : ℤ) (_ : i ≤ -2), t.dynkinPiece K i :=
      iSup₂_le fun k (hk : k ≤ -2 + -2) ↦ le_iSup_of_le k (le_iSup_of_le (by omega) le_rfl)
    exact hle hmem

/-- Underlying `K`-submodule of `IsSl2Triple.dynkinTwoSubNil`. -/
theorem dynkinTwoSubNil_toSubmodule : (t.dynkinTwoSubNil K : Submodule K L) =
    ⨆ (i : ℤ) (_ : i ≤ -2), t.dynkinPiece K i := by rw [dynkinTwoSubNil]

/-- Membership characterization for `IsSl2Triple.dynkinTwoSubNil`. -/
theorem mem_dynkinTwoSubNil_iff (x : L) :
    x ∈ t.dynkinTwoSubNil K ↔ x ∈ ⨆ (i : ℤ) (_ : i ≤ -2), t.dynkinPiece K i := by
  rw [← LieSubalgebra.mem_toSubmodule, dynkinTwoSubNil_toSubmodule]

/-- The Whittaker Lie subalgebra `𝔪 = 𝔩 ⊕ 𝔤(≤ -2)` attached to a subspace `𝔩 ≤ 𝔤(-1)`. -/
def whittakerSubalgebra (𝔩 : Submodule K (t.dynkinPiece K (-1))) : LieSubalgebra K L where
  __ := 𝔩.map (t.dynkinPiece K (-1)).subtype ⊔ (t.dynkinTwoSubNil K : Submodule K L)
  lie_mem' {x y} hx hy := by
    have hle : 𝔩.map (t.dynkinPiece K (-1)).subtype ⊔ (t.dynkinTwoSubNil K : Submodule K L) ≤
        ⨆ (i : ℤ) (_ : i ≤ -1), t.dynkinPiece K i := by
      refine sup_le ?_ ?_
      · exact Submodule.map_le_iff_le_comap.mpr fun z _ ↦
          Submodule.mem_iSup_of_mem (-1) (Submodule.mem_iSup_of_mem le_rfl z.2)
      · rw [t.dynkinTwoSubNil_toSubmodule]
        exact iSup₂_le fun i hi ↦ le_iSup_of_le i (le_iSup_of_le (by omega) le_rfl)
    have hmem := t.lie_mem_iSup_dynkinPiece_le K (hle hx) (hle hy)
    have hle2 : (⨆ (k : ℤ) (_ : k ≤ -1 + -1), t.dynkinPiece K k) ≤
        (t.dynkinTwoSubNil K : Submodule K L) := by
      rw [t.dynkinTwoSubNil_toSubmodule]
      exact iSup₂_le fun k (hk : k ≤ -1 + -1) ↦
        le_iSup_of_le k (le_iSup_of_le (by omega) le_rfl)
    exact Submodule.mem_sup_right (hle2 hmem)

/-- Underlying `K`-submodule of `IsSl2Triple.whittakerSubalgebra`. -/
theorem whittakerSubalgebra_toSubmodule (𝔩 : Submodule K (t.dynkinPiece K (-1))) :
    (t.whittakerSubalgebra K 𝔩 : Submodule K L) =
      𝔩.map (t.dynkinPiece K (-1)).subtype ⊔ (t.dynkinTwoSubNil K : Submodule K L) := by
  rw [whittakerSubalgebra]

/-- Membership characterization for `IsSl2Triple.whittakerSubalgebra`. -/
theorem mem_whittakerSubalgebra_iff (𝔩 : Submodule K (t.dynkinPiece K (-1))) (x : L) :
    x ∈ t.whittakerSubalgebra K 𝔩 ↔
      x ∈ 𝔩.map (t.dynkinPiece K (-1)).subtype ⊔ (t.dynkinTwoSubNil K : Submodule K L) := by
  rw [← LieSubalgebra.mem_toSubmodule, whittakerSubalgebra_toSubmodule]

/-- When `𝔩 = ⊥`, `whittakerSubalgebra t K ⊥` equals `dynkinTwoSubNil t K`. -/
@[simp] theorem whittakerSubalgebra_bot : t.whittakerSubalgebra K ⊥ = t.dynkinTwoSubNil K := by
  apply LieSubalgebra.toSubmodule_injective
  rw [whittakerSubalgebra_toSubmodule, Submodule.map_bot, bot_sup_eq]

/-- For an even `sl₂`-triple (`CharZero K`, `FiniteDimensional K L`), `𝔪_𝔩 = 𝔤(≤ -2)`. -/
theorem whittakerSubalgebra_eq_dynkinTwoSubNil_of_isEven [CharZero K] [FiniteDimensional K L]
    (heven : t.IsEven) (𝔩 : Submodule K (t.dynkinPiece K (-1))) :
    t.whittakerSubalgebra K 𝔩 = t.dynkinTwoSubNil K := by
  have hbot : t.dynkinPiece K (-1) = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    rw [t.finrank_dynkinPiece_neg K 1, (t.dynkinPiece_one_eq_bot_iff K).mpr heven, finrank_bot]
  have : Subsingleton (t.dynkinPiece K (-1)) := by rw [hbot]; infer_instance
  rw [Subsingleton.elim 𝔩 ⊥, whittakerSubalgebra_bot]

private lemma iSup_dynkinPiece_le_ker_killingForm_e [CharZero K] {a : ℤ} (ha : a ≤ -3) :
    (⨆ (k : ℤ) (_ : k ≤ a), t.dynkinPiece K k) ≤ LinearMap.ker (killingForm K L e) :=
  iSup₂_le fun k hk _ hz ↦
    t.killingForm_eq_zero_of_mem_dynkinPiece (by omega : 2 + k ≠ 0) (t.e_mem_dynkinPiece K) hz

/-- On `whittakerSubalgebra t K 𝔩` for an isotropic subspace `𝔩 ≤ 𝔤(-1)`, the Whittaker
character `x ↦ κ(e, x)` vanishes on `[𝔪, 𝔪]`. -/
theorem whittakerCharacter_lie_eq_zero [CharZero K]
    {𝔩 : Submodule K (t.dynkinPiece K (-1))} (h𝔩 : t.IsIsotropicDynkinMinusOne K 𝔩) :
    ∀ x ∈ t.whittakerSubalgebra K 𝔩, ∀ y ∈ t.whittakerSubalgebra K 𝔩,
      LieAlgebra.whittakerCharacter K L e ⁅x, y⁆ = 0 := by
  intro x hx y hy
  rw [mem_whittakerSubalgebra_iff, Submodule.mem_sup] at hx hy
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hy
  rcases Submodule.mem_map.mp hx₁ with ⟨x₁', hx₁', rfl⟩
  rcases Submodule.mem_map.mp hy₁ with ⟨y₁', hy₁', rfl⟩
  simp only [Submodule.coe_subtype]
  have h11 : LieAlgebra.whittakerCharacter K L e ⁅(x₁' : L), (y₁' : L)⁆ = 0 := by
    rw [LieAlgebra.whittakerCharacter_apply, ← t.dynkinMinusOneSymplecticForm_apply x₁' y₁']
    exact h𝔩 x₁' hx₁' y₁' hy₁'
  have hk0 : ∀ {a b : ℤ} {u v : L}, a + b ≤ -3 →
      u ∈ (⨆ (i : ℤ) (_ : i ≤ a), t.dynkinPiece K i) →
      v ∈ (⨆ (i : ℤ) (_ : i ≤ b), t.dynkinPiece K i) →
      LieAlgebra.whittakerCharacter K L e ⁅u, v⁆ = 0 := fun hab hu hv ↦ by
    rw [LieAlgebra.whittakerCharacter_apply]
    exact (t.iSup_dynkinPiece_le_ker_killingForm_e K hab) (t.lie_mem_iSup_dynkinPiece_le K hu hv)
  have hx₁_le : (x₁' : L) ∈ ⨆ (i : ℤ) (_ : i ≤ -1), t.dynkinPiece K i :=
    Submodule.mem_iSup_of_mem (-1) (Submodule.mem_iSup_of_mem le_rfl x₁'.2)
  have hy₁_le : (y₁' : L) ∈ ⨆ (i : ℤ) (_ : i ≤ -1), t.dynkinPiece K i :=
    Submodule.mem_iSup_of_mem (-1) (Submodule.mem_iSup_of_mem le_rfl y₁'.2)
  have hx₂_le := (t.mem_dynkinTwoSubNil_iff K x₂).mp hx₂
  have hy₂_le := (t.mem_dynkinTwoSubNil_iff K y₂).mp hy₂
  simp only [add_lie, lie_add, map_add, h11, hk0 (by omega) hx₁_le hy₂_le,
    hk0 (by omega) hx₂_le hy₁_le, hk0 (by omega) hx₂_le hy₂_le, add_zero]

end KazhdanForm

/-! ### 4. Generalized Gelfand--Graev Modules and Finite W-Algebras of `sl₂`-Triples -/

section FiniteWAlgebraSection

variable {L : Type*} [LieRing L] {h e f : L} (t : IsSl2Triple h e f)
variable (K : Type*) [Field K] [LieAlgebra K L] (𝔩 : Submodule K (t.dynkinPiece K (-1)))

/-- The Whittaker left ideal `I_χ` in `U(L)` attached to an `sl₂`-triple `t` and a subspace
`𝔩 ≤ 𝔤(-1)`. -/
noncomputable abbrev whittakerLeftIdeal :
    Submodule (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L) :=
  LieAlgebra.whittakerLeftIdeal K L (t.whittakerSubalgebra K 𝔩)
    (LieAlgebra.whittakerCharacter K L e)

/-- The generalized Gelfand--Graev module `Q_χ = U(L) ⧸ I_χ` attached to an `sl₂`-triple `t`
and a subspace `𝔩 ≤ 𝔤(-1)`. -/
noncomputable abbrev GelfandGraevModule : Type _ :=
  LieAlgebra.WhittakerModule K L (t.whittakerSubalgebra K 𝔩)
    (LieAlgebra.whittakerCharacter K L e)

/-- The Whittaker invariants submodule `Wh_χ(M)` of a `U(L)`-module `M` for an `sl₂`-triple. -/
noncomputable abbrev whittakerInvariants (M : Type*) [AddCommGroup M]
    [Module (UniversalEnvelopingAlgebra K L) M] [Module K M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) M] : Submodule K M :=
  LieAlgebra.whittakerInvariants K L (t.whittakerSubalgebra K 𝔩)
    (LieAlgebra.whittakerCharacter K L e) M

/-- The finite W-algebra `W(L, e) = End_{U(L)}(Q_χ)ᵐᵒᵖ` attached to an `sl₂`-triple `t` and a
subspace `𝔩 ≤ 𝔤(-1)`. -/
noncomputable abbrev FiniteWAlgebra : Type _ :=
  LieAlgebra.WhittakerAlgebra K L (t.whittakerSubalgebra K 𝔩) (LieAlgebra.whittakerCharacter K L e)

/-- The canonical `K`-linear equivalence `W(L, e) ≃ₗ[K] Wh_χ(Q_χ)` sending `w ↦ w.unop [1]`. -/
noncomputable def finiteWAlgebraEquivWhittakerInvariants :
    t.FiniteWAlgebra K 𝔩 ≃ₗ[K] t.whittakerInvariants K 𝔩 (t.GelfandGraevModule K 𝔩) :=
  LieAlgebra.whittakerAlgebraEquivInvariants K L (t.whittakerSubalgebra K 𝔩)
    (LieAlgebra.whittakerCharacter K L e)

/-- The canonical `K`-algebra homomorphism `Z(U(L)) →ₐ[K] W(L, e)` from the center of `U(L)`
to the finite W-algebra. -/
noncomputable def centerToFiniteWAlgebra :
    Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] t.FiniteWAlgebra K 𝔩 :=
  LieAlgebra.centerToWhittakerAlgebra K L (t.whittakerSubalgebra K 𝔩)
    (LieAlgebra.whittakerCharacter K L e)

/-- Under `centerToFiniteWAlgebra`, a central element `z ∈ Z(U(L))` maps `[1]` to `[z]`. -/
@[simp, grind =]
theorem centerToFiniteWAlgebra_apply_generator
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) :
    (t.centerToFiniteWAlgebra K 𝔩 z).unop (LieAlgebra.whittakerGenerator K L
        (t.whittakerSubalgebra K 𝔩) (LieAlgebra.whittakerCharacter K L e)) =
      Submodule.Quotient.mk z.1 :=
  LieAlgebra.centerToWhittakerAlgebra_apply_generator K L _ _ z

/-- The Skryabin left `W(L, e)`-action `W(L, e) →ₐ[K] End_K(Wh_χ(M))`. -/
noncomputable def finiteWAlgebraAction (M : Type*) [AddCommGroup M]
    [Module (UniversalEnvelopingAlgebra K L) M] [Module K M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) M] :
    t.FiniteWAlgebra K 𝔩 →ₐ[K] Module.End K (t.whittakerInvariants K 𝔩 M) :=
  LieAlgebra.whittakerInvariantsAction K L (t.whittakerSubalgebra K 𝔩)
    (LieAlgebra.whittakerCharacter K L e) M

/-- The Skryabin left `W(L, e)`-module structure on `Wh_χ(M)`. -/
@[instance_reducible]
noncomputable def finiteWAlgebraModule (M : Type*) [AddCommGroup M]
    [Module (UniversalEnvelopingAlgebra K L) M] [Module K M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) M] :
    Module (t.FiniteWAlgebra K 𝔩) (t.whittakerInvariants K 𝔩 M) :=
  LieAlgebra.whittakerInvariantsModule K L (t.whittakerSubalgebra K 𝔩)
    (LieAlgebra.whittakerCharacter K L e) M

/-- PBW non-triviality: `1 ∉ I_χ` for every `sl₂`-triple and isotropic `𝔩 ≤ 𝔤(-1)`. -/
theorem one_notMem_whittakerLeftIdeal [CharZero K] (h𝔩 : t.IsIsotropicDynkinMinusOne K 𝔩) :
    (1 : UniversalEnvelopingAlgebra K L) ∉ t.whittakerLeftIdeal K 𝔩 :=
  LieAlgebra.one_notMem_whittakerLeftIdeal (t.whittakerCharacter_lie_eq_zero K h𝔩)

/-- The generalized Gelfand--Graev module `Q_χ` of any `sl₂`-triple and isotropic `𝔩 ≤ 𝔤(-1)`
is non-trivial. -/
theorem nontrivial_gelfandGraevModule [CharZero K] (h𝔩 : t.IsIsotropicDynkinMinusOne K 𝔩) :
    Nontrivial (t.GelfandGraevModule K 𝔩) :=
  LieAlgebra.nontrivial_whittakerModule (t.whittakerCharacter_lie_eq_zero K h𝔩)

/-- The finite W-algebra `W(L, e)` of any `sl₂`-triple and isotropic `𝔩 ≤ 𝔤(-1)` is
non-trivial. -/
theorem nontrivial_finiteWAlgebra [CharZero K] (h𝔩 : t.IsIsotropicDynkinMinusOne K 𝔩) :
    Nontrivial (t.FiniteWAlgebra K 𝔩) :=
  LieAlgebra.nontrivial_whittakerAlgebra (t.whittakerCharacter_lie_eq_zero K h𝔩)

end FiniteWAlgebraSection

/-! ### 5. Concrete Witness on `sl₂(ℚ)` -/

section SlFinTwoWitness

/-- On `𝔰𝔩₂(ℚ)`, the Killing pairing on the standard raising and lowering elements is
`κ(e, f) = 4`. -/
theorem killingForm_slFinTwoSingle_e_f :
    killingForm ℚ (SpecialLinear.sl (Fin 2) ℚ)
      (SpecialLinear.single 0 1 zero_ne_one 1)
      (SpecialLinear.single 1 0 one_ne_zero 1) = 4 := by
  simpa [TauCeti.slFinTwoBasis_zero, TauCeti.slFinTwoBasis_one] using
    TauCeti.killingForm_slFinTwoBasis (R := ℚ) 0 1

/-- The trivial subspace `⊥ ≤ 𝔤(-1)` is Lagrangian for the standard `sl₂`-triple in
`𝔰𝔩₂(ℚ)`. -/
theorem isLagrangian_slFinTwoSingle_bot :
    (TauCeti.isSl2Triple_single (R := ℚ)
      (zero_ne_one : (0 : Fin 2) ≠ 1)).IsLagrangianDynkinMinusOne ℚ ⊥ :=
  (TauCeti.isSl2Triple_single (R := ℚ) (zero_ne_one : (0 : Fin 2) ≠ 1)).isLagrangian_bot_of_isEven
    ℚ isEven_slFinTwoSingle

/-- For the standard `sl₂`-triple in `𝔰𝔩₂(ℚ)`, the Whittaker subalgebra is `ℚ · f`. -/
theorem whittakerSubalgebra_slFinTwoSingle_bot :
    ((TauCeti.isSl2Triple_single (R := ℚ)
        (zero_ne_one : (0 : Fin 2) ≠ 1)).whittakerSubalgebra ℚ ⊥ :
      Submodule ℚ (SpecialLinear.sl (Fin 2) ℚ)) =
      Submodule.span ℚ {SpecialLinear.single 1 0 one_ne_zero 1} := by
  let t := TauCeti.isSl2Triple_single (R := ℚ) (zero_ne_one : (0 : Fin 2) ≠ 1)
  change (t.whittakerSubalgebra ℚ ⊥ : Submodule ℚ (SpecialLinear.sl (Fin 2) ℚ)) = _
  rw [whittakerSubalgebra_bot, dynkinTwoSubNil_toSubmodule]
  refine le_antisymm (iSup₂_le fun i hi x hx ↦ ?_) ?_
  · have hbr := (t.mem_dynkinPiece_iff (K := ℚ)).mp hx
    have hlhs : ⁅SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℚ), x⁆ =
        (x.val 0 1 * 2) • SpecialLinear.single 0 1 zero_ne_one 1 -
          (x.val 1 0 * 2) • SpecialLinear.single 1 0 one_ne_zero 1 := by
      conv_lhs =>
        rw [TauCeti.eq_smul_single_add_smul_single_add_smul_singleSubSingle x zero_ne_one]
      simp only [lie_add, lie_smul, ← TauCeti.slFinTwoBasis_zero, ← TauCeti.slFinTwoBasis_one,
        ← TauCeti.slFinTwoBasis_two, TauCeti.lie_slFinTwoBasis_two_zero,
        TauCeti.lie_slFinTwoBasis_two_one, lie_self, smul_zero, add_zero, smul_neg, smul_smul,
        ← sub_eq_add_neg]
    rw [hlhs] at hbr
    have h00 := congrArg (fun A : SpecialLinear.sl (Fin 2) ℚ ↦ A.val 0 0) hbr
    have h01 := congrArg (fun A : SpecialLinear.sl (Fin 2) ℚ ↦ A.val 0 1) hbr
    have hx00 : x.val 0 0 = 0 := by
      have hi0 : (i : ℚ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
      simpa [SpecialLinear.val_single, hi0] using h00
    have hx01 : x.val 0 1 = 0 := by
      have hiQ : (i : ℚ) ≤ -2 := by exact_mod_cast hi
      have h01' : x.val 0 1 * 2 = (i : ℚ) * x.val 0 1 := by
        simpa [SpecialLinear.val_single] using h01
      nlinarith
    have hxf : x = x.val 1 0 • SpecialLinear.single (R := ℚ) 1 0 one_ne_zero 1 := by
      conv_lhs =>
        rw [TauCeti.eq_smul_single_add_smul_single_add_smul_singleSubSingle x zero_ne_one]
      rw [hx01, hx00, zero_smul, zero_smul, zero_add, add_zero]
    rw [hxf]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.mem_iSup_of_mem (-2) (Submodule.mem_iSup_of_mem le_rfl (t.f_mem_dynkinPiece ℚ))

/-- The Whittaker subalgebra of the standard `sl₂`-triple in `𝔰𝔩₂(ℚ)` is one-dimensional. -/
theorem finrank_whittakerSubalgebra_slFinTwoSingle_bot :
    finrank ℚ ((TauCeti.isSl2Triple_single (R := ℚ)
      (zero_ne_one : (0 : Fin 2) ≠ 1)).whittakerSubalgebra ℚ ⊥) = 1 := by
  have hf0 : (SpecialLinear.single (R := ℚ) 1 0 one_ne_zero 1 :
      SpecialLinear.sl (Fin 2) ℚ) ≠ 0 :=
    fun h ↦ by simpa using congrArg (fun A : SpecialLinear.sl (Fin 2) ℚ ↦ A.val 1 0) h
  let t := TauCeti.isSl2Triple_single (R := ℚ) (zero_ne_one : (0 : Fin 2) ≠ 1)
  change finrank ℚ (t.whittakerSubalgebra ℚ ⊥ : Submodule ℚ (SpecialLinear.sl (Fin 2) ℚ)) = 1
  rw [whittakerSubalgebra_slFinTwoSingle_bot, finrank_span_singleton hf0]

/-- The Gelfand--Graev module of the standard `sl₂`-triple in `𝔰𝔩₂(ℚ)` is non-trivial. -/
theorem nontrivial_gelfandGraevModule_slFinTwoSingle :
    Nontrivial ((TauCeti.isSl2Triple_single (R := ℚ)
      (zero_ne_one : (0 : Fin 2) ≠ 1)).GelfandGraevModule ℚ ⊥) :=
  nontrivial_gelfandGraevModule _ ℚ ⊥ (bot_isIsotropicDynkinMinusOne _ ℚ)

/-- The finite W-algebra of the standard `sl₂`-triple in `𝔰𝔩₂(ℚ)` is non-trivial. -/
theorem nontrivial_finiteWAlgebra_slFinTwoSingle :
    Nontrivial ((TauCeti.isSl2Triple_single (R := ℚ)
      (zero_ne_one : (0 : Fin 2) ≠ 1)).FiniteWAlgebra ℚ ⊥) :=
  nontrivial_finiteWAlgebra _ ℚ ⊥ (bot_isIsotropicDynkinMinusOne _ ℚ)

private def slTwoCompl : Submodule ℚ (SpecialLinear.sl (Fin 2) ℚ) :=
  Submodule.span ℚ {SpecialLinear.single 0 1 zero_ne_one 1, SpecialLinear.singleSubSingle 0 1 1}

private lemma isCompl_slTwoCompl :
    IsCompl slTwoCompl
      (((TauCeti.isSl2Triple_single (R := ℚ)
        (zero_ne_one : (0 : Fin 2) ≠ 1)).whittakerSubalgebra ℚ ⊥ :
        LieSubalgebra ℚ (SpecialLinear.sl (Fin 2) ℚ)) :
        Submodule ℚ (SpecialLinear.sl (Fin 2) ℚ)) := by
  rw [whittakerSubalgebra_slFinTwoSingle_bot]
  refine ⟨Submodule.disjoint_def.mpr fun x hxC hxf ↦ ?_, ?_⟩
  · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hxC
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hxf
    have h10 : d = 0 := by
      simpa [SpecialLinear.val_single, SpecialLinear.val_singleSubSingle] using
        congrArg (fun A : SpecialLinear.sl (Fin 2) ℚ ↦ A.val 1 0) hd
    rw [← hd, h10, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]; intro x _
    rw [TauCeti.eq_smul_single_add_smul_single_add_smul_singleSubSingle x zero_ne_one,
      add_right_comm]
    refine Submodule.add_mem_sup (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))

private noncomputable def slTwoComplBasis : Module.Basis (Fin 2) ℚ slTwoCompl :=
  let v : Fin 2 → slTwoCompl :=
    ![⟨SpecialLinear.single 0 1 zero_ne_one 1, Submodule.subset_span (Set.mem_insert _ _)⟩,
      ⟨SpecialLinear.singleSubSingle 0 1 1, Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩]
  Module.Basis.mk (v := v)
    (by
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have hsum : g 0 • (v 0 : SpecialLinear.sl (Fin 2) ℚ) +
          g 1 • (v 1 : SpecialLinear.sl (Fin 2) ℚ) = 0 := by
        simpa [Fin.sum_univ_two] using congrArg Subtype.val hg
      have h01 : g 0 = 0 := by
        simpa [v, SpecialLinear.val_single, SpecialLinear.val_singleSubSingle] using
          congrArg (fun A : SpecialLinear.sl (Fin 2) ℚ ↦ A.val 0 1) hsum
      have h00 : g 1 = 0 := by
        simpa [v, SpecialLinear.val_single, SpecialLinear.val_singleSubSingle] using
          congrArg (fun A : SpecialLinear.sl (Fin 2) ℚ ↦ A.val 0 0) hsum
      fin_cases i <;> assumption)
    (by
      rintro ⟨x, hx⟩ _; obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hx
      rw [show (⟨x, hx⟩ : slTwoCompl) = a • v 0 + b • v 1 from Subtype.ext hab.symm]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))

private lemma slTwoComplBasis_zero : (slTwoComplBasis 0 : SpecialLinear.sl (Fin 2) ℚ) =
    SpecialLinear.single 0 1 zero_ne_one 1 := by
  rw [slTwoComplBasis, Module.Basis.mk_apply]; rfl

private lemma slTwoComplBasis_one : (slTwoComplBasis 1 : SpecialLinear.sl (Fin 2) ℚ) =
    SpecialLinear.singleSubSingle 0 1 1 := by
  rw [slTwoComplBasis, Module.Basis.mk_apply]; rfl

private noncomputable def slTwoWhitBasis :
    Module.Basis (Fin 1) ℚ ((TauCeti.isSl2Triple_single (R := ℚ)
      (zero_ne_one : (0 : Fin 2) ≠ 1)).whittakerSubalgebra ℚ ⊥) :=
  let 𝔪 := (TauCeti.isSl2Triple_single (R := ℚ)
    (zero_ne_one : (0 : Fin 2) ≠ 1)).whittakerSubalgebra ℚ ⊥
  let hf : SpecialLinear.single (R := ℚ) 1 0 one_ne_zero 1 ∈ 𝔪 := by
    rw [← LieSubalgebra.mem_toSubmodule, whittakerSubalgebra_slFinTwoSingle_bot]
    exact Submodule.subset_span rfl
  let v : Fin 1 → 𝔪 := fun _ ↦ ⟨SpecialLinear.single 1 0 one_ne_zero 1, hf⟩
  Module.Basis.mk (v := v)
    (by
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have h10 : g 0 = 0 := by
        simpa [v, SpecialLinear.val_single] using
          congrArg (fun m : 𝔪 ↦ (m : SpecialLinear.sl (Fin 2) ℚ).val 1 0) hg
      rw [Fin.eq_zero i]; exact h10)
    (by
      rintro ⟨x, hx⟩ _
      rw [← LieSubalgebra.mem_toSubmodule, whittakerSubalgebra_slFinTwoSingle_bot,
        Submodule.mem_span_singleton] at hx
      obtain ⟨a, ha⟩ := hx
      rw [show (⟨x, hx⟩ : 𝔪) = a • v 0 from Subtype.ext ha.symm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))

private lemma slTwo_eight_casimir :
    (8 : ℚ) • TauCeti.casimirElement ℚ (SpecialLinear.sl (Fin 2) ℚ) =
      (4 : ℚ) • (UniversalEnvelopingAlgebra.ι ℚ (SpecialLinear.single 0 1 zero_ne_one 1) *
          UniversalEnvelopingAlgebra.ι ℚ (SpecialLinear.single 1 0 one_ne_zero 1)) -
        (2 : ℚ) • UniversalEnvelopingAlgebra.ι ℚ (SpecialLinear.singleSubSingle 0 1 1) +
        UniversalEnvelopingAlgebra.ι ℚ (SpecialLinear.singleSubSingle 0 1 1) *
          UniversalEnvelopingAlgebra.ι ℚ (SpecialLinear.singleSubSingle 0 1 1) := by
  rw [← TauCeti.slTwoOmega_eq_smul_casimirElement, TauCeti.slTwoOmega_def]
  let _ : LieRing (UniversalEnvelopingAlgebra ℚ (SpecialLinear.sl (Fin 2) ℚ)) :=
    LieRing.ofAssociativeRing
  let _ : LieAlgebra ℚ (UniversalEnvelopingAlgebra ℚ (SpecialLinear.sl (Fin 2) ℚ)) :=
    LieAlgebra.ofAssociativeAlgebra
  have hlie : UniversalEnvelopingAlgebra.ι ℚ (TauCeti.slFinTwoBasis ℚ 0) *
        UniversalEnvelopingAlgebra.ι ℚ (TauCeti.slFinTwoBasis ℚ 1) -
      UniversalEnvelopingAlgebra.ι ℚ (TauCeti.slFinTwoBasis ℚ 1) *
        UniversalEnvelopingAlgebra.ι ℚ (TauCeti.slFinTwoBasis ℚ 0) =
      UniversalEnvelopingAlgebra.ι ℚ (TauCeti.slFinTwoBasis ℚ 2) := by
    rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, TauCeti.lie_slFinTwoBasis_zero_one]
  rw [show UniversalEnvelopingAlgebra.ι ℚ (TauCeti.slFinTwoBasis ℚ 1) *
      UniversalEnvelopingAlgebra.ι ℚ (TauCeti.slFinTwoBasis ℚ 0) =
      UniversalEnvelopingAlgebra.ι ℚ (TauCeti.slFinTwoBasis ℚ 0) *
        UniversalEnvelopingAlgebra.ι ℚ (TauCeti.slFinTwoBasis ℚ 1) -
      UniversalEnvelopingAlgebra.ι ℚ (TauCeti.slFinTwoBasis ℚ 2) by rw [← hlie]; noncomm_ring,
    smul_sub, TauCeti.slFinTwoBasis_zero, TauCeti.slFinTwoBasis_one, TauCeti.slFinTwoBasis_two]
  module

open TauCeti.UniversalEnvelopingAlgebra (pbwMonomial pbwMonomial_cons pbwMonomial_nil) in
private lemma whittakerPBWMap_eight_casimir :
    LieAlgebra.whittakerPBWMap
        ((TauCeti.isSl2Triple_single (R := ℚ)
          (zero_ne_one : (0 : Fin 2) ≠ 1)).whittakerCharacter_lie_eq_zero ℚ
          (bot_isIsotropicDynkinMinusOne _ ℚ))
        isCompl_slTwoCompl slTwoComplBasis slTwoWhitBasis
        ((8 : ℚ) • TauCeti.casimirElement ℚ (SpecialLinear.sl (Fin 2) ℚ)) =
      Finsupp.single (Finsupp.single (0 : Fin 2) 1) 16 -
        Finsupp.single (Finsupp.single (1 : Fin 2) 1) 2 +
        Finsupp.single (Finsupp.single (1 : Fin 2) 2) 1 := by
  have he_mon : UniversalEnvelopingAlgebra.ι ℚ
      (SpecialLinear.single (R := ℚ) 0 1 zero_ne_one 1) =
      pbwMonomial ℚ (SpecialLinear.sl (Fin 2) ℚ) (Subtype.val ∘ slTwoComplBasis)
        ((Finsupp.single (0 : Fin 2) 1).toMultiset.sort (· ≤ ·)) := by
    rw [Finsupp.toMultiset_single, one_nsmul, Multiset.sort_singleton, pbwMonomial_cons,
      pbwMonomial_nil, mul_one, Function.comp_apply, slTwoComplBasis_zero]
  have hh_mon : UniversalEnvelopingAlgebra.ι ℚ (SpecialLinear.singleSubSingle (R := ℚ) 0 1 1) =
      pbwMonomial ℚ (SpecialLinear.sl (Fin 2) ℚ) (Subtype.val ∘ slTwoComplBasis)
        ((Finsupp.single (1 : Fin 2) 1).toMultiset.sort (· ≤ ·)) := by
    rw [Finsupp.toMultiset_single, one_nsmul, Multiset.sort_singleton, pbwMonomial_cons,
      pbwMonomial_nil, mul_one, Function.comp_apply, slTwoComplBasis_one]
  have hhh_mon : UniversalEnvelopingAlgebra.ι ℚ (SpecialLinear.singleSubSingle (R := ℚ) 0 1 1) *
        UniversalEnvelopingAlgebra.ι ℚ (SpecialLinear.singleSubSingle (R := ℚ) 0 1 1) =
      pbwMonomial ℚ (SpecialLinear.sl (Fin 2) ℚ) (Subtype.val ∘ slTwoComplBasis)
        ((Finsupp.single (1 : Fin 2) 2).toMultiset.sort (· ≤ ·)) := by
    rw [Finsupp.toMultiset_single, two_nsmul, Multiset.singleton_add,
      Multiset.sort_cons 1 {1} (· ≤ ·)
        (fun b hb ↦ by simp only [Multiset.mem_singleton] at hb; simp [hb]),
      Multiset.sort_singleton, pbwMonomial_cons, pbwMonomial_cons, pbwMonomial_nil, mul_one,
      Function.comp_apply, slTwoComplBasis_one]
  let 𝔪 := (TauCeti.isSl2Triple_single (R := ℚ)
    (zero_ne_one : (0 : Fin 2) ≠ 1)).whittakerSubalgebra ℚ ⊥
  have hfM : SpecialLinear.single (R := ℚ) 1 0 one_ne_zero 1 ∈ 𝔪 := by
    rw [← LieSubalgebra.mem_toSubmodule, whittakerSubalgebra_slFinTwoSingle_bot]
    exact Submodule.subset_span rfl
  have hf_map : (UniversalEnvelopingAlgebra.ι ℚ (SpecialLinear.single (R := ℚ) 1 0 one_ne_zero 1 :
      SpecialLinear.sl (Fin 2) ℚ)) = TauCeti.UniversalEnvelopingAlgebra.map ℚ 𝔪.incl
        (UniversalEnvelopingAlgebra.ι ℚ ⟨_, hfM⟩) :=
    (TauCeti.UniversalEnvelopingAlgebra.map_ι ℚ 𝔪.incl ⟨_, hfM⟩).symm
  rw [slTwo_eight_casimir, map_add, map_sub, map_smul, map_smul, hf_map,
    LieAlgebra.whittakerPBWMap_mul_map, he_mon, hhh_mon, hh_mon,
    LieAlgebra.whittakerPBWMap_pbwMonomial, LieAlgebra.whittakerPBWMap_pbwMonomial,
    LieAlgebra.whittakerPBWMap_pbwMonomial, LieAlgebra.whittakerCharacterLift_ι,
    LieAlgebra.whittakerCharacter_apply, killingForm_slFinTwoSingle_e_f,
    Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single]
  norm_num

/-- The image of the quadratic Casimir element `Ω ∈ Z(U(𝔰𝔩₂(ℚ)))` in `W(𝔰𝔩₂(ℚ), e)` is
non-scalar. -/
theorem casimir_nonScalar_finiteWAlgebra_slFinTwoSingle (c : ℚ) :
    (TauCeti.isSl2Triple_single (R := ℚ) (zero_ne_one : (0 : Fin 2) ≠ 1)).centerToFiniteWAlgebra
        ℚ ⊥
        ⟨TauCeti.casimirElement ℚ (SpecialLinear.sl (Fin 2) ℚ),
          TauCeti.casimirElement_mem_center ℚ (SpecialLinear.sl (Fin 2) ℚ)⟩ ≠
      algebraMap ℚ
        ((TauCeti.isSl2Triple_single (R := ℚ) (zero_ne_one : (0 : Fin 2) ≠ 1)).FiniteWAlgebra
          ℚ ⊥) c := by
  intro hceq
  let t := TauCeti.isSl2Triple_single (R := ℚ) (zero_ne_one : (0 : Fin 2) ≠ 1)
  have hgen := congrArg (fun w : t.FiniteWAlgebra ℚ ⊥ ↦
    w.unop (LieAlgebra.whittakerGenerator ℚ (SpecialLinear.sl (Fin 2) ℚ)
      (t.whittakerSubalgebra ℚ ⊥) (LieAlgebra.whittakerCharacter ℚ (SpecialLinear.sl (Fin 2) ℚ)
        (SpecialLinear.single 0 1 zero_ne_one 1)))) hceq
  rw [centerToFiniteWAlgebra_apply_generator, Algebra.algebraMap_eq_smul_one,
    MulOpposite.unop_smul, MulOpposite.unop_one, LinearMap.smul_apply, one_apply_eq_self,
    ← algebraMap_smul (UniversalEnvelopingAlgebra ℚ (SpecialLinear.sl (Fin 2) ℚ)),
    LieAlgebra.whittakerGenerator_def, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one] at hgen
  have hpbw_eq := congrArg (fun x ↦ (8 : ℚ) • LieAlgebra.whittakerModulePBWEquiv
    (t.whittakerCharacter_lie_eq_zero ℚ (bot_isIsotropicDynkinMinusOne _ ℚ))
    isCompl_slTwoCompl slTwoComplBasis slTwoWhitBasis x) hgen
  rw [LieAlgebra.whittakerModulePBWEquiv_mk, LieAlgebra.whittakerModulePBWEquiv_mk,
    ← map_smul, whittakerPBWMap_eight_casimir, Algebra.algebraMap_eq_smul_one, map_smul,
    LieAlgebra.whittakerPBWMap_one, Finsupp.smul_single, Finsupp.smul_single] at hpbw_eq
  have heval := congrArg (fun g : (Fin 2 →₀ ℕ) →₀ ℚ ↦ g (Finsupp.single 0 1)) hpbw_eq
  have h01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 :=
    fun hne ↦ by simpa using congrArg (fun g : Fin 2 →₀ ℕ ↦ g 0) hne
  have h02 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 2 :=
    fun hne ↦ by simpa using congrArg (fun g : Fin 2 →₀ ℕ ↦ g 0) hne
  have h00 : Finsupp.single (0 : Fin 2) 1 ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  rw [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne h01, Finsupp.single_eq_of_ne h02,
    Finsupp.single_eq_of_ne h00] at heval
  norm_num at heval

end SlFinTwoWitness
end IsSl2Triple
