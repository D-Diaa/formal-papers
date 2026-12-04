module

public import PaperLib.Order.Dimension.Deviation
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import Mathlib.RingTheory.Artinian.Module

/-!
# Left Krull Dimension of Modules and Rings

This module develops the Gabriel–Rentschler / Gordon–Robson noncommutative Krull dimension of left
modules and rings directly on top of the order-theoretic deviation API in
`PaperLib.Order.Dimension.Deviation`. For a ring `R` and a left `R`-module `M`, the Krull
dimension `Module.krullDim R M` is defined as `PaperLib.Order.deviation (Submodule R M)` in
`WithBot (WithTop Ordinal.{v})`, and the left Krull dimension `Ring.leftKrullDim R` is
`Module.krullDim R R` in `WithBot (WithTop Ordinal.{u})`.

## Main declarations

* `Module.HasKrullDim`, `Module.krullDim`, `Ring.HasLeftKrullDim`, `Ring.leftKrullDim`:
  existence predicates and `WithBot (WithTop Ordinal)`-valued Gabriel–Rentschler / Gordon–Robson
  Krull dimensions of left modules and rings, together with `_def` / `_iff` APIs, subsingleton
  (`⊥`), non-existence (`⊤`), Artinian (`≤ 0`, `= 0`), `Module.zero_le_krullDim_of_nontrivial`, and
  nontrivial ordinal-value characterizations.
* `LinearEquiv.hasKrullDim_iff`, `LinearEquiv.krullDim_eq`, `RingEquiv.hasLeftKrullDim_iff`,
  `RingEquiv.leftKrullDim_eq`: invariance under semilinear equivalences and ring equivalences.
* `Submodule.krullDim_eq_intervalDeviation_bot`,
  `Submodule.krullDim_quotient_eq_intervalDeviation_top`, `Submodule.krullDim_eq_max_quotient`,
  `Submodule.hasKrullDim_iff_and_quotient`, `Submodule.hasKrullDim`, `Submodule.krullDim_le`,
  `Submodule.hasKrullDim_quotient`, `Submodule.krullDim_quotient_le`: interval-deviation bridges
  and modular splitting for submodules and quotients.
* `Module.krullDim_le_of_injective`, `Module.HasKrullDim.of_injective`,
  `Module.krullDim_le_of_surjective`, `Module.HasKrullDim.of_surjective`,
  `Module.krullDim_eq_max_of_exact`, `Module.hasKrullDim_iff_of_exact`: monotonicity and exact
  sequence calculus.
* `Module.krullDim_le_restrictScalars`, `Module.HasKrullDim.of_restrictScalars`,
  `Module.krullDim_le_subring`, `Module.HasKrullDim.of_subring`,
  `Submodule.orderIsoOfRingHomSurjective`, `Submodule.restrictScalarsOrderIsoOfSurjective`,
  `Module.krullDim_eq_of_ringHom_surjective`, `Module.hasKrullDim_iff_of_ringHom_surjective`,
  `Module.krullDim_compHom_of_surjective`, `Module.hasKrullDim_compHom_iff_of_surjective`,
  `Module.krullDim_restrictScalars_eq_of_surjective`,
  `Module.hasKrullDim_restrictScalars_iff_of_surjective`,
  `Ring.leftKrullDim_le_of_surjective`, `Ring.HasLeftKrullDim.of_surjective`,
  `Ring.leftKrullDim_quotient_eq_module_krullDim`, `Ring.leftKrullDim_quotient_le`,
  `Ring.HasLeftKrullDim.quotient`: scalar restriction, subring bounds, surjective ring
  homomorphisms, and two-sided ideal quotients.
* `Module.hasKrullDim_of_isNoetherian`, `Ring.hasLeftKrullDim_of_isNoetherianRing`: Gabriel's
  theorem that every Noetherian left module and every left Noetherian ring has Krull dimension.
* `Ring.krullDim_quotient_span_singleton_lt`,
  `Ring.krullDim_quotient_span_singleton_le_of_eq_succ`,
  `Ring.krullDim_quotient_lt_of_mem_nonZeroDivisorsRight`,
  `Ring.leftKrullDim_quotient_lt_of_mem_nonZeroDivisorsRight`: strict Krull-dimension drop modulo
  a right non-zero-divisor and its successor-ordinal and quotient-ideal refinements.
* `Ring.leftKrullDim_punit`, `Ring.hasLeftKrullDim_punit`, `Ring.leftKrullDim_of_divisionRing`,
  `Ring.hasLeftKrullDim_of_divisionRing`, `Ring.leftKrullDim_rat`, `Ring.hasLeftKrullDim_rat`,
  `Ring.leftKrullDim_int`, `Ring.hasLeftKrullDim_int`,
  `Ring.not_hasLeftKrullDim_mvPolynomial_nat`, `Ring.leftKrullDim_mvPolynomial_nat`: concrete
  witnesses realizing `⊥`, `0`, `1`, and `⊤`.
-/

@[expose] public section

universe u u' v v₁ v₂ v₃ w

/-! ### Definitions and Basic Characterizations -/

namespace Module

/-- Predicate asserting that a left `R`-module `M` has Gabriel–Rentschler / Gordon–Robson Krull
dimension, defined as the existence of ordinal deviation on `Submodule R M`. -/
def HasKrullDim (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  PaperLib.Order.HasDeviation (Submodule R M)

/-- The Gabriel–Rentschler / Gordon–Robson Krull dimension of a left `R`-module `M`, defined as
`PaperLib.Order.deviation (Submodule R M)` in `WithBot (WithTop Ordinal.{v})`. It takes value `⊥`
when `M` is subsingleton, the least ordinal deviation of `Submodule R M` when `M` has Krull
dimension, and `⊤` otherwise. -/
noncomputable def krullDim (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] :
    WithBot (WithTop Ordinal.{v}) :=
  PaperLib.Order.deviation (Submodule R M)

section BasicAPI

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- Definitional equation for `Module.HasKrullDim`. -/
theorem hasKrullDim_def : HasKrullDim R M = PaperLib.Order.HasDeviation (Submodule R M) := rfl

/-- Unfolding characterization of `Module.HasKrullDim`. -/
@[grind =]
theorem hasKrullDim_iff : HasKrullDim R M ↔ PaperLib.Order.HasDeviation (Submodule R M) := Iff.rfl

/-- Definitional equation for `Module.krullDim`. -/
theorem krullDim_def : krullDim R M = PaperLib.Order.deviation (Submodule R M) := rfl

/-- A left `R`-module `M` has Krull dimension `⊥` if and only if `M` is subsingleton. -/
@[simp, grind =]
theorem krullDim_eq_bot_iff : krullDim R M = ⊥ ↔ Subsingleton M := by
  rw [krullDim_def, PaperLib.Order.deviation_eq_bot_iff, ← Submodule.subsingleton_iff R,
    ← subsingleton_iff_bot_eq_top]
  refine ⟨fun h ↦ eq_of_le_of_not_lt bot_le (h ⊥ ⊤), fun h A B hlt ↦ ?_⟩
  have hsub : Subsingleton (Submodule R M) := subsingleton_iff_bot_eq_top.mp h
  exact lt_irrefl A ((Subsingleton.elim A B) ▸ hlt)

/-- Every subsingleton left `R`-module has Krull dimension `⊥`. -/
@[simp]
theorem krullDim_of_subsingleton [Subsingleton M] : krullDim R M = ⊥ :=
  krullDim_eq_bot_iff.mpr inferInstance

/-- `Module.krullDim R M = ⊤` if and only if `M` does not have Krull dimension. -/
@[simp, grind =]
theorem krullDim_eq_top_iff : krullDim R M = ⊤ ↔ ¬ HasKrullDim R M := by
  rw [krullDim_def, hasKrullDim_iff, PaperLib.Order.deviation_eq_top_iff]

/-- A left `R`-module `M` has Krull dimension if and only if `Module.krullDim R M ≠ ⊤`. -/
theorem hasKrullDim_iff_krullDim_ne_top : HasKrullDim R M ↔ krullDim R M ≠ ⊤ := by
  rw [hasKrullDim_iff, krullDim_def, PaperLib.Order.deviation_ne_top_iff]

/-- A left `R`-module `M` has Krull dimension at most `0` if and only if `M` is Artinian. -/
theorem krullDim_le_zero_iff_isArtinian : krullDim R M ≤ 0 ↔ IsArtinian R M := by
  rw [krullDim_def, ← WithBot.coe_zero, ← WithTop.coe_zero, PaperLib.Order.deviation_le_coe_iff,
    WithBot.coe_zero, PaperLib.Order.hasDeviationLe_zero_iff_wellFoundedLT]

/-- Every Artinian left `R`-module has Krull dimension. -/
theorem hasKrullDim_of_isArtinian [IsArtinian R M] : HasKrullDim R M := by
  rw [hasKrullDim_iff_krullDim_ne_top]
  intro htop
  have hle : (⊤ : WithBot (WithTop Ordinal.{v})) ≤ 0 :=
    htop ▸ krullDim_le_zero_iff_isArtinian.mpr inferInstance
  exact (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top (0 : Ordinal.{v}))).not_ge hle

/-- A left `R`-module `M` has Krull dimension `0` if and only if `M` is nontrivial and Artinian. -/
theorem krullDim_eq_zero_iff_nontrivial_and_isArtinian :
    krullDim R M = 0 ↔ Nontrivial M ∧ IsArtinian R M := by
  constructor
  · intro h
    refine ⟨not_subsingleton_iff_nontrivial.mp fun hsub ↦ ?_,
      krullDim_le_zero_iff_isArtinian.mp h.le⟩
    exact WithBot.coe_ne_bot (h.symm.trans (krullDim_eq_bot_iff.mpr hsub))
  · rintro ⟨hnt, hart⟩
    rw [krullDim_def]
    have : Nontrivial (Submodule R M) :=
      not_subsingleton_iff_nontrivial.mp fun hsub ↦
        not_subsingleton M ((Submodule.subsingleton_iff R).mp hsub)
    exact PaperLib.Order.deviation_eq_zero_of_wellFoundedLT ⟨⊥, ⊤, bot_lt_top⟩

/-- Every nontrivial left `R`-module has Krull dimension at least `0`. -/
theorem zero_le_krullDim_of_nontrivial [Nontrivial M] : 0 ≤ krullDim R M := by
  cases hval : krullDim R M with
  | bot => exact False.elim (not_subsingleton M (krullDim_eq_bot_iff.mp hval))
  | coe x =>
    cases x with
    | top => exact le_top
    | coe α => exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr bot_le)

/-- Every nontrivial left `R`-module with Krull dimension has Krull dimension equal to a coerced
ordinal in `Ordinal.{v}`. -/
theorem exists_krullDim_eq_coe_of_nontrivial [Nontrivial M] (hK : HasKrullDim R M) :
    ∃ α : Ordinal.{v}, krullDim R M =
      ((α : WithTop Ordinal.{v}) : WithBot (WithTop Ordinal.{v})) := by
  cases hval : krullDim R M with
  | bot => exact False.elim (not_subsingleton M (krullDim_eq_bot_iff.mp hval))
  | coe x =>
    cases x with
    | top => exact False.elim ((krullDim_eq_top_iff.mp hval) hK)
    | coe α => exact ⟨α, rfl⟩

end BasicAPI

end Module

namespace Ring

/-- Predicate asserting that a ring `R` has left Gabriel–Rentschler / Gordon–Robson Krull
dimension, defined as `Module.HasKrullDim R R`. -/
def HasLeftKrullDim (R : Type u) [Ring R] : Prop :=
  Module.HasKrullDim R R

/-- The left Gabriel–Rentschler / Gordon–Robson Krull dimension of a ring `R`, defined as
`Module.krullDim R R` in `WithBot (WithTop Ordinal.{u})`. -/
noncomputable def leftKrullDim (R : Type u) [Ring R] : WithBot (WithTop Ordinal.{u}) :=
  Module.krullDim R R

section BasicAPI

variable {R : Type u} [Ring R]

/-- Definitional equation for `Ring.HasLeftKrullDim`. -/
theorem hasLeftKrullDim_def : HasLeftKrullDim R = Module.HasKrullDim R R := rfl

/-- Unfolding characterization of `Ring.HasLeftKrullDim`. -/
@[grind =]
theorem hasLeftKrullDim_iff : HasLeftKrullDim R ↔ Module.HasKrullDim R R := Iff.rfl

/-- Definitional equation for `Ring.leftKrullDim`. -/
theorem leftKrullDim_def : leftKrullDim R = Module.krullDim R R := rfl

/-- A ring `R` has left Krull dimension `⊥` if and only if `R` is subsingleton. -/
@[simp, grind =]
theorem leftKrullDim_eq_bot_iff : leftKrullDim R = ⊥ ↔ Subsingleton R := Module.krullDim_eq_bot_iff

/-- Every subsingleton ring has left Krull dimension `⊥`. -/
@[simp]
theorem leftKrullDim_of_subsingleton [Subsingleton R] : leftKrullDim R = ⊥ :=
  Module.krullDim_of_subsingleton

/-- `Ring.leftKrullDim R = ⊤` if and only if `R` does not have left Krull dimension. -/
@[simp, grind =]
theorem leftKrullDim_eq_top_iff : leftKrullDim R = ⊤ ↔ ¬ HasLeftKrullDim R :=
  Module.krullDim_eq_top_iff

/-- A ring `R` has left Krull dimension if and only if `Ring.leftKrullDim R ≠ ⊤`. -/
theorem hasLeftKrullDim_iff_leftKrullDim_ne_top : HasLeftKrullDim R ↔ leftKrullDim R ≠ ⊤ :=
  Module.hasKrullDim_iff_krullDim_ne_top

/-- A ring `R` has left Krull dimension at most `0` if and only if `R` is left Artinian. -/
theorem leftKrullDim_le_zero_iff_isArtinianRing : leftKrullDim R ≤ 0 ↔ IsArtinianRing R :=
  Module.krullDim_le_zero_iff_isArtinian

/-- Every left Artinian ring has left Krull dimension. -/
theorem hasLeftKrullDim_of_isArtinianRing [IsArtinianRing R] : HasLeftKrullDim R :=
  Module.hasKrullDim_of_isArtinian

/-- A ring `R` has left Krull dimension `0` if and only if `R` is nontrivial and left Artinian. -/
theorem leftKrullDim_eq_zero_iff_nontrivial_and_isArtinianRing :
    leftKrullDim R = 0 ↔ Nontrivial R ∧ IsArtinianRing R :=
  Module.krullDim_eq_zero_iff_nontrivial_and_isArtinian

/-- Every nontrivial ring with left Krull dimension has left Krull dimension equal to a coerced
ordinal in `Ordinal.{u}`. -/
theorem exists_leftKrullDim_eq_coe_of_nontrivial [Nontrivial R] (hK : HasLeftKrullDim R) :
    ∃ α : Ordinal.{u}, leftKrullDim R =
      ((α : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u})) :=
  Module.exists_krullDim_eq_coe_of_nontrivial hK

end BasicAPI

end Ring

/-! ### Invariance under Equivalences, Submodules, Quotients, Exact Sequences, and Scalar Change -/

namespace LinearEquiv

/-- Existence of Krull dimension is invariant under semilinear equivalences across arbitrary
universes. -/
theorem hasKrullDim_iff {R : Type u} {S : Type u'} {M : Type v} {N : Type w} [Ring R] [Ring S]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N] {σ : R →+* S} {σ' : S →+* R}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (e : M ≃ₛₗ[σ] N) :
    Module.HasKrullDim R M ↔ Module.HasKrullDim S N := by
  rw [Module.hasKrullDim_iff, Module.hasKrullDim_iff]
  exact PaperLib.OrderIso.hasDeviation_iff (Submodule.orderIsoMapComap e)

/-- Krull dimension is invariant under semilinear equivalences between modules in the same
universe. -/
theorem krullDim_eq {R : Type u} {S : Type u'} {M N : Type v} [Ring R] [Ring S] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module S N] {σ : R →+* S} {σ' : S →+* R}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (e : M ≃ₛₗ[σ] N) :
    Module.krullDim R M = Module.krullDim S N := by
  rw [Module.krullDim_def, Module.krullDim_def]
  exact PaperLib.OrderIso.deviation_eq (Submodule.orderIsoMapComap e)

end LinearEquiv

namespace RingEquiv

private def submoduleOrderIso {R : Type u} {S : Type v} [Ring R] [Ring S] (e : R ≃+* S) :
    Submodule R R ≃o Submodule S S := by
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let φ : R →ₛₗ[e.toRingHom] S :=
    { toFun := e
      map_add' := e.map_add
      map_smul' := e.map_mul }
  exact Submodule.orderIsoMapComapOfBijective φ e.bijective

/-- Existence of left Krull dimension is invariant under ring equivalences across arbitrary
universes. -/
theorem hasLeftKrullDim_iff {R : Type u} {S : Type v} [Ring R] [Ring S] (e : R ≃+* S) :
    Ring.HasLeftKrullDim R ↔ Ring.HasLeftKrullDim S :=
  PaperLib.OrderIso.hasDeviation_iff (submoduleOrderIso e)

/-- Left Krull dimension is invariant under ring equivalences between rings in the same
universe. -/
theorem leftKrullDim_eq {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S) :
    Ring.leftKrullDim R = Ring.leftKrullDim S :=
  PaperLib.OrderIso.deviation_eq (submoduleOrderIso e)

end RingEquiv

namespace Submodule

section SubmoduleQuotient

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- The Krull dimension of a submodule `N ≤ M` equals the interval deviation of `[⊥, N]` in
`Submodule R M`. -/
theorem krullDim_eq_intervalDeviation_bot (N : Submodule R M) :
    Module.krullDim R N = PaperLib.Order.intervalDeviation (Submodule R M) ⊥ N := by
  let e : Submodule R N ≃o Set.Icc (⊥ : Submodule R M) N :=
    N.mapIic.trans (Set.orderIsoOfEq _ _ Set.Icc_bot.symm)
  rw [Module.krullDim_def, PaperLib.Order.intervalDeviation_eq_deviation_Icc]
  exact PaperLib.OrderIso.deviation_eq e

/-- The Krull dimension of a quotient module `M ⧸ N` equals the interval deviation of `[N, ⊤]` in
`Submodule R M`. -/
theorem krullDim_quotient_eq_intervalDeviation_top (N : Submodule R M) :
    Module.krullDim R (M ⧸ N) = PaperLib.Order.intervalDeviation (Submodule R M) N ⊤ := by
  let e : Submodule R (M ⧸ N) ≃o Set.Icc N (⊤ : Submodule R M) :=
    (Submodule.comapMkQRelIso N).trans (Set.orderIsoOfEq _ _ Set.Icc_top.symm)
  rw [Module.krullDim_def, PaperLib.Order.intervalDeviation_eq_deviation_Icc]
  exact PaperLib.OrderIso.deviation_eq e

/-- Modular splitting of module Krull dimension: for any submodule `N ≤ M`,
`Module.krullDim R M = max (Module.krullDim R N) (Module.krullDim R (M ⧸ N))`. -/
theorem krullDim_eq_max_quotient (N : Submodule R M) :
    Module.krullDim R M = max (Module.krullDim R N) (Module.krullDim R (M ⧸ N)) := by
  rw [Module.krullDim_def, PaperLib.Order.deviation_eq_intervalDeviation_bot_top,
    PaperLib.IsModularLattice.intervalDeviation_eq_max (bot_le : (⊥ : Submodule R M) ≤ N) le_top,
    ← N.krullDim_eq_intervalDeviation_bot, ← N.krullDim_quotient_eq_intervalDeviation_top]

/-- A left `R`-module `M` has Krull dimension if and only if both a submodule `N ≤ M` and the
quotient `M ⧸ N` have Krull dimension. -/
theorem hasKrullDim_iff_and_quotient (N : Submodule R M) :
    Module.HasKrullDim R M ↔ Module.HasKrullDim R N ∧ Module.HasKrullDim R (M ⧸ N) := by
  simp only [Module.hasKrullDim_iff_krullDim_ne_top, N.krullDim_eq_max_quotient, ne_eq,
    max_eq_top, not_or]

/-- Every submodule of a module with Krull dimension has Krull dimension. -/
theorem hasKrullDim (N : Submodule R M) (h : Module.HasKrullDim R M) :
    Module.HasKrullDim R N :=
  (N.hasKrullDim_iff_and_quotient.mp h).1

/-- The Krull dimension of any submodule `N ≤ M` is bounded above by `Module.krullDim R M`. -/
theorem krullDim_le (N : Submodule R M) : Module.krullDim R N ≤ Module.krullDim R M :=
  N.krullDim_eq_max_quotient ▸ le_max_left _ _

/-- Every quotient of a module with Krull dimension has Krull dimension. -/
theorem hasKrullDim_quotient (N : Submodule R M) (h : Module.HasKrullDim R M) :
    Module.HasKrullDim R (M ⧸ N) :=
  (N.hasKrullDim_iff_and_quotient.mp h).2

/-- The Krull dimension of any quotient `M ⧸ N` is bounded above by `Module.krullDim R M`. -/
theorem krullDim_quotient_le (N : Submodule R M) :
    Module.krullDim R (M ⧸ N) ≤ Module.krullDim R M :=
  N.krullDim_eq_max_quotient ▸ le_max_right _ _

end SubmoduleQuotient

end Submodule

namespace Module

section PolyUniverse

variable {R : Type u} {M : Type v} {N : Type w} [Ring R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N]

/-- Pulling back existence of Krull dimension along an injective `R`-linear map across arbitrary
universes. -/
theorem HasKrullDim.of_injective {f : M →ₗ[R] N} (hf : Function.Injective f)
    (hN : HasKrullDim R N) : HasKrullDim R M :=
  (LinearEquiv.ofInjective f hf).hasKrullDim_iff.mpr ((LinearMap.range f).hasKrullDim hN)

/-- Pushing forward existence of Krull dimension along a surjective `R`-linear map across arbitrary
universes. -/
theorem HasKrullDim.of_surjective {g : M →ₗ[R] N} (hg : Function.Surjective g)
    (hM : HasKrullDim R M) : HasKrullDim R N :=
  (g.quotKerEquivOfSurjective hg).hasKrullDim_iff.mp ((LinearMap.ker g).hasKrullDim_quotient hM)

end PolyUniverse

section SameUniverse

variable {R : Type u} {M N : Type v} [Ring R] [AddCommGroup M] [AddCommGroup N] [Module R M]
  [Module R N]

/-- Monotonicity of Krull dimension along an injective `R`-linear map between modules in the same
universe. -/
theorem krullDim_le_of_injective {f : M →ₗ[R] N} (hf : Function.Injective f) :
    krullDim R M ≤ krullDim R N :=
  (LinearEquiv.ofInjective f hf).krullDim_eq.trans_le (LinearMap.range f).krullDim_le

/-- Monotonicity of Krull dimension along a surjective `R`-linear map between modules in the same
universe. -/
theorem krullDim_le_of_surjective {g : M →ₗ[R] N} (hg : Function.Surjective g) :
    krullDim R N ≤ krullDim R M :=
  (g.quotKerEquivOfSurjective hg).symm.krullDim_eq.trans_le (LinearMap.ker g).krullDim_quotient_le

end SameUniverse

/-- Exact-sequence formula for `Module.krullDim`: for any short exact sequence
`0 → N → M → P → 0` of left `R`-modules in the same universe,
`Module.krullDim R M = max (Module.krullDim R N) (Module.krullDim R P)`. -/
theorem krullDim_eq_max_of_exact {R : Type u} {N M P : Type v} [Ring R] [AddCommGroup N]
    [AddCommGroup M] [AddCommGroup P] [Module R N] [Module R M] [Module R P] {f : N →ₗ[R] M}
    {g : M →ₗ[R] P} (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : Function.Exact f g) :
    krullDim R M = max (krullDim R N) (krullDim R P) := by
  let e₁ : N ≃ₗ[R] LinearMap.ker g :=
    (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp hex).symm)
  let e₂ : (M ⧸ LinearMap.ker g) ≃ₗ[R] P := g.quotKerEquivOfSurjective hg
  rw [(LinearMap.ker g).krullDim_eq_max_quotient, e₁.krullDim_eq, e₂.krullDim_eq]

/-- Exact-sequence equivalence for `Module.HasKrullDim`: for any short exact sequence
`0 → N → M → P → 0` of left `R`-modules across arbitrary universes,
`Module.HasKrullDim R M ↔ Module.HasKrullDim R N ∧ Module.HasKrullDim R P`. -/
theorem hasKrullDim_iff_of_exact {R : Type u} {N : Type v₁} {M : Type v₂} {P : Type v₃} [Ring R]
    [AddCommGroup N] [AddCommGroup M] [AddCommGroup P] [Module R N] [Module R M] [Module R P]
    {f : N →ₗ[R] M} {g : M →ₗ[R] P} (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : Function.Exact f g) :
    HasKrullDim R M ↔ HasKrullDim R N ∧ HasKrullDim R P := by
  let e₁ : N ≃ₗ[R] LinearMap.ker g :=
    (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp hex).symm)
  let e₂ : (M ⧸ LinearMap.ker g) ≃ₗ[R] P := g.quotKerEquivOfSurjective hg
  rw [(LinearMap.ker g).hasKrullDim_iff_and_quotient, e₁.hasKrullDim_iff, e₂.hasKrullDim_iff]

section Tower

variable {S : Type w} {R : Type u} {M : Type v} [Ring S] [Ring R] [AddCommGroup M] [Module S M]
  [Module R M] [SMul S R] [IsScalarTower S R M]

/-- Restricting scalars along `[IsScalarTower S R M]` cannot decrease module Krull dimension:
`Module.krullDim R M ≤ Module.krullDim S M`. -/
theorem krullDim_le_restrictScalars : krullDim R M ≤ krullDim S M := by
  rw [krullDim_def, krullDim_def]
  exact PaperLib.OrderEmbedding.deviation_le (Submodule.restrictScalarsEmbedding S R M)

/-- If `M` has Krull dimension after restricting scalars to `S`, then `M` has Krull dimension as an
`R`-module. -/
theorem HasKrullDim.of_restrictScalars (h : HasKrullDim S M) : HasKrullDim R M :=
  PaperLib.OrderEmbedding.hasDeviation (Submodule.restrictScalarsEmbedding S R M) h

end Tower

section Subring

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- For any subring `R' : Subring R` and left `R`-module `M`,
`Module.krullDim R M ≤ Module.krullDim R' M`. -/
theorem krullDim_le_subring (R' : Subring R) : krullDim R M ≤ krullDim R' M :=
  krullDim_le_restrictScalars

/-- If a left `R`-module `M` has Krull dimension over a subring `R' : Subring R`, then `M` has
Krull dimension over `R`. -/
theorem HasKrullDim.of_subring {R' : Subring R} (h : HasKrullDim R' M) : HasKrullDim R M :=
  h.of_restrictScalars

end Subring

end Module

namespace Submodule

section SurjectiveRingHom

variable {R : Type u} {S : Type w} {M : Type v} [Ring R] [Ring S] [AddCommGroup M] [Module R M]
  [Module S M]

/-- Along a surjective ring homomorphism `f : R →+* S` and compatible `R`- and `S`-module
structures on `M`, the submodule lattices `Submodule S M` and `Submodule R M` are order-isomorphic
with unchanged underlying carriers. -/
def orderIsoOfRingHomSurjective {f : R →+* S} (hf : Function.Surjective f)
    (hsmul : ∀ (r : R) (x : M), f r • x = r • x) :
    Submodule S M ≃o Submodule R M where
  toFun N :=
    { carrier := N
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := fun r _ hx ↦ by rw [← hsmul r]; exact N.smul_mem (f r) hx }
  invFun N :=
    { carrier := N
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := fun s _ hx ↦ by
        obtain ⟨r, rfl⟩ := hf s
        rw [hsmul r]
        exact N.smul_mem r hx }
  left_inv _ := SetLike.ext fun _ ↦ Iff.rfl
  right_inv _ := SetLike.ext fun _ ↦ Iff.rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem coe_orderIsoOfRingHomSurjective_apply {f : R →+* S} (hf : Function.Surjective f)
    (hsmul : ∀ (r : R) (x : M), f r • x = r • x) (N : Submodule S M) :
    ((orderIsoOfRingHomSurjective hf hsmul N : Submodule R M) : Set M) = N :=
  rfl

@[simp]
theorem coe_orderIsoOfRingHomSurjective_symm_apply {f : R →+* S} (hf : Function.Surjective f)
    (hsmul : ∀ (r : R) (x : M), f r • x = r • x) (N : Submodule R M) :
    (((orderIsoOfRingHomSurjective hf hsmul).symm N : Submodule S M) : Set M) = N :=
  rfl

end SurjectiveRingHom

section SurjectiveTower

variable {R : Type u} {S : Type w} {M : Type v} [Ring R] [Ring S] [AddCommGroup M] [Module R M]
  [Module S M] [SMul R S] [IsScalarTower R S M]

/-- For a scalar tower `[IsScalarTower R S M]` whose action `r ↦ r • (1 : S)` is surjective,
`Submodule.restrictScalars R` induces an order isomorphism `Submodule S M ≃o Submodule R M`. -/
def restrictScalarsOrderIsoOfSurjective (hf : Function.Surjective (fun r : R ↦ r • (1 : S))) :
    Submodule S M ≃o Submodule R M where
  toFun := Submodule.restrictScalars R
  invFun N :=
    { carrier := N
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := fun s x hx ↦ by
        obtain ⟨r, rfl⟩ := hf s
        rw [smul_assoc, one_smul]
        exact N.smul_mem r hx }
  left_inv _ := SetLike.ext fun _ ↦ Iff.rfl
  right_inv _ := SetLike.ext fun _ ↦ Iff.rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem restrictScalarsOrderIsoOfSurjective_apply
    (hf : Function.Surjective (fun r : R ↦ r • (1 : S))) (N : Submodule S M) :
    restrictScalarsOrderIsoOfSurjective hf N = N.restrictScalars R :=
  rfl

@[simp]
theorem coe_restrictScalarsOrderIsoOfSurjective_symm_apply
    (hf : Function.Surjective (fun r : R ↦ r • (1 : S))) (N : Submodule R M) :
    (((restrictScalarsOrderIsoOfSurjective hf).symm N : Submodule S M) : Set M) = N :=
  rfl

end SurjectiveTower

end Submodule

namespace Module

section SurjectiveRingHom

variable {R : Type u} {S : Type w} {M : Type v} [Ring R] [Ring S] [AddCommGroup M] [Module R M]
  [Module S M]

/-- Along a surjective ring homomorphism `f : R →+* S` and compatible `R`- and `S`-module
structures on `M`, the module Krull dimensions over `R` and over `S` agree. -/
theorem krullDim_eq_of_ringHom_surjective {f : R →+* S} (hf : Function.Surjective f)
    (hsmul : ∀ (r : R) (x : M), f r • x = r • x) : krullDim R M = krullDim S M := by
  rw [krullDim_def, krullDim_def]
  exact PaperLib.OrderIso.deviation_eq (Submodule.orderIsoOfRingHomSurjective hf hsmul).symm

/-- Along a surjective ring homomorphism `f : R →+* S` and compatible `R`- and `S`-module
structures on `M`, `M` has Krull dimension over `R` if and only if it has Krull dimension over
`S`. -/
theorem hasKrullDim_iff_of_ringHom_surjective {f : R →+* S} (hf : Function.Surjective f)
    (hsmul : ∀ (r : R) (x : M), f r • x = r • x) : HasKrullDim R M ↔ HasKrullDim S M := by
  rw [hasKrullDim_iff, hasKrullDim_iff]
  exact PaperLib.OrderIso.hasDeviation_iff (Submodule.orderIsoOfRingHomSurjective hf hsmul).symm

end SurjectiveRingHom

section SurjectiveCompHom

variable {R : Type u} {S : Type w} {M : Type v} [Ring R] [Ring S] [AddCommGroup M] [Module S M]

/-- Equipping a left `S`-module `M` with `Module.compHom M f` along a surjective ring homomorphism
`f : R →+* S` preserves `Module.krullDim`. -/
theorem krullDim_compHom_of_surjective {f : R →+* S} (hf : Function.Surjective f) :
    @krullDim R M _ _ (Module.compHom M f) = krullDim S M := by
  let _ : Module R M := Module.compHom M f
  exact krullDim_eq_of_ringHom_surjective hf fun _ _ ↦ rfl

/-- Equipping a left `S`-module `M` with `Module.compHom M f` along a surjective ring homomorphism
`f : R →+* S` preserves `Module.HasKrullDim`. -/
theorem hasKrullDim_compHom_iff_of_surjective {f : R →+* S} (hf : Function.Surjective f) :
    @HasKrullDim R M _ _ (Module.compHom M f) ↔ HasKrullDim S M := by
  let _ : Module R M := Module.compHom M f
  exact hasKrullDim_iff_of_ringHom_surjective hf fun _ _ ↦ rfl

end SurjectiveCompHom

section SurjectiveTower

variable {R : Type u} {S : Type w} {M : Type v} [Ring R] [Ring S] [AddCommGroup M] [Module R M]
  [Module S M] [SMul R S] [IsScalarTower R S M]

/-- For a scalar tower `[IsScalarTower R S M]` whose action `r ↦ r • (1 : S)` is surjective,
`Module.krullDim R M = Module.krullDim S M`. -/
theorem krullDim_restrictScalars_eq_of_surjective
    (hf : Function.Surjective (fun r : R ↦ r • (1 : S))) : krullDim R M = krullDim S M := by
  rw [krullDim_def, krullDim_def]
  exact PaperLib.OrderIso.deviation_eq (Submodule.restrictScalarsOrderIsoOfSurjective hf).symm

/-- For a scalar tower `[IsScalarTower R S M]` whose action `r ↦ r • (1 : S)` is surjective,
`Module.HasKrullDim R M ↔ Module.HasKrullDim S M`. -/
theorem hasKrullDim_restrictScalars_iff_of_surjective
    (hf : Function.Surjective (fun r : R ↦ r • (1 : S))) : HasKrullDim R M ↔ HasKrullDim S M := by
  rw [hasKrullDim_iff, hasKrullDim_iff]
  exact PaperLib.OrderIso.hasDeviation_iff (Submodule.restrictScalarsOrderIsoOfSurjective hf).symm

end SurjectiveTower

end Module

namespace Ring

private def compHomLinearMap {R : Type u} {S : Type v} [Ring R] [Ring S] (f : R →+* S) :
    let _ : Module R S := Module.compHom S f
    R →ₗ[R] S :=
  let _ : Module R S := Module.compHom S f
  { toFun := f, map_add' := f.map_add, map_smul' := fun r x ↦ f.map_mul r x }

/-- A surjective ring homomorphism `f : R →+* S` between rings in the same universe cannot increase
left Krull dimension: `Ring.leftKrullDim S ≤ Ring.leftKrullDim R`. -/
theorem leftKrullDim_le_of_surjective {R S : Type u} [Ring R] [Ring S] {f : R →+* S}
    (hf : Function.Surjective f) : leftKrullDim S ≤ leftKrullDim R := by
  let _ : Module R S := Module.compHom S f
  rw [leftKrullDim_def, leftKrullDim_def, ← Module.krullDim_compHom_of_surjective hf]
  exact Module.krullDim_le_of_surjective (g := compHomLinearMap f) hf

/-- Surjective ring homomorphisms preserve existence of left Krull dimension across arbitrary
universes. -/
theorem HasLeftKrullDim.of_surjective {R : Type u} {S : Type v} [Ring R] [Ring S] {f : R →+* S}
    (hf : Function.Surjective f) (hR : HasLeftKrullDim R) : HasLeftKrullDim S := by
  let _ : Module R S := Module.compHom S f
  rw [hasLeftKrullDim_iff, ← Module.hasKrullDim_compHom_iff_of_surjective hf]
  exact Module.HasKrullDim.of_surjective (g := compHomLinearMap f) hf hR

/-- For any two-sided ideal `I` of a ring `R`, the left Krull dimension of the quotient ring
`R ⧸ I` equals the Krull dimension of the quotient left `R`-module `R ⧸ I.asIdeal`. -/
theorem leftKrullDim_quotient_eq_module_krullDim {R : Type u} [Ring R] (I : TwoSidedIdeal R) :
    leftKrullDim (R ⧸ I) = Module.krullDim R (R ⧸ I.asIdeal) := by
  have hsurj : Function.Surjective (TwoSidedIdeal.Quotient.mkRingHom I) :=
    TwoSidedIdeal.Quotient.coe_mkRingHom I ▸ TwoSidedIdeal.Quotient.mk_surjective I
  have : RingHomSurjective (TwoSidedIdeal.Quotient.mkRingHom I) := ⟨hsurj⟩
  let φ : (R ⧸ I.asIdeal) →ₛₗ[TwoSidedIdeal.Quotient.mkRingHom I] (R ⧸ I) :=
    { toFun := QuotientAddGroup.lift I.asIdeal.toAddSubgroup
        (TwoSidedIdeal.Quotient.mkRingHom I).toAddMonoidHom fun a ha ↦ by
          change TwoSidedIdeal.Quotient.mkRingHom I a = 0
          rw [TwoSidedIdeal.Quotient.coe_mkRingHom]
          exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mp ha)
      map_add' := map_add _
      map_smul' := fun r x ↦ Submodule.Quotient.induction_on I.asIdeal x fun a ↦
        (TwoSidedIdeal.Quotient.mkRingHom I).map_mul r a }
  have hφ_bij : Function.Bijective φ := by
    refine ⟨(injective_iff_map_eq_zero φ).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
    · refine Submodule.Quotient.induction_on I.asIdeal x (fun a ha ↦ ?_) hx
      have ha0 : TwoSidedIdeal.Quotient.mkRingHom I a = 0 := ha
      rw [TwoSidedIdeal.Quotient.coe_mkRingHom] at ha0
      exact (Submodule.Quotient.mk_eq_zero I.asIdeal).mpr
        (TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp ha0))
    · obtain ⟨a, rfl⟩ := hsurj y
      exact ⟨Submodule.Quotient.mk a, rfl⟩
  rw [leftKrullDim_def, Module.krullDim_def, Module.krullDim_def]
  exact PaperLib.OrderIso.deviation_eq (Submodule.orderIsoMapComapOfBijective φ hφ_bij).symm

/-- Quotienting a ring `R` by a two-sided ideal `I` cannot increase left Krull dimension. -/
theorem leftKrullDim_quotient_le {R : Type u} [Ring R] (I : TwoSidedIdeal R) :
    leftKrullDim (R ⧸ I) ≤ leftKrullDim R :=
  (leftKrullDim_quotient_eq_module_krullDim I).trans_le I.asIdeal.krullDim_quotient_le

/-- Every quotient of a ring with left Krull dimension by a two-sided ideal has left Krull
dimension. -/
theorem HasLeftKrullDim.quotient {R : Type u} [Ring R] (hR : HasLeftKrullDim R)
    (I : TwoSidedIdeal R) : HasLeftKrullDim (R ⧸ I) :=
  hR.of_surjective (f := TwoSidedIdeal.Quotient.mkRingHom I)
    (TwoSidedIdeal.Quotient.coe_mkRingHom I ▸ TwoSidedIdeal.Quotient.mk_surjective I)

end Ring

/-! ### Gabriel's Theorem for Noetherian Modules and Rings -/

namespace Module

/-- **Gabriel's theorem**: every Noetherian left `R`-module has Gabriel–Rentschler / Gordon–Robson
Krull dimension. -/
theorem hasKrullDim_of_isNoetherian {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module R M] [IsNoetherian R M] : HasKrullDim R M := by
  classical
  by_contra hnot
  rw [hasKrullDim_iff, PaperLib.Order.hasDeviation_iff_hasIntervalDeviation_bot_top] at hnot
  let S : Set (Submodule R M) := {N | ¬ PaperLib.Order.HasIntervalDeviation (Submodule R M) N ⊤}
  have hS_ne : S.Nonempty := ⟨⊥, hnot⟩
  have hwf : WellFoundedGT (Submodule R M) := isNoetherian_iff.mp inferInstance
  obtain ⟨N₀, hN₀_mem, hN₀_max⟩ := hwf.has_min S hS_ne
  have hgt_ord : ∀ N : {N : Submodule R M // N₀ < N},
      ∃ α : Ordinal.{v},
        PaperLib.Order.HasIntervalDeviationLe (Submodule R M) (α : WithBot Ordinal.{v}) N.1 ⊤ := by
    intro N
    have hdev : PaperLib.Order.HasIntervalDeviation (Submodule R M) N.1 ⊤ := by
      by_contra hmem
      exact hN₀_max N.1 hmem N.2
    obtain ⟨o, ho⟩ := hdev
    cases o with
    | bot => exact ⟨0, ho.mono bot_le⟩
    | coe α => exact ⟨α, ho⟩
  choose o ho using hgt_ord
  let α : Ordinal.{v} := ⨆ N : {N : Submodule R M // N₀ < N}, o N + 1
  have hN₀_dev :
      PaperLib.Order.HasIntervalDeviationLe (Submodule R M) (α : WithBot Ordinal.{v}) N₀ ⊤ := by
    rw [PaperLib.Order.hasIntervalDeviationLe_coe_iff]
    intro f hf hanti
    by_cases hlt : N₀ < f 1
    · let N : {N : Submodule R M // N₀ < N} := ⟨f 1, hlt⟩
      exact ⟨0, (o N : WithBot Ordinal.{v}),
        WithBot.coe_lt_coe.mpr (Ordinal.lt_iSup_add_one o N),
        (ho N).of_subinterval le_rfl le_top⟩
    · have hf1 : f 1 = N₀ := (eq_of_le_of_not_lt (hf 1).1 hlt).symm
      have hf2 : f 2 = f 1 := le_antisymm (hanti (Nat.le_succ 1)) (hf1 ▸ (hf 2).1)
      refine ⟨1, ⊥, WithBot.bot_lt_coe α, ?_⟩
      rw [PaperLib.Order.hasIntervalDeviationLe_bot_iff, hf2]
      exact lt_irrefl (f 1)
  exact hN₀_mem ⟨α, hN₀_dev⟩

end Module

namespace Ring

/-- **Gabriel's theorem for rings**: every left Noetherian ring has left Gabriel–Rentschler /
Gordon–Robson Krull dimension. -/
theorem hasLeftKrullDim_of_isNoetherianRing {R : Type u} [Ring R] [IsNoetherianRing R] :
    HasLeftKrullDim R := Module.hasKrullDim_of_isNoetherian

/-! ### Regular-Element Krull-Dimension Drop -/

section RegularElementDrop

variable {R : Type u} [Ring R]

private lemma krullDim_quotient_span_singleton_eq_intervalDeviation_pow
    {c : R} (hc : c ∈ nonZeroDivisorsRight R) (n : ℕ) :
    Module.krullDim R (R ⧸ Submodule.span R {c}) =
      PaperLib.Order.intervalDeviation (Submodule R R)
        (Submodule.span R {c ^ (n + 1)}) (Submodule.span R {c ^ n}) := by
  let φ : R →ₗ[R] R := LinearMap.toSpanSingleton R R (c ^ n)
  have hker : LinearMap.ker φ = ⊥ :=
    LinearMap.ker_toSpanSingleton_eq_bot_iff.mpr (pow_mem hc n)
  have hinj : Function.Injective φ := LinearMap.ker_eq_bot.mp hker
  have hrange : LinearMap.range φ = Submodule.span R {c ^ n} :=
    LinearMap.range_toSpanSingleton (c ^ n)
  have hmap_c : (Submodule.span R {c}).map φ = Submodule.span R {c ^ (n + 1)} := by
    rw [Submodule.map_span, Set.image_singleton]
    simp only [φ, LinearMap.toSpanSingleton_apply, smul_eq_mul, ← pow_succ']
  have hmap_top : (⊤ : Submodule R R).map φ = Submodule.span R {c ^ n} := by
    rw [Submodule.map_top, hrange]
  let e : Set.Icc (Submodule.span R {c}) (⊤ : Submodule R R) ≃o
      Set.Icc (Submodule.span R {c ^ (n + 1)}) (Submodule.span R {c ^ n}) :=
    { toFun := fun I ↦
        ⟨I.1.map φ, hmap_c ▸ Submodule.map_mono I.2.1, hmap_top ▸ Submodule.map_mono I.2.2⟩
      invFun := fun J ↦
        ⟨J.1.comap φ, Submodule.map_le_iff_le_comap.mp (hmap_c.symm ▸ J.2.1), le_top⟩
      left_inv := fun I ↦ Subtype.ext (Submodule.comap_map_eq_of_injective hinj I.1)
      right_inv := fun J ↦ Subtype.ext (by
        dsimp only
        rw [Submodule.map_comap_eq, hrange, inf_of_le_right J.2.2])
      map_rel_iff' := fun {I₁ I₂} ↦ Submodule.map_le_map_iff_of_injective hinj I₁.1 I₂.1 }
  rw [Submodule.krullDim_quotient_eq_intervalDeviation_top,
    PaperLib.Order.intervalDeviation_eq_deviation_Icc, PaperLib.OrderIso.deviation_eq e,
    ← PaperLib.Order.intervalDeviation_eq_deviation_Icc]

/-- **Regular-element Krull-dimension drop**: if a nontrivial ring `R` has left Krull dimension
and `c` is a right non-zero-divisor in `R`, then the quotient left `R`-module `R ⧸ R c` has
strictly smaller Krull dimension than `R`. -/
theorem krullDim_quotient_span_singleton_lt [Nontrivial R] (hK : HasLeftKrullDim R) {c : R}
    (hc : c ∈ nonZeroDivisorsRight R) :
    Module.krullDim R (R ⧸ Submodule.span R {c}) < leftKrullDim R := by
  obtain ⟨α, hα⟩ := exists_leftKrullDim_eq_coe_of_nontrivial hK
  have hdev : PaperLib.Order.HasDeviationLe (Submodule R R) (α : WithBot Ordinal.{u}) :=
    (PaperLib.Order.deviation_eq_coe_iff.mp hα).2.1
  let f : ℕ → Submodule R R := fun k ↦ Submodule.span R {c ^ k}
  have hf_anti : Antitone f := antitone_nat_of_succ_le fun k ↦ by
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    exact ⟨c, by rw [smul_eq_mul, pow_succ']⟩
  obtain ⟨n, o, ho, hstep⟩ := (PaperLib.Order.hasDeviationLe_coe_iff α).mp hdev f hf_anti
  rw [krullDim_quotient_span_singleton_eq_intervalDeviation_pow hc n, hα]
  have hle : PaperLib.Order.intervalDeviation (Submodule R R) (f (n + 1)) (f n) ≤
      WithBot.map ((↑) : Ordinal.{u} → WithTop Ordinal.{u}) o :=
    PaperLib.Order.intervalDeviation_le_iff.mpr hstep
  have hlt : WithBot.map ((↑) : Ordinal.{u} → WithTop Ordinal.{u}) o <
      ((α : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u})) := by
    cases o with
    | bot => exact WithBot.bot_lt_coe _
    | coe β => exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr (WithBot.coe_lt_coe.mp ho))
  exact hle.trans_lt hlt

/-- Successor-ordinal refinement of regular-element Krull-dimension drop: if
`Ring.leftKrullDim R = α + 1` and `c ∈ nonZeroDivisorsRight R`, then
`Module.krullDim R (R ⧸ Submodule.span R {c}) ≤ α`. -/
theorem krullDim_quotient_span_singleton_le_of_eq_succ {α : Ordinal.{u}}
    (hR : leftKrullDim R =
      (((α + 1 : Ordinal.{u}) : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u})))
    {c : R} (hc : c ∈ nonZeroDivisorsRight R) :
    Module.krullDim R (R ⧸ Submodule.span R {c}) ≤
      ((α : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u})) := by
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp fun hsub ↦
    WithBot.coe_ne_bot (hR.symm.trans (leftKrullDim_eq_bot_iff.mpr hsub))
  have hK : HasLeftKrullDim R := hasLeftKrullDim_iff_leftKrullDim_ne_top.mpr (by
    rw [hR]
    exact fun h ↦ WithTop.coe_ne_top (WithBot.coe_inj.mp h))
  have hlt : Module.krullDim R (R ⧸ Submodule.span R {c}) <
      (((α + 1 : Ordinal.{u}) : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u})) :=
    hR ▸ krullDim_quotient_span_singleton_lt hK hc
  cases hval : Module.krullDim R (R ⧸ Submodule.span R {c}) with
  | bot => exact bot_le
  | coe x =>
    cases x with
    | top =>
      rw [hval] at hlt
      exact False.elim (not_top_lt hlt)
    | coe β =>
      rw [hval] at hlt
      have hβα : β < α + 1 := WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp hlt)
      exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (Order.lt_succ_iff.mp hβα))

/-- Quotient-ideal corollary of regular-element Krull-dimension drop: if a left ideal `I` of a
nontrivial ring `R` with left Krull dimension contains a right non-zero-divisor `c`, then
`Module.krullDim R (R ⧸ I) < Ring.leftKrullDim R`. -/
theorem krullDim_quotient_lt_of_mem_nonZeroDivisorsRight [Nontrivial R] (hK : HasLeftKrullDim R)
    {I : Submodule R R} {c : R} (hcI : c ∈ I) (hc : c ∈ nonZeroDivisorsRight R) :
    Module.krullDim R (R ⧸ I) < leftKrullDim R := by
  have hle : Module.krullDim R (R ⧸ I) ≤ Module.krullDim R (R ⧸ Submodule.span R {c}) := by
    rw [Submodule.krullDim_quotient_eq_intervalDeviation_top,
      Submodule.krullDim_quotient_eq_intervalDeviation_top]
    exact PaperLib.Order.intervalDeviation_mono_subinterval
      ((Submodule.span_singleton_le_iff_mem c I).mpr hcI) le_rfl
  exact hle.trans_lt (krullDim_quotient_span_singleton_lt hK hc)

/-- Two-sided quotient corollary of regular-element Krull-dimension drop: if a two-sided ideal `I`
of a nontrivial ring `R` with left Krull dimension contains a right non-zero-divisor `c`, then
`Ring.leftKrullDim (R ⧸ I) < Ring.leftKrullDim R`. -/
theorem leftKrullDim_quotient_lt_of_mem_nonZeroDivisorsRight [Nontrivial R]
    (hK : HasLeftKrullDim R) {I : TwoSidedIdeal R} {c : R} (hcI : c ∈ I)
    (hc : c ∈ nonZeroDivisorsRight R) :
    leftKrullDim (R ⧸ I) < leftKrullDim R := by
  rw [leftKrullDim_quotient_eq_module_krullDim]
  exact krullDim_quotient_lt_of_mem_nonZeroDivisorsRight hK (TwoSidedIdeal.mem_asIdeal.mpr hcI) hc

end RegularElementDrop

/-! ### Concrete Witnesses -/

/-- Witness: the zero ring `PUnit` has left Krull dimension `⊥`. -/
theorem leftKrullDim_punit : leftKrullDim PUnit = ⊥ := leftKrullDim_of_subsingleton

/-- Positive witness: `PUnit` has left Krull dimension. -/
theorem hasLeftKrullDim_punit : HasLeftKrullDim PUnit :=
  hasLeftKrullDim_iff_leftKrullDim_ne_top.mpr (leftKrullDim_punit.symm ▸ bot_ne_top)

/-- Positive `[Nontrivial]` witness: every division ring `D` has left Krull dimension `0`. -/
theorem leftKrullDim_of_divisionRing (D : Type u) [DivisionRing D] : leftKrullDim D = 0 := by
  rw [leftKrullDim_eq_zero_iff_nontrivial_and_isArtinianRing]
  refine ⟨inferInstance, ?_⟩
  have hfin : Finite (Submodule D D) := by
    refine Finite.of_surjective (fun b : Bool ↦ if b then (⊤ : Submodule D D) else ⊥) fun I ↦ ?_
    by_cases hbot : I = ⊥
    · exact ⟨false, hbot.symm⟩
    · obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have h1 : (1 : D) ∈ I := by
        simpa only [smul_eq_mul, inv_mul_cancel₀ hx0] using I.smul_mem x⁻¹ hxI
      exact ⟨true, (eq_top_iff.mpr fun y _ ↦ by
        simpa only [smul_eq_mul, mul_one] using I.smul_mem y h1).symm⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

/-- Positive `[Nontrivial]` witness: every division ring `D` has left Krull dimension. -/
theorem hasLeftKrullDim_of_divisionRing (D : Type u) [DivisionRing D] : HasLeftKrullDim D :=
  hasLeftKrullDim_iff_leftKrullDim_ne_top.mpr fun h ↦
    WithTop.coe_ne_top (WithBot.coe_inj.mp (leftKrullDim_of_divisionRing D ▸ h))

/-- Positive `[Nontrivial]` witness: `ℚ` has left Krull dimension `0`. -/
theorem leftKrullDim_rat : leftKrullDim ℚ = 0 := leftKrullDim_of_divisionRing ℚ

/-- Positive `[Nontrivial]` witness: `ℚ` has left Krull dimension. -/
theorem hasLeftKrullDim_rat : HasLeftKrullDim ℚ := hasLeftKrullDim_of_divisionRing ℚ

private lemma isArtinian_int_quotient_of_ne_bot {I : Submodule ℤ ℤ} (hI : I ≠ ⊥) :
    IsArtinian ℤ (ℤ ⧸ I) := by
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  let m : ℕ := a.natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr ha0
  have hm_mem : (m : ℤ) ∈ I := by
    rcases Int.natAbs_eq a with h | h
    · exact h ▸ haI
    · exact (show (m : ℤ) = -a by omega) ▸ I.neg_mem haI
  have hfin_quot : Finite (ℤ ⧸ I) := by
    refine Finite.of_surjective (fun i : Fin m ↦ Submodule.Quotient.mk (i.1 : ℤ)) fun q ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I q
    have hm_pos_int : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm_pos
    have hr_nonneg : 0 ≤ x % (m : ℤ) := Int.emod_nonneg x (ne_of_gt hm_pos_int)
    have hr_lt : x % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos x hm_pos_int
    let i : Fin m := ⟨(x % (m : ℤ)).toNat, by omega⟩
    refine ⟨i, (Submodule.Quotient.eq I).mpr ?_⟩
    have hdiff : (i.1 : ℤ) - x = -(x / (m : ℤ)) • (m : ℤ) := by
      have hdiv := Int.mul_ediv_add_emod x (m : ℤ)
      have htoNat : ((x % (m : ℤ)).toNat : ℤ) = x % (m : ℤ) := Int.toNat_of_nonneg hr_nonneg
      simp only [i, htoNat, smul_eq_mul]
      linarith
    rw [hdiff]
    exact I.smul_mem (-(x / (m : ℤ))) hm_mem
  exact isArtinian_of_finite

/-- Positive `[Nontrivial]` witness: `ℤ` has left Krull dimension `1`. -/
theorem leftKrullDim_int : leftKrullDim ℤ = 1 := by
  have hle : leftKrullDim ℤ ≤ 1 := by
    rw [leftKrullDim_def, Module.krullDim_def, ← WithBot.coe_one, ← WithTop.coe_one,
      PaperLib.Order.deviation_le_coe_iff, PaperLib.Order.hasDeviationLe_coe_iff]
    intro f hanti
    by_cases hbot : f 1 = ⊥
    · have hf2 : f 2 = f 1 := le_antisymm (hanti (Nat.le_succ 1)) (hbot ▸ bot_le)
      refine ⟨1, ⊥, WithBot.bot_lt_coe 1, ?_⟩
      rw [PaperLib.Order.hasIntervalDeviationLe_bot_iff, hf2]
      exact lt_irrefl (f 1)
    · have hquot_le : Module.krullDim ℤ (ℤ ⧸ f 1) ≤ 0 :=
        Module.krullDim_le_zero_iff_isArtinian.mpr (isArtinian_int_quotient_of_ne_bot hbot)
      rw [Submodule.krullDim_quotient_eq_intervalDeviation_top, ← WithBot.coe_zero,
        ← WithTop.coe_zero, PaperLib.Order.intervalDeviation_le_coe_iff] at hquot_le
      exact ⟨0, (0 : WithBot Ordinal.{0}), WithBot.coe_lt_coe.mpr zero_lt_one,
        hquot_le.of_subinterval le_rfl le_top⟩
  have hK : HasLeftKrullDim ℤ := hasLeftKrullDim_iff_leftKrullDim_ne_top.mpr fun htop ↦
    (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top (1 : Ordinal.{0}))).not_ge
      (htop.symm.trans_le hle)
  have h2 : (2 : ℤ) ∈ nonZeroDivisorsRight ℤ := fun y hy ↦ by omega
  have : Nontrivial (ℤ ⧸ Submodule.span ℤ {(2 : ℤ)}) := by
    refine ⟨Submodule.Quotient.mk 0, Submodule.Quotient.mk 1, fun h ↦ ?_⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.eq _).mp h)
    rw [smul_eq_mul] at hr
    omega
  have h0_lt : (0 : WithBot (WithTop Ordinal.{0})) < leftKrullDim ℤ :=
    Module.zero_le_krullDim_of_nontrivial.trans_lt (krullDim_quotient_span_singleton_lt hK h2)
  obtain ⟨α, hα⟩ := exists_leftKrullDim_eq_coe_of_nontrivial hK
  rw [hα] at hle h0_lt ⊢
  have h1_le : (1 : Ordinal.{0}) ≤ α := by
    simpa only [Order.succ_eq_add_one, zero_add] using
      Order.succ_le_iff.mpr (WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp h0_lt))
  have hα_eq : α = 1 := le_antisymm (WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hle)) h1_le
  rw [hα_eq, WithTop.coe_one, WithBot.coe_one]

/-- Positive `[Nontrivial]` witness: `ℤ` has left Krull dimension. -/
theorem hasLeftKrullDim_int : HasLeftKrullDim ℤ :=
  hasLeftKrullDim_iff_leftKrullDim_ne_top.mpr fun h ↦
    WithTop.coe_ne_top (WithBot.coe_inj.mp (leftKrullDim_int ▸ h))

/-- Negative `[Nontrivial]` witness: the polynomial ring `MvPolynomial ℕ K` in countably many
indeterminates over any field `K` does not have left Krull dimension. -/
theorem not_hasLeftKrullDim_mvPolynomial_nat (K : Type u) [Field K] :
    ¬ HasLeftKrullDim (MvPolynomial ℕ K) := by
  intro hK
  let e : Set ℕ ↪o Submodule (MvPolynomial ℕ K) (MvPolynomial ℕ K) :=
    OrderEmbedding.ofMapLEIff (fun S : Set ℕ ↦ Ideal.span (MvPolynomial.X '' S)) fun S T ↦ by
      refine ⟨fun hle i hi ↦ ?_, fun hST ↦ Ideal.span_mono (Set.image_mono hST)⟩
      by_contra hiT
      let ev : MvPolynomial ℕ K →+* K := MvPolynomial.eval fun j ↦ if j = i then (1 : K) else 0
      have hker : Ideal.span (MvPolynomial.X '' T) ≤ RingHom.ker ev := by
        rw [Ideal.span_le]
        rintro _ ⟨j, hj, rfl⟩
        have hji : j ≠ i := fun h ↦ hiT (h ▸ hj)
        simp [ev, RingHom.mem_ker, hji]
      have hzero : ev (MvPolynomial.X i) = 0 := hker (hle (Ideal.subset_span ⟨i, hi, rfl⟩))
      simp [ev] at hzero
  exact PaperLib.Order.not_hasDeviation_set_nat (PaperLib.OrderEmbedding.hasDeviation e hK)

/-- Negative `[Nontrivial]` witness: `Ring.leftKrullDim (MvPolynomial ℕ K) = ⊤` for any field
`K`. -/
theorem leftKrullDim_mvPolynomial_nat (K : Type u) [Field K] :
    leftKrullDim (MvPolynomial ℕ K) = ⊤ :=
  leftKrullDim_eq_top_iff.mpr (not_hasLeftKrullDim_mvPolynomial_nat K)

end Ring
