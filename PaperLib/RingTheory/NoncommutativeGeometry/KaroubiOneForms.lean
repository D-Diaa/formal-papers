module

public import PaperLib.RingTheory.NoncommutativeGeometry.RelativeOneForms
public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.Algebra.Algebra.CyclicQuotient

/-!
# Bimodule Commutators, Karoubi Differentials, and Kähler Comparison

For an associative unital `R`-algebra `A`, this module defines the bimodule commutator submodule
`bimoduleCommutator R A M` of an `R`-central `A`-bimodule `M`, constructs Karoubi's noncommutative
de Rham module of one-forms `KaroubiOneForms R A` as the coinvariant quotient of
`RelativeOneForms R A` together with Karoubi's cyclic differential `karoubiDifferential R A` on
`cyclicQuotient R A`, and establishes the canonical `A`-linear comparison isomorphism
`karoubiOneFormsEquivKaehler R A : KaroubiOneForms R A ≃ₗ[A] Ω[A⁄R]` when `A` is commutative.

## Main declarations

* `TauCeti.bimoduleCommutator`: the `R`-submodule `[A, M]_R ⊆ M` spanned by elementary bimodule
  commutators `a • m - op a • m`.
* `TauCeti.KaroubiOneForms`, `TauCeti.KaroubiOneForms.mk`, and `TauCeti.KaroubiOneForms.lift`:
  Karoubi's noncommutative de Rham one-forms `DR¹_{A/R}`, the coinvariant projection, and its
  universal property.
* `TauCeti.karoubiDifferential`: Karoubi's cyclic differential
  `cyclicQuotient R A →ₗ[R] KaroubiOneForms R A` descended from
  `KaroubiOneForms.mk R A ∘ RelativeOneForms.derivation R A`.
* `TauCeti.bimoduleCommutatorEnveloping`, `TauCeti.KaroubiOneForms.instModuleComm`, and
  `TauCeti.karoubiOneFormsEquivKaehler`: enveloping-submodule stability, canonical `A`-module
  structure, and the `A`-linear comparison isomorphism `KaroubiOneForms R A ≃ₗ[A] Ω[A⁄R]` for
  commutative `A`.
-/

public section

open MulOpposite
open scoped TensorProduct KaehlerDifferential

namespace TauCeti

/-! ### Bimodule commutators and Karoubi noncommutative de Rham one-forms -/

section BimoduleCommutator
variable (R A M : Type*) [CommSemiring R] [Semiring A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M]

/-- The bimodule commutator submodule `[A, M]_R ⊆ M`, defined as the `R`-submodule spanned by all
differences `a • m - op a • m` for `a : A` and `m : M`. -/
def bimoduleCommutator : Submodule R M :=
  Submodule.span R (Set.range fun p : A × M ↦ p.1 • p.2 - op p.1 • p.2)

/-- Explicit `Submodule.span` formula for `TauCeti.bimoduleCommutator`. -/
theorem bimoduleCommutator_def :
    bimoduleCommutator R A M =
      Submodule.span R (Set.range fun p : A × M ↦ p.1 • p.2 - op p.1 • p.2) := (rfl)

/-- Every elementary bimodule commutator `a • m - op a • m` lies in `bimoduleCommutator R A M`. -/
theorem smul_sub_op_smul_mem_bimoduleCommutator (a : A) (m : M) :
    a • m - op a • m ∈ bimoduleCommutator R A M :=
  Submodule.subset_span ⟨(a, m), rfl⟩

/-- Every reversed bimodule commutator `op a • m - a • m` lies in `bimoduleCommutator R A M`. -/
theorem op_smul_sub_smul_mem_bimoduleCommutator (a : A) (m : M) :
    op a • m - a • m ∈ bimoduleCommutator R A M := by
  have h : op a • m - a • m = a • (-m) - op a • (-m) := by
    simp [smul_neg, sub_eq_add_neg, add_comm]
  rw [h]; exact smul_sub_op_smul_mem_bimoduleCommutator R A M a (-m)

variable {R A M} in
/-- An `R`-linear map out of `M` vanishes on `bimoduleCommutator R A M` if and only if it equalizes
the left and right `A`-actions. -/
@[grind =] theorem bimoduleCommutator_le_ker_iff {N : Type*} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) :
    bimoduleCommutator R A M ≤ LinearMap.ker f ↔ ∀ (a : A) (m : M), f (a • m) = f (op a • m) := by
  rw [bimoduleCommutator_def, Submodule.span_le, Set.range_subset_iff]
  refine ⟨fun h a m ↦ sub_eq_zero.mp (by simpa [LinearMap.mem_ker] using h (a, m)), ?_⟩
  rintro h ⟨a, m⟩; simp [LinearMap.mem_ker, h a m]

end BimoduleCommutator

section KaroubiNoncomm
variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

/-- Karoubi's noncommutative de Rham module of one-forms `DR¹_{A/R}`, defined as the coinvariant
quotient `RelativeOneForms R A ⧸ bimoduleCommutator R A (RelativeOneForms R A)`. -/
@[expose] def KaroubiOneForms : Type _ :=
  RelativeOneForms R A ⧸ bimoduleCommutator R A (RelativeOneForms R A)

namespace KaroubiOneForms

/-- Additive commutative group structure on `KaroubiOneForms R A`. -/
noncomputable instance instAddCommGroup : AddCommGroup (KaroubiOneForms R A) :=
  inferInstanceAs
    (AddCommGroup (RelativeOneForms R A ⧸ bimoduleCommutator R A (RelativeOneForms R A)))

/-- `R`-module structure on `KaroubiOneForms R A`. -/
noncomputable instance instModule : Module R (KaroubiOneForms R A) :=
  inferInstanceAs
    (Module R (RelativeOneForms R A ⧸ bimoduleCommutator R A (RelativeOneForms R A)))

/-- Default zero element of `KaroubiOneForms R A`. -/
noncomputable instance instInhabited : Inhabited (KaroubiOneForms R A) := ⟨0⟩

/-- The canonical surjective `R`-linear coinvariant projection
`RelativeOneForms R A →ₗ[R] KaroubiOneForms R A`. -/
noncomputable def mk : RelativeOneForms R A →ₗ[R] KaroubiOneForms R A :=
  (bimoduleCommutator R A (RelativeOneForms R A)).mkQ

/-- Explicit `Submodule.mkQ` formula for `TauCeti.KaroubiOneForms.mk`. -/
theorem mk_def : mk R A = (bimoduleCommutator R A (RelativeOneForms R A)).mkQ := (rfl)

/-- Surjectivity of the coinvariant projection `KaroubiOneForms.mk R A`. -/
theorem mk_surjective : Function.Surjective (mk R A) := Submodule.mkQ_surjective _

/-- The kernel of `KaroubiOneForms.mk R A` is `bimoduleCommutator R A (RelativeOneForms R A)`. -/
@[simp, grind =] theorem ker_mk :
    LinearMap.ker (mk R A) = bimoduleCommutator R A (RelativeOneForms R A) :=
  Submodule.ker_mkQ _

/-- The coinvariant projection `KaroubiOneForms.mk R A` equalizes the left and right `A`-actions. -/
@[grind =] theorem mk_smul_eq_mk_op_smul (a : A) (ω : RelativeOneForms R A) :
    mk R A (a • ω) = mk R A (op a • ω) := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, ker_mk]
  exact smul_sub_op_smul_mem_bimoduleCommutator R A (RelativeOneForms R A) a ω

/-- Universal property of `KaroubiOneForms R A`: any `R`-linear map equalizing the left and right
`A`-actions on `RelativeOneForms R A` descends uniquely to `KaroubiOneForms R A`. -/
noncomputable def lift {N : Type*} [AddCommGroup N] [Module R N]
    (f : RelativeOneForms R A →ₗ[R] N)
    (hf : ∀ (a : A) (ω : RelativeOneForms R A), f (a • ω) = f (op a • ω)) :
    KaroubiOneForms R A →ₗ[R] N :=
  (bimoduleCommutator R A (RelativeOneForms R A)).liftQ f ((bimoduleCommutator_le_ker_iff f).2 hf)

/-- Explicit `Submodule.liftQ` formula for `TauCeti.KaroubiOneForms.lift`. -/
theorem lift_def {N : Type*} [AddCommGroup N] [Module R N]
    (f : RelativeOneForms R A →ₗ[R] N)
    (hf : ∀ (a : A) (ω : RelativeOneForms R A), f (a • ω) = f (op a • ω)) :
    lift R A f hf =
      (bimoduleCommutator R A (RelativeOneForms R A)).liftQ f
        ((bimoduleCommutator_le_ker_iff f).2 hf) := (rfl)

/-- Evaluating `KaroubiOneForms.lift R A f hf` on `mk R A ω` recovers `f ω`. -/
@[simp, grind =] theorem lift_mk {N : Type*} [AddCommGroup N] [Module R N]
    (f : RelativeOneForms R A →ₗ[R] N)
    (hf : ∀ (a : A) (ω : RelativeOneForms R A), f (a • ω) = f (op a • ω))
    (ω : RelativeOneForms R A) :
    lift R A f hf (mk R A ω) = f ω := Submodule.liftQ_apply _ f ω

variable {R A} in
/-- Two `R`-linear maps out of `KaroubiOneForms R A` are equal when they agree after precomposing
with `KaroubiOneForms.mk R A`. -/
@[ext] theorem hom_ext {N : Type*} [AddCommGroup N] [Module R N]
    {f g : KaroubiOneForms R A →ₗ[R] N}
    (h : ∀ ω : RelativeOneForms R A, f (mk R A ω) = g (mk R A ω)) : f = g := by
  ext x; obtain ⟨ω, rfl⟩ := mk_surjective R A x; exact h ω

end KaroubiOneForms

private theorem derivation_mul_sub_mul_mem_bimoduleCommutator (a b : A) :
    RelativeOneForms.derivation R A (a * b - b * a) ∈
      bimoduleCommutator R A (RelativeOneForms R A) := by
  have heq : RelativeOneForms.derivation R A (a * b - b * a) =
      (a • RelativeOneForms.derivation R A b - op a • RelativeOneForms.derivation R A b) +
        (op b • RelativeOneForms.derivation R A a - b • RelativeOneForms.derivation R A a) := by
    rw [map_sub, BimoduleDerivation.leibniz, BimoduleDerivation.leibniz]; abel
  rw [heq]
  exact add_mem (smul_sub_op_smul_mem_bimoduleCommutator R A _ a _)
    (op_smul_sub_smul_mem_bimoduleCommutator R A _ b _)

/-- Karoubi's noncommutative de Rham differential `d_{DR} : A / [A, A]_R → DR¹_{A/R}` induced on
`cyclicQuotient R A` by `KaroubiOneForms.mk R A ∘ RelativeOneForms.derivation R A`. -/
noncomputable def karoubiDifferential : cyclicQuotient R A →ₗ[R] KaroubiOneForms R A :=
  (commutatorSubmodule R A).liftQ
    ((KaroubiOneForms.mk R A).comp (RelativeOneForms.derivation R A).toLinearMap)
    ((commutatorSubmodule_le_ker_iff _).2 fun a b ↦ by
      rw [← sub_eq_zero, ← map_sub, LinearMap.comp_apply, ← LinearMap.mem_ker,
        KaroubiOneForms.ker_mk]
      exact derivation_mul_sub_mul_mem_bimoduleCommutator R A a b)

/-- Explicit `Submodule.liftQ` formula for `TauCeti.karoubiDifferential`. -/
theorem karoubiDifferential_def :
    karoubiDifferential R A =
      (commutatorSubmodule R A).liftQ
        ((KaroubiOneForms.mk R A).comp (RelativeOneForms.derivation R A).toLinearMap)
        ((commutatorSubmodule_le_ker_iff _).2 fun a b ↦ by
          rw [← sub_eq_zero, ← map_sub, LinearMap.comp_apply, ← LinearMap.mem_ker,
            KaroubiOneForms.ker_mk]
          exact derivation_mul_sub_mul_mem_bimoduleCommutator R A a b) := (rfl)

/-- Evaluation of `TauCeti.karoubiDifferential R A` on a cyclic quotient coset. -/
@[simp, grind =] theorem karoubiDifferential_mk (a : A) :
    karoubiDifferential R A (Submodule.Quotient.mk a) =
      KaroubiOneForms.mk R A (RelativeOneForms.derivation R A a) := (rfl)

end KaroubiNoncomm

/-! ### Comparison with Kähler differentials for commutative algebras -/

section KaroubiCommutative
variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

private theorem smul_left_mem_bimoduleCommutator (c : A) {ω : RelativeOneForms R A}
    (hω : ω ∈ bimoduleCommutator R A (RelativeOneForms R A)) :
    c • ω ∈ bimoduleCommutator R A (RelativeOneForms R A) := by
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨a, η⟩, rfl⟩ := hx; dsimp only
    have hcalc : c • (a • η - op a • η) = a • (c • η) - op a • (c • η) := by
      rw [smul_sub, ← mul_smul, mul_comm c a, mul_smul, smul_comm c (op a)]
    rw [hcalc]; exact smul_sub_op_smul_mem_bimoduleCommutator R A _ a (c • η)
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_comm c r]; exact Submodule.smul_mem _ r hx

private theorem smul_right_mem_bimoduleCommutator (b : Aᵐᵒᵖ) {ω : RelativeOneForms R A}
    (hω : ω ∈ bimoduleCommutator R A (RelativeOneForms R A)) :
    b • ω ∈ bimoduleCommutator R A (RelativeOneForms R A) := by
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨a, η⟩, rfl⟩ := hx; dsimp only
    have hcalc : b • (a • η - op a • η) = a • (b • η) - op a • (b • η) := by
      rw [smul_sub, ← smul_comm a b, ← mul_smul, ← op_unop b, ← op_mul, mul_comm a b.unop, op_mul,
        mul_smul, op_unop]
    rw [hcalc]; exact smul_sub_op_smul_mem_bimoduleCommutator R A _ a (b • η)
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_comm b r]; exact Submodule.smul_mem _ r hx

/-- When `A` is commutative, `bimoduleCommutator R A (RelativeOneForms R A)` is stable under the
full `(A ⊗[R] Aᵐᵒᵖ)`-action and therefore forms a left `(A ⊗[R] Aᵐᵒᵖ)`-submodule of
`RelativeOneForms R A`. -/
noncomputable def bimoduleCommutatorEnveloping :
    Submodule (A ⊗[R] Aᵐᵒᵖ) (RelativeOneForms R A) where
  carrier := bimoduleCommutator R A (RelativeOneForms R A)
  add_mem' hx hy := add_mem hx hy
  zero_mem' := zero_mem _
  smul_mem' z ω hω := by
    change z • ω ∈ bimoduleCommutator R A (RelativeOneForms R A)
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      have hfactor : (a ⊗ₜ[R] b : A ⊗[R] Aᵐᵒᵖ) • ω = a • (b • ω) := Subtype.ext <| by
        rw [Submodule.coe_smul_of_tower, smul_eq_mul, RelativeOneForms.coe_smul_left,
          RelativeOneForms.coe_smul_right, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul]
      rw [hfactor]
      exact smul_left_mem_bimoduleCommutator R A a (smul_right_mem_bimoduleCommutator R A b hω)
    | add u v hu hv => rw [add_smul]; exact add_mem hu hv

/-- Restricting scalars of `bimoduleCommutatorEnveloping R A` to `R` recovers
`bimoduleCommutator R A (RelativeOneForms R A)`. -/
@[simp, grind =] theorem restrictScalars_bimoduleCommutatorEnveloping :
    (bimoduleCommutatorEnveloping R A).restrictScalars R =
      bimoduleCommutator R A (RelativeOneForms R A) := (rfl)

namespace KaroubiOneForms

/-- Canonical `A`-module structure on `KaroubiOneForms R A` when `A` is commutative, on which the
descended left and right `A`-actions coincide. -/
noncomputable instance instModuleComm : Module A (KaroubiOneForms R A) where
  smul a x :=
    lift R A
      { toFun := fun ω ↦ mk R A (a • ω)
        map_add' := fun ω η ↦ by rw [smul_add, map_add]
        map_smul' := fun r ω ↦ by rw [RingHom.id_apply, smul_comm a r ω, map_smul] }
      (fun c ω ↦ by
        change mk R A (a • (c • ω)) = mk R A (a • (op c • ω))
        rw [← mul_smul, mul_comm a c, mul_smul, mk_smul_eq_mk_op_smul, smul_comm a (op c)]) x
  one_smul x := by
    obtain ⟨ω, rfl⟩ := mk_surjective R A x
    change lift R A _ _ (mk R A ω) = mk R A ω
    simp [lift_mk]
  mul_smul a b x := by
    obtain ⟨ω, rfl⟩ := mk_surjective R A x
    change lift R A _ _ (mk R A ω) = lift R A _ _ (lift R A _ _ (mk R A ω))
    simp [lift_mk, mul_smul]
  smul_zero a := by exact map_zero _
  smul_add a x y := by exact map_add _ x y
  add_smul a b x := by
    obtain ⟨ω, rfl⟩ := mk_surjective R A x
    change lift R A _ _ (mk R A ω) = lift R A _ _ (mk R A ω) + lift R A _ _ (mk R A ω)
    simp [lift_mk, add_smul]
  zero_smul x := by
    obtain ⟨ω, rfl⟩ := mk_surjective R A x
    change lift R A _ _ (mk R A ω) = 0
    simp [lift_mk]

/-- For commutative `A`, `KaroubiOneForms.mk R A` is equivariant for the left `A`-action. -/
@[simp, grind =] theorem mk_smul (a : A) (ω : RelativeOneForms R A) :
    mk R A (a • ω) = a • mk R A ω := by
  change mk R A (a • ω) = lift R A (N := KaroubiOneForms R A) _ _ (mk R A ω)
  rw [lift_mk]
  rfl

/-- For commutative `A`, `KaroubiOneForms.mk R A` sends the right `A`-action `op a • ω` to
`a • mk R A ω`. -/
@[simp, grind =] theorem mk_op_smul (a : A) (ω : RelativeOneForms R A) :
    mk R A (op a • ω) = a • mk R A ω := by rw [← mk_smul_eq_mk_op_smul, mk_smul]

/-- Scalar tower compatibility `IsScalarTower R A (KaroubiOneForms R A)` for commutative `A`. -/
noncomputable instance instIsScalarTowerComm : IsScalarTower R A (KaroubiOneForms R A) where
  smul_assoc r a x := by
    obtain ⟨ω, rfl⟩ := mk_surjective R A x
    rw [← mk_smul, ← mk_smul, ← (mk R A).map_smul, smul_assoc]

/-- For commutative `A`, `KaroubiOneForms R A` is spanned over `A` by the classes
`mk R A (RelativeOneForms.derivation R A a)`. -/
theorem span_range_mk_derivation :
    Submodule.span A (Set.range fun a : A ↦ mk R A (RelativeOneForms.derivation R A a)) = ⊤ := by
  rw [eq_top_iff]; rintro x -
  obtain ⟨ω, rfl⟩ := mk_surjective R A x
  have hω : ω ∈ Submodule.span A (Set.range (RelativeOneForms.derivation R A)) := by
    rw [RelativeOneForms.span_left_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem y hy => obtain ⟨a, rfl⟩ := hy; exact Submodule.subset_span ⟨a, rfl⟩
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul a y _ hy => rw [mk_smul]; exact Submodule.smul_mem _ a hy

variable {R A} in
/-- Two `A`-linear maps out of `KaroubiOneForms R A` (for commutative `A`) are equal when they
agree on `mk R A (RelativeOneForms.derivation R A a)` for every `a : A`. -/
theorem hom_ext_of_comm {N : Type*} [AddCommGroup N] [Module A N]
    {f g : KaroubiOneForms R A →ₗ[A] N}
    (h : ∀ a : A,
      f (mk R A (RelativeOneForms.derivation R A a)) =
        g (mk R A (RelativeOneForms.derivation R A a))) : f = g := by
  apply LinearMap.ext; intro x
  have hx : x ∈ Submodule.span A
      (Set.range fun a : A ↦ mk R A (RelativeOneForms.derivation R A a)) := by
    rw [span_range_mk_derivation]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨a, rfl⟩ := hy; exact h a
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul a y _ hy => simp [hy]

end KaroubiOneForms

private noncomputable def karoubiSymmDerivation : Derivation R A (KaroubiOneForms R A) where
  toLinearMap := (KaroubiOneForms.mk R A).comp (RelativeOneForms.derivation R A).toLinearMap
  map_one_eq_zero' := by simp
  leibniz' a b := by
    simp only [LinearMap.comp_apply, BimoduleDerivation.coe_toLinearMap,
      BimoduleDerivation.leibniz, map_add, KaroubiOneForms.mk_smul, KaroubiOneForms.mk_op_smul]

private def SymmKaehler : Type _ := Ω[A⁄R]

private noncomputable instance instAddCommGroupSymmKaehler : AddCommGroup (SymmKaehler R A) :=
  inferInstanceAs (AddCommGroup Ω[A⁄R])

private noncomputable instance instModuleGroundSymmKaehler : Module R (SymmKaehler R A) :=
  inferInstanceAs (Module R Ω[A⁄R])

private noncomputable def symmKaehlerOf : Ω[A⁄R] ≃ₗ[R] SymmKaehler R A := LinearEquiv.refl R Ω[A⁄R]

private noncomputable instance instModuleLeftSymmKaehler : Module A (SymmKaehler R A) :=
  inferInstanceAs (Module A Ω[A⁄R])

private noncomputable instance instIsScalarTowerLeftSymmKaehler :
    IsScalarTower R A (SymmKaehler R A) :=
  inferInstanceAs (IsScalarTower R A Ω[A⁄R])

private noncomputable instance instModuleRightSymmKaehler : Module Aᵐᵒᵖ (SymmKaehler R A) :=
  Module.compHom Ω[A⁄R] (RingEquiv.toOpposite A).symm.toRingHom

private noncomputable instance instIsScalarTowerRightSymmKaehler :
    IsScalarTower R Aᵐᵒᵖ (SymmKaehler R A) :=
  IsScalarTower.of_algebraMap_smul fun r (m : Ω[A⁄R]) ↦ algebraMap_smul A r m

private noncomputable instance instSMulCommClassSymmKaehler :
    SMulCommClass A Aᵐᵒᵖ (SymmKaehler R A) where
  smul_comm a b (m : Ω[A⁄R]) := by
    change a • (b.unop • m) = b.unop • (a • m)
    rw [← mul_smul, mul_comm a b.unop, mul_smul]

private noncomputable def kaehlerBimoduleDerivation : BimoduleDerivation R A (SymmKaehler R A) where
  toLinearMap := (symmKaehlerOf R A).toLinearMap.comp (KaehlerDifferential.D R A).toLinearMap
  map_one_eq_zero' := by simp
  leibniz' a b := (KaehlerDifferential.D R A).leibniz a b

private noncomputable def kaehlerLiftLinear : RelativeOneForms R A →ₗ[R] Ω[A⁄R] :=
  (symmKaehlerOf R A).symm.toLinearMap.comp
    ((BimoduleEnveloping.of R A (SymmKaehler R A)).symm.toLinearMap.comp
      (((RelativeOneForms.bimoduleLiftEquiv R A (SymmKaehler R A)).symm
        (kaehlerBimoduleDerivation R A)).restrictScalars R))

private theorem kaehlerLiftLinear_smul_left (a : A) (ω : RelativeOneForms R A) :
    kaehlerLiftLinear R A (a • ω) = a • kaehlerLiftLinear R A ω := by
  have ha : a • ω = (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • ω :=
    Subtype.ext (RelativeOneForms.coe_smul_left R A a ω)
  rw [ha]
  simp only [kaehlerLiftLinear, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_toLinearMap]
  rw [LinearMap.map_smul, BimoduleEnveloping.symm_smul_tmul, one_smul]
  rfl

private theorem kaehlerLiftLinear_smul_right (a : A) (ω : RelativeOneForms R A) :
    kaehlerLiftLinear R A (op a • ω) = a • kaehlerLiftLinear R A ω := by
  have hb : op a • ω = ((1 : A) ⊗ₜ[R] op a) • ω :=
    Subtype.ext (RelativeOneForms.coe_smul_right R A (op a) ω)
  rw [hb]
  simp only [kaehlerLiftLinear, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_toLinearMap]
  rw [LinearMap.map_smul, BimoduleEnveloping.symm_smul_tmul, one_smul]
  rfl

private noncomputable def karoubiToKaehler : KaroubiOneForms R A →ₗ[A] Ω[A⁄R] :=
  let κR := KaroubiOneForms.lift R A (kaehlerLiftLinear R A)
    (fun a ω ↦ (kaehlerLiftLinear_smul_left R A a ω).trans
      (kaehlerLiftLinear_smul_right R A a ω).symm)
  { toFun := κR
    map_add' := κR.map_add
    map_smul' := fun a x ↦ by
      obtain ⟨ω, rfl⟩ := KaroubiOneForms.mk_surjective R A x
      rw [RingHom.id_apply, ← KaroubiOneForms.mk_smul]
      change κR (KaroubiOneForms.mk R A (a • ω)) = a • κR (KaroubiOneForms.mk R A ω)
      rw [KaroubiOneForms.lift_mk, KaroubiOneForms.lift_mk, kaehlerLiftLinear_smul_left] }

private theorem karoubiToKaehler_mk_derivation (a : A) :
    karoubiToKaehler R A (KaroubiOneForms.mk R A (RelativeOneForms.derivation R A a)) =
      KaehlerDifferential.D R A a := by
  dsimp only [karoubiToKaehler, LinearMap.coe_mk, AddHom.coe_mk]
  rw [KaroubiOneForms.lift_mk]
  simp only [kaehlerLiftLinear, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_toLinearMap]
  rw [RelativeOneForms.bimoduleLiftEquiv_symm_derivation, LinearEquiv.symm_apply_apply]
  rfl

/-- Comparison theorem between Karoubi's noncommutative de Rham one-forms and Kähler differentials:
for a commutative `R`-algebra `A`, there is a canonical `A`-linear isomorphism
`KaroubiOneForms R A ≃ₗ[A] Ω[A⁄R]` sending `mk (derivation a)` to `KaehlerDifferential.D R A a`. -/
noncomputable def karoubiOneFormsEquivKaehler : KaroubiOneForms R A ≃ₗ[A] Ω[A⁄R] :=
  let Ψ : Ω[A⁄R] →ₗ[A] KaroubiOneForms R A :=
    (karoubiSymmDerivation R A).liftKaehlerDifferential
  have hΨ_der : ∀ a : A, Ψ (KaehlerDifferential.D R A a) =
      KaroubiOneForms.mk R A (RelativeOneForms.derivation R A a) :=
    Derivation.liftKaehlerDifferential_comp_D (karoubiSymmDerivation R A)
  LinearEquiv.ofLinearMap (karoubiToKaehler R A) Ψ
    (by
      apply Derivation.liftKaehlerDifferential_unique
      ext a; simp [hΨ_der, karoubiToKaehler_mk_derivation])
    (KaroubiOneForms.hom_ext_of_comm fun a ↦ by
      simp [karoubiToKaehler_mk_derivation, hΨ_der])

/-- Forward action of `karoubiOneFormsEquivKaehler R A` on `mk (derivation a)`. -/
@[simp, grind =] theorem karoubiOneFormsEquivKaehler_mk_derivation (a : A) :
    karoubiOneFormsEquivKaehler R A
        (KaroubiOneForms.mk R A (RelativeOneForms.derivation R A a)) =
      KaehlerDifferential.D R A a :=
  karoubiToKaehler_mk_derivation R A a

/-- Inverse action of `karoubiOneFormsEquivKaehler R A` on `KaehlerDifferential.D R A a`. -/
@[simp, grind =] theorem karoubiOneFormsEquivKaehler_symm_D (a : A) :
    (karoubiOneFormsEquivKaehler R A).symm (KaehlerDifferential.D R A a) =
      KaroubiOneForms.mk R A (RelativeOneForms.derivation R A a) :=
  Derivation.liftKaehlerDifferential_comp_D (karoubiSymmDerivation R A) a

variable {R A} in
/-- Uniqueness of the `A`-linear comparison map `KaroubiOneForms R A →ₗ[A] Ω[A⁄R]` sending
`mk (derivation a)` to `KaehlerDifferential.D R A a`. -/
theorem eq_karoubiOneFormsEquivKaehler_of_mk_derivation
    {f : KaroubiOneForms R A →ₗ[A] Ω[A⁄R]}
    (hf : ∀ a : A,
      f (KaroubiOneForms.mk R A (RelativeOneForms.derivation R A a)) =
        KaehlerDifferential.D R A a) :
    f = (karoubiOneFormsEquivKaehler R A).toLinearMap :=
  KaroubiOneForms.hom_ext_of_comm fun a ↦
    (hf a).trans (karoubiOneFormsEquivKaehler_mk_derivation R A a).symm

end KaroubiCommutative

/-! ### Non-vacuity and boundary witnesses -/

namespace KaroubiOneForms

/-- Karoubi one-forms of any commutative ring over itself vanish. -/
instance instSubsingletonSelf (R : Type*) [CommRing R] :
    Subsingleton (KaroubiOneForms R R) := by
  refine (subsingleton_iff_forall_eq 0).mpr fun x ↦ ?_
  obtain ⟨ω, rfl⟩ := mk_surjective R R x
  rw [Subsingleton.elim ω 0, map_zero]

/-- Concrete boundary witness: `KaroubiOneForms ℤ ℤ` is a subsingleton. -/
theorem subsingleton_int : Subsingleton (KaroubiOneForms ℤ ℤ) := inferInstance

/-- Karoubi one-forms of `Polynomial R` over any nontrivial commutative ring `R` are nontrivial. -/
instance instNontrivialPolynomial (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (KaroubiOneForms R (Polynomial R)) := by
  let Dpoly : Derivation R (Polynomial R) (Polynomial R) :=
    { toLinearMap := Polynomial.derivative
      map_one_eq_zero' := Polynomial.derivative_one
      leibniz' := fun p q ↦ by
        rw [Polynomial.derivative_mul, smul_eq_mul, smul_eq_mul, mul_comm q, add_comm] }
  let ev : KaroubiOneForms R (Polynomial R) →ₗ[Polynomial R] Polynomial R :=
    Dpoly.liftKaehlerDifferential.comp
      (karoubiOneFormsEquivKaehler R (Polynomial R)).toLinearMap
  refine ⟨⟨mk R (Polynomial R) (RelativeOneForms.derivation R (Polynomial R) Polynomial.X), 0,
    fun h ↦ ?_⟩⟩
  have hev : ev (mk R (Polynomial R)
      (RelativeOneForms.derivation R (Polynomial R) Polynomial.X)) = ev 0 := congrArg ev h
  have hval : ev (mk R (Polynomial R)
      (RelativeOneForms.derivation R (Polynomial R) Polynomial.X)) = 1 := by simp [ev, Dpoly]
  rw [hval, map_zero] at hev
  exact one_ne_zero hev

/-- Concrete nontrivial witness: `KaroubiOneForms ℤ (Polynomial ℤ)` is nontrivial. -/
theorem nontrivial_int_polynomial :
    Nontrivial (KaroubiOneForms ℤ (Polynomial ℤ)) := inferInstance

end KaroubiOneForms

end TauCeti
