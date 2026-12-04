module

public import PaperLib.Algebra.QuantizationMomentumMap.Basic
public import Mathlib.Algebra.Lie.Character

import TauCeti.Algebra.Lie.UniversalEnveloping.Basic

/-!
# Quantum Hamiltonian Reduction and Endomorphism Duality

Given a Lie algebra `L` over a commutative ring `R`, an associative unital `R`-algebra `A`, a
derivation action `ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A`, a quantum momentum map
`Φ : L →ₗ⁅R⁆ A` for `ρ`, and a Lie algebra character `χ : LieAlgebra.LieCharacter R L`, algebraic
quantum Hamiltonian reduction replaces the vanishing locus of `Φ - χ` by the left ideal
`Φ.momentumLeftIdeal χ = Ideal.span (Set.range (Φ.shiftCharacter χ))`, passes to its idealizer
subalgebra `Φ.momentumIdealizer χ`, and forms the associative unital quotient `R`-algebra
`Φ.QuantumReduction χ = Φ.momentumIdealizer χ ⧸ Φ.momentumReductionIdeal χ`.

This module establishes:
- character-shifted quantum momentum maps `LieHom.shiftCharacter`, quantum momentum left ideals
  `LieHom.momentumLeftIdeal`, and momentum idealizer subalgebras `LieHom.momentumIdealizer`;
- `ρ(L)`-derivation stability of `Φ.momentumLeftIdeal χ`, the three-way characterization of
  `Φ.momentumIdealizer χ` (via full left-ideal right multiplication, generator right multiplication,
  and `ρ(L)`-derivations landing in `Φ.momentumLeftIdeal χ`), inclusions of `Φ.momentumLeftIdeal χ`
  and `ρ.derivationInvariants` into `Φ.momentumIdealizer χ`, two-sidedness of the trace ideal
  `Φ.momentumReductionIdeal χ`, and the quantum Hamiltonian reduction algebra
  `LieHom.QuantumReduction`;
- the canonical opposite endomorphism `R`-algebra isomorphism
  `Φ.QuantumReduction χ ≃ₐ[R] (Module.End A (A ⧸ Φ.momentumLeftIdeal χ))ᵐᵒᵖ`, the quantum Kirwan
  homomorphism `ρ.derivationInvariants →ₐ[R] Φ.QuantumReduction χ` with kernel `A^L ∩ J_χ`,
  universal enveloping congruence `lift R Φ u - algebraMap R A (lift R χ u) ∈ Φ.momentumLeftIdeal χ`
  specializing central elements `z ∈ Z(U(L))` under the Kirwan map to scalars `lift R χ z`, and
  explicit strictness and nonzero idempotent witnesses on `Matrix (Fin 2) (Fin 2) R` over any
  `[Nontrivial R]`.

## Main declarations

- `LieHom.shiftCharacter`, `LieHom.IsQuantumMomentumMap.shiftCharacter`: character-shifted Lie
  homomorphism `x ↦ Φ x - algebraMap R A (χ x)` preserving the quantum momentum map property.
- `LieHom.momentumLeftIdeal`, `LieHom.momentumIdealizer`, `LieHom.momentumReductionIdeal`:
  quantum momentum left ideal `J_χ`, momentum idealizer subalgebra `N_A(J_χ)`, and two-sided trace
  ideal inside `N_A(J_χ)`.
- `LieHom.IsQuantumMomentumMap.apply_mem_momentumLeftIdeal`,
  `LieHom.mem_momentumIdealizer_iff_shiftCharacter_mul_mem`,
  `LieHom.IsQuantumMomentumMap.mem_momentumIdealizer_iff_apply_mem`: derivation stability of `J_χ`
  and the three-way characterization of `N_A(J_χ)`.
- `LieHom.QuantumReduction`, `LieHom.quantumReductionMk`: quantum Hamiltonian reduction `R`-algebra
  `N_A(J_χ) ⧸ J_χ` and its quotient `R`-algebra homomorphism.
- `LieHom.momentumIdealizerToEndMulOpAlgHom`, `LieHom.quantumReductionEndMulOpAlgEquiv`: opposite
  endomorphism duality `Φ.QuantumReduction χ ≃ₐ[R] (Module.End A (A ⧸ Φ.momentumLeftIdeal χ))ᵐᵒᵖ`.
- `LieHom.IsQuantumMomentumMap.quantumKirwanHom`,
  `LieHom.lift_sub_algebraMap_lift_mem_momentumLeftIdeal`,
  `LieHom.IsQuantumMomentumMap.quantumKirwanHom_harishChandra`: quantum Kirwan homomorphism,
  universal enveloping congruence modulo `J_χ`, and central character specialization.
- `LieHom.matrixBottomRightUnit`, `LieHom.matrixBottomRightReduced`: bottom-right matrix unit
  witness on `Matrix (Fin 2) (Fin 2) R` for `LieHom.matrixDiagZeroLieHom` realizing strict
  inclusions `⊥ < J_0 < N_A(J_0) < ⊤`, nontriviality of `QuantumReduction`, and an explicit nonzero
  reduced idempotent over any `[Nontrivial R]`.
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieHom

section Reduction

variable {R L A : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Ring A] [Algebra R A]

/-- Character-shifted Lie algebra homomorphism `Φ_χ : L →ₗ⁅R⁆ A` sending `x` to
`Φ x - algebraMap R A (χ x)` for a Lie algebra character `χ : LieAlgebra.LieCharacter R L`. -/
def shiftCharacter (Φ : L →ₗ⁅R⁆ A) (χ : LieAlgebra.LieCharacter R L) : L →ₗ⁅R⁆ A where
  toFun x := Φ x - algebraMap R A (χ x)
  map_add' x y := by
    simp only [map_add]
    abel
  map_smul' r x := by
    simp only [map_smul, RingHom.id_apply, Algebra.algebraMap_eq_smul_one, smul_sub, smul_assoc]
  map_lie' {x y} := by
    rw [LieAlgebra.lieCharacter_apply_lie, map_zero, sub_zero, Φ.map_lie]
    simp only [LieRing.of_associative_ring_bracket, sub_mul, mul_sub]
    rw [Algebra.commutes (χ x) (Φ y), Algebra.commutes (χ y) (Φ x),
      Algebra.commutes (χ x) (algebraMap R A (χ y))]
    abel

/-- Definitional characterization of `LieHom.shiftCharacter` as an underlying function `L → A`. -/
theorem shiftCharacter_def (Φ : L →ₗ⁅R⁆ A) (χ : LieAlgebra.LieCharacter R L) :
    (Φ.shiftCharacter χ : L → A) = fun x ↦ Φ x - algebraMap R A (χ x) :=
  (rfl)

/-- Pointwise evaluation of `LieHom.shiftCharacter`. -/
@[simp, grind =]
theorem shiftCharacter_apply (Φ : L →ₗ⁅R⁆ A) (χ : LieAlgebra.LieCharacter R L) (x : L) :
    Φ.shiftCharacter χ x = Φ x - algebraMap R A (χ x) :=
  (rfl)

/-- Shifting `Φ` by the zero character recovers `Φ`. -/
@[simp]
theorem shiftCharacter_zero (Φ : L →ₗ⁅R⁆ A) :
    Φ.shiftCharacter 0 = Φ := by
  ext x
  simp

/-- Shifting a quantum momentum map `Φ` by any Lie algebra character `χ` yields a quantum momentum
map for the same derivation action `ρ`. -/
theorem IsQuantumMomentumMap.shiftCharacter
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ : L →ₗ⁅R⁆ A}
    (hΦ : Φ.IsQuantumMomentumMap ρ) (χ : LieAlgebra.LieCharacter R L) :
    (Φ.shiftCharacter χ).IsQuantumMomentumMap ρ := by
  rw [isQuantumMomentumMap_iff]
  intro x a
  rw [shiftCharacter_apply, sub_mul, mul_sub, Algebra.commutes (χ x) a, ← hΦ.mul_sub_mul x a]
  abel

/-- The **quantum momentum left ideal** `J_χ = A · {Φ x - χ(x) 1_A | x : L}` generated as a left
ideal of `A` by the image of `Φ.shiftCharacter χ`. -/
def momentumLeftIdeal (Φ : L →ₗ⁅R⁆ A) (χ : LieAlgebra.LieCharacter R L) : Ideal A :=
  Ideal.span (Set.range (Φ.shiftCharacter χ))

/-- Definitional characterization of `LieHom.momentumLeftIdeal`. -/
theorem momentumLeftIdeal_def (Φ : L →ₗ⁅R⁆ A) (χ : LieAlgebra.LieCharacter R L) :
    Φ.momentumLeftIdeal χ = Ideal.span (Set.range (Φ.shiftCharacter χ)) :=
  (rfl)

/-- Every character-shifted generator `Φ x - algebraMap R A (χ x)` belongs to
`Φ.momentumLeftIdeal χ`. -/
theorem shiftCharacter_mem_momentumLeftIdeal (Φ : L →ₗ⁅R⁆ A)
    (χ : LieAlgebra.LieCharacter R L) (x : L) :
    Φ x - algebraMap R A (χ x) ∈ Φ.momentumLeftIdeal χ :=
  Ideal.subset_span ⟨x, rfl⟩

/-- Left multiples `a * (Φ x - algebraMap R A (χ x))` belong to `Φ.momentumLeftIdeal χ`. -/
theorem mul_shiftCharacter_mem_momentumLeftIdeal (Φ : L →ₗ⁅R⁆ A)
    (χ : LieAlgebra.LieCharacter R L) (a : A) (x : L) :
    a * (Φ x - algebraMap R A (χ x)) ∈ Φ.momentumLeftIdeal χ :=
  (Φ.momentumLeftIdeal χ).mul_mem_left a (Φ.shiftCharacter_mem_momentumLeftIdeal χ x)

/-- The **momentum idealizer** `N_A(J_χ)` of `Φ.momentumLeftIdeal χ` in `A`, consisting of all
elements `a : A` whose right multiplication preserves the left ideal `Φ.momentumLeftIdeal χ`,
packaged as a unital `R`-subalgebra of `A`. -/
def momentumIdealizer (Φ : L →ₗ⁅R⁆ A) (χ : LieAlgebra.LieCharacter R L) : Subalgebra R A where
  carrier := {a : A | ∀ u ∈ Φ.momentumLeftIdeal χ, u * a ∈ Φ.momentumLeftIdeal χ}
  mul_mem' {a b} ha hb u hu := by
    rw [← mul_assoc]
    exact hb (u * a) (ha u hu)
  one_mem' u hu := by
    simpa only [mul_one] using hu
  add_mem' {a b} ha hb u hu := by
    rw [mul_add]
    exact (Φ.momentumLeftIdeal χ).add_mem (ha u hu) (hb u hu)
  zero_mem' u _ := by
    rw [mul_zero]
    exact (Φ.momentumLeftIdeal χ).zero_mem
  algebraMap_mem' r u hu := by
    rw [← Algebra.commutes r u]
    exact (Φ.momentumLeftIdeal χ).mul_mem_left (algebraMap R A r) hu

/-- Definitional characterization of the carrier of `LieHom.momentumIdealizer`. -/
theorem momentumIdealizer_def (Φ : L →ₗ⁅R⁆ A) (χ : LieAlgebra.LieCharacter R L) :
    (Φ.momentumIdealizer χ : Set A) =
      {a : A | ∀ u ∈ Φ.momentumLeftIdeal χ, u * a ∈ Φ.momentumLeftIdeal χ} :=
  (rfl)

/-- Membership in `Φ.momentumIdealizer χ` holds iff right multiplication preserves
`Φ.momentumLeftIdeal χ`. -/
@[simp, grind =]
theorem mem_momentumIdealizer_iff {Φ : L →ₗ⁅R⁆ A} {χ : LieAlgebra.LieCharacter R L} {a : A} :
    a ∈ Φ.momentumIdealizer χ ↔
      ∀ u ∈ Φ.momentumLeftIdeal χ, u * a ∈ Φ.momentumLeftIdeal χ :=
  Iff.rfl

/-- Derivation stability of the quantum momentum left ideal `J_χ`: if `Φ` is a quantum momentum map
for `ρ`, then every derivation `ρ x` (`x : L`) maps `Φ.momentumLeftIdeal χ` into itself. -/
theorem IsQuantumMomentumMap.apply_mem_momentumLeftIdeal
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ : L →ₗ⁅R⁆ A}
    (hΦ : Φ.IsQuantumMomentumMap ρ) (χ : LieAlgebra.LieCharacter R L) (x : L)
    {u : A} (hu : u ∈ Φ.momentumLeftIdeal χ) :
    (ρ x : Module.End R A) u ∈ Φ.momentumLeftIdeal χ := by
  have hΦχ : (Φ.shiftCharacter χ).IsQuantumMomentumMap ρ := hΦ.shiftCharacter χ
  rw [momentumLeftIdeal_def] at hu ⊢
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨y, rfl⟩ := hv
    rw [hΦχ.apply_map_eq_map_lie x y]
    exact Ideal.subset_span ⟨⁅x, y⁆, rfl⟩
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add v w _ _ ihv ihw =>
    rw [map_add]
    exact Submodule.add_mem _ ihv ihw
  | smul b v hv ihv =>
    rw [smul_eq_mul, TauCeti.derivationLieAlgebra.leibniz]
    exact Submodule.add_mem _ (Ideal.mul_mem_left _ _ hv) (Ideal.mul_mem_left _ b ihv)

/-- Under a quantum momentum map `Φ` for `ρ`, every derivation `ρ x` belongs to the Lie subalgebra
`TauCeti.stableDerivations R ((Φ.momentumLeftIdeal χ).restrictScalars R)` preserving `J_χ`. -/
theorem IsQuantumMomentumMap.mem_stableDerivations_momentumLeftIdeal
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ : L →ₗ⁅R⁆ A}
    (hΦ : Φ.IsQuantumMomentumMap ρ) (χ : LieAlgebra.LieCharacter R L) (x : L) :
    ρ x ∈ TauCeti.stableDerivations R ((Φ.momentumLeftIdeal χ).restrictScalars R) := by
  rw [TauCeti.mem_stableDerivations]
  intro u hu
  exact hΦ.apply_mem_momentumLeftIdeal χ x hu

/-- Generator criterion for `LieHom.momentumIdealizer`: an element `a : A` belongs to
`Φ.momentumIdealizer χ` if and only if right multiplication by `a` maps every shifted generator
`Φ x - algebraMap R A (χ x)` into `Φ.momentumLeftIdeal χ`. -/
theorem mem_momentumIdealizer_iff_shiftCharacter_mul_mem
    {Φ : L →ₗ⁅R⁆ A} {χ : LieAlgebra.LieCharacter R L} {a : A} :
    a ∈ Φ.momentumIdealizer χ ↔
      ∀ x : L, (Φ x - algebraMap R A (χ x)) * a ∈ Φ.momentumLeftIdeal χ := by
  rw [mem_momentumIdealizer_iff]
  refine ⟨fun ha x ↦ ha _ (Φ.shiftCharacter_mem_momentumLeftIdeal χ x), fun ha u hu ↦ ?_⟩
  rw [momentumLeftIdeal_def] at hu ⊢
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x, rfl⟩ := hv
    exact ha x
  | zero =>
    rw [zero_mul]
    exact Submodule.zero_mem _
  | add v w _ _ ihv ihw =>
    rw [add_mul]
    exact Submodule.add_mem _ ihv ihw
  | smul b v _ ihv =>
    rw [smul_eq_mul, mul_assoc]
    exact Ideal.mul_mem_left _ b ihv

/-- Derivation criterion for `LieHom.momentumIdealizer`: under a quantum momentum map `Φ` for `ρ`,
an element `a : A` belongs to `Φ.momentumIdealizer χ` if and only if `(ρ x : Module.End R A) a`
lies in `Φ.momentumLeftIdeal χ` for every `x : L`. -/
theorem IsQuantumMomentumMap.mem_momentumIdealizer_iff_apply_mem
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ : L →ₗ⁅R⁆ A}
    (hΦ : Φ.IsQuantumMomentumMap ρ) (χ : LieAlgebra.LieCharacter R L) {a : A} :
    a ∈ Φ.momentumIdealizer χ ↔
      ∀ x : L, (ρ x : Module.End R A) a ∈ Φ.momentumLeftIdeal χ := by
  rw [mem_momentumIdealizer_iff_shiftCharacter_mul_mem]
  have hΦχ : (Φ.shiftCharacter χ).IsQuantumMomentumMap ρ := hΦ.shiftCharacter χ
  refine forall_congr' fun x ↦ ?_
  have hcomm : (Φ x - algebraMap R A (χ x)) * a =
      a * (Φ x - algebraMap R A (χ x)) + (ρ x : Module.End R A) a := by
    have hsub := hΦχ.mul_sub_mul x a
    rw [shiftCharacter_apply] at hsub
    rw [← hsub]
    abel
  rw [hcomm]
  exact Submodule.add_mem_iff_right (Φ.momentumLeftIdeal χ)
    (Φ.mul_shiftCharacter_mem_momentumLeftIdeal χ a x)

/-- Every element of the left ideal `Φ.momentumLeftIdeal χ` belongs to `Φ.momentumIdealizer χ`. -/
theorem momentumLeftIdeal_le_momentumIdealizer
    {Φ : L →ₗ⁅R⁆ A} {χ : LieAlgebra.LieCharacter R L}
    {u : A} (hu : u ∈ Φ.momentumLeftIdeal χ) :
    u ∈ Φ.momentumIdealizer χ :=
  mem_momentumIdealizer_iff.mpr fun v _ ↦ (Φ.momentumLeftIdeal χ).mul_mem_left v hu

/-- Under a quantum momentum map `Φ` for `ρ`, the `L`-invariant subalgebra `ρ.derivationInvariants`
is contained in `Φ.momentumIdealizer χ`. -/
theorem IsQuantumMomentumMap.derivationInvariants_le_momentumIdealizer
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ : L →ₗ⁅R⁆ A}
    (hΦ : Φ.IsQuantumMomentumMap ρ) (χ : LieAlgebra.LieCharacter R L) :
    ρ.derivationInvariants ≤ Φ.momentumIdealizer χ := by
  intro a ha
  rw [hΦ.mem_momentumIdealizer_iff_apply_mem χ]
  intro x
  rw [mem_derivationInvariants_iff.mp ha x]
  exact (Φ.momentumLeftIdeal χ).zero_mem

/-- The trace ideal `J_χ ∩ N_A(J_χ)` of `Φ.momentumLeftIdeal χ` inside `Φ.momentumIdealizer χ`,
defined by pulling back `Φ.momentumLeftIdeal χ` along the subalgebra inclusion. -/
def momentumReductionIdeal (Φ : L →ₗ⁅R⁆ A) (χ : LieAlgebra.LieCharacter R L) :
    Ideal (Φ.momentumIdealizer χ) :=
  (Φ.momentumLeftIdeal χ).comap ((Φ.momentumIdealizer χ).val : Φ.momentumIdealizer χ →+* A)

/-- Definitional characterization of `LieHom.momentumReductionIdeal`. -/
theorem momentumReductionIdeal_def (Φ : L →ₗ⁅R⁆ A) (χ : LieAlgebra.LieCharacter R L) :
    Φ.momentumReductionIdeal χ =
      (Φ.momentumLeftIdeal χ).comap ((Φ.momentumIdealizer χ).val : Φ.momentumIdealizer χ →+* A) :=
  (rfl)

/-- Membership in `Φ.momentumReductionIdeal χ` holds iff the underlying element of `A` lies in
`Φ.momentumLeftIdeal χ`. -/
@[simp, grind =]
theorem mem_momentumReductionIdeal_iff {Φ : L →ₗ⁅R⁆ A} {χ : LieAlgebra.LieCharacter R L}
    {x : Φ.momentumIdealizer χ} :
    x ∈ Φ.momentumReductionIdeal χ ↔ (x : A) ∈ Φ.momentumLeftIdeal χ :=
  Iff.rfl

/-- Inside `Φ.momentumIdealizer χ`, the trace ideal `Φ.momentumReductionIdeal χ` is two-sided. -/
instance instIsTwoSidedMomentumReductionIdeal (Φ : L →ₗ⁅R⁆ A) (χ : LieAlgebra.LieCharacter R L) :
    (Φ.momentumReductionIdeal χ).IsTwoSided where
  mul_mem_of_left {a} b ha := b.2 (a : A) ha

/-- The **quantum Hamiltonian reduction** algebra `A //_χ L = N_A(J_χ) ⧸ J_χ` of `A` along `Φ` at
character `χ`, realized as the quotient of `Φ.momentumIdealizer χ` by its two-sided ideal
`Φ.momentumReductionIdeal χ`. -/
abbrev QuantumReduction (Φ : L →ₗ⁅R⁆ A) (χ : LieAlgebra.LieCharacter R L) : Type _ :=
  Φ.momentumIdealizer χ ⧸ Φ.momentumReductionIdeal χ

/-- The canonical surjective quotient `R`-algebra homomorphism
`N_A(J_χ) →ₐ[R] Φ.QuantumReduction χ`. -/
def quantumReductionMk (Φ : L →ₗ⁅R⁆ A) (χ : LieAlgebra.LieCharacter R L) :
    Φ.momentumIdealizer χ →ₐ[R] Φ.QuantumReduction χ :=
  Ideal.Quotient.mkₐ R (Φ.momentumReductionIdeal χ)

/-- Definitional characterization of `LieHom.quantumReductionMk`. -/
theorem quantumReductionMk_def (Φ : L →ₗ⁅R⁆ A) (χ : LieAlgebra.LieCharacter R L) :
    Φ.quantumReductionMk χ = Ideal.Quotient.mkₐ R (Φ.momentumReductionIdeal χ) :=
  (rfl)

/-- Surjectivity of the quotient map `Φ.quantumReductionMk χ`. -/
theorem quantumReductionMk_surjective (Φ : L →ₗ⁅R⁆ A) (χ : LieAlgebra.LieCharacter R L) :
    Function.Surjective (Φ.quantumReductionMk χ) :=
  Ideal.Quotient.mkₐ_surjective R (Φ.momentumReductionIdeal χ)

/-- An idealizer element maps to `0` in `Φ.QuantumReduction χ` iff its image in `A` belongs to
`Φ.momentumLeftIdeal χ`. -/
@[grind =]
theorem quantumReductionMk_eq_zero_iff {Φ : L →ₗ⁅R⁆ A} {χ : LieAlgebra.LieCharacter R L}
    {a : Φ.momentumIdealizer χ} :
    Φ.quantumReductionMk χ a = 0 ↔ (a : A) ∈ Φ.momentumLeftIdeal χ := by
  rw [quantumReductionMk_def, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
    mem_momentumReductionIdeal_iff]

private def rightMulQuotientEnd (Φ : L →ₗ⁅R⁆ A) (χ : LieAlgebra.LieCharacter R L)
    (a : Φ.momentumIdealizer χ) : Module.End A (A ⧸ Φ.momentumLeftIdeal χ) :=
  (Φ.momentumLeftIdeal χ).liftQ
    ((Φ.momentumLeftIdeal χ).mkQ.comp (LinearMap.mulRight A (a : A)))
    (by
      intro u hu
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulRight_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact a.2 u hu)

@[simp]
private theorem rightMulQuotientEnd_mk (Φ : L →ₗ⁅R⁆ A) (χ : LieAlgebra.LieCharacter R L)
    (a : Φ.momentumIdealizer χ) (b : A) :
    rightMulQuotientEnd Φ χ a (Submodule.Quotient.mk b) = Submodule.Quotient.mk (b * (a : A)) :=
  rfl

/-- Unital `R`-algebra homomorphism `N_A(J_χ) →ₐ[R] (Module.End A (A ⧸ J_χ))ᵐᵒᵖ` sending an
idealizer element `a` to right multiplication `b + J_χ ↦ b * a + J_χ` on the cyclic left
`A`-module `A ⧸ J_χ`. -/
def momentumIdealizerToEndMulOpAlgHom (Φ : L →ₗ⁅R⁆ A) (χ : LieAlgebra.LieCharacter R L) :
    Φ.momentumIdealizer χ →ₐ[R] (Module.End A (A ⧸ Φ.momentumLeftIdeal χ))ᵐᵒᵖ where
  toFun a := MulOpposite.op (rightMulQuotientEnd Φ χ a)
  map_one' := by
    apply MulOpposite.unop_injective
    refine Submodule.quot_hom_ext _ _ _ fun b ↦ ?_
    simp
  map_mul' a₁ a₂ := by
    apply MulOpposite.unop_injective
    refine Submodule.quot_hom_ext _ _ _ fun b ↦ ?_
    simp [mul_assoc]
  map_zero' := by
    apply MulOpposite.unop_injective
    refine Submodule.quot_hom_ext _ _ _ fun b ↦ ?_
    simp
  map_add' a₁ a₂ := by
    apply MulOpposite.unop_injective
    refine Submodule.quot_hom_ext _ _ _ fun b ↦ ?_
    simp [mul_add]
  commutes' r := by
    apply MulOpposite.unop_injective
    refine Submodule.quot_hom_ext _ _ _ fun b ↦ ?_
    simp only [MulOpposite.unop_op, rightMulQuotientEnd_mk, Subalgebra.coe_algebraMap,
      ← Algebra.commutes r b, MulOpposite.algebraMap_apply, Module.algebraMap_end_apply]
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rfl

/-- Action of `MulOpposite.unop (Φ.momentumIdealizerToEndMulOpAlgHom χ a)` on left-ideal cosets. -/
@[simp, grind =]
theorem unop_momentumIdealizerToEndMulOpAlgHom_apply (Φ : L →ₗ⁅R⁆ A)
    (χ : LieAlgebra.LieCharacter R L) (a : Φ.momentumIdealizer χ) (b : A) :
    (MulOpposite.unop (Φ.momentumIdealizerToEndMulOpAlgHom χ a)) (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk (b * (a : A)) :=
  (rfl)

private theorem out_apply_one_mem_momentumIdealizer (Φ : L →ₗ⁅R⁆ A)
    (χ : LieAlgebra.LieCharacter R L)
    (T : (Module.End A (A ⧸ Φ.momentumLeftIdeal χ))ᵐᵒᵖ) :
    Quotient.out ((MulOpposite.unop T) (Submodule.Quotient.mk 1)) ∈ Φ.momentumIdealizer χ := by
  rw [mem_momentumIdealizer_iff]
  intro u hu
  rw [← Submodule.Quotient.mk_eq_zero]
  have hsmul : Submodule.Quotient.mk (p := Φ.momentumLeftIdeal χ)
      (u * Quotient.out ((MulOpposite.unop T) (Submodule.Quotient.mk 1))) =
      u • Submodule.Quotient.mk
        (Quotient.out ((MulOpposite.unop T) (Submodule.Quotient.mk 1))) :=
    rfl
  rw [hsmul, Submodule.Quotient.mk_out, ← map_smul]
  have hu0 : (u • Submodule.Quotient.mk (p := Φ.momentumLeftIdeal χ) 1) = 0 := by
    change Submodule.Quotient.mk (u * 1) = 0
    rw [mul_one, Submodule.Quotient.mk_eq_zero]
    exact hu
  rw [hu0, map_zero]

private theorem momentumIdealizerToEndMulOpAlgHom_eq_zero_of_mem (Φ : L →ₗ⁅R⁆ A)
    (χ : LieAlgebra.LieCharacter R L) (a : Φ.momentumIdealizer χ)
    (ha : a ∈ Φ.momentumReductionIdeal χ) :
    Φ.momentumIdealizerToEndMulOpAlgHom χ a = 0 := by
  apply MulOpposite.unop_injective
  refine Submodule.quot_hom_ext _ _ _ fun b ↦ ?_
  rw [unop_momentumIdealizerToEndMulOpAlgHom_apply, MulOpposite.unop_zero,
    LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
  exact (Φ.momentumLeftIdeal χ).mul_mem_left b ha

/-- Opposite endomorphism duality for quantum Hamiltonian reduction: right multiplication on the
cyclic left `A`-module `A ⧸ Φ.momentumLeftIdeal χ` induces a canonical isomorphism of unital
`R`-algebras `Φ.QuantumReduction χ ≃ₐ[R] (Module.End A (A ⧸ Φ.momentumLeftIdeal χ))ᵐᵒᵖ`. -/
noncomputable def quantumReductionEndMulOpAlgEquiv (Φ : L →ₗ⁅R⁆ A)
    (χ : LieAlgebra.LieCharacter R L) :
    Φ.QuantumReduction χ ≃ₐ[R] (Module.End A (A ⧸ Φ.momentumLeftIdeal χ))ᵐᵒᵖ :=
  AlgEquiv.ofBijective
    (Ideal.Quotient.liftₐ (Φ.momentumReductionIdeal χ)
      (Φ.momentumIdealizerToEndMulOpAlgHom χ)
      (momentumIdealizerToEndMulOpAlgHom_eq_zero_of_mem Φ χ))
    ⟨fun q₁ q₂ h ↦ by
      obtain ⟨a₁, rfl⟩ := Φ.quantumReductionMk_surjective χ q₁
      obtain ⟨a₂, rfl⟩ := Φ.quantumReductionMk_surjective χ q₂
      rw [← sub_eq_zero, ← map_sub, quantumReductionMk_eq_zero_iff]
      have hl := Ideal.Quotient.liftₐ_comp (Φ.momentumReductionIdeal χ)
        (Φ.momentumIdealizerToEndMulOpAlgHom χ)
        (momentumIdealizerToEndMulOpAlgHom_eq_zero_of_mem Φ χ)
      have h' : Φ.momentumIdealizerToEndMulOpAlgHom χ a₁ =
          Φ.momentumIdealizerToEndMulOpAlgHom χ a₂ := by
        calc
          Φ.momentumIdealizerToEndMulOpAlgHom χ a₁ =
              ((Ideal.Quotient.liftₐ (Φ.momentumReductionIdeal χ)
                (Φ.momentumIdealizerToEndMulOpAlgHom χ)
                (momentumIdealizerToEndMulOpAlgHom_eq_zero_of_mem Φ χ)).comp
                (Φ.quantumReductionMk χ)) a₁ := (AlgHom.congr_fun hl a₁).symm
          _ = ((Ideal.Quotient.liftₐ (Φ.momentumReductionIdeal χ)
                (Φ.momentumIdealizerToEndMulOpAlgHom χ)
                (momentumIdealizerToEndMulOpAlgHom_eq_zero_of_mem Φ χ)).comp
                (Φ.quantumReductionMk χ)) a₂ := h
          _ = Φ.momentumIdealizerToEndMulOpAlgHom χ a₂ := AlgHom.congr_fun hl a₂
      have h1 := congrArg
        (fun S : (Module.End A (A ⧸ Φ.momentumLeftIdeal χ))ᵐᵒᵖ ↦
          (MulOpposite.unop S) (Submodule.Quotient.mk 1)) h'
      have hmk : (Submodule.Quotient.mk (a₁ : A) : A ⧸ Φ.momentumLeftIdeal χ) =
          Submodule.Quotient.mk (a₂ : A) := by
        simpa only [unop_momentumIdealizerToEndMulOpAlgHom_apply, one_mul] using h1
      simpa only [Subalgebra.coe_sub] using
        (Submodule.Quotient.eq (Φ.momentumLeftIdeal χ)).mp hmk,
    fun T ↦ by
      let a : Φ.momentumIdealizer χ :=
        ⟨Quotient.out ((MulOpposite.unop T) (Submodule.Quotient.mk 1)),
          out_apply_one_mem_momentumIdealizer Φ χ T⟩
      refine ⟨Φ.quantumReductionMk χ a, ?_⟩
      apply MulOpposite.unop_injective
      refine Submodule.quot_hom_ext _ _ _ fun b ↦ ?_
      change Submodule.Quotient.mk (b * (a : A)) = (MulOpposite.unop T) (Submodule.Quotient.mk b)
      have hb : Submodule.Quotient.mk (p := Φ.momentumLeftIdeal χ) (b * (a : A)) =
          b • Submodule.Quotient.mk (a : A) := rfl
      have hb1 : (Submodule.Quotient.mk b : A ⧸ Φ.momentumLeftIdeal χ) =
          b • Submodule.Quotient.mk 1 := by
        change Submodule.Quotient.mk b = Submodule.Quotient.mk (b * 1)
        rw [mul_one]
      rw [hb, Submodule.Quotient.mk_out, hb1, map_smul]⟩

/-- Action of `LieHom.quantumReductionEndMulOpAlgEquiv` on quotient classes. -/
theorem quantumReductionEndMulOpAlgEquiv_mk (Φ : L →ₗ⁅R⁆ A) (χ : LieAlgebra.LieCharacter R L)
    (a : Φ.momentumIdealizer χ) :
    Φ.quantumReductionEndMulOpAlgEquiv χ (Φ.quantumReductionMk χ a) =
      Φ.momentumIdealizerToEndMulOpAlgHom χ a :=
  (rfl)

/-- Right-multiplication formula for `LieHom.quantumReductionEndMulOpAlgEquiv` on quotient
elements. -/
@[simp, grind =]
theorem unop_quantumReductionEndMulOpAlgEquiv_mk_apply (Φ : L →ₗ⁅R⁆ A)
    (χ : LieAlgebra.LieCharacter R L) (a : Φ.momentumIdealizer χ) (b : A) :
    (MulOpposite.unop (Φ.quantumReductionEndMulOpAlgEquiv χ (Φ.quantumReductionMk χ a)))
      (Submodule.Quotient.mk b) = Submodule.Quotient.mk (b * (a : A)) :=
  (rfl)

/-- Characterization of the inverse `(Φ.quantumReductionEndMulOpAlgEquiv χ).symm` via lifting
`(MulOpposite.unop T) (Submodule.Quotient.mk 1)`. -/
@[simp]
theorem quantumReductionEndMulOpAlgEquiv_symm_apply_eq_mk_iff (Φ : L →ₗ⁅R⁆ A)
    (χ : LieAlgebra.LieCharacter R L)
    (T : (Module.End A (A ⧸ Φ.momentumLeftIdeal χ))ᵐᵒᵖ) (a : Φ.momentumIdealizer χ) :
    (Φ.quantumReductionEndMulOpAlgEquiv χ).symm T = Φ.quantumReductionMk χ a ↔
      (MulOpposite.unop T) (Submodule.Quotient.mk 1) = Submodule.Quotient.mk (a : A) := by
  rw [AlgEquiv.symm_apply_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrArg
      (fun S : (Module.End A (A ⧸ Φ.momentumLeftIdeal χ))ᵐᵒᵖ ↦
        (MulOpposite.unop S) (Submodule.Quotient.mk 1)) h
    simpa only [unop_quantumReductionEndMulOpAlgEquiv_mk_apply, one_mul] using h1
  · apply MulOpposite.unop_injective
    refine Submodule.quot_hom_ext _ _ _ fun b ↦ ?_
    rw [unop_quantumReductionEndMulOpAlgEquiv_mk_apply]
    have hb : Submodule.Quotient.mk (p := Φ.momentumLeftIdeal χ) (b * (a : A)) =
        b • Submodule.Quotient.mk (a : A) := rfl
    have hb1 : (Submodule.Quotient.mk b : A ⧸ Φ.momentumLeftIdeal χ) =
        b • Submodule.Quotient.mk 1 := by
      change Submodule.Quotient.mk b = Submodule.Quotient.mk (b * 1)
      rw [mul_one]
    rw [hb, ← h, hb1, map_smul]

/-- The **quantum Kirwan homomorphism** `κ_χ : A^L →ₐ[R] A //_χ L` obtained by composing the
subalgebra inclusion `ρ.derivationInvariants ≤ Φ.momentumIdealizer χ` with the reduction quotient
map `Φ.quantumReductionMk χ`. -/
def IsQuantumMomentumMap.quantumKirwanHom
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ : L →ₗ⁅R⁆ A}
    (hΦ : Φ.IsQuantumMomentumMap ρ) (χ : LieAlgebra.LieCharacter R L) :
    ρ.derivationInvariants →ₐ[R] Φ.QuantumReduction χ :=
  (Φ.quantumReductionMk χ).comp
    (Subalgebra.inclusion (hΦ.derivationInvariants_le_momentumIdealizer χ))

/-- Definitional characterization of `LieHom.IsQuantumMomentumMap.quantumKirwanHom`. -/
theorem IsQuantumMomentumMap.quantumKirwanHom_def
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ : L →ₗ⁅R⁆ A}
    (hΦ : Φ.IsQuantumMomentumMap ρ) (χ : LieAlgebra.LieCharacter R L) :
    hΦ.quantumKirwanHom χ =
      (Φ.quantumReductionMk χ).comp
        (Subalgebra.inclusion (hΦ.derivationInvariants_le_momentumIdealizer χ)) :=
  (rfl)

/-- Evaluation of `LieHom.IsQuantumMomentumMap.quantumKirwanHom` as a reduction coset. -/
@[simp, grind =]
theorem IsQuantumMomentumMap.quantumKirwanHom_apply
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ : L →ₗ⁅R⁆ A}
    (hΦ : Φ.IsQuantumMomentumMap ρ) (χ : LieAlgebra.LieCharacter R L)
    (a : ρ.derivationInvariants) :
    hΦ.quantumKirwanHom χ a =
      Φ.quantumReductionMk χ ⟨a, hΦ.derivationInvariants_le_momentumIdealizer χ a.2⟩ :=
  (rfl)

/-- The kernel of `hΦ.quantumKirwanHom χ` consists precisely of `L`-invariant elements belonging to
`Φ.momentumLeftIdeal χ`, i.e., `ker(κ_χ) = A^L ∩ J_χ`. -/
@[grind =]
theorem IsQuantumMomentumMap.mem_ker_quantumKirwanHom_iff
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ : L →ₗ⁅R⁆ A}
    (hΦ : Φ.IsQuantumMomentumMap ρ) (χ : LieAlgebra.LieCharacter R L)
    {a : ρ.derivationInvariants} :
    a ∈ RingHom.ker (hΦ.quantumKirwanHom χ) ↔ (a : A) ∈ Φ.momentumLeftIdeal χ := by
  rw [RingHom.mem_ker]
  exact quantumReductionMk_eq_zero_iff

/-- Universal enveloping congruence modulo `J_χ`: for every element `u` of
`UniversalEnvelopingAlgebra R L`, the associative lift `UniversalEnvelopingAlgebra.lift R Φ u` is
congruent modulo `Φ.momentumLeftIdeal χ` to the scalar `algebraMap R A (lift R χ u)`. -/
theorem lift_sub_algebraMap_lift_mem_momentumLeftIdeal
    (Φ : L →ₗ⁅R⁆ A) (χ : LieAlgebra.LieCharacter R L)
    (u : UniversalEnvelopingAlgebra R L) :
    UniversalEnvelopingAlgebra.lift R Φ u -
      algebraMap R A (UniversalEnvelopingAlgebra.lift R χ u) ∈ Φ.momentumLeftIdeal χ := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι R L with
  | ι x =>
    simp only [UniversalEnvelopingAlgebra.lift_ι_apply]
    exact Φ.shiftCharacter_mem_momentumLeftIdeal χ x
  | algebraMap r =>
    rw [(UniversalEnvelopingAlgebra.lift R Φ).commutes r,
      (UniversalEnvelopingAlgebra.lift R χ).commutes r, Algebra.algebraMap_self,
      RingHom.id_apply, sub_self]
    exact (Φ.momentumLeftIdeal χ).zero_mem
  | add u v ihu ihv =>
    have hrewrite :
        UniversalEnvelopingAlgebra.lift R Φ (u + v) -
          algebraMap R A (UniversalEnvelopingAlgebra.lift R χ (u + v)) =
        (UniversalEnvelopingAlgebra.lift R Φ u -
          algebraMap R A (UniversalEnvelopingAlgebra.lift R χ u)) +
        (UniversalEnvelopingAlgebra.lift R Φ v -
          algebraMap R A (UniversalEnvelopingAlgebra.lift R χ v)) := by
      simp only [map_add]
      abel
    rw [hrewrite]
    exact (Φ.momentumLeftIdeal χ).add_mem ihu ihv
  | mul u v ihu ihv =>
    have hrewrite :
        UniversalEnvelopingAlgebra.lift R Φ (u * v) -
          algebraMap R A (UniversalEnvelopingAlgebra.lift R χ (u * v)) =
        UniversalEnvelopingAlgebra.lift R Φ u *
          (UniversalEnvelopingAlgebra.lift R Φ v -
            algebraMap R A (UniversalEnvelopingAlgebra.lift R χ v)) +
        algebraMap R A (UniversalEnvelopingAlgebra.lift R χ v) *
          (UniversalEnvelopingAlgebra.lift R Φ u -
            algebraMap R A (UniversalEnvelopingAlgebra.lift R χ u)) := by
      simp only [map_mul, mul_sub]
      rw [Algebra.commutes (UniversalEnvelopingAlgebra.lift R χ v)
          (UniversalEnvelopingAlgebra.lift R Φ u),
        Algebra.commutes (UniversalEnvelopingAlgebra.lift R χ v)
          (algebraMap R A (UniversalEnvelopingAlgebra.lift R χ u))]
      abel
    rw [hrewrite]
    exact (Φ.momentumLeftIdeal χ).add_mem
      ((Φ.momentumLeftIdeal χ).mul_mem_left _ ihv)
      ((Φ.momentumLeftIdeal χ).mul_mem_left _ ihu)

/-- Central character specialization under quantum Hamiltonian reduction: every central element
`z ∈ Z(U(L))` maps under `lift R Φ` followed by the quantum Kirwan map `hΦ.quantumKirwanHom χ` to
the scalar `algebraMap R (Φ.QuantumReduction χ) (lift R χ z)`. -/
theorem IsQuantumMomentumMap.quantumKirwanHom_harishChandra
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ : L →ₗ⁅R⁆ A}
    (hΦ : Φ.IsQuantumMomentumMap ρ) (χ : LieAlgebra.LieCharacter R L)
    (z : Subalgebra.center R (UniversalEnvelopingAlgebra R L)) :
    hΦ.quantumKirwanHom χ
        ⟨UniversalEnvelopingAlgebra.lift R Φ z,
          ((AlgHom.isEnvelopingMomentumMap_lift_iff ρ Φ).mpr
            hΦ).map_mem_derivationInvariants_of_mem_center z.2⟩ =
      algebraMap R (Φ.QuantumReduction χ) (UniversalEnvelopingAlgebra.lift R χ z) := by
  rw [← (hΦ.quantumKirwanHom χ).commutes (UniversalEnvelopingAlgebra.lift R χ z), ← sub_eq_zero,
    ← map_sub]
  exact (hΦ.mem_ker_quantumKirwanHom_iff χ).mpr
    (Φ.lift_sub_algebraMap_lift_mem_momentumLeftIdeal χ z)

end Reduction

section MatrixWitness

variable {R : Type*} [CommRing R]

private theorem mem_momentumLeftIdeal_matrixDiagZeroLieHom_iff
    {M : Matrix (Fin 2) (Fin 2) R} :
    M ∈ (matrixDiagZeroLieHom (R := R)).momentumLeftIdeal 0 ↔ ∀ i : Fin 2, M i 1 = 0 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨fun hM ↦ ?_, fun hcol ↦ ?_⟩
  · rw [momentumLeftIdeal_def] at hM
    induction hM using Submodule.span_induction with
    | mem N hN =>
      obtain ⟨r, rfl⟩ := hN
      intro i
      simp [h10]
    | zero =>
      intro i
      simp
    | add N₁ N₂ _ _ ih₁ ih₂ =>
      intro i
      rw [Matrix.add_apply, ih₁ i, ih₂ i, add_zero]
    | smul B N _ ih =>
      intro i
      rw [smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, ih 0, ih 1, mul_zero, mul_zero,
        add_zero]
  · have hEq : M = M * matrixDiagZeroLieHom (1 : R) := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases j
      · simp [h10]
      · simp [h10, hcol i]
    rw [hEq]
    simpa using
      (matrixDiagZeroLieHom (R := R)).mul_shiftCharacter_mem_momentumLeftIdeal 0 M 1

private theorem mem_momentumIdealizer_matrixDiagZeroLieHom_iff
    {M : Matrix (Fin 2) (Fin 2) R} :
    M ∈ (matrixDiagZeroLieHom (R := R)).momentumIdealizer 0 ↔ M 0 1 = 0 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [mem_momentumIdealizer_iff_shiftCharacter_mul_mem]
  refine ⟨fun h ↦ ?_, fun h01 r ↦ ?_⟩
  · have h1 := (mem_momentumLeftIdeal_matrixDiagZeroLieHom_iff.mp (h 1)) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h10] using h1
  · rw [mem_momentumLeftIdeal_matrixDiagZeroLieHom_iff]
    intro i
    fin_cases i <;>
      simp [Matrix.mul_apply, h10, h01]

/-- The bottom-right standard matrix unit `E₁₁ = diag(0, 1)` in `Matrix (Fin 2) (Fin 2) R`. -/
def matrixBottomRightUnit : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0

/-- Definitional unfolding of `LieHom.matrixBottomRightUnit`. -/
theorem matrixBottomRightUnit_def :
    matrixBottomRightUnit (R := R) = Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0 :=
  (rfl)

/-- Entrywise evaluation of `LieHom.matrixBottomRightUnit`. -/
@[simp, grind =]
theorem matrixBottomRightUnit_apply (i j : Fin 2) :
    matrixBottomRightUnit (R := R) i j = if i = 1 ∧ j = 1 then 1 else 0 :=
  (rfl)

/-- The bottom-right matrix unit `E₁₁` belongs to the momentum idealizer of
`matrixDiagZeroLieHom` at character `0`. -/
theorem matrixBottomRightUnit_mem_momentumIdealizer :
    matrixBottomRightUnit (R := R) ∈ (matrixDiagZeroLieHom (R := R)).momentumIdealizer 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [mem_momentumIdealizer_matrixDiagZeroLieHom_iff]
  simp [h01]

/-- The image `q₀(E₁₁)` of the bottom-right matrix unit `E₁₁ = diag(0, 1)` in the quantum
Hamiltonian reduction `(matrixDiagZeroLieHom (R := R)).QuantumReduction 0`. -/
def matrixBottomRightReduced : (matrixDiagZeroLieHom (R := R)).QuantumReduction 0 :=
  (matrixDiagZeroLieHom (R := R)).quantumReductionMk 0
    ⟨matrixBottomRightUnit, matrixBottomRightUnit_mem_momentumIdealizer⟩

/-- Definitional characterization of `LieHom.matrixBottomRightReduced`. -/
theorem matrixBottomRightReduced_def :
    matrixBottomRightReduced (R := R) =
      (matrixDiagZeroLieHom (R := R)).quantumReductionMk 0
        ⟨matrixBottomRightUnit, matrixBottomRightUnit_mem_momentumIdealizer⟩ :=
  (rfl)

/-- Over any nontrivial commutative ring `R`, the quantum momentum left ideal `J₀` of
`matrixDiagZeroLieHom` is strictly larger than `⊥`. -/
theorem momentumLeftIdeal_matrixDiagZeroLieHom_ne_bot [Nontrivial R] :
    (matrixDiagZeroLieHom (R := R)).momentumLeftIdeal 0 ≠ ⊥ := by
  intro hbot
  have hmem := (matrixDiagZeroLieHom (R := R)).shiftCharacter_mem_momentumLeftIdeal 0 1
  rw [hbot, Submodule.mem_bot] at hmem
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 0) hmem
  simp at h00

/-- Over any nontrivial commutative ring `R`, `J₀` is strictly contained in its momentum idealizer
`N_A(J₀)` on `Matrix (Fin 2) (Fin 2) R`. -/
theorem momentumLeftIdeal_ssubset_momentumIdealizer_matrixDiagZeroLieHom [Nontrivial R] :
    ((matrixDiagZeroLieHom (R := R)).momentumLeftIdeal 0 : Set (Matrix (Fin 2) (Fin 2) R)) ⊂
      ((matrixDiagZeroLieHom (R := R)).momentumIdealizer 0 : Set (Matrix (Fin 2) (Fin 2) R)) := by
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨fun u hu ↦ momentumLeftIdeal_le_momentumIdealizer hu, fun hEq ↦ ?_⟩
  have hmem : matrixBottomRightUnit (R := R) ∈
      ((matrixDiagZeroLieHom (R := R)).momentumIdealizer 0 : Set (Matrix (Fin 2) (Fin 2) R)) :=
    matrixBottomRightUnit_mem_momentumIdealizer
  rw [← hEq, SetLike.mem_coe, mem_momentumLeftIdeal_matrixDiagZeroLieHom_iff] at hmem
  have h11 := hmem 1
  simp at h11

/-- Over any nontrivial commutative ring `R`, the momentum idealizer `N_A(J₀)` of
`matrixDiagZeroLieHom` is a proper subalgebra (`≠ ⊤`) of `Matrix (Fin 2) (Fin 2) R`. -/
theorem momentumIdealizer_matrixDiagZeroLieHom_ne_top [Nontrivial R] :
    (matrixDiagZeroLieHom (R := R)).momentumIdealizer 0 ≠ ⊤ := by
  intro htop
  let E₀₁ : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hmem : E₀₁ ∈ (matrixDiagZeroLieHom (R := R)).momentumIdealizer 0 := by
    rw [htop]
    exact Algebra.mem_top
  rw [mem_momentumIdealizer_matrixDiagZeroLieHom_iff] at hmem
  simp [E₀₁] at hmem

/-- The reduced class `matrixBottomRightReduced` of `E₁₁` is idempotent in
`(matrixDiagZeroLieHom (R := R)).QuantumReduction 0`. -/
@[simp]
theorem matrixBottomRightReduced_mul_self :
    matrixBottomRightReduced (R := R) * matrixBottomRightReduced (R := R) =
      matrixBottomRightReduced (R := R) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [matrixBottomRightReduced_def, ← map_mul]
  congr 1
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, h01]

/-- Over any nontrivial commutative ring `R`, the reduced idempotent `matrixBottomRightReduced` is
nonzero in `(matrixDiagZeroLieHom (R := R)).QuantumReduction 0`. -/
theorem matrixBottomRightReduced_ne_zero [Nontrivial R] :
    matrixBottomRightReduced (R := R) ≠ 0 := by
  rw [matrixBottomRightReduced_def, Ne, quantumReductionMk_eq_zero_iff,
    mem_momentumLeftIdeal_matrixDiagZeroLieHom_iff]
  intro hcol
  have h11 := hcol 1
  simp at h11

/-- Over any nontrivial commutative ring `R`, the quantum Hamiltonian reduction
`(matrixDiagZeroLieHom (R := R)).QuantumReduction 0` is nontrivial. -/
theorem nontrivial_quantumReduction_matrixDiagZeroLieHom [Nontrivial R] :
    Nontrivial ((matrixDiagZeroLieHom (R := R)).QuantumReduction 0) :=
  ⟨⟨matrixBottomRightReduced, 0, matrixBottomRightReduced_ne_zero⟩⟩

end MatrixWitness

end LieHom

end
