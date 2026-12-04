module

public import PaperLib.Algebra.QuantizationMomentumMap.Basic
public import Mathlib.Algebra.Lie.Solvable
public import TauCeti.Algebra.OreExtension.Derivation

/-!
# Scaled Quantum Momentum Maps, Central Cocycles, and Uniqueness

In physical and geometric quantization, commutators of quantum observables carry a deformation
scalar `ħ : R`, and an `R`-linear generator map `Φ : L →ₗ[R] A` satisfying the infinitesimal
innerness law `Φ x * a - a * Φ x = ħ • (ρ x : Module.End R A) a` need not preserve Lie brackets on
the nose. Its failure to be an `ħ`-scaled Lie homomorphism is measured by the `R`-bilinear momentum
cocycle
`LinearMap.scaledMomentumCocycle ħ Φ x y = (Φ x * Φ y - Φ y * Φ x) - ħ • Φ ⁅x, y⁆`.

Over an arbitrary commutative ring `R` (with no regularity or torsion-freeness hypothesis on `ħ`),
this module proves that `scaledMomentumCocycle ħ Φ` takes values in `Subalgebra.center R A`,
satisfies the `ħ`-multiplied cyclic Chevalley-Eilenberg `2`-cocycle identity, and transforms under
central gauge shifts by central coboundaries. Specializing to `ħ = 1` yields the central-character
classification of quantum momentum maps, uniqueness on perfect Lie algebras, and an unconditional
central-extension obstruction on the first Weyl algebra `LieHom.FirstWeylAlgebra R` over any
`[Nontrivial R]`.

## Main declarations

- `LinearMap.IsScaledWeakQuantumMomentumMap`, `LinearMap.IsWeakQuantumMomentumMap`,
  `LinearMap.IsScaledQuantumMomentumMap`: `ħ`-scaled weak, unscaled weak, and `ħ`-scaled quantum
  momentum map predicates for `Φ : L →ₗ[R] A`.
- `LinearMap.scaledMomentumCocycle`, `LinearMap.momentumCocycle`: `R`-bilinear `ħ`-scaled and
  unscaled quantum momentum cocycles `L →ₗ[R] L →ₗ[R] A`.
- `LinearMap.IsScaledQuantumMomentumMap.toLieHom`,
  `LinearMap.IsScaledQuantumMomentumMap.unscaleUnits`: specialization at `ħ = 1` and rescaling by
  units `u : Rˣ` to genuine `LieHom.IsQuantumMomentumMap`s.
- `LinearMap.IsScaledWeakQuantumMomentumMap.scaledMomentumCocycle_mem_center`,
  `LinearMap.IsScaledWeakQuantumMomentumMap.smul_scaledMomentumCocycle_jacobi`,
  `LinearMap.IsWeakQuantumMomentumMap.momentumCocycle_jacobi`: unconditional centrality and the
  cyclic Chevalley-Eilenberg `2`-cocycle identity.
- `LieHom.addCentral`, `LieHom.IsQuantumMomentumMap.eq_on_derivedSeries_one`,
  `LieHom.IsQuantumMomentumMap.unique_of_derivedSeries_one_eq_top`: central-character
  classification and uniqueness on perfect Lie algebras (`LieAlgebra.derivedSeries R L 1 = ⊤`).
- `LieHom.FirstWeylAlgebra`, `LieHom.weylWeakMomentumMap`, `LieHom.weylTranslationAction`,
  `LieHom.not_exists_isQuantumMomentumMap_weylTranslationAction`: the first Weyl algebra `W₁(R)`
  and its central-cocycle obstruction to quantum momentum maps.
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LinearMap

section ScaledMomentumMaps

variable {R L A : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Ring A] [Algebra R A]

/-- An `R`-linear map `Φ : L →ₗ[R] A` is an **`ħ`-scaled weak quantum momentum map** for a
derivation action `ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A` if the commutator with `Φ x`
equals `ħ • ρ x` for every `x : L`. -/
def IsScaledWeakQuantumMomentumMap (Φ : L →ₗ[R] A)
    (ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A) (ħ : R) : Prop :=
  ∀ (x : L) (a : A), Φ x * a - a * Φ x = ħ • (ρ x : Module.End R A) a

/-- Definitional unfolding of `LinearMap.IsScaledWeakQuantumMomentumMap`. -/
theorem isScaledWeakQuantumMomentumMap_def (Φ : L →ₗ[R] A)
    (ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A) (ħ : R) :
    Φ.IsScaledWeakQuantumMomentumMap ρ ħ =
      ∀ (x : L) (a : A), Φ x * a - a * Φ x = ħ • (ρ x : Module.End R A) a :=
  (rfl)

/-- Pointwise ring-commutator characterization of `LinearMap.IsScaledWeakQuantumMomentumMap`. -/
@[grind =]
theorem isScaledWeakQuantumMomentumMap_iff {Φ : L →ₗ[R] A}
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {ħ : R} :
    Φ.IsScaledWeakQuantumMomentumMap ρ ħ ↔
      ∀ (x : L) (a : A), Φ x * a - a * Φ x = ħ • (ρ x : Module.End R A) a :=
  Iff.rfl

/-- Pointwise ring-commutator identity for an `ħ`-scaled weak quantum momentum map. -/
theorem IsScaledWeakQuantumMomentumMap.mul_sub_mul {Φ : L →ₗ[R] A}
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {ħ : R}
    (hΦ : Φ.IsScaledWeakQuantumMomentumMap ρ ħ) (x : L) (a : A) :
    Φ x * a - a * Φ x = ħ • (ρ x : Module.End R A) a :=
  hΦ x a

/-- Pointwise commutator-bracket identity for an `ħ`-scaled weak quantum momentum map. -/
theorem IsScaledWeakQuantumMomentumMap.lie_eq {Φ : L →ₗ[R] A}
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {ħ : R}
    (hΦ : Φ.IsScaledWeakQuantumMomentumMap ρ ħ) (x : L) (a : A) :
    ⁅Φ x, a⁆ = ħ • (ρ x : Module.End R A) a :=
  hΦ x a

/-- An `R`-linear map `Φ : L →ₗ[R] A` is a **weak quantum momentum map** (unscaled, `ħ = 1`) for
`ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A` if the commutator with `Φ x` equals `ρ x` for every
`x : L`, without requiring `Φ` to preserve Lie brackets. -/
def IsWeakQuantumMomentumMap (Φ : L →ₗ[R] A)
    (ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A) : Prop :=
  ∀ (x : L) (a : A), Φ x * a - a * Φ x = (ρ x : Module.End R A) a

/-- Definitional unfolding of `LinearMap.IsWeakQuantumMomentumMap`. -/
theorem isWeakQuantumMomentumMap_def (Φ : L →ₗ[R] A)
    (ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A) :
    Φ.IsWeakQuantumMomentumMap ρ =
      ∀ (x : L) (a : A), Φ x * a - a * Φ x = (ρ x : Module.End R A) a :=
  (rfl)

/-- Pointwise ring-commutator characterization of `LinearMap.IsWeakQuantumMomentumMap`. -/
@[grind =]
theorem isWeakQuantumMomentumMap_iff {Φ : L →ₗ[R] A}
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} :
    Φ.IsWeakQuantumMomentumMap ρ ↔
      ∀ (x : L) (a : A), Φ x * a - a * Φ x = (ρ x : Module.End R A) a :=
  Iff.rfl

/-- At `ħ = 1`, `IsScaledWeakQuantumMomentumMap` coincides with `IsWeakQuantumMomentumMap`. -/
@[simp, grind =]
theorem isScaledWeakQuantumMomentumMap_one_iff {Φ : L →ₗ[R] A}
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} :
    Φ.IsScaledWeakQuantumMomentumMap ρ 1 ↔ Φ.IsWeakQuantumMomentumMap ρ := by
  simp [isScaledWeakQuantumMomentumMap_iff, isWeakQuantumMomentumMap_iff]

/-- Pointwise ring-commutator identity for a weak quantum momentum map. -/
theorem IsWeakQuantumMomentumMap.mul_sub_mul {Φ : L →ₗ[R] A}
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    (hΦ : Φ.IsWeakQuantumMomentumMap ρ) (x : L) (a : A) :
    Φ x * a - a * Φ x = (ρ x : Module.End R A) a :=
  hΦ x a

/-- Pointwise commutator-bracket identity for a weak quantum momentum map. -/
theorem IsWeakQuantumMomentumMap.lie_eq {Φ : L →ₗ[R] A}
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    (hΦ : Φ.IsWeakQuantumMomentumMap ρ) (x : L) (a : A) :
    ⁅Φ x, a⁆ = (ρ x : Module.End R A) a :=
  hΦ x a

/-- Every unscaled weak quantum momentum map is a `1`-scaled weak quantum momentum map. -/
theorem IsWeakQuantumMomentumMap.isScaledWeakQuantumMomentumMap_one {Φ : L →ₗ[R] A}
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    (hΦ : Φ.IsWeakQuantumMomentumMap ρ) :
    Φ.IsScaledWeakQuantumMomentumMap ρ 1 :=
  isScaledWeakQuantumMomentumMap_one_iff.mpr hΦ

/-- An `R`-linear map `Φ : L →ₗ[R] A` is an **`ħ`-scaled quantum momentum map** for `ρ` if
`[Φ x, Φ y] = ħ • Φ ⁅x, y⁆` for all `x, y : L` and `[Φ x, a] = ħ • ρ x a` for all `x : L`,
`a : A`. -/
def IsScaledQuantumMomentumMap (Φ : L →ₗ[R] A)
    (ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A) (ħ : R) : Prop :=
  (∀ x y : L, Φ x * Φ y - Φ y * Φ x = ħ • Φ ⁅x, y⁆) ∧
    ∀ (x : L) (a : A), Φ x * a - a * Φ x = ħ • (ρ x : Module.End R A) a

/-- Definitional unfolding of `LinearMap.IsScaledQuantumMomentumMap`. -/
theorem isScaledQuantumMomentumMap_def (Φ : L →ₗ[R] A)
    (ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A) (ħ : R) :
    Φ.IsScaledQuantumMomentumMap ρ ħ =
      ((∀ x y : L, Φ x * Φ y - Φ y * Φ x = ħ • Φ ⁅x, y⁆) ∧
        ∀ (x : L) (a : A), Φ x * a - a * Φ x = ħ • (ρ x : Module.End R A) a) :=
  (rfl)

/-- Conjunction characterization of `LinearMap.IsScaledQuantumMomentumMap`. -/
@[grind =]
theorem isScaledQuantumMomentumMap_iff {Φ : L →ₗ[R] A}
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {ħ : R} :
    Φ.IsScaledQuantumMomentumMap ρ ħ ↔
      (∀ x y : L, Φ x * Φ y - Φ y * Φ x = ħ • Φ ⁅x, y⁆) ∧
        ∀ (x : L) (a : A), Φ x * a - a * Φ x = ħ • (ρ x : Module.End R A) a :=
  Iff.rfl

/-- Every `ħ`-scaled quantum momentum map is an `ħ`-scaled weak quantum momentum map. -/
theorem IsScaledQuantumMomentumMap.isScaledWeakQuantumMomentumMap {Φ : L →ₗ[R] A}
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {ħ : R}
    (hΦ : Φ.IsScaledQuantumMomentumMap ρ ħ) :
    Φ.IsScaledWeakQuantumMomentumMap ρ ħ :=
  hΦ.2

/-- Scaled commutator law on generators for an `ħ`-scaled quantum momentum map. -/
theorem IsScaledQuantumMomentumMap.mul_sub_mul_apply {Φ : L →ₗ[R] A}
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {ħ : R}
    (hΦ : Φ.IsScaledQuantumMomentumMap ρ ħ) (x y : L) :
    Φ x * Φ y - Φ y * Φ x = ħ • Φ ⁅x, y⁆ :=
  hΦ.1 x y

/-- Scaled Lie-bracket law on generators for an `ħ`-scaled quantum momentum map. -/
theorem IsScaledQuantumMomentumMap.lie_apply {Φ : L →ₗ[R] A}
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {ħ : R}
    (hΦ : Φ.IsScaledQuantumMomentumMap ρ ħ) (x y : L) :
    ⁅Φ x, Φ y⁆ = ħ • Φ ⁅x, y⁆ :=
  hΦ.1 x y

/-- The **`ħ`-scaled quantum momentum cocycle** `ω_{ħ, Φ} : L →ₗ[R] L →ₗ[R] A` of an `R`-linear
map `Φ : L →ₗ[R] A`, measuring `(Φ x * Φ y - Φ y * Φ x) - ħ • Φ ⁅x, y⁆`. -/
def scaledMomentumCocycle (ħ : R) (Φ : L →ₗ[R] A) : L →ₗ[R] L →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ (Φ x * Φ y - Φ y * Φ x) - ħ • Φ ⁅x, y⁆)
    (fun x₁ x₂ y ↦ by
      simp only [map_add, add_mul, mul_add, add_lie, smul_add]
      abel)
    (fun r x y ↦ by
      simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_lie, smul_comm ħ r, smul_sub])
    (fun x y₁ y₂ ↦ by
      simp only [map_add, mul_add, add_mul, lie_add, smul_add]
      abel)
    (fun r x y ↦ by
      simp only [map_smul, mul_smul_comm, smul_mul_assoc, lie_smul, smul_comm ħ r, smul_sub])

/-- Definitional unfolding of `LinearMap.scaledMomentumCocycle` as a family of maps `L → A`. -/
theorem scaledMomentumCocycle_def (ħ : R) (Φ : L →ₗ[R] A) (x : L) :
    (scaledMomentumCocycle ħ Φ x : L → A) = fun y ↦ (Φ x * Φ y - Φ y * Φ x) - ħ • Φ ⁅x, y⁆ :=
  (rfl)

/-- Pointwise evaluation of `LinearMap.scaledMomentumCocycle`. -/
@[simp, grind =]
theorem scaledMomentumCocycle_apply (ħ : R) (Φ : L →ₗ[R] A) (x y : L) :
    scaledMomentumCocycle ħ Φ x y = (Φ x * Φ y - Φ y * Φ x) - ħ • Φ ⁅x, y⁆ :=
  (rfl)

/-- The **unscaled quantum momentum cocycle** `ω_Φ : L →ₗ[R] L →ₗ[R] A`, defined as the
specialization `scaledMomentumCocycle 1 Φ`. -/
def momentumCocycle (Φ : L →ₗ[R] A) : L →ₗ[R] L →ₗ[R] A :=
  scaledMomentumCocycle 1 Φ

/-- Definitional unfolding of `LinearMap.momentumCocycle`. -/
theorem momentumCocycle_def (Φ : L →ₗ[R] A) :
    Φ.momentumCocycle = scaledMomentumCocycle 1 Φ :=
  (rfl)

/-- Pointwise evaluation of `LinearMap.momentumCocycle`. -/
@[simp, grind =]
theorem momentumCocycle_apply (Φ : L →ₗ[R] A) (x y : L) :
    Φ.momentumCocycle x y = (Φ x * Φ y - Φ y * Φ x) - Φ ⁅x, y⁆ := by
  rw [momentumCocycle_def, scaledMomentumCocycle_apply, one_smul]

/-- Specialization of `scaledMomentumCocycle` at `ħ = 1` recovers `momentumCocycle`. -/
theorem scaledMomentumCocycle_one (Φ : L →ₗ[R] A) :
    scaledMomentumCocycle 1 Φ = Φ.momentumCocycle :=
  (rfl)

end ScaledMomentumMaps

end LinearMap

namespace LieHom

section UnitSpecialization

variable {R L A : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Ring A] [Algebra R A]

/-- Underlying `1`-scaled quantum momentum map property of a `LieHom.IsQuantumMomentumMap`. -/
theorem IsQuantumMomentumMap.isScaledQuantumMomentumMap_one
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ : L →ₗ⁅R⁆ A}
    (hΦ : Φ.IsQuantumMomentumMap ρ) :
    Φ.toLinearMap.IsScaledQuantumMomentumMap ρ 1 := by
  refine ⟨fun x y ↦ ?_, fun x a ↦ ?_⟩
  · simp [← LieRing.of_associative_ring_bracket, Φ.map_lie]
  · simpa only [LieHom.coe_toLinearMap, one_smul] using hΦ.mul_sub_mul x a

end UnitSpecialization

end LieHom

namespace LinearMap

section RescalingAndCocycle

variable {R L A : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Ring A] [Algebra R A]

/-- Promoting a `1`-scaled quantum momentum map `Φ : L →ₗ[R] A` to a Lie algebra homomorphism
`L →ₗ⁅R⁆ A`. -/
def IsScaledQuantumMomentumMap.toLieHom {Φ : L →ₗ[R] A}
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    (hΦ : Φ.IsScaledQuantumMomentumMap ρ 1) : L →ₗ⁅R⁆ A where
  toLinearMap := Φ
  map_lie' {x y} := by
    change Φ ⁅x, y⁆ = ⁅Φ x, Φ y⁆
    simpa only [LieRing.of_associative_ring_bracket, one_smul] using (hΦ.mul_sub_mul_apply x y).symm

/-- Coercion of `IsScaledQuantumMomentumMap.toLieHom` to a function recovers `Φ`. -/
@[simp, grind =]
theorem IsScaledQuantumMomentumMap.coe_toLieHom {Φ : L →ₗ[R] A}
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    (hΦ : Φ.IsScaledQuantumMomentumMap ρ 1) :
    (hΦ.toLieHom : L → A) = Φ :=
  (rfl)

/-- The Lie homomorphism promoted from a `1`-scaled quantum momentum map is a quantum momentum
map. -/
theorem IsScaledQuantumMomentumMap.isQuantumMomentumMap_toLieHom {Φ : L →ₗ[R] A}
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    (hΦ : Φ.IsScaledQuantumMomentumMap ρ 1) :
    hΦ.toLieHom.IsQuantumMomentumMap ρ := by
  rw [LieHom.isQuantumMomentumMap_iff]
  intro x a
  simpa only [coe_toLieHom, one_smul] using hΦ.isScaledWeakQuantumMomentumMap.mul_sub_mul x a

/-- For a Lie homomorphism `Φ : L →ₗ⁅R⁆ A`, `Φ.toLinearMap` is a `1`-scaled quantum momentum map
if and only if `Φ` is a quantum momentum map. -/
@[simp, grind =]
theorem isScaledQuantumMomentumMap_toLinearMap_one_iff {Φ : L →ₗ⁅R⁆ A}
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} :
    Φ.toLinearMap.IsScaledQuantumMomentumMap ρ 1 ↔ Φ.IsQuantumMomentumMap ρ := by
  refine ⟨fun hΦ ↦ ?_, fun hΦ ↦ hΦ.isScaledQuantumMomentumMap_one⟩
  have hEq : hΦ.toLieHom = Φ := by
    ext x
    rfl
  exact hEq ▸ hΦ.isQuantumMomentumMap_toLieHom

/-- Scalar multiplication by `c : R` sends an `ħ`-scaled weak quantum momentum map to a
`(c * ħ)`-scaled weak quantum momentum map. -/
theorem IsScaledWeakQuantumMomentumMap.smul {Φ : L →ₗ[R] A}
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {ħ : R}
    (hΦ : Φ.IsScaledWeakQuantumMomentumMap ρ ħ) (c : R) :
    (c • Φ).IsScaledWeakQuantumMomentumMap ρ (c * ħ) := by
  intro x a
  calc
    (c • Φ) x * a - a * (c • Φ) x = c • (Φ x * a - a * Φ x) := by
      rw [LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, smul_sub]
    _ = (c * ħ) • (ρ x : Module.End R A) a := by
      rw [hΦ.mul_sub_mul x a, mul_smul]

/-- Scalar multiplication by `c : R` sends an `ħ`-scaled quantum momentum map to a
`(c * ħ)`-scaled quantum momentum map. -/
theorem IsScaledQuantumMomentumMap.smul {Φ : L →ₗ[R] A}
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {ħ : R}
    (hΦ : Φ.IsScaledQuantumMomentumMap ρ ħ) (c : R) :
    (c • Φ).IsScaledQuantumMomentumMap ρ (c * ħ) := by
  refine ⟨fun x y ↦ ?_, hΦ.isScaledWeakQuantumMomentumMap.smul c⟩
  calc
    (c • Φ) x * (c • Φ) y - (c • Φ) y * (c • Φ) x =
        c • (c • (Φ x * Φ y - Φ y * Φ x)) := by
      simp only [LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, smul_sub]
    _ = c • (c • (ħ • Φ ⁅x, y⁆)) := by rw [hΦ.mul_sub_mul_apply x y]
    _ = (c * ħ) • (c • Φ) ⁅x, y⁆ := by
      rw [LinearMap.smul_apply, smul_smul, smul_smul, smul_smul]
      exact congrArg (· • Φ ⁅x, y⁆) (mul_right_comm c c ħ)

/-- Rescaling a `u`-scaled quantum momentum map (`u : Rˣ`) by `u⁻¹` produces a Lie algebra
homomorphism `L →ₗ⁅R⁆ A`. -/
def IsScaledQuantumMomentumMap.unscaleUnits {u : Rˣ} {Φ : L →ₗ[R] A}
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    (hΦ : Φ.IsScaledQuantumMomentumMap ρ (u : R)) : L →ₗ⁅R⁆ A :=
  ((Units.inv_mul u ▸ hΦ.smul (↑u⁻¹ : R)) :
    ((↑u⁻¹ : R) • Φ).IsScaledQuantumMomentumMap ρ 1).toLieHom

/-- Pointwise evaluation of `IsScaledQuantumMomentumMap.unscaleUnits`. -/
@[simp, grind =]
theorem IsScaledQuantumMomentumMap.unscaleUnits_apply {u : Rˣ} {Φ : L →ₗ[R] A}
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    (hΦ : Φ.IsScaledQuantumMomentumMap ρ (u : R)) (x : L) :
    hΦ.unscaleUnits x = (↑u⁻¹ : R) • Φ x := by
  change (((Units.inv_mul u ▸ hΦ.smul (↑u⁻¹ : R)) :
    ((↑u⁻¹ : R) • Φ).IsScaledQuantumMomentumMap ρ 1).toLieHom : L → A) x = (↑u⁻¹ : R) • Φ x
  rw [coe_toLieHom, LinearMap.smul_apply]

/-- Unscaling a `u`-scaled quantum momentum map (`u : Rˣ`) by `u⁻¹` yields a quantum momentum map
for `ρ`. -/
theorem IsScaledQuantumMomentumMap.isQuantumMomentumMap_unscaleUnits {u : Rˣ} {Φ : L →ₗ[R] A}
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    (hΦ : Φ.IsScaledQuantumMomentumMap ρ (u : R)) :
    hΦ.unscaleUnits.IsQuantumMomentumMap ρ :=
  ((Units.inv_mul u ▸ hΦ.smul (↑u⁻¹ : R)) :
    ((↑u⁻¹ : R) • Φ).IsScaledQuantumMomentumMap ρ 1).isQuantumMomentumMap_toLieHom

/-- Any `L`-equivariant `ħ`-scaled weak quantum momentum map is an `ħ`-scaled quantum momentum map
(with no hypothesis on `ħ`). -/
theorem IsScaledWeakQuantumMomentumMap.isScaledQuantumMomentumMap_of_equivariant
    {Φ : L →ₗ[R] A} {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {ħ : R}
    (hΦ : Φ.IsScaledWeakQuantumMomentumMap ρ ħ)
    (heq : ∀ x y : L, (ρ x : Module.End R A) (Φ y) = Φ ⁅x, y⁆) :
    Φ.IsScaledQuantumMomentumMap ρ ħ :=
  ⟨fun x y ↦ (hΦ.mul_sub_mul x (Φ y)).trans (congrArg (ħ • ·) (heq x y)), hΦ⟩

/-- Conversely, if scalar multiplication by `ħ` is injective on `A`, any `ħ`-scaled quantum
momentum map is `L`-equivariant. -/
theorem IsScaledQuantumMomentumMap.equivariant_of_smul_injective
    {Φ : L →ₗ[R] A} {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {ħ : R}
    (hΦ : Φ.IsScaledQuantumMomentumMap ρ ħ)
    (hreg : Function.Injective (fun a : A ↦ ħ • a)) (x y : L) :
    (ρ x : Module.End R A) (Φ y) = Φ ⁅x, y⁆ :=
  hreg <| (hΦ.isScaledWeakQuantumMomentumMap.mul_sub_mul x (Φ y)).symm.trans
    (hΦ.mul_sub_mul_apply x y)

/-- Alternation on the diagonal of `scaledMomentumCocycle`. -/
theorem scaledMomentumCocycle_self (ħ : R) (Φ : L →ₗ[R] A) (x : L) :
    scaledMomentumCocycle ħ Φ x x = 0 := by
  simp

/-- Skew-symmetry of `scaledMomentumCocycle`. -/
theorem scaledMomentumCocycle_skew (ħ : R) (Φ : L →ₗ[R] A) (x y : L) :
    scaledMomentumCocycle ħ Φ x y = -scaledMomentumCocycle ħ Φ y x := by
  rw [scaledMomentumCocycle_apply, scaledMomentumCocycle_apply, ← lie_skew x y, map_neg, smul_neg]
  abel

/-- Alternation on the diagonal of `momentumCocycle`. -/
theorem momentumCocycle_self (Φ : L →ₗ[R] A) (x : L) :
    Φ.momentumCocycle x x = 0 := by
  simp

/-- Skew-symmetry of `momentumCocycle`. -/
theorem momentumCocycle_skew (Φ : L →ₗ[R] A) (x y : L) :
    Φ.momentumCocycle x y = -Φ.momentumCocycle y x :=
  scaledMomentumCocycle_skew 1 Φ x y

/-- An `ħ`-scaled weak quantum momentum map is an `ħ`-scaled quantum momentum map if and only if
its `ħ`-scaled momentum cocycle vanishes identically. -/
theorem IsScaledWeakQuantumMomentumMap.isScaledQuantumMomentumMap_iff_scaledMomentumCocycle_eq_zero
    {Φ : L →ₗ[R] A} {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {ħ : R}
    (hΦ : Φ.IsScaledWeakQuantumMomentumMap ρ ħ) :
    Φ.IsScaledQuantumMomentumMap ρ ħ ↔ scaledMomentumCocycle ħ Φ = 0 := by
  rw [isScaledQuantumMomentumMap_iff, ← isScaledWeakQuantumMomentumMap_iff, and_iff_left hΦ,
    LinearMap.ext_iff₂]
  refine forall₂_congr fun x y ↦ ?_
  rw [scaledMomentumCocycle_apply, LinearMap.zero_apply, LinearMap.zero_apply, sub_eq_zero]

/-- Unconditional centrality: over any commutative ring `R` and for any scalar `ħ : R`, the
cocycle `scaledMomentumCocycle ħ Φ x y` of an `ħ`-scaled weak quantum momentum map lies in
`Subalgebra.center R A`. -/
theorem IsScaledWeakQuantumMomentumMap.scaledMomentumCocycle_mem_center
    {Φ : L →ₗ[R] A} {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {ħ : R}
    (hΦ : Φ.IsScaledWeakQuantumMomentumMap ρ ħ) (x y : L) :
    scaledMomentumCocycle ħ Φ x y ∈ Subalgebra.center R A := by
  rw [Subalgebra.mem_center_iff]
  intro a
  symm
  rw [← sub_eq_zero]
  change ⁅scaledMomentumCocycle ħ Φ x y, a⁆ = 0
  have hρxy : (ρ ⁅x, y⁆ : Module.End R A) a =
      (ρ x : Module.End R A) ((ρ y : Module.End R A) a) -
        (ρ y : Module.End R A) ((ρ x : Module.End R A) a) := by
    have h := congrArg (fun D : TauCeti.derivationLieAlgebra R A ↦ (D : Module.End R A) a)
      (ρ.map_lie x y)
    simpa only [LieSubalgebra.coe_bracket, Ring.lie_def, LinearMap.sub_apply,
      mul_apply_eq_comp] using h
  have hjac : ⁅⁅Φ x, Φ y⁆, a⁆ = ⁅Φ x, ⁅Φ y, a⁆⁆ - ⁅Φ y, ⁅Φ x, a⁆⁆ := by
    simp only [LieRing.of_associative_ring_bracket, mul_sub, sub_mul, mul_assoc]
    abel
  calc
    ⁅scaledMomentumCocycle ħ Φ x y, a⁆ = ⁅⁅Φ x, Φ y⁆ - ħ • Φ ⁅x, y⁆, a⁆ := rfl
    _ = ⁅⁅Φ x, Φ y⁆, a⁆ - ħ • ⁅Φ ⁅x, y⁆, a⁆ := by rw [sub_lie, smul_lie]
    _ = ⁅Φ x, ⁅Φ y, a⁆⁆ - ⁅Φ y, ⁅Φ x, a⁆⁆ - ħ • (ħ • (ρ ⁅x, y⁆ : Module.End R A) a) := by
      rw [hjac, hΦ.lie_eq ⁅x, y⁆ a]
    _ = ⁅Φ x, ħ • (ρ y : Module.End R A) a⁆ - ⁅Φ y, ħ • (ρ x : Module.End R A) a⁆ -
          ħ • (ħ • (ρ ⁅x, y⁆ : Module.End R A) a) := by
      rw [hΦ.lie_eq y a, hΦ.lie_eq x a]
    _ = ħ • (ħ • (ρ x : Module.End R A) ((ρ y : Module.End R A) a)) -
          ħ • (ħ • (ρ y : Module.End R A) ((ρ x : Module.End R A) a)) -
          ħ • (ħ • (ρ ⁅x, y⁆ : Module.End R A) a) := by
      rw [lie_smul, lie_smul, hΦ.lie_eq x, hΦ.lie_eq y]
    _ = ħ • (ħ • ((ρ x : Module.End R A) ((ρ y : Module.End R A) a) -
          (ρ y : Module.End R A) ((ρ x : Module.End R A) a) -
          (ρ ⁅x, y⁆ : Module.End R A) a)) := by
      simp only [smul_sub]
    _ = 0 := by rw [hρxy, sub_self, smul_zero, smul_zero]

/-- For any unscaled weak quantum momentum map `Φ`, every value `Φ.momentumCocycle x y` lies in
`Subalgebra.center R A`. -/
theorem IsWeakQuantumMomentumMap.momentumCocycle_mem_center
    {Φ : L →ₗ[R] A} {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    (hΦ : Φ.IsWeakQuantumMomentumMap ρ) (x y : L) :
    Φ.momentumCocycle x y ∈ Subalgebra.center R A :=
  hΦ.isScaledWeakQuantumMomentumMap_one.scaledMomentumCocycle_mem_center x y

/-- Cyclic `ħ`-multiplied Chevalley-Eilenberg `2`-cocycle identity for `scaledMomentumCocycle`. -/
theorem IsScaledWeakQuantumMomentumMap.smul_scaledMomentumCocycle_jacobi
    {Φ : L →ₗ[R] A} {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {ħ : R}
    (hΦ : Φ.IsScaledWeakQuantumMomentumMap ρ ħ) (x y z : L) :
    ħ • (scaledMomentumCocycle ħ Φ ⁅x, y⁆ z + scaledMomentumCocycle ħ Φ ⁅y, z⁆ x +
      scaledMomentumCocycle ħ Φ ⁅z, x⁆ y) = 0 := by
  have hterm (u v w : L) :
      ħ • scaledMomentumCocycle ħ Φ ⁅u, v⁆ w =
        ⁅⁅Φ u, Φ v⁆, Φ w⁆ - (ħ * ħ) • Φ ⁅⁅u, v⁆, w⁆ := by
    have hcent : ⁅scaledMomentumCocycle ħ Φ u v, Φ w⁆ = 0 := by
      rw [LieRing.of_associative_ring_bracket,
        Subalgebra.mem_center_iff.mp (hΦ.scaledMomentumCocycle_mem_center u v) (Φ w), sub_self]
    have hsub : ħ • Φ ⁅u, v⁆ = ⁅Φ u, Φ v⁆ - scaledMomentumCocycle ħ Φ u v := by
      rw [scaledMomentumCocycle_apply, LieRing.of_associative_ring_bracket, sub_sub_cancel]
    calc
      ħ • scaledMomentumCocycle ħ Φ ⁅u, v⁆ w =
          ħ • ⁅Φ ⁅u, v⁆, Φ w⁆ - ħ • (ħ • Φ ⁅⁅u, v⁆, w⁆) := by
        rw [scaledMomentumCocycle_apply, LieRing.of_associative_ring_bracket, smul_sub]
      _ = ⁅ħ • Φ ⁅u, v⁆, Φ w⁆ - (ħ * ħ) • Φ ⁅⁅u, v⁆, w⁆ := by
        rw [smul_lie, mul_smul]
      _ = ⁅⁅Φ u, Φ v⁆, Φ w⁆ - (ħ * ħ) • Φ ⁅⁅u, v⁆, w⁆ := by
        rw [hsub, sub_lie, hcent, sub_zero]
  have hjacA : ⁅⁅Φ x, Φ y⁆, Φ z⁆ + ⁅⁅Φ y, Φ z⁆, Φ x⁆ + ⁅⁅Φ z, Φ x⁆, Φ y⁆ = 0 := by
    have hj := lie_jacobi (Φ z) (Φ x) (Φ y)
    rw [← lie_skew ⁅Φ x, Φ y⁆ (Φ z), ← lie_skew ⁅Φ y, Φ z⁆ (Φ x), ← lie_skew ⁅Φ z, Φ x⁆ (Φ y)]
    rw [← neg_eq_zero]
    convert hj using 1
    abel
  have hjacL : Φ ⁅⁅x, y⁆, z⁆ + Φ ⁅⁅y, z⁆, x⁆ + Φ ⁅⁅z, x⁆, y⁆ = 0 := by
    have hj : ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
      have h0 := lie_jacobi z x y
      rw [← lie_skew ⁅x, y⁆ z, ← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y, ← neg_eq_zero]
      convert h0 using 1
      abel
    rw [← map_add, ← map_add, hj, map_zero]
  rw [smul_add, smul_add, hterm x y z, hterm y z x, hterm z x y]
  calc
    (⁅⁅Φ x, Φ y⁆, Φ z⁆ - (ħ * ħ) • Φ ⁅⁅x, y⁆, z⁆) +
        (⁅⁅Φ y, Φ z⁆, Φ x⁆ - (ħ * ħ) • Φ ⁅⁅y, z⁆, x⁆) +
        (⁅⁅Φ z, Φ x⁆, Φ y⁆ - (ħ * ħ) • Φ ⁅⁅z, x⁆, y⁆) =
      (⁅⁅Φ x, Φ y⁆, Φ z⁆ + ⁅⁅Φ y, Φ z⁆, Φ x⁆ + ⁅⁅Φ z, Φ x⁆, Φ y⁆) -
        (ħ * ħ) • (Φ ⁅⁅x, y⁆, z⁆ + Φ ⁅⁅y, z⁆, x⁆ + Φ ⁅⁅z, x⁆, y⁆) := by
      simp only [smul_add]
      abel
    _ = 0 := by rw [hjacA, hjacL, smul_zero, sub_zero]

/-- For an unscaled weak quantum momentum map `Φ`, `Φ.momentumCocycle` satisfies the cyclic
Chevalley-Eilenberg `2`-cocycle identity. -/
theorem IsWeakQuantumMomentumMap.momentumCocycle_jacobi
    {Φ : L →ₗ[R] A} {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    (hΦ : Φ.IsWeakQuantumMomentumMap ρ) (x y z : L) :
    Φ.momentumCocycle ⁅x, y⁆ z + Φ.momentumCocycle ⁅y, z⁆ x + Φ.momentumCocycle ⁅z, x⁆ y = 0 := by
  simpa only [momentumCocycle_def, one_smul] using
    hΦ.isScaledWeakQuantumMomentumMap_one.smul_scaledMomentumCocycle_jacobi x y z

/-- Shifting an `ħ`-scaled weak quantum momentum map by a central `R`-linear map `χ : L →ₗ[R] A`
preserves the `ħ`-scaled weak quantum momentum map property. -/
theorem IsScaledWeakQuantumMomentumMap.add_of_mem_center
    {Φ χ : L →ₗ[R] A} {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {ħ : R}
    (hΦ : Φ.IsScaledWeakQuantumMomentumMap ρ ħ)
    (hχ : ∀ x : L, χ x ∈ Subalgebra.center R A) :
    (Φ + χ).IsScaledWeakQuantumMomentumMap ρ ħ := by
  intro x a
  have hcomm : χ x * a = a * χ x := (Subalgebra.mem_center_iff.mp (hχ x) a).symm
  calc
    (Φ + χ) x * a - a * (Φ + χ) x = (Φ x * a - a * Φ x) + (χ x * a - a * χ x) := by
      simp only [LinearMap.add_apply, add_mul, mul_add]
      abel
    _ = ħ • (ρ x : Module.End R A) a := by rw [hcomm, sub_self, add_zero, hΦ.mul_sub_mul x a]

/-- Central gauge-shift transformation law for `scaledMomentumCocycle`: adding a central linear map
`χ` subtracts the central coboundary `ħ • χ ⁅x, y⁆`. -/
theorem scaledMomentumCocycle_add_of_mem_center (ħ : R) (Φ : L →ₗ[R] A) {χ : L →ₗ[R] A}
    (hχ : ∀ x : L, χ x ∈ Subalgebra.center R A) (x y : L) :
    scaledMomentumCocycle ħ (Φ + χ) x y = scaledMomentumCocycle ħ Φ x y - ħ • χ ⁅x, y⁆ := by
  have hx : χ x * Φ y = Φ y * χ x := (Subalgebra.mem_center_iff.mp (hχ x) (Φ y)).symm
  have hy : Φ x * χ y = χ y * Φ x := Subalgebra.mem_center_iff.mp (hχ y) (Φ x)
  have hxy : χ x * χ y = χ y * χ x := (Subalgebra.mem_center_iff.mp (hχ x) (χ y)).symm
  have hcomm : (Φ x + χ x) * (Φ y + χ y) - (Φ y + χ y) * (Φ x + χ x) =
      Φ x * Φ y - Φ y * Φ x := by
    calc
      (Φ x + χ x) * (Φ y + χ y) - (Φ y + χ y) * (Φ x + χ x) =
          (Φ x * Φ y - Φ y * Φ x) + (Φ x * χ y - χ y * Φ x) +
            (χ x * Φ y - Φ y * χ x) + (χ x * χ y - χ y * χ x) := by
        simp only [add_mul, mul_add]
        abel
      _ = Φ x * Φ y - Φ y * Φ x := by rw [hy, hx, hxy, sub_self, sub_self, sub_self]; abel
  rw [scaledMomentumCocycle_apply, scaledMomentumCocycle_apply, LinearMap.add_apply,
    LinearMap.add_apply, LinearMap.add_apply, hcomm, smul_add, sub_add_eq_sub_sub]

/-- Central gauge-shift transformation law for `momentumCocycle`. -/
theorem momentumCocycle_add_of_mem_center (Φ : L →ₗ[R] A) {χ : L →ₗ[R] A}
    (hχ : ∀ x : L, χ x ∈ Subalgebra.center R A) (x y : L) :
    (Φ + χ).momentumCocycle x y = Φ.momentumCocycle x y - χ ⁅x, y⁆ := by
  simpa only [momentumCocycle_def, one_smul] using
    scaledMomentumCocycle_add_of_mem_center 1 Φ hχ x y

/-- For an unscaled weak quantum momentum map `Φ` and a central linear map `χ`, the shifted map
`Φ + χ` is a `1`-scaled quantum momentum map if and only if `Φ.momentumCocycle x y = χ ⁅x, y⁆`
for all `x, y : L`. -/
theorem IsWeakQuantumMomentumMap.isScaledQuantumMomentumMap_one_add_iff_of_mem_center
    {Φ : L →ₗ[R] A} {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A}
    (hΦ : Φ.IsWeakQuantumMomentumMap ρ) {χ : L →ₗ[R] A}
    (hχ : ∀ x : L, χ x ∈ Subalgebra.center R A) :
    (Φ + χ).IsScaledQuantumMomentumMap ρ 1 ↔ ∀ x y : L, Φ.momentumCocycle x y = χ ⁅x, y⁆ := by
  rw [(hΦ.isScaledWeakQuantumMomentumMap_one.add_of_mem_center
    hχ).isScaledQuantumMomentumMap_iff_scaledMomentumCocycle_eq_zero, LinearMap.ext_iff₂]
  refine forall₂_congr fun x y ↦ ?_
  rw [scaledMomentumCocycle_add_of_mem_center 1 Φ hχ x y, scaledMomentumCocycle_one, one_smul,
    LinearMap.zero_apply, LinearMap.zero_apply, sub_eq_zero]

end RescalingAndCocycle

end LinearMap

namespace LieHom

section ClassificationAndUniqueness

variable {R L A : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Ring A] [Algebra R A]

/-- The difference of two quantum momentum maps for the same derivation action `ρ` takes values in
`Subalgebra.center R A`. -/
theorem IsQuantumMomentumMap.sub_mem_center
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ₁ Φ₂ : L →ₗ⁅R⁆ A}
    (hΦ₁ : Φ₁.IsQuantumMomentumMap ρ) (hΦ₂ : Φ₂.IsQuantumMomentumMap ρ) (x : L) :
    Φ₁ x - Φ₂ x ∈ Subalgebra.center R A := by
  rw [Subalgebra.mem_center_iff]
  intro a
  symm
  rw [← sub_eq_zero]
  calc
    (Φ₁ x - Φ₂ x) * a - a * (Φ₁ x - Φ₂ x) = (Φ₁ x * a - a * Φ₁ x) - (Φ₂ x * a - a * Φ₂ x) := by
      simp only [sub_mul, mul_sub]
      abel
    _ = 0 := by rw [hΦ₁.mul_sub_mul x a, hΦ₂.mul_sub_mul x a, sub_self]

/-- The linear difference `Φ₁ - Φ₂` of two quantum momentum maps for `ρ` vanishes on every Lie
commutator `⁅x, y⁆`. -/
theorem IsQuantumMomentumMap.sub_apply_lie_eq_zero
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ₁ Φ₂ : L →ₗ⁅R⁆ A}
    (hΦ₁ : Φ₁.IsQuantumMomentumMap ρ) (hΦ₂ : Φ₂.IsQuantumMomentumMap ρ) (x y : L) :
    (Φ₁.toLinearMap - Φ₂.toLinearMap) ⁅x, y⁆ = 0 := by
  let χ : L →ₗ[R] A := Φ₁.toLinearMap - Φ₂.toLinearMap
  have hχ : ∀ z : L, χ z ∈ Subalgebra.center R A := fun z ↦ hΦ₁.sub_mem_center hΦ₂ z
  have hadd : Φ₂.toLinearMap + χ = Φ₁.toLinearMap := add_sub_cancel Φ₂.toLinearMap Φ₁.toLinearMap
  have hΦ₂w : Φ₂.toLinearMap.IsWeakQuantumMomentumMap ρ := fun z a ↦ hΦ₂.mul_sub_mul z a
  have hΦ₁s : (Φ₂.toLinearMap + χ).IsScaledQuantumMomentumMap ρ 1 :=
    hadd.symm ▸ hΦ₁.isScaledQuantumMomentumMap_one
  have hcoc := (hΦ₂w.isScaledQuantumMomentumMap_one_add_iff_of_mem_center hχ).mp hΦ₁s x y
  have hzero : Φ₂.toLinearMap.momentumCocycle x y = 0 := by
    rw [LinearMap.momentumCocycle_apply]
    simpa only [coe_toLinearMap, ← LieRing.of_associative_ring_bracket, Φ₂.map_lie] using
      sub_self (Φ₂ ⁅x, y⁆)
  exact hcoc.symm.trans hzero

/-- Any two quantum momentum maps for the same derivation action `ρ` agree on the derived ideal
`LieAlgebra.derivedSeries R L 1 = ⁅L, L⁆`. -/
theorem IsQuantumMomentumMap.eq_on_derivedSeries_one
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ₁ Φ₂ : L →ₗ⁅R⁆ A}
    (hΦ₁ : Φ₁.IsQuantumMomentumMap ρ) (hΦ₂ : Φ₂.IsQuantumMomentumMap ρ)
    {w : L} (hw : w ∈ LieAlgebra.derivedSeries R L 1) :
    Φ₁ w = Φ₂ w := by
  have hmem : w ∈ Submodule.span R {z : L | ∃ x y : L, ⁅x, y⁆ = z} := by
    rwa [← LieAlgebra.coe_derivedSeries_one_eq]
  rw [← sub_eq_zero]
  change (Φ₁.toLinearMap - Φ₂.toLinearMap) w = 0
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨x, y, rfl⟩
    exact hΦ₁.sub_apply_lie_eq_zero hΦ₂ x y
  · exact map_zero _
  · intro u v _ _ hu hv
    rw [map_add, hu, hv, add_zero]
  · intro r u _ hu
    rw [map_smul, hu, smul_zero]

/-- Central shift of a Lie algebra homomorphism `Φ : L →ₗ⁅R⁆ A` by a central Lie algebra
homomorphism `χ : L →ₗ⁅R⁆ A`. -/
def addCentral (Φ χ : L →ₗ⁅R⁆ A) (hχ : ∀ x : L, χ x ∈ Subalgebra.center R A) :
    L →ₗ⁅R⁆ A where
  toLinearMap := Φ.toLinearMap + χ.toLinearMap
  map_lie' {x y} := by
    change Φ ⁅x, y⁆ + χ ⁅x, y⁆ = (Φ x + χ x) * (Φ y + χ y) - (Φ y + χ y) * (Φ x + χ x)
    have hχ0 : χ ⁅x, y⁆ = 0 := by
      rw [χ.map_lie, LieRing.of_associative_ring_bracket,
        Subalgebra.mem_center_iff.mp (hχ y) (χ x), sub_self]
    have hx : χ x * Φ y = Φ y * χ x := (Subalgebra.mem_center_iff.mp (hχ x) (Φ y)).symm
    have hy : Φ x * χ y = χ y * Φ x := Subalgebra.mem_center_iff.mp (hχ y) (Φ x)
    have hxy : χ x * χ y = χ y * χ x := (Subalgebra.mem_center_iff.mp (hχ x) (χ y)).symm
    rw [hχ0, add_zero, Φ.map_lie, LieRing.of_associative_ring_bracket]
    calc
      Φ x * Φ y - Φ y * Φ x =
          (Φ x * Φ y - Φ y * Φ x) + (Φ x * χ y - χ y * Φ x) +
            (χ x * Φ y - Φ y * χ x) + (χ x * χ y - χ y * χ x) := by
        rw [hy, hx, hxy, sub_self, sub_self, sub_self]
        abel
      _ = (Φ x + χ x) * (Φ y + χ y) - (Φ y + χ y) * (Φ x + χ x) := by
        simp only [add_mul, mul_add]
        abel

/-- Underlying linear map of `LieHom.addCentral`. -/
theorem addCentral_def (Φ χ : L →ₗ⁅R⁆ A) (hχ : ∀ x : L, χ x ∈ Subalgebra.center R A) :
    (Φ.addCentral χ hχ).toLinearMap = Φ.toLinearMap + χ.toLinearMap :=
  (rfl)

/-- Pointwise evaluation of `LieHom.addCentral`. -/
@[simp, grind =]
theorem addCentral_apply (Φ χ : L →ₗ⁅R⁆ A) (hχ : ∀ x : L, χ x ∈ Subalgebra.center R A)
    (x : L) :
    Φ.addCentral χ hχ x = Φ x + χ x :=
  (rfl)

/-- Shifting a quantum momentum map `Φ` by a central Lie algebra homomorphism `χ` produces a
quantum momentum map for the same action `ρ`. -/
theorem IsQuantumMomentumMap.addCentral
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ χ : L →ₗ⁅R⁆ A}
    (hΦ : Φ.IsQuantumMomentumMap ρ) (hχ : ∀ x : L, χ x ∈ Subalgebra.center R A) :
    (Φ.addCentral χ hχ).IsQuantumMomentumMap ρ := by
  rw [isQuantumMomentumMap_iff]
  intro x a
  have hΦw : Φ.toLinearMap.IsScaledWeakQuantumMomentumMap ρ 1 :=
    hΦ.isScaledQuantumMomentumMap_one.isScaledWeakQuantumMomentumMap
  simpa only [addCentral_apply, LinearMap.add_apply, coe_toLinearMap, one_smul] using
    (hΦw.add_of_mem_center (χ := χ.toLinearMap) hχ).mul_sub_mul x a

/-- Perfect-algebra uniqueness: if `L = ⁅L, L⁆` (`LieAlgebra.derivedSeries R L 1 = ⊤`), then any
two quantum momentum maps `Φ₁, Φ₂ : L →ₗ⁅R⁆ A` for `ρ` are equal. -/
theorem IsQuantumMomentumMap.unique_of_derivedSeries_one_eq_top
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {Φ₁ Φ₂ : L →ₗ⁅R⁆ A}
    (hΦ₁ : Φ₁.IsQuantumMomentumMap ρ) (hΦ₂ : Φ₂.IsQuantumMomentumMap ρ)
    (hperf : LieAlgebra.derivedSeries R L 1 = ⊤) :
    Φ₁ = Φ₂ := by
  ext x
  exact hΦ₁.eq_on_derivedSeries_one hΦ₂ (hperf.symm ▸ LieSubmodule.mem_top x)

end ClassificationAndUniqueness

section WeylObstruction

/-- The **first Weyl algebra** `W₁(R) = R[T][∂; d/dT]`, realized as the differential-operator Ore
extension `TauCeti.OreExtension` over `Polynomial R` associated with formal differentiation. -/
abbrev FirstWeylAlgebra (R : Type*) [CommRing R] : Type _ :=
  TauCeti.OreExtension (AlgHom.id R (Polynomial R))
    (TauCeti.derivationLieAlgebra.toSigmaDerivation
      (TauCeti.derivationEquivDerivationLieAlgebra (Polynomial.derivative' (R := R))))

private theorem lie_X_C_X_firstWeylAlgebra (R : Type*) [CommRing R] :
    (TauCeti.OreExtension.X : FirstWeylAlgebra R) * TauCeti.OreExtension.C Polynomial.X -
      TauCeti.OreExtension.C Polynomial.X * TauCeti.OreExtension.X = 1 := by
  have h := TauCeti.OreExtension.X_mul_C_sub_C_mul_X
    (TauCeti.derivationEquivDerivationLieAlgebra (Polynomial.derivative' (R := R))) Polynomial.X
  simpa only [TauCeti.derivationEquivDerivationLieAlgebra_apply, Polynomial.derivative'_apply,
    Polynomial.derivative_X, TauCeti.OreExtension.C_one] using h

/-- Canonical `R`-linear phase-space generator map `(R × R) →ₗ[R] FirstWeylAlgebra R` sending
`(a, b)` to `a • ∂ + b • T`. -/
noncomputable def weylWeakMomentumMap (R : Type*) [CommRing R] :
    (R × R) →ₗ[R] FirstWeylAlgebra R where
  toFun v :=
    algebraMap R (FirstWeylAlgebra R) v.1 * TauCeti.OreExtension.X +
      algebraMap R (FirstWeylAlgebra R) v.2 * TauCeti.OreExtension.C Polynomial.X
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul]
    abel
  map_smul' r v := by
    rw [RingHom.id_apply, Algebra.smul_def (r := r) (x := algebraMap R _ _ * _ + _), mul_add]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul, mul_assoc]

/-- Definitional unfolding of `LieHom.weylWeakMomentumMap`. -/
theorem weylWeakMomentumMap_def (R : Type*) [CommRing R] (v : R × R) :
    weylWeakMomentumMap R v =
      algebraMap R (FirstWeylAlgebra R) v.1 * TauCeti.OreExtension.X +
        algebraMap R (FirstWeylAlgebra R) v.2 * TauCeti.OreExtension.C Polynomial.X :=
  (rfl)

/-- Pointwise evaluation of `LieHom.weylWeakMomentumMap`. -/
@[simp, grind =]
theorem weylWeakMomentumMap_apply {R : Type*} [CommRing R] (v : R × R) :
    weylWeakMomentumMap R v =
      algebraMap R (FirstWeylAlgebra R) v.1 * TauCeti.OreExtension.X +
        algebraMap R (FirstWeylAlgebra R) v.2 * TauCeti.OreExtension.C Polynomial.X :=
  (rfl)

private theorem commutator_linearComb_eq_algebraMap {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {D T : A} (hDT : D * T - T * D = 1) (v₁ v₂ : R × R) :
    (algebraMap R A v₁.1 * D + algebraMap R A v₁.2 * T) *
        (algebraMap R A v₂.1 * D + algebraMap R A v₂.2 * T) -
      (algebraMap R A v₂.1 * D + algebraMap R A v₂.2 * T) *
        (algebraMap R A v₁.1 * D + algebraMap R A v₁.2 * T) =
      algebraMap R A (v₁.1 * v₂.2 - v₁.2 * v₂.1) := by
  have h1 : ⁅D, T⁆ = 1 := hDT
  have h2 : ⁅T, D⁆ = -1 := by rw [← lie_skew T D, h1]
  rw [← Algebra.smul_def, ← Algebra.smul_def, ← Algebra.smul_def, ← Algebra.smul_def,
    ← LieRing.of_associative_ring_bracket]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero, zero_add,
    smul_smul, h1, h2, smul_neg, Algebra.algebraMap_eq_smul_one, sub_smul, mul_comm v₂.1 v₁.2,
    mul_comm v₂.2 v₁.1]
  abel

/-- Commutator formula for linear phase-space generators in `FirstWeylAlgebra R`:
`⁅Φ v₁, Φ v₂⁆ = algebraMap R (FirstWeylAlgebra R) (v₁.1 * v₂.2 - v₁.2 * v₂.1)`. -/
theorem lie_weylWeakMomentumMap {R : Type*} [CommRing R] (v₁ v₂ : R × R) :
    ⁅weylWeakMomentumMap R v₁, weylWeakMomentumMap R v₂⁆ =
      algebraMap R (FirstWeylAlgebra R) (v₁.1 * v₂.2 - v₁.2 * v₂.1) :=
  commutator_linearComb_eq_algebraMap (lie_X_C_X_firstWeylAlgebra R) v₁ v₂

/-- Every commutator `⁅weylWeakMomentumMap R v₁, weylWeakMomentumMap R v₂⁆` is central in
`FirstWeylAlgebra R`. -/
theorem lie_weylWeakMomentumMap_mem_center {R : Type*} [CommRing R] (v₁ v₂ : R × R) :
    ⁅weylWeakMomentumMap R v₁, weylWeakMomentumMap R v₂⁆ ∈
      Subalgebra.center R (FirstWeylAlgebra R) := by
  rw [lie_weylWeakMomentumMap]
  exact Subalgebra.algebraMap_mem (Subalgebra.center R (FirstWeylAlgebra R)) _

private theorem innerDerivation_comp_lie_eq_zero {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (Φ : (R × R) →ₗ[R] A)
    (hcent : ∀ v₁ v₂ : R × R, ⁅Φ v₁, Φ v₂⁆ ∈ Subalgebra.center R A) (v₁ v₂ : R × R) :
    ((TauCeti.innerDerivation R).toLinearMap.comp Φ) ⁅v₁, v₂⁆ =
      ⁅((TauCeti.innerDerivation R).toLinearMap.comp Φ) v₁,
        ((TauCeti.innerDerivation R).toLinearMap.comp Φ) v₂⁆ := by
  have hv : ⁅v₁, v₂⁆ = (0 : R × R) := by
    ext <;> simp [LieRing.of_associative_ring_bracket, mul_comm]
  rw [hv, map_zero, LinearMap.comp_apply, LinearMap.comp_apply, LieHom.coe_toLinearMap,
    ← (TauCeti.innerDerivation R).map_lie]
  exact (TauCeti.innerDerivation_eq_zero_of_mem_center R (hcent v₁ v₂)).symm

/-- Abelian phase-space translation action of `R × R` on `FirstWeylAlgebra R` by inner derivations
`v ↦ ad (weylWeakMomentumMap R v)`. -/
noncomputable def weylTranslationAction (R : Type*) [CommRing R] :
    (R × R) →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R (FirstWeylAlgebra R) where
  toLinearMap := (TauCeti.innerDerivation R).toLinearMap.comp (weylWeakMomentumMap R)
  map_lie' {v₁ v₂} :=
    innerDerivation_comp_lie_eq_zero (weylWeakMomentumMap R)
      lie_weylWeakMomentumMap_mem_center v₁ v₂

/-- Definitional unfolding of `LieHom.weylTranslationAction`. -/
theorem weylTranslationAction_def (R : Type*) [CommRing R] (v : R × R) :
    weylTranslationAction R v = TauCeti.innerDerivation R (weylWeakMomentumMap R v) :=
  (rfl)

/-- Pointwise action of `LieHom.weylTranslationAction` on `FirstWeylAlgebra R`. -/
@[simp, grind =]
theorem coe_weylTranslationAction_apply {R : Type*} [CommRing R] (v : R × R)
    (w : FirstWeylAlgebra R) :
    (weylTranslationAction R v : Module.End R (FirstWeylAlgebra R)) w =
      weylWeakMomentumMap R v * w - w * weylWeakMomentumMap R v := by
  rw [weylTranslationAction_def, TauCeti.coe_innerDerivation, LieAlgebra.ad_apply,
    LieRing.of_associative_ring_bracket]

/-- `weylWeakMomentumMap R` is an unscaled weak quantum momentum map for
`weylTranslationAction R`. -/
theorem isWeakQuantumMomentumMap_weylWeakMomentumMap (R : Type*) [CommRing R] :
    (weylWeakMomentumMap R).IsWeakQuantumMomentumMap (weylTranslationAction R) := by
  rw [LinearMap.isWeakQuantumMomentumMap_iff]
  intro v w
  exact (coe_weylTranslationAction_apply v w).symm

/-- On the standard basis `(1, 0)` and `(0, 1)` of `R × R`, the central momentum cocycle of
`weylWeakMomentumMap R` evaluates to `1 : FirstWeylAlgebra R`. -/
theorem momentumCocycle_weylWeakMomentumMap_stdBasis (R : Type*) [CommRing R] :
    (weylWeakMomentumMap R).momentumCocycle (1, 0) (0, 1) = 1 := by
  have hb : ⁅((1 : R), (0 : R)), ((0 : R), (1 : R))⁆ = 0 := by
    ext <;> simp [LieRing.of_associative_ring_bracket]
  have hc := lie_weylWeakMomentumMap (R := R) (1, 0) (0, 1)
  rw [LinearMap.momentumCocycle_apply, ← LieRing.of_associative_ring_bracket, hc, hb, map_zero,
    sub_zero]
  simp

/-- Over any nontrivial commutative ring `R`, the central cocycle value
`(weylWeakMomentumMap R).momentumCocycle (1, 0) (0, 1) = 1` is nonzero in `FirstWeylAlgebra R`. -/
theorem momentumCocycle_weylWeakMomentumMap_stdBasis_ne_zero (R : Type*) [CommRing R]
    [Nontrivial R] :
    (weylWeakMomentumMap R).momentumCocycle (1, 0) (0, 1) ≠ 0 := by
  rw [momentumCocycle_weylWeakMomentumMap_stdBasis]
  exact one_ne_zero

/-- Weyl-Heisenberg central-cocycle obstruction: over any nontrivial commutative ring `R`, the
inner-derivation action `weylTranslationAction R` on `FirstWeylAlgebra R` admits **no** quantum
momentum map `(R × R) →ₗ⁅R⁆ FirstWeylAlgebra R`. -/
theorem not_exists_isQuantumMomentumMap_weylTranslationAction (R : Type*) [CommRing R]
    [Nontrivial R] :
    ¬ ∃ Ψ : (R × R) →ₗ⁅R⁆ FirstWeylAlgebra R,
      Ψ.IsQuantumMomentumMap (weylTranslationAction R) := by
  rintro ⟨Ψ, hΨ⟩
  let χ : (R × R) →ₗ[R] FirstWeylAlgebra R := Ψ.toLinearMap - weylWeakMomentumMap R
  have hχ : ∀ v : R × R, χ v ∈ Subalgebra.center R (FirstWeylAlgebra R) := by
    intro v
    rw [Subalgebra.mem_center_iff]
    intro w
    symm
    rw [← sub_eq_zero]
    have hdiff : χ v * w - w * χ v =
        (Ψ v * w - w * Ψ v) -
          (weylWeakMomentumMap R v * w - w * weylWeakMomentumMap R v) := by
      change (Ψ v - weylWeakMomentumMap R v) * w - w * (Ψ v - weylWeakMomentumMap R v) = _
      simp only [sub_mul, mul_sub]
      abel
    rw [hdiff, hΨ.mul_sub_mul v w, coe_weylTranslationAction_apply, sub_self]
  have hadd : weylWeakMomentumMap R + χ = Ψ.toLinearMap :=
    add_sub_cancel (weylWeakMomentumMap R) Ψ.toLinearMap
  have hΨs : (weylWeakMomentumMap R + χ).IsScaledQuantumMomentumMap (weylTranslationAction R) 1 :=
    hadd.symm ▸ hΨ.isScaledQuantumMomentumMap_one
  have hcoc := ((isWeakQuantumMomentumMap_weylWeakMomentumMap
    R).isScaledQuantumMomentumMap_one_add_iff_of_mem_center hχ).mp hΨs (1, 0) (0, 1)
  have hb : ⁅((1 : R), (0 : R)), ((0 : R), (1 : R))⁆ = 0 := by
    ext <;> simp [LieRing.of_associative_ring_bracket]
  rw [hb, map_zero] at hcoc
  exact momentumCocycle_weylWeakMomentumMap_stdBasis_ne_zero R hcoc

private theorem not_isWeakQuantumMomentumMap_zero {R L A : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [Ring A] [Algebra R A]
    {ρ : L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A} {x : L} {a : A}
    (hne : (ρ x : Module.End R A) a ≠ 0) :
    ¬ (0 : L →ₗ[R] A).IsWeakQuantumMomentumMap ρ := by
  intro h0
  have hval := h0.mul_sub_mul x a
  rw [LinearMap.zero_apply, zero_mul, mul_zero, sub_self] at hval
  exact hne hval.symm

/-- Non-tautology separation witness over any nontrivial commutative ring `R`: on
`FirstWeylAlgebra R`, `weylWeakMomentumMap R` is an unscaled weak quantum momentum map for
`weylTranslationAction R` that is **not** a `1`-scaled quantum momentum map, whereas `0` is **not**
a weak quantum momentum map for `weylTranslationAction R`. -/
theorem isWeakQuantumMomentumMap_and_not_isScaled_weylWeakMomentumMap
    (R : Type*) [CommRing R] [Nontrivial R] :
    (weylWeakMomentumMap R).IsWeakQuantumMomentumMap (weylTranslationAction R) ∧
      ¬ (weylWeakMomentumMap R).IsScaledQuantumMomentumMap (weylTranslationAction R) 1 ∧
      ¬ (0 : (R × R) →ₗ[R] FirstWeylAlgebra R).IsWeakQuantumMomentumMap
        (weylTranslationAction R) := by
  refine ⟨isWeakQuantumMomentumMap_weylWeakMomentumMap R, fun h1 ↦
    not_exists_isQuantumMomentumMap_weylTranslationAction R
      ⟨h1.toLieHom, h1.isQuantumMomentumMap_toLieHom⟩,
    not_isWeakQuantumMomentumMap_zero (x := (1, 0))
      (a := TauCeti.OreExtension.C Polynomial.X) ?_⟩
  rw [coe_weylTranslationAction_apply, weylWeakMomentumMap_apply, map_one, map_zero, one_mul,
    zero_mul, add_zero, lie_X_C_X_firstWeylAlgebra]
  exact one_ne_zero

/-- Positive and negative `[Nontrivial R]` separation witnesses for
`LinearMap.IsScaledQuantumMomentumMap` and `LinearMap.IsScaledWeakQuantumMomentumMap`:
`matrixDiagZeroLieHom.toLinearMap` is a `1`-scaled quantum momentum map on
`Matrix (Fin 2) (Fin 2) R`, while on `FirstWeylAlgebra R`, `weylWeakMomentumMap R` is a
`1`-scaled weak quantum momentum map that fails to be a `1`-scaled quantum momentum map and `0`
fails to be a `1`-scaled weak quantum momentum map. -/
theorem isScaledQuantumMomentumMap_and_isScaledWeak_separation
    (R : Type*) [CommRing R] [Nontrivial R] :
    (matrixDiagZeroLieHom (R := R)).toLinearMap.IsScaledQuantumMomentumMap
        ((TauCeti.innerDerivation R).comp matrixDiagZeroLieHom) 1 ∧
      ¬ (weylWeakMomentumMap R).IsScaledQuantumMomentumMap (weylTranslationAction R) 1 ∧
      (weylWeakMomentumMap R).IsScaledWeakQuantumMomentumMap (weylTranslationAction R) 1 ∧
      ¬ (0 : (R × R) →ₗ[R] FirstWeylAlgebra R).IsScaledWeakQuantumMomentumMap
        (weylTranslationAction R) 1 := by
  have h := isWeakQuantumMomentumMap_and_not_isScaled_weylWeakMomentumMap R
  exact ⟨isQuantumMomentumMap_matrixDiagZeroLieHom.isScaledQuantumMomentumMap_one,
    h.2.1,
    h.1.isScaledWeakQuantumMomentumMap_one,
    mt LinearMap.isScaledWeakQuantumMomentumMap_one_iff.mp h.2.2⟩

end WeylObstruction

end LieHom

end
