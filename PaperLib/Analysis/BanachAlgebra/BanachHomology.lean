/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.ProjectiveModuleTensor
public import PaperLib.Analysis.Normed.QuantitativeOperators

/-!
# Quantitative Banach Homology: Projectivity, Injectivity, and Flatness

Relative, metric, and `C`-topological projectivity, injectivity, and flatness for contractive
Banach `A`-modules under standard Lean axioms:

1. **Quantitative homological classes**: `c`-relatively admissible epimorphisms and monomorphisms,
   `C`-relative projectivity, injectivity, and flatness, and metric and `C`-topological
   projectivity, injectivity, and flatness.
2. **Free/cofree characterizations and retract stability**: canonical `1`-admissible morphisms
   `freeLeftEpi` (`A_+ ⊗̂π P → P`), `cofreeRightMono` (`J → (A_+ →L[𝕜] J)`), and `cofreeLeftMono`,
   `1`-relative projectivity/injectivity of free/cofree modules, retract stability, and
   `C`-retraction / `C`-coretraction characterizations.
3. **Flatness–injectivity dualities**: over `ℝ` or `ℂ`, a Banach left `A`-module `F` is
   `C`-relatively flat (resp. `C`-topologically flat, resp. metrically flat) if and only if
   `StrongDual 𝕜 F` is `C`-relatively injective (resp. `C`-topologically injective, resp.
   metrically injective) as a right `A`-module.

## Main declarations

* `BanachAlgebra.IsRelProjectiveLeftWith`, `BanachAlgebra.IsRelInjectiveRightWith`,
  `BanachAlgebra.IsRelFlatLeftWith`, `BanachAlgebra.IsMetricallyProjectiveLeft`,
  `BanachAlgebra.IsTopologicallyProjectiveLeftWith`, `BanachAlgebra.IsMetricallyInjectiveRight`,
  `BanachAlgebra.IsTopologicallyInjectiveRightWith`, `BanachAlgebra.IsMetricallyFlatLeft`,
  `BanachAlgebra.IsTopologicallyFlatLeftWith`.
* `BanachAlgebra.isRelProjectiveLeftWith_iff_retraction_freeLeftEpi`,
  `BanachAlgebra.isRelInjectiveRightWith_iff_coretraction_cofreeRightMono`,
  `BanachAlgebra.isRelFlatLeftWith_iff_isRelInjectiveRightWith_dual`,
  `BanachAlgebra.isTopologicallyFlatLeftWith_iff_isTopologicallyInjectiveRightWith_dual`,
  `BanachAlgebra.isMetricallyFlatLeft_iff_isMetricallyInjectiveRight_dual`.
-/

noncomputable section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal lp TensorProduct

namespace BanachAlgebra

/-! ### 1. Relative, metric, and topological projectivity, injectivity, and flatness -/

namespace BanachLeftModuleHom

section Admissible

variable {𝕜 A X Y : Type*} [NontriviallyNormedField 𝕜]
  [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachLeftModule 𝕜 A X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachLeftModule 𝕜 A Y]

/-- A left `A`-morphism `ξ : X → Y` is a **`c`-relatively admissible epimorphism** if `0 < c` and
`ξ.toCLM` admits a bounded `𝕜`-linear right inverse `σ : Y →L[𝕜] X` with `‖σ‖ ≤ c`. -/
@[expose]
public def IsRelAdmissibleEpiWith (c : ℝ) (ξ : BanachLeftModuleHom 𝕜 A X Y) : Prop :=
  0 < c ∧ ∃ σ : Y →L[𝕜] X, ξ.toCLM.comp σ = .id 𝕜 Y ∧ ‖σ‖ ≤ c

/-- A left `A`-morphism `ξ : Y → X` is a **`c`-relatively admissible monomorphism** if `0 < c` and
`ξ.toCLM` admits a bounded `𝕜`-linear left inverse `τ : X →L[𝕜] Y` with `‖τ‖ ≤ c`. -/
@[expose]
public def IsRelAdmissibleMonoWith (c : ℝ) (ξ : BanachLeftModuleHom 𝕜 A Y X) : Prop :=
  0 < c ∧ ∃ τ : X →L[𝕜] Y, τ.comp ξ.toCLM = .id 𝕜 Y ∧ ‖τ‖ ≤ c

end Admissible

end BanachLeftModuleHom

namespace BanachRightModuleHom

section Admissible

variable {𝕜 A X Y : Type*} [NontriviallyNormedField 𝕜]
  [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachRightModule 𝕜 A X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachRightModule 𝕜 A Y]

/-- A right `A`-morphism `ξ : X → Y` is a **`c`-relatively admissible epimorphism** if `0 < c` and
`ξ.toCLM` admits a bounded `𝕜`-linear right inverse `σ : Y →L[𝕜] X` with `‖σ‖ ≤ c`. -/
@[expose]
public def IsRelAdmissibleEpiWith (c : ℝ) (ξ : BanachRightModuleHom 𝕜 A X Y) : Prop :=
  0 < c ∧ ∃ σ : Y →L[𝕜] X, ξ.toCLM.comp σ = .id 𝕜 Y ∧ ‖σ‖ ≤ c

/-- A right `A`-morphism `ξ : Y → X` is a **`c`-relatively admissible monomorphism** if `0 < c` and
`ξ.toCLM` admits a bounded `𝕜`-linear left inverse `τ : X →L[𝕜] Y` with `‖τ‖ ≤ c`. -/
@[expose]
public def IsRelAdmissibleMonoWith (c : ℝ) (ξ : BanachRightModuleHom 𝕜 A Y X) : Prop :=
  0 < c ∧ ∃ τ : X →L[𝕜] Y, τ.comp ξ.toCLM = .id 𝕜 Y ∧ ‖τ‖ ≤ c

end Admissible

end BanachRightModuleHom

section HomologicalClasses

universe u v w

/-- A Banach left `A`-module `P` is **`C`-relatively projective** if `0 < C` and every left
`A`-morphism `φ : P → Y` lifts along every `c`-relatively admissible epimorphism `ξ : X → Y` of
Banach left `A`-modules to `ψ : P → X` with `ξ ∘ ψ = φ` and `‖ψ‖ ≤ c * C * ‖φ‖`. -/
@[expose]
public def IsRelProjectiveLeftWith (C : ℝ) (𝕜 : Type u) (A : Type v) (P : Type (max u v w))
    [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup P] [NormedSpace 𝕜 P] [BanachLeftModule 𝕜 A P] : Prop :=
  0 < C ∧ ∀ ⦃X Y : Type (max u v w)⦄ [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [BanachLeftModule 𝕜 A X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [BanachLeftModule 𝕜 A Y] {c : ℝ} (ξ : BanachLeftModuleHom 𝕜 A X Y),
      ξ.IsRelAdmissibleEpiWith c → ∀ φ : BanachLeftModuleHom 𝕜 A P Y,
        ∃ ψ : BanachLeftModuleHom 𝕜 A P X, ξ.comp ψ = φ ∧ ‖ψ‖ ≤ c * C * ‖φ‖

/-- A Banach right `A`-module `P` is **`C`-relatively projective** (right-module counterpart). -/
@[expose]
public def IsRelProjectiveRightWith (C : ℝ) (𝕜 : Type u) (A : Type v) (P : Type (max u v w))
    [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup P] [NormedSpace 𝕜 P] [BanachRightModule 𝕜 A P] : Prop :=
  0 < C ∧ ∀ ⦃X Y : Type (max u v w)⦄ [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [BanachRightModule 𝕜 A X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [BanachRightModule 𝕜 A Y] {c : ℝ} (ξ : BanachRightModuleHom 𝕜 A X Y),
      ξ.IsRelAdmissibleEpiWith c → ∀ φ : BanachRightModuleHom 𝕜 A P Y,
        ∃ ψ : BanachRightModuleHom 𝕜 A P X, ξ.comp ψ = φ ∧ ‖ψ‖ ≤ c * C * ‖φ‖

/-- A Banach left `A`-module `J` is **`C`-relatively injective** if `0 < C` and every left
`A`-morphism `φ : Y → J` extends along every `c`-relatively admissible monomorphism `ξ : Y → X` of
Banach left `A`-modules to `ψ : X → J` with `ψ ∘ ξ = φ` and `‖ψ‖ ≤ c * C * ‖φ‖`. -/
@[expose]
public def IsRelInjectiveLeftWith (C : ℝ) (𝕜 : Type u) (A : Type v) (J : Type (max u v w))
    [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup J] [NormedSpace 𝕜 J] [BanachLeftModule 𝕜 A J] : Prop :=
  0 < C ∧ ∀ ⦃X Y : Type (max u v w)⦄ [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [BanachLeftModule 𝕜 A X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [BanachLeftModule 𝕜 A Y] {c : ℝ} (ξ : BanachLeftModuleHom 𝕜 A Y X),
      ξ.IsRelAdmissibleMonoWith c → ∀ φ : BanachLeftModuleHom 𝕜 A Y J,
        ∃ ψ : BanachLeftModuleHom 𝕜 A X J, ψ.comp ξ = φ ∧ ‖ψ‖ ≤ c * C * ‖φ‖

/-- A Banach right `A`-module `J` is **`C`-relatively injective** if `0 < C` and every right
`A`-morphism `φ : Y → J` extends along every `c`-relatively admissible monomorphism `ξ : Y → X` of
Banach right `A`-modules to `ψ : X → J` with `ψ ∘ ξ = φ` and `‖ψ‖ ≤ c * C * ‖φ‖`. -/
@[expose]
public def IsRelInjectiveRightWith (C : ℝ) (𝕜 : Type u) (A : Type v) (J : Type (max u v w))
    [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup J] [NormedSpace 𝕜 J] [BanachRightModule 𝕜 A J] : Prop :=
  0 < C ∧ ∀ ⦃X Y : Type (max u v w)⦄ [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [BanachRightModule 𝕜 A X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [BanachRightModule 𝕜 A Y] {c : ℝ} (ξ : BanachRightModuleHom 𝕜 A Y X),
      ξ.IsRelAdmissibleMonoWith c → ∀ φ : BanachRightModuleHom 𝕜 A Y J,
        ∃ ψ : BanachRightModuleHom 𝕜 A X J, ψ.comp ξ = φ ∧ ‖ψ‖ ≤ c * C * ‖φ‖

/-- A Banach left `A`-module `F` is **`C`-relatively flat** if `0 < C` and for every `c`-relatively
admissible monomorphism `ξ : X → Y` of Banach right `A`-modules, `ξ ⊗̂_A id_F` is `(c * C)`-
topologically injective. -/
@[expose]
public def IsRelFlatLeftWith (C : ℝ) (𝕜 : Type u) (A : Type v) (F : Type (max u v w))
    [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [BanachLeftModule 𝕜 A F] : Prop :=
  0 < C ∧ ∀ ⦃X Y : Type (max u v w)⦄ [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [BanachRightModule 𝕜 A X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [BanachRightModule 𝕜 A Y] {c : ℝ} (ξ : BanachRightModuleHom 𝕜 A X Y),
      ξ.IsRelAdmissibleMonoWith c →
        (ProjectiveModuleTensor.mapL ξ (.id 𝕜 A F)).IsTopologicallyInjectiveWith (c * C)

/-- A Banach right `A`-module `F` is **`C`-relatively flat** if `0 < C` and for every `c`-relatively
admissible monomorphism `ξ : X → Y` of Banach left `A`-modules, `id_F ⊗̂_A ξ` is `(c * C)`-
topologically injective. -/
@[expose]
public def IsRelFlatRightWith (C : ℝ) (𝕜 : Type u) (A : Type v) (F : Type (max u v w))
    [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [BanachRightModule 𝕜 A F] : Prop :=
  0 < C ∧ ∀ ⦃X Y : Type (max u v w)⦄ [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [BanachLeftModule 𝕜 A X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [BanachLeftModule 𝕜 A Y] {c : ℝ} (ξ : BanachLeftModuleHom 𝕜 A X Y),
      ξ.IsRelAdmissibleMonoWith c →
        (ProjectiveModuleTensor.mapL (.id 𝕜 A F) ξ).IsTopologicallyInjectiveWith (c * C)

/-- A Banach left `A`-module `P` is **metrically projective** if every left `A`-morphism `φ : P → Y`
lifts norm-preservingly (`‖ψ‖ ≤ ‖φ‖`) along every strictly coisometric left `A`-morphism
`ξ : X → Y` between Banach left `A`-modules. -/
@[expose]
public def IsMetricallyProjectiveLeft (𝕜 : Type u) (A : Type v) (P : Type (max u v w))
    [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup P] [NormedSpace 𝕜 P] [BanachLeftModule 𝕜 A P] : Prop :=
  ∀ ⦃X Y : Type (max u v w)⦄ [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [BanachLeftModule 𝕜 A X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [BanachLeftModule 𝕜 A Y] (ξ : BanachLeftModuleHom 𝕜 A X Y),
      ξ.toCLM.IsStrictlyCoisometric → ∀ φ : BanachLeftModuleHom 𝕜 A P Y,
        ∃ ψ : BanachLeftModuleHom 𝕜 A P X, ξ.comp ψ = φ ∧ ‖ψ‖ ≤ ‖φ‖

/-- A Banach left `A`-module `P` is **`C`-topologically projective** if `0 < C` and every left
`A`-morphism `φ : P → Y` lifts along every strictly `c`-topologically surjective left `A`-morphism
`ξ : X → Y` between Banach left `A`-modules to `ψ : P → X` with `‖ψ‖ ≤ c * C * ‖φ‖`. -/
@[expose]
public def IsTopologicallyProjectiveLeftWith (C : ℝ) (𝕜 : Type u) (A : Type v)
    (P : Type (max u v w))
    [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup P] [NormedSpace 𝕜 P] [BanachLeftModule 𝕜 A P] : Prop :=
  0 < C ∧ ∀ ⦃X Y : Type (max u v w)⦄ [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [BanachLeftModule 𝕜 A X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [BanachLeftModule 𝕜 A Y] {c : ℝ} (ξ : BanachLeftModuleHom 𝕜 A X Y),
      ξ.toCLM.IsStrictlySurjectiveWith c → ∀ φ : BanachLeftModuleHom 𝕜 A P Y,
        ∃ ψ : BanachLeftModuleHom 𝕜 A P X, ξ.comp ψ = φ ∧ ‖ψ‖ ≤ c * C * ‖φ‖

/-- A Banach left `A`-module `J` is **metrically injective** if every left `A`-morphism `φ : Y → J`
extends norm-preservingly (`‖ψ‖ ≤ ‖φ‖`) along every isometric left `A`-morphism `ξ : Y → X`
between Banach left `A`-modules. -/
@[expose]
public def IsMetricallyInjectiveLeft (𝕜 : Type u) (A : Type v) (J : Type (max u v w))
    [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup J] [NormedSpace 𝕜 J] [BanachLeftModule 𝕜 A J] : Prop :=
  ∀ ⦃X Y : Type (max u v w)⦄ [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [BanachLeftModule 𝕜 A X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [BanachLeftModule 𝕜 A Y] (ξ : BanachLeftModuleHom 𝕜 A Y X),
      Isometry ξ.toCLM → ∀ φ : BanachLeftModuleHom 𝕜 A Y J,
        ∃ ψ : BanachLeftModuleHom 𝕜 A X J, ψ.comp ξ = φ ∧ ‖ψ‖ ≤ ‖φ‖

/-- A Banach left `A`-module `J` is **`C`-topologically injective** if `0 < C` and every left
`A`-morphism `φ : Y → J` extends along every `c`-topologically injective left `A`-morphism
`ξ : Y → X` between Banach left `A`-modules to `ψ : X → J` with `‖ψ‖ ≤ c * C * ‖φ‖`. -/
def IsTopologicallyInjectiveLeftWith (C : ℝ) (𝕜 : Type u) (A : Type v) (J : Type (max u v w))
    [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup J] [NormedSpace 𝕜 J] [BanachLeftModule 𝕜 A J] : Prop :=
  0 < C ∧ ∀ ⦃X Y : Type (max u v w)⦄ [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [BanachLeftModule 𝕜 A X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [BanachLeftModule 𝕜 A Y] {c : ℝ} (ξ : BanachLeftModuleHom 𝕜 A Y X),
      ξ.toCLM.IsTopologicallyInjectiveWith c → ∀ φ : BanachLeftModuleHom 𝕜 A Y J,
        ∃ ψ : BanachLeftModuleHom 𝕜 A X J, ψ.comp ξ = φ ∧ ‖ψ‖ ≤ c * C * ‖φ‖

/-- A Banach right `A`-module `J` is **metrically injective** if every right `A`-morphism
`φ : Y → J` extends norm-preservingly (`‖ψ‖ ≤ ‖φ‖`) along every isometric right `A`-morphism
`ξ : Y → X` between Banach right `A`-modules. -/
def IsMetricallyInjectiveRight (𝕜 : Type u) (A : Type v) (J : Type (max u v w))
    [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup J] [NormedSpace 𝕜 J] [BanachRightModule 𝕜 A J] : Prop :=
  ∀ ⦃X Y : Type (max u v w)⦄ [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [BanachRightModule 𝕜 A X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [BanachRightModule 𝕜 A Y] (ξ : BanachRightModuleHom 𝕜 A Y X),
      Isometry ξ.toCLM → ∀ φ : BanachRightModuleHom 𝕜 A Y J,
        ∃ ψ : BanachRightModuleHom 𝕜 A X J, ψ.comp ξ = φ ∧ ‖ψ‖ ≤ ‖φ‖

/-- A Banach right `A`-module `J` is **`C`-topologically injective** if `0 < C` and every right
`A`-morphism `φ : Y → J` extends along every `c`-topologically injective right `A`-morphism
`ξ : Y → X` between Banach right `A`-modules to `ψ : X → J` with `‖ψ‖ ≤ c * C * ‖φ‖`. -/
def IsTopologicallyInjectiveRightWith (C : ℝ) (𝕜 : Type u) (A : Type v) (J : Type (max u v w))
    [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup J] [NormedSpace 𝕜 J] [BanachRightModule 𝕜 A J] : Prop :=
  0 < C ∧ ∀ ⦃X Y : Type (max u v w)⦄ [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [BanachRightModule 𝕜 A X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [BanachRightModule 𝕜 A Y] {c : ℝ} (ξ : BanachRightModuleHom 𝕜 A Y X),
      ξ.toCLM.IsTopologicallyInjectiveWith c → ∀ φ : BanachRightModuleHom 𝕜 A Y J,
        ∃ ψ : BanachRightModuleHom 𝕜 A X J, ψ.comp ξ = φ ∧ ‖ψ‖ ≤ c * C * ‖φ‖

/-- A Banach left `A`-module `F` is **metrically flat** if for every isometric right `A`-morphism
`ξ : X → Y` between Banach right `A`-modules, `ξ ⊗̂_A id_F` is an isometry. -/
def IsMetricallyFlatLeft (𝕜 : Type u) (A : Type v) (F : Type (max u v w))
    [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [BanachLeftModule 𝕜 A F] : Prop :=
  ∀ ⦃X Y : Type (max u v w)⦄ [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [BanachRightModule 𝕜 A X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [BanachRightModule 𝕜 A Y] (ξ : BanachRightModuleHom 𝕜 A X Y),
      Isometry ξ.toCLM → Isometry (ProjectiveModuleTensor.mapL ξ (.id 𝕜 A F))

/-- A Banach left `A`-module `F` is **`C`-topologically flat** if `0 < C` and for every
`c`-topologically injective right `A`-morphism `ξ : X → Y` between Banach right `A`-modules,
`ξ ⊗̂_A id_F` is `(c * C)`-topologically injective. -/
def IsTopologicallyFlatLeftWith (C : ℝ) (𝕜 : Type u) (A : Type v) (F : Type (max u v w))
    [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [BanachLeftModule 𝕜 A F] : Prop :=
  0 < C ∧ ∀ ⦃X Y : Type (max u v w)⦄ [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [BanachRightModule 𝕜 A X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [BanachRightModule 𝕜 A Y] {c : ℝ} (ξ : BanachRightModuleHom 𝕜 A X Y),
      ξ.toCLM.IsTopologicallyInjectiveWith c →
        (ProjectiveModuleTensor.mapL ξ (.id 𝕜 A F)).IsTopologicallyInjectiveWith (c * C)

/-! ### 4. Free/cofree characterizations, retract stability, and flatness–injectivity duality -/

@[simp]
private theorem leftHom_map_add {𝕜 A X Y : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachLeftModule 𝕜 A X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachLeftModule 𝕜 A Y]
    (φ : BanachLeftModuleHom 𝕜 A X Y) (x₁ x₂ : X) : φ (x₁ + x₂) = φ x₁ + φ x₂ :=
  φ.toCLM.map_add x₁ x₂

@[simp]
private theorem leftHom_map_smul {𝕜 A X Y : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachLeftModule 𝕜 A X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachLeftModule 𝕜 A Y]
    (φ : BanachLeftModuleHom 𝕜 A X Y) (r : 𝕜) (x : X) : φ (r • x) = r • φ x :=
  φ.toCLM.map_smul r x

@[simp]
private theorem rightHom_map_add {𝕜 A X Y : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachRightModule 𝕜 A X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachRightModule 𝕜 A Y]
    (φ : BanachRightModuleHom 𝕜 A X Y) (x₁ x₂ : X) : φ (x₁ + x₂) = φ x₁ + φ x₂ :=
  φ.toCLM.map_add x₁ x₂

@[simp]
private theorem rightHom_map_smul {𝕜 A X Y : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachRightModule 𝕜 A X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachRightModule 𝕜 A Y]
    (φ : BanachRightModuleHom 𝕜 A X Y) (r : 𝕜) (x : X) : φ (r • x) = r • φ x :=
  φ.toCLM.map_smul r x

/-- Canonical `1`-relatively admissible left `A`-epimorphism `π_P : A_+ ⊗̂π P → P`,
`u ⊗ x ↦ u · x`. -/
def freeLeftEpi (𝕜 : Type u) (A : Type v) (P : Type (max u v w))
    [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P] [BanachLeftModule 𝕜 A P] :
    BanachLeftModuleHom 𝕜 A
      (TauCeti.CompletedProjectiveTensor 𝕜 (WithLp 1 (Unitization 𝕜 A)) P) P where
  toCLM := TauCeti.CompletedProjectiveTensor.liftIsometry 𝕜 (WithLp 1 (Unitization 𝕜 A)) P P
    (actLeft 𝕜 (A := A) (X := P)).unitizationActionL
  map_actLeft' a m := by
    let A₁ := WithLp 1 (Unitization 𝕜 A)
    let L₀ : A₁ →L[𝕜] P →L[𝕜] P := (actLeft 𝕜 (A := A) (X := P)).unitizationActionL
    have hL₀_mul : ∀ (u v : A₁) (x : P), L₀ (u * v) x = L₀ u (L₀ v x) :=
      ((actLeft 𝕜 (A := A) (X := P)).unitizationActionL_mul_iff).mpr actLeft_mul
    let L := TauCeti.CompletedProjectiveTensor.liftIsometry 𝕜 A₁ P P L₀
    have h : L ∘L actLeft 𝕜 a = actLeft 𝕜 a ∘L L :=
      TauCeti.CompletedProjectiveTensor.continuousLinearMap_ext fun u x ↦ by
        rw [← TauCeti.CompletedProjectiveTensor.tmulL_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, BanachLeftModule.actLeft_completedProjectiveTensor_tmul,
          BanachLeftModule.actLeft_unitizationSelf_apply]
        simp only [L, TauCeti.CompletedProjectiveTensor.tmulL_apply,
          TauCeti.CompletedProjectiveTensor.liftIsometry_coe,
          TauCeti.ProjectiveTensor.liftIsometry_apply_tmul]
        rw [hL₀_mul]
        congr 1
        simp [L₀, A₁]
    exact congr($h m)

theorem norm_freeLeftEpi_le {𝕜 : Type u} {A : Type v} {P : Type (max u v w)}
    [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P] [BanachLeftModule 𝕜 A P] :
    ‖freeLeftEpi 𝕜 A P‖ ≤ 1 := by
  change ‖TauCeti.CompletedProjectiveTensor.liftIsometry 𝕜 _ P P _‖ ≤ 1
  rw [LinearIsometryEquiv.norm_map]
  exact (BanachLeftModule.unitization 𝕜 A P).norm_actLeft_le

theorem isRelAdmissibleEpiWith_freeLeftEpi {𝕜 : Type u} {A : Type v} {P : Type (max u v w)}
    [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P] [BanachLeftModule 𝕜 A P] :
    (freeLeftEpi 𝕜 A P).IsRelAdmissibleEpiWith 1 := by
  refine ⟨zero_lt_one, TauCeti.CompletedProjectiveTensor.tmulL (1 : WithLp 1 (Unitization 𝕜 A)),
    ?_, ?_⟩
  · ext x
    simp [freeLeftEpi]
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    simpa using
      TauCeti.CompletedProjectiveTensor.norm_coe_tmul_le
        (𝕜 := 𝕜) (1 : WithLp 1 (Unitization 𝕜 A)) x

/-- Every relatively free left Banach `A`-module `A_+ ⊗̂π E` is `1`-relatively projective. -/
theorem isRelProjectiveLeftWith_free {𝕜 : Type u} {A : Type v} {E : Type (max u v w)}
    [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsRelProjectiveLeftWith.{u, v, w} 1 𝕜 A
      (TauCeti.CompletedProjectiveTensor 𝕜 (WithLp 1 (Unitization 𝕜 A)) E) := by
  refine ⟨zero_lt_one, fun {X Y} _ _ _ _ _ _ _ _ {c} ξ ⟨hc, σ, hξσ, hσ⟩ φ ↦ ?_⟩
  let A₁ := WithLp 1 (Unitization 𝕜 A)
  let L_X : A₁ →L[𝕜] X →L[𝕜] X := (actLeft 𝕜 (A := A) (X := X)).unitizationActionL
  let L_Y : A₁ →L[𝕜] Y →L[𝕜] Y := (actLeft 𝕜 (A := A) (X := Y)).unitizationActionL
  have hLX_norm : ‖L_X‖ ≤ 1 := (BanachLeftModule.unitization 𝕜 A X).norm_actLeft_le
  have hLX_mul : ∀ (u v : A₁) (x : X), L_X (u * v) x = L_X u (L_X v x) :=
    ((actLeft 𝕜 (A := A) (X := X)).unitizationActionL_mul_iff).mpr actLeft_mul
  let t₁ : E →L[𝕜] TauCeti.CompletedProjectiveTensor 𝕜 A₁ E :=
    TauCeti.CompletedProjectiveTensor.tmulL (1 : A₁)
  have ht₁_norm : ‖t₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun e ↦ by
    simpa [t₁, A₁] using
      TauCeti.CompletedProjectiveTensor.norm_coe_tmul_le (𝕜 := 𝕜) (1 : A₁) e
  let g : E →L[𝕜] X := σ.comp (φ.toCLM.comp t₁)
  have hg_norm : ‖g‖ ≤ c * ‖φ‖ := by
    calc ‖σ.comp (φ.toCLM.comp t₁)‖
        ≤ ‖σ‖ * (‖φ.toCLM‖ * ‖t₁‖) :=
          (σ.opNorm_comp_le _).trans
            (mul_le_mul_of_nonneg_left (φ.toCLM.opNorm_comp_le t₁) (norm_nonneg σ))
      _ ≤ c * (‖φ‖ * 1) := mul_le_mul hσ
          (mul_le_mul_of_nonneg_left ht₁_norm (norm_nonneg φ)) (by positivity) hc.le
      _ = c * ‖φ‖ := by ring
  let B : A₁ →L[𝕜] E →L[𝕜] X := (ContinuousLinearMap.compL 𝕜 E X X).comp L_X |>.flip g
  let ψCLM := TauCeti.CompletedProjectiveTensor.liftIsometry 𝕜 A₁ E X B
  have hψ_act (a : A) (m : TauCeti.CompletedProjectiveTensor 𝕜 A₁ E) :
      ψCLM (actLeft 𝕜 a m) = actLeft 𝕜 a (ψCLM m) := by
    have h : ψCLM ∘L actLeft 𝕜 a = actLeft 𝕜 a ∘L ψCLM :=
      TauCeti.CompletedProjectiveTensor.continuousLinearMap_ext fun u e ↦ by
        rw [← TauCeti.CompletedProjectiveTensor.tmulL_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, BanachLeftModule.actLeft_completedProjectiveTensor_tmul,
          BanachLeftModule.actLeft_unitizationSelf_apply]
        simp only [ψCLM, B, TauCeti.CompletedProjectiveTensor.tmulL_apply,
          TauCeti.CompletedProjectiveTensor.liftIsometry_coe,
          TauCeti.ProjectiveTensor.liftIsometry_apply_tmul, ContinuousLinearMap.flip_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]
        rw [hLX_mul]
        congr 1
        simp [L_X, A₁]
    exact congr($h m)
  refine ⟨⟨ψCLM, hψ_act⟩, ?_, ?_⟩
  · apply BanachLeftModuleHom.ext
    refine TauCeti.CompletedProjectiveTensor.continuousLinearMap_ext fun u e ↦ ?_
    rw [← TauCeti.CompletedProjectiveTensor.tmulL_apply]
    have hψ_tmul : ψCLM (TauCeti.CompletedProjectiveTensor.tmulL (𝕜 := 𝕜) u e) =
        L_X u (σ (φ (t₁ e))) := by
      simp [ψCLM, B, g]
    change ξ (ψCLM (TauCeti.CompletedProjectiveTensor.tmulL (𝕜 := 𝕜) u e)) =
      φ (TauCeti.CompletedProjectiveTensor.tmulL (𝕜 := 𝕜) u e)
    rw [hψ_tmul]
    have hξ_u : ξ (L_X u (σ (φ (t₁ e)))) = L_Y u (ξ (σ (φ (t₁ e)))) := by
      simp [L_X, L_Y, A₁]
    have hξσ_apply : ξ (σ (φ (t₁ e))) = φ (t₁ e) := congr($hξσ (φ (t₁ e)))
    have hφ_u : L_Y u (φ (t₁ e)) =
        φ (TauCeti.CompletedProjectiveTensor.tmulL (𝕜 := 𝕜) u e) := by
      have hu : u = (WithLp.ofLp u).fst • (1 : A₁) +
          actLeft 𝕜 (WithLp.ofLp u).snd (1 : A₁) := by
        rw [BanachLeftModule.actLeft_unitizationSelf_apply, mul_one]
        exact ProjectiveModuleTensor.withLp_unitization_decomp u
      conv_rhs => rw [hu]
      rw [map_add, add_apply, map_smul, smul_apply,
        ← BanachLeftModule.actLeft_completedProjectiveTensor_tmul, leftHom_map_add,
        leftHom_map_smul, φ.map_actLeft]
      simp [L_Y, A₁, t₁]
    rw [hξ_u, hξσ_apply, hφ_u]
  · change ‖ψCLM‖ ≤ c * 1 * ‖φ‖
    rw [LinearIsometryEquiv.norm_map, mul_one]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc.le (norm_nonneg φ)) fun u ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e ↦ ?_
    change ‖L_X u (g e)‖ ≤ c * ‖φ‖ * ‖u‖ * ‖e‖
    calc ‖L_X u (g e)‖
        ≤ ‖u‖ * ‖g e‖ := ((L_X u).le_opNorm (g e)).trans <|
            mul_le_mul_of_nonneg_right
              (by simpa using L_X.le_of_opNorm_le hLX_norm u)
              (norm_nonneg _)
      _ ≤ ‖u‖ * (‖g‖ * ‖e‖) := mul_le_mul_of_nonneg_left (g.le_opNorm e) (norm_nonneg u)
      _ ≤ ‖u‖ * ((c * ‖φ‖) * ‖e‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hg_norm (norm_nonneg e)) (norm_nonneg u)
      _ = c * ‖φ‖ * ‖u‖ * ‖e‖ := by ring

/-- Retract stability of relative left projectivity: a `c₀`-retract (`0 < c₀`) of a `C`-relatively
projective left module is `(c₀ * C)`-relatively projective. -/
theorem IsRelProjectiveLeftWith.of_retraction {𝕜 : Type u} {A : Type v}
    {P Q : Type (max u v w)} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup P] [NormedSpace 𝕜 P] [BanachLeftModule 𝕜 A P]
    [NormedAddCommGroup Q] [NormedSpace 𝕜 Q] [BanachLeftModule 𝕜 A Q]
    {C c₀ : ℝ} (hP : IsRelProjectiveLeftWith.{u, v, w} C 𝕜 A P) (hc₀ : 0 < c₀)
    {r : BanachLeftModuleHom 𝕜 A P Q} (hr : r.IsRetractionWith c₀) :
    IsRelProjectiveLeftWith.{u, v, w} (c₀ * C) 𝕜 A Q := by
  obtain ⟨s, hrs, hnorm⟩ := hr
  refine ⟨mul_pos hc₀ hP.1, fun {X Y} _ _ _ _ _ _ _ _ {c} ξ hξ φ ↦ ?_⟩
  obtain ⟨ψ₀, hξψ₀, hψ₀_norm⟩ := hP.2 ξ hξ (φ.comp r)
  refine ⟨ψ₀.comp s, ?_, ?_⟩
  · ext q
    have h1 : ξ (ψ₀ (s q)) = φ (r (s q)) := congr($hξψ₀ (s q))
    have h2 : r (s q) = q := congr($hrs q)
    change ξ (ψ₀ (s q)) = φ q
    rw [h1, h2]
  · calc ‖ψ₀.comp s‖ ≤ ‖ψ₀‖ * ‖s‖ := ψ₀.norm_comp_le s
      _ ≤ (c * C * ‖φ.comp r‖) * ‖s‖ :=
          mul_le_mul_of_nonneg_right hψ₀_norm (norm_nonneg s)
      _ ≤ (c * C * (‖φ‖ * ‖r‖)) * ‖s‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (φ.norm_comp_le r) (mul_nonneg hξ.1.le hP.1.le))
            (norm_nonneg s)
      _ = c * C * ‖φ‖ * (‖r‖ * ‖s‖) := by ring
      _ ≤ c * C * ‖φ‖ * c₀ :=
          mul_le_mul_of_nonneg_left hnorm
            (mul_nonneg (mul_nonneg hξ.1.le hP.1.le) (norm_nonneg φ))
      _ = c * (c₀ * C) * ‖φ‖ := by ring

/-- **Free-retract characterization of relative left projectivity**: for `0 < C`, a Banach left
`A`-module `P` is `C`-relatively projective iff `π_P : A_+ ⊗̂π P → P` is a `C`-retraction of left
`A`-modules. -/
theorem isRelProjectiveLeftWith_iff_retraction_freeLeftEpi
    {𝕜 : Type u} {A : Type v} {P : Type (max u v w)}
    [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P] [BanachLeftModule 𝕜 A P]
    {C : ℝ} (hC : 0 < C) :
    IsRelProjectiveLeftWith.{u, v, w} C 𝕜 A P ↔ (freeLeftEpi 𝕜 A P).IsRetractionWith C := by
  constructor
  · intro hP
    obtain ⟨η, hη, hη_norm⟩ := hP.2 (freeLeftEpi 𝕜 A P) isRelAdmissibleEpiWith_freeLeftEpi
      (BanachLeftModuleHom.id 𝕜 A P)
    refine ⟨η, hη, ?_⟩
    calc ‖freeLeftEpi 𝕜 A P‖ * ‖η‖
        ≤ 1 * (1 * C * ‖BanachLeftModuleHom.id 𝕜 A P‖) :=
          mul_le_mul norm_freeLeftEpi_le hη_norm (norm_nonneg _) zero_le_one
      _ ≤ C * 1 := by
          have hid : ‖BanachLeftModuleHom.id 𝕜 A P‖ ≤ 1 := ContinuousLinearMap.norm_id_le
          nlinarith
      _ = C := mul_one C
  · intro hret
    simpa only [mul_one] using isRelProjectiveLeftWith_free.of_retraction hC hret

/-- Canonical `1`-relatively admissible right `A`-monomorphism `ι_J : J → (A_+ →L[𝕜] J)`,
`(ι_J y) u = y · u`. -/
def cofreeRightMono (𝕜 : Type u) (A : Type v) (J : Type (max u v w))
    [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup J] [NormedSpace 𝕜 J] [BanachRightModule 𝕜 A J] :
    BanachRightModuleHom 𝕜 A J (WithLp 1 (Unitization 𝕜 A) →L[𝕜] J) where
  toCLM := ((actRight 𝕜 (A := A) (X := J)).flip.unitizationActionL).flip
  map_actRight' y a := by
    let R₀ : A →L[𝕜] J →L[𝕜] J := (actRight 𝕜 (A := A) (X := J)).flip
    have hR_mul : ∀ (z : J) (u v : WithLp 1 (Unitization 𝕜 A)),
        R₀.unitizationActionL (u * v) z = R₀.unitizationActionL v (R₀.unitizationActionL u z) :=
      (BanachRightModule.unitization 𝕜 A J).actRight_mul
    ext u
    change R₀.unitizationActionL u (actRight 𝕜 y a) =
      R₀.unitizationActionL (WithLp.unitizationInrL 𝕜 A a * u) y
    rw [hR_mul]
    congr 1
    simp [R₀]

theorem norm_cofreeRightMono_le {𝕜 : Type u} {A : Type v} {J : Type (max u v w)}
    [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup J] [NormedSpace 𝕜 J] [BanachRightModule 𝕜 A J] :
    ‖cofreeRightMono 𝕜 A J‖ ≤ 1 :=
  (BanachRightModule.unitization 𝕜 A J).norm_actRight_le

theorem isRelAdmissibleMonoWith_cofreeRightMono {𝕜 : Type u} {A : Type v} {J : Type (max u v w)}
    [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup J] [NormedSpace 𝕜 J] [BanachRightModule 𝕜 A J] :
    (cofreeRightMono 𝕜 A J).IsRelAdmissibleMonoWith 1 := by
  refine ⟨zero_lt_one, ContinuousLinearMap.apply 𝕜 J (1 : WithLp 1 (Unitization 𝕜 A)), ?_, ?_⟩
  · ext y
    simp [cofreeRightMono]
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
    simpa using T.le_opNorm (1 : WithLp 1 (Unitization 𝕜 A))

/-- Every relatively cofree right Banach `A`-module `A_+ →L[𝕜] E` is `1`-relatively injective. -/
theorem isRelInjectiveRightWith_cofree {𝕜 : Type u} {A : Type v} {E : Type (max u v w)}
    [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsRelInjectiveRightWith.{u, v, w} 1 𝕜 A (WithLp 1 (Unitization 𝕜 A) →L[𝕜] E) := by
  refine ⟨zero_lt_one, fun {X Y} _ _ _ _ _ _ _ _ {c} ξ ⟨hc, τ, hτξ, hτ⟩ φ ↦ ?_⟩
  let A₁ := WithLp 1 (Unitization 𝕜 A)
  let R₀X : A →L[𝕜] X →L[𝕜] X := (actRight 𝕜 (A := A) (X := X)).flip
  let R_X : X →L[𝕜] A₁ →L[𝕜] X := R₀X.unitizationActionL.flip
  let R₀Y : A →L[𝕜] Y →L[𝕜] Y := (actRight 𝕜 (A := A) (X := Y)).flip
  let R_Y : Y →L[𝕜] A₁ →L[𝕜] Y := R₀Y.unitizationActionL.flip
  have hRX_norm : ‖R_X‖ ≤ 1 := (BanachRightModule.unitization 𝕜 A X).norm_actRight_le
  have hRX_mul : ∀ (x : X) (u v : A₁),
      R₀X.unitizationActionL (u * v) x = R₀X.unitizationActionL v (R₀X.unitizationActionL u x) :=
    (BanachRightModule.unitization 𝕜 A X).actRight_mul
  let ev₁ : (A₁ →L[𝕜] E) →L[𝕜] E := ContinuousLinearMap.apply 𝕜 E (1 : A₁)
  have hev₁ : ‖ev₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
    simpa [ev₁, A₁] using T.le_opNorm (1 : A₁)
  let h : X →L[𝕜] E := ev₁.comp (φ.toCLM.comp τ)
  have hh_norm : ‖h‖ ≤ c * ‖φ‖ := by
    calc ‖ev₁.comp (φ.toCLM.comp τ)‖
        ≤ ‖ev₁‖ * (‖φ.toCLM‖ * ‖τ‖) :=
          (ev₁.opNorm_comp_le _).trans
            (mul_le_mul_of_nonneg_left (φ.toCLM.opNorm_comp_le τ) (norm_nonneg ev₁))
      _ ≤ 1 * (‖φ‖ * c) := mul_le_mul hev₁
          (mul_le_mul_of_nonneg_left hτ (norm_nonneg φ)) (by positivity) zero_le_one
      _ = c * ‖φ‖ := by ring
  let ψCLM : X →L[𝕜] (A₁ →L[𝕜] E) := (ContinuousLinearMap.compL 𝕜 A₁ X E h).comp R_X
  have hψ_act (x : X) (a : A) : ψCLM (actRight 𝕜 x a) = actRight 𝕜 (ψCLM x) a := by
    ext u
    change h (R₀X.unitizationActionL u (actRight 𝕜 x a)) =
      h (R₀X.unitizationActionL (WithLp.unitizationInrL 𝕜 A a * u) x)
    rw [hRX_mul]
    congr 2
    simp [R₀X]
  refine ⟨⟨ψCLM, hψ_act⟩, ?_, ?_⟩
  · ext y u
    change φ (τ (R_X (ξ y) u)) (1 : A₁) = φ y u
    have hξ_u : R_X (ξ y) u = ξ (R_Y y u) := by
      simp [R_X, R_Y, R₀X, R₀Y, A₁]
    have hτ_apply : τ (ξ (R_Y y u)) = R_Y y u := congr($hτξ _)
    rw [hξ_u, hτ_apply]
    have hu : u = (WithLp.ofLp u).fst • (1 : A₁) +
        actLeft 𝕜 (WithLp.ofLp u).snd (1 : A₁) := by
      rw [BanachLeftModule.actLeft_unitizationSelf_apply, mul_one]
      exact ProjectiveModuleTensor.withLp_unitization_decomp u
    conv_rhs => rw [hu]
    simp [R_Y, R₀Y, A₁]
  · change ‖ψCLM‖ ≤ c * 1 * ‖φ‖
    rw [mul_one]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc.le (norm_nonneg φ)) fun x ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    change ‖h (R_X x u)‖ ≤ c * ‖φ‖ * ‖x‖ * ‖u‖
    calc ‖h (R_X x u)‖
        ≤ ‖h‖ * ‖R_X x u‖ := h.le_opNorm _
      _ ≤ (c * ‖φ‖) * (‖x‖ * ‖u‖) := mul_le_mul hh_norm
          (((R_X x).le_opNorm u).trans <| mul_le_mul_of_nonneg_right
            (by simpa using R_X.le_of_opNorm_le hRX_norm x)
            (norm_nonneg u))
          (norm_nonneg _) (mul_nonneg hc.le (norm_nonneg φ))
      _ = c * ‖φ‖ * ‖x‖ * ‖u‖ := by ring

/-- Retract stability of relative right injectivity. -/
theorem IsRelInjectiveRightWith.of_retraction {𝕜 : Type u} {A : Type v}
    {J K : Type (max u v w)} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup J] [NormedSpace 𝕜 J] [BanachRightModule 𝕜 A J]
    [NormedAddCommGroup K] [NormedSpace 𝕜 K] [BanachRightModule 𝕜 A K]
    {C c₀ : ℝ} (hJ : IsRelInjectiveRightWith.{u, v, w} C 𝕜 A J) (hc₀ : 0 < c₀)
    {r : BanachRightModuleHom 𝕜 A J K} (hr : r.IsRetractionWith c₀) :
    IsRelInjectiveRightWith.{u, v, w} (c₀ * C) 𝕜 A K := by
  obtain ⟨s, hrs, hnorm⟩ := hr
  refine ⟨mul_pos hc₀ hJ.1, fun {X Y} _ _ _ _ _ _ _ _ {c} ξ hξ φ ↦ ?_⟩
  obtain ⟨ψ₀, hψ₀ξ, hψ₀_norm⟩ := hJ.2 ξ hξ (s.comp φ)
  refine ⟨r.comp ψ₀, ?_, ?_⟩
  · ext y
    have h1 : ψ₀ (ξ y) = s (φ y) := congr($hψ₀ξ y)
    have h2 : r (s (φ y)) = φ y := congr($hrs (φ y))
    change r (ψ₀ (ξ y)) = φ y
    rw [h1, h2]
  · calc ‖r.comp ψ₀‖ ≤ ‖r‖ * ‖ψ₀‖ := r.norm_comp_le ψ₀
      _ ≤ ‖r‖ * (c * C * ‖s.comp φ‖) :=
          mul_le_mul_of_nonneg_left hψ₀_norm (norm_nonneg r)
      _ ≤ ‖r‖ * (c * C * (‖s‖ * ‖φ‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (s.norm_comp_le φ) (mul_nonneg hξ.1.le hJ.1.le))
            (norm_nonneg r)
      _ = c * C * ‖φ‖ * (‖r‖ * ‖s‖) := by ring
      _ ≤ c * C * ‖φ‖ * c₀ :=
          mul_le_mul_of_nonneg_left hnorm
            (mul_nonneg (mul_nonneg hξ.1.le hJ.1.le) (norm_nonneg φ))
      _ = c * (c₀ * C) * ‖φ‖ := by ring

/-- **Cofree-coretract characterization of relative right injectivity**: for `0 < C`, a Banach right
`A`-module `J` is `C`-relatively injective iff `ι_J : J → (A_+ →L[𝕜] J)` is a `C`-coretraction of
right `A`-modules. -/
theorem isRelInjectiveRightWith_iff_coretraction_cofreeRightMono
    {𝕜 : Type u} {A : Type v} {J : Type (max u v w)}
    [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup J] [NormedSpace 𝕜 J] [CompleteSpace J] [BanachRightModule 𝕜 A J]
    {C : ℝ} (hC : 0 < C) :
    IsRelInjectiveRightWith.{u, v, w} C 𝕜 A J ↔ (cofreeRightMono 𝕜 A J).IsCoretractionWith C := by
  constructor
  · intro hJ
    obtain ⟨η, hη, hη_norm⟩ := hJ.2 (cofreeRightMono 𝕜 A J) isRelAdmissibleMonoWith_cofreeRightMono
      (BanachRightModuleHom.id 𝕜 A J)
    refine ⟨η, hη, ?_⟩
    calc ‖cofreeRightMono 𝕜 A J‖ * ‖η‖
        ≤ 1 * (1 * C * ‖BanachRightModuleHom.id 𝕜 A J‖) :=
          mul_le_mul norm_cofreeRightMono_le hη_norm (norm_nonneg _) zero_le_one
      _ ≤ C * 1 := by
          have hid : ‖BanachRightModuleHom.id 𝕜 A J‖ ≤ 1 := ContinuousLinearMap.norm_id_le
          nlinarith
      _ = C := mul_one C
  · rintro ⟨η, hη, hnorm⟩
    have hret : η.IsRetractionWith C :=
      ⟨cofreeRightMono 𝕜 A J, hη, by linarith [mul_comm ‖η‖ ‖cofreeRightMono 𝕜 A J‖]⟩
    simpa only [mul_one] using isRelInjectiveRightWith_cofree.of_retraction hC hret

/-- Canonical `1`-relatively admissible left `A`-monomorphism `ι_J : J → (A_+ →L[𝕜] J)`,
`(ι_J y) u = u · y`. -/
def cofreeLeftMono (𝕜 : Type u) (A : Type v) (J : Type (max u v w))
    [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup J] [NormedSpace 𝕜 J] [BanachLeftModule 𝕜 A J] :
    BanachLeftModuleHom 𝕜 A J (WithLp 1 (Unitization 𝕜 A) →L[𝕜] J) where
  toCLM := (actLeft 𝕜 (A := A) (X := J)).unitizationActionL.flip
  map_actLeft' a y := by
    let A₁ := WithLp 1 (Unitization 𝕜 A)
    let L₀ : A₁ →L[𝕜] J →L[𝕜] J := (actLeft 𝕜 (A := A) (X := J)).unitizationActionL
    have hL₀_mul : ∀ (u v : A₁) (z : J), L₀ (u * v) z = L₀ u (L₀ v z) :=
      ((actLeft 𝕜 (A := A) (X := J)).unitizationActionL_mul_iff).mpr actLeft_mul
    ext u
    change L₀ u (actLeft 𝕜 a y) = L₀ (u * WithLp.unitizationInrL 𝕜 A a) y
    rw [hL₀_mul]
    congr 1
    simp [L₀, A₁]

theorem norm_cofreeLeftMono_le {𝕜 : Type u} {A : Type v} {J : Type (max u v w)}
    [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup J] [NormedSpace 𝕜 J] [BanachLeftModule 𝕜 A J] :
    ‖cofreeLeftMono 𝕜 A J‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_flip _).trans_le
    (BanachLeftModule.unitization 𝕜 A J).norm_actLeft_le

theorem isRelAdmissibleMonoWith_cofreeLeftMono {𝕜 : Type u} {A : Type v} {J : Type (max u v w)}
    [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup J] [NormedSpace 𝕜 J] [BanachLeftModule 𝕜 A J] :
    (cofreeLeftMono 𝕜 A J).IsRelAdmissibleMonoWith 1 := by
  refine ⟨zero_lt_one, ContinuousLinearMap.apply 𝕜 J (1 : WithLp 1 (Unitization 𝕜 A)), ?_, ?_⟩
  · ext y
    simp [cofreeLeftMono]
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
    simpa using T.le_opNorm (1 : WithLp 1 (Unitization 𝕜 A))

/-- Every relatively cofree left Banach `A`-module `A_+ →L[𝕜] E` is `1`-relatively injective. -/
theorem isRelInjectiveLeftWith_cofree {𝕜 : Type u} {A : Type v} {E : Type (max u v w)}
    [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsRelInjectiveLeftWith.{u, v, w} 1 𝕜 A (WithLp 1 (Unitization 𝕜 A) →L[𝕜] E) := by
  refine ⟨zero_lt_one, fun {X Y} _ _ _ _ _ _ _ _ {c} ξ ⟨hc, τ, hτξ, hτ⟩ φ ↦ ?_⟩
  let A₁ := WithLp 1 (Unitization 𝕜 A)
  let L_X : A₁ →L[𝕜] X →L[𝕜] X := (actLeft 𝕜 (A := A) (X := X)).unitizationActionL
  let L_Y : A₁ →L[𝕜] Y →L[𝕜] Y := (actLeft 𝕜 (A := A) (X := Y)).unitizationActionL
  have hLX_norm : ‖L_X‖ ≤ 1 := (BanachLeftModule.unitization 𝕜 A X).norm_actLeft_le
  have hLX_mul : ∀ (u v : A₁) (x : X), L_X (u * v) x = L_X u (L_X v x) :=
    ((actLeft 𝕜 (A := A) (X := X)).unitizationActionL_mul_iff).mpr actLeft_mul
  let ev₁ : (A₁ →L[𝕜] E) →L[𝕜] E := ContinuousLinearMap.apply 𝕜 E (1 : A₁)
  have hev₁ : ‖ev₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
    simpa [ev₁, A₁] using T.le_opNorm (1 : A₁)
  let h : X →L[𝕜] E := ev₁.comp (φ.toCLM.comp τ)
  have hh_norm : ‖h‖ ≤ c * ‖φ‖ := by
    calc ‖ev₁.comp (φ.toCLM.comp τ)‖
        ≤ ‖ev₁‖ * (‖φ.toCLM‖ * ‖τ‖) :=
          (ev₁.opNorm_comp_le _).trans
            (mul_le_mul_of_nonneg_left (φ.toCLM.opNorm_comp_le τ) (norm_nonneg ev₁))
      _ ≤ 1 * (‖φ‖ * c) := mul_le_mul hev₁
          (mul_le_mul_of_nonneg_left hτ (norm_nonneg φ)) (by positivity) zero_le_one
      _ = c * ‖φ‖ := by ring
  let ψCLM : X →L[𝕜] (A₁ →L[𝕜] E) :=
    (ContinuousLinearMap.compL 𝕜 A₁ X E h).comp L_X.flip
  have hψ_act (a : A) (x : X) : ψCLM (actLeft 𝕜 a x) = actLeft 𝕜 a (ψCLM x) := by
    ext u
    change h (L_X u (actLeft 𝕜 a x)) =
      h (L_X (u * WithLp.unitizationInrL 𝕜 A a) x)
    rw [hLX_mul]
    congr 2
    simp [L_X, A₁]
  refine ⟨⟨ψCLM, hψ_act⟩, ?_, ?_⟩
  · ext y u
    change φ (τ (L_X u (ξ y))) (1 : A₁) = φ y u
    have hξ_u : L_X u (ξ y) = ξ (L_Y u y) := by
      simp [L_X, L_Y, A₁]
    have hτ_apply : τ (ξ (L_Y u y)) = L_Y u y := congr($hτξ _)
    rw [hξ_u, hτ_apply]
    have hu : u = (WithLp.ofLp u).fst • (1 : A₁) +
        actRight 𝕜 (1 : A₁) (WithLp.ofLp u).snd := by
      rw [BanachRightModule.actRight_unitizationSelf_apply, one_mul]
      exact ProjectiveModuleTensor.withLp_unitization_decomp u
    conv_rhs => rw [hu]
    simp [L_Y, A₁]
  · change ‖ψCLM‖ ≤ c * 1 * ‖φ‖
    rw [mul_one]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc.le (norm_nonneg φ)) fun x ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    change ‖h (L_X u x)‖ ≤ c * ‖φ‖ * ‖x‖ * ‖u‖
    calc ‖h (L_X u x)‖
        ≤ ‖h‖ * ‖L_X u x‖ := h.le_opNorm _
      _ ≤ (c * ‖φ‖) * (‖u‖ * ‖x‖) := mul_le_mul hh_norm
          (((L_X u).le_opNorm x).trans <| mul_le_mul_of_nonneg_right
            (by simpa using L_X.le_of_opNorm_le hLX_norm u)
            (norm_nonneg x))
          (norm_nonneg _) (mul_nonneg hc.le (norm_nonneg φ))
      _ = c * ‖φ‖ * ‖x‖ * ‖u‖ := by ring

/-- Retract stability of relative left injectivity. -/
theorem IsRelInjectiveLeftWith.of_retraction {𝕜 : Type u} {A : Type v}
    {J K : Type (max u v w)} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup J] [NormedSpace 𝕜 J] [BanachLeftModule 𝕜 A J]
    [NormedAddCommGroup K] [NormedSpace 𝕜 K] [BanachLeftModule 𝕜 A K]
    {C c₀ : ℝ} (hJ : IsRelInjectiveLeftWith.{u, v, w} C 𝕜 A J) (hc₀ : 0 < c₀)
    {r : BanachLeftModuleHom 𝕜 A J K} (hr : r.IsRetractionWith c₀) :
    IsRelInjectiveLeftWith.{u, v, w} (c₀ * C) 𝕜 A K := by
  obtain ⟨s, hrs, hnorm⟩ := hr
  refine ⟨mul_pos hc₀ hJ.1, fun {X Y} _ _ _ _ _ _ _ _ {c} ξ hξ φ ↦ ?_⟩
  obtain ⟨ψ₀, hψ₀ξ, hψ₀_norm⟩ := hJ.2 ξ hξ (s.comp φ)
  refine ⟨r.comp ψ₀, ?_, ?_⟩
  · ext y
    have h1 : ψ₀ (ξ y) = s (φ y) := congr($hψ₀ξ y)
    have h2 : r (s (φ y)) = φ y := congr($hrs (φ y))
    change r (ψ₀ (ξ y)) = φ y
    rw [h1, h2]
  · calc ‖r.comp ψ₀‖ ≤ ‖r‖ * ‖ψ₀‖ := r.norm_comp_le ψ₀
      _ ≤ ‖r‖ * (c * C * ‖s.comp φ‖) :=
          mul_le_mul_of_nonneg_left hψ₀_norm (norm_nonneg r)
      _ ≤ ‖r‖ * (c * C * (‖s‖ * ‖φ‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (s.norm_comp_le φ) (mul_nonneg hξ.1.le hJ.1.le))
            (norm_nonneg r)
      _ = c * C * ‖φ‖ * (‖r‖ * ‖s‖) := by ring
      _ ≤ c * C * ‖φ‖ * c₀ :=
          mul_le_mul_of_nonneg_left hnorm
            (mul_nonneg (mul_nonneg hξ.1.le hJ.1.le) (norm_nonneg φ))
      _ = c * (c₀ * C) * ‖φ‖ := by ring

/-- **Cofree-coretract characterization of relative left injectivity**. -/
theorem isRelInjectiveLeftWith_iff_coretraction_cofreeLeftMono
    {𝕜 : Type u} {A : Type v} {J : Type (max u v w)}
    [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup J] [NormedSpace 𝕜 J] [CompleteSpace J] [BanachLeftModule 𝕜 A J]
    {C : ℝ} (hC : 0 < C) :
    IsRelInjectiveLeftWith.{u, v, w} C 𝕜 A J ↔ (cofreeLeftMono 𝕜 A J).IsCoretractionWith C := by
  constructor
  · intro hJ
    obtain ⟨η, hη, hη_norm⟩ := hJ.2 (cofreeLeftMono 𝕜 A J) isRelAdmissibleMonoWith_cofreeLeftMono
      (BanachLeftModuleHom.id 𝕜 A J)
    refine ⟨η, hη, ?_⟩
    calc ‖cofreeLeftMono 𝕜 A J‖ * ‖η‖
        ≤ 1 * (1 * C * ‖BanachLeftModuleHom.id 𝕜 A J‖) :=
          mul_le_mul norm_cofreeLeftMono_le hη_norm (norm_nonneg _) zero_le_one
      _ ≤ C * 1 := by
          have hid : ‖BanachLeftModuleHom.id 𝕜 A J‖ ≤ 1 := ContinuousLinearMap.norm_id_le
          nlinarith
      _ = C := mul_one C
  · rintro ⟨η, hη, hnorm⟩
    have hret : η.IsRetractionWith C :=
      ⟨cofreeLeftMono 𝕜 A J, hη, by linarith [mul_comm ‖η‖ ‖cofreeLeftMono 𝕜 A J‖]⟩
    simpa only [mul_one] using isRelInjectiveLeftWith_cofree.of_retraction hC hret

/-- Core adjoint-associativity bridge: over `ℝ` or `ℂ`, `ξ ⊗̂_A id_F` is `K`-topologically injective
(`0 < K`) iff every right `A`-morphism `φ : X → F*` extends along `ξ : X → Y` to `ψ : Y → F*` with
`‖ψ‖ ≤ K * ‖φ‖`. -/
theorem mapL_id_isTopologicallyInjectiveWith_iff
    {𝕜 : Type u} {A : Type v} {X Y F : Type (max u v w)} [RCLike 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachRightModule 𝕜 A X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachRightModule 𝕜 A Y]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [BanachLeftModule 𝕜 A F]
    (ξ : BanachRightModuleHom 𝕜 A X Y) {K : ℝ} (hK : 0 < K) :
    (ProjectiveModuleTensor.mapL ξ (.id 𝕜 A F)).IsTopologicallyInjectiveWith K ↔
      ∀ φ : BanachRightModuleHom 𝕜 A X (StrongDual 𝕜 F),
        ∃ ψ : BanachRightModuleHom 𝕜 A Y (StrongDual 𝕜 F), ψ.comp ξ = φ ∧ ‖ψ‖ ≤ K * ‖φ‖ := by
  let T := ProjectiveModuleTensor.mapL ξ (.id 𝕜 A F)
  let eX := ProjectiveModuleTensor.dualEquivRightModuleHom (𝕜 := 𝕜) (A := A) (X := X) (Y := F)
  let eY := ProjectiveModuleTensor.dualEquivRightModuleHom (𝕜 := 𝕜) (A := A) (X := Y) (Y := F)
  constructor
  · intro hT φ
    have hadj := hT.precomp_strictlySurjective
    obtain ⟨g, hg_eq, hg_norm⟩ := hadj.2 (eX.symm φ)
    refine ⟨eY g, ?_, ?_⟩
    · have h1 := congrArg eX hg_eq
      rw [eX.apply_symm_apply] at h1
      exact (ProjectiveModuleTensor.dualEquivRightModuleHom_precomp_mapL_id ξ g).symm.trans h1
    · calc ‖eY g‖ = ‖g‖ := eY.norm_map g
        _ ≤ K * ‖eX.symm φ‖ := hg_norm
        _ = K * ‖φ‖ := by rw [eX.symm.norm_map]
  · intro hext
    refine ContinuousLinearMap.isTopologicallyInjectiveWith_of_precomp_strictlySurjective ⟨hK, ?_⟩
    intro g₀
    obtain ⟨ψ, hψ_eq, hψ_norm⟩ := hext (eX g₀)
    refine ⟨eY.symm ψ, ?_, ?_⟩
    · apply eX.injective
      have h1 : eX (ContinuousLinearMap.precomp 𝕜 T (eY.symm ψ)) =
          (eY (eY.symm ψ)).comp ξ :=
        ProjectiveModuleTensor.dualEquivRightModuleHom_precomp_mapL_id ξ (eY.symm ψ)
      rw [h1, eY.apply_symm_apply, hψ_eq]
    · calc ‖eY.symm ψ‖ = ‖ψ‖ := eY.symm.norm_map ψ
        _ ≤ K * ‖eX g₀‖ := hψ_norm
        _ = K * ‖g₀‖ := by rw [eX.norm_map]

/-- **Relative flatness–injectivity duality**: over `ℝ` or `ℂ`, a Banach left `A`-module `F` is
`C`-relatively flat iff its continuous dual `StrongDual 𝕜 F` is `C`-relatively injective as a right
`A`-module. -/
theorem isRelFlatLeftWith_iff_isRelInjectiveRightWith_dual
    {𝕜 : Type u} {A : Type v} {F : Type (max u v w)} [RCLike 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [BanachLeftModule 𝕜 A F] {C : ℝ} :
    IsRelFlatLeftWith.{u, v, w} C 𝕜 A F ↔
      IsRelInjectiveRightWith.{u, v, w} C 𝕜 A (StrongDual 𝕜 F) := by
  refine and_congr_right fun hC ↦ ?_
  constructor
  · intro hF X Y _ _ _ _ _ _ _ _ c ξ hξ
    exact (mapL_id_isTopologicallyInjectiveWith_iff ξ (mul_pos hξ.1 hC)).mp (hF ξ hξ)
  · intro hDual X Y _ _ _ _ _ _ _ _ c ξ hξ
    exact (mapL_id_isTopologicallyInjectiveWith_iff ξ (mul_pos hξ.1 hC)).mpr (hDual ξ hξ)

/-- Retract stability of relative left flatness. -/
theorem IsRelFlatLeftWith.of_retraction {𝕜 : Type u} {A : Type v}
    {F G : Type (max u v w)} [RCLike 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [BanachLeftModule 𝕜 A F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [BanachLeftModule 𝕜 A G]
    {C c₀ : ℝ} (hF : IsRelFlatLeftWith.{u, v, w} C 𝕜 A F) (hc₀ : 0 < c₀)
    {r : BanachLeftModuleHom 𝕜 A F G} (hr : r.IsRetractionWith c₀) :
    IsRelFlatLeftWith.{u, v, w} (c₀ * C) 𝕜 A G := by
  rw [isRelFlatLeftWith_iff_isRelInjectiveRightWith_dual] at hF ⊢
  obtain ⟨s, hrs, hnorm⟩ := hr
  have hret_dual : s.precompDual.IsRetractionWith c₀ := by
    refine ⟨r.precompDual, ?_, ?_⟩
    · ext g y
      have hy : r (s y) = y := congr($hrs y)
      change g (r (s y)) = g y
      rw [hy]
    · calc ‖s.precompDual‖ * ‖r.precompDual‖
          ≤ ‖s‖ * ‖r‖ := mul_le_mul s.norm_precompDual_le r.norm_precompDual_le
            (norm_nonneg _) (norm_nonneg _)
        _ = ‖r‖ * ‖s‖ := mul_comm _ _
        _ ≤ c₀ := hnorm
  exact hF.of_retraction hc₀ hret_dual

/-- **Topological flatness–injectivity duality**: over `ℝ` or `ℂ`, a Banach left `A`-module `F` is
`C`-topologically flat iff its continuous dual `StrongDual 𝕜 F` is `C`-topologically injective as a
right `A`-module. -/
theorem isTopologicallyFlatLeftWith_iff_isTopologicallyInjectiveRightWith_dual
    {𝕜 : Type u} {A : Type v} {F : Type (max u v w)} [RCLike 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [BanachLeftModule 𝕜 A F] {C : ℝ} :
    IsTopologicallyFlatLeftWith.{u, v, w} C 𝕜 A F ↔
      IsTopologicallyInjectiveRightWith.{u, v, w} C 𝕜 A (StrongDual 𝕜 F) := by
  refine and_congr_right fun hC ↦ ?_
  constructor
  · intro hF X Y _ _ _ _ _ _ _ _ c ξ hξ
    exact (mapL_id_isTopologicallyInjectiveWith_iff ξ (mul_pos hξ.1 hC)).mp (hF ξ hξ)
  · intro hDual X Y _ _ _ _ _ _ _ _ c ξ hξ
    exact (mapL_id_isTopologicallyInjectiveWith_iff ξ (mul_pos hξ.1 hC)).mpr (hDual ξ hξ)

/-- **Metric flatness–injectivity duality**: over `ℝ` or `ℂ`, a Banach left `A`-module `F` is
metrically flat iff its continuous dual `StrongDual 𝕜 F` is metrically injective as a right
`A`-module. -/
theorem isMetricallyFlatLeft_iff_isMetricallyInjectiveRight_dual
    {𝕜 : Type u} {A : Type v} {F : Type (max u v w)} [RCLike 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [BanachLeftModule 𝕜 A F] :
    IsMetricallyFlatLeft.{u, v, w} 𝕜 A F ↔
      IsMetricallyInjectiveRight.{u, v, w} 𝕜 A (StrongDual 𝕜 F) := by
  constructor
  · intro hF X Y _ _ _ _ _ _ _ _ ξ hξ
    have hT := (ContinuousLinearMap.isometry_iff_isContractive_and_isTopologicallyInjectiveWith_one
      (ProjectiveModuleTensor.mapL ξ (.id 𝕜 A F))).mp (hF ξ hξ)
    simpa only [one_mul] using
      (mapL_id_isTopologicallyInjectiveWith_iff ξ zero_lt_one).mp hT.2
  · intro hDual X Y _ _ _ _ _ _ _ _ ξ hξ
    rw [ContinuousLinearMap.isometry_iff_isContractive_and_isTopologicallyInjectiveWith_one]
    have hξ_norm : ‖ξ‖ ≤ 1 := ξ.toCLM.opNorm_le_bound zero_le_one fun x ↦ by
      have hx : dist (ξ.toCLM x) (ξ.toCLM 0) = dist x 0 := hξ.dist_eq x 0
      simpa only [map_zero, dist_zero_right, one_mul] using hx.le
    refine ⟨?_, ?_⟩
    · rw [ContinuousLinearMap.isContractive_iff]
      calc ‖ProjectiveModuleTensor.mapL ξ (.id 𝕜 A F)‖
          ≤ ‖ξ‖ * ‖BanachLeftModuleHom.id 𝕜 A F‖ := ProjectiveModuleTensor.norm_mapL_le _ _
        _ ≤ 1 * 1 := mul_le_mul hξ_norm ContinuousLinearMap.norm_id_le
            (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · refine (mapL_id_isTopologicallyInjectiveWith_iff ξ zero_lt_one).mpr ?_
      simpa only [one_mul] using hDual ξ hξ

end HomologicalClasses

end BanachAlgebra
