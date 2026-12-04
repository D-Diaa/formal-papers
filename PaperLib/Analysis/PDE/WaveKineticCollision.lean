/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.IsotropicWaveKinetic.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Four-Wave Kinetic Collision Operator, Conservation Laws, and H-Theorem

Formalization under standard Lean axioms of the multidimensional four-wave kinetic collision
operator on `EuclideanSpace ℝ (Fin d)` arising in the derivation of the wave kinetic equation from
nonlinear Schrödinger dynamics:

1. **Dispersion relation and four-wave resonance manifold**: `schrodingerDispersion`,
   `waveResonanceSet`, canonical quadruple involutions `waveQuadSwap12`, `waveQuadSwap34`,
   `waveQuadSwapPairs`, and invariance of the resonance manifold.
2. **Totalization-free four-wave interaction factor**: `fourWaveFactor`, symmetries under
   `(k, k₁)` and `(k₂, k₃)` exchange, antisymmetry under `(k, k₁) ↔ (k₂, k₃)`, exact reciprocal
   identity `fourWaveFactor_eq_mul_recip` for nonzero profiles, and the bridge
   `fourWaveFactor_radial_eq_neg_wkeTestDiff` to `MeasureTheory.wkeTestDiff` (from
   `PaperLib.Analysis.PDE.IsotropicWaveKinetic.Defs`).
3. **Weak collision operator, conservation laws, and H-theorem**: `IsSymmetricResonantMeasure`,
   `fourWaveCollisionWeak`, four-fold symmetrization `fourWaveCollisionWeak_eq_symm`, exact
   conservation of mass (`fourWaveCollisionWeak_const_eq_zero`), momentum
   (`fourWaveCollisionWeak_coord_eq_zero`), and dispersion energy
   (`fourWaveCollisionWeak_dispersion_eq_zero`), and the wave kinetic H-theorem / nonnegative
   entropy production (`fourWaveCollisionWeak_inv_nonneg`).
4. **Rayleigh–Jeans equilibria and concrete examples**: `rayleighJeansProfile`, exact vanishing of
   the collision operator at Rayleigh–Jeans profiles
   (`fourWaveCollisionWeak_rayleighJeans_eq_zero`), an explicit discrete symmetric resonant measure
   `rectResonantMeasure` on `(ℝ²)⁴`, strict non-equilibrium entropy production
   (`exists_strict_waveKinetic_entropy_production`), and a collinear non-resonant quadruple
   (`not_mem_waveResonanceSet_collinear`).

## Main definitions

- `PaperLib.Analysis.PDE.WaveKineticCollision.schrodingerDispersion`: quadratic NLS dispersion
  relation `ω(k) = ‖k‖²` on `EuclideanSpace ℝ (Fin d)`.
- `PaperLib.Analysis.PDE.WaveKineticCollision.waveQuadSwap12`,
  `PaperLib.Analysis.PDE.WaveKineticCollision.waveQuadSwap34`,
  `PaperLib.Analysis.PDE.WaveKineticCollision.waveQuadSwapPairs`: generating quadruple involutions.
- `PaperLib.Analysis.PDE.WaveKineticCollision.waveResonanceSet`: four-wave momentum-energy
  resonance manifold.
- `PaperLib.Analysis.PDE.WaveKineticCollision.fourWaveFactor`: totalization-free four-wave
  interaction factor.
- `PaperLib.Analysis.PDE.WaveKineticCollision.IsSymmetricResonantMeasure`: symmetric resonant
  collision measures on `(ℝ^d)⁴`.
- `PaperLib.Analysis.PDE.WaveKineticCollision.fourWaveCollisionWeak`: weak four-wave collision
  pairing `⟨φ, C[f]⟩_μ`.
- `PaperLib.Analysis.PDE.WaveKineticCollision.rayleighJeansProfile`: Rayleigh–Jeans equilibrium
  profile `(a + ⟪b, k⟫ + c * ω(k))⁻¹`.
- `PaperLib.Analysis.PDE.WaveKineticCollision.rectResonantMeasure`: 8-point discrete symmetric
  resonant measure on `(ℝ²)⁴`.

## Main results

- `PaperLib.Analysis.PDE.WaveKineticCollision.fourWaveFactor_eq_mul_recip`,
  `PaperLib.Analysis.PDE.WaveKineticCollision.fourWaveFactor_radial_eq_neg_wkeTestDiff`:
  reciprocal factorization and reduction to `MeasureTheory.wkeTestDiff`.
- `PaperLib.Analysis.PDE.WaveKineticCollision.fourWaveCollisionWeak_eq_symm`: four-fold weak
  symmetrization identity.
- `PaperLib.Analysis.PDE.WaveKineticCollision.fourWaveCollisionWeak_eq_zero_of_invariant`,
  `PaperLib.Analysis.PDE.WaveKineticCollision.fourWaveCollisionWeak_const_eq_zero`,
  `PaperLib.Analysis.PDE.WaveKineticCollision.fourWaveCollisionWeak_coord_eq_zero`,
  `PaperLib.Analysis.PDE.WaveKineticCollision.fourWaveCollisionWeak_dispersion_eq_zero`,
  `PaperLib.Analysis.PDE.WaveKineticCollision.fourWaveCollisionWeak_affine_eq_zero`: conservation
  of mass, momentum, dispersion energy, and affine collision invariants.
- `PaperLib.Analysis.PDE.WaveKineticCollision.fourWaveCollisionWeak_inv_eq`,
  `PaperLib.Analysis.PDE.WaveKineticCollision.fourWaveCollisionWeak_inv_nonneg`: wave kinetic
  H-theorem (nonnegative entropy production).
- `PaperLib.Analysis.PDE.WaveKineticCollision.fourWaveFactor_rayleighJeans_eq_zero`,
  `PaperLib.Analysis.PDE.WaveKineticCollision.fourWaveCollisionWeak_rayleighJeans_eq_zero`:
  stationarity of Rayleigh–Jeans equilibria.
- `PaperLib.Analysis.PDE.WaveKineticCollision.rectResonantMeasure_univ`,
  `PaperLib.Analysis.PDE.WaveKineticCollision.isFiniteMeasure_rectResonantMeasure`,
  `PaperLib.Analysis.PDE.WaveKineticCollision.rectResonantMeasure_ne_zero`,
  `PaperLib.Analysis.PDE.WaveKineticCollision.isSymmetricResonantMeasure_rectResonantMeasure`,
  `PaperLib.Analysis.PDE.WaveKineticCollision.integrable_rectResonantMeasure`,
  `PaperLib.Analysis.PDE.WaveKineticCollision.integral_rectResonantMeasure`,
  `PaperLib.Analysis.PDE.WaveKineticCollision.exists_strict_waveKinetic_entropy_production`,
  `PaperLib.Analysis.PDE.WaveKineticCollision.not_mem_waveResonanceSet_self_zero_two_smul`,
  `PaperLib.Analysis.PDE.WaveKineticCollision.not_mem_waveResonanceSet_collinear`:
  non-degeneracy, finite total mass, integrability, integral reduction, strict entropy production,
  and non-resonant quadruple examples.

## References

* [V. I. Bogachev, *Measure Theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin,
  Chapters 2–3, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* Y. Deng and Z. Hani, *Full derivation of the wave kinetic equation*, Inventiones Mathematicae
  **233** (2023).
* M. Escobedo and J. J. L. Velázquez, *On the theory of weak turbulence for the nonlinear
  Schrödinger equation*, Memoirs of the American Mathematical Society **238** (2015), no. 1124.
* S. Nazarenko, *Wave Turbulence*, Lecture Notes in Physics **825**, Springer, Berlin, 2011.
* [M. E. Taylor, *Partial differential equations I. Basic theory*][taylorPDE1] (2011), Applied
  Mathematical Sciences 115, Chapters 1–3, doi:10.1007/978-1-4419-7055-8, ISBN 978-1-4419-7054-1,
  MR2744150.

## Tags

wave kinetic equation, four-wave collision operator, H-theorem, Rayleigh-Jeans, conservation laws
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.WaveKineticCollision

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

/-! ### Dispersion Relation and Four-Wave Resonance Manifold -/

section Resonance

variable {d : ℕ}

/-- Canonical quadratic nonlinear Schrödinger dispersion relation `ω(k) = ‖k‖²` on `ℝ^d`. -/
def schrodingerDispersion {d : ℕ} (k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖k‖ ^ 2

/-- Definitional unfolding of `schrodingerDispersion`. -/
theorem schrodingerDispersion_def {d : ℕ} :
    @schrodingerDispersion d = fun k ↦ ‖k‖ ^ 2 := by rfl

/-- Evaluation of `schrodingerDispersion`. -/
@[grind =]
theorem schrodingerDispersion_apply {d : ℕ} (k : EuclideanSpace ℝ (Fin d)) :
    schrodingerDispersion k = ‖k‖ ^ 2 := by rfl

/-- `schrodingerDispersion` is nonnegative. -/
theorem schrodingerDispersion_nonneg (k : EuclideanSpace ℝ (Fin d)) :
    0 ≤ schrodingerDispersion k :=
  sq_nonneg ‖k‖

/-- `schrodingerDispersion` is even. -/
@[simp]
theorem schrodingerDispersion_neg (k : EuclideanSpace ℝ (Fin d)) :
    schrodingerDispersion (-k) = schrodingerDispersion k := by
  simp [schrodingerDispersion_apply]

/-- `schrodingerDispersion` vanishes at the origin. -/
@[simp]
theorem schrodingerDispersion_zero : schrodingerDispersion (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [schrodingerDispersion_apply]

/-- Quadratic scaling of `schrodingerDispersion`. -/
theorem schrodingerDispersion_smul (c : ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    schrodingerDispersion (c • k) = c ^ 2 * schrodingerDispersion k := by
  simp only [schrodingerDispersion_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- `schrodingerDispersion` is continuous. -/
@[fun_prop]
theorem continuous_schrodingerDispersion {d : ℕ} :
    Continuous (@schrodingerDispersion d) := by
  rw [schrodingerDispersion_def]
  exact continuous_norm.pow 2

/-- `schrodingerDispersion` is Borel measurable. -/
@[fun_prop]
theorem measurable_schrodingerDispersion {d : ℕ} :
    Measurable (@schrodingerDispersion d) :=
  continuous_schrodingerDispersion.measurable

/-- Swap the first two wavevectors `(k, k₁, k₂, k₃) ↦ (k₁, k, k₂, k₃)`. -/
def waveQuadSwap12 {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (p.2.1, p.1, p.2.2.1, p.2.2.2)

/-- Swap the last two wavevectors `(k, k₁, k₂, k₃) ↦ (k, k₁, k₃, k₂)`. -/
def waveQuadSwap34 {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (p.1, p.2.1, p.2.2.2, p.2.2.1)

/-- Exchange incoming and outgoing wavevector pairs `(k, k₁, k₂, k₃) ↦ (k₂, k₃, k, k₁)`. -/
def waveQuadSwapPairs {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (p.2.2.1, p.2.2.2, p.1, p.2.1)

/-- Evaluation of `waveQuadSwap12`. -/
@[simp, grind =]
theorem waveQuadSwap12_apply (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) :
    waveQuadSwap12 (k, k₁, k₂, k₃) = (k₁, k, k₂, k₃) := by rfl

/-- Evaluation of `waveQuadSwap34`. -/
@[simp, grind =]
theorem waveQuadSwap34_apply (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) :
    waveQuadSwap34 (k, k₁, k₂, k₃) = (k, k₁, k₃, k₂) := by rfl

/-- Evaluation of `waveQuadSwapPairs`. -/
@[simp, grind =]
theorem waveQuadSwapPairs_apply (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) :
    waveQuadSwapPairs (k, k₁, k₂, k₃) = (k₂, k₃, k, k₁) := by rfl

/-- `waveQuadSwap12` is an involution. -/
theorem waveQuadSwap12_involutive {d : ℕ} : Function.Involutive (@waveQuadSwap12 d) := by
  intro p; rfl

/-- `waveQuadSwap34` is an involution. -/
theorem waveQuadSwap34_involutive {d : ℕ} : Function.Involutive (@waveQuadSwap34 d) := by
  intro p; rfl

/-- `waveQuadSwapPairs` is an involution. -/
theorem waveQuadSwapPairs_involutive {d : ℕ} : Function.Involutive (@waveQuadSwapPairs d) := by
  intro p; rfl

/-- Applying `waveQuadSwap12` twice is the identity. -/
@[simp]
theorem waveQuadSwap12_waveQuadSwap12
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    waveQuadSwap12 (waveQuadSwap12 p) = p :=
  waveQuadSwap12_involutive p

/-- Applying `waveQuadSwap34` twice is the identity. -/
@[simp]
theorem waveQuadSwap34_waveQuadSwap34
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    waveQuadSwap34 (waveQuadSwap34 p) = p :=
  waveQuadSwap34_involutive p

/-- Applying `waveQuadSwapPairs` twice is the identity. -/
@[simp]
theorem waveQuadSwapPairs_waveQuadSwapPairs
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    waveQuadSwapPairs (waveQuadSwapPairs p) = p :=
  waveQuadSwapPairs_involutive p

/-- `waveQuadSwap12` is continuous. -/
@[fun_prop]
theorem continuous_waveQuadSwap12 {d : ℕ} : Continuous (@waveQuadSwap12 d) := by
  unfold waveQuadSwap12
  fun_prop

/-- `waveQuadSwap34` is continuous. -/
@[fun_prop]
theorem continuous_waveQuadSwap34 {d : ℕ} : Continuous (@waveQuadSwap34 d) := by
  unfold waveQuadSwap34
  fun_prop

/-- `waveQuadSwapPairs` is continuous. -/
@[fun_prop]
theorem continuous_waveQuadSwapPairs {d : ℕ} : Continuous (@waveQuadSwapPairs d) := by
  unfold waveQuadSwapPairs
  fun_prop

/-- `waveQuadSwap12` is measurable. -/
@[fun_prop]
theorem measurable_waveQuadSwap12 {d : ℕ} : Measurable (@waveQuadSwap12 d) :=
  continuous_waveQuadSwap12.measurable

/-- `waveQuadSwap34` is measurable. -/
@[fun_prop]
theorem measurable_waveQuadSwap34 {d : ℕ} : Measurable (@waveQuadSwap34 d) :=
  continuous_waveQuadSwap34.measurable

/-- `waveQuadSwapPairs` is measurable. -/
@[fun_prop]
theorem measurable_waveQuadSwapPairs {d : ℕ} : Measurable (@waveQuadSwapPairs d) :=
  continuous_waveQuadSwapPairs.measurable

/-- The four-wave momentum-energy resonance manifold associated to a dispersion relation `ω`. -/
def waveResonanceSet {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  {p | p.1 + p.2.1 = p.2.2.1 + p.2.2.2 ∧ ω p.1 + ω p.2.1 = ω p.2.2.1 + ω p.2.2.2}

/-- Definitional characterization of `waveResonanceSet`. -/
theorem waveResonanceSet_def (ω : EuclideanSpace ℝ (Fin d) → ℝ) :
    waveResonanceSet ω =
      {p | p.1 + p.2.1 = p.2.2.1 + p.2.2.2 ∧ ω p.1 + ω p.2.1 = ω p.2.2.1 + ω p.2.2.2} := by rfl

/-- Membership characterization of `waveResonanceSet`. -/
@[grind =]
theorem mem_waveResonanceSet_iff {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} :
    p ∈ waveResonanceSet ω ↔
      p.1 + p.2.1 = p.2.2.1 + p.2.2.2 ∧ ω p.1 + ω p.2.1 = ω p.2.2.1 + ω p.2.2.2 := by rfl

/-- `waveResonanceSet` is invariant under `waveQuadSwap12`. -/
theorem waveQuadSwap12_mem_waveResonanceSet {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ waveResonanceSet ω) :
    waveQuadSwap12 p ∈ waveResonanceSet ω := by
  rcases p with ⟨k, k₁, k₂, k₃⟩
  rw [mem_waveResonanceSet_iff] at hp ⊢
  exact ⟨by rw [add_comm]; exact hp.1, by rw [add_comm]; exact hp.2⟩

/-- `waveResonanceSet` is invariant under `waveQuadSwap34`. -/
theorem waveQuadSwap34_mem_waveResonanceSet {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ waveResonanceSet ω) :
    waveQuadSwap34 p ∈ waveResonanceSet ω := by
  rcases p with ⟨k, k₁, k₂, k₃⟩
  rw [mem_waveResonanceSet_iff] at hp ⊢
  simp only [waveQuadSwap34_apply]
  exact ⟨by rw [add_comm k₃ k₂]; exact hp.1, by rw [add_comm (ω k₃) (ω k₂)]; exact hp.2⟩

/-- `waveResonanceSet` is invariant under `waveQuadSwapPairs`. -/
theorem waveQuadSwapPairs_mem_waveResonanceSet {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ waveResonanceSet ω) :
    waveQuadSwapPairs p ∈ waveResonanceSet ω := by
  rcases p with ⟨k, k₁, k₂, k₃⟩
  rw [mem_waveResonanceSet_iff] at hp ⊢
  simp only [waveQuadSwapPairs_apply]
  exact ⟨hp.1.symm, hp.2.symm⟩

/-- `waveQuadSwap12 p ∈ waveResonanceSet ω` if and only if `p ∈ waveResonanceSet ω`. -/
@[simp]
theorem waveQuadSwap12_mem_waveResonanceSet_iff {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} :
    waveQuadSwap12 p ∈ waveResonanceSet ω ↔ p ∈ waveResonanceSet ω :=
  ⟨fun h ↦ by simpa using waveQuadSwap12_mem_waveResonanceSet h,
    waveQuadSwap12_mem_waveResonanceSet⟩

/-- `waveQuadSwap34 p ∈ waveResonanceSet ω` if and only if `p ∈ waveResonanceSet ω`. -/
@[simp]
theorem waveQuadSwap34_mem_waveResonanceSet_iff {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} :
    waveQuadSwap34 p ∈ waveResonanceSet ω ↔ p ∈ waveResonanceSet ω :=
  ⟨fun h ↦ by simpa using waveQuadSwap34_mem_waveResonanceSet h,
    waveQuadSwap34_mem_waveResonanceSet⟩

/-- `waveQuadSwapPairs p ∈ waveResonanceSet ω` if and only if `p ∈ waveResonanceSet ω`. -/
@[simp]
theorem waveQuadSwapPairs_mem_waveResonanceSet_iff {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} :
    waveQuadSwapPairs p ∈ waveResonanceSet ω ↔ p ∈ waveResonanceSet ω :=
  ⟨fun h ↦ by simpa using waveQuadSwapPairs_mem_waveResonanceSet h,
    waveQuadSwapPairs_mem_waveResonanceSet⟩

/-- Every trivial pairing `(k, k₁, k, k₁)` lies in `waveResonanceSet ω`. -/
@[simp]
theorem trivial_mem_waveResonanceSet (ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k₁ : EuclideanSpace ℝ (Fin d)) :
    (k, k₁, k, k₁) ∈ waveResonanceSet ω := by
  exact ⟨rfl, rfl⟩

/-- `waveResonanceSet ω` is closed whenever the dispersion relation `ω` is continuous. -/
theorem isClosed_waveResonanceSet {ω : EuclideanSpace ℝ (Fin d) → ℝ} (hω : Continuous ω) :
    IsClosed (waveResonanceSet ω) := by
  rw [waveResonanceSet_def]
  exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_eq ((hω.comp continuous_fst).add (hω.comp (continuous_fst.comp continuous_snd)))
      ((hω.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).add
        (hω.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))

/-- `waveResonanceSet ω` is Borel measurable whenever `ω` is measurable. -/
@[measurability]
theorem measurableSet_waveResonanceSet {ω : EuclideanSpace ℝ (Fin d) → ℝ} (hω : Measurable ω) :
    MeasurableSet (waveResonanceSet ω) := by
  have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + p.2.1 - (p.2.2.1 + p.2.2.2)) :=
    (measurable_fst.add (measurable_fst.comp measurable_snd)).sub
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).add
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ω p.1 + ω p.2.1 - (ω p.2.2.1 + ω p.2.2.2)) :=
    ((hω.comp measurable_fst).add (hω.comp (measurable_fst.comp measurable_snd))).sub
      ((hω.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).add
        (hω.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have heq : waveResonanceSet ω = (fun p ↦ p.1 + p.2.1 - (p.2.2.1 + p.2.2.2)) ⁻¹' {0} ∩
      (fun p ↦ ω p.1 + ω p.2.1 - (ω p.2.2.1 + ω p.2.2.2)) ⁻¹' {0} := by
    ext p
    simp [mem_waveResonanceSet_iff, sub_eq_zero]
  rw [heq]
  exact (hm1 (measurableSet_singleton 0)).inter (hm2 (measurableSet_singleton 0))

end Resonance

/-! ### Polynomial Four-Wave Interaction Factor -/

section FourWaveFactor

variable {d : ℕ}

/-- Totalization-free polynomial four-wave interaction factor
`f(k₁) f(k₂) f(k₃) + f(k) f(k₂) f(k₃) - f(k) f(k₁) f(k₃) - f(k) f(k₁) f(k₂)`, equal to
`f(k) f(k₁) f(k₂) f(k₃) (f(k)⁻¹ + f(k₁)⁻¹ - f(k₂)⁻¹ - f(k₃)⁻¹)` whenever `f > 0`. -/
def fourWaveFactor {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f k₁ * f k₂ * f k₃ + f k * f k₂ * f k₃ - f k * f k₁ * f k₃ - f k * f k₁ * f k₂

/-- Definitional unfolding of `fourWaveFactor`. -/
theorem fourWaveFactor_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) :
    fourWaveFactor f k k₁ k₂ k₃ =
      f k₁ * f k₂ * f k₃ + f k * f k₂ * f k₃ - f k * f k₁ * f k₃ - f k * f k₁ * f k₂ := by rfl

/-- Evaluation of `fourWaveFactor`. -/
@[grind =]
theorem fourWaveFactor_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) :
    fourWaveFactor f k k₁ k₂ k₃ =
      f k₁ * f k₂ * f k₃ + f k * f k₂ * f k₃ - f k * f k₁ * f k₃ - f k * f k₁ * f k₂ := by rfl

/-- Symmetry of `fourWaveFactor` in the incoming wavevectors `(k, k₁)`. -/
theorem fourWaveFactor_swap12 (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) :
    fourWaveFactor f k₁ k k₂ k₃ = fourWaveFactor f k k₁ k₂ k₃ := by
  simp only [fourWaveFactor_apply]; ring

/-- Symmetry of `fourWaveFactor` in the outgoing wavevectors `(k₂, k₃)`. -/
theorem fourWaveFactor_swap34 (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) :
    fourWaveFactor f k k₁ k₃ k₂ = fourWaveFactor f k k₁ k₂ k₃ := by
  simp only [fourWaveFactor_apply]; ring

/-- Antisymmetry of `fourWaveFactor` under exchange of incoming and outgoing pairs. -/
theorem fourWaveFactor_swapPairs (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) :
    fourWaveFactor f k₂ k₃ k k₁ = -fourWaveFactor f k k₁ k₂ k₃ := by
  simp only [fourWaveFactor_apply]; ring

/-- `fourWaveFactor` vanishes on constant profiles. -/
@[simp]
theorem fourWaveFactor_const (c : ℝ) (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) :
    fourWaveFactor (fun _ ↦ c) k k₁ k₂ k₃ = 0 := by
  simp only [fourWaveFactor_apply]; ring

/-- `fourWaveFactor` vanishes on the zero profile. -/
@[simp]
theorem fourWaveFactor_zero (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) :
    fourWaveFactor (0 : EuclideanSpace ℝ (Fin d) → ℝ) k k₁ k₂ k₃ = 0 := by
  simp only [fourWaveFactor_apply, Pi.zero_apply, zero_mul, add_zero, sub_zero]

/-- `fourWaveFactor` vanishes on trivial diagonal pairings `(k, k₁, k, k₁)`. -/
@[simp]
theorem fourWaveFactor_diag (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k₁ : EuclideanSpace ℝ (Fin d)) :
    fourWaveFactor f k k₁ k k₁ = 0 := by
  simp only [fourWaveFactor_apply]; ring

/-- Negation flips the sign of `fourWaveFactor`. -/
theorem fourWaveFactor_neg (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) :
    fourWaveFactor (-f) k k₁ k₂ k₃ = -fourWaveFactor f k k₁ k₂ k₃ := by
  simp only [fourWaveFactor_apply, Pi.neg_apply]; ring

/-- Cubic homogeneity of `fourWaveFactor` under scalar multiplication of the spectrum. -/
theorem fourWaveFactor_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) :
    fourWaveFactor (c • f) k k₁ k₂ k₃ = c ^ 3 * fourWaveFactor f k k₁ k₂ k₃ := by
  simp only [fourWaveFactor_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Exact reciprocal factorization of `fourWaveFactor` for nonzero values. -/
theorem fourWaveFactor_eq_mul_recip {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)}
    (hk : f k ≠ 0) (hk₁ : f k₁ ≠ 0) (hk₂ : f k₂ ≠ 0) (hk₃ : f k₃ ≠ 0) :
    fourWaveFactor f k k₁ k₂ k₃ =
      f k * f k₁ * f k₂ * f k₃ * ((f k)⁻¹ + (f k₁)⁻¹ - (f k₂)⁻¹ - (f k₃)⁻¹) := by
  simp only [fourWaveFactor_apply]
  field_simp [hk, hk₁, hk₂, hk₃]

/-- Direct bridge to `MeasureTheory.wkeTestDiff` (from `IsotropicWaveKinetic.Defs`): for any
dispersion-dependent profile `f = g ∘ ω` evaluated on a resonant quadruple `p ∈ waveResonanceSet ω`
with nonzero values, `fourWaveFactor` equals `-f(k)f(k₁)f(k₂)f(k₃)` times the isotropic test
difference `wkeTestDiff (g⁻¹) (ω k) (ω k₁) (ω k₂)`. -/
theorem fourWaveFactor_radial_eq_neg_wkeTestDiff {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ → ℝ} {k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)}
    (hres : (k, k₁, k₂, k₃) ∈ waveResonanceSet ω)
    (h0 : g (ω k) ≠ 0) (h1 : g (ω k₁) ≠ 0) (h2 : g (ω k₂) ≠ 0) (h3 : g (ω k₃) ≠ 0) :
    fourWaveFactor (fun x ↦ g (ω x)) k k₁ k₂ k₃ =
      -(g (ω k) * g (ω k₁) * g (ω k₂) * g (ω k₃) *
        wkeTestDiff (fun r ↦ (g r)⁻¹) (ω k) (ω k₁) (ω k₂)) := by
  have hω3 : ω k₃ = ω k + ω k₁ - ω k₂ := by
    have hE := hres.2
    linarith
  rw [fourWaveFactor_eq_mul_recip h0 h1 h2 h3, wkeTestDiff_def, ← hω3]
  ring

/-- `fourWaveFactor f` is continuous on `(ℝ^d)⁴` whenever `f` is continuous. -/
@[fun_prop]
theorem continuous_fourWaveFactor {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  simp only [fourWaveFactor_apply]
  fun_prop

/-- `fourWaveFactor f` is Borel measurable on `(ℝ^d)⁴` whenever `f` is measurable. -/
@[fun_prop]
theorem measurable_fourWaveFactor {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  simp only [fourWaveFactor_apply]
  fun_prop

end FourWaveFactor

/-! ### Weak Four-Wave Collision Operator, Conservation Laws, and H-Theorem -/

section WeakOperator

variable {d : ℕ}

/-- A measure `μ` on `(ℝ^d)⁴` is a *symmetric resonant collision measure* for dispersion `ω` if it
is preserved by the three generating symmetries (`waveQuadSwap12`, `waveQuadSwap34`,
`waveQuadSwapPairs`) and is supported almost everywhere on `waveResonanceSet ω`. -/
structure IsSymmetricResonantMeasure {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : Prop where
  /-- Invariance under swapping the two incoming wavevectors `(k, k₁)`. -/
  mp_swap12 : MeasurePreserving (@waveQuadSwap12 d) μ μ
  /-- Invariance under swapping the two outgoing wavevectors `(k₂, k₃)`. -/
  mp_swap34 : MeasurePreserving (@waveQuadSwap34 d) μ μ
  /-- Invariance under time-reversal exchange `(k, k₁) ↔ (k₂, k₃)`. -/
  mp_swapPairs : MeasurePreserving (@waveQuadSwapPairs d) μ μ
  /-- Almost everywhere support on the momentum-energy resonance manifold. -/
  ae_resonant : ∀ᵐ p ∂μ, p ∈ waveResonanceSet ω

/-- The zero measure is a symmetric resonant collision measure for any dispersion relation. -/
@[simp]
theorem IsSymmetricResonantMeasure.zero (ω : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSymmetricResonantMeasure ω 0 where
  mp_swap12 := ⟨measurable_waveQuadSwap12, by simp⟩
  mp_swap34 := ⟨measurable_waveQuadSwap34, by simp⟩
  mp_swapPairs := ⟨measurable_waveQuadSwapPairs, by simp⟩
  ae_resonant := by simp

/-- Sums of symmetric resonant collision measures remain symmetric resonant. -/
theorem IsSymmetricResonantMeasure.add {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hμ : IsSymmetricResonantMeasure ω μ) (hν : IsSymmetricResonantMeasure ω ν) :
    IsSymmetricResonantMeasure ω (μ + ν) where
  mp_swap12 := hμ.mp_swap12.add_measure hν.mp_swap12
  mp_swap34 := hμ.mp_swap34.add_measure hν.mp_swap34
  mp_swapPairs := hμ.mp_swapPairs.add_measure hν.mp_swapPairs
  ae_resonant := ae_add_measure_iff.mpr ⟨hμ.ae_resonant, hν.ae_resonant⟩

/-- Nonnegative extended scalar multiples of symmetric resonant measures remain symmetric
resonant. -/
theorem IsSymmetricResonantMeasure.smul {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (c : ℝ≥0∞) (hμ : IsSymmetricResonantMeasure ω μ) :
    IsSymmetricResonantMeasure ω (c • μ) where
  mp_swap12 := hμ.mp_swap12.smul_measure c
  mp_swap34 := hμ.mp_swap34.smul_measure c
  mp_swapPairs := hμ.mp_swapPairs.smul_measure c
  ae_resonant := by
    rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero]
    exact Or.inr (ae_iff.mp hμ.ae_resonant)

/-- Weak four-wave kinetic collision pairing `⟨φ, C[f]⟩_μ` against a test function `φ`. -/
def fourWaveCollisionWeak {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (f φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ p, φ p.1 * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2 ∂μ

/-- Definitional unfolding of `fourWaveCollisionWeak`. -/
theorem fourWaveCollisionWeak_def
    (μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (f φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    fourWaveCollisionWeak μ f φ =
      ∫ p, φ p.1 * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2 ∂μ := by rfl

/-- Evaluation of `fourWaveCollisionWeak`. -/
@[grind =]
theorem fourWaveCollisionWeak_apply
    (μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (f φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    fourWaveCollisionWeak μ f φ =
      ∫ p, φ p.1 * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2 ∂μ := by rfl

/-- `fourWaveCollisionWeak` vanishes when the measure is zero. -/
@[simp]
theorem fourWaveCollisionWeak_zero_measure (f φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    fourWaveCollisionWeak (0 : Measure _) f φ = 0 := by
  simp [fourWaveCollisionWeak_apply]

/-- `fourWaveCollisionWeak` vanishes when the test function is zero. -/
@[simp]
theorem fourWaveCollisionWeak_zero_test
    (μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    fourWaveCollisionWeak μ f 0 = 0 := by
  simp [fourWaveCollisionWeak_apply]

/-- `fourWaveCollisionWeak` vanishes on the zero profile. -/
@[simp]
theorem fourWaveCollisionWeak_zero_profile
    (μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    fourWaveCollisionWeak μ 0 φ = 0 := by
  simp [fourWaveCollisionWeak_apply]

/-- `fourWaveCollisionWeak` vanishes on constant profiles. -/
@[simp]
theorem fourWaveCollisionWeak_const_profile
    (μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (c : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    fourWaveCollisionWeak μ (fun _ ↦ c) φ = 0 := by
  simp [fourWaveCollisionWeak_apply]

/-- Scalar linearity of `fourWaveCollisionWeak` in the test function. -/
theorem fourWaveCollisionWeak_smul_test
    (μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (f φ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) :
    fourWaveCollisionWeak μ f (fun k ↦ c * φ k) = c * fourWaveCollisionWeak μ f φ := by
  simp only [fourWaveCollisionWeak_apply, mul_assoc]
  exact integral_const_mul c _

/-- Negation in the test function negates `fourWaveCollisionWeak`. -/
theorem fourWaveCollisionWeak_neg_test
    (μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (f φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    fourWaveCollisionWeak μ f (-φ) = -fourWaveCollisionWeak μ f φ := by
  simp only [fourWaveCollisionWeak_apply, Pi.neg_apply, neg_mul, integral_neg]

/-- Additivity of `fourWaveCollisionWeak` in the test function. -/
theorem fourWaveCollisionWeak_add_test
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {f φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : Integrable (fun p ↦ φ₁ p.1 * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2) μ)
    (h₂ : Integrable (fun p ↦ φ₂ p.1 * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2) μ) :
    fourWaveCollisionWeak μ f (fun k ↦ φ₁ k + φ₂ k) =
      fourWaveCollisionWeak μ f φ₁ + fourWaveCollisionWeak μ f φ₂ := by
  simp only [fourWaveCollisionWeak_apply, add_mul]
  exact integral_add h₁ h₂

/-- Subtractivity of `fourWaveCollisionWeak` in the test function. -/
theorem fourWaveCollisionWeak_sub_test
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {f φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : Integrable (fun p ↦ φ₁ p.1 * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2) μ)
    (h₂ : Integrable (fun p ↦ φ₂ p.1 * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2) μ) :
    fourWaveCollisionWeak μ f (fun k ↦ φ₁ k - φ₂ k) =
      fourWaveCollisionWeak μ f φ₁ - fourWaveCollisionWeak μ f φ₂ := by
  simp only [fourWaveCollisionWeak_apply, sub_mul]
  exact integral_sub h₁ h₂

private abbrev WaveQuad (d : ℕ) :=
  EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

private def measurableEquivOfInvolutive {α : Type*} [MeasurableSpace α]
    (e : α → α) (he_inv : Function.Involutive e) (he_meas : Measurable e) : α ≃ᵐ α where
  toFun := e
  invFun := e
  left_inv := he_inv
  right_inv := he_inv
  measurable_toFun := he_meas
  measurable_invFun := he_meas

private lemma integral_eq_of_measurePreserving {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (e : α → α) (he_inv : Function.Involutive e) (he_meas : Measurable e)
    (hmp : MeasurePreserving e μ μ) {g h : α → ℝ} (hgh : ∀ p, g (e p) = h p) :
    ∫ p, g p ∂μ = ∫ p, h p ∂μ := by
  let me := measurableEquivOfInvolutive e he_inv he_meas
  have hmp' : MeasurePreserving me μ μ := hmp
  rw [← hmp'.integral_comp' g]
  exact integral_congr_ae (.of_forall hgh)

private lemma integrable_of_measurePreserving {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (e : α → α) (he_inv : Function.Involutive e) (he_meas : Measurable e)
    (hmp : MeasurePreserving e μ μ) {g h : α → ℝ} (hgh : ∀ p, g (e p) = h p)
    (hg : Integrable g μ) : Integrable h μ := by
  let me := measurableEquivOfInvolutive e he_inv he_meas
  have hmp' : MeasurePreserving me μ μ := hmp
  exact ((hmp'.integrable_comp_emb me.measurableEmbedding).mpr hg).congr (.of_forall hgh)

private lemma fourWaveCollisionWeak_eq_slot2 {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (WaveQuad d)} (hμ : IsSymmetricResonantMeasure ω μ)
    (f φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    fourWaveCollisionWeak μ f φ =
      ∫ p, φ p.2.1 * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2 ∂μ := by
  rw [fourWaveCollisionWeak_apply]
  exact integral_eq_of_measurePreserving (@waveQuadSwap12 d) waveQuadSwap12_involutive
    measurable_waveQuadSwap12 hμ.mp_swap12 fun ⟨k, k₁, k₂, k₃⟩ ↦ by
      simp only [waveQuadSwap12_apply, fourWaveFactor_swap12]

private lemma fourWaveCollisionWeak_eq_neg_slot3 {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (WaveQuad d)} (hμ : IsSymmetricResonantMeasure ω μ)
    (f φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    fourWaveCollisionWeak μ f φ =
      ∫ p, -(φ p.2.2.1 * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2) ∂μ := by
  rw [fourWaveCollisionWeak_apply]
  exact integral_eq_of_measurePreserving (@waveQuadSwapPairs d) waveQuadSwapPairs_involutive
    measurable_waveQuadSwapPairs hμ.mp_swapPairs fun ⟨k, k₁, k₂, k₃⟩ ↦ by
      rw [waveQuadSwapPairs_apply, fourWaveFactor_swapPairs, mul_neg]

private lemma fourWaveCollisionWeak_eq_neg_slot4 {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (WaveQuad d)} (hμ : IsSymmetricResonantMeasure ω μ)
    (f φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    fourWaveCollisionWeak μ f φ =
      ∫ p, -(φ p.2.2.2 * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2) ∂μ := by
  rw [fourWaveCollisionWeak_eq_neg_slot3 hμ]
  exact integral_eq_of_measurePreserving (@waveQuadSwap34 d) waveQuadSwap34_involutive
    measurable_waveQuadSwap34 hμ.mp_swap34 fun ⟨k, k₁, k₂, k₃⟩ ↦ by
      simp only [waveQuadSwap34_apply, fourWaveFactor_swap34]

private lemma integrable_slot2_of_slot1 {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (WaveQuad d)} (hμ : IsSymmetricResonantMeasure ω μ)
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : Integrable (fun p ↦ φ p.1 * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2) μ) :
    Integrable (fun p ↦ φ p.2.1 * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2) μ :=
  integrable_of_measurePreserving (@waveQuadSwap12 d) waveQuadSwap12_involutive
    measurable_waveQuadSwap12 hμ.mp_swap12 (fun ⟨k, k₁, k₂, k₃⟩ ↦ by
      simp only [waveQuadSwap12_apply, fourWaveFactor_swap12]) hint

private lemma integrable_neg_slot3_of_slot1 {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (WaveQuad d)} (hμ : IsSymmetricResonantMeasure ω μ)
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : Integrable (fun p ↦ φ p.1 * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2) μ) :
    Integrable (fun p ↦ -(φ p.2.2.1 * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2)) μ :=
  integrable_of_measurePreserving (@waveQuadSwapPairs d) waveQuadSwapPairs_involutive
    measurable_waveQuadSwapPairs hμ.mp_swapPairs (fun ⟨k, k₁, k₂, k₃⟩ ↦ by
      rw [waveQuadSwapPairs_apply, fourWaveFactor_swapPairs, mul_neg]) hint

private lemma integrable_neg_slot4_of_slot1 {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (WaveQuad d)} (hμ : IsSymmetricResonantMeasure ω μ)
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : Integrable (fun p ↦ φ p.1 * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2) μ) :
    Integrable (fun p ↦ -(φ p.2.2.2 * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2)) μ :=
  integrable_of_measurePreserving (@waveQuadSwap34 d) waveQuadSwap34_involutive
    measurable_waveQuadSwap34 hμ.mp_swap34 (fun ⟨k, k₁, k₂, k₃⟩ ↦ by
      simp only [waveQuadSwap34_apply, fourWaveFactor_swap34])
    (integrable_neg_slot3_of_slot1 hμ hint)

/-- **Four-wave weak symmetrization identity**: for any symmetric resonant collision measure `μ`,
the weak pairing `⟨φ, C[f]⟩_μ` equals one-quarter of the fully symmetrized integral against
`φ(k) + φ(k₁) - φ(k₂) - φ(k₃)`. -/
theorem fourWaveCollisionWeak_eq_symm
    {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hμ : IsSymmetricResonantMeasure ω μ) {f φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : Integrable (fun p ↦ φ p.1 * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2) μ) :
    fourWaveCollisionWeak μ f φ =
      (1 / 4 : ℝ) * ∫ p, (φ p.1 + φ p.2.1 - φ p.2.2.1 - φ p.2.2.2) *
        fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2 ∂μ := by
  -- Step 1: Express `fourWaveCollisionWeak` in each of the four permuted slots.
  let g₁ := fun p : WaveQuad d ↦ φ p.1 * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2
  let g₂ := fun p : WaveQuad d ↦ φ p.2.1 * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2
  let g₃ := fun p : WaveQuad d ↦ -(φ p.2.2.1 * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2)
  let g₄ := fun p : WaveQuad d ↦ -(φ p.2.2.2 * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2)
  have h1 : fourWaveCollisionWeak μ f φ = ∫ p, g₁ p ∂μ := rfl
  have h2 : fourWaveCollisionWeak μ f φ = ∫ p, g₂ p ∂μ := fourWaveCollisionWeak_eq_slot2 hμ f φ
  have h3 : fourWaveCollisionWeak μ f φ = ∫ p, g₃ p ∂μ := fourWaveCollisionWeak_eq_neg_slot3 hμ f φ
  have h4 : fourWaveCollisionWeak μ f φ = ∫ p, g₄ p ∂μ := fourWaveCollisionWeak_eq_neg_slot4 hμ f φ
  -- Step 2: Establish integrability of each permuted integrand and their partial sums.
  have hi1 : Integrable g₁ μ := hint
  have hi2 : Integrable g₂ μ := integrable_slot2_of_slot1 hμ hint
  have hi3 : Integrable g₃ μ := integrable_neg_slot3_of_slot1 hμ hint
  have hi4 : Integrable g₄ μ := integrable_neg_slot4_of_slot1 hμ hint
  have hi12 : Integrable (fun p ↦ g₁ p + g₂ p) μ := hi1.add hi2
  have hi123 : Integrable (fun p ↦ g₁ p + g₂ p + g₃ p) μ := hi12.add hi3
  -- Step 3: Average the four equal integrals and factor out `(φ(k) + φ(k₁) - φ(k₂) - φ(k₃))`.
  have hsum :
      4 * fourWaveCollisionWeak μ f φ =
        ∫ p, (φ p.1 + φ p.2.1 - φ p.2.2.1 - φ p.2.2.2) *
          fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2 ∂μ := by
    calc
      4 * fourWaveCollisionWeak μ f φ
          = ((∫ p, g₁ p ∂μ) + (∫ p, g₂ p ∂μ)) + (∫ p, g₃ p ∂μ) + (∫ p, g₄ p ∂μ) := by
          rw [← h1, ← h2, ← h3, ← h4]; ring
      _ = ∫ p, (((g₁ p + g₂ p) + g₃ p) + g₄ p) ∂μ := by
          rw [← integral_add hi1 hi2, ← integral_add hi12 hi3, ← integral_add hi123 hi4]
      _ = ∫ p, (φ p.1 + φ p.2.1 - φ p.2.2.1 - φ p.2.2.2) *
            fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2 ∂μ := by
          refine integral_congr_ae (.of_forall fun p ↦ ?_)
          dsimp only [g₁, g₂, g₃, g₄]; ring
  linarith

/-- **Collision-invariant conservation law**: any test function `φ` satisfying
`φ(k) + φ(k₁) = φ(k₂) + φ(k₃)` on `waveResonanceSet ω` has vanishing weak collision pairing. -/
theorem fourWaveCollisionWeak_eq_zero_of_invariant
    {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hμ : IsSymmetricResonantMeasure ω μ) {f φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : Integrable (fun p ↦ φ p.1 * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2) μ)
    (hinv : ∀ p ∈ waveResonanceSet ω, φ p.1 + φ p.2.1 = φ p.2.2.1 + φ p.2.2.2) :
    fourWaveCollisionWeak μ f φ = 0 := by
  rw [fourWaveCollisionWeak_eq_symm hμ hint]
  have hzero :
      (fun p ↦ (φ p.1 + φ p.2.1 - φ p.2.2.1 - φ p.2.2.2) *
        fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hμ.ae_resonant] with p hp
    have h := hinv p hp
    have hdiff : φ p.1 + φ p.2.1 - φ p.2.2.1 - φ p.2.2.2 = 0 := by linarith
    rw [hdiff, zero_mul]
  rw [integral_congr_ae hzero, integral_zero, mul_zero]

/-- **Conservation of wave action (mass)** for the four-wave kinetic operator. -/
theorem fourWaveCollisionWeak_const_eq_zero
    {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hμ : IsSymmetricResonantMeasure ω μ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (c : ℝ)
    (hint : Integrable (fun p ↦ c * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2) μ) :
    fourWaveCollisionWeak μ f (fun _ ↦ c) = 0 :=
  fourWaveCollisionWeak_eq_zero_of_invariant hμ hint fun _ _ ↦ rfl

/-- **Conservation of momentum** for the four-wave kinetic operator. -/
theorem fourWaveCollisionWeak_coord_eq_zero
    {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hμ : IsSymmetricResonantMeasure ω μ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (j : Fin d)
    (hint : Integrable (fun p ↦ p.1 j * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2) μ) :
    fourWaveCollisionWeak μ f (fun k ↦ k j) = 0 :=
  fourWaveCollisionWeak_eq_zero_of_invariant hμ hint fun p hp ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) hp.1
    simpa using h

/-- **Conservation of dispersion energy** for the four-wave kinetic operator. -/
theorem fourWaveCollisionWeak_dispersion_eq_zero
    {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hμ : IsSymmetricResonantMeasure ω μ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : Integrable (fun p ↦ ω p.1 * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2) μ) :
    fourWaveCollisionWeak μ f ω = 0 :=
  fourWaveCollisionWeak_eq_zero_of_invariant hμ hint fun _ hp ↦ hp.2

/-- **Conservation of all affine collision invariants** `a + ⟪b, k⟫ + c * ω(k)`. -/
theorem fourWaveCollisionWeak_affine_eq_zero
    {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hμ : IsSymmetricResonantMeasure ω μ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (a c : ℝ) (b : EuclideanSpace ℝ (Fin d))
    (hint : Integrable
      (fun p ↦ (a + ⟪b, p.1⟫_ℝ + c * ω p.1) *
        fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2) μ) :
    fourWaveCollisionWeak μ f (fun k ↦ a + ⟪b, k⟫_ℝ + c * ω k) = 0 :=
  fourWaveCollisionWeak_eq_zero_of_invariant hμ hint fun p hp ↦ by
    have hmom : ⟪b, p.1⟫_ℝ + ⟪b, p.2.1⟫_ℝ = ⟪b, p.2.2.1⟫_ℝ + ⟪b, p.2.2.2⟫_ℝ := by
      rw [← inner_add_right, ← inner_add_right, hp.1]
    have hc : c * (ω p.1 + ω p.2.1) = c * (ω p.2.2.1 + ω p.2.2.2) := congrArg (c * ·) hp.2
    linarith

/-- **Exact wave kinetic entropy-production identity**: for strictly positive `f`,
`⟨f⁻¹, C[f]⟩_μ = (1/4) ∫ f(k) f(k₁) f(k₂) f(k₃) (f(k)⁻¹ + f(k₁)⁻¹ - f(k₂)⁻¹ - f(k₃)⁻¹)² dμ`. -/
theorem fourWaveCollisionWeak_inv_eq
    {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hμ : IsSymmetricResonantMeasure ω μ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_pos : ∀ k, 0 < f k)
    (hint : Integrable (fun p ↦ (f p.1)⁻¹ * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2) μ) :
    fourWaveCollisionWeak μ f (fun k ↦ (f k)⁻¹) =
      (1 / 4 : ℝ) * ∫ p, f p.1 * f p.2.1 * f p.2.2.1 * f p.2.2.2 *
        ((f p.1)⁻¹ + (f p.2.1)⁻¹ - (f p.2.2.1)⁻¹ - (f p.2.2.2)⁻¹) ^ 2 ∂μ := by
  rw [fourWaveCollisionWeak_eq_symm hμ hint]
  congr 1
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [fourWaveFactor_eq_mul_recip (hf_pos p.1).ne' (hf_pos p.2.1).ne'
    (hf_pos p.2.2.1).ne' (hf_pos p.2.2.2).ne']
  ring

/-- **Wave kinetic H-theorem (nonnegative entropy production)**: for every strictly positive
distribution `f` and symmetric resonant collision measure `μ`,
`0 ≤ ⟨f⁻¹, C[f]⟩_μ`. -/
theorem fourWaveCollisionWeak_inv_nonneg
    {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hμ : IsSymmetricResonantMeasure ω μ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_pos : ∀ k, 0 < f k)
    (hint : Integrable (fun p ↦ (f p.1)⁻¹ * fourWaveFactor f p.1 p.2.1 p.2.2.1 p.2.2.2) μ) :
    0 ≤ fourWaveCollisionWeak μ f (fun k ↦ (f k)⁻¹) := by
  rw [fourWaveCollisionWeak_inv_eq hμ hf_pos hint]
  refine mul_nonneg (by norm_num) (integral_nonneg fun p ↦ ?_)
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (hf_pos p.1).le (hf_pos p.2.1).le)
      (hf_pos p.2.2.1).le) (hf_pos p.2.2.2).le)
    (sq_nonneg _)

end WeakOperator

/-! ### Rayleigh–Jeans Stationary Equilibria -/

section RayleighJeans

variable {d : ℕ}

/-- Rayleigh–Jeans stationary profile `f(k) = (a + ⟪b, k⟫ + c * ω(k))⁻¹`. -/
def rayleighJeansProfile {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℝ) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) (k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (a + ⟪b, k⟫_ℝ + c * ω k)⁻¹

/-- Definitional unfolding of `rayleighJeansProfile`. -/
theorem rayleighJeansProfile_def (ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℝ) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    rayleighJeansProfile ω a b c k = (a + ⟪b, k⟫_ℝ + c * ω k)⁻¹ := by rfl

/-- Evaluation of `rayleighJeansProfile`. -/
@[grind =]
theorem rayleighJeansProfile_apply (ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℝ) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    rayleighJeansProfile ω a b c k = (a + ⟪b, k⟫_ℝ + c * ω k)⁻¹ := by rfl

/-- Strict positivity of `rayleighJeansProfile` where the affine dispersion denominator is
strictly positive. -/
theorem rayleighJeansProfile_pos {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {a c : ℝ} {b : EuclideanSpace ℝ (Fin d)} {k : EuclideanSpace ℝ (Fin d)}
    (hpos : 0 < a + ⟪b, k⟫_ℝ + c * ω k) :
    0 < rayleighJeansProfile ω a b c k :=
  inv_pos.mpr hpos

/-- Continuity of `rayleighJeansProfile` when `ω` is continuous and denominators never vanish. -/
@[fun_prop]
theorem continuous_rayleighJeansProfile {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    (hω : Continuous ω) {a c : ℝ} {b : EuclideanSpace ℝ (Fin d)}
    (hden : ∀ k, a + ⟪b, k⟫_ℝ + c * ω k ≠ 0) :
    Continuous (rayleighJeansProfile ω a b c) := by
  rw [show rayleighJeansProfile ω a b c = fun k ↦ (a + ⟪b, k⟫_ℝ + c * ω k)⁻¹ from rfl]
  refine Continuous.inv₀ ?_ hden
  fun_prop

/-- Borel measurability of `rayleighJeansProfile` whenever `ω` is measurable. -/
@[fun_prop]
theorem measurable_rayleighJeansProfile {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    (hω : Measurable ω) (a : ℝ) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    Measurable (rayleighJeansProfile ω a b c) := by
  rw [show rayleighJeansProfile ω a b c = fun k ↦ (a + ⟪b, k⟫_ℝ + c * ω k)⁻¹ from rfl]
  exact ((measurable_const.add (continuous_const.inner continuous_id).measurable).add
    (measurable_const.mul hω)).inv

/-- On any resonant quadruple where the Rayleigh–Jeans denominators are nonzero,
`fourWaveFactor` vanishes identically. -/
theorem fourWaveFactor_rayleighJeans_eq_zero {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {a c : ℝ} {b : EuclideanSpace ℝ (Fin d)} {k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)}
    (hres : (k, k₁, k₂, k₃) ∈ waveResonanceSet ω)
    (h0 : a + ⟪b, k⟫_ℝ + c * ω k ≠ 0) (h1 : a + ⟪b, k₁⟫_ℝ + c * ω k₁ ≠ 0)
    (h2 : a + ⟪b, k₂⟫_ℝ + c * ω k₂ ≠ 0) (h3 : a + ⟪b, k₃⟫_ℝ + c * ω k₃ ≠ 0) :
    fourWaveFactor (rayleighJeansProfile ω a b c) k k₁ k₂ k₃ = 0 := by
  rw [fourWaveFactor_eq_mul_recip (inv_ne_zero h0) (inv_ne_zero h1)
    (inv_ne_zero h2) (inv_ne_zero h3)]
  simp only [rayleighJeansProfile_apply, inv_inv]
  have hmom : ⟪b, k⟫_ℝ + ⟪b, k₁⟫_ℝ = ⟪b, k₂⟫_ℝ + ⟪b, k₃⟫_ℝ := by
    rw [← inner_add_right, ← inner_add_right, hres.1]
  have hc : c * (ω k + ω k₁) = c * (ω k₂ + ω k₃) := congrArg (c * ·) hres.2
  have hdiff : (a + ⟪b, k⟫_ℝ + c * ω k) + (a + ⟪b, k₁⟫_ℝ + c * ω k₁) -
      (a + ⟪b, k₂⟫_ℝ + c * ω k₂) - (a + ⟪b, k₃⟫_ℝ + c * ω k₃) = 0 := by
    linarith
  rw [hdiff, mul_zero]

/-- **Rayleigh–Jeans stationarity**: every strictly positive (or nonzero-denominator)
Rayleigh–Jeans profile is a weak stationary equilibrium of the four-wave kinetic operator. -/
theorem fourWaveCollisionWeak_rayleighJeans_eq_zero
    {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hμ : IsSymmetricResonantMeasure ω μ) {a c : ℝ} {b : EuclideanSpace ℝ (Fin d)}
    (hden : ∀ k, a + ⟪b, k⟫_ℝ + c * ω k ≠ 0) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    fourWaveCollisionWeak μ (rayleighJeansProfile ω a b c) φ = 0 := by
  rw [fourWaveCollisionWeak_apply]
  have hzero :
      (fun p ↦ φ p.1 * fourWaveFactor (rayleighJeansProfile ω a b c)
        p.1 p.2.1 p.2.2.1 p.2.2.2) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hμ.ae_resonant] with p hp
    rw [fourWaveFactor_rayleighJeans_eq_zero hp (hden p.1) (hden p.2.1)
      (hden p.2.2.1) (hden p.2.2.2), mul_zero]
  rw [integral_congr_ae hzero, integral_zero]

end RayleighJeans

/-! ### Non-Degenerate Positive and Negative Examples -/

section Examples

private def rectE1 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

private def rectE2 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 1]

private lemma norm_sq_rectE1 : ‖rectE1‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [rectE1, Fin.sum_univ_two]

private lemma norm_sq_rectE2 : ‖rectE2‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [rectE2, Fin.sum_univ_two]

/-- Explicit 8-point discrete symmetric resonant measure on `(ℝ²)⁴` supported on the orthogonal
resonant rectangle `{(±e₁, ∓e₁, ±e₂, ∓e₂)}` for `schrodingerDispersion`. -/
def rectResonantMeasure :
    Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  Measure.dirac (rectE1, -rectE1, rectE2, -rectE2) +
  Measure.dirac (-rectE1, rectE1, rectE2, -rectE2) +
  Measure.dirac (rectE1, -rectE1, -rectE2, rectE2) +
  Measure.dirac (-rectE1, rectE1, -rectE2, rectE2) +
  Measure.dirac (rectE2, -rectE2, rectE1, -rectE1) +
  Measure.dirac (-rectE2, rectE2, rectE1, -rectE1) +
  Measure.dirac (rectE2, -rectE2, -rectE1, rectE1) +
  Measure.dirac (-rectE2, rectE2, -rectE1, rectE1)

private lemma rect_mem_resonance_base :
    (rectE1, -rectE1, rectE2, -rectE2) ∈ waveResonanceSet schrodingerDispersion := by
  rw [mem_waveResonanceSet_iff]
  refine ⟨by simp, ?_⟩
  simp [schrodingerDispersion_apply, norm_sq_rectE1, norm_sq_rectE2]

private lemma map_dirac_sum_swap12 :
    Measure.map (@waveQuadSwap12 2) rectResonantMeasure = rectResonantMeasure := by
  have hm : Measurable (@waveQuadSwap12 2) := measurable_waveQuadSwap12
  simp only [rectResonantMeasure, Measure.map_add _ _ hm, Measure.map_dirac, waveQuadSwap12_apply]
  abel

private lemma map_dirac_sum_swap34 :
    Measure.map (@waveQuadSwap34 2) rectResonantMeasure = rectResonantMeasure := by
  have hm : Measurable (@waveQuadSwap34 2) := measurable_waveQuadSwap34
  simp only [rectResonantMeasure, Measure.map_add _ _ hm, Measure.map_dirac, waveQuadSwap34_apply]
  abel

private lemma map_dirac_sum_swapPairs :
    Measure.map (@waveQuadSwapPairs 2) rectResonantMeasure = rectResonantMeasure := by
  have hm : Measurable (@waveQuadSwapPairs 2) := measurable_waveQuadSwapPairs
  simp only [rectResonantMeasure, Measure.map_add _ _ hm, Measure.map_dirac,
    waveQuadSwapPairs_apply]
  abel

/-- Positive example: `rectResonantMeasure` is a symmetric resonant collision measure for the
quadratic Schrödinger dispersion on `ℝ²`. -/
theorem isSymmetricResonantMeasure_rectResonantMeasure :
    IsSymmetricResonantMeasure schrodingerDispersion rectResonantMeasure := by
  refine ⟨⟨measurable_waveQuadSwap12, map_dirac_sum_swap12⟩,
    ⟨measurable_waveQuadSwap34, map_dirac_sum_swap34⟩,
    ⟨measurable_waveQuadSwapPairs, map_dirac_sum_swapPairs⟩, ?_⟩
  have h1 := rect_mem_resonance_base
  have h2 := waveQuadSwap12_mem_waveResonanceSet h1
  have h3 := waveQuadSwap34_mem_waveResonanceSet h1
  have h4 := waveQuadSwap12_mem_waveResonanceSet h3
  have h5 := waveQuadSwapPairs_mem_waveResonanceSet h1
  have h6 := waveQuadSwap12_mem_waveResonanceSet h5
  have h7 := waveQuadSwap34_mem_waveResonanceSet h5
  have h8 := waveQuadSwap12_mem_waveResonanceSet h7
  have hdirac : ∀ {a : WaveQuad 2}, a ∈ waveResonanceSet schrodingerDispersion →
      ∀ᵐ p ∂Measure.dirac a, p ∈ waveResonanceSet schrodingerDispersion :=
    fun {a} ha ↦ by rw [ae_iff, Measure.dirac_apply, Set.indicator_of_notMem (not_not.mpr ha)]
  simp only [rectResonantMeasure, ae_add_measure_iff]
  exact ⟨⟨⟨⟨⟨⟨⟨hdirac h1, hdirac h2⟩, hdirac h3⟩, hdirac h4⟩, hdirac h5⟩, hdirac h6⟩,
    hdirac h7⟩, hdirac h8⟩

/-- Total mass of `rectResonantMeasure`: `rectResonantMeasure Set.univ = 8`. -/
@[simp]
theorem rectResonantMeasure_univ : rectResonantMeasure Set.univ = 8 := by
  simp only [rectResonantMeasure, add_apply, Measure.dirac_apply_of_mem (mem_univ _)]
  norm_num

/-- `rectResonantMeasure` is a finite measure on `(ℝ²)⁴`. -/
theorem isFiniteMeasure_rectResonantMeasure : IsFiniteMeasure rectResonantMeasure :=
  ⟨by rw [rectResonantMeasure_univ]; exact ENNReal.natCast_lt_top 8⟩

/-- `rectResonantMeasure` is a nonzero measure. -/
theorem rectResonantMeasure_ne_zero : rectResonantMeasure ≠ 0 := by
  intro h
  have h8 : (8 : ℝ≥0∞) = 0 := by
    calc
      (8 : ℝ≥0∞) = rectResonantMeasure Set.univ := rectResonantMeasure_univ.symm
      _ = 0 := by simp [h]
  norm_num at h8

/-- Every real-valued function on `(ℝ²)⁴` is integrable against `rectResonantMeasure`. -/
theorem integrable_rectResonantMeasure
    (g : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ) :
    Integrable g rectResonantMeasure := by
  simp only [rectResonantMeasure, integrable_add_measure]
  exact ⟨⟨⟨⟨⟨⟨⟨integrable_dirac (by simp), integrable_dirac (by simp)⟩,
    integrable_dirac (by simp)⟩, integrable_dirac (by simp)⟩,
    integrable_dirac (by simp)⟩, integrable_dirac (by simp)⟩,
    integrable_dirac (by simp)⟩, integrable_dirac (by simp)⟩

/-- Exact 8-point sum formula for Bochner integrals against `rectResonantMeasure`. -/
theorem integral_rectResonantMeasure
    (g : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ p, g p ∂rectResonantMeasure =
      g ((WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)),
        -(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)),
        (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)),
        -(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))) +
      g (-(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)),
        (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)),
        (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)),
        -(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))) +
      g ((WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)),
        -(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)),
        -(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)),
        (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))) +
      g (-(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)),
        (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)),
        -(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)),
        (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))) +
      g ((WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)),
        -(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)),
        (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)),
        -(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))) +
      g (-(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)),
        (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)),
        (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)),
        -(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))) +
      g ((WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)),
        -(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)),
        -(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)),
        (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))) +
      g (-(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)),
        (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)),
        -(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)),
        (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))) := by
  have hd : ∀ x, Integrable g (Measure.dirac x) := fun _ ↦ integrable_dirac (by simp)
  have ha : ∀ {μ ν : Measure _}, Integrable g μ → Integrable g ν →
      ∫ p, g p ∂(μ + ν) = (∫ p, g p ∂μ) + (∫ p, g p ∂ν) :=
    fun hμ hν ↦ integral_add_measure hμ hν
  change ∫ p, g p ∂rectResonantMeasure =
      g (rectE1, -rectE1, rectE2, -rectE2) +
      g (-rectE1, rectE1, rectE2, -rectE2) +
      g (rectE1, -rectE1, -rectE2, rectE2) +
      g (-rectE1, rectE1, -rectE2, rectE2) +
      g (rectE2, -rectE2, rectE1, -rectE1) +
      g (-rectE2, rectE2, rectE1, -rectE1) +
      g (rectE2, -rectE2, -rectE1, rectE1) +
      g (-rectE2, rectE2, -rectE1, rectE1)
  simp only [rectResonantMeasure]
  repeat rw [ha (by simp [hd]) (by simp [hd])]
  simp [integral_dirac]

/-- Strict non-equilibrium entropy production: there exists a strictly positive profile
`f` on `ℝ²` with `0 < ⟨f⁻¹, C[f]⟩_{rectResonantMeasure}`, while the Rayleigh–Jeans profile
`(1 + ‖k‖²)⁻¹` annihilates the collision operator. -/
theorem exists_strict_waveKinetic_entropy_production :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, (∀ k, 0 < f k) ∧
      0 < fourWaveCollisionWeak rectResonantMeasure f (fun k ↦ (f k)⁻¹) ∧
      fourWaveCollisionWeak rectResonantMeasure
        (rayleighJeansProfile schrodingerDispersion 1 0 1) (fun k ↦ (f k)⁻¹) = 0 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun k ↦ if k 0 = 0 then 2 else 1
  have hf_pos : ∀ k, 0 < f k := fun k ↦ by
    dsimp only [f]; split_ifs <;> norm_num
  have hfe1 : f (WithLp.toLp 2 ![1, 0]) = 1 := by simp [f]
  have hfne1 : f (-(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))) = 1 := by simp [f]
  have hfe2 : f (WithLp.toLp 2 ![0, 1]) = 2 := by simp [f]
  have hfne2 : f (-(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))) = 2 := by simp [f]
  refine ⟨f, hf_pos, ?_, ?_⟩
  · rw [fourWaveCollisionWeak_inv_eq isSymmetricResonantMeasure_rectResonantMeasure hf_pos
      (integrable_rectResonantMeasure _), integral_rectResonantMeasure]
    simp only [hfe1, hfne1, hfe2, hfne2]
    norm_num
  · refine fourWaveCollisionWeak_rayleighJeans_eq_zero
      isSymmetricResonantMeasure_rectResonantMeasure (fun k ↦ ?_) _
    have hnn : 0 ≤ schrodingerDispersion k := schrodingerDispersion_nonneg k
    simp only [inner_zero_left, add_zero, one_mul]
    linarith

/-- Momentum conservation alone does not ensure Schrödinger energy resonance: for every nonzero
`k ∈ ℝ^d`, the collinear quadruple `(k, k, 0, 2 • k)` satisfies `k + k = 0 + 2 • k` yet lies
outside `waveResonanceSet schrodingerDispersion`. -/
theorem not_mem_waveResonanceSet_self_zero_two_smul {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) :
    (k, k, (0 : EuclideanSpace ℝ (Fin d)), (2 : ℝ) • k) ∉
      waveResonanceSet schrodingerDispersion := by
  intro h
  have hE := h.2
  simp only [schrodingerDispersion_apply, norm_zero, zero_pow two_ne_zero, zero_add] at hE
  have hk0 : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk)
  have hnorm : ‖(2 : ℝ) • k‖ ^ 2 = 4 * ‖k‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
    norm_num
  rw [hnorm] at hE
  linarith

/-- Non-resonant quadruple in `ℝ²`: `(e₁, e₁, 0, 2 • e₁)` preserves momentum
`e₁ + e₁ = 0 + 2 • e₁` yet fails energy conservation `1 + 1 ≠ 0 + 4` for `schrodingerDispersion`. -/
theorem not_mem_waveResonanceSet_collinear :
    ((WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)),
      (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)),
      (0 : EuclideanSpace ℝ (Fin 2)),
      (2 : ℝ) • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))) ∉
      waveResonanceSet schrodingerDispersion := by
  change (rectE1, rectE1, (0 : EuclideanSpace ℝ (Fin 2)), (2 : ℝ) • rectE1) ∉
    waveResonanceSet schrodingerDispersion
  refine not_mem_waveResonanceSet_self_zero_two_smul ?_
  intro h0
  have hsq := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖ ^ 2) h0
  rw [norm_sq_rectE1] at hsq
  norm_num at hsq

end Examples

end PaperLib.Analysis.PDE.WaveKineticCollision
