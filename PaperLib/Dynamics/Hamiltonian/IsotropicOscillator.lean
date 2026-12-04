/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Hamiltonian.Superintegrability

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Minimal, Quasi-Maximal, and Arbitrary-Index Isotropic Oscillator Superintegrability

This module extends `PaperLib.Dynamics.Hamiltonian.Superintegrability` in two directions:

1. **Minimally and quasi-maximally superintegrable Hamiltonian systems**:
   - `PaperLib.Dynamics.IsMinimalSuperintegrableSystem`: on a `2n`-dimensional symplectic manifold
     `(M, σ)` with `n ≥ 2`, a superintegrable family `G : M → κ → ℝ` is minimally superintegrable
     when `2 * Fintype.card κ = Module.finrank ℝ E + 2` and `Fintype.card κ < Module.finrank ℝ E`
     (i.e. `n + 1` functionally independent integrals, coinciding with maximal superintegrability
     at `n = 2` and disjoint from maximal superintegrability for `n ≥ 3`).
   - `PaperLib.Dynamics.IsQuasiMaximalSuperintegrableSystem`: on a `2n`-dimensional symplectic
     manifold `(M, σ)` with `n ≥ 3`, a superintegrable family `G : M → κ → ℝ` is quasi-maximally
     superintegrable when `Fintype.card κ + 2 = Module.finrank ℝ E` (i.e. `2n - 2` functionally
     independent integrals, strictly disjoint from maximal superintegrability and coinciding with
     minimal superintegrability at `n = 3`).
2. **Arbitrary-finite-index isotropic harmonic oscillator integrability and superintegrability**:
   - Over any `RCLike` scalar field `𝕜` and index type `ι`, defines the commuting diagonal Fradkin
     family `PaperLib.Dynamics.euclideanOscillatorCommuting` (`|ι|` integrals), the minimal family
     `PaperLib.Dynamics.euclideanOscillatorMinimalIntegrals` (`|ι| + 1` integrals, adding
     `L_{i₀, i₁}`), the quasi-maximal family
     `PaperLib.Dynamics.euclideanOscillatorQuasiMaximalIntegrals` (`2|ι| - 2` integrals, omitting
     `L_{i₀, i₁}`), and the maximal family `PaperLib.Dynamics.euclideanOscillatorIntegrals`
     (`2|ι| - 1` integrals anchored at `i₀ : ι`).
   - Over `ℝ` on `EuclideanPhase ι`, proves Liouville complete integrability (`[Nonempty ι]`,
     `PaperLib.Dynamics.isIntegrableSystem_euclideanOscillator`), minimal superintegrability
     (`i₀ ≠ i₁`, `PaperLib.Dynamics.isMinimalSuperintegrableSystem_euclideanOscillator`),
     quasi-maximal superintegrability (`i₀ ≠ i₁`, `3 ≤ Fintype.card ι`,
     `PaperLib.Dynamics.isQuasiMaximalSuperintegrableSystem_euclideanOscillator`), and maximal
     superintegrability (`[Nontrivial ι]`,
     `PaperLib.Dynamics.isMaximalSuperintegrableSystem_euclideanOscillator`).

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Dynamics.IsMinimalSuperintegrableSystem`
* `PaperLib.Dynamics.IsQuasiMaximalSuperintegrableSystem`
* `PaperLib.Dynamics.euclideanOscillatorCommuting`
* `PaperLib.Dynamics.euclideanOscillatorMinimalIntegrals`
* `PaperLib.Dynamics.euclideanOscillatorQuasiMaximalIntegrals`
* `PaperLib.Dynamics.euclideanOscillatorIntegrals`

## Main results

* `PaperLib.Dynamics.isMinimalSuperintegrableSystem_iff`,
  `PaperLib.Dynamics.IsMinimalSuperintegrableSystem.card_eq_add_one`,
  `PaperLib.Dynamics.IsMinimalSuperintegrableSystem.isMaximal_iff_finrank_eq_four`
  (coincidence at `n = 2`),
  `PaperLib.Dynamics.IsMinimalSuperintegrableSystem.not_isMaximalSuperintegrableSystem`:
  characterization, dimension bounds (`2 ≤ n`, `Fintype.card κ = n + 1`), coincidence with maximal
  superintegrability in `4`-dimensional phase space (`n = 2`), and disjointness for `3 ≤ n`.
* `PaperLib.Dynamics.isQuasiMaximalSuperintegrableSystem_iff`,
  `PaperLib.Dynamics.IsQuasiMaximalSuperintegrableSystem.card_eq_two_mul_sub_two`,
  `PaperLib.Dynamics.IsQuasiMaximalSuperintegrableSystem.not_isMaximalSuperintegrableSystem`,
  `PaperLib.Dynamics.IsQuasiMaximalSuperintegrableSystem.isMinimal_iff_finrank_eq_six`
  (coincidence at `n = 3`):
  characterization, dimension bounds (`3 ≤ n`, `Fintype.card κ = 2 * n - 2`), disjointness from
  maximal superintegrability, and coincidence with minimal superintegrability in `6`-dimensional
  phase space (`n = 3`).
* `PaperLib.Dynamics.euclideanOscillatorMinimalIntegrals_apply_inl`,
  `PaperLib.Dynamics.euclideanOscillatorMinimalIntegrals_apply_inr`,
  `PaperLib.Dynamics.euclideanOscillatorQuasiMaximalIntegrals_apply_inl`,
  `PaperLib.Dynamics.euclideanOscillatorQuasiMaximalIntegrals_apply_inr`,
  `PaperLib.Dynamics.euclideanOscillatorIntegrals_apply_inl`,
  `PaperLib.Dynamics.euclideanOscillatorIntegrals_apply_inr`: evaluation lemmas over `[RCLike 𝕜]`.
* `PaperLib.Dynamics.isIntegrableSystem_euclideanOscillator`,
  `PaperLib.Dynamics.isMinimalSuperintegrableSystem_euclideanOscillator`,
  `PaperLib.Dynamics.isQuasiMaximalSuperintegrableSystem_euclideanOscillator`,
  `PaperLib.Dynamics.isMaximalSuperintegrableSystem_euclideanOscillator`: complete integrability,
  minimal superintegrability, quasi-maximal superintegrability, and maximal superintegrability of
  the isotropic harmonic oscillator on `EuclideanPhase ι`.

## References

- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, Graduate Texts in Mathematics,
  Springer (1989), DOI: 10.1007/978-1-4757-2063-1.
- N. W. Evans, *Superintegrability in classical mechanics*, Physical Review A **41** (1990),
  5666–5676, DOI: 10.1103/physreva.41.5666.
- F. Fassò, *Superintegrable Hamiltonian Systems: Geometry and Perturbations*, Acta Applicandae
  Mathematicae **87** (2005), 93–121, DOI: 10.1007/s10440-005-1139-8.
- W. Miller, S. Post, and P. Winternitz, *Classical and quantum superintegrability with
  applications*, J. Phys. A **46** (2013), 423001, DOI: 10.1088/1751-8113/46/42/423001.
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, Oxford University Press (2017),
  DOI: 10.1093/oso/9780198794899.001.0001.
-/

namespace PaperLib.Dynamics

open Function Module Set
open scoped ContDiff Manifold

/-! ### 1. Minimally and Quasi-Maximally Superintegrable Hamiltonian Systems -/

section MinimalAndQuasiMaximalSuperintegrability

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- A superintegrable system `G : M → κ → ℝ` on a `2n`-dimensional symplectic manifold `(M, σ)`
(`n ≥ 2`) is **minimally superintegrable** if it has `n + 1` functionally independent integrals,
i.e. `2 * Fintype.card κ = Module.finrank ℝ E + 2` and `Fintype.card κ < Module.finrank ℝ E`. -/
@[expose] public def IsMinimalSuperintegrableSystem (σ : TauCeti.SmoothTwoForm I M) (Ham : M → ℝ)
    {κ : Type*} [Fintype κ] (G : M → κ → ℝ) : Prop :=
  IsSuperintegrableSystem σ Ham G ∧
    2 * Fintype.card κ = Module.finrank ℝ E + 2 ∧
    Fintype.card κ < Module.finrank ℝ E

/-- Unfolding lemma for `IsMinimalSuperintegrableSystem`. -/
public theorem isMinimalSuperintegrableSystem_iff (σ : TauCeti.SmoothTwoForm I M) (Ham : M → ℝ)
    {κ : Type*} [Fintype κ] (G : M → κ → ℝ) :
    IsMinimalSuperintegrableSystem σ Ham G ↔
      IsSuperintegrableSystem σ Ham G ∧
        2 * Fintype.card κ = Module.finrank ℝ E + 2 ∧
        Fintype.card κ < Module.finrank ℝ E :=
  Iff.rfl

namespace IsMinimalSuperintegrableSystem

variable {σ : TauCeti.SmoothTwoForm I M} {Ham : M → ℝ} {κ : Type*} [Fintype κ] {G : M → κ → ℝ}

/-- In a minimally superintegrable system on a `2n`-dimensional symplectic manifold, `2 ≤ n` and
`Fintype.card κ = n + 1`. -/
public theorem card_eq_add_one (h : IsMinimalSuperintegrableSystem σ Ham G) :
    ∃ n : ℕ, 2 ≤ n ∧ Module.finrank ℝ E = 2 * n ∧ Fintype.card κ = n + 1 := by
  obtain ⟨⟨_, _, _, n, _, hint, _⟩, hmin, hlt⟩ := h
  have hdim := hint.two_mul_card_eq_finrank
  simp only [Fintype.card_fin] at hdim
  refine ⟨n, ?_, hdim.symm, ?_⟩ <;> omega

/-- A minimally superintegrable system is maximally superintegrable if and only if the phase space
has dimension `4` (`n = 2` degrees of freedom, where `n + 1 = 3 = 2n - 1`). -/
public theorem isMaximal_iff_finrank_eq_four
    (h : IsMinimalSuperintegrableSystem σ Ham G) :
    IsMaximalSuperintegrableSystem σ Ham G ↔ Module.finrank ℝ E = 4 := by
  obtain ⟨hsup, hmin, _⟩ := h
  rw [isMaximalSuperintegrableSystem_iff]
  constructor
  · intro hmax
    have hmax_card := hmax.right
    omega
  · intro hdim
    refine ⟨hsup, ?_⟩
    omega

/-- In dimension `2n ≥ 6` (`n ≥ 3` degrees of freedom), no minimally superintegrable family is
maximally superintegrable. -/
public theorem not_isMaximalSuperintegrableSystem
    (h : IsMinimalSuperintegrableSystem σ Ham G) (hdim : 6 ≤ Module.finrank ℝ E) :
    ¬ IsMaximalSuperintegrableSystem σ Ham G := by
  rw [h.isMaximal_iff_finrank_eq_four]
  omega

end IsMinimalSuperintegrableSystem

/-- A superintegrable system `G : M → κ → ℝ` on a `2n`-dimensional symplectic manifold `(M, σ)`
is **quasi-maximally superintegrable** if it has `2n - 2` functionally independent integrals, i.e.
`Fintype.card κ + 2 = Module.finrank ℝ E` (requiring `n ≥ 3` degrees of freedom). -/
@[expose] public def IsQuasiMaximalSuperintegrableSystem (σ : TauCeti.SmoothTwoForm I M)
    (Ham : M → ℝ) {κ : Type*} [Fintype κ] (G : M → κ → ℝ) : Prop :=
  IsSuperintegrableSystem σ Ham G ∧ Fintype.card κ + 2 = Module.finrank ℝ E

/-- Unfolding lemma for `IsQuasiMaximalSuperintegrableSystem`. -/
public theorem isQuasiMaximalSuperintegrableSystem_iff (σ : TauCeti.SmoothTwoForm I M)
    (Ham : M → ℝ) {κ : Type*} [Fintype κ] (G : M → κ → ℝ) :
    IsQuasiMaximalSuperintegrableSystem σ Ham G ↔
      IsSuperintegrableSystem σ Ham G ∧ Fintype.card κ + 2 = Module.finrank ℝ E :=
  Iff.rfl

namespace IsQuasiMaximalSuperintegrableSystem

variable {σ : TauCeti.SmoothTwoForm I M} {Ham : M → ℝ} {κ : Type*} [Fintype κ] {G : M → κ → ℝ}

/-- In a quasi-maximally superintegrable system on a `2n`-dimensional symplectic manifold, `3 ≤ n`
and `Fintype.card κ = 2 * n - 2`. -/
public theorem card_eq_two_mul_sub_two (h : IsQuasiMaximalSuperintegrableSystem σ Ham G) :
    ∃ n : ℕ, 3 ≤ n ∧ Module.finrank ℝ E = 2 * n ∧ Fintype.card κ = 2 * n - 2 := by
  obtain ⟨⟨_, _, _, n, _, hint, hlt⟩, hqmax⟩ := h
  have hdim := hint.two_mul_card_eq_finrank
  simp only [Fintype.card_fin] at hdim
  refine ⟨n, ?_, hdim.symm, ?_⟩ <;> omega

/-- No family of integrals can be simultaneously quasi-maximally and maximally superintegrable. -/
public theorem not_isMaximalSuperintegrableSystem
    (h : IsQuasiMaximalSuperintegrableSystem σ Ham G) :
    ¬ IsMaximalSuperintegrableSystem σ Ham G := by
  intro hmax
  have h1 := h.right
  have h2 := hmax.right
  omega

/-- A quasi-maximally superintegrable system is minimally superintegrable if and only if the phase
space has dimension `6` (`n = 3` degrees of freedom, where `2n - 2 = 4 = n + 1`). -/
public theorem isMinimal_iff_finrank_eq_six
    (h : IsQuasiMaximalSuperintegrableSystem σ Ham G) :
    IsMinimalSuperintegrableSystem σ Ham G ↔ Module.finrank ℝ E = 6 := by
  obtain ⟨hsup, hqmax⟩ := h
  rw [isMinimalSuperintegrableSystem_iff]
  constructor
  · intro hmin
    have h1 := hmin.right.left
    omega
  · intro hdim
    refine ⟨hsup, ?_, ?_⟩ <;> omega

end IsQuasiMaximalSuperintegrableSystem

end MinimalAndQuasiMaximalSuperintegrability

/-! ### 2. Arbitrary-Finite-Index Isotropic Harmonic Oscillator Integrability -/

section EuclideanIsoOscillator

/-- The pairwise Poisson-commuting diagonal Fradkin–Demkov integrals
`i ↦ euclideanFradkinTensor m freq i i x` on `EuclideanSpace 𝕜 ι × EuclideanSpace 𝕜 ι`. -/
@[expose] public noncomputable def euclideanOscillatorCommuting {𝕜 ι : Type*} [RCLike 𝕜]
    (m freq : 𝕜) (x : EuclideanSpace 𝕜 ι × EuclideanSpace 𝕜 ι) (i : ι) : 𝕜 :=
  euclideanFradkinTensor m freq i i x

/-- The `|ι| + 1` polynomial first integrals `(I_{ii})_{i ∈ ι}` together with a single angular
momentum component `L_{i₀, i₁}` of the isotropic harmonic oscillator on
`EuclideanSpace 𝕜 ι × EuclideanSpace 𝕜 ι`, forming a minimally superintegrable system when
`i₀ ≠ i₁`. -/
@[expose] public noncomputable def euclideanOscillatorMinimalIntegrals {𝕜 ι : Type*} [RCLike 𝕜]
    (i₀ i₁ : ι) (m freq : 𝕜) (x : EuclideanSpace 𝕜 ι × EuclideanSpace 𝕜 ι) :
    ι ⊕ Unit → 𝕜
  | .inl i => euclideanFradkinTensor m freq i i x
  | .inr () => euclideanAngularMomentum i₀ i₁ x

/-- Evaluation of `euclideanOscillatorMinimalIntegrals` on the Fradkin–Demkov diagonal
components. -/
@[simp]
public theorem euclideanOscillatorMinimalIntegrals_apply_inl {𝕜 ι : Type*} [RCLike 𝕜]
    (i₀ i₁ : ι) (m freq : 𝕜) (x : EuclideanSpace 𝕜 ι × EuclideanSpace 𝕜 ι) (i : ι) :
    euclideanOscillatorMinimalIntegrals i₀ i₁ m freq x (.inl i) =
      euclideanFradkinTensor m freq i i x :=
  rfl

/-- Evaluation of `euclideanOscillatorMinimalIntegrals` on the angular-momentum component. -/
@[simp]
public theorem euclideanOscillatorMinimalIntegrals_apply_inr {𝕜 ι : Type*} [RCLike 𝕜]
    (i₀ i₁ : ι) (m freq : 𝕜) (x : EuclideanSpace 𝕜 ι × EuclideanSpace 𝕜 ι) :
    euclideanOscillatorMinimalIntegrals i₀ i₁ m freq x (.inr ()) =
      euclideanAngularMomentum i₀ i₁ x :=
  rfl

/-- The `2|ι| - 2` polynomial first integrals obtained by omitting `L_{i₀, i₁}` from
`euclideanOscillatorIntegrals i₀`, forming a quasi-maximally superintegrable subsystem when
`i₀ ≠ i₁` and `3 ≤ Fintype.card ι`. -/
@[expose] public noncomputable def euclideanOscillatorQuasiMaximalIntegrals {𝕜 ι : Type*}
    [RCLike 𝕜] (i₀ i₁ : ι) (m freq : 𝕜) (x : EuclideanSpace 𝕜 ι × EuclideanSpace 𝕜 ι) :
    ι ⊕ {j : ι // j ≠ i₀ ∧ j ≠ i₁} → 𝕜
  | .inl i => euclideanFradkinTensor m freq i i x
  | .inr j => euclideanAngularMomentum i₀ j.val x

/-- Evaluation of `euclideanOscillatorQuasiMaximalIntegrals` on the Fradkin–Demkov diagonal
components. -/
@[simp]
public theorem euclideanOscillatorQuasiMaximalIntegrals_apply_inl {𝕜 ι : Type*} [RCLike 𝕜]
    (i₀ i₁ : ι) (m freq : 𝕜) (x : EuclideanSpace 𝕜 ι × EuclideanSpace 𝕜 ι) (i : ι) :
    euclideanOscillatorQuasiMaximalIntegrals i₀ i₁ m freq x (.inl i) =
      euclideanFradkinTensor m freq i i x :=
  rfl

/-- Evaluation of `euclideanOscillatorQuasiMaximalIntegrals` on the angular-momentum components. -/
@[simp]
public theorem euclideanOscillatorQuasiMaximalIntegrals_apply_inr {𝕜 ι : Type*} [RCLike 𝕜]
    (i₀ i₁ : ι) (m freq : 𝕜) (x : EuclideanSpace 𝕜 ι × EuclideanSpace 𝕜 ι)
    (j : {j : ι // j ≠ i₀ ∧ j ≠ i₁}) :
    euclideanOscillatorQuasiMaximalIntegrals i₀ i₁ m freq x (.inr j) =
      euclideanAngularMomentum i₀ j.val x :=
  rfl

/-- The `2|ι| - 1` polynomial first integrals `(I_{ii})_{i ∈ ι}` together with
`(L_{i₀, j})_{j ≠ i₀}` of the isotropic harmonic oscillator on
`EuclideanSpace 𝕜 ι × EuclideanSpace 𝕜 ι`, forming a maximally superintegrable system when
`2 ≤ Fintype.card ι`. -/
@[expose] public noncomputable def euclideanOscillatorIntegrals {𝕜 ι : Type*} [RCLike 𝕜]
    (i₀ : ι) (m freq : 𝕜) (x : EuclideanSpace 𝕜 ι × EuclideanSpace 𝕜 ι) :
    ι ⊕ {j : ι // j ≠ i₀} → 𝕜
  | .inl i => euclideanFradkinTensor m freq i i x
  | .inr j => euclideanAngularMomentum i₀ j.val x

/-- Evaluation of `euclideanOscillatorIntegrals` on the Fradkin–Demkov diagonal components. -/
@[simp]
public theorem euclideanOscillatorIntegrals_apply_inl {𝕜 ι : Type*} [RCLike 𝕜]
    (i₀ : ι) (m freq : 𝕜) (x : EuclideanSpace 𝕜 ι × EuclideanSpace 𝕜 ι) (i : ι) :
    euclideanOscillatorIntegrals i₀ m freq x (.inl i) =
      euclideanFradkinTensor m freq i i x :=
  rfl

/-- Evaluation of `euclideanOscillatorIntegrals` on the angular-momentum components. -/
@[simp]
public theorem euclideanOscillatorIntegrals_apply_inr {𝕜 ι : Type*} [RCLike 𝕜]
    (i₀ : ι) (m freq : 𝕜) (x : EuclideanSpace 𝕜 ι × EuclideanSpace 𝕜 ι)
    (j : {j : ι // j ≠ i₀}) :
    euclideanOscillatorIntegrals i₀ m freq x (.inr j) =
      euclideanAngularMomentum i₀ j.val x :=
  rfl

private lemma contDiff_euclid_q {ι : Type*} [Fintype ι] (i : ι) :
    ContDiff ℝ ∞ (fun y : EuclideanPhase ι ↦ y.fst i) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) i).contDiff.comp contDiff_fst

private lemma contDiff_euclid_p {ι : Type*} [Fintype ι] (i : ι) :
    ContDiff ℝ ∞ (fun y : EuclideanPhase ι ↦ y.snd i) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) i).contDiff.comp contDiff_snd

private lemma contDiff_euclid_fradkin_diag {ι : Type*} [Fintype ι] (m freq : ℝ) (i : ι) :
    ContDiff ℝ ∞ (euclideanFradkinTensor m freq i i) := by
  have h : euclideanFradkinTensor m freq i i = fun y : EuclideanPhase ι ↦
      (y.snd i * y.snd i) / m + m * freq ^ 2 * (y.fst i * y.fst i) := by
    ext ⟨q, p⟩; simp [euclideanFradkinTensor_apply]; ring
  rw [h]
  exact (((contDiff_euclid_p i).mul (contDiff_euclid_p i)).div_const m).add
    (contDiff_const.mul ((contDiff_euclid_q i).mul (contDiff_euclid_q i)))

private lemma contDiff_euclid_ang_mom {ι : Type*} [Fintype ι] (i j : ι) :
    ContDiff ℝ ∞ (euclideanAngularMomentum (𝕜 := ℝ) i j) := by
  have h : euclideanAngularMomentum (𝕜 := ℝ) i j =
      fun y : EuclideanPhase ι ↦ y.fst i * y.snd j - y.fst j * y.snd i := by
    ext ⟨q, p⟩; simp [euclideanAngularMomentum_apply]
  rw [h]
  exact ((contDiff_euclid_q i).mul (contDiff_euclid_p j)).sub
    ((contDiff_euclid_q j).mul (contDiff_euclid_p i))

private lemma fderiv_euclid_fradkin_diag_apply {ι : Type*} [Finite ι]
    (m freq : ℝ) (i : ι) (z v : EuclideanPhase ι) :
    fderiv ℝ (euclideanFradkinTensor m freq i i) z v =
      2 * m * freq ^ 2 * z.fst i * v.fst i + 2 * m⁻¹ * z.snd i * v.snd i := by
  classical
  have := Fintype.ofFinite ι
  rw [(hasFDerivAt_euclideanFradkinTensor m freq i i z).fderiv]
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, real_inner_smul_left,
    inner_add_left, EuclideanSpace.inner_single_left, map_one, one_mul]
  ring

private lemma fderiv_euclid_ang_mom_apply {ι : Type*} [Finite ι]
    (i j : ι) (z v : EuclideanPhase ι) :
    fderiv ℝ (euclideanAngularMomentum i j) z v =
      z.snd j * v.fst i - z.snd i * v.fst j + z.fst i * v.snd j - z.fst j * v.snd i := by
  classical
  have := Fintype.ofFinite ι
  rw [(hasFDerivAt_euclideanAngularMomentum i j z).fderiv]
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_sub_left,
    real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul]
  ring

private noncomputable def euclidOrderedIntegrals
    {ι : Type*} [Fintype ι] (e : Fin (Fintype.card ι) ≃ ι)
    (hd : 1 ≤ Fintype.card ι) (m freq : ℝ) (x : EuclideanPhase ι)
    (a : Fin (2 * Fintype.card ι - 1)) : ℝ :=
  if ha : a.val < Fintype.card ι then
    euclideanFradkinTensor m freq (e ⟨a.val, ha⟩) (e ⟨a.val, ha⟩) x
  else
    euclideanAngularMomentum (e ⟨0, hd⟩) (e ⟨a.val - Fintype.card ι + 1, by omega⟩) x

private noncomputable def euclidWitnessPoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin (Fintype.card ι) ≃ ι) (hd : 1 ≤ Fintype.card ι) : EuclideanPhase ι :=
  (EuclideanSpace.single (e ⟨0, hd⟩) (1 : ℝ), WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ)))

private noncomputable def euclidTestDir {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin (Fintype.card ι) ≃ ι) (b : Fin (2 * Fintype.card ι - 1)) : EuclideanPhase ι :=
  if hb : b.val < Fintype.card ι then
    (0, EuclideanSpace.single (e ⟨b.val, hb⟩) (1 : ℝ))
  else
    (EuclideanSpace.single (e ⟨b.val - Fintype.card ι + 1, by omega⟩) (1 : ℝ), 0)

private lemma exists_poly_fderiv_euclid_prefix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin (Fintype.card ι) ≃ ι) (hd : 1 ≤ Fintype.card ι) (m freq : ℝ)
    {k : ℕ} (hk : k ≤ 2 * Fintype.card ι - 1) :
    ∃ P : EuclideanPhase ι → EuclideanPhase ι → Matrix (Fin k) (Fin k) (Polynomial ℝ),
      ∀ (x y : EuclideanPhase ι) (a b : Fin k) (t : ℝ),
        fderiv ℝ (fun u ↦ euclidOrderedIntegrals e hd m freq u ⟨a.val, by omega⟩)
          (x + t • y) (euclidTestDir e ⟨b.val, by omega⟩) = (P x y a b).eval t := by
  refine ⟨fun x y ↦ Matrix.of fun a b : Fin k ↦
    let v := euclidTestDir e ⟨b.val, by omega⟩
    if ha : a.val < Fintype.card ι then
      let i : ι := e ⟨a.val, ha⟩
      Polynomial.C (2 * m * freq ^ 2 * x.fst i * v.fst i + 2 * m⁻¹ * x.snd i * v.snd i) +
        Polynomial.C (2 * m * freq ^ 2 * y.fst i * v.fst i + 2 * m⁻¹ * y.snd i * v.snd i) *
          Polynomial.X
    else
      let i0 : ι := e ⟨0, hd⟩
      let j : ι := e ⟨a.val - Fintype.card ι + 1, by omega⟩
      Polynomial.C (x.snd j * v.fst i0 - x.snd i0 * v.fst j +
          x.fst i0 * v.snd j - x.fst j * v.snd i0) +
        Polynomial.C (y.snd j * v.fst i0 - y.snd i0 * v.fst j +
          y.fst i0 * v.snd j - y.fst j * v.snd i0) * Polynomial.X, ?_⟩
  intro x y a b t
  simp only [Matrix.of_apply]
  by_cases ha : a.val < Fintype.card ι
  · have heq : (fun u ↦ euclidOrderedIntegrals e hd m freq u ⟨a.val, by omega⟩) =
        euclideanFradkinTensor m freq (e ⟨a.val, ha⟩) (e ⟨a.val, ha⟩) := by
      ext u; simp [euclidOrderedIntegrals, ha]
    rw [heq, fderiv_euclid_fradkin_diag_apply]
    simp only [ha, ↓reduceDIte, Prod.fst_add, PiLp.add_apply, Prod.snd_add,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change 2 * m * freq ^ 2 * (x.fst (e ⟨a.val, ha⟩) + t * y.fst (e ⟨a.val, ha⟩)) * _ +
        2 * m⁻¹ * (x.snd (e ⟨a.val, ha⟩) + t * y.snd (e ⟨a.val, ha⟩)) * _ = _
    ring
  · have heq : (fun u ↦ euclidOrderedIntegrals e hd m freq u ⟨a.val, by omega⟩) =
        euclideanAngularMomentum (e ⟨0, hd⟩) (e ⟨a.val - Fintype.card ι + 1, by omega⟩) := by
      ext u; simp [euclidOrderedIntegrals, ha]
    rw [heq, fderiv_euclid_ang_mom_apply]
    simp only [ha, ↓reduceDIte, Prod.fst_add, Prod.snd_add, PiLp.add_apply,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    let i0 : ι := e ⟨0, hd⟩
    let j : ι := e ⟨a.val - Fintype.card ι + 1, by omega⟩
    change (x.snd j + t * y.snd j) * _ - (x.snd i0 + t * y.snd i0) * _ +
        (x.fst i0 + t * y.fst i0) * _ - (x.fst j + t * y.fst j) * _ = _
    ring

private lemma euclid_jacobian_entry_above_diag_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin (Fintype.card ι) ≃ ι) (hd : 1 ≤ Fintype.card ι) (m freq : ℝ)
    {a b : Fin (2 * Fintype.card ι - 1)} (hab : a < b) :
    fderiv ℝ (fun u ↦ euclidOrderedIntegrals e hd m freq u a)
      (euclidWitnessPoint e hd) (euclidTestDir e b) = 0 := by
  have hab_val : a.val < b.val := hab
  by_cases ha : a.val < Fintype.card ι
  · have heq : (fun u ↦ euclidOrderedIntegrals e hd m freq u a) =
        euclideanFradkinTensor m freq (e ⟨a.val, ha⟩) (e ⟨a.val, ha⟩) := by
      ext u; simp [euclidOrderedIntegrals, ha]
    rw [heq, fderiv_euclid_fradkin_diag_apply]
    by_cases hb : b.val < Fintype.card ι
    · simp [euclidWitnessPoint, euclidTestDir, hb, EuclideanSpace.single, e.injective.eq_iff]
      omega
    · by_cases ha0 : a.val = 0
      · have ha_eq : (⟨a.val, ha⟩ : Fin (Fintype.card ι)) = ⟨0, hd⟩ := Fin.ext ha0
        simp [euclidWitnessPoint, euclidTestDir, hb, ha_eq, EuclideanSpace.single,
          e.injective.eq_iff]
      · simp [euclidWitnessPoint, euclidTestDir, hb, EuclideanSpace.single, e.injective.eq_iff]
        omega
  · have hb : ¬ b.val < Fintype.card ι := by omega
    have heq : (fun u ↦ euclidOrderedIntegrals e hd m freq u a) =
        euclideanAngularMomentum (e ⟨0, hd⟩) (e ⟨a.val - Fintype.card ι + 1, by omega⟩) := by
      ext u; simp [euclidOrderedIntegrals, ha]
    rw [heq, fderiv_euclid_ang_mom_apply]
    simp [euclidWitnessPoint, euclidTestDir, hb, EuclideanSpace.single, e.injective.eq_iff]
    omega

private lemma euclid_jacobian_diag_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin (Fintype.card ι) ≃ ι) (hd : 1 ≤ Fintype.card ι) {m : ℝ} (hm : m ≠ 0) (freq : ℝ)
    (a : Fin (2 * Fintype.card ι - 1)) :
    fderiv ℝ (fun u ↦ euclidOrderedIntegrals e hd m freq u a)
      (euclidWitnessPoint e hd) (euclidTestDir e a) ≠ 0 := by
  by_cases ha : a.val < Fintype.card ι
  · have heq : (fun u ↦ euclidOrderedIntegrals e hd m freq u a) =
        euclideanFradkinTensor m freq (e ⟨a.val, ha⟩) (e ⟨a.val, ha⟩) := by
      ext u; simp [euclidOrderedIntegrals, ha]
    rw [heq, fderiv_euclid_fradkin_diag_apply]
    simp [euclidWitnessPoint, euclidTestDir, ha, EuclideanSpace.single, hm]
  · have heq : (fun u ↦ euclidOrderedIntegrals e hd m freq u a) =
        euclideanAngularMomentum (e ⟨0, hd⟩) (e ⟨a.val - Fintype.card ι + 1, by omega⟩) := by
      ext u; simp [euclidOrderedIntegrals, ha]
    rw [heq, fderiv_euclid_ang_mom_apply]
    have hne : (⟨a.val - Fintype.card ι + 1, by omega⟩ : Fin (Fintype.card ι)) ≠ ⟨0, hd⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [euclidWitnessPoint, euclidTestDir, ha, EuclideanSpace.single, e.injective.eq_iff, hne]

private lemma det_prefix_euclid_jacobian_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin (Fintype.card ι) ≃ ι) (hd : 1 ≤ Fintype.card ι) {m : ℝ} (hm : m ≠ 0) (freq : ℝ)
    {k : ℕ} (hk : k ≤ 2 * Fintype.card ι - 1) :
    (Matrix.of fun a b : Fin k ↦
      fderiv ℝ (fun u ↦ euclidOrderedIntegrals e hd m freq u ⟨a.val, by omega⟩)
        (euclidWitnessPoint e hd) (euclidTestDir e ⟨b.val, by omega⟩)).det ≠ 0 := by
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a b : Fin k ↦
    fderiv ℝ (fun u ↦ euclidOrderedIntegrals e hd m freq u ⟨a.val, by omega⟩)
      (euclidWitnessPoint e hd) (euclidTestDir e ⟨b.val, by omega⟩)
  have hlow : M.IsLowerTriangular := fun i j hij ↦ by
    have hlt : (⟨i.val, by omega⟩ : Fin (2 * Fintype.card ι - 1)) < ⟨j.val, by omega⟩ := hij
    exact euclid_jacobian_entry_above_diag_eq_zero e hd m freq hlt
  rw [Matrix.det_of_isLowerTriangular M hlow, Finset.prod_ne_zero_iff]
  intro a _
  exact euclid_jacobian_diag_ne_zero e hd hm freq ⟨a.val, by omega⟩

private lemma dense_isRegularPoint_of_reindex_prefix {ι κ : Type*} [Fintype ι]
    [Fintype κ] (e : Fin (Fintype.card ι) ≃ ι) (hd : 1 ≤ Fintype.card ι)
    {m : ℝ} (hm : m ≠ 0) (freq : ℝ) {k : ℕ} (hk : k ≤ 2 * Fintype.card ι - 1)
    {G : EuclideanPhase ι → κ → ℝ} (hG : ContDiff ℝ ∞ G) (σ : Fin k ≃ κ)
    (hGσ : ∀ (u : EuclideanPhase ι) (a : Fin k),
      G u (σ a) = euclidOrderedIntegrals e hd m freq u ⟨a.val, by omega⟩) :
    Dense {x | TauCeti.IsRegularPoint 𝓘(ℝ, EuclideanPhase ι) 𝓘(ℝ, κ → ℝ) G x} := by
  classical
  obtain ⟨P, hP⟩ := exists_poly_fderiv_euclid_prefix e hd m freq hk
  refine dense_isRegularPoint_of_poly_fderiv
    (x₀ := euclidWitnessPoint e hd)
    (fun x ↦ hG.differentiable (by simp) x)
    (fun c : κ ↦ euclidTestDir e ⟨(σ.symm c).val, by omega⟩)
    (fun x y ↦ Matrix.reindex σ σ (P x y))
    (fun x y c₁ c₂ t ↦ ?_) ?_
  · have hcomp : (fun u ↦ G u c₁) =
        fun u ↦ euclidOrderedIntegrals e hd m freq u ⟨(σ.symm c₁).val, by omega⟩ := by
      ext u
      simpa only [Equiv.apply_symm_apply] using hGσ u (σ.symm c₁)
    rw [hcomp, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact hP x y (σ.symm c₁) (σ.symm c₂) t
  · have hmat : (Matrix.of fun c₁ c₂ : κ ↦
        fderiv ℝ (fun u ↦ G u c₁) (euclidWitnessPoint e hd)
          (euclidTestDir e ⟨(σ.symm c₂).val, by omega⟩)) =
        Matrix.reindex σ σ (Matrix.of fun a b : Fin k ↦
          fderiv ℝ (fun u ↦ euclidOrderedIntegrals e hd m freq u ⟨a.val, by omega⟩)
            (euclidWitnessPoint e hd) (euclidTestDir e ⟨b.val, by omega⟩)) := by
      ext c₁ c₂
      have hcomp : (fun u ↦ G u c₁) =
          fun u ↦ euclidOrderedIntegrals e hd m freq u ⟨(σ.symm c₁).val, by omega⟩ := by
        ext u
        simpa only [Equiv.apply_symm_apply] using hGσ u (σ.symm c₁)
      simp [hcomp]
    rw [hmat, Matrix.det_reindex_self]
    exact det_prefix_euclid_jacobian_ne_zero e hd hm freq hk

private noncomputable def equivAnchored {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    Fin (Fintype.card ι) ≃ ι :=
  let e₀ := (Fintype.equivFin ι).symm
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  e₀.trans (Equiv.swap (e₀ ⟨0, hd⟩) i₀)

private lemma equivAnchored_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    equivAnchored i₀ ⟨0, Fintype.card_pos_iff.mpr ⟨i₀⟩⟩ = i₀ := by
  simp [equivAnchored]

private noncomputable def equivAnchoredFirstPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i₀ i₁ : ι} (hi : i₀ ≠ i₁) : Fin (Fintype.card ι) ≃ ι :=
  let e := equivAnchored i₀
  have hd2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨i₀, i₁, hi⟩
  (Equiv.swap ⟨1, by omega⟩ (e.symm i₁)).trans e

private lemma equivAnchoredFirstPair_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i₀ i₁ : ι} (hi : i₀ ≠ i₁) :
    equivAnchoredFirstPair hi ⟨0, Fintype.card_pos_iff.mpr ⟨i₀⟩⟩ = i₀ := by
  let e := equivAnchored i₀
  have hd2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨i₀, i₁, hi⟩
  have hne0 : (⟨1, by omega⟩ : Fin (Fintype.card ι)) ≠
      ⟨0, Fintype.card_pos_iff.mpr ⟨i₀⟩⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hne1 : e.symm i₁ ≠ ⟨0, Fintype.card_pos_iff.mpr ⟨i₀⟩⟩ := by
    intro h
    apply hi
    calc i₀ = e ⟨0, Fintype.card_pos_iff.mpr ⟨i₀⟩⟩ := (equivAnchored_zero i₀).symm
      _ = e (e.symm i₁) := by rw [h]
      _ = i₁ := e.apply_symm_apply i₁
  change e ((Equiv.swap ⟨1, by omega⟩ (e.symm i₁)) ⟨0, Fintype.card_pos_iff.mpr ⟨i₀⟩⟩) = i₀
  rw [Equiv.swap_apply_of_ne_of_ne hne0.symm hne1.symm]
  exact equivAnchored_zero i₀

private lemma equivAnchoredFirstPair_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i₀ i₁ : ι} (hi : i₀ ≠ i₁) :
    equivAnchoredFirstPair hi
      ⟨1, by have := Fintype.one_lt_card_iff.mpr ⟨i₀, i₁, hi⟩; omega⟩ = i₁ := by
  simp [equivAnchoredFirstPair]

private noncomputable def equivAnchoredLastPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i₀ i₁ : ι} (hi : i₀ ≠ i₁) : Fin (Fintype.card ι) ≃ ι :=
  let e := equivAnchored i₀
  have hd2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨i₀, i₁, hi⟩
  (Equiv.swap ⟨Fintype.card ι - 1, by omega⟩ (e.symm i₁)).trans e

private lemma equivAnchoredLastPair_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i₀ i₁ : ι} (hi : i₀ ≠ i₁) :
    equivAnchoredLastPair hi ⟨0, Fintype.card_pos_iff.mpr ⟨i₀⟩⟩ = i₀ := by
  let e := equivAnchored i₀
  have hd2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨i₀, i₁, hi⟩
  have hne0 : (⟨Fintype.card ι - 1, by omega⟩ : Fin (Fintype.card ι)) ≠
      ⟨0, Fintype.card_pos_iff.mpr ⟨i₀⟩⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hne1 : e.symm i₁ ≠ ⟨0, Fintype.card_pos_iff.mpr ⟨i₀⟩⟩ := by
    intro h
    apply hi
    calc i₀ = e ⟨0, Fintype.card_pos_iff.mpr ⟨i₀⟩⟩ := (equivAnchored_zero i₀).symm
      _ = e (e.symm i₁) := by rw [h]
      _ = i₁ := e.apply_symm_apply i₁
  change e ((Equiv.swap ⟨Fintype.card ι - 1, by omega⟩ (e.symm i₁))
    ⟨0, Fintype.card_pos_iff.mpr ⟨i₀⟩⟩) = i₀
  rw [Equiv.swap_apply_of_ne_of_ne hne0.symm hne1.symm]
  exact equivAnchored_zero i₀

private lemma equivAnchoredLastPair_last {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i₀ i₁ : ι} (hi : i₀ ≠ i₁) :
    equivAnchoredLastPair hi
      ⟨Fintype.card ι - 1, by
        have := Fintype.one_lt_card_iff.mpr ⟨i₀, i₁, hi⟩; omega⟩ = i₁ := by
  simp [equivAnchoredLastPair]

private def minimalIndexEquiv {ι : Type*} [Fintype ι] (e : Fin (Fintype.card ι) ≃ ι) :
    Fin (Fintype.card ι + 1) ≃ (ι ⊕ Unit) where
  toFun a :=
    if ha : a.val < Fintype.card ι then .inl (e ⟨a.val, ha⟩) else .inr ()
  invFun
    | .inl i => ⟨(e.symm i).val, by omega⟩
    | .inr () => ⟨Fintype.card ι, by omega⟩
  left_inv a := by
    by_cases ha : a.val < Fintype.card ι
    · simp [ha]
    · simp only [ha, ↓reduceDIte]
      ext; dsimp; omega
  right_inv
    | .inl i => by simp
    | .inr () => by simp

private def quasiMaximalIndexEquiv {ι : Type*} [Fintype ι] {i₀ i₁ : ι}
    (hcard : 3 ≤ Fintype.card ι) (e : Fin (Fintype.card ι) ≃ ι)
    (he0 : e ⟨0, by omega⟩ = i₀) (he1 : e ⟨Fintype.card ι - 1, by omega⟩ = i₁) :
    Fin (2 * Fintype.card ι - 2) ≃ (ι ⊕ {j : ι // j ≠ i₀ ∧ j ≠ i₁}) where
  toFun a :=
    if ha : a.val < Fintype.card ι then
      .inl (e ⟨a.val, ha⟩)
    else
      .inr ⟨e ⟨a.val - Fintype.card ι + 1, by omega⟩,
        ⟨fun h ↦ by
          rw [← he0] at h
          have := congrArg Fin.val (e.injective h); dsimp at this; omega,
         fun h ↦ by
          rw [← he1] at h
          have := congrArg Fin.val (e.injective h); dsimp at this; omega⟩⟩
  invFun
    | .inl i => ⟨(e.symm i).val, by omega⟩
    | .inr j => ⟨Fintype.card ι + (e.symm j.val).val - 1, by
        have hne0 : (e.symm j.val).val ≠ 0 := by
          intro h0; apply j.property.left
          have hfin : e.symm j.val = ⟨0, by omega⟩ := Fin.ext h0
          calc j.val = e (e.symm j.val) := (e.apply_symm_apply j.val).symm
            _ = e ⟨0, by omega⟩ := by rw [hfin]
            _ = i₀ := he0
        have hne1 : (e.symm j.val).val ≠ Fintype.card ι - 1 := by
          intro h1; apply j.property.right
          have hfin : e.symm j.val = ⟨Fintype.card ι - 1, by omega⟩ := Fin.ext h1
          calc j.val = e (e.symm j.val) := (e.apply_symm_apply j.val).symm
            _ = e ⟨Fintype.card ι - 1, by omega⟩ := by rw [hfin]
            _ = i₁ := he1
        omega⟩
  left_inv a := by
    by_cases ha : a.val < Fintype.card ι
    · simp [ha]
    · simp only [ha, ↓reduceDIte, Equiv.symm_apply_apply]
      ext; dsimp; omega
  right_inv
    | .inl i => by simp
    | .inr ⟨j, hj0, hj1⟩ => by
      have hne0 : (e.symm j).val ≠ 0 := by
        intro h0; apply hj0
        have hfin : e.symm j = ⟨0, by omega⟩ := Fin.ext h0
        calc j = e (e.symm j) := (e.apply_symm_apply j).symm
          _ = e ⟨0, by omega⟩ := by rw [hfin]
          _ = i₀ := he0
      have hnotlt : ¬ Fintype.card ι + (e.symm j).val - 1 < Fintype.card ι := by omega
      simp only [hnotlt, ↓reduceDIte]
      congr 1
      apply Subtype.ext
      have hidx : (⟨Fintype.card ι + (e.symm j).val - 1 - Fintype.card ι + 1, by omega⟩ :
          Fin (Fintype.card ι)) = e.symm j := by
        ext; dsimp; omega
      simp [hidx]

private def maximalIndexEquiv {ι : Type*} [Fintype ι] (i₀ : ι)
    (e : Fin (Fintype.card ι) ≃ ι) (he0 : e ⟨0, Fintype.card_pos_iff.mpr ⟨i₀⟩⟩ = i₀) :
    Fin (2 * Fintype.card ι - 1) ≃ (ι ⊕ {j : ι // j ≠ i₀}) where
  toFun a :=
    if ha : a.val < Fintype.card ι then
      .inl (e ⟨a.val, ha⟩)
    else
      .inr ⟨e ⟨a.val - Fintype.card ι + 1, by omega⟩, by
        intro h
        rw [← he0] at h
        have := congrArg Fin.val (e.injective h)
        dsimp at this
        omega⟩
  invFun
    | .inl i => ⟨(e.symm i).val, by omega⟩
    | .inr j => ⟨Fintype.card ι + (e.symm j.val).val - 1, by
        have hne : (e.symm j.val).val ≠ 0 := by
          intro h0
          apply j.property
          have hfin : e.symm j.val = ⟨0, Fintype.card_pos_iff.mpr ⟨i₀⟩⟩ := Fin.ext h0
          calc j.val = e (e.symm j.val) := (e.apply_symm_apply j.val).symm
            _ = e ⟨0, Fintype.card_pos_iff.mpr ⟨i₀⟩⟩ := by rw [hfin]
            _ = i₀ := he0
        omega⟩
  left_inv a := by
    by_cases ha : a.val < Fintype.card ι
    · simp [ha]
    · simp only [ha, ↓reduceDIte, Equiv.symm_apply_apply]
      ext; dsimp; omega
  right_inv
    | .inl i => by simp
    | .inr ⟨j, hj⟩ => by
      have hne : (e.symm j).val ≠ 0 := by
        intro h0
        apply hj
        have hfin : e.symm j = ⟨0, Fintype.card_pos_iff.mpr ⟨i₀⟩⟩ := Fin.ext h0
        calc j = e (e.symm j) := (e.apply_symm_apply j).symm
          _ = e ⟨0, Fintype.card_pos_iff.mpr ⟨i₀⟩⟩ := by rw [hfin]
          _ = i₀ := he0
      have hnotlt : ¬ Fintype.card ι + (e.symm j).val - 1 < Fintype.card ι := by omega
      simp only [hnotlt, ↓reduceDIte]
      congr 1
      apply Subtype.ext
      have hidx : (⟨Fintype.card ι + (e.symm j).val - 1 - Fintype.card ι + 1, by omega⟩ :
          Fin (Fintype.card ι)) = e.symm j := by
        ext; dsimp; omega
      simp [hidx]

private lemma isIntegrableSystem_euclideanOscillator_reindex {ι : Type*} [Fintype ι]
    (e : Fin (Fintype.card ι) ≃ ι) (hd : 1 ≤ Fintype.card ι)
    {m : ℝ} (hm : m ≠ 0) (freq : ℝ) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).constSmooth.IsIntegrableSystem
      (fun x (a : Fin (Fintype.card ι)) ↦
        euclideanFradkinTensor m freq (e a) (e a) x) := by
  classical
  have hcd : ContDiff ℝ ∞
      (fun x (a : Fin (Fintype.card ι)) ↦
        euclideanFradkinTensor m freq (e a) (e a) x) :=
    contDiff_pi.2 fun a ↦ contDiff_euclid_fradkin_diag m freq (e a)
  refine
    { contMDiff := contMDiff_iff_contDiff.2 hcd
      poissonBracket_eq_zero := fun a b x ↦ by
        rw [TauCeti.SymplecticForm.poissonBracket_constSmooth]
        exact poissonBracket_euclideanFradkinTensor_diag hm freq (e a) (e b) x
      dense_setOf_isRegularPoint :=
        dense_isRegularPoint_of_reindex_prefix (k := Fintype.card ι) e hd hm freq (by omega)
          hcd (Equiv.refl _) fun u a ↦ by
            simp [euclidOrderedIntegrals, a.isLt]
      two_mul_card_eq_finrank := by simp [two_mul] }

/-- **Liouville complete integrability of the isotropic harmonic oscillator on `EuclideanPhase ι`**:
for any nonempty finite index type `ι` and `m ≠ 0`, the `|ι|` diagonal Fradkin–Demkov integrals
`euclideanOscillatorCommuting` form a completely integrable Hamiltonian system. -/
public theorem isIntegrableSystem_euclideanOscillator {ι : Type*} [Fintype ι] [Nonempty ι]
    {m : ℝ} (hm : m ≠ 0) (freq : ℝ) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).constSmooth.IsIntegrableSystem
      (euclideanOscillatorCommuting m freq) := by
  classical
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hcd : ContDiff ℝ ∞ (euclideanOscillatorCommuting (𝕜 := ℝ) (ι := ι) m freq) :=
    contDiff_pi.2 fun i ↦ contDiff_euclid_fradkin_diag m freq i
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine
    { contMDiff := contMDiff_iff_contDiff.2 hcd
      poissonBracket_eq_zero := fun i j x ↦ by
        rw [TauCeti.SymplecticForm.poissonBracket_constSmooth]
        exact poissonBracket_euclideanFradkinTensor_diag hm freq i j x
      dense_setOf_isRegularPoint :=
        dense_isRegularPoint_of_reindex_prefix (k := Fintype.card ι) e hd hm freq
          (by omega) hcd e fun u a ↦ by
          simp [euclideanOscillatorCommuting, euclidOrderedIntegrals, a.isLt]
      two_mul_card_eq_finrank := by simp [two_mul] }

/-- **Minimal superintegrability of the `(|ι| + 1)`-integral isotropic oscillator family**:
for any finite index type `ι`, distinct indices `i₀ ≠ i₁` (so `2 ≤ Fintype.card ι`), and `m ≠ 0`,
`euclideanOscillatorMinimalIntegrals i₀ i₁ m freq` is minimally superintegrable for
`isotropicOscillatorHamiltonian m freq`. -/
public theorem isMinimalSuperintegrableSystem_euclideanOscillator {ι : Type*} [Fintype ι]
    {i₀ i₁ : ι} (hi : i₀ ≠ i₁) {m : ℝ} (hm : m ≠ 0) (freq : ℝ) :
    IsMinimalSuperintegrableSystem
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).constSmooth
      (isotropicOscillatorHamiltonian m freq)
      (euclideanOscillatorMinimalIntegrals i₀ i₁ m freq) := by
  classical
  rw [isMinimalSuperintegrableSystem_iff]
  have hd2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨i₀, i₁, hi⟩
  have hd : 1 ≤ Fintype.card ι := by omega
  have hcd : ContDiff ℝ ∞ (euclideanOscillatorMinimalIntegrals (𝕜 := ℝ) i₀ i₁ m freq) := by
    refine contDiff_pi.2 fun a ↦ ?_
    rcases a with i | ⟨⟩
    · exact contDiff_euclid_fradkin_diag m freq i
    · exact contDiff_euclid_ang_mom i₀ i₁
  let e := equivAnchoredFirstPair hi
  have he0 : e ⟨0, hd⟩ = i₀ := equivAnchoredFirstPair_zero hi
  have he1 : e ⟨1, by omega⟩ = i₁ := equivAnchoredFirstPair_one hi
  let σ := minimalIndexEquiv e
  refine ⟨⟨contMDiff_iff_contDiff.2 hcd,
      fun a ↦ (TauCeti.SmoothTwoForm.isFirstIntegral_iff).2 fun x ↦ ?_,
      ?_, ⟨Fintype.card ι, ⟨fun a ↦ .inl (e a), fun a b h ↦ e.injective (Sum.inl.inj h)⟩,
        ?_, ?_⟩⟩, ?_, ?_⟩
  · rw [TauCeti.SymplecticForm.poissonBracket_constSmooth]
    rcases a with i | ⟨⟩
    · exact poissonBracket_euclideanFradkinTensor_hamiltonian m freq i i x
    · exact poissonBracket_euclideanAngularMomentum_hamiltonian m freq i₀ i₁ x
  · refine dense_isRegularPoint_of_reindex_prefix (k := Fintype.card ι + 1)
      e hd hm freq (by omega) hcd σ fun u a ↦ ?_
    by_cases ha : a.val < Fintype.card ι
    · simp [σ, minimalIndexEquiv, euclideanOscillatorMinimalIntegrals, euclidOrderedIntegrals, ha]
    · have ha_eq : a.val - Fintype.card ι + 1 = 1 := by omega
      simp only [σ, minimalIndexEquiv, euclideanOscillatorMinimalIntegrals, euclidOrderedIntegrals,
        ha, ↓reduceDIte, Equiv.coe_fn_mk]
      rw [he0]
      have hidx : (⟨a.val - Fintype.card ι + 1, by omega⟩ : Fin (Fintype.card ι)) =
          ⟨1, by omega⟩ := Fin.ext ha_eq
      rw [hidx, he1]
  · exact isIntegrableSystem_euclideanOscillator_reindex e hd hm freq
  · simp
  · simp; omega
  · simp; omega

/-- **Quasi-maximal superintegrability of the `(2|ι| - 2)`-integral isotropic oscillator family**:
for any finite index type `ι` with `3 ≤ Fintype.card ι`, distinct indices `i₀ ≠ i₁`, and `m ≠ 0`,
`euclideanOscillatorQuasiMaximalIntegrals i₀ i₁ m freq` is quasi-maximally superintegrable for
`isotropicOscillatorHamiltonian m freq`. -/
public theorem isQuasiMaximalSuperintegrableSystem_euclideanOscillator {ι : Type*} [Fintype ι]
    [DecidableEq ι] {i₀ i₁ : ι} (hi : i₀ ≠ i₁) (hcard : 3 ≤ Fintype.card ι)
    {m : ℝ} (hm : m ≠ 0) (freq : ℝ) :
    IsQuasiMaximalSuperintegrableSystem
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).constSmooth
      (isotropicOscillatorHamiltonian m freq)
      (euclideanOscillatorQuasiMaximalIntegrals i₀ i₁ m freq) := by
  rw [isQuasiMaximalSuperintegrableSystem_iff]
  have hd : 1 ≤ Fintype.card ι := by omega
  have hcd : ContDiff ℝ ∞ (euclideanOscillatorQuasiMaximalIntegrals (𝕜 := ℝ) i₀ i₁ m freq) := by
    refine contDiff_pi.2 fun a ↦ ?_
    rcases a with i | j
    · exact contDiff_euclid_fradkin_diag m freq i
    · exact contDiff_euclid_ang_mom i₀ j.val
  let e := equivAnchoredLastPair hi
  have he0 : e ⟨0, hd⟩ = i₀ := equivAnchoredLastPair_zero hi
  have he1 : e ⟨Fintype.card ι - 1, by omega⟩ = i₁ := equivAnchoredLastPair_last hi
  let σ := quasiMaximalIndexEquiv hcard e he0 he1
  have hcard_sub : Fintype.card {j : ι // j ≠ i₀ ∧ j ≠ i₁} = Fintype.card ι - 2 := by
    have hset : Finset.univ.filter (fun j : ι ↦ j ≠ i₀ ∧ j ≠ i₁) =
        (Finset.univ.erase i₀).erase i₁ := by
      ext j
      simp [and_comm]
    rw [Fintype.card_subtype, hset,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ i₁⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
    omega
  refine ⟨⟨contMDiff_iff_contDiff.2 hcd,
      fun a ↦ (TauCeti.SmoothTwoForm.isFirstIntegral_iff).2 fun x ↦ ?_,
      ?_, ⟨Fintype.card ι, ⟨fun a ↦ .inl (e a), fun a b h ↦ e.injective (Sum.inl.inj h)⟩,
        ?_, ?_⟩⟩, ?_⟩
  · rw [TauCeti.SymplecticForm.poissonBracket_constSmooth]
    rcases a with i | j
    · exact poissonBracket_euclideanFradkinTensor_hamiltonian m freq i i x
    · exact poissonBracket_euclideanAngularMomentum_hamiltonian m freq i₀ j.val x
  · refine dense_isRegularPoint_of_reindex_prefix (k := 2 * Fintype.card ι - 2)
      e hd hm freq (by omega) hcd σ fun u a ↦ ?_
    by_cases ha : a.val < Fintype.card ι
    · simp [σ, quasiMaximalIndexEquiv, euclideanOscillatorQuasiMaximalIntegrals,
        euclidOrderedIntegrals, ha]
    · simp only [σ, quasiMaximalIndexEquiv, euclideanOscillatorQuasiMaximalIntegrals,
        euclidOrderedIntegrals, ha, ↓reduceDIte, Equiv.coe_fn_mk]
      rw [he0]
  · exact isIntegrableSystem_euclideanOscillator_reindex e hd hm freq
  · simp [hcard_sub]; omega
  · simp [hcard_sub]; omega

/-- **Maximal superintegrability of the isotropic harmonic oscillator on `EuclideanPhase ι`**:
for any nontrivial finite index type `ι` (`2 ≤ Fintype.card ι`), anchor `i₀ : ι`, and `m ≠ 0`,
`euclideanOscillatorIntegrals i₀ m freq` is maximally superintegrable for
`isotropicOscillatorHamiltonian m freq`. -/
public theorem isMaximalSuperintegrableSystem_euclideanOscillator {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nontrivial ι] (i₀ : ι) {m : ℝ} (hm : m ≠ 0) (freq : ℝ) :
    IsMaximalSuperintegrableSystem
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).constSmooth
      (isotropicOscillatorHamiltonian m freq)
      (euclideanOscillatorIntegrals i₀ m freq) := by
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have h2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hcd : ContDiff ℝ ∞ (euclideanOscillatorIntegrals (𝕜 := ℝ) i₀ m freq) := by
    refine contDiff_pi.2 fun a ↦ ?_
    rcases a with i | j
    · exact contDiff_euclid_fradkin_diag m freq i
    · exact contDiff_euclid_ang_mom i₀ j.val
  let e := equivAnchored i₀
  have he0 : e ⟨0, hd⟩ = i₀ := equivAnchored_zero i₀
  let σ := maximalIndexEquiv i₀ e he0
  have hcard_sub : Fintype.card {j : ι // j ≠ i₀} = Fintype.card ι - 1 := by
    simp [Fintype.card_subtype_compl]
  refine ⟨⟨contMDiff_iff_contDiff.2 hcd,
      fun a ↦ (TauCeti.SmoothTwoForm.isFirstIntegral_iff).2 fun x ↦ ?_,
      ?_, ⟨Fintype.card ι, ⟨fun a ↦ .inl (e a), fun a b h ↦ e.injective (Sum.inl.inj h)⟩,
        ?_, ?_⟩⟩, ?_⟩
  · rw [TauCeti.SymplecticForm.poissonBracket_constSmooth]
    rcases a with i | j
    · exact poissonBracket_euclideanFradkinTensor_hamiltonian m freq i i x
    · exact poissonBracket_euclideanAngularMomentum_hamiltonian m freq i₀ j.val x
  · refine dense_isRegularPoint_of_reindex_prefix (k := 2 * Fintype.card ι - 1)
      e hd hm freq (le_refl _) hcd σ fun u a ↦ ?_
    by_cases ha : a.val < Fintype.card ι
    · simp [σ, maximalIndexEquiv, euclideanOscillatorIntegrals, euclidOrderedIntegrals, ha]
    · simp only [σ, maximalIndexEquiv, euclideanOscillatorIntegrals, euclidOrderedIntegrals, ha,
        ↓reduceDIte, Equiv.coe_fn_mk]
      rw [he0]
  · exact isIntegrableSystem_euclideanOscillator_reindex e hd hm freq
  · simp [hcard_sub]; omega
  · simp [hcard_sub]; omega

end EuclideanIsoOscillator

end PaperLib.Dynamics
