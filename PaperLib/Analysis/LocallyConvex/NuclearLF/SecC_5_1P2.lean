/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P2.PartialDiff
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P2.WeakBidual
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Vector-Valued Weak, Continuous, Directional, and Gateaux Differentiability in `(E')*`

Let `E` be a Hausdorff locally convex topological `ℂ`-vector space, `k` a real or complex field
(`[RCLike k]` equipped with `[NormedAlgebra k ℂ]`, covering both `k = ℝ` and `k = ℂ` with their
Euclidean topology), `d : ℕ`, `Ω ⊆ EuclideanSpace k (Fin d)` an open subset, and
`f : EuclideanSpace k (Fin d) → E`.

Working inside the weak completion `WeakAlgebraicBidual ℂ E` (`(E')*` with the weak topology
`σ((E')*, E')`), this module formalizes and connects the notions of:
- **Weak differentiability** (`IsWeaklyDifferentiableOn`): for every `φ ∈ StrongDual ℂ E`, the
  scalar function `ξ ↦ φ (f ξ)` is `k`-differentiable on `Ω`, producing a canonical weak
  differential `weakDifferential k f : EuclideanSpace k (Fin d) → EuclideanSpace k (Fin d) →
  WeakAlgebraicBidual ℂ E` with `weakDifferential k f ξ₁ ξ₂ φ = fderiv k (fun ξ ↦ φ (f ξ)) ξ₁ ξ₂`.
- **Continuous differentiability within `(E')*`** (`IsContDiffInBidualOn`): there exists a map
  `D : EuclideanSpace k (Fin d) → EuclideanSpace k (Fin d) → WeakAlgebraicBidual ℂ E` that is
  `k`-linear and continuous in the second variable, continuous in the first variable on `Ω`, and
  satisfies the Fréchet quotient limit
  `‖ξ - ξ₁‖⁻¹ • (ι_E (f ξ) - ι_E (f ξ₁) - D ξ₁ (ξ - ξ₁)) → 0` in `σ((E')*, E')` as `ξ → ξ₁`,
  `ξ ≠ ξ₁`.
- **Directional weak differentiability** (`IsWeaklyDirectionalDiffOn`) and **Gateaux
  differentiability within `(E')*`** (`IsGateauxDiffInBidualOn`).

## Main declarations

- `WeakDiff.IsWeaklyDifferentiableAt`, `WeakDiff.IsWeaklyDifferentiableOn`,
  `WeakDiff.weakDifferential`, `WeakDiff.weakDifferential_apply`,
  `WeakDiff.weakDifferentialCLM`: weak differentiability and the canonical weak differential
  `Df : k^d × k^d → (E')*`.
- `WeakDiff.HasWeakDirectionalDerivAt`, `WeakDiff.IsWeaklyDirectionalDiffAt`,
  `WeakDiff.IsWeaklyDirectionalDiffOn`, `WeakDiff.weakDirectionalDeriv`,
  `WeakDiff.weakDirectionalDeriv_apply`: directional weak differentiability along a vector
  `v ∈ k^d` (and coordinate basis vectors `e_i`).
- `WeakDiff.HasBidualDerivAt`, `WeakDiff.IsContDiffInBidualOn`,
  `WeakDiff.HasGateauxDerivInBidualAt`, `WeakDiff.IsGateauxDiffInBidualOn`: Fréchet-type
  continuous differentiability and Gateaux differentiability within `(E')*`.
- `WeakDiff.weakDiff_continuous_iff_isContDiffInBidualOn`: **equivalence of weak differentiability
  with jointly continuous `Df` and continuous differentiability within `(E')*`**, together with
  uniqueness `weakDifferential_eq_of_hasBidualDerivAt` and implied Gateaux differentiability
  `IsContDiffInBidualOn.isGateauxDiffInBidualOn`.
- `WeakDiff.weakDiff_continuous_iff_forall_coord`: **coordinate partial-derivative
  characterization**, proving that weak differentiability with jointly continuous `Df` on `Ω` is
  equivalent to weak differentiability in every coordinate direction `e_i` with continuous
  `(E')*`-valued partial derivatives, together with the coordinate expansion
  `weakDifferential_eq_sum_coord`.
- `WeakDiff.HasGateauxDerivInBidualAt.hasWeakDirectionalDerivAt`,
  `WeakDiff.IsGateauxDiffInBidualOn.isWeaklyDirectionalDiffOn`,
  `WeakDiff.IsGateauxDiffInBidualOn.isWeaklyDirectionalDiffOn_coord`: Gateaux differentiability
  within `(E')*` implies weak differentiability in every direction `v` and every coordinate
  direction `e_i`.
- `WeakDiff.realGateaux_not_complexGateaux_conj_witness`,
  `WeakDiff.locallyConvex_nontrivial_witness`: concrete non-vacuity and separation witnesses
  (real vs. complex Gateaux differentiability via complex conjugation, and a nontrivial locally
  convex space witness).

## Source correspondence

Foundational theory of vector-valued continuous, weak, directional, and Gateaux differentiability
on open subsets of `k^d` (`k = ℝ, ℂ`) with derivatives in the weak algebraic bidual `(E')*`
equipped with `σ((E')*, E')`:
- Definition of weak differentiability, continuous differentiability within `(E')*`, directional
  weak differentiability, and Gateaux differentiability within `(E')*`.
- Equivalence of vector-valued differentiability conditions
  (`weakDiff_continuous_iff_isContDiffInBidualOn`).
- Partial-derivative characterization of continuous weak differentiability
  (`weakDiff_continuous_iff_forall_coord`, `weakDifferential_eq_sum_coord`).
- Implication from Gateaux differentiability within `(E')*` to coordinate directional weak
  differentiability (`IsGateauxDiffInBidualOn.isWeaklyDirectionalDiffOn_coord`).
- Concrete remarks and witnesses (`realGateaux_not_complexGateaux_conj_witness`,
  `locallyConvex_nontrivial_witness`).
-/

@[expose] public section

open Filter Set Topology WeakAlgebraicBidual
open scoped ComplexConjugate

namespace WeakDiff

section BasicDefs

variable (k : Type*) [RCLike k] [NormedAlgebra k ℂ]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
variable {d : ℕ}

/-- A function `f : EuclideanSpace k (Fin d) → E` is weakly `k`-differentiable at `ξ₁` if every
scalar composition `ξ ↦ φ (f ξ)` (`φ ∈ StrongDual ℂ E`) is `k`-differentiable at `ξ₁`. -/
def IsWeaklyDifferentiableAt (f : EuclideanSpace k (Fin d) → E)
    (ξ₁ : EuclideanSpace k (Fin d)) : Prop :=
  ∀ φ : StrongDual ℂ E, DifferentiableAt k (fun ξ ↦ φ (f ξ)) ξ₁

/-- A function `f : EuclideanSpace k (Fin d) → E` is weakly `k`-differentiable on `Ω` if every
scalar composition `ξ ↦ φ (f ξ)` (`φ ∈ StrongDual ℂ E`) is `k`-differentiable on `Ω`. -/
def IsWeaklyDifferentiableOn (f : EuclideanSpace k (Fin d) → E)
    (Ω : Set (EuclideanSpace k (Fin d))) : Prop :=
  ∀ φ : StrongDual ℂ E, DifferentiableOn k (fun ξ ↦ φ (f ξ)) Ω

/-- On an open set `Ω`, weak differentiability on `Ω` is equivalent to pointwise weak
differentiability at every `ξ₁ ∈ Ω`. -/
theorem isWeaklyDifferentiableOn_iff_forall_at {f : EuclideanSpace k (Fin d) → E}
    {Ω : Set (EuclideanSpace k (Fin d))} (hΩ : IsOpen Ω) :
    IsWeaklyDifferentiableOn k f Ω ↔ ∀ ξ₁ ∈ Ω, IsWeaklyDifferentiableAt k f ξ₁ := by
  constructor
  · intro hf ξ₁ hξ₁ φ
    exact (hf φ ξ₁ hξ₁).differentiableAt (hΩ.mem_nhds hξ₁)
  · intro hf φ ξ₁ hξ₁
    exact (hf ξ₁ hξ₁ φ).differentiableWithinAt

/-- Multiplication by a fixed complex scalar `c : ℂ` as a `k`-continuous linear map `ℂ →L[k] ℂ`. -/
private noncomputable def mulCLM (c : ℂ) : ℂ →L[k] ℂ where
  toLinearMap :=
    { toFun := fun z ↦ c * z
      map_add' := fun z w ↦ mul_add c z w
      map_smul' := fun r z ↦ by
        simp [Algebra.smul_def, mul_left_comm] }
  cont := continuous_const.mul continuous_id

/-- The canonical weak differential `Df(ξ₁, ξ₂) ∈ (E')*` of a function
`f : EuclideanSpace k (Fin d) → E`, defined when `f` is weakly differentiable at `ξ₁` by
`φ ↦ fderiv k (fun ξ ↦ φ (f ξ)) ξ₁ ξ₂` (and `0` otherwise). -/
noncomputable def weakDifferential (f : EuclideanSpace k (Fin d) → E)
    (ξ₁ ξ₂ : EuclideanSpace k (Fin d)) : WeakAlgebraicBidual ℂ E := by
  classical
  exact if h : IsWeaklyDifferentiableAt k f ξ₁ then
    WeakAlgebraicBidual.toDual.symm
      { toFun := fun φ : StrongDual ℂ E ↦ fderiv k (fun ξ ↦ φ (f ξ)) ξ₁ ξ₂
        map_add' := fun φ ψ ↦ by
          have hφ := (h φ).hasFDerivAt
          have hψ := (h ψ).hasFDerivAt
          have hsum : HasFDerivAt (fun ξ ↦ (φ + ψ) (f ξ))
              (fderiv k (fun ξ ↦ φ (f ξ)) ξ₁ + fderiv k (fun ξ ↦ ψ (f ξ)) ξ₁) ξ₁ :=
            hφ.add hψ
          exact congrArg (fun L : EuclideanSpace k (Fin d) →L[k] ℂ ↦ L ξ₂) hsum.fderiv
        map_smul' := fun c φ ↦ by
          have hφ := (h φ).hasFDerivAt
          have hc : HasFDerivAt (fun z : ℂ ↦ c * z) (mulCLM k c) (φ (f ξ₁)) :=
            (mulCLM k c).hasFDerivAt
          have hsmul : HasFDerivAt (fun ξ ↦ (c • φ) (f ξ))
              ((mulCLM k c).comp (fderiv k (fun ξ ↦ φ (f ξ)) ξ₁)) ξ₁ :=
            hc.comp ξ₁ hφ
          have heq := congrArg (fun L : EuclideanSpace k (Fin d) →L[k] ℂ ↦ L ξ₂) hsmul.fderiv
          simpa only [ContinuousLinearMap.comp_apply, mulCLM, ContinuousLinearMap.coe_mk',
            LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, smul_eq_mul] using heq }
  else 0

/-- Definitional evaluation formula for `weakDifferential` at a point of weak differentiability. -/
@[simp]
theorem weakDifferential_apply {f : EuclideanSpace k (Fin d) → E}
    {ξ₁ : EuclideanSpace k (Fin d)} (hf : IsWeaklyDifferentiableAt k f ξ₁)
    (ξ₂ : EuclideanSpace k (Fin d)) (φ : StrongDual ℂ E) :
    weakDifferential k f ξ₁ ξ₂ φ = fderiv k (fun ξ ↦ φ (f ξ)) ξ₁ ξ₂ := by
  classical
  unfold weakDifferential
  rw [dite_eq_left_of_eq_true (eq_true hf)]
  rfl

/-- At a point of weak differentiability, `ξ₂ ↦ weakDifferential k f ξ₁ ξ₂` is additive. -/
theorem weakDifferential_map_add {f : EuclideanSpace k (Fin d) → E}
    {ξ₁ : EuclideanSpace k (Fin d)} (hf : IsWeaklyDifferentiableAt k f ξ₁)
    (u v : EuclideanSpace k (Fin d)) :
    weakDifferential k f ξ₁ (u + v) =
      weakDifferential k f ξ₁ u + weakDifferential k f ξ₁ v := by
  ext φ
  simp [hf, map_add]

/-- At a point of weak differentiability, `ξ₂ ↦ weakDifferential k f ξ₁ ξ₂` is `k`-homogeneous. -/
theorem weakDifferential_map_smul {f : EuclideanSpace k (Fin d) → E}
    {ξ₁ : EuclideanSpace k (Fin d)} (hf : IsWeaklyDifferentiableAt k f ξ₁)
    (c : k) (v : EuclideanSpace k (Fin d)) :
    weakDifferential k f ξ₁ (c • v) = c • weakDifferential k f ξ₁ v := by
  ext φ
  simp [hf, map_smul]

/-- At a point of weak differentiability, `ξ₂ ↦ weakDifferential k f ξ₁ ξ₂` is continuous into
`WeakAlgebraicBidual ℂ E`. -/
theorem continuous_weakDifferential_snd {f : EuclideanSpace k (Fin d) → E}
    {ξ₁ : EuclideanSpace k (Fin d)} (hf : IsWeaklyDifferentiableAt k f ξ₁) :
    Continuous (fun ξ₂ : EuclideanSpace k (Fin d) ↦ weakDifferential k f ξ₁ ξ₂) := by
  rw [WeakAlgebraicBidual.continuous_iff_forall_eval]
  intro φ
  have heq : (fun ξ₂ ↦ weakDifferential k f ξ₁ ξ₂ φ) =
      fun ξ₂ ↦ fderiv k (fun ξ ↦ φ (f ξ)) ξ₁ ξ₂ := by
    funext ξ₂
    exact weakDifferential_apply k hf ξ₂ φ
  rw [heq]
  exact (fderiv k (fun ξ ↦ φ (f ξ)) ξ₁).continuous

/-- `f` has weak directional derivative `Λ ∈ (E')*` at `ξ₁` along direction `v ∈ k^d` if every
scalar function `φ ∘ f` has directional derivative `Λ φ` at `ξ₁` along `v`. -/
def HasWeakDirectionalDerivAt (f : EuclideanSpace k (Fin d) → E)
    (Λ : WeakAlgebraicBidual ℂ E) (ξ₁ v : EuclideanSpace k (Fin d)) : Prop :=
  ∀ φ : StrongDual ℂ E, HasLineDerivAt k (fun ξ ↦ φ (f ξ)) (Λ φ) ξ₁ v

/-- `f` is weakly differentiable in direction `v` at `ξ₁` if every scalar composition `φ ∘ f` is
`k`-line-differentiable at `ξ₁` along `v`. -/
def IsWeaklyDirectionalDiffAt (f : EuclideanSpace k (Fin d) → E)
    (ξ₁ v : EuclideanSpace k (Fin d)) : Prop :=
  ∀ φ : StrongDual ℂ E, LineDifferentiableAt k (fun ξ ↦ φ (f ξ)) ξ₁ v

/-- `f` is weakly differentiable in direction `v` on `Ω` if it is weakly differentiable in
direction `v` at every `ξ₁ ∈ Ω`. -/
def IsWeaklyDirectionalDiffOn (f : EuclideanSpace k (Fin d) → E)
    (Ω : Set (EuclideanSpace k (Fin d))) (v : EuclideanSpace k (Fin d)) : Prop :=
  ∀ ξ₁ ∈ Ω, IsWeaklyDirectionalDiffAt k f ξ₁ v

/-- The canonical `(E')*`-valued weak directional derivative of `f` at `ξ₁` in direction `v`,
defined by `φ ↦ lineDeriv k (fun ξ ↦ φ (f ξ)) ξ₁ v` when `IsWeaklyDirectionalDiffAt k f ξ₁ v`
holds (and `0` otherwise). -/
noncomputable def weakDirectionalDeriv (f : EuclideanSpace k (Fin d) → E)
    (ξ₁ v : EuclideanSpace k (Fin d)) : WeakAlgebraicBidual ℂ E := by
  classical
  exact if h : IsWeaklyDirectionalDiffAt k f ξ₁ v then
    WeakAlgebraicBidual.toDual.symm
      { toFun := fun φ : StrongDual ℂ E ↦ lineDeriv k (fun ξ ↦ φ (f ξ)) ξ₁ v
        map_add' := fun φ ψ ↦ by
          have hφ := (h φ).hasLineDerivAt
          have hψ := (h ψ).hasLineDerivAt
          have hsum : HasLineDerivAt k (fun ξ ↦ (φ + ψ) (f ξ))
              (lineDeriv k (fun ξ ↦ φ (f ξ)) ξ₁ v + lineDeriv k (fun ξ ↦ ψ (f ξ)) ξ₁ v) ξ₁ v :=
            hφ.add hψ
          exact hsum.lineDeriv
        map_smul' := fun c φ ↦ by
          have hφ := (h φ).hasLineDerivAt
          have hsmul : HasLineDerivAt k (fun ξ ↦ (c • φ) (f ξ))
              (c * lineDeriv k (fun ξ ↦ φ (f ξ)) ξ₁ v) ξ₁ v := by
            rw [EuclideanSpace.hasLineDerivAt_iff_tendsto_inv_smul] at hφ ⊢
            have hcont : Continuous (fun z : ℂ ↦ c * z) := continuous_const.mul continuous_id
            have hlim := (hcont.tendsto _).comp hφ
            refine hlim.congr fun t ↦ ?_
            simp only [Function.comp_apply, FunLike.coe_smul, Pi.smul_apply,
              smul_eq_mul, Algebra.smul_def]
            ring
          simpa only [RingHom.id_apply, smul_eq_mul] using hsmul.lineDeriv }
  else 0

/-- Evaluation formula for `weakDirectionalDeriv` against a continuous linear functional `φ`. -/
@[simp]
theorem weakDirectionalDeriv_apply {f : EuclideanSpace k (Fin d) → E}
    {ξ₁ v : EuclideanSpace k (Fin d)} (hf : IsWeaklyDirectionalDiffAt k f ξ₁ v)
    (φ : StrongDual ℂ E) :
    weakDirectionalDeriv k f ξ₁ v φ = lineDeriv k (fun ξ ↦ φ (f ξ)) ξ₁ v := by
  classical
  unfold weakDirectionalDeriv
  rw [dite_eq_left_of_eq_true (eq_true hf)]
  rfl

/-- `weakDirectionalDeriv` realizes the weak directional derivative whenever `f` is weakly
differentiable in direction `v` at `ξ₁`. -/
theorem hasWeakDirectionalDerivAt_weakDirectionalDeriv {f : EuclideanSpace k (Fin d) → E}
    {ξ₁ v : EuclideanSpace k (Fin d)} (hf : IsWeaklyDirectionalDiffAt k f ξ₁ v) :
    HasWeakDirectionalDerivAt k f (weakDirectionalDeriv k f ξ₁ v) ξ₁ v := fun φ ↦ by
  rw [weakDirectionalDeriv_apply k hf φ]
  exact (hf φ).hasLineDerivAt

/-- Uniqueness of weak directional derivatives in `WeakAlgebraicBidual ℂ E`. -/
theorem HasWeakDirectionalDerivAt.eq_weakDirectionalDeriv {f : EuclideanSpace k (Fin d) → E}
    {Λ : WeakAlgebraicBidual ℂ E} {ξ₁ v : EuclideanSpace k (Fin d)}
    (h : HasWeakDirectionalDerivAt k f Λ ξ₁ v) :
    Λ = weakDirectionalDeriv k f ξ₁ v := by
  have hdiff : IsWeaklyDirectionalDiffAt k f ξ₁ v := fun φ ↦ (h φ).lineDifferentiableAt
  ext φ
  rw [weakDirectionalDeriv_apply k hdiff φ]
  exact (h φ).lineDeriv.symm

/-- `f` has `(E')*`-valued Fréchet-type differential `L : k^d → (E')*` at `ξ₁` if `L` is
`k`-linear, continuous into `WeakAlgebraicBidual ℂ E`, and
`‖ξ - ξ₁‖⁻¹ • (ι_E (f ξ) - ι_E (f ξ₁) - L (ξ - ξ₁)) → 0` in `σ((E')*, E')` along `𝓝[≠] ξ₁`. -/
def HasBidualDerivAt (f : EuclideanSpace k (Fin d) → E)
    (L : EuclideanSpace k (Fin d) →L[k] WeakAlgebraicBidual ℂ E)
    (ξ₁ : EuclideanSpace k (Fin d)) : Prop :=
  Tendsto (fun ξ : EuclideanSpace k (Fin d) ↦
    (‖ξ - ξ₁‖ : ℝ)⁻¹ •
      (canonicalEval ℂ E (f ξ) - canonicalEval ℂ E (f ξ₁) - L (ξ - ξ₁)))
    (𝓝[≠] ξ₁) (𝓝 0)

/-- `f` is continuously differentiable over `Ω` within `(E')*` if there exists a family
`D : k^d → (k^d →L[k] WeakAlgebraicBidual ℂ E)` such that `ξ₁ ↦ D ξ₁ ξ₂` is continuous on `Ω`
for every fixed `ξ₂ ∈ k^d` (so `(ξ₁, ξ₂) ↦ D ξ₁ ξ₂` is separately continuous on `Ω × k^d` and
`k`-linear in `ξ₂`), and `HasBidualDerivAt k f (D ξ₁) ξ₁` holds for every `ξ₁ ∈ Ω`. -/
def IsContDiffInBidualOn (f : EuclideanSpace k (Fin d) → E)
    (Ω : Set (EuclideanSpace k (Fin d))) : Prop :=
  ∃ D : EuclideanSpace k (Fin d) → (EuclideanSpace k (Fin d) →L[k] WeakAlgebraicBidual ℂ E),
    (∀ ξ₂ : EuclideanSpace k (Fin d), ContinuousOn (fun ξ₁ ↦ D ξ₁ ξ₂) Ω) ∧
    (∀ ξ₁ ∈ Ω, HasBidualDerivAt k f (D ξ₁) ξ₁)

/-- `f` has `(E')*`-valued Gateaux derivative `L : k^d →L[k] WeakAlgebraicBidual ℂ E` at `ξ₁` if
for every direction `v ∈ k^d`,
`t⁻¹ • (ι_E (f (ξ₁ + t • v)) - ι_E (f ξ₁)) → L v` in `σ((E')*, E')` along `𝓝[≠] (0 : k)`. -/
def HasGateauxDerivInBidualAt (f : EuclideanSpace k (Fin d) → E)
    (L : EuclideanSpace k (Fin d) →L[k] WeakAlgebraicBidual ℂ E)
    (ξ₁ : EuclideanSpace k (Fin d)) : Prop :=
  ∀ v : EuclideanSpace k (Fin d),
    Tendsto (fun t : k ↦
      t⁻¹ • (canonicalEval ℂ E (f (ξ₁ + t • v)) - canonicalEval ℂ E (f ξ₁)))
      (𝓝[≠] (0 : k)) (𝓝 (L v))

/-- `f` is Gateaux-differentiable over `Ω` within `(E')*` if it admits a continuous `k`-linear
Gateaux derivative `L : k^d →L[k] WeakAlgebraicBidual ℂ E` at every point `ξ₁ ∈ Ω`. -/
def IsGateauxDiffInBidualOn (f : EuclideanSpace k (Fin d) → E)
    (Ω : Set (EuclideanSpace k (Fin d))) : Prop :=
  ∀ ξ₁ ∈ Ω, ∃ L : EuclideanSpace k (Fin d) →L[k] WeakAlgebraicBidual ℂ E,
    HasGateauxDerivInBidualAt k f L ξ₁

end BasicDefs

section BasicEquivalences

variable {k : Type*} [RCLike k] [NormedAlgebra k ℂ]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
variable {d : ℕ}

/-- At a point `ξ₁` where `f` is weakly differentiable, the canonical weak differential
`weakDifferential k f ξ₁` bundled as a continuous `k`-linear map
`EuclideanSpace k (Fin d) →L[k] WeakAlgebraicBidual ℂ E`. -/
noncomputable def weakDifferentialCLM {f : EuclideanSpace k (Fin d) → E}
    {ξ₁ : EuclideanSpace k (Fin d)} (hf : IsWeaklyDifferentiableAt k f ξ₁) :
    EuclideanSpace k (Fin d) →L[k] WeakAlgebraicBidual ℂ E where
  toLinearMap :=
    { toFun := fun ξ₂ ↦ weakDifferential k f ξ₁ ξ₂
      map_add' := weakDifferential_map_add k hf
      map_smul' := weakDifferential_map_smul k hf }
  cont := continuous_weakDifferential_snd k hf

/-- Evaluation of `weakDifferentialCLM hf` on a tangent vector `ξ₂` recovers
`weakDifferential k f ξ₁ ξ₂`. -/
@[simp]
theorem weakDifferentialCLM_apply {f : EuclideanSpace k (Fin d) → E}
    {ξ₁ : EuclideanSpace k (Fin d)} (hf : IsWeaklyDifferentiableAt k f ξ₁)
    (ξ₂ : EuclideanSpace k (Fin d)) :
    weakDifferentialCLM hf ξ₂ = weakDifferential k f ξ₁ ξ₂ :=
  rfl

/-- Coordinate expansion of `weakDifferential`: at a point of weak differentiability,
`Df(ξ₁, ξ₂) = ∑ i : Fin d, (ξ₂ i) • Df(ξ₁, e_i)`. -/
theorem weakDifferential_eq_sum_single {f : EuclideanSpace k (Fin d) → E}
    {ξ₁ : EuclideanSpace k (Fin d)} (hf : IsWeaklyDifferentiableAt k f ξ₁)
    (ξ₂ : EuclideanSpace k (Fin d)) :
    weakDifferential k f ξ₁ ξ₂ =
      ∑ i : Fin d, ξ₂ i • weakDifferential k f ξ₁ (EuclideanSpace.single i (1 : k)) := by
  ext φ
  rw [weakDifferential_apply k hf ξ₂ φ, WeakAlgebraicBidual.sum_apply,
    EuclideanSpace.apply_eq_sum_single (fderiv k (fun ξ ↦ φ (f ξ)) ξ₁) ξ₂]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [WeakAlgebraicBidual.smul_apply, weakDifferential_apply k hf]

/-- At a point of weak differentiability, `f` is weakly differentiable in every direction `v` with
weak directional derivative `weakDifferential k f ξ₁ v`. -/
theorem IsWeaklyDifferentiableAt.hasWeakDirectionalDerivAt {f : EuclideanSpace k (Fin d) → E}
    {ξ₁ : EuclideanSpace k (Fin d)} (hf : IsWeaklyDifferentiableAt k f ξ₁)
    (v : EuclideanSpace k (Fin d)) :
    HasWeakDirectionalDerivAt k f (weakDifferential k f ξ₁ v) ξ₁ v := fun φ ↦ by
  rw [weakDifferential_apply k hf v φ]
  exact (hf φ).hasFDerivAt.hasLineDerivAt v

/-- At a point of weak differentiability, `weakDirectionalDeriv k f ξ₁ v` agrees with
`weakDifferential k f ξ₁ v`. -/
theorem IsWeaklyDifferentiableAt.weakDirectionalDeriv_eq_weakDifferential
    {f : EuclideanSpace k (Fin d) → E} {ξ₁ : EuclideanSpace k (Fin d)}
    (hf : IsWeaklyDifferentiableAt k f ξ₁) (v : EuclideanSpace k (Fin d)) :
    weakDirectionalDeriv k f ξ₁ v = weakDifferential k f ξ₁ v :=
  (hf.hasWeakDirectionalDerivAt v).eq_weakDirectionalDeriv.symm

/-- **Coordinate partial-derivative characterization**:
on an open set `Ω ⊆ k^d`, weak differentiability with jointly continuous weak differential `Df`
is equivalent to weak differentiability in each coordinate direction `e_i` on `Ω` with
`σ((E')*, E')`-continuous partial derivatives `ξ₁ ↦ D_{e_i} f(ξ₁)`. -/
theorem weakDiff_continuous_iff_forall_coord
    {Ω : Set (EuclideanSpace k (Fin d))} {f : EuclideanSpace k (Fin d) → E}
    (hΩ : IsOpen Ω) :
    (IsWeaklyDifferentiableOn k f Ω ∧
      ContinuousOn (fun p : EuclideanSpace k (Fin d) × EuclideanSpace k (Fin d) ↦
        weakDifferential k f p.1 p.2) (Ω ×ˢ Set.univ)) ↔
      (∀ i : Fin d,
        IsWeaklyDirectionalDiffOn k f Ω (EuclideanSpace.single i (1 : k)) ∧
        ContinuousOn (fun ξ₁ ↦
          weakDirectionalDeriv k f ξ₁ (EuclideanSpace.single i (1 : k))) Ω) := by
  constructor
  · rintro ⟨hf, hcont⟩ i
    have hf_at : ∀ ξ₁ ∈ Ω, IsWeaklyDifferentiableAt k f ξ₁ :=
      (isWeaklyDifferentiableOn_iff_forall_at k hΩ).mp hf
    refine ⟨fun ξ₁ hξ₁ φ ↦ (hf_at ξ₁ hξ₁ φ).lineDifferentiableAt, ?_⟩
    have hcomp : ContinuousOn
        (fun ξ₁ ↦ weakDifferential k f ξ₁ (EuclideanSpace.single i (1 : k))) Ω := by
      refine hcont.comp (continuousOn_id.prodMk continuousOn_const) ?_
      intro ξ₁ hξ₁
      exact ⟨hξ₁, trivial⟩
    refine hcomp.congr fun ξ₁ hξ₁ ↦ ?_
    exact (hf_at ξ₁ hξ₁).weakDirectionalDeriv_eq_weakDifferential (EuclideanSpace.single i (1 : k))
  · intro hcoord
    have hdiff_on : IsWeaklyDifferentiableOn k f Ω := by
      intro φ
      have hD : ∀ i : Fin d, ∀ y ∈ Ω,
          HasLineDerivAt k (fun ξ ↦ φ (f ξ))
            (weakDirectionalDeriv k f y (EuclideanSpace.single i (1 : k)) φ) y
            (EuclideanSpace.single i (1 : k)) := fun i y hy ↦
        hasWeakDirectionalDerivAt_weakDirectionalDeriv k ((hcoord i).1 y hy) φ
      have hDc : ∀ i : Fin d,
          ContinuousOn (fun y ↦ weakDirectionalDeriv k f y (EuclideanSpace.single i (1 : k)) φ) Ω :=
        fun i ↦ (WeakAlgebraicBidual.eval_continuous φ).comp_continuousOn (hcoord i).2
      exact (EuclideanSpace.differentiableOn_of_continuousOn_hasLineDerivAt_single hΩ hD hDc).1
    have hf_at : ∀ ξ₁ ∈ Ω, IsWeaklyDifferentiableAt k f ξ₁ :=
      (isWeaklyDifferentiableOn_iff_forall_at k hΩ).mp hdiff_on
    refine ⟨hdiff_on, ?_⟩
    rw [WeakAlgebraicBidual.continuousOn_iff_forall_eval]
    intro φ
    have hcont_fderiv :
        ContinuousOn (fun p : EuclideanSpace k (Fin d) × EuclideanSpace k (Fin d) ↦
            fderiv k (fun ξ ↦ φ (f ξ)) p.1 p.2) (Ω ×ˢ Set.univ) := by
      rw [EuclideanSpace.continuousOn_fderiv_uncurry_iff_forall_single hΩ (hdiff_on φ)]
      intro i
      have hDi : ContinuousOn
          (fun y ↦ weakDirectionalDeriv k f y (EuclideanSpace.single i (1 : k)) φ) Ω :=
        (WeakAlgebraicBidual.eval_continuous φ).comp_continuousOn (hcoord i).2
      refine hDi.congr fun y hy ↦ ?_
      exact (weakDirectionalDeriv_apply k ((hcoord i).1 y hy) φ).symm
    refine hcont_fderiv.congr fun p hp ↦ ?_
    exact weakDifferential_apply k (hf_at p.1 hp.1) p.2 φ

/-- Coordinate expansion in terms of weak partial derivatives: under weak differentiability on an
open set `Ω`,
`Df(ξ₁, ξ₂) = ∑ i : Fin d, (ξ₂ i) • weakDirectionalDeriv k f ξ₁ (EuclideanSpace.single i 1)`. -/
theorem weakDifferential_eq_sum_coord
    {Ω : Set (EuclideanSpace k (Fin d))} {f : EuclideanSpace k (Fin d) → E}
    (hΩ : IsOpen Ω) (hf : IsWeaklyDifferentiableOn k f Ω)
    {ξ₁ : EuclideanSpace k (Fin d)} (hξ₁ : ξ₁ ∈ Ω) (ξ₂ : EuclideanSpace k (Fin d)) :
    weakDifferential k f ξ₁ ξ₂ =
      ∑ i : Fin d,
        ξ₂ i • weakDirectionalDeriv k f ξ₁ (EuclideanSpace.single i (1 : k)) := by
  have h1 : IsWeaklyDifferentiableAt k f ξ₁ :=
    (isWeaklyDifferentiableOn_iff_forall_at k hΩ).mp hf ξ₁ hξ₁
  rw [weakDifferential_eq_sum_single h1 ξ₂]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h1.weakDirectionalDeriv_eq_weakDifferential]

/-- **Gateaux differentiability implies directional weak differentiability**:
if `f` has `(E')*`-valued Gateaux derivative `L` at `ξ₁`, then `f` has weak directional derivative
`L v` at `ξ₁` along every direction `v ∈ k^d`. -/
theorem HasGateauxDerivInBidualAt.hasWeakDirectionalDerivAt
    {f : EuclideanSpace k (Fin d) → E}
    {L : EuclideanSpace k (Fin d) →L[k] WeakAlgebraicBidual ℂ E}
    {ξ₁ : EuclideanSpace k (Fin d)} (hL : HasGateauxDerivInBidualAt k f L ξ₁)
    (v : EuclideanSpace k (Fin d)) :
    HasWeakDirectionalDerivAt k f (L v) ξ₁ v := fun φ ↦ by
  have hlim := (WeakAlgebraicBidual.tendsto_iff_forall_eval.mp (hL v)) φ
  rw [EuclideanSpace.hasLineDerivAt_iff_tendsto_inv_smul]
  simpa only [WeakAlgebraicBidual.smul_apply, WeakAlgebraicBidual.sub_apply,
    WeakAlgebraicBidual.canonicalEval_apply] using hlim

/-- If `f` is Gateaux-differentiable over `Ω` within `(E')*`, then `f` is weakly differentiable in
every direction `v ∈ k^d` over `Ω`. -/
theorem IsGateauxDiffInBidualOn.isWeaklyDirectionalDiffOn
    {Ω : Set (EuclideanSpace k (Fin d))} {f : EuclideanSpace k (Fin d) → E}
    (hf : IsGateauxDiffInBidualOn k f Ω) (v : EuclideanSpace k (Fin d)) :
    IsWeaklyDirectionalDiffOn k f Ω v := fun ξ₁ hξ₁ φ ↦ by
  rcases hf ξ₁ hξ₁ with ⟨L, hL⟩
  exact (hL.hasWeakDirectionalDerivAt v φ).lineDifferentiableAt

/-- If `f` is Gateaux-differentiable over `Ω` within `(E')*`, then `f` is weakly differentiable in
every coordinate direction `e_i` (`i : Fin d`) over `Ω`. -/
theorem IsGateauxDiffInBidualOn.isWeaklyDirectionalDiffOn_coord
    {Ω : Set (EuclideanSpace k (Fin d))} {f : EuclideanSpace k (Fin d) → E}
    (hf : IsGateauxDiffInBidualOn k f Ω) (i : Fin d) :
    IsWeaklyDirectionalDiffOn k f Ω (EuclideanSpace.single i (1 : k)) :=
  hf.isWeaklyDirectionalDiffOn (EuclideanSpace.single i (1 : k))

end BasicEquivalences

section BidualEquivalences

variable {k : Type*} [RCLike k] [NormedAlgebra k ℂ]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
variable {d : ℕ}

/-- Pointwise characterization of `HasBidualDerivAt`: `L` is the `(E')*`-valued derivative of `f`
at `ξ₁` iff for every `φ ∈ StrongDual ℂ E`, `φ ∘ f` has Fréchet derivative `ξ₂ ↦ L ξ₂ φ` at
`ξ₁`. -/
theorem hasBidualDerivAt_iff_forall_hasFDerivAt {f : EuclideanSpace k (Fin d) → E}
    {L : EuclideanSpace k (Fin d) →L[k] WeakAlgebraicBidual ℂ E}
    {ξ₁ : EuclideanSpace k (Fin d)} :
    HasBidualDerivAt k f L ξ₁ ↔
      ∀ φ : StrongDual ℂ E,
        HasFDerivAt (fun ξ ↦ φ (f ξ))
          ({ toLinearMap :=
               { toFun := fun ξ₂ ↦ L ξ₂ φ
                 map_add' := fun u v ↦ by simp [map_add]
                 map_smul' := fun c u ↦ by simp [map_smul] }
             cont := (WeakAlgebraicBidual.eval_continuous φ).comp L.continuous } :
            EuclideanSpace k (Fin d) →L[k] ℂ) ξ₁ := by
  rw [HasBidualDerivAt, WeakAlgebraicBidual.tendsto_iff_forall_eval]
  refine forall_congr' fun φ ↦ ?_
  rw [EuclideanSpace.hasFDerivAt_iff_tendsto_inv_norm_smul]
  simp only [WeakAlgebraicBidual.smul_apply, WeakAlgebraicBidual.sub_apply,
    WeakAlgebraicBidual.canonicalEval_apply, WeakAlgebraicBidual.zero_apply,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]

/-- Weak differentiability at `ξ₁` implies the `σ((E')*, E')`-limit
`‖ξ - ξ₁‖⁻¹ • (ι_E (f ξ) - ι_E (f ξ₁) - Df(ξ₁, ξ - ξ₁)) → 0` along `𝓝[≠] ξ₁`. -/
theorem IsWeaklyDifferentiableAt.hasBidualDerivAt {f : EuclideanSpace k (Fin d) → E}
    {ξ₁ : EuclideanSpace k (Fin d)} (hf : IsWeaklyDifferentiableAt k f ξ₁) :
    HasBidualDerivAt k f (weakDifferentialCLM hf) ξ₁ := by
  rw [hasBidualDerivAt_iff_forall_hasFDerivAt]
  intro φ
  have hφ := (hf φ).hasFDerivAt
  convert hφ using 1
  ext ξ₂
  simp [hf]

/-- Uniqueness of the `(E')*`-valued Fréchet differential: any `L` satisfying `HasBidualDerivAt`
coincides with `weakDifferential k f ξ₁`. -/
theorem HasBidualDerivAt.eq_weakDifferential {f : EuclideanSpace k (Fin d) → E}
    {L : EuclideanSpace k (Fin d) →L[k] WeakAlgebraicBidual ℂ E}
    {ξ₁ : EuclideanSpace k (Fin d)} (hL : HasBidualDerivAt k f L ξ₁) :
    IsWeaklyDifferentiableAt k f ξ₁ ∧ ∀ ξ₂, L ξ₂ = weakDifferential k f ξ₁ ξ₂ := by
  rw [hasBidualDerivAt_iff_forall_hasFDerivAt] at hL
  have hdiff : IsWeaklyDifferentiableAt k f ξ₁ := fun φ ↦ (hL φ).differentiableAt
  refine ⟨hdiff, fun ξ₂ ↦ ?_⟩
  ext φ
  rw [weakDifferential_apply k hdiff ξ₂ φ]
  have hfderiv := (hL φ).fderiv
  exact (congrArg (fun M : EuclideanSpace k (Fin d) →L[k] ℂ ↦ M ξ₂) hfderiv).symm

/-- `HasBidualDerivAt` implies `HasGateauxDerivInBidualAt` with the same continuous linear map
`L`. -/
theorem HasBidualDerivAt.hasGateauxDerivInBidualAt {f : EuclideanSpace k (Fin d) → E}
    {L : EuclideanSpace k (Fin d) →L[k] WeakAlgebraicBidual ℂ E}
    {ξ₁ : EuclideanSpace k (Fin d)} (hL : HasBidualDerivAt k f L ξ₁) :
    HasGateauxDerivInBidualAt k f L ξ₁ := by
  rw [hasBidualDerivAt_iff_forall_hasFDerivAt] at hL
  intro v
  rw [WeakAlgebraicBidual.tendsto_iff_forall_eval]
  intro φ
  have hline : HasLineDerivAt k (fun ξ ↦ φ (f ξ)) (L v φ) ξ₁ v :=
    (hL φ).hasLineDerivAt v
  rw [EuclideanSpace.hasLineDerivAt_iff_tendsto_inv_smul] at hline
  simpa only [WeakAlgebraicBidual.smul_apply, WeakAlgebraicBidual.sub_apply,
    WeakAlgebraicBidual.canonicalEval_apply] using hline

/-- **Equivalence of vector-valued differentiability conditions**:
on an open set `Ω ⊆ k^d`, the following conditions are equivalent:
1. `f` is weakly differentiable on `Ω` and its weak differential
   `Df : (Ω × k^d) → (E')*` is jointly continuous with respect to the product topology on the
   source and the `σ((E')*, E')`-topology on the target;
2. `f` is continuously differentiable over `Ω` within `(E')*` (`IsContDiffInBidualOn k f Ω`).

Moreover, under these equivalent conditions, any continuous differential `D` realizing
`IsContDiffInBidualOn k f Ω` satisfies `weakDifferential k f ξ₁ ξ₂ = D ξ₁ ξ₂` for all
`ξ₁ ∈ Ω`, `ξ₂ ∈ k^d`, and `f` is Gateaux-differentiable over `Ω` within `(E')*`. -/
theorem weakDiff_continuous_iff_isContDiffInBidualOn
    {Ω : Set (EuclideanSpace k (Fin d))} {f : EuclideanSpace k (Fin d) → E}
    (hΩ : IsOpen Ω) :
    (IsWeaklyDifferentiableOn k f Ω ∧
      ContinuousOn (fun p : EuclideanSpace k (Fin d) × EuclideanSpace k (Fin d) ↦
        weakDifferential k f p.1 p.2) (Ω ×ˢ Set.univ)) ↔
      IsContDiffInBidualOn k f Ω := by
  constructor
  · rintro ⟨hf, hcont⟩
    classical
    refine ⟨fun ξ₁ ↦ if h : IsWeaklyDifferentiableAt k f ξ₁ then weakDifferentialCLM h else 0,
      ?_, ?_⟩
    · intro ξ₂
      have hcomp : ContinuousOn (fun ξ₁ ↦ weakDifferential k f ξ₁ ξ₂) Ω := by
        refine hcont.comp (continuousOn_id.prodMk continuousOn_const) ?_
        intro ξ₁ hξ₁
        exact ⟨hξ₁, trivial⟩
      refine hcomp.congr fun ξ₁ hξ₁ ↦ ?_
      have h1 : IsWeaklyDifferentiableAt k f ξ₁ :=
        (isWeaklyDifferentiableOn_iff_forall_at k hΩ).mp hf ξ₁ hξ₁
      simp [h1]
    · intro ξ₁ hξ₁
      have h1 : IsWeaklyDifferentiableAt k f ξ₁ :=
        (isWeaklyDifferentiableOn_iff_forall_at k hΩ).mp hf ξ₁ hξ₁
      simpa [h1] using h1.hasBidualDerivAt
  · rintro ⟨D, hDcont, hDderiv⟩
    have hf_at : ∀ ξ₁ ∈ Ω, IsWeaklyDifferentiableAt k f ξ₁ := fun ξ₁ hξ₁ ↦
      (hDderiv ξ₁ hξ₁).eq_weakDifferential.1
    have hf_on : IsWeaklyDifferentiableOn k f Ω :=
      (isWeaklyDifferentiableOn_iff_forall_at k hΩ).mpr hf_at
    refine ⟨hf_on, ?_⟩
    rw [WeakAlgebraicBidual.continuousOn_iff_forall_eval]
    intro φ
    have hcomp_eq :
        ContinuousOn (fun p : EuclideanSpace k (Fin d) × EuclideanSpace k (Fin d) ↦
            fderiv k (fun ξ ↦ φ (f ξ)) p.1 p.2) (Ω ×ˢ Set.univ) := by
      rw [EuclideanSpace.continuousOn_fderiv_uncurry_iff_forall_single hΩ (hf_on φ)]
      intro i
      have hDi : ContinuousOn (fun ξ₁ ↦ D ξ₁ (EuclideanSpace.single i (1 : k)) φ) Ω :=
        (WeakAlgebraicBidual.eval_continuous φ).comp_continuousOn
          (hDcont (EuclideanSpace.single i (1 : k)))
      refine hDi.congr fun ξ₁ hξ₁ ↦ ?_
      have heq := (hDderiv ξ₁ hξ₁).eq_weakDifferential.2 (EuclideanSpace.single i (1 : k))
      have h1 := hf_at ξ₁ hξ₁
      have hline : lineDeriv k (fun ξ ↦ φ (f ξ)) ξ₁ (EuclideanSpace.single i (1 : k)) =
          fderiv k (fun ξ ↦ φ (f ξ)) ξ₁ (EuclideanSpace.single i (1 : k)) :=
        (h1 φ).lineDeriv_eq_fderiv
      rw [hline, ← weakDifferential_apply k h1, ← heq]
    refine hcomp_eq.congr fun p hp ↦ ?_
    exact weakDifferential_apply k (hf_at p.1 hp.1) p.2 φ

/-- Any differential `D` witnessing `IsContDiffInBidualOn k f Ω` agrees pointwise on `Ω × k^d`
with `weakDifferential k f`. -/
theorem weakDifferential_eq_of_hasBidualDerivAt
    {Ω : Set (EuclideanSpace k (Fin d))} {f : EuclideanSpace k (Fin d) → E}
    {D : EuclideanSpace k (Fin d) → (EuclideanSpace k (Fin d) →L[k] WeakAlgebraicBidual ℂ E)}
    (hD : ∀ ξ₁ ∈ Ω, HasBidualDerivAt k f (D ξ₁) ξ₁)
    {ξ₁ : EuclideanSpace k (Fin d)} (hξ₁ : ξ₁ ∈ Ω) (ξ₂ : EuclideanSpace k (Fin d)) :
    weakDifferential k f ξ₁ ξ₂ = D ξ₁ ξ₂ :=
  ((hD ξ₁ hξ₁).eq_weakDifferential.2 ξ₂).symm

/-- Continuous differentiability over `Ω` within `(E')*` implies Gateaux differentiability over
`Ω` within `(E')*`. -/
theorem IsContDiffInBidualOn.isGateauxDiffInBidualOn
    {Ω : Set (EuclideanSpace k (Fin d))} {f : EuclideanSpace k (Fin d) → E}
    (hf : IsContDiffInBidualOn k f Ω) :
    IsGateauxDiffInBidualOn k f Ω := by
  rcases hf with ⟨D, -, hDderiv⟩
  exact fun ξ₁ hξ₁ ↦ ⟨D ξ₁, (hDderiv ξ₁ hξ₁).hasGateauxDerivInBidualAt⟩

end BidualEquivalences

section ConcreteWitnesses

/-- Concrete witness separating real vs. complex Gateaux differentiability: identifying `ℝ²` with
`ℂ` via `f : EuclideanSpace ℝ (Fin 2) → ℂ`, `f (x, y) = x - i y` (complex conjugation), `f` is
continuously differentiable (hence Gateaux-differentiable) over `ℝ²` within `(ℂ')*`, whereas the
same map viewed as `g : EuclideanSpace ℂ (Fin 1) → ℂ`, `g z = conj (z 0)` fails Gateaux
differentiability over `ℂ` within `(ℂ')*`. -/
theorem realGateaux_not_complexGateaux_conj_witness :
    IsContDiffInBidualOn ℝ
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (ξ 0 : ℂ) - Complex.I * (ξ 1 : ℂ)) Set.univ ∧
    IsGateauxDiffInBidualOn ℝ
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (ξ 0 : ℂ) - Complex.I * (ξ 1 : ℂ)) Set.univ ∧
    ¬ IsGateauxDiffInBidualOn ℂ
      (fun z : EuclideanSpace ℂ (Fin 1) ↦ conj (z 0)) Set.univ := by
  let fR : EuclideanSpace ℝ (Fin 2) → ℂ := fun ξ ↦ (ξ 0 : ℂ) - Complex.I * (ξ 1 : ℂ)
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 2))) -
      (mulCLM ℝ Complex.I).comp (Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 2)))
  have hfR_eq : fR = L0 := by
    funext ξ
    simp [fR, L0, mulCLM, ContinuousLinearMap.comp_apply]
  have hfR_contDiff : IsContDiffInBidualOn ℝ fR Set.univ := by
    rw [← weakDiff_continuous_iff_isContDiffInBidualOn isOpen_univ]
    have hfR_diff : ∀ φ : StrongDual ℂ ℂ, Differentiable ℝ (fun ξ ↦ φ (fR ξ)) := by
      intro φ
      rw [hfR_eq]
      exact ((φ.restrictScalars ℝ).comp L0).differentiable
    refine ⟨fun φ ↦ (hfR_diff φ).differentiableOn, ?_⟩
    rw [WeakAlgebraicBidual.continuousOn_iff_forall_eval]
    intro φ
    have hfderiv_const : ∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        weakDifferential ℝ fR p.1 p.2 φ = φ (L0 p.2) := by
      intro p
      rw [weakDifferential_apply ℝ (fun ψ ↦ hfR_diff ψ p.1) p.2 φ]
      have hlin : (fun ξ ↦ φ (fR ξ)) = ((φ.restrictScalars ℝ).comp L0) := by
        funext ξ
        rw [hfR_eq]
        rfl
      rw [hlin, ContinuousLinearMap.fderiv]
      rfl
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        φ (L0 p.2)) :=
      φ.continuous.comp (L0.continuous.comp continuous_snd)
    exact hcont.continuousOn.congr fun p _ ↦ hfderiv_const p
  refine ⟨hfR_contDiff, hfR_contDiff.isGateauxDiffInBidualOn, ?_⟩
  intro hG
  have hcoord := hG.isWeaklyDirectionalDiffOn_coord (0 : Fin 1) 0 (Set.mem_univ _)
    (ContinuousLinearMap.id ℂ ℂ)
  have hconj : LineDifferentiableAt ℂ (fun w : ℂ ↦ conj w) (0 : ℂ) (1 : ℂ) := by
    change DifferentiableAt ℂ (fun t : ℂ ↦ conj ((0 : ℂ) + t • (1 : ℂ))) 0
    have heq : (fun t : ℂ ↦ conj ((0 : ℂ) + t • (1 : ℂ))) =
        fun t : ℂ ↦ (ContinuousLinearMap.id ℂ ℂ)
          (conj ((((0 : EuclideanSpace ℂ (Fin 1)) +
            t • EuclideanSpace.single (0 : Fin 1) (1 : ℂ)) : EuclideanSpace ℂ (Fin 1)) 0)) := by
      funext t
      simp
    rw [heq]
    exact hcoord
  exact EuclideanSpace.not_lineDifferentiableAt_complex_conj 0 hconj

/-- Concrete non-vacuity witness on a Hausdorff locally convex `ℂ`-vector space
`WeakSpace ℂ (EuclideanSpace ℂ (Fin 2))`: the map `f(z) = (z 0) • v₀` satisfies all equivalent
differentiability conditions on `Set.univ` with explicitly computed weak differential. -/
theorem locallyConvex_nontrivial_witness (v₀ : WeakSpace ℂ (EuclideanSpace ℂ (Fin 2))) :
    let f : EuclideanSpace ℂ (Fin 1) → WeakSpace ℂ (EuclideanSpace ℂ (Fin 2)) :=
      fun z ↦ (z 0) • v₀
    IsWeaklyDifferentiableOn ℂ f Set.univ ∧
      IsContDiffInBidualOn ℂ f Set.univ ∧
      IsGateauxDiffInBidualOn ℂ f Set.univ ∧
      (∀ z₁ z₂ : EuclideanSpace ℂ (Fin 1),
        weakDifferential ℂ f z₁ z₂ = (z₂ 0) • canonicalEval ℂ _ v₀) := by
  intro f
  have hf_diff : ∀ φ : StrongDual ℂ (WeakSpace ℂ (EuclideanSpace ℂ (Fin 2))),
      Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin 1) ↦ φ (f z)) := by
    intro φ
    have heq : (fun z : EuclideanSpace ℂ (Fin 1) ↦ φ (f z)) =
        (EuclideanSpace.proj (0 : Fin 1)).smulRight (φ v₀) := by
      funext z
      simp [f, map_smul]
    rw [heq]
    exact ContinuousLinearMap.differentiable _
  have hwd : ∀ z₁ z₂ : EuclideanSpace ℂ (Fin 1),
      weakDifferential ℂ f z₁ z₂ = (z₂ 0) • canonicalEval ℂ _ v₀ := by
    intro z₁ z₂
    ext φ
    rw [weakDifferential_apply ℂ (fun ψ ↦ hf_diff ψ z₁) z₂ φ,
      WeakAlgebraicBidual.smul_apply, WeakAlgebraicBidual.canonicalEval_apply]
    have heq : (fun z : EuclideanSpace ℂ (Fin 1) ↦ φ (f z)) =
        (EuclideanSpace.proj (0 : Fin 1)).smulRight (φ v₀) := by
      funext z
      simp [f, map_smul]
    rw [heq, ContinuousLinearMap.fderiv]
    simp
  have hcont : ContinuousOn
      (fun p : EuclideanSpace ℂ (Fin 1) × EuclideanSpace ℂ (Fin 1) ↦
        weakDifferential ℂ f p.1 p.2) (Set.univ ×ˢ Set.univ) := by
    have hbase : Continuous
        (fun p : EuclideanSpace ℂ (Fin 1) × EuclideanSpace ℂ (Fin 1) ↦
          (p.2 0) • canonicalEval ℂ _ v₀) :=
      ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd).smul continuous_const
    exact hbase.continuousOn.congr fun p _ ↦ hwd p.1 p.2
  have hweak : IsWeaklyDifferentiableOn ℂ f Set.univ := fun φ ↦ (hf_diff φ).differentiableOn
  have hcd : IsContDiffInBidualOn ℂ f Set.univ :=
    (weakDiff_continuous_iff_isContDiffInBidualOn isOpen_univ).mp ⟨hweak, hcont⟩
  exact ⟨hweak, hcd, hcd.isGateauxDiffInBidualOn, hwd⟩

end ConcreteWitnesses

end WeakDiff
