module

public import PaperLib.Analysis.Pseudodifferential.SobolevCalculus.Elliptic
public import PaperLib.Analysis.Pseudodifferential.SobolevCalculus.Fredholm
public import TauCeti.Analysis.Sobolev.BesselPotential.Rellich
public import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Pi

/-!
# Elliptic Hodge Decomposition and Interior Regularity Bootstrap (under standard Lean axioms)

This module provides (under standard Lean axioms) functional-analytic and microlocal elliptic
infrastructure for
compact-manifold Hodge theory and Kollár's injectivity theorem, structured in three sections:

1. **Hilbert completion and Fredholm Hodge decomposition**: given a pre-Hilbert space `Γ` of smooth
   sections and a symmetric nonnegative operator `Δ : Γ →ₗ[ℂ] Γ`, constructs the energy inner
   product space `EnergySpace Δ hSymm hNonneg`, the completions `H0 Γ` and `H1 Δ hSymm hNonneg`,
   the contractive inclusion `energyInclusion`, and the self-adjoint resolvent `resolventOp`.
   Assuming compactness of `energyInclusion`, derives Riesz–Schauder Fredholmness of
   `1 - resolventOp`, finite-dimensionality of `ker Δ`, weak Hodge decomposition
   (`exists_weak_hodge_decomposition`), smooth Hodge decomposition under weak elliptic regularity
   (`exists_smooth_hodge_decomposition`), and the Dolbeault-pair harmonic representative theorem
   (`exists_harmonic_representative_of_adjoint_pair`).
2. **Chart-localized elliptic compactness criterion**: combines the quantitative localized elliptic
   estimate (`TauCeti.ClassicalSymbol.exists_norm_smulLeftCLM_le_quantizeSobolev`) with the
   Rellich theorem (`BesselPotentialSpace.isCompactOperator_inclusion_comp_smulLeftCLM`) over a
   finite atlas to prove compactness of `energyInclusion`
   (`isCompactOperator_energyInclusion_of_elliptic_charts`).
3. **Local interior elliptic regularity bootstrap**: constructs nested compactly supported Schwartz
   cutoffs (`exists_nested_schwartz_bumps`), bootstraps `H⁰` weak solutions to `H^k` for all
   `k : ℕ` (`exists_memSobolev_nat_of_elliptic_bootstrap`), and applies the Sobolev embedding
   (`TemperedDistribution.MemSobolev.exists_contDiff_ae_eq`) to obtain an almost-everywhere `C^∞`
   representative (`exists_contDiff_ae_eq_near_of_elliptic_bootstrap`).

## Main declarations

* `AlgebraicGeometry.Kollar.EnergySpace`, `AlgebraicGeometry.Kollar.H0`,
  `AlgebraicGeometry.Kollar.H1`, `AlgebraicGeometry.Kollar.energyInclusion`,
  `AlgebraicGeometry.Kollar.resolventOp`
* `AlgebraicGeometry.Kollar.finiteDimensional_ker_laplacian`,
  `AlgebraicGeometry.Kollar.exists_weak_hodge_decomposition`,
  `AlgebraicGeometry.Kollar.exists_smooth_hodge_decomposition`,
  `AlgebraicGeometry.Kollar.laplacianOfAdjointPair`,
  `AlgebraicGeometry.Kollar.exists_harmonic_representative_of_adjoint_pair`
* `AlgebraicGeometry.Kollar.isCompactOperator_of_norm_le_mul_isCompactOperator`,
  `AlgebraicGeometry.Kollar.isCompactOperator_energyInclusion_of_elliptic_charts`
* `AlgebraicGeometry.Kollar.exists_schwartz_bump_eq_one_nhds`,
  `AlgebraicGeometry.Kollar.exists_schwartz_bump_one_nhds_point`,
  `AlgebraicGeometry.Kollar.exists_nested_schwartz_bumps`,
  `AlgebraicGeometry.Kollar.exists_memSobolev_nat_of_elliptic_bootstrap`,
  `AlgebraicGeometry.Kollar.exists_contDiff_ae_eq_near_of_elliptic_bootstrap`
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Function TauCeti
open scoped ENNReal SchwartzMap BesselPotentialSpace ContDiff

namespace AlgebraicGeometry.Kollar

/-! ### Section 1: Hilbert-Completion and Fredholm Hodge Decomposition -/

section EnergySpaceSection

/-- Type synonym around `Γ` carrying the Dirichlet energy inner product
`⟪u, v⟫₁ = ⟪Δ u, v⟫ + ⟪u, v⟫` associated to a symmetric nonnegative linear operator `Δ`. -/
@[ext]
structure EnergySpace {Γ : Type*} [NormedAddCommGroup Γ] [InnerProductSpace ℂ Γ]
    (Δ : Γ →ₗ[ℂ] Γ)
    (hSymm : ∀ u v : Γ, inner ℂ (Δ u) v = inner ℂ u (Δ v))
    (hNonneg : ∀ u : Γ, 0 ≤ (inner ℂ (Δ u) u).re) where
  /-- The underlying section in `Γ`. -/
  ofEnergy : Γ

namespace EnergySpace

variable {Γ : Type*} [NormedAddCommGroup Γ] [InnerProductSpace ℂ Γ]
  {Δ : Γ →ₗ[ℂ] Γ}
  {hSymm : ∀ u v : Γ, inner ℂ (Δ u) v = inner ℂ u (Δ v)}
  {hNonneg : ∀ u : Γ, 0 ≤ (inner ℂ (Δ u) u).re}

/-- Embeds a section `u : Γ` into `EnergySpace Δ hSymm hNonneg`. -/
def toEnergy (u : Γ) : EnergySpace Δ hSymm hNonneg := ⟨u⟩

/-- Unwrapping `toEnergy u` recovers `u`. -/
@[simp]
theorem ofEnergy_toEnergy (u : Γ) :
    (toEnergy (hSymm := hSymm) (hNonneg := hNonneg) u).ofEnergy = u :=
  rfl

/-- Wrapping `u.ofEnergy` recovers `u`. -/
@[simp]
theorem toEnergy_ofEnergy (u : EnergySpace Δ hSymm hNonneg) : toEnergy u.ofEnergy = u :=
  rfl

/-- `ofEnergy` is injective. -/
theorem ofEnergy_injective :
    Function.Injective (ofEnergy (Δ := Δ) (hSymm := hSymm) (hNonneg := hNonneg)) :=
  fun _ _ h ↦ EnergySpace.ext h

/-- Zero element of `EnergySpace Δ hSymm hNonneg`. -/
instance instZero : Zero (EnergySpace Δ hSymm hNonneg) := ⟨⟨0⟩⟩

/-- Addition on `EnergySpace Δ hSymm hNonneg`. -/
instance instAdd : Add (EnergySpace Δ hSymm hNonneg) := ⟨fun u v ↦ ⟨u.ofEnergy + v.ofEnergy⟩⟩

/-- Negation on `EnergySpace Δ hSymm hNonneg`. -/
instance instNeg : Neg (EnergySpace Δ hSymm hNonneg) := ⟨fun u ↦ ⟨-u.ofEnergy⟩⟩

/-- Subtraction on `EnergySpace Δ hSymm hNonneg`. -/
instance instSub : Sub (EnergySpace Δ hSymm hNonneg) := ⟨fun u v ↦ ⟨u.ofEnergy - v.ofEnergy⟩⟩

/-- Scalar multiplication on `EnergySpace Δ hSymm hNonneg` inherited from `Γ`. -/
instance instSMul {M : Type*} [SMul M Γ] : SMul M (EnergySpace Δ hSymm hNonneg) :=
  ⟨fun c u ↦ ⟨c • u.ofEnergy⟩⟩

/-- Additive commutative group structure on `EnergySpace Δ hSymm hNonneg`. -/
instance instAddCommGroup : AddCommGroup (EnergySpace Δ hSymm hNonneg) :=
  ofEnergy_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Complex vector space structure on `EnergySpace Δ hSymm hNonneg`. -/
instance instModuleComplex : Module ℂ (EnergySpace Δ hSymm hNonneg) :=
  Function.Injective.module ℂ ⟨⟨ofEnergy, rfl⟩, fun _ _ ↦ rfl⟩
    ofEnergy_injective (fun _ _ ↦ rfl)

/-- `toEnergy` maps `0` to `0`. -/
@[simp]
theorem toEnergy_zero :
    toEnergy (Δ := Δ) (hSymm := hSymm) (hNonneg := hNonneg) (0 : Γ) = 0 := rfl

/-- `toEnergy` preserves addition. -/
@[simp]
theorem toEnergy_add (u v : Γ) :
    toEnergy (hSymm := hSymm) (hNonneg := hNonneg) (u + v) = toEnergy u + toEnergy v := rfl

/-- `toEnergy` preserves negation. -/
@[simp]
theorem toEnergy_neg (u : Γ) :
    toEnergy (hSymm := hSymm) (hNonneg := hNonneg) (-u) = -toEnergy u := rfl

/-- `toEnergy` preserves subtraction. -/
@[simp]
theorem toEnergy_sub (u v : Γ) :
    toEnergy (hSymm := hSymm) (hNonneg := hNonneg) (u - v) = toEnergy u - toEnergy v := rfl

/-- `toEnergy` preserves complex scalar multiplication. -/
@[simp]
theorem toEnergy_smul (c : ℂ) (u : Γ) :
    toEnergy (hSymm := hSymm) (hNonneg := hNonneg) (c • u) = c • toEnergy u := rfl

/-- `ofEnergy` maps `0` to `0`. -/
@[simp]
theorem ofEnergy_zero : (0 : EnergySpace Δ hSymm hNonneg).ofEnergy = 0 := rfl

/-- `ofEnergy` preserves addition. -/
@[simp]
theorem ofEnergy_add (u v : EnergySpace Δ hSymm hNonneg) :
    (u + v).ofEnergy = u.ofEnergy + v.ofEnergy := rfl

/-- `ofEnergy` preserves negation. -/
@[simp]
theorem ofEnergy_neg (u : EnergySpace Δ hSymm hNonneg) : (-u).ofEnergy = -u.ofEnergy := rfl

/-- `ofEnergy` preserves subtraction. -/
@[simp]
theorem ofEnergy_sub (u v : EnergySpace Δ hSymm hNonneg) :
    (u - v).ofEnergy = u.ofEnergy - v.ofEnergy := rfl

/-- `ofEnergy` preserves complex scalar multiplication. -/
@[simp]
theorem ofEnergy_smul (c : ℂ) (u : EnergySpace Δ hSymm hNonneg) :
    (c • u).ofEnergy = c • u.ofEnergy := rfl

/-- `ℂ`-linear equivalence between `Γ` and `EnergySpace Δ hSymm hNonneg`. -/
def equiv : Γ ≃ₗ[ℂ] EnergySpace Δ hSymm hNonneg where
  toFun := toEnergy
  invFun := ofEnergy
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `InnerProductSpace.Core ℂ` structure for the Dirichlet energy inner product
`⟪u, v⟫₁ = ⟪Δ u, v⟫ + ⟪u, v⟫`. -/
@[instance_reducible]
def innerCore : InnerProductSpace.Core ℂ (EnergySpace Δ hSymm hNonneg) where
  inner u v := inner ℂ (Δ u.ofEnergy) v.ofEnergy + inner ℂ u.ofEnergy v.ofEnergy
  conj_inner_symm u v := by
    simp only [map_add, inner_conj_symm, hSymm u.ofEnergy v.ofEnergy]
  re_inner_nonneg u := by
    rw [map_add]
    exact add_nonneg (hNonneg u.ofEnergy) (inner_self_nonneg (𝕜 := ℂ))
  add_left u v w := by
    simp only [ofEnergy_add, map_add, inner_add_left]
    ring
  smul_left u v r := by
    simp only [ofEnergy_smul, map_smul, inner_smul_left]
    ring
  definite u hu := by
    have hre := congrArg Complex.re hu
    have hnorm : (inner ℂ u.ofEnergy u.ofEnergy).re = ‖u.ofEnergy‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) u.ofEnergy
    simp only [Complex.add_re, Complex.zero_re, hnorm] at hre
    have hnorm0 : ‖u.ofEnergy‖ ^ 2 = 0 := by
      nlinarith [hNonneg u.ofEnergy, sq_nonneg ‖u.ofEnergy‖]
    have hu0 : u.ofEnergy = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    exact EnergySpace.ext hu0

/-- Normed additive commutative group structure on `EnergySpace Δ hSymm hNonneg` induced by the
Dirichlet energy inner product. -/
instance instNormedAddCommGroup : NormedAddCommGroup (EnergySpace Δ hSymm hNonneg) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (EnergySpace Δ hSymm hNonneg) _ _ _ innerCore

/-- Pre-Hilbert `InnerProductSpace ℂ` structure on `EnergySpace Δ hSymm hNonneg`. -/
instance instInnerProductSpace : InnerProductSpace ℂ (EnergySpace Δ hSymm hNonneg) :=
  @InnerProductSpace.ofCore ℂ (EnergySpace Δ hSymm hNonneg) _ _ _ innerCore.toCore

/-- Explicit formula for the energy inner product on `EnergySpace Δ hSymm hNonneg`. -/
@[simp]
theorem inner_def (u v : EnergySpace Δ hSymm hNonneg) :
    inner ℂ u v = inner ℂ (Δ u.ofEnergy) v.ofEnergy + inner ℂ u.ofEnergy v.ofEnergy :=
  rfl

/-- Explicit formula for the energy inner product on embedded sections. -/
@[simp]
theorem inner_toEnergy (u v : Γ) :
    inner ℂ (toEnergy (hSymm := hSymm) (hNonneg := hNonneg) u) (toEnergy v) =
      inner ℂ (Δ u) v + inner ℂ u v :=
  rfl

/-- The squared energy norm equals `Re ⟪Δ u, u⟫ + ‖u‖²`. -/
theorem norm_sq_eq (u : EnergySpace Δ hSymm hNonneg) :
    ‖u‖ ^ 2 = (inner ℂ (Δ u.ofEnergy) u.ofEnergy).re + ‖u.ofEnergy‖ ^ 2 := by
  have h1 : (inner ℂ u u).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
  have h2 : (inner ℂ u.ofEnergy u.ofEnergy).re = ‖u.ofEnergy‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) u.ofEnergy
  rw [← h1, inner_def, Complex.add_re, h2]

/-- The `L²` norm is dominated by the energy norm: `‖u.ofEnergy‖ ≤ ‖u‖`. -/
theorem norm_ofEnergy_le (u : EnergySpace Δ hSymm hNonneg) : ‖u.ofEnergy‖ ≤ ‖u‖ := by
  have hsq : ‖u.ofEnergy‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq]
    linarith [hNonneg u.ofEnergy]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg u) (by simpa [sq] using hsq)

end EnergySpace

end EnergySpaceSection

/-- The Hilbert-space `L²` completion of a complex pre-Hilbert space `Γ`. -/
abbrev H0 (Γ : Type*) [NormedAddCommGroup Γ] : Type _ := UniformSpace.Completion Γ

section HilbertFredholm

variable {Γ : Type*} [NormedAddCommGroup Γ] [InnerProductSpace ℂ Γ]

/-- The Hilbert-space energy completion `H¹` associated to a symmetric nonnegative operator
`Δ : Γ →ₗ[ℂ] Γ`. -/
abbrev H1 (Δ : Γ →ₗ[ℂ] Γ)
    (hSymm : ∀ u v : Γ, inner ℂ (Δ u) v = inner ℂ u (Δ v))
    (hNonneg : ∀ u : Γ, 0 ≤ (inner ℂ (Δ u) u).re) : Type _ :=
  UniformSpace.Completion (EnergySpace Δ hSymm hNonneg)

variable (Δ : Γ →ₗ[ℂ] Γ)
  (hSymm : ∀ u v : Γ, inner ℂ (Δ u) v = inner ℂ u (Δ v))
  (hNonneg : ∀ u : Γ, 0 ≤ (inner ℂ (Δ u) u).re)

/-- The canonical contractive continuous linear map `EnergySpace Δ →L[ℂ] Γ` forgetting the
energy term. -/
def energyToBase : EnergySpace Δ hSymm hNonneg →L[ℂ] Γ :=
  LinearMap.mkContinuous
    (EnergySpace.equiv (hSymm := hSymm) (hNonneg := hNonneg)).symm.toLinearMap
    1
    (fun u ↦ by
      change ‖u.ofEnergy‖ ≤ 1 * ‖u‖
      rw [one_mul]
      exact EnergySpace.norm_ofEnergy_le u)

/-- Evaluation of `energyToBase` returns `u.ofEnergy`. -/
@[simp]
theorem energyToBase_apply (u : EnergySpace Δ hSymm hNonneg) :
    energyToBase Δ hSymm hNonneg u = u.ofEnergy :=
  rfl

/-- The canonical contractive continuous linear map `H1 Δ →L[ℂ] H0 Γ` extending the identity on
smooth sections. -/
def energyInclusion : H1 Δ hSymm hNonneg →L[ℂ] H0 Γ :=
  (energyToBase Δ hSymm hNonneg).completion

/-- On embedded smooth sections, `energyInclusion` is the canonical inclusion into `H0 Γ`. -/
@[simp]
theorem energyInclusion_coe (u : EnergySpace Δ hSymm hNonneg) :
    energyInclusion Δ hSymm hNonneg (u : H1 Δ hSymm hNonneg) = (u.ofEnergy : H0 Γ) :=
  ContinuousLinearMap.completion_apply_coe (energyToBase Δ hSymm hNonneg) u

/-- `energyInclusion` is contractive on every element of `H1`. -/
theorem norm_energyInclusion_apply_le (v : H1 Δ hSymm hNonneg) :
    ‖energyInclusion Δ hSymm hNonneg v‖ ≤ ‖v‖ := by
  induction v using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih u =>
    rw [energyInclusion_coe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact EnergySpace.norm_ofEnergy_le u

/-- The operator norm of `energyInclusion` is at most `1`. -/
theorem norm_energyInclusion_le : ‖energyInclusion Δ hSymm hNonneg‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa only [one_mul] using norm_energyInclusion_apply_le Δ hSymm hNonneg v

/-- Fundamental pairing identity: for every smooth test section `φ : Γ` and `v : H1 Δ`,
`⟪φ, v⟫₁ = ⟪Δ φ + φ, J v⟫₀`. -/
theorem inner_energySpace_eq_inner_energyInclusion (φ : Γ) (v : H1 Δ hSymm hNonneg) :
    inner ℂ ((EnergySpace.toEnergy (hSymm := hSymm) (hNonneg := hNonneg) φ :
      EnergySpace Δ hSymm hNonneg) : H1 Δ hSymm hNonneg) v =
      inner ℂ (((Δ φ + φ : Γ) : H0 Γ)) (energyInclusion Δ hSymm hNonneg v) := by
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u =>
    rw [energyInclusion_coe, UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe,
      EnergySpace.inner_def, EnergySpace.ofEnergy_toEnergy, inner_add_left]

/-- The inclusion `energyInclusion : H1 Δ →L[ℂ] H0 Γ` is injective. -/
theorem energyInclusion_injective : Function.Injective (energyInclusion Δ hSymm hNonneg) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have horth : ∀ w : H1 Δ hSymm hNonneg, inner ℂ w v = 0 := by
    intro w
    induction w using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) continuous_const
    | ih u =>
      have hpair := inner_energySpace_eq_inner_energyInclusion Δ hSymm hNonneg u.ofEnergy v
      rw [EnergySpace.toEnergy_ofEnergy, hv, inner_zero_right] at hpair
      exact hpair
  exact inner_self_eq_zero.mp (horth v)

/-- The Friedrichs resolvent operator `(Δ + 1)⁻¹ = J ∘ J† : H0 Γ →L[ℂ] H0 Γ`. -/
def resolventOp : H0 Γ →L[ℂ] H0 Γ :=
  (energyInclusion Δ hSymm hNonneg).comp (energyInclusion Δ hSymm hNonneg).adjoint

/-- Pointwise evaluation of `resolventOp`. -/
@[simp]
theorem resolventOp_apply (f : H0 Γ) :
    resolventOp Δ hSymm hNonneg f =
      energyInclusion Δ hSymm hNonneg ((energyInclusion Δ hSymm hNonneg).adjoint f) :=
  rfl

/-- `resolventOp` is self-adjoint on `H0 Γ`. -/
theorem resolventOp_isSelfAdjoint : IsSelfAdjoint (resolventOp Δ hSymm hNonneg) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', resolventOp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

/-- Weak resolvent identity: `⟪Δ φ + φ, K f⟫₀ = ⟪φ, f⟫₀` for all `φ : Γ` and `f : H0 Γ`. -/
theorem inner_add_laplacian_resolventOp (φ : Γ) (f : H0 Γ) :
    inner ℂ (((Δ φ + φ : Γ) : H0 Γ)) (resolventOp Δ hSymm hNonneg f) =
      inner ℂ (φ : H0 Γ) f := by
  rw [resolventOp_apply, ← inner_energySpace_eq_inner_energyInclusion Δ hSymm hNonneg φ,
    ContinuousLinearMap.adjoint_inner_right, energyInclusion_coe, EnergySpace.ofEnergy_toEnergy]

/-- Weak Laplacian pairing identity for the resolvent:
`⟪Δ φ, K f⟫₀ = ⟪φ, (1 - K) f⟫₀` for all `φ : Γ` and `f : H0 Γ`. -/
theorem inner_laplacian_resolventOp (φ : Γ) (f : H0 Γ) :
    inner ℂ ((Δ φ : Γ) : H0 Γ) (resolventOp Δ hSymm hNonneg f) =
      inner ℂ (φ : H0 Γ) ((1 - resolventOp Δ hSymm hNonneg) f) := by
  have hadd := inner_add_laplacian_resolventOp Δ hSymm hNonneg φ f
  rw [UniformSpace.Completion.coe_add, inner_add_left] at hadd
  rw [FunLike.coe_sub, Pi.sub_apply, one_apply_eq_self, inner_sub_right]
  exact eq_sub_of_add_eq hadd

/-- Compactness of `energyInclusion` implies compactness of `resolventOp`. -/
theorem isCompactOperator_resolventOp
    (hJ : IsCompactOperator (energyInclusion Δ hSymm hNonneg)) :
    IsCompactOperator (resolventOp Δ hSymm hNonneg) :=
  hJ.comp_clm (energyInclusion Δ hSymm hNonneg).adjoint

/-- When `energyInclusion` is compact, `1 - resolventOp` is a Fredholm operator on `H0 Γ`. -/
theorem isFredholm_one_sub_resolventOp
    (hJ : IsCompactOperator (energyInclusion Δ hSymm hNonneg)) :
    ContinuousLinearMap.IsFredholm (1 - resolventOp Δ hSymm hNonneg) :=
  TauCeti.isFredholm_one_sub (isCompactOperator_resolventOp Δ hSymm hNonneg hJ)

/-- When `energyInclusion` is compact, `ker (1 - resolventOp)` is finite-dimensional. -/
theorem finiteDimensional_ker_one_sub_resolventOp
    (hJ : IsCompactOperator (energyInclusion Δ hSymm hNonneg)) :
    FiniteDimensional ℂ
      (LinearMap.ker (1 - resolventOp Δ hSymm hNonneg : H0 Γ →ₗ[ℂ] H0 Γ)) :=
  (isFredholm_one_sub_resolventOp Δ hSymm hNonneg hJ).finite_ker

/-- When `energyInclusion` is compact, `range (1 - resolventOp)` is closed in `H0 Γ`. -/
theorem isClosed_range_one_sub_resolventOp
    (hJ : IsCompactOperator (energyInclusion Δ hSymm hNonneg)) :
    IsClosed (LinearMap.range (1 - resolventOp Δ hSymm hNonneg : H0 Γ →ₗ[ℂ] H0 Γ) : Set (H0 Γ)) :=
  (isFredholm_one_sub_resolventOp Δ hSymm hNonneg hJ).isClosed_range

/-- Self-adjointness of `1 - resolventOp`. -/
private theorem one_sub_resolventOp_isSelfAdjoint :
    IsSelfAdjoint (1 - resolventOp Δ hSymm hNonneg) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', map_sub, ContinuousLinearMap.adjoint_one,
    (resolventOp_isSelfAdjoint Δ hSymm hNonneg).adjoint_eq]

/-- When `energyInclusion` is compact, the orthogonal complement of `ker (1 - resolventOp)` is
precisely `range (1 - resolventOp)`. -/
theorem orthogonal_ker_one_sub_resolventOp
    (hJ : IsCompactOperator (energyInclusion Δ hSymm hNonneg)) :
    (LinearMap.ker (1 - resolventOp Δ hSymm hNonneg : H0 Γ →ₗ[ℂ] H0 Γ))ᗮ =
      LinearMap.range (1 - resolventOp Δ hSymm hNonneg : H0 Γ →ₗ[ℂ] H0 Γ) := by
  set T : H0 Γ →L[ℂ] H0 Γ := 1 - resolventOp Δ hSymm hNonneg
  have hSA : T.adjoint = T := (one_sub_resolventOp_isSelfAdjoint Δ hSymm hNonneg).adjoint_eq
  have hClosed : IsClosed (LinearMap.range (T : H0 Γ →ₗ[ℂ] H0 Γ) : Set (H0 Γ)) :=
    isClosed_range_one_sub_resolventOp Δ hSymm hNonneg hJ
  have horth : T.kerᗮ = T.adjoint.range.topologicalClosure := T.orthogonal_ker
  rw [hSA] at horth
  exact horth.trans (SetLike.ext' hClosed.closure_eq)

/-- Every classical harmonic section `u ∈ ker Δ` embeds into `ker (1 - resolventOp)`. -/
private theorem coe_mem_ker_one_sub_resolventOp_of_map_eq_zero {u : Γ} (hu : Δ u = 0) :
    (u : H0 Γ) ∈ LinearMap.ker (1 - resolventOp Δ hSymm hNonneg : H0 Γ →ₗ[ℂ] H0 Γ) := by
  have hadj : (energyInclusion Δ hSymm hNonneg).adjoint (u : H0 Γ) =
      (EnergySpace.toEnergy (hSymm := hSymm) (hNonneg := hNonneg) u : H1 Δ hSymm hNonneg) := by
    refine ext_inner_left ℂ fun w ↦ ?_
    induction w using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih v =>
      rw [ContinuousLinearMap.adjoint_inner_right, energyInclusion_coe,
        UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe,
        EnergySpace.inner_def, EnergySpace.ofEnergy_toEnergy, hSymm v.ofEnergy u, hu,
        inner_zero_right, zero_add]
  change (1 - resolventOp Δ hSymm hNonneg) (u : H0 Γ) = 0
  rw [FunLike.coe_sub, Pi.sub_apply, one_apply_eq_self,
    resolventOp_apply, hadj, energyInclusion_coe, EnergySpace.ofEnergy_toEnergy, sub_self]

/-- **Finite-dimensionality of harmonic sections**: if `energyInclusion` is compact, then
`LinearMap.ker Δ` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_ker_laplacian
    (hJ : IsCompactOperator (energyInclusion Δ hSymm hNonneg)) :
    FiniteDimensional ℂ (LinearMap.ker Δ) := by
  have hfin : FiniteDimensional ℂ
      (LinearMap.ker (1 - resolventOp Δ hSymm hNonneg : H0 Γ →ₗ[ℂ] H0 Γ)) :=
    finiteDimensional_ker_one_sub_resolventOp Δ hSymm hNonneg hJ
  let incl : LinearMap.ker Δ →ₗ[ℂ]
      LinearMap.ker (1 - resolventOp Δ hSymm hNonneg : H0 Γ →ₗ[ℂ] H0 Γ) :=
    { toFun u := ⟨(u.1 : H0 Γ),
        coe_mem_ker_one_sub_resolventOp_of_map_eq_zero Δ hSymm hNonneg u.2⟩
      map_add' u v := Subtype.ext (UniformSpace.Completion.coe_add u.1 v.1)
      map_smul' c u := Subtype.ext (UniformSpace.Completion.coe_smul c u.1) }
  have hinj : Function.Injective incl := fun u v huv ↦
    Subtype.ext (UniformSpace.Completion.coe_injective Γ (congrArg Subtype.val huv))
  exact Module.Finite.of_injective incl hinj

/-- **Weak Hodge Decomposition**: assuming `energyInclusion` is compact, every `α : Γ` admits
`β, γ : H0 Γ` such that `β` is weakly harmonic (`⟪Δ φ, β⟫₀ = 0` for all `φ : Γ`) and
`⟪Δ φ, γ⟫₀ = ⟪φ, α - β⟫₀` for all `φ : Γ`. -/
theorem exists_weak_hodge_decomposition
    (hJ : IsCompactOperator (energyInclusion Δ hSymm hNonneg)) (α : Γ) :
    ∃ β γ : H0 Γ,
      (∀ φ : Γ, inner ℂ ((Δ φ : Γ) : H0 Γ) β = 0) ∧
      (∀ φ : Γ, inner ℂ ((Δ φ : Γ) : H0 Γ) γ = inner ℂ (φ : H0 Γ) ((α : H0 Γ) - β)) := by
  set T : H0 Γ →L[ℂ] H0 Γ := 1 - resolventOp Δ hSymm hNonneg
  have hKerClosed : IsClosed (T.ker : Set (H0 Γ)) := T.isClosed_ker
  have hKerComplete : CompleteSpace T.ker := hKerClosed.completeSpace_coe
  have hKerProj : T.ker.HasOrthogonalProjection := inferInstance
  obtain ⟨β, hβker, z, hzorth, hα_eq⟩ := T.ker.exists_add_mem_mem_orthogonal (α : H0 Γ)
  have hzrange : z ∈ LinearMap.range (T : H0 Γ →ₗ[ℂ] H0 Γ) := by
    change z ∈ LinearMap.range (1 - resolventOp Δ hSymm hNonneg : H0 Γ →ₗ[ℂ] H0 Γ)
    rw [← orthogonal_ker_one_sub_resolventOp Δ hSymm hNonneg hJ]
    exact hzorth
  obtain ⟨w, hw⟩ := hzrange
  refine ⟨β, resolventOp Δ hSymm hNonneg w, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · have hTβ : T β = 0 := hβker
    have hKβ : resolventOp Δ hSymm hNonneg β = β := by
      have hsub : β - resolventOp Δ hSymm hNonneg β = 0 := hTβ
      exact (sub_eq_zero.mp hsub).symm
    have hpair := inner_laplacian_resolventOp Δ hSymm hNonneg φ β
    rw [hKβ, show (1 - resolventOp Δ hSymm hNonneg) β = T β from rfl,
      hTβ, inner_zero_right] at hpair
    exact hpair
  · have hz_eq : z = (α : H0 Γ) - β := eq_sub_of_add_eq' hα_eq.symm
    have hTw : (1 - resolventOp Δ hSymm hNonneg) w = (α : H0 Γ) - β := by
      simpa only [T, ContinuousLinearMap.coe_coe, hz_eq] using hw
    rw [inner_laplacian_resolventOp Δ hSymm hNonneg φ w, hTw]

/-- **Smooth Hodge Decomposition**: assuming compactness of `energyInclusion` and weak elliptic
regularity `hReg`, every `α : Γ` decomposes orthogonally as `α = β + Δ γ` with `Δ β = 0` and
`⟪β, Δ γ⟫ = 0`. -/
theorem exists_smooth_hodge_decomposition
    (hJ : IsCompactOperator (energyInclusion Δ hSymm hNonneg))
    (hReg : ∀ (u : H0 Γ) (f : Γ),
      (∀ φ : Γ, inner ℂ ((Δ φ : Γ) : H0 Γ) u = inner ℂ (φ : H0 Γ) (f : H0 Γ)) →
        ∃ u_sm : Γ, (u_sm : H0 Γ) = u)
    (α : Γ) :
    ∃ β γ : Γ, Δ β = 0 ∧ α = β + Δ γ ∧ inner ℂ β (Δ γ) = 0 := by
  obtain ⟨β₀, γ₀, hβ₀, hγ₀⟩ := exists_weak_hodge_decomposition Δ hSymm hNonneg hJ α
  have hβ₀_reg : ∀ φ : Γ, inner ℂ ((Δ φ : Γ) : H0 Γ) β₀ = inner ℂ (φ : H0 Γ) ((0 : Γ) : H0 Γ) := by
    intro φ
    rw [hβ₀ φ, UniformSpace.Completion.coe_zero, inner_zero_right]
  obtain ⟨β, hβ_coe⟩ := hReg β₀ 0 hβ₀_reg
  have hΔβ : Δ β = 0 := by
    refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
    have h0 := hβ₀ (Δ β)
    rw [← hβ_coe, UniformSpace.Completion.inner_coe, hSymm (Δ β) β] at h0
    exact h0
  have hγ₀_reg : ∀ φ : Γ,
      inner ℂ ((Δ φ : Γ) : H0 Γ) γ₀ = inner ℂ (φ : H0 Γ) (((α - β : Γ) : H0 Γ)) := by
    intro φ
    rw [hγ₀ φ, ← hβ_coe, UniformSpace.Completion.coe_sub]
  obtain ⟨γ, hγ_coe⟩ := hReg γ₀ (α - β) hγ₀_reg
  have hΔγ : Δ γ = α - β := by
    refine ext_inner_left ℂ fun φ ↦ ?_
    have h0 := hγ₀_reg φ
    rw [← hγ_coe, UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe,
      hSymm φ γ] at h0
    exact h0
  have hα_eq : α = β + Δ γ := by rw [hΔγ, add_sub_cancel]
  have horth : inner ℂ β (Δ γ) = 0 := by
    rw [← hSymm β γ, hΔβ, inner_zero_left]
  exact ⟨β, γ, hΔβ, hα_eq, horth⟩

end HilbertFredholm

section DolbeaultPair

variable {Γ₁ Γ₂ Γ₃ : Type*}
  [NormedAddCommGroup Γ₁] [InnerProductSpace ℂ Γ₁]
  [NormedAddCommGroup Γ₂] [InnerProductSpace ℂ Γ₂]
  [NormedAddCommGroup Γ₃] [InnerProductSpace ℂ Γ₃]

/-- The Hodge Laplacian `Δ = d₁ ∘ d₁* + d₂* ∘ d₂` associated to a 2-step cochain complex
`Γ₁ → Γ₂ → Γ₃` with formal adjoints. -/
def laplacianOfAdjointPair (d₁ : Γ₁ →ₗ[ℂ] Γ₂) (d₁Adj : Γ₂ →ₗ[ℂ] Γ₁)
    (d₂ : Γ₂ →ₗ[ℂ] Γ₃) (d₂Adj : Γ₃ →ₗ[ℂ] Γ₂) : Γ₂ →ₗ[ℂ] Γ₂ :=
  d₁.comp d₁Adj + d₂Adj.comp d₂

/-- Pointwise formula for `laplacianOfAdjointPair`. -/
@[simp]
theorem laplacianOfAdjointPair_apply (d₁ : Γ₁ →ₗ[ℂ] Γ₂) (d₁Adj : Γ₂ →ₗ[ℂ] Γ₁)
    (d₂ : Γ₂ →ₗ[ℂ] Γ₃) (d₂Adj : Γ₃ →ₗ[ℂ] Γ₂) (u : Γ₂) :
    laplacianOfAdjointPair d₁ d₁Adj d₂ d₂Adj u = d₁ (d₁Adj u) + d₂Adj (d₂ u) :=
  rfl

/-- `laplacianOfAdjointPair` is formally symmetric when `d₁Adj` and `d₂Adj` are formal adjoints
of `d₁` and `d₂`. -/
theorem laplacianOfAdjointPair_symm
    {d₁ : Γ₁ →ₗ[ℂ] Γ₂} {d₁Adj : Γ₂ →ₗ[ℂ] Γ₁} {d₂ : Γ₂ →ₗ[ℂ] Γ₃} {d₂Adj : Γ₃ →ₗ[ℂ] Γ₂}
    (hAdj₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v))
    (hAdj₂ : ∀ v w, inner ℂ (d₂ v) w = inner ℂ v (d₂Adj w))
    (u v : Γ₂) :
    inner ℂ (laplacianOfAdjointPair d₁ d₁Adj d₂ d₂Adj u) v =
      inner ℂ u (laplacianOfAdjointPair d₁ d₁Adj d₂ d₂Adj v) := by
  have hAdj₁' : ∀ x y, inner ℂ (d₁Adj x) y = inner ℂ x (d₁ y) := fun x y ↦ by
    rw [← inner_conj_symm, ← hAdj₁ y x, inner_conj_symm]
  have hAdj₂' : ∀ x y, inner ℂ (d₂Adj x) y = inner ℂ x (d₂ y) := fun x y ↦ by
    rw [← inner_conj_symm, ← hAdj₂ y x, inner_conj_symm]
  simp only [laplacianOfAdjointPair_apply, inner_add_left, inner_add_right,
    hAdj₁, hAdj₂', hAdj₁', hAdj₂]

/-- `laplacianOfAdjointPair` is nonnegative: `Re ⟪Δ u, u⟫ = ‖d₁* u‖² + ‖d₂ u‖² ≥ 0`. -/
theorem laplacianOfAdjointPair_nonneg
    {d₁ : Γ₁ →ₗ[ℂ] Γ₂} {d₁Adj : Γ₂ →ₗ[ℂ] Γ₁} {d₂ : Γ₂ →ₗ[ℂ] Γ₃} {d₂Adj : Γ₃ →ₗ[ℂ] Γ₂}
    (hAdj₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v))
    (hAdj₂ : ∀ v w, inner ℂ (d₂ v) w = inner ℂ v (d₂Adj w))
    (u : Γ₂) :
    0 ≤ (inner ℂ (laplacianOfAdjointPair d₁ d₁Adj d₂ d₂Adj u) u).re := by
  have hAdj₂' : ∀ x y, inner ℂ (d₂Adj x) y = inner ℂ x (d₂ y) := fun x y ↦ by
    rw [← inner_conj_symm, ← hAdj₂ y x, inner_conj_symm]
  have h1 : (inner ℂ (d₁Adj u) (d₁Adj u)).re = ‖d₁Adj u‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (d₁Adj u)
  have h2 : (inner ℂ (d₂ u) (d₂ u)).re = ‖d₂ u‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (d₂ u)
  rw [laplacianOfAdjointPair_apply, inner_add_left, hAdj₁, hAdj₂', Complex.add_re, h1, h2]
  positivity

/-- A section lies in `ker (laplacianOfAdjointPair)` iff it is both closed (`d₂ β = 0`) and
coclosed (`d₁* β = 0`). -/
theorem laplacianOfAdjointPair_eq_zero_iff
    {d₁ : Γ₁ →ₗ[ℂ] Γ₂} {d₁Adj : Γ₂ →ₗ[ℂ] Γ₁} {d₂ : Γ₂ →ₗ[ℂ] Γ₃} {d₂Adj : Γ₃ →ₗ[ℂ] Γ₂}
    (hAdj₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v))
    (hAdj₂ : ∀ v w, inner ℂ (d₂ v) w = inner ℂ v (d₂Adj w))
    (β : Γ₂) :
    laplacianOfAdjointPair d₁ d₁Adj d₂ d₂Adj β = 0 ↔ d₁Adj β = 0 ∧ d₂ β = 0 := by
  refine ⟨fun hβ ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by simp [h₁, h₂]⟩
  have hAdj₂' : ∀ x y, inner ℂ (d₂Adj x) y = inner ℂ x (d₂ y) := fun x y ↦ by
    rw [← inner_conj_symm, ← hAdj₂ y x, inner_conj_symm]
  have h0 : (inner ℂ (laplacianOfAdjointPair d₁ d₁Adj d₂ d₂Adj β) β).re = 0 := by
    rw [hβ, inner_zero_left, Complex.zero_re]
  have hre1 : (inner ℂ (d₁Adj β) (d₁Adj β)).re = ‖d₁Adj β‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (d₁Adj β)
  have hre2 : (inner ℂ (d₂ β) (d₂ β)).re = ‖d₂ β‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (d₂ β)
  rw [laplacianOfAdjointPair_apply, inner_add_left, hAdj₁, hAdj₂', Complex.add_re, hre1, hre2] at h0
  have h1 : ‖d₁Adj β‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖d₁Adj β‖, sq_nonneg ‖d₂ β‖]
  have h2 : ‖d₂ β‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖d₁Adj β‖, sq_nonneg ‖d₂ β‖]
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h1), norm_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩

/-- **Dolbeault-pair harmonic representative theorem**: given a 2-step cochain complex
`Γ₁ → Γ₂ → Γ₃` with `d₂ ∘ d₁ = 0` and formal adjoints `d₁Adj, d₂Adj`, if the associated Hodge
Laplacian `Δ = d₁ ∘ d₁Adj + d₂Adj ∘ d₂` has compact energy inclusion and satisfies weak elliptic
regularity, then every `d₂`-closed element `α : Γ₂` is cohomologous to a harmonic element `β`
(`d₂ β = 0 ∧ d₁Adj β = 0`): `α = β + d₁ η` for some `η : Γ₁`. -/
theorem exists_harmonic_representative_of_adjoint_pair
    {d₁ : Γ₁ →ₗ[ℂ] Γ₂} {d₁Adj : Γ₂ →ₗ[ℂ] Γ₁} {d₂ : Γ₂ →ₗ[ℂ] Γ₃} {d₂Adj : Γ₃ →ₗ[ℂ] Γ₂}
    (hComp : d₂.comp d₁ = 0)
    (hAdj₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v))
    (hAdj₂ : ∀ v w, inner ℂ (d₂ v) w = inner ℂ v (d₂Adj w))
    (hJ : IsCompactOperator
      (energyInclusion (laplacianOfAdjointPair d₁ d₁Adj d₂ d₂Adj)
        (laplacianOfAdjointPair_symm hAdj₁ hAdj₂)
        (laplacianOfAdjointPair_nonneg hAdj₁ hAdj₂)))
    (hReg : ∀ (u : H0 Γ₂) (f : Γ₂),
      (∀ φ : Γ₂,
        inner ℂ ((laplacianOfAdjointPair d₁ d₁Adj d₂ d₂Adj φ : Γ₂) : H0 Γ₂) u =
          inner ℂ (φ : H0 Γ₂) (f : H0 Γ₂)) →
        ∃ u_sm : Γ₂, (u_sm : H0 Γ₂) = u)
    {α : Γ₂} (hα : d₂ α = 0) :
    ∃ (β : Γ₂) (η : Γ₁), d₂ β = 0 ∧ d₁Adj β = 0 ∧ α = β + d₁ η := by
  obtain ⟨β, γ, hΔβ, hα_eq, -⟩ :=
    exists_smooth_hodge_decomposition (laplacianOfAdjointPair d₁ d₁Adj d₂ d₂Adj)
      (laplacianOfAdjointPair_symm hAdj₁ hAdj₂) (laplacianOfAdjointPair_nonneg hAdj₁ hAdj₂)
      hJ hReg α
  obtain ⟨hd₁β, hd₂β⟩ := (laplacianOfAdjointPair_eq_zero_iff hAdj₁ hAdj₂ β).mp hΔβ
  have hd₂_d₁ : ∀ x : Γ₁, d₂ (d₁ x) = 0 := fun x ↦ by
    have h0 := LinearMap.congr_fun hComp x
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h0
  have hd₂_rem : d₂ (d₂Adj (d₂ γ)) = 0 := by
    have happly := congrArg d₂ hα_eq
    simp only [hα, map_add, laplacianOfAdjointPair_apply, hd₂β, hd₂_d₁, zero_add] at happly
    exact happly.symm
  have hd₂Adj_zero : d₂Adj (d₂ γ) = 0 := by
    refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
    rw [← hAdj₂ (d₂Adj (d₂ γ)) (d₂ γ), hd₂_rem, inner_zero_left]
  refine ⟨β, d₁Adj γ, hd₂β, hd₁β, ?_⟩
  rw [hα_eq, laplacianOfAdjointPair_apply, hd₂Adj_zero, add_zero]

end DolbeaultPair

/-! ### Section 2: Chart-Localized Elliptic Compactness Criterion -/

section EllipticCompactness

/-- **Norm-domination compactness criterion**: if `Φ : E →L[ℂ] G` is a compact operator and
`T : E →L[ℂ] F` into a Banach space `F` satisfies `‖T x‖ ≤ M * ‖Φ x‖` for all `x`, then `T` is
compact. -/
theorem isCompactOperator_of_norm_le_mul_isCompactOperator
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {T : E →L[ℂ] F} {Φ : E →L[ℂ] G} {M : ℝ} (hM : 0 ≤ M)
    (hΦ : IsCompactOperator Φ) (hLe : ∀ x : E, ‖T x‖ ≤ M * ‖Φ x‖) :
    IsCompactOperator T := by
  change IsCompactOperator (T : E →ₗ[ℂ] F)
  rw [isCompactOperator_iff_totallyBounded_image_closedBall (T : E →ₗ[ℂ] F) zero_lt_one]
  refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_
  have hΦ_tb : TotallyBounded ((Φ : E →ₗ[ℂ] G) '' Metric.closedBall 0 1) :=
    hΦ.totallyBounded_image_closedBall 1
  have hM1 : 0 < M + 1 := by linarith
  have hδ : 0 < ε / (M + 1) := div_pos hε hM1
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    Metric.finite_approx_of_totallyBounded hΦ_tb (ε / (M + 1)) hδ
  classical
  let pick : G → E := fun y ↦
    if h : y ∈ (Φ : E →ₗ[ℂ] G) '' Metric.closedBall 0 1 then h.choose else 0
  have hpick : ∀ y ∈ t, Φ (pick y) = y := fun y hy ↦ by
    have hmem : y ∈ (Φ : E →ₗ[ℂ] G) '' Metric.closedBall 0 1 := ht_sub hy
    simp only [pick, hmem, ↓reduceDIte]
    exact hmem.choose_spec.2
  refine ⟨(fun y ↦ T (pick y)) '' t, ht_fin.image _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hΦx : Φ x ∈ ⋃ y ∈ t, Metric.ball y (ε / (M + 1)) :=
    ht_cov ⟨x, hx, rfl⟩
  rw [Set.mem_iUnion₂] at hΦx
  obtain ⟨y, hy, hdist⟩ := hΦx
  rw [Set.mem_iUnion₂]
  refine ⟨T (pick y), ⟨y, hy, rfl⟩, ?_⟩
  simp only [ContinuousLinearMap.coe_coe]
  rw [Metric.mem_ball, dist_eq_norm, ← map_sub]
  have hΦdist : ‖Φ (x - pick y)‖ < ε / (M + 1) := by
    rw [map_sub, hpick y hy, ← dist_eq_norm]
    exact Metric.mem_ball.mp hdist
  calc ‖T (x - pick y)‖
      ≤ M * ‖Φ (x - pick y)‖ := hLe (x - pick y)
    _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hΦdist.le hM
    _ < (M + 1) * (ε / (M + 1)) := by nlinarith
    _ = ε := mul_div_cancel₀ ε hM1.ne'

/-- Inclusion of Bessel-potential spaces commutes with multiplication by a scalar Schwartz
function. -/
theorem inclusion_smulLeftCLM {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {r s : ℝ} (h : r ≤ s) (χ : 𝓢(CoordinateSpace n, ℂ)) (v : H^{s}(CoordinateSpace n, V)) :
    BesselPotentialSpace.inclusion h (BesselPotentialSpace.smulLeftCLM s χ v) =
      BesselPotentialSpace.smulLeftCLM r χ (BesselPotentialSpace.inclusion h v) :=
  BesselPotentialSpace.ext (by simp)

/-- If `χ' * χ = χ` pointwise, then multiplication by `χ'` fixes the range of multiplication by
`χ` on `H^s`. -/
theorem smulLeftCLM_smulLeftCLM_eq_of_mul_eq {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (s : ℝ) {χ χ' : 𝓢(CoordinateSpace n, ℂ)} (hχ' : ∀ x, χ' x * χ x = χ x)
    (v : H^{s}(CoordinateSpace n, V)) :
    BesselPotentialSpace.smulLeftCLM s χ' (BesselPotentialSpace.smulLeftCLM s χ v) =
      BesselPotentialSpace.smulLeftCLM s χ v := by
  refine BesselPotentialSpace.ext ?_
  simp only [BesselPotentialSpace.toDistr_smulLeftCLM]
  rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply χ.hasTemperateGrowth
    χ'.hasTemperateGrowth]
  have hmul : ((χ : CoordinateSpace n → ℂ) * (χ' : CoordinateSpace n → ℂ)) =
      (χ : CoordinateSpace n → ℂ) := funext fun x ↦ by
    simpa only [Pi.mul_apply, mul_comm] using hχ' x
  rw [hmul]

/-- **Chart-localized elliptic compactness criterion**: if `Γ` is covered by finitely many charts
equipped with elliptic order-`2` classical symbols `a i`, local compactly supported agreeing
symbols `a_loc i`, and nested Schwartz cutoffs `χ i, χ' i` satisfying the `L²` lower/upper bounds
and the `H¹` elliptic bound against the energy norm of `Δ`, then `energyInclusion Δ` is a compact
operator `H1 Δ →L[ℂ] H0 Γ`. -/
theorem isCompactOperator_energyInclusion_of_elliptic_charts
    {Γ : Type*} [NormedAddCommGroup Γ] [InnerProductSpace ℂ Γ]
    (Δ : Γ →ₗ[ℂ] Γ)
    (hSymm : ∀ u v : Γ, inner ℂ (Δ u) v = inner ℂ u (Δ v))
    (hNonneg : ∀ u : Γ, 0 ≤ (inner ℂ (Δ u) u).re)
    {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V]
    {ι : Type*} [Fintype ι]
    (locCut : ι → Γ →ₗ[ℂ] 𝓢(CoordinateSpace n, V))
    (χ χ' : ι → 𝓢(CoordinateSpace n, ℂ))
    (hχ : ∀ i, HasCompactSupport (χ i : CoordinateSpace n → ℂ))
    (hχ' : ∀ i x, χ' i x * χ i x = χ i x)
    (a a_loc : ι → ClassicalSymbol n V V 2)
    (ha_ell : ∀ i, (a i).IsElliptic)
    (ha_supp : ∀ i, (a_loc i).toSymbol.HasCompactSpatialSupport)
    (h_eq : ∀ i, ∀ x ∈ tsupport (χ i : CoordinateSpace n → ℂ), ∀ᶠ y in 𝓝 x,
      ∀ ξ, (a_loc i).toSymbol.coefficient (y, ξ) = (a i).toSymbol.coefficient (y, ξ))
    (hL2Lower : ∃ c > 0, ∀ u : Γ, c * ‖u‖ ^ 2 ≤
      ∑ i : ι, ‖BesselPotentialSpace.smulLeftCLM 0 (χ i)
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 (locCut i u))‖ ^ 2)
    (hL2Upper : ∀ i, ∃ C ≥ 0, ∀ u : Γ,
      ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (locCut i u)‖ ≤ C * ‖u‖)
    (hEllipticH1 : ∀ i, ∃ C ≥ 0, ∀ u : Γ,
      ‖(a_loc i).toSymbol.quantizeSobolev (ha_supp i) 1
        (SchwartzMap.toBesselPotentialSpaceCLM 1 2 (locCut i u))‖ ≤
        C * ‖EnergySpace.toEnergy (hSymm := hSymm) (hNonneg := hNonneg) u‖) :
    IsCompactOperator (energyInclusion Δ hSymm hNonneg) := by
  have hchart : ∀ i : ι, ∃ K : H1 Δ hSymm hNonneg →L[ℂ] H^{0}(CoordinateSpace n, V),
      IsCompactOperator K ∧ ∀ u : Γ,
        K (EnergySpace.toEnergy (hSymm := hSymm) (hNonneg := hNonneg) u : H1 Δ hSymm hNonneg) =
          BesselPotentialSpace.smulLeftCLM 0 (χ i)
            (SchwartzMap.toBesselPotentialSpaceCLM 0 2 (locCut i u)) := by
    intro i
    obtain ⟨C₀, hC₀, hEst⟩ :=
      ClassicalSymbol.exists_norm_smulLeftCLM_le_quantizeSobolev (ha_ell i) (ha_supp i)
        (hχ i) (h_eq i) (by norm_num : (0 : ℝ) ≤ 1)
    obtain ⟨C₁, hC₁, hUp⟩ := hL2Upper i
    obtain ⟨C₂, hC₂, hEl⟩ := hEllipticH1 i
    let rawMap : EnergySpace Δ hSymm hNonneg →ₗ[ℂ] H^{1}(CoordinateSpace n, V) :=
      (BesselPotentialSpace.smulLeftCLM 1 (χ i)).toLinearMap.comp
        ((SchwartzMap.toBesselPotentialSpaceCLM 1 2).toLinearMap.comp
          ((locCut i).comp
            (EnergySpace.equiv (hSymm := hSymm) (hNonneg := hNonneg)).symm.toLinearMap))
    have hraw_bd : ∀ u : EnergySpace Δ hSymm hNonneg, ‖rawMap u‖ ≤ (C₀ * (C₂ + C₁)) * ‖u‖ := by
      intro u
      have hv := hEst (SchwartzMap.toBesselPotentialSpaceCLM 1 2 (locCut i u.ofEnergy))
      rw [BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM] at hv
      have h1 : ‖(a_loc i).toSymbol.quantizeSobolev (ha_supp i) 1
          (SchwartzMap.toBesselPotentialSpaceCLM 1 2 (locCut i u.ofEnergy))‖ ≤ C₂ * ‖u‖ := by
        simpa only [EnergySpace.toEnergy_ofEnergy] using hEl u.ofEnergy
      have h2 : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (locCut i u.ofEnergy)‖ ≤ C₁ * ‖u‖ :=
        (hUp u.ofEnergy).trans (mul_le_mul_of_nonneg_left (EnergySpace.norm_ofEnergy_le u) hC₁)
      calc ‖rawMap u‖
          ≤ C₀ * (‖(a_loc i).toSymbol.quantizeSobolev (ha_supp i) 1
              (SchwartzMap.toBesselPotentialSpaceCLM 1 2 (locCut i u.ofEnergy))‖ +
            ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (locCut i u.ofEnergy)‖) := hv
        _ ≤ C₀ * (C₂ * ‖u‖ + C₁ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC₀
        _ = C₀ * (C₂ + C₁) * ‖u‖ := by ring
    let E_clm : H1 Δ hSymm hNonneg →L[ℂ] H^{1}(CoordinateSpace n, V) :=
      (LinearMap.mkContinuous rawMap (C₀ * (C₂ + C₁)) hraw_bd).fromCompletion
    let R_clm : H^{1}(CoordinateSpace n, V) →L[ℂ] H^{0}(CoordinateSpace n, V) :=
      BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 1) ∘L
        BesselPotentialSpace.smulLeftCLM 1 (χ' i)
    have hR_comp : IsCompactOperator R_clm :=
      BesselPotentialSpace.isCompactOperator_inclusion_comp_smulLeftCLM (χ' i)
        (by norm_num : (0 : ℝ) < 1)
    refine ⟨R_clm ∘L E_clm, hR_comp.comp_clm E_clm, fun u ↦ ?_⟩
    change R_clm (E_clm (EnergySpace.toEnergy (hSymm := hSymm) (hNonneg := hNonneg) u :
      H1 Δ hSymm hNonneg)) = _
    rw [ContinuousLinearMap.fromCompletion_apply_coe]
    change BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 1)
      (BesselPotentialSpace.smulLeftCLM 1 (χ' i)
        (BesselPotentialSpace.smulLeftCLM 1 (χ i)
          (SchwartzMap.toBesselPotentialSpaceCLM 1 2 (locCut i u)))) = _
    rw [smulLeftCLM_smulLeftCLM_eq_of_mul_eq 1 (hχ' i), inclusion_smulLeftCLM,
      BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]
  choose K hK_comp hK_apply using hchart
  let Φ : H1 Δ hSymm hNonneg →L[ℂ] (ι → H^{0}(CoordinateSpace n, V)) :=
    ContinuousLinearMap.pi K
  have hΦ_comp : IsCompactOperator Φ := IsCompactOperator.pi hK_comp
  obtain ⟨c, hc, hlow⟩ := hL2Lower
  set M : ℝ := Real.sqrt ((Fintype.card ι : ℝ) / c)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hLe : ∀ v : H1 Δ hSymm hNonneg, ‖energyInclusion Δ hSymm hNonneg v‖ ≤ M * ‖Φ v‖ := by
    intro v
    induction v using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih u =>
      rw [energyInclusion_coe, UniformSpace.Completion.norm_coe]
      have hsum : ∑ i : ι, ‖BesselPotentialSpace.smulLeftCLM 0 (χ i)
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 (locCut i u.ofEnergy))‖ ^ 2 ≤
          (Fintype.card ι : ℝ) * ‖Φ (u : H1 Δ hSymm hNonneg)‖ ^ 2 := by
        calc ∑ i : ι, ‖BesselPotentialSpace.smulLeftCLM 0 (χ i)
              (SchwartzMap.toBesselPotentialSpaceCLM 0 2 (locCut i u.ofEnergy))‖ ^ 2
            = ∑ i : ι, ‖Φ (u : H1 Δ hSymm hNonneg) i‖ ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [Φ, ContinuousLinearMap.pi_apply]
              rw [← hK_apply i u.ofEnergy, EnergySpace.toEnergy_ofEnergy]
          _ ≤ ∑ _i : ι, ‖Φ (u : H1 Δ hSymm hNonneg)‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact pow_le_pow_left₀ (norm_nonneg _)
                (norm_le_pi_norm (Φ (u : H1 Δ hSymm hNonneg)) i) 2
          _ = (Fintype.card ι : ℝ) * ‖Φ (u : H1 Δ hSymm hNonneg)‖ ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have hsq : ‖u.ofEnergy‖ ^ 2 ≤ (M * ‖Φ (u : H1 Δ hSymm hNonneg)‖) ^ 2 := by
        have hdiv : ‖u.ofEnergy‖ ^ 2 ≤
            ((Fintype.card ι : ℝ) / c) * ‖Φ (u : H1 Δ hSymm hNonneg)‖ ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hc]
          linarith [hlow u.ofEnergy, hsum]
        rw [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hc.le)]
        exact hdiv
      exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hM (norm_nonneg _))
        (by simpa [sq] using hsq)
  exact isCompactOperator_of_norm_le_mul_isCompactOperator hM hΦ_comp hLe

end EllipticCompactness

/-! ### Section 3: Local Interior Elliptic Regularity Bootstrap -/

section InteriorRegularity

/-- **Compactly supported Schwartz cutoff equal to `1` near a compact set.** Given an open set
`U ⊆ CoordinateSpace n` and a compact subset `K ⊆ U`, there exists a compactly supported scalar
Schwartz function `ψ : 𝓢(CoordinateSpace n, ℂ)` with `tsupport ψ ⊆ U` that equals `1` on a
neighborhood of `K`. -/
theorem exists_schwartz_bump_eq_one_nhds {n : ℕ} {U K : Set (CoordinateSpace n)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ ψ : 𝓢(CoordinateSpace n, ℂ),
      HasCompactSupport (ψ : CoordinateSpace n → ℂ) ∧
      tsupport (ψ : CoordinateSpace n → ℂ) ⊆ U ∧
      ∀ᶠ y in 𝓝ˢ K, ψ y = 1 := by
  have hrad : ∀ x : CoordinateSpace n, ∃ r : ℝ,
      0 < r ∧ (x ∈ K → Metric.closedBall x (2 * r) ⊆ U) := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
      refine ⟨ε / 3, by positivity, fun _ ↦ ?_⟩
      exact (Metric.closedBall_subset_ball (by linarith : 2 * (ε / 3) < ε)).trans hεU
    · exact ⟨1, one_pos, fun h ↦ (hx h).elim⟩
  choose r hr_pos hrU using hrad
  have hcov : K ⊆ ⋃ x ∈ K, Metric.ball x (r x) := fun x hx ↦
    Set.mem_biUnion hx (Metric.mem_ball_self (hr_pos x))
  obtain ⟨t, htK, ht_fin, ht_cov⟩ := hK.elim_finite_subcover_image
    (fun x _ ↦ Metric.isOpen_ball) hcov
  classical
  let s : Finset (CoordinateSpace n) := ht_fin.toFinset
  have hsK : ∀ x ∈ s, x ∈ K := fun x hx ↦ htK (ht_fin.mem_toFinset.mp hx)
  have hs_cov : K ⊆ ⋃ x ∈ s, Metric.ball x (r x) := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp (ht_cov hy)
    exact Set.mem_biUnion (ht_fin.mem_toFinset.mpr hx) hxy
  let b : ∀ x : CoordinateSpace n, ContDiffBump x := fun x ↦
    ⟨r x, 2 * r x, hr_pos x, by linarith [hr_pos x]⟩
  let f : CoordinateSpace n → ℝ := fun y ↦ 1 - ∏ x ∈ s, (1 - b x y)
  have hf_smooth : ContDiff ℝ ∞ f :=
    contDiff_const.sub (contDiff_prod fun x _ ↦ contDiff_const.sub (b x).contDiff)
  let C : Set (CoordinateSpace n) := ⋃ x ∈ s, Metric.closedBall x (2 * r x)
  have hC_compact : IsCompact C :=
    s.isCompact_biUnion fun x _ ↦ isCompact_closedBall x (2 * r x)
  have hC_sub : C ⊆ U := Set.iUnion₂_subset fun x hx ↦ hrU x (hsK x hx)
  have hf_supp_sub : Function.support f ⊆ C := by
    intro y hy
    by_contra hyC
    have hprod : ∏ x ∈ s, (1 - b x y) = 1 := by
      refine Finset.prod_eq_one fun x hx ↦ ?_
      have hnot : y ∉ Metric.closedBall x (2 * r x) := fun hmem ↦
        hyC (Set.mem_biUnion hx hmem)
      have hlt : 2 * r x < dist y x := not_le.mp (by simpa [Metric.mem_closedBall] using hnot)
      rw [(b x).zero_of_le_dist hlt.le, sub_zero]
    have hfy : f y = 0 := by simp [f, hprod]
    exact hy hfy
  have hf_tsupp_sub : tsupport f ⊆ C :=
    closure_minimal hf_supp_sub hC_compact.isClosed
  have hf_comp : HasCompactSupport f :=
    hC_compact.of_isClosed_subset isClosed_closure hf_tsupp_sub
  let ψ : 𝓢(CoordinateSpace n, ℂ) :=
    (hf_comp.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hf_smooth)
  have hψ_coe : ∀ y, ψ y = (f y : ℂ) := HasCompactSupport.toSchwartzMap_toFun _ _
  have hψ_supp_eq : Function.support (ψ : CoordinateSpace n → ℂ) = Function.support f := by
    ext y
    simp only [Function.mem_support, hψ_coe, ne_eq, Complex.ofReal_eq_zero]
  have hψ_tsupp : tsupport (ψ : CoordinateSpace n → ℂ) = tsupport f := by
    simp only [tsupport, hψ_supp_eq]
  refine ⟨ψ, ?_, hψ_tsupp ▸ hf_tsupp_sub.trans hC_sub, ?_⟩
  · rw [HasCompactSupport, hψ_tsupp]
    exact hf_comp
  · let W : Set (CoordinateSpace n) := ⋃ x ∈ s, Metric.ball x (r x)
    have hW_open : IsOpen W := isOpen_biUnion fun x _ ↦ Metric.isOpen_ball
    have hW_mem : W ∈ 𝓝ˢ K := hW_open.mem_nhdsSet.mpr hs_cov
    filter_upwards [hW_mem] with y hy
    obtain ⟨x₀, hx₀, hyx₀⟩ := Set.mem_iUnion₂.mp hy
    have hbx₀ : b x₀ y = 1 :=
      (b x₀).one_of_mem_closedBall (Metric.ball_subset_closedBall hyx₀)
    have hprod0 : ∏ x ∈ s, (1 - b x y) = 0 :=
      Finset.prod_eq_zero hx₀ (by rw [hbx₀, sub_self])
    rw [hψ_coe]
    simp [f, hprod0]

/-- **Pointwise Schwartz bump function.** Given an open set `U ⊆ CoordinateSpace n` and `x₀ ∈ U`,
there exists a compactly supported Schwartz function `χ : 𝓢(CoordinateSpace n, ℂ)` with
`tsupport χ ⊆ U` that equals `1` on a neighborhood of `x₀`. -/
theorem exists_schwartz_bump_one_nhds_point {n : ℕ} {U : Set (CoordinateSpace n)}
    {x₀ : CoordinateSpace n} (hU : IsOpen U) (hx₀ : x₀ ∈ U) :
    ∃ χ : 𝓢(CoordinateSpace n, ℂ),
      HasCompactSupport (χ : CoordinateSpace n → ℂ) ∧
      tsupport (χ : CoordinateSpace n → ℂ) ⊆ U ∧
      ∀ᶠ y in 𝓝 x₀, χ y = 1 := by
  obtain ⟨χ, hχ_comp, hχ_sub, hχ_one⟩ :=
    exists_schwartz_bump_eq_one_nhds hU isCompact_singleton (Set.singleton_subset_iff.mpr hx₀)
  refine ⟨χ, hχ_comp, hχ_sub, ?_⟩
  rwa [nhdsSet_singleton] at hχ_one

/-- **Nested compactly supported Schwartz cutoffs.** Given an open set `U ⊆ CoordinateSpace n`,
a compactly supported `χ₀ : 𝓢(CoordinateSpace n, ℂ)` with `tsupport χ₀ ⊆ U`, and `N : ℕ`, there
exists a chain `χ : Fin (N + 1) → 𝓢(CoordinateSpace n, ℂ)` with `χ 0 = χ₀`, each `χ k` compactly
supported in `U`, and `χ (k + 1) = 1` on a neighborhood of `tsupport (χ k)`. -/
theorem exists_nested_schwartz_bumps {n : ℕ} {U : Set (CoordinateSpace n)}
    (hU : IsOpen U) {χ₀ : 𝓢(CoordinateSpace n, ℂ)}
    (hχ₀ : HasCompactSupport (χ₀ : CoordinateSpace n → ℂ))
    (hχ₀U : tsupport (χ₀ : CoordinateSpace n → ℂ) ⊆ U) (N : ℕ) :
    ∃ χ : Fin (N + 1) → 𝓢(CoordinateSpace n, ℂ),
      χ 0 = χ₀ ∧
      (∀ k, HasCompactSupport (χ k : CoordinateSpace n → ℂ)) ∧
      (∀ k, tsupport (χ k : CoordinateSpace n → ℂ) ⊆ U) ∧
      (∀ k : Fin N, ∀ᶠ y in 𝓝ˢ (tsupport (χ k.castSucc : CoordinateSpace n → ℂ)),
        χ k.succ y = 1) := by
  induction N with
  | zero =>
    refine ⟨fun _ ↦ χ₀, rfl, fun _ ↦ hχ₀, fun _ ↦ hχ₀U, fun k ↦ Fin.elim0 k⟩
  | succ N ih =>
    obtain ⟨χ, h0, hcomp, hsub, hstep⟩ := ih
    obtain ⟨ψ, hψ_comp, hψ_sub, hψ_one⟩ :=
      exists_schwartz_bump_eq_one_nhds hU (hcomp (Fin.last N)) (hsub (Fin.last N))
    let χ' : Fin (N + 2) → 𝓢(CoordinateSpace n, ℂ) := Fin.snoc χ ψ
    refine ⟨χ', ?_, ?_, ?_, ?_⟩
    · simp only [χ', show (0 : Fin (N + 2)) = (0 : Fin (N + 1)).castSucc from rfl,
        Fin.snoc_castSucc, h0]
    · intro k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simpa only [χ', Fin.snoc_last] using hψ_comp
      · simpa only [χ', Fin.snoc_castSucc] using hcomp j
    · intro k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simpa only [χ', Fin.snoc_last] using hψ_sub
      · simpa only [χ', Fin.snoc_castSucc] using hsub j
    · intro k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · have hcast : (Fin.last N).castSucc = (Fin.last N : Fin (N + 1)).castSucc := rfl
        have hsucc : (Fin.last N).succ = Fin.last (N + 1) := Fin.succ_last N
        simpa only [χ', hcast, hsucc, Fin.snoc_castSucc, Fin.snoc_last] using hψ_one
      · have hcast : j.castSucc.castSucc = j.castSucc.castSucc := rfl
        have hsucc : j.castSucc.succ = j.succ.castSucc := Fin.succ_castSucc j
        simpa only [χ', hcast, hsucc, Fin.snoc_castSucc] using hstep j

/-- If `ψ = 1` on a neighborhood of `tsupport χ`, then `tsupport χ ⊆ tsupport ψ` and
`χ x * ψ x = χ x` for every `x`. -/
private theorem tsupport_subset_and_mul_eq_of_eventually_eq_one {n : ℕ}
    {χ ψ : 𝓢(CoordinateSpace n, ℂ)}
    (hψ : ∀ᶠ y in 𝓝ˢ (tsupport (χ : CoordinateSpace n → ℂ)), ψ y = 1) :
    tsupport (χ : CoordinateSpace n → ℂ) ⊆ tsupport (ψ : CoordinateSpace n → ℂ) ∧
      ∀ x, χ x * ψ x = χ x := by
  have h1 : ∀ x ∈ tsupport (χ : CoordinateSpace n → ℂ), ψ x = 1 :=
    fun x hx ↦ hψ.self_of_nhdsSet x hx
  refine ⟨fun x hx ↦ subset_tsupport _ (by rw [Function.mem_support, h1 x hx]; exact one_ne_zero),
    fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport (χ : CoordinateSpace n → ℂ)
  · rw [h1 x hx, mul_one]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

/-- **Interior Sobolev bootstrap (`H⁰ → H^k` for all `k : ℕ`).** Let `u₀ ∈ H⁰(ℝⁿ, V)` satisfy
the localized order-`2` elliptic equation with order-`1` commutator error on every nested cutoff
pair `(χ, ψ)` compactly supported inside an open set `U`. Then for every `k : ℕ` and every
compactly supported `χ₀` with `tsupport χ₀ ⊆ U`, `χ₀ u₀` lifts to `H^k(ℝⁿ, V)`. -/
theorem exists_memSobolev_nat_of_elliptic_bootstrap
    {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {u₀ : H^{0}(CoordinateSpace n, V)}
    {U : Set (CoordinateSpace n)} (hU : IsOpen U)
    {a : ClassicalSymbol n V V 2} (ha_ell : a.IsElliptic)
    (hEq : ∀ (χ ψ : 𝓢(CoordinateSpace n, ℂ)),
      HasCompactSupport (χ : CoordinateSpace n → ℂ) →
      HasCompactSupport (ψ : CoordinateSpace n → ℂ) →
      tsupport (χ : CoordinateSpace n → ℂ) ⊆ U →
      tsupport (ψ : CoordinateSpace n → ℂ) ⊆ U →
      (∀ᶠ y in 𝓝ˢ (tsupport (χ : CoordinateSpace n → ℂ)), ψ y = 1) →
      ∃ (a_loc : ClassicalSymbol n V V 2) (ha_supp : a_loc.toSymbol.HasCompactSpatialSupport)
        (c : Symbol n V V 1) (hc_supp : c.HasCompactSpatialSupport)
        (f : 𝓢(CoordinateSpace n, V)),
        (∀ x ∈ tsupport (χ : CoordinateSpace n → ℂ), ∀ᶠ y in 𝓝 x,
          ∀ ξ, a_loc.toSymbol.coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ)) ∧
        ∀ (s : ℝ) (hs : 0 ≤ s) (v w : H^{s}(CoordinateSpace n, V)),
          BesselPotentialSpace.inclusion hs v = BesselPotentialSpace.smulLeftCLM 0 χ u₀ →
          BesselPotentialSpace.inclusion hs w = BesselPotentialSpace.smulLeftCLM 0 ψ u₀ →
          a_loc.toSymbol.quantizeSobolev ha_supp s v =
            SchwartzMap.toBesselPotentialSpaceCLM (s - 2) 2 f +
              BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
                (c.quantizeSobolev hc_supp s w))
    {χ₀ : 𝓢(CoordinateSpace n, ℂ)}
    (hχ₀ : HasCompactSupport (χ₀ : CoordinateSpace n → ℂ))
    (hχ₀U : tsupport (χ₀ : CoordinateSpace n → ℂ) ⊆ U) :
    ∀ k : ℕ, ∃ v : H^{(k : ℝ)}(CoordinateSpace n, V),
      BesselPotentialSpace.inclusion (Nat.cast_nonneg k) v =
        BesselPotentialSpace.smulLeftCLM 0 χ₀ u₀ := by
  suffices hgen : ∀ (k : ℕ) (χ : 𝓢(CoordinateSpace n, ℂ)),
      HasCompactSupport (χ : CoordinateSpace n → ℂ) →
      tsupport (χ : CoordinateSpace n → ℂ) ⊆ U →
      ∃ v : H^{(k : ℝ)}(CoordinateSpace n, V),
        BesselPotentialSpace.inclusion (Nat.cast_nonneg k) v =
          BesselPotentialSpace.smulLeftCLM 0 χ u₀ from
    fun k ↦ hgen k χ₀ hχ₀ hχ₀U
  intro k
  induction k with
  | zero =>
    intro χ _ _
    refine ⟨BesselPotentialSpace.inclusion (le_of_eq Nat.cast_zero)
      (BesselPotentialSpace.smulLeftCLM 0 χ u₀), ?_⟩
    rw [BesselPotentialSpace.inclusion_inclusion, BesselPotentialSpace.inclusion_self]
  | succ k ih =>
    intro χ hχ hχU
    obtain ⟨φ, hφ0, hφ_comp, hφ_sub, hφ_step⟩ := exists_nested_schwartz_bumps hU hχ hχU 2
    set χ₁ : 𝓢(CoordinateSpace n, ℂ) := φ 1
    set χ₂ : 𝓢(CoordinateSpace n, ℂ) := φ 2
    have hstep01 : ∀ᶠ y in 𝓝ˢ (tsupport (χ : CoordinateSpace n → ℂ)), χ₁ y = 1 := by
      simpa only [show (0 : Fin 2).castSucc = 0 from rfl, show (0 : Fin 2).succ = 1 from rfl,
        hφ0] using hφ_step 0
    have hstep12 : ∀ᶠ y in 𝓝ˢ (tsupport (χ₁ : CoordinateSpace n → ℂ)), χ₂ y = 1 := by
      simpa only [show (1 : Fin 2).castSucc = 1 from rfl,
        show (1 : Fin 2).succ = 2 from rfl] using hφ_step 1
    obtain ⟨hsub01, hmul01⟩ := tsupport_subset_and_mul_eq_of_eventually_eq_one hstep01
    obtain ⟨a_loc, ha_supp, c, hc_supp, f, ha_eq, heqn⟩ :=
      hEq χ₁ χ₂ (hφ_comp 1) (hφ_comp 2) (hφ_sub 1) (hφ_sub 2) hstep12
    obtain ⟨v₁, hv₁⟩ := ih χ₁ (hφ_comp 1) (hφ_sub 1)
    obtain ⟨w₂, hw₂⟩ := ih χ₂ (hφ_comp 2) (hφ_sub 2)
    have hquant : a_loc.toSymbol.quantizeSobolev ha_supp (k : ℝ) v₁ =
        BesselPotentialSpace.inclusion
          (by push_cast; linarith : (k : ℝ) - 2 ≤ ((k + 1 : ℕ) : ℝ) - 2)
          (BesselPotentialSpace.inclusion
            (by push_cast; linarith : ((k + 1 : ℕ) : ℝ) - 2 ≤ (k : ℝ) - 1)
            (SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) - 1) 2 f +
              c.quantizeSobolev hc_supp (k : ℝ) w₂)) := by
      rw [BesselPotentialSpace.inclusion_inclusion, map_add,
        BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]
      exact heqn (k : ℝ) (Nat.cast_nonneg k) v₁ w₂ hv₁ hw₂
    have ha_eq₀ : ∀ x ∈ tsupport (χ : CoordinateSpace n → ℂ), ∀ᶠ y in 𝓝 x,
        ∀ ξ, a_loc.toSymbol.coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ) :=
      fun x hx ↦ ha_eq x (hsub01 hx)
    obtain ⟨v', hv'⟩ :=
      ClassicalSymbol.exists_inclusion_eq_smulLeftCLM_of_quantizeSobolev_eq
        ha_ell ha_supp hχ ha_eq₀
        (by exact_mod_cast Nat.le_succ k : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
        hquant
    refine ⟨v', ?_⟩
    calc BesselPotentialSpace.inclusion (Nat.cast_nonneg (k + 1)) v'
        = BesselPotentialSpace.inclusion (Nat.cast_nonneg k)
            (BesselPotentialSpace.inclusion (by exact_mod_cast Nat.le_succ k) v') := by
          rw [BesselPotentialSpace.inclusion_inclusion]
      _ = BesselPotentialSpace.inclusion (Nat.cast_nonneg k)
            (BesselPotentialSpace.smulLeftCLM (k : ℝ) χ v₁) := by rw [hv']
      _ = BesselPotentialSpace.smulLeftCLM 0 χ
            (BesselPotentialSpace.inclusion (Nat.cast_nonneg k) v₁) :=
          inclusion_smulLeftCLM (Nat.cast_nonneg k) χ v₁
      _ = BesselPotentialSpace.smulLeftCLM 0 χ (BesselPotentialSpace.smulLeftCLM 0 χ₁ u₀) := by
          rw [hv₁]
      _ = BesselPotentialSpace.smulLeftCLM 0 χ u₀ := by
          refine BesselPotentialSpace.ext ?_
          simp only [BesselPotentialSpace.toDistr_smulLeftCLM]
          rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply χ₁.hasTemperateGrowth
            χ.hasTemperateGrowth]
          have hmul : ((χ₁ : CoordinateSpace n → ℂ) * (χ : CoordinateSpace n → ℂ)) =
              (χ : CoordinateSpace n → ℂ) := funext fun x ↦ by
            simpa only [Pi.mul_apply, mul_comm] using hmul01 x
          rw [hmul]

/-- **Local interior `C^∞` elliptic regularity**: under the hypotheses of
`exists_memSobolev_nat_of_elliptic_bootstrap`, the localized `L²` function
`(BesselPotentialSpace.smulLeftCLM 0 χ₀ u₀).toLp` agrees almost everywhere with a smooth function
`g : CoordinateSpace n → V` (`ContDiff ℝ ∞ g`). -/
theorem exists_contDiff_ae_eq_near_of_elliptic_bootstrap
    {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {u₀ : H^{0}(CoordinateSpace n, V)}
    {U : Set (CoordinateSpace n)} (hU : IsOpen U)
    {a : ClassicalSymbol n V V 2} (ha_ell : a.IsElliptic)
    (hEq : ∀ (χ ψ : 𝓢(CoordinateSpace n, ℂ)),
      HasCompactSupport (χ : CoordinateSpace n → ℂ) →
      HasCompactSupport (ψ : CoordinateSpace n → ℂ) →
      tsupport (χ : CoordinateSpace n → ℂ) ⊆ U →
      tsupport (ψ : CoordinateSpace n → ℂ) ⊆ U →
      (∀ᶠ y in 𝓝ˢ (tsupport (χ : CoordinateSpace n → ℂ)), ψ y = 1) →
      ∃ (a_loc : ClassicalSymbol n V V 2) (ha_supp : a_loc.toSymbol.HasCompactSpatialSupport)
        (c : Symbol n V V 1) (hc_supp : c.HasCompactSpatialSupport)
        (f : 𝓢(CoordinateSpace n, V)),
        (∀ x ∈ tsupport (χ : CoordinateSpace n → ℂ), ∀ᶠ y in 𝓝 x,
          ∀ ξ, a_loc.toSymbol.coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ)) ∧
        ∀ (s : ℝ) (hs : 0 ≤ s) (v w : H^{s}(CoordinateSpace n, V)),
          BesselPotentialSpace.inclusion hs v = BesselPotentialSpace.smulLeftCLM 0 χ u₀ →
          BesselPotentialSpace.inclusion hs w = BesselPotentialSpace.smulLeftCLM 0 ψ u₀ →
          a_loc.toSymbol.quantizeSobolev ha_supp s v =
            SchwartzMap.toBesselPotentialSpaceCLM (s - 2) 2 f +
              BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
                (c.quantizeSobolev hc_supp s w))
    {χ₀ : 𝓢(CoordinateSpace n, ℂ)}
    (hχ₀ : HasCompactSupport (χ₀ : CoordinateSpace n → ℂ))
    (hχ₀U : tsupport (χ₀ : CoordinateSpace n → ℂ) ⊆ U) :
    ∃ g : CoordinateSpace n → V,
      ContDiff ℝ ∞ g ∧
      ((BesselPotentialSpace.smulLeftCLM 0 χ₀ u₀).toLp : CoordinateSpace n → V) =ᵐ[volume] g := by
  set w : H^{0}(CoordinateSpace n, V) := BesselPotentialSpace.smulLeftCLM 0 χ₀ u₀
  have hAll := exists_memSobolev_nat_of_elliptic_bootstrap hU ha_ell hEq hχ₀ hχ₀U
  have hw_distr : w.toDistr = (w.toLp : 𝓢'(CoordinateSpace n, V)) := by
    have hb := w.bessel_toDistr_eq_toLp
    rwa [TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply] at hb
  have hmem : ∀ k : ℕ,
      TemperedDistribution.MemSobolev (k : ℝ) 2 (w.toLp : 𝓢'(CoordinateSpace n, V)) := by
    intro k
    obtain ⟨v, hv⟩ := hAll k
    have hv_distr : v.toDistr = (w.toLp : 𝓢'(CoordinateSpace n, V)) := by
      rw [← hw_distr, show w = BesselPotentialSpace.inclusion (Nat.cast_nonneg k) v from hv.symm,
        BesselPotentialSpace.toDistr_inclusion]
    simpa only [hv_distr] using v.memSobolev_toDistr
  have hCm : ∀ m : ℕ, ∃ gm : CoordinateSpace n → V,
      ContDiff ℝ m gm ∧ (w.toLp : CoordinateSpace n → V) =ᵐ[volume] gm := by
    intro m
    let k : ℕ := Module.finrank ℝ (CoordinateSpace n) + m + 1
    have hlt : (Module.finrank ℝ (CoordinateSpace n) : ℝ) + 2 * (m : ℝ) < 2 * (k : ℝ) := by
      push_cast [k]
      linarith
    exact (hmem k).exists_contDiff_ae_eq hlt
  obtain ⟨g, hg0, hwg⟩ := hCm 0
  refine ⟨g, contDiff_infty.mpr fun m ↦ ?_, hwg⟩
  obtain ⟨gm, hgm, hwgm⟩ := hCm m
  have hae : g =ᵐ[volume] gm := hwg.symm.trans hwgm
  have heq : g = gm := (hg0.continuous.ae_eq_iff_eq volume hgm.continuous).mp hae
  exact heq ▸ hgm

end InteriorRegularity

end AlgebraicGeometry.Kollar
