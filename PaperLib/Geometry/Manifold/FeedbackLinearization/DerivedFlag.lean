/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.Diffeomorph

import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Calculus.FDeriv.Submodule
import TauCeti.Geometry.Manifold.Distribution.Levi
import TauCeti.Geometry.Manifold.Distribution.VectorBundle
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Derived Flags, Cauchy Bundles, and Signatures of Tangent Distributions

Differential-geometric invariants of tangent distributions on real normed vector spaces underlying
static and dynamic feedback linearization: germwise smooth sections, derived flags, Cauchy
characteristic, intersection, and fundamental bundles, derived velocity and signature invariants,
fundamental function families, local-frame characterizations, Jacobi involutivity of Cauchy
bundles, smooth partial-diffeomorphism naturality, and benchmarks on constant subspaces and
`TauCeti.standardContactDistribution ℝ`.

## Main definitions

- `PaperLib.Manifold.IsSmoothSectionAt`, `PaperLib.Manifold.derivedStep`,
  `PaperLib.Manifold.derivedFlag`.
- `PaperLib.Manifold.cauchyBundle`, `PaperLib.Manifold.intersectionBundle`,
  `PaperLib.Manifold.distAnnihilator`, `PaperLib.Manifold.cauchyAnnihilator`,
  `PaperLib.Manifold.intersectionAnnihilator`, `PaperLib.Manifold.iteratedAd`,
  `PaperLib.Manifold.fundamentalBundle`, `PaperLib.Manifold.pullbackDist`.
- `PaperLib.Manifold.derivedVelocity`, `PaperLib.Manifold.derivedSignature`,
  `PaperLib.Manifold.IsFundamentalFamilyOrderLt`, `PaperLib.Manifold.IsFundamentalFamilyTopOrder`.

## Main results

- `PaperLib.Manifold.derivedStep_eq_of_isDistributionFrameOn`,
  `PaperLib.Manifold.mem_cauchyBundle_iff_forall_of_isDistributionFrameOn`,
  `PaperLib.Manifold.mem_cauchyBundle_iff_frame`,
  `PaperLib.Manifold.lieBracket_mem_cauchyBundle_of_isDistributionFrameOn`,
  `PaperLib.Manifold.isInvolutiveDistributionOn_cauchyBundle`.
- `PaperLib.Manifold.derivedFlag_eq_pullbackDist`, `PaperLib.Manifold.cauchyBundle_eq_pullbackDist`,
  `PaperLib.Manifold.intersectionBundle_eq_pullbackDist`,
  `PaperLib.Manifold.fundamentalBundle_eq_pullbackDist`,
  `PaperLib.Manifold.derivedVelocity_eq_of_pullbackDist`,
  `PaperLib.Manifold.derivedSignature_eq_of_pullbackDist`,
  `PaperLib.Manifold.isFundamentalFamilyOrderLt_comp_iff`,
  `PaperLib.Manifold.isFundamentalFamilyTopOrder_comp_iff`.
- `PaperLib.Manifold.derivedStep_const`, `PaperLib.Manifold.cauchyBundle_const`,
  `PaperLib.Manifold.derivedStep_standardContactDistribution`,
  `PaperLib.Manifold.derivedFlag_one_standardContactDistribution`,
  `PaperLib.Manifold.cauchyBundle_standardContactDistribution`.

## References

- R. L. Bryant et al., *Exterior Differential Systems* (1991), Springer,
  doi:10.1007/978-1-4613-9714-4.
- R. B. Gardner and W. F. Shadwick, *The GS algorithm for exact linearization to Brunovsky normal
  form*, IEEE Trans. Automat. Control (1992), doi:10.1109/9.121623.
-/

public section

noncomputable section

open Filter Function Module Set VectorField
open scoped Bundle ContDiff Manifold Topology

namespace PaperLib.Manifold

/-! ### 1. Germwise smooth sections and the derived flag -/

section DerivedFlag

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D D₁ D₂ : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)}

/-- A vector field `X : E → E` is a germwise smooth section of a tangent distribution `D` at `p`
if `X` is `C^∞` at `p` and takes values in `D q` for all `q` in a neighborhood of `p`. -/
def IsSmoothSectionAt (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p))
    (p : E) (X : E → E) : Prop :=
  ContDiffAt ℝ ∞ X p ∧ ∀ᶠ q in 𝓝 p, (X q : TangentSpace 𝓘(ℝ, E) q) ∈ D q

theorem isSmoothSectionAt_def {p : E} {X : E → E} : IsSmoothSectionAt D p X =
    (ContDiffAt ℝ ∞ X p ∧ ∀ᶠ q in 𝓝 p, (X q : TangentSpace 𝓘(ℝ, E) q) ∈ D q) := by rfl

theorem isSmoothSectionAt_iff {p : E} {X : E → E} : IsSmoothSectionAt D p X ↔
    ContDiffAt ℝ ∞ X p ∧ ∀ᶠ q in 𝓝 p, (X q : TangentSpace 𝓘(ℝ, E) q) ∈ D q := by rfl

/-- A germwise smooth section of `D` at `p` belongs to `D p` at `p`. -/
theorem IsSmoothSectionAt.apply_mem {p : E} {X : E → E} (hX : IsSmoothSectionAt D p X) :
    (X p : TangentSpace 𝓘(ℝ, E) p) ∈ D p := hX.2.self_of_nhds

@[simp] theorem isSmoothSectionAt_zero (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p))
    (p : E) : IsSmoothSectionAt D p 0 :=
  ⟨contDiffAt_const, Eventually.of_forall fun q ↦ (D q).zero_mem⟩

/-- Germwise smooth sections of `D` at `p` are closed under addition. -/
theorem IsSmoothSectionAt.add {p : E} {X Y : E → E}
    (hX : IsSmoothSectionAt D p X) (hY : IsSmoothSectionAt D p Y) : IsSmoothSectionAt D p (X + Y) :=
  ⟨hX.1.add hY.1, hX.2.mp (hY.2.mono fun q hYq hXq ↦ (D q).add_mem hXq hYq)⟩

/-- Germwise smooth sections of `D` at `p` are closed under negation. -/
theorem IsSmoothSectionAt.neg {p : E} {X : E → E} (hX : IsSmoothSectionAt D p X) :
    IsSmoothSectionAt D p (-X) := ⟨hX.1.neg, hX.2.mono fun q hXq ↦ (D q).neg_mem hXq⟩

@[simp] theorem isSmoothSectionAt_neg_iff {p : E} {X : E → E} :
    IsSmoothSectionAt D p (-X) ↔ IsSmoothSectionAt D p X :=
  ⟨fun h ↦ neg_neg X ▸ h.neg, IsSmoothSectionAt.neg⟩

/-- Germwise smooth sections of `D` at `p` are closed under subtraction. -/
theorem IsSmoothSectionAt.sub {p : E} {X Y : E → E}
    (hX : IsSmoothSectionAt D p X) (hY : IsSmoothSectionAt D p Y) : IsSmoothSectionAt D p (X - Y) :=
  ⟨hX.1.sub hY.1, hX.2.mp (hY.2.mono fun q hYq hXq ↦ (D q).sub_mem hXq hYq)⟩

/-- Germwise smooth sections of `D` at `p` are closed under constant scalar multiplication. -/
theorem IsSmoothSectionAt.smul_const {p : E} {X : E → E}
    (hX : IsSmoothSectionAt D p X) (c : ℝ) : IsSmoothSectionAt D p (c • X) :=
  ⟨contDiffAt_const.smul hX.1, hX.2.mono fun q hXq ↦ (D q).smul_mem c hXq⟩

/-- Germwise smooth sections of `D` at `p` are closed under multiplication by `C^∞` scalar
functions at `p`. -/
theorem IsSmoothSectionAt.smul_fun {p : E} {X : E → E}
    (hX : IsSmoothSectionAt D p X) {f : E → ℝ} (hf : ContDiffAt ℝ ∞ f p) :
    IsSmoothSectionAt D p (f • X) := ⟨hf.smul hX.1, hX.2.mono fun q hXq ↦ (D q).smul_mem (f q) hXq⟩

/-- Monotonicity of `IsSmoothSectionAt` under eventual fiberwise inclusion. -/
theorem IsSmoothSectionAt.mono {p : E} {X : E → E}
    (hD : ∀ᶠ q in 𝓝 p, D₁ q ≤ D₂ q) (hX : IsSmoothSectionAt D₁ p X) :
    IsSmoothSectionAt D₂ p X := ⟨hX.1, hX.2.mp (hD.mono fun _ hle hXq ↦ hle hXq)⟩

/-- Congruence of `IsSmoothSectionAt` under eventual equality of distributions near `p`. -/
theorem isSmoothSectionAt_congr_nhds {p : E} (hD : ∀ᶠ q in 𝓝 p, D₁ q = D₂ q) {X : E → E} :
    IsSmoothSectionAt D₁ p X ↔ IsSmoothSectionAt D₂ p X :=
  ⟨fun h ↦ h.mono (hD.mono fun _ heq ↦ heq.le), fun h ↦ h.mono (hD.mono fun _ heq ↦ heq.ge)⟩

/-- Congruence of `IsSmoothSectionAt` under eventual equality of vector fields near `p`. -/
theorem IsSmoothSectionAt.congr_eventuallyEq {p : E} {X₁ X₂ : E → E}
    (hX : IsSmoothSectionAt D p X₁) (heq : X₂ =ᶠ[𝓝 p] X₁) : IsSmoothSectionAt D p X₂ :=
  ⟨hX.1.congr_of_eventuallyEq heq, hX.2.mp (heq.mono fun _ hq h₁ ↦ hq ▸ h₁)⟩

/-- Single derived step `D^{(1)}_p = D_p + span {[X, Y](p) | X, Y smooth sections of D at p}` of a
tangent distribution `D` at `p`. -/
def derivedStep (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)) (p : E) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, E) p) :=
  D p ⊔ Submodule.span ℝ {w : TangentSpace 𝓘(ℝ, E) p |
    ∃ X Y : E → E, IsSmoothSectionAt D p X ∧ IsSmoothSectionAt D p Y ∧
      ((VectorField.lieBracket ℝ X Y p : E) : TangentSpace 𝓘(ℝ, E) p) = w}

theorem derivedStep_def (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)) (p : E) :
    derivedStep D p = D p ⊔ Submodule.span ℝ {w : TangentSpace 𝓘(ℝ, E) p |
      ∃ X Y : E → E, IsSmoothSectionAt D p X ∧ IsSmoothSectionAt D p Y ∧
        ((VectorField.lieBracket ℝ X Y p : E) : TangentSpace 𝓘(ℝ, E) p) = w} := by rfl

/-- Every distribution is contained in its first derived step. -/
theorem le_derivedStep (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)) (p : E) :
    D p ≤ derivedStep D p := le_sup_left

/-- The Lie bracket at `p` of two germwise smooth sections of `D` at `p` belongs to
`derivedStep D p`. -/
theorem lieBracket_mem_derivedStep {p : E} {X Y : E → E}
    (hX : IsSmoothSectionAt D p X) (hY : IsSmoothSectionAt D p Y) :
    ((VectorField.lieBracket ℝ X Y p : E) : TangentSpace 𝓘(ℝ, E) p) ∈ derivedStep D p :=
  (le_sup_right : _ ≤ derivedStep D p) (Submodule.subset_span ⟨X, Y, hX, hY, rfl⟩)

/-- Local congruence of `derivedStep`: two distributions that agree on a neighborhood of `p` have
the same derived step at `p`. -/
theorem derivedStep_congr_nhds {p : E} (hD : ∀ᶠ q in 𝓝 p, D₁ q = D₂ q) :
    derivedStep D₁ p = derivedStep D₂ p := by
  have hset : {w : TangentSpace 𝓘(ℝ, E) p |
      ∃ X Y : E → E, IsSmoothSectionAt D₁ p X ∧ IsSmoothSectionAt D₁ p Y ∧
        ((VectorField.lieBracket ℝ X Y p : E) : TangentSpace 𝓘(ℝ, E) p) = w} =
    {w : TangentSpace 𝓘(ℝ, E) p |
      ∃ X Y : E → E, IsSmoothSectionAt D₂ p X ∧ IsSmoothSectionAt D₂ p Y ∧
        ((VectorField.lieBracket ℝ X Y p : E) : TangentSpace 𝓘(ℝ, E) p) = w} := by
    ext w; simp only [Set.mem_ofPred, isSmoothSectionAt_congr_nhds hD]
  rw [derivedStep_def, derivedStep_def, hD.self_of_nhds, hset]

/-- The iterated derived flag `D^{(j)}` of a tangent distribution `D`, defined recursively by
`D^{(0)} = D` and `D^{(j + 1)} = derivedStep D^{(j)}`. -/
def derivedFlag (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)) :
    ℕ → (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)
  | 0 => D | j + 1 => derivedStep (derivedFlag D j)

@[simp] theorem derivedFlag_zero (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)) :
    derivedFlag D 0 = D := by rfl

theorem derivedFlag_succ (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)) (j : ℕ) :
    derivedFlag D (j + 1) = derivedStep (derivedFlag D j) := by rfl

/-- Successive terms of `derivedFlag` form an ascending chain at each point. -/
theorem derivedFlag_le_succ (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)) (j : ℕ)
    (p : E) : derivedFlag D j p ≤ derivedFlag D (j + 1) p := le_derivedStep (derivedFlag D j) p

/-- Monotonicity of `derivedFlag` with respect to the filtration index. -/
theorem derivedFlag_mono (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p))
    {i j : ℕ} (hij : i ≤ j) (p : E) : derivedFlag D i p ≤ derivedFlag D j p :=
  monotone_nat_of_le_succ (fun m ↦ derivedFlag_le_succ D m p) hij

/-- Local congruence of `derivedFlag`: if two distributions agree in a neighborhood of `p`, then
all stages of their derived flags agree at `p`. -/
theorem derivedFlag_congr_nhds {p : E} (hD : ∀ᶠ q in 𝓝 p, D₁ q = D₂ q) (j : ℕ) :
    derivedFlag D₁ j p = derivedFlag D₂ j p := by
  induction j generalizing p with
  | zero => exact hD.self_of_nhds
  | succ _ ih => exact derivedStep_congr_nhds (hD.eventually_nhds.mono fun _ hq ↦ ih hq)

end DerivedFlag

/-! ### 2. Cauchy bundle, intersection bundles, annihilators, and fundamental bundle -/

section CauchyAndFundamental

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D D₁ D₂ : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)}

/-- The Cauchy characteristic bundle `Char D` of a tangent distribution `D`: at `p`, it consists of
vectors `v ∈ D p` realized at `p` by a germwise smooth section `X` of `D` whose Lie bracket at `p`
with every germwise smooth section `Y` of `D` stays in `D p`. -/
def cauchyBundle (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)) (p : E) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, E) p) where
  carrier := {v : TangentSpace 𝓘(ℝ, E) p | v ∈ D p ∧
    ∃ X : E → E, IsSmoothSectionAt D p X ∧ (X p : TangentSpace 𝓘(ℝ, E) p) = v ∧
      ∀ Y : E → E, IsSmoothSectionAt D p Y →
        ((VectorField.lieBracket ℝ X Y p : E) : TangentSpace 𝓘(ℝ, E) p) ∈ D p}
  zero_mem' := ⟨(D p).zero_mem, 0, isSmoothSectionAt_zero D p, rfl, fun Y _ ↦ by
    have h0 : VectorField.lieBracket ℝ (0 : E → E) Y p = 0 := by simp
    rw [h0]; exact (D p).zero_mem⟩
  add_mem' {v₁ v₂} hv₁ hv₂ := by
    obtain ⟨hv₁D, X₁, hX₁, hX₁p, hbr₁⟩ := hv₁; obtain ⟨hv₂D, X₂, hX₂, hX₂p, hbr₂⟩ := hv₂
    refine ⟨(D p).add_mem hv₁D hv₂D, X₁ + X₂, hX₁.add hX₂, ?_, fun Y hY ↦ ?_⟩
    · rw [← hX₁p, ← hX₂p]; rfl
    · rw [VectorField.lieBracket_add_left (hX₁.1.differentiableAt (by simp))
        (hX₂.1.differentiableAt (by simp))]; exact (D p).add_mem (hbr₁ Y hY) (hbr₂ Y hY)
  smul_mem' c {v} hv := by
    obtain ⟨hvD, X, hX, hXp, hbr⟩ := hv
    refine ⟨(D p).smul_mem c hvD, c • X, hX.smul_const c, ?_, fun Y hY ↦ ?_⟩
    · rw [← hXp]; rfl
    · rw [VectorField.lieBracket_const_smul_left (hX.1.differentiableAt (by simp))]
      exact (D p).smul_mem c (hbr Y hY)

theorem mem_cauchyBundle_iff {p : E} {v : TangentSpace 𝓘(ℝ, E) p} :
    v ∈ cauchyBundle D p ↔ v ∈ D p ∧
      ∃ X : E → E, IsSmoothSectionAt D p X ∧ (X p : TangentSpace 𝓘(ℝ, E) p) = v ∧
        ∀ Y : E → E, IsSmoothSectionAt D p Y →
          ((VectorField.lieBracket ℝ X Y p : E) : TangentSpace 𝓘(ℝ, E) p) ∈ D p := by rfl

/-- The Cauchy bundle of `D` is contained in `D`. -/
theorem cauchyBundle_le (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)) (p : E) :
    cauchyBundle D p ≤ D p := fun _ hv ↦ hv.1

/-- Local congruence of `cauchyBundle`: distributions agreeing near `p` have identical Cauchy
fibers at `p`. -/
theorem cauchyBundle_congr_nhds {p : E} (hD : ∀ᶠ q in 𝓝 p, D₁ q = D₂ q) :
    cauchyBundle D₁ p = cauchyBundle D₂ p := by
  ext v; simp only [mem_cauchyBundle_iff, hD.self_of_nhds, isSmoothSectionAt_congr_nhds hD]

/-- The `i`-th intersection bundle `Char D^{(i)}_{i-1} = D^{(i-1)} ⊓ Char D^{(i)}` of a tangent
distribution `D`. For `1 ≤ i`, `i - 1` is the predecessor derived stage `D^{(i - 1)}`. -/
def intersectionBundle (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p))
    (i : ℕ) (p : E) : Submodule ℝ (TangentSpace 𝓘(ℝ, E) p) :=
  derivedFlag D (i - 1) p ⊓ cauchyBundle (derivedFlag D i) p

theorem intersectionBundle_def (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p))
    (i : ℕ) (p : E) :
    intersectionBundle D i p = derivedFlag D (i - 1) p ⊓ cauchyBundle (derivedFlag D i) p := by rfl

theorem intersectionBundle_succ (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p))
    (j : ℕ) (p : E) :
    intersectionBundle D (j + 1) p =
      derivedFlag D j p ⊓ cauchyBundle (derivedFlag D (j + 1)) p := by rfl

/-- Local congruence of `intersectionBundle` under eventual equality of distributions near `p`. -/
theorem intersectionBundle_congr_nhds {p : E} (hD : ∀ᶠ q in 𝓝 p, D₁ q = D₂ q) (i : ℕ) :
    intersectionBundle D₁ i p = intersectionBundle D₂ i p := by
  rw [intersectionBundle_def, intersectionBundle_def, derivedFlag_congr_nhds hD (i - 1),
    cauchyBundle_congr_nhds (hD.eventually_nhds.mono fun _ hq ↦ derivedFlag_congr_nhds hq i)]

/-- Pointwise continuous-covector annihilator `ann(S_p) ≤ (E →L[ℝ] ℝ)` of a tangent distribution
`S` at `p`. -/
def distAnnihilator (S : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)) (p : E) :
    Submodule ℝ (E →L[ℝ] ℝ) where
  carrier := {α : E →L[ℝ] ℝ | ∀ v ∈ S p, α (v : E) = 0}
  zero_mem' _ _ := rfl
  add_mem' {α β} hα hβ v hv := by change α (v : E) + β (v : E) = 0; rw [hα v hv, hβ v hv, add_zero]
  smul_mem' c {α} hα v hv := by change c * α (v : E) = 0; rw [hα v hv, mul_zero]

@[simp] theorem mem_distAnnihilator {S : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)}
    {p : E} {α : E →L[ℝ] ℝ} : α ∈ distAnnihilator S p ↔ ∀ v ∈ S p, α (v : E) = 0 := by rfl

/-- Antitonicity of `distAnnihilator`: larger tangent subspaces have smaller annihilators. -/
theorem distAnnihilator_anti {S₁ S₂ : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)}
    {p : E} (h : S₁ p ≤ S₂ p) : distAnnihilator S₂ p ≤ distAnnihilator S₁ p :=
  fun _ hα v hv ↦ hα v (h hv)

/-- Codistribution `Ξ^{(i)}_p = ann(Char D^{(i)}_p)` annihilating the `i`-th Cauchy bundle. -/
def cauchyAnnihilator (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p))
    (i : ℕ) (p : E) : Submodule ℝ (E →L[ℝ] ℝ) :=
  distAnnihilator (cauchyBundle (derivedFlag D i)) p

theorem cauchyAnnihilator_def (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)) (i : ℕ)
    (p : E) : cauchyAnnihilator D i p = distAnnihilator (cauchyBundle (derivedFlag D i)) p := by
  rfl

/-- Codistribution `Ξ^{(i)}_{i-1,p} = ann(Char D^{(i)}_{i-1,p})` annihilating the `i`-th
intersection bundle. -/
def intersectionAnnihilator (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p))
    (i : ℕ) (p : E) : Submodule ℝ (E →L[ℝ] ℝ) := distAnnihilator (intersectionBundle D i) p

theorem intersectionAnnihilator_def (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)) (i : ℕ)
    (p : E) : intersectionAnnihilator D i p = distAnnihilator (intersectionBundle D i) p := by rfl

/-- Since `intersectionBundle D i p ≤ cauchyBundle (derivedFlag D i) p`, `Ξ^{(i)}_p` is a
submodule of `Ξ^{(i)}_{i-1,p}`. -/
theorem cauchyAnnihilator_le_intersectionAnnihilator
    (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)) (i : ℕ) (p : E) :
    cauchyAnnihilator D i p ≤ intersectionAnnihilator D i p := distAnnihilator_anti inf_le_right

/-- Iterated Lie-bracket adjoint operator `ad(Z)^s(X)` along a vector field `Z : E → E`. -/
def iteratedAd (Z : E → E) : ℕ → (E → E) → (E → E)
  | 0 => id | s + 1 => fun X ↦ VectorField.lieBracket ℝ Z (iteratedAd Z s X)

@[simp] theorem iteratedAd_zero (Z : E → E) : iteratedAd Z 0 = id := by rfl

theorem iteratedAd_succ (Z : E → E) (s : ℕ) (X : E → E) :
    iteratedAd Z (s + 1) X = VectorField.lieBracket ℝ Z (iteratedAd Z s X) := by rfl

/-- Eventual equality of vector fields near `p` is preserved under `iteratedAd`. -/
theorem iteratedAd_eventuallyEq {Z₁ Z₂ X₁ X₂ : E → E} {p : E}
    (hZ : Z₁ =ᶠ[𝓝 p] Z₂) (hX : X₁ =ᶠ[𝓝 p] X₂) (s : ℕ) :
    iteratedAd Z₁ s X₁ =ᶠ[𝓝 p] iteratedAd Z₂ s X₂ := by
  induction s with | zero => exact hX | succ _ ih => exact hZ.lieBracket_vectorField ih

/-- The fundamental (highest-order) bundle `Π^{(k)}_p` generated by `ad(Z)^s(Π^0)` for `0 ≤ s < k`,
where `Π^0 = intersectionBundle D 1 = D ⊓ Char D^{(1)}`. -/
def fundamentalBundle (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p))
    (Z : E → E) (k : ℕ) (p : E) : Submodule ℝ (TangentSpace 𝓘(ℝ, E) p) :=
  ⨆ s ∈ Finset.range k, Submodule.span ℝ {w : TangentSpace 𝓘(ℝ, E) p |
    ∃ X : E → E, IsSmoothSectionAt (intersectionBundle D 1) p X ∧
      ((iteratedAd Z s X p : E) : TangentSpace 𝓘(ℝ, E) p) = w}

theorem fundamentalBundle_def (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)) (Z : E → E)
    (k : ℕ) (p : E) : fundamentalBundle D Z k p =
      ⨆ s ∈ Finset.range k, Submodule.span ℝ {w : TangentSpace 𝓘(ℝ, E) p |
        ∃ X : E → E, IsSmoothSectionAt (intersectionBundle D 1) p X ∧
          ((iteratedAd Z s X p : E) : TangentSpace 𝓘(ℝ, E) p) = w} := by rfl

@[simp] theorem fundamentalBundle_zero (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p))
    (Z : E → E) (p : E) : fundamentalBundle D Z 0 p = ⊥ := by simp [fundamentalBundle_def]

/-- Any `s`-fold iterated adjoint `ad(Z)^s X(p)` of a smooth section `X` of `intersectionBundle D 1`
with `s < k` lies in `fundamentalBundle D Z k p`. -/
theorem iteratedAd_mem_fundamentalBundle {Z : E → E} {k s : ℕ} {p : E} (hs : s < k)
    {X : E → E} (hX : IsSmoothSectionAt (intersectionBundle D 1) p X) :
    ((iteratedAd Z s X p : E) : TangentSpace 𝓘(ℝ, E) p) ∈ fundamentalBundle D Z k p := by
  rw [fundamentalBundle_def]
  refine le_iSup₂ (f := fun m (_ : m ∈ Finset.range k) ↦ Submodule.span ℝ
    {w : TangentSpace 𝓘(ℝ, E) p | ∃ Y : E → E, IsSmoothSectionAt (intersectionBundle D 1) p Y ∧
      ((iteratedAd Z m Y p : E) : TangentSpace 𝓘(ℝ, E) p) = w}) s (Finset.mem_range.mpr hs) ?_
  exact Submodule.subset_span ⟨X, hX, rfl⟩

/-- Local congruence of `fundamentalBundle` under eventual equality of `D` and `Z` near `p`. -/
theorem fundamentalBundle_congr_nhds {Z₁ Z₂ : E → E} {p : E}
    (hD : ∀ᶠ q in 𝓝 p, D₁ q = D₂ q) (hZ : Z₁ =ᶠ[𝓝 p] Z₂) (k : ℕ) :
    fundamentalBundle D₁ Z₁ k p = fundamentalBundle D₂ Z₂ k p := by
  have hint : ∀ᶠ q in 𝓝 p, intersectionBundle D₁ 1 q = intersectionBundle D₂ 1 q :=
    hD.eventually_nhds.mono fun _ hq ↦ intersectionBundle_congr_nhds hq 1
  rw [fundamentalBundle_def, fundamentalBundle_def]
  refine iSup_congr fun s ↦ iSup_congr fun _ ↦ congrArg (Submodule.span ℝ) ?_
  ext w; refine exists_congr fun X ↦ and_congr (isSmoothSectionAt_congr_nhds hint) ?_
  rw [(iteratedAd_eventuallyEq hZ (EventuallyEq.refl _ X) s).self_of_nhds]

end CauchyAndFundamental

/-! ### 3. Velocity, signature, and fundamental function families -/

section VelocityAndSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D D₁ D₂ : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)}

/-- The derived velocity `Δ_{j+1}(p) = dim D^{(j+1)}_p - dim D^{(j)}_p` at step `j : Fin k` for a
distribution `D` whose derived-flag fibers are finite-dimensional (in particular when
`[FiniteDimensional ℝ E]`). -/
def derivedVelocity (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p))
    (k : ℕ) (p : E) (j : Fin k) : ℤ :=
  (Module.finrank ℝ (derivedFlag D (j.val + 1) p) : ℤ) -
    (Module.finrank ℝ (derivedFlag D j.val p) : ℤ)

theorem derivedVelocity_def (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)) (k : ℕ) (p : E)
    (j : Fin k) : derivedVelocity D k p j =
      (Module.finrank ℝ (derivedFlag D (j.val + 1) p) : ℤ) -
        (Module.finrank ℝ (derivedFlag D j.val p) : ℤ) := by rfl

/-- Local congruence of `derivedVelocity` under eventual equality of distributions near `p`. -/
theorem derivedVelocity_congr_nhds {p : E} (hD : ∀ᶠ q in 𝓝 p, D₁ q = D₂ q) (k : ℕ) (j : Fin k) :
    derivedVelocity D₁ k p j = derivedVelocity D₂ k p j := by
  rw [derivedVelocity_def, derivedVelocity_def, derivedFlag_congr_nhds hD (j.val + 1),
    derivedFlag_congr_nhds hD j.val]

/-- On a finite-dimensional space `E`, every derived-velocity entry is nonnegative. -/
theorem derivedVelocity_nonneg [FiniteDimensional ℝ E]
    (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)) (k : ℕ) (p : E) (j : Fin k) :
    0 ≤ derivedVelocity D k p j := by
  rw [derivedVelocity_def, sub_nonneg]
  exact Nat.cast_le.mpr (Submodule.finrank_mono (derivedFlag_le_succ D j.val p))

/-- The deceleration (or Brunovsky signature) `ρ_{j+1}(p)` at step `j : Fin k` of a distribution
`D` of derived length `k`: equal to `-(Δ_{j+2} - Δ_{j+1})` when `j + 1 < k`, and `Δ_k` at the top
index `j + 1 = k`. -/
def derivedSignature (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p))
    (k : ℕ) (p : E) (j : Fin k) : ℤ :=
  if h : j.val + 1 < k then -(derivedVelocity D k p ⟨j.val + 1, h⟩ - derivedVelocity D k p j)
  else derivedVelocity D k p j

theorem derivedSignature_def (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)) (k : ℕ) (p : E)
    (j : Fin k) : derivedSignature D k p j =
      if h : j.val + 1 < k then -(derivedVelocity D k p ⟨j.val + 1, h⟩ - derivedVelocity D k p j)
      else derivedVelocity D k p j := by rfl

/-- Below the top order (`j.val + 1 < k`), `derivedSignature` is minus the forward difference of
`derivedVelocity`. -/
theorem derivedSignature_of_succ_lt (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)) {k : ℕ}
    (p : E) (j : Fin k) (h : j.val + 1 < k) : derivedSignature D k p j =
      -(derivedVelocity D k p ⟨j.val + 1, h⟩ - derivedVelocity D k p j) := by
  rw [derivedSignature_def, dite_eq_left_of_eq_true (eq_true h)]

/-- At the top order (`j.val + 1 = k`), `derivedSignature` equals the top velocity `Δ_k`. -/
theorem derivedSignature_of_succ_eq (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)) {k : ℕ}
    (p : E) (j : Fin k) (h : j.val + 1 = k) :
    derivedSignature D k p j = derivedVelocity D k p j := by
  have hnot : ¬ j.val + 1 < k := by omega
  rw [derivedSignature_def, dite_eq_right_of_eq_false (eq_false hnot)]

/-- Local congruence of `derivedSignature` under eventual equality of distributions near `p`. -/
theorem derivedSignature_congr_nhds {p : E} (hD : ∀ᶠ q in 𝓝 p, D₁ q = D₂ q) (k : ℕ) (j : Fin k) :
    derivedSignature D₁ k p j = derivedSignature D₂ k p j := by
  rw [derivedSignature_def, derivedSignature_def]
  split_ifs <;> simp only [derivedVelocity_congr_nhds hD]

/-- A family `φ : Fin ρ → E → ℝ` consists of fundamental functions of order `j` (`j < k`) on `U` if
each `φ ℓ` is `C^∞` on `U`, its differential at every `p ∈ U` lies in `Ξ^{(j)}_{j-1,p}`, and the
cosets of `d(φ ℓ)_p` in `Ξ^{(j)}_{j-1,p} / Ξ^{(j)}_p` are linearly independent over `ℝ`. -/
def IsFundamentalFamilyOrderLt (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p))
    (j : ℕ) (U : Set E) {ρ : ℕ} (φ : Fin ρ → E → ℝ) : Prop :=
  (∀ ℓ, ContDiffOn ℝ ∞ (φ ℓ) U) ∧
    ∀ p ∈ U, ∃ hmem : ∀ ℓ, fderiv ℝ (φ ℓ) p ∈ intersectionAnnihilator D j p,
      LinearIndependent ℝ (fun ℓ : Fin ρ ↦
        Submodule.Quotient.mk
          (p := (cauchyAnnihilator D j p).comap (intersectionAnnihilator D j p).subtype)
          (⟨fderiv ℝ (φ ℓ) p, hmem ℓ⟩ : intersectionAnnihilator D j p))

theorem isFundamentalFamilyOrderLt_def (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p))
    (j : ℕ) (U : Set E) {ρ : ℕ} (φ : Fin ρ → E → ℝ) :
    IsFundamentalFamilyOrderLt D j U φ =
      ((∀ ℓ, ContDiffOn ℝ ∞ (φ ℓ) U) ∧
        ∀ p ∈ U, ∃ hmem : ∀ ℓ, fderiv ℝ (φ ℓ) p ∈ intersectionAnnihilator D j p,
          LinearIndependent ℝ (fun ℓ : Fin ρ ↦
            Submodule.Quotient.mk
              (p := (cauchyAnnihilator D j p).comap (intersectionAnnihilator D j p).subtype)
              (⟨fderiv ℝ (φ ℓ) p, hmem ℓ⟩ : intersectionAnnihilator D j p))) := by rfl

/-- Singleton (`ρ = 1`) characterization of `IsFundamentalFamilyOrderLt`. -/
theorem isFundamentalFamilyOrderLt_singleton_iff {j : ℕ} {U : Set E} {φ : Fin 1 → E → ℝ} :
    IsFundamentalFamilyOrderLt D j U φ ↔ ContDiffOn ℝ ∞ (φ 0) U ∧
      ∀ p ∈ U, fderiv ℝ (φ 0) p ∈ intersectionAnnihilator D j p ∧
        fderiv ℝ (φ 0) p ∉ cauchyAnnihilator D j p := by
  rw [isFundamentalFamilyOrderLt_def, Unique.forall_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun p _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hmem, hlin⟩; refine ⟨hmem 0, ?_⟩
    simpa [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] using
      linearIndependent_unique_iff.mp hlin
  · rintro ⟨hmem0, hnot⟩; refine ⟨Unique.forall_iff.mpr hmem0, linearIndependent_unique_iff.mpr ?_⟩
    simpa [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] using hnot

/-- A family `φ : Fin ρ → E → ℝ` consists of top-order (`k`) fundamental functions on `U` relative
to `Z` and time coordinate `tCoord` if each `φ ℓ` is `C^∞` on `U`, its differential at every
`p ∈ U` annihilates `fundamentalBundle D Z k p`, and `(dt_p, d(φ 0)_p, …, d(φ (ρ - 1))_p)` is
linearly independent over `ℝ`. -/
def IsFundamentalFamilyTopOrder (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p))
    (Z : E → E) (tCoord : E → ℝ) (k : ℕ) (U : Set E) {ρ : ℕ} (φ : Fin ρ → E → ℝ) : Prop :=
  (∀ ℓ, ContDiffOn ℝ ∞ (φ ℓ) U) ∧
    ∀ p ∈ U, (∀ ℓ, fderiv ℝ (φ ℓ) p ∈ distAnnihilator (fundamentalBundle D Z k) p) ∧
      LinearIndependent ℝ (Fin.cons (fderiv ℝ tCoord p) (fun ℓ ↦ fderiv ℝ (φ ℓ) p))

theorem isFundamentalFamilyTopOrder_def (D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p))
    (Z : E → E) (tCoord : E → ℝ) (k : ℕ) (U : Set E) {ρ : ℕ} (φ : Fin ρ → E → ℝ) :
    IsFundamentalFamilyTopOrder D Z tCoord k U φ =
      ((∀ ℓ, ContDiffOn ℝ ∞ (φ ℓ) U) ∧
        ∀ p ∈ U, (∀ ℓ, fderiv ℝ (φ ℓ) p ∈ distAnnihilator (fundamentalBundle D Z k) p) ∧
          LinearIndependent ℝ (Fin.cons (fderiv ℝ tCoord p) (fun ℓ ↦ fderiv ℝ (φ ℓ) p))) := by rfl

end VelocityAndSignature

/-! ### 4. Frame characterizations and Jacobi involutivity of Cauchy bundles -/

section FrameHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)}

private abbrev asTangentField (V : E → E) : Π x : E, TangentSpace 𝓘(ℝ, E) x :=
  fun x ↦ (V x : TangentSpace 𝓘(ℝ, E) x)

private theorem mdifferentiableAt_asTangentField {V : E → E} {p : E}
    (hV : DifferentiableAt ℝ V p) : MDiffAt (T% (asTangentField V)) p :=
  (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (V := asTangentField V)).mpr hV

private theorem isSmoothSectionAt_frame {ι : Type*} {X : ι → E → E} {U : Set E} {p : E}
    (hX : TauCeti.IsDistributionFrameOn 𝓘(ℝ, E) ∞ D X U) (hU : U ∈ 𝓝 p) (a : ι) :
    IsSmoothSectionAt D p (X a) :=
  ⟨((contMDiffOn_vectorSpace_iff_contDiffOn (V := asTangentField (X a))).mp
      (hX.contMDiffOn a)).contDiffAt hU,
    eventually_of_mem hU fun _ hq ↦ hX.isSubbundleFrameOn.apply_mem a hq⟩

private theorem isSmoothSectionAt_extend {ι : Type*} [Fintype ι] {X : ι → E → E}
    {U : Set E} {p : E} (hX : TauCeti.IsDistributionFrameOn 𝓘(ℝ, E) ∞ D X U)
    (hU : U ∈ 𝓝 p) (u : D p) :
    IsSmoothSectionAt D p (fun q ↦ (hX.extend (mem_of_mem_nhds hU) u q : E)) :=
  ⟨((contMDiffOn_vectorSpace_iff_contDiffOn
      (V := hX.extend (mem_of_mem_nhds hU) u)).mp
      (hX.contMDiffOn_extend (mem_of_mem_nhds hU) u)).contDiffAt hU,
    eventually_of_mem hU fun _ hq ↦ hX.extend_mem (mem_of_mem_nhds hU) u hq⟩

end FrameHelpers

section FrameAndJacobi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)}

private theorem mlieBracket_mem_of_frame_both {ι : Type*} [Finite ι] {X : ι → E → E}
    {U : Set E} {p : E} {S : Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)}
    (hX : TauCeti.IsDistributionFrameOn 𝓘(ℝ, E) ∞ D X U) (hU : U ∈ 𝓝 p)
    (hXS : ∀ a : ι, (X a p : TangentSpace 𝓘(ℝ, E) p) ∈ S)
    (hXX : ∀ a b : ι, ((VectorField.lieBracket ℝ (X a) (X b) p : E) :
      TangentSpace 𝓘(ℝ, E) p) ∈ S)
    {V W : Π r : E, TangentSpace 𝓘(ℝ, E) r} (hV : MDiffAt (T% V) p) (hVD : ∀ᶠ r in 𝓝 p, V r ∈ D r)
    (hW : MDiffAt (T% W) p) (hWD : ∀ᶠ r in 𝓝 p, W r ∈ D r) : mlieBracket 𝓘(ℝ, E) V W p ∈ S := by
  let _ := Fintype.ofFinite ι
  have hX' : TauCeti.IsDistributionFrameOn 𝓘(ℝ, E) ∞ D (fun i ↦ asTangentField (X i)) U := hX
  obtain ⟨f, hf, hVf⟩ := hX'.exists_mdifferentiableAt_coeff (by simp) hU hV hVD
  obtain ⟨g, hg, hWg⟩ := hX'.exists_mdifferentiableAt_coeff (by simp) hU hW hWD
  have hXd (a : ι) : MDiffAt (T% (asTangentField (X a))) p :=
    mdifferentiableAt_asTangentField (((isSmoothSectionAt_frame hX hU a).1).differentiableAt
      (by simp))
  have hVf' : V =ᶠ[𝓝 p] ∑ a, f a • asTangentField (X a) := hVf.mono fun r hr ↦
    hr.trans (Finset.sum_apply r Finset.univ fun a ↦ f a • asTangentField (X a)).symm
  have hWg' : W =ᶠ[𝓝 p] ∑ b, g b • asTangentField (X b) := hWg.mono fun r hr ↦
    hr.trans (Finset.sum_apply r Finset.univ fun b ↦ g b • asTangentField (X b)).symm
  rw [hVf'.mlieBracket_vectorField_eq hWg']
  refine TauCeti.mlieBracket_sum_smul_mem (fun a _ ↦ hXd a) (fun a _ ↦ hXS a)
    (fun a _ b _ ↦ ?_) (fun a _ ↦ hf a) (fun b _ ↦ hg b)
  rw [VectorField.mlieBracket_eq_lieBracket]; exact hXX a b

private theorem lieBracket_mem_of_frame_right {ι : Type*} [Finite ι] {X : ι → E → E}
    {U : Set E} {q : E} (hX : TauCeti.IsDistributionFrameOn 𝓘(ℝ, E) ∞ D X U) (hqU : U ∈ 𝓝 q)
    {Y W : E → E}
    (hYX : ∀ b : ι, ((VectorField.lieBracket ℝ Y (X b) q : E) : TangentSpace 𝓘(ℝ, E) q) ∈ D q)
    (hW : DifferentiableAt ℝ W q) (hWD : ∀ᶠ r in 𝓝 q, (W r : TangentSpace 𝓘(ℝ, E) r) ∈ D r) :
    ((VectorField.lieBracket ℝ Y W q : E) : TangentSpace 𝓘(ℝ, E) q) ∈ D q := by
  classical
  let _ := Fintype.ofFinite ι
  have hX' : TauCeti.IsDistributionFrameOn 𝓘(ℝ, E) ∞ D (fun i ↦ asTangentField (X i)) U := hX
  obtain ⟨d, hd, hWd⟩ := hX'.exists_mdifferentiableAt_coeff (by simp) hqU
    (mdifferentiableAt_asTangentField hW) hWD
  have hXd (b : ι) : MDiffAt (T% (asTangentField (X b))) q :=
    mdifferentiableAt_asTangentField (((isSmoothSectionAt_frame hX hqU b).1).differentiableAt
      (by simp))
  have hsum (s : Finset ι) : MDiffAt (T% (∑ b ∈ s, d b • asTangentField (X b))) q := by
    rw [Finset.sum_fn]; exact MDifferentiableAt.sum_section fun b _ ↦ (hd b).smul_section (hXd b)
  have hYsum (s : Finset ι) :
      mlieBracket 𝓘(ℝ, E) (asTangentField Y) (∑ b ∈ s, d b • asTangentField (X b)) q ∈ D q := by
    induction s using Finset.induction_on with
    | empty => simp [mlieBracket_zero_right]
    | insert a s has ih =>
      rw [Finset.sum_insert has, mlieBracket_add_right ((hd a).smul_section (hXd a)) (hsum s),
        mlieBracket_smul_right (hd a) (hXd a)]
      have hYa : mlieBracket 𝓘(ℝ, E) (asTangentField Y) (asTangentField (X a)) q ∈ D q := by
        rw [VectorField.mlieBracket_eq_lieBracket]; exact hYX a
      exact (D q).add_mem ((D q).add_mem
        ((D q).smul_mem _ (hX'.isSubbundleFrameOn.apply_mem a (mem_of_mem_nhds hqU)))
        ((D q).smul_mem _ hYa)) ih
  have hWd' : asTangentField W =ᶠ[𝓝 q] ∑ b, d b • asTangentField (X b) := hWd.mono fun r hr ↦
    hr.trans (Finset.sum_apply r Finset.univ fun b ↦ d b • asTangentField (X b)).symm
  have hYW : mlieBracket 𝓘(ℝ, E) (asTangentField Y) (asTangentField W) q ∈ D q := by
    rw [(EventuallyEq.refl _ _).mlieBracket_vectorField_eq hWd']; exact hYsum Finset.univ
  rwa [VectorField.mlieBracket_eq_lieBracket] at hYW

private theorem lieBracket_mem_of_differentiableAt_of_mem_cauchyBundle {ι : Type*} [Finite ι]
    {X : ι → E → E} {U : Set E} {q : E}
    (hX : TauCeti.IsDistributionFrameOn 𝓘(ℝ, E) ∞ D X U) (hqU : U ∈ 𝓝 q)
    {Y W : E → E} (hY : DifferentiableAt ℝ Y q)
    (hYD : ∀ᶠ r in 𝓝 q, (Y r : TangentSpace 𝓘(ℝ, E) r) ∈ D r)
    (hYc : (Y q : TangentSpace 𝓘(ℝ, E) q) ∈ cauchyBundle D q)
    (hW : DifferentiableAt ℝ W q)
    (hWD : ∀ᶠ r in 𝓝 q, (W r : TangentSpace 𝓘(ℝ, E) r) ∈ D r) :
    ((VectorField.lieBracket ℝ Y W q : E) : TangentSpace 𝓘(ℝ, E) q) ∈ D q := by
  have hX' : TauCeti.IsDistributionFrameOn 𝓘(ℝ, E) ∞ D (fun i ↦ asTangentField (X i)) U := hX
  obtain ⟨_, Y₀, hY₀, hY₀q, hY₀br⟩ := mem_cauchyBundle_iff.mp hYc
  have hY₀W : mlieBracket 𝓘(ℝ, E) (asTangentField Y₀) (asTangentField W) q ∈ D q := by
    rw [VectorField.mlieBracket_eq_lieBracket]
    exact lieBracket_mem_of_frame_right hX hqU
      (fun b ↦ hY₀br (X b) (isSmoothSectionAt_frame hX hqU b)) hW hWD
  have hdiff := hX'.mlieBracket_sub_mlieBracket_mem (by simp) hqU
    (mdifferentiableAt_asTangentField hY)
    (mdifferentiableAt_asTangentField (hY₀.1.differentiableAt (by simp)))
    (mdifferentiableAt_asTangentField hW) (mdifferentiableAt_asTangentField hW)
    hYD hY₀.2 hWD hWD hY₀q.symm rfl
  have hYW : mlieBracket 𝓘(ℝ, E) (asTangentField Y) (asTangentField W) q ∈ D q := by
    simpa only [sub_add_cancel] using (D q).add_mem hdiff hY₀W
  rwa [VectorField.mlieBracket_eq_lieBracket] at hYW

/-- **Frame computation of the derived step**: if `X : ι → E → E` is a finite `C^∞` local frame of
`D` on `U ∈ 𝓝 p`, then `derivedStep D p` is generated over `D p` by the pairwise frame brackets
`[X a, X b](p)`. -/
theorem derivedStep_eq_of_isDistributionFrameOn {ι : Type*} [Finite ι] {X : ι → E → E}
    {U : Set E} {p : E} (hX : TauCeti.IsDistributionFrameOn 𝓘(ℝ, E) ∞ D X U) (hU : U ∈ 𝓝 p) :
    derivedStep D p = D p ⊔ Submodule.span ℝ {w : TangentSpace 𝓘(ℝ, E) p |
      ∃ a b : ι, ((VectorField.lieBracket ℝ (X a) (X b) p : E) : TangentSpace 𝓘(ℝ, E) p) = w} := by
  let B : Submodule ℝ (TangentSpace 𝓘(ℝ, E) p) := Submodule.span ℝ {w : TangentSpace 𝓘(ℝ, E) p |
    ∃ a b : ι, ((VectorField.lieBracket ℝ (X a) (X b) p : E) : TangentSpace 𝓘(ℝ, E) p) = w}
  refine le_antisymm ?_ (sup_le (le_derivedStep D p) (Submodule.span_le.mpr ?_))
  · rw [derivedStep_def]
    refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro w ⟨Y, W, hY, hW, rfl⟩
    have hmem := mlieBracket_mem_of_frame_both (S := D p ⊔ B) hX hU
      (fun a ↦ (le_sup_left : D p ≤ D p ⊔ B)
        (hX.isSubbundleFrameOn.apply_mem a (mem_of_mem_nhds hU)))
      (fun a b ↦ (le_sup_right : B ≤ D p ⊔ B) (Submodule.subset_span ⟨a, b, rfl⟩))
      (mdifferentiableAt_asTangentField (hY.1.differentiableAt (by simp))) hY.2
      (mdifferentiableAt_asTangentField (hW.1.differentiableAt (by simp))) hW.2
    rwa [VectorField.mlieBracket_eq_lieBracket] at hmem
  · rintro w ⟨a, b, rfl⟩
    exact lieBracket_mem_derivedStep (isSmoothSectionAt_frame hX hU a)
      (isSmoothSectionAt_frame hX hU b)

/-- **Universal section characterization of `cauchyBundle`**: in the presence of a `C^∞` local
frame of `D` near `p`, a vector `v ∈ D p` belongs to `cauchyBundle D p` if and only if *every*
germwise smooth section `Y` of `D` with `Y p = v` has `[Y, W](p) ∈ D p` for every germwise smooth
section `W` of `D`. -/
theorem mem_cauchyBundle_iff_forall_of_isDistributionFrameOn {ι : Type*} [Finite ι]
    {X : ι → E → E} {U : Set E} {p : E} (hX : TauCeti.IsDistributionFrameOn 𝓘(ℝ, E) ∞ D X U)
    (hU : U ∈ 𝓝 p) {v : TangentSpace 𝓘(ℝ, E) p} : v ∈ cauchyBundle D p ↔ v ∈ D p ∧
      ∀ Y W : E → E, IsSmoothSectionAt D p Y → (Y p : TangentSpace 𝓘(ℝ, E) p) = v →
        IsSmoothSectionAt D p W →
        ((VectorField.lieBracket ℝ Y W p : E) : TangentSpace 𝓘(ℝ, E) p) ∈ D p := by
  let _ := Fintype.ofFinite ι
  refine ⟨fun hv ↦ ⟨cauchyBundle_le D p hv, fun Y W hY hYp hW ↦
    lieBracket_mem_of_differentiableAt_of_mem_cauchyBundle hX hU (hY.1.differentiableAt (by simp))
      hY.2 (hYp ▸ hv) (hW.1.differentiableAt (by simp)) hW.2⟩, fun ⟨hvD, hforall⟩ ↦ ?_⟩
  let X₀ : E → E := fun q ↦ (hX.extend (mem_of_mem_nhds hU) ⟨v, hvD⟩ q : E)
  have hX₀ := isSmoothSectionAt_extend hX hU ⟨v, hvD⟩
  have hX₀p : (X₀ p : TangentSpace 𝓘(ℝ, E) p) = v :=
    hX.extend_apply_self (mem_of_mem_nhds hU) ⟨v, hvD⟩
  exact mem_cauchyBundle_iff.mpr ⟨hvD, X₀, hX₀, hX₀p, fun W hW ↦ hforall X₀ W hX₀ hX₀p hW⟩

/-- **Frame criterion for `cauchyBundle`**: in the presence of a `C^∞` local frame `X` of `D` near
`p`, membership in `cauchyBundle D p` is tested purely against the frame vector fields `X a`. -/
theorem mem_cauchyBundle_iff_frame {ι : Type*} [Finite ι] {X : ι → E → E} {U : Set E} {p : E}
    (hX : TauCeti.IsDistributionFrameOn 𝓘(ℝ, E) ∞ D X U) (hU : U ∈ 𝓝 p)
    {v : TangentSpace 𝓘(ℝ, E) p} : v ∈ cauchyBundle D p ↔ v ∈ D p ∧
      ∃ Y : E → E, IsSmoothSectionAt D p Y ∧ (Y p : TangentSpace 𝓘(ℝ, E) p) = v ∧
        ∀ a : ι, ((VectorField.lieBracket ℝ Y (X a) p : E) : TangentSpace 𝓘(ℝ, E) p) ∈ D p :=
  ⟨fun hv ↦ let ⟨hvD, Y, hY, hYp, hbr⟩ := mem_cauchyBundle_iff.mp hv
    ⟨hvD, Y, hY, hYp, fun a ↦ hbr (X a) (isSmoothSectionAt_frame hX hU a)⟩,
   fun ⟨hvD, Y, hY, hYp, hYa⟩ ↦ mem_cauchyBundle_iff.mpr ⟨hvD, Y, hY, hYp, fun W hW ↦
    lieBracket_mem_of_frame_right hX hU hYa (hW.1.differentiableAt (by simp)) hW.2⟩⟩

/-- For any germwise smooth section `Y` of `D` at `p`, `Y p ∈ cauchyBundle D p` if and only if
`[Y, X a](p) ∈ D p` for every frame field `X a`. -/
theorem apply_mem_cauchyBundle_iff_frame {ι : Type*} [Finite ι] {X : ι → E → E} {U : Set E}
    {p : E} (hX : TauCeti.IsDistributionFrameOn 𝓘(ℝ, E) ∞ D X U) (hU : U ∈ 𝓝 p)
    {Y : E → E} (hY : IsSmoothSectionAt D p Y) : (Y p : TangentSpace 𝓘(ℝ, E) p) ∈ cauchyBundle D p ↔
      ∀ a : ι, ((VectorField.lieBracket ℝ Y (X a) p : E) : TangentSpace 𝓘(ℝ, E) p) ∈ D p :=
  ⟨fun hYp a ↦ (mem_cauchyBundle_iff_forall_of_isDistributionFrameOn hX hU).mp hYp |>.2 Y (X a)
    hY rfl (isSmoothSectionAt_frame hX hU a),
   fun hYa ↦ (mem_cauchyBundle_iff_frame hX hU).mpr ⟨hY.apply_mem, Y, hY, rfl, hYa⟩⟩

private theorem isSmoothSectionAt_lieBracket_of_cauchyBundle {ι : Type*} [Finite ι]
    {X : ι → E → E} {U : Set E} {p : E} (hX : TauCeti.IsDistributionFrameOn 𝓘(ℝ, E) ∞ D X U)
    (hU : U ∈ 𝓝 p) {Y W : E → E} (hY : IsSmoothSectionAt (cauchyBundle D) p Y)
    (hW : IsSmoothSectionAt D p W) : IsSmoothSectionAt D p (VectorField.lieBracket ℝ Y W) := by
  refine ⟨hY.1.lieBracket_vectorField hW.1 (by simp), ?_⟩
  have hintU : interior U ∈ 𝓝 p := isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU)
  have hY1 := (hY.1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
  have hW1 := (hW.1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
  have hYD : ∀ᶠ r in 𝓝 p, (Y r : TangentSpace 𝓘(ℝ, E) r) ∈ D r :=
    hY.2.mono fun r hr ↦ cauchyBundle_le D r hr
  filter_upwards [hintU, hY1, hW1, hY.2, hYD.eventually_nhds, hW.2.eventually_nhds] with
    q hqU hYq1 hWq1 hYqc hYqD hWqD
  exact lieBracket_mem_of_differentiableAt_of_mem_cauchyBundle hX
    (Filter.mem_of_superset (isOpen_interior.mem_nhds hqU) interior_subset)
    (hYq1.differentiableAt (by simp)) hYqD hYqc (hWq1.differentiableAt (by simp)) hWqD

/-- **Jacobi involutivity of `cauchyBundle` (pointwise section form)**: if `D` admits a `C^∞`
local frame near `p`, then for any germwise smooth sections `Y` and `W` of `cauchyBundle D` at `p`,
their Lie bracket `[Y, W](p)` belongs to `cauchyBundle D p`. -/
theorem lieBracket_mem_cauchyBundle_of_isDistributionFrameOn {ι : Type*} [Finite ι]
    {X : ι → E → E} {U : Set E} {p : E}
    (hX : TauCeti.IsDistributionFrameOn 𝓘(ℝ, E) ∞ D X U) (hU : U ∈ 𝓝 p)
    {Y W : E → E} (hY : IsSmoothSectionAt (cauchyBundle D) p Y)
    (hW : IsSmoothSectionAt (cauchyBundle D) p W) :
    ((VectorField.lieBracket ℝ Y W p : E) : TangentSpace 𝓘(ℝ, E) p) ∈ cauchyBundle D p := by
  have hWD : IsSmoothSectionAt D p W := hW.mono (Eventually.of_forall fun q ↦ cauchyBundle_le D q)
  have hYD : IsSmoothSectionAt D p Y := hY.mono (Eventually.of_forall fun q ↦ cauchyBundle_le D q)
  have hYW := isSmoothSectionAt_lieBracket_of_cauchyBundle hX hU hY hWD
  refine (apply_mem_cauchyBundle_iff_frame hX hU hYW).mpr fun a ↦ ?_
  have hXa : IsSmoothSectionAt D p (X a) := isSmoothSectionAt_frame hX hU a
  have hWXa := isSmoothSectionAt_lieBracket_of_cauchyBundle hX hU hW hXa
  have hXaY : IsSmoothSectionAt D p (VectorField.lieBracket ℝ (X a) Y) :=
    (isSmoothSectionAt_lieBracket_of_cauchyBundle hX hU hY hXa).neg.congr_eventuallyEq
      (Eventually.of_forall fun _ ↦ VectorField.lieBracket_swap)
  have hterm1 := (mem_cauchyBundle_iff_forall_of_isDistributionFrameOn hX hU).mp hY.apply_mem |>.2
    Y _ hYD rfl hWXa
  have hterm2 := (mem_cauchyBundle_iff_forall_of_isDistributionFrameOn hX hU).mp hW.apply_mem |>.2
    W _ hWD rfl hXaY
  have hXa_cm : CMDiffAt (minSmoothness ℝ 2) (T% (asTangentField (X a))) p :=
    (contMDiffAt_vectorSpace_iff_contDiffAt (V := asTangentField (X a))).mpr
      (hXa.1.of_le (by simp))
  have hY_cm : CMDiffAt (minSmoothness ℝ 2) (T% (asTangentField Y)) p :=
    (contMDiffAt_vectorSpace_iff_contDiffAt (V := asTangentField Y)).mpr (hY.1.of_le (by simp))
  have hW_cm : CMDiffAt (minSmoothness ℝ 2) (T% (asTangentField W)) p :=
    (contMDiffAt_vectorSpace_iff_contDiffAt (V := asTangentField W)).mpr (hW.1.of_le (by simp))
  have hjac := VectorField.jacobi_identity_mlieBracket_apply (I := 𝓘(ℝ, E)) hXa_cm hY_cm hW_cm
  rw [VectorField.mlieBracket_eq_lieBracket (V := asTangentField (X a))
        (W := mlieBracket 𝓘(ℝ, E) (asTangentField Y) (asTangentField W)),
      VectorField.mlieBracket_eq_lieBracket (V := asTangentField Y)
        (W := mlieBracket 𝓘(ℝ, E) (asTangentField W) (asTangentField (X a))),
      VectorField.mlieBracket_eq_lieBracket (V := asTangentField W)
        (W := mlieBracket 𝓘(ℝ, E) (asTangentField (X a)) (asTangentField Y)),
      VectorField.mlieBracket_eq_lieBracket (V := asTangentField Y),
      VectorField.mlieBracket_eq_lieBracket (V := asTangentField W),
      VectorField.mlieBracket_eq_lieBracket (V := asTangentField (X a))] at hjac
  have hjac' : VectorField.lieBracket ℝ (X a) (VectorField.lieBracket ℝ Y W) p +
      VectorField.lieBracket ℝ Y (VectorField.lieBracket ℝ W (X a)) p +
      VectorField.lieBracket ℝ W (VectorField.lieBracket ℝ (X a) Y) p = 0 := hjac
  have hrel : VectorField.lieBracket ℝ (VectorField.lieBracket ℝ Y W) (X a) p =
      VectorField.lieBracket ℝ Y (VectorField.lieBracket ℝ W (X a)) p +
        VectorField.lieBracket ℝ W (VectorField.lieBracket ℝ (X a) Y) p := by
    rw [VectorField.lieBracket_swap (V := VectorField.lieBracket ℝ Y W)]
    exact (eq_neg_of_add_eq_zero_right (by rw [← add_assoc, hjac'])).symm
  rw [hrel]; exact (D p).add_mem hterm1 hterm2

/-- **Jacobi involutivity of `cauchyBundle` (distribution form)**: if both `D` and `cauchyBundle D`
admit finite `C^∞` local frames on an open set `U` ("totally regular"), then `cauchyBundle D` is an
involutive distribution on `U`. -/
theorem isInvolutiveDistributionOn_cauchyBundle {ι κ : Type*} [Finite ι] [Finite κ]
    {X : ι → E → E} {C : κ → E → E} {U : Set E} (hU : IsOpen U)
    (hX : TauCeti.IsDistributionFrameOn 𝓘(ℝ, E) ∞ D X U)
    (hC : TauCeti.IsDistributionFrameOn 𝓘(ℝ, E) ∞ (cauchyBundle D) C U) :
    TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, E) (cauchyBundle D) U := by
  rw [TauCeti.isInvolutiveDistributionOn_iff]
  intro V_set hV_open hVU V W hV hW hVC hWC p hp
  have hpU := hU.mem_nhds (hVU hp)
  have hpV := hV_open.mem_nhds hp
  exact mlieBracket_mem_of_frame_both hC hpU
    (fun i ↦ hC.isSubbundleFrameOn.apply_mem i (hVU hp))
    (fun i j ↦ lieBracket_mem_cauchyBundle_of_isDistributionFrameOn hX hpU
      (isSmoothSectionAt_frame hC hpU i) (isSmoothSectionAt_frame hC hpU j))
    ((hV p hp).mdifferentiableAt hpV) (eventually_of_mem hpV hVC)
    ((hW p hp).mdifferentiableAt hpV) (eventually_of_mem hpV hWC)

end FrameAndJacobi

/-! ### 5. `PartialDiffeomorph` naturality -/

section PullbackDef

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pullback `(Φ^* D')_p = (dΦ_p)⁻¹(D'_{Φ(p)})` of a tangent distribution `D'` on `F` along a
smooth partial diffeomorphism `Φ` from `E` to `F`. -/
def pullbackDist (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞)
    (D' : (q : F) → Submodule ℝ (TangentSpace 𝓘(ℝ, F) q)) (p : E) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, E) p) :=
  (D' (Φ p)).comap (fderiv ℝ Φ p).toLinearMap

theorem pullbackDist_def (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞)
    (D' : (q : F) → Submodule ℝ (TangentSpace 𝓘(ℝ, F) q)) (p : E) :
    pullbackDist Φ D' p = (D' (Φ p)).comap (fderiv ℝ Φ p).toLinearMap := by rfl

@[simp] theorem mem_pullbackDist {Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞}
    {D' : (q : F) → Submodule ℝ (TangentSpace 𝓘(ℝ, F) q)} {p : E}
    {v : TangentSpace 𝓘(ℝ, E) p} : v ∈ pullbackDist Φ D' p ↔
      ((fderiv ℝ Φ p (v : E) : F) : TangentSpace 𝓘(ℝ, F) (Φ p)) ∈ D' (Φ p) := by rfl

section PullbackHelpers

variable (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞)
  {D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)}
  {D' : (q : F) → Submodule ℝ (TangentSpace 𝓘(ℝ, F) q)}

private theorem contDiffAt_partialDiffeomorph {x : E} (hx : x ∈ Φ.source) :
    ContDiffAt ℝ ∞ Φ x :=
  ((Φ.contMDiffOn x hx).contMDiffAt (Φ.open_source.mem_nhds hx)).contDiffAt

private theorem fderiv_symm_comp_fderiv {x : E} (hx : x ∈ Φ.source) :
    (fderiv ℝ Φ.symm (Φ x)).comp (fderiv ℝ Φ x) = ContinuousLinearMap.id ℝ E := by
  have hcomp := (fderiv_comp x
    ((contDiffAt_partialDiffeomorph Φ.symm (Φ.map_source hx)).differentiableAt (by simp))
    ((contDiffAt_partialDiffeomorph Φ hx).differentiableAt (by simp))).symm
  have heq : (Φ.symm ∘ Φ : E → E) =ᶠ[𝓝 x] id :=
    eventually_of_mem (Φ.open_source.mem_nhds hx) fun _ hz ↦ Φ.left_inv hz
  rw [hcomp, heq.fderiv_eq, fderiv_id]

private theorem fderiv_comp_fderiv_symm {x : E} (hx : x ∈ Φ.source) :
    (fderiv ℝ Φ x).comp (fderiv ℝ Φ.symm (Φ x)) = ContinuousLinearMap.id ℝ F := by
  have h := fderiv_symm_comp_fderiv Φ.symm (Φ.map_source hx)
  have hl : Φ.symm.toPartialEquiv (Φ.toPartialEquiv x) = x := Φ.left_inv hx
  change (fderiv ℝ (↑Φ.toPartialEquiv) (Φ.symm.toPartialEquiv (Φ.toPartialEquiv x))).comp
    (fderiv ℝ (↑Φ.symm.toPartialEquiv) (Φ.toPartialEquiv x)) = ContinuousLinearMap.id ℝ F at h
  rwa [hl] at h

private theorem fderiv_symm_apply_fderiv_apply {x : E} (hx : x ∈ Φ.source) (v : E) :
    fderiv ℝ Φ.symm (Φ x) (fderiv ℝ Φ x v) = v :=
  DFunLike.congr_fun (fderiv_symm_comp_fderiv Φ hx) v

private theorem fderiv_apply_fderiv_symm_apply {x : E} (hx : x ∈ Φ.source) (w : F) :
    fderiv ℝ Φ x (fderiv ℝ Φ.symm (Φ x) w) = w :=
  DFunLike.congr_fun (fderiv_comp_fderiv_symm Φ hx) w

private theorem pullback_apply_source (V : F → F) {x : E} (hx : x ∈ Φ.source) :
    VectorField.pullback ℝ Φ V x = fderiv ℝ Φ.symm (Φ x) (V (Φ x)) := by
  rw [VectorField.pullback,
    ContinuousLinearMap.inverse_eq (fderiv_comp_fderiv_symm Φ hx) (fderiv_symm_comp_fderiv Φ hx)]

private theorem mpullbackWithin_eventuallyEq_pullback (V : F → F) {p : E} (hp : p ∈ Φ.source) :
    (fun x ↦ (VectorField.mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, F) Φ
      (asTangentField V) Φ.source x : E)) =ᶠ[𝓝 p] VectorField.pullback ℝ Φ V := by
  filter_upwards [Φ.open_source.mem_nhds hp] with x hx
  have h1 := congrFun (VectorField.mpullbackWithin_eq_pullbackWithin (𝕜 := ℝ)
    (f := (Φ : E → F)) (V := V) (s := Φ.source)) x
  change (VectorField.mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, F) Φ (asTangentField V) Φ.source x : E) =
    VectorField.pullbackWithin ℝ Φ V Φ.source x at h1
  rw [h1, VectorField.pullbackWithin, fderivWithin_of_isOpen Φ.open_source hx, VectorField.pullback]

private theorem contDiffAt_pullback {V : F → F} {p : E} (hp : p ∈ Φ.source)
    (hV : ContDiffAt ℝ ∞ V (Φ p)) : ContDiffAt ℝ ∞ (VectorField.pullback ℝ Φ V) p := by
  have hΦ := contDiffAt_partialDiffeomorph Φ hp
  have hdf := (contDiffAt_partialDiffeomorph Φ.symm (Φ.map_source hp)).fderiv_right
    (m := ∞) (by simp)
  exact ((hdf.comp p hΦ).clm_apply (hV.comp p hΦ)).congr_of_eventuallyEq
    (eventually_of_mem (Φ.open_source.mem_nhds hp) fun _ hx ↦ pullback_apply_source Φ V hx)

private theorem isSmoothSectionAt_pullback {p : E} (hp : p ∈ Φ.source)
    (hD : ∀ᶠ x in 𝓝 p, D x = pullbackDist Φ D' x) {Y : F → F}
    (hY : IsSmoothSectionAt D' (Φ p) Y) : IsSmoothSectionAt D p (VectorField.pullback ℝ Φ Y) := by
  refine ⟨contDiffAt_pullback Φ hp hY.1, ?_⟩
  have hYΦ := (contDiffAt_partialDiffeomorph Φ hp).continuousAt.eventually hY.2
  filter_upwards [Φ.open_source.mem_nhds hp, hD, hYΦ] with x hx hxD hxY
  rw [hxD]
  change ((fderiv ℝ Φ x (VectorField.pullback ℝ Φ Y x) : F) : TangentSpace 𝓘(ℝ, F) (Φ x)) ∈
    D' (Φ x)
  rw [pullback_apply_source Φ Y hx, fderiv_apply_fderiv_symm_apply Φ hx]
  exact hxY

private theorem eventually_symm_eq_pullbackDist {p : E} (hp : p ∈ Φ.source)
    (hD : ∀ᶠ x in 𝓝 p, D x = pullbackDist Φ D' x) :
    ∀ᶠ y in 𝓝 (Φ p), D' y = pullbackDist Φ.symm D y := by
  have hcont := (contDiffAt_partialDiffeomorph Φ.symm (Φ.map_source hp)).continuousAt
  have hp' : Φ.symm (Φ p) = p := Φ.left_inv hp
  filter_upwards [Φ.open_target.mem_nhds (Φ.map_source hp),
    hcont.eventually (hp' ▸ hD)] with y hy hyD
  ext w; rw [mem_pullbackDist, hyD]
  have hw_iff := mem_pullbackDist (Φ := Φ) (D' := D') (p := Φ.symm y)
    (v := ((fderiv ℝ Φ.symm y (w : F) : E) : TangentSpace 𝓘(ℝ, E) (Φ.symm y)))
  have hry : Φ (Φ.symm y) = y := Φ.right_inv hy
  have hcomp : fderiv ℝ Φ (Φ.symm y) (fderiv ℝ Φ.symm y (w : F)) = (w : F) :=
    fderiv_symm_apply_fderiv_apply Φ.symm hy (w : F)
  have hmem : ((fderiv ℝ Φ (Φ.symm y) (fderiv ℝ Φ.symm y (w : F)) : F) :
      TangentSpace 𝓘(ℝ, F) (Φ (Φ.symm y))) ∈ D' (Φ (Φ.symm y)) ↔ w ∈ D' y := by
    rw [hcomp, hry]; exact Iff.rfl
  exact hmem.symm.trans hw_iff.symm

private theorem le_pullbackDist_of_pullbackDist_symm_le
    {S : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)}
    {S' : (q : F) → Submodule ℝ (TangentSpace 𝓘(ℝ, F) q)} {p : E} (hp : p ∈ Φ.source)
    (h : pullbackDist Φ.symm S (Φ p) ≤ S' (Φ p)) : S p ≤ pullbackDist Φ S' p := by
  intro v hv; refine mem_pullbackDist.mpr (h (mem_pullbackDist.mpr ?_))
  have happ := fderiv_symm_apply_fderiv_apply Φ hp (v : E)
  have hleft : Φ.symm (Φ p) = p := Φ.left_inv hp
  change ((fderiv ℝ Φ.symm (Φ p) (fderiv ℝ Φ p (v : E)) : E) :
    TangentSpace 𝓘(ℝ, E) (Φ.symm (Φ p))) ∈ S (Φ.symm (Φ p))
  rw [happ]; exact hleft.symm ▸ hv

private theorem pullbackDist_le_of_le_pullbackDist_symm
    {S : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)}
    {S' : (q : F) → Submodule ℝ (TangentSpace 𝓘(ℝ, F) q)} {p : E} (hp : p ∈ Φ.source)
    (h : S' (Φ p) ≤ pullbackDist Φ.symm S (Φ p)) : pullbackDist Φ S' p ≤ S p := by
  intro v hv
  have hv' : ((fderiv ℝ Φ p (v : E) : F) : TangentSpace 𝓘(ℝ, F) (Φ p)) ∈ S' (Φ p) := hv
  have hrev : ((fderiv ℝ Φ.symm (Φ p) (fderiv ℝ Φ p (v : E)) : E) :
      TangentSpace 𝓘(ℝ, E) (Φ.symm (Φ p))) ∈ S (Φ.symm (Φ p)) := h hv'
  have happ := fderiv_symm_apply_fderiv_apply Φ hp (v : E)
  have hleft : Φ.symm (Φ p) = p := Φ.left_inv hp
  revert hrev happ
  rw [hleft]
  intro hrev happ
  change ((v : E) : TangentSpace 𝓘(ℝ, E) p) ∈ S p
  rwa [← happ]

private def tangentFDerivEquiv {x : E} (hx : x ∈ Φ.source) :
    TangentSpace 𝓘(ℝ, E) x ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, F) (Φ x) where
  toFun v := ((fderiv ℝ Φ x (v : E) : F) : TangentSpace 𝓘(ℝ, F) (Φ x))
  map_add' u v := (fderiv ℝ Φ x).map_add (u : E) (v : E)
  map_smul' c v := (fderiv ℝ Φ x).map_smul c (v : E)
  invFun w := ((fderiv ℝ Φ.symm (Φ x) (w : F) : E) : TangentSpace 𝓘(ℝ, E) x)
  left_inv v := fderiv_symm_apply_fderiv_apply Φ hx (v : E)
  right_inv w := fderiv_apply_fderiv_symm_apply Φ hx (w : F)

private theorem finrank_pullbackDist (S' : (q : F) → Submodule ℝ (TangentSpace 𝓘(ℝ, F) q))
    {x : E} (hx : x ∈ Φ.source) :
    Module.finrank ℝ (pullbackDist Φ S' x) = Module.finrank ℝ (S' (Φ x)) := by
  let e := tangentFDerivEquiv Φ hx
  have hcomap : pullbackDist Φ S' x = (S' (Φ x)).comap (e : _ →ₗ[ℝ] _) := by ext; rfl
  have hmap : (pullbackDist Φ S' x).map (e : _ →ₗ[ℝ] _) = S' (Φ x) := by
    rw [hcomap]; exact Submodule.map_comap_eq_of_surjective e.surjective (S' (Φ x))
  exact (e.submoduleMap (pullbackDist Φ S' x) ≪≫ₗ LinearEquiv.ofEq _ _ hmap).finrank_eq

private def covectorPullbackEquiv {x : E} (hx : x ∈ Φ.source) :
    (F →L[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ) where
  toFun α := α.comp (fderiv ℝ Φ x)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun β := β.comp (fderiv ℝ Φ.symm (Φ x))
  left_inv α := by ext w; exact congrArg α (fderiv_apply_fderiv_symm_apply Φ hx w)
  right_inv β := by ext v; exact congrArg β (fderiv_symm_apply_fderiv_apply Φ hx v)

private theorem covectorPullbackEquiv_mem_distAnnihilator
    {S : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)}
    {S' : (q : F) → Submodule ℝ (TangentSpace 𝓘(ℝ, F) q)} {x : E} (hx : x ∈ Φ.source)
    (hS : S x = pullbackDist Φ S' x) (α : F →L[ℝ] ℝ) :
    covectorPullbackEquiv Φ hx α ∈ distAnnihilator S x ↔ α ∈ distAnnihilator S' (Φ x) := by
  simp only [mem_distAnnihilator, hS, mem_pullbackDist]
  refine ⟨fun h w hw ↦ ?_, fun h v hv ↦ h ((fderiv ℝ Φ x (v : E) : F) : _) hv⟩
  have happ := fderiv_apply_fderiv_symm_apply Φ hx (w : F)
  have hmem : ((fderiv ℝ Φ x (fderiv ℝ Φ.symm (Φ x) (w : F)) : F) :
      TangentSpace 𝓘(ℝ, F) (Φ x)) ∈ S' (Φ x) := by rw [happ]; exact hw
  have h0 := h ((fderiv ℝ Φ.symm (Φ x) (w : F) : E) : TangentSpace 𝓘(ℝ, E) x) hmem
  change α (fderiv ℝ Φ x (fderiv ℝ Φ.symm (Φ x) (w : F))) = 0 at h0; rwa [happ] at h0

private theorem image_eq_target_inter_preimage {U : Set E} (hUsub : U ⊆ Φ.source) :
    Φ '' U = Φ.symm.source ∩ Φ.symm ⁻¹' U := by
  ext y; refine ⟨?_, fun ⟨hy, hyU⟩ ↦ ⟨Φ.symm y, hyU, Φ.right_inv hy⟩⟩
  rintro ⟨x, hxU, rfl⟩
  have hxs := hUsub hxU; have hl : Φ.symm (Φ x) = x := Φ.left_inv hxs
  exact ⟨Φ.map_source hxs, mem_preimage.mpr (hl.symm ▸ hxU)⟩

private theorem contDiffOn_comp_partialDiffeomorph_iff {U : Set E} (hUsub : U ⊆ Φ.source)
    {g : F → ℝ} : ContDiffOn ℝ ∞ (g ∘ Φ) U ↔ ContDiffOn ℝ ∞ g (Φ '' U) := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ hg.comp (Φ.contMDiffOn.contDiffOn.mono hUsub) (mapsTo_image Φ U)⟩
  have hsymm : ContDiffOn ℝ ∞ Φ.symm (Φ '' U) := Φ.symm.contMDiffOn.contDiffOn.mono fun y hy ↦ by
    rw [image_eq_target_inter_preimage Φ hUsub] at hy; exact hy.1
  have hmaps : MapsTo Φ.symm (Φ '' U) U := fun y hy ↦ by
    rw [image_eq_target_inter_preimage Φ hUsub] at hy; exact hy.2
  refine (hg.comp hsymm hmaps).congr fun y hy ↦ ?_
  rw [image_eq_target_inter_preimage Φ hUsub] at hy; exact congrArg g (Φ.right_inv hy.1).symm

private theorem linearIndependent_quotient_comap_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {M K : Submodule ℝ V} {ρ : ℕ} {α : Fin ρ → V} (hα : ∀ ℓ, α ℓ ∈ M) :
    LinearIndependent ℝ (fun ℓ : Fin ρ ↦
      Submodule.Quotient.mk (p := K.comap M.subtype) ⟨α ℓ, hα ℓ⟩) ↔
      ∀ c : Fin ρ → ℝ, ∑ ℓ, c ℓ • α ℓ ∈ K → ∀ ℓ, c ℓ = 0 := by
  rw [Fintype.linearIndependent_iff]; refine forall_congr' fun c ↦ imp_congr_left ?_
  have hmk : (∑ ℓ, c ℓ • Submodule.Quotient.mk (p := K.comap M.subtype) ⟨α ℓ, hα ℓ⟩) =
      Submodule.Quotient.mk (p := K.comap M.subtype) (∑ ℓ, c ℓ • (⟨α ℓ, hα ℓ⟩ : M)) := by
    simp only [← Submodule.mkQ_apply, map_sum, map_smul]
  rw [hmk, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  simp only [Submodule.coe_subtype, Submodule.coe_sum, Submodule.coe_smul]

private theorem contDiffAt_iteratedAd {Z' X' : F → F} {q : F} :
    ∀ (s m : ℕ), ContDiffAt ℝ ((m + s + 1 : ℕ) : ℕ∞ω) Z' q →
      ContDiffAt ℝ ((m + s + 1 : ℕ) : ℕ∞ω) X' q →
      ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞ω) (iteratedAd Z' s X') q
  | 0, _, _, hX' => by simpa using hX'
  | s + 1, m, hZ', hX' => by
    have hrec := contDiffAt_iteratedAd s (m + 1)
      (hZ'.of_le (Nat.cast_le.mpr (by omega))) (hX'.of_le (Nat.cast_le.mpr (by omega)))
    have hle : ((m + 1 : ℕ) : ℕ∞ω) + 1 ≤ (((m + 1) + 1 : ℕ) : ℕ∞ω) := by norm_cast
    exact (hZ'.of_le (Nat.cast_le.mpr (by omega))).lieBracket_vectorField hrec hle

end PullbackHelpers

end PullbackDef

section DiffeomorphNaturality

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞)
  {D : (p : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)}
  {D' : (q : F) → Submodule ℝ (TangentSpace 𝓘(ℝ, F) q)}

omit [FiniteDimensional ℝ F] in
private theorem pullbackDist_le_derivedStep_aux
    {p : E} (hp : p ∈ Φ.source) (hD : ∀ᶠ x in 𝓝 p, D x = pullbackDist Φ D' x) :
    pullbackDist Φ (derivedStep D') p ≤ derivedStep D p := by
  let e := tangentFDerivEquiv Φ hp
  have hsub : derivedStep D' (Φ p) ≤ (derivedStep D p).map (e : _ →ₗ[ℝ] _) := by
    rw [derivedStep_def]; refine sup_le ?_ (Submodule.span_le.mpr ?_)
    · intro w hw; refine ⟨e.symm w, le_derivedStep D p ?_, e.apply_symm_apply w⟩
      rw [hD.self_of_nhds, mem_pullbackDist]; change e (e.symm w) ∈ D' (Φ p)
      rwa [e.apply_symm_apply]
    · rintro w ⟨X', Y', hX', hY', rfl⟩
      let X := VectorField.pullback ℝ Φ X'; let Y := VectorField.pullback ℝ Φ Y'
      refine ⟨((VectorField.lieBracket ℝ X Y p : E) : TangentSpace 𝓘(ℝ, E) p),
        lieBracket_mem_derivedStep (isSmoothSectionAt_pullback Φ hp hD hX')
          (isSmoothSectionAt_pullback Φ hp hD hY'), ?_⟩
      have hbr := (VectorField.pullback_lieBracket (by simp : minSmoothness ℝ 2 ≤ ∞)
        (contDiffAt_partialDiffeomorph Φ hp)
        (hX'.1.differentiableAt (by simp)) (hY'.1.differentiableAt (by simp))).symm
      change ((fderiv ℝ Φ p (VectorField.lieBracket ℝ X Y p) : F) :
        TangentSpace 𝓘(ℝ, F) (Φ p)) = _
      rw [hbr, pullback_apply_source Φ _ hp, fderiv_apply_fderiv_symm_apply Φ hp]
  intro v hv
  have hv' : ((fderiv ℝ Φ p (v : E) : F) : TangentSpace 𝓘(ℝ, F) (Φ p)) ∈ derivedStep D' (Φ p) := hv
  obtain ⟨u, hu, huv⟩ := hsub hv'; exact e.injective huv ▸ hu

/-- **Naturality of `derivedStep` under `PartialDiffeomorph`**. -/
theorem derivedStep_eq_pullbackDist
    {p : E} (hp : p ∈ Φ.source) (hD : ∀ᶠ x in 𝓝 p, D x = pullbackDist Φ D' x) :
    derivedStep D p = pullbackDist Φ (derivedStep D') p :=
  le_antisymm
    (le_pullbackDist_of_pullbackDist_symm_le Φ hp
      (pullbackDist_le_derivedStep_aux Φ.symm (Φ.map_source hp)
        (eventually_symm_eq_pullbackDist Φ hp hD)))
    (pullbackDist_le_derivedStep_aux Φ hp hD)

/-- **Naturality of `derivedFlag` under `PartialDiffeomorph`**: for `p ∈ Φ.source`, if `D` agrees
with `pullbackDist Φ D'` near `p`, then
`derivedFlag D j p = pullbackDist Φ (derivedFlag D' j) p`. -/
theorem derivedFlag_eq_pullbackDist
    {p : E} (hp : p ∈ Φ.source) (hD : ∀ᶠ x in 𝓝 p, D x = pullbackDist Φ D' x) (j : ℕ) :
    derivedFlag D j p = pullbackDist Φ (derivedFlag D' j) p := by
  induction j generalizing p with
  | zero => exact hD.self_of_nhds
  | succ _ ih =>
    refine derivedStep_eq_pullbackDist Φ hp ?_
    filter_upwards [Φ.open_source.mem_nhds hp, hD.eventually_nhds] with x hx hxD; exact ih hx hxD

omit [FiniteDimensional ℝ F] in
private theorem cauchyBundle_le_pullbackDist_aux
    {p : E} (hp : p ∈ Φ.source) (hD : ∀ᶠ x in 𝓝 p, D x = pullbackDist Φ D' x) :
    cauchyBundle D p ≤ pullbackDist Φ (cauchyBundle D') p := by
  intro v hv
  obtain ⟨hvD, X, hX, hXp, hXbr⟩ := mem_cauchyBundle_iff.mp hv
  refine mem_pullbackDist.mpr (mem_cauchyBundle_iff.mpr ?_)
  have hwD' := mem_pullbackDist.mp (hD.self_of_nhds ▸ hvD)
  let X' : F → F := VectorField.pullback ℝ Φ.symm X
  have hleft : Φ.symm (Φ p) = p := Φ.left_inv hp
  have hX' : IsSmoothSectionAt D' (Φ p) X' :=
    isSmoothSectionAt_pullback Φ.symm (Φ.map_source hp)
      (eventually_symm_eq_pullbackDist Φ hp hD) (hleft.symm ▸ hX)
  have hX'p : (X' (Φ p) : TangentSpace 𝓘(ℝ, F) (Φ p)) =
      ((fderiv ℝ Φ p (v : E) : F) : TangentSpace 𝓘(ℝ, F) (Φ p)) := by
    change (VectorField.pullback ℝ Φ.symm X (Φ p) : F) = fderiv ℝ Φ p (v : E)
    rw [pullback_apply_source Φ.symm X (Φ.map_source hp)]
    have hl : Φ.symm.toPartialEquiv (Φ.toPartialEquiv p) = p := Φ.left_inv hp
    change fderiv ℝ (↑Φ.toPartialEquiv) (Φ.symm.toPartialEquiv (Φ.toPartialEquiv p))
      (X (Φ.symm.toPartialEquiv (Φ.toPartialEquiv p))) = fderiv ℝ Φ p (v : E)
    rw [hl, show X p = (v : E) from hXp]
  refine ⟨hwD', X', hX', hX'p, fun Y' hY' ↦ ?_⟩
  let Y : E → E := VectorField.pullback ℝ Φ Y'
  have hY : IsSmoothSectionAt D p Y := isSmoothSectionAt_pullback Φ hp hD hY'
  have hround : VectorField.pullback ℝ Φ X' =ᶠ[𝓝 p] X := by
    filter_upwards [Φ.open_source.mem_nhds hp] with x hx
    rw [pullback_apply_source Φ X' hx]; dsimp only [X']
    rw [pullback_apply_source Φ.symm X (Φ.map_source hx)]
    have hl : Φ.symm.toPartialEquiv (Φ.toPartialEquiv x) = x := Φ.left_inv hx
    change fderiv ℝ (↑Φ.symm.toPartialEquiv) (Φ.toPartialEquiv x)
      (fderiv ℝ (↑Φ.toPartialEquiv) (Φ.symm.toPartialEquiv (Φ.toPartialEquiv x))
        (X (Φ.symm.toPartialEquiv (Φ.toPartialEquiv x)))) = X x
    rw [hl, fderiv_symm_apply_fderiv_apply Φ hx]
  have hbr_eq : VectorField.pullback ℝ Φ (VectorField.lieBracket ℝ X' Y') p =
      VectorField.lieBracket ℝ X Y p := by
    rw [VectorField.pullback_lieBracket (by simp : minSmoothness ℝ 2 ≤ ∞)
      (contDiffAt_partialDiffeomorph Φ hp)
      (hX'.1.differentiableAt (by simp)) (hY'.1.differentiableAt (by simp))]
    exact hround.lieBracket_vectorField_eq (EventuallyEq.refl _ Y)
  have hbrD := mem_pullbackDist.mp (hD.self_of_nhds ▸ hXbr Y hY)
  change ((fderiv ℝ Φ p (VectorField.lieBracket ℝ X Y p) : F) :
    TangentSpace 𝓘(ℝ, F) (Φ p)) ∈ D' (Φ p) at hbrD
  rwa [← hbr_eq, pullback_apply_source Φ _ hp, fderiv_apply_fderiv_symm_apply Φ hp] at hbrD

/-- **Naturality of `cauchyBundle` under `PartialDiffeomorph`**. -/
theorem cauchyBundle_eq_pullbackDist
    {p : E} (hp : p ∈ Φ.source) (hD : ∀ᶠ x in 𝓝 p, D x = pullbackDist Φ D' x) :
    cauchyBundle D p = pullbackDist Φ (cauchyBundle D') p :=
  le_antisymm (cauchyBundle_le_pullbackDist_aux Φ hp hD)
    (pullbackDist_le_of_le_pullbackDist_symm Φ hp
      (cauchyBundle_le_pullbackDist_aux Φ.symm (Φ.map_source hp)
        (eventually_symm_eq_pullbackDist Φ hp hD)))

/-- Naturality of the iterated Cauchy bundles `Char D^{(i)}` under `PartialDiffeomorph`. -/
theorem cauchyBundle_derivedFlag_eq_pullbackDist
    {p : E} (hp : p ∈ Φ.source) (hD : ∀ᶠ x in 𝓝 p, D x = pullbackDist Φ D' x) (i : ℕ) :
    cauchyBundle (derivedFlag D i) p = pullbackDist Φ (cauchyBundle (derivedFlag D' i)) p := by
  refine cauchyBundle_eq_pullbackDist Φ hp ?_
  filter_upwards [Φ.open_source.mem_nhds hp, hD.eventually_nhds] with x hx hxD
  exact derivedFlag_eq_pullbackDist Φ hx hxD i

/-- **Naturality of `intersectionBundle` under `PartialDiffeomorph`**. -/
theorem intersectionBundle_eq_pullbackDist
    {p : E} (hp : p ∈ Φ.source) (hD : ∀ᶠ x in 𝓝 p, D x = pullbackDist Φ D' x) (i : ℕ) :
    intersectionBundle D i p = pullbackDist Φ (intersectionBundle D' i) p := by
  ext v; exact and_congr (SetLike.ext_iff.mp (derivedFlag_eq_pullbackDist Φ hp hD (i - 1)) v)
    (SetLike.ext_iff.mp (cauchyBundle_derivedFlag_eq_pullbackDist Φ hp hD i) v)

omit [FiniteDimensional ℝ F] in
private theorem pullback_iteratedAd_apply {Z' X' : F → F} :
    ∀ (s m : ℕ) {x : E}, x ∈ Φ.source →
      ContDiffAt ℝ ((m + s + 1 : ℕ) : ℕ∞ω) Z' (Φ x) →
      ContDiffAt ℝ ((m + s + 1 : ℕ) : ℕ∞ω) X' (Φ x) →
      VectorField.pullback ℝ Φ (iteratedAd Z' s X') x =
        iteratedAd (VectorField.pullback ℝ Φ Z') s (VectorField.pullback ℝ Φ X') x
  | 0, _, _, _, _, _ => rfl
  | s + 1, m, x, hx, hZ', hX' => by
    have hZ'_ev := (hZ'.of_le (Nat.cast_le.mpr (by omega) :
      (((m + 1) + s + 1 : ℕ) : ℕ∞ω) ≤ _)).eventually
      (fun h ↦ ENat.natCast_ne_top _ (WithTop.coe_inj.mp h))
    have hX'_ev := (hX'.of_le (Nat.cast_le.mpr (by omega) :
      (((m + 1) + s + 1 : ℕ) : ℕ∞ω) ≤ _)).eventually
      (fun h ↦ ENat.natCast_ne_top _ (WithTop.coe_inj.mp h))
    have hcont := (contDiffAt_partialDiffeomorph Φ hx).continuousAt
    have hev : VectorField.pullback ℝ Φ (iteratedAd Z' s X') =ᶠ[𝓝 x]
        iteratedAd (VectorField.pullback ℝ Φ Z') s (VectorField.pullback ℝ Φ X') := by
      filter_upwards [Φ.open_source.mem_nhds hx, hcont.eventually hZ'_ev,
        hcont.eventually hX'_ev] with z hz hzZ hzX
      exact pullback_iteratedAd_apply s (m + 1) hz hzZ hzX
    have hZ_diff := (hZ'.of_le (Nat.cast_le.mpr (by omega) :
      (1 : ℕ∞ω) ≤ ((m + (s + 1) + 1 : ℕ) : ℕ∞ω))).differentiableAt one_ne_zero
    have had_diff := ((contDiffAt_iteratedAd s m (hZ'.of_le (Nat.cast_le.mpr (by omega)))
      (hX'.of_le (Nat.cast_le.mpr (by omega)))).of_le
      (Nat.cast_le.mpr (by omega) : (1 : ℕ∞ω) ≤ ((m + 1 : ℕ) : ℕ∞ω))).differentiableAt
      one_ne_zero
    rw [iteratedAd_succ, VectorField.pullback_lieBracket (by simp : minSmoothness ℝ 2 ≤ ∞)
      (contDiffAt_partialDiffeomorph Φ hx) hZ_diff had_diff,
      (EventuallyEq.refl _ _).lieBracket_vectorField_eq hev, ← iteratedAd_succ]

private theorem pullbackDist_le_fundamentalBundle_aux {Z' : F → F} {p : E} (hp : p ∈ Φ.source)
    (hD : ∀ᶠ x in 𝓝 p, D x = pullbackDist Φ D' x) (hZ' : ContDiffAt ℝ ∞ Z' (Φ p)) (k : ℕ) :
    pullbackDist Φ (fundamentalBundle D' Z' k) p ≤
      fundamentalBundle D (VectorField.pullback ℝ Φ Z') k p := by
  let e := tangentFDerivEquiv Φ hp; let Z := VectorField.pullback ℝ Φ Z'
  have hint : ∀ᶠ x in 𝓝 p,
      intersectionBundle D 1 x = pullbackDist Φ (intersectionBundle D' 1) x := by
    filter_upwards [Φ.open_source.mem_nhds hp, hD.eventually_nhds] with x hx hxD
    exact intersectionBundle_eq_pullbackDist Φ hx hxD 1
  have hsub : fundamentalBundle D' Z' k (Φ p) ≤
      (fundamentalBundle D Z k p).map (e : _ →ₗ[ℝ] _) := by
    rw [fundamentalBundle_def]; refine iSup₂_le fun s hs ↦ Submodule.span_le.mpr ?_
    rintro w ⟨X', hX', rfl⟩
    let X := VectorField.pullback ℝ Φ X'
    have hX := isSmoothSectionAt_pullback Φ hp hint hX'
    refine ⟨((iteratedAd Z s X p : E) : TangentSpace 𝓘(ℝ, E) p),
      iteratedAd_mem_fundamentalBundle (Finset.mem_range.mp hs) hX, ?_⟩
    have had := pullback_iteratedAd_apply Φ s 0 hp
      (hZ'.of_le (WithTop.coe_le_coe.mpr le_top)) (hX'.1.of_le (WithTop.coe_le_coe.mpr le_top))
    change ((fderiv ℝ Φ p (iteratedAd Z s X p) : F) : TangentSpace 𝓘(ℝ, F) (Φ p)) = _
    rw [← had, pullback_apply_source Φ _ hp, fderiv_apply_fderiv_symm_apply Φ hp]
  intro v hv
  have hv' : ((fderiv ℝ Φ p (v : E) : F) : TangentSpace 𝓘(ℝ, F) (Φ p)) ∈
      fundamentalBundle D' Z' k (Φ p) := hv
  obtain ⟨u, hu, huv⟩ := hsub hv'; exact e.injective huv ▸ hu

/-- **Naturality of `fundamentalBundle` under `PartialDiffeomorph`**. -/
theorem fundamentalBundle_eq_pullbackDist {Z' : F → F} {p : E} (hp : p ∈ Φ.source)
    (hD : ∀ᶠ x in 𝓝 p, D x = pullbackDist Φ D' x) (hZ' : ContDiffAt ℝ ∞ Z' (Φ p)) (k : ℕ) :
    fundamentalBundle D
        (fun x ↦ (VectorField.mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, F) Φ
          (fun y ↦ (Z' y : TangentSpace 𝓘(ℝ, F) y)) Φ.source x : E)) k p =
      pullbackDist Φ (fundamentalBundle D' Z' k) p := by
  rw [fundamentalBundle_congr_nhds (Eventually.of_forall fun _ ↦ rfl)
    (mpullbackWithin_eventuallyEq_pullback Φ Z' hp) k]
  let Z := VectorField.pullback ℝ Φ Z'
  refine le_antisymm ?_ (pullbackDist_le_fundamentalBundle_aux Φ hp hD hZ' k)
  have hleft : Φ.symm (Φ p) = p := Φ.left_inv hp
  have hZ : ContDiffAt ℝ ∞ Z (Φ.symm (Φ p)) := hleft.symm ▸ contDiffAt_pullback Φ hp hZ'
  have hround : VectorField.pullback ℝ Φ.symm Z =ᶠ[𝓝 (Φ p)] Z' := by
    filter_upwards [Φ.open_target.mem_nhds (Φ.map_source hp)] with y hy
    rw [pullback_apply_source Φ.symm Z hy]
    have hval : Z (Φ.symm.toPartialEquiv y) =
        fderiv ℝ Φ.symm (Φ (Φ.symm y)) (Z' (Φ (Φ.symm y))) :=
      pullback_apply_source Φ Z' (Φ.map_target hy)
    rw [hval]
    have hry : Φ.toPartialEquiv (Φ.symm.toPartialEquiv y) = y := Φ.right_inv hy
    have hcomp := DFunLike.congr_fun (fderiv_symm_comp_fderiv Φ.symm hy) (Z' y)
    change fderiv ℝ (↑Φ.toPartialEquiv) (Φ.symm.toPartialEquiv y)
      (fderiv ℝ (↑Φ.symm.toPartialEquiv) (Φ.toPartialEquiv (Φ.symm.toPartialEquiv y))
        (Z' (Φ.toPartialEquiv (Φ.symm.toPartialEquiv y)))) = Z' y
    rw [hry]; exact hcomp
  have hrev := pullbackDist_le_fundamentalBundle_aux Φ.symm (Φ.map_source hp)
    (eventually_symm_eq_pullbackDist Φ hp hD) hZ k
  rw [fundamentalBundle_congr_nhds (Eventually.of_forall fun _ ↦ rfl) hround k] at hrev
  exact le_pullbackDist_of_pullbackDist_symm_le Φ hp hrev

/-- **Naturality of `derivedVelocity` under `PartialDiffeomorph`**. -/
theorem derivedVelocity_eq_of_pullbackDist
    {p : E} (hp : p ∈ Φ.source) (hD : ∀ᶠ x in 𝓝 p, D x = pullbackDist Φ D' x)
    (k : ℕ) (j : Fin k) : derivedVelocity D k p j = derivedVelocity D' k (Φ p) j := by
  rw [derivedVelocity_def, derivedVelocity_def, derivedFlag_eq_pullbackDist Φ hp hD (j.val + 1),
    derivedFlag_eq_pullbackDist Φ hp hD j.val, finrank_pullbackDist Φ _ hp,
    finrank_pullbackDist Φ _ hp]

/-- **Naturality of `derivedSignature` under `PartialDiffeomorph`**. -/
theorem derivedSignature_eq_of_pullbackDist
    {p : E} (hp : p ∈ Φ.source) (hD : ∀ᶠ x in 𝓝 p, D x = pullbackDist Φ D' x)
    (k : ℕ) (j : Fin k) : derivedSignature D k p j = derivedSignature D' k (Φ p) j := by
  rw [derivedSignature_def, derivedSignature_def]
  split_ifs with h
  · rw [derivedVelocity_eq_of_pullbackDist Φ hp hD, derivedVelocity_eq_of_pullbackDist Φ hp hD]
  · exact derivedVelocity_eq_of_pullbackDist Φ hp hD k j

/-- **Naturality of `IsFundamentalFamilyOrderLt` under `PartialDiffeomorph`**: on an open subset
`U ⊆ Φ.source` where `D` agrees with `pullbackDist Φ D'`, `fun ℓ ↦ φ' ℓ ∘ Φ` is a fundamental
family of order `j` on `U` if and only if `φ'` is a fundamental family of order `j` on `Φ '' U`. -/
theorem isFundamentalFamilyOrderLt_comp_iff
    {U : Set E} (hU : IsOpen U) (hUsub : U ⊆ Φ.source)
    (hD : ∀ x ∈ U, D x = pullbackDist Φ D' x) (j : ℕ) {ρ : ℕ} (φ' : Fin ρ → F → ℝ) :
    IsFundamentalFamilyOrderLt D j U (fun ℓ ↦ φ' ℓ ∘ Φ) ↔
      IsFundamentalFamilyOrderLt D' j (Φ '' U) φ' := by
  have hImgOpen : IsOpen (Φ '' U) := by
    rw [image_eq_target_inter_preimage Φ hUsub]
    exact Φ.symm.toOpenPartialHomeomorph.isOpen_inter_preimage hU
  unfold IsFundamentalFamilyOrderLt
  rw [forall_congr' fun _ ↦ contDiffOn_comp_partialDiffeomorph_iff Φ hUsub, Set.forall_mem_image]
  refine and_congr_right fun hφ ↦ forall₂_congr fun p hpU ↦ ?_
  have hp : p ∈ Φ.source := hUsub hpU
  have hDp : ∀ᶠ x in 𝓝 p, D x = pullbackDist Φ D' x := eventually_of_mem (hU.mem_nhds hpU) hD
  have hfderiv (ℓ : Fin ρ) : fderiv ℝ (φ' ℓ ∘ Φ) p =
      covectorPullbackEquiv Φ hp (fderiv ℝ (φ' ℓ) (Φ p)) :=
    fderiv_comp p (((hφ ℓ).contDiffAt (hImgOpen.mem_nhds ⟨p, hpU, rfl⟩)).differentiableAt
      (by simp)) ((contDiffAt_partialDiffeomorph Φ hp).differentiableAt (by simp))
  have hmem_iff (ℓ : Fin ρ) :
      fderiv ℝ (φ' ℓ ∘ Φ) p ∈ intersectionAnnihilator D j p ↔
        fderiv ℝ (φ' ℓ) (Φ p) ∈ intersectionAnnihilator D' j (Φ p) := by
    rw [hfderiv ℓ]; exact covectorPullbackEquiv_mem_distAnnihilator Φ hp
      (intersectionBundle_eq_pullbackDist Φ hp hDp j) _
  have hcauchy_iff (c : Fin ρ → ℝ) :
      ∑ ℓ, c ℓ • fderiv ℝ (φ' ℓ ∘ Φ) p ∈ cauchyAnnihilator D j p ↔
        ∑ ℓ, c ℓ • fderiv ℝ (φ' ℓ) (Φ p) ∈ cauchyAnnihilator D' j (Φ p) := by
    have hsum : ∑ ℓ, c ℓ • fderiv ℝ (φ' ℓ ∘ Φ) p =
        covectorPullbackEquiv Φ hp (∑ ℓ, c ℓ • fderiv ℝ (φ' ℓ) (Φ p)) := by
      simp only [hfderiv, map_sum, map_smul]
    rw [hsum]; exact covectorPullbackEquiv_mem_distAnnihilator Φ hp
      (cauchyBundle_derivedFlag_eq_pullbackDist Φ hp hDp j) _
  refine ⟨fun ⟨hmem, hlin⟩ ↦ ?_, fun ⟨hmem', hlin'⟩ ↦ ?_⟩
  · have hmem' := fun ℓ ↦ (hmem_iff ℓ).mp (hmem ℓ)
    exact ⟨hmem', (linearIndependent_quotient_comap_iff hmem').mpr fun c hc ↦
      (linearIndependent_quotient_comap_iff hmem).mp hlin c ((hcauchy_iff c).mpr hc)⟩
  · have hmem := fun ℓ ↦ (hmem_iff ℓ).mpr (hmem' ℓ)
    exact ⟨hmem, (linearIndependent_quotient_comap_iff hmem).mpr fun c hc ↦
      (linearIndependent_quotient_comap_iff hmem').mp hlin' c ((hcauchy_iff c).mp hc)⟩

/-- **Naturality of `IsFundamentalFamilyTopOrder` under `PartialDiffeomorph`**. -/
theorem isFundamentalFamilyTopOrder_comp_iff {Z' : F → F} {tCoord' : F → ℝ}
    {U : Set E} (hU : IsOpen U) (hUsub : U ⊆ Φ.source) (hD : ∀ x ∈ U, D x = pullbackDist Φ D' x)
    (hZ' : ∀ p ∈ U, ContDiffAt ℝ ∞ Z' (Φ p)) (htCoord' : ∀ p ∈ U, DifferentiableAt ℝ tCoord' (Φ p))
    (k : ℕ) {ρ : ℕ} (φ' : Fin ρ → F → ℝ) :
    IsFundamentalFamilyTopOrder D
        (fun x ↦ (VectorField.mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, F) Φ
          (fun y ↦ (Z' y : TangentSpace 𝓘(ℝ, F) y)) Φ.source x : E))
        (tCoord' ∘ Φ) k U (fun ℓ ↦ φ' ℓ ∘ Φ) ↔
      IsFundamentalFamilyTopOrder D' Z' tCoord' k (Φ '' U) φ' := by
  have hImgOpen : IsOpen (Φ '' U) := by
    rw [image_eq_target_inter_preimage Φ hUsub]
    exact Φ.symm.toOpenPartialHomeomorph.isOpen_inter_preimage hU
  unfold IsFundamentalFamilyTopOrder
  rw [forall_congr' fun _ ↦ contDiffOn_comp_partialDiffeomorph_iff Φ hUsub, Set.forall_mem_image]
  refine and_congr_right fun hφ ↦ forall₂_congr fun p hpU ↦ ?_
  have hp : p ∈ Φ.source := hUsub hpU
  have hDp : ∀ᶠ x in 𝓝 p, D x = pullbackDist Φ D' x := eventually_of_mem (hU.mem_nhds hpU) hD
  have hΦd : DifferentiableAt ℝ Φ p :=
    (contDiffAt_partialDiffeomorph Φ hp).differentiableAt (by simp)
  have hfderiv (ℓ : Fin ρ) : fderiv ℝ (φ' ℓ ∘ Φ) p =
      covectorPullbackEquiv Φ hp (fderiv ℝ (φ' ℓ) (Φ p)) :=
    fderiv_comp p (((hφ ℓ).contDiffAt (hImgOpen.mem_nhds ⟨p, hpU, rfl⟩)).differentiableAt
      (by simp)) hΦd
  have htderiv : fderiv ℝ (tCoord' ∘ Φ) p = covectorPullbackEquiv Φ hp (fderiv ℝ tCoord' (Φ p)) :=
    fderiv_comp p (htCoord' p hpU) hΦd
  have hcons : Fin.cons (fderiv ℝ (tCoord' ∘ Φ) p) (fun ℓ ↦ fderiv ℝ (φ' ℓ ∘ Φ) p) =
      (covectorPullbackEquiv Φ hp).toLinearMap ∘
        Fin.cons (fderiv ℝ tCoord' (Φ p)) (fun ℓ ↦ fderiv ℝ (φ' ℓ) (Φ p)) := by
    ext i; refine Fin.cases ?_ (fun ℓ ↦ ?_) i
    · simp only [Fin.cons_zero, Function.comp_apply, LinearEquiv.coe_coe, htderiv]
    · simp only [Fin.cons_succ, Function.comp_apply, LinearEquiv.coe_coe, hfderiv ℓ]
  refine and_congr (forall_congr' fun ℓ ↦ ?_) ?_
  · rw [hfderiv ℓ]; exact covectorPullbackEquiv_mem_distAnnihilator Φ hp
      (fundamentalBundle_eq_pullbackDist Φ hp hDp (hZ' p hpU) k) _
  · rw [hcons]; exact LinearMap.linearIndependent_iff (covectorPullbackEquiv Φ hp).toLinearMap
      (LinearMap.ker_eq_bot.mpr (covectorPullbackEquiv Φ hp).injective)

end DiffeomorphNaturality

/-! ### 6. Concrete benchmarks: constant subspaces and the standard contact distribution -/

section Benchmarks

/-- For any closed subspace `S ≤ E`, the constant distribution `q ↦ S` has `derivedStep = S`. -/
theorem derivedStep_const_of_isClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Submodule ℝ E} (hS : IsClosed (S : Set E)) (p : E) :
    derivedStep (fun q : E ↦ (S : Submodule ℝ (TangentSpace 𝓘(ℝ, E) q))) p =
      (S : Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)) := by
  let D : (q : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) q) :=
    fun q ↦ (S : Submodule ℝ (TangentSpace 𝓘(ℝ, E) q))
  refine le_antisymm ?_ (le_derivedStep D p)
  unfold derivedStep
  refine sup_le le_rfl (Submodule.span_le.mpr ?_)
  rintro w ⟨X, Y, hX, hY, rfl⟩
  exact S.sub_mem
    (TauCeti.fderiv_apply_mem_of_eventually_sub_mem hS
      (hY.2.mono fun _ hq ↦ S.sub_mem hq hY.apply_mem) (X p))
    (TauCeti.fderiv_apply_mem_of_eventually_sub_mem hS
      (hX.2.mono fun _ hq ↦ S.sub_mem hq hX.apply_mem) (Y p))

/-- For any closed subspace `S ≤ E`, every stage of `derivedFlag` of `q ↦ S` equals `S`. -/
theorem derivedFlag_const_of_isClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Submodule ℝ E} (hS : IsClosed (S : Set E)) (j : ℕ) (p : E) :
    derivedFlag (fun q : E ↦ (S : Submodule ℝ (TangentSpace 𝓘(ℝ, E) q))) j p =
      (S : Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)) := by
  induction j generalizing p with
  | zero => rfl
  | succ _ ih =>
    have heq : ∀ᶠ q in 𝓝 p,
        derivedFlag (fun r : E ↦ (S : Submodule ℝ (TangentSpace 𝓘(ℝ, E) r))) _ q =
          (S : Submodule ℝ (TangentSpace 𝓘(ℝ, E) q)) := Eventually.of_forall ih
    exact (derivedStep_congr_nhds heq).trans (derivedStep_const_of_isClosed hS p)

/-- For any closed subspace `S ≤ E`, the Cauchy bundle of `q ↦ S` equals `S`. -/
theorem cauchyBundle_const_of_isClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Submodule ℝ E} (hS : IsClosed (S : Set E)) (p : E) :
    cauchyBundle (fun q : E ↦ (S : Submodule ℝ (TangentSpace 𝓘(ℝ, E) q))) p =
      (S : Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)) := by
  let D : (q : E) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) q) :=
    fun q ↦ (S : Submodule ℝ (TangentSpace 𝓘(ℝ, E) q))
  refine le_antisymm (cauchyBundle_le D p) fun v hv ↦ ?_
  let v₀ : E := v
  refine mem_cauchyBundle_iff.mpr ⟨hv, fun _ ↦ v₀,
    ⟨contDiffAt_const, Eventually.of_forall fun _ ↦ hv⟩, rfl, fun Y hY ↦ ?_⟩
  have hbr : VectorField.lieBracket ℝ (fun _ : E ↦ v₀) Y p = fderiv ℝ Y p v₀ := by
    simp [VectorField.lieBracket_eq]
  rw [hbr]
  exact TauCeti.fderiv_apply_mem_of_eventually_sub_mem hS
    (hY.2.mono fun _ hq ↦ S.sub_mem hq hY.apply_mem) v₀

/-- For any finite-dimensional subspace `S ≤ E`, the constant distribution `q ↦ S` has
`derivedStep = S`. -/
@[simp] theorem derivedStep_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) [FiniteDimensional ℝ S] (p : E) :
    derivedStep (fun q : E ↦ (S : Submodule ℝ (TangentSpace 𝓘(ℝ, E) q))) p =
      (S : Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)) :=
  derivedStep_const_of_isClosed S.isClosed_of_finiteDimensional p

/-- For any finite-dimensional subspace `S ≤ E`, every stage of `derivedFlag` of `q ↦ S` equals
`S`. -/
@[simp] theorem derivedFlag_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) [FiniteDimensional ℝ S] (j : ℕ) (p : E) :
    derivedFlag (fun q : E ↦ (S : Submodule ℝ (TangentSpace 𝓘(ℝ, E) q))) j p =
      (S : Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)) :=
  derivedFlag_const_of_isClosed S.isClosed_of_finiteDimensional j p

/-- For any finite-dimensional subspace `S ≤ E`, the Cauchy bundle of `q ↦ S` equals `S`. -/
@[simp] theorem cauchyBundle_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) [FiniteDimensional ℝ S] (p : E) :
    cauchyBundle (fun q : E ↦ (S : Submodule ℝ (TangentSpace 𝓘(ℝ, E) q))) p =
      (S : Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)) :=
  cauchyBundle_const_of_isClosed S.isClosed_of_finiteDimensional p

private def contactX₀ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun _ ↦ (1, 0, 0)

private def contactX₁ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q ↦ (0, 1, q.1)

private theorem isSmoothSectionAt_contactX₀ (p : ℝ × ℝ × ℝ) :
    IsSmoothSectionAt (fun q ↦ (TauCeti.standardContactDistribution ℝ q :
      Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q))) p contactX₀ :=
  ⟨contDiffAt_const, Eventually.of_forall fun q ↦
    show ((1, 0, 0) : ℝ × ℝ × ℝ) ∈ TauCeti.standardContactDistribution ℝ q by simp⟩

private theorem isSmoothSectionAt_contactX₁ (p : ℝ × ℝ × ℝ) :
    IsSmoothSectionAt (fun q ↦ (TauCeti.standardContactDistribution ℝ q :
      Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q))) p contactX₁ :=
  ⟨(contDiff_const.prodMk (contDiff_const.prodMk contDiff_fst)).contDiffAt,
    Eventually.of_forall fun q ↦
      show ((0, 1, q.1) : ℝ × ℝ × ℝ) ∈ TauCeti.standardContactDistribution ℝ q by simp⟩

private theorem hasFDerivAt_contactX₁ (p : ℝ × ℝ × ℝ) :
    HasFDerivAt contactX₁ ((0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ).prod
      ((0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))) p :=
  (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk hasFDerivAt_fst)

/-- **Contact-distribution benchmark (derived step)**: the standard contact distribution
`ker(dz - x dy)` on `ℝ³` is bracket-generating in one step at every point `p`. -/
@[simp] theorem derivedStep_standardContactDistribution (p : ℝ × ℝ × ℝ) :
    derivedStep (fun q ↦ (TauCeti.standardContactDistribution ℝ q :
      Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q))) p = ⊤ := by
  let D : (q : ℝ × ℝ × ℝ) → Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q) :=
    fun q ↦ (TauCeti.standardContactDistribution ℝ q :
      Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q))
  rw [eq_top_iff]; intro v _
  have hX₀ := isSmoothSectionAt_contactX₀ p; have hX₁ := isSmoothSectionAt_contactX₁ p
  have hbr : VectorField.lieBracket ℝ contactX₀ contactX₁ p = (0, 0, 1) := by
    have hd₀ : HasFDerivAt contactX₀ (0 : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) p :=
      hasFDerivAt_const ((1, 0, 0) : ℝ × ℝ × ℝ) p
    simp [VectorField.lieBracket_eq, contactX₀, hd₀.fderiv, (hasFDerivAt_contactX₁ p).fderiv]
  have h100 : (((1, 0, 0) : ℝ × ℝ × ℝ) : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) ∈ derivedStep D p :=
    le_derivedStep D p hX₀.apply_mem
  have h01x : (((0, 1, p.1) : ℝ × ℝ × ℝ) : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) ∈ derivedStep D p :=
    le_derivedStep D p hX₁.apply_mem
  have h001 : (((0, 0, 1) : ℝ × ℝ × ℝ) : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) ∈ derivedStep D p := by
    have hm := lieBracket_mem_derivedStep hX₀ hX₁; rwa [hbr] at hm
  let u : ℝ × ℝ × ℝ := v
  have hv_eq : v = (u.1 • (((1, 0, 0) : ℝ × ℝ × ℝ) : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) +
      u.2.1 • (((0, 1, p.1) : ℝ × ℝ × ℝ) : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) +
      (u.2.2 - u.2.1 * p.1) • (((0, 0, 1) : ℝ × ℝ × ℝ) : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p)) := by
    change u = u.1 • ((1, 0, 0) : ℝ × ℝ × ℝ) + u.2.1 • ((0, 1, p.1) : ℝ × ℝ × ℝ) +
      (u.2.2 - u.2.1 * p.1) • ((0, 0, 1) : ℝ × ℝ × ℝ)
    exact Prod.ext (by simp [mul_comm]) (Prod.ext (by simp [mul_comm]) (by simp [mul_comm]))
  rw [hv_eq]
  exact (derivedStep D p).add_mem ((derivedStep D p).add_mem
    ((derivedStep D p).smul_mem _ h100) ((derivedStep D p).smul_mem _ h01x))
    ((derivedStep D p).smul_mem _ h001)

/-- **Contact-distribution benchmark (`derivedFlag` at stage `1`)**:
`derivedFlag (TauCeti.standardContactDistribution ℝ) 1 p = ⊤` for every `p : ℝ × ℝ × ℝ` (in
particular at `0`). -/
theorem derivedFlag_one_standardContactDistribution (p : ℝ × ℝ × ℝ) :
    derivedFlag (fun q ↦ (TauCeti.standardContactDistribution ℝ q :
      Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q))) 1 p = ⊤ :=
  derivedStep_standardContactDistribution p

/-- **Contact-distribution benchmark (Cauchy bundle)**: `TauCeti.standardContactDistribution ℝ` has
trivial Cauchy characteristic fiber `⊥` at every point `p : ℝ × ℝ × ℝ` (in particular at `0`). -/
@[simp] theorem cauchyBundle_standardContactDistribution (p : ℝ × ℝ × ℝ) :
    cauchyBundle (fun q ↦ (TauCeti.standardContactDistribution ℝ q :
      Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q))) p = ⊥ := by
  rw [eq_bot_iff]; intro v hv
  obtain ⟨hvD, Y, hY, hYp, hYbr⟩ := mem_cauchyBundle_iff.mp hv
  have hYd : HasFDerivAt Y (fderiv ℝ Y p) p := (hY.1.differentiableAt (by simp)).hasFDerivAt
  have hg0 : (fun q : ℝ × ℝ × ℝ ↦ (Y q).2.2 - q.1 * (Y q).2.1) =ᶠ[𝓝 p] 0 :=
    hY.2.mono fun q hq ↦ sub_eq_zero.mpr (TauCeti.mem_standardContactDistribution.mp
      (show (Y q : ℝ × ℝ × ℝ) ∈ TauCeti.standardContactDistribution ℝ q from hq))
  have hgd := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp p hYd)).sub
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).mul
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp p hYd)))
  have hgd_zero : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ (Y q).2.2 - q.1 * (Y q).2.1)
      (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) p :=
    (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hg0
  have hYp' : Y p = (v : ℝ × ℝ × ℝ) := hYp
  have hrel (w : ℝ × ℝ × ℝ) :
      (fderiv ℝ Y p w).2.2 - p.1 * (fderiv ℝ Y p w).2.1 = w.1 * (v : ℝ × ℝ × ℝ).2.1 := by
    have hw := DFunLike.congr_fun (hgd.unique hgd_zero) w
    change (fderiv ℝ Y p w).2.2 - (p.1 * (fderiv ℝ Y p w).2.1 + (Y p).2.1 * w.1) = 0 at hw
    rw [hYp'] at hw; linarith
  have hb0 := TauCeti.mem_standardContactDistribution.mp
    (show VectorField.lieBracket ℝ Y contactX₀ p ∈ TauCeti.standardContactDistribution ℝ p from
      hYbr contactX₀ (isSmoothSectionAt_contactX₀ p))
  have hbr0 : VectorField.lieBracket ℝ Y contactX₀ p = -fderiv ℝ Y p (1, 0, 0) := by
    have hd₀ : HasFDerivAt contactX₀ (0 : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) p :=
      hasFDerivAt_const ((1, 0, 0) : ℝ × ℝ × ℝ) p
    simp [VectorField.lieBracket_eq, contactX₀, hd₀.fderiv]
  rw [hbr0] at hb0
  have hv21 : (v : ℝ × ℝ × ℝ).2.1 = 0 := by
    have h1 := hrel (1, 0, 0); simp only [Prod.snd_neg, Prod.fst_neg, one_mul] at hb0 h1; linarith
  have hb1 := TauCeti.mem_standardContactDistribution.mp
    (show VectorField.lieBracket ℝ Y contactX₁ p ∈ TauCeti.standardContactDistribution ℝ p from
      hYbr contactX₁ (isSmoothSectionAt_contactX₁ p))
  have hbr1 : VectorField.lieBracket ℝ Y contactX₁ p =
      (0, 0, (v : ℝ × ℝ × ℝ).1) - fderiv ℝ Y p (0, 1, p.1) := by
    simp [VectorField.lieBracket_eq, contactX₁, (hasFDerivAt_contactX₁ p).fderiv, hYp']; rfl
  rw [hbr1] at hb1
  have hv1 : (v : ℝ × ℝ × ℝ).1 = 0 := by
    have h2 := hrel (0, 1, p.1)
    simp only [Prod.snd_sub, Prod.fst_sub, zero_mul] at hb1 h2; linarith
  have hvD' := TauCeti.mem_standardContactDistribution.mp
    (show (v : ℝ × ℝ × ℝ) ∈ TauCeti.standardContactDistribution ℝ p from hvD)
  have hv22 : (v : ℝ × ℝ × ℝ).2.2 = 0 := by rw [hvD', hv21, mul_zero]
  rw [Submodule.mem_bot]; exact Prod.ext hv1 (Prod.ext hv21 hv22)

end Benchmarks

end PaperLib.Manifold
