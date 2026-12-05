/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Quaternion.QuaternionicMap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Fredholm.Adjoint

/-!
# Chiral Adjoint Pairs, McKean–Singer Cancellation, Heat Supertraces, and Kramers Parity

Algebraic and Hilbert-analytic foundations of McKean–Singer spectral cancellation, equivariant heat
supertrace invariance, Fredholm chiral indices, and quaternionic Kramers index parity:

1. **Chiral Laplacians, intertwiners, and formal adjoint pairs**: For `Dpos : Epos →ₗ[R] Eneg` and
   `Dneg : Eneg →ₗ[R] Epos`, `chiralLaplacianPos Dpos Dneg := Dneg.comp Dpos` and
   `chiralLaplacianNeg Dpos Dneg := Dpos.comp Dneg` commute with every `IsChiralIntertwiner`. Over
   `RCLike 𝕜`, `IsChiralAdjointPair Dpos Dneg` (`∀ u v, ⟪Dpos u, v⟫_𝕜 = ⟪u, Dneg v⟫_𝕜`) makes both
   Laplacians formally self-adjoint with `⟪Δ⁺ u, u⟫_𝕜 = (‖Dpos u‖ : 𝕜) ^ 2`, `ker Δ⁺ = ker Dpos`,
   `ker Δ⁻ = ker Dneg`, `range D⁻ ≤ (ker D⁺)ᗮ`, and real nonnegative point spectrum.
2. **McKean–Singer nonzero eigenspace isomorphism and trace cancellation**: Over any field `𝕜`,
   every `μ ≠ 0` induces `mcKeanSingerEigenspaceEquiv Dpos Dneg hμ : eigenspace Δ⁺ μ ≃ₗ[𝕜]
   eigenspace Δ⁻ μ` (`u ↦ Dpos u`, inverse `v ↦ μ⁻¹ • Dneg v`), intertwining restricted chiral
   intertwiners and forcing `chiralModeSupertrace hT μ = 0`.
3. **Heat supertrace invariance, Hilbert Fredholm index, and Kramers parity**: Under
   `IsChiralAdjointPair`, `chiralModeSupertrace hT 0 = chiralZeroModeSupertrace hT`. Any real
   spectral family `lam : ι → ℝ` with unique zero-mode index `lam i₀ = 0` has summable heat
   supertrace equal to `chiralZeroModeSupertrace hT` for all `t : ℝ`, with vanishing derivative and
   identity specialization `(finrank 𝕜 (ker Dpos) : ℤ) - finrank 𝕜 (ker Dneg)`. On Hilbert spaces,
   `(L, L.adjoint)` is a chiral adjoint pair with Fredholm index
   `finrank 𝕜 L.ker - finrank 𝕜 L.adjoint.ker`. Over `ℂ`, intertwining quaternionic maps
   (`PaperLib.LinearMap.IsQuaternionicMap`) force even kernel dimensions and an even chiral index.

## Main declarations

- `TauCeti.chiralLaplacianPos`, `TauCeti.chiralLaplacianNeg`, `TauCeti.IsChiralIntertwiner`,
  `TauCeti.IsChiralAdjointPair`.
- `TauCeti.IsChiralAdjointPair.inner_chiralLaplacianPos_self`,
  `TauCeti.IsChiralAdjointPair.ker_chiralLaplacianPos_eq_ker`,
  `TauCeti.IsChiralAdjointPair.eigenspace_chiralLaplacianPos_zero`,
  `TauCeti.IsChiralAdjointPair.range_neg_le_orthogonal_ker_pos`,
  `TauCeti.IsChiralAdjointPair.isSymmetric_chiralLaplacianPos`,
  `TauCeti.IsChiralAdjointPair.im_eq_zero_of_mem_eigenspace_chiralLaplacianPos`,
  `TauCeti.IsChiralAdjointPair.re_nonneg_of_mem_eigenspace_chiralLaplacianPos`,
  `TauCeti.IsChiralAdjointPair.eq_zero_iff_map_eq_zero_of_mem_eigenspace_pos`.
- `TauCeti.mcKeanSingerEigenspaceEquiv`, `TauCeti.finrank_eigenspace_chiralLaplacianPos_eq`,
  `TauCeti.chiralIntertwinerPosEigenspace`, `TauCeti.chiralIntertwinerNegEigenspace`,
  `TauCeti.mcKeanSingerEigenspaceEquiv_chiralIntertwinerPosEigenspace`,
  `TauCeti.trace_chiralIntertwinerPosEigenspace_eq`.
- `TauCeti.chiralModeSupertrace`, `TauCeti.chiralZeroModeSupertrace`,
  `TauCeti.chiralModeSupertrace_eq_zero_of_ne_zero`,
  `TauCeti.IsChiralAdjointPair.chiralModeSupertrace_zero_eq`,
  `TauCeti.summable_exp_mul_chiralModeSupertrace`, `TauCeti.tsum_exp_mul_chiralModeSupertrace_eq`,
  `TauCeti.hasDerivAt_tsum_exp_mul_chiralModeSupertrace`,
  `TauCeti.deriv_tsum_exp_mul_chiralModeSupertrace`, `TauCeti.tsum_exp_mul_chiralModeSupertrace_id`.
- `TauCeti.isChiralAdjointPair_toLinearMap_adjoint`, `ContinuousLinearMap.ker_adjoint_comp_self`,
  `ContinuousLinearMap.ker_self_comp_adjoint`,
  `TauCeti.index_eq_finrank_ker_sub_finrank_ker_adjoint`,
  `TauCeti.coe_index_eq_chiralZeroModeSupertrace_id`,
  `TauCeti.even_finrank_ker_of_isQuaternionicMap`,
  `TauCeti.two_dvd_chiralIndex_of_isQuaternionicMap`, `TauCeti.two_dvd_index_of_isQuaternionicMap`.
-/

@[expose] public section

namespace TauCeti

open scoped InnerProduct InnerProductSpace

/-! ### Chiral Laplacians and equivariant chiral intertwiners -/

section Semiring

variable {R Epos Eneg : Type*} [Semiring R]
  [AddCommMonoid Epos] [Module R Epos] [AddCommMonoid Eneg] [Module R Eneg]

/-- The **positive chiral Laplacian** `Δ⁺ := D⁻ ∘ D⁺ : Epos →ₗ[R] Epos`. -/
def chiralLaplacianPos (Dpos : Epos →ₗ[R] Eneg) (Dneg : Eneg →ₗ[R] Epos) : Epos →ₗ[R] Epos :=
  Dneg.comp Dpos

theorem chiralLaplacianPos_def (Dpos : Epos →ₗ[R] Eneg) (Dneg : Eneg →ₗ[R] Epos) :
    chiralLaplacianPos Dpos Dneg = Dneg.comp Dpos := rfl

@[simp, grind =] theorem chiralLaplacianPos_apply (Dpos : Epos →ₗ[R] Eneg)
    (Dneg : Eneg →ₗ[R] Epos) (u : Epos) : chiralLaplacianPos Dpos Dneg u = Dneg (Dpos u) := rfl

@[simp] theorem chiralLaplacianPos_zero_left (Dneg : Eneg →ₗ[R] Epos) :
    chiralLaplacianPos (0 : Epos →ₗ[R] Eneg) Dneg = 0 := by ext; simp

@[simp] theorem chiralLaplacianPos_zero_right (Dpos : Epos →ₗ[R] Eneg) :
    chiralLaplacianPos Dpos (0 : Eneg →ₗ[R] Epos) = 0 := by ext; simp

/-- The **negative chiral Laplacian** `Δ⁻ := D⁺ ∘ D⁻ : Eneg →ₗ[R] Eneg`. -/
def chiralLaplacianNeg (Dpos : Epos →ₗ[R] Eneg) (Dneg : Eneg →ₗ[R] Epos) : Eneg →ₗ[R] Eneg :=
  Dpos.comp Dneg

theorem chiralLaplacianNeg_def (Dpos : Epos →ₗ[R] Eneg) (Dneg : Eneg →ₗ[R] Epos) :
    chiralLaplacianNeg Dpos Dneg = Dpos.comp Dneg := rfl

@[simp, grind =] theorem chiralLaplacianNeg_apply (Dpos : Epos →ₗ[R] Eneg)
    (Dneg : Eneg →ₗ[R] Epos) (v : Eneg) : chiralLaplacianNeg Dpos Dneg v = Dpos (Dneg v) := rfl

@[simp] theorem chiralLaplacianNeg_zero_left (Dneg : Eneg →ₗ[R] Epos) :
    chiralLaplacianNeg (0 : Epos →ₗ[R] Eneg) Dneg = 0 := by ext; simp

@[simp] theorem chiralLaplacianNeg_zero_right (Dpos : Epos →ₗ[R] Eneg) :
    chiralLaplacianNeg Dpos (0 : Eneg →ₗ[R] Epos) = 0 := by ext; simp

/-- Swapping `(Dpos, Dneg)` exchanges `chiralLaplacianNeg` and `chiralLaplacianPos`. -/
theorem chiralLaplacianNeg_eq_chiralLaplacianPos_swap
    (Dpos : Epos →ₗ[R] Eneg) (Dneg : Eneg →ₗ[R] Epos) :
    chiralLaplacianNeg Dpos Dneg = chiralLaplacianPos Dneg Dpos := rfl

/-- `Dpos` intertwines `chiralLaplacianPos` with `chiralLaplacianNeg`. -/
theorem comp_chiralLaplacianPos (Dpos : Epos →ₗ[R] Eneg) (Dneg : Eneg →ₗ[R] Epos) :
    Dpos.comp (chiralLaplacianPos Dpos Dneg) = (chiralLaplacianNeg Dpos Dneg).comp Dpos :=
  (LinearMap.comp_assoc Dpos Dneg Dpos).symm

/-- `Dneg` intertwines `chiralLaplacianNeg` with `chiralLaplacianPos`. -/
theorem comp_chiralLaplacianNeg (Dpos : Epos →ₗ[R] Eneg) (Dneg : Eneg →ₗ[R] Epos) :
    Dneg.comp (chiralLaplacianNeg Dpos Dneg) = (chiralLaplacianPos Dpos Dneg).comp Dneg :=
  (LinearMap.comp_assoc Dneg Dpos Dneg).symm

/-- A pair of `R`-linear endomorphisms `(Tpos, Tneg)` is a **chiral intertwiner** for `(Dpos, Dneg)`
if `Dpos ∘ Tpos = Tneg ∘ Dpos` and `Dneg ∘ Tneg = Tpos ∘ Dneg`. -/
def IsChiralIntertwiner (Dpos : Epos →ₗ[R] Eneg) (Dneg : Eneg →ₗ[R] Epos)
    (Tpos : Epos →ₗ[R] Epos) (Tneg : Eneg →ₗ[R] Eneg) : Prop :=
  Dpos.comp Tpos = Tneg.comp Dpos ∧ Dneg.comp Tneg = Tpos.comp Dneg

@[grind =] theorem isChiralIntertwiner_iff {Dpos : Epos →ₗ[R] Eneg} {Dneg : Eneg →ₗ[R] Epos}
    {Tpos : Epos →ₗ[R] Epos} {Tneg : Eneg →ₗ[R] Eneg} :
    IsChiralIntertwiner Dpos Dneg Tpos Tneg ↔
      Dpos.comp Tpos = Tneg.comp Dpos ∧ Dneg.comp Tneg = Tpos.comp Dneg := Iff.rfl

namespace IsChiralIntertwiner

section Single

variable {Dpos : Epos →ₗ[R] Eneg} {Dneg : Eneg →ₗ[R] Epos}
  {Tpos : Epos →ₗ[R] Epos} {Tneg : Eneg →ₗ[R] Eneg}
  (hT : IsChiralIntertwiner Dpos Dneg Tpos Tneg)
include hT

/-- Positive intertwining identity `Dpos ∘ Tpos = Tneg ∘ Dpos`. -/
theorem comp_pos : Dpos.comp Tpos = Tneg.comp Dpos := hT.1

/-- Negative intertwining identity `Dneg ∘ Tneg = Tpos ∘ Dneg`. -/
theorem comp_neg : Dneg.comp Tneg = Tpos.comp Dneg := hT.2

/-- Pointwise positive intertwining identity `Dpos (Tpos u) = Tneg (Dpos u)`. -/
theorem apply_pos (u : Epos) : Dpos (Tpos u) = Tneg (Dpos u) := LinearMap.congr_fun hT.1 u

/-- Pointwise negative intertwining identity `Dneg (Tneg v) = Tpos (Dneg v)`. -/
theorem apply_neg (v : Eneg) : Dneg (Tneg v) = Tpos (Dneg v) := LinearMap.congr_fun hT.2 v

/-- Swapping chiralities sends a chiral intertwiner for `(Dpos, Dneg)` to one for `(Dneg, Dpos)`. -/
theorem symm : IsChiralIntertwiner Dneg Dpos Tneg Tpos := ⟨hT.2, hT.1⟩

/-- The positive component `Tpos` of a chiral intertwiner commutes with `chiralLaplacianPos`. -/
theorem commute_chiralLaplacianPos : Commute Tpos (chiralLaplacianPos Dpos Dneg) := by
  change Tpos.comp (Dneg.comp Dpos) = (Dneg.comp Dpos).comp Tpos
  rw [← LinearMap.comp_assoc, ← hT.2, LinearMap.comp_assoc, ← hT.1, ← LinearMap.comp_assoc]

/-- The negative component `Tneg` of a chiral intertwiner commutes with `chiralLaplacianNeg`. -/
theorem commute_chiralLaplacianNeg : Commute Tneg (chiralLaplacianNeg Dpos Dneg) :=
  hT.symm.commute_chiralLaplacianPos

/-- The positive component `Tpos` of a chiral intertwiner preserves `LinearMap.ker Dpos`. -/
theorem mapsTo_ker_pos : ∀ u ∈ LinearMap.ker Dpos, Tpos u ∈ LinearMap.ker Dpos := fun u hu ↦ by
  rw [LinearMap.mem_ker] at hu ⊢; rw [hT.apply_pos, hu, map_zero]

/-- The negative component `Tneg` of a chiral intertwiner preserves `LinearMap.ker Dneg`. -/
theorem mapsTo_ker_neg : ∀ v ∈ LinearMap.ker Dneg, Tneg v ∈ LinearMap.ker Dneg :=
  hT.symm.mapsTo_ker_pos

end Single

/-- The pair of identity endomorphisms intertwines every chiral pair. -/
protected theorem id (Dpos : Epos →ₗ[R] Eneg) (Dneg : Eneg →ₗ[R] Epos) :
    IsChiralIntertwiner Dpos Dneg LinearMap.id LinearMap.id := ⟨by ext; simp, by ext; simp⟩

/-- The pair of zero endomorphisms intertwines every chiral pair. -/
protected theorem zero (Dpos : Epos →ₗ[R] Eneg) (Dneg : Eneg →ₗ[R] Epos) :
    IsChiralIntertwiner Dpos Dneg 0 0 := ⟨by ext; simp, by ext; simp⟩

/-- The chiral Laplacians `(Δ⁺, Δ⁻)` themselves form a canonical chiral intertwiner. -/
theorem chiralLaplacian (Dpos : Epos →ₗ[R] Eneg) (Dneg : Eneg →ₗ[R] Epos) :
    IsChiralIntertwiner Dpos Dneg (chiralLaplacianPos Dpos Dneg) (chiralLaplacianNeg Dpos Dneg) :=
  ⟨comp_chiralLaplacianPos Dpos Dneg, comp_chiralLaplacianNeg Dpos Dneg⟩

section Binary

variable {Dpos : Epos →ₗ[R] Eneg} {Dneg : Eneg →ₗ[R] Epos}
  {Tpos₁ Tpos₂ : Epos →ₗ[R] Epos} {Tneg₁ Tneg₂ : Eneg →ₗ[R] Eneg}

/-- Chiral intertwiners are closed under componentwise addition. -/
theorem add (h₁ : IsChiralIntertwiner Dpos Dneg Tpos₁ Tneg₁)
    (h₂ : IsChiralIntertwiner Dpos Dneg Tpos₂ Tneg₂) :
    IsChiralIntertwiner Dpos Dneg (Tpos₁ + Tpos₂) (Tneg₁ + Tneg₂) :=
  ⟨by rw [LinearMap.comp_add, LinearMap.add_comp, h₁.1, h₂.1],
    by rw [LinearMap.comp_add, LinearMap.add_comp, h₁.2, h₂.2]⟩

/-- Chiral intertwiners are closed under componentwise composition. -/
theorem comp (h₁ : IsChiralIntertwiner Dpos Dneg Tpos₁ Tneg₁)
    (h₂ : IsChiralIntertwiner Dpos Dneg Tpos₂ Tneg₂) :
    IsChiralIntertwiner Dpos Dneg (Tpos₁.comp Tpos₂) (Tneg₁.comp Tneg₂) :=
  ⟨by rw [← LinearMap.comp_assoc, h₁.1, LinearMap.comp_assoc, h₂.1, ← LinearMap.comp_assoc],
    by rw [← LinearMap.comp_assoc, h₁.2, LinearMap.comp_assoc, h₂.2, ← LinearMap.comp_assoc]⟩

end Binary

end IsChiralIntertwiner

end Semiring

section CommSemiring

variable {R Epos Eneg : Type*} [CommSemiring R]
  [AddCommMonoid Epos] [Module R Epos] [AddCommMonoid Eneg] [Module R Eneg]

/-- Over a commutative semiring, chiral intertwiners are closed under common scalar multiples. -/
theorem IsChiralIntertwiner.smul {Dpos : Epos →ₗ[R] Eneg} {Dneg : Eneg →ₗ[R] Epos}
    {Tpos : Epos →ₗ[R] Epos} {Tneg : Eneg →ₗ[R] Eneg}
    (hT : IsChiralIntertwiner Dpos Dneg Tpos Tneg) (c : R) :
    IsChiralIntertwiner Dpos Dneg (c • Tpos) (c • Tneg) :=
  ⟨by rw [LinearMap.comp_smul, LinearMap.smul_comp, hT.1],
    by rw [LinearMap.comp_smul, LinearMap.smul_comp, hT.2]⟩

end CommSemiring

section Ring

variable {R Epos Eneg : Type*} [Ring R]
  [AddCommGroup Epos] [Module R Epos] [AddCommGroup Eneg] [Module R Eneg]
  {Dpos : Epos →ₗ[R] Eneg} {Dneg : Eneg →ₗ[R] Epos}

/-- Chiral intertwiners are closed under negation. -/
theorem IsChiralIntertwiner.neg {Tpos : Epos →ₗ[R] Epos} {Tneg : Eneg →ₗ[R] Eneg}
    (hT : IsChiralIntertwiner Dpos Dneg Tpos Tneg) :
    IsChiralIntertwiner Dpos Dneg (-Tpos) (-Tneg) :=
  ⟨by rw [LinearMap.comp_neg, LinearMap.neg_comp, hT.1],
    by rw [LinearMap.comp_neg, LinearMap.neg_comp, hT.2]⟩

/-- Chiral intertwiners are closed under subtraction. -/
theorem IsChiralIntertwiner.sub {Tpos₁ Tpos₂ : Epos →ₗ[R] Epos} {Tneg₁ Tneg₂ : Eneg →ₗ[R] Eneg}
    (h₁ : IsChiralIntertwiner Dpos Dneg Tpos₁ Tneg₁)
    (h₂ : IsChiralIntertwiner Dpos Dneg Tpos₂ Tneg₂) :
    IsChiralIntertwiner Dpos Dneg (Tpos₁ - Tpos₂) (Tneg₁ - Tneg₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

end Ring

/-! ### Formal adjoint chiral pairs, kernel identities, and spectral nonnegativity -/

section SeminormedAdjoint

variable {𝕜 Epos Eneg : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup Epos] [InnerProductSpace 𝕜 Epos]
  [SeminormedAddCommGroup Eneg] [InnerProductSpace 𝕜 Eneg]

/-- Two `𝕜`-linear maps `Dpos : Epos →ₗ[𝕜] Eneg` and `Dneg : Eneg →ₗ[𝕜] Epos` between inner product
spaces form a **formal adjoint chiral pair** if `⟪Dpos u, v⟫_𝕜 = ⟪u, Dneg v⟫_𝕜` for all `u, v`. -/
def IsChiralAdjointPair (Dpos : Epos →ₗ[𝕜] Eneg) (Dneg : Eneg →ₗ[𝕜] Epos) : Prop :=
  ∀ (u : Epos) (v : Eneg), ⟪Dpos u, v⟫_𝕜 = ⟪u, Dneg v⟫_𝕜

@[grind =] theorem isChiralAdjointPair_iff {Dpos : Epos →ₗ[𝕜] Eneg}
    {Dneg : Eneg →ₗ[𝕜] Epos} :
    IsChiralAdjointPair Dpos Dneg ↔ ∀ (u : Epos) (v : Eneg), ⟪Dpos u, v⟫_𝕜 = ⟪u, Dneg v⟫_𝕜 :=
  Iff.rfl

namespace IsChiralAdjointPair

/-- The pair of zero maps forms a formal adjoint chiral pair. -/
protected theorem zero : IsChiralAdjointPair (0 : Epos →ₗ[𝕜] Eneg) (0 : Eneg →ₗ[𝕜] Epos) :=
  fun _ _ ↦ by simp

/-- The identity map on an inner product space forms a chiral adjoint pair with itself. -/
protected theorem id : IsChiralAdjointPair (LinearMap.id : Epos →ₗ[𝕜] Epos) LinearMap.id :=
  fun _ _ ↦ rfl

section Binary

variable {Dpos₁ Dpos₂ : Epos →ₗ[𝕜] Eneg} {Dneg₁ Dneg₂ : Eneg →ₗ[𝕜] Epos}

/-- Formal adjoint chiral pairs are closed under addition. -/
theorem add (h₁ : IsChiralAdjointPair Dpos₁ Dneg₁) (h₂ : IsChiralAdjointPair Dpos₂ Dneg₂) :
    IsChiralAdjointPair (Dpos₁ + Dpos₂) (Dneg₁ + Dneg₂) := fun u v ↦ by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, h₁ u v, h₂ u v]

/-- Formal adjoint chiral pairs are closed under subtraction. -/
theorem sub (h₁ : IsChiralAdjointPair Dpos₁ Dneg₁) (h₂ : IsChiralAdjointPair Dpos₂ Dneg₂) :
    IsChiralAdjointPair (Dpos₁ - Dpos₂) (Dneg₁ - Dneg₂) := fun u v ↦ by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, h₁ u v, h₂ u v]

end Binary

/-- Composing two composable formal adjoint chiral pairs reverses the order of the adjoints. -/
theorem comp {E₃ : Type*} [SeminormedAddCommGroup E₃] [InnerProductSpace 𝕜 E₃]
    {D₁ : Epos →ₗ[𝕜] Eneg} {D₁' : Eneg →ₗ[𝕜] Epos}
    {D₂ : Eneg →ₗ[𝕜] E₃} {D₂' : E₃ →ₗ[𝕜] Eneg}
    (h₁ : IsChiralAdjointPair D₁ D₁') (h₂ : IsChiralAdjointPair D₂ D₂') :
    IsChiralAdjointPair (D₂.comp D₁) (D₁'.comp D₂') := fun u w ↦ by
  simp only [LinearMap.comp_apply]; rw [h₂ (D₁ u) w, h₁ u (D₂' w)]

section Pair

variable {Dpos : Epos →ₗ[𝕜] Eneg} {Dneg : Eneg →ₗ[𝕜] Epos} (hD : IsChiralAdjointPair Dpos Dneg)
include hD

/-- Formal adjointness `⟪Dpos u, v⟫_𝕜 = ⟪u, Dneg v⟫_𝕜`. -/
theorem inner_eq (u : Epos) (v : Eneg) : ⟪Dpos u, v⟫_𝕜 = ⟪u, Dneg v⟫_𝕜 := hD u v

/-- Swapping `(Dpos, Dneg)` preserves formal adjointness via conjugate symmetry. -/
theorem symm : IsChiralAdjointPair Dneg Dpos := fun v u ↦ by
  apply (starRingEnd 𝕜).injective; simpa only [inner_conj_symm] using (hD u v).symm

/-- Conjugate-transposed inner-product relation `⟪v, Dpos u⟫_𝕜 = ⟪Dneg v, u⟫_𝕜`. -/
theorem inner_eq_right (u : Epos) (v : Eneg) : ⟪v, Dpos u⟫_𝕜 = ⟪Dneg v, u⟫_𝕜 := (hD.symm v u).symm

/-- Formal adjoint chiral pairs are closed under negation. -/
theorem neg : IsChiralAdjointPair (-Dpos) (-Dneg) := fun u v ↦ by
  rw [LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right, hD u v]

/-- Scaling `Dpos` by `c : 𝕜` and `Dneg` by `starRingEnd 𝕜 c` preserves `IsChiralAdjointPair`. -/
theorem smul (c : 𝕜) : IsChiralAdjointPair (c • Dpos) (starRingEnd 𝕜 c • Dneg) := fun u v ↦ by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right, hD u v]

/-- Bilinear Dirichlet identity `⟪Δ⁺ u₁, u₂⟫_𝕜 = ⟪Dpos u₁, Dpos u₂⟫_𝕜`. -/
theorem inner_chiralLaplacianPos_left (u₁ u₂ : Epos) :
    ⟪chiralLaplacianPos Dpos Dneg u₁, u₂⟫_𝕜 = ⟪Dpos u₁, Dpos u₂⟫_𝕜 := hD.symm (Dpos u₁) u₂

/-- Bilinear Dirichlet identity `⟪u₁, Δ⁺ u₂⟫_𝕜 = ⟪Dpos u₁, Dpos u₂⟫_𝕜`. -/
theorem inner_chiralLaplacianPos_right (u₁ u₂ : Epos) :
    ⟪u₁, chiralLaplacianPos Dpos Dneg u₂⟫_𝕜 = ⟪Dpos u₁, Dpos u₂⟫_𝕜 := (hD u₁ (Dpos u₂)).symm

/-- Bilinear Dirichlet identity `⟪Δ⁻ v₁, v₂⟫_𝕜 = ⟪Dneg v₁, Dneg v₂⟫_𝕜`. -/
theorem inner_chiralLaplacianNeg_left (v₁ v₂ : Eneg) :
    ⟪chiralLaplacianNeg Dpos Dneg v₁, v₂⟫_𝕜 = ⟪Dneg v₁, Dneg v₂⟫_𝕜 :=
  hD.symm.inner_chiralLaplacianPos_left v₁ v₂

/-- Bilinear Dirichlet identity `⟪v₁, Δ⁻ v₂⟫_𝕜 = ⟪Dneg v₁, Dneg v₂⟫_𝕜`. -/
theorem inner_chiralLaplacianNeg_right (v₁ v₂ : Eneg) :
    ⟪v₁, chiralLaplacianNeg Dpos Dneg v₂⟫_𝕜 = ⟪Dneg v₁, Dneg v₂⟫_𝕜 :=
  hD.symm.inner_chiralLaplacianPos_right v₁ v₂

/-- Quadratic identity `⟪Δ⁺ u, u⟫_𝕜 = (‖Dpos u‖ : 𝕜) ^ 2`. -/
theorem inner_chiralLaplacianPos_self (u : Epos) :
    ⟪chiralLaplacianPos Dpos Dneg u, u⟫_𝕜 = (‖Dpos u‖ : 𝕜) ^ 2 := by
  rw [hD.inner_chiralLaplacianPos_left, inner_self_eq_norm_sq_to_K]

/-- Quadratic identity `⟪u, Δ⁺ u⟫_𝕜 = (‖Dpos u‖ : 𝕜) ^ 2`. -/
theorem inner_self_chiralLaplacianPos (u : Epos) :
    ⟪u, chiralLaplacianPos Dpos Dneg u⟫_𝕜 = (‖Dpos u‖ : 𝕜) ^ 2 := by
  rw [hD.inner_chiralLaplacianPos_right, inner_self_eq_norm_sq_to_K]

/-- Quadratic identity `⟪Δ⁻ v, v⟫_𝕜 = (‖Dneg v‖ : 𝕜) ^ 2`. -/
theorem inner_chiralLaplacianNeg_self (v : Eneg) :
    ⟪chiralLaplacianNeg Dpos Dneg v, v⟫_𝕜 = (‖Dneg v‖ : 𝕜) ^ 2 :=
  hD.symm.inner_chiralLaplacianPos_self v

/-- Quadratic identity `⟪v, Δ⁻ v⟫_𝕜 = (‖Dneg v‖ : 𝕜) ^ 2`. -/
theorem inner_self_chiralLaplacianNeg (v : Eneg) :
    ⟪v, chiralLaplacianNeg Dpos Dneg v⟫_𝕜 = (‖Dneg v‖ : 𝕜) ^ 2 :=
  hD.symm.inner_self_chiralLaplacianPos v

/-- The real part of `⟪Δ⁺ u, u⟫_𝕜` equals `‖Dpos u‖ ^ 2`. -/
theorem re_inner_chiralLaplacianPos_self (u : Epos) :
    RCLike.re ⟪chiralLaplacianPos Dpos Dneg u, u⟫_𝕜 = ‖Dpos u‖ ^ 2 := by
  rw [hD.inner_chiralLaplacianPos_left, inner_self_eq_norm_sq]

/-- Nonnegativity `0 ≤ RCLike.re ⟪Δ⁺ u, u⟫_𝕜` of the positive chiral Laplacian quadratic form. -/
theorem re_inner_chiralLaplacianPos_self_nonneg (u : Epos) :
    0 ≤ RCLike.re ⟪chiralLaplacianPos Dpos Dneg u, u⟫_𝕜 := by
  rw [hD.re_inner_chiralLaplacianPos_self]; exact sq_nonneg ‖Dpos u‖

/-- Nonnegativity `0 ≤ RCLike.re ⟪Δ⁻ v, v⟫_𝕜` of the negative chiral Laplacian quadratic form. -/
theorem re_inner_chiralLaplacianNeg_self_nonneg (v : Eneg) :
    0 ≤ RCLike.re ⟪chiralLaplacianNeg Dpos Dneg v, v⟫_𝕜 :=
  hD.symm.re_inner_chiralLaplacianPos_self_nonneg v

/-- The positive chiral Laplacian `Δ⁺` of a formal adjoint chiral pair is formally self-adjoint. -/
theorem isSymmetric_chiralLaplacianPos : (chiralLaplacianPos Dpos Dneg).IsSymmetric :=
  fun u₁ u₂ ↦ by rw [hD.inner_chiralLaplacianPos_left, hD.inner_chiralLaplacianPos_right]

/-- The negative chiral Laplacian `Δ⁻` of a formal adjoint chiral pair is formally self-adjoint. -/
theorem isSymmetric_chiralLaplacianNeg : (chiralLaplacianNeg Dpos Dneg).IsSymmetric :=
  hD.symm.isSymmetric_chiralLaplacianPos

/-- Formal self-adjointness `⟪Δ⁺ u₁, u₂⟫_𝕜 = ⟪u₁, Δ⁺ u₂⟫_𝕜`. -/
theorem inner_chiralLaplacianPos_eq (u₁ u₂ : Epos) :
    ⟪chiralLaplacianPos Dpos Dneg u₁, u₂⟫_𝕜 = ⟪u₁, chiralLaplacianPos Dpos Dneg u₂⟫_𝕜 :=
  hD.isSymmetric_chiralLaplacianPos u₁ u₂

/-- Formal self-adjointness `⟪Δ⁻ v₁, v₂⟫_𝕜 = ⟪v₁, Δ⁻ v₂⟫_𝕜`. -/
theorem inner_chiralLaplacianNeg_eq (v₁ v₂ : Eneg) :
    ⟪chiralLaplacianNeg Dpos Dneg v₁, v₂⟫_𝕜 = ⟪v₁, chiralLaplacianNeg Dpos Dneg v₂⟫_𝕜 :=
  hD.isSymmetric_chiralLaplacianNeg v₁ v₂

end Pair

end IsChiralAdjointPair

end SeminormedAdjoint

section NormedAdjoint

variable {𝕜 Epos Eneg : Type*} [RCLike 𝕜]
  [NormedAddCommGroup Epos] [InnerProductSpace 𝕜 Epos]
  [NormedAddCommGroup Eneg] [InnerProductSpace 𝕜 Eneg]
  {Dpos : Epos →ₗ[𝕜] Eneg} {Dneg : Eneg →ₗ[𝕜] Epos} (hD : IsChiralAdjointPair Dpos Dneg)
include hD

namespace IsChiralAdjointPair

/-- The image of `Dneg` is orthogonal to `LinearMap.ker Dpos`. -/
theorem range_neg_le_orthogonal_ker_pos : LinearMap.range Dneg ≤ (LinearMap.ker Dpos)ᗮ := by
  rintro _ ⟨v, rfl⟩; rw [Submodule.mem_orthogonal]; intro u hu
  rw [← hD u v, LinearMap.mem_ker.mp hu, inner_zero_left]

/-- The image of `Dpos` is orthogonal to `LinearMap.ker Dneg`. -/
theorem range_pos_le_orthogonal_ker_neg : LinearMap.range Dpos ≤ (LinearMap.ker Dneg)ᗮ :=
  hD.symm.range_neg_le_orthogonal_ker_pos

/-- Positive zero-mode kernel identity `ker (chiralLaplacianPos Dpos Dneg) = ker Dpos`. -/
theorem ker_chiralLaplacianPos_eq_ker :
    LinearMap.ker (chiralLaplacianPos Dpos Dneg) = LinearMap.ker Dpos := by
  ext u; simp only [LinearMap.mem_ker]; refine ⟨fun hu ↦ ?_, fun hu ↦ by simp [hu]⟩
  have hnorm : ‖Dpos u‖ ^ 2 = 0 := by
    rw [← hD.re_inner_chiralLaplacianPos_self, hu, inner_zero_left, map_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

/-- Negative zero-mode kernel identity `ker (chiralLaplacianNeg Dpos Dneg) = ker Dneg`. -/
theorem ker_chiralLaplacianNeg_eq_ker :
    LinearMap.ker (chiralLaplacianNeg Dpos Dneg) = LinearMap.ker Dneg :=
  hD.symm.ker_chiralLaplacianPos_eq_ker

/-- The `0`-eigenspace of `chiralLaplacianPos Dpos Dneg` equals `LinearMap.ker Dpos`. -/
theorem eigenspace_chiralLaplacianPos_zero :
    Module.End.eigenspace (chiralLaplacianPos Dpos Dneg) 0 = LinearMap.ker Dpos := by
  rw [Module.End.eigenspace_zero, hD.ker_chiralLaplacianPos_eq_ker]

/-- The `0`-eigenspace of `chiralLaplacianNeg Dpos Dneg` equals `LinearMap.ker Dneg`. -/
theorem eigenspace_chiralLaplacianNeg_zero :
    Module.End.eigenspace (chiralLaplacianNeg Dpos Dneg) 0 = LinearMap.ker Dneg :=
  hD.symm.eigenspace_chiralLaplacianPos_zero

/-- Rayleigh quotient `μ = ((‖Dpos u‖ ^ 2 / ‖u‖ ^ 2 : ℝ) : 𝕜)` for a nonzero `μ`-eigenvector `u`. -/
theorem eigenvalue_eq_ofReal_div_of_mem_eigenspace_pos {μ : 𝕜} {u : Epos} (hu : u ≠ 0)
    (hu_mem : u ∈ Module.End.eigenspace (chiralLaplacianPos Dpos Dneg) μ) :
    μ = ((‖Dpos u‖ ^ 2 / ‖u‖ ^ 2 : ℝ) : 𝕜) := by
  have hu_ne_K : (‖u‖ : 𝕜) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu))
  have hmul : μ * (‖u‖ : 𝕜) ^ 2 = (‖Dpos u‖ : 𝕜) ^ 2 := by
    calc μ * (‖u‖ : 𝕜) ^ 2
        = μ * ⟪u, u⟫_𝕜 := by rw [inner_self_eq_norm_sq_to_K]
      _ = ⟪u, μ • u⟫_𝕜 := (inner_smul_right u u μ).symm
      _ = ⟪u, chiralLaplacianPos Dpos Dneg u⟫_𝕜 := by
            rw [← Module.End.mem_eigenspace_iff.mp hu_mem]
      _ = (‖Dpos u‖ : 𝕜) ^ 2 := hD.inner_self_chiralLaplacianPos u
  push_cast; exact eq_div_of_mul_eq hu_ne_K hmul

/-- Every eigenvalue `μ` of `chiralLaplacianPos` with a nonzero eigenvector is real. -/
theorem im_eq_zero_of_mem_eigenspace_chiralLaplacianPos {μ : 𝕜} {u : Epos} (hu : u ≠ 0)
    (hu_mem : u ∈ Module.End.eigenspace (chiralLaplacianPos Dpos Dneg) μ) : RCLike.im μ = 0 := by
  rw [hD.eigenvalue_eq_ofReal_div_of_mem_eigenspace_pos hu hu_mem, RCLike.ofReal_im]

/-- Every eigenvalue `μ` of `chiralLaplacianPos` with a nonzero eigenvector has `0 ≤ re μ`. -/
theorem re_nonneg_of_mem_eigenspace_chiralLaplacianPos {μ : 𝕜} {u : Epos} (hu : u ≠ 0)
    (hu_mem : u ∈ Module.End.eigenspace (chiralLaplacianPos Dpos Dneg) μ) : 0 ≤ RCLike.re μ := by
  rw [hD.eigenvalue_eq_ofReal_div_of_mem_eigenspace_pos hu hu_mem, RCLike.ofReal_re]; positivity

/-- Existential spectral reality and nonnegativity for `chiralLaplacianPos`. -/
theorem im_eq_zero_and_re_nonneg_of_exists_mem_eigenspace_pos {μ : 𝕜}
    (hex : ∃ u ≠ 0, u ∈ Module.End.eigenspace (chiralLaplacianPos Dpos Dneg) μ) :
    RCLike.im μ = 0 ∧ 0 ≤ RCLike.re μ := by
  obtain ⟨u, hu, hu_mem⟩ := hex
  exact ⟨hD.im_eq_zero_of_mem_eigenspace_chiralLaplacianPos hu hu_mem,
    hD.re_nonneg_of_mem_eigenspace_chiralLaplacianPos hu hu_mem⟩

/-- For a nonzero `μ`-eigenvector `u` of `chiralLaplacianPos`, `μ = 0 ↔ Dpos u = 0`. -/
theorem eq_zero_iff_map_eq_zero_of_mem_eigenspace_pos {μ : 𝕜} {u : Epos} (hu : u ≠ 0)
    (hu_mem : u ∈ Module.End.eigenspace (chiralLaplacianPos Dpos Dneg) μ) :
    μ = 0 ↔ Dpos u = 0 := by
  have hu_sq_ne : (‖u‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [hD.eigenvalue_eq_ofReal_div_of_mem_eigenspace_pos hu hu_mem, RCLike.ofReal_eq_zero,
    div_eq_zero_iff]
  exact ⟨fun h ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (h.resolve_right hu_sq_ne)),
    fun h ↦ Or.inl (by simp [h])⟩

/-- Every eigenvalue `μ` of `chiralLaplacianNeg` with a nonzero eigenvector is real. -/
theorem im_eq_zero_of_mem_eigenspace_chiralLaplacianNeg {μ : 𝕜} {v : Eneg} (hv : v ≠ 0)
    (hv_mem : v ∈ Module.End.eigenspace (chiralLaplacianNeg Dpos Dneg) μ) : RCLike.im μ = 0 :=
  hD.symm.im_eq_zero_of_mem_eigenspace_chiralLaplacianPos hv hv_mem

/-- Every eigenvalue `μ` of `chiralLaplacianNeg` with a nonzero eigenvector has `0 ≤ re μ`. -/
theorem re_nonneg_of_mem_eigenspace_chiralLaplacianNeg {μ : 𝕜} {v : Eneg} (hv : v ≠ 0)
    (hv_mem : v ∈ Module.End.eigenspace (chiralLaplacianNeg Dpos Dneg) μ) : 0 ≤ RCLike.re μ :=
  hD.symm.re_nonneg_of_mem_eigenspace_chiralLaplacianPos hv hv_mem

/-- For a nonzero `μ`-eigenvector `v` of `chiralLaplacianNeg`, `μ = 0 ↔ Dneg v = 0`. -/
theorem eq_zero_iff_map_eq_zero_of_mem_eigenspace_neg {μ : 𝕜} {v : Eneg} (hv : v ≠ 0)
    (hv_mem : v ∈ Module.End.eigenspace (chiralLaplacianNeg Dpos Dneg) μ) : μ = 0 ↔ Dneg v = 0 :=
  hD.symm.eq_zero_iff_map_eq_zero_of_mem_eigenspace_pos hv hv_mem

end IsChiralAdjointPair

end NormedAdjoint

/-! ### McKean–Singer nonzero eigenspace isomorphism and equivariant trace cancellation -/

section EigenspaceRestriction

variable {R Epos Eneg : Type*} [CommRing R]
  [AddCommGroup Epos] [Module R Epos] [AddCommGroup Eneg] [Module R Eneg]

/-- `Dpos` maps `eigenspace Δ⁺ μ` into `eigenspace Δ⁻ μ`. -/
theorem mapsTo_eigenspace_chiralLaplacianPos (Dpos : Epos →ₗ[R] Eneg) (Dneg : Eneg →ₗ[R] Epos)
    (μ : R) : ∀ u ∈ Module.End.eigenspace (chiralLaplacianPos Dpos Dneg) μ,
      Dpos u ∈ Module.End.eigenspace (chiralLaplacianNeg Dpos Dneg) μ := fun u hu ↦ by
  rw [Module.End.mem_eigenspace_iff] at hu ⊢
  change Dpos (chiralLaplacianPos Dpos Dneg u) = μ • Dpos u; rw [hu, map_smul]

/-- `Dneg` maps `eigenspace Δ⁻ μ` into `eigenspace Δ⁺ μ`. -/
theorem mapsTo_eigenspace_chiralLaplacianNeg (Dpos : Epos →ₗ[R] Eneg) (Dneg : Eneg →ₗ[R] Epos)
    (μ : R) : ∀ v ∈ Module.End.eigenspace (chiralLaplacianNeg Dpos Dneg) μ,
      Dneg v ∈ Module.End.eigenspace (chiralLaplacianPos Dpos Dneg) μ :=
  mapsTo_eigenspace_chiralLaplacianPos Dneg Dpos μ

section IntertwinerRestriction

variable {Dpos : Epos →ₗ[R] Eneg} {Dneg : Eneg →ₗ[R] Epos}
  {Tpos : Epos →ₗ[R] Epos} {Tneg : Eneg →ₗ[R] Eneg}
  (hT : IsChiralIntertwiner Dpos Dneg Tpos Tneg)
include hT

/-- `Tpos` preserves every `μ`-eigenspace of `chiralLaplacianPos`. -/
theorem IsChiralIntertwiner.mapsTo_eigenspace_pos (μ : R) :
    ∀ u ∈ Module.End.eigenspace (chiralLaplacianPos Dpos Dneg) μ,
      Tpos u ∈ Module.End.eigenspace (chiralLaplacianPos Dpos Dneg) μ := fun u hu ↦ by
  rw [Module.End.mem_eigenspace_iff] at hu ⊢
  calc chiralLaplacianPos Dpos Dneg (Tpos u)
      = Tpos (chiralLaplacianPos Dpos Dneg u) :=
          (LinearMap.congr_fun hT.commute_chiralLaplacianPos u).symm
    _ = μ • Tpos u := by rw [hu, map_smul]

/-- `Tneg` preserves every `μ`-eigenspace of `chiralLaplacianNeg`. -/
theorem IsChiralIntertwiner.mapsTo_eigenspace_neg (μ : R) :
    ∀ v ∈ Module.End.eigenspace (chiralLaplacianNeg Dpos Dneg) μ,
      Tneg v ∈ Module.End.eigenspace (chiralLaplacianNeg Dpos Dneg) μ :=
  hT.symm.mapsTo_eigenspace_pos μ

/-- Restriction of `Tpos` to `eigenspace (chiralLaplacianPos Dpos Dneg) μ`. -/
def chiralIntertwinerPosEigenspace (μ : R) :
    Module.End.eigenspace (chiralLaplacianPos Dpos Dneg) μ →ₗ[R]
      Module.End.eigenspace (chiralLaplacianPos Dpos Dneg) μ :=
  Tpos.restrict (hT.mapsTo_eigenspace_pos μ)

theorem chiralIntertwinerPosEigenspace_def (μ : R) :
    chiralIntertwinerPosEigenspace hT μ = Tpos.restrict (hT.mapsTo_eigenspace_pos μ) := rfl

@[simp, grind =] theorem coe_chiralIntertwinerPosEigenspace_apply (μ : R)
    (u : Module.End.eigenspace (chiralLaplacianPos Dpos Dneg) μ) :
    (chiralIntertwinerPosEigenspace hT μ u : Epos) = Tpos u := rfl

/-- Restriction of `Tneg` to `eigenspace (chiralLaplacianNeg Dpos Dneg) μ`. -/
def chiralIntertwinerNegEigenspace (μ : R) :
    Module.End.eigenspace (chiralLaplacianNeg Dpos Dneg) μ →ₗ[R]
      Module.End.eigenspace (chiralLaplacianNeg Dpos Dneg) μ :=
  Tneg.restrict (hT.mapsTo_eigenspace_neg μ)

theorem chiralIntertwinerNegEigenspace_def (μ : R) :
    chiralIntertwinerNegEigenspace hT μ = Tneg.restrict (hT.mapsTo_eigenspace_neg μ) := rfl

@[simp, grind =] theorem coe_chiralIntertwinerNegEigenspace_apply (μ : R)
    (v : Module.End.eigenspace (chiralLaplacianNeg Dpos Dneg) μ) :
    (chiralIntertwinerNegEigenspace hT μ v : Eneg) = Tneg v := rfl

/-- Restriction of `Tpos` to `LinearMap.ker Dpos`. -/
def chiralIntertwinerPosKer : LinearMap.ker Dpos →ₗ[R] LinearMap.ker Dpos :=
  Tpos.restrict hT.mapsTo_ker_pos

theorem chiralIntertwinerPosKer_def :
    chiralIntertwinerPosKer hT = Tpos.restrict hT.mapsTo_ker_pos := rfl

@[simp, grind =] theorem coe_chiralIntertwinerPosKer_apply (u : LinearMap.ker Dpos) :
    (chiralIntertwinerPosKer hT u : Epos) = Tpos u := rfl

/-- Restriction of `Tneg` to `LinearMap.ker Dneg`. -/
def chiralIntertwinerNegKer : LinearMap.ker Dneg →ₗ[R] LinearMap.ker Dneg :=
  Tneg.restrict hT.mapsTo_ker_neg

theorem chiralIntertwinerNegKer_def :
    chiralIntertwinerNegKer hT = Tneg.restrict hT.mapsTo_ker_neg := rfl

@[simp, grind =] theorem coe_chiralIntertwinerNegKer_apply (v : LinearMap.ker Dneg) :
    (chiralIntertwinerNegKer hT v : Eneg) = Tneg v := rfl

/-- The **mode supertrace** `s_μ(T⁺, T⁻) := tr(T⁺|_{E⁺_μ}) - tr(T⁻|_{E⁻_μ})` at `μ : R`. -/
noncomputable def chiralModeSupertrace (μ : R) : R :=
  LinearMap.trace R (Module.End.eigenspace (chiralLaplacianPos Dpos Dneg) μ)
      (chiralIntertwinerPosEigenspace hT μ) -
    LinearMap.trace R (Module.End.eigenspace (chiralLaplacianNeg Dpos Dneg) μ)
      (chiralIntertwinerNegEigenspace hT μ)

theorem chiralModeSupertrace_def (μ : R) :
    chiralModeSupertrace hT μ =
      LinearMap.trace R (Module.End.eigenspace (chiralLaplacianPos Dpos Dneg) μ)
          (chiralIntertwinerPosEigenspace hT μ) -
        LinearMap.trace R (Module.End.eigenspace (chiralLaplacianNeg Dpos Dneg) μ)
          (chiralIntertwinerNegEigenspace hT μ) := rfl

/-- The **zero-mode supertrace** `tr(T⁺|_{ker Dpos}) - tr(T⁻|_{ker Dneg})`. -/
noncomputable def chiralZeroModeSupertrace : R :=
  LinearMap.trace R (LinearMap.ker Dpos) (chiralIntertwinerPosKer hT) -
    LinearMap.trace R (LinearMap.ker Dneg) (chiralIntertwinerNegKer hT)

theorem chiralZeroModeSupertrace_def :
    chiralZeroModeSupertrace hT =
      LinearMap.trace R (LinearMap.ker Dpos) (chiralIntertwinerPosKer hT) -
        LinearMap.trace R (LinearMap.ker Dneg) (chiralIntertwinerNegKer hT) := rfl

end IntertwinerRestriction

@[simp] theorem chiralIntertwinerPosEigenspace_id (Dpos : Epos →ₗ[R] Eneg) (Dneg : Eneg →ₗ[R] Epos)
    (μ : R) : chiralIntertwinerPosEigenspace (IsChiralIntertwiner.id Dpos Dneg) μ = LinearMap.id :=
  by ext; rfl

@[simp] theorem chiralIntertwinerNegEigenspace_id (Dpos : Epos →ₗ[R] Eneg) (Dneg : Eneg →ₗ[R] Epos)
    (μ : R) : chiralIntertwinerNegEigenspace (IsChiralIntertwiner.id Dpos Dneg) μ = LinearMap.id :=
  by ext; rfl

@[simp] theorem chiralIntertwinerPosKer_id (Dpos : Epos →ₗ[R] Eneg) (Dneg : Eneg →ₗ[R] Epos) :
    chiralIntertwinerPosKer (IsChiralIntertwiner.id Dpos Dneg) = LinearMap.id := by ext; rfl

@[simp] theorem chiralIntertwinerNegKer_id (Dpos : Epos →ₗ[R] Eneg) (Dneg : Eneg →ₗ[R] Epos) :
    chiralIntertwinerNegKer (IsChiralIntertwiner.id Dpos Dneg) = LinearMap.id := by ext; rfl

end EigenspaceRestriction

section McKeanSingerField

variable {𝕜 Epos Eneg : Type*} [Field 𝕜]
  [AddCommGroup Epos] [Module 𝕜 Epos] [AddCommGroup Eneg] [Module 𝕜 Eneg]

/-- **McKean–Singer nonzero eigenspace equivalence**: over a field `𝕜`, for `μ ≠ 0`, `Dpos` and
`μ⁻¹ • Dneg` restrict to mutually inverse `𝕜`-linear isomorphisms between the `μ`-eigenspaces of
`chiralLaplacianPos Dpos Dneg` and `chiralLaplacianNeg Dpos Dneg`. -/
def mcKeanSingerEigenspaceEquiv (Dpos : Epos →ₗ[𝕜] Eneg) (Dneg : Eneg →ₗ[𝕜] Epos)
    {μ : 𝕜} (hμ : μ ≠ 0) :
    Module.End.eigenspace (chiralLaplacianPos Dpos Dneg) μ ≃ₗ[𝕜]
      Module.End.eigenspace (chiralLaplacianNeg Dpos Dneg) μ where
  toFun u := ⟨Dpos u.1, mapsTo_eigenspace_chiralLaplacianPos Dpos Dneg μ u.1 u.2⟩
  invFun v := ⟨μ⁻¹ • Dneg v.1, Submodule.smul_mem _ μ⁻¹
    (mapsTo_eigenspace_chiralLaplacianNeg Dpos Dneg μ v.1 v.2)⟩
  map_add' u₁ u₂ := Subtype.ext (map_add Dpos u₁.1 u₂.1)
  map_smul' c u := Subtype.ext (map_smul Dpos c u.1)
  left_inv u := Subtype.ext <| by
    change μ⁻¹ • chiralLaplacianPos Dpos Dneg u.1 = u.1
    rw [Module.End.mem_eigenspace_iff.mp u.2, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  right_inv v := Subtype.ext <| by
    change Dpos (μ⁻¹ • Dneg v.1) = v.1; rw [map_smul]
    change μ⁻¹ • chiralLaplacianNeg Dpos Dneg v.1 = v.1
    rw [Module.End.mem_eigenspace_iff.mp v.2, smul_smul, inv_mul_cancel₀ hμ, one_smul]

@[simp, grind =] theorem coe_mcKeanSingerEigenspaceEquiv_apply (Dpos : Epos →ₗ[𝕜] Eneg)
    (Dneg : Eneg →ₗ[𝕜] Epos) {μ : 𝕜} (hμ : μ ≠ 0)
    (u : Module.End.eigenspace (chiralLaplacianPos Dpos Dneg) μ) :
    (mcKeanSingerEigenspaceEquiv Dpos Dneg hμ u : Eneg) = Dpos u := rfl

@[simp, grind =] theorem coe_mcKeanSingerEigenspaceEquiv_symm_apply (Dpos : Epos →ₗ[𝕜] Eneg)
    (Dneg : Eneg →ₗ[𝕜] Epos) {μ : 𝕜} (hμ : μ ≠ 0)
    (v : Module.End.eigenspace (chiralLaplacianNeg Dpos Dneg) μ) :
    ((mcKeanSingerEigenspaceEquiv Dpos Dneg hμ).symm v : Epos) = μ⁻¹ • Dneg v := rfl

/-- For `μ ≠ 0`, `eigenspace (chiralLaplacianPos Dpos Dneg) μ` is finite-dimensional iff
`eigenspace (chiralLaplacianNeg Dpos Dneg) μ` is. -/
theorem finiteDimensional_eigenspace_chiralLaplacianPos_iff
    (Dpos : Epos →ₗ[𝕜] Eneg) (Dneg : Eneg →ₗ[𝕜] Epos) {μ : 𝕜} (hμ : μ ≠ 0) :
    FiniteDimensional 𝕜 (Module.End.eigenspace (chiralLaplacianPos Dpos Dneg) μ) ↔
      FiniteDimensional 𝕜 (Module.End.eigenspace (chiralLaplacianNeg Dpos Dneg) μ) :=
  ⟨fun h ↦ by have := h; exact (mcKeanSingerEigenspaceEquiv Dpos Dneg hμ).finiteDimensional,
    fun h ↦ by have := h; exact (mcKeanSingerEigenspaceEquiv Dpos Dneg hμ).symm.finiteDimensional⟩

/-- **McKean–Singer eigenspace multiplicity equality** for `μ ≠ 0`. -/
theorem finrank_eigenspace_chiralLaplacianPos_eq
    (Dpos : Epos →ₗ[𝕜] Eneg) (Dneg : Eneg →ₗ[𝕜] Epos) {μ : 𝕜} (hμ : μ ≠ 0) :
    Module.finrank 𝕜 (Module.End.eigenspace (chiralLaplacianPos Dpos Dneg) μ) =
      Module.finrank 𝕜 (Module.End.eigenspace (chiralLaplacianNeg Dpos Dneg) μ) :=
  (mcKeanSingerEigenspaceEquiv Dpos Dneg hμ).finrank_eq

section IntertwinerField

variable {Dpos : Epos →ₗ[𝕜] Eneg} {Dneg : Eneg →ₗ[𝕜] Epos}
  {Tpos : Epos →ₗ[𝕜] Epos} {Tneg : Eneg →ₗ[𝕜] Eneg}
  (hT : IsChiralIntertwiner Dpos Dneg Tpos Tneg)
include hT

/-- `mcKeanSingerEigenspaceEquiv` intertwines `chiralIntertwinerPosEigenspace` with
`chiralIntertwinerNegEigenspace` for `μ ≠ 0`. -/
theorem mcKeanSingerEigenspaceEquiv_chiralIntertwinerPosEigenspace {μ : 𝕜} (hμ : μ ≠ 0)
    (u : Module.End.eigenspace (chiralLaplacianPos Dpos Dneg) μ) :
    mcKeanSingerEigenspaceEquiv Dpos Dneg hμ (chiralIntertwinerPosEigenspace hT μ u) =
      chiralIntertwinerNegEigenspace hT μ (mcKeanSingerEigenspaceEquiv Dpos Dneg hμ u) :=
  Subtype.ext (hT.apply_pos u.1)

/-- Conjugating `chiralIntertwinerPosEigenspace hT μ` by `mcKeanSingerEigenspaceEquiv` gives
`chiralIntertwinerNegEigenspace hT μ`. -/
theorem conj_mcKeanSingerEigenspaceEquiv_chiralIntertwinerPosEigenspace {μ : 𝕜} (hμ : μ ≠ 0) :
    (mcKeanSingerEigenspaceEquiv Dpos Dneg hμ).conj (chiralIntertwinerPosEigenspace hT μ) =
      chiralIntertwinerNegEigenspace hT μ := LinearMap.ext fun v ↦ by
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [mcKeanSingerEigenspaceEquiv_chiralIntertwinerPosEigenspace hT hμ,
    LinearEquiv.apply_symm_apply]

/-- **Equivariant McKean–Singer nonzero-mode trace cancellation** for `μ ≠ 0`. -/
theorem trace_chiralIntertwinerPosEigenspace_eq {μ : 𝕜} (hμ : μ ≠ 0) :
    LinearMap.trace 𝕜 (Module.End.eigenspace (chiralLaplacianPos Dpos Dneg) μ)
        (chiralIntertwinerPosEigenspace hT μ) =
      LinearMap.trace 𝕜 (Module.End.eigenspace (chiralLaplacianNeg Dpos Dneg) μ)
        (chiralIntertwinerNegEigenspace hT μ) := by
  rw [← conj_mcKeanSingerEigenspaceEquiv_chiralIntertwinerPosEigenspace hT hμ,
    LinearMap.trace_conj']

/-- Every nonzero mode (`μ ≠ 0`) has vanishing equivariant supertrace `chiralModeSupertrace`. -/
theorem chiralModeSupertrace_eq_zero_of_ne_zero {μ : 𝕜} (hμ : μ ≠ 0) :
    chiralModeSupertrace hT μ = 0 := by
  rw [chiralModeSupertrace_def, trace_chiralIntertwinerPosEigenspace_eq hT hμ, sub_self]

end IntertwinerField

/-- On finite-dimensional chiral kernels, the identity zero-mode supertrace equals the integer
chiral index `(finrank 𝕜 (ker Dpos) : ℤ) - finrank 𝕜 (ker Dneg)` cast into `𝕜`. -/
theorem chiralZeroModeSupertrace_id (Dpos : Epos →ₗ[𝕜] Eneg) (Dneg : Eneg →ₗ[𝕜] Epos)
    [FiniteDimensional 𝕜 (LinearMap.ker Dpos)] [FiniteDimensional 𝕜 (LinearMap.ker Dneg)] :
    chiralZeroModeSupertrace (IsChiralIntertwiner.id Dpos Dneg) =
      (((Module.finrank 𝕜 (LinearMap.ker Dpos) : ℤ) -
        (Module.finrank 𝕜 (LinearMap.ker Dneg) : ℤ) : ℤ) : 𝕜) := by
  rw [chiralZeroModeSupertrace_def, chiralIntertwinerPosKer_id, chiralIntertwinerNegKer_id,
    LinearMap.trace_id, LinearMap.trace_id]
  push_cast; rfl

end McKeanSingerField

/-! ### Equivariant spectral heat supertrace invariance -/

section HeatSupertrace

variable {𝕜 Epos Eneg ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup Epos] [InnerProductSpace 𝕜 Epos]
  [NormedAddCommGroup Eneg] [InnerProductSpace 𝕜 Eneg]
  {Dpos : Epos →ₗ[𝕜] Eneg} {Dneg : Eneg →ₗ[𝕜] Epos}

section EquivariantHeat

variable {Tpos : Epos →ₗ[𝕜] Epos} {Tneg : Eneg →ₗ[𝕜] Eneg}

/-- For a formal adjoint chiral pair, `chiralModeSupertrace hT 0 = chiralZeroModeSupertrace hT`. -/
theorem IsChiralAdjointPair.chiralModeSupertrace_zero_eq
    (hD : IsChiralAdjointPair Dpos Dneg) (hT : IsChiralIntertwiner Dpos Dneg Tpos Tneg) :
    chiralModeSupertrace hT 0 = chiralZeroModeSupertrace hT := by
  have hPos : (LinearEquiv.ofEq _ _ hD.eigenspace_chiralLaplacianPos_zero).conj
      (chiralIntertwinerPosEigenspace hT 0) = chiralIntertwinerPosKer hT := by ext u; rfl
  have hNeg : (LinearEquiv.ofEq _ _ hD.eigenspace_chiralLaplacianNeg_zero).conj
      (chiralIntertwinerNegEigenspace hT 0) = chiralIntertwinerNegKer hT := by ext v; rfl
  rw [chiralModeSupertrace_def, chiralZeroModeSupertrace_def, ← hPos, ← hNeg,
    LinearMap.trace_conj', LinearMap.trace_conj']

/-- Every heat-weighted mode supertrace term with `r ≠ 0` vanishes identically. -/
theorem exp_mul_chiralModeSupertrace_eq_zero_of_ne_zero
    (hT : IsChiralIntertwiner Dpos Dneg Tpos Tneg) {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    algebraMap ℝ 𝕜 (Real.exp (-t * r)) * chiralModeSupertrace hT (algebraMap ℝ 𝕜 r) = 0 := by
  have hrK : algebraMap ℝ 𝕜 r ≠ 0 := by
    simpa only [map_zero] using (RingHom.injective (algebraMap ℝ 𝕜)).ne hr
  rw [chiralModeSupertrace_eq_zero_of_ne_zero hT hrK, mul_zero]

/-- **Unconditional summability of the spectral heat supertrace** when `lam i ≠ 0` for `i ≠ i₀`. -/
theorem summable_exp_mul_chiralModeSupertrace
    (hT : IsChiralIntertwiner Dpos Dneg Tpos Tneg) {lam : ι → ℝ} {i₀ : ι}
    (hne : ∀ i ≠ i₀, lam i ≠ 0) (t : ℝ) :
    Summable (fun i : ι ↦
      algebraMap ℝ 𝕜 (Real.exp (-t * lam i)) * chiralModeSupertrace hT (algebraMap ℝ 𝕜 (lam i))) :=
  summable_of_ne_finset_zero (s := {i₀}) fun i hi ↦
    exp_mul_chiralModeSupertrace_eq_zero_of_ne_zero hT (hne i (Finset.notMem_singleton.mp hi)) t

/-- Evaluation of the heat supertrace at `μ = 0` prior to identifying Laplacians with kernels. -/
theorem tsum_exp_mul_chiralModeSupertrace_eq_zero_mode
    (hT : IsChiralIntertwiner Dpos Dneg Tpos Tneg) {lam : ι → ℝ} {i₀ : ι}
    (h0 : lam i₀ = 0) (hne : ∀ i ≠ i₀, lam i ≠ 0) (t : ℝ) :
    (∑' i : ι, algebraMap ℝ 𝕜 (Real.exp (-t * lam i)) *
        chiralModeSupertrace hT (algebraMap ℝ 𝕜 (lam i))) = chiralModeSupertrace hT 0 := by
  rw [tsum_eq_single i₀ fun i hi ↦ exp_mul_chiralModeSupertrace_eq_zero_of_ne_zero hT (hne i hi) t,
    h0, mul_zero, Real.exp_zero, map_one, map_zero, one_mul]

/-- **McKean–Singer equivariant heat supertrace formula**: for all `t : ℝ`, the spectral heat
supertrace collapses identically to `chiralZeroModeSupertrace hT`. -/
theorem tsum_exp_mul_chiralModeSupertrace_eq
    (hD : IsChiralAdjointPair Dpos Dneg) (hT : IsChiralIntertwiner Dpos Dneg Tpos Tneg)
    {lam : ι → ℝ} {i₀ : ι} (h0 : lam i₀ = 0) (hne : ∀ i ≠ i₀, lam i ≠ 0) (t : ℝ) :
    (∑' i : ι, algebraMap ℝ 𝕜 (Real.exp (-t * lam i)) *
        chiralModeSupertrace hT (algebraMap ℝ 𝕜 (lam i))) = chiralZeroModeSupertrace hT := by
  rw [tsum_exp_mul_chiralModeSupertrace_eq_zero_mode hT h0 hne t,
    hD.chiralModeSupertrace_zero_eq hT]

/-- **Time-derivative vanishing (`HasDerivAt`) of the spectral heat supertrace**. -/
theorem hasDerivAt_tsum_exp_mul_chiralModeSupertrace
    (hT : IsChiralIntertwiner Dpos Dneg Tpos Tneg)
    {lam : ι → ℝ} {i₀ : ι} (h0 : lam i₀ = 0) (hne : ∀ i ≠ i₀, lam i ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑' i : ι, algebraMap ℝ 𝕜 (Real.exp (-s * lam i)) *
      chiralModeSupertrace hT (algebraMap ℝ 𝕜 (lam i))) 0 t := by
  rw [show (fun s : ℝ ↦ ∑' i : ι, algebraMap ℝ 𝕜 (Real.exp (-s * lam i)) *
      chiralModeSupertrace hT (algebraMap ℝ 𝕜 (lam i))) = fun _ ↦ chiralModeSupertrace hT 0 from
    funext (tsum_exp_mul_chiralModeSupertrace_eq_zero_mode hT h0 hne)]
  exact hasDerivAt_const t (chiralModeSupertrace hT 0)

/-- **Time-derivative vanishing (`deriv`) of the spectral heat supertrace**. -/
theorem deriv_tsum_exp_mul_chiralModeSupertrace
    (hT : IsChiralIntertwiner Dpos Dneg Tpos Tneg)
    {lam : ι → ℝ} {i₀ : ι} (h0 : lam i₀ = 0) (hne : ∀ i ≠ i₀, lam i ≠ 0) (t : ℝ) :
    deriv (fun s : ℝ ↦ ∑' i : ι, algebraMap ℝ 𝕜 (Real.exp (-s * lam i)) *
      chiralModeSupertrace hT (algebraMap ℝ 𝕜 (lam i))) t = 0 :=
  (hasDerivAt_tsum_exp_mul_chiralModeSupertrace hT h0 hne t).deriv

end EquivariantHeat

/-- **McKean–Singer chiral index formula**: for `Tpos = .id` and `Tneg = .id` with
finite-dimensional kernels, the spectral heat supertrace equals the integer chiral index cast into
`𝕜` for every `t : ℝ`. -/
theorem tsum_exp_mul_chiralModeSupertrace_id
    [FiniteDimensional 𝕜 (LinearMap.ker Dpos)] [FiniteDimensional 𝕜 (LinearMap.ker Dneg)]
    (hD : IsChiralAdjointPair Dpos Dneg)
    {lam : ι → ℝ} {i₀ : ι} (h0 : lam i₀ = 0) (hne : ∀ i ≠ i₀, lam i ≠ 0) (t : ℝ) :
    (∑' i : ι, algebraMap ℝ 𝕜 (Real.exp (-t * lam i)) *
        chiralModeSupertrace (IsChiralIntertwiner.id Dpos Dneg) (algebraMap ℝ 𝕜 (lam i))) =
      (((Module.finrank 𝕜 (LinearMap.ker Dpos) : ℤ) -
        (Module.finrank 𝕜 (LinearMap.ker Dneg) : ℤ) : ℤ) : 𝕜) := by
  rw [tsum_exp_mul_chiralModeSupertrace_eq hD (IsChiralIntertwiner.id Dpos Dneg) h0 hne t,
    chiralZeroModeSupertrace_id]

end HeatSupertrace

/-! ### Hilbert Fredholm specialization -/

section HilbertFredholm

variable {𝕜 Hpos Hneg : Type*} [RCLike 𝕜]
  [NormedAddCommGroup Hpos] [InnerProductSpace 𝕜 Hpos] [CompleteSpace Hpos]
  [NormedAddCommGroup Hneg] [InnerProductSpace 𝕜 Hneg] [CompleteSpace Hneg]

/-- Every bounded operator `L : Hpos →L[𝕜] Hneg` between Hilbert spaces forms a formal adjoint
chiral pair with `L.adjoint`. -/
theorem isChiralAdjointPair_toLinearMap_adjoint (L : Hpos →L[𝕜] Hneg) :
    IsChiralAdjointPair (L : Hpos →ₗ[𝕜] Hneg) (L.adjoint : Hneg →ₗ[𝕜] Hpos) :=
  fun u v ↦ (L.adjoint_inner_right u v).symm

/-- **Hilbert Fredholm chiral index formula**: for any bounded Fredholm operator `L`, its index
equals `(Module.finrank 𝕜 L.ker : ℤ) - (Module.finrank 𝕜 L.adjoint.ker : ℤ)`. -/
theorem index_eq_finrank_ker_sub_finrank_ker_adjoint {L : Hpos →L[𝕜] Hneg} (hL : L.IsFredholm) :
    L.index = (Module.finrank 𝕜 L.ker : ℤ) - (Module.finrank 𝕜 L.adjoint.ker : ℤ) := by
  let e := (ContinuousLinearMap.cokerEquivKerAdjoint L hL.isClosed_range).toLinearEquiv
  rw [ContinuousLinearMap.index_eq_finrank_sub, LinearEquiv.finrank_eq e]

/-- Cast into `𝕜`, the Fredholm index of `L` equals the identity zero-mode supertrace of
`(L, L.adjoint)`. -/
theorem coe_index_eq_chiralZeroModeSupertrace_id {L : Hpos →L[𝕜] Hneg} (hL : L.IsFredholm) :
    (L.index : 𝕜) =
      chiralZeroModeSupertrace
        (IsChiralIntertwiner.id (L : Hpos →ₗ[𝕜] Hneg) (L.adjoint : Hneg →ₗ[𝕜] Hpos)) := by
  have := hL.finite_ker; have := hL.adjoint.finite_ker
  rw [index_eq_finrank_ker_sub_finrank_ker_adjoint hL, chiralZeroModeSupertrace_id]

end HilbertFredholm

/-! ### Quaternionic Kramers index parity over `ℂ` -/

section KramersParity

variable {Epos Eneg : Type*}
  [AddCommGroup Epos] [Module ℂ Epos] [AddCommGroup Eneg] [Module ℂ Eneg]

/-- Conjugate-linear intertwiners `(Jpos, Jneg)` for `Dpos` preserve `LinearMap.ker Dpos`. -/
theorem mapsTo_ker_of_semilinear_intertwine
    {Dpos : Epos →ₗ[ℂ] Eneg} {Jpos : Epos →ₛₗ[starRingEnd ℂ] Epos}
    {Jneg : Eneg →ₛₗ[starRingEnd ℂ] Eneg} (hpos : ∀ u, Dpos (Jpos u) = Jneg (Dpos u)) :
    ∀ u ∈ LinearMap.ker Dpos, Jpos u ∈ LinearMap.ker Dpos := fun u hu ↦ by
  rw [LinearMap.mem_ker] at hu ⊢; rw [hpos u, hu, map_zero]

/-- **Kramers kernel evenness**: a quaternionic map `Jpos` intertwining `Dpos` with `Jneg` forces
`Even (Module.finrank ℂ (LinearMap.ker Dpos))` when `LinearMap.ker Dpos` is finite-dimensional. -/
theorem even_finrank_ker_of_isQuaternionicMap
    {Dpos : Epos →ₗ[ℂ] Eneg} [FiniteDimensional ℂ (LinearMap.ker Dpos)]
    {Jpos : Epos →ₛₗ[starRingEnd ℂ] Epos} {Jneg : Eneg →ₛₗ[starRingEnd ℂ] Eneg}
    (hJpos : PaperLib.LinearMap.IsQuaternionicMap Jpos)
    (hpos : ∀ u, Dpos (Jpos u) = Jneg (Dpos u)) :
    Even (Module.finrank ℂ (LinearMap.ker Dpos)) :=
  (hJpos.restrict (mapsTo_ker_of_semilinear_intertwine hpos)).even_finrank

/-- **Quaternionic Kramers index parity**: quaternionic maps `(Jpos, Jneg)` intertwining a chiral
pair `(Dpos, Dneg)` with finite-dimensional complex kernels force an even chiral index. -/
theorem two_dvd_chiralIndex_of_isQuaternionicMap
    {Dpos : Epos →ₗ[ℂ] Eneg} {Dneg : Eneg →ₗ[ℂ] Epos}
    [FiniteDimensional ℂ (LinearMap.ker Dpos)] [FiniteDimensional ℂ (LinearMap.ker Dneg)]
    {Jpos : Epos →ₛₗ[starRingEnd ℂ] Epos} {Jneg : Eneg →ₛₗ[starRingEnd ℂ] Eneg}
    (hJpos : PaperLib.LinearMap.IsQuaternionicMap Jpos)
    (hJneg : PaperLib.LinearMap.IsQuaternionicMap Jneg)
    (hpos : ∀ u, Dpos (Jpos u) = Jneg (Dpos u))
    (hneg : ∀ v, Dneg (Jneg v) = Jpos (Dneg v)) :
    2 ∣ ((Module.finrank ℂ (LinearMap.ker Dpos) : ℤ) -
      (Module.finrank ℂ (LinearMap.ker Dneg) : ℤ)) := by
  obtain ⟨kpos, hkpos⟩ := even_finrank_ker_of_isQuaternionicMap hJpos hpos
  obtain ⟨kneg, hkneg⟩ := even_finrank_ker_of_isQuaternionicMap hJneg hneg
  rw [hkpos, hkneg]; exact ⟨(kpos : ℤ) - (kneg : ℤ), by omega⟩

/-- **Hilbert Fredholm Kramers index parity**: a complex Hilbert Fredholm operator `L` intertwining
quaternionic maps `(Jpos, Jneg)` together with `L.adjoint` has even Fredholm index `2 ∣ L.index`. -/
theorem two_dvd_index_of_isQuaternionicMap
    {Hpos Hneg : Type*}
    [NormedAddCommGroup Hpos] [InnerProductSpace ℂ Hpos] [CompleteSpace Hpos]
    [NormedAddCommGroup Hneg] [InnerProductSpace ℂ Hneg] [CompleteSpace Hneg]
    {L : Hpos →L[ℂ] Hneg} (hL : L.IsFredholm)
    {Jpos : Hpos →ₛₗ[starRingEnd ℂ] Hpos} {Jneg : Hneg →ₛₗ[starRingEnd ℂ] Hneg}
    (hJpos : PaperLib.LinearMap.IsQuaternionicMap Jpos)
    (hJneg : PaperLib.LinearMap.IsQuaternionicMap Jneg)
    (hpos : ∀ u, L (Jpos u) = Jneg (L u))
    (hneg : ∀ v, L.adjoint (Jneg v) = Jpos (L.adjoint v)) :
    2 ∣ L.index := by
  have := hL.finite_ker; have := hL.adjoint.finite_ker
  rw [index_eq_finrank_ker_sub_finrank_ker_adjoint hL]
  exact two_dvd_chiralIndex_of_isQuaternionicMap hJpos hJneg hpos hneg

end KramersParity

/-! ### Nontrivial positive and negative witnesses on `WithLp 2 (𝕜 × 𝕜)` and `𝕜` -/

section Witnesses

variable (𝕜 : Type*) [RCLike 𝕜]

private def chiralStdReflectSnd : WithLp 2 (𝕜 × 𝕜) →ₗ[𝕜] WithLp 2 (𝕜 × 𝕜) :=
  (WithLp.linearEquiv 2 𝕜 (𝕜 × 𝕜)).symm.toLinearMap ∘ₗ
    ((WithLp.fstₗ 2 𝕜 𝕜 𝕜).prod (-WithLp.sndₗ 2 𝕜 𝕜 𝕜))

private def chiralStdSwap : WithLp 2 (𝕜 × 𝕜) →ₗ[𝕜] WithLp 2 (𝕜 × 𝕜) :=
  (WithLp.linearEquiv 2 𝕜 (𝕜 × 𝕜)).symm.toLinearMap ∘ₗ
    ((WithLp.sndₗ 2 𝕜 𝕜 𝕜).prod (WithLp.fstₗ 2 𝕜 𝕜 𝕜))

private def kerFstₗEquiv : 𝕜 ≃ₗ[𝕜] LinearMap.ker (WithLp.fstₗ 2 𝕜 𝕜 𝕜) where
  toFun v := ⟨((WithLp.linearEquiv 2 𝕜 (𝕜 × 𝕜)).symm.toLinearMap ∘ₗ LinearMap.inr 𝕜 𝕜 𝕜) v, by simp⟩
  invFun u := WithLp.sndₗ 2 𝕜 𝕜 𝕜 u.1
  map_add' u w := Subtype.ext (map_add _ u w)
  map_smul' c v := Subtype.ext (map_smul _ c v)
  left_inv _ := rfl
  right_inv u := Subtype.ext <| by
    apply (WithLp.linearEquiv 2 𝕜 (𝕜 × 𝕜)).injective
    have hu : u.1.fst = 0 := LinearMap.mem_ker.mp u.2
    ext <;> simp [hu]

/-- Positive witness for `IsChiralAdjointPair` on `WithLp 2 (𝕜 × 𝕜)` and `𝕜`. -/
theorem isChiralAdjointPair_fstₗ_inl :
    IsChiralAdjointPair (WithLp.fstₗ 2 𝕜 𝕜 𝕜)
      ((WithLp.linearEquiv 2 𝕜 (𝕜 × 𝕜)).symm.toLinearMap ∘ₗ LinearMap.inl 𝕜 𝕜 𝕜) :=
  fun u v ↦ by simp [WithLp.prod_inner_apply]

/-- Negative witness for `IsChiralAdjointPair` on `WithLp 2 (𝕜 × 𝕜)` and `𝕜`. -/
theorem not_isChiralAdjointPair_fstₗ_inr :
    ¬ IsChiralAdjointPair (WithLp.fstₗ 2 𝕜 𝕜 𝕜)
      ((WithLp.linearEquiv 2 𝕜 (𝕜 × 𝕜)).symm.toLinearMap ∘ₗ LinearMap.inr 𝕜 𝕜 𝕜) := fun h ↦ by
  have h1 := h (WithLp.toLp 2 ((1 : 𝕜), (0 : 𝕜))) (1 : 𝕜)
  simp [WithLp.prod_inner_apply] at h1

/-- Non-vanishing chiral analytical index witness (`index = 1`) on `WithLp 2 (𝕜 × 𝕜)` and `𝕜`. -/
theorem chiralIndex_fstₗ_inl :
    (Module.finrank 𝕜 (LinearMap.ker (WithLp.fstₗ 2 𝕜 𝕜 𝕜)) : ℤ) -
      (Module.finrank 𝕜 (LinearMap.ker
        ((WithLp.linearEquiv 2 𝕜 (𝕜 × 𝕜)).symm.toLinearMap ∘ₗ LinearMap.inl 𝕜 𝕜 𝕜)) : ℤ) = 1 := by
  rw [← (kerFstₗEquiv 𝕜).finrank_eq, Module.finrank_self,
    LinearMap.ker_comp_of_ker_eq_bot _ (LinearEquiv.ker _),
    LinearMap.ker_eq_bot_of_injective LinearMap.inl_injective, finrank_bot]
  rfl

/-- Non-identity positive witness for `IsChiralIntertwiner` on `WithLp 2 (𝕜 × 𝕜)` and `𝕜`. -/
theorem exists_isChiralIntertwiner_ne_id :
    ∃ Tpos : WithLp 2 (𝕜 × 𝕜) →ₗ[𝕜] WithLp 2 (𝕜 × 𝕜), Tpos ≠ LinearMap.id ∧
      IsChiralIntertwiner (WithLp.fstₗ 2 𝕜 𝕜 𝕜)
        ((WithLp.linearEquiv 2 𝕜 (𝕜 × 𝕜)).symm.toLinearMap ∘ₗ LinearMap.inl 𝕜 𝕜 𝕜)
        Tpos LinearMap.id := by
  refine ⟨chiralStdReflectSnd 𝕜, fun h ↦ ?_, LinearMap.ext fun _ ↦ rfl, LinearMap.ext fun v ↦ ?_⟩
  · have h1 : -(1 : 𝕜) = 1 := by
      simpa [chiralStdReflectSnd] using congrArg (fun x ↦ (WithLp.ofLp x).2)
        (LinearMap.congr_fun h (WithLp.toLp 2 ((0 : 𝕜), (1 : 𝕜))))
    have h2 : (2 : 𝕜) = 0 := by linear_combination -h1
    exact two_ne_zero h2
  · apply (WithLp.linearEquiv 2 𝕜 (𝕜 × 𝕜)).injective; ext <;> simp [chiralStdReflectSnd]

/-- Negative witness for `IsChiralIntertwiner` on `WithLp 2 (𝕜 × 𝕜)` and `𝕜`. -/
theorem exists_not_isChiralIntertwiner :
    ∃ Tpos : WithLp 2 (𝕜 × 𝕜) →ₗ[𝕜] WithLp 2 (𝕜 × 𝕜),
      ¬ IsChiralIntertwiner (WithLp.fstₗ 2 𝕜 𝕜 𝕜)
        ((WithLp.linearEquiv 2 𝕜 (𝕜 × 𝕜)).symm.toLinearMap ∘ₗ LinearMap.inl 𝕜 𝕜 𝕜)
        Tpos LinearMap.id := by
  refine ⟨chiralStdSwap 𝕜, fun h ↦ ?_⟩
  have h1 := h.apply_pos (WithLp.toLp 2 ((1 : 𝕜), (0 : 𝕜)))
  simp [chiralStdSwap] at h1

end Witnesses

end TauCeti
