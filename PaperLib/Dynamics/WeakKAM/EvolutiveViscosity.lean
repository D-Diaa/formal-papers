/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.WeakKAM.Viscosity

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Evolutive Hamilton–Jacobi Viscosity Solutions and Reflection Duality

Crandall–Lions viscosity subsolutions, supersolutions, and solutions on `M × (0, ∞)` and
`M × [0, ∞)` for the evolutive first-order Hamilton–Jacobi equation `∂_t w + H (x, d_x w) = 0`,
together with fiberwise velocity/momentum reflection, sign-negation duality for `∂_t w - H = 0`,
and equivalence with global open-cylinder $C^1$ touching test functions.

## Main declarations

- `Dynamics.IsEvolutiveHJSubsolution`, `Dynamics.IsEvolutiveHJSupersolution`,
  `Dynamics.IsEvolutiveHJSolution`: Crandall–Lions evolutive viscosity predicates on `M × (0, ∞)`
  and `M × [0, ∞)`.
- `Dynamics.reverseLagrangian`, `Dynamics.reverseHamiltonian`: fiberwise velocity and momentum
  reflection on tangent and cotangent bundles.
- `Dynamics.fenchelHamiltonian_reverseLagrangian`,
  `Dynamics.fenchelLagrangianBundle_reverseHamiltonian`: Fenchel duality under fiberwise reflection.
- `Dynamics.isEvolutiveHJSupersolution_iff_neg`, `Dynamics.isEvolutiveHJSubsolution_neg_iff`,
  `Dynamics.isEvolutiveHJSolution_neg_iff`: sign-negation duality between `∂_t w + H = 0` and
  `∂_t (-w) - H(x, -d_x(-w)) = 0`.
- `Dynamics.isEvolutiveHJSubsolution_iff_global_touch`,
  `Dynamics.isEvolutiveHJSupersolution_iff_global_touch`: equivalence between local-extremum and
  global open-cylinder touching test functions on `M × (0, ∞)`.
-/

public section

namespace Dynamics

open Bundle ContinuousLinearMap Filter MeasureTheory Metric Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff Manifold

noncomputable section

/-! ### Evolutive Crandall–Lions viscosity predicates and fiberwise reflection -/

section EvolutivePredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]

/-- Evolutive Crandall–Lions **viscosity subsolution** of `∂_t w + H (x, d_x w) = 0` on
`M × (0, ∞)`. -/
def IsEvolutiveHJSubsolution (H : CotangentBundle I M → ℝ) (w : M × ℝ → ℝ) : Prop :=
  ∀ x₀ : M, ∀ t₀ : ℝ, 0 < t₀ → ∀ φ : M × ℝ → ℝ,
    ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 1 φ (x₀, t₀) →
    IsLocalMax (fun p ↦ w p - φ p) (x₀, t₀) →
    deriv (fun t ↦ φ (x₀, t)) t₀ +
      H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) (fun x ↦ φ (x, t₀)) x₀)) ≤ 0

/-- Definitional equality for `Dynamics.IsEvolutiveHJSubsolution`. -/
lemma isEvolutiveHJSubsolution_def (H : CotangentBundle I M → ℝ) (w : M × ℝ → ℝ) :
    IsEvolutiveHJSubsolution I H w =
      (∀ x₀ : M, ∀ t₀ : ℝ, 0 < t₀ → ∀ φ : M × ℝ → ℝ,
        ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 1 φ (x₀, t₀) →
        IsLocalMax (fun p ↦ w p - φ p) (x₀, t₀) →
        deriv (fun t ↦ φ (x₀, t)) t₀ +
          H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) (fun x ↦ φ (x, t₀)) x₀)) ≤ 0) := by
  rfl

/-- Evolutive Crandall–Lions **viscosity supersolution** of `∂_t w + H (x, d_x w) = 0` on
`M × (0, ∞)`. -/
def IsEvolutiveHJSupersolution (H : CotangentBundle I M → ℝ) (w : M × ℝ → ℝ) : Prop :=
  ∀ x₀ : M, ∀ t₀ : ℝ, 0 < t₀ → ∀ ψ : M × ℝ → ℝ,
    ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 1 ψ (x₀, t₀) →
    IsLocalMin (fun p ↦ w p - ψ p) (x₀, t₀) →
    0 ≤ deriv (fun t ↦ ψ (x₀, t)) t₀ +
      H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) (fun x ↦ ψ (x, t₀)) x₀))

/-- Definitional equality for `Dynamics.IsEvolutiveHJSupersolution`. -/
lemma isEvolutiveHJSupersolution_def (H : CotangentBundle I M → ℝ) (w : M × ℝ → ℝ) :
    IsEvolutiveHJSupersolution I H w =
      (∀ x₀ : M, ∀ t₀ : ℝ, 0 < t₀ → ∀ ψ : M × ℝ → ℝ,
        ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 1 ψ (x₀, t₀) →
        IsLocalMin (fun p ↦ w p - ψ p) (x₀, t₀) →
        0 ≤ deriv (fun t ↦ ψ (x₀, t)) t₀ +
          H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) (fun x ↦ ψ (x, t₀)) x₀))) := by
  rfl

/-- Evolutive Crandall–Lions **viscosity solution** of `∂_t w + H (x, d_x w) = 0` on
`M × [0, ∞)`: continuous on `univ ×ˢ Ici 0` and both an evolutive subsolution and supersolution
on `M × (0, ∞)`. -/
def IsEvolutiveHJSolution (H : CotangentBundle I M → ℝ) (w : M × ℝ → ℝ) : Prop :=
  ContinuousOn w (univ ×ˢ Ici 0) ∧ IsEvolutiveHJSubsolution I H w ∧
    IsEvolutiveHJSupersolution I H w

/-- Definitional equality for `Dynamics.IsEvolutiveHJSolution`. -/
lemma isEvolutiveHJSolution_def (H : CotangentBundle I M → ℝ) (w : M × ℝ → ℝ) :
    IsEvolutiveHJSolution I H w =
      (ContinuousOn w (univ ×ˢ Ici 0) ∧ IsEvolutiveHJSubsolution I H w ∧
        IsEvolutiveHJSupersolution I H w) := by
  rfl

/-- Fiberwise velocity reflection `Ľ(x, v) = L(x, -v)` on `TangentBundle I M`. -/
def reverseLagrangian (L : TangentBundle I M → ℝ) : TangentBundle I M → ℝ :=
  fun z ↦ L (TotalSpace.mk' E z.proj (-z.2))

/-- Definitional equality for `Dynamics.reverseLagrangian`. -/
lemma reverseLagrangian_def (L : TangentBundle I M → ℝ) :
    reverseLagrangian I L = fun z ↦ L (TotalSpace.mk' E z.proj (-z.2)) := by
  rfl

/-- Pointwise evaluation of `Dynamics.reverseLagrangian`. -/
@[simp, grind =]
lemma reverseLagrangian_apply (L : TangentBundle I M → ℝ) (z : TangentBundle I M) :
    reverseLagrangian I L z = L (TotalSpace.mk' E z.proj (-z.2)) := by
  rfl

/-- Fiberwise momentum reflection `Ȟ(x, p) = H(x, -p)` on `CotangentBundle I M`. -/
def reverseHamiltonian (H : CotangentBundle I M → ℝ) : CotangentBundle I M → ℝ :=
  fun z ↦ H (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj (-z.2))

/-- Definitional equality for `Dynamics.reverseHamiltonian`. -/
lemma reverseHamiltonian_def (H : CotangentBundle I M → ℝ) :
    reverseHamiltonian I H = fun z ↦ H (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj (-z.2)) := by
  rfl

/-- Pointwise evaluation of `Dynamics.reverseHamiltonian`. -/
@[simp, grind =]
lemma reverseHamiltonian_apply (H : CotangentBundle I M → ℝ) (z : CotangentBundle I M) :
    reverseHamiltonian I H z = H (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj (-z.2)) := by
  rfl

variable {I}

@[simp, grind =]
lemma isEvolutiveHJSubsolution_iff {H : CotangentBundle I M → ℝ} {w : M × ℝ → ℝ} :
    IsEvolutiveHJSubsolution I H w ↔
      ∀ x₀ : M, ∀ t₀ : ℝ, 0 < t₀ → ∀ φ : M × ℝ → ℝ,
        ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 1 φ (x₀, t₀) →
        IsLocalMax (fun p ↦ w p - φ p) (x₀, t₀) →
        deriv (fun t ↦ φ (x₀, t)) t₀ +
          H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) (fun x ↦ φ (x, t₀)) x₀)) ≤ 0 := by
  exact Iff.rfl

@[simp, grind =]
lemma isEvolutiveHJSupersolution_iff {H : CotangentBundle I M → ℝ} {w : M × ℝ → ℝ} :
    IsEvolutiveHJSupersolution I H w ↔
      ∀ x₀ : M, ∀ t₀ : ℝ, 0 < t₀ → ∀ ψ : M × ℝ → ℝ,
        ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 1 ψ (x₀, t₀) →
        IsLocalMin (fun p ↦ w p - ψ p) (x₀, t₀) →
        0 ≤ deriv (fun t ↦ ψ (x₀, t)) t₀ +
          H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) (fun x ↦ ψ (x, t₀)) x₀)) := by
  exact Iff.rfl

@[simp, grind =]
lemma isEvolutiveHJSolution_iff {H : CotangentBundle I M → ℝ} {w : M × ℝ → ℝ} :
    IsEvolutiveHJSolution I H w ↔
      ContinuousOn w (univ ×ˢ Ici 0) ∧ IsEvolutiveHJSubsolution I H w ∧
        IsEvolutiveHJSupersolution I H w := by
  exact Iff.rfl

/-- Congruence for `Dynamics.IsEvolutiveHJSubsolution` under equal Hamiltonians and functions
agreeing on `univ ×ˢ Ioi 0`. -/
theorem IsEvolutiveHJSubsolution.congr {H₁ H₂ : CotangentBundle I M → ℝ} {w₁ w₂ : M × ℝ → ℝ}
    (hH : ∀ z, H₁ z = H₂ z) (hw : EqOn w₁ w₂ (univ ×ˢ Ioi 0)) :
    IsEvolutiveHJSubsolution I H₁ w₁ ↔ IsEvolutiveHJSubsolution I H₂ w₂ := by
  have hmem : ∀ (x₀ : M) {t₀ : ℝ}, 0 < t₀ → (univ ×ˢ Ioi (0 : ℝ) : Set (M × ℝ)) ∈ 𝓝 (x₀, t₀) :=
    fun x₀ _ ht₀ ↦ (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ x₀, ht₀⟩
  refine ⟨fun h₁ x₀ t₀ ht₀ φ hφ hmax ↦ ?_, fun h₂ x₀ t₀ ht₀ φ hφ hmax ↦ ?_⟩
  · rw [← hH]
    refine h₁ x₀ t₀ ht₀ φ hφ ?_
    filter_upwards [hmax, hmem x₀ ht₀] with p hp hp_open
    change w₁ p - φ p ≤ w₁ (x₀, t₀) - φ (x₀, t₀)
    have hmem0 : (x₀, t₀) ∈ (univ : Set M) ×ˢ Ioi (0 : ℝ) := ⟨mem_univ x₀, ht₀⟩
    rw [hw hp_open, hw hmem0]; exact hp
  · rw [hH]
    refine h₂ x₀ t₀ ht₀ φ hφ ?_
    filter_upwards [hmax, hmem x₀ ht₀] with p hp hp_open
    change w₂ p - φ p ≤ w₂ (x₀, t₀) - φ (x₀, t₀)
    have hmem0 : (x₀, t₀) ∈ (univ : Set M) ×ˢ Ioi (0 : ℝ) := ⟨mem_univ x₀, ht₀⟩
    rw [← hw hp_open, ← hw hmem0]; exact hp

/-- Congruence for `Dynamics.IsEvolutiveHJSupersolution` under equal Hamiltonians and functions
agreeing on `univ ×ˢ Ioi 0`. -/
theorem IsEvolutiveHJSupersolution.congr {H₁ H₂ : CotangentBundle I M → ℝ} {w₁ w₂ : M × ℝ → ℝ}
    (hH : ∀ z, H₁ z = H₂ z) (hw : EqOn w₁ w₂ (univ ×ˢ Ioi 0)) :
    IsEvolutiveHJSupersolution I H₁ w₁ ↔ IsEvolutiveHJSupersolution I H₂ w₂ := by
  have hmem : ∀ (x₀ : M) {t₀ : ℝ}, 0 < t₀ → (univ ×ˢ Ioi (0 : ℝ) : Set (M × ℝ)) ∈ 𝓝 (x₀, t₀) :=
    fun x₀ _ ht₀ ↦ (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ x₀, ht₀⟩
  refine ⟨fun h₁ x₀ t₀ ht₀ ψ hψ hmin ↦ ?_, fun h₂ x₀ t₀ ht₀ ψ hψ hmin ↦ ?_⟩
  · rw [← hH]
    refine h₁ x₀ t₀ ht₀ ψ hψ ?_
    filter_upwards [hmin, hmem x₀ ht₀] with p hp hp_open
    change w₁ (x₀, t₀) - ψ (x₀, t₀) ≤ w₁ p - ψ p
    have hmem0 : (x₀, t₀) ∈ (univ : Set M) ×ˢ Ioi (0 : ℝ) := ⟨mem_univ x₀, ht₀⟩
    rw [hw hp_open, hw hmem0]; exact hp
  · rw [hH]
    refine h₂ x₀ t₀ ht₀ ψ hψ ?_
    filter_upwards [hmin, hmem x₀ ht₀] with p hp hp_open
    change w₂ (x₀, t₀) - ψ (x₀, t₀) ≤ w₂ p - ψ p
    have hmem0 : (x₀, t₀) ∈ (univ : Set M) ×ˢ Ioi (0 : ℝ) := ⟨mem_univ x₀, ht₀⟩
    rw [← hw hp_open, ← hw hmem0]; exact hp

/-- Congruence for `Dynamics.IsEvolutiveHJSolution` under equal Hamiltonians and functions
agreeing on `univ ×ˢ Ici 0`. -/
theorem IsEvolutiveHJSolution.congr {H₁ H₂ : CotangentBundle I M → ℝ} {w₁ w₂ : M × ℝ → ℝ}
    (hH : ∀ z, H₁ z = H₂ z) (hw : EqOn w₁ w₂ (univ ×ˢ Ici 0)) :
    IsEvolutiveHJSolution I H₁ w₁ ↔ IsEvolutiveHJSolution I H₂ w₂ := by
  have hw_open : EqOn w₁ w₂ (univ ×ˢ Ioi 0) :=
    hw.mono (prod_mono Subset.rfl Ioi_subset_Ici_self)
  exact and_congr ⟨fun hc ↦ hc.congr hw.symm, fun hc ↦ hc.congr hw⟩
    (and_congr (IsEvolutiveHJSubsolution.congr hH hw_open)
      (IsEvolutiveHJSupersolution.congr hH hw_open))

/-- Legendre–Fenchel duality intertwines `reverseLagrangian` and `reverseHamiltonian`. -/
theorem fenchelHamiltonian_reverseLagrangian (L : TangentBundle I M → ℝ) :
    fenchelHamiltonian I (reverseLagrangian I L) =
      reverseHamiltonian I (fenchelHamiltonian I L) := by
  ext z; simp only [fenchelHamiltonian_apply, reverseLagrangian_apply, reverseHamiltonian_apply]
  congr 1; ext r; constructor
  · rintro ⟨v, rfl⟩; refine ⟨-v, ?_⟩
    change ((-z.2 : TangentSpace I z.proj →L[ℝ] ℝ) (-v)) - L (TotalSpace.mk' E z.proj (-v)) = _
    simp
  · rintro ⟨w, rfl⟩; refine ⟨-w, ?_⟩
    change z.2 (-w) - L (TotalSpace.mk' E z.proj (-(-w))) =
      ((-z.2 : TangentSpace I z.proj →L[ℝ] ℝ) w) - L (TotalSpace.mk' E z.proj w)
    simp

/-- Dual Legendre–Fenchel identity intertwining `reverseHamiltonian` and `reverseLagrangian`. -/
theorem fenchelLagrangianBundle_reverseHamiltonian (H : CotangentBundle I M → ℝ) :
    fenchelLagrangianBundle I (reverseHamiltonian I H) =
      reverseLagrangian I (fenchelLagrangianBundle I H) := by
  ext z
  simp only [fenchelLagrangianBundle_apply, reverseHamiltonian_apply, reverseLagrangian_apply]
  congr 1; ext r; constructor
  · rintro ⟨p, rfl⟩; refine ⟨-p, ?_⟩
    change (-p) (-z.2) - H (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj (-p)) = _
    simp
  · rintro ⟨q, rfl⟩; refine ⟨-q, ?_⟩
    change (-q) z.2 - H (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj (-(-q))) =
      q (-z.2) - H (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj q)
    simp

private lemma mk_mfderiv_neg_spatial (φ : M × ℝ → ℝ) (x₀ : M) (t₀ : ℝ) :
    (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) (fun x ↦ (-φ) (x, t₀)) x₀) :
      CotangentBundle I M) =
      TotalSpace.mk' (E →L[ℝ] ℝ) x₀
        (-(mfderiv I 𝓘(ℝ) (fun x ↦ φ (x, t₀)) x₀ : TangentSpace I x₀ →L[ℝ] ℝ)) :=
  CotangentBundle.ext rfl fun v ↦ by
    have hfn : (fun x : M ↦ (-φ) (x, t₀)) = -(fun x : M ↦ φ (x, t₀)) := rfl
    change (mfderiv I 𝓘(ℝ) (fun x ↦ (-φ) (x, t₀)) x₀ : TangentSpace I x₀ →L[ℝ] ℝ) v =
      -(mfderiv I 𝓘(ℝ) (fun x ↦ φ (x, t₀)) x₀ : TangentSpace I x₀ →L[ℝ] ℝ) v
    rw [hfn, mfderiv_neg]; rfl

omit [TopologicalSpace M] in
private lemma deriv_neg_time (φ : M × ℝ → ℝ) (x₀ : M) (t₀ : ℝ) :
    deriv (fun t ↦ (-φ) (x₀, t)) t₀ = -deriv (fun t ↦ φ (x₀, t)) t₀ := by
  change deriv (fun t ↦ -(φ (x₀, t))) t₀ = _; exact deriv.neg

/-- Negation duality between evolutive viscosity supersolutions for `H` and subsolutions for
`-reverseHamiltonian I H`. -/
theorem isEvolutiveHJSupersolution_iff_neg {H : CotangentBundle I M → ℝ} {w : M × ℝ → ℝ} :
    IsEvolutiveHJSupersolution I H w ↔
      IsEvolutiveHJSubsolution I (fun z ↦ -reverseHamiltonian I H z) (-w) := by
  refine ⟨fun hsup x₀ t₀ ht₀ φ hφ hmax ↦ ?_, fun hsub x₀ t₀ ht₀ ψ hψ hmin ↦ ?_⟩
  · have hmin' : IsLocalMin (fun p ↦ w p - (-φ) p) (x₀, t₀) :=
      hmax.mono fun p hp ↦ by dsimp only [Pi.neg_apply] at hp ⊢; linarith
    have h0 := hsup x₀ t₀ ht₀ (-φ) hφ.neg hmin'
    rw [deriv_neg_time, mk_mfderiv_neg_spatial] at h0
    let p : TangentSpace I x₀ →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) (fun x ↦ φ (x, t₀)) x₀
    change 0 ≤ -deriv (fun t ↦ φ (x₀, t)) t₀ + H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (-p)) at h0
    change deriv (fun t ↦ φ (x₀, t)) t₀ +
      -reverseHamiltonian I H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ p) ≤ 0
    rw [reverseHamiltonian_apply]; dsimp only; linarith
  · have hmax' : IsLocalMax (fun p ↦ (-w) p - (-ψ) p) (x₀, t₀) :=
      hmin.mono fun p hp ↦ by dsimp only [Pi.neg_apply] at hp ⊢; linarith
    have h0 := hsub x₀ t₀ ht₀ (-ψ) hψ.neg hmax'
    rw [deriv_neg_time, mk_mfderiv_neg_spatial] at h0
    let p : TangentSpace I x₀ →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) (fun x ↦ ψ (x, t₀)) x₀
    have hneg_p : (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (-p) : CotangentBundle I M) =
        TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (-p) := rfl
    change -deriv (fun t ↦ ψ (x₀, t)) t₀ +
      -reverseHamiltonian I H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (-p)) ≤ 0 at h0
    rw [reverseHamiltonian_apply] at h0; dsimp only at h0; rw [neg_neg] at h0
    change 0 ≤ deriv (fun t ↦ ψ (x₀, t)) t₀ + H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ p)
    linarith

/-- Negation duality between evolutive viscosity subsolutions for `H` and supersolutions for
`-reverseHamiltonian I H`. -/
theorem isEvolutiveHJSubsolution_neg_iff {H : CotangentBundle I M → ℝ} {w : M × ℝ → ℝ} :
    IsEvolutiveHJSubsolution I (fun z ↦ -H z) w ↔
      IsEvolutiveHJSupersolution I (reverseHamiltonian I H) (-w) := by
  rw [isEvolutiveHJSupersolution_iff_neg, neg_neg]
  exact IsEvolutiveHJSubsolution.congr
    (fun z ↦ by simp only [reverseHamiltonian_apply, neg_neg]) (fun _ _ ↦ rfl)

/-- Sign-negation equivalence for evolutive viscosity solutions: `w` solves `∂_t w - H = 0` iff
`-w` solves `∂_t u + reverseHamiltonian I H = 0`. -/
theorem isEvolutiveHJSolution_neg_iff {H : CotangentBundle I M → ℝ} {w : M × ℝ → ℝ} :
    IsEvolutiveHJSolution I (fun z ↦ -H z) w ↔
      IsEvolutiveHJSolution I (reverseHamiltonian I H) (-w) := by
  have hsub : IsEvolutiveHJSupersolution I (fun z ↦ -H z) w ↔
      IsEvolutiveHJSubsolution I (reverseHamiltonian I H) (-w) := by
    rw [isEvolutiveHJSupersolution_iff_neg]
    exact IsEvolutiveHJSubsolution.congr
      (fun z ↦ by simp only [reverseHamiltonian_apply, neg_neg]) (fun _ _ ↦ rfl)
  exact ⟨fun ⟨hc, hs, hp⟩ ↦ ⟨hc.neg, hsub.mp hp, isEvolutiveHJSubsolution_neg_iff.mp hs⟩,
    fun ⟨hc, hs, hp⟩ ↦ ⟨by simpa only [neg_neg] using hc.neg,
      isEvolutiveHJSubsolution_neg_iff.mpr hp, hsub.mpr hs⟩⟩

end EvolutivePredicates

/-! ### Global open-cylinder touching characterization -/

section GlobalTouch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

omit [T2Space M] in
private lemma exists_smooth_majorant_on_Ioi {w : M × ℝ → ℝ}
    (hw_cont : ContinuousOn w (univ ×ˢ Ioi 0)) :
    ∃ B : ℝ → ℝ, ContDiffOn ℝ ∞ B (Ioi 0) ∧ ∀ x : M, ∀ t : ℝ, 0 < t → w (x, t) ≤ B t := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ ↦ 0, contDiffOn_const, fun x ↦ (hM.false x).elim⟩
  let ρ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hM_val : ∀ k : ℤ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : M, ∀ t ∈ Icc (Real.exp ((k : ℝ) - 2)) (Real.exp ((k : ℝ) + 2)), w (x, t) ≤ C := by
    intro k
    have hcomp : IsCompact ((univ : Set M) ×ˢ Icc (Real.exp ((k : ℝ) - 2))
        (Real.exp ((k : ℝ) + 2))) := isCompact_univ.prod isCompact_Icc
    have hsub : (univ : Set M) ×ˢ Icc (Real.exp ((k : ℝ) - 2)) (Real.exp ((k : ℝ) + 2)) ⊆
        (univ : Set M) ×ˢ Ioi 0 :=
      prod_mono Subset.rfl fun _ ht ↦ (Real.exp_pos _).trans_le ht.1
    obtain ⟨C, hC⟩ := hcomp.bddAbove_image (hw_cont.mono hsub)
    exact ⟨max C 0, le_max_right _ _, fun x t ht ↦
      (hC ⟨(x, t), ⟨mem_univ x, ht⟩, rfl⟩).trans (le_max_left _ _)⟩
  choose C hC_nn hC_le using hM_val
  let S : ℝ → ℝ := fun s ↦ ∑' k : ℤ, C k * ρ (s - (k : ℝ))
  have hS_eq_fin : ∀ s₀ : ℝ, ∀ᶠ s in 𝓝 s₀,
      S s = ∑ k ∈ Finset.Icc (⌊s₀⌋ - 3) (⌊s₀⌋ + 4), C k * ρ (s - (k : ℝ)) := by
    intro s₀
    filter_upwards [Ioo_mem_nhds (sub_lt_self s₀ zero_lt_one) (lt_add_one s₀)] with s hs
    have hsupp : ∀ k : ℤ, k ∉ Finset.Icc (⌊s₀⌋ - 3) (⌊s₀⌋ + 4) → C k * ρ (s - (k : ℝ)) = 0 := by
      intro k hk
      have hrho : ρ (s - (k : ℝ)) = 0 := by
        apply ρ.zero_of_le_dist
        rw [Real.dist_eq, sub_zero, show ρ.rOut = 2 from rfl]
        simp only [Finset.mem_Icc, not_and_or, not_le] at hk
        have hfl : (⌊s₀⌋ : ℝ) ≤ s₀ := Int.floor_le s₀
        have hfl' : s₀ < (⌊s₀⌋ : ℝ) + 1 := Int.lt_floor_add_one s₀
        rcases hk with hlt | hgt
        · have hk_le : (k : ℝ) ≤ (⌊s₀⌋ : ℝ) - 4 := by
            have hk1 : k ≤ ⌊s₀⌋ - 4 := by omega
            exact_mod_cast hk1
          rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.1]
        · have hk_ge : (⌊s₀⌋ : ℝ) + 5 ≤ (k : ℝ) := by
            have hk1 : ⌊s₀⌋ + 5 ≤ k := by omega
            exact_mod_cast hk1
          rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.2]
      rw [hrho, mul_zero]
    exact tsum_eq_sum hsupp
  have hS_cd : ContDiff ℝ ∞ S := contDiff_iff_contDiffAt.mpr fun s₀ ↦ by
    have hfin : ContDiff ℝ ∞ (fun s : ℝ ↦
        ∑ k ∈ Finset.Icc (⌊s₀⌋ - 3) (⌊s₀⌋ + 4), C k * ρ (s - (k : ℝ))) :=
      ContDiff.sum fun k _ ↦ contDiff_const.mul (ρ.contDiff.comp (contDiff_id.sub contDiff_const))
    exact hfin.contDiffAt.congr_of_eventuallyEq (hS_eq_fin s₀)
  refine ⟨fun t ↦ S (Real.log t),
    hS_cd.comp_contDiffOn (Real.contDiffOn_log.mono fun _ ht ↦ ne_of_gt ht),
    fun x t ht ↦ ?_⟩
  let s : ℝ := Real.log t; let k₀ : ℤ := ⌊s⌋
  have hs_k₀ : dist (s - (k₀ : ℝ)) 0 ≤ ρ.rIn := by
    rw [Real.dist_eq, sub_zero, show ρ.rIn = 1 from rfl,
      abs_of_nonneg (sub_nonneg.mpr (Int.floor_le s))]
    linarith [Int.lt_floor_add_one s]
  have hρ_one : ρ (s - (k₀ : ℝ)) = 1 := ρ.one_of_mem_closedBall hs_k₀
  have hmem_Icc : t ∈ Icc (Real.exp ((k₀ : ℝ) - 2)) (Real.exp ((k₀ : ℝ) + 2)) := by
    rw [← Real.exp_log ht]
    exact ⟨Real.exp_le_exp.mpr (by linarith [Int.floor_le s]),
      Real.exp_le_exp.mpr (by linarith [Int.lt_floor_add_one s])⟩
  have hsum_eq : S s = ∑ k ∈ Finset.Icc (k₀ - 3) (k₀ + 4), C k * ρ (s - (k : ℝ)) :=
    (hS_eq_fin s).self_of_nhds
  have hk₀_mem : k₀ ∈ Finset.Icc (k₀ - 3) (k₀ + 4) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hterm_le : C k₀ * ρ (s - (k₀ : ℝ)) ≤ S s := by
    rw [hsum_eq]
    exact Finset.single_le_sum (f := fun k : ℤ ↦ C k * ρ (s - (k : ℝ)))
      (fun k _ ↦ mul_nonneg (hC_nn k) ρ.nonneg) hk₀_mem
  rw [hρ_one, mul_one] at hterm_le
  exact (hC_le k₀ x t hmem_Icc).trans hterm_le

/-- **Global-touching characterization of evolutive viscosity subsolutions** on `M × (0, ∞)` for a
continuous function `w` on a compact Hausdorff finite-dimensional smooth manifold without
boundary. -/
theorem isEvolutiveHJSubsolution_iff_global_touch {H : CotangentBundle I M → ℝ} {w : M × ℝ → ℝ}
    (hw_cont : ContinuousOn w (univ ×ˢ Ioi 0)) :
    IsEvolutiveHJSubsolution I H w ↔
      ∀ x₀ : M, ∀ t₀ : ℝ, 0 < t₀ → ∀ φ : M × ℝ → ℝ,
        ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 1 φ (univ ×ˢ Ioi 0) →
        (∀ x : M, ∀ t : ℝ, 0 < t → w (x, t) ≤ φ (x, t)) →
        w (x₀, t₀) = φ (x₀, t₀) →
        deriv (fun t ↦ φ (x₀, t)) t₀ +
          H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) (fun x ↦ φ (x, t₀)) x₀)) ≤ 0 := by
  constructor
  · intro hsub x₀ t₀ ht₀ φ hφ hle heq
    have hopen : IsOpen ((univ : Set M) ×ˢ Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
    refine hsub x₀ t₀ ht₀ φ (hφ.contMDiffAt (hopen.mem_nhds ⟨mem_univ x₀, ht₀⟩)) ?_
    filter_upwards [hopen.mem_nhds ⟨mem_univ x₀, ht₀⟩] with p hp
    change w p - φ p ≤ w (x₀, t₀) - φ (x₀, t₀)
    linarith [hle p.1 p.2 hp.2]
  · intro hglob x₀ t₀ ht₀ φ hφ hmax
    obtain ⟨B, hB_cd, hB_le⟩ := exists_smooth_majorant_on_Ioi hw_cont
    let φ₀ : M × ℝ → ℝ := fun p ↦ φ p + (w (x₀, t₀) - φ (x₀, t₀))
    have hφ₀_c1 : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 1 φ₀ (x₀, t₀) := hφ.add contMDiffAt_const
    have hφ₀_ev : ∀ᶠ p in 𝓝 (x₀, t₀), ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 1 φ₀ p :=
      (contMDiffAt_iff_contMDiffAt_nhds (n := (1 : ℕ∞ω)) (by simp)).mp hφ₀_c1
    have hnhds : {p : M × ℝ | ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 1 φ₀ p ∧
        w p ≤ φ₀ p ∧ 0 < p.2} ∈ 𝓝 (x₀, t₀) := by
      filter_upwards [hφ₀_ev, hmax,
        (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ x₀, ht₀⟩] with p hp1 hp2 hp3
      refine ⟨hp1, ?_, hp3.2⟩
      change w p - φ p ≤ w (x₀, t₀) - φ (x₀, t₀) at hp2; dsimp only [φ₀]; linarith
    obtain ⟨U_M, hU_M, U_t, hU_t, hprod_sub⟩ := mem_nhds_prod_iff.mp hnhds
    obtain ⟨χ_M, hχM_sub⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp hU_M
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hU_t
    let χ_t : ContDiffBump t₀ := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
    have hχt_tsupp : tsupport χ_t ⊆ U_t := by
      rw [χ_t.tsupport_eq]
      exact (closedBall_subset_ball (by change δ / 2 < δ; linarith)).trans hδ_sub
    let χ : M × ℝ → ℝ := fun p ↦ χ_M p.1 * χ_t p.2
    have hχ_c1 : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 1 χ :=
      ((χ_M.contMDiff.of_le (by simp)).comp contMDiff_fst).mul
        ((χ_t.contDiff.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).comp contMDiff_snd)
    have hχ_supp_sub : tsupport χ ⊆ U_M ×ˢ U_t := by
      refine (closure_minimal (fun p hp ↦ ?_) (isClosed_closure.prod isClosed_closure)).trans
        (Set.prod_mono hχM_sub.2 hχt_tsupp)
      have hp' : χ_M p.1 ≠ 0 ∧ χ_t p.2 ≠ 0 := mul_ne_zero_iff.mp hp
      exact ⟨subset_closure hp'.1, subset_closure hp'.2⟩
    let φ_ext : M × ℝ → ℝ := fun p ↦ χ p * φ₀ p + (1 - χ p) * B p.2
    have hφ_ext_c1 : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 1 φ_ext (univ ×ˢ Ioi 0) := by
      intro p hp
      have hB_at : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 1 (fun q : M × ℝ ↦ B q.2) p :=
        ((hB_cd.contDiffAt (isOpen_Ioi.mem_nhds hp.2)).of_le (by simp)).contMDiffAt.comp p
          contMDiffAt_snd
      have hterm2 : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 1 (fun q ↦ (1 - χ q) * B q.2) p :=
        (contMDiffAt_const.sub (hχ_c1 p)).mul hB_at
      by_cases hp_supp : p ∈ tsupport χ
      · exact (((hχ_c1 p).mul (hprod_sub (hχ_supp_sub hp_supp)).1).add hterm2).contMDiffWithinAt
      · have hzero : (fun q ↦ χ q * φ₀ q) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hp_supp] with q hq
          rw [image_eq_zero_of_notMem_tsupport hq, zero_mul]
        exact ((contMDiffAt_const.congr_of_eventuallyEq hzero).add hterm2).contMDiffWithinAt
    have hφ_ext_ge : ∀ x : M, ∀ t : ℝ, 0 < t → w (x, t) ≤ φ_ext (x, t) := by
      intro x t ht
      have hχ_nn : 0 ≤ χ (x, t) := mul_nonneg χ_M.nonneg χ_t.nonneg
      have hχ_le : χ (x, t) ≤ 1 := by
        calc χ_M x * χ_t t ≤ 1 * 1 := mul_le_mul χ_M.le_one χ_t.le_one χ_t.nonneg zero_le_one
          _ = 1 := one_mul 1
      by_cases hχ0 : χ (x, t) = 0
      · simp only [φ_ext, hχ0, zero_mul, sub_zero, one_mul, zero_add]; exact hB_le x t ht
      · have hp_mem : (x, t) ∈ tsupport χ := subset_closure hχ0
        have h1 : w (x, t) ≤ φ₀ (x, t) := (hprod_sub (hχ_supp_sub hp_mem)).2.1
        have h2 : w (x, t) ≤ B t := hB_le x t ht
        dsimp only [φ_ext]; nlinarith
    have hχ_one : χ =ᶠ[𝓝 (x₀, t₀)] 1 := by
      have h1 : χ_M =ᶠ[𝓝 x₀] 1 := χ_M.eventuallyEq_one
      have h2 : χ_t =ᶠ[𝓝 t₀] 1 := χ_t.eventuallyEq_one
      filter_upwards [prod_mem_nhds h1 h2] with p ⟨hp1, hp2⟩
      change χ_M p.1 * χ_t p.2 = 1
      change χ_M p.1 = 1 at hp1
      change χ_t p.2 = 1 at hp2
      rw [hp1, hp2, mul_one]
    have hφ_ext_eq : φ_ext =ᶠ[𝓝 (x₀, t₀)] φ₀ := by
      filter_upwards [hχ_one] with p hp
      change χ p * φ₀ p + (1 - χ p) * B p.2 = φ₀ p
      change χ p = 1 at hp
      rw [hp]; ring
    have hval_eq : w (x₀, t₀) = φ_ext (x₀, t₀) := by
      rw [hφ_ext_eq.eq_of_nhds]; simp [φ₀]
    have hdt_eq : deriv (fun t ↦ φ_ext (x₀, t)) t₀ = deriv (fun t ↦ φ (x₀, t)) t₀ := by
      have hev_t : (fun t ↦ φ_ext (x₀, t)) =ᶠ[𝓝 t₀] fun t ↦ φ (x₀, t) +
          (w (x₀, t₀) - φ (x₀, t₀)) := by
        have hprod_t : Tendsto (fun t : ℝ ↦ (x₀, t)) (𝓝 t₀) (𝓝 (x₀, t₀)) :=
          tendsto_const_nhds.prodMk_nhds tendsto_id
        exact hprod_t.eventually hφ_ext_eq
      rw [hev_t.deriv_eq, deriv_add_const]
    have hdx_eq : (mfderiv I 𝓘(ℝ) (fun x ↦ φ_ext (x, t₀)) x₀ : TangentSpace I x₀ →L[ℝ] ℝ) =
        mfderiv I 𝓘(ℝ) (fun x ↦ φ (x, t₀)) x₀ := by
      have hev_x : (fun x ↦ φ_ext (x, t₀)) =ᶠ[𝓝 x₀] fun x ↦ φ (x, t₀) +
          (w (x₀, t₀) - φ (x₀, t₀)) := by
        have hprod_x : Tendsto (fun x : M ↦ (x, t₀)) (𝓝 x₀) (𝓝 (x₀, t₀)) :=
          tendsto_id.prodMk_nhds tendsto_const_nhds
        exact hprod_x.eventually hφ_ext_eq
      have hφ_x : MDifferentiableAt I 𝓘(ℝ) (fun x ↦ φ (x, t₀)) x₀ :=
        (hφ.mdifferentiableAt one_ne_zero).comp x₀
          (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
      have hc : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun r : ℝ ↦ r + (w (x₀, t₀) - φ (x₀, t₀)))
          (φ (x₀, t₀)) (ContinuousLinearMap.id ℝ ℝ) :=
        ((hasFDerivAt_id (φ (x₀, t₀))).add_const (w (x₀, t₀) - φ (x₀, t₀))).hasMFDerivAt
      have hmd : HasMFDerivAt I 𝓘(ℝ) (fun x ↦ φ_ext (x, t₀)) x₀
          (mfderiv I 𝓘(ℝ) (fun x ↦ φ (x, t₀)) x₀) := by
        have h1 : HasMFDerivAt I 𝓘(ℝ) (fun x ↦ φ (x, t₀) + (w (x₀, t₀) - φ (x₀, t₀))) x₀
            ((ContinuousLinearMap.id ℝ ℝ).comp (mfderiv I 𝓘(ℝ) (fun x ↦ φ (x, t₀)) x₀)) :=
          hc.comp x₀ hφ_x.hasMFDerivAt
        have h2 : HasMFDerivAt I 𝓘(ℝ) (fun x ↦ φ_ext (x, t₀)) x₀
            ((ContinuousLinearMap.id ℝ ℝ).comp (mfderiv I 𝓘(ℝ) (fun x ↦ φ (x, t₀)) x₀)) :=
          h1.congr_of_eventuallyEq hev_x
        exact h2
      exact hmd.mfderiv
    have hres := hglob x₀ t₀ ht₀ φ_ext hφ_ext_c1 hφ_ext_ge hval_eq
    have hcot : (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) (fun x ↦ φ_ext (x, t₀)) x₀) :
        CotangentBundle I M) =
        TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) (fun x ↦ φ (x, t₀)) x₀) :=
      CotangentBundle.ext rfl fun v ↦ congrArg (fun A ↦ A v) hdx_eq
    rwa [hdt_eq, hcot] at hres

/-- **Global-touching characterization of evolutive viscosity supersolutions** on `M × (0, ∞)` for
a continuous function `w` on a compact Hausdorff finite-dimensional smooth manifold without
boundary. -/
theorem isEvolutiveHJSupersolution_iff_global_touch {H : CotangentBundle I M → ℝ} {w : M × ℝ → ℝ}
    (hw_cont : ContinuousOn w (univ ×ˢ Ioi 0)) :
    IsEvolutiveHJSupersolution I H w ↔
      ∀ x₀ : M, ∀ t₀ : ℝ, 0 < t₀ → ∀ ψ : M × ℝ → ℝ,
        ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 1 ψ (univ ×ˢ Ioi 0) →
        (∀ x : M, ∀ t : ℝ, 0 < t → ψ (x, t) ≤ w (x, t)) →
        w (x₀, t₀) = ψ (x₀, t₀) →
        0 ≤ deriv (fun t ↦ ψ (x₀, t)) t₀ +
          H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) (fun x ↦ ψ (x, t₀)) x₀)) := by
  rw [isEvolutiveHJSupersolution_iff_neg, isEvolutiveHJSubsolution_iff_global_touch hw_cont.neg]
  refine ⟨fun h x₀ t₀ ht₀ ψ hψ hle heq ↦ ?_, fun h x₀ t₀ ht₀ φ hφ hle heq ↦ ?_⟩
  · have h0 := h x₀ t₀ ht₀ (-ψ) hψ.neg (fun x t ht ↦ neg_le_neg (hle x t ht)) (by simp [heq])
    rw [deriv_neg_time, mk_mfderiv_neg_spatial] at h0
    let p : TangentSpace I x₀ →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) (fun x ↦ ψ (x, t₀)) x₀
    change -deriv (fun t ↦ ψ (x₀, t)) t₀ +
      -reverseHamiltonian I H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (-p)) ≤ 0 at h0
    rw [reverseHamiltonian_apply] at h0; dsimp only at h0; rw [neg_neg] at h0
    change 0 ≤ deriv (fun t ↦ ψ (x₀, t)) t₀ + H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ p)
    linarith
  · have h0 := h x₀ t₀ ht₀ (-φ) hφ.neg
      (fun x t ht ↦ by have := hle x t ht; dsimp only [Pi.neg_apply] at this ⊢; linarith)
      (by dsimp only [Pi.neg_apply] at heq ⊢; linarith)
    rw [deriv_neg_time, mk_mfderiv_neg_spatial] at h0
    let p : TangentSpace I x₀ →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) (fun x ↦ φ (x, t₀)) x₀
    change 0 ≤ -deriv (fun t ↦ φ (x₀, t)) t₀ + H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (-p)) at h0
    change deriv (fun t ↦ φ (x₀, t)) t₀ +
      -reverseHamiltonian I H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ p) ≤ 0
    rw [reverseHamiltonian_apply]; dsimp only; linarith

end GlobalTouch

end

end Dynamics
