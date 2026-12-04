/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.BanachStrongDuality

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Conjugate-Attainment Minimizer Operator on Strongly Convex Banach Spaces

The canonical conjugate-attainment optimization operator `Optimization.conjMinimizer` sending a
dual functional `ξ : StrongDual ℝ X` to the global minimizer of `z ↦ f z - (ξ z : EReal)` on a
real Banach space `X`: variational equivalence with `subdifferential strongDualPairing`, existence
and uniqueness for proper, lower semicontinuous, strongly convex functionals (`0 < μ`),
Fenchel–Young evaluation, `(1 / μ)`-Lipschitz continuity, Fréchet derivative identification with
`hasFDerivAt_toReal_fenchelConjugate_conjMinimizer`, and an `ℓ²(ℕ, ℝ)` evaluation witness.

## Main declarations

* **Equivalence & operator**: `Optimization.isMinOn_sub_strongDual_iff_mem_subdifferential`,
  `Optimization.existsUnique_isMinOn_sub_strongDual`, `Optimization.conjMinimizer`,
  `Optimization.conjMinimizer_def`, `Optimization.apply_conjMinimizer_ne_bot`.
* **Variational & regularity properties**: `Optimization.conjMinimizer_isMinOn`,
  `Optimization.conjMinimizer_eq_iff_isMinOn`,  `Optimization.mem_subdifferential_conjMinimizer`,
  `Optimization.conjMinimizer_eq_iff_mem_subdifferential`,
  `Optimization.apply_conjMinimizer_ne_top`,
  `Optimization.toReal_fenchelConjugate_eq_pairing_sub`, `Optimization.norm_conjMinimizer_sub_le`,
  `Optimization.lipschitzWith_conjMinimizer`, `Optimization.continuous_conjMinimizer`,
  `Optimization.toReal_fenchelConjugate_sub_sub_pairing_bounds`,
  `Optimization.hasFDerivAt_toReal_fenchelConjugate_conjMinimizer`.
* **Witness**: `Optimization.lp_two_conjMinimizer_eq_toDual_symm`.
-/

public section

noncomputable section

open Convex Filter Metric Set Topology
open scoped NNReal

namespace Optimization

open TauCeti

/-! ### Conjugate-attainment minimizer operator and variational characterizations -/

section ConjugateDomainAndEquivalence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For any proper function `f : X → EReal`, `x` is a global minimizer of `z ↦ f z - (ξ z : EReal)`
on `X` if and only if `ξ ∈ subdifferential strongDualPairing f x`. -/
theorem isMinOn_sub_strongDual_iff_mem_subdifferential {f : X → EReal} (hf_prop : IsProper f)
    (ξ : StrongDual ℝ X) (x : X) :
    IsMinOn (fun z ↦ f z - (ξ z : EReal)) univ x ↔ ξ ∈ subdifferential strongDualPairing f x := by
  have hf_bot : ∀ z, f z ≠ ⊥ := (isProper_iff.1 hf_prop).1
  obtain ⟨x₀, hx₀⟩ := (isProper_iff.1 hf_prop).2
  rw [isMinOn_univ_iff, mem_subdifferential_iff]
  constructor
  · intro hmin
    have hx_top : f x ≠ ⊤ := by
      intro hxt
      have hle := hmin x₀
      rw [hxt, EReal.top_sub_coe, top_le_iff] at hle
      have hne : f x₀ - (ξ x₀ : EReal) ≠ ⊤ := by
        rw [sub_eq_add_neg, ← EReal.coe_neg]
        exact EReal.add_ne_top hx₀ (EReal.coe_ne_top _)
      exact hne hle
    refine ⟨hf_bot x, hx_top, fun x' ↦ ?_⟩
    rcases eq_or_ne (f x') ⊤ with hx' | hx'
    · rw [hx']; exact le_top
    · have hle := hmin x'
      rw [← EReal.coe_toReal hx_top (hf_bot x), ← EReal.coe_toReal hx' (hf_bot x'),
        ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
      rw [← EReal.coe_toReal hx_top (hf_bot x), ← EReal.coe_toReal hx' (hf_bot x'),
        strongDualPairing_apply, map_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  · rintro ⟨_, hx_top, hsub⟩ x'
    rcases eq_or_ne (f x') ⊤ with hx' | hx'
    · rw [hx', EReal.top_sub_coe]; exact le_top
    · have hle := hsub x'
      rw [← EReal.coe_toReal hx_top (hf_bot x), ← EReal.coe_toReal hx' (hf_bot x'),
        strongDualPairing_apply, map_sub, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
      rw [← EReal.coe_toReal hx_top (hf_bot x), ← EReal.coe_toReal hx' (hf_bot x'),
        ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith

/-- Chosen global minimizer of `z ↦ f z - (ξ z : EReal)` on `X` (`0` if none exists). -/
def conjMinimizer (f : X → EReal) (ξ : StrongDual ℝ X) : X := by
  classical exact if h : ∃ x : X, IsMinOn (fun z ↦ f z - (ξ z : EReal)) univ x then h.choose else 0

/-- Defining `dite` formula for `Optimization.conjMinimizer`. -/
theorem conjMinimizer_def (f : X → EReal) (ξ : StrongDual ℝ X) :
    conjMinimizer f ξ =
      @dite X (∃ x : X, IsMinOn (fun z ↦ f z - (ξ z : EReal)) univ x)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := (rfl)

/-- For any proper functional `f`, `f (conjMinimizer f ξ) ≠ ⊥`. -/
theorem apply_conjMinimizer_ne_bot {f : X → EReal} (hf_prop : IsProper f) (ξ : StrongDual ℝ X) :
    f (conjMinimizer f ξ) ≠ ⊥ :=
  (isProper_iff.1 hf_prop).1 _

end ConjugateDomainAndEquivalence

section CompleteBanach

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Existence and uniqueness of the conjugate-attainment minimizer on a Banach space**: for a
proper, lower semicontinuous, `μ`-strongly convex functional (`0 < μ`) on a real Banach space `X`,
`z ↦ f z - (ξ z : EReal)` admits a unique global minimizer for every `ξ : StrongDual ℝ X`. -/
theorem existsUnique_isMinOn_sub_strongDual {f : X → EReal} {μ : ℝ}
    (hf_prop : IsProper f) (hf_lsc : LowerSemicontinuous f) (hf_sc : IsStrongConvexEReal μ f)
    (hμ : 0 < μ) (ξ : StrongDual ℝ X) :
    ∃! x : X, IsMinOn (fun z ↦ f z - (ξ z : EReal)) univ x := by
  simpa only [isMinOn_sub_strongDual_iff_mem_subdifferential hf_prop ξ] using
    existsUnique_mem_subdifferential_strongDual hf_prop hf_lsc hf_sc hμ ξ

section ConjMinimizerProps

variable {f : X → EReal} {μ : ℝ} (hf_prop : IsProper f) (hf_lsc : LowerSemicontinuous f)
  (hf_sc : IsStrongConvexEReal μ f) (hμ : 0 < μ)
include hf_prop hf_lsc hf_sc hμ

/-- `conjMinimizer f ξ` minimizes `z ↦ f z - (ξ z : EReal)` globally on `X`. -/
theorem conjMinimizer_isMinOn (ξ : StrongDual ℝ X) :
    IsMinOn (fun z ↦ f z - (ξ z : EReal)) univ (conjMinimizer f ξ) := by
  have hex := (existsUnique_isMinOn_sub_strongDual hf_prop hf_lsc hf_sc hμ ξ).exists
  rw [conjMinimizer_def]
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec

/-- Characterization `conjMinimizer f ξ = x ↔ IsMinOn (fun z ↦ f z - (ξ z : EReal)) univ x`. -/
theorem conjMinimizer_eq_iff_isMinOn {ξ : StrongDual ℝ X} {x : X} :
    conjMinimizer f ξ = x ↔ IsMinOn (fun z ↦ f z - (ξ z : EReal)) univ x := by
  refine ⟨fun h ↦ h ▸ conjMinimizer_isMinOn hf_prop hf_lsc hf_sc hμ ξ, fun hx ↦ ?_⟩
  exact (existsUnique_isMinOn_sub_strongDual hf_prop hf_lsc hf_sc hμ ξ).unique
    (conjMinimizer_isMinOn hf_prop hf_lsc hf_sc hμ ξ) hx

/-- `ξ ∈ subdifferential strongDualPairing f (conjMinimizer f ξ)`. -/
theorem mem_subdifferential_conjMinimizer (ξ : StrongDual ℝ X) :
    ξ ∈ subdifferential strongDualPairing f (conjMinimizer f ξ) :=
  (isMinOn_sub_strongDual_iff_mem_subdifferential hf_prop ξ _).1
    (conjMinimizer_isMinOn hf_prop hf_lsc hf_sc hμ ξ)

/-- Characterization `conjMinimizer f ξ = x ↔ ξ ∈ subdifferential strongDualPairing f x`. -/
theorem conjMinimizer_eq_iff_mem_subdifferential {ξ : StrongDual ℝ X} {x : X} :
    conjMinimizer f ξ = x ↔ ξ ∈ subdifferential strongDualPairing f x := by
  rw [conjMinimizer_eq_iff_isMinOn hf_prop hf_lsc hf_sc hμ,
    isMinOn_sub_strongDual_iff_mem_subdifferential hf_prop ξ x]

/-- At `conjMinimizer f ξ`, `f` is never `⊤`. -/
theorem apply_conjMinimizer_ne_top (ξ : StrongDual ℝ X) : f (conjMinimizer f ξ) ≠ ⊤ :=
  ne_top_of_mem_subdifferential strongDualPairing
    (mem_subdifferential_conjMinimizer hf_prop hf_lsc hf_sc hμ ξ)

/-- Explicit evaluation of the real conjugate via `conjMinimizer`:
`(f⋆ ξ).toReal = ξ (conjMinimizer f ξ) - (f (conjMinimizer f ξ)).toReal`. -/
theorem toReal_fenchelConjugate_eq_pairing_sub (ξ : StrongDual ℝ X) :
    (fenchelConjugate strongDualPairing f ξ).toReal =
      ξ (conjMinimizer f ξ) - (f (conjMinimizer f ξ)).toReal :=
  toReal_fenchelConjugate_eq_pairing_sub_of_mem_subdifferential
    (mem_subdifferential_conjMinimizer hf_prop hf_lsc hf_sc hμ ξ)

/-- Global `(1 / μ)`-Lipschitz bound for `conjMinimizer f`:
`‖conjMinimizer f ξ₁ - conjMinimizer f ξ₂‖ ≤ (1 / μ) * ‖ξ₁ - ξ₂‖`. -/
theorem norm_conjMinimizer_sub_le (ξ₁ ξ₂ : StrongDual ℝ X) :
    ‖conjMinimizer f ξ₁ - conjMinimizer f ξ₂‖ ≤ (1 / μ) * ‖ξ₁ - ξ₂‖ := by
  have hmul := norm_sub_le_of_mem_subdifferential_strongDualPairing hf_sc
    (mem_subdifferential_conjMinimizer hf_prop hf_lsc hf_sc hμ ξ₁)
    (mem_subdifferential_conjMinimizer hf_prop hf_lsc hf_sc hμ ξ₂)
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hμ]
  exact hmul

/-- `conjMinimizer f` is `LipschitzWith (Real.toNNReal (1 / μ))`. -/
theorem lipschitzWith_conjMinimizer :
    LipschitzWith (Real.toNNReal (1 / μ)) (conjMinimizer f) :=
  LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ by
    simpa only [dist_eq_norm, Real.coe_toNNReal (1 / μ) (one_div_nonneg.2 hμ.le)] using
      norm_conjMinimizer_sub_le hf_prop hf_lsc hf_sc hμ ξ₁ ξ₂

/-- `conjMinimizer f : StrongDual ℝ X → X` is globally continuous. -/
theorem continuous_conjMinimizer : Continuous (conjMinimizer f) :=
  (lipschitzWith_conjMinimizer hf_prop hf_lsc hf_sc hμ).continuous

/-- **Quadratic Fréchet-Taylor sandwich for the Fenchel conjugate** via `conjMinimizer`:
`0 ≤ (f⋆ (ξ + h)).toReal - (f⋆ ξ).toReal - h (conjMinimizer f ξ) ≤ (1 / (2 * μ)) * ‖h‖ ^ 2`. -/
theorem toReal_fenchelConjugate_sub_sub_pairing_bounds (ξ h : StrongDual ℝ X) :
    0 ≤ (fenchelConjugate strongDualPairing f (ξ + h)).toReal -
        (fenchelConjugate strongDualPairing f ξ).toReal - h (conjMinimizer f ξ) ∧
      (fenchelConjugate strongDualPairing f (ξ + h)).toReal -
        (fenchelConjugate strongDualPairing f ξ).toReal - h (conjMinimizer f ξ) ≤
          (1 / (2 * μ)) * ‖h‖ ^ 2 :=
  toReal_fenchelConjugate_sub_sub_pairing_bounds_of_mem_subdifferential hf_prop hf_lsc hf_sc hμ
    (mem_subdifferential_conjMinimizer hf_prop hf_lsc hf_sc hμ ξ) h

/-- **Global Fréchet differentiability of the Fenchel conjugate in `conjMinimizer` form**:
the derivative of `η ↦ (fenchelConjugate strongDualPairing f η).toReal` at `ξ` is
`NormedSpace.inclusionInDoubleDual ℝ X (conjMinimizer f ξ)`. -/
theorem hasFDerivAt_toReal_fenchelConjugate_conjMinimizer (ξ : StrongDual ℝ X) :
    HasFDerivAt (fun η : StrongDual ℝ X ↦ (fenchelConjugate strongDualPairing f η).toReal)
      (NormedSpace.inclusionInDoubleDual ℝ X (conjMinimizer f ξ)) ξ :=
  hasFDerivAt_toReal_fenchelConjugate_of_mem_subdifferential hf_prop hf_lsc hf_sc hμ
    (mem_subdifferential_conjMinimizer hf_prop hf_lsc hf_sc hμ ξ)

end ConjMinimizerProps

end CompleteBanach

/-! ### Infinite-dimensional `ℓ²(ℕ, ℝ)` evaluation witness -/

section Witness

/-- On `ℓ²(ℕ, ℝ)` with `f x = (1 / 2) * ‖x‖ ^ 2`, `conjMinimizer f ξ` equals the Riesz
representer `(InnerProductSpace.toDual ℝ _).symm ξ`. -/
theorem lp_two_conjMinimizer_eq_toDual_symm
    (ξ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :
    conjMinimizer (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) ξ =
      (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm ξ := by
  have hw := lp_two_strongConvex_duality_witness
  exact (conjMinimizer_eq_iff_mem_subdifferential hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1
    zero_lt_one).2 (hw.2.2.2.2.2 ξ).1

end Witness

end Optimization

end
