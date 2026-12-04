/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import PaperLib.Optimization.FirstOrder.VariableMetricProx

/-!
# Generalized Bregman Divergence for Extended-Real Convex Functions and Fenchel Reciprocity

This module develops the subgradient-based generalized Bregman divergence
`Optimization.genBregmanDiv` for extended-real-valued functions `ω : E → EReal` on real inner
product spaces, extending `Optimization.subgradBregmanDiv` from real-valued potentials to proper
extended-real convex functions (such as `ψ + I_U` on constrained domains).

## Main definitions

* `Optimization.genBregmanDiv`: subgradient-based generalized Bregman divergence
  `D_ω^{vStar}(u, v) := (ω u).toReal - (ω v).toReal - ⟪vStar, u - v⟫_ℝ`.

## Main results

* `Optimization.genBregmanDiv_nonneg_of_mem_subdifferential`: nonnegativity on effective domains at
  subgradients `vStar ∈ ∂ω(v)`.
* `Optimization.genBregmanDiv_three_point` and `Optimization.genBregmanDiv_symmetrized`:
  three-point and symmetrized two-point Bregman identities.
* `Optimization.genBregmanDiv_ge_half_mul_norm_sq_of_isStrongConvexEReal`: quadratic lower bound
  for `μ`-strongly convex extended-real potentials.
* `Optimization.subdifferential_fenchelConjugate_tfae`: Rockafellar conjugate–subgradient
  reciprocity equivalence on real Hilbert spaces.
* `Optimization.isStrongConvexEReal_half_norm_sq`: `1`-strong convexity of the extended-real
  half squared norm potential.

## References

* R. T. Rockafellar, *Convex Analysis* (1970), Princeton Mathematical Series 28, Section 23 (Theorem
  23.5), ISBN 0-691-08069-0.
* [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004] (2004), Cambridge
  University Press, Chapters 3 and 9, ISBN 978-0-521-83378-3.

## Tags

convex analysis, Bregman divergence, subdifferential, Fenchel conjugate, strong convexity
-/

public section

open scoped InnerProductSpace

namespace Optimization

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The generalized Bregman divergence `D_ω^{vStar}(u, v) := (ω u).toReal - (ω v).toReal -
⟪vStar, u - v⟫_ℝ` of an extended-real function `ω : E → EReal` from anchor `v` to `u` with
respect to a subgradient `vStar : E`. Outside the effective domain, `EReal.toReal` totalizes
infinite values (`⊥` and `⊤`) to `0`. -/
@[expose] noncomputable def genBregmanDiv (ω : E → EReal) (vStar u v : E) : ℝ :=
  (ω u).toReal - (ω v).toReal - ⟪vStar, u - v⟫_ℝ

/-- Definitional unfolding of `Optimization.genBregmanDiv`. -/
theorem genBregmanDiv_def (ω : E → EReal) (vStar u v : E) :
    genBregmanDiv ω vStar u v = (ω u).toReal - (ω v).toReal - ⟪vStar, u - v⟫_ℝ :=
  rfl

/-- Diagonal vanishing of `Optimization.genBregmanDiv`. -/
@[simp, grind =]
theorem genBregmanDiv_self (ω : E → EReal) (vStar u : E) :
    genBregmanDiv ω vStar u u = 0 := by
  simp [genBregmanDiv_def]

/-- Coercion compatibility: on a real-valued potential `f : E → ℝ`, `genBregmanDiv` coincides
with `Optimization.subgradBregmanDiv`. -/
theorem genBregmanDiv_coe (f : E → ℝ) (vStar u v : E) :
    genBregmanDiv (fun z ↦ (f z : EReal)) vStar u v = subgradBregmanDiv f vStar u v := by
  simp [genBregmanDiv_def, subgradBregmanDiv_def]

/-- Nonnegativity of `genBregmanDiv`: if `vStar ∈ ∂ω(v)` and `u` lies in the effective domain
`{x | ω x ≠ ⊤}`, then `0 ≤ D_ω^{vStar}(u, v)`. -/
theorem genBregmanDiv_nonneg_of_mem_subdifferential {ω : E → EReal} {vStar u v : E}
    (hv : vStar ∈ TauCeti.subdifferential (innerₗ E) ω v) (hu : ω u ≠ ⊤) :
    0 ≤ genBregmanDiv ω vStar u v := by
  have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hv hu
  rw [innerₗ_apply_apply, real_inner_comm] at hle
  rw [genBregmanDiv_def]
  linarith

/-- Three-point identity for `Optimization.genBregmanDiv`:
`D_ω^{pStar}(u, p) - D_ω^{qStar}(u, q) + D_ω^{qStar}(p, q) = ⟪qStar - pStar, u - p⟫_ℝ`. -/
theorem genBregmanDiv_three_point (ω : E → EReal) (pStar qStar u p q : E) :
    genBregmanDiv ω pStar u p - genBregmanDiv ω qStar u q + genBregmanDiv ω qStar p q =
      ⟪qStar - pStar, u - p⟫_ℝ := by
  simp only [genBregmanDiv_def, inner_sub_left, inner_sub_right]
  ring

/-- Symmetrized two-point identity for `Optimization.genBregmanDiv`:
`D_ω^{pStar}(u, p) + D_ω^{qStar}(p, u) = ⟪qStar - pStar, u - p⟫_ℝ`. -/
theorem genBregmanDiv_symmetrized (ω : E → EReal) (pStar qStar u p : E) :
    genBregmanDiv ω pStar u p + genBregmanDiv ω qStar p u = ⟪qStar - pStar, u - p⟫_ℝ := by
  simpa using genBregmanDiv_three_point ω pStar qStar u p u

/-- Strong convexity quadratic lower bound: if `ω : E → EReal` is `μ`-strongly convex, `qStar ∈
∂ω(q)`, and `p` lies in the effective domain `{x | ω x ≠ ⊤}`, then
`(μ / 2) * ‖p - q‖ ^ 2 ≤ D_ω^{qStar}(p, q)`. -/
theorem genBregmanDiv_ge_half_mul_norm_sq_of_isStrongConvexEReal {μ : ℝ} {ω : E → EReal}
    (hω : TauCeti.IsStrongConvexEReal μ ω) {qStar p q : E}
    (hq : qStar ∈ TauCeti.subdifferential (innerₗ E) ω q) (hp : ω p ≠ ⊤) :
    (μ / 2) * ‖p - q‖ ^ 2 ≤ genBregmanDiv ω qStar p q := by
  have hle := TauCeti.toReal_add_inner_add_half_mul_norm_sq_le_of_mem_subdifferential hω hq hp
  rw [real_inner_comm] at hle
  rw [genBregmanDiv_def]
  linarith

/-- Euclidean specialization of `genBregmanDiv` to the half squared norm kernel
`z ↦ ((1 / 2) * ‖z‖ ^ 2 : EReal)` at `vStar = v`. -/
@[grind =]
theorem genBregmanDiv_half_norm_sq (u v : E) :
    genBregmanDiv (fun z : E ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) v u v =
      (1 / 2 : ℝ) * ‖u - v‖ ^ 2 := by
  rw [genBregmanDiv_coe, subgradBregmanDiv_half_norm_sq]

end InnerProduct

/-- The half squared norm potential `z ↦ ((1 / 2) * ‖z‖ ^ 2 : EReal)` is `1`-strongly convex. -/
theorem isStrongConvexEReal_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    TauCeti.IsStrongConvexEReal 1 (fun z : E ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) := by
  refine TauCeti.isStrongConvexEReal_coe (strongConvexOn_iff_convex.mpr ?_)
  have hconst : (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 - (1 : ℝ) / 2 * ‖z‖ ^ 2) = fun _ ↦ 0 := by
    ext z
    simp
  simpa [hconst] using convexOn_const (0 : ℝ) convex_univ

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Conjugate–subgradient reciprocity TFAE (Rockafellar Theorem 23.5):** for a
lower-semicontinuous, convex function `ω : H → EReal` never taking the value `⊥` on a real Hilbert
space `H`, the three conditions
1. `ω u + TauCeti.fenchelConjugate (innerₗ H) ω uStar = ((⟪u, uStar⟫_ℝ : ℝ) : EReal)`,
2. `uStar ∈ TauCeti.subdifferential (innerₗ H) ω u`, and
3. `u ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) ω) uStar`
are pairwise equivalent. -/
theorem subdifferential_fenchelConjugate_tfae {ω : H → EReal}
    (hbot : ∀ x, ω x ≠ ⊥) (hconv : Convex ℝ {p : H × ℝ | ω p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous ω) (u uStar : H) :
    List.TFAE
      [ ω u + TauCeti.fenchelConjugate (innerₗ H) ω uStar = ((⟪u, uStar⟫_ℝ : ℝ) : EReal),
        uStar ∈ TauCeti.subdifferential (innerₗ H) ω u,
        u ∈ TauCeti.subdifferential (innerₗ H)
          (TauCeti.fenchelConjugate (innerₗ H) ω) uStar ] := by
  have h12 :
      ω u + TauCeti.fenchelConjugate (innerₗ H) ω uStar = ((⟪u, uStar⟫_ℝ : ℝ) : EReal) ↔
        uStar ∈ TauCeti.subdifferential (innerₗ H) ω u := by
    rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, innerₗ_apply_apply]
  have h23 :
      uStar ∈ TauCeti.subdifferential (innerₗ H) ω u ↔
        u ∈ TauCeti.subdifferential (innerₗ H)
          (TauCeti.fenchelConjugate (innerₗ H) ω) uStar := by
    by_cases hdom : ∃ z, ω z ≠ ⊤
    · exact TauCeti.mem_subdifferential_iff_mem_subdifferential_fenchelConjugate
        (TauCeti.isProper_iff.mpr ⟨hbot, hdom⟩) hconv hlsc
    · push Not at hdom
      constructor
      · intro hu
        exact False.elim (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu (hdom u))
      · intro huStar
        have hωtop : ω = (⊤ : H → EReal) := funext hdom
        exact False.elim
          (TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) huStar
            (by rw [hωtop, TauCeti.fenchelConjugate_top]))
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_finish

end Hilbert

end Optimization
