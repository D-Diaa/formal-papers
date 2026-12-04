/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MeasureTheory.Quasiminimizer.Basic
public import TauCeti.MeasureTheory.Covering.EssentialBoundary

import PaperLib.Geometry.MeasureTheory.EssentialBoundary
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Intrinsic `C^{1,α}` Hölder Convergence and Tamanini Normal-Graph Regularity

Intrinsic tangential `C^{1,α}` Hölder spaces on hypersurfaces, great-circle Lipschitz bounds on
unit spheres, `C^{1,β} → C^{1,α}` (`0 < α < β`) Hölder interpolation convergence, normal-graph
`C^{1,β}` convergence, Euclidean ball star-shaped specialization, and constant-ball witness, proved
under standard Lean axioms.

## Main declarations

- `PaperLib.Geometry.MeasureTheory.MemC1HolderOn`
- `PaperLib.Geometry.MeasureTheory.memC1HolderOn_def`
- `PaperLib.Geometry.MeasureTheory.memC1HolderOn_iff`
- `PaperLib.Geometry.MeasureTheory.MemC1HolderOn.hasFDerivWithinAt`
- `PaperLib.Geometry.MeasureTheory.MemC1HolderOn.exists_bound`
- `PaperLib.Geometry.MeasureTheory.c1HolderNormOn`
- `PaperLib.Geometry.MeasureTheory.c1HolderNormOn_def`
- `PaperLib.Geometry.MeasureTheory.c1HolderNormOn_nonneg`
- `PaperLib.Geometry.MeasureTheory.MemC1HolderOn.abs_le_c1HolderNormOn`
- `PaperLib.Geometry.MeasureTheory.MemC1HolderOn.norm_fderiv_le_c1HolderNormOn`
- `PaperLib.Geometry.MeasureTheory.MemC1HolderOn.norm_fderiv_sub_le_c1HolderNormOn`
- `PaperLib.Geometry.MeasureTheory.lipschitzOnWith_sphere_of_hasFDerivWithinAt_bound`
- `PaperLib.Geometry.MeasureTheory.tendsto_c1HolderNormOn_zero_of_c1Holder_bounded_of_tendsto_deriv`
- `PaperLib.Geometry.MeasureTheory.tendsto_c1HolderNormOn_zero_of_c1Holder_bounded`
- `PaperLib.Geometry.MeasureTheory.HasNormalGraphC1HolderConvergence`
- `PaperLib.Geometry.MeasureTheory.hasNormalGraphC1HolderConvergence_def`
- `PaperLib.Geometry.MeasureTheory.hasNormalGraphC1HolderConvergence_iff`
- `PaperLib.Geometry.MeasureTheory.HasNormalGraphC1HolderConvergence.pos`
- `PaperLib.Geometry.MeasureTheory.HasNormalGraphC1HolderConvergence.ball_starShaped`
- `PaperLib.Geometry.MeasureTheory.hasNormalGraphC1HolderConvergence_const_ball`

## References

- I. Tamanini, *Boundaries of Caccioppoli sets with Hölder-continuous normal vector*,
  *J. Reine Angew. Math.* **334** (1982), 27–39, doi:10.1515/crll.1982.334.27.
- I. Tamanini, *Regularity results for almost minimal oriented hypersurfaces in $\mathbb{R}^N$*,
  *Quad. Dip. Mat. Univ. Lecce* **1** (1984), Theorem 1.9.
- F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge Studies in
  Advanced Mathematics **135**, Cambridge University Press, 2012,
  doi:10.1017/CBO9781139108133.
- E. Giusti, *Minimal Surfaces and Functions of Bounded Variation*, Monographs in Mathematics
  **80**, Birkhäuser, Boston, 1984, doi:10.1007/978-1-4684-9486-0.
- J. M. Lee, *Introduction to Smooth Manifolds*, Springer, New York, 2012,
  doi:10.1007/978-1-4419-9982-5.
-/

public section

open MeasureTheory Metric Filter Function Set TopologicalSpace Module
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace PaperLib.Geometry.MeasureTheory

open TauCeti

/-! ### Part 1: Intrinsic `C^{1,α}` Tangential Regularity and Great-Circle Lipschitz Bounds -/

section C1Holder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Intrinsic tangential `C^{1,α}` regularity on a subset `M ⊆ E`: `v` admits a Fréchet derivative
`dv x` within `M` at every `x ∈ M`, and `v`, `dv`, and the `α`-Hölder difference quotients of `dv`
are uniformly bounded on `M`. -/
@[expose]
def MemC1HolderOn (M : Set E) (α : ℝ) (v : E → ℝ) (dv : E → (E →L[ℝ] ℝ)) : Prop :=
  (∀ x ∈ M, HasFDerivWithinAt v (dv x) M x) ∧
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x ∈ M, |v x| ≤ C ∧ ‖dv x‖ ≤ C) ∧
      ∀ x ∈ M, ∀ y ∈ M, ‖dv x - dv y‖ ≤ C * dist x y ^ α

/-- Unfolding definition of `PaperLib.Geometry.MeasureTheory.MemC1HolderOn`. -/
theorem memC1HolderOn_def (M : Set E) (α : ℝ) (v : E → ℝ) (dv : E → (E →L[ℝ] ℝ)) :
    MemC1HolderOn M α v dv =
      ((∀ x ∈ M, HasFDerivWithinAt v (dv x) M x) ∧
        ∃ C : ℝ, 0 ≤ C ∧ (∀ x ∈ M, |v x| ≤ C ∧ ‖dv x‖ ≤ C) ∧
          ∀ x ∈ M, ∀ y ∈ M, ‖dv x - dv y‖ ≤ C * dist x y ^ α) := rfl

/-- Equational characterization of `PaperLib.Geometry.MeasureTheory.MemC1HolderOn`. -/
theorem memC1HolderOn_iff {M : Set E} {α : ℝ} {v : E → ℝ} {dv : E → (E →L[ℝ] ℝ)} :
    MemC1HolderOn M α v dv ↔
      (∀ x ∈ M, HasFDerivWithinAt v (dv x) M x) ∧
        ∃ C : ℝ, 0 ≤ C ∧ (∀ x ∈ M, |v x| ≤ C ∧ ‖dv x‖ ≤ C) ∧
          ∀ x ∈ M, ∀ y ∈ M, ‖dv x - dv y‖ ≤ C * dist x y ^ α := Iff.rfl

/-- Tangential Fréchet differentiability projection of
`PaperLib.Geometry.MeasureTheory.MemC1HolderOn`. -/
theorem MemC1HolderOn.hasFDerivWithinAt {M : Set E} {α : ℝ} {v : E → ℝ} {dv : E → (E →L[ℝ] ℝ)}
    (h : MemC1HolderOn M α v dv) {x : E} (hx : x ∈ M) :
    HasFDerivWithinAt v (dv x) M x :=
  h.1 x hx

/-- Uniform `C^{1,α}` bound projection of
`PaperLib.Geometry.MeasureTheory.MemC1HolderOn`. -/
theorem MemC1HolderOn.exists_bound {M : Set E} {α : ℝ} {v : E → ℝ} {dv : E → (E →L[ℝ] ℝ)}
    (h : MemC1HolderOn M α v dv) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x ∈ M, |v x| ≤ C ∧ ‖dv x‖ ≤ C) ∧
      ∀ x ∈ M, ∀ y ∈ M, ‖dv x - dv y‖ ≤ C * dist x y ^ α :=
  h.2

/-- Intrinsic tangential `C^{1,α}` norm of `(v, dv)` on `M ⊆ E`, given by the sum of the `C⁰`
supremum of `|v|`, the `C⁰` supremum of `‖dv‖`, and the `α`-Hölder seminorm of `dv`. -/
@[expose]
noncomputable def c1HolderNormOn (M : Set E) (v : E → ℝ) (dv : E → (E →L[ℝ] ℝ)) (α : ℝ) : ℝ :=
  (⨆ x : M, |v x|) + (⨆ x : M, ‖dv x‖) +
    (⨆ p : M × M, ‖dv p.1 - dv p.2‖ / dist (p.1 : E) (p.2 : E) ^ α)

/-- Unfolding definition of `PaperLib.Geometry.MeasureTheory.c1HolderNormOn`. -/
theorem c1HolderNormOn_def (M : Set E) (v : E → ℝ) (dv : E → (E →L[ℝ] ℝ)) (α : ℝ) :
    c1HolderNormOn M v dv α =
      (⨆ x : M, |v x|) + (⨆ x : M, ‖dv x‖) +
        (⨆ p : M × M, ‖dv p.1 - dv p.2‖ / dist (p.1 : E) (p.2 : E) ^ α) := rfl

/-- `PaperLib.Geometry.MeasureTheory.c1HolderNormOn` is always nonnegative. -/
@[simp]
theorem c1HolderNormOn_nonneg (M : Set E) (v : E → ℝ) (dv : E → (E →L[ℝ] ℝ)) (α : ℝ) :
    0 ≤ c1HolderNormOn M v dv α :=
  add_nonneg (add_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)
    (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
    (Real.iSup_nonneg fun _ ↦ div_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _))

private lemma MemC1HolderOn.bddAbove_abs {M : Set E} {α : ℝ} {v : E → ℝ} {dv : E → (E →L[ℝ] ℝ)}
    (h : MemC1HolderOn M α v dv) : BddAbove (range fun x : M ↦ |v x|) := by
  obtain ⟨_, C, _, hC, _⟩ := h; exact ⟨C, by rintro _ ⟨x, rfl⟩; exact (hC x x.2).1⟩

private lemma MemC1HolderOn.bddAbove_norm_fderiv {M : Set E} {α : ℝ} {v : E → ℝ}
    {dv : E → (E →L[ℝ] ℝ)} (h : MemC1HolderOn M α v dv) : BddAbove (range fun x : M ↦ ‖dv x‖) := by
  obtain ⟨_, C, _, hC, _⟩ := h; exact ⟨C, by rintro _ ⟨x, rfl⟩; exact (hC x x.2).2⟩

private lemma MemC1HolderOn.bddAbove_holderQuot {M : Set E} {α : ℝ} {v : E → ℝ}
    {dv : E → (E →L[ℝ] ℝ)} (h : MemC1HolderOn M α v dv) :
    BddAbove (range fun p : M × M ↦ ‖dv p.1 - dv p.2‖ / dist (p.1 : E) (p.2 : E) ^ α) := by
  obtain ⟨_, C, hC0, _, hH⟩ := h
  refine ⟨C, ?_⟩; rintro _ ⟨⟨x, y⟩, rfl⟩
  by_cases hxy : (x : E) = y
  · simp only [hxy, sub_self, norm_zero, zero_div]; exact hC0
  · exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hxy) α)).mpr (hH x x.2 y y.2)

private lemma MemC1HolderOn.bddAbove_holderQuot_of_le {M : Set E} {α β : ℝ}
    (hαβ : α ≤ β) {v : E → ℝ} {dv : E → (E →L[ℝ] ℝ)} (h : MemC1HolderOn M β v dv)
    (hM : Bornology.IsBounded M) :
    BddAbove (range fun p : M × M ↦ ‖dv p.1 - dv p.2‖ / dist (p.1 : E) (p.2 : E) ^ α) := by
  obtain ⟨_, C, hC0, _, hH⟩ := h
  obtain ⟨D, hD⟩ := isBounded_iff_forall_norm_le.mp hM
  have hD0 : 0 ≤ max D 0 := le_max_right _ _
  refine ⟨C * (2 * max D 0) ^ (β - α), ?_⟩
  rintro _ ⟨⟨x, y⟩, rfl⟩
  by_cases hxy : (x : E) = y
  · simp only [hxy, sub_self, norm_zero, zero_div]; positivity
  have hd : 0 < dist (x : E) (y : E) := dist_pos.mpr hxy
  have hd_le : dist (x : E) (y : E) ≤ 2 * max D 0 := by
    rw [dist_eq_norm]
    calc ‖(x : E) - y‖ ≤ ‖(x : E)‖ + ‖(y : E)‖ := norm_sub_le _ _
      _ ≤ max D 0 + max D 0 := add_le_add ((hD x x.2).trans (le_max_left _ _))
            ((hD y y.2).trans (le_max_left _ _))
      _ = 2 * max D 0 := by ring
  refine (div_le_iff₀ (Real.rpow_pos_of_pos hd α)).mpr ?_
  calc ‖dv x - dv y‖ ≤ C * dist (x : E) (y : E) ^ β := hH x x.2 y y.2
    _ = C * dist (x : E) (y : E) ^ (β - α) * dist (x : E) (y : E) ^ α := by
        rw [mul_assoc, ← Real.rpow_add hd, sub_add_cancel]
    _ ≤ C * (2 * max D 0) ^ (β - α) * dist (x : E) (y : E) ^ α := by
        gcongr

/-- Pointwise bound `|v x| ≤ c1HolderNormOn M v dv α` for `x ∈ M`. -/
theorem MemC1HolderOn.abs_le_c1HolderNormOn {M : Set E} {α' α : ℝ} {v : E → ℝ}
    {dv : E → (E →L[ℝ] ℝ)} (h : MemC1HolderOn M α' v dv) {x : E} (hx : x ∈ M) :
    |v x| ≤ c1HolderNormOn M v dv α := by
  rw [c1HolderNormOn_def]
  linarith [le_ciSup h.bddAbove_abs ⟨x, hx⟩,
    Real.iSup_nonneg (f := fun y : M ↦ ‖dv y‖) (fun _ ↦ norm_nonneg _),
    Real.iSup_nonneg (f := fun p : M × M ↦ ‖dv p.1 - dv p.2‖ / dist (p.1 : E) (p.2 : E) ^ α)
      (fun _ ↦ div_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _))]

/-- Pointwise derivative bound `‖dv x‖ ≤ c1HolderNormOn M v dv α` for `x ∈ M`. -/
theorem MemC1HolderOn.norm_fderiv_le_c1HolderNormOn {M : Set E} {α' α : ℝ} {v : E → ℝ}
    {dv : E → (E →L[ℝ] ℝ)} (h : MemC1HolderOn M α' v dv) {x : E} (hx : x ∈ M) :
    ‖dv x‖ ≤ c1HolderNormOn M v dv α := by
  rw [c1HolderNormOn_def]
  linarith [Real.iSup_nonneg (f := fun y : M ↦ |v y|) (fun _ ↦ abs_nonneg _),
    le_ciSup h.bddAbove_norm_fderiv ⟨x, hx⟩,
    Real.iSup_nonneg (f := fun p : M × M ↦ ‖dv p.1 - dv p.2‖ / dist (p.1 : E) (p.2 : E) ^ α)
      (fun _ ↦ div_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _))]

/-- Pairwise Hölder difference bound `‖dv x - dv y‖ ≤ c1HolderNormOn M v dv α * dist x y ^ α`
for `x, y ∈ M` and `0 < α`. -/
theorem MemC1HolderOn.norm_fderiv_sub_le_c1HolderNormOn {M : Set E} {α : ℝ} (hα : 0 < α)
    {v : E → ℝ} {dv : E → (E →L[ℝ] ℝ)} (h : MemC1HolderOn M α v dv) {x y : E}
    (hx : x ∈ M) (hy : y ∈ M) :
    ‖dv x - dv y‖ ≤ c1HolderNormOn M v dv α * dist x y ^ α := by
  by_cases hxy : x = y
  · simp [hxy, Real.zero_rpow hα.ne']
  · refine (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hxy) α)).mp ?_
    rw [c1HolderNormOn_def]
    linarith [Real.iSup_nonneg (f := fun z : M ↦ |v z|) (fun _ ↦ abs_nonneg _),
      Real.iSup_nonneg (f := fun z : M ↦ ‖dv z‖) (fun _ ↦ norm_nonneg _),
      le_ciSup h.bddAbove_holderQuot (⟨x, hx⟩, ⟨y, hy⟩)]

end C1Holder

section GreatCircle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_unit_orthogonal (h2 : 2 ≤ Module.finrank ℝ E) {x : E} :
    ∃ w : E, ‖w‖ = 1 ∧ ⟪x, w⟫ = 0 := by
  have hdim : 0 < Module.finrank ℝ ((ℝ ∙ x)ᗮ : Submodule ℝ E) := by
    have := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ x)
    have : Module.finrank ℝ (ℝ ∙ x) ≤ 1 := by
      simpa using finrank_span_le_card (R := ℝ) ({x} : Set E)
    omega
  have : Nontrivial ((ℝ ∙ x)ᗮ : Submodule ℝ E) := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : (ℝ ∙ x)ᗮ)
  have hv_ne : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  exact ⟨‖v‖⁻¹ • v, by simp [norm_smul, hv_ne], by
    rw [real_inner_smul_right, real_inner_comm,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp hv, mul_zero]⟩

private lemma exists_greatCircle_arc (h2 : 2 ≤ Module.finrank ℝ E)
    {x y : E} (hx : x ∈ sphere (0 : E) 1) (hy : y ∈ sphere (0 : E) 1) :
    ∃ (θ : ℝ) (w : E), θ ∈ Icc 0 Real.pi ∧ ‖w‖ = 1 ∧ ⟪x, w⟫ = 0 ∧
      Real.cos θ • x + Real.sin θ • w = y ∧ θ ≤ (Real.pi / 2) * dist x y := by
  have hnx : ‖x‖ = 1 := by simpa using hx
  have hny : ‖y‖ = 1 := by simpa using hy
  set c := ⟪x, y⟫; set θ := Real.arccos c
  have hc_mem : c ∈ Icc (-1 : ℝ) 1 :=
    abs_le.mp (by simpa [c, hnx, hny] using abs_real_inner_le_norm x y)
  have hθ_mem : θ ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩
  have hcos : Real.cos θ = c := Real.cos_arccos hc_mem.1 hc_mem.2
  have hsin_nonneg : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ_mem.1 hθ_mem.2
  have hdist_eq : dist x y = 2 * Real.sin (θ / 2) := by
    have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at this
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hsq : dist x y ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, hnx, hny]
      change 1 ^ 2 - 2 * c + 1 ^ 2 = _; rw [← hcos, hcos2]; ring
    have hs2 : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hθ_mem.1]) (by linarith [hθ_mem.2, Real.pi_pos])
    nlinarith [dist_nonneg (x := x) (y := y)]
  have hθ_le : θ ≤ (Real.pi / 2) * dist x y := by
    have hj := Real.mul_le_sin (x := θ / 2) (by linarith [hθ_mem.1]) (by linarith [hθ_mem.2])
    rw [hdist_eq]; field_simp [Real.pi_pos.ne'] at hj ⊢; linarith
  have hnyx : ‖y - c • x‖ ^ 2 = Real.sin θ ^ 2 := by
    rw [norm_sub_sq_real, hny, norm_smul, Real.norm_eq_abs, hnx, mul_one, sq_abs,
      real_inner_smul_right, real_inner_comm x y]
    have hp := Real.sin_sq_add_cos_sq θ; rw [hcos] at hp
    change 1 ^ 2 - 2 * (c * c) + c ^ 2 = _; linarith
  by_cases hsin0 : Real.sin θ = 0
  · obtain ⟨w, hw1, hxw⟩ := exists_unit_orthogonal h2 (x := x)
    rw [hsin0, zero_pow two_ne_zero] at hnyx
    exact ⟨θ, w, hθ_mem, hw1, hxw, by
      rw [hcos, hsin0, zero_smul, add_zero,
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnyx))], hθ_le⟩
  · have hsin_pos : 0 < Real.sin θ := lt_of_le_of_ne hsin_nonneg (Ne.symm hsin0)
    refine ⟨θ, (Real.sin θ)⁻¹ • (y - c • x), hθ_mem, ?_, ?_, ?_, hθ_le⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsin_pos,
        show ‖y - c • x‖ = Real.sin θ by nlinarith [norm_nonneg (y - c • x)],
        inv_mul_cancel₀ hsin_pos.ne']
    · simp only [real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hnx]
      change (Real.sin θ)⁻¹ * (c - c * 1 ^ 2) = 0; ring
    · rw [hcos, smul_inv_smul₀ hsin_pos.ne', add_sub_cancel]

/-- **Great-circle Lipschitz bound on the unit sphere.** If `v` has Fréchet derivative `dv x`
within `sphere (0 : E) 1` with `‖dv x‖ ≤ L` (`0 ≤ L`) everywhere on `sphere (0 : E) 1` and
`2 ≤ Module.finrank ℝ E`, then `v` is `(Real.pi / 2 * L)`-Lipschitz on `sphere (0 : E) 1`. -/
theorem lipschitzOnWith_sphere_of_hasFDerivWithinAt_bound (h2 : 2 ≤ Module.finrank ℝ E)
    {v : E → ℝ} {dv : E → (E →L[ℝ] ℝ)} {L : ℝ} (hL : 0 ≤ L)
    (hfd : ∀ x ∈ sphere (0 : E) 1, HasFDerivWithinAt v (dv x) (sphere (0 : E) 1) x)
    (hbound : ∀ x ∈ sphere (0 : E) 1, ‖dv x‖ ≤ L) :
    LipschitzOnWith (Real.pi / 2 * L).toNNReal v (sphere (0 : E) 1) := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
  obtain ⟨θ, w, hθ_mem, hw1, hxw, hγθ, hθ_le⟩ := exists_greatCircle_arc h2 hx hy
  let γ : ℝ → E := fun t ↦ Real.cos t • x + Real.sin t • w
  have hnx : ‖x‖ = 1 := by simpa using hx
  have hnorm_lin (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : ‖a • x + b • w‖ = 1 := by
    have hsq : ‖a • x + b • w‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        hnx, hw1, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
        hxw, mul_zero, mul_zero, mul_zero, add_zero]; exact hab
    nlinarith [norm_nonneg (a • x + b • w)]
  have hγ_mem (t : ℝ) : γ t ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm]; exact hnorm_lin _ _ (Real.cos_sq_add_sin_sq t)
  have hcomp (t : ℝ) : HasDerivAt (v ∘ γ) (dv (γ t) (-(Real.sin t) • x + Real.cos t • w)) t :=
    (hfd (γ t) (hγ_mem t)).comp_hasDerivAt t
      (((Real.hasDerivAt_cos t).smul_const x).add ((Real.hasDerivAt_sin t).smul_const w))
      (Eventually.of_forall hγ_mem)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hcomp t).hasDerivWithinAt)
    (fun t _ ↦ ((dv (γ t)).le_opNorm _).trans <| by
      rw [hnorm_lin _ _ (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq t), mul_one]
      exact hbound _ (hγ_mem t))
    (convex_Icc 0 θ) ⟨le_rfl, hθ_mem.1⟩ ⟨hθ_mem.1, le_rfl⟩
  rw [Function.comp_apply, Function.comp_apply, show γ 0 = x by simp [γ],
    show γ θ = y by simp [γ, hγθ], Real.norm_eq_abs, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg hθ_mem.1] at hmvt
  rw [Real.dist_eq, abs_sub_comm,
    Real.coe_toNNReal _ (mul_nonneg (div_nonneg Real.pi_pos.le two_pos.le) hL)]
  calc |v y - v x| ≤ L * θ := hmvt
    _ ≤ L * ((Real.pi / 2) * dist x y) := mul_le_mul_of_nonneg_left hθ_le hL
    _ = Real.pi / 2 * L * dist x y := by ring

end GreatCircle

/-! ### Part 2: `C^{1,β} → C^{1,α}` Interpolation, Normal-Graph Convergence, and Ball Graphs -/

section HolderInterpolation

/-- **Hölder interpolation convergence (`C^{1,β} → C^{1,α}`).** If `0 < β`, `(v h, dv h)` is
uniformly bounded in `PaperLib.Geometry.MeasureTheory.c1HolderNormOn M · · β`, and
`⨆ |v h| → 0` and `⨆ ‖dv h‖ → 0`, then `c1HolderNormOn M (v h) (dv h) α → 0` for every
`α ∈ (0, β)`. Proved under standard Lean axioms. -/
theorem tendsto_c1HolderNormOn_zero_of_c1Holder_bounded_of_tendsto_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set E} {β : ℝ} (hβ : 0 < β)
    {v : ℕ → E → ℝ} {dv : ℕ → E → (E →L[ℝ] ℝ)} {C : ℝ} (hC : 0 ≤ C)
    (hmem : ∀ h, MemC1HolderOn M β (v h) (dv h))
    (hbound : ∀ h, c1HolderNormOn M (v h) (dv h) β ≤ C)
    (hv0 : Tendsto (fun h ↦ ⨆ x : M, |v h x|) atTop (𝓝 0))
    (hdv0 : Tendsto (fun h ↦ ⨆ x : M, ‖dv h x‖) atTop (𝓝 0))
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) β) :
    Tendsto (fun h ↦ c1HolderNormOn M (v h) (dv h) α) atTop (𝓝 0) := by
  set θ := α / β
  have hθ_pos : 0 < θ := div_pos hα.1 hβ
  have hθ_lt : θ < 1 := (div_lt_one hβ).mpr hα.2
  have h1m : 0 < 1 - θ := sub_pos.mpr hθ_lt
  have hβθ : β * θ = α := mul_div_cancel₀ α hβ.ne'
  have hhold0 : Tendsto (fun h ↦
      ⨆ p : M × M, ‖dv h p.1 - dv h p.2‖ / dist (p.1 : E) (p.2 : E) ^ α) atTop (𝓝 0) := by
    refine squeeze_zero
      (g := fun h ↦ (2 * ⨆ x : M, ‖dv h x‖) ^ (1 - θ) * C ^ θ)
      (fun _ ↦ Real.iSup_nonneg fun _ ↦
        div_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _)) (fun h ↦ ?_) ?_
    · set D := ⨆ x : M, ‖dv h x‖
      have hD0 : 0 ≤ D := Real.iSup_nonneg fun _ ↦ norm_nonneg _
      refine Real.iSup_le (fun ⟨x, y⟩ ↦ ?_) (mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg hC _))
      by_cases hxy : (x : E) = y
      · simp only [hxy, sub_self, norm_zero, zero_div]
        exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hC _)
      have hd : 0 < dist (x : E) (y : E) := dist_pos.mpr hxy
      refine (div_le_iff₀ (Real.rpow_pos_of_pos hd α)).mpr ?_
      set a := ‖dv h x - dv h y‖
      rcases eq_or_lt_of_le (norm_nonneg (dv h x - dv h y)) with ha0 | ha_pos
      · rw [show a = 0 from ha0.symm]; positivity
      have ha_D : a ≤ 2 * D := (norm_sub_le _ _).trans <| by
        linarith [le_ciSup (hmem h).bddAbove_norm_fderiv x,
          le_ciSup (hmem h).bddAbove_norm_fderiv y]
      have ha_C : a ≤ C * dist (x : E) (y : E) ^ β :=
        ((hmem h).norm_fderiv_sub_le_c1HolderNormOn hβ x.2 y.2).trans
          (mul_le_mul_of_nonneg_right (hbound h) (Real.rpow_nonneg dist_nonneg _))
      calc a = a ^ (1 - θ) * a ^ θ := by
            rw [← Real.rpow_add ha_pos, sub_add_cancel, Real.rpow_one]
        _ ≤ (2 * D) ^ (1 - θ) * (C * dist (x : E) (y : E) ^ β) ^ θ :=
            mul_le_mul (Real.rpow_le_rpow ha_pos.le ha_D h1m.le)
              (Real.rpow_le_rpow ha_pos.le ha_C hθ_pos.le) (Real.rpow_nonneg ha_pos.le _)
              (Real.rpow_nonneg (by linarith) _)
        _ = (2 * D) ^ (1 - θ) * C ^ θ * dist (x : E) (y : E) ^ α := by
            rw [Real.mul_rpow hC (Real.rpow_nonneg dist_nonneg _), ← Real.rpow_mul dist_nonneg,
              hβθ, mul_assoc]
    · have h1 := ((Real.continuous_rpow_const h1m.le).tendsto 0).comp
        (by simpa using hdv0.const_mul (2 : ℝ))
      simpa [Real.zero_rpow h1m.ne'] using h1.mul_const (C ^ θ)
  simpa [c1HolderNormOn_def] using (hv0.add hdv0).add hhold0

private lemma sphere_deriv_bound_of_c1Holder
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r β C t : ℝ} (hr : 0 < r) (hβ : 0 < β) (hC : 0 ≤ C) (ht : 0 < t)
    {v : E → ℝ} {dv : E → (E →L[ℝ] ℝ)}
    (hmem : MemC1HolderOn (sphere (0 : E) r) β v dv)
    (hbound : c1HolderNormOn (sphere (0 : E) r) v dv β ≤ C)
    (htan : ∀ x ∈ sphere (0 : E) r, dv x x = 0)
    {x w : E} (hx : x ∈ sphere (0 : E) r) (hw1 : ‖w‖ = 1) (hxw : ⟪x, w⟫ = 0) :
    |dv x w| ≤ 2 * (⨆ y : sphere (0 : E) r, |v y|) / (t * r) +
      C * ((r * t) ^ β + t) := by
  have hnx : ‖x‖ = r := by simpa using hx
  set M := ⨆ y : sphere (0 : E) r, |v y|
  let γ : ℝ → E := fun s ↦ Real.cos s • x + Real.sin s • (r • w)
  have hnorm_lin (c₁ c₂ : ℝ) (h12 : c₁ ^ 2 + c₂ ^ 2 = 1) : ‖c₁ • x + c₂ • (r • w)‖ = r := by
    have hsq : ‖c₁ • x + c₂ • (r • w)‖ ^ 2 = r ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr, hnx, hw1, mul_one,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hxw]
      nlinarith [sq_abs c₁, sq_abs c₂]
    nlinarith [norm_nonneg (c₁ • x + c₂ • (r • w))]
  have hγ_mem (s : ℝ) : γ s ∈ sphere (0 : E) r := by
    rw [mem_sphere_zero_iff_norm]; exact hnorm_lin _ _ (Real.cos_sq_add_sin_sq s)
  have hγ_deriv (s : ℝ) : HasDerivAt γ (-(Real.sin s) • x + Real.cos s • (r • w)) s :=
    ((Real.hasDerivAt_cos s).smul_const x).add ((Real.hasDerivAt_sin s).smul_const (r • w))
  have hγ'_norm (s : ℝ) : ‖-(Real.sin s) • x + Real.cos s • (r • w)‖ = r :=
    hnorm_lin _ _ (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq s)
  let g : ℝ → ℝ := fun s ↦ v (γ s) - s * dv x (r • w)
  have hg_deriv (s : ℝ) :
      HasDerivAt g (dv (γ s) (-(Real.sin s) • x + Real.cos s • (r • w)) - dv x (r • w)) s := by
    have h1 :=
      (hmem.1 (γ s) (hγ_mem s)).comp_hasDerivAt s (hγ_deriv s) (Eventually.of_forall hγ_mem)
    have h2 : HasDerivAt (fun s : ℝ ↦ s * dv x (r • w)) (dv x (r • w)) s := by
      simpa using (hasDerivAt_id s).mul_const (dv x (r • w))
    exact h1.sub h2
  have hdg_le (s : ℝ) (hs : s ∈ Icc 0 t) :
      ‖dv (γ s) (-(Real.sin s) • x + Real.cos s • (r • w)) - dv x (r • w)‖ ≤
        C * r * ((r * t) ^ β + t) := by
    have hdist : dist (γ s) x ≤ r * t := by
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u _ ↦ (hγ_deriv u).hasDerivWithinAt) (fun u _ ↦ le_of_eq (hγ'_norm u))
        (convex_Icc 0 s) ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩
      rw [show γ 0 = x by simp [γ], Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hm
      rw [dist_eq_norm]; exact hm.trans (mul_le_mul_of_nonneg_left hs.2 hr.le)
    have hcos : |Real.cos s - 1| ≤ t := by
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.cos)
        (fun u _ ↦ (Real.hasDerivAt_cos u).hasDerivWithinAt)
        (fun u _ ↦ by simpa using Real.abs_sin_le_one u)
        (convex_Icc 0 s) ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩
      rw [Real.cos_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hm
      exact hm.trans (by linarith [hs.2])
    have hsplit : dv (γ s) (-(Real.sin s) • x + Real.cos s • (r • w)) - dv x (r • w) =
        (dv (γ s) - dv x) (-(Real.sin s) • x + Real.cos s • (r • w)) +
          (Real.cos s - 1) * dv x (r • w) := by
      simp only [sub_apply, map_add, map_smul, htan x hx, smul_eq_mul]; ring
    rw [hsplit, Real.norm_eq_abs]
    have ht1 : |(dv (γ s) - dv x) (-(Real.sin s) • x + Real.cos s • (r • w))| ≤
        C * (r * t) ^ β * r := calc
      |(dv (γ s) - dv x) (-(Real.sin s) • x + Real.cos s • (r • w))|
          ≤ ‖dv (γ s) - dv x‖ * ‖-(Real.sin s) • x + Real.cos s • (r • w)‖ :=
            (dv (γ s) - dv x).le_opNorm _
      _ ≤ (C * dist (γ s) x ^ β) * r := by
            rw [hγ'_norm s]
            exact mul_le_mul_of_nonneg_right
              ((hmem.norm_fderiv_sub_le_c1HolderNormOn hβ (hγ_mem s) hx).trans
                (mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg dist_nonneg _))) hr.le
      _ ≤ (C * (r * t) ^ β) * r := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist hβ.le) hC) hr.le
    have ht2 : |(Real.cos s - 1) * dv x (r • w)| ≤ t * (C * r) := by
      rw [abs_mul]
      have hdv_rw : |dv x (r • w)| ≤ C * r := calc
        |dv x (r • w)| ≤ ‖dv x‖ * ‖r • w‖ := (dv x).le_opNorm _
        _ ≤ C * r := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hw1, mul_one]
            exact mul_le_mul_of_nonneg_right
              ((hmem.norm_fderiv_le_c1HolderNormOn hx).trans hbound) hr.le
      exact mul_le_mul hcos hdv_rw (abs_nonneg _) ht.le
    exact (abs_add_le _ _).trans (by linarith)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hg_deriv s).hasDerivWithinAt) hdg_le (convex_Icc 0 t)
    ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.le] at hmvt
  have hv1 : |v (γ t)| ≤ M := le_ciSup hmem.bddAbove_abs ⟨γ t, hγ_mem t⟩
  have hv2 : |v x| ≤ M := le_ciSup hmem.bddAbove_abs ⟨x, hx⟩
  have hgt : g t - g 0 = v (γ t) - v x - (t * r) * dv x w := by
    simp only [g, zero_mul, sub_zero, show γ 0 = x by simp [γ], map_smul, smul_eq_mul]; ring
  rw [hgt] at hmvt
  have htr_le : |dv x w| * (t * r) ≤ 2 * M + C * r * ((r * t) ^ β + t) * t := by
    have h1 := abs_sub_abs_le_abs_sub ((t * r) * dv x w) (v (γ t) - v x)
    rw [abs_sub_comm ((t * r) * dv x w) (v (γ t) - v x), abs_mul,
      abs_of_pos (mul_pos ht hr)] at h1
    linarith [abs_sub (v (γ t)) (v x)]
  calc |dv x w| ≤ (2 * M + C * r * ((r * t) ^ β + t) * t) / (t * r) :=
        (le_div_iff₀ (mul_pos ht hr)).mpr htr_le
    _ = 2 * M / (t * r) + C * ((r * t) ^ β + t) := by field_simp [ht.ne', hr.ne']

/-- **`C^{1,β} → C^{1,α}` convergence on Euclidean spheres** (proved under standard Lean axioms).
If `r > 0`, `β > 0`, `(v h, dv h)` is uniformly bounded in `C^{1,β}(S_r)` with radial-annihilating
tangential derivatives `dv h x x = 0`, and `⨆ |v h| → 0`, then `⨆ ‖dv h‖ → 0` by great-circle
Taylor expansion, hence `c1HolderNormOn (sphere 0 r) (v h) (dv h) α → 0` for every
`α ∈ (0, β)`. -/
theorem tendsto_c1HolderNormOn_zero_of_c1Holder_bounded
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r β : ℝ} (hr : 0 < r) (hβ : 0 < β)
    {v : ℕ → E → ℝ} {dv : ℕ → E → (E →L[ℝ] ℝ)} {C : ℝ} (hC : 0 ≤ C)
    (hmem : ∀ h, MemC1HolderOn (sphere (0 : E) r) β (v h) (dv h))
    (hbound : ∀ h, c1HolderNormOn (sphere (0 : E) r) (v h) (dv h) β ≤ C)
    (htan : ∀ h, ∀ x ∈ sphere (0 : E) r, dv h x x = 0)
    (hv0 : Tendsto (fun h ↦ ⨆ x : sphere (0 : E) r, |v h x|) atTop (𝓝 0))
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) β) :
    Tendsto (fun h ↦ c1HolderNormOn (sphere (0 : E) r) (v h) (dv h) α) atTop (𝓝 0) := by
  have hdv0 : Tendsto (fun h ↦ ⨆ x : sphere (0 : E) r, ‖dv h x‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    set a := ε / (4 * (C + 1)); have ha : 0 < a := div_pos hε (by positivity)
    set t := min a (a ^ (1 / β) / r)
    have ht : 0 < t := lt_min ha (div_pos (Real.rpow_pos_of_pos ha _) hr)
    have hCterm : C * ((r * t) ^ β + t) < ε / 2 := by
      have hrt_le : r * t ≤ a ^ (1 / β) :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le).trans_eq (mul_div_cancel₀ _ hr.ne')
      have hrt : (r * t) ^ β ≤ a := calc
        (r * t) ^ β ≤ (a ^ (1 / β)) ^ β := Real.rpow_le_rpow (mul_nonneg hr.le ht.le) hrt_le hβ.le
        _ = a := by rw [← Real.rpow_mul ha.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
      have hsum : C * ((r * t) ^ β + t) ≤ C * (2 * a) :=
        mul_le_mul_of_nonneg_left (by linarith [min_le_left a (a ^ (1 / β) / r)]) hC
      have heq : (C + 1) * (2 * a) = ε / 2 := by
        dsimp [a]; field_simp [(by positivity : C + 1 ≠ 0)]; ring
      nlinarith
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hv0) (t * r * (ε / 2) / 2) (by positivity)
    refine ⟨N, fun h hh ↦ ?_⟩
    set Mh := ⨆ x : sphere (0 : E) r, |v h x|
    have hMh0 : 0 ≤ Mh := Real.iSup_nonneg fun _ ↦ abs_nonneg _
    have hMh_lt : 2 * Mh / (t * r) < ε / 2 := by
      have h1 := hN h hh; rw [Real.dist_eq, sub_zero, abs_of_nonneg hMh0] at h1
      rw [div_lt_iff₀ (mul_pos ht hr)]; linarith
    have hsup_le : (⨆ x : sphere (0 : E) r, ‖dv h x‖) ≤
        2 * Mh / (t * r) + C * ((r * t) ^ β + t) := by
      refine Real.iSup_le (fun ⟨x, hx⟩ ↦ ?_) (by positivity)
      have hnx : ‖x‖ = r := by simpa using hx
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
      set u := r⁻¹ • x
      have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, abs_of_pos hr, inv_mul_cancel₀ hr.ne', hnx]
      set w₀ := z - ⟪z, u⟫ • u
      have hxw₀ : ⟪x, w₀⟫ = 0 := by
        rw [show x = r • u by simp [u, smul_inv_smul₀ hr.ne']]
        simp only [w₀, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hu1, real_inner_comm u z]; ring
      have hdv_z : dv h x z = dv h x w₀ := by
        conv_lhs => rw [show z = (⟪z, u⟫ * r⁻¹) • x + w₀ by simp [w₀, u, smul_smul]]
        rw [map_add, map_smul, htan h x hx, smul_zero, zero_add]
      have hnw₀ : ‖w₀‖ ≤ ‖z‖ := by
        have horth : ⟪⟪z, u⟫ • u, w₀⟫ = 0 := by
          rw [real_inner_smul_left, show u = r⁻¹ • x by rfl, real_inner_smul_left, hxw₀, mul_zero,
            mul_zero]
        have hpyth : ‖z‖ ^ 2 = ⟪z, u⟫ ^ 2 + ‖w₀‖ ^ 2 := by
          conv_lhs => rw [show z = ⟪z, u⟫ • u + w₀ by simp [w₀]]
          rw [norm_add_sq_real, horth, norm_smul, Real.norm_eq_abs, hu1, mul_one, sq_abs]; ring
        nlinarith [sq_nonneg ⟪z, u⟫, norm_nonneg w₀, norm_nonneg z]
      rw [hdv_z]
      by_cases hw0 : w₀ = 0
      · simp only [hw0, map_zero, norm_zero]; positivity
      set w := ‖w₀‖⁻¹ • w₀
      have hw1 : ‖w‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
      have hstep := sphere_deriv_bound_of_c1Holder hr hβ hC ht (hmem h) (hbound h) (htan h) hx
        hw1 (by rw [real_inner_smul_right, hxw₀, mul_zero])
      rw [show w₀ = ‖w₀‖ • w by dsimp [w]; rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hw0)],
        map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg w₀)]
      exact (mul_le_mul hnw₀ hstep (abs_nonneg _) (norm_nonneg z)).trans_eq (mul_comm _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)]
    linarith
  exact tendsto_c1HolderNormOn_zero_of_c1Holder_bounded_of_tendsto_deriv
    hβ hC hmem hbound hv0 hdv0 hα

end HolderInterpolation

section NormalGraphConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Normal-graph `C^{1,β}` convergence (`0 < β`) and `C^{1,α}` convergence (`0 < α < β`) of a
sequence `E_seq` toward a set `E₀` along `TauCeti.outerNormal volume ⊤ E₀`. -/
@[expose]
def HasNormalGraphC1HolderConvergence (β : ℝ) (E₀ : Set E) (E_seq : ℕ → Set E) : Prop :=
  0 < β ∧
  ∃ (h₀ : ℕ) (δ : ℝ) (v : ℕ → E → ℝ) (dv : ℕ → E → (E →L[ℝ] ℝ)),
    0 < δ ∧
    (∀ h ≥ h₀, MemC1HolderOn (frontier E₀) β (v h) (dv h) ∧
      ∀ x ∈ frontier E₀, |v h x| < δ) ∧
    (∀ h ≥ h₀,
      frontier (essentialInterior volume (E_seq h)) =
        {x + v h x • outerNormal volume ⊤ E₀ x | x ∈ frontier E₀} ∧
      {y ∈ E₀ | δ ≤ Metric.infDist y (frontier E₀)} ⊆ essentialInterior volume (E_seq h) ∧
      Disjoint {y ∈ E₀ᶜ | δ ≤ Metric.infDist y (frontier E₀)}
        (essentialInterior volume (E_seq h)) ∧
      (frontier E₀ = ∅ → essentialInterior volume (E_seq h) = E₀) ∧
      ∀ x ∈ frontier E₀, ∀ s ∈ Ioo (-δ) δ,
        x + s • outerNormal volume ⊤ E₀ x ∈ essentialInterior volume (E_seq h) ↔
          s < v h x) ∧
    ∀ α ∈ Ioo (0 : ℝ) β,
      Tendsto (fun h ↦ c1HolderNormOn (frontier E₀) (v h) (dv h) α) atTop (𝓝 0)

/-- Unfolding definition of
`PaperLib.Geometry.MeasureTheory.HasNormalGraphC1HolderConvergence`. -/
theorem hasNormalGraphC1HolderConvergence_def (β : ℝ) (E₀ : Set E) (E_seq : ℕ → Set E) :
    HasNormalGraphC1HolderConvergence β E₀ E_seq =
      (0 < β ∧
      ∃ (h₀ : ℕ) (δ : ℝ) (v : ℕ → E → ℝ) (dv : ℕ → E → (E →L[ℝ] ℝ)),
        0 < δ ∧
        (∀ h ≥ h₀, MemC1HolderOn (frontier E₀) β (v h) (dv h) ∧
          ∀ x ∈ frontier E₀, |v h x| < δ) ∧
        (∀ h ≥ h₀,
          frontier (essentialInterior volume (E_seq h)) =
            {x + v h x • outerNormal volume ⊤ E₀ x | x ∈ frontier E₀} ∧
          {y ∈ E₀ | δ ≤ Metric.infDist y (frontier E₀)} ⊆ essentialInterior volume (E_seq h) ∧
          Disjoint {y ∈ E₀ᶜ | δ ≤ Metric.infDist y (frontier E₀)}
            (essentialInterior volume (E_seq h)) ∧
          (frontier E₀ = ∅ → essentialInterior volume (E_seq h) = E₀) ∧
          ∀ x ∈ frontier E₀, ∀ s ∈ Ioo (-δ) δ,
            x + s • outerNormal volume ⊤ E₀ x ∈ essentialInterior volume (E_seq h) ↔
              s < v h x) ∧
        ∀ α ∈ Ioo (0 : ℝ) β,
          Tendsto (fun h ↦ c1HolderNormOn (frontier E₀) (v h) (dv h) α) atTop (𝓝 0)) := rfl

/-- Equational characterization of
`PaperLib.Geometry.MeasureTheory.HasNormalGraphC1HolderConvergence`. -/
theorem hasNormalGraphC1HolderConvergence_iff {β : ℝ} {E₀ : Set E} {E_seq : ℕ → Set E} :
    HasNormalGraphC1HolderConvergence β E₀ E_seq ↔
      0 < β ∧
      ∃ (h₀ : ℕ) (δ : ℝ) (v : ℕ → E → ℝ) (dv : ℕ → E → (E →L[ℝ] ℝ)),
        0 < δ ∧
        (∀ h ≥ h₀, MemC1HolderOn (frontier E₀) β (v h) (dv h) ∧
          ∀ x ∈ frontier E₀, |v h x| < δ) ∧
        (∀ h ≥ h₀,
          frontier (essentialInterior volume (E_seq h)) =
            {x + v h x • outerNormal volume ⊤ E₀ x | x ∈ frontier E₀} ∧
          {y ∈ E₀ | δ ≤ Metric.infDist y (frontier E₀)} ⊆ essentialInterior volume (E_seq h) ∧
          Disjoint {y ∈ E₀ᶜ | δ ≤ Metric.infDist y (frontier E₀)}
            (essentialInterior volume (E_seq h)) ∧
          (frontier E₀ = ∅ → essentialInterior volume (E_seq h) = E₀) ∧
          ∀ x ∈ frontier E₀, ∀ s ∈ Ioo (-δ) δ,
            x + s • outerNormal volume ⊤ E₀ x ∈ essentialInterior volume (E_seq h) ↔
              s < v h x) ∧
        ∀ α ∈ Ioo (0 : ℝ) β,
          Tendsto (fun h ↦ c1HolderNormOn (frontier E₀) (v h) (dv h) α) atTop (𝓝 0) := Iff.rfl

/-- Positivity of the Hölder exponent `β` in
`PaperLib.Geometry.MeasureTheory.HasNormalGraphC1HolderConvergence`. -/
theorem HasNormalGraphC1HolderConvergence.pos {β : ℝ} {E₀ : Set E} {E_seq : ℕ → Set E}
    (h : HasNormalGraphC1HolderConvergence β E₀ E_seq) : 0 < β :=
  h.1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma infDist_sphere_zero_aux [Nontrivial E] {r : ℝ} (hr : 0 < r) (y : E) :
    Metric.infDist y (sphere (0 : E) r) = |‖y‖ - r| := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have hne : (sphere (0 : E) r).Nonempty := ⟨(r / ‖e‖) • e, by
    simp [norm_smul, abs_of_pos hr, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr he)]⟩
  refine le_antisymm ?_ ((Metric.le_infDist hne).mpr fun x hx ↦ ?_)
  · by_cases hy : y = 0
    · obtain ⟨x₀, hx₀⟩ := hne
      calc Metric.infDist y (sphere (0 : E) r) ≤ dist y x₀ := Metric.infDist_le_dist_of_mem hx₀
        _ = |‖y‖ - r| := by
          rw [hy, dist_zero_left, norm_zero, zero_sub, abs_neg, abs_of_pos hr]
          simpa using hx₀
    · set x₀ := (r / ‖y‖) • y
      have hx₀ : x₀ ∈ sphere (0 : E) r := by
        simp [x₀, norm_smul, abs_of_pos hr, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy)]
      calc Metric.infDist y (sphere (0 : E) r) ≤ dist y x₀ := Metric.infDist_le_dist_of_mem hx₀
        _ = |‖y‖ - r| := by
          rw [dist_eq_norm, show y - x₀ = (1 - r / ‖y‖) • y by simp [x₀, sub_smul],
            norm_smul, Real.norm_eq_abs, ← abs_of_pos (norm_pos_iff.mpr hy), ← abs_mul]
          congr 1; field_simp [norm_ne_zero_iff.mpr hy]
          rw [abs_of_nonneg (norm_nonneg y)]; ring
  · rw [dist_eq_norm, ← show ‖x‖ = r by simpa using hx]; exact abs_norm_sub_norm_le y x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma ball_starShaped_scaling_aux {r β : ℝ} (hr : 0 < r) {h₀ : ℕ}
    {v : ℕ → E → ℝ} {dv : ℕ → E → (E →L[ℝ] ℝ)}
    (hreg : ∀ h ≥ h₀, MemC1HolderOn (sphere (0 : E) r) β (v h) (dv h))
    (hnorm : ∀ α ∈ Ioo (0 : ℝ) β,
      Tendsto (fun h ↦ c1HolderNormOn (sphere (0 : E) r) (v h) (dv h) α) atTop (𝓝 0)) :
    (∀ h ≥ h₀, MemC1HolderOn (sphere (0 : E) 1) β
      (fun u ↦ r⁻¹ * v h (r • u)) (fun u ↦ dv h (r • u))) ∧
    ∀ α ∈ Ioo (0 : ℝ) β,
      Tendsto (fun h ↦ c1HolderNormOn (sphere (0 : E) 1)
        (fun u ↦ r⁻¹ * v h (r • u)) (fun u ↦ dv h (r • u)) α) atTop (𝓝 0) := by
  have hru_mem {u : E} (hu : u ∈ sphere (0 : E) 1) : r • u ∈ sphere (0 : E) r := by
    simp [norm_smul, abs_of_pos hr, show ‖u‖ = 1 by simpa using hu]
  refine ⟨fun h hh ↦ ?_, fun α hα ↦ ?_⟩
  · obtain ⟨hfd, C, hC0, hCbd, hCH⟩ := hreg h hh
    refine ⟨fun u hu ↦ ?_, max (r⁻¹ * C) (max C (C * r ^ β)), by positivity,
      fun u hu ↦ ⟨?_, ?_⟩, fun u hu u' hu' ↦ ?_⟩
    · have hsc : HasFDerivWithinAt (fun z : E ↦ r • z) (r • ContinuousLinearMap.id ℝ E)
          (sphere (0 : E) 1) u := (hasFDerivAt_id u).const_smul r |>.hasFDerivWithinAt
      have hsm := ((hfd (r • u) (hru_mem hu)).comp u hsc (fun _ hz ↦ hru_mem hz)).const_mul r⁻¹
      have hL : r⁻¹ • (dv h (r • u) ∘L (r • ContinuousLinearMap.id ℝ E)) = dv h (r • u) := by
        ext z; simp [inv_mul_cancel_left₀ hr.ne']
      rwa [hL] at hsm
    · calc |r⁻¹ * v h (r • u)| = r⁻¹ * |v h (r • u)| := by rw [abs_mul, abs_of_pos (inv_pos.mpr hr)]
        _ ≤ r⁻¹ * C := mul_le_mul_of_nonneg_left (hCbd _ (hru_mem hu)).1 (inv_nonneg.mpr hr.le)
        _ ≤ _ := le_max_left _ _
    · exact (hCbd _ (hru_mem hu)).2.trans ((le_max_left _ _).trans (le_max_right _ _))
    · calc ‖dv h (r • u) - dv h (r • u')‖ ≤ C * dist (r • u) (r • u') ^ β :=
            hCH _ (hru_mem hu) _ (hru_mem hu')
        _ = C * r ^ β * dist u u' ^ β := by
            rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
              Real.mul_rpow hr.le (norm_nonneg _), ← dist_eq_norm, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg dist_nonneg _)
  · set K := max r⁻¹ (max 1 (r ^ α))
    have hK : 0 ≤ K := le_trans zero_le_one ((le_max_left _ _).trans (le_max_right _ _))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ c1HolderNormOn_nonneg _ _ _ _)
      (Filter.eventually_atTop.mpr ⟨h₀, fun h hh ↦ ?_⟩) (by simpa using (hnorm α hα).const_mul K)
    have h1' : (⨆ u : sphere (0 : E) 1, |r⁻¹ * v h (r • u)|) ≤
        K * (⨆ x : sphere (0 : E) r, |v h x|) := by
      refine Real.iSup_le (fun ⟨u, hu⟩ ↦ ?_) (mul_nonneg hK (Real.iSup_nonneg fun _ ↦ abs_nonneg _))
      rw [abs_mul, abs_of_pos (inv_pos.mpr hr)]
      exact mul_le_mul (le_max_left _ _)
        (le_ciSup (hreg h hh).bddAbove_abs ⟨r • u, hru_mem hu⟩) (abs_nonneg _) hK
    have h2' : (⨆ u : sphere (0 : E) 1, ‖dv h (r • u)‖) ≤
        K * (⨆ x : sphere (0 : E) r, ‖dv h x‖) := by
      refine Real.iSup_le (fun ⟨u, hu⟩ ↦ ?_)
        (mul_nonneg hK (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
      calc ‖dv h (r • u)‖ = 1 * ‖dv h (r • u)‖ := (one_mul _).symm
        _ ≤ K * (⨆ x : sphere (0 : E) r, ‖dv h x‖) := mul_le_mul
          ((le_max_left _ _).trans (le_max_right _ _))
          (le_ciSup (hreg h hh).bddAbove_norm_fderiv ⟨r • u, hru_mem hu⟩) (norm_nonneg _) hK
    have h3' : (⨆ p : sphere (0 : E) 1 × sphere (0 : E) 1,
          ‖dv h (r • (p.1 : E)) - dv h (r • (p.2 : E))‖ / dist (p.1 : E) (p.2 : E) ^ α) ≤
        K * (⨆ p : sphere (0 : E) r × sphere (0 : E) r,
          ‖dv h p.1 - dv h p.2‖ / dist (p.1 : E) (p.2 : E) ^ α) := by
      have hnn : 0 ≤ K * (⨆ p : sphere (0 : E) r × sphere (0 : E) r,
          ‖dv h p.1 - dv h p.2‖ / dist (p.1 : E) (p.2 : E) ^ α) :=
        mul_nonneg hK (Real.iSup_nonneg fun _ ↦
          div_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _))
      refine Real.iSup_le (fun ⟨⟨u, hu⟩, ⟨u', hu'⟩⟩ ↦ ?_) hnn
      by_cases huu : u = u'
      · simp only [huu, sub_self, norm_zero, zero_div]; exact hnn
      have hdist : dist (r • u) (r • u') = r * dist u u' := by
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr, dist_eq_norm]
      have hval : ‖dv h (r • u) - dv h (r • u')‖ / dist u u' ^ α =
          r ^ α * (‖dv h (r • u) - dv h (r • u')‖ / dist (r • u) (r • u') ^ α) := by
        rw [hdist, Real.mul_rpow hr.le dist_nonneg]
        field_simp
          [(Real.rpow_pos_of_pos hr α).ne', (Real.rpow_pos_of_pos (dist_pos.mpr huu) α).ne']
      rw [hval]
      exact mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
        (le_ciSup ((hreg h hh).bddAbove_holderQuot_of_le hα.2.le isBounded_sphere)
          (⟨r • u, hru_mem hu⟩, ⟨r • u', hru_mem hu'⟩))
        (div_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _)) hK
    rw [c1HolderNormOn_def, c1HolderNormOn_def]; linarith

/-- **Euclidean ball star-shaped specialization** (proved under standard Lean axioms). Under
`PaperLib.Geometry.MeasureTheory.HasNormalGraphC1HolderConvergence β (ball 0 r) E_seq` with
`2 ≤ finrank ℝ E`, `r > 0`, and null-measurable `E_seq h`, the sets
`essentialInterior volume (E_seq h)` are eventually open star-shaped radial graphs over `sphere 0 1`
with `C^{1,β}` profiles `ψ h` converging to `0` in `C^{1,α}` (`0 < α < β`) and with vanishing
Lipschitz constants on `sphere 0 1`. -/
theorem HasNormalGraphC1HolderConvergence.ball_starShaped
    (h2 : 2 ≤ Module.finrank ℝ E) {r β : ℝ} (hr : 0 < r) {E_seq : ℕ → Set E}
    (hmeas : ∀ h, NullMeasurableSet (E_seq h) volume)
    (hconv : HasNormalGraphC1HolderConvergence β (ball (0 : E) r) E_seq) :
    ∃ (h₁ : ℕ) (ψ : ℕ → E → ℝ) (dψ : ℕ → E → (E →L[ℝ] ℝ)),
      (∀ h ≥ h₁, MemC1HolderOn (sphere (0 : E) 1) β (ψ h) (dψ h) ∧
        ∀ u ∈ sphere (0 : E) 1, |ψ h u| < 1 / 2) ∧
      (∀ h ≥ h₁, frontier (essentialInterior volume (E_seq h)) =
        {(r * (1 + ψ h u)) • u | u ∈ sphere (0 : E) 1}) ∧
      (∀ h ≥ h₁, essentialInterior volume (E_seq h) =
        {y : E | ∃ t ∈ Ico (0 : ℝ) 1, ∃ u ∈ sphere (0 : E) 1,
          y = (t * r * (1 + ψ h u)) • u} ∧
        E_seq h =ᵐ[volume] essentialInterior volume (E_seq h)) ∧
      (∀ α ∈ Ioo (0 : ℝ) β,
        Tendsto (fun h ↦ c1HolderNormOn (sphere (0 : E) 1) (ψ h) (dψ h) α) atTop (𝓝 0)) ∧
      ∃ L : ℕ → ℝ≥0, Tendsto (fun h ↦ (L h : ℝ)) atTop (𝓝 0) ∧
        ∀ h ≥ h₁, LipschitzOnWith (L h) (ψ h) (sphere (0 : E) 1) := by
  have h1 : 1 ≤ Module.finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  obtain ⟨hβ, h₀, δ, v, dv, hδ, hreg, hgeom, hnorm⟩ := hconv
  rw [frontier_ball (0 : E) hr.ne'] at hreg hgeom hnorm
  let ψ : ℕ → E → ℝ := fun h u ↦ r⁻¹ * v h (r • u)
  let dψ : ℕ → E → (E →L[ℝ] ℝ) := fun h u ↦ dv h (r • u)
  have hru_mem {u : E} (hu : u ∈ sphere (0 : E) 1) : r • u ∈ sphere (0 : E) r := by
    simp [norm_smul, abs_of_pos hr, show ‖u‖ = 1 by simpa using hu]
  obtain ⟨hmem_ψ, hnorm_ψ⟩ :=
    ball_starShaped_scaling_aux hr (fun h hh ↦ (hreg h hh).1) hnorm
  set α₀ := β / 2
  have hα₀_mem : α₀ ∈ Ioo (0 : ℝ) β := ⟨half_pos hβ, half_lt_self hβ⟩
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hnorm α₀ hα₀_mem)) (r / 2) (by positivity)
  set h₁ := max h₀ N₁
  have hψ_lt (h : ℕ) (hh : h ≥ h₁) (u : E) (hu : u ∈ sphere (0 : E) 1) : |ψ h u| < 1 / 2 := by
    have hv_lt : |v h (r • u)| < r / 2 := by
      have h1' := hN₁ h (le_trans (le_max_right _ _) hh)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (c1HolderNormOn_nonneg _ _ _ _)] at h1'
      have hle := (hreg h (le_trans (le_max_left _ _) hh)).1.abs_le_c1HolderNormOn
        (α := α₀) (hru_mem hu)
      exact hle.trans_lt h1'
    rw [show |ψ h u| = r⁻¹ * |v h (r • u)| by rw [abs_mul, abs_of_pos (inv_pos.mpr hr)]]
    calc r⁻¹ * |v h (r • u)| < r⁻¹ * (r / 2) := mul_lt_mul_of_pos_left hv_lt (inv_pos.mpr hr)
      _ = 1 / 2 := by field_simp [hr.ne']
  refine ⟨h₁, ψ, dψ, fun h hh ↦ ⟨hmem_ψ h (le_trans (le_max_left _ _) hh), hψ_lt h hh⟩,
    fun h hh ↦ ?_, fun h hh ↦ ⟨?_, (essentialInterior_ae_eq (hmeas h)).symm⟩, hnorm_ψ, ?_⟩
  · have hh0 : h ≥ h₀ := le_trans (le_max_left _ _) hh
    rw [(hgeom h hh0).1]; ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨r⁻¹ • x, by simp [norm_smul, abs_of_pos hr, show ‖x‖ = r by simpa using hx,
        inv_mul_cancel₀ hr.ne'], ?_⟩
      rw [outerNormal_ball_eq_of_mem_sphere h1 hr hx, sub_zero]
      simp only [ψ, smul_inv_smul₀ hr.ne', mul_add, mul_one, mul_inv_cancel_left₀ hr.ne', smul_smul]
      rw [add_mul, mul_inv_cancel₀ hr.ne', add_smul, one_smul]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨r • u, hru_mem hu, ?_⟩
      rw [outerNormal_ball_eq_of_mem_sphere h1 hr (hru_mem hu), sub_zero, inv_smul_smul₀ hr.ne']
      simp only [ψ, mul_add, mul_one, mul_inv_cancel_left₀ hr.ne', add_smul]
  · have hh0 : h ≥ h₀ := le_trans (le_max_left _ _) hh
    obtain ⟨_, hin, hout, _, htube⟩ := hgeom h hh0
    obtain ⟨e, he⟩ := exists_ne (0 : E)
    set u₀ := ‖e‖⁻¹ • e; have hu₀ : u₀ ∈ sphere (0 : E) 1 := by simp [u₀, norm_smul, he]
    ext y
    have hrad (u : E) : r * (1 + ψ h u) = r + v h (r • u) := by
      simp [ψ, mul_add, mul_inv_cancel_left₀ hr.ne']
    have hrad_pos (u : E) (hu : u ∈ sphere (0 : E) 1) : 0 < r * (1 + ψ h u) :=
      mul_pos hr (by linarith [(abs_lt.mp (hψ_lt h hh u hu)).1])
    have hstar_iff : (∃ t ∈ Ico (0 : ℝ) 1, ∃ u ∈ sphere (0 : E) 1,
        y = (t * r * (1 + ψ h u)) • u) ↔ (y = 0 ∨ ‖y‖ < r * (1 + ψ h (‖y‖⁻¹ • y))) := by
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, u, hu, rfl⟩
        by_cases ht' : t = 0
        · left; simp [ht']
        · right
          have hpos : 0 < t * r * (1 + ψ h u) := by
            rw [mul_assoc]; exact mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht')) (hrad_pos u hu)
          have hnorm_y : ‖(t * r * (1 + ψ h u)) • u‖ = t * r * (1 + ψ h u) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, show ‖u‖ = 1 by simpa using hu,
              mul_one]
          rw [hnorm_y, inv_smul_smul₀ hpos.ne', mul_assoc]
          exact mul_lt_of_lt_one_left (hrad_pos u hu) ht1
      · rintro (rfl | hlt)
        · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, u₀, hu₀, by simp⟩
        · by_cases hy : y = 0
          · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, u₀, hu₀, by simp [hy]⟩
          · set u := ‖y‖⁻¹ • y
            have hu : u ∈ sphere (0 : E) 1 := by simp [u, norm_smul, hy]
            refine ⟨‖y‖ / (r * (1 + ψ h u)), ⟨div_nonneg (norm_nonneg y) (hrad_pos u hu).le,
              (div_lt_one (hrad_pos u hu)).mpr hlt⟩, u, hu, ?_⟩
            rw [mul_assoc, div_mul_cancel₀ _ (hrad_pos u hu).ne',
              smul_inv_smul₀ (norm_ne_zero_iff.mpr hy)]
    change y ∈ essentialInterior volume (E_seq h) ↔
      ∃ t ∈ Ico (0 : ℝ) 1, ∃ u ∈ sphere (0 : E) 1, y = (t * r * (1 + ψ h u)) • u
    rw [hstar_iff]
    by_cases hy0 : y = 0
    · subst hy0; simp only [true_or, iff_true]
      by_cases hδr : δ ≤ r
      · exact hin ⟨by simpa [mem_ball] using hr, by
          rw [infDist_sphere_zero_aux hr, norm_zero, zero_sub, abs_neg, abs_of_pos hr]; exact hδr⟩
      · have hlt_r : r < δ := not_le.mp hδr
        have hmem := (htube (r • u₀) (hru_mem hu₀) (-r) ⟨by linarith, by linarith⟩).mpr <| by
          have := (abs_lt.mp (hψ_lt h hh u₀ hu₀)).1; have := hrad u₀; nlinarith
        rwa [outerNormal_ball_eq_of_mem_sphere h1 hr (hru_mem hu₀), sub_zero,
          inv_smul_smul₀ hr.ne', neg_smul, add_neg_cancel] at hmem
    · simp only [hy0, false_or]
      set u := ‖y‖⁻¹ • y; have hu : u ∈ sphere (0 : E) 1 := by simp [u, norm_smul, hy0]
      have hru := hru_mem hu; have hv_bd : |v h (r • u)| < δ := (hreg h hh0).2 _ hru
      by_cases hlow : ‖y‖ ≤ r - δ
      · exact iff_of_true
          (hin ⟨by rw [mem_ball, dist_zero_right]; linarith, by
            rw [infDist_sphere_zero_aux hr, abs_of_nonpos (by linarith)]; linarith⟩)
          (by rw [hrad u]; linarith [(abs_lt.mp hv_bd).1])
      · by_cases hhigh : r + δ ≤ ‖y‖
        · exact iff_of_false
            (disjoint_left.mp hout ⟨by
              simp only [mem_compl_iff, mem_ball, dist_zero_right, not_lt]; linarith,
              by rw [infDist_sphere_zero_aux hr, abs_of_nonneg (by linarith)]; linarith⟩)
            (by rw [hrad u]; linarith [(abs_lt.mp hv_bd).2])
        · have hpt : r • u + (‖y‖ - r) • outerNormal volume ⊤ (ball (0 : E) r) (r • u) = y := by
            rw [outerNormal_ball_eq_of_mem_sphere h1 hr hru, sub_zero, inv_smul_smul₀ hr.ne',
              ← add_smul, add_sub_cancel, smul_inv_smul₀ (norm_ne_zero_iff.mpr hy0)]
          have ht := htube (r • u) hru (‖y‖ - r) ⟨by linarith, by linarith⟩
          rw [hpt] at ht; rw [ht, hrad u]; constructor <;> intro h' <;> linarith
  · refine ⟨fun h ↦ (Real.pi / 2 * (⨆ u : sphere (0 : E) 1, ‖dψ h u‖)).toNNReal, ?_, fun h hh ↦ ?_⟩
    · have hd0 : Tendsto (fun h ↦ ⨆ u : sphere (0 : E) 1, ‖dψ h u‖) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _)
          (fun h ↦ by
            rw [c1HolderNormOn_def]
            linarith [Real.iSup_nonneg (f := fun u : sphere (0 : E) 1 ↦ |ψ h u|)
                (fun _ ↦ abs_nonneg _),
              Real.iSup_nonneg (f := fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
                ‖dψ h p.1 - dψ h p.2‖ / dist (p.1 : E) (p.2 : E) ^ α₀)
                (fun _ ↦ div_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _))])
          (hnorm_ψ α₀ hα₀_mem)
      have hmul : Tendsto (fun h ↦ Real.pi / 2 * (⨆ u : sphere (0 : E) 1, ‖dψ h u‖))
          atTop (𝓝 0) := by simpa using hd0.const_mul (Real.pi / 2)
      exact hmul.congr fun h ↦
        (Real.coe_toNNReal _ (mul_nonneg (div_nonneg Real.pi_pos.le two_pos.le)
          (Real.iSup_nonneg fun _ ↦ norm_nonneg _))).symm
    · have hh0 : h ≥ h₀ := le_trans (le_max_left _ _) hh
      exact lipschitzOnWith_sphere_of_hasFDerivWithinAt_bound h2
        (Real.iSup_nonneg fun _ ↦ norm_nonneg _) (hmem_ψ h hh0).1
        (fun u hu ↦ le_ciSup (hmem_ψ h hh0).bddAbove_norm_fderiv ⟨u, hu⟩)

/-- **Base case (proved under standard Lean axioms):** for every `r > 0`, `β > 0`, and
`1 ≤ finrank ℝ E`, the constant sequence `fun _ ↦ ball (0 : E) r` satisfies
`PaperLib.Geometry.MeasureTheory.HasNormalGraphC1HolderConvergence β`. -/
theorem hasNormalGraphC1HolderConvergence_const_ball (h1 : 1 ≤ Module.finrank ℝ E)
    {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) :
    HasNormalGraphC1HolderConvergence β (ball (0 : E) r) (fun _ ↦ ball (0 : E) r) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  refine ⟨hβ, 0, r, fun _ _ ↦ 0, fun _ _ ↦ 0, hr,
    fun _ _ ↦ ⟨⟨fun x _ ↦ hasFDerivWithinAt_const 0 x _,
      0, le_rfl, fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩, fun _ _ ↦ by simpa using hr⟩,
    fun _ _ ↦ ?_, fun α _ ↦ ?_⟩
  · rw [essentialInterior_ball h1 (0 : E) hr, frontier_ball (0 : E) hr.ne']
    refine ⟨by ext y; simp, fun _ hy ↦ hy.1, disjoint_left.mpr fun _ h1' h2' ↦ h1'.1 h2',
      fun _ ↦ rfl, fun x hx s hs ↦ ?_⟩
    have hpos_sr : 0 < 1 + s / r := by
      have : -1 < s / r := (lt_div_iff₀ hr).mpr (by linarith [hs.1]); linarith
    rw [outerNormal_ball_eq_of_mem_sphere h1 hr hx, sub_zero, mem_ball, dist_zero_right,
      show x + s • r⁻¹ • x = (1 + s / r) • x by rw [add_smul, one_smul, smul_smul, div_eq_mul_inv],
      norm_smul, Real.norm_eq_abs, show ‖x‖ = r by simpa using hx, abs_of_pos hpos_sr]
    constructor <;> intro h'
    · have : s / r < 0 := by nlinarith
      exact (div_lt_iff₀ hr).mp this |>.trans_eq (zero_mul r)
    · have : s / r < 0 := div_neg_of_neg_of_pos h' hr
      nlinarith
  · convert tendsto_const_nhds (x := (0 : ℝ)) using 1
    ext _; simp [c1HolderNormOn_def]

end NormalGraphConvergence

end PaperLib.Geometry.MeasureTheory
