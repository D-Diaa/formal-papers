/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev

import PaperLib.Analysis.EllipticBoundarySystems.SobolevAlgebraProof
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Multiplication
import TauCeti.Analysis.Sobolev.Wkp.SmoothMultiplication
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Supercritical Sobolev Banach Algebras, Module Multiplication, and Moser Superposition

Supercritical ($d < 2m$) higher-order $L^2$-based Sobolev multiplication and nonlinear smooth
composition theory on bounded Lipschitz domains $\Omega \subseteq \mathbb{R}^d$, directly over
`TauCeti.Wkp volume Ω 2 m`, `TauCeti.W1p`, `TauCeti.Wkp0`, and
`MeasureTheory.IsBoundedLipschitzDomain`:

1. **Base-case witnesses and sharpness counterexample**:
   - Constant and $C^\infty$ smooth-multiplier actions on `Wkp volume Ω 2 m` (bounded open
     $\Omega$) and `Wkp0 volume Ω 2 m` (arbitrary open $\Omega$ with bounded derivatives through
     order $m$).
   - Smooth product and smooth nonlinear superposition closure on Euclidean balls $B(x_0, R)$ via
     `TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact`.
   - Full one-dimensional supercritical ($d = 1 < 2 \cdot 1$) $W^{1,2}(a, b)$ Banach algebra
     multiplication on bounded open intervals $(a, b)$ via absolutely continuous interval
     representatives (`TauCeti.W1p.intervalRepresentativeL`).
   - Sharpness counterexample at $d = 1$, $m = 0$ ($2m = 0 < 1 = d$) on the bounded Lipschitz
     unit interval $B(e_0 / 2, 1 / 2) \subset \mathbb{R}^1$: $x \mapsto (x_0)^{-1/3}$ belongs to
     $L^2 = W^{0,2}$ while its square $(x_0)^{-2/3}$ does not.
2. **Main theorem (`TauCeti.PDE.sobolev_algebra_module_moser_superposition`)**:
   Adams--Fournier (2003, Theorem 4.39) and Moser (1966) supercritical ($d < 2m$) bounded
   $H^m(\Omega) \times H^k(\Omega) \to H^k(\Omega)$ ($k \le m$) module multiplication together
   with $C^{m+1}$ vector-valued nonlinear superposition ($F(0) = 0$) and local Lipschitz continuity
   on bounded $H^m(\Omega)^N$ balls for every bounded Lipschitz domain
   $\Omega \subseteq \mathbb{R}^d$.
3. **Standard consequences**:
   unique module multiplication, Banach algebra multiplication, quadratic and $n$-th power closure,
   vector-valued scalar-by-field module multiplication on `TauCeti.PDE.SobolevHkVec`, unique Moser
   superposition, local Lipschitz continuity, Euclidean-domain and nonzero-origin $C^{m+1}$
   superposition, and Euclidean-ball specializations.

## Main declarations

* Base cases and sharpness:
  `TauCeti.PDE.sobolev_const_mul_base`, `TauCeti.PDE.sobolev_smooth_mul_base`,
  `TauCeti.PDE.sobolev_wkp0_smooth_mul_base`, `TauCeti.PDE.sobolev_contDiff_mul_ball_base`,
  `TauCeti.PDE.sobolev_contDiff_superposition_ball_base`,
  `TauCeti.PDE.sobolev_w12_oneDim_product_base`, `TauCeti.PDE.not_lp2_algebra_unitInterval`.
* Main theorem:
  `TauCeti.PDE.sobolev_algebra_module_moser_superposition`.
* Standard consequences:
  `TauCeti.PDE.sobolev_module_mul`, `TauCeti.PDE.sobolev_banach_algebra_mul`,
  `TauCeti.PDE.sobolev_sq_mem_wkp`, `TauCeti.PDE.sobolev_pow_mem_wkp`,
  `TauCeti.PDE.sobolev_vector_module_mul`,
  `TauCeti.PDE.sobolev_moser_superposition_existsUnique`,
  `TauCeti.PDE.sobolev_moser_superposition_lipschitz`,
  `TauCeti.PDE.sobolev_moser_superposition_euclidean`,
  `TauCeti.PDE.sobolev_moser_superposition_of_nonzero_origin`,
  `TauCeti.PDE.sobolev_banach_algebra_mul_ball`, `TauCeti.PDE.sobolev_moser_superposition_ball`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Bornology MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal

/-! ### Private Helpers -/

section Helpers

private lemma wkp_eq_of_value_ae_eq {d k : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {w₁ w₂ : Wkp volume Ω 2 k} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : (Wkp.value k w₁ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f)
    (h₂ : (Wkp.value k w₂ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f) :
    w₁ = w₂ :=
  Wkp.ext k (Lp.ext (h₁.trans h₂.symm))

private lemma existsUnique_wkp_of_exists {d k : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {P : Wkp volume Ω 2 k → Prop}
    (h : ∃ w : Wkp volume Ω 2 k,
      (Wkp.value k w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f ∧ P w) :
    ∃! w : Wkp volume Ω 2 k,
      (Wkp.value k w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f ∧ P w := by
  rcases h with ⟨w, hw, hP⟩
  exact ⟨w, ⟨hw, hP⟩, fun w' ⟨hw', _⟩ ↦ wkp_eq_of_value_ae_eq hw' hw⟩

private def euclideanFin1Equiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := EuclideanSpace.single 0 t
  left_inv x := by ext i; fin_cases i; simp
  right_inv t := by simp
  map_add' x y := by simp
  map_smul' c x := by simp
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma euclideanFin1Equiv_apply (x : EuclideanSpace ℝ (Fin 1)) :
    euclideanFin1Equiv x = x 0 := rfl

private lemma norm_sub_half_fin1 (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x - EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)‖ = |x 0 - 1 / 2| := by
  simpa [euclideanFin1Equiv_apply, Real.norm_eq_abs] using
    (euclideanFin1Equiv.norm_map (x - EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ))).symm

private lemma ball_unitInterval1_eq :
    ball (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)) (1 / 2) =
      {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1} := by
  ext x; simp only [mem_ball, dist_eq_norm, mem_ofPred_eq, norm_sub_half_fin1, abs_lt]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma frontier_unitInterval1_eq :
    frontier (ball (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)) (1 / 2)) =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 = 0 ∨ x 0 = 1} := by
  rw [frontier_ball _ (by norm_num)]; ext x
  simp only [mem_sphere, dist_eq_norm, mem_ofPred_eq, norm_sub_half_fin1,
    abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith

private lemma isBoundedLipschitzDomain_unitInterval1 :
    IsBoundedLipschitzDomain (ball (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)) (1 / 2)) := by
  rw [isBoundedLipschitzDomain_iff]
  refine ⟨isBounded_ball, 1 / 8, 1, hasLipschitzBoundary_iff.mpr
    ⟨Nat.one_pos, by norm_num, zero_lt_one, isOpen_ball, fun z hz ↦ ?_⟩⟩
  rw [frontier_unitInterval1_eq, mem_ofPred_eq] at hz
  have hv : ∀ y : EuclideanSpace ℝ (Fin 1), verticalCoord y = y 0 := fun y ↦
    verticalCoord_apply_of_pos Nat.one_pos y
  have hCyl : ∀ y : EuclideanSpace ℝ (Fin 1),
      y ∈ boundaryCylinder 1 (1 / 8) 1 ↔ |y 0| < 1 / 2 := fun y ↦ by
    rw [mem_boundaryCylinder, show tangentialCoord y = 0 by ext i; exact Fin.elim0 i,
      norm_zero, hv y]
    exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨by norm_num, by linarith⟩⟩
  have hrefl : ∀ y : EuclideanSpace ℝ (Fin 1),
      (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1))).symm y = y := fun _ ↦ rfl
  have hneg : ∀ y : EuclideanSpace ℝ (Fin 1),
      (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 1))).symm y = -y := fun _ ↦ rfl
  rcases hz with hz0 | hz1
  · let C : BoundaryGraphChart 1 :=
      { center := z, rotation := LinearIsometryEquiv.refl ℝ _, profile := fun _ ↦ 0 }
    refine ⟨C, rfl, rfl, fun _ _ ↦ by simp [C], BoundaryGraphChart.matchesCylinder_iff.mpr
      ⟨Set.ext fun y ↦ ?_, Set.ext fun y ↦ ?_⟩⟩
    · simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq, hCyl,
        BoundaryGraphChart.fromCoord_apply, C, hrefl, ball_unitInterval1_eq, PiLp.add_apply,
        hz0, zero_add, hv]
      exact ⟨fun ⟨⟨hy0, _⟩, hyb⟩ ↦ ⟨hyb, hy0⟩,
        fun ⟨hyb, hy0⟩ ↦ ⟨⟨hy0, by linarith [(abs_lt.mp hyb).2]⟩, hyb⟩⟩
    · simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq, hCyl,
        BoundaryGraphChart.fromCoord_apply, C, hrefl, frontier_unitInterval1_eq, PiLp.add_apply,
        hz0, zero_add, hv]
      exact ⟨fun ⟨h, hyb⟩ ↦ h.elim (fun hy0 ↦ ⟨hyb, hy0⟩) fun hy1 ↦ by linarith [(abs_lt.mp hyb).2],
        fun ⟨hyb, hy0⟩ ↦ ⟨Or.inl hy0, hyb⟩⟩
  · let C : BoundaryGraphChart 1 :=
      { center := z, rotation := LinearIsometryEquiv.neg ℝ, profile := fun _ ↦ 0 }
    refine ⟨C, rfl, rfl, fun _ _ ↦ by simp [C], BoundaryGraphChart.matchesCylinder_iff.mpr
      ⟨Set.ext fun y ↦ ?_, Set.ext fun y ↦ ?_⟩⟩
    · simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq, hCyl,
        BoundaryGraphChart.fromCoord_apply, C, hneg, ball_unitInterval1_eq, PiLp.add_apply,
        PiLp.neg_apply, hz1, hv]
      exact ⟨fun ⟨⟨_, hy1⟩, hyb⟩ ↦ ⟨hyb, by linarith⟩,
        fun ⟨hyb, hy0⟩ ↦ ⟨⟨by linarith [(abs_lt.mp hyb).2], by linarith⟩, hyb⟩⟩
    · simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq, hCyl,
        BoundaryGraphChart.fromCoord_apply, C, hneg, frontier_unitInterval1_eq, PiLp.add_apply,
        PiLp.neg_apply, hz1, hv]
      exact ⟨fun ⟨h, hyb⟩ ↦ h.elim (fun hy0 ↦ by linarith [(abs_lt.mp hyb).2])
          fun hy1 ↦ ⟨hyb, by linarith⟩,
        fun ⟨hyb, hy0⟩ ↦ ⟨Or.inr (by linarith), hyb⟩⟩

end Helpers

/-! ### Section 1: Base-Case (under standard Lean axioms) Witnesses and Sharpness Counterexample -/

section StandardAxiomsWitnesses

/-- **Base case (under standard Lean axioms) (constant multiplication on `W^{m,2}(Ω)`)**: for any
ambient dimension `d`,
any open set `Ω ⊆ ℝ^d`, any order `m : ℕ`, any scalar `c : ℝ`, and any `u : Wkp volume Ω 2 m`,
the scaled Sobolev class `c • u` uniquely realizes the pointwise product `x ↦ c * Wkp.value m u x`
almost everywhere on `Ω`, with exact norm `‖c • u‖ = |c| * ‖u‖`. -/
theorem sobolev_const_mul_base {d m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (c : ℝ) (u : Wkp volume Ω 2 m) :
    ∃! w : Wkp volume Ω 2 m,
      (Wkp.value m w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        (fun x ↦ c * Wkp.value m u x) ∧
      ‖w‖ = |c| * ‖u‖ := by
  refine existsUnique_wkp_of_exists ⟨c • u, ?_, by rw [norm_smul, Real.norm_eq_abs]⟩
  rw [Wkp.value_smul]
  filter_upwards [Lp.coeFn_smul c (Wkp.value m u)] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul]

/-- **Base case (under standard Lean axioms) (smooth multiplication on `W^{m,2}(Ω)`)**: for any
bounded open set
`Ω ⊆ ℝ^d`, any Sobolev order `m : ℕ`, and any smooth multiplier `ψ : ℝ^d → ℝ` (`ContDiff ℝ ∞ ψ`),
there exists `C > 0` such that pointwise multiplication `u ↦ ψ * u` maps `W^{m,2}(Ω)` boundedly
and uniquely into `W^{m,2}(Ω)`. -/
theorem sobolev_smooth_mul_base {d m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : Wkp volume Ω 2 m,
        ∃! w : Wkp volume Ω 2 m,
          (Wkp.value m w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
            (fun x ↦ ψ x * Wkp.value m u x) ∧
          ‖w‖ ≤ C * ‖u‖ := by
  let T : Wkp volume Ω 2 m →L[ℝ] Wkp volume Ω 2 m :=
    Wkp.contDiffOnSMulL uniqueDiffOn_univ hbdd.isCompact_closure (subset_univ _) m hψ.contDiffOn
  refine ⟨‖T‖ + 1, by positivity, fun u ↦ existsUnique_wkp_of_exists ⟨T u,
    Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hbdd.isCompact_closure (subset_univ _) m
      hψ.contDiffOn u, ?_⟩⟩
  calc ‖T u‖ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
    _ ≤ (‖T‖ + 1) * ‖u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u)

/-- **Base case (under standard Lean axioms) (explicit-bound smooth multiplication on
`W^{m,2}_0(Ω)`)**: for any open
set `Ω ⊆ ℝ^d` (without boundedness or boundary regularity), any Sobolev order `m : ℕ`, and any
smooth multiplier `ψ : ℝ^d → ℝ` whose derivatives through order `m` are bounded on `Ω` by `M ≥ 0`,
pointwise multiplication by `ψ` maps `W^{m,2}_0(Ω)` uniquely into `W^{m,2}_0(Ω)` with explicit
norm bound `‖w‖ ≤ 2 ^ (m + 1) * M * ‖u‖`. -/
theorem sobolev_wkp0_smooth_mul_base {d m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ j ≤ m, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) (u : Wkp0 volume Ω 2 m) :
    ∃! w : Wkp0 volume Ω 2 m,
      (Wkp.value m (w : Wkp volume Ω 2 m) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict (Ω : Set _)]
        (fun x ↦ ψ x * Wkp.value m (u : Wkp volume Ω 2 m) x) ∧
      ‖w‖ ≤ 2 ^ (m + 1) * M * ‖u‖ := by
  let T : Wkp0 volume Ω 2 m →L[ℝ] Wkp0 volume Ω 2 m := Wkp0.contDiffSMulL m hψ
  refine ⟨T u, ⟨Wkp0.value_contDiffSMulL_ae m hψ hbound u, ?_⟩, fun w' ⟨hw', _⟩ ↦ ?_⟩
  · calc ‖T u‖ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
      _ ≤ 2 ^ (m + 1) * M * ‖u‖ :=
        mul_le_mul_of_nonneg_right (Wkp0.norm_contDiffSMulL_le m hψ hM hbound) (norm_nonneg u)
  · exact Subtype.ext (wkp_eq_of_value_ae_eq hw' (Wkp0.value_contDiffSMulL_ae m hψ hbound u))

/-- **Base case (under standard Lean axioms) (smooth product closure on Euclidean balls)**: for any
Euclidean ball
`B(x₀, R) ⊆ ℝ^d`, any order `m : ℕ`, and any `C^m` scalar functions `f, g : ℝ^d → ℝ`, the
pointwise product `f * g` uniquely represents an element of `W^{m,2}(B(x₀, R))`. -/
theorem sobolev_contDiff_mul_ball_base {d m : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) :
    ∃! w : Wkp volume ⟨ball x₀ R, isOpen_ball⟩ 2 m,
      (Wkp.value m w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (ball x₀ R)]
        fun x ↦ f x * g x := by
  obtain ⟨w, hw⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := ⟨ball x₀ R, isOpen_ball⟩) (p := 2) m isOpen_univ
    (hf.mul hg).contDiffOn (isCompact_closedBall x₀ R) ball_subset_closedBall (subset_univ _)
  exact ⟨w, hw, fun w' hw' ↦ wkp_eq_of_value_ae_eq hw' hw⟩

/-- **Base case (under standard Lean axioms) (smooth nonlinear superposition on Euclidean balls)**:
for any Euclidean
ball `B(x₀, R) ⊆ ℝ^d`, any `m, N : ℕ`, any `C^m` nonlinearity `F : (Fin N → ℝ) → ℝ`, and any
`C^m` vector field `u : ℝ^d → Fin N → ℝ`, the composition `F ∘ u` uniquely represents an element of
`W^{m,2}(B(x₀, R))` whose Sobolev norm is bounded by the sum of the `L²` seminorms of the
classical derivatives of `F ∘ u` through order `m`. -/
theorem sobolev_contDiff_superposition_ball_base {d m N : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    {F : (Fin N → ℝ) → ℝ} (hF : ContDiff ℝ m F)
    {u : EuclideanSpace ℝ (Fin d) → Fin N → ℝ} (hu : ContDiff ℝ m u) :
    ∃! w : Wkp volume ⟨ball x₀ R, isOpen_ball⟩ 2 m,
      (Wkp.value m w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (ball x₀ R)]
        (fun x ↦ F (u x)) ∧
      ‖w‖ ≤ ∑ i ∈ Finset.range (m + 1),
        lpNorm (iteratedFDeriv ℝ i (fun x ↦ F (u x))) 2 (volume.restrict (ball x₀ R)) := by
  have hcomp : ContDiff ℝ m (fun x ↦ F (u x)) := hF.comp hu
  obtain ⟨w, hw⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := ⟨ball x₀ R, isOpen_ball⟩) (p := 2) m isOpen_univ
    hcomp.contDiffOn (isCompact_closedBall x₀ R) ball_subset_closedBall (subset_univ _)
  exact existsUnique_wkp_of_exists ⟨w, hw,
    Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn m w hcomp.contDiffOn hw⟩

/-- **Under standard Lean axioms, supercritical 1D base case (`W^{1,2}(a, b)` Banach algebra
multiplication)**: in
ambient dimension `d = 1 < 2 · 1`, on every bounded open interval `(a, b) ⊆ ℝ` (`a < b`), there
exists `C > 0` such that for all `u, v ∈ W^{1,2}(a, b)`, the pointwise product `u * v` is uniquely
realized by an element `w ∈ W^{1,2}(a, b)` satisfying `‖w‖ ≤ C * ‖u‖ * ‖v‖`. -/
theorem sobolev_w12_oneDim_product_base {a b : ℝ} (hab : a < b) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
        ∃! w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
          (W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
            (fun t ↦ W1p.value u t * W1p.value v t) ∧
          ‖w‖ ≤ C * ‖u‖ * ‖v‖ := by
  have hL : 0 < b - a := sub_pos.mpr hab
  let K : ℝ := ((b - a)⁻¹ + 1) * (ENNReal.ofReal (b - a) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal
  have hK_pos : 0 < K := mul_pos (by positivity) (by
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hL.le]
    exact Real.rpow_pos_of_pos hL _)
  refine ⟨3 * K, by positivity, fun u v ↦ ?_⟩
  let fu : C(Icc a b, ℝ) := W1p.intervalRepresentativeL hab u
  let fv : C(Icc a b, ℝ) := W1p.intervalRepresentativeL hab v
  let f : ℝ → ℝ := fun t ↦ fu (projIcc a b hab.le t)
  let g : ℝ → ℝ := fun t ↦ fv (projIcc a b hab.le t)
  have hfg_ac : AbsolutelyContinuousOnInterval (fun t ↦ f t * g t) a b :=
    ((W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab u).prodMk
      (W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab v)).comp_of_contDiffAt
        (φ := fun p : ℝ × ℝ ↦ p.1 * p.2) (fun _ _ ↦ contDiff_mul.contDiffAt)
  have hf_bd : ∀ t, ‖f t‖ ≤ ‖fu‖ := fun t ↦ fu.norm_coe_le_norm (projIcc a b hab.le t)
  have hg_bd : ∀ t, ‖g t‖ ≤ ‖fv‖ := fun t ↦ fv.norm_coe_le_norm (projIcc a b hab.le t)
  have hderiv_ae : deriv (fun t ↦ f t * g t) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ W1p.gradient u t * g t + f t * W1p.gradient v t := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab u,
      W1p.ae_hasDerivAt_intervalRepresentativeL hab v] with t htu htv htI
    have ht_uIoc : t ∈ uIoc a b := uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self htI
    exact ((htu ht_uIoc).mul (htv ht_uIoc)).deriv
  have hderiv_mem : MemLp (deriv (fun t ↦ f t * g t)) 2 (volume.restrict (Ioo a b)) := by
    have hf_top : MemLp f ∞ (volume.restrict (Ioo a b)) :=
      memLp_top_of_bound (fu.continuous.comp continuous_projIcc).aestronglyMeasurable ‖fu‖
        (Filter.Eventually.of_forall hf_bd)
    have hg_top : MemLp g ∞ (volume.restrict (Ioo a b)) :=
      memLp_top_of_bound (fv.continuous.comp continuous_projIcc).aestronglyMeasurable ‖fv‖
        (Filter.Eventually.of_forall hg_bd)
    exact ((MemLp.fun_mul (p := 2) (q := ∞) (r := 2) (Lp.memLp (W1p.gradient u)) hg_top).add
      (MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hf_top (Lp.memLp (W1p.gradient v)))).ae_eq
        hderiv_ae.symm
  obtain ⟨w, hw_val, hw_grad⟩ := hfg_ac.exists_w1p_value_gradient_ae_eq hderiv_mem
  have hw_ae : (W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ W1p.value u t * W1p.value v t := by
    filter_upwards [hw_val, W1p.value_ae_eq_intervalRepresentativeL hab u,
      W1p.value_ae_eq_intervalRepresentativeL hab v] with t htw htu htv
    rw [htw, htu, htv]
  have hval_norm : ‖W1p.value w‖ ≤ ‖fu‖ * ‖W1p.value v‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hw_val, W1p.value_ae_eq_intervalRepresentativeL hab v] with t htw htv
    rw [htw, htv, norm_mul]; exact mul_le_mul_of_nonneg_right (hf_bd t) (norm_nonneg _)
  have hgrad_norm : ‖W1p.gradient w‖ ≤ ‖fv‖ * ‖W1p.gradient u‖ + ‖fu‖ * ‖W1p.gradient v‖ := by
    refine Lp.norm_le_add_of_ae_norm_le (norm_nonneg fv) (norm_nonneg fu) ?_
    filter_upwards [hw_grad, hderiv_ae] with t htg htd
    rw [htg, htd]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hg_bd t) (norm_nonneg _)
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hf_bd t) (norm_nonneg _)
  have hfu_le : ‖fu‖ ≤ K * ‖u‖ := W1p.norm_intervalRepresentativeL_le hab u
  have hfv_le : ‖fv‖ ≤ K * ‖v‖ := W1p.norm_intervalRepresentativeL_le hab v
  have hw_norm : ‖w‖ ≤ 3 * K * ‖u‖ * ‖v‖ := by
    have h1 := W1p.norm_le_norm_value_add_norm_gradient w
    have h2 := mul_le_mul hfu_le (W1p.norm_value_le v) (norm_nonneg _) (by positivity)
    have h3 := mul_le_mul hfv_le (W1p.norm_gradient_le u) (norm_nonneg _) (by positivity)
    have h4 := mul_le_mul hfu_le (W1p.norm_gradient_le v) (norm_nonneg _) (by positivity)
    linarith
  exact ⟨w, ⟨hw_ae, hw_norm⟩, fun w' ⟨hw'_ae, _⟩ ↦ W1p.ext_value (Lp.ext (hw'_ae.trans hw_ae.symm))⟩

/-- **Sharpness (under standard Lean axioms) counterexample (failure of Banach algebra closure when
`d < 2m` fails)**:
at `d = 1` and `m = 0` (`2 * 0 = 0 < 1 = d`), the open unit interval
`Ω = B(e_0 / 2, 1 / 2) = {x ∈ ℝ¹ | 0 < x₀ < 1}` is a bounded Lipschitz domain in `ℝ¹`, yet
`u(x) = (x₀)^(-1/3)` lies in `W^{0,2}(Ω) = L²(Ω)` while its pointwise square `u(x)^2 = (x₀)^(-2/3)`
does not lie in `L²(Ω)` (since `∫₀¹ t^(-4/3) dt = +∞`). -/
theorem not_lp2_algebra_unitInterval :
    IsBoundedLipschitzDomain (ball (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)) (1 / 2)) ∧
      ∃ u : Wkp volume ⟨ball (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)) (1 / 2),
          isOpen_ball⟩ 2 0,
        ¬ ∃ w : Wkp volume ⟨ball (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)) (1 / 2),
            isOpen_ball⟩ 2 0,
          (Wkp.value 0 w : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[
              volume.restrict (ball (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)) (1 / 2))]
            fun x ↦ Wkp.value 0 u x * Wkp.value 0 u x := by
  refine ⟨isBoundedLipschitzDomain_unitInterval1, ?_⟩
  let Ω : Opens (EuclideanSpace ℝ (Fin 1)) :=
    ⟨ball (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)) (1 / 2), isOpen_ball⟩
  have hpre : euclideanFin1Equiv ⁻¹' Ioo (0 : ℝ) 1 = (Ω : Set (EuclideanSpace ℝ (Fin 1))) := by
    change euclideanFin1Equiv ⁻¹' Ioo (0 : ℝ) 1 =
      ball (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)) (1 / 2)
    rw [ball_unitInterval1_eq]; rfl
  have hmp : MeasurePreserving euclideanFin1Equiv
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [← hpre]; exact euclideanFin1Equiv.measurePreserving.restrict_preimage measurableSet_Ioo
  let g : ℝ → ℝ := fun t ↦ t ^ (-1 / 3 : ℝ)
  have hg_memLp : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine (memLp_two_iff_integrable_sq
      (measurable_id.pow_const (-1 / 3 : ℝ)).aestronglyMeasurable).mpr ?_
    refine ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
      (by norm_num : (-1 : ℝ) < -2 / 3)).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    dsimp only [g, id]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]; norm_num
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := g ∘ euclideanFin1Equiv
  have hf_memLp : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) :=
    hg_memLp.comp_measurePreserving hmp
  refine ⟨hf_memLp.toLp f, ?_⟩
  rintro ⟨w, hw⟩
  have hsq_mem : MemLp (fun x ↦ f x * f x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) := by
    refine (Lp.memLp (Wkp.value 0 w)).ae_eq ?_
    filter_upwards [hw, hf_memLp.coeFn_toLp] with x hwx hux
    rw [hwx, Wkp.value_zero, hux]
  have hpre_symm : euclideanFin1Equiv.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin 1))) =
      Ioo (0 : ℝ) 1 := by
    ext t
    have h0 : (euclideanFin1Equiv.symm t) 0 = t := by
      rw [← euclideanFin1Equiv_apply]; exact euclideanFin1Equiv.apply_symm_apply t
    simp only [mem_preimage, Ω, Opens.coe_mk, ball_unitInterval1_eq, mem_ofPred_eq, mem_Ioo, h0]
  have hmp_symm : MeasurePreserving euclideanFin1Equiv.symm
      (volume.restrict (Ioo (0 : ℝ) 1)) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) := by
    rw [← hpre_symm]
    exact euclideanFin1Equiv.symm.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
  have hgsq_mem : MemLp (fun t ↦ g t * g t) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hcomp : (fun t ↦ g t * g t) = (fun x ↦ f x * f x) ∘ euclideanFin1Equiv.symm := by
      funext t; simp [f]
    rw [hcomp]; exact hsq_mem.comp_measurePreserving hmp_symm
  have hfour : IntegrableOn (fun t : ℝ ↦ t ^ (-4 / 3 : ℝ)) (Ioo 0 1) volume := by
    refine IntegrableOn.congr_fun
      ((memLp_two_iff_integrable_sq hgsq_mem.aestronglyMeasurable).mp hgsq_mem)
      (fun t ht ↦ ?_) measurableSet_Ioo
    dsimp only [g]; rw [← Real.rpow_add ht.1, ← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]
    norm_num
  have hlt : (-1 : ℝ) < -4 / 3 :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hfour
  norm_num at hlt

end StandardAxiomsWitnesses

/-! ### Section 2: Supercritical Sobolev Algebra & Moser Superposition Theorem -/

section MainTheorem

/-- **Supercritical Sobolev Banach Algebra, Module Multiplication, and Moser Superposition
Theorem** (Adams--Fournier 2003, Theorem 4.39; Moser 1966): on every bounded Lipschitz domain
$\Omega \subseteq \mathbb{R}^d$ ($d > 0$) and every supercritical Sobolev order $m \in \mathbb{N}$
with $d < 2m$:
1. *(Module multiplication)* For every $k \le m$, there exists $C_{\mathrm{mod}} > 0$ such that
   pointwise multiplication maps $W^{m,2}(\Omega) \times W^{k,2}(\Omega) \to W^{k,2}(\Omega)$ with
   norm bound $\|u v\|_{W^{k,2}} \le C_{\mathrm{mod}} \|u\|_{W^{m,2}} \|v\|_{W^{k,2}}$.
2. *(Moser nonlinear smooth superposition)* For every $N \in \mathbb{N}$, every
   $F \in C^{m+1}(\mathbb{R}^N, \mathbb{R})$ with $F(0) = 0$, and every radius $R \ge 0$, there
   exist $C_R > 0$ and $L_R > 0$ such that:
   - every $u \in (W^{m,2}(\Omega))^N$ with $\|u\| \le R$ composes to $w \in W^{m,2}(\Omega)$
     realizing $x \mapsto F(u_1(x), \dots, u_N(x))$ almost everywhere with $\|w\| \le C_R \|u\|$;
   - for all $u, v \in (W^{m,2}(\Omega))^N$ with $\|u\|, \|v\| \le R$, any $w_u, w_v \in
     W^{m,2}(\Omega)$ realizing $F \circ u$ and $F \circ v$ almost everywhere satisfy the local
     Lipschitz estimate $\|w_u - w_v\| \le L_R \|u - v\|$. -/
theorem sobolev_algebra_module_moser_superposition
    {d m : ℕ} (hd : 0 < d) (hm : d < 2 * m)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    (∀ k : ℕ, k ≤ m →
      ∃ C_mod : ℝ, 0 < C_mod ∧
        ∀ (u : Wkp volume Ω 2 m) (v : Wkp volume Ω 2 k),
          ∃ w : Wkp volume Ω 2 k,
            (Wkp.value k w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
              (fun x ↦ Wkp.value m u x * Wkp.value k v x) ∧
            ‖w‖ ≤ C_mod * ‖u‖ * ‖v‖) ∧
    (∀ (N : ℕ) (F : (Fin N → ℝ) → ℝ),
      ContDiff ℝ (m + 1 : ℕ) F → F 0 = 0 →
      ∀ R : ℝ, 0 ≤ R →
        ∃ C_R L_R : ℝ, 0 < C_R ∧ 0 < L_R ∧
          (∀ u : PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m), ‖u‖ ≤ R →
            ∃ w : Wkp volume Ω 2 m,
              (Wkp.value m w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
                (fun x ↦ F (fun i ↦ Wkp.value m (u i) x)) ∧
              ‖w‖ ≤ C_R * ‖u‖) ∧
          (∀ u v : PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m), ‖u‖ ≤ R → ‖v‖ ≤ R →
            ∀ wu wv : Wkp volume Ω 2 m,
              (Wkp.value m wu : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
                (fun x ↦ F (fun i ↦ Wkp.value m (u i) x)) →
              (Wkp.value m wv : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
                (fun x ↦ F (fun i ↦ Wkp.value m (v i) x)) →
              ‖wu - wv‖ ≤ L_R * ‖u - v‖)) :=
  sobolev_algebra_module_moser_superposition_proof hd hm hΩ

end MainTheorem

/-! ### Section 3: Standard Consequences -/

section Corollaries

variable {d m : ℕ}

/-- **Bounded supercritical Sobolev module multiplication (`H^m × H^k → H^k`)**: for `0 < d < 2m`
and `k ≤ m` on a bounded Lipschitz domain `Ω ⊆ ℝ^d`, pointwise multiplication uniquely realizes
`u * v` in `W^{k,2}(Ω)` with bilinear bound `‖w‖ ≤ C_mod * ‖u‖ * ‖v‖`. -/
theorem sobolev_module_mul (hd : 0 < d) (hm : d < 2 * m) {k : ℕ} (hkm : k ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C_mod : ℝ, 0 < C_mod ∧
      ∀ (u : Wkp volume Ω 2 m) (v : Wkp volume Ω 2 k),
        ∃! w : Wkp volume Ω 2 k,
          (Wkp.value k w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
            (fun x ↦ Wkp.value m u x * Wkp.value k v x) ∧
          ‖w‖ ≤ C_mod * ‖u‖ * ‖v‖ := by
  obtain ⟨C, hC, hmul⟩ := (sobolev_algebra_module_moser_superposition hd hm hΩ).1 k hkm
  exact ⟨C, hC, fun u v ↦ existsUnique_wkp_of_exists (hmul u v)⟩

/-- **Supercritical Sobolev Banach algebra multiplication (`H^m × H^m → H^m`)**: for `0 < d < 2m`
on a bounded Lipschitz domain `Ω ⊆ ℝ^d`, pointwise multiplication uniquely realizes `u * v` in
`W^{m,2}(Ω)` with bilinear bound `‖w‖ ≤ C_alg * ‖u‖ * ‖v‖`. -/
theorem sobolev_banach_algebra_mul (hd : 0 < d) (hm : d < 2 * m)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C_alg : ℝ, 0 < C_alg ∧
      ∀ u v : Wkp volume Ω 2 m,
        ∃! w : Wkp volume Ω 2 m,
          (Wkp.value m w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
            (fun x ↦ Wkp.value m u x * Wkp.value m v x) ∧
          ‖w‖ ≤ C_alg * ‖u‖ * ‖v‖ :=
  sobolev_module_mul hd hm le_rfl hΩ

/-- **Quadratic closure in supercritical Sobolev spaces**: for `0 < d < 2m` on a bounded Lipschitz
domain `Ω ⊆ ℝ^d`, `u ↦ u^2` maps `W^{m,2}(Ω)` uniquely into `W^{m,2}(Ω)` with quadratic bound
`‖w‖ ≤ C * ‖u‖ ^ 2`. -/
theorem sobolev_sq_mem_wkp (hd : 0 < d) (hm : d < 2 * m)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : Wkp volume Ω 2 m,
        ∃! w : Wkp volume Ω 2 m,
          (Wkp.value m w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
            (fun x ↦ (Wkp.value m u x) ^ 2) ∧
          ‖w‖ ≤ C * ‖u‖ ^ 2 := by
  obtain ⟨C, hC, hmul⟩ := sobolev_banach_algebra_mul hd hm hΩ
  refine ⟨C, hC, fun u ↦ ?_⟩
  obtain ⟨w, ⟨hw, hnorm⟩, _⟩ := hmul u u
  refine existsUnique_wkp_of_exists ⟨w, ?_, by simpa [sq, mul_assoc] using hnorm⟩
  filter_upwards [hw] with x hx
  rw [hx, sq]

/-- **Positive integer power closure in supercritical Sobolev spaces**: for `0 < d < 2m` and
`1 ≤ n` on a bounded Lipschitz domain `Ω ⊆ ℝ^d`, there exists `C > 0` such that `u ↦ u^n` maps
`W^{m,2}(Ω)` uniquely into `W^{m,2}(Ω)` with bound `‖w‖ ≤ C * ‖u‖ ^ n`. -/
theorem sobolev_pow_mem_wkp (hd : 0 < d) (hm : d < 2 * m) {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : Wkp volume Ω 2 m,
        ∃! w : Wkp volume Ω 2 m,
          (Wkp.value m w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
            (fun x ↦ (Wkp.value m u x) ^ n) ∧
          ‖w‖ ≤ C * ‖u‖ ^ n := by
  obtain ⟨C_alg, hC_alg, hmul⟩ := sobolev_banach_algebra_mul hd hm hΩ
  refine ⟨C_alg ^ (n - 1), pow_pos hC_alg (n - 1), fun u ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero =>
    refine existsUnique_wkp_of_exists ⟨u, Filter.Eventually.of_forall fun _ ↦ by simp, by simp⟩
  | succ k ih =>
    obtain ⟨w_prev, ⟨hw_prev, hnorm_prev⟩, _⟩ := ih
    obtain ⟨w, ⟨hw, hnorm⟩, _⟩ := hmul w_prev u
    have hprev' : ‖w_prev‖ ≤ C_alg ^ k * ‖u‖ ^ (k + 1) := by
      simpa only [Nat.add_sub_cancel] using hnorm_prev
    refine existsUnique_wkp_of_exists ⟨w, ?_, ?_⟩
    · filter_upwards [hw, hw_prev] with x hwx hpx
      rw [hwx, hpx, ← pow_succ]
    · simp only [Nat.add_sub_cancel]
      calc ‖w‖ ≤ C_alg * ‖w_prev‖ * ‖u‖ := hnorm
        _ ≤ C_alg * (C_alg ^ k * ‖u‖ ^ (k + 1)) * ‖u‖ := by gcongr
        _ = C_alg ^ (k + 1) * ‖u‖ ^ (k + 1 + 1) := by rw [pow_succ, pow_succ]; ring

/-- **Scalar-by-vector supercritical Sobolev module multiplication (`H^m × H^k(Ω; ℝ^d) →
H^k(Ω; ℝ^d)`)**: for `0 < d < 2m` and `k ≤ m` on a bounded Lipschitz domain `Ω ⊆ ℝ^d`,
componentwise multiplication by `a ∈ W^{m,2}(Ω)` maps `SobolevHkVec Ω k` uniquely and boundedly
into `SobolevHkVec Ω k`. -/
theorem sobolev_vector_module_mul (hd : 0 < d) (hm : d < 2 * m) {k : ℕ} (hkm : k ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C_mod : ℝ, 0 < C_mod ∧
      ∀ (a : Wkp volume Ω 2 m) (v : SobolevHkVec Ω k),
        ∃! w : SobolevHkVec Ω k,
          (∀ i : Fin d,
            (Wkp.value k (w i) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
              (fun x ↦ Wkp.value m a x * Wkp.value k (v i) x)) ∧
          ‖w‖ ≤ C_mod * ‖a‖ * ‖v‖ := by
  obtain ⟨C, hC, hmul⟩ := sobolev_module_mul hd hm hkm hΩ
  refine ⟨C, hC, fun a v ↦ ?_⟩
  choose wi hwi _ using fun i : Fin d ↦ hmul a (v i)
  let w : SobolevHkVec Ω k := WithLp.toLp 2 wi
  have hw_ae : ∀ i : Fin d,
      (Wkp.value k (w i) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        (fun x ↦ Wkp.value m a x * Wkp.value k (v i) x) := fun i ↦ (hwi i).1
  have hw_norm : ‖w‖ ≤ C * ‖a‖ * ‖v‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      (pow_le_pow_left₀ (norm_nonneg _) (hwi i).2 2).trans_eq (mul_pow (C * ‖a‖) ‖v i‖ 2)
  exact ⟨w, ⟨hw_ae, hw_norm⟩, fun w' ⟨hw'_ae, _⟩ ↦
    PiLp.ext fun i ↦ wkp_eq_of_value_ae_eq (hw'_ae i) (hw_ae i)⟩

/-- **Unique Moser nonlinear smooth superposition with linear ball growth**: for `0 < d < 2m` on a
bounded Lipschitz domain `Ω ⊆ ℝ^d`, every `F ∈ C^{m+1}(ℝ^N, ℝ)` with `F 0 = 0`, and every radius
`R ≥ 0`, there exists `C_R > 0` such that every `u ∈ (W^{m,2}(Ω))^N` with `‖u‖ ≤ R` determines a
unique `w ∈ W^{m,2}(Ω)` realizing `F ∘ u` almost everywhere with `‖w‖ ≤ C_R * ‖u‖`. -/
theorem sobolev_moser_superposition_existsUnique {N : ℕ} (hd : 0 < d) (hm : d < 2 * m)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {F : (Fin N → ℝ) → ℝ} (hF : ContDiff ℝ (m + 1 : ℕ) F) (hF0 : F 0 = 0)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C_R : ℝ, 0 < C_R ∧
      ∀ u : PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m), ‖u‖ ≤ R →
        ∃! w : Wkp volume Ω 2 m,
          (Wkp.value m w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
            (fun x ↦ F (fun i ↦ Wkp.value m (u i) x)) ∧
          ‖w‖ ≤ C_R * ‖u‖ := by
  obtain ⟨C_R, _, hCR, _, hsup, _⟩ :=
    (sobolev_algebra_module_moser_superposition hd hm hΩ).2 N F hF hF0 R hR
  exact ⟨C_R, hCR, fun u hu ↦ existsUnique_wkp_of_exists (hsup u hu)⟩

/-- **Local Lipschitz continuity of Moser nonlinear smooth superposition on bounded `H^m` balls**:
for `0 < d < 2m` on a bounded Lipschitz domain `Ω ⊆ ℝ^d`, every `F ∈ C^{m+1}(ℝ^N, ℝ)` with
`F 0 = 0`, and every radius `R ≥ 0`, there exists `L_R > 0` such that any Sobolev classes
realizing `F ∘ u` and `F ∘ v` on the closed `R`-ball satisfy `‖wu - wv‖ ≤ L_R * ‖u - v‖`. -/
theorem sobolev_moser_superposition_lipschitz {N : ℕ} (hd : 0 < d) (hm : d < 2 * m)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {F : (Fin N → ℝ) → ℝ} (hF : ContDiff ℝ (m + 1 : ℕ) F) (hF0 : F 0 = 0)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ L_R : ℝ, 0 < L_R ∧
      ∀ u v : PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m), ‖u‖ ≤ R → ‖v‖ ≤ R →
        ∀ wu wv : Wkp volume Ω 2 m,
          (Wkp.value m wu : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
            (fun x ↦ F (fun i ↦ Wkp.value m (u i) x)) →
          (Wkp.value m wv : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
            (fun x ↦ F (fun i ↦ Wkp.value m (v i) x)) →
          ‖wu - wv‖ ≤ L_R * ‖u - v‖ := by
  obtain ⟨_, L_R, _, hLR, _, hlip⟩ :=
    (sobolev_algebra_module_moser_superposition hd hm hΩ).2 N F hF hF0 R hR
  exact ⟨L_R, hLR, hlip⟩

/-- **Euclidean-domain Moser smooth superposition**: for `F : EuclideanSpace ℝ (Fin N) → ℝ` of
class `C^{m+1}` with `F 0 = 0` and any `R ≥ 0`, `u ↦ F (WithLp.toLp 2 (fun i ↦ u i))` maps the
closed `R`-ball of `(W^{m,2}(Ω))^N` uniquely and locally Lipschitz-continuously into
`W^{m,2}(Ω)`. -/
theorem sobolev_moser_superposition_euclidean {N : ℕ} (hd : 0 < d) (hm : d < 2 * m)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ (m + 1 : ℕ) F) (hF0 : F 0 = 0)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C_R L_R : ℝ, 0 < C_R ∧ 0 < L_R ∧
      (∀ u : PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m), ‖u‖ ≤ R →
        ∃! w : Wkp volume Ω 2 m,
          (Wkp.value m w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
            (fun x ↦ F (WithLp.toLp 2 (fun i ↦ Wkp.value m (u i) x))) ∧
          ‖w‖ ≤ C_R * ‖u‖) ∧
      (∀ u v : PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m), ‖u‖ ≤ R → ‖v‖ ≤ R →
        ∀ wu wv : Wkp volume Ω 2 m,
          (Wkp.value m wu : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
            (fun x ↦ F (WithLp.toLp 2 (fun i ↦ Wkp.value m (u i) x))) →
          (Wkp.value m wv : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
            (fun x ↦ F (WithLp.toLp 2 (fun i ↦ Wkp.value m (v i) x))) →
          ‖wu - wv‖ ≤ L_R * ‖u - v‖) := by
  let e : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hFe : ContDiff ℝ (m + 1 : ℕ) (F ∘ e) := hF.comp e.contDiff
  have hFe0 : (F ∘ e) 0 = 0 := by simp [e, hF0]
  obtain ⟨C_R, L_R, hCR, hLR, hsup, hlip⟩ :=
    (sobolev_algebra_module_moser_superposition hd hm hΩ).2 N (F ∘ e) hFe hFe0 R hR
  exact ⟨C_R, L_R, hCR, hLR, fun u hu ↦ existsUnique_wkp_of_exists (hsup u hu), hlip⟩

/-- **Moser nonlinear smooth superposition without the vanishing-at-zero condition**: on a bounded
Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d < 2m`), for any `F ∈ C^{m+1}(ℝ^N, ℝ)` (allowing `F 0 ≠ 0`) and
any `R ≥ 0`, `u ↦ F ∘ u` maps the closed `R`-ball of `(W^{m,2}(Ω))^N` uniquely into a bounded
subset of `W^{m,2}(Ω)` and remains locally Lipschitz with constant `L_R > 0`. -/
theorem sobolev_moser_superposition_of_nonzero_origin {N : ℕ} (hd : 0 < d) (hm : d < 2 * m)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {F : (Fin N → ℝ) → ℝ} (hF : ContDiff ℝ (m + 1 : ℕ) F)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C_sup L_R : ℝ, 0 < C_sup ∧ 0 < L_R ∧
      (∀ u : PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m), ‖u‖ ≤ R →
        ∃! w : Wkp volume Ω 2 m,
          (Wkp.value m w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
            (fun x ↦ F (fun i ↦ Wkp.value m (u i) x)) ∧
          ‖w‖ ≤ C_sup) ∧
      (∀ u v : PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m), ‖u‖ ≤ R → ‖v‖ ≤ R →
        ∀ wu wv : Wkp volume Ω 2 m,
          (Wkp.value m wu : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
            (fun x ↦ F (fun i ↦ Wkp.value m (u i) x)) →
          (Wkp.value m wv : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
            (fun x ↦ F (fun i ↦ Wkp.value m (v i) x)) →
          ‖wu - wv‖ ≤ L_R * ‖u - v‖) := by
  have hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  obtain ⟨c0, hc0⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) m isOpen_univ
    (contDiffOn_const (c := F 0)) hbdd.isCompact_closure subset_closure (subset_univ _)
  let G : (Fin N → ℝ) → ℝ := fun y ↦ F y - F 0
  have hG : ContDiff ℝ (m + 1 : ℕ) G := hF.sub contDiff_const
  obtain ⟨C_R, L_R, hCR, hLR, hsup, hlip⟩ :=
    (sobolev_algebra_module_moser_superposition hd hm hΩ).2 N G hG (sub_self (F 0)) R hR
  refine ⟨C_R * R + ‖c0‖ + 1, L_R, by positivity, hLR, fun u hu ↦ ?_,
    fun u v hu hv wu wv hwu hwv ↦ ?_⟩
  · obtain ⟨wG, hwG, hnormG⟩ := hsup u hu
    refine existsUnique_wkp_of_exists ⟨wG + c0, ?_, ?_⟩
    · rw [Wkp.value_add]
      filter_upwards [Lp.coeFn_add (Wkp.value m wG) (Wkp.value m c0), hwG, hc0]
        with x hadd hGx hc
      rw [hadd, Pi.add_apply, hGx, hc]; dsimp only [G]; ring
    · calc ‖wG + c0‖ ≤ ‖wG‖ + ‖c0‖ := norm_add_le wG c0
        _ ≤ C_R * ‖u‖ + ‖c0‖ := by gcongr
        _ ≤ C_R * R + ‖c0‖ := by gcongr
        _ ≤ C_R * R + ‖c0‖ + 1 := by linarith
  · have hsubG : ∀ (z : PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m)) (wz : Wkp volume Ω 2 m),
        (Wkp.value m wz : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
          (fun x ↦ F (fun i ↦ Wkp.value m (z i) x)) →
        (Wkp.value m (wz - c0) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
          (fun x ↦ G (fun i ↦ Wkp.value m (z i) x)) := fun z wz hwz ↦ by
      have hval : Wkp.value m (wz - c0) = Wkp.value m wz - Wkp.value m c0 := by
        simpa only [Wkp.valueL_apply] using map_sub (Wkp.valueL m) wz c0
      rw [hval]
      filter_upwards [Lp.coeFn_sub (Wkp.value m wz) (Wkp.value m c0), hwz, hc0]
        with x hsub hwx hc
      rw [hsub, Pi.sub_apply, hwx, hc]
    have hdiff : wu - wv = (wu - c0) - (wv - c0) := by abel
    rw [hdiff]
    exact hlip u v hu hv (wu - c0) (wv - c0) (hsubG u wu hwu) (hsubG v wv hwv)

/-- **Supercritical Sobolev Banach algebra multiplication on Euclidean balls**: for `2 ≤ d < 2m`
and any open Euclidean ball `B(x₀, R) ⊆ ℝ^d` (`R > 0`), pointwise multiplication maps
`W^{m,2}(B(x₀, R)) × W^{m,2}(B(x₀, R))` uniquely and boundedly into `W^{m,2}(B(x₀, R))`. -/
theorem sobolev_banach_algebra_mul_ball (hd : 2 ≤ d) (hm : d < 2 * m)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    ∃ C_alg : ℝ, 0 < C_alg ∧
      ∀ u v : Wkp volume ⟨ball x₀ R, isOpen_ball⟩ 2 m,
        ∃! w : Wkp volume ⟨ball x₀ R, isOpen_ball⟩ 2 m,
          (Wkp.value m w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (ball x₀ R)]
            (fun x ↦ Wkp.value m u x * Wkp.value m v x) ∧
          ‖w‖ ≤ C_alg * ‖u‖ * ‖v‖ :=
  sobolev_banach_algebra_mul (by omega) hm
    (isBoundedCkHolderDomain_ball hd le_rfl le_rfl zero_le_one hR x₀).isBoundedLipschitzDomain

/-- **Moser nonlinear smooth superposition on Euclidean balls**: for `2 ≤ d < 2m`, any open
Euclidean ball `B(x₀, R_b) ⊆ ℝ^d` (`R_b > 0`), any `F ∈ C^{m+1}(ℝ^N, ℝ)` with `F 0 = 0`, and any
radius `R ≥ 0`, `u ↦ F ∘ u` maps the closed `R`-ball of `(W^{m,2}(B(x₀, R_b)))^N` uniquely into
`W^{m,2}(B(x₀, R_b))` with linear growth and local Lipschitz continuity. -/
theorem sobolev_moser_superposition_ball {N : ℕ} (hd : 2 ≤ d) (hm : d < 2 * m)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R_b : ℝ} (hRb : 0 < R_b)
    {F : (Fin N → ℝ) → ℝ} (hF : ContDiff ℝ (m + 1 : ℕ) F) (hF0 : F 0 = 0)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C_R L_R : ℝ, 0 < C_R ∧ 0 < L_R ∧
      (∀ u : PiLp 2 (fun _ : Fin N ↦ Wkp volume ⟨ball x₀ R_b, isOpen_ball⟩ 2 m), ‖u‖ ≤ R →
        ∃! w : Wkp volume ⟨ball x₀ R_b, isOpen_ball⟩ 2 m,
          (Wkp.value m w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (ball x₀ R_b)]
            (fun x ↦ F (fun i ↦ Wkp.value m (u i) x)) ∧
          ‖w‖ ≤ C_R * ‖u‖) ∧
      (∀ u v : PiLp 2 (fun _ : Fin N ↦ Wkp volume ⟨ball x₀ R_b, isOpen_ball⟩ 2 m),
        ‖u‖ ≤ R → ‖v‖ ≤ R →
        ∀ wu wv : Wkp volume ⟨ball x₀ R_b, isOpen_ball⟩ 2 m,
          (Wkp.value m wu : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (ball x₀ R_b)]
            (fun x ↦ F (fun i ↦ Wkp.value m (u i) x)) →
          (Wkp.value m wv : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (ball x₀ R_b)]
            (fun x ↦ F (fun i ↦ Wkp.value m (v i) x)) →
          ‖wu - wv‖ ≤ L_R * ‖u - v‖) := by
  obtain ⟨C_R, L_R, hCR, hLR, hsup, hlip⟩ :=
    (sobolev_algebra_module_moser_superposition (Ω := ⟨ball x₀ R_b, isOpen_ball⟩) (by omega) hm
      (isBoundedCkHolderDomain_ball hd le_rfl le_rfl zero_le_one hRb x₀).isBoundedLipschitzDomain).2
      N F hF hF0 R hR
  exact ⟨C_R, L_R, hCR, hLR, fun u hu ↦ existsUnique_wkp_of_exists (hsup u hu), hlip⟩

end Corollaries

end TauCeti.PDE
