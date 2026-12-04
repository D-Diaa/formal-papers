/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Variational.ClarkeCalculus
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Abstract Elliptic Hemivariational Inequalities in Hilbert Spaces

Abstract Hilbert-space elliptic hemivariational inequality (HVI) theory on finite measure spaces:
Carathéodory Clarke potentials, Lebourg bounds, a.e. weak convexity and Clarke regularity,
dominated-convergence directional differentiability of the Bochner potential functional,
well-posedness under `α_j * c_Γ ^ 2 < m_A` via proximal contractions, global energy minimization
equivalence for symmetric continuous linear operators, and critical-threshold sharpness.

## Main definitions

* `PaperLib.Variational.Hemivariational.IsClarkePotential`,
  `PaperLib.Variational.Hemivariational.IsStronglyMonotoneOp`,
  `PaperLib.Variational.Hemivariational.clarkeIntegralFunctional`,
  `PaperLib.Variational.Hemivariational.IsEllipticHVISolution`,
  `PaperLib.Variational.Hemivariational.hviEnergy`.

## Main results

All results live in `PaperLib.Variational.Hemivariational`:

* `IsClarkePotential.abs_clarkeDirDeriv_le_ae`, `IsClarkePotential.abs_sub_le_ae`,
  `IsClarkePotential.isWeaklyConvex_ae`, `IsClarkePotential.tendsto_sub_div_clarkeDirDeriv_ae`,
  `IsClarkePotential.integrable_comp`, `IsClarkePotential.integrable_clarkeDirDeriv_comp`,
  `IsClarkePotential.tendsto_integral_sub_div_clarkeDirDeriv`,
  `IsClarkePotential.convexOn_clarkeIntegralFunctional_add_sq`,
  `IsClarkePotential.continuous_clarkeIntegralFunctional`,
  `IsClarkePotential.continuous_clarkeIntegralFunctional_add_sq`.
* `PaperLib.Variational.Hemivariational.eq_of_isEllipticHVISolution`,
  `PaperLib.Variational.Hemivariational.existsUnique_isEllipticHVISolution`,
  `PaperLib.Variational.Hemivariational.isMinOn_hviEnergy_iff_isEllipticHVISolution`,
  `PaperLib.Variational.Hemivariational.strongConvexOn_hviEnergy`,
  `PaperLib.Variational.Hemivariational.strictConvexOn_hviEnergy`,
  `PaperLib.Variational.Hemivariational.convexOn_hviEnergy`,
  `PaperLib.Variational.Hemivariational.existsUnique_isMinOn_hviEnergy`,
  `PaperLib.Variational.Hemivariational.exists_nonunique_isEllipticHVISolution_at_threshold`.

## References

* W. Han and M. Sofonea, *Numerical analysis of hemivariational inequalities in contact mechanics*,
  Acta Numerica 28 (2019), 175–286, DOI `10.1017/s0962492919000023`.
* P. D. Panagiotopoulos, *Coercive and semicoercive hemivariational inequalities*, Nonlinear
  Analysis 16 (1991), no. 3, 209–231, DOI `10.1016/0362-546x(91)90224-o`.
* Z. Liu, S. Zeng, and D. Motreanu, *Partial differential hemivariational inequalities*, Advances
  in Nonlinear Analysis 7 (2016), no. 4, 571–586, DOI `10.1515/anona-2016-0102`.
* F. H. Clarke, *Optimization and Nonsmooth Analysis*, SIAM, 1990, ISBN `9780898712568`.
* G. Duvaut and J.-L. Lions, *Inequalities in Mechanics and Physics*, Springer, 1976,
  ISBN `9783642661679`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti Topology
open scoped NNReal RealInnerProductSpace

namespace PaperLib.Variational.Hemivariational

/-! ### Assumptions and Functional Definitions -/

section Defs

section ClarkePotentialDef

variable {Γ : Type*} [MeasurableSpace Γ] {m : ℕ}

/-- A potential integrand `j : Γ → EuclideanSpace ℝ (Fin m) → ℝ` satisfies the Clarke
potential assumptions on `(Γ, μ)` with growth constants `c₀, c₁ ≥ 0` and hypomonotonicity
modulus `α_j ≥ 0`. -/
def IsClarkePotential (μ : Measure Γ) (j : Γ → EuclideanSpace ℝ (Fin m) → ℝ)
    (c₀ c₁ α_j : ℝ) : Prop :=
  0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ α_j ∧
    (∀ z : EuclideanSpace ℝ (Fin m), Measurable (fun s ↦ j s z)) ∧
    (∃ z₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 μ, Integrable (fun s ↦ j s (z₀ s)) μ) ∧
    (∀ᵐ s ∂μ, LocallyLipschitz (j s)) ∧
    (∀ᵐ s ∂μ, ∀ z ξ, ξ ∈ clarkeSubdiff (j s) z → ‖ξ‖ ≤ c₀ + c₁ * ‖z‖) ∧
    (∀ᵐ s ∂μ, ∀ z₁ z₂,
      clarkeDirDeriv (j s) z₁ (z₂ - z₁) + clarkeDirDeriv (j s) z₂ (z₁ - z₂) ≤
        α_j * ‖z₁ - z₂‖ ^ 2)

/-- Definitional unfolding of `PaperLib.Variational.Hemivariational.IsClarkePotential`. -/
theorem isClarkePotential_def (μ : Measure Γ) (j : Γ → EuclideanSpace ℝ (Fin m) → ℝ)
    (c₀ c₁ α_j : ℝ) : IsClarkePotential μ j c₀ c₁ α_j ↔
      0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ α_j ∧
        (∀ z : EuclideanSpace ℝ (Fin m), Measurable (fun s ↦ j s z)) ∧
        (∃ z₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 μ, Integrable (fun s ↦ j s (z₀ s)) μ) ∧
        (∀ᵐ s ∂μ, LocallyLipschitz (j s)) ∧
        (∀ᵐ s ∂μ, ∀ z ξ, ξ ∈ clarkeSubdiff (j s) z → ‖ξ‖ ≤ c₀ + c₁ * ‖z‖) ∧
        (∀ᵐ s ∂μ, ∀ z₁ z₂,
          clarkeDirDeriv (j s) z₁ (z₂ - z₁) + clarkeDirDeriv (j s) z₂ (z₁ - z₂) ≤
            α_j * ‖z₁ - z₂‖ ^ 2) := Iff.rfl

/-- Logical characterization of `PaperLib.Variational.Hemivariational.IsClarkePotential`. -/
@[grind =]
theorem isClarkePotential_iff {μ : Measure Γ} {j : Γ → EuclideanSpace ℝ (Fin m) → ℝ}
    {c₀ c₁ α_j : ℝ} : IsClarkePotential μ j c₀ c₁ α_j ↔
      0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ α_j ∧
        (∀ z : EuclideanSpace ℝ (Fin m), Measurable (fun s ↦ j s z)) ∧
        (∃ z₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 μ, Integrable (fun s ↦ j s (z₀ s)) μ) ∧
        (∀ᵐ s ∂μ, LocallyLipschitz (j s)) ∧
        (∀ᵐ s ∂μ, ∀ z ξ, ξ ∈ clarkeSubdiff (j s) z → ‖ξ‖ ≤ c₀ + c₁ * ‖z‖) ∧
        (∀ᵐ s ∂μ, ∀ z₁ z₂,
          clarkeDirDeriv (j s) z₁ (z₂ - z₁) + clarkeDirDeriv (j s) z₂ (z₁ - z₂) ≤
            α_j * ‖z₁ - z₂‖ ^ 2) := Iff.rfl

end ClarkePotentialDef

section StronglyMonotoneDef

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- An operator `A : H → StrongDual ℝ H` is strongly monotone with modulus `m_A > 0` if
`m_A * ‖v₁ - v₂‖ ^ 2 ≤ (A v₁ - A v₂) (v₁ - v₂)` for all `v₁, v₂ : H`. -/
def IsStronglyMonotoneOp (A : H → StrongDual ℝ H) (m_A : ℝ) : Prop :=
  0 < m_A ∧ ∀ v₁ v₂ : H, m_A * ‖v₁ - v₂‖ ^ 2 ≤ (A v₁ - A v₂) (v₁ - v₂)

/-- Definitional unfolding of `PaperLib.Variational.Hemivariational.IsStronglyMonotoneOp`. -/
theorem isStronglyMonotoneOp_def (A : H → StrongDual ℝ H) (m_A : ℝ) :
    IsStronglyMonotoneOp A m_A ↔
      0 < m_A ∧ ∀ v₁ v₂ : H, m_A * ‖v₁ - v₂‖ ^ 2 ≤ (A v₁ - A v₂) (v₁ - v₂) := Iff.rfl

/-- Logical characterization of `PaperLib.Variational.Hemivariational.IsStronglyMonotoneOp`. -/
@[grind =]
theorem isStronglyMonotoneOp_iff {A : H → StrongDual ℝ H} {m_A : ℝ} :
    IsStronglyMonotoneOp A m_A ↔
      0 < m_A ∧ ∀ v₁ v₂ : H, m_A * ‖v₁ - v₂‖ ^ 2 ≤ (A v₁ - A v₂) (v₁ - v₂) := Iff.rfl

end StronglyMonotoneDef

section IntegralAndHVIDefs

variable {Γ : Type*} [MeasurableSpace Γ] {m : ℕ}

/-- The Clarke integral functional `z ↦ ∫ s, j s (z s) ∂μ` on
`Lp (EuclideanSpace ℝ (Fin m)) 2 μ`. -/
def clarkeIntegralFunctional (μ : Measure Γ) (j : Γ → EuclideanSpace ℝ (Fin m) → ℝ)
    (z : Lp (EuclideanSpace ℝ (Fin m)) 2 μ) : ℝ :=
  ∫ s, j s (z s) ∂μ

/-- Definitional formula for `PaperLib.Variational.Hemivariational.clarkeIntegralFunctional`. -/
theorem clarkeIntegralFunctional_def (μ : Measure Γ)
    (j : Γ → EuclideanSpace ℝ (Fin m) → ℝ) (z : Lp (EuclideanSpace ℝ (Fin m)) 2 μ) :
    clarkeIntegralFunctional μ j z = ∫ s, j s (z s) ∂μ := by
  rfl

end IntegralAndHVIDefs

section HVIDefs

variable {H Γ : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [MeasurableSpace Γ] {μ : Measure Γ} {m : ℕ}

/-- A point `u : H` solves the abstract elliptic hemivariational inequality associated to
`(A, γ, j, f)` if `f v ≤ A u v + ∫ s, clarkeDirDeriv (j s) (γ u s) (γ v s) ∂μ` for all
`v : H`. -/
def IsEllipticHVISolution (A : H → StrongDual ℝ H)
    (γ : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin m)) 2 μ)
    (j : Γ → EuclideanSpace ℝ (Fin m) → ℝ) (f : StrongDual ℝ H) (u : H) : Prop :=
  ∀ v : H, f v ≤ A u v + ∫ s, clarkeDirDeriv (j s) (γ u s) (γ v s) ∂μ

/-- Definitional unfolding of `PaperLib.Variational.Hemivariational.IsEllipticHVISolution`. -/
theorem isEllipticHVISolution_def (A : H → StrongDual ℝ H)
    (γ : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin m)) 2 μ)
    (j : Γ → EuclideanSpace ℝ (Fin m) → ℝ) (f : StrongDual ℝ H) (u : H) :
    IsEllipticHVISolution A γ j f u ↔
      ∀ v : H, f v ≤ A u v + ∫ s, clarkeDirDeriv (j s) (γ u s) (γ v s) ∂μ := Iff.rfl

/-- Logical characterization of `PaperLib.Variational.Hemivariational.IsEllipticHVISolution`. -/
@[grind =]
theorem isEllipticHVISolution_iff {A : H → StrongDual ℝ H}
    {γ : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin m)) 2 μ}
    {j : Γ → EuclideanSpace ℝ (Fin m) → ℝ} {f : StrongDual ℝ H} {u : H} :
    IsEllipticHVISolution A γ j f u ↔
      ∀ v : H, f v ≤ A u v + ∫ s, clarkeDirDeriv (j s) (γ u s) (γ v s) ∂μ := Iff.rfl

/-- The variational energy functional
`v ↦ (1 / 2) * A v v + (∫ s, j s (γ v s) ∂μ) - f v` associated to an elliptic hemivariational
inequality with continuous linear operator `A`. -/
def hviEnergy (A : H →L[ℝ] StrongDual ℝ H)
    (γ : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin m)) 2 μ)
    (j : Γ → EuclideanSpace ℝ (Fin m) → ℝ) (f : StrongDual ℝ H) (v : H) : ℝ :=
  (1 / 2 : ℝ) * A v v + (∫ s, j s (γ v s) ∂μ) - f v

/-- Definitional formula for `PaperLib.Variational.Hemivariational.hviEnergy`. -/
theorem hviEnergy_def (A : H →L[ℝ] StrongDual ℝ H)
    (γ : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin m)) 2 μ)
    (j : Γ → EuclideanSpace ℝ (Fin m) → ℝ) (f : StrongDual ℝ H) (v : H) :
    hviEnergy A γ j f v = (1 / 2 : ℝ) * A v v + (∫ s, j s (γ v s) ∂μ) - f v := by
  rfl

/-- Expression of `PaperLib.Variational.Hemivariational.hviEnergy` in terms of
`PaperLib.Variational.Hemivariational.clarkeIntegralFunctional`. -/
theorem hviEnergy_eq_add_clarkeIntegralFunctional (A : H →L[ℝ] StrongDual ℝ H)
    (γ : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin m)) 2 μ)
    (j : Γ → EuclideanSpace ℝ (Fin m) → ℝ) (f : StrongDual ℝ H) (v : H) :
    hviEnergy A γ j f v =
      (1 / 2 : ℝ) * A v v + clarkeIntegralFunctional μ j (γ v) - f v := by
  rfl

end HVIDefs

end Defs

/-! ### Analytical Core: Pointwise Lebourg Bounds, Weak Convexity, and Clarke Regularity -/

section PointwiseAnalysis

private lemma clarkeDirDeriv_le_of_subdiff_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {c₀ c₁ : ℝ} (hlip : LocallyLipschitz φ)
    (hbound : ∀ z ξ, ξ ∈ clarkeSubdiff φ z → ‖ξ‖ ≤ c₀ + c₁ * ‖z‖) (z w : E) :
    clarkeDirDeriv φ z w ≤ (c₀ + c₁ * ‖z‖) * ‖w‖ := by
  obtain ⟨ξ, hξ, heq⟩ :=
    exists_mem_clarkeSubdiff_apply_eq isOpen_univ hlip.locallyLipschitzOn (mem_univ z) w
  calc clarkeDirDeriv φ z w = ξ w := heq.symm
    _ ≤ ‖ξ‖ * ‖w‖ := (Real.le_norm_self _).trans (ξ.le_opNorm w)
    _ ≤ (c₀ + c₁ * ‖z‖) * ‖w‖ := mul_le_mul_of_nonneg_right (hbound z ξ hξ) (norm_nonneg w)

private lemma abs_clarkeDirDeriv_le_of_subdiff_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {c₀ c₁ : ℝ} (hlip : LocallyLipschitz φ)
    (hbound : ∀ z ξ, ξ ∈ clarkeSubdiff φ z → ‖ξ‖ ≤ c₀ + c₁ * ‖z‖) (z w : E) :
    |clarkeDirDeriv φ z w| ≤ (c₀ + c₁ * ‖z‖) * ‖w‖ := by
  have hpos := clarkeDirDeriv_le_of_subdiff_bound hlip hbound z w
  have hneg_w := clarkeDirDeriv_le_of_subdiff_bound hlip hbound z (-w)
  rw [norm_neg] at hneg_w
  have hsub := clarkeDirDeriv_add_le isOpen_univ hlip.locallyLipschitzOn (mem_univ z) w (-w)
  rw [add_neg_cancel, clarkeDirDeriv_zero_right] at hsub
  exact abs_le.2 ⟨by linarith, hpos⟩

private lemma abs_sub_le_of_subdiff_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {c₀ c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hlip : LocallyLipschitz φ) (hbound : ∀ z ξ, ξ ∈ clarkeSubdiff φ z → ‖ξ‖ ≤ c₀ + c₁ * ‖z‖)
    (z₁ z₂ : E) :
    |φ z₁ - φ z₂| ≤ (c₀ + c₁ * (‖z₁‖ + ‖z₂‖)) * ‖z₁ - z₂‖ := by
  by_cases hne : z₂ = z₁
  · subst hne; simp
  obtain ⟨τ, hτ, ξ, hξ, heq⟩ := lebourg_mvt isOpen_univ hlip.locallyLipschitzOn (subset_univ _) hne
  set w : E := z₂ + τ • (z₁ - z₂)
  have hw_norm : ‖w‖ ≤ ‖z₁‖ + ‖z₂‖ := by
    rw [show w = (1 - τ) • z₂ + τ • z₁ by simp only [w]; rw [sub_smul, one_smul, smul_sub]; abel]
    calc ‖(1 - τ) • z₂ + τ • z₁‖ ≤ ‖(1 - τ) • z₂‖ + ‖τ • z₁‖ := norm_add_le _ _
      _ = (1 - τ) * ‖z₂‖ + τ * ‖z₁‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hτ.2.le),
            Real.norm_of_nonneg hτ.1.le]
      _ ≤ 1 * ‖z₂‖ + 1 * ‖z₁‖ := by gcongr <;> linarith [hτ.1, hτ.2]
      _ = ‖z₁‖ + ‖z₂‖ := by ring
  rw [heq]
  exact (ξ.le_opNorm (z₁ - z₂)).trans
    (mul_le_mul_of_nonneg_right ((hbound w ξ hξ).trans (by gcongr)) (norm_nonneg _))

private lemma coe_clarkeDirDeriv_eq_variationalAnalysis {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} (hlip : LocallyLipschitz φ) (z v : E) :
    ((clarkeDirDeriv φ z v : ℝ) : EReal) = VariationalAnalysis.clarkeDirDeriv φ z v := by
  obtain ⟨K, hK⟩ :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hlip z
  have hfin := hK.coe_toReal_clarkeDirDeriv v
  have hle_bd := isBoundedUnder_le_clarkeDirDeriv isOpen_univ hlip.locallyLipschitzOn
    (mem_univ z) v
  have hcob_bd := isCoboundedUnder_le_clarkeDirDeriv isOpen_univ hlip.locallyLipschitzOn
    (mem_univ z) v
  have hereal_cob : (𝓝 z ×ˢ 𝓝[>] (0 : ℝ)).IsCoboundedUnder (· ≤ ·)
      (fun p : E × ℝ ↦ (((φ (p.1 + p.2 • v) - φ p.1) / p.2 : ℝ) : EReal)) :=
    Filter.IsBoundedUnder.isCoboundedUnder_le ⟨⊥, Eventually.of_forall fun _ ↦ bot_le⟩
  refine le_antisymm ?_ ?_
  · rw [← hfin, EReal.coe_le_coe_iff]
    refine le_of_forall_gt_imp_ge_of_dense fun a ha ↦ ?_
    have hlt : VariationalAnalysis.clarkeDirDeriv φ z v < (a : EReal) := by
      rw [← hfin, EReal.coe_lt_coe_iff]; exact ha
    have hev : ∀ᶠ p : E × ℝ in 𝓝 z ×ˢ 𝓝[>] (0 : ℝ),
        (((φ (p.1 + p.2 • v) - φ p.1) / p.2 : ℝ) : EReal) < (a : EReal) :=
      Filter.eventually_lt_of_limsup_lt
        (by simpa [VariationalAnalysis.clarkeDirDeriv_def] using hlt)
    rw [clarkeDirDeriv_def]
    exact Filter.limsup_le_of_le hcob_bd (hev.mono fun p hp ↦ (EReal.coe_lt_coe_iff.1 hp).le)
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    induction b using EReal.rec with
    | bot => exact False.elim (not_lt_bot hb)
    | top => exact le_top
    | coe a =>
      rw [EReal.coe_lt_coe_iff] at hb
      have hev : ∀ᶠ p : E × ℝ in 𝓝 z ×ˢ 𝓝[>] (0 : ℝ),
          (φ (p.1 + p.2 • v) - φ p.1) / p.2 < a :=
        Filter.eventually_lt_of_limsup_lt (by simpa [clarkeDirDeriv_def] using hb) hle_bd
      rw [VariationalAnalysis.clarkeDirDeriv_def]
      exact Filter.limsup_le_of_le hereal_cob (hev.mono fun p hp ↦ EReal.coe_le_coe_iff.2 hp.le)

private lemma clarkeSubdiff_eq_variationalAnalysis {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} (hlip : LocallyLipschitz φ) (z : E) :
    clarkeSubdiff φ z = VariationalAnalysis.clarkeSubdiff φ z := by
  ext ξ
  rw [mem_clarkeSubdiff_iff, VariationalAnalysis.mem_clarkeSubdiff_iff]
  exact forall_congr' fun v ↦ by
    rw [← coe_clarkeDirDeriv_eq_variationalAnalysis hlip z v, EReal.coe_le_coe_iff]

private lemma isWeaklyConvex_of_clarkeDirDeriv_hypomonotone {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {φ : E → ℝ} {α_j : ℝ} (hlip : LocallyLipschitz φ)
    (hmono : ∀ z₁ z₂ : E,
      clarkeDirDeriv φ z₁ (z₂ - z₁) + clarkeDirDeriv φ z₂ (z₁ - z₂) ≤ α_j * ‖z₁ - z₂‖ ^ 2) :
    NonsmoothOptimization.IsWeaklyConvex α_j φ := by
  have hloc : ∀ x : E, VariationalAnalysis.IsLocallyLipschitzAt φ x :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hlip
  refine ((NonsmoothOptimization.isWeaklyConvex_tfae hloc).out 4 1).mp ?_
  intro x y v hv w hw
  rw [NonsmoothOptimization.mem_clarkeGradSet_iff,
    ← clarkeSubdiff_eq_variationalAnalysis hlip x, mem_clarkeSubdiff_iff] at hv
  rw [NonsmoothOptimization.mem_clarkeGradSet_iff,
    ← clarkeSubdiff_eq_variationalAnalysis hlip y, mem_clarkeSubdiff_iff] at hw
  have hv' := hv (y - x)
  have hw' := hw (x - y)
  simp only [InnerProductSpace.toDual_apply_apply] at hv' hw'
  have hsum := (add_le_add hv' hw').trans (hmono x y)
  have hinner : ⟪v, y - x⟫ + ⟪w, x - y⟫ = -⟪v - w, x - y⟫ := by
    rw [show y - x = -(x - y) by abel, inner_neg_right, inner_sub_left]; ring
  linarith

private lemma tendsto_sub_div_clarkeDirDeriv_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) (hcont : Continuous g)
    (z w : E) :
    Tendsto (fun t : ℝ ↦ (g (z + t • w) - g z) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (clarkeDirDeriv g z w)) := by
  have hlip : LocallyLipschitz g :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.2 fun _ ↦
      VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hg hcont.continuousAt
  obtain ⟨ξ, hξ, heq⟩ :=
    exists_mem_clarkeSubdiff_apply_eq isOpen_univ hlip.locallyLipschitzOn (mem_univ z) w
  have hξ_sub :
      ξ ∈ subdifferential (VariationalAnalysis.evalPairing E) (fun y ↦ (g y : EReal)) z := by
    rw [← VariationalAnalysis.clarkeSubdiff_eq_subdifferential_of_convexOn hg hcont.continuousAt,
      ← clarkeSubdiff_eq_variationalAnalysis hlip z]
    exact hξ
  have h_lower : ∀ t : ℝ, 0 < t → clarkeDirDeriv g z w ≤ (g (z + t • w) - g z) / t := by
    intro t ht
    have hmem := (mem_subdifferential_coe_iff (VariationalAnalysis.evalPairing E) g).1 hξ_sub
      (z + t • w)
    rw [VariationalAnalysis.evalPairing_apply, add_sub_cancel_left, ξ.map_smul, smul_eq_mul]
      at hmem
    rw [← heq, le_div_iff₀ ht]; linarith
  have h_bd := isBoundedUnder_le_clarkeDirDeriv isOpen_univ hlip.locallyLipschitzOn (mem_univ z) w
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hev_prod : ∀ᶠ p : E × ℝ in 𝓝 z ×ˢ 𝓝[>] (0 : ℝ),
      (g (p.1 + p.2 • w) - g p.1) / p.2 < clarkeDirDeriv g z w + ε :=
    Filter.eventually_lt_of_limsup_lt (by rw [clarkeDirDeriv_def]; linarith) h_bd
  have hslice : Tendsto (fun t : ℝ ↦ (z, t)) (𝓝[>] (0 : ℝ)) (𝓝 z ×ˢ 𝓝[>] (0 : ℝ)) :=
    (tendsto_const_nhds (x := z)).prodMk tendsto_id
  filter_upwards [hslice.eventually hev_prod, self_mem_nhdsWithin (s := Ioi (0 : ℝ))]
    with t ht_upper ht_pos
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [h_lower t ht_pos], by linarith⟩

private lemma hasStrictFDerivAt_half_norm_sq_local {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) (z : E) :
    HasStrictFDerivAt (fun y : E ↦ (c / 2) * ‖y‖ ^ 2) (innerSL ℝ (c • z)) z := by
  convert (hasStrictFDerivAt_norm_sq z).const_mul (c / 2) using 1
  ext u; simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]; ring

private lemma locallyLipschitz_half_norm_sq_local {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) :
    LocallyLipschitz (fun y : E ↦ (c / 2) * ‖y‖ ^ 2) := fun x ↦ by
  obtain ⟨K, U, hU, hK⟩ := (hasStrictFDerivAt_half_norm_sq_local c x).exists_lipschitzOnWith
  exact ⟨K, U, hU, hK⟩

private lemma clarkeDirDeriv_add_strict_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ h : E → ℝ} {h' : E →L[ℝ] ℝ} (hφ : LocallyLipschitz φ)
    (hh_lip : LocallyLipschitz h) (z w : E) (hh : HasStrictFDerivAt h h' z) :
    clarkeDirDeriv (φ + h) z w = clarkeDirDeriv φ z w + h' w := by
  have h1 : clarkeDirDeriv (φ + h) z w ≤ clarkeDirDeriv φ z w + h' w := by
    have hadd := clarkeDirDeriv_add_fun_le isOpen_univ hφ.locallyLipschitzOn
      hh_lip.locallyLipschitzOn (mem_univ z) w
    rwa [clarkeDirDeriv_eq_of_hasStrictFDerivAt hh w] at hadd
  have h2 : clarkeDirDeriv φ z w ≤ clarkeDirDeriv (φ + h) z w - h' w := by
    have hsub : (fun x ↦ φ x + h x) + -h = φ := by ext x; simp
    have hadd := clarkeDirDeriv_add_fun_le isOpen_univ (hφ.add hh_lip).locallyLipschitzOn
      hh_lip.neg.locallyLipschitzOn (mem_univ z) w
    rw [hsub, clarkeDirDeriv_eq_of_hasStrictFDerivAt hh.neg w, neg_apply] at hadd
    change clarkeDirDeriv φ z w ≤ clarkeDirDeriv (φ + h) z w + -h' w at hadd
    linarith
  linarith

private lemma tendsto_sub_div_clarkeDirDeriv_of_isWeaklyConvex {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {φ : E → ℝ} {α_j : ℝ}
    (hwc : NonsmoothOptimization.IsWeaklyConvex α_j φ) (hlip : LocallyLipschitz φ) (z w : E) :
    Tendsto (fun t : ℝ ↦ (φ (z + t • w) - φ z) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (clarkeDirDeriv φ z w)) := by
  let q : E → ℝ := fun y ↦ (α_j / 2) * ‖y‖ ^ 2
  let g : E → ℝ := φ + q
  have hg_conv : ConvexOn ℝ Set.univ g := NonsmoothOptimization.isWeaklyConvex_iff.1 hwc
  have hg_cont : Continuous g := hlip.continuous.add (continuous_const.mul (continuous_norm.pow 2))
  have hq_strict := hasStrictFDerivAt_half_norm_sq_local α_j z
  have hg_dir : clarkeDirDeriv g z w = clarkeDirDeriv φ z w + α_j * ⟪z, w⟫ := by
    have h := clarkeDirDeriv_add_strict_local hlip (locallyLipschitz_half_norm_sq_local α_j)
      z w hq_strict
    simpa only [innerSL_apply_apply, real_inner_smul_left] using h
  have hlim_g := tendsto_sub_div_clarkeDirDeriv_of_convex hg_conv hg_cont z w
  have hlim_q : Tendsto (fun t : ℝ ↦ (q (z + t • w) - q z) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (α_j * ⟪z, w⟫)) := by
    have hcont_lin : Continuous (fun t : ℝ ↦ α_j * ⟪z, w⟫ + (α_j / 2) * ‖w‖ ^ 2 * t) :=
      continuous_const.add (continuous_const.mul continuous_id)
    have h0 : Tendsto (fun t : ℝ ↦ α_j * ⟪z, w⟫ + (α_j / 2) * ‖w‖ ^ 2 * t)
        (𝓝 (0 : ℝ)) (𝓝 (α_j * ⟪z, w⟫)) := by
      simpa using hcont_lin.tendsto (0 : ℝ)
    refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    simp only [q, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le,
      mul_pow]
    field_simp [ht.ne']
    ring
  have hsub := hlim_g.sub hlim_q
  rw [hg_dir, add_sub_cancel_right] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t _
  simp only [g, Pi.add_apply]; ring

end PointwiseAnalysis

/-! ### Analytical Core on `Lp`: Weak Convexity, Integrability, DCT, and Convexity -/

section LpAnalysis

variable {Γ : Type*} [MeasurableSpace Γ] {μ : Measure Γ} {m : ℕ}
  {j : Γ → EuclideanSpace ℝ (Fin m) → ℝ} {c₀ c₁ α_j : ℝ}

/-- Pointwise Lebourg bound on the Clarke directional derivative under `IsClarkePotential`. -/
theorem IsClarkePotential.abs_clarkeDirDeriv_le_ae
    (hj : IsClarkePotential μ j c₀ c₁ α_j) :
    ∀ᵐ s ∂μ, ∀ z w : EuclideanSpace ℝ (Fin m),
      |clarkeDirDeriv (j s) z w| ≤ (c₀ + c₁ * ‖z‖) * ‖w‖ := by
  filter_upwards [hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1] with s hlip hbound z w
  exact abs_clarkeDirDeriv_le_of_subdiff_bound hlip hbound z w

/-- Pointwise quadratic Lipschitz growth of `j s` under `IsClarkePotential`. -/
theorem IsClarkePotential.abs_sub_le_ae
    (hj : IsClarkePotential μ j c₀ c₁ α_j) :
    ∀ᵐ s ∂μ, ∀ z₁ z₂ : EuclideanSpace ℝ (Fin m),
      |j s z₁ - j s z₂| ≤ (c₀ + c₁ * (‖z₁‖ + ‖z₂‖)) * ‖z₁ - z₂‖ := by
  filter_upwards [hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1] with s hlip hbound z₁ z₂
  exact abs_sub_le_of_subdiff_bound hj.2.1 hlip hbound z₁ z₂

/-- Almost-everywhere `α_j`-weak convexity of `j s` under `IsClarkePotential`. -/
theorem IsClarkePotential.isWeaklyConvex_ae
    (hj : IsClarkePotential μ j c₀ c₁ α_j) :
    ∀ᵐ s ∂μ, NonsmoothOptimization.IsWeaklyConvex α_j (j s) := by
  filter_upwards [hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.2] with s hlip hmono
  exact isWeaklyConvex_of_clarkeDirDeriv_hypomonotone hlip hmono

/-- Almost-everywhere Clarke regularity of `j s`: directional difference quotients converge along
`𝓝[>] (0 : ℝ)` to `TauCeti.clarkeDirDeriv (j s) z w`. -/
theorem IsClarkePotential.tendsto_sub_div_clarkeDirDeriv_ae
    (hj : IsClarkePotential μ j c₀ c₁ α_j) :
    ∀ᵐ s ∂μ, ∀ z w : EuclideanSpace ℝ (Fin m),
      Tendsto (fun t : ℝ ↦ (j s (z + t • w) - j s z) / t) (𝓝[>] (0 : ℝ))
        (𝓝 (clarkeDirDeriv (j s) z w)) := by
  filter_upwards [hj.isWeaklyConvex_ae, hj.2.2.2.2.2.1] with s hwc hlip z w
  exact tendsto_sub_div_clarkeDirDeriv_of_isWeaklyConvex hwc hlip z w

private lemma aestronglyMeasurable_comp_of_caratheodory
    (hmeas : ∀ z : EuclideanSpace ℝ (Fin m), Measurable (fun s ↦ j s z))
    (hlip : ∀ᵐ s ∂μ, LocallyLipschitz (j s))
    {u : Γ → EuclideanSpace ℝ (Fin m)} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun s ↦ j s (u s)) μ := by
  classical
  borelize (EuclideanSpace ℝ (Fin m))
  have hcont_ae : ∀ᵐ s ∂μ, Continuous (j s) := hlip.mono fun s hs ↦ hs.continuous
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.1 hcont_ae)
  let j' : EuclideanSpace ℝ (Fin m) → Γ → ℝ := fun z s ↦ if s ∈ N then 0 else j s z
  have hj'_cont : ∀ s : Γ, Continuous (fun z ↦ j' z s) := fun s ↦ by
    by_cases hs : s ∈ N
    · simp [j', hs, continuous_const]
    · have hmem : Continuous (j s) := by by_contra hnot; exact hs (hN_sub hnot)
      simpa [j', hs] using hmem
  have hj'_meas : ∀ z : EuclideanSpace ℝ (Fin m), Measurable (j' z) := fun z ↦
    Measurable.ite hN_meas measurable_const (hmeas z)
  have huncurry : Measurable (Function.uncurry j') :=
    measurable_uncurry_of_continuous_of_measurable hj'_cont hj'_meas
  have hcomp : AEStronglyMeasurable (fun s ↦ j' (hu.mk u s) s) μ :=
    (huncurry.comp (hu.stronglyMeasurable_mk.measurable.prodMk measurable_id)).aestronglyMeasurable
  refine hcomp.congr ?_
  filter_upwards [hu.ae_eq_mk, compl_mem_ae_iff.2 hN_zero] with s hsu hsN
  have hsN' : s ∉ N := hsN
  simp [j', hsN', hsu]

private lemma integrable_norm_lp [IsFiniteMeasure μ] (z : Lp (EuclideanSpace ℝ (Fin m)) 2 μ) :
    Integrable (fun s ↦ ‖z s‖) μ :=
  (memLp_one_iff_integrable.1 ((Lp.memLp z).mono_exponent (by norm_num))).norm

private lemma integrable_norm_sq_lp
    (z : Lp (EuclideanSpace ℝ (Fin m)) 2 μ) :
    Integrable (fun s ↦ ‖z s‖ ^ 2) μ :=
  (Lp.memLp z).norm.integrable_sq

/-- Under `IsClarkePotential` and `[IsFiniteMeasure μ]`, the composition `s ↦ j s (z s)` is
`μ`-integrable for every `z : Lp (EuclideanSpace ℝ (Fin m)) 2 μ`. -/
theorem IsClarkePotential.integrable_comp [IsFiniteMeasure μ]
    (hj : IsClarkePotential μ j c₀ c₁ α_j) (z : Lp (EuclideanSpace ℝ (Fin m)) 2 μ) :
    Integrable (fun s ↦ j s (z s)) μ := by
  obtain ⟨z₀, hz₀⟩ := hj.2.2.2.2.1
  have hmeas := aestronglyMeasurable_comp_of_caratheodory hj.2.2.2.1 hj.2.2.2.2.2.1
    (Lp.aestronglyMeasurable z)
  let dom : Γ → ℝ := fun s ↦
    |j s (z₀ s)| + c₀ * (‖z s‖ + ‖z₀ s‖) + 2 * c₁ * (‖z s‖ ^ 2 + ‖z₀ s‖ ^ 2)
  have hdom_int : Integrable dom μ :=
    (hz₀.abs.add (((integrable_norm_lp z).add (integrable_norm_lp z₀)).const_mul c₀)).add
      (((integrable_norm_sq_lp z).add (integrable_norm_sq_lp z₀)).const_mul (2 * c₁))
  refine hdom_int.mono' hmeas ?_
  filter_upwards [hj.abs_sub_le_ae] with s hs
  have hsub := hs (z s) (z₀ s)
  have htri1 : |j s (z s)| ≤ |j s (z₀ s)| + |j s (z s) - j s (z₀ s)| := by
    linarith [abs_sub_abs_le_abs_sub (j s (z s)) (j s (z₀ s))]
  have htri2 : ‖z s - z₀ s‖ ≤ ‖z s‖ + ‖z₀ s‖ := norm_sub_le (z s) (z₀ s)
  have hsq : (‖z s‖ + ‖z₀ s‖) ^ 2 ≤ 2 * (‖z s‖ ^ 2 + ‖z₀ s‖ ^ 2) := by
    nlinarith [sq_nonneg (‖z s‖ - ‖z₀ s‖)]
  have hpos_coeff : 0 ≤ c₀ + c₁ * (‖z s‖ + ‖z₀ s‖) :=
    add_nonneg hj.1 (mul_nonneg hj.2.1 (add_nonneg (norm_nonneg (z s)) (norm_nonneg (z₀ s))))
  have h1 := mul_le_mul_of_nonneg_left htri2 hpos_coeff
  have h2 : c₁ * (‖z s‖ + ‖z₀ s‖) * (‖z s‖ + ‖z₀ s‖) ≤ 2 * c₁ * (‖z s‖ ^ 2 + ‖z₀ s‖ ^ 2) := by
    calc c₁ * (‖z s‖ + ‖z₀ s‖) * (‖z s‖ + ‖z₀ s‖) = c₁ * (‖z s‖ + ‖z₀ s‖) ^ 2 := by ring
      _ ≤ c₁ * (2 * (‖z s‖ ^ 2 + ‖z₀ s‖ ^ 2)) := mul_le_mul_of_nonneg_left hsq hj.2.1
      _ = 2 * c₁ * (‖z s‖ ^ 2 + ‖z₀ s‖ ^ 2) := by ring
  dsimp [dom]
  linarith [show (c₀ + c₁ * (‖z s‖ + ‖z₀ s‖)) * (‖z s‖ + ‖z₀ s‖) =
    c₀ * (‖z s‖ + ‖z₀ s‖) + c₁ * (‖z s‖ + ‖z₀ s‖) * (‖z s‖ + ‖z₀ s‖) by ring]

/-- Under `IsClarkePotential` and `[IsFiniteMeasure μ]`, the directional derivative integrand
`s ↦ clarkeDirDeriv (j s) (z s) (w s)` is `μ`-integrable for all
`z, w : Lp (EuclideanSpace ℝ (Fin m)) 2 μ`. -/
theorem IsClarkePotential.integrable_clarkeDirDeriv_comp [IsFiniteMeasure μ]
    (hj : IsClarkePotential μ j c₀ c₁ α_j)
    (z w : Lp (EuclideanSpace ℝ (Fin m)) 2 μ) :
    Integrable (fun s ↦ clarkeDirDeriv (j s) (z s) (w s)) μ := by
  let F : ℕ → Γ → ℝ := fun n s ↦
    (j s (z s + ((1 : ℝ) / (n + 1)) • w s) - j s (z s)) / ((1 : ℝ) / (n + 1))
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := fun n ↦ by
    have hz_w := (Lp.aestronglyMeasurable z).add
      ((Lp.aestronglyMeasurable w).const_smul ((1 : ℝ) / (n + 1)))
    have h1 := aestronglyMeasurable_comp_of_caratheodory hj.2.2.2.1 hj.2.2.2.2.2.1 hz_w
    have h2 := aestronglyMeasurable_comp_of_caratheodory hj.2.2.2.1 hj.2.2.2.2.2.1
      (Lp.aestronglyMeasurable z)
    have hdiv : (fun s ↦ (j s (z s + ((1 : ℝ) / (n + 1)) • w s) - j s (z s)) *
        ((1 : ℝ) / (n + 1))⁻¹) = F n := by ext s; simp only [F, div_eq_mul_inv]
    rw [← hdiv]; exact (h1.sub h2).mul aestronglyMeasurable_const
  have h_lim : ∀ᵐ s ∂μ, Tendsto (fun n : ℕ ↦ F n s) atTop
      (𝓝 (clarkeDirDeriv (j s) (z s) (w s))) := by
    have ht_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n ↦ by rw [Set.mem_Ioi]; positivity⟩
    filter_upwards [hj.tendsto_sub_div_clarkeDirDeriv_ae] with s hs
    exact (hs (z s) (w s)).comp ht_tend
  have hmeas_dir := aestronglyMeasurable_of_tendsto_ae atTop hF_meas h_lim
  let dom : Γ → ℝ := fun s ↦ c₀ * ‖w s‖ + c₁ * (‖z s‖ ^ 2 + ‖w s‖ ^ 2)
  have hdom_int : Integrable dom μ :=
    ((integrable_norm_lp w).const_mul c₀).add
      (((integrable_norm_sq_lp z).add (integrable_norm_sq_lp w)).const_mul c₁)
  refine hdom_int.mono' hmeas_dir ?_
  filter_upwards [hj.abs_clarkeDirDeriv_le_ae] with s hs
  have h1 := hs (z s) (w s)
  have h2 : ‖z s‖ * ‖w s‖ ≤ ‖z s‖ ^ 2 + ‖w s‖ ^ 2 := by nlinarith [sq_nonneg (‖z s‖ - ‖w s‖)]
  have h3 : c₀ * ‖w s‖ + c₁ * (‖z s‖ * ‖w s‖) ≤ dom s := by dsimp [dom]; gcongr; exact hj.2.1
  rw [Real.norm_eq_abs]
  linarith [show (c₀ + c₁ * ‖z s‖) * ‖w s‖ = c₀ * ‖w s‖ + c₁ * (‖z s‖ * ‖w s‖) by ring]

/-- Directional differentiability of `clarkeIntegralFunctional μ j` along positive rays via
Lebesgue dominated convergence. -/
theorem IsClarkePotential.tendsto_integral_sub_div_clarkeDirDeriv [IsFiniteMeasure μ]
    (hj : IsClarkePotential μ j c₀ c₁ α_j)
    (z w : Lp (EuclideanSpace ℝ (Fin m)) 2 μ) :
    Tendsto
      (fun t : ℝ ↦
        (clarkeIntegralFunctional μ j (z + t • w) - clarkeIntegralFunctional μ j z) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ s, clarkeDirDeriv (j s) (z s) (w s) ∂μ)) := by
  let G : ℝ → Γ → ℝ := fun t s ↦ (j s (z s + t • w s) - j s (z s)) / t
  let bound : Γ → ℝ := fun s ↦
    c₀ * ‖w s‖ + 2 * c₁ * (‖z s‖ ^ 2 + ‖w s‖ ^ 2) + c₁ * ‖w s‖ ^ 2
  have hG_meas : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (G t) μ :=
    Eventually.of_forall fun t ↦ by
      have hz_w := (Lp.aestronglyMeasurable z).add ((Lp.aestronglyMeasurable w).const_smul t)
      have h1 := aestronglyMeasurable_comp_of_caratheodory hj.2.2.2.1 hj.2.2.2.2.2.1 hz_w
      have h2 := aestronglyMeasurable_comp_of_caratheodory hj.2.2.2.1 hj.2.2.2.2.2.1
        (Lp.aestronglyMeasurable z)
      have hdiv : (fun s ↦ (j s (z s + t • w s) - j s (z s)) * t⁻¹) = G t := by
        ext s; simp only [G, div_eq_mul_inv]
      rw [← hdiv]; exact (h1.sub h2).mul aestronglyMeasurable_const
  have hbound_int : Integrable bound μ :=
    (((integrable_norm_lp w).const_mul c₀).add
      (((integrable_norm_sq_lp z).add (integrable_norm_sq_lp w)).const_mul (2 * c₁))).add
      ((integrable_norm_sq_lp w).const_mul c₁)
  have h_bound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ᵐ s ∂μ, ‖G t s‖ ≤ bound s := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    filter_upwards [hj.abs_sub_le_ae] with s hs
    have hsub := hs (z s + t • w s) (z s)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le] at hsub
    have hzn : ‖z s + t • w s‖ ≤ ‖z s‖ + ‖w s‖ := (norm_add_le _ _).trans (by
      rw [norm_smul, Real.norm_of_nonneg ht0.le]
      exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg (w s)) ht1.le))
    have hdiv : |G t s| ≤ (c₀ + c₁ * (2 * ‖z s‖ + ‖w s‖)) * ‖w s‖ := by
      simp only [G, abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
      have hcoeff : c₀ + c₁ * (‖z s + t • w s‖ + ‖z s‖) ≤ c₀ + c₁ * (2 * ‖z s‖ + ‖w s‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (show ‖z s + t • w s‖ + ‖z s‖ ≤ 2 * ‖z s‖ + ‖w s‖ by linarith) hj.2.1)
      have hmul := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg ht0.le (norm_nonneg (w s)))
      linarith [hsub.trans hmul, show (c₀ + c₁ * (2 * ‖z s‖ + ‖w s‖)) * (t * ‖w s‖) =
        (c₀ + c₁ * (2 * ‖z s‖ + ‖w s‖)) * ‖w s‖ * t by ring]
    have hzw : ‖z s‖ * ‖w s‖ ≤ ‖z s‖ ^ 2 + ‖w s‖ ^ 2 := by nlinarith [sq_nonneg (‖z s‖ - ‖w s‖)]
    have h1 : 2 * c₁ * (‖z s‖ * ‖w s‖) ≤ 2 * c₁ * (‖z s‖ ^ 2 + ‖w s‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hzw (by linarith [hj.2.1])
    dsimp [bound] at h1 ⊢
    change |G t s| ≤ _
    linarith [hdiv, show (c₀ + c₁ * (2 * ‖z s‖ + ‖w s‖)) * ‖w s‖ =
      c₀ * ‖w s‖ + 2 * c₁ * (‖z s‖ * ‖w s‖) + c₁ * ‖w s‖ ^ 2 by ring]
  have h_lim : ∀ᵐ s ∂μ, Tendsto (fun t : ℝ ↦ G t s) (𝓝[>] (0 : ℝ))
      (𝓝 (clarkeDirDeriv (j s) (z s) (w s))) := by
    filter_upwards [hj.tendsto_sub_div_clarkeDirDeriv_ae] with s hs; exact hs (z s) (w s)
  refine (tendsto_integral_filter_of_dominated_convergence bound hG_meas h_bound hbound_int
    h_lim).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t _
  have hztw_ae : (fun s ↦ j s ((z + t • w) s)) =ᵐ[μ] fun s ↦ j s (z s + t • w s) := by
    filter_upwards [Lp.coeFn_add z (t • w), Lp.coeFn_smul t w] with s hadd hsmul
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply]
  have hint1 : Integrable (fun s ↦ j s (z s + t • w s)) μ :=
    (hj.integrable_comp (z + t • w)).congr hztw_ae
  rw [clarkeIntegralFunctional_def, clarkeIntegralFunctional_def, integral_congr_ae hztw_ae,
    ← integral_sub hint1 (hj.integrable_comp z), ← integral_div]

private lemma norm_sq_lp_eq_integral (z : Lp (EuclideanSpace ℝ (Fin m)) 2 μ) :
    ‖z‖ ^ 2 = ∫ s, ‖z s‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun s ↦ real_inner_self_eq_norm_sq _)

/-- Global convexity of the quadratically shifted integral functional
`z ↦ clarkeIntegralFunctional μ j z + (α_j / 2) * ‖z‖ ^ 2`. -/
theorem IsClarkePotential.convexOn_clarkeIntegralFunctional_add_sq [IsFiniteMeasure μ]
    (hj : IsClarkePotential μ j c₀ c₁ α_j) :
    ConvexOn ℝ Set.univ
      (fun z : Lp (EuclideanSpace ℝ (Fin m)) 2 μ ↦
        clarkeIntegralFunctional μ j z + (α_j / 2) * ‖z‖ ^ 2) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hint_g : ∀ z : Lp (EuclideanSpace ℝ (Fin m)) 2 μ,
      Integrable (fun s ↦ j s (z s) + (α_j / 2) * ‖z s‖ ^ 2) μ := fun z ↦
    (hj.integrable_comp z).add ((integrable_norm_sq_lp z).const_mul (α_j / 2))
  have heq : ∀ z : Lp (EuclideanSpace ℝ (Fin m)) 2 μ,
      clarkeIntegralFunctional μ j z + (α_j / 2) * ‖z‖ ^ 2 =
        ∫ s, (j s (z s) + (α_j / 2) * ‖z s‖ ^ 2) ∂μ := fun z ↦ by
    rw [clarkeIntegralFunctional_def, norm_sq_lp_eq_integral,
      ← integral_const_mul, ← integral_add (hj.integrable_comp z)
        ((integrable_norm_sq_lp z).const_mul (α_j / 2))]
  rw [heq (a • z₁ + b • z₂), heq z₁, heq z₂, ← integral_const_mul a, ← integral_const_mul b,
    ← integral_add ((hint_g z₁).const_mul a) ((hint_g z₂).const_mul b)]
  refine integral_mono_ae (hint_g (a • z₁ + b • z₂))
    (((hint_g z₁).const_mul a).add ((hint_g z₂).const_mul b)) ?_
  filter_upwards [hj.isWeaklyConvex_ae, Lp.coeFn_add (a • z₁) (b • z₂),
    Lp.coeFn_smul a z₁, Lp.coeFn_smul b z₂] with s hwc hadd hsm1 hsm2
  have hcomb : (a • z₁ + b • z₂) s = a • z₁ s + b • z₂ s := by
    rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, hsm2, Pi.smul_apply]
  rw [hcomb]
  exact (NonsmoothOptimization.isWeaklyConvex_iff.1 hwc).2 (mem_univ _) (mem_univ _) ha hb hab

/-- Continuity of `clarkeIntegralFunctional μ j` on `Lp (EuclideanSpace ℝ (Fin m)) 2 μ`. -/
theorem IsClarkePotential.continuous_clarkeIntegralFunctional [IsFiniteMeasure μ]
    (hj : IsClarkePotential μ j c₀ c₁ α_j) :
    Continuous (clarkeIntegralFunctional μ j) := by
  refine continuous_iff_continuousAt.2 fun z₁ ↦ Metric.continuousAt_iff.2 fun ε hε ↦ ?_
  have hc₀_mem : MemLp (fun _ : Γ ↦ c₀) 2 μ := memLp_const c₀
  let u₀ : Lp ℝ 2 μ := hc₀_mem.toLp (fun _ ↦ c₀)
  let M : ℝ := ‖u₀‖ + c₁ * (2 * ‖z₁‖ + 1) + 1
  have hM : 0 < M := by have hc₁ := hj.2.1; dsimp [M]; positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun {z₂} hz₂ ↦ ?_⟩
  rw [dist_eq_norm] at hz₂
  have hz₂_norm : ‖z₂‖ ≤ ‖z₁‖ + 1 := by
    calc ‖z₂‖ = ‖z₁ + (z₂ - z₁)‖ := by rw [add_sub_cancel]
      _ ≤ ‖z₁‖ + ‖z₂ - z₁‖ := norm_add_le _ _
      _ ≤ ‖z₁‖ + 1 := by gcongr; exact (hz₂.trans_le (min_le_left _ _)).le
  let ufun : Γ → ℝ := fun s ↦ c₀ + c₁ * (‖z₂ s‖ + ‖z₁ s‖)
  have hu_mem : MemLp ufun 2 μ :=
    hc₀_mem.add (((Lp.memLp z₂).norm.add (Lp.memLp z₁).norm).const_mul c₁)
  let u : Lp ℝ 2 μ := hu_mem.toLp ufun
  let u₁ : Lp ℝ 2 μ := (Lp.memLp z₁).norm.toLp (fun s ↦ ‖z₁ s‖)
  let u₂ : Lp ℝ 2 μ := (Lp.memLp z₂).norm.toLp (fun s ↦ ‖z₂ s‖)
  have hu₁_norm : ‖u₁‖ = ‖z₁‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm z₁ (Lp.aestronglyMeasurable z₁)]
  have hu₂_norm : ‖u₂‖ = ‖z₂‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm z₂ (Lp.aestronglyMeasurable z₂)]
  have hu_eq : u = u₀ + c₁ • (u₂ + u₁) := by
    ext1
    filter_upwards [hu_mem.coeFn_toLp, Lp.coeFn_add u₀ (c₁ • (u₂ + u₁)),
      Lp.coeFn_smul c₁ (u₂ + u₁), Lp.coeFn_add u₂ u₁, hc₀_mem.coeFn_toLp,
      (Lp.memLp z₂).norm.coeFn_toLp, (Lp.memLp z₁).norm.coeFn_toLp] with s hu h1 h2 h3 h4 h5 h6
    rw [hu, h1, Pi.add_apply, h2, Pi.smul_apply, h3, Pi.add_apply, h4, h5, h6, smul_eq_mul]
  have hu_norm : ‖u‖ ≤ ‖u₀‖ + c₁ * (‖z₂‖ + ‖z₁‖) := by
    calc ‖u‖ = ‖u₀ + c₁ • (u₂ + u₁)‖ := by rw [hu_eq]
      _ ≤ ‖u₀‖ + ‖c₁ • (u₂ + u₁)‖ := norm_add_le _ _
      _ = ‖u₀‖ + c₁ * ‖u₂ + u₁‖ := by rw [norm_smul, Real.norm_of_nonneg hj.2.1]
      _ ≤ ‖u₀‖ + c₁ * (‖u₂‖ + ‖u₁‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_add_le _ _) hj.2.1)
      _ = ‖u₀‖ + c₁ * (‖z₂‖ + ‖z₁‖) := by rw [hu₂_norm, hu₁_norm]
  let vfun : Γ → ℝ := fun s ↦ ‖(z₂ - z₁) s‖
  have hv_mem : MemLp vfun 2 μ := (Lp.memLp (z₂ - z₁)).norm
  let v : Lp ℝ 2 μ := hv_mem.toLp vfun
  have hv_norm : ‖v‖ = ‖z₂ - z₁‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm (z₂ - z₁) (Lp.aestronglyMeasurable (z₂ - z₁))]
  have hdiff_le : |clarkeIntegralFunctional μ j z₂ - clarkeIntegralFunctional μ j z₁| ≤
      ∫ s, ufun s * vfun s ∂μ := by
    rw [clarkeIntegralFunctional_def, clarkeIntegralFunctional_def,
      ← integral_sub (hj.integrable_comp z₂) (hj.integrable_comp z₁)]
    have habs_int : |∫ s, (j s (z₂ s) - j s (z₁ s)) ∂μ| ≤
        ∫ s, |j s (z₂ s) - j s (z₁ s)| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun s ↦ j s (z₂ s) - j s (z₁ s))
    refine habs_int.trans (integral_mono_ae ((hj.integrable_comp z₂).sub
      (hj.integrable_comp z₁)).abs (hu_mem.integrable_mul hv_mem) ?_)
    filter_upwards [hj.abs_sub_le_ae, Lp.coeFn_sub z₂ z₁] with s hs hsub
    have hsub' : (z₂ - z₁ : Lp (EuclideanSpace ℝ (Fin m)) 2 μ) s = z₂ s - z₁ s := by
      rw [hsub, Pi.sub_apply]
    calc |j s (z₂ s) - j s (z₁ s)|
        ≤ ufun s * ‖z₂ s - z₁ s‖ := hs (z₂ s) (z₁ s)
      _ = ufun s * ‖(z₂ - z₁ : Lp (EuclideanSpace ℝ (Fin m)) 2 μ) s‖ := by rw [hsub']
  have huv_eq : ∫ s, ufun s * vfun s ∂μ = ⟪u, v⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu_mem.coeFn_toLp, hv_mem.coeFn_toLp] with s hus hvs
    rw [hus, hvs]; simp [mul_comm]
  have hM_le : ‖u₀‖ + c₁ * (‖z₂‖ + ‖z₁‖) ≤ M := by
    have h1 := add_le_add_left (mul_le_mul_of_nonneg_left
      (show ‖z₂‖ + ‖z₁‖ ≤ 2 * ‖z₁‖ + 1 by linarith) hj.2.1) ‖u₀‖
    dsimp [M]; linarith
  rw [Real.dist_eq]
  calc |clarkeIntegralFunctional μ j z₂ - clarkeIntegralFunctional μ j z₁|
      ≤ ⟪u, v⟫ := hdiff_le.trans_eq huv_eq
    _ ≤ ‖u‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm u v)
    _ ≤ (‖u₀‖ + c₁ * (‖z₂‖ + ‖z₁‖)) * ‖z₂ - z₁‖ := by
        rw [hv_norm]; exact mul_le_mul_of_nonneg_right hu_norm (norm_nonneg _)
    _ ≤ M * ‖z₂ - z₁‖ := mul_le_mul_of_nonneg_right hM_le (norm_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left (hz₂.trans_le (min_le_right _ _)) hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- Continuity of the quadratically shifted integral functional
`z ↦ clarkeIntegralFunctional μ j z + (α_j / 2) * ‖z‖ ^ 2`. -/
theorem IsClarkePotential.continuous_clarkeIntegralFunctional_add_sq [IsFiniteMeasure μ]
    (hj : IsClarkePotential μ j c₀ c₁ α_j) :
    Continuous
      (fun z : Lp (EuclideanSpace ℝ (Fin m)) 2 μ ↦
        clarkeIntegralFunctional μ j z + (α_j / 2) * ‖z‖ ^ 2) :=
  hj.continuous_clarkeIntegralFunctional.add (continuous_const.mul (continuous_norm.pow 2))

end LpAnalysis

/-! ### Elliptic HVI Well-Posedness and Variational Equivalence -/

section MainTheorems

private lemma convex_tendsto_dirDeriv_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {u v : H} {L : ℝ}
    (hlim : Tendsto (fun t : ℝ ↦ (φ (u + t • v) - φ u) / t) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    L ≤ φ (u + v) - φ u := by
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
  have hcomb : u + t • v = (1 - t) • u + t • (u + v) := by rw [sub_smul, one_smul, smul_add]; abel
  have hcvx := hφ.2 (mem_univ u) (mem_univ (u + v)) (sub_nonneg.2 ht1.le) ht0.le
    (sub_add_cancel 1 t)
  rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcvx
  rw [div_le_iff₀ ht0]; linarith

private lemma tendsto_shifted_energy_sub_div {H Γ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Γ] {μ : Measure Γ} [IsFiniteMeasure μ] {m : ℕ}
    {γ : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin m)) 2 μ}
    {j : Γ → EuclideanSpace ℝ (Fin m) → ℝ} {c₀ c₁ α_j : ℝ}
    (hj : IsClarkePotential μ j c₀ c₁ α_j) (u v : H) :
    Tendsto
      (fun t : ℝ ↦
        ((clarkeIntegralFunctional μ j (γ (u + t • v)) + (α_j / 2) * ‖γ (u + t • v)‖ ^ 2) -
          (clarkeIntegralFunctional μ j (γ u) + (α_j / 2) * ‖γ u‖ ^ 2)) / t)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ s, clarkeDirDeriv (j s) (γ u s) (γ v s) ∂μ) + α_j * ⟪γ u, γ v⟫)) := by
  have h1 := hj.tendsto_integral_sub_div_clarkeDirDeriv (γ u) (γ v)
  have h2 : Tendsto
      (fun t : ℝ ↦ ((α_j / 2) * ‖γ u + t • γ v‖ ^ 2 - (α_j / 2) * ‖γ u‖ ^ 2) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (α_j * ⟪γ u, γ v⟫)) := by
    have hcont : Continuous (fun t : ℝ ↦ α_j * ⟪γ u, γ v⟫ + (α_j / 2) * ‖γ v‖ ^ 2 * t) :=
      continuous_const.add (continuous_const.mul continuous_id)
    have h0 : Tendsto (fun t : ℝ ↦ α_j * ⟪γ u, γ v⟫ + (α_j / 2) * ‖γ v‖ ^ 2 * t)
        (𝓝 (0 : ℝ)) (𝓝 (α_j * ⟪γ u, γ v⟫)) := by
      simpa using hcont.tendsto (0 : ℝ)
    refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
    field_simp [ht.ne']; ring
  refine (h1.add h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t _; rw [map_add, map_smul]; ring

private lemma convexOn_shifted_pullback {H Γ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Γ] {μ : Measure Γ} [IsFiniteMeasure μ] {m : ℕ}
    {γ : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin m)) 2 μ}
    {j : Γ → EuclideanSpace ℝ (Fin m) → ℝ} {c₀ c₁ α_j : ℝ}
    (hj : IsClarkePotential μ j c₀ c₁ α_j) :
    ConvexOn ℝ Set.univ
      (fun v : H ↦ clarkeIntegralFunctional μ j (γ v) + (α_j / 2) * ‖γ v‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; rw [map_add, map_smul, map_smul]
  exact hj.convexOn_clarkeIntegralFunctional_add_sq.2 (mem_univ (γ x)) (mem_univ (γ y)) ha hb hab

private lemma sq_norm_gamma_le {H Γ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Γ] {μ : Measure Γ} {m : ℕ}
    {γ : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin m)) 2 μ} {α_j c_Γ : ℝ} (hα : 0 ≤ α_j)
    (hγ : ∀ v : H, ‖γ v‖ ≤ c_Γ * ‖v‖) (v : H) :
    α_j * ‖γ v‖ ^ 2 ≤ α_j * c_Γ ^ 2 * ‖v‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hγ v) 2
  rw [mul_pow] at hsq
  exact (mul_le_mul_of_nonneg_left hsq hα).trans_eq (by ring)

/-- Uniqueness of solutions to the elliptic hemivariational inequality under `α_j * c_Γ ^ 2 < m_A`.
-/
theorem eq_of_isEllipticHVISolution
    {H Γ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Γ] {μ : Measure Γ} [IsFiniteMeasure μ] {m : ℕ}
    {A : H → StrongDual ℝ H} {m_A : ℝ} (hA_mono : IsStronglyMonotoneOp A m_A)
    {γ : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin m)) 2 μ}
    {j : Γ → EuclideanSpace ℝ (Fin m) → ℝ} {c₀ c₁ α_j : ℝ}
    (hj : IsClarkePotential μ j c₀ c₁ α_j)
    {c_Γ : ℝ} (hγ : ∀ v : H, ‖γ v‖ ≤ c_Γ * ‖v‖)
    (hsmall : α_j * c_Γ ^ 2 < m_A) {f : StrongDual ℝ H} {u₁ u₂ : H}
    (hu₁ : IsEllipticHVISolution A γ j f u₁) (hu₂ : IsEllipticHVISolution A γ j f u₂) :
    u₁ = u₂ := by
  have h1 := hu₁ (u₂ - u₁)
  have h2 := hu₂ (u₁ - u₂)
  have hf_sum : f (u₂ - u₁) + f (u₁ - u₂) = 0 := by
    rw [← f.map_add, sub_add_sub_cancel, sub_self, f.map_zero]
  have hA_sum : A u₁ (u₂ - u₁) + A u₂ (u₁ - u₂) = -((A u₁ - A u₂) (u₁ - u₂)) := by
    rw [show u₂ - u₁ = -(u₁ - u₂) by abel, map_neg, sub_apply]; ring
  have hγ_sub : ∀ x y : H,
      (fun s ↦ clarkeDirDeriv (j s) (γ x s) (γ (y - x) s)) =ᵐ[μ]
        fun s ↦ clarkeDirDeriv (j s) (γ x s) (γ y s - γ x s) := fun x y ↦ by
    rw [map_sub]; filter_upwards [Lp.coeFn_sub (γ y) (γ x)] with s hs; rw [hs, Pi.sub_apply]
  have hint1 := (hj.integrable_clarkeDirDeriv_comp (γ u₁) (γ (u₂ - u₁))).congr (hγ_sub u₁ u₂)
  have hint2 := (hj.integrable_clarkeDirDeriv_comp (γ u₂) (γ (u₁ - u₂))).congr (hγ_sub u₂ u₁)
  have hsq_eq : (fun s ↦ ‖γ u₁ s - γ u₂ s‖ ^ 2) =ᵐ[μ] fun s ↦ ‖(γ (u₁ - u₂)) s‖ ^ 2 := by
    rw [map_sub]; filter_upwards [Lp.coeFn_sub (γ u₁) (γ u₂)] with s hs; rw [hs, Pi.sub_apply]
  have h_norm_int := ((integrable_norm_sq_lp (γ (u₁ - u₂))).congr hsq_eq.symm).const_mul α_j
  have h_dir_le :
      (∫ s, clarkeDirDeriv (j s) (γ u₁ s) (γ (u₂ - u₁) s) ∂μ) +
        (∫ s, clarkeDirDeriv (j s) (γ u₂ s) (γ (u₁ - u₂) s) ∂μ) ≤
        α_j * ‖γ (u₁ - u₂)‖ ^ 2 := by
    rw [integral_congr_ae (hγ_sub u₁ u₂), integral_congr_ae (hγ_sub u₂ u₁),
      ← integral_add hint1 hint2]
    refine (integral_mono_ae (hint1.add hint2) h_norm_int
      (hj.2.2.2.2.2.2.2.mono fun s hs ↦ hs (γ u₁ s) (γ u₂ s))).trans_eq ?_
    rw [integral_const_mul, norm_sq_lp_eq_integral, integral_congr_ae hsq_eq]
  have hmono_A := hA_mono.2 u₁ u₂
  have hγ_bd := sq_norm_gamma_le hj.2.2.1 hγ (u₁ - u₂)
  have hprod : (m_A - α_j * c_Γ ^ 2) * ‖u₁ - u₂‖ ^ 2 ≤ 0 := by linarith
  have hnorm_sq : ‖u₁ - u₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hprod (sub_pos.2 hsmall)
  exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [sq_nonneg ‖u₁ - u₂‖, norm_nonneg (u₁ - u₂)]))

/-- **Existence and uniqueness for the elliptic hemivariational inequality**: under Lipschitz
continuity and strong monotonicity of `A`, Clarke potential assumptions on `j`, boundedness
`‖γ v‖ ≤ c_Γ * ‖v‖`, and the smallness condition `α_j * c_Γ ^ 2 < m_A`, there exists a unique
solution `u : H` satisfying
`PaperLib.Variational.Hemivariational.IsEllipticHVISolution A γ j f u`. -/
theorem existsUnique_isEllipticHVISolution
    {H Γ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Γ] {μ : Measure Γ} [IsFiniteMeasure μ] {m : ℕ}
    {A : H → StrongDual ℝ H} {L_A : ℝ≥0} (hA_lip : LipschitzWith L_A A)
    {m_A : ℝ} (hA_mono : IsStronglyMonotoneOp A m_A)
    {γ : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin m)) 2 μ}
    {j : Γ → EuclideanSpace ℝ (Fin m) → ℝ} {c₀ c₁ α_j : ℝ}
    (hj : IsClarkePotential μ j c₀ c₁ α_j)
    {c_Γ : ℝ} (hγ : ∀ v : H, ‖γ v‖ ≤ c_Γ * ‖v‖)
    (hsmall : α_j * c_Γ ^ 2 < m_A) (f : StrongDual ℝ H) :
    ∃! u : H, IsEllipticHVISolution A γ j f u := by
  let φ : H → ℝ := fun v ↦ clarkeIntegralFunctional μ j (γ v) + (α_j / 2) * ‖γ v‖ ^ 2
  have hφ_conv : ConvexOn ℝ Set.univ φ := convexOn_shifted_pullback hj
  have hφ_cont : Continuous φ := hj.continuous_clarkeIntegralFunctional_add_sq.comp γ.continuous
  let ψ : H → EReal := fun v ↦ (φ v : EReal)
  have hψ_prop : IsProper ψ := isProper_coe φ
  have hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [ψ, Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    have hc := hφ_conv.2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
    simp only [smul_eq_mul] at hc
    nlinarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]
  have hψ_lsc : LowerSemicontinuous ψ :=
    (continuous_coe_real_ereal.comp hφ_cont).lowerSemicontinuous
  let B : H → H := fun v ↦
    (InnerProductSpace.toDual ℝ H).symm (A v - f) - α_j • ContinuousLinearMap.adjoint γ (γ v)
  have hB_inner : ∀ v w : H, ⟪B v, w⟫ = A v w - f w - α_j * ⟪γ v, γ w⟫ := fun v w ↦ by
    simp only [B, inner_sub_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
    rw [InnerProductSpace.toDual_symm_apply]; simp only [sub_apply]
  let μ₀ : ℝ := m_A - α_j * c_Γ ^ 2
  have hμ₀ : 0 < μ₀ := sub_pos.2 hsmall
  have hB_mono : ∀ v₁ v₂ : H, μ₀ * ‖v₁ - v₂‖ ^ 2 ≤ ⟪B v₁ - B v₂, v₁ - v₂⟫ := fun v₁ v₂ ↦ by
    rw [inner_sub_left, hB_inner v₁ (v₁ - v₂), hB_inner v₂ (v₁ - v₂)]
    have hinner_γ : ⟪γ v₁, γ (v₁ - v₂)⟫ - ⟪γ v₂, γ (v₁ - v₂)⟫ = ‖γ (v₁ - v₂)‖ ^ 2 := by
      rw [← inner_sub_left, ← map_sub, real_inner_self_eq_norm_sq]
    have hγ_sq := sq_norm_gamma_le hj.2.2.1 hγ (v₁ - v₂)
    have heq_B : (A v₁ (v₁ - v₂) - f (v₁ - v₂) - α_j * ⟪γ v₁, γ (v₁ - v₂)⟫) -
        (A v₂ (v₁ - v₂) - f (v₁ - v₂) - α_j * ⟪γ v₂, γ (v₁ - v₂)⟫) =
        (A v₁ - A v₂) (v₁ - v₂) - α_j * ‖γ (v₁ - v₂)‖ ^ 2 := by
      rw [← hinner_γ]; change _ = A v₁ (v₁ - v₂) - A v₂ (v₁ - v₂) - _; ring
    rw [heq_B]; dsimp [μ₀]; linarith [hA_mono.2 v₁ v₂]
  let L_B : ℝ := (L_A : ℝ) + α_j * ‖ContinuousLinearMap.adjoint γ‖ * ‖γ‖
  have hB_lip : ∀ v₁ v₂ : H, ‖B v₁ - B v₂‖ ≤ L_B * ‖v₁ - v₂‖ := fun v₁ v₂ ↦ by
    have hAf : (A v₁ - f) - (A v₂ - f) = A v₁ - A v₂ := by abel
    have hdiff : B v₁ - B v₂ =
        (InnerProductSpace.toDual ℝ H).symm (A v₁ - A v₂) -
          α_j • ContinuousLinearMap.adjoint γ (γ (v₁ - v₂)) := by
      rw [← hAf]; simp only [B, map_sub, smul_sub]; abel
    have h1 : ‖(InnerProductSpace.toDual ℝ H).symm (A v₁ - A v₂)‖ ≤ (L_A : ℝ) * ‖v₁ - v₂‖ := by
      rw [LinearIsometryEquiv.norm_map, ← dist_eq_norm, ← dist_eq_norm]
      exact hA_lip.dist_le_mul v₁ v₂
    have h2 : ‖α_j • ContinuousLinearMap.adjoint γ (γ (v₁ - v₂))‖ ≤
        (α_j * ‖ContinuousLinearMap.adjoint γ‖ * ‖γ‖) * ‖v₁ - v₂‖ := by
      rw [norm_smul, Real.norm_of_nonneg hj.2.2.1]
      calc α_j * ‖ContinuousLinearMap.adjoint γ (γ (v₁ - v₂))‖
          ≤ α_j * (‖ContinuousLinearMap.adjoint γ‖ * ‖γ (v₁ - v₂)‖) :=
            mul_le_mul_of_nonneg_left ((ContinuousLinearMap.adjoint γ).le_opNorm _) hj.2.2.1
        _ ≤ α_j * (‖ContinuousLinearMap.adjoint γ‖ * (‖γ‖ * ‖v₁ - v₂‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (γ.le_opNorm _) (norm_nonneg _)) hj.2.2.1
        _ = (α_j * ‖ContinuousLinearMap.adjoint γ‖ * ‖γ‖) * ‖v₁ - v₂‖ := by ring
    rw [hdiff]
    exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [L_B]; ring))
  let τ_real : ℝ := μ₀ / (L_B ^ 2 + μ₀ ^ 2 + 1)
  have hτ_pos_real : 0 < τ_real := div_pos hμ₀ (by positivity)
  let τ : ℝ≥0 := Real.toNNReal τ_real
  have hτ_pos : 0 < τ := Real.toNNReal_pos.2 hτ_pos_real
  have hτ_coe : (τ : ℝ) = τ_real := Real.coe_toNNReal τ_real hτ_pos_real.le
  let F : H → H := fun u ↦ proximalMap ψ τ (u - (τ : ℝ) • B u)
  let c : ℝ := 1 - (τ : ℝ) * μ₀
  have hc_lt1 : c < 1 := by
    have : 0 < (τ : ℝ) * μ₀ := mul_pos (hτ_coe ▸ hτ_pos_real) hμ₀
    dsimp [c]; linarith
  have hc_pos : 0 < c := by
    have h1 : (τ : ℝ) * μ₀ < 1 := by
      rw [hτ_coe]; dsimp [τ_real]; rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
      nlinarith [sq_nonneg L_B]
    dsimp [c]; linarith
  let K : ℝ≥0 := Real.toNNReal (Real.sqrt c)
  have hK_lt1 : K < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal _ (Real.sqrt_nonneg c)]
    exact (Real.sqrt_lt' (by norm_num)).2 (by simpa using hc_lt1)
  have hK_sq : (K : ℝ) ^ 2 = c := by
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg c), Real.sq_sqrt hc_pos.le]
  have hF_contr : ContractingWith K F := by
    refine ⟨hK_lt1, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
    have hprox := (lipschitzWith_proximalMap hψ_prop hψ_conv hψ_lsc hτ_pos).dist_le_mul
      (u₁ - (τ : ℝ) • B u₁) (u₂ - (τ : ℝ) • B u₂)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hprox ⊢
    have hG_sq : ‖(u₁ - (τ : ℝ) • B u₁) - (u₂ - (τ : ℝ) • B u₂)‖ ^ 2 ≤
        c * ‖u₁ - u₂‖ ^ 2 := by
      have hvec : (u₁ - (τ : ℝ) • B u₁) - (u₂ - (τ : ℝ) • B u₂) =
          (u₁ - u₂) - (τ : ℝ) • (B u₁ - B u₂) := by rw [smul_sub]; module
      rw [hvec, norm_sub_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (NNReal.coe_nonneg τ), mul_pow]
      have h1 : μ₀ * ‖u₁ - u₂‖ ^ 2 ≤ ⟪u₁ - u₂, B u₁ - B u₂⟫ :=
        (hB_mono u₁ u₂).trans_eq (real_inner_comm _ _)
      have h2 : ‖B u₁ - B u₂‖ ^ 2 ≤ L_B ^ 2 * ‖u₁ - u₂‖ ^ 2 := by
        have hb := pow_le_pow_left₀ (norm_nonneg _) (hB_lip u₁ u₂) 2; rwa [mul_pow] at hb
      have h3 : (τ : ℝ) ^ 2 * L_B ^ 2 ≤ (τ : ℝ) * μ₀ := by
        rw [hτ_coe]
        have hden : 0 < L_B ^ 2 + μ₀ ^ 2 + 1 := by positivity
        calc (μ₀ / (L_B ^ 2 + μ₀ ^ 2 + 1)) ^ 2 * L_B ^ 2
            ≤ (μ₀ / (L_B ^ 2 + μ₀ ^ 2 + 1)) ^ 2 * (L_B ^ 2 + μ₀ ^ 2 + 1) :=
              mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg μ₀]) (sq_nonneg _)
          _ = (μ₀ / (L_B ^ 2 + μ₀ ^ 2 + 1)) * μ₀ := by field_simp [hden.ne']
      have h3_mul := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖u₁ - u₂‖)
      dsimp [c]
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (τ : ℝ)),
        mul_le_mul_of_nonneg_left h2 (sq_nonneg (τ : ℝ))]
    have hG_le : ‖(u₁ - (τ : ℝ) • B u₁) - (u₂ - (τ : ℝ) • B u₂)‖ ≤ (K : ℝ) * ‖u₁ - u₂‖ :=
      (abs_le_of_sq_le_sq' (hG_sq.trans_eq (by rw [mul_pow, hK_sq]))
        (mul_nonneg K.coe_nonneg (norm_nonneg _))).2
    exact hprox.trans hG_le
  let u : H := hF_contr.fixedPoint F
  have hu_res : u ∈ moreauYosidaResolvent ψ τ (u - (τ : ℝ) • B u) :=
    (eq_proximalMap_iff_mem_moreauYosidaResolvent hψ_prop hψ_conv hψ_lsc hτ_pos).1
      hF_contr.fixedPoint_isFixedPt.symm
  have hu_sub : (-B u) ∈ subdifferential (innerₗ H) ψ u := by
    have hstep : (τ : ℝ)⁻¹ • ((u - (τ : ℝ) • B u) - u) = -B u := by
      rw [sub_sub_cancel_left, smul_neg, inv_smul_smul₀ (NNReal.coe_pos.2 hτ_pos).ne']
    rwa [mem_moreauYosidaResolvent_iff_mem_subdifferential hψ_prop hψ_conv hτ_pos, hstep]
      at hu_res
  have hu_ineq : ∀ v : H, 0 ≤ ⟪B u, v⟫ + (φ (u + v) - φ u) := fun v ↦ by
    have hsub := (mem_subdifferential_coe_iff (innerₗ H) φ).1 hu_sub (u + v)
    rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_comm, inner_neg_left] at hsub
    linarith
  have hu_sol : IsEllipticHVISolution A γ j f u := fun v ↦ by
    have hquot : ∀ t : ℝ, 0 < t → 0 ≤ ⟪B u, v⟫ + (φ (u + t • v) - φ u) / t := fun t ht ↦ by
      have hi := hu_ineq (t • v)
      rw [real_inner_smul_right] at hi
      have hdiv := div_nonneg hi ht.le
      have heq : (t * ⟪B u, v⟫ + (φ (u + t • v) - φ u)) / t =
          ⟪B u, v⟫ + (φ (u + t • v) - φ u) / t := by field_simp [ht.ne']
      rwa [heq] at hdiv
    have hlim_sum : Tendsto (fun t : ℝ ↦ ⟪B u, v⟫ + (φ (u + t • v) - φ u) / t)
        (𝓝[>] (0 : ℝ))
        (𝓝 (⟪B u, v⟫ + ((∫ s, clarkeDirDeriv (j s) (γ u s) (γ v s) ∂μ) + α_j * ⟪γ u, γ v⟫))) :=
      tendsto_const_nhds.add (tendsto_shifted_energy_sub_div hj u v)
    have hlim_nonneg := ge_of_tendsto hlim_sum
      (Eventually.mono (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) hquot)
    rw [hB_inner u v] at hlim_nonneg; linarith
  exact ⟨u, hu_sol, fun w hw ↦ eq_of_isEllipticHVISolution hA_mono hj hγ hsmall hw hu_sol⟩

/-- **Strong convexity of the HVI energy functional**: for symmetric continuous linear strongly
monotone `A` and `α_j * c_Γ ^ 2 < m_A`, `hviEnergy A γ j f` is `(m_A - α_j * c_Γ ^ 2)`-strongly
convex on `Set.univ`. -/
theorem strongConvexOn_hviEnergy
    {H Γ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Γ] {μ : Measure Γ} [IsFiniteMeasure μ] {m : ℕ}
    {A : H →L[ℝ] StrongDual ℝ H} (hA_symm : ∀ v₁ v₂ : H, A v₁ v₂ = A v₂ v₁)
    {m_A : ℝ} (hA_mono : IsStronglyMonotoneOp A m_A)
    {γ : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin m)) 2 μ}
    {j : Γ → EuclideanSpace ℝ (Fin m) → ℝ} {c₀ c₁ α_j : ℝ}
    (hj : IsClarkePotential μ j c₀ c₁ α_j)
    {c_Γ : ℝ} (hγ : ∀ v : H, ‖γ v‖ ≤ c_Γ * ‖v‖)
    (f : StrongDual ℝ H) :
    StrongConvexOn Set.univ (m_A - α_j * c_Γ ^ 2) (hviEnergy A γ j f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  let φ : H → ℝ := fun v ↦ clarkeIntegralFunctional μ j (γ v) + (α_j / 2) * ‖γ v‖ ^ 2
  have hφ_conv := (convexOn_shifted_pullback (γ := γ) hj).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hφ_conv
  have hA_quad : a * A x x + b * A y y - A (a • x + b • y) (a • x + b • y) =
      a * b * A (x - y) (x - y) := by
    have hxy : A (x - y) (x - y) = A x x - 2 * A x y + A y y := by
      simp only [map_sub, sub_apply]; linarith [hA_symm y x]
    have hcomb : A (a • x + b • y) (a • x + b • y) =
        a ^ 2 * A x x + 2 * a * b * A x y + b ^ 2 * A y y := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]; rw [hA_symm y x]; ring
    rw [hxy, hcomb]
    conv_lhs => rw [← mul_one (a * A x x), ← mul_one (b * A y y), ← hab]
    ring
  have hγ_quad : a * ‖γ x‖ ^ 2 + b * ‖γ y‖ ^ 2 - ‖γ (a • x + b • y)‖ ^ 2 =
      a * b * ‖γ (x - y)‖ ^ 2 := by
    rw [map_add, map_smul, map_smul, map_sub, norm_add_sq_real, norm_sub_sq_real,
      norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right]
    conv_lhs => rw [← mul_one (a * ‖γ x‖ ^ 2), ← mul_one (b * ‖γ y‖ ^ 2), ← hab]
    ring
  have hA_mono_xy : m_A * ‖x - y‖ ^ 2 ≤ A (x - y) (x - y) := by
    simpa only [sub_apply, map_sub] using hA_mono.2 x y
  have hγ_bd := sq_norm_gamma_le hj.2.2.1 hγ (x - y)
  have hf_lin : f (a • x + b • y) = a * f x + b * f y := by
    simp only [map_add, map_smul, smul_eq_mul]
  have hdiff : (1 / 2 : ℝ) * a * b * (m_A - α_j * c_Γ ^ 2) * ‖x - y‖ ^ 2 ≤
      (1 / 2 : ℝ) * a * b * (A (x - y) (x - y) - α_j * ‖γ (x - y)‖ ^ 2) := by
    have hab_nn : 0 ≤ (1 / 2 : ℝ) * a * b := by positivity
    calc (1 / 2 : ℝ) * a * b * (m_A - α_j * c_Γ ^ 2) * ‖x - y‖ ^ 2
        = ((1 / 2 : ℝ) * a * b) * ((m_A - α_j * c_Γ ^ 2) * ‖x - y‖ ^ 2) := by ring
      _ ≤ ((1 / 2 : ℝ) * a * b) * (A (x - y) (x - y) - α_j * ‖γ (x - y)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hab_nn
      _ = (1 / 2 : ℝ) * a * b * (A (x - y) (x - y) - α_j * ‖γ (x - y)‖ ^ 2) := by ring
  let Q : H → ℝ := fun v ↦ (1 / 2 : ℝ) * A v v - (α_j / 2) * ‖γ v‖ ^ 2 - f v
  have hQ_comb : Q (a • x + b • y) ≤
      a * Q x + b * Q y - (1 / 2 : ℝ) * a * b * (m_A - α_j * c_Γ ^ 2) * ‖x - y‖ ^ 2 := by
    have hcomb_Q : Q (a • x + b • y) =
        a * Q x + b * Q y - (1 / 2 : ℝ) * a * b * (A (x - y) (x - y) - α_j * ‖γ (x - y)‖ ^ 2) := by
      dsimp [Q]
      rw [hf_lin, show A (a • x + b • y) (a • x + b • y) =
          a * A x x + b * A y y - a * b * A (x - y) (x - y) by linarith [hA_quad],
        show ‖γ (a • x + b • y)‖ ^ 2 =
          a * ‖γ x‖ ^ 2 + b * ‖γ y‖ ^ 2 - a * b * ‖γ (x - y)‖ ^ 2 by linarith [hγ_quad]]
      ring
    linarith [hcomb_Q, hdiff]
  have hE_eq : ∀ v : H, hviEnergy A γ j f v = Q v + φ v := fun v ↦ by
    rw [hviEnergy_eq_add_clarkeIntegralFunctional]; dsimp [Q, φ]; ring
  have hscale : a * b * ((m_A - α_j * c_Γ ^ 2) / 2 * ‖x - y‖ ^ 2) =
      (1 / 2 : ℝ) * a * b * (m_A - α_j * c_Γ ^ 2) * ‖x - y‖ ^ 2 := by ring
  have hmul_a : a * (Q x + φ x) = a * Q x + a * φ x := mul_add a (Q x) (φ x)
  have hmul_b : b * (Q y + φ y) = b * Q y + b * φ y := mul_add b (Q y) (φ y)
  rw [hE_eq (a • x + b • y), hE_eq x, hE_eq y, hmul_a, hmul_b, hscale]
  change φ (a • x + b • y) ≤ a * φ x + b * φ y at hφ_conv
  linarith [hQ_comb, hφ_conv]

/-- **Strict convexity of the HVI energy functional** when `α_j * c_Γ ^ 2 < m_A`. -/
theorem strictConvexOn_hviEnergy
    {H Γ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Γ] {μ : Measure Γ} [IsFiniteMeasure μ] {m : ℕ}
    {A : H →L[ℝ] StrongDual ℝ H} (hA_symm : ∀ v₁ v₂ : H, A v₁ v₂ = A v₂ v₁)
    {m_A : ℝ} (hA_mono : IsStronglyMonotoneOp A m_A)
    {γ : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin m)) 2 μ}
    {j : Γ → EuclideanSpace ℝ (Fin m) → ℝ} {c₀ c₁ α_j : ℝ}
    (hj : IsClarkePotential μ j c₀ c₁ α_j)
    {c_Γ : ℝ} (hγ : ∀ v : H, ‖γ v‖ ≤ c_Γ * ‖v‖)
    (hsmall : α_j * c_Γ ^ 2 < m_A) (f : StrongDual ℝ H) :
    StrictConvexOn ℝ Set.univ (hviEnergy A γ j f) :=
  (strongConvexOn_hviEnergy hA_symm hA_mono hj hγ f).strictConvexOn (sub_pos.2 hsmall)

/-- **Convexity of the HVI energy functional** when `α_j * c_Γ ^ 2 ≤ m_A`. -/
theorem convexOn_hviEnergy
    {H Γ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Γ] {μ : Measure Γ} [IsFiniteMeasure μ] {m : ℕ}
    {A : H →L[ℝ] StrongDual ℝ H} (hA_symm : ∀ v₁ v₂ : H, A v₁ v₂ = A v₂ v₁)
    {m_A : ℝ} (hA_mono : IsStronglyMonotoneOp A m_A)
    {γ : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin m)) 2 μ}
    {j : Γ → EuclideanSpace ℝ (Fin m) → ℝ} {c₀ c₁ α_j : ℝ}
    (hj : IsClarkePotential μ j c₀ c₁ α_j)
    {c_Γ : ℝ} (hγ : ∀ v : H, ‖γ v‖ ≤ c_Γ * ‖v‖)
    (hsmall : α_j * c_Γ ^ 2 ≤ m_A) (f : StrongDual ℝ H) :
    ConvexOn ℝ Set.univ (hviEnergy A γ j f) :=
  (strongConvexOn_hviEnergy hA_symm hA_mono hj hγ f).convexOn fun r ↦
    mul_nonneg (div_nonneg (sub_nonneg.2 hsmall) (by norm_num)) (sq_nonneg r)

/-- **Variational equivalence for elliptic hemivariational inequalities**: when
`A : H →L[ℝ] StrongDual ℝ H` is symmetric and strongly monotone with `α_j * c_Γ ^ 2 < m_A`,
a point `u : H` globally minimizes `hviEnergy A γ j f` on `Set.univ` if and only if it solves
`IsEllipticHVISolution A γ j f u`. -/
theorem isMinOn_hviEnergy_iff_isEllipticHVISolution
    {H Γ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Γ] {μ : Measure Γ} [IsFiniteMeasure μ] {m : ℕ}
    {A : H →L[ℝ] StrongDual ℝ H} (hA_symm : ∀ v₁ v₂ : H, A v₁ v₂ = A v₂ v₁)
    {m_A : ℝ} (hA_mono : IsStronglyMonotoneOp A m_A)
    {γ : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin m)) 2 μ}
    {j : Γ → EuclideanSpace ℝ (Fin m) → ℝ} {c₀ c₁ α_j : ℝ}
    (hj : IsClarkePotential μ j c₀ c₁ α_j)
    {c_Γ : ℝ} (hγ : ∀ v : H, ‖γ v‖ ≤ c_Γ * ‖v‖)
    (hsmall : α_j * c_Γ ^ 2 < m_A) (f : StrongDual ℝ H) (u : H) :
    IsMinOn (hviEnergy A γ j f) Set.univ u ↔ IsEllipticHVISolution A γ j f u := by
  have hA_diff : ∀ v : H,
      (1 / 2 : ℝ) * A (u + v) (u + v) - (1 / 2 : ℝ) * A u u = A u v + (1 / 2 : ℝ) * A v v :=
    fun v ↦ by simp only [map_add, add_apply]; linarith [hA_symm v u]
  constructor
  · intro hmin v
    have hquot : ∀ t : ℝ, 0 < t →
        0 ≤ (A u v - f v) + (t / 2) * A v v +
          (clarkeIntegralFunctional μ j (γ u + t • γ v) -
            clarkeIntegralFunctional μ j (γ u)) / t := fun t ht ↦ by
      have hle := (isMinOn_univ_iff.1 hmin) (u + t • v)
      rw [hviEnergy_eq_add_clarkeIntegralFunctional, hviEnergy_eq_add_clarkeIntegralFunctional]
        at hle
      have hsub : 0 ≤ (1 / 2 : ℝ) * A (u + t • v) (u + t • v) - (1 / 2 : ℝ) * A u u -
          f (t • v) + (clarkeIntegralFunctional μ j (γ (u + t • v)) -
            clarkeIntegralFunctional μ j (γ u)) := by
        have hfu : f (u + t • v) = f u + f (t • v) := map_add f u (t • v)
        linarith
      have hsm_A : A (t • v) (t • v) = t ^ 2 * A v v := by
        simp only [map_smul, smul_apply, smul_eq_mul]; ring
      rw [hA_diff (t • v), hsm_A, (A u).map_smul t v, f.map_smul t v, smul_eq_mul, smul_eq_mul,
        map_add, map_smul] at hsub
      have hdiv := div_nonneg hsub ht.le
      have heq : (t * A u v + (1 / 2 : ℝ) * (t ^ 2 * A v v) - t * f v +
          (clarkeIntegralFunctional μ j (γ u + t • γ v) -
            clarkeIntegralFunctional μ j (γ u))) / t =
          (A u v - f v) + (t / 2) * A v v +
            (clarkeIntegralFunctional μ j (γ u + t • γ v) -
              clarkeIntegralFunctional μ j (γ u)) / t := by field_simp [ht.ne']; ring
      rwa [heq] at hdiv
    have hlim : Tendsto
        (fun t : ℝ ↦ (A u v - f v) + (t / 2) * A v v +
          (clarkeIntegralFunctional μ j (γ u + t • γ v) -
            clarkeIntegralFunctional μ j (γ u)) / t)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((A u v - f v) + 0 + ∫ s, clarkeDirDeriv (j s) (γ u s) (γ v s) ∂μ)) := by
      refine (tendsto_const_nhds.add ?_).add
        (hj.tendsto_integral_sub_div_clarkeDirDeriv (γ u) (γ v))
      have hcont : Continuous (fun t : ℝ ↦ (t / 2) * A v v) :=
        (continuous_id.div_const 2).mul continuous_const
      have h0 : Tendsto (fun t : ℝ ↦ (t / 2) * A v v) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using hcont.tendsto (0 : ℝ)
      exact h0.mono_left nhdsWithin_le_nhds
    have hnonneg := ge_of_tendsto hlim
      (Eventually.mono (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) hquot)
    linarith
  · intro hsol
    rw [isMinOn_univ_iff]; intro w
    set v : H := w - u
    have hw_eq : u + v = w := add_sub_cancel u w
    let φ : H → ℝ := fun x ↦ clarkeIntegralFunctional μ j (γ x) + (α_j / 2) * ‖γ x‖ ^ 2
    have hφ_ineq := convex_tendsto_dirDeriv_le (convexOn_shifted_pullback (γ := γ) hj)
      (tendsto_shifted_energy_sub_div (γ := γ) hj u v)
    have hsol_v := hsol v
    have hγ_quad : (α_j / 2) * ‖γ (u + v)‖ ^ 2 - (α_j / 2) * ‖γ u‖ ^ 2 =
        α_j * ⟪γ u, γ v⟫ + (α_j / 2) * ‖γ v‖ ^ 2 := by rw [map_add, norm_add_sq_real]; ring
    have hA_mono_v : m_A * ‖v‖ ^ 2 ≤ A v v := by
      simpa only [sub_zero, sub_apply, map_zero, zero_apply] using hA_mono.2 v 0
    have hγ_bd := sq_norm_gamma_le hj.2.2.1 hγ v
    have hquad_pos : 0 ≤ (1 / 2 : ℝ) * (A v v - α_j * ‖γ v‖ ^ 2) := by
      have hdiff : (m_A - α_j * c_Γ ^ 2) * ‖v‖ ^ 2 ≤ A v v - α_j * ‖γ v‖ ^ 2 := by linarith
      have hnn := mul_nonneg (sub_pos.2 hsmall).le (sq_nonneg ‖v‖)
      linarith [hdiff, hnn]
    have hE_diff : hviEnergy A γ j f (u + v) - hviEnergy A γ j f u =
        (A u v - f v - α_j * ⟪γ u, γ v⟫) + (1 / 2 : ℝ) * (A v v - α_j * ‖γ v‖ ^ 2) +
          (φ (u + v) - φ u) := by
      rw [hviEnergy_eq_add_clarkeIntegralFunctional, hviEnergy_eq_add_clarkeIntegralFunctional]
      dsimp [φ]
      linarith [hA_diff v, hγ_quad, show f (u + v) = f u + f v from map_add f u v]
    change (∫ s, clarkeDirDeriv (j s) (γ u s) (γ v s) ∂μ) + α_j * ⟪γ u, γ v⟫ ≤
      φ (u + v) - φ u at hφ_ineq
    rw [← hw_eq]; linarith [hE_diff, hsol_v, hφ_ineq, hquad_pos]

/-- **Existence and uniqueness of global minimizers for the HVI energy**: for symmetric
continuous linear strongly monotone `A` on a Hilbert space `H` with `α_j * c_Γ ^ 2 < m_A`,
`hviEnergy A γ j f` has a unique global minimizer on `Set.univ`. -/
theorem existsUnique_isMinOn_hviEnergy
    {H Γ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Γ] {μ : Measure Γ} [IsFiniteMeasure μ] {m : ℕ}
    {A : H →L[ℝ] StrongDual ℝ H} (hA_symm : ∀ v₁ v₂ : H, A v₁ v₂ = A v₂ v₁)
    {m_A : ℝ} (hA_mono : IsStronglyMonotoneOp A m_A)
    {γ : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin m)) 2 μ}
    {j : Γ → EuclideanSpace ℝ (Fin m) → ℝ} {c₀ c₁ α_j : ℝ}
    (hj : IsClarkePotential μ j c₀ c₁ α_j)
    {c_Γ : ℝ} (hγ : ∀ v : H, ‖γ v‖ ≤ c_Γ * ‖v‖)
    (hsmall : α_j * c_Γ ^ 2 < m_A) (f : StrongDual ℝ H) :
    ∃! u : H, IsMinOn (hviEnergy A γ j f) Set.univ u := by
  obtain ⟨u, hu, huniq⟩ :=
    existsUnique_isEllipticHVISolution A.lipschitzWith hA_mono hj hγ hsmall f
  have hiff := fun x ↦
    isMinOn_hviEnergy_iff_isEllipticHVISolution hA_symm hA_mono hj hγ hsmall f x
  exact ⟨u, (hiff u).2 hu, fun y hy ↦ huniq y ((hiff y).1 hy)⟩

end MainTheorems

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma norm_single_fin1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))]

private def diracTrace : ℝ →L[ℝ] Lp (EuclideanSpace ℝ (Fin 1)) 2 (Measure.dirac ()) :=
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let lm : ℝ →ₗ[ℝ] Lp (EuclideanSpace ℝ (Fin 1)) 2 (Measure.dirac ()) :=
    { toFun := fun r ↦ (memLp_const (p := 2) (r • e₀)).toLp (fun _ : Unit ↦ r • e₀)
      map_add' := fun r₁ r₂ ↦ by
        ext1
        filter_upwards [(memLp_const (p := 2) ((r₁ + r₂) • e₀)).coeFn_toLp,
          Lp.coeFn_add ((memLp_const (p := 2) (r₁ • e₀)).toLp _)
            ((memLp_const (p := 2) (r₂ • e₀)).toLp _),
          (memLp_const (p := 2) (r₁ • e₀)).coeFn_toLp,
          (memLp_const (p := 2) (r₂ • e₀)).coeFn_toLp] with s h12 hadd h1 h2
        rw [h12, hadd, Pi.add_apply, h1, h2, add_smul]
      map_smul' := fun a r ↦ by
        ext1
        simp only [RingHom.id_apply, smul_eq_mul]
        filter_upwards [(memLp_const (p := 2) ((a * r) • e₀)).coeFn_toLp,
          Lp.coeFn_smul a ((memLp_const (p := 2) (r • e₀)).toLp _),
          (memLp_const (p := 2) (r • e₀)).coeFn_toLp] with s har hsm hr
        rw [har, hsm, Pi.smul_apply, hr, mul_smul] }
  lm.mkContinuous 1 fun r ↦ by
    have hle : ‖lm r‖ ≤ (measureUnivNNReal (Measure.dirac ()) : ℝ) ^ (2 : ℝ)⁻¹ * ‖r • e₀‖ := by
      refine Lp.norm_le_of_ae_bound (norm_nonneg _) ?_
      filter_upwards [(memLp_const (p := 2) (r • e₀)).coeFn_toLp] with s hs
      change ‖((memLp_const (p := 2) (r • e₀)).toLp (fun _ : Unit ↦ r • e₀)) s‖ ≤ ‖r • e₀‖
      rw [hs]
    have huniv : measureUnivNNReal (Measure.dirac ()) = 1 := by ext; simp [measureUnivNNReal]
    rw [huniv, NNReal.coe_one, Real.one_rpow, one_mul, norm_smul, norm_single_fin1, mul_one] at hle
    simpa [one_mul] using hle

private lemma diracTrace_apply_unit (r : ℝ) :
    diracTrace r () = r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  have h := (memLp_const (p := 2) (μ := Measure.dirac ())
    (r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).coeFn_toLp
  change (diracTrace r : Unit → EuclideanSpace ℝ (Fin 1)) =ᵐ[Measure.dirac ()]
    fun _ ↦ r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) at h
  rw [Filter.EventuallyEq, ae_dirac_eq] at h
  exact h

private lemma norm_diracTrace_eq (v : ℝ) : ‖diracTrace v‖ = ‖v‖ := by
  have hsq : ‖diracTrace v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_lp_eq_integral, integral_dirac, diracTrace_apply_unit, norm_smul,
      norm_single_fin1, mul_one]
  exact (abs_eq_abs.1 ((sq_eq_sq_iff_abs_eq_abs _ _).1 hsq)).elim id fun h ↦ by
    linarith [norm_nonneg (diracTrace v), norm_nonneg v]

private lemma convexOn_univ_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (norm : E → ℝ) :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    simp only [smul_eq_mul]
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]⟩

private lemma real_toDual_apply (x y : ℝ) :
    (InnerProductSpace.toDual ℝ ℝ).toContinuousLinearMap x y = x * y := by
  change ⟪x, y⟫ = x * y; simp [mul_comm]

private lemma real_toDual_symm_stronglyMonotone :
    IsStronglyMonotoneOp (InnerProductSpace.toDual ℝ ℝ).toContinuousLinearMap 1 ∧
      ∀ v₁ v₂ : ℝ, (InnerProductSpace.toDual ℝ ℝ).toContinuousLinearMap v₁ v₂ =
        (InnerProductSpace.toDual ℝ ℝ).toContinuousLinearMap v₂ v₁ := by
  refine ⟨⟨zero_lt_one, fun v₁ v₂ ↦ ?_⟩, fun v₁ v₂ ↦ ?_⟩
  · rw [sub_apply, real_toDual_apply, real_toDual_apply, Real.norm_eq_abs, sq_abs]
    linarith [show (v₁ - v₂) ^ 2 = v₁ * (v₁ - v₂) - v₂ * (v₁ - v₂) by ring]
  · rw [real_toDual_apply, real_toDual_apply, mul_comm]

private lemma neg_inner_symm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z₁ z₂ : E) : -⟪z₁, z₂ - z₁⟫ - ⟪z₂, z₁ - z₂⟫ = ‖z₁ - z₂‖ ^ 2 := by
  rw [show z₂ - z₁ = -(z₁ - z₂) by abel, inner_neg_right, neg_neg]
  have hin : ⟪z₁, z₁ - z₂⟫ - ⟪z₂, z₁ - z₂⟫ = ‖z₁ - z₂‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  linarith

/-- **Non-vacuity witness**: on `H = ℝ` with `m = 1` and `μ = Measure.dirac ()`, the nonconvex
nonsmooth `j _ z = ‖z‖ - (1 / 4) * ‖z‖ ^ 2` satisfies `IsClarkePotential μ j 1 (1 / 2) (1 / 2)`
and `(1 / 2) * 1 ^ 2 < 1`, with unique HVI solution and global energy minimizer `u = 1 ≠ 0`. -/
private theorem exists_nontrivial_ellipticHVI_witness :
    ∃ (γ : ℝ →L[ℝ] Lp (EuclideanSpace ℝ (Fin 1)) 2 (Measure.dirac ()))
      (j : Unit → EuclideanSpace ℝ (Fin 1) → ℝ) (f : StrongDual ℝ ℝ) (u : ℝ),
      (∀ v : ℝ, ‖γ v‖ = ‖v‖) ∧ ¬ ConvexOn ℝ Set.univ (j ()) ∧ (clarkeSubdiff (j ()) 0).Nontrivial ∧
      IsClarkePotential (Measure.dirac ()) j 1 (1 / 2) (1 / 2) ∧ u ≠ 0 ∧
      IsEllipticHVISolution (InnerProductSpace.toDual ℝ ℝ).toContinuousLinearMap γ j f u ∧
      IsMinOn (hviEnergy (InnerProductSpace.toDual ℝ ℝ).toContinuousLinearMap γ j f) Set.univ u ∧
      (∀ w : ℝ,
        IsEllipticHVISolution (InnerProductSpace.toDual ℝ ℝ).toContinuousLinearMap γ j f w →
          w = u) := by
  let Z := EuclideanSpace ℝ (Fin 1)
  let e₀ : Z := EuclideanSpace.single 0 (1 : ℝ)
  let A : ℝ →L[ℝ] StrongDual ℝ ℝ := (InnerProductSpace.toDual ℝ ℝ).toContinuousLinearMap
  obtain ⟨hA_mono, hA_symm⟩ := real_toDual_symm_stronglyMonotone
  let j : Unit → Z → ℝ := fun _ z ↦ ‖z‖ - (1 / 4 : ℝ) * ‖z‖ ^ 2
  let f : StrongDual ℝ ℝ := InnerProductSpace.toDual ℝ ℝ (3 / 2 : ℝ)
  have hj_split : j () = (fun z : Z ↦ ‖z‖) + (fun z : Z ↦ (-(1 / 2 : ℝ) / 2) * ‖z‖ ^ 2) := by
    ext z; simp [j]; ring
  have hnorm_lip_with : LipschitzWith 1 (norm : Z → ℝ) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]; exact abs_norm_sub_norm_le a b
  have hnorm_lip : LocallyLipschitz (norm : Z → ℝ) := hnorm_lip_with.locallyLipschitz
  have hj_lip : LocallyLipschitz (j ()) := by
    rw [hj_split]; exact hnorm_lip.add (locallyLipschitz_half_norm_sq_local (-(1 / 2)))
  have hj_dir : ∀ z w : Z,
      clarkeDirDeriv (j ()) z w = clarkeDirDeriv norm z w - (1 / 2 : ℝ) * ⟪z, w⟫ := fun z w ↦ by
    rw [hj_split, clarkeDirDeriv_add_strict_local hnorm_lip (locallyLipschitz_half_norm_sq_local _)
      z w (hasStrictFDerivAt_half_norm_sq_local (-(1 / 2)) z),
      innerSL_apply_apply, real_inner_smul_left]; ring
  have hnorm_dir_le : ∀ z w : Z, |clarkeDirDeriv norm z w| ≤ ‖w‖ := fun z w ↦ by
    simpa using abs_clarkeDirDeriv_le_of_lipschitzOnWith (x := z) (U := Set.univ) univ_mem
      hnorm_lip_with.lipschitzOnWith w
  have hj_pot : IsClarkePotential (Measure.dirac ()) j 1 (1 / 2) (1 / 2) := by
    refine ⟨by norm_num, by norm_num, by norm_num, fun _ ↦ measurable_const,
      ⟨0, integrable_dirac (by simp)⟩, ?_, ?_, ?_⟩
    · rw [Filter.Eventually, ae_dirac_eq]; exact hj_lip
    · rw [Filter.Eventually, ae_dirac_eq]; intro z ξ hξ
      refine ξ.opNorm_le_bound (by positivity) fun w ↦ ?_
      have hpos : ξ w ≤ (1 + (1 / 2 : ℝ) * ‖z‖) * ‖w‖ := by
        have h1 := (mem_clarkeSubdiff_iff.1 hξ) w; rw [hj_dir z w] at h1
        have h2 := (le_abs_self _).trans (hnorm_dir_le z w)
        have h3 : -(1 / 2 : ℝ) * ⟪z, w⟫ ≤ (1 / 2 : ℝ) * ‖z‖ * ‖w‖ := by
          nlinarith [(abs_le.1 (abs_real_inner_le_norm z w)).1]
        linarith [show (1 + (1 / 2 : ℝ) * ‖z‖) * ‖w‖ = ‖w‖ + (1 / 2 : ℝ) * ‖z‖ * ‖w‖ by ring]
      have hneg : -ξ w ≤ (1 + (1 / 2 : ℝ) * ‖z‖) * ‖w‖ := by
        have h1 := (mem_clarkeSubdiff_iff.1 hξ) (-w)
        rw [ξ.map_neg, hj_dir z (-w), inner_neg_right] at h1
        have h2 := (le_abs_self _).trans (hnorm_dir_le z (-w)); rw [norm_neg] at h2
        have h3 : (1 / 2 : ℝ) * ⟪z, w⟫ ≤ (1 / 2 : ℝ) * ‖z‖ * ‖w‖ := by
          nlinarith [(abs_le.1 (abs_real_inner_le_norm z w)).2]
        linarith [show (1 + (1 / 2 : ℝ) * ‖z‖) * ‖w‖ = ‖w‖ + (1 / 2 : ℝ) * ‖z‖ * ‖w‖ by ring]
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, hpos⟩
    · rw [Filter.Eventually, ae_dirac_eq]; intro z₁ z₂
      have hn1 : clarkeDirDeriv norm z₁ (z₂ - z₁) ≤ ‖z₂‖ - ‖z₁‖ := by
        simpa [add_sub_cancel] using convex_tendsto_dirDeriv_le convexOn_univ_norm
          (tendsto_sub_div_clarkeDirDeriv_of_convex convexOn_univ_norm continuous_norm z₁ (z₂ - z₁))
      have hn2 : clarkeDirDeriv norm z₂ (z₁ - z₂) ≤ ‖z₁‖ - ‖z₂‖ := by
        simpa [add_sub_cancel] using convex_tendsto_dirDeriv_le convexOn_univ_norm
          (tendsto_sub_div_clarkeDirDeriv_of_convex convexOn_univ_norm continuous_norm z₂ (z₁ - z₂))
      rw [hj_dir z₁ (z₂ - z₁), hj_dir z₂ (z₁ - z₂)]
      linarith [neg_inner_symm_sq z₁ z₂]
  have hnot_conv : ¬ ConvexOn ℝ Set.univ (j ()) := by
    intro hc
    have hmid := hc.2 (mem_univ e₀) (mem_univ ((3 : ℝ) • e₀))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • ((3 : ℝ) • e₀) = (2 : ℝ) • e₀ by module] at hmid
    simp only [j, smul_eq_mul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), e₀] at hmid
    rw [norm_single_fin1] at hmid; norm_num at hmid
  have hnontriv : (clarkeSubdiff (j ()) 0).Nontrivial := by
    let ξ₁ : Z →L[ℝ] ℝ := InnerProductSpace.toDual ℝ Z e₀
    let ξ₂ : Z →L[ℝ] ℝ := InnerProductSpace.toDual ℝ Z (-e₀)
    have hdir0 : ∀ w : Z, clarkeDirDeriv (j ()) 0 w = ‖w‖ := fun w ↦ by
      rw [hj_dir 0 w, inner_zero_left, mul_zero, sub_zero]
      refine le_antisymm ((le_abs_self _).trans (hnorm_dir_le 0 w)) ?_
      have hlim := tendsto_sub_div_clarkeDirDeriv_of_convex convexOn_univ_norm continuous_norm 0 w
      have hcongr : Tendsto (fun t : ℝ ↦ (‖0 + t • w‖ - ‖(0 : Z)‖) / t)
          (𝓝[>] (0 : ℝ)) (𝓝 ‖w‖) := (tendsto_const_nhds (x := ‖w‖)).congr' <| by
        filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
        rw [zero_add, norm_zero, sub_zero, norm_smul, Real.norm_of_nonneg ht.le,
          mul_div_cancel_left₀ _ ht.ne']
      exact (tendsto_nhds_unique hlim hcongr).ge
    refine ⟨ξ₁, mem_clarkeSubdiff_iff.2 fun w ↦ ?_, ξ₂, mem_clarkeSubdiff_iff.2 fun w ↦ ?_,
        fun heq ↦ ?_⟩
    · rw [hdir0 w]; simp only [ξ₁, InnerProductSpace.toDual_apply_apply]
      calc ⟪e₀, w⟫ ≤ ‖e₀‖ * ‖w‖ := (le_abs_self _).trans (abs_real_inner_le_norm e₀ w)
        _ = ‖w‖ := by rw [show ‖e₀‖ = 1 from norm_single_fin1, one_mul]
    · rw [hdir0 w]; simp only [ξ₂, InnerProductSpace.toDual_apply_apply]
      calc ⟪-e₀, w⟫ ≤ ‖-e₀‖ * ‖w‖ := (le_abs_self _).trans (abs_real_inner_le_norm (-e₀) w)
        _ = ‖w‖ := by rw [norm_neg, show ‖e₀‖ = 1 from norm_single_fin1, one_mul]
    · have hv := DFunLike.congr_fun heq e₀
      simp only [ξ₁, ξ₂, InnerProductSpace.toDual_apply_apply, inner_neg_left,
        real_inner_self_eq_norm_sq, show ‖e₀‖ = 1 from norm_single_fin1, one_pow] at hv
      norm_num at hv
  have hmin : IsMinOn (hviEnergy A diracTrace j f) Set.univ (1 : ℝ) := by
    rw [isMinOn_univ_iff]; intro v
    have heval : ∀ r : ℝ, hviEnergy A diracTrace j f r =
        (1 / 4 : ℝ) * r ^ 2 + |r| - (3 / 2 : ℝ) * r := fun r ↦ by
      rw [hviEnergy_def, integral_dirac, diracTrace_apply_unit, real_toDual_apply]
      have hf_apply : f r = (3 / 2 : ℝ) * r := by
        simp only [f, InnerProductSpace.toDual_apply_apply, RCLike.inner_apply, conj_trivial]; ring
      rw [hf_apply]
      simp only [j, norm_smul, Real.norm_eq_abs]; rw [norm_single_fin1, mul_one, sq_abs]; ring
    rw [heval 1, heval v, show (1 / 4 : ℝ) * 1 ^ 2 + |(1 : ℝ)| - (3 / 2 : ℝ) * 1 = -(1 / 4 : ℝ)
      by norm_num]
    linarith [sq_nonneg (v - 1), le_abs_self v]
  have hγ_bd : ∀ v : ℝ, ‖diracTrace v‖ ≤ 1 * ‖v‖ := fun v ↦ by rw [norm_diracTrace_eq, one_mul]
  have hsol : IsEllipticHVISolution A diracTrace j f 1 :=
    (isMinOn_hviEnergy_iff_isEllipticHVISolution (c_Γ := 1) hA_symm hA_mono hj_pot hγ_bd
      (by norm_num) f 1).1 hmin
  refine ⟨diracTrace, j, f, 1, norm_diracTrace_eq, hnot_conv, hnontriv, hj_pot, one_ne_zero,
    hsol, hmin, fun w hw ↦ eq_of_isEllipticHVISolution (c_Γ := 1) hA_mono hj_pot hγ_bd
      (by norm_num) hw hsol⟩

/-- **Critical-threshold sharpness witness**: at `α_j * c_Γ ^ 2 = m_A` (`H = ℝ`, `m_A = 1`,
`c_Γ = 1`, `α_j = 1`, `j _ z = -(1 / 2) * ‖z‖ ^ 2`, `f = 0`), every `u : ℝ` solves the elliptic
hemivariational inequality, so uniqueness fails at equality. -/
theorem exists_nonunique_isEllipticHVISolution_at_threshold :
    ∃ (γ : ℝ →L[ℝ] Lp (EuclideanSpace ℝ (Fin 1)) 2 (Measure.dirac ()))
      (j : Unit → EuclideanSpace ℝ (Fin 1) → ℝ),
      (∀ v : ℝ, ‖γ v‖ ≤ 1 * ‖v‖) ∧ IsClarkePotential (Measure.dirac ()) j 0 1 1 ∧
      IsStronglyMonotoneOp (InnerProductSpace.toDual ℝ ℝ).toContinuousLinearMap 1 ∧
      (∀ u : ℝ, IsEllipticHVISolution (InnerProductSpace.toDual ℝ ℝ).toContinuousLinearMap
        γ j 0 u) ∧
      ¬ ∃! u : ℝ, IsEllipticHVISolution (InnerProductSpace.toDual ℝ ℝ).toContinuousLinearMap
        γ j 0 u := by
  let Z := EuclideanSpace ℝ (Fin 1)
  let A : ℝ →L[ℝ] StrongDual ℝ ℝ := (InnerProductSpace.toDual ℝ ℝ).toContinuousLinearMap
  obtain ⟨hA_mono, -⟩ := real_toDual_symm_stronglyMonotone
  let j : Unit → Z → ℝ := fun _ z ↦ -(1 / 2 : ℝ) * ‖z‖ ^ 2
  have hj_strict : ∀ z : Z, HasStrictFDerivAt (j ()) (innerSL ℝ (-z)) z := fun z ↦ by
    simpa only [j, neg_div, neg_one_smul] using hasStrictFDerivAt_half_norm_sq_local (-1) z
  have hj_dir : ∀ z w : Z, clarkeDirDeriv (j ()) z w = -⟪z, w⟫ := fun z w ↦ by
    rw [clarkeDirDeriv_eq_of_hasStrictFDerivAt (hj_strict z) w, innerSL_apply_apply,
      inner_neg_left]
  have hj_pot : IsClarkePotential (Measure.dirac ()) j 0 1 1 := by
    refine ⟨le_rfl, zero_le_one, zero_le_one, fun _ ↦ measurable_const,
      ⟨0, integrable_dirac (by simp)⟩, ?_, ?_, ?_⟩
    · rw [Filter.Eventually, ae_dirac_eq]
      change LocallyLipschitz (j ())
      rw [show j () = fun y : Z ↦ ((-1 : ℝ) / 2) * ‖y‖ ^ 2 by ext z; simp [j]; ring]
      exact locallyLipschitz_half_norm_sq_local (-1)
    · rw [Filter.Eventually, ae_dirac_eq]; intro z ξ hξ
      have heq : ξ = innerSL ℝ (-z) := by
        rw [← mem_singleton_iff, ← clarkeSubdiff_eq_singleton_of_hasStrictFDerivAt (hj_strict z)]
        exact hξ
      rw [heq, innerSL_apply_norm, norm_neg, zero_add, one_mul]
    · rw [Filter.Eventually, ae_dirac_eq]; intro z₁ z₂
      rw [hj_dir z₁ (z₂ - z₁), hj_dir z₂ (z₁ - z₂)]
      linarith [neg_inner_symm_sq z₁ z₂]
  have hsol : ∀ u : ℝ, IsEllipticHVISolution A diracTrace j 0 u := fun u v ↦ by
    rw [integral_dirac, diracTrace_apply_unit, diracTrace_apply_unit, hj_dir, zero_apply,
      real_toDual_apply, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_single_fin1]; linarith
  have hnot_uniq : ¬ ∃! u : ℝ, IsEllipticHVISolution A diracTrace j 0 u := by
    rintro ⟨u, -, hu⟩; exact one_ne_zero ((hu 1 (hsol 1)).trans (hu 0 (hsol 0)).symm)
  exact ⟨diracTrace, j, fun v ↦ by rw [norm_diracTrace_eq, one_mul], hj_pot, hA_mono, hsol,
    hnot_uniq⟩

end Witnesses
end PaperLib.Variational.Hemivariational
end
end
