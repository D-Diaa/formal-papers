/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.Sobolev.W1p.Basic

import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Function.EssSup

/-!
# De Giorgi Classes and Essential Oscillation on Balls

This module formalizes the De Giorgi classes $DG^+$, $DG^-$, $DG$, and shift-invariant $DG_0$
on open subsets $\Omega \subseteq \mathbb{R}^N$ ($1 < p < N$), together with essential supremum,
essential infimum, and essential oscillation functionals on Euclidean balls under standard Lean
axioms.

## Main declarations

* `EllipticPDE.InDeGiorgiClassPlus`, `EllipticPDE.InDeGiorgiClassMinus`,
  `EllipticPDE.InDeGiorgiClass`, `EllipticPDE.InShiftInvariantDeGiorgiClass`: De Giorgi classes
  with definitional unfoldings, `@[simp, grind =]` characterizations, parameter projections, domain
  monotonicity (`mono`), almost-everywhere congruence (`congr_ae`), shift/reflection/scaling
  invariance (`sub_const`, `neg`, `smul_pos`), `W1p` constructors, and non-vacuity / non-tautology
  witnesses.
* `EllipticPDE.essSupBall`, `EllipticPDE.essInfBall`, `EllipticPDE.oscBall`: essential supremum,
  essential infimum, and essential oscillation on open Euclidean balls, with nonnegativity, radial
  monotonicity, and shift/reflection/scaling laws.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace EllipticPDE

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)

/-! ### Upper De Giorgi class `DG+` -/

section DeGiorgiPlus

/-- Upper De Giorgi class $DG^+(\Omega, p, \lambda, \lambda_*, \chi, \varepsilon, R_0, k_0)$ for
a function `v : ℝ^[N] → ℝ` with weak gradient field `grad_v : ℝ^[N] → ℝ^[N]` on an open set
`Ω ⊆ ℝ^[N]`: $1 < p < N$, $(v, \mathrm{grad\_v}) \in W^{1,p}_{\mathrm{loc}}(\Omega)$, and for all
$k \ge k_0 \ge 0$ and concentric balls $B_\varrho(x_0) \subset B_R(x_0) \Subset \Omega$ with
$0 < \varrho < R < R_0$,
$$\int_{B_\varrho(x_0) \cap \{v > k\}} \|\nabla v\|^p
  \le \frac{\lambda}{(R - \varrho)^p} \int_{B_R(x_0) \cap \{v > k\}} (v - k)^p
    + \lambda_* (\chi^p + k^p R^{-N\varepsilon})
      |B_R(x_0) \cap \{v > k\}|^{1 - p/N + \varepsilon}.$$ -/
def InDeGiorgiClassPlus {N : ℕ} (Ω : Opens ℝ^[N]) (p lam lamStar chi eps R0 k0 : ℝ)
    (v : ℝ^[N] → ℝ) (grad_v : ℝ^[N] → ℝ^[N]) : Prop :=
  1 < p ∧ p < (N : ℝ) ∧
    0 < lam ∧ 0 ≤ lamStar ∧ 0 ≤ chi ∧ 0 < eps ∧ 0 < R0 ∧ 0 ≤ k0 ∧
    (∀ (x₀ : ℝ^[N]) (R : ℝ), 0 < R → closedBall x₀ R ⊆ (Ω : Set ℝ^[N]) →
      MemLp v (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) ∧
        MemLp grad_v (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) ∧
        HasWeakFDerivOn volume ⟨ball x₀ R, isOpen_ball⟩ v (fun x ↦ innerSL ℝ (grad_v x))) ∧
    ∀ (x₀ : ℝ^[N]) (ϱ R k : ℝ),
      k0 ≤ k → 0 < ϱ → ϱ < R → R < R0 → closedBall x₀ R ⊆ (Ω : Set ℝ^[N]) →
        ∫ x in ball x₀ ϱ ∩ {y | k < v y}, ‖grad_v x‖ ^ p ≤
          lam / (R - ϱ) ^ p * (∫ x in ball x₀ R ∩ {y | k < v y}, (v x - k) ^ p) +
            lamStar * (chi ^ p + k ^ p * R ^ (-(N : ℝ) * eps)) *
              ((volume.restrict (ball x₀ R)).real {y | k < v y}) ^ (1 - p / (N : ℝ) + eps)

/-- Definitional unfolding of `EllipticPDE.InDeGiorgiClassPlus`. -/
theorem inDeGiorgiClassPlus_def {N : ℕ} (Ω : Opens ℝ^[N]) (p lam lamStar chi eps R0 k0 : ℝ)
    (v : ℝ^[N] → ℝ) (grad_v : ℝ^[N] → ℝ^[N]) :
    InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 v grad_v =
      (1 < p ∧ p < (N : ℝ) ∧
        0 < lam ∧ 0 ≤ lamStar ∧ 0 ≤ chi ∧ 0 < eps ∧ 0 < R0 ∧ 0 ≤ k0 ∧
        (∀ (x₀ : ℝ^[N]) (R : ℝ), 0 < R → closedBall x₀ R ⊆ (Ω : Set ℝ^[N]) →
          MemLp v (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) ∧
            MemLp grad_v (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) ∧
            HasWeakFDerivOn volume ⟨ball x₀ R, isOpen_ball⟩ v
              (fun x ↦ innerSL ℝ (grad_v x))) ∧
        ∀ (x₀ : ℝ^[N]) (ϱ R k : ℝ),
          k0 ≤ k → 0 < ϱ → ϱ < R → R < R0 → closedBall x₀ R ⊆ (Ω : Set ℝ^[N]) →
            ∫ x in ball x₀ ϱ ∩ {y | k < v y}, ‖grad_v x‖ ^ p ≤
              lam / (R - ϱ) ^ p * (∫ x in ball x₀ R ∩ {y | k < v y}, (v x - k) ^ p) +
                lamStar * (chi ^ p + k ^ p * R ^ (-(N : ℝ) * eps)) *
                  ((volume.restrict (ball x₀ R)).real {y | k < v y}) ^
                    (1 - p / (N : ℝ) + eps)) := by rfl

/-- Characterization of `EllipticPDE.InDeGiorgiClassPlus`. -/
@[simp, grind =] theorem inDeGiorgiClassPlus_iff {N : ℕ} {Ω : Opens ℝ^[N]}
    {p lam lamStar chi eps R0 k0 : ℝ} {v : ℝ^[N] → ℝ} {grad_v : ℝ^[N] → ℝ^[N]} :
    InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 v grad_v ↔
      1 < p ∧ p < (N : ℝ) ∧
        0 < lam ∧ 0 ≤ lamStar ∧ 0 ≤ chi ∧ 0 < eps ∧ 0 < R0 ∧ 0 ≤ k0 ∧
        (∀ (x₀ : ℝ^[N]) (R : ℝ), 0 < R → closedBall x₀ R ⊆ (Ω : Set ℝ^[N]) →
          MemLp v (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) ∧
            MemLp grad_v (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) ∧
            HasWeakFDerivOn volume ⟨ball x₀ R, isOpen_ball⟩ v
              (fun x ↦ innerSL ℝ (grad_v x))) ∧
        ∀ (x₀ : ℝ^[N]) (ϱ R k : ℝ),
          k0 ≤ k → 0 < ϱ → ϱ < R → R < R0 → closedBall x₀ R ⊆ (Ω : Set ℝ^[N]) →
            ∫ x in ball x₀ ϱ ∩ {y | k < v y}, ‖grad_v x‖ ^ p ≤
              lam / (R - ϱ) ^ p * (∫ x in ball x₀ R ∩ {y | k < v y}, (v x - k) ^ p) +
                lamStar * (chi ^ p + k ^ p * R ^ (-(N : ℝ) * eps)) *
                  ((volume.restrict (ball x₀ R)).real {y | k < v y}) ^
                    (1 - p / (N : ℝ) + eps) := by rfl

section Projections

variable {N : ℕ} {Ω : Opens ℝ^[N]} {p lam lamStar chi eps R0 k0 : ℝ}
  {v : ℝ^[N] → ℝ} {grad_v : ℝ^[N] → ℝ^[N]}

/-- Lower exponent bound `1 < p` from `InDeGiorgiClassPlus`. -/
theorem InDeGiorgiClassPlus.one_lt_p
    (h : InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 v grad_v) : 1 < p :=
  (inDeGiorgiClassPlus_iff.1 h).1

/-- Subcritical dimension bound `p < N` from `InDeGiorgiClassPlus`. -/
theorem InDeGiorgiClassPlus.p_lt_dim
    (h : InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 v grad_v) : p < (N : ℝ) :=
  (inDeGiorgiClassPlus_iff.1 h).2.1

/-- Positivity of `lam` from `InDeGiorgiClassPlus`. -/
theorem InDeGiorgiClassPlus.lam_pos
    (h : InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 v grad_v) : 0 < lam :=
  (inDeGiorgiClassPlus_iff.1 h).2.2.1

/-- Nonnegativity of `lamStar` from `InDeGiorgiClassPlus`. -/
theorem InDeGiorgiClassPlus.lamStar_nonneg
    (h : InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 v grad_v) : 0 ≤ lamStar :=
  (inDeGiorgiClassPlus_iff.1 h).2.2.2.1

/-- Nonnegativity of `chi` from `InDeGiorgiClassPlus`. -/
theorem InDeGiorgiClassPlus.chi_nonneg
    (h : InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 v grad_v) : 0 ≤ chi :=
  (inDeGiorgiClassPlus_iff.1 h).2.2.2.2.1

/-- Positivity of `eps` from `InDeGiorgiClassPlus`. -/
theorem InDeGiorgiClassPlus.eps_pos
    (h : InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 v grad_v) : 0 < eps :=
  (inDeGiorgiClassPlus_iff.1 h).2.2.2.2.2.1

/-- Positivity of the threshold radius `R0` from `InDeGiorgiClassPlus`. -/
theorem InDeGiorgiClassPlus.r0_pos
    (h : InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 v grad_v) : 0 < R0 :=
  (inDeGiorgiClassPlus_iff.1 h).2.2.2.2.2.2.1

/-- Nonnegativity of the threshold level `k0` from `InDeGiorgiClassPlus`. -/
theorem InDeGiorgiClassPlus.k0_nonneg
    (h : InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 v grad_v) : 0 ≤ k0 :=
  (inDeGiorgiClassPlus_iff.1 h).2.2.2.2.2.2.2.1

/-- Local $L^p$ integrability of `v` on balls `closedBall x₀ R ⊆ Ω`. -/
theorem InDeGiorgiClassPlus.memLp_ball
    (h : InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 v grad_v)
    {x₀ : ℝ^[N]} {R : ℝ} (hR : 0 < R) (hsub : closedBall x₀ R ⊆ (Ω : Set ℝ^[N])) :
    MemLp v (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) :=
  ((inDeGiorgiClassPlus_iff.1 h).2.2.2.2.2.2.2.2.1 x₀ R hR hsub).1

/-- Local $L^p$ integrability of `grad_v` on balls `closedBall x₀ R ⊆ Ω`. -/
theorem InDeGiorgiClassPlus.memLp_grad_ball
    (h : InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 v grad_v)
    {x₀ : ℝ^[N]} {R : ℝ} (hR : 0 < R) (hsub : closedBall x₀ R ⊆ (Ω : Set ℝ^[N])) :
    MemLp grad_v (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) :=
  ((inDeGiorgiClassPlus_iff.1 h).2.2.2.2.2.2.2.2.1 x₀ R hR hsub).2.1

/-- Weak differentiability of `v` on `ball x₀ R` with weak gradient `grad_v`. -/
theorem InDeGiorgiClassPlus.hasWeakFDerivOn_ball
    (h : InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 v grad_v)
    {x₀ : ℝ^[N]} {R : ℝ} (hR : 0 < R) (hsub : closedBall x₀ R ⊆ (Ω : Set ℝ^[N])) :
    HasWeakFDerivOn volume ⟨ball x₀ R, isOpen_ball⟩ v (fun x ↦ innerSL ℝ (grad_v x)) :=
  ((inDeGiorgiClassPlus_iff.1 h).2.2.2.2.2.2.2.2.1 x₀ R hR hsub).2.2

/-- Upper level-set Caccioppoli inequality from `InDeGiorgiClassPlus`. -/
theorem InDeGiorgiClassPlus.caccioppoli
    (h : InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 v grad_v)
    {x₀ : ℝ^[N]} {ϱ R k : ℝ} (hk : k0 ≤ k) (hϱ : 0 < ϱ) (hϱR : ϱ < R) (hRR0 : R < R0)
    (hsub : closedBall x₀ R ⊆ (Ω : Set ℝ^[N])) :
    ∫ x in ball x₀ ϱ ∩ {y | k < v y}, ‖grad_v x‖ ^ p ≤
      lam / (R - ϱ) ^ p * (∫ x in ball x₀ R ∩ {y | k < v y}, (v x - k) ^ p) +
        lamStar * (chi ^ p + k ^ p * R ^ (-(N : ℝ) * eps)) *
          ((volume.restrict (ball x₀ R)).real {y | k < v y}) ^ (1 - p / (N : ℝ) + eps) :=
  (inDeGiorgiClassPlus_iff.1 h).2.2.2.2.2.2.2.2.2 x₀ ϱ R k hk hϱ hϱR hRR0 hsub

end Projections

/-- Monotonicity of `InDeGiorgiClassPlus` with respect to smaller open domains `Ω' ≤ Ω` and
smaller threshold radius `0 < R0' ≤ R0`. -/
theorem InDeGiorgiClassPlus.mono {N : ℕ} {Ω Ω' : Opens ℝ^[N]}
    {p lam lamStar chi eps R0 R0' k0 : ℝ} {v : ℝ^[N] → ℝ} {grad_v : ℝ^[N] → ℝ^[N]}
    (h : InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 v grad_v)
    (hΩ : Ω' ≤ Ω) (hR0' : 0 < R0') (hR0 : R0' ≤ R0) :
    InDeGiorgiClassPlus Ω' p lam lamStar chi eps R0' k0 v grad_v := by
  rw [inDeGiorgiClassPlus_iff] at h ⊢
  rcases h with ⟨hp1, hpN, hlam, hlamS, hchi, heps, _, hk0, hloc, hcacc⟩
  exact ⟨hp1, hpN, hlam, hlamS, hchi, heps, hR0', hk0,
    fun x₀ R hR hsub ↦ hloc x₀ R hR (hsub.trans hΩ),
    fun x₀ ϱ R k hk hϱ hϱR hRR0 hsub ↦
      hcacc x₀ ϱ R k hk hϱ hϱR (hRR0.trans_le hR0) (hsub.trans hΩ)⟩

/-- Almost-everywhere congruence of `InDeGiorgiClassPlus` in `(v, grad_v)`. -/
theorem InDeGiorgiClassPlus.congr_ae {N : ℕ} {Ω : Opens ℝ^[N]}
    {p lam lamStar chi eps R0 k0 : ℝ} {v v' : ℝ^[N] → ℝ} {grad_v grad_v' : ℝ^[N] → ℝ^[N]}
    (h : InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 v grad_v)
    (hv : v =ᵐ[volume.restrict (Ω : Set ℝ^[N])] v')
    (hg : grad_v =ᵐ[volume.restrict (Ω : Set ℝ^[N])] grad_v') :
    InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 v' grad_v' := by
  rw [inDeGiorgiClassPlus_iff] at h ⊢
  rcases h with ⟨hp1, hpN, hlam, hlamS, hchi, heps, hR0, hk0, hloc, hcacc⟩
  refine ⟨hp1, hpN, hlam, hlamS, hchi, heps, hR0, hk0, fun x₀ R hR hsub ↦ ?_,
    fun x₀ ϱ R k hk hϱ hϱR hRR0 hsub ↦ ?_⟩
  · have hBΩ : ball x₀ R ⊆ (Ω : Set ℝ^[N]) := ball_subset_closedBall.trans hsub
    have hvB : v =ᵐ[volume.restrict (ball x₀ R)] v' := ae_restrict_of_ae_restrict_of_subset hBΩ hv
    have hgB : grad_v =ᵐ[volume.restrict (ball x₀ R)] grad_v' :=
      ae_restrict_of_ae_restrict_of_subset hBΩ hg
    obtain ⟨hmv, hmg, hwd⟩ := hloc x₀ R hR hsub
    exact ⟨hmv.ae_eq hvB, hmg.ae_eq hgB,
      (hwd.congr_ae hvB).congr_ae_deriv (hgB.mono fun _ hx ↦ congrArg (innerSL ℝ) hx)⟩
  · have hRΩ : ball x₀ R ⊆ (Ω : Set ℝ^[N]) := ball_subset_closedBall.trans hsub
    have hϱΩ : ball x₀ ϱ ⊆ (Ω : Set ℝ^[N]) := (ball_subset_ball hϱR.le).trans hRΩ
    have hvR : v =ᵐ[volume.restrict (ball x₀ R)] v' := ae_restrict_of_ae_restrict_of_subset hRΩ hv
    have hvϱ : v =ᵐ[volume.restrict (ball x₀ ϱ)] v' := ae_restrict_of_ae_restrict_of_subset hϱΩ hv
    have hgϱ : grad_v =ᵐ[volume.restrict (ball x₀ ϱ)] grad_v' :=
      ae_restrict_of_ae_restrict_of_subset hϱΩ hg
    have hsetϱ : (ball x₀ ϱ ∩ {y | k < v y} : Set ℝ^[N]) =ᵐ[volume]
        (ball x₀ ϱ ∩ {y | k < v' y} : Set ℝ^[N]) := by
      have hae : ∀ᵐ y ∂volume, y ∈ ball x₀ ϱ → v y = v' y :=
        (ae_restrict_iff' measurableSet_ball).1 hvϱ
      filter_upwards [hae] with y hy
      simp only [mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ⟨hb, hk'⟩ ↦ ⟨hb, hy hb ▸ hk'⟩, fun ⟨hb, hk'⟩ ↦ ⟨hb, (hy hb).symm ▸ hk'⟩⟩
    have hsetR : (ball x₀ R ∩ {y | k < v y} : Set ℝ^[N]) =ᵐ[volume]
        (ball x₀ R ∩ {y | k < v' y} : Set ℝ^[N]) := by
      have hae : ∀ᵐ y ∂volume, y ∈ ball x₀ R → v y = v' y :=
        (ae_restrict_iff' measurableSet_ball).1 hvR
      filter_upwards [hae] with y hy
      simp only [mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ⟨hb, hk'⟩ ↦ ⟨hb, hy hb ▸ hk'⟩, fun ⟨hb, hk'⟩ ↦ ⟨hb, (hy hb).symm ▸ hk'⟩⟩
    have hmeas_eq : (volume.restrict (ball x₀ R)).real {y | k < v' y} =
        (volume.restrict (ball x₀ R)).real {y | k < v y} := by
      refine measureReal_congr ?_
      filter_upwards [hvR] with y hy
      simp [hy]
    have hlhs : ∫ x in ball x₀ ϱ ∩ {y | k < v' y}, ‖grad_v' x‖ ^ p =
        ∫ x in ball x₀ ϱ ∩ {y | k < v y}, ‖grad_v x‖ ^ p := by
      rw [setIntegral_congr_set hsetϱ.symm]
      refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset inter_subset_left ?_)
      filter_upwards [hgϱ] with x hx
      rw [hx]
    have hrhs_int : ∫ x in ball x₀ R ∩ {y | k < v' y}, (v' x - k) ^ p =
        ∫ x in ball x₀ R ∩ {y | k < v y}, (v x - k) ^ p := by
      rw [setIntegral_congr_set hsetR.symm]
      refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset inter_subset_left ?_)
      filter_upwards [hvR] with x hx
      rw [hx]
    calc ∫ x in ball x₀ ϱ ∩ {y | k < v' y}, ‖grad_v' x‖ ^ p
        = ∫ x in ball x₀ ϱ ∩ {y | k < v y}, ‖grad_v x‖ ^ p := hlhs
      _ ≤ lam / (R - ϱ) ^ p * (∫ x in ball x₀ R ∩ {y | k < v y}, (v x - k) ^ p) +
            lamStar * (chi ^ p + k ^ p * R ^ (-(N : ℝ) * eps)) *
              ((volume.restrict (ball x₀ R)).real {y | k < v y}) ^ (1 - p / (N : ℝ) + eps) :=
          hcacc x₀ ϱ R k hk hϱ hϱR hRR0 hsub
      _ = lam / (R - ϱ) ^ p * (∫ x in ball x₀ R ∩ {y | k < v' y}, (v' x - k) ^ p) +
            lamStar * (chi ^ p + k ^ p * R ^ (-(N : ℝ) * eps)) *
              ((volume.restrict (ball x₀ R)).real {y | k < v' y}) ^
                (1 - p / (N : ℝ) + eps) := by
          rw [hrhs_int, hmeas_eq]

private lemma hasWeakFDerivOn_const_ball {N : ℕ} (x₀ : ℝ^[N]) (R c : ℝ) :
    HasWeakFDerivOn volume ⟨ball x₀ R, isOpen_ball⟩ (fun _ : ℝ^[N] ↦ c) 0 := by
  have h1 : fderiv ℝ (fun _ : ℝ^[N] ↦ c) = (0 : ℝ^[N] → ℝ^[N] →L[ℝ] ℝ) := by
    ext x w; simp
  have hloc : LocallyIntegrableOn (fderiv ℝ (fun _ : ℝ^[N] ↦ c)) (ball x₀ R) volume := by
    rw [h1]
    exact locallyIntegrableOn_const (0 : ℝ^[N] →L[ℝ] ℝ)
  have h0 := hasWeakFDerivOn_of_differentiableOn (Ω := ⟨ball x₀ R, isOpen_ball⟩) hloc
    fun _ _ ↦ differentiableAt_const c
  rwa [h1] at h0

/-- Non-vacuity witness: every constant function `fun _ ↦ c` with zero gradient belongs to
`InDeGiorgiClassPlus` for any valid parameter tuple `(p, lam, lamStar, chi, eps, R0, k0)`. -/
theorem inDeGiorgiClassPlus_const {N : ℕ} (Ω : Opens ℝ^[N]) {p lam lamStar chi eps R0 k0 : ℝ}
    (hp1 : 1 < p) (hpN : p < (N : ℝ)) (hlam : 0 < lam) (hlamS : 0 ≤ lamStar) (hchi : 0 ≤ chi)
    (heps : 0 < eps) (hR0 : 0 < R0) (hk0 : 0 ≤ k0) (c : ℝ) :
    InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 (fun _ ↦ c) (fun _ ↦ 0) := by
  rw [inDeGiorgiClassPlus_iff]
  refine ⟨hp1, hpN, hlam, hlamS, hchi, heps, hR0, hk0, fun x₀ R _ _ ↦ ?_,
    fun x₀ ϱ R k hk hϱ hϱR _ _ ↦ ?_⟩
  · have : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    refine ⟨memLp_const c, memLp_const 0, ?_⟩
    rw [show (fun _ : ℝ^[N] ↦ innerSL ℝ (0 : ℝ^[N])) = 0 from funext fun _ ↦ map_zero _]
    exact hasWeakFDerivOn_const_ball x₀ R c
  · have hp0 : p ≠ 0 := by linarith
    simp only [norm_zero, Real.zero_rpow hp0, integral_zero]
    have hmeas : MeasurableSet ({y : ℝ^[N] | k < c}) := by
      by_cases hkc : k < c <;> simp [hkc]
    have ht1 : 0 ≤ lam / (R - ϱ) ^ p *
        (∫ x in ball x₀ R ∩ {y | k < c}, (c - k) ^ p) :=
      mul_nonneg (div_nonneg hlam.le (Real.rpow_nonneg (sub_nonneg.2 hϱR.le) _))
        (setIntegral_nonneg (measurableSet_ball.inter hmeas) fun _ hx ↦
          Real.rpow_nonneg (sub_nonneg.2 hx.2.le) _)
    have ht2 : 0 ≤ lamStar * (chi ^ p + k ^ p * R ^ (-(N : ℝ) * eps)) *
        ((volume.restrict (ball x₀ R)).real {y | k < c}) ^ (1 - p / (N : ℝ) + eps) :=
      mul_nonneg (mul_nonneg hlamS (add_nonneg (Real.rpow_nonneg hchi _)
        (mul_nonneg (Real.rpow_nonneg (hk0.trans hk) _)
          (Real.rpow_nonneg (hϱ.trans hϱR).le _))))
        (Real.rpow_nonneg measureReal_nonneg _)
    exact add_nonneg ht1 ht2

/-- Non-tautology witness: `InDeGiorgiClassPlus` fails whenever `lam ≤ 0`. -/
theorem not_inDeGiorgiClassPlus_of_nonpos_lam {N : ℕ} (Ω : Opens ℝ^[N])
    {p lam lamStar chi eps R0 k0 : ℝ} (hlam : lam ≤ 0) (v : ℝ^[N] → ℝ) (grad_v : ℝ^[N] → ℝ^[N]) :
    ¬ InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 v grad_v :=
  fun h ↦ not_lt.2 hlam h.lam_pos

private lemma local_w1p_of_w1p {N : ℕ} {Ω : Opens ℝ^[N]} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (u : W1p volume Ω (ENNReal.ofReal p)) :
    ∀ (x₀ : ℝ^[N]) (R : ℝ), 0 < R → closedBall x₀ R ⊆ (Ω : Set ℝ^[N]) →
      MemLp (W1p.value u : ℝ^[N] → ℝ) (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) ∧
        MemLp (W1p.gradient u : ℝ^[N] → ℝ^[N]) (ENNReal.ofReal p)
          (volume.restrict (ball x₀ R)) ∧
        HasWeakFDerivOn volume ⟨ball x₀ R, isOpen_ball⟩ (W1p.value u : ℝ^[N] → ℝ)
          (fun x ↦ innerSL ℝ (W1p.gradient u x)) := by
  intro x₀ R _ hsub
  let B : Opens ℝ^[N] := ⟨ball x₀ R, isOpen_ball⟩
  have hBO : B ≤ Ω := ball_subset_closedBall.trans hsub
  let w := W1p.restrictL hBO u
  have hv : ⇑(W1p.value w) =ᵐ[volume.restrict (ball x₀ R)] (W1p.value u : ℝ^[N] → ℝ) :=
    W1p.value_restrictL_ae hBO u
  have hg : ⇑(W1p.gradient w) =ᵐ[volume.restrict (ball x₀ R)] (W1p.gradient u : ℝ^[N] → ℝ^[N]) :=
    W1p.gradient_restrictL_ae hBO u
  exact ⟨(Lp.memLp (W1p.value w)).ae_eq hv, (Lp.memLp (W1p.gradient w)).ae_eq hg,
    ((W1p.hasWeakFDerivOn w).congr_ae hv).congr_ae_deriv
      (hg.mono fun _ hx ↦ congrArg (innerSL ℝ) hx)⟩

/-- Every Sobolev function `u : W1p volume Ω (ENNReal.ofReal p)` satisfying the upper level-set
Caccioppoli inequality belongs to `InDeGiorgiClassPlus` with `v = W1p.value u` and
`grad_v = W1p.gradient u`. -/
theorem inDeGiorgiClassPlus_of_w1p {N : ℕ} {Ω : Opens ℝ^[N]} {p lam lamStar chi eps R0 k0 : ℝ}
    (hp1 : 1 < p) (hpN : p < (N : ℝ)) (hlam : 0 < lam) (hlamS : 0 ≤ lamStar) (hchi : 0 ≤ chi)
    (heps : 0 < eps) (hR0 : 0 < R0) (hk0 : 0 ≤ k0)
    [Fact (1 ≤ ENNReal.ofReal p)] (u : W1p volume Ω (ENNReal.ofReal p))
    (hcacc : ∀ (x₀ : ℝ^[N]) (ϱ R k : ℝ),
      k0 ≤ k → 0 < ϱ → ϱ < R → R < R0 → closedBall x₀ R ⊆ (Ω : Set ℝ^[N]) →
        ∫ x in ball x₀ ϱ ∩ {y | k < W1p.value u y}, ‖W1p.gradient u x‖ ^ p ≤
          lam / (R - ϱ) ^ p *
              (∫ x in ball x₀ R ∩ {y | k < W1p.value u y}, (W1p.value u x - k) ^ p) +
            lamStar * (chi ^ p + k ^ p * R ^ (-(N : ℝ) * eps)) *
              ((volume.restrict (ball x₀ R)).real {y | k < W1p.value u y}) ^
                (1 - p / (N : ℝ) + eps)) :
    InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 (W1p.value u) (W1p.gradient u) := by
  rw [inDeGiorgiClassPlus_iff]
  exact ⟨hp1, hpN, hlam, hlamS, hchi, heps, hR0, hk0, local_w1p_of_w1p u, hcacc⟩

end DeGiorgiPlus

/-! ### Lower and full De Giorgi classes `DG-` and `DG` -/

section DeGiorgiMinusAndFull

/-- Lower De Giorgi class $DG^-(\Omega, p, \lambda, \lambda_*, \chi, \varepsilon, R_0, k_0)$,
defined by requiring `(-v, -grad_v)` to lie in `InDeGiorgiClassPlus`. -/
def InDeGiorgiClassMinus {N : ℕ} (Ω : Opens ℝ^[N]) (p lam lamStar chi eps R0 k0 : ℝ)
    (v : ℝ^[N] → ℝ) (grad_v : ℝ^[N] → ℝ^[N]) : Prop :=
  InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 (-v) (-grad_v)

/-- Definitional unfolding of `EllipticPDE.InDeGiorgiClassMinus`. -/
theorem inDeGiorgiClassMinus_def {N : ℕ} (Ω : Opens ℝ^[N]) (p lam lamStar chi eps R0 k0 : ℝ)
    (v : ℝ^[N] → ℝ) (grad_v : ℝ^[N] → ℝ^[N]) :
    InDeGiorgiClassMinus Ω p lam lamStar chi eps R0 k0 v grad_v =
      InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 (-v) (-grad_v) := by rfl

/-- Characterization of `EllipticPDE.InDeGiorgiClassMinus`. -/
@[simp, grind =] theorem inDeGiorgiClassMinus_iff {N : ℕ} {Ω : Opens ℝ^[N]}
    {p lam lamStar chi eps R0 k0 : ℝ} {v : ℝ^[N] → ℝ} {grad_v : ℝ^[N] → ℝ^[N]} :
    InDeGiorgiClassMinus Ω p lam lamStar chi eps R0 k0 v grad_v ↔
      InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 (-v) (-grad_v) := by rfl

/-- Explicit sublevel-set characterization of `InDeGiorgiClassMinus` for levels `m ≤ -k0 ≤ 0` and
sublevel sets `{y | v y < m}`. -/
theorem inDeGiorgiClassMinus_iff_sublevel {N : ℕ} {Ω : Opens ℝ^[N]}
    {p lam lamStar chi eps R0 k0 : ℝ} {v : ℝ^[N] → ℝ} {grad_v : ℝ^[N] → ℝ^[N]} :
    InDeGiorgiClassMinus Ω p lam lamStar chi eps R0 k0 v grad_v ↔
      1 < p ∧ p < (N : ℝ) ∧
        0 < lam ∧ 0 ≤ lamStar ∧ 0 ≤ chi ∧ 0 < eps ∧ 0 < R0 ∧ 0 ≤ k0 ∧
        (∀ (x₀ : ℝ^[N]) (R : ℝ), 0 < R → closedBall x₀ R ⊆ (Ω : Set ℝ^[N]) →
          MemLp v (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) ∧
            MemLp grad_v (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) ∧
            HasWeakFDerivOn volume ⟨ball x₀ R, isOpen_ball⟩ v
              (fun x ↦ innerSL ℝ (grad_v x))) ∧
        ∀ (x₀ : ℝ^[N]) (ϱ R m : ℝ),
          m ≤ -k0 → 0 < ϱ → ϱ < R → R < R0 → closedBall x₀ R ⊆ (Ω : Set ℝ^[N]) →
            ∫ x in ball x₀ ϱ ∩ {y | v y < m}, ‖grad_v x‖ ^ p ≤
              lam / (R - ϱ) ^ p * (∫ x in ball x₀ R ∩ {y | v y < m}, (m - v x) ^ p) +
                lamStar * (chi ^ p + |m| ^ p * R ^ (-(N : ℝ) * eps)) *
                  ((volume.restrict (ball x₀ R)).real {y | v y < m}) ^
                    (1 - p / (N : ℝ) + eps) := by
  rw [inDeGiorgiClassMinus_iff, inDeGiorgiClassPlus_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun hk0 ↦ and_congr ?_ ?_
  · refine ⟨fun h x₀ R hR hsub ↦ ?_, fun h x₀ R hR hsub ↦ ?_⟩
    · obtain ⟨hmv, hmg, hwd⟩ := h x₀ R hR hsub
      refine ⟨by simpa using hmv.neg, by simpa using hmg.neg, ?_⟩
      simpa only [neg_neg] using hwd.neg.congr_ae_deriv
        (Filter.Eventually.of_forall fun x ↦ by ext w; simp)
    · obtain ⟨hmv, hmg, hwd⟩ := h x₀ R hR hsub
      refine ⟨hmv.neg, hmg.neg, ?_⟩
      exact hwd.neg.congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ by ext w; simp)
  · have hrew : ∀ (x₀ : ℝ^[N]) (ϱ R k : ℝ), 0 ≤ k →
        ((∫ x in ball x₀ ϱ ∩ {y | k < (-v) y}, ‖(-grad_v) x‖ ^ p ≤
          lam / (R - ϱ) ^ p * (∫ x in ball x₀ R ∩ {y | k < (-v) y}, ((-v) x - k) ^ p) +
            lamStar * (chi ^ p + k ^ p * R ^ (-(N : ℝ) * eps)) *
              ((volume.restrict (ball x₀ R)).real {y | k < (-v) y}) ^
                (1 - p / (N : ℝ) + eps)) ↔
        (∫ x in ball x₀ ϱ ∩ {y | v y < -k}, ‖grad_v x‖ ^ p ≤
          lam / (R - ϱ) ^ p * (∫ x in ball x₀ R ∩ {y | v y < -k}, (-k - v x) ^ p) +
            lamStar * (chi ^ p + |-k| ^ p * R ^ (-(N : ℝ) * eps)) *
              ((volume.restrict (ball x₀ R)).real {y | v y < -k}) ^
                (1 - p / (N : ℝ) + eps))) := by
      intro x₀ ϱ R k hk_nn
      have hs1 : {y : ℝ^[N] | k < (-v) y} = {y | v y < -k} := by
        ext y; simp [lt_neg]
      rw [hs1, abs_neg, abs_of_nonneg hk_nn]
      have hg1 : ∫ x in ball x₀ ϱ ∩ {y | v y < -k}, ‖(-grad_v) x‖ ^ p =
          ∫ x in ball x₀ ϱ ∩ {y | v y < -k}, ‖grad_v x‖ ^ p :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp)
      have hv1 : ∫ x in ball x₀ R ∩ {y | v y < -k}, ((-v) x - k) ^ p =
          ∫ x in ball x₀ R ∩ {y | v y < -k}, (-k - v x) ^ p := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        change (-v x - k) ^ p = (-k - v x) ^ p
        congr 1; ring
      rw [hg1, hv1]
    refine ⟨fun h x₀ ϱ R m hm hϱ hϱR hRR0 hsub ↦ ?_,
      fun h x₀ ϱ R k hk hϱ hϱR hRR0 hsub ↦ ?_⟩
    · have hk : k0 ≤ -m := by linarith
      have h1 := (hrew x₀ ϱ R (-m) (hk0.trans hk)).1 (h x₀ ϱ R (-m) hk hϱ hϱR hRR0 hsub)
      simpa only [neg_neg] using h1
    · exact (hrew x₀ ϱ R k (hk0.trans hk)).2 (by
        have hm : -k ≤ -k0 := by linarith
        simpa only [abs_neg, abs_of_nonneg (hk0.trans hk)] using
          h x₀ ϱ R (-k) hm hϱ hϱR hRR0 hsub)

/-- Monotonicity of `InDeGiorgiClassMinus` in domain and threshold radius. -/
theorem InDeGiorgiClassMinus.mono {N : ℕ} {Ω Ω' : Opens ℝ^[N]}
    {p lam lamStar chi eps R0 R0' k0 : ℝ} {v : ℝ^[N] → ℝ} {grad_v : ℝ^[N] → ℝ^[N]}
    (h : InDeGiorgiClassMinus Ω p lam lamStar chi eps R0 k0 v grad_v)
    (hΩ : Ω' ≤ Ω) (hR0' : 0 < R0') (hR0 : R0' ≤ R0) :
    InDeGiorgiClassMinus Ω' p lam lamStar chi eps R0' k0 v grad_v :=
  (inDeGiorgiClassMinus_iff.1 h).mono hΩ hR0' hR0

/-- Almost-everywhere congruence of `InDeGiorgiClassMinus` in `(v, grad_v)`. -/
theorem InDeGiorgiClassMinus.congr_ae {N : ℕ} {Ω : Opens ℝ^[N]}
    {p lam lamStar chi eps R0 k0 : ℝ} {v v' : ℝ^[N] → ℝ} {grad_v grad_v' : ℝ^[N] → ℝ^[N]}
    (h : InDeGiorgiClassMinus Ω p lam lamStar chi eps R0 k0 v grad_v)
    (hv : v =ᵐ[volume.restrict (Ω : Set ℝ^[N])] v')
    (hg : grad_v =ᵐ[volume.restrict (Ω : Set ℝ^[N])] grad_v') :
    InDeGiorgiClassMinus Ω p lam lamStar chi eps R0 k0 v' grad_v' :=
  (inDeGiorgiClassMinus_iff.1 h).congr_ae (hv.mono fun _ hx ↦ congrArg Neg.neg hx)
    (hg.mono fun _ hx ↦ congrArg Neg.neg hx)

/-- Full De Giorgi class $DG(\Omega, p, \lambda, \lambda_*, \chi, \varepsilon, R_0, k_0) =
DG^+ \cap DG^-$. -/
def InDeGiorgiClass {N : ℕ} (Ω : Opens ℝ^[N]) (p lam lamStar chi eps R0 k0 : ℝ)
    (v : ℝ^[N] → ℝ) (grad_v : ℝ^[N] → ℝ^[N]) : Prop :=
  InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 v grad_v ∧
    InDeGiorgiClassMinus Ω p lam lamStar chi eps R0 k0 v grad_v

/-- Definitional unfolding of `EllipticPDE.InDeGiorgiClass`. -/
theorem inDeGiorgiClass_def {N : ℕ} (Ω : Opens ℝ^[N]) (p lam lamStar chi eps R0 k0 : ℝ)
    (v : ℝ^[N] → ℝ) (grad_v : ℝ^[N] → ℝ^[N]) :
    InDeGiorgiClass Ω p lam lamStar chi eps R0 k0 v grad_v =
      (InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 v grad_v ∧
        InDeGiorgiClassMinus Ω p lam lamStar chi eps R0 k0 v grad_v) := by rfl

/-- Characterization of `EllipticPDE.InDeGiorgiClass`. -/
@[simp, grind =] theorem inDeGiorgiClass_iff {N : ℕ} {Ω : Opens ℝ^[N]}
    {p lam lamStar chi eps R0 k0 : ℝ} {v : ℝ^[N] → ℝ} {grad_v : ℝ^[N] → ℝ^[N]} :
    InDeGiorgiClass Ω p lam lamStar chi eps R0 k0 v grad_v ↔
      InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 v grad_v ∧
        InDeGiorgiClassMinus Ω p lam lamStar chi eps R0 k0 v grad_v := by rfl

/-- Projection from `InDeGiorgiClass` to `InDeGiorgiClassPlus`. -/
theorem InDeGiorgiClass.plus {N : ℕ} {Ω : Opens ℝ^[N]} {p lam lamStar chi eps R0 k0 : ℝ}
    {v : ℝ^[N] → ℝ} {grad_v : ℝ^[N] → ℝ^[N]}
    (h : InDeGiorgiClass Ω p lam lamStar chi eps R0 k0 v grad_v) :
    InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 k0 v grad_v :=
  (inDeGiorgiClass_iff.1 h).1

/-- Projection from `InDeGiorgiClass` to `InDeGiorgiClassMinus`. -/
theorem InDeGiorgiClass.minus {N : ℕ} {Ω : Opens ℝ^[N]} {p lam lamStar chi eps R0 k0 : ℝ}
    {v : ℝ^[N] → ℝ} {grad_v : ℝ^[N] → ℝ^[N]}
    (h : InDeGiorgiClass Ω p lam lamStar chi eps R0 k0 v grad_v) :
    InDeGiorgiClassMinus Ω p lam lamStar chi eps R0 k0 v grad_v :=
  (inDeGiorgiClass_iff.1 h).2

/-- Monotonicity of `InDeGiorgiClass` in domain and threshold radius. -/
theorem InDeGiorgiClass.mono {N : ℕ} {Ω Ω' : Opens ℝ^[N]}
    {p lam lamStar chi eps R0 R0' k0 : ℝ} {v : ℝ^[N] → ℝ} {grad_v : ℝ^[N] → ℝ^[N]}
    (h : InDeGiorgiClass Ω p lam lamStar chi eps R0 k0 v grad_v)
    (hΩ : Ω' ≤ Ω) (hR0' : 0 < R0') (hR0 : R0' ≤ R0) :
    InDeGiorgiClass Ω' p lam lamStar chi eps R0' k0 v grad_v :=
  inDeGiorgiClass_iff.2 ⟨h.plus.mono hΩ hR0' hR0, h.minus.mono hΩ hR0' hR0⟩

/-- Almost-everywhere congruence of `InDeGiorgiClass` in `(v, grad_v)`. -/
theorem InDeGiorgiClass.congr_ae {N : ℕ} {Ω : Opens ℝ^[N]}
    {p lam lamStar chi eps R0 k0 : ℝ} {v v' : ℝ^[N] → ℝ} {grad_v grad_v' : ℝ^[N] → ℝ^[N]}
    (h : InDeGiorgiClass Ω p lam lamStar chi eps R0 k0 v grad_v)
    (hv : v =ᵐ[volume.restrict (Ω : Set ℝ^[N])] v')
    (hg : grad_v =ᵐ[volume.restrict (Ω : Set ℝ^[N])] grad_v') :
    InDeGiorgiClass Ω p lam lamStar chi eps R0 k0 v' grad_v' :=
  inDeGiorgiClass_iff.2 ⟨h.plus.congr_ae hv hg, h.minus.congr_ae hv hg⟩

/-- Constant functions belong to `InDeGiorgiClass`. -/
theorem inDeGiorgiClass_const {N : ℕ} (Ω : Opens ℝ^[N]) {p lam lamStar chi eps R0 k0 : ℝ}
    (hp1 : 1 < p) (hpN : p < (N : ℝ)) (hlam : 0 < lam) (hlamS : 0 ≤ lamStar) (hchi : 0 ≤ chi)
    (heps : 0 < eps) (hR0 : 0 < R0) (hk0 : 0 ≤ k0) (c : ℝ) :
    InDeGiorgiClass Ω p lam lamStar chi eps R0 k0 (fun _ ↦ c) (fun _ ↦ 0) :=
  inDeGiorgiClass_iff.2
    ⟨inDeGiorgiClassPlus_const Ω hp1 hpN hlam hlamS hchi heps hR0 hk0 c,
     by simpa only [inDeGiorgiClassMinus_iff, Pi.neg_def, neg_zero] using
       inDeGiorgiClassPlus_const Ω hp1 hpN hlam hlamS hchi heps hR0 hk0 (-c)⟩

/-- Non-tautology witness: `InDeGiorgiClass` fails whenever `lam ≤ 0`. -/
theorem not_inDeGiorgiClass_of_nonpos_lam {N : ℕ} (Ω : Opens ℝ^[N])
    {p lam lamStar chi eps R0 k0 : ℝ} (hlam : lam ≤ 0) (v : ℝ^[N] → ℝ) (grad_v : ℝ^[N] → ℝ^[N]) :
    ¬ InDeGiorgiClass Ω p lam lamStar chi eps R0 k0 v grad_v :=
  fun h ↦ not_inDeGiorgiClassPlus_of_nonpos_lam Ω hlam v grad_v h.plus

/-- Every Sobolev function `u : W1p volume Ω (ENNReal.ofReal p)` satisfying both upper and lower
level-set Caccioppoli inequalities belongs to `InDeGiorgiClass`. -/
theorem inDeGiorgiClass_of_w1p {N : ℕ} {Ω : Opens ℝ^[N]} {p lam lamStar chi eps R0 k0 : ℝ}
    (hp1 : 1 < p) (hpN : p < (N : ℝ)) (hlam : 0 < lam) (hlamS : 0 ≤ lamStar) (hchi : 0 ≤ chi)
    (heps : 0 < eps) (hR0 : 0 < R0) (hk0 : 0 ≤ k0)
    [Fact (1 ≤ ENNReal.ofReal p)] (u : W1p volume Ω (ENNReal.ofReal p))
    (hcacc_up : ∀ (x₀ : ℝ^[N]) (ϱ R k : ℝ),
      k0 ≤ k → 0 < ϱ → ϱ < R → R < R0 → closedBall x₀ R ⊆ (Ω : Set ℝ^[N]) →
        ∫ x in ball x₀ ϱ ∩ {y | k < W1p.value u y}, ‖W1p.gradient u x‖ ^ p ≤
          lam / (R - ϱ) ^ p *
              (∫ x in ball x₀ R ∩ {y | k < W1p.value u y}, (W1p.value u x - k) ^ p) +
            lamStar * (chi ^ p + k ^ p * R ^ (-(N : ℝ) * eps)) *
              ((volume.restrict (ball x₀ R)).real {y | k < W1p.value u y}) ^
                (1 - p / (N : ℝ) + eps))
    (hcacc_low : ∀ (x₀ : ℝ^[N]) (ϱ R m : ℝ),
      m ≤ -k0 → 0 < ϱ → ϱ < R → R < R0 → closedBall x₀ R ⊆ (Ω : Set ℝ^[N]) →
        ∫ x in ball x₀ ϱ ∩ {y | W1p.value u y < m}, ‖W1p.gradient u x‖ ^ p ≤
          lam / (R - ϱ) ^ p *
              (∫ x in ball x₀ R ∩ {y | W1p.value u y < m}, (m - W1p.value u x) ^ p) +
            lamStar * (chi ^ p + |m| ^ p * R ^ (-(N : ℝ) * eps)) *
              ((volume.restrict (ball x₀ R)).real {y | W1p.value u y < m}) ^
                (1 - p / (N : ℝ) + eps)) :
    InDeGiorgiClass Ω p lam lamStar chi eps R0 k0 (W1p.value u) (W1p.gradient u) := by
  refine inDeGiorgiClass_iff.2
    ⟨inDeGiorgiClassPlus_of_w1p hp1 hpN hlam hlamS hchi heps hR0 hk0 u hcacc_up, ?_⟩
  rw [inDeGiorgiClassMinus_iff_sublevel]
  exact ⟨hp1, hpN, hlam, hlamS, hchi, heps, hR0, hk0, local_w1p_of_w1p u, hcacc_low⟩

end DeGiorgiMinusAndFull

/-! ### Shift-invariant De Giorgi class `DG₀` -/

section ShiftInvariantDeGiorgi

/-- Shift-invariant De Giorgi class $DG_0(\Omega, p, \lambda, \lambda_*, \chi, \varepsilon, R_0)$
(Giusti, Chapter 7, §7.3): both upper and lower level-set Caccioppoli inequalities hold for all
real levels `k : ℝ` without the `|k|^p R^{-Nε}` lower-order term, making the class invariant
under constant shifts `v ↦ v - c`, sign reflections `v ↦ -v`, and positive rescalings
`(v, grad_v) ↦ (c • v, c • grad_v)`. -/
def InShiftInvariantDeGiorgiClass {N : ℕ} (Ω : Opens ℝ^[N]) (p lam lamStar chi eps R0 : ℝ)
    (v : ℝ^[N] → ℝ) (grad_v : ℝ^[N] → ℝ^[N]) : Prop :=
  1 < p ∧ p < (N : ℝ) ∧
    0 < lam ∧ 0 ≤ lamStar ∧ 0 ≤ chi ∧ 0 < eps ∧ 0 < R0 ∧
    (∀ (x₀ : ℝ^[N]) (R : ℝ), 0 < R → closedBall x₀ R ⊆ (Ω : Set ℝ^[N]) →
      MemLp v (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) ∧
        MemLp grad_v (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) ∧
        HasWeakFDerivOn volume ⟨ball x₀ R, isOpen_ball⟩ v (fun x ↦ innerSL ℝ (grad_v x))) ∧
    (∀ (x₀ : ℝ^[N]) (ϱ R k : ℝ),
      0 < ϱ → ϱ < R → R < R0 → closedBall x₀ R ⊆ (Ω : Set ℝ^[N]) →
        ∫ x in ball x₀ ϱ ∩ {y | k < v y}, ‖grad_v x‖ ^ p ≤
          lam / (R - ϱ) ^ p * (∫ x in ball x₀ R ∩ {y | k < v y}, (v x - k) ^ p) +
            lamStar * chi ^ p *
              ((volume.restrict (ball x₀ R)).real {y | k < v y}) ^ (1 - p / (N : ℝ) + eps)) ∧
    ∀ (x₀ : ℝ^[N]) (ϱ R k : ℝ),
      0 < ϱ → ϱ < R → R < R0 → closedBall x₀ R ⊆ (Ω : Set ℝ^[N]) →
        ∫ x in ball x₀ ϱ ∩ {y | v y < k}, ‖grad_v x‖ ^ p ≤
          lam / (R - ϱ) ^ p * (∫ x in ball x₀ R ∩ {y | v y < k}, (k - v x) ^ p) +
            lamStar * chi ^ p *
              ((volume.restrict (ball x₀ R)).real {y | v y < k}) ^ (1 - p / (N : ℝ) + eps)

/-- Definitional unfolding of `EllipticPDE.InShiftInvariantDeGiorgiClass`. -/
theorem inShiftInvariantDeGiorgiClass_def {N : ℕ} (Ω : Opens ℝ^[N])
    (p lam lamStar chi eps R0 : ℝ) (v : ℝ^[N] → ℝ) (grad_v : ℝ^[N] → ℝ^[N]) :
    InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 v grad_v =
      (1 < p ∧ p < (N : ℝ) ∧
        0 < lam ∧ 0 ≤ lamStar ∧ 0 ≤ chi ∧ 0 < eps ∧ 0 < R0 ∧
        (∀ (x₀ : ℝ^[N]) (R : ℝ), 0 < R → closedBall x₀ R ⊆ (Ω : Set ℝ^[N]) →
          MemLp v (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) ∧
            MemLp grad_v (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) ∧
            HasWeakFDerivOn volume ⟨ball x₀ R, isOpen_ball⟩ v
              (fun x ↦ innerSL ℝ (grad_v x))) ∧
        (∀ (x₀ : ℝ^[N]) (ϱ R k : ℝ),
          0 < ϱ → ϱ < R → R < R0 → closedBall x₀ R ⊆ (Ω : Set ℝ^[N]) →
            ∫ x in ball x₀ ϱ ∩ {y | k < v y}, ‖grad_v x‖ ^ p ≤
              lam / (R - ϱ) ^ p * (∫ x in ball x₀ R ∩ {y | k < v y}, (v x - k) ^ p) +
                lamStar * chi ^ p *
                  ((volume.restrict (ball x₀ R)).real {y | k < v y}) ^
                    (1 - p / (N : ℝ) + eps)) ∧
        ∀ (x₀ : ℝ^[N]) (ϱ R k : ℝ),
          0 < ϱ → ϱ < R → R < R0 → closedBall x₀ R ⊆ (Ω : Set ℝ^[N]) →
            ∫ x in ball x₀ ϱ ∩ {y | v y < k}, ‖grad_v x‖ ^ p ≤
              lam / (R - ϱ) ^ p * (∫ x in ball x₀ R ∩ {y | v y < k}, (k - v x) ^ p) +
                lamStar * chi ^ p *
                  ((volume.restrict (ball x₀ R)).real {y | v y < k}) ^
                    (1 - p / (N : ℝ) + eps)) := by rfl

/-- Characterization of `EllipticPDE.InShiftInvariantDeGiorgiClass`. -/
@[simp, grind =] theorem inShiftInvariantDeGiorgiClass_iff {N : ℕ} {Ω : Opens ℝ^[N]}
    {p lam lamStar chi eps R0 : ℝ} {v : ℝ^[N] → ℝ} {grad_v : ℝ^[N] → ℝ^[N]} :
    InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 v grad_v ↔
      1 < p ∧ p < (N : ℝ) ∧
        0 < lam ∧ 0 ≤ lamStar ∧ 0 ≤ chi ∧ 0 < eps ∧ 0 < R0 ∧
        (∀ (x₀ : ℝ^[N]) (R : ℝ), 0 < R → closedBall x₀ R ⊆ (Ω : Set ℝ^[N]) →
          MemLp v (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) ∧
            MemLp grad_v (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) ∧
            HasWeakFDerivOn volume ⟨ball x₀ R, isOpen_ball⟩ v
              (fun x ↦ innerSL ℝ (grad_v x))) ∧
        (∀ (x₀ : ℝ^[N]) (ϱ R k : ℝ),
          0 < ϱ → ϱ < R → R < R0 → closedBall x₀ R ⊆ (Ω : Set ℝ^[N]) →
            ∫ x in ball x₀ ϱ ∩ {y | k < v y}, ‖grad_v x‖ ^ p ≤
              lam / (R - ϱ) ^ p * (∫ x in ball x₀ R ∩ {y | k < v y}, (v x - k) ^ p) +
                lamStar * chi ^ p *
                  ((volume.restrict (ball x₀ R)).real {y | k < v y}) ^
                    (1 - p / (N : ℝ) + eps)) ∧
        ∀ (x₀ : ℝ^[N]) (ϱ R k : ℝ),
          0 < ϱ → ϱ < R → R < R0 → closedBall x₀ R ⊆ (Ω : Set ℝ^[N]) →
            ∫ x in ball x₀ ϱ ∩ {y | v y < k}, ‖grad_v x‖ ^ p ≤
              lam / (R - ϱ) ^ p * (∫ x in ball x₀ R ∩ {y | v y < k}, (k - v x) ^ p) +
                lamStar * chi ^ p *
                  ((volume.restrict (ball x₀ R)).real {y | v y < k}) ^
                    (1 - p / (N : ℝ) + eps) := by rfl

section ShiftProjections

variable {N : ℕ} {Ω : Opens ℝ^[N]} {p lam lamStar chi eps R0 : ℝ}
  {v : ℝ^[N] → ℝ} {grad_v : ℝ^[N] → ℝ^[N]}

/-- Lower exponent bound `1 < p` from `InShiftInvariantDeGiorgiClass`. -/
theorem InShiftInvariantDeGiorgiClass.one_lt_p
    (h : InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 v grad_v) : 1 < p :=
  (inShiftInvariantDeGiorgiClass_iff.1 h).1

/-- Subcritical dimension bound `p < N` from `InShiftInvariantDeGiorgiClass`. -/
theorem InShiftInvariantDeGiorgiClass.p_lt_dim
    (h : InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 v grad_v) : p < (N : ℝ) :=
  (inShiftInvariantDeGiorgiClass_iff.1 h).2.1

/-- Positivity of `lam` from `InShiftInvariantDeGiorgiClass`. -/
theorem InShiftInvariantDeGiorgiClass.lam_pos
    (h : InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 v grad_v) : 0 < lam :=
  (inShiftInvariantDeGiorgiClass_iff.1 h).2.2.1

/-- Nonnegativity of `lamStar` from `InShiftInvariantDeGiorgiClass`. -/
theorem InShiftInvariantDeGiorgiClass.lamStar_nonneg
    (h : InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 v grad_v) : 0 ≤ lamStar :=
  (inShiftInvariantDeGiorgiClass_iff.1 h).2.2.2.1

/-- Nonnegativity of `chi` from `InShiftInvariantDeGiorgiClass`. -/
theorem InShiftInvariantDeGiorgiClass.chi_nonneg
    (h : InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 v grad_v) : 0 ≤ chi :=
  (inShiftInvariantDeGiorgiClass_iff.1 h).2.2.2.2.1

/-- Positivity of `eps` from `InShiftInvariantDeGiorgiClass`. -/
theorem InShiftInvariantDeGiorgiClass.eps_pos
    (h : InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 v grad_v) : 0 < eps :=
  (inShiftInvariantDeGiorgiClass_iff.1 h).2.2.2.2.2.1

/-- Positivity of `R0` from `InShiftInvariantDeGiorgiClass`. -/
theorem InShiftInvariantDeGiorgiClass.r0_pos
    (h : InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 v grad_v) : 0 < R0 :=
  (inShiftInvariantDeGiorgiClass_iff.1 h).2.2.2.2.2.2.1

/-- Local $L^p$ integrability of `v` on balls `closedBall x₀ R ⊆ Ω`. -/
theorem InShiftInvariantDeGiorgiClass.memLp_ball
    (h : InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 v grad_v)
    {x₀ : ℝ^[N]} {R : ℝ} (hR : 0 < R) (hsub : closedBall x₀ R ⊆ (Ω : Set ℝ^[N])) :
    MemLp v (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) :=
  ((inShiftInvariantDeGiorgiClass_iff.1 h).2.2.2.2.2.2.2.1 x₀ R hR hsub).1

/-- Local $L^p$ integrability of `grad_v` on balls `closedBall x₀ R ⊆ Ω`. -/
theorem InShiftInvariantDeGiorgiClass.memLp_grad_ball
    (h : InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 v grad_v)
    {x₀ : ℝ^[N]} {R : ℝ} (hR : 0 < R) (hsub : closedBall x₀ R ⊆ (Ω : Set ℝ^[N])) :
    MemLp grad_v (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) :=
  ((inShiftInvariantDeGiorgiClass_iff.1 h).2.2.2.2.2.2.2.1 x₀ R hR hsub).2.1

/-- Weak differentiability of `v` on `ball x₀ R` with weak gradient `grad_v`. -/
theorem InShiftInvariantDeGiorgiClass.hasWeakFDerivOn_ball
    (h : InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 v grad_v)
    {x₀ : ℝ^[N]} {R : ℝ} (hR : 0 < R) (hsub : closedBall x₀ R ⊆ (Ω : Set ℝ^[N])) :
    HasWeakFDerivOn volume ⟨ball x₀ R, isOpen_ball⟩ v (fun x ↦ innerSL ℝ (grad_v x)) :=
  ((inShiftInvariantDeGiorgiClass_iff.1 h).2.2.2.2.2.2.2.1 x₀ R hR hsub).2.2

/-- Upper level-set Caccioppoli inequality from `InShiftInvariantDeGiorgiClass`. -/
theorem InShiftInvariantDeGiorgiClass.caccioppoli_plus
    (h : InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 v grad_v)
    {x₀ : ℝ^[N]} {ϱ R k : ℝ} (hϱ : 0 < ϱ) (hϱR : ϱ < R) (hRR0 : R < R0)
    (hsub : closedBall x₀ R ⊆ (Ω : Set ℝ^[N])) :
    ∫ x in ball x₀ ϱ ∩ {y | k < v y}, ‖grad_v x‖ ^ p ≤
      lam / (R - ϱ) ^ p * (∫ x in ball x₀ R ∩ {y | k < v y}, (v x - k) ^ p) +
        lamStar * chi ^ p *
          ((volume.restrict (ball x₀ R)).real {y | k < v y}) ^ (1 - p / (N : ℝ) + eps) :=
  (inShiftInvariantDeGiorgiClass_iff.1 h).2.2.2.2.2.2.2.2.1 x₀ ϱ R k hϱ hϱR hRR0 hsub

/-- Lower level-set Caccioppoli inequality from `InShiftInvariantDeGiorgiClass`. -/
theorem InShiftInvariantDeGiorgiClass.caccioppoli_minus
    (h : InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 v grad_v)
    {x₀ : ℝ^[N]} {ϱ R k : ℝ} (hϱ : 0 < ϱ) (hϱR : ϱ < R) (hRR0 : R < R0)
    (hsub : closedBall x₀ R ⊆ (Ω : Set ℝ^[N])) :
    ∫ x in ball x₀ ϱ ∩ {y | v y < k}, ‖grad_v x‖ ^ p ≤
      lam / (R - ϱ) ^ p * (∫ x in ball x₀ R ∩ {y | v y < k}, (k - v x) ^ p) +
        lamStar * chi ^ p *
          ((volume.restrict (ball x₀ R)).real {y | v y < k}) ^ (1 - p / (N : ℝ) + eps) :=
  (inShiftInvariantDeGiorgiClass_iff.1 h).2.2.2.2.2.2.2.2.2 x₀ ϱ R k hϱ hϱR hRR0 hsub

end ShiftProjections

/-- Every function in `InShiftInvariantDeGiorgiClass` belongs to `InDeGiorgiClass` with `k0 = 0`. -/
theorem InShiftInvariantDeGiorgiClass.toInDeGiorgiClass {N : ℕ} {Ω : Opens ℝ^[N]}
    {p lam lamStar chi eps R0 : ℝ} {v : ℝ^[N] → ℝ} {grad_v : ℝ^[N] → ℝ^[N]}
    (h : InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 v grad_v) :
    InDeGiorgiClass Ω p lam lamStar chi eps R0 0 v grad_v := by
  rw [inShiftInvariantDeGiorgiClass_iff] at h
  rcases h with ⟨hp1, hpN, hlam, hlamS, hchi, heps, hR0, hloc, hup, hlow⟩
  rw [inDeGiorgiClass_iff]
  refine ⟨inDeGiorgiClassPlus_iff.2 ⟨hp1, hpN, hlam, hlamS, hchi, heps, hR0, le_rfl, hloc,
    fun x₀ ϱ R k hk hϱ hϱR hRR0 hsub ↦ ?_⟩, ?_⟩
  · have hextra : 0 ≤ lamStar * (k ^ p * R ^ (-(N : ℝ) * eps)) *
        ((volume.restrict (ball x₀ R)).real {y | k < v y}) ^ (1 - p / (N : ℝ) + eps) :=
      mul_nonneg (mul_nonneg hlamS (mul_nonneg (Real.rpow_nonneg hk _)
        (Real.rpow_nonneg (hϱ.trans hϱR).le _))) (Real.rpow_nonneg measureReal_nonneg _)
    have h1 := hup x₀ ϱ R k hϱ hϱR hRR0 hsub
    calc ∫ x in ball x₀ ϱ ∩ {y | k < v y}, ‖grad_v x‖ ^ p
        ≤ lam / (R - ϱ) ^ p * (∫ x in ball x₀ R ∩ {y | k < v y}, (v x - k) ^ p) +
            lamStar * chi ^ p *
              ((volume.restrict (ball x₀ R)).real {y | k < v y}) ^ (1 - p / (N : ℝ) + eps) := h1
      _ ≤ (lam / (R - ϱ) ^ p * (∫ x in ball x₀ R ∩ {y | k < v y}, (v x - k) ^ p) +
            lamStar * chi ^ p *
              ((volume.restrict (ball x₀ R)).real {y | k < v y}) ^ (1 - p / (N : ℝ) + eps)) +
            lamStar * (k ^ p * R ^ (-(N : ℝ) * eps)) *
              ((volume.restrict (ball x₀ R)).real {y | k < v y}) ^ (1 - p / (N : ℝ) + eps) :=
          le_add_of_nonneg_right hextra
      _ = lam / (R - ϱ) ^ p * (∫ x in ball x₀ R ∩ {y | k < v y}, (v x - k) ^ p) +
            lamStar * (chi ^ p + k ^ p * R ^ (-(N : ℝ) * eps)) *
              ((volume.restrict (ball x₀ R)).real {y | k < v y}) ^
                (1 - p / (N : ℝ) + eps) := by ring
  · rw [inDeGiorgiClassMinus_iff_sublevel]
    refine ⟨hp1, hpN, hlam, hlamS, hchi, heps, hR0, le_rfl, hloc,
      fun x₀ ϱ R m _ hϱ hϱR hRR0 hsub ↦ ?_⟩
    have hextra : 0 ≤ lamStar * (|m| ^ p * R ^ (-(N : ℝ) * eps)) *
        ((volume.restrict (ball x₀ R)).real {y | v y < m}) ^ (1 - p / (N : ℝ) + eps) :=
      mul_nonneg (mul_nonneg hlamS (mul_nonneg (Real.rpow_nonneg (abs_nonneg m) _)
        (Real.rpow_nonneg (hϱ.trans hϱR).le _))) (Real.rpow_nonneg measureReal_nonneg _)
    have h1 := hlow x₀ ϱ R m hϱ hϱR hRR0 hsub
    calc ∫ x in ball x₀ ϱ ∩ {y | v y < m}, ‖grad_v x‖ ^ p
        ≤ lam / (R - ϱ) ^ p * (∫ x in ball x₀ R ∩ {y | v y < m}, (m - v x) ^ p) +
            lamStar * chi ^ p *
              ((volume.restrict (ball x₀ R)).real {y | v y < m}) ^ (1 - p / (N : ℝ) + eps) := h1
      _ ≤ (lam / (R - ϱ) ^ p * (∫ x in ball x₀ R ∩ {y | v y < m}, (m - v x) ^ p) +
            lamStar * chi ^ p *
              ((volume.restrict (ball x₀ R)).real {y | v y < m}) ^ (1 - p / (N : ℝ) + eps)) +
            lamStar * (|m| ^ p * R ^ (-(N : ℝ) * eps)) *
              ((volume.restrict (ball x₀ R)).real {y | v y < m}) ^ (1 - p / (N : ℝ) + eps) :=
          le_add_of_nonneg_right hextra
      _ = lam / (R - ϱ) ^ p * (∫ x in ball x₀ R ∩ {y | v y < m}, (m - v x) ^ p) +
            lamStar * (chi ^ p + |m| ^ p * R ^ (-(N : ℝ) * eps)) *
              ((volume.restrict (ball x₀ R)).real {y | v y < m}) ^
                (1 - p / (N : ℝ) + eps) := by ring

/-- Projection from `InShiftInvariantDeGiorgiClass` to `InDeGiorgiClassPlus` with `k0 = 0`. -/
theorem InShiftInvariantDeGiorgiClass.toInDeGiorgiClassPlus {N : ℕ} {Ω : Opens ℝ^[N]}
    {p lam lamStar chi eps R0 : ℝ} {v : ℝ^[N] → ℝ} {grad_v : ℝ^[N] → ℝ^[N]}
    (h : InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 v grad_v) :
    InDeGiorgiClassPlus Ω p lam lamStar chi eps R0 0 v grad_v :=
  h.toInDeGiorgiClass.plus

/-- Projection from `InShiftInvariantDeGiorgiClass` to `InDeGiorgiClassMinus` with `k0 = 0`. -/
theorem InShiftInvariantDeGiorgiClass.toInDeGiorgiClassMinus {N : ℕ} {Ω : Opens ℝ^[N]}
    {p lam lamStar chi eps R0 : ℝ} {v : ℝ^[N] → ℝ} {grad_v : ℝ^[N] → ℝ^[N]}
    (h : InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 v grad_v) :
    InDeGiorgiClassMinus Ω p lam lamStar chi eps R0 0 v grad_v :=
  h.toInDeGiorgiClass.minus

/-- Constant-shift invariance of `InShiftInvariantDeGiorgiClass`. -/
theorem InShiftInvariantDeGiorgiClass.sub_const {N : ℕ} {Ω : Opens ℝ^[N]}
    {p lam lamStar chi eps R0 : ℝ} {v : ℝ^[N] → ℝ} {grad_v : ℝ^[N] → ℝ^[N]}
    (h : InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 v grad_v) (c : ℝ) :
    InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 (fun x ↦ v x - c) grad_v := by
  rw [inShiftInvariantDeGiorgiClass_iff] at h ⊢
  rcases h with ⟨hp1, hpN, hlam, hlamS, hchi, heps, hR0, hloc, hup, hlow⟩
  refine ⟨hp1, hpN, hlam, hlamS, hchi, heps, hR0, fun x₀ R hR hsub ↦ ?_,
    fun x₀ ϱ R k hϱ hϱR hRR0 hsub ↦ ?_, fun x₀ ϱ R k hϱ hϱR hRR0 hsub ↦ ?_⟩
  · obtain ⟨hmv, hmg, hwd⟩ := hloc x₀ R hR hsub
    have : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    refine ⟨hmv.sub (memLp_const c), hmg, ?_⟩
    have hwd' : HasWeakFDerivOn volume ⟨ball x₀ R, isOpen_ball⟩ (fun x ↦ v x - c)
        (fun x ↦ innerSL ℝ (grad_v x) - (0 : ℝ^[N] → ℝ^[N] →L[ℝ] ℝ) x) :=
      hwd.sub (hasWeakFDerivOn_const_ball x₀ R c)
    simpa only [Pi.zero_apply, sub_zero] using hwd'
  · have hs : {y : ℝ^[N] | k < v y - c} = {y | k + c < v y} := by
      ext y; simp [lt_sub_iff_add_lt]
    rw [hs]
    have hv : ∫ x in ball x₀ R ∩ {y | k + c < v y}, (v x - c - k) ^ p =
        ∫ x in ball x₀ R ∩ {y | k + c < v y}, (v x - (k + c)) ^ p :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ congrArg (· ^ p) (by ring))
    rw [hv]
    exact hup x₀ ϱ R (k + c) hϱ hϱR hRR0 hsub
  · have hs : {y : ℝ^[N] | v y - c < k} = {y | v y < k + c} := by
      ext y; simp [sub_lt_iff_lt_add]
    rw [hs]
    have hv : ∫ x in ball x₀ R ∩ {y | v y < k + c}, (k - (v x - c)) ^ p =
        ∫ x in ball x₀ R ∩ {y | v y < k + c}, (k + c - v x) ^ p :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ congrArg (· ^ p) (by ring))
    rw [hv]
    exact hlow x₀ ϱ R (k + c) hϱ hϱR hRR0 hsub

/-- Sign-reflection invariance of `InShiftInvariantDeGiorgiClass`. -/
theorem InShiftInvariantDeGiorgiClass.neg {N : ℕ} {Ω : Opens ℝ^[N]}
    {p lam lamStar chi eps R0 : ℝ} {v : ℝ^[N] → ℝ} {grad_v : ℝ^[N] → ℝ^[N]}
    (h : InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 v grad_v) :
    InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 (-v) (-grad_v) := by
  rw [inShiftInvariantDeGiorgiClass_iff] at h ⊢
  rcases h with ⟨hp1, hpN, hlam, hlamS, hchi, heps, hR0, hloc, hup, hlow⟩
  refine ⟨hp1, hpN, hlam, hlamS, hchi, heps, hR0, fun x₀ R hR hsub ↦ ?_,
    fun x₀ ϱ R k hϱ hϱR hRR0 hsub ↦ ?_, fun x₀ ϱ R k hϱ hϱR hRR0 hsub ↦ ?_⟩
  · obtain ⟨hmv, hmg, hwd⟩ := hloc x₀ R hR hsub
    refine ⟨hmv.neg, hmg.neg, ?_⟩
    exact hwd.neg.congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ by ext w; simp)
  · have hs : {y : ℝ^[N] | k < (-v) y} = {y | v y < -k} := by
      ext y; simp [lt_neg]
    rw [hs]
    have hg : ∫ x in ball x₀ ϱ ∩ {y | v y < -k}, ‖(-grad_v) x‖ ^ p =
        ∫ x in ball x₀ ϱ ∩ {y | v y < -k}, ‖grad_v x‖ ^ p :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp)
    have hv : ∫ x in ball x₀ R ∩ {y | v y < -k}, ((-v) x - k) ^ p =
        ∫ x in ball x₀ R ∩ {y | v y < -k}, (-k - v x) ^ p := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      change (-v x - k) ^ p = (-k - v x) ^ p
      congr 1; ring
    rw [hg, hv]
    exact hlow x₀ ϱ R (-k) hϱ hϱR hRR0 hsub
  · have hs : {y : ℝ^[N] | (-v) y < k} = {y | -k < v y} := by
      ext y; simp [neg_lt]
    rw [hs]
    have hg : ∫ x in ball x₀ ϱ ∩ {y | -k < v y}, ‖(-grad_v) x‖ ^ p =
        ∫ x in ball x₀ ϱ ∩ {y | -k < v y}, ‖grad_v x‖ ^ p :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp)
    have hv : ∫ x in ball x₀ R ∩ {y | -k < v y}, (k - (-v) x) ^ p =
        ∫ x in ball x₀ R ∩ {y | -k < v y}, (v x - -k) ^ p := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      change (k - -v x) ^ p = (v x - -k) ^ p
      congr 1; ring
    rw [hg, hv]
    exact hup x₀ ϱ R (-k) hϱ hϱR hRR0 hsub

private lemma nullMeasurableSet_ball_inter_lt {N : ℕ} {x₀ : ℝ^[N]} {R k : ℝ} {v : ℝ^[N] → ℝ}
    {p : ℝ} (hmv : MemLp v (ENNReal.ofReal p) (volume.restrict (ball x₀ R))) :
    NullMeasurableSet (ball x₀ R ∩ {y | k < v y}) volume := by
  let w := hmv.aestronglyMeasurable.mk v
  have hw_meas : Measurable w := hmv.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : (ball x₀ R ∩ {y | k < v y} : Set ℝ^[N]) =ᵐ[volume]
      (ball x₀ R ∩ {y | k < w y} : Set ℝ^[N]) := by
    have hv := (ae_restrict_iff' measurableSet_ball).1 hmv.aestronglyMeasurable.ae_eq_mk
    filter_upwards [hv] with y hy
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨hb, hlt⟩ ↦ ⟨hb, by have hy' : v y = w y := hy hb; rwa [← hy']⟩,
      fun ⟨hb, hlt⟩ ↦ ⟨hb, by have hy' : v y = w y := hy hb; rwa [hy']⟩⟩
  exact (measurableSet_ball.inter
    (measurableSet_lt measurable_const hw_meas)).nullMeasurableSet.congr hae.symm

private lemma nullMeasurableSet_ball_inter_gt {N : ℕ} {x₀ : ℝ^[N]} {R k : ℝ} {v : ℝ^[N] → ℝ}
    {p : ℝ} (hmv : MemLp v (ENNReal.ofReal p) (volume.restrict (ball x₀ R))) :
    NullMeasurableSet (ball x₀ R ∩ {y | v y < k}) volume := by
  let w := hmv.aestronglyMeasurable.mk v
  have hw_meas : Measurable w := hmv.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : (ball x₀ R ∩ {y | v y < k} : Set ℝ^[N]) =ᵐ[volume]
      (ball x₀ R ∩ {y | w y < k} : Set ℝ^[N]) := by
    have hv := (ae_restrict_iff' measurableSet_ball).1 hmv.aestronglyMeasurable.ae_eq_mk
    filter_upwards [hv] with y hy
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨hb, hlt⟩ ↦ ⟨hb, by have hy' : v y = w y := hy hb; rwa [← hy']⟩,
      fun ⟨hb, hlt⟩ ↦ ⟨hb, by have hy' : v y = w y := hy hb; rwa [hy']⟩⟩
  exact (measurableSet_ball.inter
    (measurableSet_lt hw_meas measurable_const)).nullMeasurableSet.congr hae.symm

/-- Positive scalar rescaling invariance of `InShiftInvariantDeGiorgiClass`: for `0 < c`, scaling
`(v, grad_v)` by `c` preserves `DG₀` with lower-order parameter `c * chi`. -/
theorem InShiftInvariantDeGiorgiClass.smul_pos {N : ℕ} {Ω : Opens ℝ^[N]}
    {p lam lamStar chi eps R0 : ℝ} {v : ℝ^[N] → ℝ} {grad_v : ℝ^[N] → ℝ^[N]}
    (h : InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 v grad_v)
    {c : ℝ} (hc : 0 < c) :
    InShiftInvariantDeGiorgiClass Ω p lam lamStar (c * chi) eps R0 (c • v) (c • grad_v) := by
  rw [inShiftInvariantDeGiorgiClass_iff] at h ⊢
  rcases h with ⟨hp1, hpN, hlam, hlamS, hchi, heps, hR0, hloc, hup, hlow⟩
  have hcp_nn : 0 ≤ c ^ p := Real.rpow_nonneg hc.le p
  refine ⟨hp1, hpN, hlam, hlamS, mul_nonneg hc.le hchi, heps, hR0, fun x₀ R hR hsub ↦ ?_,
    fun x₀ ϱ R k hϱ hϱR hRR0 hsub ↦ ?_, fun x₀ ϱ R k hϱ hϱR hRR0 hsub ↦ ?_⟩
  · obtain ⟨hmv, hmg, hwd⟩ := hloc x₀ R hR hsub
    refine ⟨hmv.const_smul c, hmg.const_smul c, ?_⟩
    exact (hwd.const_smul c).congr_ae_deriv
      (Filter.Eventually.of_forall fun x ↦ by
        ext w; simp [innerSL_apply_apply])
  · have hmv := (hloc x₀ R (hϱ.trans hϱR) hsub).1
    have hs : {y : ℝ^[N] | k < (c • v) y} = {y | k / c < v y} := by
      ext y; simp only [mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, div_lt_iff₀ hc, mul_comm c]
    rw [hs]
    have hg : ∫ x in ball x₀ ϱ ∩ {y | k / c < v y}, ‖(c • grad_v) x‖ ^ p =
        c ^ p * ∫ x in ball x₀ ϱ ∩ {y | k / c < v y}, ‖grad_v x‖ ^ p := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc.le]
      exact Real.mul_rpow hc.le (norm_nonneg _)
    have hv : ∫ x in ball x₀ R ∩ {y | k / c < v y}, ((c • v) x - k) ^ p =
        c ^ p * ∫ x in ball x₀ R ∩ {y | k / c < v y}, (v x - k / c) ^ p := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun₀ (nullMeasurableSet_ball_inter_lt hmv) fun x hx ↦ ?_
      have hsub_nn : 0 ≤ v x - k / c := sub_nonneg.2 hx.2.le
      have heq : (c • v) x - k = c * (v x - k / c) := by
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp [hc.ne']
      rw [heq, Real.mul_rpow hc.le hsub_nn]
    rw [hg, hv, Real.mul_rpow hc.le hchi]
    have hcalc : lam / (R - ϱ) ^ p * (c ^ p * ∫ x in ball x₀ R ∩ {y | k / c < v y},
          (v x - k / c) ^ p) +
        lamStar * (c ^ p * chi ^ p) *
          ((volume.restrict (ball x₀ R)).real {y | k / c < v y}) ^ (1 - p / (N : ℝ) + eps) =
        c ^ p * (lam / (R - ϱ) ^ p * (∫ x in ball x₀ R ∩ {y | k / c < v y}, (v x - k / c) ^ p) +
          lamStar * chi ^ p *
            ((volume.restrict (ball x₀ R)).real {y | k / c < v y}) ^
              (1 - p / (N : ℝ) + eps)) := by ring
    rw [hcalc]
    exact mul_le_mul_of_nonneg_left (hup x₀ ϱ R (k / c) hϱ hϱR hRR0 hsub) hcp_nn
  · have hmv := (hloc x₀ R (hϱ.trans hϱR) hsub).1
    have hs : {y : ℝ^[N] | (c • v) y < k} = {y | v y < k / c} := by
      ext y; simp only [mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, lt_div_iff₀ hc, mul_comm c]
    rw [hs]
    have hg : ∫ x in ball x₀ ϱ ∩ {y | v y < k / c}, ‖(c • grad_v) x‖ ^ p =
        c ^ p * ∫ x in ball x₀ ϱ ∩ {y | v y < k / c}, ‖grad_v x‖ ^ p := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc.le]
      exact Real.mul_rpow hc.le (norm_nonneg _)
    have hv : ∫ x in ball x₀ R ∩ {y | v y < k / c}, (k - (c • v) x) ^ p =
        c ^ p * ∫ x in ball x₀ R ∩ {y | v y < k / c}, (k / c - v x) ^ p := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun₀ (nullMeasurableSet_ball_inter_gt hmv) fun x hx ↦ ?_
      have hsub_nn : 0 ≤ k / c - v x := sub_nonneg.2 hx.2.le
      have heq : k - (c • v) x = c * (k / c - v x) := by
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp [hc.ne']
      rw [heq, Real.mul_rpow hc.le hsub_nn]
    rw [hg, hv, Real.mul_rpow hc.le hchi]
    have hcalc : lam / (R - ϱ) ^ p * (c ^ p * ∫ x in ball x₀ R ∩ {y | v y < k / c},
          (k / c - v x) ^ p) +
        lamStar * (c ^ p * chi ^ p) *
          ((volume.restrict (ball x₀ R)).real {y | v y < k / c}) ^ (1 - p / (N : ℝ) + eps) =
        c ^ p * (lam / (R - ϱ) ^ p * (∫ x in ball x₀ R ∩ {y | v y < k / c}, (k / c - v x) ^ p) +
          lamStar * chi ^ p *
            ((volume.restrict (ball x₀ R)).real {y | v y < k / c}) ^
              (1 - p / (N : ℝ) + eps)) := by ring
    rw [hcalc]
    exact mul_le_mul_of_nonneg_left (hlow x₀ ϱ R (k / c) hϱ hϱR hRR0 hsub) hcp_nn

/-- Monotonicity of `InShiftInvariantDeGiorgiClass` in domain and threshold radius. -/
theorem InShiftInvariantDeGiorgiClass.mono {N : ℕ} {Ω Ω' : Opens ℝ^[N]}
    {p lam lamStar chi eps R0 R0' : ℝ} {v : ℝ^[N] → ℝ} {grad_v : ℝ^[N] → ℝ^[N]}
    (h : InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 v grad_v)
    (hΩ : Ω' ≤ Ω) (hR0' : 0 < R0') (hR0 : R0' ≤ R0) :
    InShiftInvariantDeGiorgiClass Ω' p lam lamStar chi eps R0' v grad_v := by
  rw [inShiftInvariantDeGiorgiClass_iff] at h ⊢
  rcases h with ⟨hp1, hpN, hlam, hlamS, hchi, heps, _, hloc, hup, hlow⟩
  exact ⟨hp1, hpN, hlam, hlamS, hchi, heps, hR0',
    fun x₀ R hR hsub ↦ hloc x₀ R hR (hsub.trans hΩ),
    fun x₀ ϱ R k hϱ hϱR hRR0 hsub ↦
      hup x₀ ϱ R k hϱ hϱR (hRR0.trans_le hR0) (hsub.trans hΩ),
    fun x₀ ϱ R k hϱ hϱR hRR0 hsub ↦
      hlow x₀ ϱ R k hϱ hϱR (hRR0.trans_le hR0) (hsub.trans hΩ)⟩

private lemma setIntegral_caccioppoli_congr_ae {N : ℕ} {x₀ : ℝ^[N]} {ϱ R p : ℝ}
    {v v' : ℝ^[N] → ℝ} {grad_v grad_v' : ℝ^[N] → ℝ^[N]}
    (hvϱ : v =ᵐ[volume.restrict (ball x₀ ϱ)] v')
    (hvR : v =ᵐ[volume.restrict (ball x₀ R)] v')
    (hgϱ : grad_v =ᵐ[volume.restrict (ball x₀ ϱ)] grad_v') (k : ℝ) :
    ∫ x in ball x₀ ϱ ∩ {y | k < v' y}, ‖grad_v' x‖ ^ p =
      ∫ x in ball x₀ ϱ ∩ {y | k < v y}, ‖grad_v x‖ ^ p ∧
    ∫ x in ball x₀ R ∩ {y | k < v' y}, (v' x - k) ^ p =
      ∫ x in ball x₀ R ∩ {y | k < v y}, (v x - k) ^ p ∧
    (volume.restrict (ball x₀ R)).real {y | k < v' y} =
      (volume.restrict (ball x₀ R)).real {y | k < v y} := by
  have hsetϱ : (ball x₀ ϱ ∩ {y | k < v y} : Set ℝ^[N]) =ᵐ[volume]
      (ball x₀ ϱ ∩ {y | k < v' y} : Set ℝ^[N]) := by
    have hae := (ae_restrict_iff' measurableSet_ball).1 hvϱ
    filter_upwards [hae] with y hy
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨hb, hk'⟩ ↦ ⟨hb, hy hb ▸ hk'⟩, fun ⟨hb, hk'⟩ ↦ ⟨hb, (hy hb).symm ▸ hk'⟩⟩
  have hsetR : (ball x₀ R ∩ {y | k < v y} : Set ℝ^[N]) =ᵐ[volume]
      (ball x₀ R ∩ {y | k < v' y} : Set ℝ^[N]) := by
    have hae := (ae_restrict_iff' measurableSet_ball).1 hvR
    filter_upwards [hae] with y hy
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨hb, hk'⟩ ↦ ⟨hb, hy hb ▸ hk'⟩, fun ⟨hb, hk'⟩ ↦ ⟨hb, (hy hb).symm ▸ hk'⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [setIntegral_congr_set hsetϱ.symm]
    refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset inter_subset_left ?_)
    filter_upwards [hgϱ] with x hx
    rw [hx]
  · rw [setIntegral_congr_set hsetR.symm]
    refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset inter_subset_left ?_)
    filter_upwards [hvR] with x hx
    rw [hx]
  · refine measureReal_congr ?_
    filter_upwards [hvR] with y hy
    simp [hy]

/-- Almost-everywhere congruence of `InShiftInvariantDeGiorgiClass` in `(v, grad_v)`. -/
theorem InShiftInvariantDeGiorgiClass.congr_ae {N : ℕ} {Ω : Opens ℝ^[N]}
    {p lam lamStar chi eps R0 : ℝ} {v v' : ℝ^[N] → ℝ} {grad_v grad_v' : ℝ^[N] → ℝ^[N]}
    (h : InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 v grad_v)
    (hv : v =ᵐ[volume.restrict (Ω : Set ℝ^[N])] v')
    (hg : grad_v =ᵐ[volume.restrict (Ω : Set ℝ^[N])] grad_v') :
    InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 v' grad_v' := by
  rw [inShiftInvariantDeGiorgiClass_iff] at h ⊢
  rcases h with ⟨hp1, hpN, hlam, hlamS, hchi, heps, hR0, hloc, hup, hlow⟩
  refine ⟨hp1, hpN, hlam, hlamS, hchi, heps, hR0, fun x₀ R hR hsub ↦ ?_,
    fun x₀ ϱ R k hϱ hϱR hRR0 hsub ↦ ?_, fun x₀ ϱ R k hϱ hϱR hRR0 hsub ↦ ?_⟩
  · have hBΩ : ball x₀ R ⊆ (Ω : Set ℝ^[N]) := ball_subset_closedBall.trans hsub
    have hvB := ae_restrict_of_ae_restrict_of_subset hBΩ hv
    have hgB := ae_restrict_of_ae_restrict_of_subset hBΩ hg
    obtain ⟨hmv, hmg, hwd⟩ := hloc x₀ R hR hsub
    exact ⟨hmv.ae_eq hvB, hmg.ae_eq hgB,
      (hwd.congr_ae hvB).congr_ae_deriv (hgB.mono fun _ hx ↦ congrArg (innerSL ℝ) hx)⟩
  · have hRΩ : ball x₀ R ⊆ (Ω : Set ℝ^[N]) := ball_subset_closedBall.trans hsub
    have hϱΩ : ball x₀ ϱ ⊆ (Ω : Set ℝ^[N]) := (ball_subset_ball hϱR.le).trans hRΩ
    obtain ⟨hlhs, hrhs, hm⟩ := setIntegral_caccioppoli_congr_ae
      (ae_restrict_of_ae_restrict_of_subset hϱΩ hv)
      (ae_restrict_of_ae_restrict_of_subset hRΩ hv)
      (ae_restrict_of_ae_restrict_of_subset hϱΩ hg) k
    rw [hlhs, hrhs, hm]
    exact hup x₀ ϱ R k hϱ hϱR hRR0 hsub
  · have hRΩ : ball x₀ R ⊆ (Ω : Set ℝ^[N]) := ball_subset_closedBall.trans hsub
    have hϱΩ : ball x₀ ϱ ⊆ (Ω : Set ℝ^[N]) := (ball_subset_ball hϱR.le).trans hRΩ
    have hvϱ := ae_restrict_of_ae_restrict_of_subset hϱΩ hv
    have hvR := ae_restrict_of_ae_restrict_of_subset hRΩ hv
    have hgϱ := ae_restrict_of_ae_restrict_of_subset hϱΩ hg
    have hneg_congr := setIntegral_caccioppoli_congr_ae (p := p)
      (hvϱ.mono fun _ hx ↦ congrArg Neg.neg hx)
      (hvR.mono fun _ hx ↦ congrArg Neg.neg hx)
      (hgϱ.mono fun _ hx ↦ congrArg Neg.neg hx) (-k)
    have hset : ∀ (w : ℝ^[N] → ℝ), {y : ℝ^[N] | -k < -w y} = {y | w y < k} := fun w ↦ by
      ext y; simp
    obtain ⟨hlhs, hrhs, hm⟩ := hneg_congr
    simp only [hset, norm_neg] at hlhs hrhs hm
    have hpow : ∀ (w : ℝ^[N] → ℝ) (y : ℝ^[N]), (-w y - -k) ^ p = (k - w y) ^ p := fun w y ↦ by
      congr 1; ring
    have hrhs' : ∫ x in ball x₀ R ∩ {y | v' y < k}, (k - v' x) ^ p =
        ∫ x in ball x₀ R ∩ {y | v y < k}, (k - v x) ^ p := by
      simpa only [hpow] using hrhs
    rw [hlhs, hrhs', hm]
    exact hlow x₀ ϱ R k hϱ hϱR hRR0 hsub

/-- Constant functions belong to `InShiftInvariantDeGiorgiClass`. -/
theorem inShiftInvariantDeGiorgiClass_const {N : ℕ} (Ω : Opens ℝ^[N])
    {p lam lamStar chi eps R0 : ℝ} (hp1 : 1 < p) (hpN : p < (N : ℝ)) (hlam : 0 < lam)
    (hlamS : 0 ≤ lamStar) (hchi : 0 ≤ chi) (heps : 0 < eps) (hR0 : 0 < R0) (c : ℝ) :
    InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 (fun _ ↦ c) (fun _ ↦ 0) := by
  rw [inShiftInvariantDeGiorgiClass_iff]
  have hp0 : p ≠ 0 := by linarith
  refine ⟨hp1, hpN, hlam, hlamS, hchi, heps, hR0, fun x₀ R _ _ ↦ ?_,
    fun x₀ ϱ R k _ hϱR _ _ ↦ ?_, fun x₀ ϱ R k _ hϱR _ _ ↦ ?_⟩
  · have : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    refine ⟨memLp_const c, memLp_const 0, ?_⟩
    rw [show (fun _ : ℝ^[N] ↦ innerSL ℝ (0 : ℝ^[N])) = 0 from funext fun _ ↦ map_zero _]
    exact hasWeakFDerivOn_const_ball x₀ R c
  · simp only [norm_zero, Real.zero_rpow hp0, integral_zero]
    have hmeas : MeasurableSet ({y : ℝ^[N] | k < c}) := by
      by_cases hkc : k < c <;> simp [hkc]
    have ht1 : 0 ≤ lam / (R - ϱ) ^ p *
        (∫ x in ball x₀ R ∩ {y | k < c}, (c - k) ^ p) :=
      mul_nonneg (div_nonneg hlam.le (Real.rpow_nonneg (sub_nonneg.2 hϱR.le) _))
        (setIntegral_nonneg (measurableSet_ball.inter hmeas) fun _ hx ↦
          Real.rpow_nonneg (sub_nonneg.2 hx.2.le) _)
    have ht2 : 0 ≤ lamStar * chi ^ p *
        ((volume.restrict (ball x₀ R)).real {y | k < c}) ^ (1 - p / (N : ℝ) + eps) :=
      mul_nonneg (mul_nonneg hlamS (Real.rpow_nonneg hchi _))
        (Real.rpow_nonneg measureReal_nonneg _)
    exact add_nonneg ht1 ht2
  · simp only [norm_zero, Real.zero_rpow hp0, integral_zero]
    have hmeas : MeasurableSet ({y : ℝ^[N] | c < k}) := by
      by_cases hck : c < k <;> simp [hck]
    have ht1 : 0 ≤ lam / (R - ϱ) ^ p *
        (∫ x in ball x₀ R ∩ {y | c < k}, (k - c) ^ p) :=
      mul_nonneg (div_nonneg hlam.le (Real.rpow_nonneg (sub_nonneg.2 hϱR.le) _))
        (setIntegral_nonneg (measurableSet_ball.inter hmeas) fun _ hx ↦
          Real.rpow_nonneg (sub_nonneg.2 hx.2.le) _)
    have ht2 : 0 ≤ lamStar * chi ^ p *
        ((volume.restrict (ball x₀ R)).real {y | c < k}) ^ (1 - p / (N : ℝ) + eps) :=
      mul_nonneg (mul_nonneg hlamS (Real.rpow_nonneg hchi _))
        (Real.rpow_nonneg measureReal_nonneg _)
    exact add_nonneg ht1 ht2

/-- Non-tautology witness: `InShiftInvariantDeGiorgiClass` fails whenever `lam ≤ 0`. -/
theorem not_inShiftInvariantDeGiorgiClass_of_nonpos_lam {N : ℕ} (Ω : Opens ℝ^[N])
    {p lam lamStar chi eps R0 : ℝ} (hlam : lam ≤ 0) (v : ℝ^[N] → ℝ) (grad_v : ℝ^[N] → ℝ^[N]) :
    ¬ InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 v grad_v :=
  fun h ↦ not_lt.2 hlam h.lam_pos

/-- Direct constructor for `InShiftInvariantDeGiorgiClass` from a Sobolev function
`u : W1p volume Ω (ENNReal.ofReal p)` satisfying upper and lower shift-invariant Caccioppoli
inequalities for all real levels `k : ℝ`. -/
theorem inShiftInvariantDeGiorgiClass_of_w1p {N : ℕ} {Ω : Opens ℝ^[N]}
    {p lam lamStar chi eps R0 : ℝ} (hp1 : 1 < p) (hpN : p < (N : ℝ)) (hlam : 0 < lam)
    (hlamS : 0 ≤ lamStar) (hchi : 0 ≤ chi) (heps : 0 < eps) (hR0 : 0 < R0)
    [Fact (1 ≤ ENNReal.ofReal p)] (u : W1p volume Ω (ENNReal.ofReal p))
    (hcacc_up : ∀ (x₀ : ℝ^[N]) (ϱ R k : ℝ),
      0 < ϱ → ϱ < R → R < R0 → closedBall x₀ R ⊆ (Ω : Set ℝ^[N]) →
        ∫ x in ball x₀ ϱ ∩ {y | k < W1p.value u y}, ‖W1p.gradient u x‖ ^ p ≤
          lam / (R - ϱ) ^ p *
              (∫ x in ball x₀ R ∩ {y | k < W1p.value u y}, (W1p.value u x - k) ^ p) +
            lamStar * chi ^ p *
              ((volume.restrict (ball x₀ R)).real {y | k < W1p.value u y}) ^
                (1 - p / (N : ℝ) + eps))
    (hcacc_low : ∀ (x₀ : ℝ^[N]) (ϱ R k : ℝ),
      0 < ϱ → ϱ < R → R < R0 → closedBall x₀ R ⊆ (Ω : Set ℝ^[N]) →
        ∫ x in ball x₀ ϱ ∩ {y | W1p.value u y < k}, ‖W1p.gradient u x‖ ^ p ≤
          lam / (R - ϱ) ^ p *
              (∫ x in ball x₀ R ∩ {y | W1p.value u y < k}, (k - W1p.value u x) ^ p) +
            lamStar * chi ^ p *
              ((volume.restrict (ball x₀ R)).real {y | W1p.value u y < k}) ^
                (1 - p / (N : ℝ) + eps)) :
    InShiftInvariantDeGiorgiClass Ω p lam lamStar chi eps R0 (W1p.value u) (W1p.gradient u) := by
  rw [inShiftInvariantDeGiorgiClass_iff]
  exact ⟨hp1, hpN, hlam, hlamS, hchi, heps, hR0, local_w1p_of_w1p u, hcacc_up, hcacc_low⟩

end ShiftInvariantDeGiorgi

/-! ### Essential supremum, essential infimum, and essential oscillation on balls -/

section BallOscillation

/-- Essential supremum of `v : ℝ^[N] → ℝ` on the open ball `ball x₀ r`. -/
def essSupBall {N : ℕ} (v : ℝ^[N] → ℝ) (x₀ : ℝ^[N]) (r : ℝ) : ℝ :=
  essSup v (volume.restrict (ball x₀ r))

/-- Essential infimum of `v : ℝ^[N] → ℝ` on the open ball `ball x₀ r`. -/
def essInfBall {N : ℕ} (v : ℝ^[N] → ℝ) (x₀ : ℝ^[N]) (r : ℝ) : ℝ :=
  essInf v (volume.restrict (ball x₀ r))

/-- Essential oscillation `essSup - essInf` of `v : ℝ^[N] → ℝ` on the open ball `ball x₀ r`. -/
def oscBall {N : ℕ} (v : ℝ^[N] → ℝ) (x₀ : ℝ^[N]) (r : ℝ) : ℝ :=
  essSupBall v x₀ r - essInfBall v x₀ r

/-- Definitional unfolding of `EllipticPDE.essSupBall`. -/
theorem essSupBall_def {N : ℕ} (v : ℝ^[N] → ℝ) (x₀ : ℝ^[N]) (r : ℝ) :
    essSupBall v x₀ r = essSup v (volume.restrict (ball x₀ r)) := by rfl

/-- Definitional unfolding of `EllipticPDE.essInfBall`. -/
theorem essInfBall_def {N : ℕ} (v : ℝ^[N] → ℝ) (x₀ : ℝ^[N]) (r : ℝ) :
    essInfBall v x₀ r = essInf v (volume.restrict (ball x₀ r)) := by rfl

/-- Definitional unfolding of `EllipticPDE.oscBall`. -/
theorem oscBall_def {N : ℕ} (v : ℝ^[N] → ℝ) (x₀ : ℝ^[N]) (r : ℝ) :
    oscBall v x₀ r = essSupBall v x₀ r - essInfBall v x₀ r := by rfl

private lemma neBot_ae_ball {N : ℕ} (x₀ : ℝ^[N]) {r : ℝ} (hr : 0 < r) :
    (ae (volume.restrict (ball x₀ r))).NeBot :=
  ae_restrict_neBot.2 (Metric.measure_ball_pos volume x₀ hr).ne'

private lemma isBoundedUnder_of_ae_abs_le {N : ℕ} {v : ℝ^[N] → ℝ} {x₀ : ℝ^[N]} {r M : ℝ}
    (hM : ∀ᵐ x ∂volume.restrict (ball x₀ r), |v x| ≤ M) :
    IsBoundedUnder (· ≤ ·) (ae (volume.restrict (ball x₀ r))) v ∧
      IsBoundedUnder (· ≥ ·) (ae (volume.restrict (ball x₀ r))) v :=
  isBoundedUnder_le_abs.mp (isBoundedUnder_of_eventually_le hM)

/-- Essential supremum on a ball is invariant under almost-everywhere equality on the ball. -/
theorem essSupBall_congr_ae {N : ℕ} {v w : ℝ^[N] → ℝ} {x₀ : ℝ^[N]} {r : ℝ}
    (hvw : v =ᵐ[volume.restrict (ball x₀ r)] w) :
    essSupBall v x₀ r = essSupBall w x₀ r :=
  essSup_congr_ae hvw

/-- Essential infimum on a ball is invariant under almost-everywhere equality on the ball. -/
theorem essInfBall_congr_ae {N : ℕ} {v w : ℝ^[N] → ℝ} {x₀ : ℝ^[N]} {r : ℝ}
    (hvw : v =ᵐ[volume.restrict (ball x₀ r)] w) :
    essInfBall v x₀ r = essInfBall w x₀ r :=
  essInf_congr_ae hvw

/-- Essential oscillation on a ball is invariant under almost-everywhere equality on the ball. -/
theorem oscBall_congr_ae {N : ℕ} {v w : ℝ^[N] → ℝ} {x₀ : ℝ^[N]} {r : ℝ}
    (hvw : v =ᵐ[volume.restrict (ball x₀ r)] w) :
    oscBall v x₀ r = oscBall w x₀ r := by
  rw [oscBall_def, oscBall_def, essSupBall_congr_ae hvw, essInfBall_congr_ae hvw]

/-- `v ≤ essSupBall v x₀ r` almost everywhere on `ball x₀ r`. -/
theorem ae_le_essSupBall {N : ℕ} {v : ℝ^[N] → ℝ} {x₀ : ℝ^[N]} {r : ℝ}
    (hbdd : IsBoundedUnder (· ≤ ·) (ae (volume.restrict (ball x₀ r))) v) :
    ∀ᵐ x ∂volume.restrict (ball x₀ r), v x ≤ essSupBall v x₀ r :=
  ae_le_essSup hbdd

/-- `essInfBall v x₀ r ≤ v` almost everywhere on `ball x₀ r`. -/
theorem ae_essInfBall_le {N : ℕ} {v : ℝ^[N] → ℝ} {x₀ : ℝ^[N]} {r : ℝ}
    (hbdd : IsBoundedUnder (· ≥ ·) (ae (volume.restrict (ball x₀ r))) v) :
    ∀ᵐ x ∂volume.restrict (ball x₀ r), essInfBall v x₀ r ≤ v x :=
  ae_essInf_le hbdd

/-- An almost-everywhere upper bound on `ball x₀ r` bounds `essSupBall`. -/
theorem essSupBall_le_of_ae_le {N : ℕ} {v : ℝ^[N] → ℝ} {x₀ : ℝ^[N]} {r c : ℝ} (hr : 0 < r)
    (hlo : IsBoundedUnder (· ≥ ·) (ae (volume.restrict (ball x₀ r))) v)
    (hle : ∀ᵐ x ∂volume.restrict (ball x₀ r), v x ≤ c) :
    essSupBall v x₀ r ≤ c := by
  have := neBot_ae_ball x₀ hr
  obtain ⟨m, hm⟩ := hlo
  exact essSup_le_of_ae_le c hle (isCoboundedUnder_le_of_eventually_le _ hm)

/-- An almost-everywhere lower bound on `ball x₀ r` bounds `essInfBall` from below. -/
theorem le_essInfBall_of_ae_le {N : ℕ} {v : ℝ^[N] → ℝ} {x₀ : ℝ^[N]} {r c : ℝ} (hr : 0 < r)
    (hup : IsBoundedUnder (· ≤ ·) (ae (volume.restrict (ball x₀ r))) v)
    (hle : ∀ᵐ x ∂volume.restrict (ball x₀ r), c ≤ v x) :
    c ≤ essInfBall v x₀ r := by
  have := neBot_ae_ball x₀ hr
  obtain ⟨M, hM⟩ := hup
  exact le_essInf_of_ae_le c hle (isCoboundedUnder_ge_of_eventually_le _ hM)

/-- Essential oscillation on a ball of positive radius is nonnegative for essentially bounded
functions. -/
theorem oscBall_nonneg {N : ℕ} {v : ℝ^[N] → ℝ} {x₀ : ℝ^[N]} {r M : ℝ} (hr : 0 < r)
    (hM : ∀ᵐ x ∂volume.restrict (ball x₀ r), |v x| ≤ M) :
    0 ≤ oscBall v x₀ r := by
  have h := TauCeti.essSup_sub_essInf_nonneg_monotoneOn_ball (mu := volume) x₀
    (fun ρ ↦ rfl) hr hM
  exact h.1 r ⟨hr, le_rfl⟩

/-- Nonnegativity of `oscBall` from `IsBoundedUnder` bounds. -/
theorem oscBall_nonneg_of_isBoundedUnder {N : ℕ} {v : ℝ^[N] → ℝ} {x₀ : ℝ^[N]} {r : ℝ}
    (hr : 0 < r) (hup : IsBoundedUnder (· ≤ ·) (ae (volume.restrict (ball x₀ r))) v)
    (hlo : IsBoundedUnder (· ≥ ·) (ae (volume.restrict (ball x₀ r))) v) :
    0 ≤ oscBall v x₀ r := by
  have := neBot_ae_ball x₀ hr
  rw [oscBall_def, essSupBall_def, essInfBall_def]
  exact sub_nonneg.2 (liminf_le_limsup hup hlo)

/-- Monotonicity of essential oscillation in the ball radius for `0 < ϱ ≤ R`. -/
theorem oscBall_mono {N : ℕ} {v : ℝ^[N] → ℝ} {x₀ : ℝ^[N]} {ϱ R M : ℝ}
    (hϱ : 0 < ϱ) (hϱR : ϱ ≤ R) (hM : ∀ᵐ x ∂volume.restrict (ball x₀ R), |v x| ≤ M) :
    oscBall v x₀ ϱ ≤ oscBall v x₀ R := by
  have h := TauCeti.essSup_sub_essInf_nonneg_monotoneOn_ball (mu := volume) x₀
    (fun ρ ↦ rfl) (hϱ.trans_le hϱR) hM
  exact h.2.1 ⟨hϱ, hϱR⟩ ⟨hϱ.trans_le hϱR, le_rfl⟩ hϱR

/-- Monotonicity of essential oscillation across concentric balls centered at different points
whenever `ball x₁ ϱ ⊆ ball x₂ R`. -/
theorem oscBall_mono_of_ball_subset {N : ℕ} {v : ℝ^[N] → ℝ} {x₁ x₂ : ℝ^[N]} {ϱ R M : ℝ}
    (hϱ : 0 < ϱ) (hsub : ball x₁ ϱ ⊆ ball x₂ R)
    (hM : ∀ᵐ x ∂volume.restrict (ball x₂ R), |v x| ≤ M) :
    oscBall v x₁ ϱ ≤ oscBall v x₂ R := by
  have := neBot_ae_ball x₁ hϱ
  have hbdd := isBoundedUnder_of_ae_abs_le hM
  rw [oscBall_def, essSupBall_def, essInfBall_def, oscBall_def, essSupBall_def, essInfBall_def]
  exact TauCeti.essSup_sub_essInf_mono_measure
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hsub le_rfl)) hbdd.1 hbdd.2

/-- If `v x ∈ Icc m (m + L)` a.e. on `ball x₀ r` (`0 < r`), then `oscBall v x₀ r ≤ L`. -/
theorem oscBall_le_of_ae_mem_Icc {N : ℕ} {v : ℝ^[N] → ℝ} {x₀ : ℝ^[N]} {r m L : ℝ} (hr : 0 < r)
    (hv : ∀ᵐ x ∂volume.restrict (ball x₀ r), v x ∈ Icc m (m + L)) :
    oscBall v x₀ r ≤ L := by
  have := neBot_ae_ball x₀ hr
  exact TauCeti.essSup_sub_essInf_le hv

/-- Constant-shift invariance of `essSupBall`, `essInfBall`, and `oscBall`. -/
theorem essSupBall_sub_const {N : ℕ} {v : ℝ^[N] → ℝ} {x₀ : ℝ^[N]} {r : ℝ} (hr : 0 < r)
    (hup : IsBoundedUnder (· ≤ ·) (ae (volume.restrict (ball x₀ r))) v)
    (hlo : IsBoundedUnder (· ≥ ·) (ae (volume.restrict (ball x₀ r))) v) (c : ℝ) :
    essSupBall (fun x ↦ v x - c) x₀ r = essSupBall v x₀ r - c := by
  have hlo' : IsBoundedUnder (· ≥ ·) (ae (volume.restrict (ball x₀ r))) (fun x ↦ v x - c) := by
    obtain ⟨m, hm⟩ := hlo
    exact ⟨m - c, hm.mono fun x hx ↦ sub_le_sub_right hx c⟩
  have hup' : IsBoundedUnder (· ≤ ·) (ae (volume.restrict (ball x₀ r))) (fun x ↦ v x - c) := by
    obtain ⟨M, hM⟩ := hup
    exact ⟨M - c, hM.mono fun x hx ↦ sub_le_sub_right hx c⟩
  apply le_antisymm
  · exact essSupBall_le_of_ae_le hr hlo'
      ((ae_le_essSupBall hup).mono fun x hx ↦ sub_le_sub_right hx c)
  · rw [sub_le_iff_le_add]
    exact essSupBall_le_of_ae_le hr hlo
      ((ae_le_essSupBall hup').mono fun x hx ↦ by linarith)

/-- Constant-shift invariance of `essInfBall`. -/
theorem essInfBall_sub_const {N : ℕ} {v : ℝ^[N] → ℝ} {x₀ : ℝ^[N]} {r : ℝ} (hr : 0 < r)
    (hup : IsBoundedUnder (· ≤ ·) (ae (volume.restrict (ball x₀ r))) v)
    (hlo : IsBoundedUnder (· ≥ ·) (ae (volume.restrict (ball x₀ r))) v) (c : ℝ) :
    essInfBall (fun x ↦ v x - c) x₀ r = essInfBall v x₀ r - c := by
  have hlo' : IsBoundedUnder (· ≥ ·) (ae (volume.restrict (ball x₀ r))) (fun x ↦ v x - c) := by
    obtain ⟨m, hm⟩ := hlo
    exact ⟨m - c, hm.mono fun x hx ↦ sub_le_sub_right hx c⟩
  have hup' : IsBoundedUnder (· ≤ ·) (ae (volume.restrict (ball x₀ r))) (fun x ↦ v x - c) := by
    obtain ⟨M, hM⟩ := hup
    exact ⟨M - c, hM.mono fun x hx ↦ sub_le_sub_right hx c⟩
  apply le_antisymm
  · rw [le_sub_iff_add_le]
    exact le_essInfBall_of_ae_le hr hup
      ((ae_essInfBall_le hlo').mono fun x hx ↦ by linarith)
  · exact le_essInfBall_of_ae_le hr hup'
      ((ae_essInfBall_le hlo).mono fun x hx ↦ sub_le_sub_right hx c)

/-- Constant-shift invariance of `oscBall`. -/
theorem oscBall_sub_const {N : ℕ} {v : ℝ^[N] → ℝ} {x₀ : ℝ^[N]} {r M : ℝ} (hr : 0 < r)
    (hM : ∀ᵐ x ∂volume.restrict (ball x₀ r), |v x| ≤ M) (c : ℝ) :
    oscBall (fun x ↦ v x - c) x₀ r = oscBall v x₀ r := by
  have hbdd := isBoundedUnder_of_ae_abs_le hM
  rw [oscBall_def, oscBall_def, essSupBall_sub_const hr hbdd.1 hbdd.2 c,
    essInfBall_sub_const hr hbdd.1 hbdd.2 c]
  ring

/-- Sign-reflection invariance of `essSupBall` (`essSupBall (-v) = -essInfBall v`). -/
theorem essSupBall_neg {N : ℕ} {v : ℝ^[N] → ℝ} {x₀ : ℝ^[N]} {r : ℝ} (hr : 0 < r)
    (hup : IsBoundedUnder (· ≤ ·) (ae (volume.restrict (ball x₀ r))) v)
    (hlo : IsBoundedUnder (· ≥ ·) (ae (volume.restrict (ball x₀ r))) v) :
    essSupBall (-v) x₀ r = -essInfBall v x₀ r := by
  have hup_neg : IsBoundedUnder (· ≤ ·) (ae (volume.restrict (ball x₀ r))) (-v) := by
    obtain ⟨m, hm⟩ := hlo
    exact ⟨-m, hm.mono fun x hx ↦ neg_le_neg hx⟩
  have hlo_neg : IsBoundedUnder (· ≥ ·) (ae (volume.restrict (ball x₀ r))) (-v) := by
    obtain ⟨M, hM⟩ := hup
    exact ⟨-M, hM.mono fun x hx ↦ neg_le_neg hx⟩
  apply le_antisymm
  · exact essSupBall_le_of_ae_le hr hlo_neg
      ((ae_essInfBall_le hlo).mono fun x hx ↦ neg_le_neg hx)
  · rw [neg_le]
    exact le_essInfBall_of_ae_le hr hup
      ((ae_le_essSupBall hup_neg).mono fun x hx ↦ neg_le.1 hx)

/-- Sign-reflection invariance of `essInfBall` (`essInfBall (-v) = -essSupBall v`). -/
theorem essInfBall_neg {N : ℕ} {v : ℝ^[N] → ℝ} {x₀ : ℝ^[N]} {r : ℝ} (hr : 0 < r)
    (hup : IsBoundedUnder (· ≤ ·) (ae (volume.restrict (ball x₀ r))) v)
    (hlo : IsBoundedUnder (· ≥ ·) (ae (volume.restrict (ball x₀ r))) v) :
    essInfBall (-v) x₀ r = -essSupBall v x₀ r := by
  have hup_neg : IsBoundedUnder (· ≤ ·) (ae (volume.restrict (ball x₀ r))) (-v) := by
    obtain ⟨m, hm⟩ := hlo
    exact ⟨-m, hm.mono fun x hx ↦ neg_le_neg hx⟩
  have hlo_neg : IsBoundedUnder (· ≥ ·) (ae (volume.restrict (ball x₀ r))) (-v) := by
    obtain ⟨M, hM⟩ := hup
    exact ⟨-M, hM.mono fun x hx ↦ neg_le_neg hx⟩
  apply le_antisymm
  · rw [le_neg]
    exact essSupBall_le_of_ae_le hr hlo
      ((ae_essInfBall_le hlo_neg).mono fun x hx ↦ le_neg.1 hx)
  · exact le_essInfBall_of_ae_le hr hup_neg
      ((ae_le_essSupBall hup).mono fun x hx ↦ neg_le_neg hx)

/-- Sign-reflection invariance of `oscBall`. -/
theorem oscBall_neg {N : ℕ} {v : ℝ^[N] → ℝ} {x₀ : ℝ^[N]} {r M : ℝ} (hr : 0 < r)
    (hM : ∀ᵐ x ∂volume.restrict (ball x₀ r), |v x| ≤ M) :
    oscBall (-v) x₀ r = oscBall v x₀ r := by
  have hbdd := isBoundedUnder_of_ae_abs_le hM
  rw [oscBall_def, oscBall_def, essSupBall_neg hr hbdd.1 hbdd.2,
    essInfBall_neg hr hbdd.1 hbdd.2]
  ring

/-- Positive scalar homogeneity of `essSupBall`. -/
theorem essSupBall_smul_pos {N : ℕ} {v : ℝ^[N] → ℝ} {x₀ : ℝ^[N]} {r c : ℝ} (hr : 0 < r)
    (hc : 0 < c) (hup : IsBoundedUnder (· ≤ ·) (ae (volume.restrict (ball x₀ r))) v)
    (hlo : IsBoundedUnder (· ≥ ·) (ae (volume.restrict (ball x₀ r))) v) :
    essSupBall (c • v) x₀ r = c * essSupBall v x₀ r := by
  have hup' : IsBoundedUnder (· ≤ ·) (ae (volume.restrict (ball x₀ r))) (c • v) := by
    obtain ⟨M, hM⟩ := hup
    exact ⟨c * M, hM.mono fun x hx ↦ mul_le_mul_of_nonneg_left hx hc.le⟩
  have hlo' : IsBoundedUnder (· ≥ ·) (ae (volume.restrict (ball x₀ r))) (c • v) := by
    obtain ⟨m, hm⟩ := hlo
    exact ⟨c * m, hm.mono fun x hx ↦ mul_le_mul_of_nonneg_left hx hc.le⟩
  apply le_antisymm
  · exact essSupBall_le_of_ae_le hr hlo'
      ((ae_le_essSupBall hup).mono fun x hx ↦ mul_le_mul_of_nonneg_left hx hc.le)
  · rw [← le_div_iff₀' hc]
    exact essSupBall_le_of_ae_le hr hlo
      ((ae_le_essSupBall hup').mono fun x hx ↦ (le_div_iff₀' hc).2 hx)

/-- Positive scalar homogeneity of `essInfBall`. -/
theorem essInfBall_smul_pos {N : ℕ} {v : ℝ^[N] → ℝ} {x₀ : ℝ^[N]} {r c : ℝ} (hr : 0 < r)
    (hc : 0 < c) (hup : IsBoundedUnder (· ≤ ·) (ae (volume.restrict (ball x₀ r))) v)
    (hlo : IsBoundedUnder (· ≥ ·) (ae (volume.restrict (ball x₀ r))) v) :
    essInfBall (c • v) x₀ r = c * essInfBall v x₀ r := by
  have hup' : IsBoundedUnder (· ≤ ·) (ae (volume.restrict (ball x₀ r))) (c • v) := by
    obtain ⟨M, hM⟩ := hup
    exact ⟨c * M, hM.mono fun x hx ↦ mul_le_mul_of_nonneg_left hx hc.le⟩
  have hlo' : IsBoundedUnder (· ≥ ·) (ae (volume.restrict (ball x₀ r))) (c • v) := by
    obtain ⟨m, hm⟩ := hlo
    exact ⟨c * m, hm.mono fun x hx ↦ mul_le_mul_of_nonneg_left hx hc.le⟩
  apply le_antisymm
  · rw [← div_le_iff₀' hc]
    exact le_essInfBall_of_ae_le hr hup
      ((ae_essInfBall_le hlo').mono fun x hx ↦ (div_le_iff₀' hc).2 hx)
  · exact le_essInfBall_of_ae_le hr hup'
      ((ae_essInfBall_le hlo).mono fun x hx ↦ mul_le_mul_of_nonneg_left hx hc.le)

/-- Positive scalar homogeneity of `oscBall`. -/
theorem oscBall_smul_pos {N : ℕ} {v : ℝ^[N] → ℝ} {x₀ : ℝ^[N]} {r M c : ℝ} (hr : 0 < r)
    (hc : 0 < c) (hM : ∀ᵐ x ∂volume.restrict (ball x₀ r), |v x| ≤ M) :
    oscBall (c • v) x₀ r = c * oscBall v x₀ r := by
  have hbdd := isBoundedUnder_of_ae_abs_le hM
  rw [oscBall_def, oscBall_def, essSupBall_smul_pos hr hc hbdd.1 hbdd.2,
    essInfBall_smul_pos hr hc hbdd.1 hbdd.2]
  ring

/-- Essential oscillation of a constant function on a ball of positive radius is zero. -/
theorem oscBall_const {N : ℕ} (x₀ : ℝ^[N]) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    oscBall (fun _ ↦ c) x₀ r = 0 := by
  have hne : volume.restrict (ball x₀ r) ≠ 0 := by
    simpa [Measure.restrict_eq_zero] using (Metric.measure_ball_pos volume x₀ hr).ne'
  rw [oscBall_def, essSupBall_def, essInfBall_def, essSup_const c hne, essInf_const c hne,
    sub_self]

end BallOscillation

end EllipticPDE

end

