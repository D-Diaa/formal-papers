/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.DomainGeometry
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Normed.Lp.SmoothApprox
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Vector Sobolev Divergence, the $L^q$ Bogovskii Constant, and Dilation Invariance

This module defines the vector-valued zero-boundary Sobolev space
$W^{1,q}_0(\Omega; \mathbb{R}^3)$, the zero-mean subspace $L^q_0(\Omega) \subseteq L^q(\Omega)$,
the weak divergence operator $\mathrm{div} : W^{1,q}_0(\Omega; \mathbb{R}^3) \to L^q(\Omega)$,
the $L^q(\Omega)$ Frobenius gradient seminorm $\|\nabla v\|_{L^q(\Omega)}$, the set of admissible
Bogovskii constants $\mathcal{A}_{\mathrm{Bog}}(\Omega, q)$, and the canonical Bogovskii constant
$C_{\mathrm{Bog}}(\Omega, q) = 2 \inf \mathcal{A}_{\mathrm{Bog}}(\Omega, q)$, and proves the
universal lower bound $C \ge 1/3$ for every $C \in \mathcal{A}_{\mathrm{Bog}}(\Omega, q)$ together
with exact scaling invariance $C_{\mathrm{Bog}}(R\Omega, q) = C_{\mathrm{Bog}}(\Omega, q)$ for
every $R > 0$ and $1 < q < \infty$.

## Main declarations

* `Bogovskii.SobolevW1q0Vec`: the vector-valued zero-boundary Sobolev space
  $W^{1,q}_0(\Omega; \mathbb{R}^3)$.
* `Bogovskii.lqZeroMeanSubmodule`: the zero-mean subspace $L^q_0(\Omega) \subseteq L^q(\Omega)$.
* `Bogovskii.sobolevW1qDiv0L`: the weak divergence operator
  $\mathrm{div} : W^{1,q}_0(\Omega; \mathbb{R}^3) \to L^q(\Omega)$.
* `Bogovskii.gradLpNorm`: the $L^q(\Omega)$ Frobenius gradient seminorm
  $\|\nabla v\|_{L^q(\Omega)}$.
* `Bogovskii.bogovskiiAdmissibleSet`, `Bogovskii.bogovskiiConstant`: admissible Bogovskii
  constants and the canonical Bogovskii constant $C_{\mathrm{Bog}}(\Omega, q)$.
* `Bogovskii.one_third_le_of_mem_bogovskiiAdmissibleSet`: universal lower bound $C \ge 1/3$ on any
  nonempty bounded open set $\Omega \subset \mathbb{R}^3$ for $1 < q < \infty$.
* `Bogovskii.bogovskiiConstant_dilate`: exact scaling invariance
  $C_{\mathrm{Bog}}(R\Omega, q) = C_{\mathrm{Bog}}(\Omega, q)$ for every $R > 0$ and
  $1 < q < \infty$.
-/

public section

noncomputable section

namespace Bogovskii

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Real Topology

/-- File-local `NormedAddCommGroup` instance on `TauCeti.W1p0`. -/
local instance instNormedAddCommGroupW1p0
    {Ω : Opens Euclid3} {p : ENNReal} [Fact (1 ≤ p)] :
    NormedAddCommGroup (TauCeti.W1p0 volume Ω p) :=
  TauCeti.W1p0.instNormedAddCommGroup

local instance instFactOneLeOfRealMaxOne (q : ℝ) : Fact (1 ≤ ENNReal.ofReal (max 1 q)) :=
  ⟨ENNReal.one_le_ofReal.mpr (le_max_left 1 q)⟩

private abbrev op (Ω : Set Euclid3) (hΩ : IsOpen Ω) : Opens Euclid3 := ⟨Ω, hΩ⟩

private abbrev pMax (q : ℝ) : ENNReal := ENNReal.ofReal (max 1 q)

private abbrev W1qVec (Ω : Set Euclid3) (hΩ : IsOpen Ω) (q : ℝ) : Type :=
  TauCeti.W1p (E := Euclid3) volume (op Ω hΩ) (pMax q)

private abbrev tfLp (Ω : Set Euclid3) (hΩ : IsOpen Ω) (p : ENNReal)
    (φ : 𝓓(op Ω hΩ, ℝ)) : Lp ℝ p (volume.restrict Ω) :=
  TauCeti.testFunctionLp (mu := volume) (Omega := op Ω hΩ) p φ

private lemma eLpNorm_le_of_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure Euclid3} {p : ENNReal} {f : Euclid3 → E} {g : Euclid3 → F}
    (hf : AEStronglyMeasurable f μ) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) :
    eLpNorm f p μ ≤ eLpNorm g p μ :=
  eLpNorm_mono_eNorm_ae hf (h.mono fun x hx ↦ by
    rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hx)

private lemma volume_lt_top_of_isBounded {Ω : Set Euclid3} (hbdd : IsBounded Ω) :
    volume Ω < ⊤ := by
  obtain ⟨R, hR⟩ := hbdd.subset_ball (0 : Euclid3)
  exact lt_of_le_of_lt (measure_mono hR) measure_ball_lt_top

private lemma gradient_apply_eq_partialDerivReal (g : Euclid3 → ℝ) (y : Euclid3) (l : Fin 3) :
    gradient g y l = partialDerivReal l g y := by
  rw [gradient, partialDerivReal_apply, ← one_mul (((InnerProductSpace.toDual ℝ Euclid3).symm _) l)]
  have h1 : (1 : ℝ) * ((InnerProductSpace.toDual ℝ Euclid3).symm (fderiv ℝ g y)) l =
      inner ℝ (EuclideanSpace.single l (1 : ℝ))
        ((InnerProductSpace.toDual ℝ Euclid3).symm (fderiv ℝ g y)) := by
    rw [EuclideanSpace.inner_single_left, conj_trivial]
  rw [h1, real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-! ### Section 1: Vector Sobolev Spaces, Zero-Mean $L^q$, Weak Divergence, and Gradient Norm -/

section Definitions

/-- The vector-valued zero-boundary Sobolev space $W^{1,q}_0(\Omega; \mathbb{R}^3)$ for an open
set $\Omega \subseteq \mathbb{R}^3$ and exponent $q \ge 1$ (extended by clamping the exponent at
$1$ for $q < 1$). -/
abbrev SobolevW1q0Vec (Ω : Set Euclid3) (hΩ : IsOpen Ω) (q : ℝ) : Type :=
  Fin 3 → TauCeti.W1p0 (E := Euclid3) volume (⟨Ω, hΩ⟩ : Opens Euclid3) (ENNReal.ofReal (max 1 q))

/-- The subspace $L^q_0(\Omega) \subseteq L^q(\Omega; \mathbb{R})$ of integrable functions with
vanishing Bochner integral over $\Omega$. -/
def lqZeroMeanSubmodule (Ω : Set Euclid3) (q : ℝ) :
    Submodule ℝ (Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)) where
  carrier := {f | Integrable (f : Euclid3 → ℝ) (volume.restrict Ω) ∧
    ∫ x in Ω, (f : Euclid3 → ℝ) x = 0}
  add_mem' := fun {f g} ⟨hfI, hf0⟩ ⟨hgI, hg0⟩ ↦
    ⟨(hfI.add hgI).congr (Lp.coeFn_add f g).symm,
      (integral_congr_ae (Lp.coeFn_add f g)).trans <|
        (integral_add hfI hgI).trans (by rw [hf0, hg0, add_zero])⟩
  zero_mem' :=
    ⟨(integrable_zero _ _ _).congr (Lp.coeFn_zero ℝ (ENNReal.ofReal q) (volume.restrict Ω)).symm,
      (integral_congr_ae (Lp.coeFn_zero ℝ (ENNReal.ofReal q) _)).trans (by simp)⟩
  smul_mem' := fun c {f} ⟨hfI, hf0⟩ ↦
    ⟨(hfI.smul c).congr (Lp.coeFn_smul c f).symm,
      (integral_congr_ae (Lp.coeFn_smul c f)).trans <|
        (integral_const_mul c _).trans (by rw [hf0, mul_zero])⟩

/-- Characterization of membership in `lqZeroMeanSubmodule Ω q`. -/
@[simp]
theorem mem_lqZeroMeanSubmodule_iff {Ω : Set Euclid3} {q : ℝ}
    (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)) :
    f ∈ lqZeroMeanSubmodule Ω q ↔
      Integrable (f : Euclid3 → ℝ) (volume.restrict Ω) ∧
        ∫ x in Ω, (f : Euclid3 → ℝ) x = 0 :=
  Iff.rfl

/-- On a domain of finite measure with $1 \le q$, $f \in L^q_0(\Omega)$ iff $\int_\Omega f = 0$. -/
theorem mem_lqZeroMeanSubmodule_iff_of_measure_lt_top {Ω : Set Euclid3}
    (hfin : volume Ω < ⊤) {q : ℝ} (hq : 1 ≤ q)
    (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)) :
    f ∈ lqZeroMeanSubmodule Ω q ↔ ∫ x in Ω, (f : Euclid3 → ℝ) x = 0 := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
  rw [mem_lqZeroMeanSubmodule_iff]
  exact and_iff_right ((Lp.memLp f).integrable (ENNReal.one_le_ofReal.mpr hq))

private def castLpOfEq {Ω : Set Euclid3} {p₁ p₂ : ENNReal} (h : p₁ = p₂) :
    Lp ℝ p₁ (volume.restrict Ω) →ₗ[ℝ] Lp ℝ p₂ (volume.restrict Ω) :=
  h ▸ LinearMap.id

private lemma continuous_castLpOfEq {Ω : Set Euclid3} {p₁ p₂ : ENNReal} [Fact (1 ≤ p₁)]
    [Fact (1 ≤ p₂)] (h : p₁ = p₂) : Continuous (castLpOfEq (Ω := Ω) h) := by
  cases h; exact continuous_id

private lemma castLpOfEq_apply_ae {Ω : Set Euclid3} {p₁ p₂ : ENNReal} (h : p₁ = p₂)
    (f : Lp ℝ p₁ (volume.restrict Ω)) :
    (castLpOfEq h f : Euclid3 → ℝ) =ᵐ[volume.restrict Ω] f := by
  cases h; rfl

private def w1p0VecDivCLM {Ω : Set Euclid3} (hΩ : IsOpen Ω) (p : ENNReal) [Fact (1 ≤ p)] :
    (Fin 3 → TauCeti.W1p0 (E := Euclid3) volume (op Ω hΩ) p) →L[ℝ]
      Lp ℝ p (volume.restrict Ω) :=
  ∑ j : Fin 3,
    (((innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).compLpL p (volume.restrict Ω)).comp
      (TauCeti.W1p.gradientL.comp
        (TauCeti.w1p0Submodule volume (op Ω hΩ) p).toSubmodule.subtypeL)).comp
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 3 ↦ TauCeti.W1p0 volume (op Ω hΩ) p) j)

/-- The weak divergence operator $\mathrm{div} : W^{1,q}_0(\Omega; \mathbb{R}^3) \to L^q(\Omega)$,
defined as $\sum_{j=0}^2 \partial_j v_j$ for $q \ge 1$ (and $0$ for $q < 1$). -/
def sobolevW1qDiv0L (Ω : Set Euclid3) (hΩ : IsOpen Ω) (q : ℝ) :
    SobolevW1q0Vec Ω hΩ q →ₗ[ℝ] Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω) :=
  if hq : 1 ≤ q then
    (castLpOfEq (by dsimp only [pMax]; rw [max_eq_right hq])).comp
      (w1p0VecDivCLM hΩ (pMax q)).toLinearMap
  else
    0

/-- Continuity of `sobolevW1qDiv0L Ω hΩ q` for every $q \ge 1$. -/
theorem continuous_sobolevW1qDiv0L (Ω : Set Euclid3) (hΩ : IsOpen Ω) {q : ℝ} (hq : 1 ≤ q) :
    have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
    Continuous (sobolevW1qDiv0L Ω hΩ q) := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  unfold sobolevW1qDiv0L
  simp only [hq, ↓reduceDIte]
  exact (continuous_castLpOfEq _).comp (w1p0VecDivCLM hΩ (pMax q)).continuous

private lemma w1p0VecDivCLM_apply_ae {Ω : Set Euclid3} (hΩ : IsOpen Ω) (p : ENNReal) [Fact (1 ≤ p)]
    (v : Fin 3 → TauCeti.W1p0 (E := Euclid3) volume (op Ω hΩ) p) :
    ∀ᵐ x ∂volume.restrict Ω,
      (w1p0VecDivCLM hΩ p v : Euclid3 → ℝ) x =
        ∑ j : Fin 3, (TauCeti.W1p.gradient (v j : TauCeti.W1p volume (op Ω hΩ) p) x) j := by
  let term : Fin 3 → Lp ℝ p (volume.restrict Ω) := fun j ↦
    ((innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).compLpL p (volume.restrict Ω))
      (TauCeti.W1p.gradientL (v j : TauCeti.W1p volume (op Ω hΩ) p))
  rw [show w1p0VecDivCLM hΩ p v = ∑ j : Fin 3, term j from rfl]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ term,
    ae_all_iff.mpr fun j : Fin 3 ↦
      (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).coeFn_compLpL (μ := volume.restrict Ω)
        (TauCeti.W1p.gradientL (v j : TauCeti.W1p volume (op Ω hΩ) p))] with x hx hterm
  rw [hx]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have htj := hterm j; dsimp only [term] at htj ⊢
  rw [htj, innerSL_apply_apply, real_inner_comm, EuclideanSpace.inner_single_right, one_mul,
    TauCeti.W1p.gradientL_apply]
  simp

/-- Pointwise a.e. formula for `sobolevW1qDiv0L Ω hΩ q v` in terms of the weak gradients of the
components of `v` when $1 \le q$. -/
theorem sobolevW1qDiv0L_apply_ae {Ω : Set Euclid3} (hΩ : IsOpen Ω) {q : ℝ} (hq : 1 ≤ q)
    (v : SobolevW1q0Vec Ω hΩ q) :
    ∀ᵐ x ∂volume.restrict Ω,
      (sobolevW1qDiv0L Ω hΩ q v : Euclid3 → ℝ) x =
        ∑ j : Fin 3, (TauCeti.W1p.gradient
          (v j : TauCeti.W1p volume (⟨Ω, hΩ⟩ : Opens Euclid3)
            (ENNReal.ofReal (max 1 q))) x) j := by
  have hp : pMax q = ENNReal.ofReal q := by dsimp only [pMax]; rw [max_eq_right hq]
  rw [show sobolevW1qDiv0L Ω hΩ q v = castLpOfEq hp (w1p0VecDivCLM hΩ (pMax q) v) by
    simp [sobolevW1qDiv0L, hq]]
  filter_upwards [castLpOfEq_apply_ae hp (w1p0VecDivCLM hΩ (pMax q) v),
    w1p0VecDivCLM_apply_ae hΩ (pMax q) v] with x h1 h2
  rw [h1, h2]

/-- For smooth compactly supported vector test functions on $\Omega$ with $1 \le q$,
`sobolevW1qDiv0L` agrees almost everywhere on $\Omega$ with the classical divergence
$\sum_{j=0}^2 \partial_j \varphi_j$. -/
theorem sobolevW1qDiv0L_ofTestFunction_ae {Ω : Set Euclid3} (hΩ : IsOpen Ω) {q : ℝ}
    (hq : 1 ≤ q) (φ : Fin 3 → 𝓓((⟨Ω, hΩ⟩ : Opens Euclid3), ℝ)) :
    ∀ᵐ x ∂volume.restrict Ω,
      (sobolevW1qDiv0L Ω hΩ q (fun j ↦
        ⟨TauCeti.W1p.ofTestFunctionₗ volume ⟨Ω, hΩ⟩ (ENNReal.ofReal (max 1 q)) (φ j),
          TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ j)⟩) :
        Euclid3 → ℝ) x =
      ∑ j : Fin 3, partialDerivReal j (φ j) x := by
  have hgrad : ∀ j : Fin 3, ∀ᵐ x ∂volume.restrict Ω,
      (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume (op Ω hΩ) (pMax q) (φ j)) x) j =
        partialDerivReal j (φ j) x := fun j ↦ by
    filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := op Ω hΩ)
      (pMax q) (φ j)] with x hx
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hx, gradient_apply_eq_partialDerivReal]
  filter_upwards [sobolevW1qDiv0L_apply_ae hΩ hq (fun j ↦
    ⟨TauCeti.W1p.ofTestFunctionₗ volume (op Ω hΩ) (pMax q) (φ j),
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ j)⟩),
    ae_all_iff.mpr hgrad] with x hdiv hg
  rw [hdiv]; exact Finset.sum_congr rfl fun j _ ↦ hg j

/-- The $L^q(\Omega)$ Frobenius gradient seminorm
$\|\nabla v\|_{L^q(\Omega)} = \bigl(\int_\Omega |\nabla v(x)|^q\,dx\bigr)^{1/q}$ for
$v \in W^{1,q}_0(\Omega; \mathbb{R}^3)$. -/
def gradLpNorm (Ω : Set Euclid3) (hΩ : IsOpen Ω) (q : ℝ)
    (v : SobolevW1q0Vec Ω hΩ q) : ℝ :=
  (eLpNorm (fun x : Euclid3 ↦
      WithLp.toLp 2 (fun j : Fin 3 ↦ TauCeti.W1p.gradient
        (v j : TauCeti.W1p volume (⟨Ω, hΩ⟩ : Opens Euclid3)
          (ENNReal.ofReal (max 1 q))) x))
    (ENNReal.ofReal (max 1 q)) (volume.restrict Ω)).toReal

/-- Definitional unfolding lemma for `gradLpNorm`. -/
theorem gradLpNorm_def (Ω : Set Euclid3) (hΩ : IsOpen Ω) (q : ℝ)
    (v : SobolevW1q0Vec Ω hΩ q) :
    gradLpNorm Ω hΩ q v =
      (eLpNorm (fun x : Euclid3 ↦
          WithLp.toLp 2 (fun j : Fin 3 ↦ TauCeti.W1p.gradient
            (v j : TauCeti.W1p volume (⟨Ω, hΩ⟩ : Opens Euclid3)
              (ENNReal.ofReal (max 1 q))) x))
        (ENNReal.ofReal (max 1 q)) (volume.restrict Ω)).toReal := by
  unfold gradLpNorm; rfl

/-- Nonnegativity of `gradLpNorm`. -/
theorem gradLpNorm_nonneg (Ω : Set Euclid3) (hΩ : IsOpen Ω) (q : ℝ)
    (v : SobolevW1q0Vec Ω hΩ q) : 0 ≤ gradLpNorm Ω hΩ q v :=
  ENNReal.toReal_nonneg

/-- Vanishing of `gradLpNorm` at zero. -/
@[simp]
theorem gradLpNorm_zero (Ω : Set Euclid3) (hΩ : IsOpen Ω) (q : ℝ) :
    gradLpNorm Ω hΩ q 0 = 0 := by
  have hae : (fun x : Euclid3 ↦
      WithLp.toLp 2 (fun j : Fin 3 ↦ TauCeti.W1p.gradient
        (((0 : SobolevW1q0Vec Ω hΩ q) j : W1qVec Ω hΩ q)) x)) =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [ae_all_iff.mpr fun j : Fin 3 ↦
      Lp.coeFn_zero (E := Euclid3) (pMax q) (volume.restrict Ω)] with x hx
    apply PiLp.ext; intro j
    have h0 : TauCeti.W1p.gradient (((0 : SobolevW1q0Vec Ω hΩ q) j : W1qVec Ω hΩ q)) = 0 := by
      rw [← TauCeti.W1p.gradientL_apply]; exact map_zero _
    rw [WithLp.ofLp_toLp, h0, hx j]; rfl
  unfold gradLpNorm; rw [eLpNorm_congr_ae hae]; simp

private lemma norm_toLp3_le_sum {E : Type*} [NormedAddCommGroup E] (f : Fin 3 → E) :
    ‖WithLp.toLp 2 f‖ ≤ ∑ j : Fin 3, ‖f j‖ := by
  rw [show WithLp.toLp 2 f = ∑ j : Fin 3, WithLp.toLp 2 (Pi.single j (f j)) by
    apply PiLp.ext; intro j; simp [Pi.single_apply]]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma aestronglyMeasurable_toLp3 {μ : Measure Euclid3} {f : Fin 3 → Euclid3 → Euclid3}
    (hf : ∀ j : Fin 3, AEStronglyMeasurable (f j) μ) :
    AEStronglyMeasurable (fun x : Euclid3 ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ f j x)) μ := by
  rw [show (fun x : Euclid3 ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ f j x)) =
      ∑ j : Fin 3, fun x : Euclid3 ↦ WithLp.toLp 2 (Pi.single j (f j x)) by
    ext x j; simp [Pi.single_apply]]
  refine Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦ ?_
  have hcont : Continuous (fun v : Euclid3 ↦ WithLp.toLp 2 (Pi.single j v)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ Euclid3)).comp (continuous_pi fun i ↦ by
      by_cases h : i = j
      · subst h; simp only [Pi.single_eq_same]; exact continuous_id
      · simp only [Pi.single_eq_of_ne h]; exact continuous_const)
  exact hcont.comp_aestronglyMeasurable (hf j)

private lemma eLpNorm_gradMat_le_sum (Ω : Set Euclid3) (hΩ : IsOpen Ω) (q : ℝ)
    (v : SobolevW1q0Vec Ω hΩ q) :
    eLpNorm (fun x : Euclid3 ↦
        WithLp.toLp 2 (fun j : Fin 3 ↦ TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q) x))
      (pMax q) (volume.restrict Ω) ≤
    ∑ j : Fin 3, eLpNorm (TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q))
      (pMax q) (volume.restrict Ω) := by
  have hp1 : 1 ≤ pMax q := ENNReal.one_le_ofReal.mpr (le_max_left 1 q)
  calc eLpNorm (fun x : Euclid3 ↦
          WithLp.toLp 2 (fun j : Fin 3 ↦ TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q) x))
        (pMax q) (volume.restrict Ω)
      ≤ eLpNorm (fun x ↦ ∑ j : Fin 3, ‖TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q) x‖)
          (pMax q) (volume.restrict Ω) :=
        eLpNorm_le_of_norm_le
          (aestronglyMeasurable_toLp3 fun _ ↦ (Lp.memLp _).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ (norm_toLp3_le_sum _).trans_eq
            (Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).symm)
    _ ≤ ∑ j : Fin 3, eLpNorm (fun x ↦ ‖TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q) x‖)
          (pMax q) (volume.restrict Ω) := by
        rw [← Finset.sum_fn]
        exact eLpNorm_sum_le hp1
    _ = ∑ j : Fin 3, eLpNorm (TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q))
          (pMax q) (volume.restrict Ω) :=
        Finset.sum_congr rfl fun j _ ↦
          eLpNorm_norm (TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q))
            (Lp.memLp _).aestronglyMeasurable

private lemma eLpNorm_gradMat_lt_top (Ω : Set Euclid3) (hΩ : IsOpen Ω) (q : ℝ)
    (v : SobolevW1q0Vec Ω hΩ q) :
    eLpNorm (fun x : Euclid3 ↦
        WithLp.toLp 2 (fun j : Fin 3 ↦ TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q) x))
      (pMax q) (volume.restrict Ω) < ⊤ :=
  (eLpNorm_gradMat_le_sum Ω hΩ q v).trans_lt
    (ENNReal.sum_lt_top.mpr fun _j _ ↦ (Lp.memLp _).eLpNorm_lt_top)

/-- Triangle inequality for `gradLpNorm`. -/
theorem gradLpNorm_add_le (Ω : Set Euclid3) (hΩ : IsOpen Ω) (q : ℝ)
    (u v : SobolevW1q0Vec Ω hΩ q) :
    gradLpNorm Ω hΩ q (u + v) ≤ gradLpNorm Ω hΩ q u + gradLpNorm Ω hΩ q v := by
  have hp1 : 1 ≤ pMax q := ENNReal.one_le_ofReal.mpr (le_max_left 1 q)
  let Gu : Euclid3 → PiLp 2 (fun _ : Fin 3 ↦ Euclid3) := fun x ↦
    WithLp.toLp 2 (fun j : Fin 3 ↦ TauCeti.W1p.gradient (u j : W1qVec Ω hΩ q) x)
  let Gv : Euclid3 → PiLp 2 (fun _ : Fin 3 ↦ Euclid3) := fun x ↦
    WithLp.toLp 2 (fun j : Fin 3 ↦ TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q) x)
  let Guv : Euclid3 → PiLp 2 (fun _ : Fin 3 ↦ Euclid3) := fun x ↦
    WithLp.toLp 2 (fun j : Fin 3 ↦ TauCeti.W1p.gradient ((u + v) j : W1qVec Ω hΩ q) x)
  have hfin_u : eLpNorm Gu (pMax q) (volume.restrict Ω) ≠ ⊤ := (eLpNorm_gradMat_lt_top Ω hΩ q u).ne
  have hfin_v : eLpNorm Gv (pMax q) (volume.restrict Ω) ≠ ⊤ := (eLpNorm_gradMat_lt_top Ω hΩ q v).ne
  have hae : Guv =ᵐ[volume.restrict Ω] Gu + Gv := by
    have hcoord : ∀ j : Fin 3,
        (TauCeti.W1p.gradient ((u + v) j : W1qVec Ω hΩ q) : Euclid3 → Euclid3)
          =ᵐ[volume.restrict Ω]
        fun x ↦ TauCeti.W1p.gradient (u j : W1qVec Ω hΩ q) x +
          TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q) x := fun j ↦ by
      have hadd : TauCeti.W1p.gradient ((u + v) j : W1qVec Ω hΩ q) =
          TauCeti.W1p.gradient (u j : W1qVec Ω hΩ q) +
          TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q) := by
        simpa using TauCeti.W1p.gradient_add (u j : W1qVec Ω hΩ q) (v j : W1qVec Ω hΩ q)
      rw [hadd]; exact Lp.coeFn_add _ _
    filter_upwards [ae_all_iff.mpr hcoord] with x hx
    apply PiLp.ext; intro j; exact hx j
  change (eLpNorm Guv (pMax q) (volume.restrict Ω)).toReal ≤
    (eLpNorm Gu (pMax q) (volume.restrict Ω)).toReal +
      (eLpNorm Gv (pMax q) (volume.restrict Ω)).toReal
  rw [eLpNorm_congr_ae hae, ← ENNReal.toReal_add hfin_u hfin_v]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_u, hfin_v⟩) (eLpNorm_add_le hp1)

/-- Each component weak gradient norm is controlled by `gradLpNorm`. -/
theorem norm_gradient_coord_le_gradLpNorm (Ω : Set Euclid3) (hΩ : IsOpen Ω) (q : ℝ)
    (v : SobolevW1q0Vec Ω hΩ q) (j : Fin 3) :
    ‖TauCeti.W1p.gradient (v j : TauCeti.W1p volume (⟨Ω, hΩ⟩ : Opens Euclid3)
      (ENNReal.ofReal (max 1 q)))‖ ≤ gradLpNorm Ω hΩ q v := by
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono (eLpNorm_gradMat_lt_top Ω hΩ q v).ne
    (eLpNorm_le_of_norm_le (Lp.memLp _).aestronglyMeasurable
      (ae_of_all _ fun x ↦ PiLp.norm_apply_le
        (WithLp.toLp 2 (fun i : Fin 3 ↦ TauCeti.W1p.gradient (v i : W1qVec Ω hΩ q) x)) j))

/-- `gradLpNorm` is bounded by the sum of component weak gradient norms. -/
theorem gradLpNorm_le_sum_norm_gradient (Ω : Set Euclid3) (hΩ : IsOpen Ω) (q : ℝ)
    (v : SobolevW1q0Vec Ω hΩ q) :
    gradLpNorm Ω hΩ q v ≤ ∑ j : Fin 3,
      ‖TauCeti.W1p.gradient (v j : TauCeti.W1p volume (⟨Ω, hΩ⟩ : Opens Euclid3)
        (ENNReal.ofReal (max 1 q)))‖ := by
  have hfin : (∑ j : Fin 3, eLpNorm (TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q))
      (pMax q) (volume.restrict Ω)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun _ _ ↦ (Lp.memLp _).eLpNorm_lt_top).ne
  have hsum_eq : (∑ j : Fin 3, eLpNorm (TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q))
      (pMax q) (volume.restrict Ω)).toReal =
      ∑ j : Fin 3, (eLpNorm (TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q))
        (pMax q) (volume.restrict Ω)).toReal :=
    ENNReal.toReal_sum fun _ _ ↦ (Lp.memLp _).eLpNorm_ne_top
  unfold gradLpNorm
  refine (ENNReal.toReal_mono hfin (eLpNorm_gradMat_le_sum Ω hΩ q v)).trans_eq ?_
  rw [hsum_eq]
  exact Finset.sum_congr rfl fun j _ ↦
    (Lp.norm_def (TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q))).symm

/-- Continuity of `gradLpNorm Ω hΩ q`. -/
theorem continuous_gradLpNorm (Ω : Set Euclid3) (hΩ : IsOpen Ω) (q : ℝ) :
    Continuous (gradLpNorm Ω hΩ q) := by
  refine continuous_iff_continuousAt.mpr fun u ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / 3, by linarith, fun {v} hv ↦ ?_⟩
  rw [dist_eq_norm] at hv; rw [Real.dist_eq, abs_lt]
  have hdiff : ∀ a b : SobolevW1q0Vec Ω hΩ q,
      gradLpNorm Ω hΩ q a - gradLpNorm Ω hΩ q b ≤ gradLpNorm Ω hΩ q (a - b) := fun a b ↦ by
    have h2 := gradLpNorm_add_le Ω hΩ q b (a - b); rw [add_sub_cancel] at h2; linarith
  have hbd : ∀ a b : SobolevW1q0Vec Ω hΩ q,
      gradLpNorm Ω hΩ q (a - b) ≤ 3 * ‖a - b‖ := fun a b ↦ by
    calc gradLpNorm Ω hΩ q (a - b)
        ≤ ∑ j : Fin 3, ‖TauCeti.W1p.gradient ((a - b) j : W1qVec Ω hΩ q)‖ :=
          gradLpNorm_le_sum_norm_gradient Ω hΩ q (a - b)
      _ ≤ ∑ _j : Fin 3, ‖a - b‖ := Finset.sum_le_sum fun j _ ↦
            (TauCeti.W1p.norm_gradient_le _).trans (norm_le_pi_norm (a - b) j)
      _ = 3 * ‖a - b‖ := by simp [Nat.cast_ofNat]
  have h1 := hdiff v u; have h2 := hdiff u v; have h3 := hbd v u
  have h4 : gradLpNorm Ω hΩ q (u - v) ≤ 3 * ‖v - u‖ := by
    simpa only [norm_sub_rev] using hbd u v
  constructor <;> linarith

/-- The set of admissible Bogovskii constants $C > 0$ on $(\Omega, q)$: there exists a linear
operator $\mathrm{Bog} : L^q_0(\Omega) \to W^{1,q}_0(\Omega; \mathbb{R}^3)$ with
$\mathrm{div}(\mathrm{Bog}\,f) = f$ and
$\|\nabla(\mathrm{Bog}\,f)\|_{L^q(\Omega)} \le C \|f\|_{L^q(\Omega)}$ for every
$f \in L^q_0(\Omega)$. -/
@[expose]
def bogovskiiAdmissibleSet (Ω : Set Euclid3) (hΩ : IsOpen Ω) (q : ℝ) : Set ℝ :=
  {C : ℝ | 0 < C ∧
    ∃ Bog : lqZeroMeanSubmodule Ω q →ₗ[ℝ] SobolevW1q0Vec Ω hΩ q,
      ∀ f : lqZeroMeanSubmodule Ω q,
        sobolevW1qDiv0L Ω hΩ q (Bog f) = (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)) ∧
          gradLpNorm Ω hΩ q (Bog f) ≤
            C * ‖(f : Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω))‖}

/-- The canonical Bogovskii constant $C_{\mathrm{Bog}}(\Omega, q) := 2 \inf
\mathrm{bogovskiiAdmissibleSet}(\Omega, q)$. -/
@[expose]
def bogovskiiConstant (Ω : Set Euclid3) (hΩ : IsOpen Ω) (q : ℝ) : ℝ :=
  2 * sInf (bogovskiiAdmissibleSet Ω hΩ q)

/-- Definitional unfolding lemma for `bogovskiiConstant`. -/
theorem bogovskiiConstant_def (Ω : Set Euclid3) (hΩ : IsOpen Ω) (q : ℝ) :
    bogovskiiConstant Ω hΩ q = 2 * sInf (bogovskiiAdmissibleSet Ω hΩ q) :=
  rfl

end Definitions

/-! ### Section 2: Universal $1/3$ Lower Bound on Admissible Bogovskii Constants -/

section LowerBound

/-- Every admissible Bogovskii constant $C \in \mathcal{A}_{\mathrm{Bog}}(\Omega, q)$ on a
nonempty bounded open set $\Omega \subset \mathbb{R}^3$ ($1 < q < \infty$) satisfies
$C \ge 1/3$. -/
theorem one_third_le_of_mem_bogovskiiAdmissibleSet {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (hbdd : IsBounded Ω) (hne : Ω.Nonempty) {q : ℝ} (hq : 1 < q) {C : ℝ}
    (hC : C ∈ bogovskiiAdmissibleSet Ω hΩ q) :
    1 / 3 ≤ C := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  let b : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hb_ts : tsupport (b.normed volume) ⊆ Ω := by
    rw [b.tsupport_normed_eq]
    exact (closedBall_subset_ball (by linarith : r / 2 < r)).trans hball
  let φ : 𝓓(op Ω hΩ, ℝ) :=
    ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, hb_ts⟩
  let e₀ : Euclid3 := EuclideanSpace.single (0 : Fin 3) 1
  let ψ : 𝓓(op Ω hΩ, ℝ) := TestFunction.lineDerivCLM ℝ e₀ φ
  let p : ENNReal := ENNReal.ofReal q
  let f : Lp ℝ p (volume.restrict Ω) := tfLp Ω hΩ p ψ
  have hf_mem : f ∈ lqZeroMeanSubmodule Ω q := by
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using volume_lt_top_of_isBounded hbdd⟩
    refine ⟨(Lp.memLp f).integrable (ENNReal.one_le_ofReal.mpr hq.le), ?_⟩
    rw [← integral_indicator hΩ.measurableSet]
    have hae : Ω.indicator (f : Euclid3 → ℝ) =ᵐ[volume] (ψ : Euclid3 → ℝ) := by
      filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp
        (TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := op Ω hΩ) p ψ)] with x hx
      by_cases hxΩ : x ∈ Ω
      · rw [indicator_of_mem hxΩ, hx hxΩ]
      · simp [indicator_of_notMem hxΩ,
          image_eq_zero_of_notMem_tsupport fun hm ↦ hxΩ (ψ.tsupport_subset hm)]
    rw [integral_congr_ae hae]
    have hψ_eq : (ψ : Euclid3 → ℝ) = fun x ↦ fderiv ℝ (φ : Euclid3 → ℝ) x e₀ := by
      ext x
      rw [TestFunction.lineDerivCLM_apply_of_le le_top]
      exact (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
    rw [hψ_eq]
    exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      (φ.contDiff.of_le (by simp)) φ.hasCompactSupport e₀
  have hf_ne_zero : f ≠ 0 := by
    intro hf0
    have hzeroTest : tfLp Ω hΩ p (0 : 𝓓(op Ω hΩ, ℝ)) = 0 := by
      apply Lp.ext
      exact Filter.EventuallyEq.trans
        (TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := op Ω hΩ) p (0 : 𝓓(op Ω hΩ, ℝ)))
        (Lp.coeFn_zero ℝ p (volume.restrict Ω)).symm
    have hψ0 : ψ = 0 := TauCeti.testFunctionLp_injective p (hf0.trans hzeroTest.symm)
    have hderiv0 : ∀ t : ℝ, deriv (fun s : ℝ ↦ (φ : Euclid3 → ℝ) (x₀ + s • e₀)) t = 0 := fun t ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • e₀) e₀ t := by
        simpa using ((hasDerivAt_id t).smul_const e₀).const_add x₀
      have hcomp := (φ.contDiff.differentiable (by simp) (x₀ + t • e₀)).hasFDerivAt.comp_hasDerivAt
        t hline
      change deriv ((φ : Euclid3 → ℝ) ∘ fun s : ℝ ↦ x₀ + s • e₀) t = 0
      rw [hcomp.deriv, ← (φ.contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv]
      have hψ0_pt : (ψ : Euclid3 → ℝ) (x₀ + t • e₀) = 0 := by rw [hψ0]; rfl
      dsimp only [ψ] at hψ0_pt
      rwa [TestFunction.lineDerivCLM_apply_of_le le_top] at hψ0_pt
    obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isBounded.subset_ball (0 : Euclid3)
    have hconst := is_const_of_deriv_eq_zero
      (fun s ↦ (φ.contDiff.differentiable (by simp) _).comp s
        (((hasDerivAt_id s).smul_const e₀).const_add x₀).differentiableAt)
      hderiv0 (‖x₀‖ + R₀ + 1) 0
    simp only [Function.comp_apply, id_eq, zero_smul, add_zero] at hconst
    have hx₀_pos : 0 < b.normed volume x₀ := by
      rw [b.normed_def]
      exact div_pos (b.pos_of_mem_ball (mem_ball_self (by positivity))) b.integral_pos
    have hfar : (φ : Euclid3 → ℝ) (x₀ + (‖x₀‖ + R₀ + 1) • e₀) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      have hb := mem_ball_zero_iff.mp (hR₀ hm)
      have hR₀_pos : 0 < R₀ := lt_of_le_of_lt (norm_nonneg x₀)
        (mem_ball_zero_iff.mp (hR₀ (subset_tsupport _ (ne_of_gt hx₀_pos))))
      have htri : (‖x₀‖ + R₀ + 1) * ‖e₀‖ ≤ ‖x₀ + (‖x₀‖ + R₀ + 1) • e₀‖ + ‖x₀‖ := by
        calc (‖x₀‖ + R₀ + 1) * ‖e₀‖
            = ‖(‖x₀‖ + R₀ + 1) • e₀‖ := by
                rw [norm_smul, Real.norm_of_nonneg (by linarith [norm_nonneg x₀])]
          _ = ‖(x₀ + (‖x₀‖ + R₀ + 1) • e₀) - x₀‖ := by congr 1; abel
          _ ≤ ‖x₀ + (‖x₀‖ + R₀ + 1) • e₀‖ + ‖x₀‖ := norm_sub_le _ _
      have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
      rw [he₀_norm, mul_one] at htri
      linarith [norm_nonneg x₀]
    rw [hfar] at hconst
    change 0 = b.normed volume x₀ at hconst
    linarith
  obtain ⟨Bog, hBog⟩ := hC.2
  let v : SobolevW1q0Vec Ω hΩ q := Bog ⟨f, hf_mem⟩
  obtain ⟨hv_div, hv_grad⟩ := hBog ⟨f, hf_mem⟩
  change sobolevW1qDiv0L Ω hΩ q v = f at hv_div
  have hf_le : ‖f‖ ≤ 3 * gradLpNorm Ω hΩ q v := by
    rw [← hv_div]
    have hp_eq : ENNReal.ofReal (max 1 q) = ENNReal.ofReal q := by rw [max_eq_right hq.le]
    have hdiv_eq : sobolevW1qDiv0L Ω hΩ q v =
        castLpOfEq (by dsimp [pMax]; exact hp_eq) (w1p0VecDivCLM hΩ (pMax q) v) := by
      simp [sobolevW1qDiv0L, hq.le]
    conv_lhs =>
      rw [hdiv_eq, Lp.norm_def,
        eLpNorm_congr_ae (castLpOfEq_apply_ae (by dsimp [pMax]; exact hp_eq) _), ← hp_eq]
    rw [← Lp.norm_def]
    have hsum_le : ‖w1p0VecDivCLM hΩ (pMax q) v‖ ≤
        ∑ j : Fin 3, ‖TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q)‖ := by
      let term : Fin 3 → Lp ℝ (pMax q) (volume.restrict Ω) := fun j ↦
        ((innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).compLpL
          (pMax q) (volume.restrict Ω))
          (TauCeti.W1p.gradientL (v j : W1qVec Ω hΩ q))
      rw [show w1p0VecDivCLM hΩ (pMax q) v = ∑ j : Fin 3, term j from rfl]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ Lp.norm_le_norm_of_ae_le ?_)
      filter_upwards [(innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).coeFn_compLpL
        (μ := volume.restrict Ω) (TauCeti.W1p.gradientL (v j : W1qVec Ω hΩ q))] with x hx
      dsimp only [term]
      rw [hx, innerSL_apply_apply, real_inner_comm, EuclideanSpace.inner_single_right, one_mul,
        TauCeti.W1p.gradientL_apply]
      exact PiLp.norm_apply_le _ j
    calc ‖w1p0VecDivCLM hΩ (pMax q) v‖
        ≤ ∑ j : Fin 3, ‖TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q)‖ := hsum_le
      _ ≤ ∑ _j : Fin 3, gradLpNorm Ω hΩ q v :=
          Finset.sum_le_sum fun j _ ↦ norm_gradient_coord_le_gradLpNorm Ω hΩ q v j
      _ = 3 * gradLpNorm Ω hΩ q v := by simp [Nat.cast_ofNat]
  have h1 : 1 * ‖f‖ ≤ (3 * C) * ‖f‖ := by
    calc 1 * ‖f‖ = ‖f‖ := one_mul _
      _ ≤ 3 * gradLpNorm Ω hΩ q v := hf_le
      _ ≤ 3 * (C * ‖f‖) := mul_le_mul_of_nonneg_left hv_grad (by norm_num)
      _ = (3 * C) * ‖f‖ := by ring
  linarith [le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hf_ne_zero)]

end LowerBound

/-! ### Section 3: Exact Dilation Invariance of the Bogovskii Constant -/

section DilationInvariance

private def smulCLE {R : ℝ} (hR : 0 < R) : Euclid3 ≃L[ℝ] Euclid3 where
  toFun x := R • x
  invFun x := R⁻¹ • x
  left_inv x := inv_smul_smul₀ hR.ne' x
  right_inv x := smul_inv_smul₀ hR.ne' x
  map_add' x y := smul_add R x y
  map_smul' c x := smul_comm R c x
  continuous_toFun := continuous_const_smul R
  continuous_invFun := continuous_const_smul R⁻¹

private lemma det_smulCLE {R : ℝ} (hR : 0 < R) :
    LinearMap.det ((smulCLE hR : Euclid3 ≃L[ℝ] Euclid3) : Euclid3 →ₗ[ℝ] Euclid3) = R ^ 3 := by
  have heq : ((smulCLE hR : Euclid3 ≃L[ℝ] Euclid3) : Euclid3 →ₗ[ℝ] Euclid3) =
      R • LinearMap.id := by ext x; rfl
  rw [heq, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace,
    Fintype.card_fin]

private lemma smulCLE_preimage_image (Ω : Set Euclid3) {R : ℝ} (hR : 0 < R) :
    smulCLE hR ⁻¹' ((fun x ↦ R • x) '' Ω) = Ω := by
  ext x
  simp only [mem_preimage, smulCLE, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, mem_image]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ (smul_right_inj hR.ne').mp hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

private lemma smulCLE_map_restrict_eq (Ω : Set Euclid3) {R : ℝ} (hR : 0 < R) :
    Measure.map (smulCLE hR) (volume.restrict Ω) =
      ENNReal.ofReal (R⁻¹ ^ 3) • volume.restrict ((fun x ↦ R • x) '' Ω) := by
  let e : Euclid3 ≃L[ℝ] Euclid3 := smulCLE hR
  have hmap_vol : Measure.map e volume = ENNReal.ofReal (R⁻¹ ^ 3) • volume := by
    have h1 := Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      (f := (e : Euclid3 →ₗ[ℝ] Euclid3)) (by rw [det_smulCLE hR]; positivity)
    rw [det_smulCLE hR, abs_of_pos (by positivity), ← inv_pow] at h1
    exact h1
  conv_lhs => rw [← smulCLE_preimage_image Ω hR]
  have hres := e.toHomeomorph.measurableEmbedding.restrict_map
    (μ := volume) ((fun x ↦ R • x) '' Ω)
  simp only [ContinuousLinearEquiv.coe_toHomeomorph] at hres
  change Measure.map e (volume.restrict (e ⁻¹' ((fun x ↦ R • x) '' Ω))) = _
  rw [← hres, hmap_vol, Measure.restrict_smul]

private lemma smulCLE_map_restrict_ac (Ω : Set Euclid3) {R : ℝ} (hR : 0 < R) :
    Measure.map (smulCLE hR) (volume.restrict Ω) ≪ volume.restrict ((fun x ↦ R • x) '' Ω) := by
  rw [smulCLE_map_restrict_eq Ω hR]
  exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _

private lemma eLpNorm_smul_comp_smulCLE_toReal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Ω : Set Euclid3) (g : Euclid3 → E) {c R q : ℝ}
    (hc : 0 < c) (hR : 0 < R) (hq : 0 < q) :
    (eLpNorm (fun x : Euclid3 ↦ c • g (smulCLE hR x))
      (ENNReal.ofReal q) (volume.restrict Ω)).toReal =
      c * R ^ (-(3 / q)) *
        (eLpNorm g (ENNReal.ofReal q) (volume.restrict ((fun x ↦ R • x) '' Ω))).toReal := by
  let p : ENNReal := ENNReal.ofReal q
  have hcomp := Measure.eLpNorm_comp_continuousLinearEquiv_restrict_preimage
    volume g (smulCLE hR) p (s := (fun x ↦ R • x) '' Ω)
  rw [smulCLE_preimage_image Ω hR] at hcomp
  change (eLpNorm (c • fun x : Euclid3 ↦ g (smulCLE hR x)) p (volume.restrict Ω)).toReal = _
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos hc]
  change (ENNReal.ofReal c * eLpNorm (g ∘ smulCLE hR) p (volume.restrict Ω)).toReal = _
  rw [hcomp, det_smulCLE hR, abs_of_pos (by positivity), one_div, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hq.le, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc.le, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (R ^ 3)⁻¹),
    Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hR.le,
    ← Real.rpow_neg hR.le, ← mul_assoc]
  congr 2

private lemma dilate_preimage_eq (Ω : Set Euclid3) {R : ℝ} (hR : 0 < R) :
    smulCLE (inv_pos.mpr hR) ⁻¹' Ω = (fun x ↦ R • x) '' Ω := by
  ext y
  simp only [mem_preimage, smulCLE, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, mem_image]
  exact ⟨fun hy ↦ ⟨R⁻¹ • y, hy, smul_inv_smul₀ hR.ne' y⟩,
    fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, inv_smul_smul₀ hR.ne']; exact hx⟩

private lemma dilatePullback_memLp {Ω : Set Euclid3} {R q : ℝ} (hR : 0 < R) (_hq : 1 < q)
    (f : lqZeroMeanSubmodule ((fun x ↦ R • x) '' Ω) q) :
    MemLp (fun x : Euclid3 ↦ R * (f : Euclid3 → ℝ) (smulCLE hR x))
      (ENNReal.ofReal q) (volume.restrict Ω) := by
  let RΩ : Set Euclid3 := (fun x ↦ R • x) '' Ω
  let e : Euclid3 ≃L[ℝ] Euclid3 := smulCLE hR
  let p : ENNReal := ENNReal.ofReal q
  have hft_aesm : AEStronglyMeasurable (fun x : Euclid3 ↦ R * (f : Euclid3 → ℝ) (e x))
      (volume.restrict Ω) :=
    ((Lp.memLp f.1).aestronglyMeasurable.comp_aemeasurable_of_map_absolutelyContinuous
      e.toHomeomorph.measurable.aemeasurable (smulCLE_map_restrict_ac Ω hR)).const_mul R
  have hft_lt :
      eLpNorm (fun x : Euclid3 ↦ R * (f : Euclid3 → ℝ) (e x)) p (volume.restrict Ω) < ⊤ :=
    lt_top_iff_ne_top.mpr (by
      have hcomp := Measure.eLpNorm_comp_continuousLinearEquiv_restrict_preimage
        volume (f : Euclid3 → ℝ) e p (s := RΩ)
      rw [smulCLE_preimage_image Ω hR] at hcomp
      change eLpNorm (R • fun x : Euclid3 ↦ (f : Euclid3 → ℝ) (e x)) p (volume.restrict Ω) ≠ ⊤
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos hR]
      change ENNReal.ofReal R * eLpNorm ((f : Euclid3 → ℝ) ∘ e) p (volume.restrict Ω) ≠ ⊤
      rw [hcomp]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
        (Lp.memLp f.1).eLpNorm_ne_top))
  unfold MemLp
  exact hft_lt

private lemma dilatePullback_mem_lqZero {Ω : Set Euclid3} {R q : ℝ} (hR : 0 < R) (hq : 1 < q)
    (f : lqZeroMeanSubmodule ((fun x ↦ R • x) '' Ω) q) :
    (dilatePullback_memLp hR hq f).toLp _ ∈ lqZeroMeanSubmodule Ω q := by
  let RΩ : Set Euclid3 := (fun x ↦ R • x) '' Ω
  let e : Euclid3 ≃L[ℝ] Euclid3 := smulCLE hR
  have hft_ae := MemLp.coeFn_toLp (dilatePullback_memLp hR hq f)
  have hmeas_e : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hint_map : Integrable (f : Euclid3 → ℝ) (Measure.map e (volume.restrict Ω)) := by
    rw [smulCLE_map_restrict_eq Ω hR]; exact f.2.1.smul_measure ENNReal.ofReal_ne_top
  refine ⟨((hmeas_e.integrable_map_iff.mp hint_map).const_mul R).congr hft_ae.symm, ?_⟩
  rw [integral_congr_ae hft_ae, integral_const_mul]
  have hint_comp : ∫ x in Ω, (f : Euclid3 → ℝ) (e x) =
      R⁻¹ ^ 3 * ∫ y in RΩ, (f : Euclid3 → ℝ) y := by
    have h1 := hmeas_e.integral_map (μ := volume.restrict Ω)
      (fun y : Euclid3 ↦ (f : Euclid3 → ℝ) y)
    rw [smulCLE_map_restrict_eq Ω hR, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at h1
    exact h1.symm
  rw [hint_comp, f.2.2, mul_zero, mul_zero]

private def dilatePullback (Ω : Set Euclid3) {R q : ℝ} (hR : 0 < R) (hq : 1 < q) :
    lqZeroMeanSubmodule ((fun x ↦ R • x) '' Ω) q →ₗ[ℝ] lqZeroMeanSubmodule Ω q where
  toFun f := ⟨(dilatePullback_memLp hR hq f).toLp _, dilatePullback_mem_lqZero hR hq f⟩
  map_add' f₁ f₂ := by
    let RΩ : Set Euclid3 := (fun x ↦ R • x) '' Ω
    let e : Euclid3 ≃L[ℝ] Euclid3 := smulCLE hR
    let p : ENNReal := ENNReal.ofReal q
    apply Subtype.ext
    change (dilatePullback_memLp hR hq (f₁ + f₂)).toLp _ =
      (dilatePullback_memLp hR hq f₁).toLp _ + (dilatePullback_memLp hR hq f₂).toLp _
    apply Lp.ext
    have hae_comp := ae_comp_of_map_absolutelyContinuous
      e.toHomeomorph.measurable.aemeasurable (smulCLE_map_restrict_ac Ω hR)
      (Lp.coeFn_add (f₁ : Lp ℝ p (volume.restrict RΩ)) (f₂ : Lp ℝ p (volume.restrict RΩ)))
    filter_upwards [(dilatePullback_memLp hR hq (f₁ + f₂)).coeFn_toLp,
      Lp.coeFn_add ((dilatePullback_memLp hR hq f₁).toLp _)
        ((dilatePullback_memLp hR hq f₂).toLp _),
      (dilatePullback_memLp hR hq f₁).coeFn_toLp,
      (dilatePullback_memLp hR hq f₂).coeFn_toLp, hae_comp] with x hL hadd h1 h2 hfc
    rw [hL, hadd, Pi.add_apply, h1, h2]
    have hfc' : (((f₁ + f₂ : lqZeroMeanSubmodule RΩ q) : Lp ℝ p (volume.restrict RΩ)) :
        Euclid3 → ℝ) (smulCLE hR x) =
        (f₁ : Euclid3 → ℝ) (smulCLE hR x) + (f₂ : Euclid3 → ℝ) (smulCLE hR x) := hfc
    change R * (((f₁ + f₂ : lqZeroMeanSubmodule RΩ q) : Lp ℝ p (volume.restrict RΩ)) :
      Euclid3 → ℝ) (smulCLE hR x) = _
    rw [hfc']; ring
  map_smul' c f := by
    let RΩ : Set Euclid3 := (fun x ↦ R • x) '' Ω
    let e : Euclid3 ≃L[ℝ] Euclid3 := smulCLE hR
    let p : ENNReal := ENNReal.ofReal q
    apply Subtype.ext
    change (dilatePullback_memLp hR hq (c • f)).toLp _ =
      c • (dilatePullback_memLp hR hq f).toLp _
    apply Lp.ext
    have hae_comp := ae_comp_of_map_absolutelyContinuous
      e.toHomeomorph.measurable.aemeasurable (smulCLE_map_restrict_ac Ω hR)
      (Lp.coeFn_smul c (f : Lp ℝ p (volume.restrict RΩ)))
    filter_upwards [(dilatePullback_memLp hR hq (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((dilatePullback_memLp hR hq f).toLp _),
      (dilatePullback_memLp hR hq f).coeFn_toLp, hae_comp] with x hL hsm h1 hfc
    rw [hL, hsm, Pi.smul_apply, h1]
    have hfc' : (((c • f : lqZeroMeanSubmodule RΩ q) : Lp ℝ p (volume.restrict RΩ)) :
        Euclid3 → ℝ) (smulCLE hR x) =
        c * (f : Euclid3 → ℝ) (smulCLE hR x) := hfc
    change R * (((c • f : lqZeroMeanSubmodule RΩ q) : Lp ℝ p (volume.restrict RΩ)) :
      Euclid3 → ℝ) (smulCLE hR x) = _
    rw [hfc', smul_eq_mul]; ring

private lemma dilatePullback_apply_ae {Ω : Set Euclid3} {R q : ℝ} (hR : 0 < R) (hq : 1 < q)
    (f : lqZeroMeanSubmodule ((fun x ↦ R • x) '' Ω) q) :
    ((dilatePullback Ω hR hq f : lqZeroMeanSubmodule Ω q) : Euclid3 → ℝ)
      =ᵐ[volume.restrict Ω] fun x ↦ R * (f : Euclid3 → ℝ) (smulCLE hR x) :=
  MemLp.coeFn_toLp (dilatePullback_memLp hR hq f)

private def dilateCompCLM (Ω : Set Euclid3) (hΩ : IsOpen Ω) {R : ℝ} (hR : 0 < R) (q : ℝ)
    (hRΩ : IsOpen ((fun x ↦ R • x) '' Ω)) :
    W1qVec Ω hΩ q →L[ℝ] W1qVec ((fun x ↦ R • x) '' Ω) hRΩ q :=
  let RΩ : Set Euclid3 := (fun x ↦ R • x) '' Ω
  let einv : Euclid3 ≃L[ℝ] Euclid3 := smulCLE (inv_pos.mpr hR)
  have hpre_RΩ : einv ⁻¹' Ω = RΩ := dilate_preimage_eq Ω hR
  have hΦ_diff : DifferentiableOn ℝ einv (op RΩ hRΩ) := einv.differentiable.differentiableOn
  have hΦ_inj : InjOn einv (op RΩ hRΩ) := einv.injective.injOn
  have hΦ_maps : MapsTo einv (op RΩ hRΩ) (op Ω hΩ) := fun y hy ↦ by
    change y ∈ einv ⁻¹' Ω; rw [hpre_RΩ]; exact hy
  have hΦ_lip : ∀ y ∈ ((op RΩ hRΩ : Opens Euclid3) : Set Euclid3),
      ‖fderiv ℝ einv y‖ ≤ R⁻¹ := fun y _ ↦ by
    rw [einv.fderiv]
    have heq : (einv : Euclid3 →L[ℝ] Euclid3) = R⁻¹ • ContinuousLinearMap.id ℝ Euclid3 := by
      ext z; rfl
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      ContinuousLinearMap.norm_id, mul_one]
  have hΦ_det : ∀ y ∈ ((op RΩ hRΩ : Opens Euclid3) : Set Euclid3),
      R⁻¹ ^ 3 ≤ |(fderiv ℝ einv y).det| := fun y _ ↦ by
    rw [einv.fderiv]
    have hdet := det_smulCLE (inv_pos.mpr hR)
    change R⁻¹ ^ 3 ≤ |LinearMap.det ((einv : Euclid3 ≃L[ℝ] Euclid3) : Euclid3 →ₗ[ℝ] Euclid3)|
    rw [hdet, abs_of_pos (by positivity)]
  TauCeti.W1p.compL einv (ENNReal.ofReal_ne_top : pMax q ≠ ⊤)
    hΦ_diff hΦ_inj hΦ_maps hΦ_lip (by positivity : 0 < R⁻¹ ^ 3) hΦ_det

private def dilatePushforward (Ω : Set Euclid3) (hΩ : IsOpen Ω) {R : ℝ} (hR : 0 < R) (q : ℝ)
    (hRΩ : IsOpen ((fun x ↦ R • x) '' Ω)) :
    SobolevW1q0Vec Ω hΩ q →ₗ[ℝ] SobolevW1q0Vec ((fun x ↦ R • x) '' Ω) hRΩ q where
  toFun w j :=
    let RΩ : Set Euclid3 := (fun x ↦ R • x) '' Ω
    let einv : Euclid3 ≃L[ℝ] Euclid3 := smulCLE (inv_pos.mpr hR)
    have hpre_RΩ : einv ⁻¹' Ω = RΩ := dilate_preimage_eq Ω hR
    have hΦ_diff : DifferentiableOn ℝ einv (op RΩ hRΩ) := einv.differentiable.differentiableOn
    have hΦ_inj : InjOn einv (op RΩ hRΩ) := einv.injective.injOn
    have hΦ_maps : MapsTo einv (op RΩ hRΩ) (op Ω hΩ) := fun y hy ↦ by
      change y ∈ einv ⁻¹' Ω; rw [hpre_RΩ]; exact hy
    have hΦ_lip : ∀ y ∈ ((op RΩ hRΩ : Opens Euclid3) : Set Euclid3),
        ‖fderiv ℝ einv y‖ ≤ R⁻¹ := fun y _ ↦ by
      rw [einv.fderiv]
      have heq : (einv : Euclid3 →L[ℝ] Euclid3) = R⁻¹ • ContinuousLinearMap.id ℝ Euclid3 := by
        ext z; rfl
      rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
        ContinuousLinearMap.norm_id, mul_one]
    have hΦ_det : ∀ y ∈ ((op RΩ hRΩ : Opens Euclid3) : Set Euclid3),
        R⁻¹ ^ 3 ≤ |(fderiv ℝ einv y).det| := fun y _ ↦ by
      rw [einv.fderiv]
      have hdet := det_smulCLE (inv_pos.mpr hR)
      change R⁻¹ ^ 3 ≤ |LinearMap.det ((einv : Euclid3 ≃L[ℝ] Euclid3) : Euclid3 →ₗ[ℝ] Euclid3)|
      rw [hdet, abs_of_pos (by positivity)]
    ⟨dilateCompCLM Ω hΩ hR q hRΩ (w j : W1qVec Ω hΩ q),
      TauCeti.W1p.compL_mem_w1p0Submodule einv (ENNReal.ofReal_ne_top : pMax q ≠ ⊤)
        hΦ_diff hΦ_inj hΦ_maps hΦ_lip (by positivity) hΦ_det
        einv.toHomeomorph.isProperMap hpre_RΩ.symm (w j).2⟩
  map_add' w₁ w₂ := by
    funext j; apply Subtype.ext
    exact (dilateCompCLM Ω hΩ hR q hRΩ).map_add (w₁ j : W1qVec Ω hΩ q) (w₂ j : W1qVec Ω hΩ q)
  map_smul' c w := by
    funext j; apply Subtype.ext
    exact (dilateCompCLM Ω hΩ hR q hRΩ).map_smul c (w j : W1qVec Ω hΩ q)

private lemma dilatePushforward_gradient_ae (Ω : Set Euclid3) (hΩ : IsOpen Ω)
    {R : ℝ} (hR : 0 < R) (q : ℝ) (hRΩ : IsOpen ((fun x ↦ R • x) '' Ω))
    (w : SobolevW1q0Vec Ω hΩ q) (j : Fin 3) :
    ∀ᵐ y ∂volume.restrict ((fun x ↦ R • x) '' Ω),
      TauCeti.W1p.gradient (dilatePushforward Ω hΩ hR q hRΩ w j :
          W1qVec ((fun x ↦ R • x) '' Ω) hRΩ q) y =
        R⁻¹ • TauCeti.W1p.gradient (w j : W1qVec Ω hΩ q) (smulCLE (inv_pos.mpr hR) y) := by
  let RΩ : Set Euclid3 := (fun x ↦ R • x) '' Ω
  let einv : Euclid3 ≃L[ℝ] Euclid3 := smulCLE (inv_pos.mpr hR)
  have hpre_RΩ : einv ⁻¹' Ω = RΩ := dilate_preimage_eq Ω hR
  have hΦ_diff : DifferentiableOn ℝ einv (op RΩ hRΩ) := einv.differentiable.differentiableOn
  have hΦ_inj : InjOn einv (op RΩ hRΩ) := einv.injective.injOn
  have hΦ_maps : MapsTo einv (op RΩ hRΩ) (op Ω hΩ) := fun y hy ↦ by
    change y ∈ einv ⁻¹' Ω; rw [hpre_RΩ]; exact hy
  have hΦ_lip : ∀ y ∈ ((op RΩ hRΩ : Opens Euclid3) : Set Euclid3),
      ‖fderiv ℝ einv y‖ ≤ R⁻¹ := fun y _ ↦ by
    rw [einv.fderiv]
    have heq : (einv : Euclid3 →L[ℝ] Euclid3) = R⁻¹ • ContinuousLinearMap.id ℝ Euclid3 := by
      ext z; rfl
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      ContinuousLinearMap.norm_id, mul_one]
  have hΦ_det : ∀ y ∈ ((op RΩ hRΩ : Opens Euclid3) : Set Euclid3),
      R⁻¹ ^ 3 ≤ |(fderiv ℝ einv y).det| := fun y _ ↦ by
    rw [einv.fderiv]
    have hdet := det_smulCLE (inv_pos.mpr hR)
    change R⁻¹ ^ 3 ≤ |LinearMap.det ((einv : Euclid3 ≃L[ℝ] Euclid3) : Euclid3 →ₗ[ℝ] Euclid3)|
    rw [hdet, abs_of_pos (by positivity)]
  have hadj : ((einv : Euclid3 →L[ℝ] Euclid3).adjoint) =
      R⁻¹ • ContinuousLinearMap.id ℝ Euclid3 := by
    apply ContinuousLinearMap.ext; intro z; apply ext_inner_right ℝ; intro u
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [einv, smulCLE, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_mk,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, smul_apply,
      ContinuousLinearMap.id_apply, inner_smul_right, inner_smul_left, conj_trivial]
  filter_upwards [TauCeti.W1p.gradient_compL_ae einv (ENNReal.ofReal_ne_top : pMax q ≠ ⊤)
    hΦ_diff hΦ_inj hΦ_maps hΦ_lip (by positivity) hΦ_det (w j : W1qVec Ω hΩ q)] with y hy
  have hcomp_eq : (dilatePushforward Ω hΩ hR q hRΩ w j : W1qVec RΩ hRΩ q) =
      TauCeti.W1p.compL einv (ENNReal.ofReal_ne_top : pMax q ≠ ⊤)
        hΦ_diff hΦ_inj hΦ_maps hΦ_lip (by positivity : 0 < R⁻¹ ^ 3) hΦ_det
        (w j : W1qVec Ω hΩ q) := rfl
  rw [hcomp_eq, hy, einv.fderiv, hadj]; rfl

private lemma bogovskiiAdmissibleSet_subset_dilate {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {R : ℝ} (hR : 0 < R) {q : ℝ} (hq : 1 < q) (hRΩ : IsOpen ((fun x ↦ R • x) '' Ω)) :
    bogovskiiAdmissibleSet Ω hΩ q ⊆ bogovskiiAdmissibleSet ((fun x ↦ R • x) '' Ω) hRΩ q := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  intro C hC
  obtain ⟨BogΩ, hBogΩ⟩ := hC.2
  let RΩ : Set Euclid3 := (fun x ↦ R • x) '' Ω
  let e : Euclid3 ≃L[ℝ] Euclid3 := smulCLE hR
  let einv : Euclid3 ≃L[ℝ] Euclid3 := smulCLE (inv_pos.mpr hR)
  let p : ENNReal := ENNReal.ofReal q
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hp_max_eq : pMax q = p := by dsimp [pMax, p]; rw [max_eq_right hq.le]
  have hdom : (fun x : Euclid3 ↦ R⁻¹ • x) '' RΩ = Ω := by
    ext z; simp only [RΩ, mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ (inv_smul_smul₀ hR.ne' x ▸ hxz) ▸ hx,
      fun hz ↦ ⟨z, hz, inv_smul_smul₀ hR.ne' z⟩⟩
  have hmap_ac : Measure.map einv (volume.restrict RΩ) ≪ volume.restrict Ω := by
    have h1 := smulCLE_map_restrict_ac RΩ (inv_pos.mpr hR); rwa [hdom] at h1
  refine ⟨hC.1, (dilatePushforward Ω hΩ hR q hRΩ).comp (BogΩ.comp (dilatePullback Ω hR hq)),
    fun f ↦ ?_⟩
  let ftilde : lqZeroMeanSubmodule Ω q := dilatePullback Ω hR hq f
  let vtilde : SobolevW1q0Vec Ω hΩ q := BogΩ ftilde
  let v : SobolevW1q0Vec RΩ hRΩ q := dilatePushforward Ω hΩ hR q hRΩ vtilde
  have hft_ae := dilatePullback_apply_ae hR hq f
  obtain ⟨hvtilde_div, hvtilde_grad⟩ := hBogΩ ftilde
  change sobolevW1qDiv0L Ω hΩ q vtilde = (ftilde : Lp ℝ p (volume.restrict Ω)) at hvtilde_div
  change gradLpNorm Ω hΩ q vtilde ≤ C * ‖(ftilde : Lp ℝ p (volume.restrict Ω))‖ at hvtilde_grad
  change sobolevW1qDiv0L RΩ hRΩ q v = (f : Lp ℝ p (volume.restrict RΩ)) ∧
    gradLpNorm RΩ hRΩ q v ≤ C * ‖(f : Lp ℝ p (volume.restrict RΩ))‖
  refine ⟨?_, ?_⟩
  · apply Lp.ext
    have hpull_div : ∀ᵐ y ∂volume.restrict RΩ,
        (sobolevW1qDiv0L Ω hΩ q vtilde : Euclid3 → ℝ) (einv y) =
          (ftilde : Euclid3 → ℝ) (einv y) := by
      have hdiv_ae : (sobolevW1qDiv0L Ω hΩ q vtilde : Euclid3 → ℝ) =ᵐ[volume.restrict Ω]
          (ftilde : Euclid3 → ℝ) := by rw [hvtilde_div]
      exact ae_comp_of_map_absolutelyContinuous einv.toHomeomorph.measurable.aemeasurable
        hmap_ac hdiv_ae
    have hpull_ft : ∀ᵐ y ∂volume.restrict RΩ,
        (ftilde : Euclid3 → ℝ) (einv y) = R * (f : Euclid3 → ℝ) y := by
      filter_upwards [ae_comp_of_map_absolutelyContinuous einv.toHomeomorph.measurable.aemeasurable
        hmap_ac hft_ae] with y hy
      exact hy.trans (congrArg (fun z ↦ R * (f : Euclid3 → ℝ) z) (smul_inv_smul₀ hR.ne' y))
    have hgrad_chain : ∀ j : Fin 3, ∀ᵐ y ∂volume.restrict RΩ,
        (TauCeti.W1p.gradient (v j : W1qVec RΩ hRΩ q) y) j =
          R⁻¹ * (TauCeti.W1p.gradient (vtilde j : W1qVec Ω hΩ q) (einv y)) j := fun j ↦ by
      filter_upwards [dilatePushforward_gradient_ae Ω hΩ hR q hRΩ vtilde j] with y hy
      rw [hy]; rfl
    filter_upwards [sobolevW1qDiv0L_apply_ae hRΩ hq.le v,
      ae_all_iff.mpr hgrad_chain,
      ae_comp_of_map_absolutelyContinuous einv.toHomeomorph.measurable.aemeasurable hmap_ac
        (sobolevW1qDiv0L_apply_ae hΩ hq.le vtilde),
      hpull_div, hpull_ft] with y hdiv_v hgc hdiv_vt hp1 hp2
    simp only [ContinuousLinearEquiv.coe_toHomeomorph] at hdiv_vt
    rw [hdiv_v]
    simp_rw [hgc]
    rw [← Finset.mul_sum, ← hdiv_vt, hp1, hp2, ← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul]
  · have hgrad_chain_vec : (fun y : Euclid3 ↦ WithLp.toLp 2 (fun j : Fin 3 ↦
        TauCeti.W1p.gradient (v j : W1qVec RΩ hRΩ q) y)) =ᵐ[volume.restrict RΩ]
        fun y : Euclid3 ↦ R⁻¹ • WithLp.toLp 2 (fun j : Fin 3 ↦
          TauCeti.W1p.gradient (vtilde j : W1qVec Ω hΩ q) (einv y)) := by
      filter_upwards [ae_all_iff.mpr fun j ↦
        dilatePushforward_gradient_ae Ω hΩ hR q hRΩ vtilde j] with y hy
      apply PiLp.ext; intro j; simpa using hy j
    have hgrad_scale : gradLpNorm RΩ hRΩ q v =
        R ^ (3 / q - 1) * gradLpNorm Ω hΩ q vtilde := by
      unfold gradLpNorm
      change (eLpNorm (fun y : Euclid3 ↦ WithLp.toLp 2 (fun j : Fin 3 ↦
        TauCeti.W1p.gradient (v j : W1qVec RΩ hRΩ q) y))
        (pMax q) (volume.restrict RΩ)).toReal =
        R ^ (3 / q - 1) * (eLpNorm (fun x : Euclid3 ↦ WithLp.toLp 2 (fun j : Fin 3 ↦
          TauCeti.W1p.gradient (vtilde j : W1qVec Ω hΩ q) x))
          (pMax q) (volume.restrict Ω)).toReal
      rw [hp_max_eq, eLpNorm_congr_ae hgrad_chain_vec]
      have hsc := eLpNorm_smul_comp_smulCLE_toReal RΩ
        (fun x : Euclid3 ↦ WithLp.toLp 2 (fun j : Fin 3 ↦
          TauCeti.W1p.gradient (vtilde j : W1qVec Ω hΩ q) x))
        (inv_pos.mpr hR) (inv_pos.mpr hR) hq_pos
      rw [hdom] at hsc
      change (eLpNorm (fun y : Euclid3 ↦ R⁻¹ • WithLp.toLp 2 (fun j : Fin 3 ↦
        TauCeti.W1p.gradient (vtilde j : W1qVec Ω hΩ q) (einv y)))
        p (volume.restrict RΩ)).toReal = _
      rw [hsc, Real.inv_rpow hR.le, ← Real.rpow_neg hR.le, neg_neg, ← Real.rpow_neg_one,
        ← Real.rpow_add hR]
      congr 2; ring
    have hft_scale : ‖(ftilde : Lp ℝ p (volume.restrict Ω))‖ =
        R ^ (1 - 3 / q) * ‖(f : Lp ℝ p (volume.restrict RΩ))‖ := by
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hft_ae]
      have hsc := eLpNorm_smul_comp_smulCLE_toReal Ω (f : Euclid3 → ℝ) hR hR hq_pos
      change (eLpNorm (fun x : Euclid3 ↦ R • (f : Euclid3 → ℝ) (e x))
        p (volume.restrict Ω)).toReal = _
      rw [hsc]
      calc R * R ^ (-(3 / q)) *
              (eLpNorm (f : Euclid3 → ℝ) p (volume.restrict RΩ)).toReal
          = (R ^ (1 : ℝ) * R ^ (-(3 / q))) *
              (eLpNorm (f : Euclid3 → ℝ) p (volume.restrict RΩ)).toReal := by rw [Real.rpow_one]
        _ = R ^ (1 - 3 / q) *
              (eLpNorm (f : Euclid3 → ℝ) p (volume.restrict RΩ)).toReal := by
            rw [← Real.rpow_add hR, ← sub_eq_add_neg]
    calc gradLpNorm RΩ hRΩ q v
        = R ^ (3 / q - 1) * gradLpNorm Ω hΩ q vtilde := hgrad_scale
      _ ≤ R ^ (3 / q - 1) * (C * ‖(ftilde : Lp ℝ p (volume.restrict Ω))‖) :=
          mul_le_mul_of_nonneg_left hvtilde_grad (Real.rpow_nonneg hR.le _)
      _ = (R ^ (3 / q - 1) * R ^ (1 - 3 / q)) *
            (C * ‖(f : Lp ℝ p (volume.restrict RΩ))‖) := by rw [hft_scale]; ring
      _ = C * ‖(f : Lp ℝ p (volume.restrict RΩ))‖ := by
          rw [← Real.rpow_add hR, show (3 / q - 1) + (1 - 3 / q) = 0 by ring, Real.rpow_zero,
            one_mul]

private lemma bogovskiiAdmissibleSet_congr {Ω₁ Ω₂ : Set Euclid3} (h : Ω₁ = Ω₂)
    (h₁ : IsOpen Ω₁) (h₂ : IsOpen Ω₂) (q : ℝ) :
    bogovskiiAdmissibleSet Ω₁ h₁ q = bogovskiiAdmissibleSet Ω₂ h₂ q := by
  subst h; rfl

/-- **Exact Dilation Invariance of the Bogovskii Constant**: for every open set
$\Omega \subseteq \mathbb{R}^3$, every dilation factor $R > 0$, and every exponent
$1 < q < \infty$, the Bogovskii constant is strictly scaling-invariant:
$$C_{\mathrm{Bog}}(R\Omega, q) = C_{\mathrm{Bog}}(\Omega, q).$$ -/
theorem bogovskiiConstant_dilate {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {R : ℝ} (hR : 0 < R) {q : ℝ} (hq : 1 < q)
    (hRΩ : IsOpen ((fun x ↦ R • x) '' Ω)) :
    bogovskiiConstant ((fun x ↦ R • x) '' Ω) hRΩ q = bogovskiiConstant Ω hΩ q := by
  have hback : (fun y : Euclid3 ↦ R⁻¹ • y) '' ((fun x ↦ R • x) '' Ω) = Ω := by
    ext z; simp only [mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ (inv_smul_smul₀ hR.ne' x ▸ hxz) ▸ hx,
      fun hz ↦ ⟨z, hz, inv_smul_smul₀ hR.ne' z⟩⟩
  have hΩ_back : IsOpen ((fun y : Euclid3 ↦ R⁻¹ • y) '' ((fun x ↦ R • x) '' Ω)) := by
    rwa [hback]
  have h1 := bogovskiiAdmissibleSet_subset_dilate hΩ hR hq hRΩ
  have h2 := bogovskiiAdmissibleSet_subset_dilate hRΩ (inv_pos.mpr hR) hq hΩ_back
  rw [bogovskiiAdmissibleSet_congr hback hΩ_back hΩ q] at h2
  unfold bogovskiiConstant
  rw [Set.Subset.antisymm h2 h1]

end DilationInvariance

end Bogovskii
