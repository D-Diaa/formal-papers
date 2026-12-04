/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniform Global C¹ Diffeomorphisms and Generalized Hyperbolicity

This module defines the uniform global $C^1$ diffeomorphism class $\mathfrak{D}(E)$ on a real
normed space $E$, the extended uniform $C^1$ distance, the nonlinear remainder, and the three
notions of generalized hyperbolicity: for diffeomorphisms $f \in \mathfrak{D}(E)$, for bi-infinite
sequences of continuous linear automorphisms (general and periodic), and for linear cocycles over
homeomorphisms, together with their chain-rule bridges and `[Nontrivial]` separation witnesses.

## Main declarations

* `PaperLib.Dynamics.IsUniformGlobalC1With`, `PaperLib.Dynamics.IsUniformGlobalC1`: explicit-bound
  and existential uniform global $C^1$ diffeomorphism predicates on `E ≃ₜ E`, with Lipschitz,
  derivative continuity/uniform-continuity, inverse-derivative difference bounds, and
  `PaperLib.Dynamics.fderivEquiv`.
* `PaperLib.Dynamics.extendedC1Dist`, `PaperLib.Dynamics.extendedC1Dist_lt_imp`: extended uniform
  $C^1$ distance in `ℝ≥0∞` and quantitative uniform $C^0$/$C^1$ and Lipschitz-difference extraction.
* `PaperLib.Dynamics.nonlinearRemainder`, `PaperLib.Dynamics.norm_nonlinearRemainder_le`,
  `PaperLib.Dynamics.norm_nonlinearRemainder_sub_le`,
  `PaperLib.Dynamics.continuous_nonlinearRemainder`: nonlinear remainder
  $s_f(x, v) = f(x + v) - f(x) - Df(x)v$ and its local Lipschitz and continuity bounds.
* `PaperLib.Dynamics.HasGeneralizedHyperbolicityWith`,
  `PaperLib.Dynamics.HasGeneralizedHyperbolicity`: generalized hyperbolicity for diffeomorphisms
  $f \in \mathfrak{D}(E)$ with possibly discontinuous projections.
* `PaperLib.Dynamics.seqCocycleFwd`, `PaperLib.Dynamics.seqCocycleBwd`,
  `PaperLib.Dynamics.HasSeqGeneralizedHyperbolicityWith`,
  `PaperLib.Dynamics.HasSeqGeneralizedHyperbolicity`,
  `PaperLib.Dynamics.HasPeriodicSeqGeneralizedHyperbolicityWith`,
  `PaperLib.Dynamics.HasPeriodicSeqGeneralizedHyperbolicity`: forward/backward sequence cocycle
  products and generalized hyperbolicity for bi-infinite and $m$-periodic automorphism sequences.
* `PaperLib.Dynamics.cocycleProd`, `PaperLib.Dynamics.HasCocycleGeneralizedHyperbolicityWith`,
  `PaperLib.Dynamics.HasCocycleGeneralizedHyperbolicity`: cocycle products $A_\alpha^n(x)$ for
  $n \in \mathbb{Z}$ and cocycle generalized hyperbolicity, bridged via
  `PaperLib.Dynamics.HasGeneralizedHyperbolicityWith.toCocycle`,
  `PaperLib.Dynamics.HasGeneralizedHyperbolicityWith.orbitSeq`, and
  `PaperLib.Dynamics.HasGeneralizedHyperbolicityWith.periodicOrbitSeq`.
* `PaperLib.Dynamics.dilateTwoHomeomorph`,
  `PaperLib.Dynamics.exists_nontrivial_hasGeneralizedHyperbolicity`,
  `PaperLib.Dynamics.not_hasGeneralizedHyperbolicity_refl`,
  `PaperLib.Dynamics.exists_nontrivial_not_hasGeneralizedHyperbolicity`: `[Nontrivial]` positive and
  negative witnesses.
-/

public section

open Filter Function Set Topology
open scoped ENNReal NNReal Topology

namespace PaperLib.Dynamics

/-! ### Section 1: Uniform global C¹ diffeomorphisms -/
section UniformGlobalC1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Explicit-bound uniform global $C^1$ diffeomorphism predicate: `f : E ≃ₜ E` and `f.symm` are
`C¹`, derivatives `fderiv ℝ f` and `fderiv ℝ f.symm` are globally bounded by `R > 0`, and `r` is a
nonnegative modulus of uniform continuity on `[0, ∞)` tending to `0` at `0⁺` controlling both the
nonlinear remainder `f (x + v) - f x - fderiv ℝ f x v` and derivative oscillations. The remainder
bound follows from the derivative oscillation bound and monotonicity of `r` via the mean value
inequality, and is bundled here explicitly for convenient access. -/
def IsUniformGlobalC1With (f : E ≃ₜ E) (R : ℝ) (r : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ ContDiff ℝ 1 f.symm ∧ 0 < R ∧ (∀ t, 0 ≤ t → 0 ≤ r t) ∧
    MonotoneOn r (Set.Ici 0) ∧ Filter.Tendsto r (𝓝[≥] 0) (𝓝 0) ∧
    (∀ x v : E, ‖f (x + v) - f x - fderiv ℝ f x v‖ ≤ ‖v‖ * r ‖v‖) ∧
    (∀ x : E, ‖fderiv ℝ f x‖ ≤ R ∧ ‖fderiv ℝ f.symm x‖ ≤ R) ∧
    (∀ x v : E, ‖fderiv ℝ f (x + v) - fderiv ℝ f x‖ ≤ r ‖v‖)

lemma isUniformGlobalC1With_def (f : E ≃ₜ E) (R : ℝ) (r : ℝ → ℝ) :
    IsUniformGlobalC1With f R r =
      (ContDiff ℝ 1 f ∧ ContDiff ℝ 1 f.symm ∧ 0 < R ∧ (∀ t, 0 ≤ t → 0 ≤ r t) ∧
        MonotoneOn r (Set.Ici 0) ∧ Filter.Tendsto r (𝓝[≥] 0) (𝓝 0) ∧
        (∀ x v : E, ‖f (x + v) - f x - fderiv ℝ f x v‖ ≤ ‖v‖ * r ‖v‖) ∧
        (∀ x : E, ‖fderiv ℝ f x‖ ≤ R ∧ ‖fderiv ℝ f.symm x‖ ≤ R) ∧
        (∀ x v : E, ‖fderiv ℝ f (x + v) - fderiv ℝ f x‖ ≤ r ‖v‖)) := by rfl

lemma isUniformGlobalC1With_iff {f : E ≃ₜ E} {R : ℝ} {r : ℝ → ℝ} :
    IsUniformGlobalC1With f R r ↔
      ContDiff ℝ 1 f ∧ ContDiff ℝ 1 f.symm ∧ 0 < R ∧ (∀ t, 0 ≤ t → 0 ≤ r t) ∧
        MonotoneOn r (Set.Ici 0) ∧ Filter.Tendsto r (𝓝[≥] 0) (𝓝 0) ∧
        (∀ x v : E, ‖f (x + v) - f x - fderiv ℝ f x v‖ ≤ ‖v‖ * r ‖v‖) ∧
        (∀ x : E, ‖fderiv ℝ f x‖ ≤ R ∧ ‖fderiv ℝ f.symm x‖ ≤ R) ∧
        (∀ x v : E, ‖fderiv ℝ f (x + v) - fderiv ℝ f x‖ ≤ r ‖v‖) := Iff.rfl

/-- Existential uniform global $C^1$ diffeomorphism class $\mathfrak{D}(E)$. -/
def IsUniformGlobalC1 (f : E ≃ₜ E) : Prop := ∃ R r, IsUniformGlobalC1With f R r
lemma isUniformGlobalC1_def (f : E ≃ₜ E) :
    IsUniformGlobalC1 f = ∃ R r, IsUniformGlobalC1With f R r := by rfl
lemma isUniformGlobalC1_iff {f : E ≃ₜ E} :
    IsUniformGlobalC1 f ↔ ∃ R r, IsUniformGlobalC1With f R r := Iff.rfl

/-- Extended uniform $C^1$ distance between two homeomorphisms on `E`, valued in `ℝ≥0∞`. -/
noncomputable def extendedC1Dist (f g : E ≃ₜ E) : ℝ≥0∞ :=
  (⨆ x : E, edist (f x) (g x)) + ⨆ x : E, edist (fderiv ℝ f x) (fderiv ℝ g x)
lemma extendedC1Dist_def (f g : E ≃ₜ E) :
    extendedC1Dist f g =
      (⨆ x : E, edist (f x) (g x)) + ⨆ x : E, edist (fderiv ℝ f x) (fderiv ℝ g x) := by rfl
@[simp] lemma extendedC1Dist_self (f : E ≃ₜ E) : extendedC1Dist f f = 0 := by
  simp [extendedC1Dist]

lemma extendedC1Dist_comm (f g : E ≃ₜ E) : extendedC1Dist f g = extendedC1Dist g f := by
  simp only [extendedC1Dist, edist_comm]

lemma extendedC1Dist_triangle (f g h : E ≃ₜ E) :
    extendedC1Dist f h ≤ extendedC1Dist f g + extendedC1Dist g h := by
  have h1 : (⨆ x : E, edist (f x) (h x)) ≤
      (⨆ x : E, edist (f x) (g x)) + ⨆ x : E, edist (g x) (h x) :=
    iSup_le fun x ↦ (edist_triangle (f x) (g x) (h x)).trans
      (add_le_add (le_iSup (fun y ↦ edist (f y) (g y)) x)
        (le_iSup (fun y ↦ edist (g y) (h y)) x))
  have h2 : (⨆ x : E, edist (fderiv ℝ f x) (fderiv ℝ h x)) ≤
      (⨆ x : E, edist (fderiv ℝ f x) (fderiv ℝ g x)) +
        ⨆ x : E, edist (fderiv ℝ g x) (fderiv ℝ h x) :=
    iSup_le fun x ↦ (edist_triangle (fderiv ℝ f x) (fderiv ℝ g x) (fderiv ℝ h x)).trans
      (add_le_add (le_iSup (fun y ↦ edist (fderiv ℝ f y) (fderiv ℝ g y)) x)
        (le_iSup (fun y ↦ edist (fderiv ℝ g y) (fderiv ℝ h y)) x))
  refine (add_le_add h1 h2).trans_eq ?_
  simp only [extendedC1Dist]; ring

/-- Nonlinear remainder $s_f(x, v) = f(x + v) - f(x) - Df(x)v$. -/
noncomputable def nonlinearRemainder (f : E → E) (x v : E) : E :=
  f (x + v) - f x - fderiv ℝ f x v
lemma nonlinearRemainder_def (f : E → E) (x v : E) :
    nonlinearRemainder f x v = f (x + v) - f x - fderiv ℝ f x v := by rfl
@[grind =] lemma nonlinearRemainder_apply (f : E → E) (x v : E) :
    nonlinearRemainder f x v = f (x + v) - f x - fderiv ℝ f x v := by rfl
lemma nonlinearRemainder_zero (f : E → E) (x : E) : nonlinearRemainder f x 0 = 0 := by
  simp [nonlinearRemainder]

section UniformGlobalC1API

variable {f : E ≃ₜ E} {R : ℝ} {r : ℝ → ℝ}

lemma IsUniformGlobalC1With.isUniformGlobalC1 (hf : IsUniformGlobalC1With f R r) :
    IsUniformGlobalC1 f := ⟨R, r, hf⟩
lemma IsUniformGlobalC1With.contDiff (hf : IsUniformGlobalC1With f R r) : ContDiff ℝ 1 f := hf.1
lemma IsUniformGlobalC1With.contDiff_symm (hf : IsUniformGlobalC1With f R r) :
    ContDiff ℝ 1 f.symm := hf.2.1
lemma IsUniformGlobalC1With.differentiable (hf : IsUniformGlobalC1With f R r) :
    Differentiable ℝ f := hf.contDiff.differentiable one_ne_zero
lemma IsUniformGlobalC1With.differentiable_symm (hf : IsUniformGlobalC1With f R r) :
    Differentiable ℝ f.symm := hf.contDiff_symm.differentiable one_ne_zero
lemma IsUniformGlobalC1With.bound_pos (hf : IsUniformGlobalC1With f R r) : 0 < R := hf.2.2.1
lemma IsUniformGlobalC1With.modulus_nonneg (hf : IsUniformGlobalC1With f R r)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ r t := hf.2.2.2.1 t ht
lemma IsUniformGlobalC1With.monotoneOn_modulus (hf : IsUniformGlobalC1With f R r) :
    MonotoneOn r (Set.Ici 0) := hf.2.2.2.2.1
lemma IsUniformGlobalC1With.tendsto_modulus (hf : IsUniformGlobalC1With f R r) :
    Filter.Tendsto r (𝓝[≥] 0) (𝓝 0) := hf.2.2.2.2.2.1
lemma IsUniformGlobalC1With.norm_fderiv_le (hf : IsUniformGlobalC1With f R r) (x : E) :
    ‖fderiv ℝ f x‖ ≤ R := (hf.2.2.2.2.2.2.2.1 x).1
lemma IsUniformGlobalC1With.norm_fderiv_symm_le (hf : IsUniformGlobalC1With f R r) (x : E) :
    ‖fderiv ℝ f.symm x‖ ≤ R := (hf.2.2.2.2.2.2.2.1 x).2
lemma IsUniformGlobalC1With.norm_fderiv_add_sub_le (hf : IsUniformGlobalC1With f R r) (x v : E) :
    ‖fderiv ℝ f (x + v) - fderiv ℝ f x‖ ≤ r ‖v‖ := hf.2.2.2.2.2.2.2.2 x v
lemma IsUniformGlobalC1With.norm_fderiv_sub_le (hf : IsUniformGlobalC1With f R r) (x y : E) :
    ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ r ‖x - y‖ := by
  simpa only [add_sub_cancel] using hf.norm_fderiv_add_sub_le y (x - y)

/-- A map satisfying `IsUniformGlobalC1With f R r` is globally `R.toNNReal`-Lipschitz. -/
theorem lipschitzWith_of_isUniformGlobalC1With (hf : IsUniformGlobalC1With f R r) :
    LipschitzWith R.toNNReal f :=
  lipschitzWith_of_nnNorm_fderiv_le hf.differentiable fun x ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hf.bound_pos.le]
    exact hf.norm_fderiv_le x

/-- The inverse of a map satisfying `IsUniformGlobalC1With f R r` is globally
`R.toNNReal`-Lipschitz. -/
theorem lipschitzWith_symm_of_isUniformGlobalC1With (hf : IsUniformGlobalC1With f R r) :
    LipschitzWith R.toNNReal f.symm :=
  lipschitzWith_of_nnNorm_fderiv_le hf.differentiable_symm fun x ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hf.bound_pos.le]
    exact hf.norm_fderiv_symm_le x

/-- The Fréchet derivative `fderiv ℝ f` of a `IsUniformGlobalC1With` map is continuous. -/
theorem continuous_fderiv_of_isUniformGlobalC1With (hf : IsUniformGlobalC1With f R r) :
    Continuous (fderiv ℝ f) :=
  hf.contDiff.continuous_fderiv one_ne_zero

private lemma uniformContinuous_of_modulus_bound {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {φ : X → Y} {r : ℝ → ℝ}
    (hr : Filter.Tendsto r (𝓝[≥] 0) (𝓝 0)) (hr0 : ∀ t, 0 ≤ t → 0 ≤ r t)
    (hbound : ∀ x y : X, dist (φ x) (φ y) ≤ r (dist x y)) : UniformContinuous φ := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hr ε hε
  refine ⟨δ, hδ, fun {x y} hxy ↦ ?_⟩
  have hnonneg : 0 ≤ dist x y := dist_nonneg
  have hdist0 : dist (dist x y) 0 < δ := by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hrlt : r (dist x y) < ε := by
    have hdr := hδ_lt (Set.mem_Ici.mpr hnonneg) hdist0
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hr0 _ hnonneg)] at hdr
  exact (hbound x y).trans_lt hrlt

/-- The Fréchet derivative `fderiv ℝ f` of a `IsUniformGlobalC1With` map is uniformly continuous. -/
theorem uniformContinuous_fderiv_of_isUniformGlobalC1With (hf : IsUniformGlobalC1With f R r) :
    UniformContinuous (fderiv ℝ f) :=
  uniformContinuous_of_modulus_bound hf.tendsto_modulus (fun _ ht ↦ hf.modulus_nonneg ht)
    fun x y ↦ by rw [dist_eq_norm, dist_eq_norm]; exact hf.norm_fderiv_sub_le x y

private lemma fderiv_symm_comp_fderiv (hf : IsUniformGlobalC1With f R r) (x : E) :
    (fderiv ℝ f.symm (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ E := by
  rw [← fderiv_comp x (hf.differentiable_symm (f x)) (hf.differentiable x)]
  have hcomp : (f.symm : E → E) ∘ f = id := funext f.symm_apply_apply
  rw [hcomp, fderiv_id]

private lemma fderiv_comp_fderiv_symm (hf : IsUniformGlobalC1With f R r) (y : E) :
    (fderiv ℝ f (f.symm y)).comp (fderiv ℝ f.symm y) = ContinuousLinearMap.id ℝ E := by
  rw [← fderiv_comp y (hf.differentiable (f.symm y)) (hf.differentiable_symm y)]
  have hcomp : (f : E → E) ∘ f.symm = id := funext f.apply_symm_apply
  rw [hcomp, fderiv_id]

/-- Pointwise inverse-derivative difference bound along `f`:
`‖Df⁻¹(f x) - Df⁻¹(f y)‖ ≤ R^2 * r ‖x - y‖`. -/
theorem norm_fderiv_symm_comp_sub_le_of_isUniformGlobalC1With
    (hf : IsUniformGlobalC1With f R r) (x y : E) :
    ‖fderiv ℝ f.symm (f x) - fderiv ℝ f.symm (f y)‖ ≤ R ^ 2 * r ‖x - y‖ := by
  have hleft : (fderiv ℝ f.symm (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ E :=
    fderiv_symm_comp_fderiv hf x
  have hright : (fderiv ℝ f y).comp (fderiv ℝ f.symm (f y)) = ContinuousLinearMap.id ℝ E := by
    simpa only [f.symm_apply_apply] using fderiv_comp_fderiv_symm hf (f y)
  have hid : fderiv ℝ f.symm (f x) - fderiv ℝ f.symm (f y) =
      (fderiv ℝ f.symm (f x)).comp
        ((fderiv ℝ f y - fderiv ℝ f x).comp (fderiv ℝ f.symm (f y))) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      hright, ContinuousLinearMap.comp_id, ← ContinuousLinearMap.comp_assoc, hleft,
      ContinuousLinearMap.id_comp]
  rw [hid]
  have hA : ‖fderiv ℝ f.symm (f x)‖ ≤ R := hf.norm_fderiv_symm_le (f x)
  have hB : ‖fderiv ℝ f.symm (f y)‖ ≤ R := hf.norm_fderiv_symm_le (f y)
  have hD : ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ r ‖x - y‖ := by
    rw [norm_sub_rev]; exact hf.norm_fderiv_sub_le x y
  calc
    ‖(fderiv ℝ f.symm (f x)).comp ((fderiv ℝ f y - fderiv ℝ f x).comp (fderiv ℝ f.symm (f y)))‖
      ≤ ‖fderiv ℝ f.symm (f x)‖ * ‖(fderiv ℝ f y - fderiv ℝ f x).comp (fderiv ℝ f.symm (f y))‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ f.symm (f x)‖ * (‖fderiv ℝ f y - fderiv ℝ f x‖ * ‖fderiv ℝ f.symm (f y)‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ R * (r ‖x - y‖ * R) :=
        mul_le_mul hA (mul_le_mul hD hB (norm_nonneg _) (hf.modulus_nonneg (norm_nonneg _)))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hf.bound_pos.le
    _ = R ^ 2 * r ‖x - y‖ := by ring

/-- Inverse-derivative difference bound:
`‖Df⁻¹(x) - Df⁻¹(y)‖ ≤ R^2 * r (R * ‖x - y‖)`. -/
theorem norm_fderiv_symm_sub_le_of_isUniformGlobalC1With
    (hf : IsUniformGlobalC1With f R r) (x y : E) :
    ‖fderiv ℝ f.symm x - fderiv ℝ f.symm y‖ ≤ R ^ 2 * r (R * ‖x - y‖) := by
  have hcomp := norm_fderiv_symm_comp_sub_le_of_isUniformGlobalC1With hf (f.symm x) (f.symm y)
  rw [f.apply_symm_apply, f.apply_symm_apply] at hcomp
  have hlip : ‖f.symm x - f.symm y‖ ≤ R * ‖x - y‖ := by
    have hdist := (lipschitzWith_symm_of_isUniformGlobalC1With hf).dist_le_mul x y
    rwa [Real.coe_toNNReal _ hf.bound_pos.le, dist_eq_norm, dist_eq_norm] at hdist
  have hmono : r ‖f.symm x - f.symm y‖ ≤ r (R * ‖x - y‖) :=
    hf.monotoneOn_modulus (norm_nonneg _)
      (mul_nonneg hf.bound_pos.le (norm_nonneg _)) hlip
  exact hcomp.trans (mul_le_mul_of_nonneg_left hmono (sq_nonneg R))

/-- The Fréchet derivative `fderiv ℝ f.symm` of a `IsUniformGlobalC1With` map is uniformly
continuous. -/
theorem uniformContinuous_fderiv_symm_of_isUniformGlobalC1With (hf : IsUniformGlobalC1With f R r) :
    UniformContinuous (fderiv ℝ f.symm) := by
  refine uniformContinuous_of_modulus_bound
    (φ := fderiv ℝ f.symm) (r := fun t ↦ R ^ 2 * r (R * t)) ?_ ?_ ?_
  · have hscale : Filter.Tendsto (fun t : ℝ ↦ R * t) (𝓝[≥] 0) (𝓝[≥] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_const_mul R).continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans_eq
          (by simp))
        (eventually_mem_nhdsWithin.mono fun t ht ↦ mul_nonneg hf.bound_pos.le ht)
    simpa only [Function.comp_def, mul_zero] using
      (hf.tendsto_modulus.comp hscale).const_mul (R ^ 2)
  · intro t ht
    exact mul_nonneg (sq_nonneg R) (hf.modulus_nonneg (mul_nonneg hf.bound_pos.le ht))
  · intro x y
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_fderiv_symm_sub_le_of_isUniformGlobalC1With hf x y

/-- The invertible Fréchet derivative `Df(x) : E ≃L[ℝ] E` of a `IsUniformGlobalC1With` map,
with inverse `Df⁻¹(f x)`. -/
noncomputable def fderivEquiv (hf : IsUniformGlobalC1With f R r) (x : E) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse (fderiv ℝ f x) (fderiv ℝ f.symm (f x))
    (fun v ↦ by
      have h := DFunLike.congr_fun (fderiv_symm_comp_fderiv hf x) v
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h)
    (fun v ↦ by
      have h := DFunLike.congr_fun (fderiv_comp_fderiv_symm hf (f x)) v
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        f.symm_apply_apply] using h)

@[simp, grind =]
lemma coe_fderivEquiv (hf : IsUniformGlobalC1With f R r) (x : E) :
    (fderivEquiv hf x : E →L[ℝ] E) = fderiv ℝ f x :=
  ContinuousLinearEquiv.toContinuousLinearMap_equivOfInverse _ _ _ _

@[simp, grind =]
lemma coe_fderivEquiv_symm (hf : IsUniformGlobalC1With f R r) (x : E) :
    ((fderivEquiv hf x).symm : E →L[ℝ] E) = fderiv ℝ f.symm (f x) := by
  ext v
  apply (fderivEquiv hf x).injective
  have h := DFunLike.congr_fun (fderiv_comp_fderiv_symm hf (f x)) v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, f.symm_apply_apply] at h
  change fderivEquiv hf x ((fderivEquiv hf x).symm v) =
    (fderivEquiv hf x : E →L[ℝ] E) (fderiv ℝ f.symm (f x) v)
  rw [ContinuousLinearEquiv.apply_symm_apply, coe_fderivEquiv, h]

@[simp]
lemma fderivEquiv_apply (hf : IsUniformGlobalC1With f R r) (x v : E) :
    fderivEquiv hf x v = fderiv ℝ f x v :=
  ContinuousLinearEquiv.equivOfInverse_apply _ _ _ _ _

@[simp]
lemma fderivEquiv_symm_apply (hf : IsUniformGlobalC1With f R r) (x v : E) :
    (fderivEquiv hf x).symm v = fderiv ℝ f.symm (f x) v :=
  DFunLike.congr_fun (coe_fderivEquiv_symm hf x) v

lemma norm_fderivEquiv_le (hf : IsUniformGlobalC1With f R r) (x : E) :
    ‖(fderivEquiv hf x : E →L[ℝ] E)‖ ≤ R := by
  rw [coe_fderivEquiv]; exact hf.norm_fderiv_le x

lemma norm_fderivEquiv_symm_le (hf : IsUniformGlobalC1With f R r) (x : E) :
    ‖((fderivEquiv hf x).symm : E →L[ℝ] E)‖ ≤ R := by
  rw [coe_fderivEquiv_symm]; exact hf.norm_fderiv_symm_le (f x)

/-- Uniform continuity of `x ↦ (fderivEquiv hf x : E →L[ℝ] E)`. -/
theorem uniformContinuous_fderivEquiv (hf : IsUniformGlobalC1With f R r) :
    UniformContinuous (fun x : E ↦ (fderivEquiv hf x : E →L[ℝ] E)) := by
  simpa only [coe_fderivEquiv] using uniformContinuous_fderiv_of_isUniformGlobalC1With hf

/-- Uniform continuity of the inverse-derivative family `x ↦ ((fderivEquiv hf x).symm : E →L[ℝ] E)`
in operator norm. -/
theorem uniformContinuous_fderivEquiv_symm (hf : IsUniformGlobalC1With f R r) :
    UniformContinuous (fun x : E ↦ ((fderivEquiv hf x).symm : E →L[ℝ] E)) := by
  refine uniformContinuous_of_modulus_bound
    (φ := fun x : E ↦ ((fderivEquiv hf x).symm : E →L[ℝ] E))
    (r := fun t ↦ R ^ 2 * r t) ?_ ?_ ?_
  · simpa only [mul_zero] using hf.tendsto_modulus.const_mul (R ^ 2)
  · intro t ht; exact mul_nonneg (sq_nonneg R) (hf.modulus_nonneg ht)
  · intro x y
    rw [dist_eq_norm, dist_eq_norm, coe_fderivEquiv_symm, coe_fderivEquiv_symm]
    exact norm_fderiv_symm_comp_sub_le_of_isUniformGlobalC1With hf x y

/-- Pointwise norm bound on the nonlinear remainder: `‖nonlinearRemainder f x v‖ ≤ ‖v‖ * r ‖v‖`. -/
theorem norm_nonlinearRemainder_le (hf : IsUniformGlobalC1With f R r) (x v : E) :
    ‖nonlinearRemainder f x v‖ ≤ ‖v‖ * r ‖v‖ :=
  hf.2.2.2.2.2.2.1 x v

/-- Local Lipschitz bound on the nonlinear remainder `v ↦ nonlinearRemainder f x v` on the closed
ball of radius `ρ > 0`. -/
theorem norm_nonlinearRemainder_sub_le (hf : IsUniformGlobalC1With f R r)
    {ρ : ℝ} (hρ : 0 < ρ) {x v v' : E} (hv : ‖v‖ ≤ ρ) (hv' : ‖v'‖ ≤ ρ) :
    ‖nonlinearRemainder f x v - nonlinearRemainder f x v'‖ ≤ r ρ * ‖v - v'‖ := by
  let g : E → E := fun w ↦ f (x + w) - fderiv ℝ f x w
  have hg_diff : ∀ w ∈ Metric.closedBall (0 : E) ρ,
      HasFDerivWithinAt g (fderiv ℝ f (x + w) - fderiv ℝ f x) (Metric.closedBall 0 ρ) w := by
    intro w _
    have hf_add : HasFDerivAt (fun y : E ↦ f (x + y)) (fderiv ℝ f (x + w)) w := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
        (hf.differentiable (x + w)).hasFDerivAt.comp w ((hasFDerivAt_id w).const_add x)
    exact (hf_add.sub (fderiv ℝ f x).hasFDerivAt).hasFDerivWithinAt
  have hg_bound : ∀ w ∈ Metric.closedBall (0 : E) ρ,
      ‖fderiv ℝ f (x + w) - fderiv ℝ f x‖ ≤ r ρ := by
    intro w hw
    have hw_norm : ‖w‖ ≤ ρ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hw
    have h1 : ‖fderiv ℝ f (x + w) - fderiv ℝ f x‖ ≤ r ‖w‖ := hf.norm_fderiv_add_sub_le x w
    exact h1.trans (hf.monotoneOn_modulus (norm_nonneg w) hρ.le hw_norm)
  have hmv := (convex_closedBall (0 : E) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hg_diff hg_bound (by simpa only [Metric.mem_closedBall, dist_zero_right] using hv')
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hv)
  have hsub : nonlinearRemainder f x v - nonlinearRemainder f x v' = g v - g v' := by
    simp only [nonlinearRemainder, g]; abel
  rwa [hsub]

/-- Joint continuity of the nonlinear remainder `(x, v) ↦ nonlinearRemainder f x v` for any
`C¹` map `f`. -/
theorem continuous_nonlinearRemainder (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : E × E ↦ nonlinearRemainder f p.1 p.2) := by
  have h1 : Continuous (fun p : E × E ↦ f (p.1 + p.2)) :=
    hf.continuous.comp (continuous_fst.add continuous_snd)
  have h2 : Continuous (fun p : E × E ↦ f p.1) := hf.continuous.comp continuous_fst
  have h3 : Continuous (fun p : E × E ↦ fderiv ℝ f p.1 p.2) :=
    hf.continuous_fderiv_apply one_ne_zero
  exact (h1.sub h2).sub h3

/-- Quantitative extraction from an extended uniform $C^1$ distance bound
`extendedC1Dist f g < ENNReal.ofReal d` (`0 < d`): uniform $C^0$ and $C^1$ closeness by `d` and
`d.toNNReal`-Lipschitzness of `g - f`. -/
theorem extendedC1Dist_lt_imp {g : E ≃ₜ E} {d : ℝ} (hd : 0 < d)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hdist : extendedC1Dist f g < ENNReal.ofReal d) :
    (∀ x : E, ‖f x - g x‖ ≤ d) ∧
      (∀ x : E, ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ d) ∧
      LipschitzWith d.toNNReal (fun x ↦ g x - f x) := by
  have h0_le : (⨆ x : E, edist (f x) (g x)) ≤ ENNReal.ofReal d :=
    (le_self_add : (⨆ x : E, edist (f x) (g x)) ≤ extendedC1Dist f g).trans hdist.le
  have h1_le : (⨆ x : E, edist (fderiv ℝ f x) (fderiv ℝ g x)) ≤ ENNReal.ofReal d :=
    (le_add_self : (⨆ x : E, edist (fderiv ℝ f x) (fderiv ℝ g x)) ≤ extendedC1Dist f g).trans
      hdist.le
  have hc0 : ∀ x : E, ‖f x - g x‖ ≤ d := fun x ↦ by
    have hx : edist (f x) (g x) ≤ ENNReal.ofReal d :=
      (le_iSup (fun y ↦ edist (f y) (g y)) x).trans h0_le
    rwa [edist_dist, dist_eq_norm, ENNReal.ofReal_le_ofReal_iff hd.le] at hx
  have hc1 : ∀ x : E, ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ d := fun x ↦ by
    have hx : edist (fderiv ℝ f x) (fderiv ℝ g x) ≤ ENNReal.ofReal d :=
      (le_iSup (fun y ↦ edist (fderiv ℝ f y) (fderiv ℝ g y)) x).trans h1_le
    rwa [edist_dist, dist_eq_norm, ENNReal.ofReal_le_ofReal_iff hd.le] at hx
  have hlip : LipschitzWith d.toNNReal (fun x ↦ g x - f x) := by
    refine lipschitzWith_of_nnNorm_fderiv_le
      ((hg.differentiable one_ne_zero).sub (hf.differentiable one_ne_zero)) fun x ↦ ?_
    rw [show (fun x ↦ g x - f x) = ⇑g - ⇑f from rfl,
      fderiv_sub (hg.differentiable one_ne_zero x) (hf.differentiable one_ne_zero x),
      ← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hd.le, norm_sub_rev]
    exact hc1 x
  exact ⟨hc0, hc1, hlip⟩

end UniformGlobalC1API

end UniformGlobalC1

/-! ### Section 2: Generalized hyperbolicity for diffeomorphisms -/
section GeneralizedHyperbolicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Explicit-projection generalized hyperbolicity for `f : E ≃ₜ E`:
`f ∈ 𝔇(E)`, constants `C > 0` and `0 < lam < 1`, bounded complementary projections `P x, Q x`
(`‖P x‖, ‖Q x‖ ≤ C`, `P x + Q x = 1`), forward invariance of `range (P x)` under `Df(x)` and
backward invariance of `range (Q x)` under `Df⁻¹(x)`, and exponential contraction of `Df^n(x)` on
`range (P x)` and `D(f⁻ⁿ)(x)` on `range (Q x)` for `n > 0`. -/
def HasGeneralizedHyperbolicityWith (f : E ≃ₜ E) (P Q : E → E →L[ℝ] E) (C lam : ℝ) : Prop :=
  IsUniformGlobalC1 f ∧ 0 < C ∧ 0 < lam ∧ lam < 1 ∧
    (∀ x : E, IsIdempotentElem (P x) ∧ IsIdempotentElem (Q x) ∧ P x + Q x = 1 ∧
      ‖P x‖ ≤ C ∧ ‖Q x‖ ≤ C) ∧
    (∀ x v : E, P (f x) (fderiv ℝ f x (P x v)) = fderiv ℝ f x (P x v)) ∧
    (∀ x v : E, Q (f.symm x) (fderiv ℝ f.symm x (Q x v)) = fderiv ℝ f.symm x (Q x v)) ∧
    (∀ (x : E) (n : ℕ), 0 < n → ∀ v : E,
      ‖fderiv ℝ ⇑(f ^ (n : ℤ)) x (P x v)‖ ≤ C * lam ^ n * ‖P x v‖) ∧
    (∀ (x : E) (n : ℕ), 0 < n → ∀ v : E,
      ‖fderiv ℝ ⇑(f ^ (-(n : ℤ))) x (Q x v)‖ ≤ C * lam ^ n * ‖Q x v‖)

lemma hasGeneralizedHyperbolicityWith_def (f : E ≃ₜ E) (P Q : E → E →L[ℝ] E) (C lam : ℝ) :
    HasGeneralizedHyperbolicityWith f P Q C lam =
      (IsUniformGlobalC1 f ∧ 0 < C ∧ 0 < lam ∧ lam < 1 ∧
        (∀ x : E, IsIdempotentElem (P x) ∧ IsIdempotentElem (Q x) ∧ P x + Q x = 1 ∧
          ‖P x‖ ≤ C ∧ ‖Q x‖ ≤ C) ∧
        (∀ x v : E, P (f x) (fderiv ℝ f x (P x v)) = fderiv ℝ f x (P x v)) ∧
        (∀ x v : E, Q (f.symm x) (fderiv ℝ f.symm x (Q x v)) = fderiv ℝ f.symm x (Q x v)) ∧
        (∀ (x : E) (n : ℕ), 0 < n → ∀ v : E,
          ‖fderiv ℝ ⇑(f ^ (n : ℤ)) x (P x v)‖ ≤ C * lam ^ n * ‖P x v‖) ∧
        (∀ (x : E) (n : ℕ), 0 < n → ∀ v : E,
          ‖fderiv ℝ ⇑(f ^ (-(n : ℤ))) x (Q x v)‖ ≤ C * lam ^ n * ‖Q x v‖)) := by rfl
lemma hasGeneralizedHyperbolicityWith_iff {f : E ≃ₜ E} {P Q : E → E →L[ℝ] E} {C lam : ℝ} :
    HasGeneralizedHyperbolicityWith f P Q C lam ↔
      IsUniformGlobalC1 f ∧ 0 < C ∧ 0 < lam ∧ lam < 1 ∧
        (∀ x : E, IsIdempotentElem (P x) ∧ IsIdempotentElem (Q x) ∧ P x + Q x = 1 ∧
          ‖P x‖ ≤ C ∧ ‖Q x‖ ≤ C) ∧
        (∀ x v : E, P (f x) (fderiv ℝ f x (P x v)) = fderiv ℝ f x (P x v)) ∧
        (∀ x v : E, Q (f.symm x) (fderiv ℝ f.symm x (Q x v)) = fderiv ℝ f.symm x (Q x v)) ∧
        (∀ (x : E) (n : ℕ), 0 < n → ∀ v : E,
          ‖fderiv ℝ ⇑(f ^ (n : ℤ)) x (P x v)‖ ≤ C * lam ^ n * ‖P x v‖) ∧
        (∀ (x : E) (n : ℕ), 0 < n → ∀ v : E,
          ‖fderiv ℝ ⇑(f ^ (-(n : ℤ))) x (Q x v)‖ ≤ C * lam ^ n * ‖Q x v‖) := Iff.rfl

/-- Existential generalized hyperbolicity for `f : E ≃ₜ E`. -/
def HasGeneralizedHyperbolicity (f : E ≃ₜ E) : Prop :=
  ∃ P Q C lam, HasGeneralizedHyperbolicityWith f P Q C lam
lemma hasGeneralizedHyperbolicity_def (f : E ≃ₜ E) :
    HasGeneralizedHyperbolicity f =
      ∃ P Q C lam, HasGeneralizedHyperbolicityWith f P Q C lam := by rfl
lemma hasGeneralizedHyperbolicity_iff {f : E ≃ₜ E} :
    HasGeneralizedHyperbolicity f ↔ ∃ P Q C lam, HasGeneralizedHyperbolicityWith f P Q C lam :=
  Iff.rfl

section GeneralizedHyperbolicityAPI

private lemma isCompl_range_of_idempotent_add_eq_one {P Q : E →L[ℝ] E}
    (hP : IsIdempotentElem P) (hadd : P + Q = 1) :
    IsCompl (LinearMap.range (P : E →ₗ[ℝ] E)) (LinearMap.range (Q : E →ₗ[ℝ] E)) := by
  have hPQ : ∀ v : E, P (Q v) = 0 := fun v ↦ by
    have hQ : Q v = v - P v := eq_sub_of_add_eq' (DFunLike.congr_fun hadd v)
    rw [hQ, map_sub, show P (P v) = P v from DFunLike.congr_fun hP.eq v, sub_self]
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    rintro v ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    rw [Submodule.mem_bot]
    have hva : P v = v := by
      rw [← ha]
      exact DFunLike.congr_fun hP.eq a
    have hvb : P v = 0 := by rw [← hb]; exact hPQ b
    exact hva.symm.trans hvb
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    rw [Submodule.mem_sup]
    exact ⟨P v, ⟨v, rfl⟩, Q v, ⟨v, rfl⟩, DFunLike.congr_fun hadd v⟩

variable {f : E ≃ₜ E} {P Q : E → E →L[ℝ] E} {C lam : ℝ}

lemma HasGeneralizedHyperbolicityWith.hasGeneralizedHyperbolicity
    (h : HasGeneralizedHyperbolicityWith f P Q C lam) : HasGeneralizedHyperbolicity f :=
  ⟨P, Q, C, lam, h⟩
lemma HasGeneralizedHyperbolicityWith.isUniformGlobalC1
    (h : HasGeneralizedHyperbolicityWith f P Q C lam) : IsUniformGlobalC1 f := h.1
lemma HasGeneralizedHyperbolicityWith.const_pos
    (h : HasGeneralizedHyperbolicityWith f P Q C lam) : 0 < C := h.2.1
lemma HasGeneralizedHyperbolicityWith.rate_pos
    (h : HasGeneralizedHyperbolicityWith f P Q C lam) : 0 < lam := h.2.2.1
lemma HasGeneralizedHyperbolicityWith.rate_lt_one
    (h : HasGeneralizedHyperbolicityWith f P Q C lam) : lam < 1 := h.2.2.2.1
lemma HasGeneralizedHyperbolicityWith.isIdempotentElem_stable
    (h : HasGeneralizedHyperbolicityWith f P Q C lam) (x : E) :
    IsIdempotentElem (P x) := (h.2.2.2.2.1 x).1
lemma HasGeneralizedHyperbolicityWith.isIdempotentElem_unstable
    (h : HasGeneralizedHyperbolicityWith f P Q C lam) (x : E) :
    IsIdempotentElem (Q x) := (h.2.2.2.2.1 x).2.1
lemma HasGeneralizedHyperbolicityWith.proj_add_proj_eq_one
    (h : HasGeneralizedHyperbolicityWith f P Q C lam) (x : E) :
    P x + Q x = 1 := (h.2.2.2.2.1 x).2.2.1
lemma HasGeneralizedHyperbolicityWith.norm_stable_proj_le
    (h : HasGeneralizedHyperbolicityWith f P Q C lam) (x : E) :
    ‖P x‖ ≤ C := (h.2.2.2.2.1 x).2.2.2.1
lemma HasGeneralizedHyperbolicityWith.norm_unstable_proj_le
    (h : HasGeneralizedHyperbolicityWith f P Q C lam) (x : E) :
    ‖Q x‖ ≤ C := (h.2.2.2.2.1 x).2.2.2.2
/-- Direct-sum splitting `E_x^s ⊕ E_x^u = E` at every point `x`. -/
lemma HasGeneralizedHyperbolicityWith.isCompl
    (h : HasGeneralizedHyperbolicityWith f P Q C lam) (x : E) :
    IsCompl (LinearMap.range (P x : E →ₗ[ℝ] E)) (LinearMap.range (Q x : E →ₗ[ℝ] E)) :=
  isCompl_range_of_idempotent_add_eq_one (h.isIdempotentElem_stable x) (h.proj_add_proj_eq_one x)
lemma HasGeneralizedHyperbolicityWith.stable_invariant
    (h : HasGeneralizedHyperbolicityWith f P Q C lam) (x v : E) :
    P (f x) (fderiv ℝ f x (P x v)) = fderiv ℝ f x (P x v) := h.2.2.2.2.2.1 x v
lemma HasGeneralizedHyperbolicityWith.unstable_invariant
    (h : HasGeneralizedHyperbolicityWith f P Q C lam) (x v : E) :
    Q (f.symm x) (fderiv ℝ f.symm x (Q x v)) = fderiv ℝ f.symm x (Q x v) := h.2.2.2.2.2.2.1 x v

private lemma norm_proj_le_mul_const_pow_zero {P : E →L[ℝ] E} {C lam : ℝ}
    (hP : IsIdempotentElem P) (hnorm : ‖P‖ ≤ C) (v : E) :
    ‖P v‖ ≤ C * lam ^ 0 * ‖P v‖ := by
  have hPv : P (P v) = P v := DFunLike.congr_fun hP.eq v
  rw [pow_zero, mul_one]
  calc
    ‖P v‖ = ‖P (P v)‖ := by rw [hPv]
    _ ≤ ‖P‖ * ‖P v‖ := P.le_opNorm _
    _ ≤ C * ‖P v‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)

/-- Forward exponential estimate on `P x v` for all `n : ℕ` (including `n = 0`). -/
lemma HasGeneralizedHyperbolicityWith.norm_fderiv_zpow_stable_le
    (h : HasGeneralizedHyperbolicityWith f P Q C lam) (x : E) (n : ℕ) (v : E) :
    ‖fderiv ℝ ⇑(f ^ (n : ℤ)) x (P x v)‖ ≤ C * lam ^ n * ‖P x v‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hid : (⇑(1 : E ≃ₜ E) : E → E) = id := rfl
    simp only [Nat.cast_zero, zpow_zero, hid, fderiv_id, ContinuousLinearMap.id_apply]
    exact norm_proj_le_mul_const_pow_zero (h.isIdempotentElem_stable x)
      (h.norm_stable_proj_le x) v
  · exact h.2.2.2.2.2.2.2.1 x n hn v

/-- Backward exponential estimate on `Q x v` for all `n : ℕ` (including `n = 0`). -/
lemma HasGeneralizedHyperbolicityWith.norm_fderiv_zpow_unstable_le
    (h : HasGeneralizedHyperbolicityWith f P Q C lam) (x : E) (n : ℕ) (v : E) :
    ‖fderiv ℝ ⇑(f ^ (-(n : ℤ))) x (Q x v)‖ ≤ C * lam ^ n * ‖Q x v‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hid : (⇑(1 : E ≃ₜ E) : E → E) = id := rfl
    simp only [Nat.cast_zero, neg_zero, zpow_zero, hid, fderiv_id, ContinuousLinearMap.id_apply]
    exact norm_proj_le_mul_const_pow_zero (h.isIdempotentElem_unstable x)
      (h.norm_unstable_proj_le x) v
  · exact h.2.2.2.2.2.2.2.2 x n hn v

end GeneralizedHyperbolicityAPI

end GeneralizedHyperbolicity

/-! ### Section 3: Sequence generalized hyperbolicity -/
section SequenceGeneralizedHyperbolicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Forward sequence cocycle product $A_{k + n - 1} \circ \cdots \circ A_k$ of length `n`
starting at index `k : ℤ`. -/
noncomputable def seqCocycleFwd (A : ℤ → (E ≃L[ℝ] E)) (k : ℤ) : ℕ → (E ≃L[ℝ] E)
  | 0 => ContinuousLinearEquiv.refl ℝ E
  | n + 1 => (seqCocycleFwd A k n).trans (A (k + n))

@[simp, grind =]
lemma seqCocycleFwd_zero (A : ℤ → (E ≃L[ℝ] E)) (k : ℤ) :
    seqCocycleFwd A k 0 = ContinuousLinearEquiv.refl ℝ E := by rfl

@[simp, grind =]
lemma seqCocycleFwd_succ (A : ℤ → (E ≃L[ℝ] E)) (k : ℤ) (n : ℕ) (v : E) :
    seqCocycleFwd A k (n + 1) v = A (k + n) (seqCocycleFwd A k n v) := by rfl

/-- Left-step decomposition for `PaperLib.Dynamics.seqCocycleFwd`: applies `A k` first, then shifts
`k` by `1`. -/
lemma seqCocycleFwd_succ_left (A : ℤ → (E ≃L[ℝ] E)) (k : ℤ) (n : ℕ) :
    seqCocycleFwd A k (n + 1) = (A k).trans (seqCocycleFwd A (k + 1) n) := by
  induction n with
  | zero =>
    ext v
    simp [seqCocycleFwd]
  | succ n ih =>
    ext v
    change A (k + ((n + 1 : ℕ) : ℤ)) (seqCocycleFwd A k (n + 1) v) =
      A (k + 1 + (n : ℤ)) (seqCocycleFwd A (k + 1) n (A k v))
    have hstep := congrArg (fun T : E ≃L[ℝ] E ↦ T v) ih
    change seqCocycleFwd A k (n + 1) v = seqCocycleFwd A (k + 1) n (A k v) at hstep
    rw [hstep, show k + ((n + 1 : ℕ) : ℤ) = k + 1 + (n : ℤ) by push_cast; ring]

/-- Composition law for `PaperLib.Dynamics.seqCocycleFwd`. -/
lemma seqCocycleFwd_add (A : ℤ → (E ≃L[ℝ] E)) (k : ℤ) (m n : ℕ) :
    seqCocycleFwd A k (m + n) = (seqCocycleFwd A k m).trans (seqCocycleFwd A (k + m) n) := by
  induction n with
  | zero =>
    ext v
    simp
  | succ n ih =>
    ext v
    rw [← add_assoc, seqCocycleFwd_succ, ih]
    simp only [ContinuousLinearEquiv.trans_apply, seqCocycleFwd_succ]
    congr 2
    push_cast
    ring

/-- Backward sequence cocycle product $A_{k - n}^{-1} \circ \cdots \circ A_{k - 1}^{-1}$ of
length `n` starting at index `k : ℤ`. -/
noncomputable def seqCocycleBwd (A : ℤ → (E ≃L[ℝ] E)) (k : ℤ) : ℕ → (E ≃L[ℝ] E)
  | 0 => ContinuousLinearEquiv.refl ℝ E
  | n + 1 => (seqCocycleBwd A k n).trans (A (k - ((n + 1 : ℕ) : ℤ))).symm

@[simp, grind =]
lemma seqCocycleBwd_zero (A : ℤ → (E ≃L[ℝ] E)) (k : ℤ) :
    seqCocycleBwd A k 0 = ContinuousLinearEquiv.refl ℝ E := by rfl

@[simp, grind =]
lemma seqCocycleBwd_succ (A : ℤ → (E ≃L[ℝ] E)) (k : ℤ) (n : ℕ) (v : E) :
    seqCocycleBwd A k (n + 1) v =
      (A (k - ((n + 1 : ℕ) : ℤ))).symm (seqCocycleBwd A k n v) := by rfl

/-- Relationship between `PaperLib.Dynamics.seqCocycleBwd` and the inverse of
`PaperLib.Dynamics.seqCocycleFwd`. -/
lemma seqCocycleBwd_eq_symm_seqCocycleFwd (A : ℤ → (E ≃L[ℝ] E)) (k : ℤ) (n : ℕ) :
    seqCocycleBwd A k n = (seqCocycleFwd A (k - n) n).symm := by
  induction n with
  | zero =>
    ext v
    simp
  | succ n ih =>
    have hleft := seqCocycleFwd_succ_left A (k - ((n + 1 : ℕ) : ℤ)) n
    have hidx : k - ((n + 1 : ℕ) : ℤ) + 1 = k - (n : ℤ) := by push_cast; ring
    rw [hidx] at hleft
    ext v
    rw [seqCocycleBwd_succ, ih, hleft]
    simp

/-- Left-step decomposition for `PaperLib.Dynamics.seqCocycleBwd`. -/
lemma seqCocycleBwd_succ_left (A : ℤ → (E ≃L[ℝ] E)) (k : ℤ) (n : ℕ) :
    seqCocycleBwd A k (n + 1) = (A (k - 1)).symm.trans (seqCocycleBwd A (k - 1) n) := by
  rw [seqCocycleBwd_eq_symm_seqCocycleFwd, seqCocycleBwd_eq_symm_seqCocycleFwd]
  have heq : k - ((n + 1 : ℕ) : ℤ) + (n : ℤ) = k - 1 := by push_cast; ring
  have hadd := seqCocycleFwd_add A (k - ((n + 1 : ℕ) : ℤ)) n 1
  rw [heq] at hadd
  ext v
  rw [hadd]
  have h1 : seqCocycleFwd A (k - 1) 1 = A (k - 1) := by
    ext w
    rw [show (1 : ℕ) = 0 + 1 from rfl, seqCocycleFwd_succ, seqCocycleFwd_zero,
      ContinuousLinearEquiv.refl_apply, Nat.cast_zero, add_zero]
  rw [ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.trans_apply, h1]
  congr 2
  push_cast
  ring_nf

/-- Explicit-projection generalized hyperbolicity for a sequence `A : ℤ → (E ≃L[ℝ] E)` of
continuous linear automorphisms. -/
def HasSeqGeneralizedHyperbolicityWith (A : ℤ → (E ≃L[ℝ] E)) (P Q : ℤ → E →L[ℝ] E)
    (C lam : ℝ) : Prop :=
  0 < C ∧ 0 < lam ∧ lam < 1 ∧
    (∀ k : ℤ, IsIdempotentElem (P k) ∧ IsIdempotentElem (Q k) ∧ P k + Q k = 1 ∧
      ‖P k‖ ≤ C ∧ ‖Q k‖ ≤ C) ∧
    (∀ (k : ℤ) (v : E), P (k + 1) (A k (P k v)) = A k (P k v)) ∧
    (∀ (k : ℤ) (v : E), Q k ((A k).symm (Q (k + 1) v)) = (A k).symm (Q (k + 1) v)) ∧
    (∀ (k : ℤ) (n : ℕ) (v : E), ‖seqCocycleFwd A k n (P k v)‖ ≤ C * lam ^ n * ‖P k v‖) ∧
    (∀ (k : ℤ) (n : ℕ) (v : E), ‖seqCocycleBwd A k n (Q k v)‖ ≤ C * lam ^ n * ‖Q k v‖)

/-- Definitional equality for `PaperLib.Dynamics.HasSeqGeneralizedHyperbolicityWith`. -/
lemma hasSeqGeneralizedHyperbolicityWith_def (A : ℤ → (E ≃L[ℝ] E)) (P Q : ℤ → E →L[ℝ] E)
    (C lam : ℝ) :
    HasSeqGeneralizedHyperbolicityWith A P Q C lam =
      (0 < C ∧ 0 < lam ∧ lam < 1 ∧
        (∀ k : ℤ, IsIdempotentElem (P k) ∧ IsIdempotentElem (Q k) ∧ P k + Q k = 1 ∧
          ‖P k‖ ≤ C ∧ ‖Q k‖ ≤ C) ∧
        (∀ (k : ℤ) (v : E), P (k + 1) (A k (P k v)) = A k (P k v)) ∧
        (∀ (k : ℤ) (v : E), Q k ((A k).symm (Q (k + 1) v)) = (A k).symm (Q (k + 1) v)) ∧
        (∀ (k : ℤ) (n : ℕ) (v : E), ‖seqCocycleFwd A k n (P k v)‖ ≤ C * lam ^ n * ‖P k v‖) ∧
        (∀ (k : ℤ) (n : ℕ) (v : E),
          ‖seqCocycleBwd A k n (Q k v)‖ ≤ C * lam ^ n * ‖Q k v‖)) := by rfl

lemma hasSeqGeneralizedHyperbolicityWith_iff {A : ℤ → (E ≃L[ℝ] E)} {P Q : ℤ → E →L[ℝ] E}
    {C lam : ℝ} :
    HasSeqGeneralizedHyperbolicityWith A P Q C lam ↔
      0 < C ∧ 0 < lam ∧ lam < 1 ∧
        (∀ k : ℤ, IsIdempotentElem (P k) ∧ IsIdempotentElem (Q k) ∧ P k + Q k = 1 ∧
          ‖P k‖ ≤ C ∧ ‖Q k‖ ≤ C) ∧
        (∀ (k : ℤ) (v : E), P (k + 1) (A k (P k v)) = A k (P k v)) ∧
        (∀ (k : ℤ) (v : E), Q k ((A k).symm (Q (k + 1) v)) = (A k).symm (Q (k + 1) v)) ∧
        (∀ (k : ℤ) (n : ℕ) (v : E), ‖seqCocycleFwd A k n (P k v)‖ ≤ C * lam ^ n * ‖P k v‖) ∧
        (∀ (k : ℤ) (n : ℕ) (v : E),
          ‖seqCocycleBwd A k n (Q k v)‖ ≤ C * lam ^ n * ‖Q k v‖) := Iff.rfl

/-- Existential generalized hyperbolicity for a sequence `A : ℤ → (E ≃L[ℝ] E)`. -/
def HasSeqGeneralizedHyperbolicity (A : ℤ → (E ≃L[ℝ] E)) : Prop :=
  ∃ P Q C lam, HasSeqGeneralizedHyperbolicityWith A P Q C lam

/-- Definitional equality for `PaperLib.Dynamics.HasSeqGeneralizedHyperbolicity`. -/
lemma hasSeqGeneralizedHyperbolicity_def (A : ℤ → (E ≃L[ℝ] E)) :
    HasSeqGeneralizedHyperbolicity A =
      ∃ P Q C lam, HasSeqGeneralizedHyperbolicityWith A P Q C lam := by rfl

lemma hasSeqGeneralizedHyperbolicity_iff {A : ℤ → (E ≃L[ℝ] E)} :
    HasSeqGeneralizedHyperbolicity A ↔
      ∃ P Q C lam, HasSeqGeneralizedHyperbolicityWith A P Q C lam := Iff.rfl

/-- Explicit-projection $m$-periodic generalized hyperbolicity (`0 < m`) for an $m$-periodic
sequence `A : ℤ → (E ≃L[ℝ] E)` with $m$-periodic projections `P` and `Q`. -/
def HasPeriodicSeqGeneralizedHyperbolicityWith (m : ℕ) (A : ℤ → (E ≃L[ℝ] E))
    (P Q : ℤ → E →L[ℝ] E) (C lam : ℝ) : Prop :=
  0 < m ∧ (∀ k : ℤ, A (k + (m : ℤ)) = A k) ∧ (∀ k : ℤ, P (k + (m : ℤ)) = P k) ∧
    (∀ k : ℤ, Q (k + (m : ℤ)) = Q k) ∧ HasSeqGeneralizedHyperbolicityWith A P Q C lam

/-- Definitional equality for `PaperLib.Dynamics.HasPeriodicSeqGeneralizedHyperbolicityWith`. -/
lemma hasPeriodicSeqGeneralizedHyperbolicityWith_def (m : ℕ) (A : ℤ → (E ≃L[ℝ] E))
    (P Q : ℤ → E →L[ℝ] E) (C lam : ℝ) :
    HasPeriodicSeqGeneralizedHyperbolicityWith m A P Q C lam =
      (0 < m ∧ (∀ k : ℤ, A (k + (m : ℤ)) = A k) ∧ (∀ k : ℤ, P (k + (m : ℤ)) = P k) ∧
        (∀ k : ℤ, Q (k + (m : ℤ)) = Q k) ∧
        HasSeqGeneralizedHyperbolicityWith A P Q C lam) := by rfl

lemma hasPeriodicSeqGeneralizedHyperbolicityWith_iff {m : ℕ} {A : ℤ → (E ≃L[ℝ] E)}
    {P Q : ℤ → E →L[ℝ] E} {C lam : ℝ} :
    HasPeriodicSeqGeneralizedHyperbolicityWith m A P Q C lam ↔
      0 < m ∧ (∀ k : ℤ, A (k + (m : ℤ)) = A k) ∧ (∀ k : ℤ, P (k + (m : ℤ)) = P k) ∧
        (∀ k : ℤ, Q (k + (m : ℤ)) = Q k) ∧
        HasSeqGeneralizedHyperbolicityWith A P Q C lam := Iff.rfl

/-- Existential $m$-periodic sequence generalized hyperbolicity. -/
def HasPeriodicSeqGeneralizedHyperbolicity (m : ℕ) (A : ℤ → (E ≃L[ℝ] E)) : Prop :=
  ∃ P Q C lam, HasPeriodicSeqGeneralizedHyperbolicityWith m A P Q C lam

/-- Definitional equality for `PaperLib.Dynamics.HasPeriodicSeqGeneralizedHyperbolicity`. -/
lemma hasPeriodicSeqGeneralizedHyperbolicity_def (m : ℕ) (A : ℤ → (E ≃L[ℝ] E)) :
    HasPeriodicSeqGeneralizedHyperbolicity m A =
      ∃ P Q C lam, HasPeriodicSeqGeneralizedHyperbolicityWith m A P Q C lam := by rfl

lemma hasPeriodicSeqGeneralizedHyperbolicity_iff {m : ℕ} {A : ℤ → (E ≃L[ℝ] E)} :
    HasPeriodicSeqGeneralizedHyperbolicity m A ↔
      ∃ P Q C lam, HasPeriodicSeqGeneralizedHyperbolicityWith m A P Q C lam := Iff.rfl

section SeqGeneralizedHyperbolicityAPI

variable {m : ℕ} {A : ℤ → (E ≃L[ℝ] E)} {P Q : ℤ → E →L[ℝ] E} {C lam : ℝ}

lemma HasSeqGeneralizedHyperbolicityWith.hasSeqGeneralizedHyperbolicity
    (h : HasSeqGeneralizedHyperbolicityWith A P Q C lam) :
    HasSeqGeneralizedHyperbolicity A := ⟨P, Q, C, lam, h⟩
lemma HasSeqGeneralizedHyperbolicityWith.const_pos
    (h : HasSeqGeneralizedHyperbolicityWith A P Q C lam) : 0 < C := h.1
lemma HasSeqGeneralizedHyperbolicityWith.rate_pos
    (h : HasSeqGeneralizedHyperbolicityWith A P Q C lam) : 0 < lam := h.2.1
lemma HasSeqGeneralizedHyperbolicityWith.rate_lt_one
    (h : HasSeqGeneralizedHyperbolicityWith A P Q C lam) : lam < 1 := h.2.2.1
lemma HasSeqGeneralizedHyperbolicityWith.isIdempotentElem_stable
    (h : HasSeqGeneralizedHyperbolicityWith A P Q C lam) (k : ℤ) :
    IsIdempotentElem (P k) := (h.2.2.2.1 k).1
lemma HasSeqGeneralizedHyperbolicityWith.isIdempotentElem_unstable
    (h : HasSeqGeneralizedHyperbolicityWith A P Q C lam) (k : ℤ) :
    IsIdempotentElem (Q k) := (h.2.2.2.1 k).2.1
lemma HasSeqGeneralizedHyperbolicityWith.proj_add_proj_eq_one
    (h : HasSeqGeneralizedHyperbolicityWith A P Q C lam) (k : ℤ) :
    P k + Q k = 1 := (h.2.2.2.1 k).2.2.1
lemma HasSeqGeneralizedHyperbolicityWith.norm_stable_proj_le
    (h : HasSeqGeneralizedHyperbolicityWith A P Q C lam) (k : ℤ) :
    ‖P k‖ ≤ C := (h.2.2.2.1 k).2.2.2.1
lemma HasSeqGeneralizedHyperbolicityWith.norm_unstable_proj_le
    (h : HasSeqGeneralizedHyperbolicityWith A P Q C lam) (k : ℤ) :
    ‖Q k‖ ≤ C := (h.2.2.2.1 k).2.2.2.2
/-- Direct-sum splitting `E_k^s ⊕ E_k^u = E` at every index `k : ℤ`. -/
lemma HasSeqGeneralizedHyperbolicityWith.isCompl
    (h : HasSeqGeneralizedHyperbolicityWith A P Q C lam) (k : ℤ) :
    IsCompl (LinearMap.range (P k : E →ₗ[ℝ] E)) (LinearMap.range (Q k : E →ₗ[ℝ] E)) :=
  isCompl_range_of_idempotent_add_eq_one (h.isIdempotentElem_stable k) (h.proj_add_proj_eq_one k)
lemma HasSeqGeneralizedHyperbolicityWith.stable_invariant
    (h : HasSeqGeneralizedHyperbolicityWith A P Q C lam) (k : ℤ) (v : E) :
    P (k + 1) (A k (P k v)) = A k (P k v) := h.2.2.2.2.1 k v
lemma HasSeqGeneralizedHyperbolicityWith.unstable_invariant
    (h : HasSeqGeneralizedHyperbolicityWith A P Q C lam) (k : ℤ) (v : E) :
    Q k ((A k).symm (Q (k + 1) v)) = (A k).symm (Q (k + 1) v) := h.2.2.2.2.2.1 k v
lemma HasSeqGeneralizedHyperbolicityWith.norm_seqCocycleFwd_stable_le
    (h : HasSeqGeneralizedHyperbolicityWith A P Q C lam) (k : ℤ) (n : ℕ) (v : E) :
    ‖seqCocycleFwd A k n (P k v)‖ ≤ C * lam ^ n * ‖P k v‖ := h.2.2.2.2.2.2.1 k n v
lemma HasSeqGeneralizedHyperbolicityWith.norm_seqCocycleBwd_unstable_le
    (h : HasSeqGeneralizedHyperbolicityWith A P Q C lam) (k : ℤ) (n : ℕ) (v : E) :
    ‖seqCocycleBwd A k n (Q k v)‖ ≤ C * lam ^ n * ‖Q k v‖ := h.2.2.2.2.2.2.2 k n v

/-- Forward invariance of the stable projections along `seqCocycleFwd`. -/
lemma HasSeqGeneralizedHyperbolicityWith.seqCocycleFwd_stable_proj_eq
    (h : HasSeqGeneralizedHyperbolicityWith A P Q C lam) (k : ℤ) (n : ℕ) (v : E) :
    P (k + n) (seqCocycleFwd A k n (P k v)) = seqCocycleFwd A k n (P k v) := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, add_zero, seqCocycleFwd_zero,
      ContinuousLinearEquiv.refl_apply, mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun (h.isIdempotentElem_stable k).eq v
  | succ n ih =>
    rw [seqCocycleFwd_succ, ← ih, show k + ((n + 1 : ℕ) : ℤ) = (k + (n : ℤ)) + 1 by push_cast; ring]
    exact h.stable_invariant (k + n) (seqCocycleFwd A k n (P k v))

/-- Backward invariance of the unstable projections along `seqCocycleBwd`. -/
lemma HasSeqGeneralizedHyperbolicityWith.seqCocycleBwd_unstable_proj_eq
    (h : HasSeqGeneralizedHyperbolicityWith A P Q C lam) (k : ℤ) (n : ℕ) (v : E) :
    Q (k - n) (seqCocycleBwd A k n (Q k v)) = seqCocycleBwd A k n (Q k v) := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, sub_zero, seqCocycleBwd_zero,
      ContinuousLinearEquiv.refl_apply, mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun (h.isIdempotentElem_unstable k).eq v
  | succ n ih =>
    rw [seqCocycleBwd_succ, ← ih]
    have hinv := h.unstable_invariant (k - ((n + 1 : ℕ) : ℤ)) (seqCocycleBwd A k n (Q k v))
    rwa [show k - ((n + 1 : ℕ) : ℤ) + 1 = k - (n : ℤ) by push_cast; ring] at hinv

lemma HasPeriodicSeqGeneralizedHyperbolicityWith.hasPeriodicSeqGeneralizedHyperbolicity
    (h : HasPeriodicSeqGeneralizedHyperbolicityWith m A P Q C lam) :
    HasPeriodicSeqGeneralizedHyperbolicity m A := ⟨P, Q, C, lam, h⟩
lemma HasPeriodicSeqGeneralizedHyperbolicityWith.pos_period
    (h : HasPeriodicSeqGeneralizedHyperbolicityWith m A P Q C lam) : 0 < m := h.1
lemma HasPeriodicSeqGeneralizedHyperbolicityWith.periodic_op
    (h : HasPeriodicSeqGeneralizedHyperbolicityWith m A P Q C lam) (k : ℤ) :
    A (k + (m : ℤ)) = A k := h.2.1 k
lemma HasPeriodicSeqGeneralizedHyperbolicityWith.periodic_stable_proj
    (h : HasPeriodicSeqGeneralizedHyperbolicityWith m A P Q C lam) (k : ℤ) :
    P (k + (m : ℤ)) = P k := h.2.2.1 k
lemma HasPeriodicSeqGeneralizedHyperbolicityWith.periodic_unstable_proj
    (h : HasPeriodicSeqGeneralizedHyperbolicityWith m A P Q C lam) (k : ℤ) :
    Q (k + (m : ℤ)) = Q k := h.2.2.2.1 k
lemma HasPeriodicSeqGeneralizedHyperbolicityWith.hasSeqGeneralizedHyperbolicityWith
    (h : HasPeriodicSeqGeneralizedHyperbolicityWith m A P Q C lam) :
    HasSeqGeneralizedHyperbolicityWith A P Q C lam := h.2.2.2.2
lemma HasPeriodicSeqGeneralizedHyperbolicity.hasSeqGeneralizedHyperbolicity
    (h : HasPeriodicSeqGeneralizedHyperbolicity m A) : HasSeqGeneralizedHyperbolicity A :=
  let ⟨P, Q, C, lam, hp⟩ := h
  ⟨P, Q, C, lam, hp.hasSeqGeneralizedHyperbolicityWith⟩

end SeqGeneralizedHyperbolicityAPI

end SequenceGeneralizedHyperbolicity

/-! ### Section 4: Cocycle generalized hyperbolicity and bridges -/
section CocycleGeneralizedHyperbolicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cocycle product $A_\alpha^n(x)$ for $n \in \mathbb{Z}$ over a homeomorphism `α : E ≃ₜ E` and
generator `A : E → (E ≃L[ℝ] E)`. -/
noncomputable def cocycleProd (α : E ≃ₜ E) (A : E → (E ≃L[ℝ] E)) (x : E) : ℤ → (E →L[ℝ] E)
  | Int.ofNat n => (seqCocycleFwd (fun k ↦ A ((α ^ k) x)) 0 n : E →L[ℝ] E)
  | Int.negSucc n => (seqCocycleBwd (fun k ↦ A ((α ^ k) x)) 0 (n + 1) : E →L[ℝ] E)

/-- Definitional equality for `PaperLib.Dynamics.cocycleProd`. -/
lemma cocycleProd_def (α : E ≃ₜ E) (A : E → (E ≃L[ℝ] E)) (x : E) :
    cocycleProd α A x = fun n : ℤ ↦ match n with
      | Int.ofNat k => (seqCocycleFwd (fun j ↦ A ((α ^ j) x)) 0 k : E →L[ℝ] E)
      | Int.negSucc k => (seqCocycleBwd (fun j ↦ A ((α ^ j) x)) 0 (k + 1) : E →L[ℝ] E) := by rfl

lemma cocycleProd_natCast (α : E ≃ₜ E) (A : E → (E ≃L[ℝ] E)) (x : E) (n : ℕ) :
    cocycleProd α A x (n : ℤ) = (seqCocycleFwd (fun k ↦ A ((α ^ k) x)) 0 n : E →L[ℝ] E) := by rfl

lemma cocycleProd_neg_natCast (α : E ≃ₜ E) (A : E → (E ≃L[ℝ] E)) (x : E) (n : ℕ) :
    cocycleProd α A x (-(n : ℤ)) =
      (seqCocycleBwd (fun k ↦ A ((α ^ k) x)) 0 n : E →L[ℝ] E) := by
  cases n with
  | zero => rfl
  | succ n => rfl

@[simp]
lemma cocycleProd_zero (α : E ≃ₜ E) (A : E → (E ≃L[ℝ] E)) (x : E) :
    cocycleProd α A x 0 = 1 := by rfl

@[simp]
lemma cocycleProd_one (α : E ≃ₜ E) (A : E → (E ≃L[ℝ] E)) (x : E) :
    cocycleProd α A x 1 = (A x : E →L[ℝ] E) := by
  change cocycleProd α A x ((1 : ℕ) : ℤ) = (A x : E →L[ℝ] E)
  rw [cocycleProd_natCast]
  ext v
  rw [show (1 : ℕ) = 0 + 1 from rfl]
  simp

@[simp]
lemma cocycleProd_neg_one (α : E ≃ₜ E) (A : E → (E ≃L[ℝ] E)) (x : E) :
    cocycleProd α A x (-1) = ((A (α.symm x)).symm : E →L[ℝ] E) := by
  ext v
  have h1 : cocycleProd α A x (-((1 : ℕ) : ℤ)) =
      (seqCocycleBwd (fun k ↦ A ((α ^ k) x)) 0 1 : E →L[ℝ] E) :=
    cocycleProd_neg_natCast α A x 1
  simpa [zpow_neg_one] using DFunLike.congr_fun h1 v

/-- Forward step formula for `PaperLib.Dynamics.cocycleProd` at nonnegative integers. -/
lemma cocycleProd_natCast_succ (α : E ≃ₜ E) (A : E → (E ≃L[ℝ] E)) (x : E) (n : ℕ) :
    cocycleProd α A x ((n + 1 : ℕ) : ℤ) =
      (A ((α ^ (n : ℤ)) x) : E →L[ℝ] E).comp (cocycleProd α A x (n : ℤ)) := by
  ext v
  rw [cocycleProd_natCast, cocycleProd_natCast]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, seqCocycleFwd_succ,
    zero_add]

lemma cocycleProd_neg_natCast_succ (α : E ≃ₜ E) (A : E → (E ≃L[ℝ] E)) (x : E) (n : ℕ) :
    cocycleProd α A x (-((n + 1 : ℕ) : ℤ)) =
      ((A ((α ^ (-((n + 1 : ℕ) : ℤ))) x)).symm : E →L[ℝ] E).comp
        (cocycleProd α A x (-(n : ℤ))) := by
  ext v
  rw [cocycleProd_neg_natCast, cocycleProd_neg_natCast]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, seqCocycleBwd_succ,
    zero_sub]

/-- Forward integer step identity `A_α^{m + 1}(x) = A(α^m x) ∘ A_α^m(x)` for all `m : ℤ`. -/
lemma cocycleProd_succ_int (α : E ≃ₜ E) (A : E → (E ≃L[ℝ] E)) (x : E) (m : ℤ) :
    cocycleProd α A x (m + 1) =
      (A ((α ^ m) x) : E →L[ℝ] E).comp (cocycleProd α A x m) := by
  cases m with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, ← Nat.cast_succ] using cocycleProd_natCast_succ α A x k
  | negSucc k =>
    have hk : Int.negSucc k + 1 = -(k : ℤ) := by rw [Int.negSucc_eq]; ring
    have hk1 : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by rw [Int.negSucc_eq]; push_cast; rfl
    rw [hk, hk1, cocycleProd_neg_natCast_succ, ← ContinuousLinearMap.comp_assoc]
    have hid : (A ((α ^ (-((k + 1 : ℕ) : ℤ))) x) : E →L[ℝ] E).comp
        ((A ((α ^ (-((k + 1 : ℕ) : ℤ))) x)).symm : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
      ext v; simp
    rw [hid, ContinuousLinearMap.id_comp]

/-- Backward integer step identity `A_α^{m - 1}(x) = A(α^{m - 1} x)⁻¹ ∘ A_α^m(x)` for all
`m : ℤ`. -/
lemma cocycleProd_sub_one_int (α : E ≃ₜ E) (A : E → (E ≃L[ℝ] E)) (x : E) (m : ℤ) :
    cocycleProd α A x (m - 1) =
      ((A ((α ^ (m - 1)) x)).symm : E →L[ℝ] E).comp (cocycleProd α A x m) := by
  have hsucc := cocycleProd_succ_int α A x (m - 1)
  rw [sub_add_cancel] at hsucc
  rw [hsucc, ← ContinuousLinearMap.comp_assoc]
  have hid : ((A ((α ^ (m - 1)) x)).symm : E →L[ℝ] E).comp
      (A ((α ^ (m - 1)) x) : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
    ext v; simp
  rw [hid, ContinuousLinearMap.id_comp]

/-- Cocycle composition law `A_α^n(α^m x) ∘ A_α^m(x) = A_α^{m + n}(x)` for all `m, n : ℤ`. -/
lemma cocycleProd_add (α : E ≃ₜ E) (A : E → (E ≃L[ℝ] E)) (x : E) (m n : ℤ) :
    (cocycleProd α A ((α ^ m) x) n).comp (cocycleProd α A x m) = cocycleProd α A x (m + n) := by
  induction n using Int.induction_on with
  | zero => ext v; simp
  | succ k ih =>
    have hz : ((α ^ (k : ℤ)) ((α ^ m) x)) = (α ^ (m + (k : ℤ))) x := by
      rw [add_comm m (k : ℤ), zpow_add, Homeomorph.mul_apply]
    rw [cocycleProd_succ_int, ContinuousLinearMap.comp_assoc, ih, hz, ← add_assoc,
      ← cocycleProd_succ_int]
  | pred k ih =>
    have hz : ((α ^ (-(k : ℤ) - 1)) ((α ^ m) x)) = (α ^ (m + -(k : ℤ) - 1)) x := by
      rw [show m + -(k : ℤ) - 1 = (-(k : ℤ) - 1) + m by ring, zpow_add, Homeomorph.mul_apply]
    rw [cocycleProd_sub_one_int, ContinuousLinearMap.comp_assoc, ih, hz,
      ← cocycleProd_sub_one_int, add_sub_assoc]

/-- Explicit-projection cocycle generalized hyperbolicity for a linear cocycle `(α, A)`. -/
def HasCocycleGeneralizedHyperbolicityWith (α : E ≃ₜ E) (A : E → (E ≃L[ℝ] E))
    (P Q : E → E →L[ℝ] E) (C lam : ℝ) : Prop :=
  0 < C ∧ 0 < lam ∧ lam < 1 ∧
    (∀ x : E, IsIdempotentElem (P x) ∧ IsIdempotentElem (Q x) ∧ P x + Q x = 1 ∧
      ‖P x‖ ≤ C ∧ ‖Q x‖ ≤ C) ∧
    (∀ x v : E, P (α x) (A x (P x v)) = A x (P x v)) ∧
    (∀ x v : E, Q x ((A x).symm (Q (α x) v)) = (A x).symm (Q (α x) v)) ∧
    (∀ (x : E) (n : ℕ), 0 < n → ∀ v : E,
      ‖cocycleProd α A x (n : ℤ) (P x v)‖ ≤ C * lam ^ n * ‖P x v‖) ∧
    (∀ (x : E) (n : ℕ), 0 < n → ∀ v : E,
      ‖cocycleProd α A x (-(n : ℤ)) (Q x v)‖ ≤ C * lam ^ n * ‖Q x v‖)

/-- Definitional equality for `PaperLib.Dynamics.HasCocycleGeneralizedHyperbolicityWith`. -/
lemma hasCocycleGeneralizedHyperbolicityWith_def (α : E ≃ₜ E) (A : E → (E ≃L[ℝ] E))
    (P Q : E → E →L[ℝ] E) (C lam : ℝ) :
    HasCocycleGeneralizedHyperbolicityWith α A P Q C lam =
      (0 < C ∧ 0 < lam ∧ lam < 1 ∧
        (∀ x : E, IsIdempotentElem (P x) ∧ IsIdempotentElem (Q x) ∧ P x + Q x = 1 ∧
          ‖P x‖ ≤ C ∧ ‖Q x‖ ≤ C) ∧
        (∀ x v : E, P (α x) (A x (P x v)) = A x (P x v)) ∧
        (∀ x v : E, Q x ((A x).symm (Q (α x) v)) = (A x).symm (Q (α x) v)) ∧
        (∀ (x : E) (n : ℕ), 0 < n → ∀ v : E,
          ‖cocycleProd α A x (n : ℤ) (P x v)‖ ≤ C * lam ^ n * ‖P x v‖) ∧
        (∀ (x : E) (n : ℕ), 0 < n → ∀ v : E,
          ‖cocycleProd α A x (-(n : ℤ)) (Q x v)‖ ≤ C * lam ^ n * ‖Q x v‖)) := by rfl

@[grind =]
lemma hasCocycleGeneralizedHyperbolicityWith_iff {α : E ≃ₜ E} {A : E → (E ≃L[ℝ] E)}
    {P Q : E → E →L[ℝ] E} {C lam : ℝ} :
    HasCocycleGeneralizedHyperbolicityWith α A P Q C lam ↔
      0 < C ∧ 0 < lam ∧ lam < 1 ∧
        (∀ x : E, IsIdempotentElem (P x) ∧ IsIdempotentElem (Q x) ∧ P x + Q x = 1 ∧
          ‖P x‖ ≤ C ∧ ‖Q x‖ ≤ C) ∧
        (∀ x v : E, P (α x) (A x (P x v)) = A x (P x v)) ∧
        (∀ x v : E, Q x ((A x).symm (Q (α x) v)) = (A x).symm (Q (α x) v)) ∧
        (∀ (x : E) (n : ℕ), 0 < n → ∀ v : E,
          ‖cocycleProd α A x (n : ℤ) (P x v)‖ ≤ C * lam ^ n * ‖P x v‖) ∧
        (∀ (x : E) (n : ℕ), 0 < n → ∀ v : E,
          ‖cocycleProd α A x (-(n : ℤ)) (Q x v)‖ ≤ C * lam ^ n * ‖Q x v‖) := Iff.rfl

/-- Existential cocycle generalized hyperbolicity for `(α, A)`. -/
def HasCocycleGeneralizedHyperbolicity (α : E ≃ₜ E) (A : E → (E ≃L[ℝ] E)) : Prop :=
  ∃ P Q C lam, HasCocycleGeneralizedHyperbolicityWith α A P Q C lam

/-- Definitional equality for `PaperLib.Dynamics.HasCocycleGeneralizedHyperbolicity`. -/
lemma hasCocycleGeneralizedHyperbolicity_def (α : E ≃ₜ E) (A : E → (E ≃L[ℝ] E)) :
    HasCocycleGeneralizedHyperbolicity α A =
      ∃ P Q C lam, HasCocycleGeneralizedHyperbolicityWith α A P Q C lam := by rfl

@[grind =]
lemma hasCocycleGeneralizedHyperbolicity_iff {α : E ≃ₜ E} {A : E → (E ≃L[ℝ] E)} :
    HasCocycleGeneralizedHyperbolicity α A ↔
      ∃ P Q C lam, HasCocycleGeneralizedHyperbolicityWith α A P Q C lam := Iff.rfl

section CocycleAPI

variable {α : E ≃ₜ E} {A : E → (E ≃L[ℝ] E)} {P Q : E → E →L[ℝ] E} {C lam : ℝ}

lemma HasCocycleGeneralizedHyperbolicityWith.hasCocycleGeneralizedHyperbolicity
    (h : HasCocycleGeneralizedHyperbolicityWith α A P Q C lam) :
    HasCocycleGeneralizedHyperbolicity α A := ⟨P, Q, C, lam, h⟩
lemma HasCocycleGeneralizedHyperbolicityWith.const_pos
    (h : HasCocycleGeneralizedHyperbolicityWith α A P Q C lam) : 0 < C := h.1
lemma HasCocycleGeneralizedHyperbolicityWith.rate_pos
    (h : HasCocycleGeneralizedHyperbolicityWith α A P Q C lam) : 0 < lam := h.2.1
lemma HasCocycleGeneralizedHyperbolicityWith.rate_lt_one
    (h : HasCocycleGeneralizedHyperbolicityWith α A P Q C lam) : lam < 1 := h.2.2.1
lemma HasCocycleGeneralizedHyperbolicityWith.isIdempotentElem_stable
    (h : HasCocycleGeneralizedHyperbolicityWith α A P Q C lam) (x : E) :
    IsIdempotentElem (P x) := (h.2.2.2.1 x).1
lemma HasCocycleGeneralizedHyperbolicityWith.isIdempotentElem_unstable
    (h : HasCocycleGeneralizedHyperbolicityWith α A P Q C lam) (x : E) :
    IsIdempotentElem (Q x) := (h.2.2.2.1 x).2.1
lemma HasCocycleGeneralizedHyperbolicityWith.proj_add_proj_eq_one
    (h : HasCocycleGeneralizedHyperbolicityWith α A P Q C lam) (x : E) :
    P x + Q x = 1 := (h.2.2.2.1 x).2.2.1
lemma HasCocycleGeneralizedHyperbolicityWith.norm_stable_proj_le
    (h : HasCocycleGeneralizedHyperbolicityWith α A P Q C lam) (x : E) :
    ‖P x‖ ≤ C := (h.2.2.2.1 x).2.2.2.1
lemma HasCocycleGeneralizedHyperbolicityWith.norm_unstable_proj_le
    (h : HasCocycleGeneralizedHyperbolicityWith α A P Q C lam) (x : E) :
    ‖Q x‖ ≤ C := (h.2.2.2.1 x).2.2.2.2
/-- Direct-sum splitting `E_x^s ⊕ E_x^u = E` at every point `x`. -/
lemma HasCocycleGeneralizedHyperbolicityWith.isCompl
    (h : HasCocycleGeneralizedHyperbolicityWith α A P Q C lam) (x : E) :
    IsCompl (LinearMap.range (P x : E →ₗ[ℝ] E)) (LinearMap.range (Q x : E →ₗ[ℝ] E)) :=
  isCompl_range_of_idempotent_add_eq_one (h.isIdempotentElem_stable x) (h.proj_add_proj_eq_one x)
lemma HasCocycleGeneralizedHyperbolicityWith.stable_invariant
    (h : HasCocycleGeneralizedHyperbolicityWith α A P Q C lam) (x v : E) :
    P (α x) (A x (P x v)) = A x (P x v) := h.2.2.2.2.1 x v
lemma HasCocycleGeneralizedHyperbolicityWith.unstable_invariant
    (h : HasCocycleGeneralizedHyperbolicityWith α A P Q C lam) (x v : E) :
    Q x ((A x).symm (Q (α x) v)) = (A x).symm (Q (α x) v) := h.2.2.2.2.2.1 x v

/-- Forward exponential estimate on `P x v` for all `n : ℕ` (including `n = 0`). -/
lemma HasCocycleGeneralizedHyperbolicityWith.norm_cocycleProd_stable_le
    (h : HasCocycleGeneralizedHyperbolicityWith α A P Q C lam) (x : E) (n : ℕ) (v : E) :
    ‖cocycleProd α A x (n : ℤ) (P x v)‖ ≤ C * lam ^ n * ‖P x v‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, cocycleProd_zero, one_apply_eq_self]
    exact norm_proj_le_mul_const_pow_zero (h.isIdempotentElem_stable x)
      (h.norm_stable_proj_le x) v
  · exact h.2.2.2.2.2.2.1 x n hn v

/-- Backward exponential estimate on `Q x v` for all `n : ℕ` (including `n = 0`). -/
lemma HasCocycleGeneralizedHyperbolicityWith.norm_cocycleProd_unstable_le
    (h : HasCocycleGeneralizedHyperbolicityWith α A P Q C lam) (x : E) (n : ℕ) (v : E) :
    ‖cocycleProd α A x (-(n : ℤ)) (Q x v)‖ ≤ C * lam ^ n * ‖Q x v‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, neg_zero, cocycleProd_zero, one_apply_eq_self]
    exact norm_proj_le_mul_const_pow_zero (h.isIdempotentElem_unstable x)
      (h.norm_unstable_proj_le x) v
  · exact h.2.2.2.2.2.2.2 x n hn v

end CocycleAPI

section ChainRuleAndBridges

omit [NormedSpace ℝ E] in
private lemma homeomorph_zpow_succ_nat (f : E ≃ₜ E) (n : ℕ) (x : E) :
    (f ^ ((n + 1 : ℕ) : ℤ)) x = f ((f ^ (n : ℤ)) x) := by
  rw [Nat.cast_add, Nat.cast_one, add_comm, zpow_add, zpow_one, Homeomorph.mul_apply]

omit [NormedSpace ℝ E] in
private lemma homeomorph_zpow_neg_succ_nat (f : E ≃ₜ E) (n : ℕ) (x : E) :
    (f ^ (-((n + 1 : ℕ) : ℤ))) x = f.symm ((f ^ (-(n : ℤ))) x) := by
  rw [Nat.cast_add, Nat.cast_one, neg_add, add_comm, zpow_add, zpow_neg_one, Homeomorph.mul_apply]
  rfl

omit [NormedSpace ℝ E] in
private lemma homeomorph_apply_zpow (f : E ≃ₜ E) (k : ℤ) (x : E) :
    f ((f ^ k) x) = (f ^ (k + 1)) x := by
  rw [add_comm, zpow_add, zpow_one, Homeomorph.mul_apply]

omit [NormedSpace ℝ E] in
private lemma homeomorph_zpow_zpow (f : E ≃ₜ E) (m k : ℤ) (x : E) :
    (f ^ m) ((f ^ k) x) = (f ^ (k + m)) x := by
  rw [add_comm k m, zpow_add, Homeomorph.mul_apply]

/-- Every integer iterate `f ^ m` of a `C¹` diffeomorphism is `C¹`. -/
lemma contDiff_homeomorph_zpow {f : E ≃ₜ E} (hf : ContDiff ℝ 1 f) (hfs : ContDiff ℝ 1 f.symm)
    (m : ℤ) : ContDiff ℝ 1 ⇑(f ^ m) := by
  induction m using Int.induction_on with
  | zero =>
    have hid : (⇑(1 : E ≃ₜ E) : E → E) = id := rfl
    rw [zpow_zero, hid]
    exact contDiff_id
  | succ k ih =>
    have hfun : (⇑(f ^ ((k : ℤ) + 1)) : E → E) = f ∘ ⇑(f ^ (k : ℤ)) := funext fun x ↦ by
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply, comp_apply]
    rw [hfun]
    exact hf.comp ih
  | pred k ih =>
    have hfun : (⇑(f ^ (-(k : ℤ) - 1)) : E → E) = f.symm ∘ ⇑(f ^ (-(k : ℤ))) := funext fun x ↦ by
      rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_neg_one, Homeomorph.mul_apply,
        comp_apply]
      rfl
    rw [hfun]
    exact hfs.comp ih

/-- Chain rule for positive and negative integer iterates of `f`:
`fderiv ℝ ⇑(f ^ m) x = cocycleProd f (fderivEquiv hf) x m`. -/
theorem fderiv_homeomorph_zpow_eq_cocycleProd {f : E ≃ₜ E} {R : ℝ} {r : ℝ → ℝ}
    (hf : IsUniformGlobalC1With f R r) (m : ℤ) (x : E) :
    fderiv ℝ ⇑(f ^ m) x = cocycleProd f (fderivEquiv hf) x m := by
  cases m with
  | ofNat n =>
    induction n with
    | zero =>
      have hid : (⇑(1 : E ≃ₜ E) : E → E) = id := rfl
      change fderiv ℝ ⇑(f ^ (0 : ℤ)) x = cocycleProd f (fderivEquiv hf) x 0
      rw [zpow_zero, hid, fderiv_id, cocycleProd_zero]
      rfl
    | succ n ih =>
      change fderiv ℝ ⇑(f ^ (n : ℤ)) x = cocycleProd f (fderivEquiv hf) x (n : ℤ) at ih
      change fderiv ℝ ⇑(f ^ ((n + 1 : ℕ) : ℤ)) x =
        cocycleProd f (fderivEquiv hf) x ((n + 1 : ℕ) : ℤ)
      have hfun : (⇑(f ^ ((n + 1 : ℕ) : ℤ)) : E → E) = f ∘ ⇑(f ^ (n : ℤ)) :=
        funext fun y ↦ homeomorph_zpow_succ_nat f n y
      have hdiff_n : DifferentiableAt ℝ ⇑(f ^ (n : ℤ)) x :=
        (contDiff_homeomorph_zpow hf.contDiff hf.contDiff_symm (n : ℤ)).differentiable
          one_ne_zero x
      rw [hfun, fderiv_comp x (hf.differentiable _) hdiff_n, ih, cocycleProd_natCast_succ,
        coe_fderivEquiv]
  | negSucc n =>
    induction n with
    | zero =>
      have hfun : (⇑(f ^ (-1 : ℤ)) : E → E) = f.symm := funext fun y ↦ by
        rw [zpow_neg_one]; rfl
      rw [Int.negSucc_eq, Nat.cast_zero, zero_add, hfun, cocycleProd_neg_one,
        coe_fderivEquiv_symm, f.apply_symm_apply]
    | succ n ih =>
      have hn1 : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by rw [Int.negSucc_eq]; push_cast; rfl
      have hn2 : Int.negSucc (n + 1) = -((n + 2 : ℕ) : ℤ) := by rw [Int.negSucc_eq]; push_cast; rfl
      rw [hn1] at ih
      rw [hn2]
      have hfun : (⇑(f ^ (-((n + 2 : ℕ) : ℤ))) : E → E) =
          f.symm ∘ ⇑(f ^ (-((n + 1 : ℕ) : ℤ))) :=
        funext fun y ↦ homeomorph_zpow_neg_succ_nat f (n + 1) y
      have hdiff_n : DifferentiableAt ℝ ⇑(f ^ (-((n + 1 : ℕ) : ℤ))) x :=
        (contDiff_homeomorph_zpow hf.contDiff hf.contDiff_symm
          (-((n + 1 : ℕ) : ℤ))).differentiable one_ne_zero x
      rw [hfun, fderiv_comp x (hf.differentiable_symm _) hdiff_n, ih,
        cocycleProd_neg_natCast_succ (n := n + 1), coe_fderivEquiv_symm, homeomorph_apply_zpow]
      congr 2

private lemma seqCocycleFwd_orbit_eq_cocycleProd {f : E ≃ₜ E} {R : ℝ} {r : ℝ → ℝ}
    (hf : IsUniformGlobalC1With f R r) (x : E) (k : ℤ) (n : ℕ) :
    (seqCocycleFwd (fun j ↦ fderivEquiv hf ((f ^ j) x)) k n : E →L[ℝ] E) =
      cocycleProd f (fderivEquiv hf) ((f ^ k) x) (n : ℤ) := by
  rw [cocycleProd_natCast]
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    ext v
    rw [seqCocycleFwd_succ, seqCocycleFwd_succ, ih, zero_add, homeomorph_zpow_zpow]

private lemma seqCocycleBwd_orbit_eq_cocycleProd {f : E ≃ₜ E} {R : ℝ} {r : ℝ → ℝ}
    (hf : IsUniformGlobalC1With f R r) (x : E) (k : ℤ) (n : ℕ) :
    (seqCocycleBwd (fun j ↦ fderivEquiv hf ((f ^ j) x)) k n : E →L[ℝ] E) =
      cocycleProd f (fderivEquiv hf) ((f ^ k) x) (-(n : ℤ)) := by
  rw [cocycleProd_neg_natCast]
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    ext v
    rw [seqCocycleBwd_succ, seqCocycleBwd_succ, ih, zero_sub, homeomorph_zpow_zpow, sub_eq_add_neg]

/-- Any generalized-hyperbolic diffeomorphism `f ∈ 𝔇(E)` gives a generalized-hyperbolic cocycle
`(f, fderivEquiv hf)` with the same projections and constants. -/
theorem HasGeneralizedHyperbolicityWith.toCocycle {f : E ≃ₜ E} {P Q : E → E →L[ℝ] E}
    {C lam R : ℝ} {r : ℝ → ℝ} (hGH : HasGeneralizedHyperbolicityWith f P Q C lam)
    (hf : IsUniformGlobalC1With f R r) :
    HasCocycleGeneralizedHyperbolicityWith f (fderivEquiv hf) P Q C lam := by
  refine ⟨hGH.const_pos, hGH.rate_pos, hGH.rate_lt_one, hGH.2.2.2.2.1,
    fun x v ↦ ?_, fun x v ↦ ?_, fun x n hn v ↦ ?_, fun x n hn v ↦ ?_⟩
  · simpa only [fderivEquiv_apply] using hGH.stable_invariant x v
  · simpa only [fderivEquiv_symm_apply, f.symm_apply_apply] using hGH.unstable_invariant (f x) v
  · rw [← fderiv_homeomorph_zpow_eq_cocycleProd hf (n : ℤ) x]
    exact hGH.norm_fderiv_zpow_stable_le x n v
  · rw [← fderiv_homeomorph_zpow_eq_cocycleProd hf (-(n : ℤ)) x]
    exact hGH.norm_fderiv_zpow_unstable_le x n v

/-- Existential bridge: if `f` satisfies generalized hyperbolicity and `hf` witnesses
`IsUniformGlobalC1With f R r`, then `(f, fderivEquiv hf)` satisfies cocycle generalized
hyperbolicity. -/
theorem HasGeneralizedHyperbolicity.toCocycle {f : E ≃ₜ E} {R : ℝ} {r : ℝ → ℝ}
    (hGH : HasGeneralizedHyperbolicity f) (hf : IsUniformGlobalC1With f R r) :
    HasCocycleGeneralizedHyperbolicity f (fderivEquiv hf) :=
  let ⟨_, _, _, _, h⟩ := hGH
  (h.toCocycle hf).hasCocycleGeneralizedHyperbolicity

/-- Along any orbit `k ↦ (f ^ k) x` of a generalized-hyperbolic diffeomorphism, the derivative
sequence `k ↦ fderivEquiv hf ((f ^ k) x)` satisfies sequence generalized hyperbolicity with
projections `k ↦ P ((f ^ k) x)` and `k ↦ Q ((f ^ k) x)` and the same constants. -/
theorem HasGeneralizedHyperbolicityWith.orbitSeq {f : E ≃ₜ E} {P Q : E → E →L[ℝ] E}
    {C lam R : ℝ} {r : ℝ → ℝ} (hGH : HasGeneralizedHyperbolicityWith f P Q C lam)
    (hf : IsUniformGlobalC1With f R r) (x : E) :
    HasSeqGeneralizedHyperbolicityWith (fun k : ℤ ↦ fderivEquiv hf ((f ^ k) x))
      (fun k : ℤ ↦ P ((f ^ k) x)) (fun k : ℤ ↦ Q ((f ^ k) x)) C lam := by
  refine ⟨hGH.const_pos, hGH.rate_pos, hGH.rate_lt_one, fun k ↦ hGH.2.2.2.2.1 ((f ^ k) x),
    fun k v ↦ ?_, fun k v ↦ ?_, fun k n v ↦ ?_, fun k n v ↦ ?_⟩
  · simpa only [fderivEquiv_apply, homeomorph_apply_zpow] using
      hGH.stable_invariant ((f ^ k) x) v
  · have hk : f.symm ((f ^ (k + 1)) x) = (f ^ k) x := by
      rw [← homeomorph_apply_zpow f k x, f.symm_apply_apply]
    simpa only [fderivEquiv_symm_apply, homeomorph_apply_zpow, hk] using
      hGH.unstable_invariant ((f ^ (k + 1)) x) v
  · have heq := seqCocycleFwd_orbit_eq_cocycleProd hf x k n
    have hcomp := congrFun (congrArg DFunLike.coe heq) (P ((f ^ k) x) v)
    change seqCocycleFwd (fun j ↦ fderivEquiv hf ((f ^ j) x)) k n (P ((f ^ k) x) v) =
      cocycleProd f (fderivEquiv hf) ((f ^ k) x) (n : ℤ) (P ((f ^ k) x) v) at hcomp
    rw [hcomp, ← fderiv_homeomorph_zpow_eq_cocycleProd hf (n : ℤ) ((f ^ k) x)]
    exact hGH.norm_fderiv_zpow_stable_le ((f ^ k) x) n v
  · have heq := seqCocycleBwd_orbit_eq_cocycleProd hf x k n
    have hcomp := congrFun (congrArg DFunLike.coe heq) (Q ((f ^ k) x) v)
    change seqCocycleBwd (fun j ↦ fderivEquiv hf ((f ^ j) x)) k n (Q ((f ^ k) x) v) =
      cocycleProd f (fderivEquiv hf) ((f ^ k) x) (-(n : ℤ)) (Q ((f ^ k) x) v) at hcomp
    rw [hcomp, ← fderiv_homeomorph_zpow_eq_cocycleProd hf (-(n : ℤ)) ((f ^ k) x)]
    exact hGH.norm_fderiv_zpow_unstable_le ((f ^ k) x) n v

/-- Along any periodic orbit of positive period `m` (`(f ^ (m : ℤ)) x = x`), the derivative
sequence and orbit projections satisfy `m`-periodic sequence generalized hyperbolicity. -/
theorem HasGeneralizedHyperbolicityWith.periodicOrbitSeq {f : E ≃ₜ E} {P Q : E → E →L[ℝ] E}
    {C lam R : ℝ} {r : ℝ → ℝ} (hGH : HasGeneralizedHyperbolicityWith f P Q C lam)
    (hf : IsUniformGlobalC1With f R r) {x : E} {m : ℕ} (hm : 0 < m)
    (hx : (f ^ (m : ℤ)) x = x) :
    HasPeriodicSeqGeneralizedHyperbolicityWith m (fun k : ℤ ↦ fderivEquiv hf ((f ^ k) x))
      (fun k : ℤ ↦ P ((f ^ k) x)) (fun k : ℤ ↦ Q ((f ^ k) x)) C lam := by
  have hper : ∀ k : ℤ, (f ^ (k + (m : ℤ))) x = (f ^ k) x := fun k ↦ by
    rw [zpow_add, Homeomorph.mul_apply, hx]
  refine ⟨hm, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, hGH.orbitSeq hf x⟩
  · dsimp only; rw [hper k]
  · dsimp only; rw [hper k]
  · dsimp only; rw [hper k]

end ChainRuleAndBridges

end CocycleGeneralizedHyperbolicity

/-! ### Section 5: Nontrivial separation witnesses -/
section Witnesses

/-- Expanding dilation `x ↦ (2 : ℝ) • x` as a homeomorphism `E ≃ₜ E`. -/
noncomputable def dilateTwoHomeomorph (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E ≃ₜ E :=
  (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 (2 : ℝ) two_ne_zero)).toHomeomorph

lemma dilateTwoHomeomorph_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    dilateTwoHomeomorph E =
      (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 (2 : ℝ) two_ne_zero)).toHomeomorph := by
  rfl

@[simp, grind =]
lemma dilateTwoHomeomorph_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    dilateTwoHomeomorph E x = (2 : ℝ) • x := by
  rw [dilateTwoHomeomorph, ContinuousLinearEquiv.coe_toHomeomorph,
    ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_mk0]

@[simp, grind =]
lemma dilateTwoHomeomorph_symm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    (dilateTwoHomeomorph E).symm x = (2 : ℝ)⁻¹ • x := by
  apply (dilateTwoHomeomorph E).injective
  rw [(dilateTwoHomeomorph E).apply_symm_apply, dilateTwoHomeomorph_apply, smul_smul,
    mul_inv_cancel₀ two_ne_zero, one_smul]

private lemma dilateTwoHomeomorph_fun_eq (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (dilateTwoHomeomorph E : E → E) = ⇑((2 : ℝ) • ContinuousLinearMap.id ℝ E) := by
  ext x
  simp

private lemma dilateTwoHomeomorph_symm_fun_eq (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    ((dilateTwoHomeomorph E).symm : E → E) = ⇑((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E) := by
  ext x
  simp

/-- `dilateTwoHomeomorph E` belongs to `IsUniformGlobalC1With` with bound `2` and zero modulus. -/
theorem isUniformGlobalC1With_dilateTwoHomeomorph (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    IsUniformGlobalC1With (dilateTwoHomeomorph E) 2 (fun _ ↦ 0) := by
  have hf_eq := dilateTwoHomeomorph_fun_eq E
  have hfs_eq := dilateTwoHomeomorph_symm_fun_eq E
  have hderiv : ∀ x : E,
      fderiv ℝ (dilateTwoHomeomorph E) x = (2 : ℝ) • ContinuousLinearMap.id ℝ E :=
    fun x ↦ by rw [hf_eq, ContinuousLinearMap.fderiv]
  have hderiv_symm : ∀ x : E,
      fderiv ℝ (dilateTwoHomeomorph E).symm x = (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E :=
    fun x ↦ by rw [hfs_eq, ContinuousLinearMap.fderiv]
  refine ⟨?_, ?_, two_pos, fun _ _ ↦ le_rfl, monotoneOn_const, tendsto_const_nhds,
    fun x v ↦ ?_, fun x ↦ ?_, fun x v ↦ ?_⟩
  · rw [hf_eq]; exact ContinuousLinearMap.contDiff _
  · rw [hfs_eq]; exact ContinuousLinearMap.contDiff _
  · rw [hderiv x]
    have hrem : dilateTwoHomeomorph E (x + v) - dilateTwoHomeomorph E x -
        ((2 : ℝ) • ContinuousLinearMap.id ℝ E) v = 0 := by
      simp [smul_add]
    rw [hrem, norm_zero, mul_zero]
  · rw [hderiv x, hderiv_symm x]
    refine ⟨(norm_smul_le _ _).trans ?_, (norm_smul_le _ _).trans ?_⟩
    · simpa only [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_one] using
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E))
          (norm_nonneg (2 : ℝ))
    · refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E))
        (norm_nonneg (2 : ℝ)⁻¹)).trans ?_
      norm_num
  · rw [hderiv (x + v), hderiv x, sub_self, norm_zero]

/-- `dilateTwoHomeomorph E` is a uniform global $C^1$ diffeomorphism. -/
theorem isUniformGlobalC1_dilateTwoHomeomorph (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    IsUniformGlobalC1 (dilateTwoHomeomorph E) :=
  (isUniformGlobalC1With_dilateTwoHomeomorph E).isUniformGlobalC1

private lemma dilateTwoHomeomorph_neg_zpow_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) (x : E) :
    ((dilateTwoHomeomorph E) ^ (-(n : ℤ))) x = (1 / 2 : ℝ) ^ n • x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hstep : ((dilateTwoHomeomorph E) ^ (-((n + 1 : ℕ) : ℤ))) x =
        (dilateTwoHomeomorph E).symm (((dilateTwoHomeomorph E) ^ (-(n : ℤ))) x) :=
      homeomorph_zpow_neg_succ_nat (dilateTwoHomeomorph E) n x
    rw [hstep, ih, dilateTwoHomeomorph_symm_apply, smul_smul, pow_succ', one_div]

/-- On any real normed space `E`, `dilateTwoHomeomorph E` satisfies generalized hyperbolicity
with `P = 0`, `Q = 1`, constant `1`, and rate `1 / 2`. -/
theorem hasGeneralizedHyperbolicityWith_dilateTwoHomeomorph (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasGeneralizedHyperbolicityWith (dilateTwoHomeomorph E) 0 (fun _ ↦ 1) 1 (1 / 2) := by
  refine ⟨isUniformGlobalC1_dilateTwoHomeomorph E, one_pos, by norm_num, by norm_num,
    fun x ↦ ?_, fun x v ↦ ?_, fun x v ↦ ?_, fun x n _ v ↦ ?_, fun x n _ v ↦ ?_⟩
  · refine ⟨rfl, ContinuousLinearMap.ext fun _ ↦ rfl, zero_add 1, ?_,
      ContinuousLinearMap.norm_id_le⟩
    rw [Pi.zero_apply, norm_zero]
    exact zero_le_one
  · simp
  · simp
  · simp
  · have hfun : (⇑((dilateTwoHomeomorph E) ^ (-(n : ℤ))) : E → E) =
        ⇑(((1 / 2 : ℝ) ^ n) • ContinuousLinearMap.id ℝ E) := funext fun y ↦ by
      rw [dilateTwoHomeomorph_neg_zpow_apply]
      rfl
    rw [hfun, ContinuousLinearMap.fderiv]
    simp only [smul_apply, ContinuousLinearMap.id_apply, one_apply_eq_self, norm_smul,
      Real.norm_eq_abs, one_mul]
    rw [abs_of_nonneg (pow_nonneg (by norm_num) n)]

/-- `dilateTwoHomeomorph E` satisfies generalized hyperbolicity. -/
theorem hasGeneralizedHyperbolicity_dilateTwoHomeomorph (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasGeneralizedHyperbolicity (dilateTwoHomeomorph E) :=
  (hasGeneralizedHyperbolicityWith_dilateTwoHomeomorph E).hasGeneralizedHyperbolicity

/-- Non-vacuity witness on any nontrivial real normed space `E`: `dilateTwoHomeomorph E` differs
from the identity and is both uniformly globally $C^1$ and generalized hyperbolic. -/
theorem exists_nontrivial_hasGeneralizedHyperbolicity (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ∃ f : E ≃ₜ E, f ≠ Homeomorph.refl E ∧ IsUniformGlobalC1 f ∧ HasGeneralizedHyperbolicity f := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨dilateTwoHomeomorph E, fun h ↦ hv ?_, isUniformGlobalC1_dilateTwoHomeomorph E,
    hasGeneralizedHyperbolicity_dilateTwoHomeomorph E⟩
  have heq : (2 : ℝ) • v = v := by
    simpa [dilateTwoHomeomorph_apply] using congrFun (congrArg DFunLike.coe h) v
  have hzero : (2 - 1 : ℝ) • v = 0 := by rw [sub_smul, one_smul, heq, sub_self]
  norm_num at hzero
  exact hzero

/-- The identity homeomorphism `Homeomorph.refl E` belongs to `IsUniformGlobalC1`. -/
theorem isUniformGlobalC1_refl (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsUniformGlobalC1 (Homeomorph.refl E) := by
  refine ⟨1, fun _ ↦ 0, ?_⟩
  have hid : (⇑(Homeomorph.refl E) : E → E) = id := rfl
  have hids : (⇑(Homeomorph.refl E).symm : E → E) = id := rfl
  refine ⟨?_, ?_, one_pos, fun _ _ ↦ le_rfl, monotoneOn_const, tendsto_const_nhds,
    fun x v ↦ ?_, fun x ↦ ?_, fun x v ↦ ?_⟩
  · rw [hid]; exact contDiff_id
  · rw [hids]; exact contDiff_id
  · simp [hid]
  · simp only [hid, hids, fderiv_id]
    exact ⟨ContinuousLinearMap.norm_id_le, ContinuousLinearMap.norm_id_le⟩
  · simp [hid]

/-- On any nontrivial real normed space `E`, `Homeomorph.refl E` fails
`HasGeneralizedHyperbolicityWith` for every choice of projections and constants. -/
theorem not_hasGeneralizedHyperbolicityWith_refl (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] (P Q : E → E →L[ℝ] E) (C lam : ℝ) :
    ¬ HasGeneralizedHyperbolicityWith (Homeomorph.refl E) P Q C lam := by
  intro hGH
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hsum : P 0 v₀ + Q 0 v₀ = v₀ :=
    DFunLike.congr_fun (hGH.proj_add_proj_eq_one 0) v₀
  have hne : P 0 v₀ ≠ 0 ∨ Q 0 v₀ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hv₀
    rw [← hsum, hboth.1, hboth.2, add_zero]
  have hlim : Filter.Tendsto (fun n : ℕ ↦ C * lam ^ n) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hGH.rate_pos.le hGH.rate_lt_one).const_mul C
  have hge_one : ∀ n : ℕ, 0 < n → 1 ≤ C * lam ^ n := by
    intro n hn
    have hrefl : Homeomorph.refl E = (1 : E ≃ₜ E) := rfl
    have hid : (⇑(1 : E ≃ₜ E) : E → E) = id := rfl
    rcases hne with hP | hQ
    · have hnorm_pos : 0 < ‖P 0 v₀‖ := norm_pos_iff.mpr hP
      have hbd := hGH.norm_fderiv_zpow_stable_le 0 n v₀
      have hpow : (⇑((Homeomorph.refl E) ^ (n : ℤ)) : E → E) = id := by
        rw [hrefl, one_zpow, hid]
      rw [hpow, fderiv_id, ContinuousLinearMap.id_apply] at hbd
      exact le_of_mul_le_mul_right (by simpa only [one_mul] using hbd) hnorm_pos
    · have hnorm_pos : 0 < ‖Q 0 v₀‖ := norm_pos_iff.mpr hQ
      have hbd := hGH.norm_fderiv_zpow_unstable_le 0 n v₀
      have hpow : (⇑((Homeomorph.refl E) ^ (-(n : ℤ))) : E → E) = id := by
        rw [hrefl, one_zpow, hid]
      rw [hpow, fderiv_id, ContinuousLinearMap.id_apply] at hbd
      exact le_of_mul_le_mul_right (by simpa only [one_mul] using hbd) hnorm_pos
  have hev : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ C * lam ^ n :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ hge_one n hn⟩
  have h01 : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim hev
  norm_num at h01

/-- On any nontrivial real normed space `E`, `Homeomorph.refl E` is not generalized hyperbolic. -/
theorem not_hasGeneralizedHyperbolicity_refl (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ¬ HasGeneralizedHyperbolicity (Homeomorph.refl E) := by
  rintro ⟨P, Q, C, lam, hGH⟩
  exact not_hasGeneralizedHyperbolicityWith_refl E P Q C lam hGH

/-- Non-tautology witness on any nontrivial real normed space `E`: `Homeomorph.refl E` is
uniformly globally $C^1$ yet fails generalized hyperbolicity. -/
theorem exists_nontrivial_not_hasGeneralizedHyperbolicity (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ∃ f : E ≃ₜ E, IsUniformGlobalC1 f ∧ ¬ HasGeneralizedHyperbolicity f :=
  ⟨Homeomorph.refl E, isUniformGlobalC1_refl E, not_hasGeneralizedHyperbolicity_refl E⟩

end Witnesses

end PaperLib.Dynamics
