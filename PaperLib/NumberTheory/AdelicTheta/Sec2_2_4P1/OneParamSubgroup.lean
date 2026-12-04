/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected
import Mathlib.Topology.Connected.TotallyDisconnected
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.ValuativeRel.Nonarchimedean

/-!
# Continuous One-Parameter Subgroups of the Idele Group

This module classifies continuous one-parameter subgroups $\gamma : \mathbb{R}_{>0} \to
\mathbb{I}_K$ of the idele group of a number field $K$, where $\mathbb{R}_{>0}$ is modeled
canonically as `ℝ≥0ˣ`. Because $\mathbb{R}_{>0}$ is connected (via the exponential parametrization
from $\mathbb{R}$) and the finite idele group $\mathbb{A}_K^{f,\times}$ is totally disconnected,
every continuous homomorphism $\gamma : \mathbb{R}_{>0} \to \mathbb{I}_K$ has trivial finite
component and lands in the closed subgroup $\mathbb{A}_{K,\infty}^\times \times \{1\}$.

Transporting the archimedean coordinates of $\gamma$ to the Minkowski mixed space
`NumberField.mixedEmbedding.mixedSpace K` yields a smooth exponential one-parameter family
determined by a unique infinitesimal generator $c_\gamma \in \mathbb{R}^{r_1} \times
\mathbb{C}^{r_2}$, satisfying $\gamma_\infty(t) = \exp(c_\gamma \log t)$ and the differential
equation $\gamma_\infty'(t) = t^{-1} c_\gamma \gamma_\infty(t)$ for $t > 0$. Taking the idele norm
yields $|\gamma(t)|_K = t^{\alpha_\gamma}$ with $\alpha_\gamma = \sum_{w \text{ real}} c_{\gamma, w}
+ \sum_{w \text{ complex}} 2 \mathrm{Re}(c_{\gamma, w})$, giving an exclusive dichotomy: either
$|\cdot|_K \circ \gamma$ is a smooth automorphism $t \mapsto t^\alpha$ ($\alpha \ne 0$), or
$\gamma(\mathbb{R}_{>0})$ is contained in the closed norm-one archimedean subgroup
$\mathbb{A}_{K,\infty}^{\times,1} \times \{1\}$.

## Main declarations

* `NumberField.AdelicTheta.posNNRealUnits`, `NumberField.AdelicTheta.expNNRealUnits`,
  `NumberField.AdelicTheta.logNNRealUnits`, `NumberField.AdelicTheta.connectedSpace_nnrealUnits`,
  `NumberField.AdelicTheta.nnrealUnitsPowHom`, `NumberField.AdelicTheta.nnrealUnitsPowEquiv`,
  `NumberField.AdelicTheta.contDiffOn_rpow_Ioi`
* `NumberField.AdelicTheta.existsUnique_exp_mul_of_continuous_add_to_complexUnits`,
  `NumberField.AdelicTheta.existsUnique_exp_mul_log_of_continuousMonoidHom_complexUnits`,
  `NumberField.AdelicTheta.existsUnique_exp_mul_log_of_continuousMonoidHom_realUnits`,
  `NumberField.AdelicTheta.existsUnique_rpow_of_continuousMonoidHom_nnrealUnits`
* `NumberField.AdelicTheta.totallyDisconnectedSpace_finiteAdeleRing`,
  `NumberField.AdelicTheta.totallyDisconnectedSpace_finiteIdeleGroup`,
  `NumberField.AdelicTheta.infiniteIdelesSubgroup`,
  `NumberField.AdelicTheta.infiniteIdelesNormOneSubgroup`,
  `NumberField.AdelicTheta.toFiniteIdele_oneParamSubgroup_eq_one`,
  `NumberField.AdelicTheta.oneParamSubgroup_range_le`
* `NumberField.AdelicTheta.mixedOneParam`, `NumberField.AdelicTheta.infinitesimalGenerator`,
  `NumberField.AdelicTheta.mixedOneParamReal`,
  `NumberField.AdelicTheta.contDiffOn_mixedOneParamReal`,
  `NumberField.AdelicTheta.hasDerivAt_mixedOneParamReal`,
  `NumberField.AdelicTheta.hasDerivAt_mixedOneParamReal_one`,
  `NumberField.AdelicTheta.ideleNormExponent`,
  `NumberField.AdelicTheta.coe_ideleNorm_oneParam_eq_rpow`
* `NumberField.AdelicTheta.oneParamSubgroup_dichotomy`,
  `NumberField.AdelicTheta.ideleNormExponent_eq_one_of_section`,
  `NumberField.AdelicTheta.ideleNormSection_case_one`,
  `NumberField.AdelicTheta.exists_nontrivial_normOne_oneParamSubgroup_of_isComplex`,
  `NumberField.AdelicTheta.exists_nontrivial_normOne_oneParamSubgroup_of_two_infinitePlaces`,
  `NumberField.AdelicTheta.rat_oneParamSubgroup_eq_one_of_mem_normOne`
-/

public section

noncomputable section

open Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding Set TauCeti.GlobalNumberFields Topology
open scoped NNReal

namespace NumberField.AdelicTheta

/-! ### Positive reals `ℝ≥0ˣ` as a connected smooth one-parameter group -/

section PositiveReals

/-- View a strictly positive real number `t` as a unit of `ℝ≥0`. -/
def posNNRealUnits (t : ℝ) (ht : 0 < t) : ℝ≥0ˣ :=
  Units.mk0 ⟨t, ht.le⟩ (NNReal.coe_ne_zero.mp ht.ne')

/-- Underlying real value of `posNNRealUnits t ht`. -/
@[simp]
theorem coe_posNNRealUnits (t : ℝ) (ht : 0 < t) :
    ((posNNRealUnits t ht : ℝ≥0) : ℝ) = t := by
  rfl

/-- `posNNRealUnits 1` is the identity element `1 : ℝ≥0ˣ`. -/
@[simp]
theorem posNNRealUnits_one : posNNRealUnits 1 zero_lt_one = 1 :=
  Units.ext <| NNReal.eq <| by rfl

/-- `posNNRealUnits` preserves multiplication. -/
theorem posNNRealUnits_mul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    posNNRealUnits (s * t) (mul_pos hs ht) = posNNRealUnits s hs * posNNRealUnits t ht :=
  Units.ext <| NNReal.eq <| by rfl

/-- `posNNRealUnits` preserves inverses. -/
theorem posNNRealUnits_inv {t : ℝ} (ht : 0 < t) :
    posNNRealUnits t⁻¹ (inv_pos.mpr ht) = (posNNRealUnits t ht)⁻¹ :=
  Units.ext <| NNReal.eq <| by
    rw [coe_posNNRealUnits, Units.val_inv_eq_inv_val, NNReal.coe_inv, coe_posNNRealUnits]

/-- Every unit `t : ℝ≥0ˣ` has strictly positive real coercion. -/
private lemma coe_nnrealUnits_pos (t : ℝ≥0ˣ) : 0 < ((t : ℝ≥0) : ℝ) :=
  NNReal.coe_pos.mpr t.ne_zero.bot_lt

/-- Reconstruction of a unit `t : ℝ≥0ˣ` from its positive real coercion. -/
@[simp]
theorem posNNRealUnits_coe (t : ℝ≥0ˣ) :
    posNNRealUnits ((t : ℝ≥0) : ℝ) (NNReal.coe_pos.mpr t.ne_zero.bot_lt) = t :=
  Units.ext <| NNReal.eq <| by rfl

/-- The exponential map `ℝ → ℝ≥0ˣ` sending `s` to `exp s`. -/
def expNNRealUnits (s : ℝ) : ℝ≥0ˣ :=
  posNNRealUnits (Real.exp s) (Real.exp_pos s)

/-- Underlying real value of `expNNRealUnits s`. -/
@[simp]
theorem coe_expNNRealUnits (s : ℝ) : ((expNNRealUnits s : ℝ≥0) : ℝ) = Real.exp s := by
  rfl

/-- `expNNRealUnits` maps `0` to `1`. -/
@[simp]
theorem expNNRealUnits_zero : expNNRealUnits 0 = 1 :=
  Units.ext <| NNReal.eq <| by simp

/-- `expNNRealUnits` turns addition in `ℝ` into multiplication in `ℝ≥0ˣ`. -/
theorem expNNRealUnits_add (s₁ s₂ : ℝ) :
    expNNRealUnits (s₁ + s₂) = expNNRealUnits s₁ * expNNRealUnits s₂ :=
  Units.ext <| NNReal.eq <| by simp [Real.exp_add]

/-- `expNNRealUnits` turns negation in `ℝ` into inversion in `ℝ≥0ˣ`. -/
theorem expNNRealUnits_neg (s : ℝ) :
    expNNRealUnits (-s) = (expNNRealUnits s)⁻¹ :=
  Units.ext <| NNReal.eq <| by
    rw [coe_expNNRealUnits, Units.val_inv_eq_inv_val, NNReal.coe_inv, coe_expNNRealUnits,
      Real.exp_neg]

/-- Continuity of `expNNRealUnits : ℝ → ℝ≥0ˣ`. -/
@[continuity, fun_prop]
theorem continuous_expNNRealUnits : Continuous expNNRealUnits := by
  rw [Units.continuous_iff]
  refine ⟨continuous_induced_rng.mpr Real.continuous_exp, ?_⟩
  refine continuous_induced_rng.mpr <| (Real.continuous_exp.comp continuous_neg).congr fun s ↦ ?_
  change Real.exp (-s) = ((((expNNRealUnits s)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ)
  rw [← expNNRealUnits_neg, coe_expNNRealUnits]

/-- The logarithm map `ℝ≥0ˣ → ℝ` sending `t` to `log t`. -/
def logNNRealUnits (t : ℝ≥0ˣ) : ℝ :=
  Real.log ((t : ℝ≥0) : ℝ)

/-- Defining formula for `logNNRealUnits`. -/
theorem logNNRealUnits_def (t : ℝ≥0ˣ) : logNNRealUnits t = Real.log ((t : ℝ≥0) : ℝ) := by
  rfl

/-- `logNNRealUnits` maps `1` to `0`. -/
@[simp]
theorem logNNRealUnits_one : logNNRealUnits 1 = 0 := by
  simp [logNNRealUnits]

/-- `logNNRealUnits` turns multiplication in `ℝ≥0ˣ` into addition in `ℝ`. -/
theorem logNNRealUnits_mul (s t : ℝ≥0ˣ) :
    logNNRealUnits (s * t) = logNNRealUnits s + logNNRealUnits t := by
  simp [logNNRealUnits, Real.log_mul (coe_nnrealUnits_pos s).ne' (coe_nnrealUnits_pos t).ne']

/-- `logNNRealUnits` turns inversion in `ℝ≥0ˣ` into negation in `ℝ`. -/
theorem logNNRealUnits_inv (t : ℝ≥0ˣ) :
    logNNRealUnits t⁻¹ = -logNNRealUnits t := by
  simp [logNNRealUnits]

/-- `logNNRealUnits` is left inverse to `expNNRealUnits`. -/
@[simp]
theorem logNNRealUnits_expNNRealUnits (s : ℝ) : logNNRealUnits (expNNRealUnits s) = s := by
  simp [logNNRealUnits]

/-- `expNNRealUnits` is left inverse to `logNNRealUnits`. -/
@[simp]
theorem expNNRealUnits_logNNRealUnits (t : ℝ≥0ˣ) : expNNRealUnits (logNNRealUnits t) = t := by
  apply Units.ext
  apply NNReal.eq
  simp [logNNRealUnits, Real.exp_log (coe_nnrealUnits_pos t)]

/-- Continuity of `logNNRealUnits : ℝ≥0ˣ → ℝ`. -/
@[continuity, fun_prop]
theorem continuous_logNNRealUnits : Continuous logNNRealUnits :=
  continuous_iff_continuousAt.mpr fun t ↦ by
    have h1 : ContinuousAt (fun u : ℝ≥0ˣ ↦ ((u : ℝ≥0) : ℝ)) t :=
      (NNReal.continuous_coe.comp Units.continuous_val).continuousAt
    exact ContinuousAt.comp (g := Real.log) (f := fun u : ℝ≥0ˣ ↦ ((u : ℝ≥0) : ℝ))
      (Real.continuousAt_log (coe_nnrealUnits_pos t).ne') h1

/-- `ℝ≥0ˣ` is a connected topological space, being the continuous image of `ℝ` under
`expNNRealUnits`. -/
theorem connectedSpace_nnrealUnits : ConnectedSpace ℝ≥0ˣ := by
  have hsurj : Function.Surjective expNNRealUnits :=
    Function.RightInverse.surjective expNNRealUnits_logNNRealUnits
  exact
    { isPreconnected_univ := by
        rw [← hsurj.range_eq, ← Set.image_univ]
        exact isPreconnected_univ.image _ continuous_expNNRealUnits.continuousOn
      toNonempty := ⟨1⟩ }

/-- The continuous endomorphism `t ↦ t ^ α` of `ℝ≥0ˣ`, valid for every real exponent `α`. -/
def nnrealUnitsPowHom (α : ℝ) : ℝ≥0ˣ →ₜ* ℝ≥0ˣ where
  toFun t := expNNRealUnits (α * logNNRealUnits t)
  map_one' := by simp
  map_mul' s t := by rw [logNNRealUnits_mul, mul_add, expNNRealUnits_add]
  continuous_toFun :=
    continuous_expNNRealUnits.comp (continuous_const.mul continuous_logNNRealUnits)

/-- Formula for `nnrealUnitsPowHom α t`. -/
theorem nnrealUnitsPowHom_apply (α : ℝ) (t : ℝ≥0ˣ) :
    nnrealUnitsPowHom α t = expNNRealUnits (α * logNNRealUnits t) := by
  rfl

/-- Underlying real value of `nnrealUnitsPowHom α t` is `t ^ α`. -/
@[simp]
theorem coe_nnrealUnitsPowHom (α : ℝ) (t : ℝ≥0ˣ) :
    ((nnrealUnitsPowHom α t : ℝ≥0) : ℝ) = ((t : ℝ≥0) : ℝ) ^ α := by
  rw [nnrealUnitsPowHom_apply, coe_expNNRealUnits,
    Real.rpow_def_of_pos (coe_nnrealUnits_pos t), logNNRealUnits_def, mul_comm]

/-- Composition of power endomorphisms multiplies exponents. -/
theorem nnrealUnitsPowHom_comp (α β : ℝ) :
    (nnrealUnitsPowHom α).comp (nnrealUnitsPowHom β) = nnrealUnitsPowHom (α * β) := by
  ext t
  change ((nnrealUnitsPowHom α (nnrealUnitsPowHom β t) : ℝ≥0) : ℝ) =
    ((nnrealUnitsPowHom (α * β) t : ℝ≥0) : ℝ)
  simp [nnrealUnitsPowHom_apply, mul_assoc]

/-- `nnrealUnitsPowHom 1` is the identity endomorphism of `ℝ≥0ˣ`. -/
@[simp]
theorem nnrealUnitsPowHom_one : nnrealUnitsPowHom 1 = ContinuousMonoidHom.id ℝ≥0ˣ := by
  ext t
  change ((nnrealUnitsPowHom 1 t : ℝ≥0) : ℝ) = ((t : ℝ≥0) : ℝ)
  simp [nnrealUnitsPowHom_apply]

/-- `nnrealUnitsPowHom 0` is the trivial endomorphism of `ℝ≥0ˣ`. -/
@[simp]
theorem nnrealUnitsPowHom_zero (t : ℝ≥0ˣ) : nnrealUnitsPowHom 0 t = 1 := by
  rw [nnrealUnitsPowHom_apply]
  simp

/-- For `α ≠ 0`, `t ↦ t ^ α` is a topological group automorphism of `ℝ≥0ˣ`. -/
def nnrealUnitsPowEquiv (α : ℝ) (hα : α ≠ 0) : ℝ≥0ˣ ≃ₜ* ℝ≥0ˣ where
  toFun := nnrealUnitsPowHom α
  invFun := nnrealUnitsPowHom α⁻¹
  left_inv t := by
    change ((nnrealUnitsPowHom α⁻¹).comp (nnrealUnitsPowHom α)) t = t
    rw [nnrealUnitsPowHom_comp, inv_mul_cancel₀ hα, nnrealUnitsPowHom_one]
    rfl
  right_inv t := by
    change ((nnrealUnitsPowHom α).comp (nnrealUnitsPowHom α⁻¹)) t = t
    rw [nnrealUnitsPowHom_comp, mul_inv_cancel₀ hα, nnrealUnitsPowHom_one]
    rfl
  map_mul' := (nnrealUnitsPowHom α).map_mul
  continuous_toFun := (nnrealUnitsPowHom α).continuous
  continuous_invFun := (nnrealUnitsPowHom α⁻¹).continuous

/-- Underlying map of `nnrealUnitsPowEquiv α hα` is `nnrealUnitsPowHom α`. -/
@[simp]
theorem coe_nnrealUnitsPowEquiv (α : ℝ) (hα : α ≠ 0) (t : ℝ≥0ˣ) :
    nnrealUnitsPowEquiv α hα t = nnrealUnitsPowHom α t := by
  rfl

/-- The real power function `t ↦ t ^ α` is smooth on `(0, ∞)`. -/
theorem contDiffOn_rpow_Ioi (α : ℝ) :
    ContDiffOn ℝ ⊤ (fun t : ℝ ↦ t ^ α) (Set.Ioi (0 : ℝ)) := by
  have hlog : ContDiffOn ℝ ⊤ Real.log (Set.Ioi (0 : ℝ)) :=
    Real.contDiffOn_log.mono fun t ht ↦ ne_of_gt ht
  have hexp : ContDiffOn ℝ ⊤ (fun t : ℝ ↦ Real.exp (Real.log t * α)) (Set.Ioi (0 : ℝ)) :=
    Real.contDiff_exp.comp_contDiffOn (hlog.mul contDiffOn_const)
  exact hexp.congr fun t ht ↦ Real.rpow_def_of_pos ht α

end PositiveReals

/-! ### Classification of continuous one-parameter homomorphisms into `ℂˣ`, `ℝˣ`, and `ℝ≥0ˣ` -/

section ContinuousHomClassification

/-- Every continuous homomorphism from the additive group `ℝ` into `ℂˣ` is of the form
`s ↦ exp (c * s)` for a unique complex number `c`. -/
theorem existsUnique_exp_mul_of_continuous_add_to_complexUnits
    (f : ℝ → ℂˣ) (hf : Continuous f) (hf0 : f 0 = 1)
    (hf_add : ∀ s t : ℝ, f (s + t) = f s * f t) :
    ∃! c : ℂ, ∀ s : ℝ, (f s : ℂ) = Complex.exp (c * (s : ℂ)) := by
  let g : ℝ → ℂ := fun s ↦ (f s : ℂ)
  have hg_cont : Continuous g := Units.continuous_val.comp hf
  have hg0 : g 0 = 1 := by simp [g, hf0]
  have hg_add (s t : ℝ) : g (s + t) = g s * g t := by simp [g, hf_add s t]
  -- Choose `δ > 0` with `‖g u - 1‖ ≤ 1 / 2` on `[0, δ]`, so `I = ∫_0^δ g ≠ 0`.
  obtain ⟨δ', hδ'_pos, hδ'⟩ :=
    Metric.continuousAt_iff.mp hg_cont.continuousAt (1 / 2 : ℝ) (by norm_num)
  set δ : ℝ := δ' / 2 with hδ_def
  have hδ_pos : 0 < δ := half_pos hδ'_pos
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) δ, ‖g u - 1‖ ≤ 1 / 2 := by
    intro u hu
    rw [Set.uIoc_of_le hδ_pos.le] at hu
    have hdist : dist u 0 < δ' := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
      linarith [hu.2]
    have hlt := hδ' hdist
    rw [hg0, dist_eq_norm] at hlt
    exact hlt.le
  set I : ℂ := ∫ u in (0 : ℝ)..δ, g u with hI_def
  have hI_ne : I ≠ 0 := by
    intro hI0
    have hsub : I - (δ : ℂ) = ∫ u in (0 : ℝ)..δ, (g u - 1) := by
      rw [intervalIntegral.integral_sub (hg_cont.intervalIntegrable 0 δ)
        intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, Complex.real_smul,
        mul_one]
    have hle : ‖I - (δ : ℂ)‖ ≤ (1 / 2 : ℝ) * |δ - 0| := by
      rw [hsub]
      exact intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [hI0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, sub_zero,
      abs_of_pos hδ_pos] at hle
    linarith
  -- Express `g s * I = ∫_s^{s+δ} g`, differentiate, and solve the ODE `g' = c * g`.
  have hmul_eq (s : ℝ) :
      g s * I = (∫ v in (0 : ℝ)..(s + δ), g v) - (∫ v in (0 : ℝ)..s, g v) := by
    have h1 : g s * I = ∫ u in (0 : ℝ)..δ, g (s + u) := by
      rw [hI_def, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ ↦ (hg_add s u).symm
    have h2 : ∫ u in (0 : ℝ)..δ, g (s + u) = ∫ v in s..(s + δ), g v := by
      simp
    have h3 : (∫ v in (0 : ℝ)..s, g v) + (∫ v in s..(s + δ), g v) =
        ∫ v in (0 : ℝ)..(s + δ), g v :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 s) (hg_cont.intervalIntegrable s (s + δ))
    rw [h1, h2]
    exact eq_sub_of_add_eq' h3
  set c : ℂ := (g δ - 1) * I⁻¹ with hc_def
  have hderiv_g (s : ℝ) : HasDerivAt g (c * g s) s := by
    have hF1 : HasDerivAt (fun x : ℝ ↦ ∫ v in (0 : ℝ)..x, g v) (g (s + δ)) (s + δ) :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 (s + δ))
        (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
    have hF1' : HasDerivAt (fun x : ℝ ↦ ∫ v in (0 : ℝ)..(x + δ), g v) (g (s + δ)) s := by
      simpa using hF1.comp_add_const s δ
    have hF2 : HasDerivAt (fun x : ℝ ↦ ∫ v in (0 : ℝ)..x, g v) (g s) s :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 s)
        (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
    have hprod : HasDerivAt (fun x : ℝ ↦ g x * I) (g (s + δ) - g s) s :=
      (hF1'.sub hF2).congr_of_eventuallyEq (Filter.Eventually.of_forall hmul_eq)
    have hscaled : HasDerivAt (fun x : ℝ ↦ (g x * I) * I⁻¹) ((g (s + δ) - g s) * I⁻¹) s :=
      hprod.mul_const I⁻¹
    have hfun : (fun x : ℝ ↦ (g x * I) * I⁻¹) = g := by
      ext x
      rw [mul_assoc, mul_inv_cancel₀ hI_ne, mul_one]
    rw [hfun] at hscaled
    have hval : (g (s + δ) - g s) * I⁻¹ = c * g s := by
      rw [hg_add s δ, hc_def]
      ring
    rwa [hval] at hscaled
  -- Show `q(s) = exp(-(c * s)) * g(s)` has zero derivative everywhere, hence equals `q(0) = 1`.
  let q : ℝ → ℂ := fun s ↦ Complex.exp (-(c * (s : ℂ))) * g s
  have hderiv_q (s : ℝ) : HasDerivAt q 0 s := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -(c * (x : ℂ))) (-c) s := by
      have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul c
      exact h1.neg
    have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-(c * (x : ℂ))))
        (Complex.exp (-(c * (s : ℂ))) * (-c)) s := hlin.cexp
    have hmul := hexp.mul (hderiv_g s)
    have hzero : Complex.exp (-(c * (s : ℂ))) * (-c) * g s +
        Complex.exp (-(c * (s : ℂ))) * (c * g s) = 0 := by ring
    rwa [hzero] at hmul
  have hq_const : ∀ s : ℝ, q s = q 0 := fun s ↦
    is_const_of_deriv_eq_zero (fun x ↦ (hderiv_q x).differentiableAt)
      (fun x ↦ (hderiv_q x).deriv) s 0
  refine ⟨c, ?_, ?_⟩
  · intro s
    have hqs : Complex.exp (-(c * (s : ℂ))) * g s = 1 := by
      simpa [q, hg0] using hq_const s
    calc
      (f s : ℂ) = g s := rfl
      _ = Complex.exp (c * (s : ℂ)) * (Complex.exp (-(c * (s : ℂ))) * g s) := by
        rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      _ = Complex.exp (c * (s : ℂ)) := by rw [hqs, mul_one]
  · intro c' hc'
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) c 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul c
      simpa using hlin.cexp
    have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (c' * (s : ℂ))) c' 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ c' * (s : ℂ)) c' 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul c'
      simpa using hlin.cexp
    have heq : (fun s : ℝ ↦ Complex.exp (c' * (s : ℂ))) =
        fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) := by
      ext s
      rw [← hc' s]
      have hqs : Complex.exp (-(c * (s : ℂ))) * g s = 1 := by
        simpa [q, hg0] using hq_const s
      calc
        (f s : ℂ) = g s := rfl
        _ = Complex.exp (c * (s : ℂ)) * (Complex.exp (-(c * (s : ℂ))) * g s) := by
          rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
        _ = Complex.exp (c * (s : ℂ)) := by rw [hqs, mul_one]
    rw [heq] at h2
    exact h2.unique h1

/-- Every continuous homomorphism `φ : ℝ≥0ˣ →ₜ* ℂˣ` has the form `t ↦ exp (c * log t)` for a
unique `c : ℂ`. -/
theorem existsUnique_exp_mul_log_of_continuousMonoidHom_complexUnits
    (φ : ℝ≥0ˣ →ₜ* ℂˣ) :
    ∃! c : ℂ, ∀ t : ℝ≥0ˣ, (φ t : ℂ) = Complex.exp (c * (logNNRealUnits t : ℂ)) := by
  obtain ⟨c, hc, huniq⟩ := existsUnique_exp_mul_of_continuous_add_to_complexUnits
    (fun s ↦ φ (expNNRealUnits s))
    (φ.continuous.comp continuous_expNNRealUnits)
    (by simp)
    (fun s t ↦ by rw [expNNRealUnits_add, map_mul])
  refine ⟨c, ?_, ?_⟩
  · intro t
    simpa [expNNRealUnits_logNNRealUnits] using hc (logNNRealUnits t)
  · intro c' hc'
    refine huniq c' fun s ↦ ?_
    simpa [logNNRealUnits_expNNRealUnits] using hc' (expNNRealUnits s)

/-- Every continuous homomorphism `φ : ℝ≥0ˣ →ₜ* ℝˣ` has the form `t ↦ exp (r * log t)` (that is,
`t ^ r`) for a unique `r : ℝ`. -/
theorem existsUnique_exp_mul_log_of_continuousMonoidHom_realUnits
    (φ : ℝ≥0ˣ →ₜ* ℝˣ) :
    ∃! r : ℝ, ∀ t : ℝ≥0ˣ, (φ t : ℝ) = Real.exp (r * logNNRealUnits t) := by
  let ψ : ℝ≥0ˣ →ₜ* ℂˣ :=
    { toMonoidHom := (Units.map Complex.ofRealHom.toMonoidHom).comp φ.toMonoidHom
      continuous_toFun :=
        (Continuous.units_map _ Complex.continuous_ofReal).comp φ.continuous }
  have hψ (t : ℝ≥0ˣ) : (ψ t : ℂ) = ((φ t : ℝ) : ℂ) := rfl
  obtain ⟨c, hc, huniq⟩ := existsUnique_exp_mul_log_of_continuousMonoidHom_complexUnits ψ
  have him : c.im = 0 := by
    by_contra hne
    set s : ℝ := (Real.pi / 2) / c.im
    have hs := congrArg Complex.im (hc (expNNRealUnits s))
    rw [hψ, Complex.ofReal_im, logNNRealUnits_expNNRealUnits, Complex.exp_im, Complex.mul_im,
      Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, mul_div_cancel₀ _ hne,
      Real.sin_pi_div_two, mul_one] at hs
    exact (Real.exp_pos _).ne hs
  refine ⟨c.re, ?_, ?_⟩
  · intro t
    have ht := hc t
    have hc_eq : c = (c.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hψ, hc_eq, ← Complex.ofReal_mul, ← Complex.ofReal_exp] at ht
    exact Complex.ofReal_injective ht
  · intro r' hr'
    have hc' : ∀ t : ℝ≥0ˣ, (ψ t : ℂ) = Complex.exp ((r' : ℂ) * (logNNRealUnits t : ℂ)) := by
      intro t
      rw [hψ, hr' t, Complex.ofReal_exp, Complex.ofReal_mul]
    exact congrArg Complex.re (huniq (r' : ℂ) hc')

/-- Every continuous endomorphism `φ : ℝ≥0ˣ →ₜ* ℝ≥0ˣ` is a power map `nnrealUnitsPowHom α` for a
unique `α : ℝ`. -/
theorem existsUnique_rpow_of_continuousMonoidHom_nnrealUnits
    (φ : ℝ≥0ˣ →ₜ* ℝ≥0ˣ) :
    ∃! α : ℝ, φ = nnrealUnitsPowHom α := by
  let ψ : ℝ≥0ˣ →ₜ* ℝˣ :=
    { toMonoidHom := (Units.map NNReal.toRealHom.toMonoidHom).comp φ.toMonoidHom
      continuous_toFun :=
        (Continuous.units_map _ NNReal.continuous_coe).comp φ.continuous }
  obtain ⟨α, hα, huniq⟩ := existsUnique_exp_mul_log_of_continuousMonoidHom_realUnits ψ
  refine ⟨α, ?_, ?_⟩
  · ext t
    rw [coe_nnrealUnitsPowHom, Real.rpow_def_of_pos (coe_nnrealUnits_pos t),
      ← logNNRealUnits_def, mul_comm]
    exact hα t
  · intro β hβ
    refine huniq β fun t ↦ ?_
    change ((φ t : ℝ≥0) : ℝ) = Real.exp (β * logNNRealUnits t)
    rw [hβ, coe_nnrealUnitsPowHom, Real.rpow_def_of_pos (coe_nnrealUnits_pos t),
      ← logNNRealUnits_def, mul_comm]

end ContinuousHomClassification

/-! ### Total disconnectedness of finite ideles and image of one-parameter subgroups -/

section FiniteIdelesDisconnected

/-- A space admitting a continuous injective map into a totally disconnected space is totally
disconnected. -/
private theorem totallyDisconnectedSpace_of_continuous_injective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TotallyDisconnectedSpace Y]
    {f : X → Y} (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    TotallyDisconnectedSpace X := by
  refine ⟨fun s _ hs x hx y hy ↦ hf_inj ?_⟩
  have himg : IsPreconnected (f '' s) := hs.image f hf_cont.continuousOn
  exact TotallyDisconnectedSpace.isTotallyDisconnected_univ (f '' s) (Set.subset_univ _) himg
    (Set.mem_image_of_mem f hx) (Set.mem_image_of_mem f hy)

/-- The finite adele ring of a Dedekind domain is totally disconnected, as it embeds continuously
into the product of the totally disconnected adic completions. -/
theorem totallyDisconnectedSpace_finiteAdeleRing
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    TotallyDisconnectedSpace (FiniteAdeleRing R K) := by
  let _ : ∀ v : HeightOneSpectrum R, TotallyDisconnectedSpace (v.adicCompletion K) := fun v ↦
    inferInstance
  exact totallyDisconnectedSpace_of_continuous_injective
    (f := fun x : FiniteAdeleRing R K ↦ fun v : HeightOneSpectrum R ↦ x v)
    (continuous_pi fun v ↦ RestrictedProduct.continuous_eval v)
    fun x y h ↦ FiniteAdeleRing.ext K fun v ↦ congrFun h v

/-- The finite idele group `(FiniteAdeleRing R K)ˣ` is totally disconnected. -/
theorem totallyDisconnectedSpace_finiteIdeleGroup
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    TotallyDisconnectedSpace (FiniteAdeleRing R K)ˣ := by
  let _ := totallyDisconnectedSpace_finiteAdeleRing R K
  exact totallyDisconnectedSpace_of_continuous_injective Units.continuous_val Units.val_injective

variable (K : Type*) [Field K] [NumberField K]

/-- The closed subgroup `𝔸_{K,∞}ˣ × {1}` of ideles with trivial finite component. -/
def infiniteIdelesSubgroup : Subgroup (IdeleGroup (𝓞 K) K) :=
  (IdeleGroup.toFiniteIdele (𝓞 K) K).ker

/-- Membership in `infiniteIdelesSubgroup K` means trivial finite component. -/
@[simp]
theorem mem_infiniteIdelesSubgroup_iff {x : IdeleGroup (𝓞 K) K} :
    x ∈ infiniteIdelesSubgroup K ↔ IdeleGroup.toFiniteIdele (𝓞 K) K x = 1 :=
  Iff.rfl

/-- `infiniteIdelesSubgroup K` is the range of `IdeleGroup.ofInfiniteIdele (𝓞 K) K`. -/
theorem infiniteIdelesSubgroup_eq_range :
    infiniteIdelesSubgroup K = (IdeleGroup.ofInfiniteIdele (𝓞 K) K).range := by
  ext x
  constructor
  · intro hx
    refine ⟨Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) x, ?_⟩
    apply Units.ext
    apply Prod.ext
    · rw [IdeleGroup.coe_ofInfiniteIdele]
      rfl
    · rw [IdeleGroup.coe_ofInfiniteIdele]
      have hx' := congrArg Units.val hx
      rw [IdeleGroup.coe_toFiniteIdele, Units.val_one] at hx'
      exact hx'.symm
  · rintro ⟨a, rfl⟩
    simp

/-- Continuity of `IdeleGroup.toFiniteIdele (𝓞 K) K`. -/
@[continuity, fun_prop]
theorem continuous_toFiniteIdele : Continuous (IdeleGroup.toFiniteIdele (𝓞 K) K) := by
  apply Units.continuous_iff.mpr
  refine ⟨(continuous_snd.comp Units.continuous_val).congr fun x ↦
    (IdeleGroup.coe_toFiniteIdele (𝓞 K) K x).symm, ?_⟩
  refine (continuous_snd.comp Units.continuous_coe_inv).congr fun x ↦ ?_
  have h := IdeleGroup.coe_toFiniteIdele (𝓞 K) K x⁻¹
  rw [map_inv] at h
  exact h.symm

/-- `infiniteIdelesSubgroup K` is a closed subgroup of `IdeleGroup (𝓞 K) K`. -/
theorem isClosed_infiniteIdelesSubgroup :
    IsClosed (infiniteIdelesSubgroup K : Set (IdeleGroup (𝓞 K) K)) :=
  isClosed_singleton.preimage (continuous_toFiniteIdele K)

/-- The closed subgroup `𝔸_{K,∞}^{×,1} × {1}` of norm-one ideles with trivial finite component. -/
def infiniteIdelesNormOneSubgroup : Subgroup (IdeleGroup (𝓞 K) K) :=
  infiniteIdelesSubgroup K ⊓ (ideleNorm (K := K)).ker

/-- Membership in `infiniteIdelesNormOneSubgroup K` means trivial finite component and idele
norm `1`. -/
@[simp]
theorem mem_infiniteIdelesNormOneSubgroup_iff {x : IdeleGroup (𝓞 K) K} :
    x ∈ infiniteIdelesNormOneSubgroup K ↔
      IdeleGroup.toFiniteIdele (𝓞 K) K x = 1 ∧ ideleNorm x = 1 :=
  Iff.rfl

/-- `infiniteIdelesNormOneSubgroup K` is a closed subgroup of `IdeleGroup (𝓞 K) K`. -/
theorem isClosed_infiniteIdelesNormOneSubgroup :
    IsClosed (infiniteIdelesNormOneSubgroup K : Set (IdeleGroup (𝓞 K) K)) :=
  (isClosed_infiniteIdelesSubgroup K).inter (isClosed_singleton.preimage continuous_ideleNorm)

variable {K}

/-- Every continuous one-parameter subgroup `γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K` has trivial finite
component: `toFiniteIdele (γ t) = 1` for all `t : ℝ≥0ˣ`. -/
@[simp]
theorem toFiniteIdele_oneParamSubgroup_eq_one
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (t : ℝ≥0ˣ) :
    IdeleGroup.toFiniteIdele (𝓞 K) K (γ t) = 1 := by
  let _ := connectedSpace_nnrealUnits
  let _ := totallyDisconnectedSpace_finiteIdeleGroup (𝓞 K) K
  let f : ℝ≥0ˣ → (FiniteAdeleRing (𝓞 K) K)ˣ := fun u ↦ IdeleGroup.toFiniteIdele (𝓞 K) K (γ u)
  have hf : Continuous f := (continuous_toFiniteIdele K).comp γ.continuous
  have hpre : IsPreconnected (Set.range f) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image f hf.continuousOn
  have hsub : (Set.range f).Subsingleton := hpre.subsingleton
  have h1 : f 1 = 1 := by simp [f]
  exact (hsub ⟨t, rfl⟩ ⟨1, rfl⟩).trans h1

/-- The finite adele coordinate of `γ t` is `1`. -/
@[simp]
theorem coe_snd_oneParamSubgroup_eq_one
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (t : ℝ≥0ˣ) :
    ((γ t : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) = 1 := by
  simpa only [IdeleGroup.coe_toFiniteIdele, Units.val_one] using
    congrArg Units.val (toFiniteIdele_oneParamSubgroup_eq_one γ t)

/-- The image of any continuous one-parameter subgroup `γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K` lies in
the closed subgroup `𝔸_{K,∞}ˣ × {1}`. -/
theorem oneParamSubgroup_range_le (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) :
    γ.toMonoidHom.range ≤ infiniteIdelesSubgroup K := by
  rintro _ ⟨t, rfl⟩
  exact toFiniteIdele_oneParamSubgroup_eq_one γ t

/-- Every value `γ t` is recovered from its archimedean component via
`IdeleGroup.ofInfiniteIdele`. -/
theorem oneParamSubgroup_eq_ofInfiniteIdele
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (t : ℝ≥0ˣ) :
    γ t = IdeleGroup.ofInfiniteIdele (𝓞 K) K
      (Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) (γ t)) := by
  apply Units.ext
  apply Prod.ext
  · rw [IdeleGroup.coe_ofInfiniteIdele]
    rfl
  · rw [IdeleGroup.coe_ofInfiniteIdele]
    exact coe_snd_oneParamSubgroup_eq_one γ t

end FiniteIdelesDisconnected

/-! ### Archimedean mixed-space coordinates, infinitesimal generator, and idele norm exponent -/

section MixedSpaceGenerator

variable {K : Type*} [Field K] [NumberField K]

/-- Transport the archimedean component of a continuous one-parameter subgroup `γ` to the
Minkowski mixed space `mixedSpace K = ℝ^{r_1} × ℂ^{r_2}`. -/
def mixedOneParam (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (t : ℝ≥0ˣ) : mixedSpace K :=
  InfiniteAdeleRing.ringEquiv_mixedSpace K (γ t : AdeleRing (𝓞 K) K).1

/-- Definitional formula for `mixedOneParam`. -/
theorem mixedOneParam_def (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (t : ℝ≥0ˣ) :
    mixedOneParam γ t = InfiniteAdeleRing.ringEquiv_mixedSpace K (γ t : AdeleRing (𝓞 K) K).1 := by
  rfl

/-- `mixedOneParam γ` sends `1` to `1`. -/
@[simp]
theorem mixedOneParam_one (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) :
    mixedOneParam γ 1 = 1 := by
  rw [mixedOneParam, map_one, Units.val_one, Prod.fst_one, map_one]

/-- `mixedOneParam γ` is multiplicative. -/
theorem mixedOneParam_mul (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (s t : ℝ≥0ˣ) :
    mixedOneParam γ (s * t) = mixedOneParam γ s * mixedOneParam γ t := by
  rw [mixedOneParam, map_mul, Units.val_mul, AdeleRing.fst_mul, map_mul]
  rfl

/-- `mixedOneParam γ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_mixedOneParam (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) :
    Continuous (mixedOneParam γ) :=
  (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).comp
    (continuous_fst.comp (Units.continuous_val.comp γ.continuous))

/-- The continuous homomorphism `ℝ≥0ˣ →ₜ* ℝˣ` at a real place `w`. -/
private def realPlaceHom (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (w : {w : InfinitePlace K // w.IsReal}) : ℝ≥0ˣ →ₜ* ℝˣ where
  toMonoidHom :=
    (Units.map ((Pi.evalMonoidHom (fun _ : {w : InfinitePlace K // w.IsReal} ↦ ℝ) w).comp
      ((MonoidHom.fst _ _).comp
        ((InfiniteAdeleRing.ringEquiv_mixedSpace K).toMonoidHom.comp
          (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)))))).comp
      γ.toMonoidHom
  continuous_toFun :=
    (Continuous.units_map _ ((continuous_apply w).comp
      (continuous_fst.comp ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).comp
        continuous_fst)))).comp γ.continuous

/-- The continuous homomorphism `ℝ≥0ˣ →ₜ* ℂˣ` at a complex place `w`. -/
private def complexPlaceHom (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (w : {w : InfinitePlace K // w.IsComplex}) : ℝ≥0ˣ →ₜ* ℂˣ where
  toMonoidHom :=
    (Units.map ((Pi.evalMonoidHom (fun _ : {w : InfinitePlace K // w.IsComplex} ↦ ℂ) w).comp
      ((MonoidHom.snd _ _).comp
        ((InfiniteAdeleRing.ringEquiv_mixedSpace K).toMonoidHom.comp
          (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)))))).comp
      γ.toMonoidHom
  continuous_toFun :=
    (Continuous.units_map _ ((continuous_apply w).comp
      (continuous_snd.comp ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).comp
        continuous_fst)))).comp γ.continuous

/-- The unique infinitesimal generator `c_γ ∈ mixedSpace K = ℝ^{r_1} × ℂ^{r_2}` of a continuous
one-parameter subgroup `γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K`, characterized by
`mixedOneParam γ t = exp (c_γ * log t)` coordinatewise. -/
def infinitesimalGenerator (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) : mixedSpace K :=
  (fun w ↦ (existsUnique_exp_mul_log_of_continuousMonoidHom_realUnits
      (realPlaceHom γ w)).choose,
   fun w ↦ (existsUnique_exp_mul_log_of_continuousMonoidHom_complexUnits
      (complexPlaceHom γ w)).choose)

/-- Real-place coordinate formula for `mixedOneParam γ t` in terms of `infinitesimalGenerator γ`. -/
theorem mixedOneParam_fst_apply (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (t : ℝ≥0ˣ)
    (w : {w : InfinitePlace K // w.IsReal}) :
    (mixedOneParam γ t).1 w = Real.exp ((infinitesimalGenerator γ).1 w * logNNRealUnits t) :=
  (existsUnique_exp_mul_log_of_continuousMonoidHom_realUnits
    (realPlaceHom γ w)).choose_spec.1 t

/-- Complex-place coordinate formula for `mixedOneParam γ t` in terms of
`infinitesimalGenerator γ`. -/
theorem mixedOneParam_snd_apply (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (t : ℝ≥0ˣ)
    (w : {w : InfinitePlace K // w.IsComplex}) :
    (mixedOneParam γ t).2 w =
      Complex.exp ((infinitesimalGenerator γ).2 w * (logNNRealUnits t : ℂ)) :=
  (existsUnique_exp_mul_log_of_continuousMonoidHom_complexUnits
    (complexPlaceHom γ w)).choose_spec.1 t

/-- Real-parameter extension of `mixedOneParam γ` to all `t : ℝ`, equal to `mixedOneParam γ t`
for `t > 0` and smooth on `(0, ∞)`. -/
def mixedOneParamReal (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (t : ℝ) : mixedSpace K :=
  (fun w ↦ Real.exp ((infinitesimalGenerator γ).1 w * Real.log t),
   fun w ↦ Complex.exp ((infinitesimalGenerator γ).2 w * (Real.log t : ℂ)))

/-- On `t > 0`, `mixedOneParamReal γ t` agrees with `mixedOneParam γ (posNNRealUnits t ht)`. -/
theorem mixedOneParamReal_eq_mixedOneParam (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    {t : ℝ} (ht : 0 < t) :
    mixedOneParamReal γ t = mixedOneParam γ (posNNRealUnits t ht) := by
  apply Prod.ext
  · ext w
    rw [mixedOneParam_fst_apply, logNNRealUnits_def, coe_posNNRealUnits]
    rfl
  · ext w
    rw [mixedOneParam_snd_apply, logNNRealUnits_def, coe_posNNRealUnits]
    rfl

/-- Evaluation of `mixedOneParamReal γ` at a positive unit `t : ℝ≥0ˣ` recovers
`mixedOneParam γ t`. -/
@[simp]
theorem mixedOneParamReal_coe (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (t : ℝ≥0ˣ) :
    mixedOneParamReal γ ((t : ℝ≥0) : ℝ) = mixedOneParam γ t := by
  simpa using mixedOneParamReal_eq_mixedOneParam γ (coe_nnrealUnits_pos t)

/-- `mixedOneParamReal γ 1 = 1`. -/
@[simp]
theorem mixedOneParamReal_one (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) :
    mixedOneParamReal γ 1 = 1 := by
  simpa using mixedOneParamReal_eq_mixedOneParam γ zero_lt_one

/-- `mixedOneParamReal γ` is multiplicative on `(0, ∞)`. -/
theorem mixedOneParamReal_mul (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    mixedOneParamReal γ (s * t) = mixedOneParamReal γ s * mixedOneParamReal γ t := by
  rw [mixedOneParamReal_eq_mixedOneParam γ (mul_pos hs ht),
    mixedOneParamReal_eq_mixedOneParam γ hs,
    mixedOneParamReal_eq_mixedOneParam γ ht,
    posNNRealUnits_mul, mixedOneParam_mul]

/-- Smoothness (`C^∞`) of `mixedOneParamReal γ` on `(0, ∞)`. -/
theorem contDiffOn_mixedOneParamReal [DecidablePred (InfinitePlace.IsReal (K := K))]
    [DecidablePred (InfinitePlace.IsComplex (K := K))]
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) :
    ContDiffOn ℝ ⊤ (mixedOneParamReal γ) (Set.Ioi (0 : ℝ)) := by
  have hlog : ContDiffOn ℝ ⊤ Real.log (Set.Ioi (0 : ℝ)) :=
    Real.contDiffOn_log.mono fun t ht ↦ ne_of_gt ht
  refine ContDiffOn.prodMk ?_ ?_
  · refine contDiffOn_pi.mpr fun w ↦ ?_
    exact Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hlog)
  · refine contDiffOn_pi.mpr fun w ↦ ?_
    have hlogC : ContDiffOn ℝ ⊤ (fun t : ℝ ↦ (Real.log t : ℂ)) (Set.Ioi (0 : ℝ)) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hlog
    have hexpC : ContDiff ℝ (⊤ : WithTop ℕ∞) Complex.exp :=
      (Complex.contDiff_exp (𝕜 := ℂ) (n := (⊤ : WithTop ℕ∞))).restrict_scalars ℝ
    exact hexpC.comp_contDiffOn (contDiffOn_const.mul hlogC)

/-- Derivative of `mixedOneParamReal γ` at any `t > 0`:
`d/dt γ_∞(t) = t⁻¹ • (c_γ * γ_∞(t))`. -/
theorem hasDerivAt_mixedOneParamReal (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (mixedOneParamReal γ)
      (t⁻¹ • (infinitesimalGenerator γ * mixedOneParamReal γ t)) t := by
  classical
  have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
  have h1 : HasDerivAt (fun s : ℝ ↦ (mixedOneParamReal γ s).1)
      (t⁻¹ • (infinitesimalGenerator γ * mixedOneParamReal γ t)).1 t := by
    refine hasDerivAt_pi.mpr fun w ↦ ?_
    have ha : HasDerivAt (fun s : ℝ ↦ (infinitesimalGenerator γ).1 w * Real.log s)
        ((infinitesimalGenerator γ).1 w * t⁻¹) t := hlog.const_mul _
    have hval : Real.exp ((infinitesimalGenerator γ).1 w * Real.log t) *
        ((infinitesimalGenerator γ).1 w * t⁻¹) =
        (t⁻¹ • (infinitesimalGenerator γ * mixedOneParamReal γ t)).1 w := by
      change Real.exp ((infinitesimalGenerator γ).1 w * Real.log t) *
          ((infinitesimalGenerator γ).1 w * t⁻¹) =
        t⁻¹ * ((infinitesimalGenerator γ).1 w *
          Real.exp ((infinitesimalGenerator γ).1 w * Real.log t))
      ring
    exact hval ▸ ha.exp
  have h2 : HasDerivAt (fun s : ℝ ↦ (mixedOneParamReal γ s).2)
      (t⁻¹ • (infinitesimalGenerator γ * mixedOneParamReal γ t)).2 t := by
    refine hasDerivAt_pi.mpr fun w ↦ ?_
    have hlogC : HasDerivAt (fun s : ℝ ↦ (Real.log s : ℂ)) (t⁻¹ : ℂ) t := by
      simpa using hlog.ofReal_comp
    have ha : HasDerivAt (fun s : ℝ ↦ (infinitesimalGenerator γ).2 w * (Real.log s : ℂ))
        ((infinitesimalGenerator γ).2 w * (t⁻¹ : ℂ)) t := hlogC.const_mul _
    have hval : Complex.exp ((infinitesimalGenerator γ).2 w * (Real.log t : ℂ)) *
        ((infinitesimalGenerator γ).2 w * (t⁻¹ : ℂ)) =
        (t⁻¹ • (infinitesimalGenerator γ * mixedOneParamReal γ t)).2 w := by
      simp only [Prod.smul_snd, Prod.snd_mul, Pi.smul_apply, Pi.mul_apply, Complex.real_smul,
        mixedOneParamReal, Complex.ofReal_inv]
      ring
    exact hval ▸ ha.cexp
  exact h1.prodMk h2

/-- Derivative of `mixedOneParamReal γ` at `t = 1` is `infinitesimalGenerator γ`. -/
theorem hasDerivAt_mixedOneParamReal_one (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) :
    HasDerivAt (mixedOneParamReal γ) (infinitesimalGenerator γ) 1 := by
  simpa [mixedOneParamReal_one] using hasDerivAt_mixedOneParamReal γ zero_lt_one

/-- Uniqueness of the infinitesimal generator: `infinitesimalGenerator γ = 0` iff `γ = 1`. -/
theorem infinitesimalGenerator_eq_zero_iff (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) :
    infinitesimalGenerator γ = 0 ↔ ∀ t : ℝ≥0ˣ, γ t = 1 := by
  classical
  constructor
  · intro h0 t
    have hmix : mixedOneParam γ t = 1 := by
      apply Prod.ext
      · ext w
        rw [mixedOneParam_fst_apply, h0]
        simp
      · ext w
        rw [mixedOneParam_snd_apply, h0]
        simp
    have hinf : (γ t : AdeleRing (𝓞 K) K).1 = 1 := by
      apply (InfiniteAdeleRing.ringEquiv_mixedSpace K).injective
      rw [map_one]
      exact hmix
    apply Units.ext
    apply Prod.ext
    · exact hinf
    · exact coe_snd_oneParamSubgroup_eq_one γ t
  · intro h1
    have hev : mixedOneParamReal γ =ᶠ[nhds (1 : ℝ)] fun _ ↦ (1 : mixedSpace K) := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
      rw [mixedOneParamReal_eq_mixedOneParam γ ht, mixedOneParam, h1, Units.val_one, Prod.fst_one,
        map_one]
    have h0 : HasDerivAt (mixedOneParamReal γ) 0 1 :=
      (hasDerivAt_const (1 : ℝ) (1 : mixedSpace K)).congr_of_eventuallyEq hev
    exact (hasDerivAt_mixedOneParamReal_one γ).unique h0

/-- The real exponent `α_γ` such that `|γ(t)|_K = t ^ α_γ`, explicitly given by
`∑_{w real} c_{γ,w} + ∑_{w complex} 2 Re(c_{γ,w})`. -/
def ideleNormExponent (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) : ℝ := by
  classical
  exact ∑ w : InfinitePlace K,
    if hw : w.IsReal then (infinitesimalGenerator γ).1 ⟨w, hw⟩
    else 2 * ((infinitesimalGenerator γ).2 ⟨w, not_isReal_iff_isComplex.mp hw⟩).re

/-- Exact formula for the idele norm of a continuous one-parameter subgroup:
`|γ(t)|_K = t ^ (ideleNormExponent γ)` for all `t : ℝ≥0ˣ`. -/
theorem coe_ideleNorm_oneParam_eq_rpow (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (t : ℝ≥0ˣ) :
    ((ideleNorm (γ t) : ℝ≥0) : ℝ) = ((t : ℝ≥0) : ℝ) ^ ideleNormExponent γ := by
  classical
  have hfin : IdeleGroup.toFiniteIdele (𝓞 K) K (γ t) ∈ FiniteAdeleRing.integralUnits (𝓞 K) K := by
    rw [toFiniteIdele_oneParamSubgroup_eq_one]
    exact (FiniteAdeleRing.integralUnits (𝓞 K) K).one_mem
  rw [← mixedEmbedding_norm_eq_ideleNorm hfin]
  change mixedEmbedding.norm (mixedOneParam γ t) = ((t : ℝ≥0) : ℝ) ^ ideleNormExponent γ
  rw [mixedEmbedding.norm_apply]
  have hfactor (w : InfinitePlace K) :
      normAtPlace w (mixedOneParam γ t) ^ w.mult =
        Real.exp ((if hw : w.IsReal then (infinitesimalGenerator γ).1 ⟨w, hw⟩
          else 2 * ((infinitesimalGenerator γ).2 ⟨w, not_isReal_iff_isComplex.mp hw⟩).re) *
          logNNRealUnits t) := by
    split_ifs with hw
    · rw [normAtPlace_apply_of_isReal hw, mult_isReal ⟨w, hw⟩, pow_one,
        mixedOneParam_fst_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    · have hwc : w.IsComplex := not_isReal_iff_isComplex.mp hw
      rw [normAtPlace_apply_of_isComplex hwc, mult_isComplex ⟨w, hwc⟩,
        mixedOneParam_snd_apply, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
  simp_rw [hfactor]
  rw [← Real.exp_sum, Real.rpow_def_of_pos (coe_nnrealUnits_pos t), ← logNNRealUnits_def,
    ideleNormExponent, ← Finset.sum_mul, mul_comm]

/-- As continuous group homomorphisms, `ideleNorm ∘ γ = nnrealUnitsPowHom (ideleNormExponent γ)`. -/
theorem ideleNorm_comp_oneParam_eq (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) :
    (ContinuousMonoidHom.mk (ideleNorm (K := K)) continuous_ideleNorm).comp γ =
      nnrealUnitsPowHom (ideleNormExponent γ) := by
  ext t
  change ((ideleNorm (γ t) : ℝ≥0) : ℝ) = ((nnrealUnitsPowHom (ideleNormExponent γ) t : ℝ≥0) : ℝ)
  rw [coe_ideleNorm_oneParam_eq_rpow, coe_nnrealUnitsPowHom]

end MixedSpaceGenerator

/-! ### Dichotomy for continuous one-parameter subgroups and examples -/

section DichotomyAndExamples

variable {K : Type*} [Field K] [NumberField K]

/-- The image of `γ` lies in `infiniteIdelesNormOneSubgroup K` iff `ideleNormExponent γ = 0`. -/
theorem range_le_infiniteIdelesNormOneSubgroup_iff (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) :
    γ.toMonoidHom.range ≤ infiniteIdelesNormOneSubgroup K ↔ ideleNormExponent γ = 0 := by
  constructor
  · intro hle
    have hmem : γ (expNNRealUnits 1) ∈ infiniteIdelesNormOneSubgroup K :=
      hle ⟨expNNRealUnits 1, rfl⟩
    have h2 : ((ideleNorm (γ (expNNRealUnits 1)) : ℝ≥0) : ℝ) = 1 := by
      rw [((mem_infiniteIdelesNormOneSubgroup_iff K).mp hmem).2]
      simp
    rw [coe_ideleNorm_oneParam_eq_rpow, coe_expNNRealUnits,
      Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul, Real.exp_eq_one_iff] at h2
    exact h2
  · rintro h0 _ ⟨t, rfl⟩
    refine ⟨toFiniteIdele_oneParamSubgroup_eq_one γ t, ?_⟩
    apply Units.ext
    apply NNReal.eq
    change ((ideleNorm (γ t) : ℝ≥0) : ℝ) = 1
    rw [coe_ideleNorm_oneParam_eq_rpow, h0, Real.rpow_zero]

/-- **Classification dichotomy for continuous one-parameter subgroups of the idele group**:
every continuous homomorphism `γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K` has image inside the closed
subgroup `infiniteIdelesSubgroup K = 𝔸_{K,∞}ˣ × {1}` and satisfies exclusively one of:
1. There exists a unique nonzero `α : ℝ` such that `|γ(t)|_K = t ^ α` for all `t`, in which case
   `|·|_K ∘ γ` equals the smooth topological group automorphism `nnrealUnitsPowEquiv α hα`;
2. `γ(ℝ≥0ˣ) ⊆ infiniteIdelesNormOneSubgroup K = 𝔸_{K,∞}^{×,1} × {1}`. -/
theorem oneParamSubgroup_dichotomy (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) :
    γ.toMonoidHom.range ≤ infiniteIdelesSubgroup K ∧
      Xor
        (∃! α : ℝ, α ≠ 0 ∧
          (∀ t : ℝ≥0ˣ, ((ideleNorm (γ t) : ℝ≥0) : ℝ) = ((t : ℝ≥0) : ℝ) ^ α) ∧
          (ContinuousMonoidHom.mk (ideleNorm (K := K)) continuous_ideleNorm).comp γ =
            nnrealUnitsPowHom α)
        (γ.toMonoidHom.range ≤ infiniteIdelesNormOneSubgroup K) := by
  refine ⟨oneParamSubgroup_range_le γ, ?_⟩
  by_cases hα : ideleNormExponent γ = 0
  · refine Or.inr ⟨(range_le_infiniteIdelesNormOneSubgroup_iff γ).mpr hα, ?_⟩
    rintro ⟨α, ⟨hα_ne, hpow, _⟩, _⟩
    have h1 : ((ideleNorm (γ (expNNRealUnits 1)) : ℝ≥0) : ℝ) = Real.exp α := by
      rw [hpow, coe_expNNRealUnits, Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
    have h2 : ((ideleNorm (γ (expNNRealUnits 1)) : ℝ≥0) : ℝ) = 1 := by
      rw [coe_ideleNorm_oneParam_eq_rpow, hα, Real.rpow_zero]
    rw [h2, eq_comm, Real.exp_eq_one_iff] at h1
    exact hα_ne h1
  · refine Or.inl ⟨⟨ideleNormExponent γ,
      ⟨hα, coe_ideleNorm_oneParam_eq_rpow γ, ideleNorm_comp_oneParam_eq γ⟩, ?_⟩, ?_⟩
    · rintro β ⟨_, _, hcomp⟩
      exact (existsUnique_rpow_of_continuousMonoidHom_nnrealUnits
        ((ContinuousMonoidHom.mk (ideleNorm (K := K)) continuous_ideleNorm).comp γ)).unique
        hcomp (ideleNorm_comp_oneParam_eq γ)
    · rw [range_le_infiniteIdelesNormOneSubgroup_iff]
      exact hα

/-- Any continuous homomorphic section `τ` of the idele norm has exponent `1`. -/
theorem ideleNormExponent_eq_one_of_section (τ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (hτ : ∀ t : ℝ≥0ˣ, ideleNorm (τ t) = t) :
    ideleNormExponent τ = 1 := by
  have h1 := coe_ideleNorm_oneParam_eq_rpow τ (expNNRealUnits 1)
  rw [hτ, coe_expNNRealUnits, Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul] at h1
  exact (Real.exp_injective h1).symm

/-- TauCeti's canonical section `ideleNormSection K w` at an infinite place `w` falls in Case (1)
of the dichotomy with exponent `1`. -/
theorem ideleNormSection_case_one (w : InfinitePlace K) :
    ideleNormExponent (ideleNormSection K w) = 1 ∧
      ¬ (ideleNormSection K w).toMonoidHom.range ≤ infiniteIdelesNormOneSubgroup K := by
  have hexp : ideleNormExponent (ideleNormSection K w) = 1 :=
    ideleNormExponent_eq_one_of_section (ideleNormSection K w) (ideleNorm_ideleNormSection w)
  refine ⟨hexp, ?_⟩
  rw [range_le_infiniteIdelesNormOneSubgroup_iff, hexp]
  exact one_ne_zero

/-- At any complex place `w` of `K`, rotating by `t ↦ exp (i * log t)` defines a nontrivial
continuous one-parameter subgroup whose image lies in `infiniteIdelesNormOneSubgroup K`
(Case (2) of the dichotomy). -/
theorem exists_nontrivial_normOne_oneParamSubgroup_of_isComplex
    (w : InfinitePlace K) (hw : w.IsComplex) :
    ∃ γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K,
      γ.toMonoidHom.range ≤ infiniteIdelesNormOneSubgroup K ∧ ∃ t : ℝ≥0ˣ, γ t ≠ 1 := by
  let e : ℂ ≃+* w.Completion := (Completion.ringEquivComplexOfIsComplex hw).symm
  have he_cont : Continuous e :=
    (Completion.isometryEquivComplexOfIsComplex hw).symm.continuous
  let rotC : ℝ≥0ˣ →ₜ* ℂˣ :=
    { toFun t :=
        Units.mk0 (Complex.exp (Complex.I * (logNNRealUnits t : ℂ))) (Complex.exp_ne_zero _)
      map_one' := Units.ext <| by simp
      map_mul' s t := Units.ext <| by
        simp [logNNRealUnits_mul, mul_add, Complex.exp_add]
      continuous_toFun := by
        rw [Units.continuous_iff]
        refine ⟨Complex.continuous_exp.comp
          ((continuous_const (y := Complex.I)).mul
            (Complex.continuous_ofReal.comp continuous_logNNRealUnits)), ?_⟩
        refine (Complex.continuous_exp.comp (continuous_neg.comp
          ((continuous_const (y := Complex.I)).mul
            (Complex.continuous_ofReal.comp continuous_logNNRealUnits)))).congr fun t ↦ ?_
        change Complex.exp (-(Complex.I * (logNNRealUnits t : ℂ))) =
          ((Units.mk0 (Complex.exp (Complex.I * (logNNRealUnits t : ℂ)))
            (Complex.exp_ne_zero _))⁻¹ : ℂˣ).val
        rw [Units.val_inv_eq_inv_val, Units.val_mk0, Complex.exp_neg] }
  let γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K :=
    { toMonoidHom :=
        (IdeleGroup.ofCompletion (𝓞 K) K w).comp ((Units.map e.toMonoidHom).comp rotC.toMonoidHom)
      continuous_toFun :=
        (IdeleGroup.continuous_ofCompletion (𝓞 K) K w).comp
          ((Continuous.units_map _ he_cont).comp rotC.continuous) }
  have hγ (t : ℝ≥0ˣ) :
      γ t = IdeleGroup.ofCompletion (𝓞 K) K w (Units.map e.toMonoidHom (rotC t)) := rfl
  refine ⟨γ, ?_, expNNRealUnits Real.pi, ?_⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨toFiniteIdele_oneParamSubgroup_eq_one γ t, ?_⟩
    apply Units.ext
    apply NNReal.eq
    change ((ideleNorm (γ t) : ℝ≥0) : ℝ) = 1
    rw [hγ, coe_ideleNorm_ofCompletion, completionNormalizedAbsValue_apply]
    have hnorm : ‖(Units.map e.toMonoidHom (rotC t) : w.Completion)‖ = 1 := by
      have hmap0 : (Completion.isometryEquivComplexOfIsComplex hw).symm 0 = 0 := map_zero e
      have hiso :=
        (Completion.isometryEquivComplexOfIsComplex hw).symm.isometry.norm_map_of_map_zero
          hmap0 (rotC t : ℂ)
      change ‖e (rotC t : ℂ)‖ = 1
      have hnormC : ‖(rotC t : ℂ)‖ = 1 := by
        change ‖Complex.exp (Complex.I * (logNNRealUnits t : ℂ))‖ = 1
        rw [Complex.norm_exp]
        simp
      have heq : e (rotC t : ℂ) =
          (Completion.isometryEquivComplexOfIsComplex hw).symm (rotC t : ℂ) := rfl
      rw [heq, hiso, hnormC]
    rw [hnorm, one_pow]
  · intro h1
    have hcoord := congrArg (fun x ↦ (w.ideleInfiniteCoord x : w.Completion)) h1
    rw [hγ, InfinitePlace.ideleInfiniteCoord_ofCompletion_self, map_one, Units.val_one] at hcoord
    have he1 : e (rotC (expNNRealUnits Real.pi) : ℂ) = e 1 := by
      simpa [Units.coe_map] using hcoord
    have hpi : (rotC (expNNRealUnits Real.pi) : ℂ) = 1 := e.injective he1
    change Complex.exp (Complex.I * (logNNRealUnits (expNNRealUnits Real.pi) : ℂ)) = 1 at hpi
    rw [logNNRealUnits_expNNRealUnits, mul_comm, Complex.exp_pi_mul_I] at hpi
    norm_num at hpi

/-- Whenever `K` has two distinct infinite places `w₁ ≠ w₂`, the ratio of the two norm sections
defines a nontrivial continuous one-parameter subgroup in `infiniteIdelesNormOneSubgroup K`
(Case (2) of the dichotomy). -/
theorem exists_nontrivial_normOne_oneParamSubgroup_of_two_infinitePlaces
    {w₁ w₂ : InfinitePlace K} (hne : w₁ ≠ w₂) :
    ∃ γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K,
      γ.toMonoidHom.range ≤ infiniteIdelesNormOneSubgroup K ∧ ∃ t : ℝ≥0ˣ, γ t ≠ 1 := by
  let γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K :=
    { toFun t := ideleNormSection K w₁ t * (ideleNormSection K w₂ t)⁻¹
      map_one' := by simp
      map_mul' s t := by
        simp only [map_mul, mul_inv]
        ac_rfl
      continuous_toFun :=
        (ideleNormSection K w₁).continuous.mul
          (continuous_inv.comp (ideleNormSection K w₂).continuous) }
  have hγ (t : ℝ≥0ˣ) : γ t = ideleNormSection K w₁ t * (ideleNormSection K w₂ t)⁻¹ := rfl
  refine ⟨γ, ?_, expNNRealUnits 1, ?_⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨toFiniteIdele_oneParamSubgroup_eq_one γ t, ?_⟩
    change ideleNorm (γ t) = 1
    rw [hγ, map_mul, map_inv, ideleNorm_ideleNormSection, ideleNorm_ideleNormSection,
      mul_inv_cancel]
  · intro h1
    have hcoord := congrArg (fun x ↦ completionNormalizedAbsValue w₁ (w₁.ideleInfiniteCoord x)) h1
    rw [hγ, ideleNormSection_apply, ideleNormSection_apply, map_mul, map_inv,
      InfinitePlace.ideleInfiniteCoord_ofCompletion_self,
      InfinitePlace.ideleInfiniteCoord_ofCompletion_of_ne w₁ hne, inv_one, mul_one,
      completionNormalizedAbsValue_completionNormSection, coe_expNNRealUnits,
      map_one, Units.val_one, map_one] at hcoord
    exact one_ne_zero ((Real.exp_eq_one_iff 1).mp hcoord)

/-- Over `ℚ`, every continuous one-parameter subgroup in `infiniteIdelesNormOneSubgroup ℚ` is
trivial, because `ℚ` has a single infinite place and it is real. -/
theorem rat_oneParamSubgroup_eq_one_of_mem_normOne
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 ℚ) ℚ)
    (hγ : γ.toMonoidHom.range ≤ infiniteIdelesNormOneSubgroup ℚ) (t : ℝ≥0ˣ) :
    γ t = 1 := by
  classical
  have hexp0 : ideleNormExponent γ = 0 :=
    (range_le_infiniteIdelesNormOneSubgroup_iff γ).mp hγ
  have hnoC : IsEmpty {w : InfinitePlace ℚ // w.IsComplex} :=
    ⟨fun w ↦ by
      have hr : w.1.IsReal := Subsingleton.elim w.1 Rat.infinitePlace ▸ Rat.isReal_infinitePlace
      exact not_isComplex_iff_isReal.mpr hr w.2⟩
  have hc0 : infinitesimalGenerator γ = 0 := by
    apply Prod.ext
    · ext w
      have hsum : (infinitesimalGenerator γ).1 w = 0 := by
        rw [ideleNormExponent, Finset.sum_eq_single w.1
          (fun v _ hv ↦ (hv (Subsingleton.elim v w.1)).elim)
          (fun h ↦ (h (Finset.mem_univ w.1)).elim)] at hexp0
        simpa [w.2] using hexp0
      exact hsum
    · ext w
      exact (hnoC.false w).elim
  exact (infinitesimalGenerator_eq_zero_iff γ).mp hc0 t

end DichotomyAndExamples

end NumberField.AdelicTheta
