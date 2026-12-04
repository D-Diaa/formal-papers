/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.FreeBoundaryConjugate
public import PaperLib.Analysis.BoundedVariation.CheegerFunctional
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.BoundedVariation.LebesgueDecomposition
public import TauCeti.Analysis.BoundedVariation.Space
public import TauCeti.Analysis.BoundedVariation.Perimeter

import PaperLib.Analysis.BoundedVariation.TruncationLebesgue
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Free-Boundary Minimal Surface and Total-Variation Variational Functionals

This module defines the Sobolev ($W^{1,1}_0$) and relaxed $BV$ free-boundary minimal surface
functionals together with their positively $1$-homogeneous total-variation counterparts on open
domains $D \subseteq E$ in a finite-dimensional real inner product space:

1. **Sobolev ($W^{1,1}$ and $W^{1,1}_0$) functionals**:
   - `PaperLib.CalculusOfVariations.sobolevAreaFunctional D u`:
     $\int_D \sqrt{1 + \|\nabla u(x)\|^2}\,dx$.
   - `PaperLib.CalculusOfVariations.sobolevTVFunctional D u`:
     $\int_D (1 + \|\nabla u(x)\|)\,dx$.
   - `PaperLib.CalculusOfVariations.sobolevFreeBoundaryAreaEnergy D lam u`:
     $\int_D \sqrt{1 + \|\nabla u\|^2}\,dx - \lambda |D \cap \{u \ge 1\}|$.
   - `PaperLib.CalculusOfVariations.sobolevFreeBoundaryTVEnergy D lam u`:
     $\int_D (1 + \|\nabla u\|)\,dx - \lambda |D \cap \{u = 1\}|$.
   - `PaperLib.CalculusOfVariations.freeBoundaryAreaInf D lam` ($\beta(\lambda)$) and
     `PaperLib.CalculusOfVariations.freeBoundaryTVInf D lam` ($\beta_0(\lambda)$), with the
     sandwich comparison `freeBoundaryAreaInf D lam ≤ freeBoundaryTVInf D lam` for $\lambda \ge 0$
     and monotonicity in $\lambda$.
2. **Relaxed $BV$ functionals and indicator identity**:
   - `PaperLib.CalculusOfVariations.bvAreaFunctional D u`:
     $\int_D \sqrt{1 + \|\nabla u(x)\|^2}\,dx + |D(\mathbf{1}_D u)|(E) - \int_D \|\nabla
     u(x)\|\,dx$,
     combining the absolutely continuous area energy with the interior singular and boundary jump
     total variation of the zero extension $\mathbf{1}_D u$.
   - `PaperLib.CalculusOfVariations.relaxedFreeBoundaryAreaEnergy D lam u` ($E_\lambda(u)$) and
     `PaperLib.CalculusOfVariations.relaxedFreeBoundaryTVEnergy D lam u` ($E_\lambda^0(u)$).
   - Exact coincidence on characteristic functions $u = \mathbf{1}_\Omega$ ($\Omega \subseteq D$ of
     finite perimeter):
     $E_\lambda(\mathbf{1}_\Omega) = E_\lambda^0(\mathbf{1}_\Omega) = |D| + P(\Omega) - \lambda
     |\Omega|$.
3. **Concrete planar unit disk witness**: explicit evaluation at $u = 0$ on the open unit disk
   $B(0, 1) \subseteq \mathbb{R}^2$.

All results are proved under standard Lean axioms without additional axioms.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace PaperLib.CalculusOfVariations

public section

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Sobolev $W^{1,1}$ and $W^{1,1}_0$ Free-Boundary Functionals -/

/-- Nonparametric area integral $\int_D \sqrt{1 + \|\nabla u(x)\|^2}\,dx$ for $u \in W^{1,1}(D)$. -/
def sobolevAreaFunctional (D : Opens E) (u : TauCeti.W1p volume D 1) : ℝ :=
  ∫ x in (D : Set E), Convex.areaIntegrand (TauCeti.W1p.gradient u x)

/-- Definitional unfolding of `PaperLib.CalculusOfVariations.sobolevAreaFunctional`. -/
theorem sobolevAreaFunctional_def (D : Opens E) (u : TauCeti.W1p volume D 1) :
    sobolevAreaFunctional D u =
      ∫ x in (D : Set E), Convex.areaIntegrand (TauCeti.W1p.gradient u x) := by
  rw [sobolevAreaFunctional]

/-- Pointwise evaluation formula for `PaperLib.CalculusOfVariations.sobolevAreaFunctional`. -/
@[simp]
theorem sobolevAreaFunctional_apply (D : Opens E) (u : TauCeti.W1p volume D 1) :
    sobolevAreaFunctional D u =
      ∫ x in (D : Set E), Real.sqrt (1 + ‖TauCeti.W1p.gradient u x‖ ^ 2) := by
  simp only [sobolevAreaFunctional_def, Convex.areaIntegrand_apply]

/-- Total-variation integral $\int_D (1 + \|\nabla u(x)\|)\,dx$ for $u \in W^{1,1}(D)$. -/
def sobolevTVFunctional (D : Opens E) (u : TauCeti.W1p volume D 1) : ℝ :=
  ∫ x in (D : Set E), (1 + ‖TauCeti.W1p.gradient u x‖)

/-- Definitional unfolding of `PaperLib.CalculusOfVariations.sobolevTVFunctional`. -/
theorem sobolevTVFunctional_def (D : Opens E) (u : TauCeti.W1p volume D 1) :
    sobolevTVFunctional D u = ∫ x in (D : Set E), (1 + ‖TauCeti.W1p.gradient u x‖) := by
  rw [sobolevTVFunctional]

/-- Free-boundary minimal surface energy
$u \mapsto \int_D \sqrt{1 + \|\nabla u\|^2}\,dx - \lambda |D \cap \{u \ge 1\}|$ on $W^{1,1}(D)$. -/
def sobolevFreeBoundaryAreaEnergy (D : Opens E) (lam : ℝ) (u : TauCeti.W1p volume D 1) : ℝ :=
  sobolevAreaFunctional D u - lam * volume.real ((D : Set E) ∩ {x | 1 ≤ TauCeti.W1p.value u x})

/-- Definitional unfolding of `PaperLib.CalculusOfVariations.sobolevFreeBoundaryAreaEnergy`. -/
theorem sobolevFreeBoundaryAreaEnergy_def (D : Opens E) (lam : ℝ) (u : TauCeti.W1p volume D 1) :
    sobolevFreeBoundaryAreaEnergy D lam u =
      sobolevAreaFunctional D u -
        lam * volume.real ((D : Set E) ∩ {x | 1 ≤ TauCeti.W1p.value u x}) := by
  rw [sobolevFreeBoundaryAreaEnergy]

/-- Free-boundary total-variation energy
$u \mapsto \int_D (1 + \|\nabla u\|)\,dx - \lambda |D \cap \{u = 1\}|$ on $W^{1,1}(D)$. -/
def sobolevFreeBoundaryTVEnergy (D : Opens E) (lam : ℝ) (u : TauCeti.W1p volume D 1) : ℝ :=
  sobolevTVFunctional D u - lam * volume.real ((D : Set E) ∩ {x | TauCeti.W1p.value u x = 1})

/-- Definitional unfolding of `PaperLib.CalculusOfVariations.sobolevFreeBoundaryTVEnergy`. -/
theorem sobolevFreeBoundaryTVEnergy_def (D : Opens E) (lam : ℝ) (u : TauCeti.W1p volume D 1) :
    sobolevFreeBoundaryTVEnergy D lam u =
      sobolevTVFunctional D u -
        lam * volume.real ((D : Set E) ∩ {x | TauCeti.W1p.value u x = 1}) := by
  rw [sobolevFreeBoundaryTVEnergy]

/-- On any domain $D$ of finite volume, `sobolevTVFunctional D u` decomposes as
$|D| + \int_D \|\nabla u(x)\|\,dx$. -/
theorem sobolevTVFunctional_eq_volume_add_integral_norm {D : Opens E}
    (hD : volume (D : Set E) < ⊤) (u : TauCeti.W1p volume D 1) :
    sobolevTVFunctional D u =
      volume.real (D : Set E) + ∫ x in (D : Set E), ‖TauCeti.W1p.gradient u x‖ := by
  have : Fact (volume (D : Set E) < ⊤) := ⟨hD⟩
  have h1 : IntegrableOn (fun _ : E ↦ (1 : ℝ)) (D : Set E) volume := integrableOn_const
  have hg : IntegrableOn (fun x ↦ ‖TauCeti.W1p.gradient u x‖) (D : Set E) volume :=
    (memLp_one_iff_integrable.mp (Lp.memLp (TauCeti.W1p.gradient u))).norm
  rw [sobolevTVFunctional_def, integral_add h1 hg, setIntegral_const, smul_eq_mul, mul_one]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_areaIntegrand :
    Continuous (Convex.areaIntegrand (E := E)) := by
  have heq : (Convex.areaIntegrand (E := E)) = fun z : E ↦ Real.sqrt (1 + ‖z‖ ^ 2) :=
    Convex.areaIntegrand_def
  rw [heq]
  exact Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))

/-- On any domain $D$ of finite volume, `sobolevAreaFunctional D u` is bounded below by
$\int_D \|\nabla u\|\,dx$. -/
theorem integral_norm_gradient_le_sobolevAreaFunctional {D : Opens E}
    (hD : volume (D : Set E) < ⊤) (u : TauCeti.W1p volume D 1) :
    ∫ x in (D : Set E), ‖TauCeti.W1p.gradient u x‖ ≤ sobolevAreaFunctional D u := by
  have : Fact (volume (D : Set E) < ⊤) := ⟨hD⟩
  have hg : IntegrableOn (fun x ↦ ‖TauCeti.W1p.gradient u x‖) (D : Set E) volume :=
    (memLp_one_iff_integrable.mp (Lp.memLp (TauCeti.W1p.gradient u))).norm
  have h1 : IntegrableOn (fun _ : E ↦ (1 : ℝ)) (D : Set E) volume := integrableOn_const
  have ha : IntegrableOn (fun x ↦ Convex.areaIntegrand (TauCeti.W1p.gradient u x))
      (D : Set E) volume := by
    refine (h1.add hg).mono' ?_ ?_
    · exact continuous_areaIntegrand.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
    · filter_upwards with x
      rw [Real.norm_of_nonneg (Convex.areaIntegrand_nonneg _), Pi.add_apply]
      exact Convex.areaIntegrand_le_one_add_norm _
  rw [sobolevAreaFunctional_def]
  exact setIntegral_mono_on hg ha D.isOpen.measurableSet fun x _ ↦
    Convex.norm_le_areaIntegrand (TauCeti.W1p.gradient u x)

/-- Upper bound `sobolevAreaFunctional D u ≤ sobolevTVFunctional D u` on finite-volume domains. -/
theorem sobolevAreaFunctional_le_sobolevTVFunctional {D : Opens E}
    (hD : volume (D : Set E) < ⊤) (u : TauCeti.W1p volume D 1) :
    sobolevAreaFunctional D u ≤ sobolevTVFunctional D u := by
  have : Fact (volume (D : Set E) < ⊤) := ⟨hD⟩
  have hg : IntegrableOn (fun x ↦ ‖TauCeti.W1p.gradient u x‖) (D : Set E) volume :=
    (memLp_one_iff_integrable.mp (Lp.memLp (TauCeti.W1p.gradient u))).norm
  have h1 : IntegrableOn (fun _ : E ↦ (1 : ℝ)) (D : Set E) volume := integrableOn_const
  have ha : IntegrableOn (fun x ↦ Convex.areaIntegrand (TauCeti.W1p.gradient u x))
      (D : Set E) volume := by
    refine (h1.add hg).mono' ?_ ?_
    · exact continuous_areaIntegrand.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
    · filter_upwards with x
      rw [Real.norm_of_nonneg (Convex.areaIntegrand_nonneg _), Pi.add_apply]
      exact Convex.areaIntegrand_le_one_add_norm _
  rw [sobolevAreaFunctional_def, sobolevTVFunctional_def]
  exact setIntegral_mono_on ha (h1.add hg) D.isOpen.measurableSet fun x _ ↦
    Convex.areaIntegrand_le_one_add_norm (TauCeti.W1p.gradient u x)

/-- At $u = 0$, `sobolevAreaFunctional D 0 = volume.real (D : Set E)`. -/
theorem sobolevAreaFunctional_zero (D : Opens E) :
    sobolevAreaFunctional D 0 = volume.real (D : Set E) := by
  have hg0 : (TauCeti.W1p.gradient (0 : TauCeti.W1p volume D 1) : E → E) =ᵐ[
      volume.restrict (D : Set E)] 0 := by
    rw [← TauCeti.W1p.gradientL_apply, map_zero]
    exact Lp.coeFn_zero E 1 (volume.restrict (D : Set E))
  have hae :
      (fun x ↦ Convex.areaIntegrand (TauCeti.W1p.gradient (0 : TauCeti.W1p volume D 1) x)) =ᵐ[
        volume.restrict (D : Set E)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hg0] with x hx
    rw [hx, Pi.zero_apply, Convex.areaIntegrand_zero]
  rw [sobolevAreaFunctional_def, integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one]

/-- At $u = 0$, `sobolevFreeBoundaryAreaEnergy D lam 0 = volume.real (D : Set E)`. -/
theorem sobolevFreeBoundaryAreaEnergy_zero (D : Opens E) (lam : ℝ) :
    sobolevFreeBoundaryAreaEnergy D lam 0 = volume.real (D : Set E) := by
  have hv0 : (TauCeti.W1p.value (0 : TauCeti.W1p volume D 1) : E → ℝ) =ᵐ[
      volume.restrict (D : Set E)] 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
    exact Lp.coeFn_zero ℝ 1 (volume.restrict (D : Set E))
  have hmeas :
      volume ((D : Set E) ∩ {x | 1 ≤ TauCeti.W1p.value (0 : TauCeti.W1p volume D 1) x}) = 0 := by
    have h0 : volume.restrict (D : Set E)
        {x | ¬ TauCeti.W1p.value (0 : TauCeti.W1p volume D 1) x = 0} = 0 :=
      ae_iff.mp hv0
    rw [Measure.restrict_apply₀' D.isOpen.nullMeasurableSet] at h0
    have hinter : {x | ¬ TauCeti.W1p.value (0 : TauCeti.W1p volume D 1) x = 0} ∩ (D : Set E) =
        (D : Set E) ∩ {x | ¬ TauCeti.W1p.value (0 : TauCeti.W1p volume D 1) x = 0} :=
      inter_comm _ _
    rw [hinter] at h0
    refine measure_mono_null (fun x hx ↦ ?_) h0
    simp only [mem_inter_iff, mem_ofPred_eq] at hx ⊢
    exact ⟨hx.1, fun hzero ↦ by linarith [hx.2]⟩
  simp only [sobolevFreeBoundaryAreaEnergy_def, sobolevAreaFunctional_zero, Measure.real_def,
    hmeas, ENNReal.toReal_zero, mul_zero, sub_zero]

/-- Infimum $\beta(\lambda)$ of the nonparametric minimal-surface free-boundary problem over
$W^{1,1}_0(D)$. -/
def freeBoundaryAreaInf (D : Opens E) (lam : ℝ) : EReal :=
  ⨅ (u : TauCeti.W1p0 volume D 1),
    (sobolevFreeBoundaryAreaEnergy D lam (u : TauCeti.W1p volume D 1) : EReal)

/-- Definitional unfolding of `PaperLib.CalculusOfVariations.freeBoundaryAreaInf`. -/
theorem freeBoundaryAreaInf_def (D : Opens E) (lam : ℝ) :
    freeBoundaryAreaInf D lam =
      ⨅ (u : TauCeti.W1p0 volume D 1),
        (sobolevFreeBoundaryAreaEnergy D lam (u : TauCeti.W1p volume D 1) : EReal) := by
  rw [freeBoundaryAreaInf]

/-- Infimum $\beta_0(\lambda)$ of the total-variation free-boundary problem over
$u \in W^{1,1}_0(D)$ satisfying $0 \le u \le 1$ almost everywhere on $D$. -/
def freeBoundaryTVInf (D : Opens E) (lam : ℝ) : EReal :=
  ⨅ (u : TauCeti.W1p0 volume D 1)
    (_ : ∀ᵐ x ∂volume.restrict (D : Set E),
      TauCeti.W1p.value (u : TauCeti.W1p volume D 1) x ∈ Set.Icc (0 : ℝ) 1),
    (sobolevFreeBoundaryTVEnergy D lam (u : TauCeti.W1p volume D 1) : EReal)

/-- Definitional unfolding of `PaperLib.CalculusOfVariations.freeBoundaryTVInf`. -/
theorem freeBoundaryTVInf_def (D : Opens E) (lam : ℝ) :
    freeBoundaryTVInf D lam =
      ⨅ (u : TauCeti.W1p0 volume D 1)
        (_ : ∀ᵐ x ∂volume.restrict (D : Set E),
          TauCeti.W1p.value (u : TauCeti.W1p volume D 1) x ∈ Set.Icc (0 : ℝ) 1),
        (sobolevFreeBoundaryTVEnergy D lam (u : TauCeti.W1p volume D 1) : EReal) := by
  rw [freeBoundaryTVInf]

/-- Every $u \in W^{1,1}_0(D)$ bounds `freeBoundaryAreaInf D lam` from above. -/
theorem freeBoundaryAreaInf_le_of_mem (D : Opens E) (lam : ℝ) (u : TauCeti.W1p0 volume D 1) :
    freeBoundaryAreaInf D lam ≤
      (sobolevFreeBoundaryAreaEnergy D lam (u : TauCeti.W1p volume D 1) : EReal) := by
  rw [freeBoundaryAreaInf_def]
  exact iInf_le _ u

/-- Testing $u = 0 \in W^{1,1}_0(D)$ yields $\beta(\lambda) \le |D|$. -/
theorem freeBoundaryAreaInf_le_volume (D : Opens E) (lam : ℝ) :
    freeBoundaryAreaInf D lam ≤ (volume.real (D : Set E) : EReal) := by
  have h0 : ((0 : TauCeti.W1p0 volume D 1) : TauCeti.W1p volume D 1) = 0 := rfl
  calc freeBoundaryAreaInf D lam
      ≤ (sobolevFreeBoundaryAreaEnergy D lam ((0 : TauCeti.W1p0 volume D 1) :
          TauCeti.W1p volume D 1) : EReal) := freeBoundaryAreaInf_le_of_mem D lam 0
    _ = (volume.real (D : Set E) : EReal) := by
        rw [h0, sobolevFreeBoundaryAreaEnergy_zero]

/-- Monotonicity of $\beta(\lambda)$ in $\lambda$: if $\lambda_1 \le \lambda_2$, then
$\beta(\lambda_2) \le \beta(\lambda_1)$. -/
theorem freeBoundaryAreaInf_anti_lam (D : Opens E) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) :
    freeBoundaryAreaInf D lam₂ ≤ freeBoundaryAreaInf D lam₁ := by
  rw [freeBoundaryAreaInf_def, freeBoundaryAreaInf_def]
  refine iInf_mono fun u ↦ EReal.coe_le_coe_iff.mpr ?_
  simp only [sobolevFreeBoundaryAreaEnergy_def]
  have hv : 0 ≤ volume.real ((D : Set E) ∩ {x | 1 ≤
    TauCeti.W1p.value (u : TauCeti.W1p volume D 1) x}) :=
    ENNReal.toReal_nonneg
  nlinarith

/-- Monotonicity of $\beta_0(\lambda)$ in $\lambda$: if $\lambda_1 \le \lambda_2$, then
$\beta_0(\lambda_2) \le \beta_0(\lambda_1)$. -/
theorem freeBoundaryTVInf_anti_lam (D : Opens E) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) :
    freeBoundaryTVInf D lam₂ ≤ freeBoundaryTVInf D lam₁ := by
  rw [freeBoundaryTVInf_def, freeBoundaryTVInf_def]
  refine iInf_mono fun u ↦ iInf_mono fun _ ↦ EReal.coe_le_coe_iff.mpr ?_
  simp only [sobolevFreeBoundaryTVEnergy_def]
  have hv : 0 ≤ volume.real ((D : Set E) ∩ {x | TauCeti.W1p.value (u : TauCeti.W1p volume D 1) x =
    1}) :=
    ENNReal.toReal_nonneg
  nlinarith

/-- Sandwich upper inequality $\beta(\lambda) \le \beta_0(\lambda)$ for all $\lambda \in \mathbb{R}$
on finite-volume domains. -/
theorem freeBoundaryAreaInf_le_freeBoundaryTVInf {D : Opens E}
    (hD : volume (D : Set E) < ⊤) (lam : ℝ) :
    freeBoundaryAreaInf D lam ≤ freeBoundaryTVInf D lam := by
  rw [freeBoundaryAreaInf_def, freeBoundaryTVInf_def]
  refine le_iInf fun u ↦ le_iInf fun hu01 ↦ ?_
  refine (iInf_le _ u).trans (EReal.coe_le_coe_iff.mpr ?_)
  rw [sobolevFreeBoundaryAreaEnergy_def, sobolevFreeBoundaryTVEnergy_def]
  have harea : sobolevAreaFunctional D (u : TauCeti.W1p volume D 1) ≤
      sobolevTVFunctional D (u : TauCeti.W1p volume D 1) :=
    sobolevAreaFunctional_le_sobolevTVFunctional hD _
  have hvol_eq :
      volume ((D : Set E) ∩ {x | 1 ≤ TauCeti.W1p.value (u : TauCeti.W1p volume D 1) x}) =
        volume ((D : Set E) ∩ {x | TauCeti.W1p.value (u : TauCeti.W1p volume D 1) x = 1}) := by
    refine measure_congr ?_
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    have h0 : volume.restrict (D : Set E)
        {x | ¬ (TauCeti.W1p.value (u : TauCeti.W1p volume D 1) x ∈ Set.Icc (0 : ℝ) 1)} = 0 :=
      ae_iff.mp hu01
    rw [Measure.restrict_apply₀' D.isOpen.nullMeasurableSet] at h0
    have hinter : {x | ¬ (TauCeti.W1p.value (u : TauCeti.W1p volume D 1) x ∈ Set.Icc (0 : ℝ) 1)} ∩
        (D : Set E) =
        (D : Set E) ∩ {x | ¬ (TauCeti.W1p.value (u : TauCeti.W1p volume D 1) x ∈ Set.Icc (0 : ℝ) 1)}
          :=
      inter_comm _ _
    rw [hinter] at h0
    refine measure_mono_null (fun x hx ↦ ?_) h0
    simp only [mem_ofPred_eq] at hx
    simp only [mem_inter_iff, mem_ofPred_eq]
    by_cases hxD : x ∈ (D : Set E)
    · refine ⟨hxD, fun hxIcc ↦ hx ?_⟩
      exact ⟨fun hle ↦ ⟨hxD, le_antisymm hxIcc.2 hle.2⟩, fun heq ↦ ⟨hxD, heq.2.ge⟩⟩
    · exfalso
      apply hx
      exact ⟨fun h ↦ False.elim (hxD h.1), fun h ↦ False.elim (hxD h.1)⟩
  have hvol_real :
      volume.real ((D : Set E) ∩ {x | 1 ≤ TauCeti.W1p.value (u : TauCeti.W1p volume D 1) x}) =
        volume.real ((D : Set E) ∩ {x | TauCeti.W1p.value (u : TauCeti.W1p volume D 1) x = 1}) := by
    simp only [Measure.real_def, hvol_eq]
  rw [hvol_real]
  linarith

/-! ### Relaxed $BV$ Free-Boundary Functionals -/

/-- Relaxed $BV$ nonparametric area functional
$\int_D \sqrt{1 + \|\nabla u(x)\|^2}\,dx + |D(\mathbf{1}_D u)|(E) - \int_D \|\nabla u(x)\|\,dx$,
where $\nabla u$ is the approximate gradient density `TauCeti.acDerivativeDensity` on $D$ and
$|D(\mathbf{1}_D u)|(E)$ accounts for both interior singular variation and boundary trace jump. -/
def bvAreaFunctional (D : Opens E) (u : E → ℝ) : ℝ :=
  (∫ x : D, Convex.areaIntegrand
      (TauCeti.acDerivativeDensity volume D u (volume.comap Subtype.val) x)
      ∂(volume.comap Subtype.val)) +
    (TauCeti.totalVariationOn volume ⊤ ((D : Set E).indicator u)).toReal -
    ∫ x : D, ‖TauCeti.acDerivativeDensity volume D u (volume.comap Subtype.val) x‖
      ∂(volume.comap Subtype.val)

/-- Definitional unfolding of `PaperLib.CalculusOfVariations.bvAreaFunctional`. -/
theorem bvAreaFunctional_def (D : Opens E) (u : E → ℝ) :
    bvAreaFunctional D u =
      (∫ x : D, Convex.areaIntegrand
          (TauCeti.acDerivativeDensity volume D u (volume.comap Subtype.val) x)
          ∂(volume.comap Subtype.val)) +
        (TauCeti.totalVariationOn volume ⊤ ((D : Set E).indicator u)).toReal -
        ∫ x : D, ‖TauCeti.acDerivativeDensity volume D u (volume.comap Subtype.val) x‖
          ∂(volume.comap Subtype.val) := by
  rw [bvAreaFunctional]

/-- Relaxed $BV$ free-boundary minimal surface energy
$E_\lambda(u) = \text{bvAreaFunctional}(D, u) - \lambda |D \cap \{u \ge 1\}|$. -/
def relaxedFreeBoundaryAreaEnergy (D : Opens E) (lam : ℝ) (u : E → ℝ) : ℝ :=
  bvAreaFunctional D u - lam * volume.real ((D : Set E) ∩ {x | 1 ≤ u x})

/-- Definitional unfolding of `PaperLib.CalculusOfVariations.relaxedFreeBoundaryAreaEnergy`. -/
theorem relaxedFreeBoundaryAreaEnergy_def (D : Opens E) (lam : ℝ) (u : E → ℝ) :
    relaxedFreeBoundaryAreaEnergy D lam u =
      bvAreaFunctional D u - lam * volume.real ((D : Set E) ∩ {x | 1 ≤ u x}) := by
  rw [relaxedFreeBoundaryAreaEnergy]

/-- Relaxed $BV$ free-boundary total-variation energy
$E_\lambda^0(u) = |D| + |D(\mathbf{1}_D u)|(E) + \lambda \int_D g(u(x))\,dx$, where $g$ is the
step-ramp free-boundary potential `Convex.freeBoundaryPotential`. -/
def relaxedFreeBoundaryTVEnergy (D : Opens E) (lam : ℝ) (u : E → ℝ) : ℝ :=
  volume.real (D : Set E) +
    (TauCeti.totalVariationOn volume ⊤ ((D : Set E).indicator u)).toReal +
    lam * ∫ x in (D : Set E), Convex.freeBoundaryPotential (u x)

/-- Definitional unfolding of `PaperLib.CalculusOfVariations.relaxedFreeBoundaryTVEnergy`. -/
theorem relaxedFreeBoundaryTVEnergy_def (D : Opens E) (lam : ℝ) (u : E → ℝ) :
    relaxedFreeBoundaryTVEnergy D lam u =
      volume.real (D : Set E) +
        (TauCeti.totalVariationOn volume ⊤ ((D : Set E).indicator u)).toReal +
        lam * ∫ x in (D : Set E), Convex.freeBoundaryPotential (u x) := by
  rw [relaxedFreeBoundaryTVEnergy]

/-- For any finite-perimeter subset $\Omega \subseteq D$ on a finite-volume open set $D$, the
approximate gradient density of $\mathbf{1}_\Omega$ on $D$ vanishes almost everywhere. -/
theorem ae_acDerivativeDensity_indicator_eq_zero {D : Opens E}
    (hD : volume (D : Set E) < ⊤) {Ω : Set E} (hΩm : NullMeasurableSet Ω volume)
    (hΩp : TauCeti.perimeter volume ⊤ Ω < ⊤) :
    TauCeti.acDerivativeDensity volume D (Ω.indicator (1 : E → ℝ)) (volume.comap Subtype.val) =ᵐ[
      volume.comap Subtype.val] 0 := by
  have : Fact (volume (D : Set E) < ⊤) := ⟨hD⟩
  have hint : IntegrableOn (Ω.indicator (1 : E → ℝ)) (D : Set E) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := hD.ne)).indicator₀
      (hΩm.mono_ac Measure.restrict_le_self.absolutelyContinuous)
  have hloc : LocallyIntegrableOn (Ω.indicator (1 : E → ℝ)) (D : Set E) volume :=
    hint.locallyIntegrableOn
  have hfin : ∀ K, IsCompact K → K ⊆ (D : Set E) →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧
        TauCeti.totalVariationOn volume U (Ω.indicator (1 : E → ℝ)) ≠ ∞ := by
    intro _ _ _
    refine ⟨⊤, subset_univ _, ?_⟩
    rw [← TauCeti.perimeter_def]
    exact hΩp.ne
  have h1 := TauCeti.ae_acDerivativeDensity_eq_zero_of_eq hloc hfin 1
  have h0 := TauCeti.ae_acDerivativeDensity_eq_zero_of_eq hloc hfin 0
  filter_upwards [h1, h0] with x hx1 hx0
  by_cases hxΩ : (x : E) ∈ Ω
  · exact hx1 (indicator_of_mem hxΩ _)
  · exact hx0 (indicator_of_notMem hxΩ _)

/-- On characteristic functions $u = \mathbf{1}_\Omega$ with $\Omega \subseteq D$ of finite
perimeter, `bvAreaFunctional D (Ω.indicator 1) =
  volume.real (D : Set E) + (TauCeti.perimeter volume ⊤ Ω).toReal`. -/
theorem bvAreaFunctional_indicator {D : Opens E} (hD : volume (D : Set E) < ⊤) {Ω : Set E}
    (hΩ : Ω ⊆ (D : Set E)) (hΩm : NullMeasurableSet Ω volume)
    (hΩp : TauCeti.perimeter volume ⊤ Ω < ⊤) :
    bvAreaFunctional D (Ω.indicator (1 : E → ℝ)) =
      volume.real (D : Set E) + (TauCeti.perimeter volume ⊤ Ω).toReal := by
  have hae0 := ae_acDerivativeDensity_indicator_eq_zero hD hΩm hΩp
  have harea :
      (∫ x : D, Convex.areaIntegrand
        (TauCeti.acDerivativeDensity volume D (Ω.indicator (1 : E → ℝ))
          (volume.comap Subtype.val) x) ∂(volume.comap Subtype.val)) =
        volume.real (D : Set E) := by
    have hcongr :
        (fun x : D ↦ Convex.areaIntegrand
          (TauCeti.acDerivativeDensity volume D (Ω.indicator (1 : E → ℝ))
            (volume.comap Subtype.val) x)) =ᵐ[volume.comap Subtype.val] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hae0] with x hx
      simp [hx, Convex.areaIntegrand_zero]
    have hvol : (volume.comap (Subtype.val : D → E)) Set.univ = volume (D : Set E) := by
      rw [Measure.comap_apply (Subtype.val : D → E) Subtype.coe_injective
        (fun _ hs ↦ D.isOpen.measurableSet.subtype_image hs) _ MeasurableSet.univ,
        Set.image_univ, Subtype.range_coe_subtype]
      rfl
    rw [integral_congr_ae hcongr, integral_const, smul_eq_mul, mul_one]
    simp only [Measure.real_def, hvol]
  have hnorm :
      (∫ x : D, ‖TauCeti.acDerivativeDensity volume D (Ω.indicator (1 : E → ℝ))
        (volume.comap Subtype.val) x‖ ∂(volume.comap Subtype.val)) = 0 := by
    have hcongr :
        (fun x : D ↦ ‖TauCeti.acDerivativeDensity volume D (Ω.indicator (1 : E → ℝ))
          (volume.comap Subtype.val) x‖) =ᵐ[volume.comap Subtype.val] 0 := by
      filter_upwards [hae0] with x hx
      simp [hx]
    simp [integral_congr_ae hcongr]
  have hind : (D : Set E).indicator (Ω.indicator (1 : E → ℝ)) = Ω.indicator (1 : E → ℝ) := by
    ext x
    by_cases hx : x ∈ Ω
    · simp [hx, hΩ hx]
    · simp [hx]
  rw [bvAreaFunctional_def, harea, hnorm, hind, ← TauCeti.perimeter_def, sub_zero]

/-- **Coincidence of $E_\lambda$ and $E_\lambda^0$ on characteristic functions**: for every
null-measurable subset $\Omega \subseteq D$ of finite perimeter on a finite-volume domain $D$,
$E_\lambda(\mathbf{1}_\Omega) = E_\lambda^0(\mathbf{1}_\Omega) =
  |D| + P(\Omega) - \lambda |\Omega|$. -/
theorem relaxedFreeBoundaryAreaEnergy_indicator_eq {D : Opens E}
    (hD : volume (D : Set E) < ⊤) {Ω : Set E} (hΩ : Ω ⊆ (D : Set E))
    (hΩm : NullMeasurableSet Ω volume) (hΩp : TauCeti.perimeter volume ⊤ Ω < ⊤) (lam : ℝ) :
    relaxedFreeBoundaryAreaEnergy D lam (Ω.indicator (1 : E → ℝ)) =
      volume.real (D : Set E) + (TauCeti.perimeter volume ⊤ Ω).toReal - lam * volume.real Ω := by
  have hset : (D : Set E) ∩ {x | 1 ≤ Ω.indicator (1 : E → ℝ) x} = Ω := by
    ext x
    by_cases hx : x ∈ Ω
    · simp [hx, hΩ hx]
    · simp [hx]
  rw [relaxedFreeBoundaryAreaEnergy_def, bvAreaFunctional_indicator hD hΩ hΩm hΩp, hset]

/-- Companion identity for the relaxed total-variation energy $E_\lambda^0(\mathbf{1}_\Omega)$ on
finite-perimeter characteristic functions $\Omega \subseteq D$. -/
theorem relaxedFreeBoundaryTVEnergy_indicator_eq {D : Opens E}
    (hD : volume (D : Set E) < ⊤) {Ω : Set E} (hΩ : Ω ⊆ (D : Set E))
    (hΩm : NullMeasurableSet Ω volume) (hΩp : TauCeti.perimeter volume ⊤ Ω < ⊤) (lam : ℝ) :
    relaxedFreeBoundaryTVEnergy D lam (Ω.indicator (1 : E → ℝ)) =
      volume.real (D : Set E) + (TauCeti.perimeter volume ⊤ Ω).toReal - lam * volume.real Ω := by
  have : Fact (volume (D : Set E) < ⊤) := ⟨hD⟩
  have hind : (D : Set E).indicator (Ω.indicator (1 : E → ℝ)) = Ω.indicator (1 : E → ℝ) := by
    ext x
    by_cases hx : x ∈ Ω
    · simp [hx, hΩ hx]
    · simp [hx]
  have hperim_eq :
      TauCeti.totalVariationOn volume ⊤ ((D : Set E).indicator (Ω.indicator (1 : E → ℝ))) =
        ENNReal.ofReal (TauCeti.perimeter volume ⊤ Ω).toReal := by
    rw [hind, ← TauCeti.perimeter_def, ENNReal.ofReal_toReal hΩp.ne]
  have hpot :
      (fun x ↦ Convex.freeBoundaryPotential (Ω.indicator (1 : E → ℝ) x)) =
        Ω.indicator (fun _ ↦ (-1 : ℝ)) := by
    ext x
    by_cases hx : x ∈ Ω
    · simp [hx, Convex.freeBoundaryPotential_one]
    · simp [hx, Convex.freeBoundaryPotential_zero]
  have hind_neg : (D : Set E).indicator (Ω.indicator (fun _ ↦ (-1 : ℝ))) =
      Ω.indicator (fun _ ↦ (-1 : ℝ)) := by
    ext x
    by_cases hx : x ∈ Ω
    · simp [hx, hΩ hx]
    · simp [hx]
  have hint_pot :
      ∫ x in (D : Set E), Convex.freeBoundaryPotential (Ω.indicator (1 : E → ℝ) x) =
        -volume.real Ω := by
    rw [hpot, ← integral_indicator₀ D.isOpen.nullMeasurableSet, hind_neg,
      integral_indicator₀ hΩm, setIntegral_const, smul_eq_mul, mul_neg_one]
  rw [relaxedFreeBoundaryTVEnergy_def, hperim_eq,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg, hint_pot]
  ring

/-! ### Concrete Planar Unit Disk Witness -/

/-- Concrete evaluation witness on the planar unit disk
$B = \text{Metric.ball } (0 : \text{EuclideanSpace } \mathbb{R}\ (\text{Fin } 2))\ 1$:
at $u = 0$ and $\lambda = 1$, `sobolevFreeBoundaryAreaEnergy ⟨B, isOpen_ball⟩ 1 0 =
  volume.real B > 0`. -/
theorem sobolevFreeBoundaryAreaEnergy_unitBall_fin2_zero_pos :
    let B : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩
    0 < sobolevFreeBoundaryAreaEnergy B 1 0 := by
  intro B
  rw [sobolevFreeBoundaryAreaEnergy_zero]
  exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne'
    (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))).ne

end

end

end PaperLib.CalculusOfVariations
