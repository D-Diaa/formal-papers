/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FractionalSobolev.CrossStackInterop.GagliardoFourierEquiv
public import PaperLib.Analysis.FractionalSobolev.MixedOperator
public import PaperLib.Analysis.PolyhedralSteklovRegularity.HalfSpaceTrace
public import PaperLib.Analysis.Sobolev.H1Domain.Basic
public import PaperLib.Analysis.Sobolev.H1Domain.EllipticWeakSolution
public import TauCeti.Analysis.Sobolev.Trace.Continuous
public import TauCeti.Analysis.Sobolev.Trace.Extension

import PaperLib.Analysis.FractionalSobolev.RealSpace
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.Analysis.Sobolev.Trace.HalfSpace
import TauCeti.Analysis.Sobolev.Trace.Hyperplane
import TauCeti.Analysis.Sobolev.Trace.Reflection.Basic
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Restriction

/-!
# Domain `H¹` Fractional Embeddings, `s → 1⁻` Limit, `H^{1/2}` Trace, and Elliptic Regularity

This module bridges the domain first-order Sobolev spaces `SobolevH1.DomainH1` and
`SobolevH1.DomainH1Zero` (as well as `SobolevH1.DivergenceEllipticOperator` weak solutions) with
`PaperLib.RealFracSobolev E s`, the Gagliardo--Slobodeckij seminorm
`FractionalSobolev.gagliardoSeminormSq`, and `TauCeti.W1p.halfSpaceTrace` /
`TauCeti.W1p.hyperplaneTrace`.

## Main definitions

* `SobolevH1.domainH1TopEquivRealFracSobolevOne`: canonical linear isometry equivalence
  `DomainH1 ⊤ ≃ₗᵢ[ℝ] PaperLib.RealFracSobolev E 1`.
* `SobolevH1.domainH1TopToFrac`: continuous linear scale embedding
  `DomainH1 ⊤ →L[ℝ] PaperLib.RealFracSobolev E s` for `0 ≤ s ≤ 1`.
* `SobolevH1.domainH1ZeroToFrac`: continuous linear zero-extension embedding
  `DomainH1Zero Ω →L[ℝ] PaperLib.RealFracSobolev E s` for `0 ≤ s ≤ 1` on any open set `Ω ⊆ E`.
* `SobolevH1.halfSpaceTraceFrac` and `SobolevH1.halfSpaceTraceFracL`: continuous linear
  `H¹(normalHalfSpace a) →L[ℝ] PaperLib.RealFracSobolev E (1 / 2)` boundary trace operator for any
  hyperplane offset `a : ℝ`.
* `SobolevH1.hyperplaneTraceFracL`: continuous linear
  `DomainH1 (⊤ : Opens (WithLp 2 (ℝ × E))) →L[ℝ] PaperLib.RealFracSobolev E (1 / 2)` trace
  operator.

## Main theorems

* `SobolevH1.h1Domain_embeds_fractionalSobolev`: injective continuous linear embedding
  `H¹₀(Ω) ↪ H^s(E)` (`0 < s < 1`) with `L²` norm preservation, zero extension outside `Ω`, and
  explicit Gagliardo seminorm bound in terms of `domainH1NormSq Ω`.
* `SobolevH1.tendsto_fracSeminormSq_domainH1TopToFrac`,
  `SobolevH1.tendsto_gagliardoSeminormSq_div_const_nhdsLT_one`, and
  `SobolevH1.tendsto_gagliardoSeminormSq_div_const_domainH1Zero_nhdsLT_one`: `s → 1⁻`
  convergence of normalized fractional and Gagliardo seminorms to `dirichletEnergyOn`.
* `SobolevH1.gagliardoLIntegral_one_half_eq_flatSlobodeckijEnergy`: exact identification of
  `gagliardoLIntegral (1 / 2)` with `TauCeti.flatSlobodeckijEnergy`.
* `SobolevH1.trace_hHalf_bounded_from_h1`: `H^{1/2}` Gagliardo and Hilbert norm bounds for
  `halfSpaceTraceFracL a u` in terms of `dirichletEnergyOn` and `‖u‖`.
* `SobolevH1.halfSpaceTraceFracL_apply_ae_of_continuousOn` and
  `SobolevH1.hyperplaneTraceFracL_apply_ae_of_continuous`: pointwise a.e. compatibility with
  `TauCeti.Analysis.Sobolev.Trace.Continuous`.
* `SobolevH1.ellipticWeakSolution_fractional_regularity_bridge`,
  `SobolevH1.ellipticWeakSolution_divergence_gagliardo_le`, and
  `SobolevH1.ellipticVariationalH1_halfSpaceTrace_hHalf_bound`: fractional `H^s` interior and
  `H^{1/2}` boundary trace a priori stability for coercive elliptic weak solutions.
* `SobolevH1.exists_h1_fractional_trace_bridge_witness`: non-vacuity witness with nontrivial
  `H^{1/2}` half-space trace and nontrivial elliptic `H^s` weak solution.
-/

public section

noncomputable section

namespace SobolevH1

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal FourierTransform InnerProductSpace NNReal Real Topology

/-! ### Global `H¹(E)` and `H¹₀(Ω)` Embeddings into `RealFracSobolev E s` -/

section DomainEmbeddings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem norm_toRealFracSobolev_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (u : DomainH1 (⊤ : Opens E)) :
    ‖TauCeti.W1p.toRealFracSobolev hs0 hs1 u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  have hsq : ‖TauCeti.W1p.toRealFracSobolev hs0 hs1 u‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 := by
    rw [PaperLib.RealFracSobolev.norm_sq_eq, TauCeti.W1p.norm_toLp_toRealFracSobolev]
    have hf := TauCeti.W1p.fracSeminormSq_toRealFracSobolev_le (hs0 := hs0) (hs1 := hs1) (u := u)
    have hv : ‖TauCeti.W1p.value u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (TauCeti.W1p.norm_value_le u) 2
    linarith
  calc ‖TauCeti.W1p.toRealFracSobolev hs0 hs1 u‖
      = Real.sqrt (‖TauCeti.W1p.toRealFracSobolev hs0 hs1 u‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (2 * ‖u‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 2 * ‖u‖ := by
        rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (norm_nonneg _)]

/-- Canonical linear isometry equivalence `DomainH1 ⊤ ≃ₗᵢ[ℝ] PaperLib.RealFracSobolev E 1`. -/
def domainH1TopEquivRealFracSobolevOne :
    DomainH1 (⊤ : Opens E) ≃ₗᵢ[ℝ] PaperLib.RealFracSobolev E 1 :=
  TauCeti.W1p.toRealFracSobolevOne

/-- Definitional formula for `domainH1TopEquivRealFracSobolevOne`. -/
theorem domainH1TopEquivRealFracSobolevOne_def :
    (domainH1TopEquivRealFracSobolevOne :
        DomainH1 (⊤ : Opens E) ≃ₗᵢ[ℝ] PaperLib.RealFracSobolev E 1) =
      TauCeti.W1p.toRealFracSobolevOne := by
  rfl

/-- `domainH1TopEquivRealFracSobolevOne` preserves underlying functions almost everywhere. -/
theorem domainH1TopEquivRealFracSobolevOne_toLp_ae (u : DomainH1 (⊤ : Opens E)) :
    ((domainH1TopEquivRealFracSobolevOne u).toLp : E → ℝ) =ᵐ[volume]
      TauCeti.W1p.value u := by
  simpa [domainH1TopEquivRealFracSobolevOne_def] using
    (TauCeti.W1p.toLp_toRealFracSobolevOne_ae (E := E) (u := u))

/-- Exact identification of `fracSeminormSq` under `domainH1TopEquivRealFracSobolevOne` with
`dirichletEnergyOn ⊤`. -/
theorem fracSeminormSq_domainH1TopEquivRealFracSobolevOne (u : DomainH1 (⊤ : Opens E)) :
    (domainH1TopEquivRealFracSobolevOne u).fracSeminormSq =
      dirichletEnergyOn (⊤ : Opens E) (TauCeti.W1p.value u) := by
  rw [domainH1TopEquivRealFracSobolevOne_def, TauCeti.W1p.fracSeminormSq_toRealFracSobolevOne,
    dirichletEnergyOn_value]

/-- Continuous linear embedding `DomainH1 ⊤ →L[ℝ] PaperLib.RealFracSobolev E s` for `0 ≤ s ≤ 1`. -/
def domainH1TopToFrac {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    DomainH1 (⊤ : Opens E) →L[ℝ] PaperLib.RealFracSobolev E s :=
  TauCeti.W1p.toRealFracSobolev hs0 hs1

/-- Definitional formula for `domainH1TopToFrac`. -/
theorem domainH1TopToFrac_def {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (domainH1TopToFrac (E := E) hs0 hs1) = TauCeti.W1p.toRealFracSobolev hs0 hs1 := by
  rfl

/-- `domainH1TopToFrac` preserves underlying functions almost everywhere on `E`. -/
theorem domainH1TopToFrac_toLp_ae {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (u : DomainH1 (⊤ : Opens E)) :
    ((domainH1TopToFrac hs0 hs1 u).toLp : E → ℝ) =ᵐ[volume] TauCeti.W1p.value u := by
  simpa [domainH1TopToFrac_def] using
    (TauCeti.W1p.toLp_toRealFracSobolev_ae (E := E) (hs0 := hs0) (hs1 := hs1) (u := u))

/-- Norm preservation of the underlying `L²` representative under `domainH1TopToFrac`. -/
theorem norm_toLp_domainH1TopToFrac {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (u : DomainH1 (⊤ : Opens E)) :
    ‖(domainH1TopToFrac hs0 hs1 u).toLp‖ = ‖TauCeti.W1p.value u‖ := by
  simpa [domainH1TopToFrac_def] using
    (TauCeti.W1p.norm_toLp_toRealFracSobolev (E := E) (hs0 := hs0) (hs1 := hs1) (u := u))

/-- Injectivity of `domainH1TopToFrac`. -/
theorem domainH1TopToFrac_injective {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Function.Injective (domainH1TopToFrac (E := E) hs0 hs1) := by
  intro u v huv
  apply TauCeti.W1p.ext_value
  have hlp : (domainH1TopToFrac hs0 hs1 u).toLp = (domainH1TopToFrac hs0 hs1 v).toLp :=
    congrArg PaperLib.RealFracSobolev.toLp huv
  rw [domainH1TopToFrac_def, TauCeti.W1p.toLp_toRealFracSobolev,
    TauCeti.W1p.toLp_toRealFracSobolev] at hlp
  exact (TauCeti.castLpₗᵢ (𝕜 := ℝ) (TauCeti.W1p.volume_restrict_top (E := E))).injective hlp

/-- Contraction bound `‖domainH1TopToFrac hs0 hs1 u‖ ≤ √2 * ‖u‖` for `0 ≤ s ≤ 1`. -/
theorem norm_domainH1TopToFrac_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (u : DomainH1 (⊤ : Opens E)) :
    ‖domainH1TopToFrac hs0 hs1 u‖ ≤ Real.sqrt 2 * ‖u‖ :=
  norm_toRealFracSobolev_le hs0 hs1 u

/-- Fractional seminorm bound for `domainH1TopToFrac`: `fracSeminormSq ≤ ‖u‖²`. -/
theorem fracSeminormSq_domainH1TopToFrac_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (u : DomainH1 (⊤ : Opens E)) :
    (domainH1TopToFrac hs0 hs1 u).fracSeminormSq ≤ ‖u‖ ^ 2 := by
  rw [domainH1TopToFrac_def]
  exact TauCeti.W1p.fracSeminormSq_toRealFracSobolev_le (E := E) (hs0 := hs0) (hs1 := hs1) (u := u)

/-- Gagliardo seminorm bound for `domainH1TopToFrac` when `0 < s < 1`. -/
theorem gagliardoSeminormSq_domainH1TopToFrac_le [Nontrivial E] {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) (u : DomainH1 (⊤ : Opens E)) :
    FractionalSobolev.gagliardoSeminormSq s (domainH1TopToFrac hs0.le hs1.le u) ≤
      FractionalSobolev.gagliardoConstReal E s * ‖u‖ ^ 2 := by
  rw [FractionalSobolev.gagliardoSeminormSq_eq_mul_fracSeminormSq hs0 hs1]
  exact mul_le_mul_of_nonneg_left (fracSeminormSq_domainH1TopToFrac_le hs0.le hs1.le u)
    (FractionalSobolev.gagliardoConstReal_nonneg (E := E) s)

/-- Continuous linear zero-extension embedding `DomainH1Zero Ω →L[ℝ] PaperLib.RealFracSobolev E s`
for `0 ≤ s ≤ 1` on an arbitrary open set `Ω ⊆ E`. -/
def domainH1ZeroToFrac {Ω : Opens E} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    DomainH1Zero Ω →L[ℝ] PaperLib.RealFracSobolev E s :=
  (domainH1TopToFrac hs0 hs1).comp
    ((domainH1ZeroInclL (⊤ : Opens E)).comp (TauCeti.W1p0.extendByZeroL le_top))

/-- Definitional formula for `domainH1ZeroToFrac`. -/
theorem domainH1ZeroToFrac_def {Ω : Opens E} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (u : DomainH1Zero Ω) :
    domainH1ZeroToFrac hs0 hs1 u =
      domainH1TopToFrac hs0 hs1
        ((TauCeti.W1p0.extendByZeroL le_top u : DomainH1Zero (⊤ : Opens E)) :
          DomainH1 (⊤ : Opens E)) := by
  rw [domainH1ZeroToFrac, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    domainH1ZeroInclL_apply]

/-- On `Ω`, the fractional lift `domainH1ZeroToFrac hs0 hs1 u` agrees almost everywhere with `u`.
-/
theorem domainH1ZeroToFrac_toLp_ae_on {Ω : Opens E} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (u : DomainH1Zero Ω) :
    ((domainH1ZeroToFrac hs0 hs1 u).toLp : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      TauCeti.W1p.value (u : DomainH1 Ω) := by
  rw [domainH1ZeroToFrac_def]
  have htop :
      ((domainH1TopToFrac hs0 hs1
          ((TauCeti.W1p0.extendByZeroL le_top u : DomainH1Zero (⊤ : Opens E)) :
            DomainH1 (⊤ : Opens E))).toLp : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
        TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL le_top u : DomainH1 (⊤ : Opens E)) :=
    (domainH1TopToFrac_toLp_ae hs0 hs1
      (TauCeti.W1p0.extendByZeroL le_top u : DomainH1 (⊤ : Opens E))).filter_mono
      (ae_mono Measure.restrict_le_self)
  have hrest := TauCeti.W1p.value_restrictL_ae (le_top : Ω ≤ ⊤)
    (TauCeti.W1p0.extendByZeroL le_top u : DomainH1 (⊤ : Opens E))
  rw [TauCeti.W1p0.restrictL_extendByZeroL] at hrest
  exact htop.trans hrest.symm

/-- Outside `Ω`, the fractional lift `domainH1ZeroToFrac hs0 hs1 u` vanishes almost everywhere. -/
theorem domainH1ZeroToFrac_toLp_ae_compl {Ω : Opens E} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (u : DomainH1Zero Ω) :
    ∀ᵐ x ∂volume, x ∉ (Ω : Set E) → (domainH1ZeroToFrac hs0 hs1 u).toLp x = 0 := by
  rw [domainH1ZeroToFrac_def]
  filter_upwards [domainH1TopToFrac_toLp_ae hs0 hs1
      (TauCeti.W1p0.extendByZeroL le_top u : DomainH1 (⊤ : Opens E)),
    TauCeti.W1p0.value_extendByZeroL_ae_eq_zero_compl u] with x hx1 hx2 hnot
  rw [hx1]
  exact hx2 hnot

/-- `domainH1ZeroToFrac` preserves the `L²` norm of `u`. -/
@[simp]
theorem norm_toLp_domainH1ZeroToFrac {Ω : Opens E} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (u : DomainH1Zero Ω) :
    ‖(domainH1ZeroToFrac hs0 hs1 u).toLp‖ = ‖TauCeti.W1p.value (u : DomainH1 Ω)‖ := by
  rw [domainH1ZeroToFrac_def, norm_toLp_domainH1TopToFrac, TauCeti.W1p0.norm_value_extendByZeroL]

/-- Injectivity of `domainH1ZeroToFrac`. -/
theorem domainH1ZeroToFrac_injective {Ω : Opens E} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Function.Injective (domainH1ZeroToFrac (Ω := Ω) hs0 hs1) := by
  intro u v huv
  rw [domainH1ZeroToFrac_def, domainH1ZeroToFrac_def] at huv
  have htop := domainH1TopToFrac_injective hs0 hs1 huv
  have hsub := congrArg (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)) htop
  rw [TauCeti.W1p0.restrictL_extendByZeroL, TauCeti.W1p0.restrictL_extendByZeroL] at hsub
  exact Subtype.ext hsub

/-- Scale compatibility between `domainH1ZeroToFrac` and
`FractionalSobolev.fractionalSobolevScaleInclusion`. -/
theorem domainH1ZeroToFrac_scale_compat {Ω : Opens E} {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁)
    (h₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1) (u : DomainH1Zero Ω) :
    FractionalSobolev.fractionalSobolevScaleInclusion hs₁ h₁₂
        (domainH1ZeroToFrac (hs₁.trans h₁₂) hs₂ u) =
      domainH1ZeroToFrac hs₁ (h₁₂.trans hs₂) u := by
  apply PaperLib.RealFracSobolev.ext
  rw [FractionalSobolev.fractionalSobolevScaleInclusion_toLp]
  simp only [domainH1ZeroToFrac_def, domainH1TopToFrac_def, TauCeti.W1p.toLp_toRealFracSobolev]

/-- **Continuous embedding `H¹₀(Ω) ↪ H^s(E)` (`0 < s < 1`)**: for any open domain `Ω ⊆ E`, the
zero-extension map `domainH1ZeroToFrac` is an injective continuous linear embedding into
`PaperLib.RealFracSobolev E s`, preserves `L²` norms, and controls both `‖·‖_{H^s}` and the
Gagliardo seminorm `[u]_{H^s}^2` by `domainH1NormSq Ω u = ‖u‖_{H¹(Ω)}^2`. -/
theorem h1Domain_embeds_fractionalSobolev [Nontrivial E] {Ω : Opens E} {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    Function.Injective (domainH1ZeroToFrac (Ω := Ω) hs0.le hs1.le) ∧
      ∀ u : DomainH1Zero Ω,
        ‖domainH1ZeroToFrac hs0.le hs1.le u‖ ≤ Real.sqrt 2 * ‖u‖ ∧
        ‖(domainH1ZeroToFrac hs0.le hs1.le u).toLp‖ = ‖TauCeti.W1p.value (u : DomainH1 Ω)‖ ∧
        (domainH1ZeroToFrac hs0.le hs1.le u).fracSeminormSq ≤
          domainH1NormSq Ω (TauCeti.W1p.value (u : DomainH1 Ω)) ∧
        FractionalSobolev.gagliardoSeminormSq s (domainH1ZeroToFrac hs0.le hs1.le u) ≤
          FractionalSobolev.gagliardoConstReal E s *
            domainH1NormSq Ω (TauCeti.W1p.value (u : DomainH1 Ω)) := by
  refine ⟨domainH1ZeroToFrac_injective hs0.le hs1.le, fun u ↦ ?_⟩
  have hnorm_ext : ‖(TauCeti.W1p0.extendByZeroL le_top u : DomainH1Zero (⊤ : Opens E))‖ = ‖u‖ :=
    TauCeti.W1p0.norm_extendByZeroL le_top u
  have hnorm_le : ‖domainH1ZeroToFrac hs0.le hs1.le u‖ ≤ Real.sqrt 2 * ‖u‖ := by
    rw [domainH1ZeroToFrac_def]
    exact (norm_domainH1TopToFrac_le hs0.le hs1.le _).trans_eq (by
      change Real.sqrt 2 * ‖(TauCeti.W1p0.extendByZeroL le_top u : DomainH1Zero (⊤ : Opens E))‖ = _
      rw [hnorm_ext])
  have hdom_sq : domainH1NormSq Ω (TauCeti.W1p.value (u : DomainH1 Ω)) = ‖u‖ ^ 2 :=
    domainH1NormSq_value (u : DomainH1 Ω)
  have hfrac_le : (domainH1ZeroToFrac hs0.le hs1.le u).fracSeminormSq ≤
      domainH1NormSq Ω (TauCeti.W1p.value (u : DomainH1 Ω)) := by
    rw [domainH1ZeroToFrac_def, hdom_sq, ← hnorm_ext]
    exact fracSeminormSq_domainH1TopToFrac_le hs0.le hs1.le _
  have hgag_le : FractionalSobolev.gagliardoSeminormSq s (domainH1ZeroToFrac hs0.le hs1.le u) ≤
      FractionalSobolev.gagliardoConstReal E s *
        domainH1NormSq Ω (TauCeti.W1p.value (u : DomainH1 Ω)) := by
    rw [FractionalSobolev.gagliardoSeminormSq_eq_mul_fracSeminormSq hs0 hs1]
    exact mul_le_mul_of_nonneg_left hfrac_le
      (FractionalSobolev.gagliardoConstReal_nonneg (E := E) s)
  exact ⟨hnorm_le, norm_toLp_domainH1ZeroToFrac hs0.le hs1.le u, hfrac_le, hgag_le⟩

end DomainEmbeddings

/-! ### `s → 1⁻` Limit Connecting Gagliardo and Fractional Seminorms to `dirichletEnergyOn` -/

section LimitToOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem integrable_one_add_sq_fourier (u : DomainH1 (⊤ : Opens E)) :
    Integrable
      (fun ξ : E ↦
        (1 + (2 * π * ‖ξ‖) ^ (2 : ℝ)) *
          ‖(domainH1TopEquivRealFracSobolevOne u).fourierLp ξ‖ ^ 2) volume := by
  set u₁ : PaperLib.RealFracSobolev E 1 := domainH1TopEquivRealFracSobolevOne u
  have h1 : Integrable (fun ξ : E ↦ ‖u₁.fourierLp ξ‖ ^ 2) volume :=
    (Lp.memLp u₁.fourierLp).norm.integrable_sq
  have h2 : Integrable (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 : ℝ) * ‖u₁.fourierLp ξ‖ ^ 2) volume := by
    refine ((Lp.memLp u₁.weightedFourier).norm.integrable_sq).congr ?_
    filter_upwards [PaperLib.RealFracSobolev.weightedFourier_ae zero_le_one u₁] with ξ hξ
    rw [hξ, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    congr 2; ring
  refine (h1.add h2).congr (.of_forall fun ξ ↦ ?_)
  simp only [Pi.add_apply]
  ring

private theorem rpow_two_mul_le_one_add_two {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t) :
    t ^ (2 * s) ≤ 1 + t ^ (2 : ℝ) := by
  by_cases h1 : t ≤ 1
  · calc t ^ (2 * s) ≤ 1 ^ (2 * s) := Real.rpow_le_rpow ht h1 (by linarith)
      _ = 1 := Real.one_rpow _
      _ ≤ 1 + t ^ (2 : ℝ) := by linarith [Real.rpow_nonneg ht 2]
  · push Not at h1
    calc t ^ (2 * s) ≤ t ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
      _ ≤ 1 + t ^ (2 : ℝ) := by linarith

private theorem fracSeminormSq_domainH1TopToFrac_eq_integral {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (u : DomainH1 (⊤ : Opens E)) :
    (domainH1TopToFrac hs0 hs1 u).fracSeminormSq =
      ∫ ξ : E, (2 * π * ‖ξ‖) ^ (2 * s) *
        ‖(domainH1TopEquivRealFracSobolevOne u).fourierLp ξ‖ ^ 2 := by
  rw [PaperLib.RealFracSobolev.fracSeminormSq_eq_integral hs0]
  have hf : (domainH1TopToFrac hs0 hs1 u).fourierLp =
      (domainH1TopEquivRealFracSobolevOne u).fourierLp := by
    rw [domainH1TopToFrac_def, domainH1TopEquivRealFracSobolevOne_def,
      TauCeti.W1p.fourierLp_toRealFracSobolev]
  rw [hf]

private theorem tendsto_fourier_seminorm_nhdsLT_one (u : DomainH1 (⊤ : Opens E)) :
    Tendsto
      (fun s : ℝ ↦
        ∫ ξ : E, (2 * π * ‖ξ‖) ^ (2 * s) *
          ‖(domainH1TopEquivRealFracSobolevOne u).fourierLp ξ‖ ^ 2)
      (𝓝[<] 1) (𝓝 (dirichletEnergyOn (⊤ : Opens E) (TauCeti.W1p.value u))) := by
  set u₁ : PaperLib.RealFracSobolev E 1 := domainH1TopEquivRealFracSobolevOne u
  have hlim_eq : dirichletEnergyOn (⊤ : Opens E) (TauCeti.W1p.value u) =
      ∫ ξ : E, (2 * π * ‖ξ‖) ^ (2 * (1 : ℝ)) * ‖u₁.fourierLp ξ‖ ^ 2 := by
    rw [← fracSeminormSq_domainH1TopEquivRealFracSobolevOne u,
      PaperLib.RealFracSobolev.fracSeminormSq_eq_integral zero_le_one u₁]
  rw [hlim_eq]
  set bound : E → ℝ := fun ξ ↦ (1 + (2 * π * ‖ξ‖) ^ (2 : ℝ)) * ‖u₁.fourierLp ξ‖ ^ 2
  have hbound_int : Integrable bound volume := integrable_one_add_sq_fourier u
  have hmeas : ∀ᶠ s in 𝓝[<] (1 : ℝ),
      AEStronglyMeasurable
        (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * s) * ‖u₁.fourierLp ξ‖ ^ 2) volume := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    have hm1 : Measurable fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * s) :=
      ((continuous_const.mul continuous_norm).measurable).pow_const (2 * s)
    have hm2 : AEStronglyMeasurable (fun ξ : E ↦ ‖u₁.fourierLp ξ‖ ^ 2) volume :=
      ((Lp.aestronglyMeasurable u₁.fourierLp).norm.pow 2)
    exact hm1.aestronglyMeasurable.mul hm2
  have hbound : ∀ᶠ s in 𝓝[<] (1 : ℝ), ∀ᵐ ξ : E ∂volume,
      ‖(2 * π * ‖ξ‖) ^ (2 * s) * ‖u₁.fourierLp ξ‖ ^ 2‖ ≤ bound ξ := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
    refine Filter.Eventually.of_forall fun ξ ↦ ?_
    have hnn : 0 ≤ (2 * π * ‖ξ‖) ^ (2 * s) * ‖u₁.fourierLp ξ‖ ^ 2 := by positivity
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right
      (rpow_two_mul_le_one_add_two hs.1.le hs.2.le (by positivity)) (sq_nonneg _)
  have hlim : ∀ᵐ ξ : E ∂volume,
      Tendsto (fun s : ℝ ↦ (2 * π * ‖ξ‖) ^ (2 * s) * ‖u₁.fourierLp ξ‖ ^ 2)
        (𝓝[<] 1) (𝓝 ((2 * π * ‖ξ‖) ^ (2 * (1 : ℝ)) * ‖u₁.fourierLp ξ‖ ^ 2)) := by
    refine Filter.Eventually.of_forall fun ξ ↦ ?_
    by_cases hξ : ξ = 0
    · subst hξ
      have hev : (fun s : ℝ ↦ (2 * π * ‖(0 : E)‖) ^ (2 * s) * ‖u₁.fourierLp 0‖ ^ 2) =ᶠ[𝓝[<] 1]
          fun _ ↦ (2 * π * ‖(0 : E)‖) ^ (2 * (1 : ℝ)) * ‖u₁.fourierLp 0‖ ^ 2 := by
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
        simp [Real.zero_rpow (by linarith [hs.1] : (2 * s : ℝ) ≠ 0)]
      exact tendsto_const_nhds.congr' hev.symm
    · have hpos : 0 < 2 * π * ‖ξ‖ := mul_pos (by positivity) (norm_pos_iff.mpr hξ)
      have hc : Continuous fun s : ℝ ↦ (2 * π * ‖ξ‖) ^ (2 * s) * ‖u₁.fourierLp ξ‖ ^ 2 :=
        (continuous_const.rpow (continuous_const.mul continuous_id)
          (fun _ ↦ Or.inl hpos.ne')).mul continuous_const
      exact (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  exact tendsto_integral_filter_of_dominated_convergence bound hmeas hbound hbound_int hlim

/-- **`s → 1⁻` limit of `fracSeminormSq` along sequences in `[0, 1]`**: for any `u : DomainH1 ⊤`
and sequence `s n ∈ [0, 1]` with `s n → 1`,
`(domainH1TopToFrac ... u).fracSeminormSq → dirichletEnergyOn ⊤ (TauCeti.W1p.value u)`. -/
theorem tendsto_fracSeminormSq_domainH1TopToFrac {s : ℕ → ℝ} (hs0 : ∀ n, 0 ≤ s n)
    (hs1 : ∀ n, s n ≤ 1) (hlim : Tendsto s atTop (𝓝 1)) (u : DomainH1 (⊤ : Opens E)) :
    Tendsto (fun n ↦ (domainH1TopToFrac (hs0 n) (hs1 n) u).fracSeminormSq) atTop
      (𝓝 (dirichletEnergyOn (⊤ : Opens E) (TauCeti.W1p.value u))) := by
  have hseq : ∀ n, (domainH1TopToFrac (hs0 n) (hs1 n) u).fracSeminormSq =
      ∫ ξ : E, (2 * π * ‖ξ‖) ^ (2 * s n) *
        ‖(domainH1TopEquivRealFracSobolevOne u).fourierLp ξ‖ ^ 2 :=
    fun n ↦ fracSeminormSq_domainH1TopToFrac_eq_integral (hs0 n) (hs1 n) u
  simp_rw [hseq]
  set u₁ : PaperLib.RealFracSobolev E 1 := domainH1TopEquivRealFracSobolevOne u
  have hlim_eq : dirichletEnergyOn (⊤ : Opens E) (TauCeti.W1p.value u) =
      ∫ ξ : E, (2 * π * ‖ξ‖) ^ (2 * (1 : ℝ)) * ‖u₁.fourierLp ξ‖ ^ 2 := by
    rw [← fracSeminormSq_domainH1TopEquivRealFracSobolevOne u,
      PaperLib.RealFracSobolev.fracSeminormSq_eq_integral zero_le_one u₁]
  rw [hlim_eq]
  set bound : E → ℝ := fun ξ ↦ (1 + (2 * π * ‖ξ‖) ^ (2 : ℝ)) * ‖u₁.fourierLp ξ‖ ^ 2
  refine tendsto_integral_of_dominated_convergence bound
    (fun n ↦ ((continuous_const.mul continuous_norm).measurable.pow_const
      (2 * s n)).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable u₁.fourierLp).norm.pow 2))
    (integrable_one_add_sq_fourier u) (fun n ↦ Filter.Eventually.of_forall fun ξ ↦ ?_)
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  · rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (rpow_two_mul_le_one_add_two (hs0 n) (hs1 n) (by positivity)) (sq_nonneg _)
  · by_cases hξ : ξ = 0
    · subst hξ
      have hev : ∀ᶠ n in atTop, 0 < s n := hlim.eventually (Ioi_mem_nhds zero_lt_one)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      simp [Real.zero_rpow (by linarith : (2 * s n : ℝ) ≠ 0)]
    · have hpos : 0 < 2 * π * ‖ξ‖ := mul_pos (by positivity) (norm_pos_iff.mpr hξ)
      have hc : Continuous fun r : ℝ ↦ (2 * π * ‖ξ‖) ^ (2 * r) * ‖u₁.fourierLp ξ‖ ^ 2 :=
        (continuous_const.rpow (continuous_const.mul continuous_id)
          (fun _ ↦ Or.inl hpos.ne')).mul continuous_const
      exact (hc.tendsto 1).comp hlim

/-- **`s → 1⁻` limit of normalized Gagliardo seminorms on `H¹(E)`**: for `[Nontrivial E]` and
`u : DomainH1 ⊤`, as `s → 1⁻`,
`gagliardoSeminormSq s (domainH1TopToFrac ... u) / gagliardoConstReal E s → dirichletEnergyOn ⊤ u`.
-/
theorem tendsto_gagliardoSeminormSq_div_const_nhdsLT_one [Nontrivial E]
    (u : DomainH1 (⊤ : Opens E)) :
    Tendsto
      (fun s : ℝ ↦
        if h : 0 < s ∧ s < 1 then
          FractionalSobolev.gagliardoSeminormSq s (domainH1TopToFrac h.1.le h.2.le u) /
            FractionalSobolev.gagliardoConstReal E s
        else 0)
      (𝓝[<] 1) (𝓝 (dirichletEnergyOn (⊤ : Opens E) (TauCeti.W1p.value u))) := by
  refine (tendsto_fourier_seminorm_nhdsLT_one u).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
  simp only [hs.1, hs.2, and_self, ↓reduceDIte]
  rw [← FractionalSobolev.fracSeminormSq_eq_div_gagliardoConstReal hs.1 hs.2,
    fracSeminormSq_domainH1TopToFrac_eq_integral hs.1.le hs.2.le u]

/-- **`s → 1⁻` limit of normalized Gagliardo seminorms on `H¹₀(Ω)`**: for `[Nontrivial E]` and
`u : DomainH1Zero Ω`, as `s → 1⁻`,
`gagliardoSeminormSq s (domainH1ZeroToFrac ... u) / gagliardoConstReal E s → dirichletEnergyOn Ω u`.
-/
theorem tendsto_gagliardoSeminormSq_div_const_domainH1Zero_nhdsLT_one [Nontrivial E]
    {Ω : Opens E} (u : DomainH1Zero Ω) :
    Tendsto
      (fun s : ℝ ↦
        if h : 0 < s ∧ s < 1 then
          FractionalSobolev.gagliardoSeminormSq s (domainH1ZeroToFrac h.1.le h.2.le u) /
            FractionalSobolev.gagliardoConstReal E s
        else 0)
      (𝓝[<] 1)
      (𝓝 (dirichletEnergyOn Ω (TauCeti.W1p.value (u : DomainH1 Ω)))) := by
  have heq : dirichletEnergyOn (⊤ : Opens E)
        (TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL le_top u : DomainH1 (⊤ : Opens E))) =
      dirichletEnergyOn Ω (TauCeti.W1p.value (u : DomainH1 Ω)) := by
    rw [dirichletEnergyOn_value, dirichletEnergyOn_value,
      TauCeti.W1p0.norm_gradient_extendByZeroL]
  rw [← heq]
  simpa only [domainH1ZeroToFrac_def] using
    tendsto_gagliardoSeminormSq_div_const_nhdsLT_one
      (TauCeti.W1p0.extendByZeroL le_top u : DomainH1 (⊤ : Opens E))

end LimitToOne

/-! ### Half-Space and Hyperplane `H¹ → H^{1/2}` Boundary Trace Bridge -/

section HalfSpaceTraceBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exact identification of `TauCeti.RealFracSobolev.gagliardoLIntegral (1 / 2) f` with
`TauCeti.flatSlobodeckijEnergy f` for every `f : Lp ℝ 2 (volume : Measure E)`. -/
theorem gagliardoLIntegral_one_half_eq_flatSlobodeckijEnergy
    (f : Lp ℝ 2 (volume : Measure E)) :
    TauCeti.RealFracSobolev.gagliardoLIntegral (1 / 2) f =
      TauCeti.flatSlobodeckijEnergy (f : E → ℝ) := by
  rw [TauCeti.RealFracSobolev.gagliardoLIntegral_def, TauCeti.flatSlobodeckijEnergy_def]
  have h2half : (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  simp_rw [h2half]
  have hf_meas : Measurable (f : E → ℝ) := (Lp.stronglyMeasurable f).measurable
  have hmeas_prod : AEMeasurable
      (Function.uncurry fun h x : E ↦
        ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 1)) * ‖f (x + h) - f x‖ₑ ^ 2)
      (volume.prod volume) := by
    have hm1 : Measurable fun p : E × E ↦ ‖p.1‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 1)) :=
      (continuous_eNorm.measurable.comp measurable_fst).pow_const _
    have hm2 : Measurable fun p : E × E ↦ ‖f (p.2 + p.1) - f p.2‖ₑ ^ 2 := by
      have ha : Measurable fun p : E × E ↦ f (p.2 + p.1) :=
        hf_meas.comp (measurable_snd.add measurable_fst)
      have hb : Measurable fun p : E × E ↦ f p.2 := hf_meas.comp measurable_snd
      exact ((ha.sub hb).eNorm).pow_const 2
    exact (hm1.mul hm2).aemeasurable
  have hswap :
      (∫⁻ h : E, ∫⁻ x : E,
          ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 1)) * ‖f (x + h) - f x‖ₑ ^ 2) =
        ∫⁻ x : E, ∫⁻ h : E,
          ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 1)) * ‖f (x + h) - f x‖ₑ ^ 2 :=
    lintegral_lintegral_swap hmeas_prod
  have hpull :
      (∫⁻ h : E, ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 1)) * ∫⁻ x : E, ‖f (x + h) - f x‖ₑ ^ 2) =
        ∫⁻ h : E, ∫⁻ x : E,
          ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 1)) * ‖f (x + h) - f x‖ₑ ^ 2 := by
    refine lintegral_congr fun h ↦ ?_
    exact (lintegral_const_mul'' _
      (((hf_meas.comp (measurable_id.add_const h)).sub hf_meas).eNorm.pow_const
        2).aemeasurable).symm
  rw [hpull, hswap]
  refine lintegral_congr fun x ↦ ?_
  have hsub := lintegral_sub_right_eq_self (μ := (volume : Measure E))
    (fun h : E ↦ ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 1)) * ‖f (x + h) - f x‖ₑ ^ 2) x
  rw [← hsub]
  refine lintegral_congr fun y ↦ ?_
  have hadd : x + (y - x) = y := by abel
  have hnr : ‖y - x‖ₑ = ‖x - y‖ₑ := by rw [← ofReal_norm, norm_sub_rev, ofReal_norm]
  rw [hadd, hnr]
  by_cases hxy : x = y
  · subst hxy
    simp [sub_self]
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hrpow_pos : 0 < ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 1) :=
      Real.rpow_pos_of_pos hpos _
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos, ← ofReal_norm (f y - f x),
      ← ENNReal.ofReal_pow (norm_nonneg _), Real.rpow_neg hpos.le,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hrpow_pos.le)]
    congr 1
    rw [Real.norm_eq_abs, sq_abs, inv_mul_eq_div, sub_sq, sub_sq]
    ring

/-- Any `f : Lp ℝ 2 (volume : Measure E)` with finite Gagliardo `H^{1/2}` integral lies in
`PaperLib.RealFracSobolev E (1 / 2)`. -/
theorem memSobolev_one_half_of_gagliardoLIntegral_ne_top [Nontrivial E]
    {f : Lp ℝ 2 (volume : Measure E)}
    (hfin : TauCeti.RealFracSobolev.gagliardoLIntegral (1 / 2) f ≠ ⊤) :
    TemperedDistribution.MemSobolev (1 / 2) 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp f)) := by
  rw [PaperLib.RealFracSobolev.memSobolev_iff_memLp_rpow_smul_fourier (by norm_num)]
  set F : Lp ℂ 2 (volume : Measure E) := 𝓕 (Complex.ofRealCLM.compLp f)
  have hmeas : AEStronglyMeasurable
      (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ (1 / 2 : ℝ) : ℝ) • F ξ) volume :=
    ((continuous_const.mul continuous_norm).rpow_const
      (fun _ ↦ Or.inr (by norm_num))).aestronglyMeasurable.smul (Lp.aestronglyMeasurable F)
  have hgag := TauCeti.RealFracSobolev.gagliardoLIntegral_eq_mul_fourier (E := E)
    (s := 1 / 2) (by norm_num) (by norm_num) f
  have hlint_ne_top :
      (∫⁻ ξ : E, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * (1 / 2 : ℝ))) * ‖F ξ‖ₑ ^ 2) ≠ ⊤ := by
    intro htop
    rw [hgag, htop, ENNReal.mul_top (TauCeti.RealFracSobolev.gagliardoConst_pos (E := E) _).ne']
      at hfin
    exact hfin rfl
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  have hcongr :
      (∫⁻ ξ : E, ‖((2 * π * ‖ξ‖) ^ (1 / 2 : ℝ) : ℝ) • F ξ‖ₑ ^ (2 : ℝ≥0∞).toReal) =
        ∫⁻ ξ : E, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * (1 / 2 : ℝ))) * ‖F ξ‖ₑ ^ 2 := by
    refine lintegral_congr fun ξ ↦ ?_
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, eNorm_smul, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_pow,
      ← ENNReal.ofReal_pow (Real.rpow_nonneg (by positivity) _), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    congr 2; norm_num
  rw [hcongr]
  exact hlint_ne_top

private def normalShift (a : ℝ) : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) :=
  AffineIsometryEquiv.constVAdd ℝ (WithLp 2 (ℝ × E)) (WithLp.toLp 2 (a, (0 : E)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem normalShift_apply (a : ℝ) (x : WithLp 2 (ℝ × E)) :
    normalShift a x = WithLp.toLp 2 ((WithLp.ofLp x).1 + a, (WithLp.ofLp x).2) := by
  apply (WithLp.equiv 2 (ℝ × E)).injective
  ext
  · change a + (WithLp.ofLp x).1 = (WithLp.ofLp x).1 + a
    ring
  · change 0 + (WithLp.ofLp x).2 = (WithLp.ofLp x).2
    simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem normalShift_symm_apply (a : ℝ) (x : WithLp 2 (ℝ × E)) :
    (normalShift (E := E) a).symm x =
      WithLp.toLp 2 ((WithLp.ofLp x).1 - a, (WithLp.ofLp x).2) := by
  apply (normalShift (E := E) a).injective
  rw [AffineIsometryEquiv.apply_symm_apply, normalShift_apply]
  apply (WithLp.equiv 2 (ℝ × E)).injective
  ext <;> simp

private theorem measurePreserving_normalShift (a : ℝ) :
    MeasurePreserving (normalShift (E := E) a) volume volume := by
  have heq : (normalShift (E := E) a : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =
      fun x ↦ x + WithLp.toLp 2 (a, (0 : E)) := by
    funext x
    apply (WithLp.equiv 2 (ℝ × E)).injective
    ext
    · simp [normalShift_apply]
    · simp [normalShift_apply]
  rw [heq]
  exact measurePreserving_add_right volume (WithLp.toLp 2 (a, (0 : E)))

private theorem measurePreserving_normalShift_symm (a : ℝ) :
    MeasurePreserving (normalShift (E := E) a).symm volume volume := by
  have heq : ((normalShift (E := E) a).symm : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =
      fun x ↦ x + WithLp.toLp 2 (-a, (0 : E)) := by
    funext x
    apply (WithLp.equiv 2 (ℝ × E)).injective
    ext
    · simp [normalShift_symm_apply, sub_eq_add_neg]
    · simp [normalShift_symm_apply]
  rw [heq]
  exact measurePreserving_add_right volume (WithLp.toLp 2 (-a, (0 : E)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem normalHalfSpace_preimage_normalShift (a : ℝ) :
    (TauCeti.normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) =
      normalShift (E := E) a ⁻¹'
        (TauCeti.normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))) := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_preimage, TauCeti.mem_normalHalfSpace, normalShift_apply,
    WithLp.toLp_fst, WithLp.ofLp_fst]
  constructor <;> intro h <;> linarith

private theorem hyperplaneTrace_comp_normalShift (a : ℝ)
    (w : DomainH1 (⊤ : Opens (WithLp 2 (ℝ × E)))) :
    TauCeti.W1p.hyperplaneTrace (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top a
        (TauCeti.W1p.compAffineIsometryEquivL (p := (2 : ℝ≥0∞))
          (U := (⊤ : Opens (WithLp 2 (ℝ × E)))) (V := (⊤ : Opens (WithLp 2 (ℝ × E))))
          (normalShift (E := E) a).symm rfl w) =
      TauCeti.W1p.hyperplaneTrace (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top 0 w := by
  let T : DomainH1 (⊤ : Opens (WithLp 2 (ℝ × E))) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
    (TauCeti.W1p.hyperplaneTrace (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top a).comp
      (TauCeti.W1p.compAffineIsometryEquivL (p := (2 : ℝ≥0∞))
        (U := (⊤ : Opens (WithLp 2 (ℝ × E)))) (V := (⊤ : Opens (WithLp 2 (ℝ × E))))
        (normalShift (E := E) a).symm rfl)
  have huniq : T = TauCeti.W1p.hyperplaneTrace (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top 0 := by
    refine TauCeti.W1p.hyperplaneTrace_unique (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top 0 T fun φ ↦ ?_
    let f : WithLp 2 (ℝ × E) → ℝ := fun x ↦ φ ((normalShift (E := E) a).symm x)
    have hf_cont : Continuous f :=
      φ.continuous.comp (normalShift (E := E) a).symm.continuous
    have hval : TauCeti.W1p.value
          (TauCeti.W1p.compAffineIsometryEquivL (p := (2 : ℝ≥0∞))
            (U := (⊤ : Opens (WithLp 2 (ℝ × E)))) (V := (⊤ : Opens (WithLp 2 (ℝ × E))))
            (normalShift (E := E) a).symm rfl
            (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) =ᵐ[volume] f := by
      have h1 : TauCeti.W1p.value
            (TauCeti.W1p.compAffineIsometryEquivL (p := (2 : ℝ≥0∞))
              (U := (⊤ : Opens (WithLp 2 (ℝ × E)))) (V := (⊤ : Opens (WithLp 2 (ℝ × E))))
              (normalShift (E := E) a).symm rfl
              (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) =ᵐ[volume]
            fun x ↦ TauCeti.W1p.value
              (TauCeti.W1p.ofTestFunctionₗ (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 φ)
              ((normalShift (E := E) a).symm x) := by
        have hraw := TauCeti.W1p.value_compAffineIsometryEquivL_ae (p := (2 : ℝ≥0∞))
          (U := (⊤ : Opens (WithLp 2 (ℝ × E)))) (V := (⊤ : Opens (WithLp 2 (ℝ × E))))
          (normalShift (E := E) a).symm rfl
          (TauCeti.W1p.ofTestFunctionₗ (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 φ)
        exact hraw.filter_mono (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
      have h2 := (measurePreserving_normalShift_symm (E := E) a).quasiMeasurePreserving.ae_eq_comp
        (TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ)
      exact h1.trans h2
    have htr := TauCeti.W1p.hyperplaneTrace_apply_ae_of_continuous (E := E)
      (p := 2) ENNReal.ofNat_ne_top a hf_cont hval
    filter_upwards [htr] with y hy
    simpa [T, f, normalShift_symm_apply] using hy
  exact congrFun (congrArg DFunLike.coe huniq) w

private theorem value_normalShift_extendByReflectionL_ae (a : ℝ)
    (u : DomainH1 (TauCeti.normalHalfSpace (E := E) a)) :
    TauCeti.W1p.value
        (TauCeti.W1p.compAffineIsometryEquivL (p := (2 : ℝ≥0∞))
          (U := (⊤ : Opens (WithLp 2 (ℝ × E)))) (V := (⊤ : Opens (WithLp 2 (ℝ × E))))
          (normalShift (E := E) a) rfl (TauCeti.W1p.extendByReflectionL a u)) =ᵐ[
          volume.restrict (TauCeti.normalHalfSpace (E := E) 0)]
      TauCeti.W1p.value
        (TauCeti.W1p.extendByReflectionL 0
          (TauCeti.W1p.compAffineIsometryEquivL (p := (2 : ℝ≥0∞))
            (U := TauCeti.normalHalfSpace (E := E) 0)
            (V := TauCeti.normalHalfSpace (E := E) a)
            (normalShift (E := E) a)
            (normalHalfSpace_preimage_normalShift a) u)) := by
  have h1 := TauCeti.W1p.value_compAffineIsometryEquivL_ae (p := (2 : ℝ≥0∞))
    (U := (⊤ : Opens (WithLp 2 (ℝ × E)))) (V := (⊤ : Opens (WithLp 2 (ℝ × E))))
    (normalShift (E := E) a) rfl (TauCeti.W1p.extendByReflectionL a u)
  have h2 := TauCeti.W1p.value_compAffineIsometryEquivL_ae (p := (2 : ℝ≥0∞))
    (U := TauCeti.normalHalfSpace (E := E) 0)
    (V := TauCeti.normalHalfSpace (E := E) a)
    (normalShift (E := E) a) (normalHalfSpace_preimage_normalShift a) u
  have h3 := TauCeti.W1p.value_restrictL_ae (le_top : TauCeti.normalHalfSpace (E := E) 0 ≤ ⊤)
    (TauCeti.W1p.extendByReflectionL 0
      (TauCeti.W1p.compAffineIsometryEquivL (p := (2 : ℝ≥0∞))
        (U := TauCeti.normalHalfSpace (E := E) 0)
        (V := TauCeti.normalHalfSpace (E := E) a)
        (normalShift (E := E) a)
        (normalHalfSpace_preimage_normalShift a) u))
  rw [TauCeti.W1p.restrictL_extendByReflectionL] at h3
  have hw_rest :
      TauCeti.W1p.value (TauCeti.W1p.extendByReflectionL a u) =ᵐ[
          volume.restrict (TauCeti.normalHalfSpace (E := E) a)]
        TauCeti.W1p.value u := by
    have hr := TauCeti.W1p.value_restrictL_ae (le_top : TauCeti.normalHalfSpace (E := E) a ≤ ⊤)
      (TauCeti.W1p.extendByReflectionL a u)
    rw [TauCeti.W1p.restrictL_extendByReflectionL] at hr
    exact hr.symm
  have hmp : MeasurePreserving (normalShift (E := E) a)
      (volume.restrict (TauCeti.normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))
      (volume.restrict (TauCeti.normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))) := by
    have hcomp := (measurePreserving_normalShift (E := E) a).restrict_preimage
      (TauCeti.normalHalfSpace (E := E) a).isOpen.measurableSet
    rwa [← normalHalfSpace_preimage_normalShift a] at hcomp
  have hw_comp := hmp.quasiMeasurePreserving.ae_eq_comp hw_rest
  have h1r :
      TauCeti.W1p.value
          (TauCeti.W1p.compAffineIsometryEquivL (p := (2 : ℝ≥0∞))
            (U := (⊤ : Opens (WithLp 2 (ℝ × E)))) (V := (⊤ : Opens (WithLp 2 (ℝ × E))))
            (normalShift (E := E) a) rfl (TauCeti.W1p.extendByReflectionL a u)) =ᵐ[
            volume.restrict (TauCeti.normalHalfSpace (E := E) 0)]
        fun x ↦ TauCeti.W1p.value (TauCeti.W1p.extendByReflectionL a u)
          (normalShift (E := E) a x) :=
    h1.filter_mono (ae_mono (Measure.restrict_mono
      (by rw [Opens.coe_top]; exact Set.subset_univ _) le_rfl))
  exact h1r.trans (hw_comp.trans (h2.symm.trans h3))

private theorem halfSpaceTrace_eq_zero_comp_normalShift (a : ℝ)
    (u : DomainH1 (TauCeti.normalHalfSpace (E := E) a)) :
    TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top a u =
      TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0
        (TauCeti.W1p.compAffineIsometryEquivL (p := (2 : ℝ≥0∞))
          (U := TauCeti.normalHalfSpace (E := E) 0)
          (V := TauCeti.normalHalfSpace (E := E) a)
          (normalShift (E := E) a)
          (normalHalfSpace_preimage_normalShift a) u) := by
  have hw₀_back :=
    TauCeti.W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
      (p := (2 : ℝ≥0∞)) (U := (⊤ : Opens (WithLp 2 (ℝ × E))))
      (V := (⊤ : Opens (WithLp 2 (ℝ × E)))) (normalShift (E := E) a) rfl rfl
      (TauCeti.W1p.extendByReflectionL a u)
  have h1 := TauCeti.W1p.halfSpaceTrace_apply (E := E) (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top a u
  have h2 := congrArg (TauCeti.W1p.hyperplaneTrace (E := E) (p := (2 : ℝ≥0∞))
    ENNReal.ofNat_ne_top a) hw₀_back.symm
  have h3 := hyperplaneTrace_comp_normalShift (E := E) a
    (TauCeti.W1p.compAffineIsometryEquivL (p := (2 : ℝ≥0∞))
      (U := (⊤ : Opens (WithLp 2 (ℝ × E)))) (V := (⊤ : Opens (WithLp 2 (ℝ × E))))
      (normalShift (E := E) a) rfl (TauCeti.W1p.extendByReflectionL a u))
  have h4 := TauCeti.W1p.hyperplaneTrace_eq_of_value_ae_eq (E := E) (p := (2 : ℝ≥0∞))
    ENNReal.ofNat_ne_top 0 (value_normalShift_extendByReflectionL_ae a u)
  have h5 := (TauCeti.W1p.halfSpaceTrace_apply (E := E) (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top 0
    (TauCeti.W1p.compAffineIsometryEquivL (p := (2 : ℝ≥0∞))
      (U := TauCeti.normalHalfSpace (E := E) 0)
      (V := TauCeti.normalHalfSpace (E := E) a)
      (normalShift (E := E) a) (normalHalfSpace_preimage_normalShift a) u)).symm
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

private theorem norm_gradient_comp_normalShift (a : ℝ)
    (u : DomainH1 (TauCeti.normalHalfSpace (E := E) a)) :
    ‖TauCeti.W1p.gradient (TauCeti.W1p.compAffineIsometryEquivL (p := (2 : ℝ≥0∞))
        (U := TauCeti.normalHalfSpace (E := E) 0)
        (V := TauCeti.normalHalfSpace (E := E) a)
        (normalShift (E := E) a) (normalHalfSpace_preimage_normalShift a) u)‖ =
      ‖TauCeti.W1p.gradient u‖ := by
  let u₀ := TauCeti.W1p.compAffineIsometryEquivL (p := (2 : ℝ≥0∞))
    (U := TauCeti.normalHalfSpace (E := E) 0)
    (V := TauCeti.normalHalfSpace (E := E) a)
    (normalShift (E := E) a) (normalHalfSpace_preimage_normalShift a) u
  have h1 : ‖TauCeti.W1p.gradient u₀‖ ^ 2 =
      ∫ x in (TauCeti.normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
        ‖TauCeti.W1p.gradient u₀ x‖ ^ 2 :=
    (TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u₀).symm
  have h2 : ‖TauCeti.W1p.gradient u‖ ^ 2 =
      ∫ x in (TauCeti.normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))),
        ‖TauCeti.W1p.gradient u x‖ ^ 2 :=
    (TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u).symm
  have hmp : MeasurePreserving (normalShift (E := E) a)
      (volume.restrict (TauCeti.normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))
      (volume.restrict (TauCeti.normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))) := by
    have hcomp := (measurePreserving_normalShift (E := E) a).restrict_preimage
      (TauCeti.normalHalfSpace (E := E) a).isOpen.measurableSet
    rwa [← normalHalfSpace_preimage_normalShift a] at hcomp
  have hae : (fun x ↦ ‖TauCeti.W1p.gradient u₀ x‖ ^ 2) =ᵐ[
        volume.restrict (TauCeti.normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ ‖TauCeti.W1p.gradient u (normalShift (E := E) a x)‖ ^ 2 := by
    filter_upwards [TauCeti.W1p.gradient_compAffineIsometryEquivL_ae (p := (2 : ℝ≥0∞))
      (U := TauCeti.normalHalfSpace (E := E) 0)
      (V := TauCeti.normalHalfSpace (E := E) a)
      (normalShift (E := E) a) (normalHalfSpace_preimage_normalShift a) u] with x hx
    rw [hx, LinearIsometryEquiv.norm_map]
  have hsq : ‖TauCeti.W1p.gradient u₀‖ ^ 2 = ‖TauCeti.W1p.gradient u‖ ^ 2 := by
    rw [h1, integral_congr_ae hae]
    exact (hmp.integral_comp (normalShift (E := E) a).toHomeomorph.measurableEmbedding
      (fun y ↦ ‖TauCeti.W1p.gradient u y‖ ^ 2)).trans h2.symm
  nlinarith [norm_nonneg (TauCeti.W1p.gradient u₀), norm_nonneg (TauCeti.W1p.gradient u)]

private theorem flatSlobodeckijEnergy_halfSpaceTrace_le_any [Nontrivial E] (a : ℝ)
    (u : DomainH1 (TauCeti.normalHalfSpace (E := E) a)) :
    TauCeti.flatSlobodeckijEnergy (TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top a u) ≤
      ENNReal.ofReal (TauCeti.halfSpaceTraceConst E) *
        ENNReal.ofReal (‖TauCeti.W1p.gradient u‖ ^ 2) := by
  let u₀ := TauCeti.W1p.compAffineIsometryEquivL (p := (2 : ℝ≥0∞))
    (U := TauCeti.normalHalfSpace (E := E) 0)
    (V := TauCeti.normalHalfSpace (E := E) a)
    (normalShift (E := E) a) (normalHalfSpace_preimage_normalShift a) u
  have htr : TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top a u =
      TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u₀ :=
    halfSpaceTrace_eq_zero_comp_normalShift a u
  rw [htr, ← norm_gradient_comp_normalShift a u]
  exact TauCeti.flatSlobodeckijEnergy_halfSpaceTrace_le u₀

/-- Half-space `H¹(normalHalfSpace a) → PaperLib.RealFracSobolev E (1 / 2)` trace element. -/
def halfSpaceTraceFrac [Nontrivial E] (a : ℝ)
    (u : DomainH1 (TauCeti.normalHalfSpace (E := E) a)) :
    PaperLib.RealFracSobolev E (1 / 2) where
  toLp := TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top a u
  mem_sobolev := by
    apply memSobolev_one_half_of_gagliardoLIntegral_ne_top
    rw [gagliardoLIntegral_one_half_eq_flatSlobodeckijEnergy]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (flatSlobodeckijEnergy_halfSpaceTrace_le_any a u)

/-- Underlying `L²(E)` trace function of `halfSpaceTraceFrac a u`. -/
@[simp]
theorem halfSpaceTraceFrac_toLp [Nontrivial E] (a : ℝ)
    (u : DomainH1 (TauCeti.normalHalfSpace (E := E) a)) :
    (halfSpaceTraceFrac a u).toLp = TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top a u := by
  rfl

/-- Bounded linear half-space `H¹(normalHalfSpace a) →L[ℝ] PaperLib.RealFracSobolev E (1 / 2)`
trace operator. -/
def halfSpaceTraceFracL [Nontrivial E] (a : ℝ) :
    DomainH1 (TauCeti.normalHalfSpace (E := E) a) →L[ℝ] PaperLib.RealFracSobolev E (1 / 2) :=
  LinearMap.mkContinuous
    { toFun := halfSpaceTraceFrac a
      map_add' := fun u v ↦ by
        apply PaperLib.RealFracSobolev.ext
        simp [PaperLib.RealFracSobolev.toLp_add]
      map_smul' := fun c u ↦ by
        apply PaperLib.RealFracSobolev.ext
        simp [PaperLib.RealFracSobolev.toLp_smul] }
    (Real.sqrt (1 + (FractionalSobolev.gagliardoConstReal E (1 / 2))⁻¹ *
      TauCeti.halfSpaceTraceConst E))
    (fun u ↦ by
      have hc_pos : 0 < FractionalSobolev.gagliardoConstReal E (1 / 2) :=
        FractionalSobolev.gagliardoConstReal_pos (by norm_num) (by norm_num)
      have hC_pos : 0 < TauCeti.halfSpaceTraceConst E := TauCeti.halfSpaceTraceConst_pos (E := E)
      have hg_le : FractionalSobolev.gagliardoSeminormSq (1 / 2) (halfSpaceTraceFrac a u) ≤
          TauCeti.halfSpaceTraceConst E * ‖TauCeti.W1p.gradient u‖ ^ 2 := by
        have h1 := flatSlobodeckijEnergy_halfSpaceTrace_le_any a u
        rw [← halfSpaceTraceFrac_toLp a u,
          ← gagliardoLIntegral_one_half_eq_flatSlobodeckijEnergy] at h1
        have h2 := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h1
        rw [← FractionalSobolev.gagliardoSeminormSq_def, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hC_pos.le, ENNReal.toReal_ofReal (sq_nonneg _)] at h2
        exact h2
      have hnorm_sq : ‖halfSpaceTraceFrac a u‖ ^ 2 ≤
          (1 + (FractionalSobolev.gagliardoConstReal E (1 / 2))⁻¹ *
            TauCeti.halfSpaceTraceConst E) * ‖u‖ ^ 2 := by
        rw [PaperLib.RealFracSobolev.norm_sq_eq,
          FractionalSobolev.fracSeminormSq_eq_div_gagliardoConstReal (by norm_num) (by norm_num),
          halfSpaceTraceFrac_toLp]
        have hl2 : ‖TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top a u‖ ≤ ‖u‖ :=
          TauCeti.W1p.norm_halfSpaceTrace_le_norm a u
        have hl2_sq : ‖TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top a u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hl2 2
        have hgrad_sq : ‖TauCeti.W1p.gradient u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (TauCeti.W1p.norm_gradient_le u) 2
        have hfrac_le : FractionalSobolev.gagliardoSeminormSq (1 / 2) (halfSpaceTraceFrac a u) /
            FractionalSobolev.gagliardoConstReal E (1 / 2) ≤
            (FractionalSobolev.gagliardoConstReal E (1 / 2))⁻¹ *
              TauCeti.halfSpaceTraceConst E * ‖u‖ ^ 2 := by
          rw [div_eq_inv_mul]
          calc (FractionalSobolev.gagliardoConstReal E (1 / 2))⁻¹ *
                FractionalSobolev.gagliardoSeminormSq (1 / 2) (halfSpaceTraceFrac a u)
              ≤ (FractionalSobolev.gagliardoConstReal E (1 / 2))⁻¹ *
                  (TauCeti.halfSpaceTraceConst E * ‖TauCeti.W1p.gradient u‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hg_le (inv_nonneg.mpr hc_pos.le)
            _ ≤ (FractionalSobolev.gagliardoConstReal E (1 / 2))⁻¹ *
                  (TauCeti.halfSpaceTraceConst E * ‖u‖ ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hgrad_sq hC_pos.le) (inv_nonneg.mpr hc_pos.le)
            _ = (FractionalSobolev.gagliardoConstReal E (1 / 2))⁻¹ *
                  TauCeti.halfSpaceTraceConst E * ‖u‖ ^ 2 := by ring
        linarith
      have hK_nn : 0 ≤ 1 + (FractionalSobolev.gagliardoConstReal E (1 / 2))⁻¹ *
          TauCeti.halfSpaceTraceConst E :=
        add_nonneg zero_le_one (mul_nonneg (inv_nonneg.mpr hc_pos.le) hC_pos.le)
      calc ‖halfSpaceTraceFrac a u‖ = Real.sqrt (‖halfSpaceTraceFrac a u‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((1 + (FractionalSobolev.gagliardoConstReal E (1 / 2))⁻¹ *
              TauCeti.halfSpaceTraceConst E) * ‖u‖ ^ 2) := Real.sqrt_le_sqrt hnorm_sq
        _ = Real.sqrt (1 + (FractionalSobolev.gagliardoConstReal E (1 / 2))⁻¹ *
              TauCeti.halfSpaceTraceConst E) * ‖u‖ := by
            rw [Real.sqrt_mul hK_nn, Real.sqrt_sq (norm_nonneg _)])

/-- Definitional evaluation formula for `halfSpaceTraceFracL`. -/
theorem halfSpaceTraceFracL_apply [Nontrivial E] (a : ℝ)
    (u : DomainH1 (TauCeti.normalHalfSpace (E := E) a)) :
    halfSpaceTraceFracL a u = halfSpaceTraceFrac a u := by
  rfl

/-- Underlying `L²(E)` trace function of `halfSpaceTraceFracL a u`. -/
@[simp]
theorem halfSpaceTraceFracL_toLp [Nontrivial E] (a : ℝ)
    (u : DomainH1 (TauCeti.normalHalfSpace (E := E) a)) :
    (halfSpaceTraceFracL a u).toLp = TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top a u := by
  rfl

/-- Bounded linear global hyperplane trace operator
`DomainH1 (⊤ : Opens (WithLp 2 (ℝ × E))) →L[ℝ] PaperLib.RealFracSobolev E (1 / 2)`. -/
def hyperplaneTraceFracL [Nontrivial E] (a : ℝ) :
    DomainH1 (⊤ : Opens (WithLp 2 (ℝ × E))) →L[ℝ] PaperLib.RealFracSobolev E (1 / 2) :=
  (halfSpaceTraceFracL a).comp (TauCeti.W1p.restrictL (le_top : TauCeti.normalHalfSpace a ≤ ⊤))

/-- Underlying `L²(E)` trace function of `hyperplaneTraceFracL a u` equals
`TauCeti.W1p.hyperplaneTrace ENNReal.ofNat_ne_top a u`. -/
theorem hyperplaneTraceFracL_toLp [Nontrivial E] (a : ℝ)
    (u : DomainH1 (⊤ : Opens (WithLp 2 (ℝ × E)))) :
    (hyperplaneTraceFracL a u).toLp = TauCeti.W1p.hyperplaneTrace ENNReal.ofNat_ne_top a u := by
  change (halfSpaceTraceFracL a (TauCeti.W1p.restrictL _ u)).toLp = _
  rw [halfSpaceTraceFracL_toLp, TauCeti.W1p.halfSpaceTrace_restrictL]

/-- **Forward `H¹ → H^{1/2}` boundary trace theorem**: for `[Nontrivial E]`, `a : ℝ`, and
`u : DomainH1 (normalHalfSpace a)`, the trace `halfSpaceTraceFracL a u ∈ RealFracSobolev E (1 / 2)`
agrees with `TauCeti.W1p.halfSpaceTrace`, has squared `H^{1/2}` Gagliardo seminorm bounded by
`halfSpaceTraceConst E * dirichletEnergyOn (normalHalfSpace a) (W1p.value u)`, and has squared
`H^{1/2}` norm bounded by `(1 + (C(E, 1/2))⁻¹ * halfSpaceTraceConst E) * ‖u‖^2`. -/
theorem trace_hHalf_bounded_from_h1 [Nontrivial E] (a : ℝ)
    (u : DomainH1 (TauCeti.normalHalfSpace (E := E) a)) :
    (halfSpaceTraceFracL a u).toLp = TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top a u ∧
      FractionalSobolev.gagliardoSeminormSq (1 / 2) (halfSpaceTraceFracL a u) ≤
        TauCeti.halfSpaceTraceConst E *
          dirichletEnergyOn (TauCeti.normalHalfSpace (E := E) a) (TauCeti.W1p.value u) ∧
      ‖halfSpaceTraceFracL a u‖ ^ 2 ≤
        (1 + (FractionalSobolev.gagliardoConstReal E (1 / 2))⁻¹ *
          TauCeti.halfSpaceTraceConst E) * ‖u‖ ^ 2 := by
  have hc_pos : 0 < FractionalSobolev.gagliardoConstReal E (1 / 2) :=
    FractionalSobolev.gagliardoConstReal_pos (by norm_num) (by norm_num)
  have hC_pos : 0 < TauCeti.halfSpaceTraceConst E := TauCeti.halfSpaceTraceConst_pos (E := E)
  have h1 := flatSlobodeckijEnergy_halfSpaceTrace_le_any a u
  rw [← halfSpaceTraceFracL_toLp a u,
    ← gagliardoLIntegral_one_half_eq_flatSlobodeckijEnergy] at h1
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h1
  rw [← FractionalSobolev.gagliardoSeminormSq_def, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hC_pos.le, ENNReal.toReal_ofReal (sq_nonneg _),
    ← dirichletEnergyOn_value u] at h2
  have hop := (halfSpaceTraceFracL (E := E) a).le_opNorm u
  have hK_nn : 0 ≤ 1 + (FractionalSobolev.gagliardoConstReal E (1 / 2))⁻¹ *
      TauCeti.halfSpaceTraceConst E :=
    add_nonneg zero_le_one (mul_nonneg (inv_nonneg.mpr hc_pos.le) hC_pos.le)
  have hnorm_op : ‖halfSpaceTraceFracL (E := E) a‖ ≤
      Real.sqrt (1 + (FractionalSobolev.gagliardoConstReal E (1 / 2))⁻¹ *
        TauCeti.halfSpaceTraceConst E) :=
    LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  have hnorm_sq : ‖halfSpaceTraceFracL a u‖ ^ 2 ≤
      (1 + (FractionalSobolev.gagliardoConstReal E (1 / 2))⁻¹ *
        TauCeti.halfSpaceTraceConst E) * ‖u‖ ^ 2 := by
    calc ‖halfSpaceTraceFracL a u‖ ^ 2
        ≤ (Real.sqrt (1 + (FractionalSobolev.gagliardoConstReal E (1 / 2))⁻¹ *
            TauCeti.halfSpaceTraceConst E) * ‖u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hop.trans (mul_le_mul_of_nonneg_right hnorm_op
            (norm_nonneg _))) 2
      _ = (1 + (FractionalSobolev.gagliardoConstReal E (1 / 2))⁻¹ *
            TauCeti.halfSpaceTraceConst E) * ‖u‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hK_nn]
  exact ⟨halfSpaceTraceFracL_toLp a u, h2, hnorm_sq⟩

/-- Pointwise a.e. compatibility between `halfSpaceTraceFracL` and continuous boundary values
(`TauCeti.W1p.halfSpaceTrace_apply_ae_of_continuousOn`). -/
theorem halfSpaceTraceFracL_apply_ae_of_continuousOn [Nontrivial E] (a : ℝ)
    {u : DomainH1 (TauCeti.normalHalfSpace (E := E) a)}
    {f : WithLp 2 (ℝ × E) → ℝ} (hf : ContinuousOn f {x | a ≤ x.fst})
    (hu : TauCeti.W1p.value u =ᵐ[volume.restrict (TauCeti.normalHalfSpace (E := E) a)] f) :
    ∀ᵐ y : E ∂volume, (halfSpaceTraceFracL a u : E → ℝ) y = f (WithLp.toLp 2 (a, y)) := by
  simpa [PaperLib.RealFracSobolev.coe_apply] using
    TauCeti.W1p.halfSpaceTrace_apply_ae_of_continuousOn ENNReal.ofNat_ne_top a hf hu

/-- Pointwise a.e. compatibility between `hyperplaneTraceFracL` and continuous functions
(`TauCeti.W1p.hyperplaneTrace_apply_ae_of_continuous`). -/
theorem hyperplaneTraceFracL_apply_ae_of_continuous [Nontrivial E] (a : ℝ)
    {u : DomainH1 (⊤ : Opens (WithLp 2 (ℝ × E)))}
    {f : WithLp 2 (ℝ × E) → ℝ} (hf : Continuous f)
    (hu : TauCeti.W1p.value u =ᵐ[volume] f) :
    ∀ᵐ y : E ∂volume, (hyperplaneTraceFracL a u : E → ℝ) y = f (WithLp.toLp 2 (a, y)) := by
  have h1 := TauCeti.W1p.hyperplaneTrace_apply_ae_of_continuous (E := E) (p := 2)
    ENNReal.ofNat_ne_top a hf hu
  filter_upwards [h1] with y hy
  change (hyperplaneTraceFracL a u).toLp y = f (WithLp.toLp 2 (a, y))
  rw [hyperplaneTraceFracL_toLp]
  exact hy

/-- Vanishing of `halfSpaceTraceFracL` on zero-boundary functions in `DomainH1Zero`. -/
@[simp]
theorem halfSpaceTraceFracL_coe_domainH1Zero [Nontrivial E] (a : ℝ)
    (u : DomainH1Zero (TauCeti.normalHalfSpace (E := E) a)) :
    halfSpaceTraceFracL a (u : DomainH1 (TauCeti.normalHalfSpace (E := E) a)) = 0 := by
  apply PaperLib.RealFracSobolev.ext
  rw [halfSpaceTraceFracL_toLp, PaperLib.RealFracSobolev.toLp_zero]
  exact TauCeti.W1p.halfSpaceTrace_eq_zero_of_w1p0 ENNReal.ofNat_ne_top a u

end HalfSpaceTraceBridge

/-! ### Elliptic Weak Solution Fractional Regularity and Trace Stability Bridge -/

section EllipticRegularityBridge

/-- **Elliptic weak solution fractional regularity bridge**: for any coercive divergence-form
elliptic operator `data` on an open Euclidean domain `Ω ⊆ EuclideanSpace ℝ ι` (`0 < s < 1`,
`Nonempty ι`) and weak Dirichlet solution `u : DomainH1Zero Ω` of `data.bilinearForm u · = ℓ`,
the zero extension `uExt := domainH1ZeroToFrac hs₀.le hs₁.le u` belongs to
`PaperLib.RealFracSobolev (EuclideanSpace ℝ ι) s` and satisfies explicit `H^s` and Gagliardo
a priori bounds in terms of `‖ℓ‖ / C`. -/
theorem ellipticWeakSolution_fractional_regularity_bridge
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Ω : Opens (EuclideanSpace ℝ ι)} {data : DivergenceEllipticOperator Ω}
    {C : ℝ} (hC : 0 < C)
    (hlower : ∀ v : DomainH1Zero Ω, C * ‖v‖ ^ 2 ≤ data.bilinearForm v v)
    {ℓ : StrongDual ℝ (DomainH1Zero Ω)} {u : DomainH1Zero Ω}
    (hu : IsDirichletWeakSolution data ℓ u)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    let uExt := domainH1ZeroToFrac hs₀.le hs₁.le u
    ((uExt.toLp : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ ι))]
        TauCeti.W1p.value (u : DomainH1 Ω)) ∧
      (∀ᵐ x ∂volume, x ∉ (Ω : Set (EuclideanSpace ℝ ι)) → uExt.toLp x = 0) ∧
      ‖uExt‖ ≤ Real.sqrt 2 * (‖ℓ‖ / C) ∧
      FractionalSobolev.gagliardoSeminormSq s uExt ≤
        FractionalSobolev.gagliardoConstReal (EuclideanSpace ℝ ι) s * (‖ℓ‖ / C) ^ 2 := by
  intro uExt
  have hn : ‖u‖ ≤ ‖ℓ‖ / C := norm_le_of_isDirichletWeakSolution hC hlower hu
  obtain ⟨_, hnorm_le⟩ :=
    h1Domain_embeds_fractionalSobolev (E := EuclideanSpace ℝ ι) (Ω := Ω) hs₀ hs₁
  obtain ⟨hu_norm, _, _, hu_gag⟩ := hnorm_le u
  have hsq : domainH1NormSq Ω (TauCeti.W1p.value (u : DomainH1 Ω)) ≤ (‖ℓ‖ / C) ^ 2 := by
    rw [domainH1NormSq_value (u : DomainH1 Ω)]
    exact pow_le_pow_left₀ (norm_nonneg u) hn 2
  refine ⟨domainH1ZeroToFrac_toLp_ae_on hs₀.le hs₁.le u,
    domainH1ZeroToFrac_toLp_ae_compl hs₀.le hs₁.le u,
    hu_norm.trans (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg 2)), ?_⟩
  exact hu_gag.trans (mul_le_mul_of_nonneg_left hsq
    (FractionalSobolev.gagliardoConstReal_nonneg (E := EuclideanSpace ℝ ι) s))

/-- **Divergence-form forcing fractional Gagliardo stability**: if `u ∈ H¹₀(Ω)` solves
`data.bilinearForm u · = f - div F` with coercivity `C > 0`, then its zero extension
`domainH1ZeroToFrac hs₀.le hs₁.le u` satisfies
`gagliardoSeminormSq s uExt ≤ gagliardoConstReal (EuclideanSpace ℝ ι) s * ((‖f‖ + ‖F‖) / C)^2`. -/
theorem ellipticWeakSolution_divergence_gagliardo_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Ω : Opens (EuclideanSpace ℝ ι)} {data : DivergenceEllipticOperator Ω}
    {C : ℝ} (hC : 0 < C)
    (hlower : ∀ v : DomainH1Zero Ω, C * ‖v‖ ^ 2 ≤ data.bilinearForm v v)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))}
    {F : Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))}
    {u : DomainH1Zero Ω} (hu : IsDirichletWeakSolution data (divergenceForcing Ω f F) u)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    FractionalSobolev.gagliardoSeminormSq s (domainH1ZeroToFrac hs₀.le hs₁.le u) ≤
      FractionalSobolev.gagliardoConstReal (EuclideanSpace ℝ ι) s * ((‖f‖ + ‖F‖) / C) ^ 2 := by
  have hbase := (ellipticWeakSolution_fractional_regularity_bridge hC hlower hu hs₀ hs₁).2.2.2
  have hf_le : ‖divergenceForcing Ω f F‖ / C ≤ (‖f‖ + ‖F‖) / C :=
    div_le_div_of_nonneg_right (norm_divergenceForcing_le Ω f F) hC.le
  have hsq : (‖divergenceForcing Ω f F‖ / C) ^ 2 ≤ ((‖f‖ + ‖F‖) / C) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hC.le) hf_le 2
  exact hbase.trans (mul_le_mul_of_nonneg_left hsq
    (FractionalSobolev.gagliardoConstReal_nonneg (E := EuclideanSpace ℝ ι) s))

/-- **Half-space variational elliptic `H^{1/2}` boundary trace stability**: if
`B : DomainH1 (normalHalfSpace a) →L[ℝ] StrongDual ℝ (DomainH1 (normalHalfSpace a))` is a
coercive bilinear form with coercivity `C > 0` and `u : DomainH1 (normalHalfSpace a)` solves
`∀ v, B u v = ℓ v`, then the boundary trace `halfSpaceTraceFracL a u` lies in
`PaperLib.RealFracSobolev E (1 / 2)` with explicit `H^{1/2}` Gagliardo and Hilbert norm bounds in
terms of `‖ℓ‖ / C`. -/
theorem ellipticVariationalH1_halfSpaceTrace_hHalf_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {a C : ℝ} (hC : 0 < C)
    (B : DomainH1 (TauCeti.normalHalfSpace (E := E) a) →L[ℝ]
      StrongDual ℝ (DomainH1 (TauCeti.normalHalfSpace (E := E) a)))
    (hlower : ∀ v : DomainH1 (TauCeti.normalHalfSpace (E := E) a), C * ‖v‖ ^ 2 ≤ B v v)
    {ℓ : StrongDual ℝ (DomainH1 (TauCeti.normalHalfSpace (E := E) a))}
    {u : DomainH1 (TauCeti.normalHalfSpace (E := E) a)} (hu : ∀ v, B u v = ℓ v) :
    FractionalSobolev.gagliardoSeminormSq (1 / 2) (halfSpaceTraceFracL a u) ≤
        TauCeti.halfSpaceTraceConst E * (‖ℓ‖ / C) ^ 2 ∧
      ‖halfSpaceTraceFracL a u‖ ^ 2 ≤
        (1 + (FractionalSobolev.gagliardoConstReal E (1 / 2))⁻¹ *
          TauCeti.halfSpaceTraceConst E) * (‖ℓ‖ / C) ^ 2 := by
  have hc_pos : 0 < FractionalSobolev.gagliardoConstReal E (1 / 2) :=
    FractionalSobolev.gagliardoConstReal_pos (by norm_num) (by norm_num)
  have hC_pos : 0 < TauCeti.halfSpaceTraceConst E := TauCeti.halfSpaceTraceConst_pos (E := E)
  have hK_nn : 0 ≤ 1 + (FractionalSobolev.gagliardoConstReal E (1 / 2))⁻¹ *
      TauCeti.halfSpaceTraceConst E :=
    add_nonneg zero_le_one (mul_nonneg (inv_nonneg.mpr hc_pos.le) hC_pos.le)
  have hu_le : ‖u‖ ≤ ‖ℓ‖ / C := by
    have hkey : C * ‖u‖ ^ 2 ≤ ‖ℓ‖ * ‖u‖ :=
      ((hlower u).trans_eq (hu u)).trans ((le_abs_self _).trans (by
        simpa [Real.norm_eq_abs] using ℓ.le_opNorm u))
    rcases eq_or_lt_of_le (norm_nonneg u) with hz | hpos
    · rw [← hz]; exact div_nonneg (norm_nonneg ℓ) hC.le
    · rw [le_div_iff₀ hC]; nlinarith
  have hu_sq : ‖u‖ ^ 2 ≤ (‖ℓ‖ / C) ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu_le 2
  have hdir_le : dirichletEnergyOn (TauCeti.normalHalfSpace (E := E) a) (TauCeti.W1p.value u) ≤
      ‖u‖ ^ 2 := by
    rw [dirichletEnergyOn_value]
    exact pow_le_pow_left₀ (norm_nonneg _) (TauCeti.W1p.norm_gradient_le u) 2
  obtain ⟨_, hgag, hnorm⟩ := trace_hHalf_bounded_from_h1 a u
  refine ⟨hgag.trans (mul_le_mul_of_nonneg_left (hdir_le.trans hu_sq) hC_pos.le),
    hnorm.trans (mul_le_mul_of_nonneg_left hu_sq hK_nn)⟩

end EllipticRegularityBridge

/-! ### Non-Vacuity Witness -/

section Witness

private theorem gagliardoSeminormSq_pos_of_norm_toLp_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {u : PaperLib.RealFracSobolev E s} (hl2 : 0 < ‖u.toLp‖) :
    0 < FractionalSobolev.gagliardoSeminormSq s u := by
  have hsemi_pos : 0 < u.fracSeminormSq := by
    by_contra hle; push Not at hle
    have hz : u.fracSeminormSq = 0 :=
      le_antisymm hle (PaperLib.RealFracSobolev.fracSeminormSq_nonneg u)
    have hwf0 : u.weightedFourier = 0 := by
      rw [PaperLib.RealFracSobolev.fracSeminormSq_eq_norm_sq] at hz
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
    have hF0 : u.fourierLp = 0 := by
      refine Lp.ext ?_
      have hzero_ae : ∀ᵐ ξ : E ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [PaperLib.RealFracSobolev.weightedFourier_ae hs₀.le u,
        hwf0 ▸ Lp.coeFn_zero ℂ 2 (volume : Measure E),
        Lp.coeFn_zero ℂ 2 (volume : Measure E), hzero_ae] with ξ h1 h2 h3 hξ
      rw [h2, Pi.zero_apply] at h1
      have hcoeff : ((2 * π * ‖ξ‖) ^ s : ℝ) ≠ 0 :=
        (Real.rpow_pos_of_pos (mul_pos (by positivity) (norm_pos_iff.mpr hξ)) s).ne'
      have hsmul : (((2 * π * ‖ξ‖) ^ s : ℝ) : ℂ) * u.fourierLp ξ = 0 := by
        simpa [Complex.real_smul] using h1.symm
      rw [h3, Pi.zero_apply]
      exact (mul_eq_zero.mp hsmul).resolve_left (Complex.ofReal_ne_zero.mpr hcoeff)
    have hlp0 : u.toLp = 0 := by
      have hnorm : ‖u.toLp‖ = ‖u.fourierLp‖ := by rw [PaperLib.RealFracSobolev.norm_fourierLp]
      rw [hF0, norm_zero] at hnorm
      exact norm_eq_zero.mp hnorm
    exact hl2.ne' (by simp [hlp0])
  rw [FractionalSobolev.gagliardoSeminormSq_eq_mul_fracSeminormSq hs₀ hs₁]
  exact mul_pos (FractionalSobolev.gagliardoConstReal_pos hs₀ hs₁) hsemi_pos

private theorem exists_halfSpace_trace_witness
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    ∃ u : DomainH1 (TauCeti.normalHalfSpace (E := E) 0),
      0 < ‖(halfSpaceTraceFracL 0 u).toLp‖ ∧
      0 < FractionalSobolev.gagliardoSeminormSq (1 / 2) (halfSpaceTraceFracL 0 u) := by
  let φ0 : ContDiffBump (0 : WithLp 2 (ℝ × E)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) :=
    ⟨φ0, φ0.contDiff, φ0.hasCompactSupport, fun _ _ ↦ trivial⟩
  let u : DomainH1 (TauCeti.normalHalfSpace (E := E) 0) :=
    TauCeti.W1p.restrictL (le_top : TauCeti.normalHalfSpace (E := E) 0 ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have hu_ae : TauCeti.W1p.value u =ᵐ[volume.restrict (TauCeti.normalHalfSpace (E := E) 0)]
      (φ : WithLp 2 (ℝ × E) → ℝ) := by
    have h1 := TauCeti.W1p.value_restrictL_ae
      (le_top : TauCeti.normalHalfSpace (E := E) 0 ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    have h2 : TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) =ᵐ[
          volume.restrict (TauCeti.normalHalfSpace (E := E) 0)] (φ : WithLp 2 (ℝ × E) → ℝ) :=
      (TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ).filter_mono
        (ae_mono (Measure.restrict_le_self (μ := (volume : Measure (WithLp 2 (ℝ × E))))
          (s := (TauCeti.normalHalfSpace (E := E) 0 : Set _))))
    exact h1.trans h2
  have htr_ae := halfSpaceTraceFracL_apply_ae_of_continuousOn 0 φ.continuous.continuousOn hu_ae
  let tr := halfSpaceTraceFracL 0 u
  have hl2_pos : 0 < ‖tr.toLp‖ := by
    by_contra hle; push Not at hle
    have hz : tr.toLp = 0 := norm_le_zero_iff.mp hle
    have hae0 : ∀ᵐ y : E ∂volume, (tr : E → ℝ) y = 0 := by
      filter_upwards [hz ▸ Lp.coeFn_zero ℝ 2 (volume : Measure E)] with y hy
      simpa [PaperLib.RealFracSobolev.coe_apply] using hy
    have hcont_tr : Continuous (fun y : E ↦ φ (WithLp.toLp 2 ((0 : ℝ), y))) :=
      φ.continuous.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
        (continuous_const.prodMk continuous_id))
    have hae_phi : (fun y : E ↦ φ (WithLp.toLp 2 ((0 : ℝ), y))) =ᵐ[volume] 0 := by
      filter_upwards [htr_ae, hae0] with y h1 h2
      exact h1.symm.trans h2
    have hzero_fun : (fun y : E ↦ φ (WithLp.toLp 2 ((0 : ℝ), y))) = 0 :=
      Measure.eq_of_ae_eq hae_phi hcont_tr continuous_const
    have h0 : φ (WithLp.toLp 2 ((0 : ℝ), (0 : E))) = 0 := congrFun hzero_fun 0
    have h1 : φ (WithLp.toLp 2 ((0 : ℝ), (0 : E))) = 1 := by
      change φ0 (WithLp.toLp 2 ((0 : ℝ), (0 : E))) = 1
      have hzero_lp : WithLp.toLp 2 ((0 : ℝ), (0 : E)) = 0 := by
        apply (WithLp.equiv 2 (ℝ × E)).injective
        rfl
      rw [hzero_lp]
      exact φ0.one_of_mem_closedBall (mem_closedBall_self φ0.rIn_pos.le)
    linarith
  exact ⟨u, hl2_pos, gagliardoSeminormSq_pos_of_norm_toLp_pos (by norm_num) (by norm_num) hl2_pos⟩

/-- Concrete non-vacuity witness for the `H¹`–fractional–trace bridge:
1. On `WithLp 2 (ℝ × E)` with `[Nontrivial E]`, there exists `u ∈ DomainH1 (normalHalfSpace 0)`
   whose `H^{1/2}` trace `tr := halfSpaceTraceFracL 0 u` has strictly positive `L²` norm and
   strictly positive `gagliardoSeminormSq (1 / 2) tr`.
2. On the unit ball `Ω = B(0, 1) ⊆ E` and for any `0 < s < 1`, there exists `w ∈ DomainH1Zero Ω`
   whose fractional lift `domainH1ZeroToFrac` has strictly positive `L²` norm and strictly positive
   `gagliardoSeminormSq s`. -/
theorem exists_h1_fractional_trace_bridge_witness
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    (∃ u : DomainH1 (TauCeti.normalHalfSpace (E := E) 0),
        0 < ‖(halfSpaceTraceFracL 0 u).toLp‖ ∧
        0 < FractionalSobolev.gagliardoSeminormSq (1 / 2) (halfSpaceTraceFracL 0 u)) ∧
      (let Ω : Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
       ∃ w : DomainH1Zero Ω,
        0 < ‖(domainH1ZeroToFrac hs₀.le hs₁.le w).toLp‖ ∧
        0 < FractionalSobolev.gagliardoSeminormSq s (domainH1ZeroToFrac hs₀.le hs₁.le w)) := by
  refine ⟨exists_halfSpace_trace_witness, ?_⟩
  intro Ω
  have hΩne : (Ω : Set E).Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  obtain ⟨w, hw_ne⟩ := exists_nontrivial_domainH1Zero (E := E) hΩne
  have hl2_pos : 0 < ‖(domainH1ZeroToFrac hs₀.le hs₁.le w).toLp‖ := by
    rw [norm_toLp_domainH1ZeroToFrac]
    exact norm_pos_iff.mpr hw_ne
  exact ⟨w, hl2_pos, gagliardoSeminormSq_pos_of_norm_toLp_pos hs₀ hs₁ hl2_pos⟩

end Witness

end SobolevH1

end
end
