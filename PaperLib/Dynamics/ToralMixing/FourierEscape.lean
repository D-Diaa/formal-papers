module

public import PaperLib.Dynamics.Ergodic.MixingCriterion
public import PaperLib.Dynamics.ToralMixing.AnalyticSpace

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Correlations, Quantitative Mixing, and the Fourier Escape Lemma on the Unit Torus

This module develops quantitative mixing and the abstract Fourier escape lemma on the
$d$-dimensional unit torus `UnitAddTorus (Fin d) = (ℝ / ℤ)^d` equipped with its normalized
Haar/Lebesgue probability measure `volume`, building on and publicly re-exporting
`PaperLib.Dynamics.ToralMixing.AnalyticSpace`:

- The correlation function `UnitAddTorus.torusSingleCorrelation` / `UnitAddTorus.torusCorrelation`
  and its zero-mean reduction `UnitAddTorus.torusSingleCorrelation_eq_zeroMean`.
- Quantitative mixing predicates `UnitAddTorus.IsDoubleExpMixingWith`,
  `UnitAddTorus.IsDoubleExpMixing`, `UnitAddTorus.IsSharpDoubleExpMixingExponent`, and
  `UnitAddTorus.IsExpMixingAnalytic` (with `UnitAddTorus.IsExpMixingAnalytic.isStronglyMixing`).
- The Hilbert--Schmidt Koopman correlation bound
  `UnitAddTorus.torusSingleCorrelation_le_hilbertSchmidt`.
- The abstract Fourier escape lemma (`UnitAddTorus.torusSingleCorrelation_le_of_fourierGap`,
  `UnitAddTorus.torusCorrelation_le_of_fourierGap`).

## Main declarations

- `UnitAddTorus.torusSingleCorrelation`, `UnitAddTorus.torusCorrelation`,
  `UnitAddTorus.torusSingleCorrelation_eq_zeroMean`.
- `UnitAddTorus.IsDoubleExpMixingWith`, `UnitAddTorus.IsDoubleExpMixing`,
  `UnitAddTorus.IsSharpDoubleExpMixingExponent`, `UnitAddTorus.IsExpMixingAnalytic`,
  `UnitAddTorus.IsDoubleExpMixingWith.mono`, `UnitAddTorus.IsSharpDoubleExpMixingExponent.unique`,
  `UnitAddTorus.IsExpMixingAnalytic.isStronglyMixing`.
- `UnitAddTorus.summable_hilbertSchmidt_koopman`,
  `UnitAddTorus.torusSingleCorrelation_le_hilbertSchmidt`,
  `UnitAddTorus.torusSingleCorrelation_le_of_fourierGap`,
  `UnitAddTorus.torusCorrelation_le_of_fourierGap`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace UnitAddTorus

/-! ### 4. Correlations, Quantitative Mixing, and the Fourier Escape Lemma -/

section FourierEscape

variable {d : ℕ}

/-- Single-step correlation functional
$\left|\int_{\mathbb{T}^d} f(T z) \overline{g(z)}\, d\mu -
\left(\int f\, d\mu\right)\left(\int \overline{g}\, d\mu\right)\right|$. -/
def torusSingleCorrelation (T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d))
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) : ℝ :=
  ‖(∫ z, f (T z) * conj (g z) ∂(volume : Measure (UnitAddTorus (Fin d)))) -
    (∫ z, f z ∂(volume : Measure (UnitAddTorus (Fin d)))) *
      (∫ z, conj (g z) ∂(volume : Measure (UnitAddTorus (Fin d))))‖

/-- Definitional formula for `UnitAddTorus.torusSingleCorrelation`. -/
lemma torusSingleCorrelation_def (T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d))
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    torusSingleCorrelation T f g =
      ‖(∫ z, f (T z) * conj (g z) ∂(volume : Measure (UnitAddTorus (Fin d)))) -
        (∫ z, f z ∂(volume : Measure (UnitAddTorus (Fin d)))) *
          (∫ z, conj (g z) ∂(volume : Measure (UnitAddTorus (Fin d))))‖ :=
  rfl

/-- Nonnegativity of `UnitAddTorus.torusSingleCorrelation`. -/
lemma torusSingleCorrelation_nonneg (T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d))
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    0 ≤ torusSingleCorrelation T f g :=
  norm_nonneg _

/-- $n$-step correlation function $\mathcal{C}_{f, g}(n)$ for iterates $T^n$. -/
def torusCorrelation (T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d))
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) (n : ℕ) : ℝ :=
  torusSingleCorrelation (T^[n]) f g

/-- Definitional formula for `UnitAddTorus.torusCorrelation`. -/
lemma torusCorrelation_def (T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d))
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) (n : ℕ) :
    torusCorrelation T f g n = torusSingleCorrelation (T^[n]) f g :=
  rfl

/-- Subtracting the means of `f` and `g` preserves `torusSingleCorrelation` when `T` preserves
`volume`. -/
theorem torusSingleCorrelation_eq_zeroMean
    {T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)}
    (hT : MeasurePreserving T (volume : Measure (UnitAddTorus (Fin d))) volume)
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    torusSingleCorrelation T f g =
      torusSingleCorrelation T
        (f - mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) 0 • mFourierLpVol (d := Fin d) 0)
        (g - mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) 0 • mFourierLpVol (d := Fin d) 0) := by
  have hprob : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) :=
    isProbabilityMeasure_volume
  set c : ℂ := mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) 0
  set e : ℂ := mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) 0
  set oneLp : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := mFourierLpVol 0
  set f₀ := f - c • oneLp
  set g₀ := g - e • oneLp
  have hf_int : Integrable (f : UnitAddTorus (Fin d) → ℂ) volume :=
    (Lp.memLp f).integrable one_le_two
  have hg_int : Integrable (g : UnitAddTorus (Fin d) → ℂ) volume :=
    (Lp.memLp g).integrable one_le_two
  have hgc_int : Integrable (fun z ↦ conj ((g : UnitAddTorus (Fin d) → ℂ) z)) volume := by
    simpa only [Pi.star_def, RCLike.star_def] using (Lp.memLp g).star.integrable one_le_two
  have hfT_mem : MemLp (fun z ↦ (f : UnitAddTorus (Fin d) → ℂ) (T z)) 2 volume :=
    (Lp.memLp f).comp_measurePreserving hT
  have hfg_int : Integrable (fun z ↦ f (T z) * conj (g z)) volume := by
    change Integrable ((fun z ↦ (f : UnitAddTorus (Fin d) → ℂ) (T z)) *
      fun z ↦ conj ((g : UnitAddTorus (Fin d) → ℂ) z)) volume
    exact hfT_mem.integrable_mul (by
      simpa only [Pi.star_def, RCLike.star_def] using (Lp.memLp g).star)
  have hfT_int : Integrable (fun z ↦ (f : UnitAddTorus (Fin d) → ℂ) (T z)) volume :=
    hfT_mem.integrable one_le_two
  have hc_eq : c = ∫ z, f z ∂volume := mFourierCoeff_zero_eq_integral _
  have he_eq : e = ∫ z, g z ∂volume := mFourierCoeff_zero_eq_integral _
  have hec_eq : conj e = ∫ z, conj (g z) ∂volume := by
    rw [he_eq, integral_conj]
  have hf₀_ae : (f₀ : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] fun z ↦ f z - c := by
    filter_upwards [Lp.coeFn_sub f (c • oneLp), Lp.coeFn_smul c oneLp,
      coeFn_mFourierLpVol (d := Fin d) 0] with z h1 h2 h3
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, mFourier_zero, ContinuousMap.one_apply,
      smul_eq_mul, mul_one]
  have hg₀_ae : (g₀ : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] fun z ↦ g z - e := by
    filter_upwards [Lp.coeFn_sub g (e • oneLp), Lp.coeFn_smul e oneLp,
      coeFn_mFourierLpVol (d := Fin d) 0] with z h1 h2 h3
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, mFourier_zero, ContinuousMap.one_apply,
      smul_eq_mul, mul_one]
  have hf₀_int : ∫ z, f₀ z ∂volume = 0 := by
    rw [integral_congr_ae hf₀_ae, integral_sub hf_int (integrable_const c), integral_const,
      probReal_univ, one_smul, hc_eq, sub_self]
  have hf₀T_ae : (fun z ↦ f₀ (T z)) =ᵐ[volume] fun z ↦ f (T z) - c :=
    hT.quasiMeasurePreserving.ae_eq_comp hf₀_ae
  have hprod_ae : (fun z ↦ f₀ (T z) * conj (g₀ z)) =ᵐ[volume]
      fun z ↦ ((f (T z) * conj (g z) - conj e * f (T z)) - c * conj (g z)) + c * conj e := by
    filter_upwards [hf₀T_ae, hg₀_ae] with z h1 h2
    rw [h1, h2, map_sub]
    ring
  have hfT_int_eq : (∫ z, (f : UnitAddTorus (Fin d) → ℂ) (T z) ∂volume) = ∫ z, f z ∂volume := by
    have hmap : AEStronglyMeasurable (f : UnitAddTorus (Fin d) → ℂ) (Measure.map T volume) :=
      hT.map_eq.symm ▸ Lp.aestronglyMeasurable f
    have h := integral_map hT.aemeasurable hmap
    rw [hT.map_eq] at h
    exact h.symm
  have h1 : Integrable (fun z ↦ f (T z) * conj (g z) - conj e * f (T z)) volume :=
    hfg_int.sub (hfT_int.const_mul (conj e))
  have h2 : Integrable (fun z ↦ (f (T z) * conj (g z) - conj e * f (T z)) - c * conj (g z))
      volume :=
    h1.sub (hgc_int.const_mul c)
  have hprod_int : ∫ z, f₀ (T z) * conj (g₀ z) ∂volume =
      (∫ z, f (T z) * conj (g z) ∂volume) - c * conj e := by
    rw [integral_congr_ae hprod_ae, integral_add h2 (integrable_const (c * conj e)),
      integral_sub h1 (hgc_int.const_mul c), integral_sub hfg_int (hfT_int.const_mul (conj e)),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
      hfT_int_eq, ← hc_eq, ← hec_eq]
    ring
  simp only [torusSingleCorrelation_def]
  change ‖(∫ z, f (T z) * conj (g z) ∂volume) - (∫ z, f z ∂volume) * (∫ z, conj (g z) ∂volume)‖ =
    ‖(∫ z, f₀ (T z) * conj (g₀ z) ∂volume) - (∫ z, f₀ z ∂volume) * (∫ z, conj (g₀ z) ∂volume)‖
  rw [hf₀_int, zero_mul, sub_zero, hprod_int, hc_eq, hec_eq]

/-- For zero-mean `f`, `torusSingleCorrelation T f g = ‖∫ f(T z) * conj (g z)‖`. -/
lemma torusSingleCorrelation_of_isZeroMean {T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)}
    {f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))} (hf : IsZeroMean f)
    (g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    torusSingleCorrelation T f g =
      ‖∫ z, f (T z) * conj (g z) ∂(volume : Measure (UnitAddTorus (Fin d)))‖ := by
  rw [torusSingleCorrelation_def, (isZeroMean_iff_integral_eq_zero f).mp hf, zero_mul, sub_zero]

/-- **Mixing at a double exponential rate with exponent $\gamma > 0$** on $\mathcal{H}_\theta$. -/
def IsDoubleExpMixingWith (T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)) (γ : ℝ) : Prop :=
  0 < γ ∧ ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∃ β > 0,
    ∀ (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))),
      IsInAnalyticSpace θ f → IsInAnalyticSpace θ g → ∀ n : ℕ,
        torusCorrelation T f g n ≤
          C * Real.exp (-β * Real.exp (γ * (n : ℝ))) * analyticNorm θ f * analyticNorm θ g

/-- Definitional formula for `UnitAddTorus.IsDoubleExpMixingWith`. -/
lemma isDoubleExpMixingWith_def (T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)) (γ : ℝ) :
    IsDoubleExpMixingWith T γ =
      (0 < γ ∧ ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∃ β > 0,
        ∀ (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))),
          IsInAnalyticSpace θ f → IsInAnalyticSpace θ g → ∀ n : ℕ,
            torusCorrelation T f g n ≤
              C * Real.exp (-β * Real.exp (γ * (n : ℝ))) *
                analyticNorm θ f * analyticNorm θ g) :=
  rfl

/-- Logical characterization of `UnitAddTorus.IsDoubleExpMixingWith`. -/
@[simp, grind =]
lemma isDoubleExpMixingWith_iff (T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)) (γ : ℝ) :
    IsDoubleExpMixingWith T γ ↔
      0 < γ ∧ ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∃ β > 0,
        ∀ (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))),
          IsInAnalyticSpace θ f → IsInAnalyticSpace θ g → ∀ n : ℕ,
            torusCorrelation T f g n ≤
              C * Real.exp (-β * Real.exp (γ * (n : ℝ))) *
                analyticNorm θ f * analyticNorm θ g :=
  Iff.rfl

/-- **Mixing at a double exponential rate** (for some exponent $\gamma > 0$). -/
def IsDoubleExpMixing (T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)) : Prop :=
  ∃ γ > 0, IsDoubleExpMixingWith T γ

/-- Logical characterization of `UnitAddTorus.IsDoubleExpMixing`. -/
@[simp, grind =]
lemma isDoubleExpMixing_iff (T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)) :
    IsDoubleExpMixing T ↔ ∃ γ > 0, IsDoubleExpMixingWith T γ :=
  Iff.rfl

/-- **Sharp double exponential mixing exponent**: `T` is double exponentially mixing with exponent
`γ`, and with no strictly larger exponent `γ' > γ`. -/
def IsSharpDoubleExpMixingExponent (T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d))
    (γ : ℝ) : Prop :=
  IsDoubleExpMixingWith T γ ∧ ∀ γ' > γ, ¬ IsDoubleExpMixingWith T γ'

/-- Logical characterization of `UnitAddTorus.IsSharpDoubleExpMixingExponent`. -/
@[simp, grind =]
lemma isSharpDoubleExpMixingExponent_iff (T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d))
    (γ : ℝ) :
    IsSharpDoubleExpMixingExponent T γ ↔
      IsDoubleExpMixingWith T γ ∧ ∀ γ' > γ, ¬ IsDoubleExpMixingWith T γ' :=
  Iff.rfl

/-- **Exponential mixing on every analytic space $\mathcal{H}_\theta$ (`0 < θ < 1`)**. -/
def IsExpMixingAnalytic (T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)) : Prop :=
  ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∃ β > 0,
    ∀ (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))),
      IsInAnalyticSpace θ f → IsInAnalyticSpace θ g → ∀ n : ℕ,
        torusCorrelation T f g n ≤
          C * Real.exp (-β * (n : ℝ)) * analyticNorm θ f * analyticNorm θ g

/-- Logical characterization of `UnitAddTorus.IsExpMixingAnalytic`. -/
@[simp, grind =]
lemma isExpMixingAnalytic_iff (T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)) :
    IsExpMixingAnalytic T ↔
      ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∃ β > 0,
        ∀ (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))),
          IsInAnalyticSpace θ f → IsInAnalyticSpace θ g → ∀ n : ℕ,
            torusCorrelation T f g n ≤
              C * Real.exp (-β * (n : ℝ)) * analyticNorm θ f * analyticNorm θ g :=
  Iff.rfl

/-- Monotonicity of double exponential mixing in the exponent: if `0 < γ' ≤ γ`, then
`IsDoubleExpMixingWith T γ → IsDoubleExpMixingWith T γ'`. -/
theorem IsDoubleExpMixingWith.mono {T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)}
    {γ γ' : ℝ} (h : IsDoubleExpMixingWith T γ) (hγ' : 0 < γ') (hle : γ' ≤ γ) :
    IsDoubleExpMixingWith T γ' := by
  rcases h with ⟨_, θ, hθ, C, hC, β, hβ, hbound⟩
  refine ⟨hγ', θ, hθ, C, hC, β, hβ, fun f g hf hg n ↦ ?_⟩
  refine (hbound f g hf hg n).trans ?_
  have hexp : Real.exp (γ' * (n : ℝ)) ≤ Real.exp (γ * (n : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n))
  have hneg : -β * Real.exp (γ * (n : ℝ)) ≤ -β * Real.exp (γ' * (n : ℝ)) := by nlinarith
  have hce : Real.exp (-β * Real.exp (γ * (n : ℝ))) ≤
      Real.exp (-β * Real.exp (γ' * (n : ℝ))) := Real.exp_le_exp.mpr hneg
  have hnn : 0 ≤ analyticNorm θ f * analyticNorm θ g :=
    mul_nonneg (analyticNorm_nonneg θ f) (analyticNorm_nonneg θ g)
  have h1 : C * Real.exp (-β * Real.exp (γ * (n : ℝ))) ≤
      C * Real.exp (-β * Real.exp (γ' * (n : ℝ))) :=
    mul_le_mul_of_nonneg_left hce hC.le
  calc
    C * Real.exp (-β * Real.exp (γ * (n : ℝ))) * analyticNorm θ f * analyticNorm θ g
        = C * Real.exp (-β * Real.exp (γ * (n : ℝ))) * (analyticNorm θ f * analyticNorm θ g) := by
          ring
    _ ≤ C * Real.exp (-β * Real.exp (γ' * (n : ℝ))) * (analyticNorm θ f * analyticNorm θ g) :=
        mul_le_mul_of_nonneg_right h1 hnn
    _ = C * Real.exp (-β * Real.exp (γ' * (n : ℝ))) * analyticNorm θ f * analyticNorm θ g := by
        ring

/-- Uniqueness of a sharp double exponential mixing exponent. -/
theorem IsSharpDoubleExpMixingExponent.unique {T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)}
    {γ₁ γ₂ : ℝ} (h₁ : IsSharpDoubleExpMixingExponent T γ₁)
    (h₂ : IsSharpDoubleExpMixingExponent T γ₂) : γ₁ = γ₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h₁.2 γ₂ hlt h₂.1
  · exact h₂.2 γ₁ hgt h₁.1

/-- Exponential mixing on analytic spaces implies strong mixing on
`(UnitAddTorus (Fin d), volume)`. -/
theorem IsExpMixingAnalytic.isStronglyMixing {T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)}
    (hT : MeasurePreserving T (volume : Measure (UnitAddTorus (Fin d))) volume)
    (hexp : IsExpMixingAnalytic T) :
    IsStronglyMixing T (volume : Measure (UnitAddTorus (Fin d))) := by
  have hprob : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) :=
    isProbabilityMeasure_volume
  have hspan_top : (Submodule.span ℂ
      (Set.range (fun k : Fin d → ℤ ↦ mFourierLpVol (d := Fin d) k))).topologicalClosure = ⊤ := by
    simpa only [mFourierLpVol_def, Submodule.map_span, ContinuousLinearMap.coe_coe,
      ← Set.range_comp, Function.comp_def] using
      (ContinuousMap.toLp_denseRange (p := (2 : ℝ≥0∞)) ℂ
        (volume : Measure (UnitAddTorus (Fin d))) ℂ
        ENNReal.ofNat_ne_top).topologicalClosure_map_submodule
        (span_mFourier_closure_eq_top (d := Fin d))
  rw [hT.isStronglyMixing_prob_iff_span_tendsto_inner (𝕜 := ℂ) hspan_top]
  obtain ⟨C, hC, β, hβ, hbound⟩ := hexp (1 / 2) ⟨by norm_num, by norm_num⟩
  rintro _ ⟨k, rfl⟩ _ ⟨j, rfl⟩
  let u := mFourierLpVol (d := Fin d) k
  let v := mFourierLpVol (d := Fin d) j
  have hnorm_eq (n : ℕ) :
      ‖⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_ℂ -
        conj (∫ z, u z ∂volume) * ∫ z, v z ∂volume‖ =
        torusCorrelation T u v n := by
    have hinner : ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_ℂ =
        conj (∫ z, u (T^[n] z) * conj (v z) ∂volume) := by
      rw [L2.inner_def, Lp.compMeasurePreserving_iterate hT n, ← integral_conj]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_compMeasurePreserving u (hT.iterate n)] with z hz
      simp only [RCLike.inner_apply, hz, Function.comp_apply, map_mul, starRingEnd_self_apply,
        mul_comm]
    have hconj_v : conj (∫ z, conj (v z) ∂volume) = ∫ z, v z ∂volume := by
      rw [← integral_conj]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ starRingEnd_self_apply _)
    have hconj_int : conj (∫ z, u z ∂volume) * ∫ z, v z ∂volume =
        conj ((∫ z, u z ∂volume) * ∫ z, conj (v z) ∂volume) := by
      rw [map_mul, hconj_v]
    rw [hinner, hconj_int, ← map_sub, RCLike.norm_conj, torusCorrelation_def,
      torusSingleCorrelation_def]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htend : Tendsto (fun n : ℕ ↦
      C * Real.exp (-β * (n : ℝ)) * analyticNorm (1 / 2) u * analyticNorm (1 / 2) v)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-β * (n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ)).congr
          fun _ ↦ rfl)
    have h2 := ((h1.const_mul C).mul_const (analyticNorm (1 / 2) u)).mul_const
      (analyticNorm (1 / 2) v)
    simpa using h2
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, hnorm_eq n]
  have hle := hbound u v (isInAnalyticSpace_mFourierLp (1 / 2) k)
    (isInAnalyticSpace_mFourierLp (1 / 2) j) n
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
    have := analyticNorm_nonneg (1 / 2) u
    have := analyticNorm_nonneg (1 / 2) v
    positivity)] at hlt
  exact hle.trans_lt hlt

private lemma hasSum_mFourierCoeff_comp_of_isInAnalyticSpace
    {T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)}
    (hT : MeasurePreserving T (volume : Measure (UnitAddTorus (Fin d))) volume)
    {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    {f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))} (hf : IsInAnalyticSpace θ f)
    (j : Fin d → ℤ) :
    HasSum (fun k : Fin d → ℤ ↦
      mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k *
        mFourierCoeff (fun z ↦ mFourier k (T z)) j)
      (mFourierCoeff (fun z ↦ (f : UnitAddTorus (Fin d) → ℂ) (T z)) j) := by
  have hprob : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) :=
    isProbabilityMeasure_volume
  have hsum_f : Summable (fun k : Fin d → ℤ ↦ ‖mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k‖) :=
    summable_mFourierCoeff_of_isInAnalyticSpace h0 h1 hf
  let g_cont : C(UnitAddTorus (Fin d), ℂ) :=
    ⟨fun z ↦ ∑' k : Fin d → ℤ, mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k * mFourier k z, by
      refine continuous_tsum (fun k ↦ by fun_prop) hsum_f fun k z ↦ ?_
      rw [norm_mul, norm_mFourier_apply, mul_one]⟩
  have hg_coeff (k : Fin d → ℤ) :
      mFourierCoeff (g_cont : UnitAddTorus (Fin d) → ℂ) k =
        mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k := by
    simpa only [g_cont, ContinuousMap.coe_mk, smul_eq_mul] using
      TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier hsum_f k
  have hf_eq_g : (f : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] g_cont := by
    have hLp : f = ContinuousMap.toLp (E := ℂ) 2
        (volume : Measure (UnitAddTorus (Fin d))) ℂ g_cont := by
      apply mFourierReprVol.injective
      ext k
      rw [mFourierReprVol_apply, mFourierReprVol_apply]
      have hcoe : mFourierCoeff ((ContinuousMap.toLp (E := ℂ) 2
          (volume : Measure (UnitAddTorus (Fin d))) ℂ g_cont :
          Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) : UnitAddTorus (Fin d) → ℂ) k =
          mFourierCoeff g_cont k := by
        rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
          TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
        exact integral_congr_ae (ae_eq_rfl.smul (ContinuousMap.coeFn_toLp volume g_cont))
      rw [hcoe, hg_coeff k]
    exact (by rw [hLp] : (f : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] _).trans
      (ContinuousMap.coeFn_toLp volume g_cont)
  have hfT_eq : (fun z ↦ (f : UnitAddTorus (Fin d) → ℂ) (T z)) =ᵐ[volume]
      fun z ↦ g_cont (T z) :=
    hT.quasiMeasurePreserving.ae_eq_comp hf_eq_g
  have hcoeff_eq :
      mFourierCoeff (fun z ↦ (f : UnitAddTorus (Fin d) → ℂ) (T z)) j =
        ∫ z, ∑' k : Fin d → ℤ,
          mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k *
            (mFourier (-j) z * mFourier k (T z)) ∂volume := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    refine integral_congr_ae ?_
    filter_upwards [hfT_eq] with z hz
    rw [hz, smul_eq_mul]
    dsimp [g_cont]
    have hsz : Summable (fun k : Fin d → ℤ ↦
        mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k * mFourier k (T z)) :=
      Summable.of_norm (by simpa [norm_mul, norm_mFourier_apply] using hsum_f)
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    ring
  have hint_k (k : Fin d → ℤ) : Integrable (fun z ↦
      mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k *
        (mFourier (-j) z * mFourier k (T z))) volume := by
    have hmeas : AEStronglyMeasurable (fun z ↦
        mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k *
          (mFourier (-j) z * mFourier k (T z))) volume :=
      aestronglyMeasurable_const.mul
        ((mFourier (-j)).continuous.aestronglyMeasurable.mul
          ((mFourier k).continuous.measurable.comp hT.measurable).aestronglyMeasurable)
    refine Integrable.of_bound hmeas ‖mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k‖
      (Eventually.of_forall fun z ↦ ?_)
    rw [norm_mul, norm_mul, norm_mFourier_apply, norm_mFourier_apply, mul_one, mul_one]
  have hnorm_k (k : Fin d → ℤ) :
      ∫ z, ‖mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k *
        (mFourier (-j) z * mFourier k (T z))‖ ∂volume =
        ‖mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k‖ := by
    simp [norm_mFourier_apply, probReal_univ]
  have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm hint_k
    (by simpa only [hnorm_k] using hsum_f)
  rw [← hcoeff_eq] at hswap
  refine hswap.congr_fun fun k ↦ ?_
  rw [integral_const_mul]
  congr 1
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp only [smul_eq_mul]

/-- Bound `‖mFourierCoeff (fun z ↦ mFourier k (T z)) j‖ ≤ 1` for every map `T`. -/
lemma norm_mFourierCoeff_comp_mFourier_le_one
    (T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)) (k j : Fin d → ℤ) :
    ‖mFourierCoeff (fun z ↦ mFourier k (T z)) j‖ ≤ 1 := by
  refine TauCeti.UnitAddTorus.norm_mFourierCoeff_le (fun z ↦ ?_) j
  rw [norm_mFourier_apply]

/-- Summability of the Hilbert--Schmidt kernel for `0 < θ < 1`. -/
theorem summable_hilbertSchmidt_koopman (T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d))
    {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    Summable (fun p : {k : Fin d → ℤ // k ≠ 0} × {j : Fin d → ℤ // j ≠ 0} ↦
      (θ ^ (intL1Norm p.1.1 + intL1Norm p.2.1)) ^ 2 *
        ‖mFourierCoeff (fun z ↦ mFourier p.1.1 (T z)) p.2.1‖ ^ 2) := by
  have hη0 : 0 < θ ^ 2 := sq_pos_of_pos h0
  have hη1 : θ ^ 2 < 1 := by nlinarith
  have h1d : Summable (fun k : {k : Fin d → ℤ // k ≠ 0} ↦ (θ ^ 2) ^ intL1Norm k.1) :=
    (summable_pow_intL1Norm hη0 hη1).subtype _
  have hprod : Summable (fun p : {k : Fin d → ℤ // k ≠ 0} × {j : Fin d → ℤ // j ≠ 0} ↦
      (θ ^ 2) ^ intL1Norm p.1.1 * (θ ^ 2) ^ intL1Norm p.2.1) :=
    h1d.mul_of_nonneg h1d (fun _ ↦ pow_nonneg hη0.le _) (fun _ ↦ pow_nonneg hη0.le _)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) hprod
  have hpow : (θ ^ (intL1Norm p.1.1 + intL1Norm p.2.1)) ^ 2 =
      (θ ^ 2) ^ intL1Norm p.1.1 * (θ ^ 2) ^ intL1Norm p.2.1 := by
    rw [pow_add, mul_pow, ← pow_mul, ← pow_mul, mul_comm (intL1Norm p.1.1) 2,
      mul_comm (intL1Norm p.2.1) 2, pow_mul, pow_mul]
  rw [hpow]
  have hbd : ‖mFourierCoeff (fun z ↦ mFourier p.1.1 (T z)) p.2.1‖ ^ 2 ≤ 1 := by
    have := norm_mFourierCoeff_comp_mFourier_le_one T p.1.1 p.2.1
    nlinarith [norm_nonneg (mFourierCoeff (fun z ↦ mFourier p.1.1 (T z)) p.2.1)]
  exact mul_le_of_le_one_right (by positivity) hbd

private lemma summable_hilbertSchmidt_row
    (T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d))
    {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (j : {j : Fin d → ℤ // j ≠ 0}) :
    Summable (fun k : {k : Fin d → ℤ // k ≠ 0} ↦
      (θ ^ (intL1Norm k.1 + intL1Norm j.1)) ^ 2 *
        ‖mFourierCoeff (fun z ↦ mFourier k.1 (T z)) j.1‖ ^ 2) := by
  have hη0 : 0 < θ ^ 2 := sq_pos_of_pos h0
  have hη1 : θ ^ 2 < 1 := by nlinarith
  have hsub : Summable (fun k : {k : Fin d → ℤ // k ≠ 0} ↦ (θ ^ 2) ^ intL1Norm k.1) :=
    (summable_pow_intL1Norm hη0 hη1).subtype _
  have h1d : Summable (fun k : {k : Fin d → ℤ // k ≠ 0} ↦
      (θ ^ 2) ^ intL1Norm k.1 * (θ ^ 2) ^ intL1Norm j.1) :=
    hsub.mul_right ((θ ^ 2) ^ intL1Norm j.1)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) h1d
  have hpow : (θ ^ (intL1Norm k.1 + intL1Norm j.1)) ^ 2 =
      (θ ^ 2) ^ intL1Norm k.1 * (θ ^ 2) ^ intL1Norm j.1 := by
    rw [pow_add, mul_pow, ← pow_mul, ← pow_mul, mul_comm (intL1Norm k.1) 2,
      mul_comm (intL1Norm j.1) 2, pow_mul, pow_mul]
  rw [hpow]
  have hbd : ‖mFourierCoeff (fun z ↦ mFourier k.1 (T z)) j.1‖ ^ 2 ≤ 1 := by
    have := norm_mFourierCoeff_comp_mFourier_le_one T k.1 j.1
    nlinarith [norm_nonneg (mFourierCoeff (fun z ↦ mFourier k.1 (T z)) j.1)]
  exact mul_le_of_le_one_right (by positivity) hbd

private lemma hilbertSchmidt_row_bound
    {T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)}
    (hT : MeasurePreserving T (volume : Measure (UnitAddTorus (Fin d))) volume)
    {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    {f₀ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))}
    (hf₀_an : IsInAnalyticSpace θ f₀) (hf₀_zm : IsZeroMean f₀)
    (j : {j : Fin d → ℤ // j ≠ 0}) :
    ‖mFourierCoeff (fun z ↦ (f₀ : UnitAddTorus (Fin d) → ℂ) (T z)) j.1‖ ^ 2 *
        (θ ^ intL1Norm j.1) ^ 2 ≤
      (∑' k : {k : Fin d → ℤ // k ≠ 0},
        (θ ^ (intL1Norm k.1 + intL1Norm j.1)) ^ 2 *
          ‖mFourierCoeff (fun z ↦ mFourier k.1 (T z)) j.1‖ ^ 2) *
        analyticNormSq θ f₀ := by
  let K : {k : Fin d → ℤ // k ≠ 0} → ℝ := fun k ↦
    (θ ^ (intL1Norm k.1 + intL1Norm j.1)) ^ 2 *
      ‖mFourierCoeff (fun z ↦ mFourier k.1 (T z)) j.1‖ ^ 2
  have hK_sum : Summable K := summable_hilbertSchmidt_row T h0 h1 j
  have hhas := hasSum_mFourierCoeff_comp_of_isInAnalyticSpace hT h0 h1 hf₀_an j.1
  have hsum_full : Summable (fun k : Fin d → ℤ ↦
      ‖mFourierCoeff (f₀ : UnitAddTorus (Fin d) → ℂ) k *
        mFourierCoeff (fun z ↦ mFourier k (T z)) j.1‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (summable_mFourierCoeff_of_isInAnalyticSpace h0 h1 hf₀_an)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (norm_mFourierCoeff_comp_mFourier_le_one T k j.1)
  have htri : ‖mFourierCoeff (fun z ↦ (f₀ : UnitAddTorus (Fin d) → ℂ) (T z)) j.1‖ ≤
      ∑' k : {k : Fin d → ℤ // k ≠ 0},
        ‖mFourierCoeff (f₀ : UnitAddTorus (Fin d) → ℂ) k.1 *
          mFourierCoeff (fun z ↦ mFourier k.1 (T z)) j.1‖ := by
    have h1 : ‖mFourierCoeff (fun z ↦ (f₀ : UnitAddTorus (Fin d) → ℂ) (T z)) j.1‖ ≤
        ∑' k : Fin d → ℤ,
          ‖mFourierCoeff (f₀ : UnitAddTorus (Fin d) → ℂ) k *
            mFourierCoeff (fun z ↦ mFourier k (T z)) j.1‖ :=
      hhas.tsum_eq ▸ norm_tsum_le_tsum_norm hsum_full
    have h0term : ‖mFourierCoeff (f₀ : UnitAddTorus (Fin d) → ℂ) 0 *
        mFourierCoeff (fun z ↦ mFourier (0 : Fin d → ℤ) (T z)) j.1‖ = 0 := by
      rw [(isZeroMean_iff f₀).mp hf₀_zm, zero_mul, norm_zero]
    have hs := hsum_full.sum_add_tsum_subtype_compl ({0} : Finset (Fin d → ℤ))
    rw [Finset.sum_singleton, h0term, zero_add] at hs
    let e : {k : Fin d → ℤ // k ∉ ({0} : Finset (Fin d → ℤ))} ≃ {k : Fin d → ℤ // k ≠ 0} :=
      Equiv.subtypeEquivRight fun _ ↦ Finset.notMem_singleton
    have hts : (∑' x : {k : Fin d → ℤ // k ∉ ({0} : Finset (Fin d → ℤ))},
        ‖mFourierCoeff (f₀ : UnitAddTorus (Fin d) → ℂ) x.1 *
          mFourierCoeff (fun z ↦ mFourier x.1 (T z)) j.1‖) =
        ∑' k : {k : Fin d → ℤ // k ≠ 0},
          ‖mFourierCoeff (f₀ : UnitAddTorus (Fin d) → ℂ) k.1 *
            mFourierCoeff (fun z ↦ mFourier k.1 (T z)) j.1‖ :=
      e.tsum_eq (fun k : {k : Fin d → ℤ // k ≠ 0} ↦
        ‖mFourierCoeff (f₀ : UnitAddTorus (Fin d) → ℂ) k.1 *
          mFourierCoeff (fun z ↦ mFourier k.1 (T z)) j.1‖)
    exact h1.trans_eq (hs.symm.trans hts)
  let a : {k : Fin d → ℤ // k ≠ 0} → ℝ := fun k ↦
    θ ^ (intL1Norm k.1 + intL1Norm j.1) * ‖mFourierCoeff (fun z ↦ mFourier k.1 (T z)) j.1‖
  let b : {k : Fin d → ℤ // k ≠ 0} → ℝ := fun k ↦
    ‖mFourierCoeff (f₀ : UnitAddTorus (Fin d) → ℂ) k.1‖ * θ⁻¹ ^ intL1Norm k.1
  have hnorm_u : ‖mFourierCoeff (fun z ↦ (f₀ : UnitAddTorus (Fin d) → ℂ) (T z)) j.1‖ *
      θ ^ intL1Norm j.1 ≤ ∑' k : {k : Fin d → ℤ // k ≠ 0}, a k * b k := by
    have hmul := mul_le_mul_of_nonneg_right htri (pow_nonneg h0.le (intL1Norm j.1))
    rw [← tsum_mul_right] at hmul
    refine hmul.trans_eq (tsum_congr fun k ↦ ?_)
    dsimp [a, b]
    rw [norm_mul, pow_add]
    have hcan : θ ^ intL1Norm k.1 * θ⁻¹ ^ intL1Norm k.1 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ h0.ne', one_pow]
    calc
      ‖mFourierCoeff (f₀ : UnitAddTorus (Fin d) → ℂ) k.1‖ *
          ‖mFourierCoeff (fun z ↦ mFourier k.1 (T z)) j.1‖ * θ ^ intL1Norm j.1
          = ‖mFourierCoeff (f₀ : UnitAddTorus (Fin d) → ℂ) k.1‖ *
              ‖mFourierCoeff (fun z ↦ mFourier k.1 (T z)) j.1‖ * θ ^ intL1Norm j.1 *
              (θ ^ intL1Norm k.1 * θ⁻¹ ^ intL1Norm k.1) := by rw [hcan, mul_one]
      _ = (θ ^ intL1Norm k.1 * θ ^ intL1Norm j.1 *
            ‖mFourierCoeff (fun z ↦ mFourier k.1 (T z)) j.1‖) *
          (‖mFourierCoeff (f₀ : UnitAddTorus (Fin d) → ℂ) k.1‖ * θ⁻¹ ^ intL1Norm k.1) := by ring
  have ha_sq : (fun k ↦ a k ^ 2) = K := funext fun k ↦ by dsimp [a, K]; ring
  have hb_sq : (fun k ↦ b k ^ 2) = fun k ↦
      ‖mFourierCoeff (f₀ : UnitAddTorus (Fin d) → ℂ) k.1‖ ^ 2 * (θ⁻¹ ^ intL1Norm k.1) ^ 2 :=
    funext fun k ↦ by dsimp [b]; ring
  have hb_sum : Summable (fun k : {k : Fin d → ℤ // k ≠ 0} ↦ b k ^ 2) := by
    rw [hb_sq]
    exact hf₀_an.subtype _
  have hcs := tsum_mul_le_sqrt_mul_sqrt
    (fun k ↦ by dsimp [a]; positivity) (fun k ↦ by dsimp [b]; positivity)
    (ha_sq ▸ hK_sum) hb_sum
  have hb_le : (∑' k : {k : Fin d → ℤ // k ≠ 0}, b k ^ 2) ≤ analyticNormSq θ f₀ := by
    rw [hb_sq, analyticNormSq_def]
    exact Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) (hf₀_an.subtype _) hf₀_an
  have hle_j : ‖mFourierCoeff (fun z ↦ (f₀ : UnitAddTorus (Fin d) → ℂ) (T z)) j.1‖ *
      θ ^ intL1Norm j.1 ≤ Real.sqrt (∑' k, K k) * Real.sqrt (analyticNormSq θ f₀) := by
    refine hnorm_u.trans (hcs.trans ?_)
    rw [ha_sq]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb_le) (Real.sqrt_nonneg _)
  have hsq_j := pow_le_pow_left₀ (by positivity) hle_j 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ by dsimp [K]; positivity),
    Real.sq_sqrt (analyticNormSq_nonneg θ f₀)] at hsq_j
  exact hsq_j

/-- **Hilbert--Schmidt Koopman correlation bound.** For any measure-preserving
$T : \mathbb{T}^d \to \mathbb{T}^d$, `0 < θ < 1`, and $f, g \in \mathcal{H}_\theta$,
the single-step correlation is bounded by the Hilbert--Schmidt norm of the Koopman operator
from $\mathcal{H}_\theta^0$ to $\mathcal{H}_{\theta^{-1}}^0$ times $\|f\|_\theta \|g\|_\theta$. -/
theorem torusSingleCorrelation_le_hilbertSchmidt
    {T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)}
    (hT : MeasurePreserving T (volume : Measure (UnitAddTorus (Fin d))) volume)
    {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    {f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))}
    (hf : IsInAnalyticSpace θ f) (hg : IsInAnalyticSpace θ g) :
    torusSingleCorrelation T f g ≤
      Real.sqrt (∑' p : {k : Fin d → ℤ // k ≠ 0} × {j : Fin d → ℤ // j ≠ 0},
        (θ ^ (intL1Norm p.1.1 + intL1Norm p.2.1)) ^ 2 *
          ‖mFourierCoeff (fun z ↦ mFourier p.1.1 (T z)) p.2.1‖ ^ 2) *
        analyticNorm θ f * analyticNorm θ g := by
  let f₀ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    f - mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) 0 • mFourierLpVol (d := Fin d) 0
  let g₀ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    g - mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) 0 • mFourierLpVol (d := Fin d) 0
  have hf₀_an : IsInAnalyticSpace θ f₀ := isInAnalyticSpace_center hf
  have hg₀_an : IsInAnalyticSpace θ g₀ := isInAnalyticSpace_center hg
  have hf₀_zm : IsZeroMean f₀ := isZeroMean_center f
  have hf₀_le : analyticNorm θ f₀ ≤ analyticNorm θ f := analyticNorm_center_le hf
  have hg₀_le : analyticNorm θ g₀ ≤ analyticNorm θ g := analyticNorm_center_le hg
  let Lf₀ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    Lp.compMeasurePreserving T hT f₀
  let u : (Fin d → ℤ) → ℂ := mFourierCoeff (Lf₀ : UnitAddTorus (Fin d) → ℂ)
  have hu_eq (j : Fin d → ℤ) :
      u j = mFourierCoeff (fun z ↦ (f₀ : UnitAddTorus (Fin d) → ℂ) (T z)) j := by
    dsimp [u]
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving f₀ hT] with z hz
    rw [hz, Function.comp_apply]
  have hcorr_eq : torusSingleCorrelation T f g = ‖hyperfunctionPairing u g₀‖ := by
    rw [torusSingleCorrelation_eq_zeroMean hT f g]
    change torusSingleCorrelation T f₀ g₀ = ‖hyperfunctionPairing u g₀‖
    rw [torusSingleCorrelation_of_isZeroMean hf₀_zm g₀]
    have hparseval := hasSum_mFourierCoeff_mul_conj_vol Lf₀ g₀
    have hint_eq : (∫ z, Lf₀ z * conj (g₀ z) ∂volume) = ∫ z, f₀ (T z) * conj (g₀ z) ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_compMeasurePreserving f₀ hT] with z hz
      rw [hz, Function.comp_apply]
    rw [← hint_eq, ← hparseval.tsum_eq, hyperfunctionPairing_def]
  have hu_zero : u 0 = 0 := by
    rw [hu_eq 0, mFourierCoeff_zero_eq_integral]
    have hmeas : AEStronglyMeasurable (f₀ : UnitAddTorus (Fin d) → ℂ) (Measure.map T volume) :=
      hT.map_eq.symm ▸ Lp.aestronglyMeasurable f₀
    have hmap := integral_map hT.aemeasurable hmeas
    rw [hT.map_eq] at hmap
    rw [← hmap]
    exact (isZeroMean_iff_integral_eq_zero f₀).mp hf₀_zm
  have hu_hyp : IsHyperfunction θ u := isHyperfunction_mFourierCoeff h0.le h1.le Lf₀
  have hcs := norm_hyperfunctionPairing_le h0 hu_hyp hg₀_an
  let K : {k : Fin d → ℤ // k ≠ 0} → {j : Fin d → ℤ // j ≠ 0} → ℝ :=
    fun k j ↦ (θ ^ (intL1Norm k.1 + intL1Norm j.1)) ^ 2 *
      ‖mFourierCoeff (fun z ↦ mFourier k.1 (T z)) j.1‖ ^ 2
  have hK_sum : Summable (fun p : {k : Fin d → ℤ // k ≠ 0} × {j : Fin d → ℤ // j ≠ 0} ↦
      K p.1 p.2) :=
    summable_hilbertSchmidt_koopman T h0 h1
  have hhyp_sq : hyperfunctionNormSq θ u ≤
      (∑' p : {k : Fin d → ℤ // k ≠ 0} × {j : Fin d → ℤ // j ≠ 0}, K p.1 p.2) *
        analyticNormSq θ f₀ := by
    rw [hyperfunctionNormSq_def]
    have hdrop0 : (∑' j : Fin d → ℤ, ‖u j‖ ^ 2 * (θ ^ intL1Norm j) ^ 2) =
        ∑' j : {j : Fin d → ℤ // j ≠ 0}, ‖u j.1‖ ^ 2 * (θ ^ intL1Norm j.1) ^ 2 := by
      have hs := hu_hyp.sum_add_tsum_subtype_compl ({0} : Finset (Fin d → ℤ))
      rw [Finset.sum_singleton, hu_zero, norm_zero, zero_pow two_ne_zero, zero_mul, zero_add] at hs
      rw [← hs]
      let e : {j : Fin d → ℤ // j ∉ ({0} : Finset (Fin d → ℤ))} ≃ {j : Fin d → ℤ // j ≠ 0} :=
        Equiv.subtypeEquivRight fun j ↦ Finset.notMem_singleton
      exact e.tsum_eq (fun j : {j : Fin d → ℤ // j ≠ 0} ↦ ‖u j.1‖ ^ 2 * (θ ^ intL1Norm j.1) ^ 2)
    rw [hdrop0]
    have hswap : Summable (fun p : {j : Fin d → ℤ // j ≠ 0} × {k : Fin d → ℤ // k ≠ 0} ↦
        K p.2 p.1) := (Equiv.prodComm _ _).summable_iff.mpr hK_sum
    have hrow : ∀ j : {j : Fin d → ℤ // j ≠ 0},
        Summable (fun k : {k : Fin d → ℤ // k ≠ 0} ↦ K k j) := fun j ↦
      summable_hilbertSchmidt_row T h0 h1 j
    have hsum_row : Summable (fun j : {j : Fin d → ℤ // j ≠ 0} ↦
        ∑' k : {k : Fin d → ℤ // k ≠ 0}, K k j) := by
      have hhas := hswap.hasSum
      exact (HasSum.prod_fiberwise hhas fun j ↦ (hrow j).hasSum).summable
    have hsum_j : Summable (fun j : {j : Fin d → ℤ // j ≠ 0} ↦
        (∑' k : {k : Fin d → ℤ // k ≠ 0}, K k j) * analyticNormSq θ f₀) :=
      hsum_row.mul_right _
    have htsum_eq :
        (∑' j : {j : Fin d → ℤ // j ≠ 0}, ∑' k : {k : Fin d → ℤ // k ≠ 0}, K k j) =
          ∑' p : {k : Fin d → ℤ // k ≠ 0} × {j : Fin d → ℤ // j ≠ 0}, K p.1 p.2 := by
      have hhas := hswap.hasSum
      have h1 : (∑' p : {j : Fin d → ℤ // j ≠ 0} × {k : Fin d → ℤ // k ≠ 0}, K p.2 p.1) =
          ∑' j : {j : Fin d → ℤ // j ≠ 0}, ∑' k : {k : Fin d → ℤ // k ≠ 0}, K k j :=
        (HasSum.prod_fiberwise hhas fun j ↦ (hrow j).hasSum).tsum_eq.symm
      rw [← h1]
      exact (Equiv.prodComm _ _).tsum_eq
        (fun p : {k : Fin d → ℤ // k ≠ 0} × {j : Fin d → ℤ // j ≠ 0} ↦ K p.1 p.2)
    calc
      (∑' j : {j : Fin d → ℤ // j ≠ 0}, ‖u j.1‖ ^ 2 * (θ ^ intL1Norm j.1) ^ 2)
          ≤ ∑' j : {j : Fin d → ℤ // j ≠ 0},
              (∑' k : {k : Fin d → ℤ // k ≠ 0}, K k j) * analyticNormSq θ f₀ := by
          refine (hu_hyp.subtype _).tsum_le_tsum (fun j ↦ ?_) hsum_j
          rw [hu_eq j.1]
          exact hilbertSchmidt_row_bound hT h0 h1 hf₀_an hf₀_zm j
      _ = (∑' j : {j : Fin d → ℤ // j ≠ 0}, ∑' k : {k : Fin d → ℤ // k ≠ 0}, K k j) *
            analyticNormSq θ f₀ := tsum_mul_right
      _ = (∑' p : {k : Fin d → ℤ // k ≠ 0} × {j : Fin d → ℤ // j ≠ 0}, K p.1 p.2) *
            analyticNormSq θ f₀ := by
          rw [htsum_eq]
  have hhyp_norm : hyperfunctionNorm θ u ≤
      Real.sqrt (∑' p : {k : Fin d → ℤ // k ≠ 0} × {j : Fin d → ℤ // j ≠ 0}, K p.1 p.2) *
        analyticNorm θ f₀ := by
    rw [hyperfunctionNorm_def, analyticNorm_def,
      ← Real.sqrt_mul (tsum_nonneg fun _ ↦ by dsimp [K]; positivity)]
    exact Real.sqrt_le_sqrt hhyp_sq
  rw [hcorr_eq]
  have h1 := hcs.trans (mul_le_mul_of_nonneg_right hhyp_norm (analyticNorm_nonneg θ g₀))
  have hsqrt_nn : 0 ≤ Real.sqrt (∑' p : {k : Fin d → ℤ // k ≠ 0} × {j : Fin d → ℤ // j ≠ 0},
      K p.1 p.2) := Real.sqrt_nonneg _
  have h2 :
      Real.sqrt (∑' p : {k : Fin d → ℤ // k ≠ 0} × {j : Fin d → ℤ // j ≠ 0}, K p.1 p.2) *
          analyticNorm θ f₀ * analyticNorm θ g₀ ≤
        Real.sqrt (∑' p : {k : Fin d → ℤ // k ≠ 0} × {j : Fin d → ℤ // j ≠ 0}, K p.1 p.2) *
          analyticNorm θ f * analyticNorm θ g :=
    mul_le_mul (mul_le_mul_of_nonneg_left hf₀_le hsqrt_nn) hg₀_le
      (analyticNorm_nonneg θ g₀) (mul_nonneg hsqrt_nn (analyticNorm_nonneg θ f))
  exact h1.trans h2

/-- **Abstract Fourier escape lemma (single-step form).** If `d ≥ 1`, `T` preserves `volume`,
`R > 0`, and `((T z)^k)_j = 0` whenever `0 < |k|_1 < R` and `0 < |j|_1 < R`, then for every
`θ ∈ (0, 1)` and all $f, g \in \mathcal{H}_\theta$,
$$\mathcal{C}_{f, g}(T) \le \sqrt{2 S_{\theta^2, d} D_{\theta^2, d}}\, \theta^{R / d}
\|f\|_\theta \|g\|_\theta.$$ -/
theorem torusSingleCorrelation_le_of_fourierGap {d : ℕ} (hd : 1 ≤ d)
    {T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)}
    (hT : MeasurePreserving T (volume : Measure (UnitAddTorus (Fin d))) volume)
    {R : ℝ} (hR : 0 < R)
    (hgap : ∀ k j : Fin d → ℤ,
      0 < intL1Norm k → (intL1Norm k : ℝ) < R →
      0 < intL1Norm j → (intL1Norm j : ℝ) < R →
      mFourierCoeff (fun z ↦ mFourier k (T z)) j = 0)
    {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    {f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))}
    (hf : IsInAnalyticSpace θ f) (hg : IsInAnalyticSpace θ g) :
    torusSingleCorrelation T f g ≤
      Real.sqrt (2 * torusGeomSum (θ ^ 2) d * torusGeomTailConst (θ ^ 2) d) *
        θ ^ (R / (d : ℝ)) * analyticNorm θ f * analyticNorm θ g := by
  classical
  have hη0 : 0 < θ ^ 2 := sq_pos_of_pos h0
  have hη1 : θ ^ 2 < 1 := by nlinarith
  let η : ℝ := θ ^ 2
  let K : {k : Fin d → ℤ // k ≠ 0} × {j : Fin d → ℤ // j ≠ 0} → ℝ := fun p ↦
    (θ ^ (intL1Norm p.1.1 + intL1Norm p.2.1)) ^ 2 *
      ‖mFourierCoeff (fun z ↦ mFourier p.1.1 (T z)) p.2.1‖ ^ 2
  have hK_sum : Summable K := summable_hilbertSchmidt_koopman T h0 h1
  let g1 : {k : Fin d → ℤ // k ≠ 0} → ℝ := fun k ↦ η ^ intL1Norm k.1
  let gTail : {k : Fin d → ℤ // k ≠ 0} → ℝ := fun k ↦
    if R ≤ (intL1Norm k.1 : ℝ) then η ^ intL1Norm k.1 else 0
  have hg1_nn : ∀ k, 0 ≤ g1 k := fun _ ↦ pow_nonneg hη0.le _
  have hgTail_nn : ∀ k, 0 ≤ gTail k := fun k ↦ by dsimp [gTail]; split_ifs <;> positivity
  have h1d : Summable g1 := (summable_pow_intL1Norm hη0 hη1).subtype _
  have h1d_tail : Summable gTail :=
    Summable.of_nonneg_of_le hgTail_nn
      (fun k ↦ by dsimp [gTail, g1]; split_ifs <;> [exact le_rfl; positivity]) h1d
  have hA_sum : Summable (fun p : {k : Fin d → ℤ // k ≠ 0} × {j : Fin d → ℤ // j ≠ 0} ↦
      gTail p.1 * g1 p.2) :=
    h1d_tail.mul_of_nonneg h1d hgTail_nn hg1_nn
  have hB_sum : Summable (fun p : {k : Fin d → ℤ // k ≠ 0} × {j : Fin d → ℤ // j ≠ 0} ↦
      g1 p.1 * gTail p.2) :=
    h1d.mul_of_nonneg h1d_tail hg1_nn hgTail_nn
  have hpt (p : {k : Fin d → ℤ // k ≠ 0} × {j : Fin d → ℤ // j ≠ 0}) :
      K p ≤ gTail p.1 * g1 p.2 + g1 p.1 * gTail p.2 := by
    have hpow : (θ ^ (intL1Norm p.1.1 + intL1Norm p.2.1)) ^ 2 = g1 p.1 * g1 p.2 := by
      dsimp [g1, η]
      rw [pow_add, mul_pow, ← pow_mul, ← pow_mul, mul_comm (intL1Norm p.1.1) 2,
        mul_comm (intL1Norm p.2.1) 2, pow_mul, pow_mul]
    have hbd : ‖mFourierCoeff (fun z ↦ mFourier p.1.1 (T z)) p.2.1‖ ^ 2 ≤ 1 := by
      have := norm_mFourierCoeff_comp_mFourier_le_one T p.1.1 p.2.1
      nlinarith [norm_nonneg (mFourierCoeff (fun z ↦ mFourier p.1.1 (T z)) p.2.1)]
    have hKle : K p ≤ g1 p.1 * g1 p.2 := by
      dsimp [K]; rw [hpow]
      exact mul_le_of_le_one_right (mul_nonneg (hg1_nn p.1) (hg1_nn p.2)) hbd
    by_cases hk : R ≤ (intL1Norm p.1.1 : ℝ)
    · have hA : gTail p.1 = g1 p.1 := by simp [gTail, g1, hk]
      rw [hA]
      exact hKle.trans (le_add_of_nonneg_right (mul_nonneg (hg1_nn p.1) (hgTail_nn p.2)))
    · by_cases hj : R ≤ (intL1Norm p.2.1 : ℝ)
      · have hB : gTail p.2 = g1 p.2 := by simp [gTail, g1, hj]
        rw [hB]
        exact hKle.trans (le_add_of_nonneg_left (mul_nonneg (hgTail_nn p.1) (hg1_nn p.2)))
      · have hzero : mFourierCoeff (fun z ↦ mFourier p.1.1 (T z)) p.2.1 = 0 :=
          hgap p.1.1 p.2.1 (intL1Norm_pos_iff.mpr p.1.2) (lt_of_not_ge hk)
            (intL1Norm_pos_iff.mpr p.2.2) (lt_of_not_ge hj)
        have hKp : K p = 0 := by simp [K, hzero]
        rw [hKp]
        exact add_nonneg (mul_nonneg (hgTail_nn p.1) (hg1_nn p.2))
          (mul_nonneg (hg1_nn p.1) (hgTail_nn p.2))
  have htail_eq : (∑' k : {k : Fin d → ℤ // k ≠ 0}, gTail k) =
      ∑' k : {k : Fin d → ℤ // R ≤ (intL1Norm k : ℝ)}, η ^ intL1Norm k.1 := by
    let U : Set {k : Fin d → ℤ // k ≠ 0} := {k | R ≤ (intL1Norm k.1 : ℝ)}
    have hind : gTail = U.indicator g1 := by
      ext k; by_cases hk : R ≤ (intL1Norm k.1 : ℝ) <;> simp [gTail, g1, U, Set.indicator, hk]
    rw [hind, ← tsum_subtype U g1]
    let e : {k : Fin d → ℤ // R ≤ (intL1Norm k : ℝ)} ≃ U :=
      { toFun := fun k ↦
          ⟨⟨k.1, intL1Norm_pos_iff.mp (by
              have : (0 : ℝ) < (intL1Norm k.1 : ℝ) := lt_of_lt_of_le hR k.2
              exact_mod_cast this)⟩, k.2⟩
        invFun := fun k ↦ ⟨k.1.1, k.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (e.tsum_eq (fun u : U ↦ g1 u.1)).symm
  have hS_le : (∑' p, K p) ≤
      2 * torusGeomSum η d * torusGeomTailConst η d * η ^ (R / (d : ℝ)) := by
    have h1 := hK_sum.tsum_le_tsum hpt (hA_sum.add hB_sum)
    rw [hA_sum.tsum_add hB_sum, ← h1d_tail.tsum_mul_tsum h1d hA_sum,
      ← h1d.tsum_mul_tsum h1d_tail hB_sum, htail_eq,
      show (∑' k, g1 k) = torusGeomSum η d from tsum_pow_intL1Norm_ne_zero hη0 hη1] at h1
    have htail_le := tsum_pow_intL1Norm_tail_le hd hη0 hη1 hR.le
    have hS_pos : 0 ≤ torusGeomSum η d := (torusGeomSum_pos hd hη0 hη1).le
    have h2 : (∑' k : {k : Fin d → ℤ // R ≤ (intL1Norm k : ℝ)}, η ^ intL1Norm k.1) *
          torusGeomSum η d +
        torusGeomSum η d *
          (∑' k : {k : Fin d → ℤ // R ≤ (intL1Norm k : ℝ)}, η ^ intL1Norm k.1) =
        2 * torusGeomSum η d *
          (∑' k : {k : Fin d → ℤ // R ≤ (intL1Norm k : ℝ)}, η ^ intL1Norm k.1) := by ring
    rw [h2] at h1
    refine h1.trans ?_
    have h3 : 2 * torusGeomSum η d *
        (∑' k : {k : Fin d → ℤ // R ≤ (intL1Norm k : ℝ)}, η ^ intL1Norm k.1) ≤
        2 * torusGeomSum η d * (torusGeomTailConst η d * η ^ (R / (d : ℝ))) :=
      mul_le_mul_of_nonneg_left htail_le (by positivity)
    linarith
  have hsqrt_le : Real.sqrt (∑' p, K p) ≤
      Real.sqrt (2 * torusGeomSum (θ ^ 2) d * torusGeomTailConst (θ ^ 2) d) *
        θ ^ (R / (d : ℝ)) := by
    have hη_sqrt : Real.sqrt (η ^ (R / (d : ℝ))) = θ ^ (R / (d : ℝ)) := by
      dsimp [η]
      rw [← Real.rpow_natCast θ 2, ← Real.rpow_mul h0.le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul h0.le]
      congr 1; ring
    have hnn : 0 ≤ 2 * torusGeomSum (θ ^ 2) d * torusGeomTailConst (θ ^ 2) d := by
      have := (torusGeomSum_pos hd hη0 hη1).le
      have := (torusGeomTailConst_pos hd hη0 hη1).le
      positivity
    calc
      Real.sqrt (∑' p, K p)
          ≤ Real.sqrt (2 * torusGeomSum (θ ^ 2) d * torusGeomTailConst (θ ^ 2) d *
              η ^ (R / (d : ℝ))) := Real.sqrt_le_sqrt hS_le
      _ = Real.sqrt (2 * torusGeomSum (θ ^ 2) d * torusGeomTailConst (θ ^ 2) d) *
            Real.sqrt (η ^ (R / (d : ℝ))) := Real.sqrt_mul hnn _
      _ = Real.sqrt (2 * torusGeomSum (θ ^ 2) d * torusGeomTailConst (θ ^ 2) d) *
            θ ^ (R / (d : ℝ)) := by rw [hη_sqrt]
  refine (torusSingleCorrelation_le_hilbertSchmidt hT h0 h1 hf hg).trans ?_
  have haf : 0 ≤ analyticNorm θ f := analyticNorm_nonneg θ f
  have hag : 0 ≤ analyticNorm θ g := analyticNorm_nonneg θ g
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt_le haf) hag

/-- **Abstract Fourier escape lemma (iterated form).** If `d ≥ 1`, `T` preserves `volume`,
and a positive sequence `R : ℕ → ℝ` satisfies `((T^n z)^k)_j = 0` whenever
`0 < |k|_1 < R n` and `0 < |j|_1 < R n`, then for every `θ ∈ (0, 1)`, with
`C = √(2 S_{θ², d} D_{θ², d}) > 0`,
$$\mathcal{C}_{f, g}(n) \le C \, \theta^{R(n) / d} \|f\|_\theta \|g\|_\theta$$
for all $f, g \in \mathcal{H}_\theta$ and all $n \ge 0$. -/
theorem torusCorrelation_le_of_fourierGap {d : ℕ} (hd : 1 ≤ d)
    {T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)}
    (hT : MeasurePreserving T (volume : Measure (UnitAddTorus (Fin d))) volume)
    {R : ℕ → ℝ} (hR : ∀ n, 0 < R n)
    (hgap : ∀ n : ℕ, ∀ k j : Fin d → ℤ,
      0 < intL1Norm k → (intL1Norm k : ℝ) < R n →
      0 < intL1Norm j → (intL1Norm j : ℝ) < R n →
      mFourierCoeff (fun z ↦ mFourier k (T^[n] z)) j = 0)
    {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    {f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))}
    (hf : IsInAnalyticSpace θ f) (hg : IsInAnalyticSpace θ g) (n : ℕ) :
    torusCorrelation T f g n ≤
      Real.sqrt (2 * torusGeomSum (θ ^ 2) d * torusGeomTailConst (θ ^ 2) d) *
        θ ^ (R n / (d : ℝ)) * analyticNorm θ f * analyticNorm θ g :=
  torusSingleCorrelation_le_of_fourierGap hd (hT.iterate n) (hR n) (hgap n) h0 h1 hf hg

end FourierEscape

end UnitAddTorus
