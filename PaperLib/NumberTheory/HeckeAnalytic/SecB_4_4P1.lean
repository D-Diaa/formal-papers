module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P1.ArchimedeanPV
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P1.ConnesPV
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P1.ModulatedHaar
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P1.NonArchimedeanKernel
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P1.WeilPV

import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Idelic Explicit Formulas: Local Connes--Weil Principal Values

This module builds on the five local building blocks for the idelic explicit formulas
and records number-field finite-place specializations together with concrete non-vacuity
instantiations on $\mathbb{Q}_p$, $\mathbb{R}$, $\mathbb{C}$, and $\mathbb{Q}$.

## Exported sub-modules

* `PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P1.ModulatedHaar`:
  modulated-group canonical Haar normalizations on non-Archimedean $K^\times$ and Archimedean
  $\mathbb{R}^\times$, $\mathbb{C}^\times$, with exact annulus volume formulas and number-field
  place specializations.
* `PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P1.NonArchimedeanKernel`:
  1D non-Archimedean local Fourier transform, character conductor arithmetic, self-dual additive
  Haar measure $\nu_\alpha$, Fourier inversion, and the locally integrable radial kernel
  $J_K(x) = \log \lvert x \rvert_K / \log q_K$.
* `PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P1.ConnesPV`:
  non-Archimedean Connes principal value $C_\alpha(f; \mu)$ on $C_c^\infty(K)$, finite-dimensional
  level subspaces, exact evaluation on valuation-ball indicators, change of additive character,
  unit-dilation invariance, and identification with $\int_{K^\times} f\,d\mu$ when $f(0) = 0$.
* `PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P1.WeilPV`:
  non-Archimedean Connes--Weil principal value on $C_c^\infty(K^\times)$, singular-integral
  formula on $\ker(\delta_1)$, character-twist distribution $T_\alpha$, and distributional
  uniqueness from $\ker(\delta_1)$ and
  $\langle \widehat{T_\alpha}, \mathbf{1}_{\mathcal{O}_K^\times}\rangle = 0$.
* `PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P1.ArchimedeanPV`:
  real and complex Connes and Connes--Weil principal values as continuous $\mathbb{C}$-linear
  functionals on $\mathcal{S}(\mathbb{R}, \mathbb{C})$,
  $\mathcal{D}(\mathbb{R}^\times, \mathbb{C})$, $\mathcal{S}(\mathbb{C}, \mathbb{C})$, and
  $\mathcal{D}(\mathbb{C}^\times, \mathbb{C})$, with change-of-character formulas and unit-group
  ($\{\pm 1\}$ and $S^1$) invariance.

## Main declarations in this file

* `HeckeAnalytic.finitePlace_nonarchConnesPV_addCharMul`,
  `HeckeAnalytic.finitePlace_nonarchConnesWeilPV_addCharMul`,
  `HeckeAnalytic.finitePlace_nonarchWeilDistribution_unique`:
  finite-place specializations for a number field $F$ expressing $q_v = N(\mathfrak{p}_v)$.
* `HeckeAnalytic.padicStandardAddChar`,
  `HeckeAnalytic.isSmoothUnitaryAddChar_padicStandardAddChar`,
  `HeckeAnalytic.addCharConductor_padicStandardAddChar`:
  the standard unramified unitary additive character $x \mapsto e^{2\pi i \{x\}_p}$ on
  $\mathbb{Q}_p$ of conductor $0$.
* `HeckeAnalytic.padicStandardAddChar_connesPV_ringOfIntegers`,
  `HeckeAnalytic.padic_annulus_bounds`, `HeckeAnalytic.realConnesPVCLM_mul_neg_one`,
  `HeckeAnalytic.complexConnesPVCLM_mul_I`, `HeckeAnalytic.rat_infinitePlaceUnitVolume`:
  concrete non-vacuity witnesses on $\mathbb{Q}_p$, $\mathbb{R}$, $\mathbb{C}$, and $\mathbb{Q}$.
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ComplexConjugate ContDiff ENNReal NNReal Real SchwartzMap

namespace HeckeAnalytic

section NumberFieldFinitePlaces

variable {F : Type*} [Field F] [NumberField F]

/-- Change of additive character for Connes' principal value at a finite place $v$ of a number
field $F$, with residue field cardinality $q_v = N(\mathfrak{p}_v)$:
$$C_{\alpha_a}(f; \mu) = f(0)\,\mu^{\mathrm{real}}(\mathcal{O}_{F_v}^\times)\,
  \frac{\log \lvert a \rvert_v}{\log N(\mathfrak{p}_v)} + C_\alpha(f; \mu).$$ -/
theorem finitePlace_nonarchConnesPV_addCharMul
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    [MeasurableSpace (v.adicCompletion F)ˣ]
    {α : AddChar (v.adicCompletion F) ℂ} (hα : TauCeti.IsSmoothUnitaryAddChar α)
    (μ : Measure (v.adicCompletion F)ˣ) (a : (v.adicCompletion F)ˣ)
    {f : v.adicCompletion F → ℂ} (hf : f ∈ TauCeti.localSchwartz (v.adicCompletion F)) :
    nonarchConnesPV (isSmoothUnitaryAddChar_addCharMul hα a) μ f =
      f 0 * (μ.real (TauCeti.unitFiltration (v.adicCompletion F) 0 :
          Set (v.adicCompletion F)ˣ) : ℂ) *
        ((Real.log (TauCeti.normalizedAbsoluteValue (v.adicCompletion F) (a : v.adicCompletion F) :
            ℝ) / Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ) +
      nonarchConnesPV hα μ f := by
  have h := nonarchConnesPV_addCharMul hα μ a hf
  rwa [IsDedekindDomain.HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm] at h

/-- Change of additive character for the Connes--Weil principal value on
$C_c^\infty(F_v^\times)$ at a finite place $v$ of a number field $F$,
with $q_v = N(\mathfrak{p}_v)$:
$$W_{\alpha_a}(f; \mu) = f(1)\,\mu^{\mathrm{real}}(\mathcal{O}_{F_v}^\times)\,
  \frac{\log \lvert a \rvert_v}{\log N(\mathfrak{p}_v)} + W_\alpha(f; \mu).$$ -/
theorem finitePlace_nonarchConnesWeilPV_addCharMul
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    [MeasurableSpace (v.adicCompletion F)ˣ]
    {α : AddChar (v.adicCompletion F) ℂ} (hα : TauCeti.IsSmoothUnitaryAddChar α)
    (μ : Measure (v.adicCompletion F)ˣ) (a : (v.adicCompletion F)ˣ)
    {f : (v.adicCompletion F)ˣ → ℂ} (hf : f ∈ TauCeti.localSchwartz (v.adicCompletion F)ˣ) :
    nonarchConnesWeilPV (isSmoothUnitaryAddChar_addCharMul hα a) μ f =
      f 1 * (μ.real (TauCeti.unitFiltration (v.adicCompletion F) 0 :
          Set (v.adicCompletion F)ˣ) : ℂ) *
        ((Real.log (TauCeti.normalizedAbsoluteValue (v.adicCompletion F) (a : v.adicCompletion F) :
            ℝ) / Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ) +
      nonarchConnesWeilPV hα μ f := by
  have h := nonarchConnesWeilPV_addCharMul hα μ a hf
  rwa [IsDedekindDomain.HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm] at h

/-- Distributional uniqueness of the Weil distribution $T_\alpha$ at a finite place $v$ of a
number field $F$ for any smooth unitary additive character $\alpha$ trivial on $\mathcal{O}_{F_v}$
(i.e. $c(\alpha) \le 0$): $T_\alpha$ is the unique $\mathbb{C}$-linear functional on
$C_c^\infty(F_v)$ restricting on $\ker(\delta_1)$ to
$\mu(\mathcal{O}_{F_v}^\times) \frac{N(\mathfrak{p}_v)}{N(\mathfrak{p}_v) - 1}
  \int_{F_v} \frac{h(x)}{\lvert 1 - x \rvert_v}\,d\mu_{F_v}(x)$
and vanishing on $\mathcal{F}_\alpha^{-1}(\mathbf{1}_{\mathcal{O}_{F_v}^\times})$. -/
theorem finitePlace_nonarchWeilDistribution_unique
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    [MeasurableSpace (v.adicCompletion F)ˣ] [BorelSpace (v.adicCompletion F)ˣ]
    {α : AddChar (v.adicCompletion F) ℂ} (hα : TauCeti.IsSmoothUnitaryAddChar α)
    (hc : addCharConductor hα ≤ 0)
    (μ : Measure (v.adicCompletion F)ˣ) [μ.IsHaarMeasure]
    (L : TauCeti.localSchwartz (v.adicCompletion F) →ₗ[ℂ] ℂ)
    (hker : ∀ h : TauCeti.localSchwartz (v.adicCompletion F), h.1 1 = 0 →
      L h = (μ.real (TauCeti.unitFiltration (v.adicCompletion F) 0 :
          Set (v.adicCompletion F)ˣ) : ℂ) *
        (((Ideal.absNorm v.asIdeal : ℝ) / ((Ideal.absNorm v.asIdeal : ℝ) - 1) : ℝ) : ℂ) *
        ∫ x : v.adicCompletion F,
          h.1 x / ((TauCeti.normalizedAbsoluteValue (v.adicCompletion F) (1 - x) : ℝ) : ℂ)
            ∂(TauCeti.localAddHaar (v.adicCompletion F)))
    (hnorm : ∀ h₀ : TauCeti.localSchwartz (v.adicCompletion F),
      (∀ y, h₀.1 y = ∫ x, (TauCeti.valuationSphere (v.adicCompletion F) 0).indicator
          (fun _ ↦ (1 : ℂ)) x * α (-(y * x)) ∂(selfDualAddHaar hα)) → L h₀ = 0)
    (h : TauCeti.localSchwartz (v.adicCompletion F)) :
    L h = nonarchWeilDistribution hα μ h.1 := by
  refine nonarchWeilDistribution_unique_of_conductor_le_zero hα hc μ L (fun f hf1 ↦ ?_) hnorm h
  rw [hker f hf1,
    IsDedekindDomain.HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm]

end NumberFieldFinitePlaces

section PadicStandardCharacter

variable (p : ℕ) [Fact p.Prime]

/-- Every $p$-adic number $x \in \mathbb{Q}_p$ can be approximated modulo $\mathbb{Z}_p$ by a
dyadic/p-adic rational $a / p^k$ with $a, k \in \mathbb{N}$. -/
theorem exists_padic_frac_approx (x : ℚ_[p]) :
    ∃ (k : ℕ) (a : ℕ), ‖x - (a : ℚ_[p]) / (p : ℚ_[p]) ^ k‖ ≤ 1 := by
  by_cases hx : ‖x‖ ≤ 1
  · exact ⟨0, 0, by simpa using hx⟩
  · have hx0 : x ≠ 0 := by intro h; simp [h] at hx
    have hlt : 1 < ‖x‖ := lt_of_not_ge hx
    have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hv_neg : x.valuation < 0 := by
      rw [Padic.norm_eq_zpow_neg_valuation hx0] at hlt
      by_contra hge
      push Not at hge
      have hle : (p : ℝ) ^ (-x.valuation) ≤ 1 :=
        zpow_le_one_of_nonpos₀ hp_gt.le (by omega)
      linarith
    set k : ℕ := (-x.valuation).toNat
    have hk_eq : (k : ℤ) = -x.valuation := Int.toNat_of_nonneg (by omega)
    have hpk_ne : ((p : ℚ_[p]) ^ k) ≠ 0 :=
      pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hmul_norm : ‖(p : ℚ_[p]) ^ k * x‖ ≤ 1 := by
      rw [norm_mul, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hx0,
        ← hk_eq, zpow_natCast, inv_pow, inv_mul_cancel₀ (pow_ne_zero k (by positivity))]
    let y : ℤ_[p] := ⟨(p : ℚ_[p]) ^ k * x, hmul_norm⟩
    refine ⟨k, y.appr k, ?_⟩
    have hspec : y - (y.appr k : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ k} := y.appr_spec k
    have hsub_le : ‖(y : ℚ_[p]) - (y.appr k : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
      have h1 : ‖y - (y.appr k : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) :=
        (PadicInt.norm_le_pow_iff_mem_span_pow _ k).mpr hspec
      have h2 : ‖(y : ℚ_[p]) - (y.appr k : ℚ_[p])‖ = ‖y - (y.appr k : ℤ_[p])‖ := by
        rw [← PadicInt.norm_coe (y - (y.appr k : ℤ_[p])), PadicInt.coe_sub, PadicInt.coe_natCast]
      exact h2.le.trans h1
    have hdiv_eq :
        x - (y.appr k : ℚ_[p]) / (p : ℚ_[p]) ^ k =
          ((y : ℚ_[p]) - (y.appr k : ℚ_[p])) / (p : ℚ_[p]) ^ k := by
      have hy : (y : ℚ_[p]) = (p : ℚ_[p]) ^ k * x := rfl
      rw [hy]
      field_simp [hpk_ne]
    rw [hdiv_eq, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
    calc ‖(y : ℚ_[p]) - (y.appr k : ℚ_[p])‖ * (p : ℝ) ^ k
      _ ≤ (p : ℝ) ^ (-(k : ℤ)) * (p : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hsub_le (by positivity)
      _ = 1 := by
          rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero k (by positivity))]

private lemma padic_exp_eq_of_norm_sub_le_one {k₁ k₂ a₁ a₂ : ℕ}
    (h : ‖(a₁ : ℚ_[p]) / (p : ℚ_[p]) ^ k₁ - (a₂ : ℚ_[p]) / (p : ℚ_[p]) ^ k₂‖ ≤ 1) :
    Complex.exp (2 * Real.pi * Complex.I * ((a₁ : ℂ) / (p : ℂ) ^ k₁)) =
      Complex.exp (2 * Real.pi * Complex.I * ((a₂ : ℂ) / (p : ℂ) ^ k₂)) := by
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp_cne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  set m : ℕ := max k₁ k₂
  have hm₁ : k₁ ≤ m := le_max_left _ _
  have hm₂ : k₂ ≤ m := le_max_right _ _
  set N : ℤ := (a₁ : ℤ) * (p : ℤ) ^ (m - k₁) - (a₂ : ℤ) * (p : ℤ) ^ (m - k₂)
  have hQeq : (a₁ : ℚ_[p]) / (p : ℚ_[p]) ^ k₁ - (a₂ : ℚ_[p]) / (p : ℚ_[p]) ^ k₂ =
      (N : ℚ_[p]) / (p : ℚ_[p]) ^ m := by
    have h1 : (p : ℚ_[p]) ^ m = (p : ℚ_[p]) ^ k₁ * (p : ℚ_[p]) ^ (m - k₁) := by
      rw [← pow_add, Nat.add_sub_of_le hm₁]
    have h2 : (p : ℚ_[p]) ^ m = (p : ℚ_[p]) ^ k₂ * (p : ℚ_[p]) ^ (m - k₂) := by
      rw [← pow_add, Nat.add_sub_of_le hm₂]
    have hdiv1 : (a₁ : ℚ_[p]) * (p : ℚ_[p]) ^ (m - k₁) / (p : ℚ_[p]) ^ m =
        (a₁ : ℚ_[p]) / (p : ℚ_[p]) ^ k₁ := by
      rw [h1, mul_div_mul_right _ _ (pow_ne_zero _ hp_ne)]
    have hdiv2 : (a₂ : ℚ_[p]) * (p : ℚ_[p]) ^ (m - k₂) / (p : ℚ_[p]) ^ m =
        (a₂ : ℚ_[p]) / (p : ℚ_[p]) ^ k₂ := by
      rw [h2, mul_div_mul_right _ _ (pow_ne_zero _ hp_ne)]
    push_cast [N]
    rw [sub_div, hdiv1, hdiv2]
  have hNnorm : ‖(N : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
    rw [hQeq, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul] at h
    have hpm_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) m
    rw [zpow_neg, zpow_natCast, ← one_div]
    exact (le_div_iff₀ hpm_pos).mpr h
  have hdvd : ((p : ℤ) ^ m) ∣ N := by
    have h' : ‖(N : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := hNnorm
    rw [Padic.norm_int_le_pow_iff_dvd] at h'
    exact_mod_cast h'
  obtain ⟨t, ht⟩ := hdvd
  have hCeq : (a₁ : ℂ) / (p : ℂ) ^ k₁ - (a₂ : ℂ) / (p : ℂ) ^ k₂ = (t : ℂ) := by
    have h1 : (p : ℂ) ^ m = (p : ℂ) ^ k₁ * (p : ℂ) ^ (m - k₁) := by
      rw [← pow_add, Nat.add_sub_of_le hm₁]
    have h2 : (p : ℂ) ^ m = (p : ℂ) ^ k₂ * (p : ℂ) ^ (m - k₂) := by
      rw [← pow_add, Nat.add_sub_of_le hm₂]
    have hdiv1 : (a₁ : ℂ) * (p : ℂ) ^ (m - k₁) / (p : ℂ) ^ m =
        (a₁ : ℂ) / (p : ℂ) ^ k₁ := by
      rw [h1, mul_div_mul_right _ _ (pow_ne_zero _ hp_cne)]
    have hdiv2 : (a₂ : ℂ) * (p : ℂ) ^ (m - k₂) / (p : ℂ) ^ m =
        (a₂ : ℂ) / (p : ℂ) ^ k₂ := by
      rw [h2, mul_div_mul_right _ _ (pow_ne_zero _ hp_cne)]
    have hN_c : (N : ℂ) = (p : ℂ) ^ m * (t : ℂ) := by exact_mod_cast ht
    calc (a₁ : ℂ) / (p : ℂ) ^ k₁ - (a₂ : ℂ) / (p : ℂ) ^ k₂
      _ = (N : ℂ) / (p : ℂ) ^ m := by push_cast [N]; rw [sub_div, hdiv1, hdiv2]
      _ = ((p : ℂ) ^ m * (t : ℂ)) / (p : ℂ) ^ m := by rw [hN_c]
      _ = (t : ℂ) := mul_div_cancel_left₀ _ (pow_ne_zero _ hp_cne)
  have hdiff :
      2 * Real.pi * Complex.I * ((a₁ : ℂ) / (p : ℂ) ^ k₁) =
        2 * Real.pi * Complex.I * ((a₂ : ℂ) / (p : ℂ) ^ k₂) +
          (t : ℂ) * (2 * Real.pi * Complex.I) := by
    linear_combination (2 * Real.pi * Complex.I) * hCeq
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The standard unramified unitary additive character
$\psi_p : \mathbb{Q}_p \to S^1 \subset \mathbb{C}$, $x \mapsto e^{2\pi i \{x\}_p}$,
defined via the $p$-adic fractional part $\{x\}_p \in \mathbb{Z}[1/p]/\mathbb{Z}$. -/
noncomputable def padicStandardAddChar : AddChar ℚ_[p] ℂ where
  toFun x :=
    let h := exists_padic_frac_approx p x
    let k := h.choose
    let a := h.choose_spec.choose
    Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / (p : ℂ) ^ k))
  map_zero_eq_one' := by
    dsimp only
    set h := exists_padic_frac_approx p 0
    set k := h.choose
    set a := h.choose_spec.choose
    have ha : ‖(0 : ℚ_[p]) - (a : ℚ_[p]) / (p : ℚ_[p]) ^ k‖ ≤ 1 := h.choose_spec.choose_spec
    have hdiff : ‖(a : ℚ_[p]) / (p : ℚ_[p]) ^ k - (0 : ℕ) / (p : ℚ_[p]) ^ 0‖ ≤ 1 := by
      simpa only [zero_sub, norm_neg, Nat.cast_zero, pow_zero, div_one, sub_zero] using ha
    rw [padic_exp_eq_of_norm_sub_le_one p hdiff]
    simp
  map_add_eq_mul' x y := by
    dsimp only
    set hx := exists_padic_frac_approx p x
    set hy := exists_padic_frac_approx p y
    set hxy := exists_padic_frac_approx p (x + y)
    set kx := hx.choose; set ax := hx.choose_spec.choose
    set ky := hy.choose; set ay := hy.choose_spec.choose
    set kxy := hxy.choose; set axy := hxy.choose_spec.choose
    have hnx : ‖x - (ax : ℚ_[p]) / (p : ℚ_[p]) ^ kx‖ ≤ 1 := hx.choose_spec.choose_spec
    have hny : ‖y - (ay : ℚ_[p]) / (p : ℚ_[p]) ^ ky‖ ≤ 1 := hy.choose_spec.choose_spec
    have hnxy : ‖(x + y) - (axy : ℚ_[p]) / (p : ℚ_[p]) ^ kxy‖ ≤ 1 := hxy.choose_spec.choose_spec
    set m : ℕ := max kx ky
    have hm1 : kx ≤ m := le_max_left _ _
    have hm2 : ky ≤ m := le_max_right _ _
    set asum : ℕ := ax * p ^ (m - kx) + ay * p ^ (m - ky)
    have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hp_cne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hsum_q : (asum : ℚ_[p]) / (p : ℚ_[p]) ^ m =
        (ax : ℚ_[p]) / (p : ℚ_[p]) ^ kx + (ay : ℚ_[p]) / (p : ℚ_[p]) ^ ky := by
      have h1 : (p : ℚ_[p]) ^ m = (p : ℚ_[p]) ^ kx * (p : ℚ_[p]) ^ (m - kx) := by
        rw [← pow_add, Nat.add_sub_of_le hm1]
      have h2 : (p : ℚ_[p]) ^ m = (p : ℚ_[p]) ^ ky * (p : ℚ_[p]) ^ (m - ky) := by
        rw [← pow_add, Nat.add_sub_of_le hm2]
      have hd1 : (ax : ℚ_[p]) * (p : ℚ_[p]) ^ (m - kx) / (p : ℚ_[p]) ^ m =
          (ax : ℚ_[p]) / (p : ℚ_[p]) ^ kx := by
        rw [h1, mul_div_mul_right _ _ (pow_ne_zero _ hp_ne)]
      have hd2 : (ay : ℚ_[p]) * (p : ℚ_[p]) ^ (m - ky) / (p : ℚ_[p]) ^ m =
          (ay : ℚ_[p]) / (p : ℚ_[p]) ^ ky := by
        rw [h2, mul_div_mul_right _ _ (pow_ne_zero _ hp_ne)]
      push_cast [asum]
      rw [add_div, hd1, hd2]
    have hsum_c : (asum : ℂ) / (p : ℂ) ^ m =
        (ax : ℂ) / (p : ℂ) ^ kx + (ay : ℂ) / (p : ℂ) ^ ky := by
      have h1 : (p : ℂ) ^ m = (p : ℂ) ^ kx * (p : ℂ) ^ (m - kx) := by
        rw [← pow_add, Nat.add_sub_of_le hm1]
      have h2 : (p : ℂ) ^ m = (p : ℂ) ^ ky * (p : ℂ) ^ (m - ky) := by
        rw [← pow_add, Nat.add_sub_of_le hm2]
      have hd1 : (ax : ℂ) * (p : ℂ) ^ (m - kx) / (p : ℂ) ^ m =
          (ax : ℂ) / (p : ℂ) ^ kx := by
        rw [h1, mul_div_mul_right _ _ (pow_ne_zero _ hp_cne)]
      have hd2 : (ay : ℂ) * (p : ℂ) ^ (m - ky) / (p : ℂ) ^ m =
          (ay : ℂ) / (p : ℂ) ^ ky := by
        rw [h2, mul_div_mul_right _ _ (pow_ne_zero _ hp_cne)]
      push_cast [asum]
      rw [add_div, hd1, hd2]
    have hdiff_le :
        ‖(axy : ℚ_[p]) / (p : ℚ_[p]) ^ kxy - (asum : ℚ_[p]) / (p : ℚ_[p]) ^ m‖ ≤ 1 := by
      have heq :
          (axy : ℚ_[p]) / (p : ℚ_[p]) ^ kxy - (asum : ℚ_[p]) / (p : ℚ_[p]) ^ m =
            (x - (ax : ℚ_[p]) / (p : ℚ_[p]) ^ kx) +
              (y - (ay : ℚ_[p]) / (p : ℚ_[p]) ^ ky) -
                ((x + y) - (axy : ℚ_[p]) / (p : ℚ_[p]) ^ kxy) := by
        rw [hsum_q]; ring
      rw [heq]
      have h12 : ‖(x - (ax : ℚ_[p]) / (p : ℚ_[p]) ^ kx) +
          (y - (ay : ℚ_[p]) / (p : ℚ_[p]) ^ ky)‖ ≤ 1 :=
        (Padic.nonarchimedean _ _).trans (max_le hnx hny)
      rw [sub_eq_add_neg]
      exact (Padic.nonarchimedean _ _).trans (max_le h12 (by rwa [norm_neg]))
    rw [padic_exp_eq_of_norm_sub_le_one p hdiff_le, hsum_c, mul_add, Complex.exp_add]

/-- Formula for `padicStandardAddChar p x` from any rational $p$-power approximation
`‖x - a / p ^ k‖ ≤ 1`. -/
theorem padicStandardAddChar_eq_of_norm_sub_le_one {x : ℚ_[p]} {k a : ℕ}
    (h : ‖x - (a : ℚ_[p]) / (p : ℚ_[p]) ^ k‖ ≤ 1) :
    padicStandardAddChar p x =
      Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / (p : ℂ) ^ k)) := by
  set hx := exists_padic_frac_approx p x
  set kx := hx.choose; set ax := hx.choose_spec.choose
  have hnx : ‖x - (ax : ℚ_[p]) / (p : ℚ_[p]) ^ kx‖ ≤ 1 := hx.choose_spec.choose_spec
  have hdiff : ‖(ax : ℚ_[p]) / (p : ℚ_[p]) ^ kx - (a : ℚ_[p]) / (p : ℚ_[p]) ^ k‖ ≤ 1 := by
    have heq : (ax : ℚ_[p]) / (p : ℚ_[p]) ^ kx - (a : ℚ_[p]) / (p : ℚ_[p]) ^ k =
        (x - (a : ℚ_[p]) / (p : ℚ_[p]) ^ k) - (x - (ax : ℚ_[p]) / (p : ℚ_[p]) ^ kx) := by ring
    rw [heq, sub_eq_add_neg]
    exact (Padic.nonarchimedean _ _).trans (max_le h (by rwa [norm_neg]))
  exact padic_exp_eq_of_norm_sub_le_one p hdiff

/-- `padicStandardAddChar p` is trivial on $\mathbb{Z}_p = \{x \in \mathbb{Q}_p : \|x\| \le 1\}$. -/
theorem padicStandardAddChar_eq_one_of_norm_le_one {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) :
    padicStandardAddChar p x = 1 := by
  have h : ‖x - (0 : ℕ) / (p : ℚ_[p]) ^ 0‖ ≤ 1 := by simpa using hx
  rw [padicStandardAddChar_eq_of_norm_sub_le_one p h]
  simp

/-- `padicStandardAddChar p` evaluates at $p^{-1}$ to $e^{2\pi i / p}$. -/
theorem padicStandardAddChar_inv_p :
    padicStandardAddChar p ((p : ℚ_[p])⁻¹) =
      Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) := by
  have h : ‖(p : ℚ_[p])⁻¹ - (1 : ℕ) / (p : ℚ_[p]) ^ 1‖ ≤ 1 := by simp
  rw [padicStandardAddChar_eq_of_norm_sub_le_one p h]
  congr 1; simp [div_eq_mul_inv]

private lemma padicStandardAddChar_inv_p_ne_one :
    padicStandardAddChar p ((p : ℚ_[p])⁻¹) ≠ 1 := by
  rw [padicStandardAddChar_inv_p]
  intro h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have heq_c : ((1 / (p : ℝ) : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
    have : (2 * Real.pi * Complex.I) * ((1 : ℂ) / (p : ℂ)) =
        (2 * Real.pi * Complex.I) * (n : ℂ) := by
      calc (2 * Real.pi * Complex.I) * ((1 : ℂ) / (p : ℂ))
        _ = 2 * Real.pi * Complex.I / (p : ℂ) := by ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
        _ = (2 * Real.pi * Complex.I) * (n : ℂ) := mul_comm _ _
    have hmul := mul_left_cancel₀ h2piI this
    push_cast
    exact hmul
  have heq_r : (1 : ℝ) / (p : ℝ) = (n : ℝ) := Complex.ofReal_injective heq_c
  have hlt1 : (1 : ℝ) / (p : ℝ) < 1 := by
    rw [div_lt_one hp_pos]; exact_mod_cast (Fact.out : p.Prime).one_lt
  have hgt0 : (0 : ℝ) < (1 : ℝ) / (p : ℝ) := div_pos zero_lt_one hp_pos
  have hn_gt0 : (0 : ℤ) < n := by exact_mod_cast (heq_r ▸ hgt0 : (0 : ℝ) < (n : ℝ))
  have hn_lt1 : n < (1 : ℤ) := by exact_mod_cast (heq_r ▸ hlt1 : (n : ℝ) < (1 : ℝ))
  omega

/-- The standard additive character on $\mathbb{Q}_p$ is smooth, unitary, and nontrivial. -/
theorem isSmoothUnitaryAddChar_padicStandardAddChar :
    TauCeti.IsSmoothUnitaryAddChar (padicStandardAddChar p) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    have hball_nhds : Metric.closedBall x 1 ∈ 𝓝 x := Metric.closedBall_mem_nhds x zero_lt_one
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hball_nhds] with y hy
    have hnorm : ‖y - x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hadd : padicStandardAddChar p y =
        padicStandardAddChar p (y - x) * padicStandardAddChar p x := by
      rw [← AddChar.map_add_eq_mul, sub_add_cancel]
    rw [hadd, padicStandardAddChar_eq_one_of_norm_le_one p hnorm, one_mul]
  · intro x
    set hx := exists_padic_frac_approx p x
    rw [padicStandardAddChar_eq_of_norm_sub_le_one p hx.choose_spec.choose_spec]
    have harg :
        2 * Real.pi * Complex.I * ((hx.choose_spec.choose : ℂ) / (p : ℂ) ^ hx.choose) =
          (((2 * Real.pi * ((hx.choose_spec.choose : ℝ) / (p : ℝ) ^ hx.choose)) : ℝ) : ℂ) *
            Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  · exact ⟨(p : ℚ_[p])⁻¹, padicStandardAddChar_inv_p_ne_one p⟩

/-- The standard additive character `padicStandardAddChar p` has conductor $0$
(it is trivial on $\mathbb{Z}_p$ and nontrivial on $p^{-1}\mathbb{Z}_p$). -/
@[simp]
theorem addCharConductor_padicStandardAddChar :
    addCharConductor (isSmoothUnitaryAddChar_padicStandardAddChar p) = 0 := by
  refine addCharConductor_eq_of_spec (isSmoothUnitaryAddChar_padicStandardAddChar p) ?_ ?_
  · intro x hx
    rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_zero, zpow_zero] at hx
    have hnorm : ‖x‖ ≤ 1 := by
      have h1 : (((TauCeti.normalizedAbsoluteValue ℚ_[p] x : ℚ≥0) : ℝ≥0) : ℝ) ≤ 1 := by
        exact_mod_cast hx
      rw [Padic.normalizedAbsoluteValue_eq_nnnorm p x, coe_nnNorm] at h1
      exact h1
    exact padicStandardAddChar_eq_one_of_norm_le_one p hnorm
  · refine ⟨(p : ℚ_[p])⁻¹, ?_, padicStandardAddChar_inv_p_ne_one p⟩
    rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, Padic.natCard_residueField p]
    have hle : (((TauCeti.normalizedAbsoluteValue ℚ_[p] (p : ℚ_[p])⁻¹ : ℚ≥0) : ℝ≥0) : ℝ) ≤
        ((((p : ℚ≥0) ^ (-(0 - 1 : ℤ)) : ℚ≥0) : ℝ≥0) : ℝ) := by
      rw [Padic.normalizedAbsoluteValue_eq_nnnorm p _, coe_nnNorm, norm_inv, Padic.norm_p, inv_inv]
      norm_num
    exact_mod_cast hle

end PadicStandardCharacter

section ConcreteNonVacuity

open scoped Distributions

/-- Non-vacuity witness at $\mathbb{Q}_p$: evaluating Connes' principal value relative to the
standard unramified additive character $\psi_p$ on the indicator $\mathbf{1}_{\mathbb{Z}_p}$
gives $\mu^{\mathrm{real}}(\mathbb{Z}_p^\times)/(p - 1)$. -/
theorem padicStandardAddChar_connesPV_ringOfIntegers (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] [MeasurableSpace ℚ_[p]ˣ] (μ : Measure ℚ_[p]ˣ) :
    nonarchConnesPV (isSmoothUnitaryAddChar_padicStandardAddChar p) μ
        ((TauCeti.valuationBall ℚ_[p] 0).indicator fun _ ↦ (1 : ℂ)) =
      (μ.real (TauCeti.unitFiltration ℚ_[p] 0 : Set ℚ_[p]ˣ) : ℂ) *
        ((((p : ℝ) - 1)⁻¹ : ℝ) : ℂ) := by
  rw [nonarchConnesPV_indicator_valuationBall, addCharConductor_padicStandardAddChar,
    Padic.natCard_residueField p]
  simp

/-- Non-vacuity witness for the non-Archimedean canonical modulated measure on
$\mathbb{Q}_p^\times$: for any $T > 1$, the annulus
$A_T = \{u \in \mathbb{Q}_p^\times : 1 \le \lvert u \rvert_p < T\}$ has canonical measure in
$[\log T, \log T + \log p)$. -/
theorem padic_annulus_bounds (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]ˣ] [BorelSpace ℚ_[p]ˣ]
    (μ : Measure ℚ_[p]ˣ) [μ.IsHaarMeasure] {T : ℝ} (hT : 1 < T) :
    Real.log T ≤ (nonarchCanonicalMulHaar (K := ℚ_[p]) μ).real (nonarchAnnulus ℚ_[p] T) ∧
    (nonarchCanonicalMulHaar (K := ℚ_[p]) μ).real (nonarchAnnulus ℚ_[p] T) <
      Real.log T + Real.log (p : ℝ) := by
  have h := nonarchCanonicalMulHaar_annulus_bounds (K := ℚ_[p]) μ hT
  rwa [Padic.natCard_residueField p] at h

/-- Non-vacuity witness at the real place: sign negation $u = -1 \in \{\pm 1\}$ leaves the real
Connes principal value unchanged. -/
theorem realConnesPVCLM_mul_neg_one (a : ℝˣ) (f : 𝓢(ℝ, ℂ)) :
    realConnesPVCLM (a * (-1 : ℝˣ)) f = realConnesPVCLM a f :=
  realConnesPVCLM_mul_unit a (-1 : ℝˣ) (by simp) f

/-- Non-vacuity witness at the real place: sign negation $u = -1 \in \{\pm 1\}$ leaves the real
Connes--Weil principal value on $\mathcal{D}(\mathbb{R}^\times, \mathbb{C})$ unchanged. -/
theorem realConnesWeilPVCLM_mul_neg_one (a : ℝˣ) (f : 𝓓(realUnitsOpen, ℂ)) :
    realConnesWeilPVCLM (a * (-1 : ℝˣ)) f = realConnesWeilPVCLM a f :=
  realConnesWeilPVCLM_mul_unit a (-1 : ℝˣ) (by simp) f

/-- Non-vacuity witness at the complex place: rotation by $i \in S^1$ leaves the complex Connes
principal value unchanged. -/
theorem complexConnesPVCLM_mul_I (a : ℂˣ) (f : 𝓢(ℂ, ℂ)) :
    complexConnesPVCLM (a * Units.mk0 Complex.I Complex.I_ne_zero) f =
      complexConnesPVCLM a f :=
  complexConnesPVCLM_mul_unit a (Units.mk0 Complex.I Complex.I_ne_zero) (by simp) f

/-- Non-vacuity witness at the complex place: rotation by $i \in S^1$ leaves the complex
Connes--Weil principal value on $\mathcal{D}(\mathbb{C}^\times, \mathbb{C})$ unchanged. -/
theorem complexConnesWeilPVCLM_mul_I (a : ℂˣ) (f : 𝓓(complexUnitsOpen, ℂ)) :
    complexConnesWeilPVCLM (a * Units.mk0 Complex.I Complex.I_ne_zero) f =
      complexConnesWeilPVCLM a f :=
  complexConnesWeilPVCLM_mul_unit a (Units.mk0 Complex.I Complex.I_ne_zero) (by simp) f

/-- Non-vacuity witness for the Archimedean canonical Haar normalizations: at $T = e$, both the
real and complex annuli have canonical measure $1$. -/
theorem archimedean_canonicalMulHaar_annulus_exp_one :
    realCanonicalMulHaar (realAnnulus (Real.exp 1)) = 1 ∧
    complexCanonicalMulHaar (complexAnnulus (Real.exp 1)) = 1 := by
  have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  rw [realCanonicalMulHaar_realAnnulus h1, complexCanonicalMulHaar_complexAnnulus h1, Real.log_exp]
  simp

/-- Non-vacuity witness on $\mathbb{Q}$: the unique infinite place of $\mathbb{Q}$ is real and
has unit-sphere volume $M_w = 2$. -/
theorem rat_infinitePlaceUnitVolume (w : NumberField.InfinitePlace ℚ) :
    infinitePlaceUnitVolume w = 2 := by
  have hr : w.IsReal := by
    rw [NumberField.InfinitePlace.isReal_iff]
    exact NumberField.ComplexEmbedding.isReal_iff.mpr (by ext x; simp)
  exact infinitePlaceUnitVolume_of_isReal hr

end ConcreteNonVacuity

end HeckeAnalytic
