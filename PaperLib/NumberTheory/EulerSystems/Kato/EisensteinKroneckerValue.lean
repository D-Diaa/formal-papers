/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import TauCeti.NumberTheory.DirichletCharacter.Quadratic
public import TauCeti.NumberTheory.ModularForms.LFunction.EulerProduct
public import TauCeti.NumberTheory.ModularForms.LFunction.Period
public import TauCeti.NumberTheory.ModularForms.LevelOne.DiscriminantEigenform
public import TauCeti.NumberTheory.ModularForms.Newforms.Twist
public import TauCeti.NumberTheory.ModularForms.Twist.Basic

import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ModularForms.HeckeSlash.BadPrime.Eigenvector
import TauCeti.NumberTheory.ModularForms.Twist.Hecke

/-!
# Birch–Rankin–Selberg Additive-Twist Cusp Unfolding and Twisted Critical $L$-Values

Establishes unconditional Birch–Mellin cusp-integral unfolding for additive rational translates of
cusp forms and modular newforms twisted by primitive Dirichlet characters under standard Lean axioms
(`G. Shimura, Comm. Pure Appl. Math. 29 (1976), 783–804, §2`, and `K. Kato, Astérisque 295 (2004),
117–290, §3.7 & Theorem 4.6`):

1. **Global $\mathbb{C}$-linearity of `ModularForm.L` on $\Gamma_1(L)$ cusp forms**:
   proves analytic-continuation linearity (`cuspForm_L_zero`, `cuspForm_L_add`, `cuspForm_L_smul`,
   `cuspForm_L_sub`, `cuspForm_L_sum`) from the convergent $q$-expansion Dirichlet series on
   $\mathrm{Re}(s) > k / 2 + 1$.
2. **Additive-translate cusp forms and general discrete Fourier period unfolding**:
   packages each rational additive translate $f(\tau + a / m)$ as a $\Gamma_1(L)$ cusp form
   `translateCuspForm`, evaluates its geodesic period along $0 \to i\infty$ via
   `TauCeti.cuspIntegral_mul_pow_zero_infty_eq_L`, and relates discrete-Fourier-weighted translate
   sums to `ModularForm.L` of `CuspForm.twist` without assuming character primitivity.
3. **Primitive Gauss-sum inversion and Birch cusp unfolding
   (`birch_primitiveTwist_period_eq_LValue`)**:
   proves composite-modulus Gauss-sum nonvanishing $\tau(\chi) \tau(\chi^{-1}) \chi^{-1}(-1) = m$,
   identifies $\tau(\chi^{-1}) (f \otimes \chi) = \sum_{a \bmod m} \chi^{-1}(a) f(\cdot + a / m)$
   in $S_k(\Gamma_1(L))$, and proves `birch_periodSum_eq_twist_L` together with the primitive-twist
   period evaluation theorem `birch_primitiveTwist_period_eq_LValue`.
4. **Ramanujan $\Delta$ ground witnesses and imprimitivity sharpness**:
   constructs `ramanujanDeltaNewform : HeckeRing.GL2.Newform 1 12` and the odd-prime Legendre
   character family `legendreDirichletChar`, proves strict nonvanishing of both sides of
   `birch_primitiveTwist_period_eq_LValue` at $j = 11$ for every odd prime Legendre twist $\chi_p
   \bmod p$, and proves
   that dropping `χ.IsPrimitive` strictly falsifies Birch's identity at $\chi = 1 \bmod 2$ on
   $\Delta$ at $j = 11$ due to the bad-prime Hecke factor $\tau(2) = -24$.

## Main declarations

* `PaperLib.NumberTheory.EulerSystems.Kato.EisensteinKroneckerValue.translateCuspForm`
* `PaperLib.NumberTheory.EulerSystems.Kato.EisensteinKroneckerValue.additiveTwistPeriodSum`
* `PaperLib.NumberTheory.EulerSystems.Kato.EisensteinKroneckerValue.gaussSum_smul_twist_eq_sum`
* `PaperLib.NumberTheory.EulerSystems.Kato.EisensteinKroneckerValue.birch_periodSum_eq_twist_L`
* `EisensteinKroneckerValue.birch_primitiveTwist_period_eq_LValue`
* `PaperLib.NumberTheory.EulerSystems.Kato.EisensteinKroneckerValue.ramanujanDeltaNewform`
* `PaperLib.NumberTheory.EulerSystems.Kato.EisensteinKroneckerValue.legendreDirichletChar`
* `PaperLib.NumberTheory.EulerSystems.Kato.EisensteinKroneckerValue.delta_birch_legendre_ne_zero`
* `PaperLib.NumberTheory.EulerSystems.Kato.EisensteinKroneckerValue.imprimitive_birch_sharpness`
-/

public section

noncomputable section

open CongruenceSubgroup Filter HeckeRing.GL2 Matrix Matrix.GeneralLinearGroup
open Matrix.SpecialLinearGroup ModularForm OnePoint TauCeti
open _root_.UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Pointwise Topology ZMod

namespace PaperLib.NumberTheory.EulerSystems.Kato.EisensteinKroneckerValue

/-! ### 1. Global $\mathbb{C}$-Linearity of `ModularForm.L` on $\Gamma_1(L)$ Cusp Forms -/

section CuspFormLLinearity

private theorem eq_of_differentiable_of_eq_on_re_gt {F₁ F₂ : ℂ → ℂ} (c : ℝ)
    (h₁ : Differentiable ℂ F₁) (h₂ : Differentiable ℂ F₂)
    (heq : ∀ {z : ℂ}, c < z.re → F₁ z = F₂ z) : F₁ = F₂ := by
  refine (Complex.analyticOnNhd_univ_iff_differentiable.mpr h₁).eq_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr h₂) (z₀ := ((c + 1 : ℝ) : ℂ)) ?_
  refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨{z : ℂ | c < z.re}, ?_, fun z hz ↦ heq hz⟩
  have hmem : ((c + 1 : ℝ) : ℂ) ∈ {z : ℂ | c < z.re} := by
    simp only [Set.mem_ofPred_eq, Complex.ofReal_re]
    linarith
  exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hmem

private theorem cuspForm_L_eq_LSeries_of_re_gt {L : ℕ} [NeZero L] {k : ℤ} (hk0 : 0 < k)
    (F : CuspForm ((Gamma1 L).map (mapGL ℝ)) k) {z : ℂ} (hz : (k : ℝ) / 2 + 1 < z.re) :
    ModularForm.L hk0 F z = LSeries (fun n ↦ (qExpansion 1 F).coeff n) z := by
  have h := CuspForm.LSeries_qExpansion_coeff_eq hk0 F hz
  simpa [CongruenceSubgroup.strictWidthInfty_Gamma1] using h.symm

private theorem cuspForm_LSeriesSummable_of_re_gt {L : ℕ} [NeZero L] {k : ℤ}
    (F : CuspForm ((Gamma1 L).map (mapGL ℝ)) k) {z : ℂ} (hz : (k : ℝ) / 2 + 1 < z.re) :
    LSeriesSummable (fun n ↦ (qExpansion 1 F).coeff n) z := by
  have hhalf : ((k : ℝ) + 1) / 2 < z.re := by linarith
  have h := CuspForm.LSeriesSummable_qExpansion_coeff F hhalf
  rwa [CongruenceSubgroup.strictWidthInfty_Gamma1 L] at h

/-- **Zero-form vanishing of `ModularForm.L`**: on $\Gamma_1(L)$, the entire $L$-function of the
zero cusp form of positive weight $k > 0$ vanishes identically across $\mathbb{C}$. -/
@[simp]
theorem cuspForm_L_zero {L : ℕ} [NeZero L] {k : ℤ} (hk0 : 0 < k) (s : ℂ) :
    ModularForm.L hk0 (0 : CuspForm ((Gamma1 L).map (mapGL ℝ)) k) s = 0 := by
  have hfun : ModularForm.L hk0 (0 : CuspForm ((Gamma1 L).map (mapGL ℝ)) k) = 0 := by
    refine eq_of_differentiable_of_eq_on_re_gt ((k : ℝ) / 2 + 1)
      (CuspForm.differentiable_L hk0 0) (differentiable_const 0) fun {z} hz ↦ ?_
    rw [cuspForm_L_eq_LSeries_of_re_gt hk0 0 hz]
    have hcoeff :
        (fun n : ℕ ↦ (qExpansion 1 (0 : CuspForm ((Gamma1 L).map (mapGL ℝ)) k)).coeff n) = 0 := by
      ext n
      change (qExpansion 1 (0 : ℍ → ℂ)).coeff n = 0
      rw [UpperHalfPlane.qExpansion_zero, map_zero]
    rw [hcoeff, LSeries_zero]
  exact congrFun hfun s

/-- **Global additivity of `ModularForm.L`** across $\mathbb{C}$ for $\Gamma_1(L)$ cusp forms of
positive weight $k > 0$. -/
theorem cuspForm_L_add {L : ℕ} [NeZero L] {k : ℤ} (hk0 : 0 < k)
    (F G : CuspForm ((Gamma1 L).map (mapGL ℝ)) k) (s : ℂ) :
    ModularForm.L hk0 (F + G) s = ModularForm.L hk0 F s + ModularForm.L hk0 G s := by
  have hfun : ModularForm.L hk0 (F + G) =
      fun z ↦ ModularForm.L hk0 F z + ModularForm.L hk0 G z := by
    refine eq_of_differentiable_of_eq_on_re_gt ((k : ℝ) / 2 + 1)
      (CuspForm.differentiable_L hk0 (F + G))
      ((CuspForm.differentiable_L hk0 F).add (CuspForm.differentiable_L hk0 G))
      fun {z} hz ↦ ?_
    rw [cuspForm_L_eq_LSeries_of_re_gt hk0 (F + G) hz,
      cuspForm_L_eq_LSeries_of_re_gt hk0 F hz,
      cuspForm_L_eq_LSeries_of_re_gt hk0 G hz]
    have hqadd :=
      ModularForm.qExpansion_add one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map L) F G
    have hcoeff : (fun n : ℕ ↦ (qExpansion 1 ⇑(F + G)).coeff n) =
        (fun n : ℕ ↦ (qExpansion 1 ⇑F).coeff n) + (fun n : ℕ ↦ (qExpansion 1 ⇑G).coeff n) := by
      ext n
      simp only [Pi.add_apply, FunLike.coe_add, hqadd, map_add]
    rw [hcoeff]
    exact LSeries_add (cuspForm_LSeriesSummable_of_re_gt F hz)
      (cuspForm_LSeriesSummable_of_re_gt G hz)
  exact congrFun hfun s

/-- **Global $\mathbb{C}$-scalar linearity of `ModularForm.L`** across $\mathbb{C}$ for
$\Gamma_1(L)$ cusp forms of positive weight $k > 0$. -/
theorem cuspForm_L_smul {L : ℕ} [NeZero L] {k : ℤ} (hk0 : 0 < k) (c : ℂ)
    (F : CuspForm ((Gamma1 L).map (mapGL ℝ)) k) (s : ℂ) :
    ModularForm.L hk0 (c • F) s = c * ModularForm.L hk0 F s := by
  have hfun : ModularForm.L hk0 (c • F) = fun z ↦ c * ModularForm.L hk0 F z := by
    refine eq_of_differentiable_of_eq_on_re_gt ((k : ℝ) / 2 + 1)
      (CuspForm.differentiable_L hk0 (c • F))
      ((CuspForm.differentiable_L hk0 F).const_mul c) fun {z} hz ↦ ?_
    rw [cuspForm_L_eq_LSeries_of_re_gt hk0 (c • F) hz,
      cuspForm_L_eq_LSeries_of_re_gt hk0 F hz]
    have hqsmul :=
      ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map L) c F
    have hcoeff : (fun n : ℕ ↦ (qExpansion 1 ⇑(c • F)).coeff n) =
        c • fun n : ℕ ↦ (qExpansion 1 ⇑F).coeff n := by
      ext n
      simp only [Pi.smul_apply, FunLike.coe_smul, hqsmul, PowerSeries.coeff_smul, smul_eq_mul]
    rw [hcoeff, LSeries_smul]
  exact congrFun hfun s

/-- **Subtraction linearity of `ModularForm.L`** across $\mathbb{C}$ for $\Gamma_1(L)$ cusp forms
of positive weight $k > 0$. -/
theorem cuspForm_L_sub {L : ℕ} [NeZero L] {k : ℤ} (hk0 : 0 < k)
    (F G : CuspForm ((Gamma1 L).map (mapGL ℝ)) k) (s : ℂ) :
    ModularForm.L hk0 (F - G) s = ModularForm.L hk0 F s - ModularForm.L hk0 G s := by
  have hsub : F - G = F + (-1 : ℂ) • G := by
    ext τ
    simp [sub_eq_add_neg]
  rw [hsub, cuspForm_L_add hk0, cuspForm_L_smul hk0]
  ring

/-- **Finite-sum linearity of `ModularForm.L`** across $\mathbb{C}$ for $\Gamma_1(L)$ cusp forms
of positive weight $k > 0$. -/
theorem cuspForm_L_sum {ι : Type*} {L : ℕ} [NeZero L] {k : ℤ} (hk0 : 0 < k)
    (S : Finset ι) (F : ι → CuspForm ((Gamma1 L).map (mapGL ℝ)) k) (s : ℂ) :
    ModularForm.L hk0 (∑ i ∈ S, F i) s = ∑ i ∈ S, ModularForm.L hk0 (F i) s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, cuspForm_L_zero]
  | @insert i₀ S hi₀ ih =>
    rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀, cuspForm_L_add hk0, ih]

end CuspFormLLinearity

/-! ### 2. Additive-Translate Cusp Forms and General Discrete Fourier Period Unfolding -/

section AdditiveTranslates

/-- **Additive-translate cusp form**: for $f \in S_k(\Gamma_1(N))$ and residue class
$a \in \mathbb{Z}/m\mathbb{Z}$ with $N m \mid L$ and $m^2 \mid L$, the rational cusp translate
$\tau \mapsto f(\tau + a / m)$ restricted to level $\Gamma_1(L)$. -/
@[expose] def translateCuspForm {N m L : ℕ} {k : ℤ} (hNL : N * m ∣ L) (hML : m * m ∣ L)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (a : ZMod m) :
    CuspForm ((Gamma1 L).map (mapGL ℝ)) k :=
  CuspForm.restrict (TauCeti.Gamma1_map_le_conjAct_upperRightHom hNL hML (a.val : ℤ))
    (CuspForm.translate f (upperRightHom (((a.val : ℤ) : ℝ) / (m : ℝ))))

/-- Pointwise evaluation of `translateCuspForm` on the upper half-plane $\mathbb{H}$. -/
@[simp]
theorem translateCuspForm_apply {N m L : ℕ} {k : ℤ} (hNL : N * m ∣ L) (hML : m * m ∣ L)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (a : ZMod m) (τ : ℍ) :
    translateCuspForm hNL hML f a τ = f (((a.val : ℝ) / (m : ℝ)) +ᵥ τ) := by
  simp only [translateCuspForm, _root_.CuspForm.coe_restrict, _root_.CuspForm.coe_translate,
    ModularForm.slash_upperRightHom_apply, Int.cast_natCast]

/-- At residue $0 \in \mathbb{Z}/m\mathbb{Z}$, `translateCuspForm` agrees pointwise on $\mathbb{H}$
with the untwisted cusp form $f$. -/
theorem translateCuspForm_zero_apply {N m L : ℕ} {k : ℤ}
    (hNL : N * m ∣ L) (hML : m * m ∣ L)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (τ : ℍ) :
    translateCuspForm hNL hML f 0 τ = f τ := by
  rw [translateCuspForm_apply, ZMod.val_zero, Nat.cast_zero, zero_div, zero_vadd]

/-- **Discrete-Fourier decomposition of `CuspForm.twist`**: for any $\Phi : \mathbb{Z}/m\mathbb{Z}
\to \mathbb{C}$, `CuspForm.twist Φ hNL hML f` equals $m^{-1} \sum_{a} (\mathcal{F}\Phi)(a)
\cdot \mathrm{translateCuspForm}(f, a)$ inside $S_k(\Gamma_1(L))$. -/
theorem twist_eq_sum_translate {N m L : ℕ} [NeZero m] {k : ℤ}
    (Φ : ZMod m → ℂ) (hNL : N * m ∣ L) (hML : m * m ∣ L)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    CuspForm.twist Φ hNL hML f =
      (m : ℂ)⁻¹ • ∑ a : ZMod m, 𝓕 Φ a • translateCuspForm hNL hML f a := by
  ext τ
  simp [CuspForm.twist_apply, translateCuspForm_apply]

/-- **Mellin–cusp evaluation of a single additive translate**: for $k > 0$ and $j \ge 1$, the
geodesic period integral $\int_0^{i\infty} f(\tau + a / m) \tau^{j - 1}\,d\tau$ equals
$\Gamma(j) / (-2\pi i)^j \cdot L(\mathrm{translateCuspForm}(f, a), j)$. -/
theorem cuspIntegral_translate_eq_L {N m L : ℕ} [NeZero L] {k : ℤ} (hk0 : 0 < k)
    (hNL : N * m ∣ L) (hML : m * m ∣ L) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    (a : ZMod m) {j : ℕ} (hj_lo : 1 ≤ j) :
    TauCeti.cuspIntegral
        (fun τ : ℍ ↦ f (((a.val : ℝ) / (m : ℝ)) +ᵥ τ) * (τ : ℂ) ^ (j - 1))
        ((0 : ℚ) : OnePoint ℚ) ∞ =
      (Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j) *
        ModularForm.L hk0 (translateCuspForm hNL hML f a) (j : ℂ) := by
  have hfun :
      (fun τ : ℍ ↦ f (((a.val : ℝ) / (m : ℝ)) +ᵥ τ) * (τ : ℂ) ^ (j - 1)) =
        fun τ : ℍ ↦ translateCuspForm hNL hML f a τ * (τ : ℂ) ^ (j - 1) := by
    funext τ
    rw [translateCuspForm_apply]
  rw [hfun,
    TauCeti.cuspIntegral_mul_pow_zero_infty_eq_L hk0 (translateCuspForm hNL hML f a) (j - 1)]
  have hj_nat : j - 1 + 1 = j := Nat.sub_add_cancel hj_lo
  have hj_cast : ((j - 1 : ℕ) + 1 : ℂ) = (j : ℂ) := by
    exact_mod_cast hj_nat
  rw [hj_nat, hj_cast, ← hj_cast, Complex.Gamma_nat_eq_factorial]

/-- **General discrete-Fourier period unfolding** (valid without character primitivity): for any
$\Phi : \mathbb{Z}/m\mathbb{Z} \to \mathbb{C}$, $k > 0$, and $j \ge 1$, the Fourier-weighted sum of
translate cusp periods equals $m \cdot (\Gamma(j) / (-2\pi i)^j) \cdot L(f \otimes \Phi, j)$. -/
theorem dft_sum_cuspIntegral_eq_twist_L {N m L : ℕ} [NeZero m] [NeZero L] {k : ℤ}
    (hk0 : 0 < k) (Φ : ZMod m → ℂ) (hNL : N * m ∣ L) (hML : m * m ∣ L)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) {j : ℕ} (hj_lo : 1 ≤ j) :
    ∑ a : ZMod m, 𝓕 Φ a *
        TauCeti.cuspIntegral
          (fun τ : ℍ ↦ f (((a.val : ℝ) / (m : ℝ)) +ᵥ τ) * (τ : ℂ) ^ (j - 1))
          ((0 : ℚ) : OnePoint ℚ) ∞ =
      (m : ℂ) * (Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j) *
        ModularForm.L hk0 (CuspForm.twist Φ hNL hML f) (j : ℂ) := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  calc
    ∑ a : ZMod m, 𝓕 Φ a *
        TauCeti.cuspIntegral
          (fun τ : ℍ ↦ f (((a.val : ℝ) / (m : ℝ)) +ᵥ τ) * (τ : ℂ) ^ (j - 1))
          ((0 : ℚ) : OnePoint ℚ) ∞ =
        (Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j) *
          ∑ a : ZMod m, 𝓕 Φ a *
            ModularForm.L hk0 (translateCuspForm hNL hML f a) (j : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [cuspIntegral_translate_eq_L hk0 hNL hML f a hj_lo]
      ring
    _ = (Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j) *
          ModularForm.L hk0
            (∑ a : ZMod m, 𝓕 Φ a • translateCuspForm hNL hML f a) (j : ℂ) := by
      congr 1
      rw [cuspForm_L_sum hk0]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [cuspForm_L_smul hk0]
    _ = (m : ℂ) * (Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j) *
          ModularForm.L hk0 (CuspForm.twist Φ hNL hML f) (j : ℂ) := by
      rw [twist_eq_sum_translate Φ hNL hML f, cuspForm_L_smul hk0]
      set G := Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j
      set LV := ModularForm.L hk0 (∑ a : ZMod m, 𝓕 Φ a • translateCuspForm hNL hML f a) (j : ℂ)
      have hmul : (m : ℂ) * (m : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hm
      linear_combination -G * LV * hmul

end AdditiveTranslates

/-! ### 3. Primitive Gauss-Sum Inversion and Birch Cusp Unfolding
(`birch_primitiveTwist_period_eq_LValue`) -/

section PrimitiveBirchUnfolding

/-- **Birch additive-twist period sum**: for a cusp form $f \in S_k(\Gamma_1(N))$, Dirichlet
character $\chi \bmod m$ ($m \ne 0$), and integer $j \ge 1$, the $\chi^{-1}$-weighted finite sum of
periods $\sum_{a \bmod m} \chi^{-1}(a) \int_0^{i\infty} f(\tau + a / m) \tau^{j - 1}\,d\tau$. -/
@[expose]
def additiveTwistPeriodSum {N m : ℕ} [NeZero m] {k : ℤ} (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    (χ : DirichletCharacter ℂ m) (j : ℕ) : ℂ :=
  ∑ a : ZMod m, χ⁻¹ a *
    TauCeti.cuspIntegral
      (fun τ : ℍ ↦ f (((a.val : ℝ) / (m : ℝ)) +ᵥ τ) * (τ : ℂ) ^ (j - 1))
      ((0 : ℚ) : OnePoint ℚ) ∞

/-- Definitional expansion of `additiveTwistPeriodSum`. -/
theorem additiveTwistPeriodSum_def {N m : ℕ} [NeZero m] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (χ : DirichletCharacter ℂ m) (j : ℕ) :
    additiveTwistPeriodSum f χ j =
      ∑ a : ZMod m, χ⁻¹ a *
        TauCeti.cuspIntegral
          (fun τ : ℍ ↦ f (((a.val : ℝ) / (m : ℝ)) +ᵥ τ) * (τ : ℂ) ^ (j - 1))
          ((0 : ℚ) : OnePoint ℚ) ∞ :=
  rfl

/-- **Composite-modulus primitive Gauss-sum product identity**: for any integral domain $R$,
nonzero modulus $m$, primitive Dirichlet character $\chi \bmod m$, and primitive additive character
$e$ on $\mathbb{Z}/m\mathbb{Z}$, one has $\tau(\chi, e) \cdot \tau(\chi^{-1}, e^{-1}) = m$. -/
theorem gaussSum_mul_inv_eq_card {R : Type*} [CommRing R] [IsDomain R]
    {m : ℕ} [NeZero m] {χ : DirichletCharacter R m} (hχ : χ.IsPrimitive)
    {e : AddChar (ZMod m) R} (he : e.IsPrimitive) :
    gaussSum χ e * gaussSum χ⁻¹ e⁻¹ = (m : R) := by
  classical
  have hshift :
      ∑ b : ZMod m, gaussSum χ (e.mulShift b) * e (-b) =
        gaussSum χ e * gaussSum χ⁻¹ e⁻¹ := by
    calc
      ∑ b : ZMod m, gaussSum χ (e.mulShift b) * e (-b) =
          ∑ b : ZMod m, gaussSum χ e * (χ⁻¹ b * e⁻¹ b) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [gaussSum_mulShift_of_isPrimitive e hχ b, AddChar.inv_apply]
        ring
      _ = gaussSum χ e * gaussSum χ⁻¹ e⁻¹ := by
        rw [← Finset.mul_sum]
        rfl
  rw [← hshift]
  calc
    ∑ b : ZMod m, gaussSum χ (e.mulShift b) * e (-b) =
        ∑ b : ZMod m, ∑ c : ZMod m, χ c * (e (b * c) * e (-b)) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [gaussSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [AddChar.mulShift_apply, mul_assoc]
    _ = ∑ c : ZMod m, χ c * ∑ b : ZMod m, (e.mulShift (c - 1)) b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← AddChar.map_add_eq_mul, AddChar.mulShift_apply]
      have harg : b * c + -b = (c - 1) * b := by ring
      rw [harg]
    _ = ∑ c : ZMod m, if c = 1 then (m : R) else 0 := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      split_ifs with hc
      · subst hc
        simp [ZMod.card]
      · rw [AddChar.sum_eq_zero_of_ne_one (he (sub_ne_zero.mpr hc)), mul_zero]
    _ = (m : R) := by simp

/-- **Nonvanishing of the inverse-character Gauss sum** $\tau(\chi^{-1}) =
\mathrm{gaussSum}\,\chi^{-1}\,\mathrm{stdAddChar}$ for every primitive $\chi \bmod m$. -/
theorem gaussSum_inv_stdAddChar_ne_zero {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) :
    gaussSum χ⁻¹ ZMod.stdAddChar ≠ 0 := by
  intro hzero
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hprod := gaussSum_mul_inv_eq_card hχ.inv (ZMod.isPrimitive_stdAddChar m)
  rw [hzero, zero_mul] at hprod
  exact hm hprod.symm

/-- **Birch's Gauss-sum identity in $S_k(\Gamma_1(L))$**: for any primitive Dirichlet character
$\chi \bmod m$, scaling `CuspForm.twist χ hNL hML f` by $\tau(\chi^{-1})$ yields the linear
combination $\sum_{a \bmod m} \chi^{-1}(a) f(\cdot + a / m)$ inside $S_k(\Gamma_1(L))$. -/
theorem gaussSum_smul_twist_eq_sum {N m L : ℕ} [NeZero m] {k : ℤ}
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hNL : N * m ∣ L) (hML : m * m ∣ L)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    gaussSum χ⁻¹ ZMod.stdAddChar • CuspForm.twist χ hNL hML f =
      ∑ a : ZMod m, χ⁻¹ a • translateCuspForm hNL hML f a := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hminv : (m : ℂ) * (m : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hm
  have hprod := gaussSum_mul_inv_eq_card hχ (ZMod.isPrimitive_stdAddChar m)
  rw [gaussSum_inv_right] at hprod
  ext τ
  simp only [CuspForm.twist_apply, translateCuspForm_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hχ.fourierTransform_eq_inv_mul_gaussSum]
  have ha : χ⁻¹ (-a) = χ⁻¹ (-1) * χ⁻¹ a := by
    rw [← map_mul, neg_one_mul]
  rw [ha]
  set va := f (((a.val : ℝ) / (m : ℝ)) +ᵥ τ)
  linear_combination ((m : ℂ)⁻¹ * χ⁻¹ a * va) * hprod + (χ⁻¹ a * va) * hminv

/-- **General cusp-form Birch–Rankin–Selberg unfolding**: for any cusp form $f \in S_k(\Gamma_1(N))$
of positive weight $k > 0$, admissible twist level $L$ ($N m \mid L$, $m^2 \mid L$), primitive
character $\chi \bmod m$, and integer $j \ge 1$, `additiveTwistPeriodSum f χ j` equals
$\tau(\chi^{-1}) (\Gamma(j) / (-2\pi i)^j) L(f \otimes \chi, j)$. -/
theorem birch_periodSum_eq_twist_L {N m L : ℕ} [NeZero m] [NeZero L]
    {k : ℤ} (hk0 : 0 < k) (hNL : N * m ∣ L) (hML : m * m ∣ L)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) {j : ℕ} (hj_lo : 1 ≤ j) :
    additiveTwistPeriodSum f χ j =
      gaussSum χ⁻¹ ZMod.stdAddChar *
        (Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j) *
        ModularForm.L hk0 (CuspForm.twist χ hNL hML f) (j : ℂ) := by
  rw [additiveTwistPeriodSum_def]
  calc
    ∑ a : ZMod m, χ⁻¹ a *
        TauCeti.cuspIntegral
          (fun τ : ℍ ↦ f (((a.val : ℝ) / (m : ℝ)) +ᵥ τ) * (τ : ℂ) ^ (j - 1))
          ((0 : ℚ) : OnePoint ℚ) ∞ =
        (Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j) *
          ∑ a : ZMod m, χ⁻¹ a *
            ModularForm.L hk0 (translateCuspForm hNL hML f a) (j : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [cuspIntegral_translate_eq_L hk0 hNL hML f a hj_lo]
      ring
    _ = (Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j) *
          ModularForm.L hk0
            (∑ a : ZMod m, χ⁻¹ a • translateCuspForm hNL hML f a) (j : ℂ) := by
      congr 1
      rw [cuspForm_L_sum hk0]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [cuspForm_L_smul hk0]
    _ = (Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j) *
          ModularForm.L hk0
            (gaussSum χ⁻¹ ZMod.stdAddChar • CuspForm.twist χ hNL hML f) (j : ℂ) := by
      rw [gaussSum_smul_twist_eq_sum hχ hNL hML f]
    _ = gaussSum χ⁻¹ ZMod.stdAddChar *
          (Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j) *
          ModularForm.L hk0 (CuspForm.twist χ hNL hML f) (j : ℂ) := by
      rw [cuspForm_L_smul hk0]
      ring

private theorem gamma_div_two_pi_I_pow_ne_zero {j : ℕ} (hj_lo : 1 ≤ j) :
    Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j ≠ 0 := by
  have hj1 : ((j - 1 : ℕ) + 1 : ℂ) = (j : ℂ) := by
    exact_mod_cast Nat.sub_add_cancel hj_lo
  rw [← hj1, Complex.Gamma_nat_eq_factorial]
  refine div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - 1))) (pow_ne_zero j ?_)
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

/-- **Nonvanishing equivalence**: for any primitive Dirichlet character $\chi \bmod m$, positive
weight $k > 0$, and integer $j \ge 1$, `additiveTwistPeriodSum f χ j` is nonzero if and only if
`ModularForm.L hk0 (CuspForm.twist χ hNL hML f) (j : ℂ) ≠ 0`. -/
theorem birch_periodSum_ne_zero_iff {N m L : ℕ} [NeZero m] [NeZero L] {k : ℤ}
    (hk0 : 0 < k) (hNL : N * m ∣ L) (hML : m * m ∣ L)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) {j : ℕ} (hj_lo : 1 ≤ j) :
    additiveTwistPeriodSum f χ j ≠ 0 ↔
      ModularForm.L hk0 (CuspForm.twist χ hNL hML f) (j : ℂ) ≠ 0 := by
  rw [birch_periodSum_eq_twist_L hk0 hNL hML f hχ hj_lo, mul_ne_zero_iff]
  exact and_iff_right (mul_ne_zero (gaussSum_inv_stdAddChar_ne_zero hχ)
    (gamma_div_two_pi_I_pow_ne_zero hj_lo))

/-- **EisensteinKroneckerValue Main Theorem**: Birch–Rankin–Selberg additive-twist
cusp-integral unfolding for primitive Dirichlet characters $\chi \bmod m$, relating finite
cusp-translate period sums of $f$ for $k > 0$ and $j \ge 1$ to `ModularForm.L` of `f.twist χ`. -/
theorem birch_primitiveTwist_period_eq_LValue {N m : ℕ} [NeZero N] [NeZero m] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk0 : 0 < (k : ℤ))
    {j : ℕ} (hj_lo : 1 ≤ j)
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) :
    ∑ a : ZMod m, χ⁻¹ a *
        TauCeti.cuspIntegral
          (fun τ : ℍ ↦ f.toCuspForm (((a.val : ℝ) / (m : ℝ)) +ᵥ τ) * (τ : ℂ) ^ (j - 1))
          ((0 : ℚ) : OnePoint ℚ) ∞ =
      gaussSum χ⁻¹ ZMod.stdAddChar *
        (Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j) *
        ModularForm.L hk0
          (CuspForm.twist χ (⟨m, by ring⟩ : N * m ∣ N * (m * m))
            (dvd_mul_left (m * m) N) f.toCuspForm) (j : ℂ) := by
  rw [← additiveTwistPeriodSum_def]
  exact birch_periodSum_eq_twist_L hk0
    (⟨m, by ring⟩ : N * m ∣ N * (m * m)) (dvd_mul_left (m * m) N) f.toCuspForm hχ hj_lo

end PrimitiveBirchUnfolding

/-! ### 4. Ramanujan $\Delta$ Ground Witnesses and Imprimitivity Sharpness -/

section RamanujanWitnessesAndSharpness

/-- **Ramanujan's discriminant newform** $\Delta \in \mathrm{Newform}\ 1\ 12$ of level $1$ and
weight $12$. -/
@[expose] def ramanujanDeltaNewform : HeckeRing.GL2.Newform 1 (12 : ℤ) where
  toCuspForm := TauCeti.discriminantEigenform.toCuspForm
  χ := TauCeti.discriminantEigenform.χ
  mem_charSpace := TauCeti.discriminantEigenform.mem_charSpace
  eigenvalue n _ := TauCeti.discriminantEigenform.eigenvalue n
  isEigen n _ := TauCeti.discriminantEigenform.isEigen n
  ne_zero := TauCeti.discriminantEigenform.ne_zero
  isNew := TauCeti.cuspFormsNew_one (k := 12) ▸ Submodule.mem_top
  isNorm := by
    simpa using ModularForm.discriminant_qExpansion_coeff_one

/-- Underlying cusp form of `ramanujanDeltaNewform`. -/
@[simp]
theorem ramanujanDeltaNewform_toCuspForm :
    ramanujanDeltaNewform.toCuspForm = TauCeti.discriminantEigenform.toCuspForm :=
  rfl

/-- Uniqueness of `ramanujanDeltaNewform` in `HeckeRing.GL2.Newform 1 12`. -/
theorem ramanujanDeltaNewform_unique (g : HeckeRing.GL2.Newform 1 (12 : ℤ)) :
    g = ramanujanDeltaNewform :=
  HeckeRing.GL2.Newform.ext (TauCeti.eq_discriminantEigenform_toCuspForm_of_coeff_one g.isNorm)

/-- **Complex Legendre Dirichlet character** $\chi_p : (\mathbb{Z}/p\mathbb{Z}) \to \mathbb{C}$
obtained by pushing `quadraticChar (ZMod p)` into $\mathbb{C}$ for a prime $p$. -/
@[expose] def legendreDirichletChar (p : ℕ) [Fact p.Prime] : DirichletCharacter ℂ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

/-- For every odd prime $p \ne 2$, `legendreDirichletChar p` is nonprincipal. -/
theorem legendreDirichletChar_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreDirichletChar p ≠ 1 := by
  have hchar : ringChar ℂ ≠ 2 := by
    rw [ringChar.eq_zero]
    norm_num
  rw [legendreDirichletChar]
  exact DirichletCharacter.quadraticChar_ringHomComp_ne_one hchar hp2

/-- For every odd prime $p \ne 2$, `legendreDirichletChar p` is a primitive Dirichlet character of
conductor $p$. -/
theorem isPrimitive_legendreChar {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (legendreDirichletChar p).IsPrimitive := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hchar : ringChar ℂ ≠ 2 := by
    rw [ringChar.eq_zero]
    norm_num
  rw [legendreDirichletChar, DirichletCharacter.isPrimitive_def]
  have hcond :=
    DirichletCharacter.conductor_changeLevel_quadraticChar (R := ℂ) hchar hp2 (dvd_refl p)
  rwa [DirichletCharacter.changeLevel_self] at hcond

private def deltaPrimeTwistEigenform (p : ℕ) [Fact p.Prime]
    (ψ : DirichletCharacter ℂ p) : HeckeRing.GL2.Eigenform (1 * (p * p)) (12 : ℤ) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (1 * (p * p)) := ⟨mul_ne_zero one_ne_zero (mul_ne_zero hp.ne_zero hp.ne_zero)⟩
  let hNL : 1 * p ∣ 1 * (p * p) := ⟨p, by ring⟩
  let hML : p * p ∣ 1 * (p * p) := dvd_mul_left (p * p) 1
  let gΔ := ramanujanDeltaNewform.toCuspForm
  let F : CuspForm ((Gamma1 (1 * (p * p))).map (mapGL ℝ)) (12 : ℤ) :=
    CuspForm.twist ψ hNL hML gΔ
  let χL :=
    TauCeti.discriminantEigenform.χ.comp (ZMod.unitsMap (dvd_of_mul_right_dvd hNL)) *
      (ψ.toUnitHom.comp (ZMod.unitsMap (dvd_of_mul_left_dvd hML))) ^ 2
  have hmem : F ∈ TauCeti.cuspFormCharSpace (12 : ℤ) χL :=
    CuspForm.twist_mem_cuspFormCharSpace ψ hNL hML TauCeti.discriminantEigenform.mem_charSpace
  have hcoeff1 : (qExpansion 1 F).coeff 1 = 1 := by
    rw [CuspForm.qExpansion_twist_coeff ψ hNL hML gΔ 1]
    have hτ1 : (qExpansion 1 gΔ).coeff 1 = 1 := ramanujanDeltaNewform.isNorm
    rw [Nat.cast_one, map_one, hτ1, mul_one]
  have hne : F ≠ 0 := by
    intro h0
    rw [h0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero] at hcoeff1
    exact zero_ne_one hcoeff1
  refine HeckeRing.GL2.Eigenform.ofForallPrime hmem hne fun q hq ↦ ?_
  have : NeZero q := ⟨hq.ne_zero⟩
  by_cases hqp : q = p
  · subst hqp
    have hdvd : q ∣ 1 * (q * q) := ⟨q, by ring⟩
    refine ⟨0, Subtype.ext ?_⟩
    rw [coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 (12 : ℤ) χL hq ⟨F, hmem⟩]
    change heckeTCuspNat (12 : ℤ) q F = (0 : ℂ) • F
    rw [← heckeUCuspNat_eq_heckeTCuspNat (12 : ℤ) hq hdvd,
      heckeUCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul (12 : ℤ) hq hdvd 0]
    intro r
    rw [zero_mul, CuspForm.qExpansion_twist_coeff ψ hNL hML gΔ (q * r)]
    have hnonunit : ¬ IsUnit (((q * r : ℕ) : ZMod q)) := by
      rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
      exact not_isUnit_zero
    rw [ψ.map_nonunit hnonunit, zero_mul]
  · have hcop_p : q.Coprime p :=
      hq.coprime_iff_not_dvd.mpr fun h ↦ hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
    have hcop_L : q.Coprime (1 * (p * p)) := by
      rw [one_mul]
      exact hcop_p.mul_right hcop_p
    refine ⟨ψ q * TauCeti.discriminantEigenform.eigenvalue ⟨q, hq.pos⟩, Subtype.ext ?_⟩
    rw [coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 (12 : ℤ) χL hq ⟨F, hmem⟩,
      Submodule.coe_smul]
    exact CuspForm.heckeTCuspNat_twist_eq_smul ψ hNL hML
      TauCeti.discriminantEigenform.mem_charSpace hq hcop_L
      (TauCeti.discriminantEigenform.heckeTCuspNat_eq_eigenvalue_smul hq)

private theorem deltaPrimeTwistEigenform_toCuspForm (p : ℕ) [Fact p.Prime]
    (ψ : DirichletCharacter ℂ p) :
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    (deltaPrimeTwistEigenform p ψ).toCuspForm =
      CuspForm.twist ψ (⟨p, by ring⟩ : 1 * p ∣ 1 * (p * p))
        (dvd_mul_left (p * p) 1) ramanujanDeltaNewform.toCuspForm := by
  dsimp only [deltaPrimeTwistEigenform]
  rw [HeckeRing.GL2.Eigenform.ofForallPrime_toCuspForm]

private theorem deltaPrimeTwistEigenform_coeff_one (p : ℕ) [Fact p.Prime]
    (ψ : DirichletCharacter ℂ p) :
    (qExpansion 1 (deltaPrimeTwistEigenform p ψ).toCuspForm).coeff 1 = 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [deltaPrimeTwistEigenform_toCuspForm,
    CuspForm.qExpansion_twist_coeff ψ _ _ ramanujanDeltaNewform.toCuspForm 1,
    Nat.cast_one, map_one, ramanujanDeltaNewform.isNorm, mul_one]

/-- **Euler-product nonvanishing on prime-modulus twists of $\Delta$**: for every prime $p$ and
character $\psi \bmod p$, the critical $L$-value $L(\Delta \otimes \psi, 11)$ is nonzero. -/
theorem L_twist_delta_prime_ne_zero (p : ℕ) [Fact p.Prime] [NeZero p]
    (ψ : DirichletCharacter ℂ p) :
    ModularForm.L (by norm_num : (0 : ℤ) < (12 : ℕ))
      (CuspForm.twist ψ (⟨p, by ring⟩ : 1 * p ∣ 1 * (p * p))
        (dvd_mul_left (p * p) 1) ramanujanDeltaNewform.toCuspForm) (11 : ℂ) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (1 * (p * p)) := ⟨mul_ne_zero one_ne_zero (mul_ne_zero hp.ne_zero hp.ne_zero)⟩
  have htw :
      CuspForm.twist ψ (⟨p, by ring⟩ : 1 * p ∣ 1 * (p * p))
        (dvd_mul_left (p * p) 1) ramanujanDeltaNewform.toCuspForm =
        (deltaPrimeTwistEigenform p ψ).toCuspForm :=
    (deltaPrimeTwistEigenform_toCuspForm p ψ).symm
  rw [htw]
  exact (deltaPrimeTwistEigenform p ψ).L_ne_zero_of_lt_re (by norm_num) (by norm_num)

/-- **Unconditional non-trivial primitive ground witness for
`birch_primitiveTwist_period_eq_LValue`**: for every odd
prime $p \ne 2$, evaluating `birch_primitiveTwist_period_eq_LValue` at Ramanujan's newform $\Delta$
($N = 1$, $k = 12$),
critical integer $j = 11$ ($1 \le 11 \le 11$), and primitive quadratic character
`legendreDirichletChar p` yields an identity between two strictly nonzero complex numbers. -/
theorem delta_birch_legendre_ne_zero {p : ℕ} [Fact p.Prime] [NeZero p]
    (hp2 : p ≠ 2) :
    additiveTwistPeriodSum ramanujanDeltaNewform.toCuspForm (legendreDirichletChar p) 11 =
        gaussSum (legendreDirichletChar p)⁻¹ ZMod.stdAddChar *
          (Complex.Gamma ((11 : ℕ) : ℂ) / (-2 * Real.pi * Complex.I) ^ 11) *
          ModularForm.L (by norm_num : (0 : ℤ) < (12 : ℕ))
            (CuspForm.twist (legendreDirichletChar p) (⟨p, by ring⟩ : 1 * p ∣ 1 * (p * p))
              (dvd_mul_left (p * p) 1) ramanujanDeltaNewform.toCuspForm) ((11 : ℕ) : ℂ) ∧
      additiveTwistPeriodSum ramanujanDeltaNewform.toCuspForm (legendreDirichletChar p) 11 ≠ 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (1 * (p * p)) := ⟨mul_ne_zero one_ne_zero (mul_ne_zero hp.ne_zero hp.ne_zero)⟩
  have hprim := isPrimitive_legendreChar hp2
  refine ⟨?_, ?_⟩
  · rw [additiveTwistPeriodSum_def]
    exact birch_primitiveTwist_period_eq_LValue (j := 11) ramanujanDeltaNewform
      (by norm_num) (by norm_num) hprim
  · rw [birch_periodSum_ne_zero_iff (by norm_num) (⟨p, by ring⟩ : 1 * p ∣ 1 * (p * p))
      (dvd_mul_left (p * p) 1) ramanujanDeltaNewform.toCuspForm hprim (by norm_num)]
    have h11 : ((11 : ℕ) : ℂ) = (11 : ℂ) := by norm_num
    rw [h11]
    exact L_twist_delta_prime_ne_zero p (legendreDirichletChar p)

/-- Concrete specialization of `delta_birch_legendre_ne_zero` at the odd prime $p = 3$, giving a
closed $0$-binder witness with nonzero Birch period sum. -/
theorem delta_birch_mod_three_ne_zero :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    additiveTwistPeriodSum ramanujanDeltaNewform.toCuspForm (legendreDirichletChar 3) 11 ≠ 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (delta_birch_legendre_ne_zero (p := 3) (by norm_num)).2

private theorem sum_zmod_two (g : ZMod 2 → ℂ) : ∑ a : ZMod 2, g a = g 0 + g 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ, ZMod.card 2, Finset.card_pair zero_ne_one])).symm
  rw [huniv, Finset.sum_pair zero_ne_one]

private theorem stdAddChar_one_mod_two : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
  have hcoe : (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) := (Int.cast_one).symm
  rw [hcoe, ZMod.stdAddChar_coe]
  have hexp : (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / (2 : ℕ) : ℂ) = Real.pi * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_pi_mul_I]

private theorem gaussSum_triv_mod_two :
    gaussSum (1 : DirichletCharacter ℂ 2)⁻¹ ZMod.stdAddChar = -1 := by
  rw [inv_one, gaussSum, sum_zmod_two]
  rw [(1 : DirichletCharacter ℂ 2).map_nonunit not_isUnit_zero, zero_mul, zero_add,
    MulChar.one_apply isUnit_one, one_mul]
  exact stdAddChar_one_mod_two

private theorem dft_triv_mod_two_zero : 𝓕 (⇑(1 : DirichletCharacter ℂ 2)) (0 : ZMod 2) = 1 := by
  rw [ZMod.dft_apply, sum_zmod_two]
  simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, smul_eq_mul, one_mul]
  rw [(1 : DirichletCharacter ℂ 2).map_nonunit not_isUnit_zero, zero_add,
    MulChar.one_apply isUnit_one]

private theorem dft_triv_mod_two_one : 𝓕 (⇑(1 : DirichletCharacter ℂ 2)) (1 : ZMod 2) = -1 := by
  rw [ZMod.dft_apply, sum_zmod_two]
  have hneg1 : -(1 : ZMod 2) = (1 : ZMod 2) := by
    refine neg_eq_iff_add_eq_zero.mpr ?_
    have h2 : (1 : ZMod 2) + 1 = ((2 : ℕ) : ZMod 2) := by norm_num
    rw [h2, ZMod.natCast_self 2]
  simp only [neg_zero, AddChar.map_zero_eq_one, mul_one, smul_eq_mul]
  rw [(1 : DirichletCharacter ℂ 2).map_nonunit not_isUnit_zero, mul_zero, zero_add,
    hneg1, MulChar.one_apply isUnit_one, mul_one]
  exact stdAddChar_one_mod_two

private theorem ofUnitHom_one_eq {M : ℕ} :
    (MulChar.ofUnitHom (1 : (ZMod M)ˣ →* ℂˣ) : DirichletCharacter ℂ M) = 1 := by
  refine MulChar.equivToUnitHom.symm_apply_eq.mpr ?_
  ext u
  simp

private theorem deltaPrimeTwistEigenform_two_one_χ :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (deltaPrimeTwistEigenform 2 (1 : DirichletCharacter ℂ 2)).χ = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only [deltaPrimeTwistEigenform]
  rw [HeckeRing.GL2.Eigenform.ofForallPrime_χ]
  ext u
  simp [TauCeti.discriminantEigenform_χ]

private theorem L_ramanujanDelta_eleven_eq_euler_two_mul_twist :
    ModularForm.L (by norm_num : (0 : ℤ) < (12 : ℕ))
        ramanujanDeltaNewform.toCuspForm (11 : ℂ) =
      ((1 - (-24 : ℂ) * (2 : ℂ) ^ (-(11 : ℂ)) +
          (2 : ℂ) ^ (11 : ℤ) * (2 : ℂ) ^ (-2 * (11 : ℂ)))⁻¹) *
        ModularForm.L (by norm_num : (0 : ℤ) < (12 : ℕ))
          (CuspForm.twist (1 : DirichletCharacter ℂ 2) (⟨2, by ring⟩ : 1 * 2 ∣ 1 * (2 * 2))
            (dvd_mul_left (2 * 2) 1) ramanujanDeltaNewform.toCuspForm) (11 : ℂ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let hk0 : (0 : ℤ) < (12 : ℕ) := by norm_num
  let E_two := deltaPrimeTwistEigenform 2 (1 : DirichletCharacter ℂ 2)
  have hprod_delta := ramanujanDeltaNewform.L_eulerProduct_hasProd hk0 (s := (11 : ℂ)) (by norm_num)
  have hprod_two :=
    E_two.L_eulerProduct_hasProd (deltaPrimeTwistEigenform_coeff_one 2 1) hk0
      (s := (11 : ℂ)) (by norm_num)
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  let c₂ : ℂ :=
    (1 - (-24 : ℂ) * (2 : ℂ) ^ (-(11 : ℂ)) + (2 : ℂ) ^ (11 : ℤ) * (2 : ℂ) ^ (-2 * (11 : ℂ)))⁻¹
  have hite : HasProd (fun p : Nat.Primes ↦ if p = p₂ then c₂ else 1) c₂ :=
    hasProd_ite_eq p₂ c₂
  have hmul := hite.mul hprod_two
  have hfun_eq :
      (fun p : Nat.Primes ↦
        (if p = p₂ then c₂ else 1) *
          (1 - (qExpansion 1 E_two.toCuspForm).coeff (p : ℕ) * ((p : ℕ) : ℂ) ^ (-(11 : ℂ)) +
            (MulChar.ofUnitHom E_two.χ : DirichletCharacter ℂ (1 * (2 * 2))) (p : ℕ) *
              ((p : ℕ) : ℂ) ^ ((12 : ℤ) - 1) * ((p : ℕ) : ℂ) ^ (-2 * (11 : ℂ)))⁻¹) =
      fun p : Nat.Primes ↦
        (1 - (qExpansion 1 ramanujanDeltaNewform.toCuspForm).coeff (p : ℕ) *
            ((p : ℕ) : ℂ) ^ (-(11 : ℂ)) +
          ramanujanDeltaNewform.dirichletLift (p : ℕ) *
            ((p : ℕ) : ℂ) ^ ((12 : ℤ) - 1) * ((p : ℕ) : ℂ) ^ (-2 * (11 : ℂ)))⁻¹ := by
    funext p
    have hlift : ramanujanDeltaNewform.dirichletLift (p : ℕ) = 1 := by
      rw [HeckeRing.GL2.Newform.dirichletLift_def]
      have hχ1 : ramanujanDeltaNewform.χ = 1 := TauCeti.discriminantEigenform_χ
      rw [hχ1, ofUnitHom_one_eq, MulChar.one_apply (isUnit_of_subsingleton ((p : ℕ) : ZMod 1))]
    by_cases hp : p = p₂
    · rw [ite_eq_left hp]
      have hp_nat : (p : ℕ) = 2 := congrArg Subtype.val hp
      rw [hp_nat] at hlift ⊢
      have hc_two : (qExpansion 1 E_two.toCuspForm).coeff 2 = 0 := by
        rw [deltaPrimeTwistEigenform_toCuspForm 2 1,
          CuspForm.qExpansion_twist_coeff (1 : DirichletCharacter ℂ 2) _ _
            ramanujanDeltaNewform.toCuspForm 2,
          ZMod.natCast_self 2]
        rw [(1 : DirichletCharacter ℂ 2).map_nonunit not_isUnit_zero, zero_mul]
      have hchar_two :
          (MulChar.ofUnitHom E_two.χ : DirichletCharacter ℂ (1 * (2 * 2))) (2 : ℕ) = 0 := by
        refine MulChar.map_nonunit _ ?_
        change ¬ IsUnit (((2 : ℕ) : ZMod (1 * (2 * 2))))
        rw [ZMod.isUnit_iff_coprime]
        intro hcop
        have hdvd : 2 ∣ Nat.gcd 2 (1 * (2 * 2)) := Nat.dvd_gcd (dvd_refl 2) ⟨2, by ring⟩
        rw [hcop.gcd_eq_one] at hdvd
        norm_num at hdvd
      have htau2 : (qExpansion 1 ramanujanDeltaNewform.toCuspForm).coeff 2 = -24 := by
        rw [ramanujanDeltaNewform_toCuspForm, TauCeti.coe_discriminantEigenform]
        exact TauCeti.ModularForm.discriminant_qExpansion_coeff_two
      rw [hc_two, hchar_two, hlift, htau2]
      norm_num [c₂]
    · rw [ite_eq_right hp, one_mul]
      have hp_ne : (p : ℕ) ≠ 2 := fun hv ↦ hp (Subtype.ext hv)
      have hcop2 : (p : ℕ).Coprime 2 :=
        p.2.coprime_iff_not_dvd.mpr fun hd ↦
          hp_ne ((Nat.prime_dvd_prime_iff_eq p.2 Nat.prime_two).mp hd)
      have hcop4 : (p : ℕ).Coprime (1 * (2 * 2)) := by
        rw [one_mul]
        exact hcop2.mul_right hcop2
      have hc_odd :
          (qExpansion 1 E_two.toCuspForm).coeff (p : ℕ) =
            (qExpansion 1 ramanujanDeltaNewform.toCuspForm).coeff (p : ℕ) := by
        rw [deltaPrimeTwistEigenform_toCuspForm 2 1,
          CuspForm.qExpansion_twist_coeff (1 : DirichletCharacter ℂ 2) _ _
            ramanujanDeltaNewform.toCuspForm (p : ℕ),
          MulChar.one_apply ((ZMod.isUnit_iff_coprime (p : ℕ) 2).mpr hcop2), one_mul]
      have hchar_odd :
          (MulChar.ofUnitHom E_two.χ : DirichletCharacter ℂ (1 * (2 * 2))) (p : ℕ) = 1 := by
        have hEχ : E_two.χ = 1 := deltaPrimeTwistEigenform_two_one_χ
        rw [hEχ, ofUnitHom_one_eq,
          MulChar.one_apply ((ZMod.isUnit_iff_coprime (p : ℕ) (1 * (2 * 2))).mpr hcop4)]
      rw [hc_odd, hchar_odd, hlift]
  rw [hfun_eq] at hmul
  rw [← deltaPrimeTwistEigenform_toCuspForm 2 (1 : DirichletCharacter ℂ 2)]
  exact hprod_delta.unique hmul

/-- **Imprimitivity sharpness (`¬ χ.IsPrimitive`)**: the principal character $\chi = 1 \bmod 2$ is
imprimitive, and at Ramanujan's newform $\Delta$ ($N = 1$, $k = 12$) and critical integer $j = 11$,
Birch's additive-twist cusp-unfolding equality strictly fails. -/
theorem imprimitive_birch_sharpness :
    ¬ (1 : DirichletCharacter ℂ 2).IsPrimitive ∧
      additiveTwistPeriodSum ramanujanDeltaNewform.toCuspForm (1 : DirichletCharacter ℂ 2) 11 ≠
        gaussSum (1 : DirichletCharacter ℂ 2)⁻¹ ZMod.stdAddChar *
          (Complex.Gamma ((11 : ℕ) : ℂ) / (-2 * Real.pi * Complex.I) ^ 11) *
          ModularForm.L (by norm_num : (0 : ℤ) < (12 : ℕ))
            (CuspForm.twist (1 : DirichletCharacter ℂ 2) (⟨2, by ring⟩ : 1 * 2 ∣ 1 * (2 * 2))
              (dvd_mul_left (2 * 2) 1) ramanujanDeltaNewform.toCuspForm) ((11 : ℕ) : ℂ) := by
  refine ⟨?_, ?_⟩
  · rw [DirichletCharacter.isPrimitive_def]
    have hcond : (1 : DirichletCharacter ℂ 2).conductor = 1 :=
      DirichletCharacter.eq_one_iff_conductor_eq_one.mp rfl
    rw [hcond]
    norm_num
  · intro hfalse
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h11cast : ((11 : ℕ) : ℂ) = (11 : ℂ) := by norm_num
    let hk0 : (0 : ℤ) < (12 : ℕ) := by norm_num
    let hNL : 1 * 2 ∣ 1 * (2 * 2) := ⟨2, by ring⟩
    let hML : 2 * 2 ∣ 1 * (2 * 2) := dvd_mul_left (2 * 2) 1
    let g := ramanujanDeltaNewform.toCuspForm
    let C₁₁ := Complex.Gamma (11 : ℂ) / (-2 * Real.pi * Complex.I) ^ 11
    have hC_ne : C₁₁ ≠ 0 := by
      have h := gamma_div_two_pi_I_pow_ne_zero (j := 11) (by norm_num)
      rwa [h11cast] at h
    have hLHS :
        additiveTwistPeriodSum g (1 : DirichletCharacter ℂ 2) 11 =
          C₁₁ * ModularForm.L hk0 (translateCuspForm hNL hML g 1) (11 : ℂ) := by
      rw [additiveTwistPeriodSum_def, inv_one, sum_zmod_two,
        (1 : DirichletCharacter ℂ 2).map_nonunit not_isUnit_zero, zero_mul, zero_add,
        MulChar.one_apply isUnit_one, one_mul]
      have h1 := cuspIntegral_translate_eq_L hk0 hNL hML g 1 (j := 11) (by norm_num)
      rwa [h11cast] at h1
    have hDFT :=
      dft_sum_cuspIntegral_eq_twist_L hk0 (⇑(1 : DirichletCharacter ℂ 2)) hNL hML g
        (j := 11) (by norm_num)
    rw [h11cast] at hDFT hfalse
    have hDFT_lhs :
        (∑ a : ZMod 2, 𝓕 (⇑(1 : DirichletCharacter ℂ 2)) a *
          TauCeti.cuspIntegral
            (fun τ : ℍ ↦ g (((a.val : ℝ) / ((2 : ℕ) : ℝ)) +ᵥ τ) * (τ : ℂ) ^ (11 - 1))
            ((0 : ℚ) : OnePoint ℚ) ∞) =
          C₁₁ * ModularForm.L hk0 g (11 : ℂ) -
            C₁₁ * ModularForm.L hk0 (translateCuspForm hNL hML g 1) (11 : ℂ) := by
      rw [sum_zmod_two, dft_triv_mod_two_zero, dft_triv_mod_two_one, one_mul]
      have h0_int :
          TauCeti.cuspIntegral
              (fun τ : ℍ ↦ g ((((0 : ZMod 2).val : ℝ) / ((2 : ℕ) : ℝ)) +ᵥ τ) * (τ : ℂ) ^ (11 - 1))
              ((0 : ℚ) : OnePoint ℚ) ∞ =
            C₁₁ * ModularForm.L hk0 g (11 : ℂ) := by
        have hfun0 :
            (fun τ : ℍ ↦ g ((((0 : ZMod 2).val : ℝ) / ((2 : ℕ) : ℝ)) +ᵥ τ) * (τ : ℂ) ^ (11 - 1)) =
              fun τ : ℍ ↦ g τ * (τ : ℂ) ^ 10 := by
          funext τ
          rw [ZMod.val_zero, Nat.cast_zero, zero_div, zero_vadd]
        have hγ : (Nat.factorial 10 : ℂ) = Complex.Gamma (11 : ℂ) := by
          rw [show (11 : ℂ) = (10 : ℕ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
        rw [hfun0, TauCeti.cuspIntegral_mul_pow_zero_infty_eq_L hk0 g 10, hγ,
          show 10 + 1 = 11 by norm_num, show ((10 : ℕ) : ℂ) + 1 = (11 : ℂ) by norm_num]
      have h1_int := cuspIntegral_translate_eq_L hk0 hNL hML g 1 (j := 11) (by norm_num)
      rw [h11cast] at h1_int
      rw [h0_int, h1_int]
      ring
    rw [hDFT_lhs] at hDFT
    rw [hLHS, gaussSum_triv_mod_two] at hfalse
    set L_g := ModularForm.L hk0 g (11 : ℂ)
    set L_tw := ModularForm.L hk0 (CuspForm.twist (1 : DirichletCharacter ℂ 2) hNL hML g) (11 : ℂ)
    have hdiff : C₁₁ * (L_g - L_tw) = 0 := by
      have h2cast : ((2 : ℕ) : ℂ) = 2 := by norm_num
      rw [h2cast] at hDFT
      linear_combination hDFT + hfalse
    have hL_eq : L_g = L_tw := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hC_ne)
    have heuler := L_ramanujanDelta_eleven_eq_euler_two_mul_twist
    change L_g = _ * L_tw at heuler
    have hLtw_ne : L_tw ≠ 0 := L_twist_delta_prime_ne_zero 2 1
    have hcpow11 : (2 : ℂ) ^ (-(11 : ℂ)) = ((2048 : ℂ))⁻¹ := by
      rw [Complex.cpow_neg, show (2 : ℂ) ^ (11 : ℂ) = (2 : ℂ) ^ (11 : ℕ) from
        Complex.cpow_natCast 2 11]
      norm_num
    have hcpow22 : (2 : ℂ) ^ (-2 * (11 : ℂ)) = ((4194304 : ℂ))⁻¹ := by
      rw [show (-2 * (11 : ℂ)) = -(22 : ℂ) by norm_num, Complex.cpow_neg,
        show (2 : ℂ) ^ (22 : ℂ) = (2 : ℂ) ^ (22 : ℕ) from Complex.cpow_natCast 2 22]
      norm_num
    have hfac :
        ((1 - (-24 : ℂ) * (2 : ℂ) ^ (-(11 : ℂ)) +
            (2 : ℂ) ^ (11 : ℤ) * (2 : ℂ) ^ (-2 * (11 : ℂ)))⁻¹) =
          (2048 / 2073 : ℂ) := by
      rw [hcpow11, hcpow22]
      norm_num
    rw [hL_eq, hfac] at heuler
    apply hLtw_ne
    linear_combination (2073 / 25 : ℂ) * heuler

end RamanujanWitnessesAndSharpness

end PaperLib.NumberTheory.EulerSystems.Kato.EisensteinKroneckerValue

end
