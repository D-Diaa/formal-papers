/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.VariableLebesgue.RubioReverseHolder

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Luxemburg $p_+$-Concavity, Lacunary Contraction, and Sparse Corona Bounds

Establishes uniform $L^{p(\cdot)}(\mathbb{R}^n)$ boundedness of positive $\frac{1}{2}$-sparse
dyadic operators whenever $p \in \mathscr{B}(\mathbb{R}^n)$, adapting Andrei K. Lerner's concave
Banach function space method directly to variable Lebesgue spaces:

1. **Exact $p_+$-concavity and generalized Young–Hölder pairing**:
   pointwise superadditivity $a^s + b^s \le (a + b)^s$ for $s \ge 1$, unit-constant
   $p_+$-concavity $\|V\|_{L^{p(\cdot)}}^s + \|W\|_{L^{p(\cdot)}}^s \le
   \|V + W\|_{L^{p(\cdot)}}^s$ ($s = p_+$), generalized Hölder inequality, and explicit norming
   functions on finite-measure cells.
2. **Finite dyadic trees and Lerner's lacunary contraction lemma**:
   bounded-depth dyadic nodes `DyadicNode n K`, combinatorial ancestry `NodeLE` / `NodeLT`, and
   contraction $\|V\|_{L^{p(\cdot)}} \le \rho \|U\|_{L^{p(\cdot)}}$ ($\rho < 1$) for $2$-lacunary
   families of dyadic cells with small bad subsets $|B_\alpha| \le \frac{1}{2} |D_\alpha|$.
3. **Corona continuation generations and sparse operator boundedness on $L^{p(\cdot)}$**:
   principal-cube stopping decomposition `principalAnc`, corona depth bijection, continuation
   decay $\|U_{m+1}\|_{L^{p(\cdot)}} \le \rho \|U_m\|_{L^{p(\cdot)}}$, and uniform $L^{p(\cdot)}$
   boundedness of positive $\frac{1}{2}$-sparse operators (`varLpNormENNReal_sparse_le`).

## Main declarations

- `MeasureTheory.VariableLebesgue.varLpNormENNReal_rpow_expSupUniv_add_le`
- `MeasureTheory.VariableLebesgue.lintegral_mul_le_two_mul_varLpNormENNReal`
- `MeasureTheory.VariableLebesgue.exists_norming_varLpNormENNReal_conj`
- `MeasureTheory.VariableLebesgue.DyadicNode`
- `MeasureTheory.VariableLebesgue.principalAnc`
- `MeasureTheory.VariableLebesgue.varLpNormENNReal_sparse_le`
-/

@[expose] public section

namespace MeasureTheory.VariableLebesgue

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Exact $p_+$-concavity, generalized Hölder pairing, and norming test functions -/

section ConcavityAndPairing

variable {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma add_rpow_ge_rpow_add {s : ℝ} (hs : 1 ≤ s) (a b : ℝ≥0∞) :
    a ^ s + b ^ s ≤ (a + b) ^ s := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  by_cases hab0 : a + b = 0
  · obtain ⟨rfl, rfl⟩ := add_eq_zero.mp hab0
    simp [ENNReal.zero_rpow_of_pos hs0]
  by_cases habt : a + b = ⊤
  · rw [habt, ENNReal.top_rpow_of_pos hs0]; exact le_top
  set c := a + b; have hc0 : c ≠ 0 := hab0; have hct : c ≠ ⊤ := habt
  have hcs0 : c ^ s ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hc0) hct).ne'
  have hcst : c ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs0.le hct
  have ha : (a / c) ^ s ≤ a / c := (ENNReal.rpow_le_rpow_of_exponent_ge
    (ENNReal.div_le_of_le_mul (by simpa using le_self_add)) hs).trans_eq (ENNReal.rpow_one _)
  have hb : (b / c) ^ s ≤ b / c := (ENNReal.rpow_le_rpow_of_exponent_ge
    (ENNReal.div_le_of_le_mul (by simpa using le_add_self)) hs).trans_eq (ENNReal.rpow_one _)
  calc a ^ s + b ^ s
      = ((a / c) ^ s + (b / c) ^ s) * c ^ s := by
        rw [add_mul, ENNReal.div_rpow_of_nonneg _ _ hs0.le, ENNReal.div_rpow_of_nonneg _ _ hs0.le,
          ENNReal.div_mul_cancel hcs0 hcst, ENNReal.div_mul_cancel hcs0 hcst]
    _ ≤ (a / c + b / c) * c ^ s := mul_le_mul_left (add_le_add ha hb) _
    _ = c ^ s := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_add,
          show a + b = c from rfl, ENNReal.inv_mul_cancel hc0 hct, one_mul]

/-- Exact unit-constant $p_+$-concavity of `varLpNormENNReal p Set.univ` for
$p \in \mathscr{P}(\mathbb{R}^n)$: whenever $V + W = U$ pointwise,
$\|V\|_{L^{p(\cdot)}}^{p_+} + \|W\|_{L^{p(\cdot)}}^{p_+} \le \|U\|_{L^{p(\cdot)}}^{p_+}$. -/
theorem varLpNormENNReal_rpow_expSupUniv_add_le (hp : MemP p)
    {V W U : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hV : Measurable V) (hW : Measurable W)
    (hVW : ∀ x, V x + W x = U x) :
    varLpNormENNReal p Set.univ V ^ expSupUniv p +
      varLpNormENNReal p Set.univ W ^ expSupUniv p ≤
      varLpNormENNReal p Set.univ U ^ expSupUniv p := by
  set s := expSupUniv p
  have hs1 : 1 < s := (hp.one_lt 0).trans_le (hp.memP1.memP0.le_expSupUniv 0)
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hp0 : ∀ x, 0 ≤ p x := fun x ↦ (hp.memP1.memP0.pos x).le
  by_cases hUt : varLpNormENNReal p Set.univ U = ⊤
  · rw [hUt, ENNReal.top_rpow_of_pos hs0]; exact le_top
  have hVU : varLpNormENNReal p Set.univ V ≤ varLpNormENNReal p Set.univ U :=
    varLpNormENNReal_mono hp0 fun x ↦ by rw [← hVW x]; exact le_self_add
  have hWU : varLpNormENNReal p Set.univ W ≤ varLpNormENNReal p Set.univ U :=
    varLpNormENNReal_mono hp0 fun x ↦ by rw [← hVW x]; exact le_add_self
  have hVt : varLpNormENNReal p Set.univ V ≠ ⊤ := ne_top_of_le_ne_top hUt hVU
  have hWt : varLpNormENNReal p Set.univ W ≠ ⊤ := ne_top_of_le_ne_top hUt hWU
  rw [← ENNReal.ofReal_toReal hVt, ← ENNReal.ofReal_toReal hWt, ← ENNReal.ofReal_toReal hUt,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hs0.le,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hs0.le,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hs0.le,
    ← ENNReal.ofReal_add (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  set nV := (varLpNormENNReal p Set.univ V).toReal
  set nW := (varLpNormENNReal p Set.univ W).toReal
  set nU := (varLpNormENNReal p Set.univ U).toReal
  by_cases hnV0 : nV = 0
  · rw [hnV0, Real.zero_rpow hs0.ne', zero_add]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hUt hWU) hs0.le
  by_cases hnW0 : nW = 0
  · rw [hnW0, Real.zero_rpow hs0.ne', add_zero]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hUt hVU) hs0.le
  have hnV_pos : 0 < nV := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hnV0)
  have hnW_pos : 0 < nW := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hnW0)
  by_contra hlt_not
  push Not at hlt_not
  set c : ℝ := (nV ^ s + nW ^ s) ^ (1 / s)
  have hc_pow : c ^ s = nV ^ s + nW ^ s := by
    dsimp [c]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs0.ne', Real.rpow_one]
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hnU_lt_c : nU < c := by
    by_contra hle; push Not at hle
    linarith [Real.rpow_le_rpow hc_pos.le hle hs0.le]
  set θ : ℝ := (nU / c + 1) / 2
  have hθ_lt1 : θ < 1 := by
    dsimp [θ]; have : nU / c < 1 := (div_lt_one hc_pos).mpr hnU_lt_c; linarith
  have hθ_pos : 0 < θ := by
    dsimp [θ]; have : 0 ≤ nU / c := div_nonneg ENNReal.toReal_nonneg hc_pos.le; linarith
  set a : ℝ := θ * nV; set b : ℝ := θ * nW; set η : ℝ := θ * c
  have ha_pos : 0 < a := mul_pos hθ_pos hnV_pos
  have hb_pos : 0 < b := mul_pos hθ_pos hnW_pos
  have hη_pos : 0 < η := mul_pos hθ_pos hc_pos
  have ha_lt : ENNReal.ofReal a < varLpNormENNReal p Set.univ V :=
    ENNReal.ofReal_toReal hVt ▸ (ENNReal.ofReal_lt_ofReal_iff hnV_pos).mpr (by nlinarith)
  have hb_lt : ENNReal.ofReal b < varLpNormENNReal p Set.univ W :=
    ENNReal.ofReal_toReal hWt ▸ (ENNReal.ofReal_lt_ofReal_iff hnW_pos).mpr (by nlinarith)
  have hU_lt : varLpNormENNReal p Set.univ U < ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_toReal hUt]
    refine (ENNReal.ofReal_lt_ofReal_iff hη_pos).mpr ?_
    have hlt1 : nU / c < 1 := (div_lt_one hc_pos).mpr hnU_lt_c
    calc nU = (nU / c) * c := (div_mul_cancel₀ nU hc_pos.ne').symm
      _ < ((nU / c + 1) / 2) * c := by nlinarith
  have hmodV : 1 < varModularENNReal p Set.univ (fun x ↦ V x / ENNReal.ofReal a) := by
    by_contra hle; push Not at hle; exact not_le_of_gt ha_lt
      (varLpNormENNReal_le_of_varModularENNReal_le_one (ENNReal.ofReal_pos.mpr ha_pos)
        ENNReal.ofReal_lt_top hle)
  have hmodW : 1 < varModularENNReal p Set.univ (fun x ↦ W x / ENNReal.ofReal b) := by
    by_contra hle; push Not at hle; exact not_le_of_gt hb_lt
      (varLpNormENNReal_le_of_varModularENNReal_le_one (ENNReal.ofReal_pos.mpr hb_pos)
        ENNReal.ofReal_lt_top hle)
  have hmodU : varModularENNReal p Set.univ (fun x ↦ U x / ENNReal.ofReal η) ≤ 1 := by
    rw [varLpNormENNReal_def] at hU_lt
    obtain ⟨ξ, ⟨_, _, hm⟩, hξlt⟩ := sInf_lt_iff.mp hU_lt
    exact (varModularENNReal_mono hp0 fun x ↦ ENNReal.div_le_div_left hξlt.le (U x)).trans hm
  have hηs : a ^ s + b ^ s = η ^ s := by
    dsimp [a, b, η]
    rw [Real.mul_rpow hθ_pos.le hnV_pos.le, Real.mul_rpow hθ_pos.le hnW_pos.le,
      Real.mul_rpow hθ_pos.le hc_pos.le, ← mul_add, hc_pow]
  set w₁ : ℝ := a ^ s / η ^ s; set w₂ : ℝ := b ^ s / η ^ s
  have hw₁_pos : 0 < w₁ := by positivity
  have hw₂_pos : 0 < w₂ := by positivity
  have hw_sum : w₁ + w₂ = 1 := by
    rw [← add_div, hηs, div_self (Real.rpow_pos_of_pos hη_pos s).ne']
  have hfinV : ∀ᵐ x ∂volume, V x ≠ ⊤ := by
    simpa [Measure.restrict_univ] using ae_ne_top_of_varLpNormENNReal_lt_top hp.memP1.memP0
      hV.aemeasurable (lt_top_iff_ne_top.mpr hVt)
  have hfinW : ∀ᵐ x ∂volume, W x ≠ ⊤ := by
    simpa [Measure.restrict_univ] using ae_ne_top_of_varLpNormENNReal_lt_top hp.memP1.memP0
      hW.aemeasurable (lt_top_iff_ne_top.mpr hWt)
  have hae : (fun x ↦ ENNReal.ofReal w₁ * (V x / ENNReal.ofReal a) ^ p x +
        ENNReal.ofReal w₂ * (W x / ENNReal.ofReal b) ^ p x) ≤ᵐ[volume]
      fun x ↦ (U x / ENNReal.ofReal η) ^ p x := by
    filter_upwards [hfinV, hfinW] with x hxV hxW
    have hxU : U x ≠ ⊤ := by rw [← hVW x]; exact ENNReal.add_ne_top.mpr ⟨hxV, hxW⟩
    set v_r := (V x).toReal; set w_r := (W x).toReal
    have hv_nn : 0 ≤ v_r := ENNReal.toReal_nonneg; have hw_nn : 0 ≤ w_r := ENNReal.toReal_nonneg
    have hu_eq : (U x).toReal = v_r + w_r := by rw [← hVW x, ENNReal.toReal_add hxV hxW]
    set γ : ℝ := p x / s
    have hγ0 : 0 ≤ γ := div_nonneg (hp0 x) hs0.le
    have hγ1 : γ ≤ 1 := (div_le_one hs0).mpr (hp.memP1.memP0.le_expSupUniv x)
    have hconc := (Real.concaveOn_rpow hγ0 hγ1).2
      (show (v_r / a) ^ s ∈ Ici (0 : ℝ) from Real.rpow_nonneg (div_nonneg hv_nn ha_pos.le) s)
      (show (w_r / b) ^ s ∈ Ici (0 : ℝ) from Real.rpow_nonneg (div_nonneg hw_nn hb_pos.le) s)
      hw₁_pos.le hw₂_pos.le hw_sum
    simp only [smul_eq_mul] at hconc
    have hcomb_eq : w₁ * (v_r / a) ^ s + w₂ * (w_r / b) ^ s =
        (v_r ^ s + w_r ^ s) / η ^ s := by
      dsimp [w₁, w₂]
      rw [Real.div_rpow hv_nn ha_pos.le, Real.div_rpow hw_nn hb_pos.le]
      field_simp [(Real.rpow_pos_of_pos ha_pos s).ne', (Real.rpow_pos_of_pos hb_pos s).ne',
        (Real.rpow_pos_of_pos hη_pos s).ne']
    have hsup_real : v_r ^ s + w_r ^ s ≤ (v_r + w_r) ^ s := by
      have he := add_rpow_ge_rpow_add hs1.le (ENNReal.ofReal v_r) (ENNReal.ofReal w_r)
      rw [ENNReal.ofReal_rpow_of_nonneg hv_nn hs0.le,
        ENNReal.ofReal_rpow_of_nonneg hw_nn hs0.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add hv_nn hw_nn,
        ENNReal.ofReal_rpow_of_nonneg (add_nonneg hv_nn hw_nn) hs0.le] at he
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he
    have hle_u : ((v_r ^ s + w_r ^ s) / η ^ s) ^ γ ≤ ((U x).toReal / η) ^ p x := by
      calc ((v_r ^ s + w_r ^ s) / η ^ s) ^ γ
          ≤ (((v_r + w_r) ^ s) / η ^ s) ^ γ :=
            Real.rpow_le_rpow (by positivity)
              (div_le_div_of_nonneg_right hsup_real (by positivity)) hγ0
        _ = ((U x).toReal / η) ^ p x := by
            rw [← Real.div_rpow (add_nonneg hv_nn hw_nn) hη_pos.le,
              ← Real.rpow_mul (div_nonneg (add_nonneg hv_nn hw_nn) hη_pos.le),
              show s * γ = p x from mul_div_cancel₀ _ hs0.ne', hu_eq]
    have hlhs_simp : w₁ * ((v_r / a) ^ s) ^ γ + w₂ * ((w_r / b) ^ s) ^ γ =
        w₁ * (v_r / a) ^ p x + w₂ * (w_r / b) ^ p x := by
      rw [← Real.rpow_mul (div_nonneg hv_nn ha_pos.le),
        ← Real.rpow_mul (div_nonneg hw_nn hb_pos.le),
        show s * γ = p x from mul_div_cancel₀ _ hs0.ne']
    have hreal_ineq : w₁ * (v_r / a) ^ p x + w₂ * (w_r / b) ^ p x ≤
        ((U x).toReal / η) ^ p x :=
      hlhs_simp ▸ hconc.trans (hcomb_eq ▸ hle_u)
    have hdivV : V x / ENNReal.ofReal a = ENNReal.ofReal (v_r / a) := by
      rw [ENNReal.ofReal_div_of_pos ha_pos, ENNReal.ofReal_toReal hxV]
    have hdivW : W x / ENNReal.ofReal b = ENNReal.ofReal (w_r / b) := by
      rw [ENNReal.ofReal_div_of_pos hb_pos, ENNReal.ofReal_toReal hxW]
    have hdivU : U x / ENNReal.ofReal η = ENNReal.ofReal ((U x).toReal / η) := by
      rw [ENNReal.ofReal_div_of_pos hη_pos, ENNReal.ofReal_toReal hxU]
    rw [hdivV, hdivW, hdivU,
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg hv_nn ha_pos.le) (hp0 x),
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg hw_nn hb_pos.le) (hp0 x),
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg ENNReal.toReal_nonneg hη_pos.le) (hp0 x),
      ← ENNReal.ofReal_mul hw₁_pos.le, ← ENNReal.ofReal_mul hw₂_pos.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hreal_ineq
  have hint_le : ENNReal.ofReal w₁ * varModularENNReal p Set.univ (fun x ↦ V x / ENNReal.ofReal a) +
      ENNReal.ofReal w₂ * varModularENNReal p Set.univ (fun x ↦ W x / ENNReal.ofReal b) ≤ 1 := by
    calc ENNReal.ofReal w₁ * varModularENNReal p Set.univ (fun x ↦ V x / ENNReal.ofReal a) +
          ENNReal.ofReal w₂ * varModularENNReal p Set.univ (fun x ↦ W x / ENNReal.ofReal b)
        = ∫⁻ x, (ENNReal.ofReal w₁ * (V x / ENNReal.ofReal a) ^ p x +
            ENNReal.ofReal w₂ * (W x / ENNReal.ofReal b) ^ p x) := by
          rw [varModularENNReal_def, varModularENNReal_def, Measure.restrict_univ,
            lintegral_add_left (((hV.div_const _).pow hp.1).const_mul _),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ x, (U x / ENNReal.ofReal η) ^ p x := lintegral_mono_ae hae
      _ = varModularENNReal p Set.univ (fun x ↦ U x / ENNReal.ofReal η) := by
          rw [varModularENNReal_def, Measure.restrict_univ]
      _ ≤ 1 := hmodU
  set mV := varModularENNReal p Set.univ (fun x ↦ V x / ENNReal.ofReal a)
  set mW := varModularENNReal p Set.univ (fun x ↦ W x / ENNReal.ofReal b)
  have hmV_nt : mV ≠ ⊤ := fun h ↦ ENNReal.one_ne_top <| top_le_iff.mp <|
    (by simp [h, (ENNReal.ofReal_pos.mpr hw₁_pos).ne'] :
      (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal w₁ * mV + ENNReal.ofReal w₂ * mW).trans hint_le
  have hmW_nt : mW ≠ ⊤ := fun h ↦ ENNReal.one_ne_top <| top_le_iff.mp <|
    (by simp [h, (ENNReal.ofReal_pos.mpr hw₂_pos).ne'] :
      (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal w₁ * mV + ENNReal.ofReal w₂ * mW).trans hint_le
  have hmV_gt1 : 1 < mV.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hmV_nt).mpr hmodV
  have hmW_gt1 : 1 < mW.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hmW_nt).mpr hmodW
  have htr := ENNReal.toReal_mono ENNReal.one_ne_top hint_le
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmV_nt)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmW_nt),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hw₁_pos.le, ENNReal.toReal_ofReal hw₂_pos.le,
    ENNReal.toReal_one] at htr
  nlinarith

/-- Generalized Young–Hölder inequality for $p \in \mathscr{P}(\mathbb{R}^n)$:
$\int_{\mathbb{R}^n} g(x) f(x)\,dx \le 2 \|g\|_{L^{p'(\cdot)}} \|f\|_{L^{p(\cdot)}}$ whenever both
norms are finite. -/
theorem lintegral_mul_le_two_mul_varLpNormENNReal (hp : MemP p)
    {g f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hg : Measurable g) (hf : Measurable f)
    (hg_fin : varLpNormENNReal (conjExponent p) Set.univ g < ⊤)
    (hf_fin : varLpNormENNReal p Set.univ f < ⊤) :
    ∫⁻ x, g x * f x ≤
      2 * varLpNormENNReal (conjExponent p) Set.univ g * varLpNormENNReal p Set.univ f := by
  have hp' : MemP (conjExponent p) := hp.conjExponent
  set ng := varLpNormENNReal (conjExponent p) Set.univ g
  set nf := varLpNormENNReal p Set.univ f
  have hbound : ∀ ε : ℝ, 0 < ε →
      ∫⁻ x, g x * f x ≤ 2 * (ng + ENNReal.ofReal ε) * (nf + ENNReal.ofReal ε) := fun ε hε ↦ by
    set η₁ := ng + ENNReal.ofReal ε
    set η₂ := nf + ENNReal.ofReal ε
    have hη₁0 : 0 < η₁ := (ENNReal.ofReal_pos.mpr hε).trans_le le_add_self
    have hη₂0 : 0 < η₂ := (ENNReal.ofReal_pos.mpr hε).trans_le le_add_self
    have hη₁t : η₁ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hg_fin.ne, ENNReal.ofReal_ne_top⟩
    have hη₂t : η₂ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hf_fin.ne, ENNReal.ofReal_ne_top⟩
    have hm₁ : varModularENNReal (conjExponent p) Set.univ (fun x ↦ g x / η₁) ≤ 1 := by
      have hlt : varLpNormENNReal (conjExponent p) Set.univ g < η₁ :=
        ENNReal.lt_add_right hg_fin.ne (ENNReal.ofReal_pos.mpr hε).ne'
      rw [varLpNormENNReal_def] at hlt; obtain ⟨ξ, ⟨_, _, hm⟩, hξ⟩ := sInf_lt_iff.mp hlt
      exact (varModularENNReal_mono (fun x ↦ (hp'.memP1.memP0.pos x).le)
        fun _ ↦ ENNReal.div_le_div_left hξ.le _).trans hm
    have hm₂ : varModularENNReal p Set.univ (fun x ↦ f x / η₂) ≤ 1 := by
      have hlt : varLpNormENNReal p Set.univ f < η₂ :=
        ENNReal.lt_add_right hf_fin.ne (ENNReal.ofReal_pos.mpr hε).ne'
      rw [varLpNormENNReal_def] at hlt; obtain ⟨ξ, ⟨_, _, hm⟩, hξ⟩ := sInf_lt_iff.mp hlt
      exact (varModularENNReal_mono (fun x ↦ (hp.memP1.memP0.pos x).le)
        fun _ ↦ ENNReal.div_le_div_left hξ.le _).trans hm
    have hg_ae : ∀ᵐ x ∂volume, g x ≠ ⊤ := by
      simpa [Measure.restrict_univ] using
        ae_ne_top_of_varLpNormENNReal_lt_top hp'.memP1.memP0 hg.aemeasurable hg_fin
    have hf_ae : ∀ᵐ x ∂volume, f x ≠ ⊤ := by
      simpa [Measure.restrict_univ] using
        ae_ne_top_of_varLpNormENNReal_lt_top hp.memP1.memP0 hf.aemeasurable hf_fin
    have hae : (fun x ↦ (g x / η₁) * (f x / η₂)) ≤ᵐ[volume]
        fun x ↦ (g x / η₁) ^ conjExponent p x + (f x / η₂) ^ p x := by
      filter_upwards [hg_ae, hf_ae] with x hxg hxf
      have hconj : (conjExponent p x).HolderConjugate (p x) :=
        Real.holderConjugate_iff.mpr ⟨hp'.one_lt x, by
          rw [add_comm]
          simpa [one_div] using one_div_add_one_div_conjExponent
            (hp.memP1.memP0.pos x).ne' (hp.one_lt x).ne'⟩
      have hy := Real.young_inequality_of_nonneg
        (ENNReal.toReal_nonneg (a := g x / η₁)) (ENNReal.toReal_nonneg (a := f x / η₂)) hconj
      have hsum : (g x / η₁).toReal * (f x / η₂).toReal ≤
          (g x / η₁).toReal ^ conjExponent p x + (f x / η₂).toReal ^ p x :=
        hy.trans (add_le_add
          (div_le_self (Real.rpow_nonneg ENNReal.toReal_nonneg _) (hp'.one_lt x).le)
          (div_le_self (Real.rpow_nonneg ENNReal.toReal_nonneg _) (hp.one_lt x).le))
      have h1nt : g x / η₁ ≠ ⊤ := ENNReal.div_ne_top hxg hη₁0.ne'
      have h2nt : f x / η₂ ≠ ⊤ := ENNReal.div_ne_top hxf hη₂0.ne'
      rw [← ENNReal.ofReal_toReal h1nt, ← ENNReal.ofReal_toReal h2nt,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (hp'.memP1.memP0.pos x).le,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (hp.memP1.memP0.pos x).le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal hsum
    have hint : ∫⁻ x, (g x / η₁) * (f x / η₂) ≤ 2 := by
      calc ∫⁻ x, (g x / η₁) * (f x / η₂)
          ≤ ∫⁻ x, ((g x / η₁) ^ conjExponent p x + (f x / η₂) ^ p x) := lintegral_mono_ae hae
        _ = varModularENNReal (conjExponent p) Set.univ (fun x ↦ g x / η₁) +
              varModularENNReal p Set.univ (fun x ↦ f x / η₂) := by
            rw [lintegral_add_left ((hg.div_const _).pow hp'.1),
              varModularENNReal_def, varModularENNReal_def, Measure.restrict_univ]
        _ ≤ 1 + 1 := add_le_add hm₁ hm₂
        _ = 2 := by norm_num
    have hpull : ∫⁻ x, g x * f x = η₁ * η₂ * ∫⁻ x, (g x / η₁) * (f x / η₂) := by
      rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hη₁t hη₂t)]
      refine lintegral_congr fun x ↦ ?_
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      calc g x * f x = (η₁ * η₁⁻¹) * g x * ((η₂ * η₂⁻¹) * f x) := by
            rw [ENNReal.mul_inv_cancel hη₁0.ne' hη₁t, ENNReal.mul_inv_cancel hη₂0.ne' hη₂t,
              one_mul, one_mul]
        _ = η₁ * η₂ * (η₁⁻¹ * g x * (η₂⁻¹ * f x)) := by ac_rfl
    calc ∫⁻ x, g x * f x
        ≤ η₁ * η₂ * 2 := hpull ▸ mul_le_mul_right hint _
      _ = 2 * η₁ * η₂ := by ac_rfl
  have hlhs_nt : ∫⁻ x, g x * f x ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.add_ne_top.mpr ⟨hg_fin.ne, ENNReal.ofReal_ne_top⟩))
      (ENNReal.add_ne_top.mpr ⟨hf_fin.ne, ENNReal.ofReal_ne_top⟩))
    (hbound 1 one_pos)
  have hrhs_nt : 2 * ng * nf ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hg_fin.ne) hf_fin.ne
  rw [← ENNReal.ofReal_toReal hlhs_nt, ← ENNReal.ofReal_toReal hrhs_nt]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlim : Tendsto
      (fun ε : ℝ ↦ 2 * (ng.toReal + ε) * (nf.toReal + ε)) (𝓝[>] 0)
      (𝓝 (2 * (ng.toReal + 0) * (nf.toReal + 0))) :=
    (((continuous_const.mul (continuous_const.add continuous_id)).mul
      (continuous_const.add continuous_id)).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  rw [add_zero, add_zero] at hlim
  have hrhs_tr : (2 * ng * nf).toReal = 2 * ng.toReal * nf.toReal := by
    simp [ENNReal.toReal_mul]
  rw [hrhs_tr]
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hrt : 2 * (ng + ENNReal.ofReal ε) * (nf + ENNReal.ofReal ε) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.add_ne_top.mpr ⟨hg_fin.ne, ENNReal.ofReal_ne_top⟩))
      (ENNReal.add_ne_top.mpr ⟨hf_fin.ne, ENNReal.ofReal_ne_top⟩)
  have htr := ENNReal.toReal_mono hrt (hbound ε hε)
  simpa [ENNReal.toReal_mul, ENNReal.toReal_add hg_fin.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hf_fin.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] using htr

/-- Explicit norming test function on `Q₀.toIco`: for $p \in \mathscr{P}(\mathbb{R}^n)$ and any
measurable bounded $H$ supported on `Q₀.toIco` with $\|H\|_{L^{p'(\cdot)}} > 0$, there exists a
measurable $f : \mathbb{R}^n \to [0, \infty]$ with $\|f\|_{L^{p(\cdot)}} \le 1$ and
$\frac{1}{2} \|H\|_{L^{p'(\cdot)}} \le \int_{\mathbb{R}^n} H(x) f(x)\,dx$. -/
lemma exists_norming_varLpNormENNReal_conj (hp : MemP p) (Q₀ : AxisCube n)
    {H : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hH_meas : Measurable H)
    (hH_supp : ∀ x ∉ Q₀.toIco, H x = 0) {B : ℝ} (hH_bdd : ∀ x, H x ≤ ENNReal.ofReal B)
    (hH_pos : 0 < varLpNormENNReal (conjExponent p) Set.univ H) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
      Measurable f ∧ varLpNormENNReal p Set.univ f ≤ 1 ∧
        2⁻¹ * varLpNormENNReal (conjExponent p) Set.univ H ≤ ∫⁻ x, H x * f x := by
  have hp' : MemP (conjExponent p) := hp.conjExponent
  have hH_fin : varLpNormENNReal (conjExponent p) Set.univ H < ⊤ := by
    refine (varLpNormENNReal_mono (fun x ↦ (hp'.memP1.memP0.pos x).le)
      (g₂ := Q₀.toSet.indicator fun _ ↦ ENNReal.ofReal B) fun x ↦ ?_).trans_lt
      (varLpNormENNReal_indicator_toSet_lt_top hp'.memP1 Q₀ ENNReal.ofReal_ne_top)
    by_cases hx : x ∈ Q₀.toIco
    · rw [Set.indicator_of_mem (Q₀.toIco_subset_toSet hx)]; exact hH_bdd x
    · rw [hH_supp x hx]; exact zero_le
  set lam := 2⁻¹ * varLpNormENNReal (conjExponent p) Set.univ H
  have hlam0 : 0 < lam := ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) hH_pos.ne'
  have hlamt : lam < ⊤ := ENNReal.mul_lt_top
    (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr two_ne_zero)) hH_fin
  have hlam_lt : lam < varLpNormENNReal (conjExponent p) Set.univ H := by
    dsimp only [lam]
    rw [mul_comm]
    conv_rhs => rw [← mul_one (varLpNormENNReal (conjExponent p) Set.univ H)]
    exact ENNReal.mul_lt_mul_right hH_pos.ne' hH_fin.ne (by rw [ENNReal.inv_lt_one]; norm_num)
  set M_lo := varModularENNReal (conjExponent p) Set.univ (fun x ↦ H x / lam)
  have hM_gt1 : 1 < M_lo := by
    by_contra hle; push Not at hle
    exact not_le_of_gt hlam_lt
      (varLpNormENNReal_le_of_varModularENNReal_le_one hlam0 hlamt hle)
  have hM_fin : M_lo ≠ ⊤ := by
    set K_b : ℝ≥0∞ := max 1 (ENNReal.ofReal B / lam) ^ expSupUniv (conjExponent p)
    have hKb_nt : K_b ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
      hp'.memP1.memP0.expSupUniv_pos.le
      (max_lt ENNReal.one_lt_top (lt_top_iff_ne_top.mpr
        (ENNReal.div_ne_top ENNReal.ofReal_ne_top hlam0.ne'))).ne
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hKb_nt Q₀.measure_toIco_ne_top) ?_
    rw [show M_lo = ∫⁻ x, (H x / lam) ^ conjExponent p x by
      dsimp only [M_lo]; rw [varModularENNReal_def, Measure.restrict_univ]]
    calc ∫⁻ x, (H x / lam) ^ conjExponent p x
        ≤ ∫⁻ x, Q₀.toIco.indicator (fun _ ↦ K_b) x := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ Q₀.toIco
          · rw [Set.indicator_of_mem hx]
            calc (H x / lam) ^ conjExponent p x
                ≤ max 1 (ENNReal.ofReal B / lam) ^ conjExponent p x :=
                  ENNReal.rpow_le_rpow
                    ((ENNReal.div_le_div_right (hH_bdd x) lam).trans (le_max_right 1 _))
                    (hp'.memP1.memP0.pos x).le
              _ ≤ K_b := ENNReal.rpow_le_rpow_of_exponent_le (le_max_left 1 _)
                  (hp'.memP1.memP0.le_expSupUniv x)
          · rw [hH_supp x hx, ENNReal.zero_div,
              ENNReal.zero_rpow_of_pos (hp'.memP1.memP0.pos x), Set.indicator_of_notMem hx]
      _ = K_b * volume Q₀.toIco := by
          rw [lintegral_indicator Q₀.measurableSet_toIco, setLIntegral_const]
  let f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun x ↦ M_lo⁻¹ * (H x / lam) ^ (conjExponent p x - 1)
  have hf_meas : Measurable f :=
    (((hH_meas.div_const lam).pow (hp'.1.sub measurable_const)).const_mul M_lo⁻¹)
  refine ⟨f, hf_meas, ?_, ?_⟩
  · refine varLpNormENNReal_le_of_varModularENNReal_le_one zero_lt_one ENNReal.one_lt_top ?_
    rw [varModularENNReal_def, Measure.restrict_univ]
    have hpt : ∀ x, (f x / 1) ^ p x ≤ M_lo⁻¹ * (H x / lam) ^ conjExponent p x := fun x ↦ by
      rw [div_one]
      dsimp only [f]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (hp.memP1.memP0.pos x).le, ← ENNReal.rpow_mul]
      have hexp : (conjExponent p x - 1) * p x = conjExponent p x := by
        have hsub : p x - 1 ≠ 0 := sub_ne_zero.mpr (hp.one_lt x).ne'
        rw [conjExponent_apply]; field_simp [hsub]; ring
      rw [hexp]
      refine mul_le_mul_left ?_ _
      calc (M_lo⁻¹) ^ p x ≤ (M_lo⁻¹) ^ (1 : ℝ) :=
            ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.inv_le_one.mpr hM_gt1.le)
              (hp.memP1.one_le x)
        _ = M_lo⁻¹ := ENNReal.rpow_one _
    calc ∫⁻ x, (f x / 1) ^ p x
        ≤ ∫⁻ x, M_lo⁻¹ * (H x / lam) ^ conjExponent p x := lintegral_mono hpt
      _ = M_lo⁻¹ * M_lo := by
          rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hM_gt1).ne'),
            show (∫⁻ x, (H x / lam) ^ conjExponent p x) = M_lo by
              dsimp only [M_lo]; rw [varModularENNReal_def, Measure.restrict_univ]]
      _ = 1 := ENNReal.inv_mul_cancel (zero_lt_one.trans hM_gt1).ne' hM_fin
  · have hprod : ∀ x, H x * f x = lam * M_lo⁻¹ * (H x / lam) ^ conjExponent p x := fun x ↦ by
      dsimp only [f]
      have hHx : H x = lam * (H x / lam) := (ENNReal.mul_div_cancel hlam0.ne' hlamt.ne).symm
      calc H x * (M_lo⁻¹ * (H x / lam) ^ (conjExponent p x - 1))
          = lam * M_lo⁻¹ * ((H x / lam) ^ (1 : ℝ) * (H x / lam) ^ (conjExponent p x - 1)) := by
            nth_rw 1 [hHx]; rw [ENNReal.rpow_one]; ac_rfl
        _ = lam * M_lo⁻¹ * (H x / lam) ^ conjExponent p x := by
            rw [← ENNReal.rpow_add_of_nonneg 1 (conjExponent p x - 1) zero_le_one
              (sub_nonneg.mpr (hp'.one_lt x).le), add_sub_cancel]
    simp_rw [hprod]
    rw [lintegral_const_mul' _ _
        (ENNReal.mul_ne_top hlamt.ne (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hM_gt1).ne')),
      show (∫⁻ x, (H x / lam) ^ conjExponent p x) = M_lo by
        dsimp only [M_lo]; rw [varModularENNReal_def, Measure.restrict_univ],
      mul_assoc, ENNReal.inv_mul_cancel (zero_lt_one.trans hM_gt1).ne' hM_fin, mul_one]

end ConcavityAndPairing

/-! ### Finite-depth dyadic tree and Lerner's lacunary contraction lemma -/

section LacunaryContraction

/-- Bounded-depth dyadic node $(d, \mathrm{idx})$ of generation $0 \le d \le K$ in dimension $n$. -/
abbrev DyadicNode (n K : ℕ) : Type := Σ d : Fin (K + 1), Fin n → Fin (2 ^ (d : ℕ))

variable {n K : ℕ}

/-- The closed `AxisCube n` corresponding to a bounded-depth dyadic node `α`. -/
noncomputable def nodeCube (Q₀ : AxisCube n) (α : DyadicNode n K) : AxisCube n :=
  Q₀.dyadicSubcube (α.1 : ℕ) α.2

lemma nodeCube_def (Q₀ : AxisCube n) (α : DyadicNode n K) :
    nodeCube Q₀ α = Q₀.dyadicSubcube (α.1 : ℕ) α.2 := rfl

/-- The half-open cell `(nodeCube Q₀ α).toIco` corresponding to `α`. -/
noncomputable def nodeCell (Q₀ : AxisCube n) (α : DyadicNode n K) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  (nodeCube Q₀ α).toIco

lemma nodeCell_def (Q₀ : AxisCube n) (α : DyadicNode n K) :
    nodeCell Q₀ α = (nodeCube Q₀ α).toIco := rfl

lemma measurableSet_nodeCell (Q₀ : AxisCube n) (α : DyadicNode n K) :
    MeasurableSet (nodeCell Q₀ α) :=
  (nodeCube Q₀ α).measurableSet_toIco

/-- Combinatorial dyadic ancestry order: `NodeLE α β` holds when `β` is an ancestor of `α`
(`D(α) ⊆ D(β)`). -/
def NodeLE (α β : DyadicNode n K) : Prop :=
  ∃ h : (β.1 : ℕ) ≤ (α.1 : ℕ), β.2 = AxisCube.dyadicAncestorIdx h α.2

/-- Strict combinatorial dyadic ancestry: `NodeLT α β` holds when `β` is a strict ancestor of
`α` (`D(α) ⊂ D(β)`). -/
def NodeLT (α β : DyadicNode n K) : Prop :=
  NodeLE α β ∧ (β.1 : ℕ) < (α.1 : ℕ)

@[simp]
lemma NodeLE.refl (α : DyadicNode n K) : NodeLE α α :=
  ⟨le_rfl, funext fun i ↦ Fin.ext (by simp)⟩

lemma NodeLE.antisymm {α β : DyadicNode n K} (h₁ : NodeLE α β) (h₂ : NodeLE β α) : α = β := by
  rcases α with ⟨d₁, idx₁⟩; rcases β with ⟨d₂, idx₂⟩
  obtain ⟨hle₁, hidx₁⟩ := h₁; obtain ⟨hle₂, _⟩ := h₂
  have hd : d₁ = d₂ := Fin.ext (le_antisymm hle₂ hle₁)
  subst hd
  have hid : AxisCube.dyadicAncestorIdx hle₁ idx₁ = idx₁ := funext fun i ↦ Fin.ext (by simp)
  exact Sigma.ext rfl (heq_of_eq (hidx₁.trans hid).symm)

lemma NodeLE.trans {α β γ : DyadicNode n K} (h₁ : NodeLE α β) (h₂ : NodeLE β γ) :
    NodeLE α γ := by
  obtain ⟨hle₁, hidx₁⟩ := h₁; obtain ⟨hle₂, hidx₂⟩ := h₂
  refine ⟨hle₂.trans hle₁, funext fun i ↦ Fin.ext ?_⟩
  rw [hidx₂, AxisCube.val_dyadicAncestorIdx, hidx₁, AxisCube.val_dyadicAncestorIdx,
    AxisCube.val_dyadicAncestorIdx, Nat.div_div_eq_div_mul, ← pow_add,
    show (α.1 : ℕ) - (β.1 : ℕ) + ((β.1 : ℕ) - (γ.1 : ℕ)) = (α.1 : ℕ) - (γ.1 : ℕ) by omega]

lemma nodeLE_iff_le_or_lt {α β : DyadicNode n K} :
    NodeLE α β ↔ α = β ∨ NodeLT α β := by
  refine ⟨fun ⟨hle, hidx⟩ ↦ ?_, fun h ↦ h.elim (fun heq ↦ heq ▸ NodeLE.refl α) And.left⟩
  rcases hle.eq_or_lt with heq | hlt
  · left; rcases α with ⟨d₁, idx₁⟩; rcases β with ⟨d₂, idx₂⟩
    have hd : d₁ = d₂ := Fin.ext heq.symm; subst hd
    have hidx_eq : idx₂ = idx₁ := hidx.trans (funext fun i ↦ Fin.ext (by simp))
    subst hidx_eq; rfl
  · exact Or.inr ⟨⟨hle, hidx⟩, hlt⟩

lemma NodeLT.ne {α β : DyadicNode n K} (h : NodeLT α β) : α ≠ β :=
  fun heq ↦ Nat.ne_of_lt h.2 (congrArg (fun x : DyadicNode n K ↦ (x.1 : ℕ)) heq.symm)

lemma NodeLT.trans_le {α β γ : DyadicNode n K} (h₁ : NodeLT α β) (h₂ : NodeLE β γ) :
    NodeLT α γ :=
  ⟨h₁.1.trans h₂, lt_of_le_of_lt h₂.1 h₁.2⟩

lemma NodeLE.trans_lt {α β γ : DyadicNode n K} (h₁ : NodeLE α β) (h₂ : NodeLT β γ) :
    NodeLT α γ :=
  ⟨h₁.trans h₂.1, lt_of_lt_of_le h₂.2 h₁.1⟩

lemma NodeLE.nodeCell_subset (Q₀ : AxisCube n) {α β : DyadicNode n K} (h : NodeLE α β) :
    nodeCell Q₀ α ⊆ nodeCell Q₀ β := by
  obtain ⟨hle, hidx⟩ := h
  rw [nodeCell, nodeCube, nodeCell, nodeCube, hidx]
  exact Q₀.dyadicSubcube_toIco_subset_ancestor hle α.2

lemma nodeLE_of_nonempty_inter {Q₀ : AxisCube n} {α β : DyadicNode n K}
    (h : (nodeCell Q₀ α ∩ nodeCell Q₀ β).Nonempty) (hle : (β.1 : ℕ) ≤ (α.1 : ℕ)) :
    NodeLE α β :=
  ⟨hle, (Q₀.dyadicSubcube_toIco_subset_of_nonempty_inter hle h).1⟩

lemma nodeLE_total_of_common_descendant {α β γ : DyadicNode n K}
    (hβ : NodeLE α β) (hγ : NodeLE α γ) : NodeLE β γ ∨ NodeLE γ β := by
  let Q₀ : AxisCube n := AxisCube.unit n
  have hne : (nodeCell Q₀ β ∩ nodeCell Q₀ γ).Nonempty :=
    ⟨(nodeCube Q₀ α).center, hβ.nodeCell_subset Q₀ (nodeCube Q₀ α).center_mem_toIco,
      hγ.nodeCell_subset Q₀ (nodeCube Q₀ α).center_mem_toIco⟩
  rcases le_total (γ.1 : ℕ) (β.1 : ℕ) with h | h
  · exact Or.inl (nodeLE_of_nonempty_inter hne h)
  · exact Or.inr (nodeLE_of_nonempty_inter (Set.inter_comm _ _ ▸ hne) h)

lemma nodeLE_of_common_descendant_le {α β γ : DyadicNode n K}
    (hβ : NodeLE α β) (hγ : NodeLE α γ) (hd : (γ.1 : ℕ) ≤ (β.1 : ℕ)) : NodeLE β γ := by
  rcases nodeLE_total_of_common_descendant hβ hγ with h | h
  · exact h
  · have hge : (β.1 : ℕ) ≤ (γ.1 : ℕ) := h.1
    have heq : (β.1 : ℕ) = (γ.1 : ℕ) := le_antisymm hge hd
    rcases nodeLE_iff_le_or_lt.mp h with rfl | ⟨_, hlt⟩
    · exact NodeLE.refl _
    · omega

/-- Geometric chain-sum bound for $L$-lacunary coefficients along any finite chain of dyadic
nodes ordered by generation. -/
private lemma lacunary_chain_sum_le {S : Finset (DyadicNode n K)} {c : DyadicNode n K → ℝ}
    {L : ℝ} (hL : 1 < L) (hc_nn : ∀ α ∈ S, 0 ≤ c α)
    (hchain : ∀ α ∈ S, ∀ β ∈ S, (β.1 : ℕ) ≤ (α.1 : ℕ) → NodeLE α β)
    (hlac : ∀ α ∈ S, ∀ β ∈ S, NodeLT α β → L * c β ≤ c α)
    {α₀ : DyadicNode n K} (hα₀ : α₀ ∈ S) (hmax : ∀ β ∈ S, (β.1 : ℕ) ≤ (α₀.1 : ℕ)) :
    ∑ β ∈ S, c β ≤ (L / (L - 1)) * c α₀ := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S α₀ with
  | _ m ih =>
    have hL1 : 0 < L - 1 := sub_pos.mpr hL
    have hL0 : 0 < L := zero_lt_one.trans hL
    let S' := S.erase α₀
    rw [← Finset.add_sum_erase S c hα₀]
    by_cases hS' : S'.Nonempty
    · obtain ⟨α₁, hα₁_mem, hα₁_max⟩ := S'.exists_max_image (fun β ↦ (β.1 : ℕ)) hS'
      have hα₁S : α₁ ∈ S := Finset.mem_of_mem_erase hα₁_mem
      have hα₁_ne : α₁ ≠ α₀ := Finset.ne_of_mem_erase hα₁_mem
      have hcard' : S'.card < m := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hα₀
      have hsum' : ∑ β ∈ S', c β ≤ (L / (L - 1)) * c α₁ :=
        ih S'.card hcard' (fun α hα ↦ hc_nn α (Finset.mem_of_mem_erase hα))
          (fun α hα β hβ ↦ hchain α (Finset.mem_of_mem_erase hα) β (Finset.mem_of_mem_erase hβ))
          (fun α hα β hβ ↦ hlac α (Finset.mem_of_mem_erase hα) β (Finset.mem_of_mem_erase hβ))
          hα₁_mem hα₁_max rfl
      have hle_α₀ : NodeLE α₀ α₁ := hchain α₀ hα₀ α₁ hα₁S (hmax α₁ hα₁S)
      have hlt_α₀ : NodeLT α₀ α₁ := by
        rcases nodeLE_iff_le_or_lt.mp hle_α₀ with rfl | hlt
        · exact absurd rfl hα₁_ne
        · exact hlt
      have hc_lac : c α₁ ≤ c α₀ / L :=
        (le_div_iff₀ hL0).mpr (mul_comm L (c α₁) ▸ hlac α₀ hα₀ α₁ hα₁S hlt_α₀)
      calc c α₀ + ∑ β ∈ S', c β
          ≤ c α₀ + (L / (L - 1)) * (c α₀ / L) :=
            add_le_add le_rfl (hsum'.trans (mul_le_mul_of_nonneg_left hc_lac (by positivity)))
        _ = (L / (L - 1)) * c α₀ := by field_simp [hL0.ne', hL1.ne']; ring
    · have hemp : S.erase α₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS'
      rw [hemp, Finset.sum_empty, add_zero]
      have h1 : 1 ≤ L / (L - 1) := (one_le_div hL1).mpr (by linarith)
      exact le_mul_of_one_le_left (hc_nn α₀ hα₀) h1

/-- Pointwise bound $U(x) \le \frac{L}{L - 1} M W(x)$ when $W = U$ ($B_\alpha = \emptyset$):
in particular, for any $2$-lacunary family `F` with coefficients bounded by averages of `f`,
$U(x) \le 2 M f(x)$. -/
private lemma lacunary_sum_le_maximal_of_avg (Q₀ : AxisCube n)
    (F : Finset (DyadicNode n K)) (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    {c : DyadicNode n K → ℝ} (hc_nn : ∀ α ∈ F, 0 ≤ c α)
    (hc_avg : ∀ α ∈ F, ENNReal.ofReal (c α) ≤ cubeAverageENNReal (nodeCube Q₀ α) f)
    (hlac : ∀ α ∈ F, ∀ β ∈ F, NodeLT α β → 2 * c β ≤ c α)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ α ∈ F, (nodeCell Q₀ α).indicator (fun _ ↦ ENNReal.ofReal (c α)) x ≤
      2 * hardyLittlewoodMaximalENNReal f x := by
  classical
  let Fx := F.filter (fun α ↦ x ∈ nodeCell Q₀ α)
  have hsum_eq : ∑ α ∈ F, (nodeCell Q₀ α).indicator (fun _ ↦ ENNReal.ofReal (c α)) x =
      ENNReal.ofReal (∑ α ∈ Fx, c α) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun α hα ↦ hc_nn α (Finset.mem_filter.mp hα).1),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hx : x ∈ nodeCell Q₀ α <;> simp [hx]
  rw [hsum_eq]
  by_cases hFx : Fx.Nonempty
  · obtain ⟨α₀, hα₀, hmax⟩ := Fx.exists_max_image (fun β ↦ (β.1 : ℕ)) hFx
    have hchain : ∀ α ∈ Fx, ∀ β ∈ Fx, (β.1 : ℕ) ≤ (α.1 : ℕ) → NodeLE α β :=
      fun α hα β hβ hle ↦ nodeLE_of_nonempty_inter
        ⟨x, (Finset.mem_filter.mp hα).2, (Finset.mem_filter.mp hβ).2⟩ hle
    have hle := lacunary_chain_sum_le (by norm_num : (1 : ℝ) < 2)
      (fun α hα ↦ hc_nn α (Finset.mem_filter.mp hα).1) hchain
      (fun α hα β hβ ↦ hlac α (Finset.mem_filter.mp hα).1 β (Finset.mem_filter.mp hβ).1)
      hα₀ hmax
    rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num] at hle
    calc ENNReal.ofReal (∑ α ∈ Fx, c α)
        ≤ ENNReal.ofReal (2 * c α₀) := ENNReal.ofReal_le_ofReal hle
      _ = 2 * ENNReal.ofReal (c α₀) := by rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      _ ≤ 2 * cubeAverageENNReal (nodeCube Q₀ α₀) f :=
          mul_le_mul_right (hc_avg α₀ (Finset.mem_filter.mp hα₀).1) 2
      _ ≤ 2 * hardyLittlewoodMaximalENNReal f x :=
          mul_le_mul_right (cubeAverageENNReal_le_hardyLittlewoodMaximalENNReal _
            ((nodeCube Q₀ α₀).toIco_subset_toSet (Finset.mem_filter.mp hα₀).2)) 2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hFx, Finset.sum_empty, ENNReal.ofReal_zero]
    exact zero_le

/-- Lerner's lacunary dyadic contraction lemma on $L^{p(\cdot)}(\mathbb{R}^n)$
($\varepsilon = 1/2$, $L = 2$): if `F` is a $2$-lacunary finite family of dyadic nodes with
measurable subsets $B_\alpha \subseteq D_\alpha$ satisfying $|B_\alpha| \le \frac{1}{2} |D_\alpha|$,
then $\|V\|_{L^{p(\cdot)}} \le \rho \|U\|_{L^{p(\cdot)}}$ where
$\rho = (1 - (4 A)^{-p_+})^{1/p_+} < 1$. -/
private lemma varLpNormENNReal_lacunary_bad_le {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : MemP p)
    {A : ℝ} (hA1 : 1 ≤ A)
    (hM : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞, varLpNormENNReal p Set.univ g < ⊤ →
      varLpNormENNReal p Set.univ (hardyLittlewoodMaximalENNReal g) ≤
        ENNReal.ofReal A * varLpNormENNReal p Set.univ g)
    (Q₀ : AxisCube n) (F : Finset (DyadicNode n K))
    {c : DyadicNode n K → ℝ} {B : DyadicNode n K → Set (EuclideanSpace ℝ (Fin n))}
    (hc_nn : ∀ α ∈ F, 0 ≤ c α)
    (hB_meas : ∀ α ∈ F, MeasurableSet (B α))
    (hB_sub : ∀ α ∈ F, B α ⊆ nodeCell Q₀ α)
    (hB_vol : ∀ α ∈ F, volume (B α) ≤ ENNReal.ofReal (1 / 2) * volume (nodeCell Q₀ α))
    (hlac : ∀ α ∈ F, ∀ β ∈ F, NodeLT α β → 2 * c β ≤ c α) :
    varLpNormENNReal p Set.univ
      (fun x ↦ ∑ α ∈ F, (B α).indicator (fun _ ↦ ENNReal.ofReal (c α)) x) ≤
      ENNReal.ofReal ((1 - (1 / (4 * A)) ^ expSupUniv p) ^ (1 / expSupUniv p)) *
        varLpNormENNReal p Set.univ
          (fun x ↦ ∑ α ∈ F, (nodeCell Q₀ α).indicator (fun _ ↦ ENNReal.ofReal (c α)) x) := by
  classical
  set s := expSupUniv p
  have hs1 : 1 < s := (hp.one_lt 0).trans_le (hp.memP1.memP0.le_expSupUniv 0)
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hA0 : 0 < A := zero_lt_one.trans_le hA1
  let G (α : DyadicNode n K) := nodeCell Q₀ α \ B α
  let U (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
    ∑ α ∈ F, (nodeCell Q₀ α).indicator (fun _ ↦ ENNReal.ofReal (c α)) x
  let V (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
    ∑ α ∈ F, (B α).indicator (fun _ ↦ ENNReal.ofReal (c α)) x
  let W (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
    ∑ α ∈ F, (G α).indicator (fun _ ↦ ENNReal.ofReal (c α)) x
  have hV_meas : Measurable V :=
    Finset.measurable_sum F fun α hα ↦ measurable_const.indicator (hB_meas α hα)
  have hW_meas : Measurable W :=
    Finset.measurable_sum F fun α hα ↦
      measurable_const.indicator ((measurableSet_nodeCell Q₀ α).diff (hB_meas α hα))
  have hVW_eq : ∀ x, V x + W x = U x := fun x ↦ by
    dsimp only [V, W, U]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    by_cases hxD : x ∈ nodeCell Q₀ α
    · by_cases hxB : x ∈ B α
      · have hxG : x ∉ G α := fun h ↦ h.2 hxB
        simp [hxD, hxB, hxG]
      · have hxG : x ∈ G α := ⟨hxD, hxB⟩
        simp [hxD, hxB, hxG]
    · have hxB : x ∉ B α := fun h ↦ hxD (hB_sub α hα h)
      have hxG : x ∉ G α := fun h ↦ hxD h.1
      simp [hxD, hxB, hxG]
  have hU_fin : varLpNormENNReal p Set.univ U < ⊤ := by
    refine (varLpNormENNReal_finset_sum_le hp.memP1 F
      (fun α _ ↦ measurable_const.indicator (measurableSet_nodeCell Q₀ α))).trans_lt ?_
    refine ENNReal.sum_lt_top.mpr fun α _ ↦ ?_
    exact (varLpNormENNReal_mono (fun x ↦ (hp.memP1.memP0.pos x).le) fun x ↦ by
      by_cases hx : x ∈ nodeCell Q₀ α
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((nodeCube Q₀ α).toIco_subset_toSet hx)]
      · rw [Set.indicator_of_notMem hx]; exact zero_le).trans_lt
      (varLpNormENNReal_indicator_toSet_lt_top hp.memP1 (nodeCube Q₀ α) ENNReal.ofReal_ne_top)
  have hW_fin : varLpNormENNReal p Set.univ W < ⊤ :=
    (varLpNormENNReal_mono (fun x ↦ (hp.memP1.memP0.pos x).le)
      fun x ↦ by rw [← hVW_eq x]; exact le_add_self).trans_lt hU_fin
  have hMW_pt : ∀ x, ENNReal.ofReal (1 / 4) * U x ≤ hardyLittlewoodMaximalENNReal W x := fun x ↦ by
    let Fx := F.filter (fun α ↦ x ∈ nodeCell Q₀ α)
    have hU_fx : U x = ENNReal.ofReal (∑ α ∈ Fx, c α) := by
      dsimp only [U]
      rw [ENNReal.ofReal_sum_of_nonneg (fun α hα ↦ hc_nn α (Finset.mem_filter.mp hα).1),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      by_cases hx : x ∈ nodeCell Q₀ α <;> simp [hx]
    rw [hU_fx]
    by_cases hFx : Fx.Nonempty
    · obtain ⟨α₀, hα₀, hmax⟩ := Fx.exists_max_image (fun β ↦ (β.1 : ℕ)) hFx
      have hα₀F : α₀ ∈ F := (Finset.mem_filter.mp hα₀).1
      have hx_α₀ : x ∈ nodeCell Q₀ α₀ := (Finset.mem_filter.mp hα₀).2
      have hchain : ∀ α ∈ Fx, ∀ β ∈ Fx, (β.1 : ℕ) ≤ (α.1 : ℕ) → NodeLE α β :=
        fun α hα β hβ hle ↦ nodeLE_of_nonempty_inter
          ⟨x, (Finset.mem_filter.mp hα).2, (Finset.mem_filter.mp hβ).2⟩ hle
      have hsum_le := lacunary_chain_sum_le (by norm_num : (1 : ℝ) < 2)
        (fun α hα ↦ hc_nn α (Finset.mem_filter.mp hα).1) hchain
        (fun α hα β hβ ↦ hlac α (Finset.mem_filter.mp hα).1 β (Finset.mem_filter.mp hβ).1)
        hα₀ hmax
      rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num] at hsum_le
      have hG_vol : ENNReal.ofReal (1 / 2) * volume (nodeCell Q₀ α₀) ≤ volume (G α₀) := by
        have hdiff := measure_sdiff (hB_sub α₀ hα₀F) (hB_meas α₀ hα₀F).nullMeasurableSet
          (ne_top_of_le_ne_top (nodeCube Q₀ α₀).measure_toIco_ne_top
            (measure_mono (hB_sub α₀ hα₀F)))
        change volume (G α₀) = volume (nodeCell Q₀ α₀) - volume (B α₀) at hdiff
        rw [hdiff]
        refine ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top
          (nodeCube Q₀ α₀).measure_toIco_ne_top (measure_mono (hB_sub α₀ hα₀F))) ?_
        calc ENNReal.ofReal (1 / 2) * volume (nodeCell Q₀ α₀) + volume (B α₀)
            ≤ ENNReal.ofReal (1 / 2) * volume (nodeCell Q₀ α₀) +
                ENNReal.ofReal (1 / 2) * volume (nodeCell Q₀ α₀) :=
              add_le_add le_rfl (hB_vol α₀ hα₀F)
          _ = volume (nodeCell Q₀ α₀) := by
              rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
              norm_num
      have havg_W : ENNReal.ofReal (1 / 2 * c α₀) ≤ cubeAverageENNReal (nodeCube Q₀ α₀) W := by
        rw [cubeAverageENNReal_def, ← (nodeCube Q₀ α₀).setLIntegral_toIco]
        have hW_ge : ∀ y ∈ nodeCell Q₀ α₀,
            (G α₀).indicator (fun _ ↦ ENNReal.ofReal (c α₀)) y ≤ W y := fun y _ ↦ by
          dsimp only [W]
          exact Finset.single_le_sum
            (f := fun α ↦ (G α).indicator (fun _ ↦ ENNReal.ofReal (c α)) y)
            (fun _ _ ↦ zero_le) hα₀F
        have hint : ENNReal.ofReal (c α₀) * volume (G α₀) ≤ ∫⁻ y in nodeCell Q₀ α₀, W y := by
          calc ENNReal.ofReal (c α₀) * volume (G α₀)
              = ∫⁻ y in nodeCell Q₀ α₀,
                  (G α₀).indicator (fun _ ↦ ENNReal.ofReal (c α₀)) y := by
                rw [setLIntegral_indicator ((measurableSet_nodeCell Q₀ α₀).diff (hB_meas α₀ hα₀F)),
                  Set.inter_eq_left.mpr Set.sdiff_subset, setLIntegral_const]
            _ ≤ ∫⁻ y in nodeCell Q₀ α₀, W y :=
                setLIntegral_mono' (measurableSet_nodeCell Q₀ α₀) hW_ge
        calc ENNReal.ofReal (1 / 2 * c α₀)
            = (ENNReal.ofReal (nodeCube Q₀ α₀).volume)⁻¹ *
                (ENNReal.ofReal (c α₀) * (ENNReal.ofReal (1 / 2) * volume (nodeCell Q₀ α₀))) := by
              rw [show volume (nodeCell Q₀ α₀) = ENNReal.ofReal (nodeCube Q₀ α₀).volume from
                  (nodeCube Q₀ α₀).measure_toIco,
                ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
              calc ENNReal.ofReal (1 / 2) * ENNReal.ofReal (c α₀)
                  = ((ENNReal.ofReal (nodeCube Q₀ α₀).volume)⁻¹ *
                      ENNReal.ofReal (nodeCube Q₀ α₀).volume) *
                      (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (c α₀)) := by
                    rw [ENNReal.inv_mul_cancel
                      (ENNReal.ofReal_pos.mpr (nodeCube Q₀ α₀).volume_pos).ne'
                      ENNReal.ofReal_ne_top, one_mul]
                _ = _ := by ac_rfl
          _ ≤ (ENNReal.ofReal (nodeCube Q₀ α₀).volume)⁻¹ *
                (ENNReal.ofReal (c α₀) * volume (G α₀)) :=
              mul_le_mul_right (mul_le_mul_right hG_vol _) _
          _ ≤ (ENNReal.ofReal (nodeCube Q₀ α₀).volume)⁻¹ * ∫⁻ y in nodeCell Q₀ α₀, W y :=
              mul_le_mul_right hint _
      calc ENNReal.ofReal (1 / 4) * ENNReal.ofReal (∑ α ∈ Fx, c α)
          ≤ ENNReal.ofReal (1 / 4) * ENNReal.ofReal (2 * c α₀) :=
            mul_le_mul_right (ENNReal.ofReal_le_ofReal hsum_le) _
        _ = ENNReal.ofReal (1 / 2 * c α₀) := by
            rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
        _ ≤ cubeAverageENNReal (nodeCube Q₀ α₀) W := havg_W
        _ ≤ hardyLittlewoodMaximalENNReal W x :=
            cubeAverageENNReal_le_hardyLittlewoodMaximalENNReal _
              ((nodeCube Q₀ α₀).toIco_subset_toSet hx_α₀)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hFx, Finset.sum_empty, ENNReal.ofReal_zero, mul_zero]
      exact zero_le
  have hU_le_AW : ENNReal.ofReal (1 / 4) * varLpNormENNReal p Set.univ U ≤
      ENNReal.ofReal A * varLpNormENNReal p Set.univ W := by
    rw [← varLpNormENNReal_const_mul hp.memP1.memP0.pos ENNReal.ofReal_ne_top]
    exact (varLpNormENNReal_mono (fun x ↦ (hp.memP1.memP0.pos x).le) hMW_pt).trans (hM W hW_fin)
  have hconc := varLpNormENNReal_rpow_expSupUniv_add_le hp hV_meas hW_meas hVW_eq
  have hV_nt : varLpNormENNReal p Set.univ V ≠ ⊤ :=
    ((varLpNormENNReal_mono (fun x ↦ (hp.memP1.memP0.pos x).le)
      fun x ↦ by rw [← hVW_eq x]; exact le_self_add).trans_lt hU_fin).ne
  set nU := (varLpNormENNReal p Set.univ U).toReal
  set nV := (varLpNormENNReal p Set.univ V).toReal
  set nW := (varLpNormENNReal p Set.univ W).toReal
  have hnW_ge : (1 / (4 * A)) * nU ≤ nW := by
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW_fin.ne) hU_le_AW
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal hA0.le] at htr
    have hdiv : 1 / 4 * nU / A ≤ nW := (div_le_iff₀ hA0).mpr (by linarith)
    exact (by field_simp [hA0.ne'] : (1 / (4 * A)) * nU = 1 / 4 * nU / A).trans_le hdiv
  have hconc_r : nV ^ s + nW ^ s ≤ nU ^ s := by
    have htr := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hs0.le hU_fin.ne) hconc
    rw [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg hs0.le hV_nt)
        (ENNReal.rpow_ne_top_of_nonneg hs0.le hW_fin.ne),
      ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at htr
    exact htr
  have h4A_lt1 : (1 / (4 * A)) ^ s < 1 :=
    Real.rpow_lt_one (by positivity) (by rw [div_lt_one (by positivity)]; linarith) hs0
  have hnV_s : nV ^ s ≤ (1 - (1 / (4 * A)) ^ s) * nU ^ s := by
    have hWs : ((1 / (4 * A)) * nU) ^ s ≤ nW ^ s :=
      Real.rpow_le_rpow (by positivity) hnW_ge hs0.le
    rw [Real.mul_rpow (by positivity) ENNReal.toReal_nonneg] at hWs
    linarith
  have hnV_le : nV ≤ (1 - (1 / (4 * A)) ^ s) ^ (1 / s) * nU := by
    calc nV = (nV ^ s) ^ (1 / s) := by
          rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hs0.ne', Real.rpow_one]
      _ ≤ ((1 - (1 / (4 * A)) ^ s) * nU ^ s) ^ (1 / s) :=
          Real.rpow_le_rpow (by positivity) hnV_s (by positivity)
      _ = (1 - (1 / (4 * A)) ^ s) ^ (1 / s) * nU := by
          rw [Real.mul_rpow (by linarith) (by positivity),
            ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hs0.ne', Real.rpow_one]
  rw [← ENNReal.ofReal_toReal hV_nt, ← ENNReal.ofReal_toReal hU_fin.ne,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _)]
  exact ENNReal.ofReal_le_ofReal hnV_le

end LacunaryContraction

/-! ### Principal-cube corona decomposition and sparse operator bound on $L^{p(\cdot)}$ -/

section SparseCorona

variable {n K : ℕ}

instance instDecidableRelNodeLE : DecidableRel (@NodeLE n K) := fun α β ↦
  decidable_of_iff (∃ h : (β.1 : ℕ) ≤ (α.1 : ℕ), β.2 = AxisCube.dyadicAncestorIdx h α.2) Iff.rfl

instance instDecidableRelNodeLT : DecidableRel (@NodeLT n K) := fun _ _ ↦ instDecidableAnd

/-- Top-down principal ancestor map on a finite set `Spos` of dyadic nodes with jump factor `2`. -/
noncomputable def principalAnc (Spos : Finset (DyadicNode n K)) (avg : DyadicNode n K → ℝ)
    (α : DyadicNode n K) : DyadicNode n K :=
  let anc := Spos.filter (fun β ↦ NodeLT α β)
  if h : anc.Nonempty then
    let β₀ := (anc.exists_max_image (fun β ↦ (β.1 : ℕ)) h).choose
    let p₀ := principalAnc Spos avg β₀
    @ite _ (2 * avg p₀ < avg α) (Classical.propDecidable _) α p₀
  else α
termination_by (α.1 : ℕ)
decreasing_by
  exact (Finset.mem_filter.mp (anc.exists_max_image (fun β ↦ (β.1 : ℕ)) h).choose_spec.1).2.2

lemma principalAnc_props {Spos : Finset (DyadicNode n K)} {avg : DyadicNode n K → ℝ}
    (havg : ∀ α ∈ Spos, 0 ≤ avg α) {α : DyadicNode n K} (hα : α ∈ Spos) :
    principalAnc Spos avg α ∈ Spos ∧
      principalAnc Spos avg (principalAnc Spos avg α) = principalAnc Spos avg α ∧
      NodeLE α (principalAnc Spos avg α) ∧
      avg α ≤ 2 * avg (principalAnc Spos avg α) := by
  classical
  induction hd : (α.1 : ℕ) using Nat.strong_induction_on generalizing α with
  | _ d ih =>
    let anc := Spos.filter (fun β ↦ NodeLT α β)
    by_cases h : anc.Nonempty
    · let β₀ := (anc.exists_max_image (fun β ↦ (β.1 : ℕ)) h).choose
      have hβ₀_mem : β₀ ∈ anc := (anc.exists_max_image (fun β ↦ (β.1 : ℕ)) h).choose_spec.1
      obtain ⟨hβ₀S, hlt_β₀⟩ := Finset.mem_filter.mp hβ₀_mem
      let p₀ := principalAnc Spos avg β₀
      by_cases hjump : 2 * avg p₀ < avg α
      · have hp_eq : principalAnc Spos avg α = α := by
          dsimp only [p₀, β₀, anc] at hjump; rw [principalAnc]
          simp only [anc, h, ↓reduceDIte, hjump, ↓reduceIte]
        rw [hp_eq]
        exact ⟨hα, hp_eq, NodeLE.refl α, by linarith [havg α hα]⟩
      · have hp_eq : principalAnc Spos avg α = p₀ := by
          dsimp only [p₀, β₀, anc] at hjump; rw [principalAnc]
          simp only [anc, h, ↓reduceDIte, hjump, ↓reduceIte, p₀, β₀]
        obtain ⟨hp₀S, hp₀_idem, hp₀_le, _⟩ := ih (β₀.1 : ℕ) (hd ▸ hlt_β₀.2) hβ₀S rfl
        rw [hp_eq]
        exact ⟨hp₀S, hp₀_idem, hlt_β₀.1.trans hp₀_le, not_lt.mp hjump⟩
    · have hp_eq : principalAnc Spos avg α = α := by rw [principalAnc]; simp [anc, h]
      rw [hp_eq]
      exact ⟨hα, hp_eq, NodeLE.refl α, by linarith [havg α hα]⟩

lemma principalAnc_convex {Spos : Finset (DyadicNode n K)} {avg : DyadicNode n K → ℝ}
    {α γ : DyadicNode n K} (hα : α ∈ Spos) (hγ : γ ∈ Spos)
    (hαγ : NodeLE α γ) (hγp : NodeLE γ (principalAnc Spos avg α)) :
    principalAnc Spos avg γ = principalAnc Spos avg α := by
  classical
  induction hd : (α.1 : ℕ) using Nat.strong_induction_on generalizing α with
  | _ d ih =>
    rcases nodeLE_iff_le_or_lt.mp hαγ with rfl | hlt_αγ
    · rfl
    have hp_ne : principalAnc Spos avg α ≠ α := fun heq ↦ by
      rw [heq] at hγp; exact (hlt_αγ.trans_le hγp).ne rfl
    let anc := Spos.filter (fun β ↦ NodeLT α β)
    have hne_anc : anc.Nonempty := ⟨γ, Finset.mem_filter.mpr ⟨hγ, hlt_αγ⟩⟩
    let β₀ := (anc.exists_max_image (fun β ↦ (β.1 : ℕ)) hne_anc).choose
    have hβ₀_spec := (anc.exists_max_image (fun β ↦ (β.1 : ℕ)) hne_anc).choose_spec
    obtain ⟨hβ₀S, hlt_αβ₀⟩ := Finset.mem_filter.mp hβ₀_spec.1
    have hβ₀_γ : NodeLE β₀ γ :=
      nodeLE_of_common_descendant_le hlt_αβ₀.1 hlt_αγ.1
        (hβ₀_spec.2 γ (Finset.mem_filter.mpr ⟨hγ, hlt_αγ⟩))
    have hp_eq_β₀ : principalAnc Spos avg α = principalAnc Spos avg β₀ := by
      have h_unfold : principalAnc Spos avg α =
          @ite _ (2 * avg (principalAnc Spos avg β₀) < avg α) (Classical.propDecidable _)
            α (principalAnc Spos avg β₀) := by
        rw [principalAnc]; simp [anc, hne_anc, β₀]
      by_cases hjump : 2 * avg (principalAnc Spos avg β₀) < avg α
      · simp only [hjump, ↓reduceIte] at h_unfold; exact absurd h_unfold hp_ne
      · simp only [hjump, ↓reduceIte] at h_unfold; exact h_unfold
    rw [hp_eq_β₀] at hγp ⊢
    exact ih (β₀.1 : ℕ) (hd ▸ hlt_αβ₀.2) hβ₀S hβ₀_γ hγp rfl

lemma principalAnc_lacunary {Spos : Finset (DyadicNode n K)} {avg : DyadicNode n K → ℝ}
    (havg : ∀ α ∈ Spos, 0 < avg α) {p₁ p₂ : DyadicNode n K}
    (hp₁ : p₁ ∈ Spos) (hp₁_fix : principalAnc Spos avg p₁ = p₁)
    (hp₂ : p₂ ∈ Spos) (hp₂_fix : principalAnc Spos avg p₂ = p₂)
    (hlt : NodeLT p₁ p₂) : 2 * avg p₂ < avg p₁ := by
  classical
  induction hd : (p₁.1 : ℕ) using Nat.strong_induction_on generalizing p₁ with
  | _ d ih =>
    let anc := Spos.filter (fun β ↦ NodeLT p₁ β)
    have hne_anc : anc.Nonempty := ⟨p₂, Finset.mem_filter.mpr ⟨hp₂, hlt⟩⟩
    let β₀ := (anc.exists_max_image (fun β ↦ (β.1 : ℕ)) hne_anc).choose
    have hβ₀_spec := (anc.exists_max_image (fun β ↦ (β.1 : ℕ)) hne_anc).choose_spec
    obtain ⟨hβ₀S, hlt_β₀⟩ := Finset.mem_filter.mp hβ₀_spec.1
    let q₀ := principalAnc Spos avg β₀
    obtain ⟨hq₀S, hq₀_fix, hβ₀_q₀, _⟩ :=
      principalAnc_props (fun α hα ↦ (havg α hα).le) hβ₀S
    have hq₀_ne_p₁ : q₀ ≠ p₁ := fun heq ↦ by
      have h1 : (q₀.1 : ℕ) ≤ (β₀.1 : ℕ) := hβ₀_q₀.1
      have h2 : (β₀.1 : ℕ) < (p₁.1 : ℕ) := hlt_β₀.2
      rw [heq] at h1; omega
    have hjump : 2 * avg q₀ < avg p₁ := by
      have h_unfold : principalAnc Spos avg p₁ =
          @ite _ (2 * avg q₀ < avg p₁) (Classical.propDecidable _) p₁ q₀ := by
        rw [principalAnc]; simp [anc, hne_anc, β₀, q₀]
      rw [hp₁_fix] at h_unfold
      by_contra hnot
      simp only [hnot, ↓reduceIte] at h_unfold
      exact hq₀_ne_p₁ h_unfold.symm
    have hβ₀_p₂ : NodeLE β₀ p₂ :=
      nodeLE_of_common_descendant_le hlt_β₀.1 hlt.1
        (hβ₀_spec.2 p₂ (Finset.mem_filter.mpr ⟨hp₂, hlt⟩))
    rcases nodeLE_total_of_common_descendant hβ₀_q₀ hβ₀_p₂ with hq₀_p₂ | hp₂_q₀
    · rcases nodeLE_iff_le_or_lt.mp hq₀_p₂ with rfl | hlt_q₀
      · exact hjump
      · have h_ih := ih (q₀.1 : ℕ) (hd ▸ lt_of_le_of_lt hβ₀_q₀.1 hlt_β₀.2) hq₀S hq₀_fix hlt_q₀ rfl
        linarith [havg p₂ hp₂]
    · have hp₂_eq := principalAnc_convex hβ₀S hp₂ hβ₀_p₂ hp₂_q₀
      rw [hp₂_fix] at hp₂_eq
      subst hp₂_eq; exact hjump

/-- Uniform $L^{p(\cdot)}$ boundedness of positive $\frac{1}{2}$-sparse operators on bounded-depth
dyadic trees whenever $p \in \mathscr{B}(\mathbb{R}^n)$. -/
theorem varLpNormENNReal_sparse_le {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : MemP p)
    {A : ℝ} (hA1 : 1 ≤ A)
    (hM : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞, varLpNormENNReal p Set.univ g < ⊤ →
      varLpNormENNReal p Set.univ (hardyLittlewoodMaximalENNReal g) ≤
        ENNReal.ofReal A * varLpNormENNReal p Set.univ g) :
    ∃ C_sp > 0, ∀ (Q₀ : AxisCube n) (K : ℕ) (S : Finset (DyadicNode n K))
      (E : DyadicNode n K → Set (EuclideanSpace ℝ (Fin n))),
      (∀ α ∈ S, MeasurableSet (E α)) →
      (∀ α ∈ S, E α ⊆ nodeCell Q₀ α) →
      (∀ α ∈ S, volume (nodeCell Q₀ α) ≤ 2 * volume (E α)) →
      (S : Set (DyadicNode n K)).PairwiseDisjoint E →
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞), Measurable f →
        varLpNormENNReal p Set.univ f < ⊤ →
        varLpNormENNReal p Set.univ
          (fun x ↦ ∑ α ∈ S,
            (nodeCell Q₀ α).indicator (fun _ ↦ cubeAverageENNReal (nodeCube Q₀ α) f) x) ≤
          ENNReal.ofReal C_sp * varLpNormENNReal p Set.univ f := by
  classical
  set s := expSupUniv p
  have hs1 : 1 < s := (hp.one_lt 0).trans_le (hp.memP1.memP0.le_expSupUniv 0)
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hA0 : 0 < A := zero_lt_one.trans_le hA1
  set ρ : ℝ := (1 - (1 / (4 * A)) ^ s) ^ (1 / s)
  have h4A_lt1 : (1 / (4 * A)) ^ s < 1 :=
    Real.rpow_lt_one (by positivity) (by rw [div_lt_one (by positivity)]; linarith) hs0
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (sub_pos.mpr h4A_lt1) _
  have hρ_lt1 : ρ < 1 := Real.rpow_lt_one (sub_nonneg.mpr h4A_lt1.le)
    (sub_lt_self 1 (by positivity)) (by positivity)
  refine ⟨16 * A / (1 - ρ), by positivity, ?_⟩
  intro Q₀ K S E hE_meas hE_sub hE_vol hE_disj f hf_meas hf_fin
  have hf_Q₀_fin : ∫⁻ y in Q₀.toSet, f y < ⊤ :=
    setLIntegral_lt_top_of_varLpNormENNReal_lt_top hp.memP1 hf_fin Q₀
  have havg_nt : ∀ α : DyadicNode n K, cubeAverageENNReal (nodeCube Q₀ α) f ≠ ⊤ := fun α ↦ by
    rw [cubeAverageENNReal_def]
    exact ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (nodeCube Q₀ α).volume_pos).ne')
      (ne_top_of_le_ne_top hf_Q₀_fin.ne (lintegral_mono'
        (Measure.restrict_mono (Q₀.dyadicSubcube_toSet_subset _ _) le_rfl) le_rfl))
  let avg (α : DyadicNode n K) : ℝ := (cubeAverageENNReal (nodeCube Q₀ α) f).toReal
  let Spos := S.filter (fun α ↦ 0 < avg α)
  have hSpos_sum : ∀ x,
      ∑ α ∈ S, (nodeCell Q₀ α).indicator (fun _ ↦ cubeAverageENNReal (nodeCube Q₀ α) f) x =
      ∑ α ∈ Spos, (nodeCell Q₀ α).indicator (fun _ ↦ ENNReal.ofReal (avg α)) x := fun x ↦ by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hpos : 0 < avg α
    · simp [hpos, avg, ENNReal.ofReal_toReal (havg_nt α)]
    · have h0 : cubeAverageENNReal (nodeCube Q₀ α) f = 0 := by
        have htr0 : avg α = 0 := le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg
        rw [← ENNReal.ofReal_toReal (havg_nt α)]
        change ENNReal.ofReal (avg α) = 0
        rw [htr0, ENNReal.ofReal_zero]
      simp [hpos, h0]
  simp_rw [hSpos_sum]
  let π := principalAnc Spos avg
  have havg_pos : ∀ α ∈ Spos, 0 < avg α := fun _ hα ↦ (Finset.mem_filter.mp hα).2
  have havg_nn : ∀ α ∈ Spos, 0 ≤ avg α := fun α hα ↦ (havg_pos α hα).le
  let corAnc (q : DyadicNode n K) : Finset (DyadicNode n K) :=
    Spos.filter (fun β ↦ π β = π q ∧ NodeLT q β)
  let corDepth (q : DyadicNode n K) : ℕ := (corAnc q).card
  have hcor_strict : ∀ {q₁ q₂ : DyadicNode n K}, q₁ ∈ Spos → q₂ ∈ Spos →
      π q₁ = π q₂ → NodeLT q₁ q₂ → corDepth q₂ < corDepth q₁ := by
    intro q₁ q₂ _ hq₂ hπ hlt
    refine Finset.card_lt_card ⟨fun β hβ ↦ ?_, fun hsub ↦ ?_⟩
    · obtain ⟨hβS, hπβ, hltβ⟩ := Finset.mem_filter.mp hβ
      exact Finset.mem_filter.mpr ⟨hβS, hπβ.trans hπ.symm, hlt.1.trans_lt hltβ⟩
    · have hmem := hsub (Finset.mem_filter.mpr ⟨hq₂, hπ.symm, hlt⟩)
      exact (Finset.mem_filter.mp hmem).2.2.ne rfl
  have hcor_le_gen : ∀ q ∈ Spos, corDepth q ≤ (q.1 : ℕ) := fun q _ ↦ by
    have hinj : Set.InjOn (fun β : DyadicNode n K ↦ (β.1 : ℕ)) (corAnc q) := by
      intro β₁ hβ₁ β₂ hβ₂ heq
      have h₁ := (Finset.mem_filter.mp hβ₁).2.2.1
      have h₂ := (Finset.mem_filter.mp hβ₂).2.2.1
      have heq' : (β₁.1 : ℕ) = (β₂.1 : ℕ) := heq
      exact (nodeLE_of_common_descendant_le h₁ h₂ (Nat.le_of_eq heq'.symm)).antisymm
        (nodeLE_of_common_descendant_le h₂ h₁ (Nat.le_of_eq heq'))
    calc (corAnc q).card
        = ((corAnc q).image (fun β ↦ (β.1 : ℕ))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (q.1 : ℕ)).card := Finset.card_le_card fun k hk ↦ by
          obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hβ).2.2.2
      _ = (q.1 : ℕ) := Finset.card_range _
  have hex_anc_depth : ∀ {α : DyadicNode n K}, α ∈ Spos → ∀ r ≤ corDepth α,
      ∃ q ∈ Spos, π q = π α ∧ NodeLE α q ∧ corDepth q = r := by
    intro α hα r hr
    let C := Spos.filter (fun β ↦ π β = π α ∧ NodeLE α β)
    have hαC : α ∈ C := Finset.mem_filter.mpr ⟨hα, rfl, NodeLE.refl α⟩
    have hcorAnc_sub : corAnc α = C.erase α := by
      ext β
      simp only [corAnc, C, Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨hβS, hπ, hlt⟩ ↦ ⟨hlt.ne.symm, hβS, hπ, hlt.1⟩,
        fun ⟨hne, hβS, hπ, hle⟩ ↦ ⟨hβS, hπ, ?_⟩⟩
      rcases nodeLE_iff_le_or_lt.mp hle with rfl | hlt
      · exact absurd rfl hne
      · exact hlt
    have hC_card : C.card = corDepth α + 1 := by
      change C.card = (corAnc α).card + 1
      rw [hcorAnc_sub, Finset.card_erase_of_mem hαC]
      exact (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨α, hαC⟩)).symm
    have hdepth_lt : ∀ β ∈ C, corDepth β < C.card := fun β hβ ↦ by
      rw [hC_card, Nat.lt_succ_iff]
      obtain ⟨hβS, hπβ, hleβ⟩ := Finset.mem_filter.mp hβ
      rcases nodeLE_iff_le_or_lt.mp hleβ with rfl | hlt
      · exact le_rfl
      · exact (hcor_strict hα hβS hπβ.symm hlt).le
    let φ : C → Fin C.card := fun β ↦ ⟨corDepth β.1, hdepth_lt β.1 β.2⟩
    have hφ_inj : Function.Injective φ := by
      rintro ⟨β₁, hβ₁⟩ ⟨β₂, hβ₂⟩ heq
      have hcd : corDepth β₁ = corDepth β₂ := Fin.mk.inj heq
      obtain ⟨h₁S, hπ₁, hle₁⟩ := Finset.mem_filter.mp hβ₁
      obtain ⟨h₂S, hπ₂, hle₂⟩ := Finset.mem_filter.mp hβ₂
      rcases nodeLE_total_of_common_descendant hle₁ hle₂ with h12 | h21
      · rcases nodeLE_iff_le_or_lt.mp h12 with rfl | hlt
        · rfl
        · exact absurd hcd (hcor_strict h₁S h₂S (hπ₁.trans hπ₂.symm) hlt).ne'
      · rcases nodeLE_iff_le_or_lt.mp h21 with rfl | hlt
        · rfl
        · exact absurd hcd (hcor_strict h₂S h₁S (hπ₂.trans hπ₁.symm) hlt).ne
    have hφ_bij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by simp⟩
    obtain ⟨⟨q, hqC⟩, hq_eq⟩ := hφ_bij.2 ⟨r, by rw [hC_card]; omega⟩
    obtain ⟨hqS, hπq, hleq⟩ := Finset.mem_filter.mp hqC
    exact ⟨q, hqS, hπq, hleq, Fin.mk.inj hq_eq⟩
  let Fm (m : ℕ) : Finset (DyadicNode n K) := Spos.filter (fun q ↦ corDepth q = 4 * m)
  let Um (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
    ∑ q ∈ Fm m, (nodeCell Q₀ q).indicator (fun _ ↦ ENNReal.ofReal (avg (π q))) x
  have hFm_disj_cor : ∀ m, ∀ q₁ ∈ Fm m, ∀ q₂ ∈ Fm m, π q₁ = π q₂ → q₁ ≠ q₂ →
      Disjoint (nodeCell Q₀ q₁) (nodeCell Q₀ q₂) := by
    intro m q₁ hq₁ q₂ hq₂ hπ hne
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hnon
    have hinter := Set.nonempty_iff_ne_empty.mpr hnon
    obtain ⟨hq₁S, hcd₁⟩ := Finset.mem_filter.mp hq₁
    obtain ⟨hq₂S, hcd₂⟩ := Finset.mem_filter.mp hq₂
    rcases le_total (q₂.1 : ℕ) (q₁.1 : ℕ) with hle | hle
    · rcases nodeLE_iff_le_or_lt.mp (nodeLE_of_nonempty_inter hinter hle) with rfl | hlt
      · exact hne rfl
      · exact absurd (hcd₂.trans hcd₁.symm) (hcor_strict hq₁S hq₂S hπ hlt).ne
    · rcases nodeLE_iff_le_or_lt.mp
        (nodeLE_of_nonempty_inter (Set.inter_comm _ _ ▸ hinter) hle) with rfl | hlt
      · exact hne rfl
      · exact absurd (hcd₁.trans hcd₂.symm) (hcor_strict hq₂S hq₁S hπ.symm hlt).ne
  have hFm_lac : ∀ m, ∀ q₁ ∈ Fm m, ∀ q₂ ∈ Fm m, NodeLT q₁ q₂ →
      2 * avg (π q₂) ≤ avg (π q₁) := by
    intro m q₁ hq₁ q₂ hq₂ hlt
    obtain ⟨hq₁S, _⟩ := Finset.mem_filter.mp hq₁
    obtain ⟨hq₂S, _⟩ := Finset.mem_filter.mp hq₂
    have hπ_ne : π q₁ ≠ π q₂ := fun hπ ↦
      Set.disjoint_left.mp (hFm_disj_cor m q₁ hq₁ q₂ hq₂ hπ hlt.ne)
        (nodeCube Q₀ q₁).center_mem_toIco
        (hlt.1.nodeCell_subset Q₀ (nodeCube Q₀ q₁).center_mem_toIco)
    obtain ⟨hp₁S, hp₁_fix, hq₁_p₁, _⟩ := principalAnc_props havg_nn hq₁S
    obtain ⟨hp₂S, hp₂_fix, hq₂_p₂, _⟩ := principalAnc_props havg_nn hq₂S
    have hlt_q₁_p₂ : NodeLT q₁ (π q₂) := hlt.trans_le hq₂_p₂
    rcases nodeLE_total_of_common_descendant hq₁_p₁ hlt_q₁_p₂.1 with hp₁_p₂ | hp₂_p₁
    · rcases nodeLE_iff_le_or_lt.mp hp₁_p₂ with heq | hlt_p
      · exact absurd heq hπ_ne
      · exact (principalAnc_lacunary havg_pos hp₁S hp₁_fix hp₂S hp₂_fix hlt_p).le
    · have hconv := principalAnc_convex hq₁S hp₂S hlt_q₁_p₂.1 hp₂_p₁
      rw [hp₂_fix] at hconv
      exact absurd hconv.symm hπ_ne
  have hpt_decomp : ∀ x,
      ∑ α ∈ Spos, (nodeCell Q₀ α).indicator (fun _ ↦ ENNReal.ofReal (avg α)) x ≤
        8 * ∑ m ∈ Finset.range (K + 1), Um m x := fun x ↦ by
    have hstep1 : ∑ α ∈ Spos, (nodeCell Q₀ α).indicator (fun _ ↦ ENNReal.ofReal (avg α)) x ≤
        2 * ∑ α ∈ Spos, (nodeCell Q₀ α).indicator (fun _ ↦ ENNReal.ofReal (avg (π α))) x := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun α hα ↦ ?_
      by_cases hx : x ∈ nodeCell Q₀ α
      · simp only [hx, indicator_of_mem]
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
        exact ENNReal.ofReal_le_ofReal (principalAnc_props havg_nn hα).2.2.2
      · simp [hx]
    have hstep2 : ∑ α ∈ Spos, (nodeCell Q₀ α).indicator (fun _ ↦ ENNReal.ofReal (avg (π α))) x ≤
        4 * ∑ m ∈ Finset.range (K + 1), Um m x := by
      let Sx := Spos.filter (fun α ↦ x ∈ nodeCell Q₀ α)
      have hlhs : ∑ α ∈ Spos, (nodeCell Q₀ α).indicator (fun _ ↦ ENNReal.ofReal (avg (π α))) x =
          ∑ α ∈ Sx, ENNReal.ofReal (avg (π α)) := by
        dsimp only [Sx]
        rw [Finset.sum_filter (s := Spos)]; refine Finset.sum_congr rfl fun α _ ↦ ?_
        by_cases hx : x ∈ nodeCell Q₀ α <;> simp [hx]
      rw [hlhs, Finset.mul_sum]
      have hpart : Sx = Finset.biUnion (Finset.range (K + 1))
          (fun m ↦ Sx.filter (fun α ↦ corDepth α / 4 = m)) := by
        ext α
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        refine ⟨fun hα ↦ ⟨corDepth α / 4, ?_, hα, rfl⟩, fun ⟨_, _, hα, _⟩ ↦ hα⟩
        have hcd_le : corDepth α ≤ K :=
          (hcor_le_gen α (Finset.mem_filter.mp hα).1).trans (Nat.lt_succ_iff.mp α.1.isLt)
        omega
      rw [hpart, Finset.sum_biUnion (fun m₁ _ m₂ _ hne ↦ Finset.disjoint_left.mpr
        fun α h₁ h₂ ↦ hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      let Sxm := Sx.filter (fun α ↦ corDepth α / 4 = m)
      let Fmx := (Fm m).filter (fun q ↦ x ∈ nodeCell Q₀ q)
      have hrhs_m : 4 * Um m x = ∑ q ∈ Fmx, 4 * ENNReal.ofReal (avg (π q)) := by
        dsimp only [Um, Fmx]
        rw [Finset.mul_sum, Finset.sum_filter (s := Fm m)]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases hx : x ∈ nodeCell Q₀ q <;> simp [hx]
      rw [hrhs_m]
      let parentM (α : DyadicNode n K) : DyadicNode n K :=
        if h : α ∈ Sxm then
          have hαS : α ∈ Spos := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
          have hm_eq : corDepth α / 4 = m := (Finset.mem_filter.mp h).2
          (hex_anc_depth hαS (4 * m) (by omega)).choose
        else α
      have hparent_mem : ∀ α ∈ Sxm, parentM α ∈ Fmx ∧ π (parentM α) = π α := fun α hα ↦ by
        have hαS : α ∈ Spos := (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).1
        have hxα : x ∈ nodeCell Q₀ α := (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).2
        have hm_eq : corDepth α / 4 = m := (Finset.mem_filter.mp hα).2
        have hspec := (hex_anc_depth hαS (4 * m) (by omega)).choose_spec
        have hp_eq : parentM α = (hex_anc_depth hαS (4 * m) (by omega)).choose := by
          simp only [parentM, hα, ↓reduceDIte]
        rw [hp_eq]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hspec.1, hspec.2.2.2⟩,
          hspec.2.2.1.nodeCell_subset Q₀ hxα⟩, hspec.2.1⟩
      have hfiber_sum : ∑ α ∈ Sxm, ENNReal.ofReal (avg (π α)) =
          ∑ q ∈ Fmx, ∑ _α ∈ Sxm.filter (fun α ↦ parentM α = q), ENNReal.ofReal (avg (π q)) := by
        have hunion : Sxm = Fmx.biUnion (fun q ↦ Sxm.filter (fun α ↦ parentM α = q)) := by
          ext α; simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun hα ↦ ⟨parentM α, (hparent_mem α hα).1, hα, rfl⟩, fun ⟨_, _, hα, _⟩ ↦ hα⟩
        have hdisj_fib : (Fmx : Set (DyadicNode n K)).PairwiseDisjoint
            (fun q ↦ Sxm.filter (fun α ↦ parentM α = q)) :=
          fun q₁ _ q₂ _ hne ↦ Finset.disjoint_left.mpr fun α h₁ h₂ ↦
            hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
        calc ∑ α ∈ Sxm, ENNReal.ofReal (avg (π α))
            = ∑ α ∈ Sxm, ENNReal.ofReal (avg (π (parentM α))) :=
              Finset.sum_congr rfl fun α hα ↦ by rw [(hparent_mem α hα).2]
          _ = ∑ q ∈ Fmx, ∑ α ∈ Sxm.filter (fun α ↦ parentM α = q),
                ENNReal.ofReal (avg (π (parentM α))) := by
              conv_lhs => rw [hunion]
              exact Finset.sum_biUnion hdisj_fib
          _ = ∑ q ∈ Fmx, ∑ _α ∈ Sxm.filter (fun α ↦ parentM α = q),
                ENNReal.ofReal (avg (π q)) :=
              Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun α hα ↦ by
                rw [(Finset.mem_filter.mp hα).2]
      rw [hfiber_sum]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      let fib := Sxm.filter (fun α ↦ parentM α = q)
      have hcard4 : fib.card ≤ 4 := by
        let ψ : fib → Fin 4 := fun α ↦
          ⟨corDepth α.1 - 4 * m, by
            have hm_eq := (Finset.mem_filter.mp (Finset.mem_filter.mp α.2).1).2
            omega⟩
        have hψ_inj : Function.Injective ψ := by
          rintro ⟨α₁, hα₁⟩ ⟨α₂, hα₂⟩ heq
          obtain ⟨hα₁m, hp₁⟩ := Finset.mem_filter.mp hα₁
          obtain ⟨hα₂m, hp₂⟩ := Finset.mem_filter.mp hα₂
          obtain ⟨⟨hα₁S, hx₁⟩, hm₁⟩ := (Finset.mem_filter.mp hα₁m).imp_left Finset.mem_filter.mp
          obtain ⟨⟨hα₂S, hx₂⟩, hm₂⟩ := (Finset.mem_filter.mp hα₂m).imp_left Finset.mem_filter.mp
          have hsub_eq : corDepth α₁ - 4 * m = corDepth α₂ - 4 * m := Fin.mk.inj heq
          have hcd_eq : corDepth α₁ = corDepth α₂ := by omega
          have hπ_eq : π α₁ = π α₂ := by
            rw [← (hparent_mem α₁ hα₁m).2, hp₁, ← hp₂, (hparent_mem α₂ hα₂m).2]
          rcases le_total (α₂.1 : ℕ) (α₁.1 : ℕ) with hle | hle
          · rcases nodeLE_iff_le_or_lt.mp (nodeLE_of_nonempty_inter ⟨x, hx₁, hx₂⟩ hle) with
              rfl | hlt
            · rfl
            · exact absurd hcd_eq (hcor_strict hα₁S hα₂S hπ_eq hlt).ne'
          · rcases nodeLE_iff_le_or_lt.mp (nodeLE_of_nonempty_inter ⟨x, hx₂, hx₁⟩ hle) with
              rfl | hlt
            · rfl
            · exact absurd hcd_eq (hcor_strict hα₂S hα₁S hπ_eq.symm hlt).ne
        have hcard_le := Fintype.card_le_of_injective ψ hψ_inj
        simpa [Fintype.card_coe] using hcard_le
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_left (by exact_mod_cast hcard4) _
    calc ∑ α ∈ Spos, (nodeCell Q₀ α).indicator (fun _ ↦ ENNReal.ofReal (avg α)) x
        ≤ 2 * ∑ α ∈ Spos, (nodeCell Q₀ α).indicator (fun _ ↦ ENNReal.ofReal (avg (π α))) x := hstep1
      _ ≤ 2 * (4 * ∑ m ∈ Finset.range (K + 1), Um m x) := mul_le_mul_right hstep2 2
      _ = 8 * ∑ m ∈ Finset.range (K + 1), Um m x := by rw [← mul_assoc]; norm_num
  let Child (m : ℕ) (q : DyadicNode n K) : Finset (DyadicNode n K) :=
    (Fm (m + 1)).filter (fun q' ↦ π q' = π q ∧ NodeLT q' q)
  let Bm (m : ℕ) (q : DyadicNode n K) : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋃ q' ∈ Child m q, nodeCell Q₀ q'
  have hBm_meas : ∀ m, ∀ q ∈ Fm m, MeasurableSet (Bm m q) := fun m q _ ↦
    (Child m q).measurableSet_biUnion fun q' _ ↦ measurableSet_nodeCell Q₀ q'
  have hBm_sub : ∀ m, ∀ q ∈ Fm m, Bm m q ⊆ nodeCell Q₀ q := by
    intro m q _ x hx
    simp only [Bm, mem_iUnion, exists_prop] at hx
    obtain ⟨q', hq', hxq'⟩ := hx
    exact (Finset.mem_filter.mp hq').2.2.1.nodeCell_subset Q₀ hxq'
  have hUm_succ : ∀ m x, Um (m + 1) x =
      ∑ q ∈ Fm m, (Bm m q).indicator (fun _ ↦ ENNReal.ofReal (avg (π q))) x := fun m x ↦ by
    have hunion : Fm (m + 1) = (Fm m).biUnion (Child m) := by
      ext q'
      simp only [Finset.mem_biUnion, Child, Finset.mem_filter]
      refine ⟨fun hq' ↦ ?_, fun ⟨_, _, hq', _⟩ ↦ hq'⟩
      obtain ⟨hq'S, hcd'⟩ := Finset.mem_filter.mp hq'
      obtain ⟨q₀, hq₀S, hπ₀, hle₀, hcd₀⟩ := hex_anc_depth hq'S (4 * m) (by omega)
      have hlt₀ : NodeLT q' q₀ := by
        rcases nodeLE_iff_le_or_lt.mp hle₀ with rfl | hlt
        · omega
        · exact hlt
      exact ⟨q₀, Finset.mem_filter.mpr ⟨hq₀S, hcd₀⟩, hq', hπ₀.symm, hlt₀⟩
    have hdisj_ch : (Fm m : Set (DyadicNode n K)).PairwiseDisjoint (Child m) := by
      intro q₁ hq₁ q₂ hq₂ hne
      refine Finset.disjoint_left.mpr fun q' h₁ h₂ ↦ hne ?_
      obtain ⟨_, hπ₁, hlt₁⟩ := Finset.mem_filter.mp h₁
      obtain ⟨_, hπ₂, hlt₂⟩ := Finset.mem_filter.mp h₂
      by_contra hne'
      exact Set.disjoint_left.mp (hFm_disj_cor m q₁ hq₁ q₂ hq₂ (hπ₁.symm.trans hπ₂) hne')
        (hlt₁.1.nodeCell_subset Q₀ (nodeCube Q₀ q').center_mem_toIco)
        (hlt₂.1.nodeCell_subset Q₀ (nodeCube Q₀ q').center_mem_toIco)
    dsimp only [Um]
    conv_lhs => rw [hunion]
    rw [Finset.sum_biUnion hdisj_ch]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hxB : x ∈ Bm m q
    · have hxB' := hxB
      simp only [Bm, mem_iUnion, exists_prop] at hxB'
      obtain ⟨q'₀, hq'₀, hx_q'₀⟩ := hxB'
      rw [Set.indicator_of_mem hxB, Finset.sum_eq_single q'₀]
      · rw [Set.indicator_of_mem hx_q'₀, (Finset.mem_filter.mp hq'₀).2.1]
      · intro q' hq' hne
        have hdisj' := hFm_disj_cor (m + 1) q' (Finset.mem_filter.mp hq').1
          q'₀ (Finset.mem_filter.mp hq'₀).1
          ((Finset.mem_filter.mp hq').2.1.trans (Finset.mem_filter.mp hq'₀).2.1.symm) hne
        exact Set.indicator_of_notMem (Set.disjoint_right.mp hdisj' hx_q'₀) _
      · intro hnot; exact absurd hq'₀ hnot
    · rw [Set.indicator_of_notMem hxB]
      refine Finset.sum_eq_zero fun q' hq' ↦ Set.indicator_of_notMem (fun hx' ↦ hxB ?_) _
      simp only [Bm, mem_iUnion, exists_prop]
      exact ⟨q', hq', hx'⟩
  have hBm_vol : ∀ m, ∀ q ∈ Fm m,
      volume (Bm m q) ≤ ENNReal.ofReal (1 / 2) * volume (nodeCell Q₀ q) := by
    intro m q hq
    obtain ⟨hqS, hcd_q⟩ := Finset.mem_filter.mp hq
    let Layer (j : Fin 4) : Finset (DyadicNode n K) :=
      Spos.filter (fun α ↦ π α = π q ∧ NodeLT α q ∧ corDepth α = 4 * m + (j : ℕ) + 1)
    have hLayer_cov : ∀ j : Fin 4, Bm m q ⊆ ⋃ α ∈ Layer j, nodeCell Q₀ α := fun j x hx ↦ by
      simp only [Bm, mem_iUnion, exists_prop] at hx ⊢
      obtain ⟨q', hq', hxq'⟩ := hx
      obtain ⟨hq'F, hπq', hlt_q'q⟩ := Finset.mem_filter.mp hq'
      obtain ⟨hq'S, hcd_q'⟩ := Finset.mem_filter.mp hq'F
      obtain ⟨α, hαS, hπα, hle_q'α, hcd_α⟩ :=
        hex_anc_depth hq'S (4 * m + (j : ℕ) + 1) (by omega)
      have hlt_αq : NodeLT α q := by
        rcases nodeLE_total_of_common_descendant hle_q'α hlt_q'q.1 with hαq | hqα
        · rcases nodeLE_iff_le_or_lt.mp hαq with rfl | hlt
          · omega
          · exact hlt
        · rcases nodeLE_iff_le_or_lt.mp hqα with rfl | hlt
          · omega
          · have hlt_cd := hcor_strict hqS hαS (hπα.trans hπq').symm hlt
            omega
      exact ⟨α, Finset.mem_filter.mpr ⟨hαS, hπα.trans hπq', hlt_αq, hcd_α⟩,
        hle_q'α.nodeCell_subset Q₀ hxq'⟩
    have hLayer_vol : ∀ j : Fin 4,
        volume (Bm m q) ≤ 2 * ∑ α ∈ Layer j, volume (E α) := fun j ↦ by
      calc volume (Bm m q)
          ≤ volume (⋃ α ∈ Layer j, nodeCell Q₀ α) := measure_mono (hLayer_cov j)
        _ ≤ ∑ α ∈ Layer j, volume (nodeCell Q₀ α) := measure_biUnion_finset_le (Layer j) _
        _ ≤ ∑ α ∈ Layer j, 2 * volume (E α) :=
            Finset.sum_le_sum fun α hα ↦
              hE_vol α (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).1
        _ = 2 * ∑ α ∈ Layer j, volume (E α) := (Finset.mul_sum _ _ _).symm
    let AllL : Finset (DyadicNode n K) := (Finset.univ : Finset (Fin 4)).biUnion Layer
    have hdisj_L : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint Layer := by
      intro j₁ _ j₂ _ hne
      refine Finset.disjoint_left.mpr fun α h₁ h₂ ↦ hne (Fin.ext ?_)
      have hc₁ := (Finset.mem_filter.mp h₁).2.2.2
      have hc₂ := (Finset.mem_filter.mp h₂).2.2.2
      omega
    have hAllL_sub : (AllL : Set (DyadicNode n K)) ⊆ (S : Set (DyadicNode n K)) := by
      intro α hα
      obtain ⟨_, _, hαL⟩ := Finset.mem_biUnion.mp hα
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hαL).1).1
    have hAllL_vol : ∑ α ∈ AllL, volume (E α) ≤ volume (nodeCell Q₀ q) := by
      rw [← measure_biUnion_finset (hE_disj.subset hAllL_sub)
        (fun α hα ↦ hE_meas α (hAllL_sub hα))]
      refine measure_mono fun y hy ↦ ?_
      simp only [mem_iUnion, exists_prop] at hy
      obtain ⟨α, hα, hyE⟩ := hy
      obtain ⟨_, _, hαL⟩ := Finset.mem_biUnion.mp hα
      exact ((Finset.mem_filter.mp hαL).2.2.1.1.nodeCell_subset Q₀) (hE_sub α (hAllL_sub hα) hyE)
    have hfour : 4 * volume (Bm m q) ≤ 2 * volume (nodeCell Q₀ q) := by
      calc 4 * volume (Bm m q)
          = ∑ _j : Fin 4, volume (Bm m q) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
        _ ≤ ∑ j : Fin 4, 2 * ∑ α ∈ Layer j, volume (E α) :=
            Finset.sum_le_sum fun j _ ↦ hLayer_vol j
        _ = 2 * ∑ α ∈ AllL, volume (E α) := by
            rw [← Finset.mul_sum, ← Finset.sum_biUnion hdisj_L]
        _ ≤ 2 * volume (nodeCell Q₀ q) := mul_le_mul_right hAllL_vol 2
    have hmul := mul_le_mul_right hfour ((4 : ℝ≥0∞)⁻¹)
    rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul] at hmul
    refine hmul.trans_eq ?_
    rw [← mul_assoc]
    congr 1
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]
    calc (4 : ℝ≥0∞)⁻¹ * 2 = ((2 : ℝ≥0∞) * 2)⁻¹ * 2 := by norm_num
      _ = 2⁻¹ * (2⁻¹ * 2) := by
          rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_assoc]
      _ = 2⁻¹ := by rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  have hUm0 : varLpNormENNReal p Set.univ (Um 0) ≤
      ENNReal.ofReal (2 * A) * varLpNormENNReal p Set.univ f := by
    have hpt0 : ∀ x, Um 0 x ≤ 2 * hardyLittlewoodMaximalENNReal f x :=
      lacunary_sum_le_maximal_of_avg Q₀ (Fm 0) f
        (fun q hq ↦ havg_nn (π q) (principalAnc_props havg_nn (Finset.mem_filter.mp hq).1).1)
        (fun q hq ↦ by
          obtain ⟨hqS, hcd0⟩ := Finset.mem_filter.mp hq
          rw [mul_zero] at hcd0
          obtain ⟨hpS, hp_fix, hle_qp, _⟩ := principalAnc_props havg_nn hqS
          have hπq_eq : π q = q := by
            rcases nodeLE_iff_le_or_lt.mp hle_qp with heq | hlt
            · exact heq.symm
            · have hmem : π q ∈ corAnc q := Finset.mem_filter.mpr ⟨hpS, hp_fix, hlt⟩
              have hpos : 0 < corDepth q := Finset.card_pos.mpr ⟨π q, hmem⟩
              omega
          rw [hπq_eq]
          exact (ENNReal.ofReal_toReal (havg_nt q)).le)
        (hFm_lac 0)
    calc varLpNormENNReal p Set.univ (Um 0)
        ≤ varLpNormENNReal p Set.univ (fun x ↦ 2 * hardyLittlewoodMaximalENNReal f x) :=
          varLpNormENNReal_mono (fun x ↦ (hp.memP1.memP0.pos x).le) hpt0
      _ = 2 * varLpNormENNReal p Set.univ (hardyLittlewoodMaximalENNReal f) :=
          varLpNormENNReal_const_mul hp.memP1.memP0.pos ENNReal.ofNat_ne_top
      _ ≤ 2 * (ENNReal.ofReal A * varLpNormENNReal p Set.univ f) :=
          mul_le_mul_right (hM f hf_fin) 2
      _ = ENNReal.ofReal (2 * A) * varLpNormENNReal p Set.univ f := by
          rw [← mul_assoc, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hUm_iter : ∀ m : ℕ, varLpNormENNReal p Set.univ (Um m) ≤
      ENNReal.ofReal (ρ ^ m) * varLpNormENNReal p Set.univ (Um 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsucc_eq : Um (m + 1) =
          fun x ↦ ∑ q ∈ Fm m, (Bm m q).indicator (fun _ ↦ ENNReal.ofReal (avg (π q))) x :=
        funext (hUm_succ m)
      rw [hsucc_eq]
      have hcontr := varLpNormENNReal_lacunary_bad_le hp hA1 hM Q₀ (Fm m)
        (fun q hq ↦ havg_nn (π q) (principalAnc_props havg_nn (Finset.mem_filter.mp hq).1).1)
        (hBm_meas m) (hBm_sub m) (hBm_vol m) (hFm_lac m)
      calc varLpNormENNReal p Set.univ
              (fun x ↦ ∑ q ∈ Fm m, (Bm m q).indicator (fun _ ↦ ENNReal.ofReal (avg (π q))) x)
          ≤ ENNReal.ofReal ρ * varLpNormENNReal p Set.univ (Um m) := hcontr
        _ ≤ ENNReal.ofReal ρ * (ENNReal.ofReal (ρ ^ m) * varLpNormENNReal p Set.univ (Um 0)) :=
            mul_le_mul_right ih _
        _ = ENNReal.ofReal (ρ ^ (m + 1)) * varLpNormENNReal p Set.univ (Um 0) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hρ_pos.le, pow_succ']
  have hgeom : ∑ m ∈ Finset.range (K + 1), ρ ^ m ≤ 1 / (1 - ρ) := by
    have htel : ∀ N : ℕ, (1 - ρ) * ∑ m ∈ Finset.range N, ρ ^ m = 1 - ρ ^ N := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    rw [le_div_iff₀ (sub_pos.mpr hρ_lt1), mul_comm, htel (K + 1)]
    linarith [pow_nonneg hρ_pos.le (K + 1)]
  calc varLpNormENNReal p Set.univ
          (fun x ↦ ∑ α ∈ Spos, (nodeCell Q₀ α).indicator (fun _ ↦ ENNReal.ofReal (avg α)) x)
      ≤ varLpNormENNReal p Set.univ
          (fun x ↦ 8 * ∑ m ∈ Finset.range (K + 1), Um m x) :=
        varLpNormENNReal_mono (fun x ↦ (hp.memP1.memP0.pos x).le) hpt_decomp
    _ = 8 * varLpNormENNReal p Set.univ (fun x ↦ ∑ m ∈ Finset.range (K + 1), Um m x) :=
        varLpNormENNReal_const_mul hp.memP1.memP0.pos ENNReal.ofNat_ne_top
    _ ≤ 8 * ∑ m ∈ Finset.range (K + 1), varLpNormENNReal p Set.univ (Um m) :=
        mul_le_mul_right (varLpNormENNReal_finset_sum_le hp.memP1 _ fun m _ ↦
          Finset.measurable_sum (Fm m) fun q _ ↦
            measurable_const.indicator (measurableSet_nodeCell Q₀ q)) 8
    _ ≤ 8 * ∑ m ∈ Finset.range (K + 1),
          ENNReal.ofReal (ρ ^ m) * varLpNormENNReal p Set.univ (Um 0) :=
        mul_le_mul_right (Finset.sum_le_sum fun m _ ↦ hUm_iter m) 8
    _ = 8 * (ENNReal.ofReal (∑ m ∈ Finset.range (K + 1), ρ ^ m) *
          varLpNormENNReal p Set.univ (Um 0)) := by
        rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun m _ ↦ pow_nonneg hρ_pos.le m]
    _ ≤ 8 * (ENNReal.ofReal (1 / (1 - ρ)) *
          (ENNReal.ofReal (2 * A) * varLpNormENNReal p Set.univ f)) :=
        mul_le_mul_right
          (mul_le_mul (ENNReal.ofReal_le_ofReal hgeom) hUm0 zero_le zero_le) 8
    _ = ENNReal.ofReal (16 * A / (1 - ρ)) * varLpNormENNReal p Set.univ f := by
        rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

end SparseCorona

end MeasureTheory.VariableLebesgue
