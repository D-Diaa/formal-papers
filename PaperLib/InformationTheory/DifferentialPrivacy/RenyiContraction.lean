module

public import PaperLib.InformationTheory.Divergence.Contraction.ChannelContraction
public import PaperLib.InformationTheory.DifferentialPrivacy.LocalContraction
public import PaperLib.InformationTheory.Renyi.Divergence

import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Rényi Divergence Contraction for Locally Differentially Private Markov Kernels

This module proves that every $\varepsilon$-locally differentially private Markov kernel
$W : \mathrm{Kernel}\, X\, Y$ ($\varepsilon \ge 0$) on arbitrary measurable spaces contracts the
Rényi divergence $D_\alpha$ of every extended order $\alpha \in [0, \infty]$ by at least the factor
$1 - e^{-\varepsilon}$, establishes the exact equivalence between $\varepsilon$-local differential
privacy and the max-divergence contraction bound $\eta_\infty(W) \le 1 - e^{-\varepsilon}$, and
deduces the general monotonicity bound $\eta_\alpha(W) \le \eta_\infty(W)$ for arbitrary Markov
kernels, all under standard Lean axioms.

1. **Max-divergence contraction and exact equivalence**: on arbitrary measurable spaces $X, Y$, an
   $\varepsilon$-locally differentially private Markov kernel satisfies
   $D_\infty(W \circ_{\mathrm{m}} P \Vert W \circ_{\mathrm{m}} Q) \le (1 - e^{-\varepsilon})
   D_\infty(P \Vert Q)$ for all probability measures $P, Q$. Conversely, the contraction bound
   $\eta_\infty(W) \le 1 - e^{-\varepsilon}$ implies $\varepsilon$-local differential privacy of
   $W$, yielding the exact characterization
   $\eta_\infty(W) \le 1 - e^{-\varepsilon} \iff \mathrm{IsLocalDPKernel}\, \varepsilon\, W$.
2. **Hellinger and Rényi divergence contraction for all orders $\alpha \in [0, \infty]$**: for
   $\alpha = 0$, mutual absolute continuity of output marginals gives $D_0(W \circ_{\mathrm{m}} P
   \Vert W \circ_{\mathrm{m}} Q) = 0$; for $0 < \alpha \le 1$, Doeblin minorization with factor
   $e^{-\varepsilon}$ and joint convexity of $D_\alpha$ yield contraction by $1 - e^{-\varepsilon}$;
   for $1 < \alpha < \infty$, an eventwise scalar inequality combining Hölder's inequality,
   convexity/concavity of power maps, and weighted AM--GM with the tilted measure $P_\alpha$ yields
   $H_\alpha(W \circ_{\mathrm{m}} P \Vert W \circ_{\mathrm{m}} Q) \le
   H_\alpha(P \Vert Q)^{1 - e^{-\varepsilon}}$ on arbitrary measurable spaces. Combining the
   equivalence at $\alpha = \infty$ with the uniform contraction bound yields
   $\eta_\alpha(W) \le \eta_\infty(W)$ for every Markov kernel $W$ and every
   $\alpha \in [0, \infty]$.
3. **Sharpness and non-vacuity witnesses**: for Warner's binary randomized response kernel
   `binaryRandomizedResponse ε`, the max-divergence contraction coefficient equals
   $1 - e^{-\varepsilon}$ exactly, every $\alpha$-contraction coefficient is strictly less than $1$,
   and explicit probability measures on $\mathrm{Bool}$ witness strict finite contraction at
   $\alpha = 2$, contrasted with the identity kernel attaining contraction coefficient $1$.

## Main declarations

- `InformationTheory.maxDiv_comp_le_of_isLocalDPKernel`,
  `InformationTheory.renyiContractionCoeff_top_le_of_isLocalDPKernel`,
  `InformationTheory.isLocalDPKernel_of_renyiContractionCoeff_top_le`,
  `InformationTheory.renyiContractionCoeff_top_le_iff_isLocalDPKernel`.
- `InformationTheory.hellingerIntegral_comp_le_rpow_of_isLocalDPKernel`,
  `InformationTheory.renyiDiv_comp_le_of_isLocalDPKernel`,
  `InformationTheory.renyiContractionCoeff_le_of_isLocalDPKernel`,
  `InformationTheory.renyiContractionCoeff_le_renyiContractionCoeff_top`.
- `InformationTheory.renyiContractionCoeff_top_binaryRandomizedResponse`,
  `InformationTheory.renyiContractionCoeff_binaryRandomizedResponse_lt_one`,
  `InformationTheory.exists_bool_binaryRandomizedResponse_renyiDiv_two_strict_contraction`,
  `InformationTheory.renyiContractionCoeff_id_bool`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

open PaperLib.InformationTheory

namespace InformationTheory

/-! ### Private scalar and measure-theoretic helpers -/

section PrivateHelpers

private lemma ofReal_exp_neg_mul_exp (ε : ℝ) :
    ENNReal.ofReal (Real.exp (-ε)) * ENNReal.ofReal (Real.exp ε) = 1 := by
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    ENNReal.ofReal_one]

private lemma ofReal_exp_mul_exp_neg (ε : ℝ) :
    ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (Real.exp (-ε)) = 1 := by
  rw [mul_comm, ofReal_exp_neg_mul_exp]

private lemma iInf_le_and_le_exp_mul_iInf
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ε : ℝ} {W : Kernel X Y} (hW : IsLocalDPKernel ε W) {C : Set Y} (hC : MeasurableSet C) :
    (∀ x : X, (⨅ x' : X, W x' C) ≤ W x C) ∧
      (∀ x : X, W x C ≤ ENNReal.ofReal (Real.exp ε) * (⨅ x' : X, W x' C)) := by
  have hW' := isLocalDPKernel_iff.mp hW
  refine ⟨fun x ↦ iInf_le _ x, fun x ↦ ?_⟩
  have hlow : ENNReal.ofReal (Real.exp (-ε)) * W x C ≤ ⨅ x' : X, W x' C :=
    le_iInf fun x' ↦ (mul_le_mul_of_nonneg_left (hW' x x' hC) zero_le).trans_eq <| by
      rw [← mul_assoc, ofReal_exp_neg_mul_exp, one_mul]
  calc
    W x C = ENNReal.ofReal (Real.exp ε) * (ENNReal.ofReal (Real.exp (-ε)) * W x C) := by
      rw [← mul_assoc, ofReal_exp_mul_exp_neg, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp ε) * (⨅ x' : X, W x' C) :=
      mul_le_mul_of_nonneg_left hlow zero_le

private lemma exp_exp_neg_mul_le {ε d : ℝ} (hε : 0 ≤ ε) :
    Real.exp (Real.exp (-ε) * d) ≤ Real.exp (-ε) * Real.exp d + (1 - Real.exp (-ε)) := by
  have hc1 : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  simpa [smul_eq_mul] using convexOn_exp.2 (mem_univ d) (mem_univ (0 : ℝ)) (Real.exp_nonneg _)
    (sub_nonneg.mpr hc1) (add_sub_cancel (Real.exp (-ε)) 1)

private lemma comp_le_exp_smul_comp
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ε : ℝ} {W : Kernel X Y} (hW : IsLocalDPKernel ε W)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    W ∘ₘ P ≤ ENNReal.ofReal (Real.exp ε) • (W ∘ₘ Q) := by
  have hW' := isLocalDPKernel_iff.mp hW
  refine Measure.le_iff.mpr fun C hC ↦ ?_
  simp only [_root_.smul_apply, smul_eq_mul]
  rw [Measure.bind_apply hC W.aemeasurable, Measure.bind_apply hC W.aemeasurable]
  have hpoint : ∀ x : X, W x C ≤ ENNReal.ofReal (Real.exp ε) * ∫⁻ x', W x' C ∂Q := fun x ↦ by
    rw [← lintegral_const_mul _ (W.measurable_coe hC)]
    calc
      W x C = ∫⁻ _ : X, W x C ∂Q := by simp
      _ ≤ ∫⁻ x', ENNReal.ofReal (Real.exp ε) * W x' C ∂Q := lintegral_mono fun x' ↦ hW' x x' hC
  exact (lintegral_mono hpoint).trans_eq (by simp)

private lemma exp_neg_mul_comp_le_apply
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ε : ℝ} {W : Kernel X Y} (hW : IsLocalDPKernel ε W)
    (Q : Measure X) [IsProbabilityMeasure Q] (x : X) {C : Set Y} (hC : MeasurableSet C) :
    ENNReal.ofReal (Real.exp (-ε)) * (W ∘ₘ Q) C ≤ W x C := by
  have hW' := isLocalDPKernel_iff.mp hW
  have h1 : (W ∘ₘ Q) C ≤ ENNReal.ofReal (Real.exp ε) * W x C := by
    rw [Measure.bind_apply hC W.aemeasurable]
    exact (lintegral_mono fun x' ↦ hW' x' x hC).trans_eq (by simp)
  calc
    ENNReal.ofReal (Real.exp (-ε)) * (W ∘ₘ Q) C ≤
        ENNReal.ofReal (Real.exp (-ε)) * (ENNReal.ofReal (Real.exp ε) * W x C) :=
      mul_le_mul_of_nonneg_left h1 zero_le
    _ = W x C := by rw [← mul_assoc, ofReal_exp_neg_mul_exp, one_mul]

private lemma comp_absolutelyContinuous_comp
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ε : ℝ} {W : Kernel X Y} (hW : IsLocalDPKernel ε W)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    W ∘ₘ P ≪ W ∘ₘ Q :=
  Measure.AbsolutelyContinuous.mk fun C _ hQ ↦ by
    have hle := comp_le_exp_smul_comp hW P Q C
    simpa [_root_.smul_apply, smul_eq_mul, hQ] using hle

private lemma comp_dirac
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (W : Kernel X Y) (x : X) :
    W ∘ₘ Measure.dirac x = W x := by
  ext C hC
  rw [Measure.bind_apply hC W.aemeasurable, lintegral_dirac' x (W.measurable_coe hC)]

private lemma comp_smul_dirac_add_smul_dirac
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (W : Kernel X Y) (a b : ℝ≥0∞) (x x' : X) :
    W ∘ₘ (a • Measure.dirac x + b • Measure.dirac x') = a • W x + b • W x' := by
  ext B hB
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [Measure.bind_apply hB W.aemeasurable, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' x (W.measurable_coe hB), lintegral_dirac' x' (W.measurable_coe hB)]
  simp only [smul_eq_mul]

/-- Scalar master inequality driving Rényi contraction for $\alpha \in (1, \infty)$:
for $E > 1$, $\alpha > 1$, $H \ge 1$, and $X, t, Z \ge 0$ with $t, Z \le E - 1$ and
$Z^\alpha \le X^{\alpha - 1} t H$, we have
$(1 + Z)^\alpha (1 + X)^{1 - \alpha} \le H^{1 - E^{-1}} (1 + t)$. -/
private lemma scalar_rpow_contraction_master
    {E α H X t Z : ℝ} (hE : 1 < E) (hα : 1 < α) (hH : 1 ≤ H)
    (hX0 : 0 ≤ X) (ht0 : 0 ≤ t) (hZ0 : 0 ≤ Z) (hZE : Z ≤ E - 1)
    (hHol : Z ^ α ≤ X ^ (α - 1) * (t * H)) :
    (1 + Z) ^ α * (1 + X) ^ (1 - α) ≤ H ^ (1 - E⁻¹) * (1 + t) := by
  have hE0 : 0 < E := by linarith
  have hE1 : 0 < E - 1 := by linarith
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hH0 : 0 < H := by linarith
  have h1X : 0 < 1 + X := by linarith
  have h1Z : 0 < 1 + Z := by linarith
  have hinvE0 : 0 ≤ E⁻¹ := inv_nonneg.mpr hE0.le
  have h1subE0 : 0 ≤ 1 - E⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hE.le)
  have hsumE : E⁻¹ + (1 - E⁻¹) = 1 := by ring
  by_cases hcase : t * H ≤ E - 1
  · have hstep1 : (1 + Z) ^ α * (1 + X) ^ (1 - α) ≤ 1 + t * H := by
      rcases eq_or_lt_of_le hX0 with rfl | hXpos
      · have hZpow0 : Z ^ α ≤ 0 := by simpa [Real.zero_rpow hα1.ne'] using hHol
        have hZ0' : Z = 0 := by_contra fun hne ↦ by
          linarith [Real.rpow_pos_of_pos (lt_of_le_of_ne hZ0 (Ne.symm hne)) α]
        subst hZ0'; simpa using mul_nonneg ht0 hH0.le
      · have hab : (1 + X)⁻¹ + X / (1 + X) = 1 := by field_simp [h1X.ne']
        have hconv := (convexOn_rpow hα.le).2 (mem_Ici.mpr zero_le_one)
          (mem_Ici.mpr (div_nonneg hZ0 hXpos.le)) (inv_nonneg.mpr h1X.le)
          (div_nonneg hX0 h1X.le) hab
        simp only [smul_eq_mul, mul_one, Real.one_rpow] at hconv
        have harg : (1 + X)⁻¹ + X / (1 + X) * (Z / X) = (1 + Z) / (1 + X) := by
          field_simp [h1X.ne', hXpos.ne']
        rw [harg, Real.div_rpow h1Z.le h1X.le, Real.div_rpow hZ0 hXpos.le] at hconv
        have hXpow : X ^ α = X * X ^ (α - 1) := by
          rw [← Real.rpow_one_add' hXpos.le (by linarith)]; congr 1; ring
        have hXα1pos : 0 < X ^ (α - 1) := Real.rpow_pos_of_pos hXpos _
        have hterm : X / (1 + X) * (Z ^ α / X ^ α) ≤ (t * H) / (1 + X) := by
          rw [show X / (1 + X) * (Z ^ α / X ^ α) = Z ^ α / X ^ (α - 1) / (1 + X) by
            rw [hXpow]; field_simp [h1X.ne', hXpos.ne', hXα1pos.ne']]
          exact div_le_div_of_nonneg_right
            ((div_le_iff₀ hXα1pos).mpr (by simpa [mul_comm] using hHol)) h1X.le
        have hcomb : (1 + Z) ^ α / (1 + X) ^ α ≤ (1 + t * H) / (1 + X) :=
          hconv.trans ((add_le_add_right hterm _).trans_eq (by field_simp [h1X.ne']))
        have hmul := mul_le_mul_of_nonneg_right
          ((div_le_iff₀ (Real.rpow_pos_of_pos h1X α)).mp hcomb)
          (Real.rpow_pos_of_pos h1X (1 - α)).le
        have h1Xpow : (1 + X) ^ α * (1 + X) ^ (1 - α) = 1 + X := by
          rw [← Real.rpow_add h1X, add_sub_cancel, Real.rpow_one]
        exact hmul.trans_eq (by rw [mul_assoc, h1Xpow]; field_simp [h1X.ne'])
    have hstep2 : 1 + t * H ≤ H ^ (1 - E⁻¹) * (1 + t) := by
      have hdiv : (1 + t * H) * (E⁻¹ * H + (1 - E⁻¹)) ≤ H * (1 + t) := by
        have h1 : E * ((1 + t * H) * (E⁻¹ * H + (1 - E⁻¹))) = (1 + t * H) * (H + E - 1) := by
          field_simp [hE0.ne']; ring
        nlinarith
      have hamgm : H ^ E⁻¹ ≤ E⁻¹ * H + (1 - E⁻¹) := by
        simpa [Real.one_rpow] using
          Real.geom_mean_le_arith_mean2_weighted hinvE0 h1subE0 hH0.le zero_le_one hsumE
      have hHsplit : H = H ^ E⁻¹ * H ^ (1 - E⁻¹) := by
        rw [← Real.rpow_add hH0, hsumE, Real.rpow_one]
      refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hH0 E⁻¹)
      calc
        H ^ E⁻¹ * (1 + t * H) = (1 + t * H) * H ^ E⁻¹ := mul_comm _ _
        _ ≤ H * (1 + t) := (mul_le_mul_of_nonneg_left hamgm (by nlinarith)).trans hdiv
        _ = H ^ E⁻¹ * (H ^ (1 - E⁻¹) * (1 + t)) := by
          conv_lhs => rw [hHsplit]
          ring
    exact hstep1.trans hstep2
  · push Not at hcase
    set Y : ℝ := t * H
    have hYpos : 0 < Y := hE1.trans hcase
    have htpos : 0 < t := by nlinarith
    set Xstar : ℝ := (E - 1) ^ (α / (α - 1)) * Y ^ (-(1 / (α - 1)))
    have hXstar_pos : 0 < Xstar :=
      mul_pos (Real.rpow_pos_of_pos hE1 _) (Real.rpow_pos_of_pos hYpos _)
    have h1Xstar_pos : 0 < 1 + Xstar := by linarith
    have hstep1 : (1 + Z) ^ α * (1 + X) ^ (1 - α) ≤ E ^ α * (1 + Xstar) ^ (1 - α) := by
      by_cases hXge : Xstar ≤ X
      · exact mul_le_mul (Real.rpow_le_rpow h1Z.le (by linarith) hα0.le)
          (Real.rpow_le_rpow_of_nonpos h1Xstar_pos (by linarith) (by linarith))
          (Real.rpow_pos_of_pos h1X _).le (Real.rpow_pos_of_pos hE0 _).le
      · push Not at hXge
        set s : ℝ := X / Xstar
        have hs0 : 0 ≤ s := div_nonneg hX0 hXstar_pos.le
        have hs1 : s ≤ 1 := (div_le_one hXstar_pos).mpr hXge.le
        have hXstar_pow : Xstar ^ (α - 1) * Y = (E - 1) ^ α := by
          rw [Real.mul_rpow (Real.rpow_pos_of_pos hE1 _).le (Real.rpow_pos_of_pos hYpos _).le,
            ← Real.rpow_mul hE1.le, ← Real.rpow_mul hYpos.le,
            div_mul_cancel₀ α hα1.ne',
            show -(1 / (α - 1)) * (α - 1) = -1 by field_simp [hα1.ne'],
            Real.rpow_neg_one, mul_assoc, inv_mul_cancel₀ hYpos.ne', mul_one]
        have hZle : Z ≤ s ^ (1 - α⁻¹) * (E - 1) := by
          have hZpow : Z ^ α ≤ (s ^ (1 - α⁻¹) * (E - 1)) ^ α := by
            rw [Real.mul_rpow (Real.rpow_nonneg hs0 _) hE1.le, ← Real.rpow_mul hs0,
              show (1 - α⁻¹) * α = α - 1 by field_simp [hα0.ne'], ← hXstar_pow, ← mul_assoc,
              ← Real.mul_rpow hs0 hXstar_pos.le, div_mul_cancel₀ X hXstar_pos.ne']
            exact hHol
          have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hZ0 α) hZpow (inv_nonneg.mpr hα0.le)
          rwa [← Real.rpow_mul hZ0, ← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hs0 _) hE1.le),
            mul_inv_cancel₀ hα0.ne', Real.rpow_one, Real.rpow_one] at h1
        have hXstar_lt : Xstar < E - 1 := by
          have hYpow := Real.rpow_lt_rpow_of_neg hE1 hcase (neg_lt_zero.mpr (one_div_pos.mpr hα1))
          refine (mul_lt_mul_of_pos_left hYpow (Real.rpow_pos_of_pos hE1 _)).trans_eq ?_
          rw [← Real.rpow_add hE1,
            show α / (α - 1) + -(1 / (α - 1)) = 1 by field_simp [hα1.ne']; ring, Real.rpow_one]
        have havg : E⁻¹ * 1 + (1 - E⁻¹) * s ≤ (1 + X) / (1 + Xstar) := by
          have hXeq : X = s * Xstar := (div_mul_cancel₀ X hXstar_pos.ne').symm
          have hcoeff : E⁻¹ ≤ (1 + Xstar)⁻¹ := (inv_le_inv₀ hE0 h1Xstar_pos).mpr (by linarith)
          rw [hXeq, show (1 + s * Xstar) / (1 + Xstar) =
              (1 + Xstar)⁻¹ * 1 + (1 - (1 + Xstar)⁻¹) * s by field_simp [h1Xstar_pos.ne']; ring]
          nlinarith
        have h1αinv0 : 0 ≤ 1 - α⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hα]
        have h1αinv1 : 1 - α⁻¹ ≤ 1 := by linarith [inv_pos.mpr hα0]
        have hconc := (concaveOn_rpow h1αinv0 h1αinv1).2 (mem_Ici.mpr zero_le_one)
          (mem_Ici.mpr hs0) hinvE0 h1subE0 hsumE
        simp only [smul_eq_mul, Real.one_rpow] at hconc
        have hratio : (1 + Z) / E ≤ ((1 + X) / (1 + Xstar)) ^ (1 - α⁻¹) := by
          have h1 : (1 + Z) / E ≤ E⁻¹ * 1 + (1 - E⁻¹) * s ^ (1 - α⁻¹) := by
            rw [show E⁻¹ * 1 + (1 - E⁻¹) * s ^ (1 - α⁻¹) =
                (1 + s ^ (1 - α⁻¹) * (E - 1)) / E by field_simp [hE0.ne']]
            exact div_le_div_of_nonneg_right (by linarith) hE0.le
          exact h1.trans (hconc.trans (Real.rpow_le_rpow (by nlinarith) havg h1αinv0))
        have hpow := Real.rpow_le_rpow (div_nonneg h1Z.le hE0.le) hratio hα0.le
        rw [Real.div_rpow h1Z.le hE0.le, ← Real.rpow_mul (div_nonneg h1X.le h1Xstar_pos.le),
          show (1 - α⁻¹) * α = α - 1 by field_simp [hα0.ne'],
          Real.div_rpow h1X.le h1Xstar_pos.le] at hpow
        have h1Xα1 : 0 < (1 + X) ^ (α - 1) := Real.rpow_pos_of_pos h1X _
        have h1Xsα1 : 0 < (1 + Xstar) ^ (α - 1) := Real.rpow_pos_of_pos h1Xstar_pos _
        rw [show (1 - α : ℝ) = -(α - 1) by ring, Real.rpow_neg h1X.le,
          Real.rpow_neg h1Xstar_pos.le, ← div_eq_mul_inv, ← div_eq_mul_inv,
          div_le_div_iff₀ h1Xα1 h1Xsα1]
        linarith [(div_le_div_iff₀ (Real.rpow_pos_of_pos hE0 _) h1Xsα1).mp hpow]
    have hstep2 : E ^ α * (1 + Xstar) ^ (1 - α) ≤ H ^ (1 - E⁻¹) * (1 + t) := by
      set u : ℝ := (E - 1) / Y
      have hu_pos : 0 < u := div_pos hE1 hYpos
      have hXstar_u : Xstar = (E - 1) * u ^ (1 / (α - 1)) := by
        simp only [Xstar, u]
        rw [Real.div_rpow hE1.le hYpos.le, Real.rpow_neg hYpos.le,
          show (E - 1) * ((E - 1) ^ (1 / (α - 1)) / Y ^ (1 / (α - 1))) =
            ((E - 1) * (E - 1) ^ (1 / (α - 1))) * (Y ^ (1 / (α - 1)))⁻¹ by ring,
          ← Real.rpow_one_add' hE1.le (by positivity)]
        congr 2; field_simp [hα1.ne']; ring
      have havg_u : u ^ ((1 - E⁻¹) / (α - 1)) ≤ (1 + Xstar) / E := by
        rw [show (1 + Xstar) / E = E⁻¹ * 1 + (1 - E⁻¹) * u ^ (1 / (α - 1)) by
          rw [hXstar_u]; field_simp [hE0.ne']]
        simpa [Real.one_rpow, ← Real.rpow_mul hu_pos.le, inv_mul_eq_div] using
          Real.geom_mean_le_arith_mean2_weighted hinvE0 h1subE0 zero_le_one
            (Real.rpow_pos_of_pos hu_pos (1 / (α - 1))).le hsumE
      have hpow_u : ((1 + Xstar) / E) ^ (1 - α) ≤ u ^ (-(1 - E⁻¹)) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hu_pos _) havg_u
          (show 1 - α ≤ 0 by linarith)
        rwa [← Real.rpow_mul hu_pos.le,
          show (1 - E⁻¹) / (α - 1) * (1 - α) = -(1 - E⁻¹) by field_simp [hα1.ne']; ring] at h1
      have hErewrite : E ^ α * (1 + Xstar) ^ (1 - α) = E * ((1 + Xstar) / E) ^ (1 - α) := by
        rw [Real.div_rpow h1Xstar_pos.le hE0.le,
          show E ^ α = E * (E ^ (1 - α))⁻¹ by
            rw [← Real.rpow_neg hE0.le, ← Real.rpow_one_add' hE0.le (by linarith)]
            congr 1; ring]
        field_simp [(Real.rpow_pos_of_pos hE0 (1 - α)).ne']
      have hu_inv : u ^ (-(1 - E⁻¹)) = (t / (E - 1)) ^ (1 - E⁻¹) * H ^ (1 - E⁻¹) := by
        rw [Real.rpow_neg hu_pos.le, ← Real.inv_rpow hu_pos.le,
          show u⁻¹ = (t / (E - 1)) * H by
            simp only [u, Y]; field_simp [hE1.ne', htpos.ne', hH0.ne'],
          Real.mul_rpow (div_nonneg htpos.le hE1.le) hH0.le]
      have hamgm2 : (t / (E - 1)) ^ (1 - E⁻¹) ≤ (1 + t) / E := by
        rw [show (1 + t) / E = E⁻¹ * 1 + (1 - E⁻¹) * (t / (E - 1)) by
          field_simp [hE0.ne', hE1.ne']]
        simpa [Real.one_rpow] using Real.geom_mean_le_arith_mean2_weighted hinvE0 h1subE0
          zero_le_one (div_nonneg htpos.le hE1.le) hsumE
      calc
        E ^ α * (1 + Xstar) ^ (1 - α) = E * ((1 + Xstar) / E) ^ (1 - α) := hErewrite
        _ ≤ E * u ^ (-(1 - E⁻¹)) := mul_le_mul_of_nonneg_left hpow_u hE0.le
        _ = E * ((t / (E - 1)) ^ (1 - E⁻¹) * H ^ (1 - E⁻¹)) := by rw [hu_inv]
        _ ≤ E * (((1 + t) / E) * H ^ (1 - E⁻¹)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hamgm2 (Real.rpow_pos_of_pos hH0 _).le) hE0.le
        _ = H ^ (1 - E⁻¹) * (1 + t) := by field_simp [hE0.ne']
    exact hstep1.trans hstep2

/-- Doeblin minorization residual Markov kernel: when $\varepsilon > 0$ and $W$ is
$\varepsilon$-locally private, subtracting $e^{-\varepsilon} (W \circ_{\mathrm{m}} Q)$ from each
fiber $W(x)$ and normalizing by $1 - e^{-\varepsilon}$ defines a Markov kernel $\widetilde{W}$. -/
private noncomputable def residualKernel
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ε : ℝ} {W : Kernel X Y} [IsMarkovKernel W] (hW : IsLocalDPKernel ε W)
    (Q : Measure X) [IsProbabilityMeasure Q] : Kernel X Y where
  toFun x :=
    Measure.ofMeasurable
      (fun C _ ↦ ENNReal.ofReal (1 - Real.exp (-ε))⁻¹ *
        (W x C - ENNReal.ofReal (Real.exp (-ε)) * (W ∘ₘ Q) C))
      (by simp)
      (by
        intro f hf hdisj
        have hsum :
            (∑' n, (W x (f n) - ENNReal.ofReal (Real.exp (-ε)) * (W ∘ₘ Q) (f n))) +
              ENNReal.ofReal (Real.exp (-ε)) * (W ∘ₘ Q) (⋃ n, f n) = W x (⋃ n, f n) := by
          rw [measure_iUnion hdisj hf, measure_iUnion hdisj hf, ← ENNReal.tsum_mul_left,
            ← tsum_add]
          exact tsum_congr fun n ↦
            tsub_add_cancel_of_le (exp_neg_mul_comp_le_apply hW Q x (hf n))
        have hfin : ENNReal.ofReal (Real.exp (-ε)) * (W ∘ₘ Q) (⋃ n, f n) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
        rw [ENNReal.tsum_mul_left, ← hsum, ENNReal.add_sub_cancel_right hfin])
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun C hC ↦ ?_
    simp_rw [Measure.ofMeasurable_apply C hC]
    exact ((W.measurable_coe hC).sub measurable_const).const_mul _

private lemma residualKernel_apply
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ε : ℝ} {W : Kernel X Y} [IsMarkovKernel W] (hW : IsLocalDPKernel ε W)
    (Q : Measure X) [IsProbabilityMeasure Q] (x : X) {C : Set Y} (hC : MeasurableSet C) :
    residualKernel hW Q x C =
      ENNReal.ofReal (1 - Real.exp (-ε))⁻¹ *
        (W x C - ENNReal.ofReal (Real.exp (-ε)) * (W ∘ₘ Q) C) := by
  simp only [residualKernel, Kernel.coe_mk, Measure.ofMeasurable_apply C hC]

private lemma residualKernel_isMarkovKernel
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ε : ℝ} (hε : 0 < ε) {W : Kernel X Y} [IsMarkovKernel W] (hW : IsLocalDPKernel ε W)
    (Q : Measure X) [IsProbabilityMeasure Q] :
    IsMarkovKernel (residualKernel hW Q) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [residualKernel_apply hW Q x MeasurableSet.univ, measure_univ, measure_univ, mul_one]
  have h1c : 0 < 1 - Real.exp (-ε) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr h1c.le), inv_mul_cancel₀ h1c.ne', ENNReal.ofReal_one]

private lemma comp_eq_smul_add_residualKernel
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ε : ℝ} (hε : 0 < ε) {W : Kernel X Y} [IsMarkovKernel W] (hW : IsLocalDPKernel ε W)
    (Q μ : Measure X) [IsProbabilityMeasure Q] [IsProbabilityMeasure μ] :
    W ∘ₘ μ =
      ENNReal.ofReal (Real.exp (-ε)) • (W ∘ₘ Q) +
        ENNReal.ofReal (1 - Real.exp (-ε)) • (residualKernel hW Q ∘ₘ μ) := by
  have h1c : 0 < 1 - Real.exp (-ε) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  ext C hC
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [Measure.bind_apply hC W.aemeasurable,
    Measure.bind_apply hC (residualKernel hW Q).aemeasurable,
    ← lintegral_const_mul _ ((residualKernel hW Q).measurable_coe hC)]
  have hpt : ∀ x : X,
      ENNReal.ofReal (Real.exp (-ε)) * (W ∘ₘ Q) C +
        ENNReal.ofReal (1 - Real.exp (-ε)) * residualKernel hW Q x C = W x C := fun x ↦ by
    rw [residualKernel_apply hW Q x hC, ← mul_assoc, ← ENNReal.ofReal_mul h1c.le,
      mul_inv_cancel₀ h1c.ne', ENNReal.ofReal_one, one_mul]
    exact add_tsub_cancel_of_le (exp_neg_mul_comp_le_apply hW Q x hC)
  calc
    ∫⁻ x, W x C ∂μ =
        ∫⁻ x, (ENNReal.ofReal (Real.exp (-ε)) * (W ∘ₘ Q) C +
          ENNReal.ofReal (1 - Real.exp (-ε)) * residualKernel hW Q x C) ∂μ :=
      lintegral_congr fun x ↦ (hpt x).symm
    _ = ENNReal.ofReal (Real.exp (-ε)) * (W ∘ₘ Q) C +
          ∫⁻ x, ENNReal.ofReal (1 - Real.exp (-ε)) * residualKernel hW Q x C ∂μ := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

private lemma renyiContractionCoeff_le_of_forall_renyiDiv_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (α : ℝ≥0∞) (W : Kernel X Y) {c : ℝ≥0∞}
    (h : ∀ (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
      renyiDiv α (W ∘ₘ P) (W ∘ₘ Q) ≤ c * renyiDiv α P Q) :
    renyiContractionCoeff α W {P : Measure X | IsProbabilityMeasure P} ≤ c := by
  rw [renyiContractionCoeff_def]
  refine iSup_le fun P ↦ ?_
  rw [renyiContractionCoeffAt_def]
  refine iSup_le fun Q ↦ ?_
  have : IsProbabilityMeasure P.val := P.property
  have : IsProbabilityMeasure Q.val := Q.property.left
  rcases eq_or_ne (renyiDiv α P.val Q.val) ∞ with htop | hfin
  · rw [htop, ENNReal.div_top]; exact zero_le
  · exact (ENNReal.div_le_iff_le_mul (Or.inl Q.property.right) (Or.inl hfin)).mpr (h P.val Q.val)

end PrivateHelpers

/-! ### Max-divergence contraction and exact equivalence with local differential privacy -/

section MaxDivContraction

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Max-divergence contraction for locally differentially private Markov kernels**:
on arbitrary measurable spaces $X, Y$, if $W : \mathrm{Kernel}\, X\, Y$ is an $\varepsilon$-locally
differentially private Markov kernel ($\varepsilon \ge 0$) and $P, Q$ are probability measures on
$X$, then
$D_\infty(W \circ_{\mathrm{m}} P \Vert W \circ_{\mathrm{m}} Q) \le
\mathrm{ofReal}(1 - e^{-\varepsilon}) \cdot D_\infty(P \Vert Q)$. -/
theorem maxDiv_comp_le_of_isLocalDPKernel
    {ε : ℝ} (hε : 0 ≤ ε) {W : Kernel X Y} [IsMarkovKernel W] (hW : IsLocalDPKernel ε W)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    maxDiv (W ∘ₘ P) (W ∘ₘ Q) ≤ ENNReal.ofReal (1 - Real.exp (-ε)) * maxDiv P Q := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · rw [hW.comp_eq_of_zero P Q, maxDiv_self]; exact zero_le
  rcases eq_or_ne (maxDiv P Q) ∞ with htop | hfin
  · have hpos : 0 < ENNReal.ofReal (1 - Real.exp (-ε)) :=
      ENNReal.ofReal_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    rw [htop, ENNReal.mul_top hpos.ne']; exact le_top
  set d : ℝ := (maxDiv P Q).toReal
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have h1c0 : 0 ≤ 1 - Real.exp (-ε) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hdom : P ≤ ENNReal.ofReal (Real.exp d) • Q :=
    (maxDiv_le_ofReal_iff hd0).mp (by rw [ENNReal.ofReal_toReal hfin])
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul h1c0,
    maxDiv_le_ofReal_iff (mul_nonneg h1c0 hd0), Measure.le_iff]
  intro C hC
  simp only [_root_.smul_apply, smul_eq_mul]
  obtain ⟨hm_le, hle_exp_m⟩ := iInf_le_and_le_exp_mul_iInf hW hC
  set m : ℝ≥0∞ := ⨅ x : X, W x C
  have hm_lt_top : m < ⊤ := by
    obtain ⟨x₀⟩ := Measure.nonempty_of_neZero P
    exact (hm_le x₀).trans_lt (measure_lt_top (W x₀) C)
  have hP_le_exp_m : (W ∘ₘ P).real C ≤ Real.exp ε * m.toReal := by
    have h1 : (W ∘ₘ P) C ≤ ENNReal.ofReal (Real.exp ε) * m := by
      rw [Measure.bind_apply hC W.aemeasurable]
      exact (lintegral_mono hle_exp_m).trans_eq (by simp)
    ennreal_to_real using h1
  have hP_le_m_add :
      (W ∘ₘ P).real C ≤ m.toReal + Real.exp d * ((W ∘ₘ Q).real C - m.toReal) := by
    have hexcess : ∫⁻ x, (W x C - m) ∂P ≤ ENNReal.ofReal (Real.exp d) * ∫⁻ x, (W x C - m) ∂Q :=
      (lintegral_mono' hdom le_rfl).trans_eq (lintegral_smul_measure _ _)
    have hsplit : ∀ (μ : Measure X) [IsProbabilityMeasure μ],
        m + ∫⁻ x, (W x C - m) ∂μ = (W ∘ₘ μ) C := fun μ _ ↦ by
      rw [Measure.bind_apply hC W.aemeasurable]
      calc
        m + ∫⁻ x, (W x C - m) ∂μ = ∫⁻ x, (m + (W x C - m)) ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        _ = ∫⁻ x, W x C ∂μ := lintegral_congr fun x ↦ add_tsub_cancel_of_le (hm_le x)
    have hfin : ∀ (μ : Measure X) [IsProbabilityMeasure μ], ∫⁻ x, (W x C - m) ∂μ ≠ ⊤ :=
      fun μ _ ↦ ne_top_of_le_ne_top (measure_ne_top (W ∘ₘ μ) C) (hsplit μ ▸ le_add_self)
    have hP := hsplit P; have hQ := hsplit Q; have hfinP := hfin P; have hfinQ := hfin Q
    ennreal_to_real at hP hQ hexcess
    simp only [measureReal_def]
    rw [← hQ, add_sub_cancel_left]
    linarith
  have hm_le_Q : m.toReal ≤ (W ∘ₘ Q).real C := by
    have h : m ≤ (W ∘ₘ Q) C := by
      rw [Measure.bind_apply hC W.aemeasurable]; simpa using lintegral_mono (μ := Q) hm_le
    ennreal_to_real using h
  set E : ℝ := Real.exp ε
  set M : ℝ := Real.exp d
  set b : ℝ := (W ∘ₘ Q).real C - m.toReal
  have hE1 : 1 ≤ E := Real.one_le_exp hε
  have hE0 : 0 < E := Real.exp_pos ε
  have hM1 : 1 ≤ M := Real.one_le_exp hd0
  have hb0 : 0 ≤ b := sub_nonneg.mpr hm_le_Q
  have hQeq : (W ∘ₘ Q).real C = m.toReal + b := by ring
  have hcore : (W ∘ₘ P).real C * (M + E - 1) ≤ E * M * (W ∘ₘ Q).real C := by
    rw [hQeq]
    by_cases hcmp : M * b ≤ (E - 1) * m.toReal
    · have h1 : (m.toReal + M * b) * (M + E - 1) ≤ E * M * (m.toReal + b) := by nlinarith
      nlinarith
    · have h1 : E * m.toReal * (M + E - 1) ≤ E * M * (m.toReal + b) := by nlinarith
      nlinarith
  have hdiv : (W ∘ₘ P).real C * (Real.exp (-ε) * M + (1 - Real.exp (-ε))) ≤
      M * (W ∘ₘ Q).real C := by
    have hEE : E * Real.exp (-ε) = 1 := by
      simp only [E]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hEq : E * ((W ∘ₘ P).real C * (Real.exp (-ε) * M + (1 - Real.exp (-ε)))) =
        (W ∘ₘ P).real C * (M + E - 1) := by
      linear_combination (W ∘ₘ P).real C * (M - 1) * hEE
    nlinarith
  have hMsplit : M = Real.exp (Real.exp (-ε) * d) * Real.exp ((1 - Real.exp (-ε)) * d) := by
    simp only [M]; rw [← Real.exp_add]; congr 1; ring
  have hstep : Real.exp (Real.exp (-ε) * d) * (W ∘ₘ P).real C ≤
      Real.exp (Real.exp (-ε) * d) * (Real.exp ((1 - Real.exp (-ε)) * d) * (W ∘ₘ Q).real C) := by
    calc
      Real.exp (Real.exp (-ε) * d) * (W ∘ₘ P).real C =
          (W ∘ₘ P).real C * Real.exp (Real.exp (-ε) * d) := mul_comm _ _
      _ ≤ (W ∘ₘ P).real C * (Real.exp (-ε) * M + (1 - Real.exp (-ε))) :=
        mul_le_mul_of_nonneg_left (exp_exp_neg_mul_le (d := d) hε) measureReal_nonneg
      _ ≤ M * (W ∘ₘ Q).real C := hdiv
      _ = Real.exp (Real.exp (-ε) * d) *
            (Real.exp ((1 - Real.exp (-ε)) * d) * (W ∘ₘ Q).real C) := by rw [hMsplit]; ring
  ennreal_to_real
  exact le_of_mul_le_mul_left hstep (Real.exp_pos (Real.exp (-ε) * d))

/-- Max-divergence contraction coefficient upper bound for an $\varepsilon$-locally differentially
private Markov kernel ($\varepsilon \ge 0$). -/
theorem renyiContractionCoeff_top_le_of_isLocalDPKernel
    {ε : ℝ} (hε : 0 ≤ ε) {W : Kernel X Y} [IsMarkovKernel W] (hW : IsLocalDPKernel ε W) :
    renyiContractionCoeff ∞ W {P : Measure X | IsProbabilityMeasure P} ≤
      ENNReal.ofReal (1 - Real.exp (-ε)) :=
  renyiContractionCoeff_le_of_forall_renyiDiv_le ∞ W fun P Q _ _ ↦ by
    simpa [renyiDiv_top] using maxDiv_comp_le_of_isLocalDPKernel hε hW P Q

/-- **Converse characterization of local differential privacy via max-divergence contraction**:
if a Markov kernel $W : \mathrm{Kernel}\, X\, Y$ satisfies
$\eta_\infty(W) \le \mathrm{ofReal}(1 - e^{-\varepsilon})$ with $\varepsilon \ge 0$, then $W$ is
$\varepsilon$-locally differentially private. -/
theorem isLocalDPKernel_of_renyiContractionCoeff_top_le
    {ε : ℝ} (hε : 0 ≤ ε) {W : Kernel X Y} [IsMarkovKernel W]
    (hη : renyiContractionCoeff ∞ W {P : Measure X | IsProbabilityMeasure P} ≤
      ENNReal.ofReal (1 - Real.exp (-ε))) :
    IsLocalDPKernel ε W := by
  rw [isLocalDPKernel_iff_measureReal]
  intro x x' C hC
  by_cases hdirac : (Measure.dirac x : Measure X) = Measure.dirac x'
  · have hW_eq : W x C = W x' C := by
      simpa [comp_dirac] using congrArg (fun μ : Measure X ↦ (W ∘ₘ μ) C) hdirac
    rw [measureReal_def, measureReal_def, hW_eq]
    exact le_mul_of_one_le_left ENNReal.toReal_nonneg (Real.one_le_exp hε)
  · set p : ℝ := 1 - Real.exp (-ε)
    have hp0 : 0 ≤ p := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hineq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (((1 - t) ^ p - (1 - t)) / t) * (W x).real C ≤ (W x').real C := by
      intro t ⟨ht0, ht1⟩
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      let P : Measure X := Measure.dirac x
      let Qt : Measure X :=
        ENNReal.ofReal (1 - t) • Measure.dirac x + ENNReal.ofReal t • Measure.dirac x'
      have hQt_prob : IsProbabilityMeasure Qt := ⟨by
        simp only [Qt, _root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
        ennreal_to_real; linarith⟩
      have hPneQt : P ≠ Qt := fun heq ↦ hdirac <| by
        ext A _
        have hAeq := congrArg (fun μ : Measure X ↦ μ A) heq
        simp only [P, Qt, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at hAeq
        ennreal_to_real at hAeq ⊢
        nlinarith
      have hDne0 : maxDiv P Qt ≠ 0 := fun h0 ↦ hPneQt (maxDiv_eq_zero_iff.mp h0)
      have hlog_nonneg : 0 ≤ -Real.log (1 - t) :=
        neg_nonneg.mpr (Real.log_nonpos h1t.le (by linarith))
      have hD_le : maxDiv P Qt ≤ ENNReal.ofReal (-Real.log (1 - t)) := by
        rw [maxDiv_le_ofReal_iff hlog_nonneg, Real.exp_neg, Real.exp_log h1t]
        refine Measure.le_iff.mpr fun A _ ↦ ?_
        simp only [P, Qt, _root_.smul_apply, _root_.add_apply, smul_eq_mul, mul_add]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1t.le),
          inv_mul_cancel₀ h1t.ne', ENNReal.ofReal_one, one_mul]
        exact le_self_add
      have hD_ne_top : maxDiv P Qt ≠ ∞ := ne_of_lt (hD_le.trans_lt ENNReal.ofReal_lt_top)
      have hdiv_le : maxDiv (W ∘ₘ P) (W ∘ₘ Qt) / maxDiv P Qt ≤ ENNReal.ofReal p := by
        have h1 := div_le_renyiContractionCoeff ∞ W
          (Pset := {μ : Measure X | IsProbabilityMeasure μ})
          (P := P) (Q := Qt) (inferInstance : IsProbabilityMeasure P) hQt_prob
          (by simpa [renyiDiv_top] using hDne0)
        simpa [renyiDiv_top] using h1.trans hη
      have hW_le : maxDiv (W ∘ₘ P) (W ∘ₘ Qt) ≤ ENNReal.ofReal (p * (-Real.log (1 - t))) := by
        have h1 := (ENNReal.div_le_iff_le_mul (Or.inl hDne0) (Or.inl hD_ne_top)).mp hdiv_le
        exact h1.trans ((mul_le_mul_of_nonneg_left hD_le zero_le).trans_eq
          (ENNReal.ofReal_mul hp0).symm)
      have hC_real := (maxDiv_le_ofReal_iff (mul_nonneg hp0 hlog_nonneg)).mp hW_le C
      rw [comp_dirac W x, comp_smul_dirac_add_smul_dirac] at hC_real
      simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul] at hC_real
      ennreal_to_real at hC_real
      simp only [← measureReal_def] at hC_real
      have hexp_rpow : Real.exp (p * (-Real.log (1 - t))) = ((1 - t) ^ p)⁻¹ := by
        rw [Real.rpow_def_of_pos h1t, ← Real.exp_neg]; congr 1; ring
      rw [hexp_rpow] at hC_real
      have hpow_pos : 0 < (1 - t) ^ p := Real.rpow_pos_of_pos h1t p
      have hmul := mul_le_mul_of_nonneg_left hC_real hpow_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul] at hmul
      rw [div_mul_eq_mul_div, div_le_iff₀ ht0]
      linarith
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
    have hderiv2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ p - (1 - t)) (Real.exp (-ε)) 0 := by
      have hr : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ p) (-p) 0 := by
        simpa using hsub.rpow_const (p := p) (Or.inl (by norm_num : (1 : ℝ) - 0 ≠ 0))
      have h := hr.sub hsub
      rwa [show -p - -1 = Real.exp (-ε) by simp only [p]; ring] at h
    have htend :
        Tendsto (fun t : ℝ ↦ (((1 - t) ^ p - (1 - t)) / t) * (W x).real C)
          (𝓝[>] 0) (𝓝 (Real.exp (-ε) * (W x).real C)) :=
      (hderiv2.tendsto_slope_zero_right.congr fun t ↦ by
        simp [smul_eq_mul, div_eq_inv_mul]).mul_const _
    have hlim : Real.exp (-ε) * (W x).real C ≤ (W x').real C :=
      le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hineq)
    have hmul := mul_le_mul_of_nonneg_left hlim (Real.exp_nonneg ε)
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul

/-- **Exact equivalence between max-divergence contraction and local differential privacy**:
for any $\varepsilon \ge 0$ and any Markov kernel $W : \mathrm{Kernel}\, X\, Y$ on arbitrary
measurable spaces, $\eta_\infty(W) \le \mathrm{ofReal}(1 - e^{-\varepsilon})$ if and only if
$W$ is $\varepsilon$-locally differentially private. -/
theorem renyiContractionCoeff_top_le_iff_isLocalDPKernel
    {ε : ℝ} (hε : 0 ≤ ε) {W : Kernel X Y} [IsMarkovKernel W] :
    renyiContractionCoeff ∞ W {P : Measure X | IsProbabilityMeasure P} ≤
        ENNReal.ofReal (1 - Real.exp (-ε)) ↔
      IsLocalDPKernel ε W :=
  ⟨isLocalDPKernel_of_renyiContractionCoeff_top_le hε,
    renyiContractionCoeff_top_le_of_isLocalDPKernel hε⟩

end MaxDivContraction

/-! ### Hellinger and Rényi divergence contraction for all orders $\alpha \in [0, \infty]$ -/

section AllOrderContraction

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Eventwise power inequality for $\alpha \in (1, \infty)$: for an $\varepsilon$-locally private
Markov kernel $W$ ($\varepsilon > 0$) and probability measures $P \ll Q$ with finite Hellinger
integral $H = H_\alpha(P \Vert Q) < \infty$, the tilted probability measure
$P_\alpha = H^{-1} (dP/dQ)^\alpha \, dQ$ satisfies
$(W \circ_{\mathrm{m}} P).\mathrm{real}(C)^\alpha \cdot
(W \circ_{\mathrm{m}} Q).\mathrm{real}(C)^{1 - \alpha} \le
H^{1 - e^{-\varepsilon}} (W \circ_{\mathrm{m}} P_\alpha).\mathrm{real}(C)$
for every measurable event $C \subseteq Y$ with $(W \circ_{\mathrm{m}} Q)(C) > 0$. -/
private lemma eventwise_rpow_le_tilted
    {ε : ℝ} (hε : 0 < ε) {W : Kernel X Y} [IsMarkovKernel W] (hW : IsLocalDPKernel ε W)
    {α : ℝ} (hα : 1 < α)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hHfin : hellingerIntegral α P Q ≠ ∞)
    {C : Set Y} (hC : MeasurableSet C) (hQC : 0 < (W ∘ₘ Q) C) :
    let H : ℝ := (hellingerIntegral α P Q).toReal
    let μH : Measure X := Q.withDensity (fun x ↦ P.rnDeriv Q x ^ α)
    let Pα : Measure X := (ENNReal.ofReal H)⁻¹ • μH
    ((W ∘ₘ P).real C) ^ α * ((W ∘ₘ Q).real C) ^ (1 - α) ≤
      H ^ (1 - Real.exp (-ε)) * (W ∘ₘ Pα).real C := by
  intro H μH Pα
  have hH_ge_one : 1 ≤ H := by
    ennreal_to_real using one_le_hellingerIntegral (μ := P) (ν := Q) hα
  have hH_pos : 0 < H := by linarith
  have hμH_univ : μH univ = ENNReal.ofReal H := by
    simp only [μH, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [ENNReal.ofReal_toReal hHfin, hellingerIntegral_of_one_lt_of_ac hα hPQ]
  have hPα_prob : IsProbabilityMeasure Pα := ⟨by
    simp only [Pα, _root_.smul_apply, smul_eq_mul, hμH_univ]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hH_pos).ne' ENNReal.ofReal_ne_top⟩
  obtain ⟨hm_le, hle_exp_m⟩ := iInf_le_and_le_exp_mul_iInf hW hC
  set m : ℝ≥0∞ := ⨅ x : X, W x C
  have hm_lt_top : m < ⊤ := by
    obtain ⟨x₀⟩ := Measure.nonempty_of_neZero P
    exact (hm_le x₀).trans_lt (measure_lt_top (W x₀) C)
  have hm_pos : 0 < m := by
    by_contra hm0
    rw [not_lt, nonpos_iff_eq_zero] at hm0
    have hQ0 : (W ∘ₘ Q) C = 0 := by
      rw [Measure.bind_apply hC W.aemeasurable]
      have h0 : ∀ x, W x C = 0 := fun x ↦ by simpa [m, hm0] using hle_exp_m x
      simp [h0]
    exact hQC.ne' hQ0
  have hm_real_pos : 0 < m.toReal := ENNReal.toReal_pos hm_pos.ne' hm_lt_top.ne
  set E : ℝ := Real.exp ε
  have hE1 : 1 < E := Real.one_lt_exp_iff.mpr hε
  set u : X → ℝ≥0∞ := fun x ↦ (W x C - m) / m
  have hu_meas : Measurable u := ((W.measurable_coe hC).sub measurable_const).div_const m
  have hu_le : ∀ x : X, u x ≤ ENNReal.ofReal (E - 1) := fun x ↦ by
    have hm_ne0 := hm_pos.ne'; have hle := hm_le x; have hexp := hle_exp_m x
    have hE0 : 0 ≤ E := (by positivity); have hE1' : 0 ≤ E - 1 := by linarith
    dsimp only [u]; ennreal_to_real at hexp ⊢
    exact (div_le_iff₀ hm_real_pos).mpr (by linarith)
  have hW_decomp : ∀ x : X, W x C = m * (1 + u x) := fun x ↦ by
    rw [mul_add, mul_one, mul_comm m (u x), ENNReal.div_mul_cancel hm_pos.ne' hm_lt_top.ne,
      add_tsub_cancel_of_le (hm_le x)]
  have hcomp_real : ∀ (ν : Measure X) [IsProbabilityMeasure ν],
      (∫⁻ x, u x ∂ν) ≤ ENNReal.ofReal (E - 1) ∧
        (W ∘ₘ ν).real C = m.toReal * (1 + (∫⁻ x, u x ∂ν).toReal) := fun ν _ ↦ by
    have hint_le : ∫⁻ x, u x ∂ν ≤ ENNReal.ofReal (E - 1) :=
      (lintegral_mono hu_le).trans_eq (by simp)
    have hcomp_eq : (W ∘ₘ ν) C = m * (1 + ∫⁻ x, u x ∂ν) := by
      rw [Measure.bind_apply hC W.aemeasurable]
      calc
        ∫⁻ x, W x C ∂ν = ∫⁻ x, m * (1 + u x) ∂ν := lintegral_congr hW_decomp
        _ = m * ∫⁻ x, (1 + u x) ∂ν := lintegral_const_mul m (measurable_const.add hu_meas)
        _ = m * (1 + ∫⁻ x, u x ∂ν) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    have hfin_u : ∫⁻ x, u x ∂ν ≠ ∞ := ne_of_lt (hint_le.trans_lt ENNReal.ofReal_lt_top)
    ennreal_to_real at hcomp_eq
    exact ⟨hint_le, hcomp_eq⟩
  obtain ⟨hX_le_enn, hQ_real⟩ := hcomp_real Q
  obtain ⟨hZ_le_enn, hP_real⟩ := hcomp_real P
  obtain ⟨ht_le_enn, hPα_real⟩ := hcomp_real Pα
  set Xr : ℝ := (∫⁻ x, u x ∂Q).toReal
  set Zr : ℝ := (∫⁻ x, u x ∂P).toReal
  set tr : ℝ := (∫⁻ x, u x ∂Pα).toReal
  have hZr_le : Zr ≤ E - 1 := by
    have : 0 ≤ E - 1 := sub_nonneg.mpr hE1.le
    ennreal_to_real using hZ_le_enn
  have hZ_eq : ∫⁻ x, u x ∂P = ∫⁻ x, u x * P.rnDeriv Q x ∂Q := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq P Q hPQ]
    rw [lintegral_withDensity_eq_lintegral_mul₀ (Measure.measurable_rnDeriv P Q).aemeasurable
      hu_meas.aemeasurable]
    exact lintegral_congr fun _ ↦ mul_comm _ _
  have hY_eq : ENNReal.ofReal H * ∫⁻ x, u x ∂Pα = ∫⁻ x, u x * P.rnDeriv Q x ^ α ∂Q := by
    simp only [Pα, lintegral_smul_measure, smul_eq_mul]
    rw [← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hH_pos).ne' ENNReal.ofReal_ne_top,
      one_mul, lintegral_withDensity_eq_lintegral_mul₀
        ((Measure.measurable_rnDeriv P Q).pow_const α).aemeasurable hu_meas.aemeasurable]
    exact lintegral_congr fun _ ↦ mul_comm _ _
  set q : ℝ := α / (α - 1)
  have hα_pos : 0 < α := by linarith
  have hq_pos : 0 < q := div_pos hα_pos (by linarith)
  have hconj : Real.HolderConjugate α q := Real.holderConjugate_iff.mpr ⟨hα, by
    simp only [q]; field_simp [sub_ne_zero.mpr hα.ne', hα_pos.ne']; ring⟩
  have hHol_enn :
      (∫⁻ x, u x ∂P) ≤
        (∫⁻ x, u x ∂Q) ^ (1 / q) * (ENNReal.ofReal H * ∫⁻ x, u x ∂Pα) ^ (1 / α) := by
    rw [hZ_eq, hY_eq]
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq Q hconj
      ((hu_meas.pow_const (1 / α)).mul (Measure.measurable_rnDeriv P Q)).aemeasurable
      (hu_meas.pow_const (1 / q)).aemeasurable
    have hsplit_u : ∀ x : X,
        u x * P.rnDeriv Q x =
          ((fun x ↦ u x ^ (1 / α)) * P.rnDeriv Q * fun x ↦ u x ^ (1 / q)) x := fun x ↦ by
      simp only [Pi.mul_apply]
      rw [mul_assoc, mul_comm (P.rnDeriv Q x) _, ← mul_assoc,
        ← ENNReal.rpow_add_of_nonneg (1 / α) (1 / q) (one_div_nonneg.mpr hα_pos.le)
          (one_div_nonneg.mpr hq_pos.le),
        show 1 / α + 1 / q = 1 by simpa [one_div] using hconj.inv_add_inv_eq_one,
        ENNReal.rpow_one]
    have hsimp1 : (∫⁻ a, ((fun x ↦ u x ^ (1 / α)) * P.rnDeriv Q) a ^ α ∂Q) =
        ∫⁻ x, u x * P.rnDeriv Q x ^ α ∂Q := lintegral_congr fun x ↦ by
      simp only [Pi.mul_apply]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hα_pos.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hα_pos.ne', ENNReal.rpow_one]
    have hsimp2 : (∫⁻ a, (u a ^ (1 / q)) ^ q ∂Q) = ∫⁻ x, u x ∂Q := lintegral_congr fun x ↦ by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
    rw [hsimp1, hsimp2] at h1
    exact (lintegral_congr hsplit_u).le.trans (h1.trans_eq (mul_comm _ _))
  have hHol_real : Zr ^ α ≤ Xr ^ (α - 1) * (tr * H) := by
    have hpow := ENNReal.rpow_le_rpow hHol_enn hα_pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hα_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hα_pos.ne', ENNReal.rpow_one,
      show 1 / q * α = α - 1 by simp only [q]; field_simp [sub_ne_zero.mpr hα.ne', hα_pos.ne']]
      at hpow
    have hX_fin : ∫⁻ x, u x ∂Q ≠ ∞ := ne_of_lt (hX_le_enn.trans_lt ENNReal.ofReal_lt_top)
    have ht_fin : ∫⁻ x, u x ∂Pα ≠ ∞ := ne_of_lt (ht_le_enn.trans_lt ENNReal.ofReal_lt_top)
    have hα1 : 0 ≤ α - 1 := by linarith
    ennreal_to_real at hpow
    simpa [Xr, Zr, tr, mul_comm H tr] using hpow
  have hmaster := scalar_rpow_contraction_master hE1 hα hH_ge_one
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hZr_le hHol_real
  rw [hP_real, hQ_real, hPα_real,
    Real.mul_rpow hm_real_pos.le (by linarith [ENNReal.toReal_nonneg (a := ∫⁻ x, u x ∂P)]),
    Real.mul_rpow hm_real_pos.le (by linarith [ENNReal.toReal_nonneg (a := ∫⁻ x, u x ∂Q)])]
  have hm_comb : m.toReal ^ α * m.toReal ^ (1 - α) = m.toReal := by
    rw [← Real.rpow_add hm_real_pos, show α + (1 - α) = 1 by ring, Real.rpow_one]
  calc
    m.toReal ^ α * (1 + Zr) ^ α * (m.toReal ^ (1 - α) * (1 + Xr) ^ (1 - α)) =
        (m.toReal ^ α * m.toReal ^ (1 - α)) * ((1 + Zr) ^ α * (1 + Xr) ^ (1 - α)) := by ring
    _ = m.toReal * ((1 + Zr) ^ α * (1 + Xr) ^ (1 - α)) := by rw [hm_comb]
    _ ≤ m.toReal * (H ^ (1 - E⁻¹) * (1 + tr)) := mul_le_mul_of_nonneg_left hmaster hm_real_pos.le
    _ = H ^ (1 - Real.exp (-ε)) * (m.toReal * (1 + tr)) := by
      simp only [E]; rw [Real.exp_neg]; ring

/-- **Hellinger integral power contraction for locally differentially private Markov kernels**:
on arbitrary measurable spaces $X, Y$, if $W : \mathrm{Kernel}\, X\, Y$ is an $\varepsilon$-locally
differentially private Markov kernel ($\varepsilon \ge 0$), $\alpha \in (1, \infty)$, and $P, Q$
are probability measures on $X$, then
$H_\alpha(W \circ_{\mathrm{m}} P \Vert W \circ_{\mathrm{m}} Q) \le
H_\alpha(P \Vert Q)^{1 - e^{-\varepsilon}}$. -/
theorem hellingerIntegral_comp_le_rpow_of_isLocalDPKernel
    {ε : ℝ} (hε : 0 ≤ ε) {W : Kernel X Y} [IsMarkovKernel W] (hW : IsLocalDPKernel ε W)
    {α : ℝ} (hα : 1 < α)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    hellingerIntegral α (W ∘ₘ P) (W ∘ₘ Q) ≤
      hellingerIntegral α P Q ^ (1 - Real.exp (-ε)) := by
  have hα0 : 0 < α := by linarith
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · rw [hW.comp_eq_of_zero P Q, hellingerIntegral_self _ hα0.le, measure_univ, neg_zero,
      Real.exp_zero, sub_self, ENNReal.rpow_zero]
  have h1c_pos : 0 < 1 - Real.exp (-ε) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rcases eq_or_ne (hellingerIntegral α P Q) ∞ with htop | hHfin
  · rw [htop, ENNReal.top_rpow_of_pos h1c_pos]; exact le_top
  have hPQ : P ≪ Q := by
    by_contra hnot; exact hHfin (hellingerIntegral_of_one_lt_of_not_ac hα hnot)
  set H : ℝ := (hellingerIntegral α P Q).toReal
  have hH_pos : 0 < H := by
    have h1 : 1 ≤ H := by ennreal_to_real using one_le_hellingerIntegral (μ := P) (ν := Q) hα
    linarith
  set μH : Measure X := Q.withDensity (fun x ↦ P.rnDeriv Q x ^ α)
  set Pα : Measure X := (ENNReal.ofReal H)⁻¹ • μH
  have hPα_prob : IsProbabilityMeasure Pα := ⟨by
    have hμH_univ : μH univ = ENNReal.ofReal H := by
      simp only [μH, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [ENNReal.ofReal_toReal hHfin, hellingerIntegral_of_one_lt_of_ac hα hPQ]
    rw [_root_.smul_apply, smul_eq_mul, hμH_univ]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hH_pos).ne' ENNReal.ofReal_ne_top⟩
  set MP : Measure Y := W ∘ₘ P
  set MQ : Measure Y := W ∘ₘ Q
  set Mα : Measure Y := W ∘ₘ Pα
  have hMPQ : MP ≪ MQ := comp_absolutelyContinuous_comp hW P Q
  set E : ℝ := Real.exp ε
  have hE_pos : 0 < E := Real.exp_pos ε
  have hae_rn_enn : MP.rnDeriv MQ ≤ᵐ[MQ] fun _ ↦ ENNReal.ofReal E :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv MP MQ) fun t _ _ ↦
      (Measure.setLIntegral_rnDeriv_le t).trans
        ((comp_le_exp_smul_comp hW P Q t).trans_eq (by simp [E, MQ, smul_eq_mul]))
  set r : Y → ℝ := fun y ↦ (MP.rnDeriv MQ y).toReal
  have hr_meas : Measurable r := (Measure.measurable_rnDeriv MP MQ).ennreal_toReal
  have hr_nonneg : ∀ y, 0 ≤ r y := fun _ ↦ ENNReal.toReal_nonneg
  have hae_r_le : ∀ᵐ y ∂MQ, r y ≤ E := hae_rn_enn.mono fun y hy ↦ by
    ennreal_to_real using hy
  have hae_rn_eq : ∀ᵐ y ∂MQ, MP.rnDeriv MQ y = ENNReal.ofReal (r y) := hae_rn_enn.mono fun y hy ↦
    (ENNReal.ofReal_toReal (ne_of_lt (hy.trans_lt ENNReal.ofReal_lt_top))).symm
  let s : ℕ → Y → ℝ := fun n y ↦
    if r y ≤ E then (⌊((n : ℝ) + 1) * r y⌋₊ : ℝ) / ((n : ℝ) + 1) else 0
  have hs_meas : ∀ n, Measurable (s n) := fun n ↦
    Measurable.ite (measurableSet_Iic.preimage hr_meas)
      ((measurable_from_top.comp (Nat.measurable_floor.comp (hr_meas.const_mul _))).div_const _)
      measurable_const
  have hs_nonneg : ∀ n y, 0 ≤ s n y := fun n y ↦ by simp only [s]; split_ifs <;> positivity
  have hs_le_r : ∀ n y, s n y ≤ r y := fun n y ↦ by
    simp only [s]; split_ifs
    · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact (div_le_iff₀ hn).mpr
        ((Nat.floor_le (mul_nonneg hn.le (hr_nonneg y))).trans_eq (mul_comm _ _))
    · exact hr_nonneg y
  have hs_le_E : ∀ n y, s n y ≤ E := fun n y ↦ by
    simp only [s]; split_ifs with h
    · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact (div_le_iff₀ hn).mpr
        ((Nat.floor_le (mul_nonneg hn.le (hr_nonneg y))).trans (by nlinarith))
    · exact hE_pos.le
  have hs_int_le : ∀ n : ℕ, ∫ y, (s n y) ^ α ∂MQ ≤ H ^ (1 - Real.exp (-ε)) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set K : ℕ := ⌊((n : ℝ) + 1) * E⌋₊ + 1
    let C : ℕ → Set Y := fun k ↦
      {y : Y | r y ≤ E ∧ (k : ℝ) / ((n : ℝ) + 1) ≤ r y ∧ r y < ((k : ℝ) + 1) / ((n : ℝ) + 1)}
    have hC_meas : ∀ k, MeasurableSet (C k) := fun k ↦
      (measurableSet_Iic.preimage hr_meas).inter
        ((measurableSet_Ici.preimage hr_meas).inter (measurableSet_Iio.preimage hr_meas))
    have hC_disj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) C := fun i _ j _ hij ↦ by
      rw [Function.onFun, Set.disjoint_left]
      intro y hyi hyj
      have hcontra : ∀ {a b : ℕ}, a < b → r y < ((a : ℝ) + 1) / ((n : ℝ) + 1) →
          (b : ℝ) / ((n : ℝ) + 1) ≤ r y → False := fun hlt ha hb ↦ by
        have h1 := (lt_div_iff₀ hn).mp ha; have h2 := (div_le_iff₀ hn).mp hb
        cast_linarith only [hlt, h1, h2]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hcontra hlt hyi.right.right hyj.right.left
      · exact hcontra hgt hyj.right.right hyi.right.left
    have hU_eq : (⋃ k ∈ Finset.range K, C k) = {y : Y | r y ≤ E} := by
      ext y
      simp only [mem_iUnion, Finset.mem_range, mem_ofPred_eq, C]
      refine ⟨fun ⟨_, _, hy, _, _⟩ ↦ hy, fun hy ↦ ⟨⌊((n : ℝ) + 1) * r y⌋₊,
        Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left hy hn.le)), hy,
        (div_le_iff₀ hn).mpr
          ((Nat.floor_le (mul_nonneg hn.le (hr_nonneg y))).trans_eq (mul_comm _ _)),
        (lt_div_iff₀ hn).mpr
          (by simpa [mul_comm] using Nat.lt_floor_add_one (((n : ℝ) + 1) * r y))⟩⟩
    have hsn_on_Ck : ∀ k y, y ∈ C k → s n y = (k : ℝ) / ((n : ℝ) + 1) :=
      fun k y ⟨hyE, hlo, hhi⟩ ↦ by
        simp only [s, ite_eq_left_iff.mpr fun h ↦ absurd hyE h]
        congr 1
        have hfl : ⌊((n : ℝ) + 1) * r y⌋₊ = k :=
          (Nat.floor_eq_iff (mul_nonneg hn.le (hr_nonneg y))).mpr
            ⟨by linarith [(div_le_iff₀ hn).mp hlo], by linarith [(lt_div_iff₀ hn).mp hhi]⟩
        exact_mod_cast hfl
    have hint_sn : Integrable (fun y ↦ (s n y) ^ α) MQ :=
      Integrable.of_bound ((hs_meas n).pow_const α).aestronglyMeasurable (E ^ α)
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (hs_nonneg n y) α)]
          exact Real.rpow_le_rpow (hs_nonneg n y) (hs_le_E n y) hα0.le)
    have hU_meas : MeasurableSet (⋃ k ∈ Finset.range K, C k) :=
      Finset.measurableSet_biUnion _ fun k _ ↦ hC_meas k
    have hint_split :
        ∫ y, (s n y) ^ α ∂MQ = ∑ k ∈ Finset.range K, ∫ y in C k, (s n y) ^ α ∂MQ := by
      have hcongr : (fun y ↦ (s n y) ^ α) =
          (⋃ k ∈ Finset.range K, C k).indicator (fun y ↦ (s n y) ^ α) := by
        ext y
        by_cases hy : y ∈ ⋃ k ∈ Finset.range K, C k
        · exact (Set.indicator_of_mem hy (fun y ↦ (s n y) ^ α)).symm
        · have hy' : ¬ r y ≤ E := by rwa [hU_eq] at hy
          rw [Set.indicator_of_notMem hy (fun y ↦ (s n y) ^ α)]
          simp [s, hy', Real.zero_rpow hα0.ne']
      conv_lhs => rw [hcongr]
      rw [integral_indicator hU_meas,
        integral_biUnion_finset (Finset.range K) (fun k _ ↦ hC_meas k) hC_disj
          (fun k _ ↦ hint_sn.integrableOn)]
    have hterm_le : ∀ k ∈ Finset.range K,
        ∫ y in C k, (s n y) ^ α ∂MQ ≤ H ^ (1 - Real.exp (-ε)) * Mα.real (C k) := fun k _ ↦ by
      rw [setIntegral_congr_fun (hC_meas k) fun y hy ↦ by rw [hsn_on_Ck k y hy],
        setIntegral_const, smul_eq_mul, mul_comm]
      by_cases hQ0 : MQ (C k) = 0
      · simp only [measureReal_def, hQ0, ENNReal.toReal_zero, mul_zero]
        exact mul_nonneg (Real.rpow_pos_of_pos hH_pos _).le measureReal_nonneg
      · have hQC_pos : 0 < MQ (C k) := pos_iff_ne_zero.mpr hQ0
        have hQr_pos : 0 < MQ.real (C k) := ENNReal.toReal_pos hQ0 (measure_ne_top MQ (C k))
        have hMP_ge : ((k : ℝ) / ((n : ℝ) + 1)) * MQ.real (C k) ≤ MP.real (C k) := by
          have henn : ENNReal.ofReal ((k : ℝ) / ((n : ℝ) + 1)) * MQ (C k) ≤ MP (C k) := by
            rw [← Measure.setLIntegral_rnDeriv' hMPQ (hC_meas k)]
            calc
              ENNReal.ofReal ((k : ℝ) / ((n : ℝ) + 1)) * MQ (C k) =
                  ∫⁻ _ in C k, ENNReal.ofReal ((k : ℝ) / ((n : ℝ) + 1)) ∂MQ :=
                (setLIntegral_const _ _).symm
              _ ≤ ∫⁻ y in C k, MP.rnDeriv MQ y ∂MQ := by
                refine setLIntegral_mono_ae (Measure.measurable_rnDeriv MP MQ).aemeasurable ?_
                exact hae_rn_eq.mono fun y hy_eq hyC ↦ by
                  rw [hy_eq]; exact ENNReal.ofReal_le_ofReal hyC.2.1
          ennreal_to_real using henn
        have hpow_le : ((k : ℝ) / ((n : ℝ) + 1)) ^ α * MQ.real (C k) ≤
            (MP.real (C k)) ^ α * (MQ.real (C k)) ^ (1 - α) := by
          have h1 := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by positivity) ((le_div_iff₀ hQr_pos).mpr hMP_ge) hα0.le) hQr_pos.le
          rw [Real.div_rpow measureReal_nonneg hQr_pos.le] at h1
          exact h1.trans_eq <| by
            rw [div_eq_mul_inv, ← Real.rpow_neg hQr_pos.le, mul_assoc,
              ← Real.rpow_add_one hQr_pos.ne']
            congr 2; ring
        exact hpow_le.trans
          (eventwise_rpow_le_tilted hε_pos hW hα P Q hPQ hHfin (hC_meas k) hQC_pos)
    calc
      ∫ y, (s n y) ^ α ∂MQ = ∑ k ∈ Finset.range K, ∫ y in C k, (s n y) ^ α ∂MQ := hint_split
      _ ≤ ∑ k ∈ Finset.range K, (H ^ (1 - Real.exp (-ε)) * Mα.real (C k)) :=
        Finset.sum_le_sum hterm_le
      _ = H ^ (1 - Real.exp (-ε)) * Mα.real (⋃ k ∈ Finset.range K, C k) := by
        rw [← Finset.mul_sum, measureReal_biUnion_finset hC_disj (fun k _ ↦ hC_meas k)]
      _ ≤ H ^ (1 - Real.exp (-ε)) * Mα.real univ :=
        mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _))
          (Real.rpow_pos_of_pos hH_pos _).le
      _ = H ^ (1 - Real.exp (-ε)) := by simp [Mα]
  have htend_int : Tendsto (fun n : ℕ ↦ ∫ y, (s n y) ^ α ∂MQ) atTop
      (𝓝 (∫ y, (r y) ^ α ∂MQ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ E ^ α)
      (fun n ↦ ((hs_meas n).pow_const α).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hs_nonneg n y) α)]
        exact Real.rpow_le_rpow (hs_nonneg n y) (hs_le_E n y) hα0.le) ?_
    filter_upwards [hae_r_le] with y hyE
    have hlo : ∀ n : ℕ, r y - 1 / ((n : ℝ) + 1) ≤ s n y := fun n ↦ by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      simp only [s, ite_eq_left_iff.mpr fun h ↦ absurd hyE h]
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn]
      linarith [Nat.lt_floor_add_one (((n : ℝ) + 1) * r y)]
    have hlo_t : Tendsto (fun n : ℕ ↦ r y - 1 / ((n : ℝ) + 1)) atTop (𝓝 (r y)) := by
      have h := tendsto_const_nhds (x := r y) |>.sub tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [sub_zero] at h
    exact (Real.continuous_rpow_const hα0.le).continuousAt.tendsto.comp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_t tendsto_const_nhds hlo (fun n ↦ hs_le_r n y))
  have hint_le : ∫ y, (r y) ^ α ∂MQ ≤ H ^ (1 - Real.exp (-ε)) :=
    le_of_tendsto htend_int (Eventually.of_forall hs_int_le)
  have hH_MPQ_eq : hellingerIntegral α MP MQ = ENNReal.ofReal (∫ y, (r y) ^ α ∂MQ) := by
    rw [hellingerIntegral_of_one_lt_of_ac hα hMPQ]
    have hint_r : Integrable (fun y ↦ (r y) ^ α) MQ :=
      Integrable.of_bound (hr_meas.pow_const α).aestronglyMeasurable (E ^ α)
        (hae_r_le.mono fun y hyE ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (hr_nonneg y) α)]
          exact Real.rpow_le_rpow (hr_nonneg y) hyE hα0.le)
    rw [ofReal_integral_eq_lintegral_ofReal hint_r
      (Eventually.of_forall fun y ↦ Real.rpow_nonneg (hr_nonneg y) α)]
    exact lintegral_congr_ae (hae_rn_eq.mono fun y hy ↦ by
      dsimp only; rw [hy, ENNReal.ofReal_rpow_of_nonneg (hr_nonneg y) hα0.le])
  rw [hH_MPQ_eq]
  ennreal_to_real
  exact hint_le

/-- **Unified Rényi divergence contraction for locally differentially private Markov kernels**:
on arbitrary measurable spaces $X, Y$, if $W : \mathrm{Kernel}\, X\, Y$ is an $\varepsilon$-locally
differentially private Markov kernel ($\varepsilon \ge 0$), $P, Q$ are probability measures on $X$,
and $\alpha \in [0, \infty]$ is any extended order, then
$D_\alpha(W \circ_{\mathrm{m}} P \Vert W \circ_{\mathrm{m}} Q) \le
\mathrm{ofReal}(1 - e^{-\varepsilon}) \cdot D_\alpha(P \Vert Q)$. -/
theorem renyiDiv_comp_le_of_isLocalDPKernel
    {ε : ℝ} (hε : 0 ≤ ε) {W : Kernel X Y} [IsMarkovKernel W] (hW : IsLocalDPKernel ε W)
    (α : ℝ≥0∞) (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    renyiDiv α (W ∘ₘ P) (W ∘ₘ Q) ≤ ENNReal.ofReal (1 - Real.exp (-ε)) * renyiDiv α P Q := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · rw [hW.comp_eq_of_zero P Q, renyiDiv_self]; exact zero_le
  by_cases hα0 : α = 0
  · subst hα0
    rw [renyiDiv_zero_eq_zero_iff.mpr (comp_absolutelyContinuous_comp hW Q P)]; exact zero_le
  by_cases hα_le1 : α ≤ 1
  · have : IsMarkovKernel (residualKernel hW Q) := residualKernel_isMarkovKernel hε_pos hW Q
    have hP_dec := comp_eq_smul_add_residualKernel hε_pos hW Q P
    have hQ_dec := comp_eq_smul_add_residualKernel hε_pos hW Q Q
    have h1c0 : 0 ≤ 1 - Real.exp (-ε) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    calc
      renyiDiv α (W ∘ₘ P) (W ∘ₘ Q) =
          renyiDiv α
            (ENNReal.ofReal (Real.exp (-ε)) • (W ∘ₘ Q) +
              ENNReal.ofReal (1 - Real.exp (-ε)) • (residualKernel hW Q ∘ₘ P))
            (ENNReal.ofReal (Real.exp (-ε)) • (W ∘ₘ Q) +
              ENNReal.ofReal (1 - Real.exp (-ε)) • (residualKernel hW Q ∘ₘ Q)) :=
        congrArg₂ (renyiDiv α) hP_dec hQ_dec
      _ ≤ ENNReal.ofReal (Real.exp (-ε)) * renyiDiv α (W ∘ₘ Q) (W ∘ₘ Q) +
            ENNReal.ofReal (1 - Real.exp (-ε)) *
              renyiDiv α (residualKernel hW Q ∘ₘ P) (residualKernel hW Q ∘ₘ Q) :=
        renyiDiv_smul_add_smul_le (Real.exp_nonneg _) h1c0 (by ring) hα_le1
      _ = ENNReal.ofReal (1 - Real.exp (-ε)) *
            renyiDiv α (residualKernel hW Q ∘ₘ P) (residualKernel hW Q ∘ₘ Q) := by
        rw [renyiDiv_self, mul_zero, zero_add]
      _ ≤ ENNReal.ofReal (1 - Real.exp (-ε)) * renyiDiv α P Q :=
        mul_le_mul_of_nonneg_left (renyiDiv_comp_right_le α (residualKernel hW Q)) zero_le
  by_cases hα_top : α = ∞
  · subst hα_top; simpa [renyiDiv_top] using maxDiv_comp_le_of_isLocalDPKernel hε hW P Q
  have hα_gt1 : 1 < α := lt_of_not_ge hα_le1
  have hα1 : α ≠ 1 := hα_gt1.ne'
  have hαr_gt1 : 1 < α.toReal := by ennreal_to_real using hα_gt1
  have h1c_pos : 0 < 1 - Real.exp (-ε) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rcases eq_or_ne (renyiDiv α P Q) ∞ with htop | hDfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr h1c_pos).ne']; exact le_top
  have hH_le := hellingerIntegral_comp_le_rpow_of_isLocalDPKernel hε hW hαr_gt1 P Q
  have hH_in_eq := exp_mul_renyiDiv (μ := P) (ν := Q) hα0 hα1 hα_top
  have hH_out_eq := exp_mul_renyiDiv (μ := W ∘ₘ P) (ν := W ∘ₘ Q) hα0 hα1 hα_top
  have hαr1_pos : 0 < α.toReal - 1 := sub_pos.mpr hαr_gt1
  have hcoe : ∀ x : ℝ≥0∞, x ≠ ∞ → (x : EReal) = (x.toReal : EReal) := fun x hx ↦ by
    conv_lhs => rw [← ENNReal.ofReal_toReal hx]
    rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  have hH_in_ofReal :
      hellingerIntegral α.toReal P Q =
        ENNReal.ofReal (Real.exp ((α.toReal - 1) * (renyiDiv α P Q).toReal)) := by
    rw [← hH_in_eq, hcoe _ hDfin, ← EReal.coe_mul, EReal.exp_coe]
  have hH_out_le_exp :
      EReal.exp (((α.toReal - 1 : ℝ) : EReal) * (renyiDiv α (W ∘ₘ P) (W ∘ₘ Q) : EReal)) ≤
        EReal.exp
          (((α.toReal - 1) * ((1 - Real.exp (-ε)) * (renyiDiv α P Q).toReal) : ℝ) : EReal) := by
    rw [hH_out_eq, EReal.exp_coe]
    refine hH_le.trans_eq ?_
    rw [hH_in_ofReal]; ennreal_to_real; rw [← Real.exp_mul]; congr 1; ring
  have hmul_le := EReal.exp_strictMono.le_iff_le.mp hH_out_le_exp
  have hD_out_fin : renyiDiv α (W ∘ₘ P) (W ∘ₘ Q) ≠ ∞ := fun hinf ↦ by
    rw [hinf, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hαr1_pos] at hmul_le
    exact (EReal.coe_lt_top _).not_ge hmul_le
  rw [hcoe _ hD_out_fin, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hmul_le
  ennreal_to_real
  exact le_of_mul_le_mul_left hmul_le hαr1_pos

/-- **Rényi contraction coefficient bound for locally differentially private Markov kernels**:
on arbitrary measurable spaces $X, Y$, every $\varepsilon$-locally differentially private Markov
kernel $W$ ($\varepsilon \ge 0$) satisfies
$\eta_\alpha(W) \le \mathrm{ofReal}(1 - e^{-\varepsilon})$ for every extended order
$\alpha \in [0, \infty]$. -/
theorem renyiContractionCoeff_le_of_isLocalDPKernel
    {ε : ℝ} (hε : 0 ≤ ε) {W : Kernel X Y} [IsMarkovKernel W] (hW : IsLocalDPKernel ε W)
    (α : ℝ≥0∞) :
    renyiContractionCoeff α W {P : Measure X | IsProbabilityMeasure P} ≤
      ENNReal.ofReal (1 - Real.exp (-ε)) :=
  renyiContractionCoeff_le_of_forall_renyiDiv_le α W fun P Q _ _ ↦
    renyiDiv_comp_le_of_isLocalDPKernel hε hW α P Q

/-- **Max-divergence domination of Rényi contraction coefficients**: for every Markov kernel
$W : \mathrm{Kernel}\, X\, Y$ on arbitrary measurable spaces and every extended order
$\alpha \in [0, \infty]$, $\eta_\alpha(W) \le \eta_\infty(W)$. -/
theorem renyiContractionCoeff_le_renyiContractionCoeff_top
    (W : Kernel X Y) [IsMarkovKernel W] (α : ℝ≥0∞) :
    renyiContractionCoeff α W {P : Measure X | IsProbabilityMeasure P} ≤
      renyiContractionCoeff ∞ W {P : Measure X | IsProbabilityMeasure P} := by
  set ηtop : ℝ≥0∞ := renyiContractionCoeff ∞ W {P : Measure X | IsProbabilityMeasure P}
  have hle1 : ηtop ≤ 1 := renyiContractionCoeff_le_one ∞ W fun _ h ↦ h
  rcases eq_or_lt_of_le hle1 with h1 | hlt1
  · rw [h1]; exact renyiContractionCoeff_le_one α W fun _ h ↦ h
  have hfin : ηtop ≠ ∞ := ne_of_lt (hlt1.trans_le le_top)
  set c : ℝ := ηtop.toReal
  have hc1 : c < 1 := by ennreal_to_real using hlt1
  set ε : ℝ := -Real.log (1 - c)
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hε : 0 ≤ ε := neg_nonneg.mpr
    (Real.log_nonpos h1c.le (by linarith [ENNReal.toReal_nonneg (a := ηtop)]))
  have hη_ofReal : ENNReal.ofReal (1 - Real.exp (-ε)) = ηtop := by
    rw [show 1 - Real.exp (-ε) = c by simp [ε, Real.exp_log h1c], ENNReal.ofReal_toReal hfin]
  have hW : IsLocalDPKernel ε W :=
    isLocalDPKernel_of_renyiContractionCoeff_top_le hε (by rw [hη_ofReal])
  rw [← hη_ofReal]
  exact renyiContractionCoeff_le_of_isLocalDPKernel hε hW α

end AllOrderContraction

/-! ### Sharpness and non-vacuity witnesses -/

section Witnesses

/-- Helper witness pair on `Bool`: $\delta_{\mathrm{true}}$ and the uniform distribution have
strictly positive, finite Rényi divergence for every order $\alpha > 0$. -/
private lemma bool_dirac_uniform_renyiDiv_pos_lt_top {α : ℝ≥0∞} (hα : 0 < α) :
    let P : Measure Bool := Measure.dirac true
    let Q : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    IsProbabilityMeasure Q ∧ 0 < renyiDiv α P Q ∧ renyiDiv α P Q < ∞ := by
  intro P Q
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    simp only [Q, _root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  have hPneQ : P ≠ Q := fun h ↦ by
    have hval := congrArg (fun μ : Measure Bool ↦ (μ {true}).toReal) h
    simp only [P, Q, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _), indicator_of_mem, mem_singleton_iff,
      Bool.false_eq_true, not_false_eq_true, indicator_of_notMem, mul_zero, add_zero,
      Pi.one_apply, mul_one] at hval
    norm_num at hval
  have hpos : 0 < renyiDiv α P Q := by
    rw [pos_iff_ne_zero, ne_eq, renyiDiv_eq_zero_iff hα.ne']; exact hPneQ
  have hlt : renyiDiv α P Q < ∞ := by
    have hdom : P ≤ ENNReal.ofReal (Real.exp (Real.log 2)) • Q := by
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      refine Measure.le_iff.mpr fun s _ ↦ ?_
      simp only [P, Q, _root_.smul_apply, _root_.add_apply, smul_eq_mul, mul_add]
      rw [← mul_assoc, ENNReal.ofReal_ofNat, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
        one_mul]
      exact le_self_add
    have hmax : maxDiv P Q ≤ ENNReal.ofReal (Real.log 2) :=
      (maxDiv_le_ofReal_iff (Real.log_nonneg (by norm_num))).mpr hdom
    have hle : renyiDiv α P Q ≤ maxDiv P Q := by
      rw [← renyiDiv_top]; exact renyiDiv_le_renyiDiv le_top
    exact (hle.trans hmax).trans_lt ENNReal.ofReal_lt_top
  exact ⟨hQ_prob, hpos, hlt⟩

/-- **Exact max-divergence contraction coefficient of binary randomized response**: for every
$\varepsilon \ge 0$, $\eta_\infty(\mathrm{binaryRandomizedResponse}\, \varepsilon) =
\mathrm{ofReal}(1 - e^{-\varepsilon})$. -/
theorem renyiContractionCoeff_top_binaryRandomizedResponse {ε : ℝ} (hε : 0 ≤ ε) :
    renyiContractionCoeff ∞ (binaryRandomizedResponse ε)
        {P : Measure Bool | IsProbabilityMeasure P} =
      ENNReal.ofReal (1 - Real.exp (-ε)) := by
  apply le_antisymm
  · exact renyiContractionCoeff_top_le_of_isLocalDPKernel hε
      (isLocalDPKernel_binaryRandomizedResponse hε)
  · rcases eq_or_lt_of_le hε with rfl | hε_pos
    · simp
    by_contra hlt
    push Not at hlt
    set η := renyiContractionCoeff ∞ (binaryRandomizedResponse ε)
      {P : Measure Bool | IsProbabilityMeasure P}
    have h1c_pos : 0 < 1 - Real.exp (-ε) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hη_lt1 : η < 1 := hlt.trans <| by
      ennreal_to_real; linarith [Real.exp_pos (-ε)]
    have hη_fin : η ≠ ∞ := ne_of_lt (hη_lt1.trans_le le_top)
    set c : ℝ := η.toReal
    have hc_lt : c < 1 - Real.exp (-ε) := by ennreal_to_real using hlt
    have h1c : 0 < 1 - c := sub_pos.mpr (hc_lt.trans (sub_lt_self 1 (Real.exp_pos _)))
    set ε' : ℝ := -Real.log (1 - c)
    have hε'0 : 0 ≤ ε' := neg_nonneg.mpr
      (Real.log_nonpos h1c.le (by linarith [ENNReal.toReal_nonneg (a := η)]))
    have hε'_lt : ε' < ε := by
      have hlog := Real.log_lt_log (Real.exp_pos _) (by linarith : Real.exp (-ε) < 1 - c)
      rw [Real.log_exp] at hlog; linarith
    have hη_eq : ENNReal.ofReal (1 - Real.exp (-ε')) = η := by
      rw [show 1 - Real.exp (-ε') = c by simp [ε', Real.exp_log h1c], ENNReal.ofReal_toReal hη_fin]
    have hsing := (isLocalDPKernel_of_renyiContractionCoeff_top_le hε'0
      (by rw [hη_eq])).measureReal_le true false (measurableSet_singleton true)
    have hden : 0 < Real.exp ε + 1 := by positivity
    have htrue : (binaryRandomizedResponse ε true).real {true} = Real.exp ε / (Real.exp ε + 1) := by
      simp [measureReal_def, binaryRandomizedResponse_apply,
        ENNReal.toReal_ofReal (div_nonneg (Real.exp_nonneg ε) hden.le)]
    have hfalse : (binaryRandomizedResponse ε false).real {true} = 1 / (Real.exp ε + 1) := by
      simp [measureReal_def, binaryRandomizedResponse_apply, hden.le]
    rw [htrue, hfalse] at hsing
    have hexp_le : Real.exp ε ≤ Real.exp ε' := by
      have h := mul_le_mul_of_nonneg_right hsing hden.le
      rw [div_mul_cancel₀ _ hden.ne', mul_assoc, one_div_mul_cancel hden.ne', mul_one] at h
      exact h
    exact not_lt.mpr (Real.exp_le_exp.mp hexp_le) hε'_lt

/-- Every Rényi contraction coefficient of `binaryRandomizedResponse ε` ($\varepsilon \ge 0$) is
strictly less than $1$. -/
theorem renyiContractionCoeff_binaryRandomizedResponse_lt_one {ε : ℝ} (hε : 0 ≤ ε)
    (α : ℝ≥0∞) :
    renyiContractionCoeff α (binaryRandomizedResponse ε)
      {P : Measure Bool | IsProbabilityMeasure P} < 1 :=
  (renyiContractionCoeff_le_of_isLocalDPKernel hε
    (isLocalDPKernel_binaryRandomizedResponse hε) α).trans_lt <| by
    have : 0 ≤ 1 - Real.exp (-ε) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    ennreal_to_real; linarith [Real.exp_pos (-ε)]

/-- Concrete non-vacuity and strict finite contraction witness at order $\alpha = 2$: for every
$\varepsilon > 0$, `binaryRandomizedResponse ε` strictly contracts the finite, strictly positive
order-$2$ Rényi divergence between $\delta_{\mathrm{true}}$ and the uniform distribution on
$\mathrm{Bool}$. -/
theorem exists_bool_binaryRandomizedResponse_renyiDiv_two_strict_contraction
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P Q : Measure Bool,
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      0 < renyiDiv 2 (binaryRandomizedResponse ε ∘ₘ P) (binaryRandomizedResponse ε ∘ₘ Q) ∧
      renyiDiv 2 (binaryRandomizedResponse ε ∘ₘ P) (binaryRandomizedResponse ε ∘ₘ Q) ≤
        ENNReal.ofReal (1 - Real.exp (-ε)) * renyiDiv 2 P Q ∧
      renyiDiv 2 (binaryRandomizedResponse ε ∘ₘ P) (binaryRandomizedResponse ε ∘ₘ Q) <
        renyiDiv 2 P Q ∧
      renyiDiv 2 P Q < ∞ := by
  let P : Measure Bool := Measure.dirac true
  let Q : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  obtain ⟨hQ_prob, hD_pos, hD_lt_top⟩ :=
    bool_dirac_uniform_renyiDiv_pos_lt_top (by norm_num : (0 : ℝ≥0∞) < 2)
  have hbound := renyiDiv_comp_le_of_isLocalDPKernel hε.le
    (isLocalDPKernel_binaryRandomizedResponse hε.le) 2 P Q
  have hWP_ne_WQ : binaryRandomizedResponse ε ∘ₘ P ≠ binaryRandomizedResponse ε ∘ₘ Q := fun h ↦ by
    have hval := congrArg (fun μ : Measure Bool ↦ μ {true}) h
    rw [comp_dirac _ true, comp_smul_dirac_add_smul_dirac] at hval
    have hden : 0 < Real.exp ε + 1 := by positivity
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
      binaryRandomizedResponse_apply] at hval
    ennreal_to_real at hval
    norm_num at hval
    have hmul := congrArg (fun z : ℝ ↦ z * (Real.exp ε + 1)) hval
    field_simp [hden.ne'] at hmul
    linarith [Real.one_lt_exp_iff.mpr hε]
  have hDout_pos :
      0 < renyiDiv 2 (binaryRandomizedResponse ε ∘ₘ P) (binaryRandomizedResponse ε ∘ₘ Q) := by
    rw [pos_iff_ne_zero, ne_eq, renyiDiv_eq_zero_iff (by norm_num)]; exact hWP_ne_WQ
  have hlt1 : ENNReal.ofReal (1 - Real.exp (-ε)) < 1 := by
    have : 0 ≤ 1 - Real.exp (-ε) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    ennreal_to_real; linarith [Real.exp_pos (-ε)]
  have hstrict :
      renyiDiv 2 (binaryRandomizedResponse ε ∘ₘ P) (binaryRandomizedResponse ε ∘ₘ Q) <
        renyiDiv 2 P Q :=
    hbound.trans_lt (by
      rw [mul_comm]; exact (ENNReal.mul_lt_mul_right hD_pos.ne' hD_lt_top.ne hlt1).trans_eq
        (mul_one _))
  exact ⟨P, Q, inferInstance, hQ_prob, hDout_pos, hbound, hstrict, hD_lt_top⟩

/-- Sharpness without local differential privacy: for every $\alpha > 0$, the identity kernel
`Kernel.id : Kernel Bool Bool` has Rényi contraction coefficient equal to $1$. -/
theorem renyiContractionCoeff_id_bool {α : ℝ≥0∞} (hα : 0 < α) :
    renyiContractionCoeff α (Kernel.id : Kernel Bool Bool)
        {P : Measure Bool | IsProbabilityMeasure P} = 1 := by
  apply le_antisymm (renyiContractionCoeff_le_one α Kernel.id fun _ h ↦ h)
  let P : Measure Bool := Measure.dirac true
  let Q : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  obtain ⟨hQ_prob, hD_pos, hD_lt_top⟩ := bool_dirac_uniform_renyiDiv_pos_lt_top hα
  have hid : ∀ μ : Measure Bool, (Kernel.id : Kernel Bool Bool) ∘ₘ μ = μ := fun μ ↦ by
    ext s hs
    rw [Measure.bind_apply hs Kernel.id.aemeasurable]
    simp_rw [Kernel.id_apply, Measure.dirac_apply' _ hs]
    rw [lintegral_indicator_one hs]
  have hdiv := div_le_renyiContractionCoeff α (Kernel.id : Kernel Bool Bool)
    (Pset := {μ : Measure Bool | IsProbabilityMeasure μ})
    (P := P) (Q := Q) inferInstance hQ_prob hD_pos.ne'
  rwa [hid P, hid Q, ENNReal.div_self hD_pos.ne' hD_lt_top.ne] at hdiv

end Witnesses

end InformationTheory
