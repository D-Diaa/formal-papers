/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.HelfferSjostrand.Scalar
public import PaperLib.Analysis.UnboundedOperator.SpectralCalculus

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Operator Helffer–Sjöstrand Functional Calculus and Resolvent-Power Representation

This module establishes complex holomorphicity and iterated derivative formulas for the resolvent
`z ↦ A.resolvent z` of an unbounded self-adjoint operator `A : H →ₗ.[ℂ] H` on `{z : ℂ | z.im ≠ 0}`,
defines the operator-valued Helffer–Sjöstrand planar integrals
`PaperLib.LinearPMap.helfferSjostrandOp` and `PaperLib.LinearPMap.helfferSjostrandPowOp`, proves
their identification with the spectral projection-valued measure integral
`(A.spectralPVM hA).integral` and unbounded Borel calculus `A.borelFunc hA`, and derives
functional-calculus algebra laws and eigenvector evaluation.

## Main declarations

* **Resolvent holomorphicity and Bochner integrability:**
  `PaperLib.LinearPMap.continuousOn_resolvent_im_ne_zero`,
  `PaperLib.LinearPMap.hasDerivAt_resolvent`,
  `PaperLib.LinearPMap.hasDerivAt_resolvent_pow`,
  `PaperLib.LinearPMap.iteratedDeriv_resolvent`,
  `PaperLib.LinearPMap.integrable_dbarAlmostAnalyticExt_smul_resolvent_pow`.
* **Operator Helffer–Sjöstrand integrals and spectral representation:**
  `PaperLib.LinearPMap.helfferSjostrandOp`, `PaperLib.LinearPMap.helfferSjostrandOp_def`,
  `PaperLib.LinearPMap.helfferSjostrandPowOp`, `PaperLib.LinearPMap.helfferSjostrandPowOp_def`,
  `PaperLib.LinearPMap.helfferSjostrandPowOp_zero`,
  `PaperLib.LinearPMap.helfferSjostrandPowOp_eq_spectralPVM_iteratedDeriv`,
  `PaperLib.LinearPMap.helfferSjostrandOp_eq_spectralPVM`,
  `PaperLib.LinearPMap.helfferSjostrandOp_toPMap_eq_borelFunc`,
  `PaperLib.LinearPMap.helfferSjostrand_iteratedDeriv_resolvent_eq_spectralPVM`.
* **Algebra laws and eigenvector action:**
  `PaperLib.LinearPMap.helfferSjostrandOp_eq_of_cutoff`,
  `PaperLib.LinearPMap.helfferSjostrandOp_mul`,
  `PaperLib.LinearPMap.isSelfAdjoint_helfferSjostrandPowOp`,
  `PaperLib.LinearPMap.isSelfAdjoint_helfferSjostrandOp`,
  `PaperLib.LinearPMap.norm_helfferSjostrandOp_le`,
  `PaperLib.LinearPMap.helfferSjostrandPowOp_apply_of_apply_eq_smul`.

## References

* B. Helffer and J. Sjöstrand, *Équation de Schrödinger avec champ magnétique et équation de
  Harper*, in *Schrödinger Operators*, Lecture Notes in Phys. 345, Springer (1989), 118–197.
* E. B. Davies, *Spectral Theory and Differential Operators*, Cambridge Studies in Advanced
  Mathematics 42, Cambridge University Press (1995), Chapter 2.
* M. Dimassi and J. Sjöstrand, *Spectral Asymptotics in the Semi-Classical Limit*, London Math.
  Soc. Lecture Note Ser. 268, Cambridge University Press (1999), Chapter 8.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal ContDiff BigOperators

namespace PaperLib.LinearPMap

open _root_.LinearPMap

/-! ### Resolvent holomorphicity, operator Helffer–Sjöstrand formula, and algebra laws -/

section OperatorRepresentation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma ae_im_ne_zero : ∀ᵐ z : ℂ ∂volume, z.im ≠ 0 :=
  ae_iff.mpr (show volume {z : ℂ | ¬ z.im ≠ 0} = 0 by
    simpa [not_not] using Complex.volume_setOf_im_eq 0)

private lemma im_ne_zero_and_norm_resolvent_le [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {z₀ z : ℂ} (hz₀ : z₀.im ≠ 0) (hz : ‖z - z₀‖ < |z₀.im| / 2) :
    z.im ≠ 0 ∧ ‖A.resolvent z‖ ≤ 2 * |z₀.im|⁻¹ := by
  have hr : 0 < |z₀.im| / 2 := half_pos (abs_pos.mpr hz₀)
  have him_ge : |z₀.im| / 2 ≤ |z.im| := by
    have h1 : |z₀.im - z.im| ≤ ‖z - z₀‖ := by
      rw [abs_sub_comm]; simpa using Complex.abs_im_le_norm (z - z₀)
    linarith [abs_sub_abs_le_abs_sub z₀.im z.im]
  have hzim : z.im ≠ 0 := abs_pos.mp (hr.trans_le him_ge)
  refine ⟨hzim, (hA.norm_resolvent_le hzim).trans ((inv_anti₀ hr him_ge).trans_eq ?_)⟩
  rw [inv_div, div_eq_mul_inv, mul_comm]

/-- Continuity of `z ↦ A.resolvent z` on `{z : ℂ | z.im ≠ 0}` for self-adjoint `A`. -/
theorem continuousOn_resolvent_im_ne_zero [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) :
    ContinuousOn A.resolvent {z : ℂ | z.im ≠ 0} := by
  intro z₀ hz₀; change z₀.im ≠ 0 at hz₀
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  set C : ℝ := 2 * |z₀.im|⁻¹ * |z₀.im|⁻¹
  have hC_pos : 0 < C + 1 := by positivity
  refine ⟨min (|z₀.im| / 2) (ε / (C + 1)),
    lt_min (half_pos (abs_pos.mpr hz₀)) (div_pos hε hC_pos), fun z hz hdz ↦ ?_⟩
  change z.im ≠ 0 at hz
  obtain ⟨_, hnz⟩ := im_ne_zero_and_norm_resolvent_le hA hz₀
    ((dist_eq_norm z z₀ ▸ hdz).trans_le (min_le_left _ _))
  rw [dist_eq_norm, resolvent_sub_resolvent (hA.mem_resolventSet_of_im_ne_zero hz)
    (hA.mem_resolventSet_of_im_ne_zero hz₀), norm_smul, norm_sub_rev]
  calc ‖z - z₀‖ * ‖A.resolvent z ∘L A.resolvent z₀‖
      ≤ ‖z - z₀‖ * C := mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hnz (hA.norm_resolvent_le hz₀) (norm_nonneg _) (by positivity)))
        (norm_nonneg _)
    _ ≤ ‖z - z₀‖ * (C + 1) := by nlinarith [norm_nonneg (z - z₀)]
    _ < (ε / (C + 1)) * (C + 1) :=
        mul_lt_mul_of_pos_right ((dist_eq_norm z z₀ ▸ hdz).trans_le (min_le_right _ _)) hC_pos
    _ = ε := div_mul_cancel₀ ε hC_pos.ne'

/-- Complex differentiability of the resolvent on `{z : ℂ | z.im ≠ 0}`:
`(d/dz) R(z, A) = - R(z, A)^2`. -/
theorem hasDerivAt_resolvent [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {z₀ : ℂ} (hz₀ : z₀.im ≠ 0) :
    HasDerivAt A.resolvent (-(A.resolvent z₀) ^ 2) z₀ := by
  rw [hasDerivAt_iff_isLittleO]
  have hr : 0 < |z₀.im| / 2 := half_pos (abs_pos.mpr hz₀)
  have hbound : ∀ z ∈ Metric.ball z₀ (|z₀.im| / 2),
      ‖A.resolvent z - A.resolvent z₀ - (z - z₀) • (-(A.resolvent z₀) ^ 2)‖ ≤
        (2 * |z₀.im|⁻¹ ^ 3) * ‖z - z₀‖ ^ 2 := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    obtain ⟨hz_im, hnz⟩ := im_ne_zero_and_norm_resolvent_le hA hz₀ hz
    have hnz₀ : ‖A.resolvent z₀‖ ≤ |z₀.im|⁻¹ := hA.norm_resolvent_le hz₀
    have hid1 := resolvent_sub_resolvent (hA.mem_resolventSet_of_im_ne_zero hz_im)
      (hA.mem_resolventSet_of_im_ne_zero hz₀)
    have hdiff_eq : A.resolvent z - A.resolvent z₀ - (z - z₀) • (-(A.resolvent z₀) ^ 2) =
        (z - z₀) • ((z - z₀) • ((A.resolvent z ∘L A.resolvent z₀) ∘L A.resolvent z₀)) := by
      ext v
      have hv1 := DFunLike.congr_fun hid1 v
      have hv2 := DFunLike.congr_fun hid1 (A.resolvent z₀ v)
      simp only [_root_.sub_apply, _root_.neg_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, sq, mul_apply_eq_comp] at hv1 hv2 ⊢
      rw [hv1, smul_neg, sub_neg_eq_add, show z - z₀ = -(z₀ - z) by ring, neg_smul,
        ← sub_eq_add_neg, ← smul_sub, hv2, smul_smul, smul_smul]
      congr 1; ring
    rw [hdiff_eq, norm_smul, norm_smul]
    calc ‖z - z₀‖ * (‖z - z₀‖ * ‖(A.resolvent z ∘L A.resolvent z₀) ∘L A.resolvent z₀‖)
        ≤ ‖z - z₀‖ * (‖z - z₀‖ * ((2 * |z₀.im|⁻¹) * |z₀.im|⁻¹ * |z₀.im|⁻¹)) := by
          gcongr
          exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
            (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans (by gcongr)
      _ = (2 * |z₀.im|⁻¹ ^ 3) * ‖z - z₀‖ ^ 2 := by ring
  set M : ℝ := 2 * |z₀.im|⁻¹ ^ 3 + 1
  have hM : 0 < M := by positivity
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [Metric.ball_mem_nhds z₀ (lt_min hr (div_pos hc hM))] with z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have h1 : ‖z - z₀‖ * M ≤ c := (le_div_iff₀ hM).mp (hz.trans_le (min_le_right _ _)).le
  calc ‖A.resolvent z - A.resolvent z₀ - (z - z₀) • (-(A.resolvent z₀) ^ 2)‖
      ≤ ((2 * |z₀.im|⁻¹ ^ 3) * ‖z - z₀‖) * ‖z - z₀‖ := by
        simpa [sq, mul_assoc] using
          hbound z (Metric.mem_ball.mpr (dist_eq_norm z z₀ ▸ hz.trans_le (min_le_left _ _)))
    _ ≤ c * ‖z - z₀‖ := mul_le_mul_of_nonneg_right
        (by nlinarith [norm_nonneg (z - z₀), show M = 2 * |z₀.im|⁻¹ ^ 3 + 1 from rfl])
        (norm_nonneg _)

/-- Derivative of the `k`-th power of the resolvent on `{z : ℂ | z.im ≠ 0}`:
`(d/dz)(R(z, A)^k) = -k R(z, A)^(k+1)`. -/
theorem hasDerivAt_resolvent_pow [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (k : ℕ) {z₀ : ℂ} (hz₀ : z₀.im ≠ 0) :
    HasDerivAt (fun z ↦ (A.resolvent z) ^ k) (-((k : ℂ) • (A.resolvent z₀) ^ (k + 1))) z₀ := by
  induction k with
  | zero => simp [hasDerivAt_const]
  | succ k ih =>
    have hmul := ih.fun_mul (hasDerivAt_resolvent hA hz₀)
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by rw [pow_succ])).congr_deriv
      ?_
    rw [neg_mul, smul_mul_assoc, ← pow_succ, mul_neg, ← pow_add, Nat.cast_add, Nat.cast_one,
      add_smul, one_smul]
    abel

/-- Higher-order complex derivatives of the resolvent on `{z : ℂ | z.im ≠ 0}`:
`iteratedDeriv p A.resolvent z = (-1)^p * p! • R(z, A)^(p + 1)`. -/
theorem iteratedDeriv_resolvent [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (p : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    iteratedDeriv p A.resolvent z =
      ((-1 : ℂ) ^ p * (Nat.factorial p : ℂ)) • (A.resolvent z) ^ (p + 1) := by
  induction p generalizing z with
  | zero => simp
  | succ p ih =>
    have hev : iteratedDeriv p A.resolvent =ᶠ[𝓝 z]
        fun w ↦ ((-1 : ℂ) ^ p * (Nat.factorial p : ℂ)) • (A.resolvent w) ^ (p + 1) :=
      Filter.eventually_of_mem ((isOpen_ne.preimage Complex.continuous_im).mem_nhds hz)
        fun w hw ↦ ih hw
    rw [iteratedDeriv_succ, hev.deriv_eq,
      ((hasDerivAt_resolvent_pow hA (p + 1) hz).fun_const_smul
        ((-1 : ℂ) ^ p * (Nat.factorial p : ℂ))).deriv]
    rw [smul_neg, smul_smul, ← neg_smul]
    congr 1; rw [Nat.factorial_succ]; push_cast; ring

/-- Integrability of `z ↦ dbar f̃(z) • R(z, A)^(p + 1)` in `H →L[ℂ] H` when `p + 2 ≤ n` and
`ρ < 0`. -/
theorem integrable_dbarAlmostAnalyticExt_smul_resolvent_pow [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {f χ : ℝ → ℝ} {ρ : ℝ} {n p : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hρ : ρ < 0) (hχ : IsHelfferSjostrandCutoff χ)
    (hp : p + 2 ≤ n) :
    Integrable (fun z : ℂ ↦
      dbarAlmostAnalyticExt f χ (n - 1) z.re z.im • (A.resolvent z) ^ (p + 1)) := by
  have hmaj := integrable_dbarAlmostAnalyticExt_mul_abs_im_inv_pow hf hρ hχ hp
  have hm_cont : ContinuousOn
      (fun z : ℂ ↦ dbarAlmostAnalyticExt f χ (n - 1) z.re z.im • (A.resolvent z) ^ (p + 1))
      {z : ℂ | z.im ≠ 0} :=
    ((continuous_dbarAlmostAnalyticExt (hf.contDiff.of_le (by exact_mod_cast (by omega :
      (n - 1 + 1 : ℕ) ≤ n))) hχ).comp
        (Complex.continuous_re.prodMk Complex.continuous_im)).continuousOn.smul
      ((continuousOn_resolvent_im_ne_zero hA).pow (p + 1))
  have haes : AEStronglyMeasurable
      (fun z : ℂ ↦ dbarAlmostAnalyticExt f χ (n - 1) z.re z.im • (A.resolvent z) ^ (p + 1))
      volume := by
    rw [← Measure.restrict_eq_self_of_ae_mem (s := {z : ℂ | z.im ≠ 0}) (μ := volume) ae_im_ne_zero]
    exact hm_cont.aestronglyMeasurable (isOpen_ne.preimage Complex.continuous_im).measurableSet
  refine hmaj.mono' haes ?_
  filter_upwards [ae_im_ne_zero] with z hz
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((norm_pow_le' _ (Nat.succ_pos p)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (hA.norm_resolvent_le hz) (p + 1))) (norm_nonneg _)

/-- Helffer–Sjöstrand operator integral `-(π⁻¹ : ℂ) • ∫ z : ℂ, dbar f̃_q(z) • A.resolvent z`. -/
@[expose] def helfferSjostrandOp (A : H →ₗ.[ℂ] H) (f χ : ℝ → ℝ) (q : ℕ) : H →L[ℂ] H :=
  -(Real.pi⁻¹ : ℂ) • ∫ z : ℂ, dbarAlmostAnalyticExt f χ q z.re z.im • A.resolvent z

/-- Higher-order Helffer–Sjöstrand resolvent-power integral
`-(π⁻¹ : ℂ) • ∫ z : ℂ, dbar f̃_q(z) • (A.resolvent z) ^ (p + 1)`. -/
@[expose] def helfferSjostrandPowOp (A : H →ₗ.[ℂ] H) (f χ : ℝ → ℝ) (q p : ℕ) : H →L[ℂ] H :=
  -(Real.pi⁻¹ : ℂ) • ∫ z : ℂ, dbarAlmostAnalyticExt f χ q z.re z.im • (A.resolvent z) ^ (p + 1)

lemma helfferSjostrandOp_def (A : H →ₗ.[ℂ] H) (f χ : ℝ → ℝ) (q : ℕ) :
    helfferSjostrandOp A f χ q =
      -(Real.pi⁻¹ : ℂ) • ∫ z : ℂ, dbarAlmostAnalyticExt f χ q z.re z.im • A.resolvent z := rfl

lemma helfferSjostrandPowOp_def (A : H →ₗ.[ℂ] H) (f χ : ℝ → ℝ) (q p : ℕ) :
    helfferSjostrandPowOp A f χ q p =
      -(Real.pi⁻¹ : ℂ) •
        ∫ z : ℂ, dbarAlmostAnalyticExt f χ q z.re z.im • (A.resolvent z) ^ (p + 1) := rfl

@[simp]
lemma helfferSjostrandPowOp_zero (A : H →ₗ.[ℂ] H) (f χ : ℝ → ℝ) (q : ℕ) :
    helfferSjostrandPowOp A f χ q 0 = helfferSjostrandOp A f χ q := by
  simp [helfferSjostrandPowOp_def, helfferSjostrandOp_def]

variable [CompleteSpace H]

/-- **Higher-Order Operator Helffer–Sjöstrand Representation**: for any unbounded self-adjoint
operator `A`, `f ∈ S^{ρ, n}` with `ρ < 0`, admissible cutoff `χ`, and `p + 2 ≤ n`,
`helfferSjostrandPowOp A f χ (n - 1) p = (p!⁻¹ : ℂ) • (A.spectralPVM hA).integral f^(p)`. -/
theorem helfferSjostrandPowOp_eq_spectralPVM_iteratedDeriv {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {f χ : ℝ → ℝ} {ρ : ℝ} {n p : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hρ : ρ < 0) (hχ : IsHelfferSjostrandCutoff χ)
    (hp : p + 2 ≤ n) :
    helfferSjostrandPowOp A f χ (n - 1) p =
      ((Nat.factorial p : ℝ)⁻¹ : ℂ) •
        (A.spectralPVM hA).integral (hf.toBoundedBorelFunction hρ.le (by omega : p ≤ n)) := by
  refine ContinuousLinearMap.eq_of_diagonal _ _ fun v ↦ ?_
  have hint_op := integrable_dbarAlmostAnalyticExt_smul_resolvent_pow hA hf hρ hχ hp
  have hdiag_lhs : ⟪v, helfferSjostrandPowOp A f χ (n - 1) p v⟫_ℂ =
      -(Real.pi⁻¹ : ℂ) * ∫ z : ℂ,
        dbarAlmostAnalyticExt f χ (n - 1) z.re z.im *
          ⟪v, ((A.resolvent z) ^ (p + 1)) v⟫_ℂ := by
    rw [helfferSjostrandPowOp_def, _root_.smul_apply, inner_smul_right,
      ContinuousLinearMap.integral_apply hint_op v, ← innerSL_apply_apply ℂ v,
      ← (innerSL ℂ v).integral_comp_comm (hint_op.apply_continuousLinearMap _)]
    congr 1; refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp [innerSL_apply_apply]
  let P := A.spectralPVM hA
  have hdiag_res : ∀ z : ℂ, z.im ≠ 0 →
      ⟪v, ((A.resolvent z) ^ (p + 1)) v⟫_ℂ =
        ∫ r : ℝ, (z - (r : ℂ))⁻¹ ^ (p + 1) ∂(P.diag v) := fun z hz ↦ by
    have hpow : (A.resolvent z) ^ (p + 1) = P.integral ((resolventSymbol z hz) ^ (p + 1)) := by
      rw [map_pow, spectralPVM_resolvent hA hz]
    rw [hpow, ← P.integral_diag_eq_inner_integral]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    simp [resolventSymbol_apply]
  let F : ℂ × ℝ → ℂ := fun q ↦
    dbarAlmostAnalyticExt f χ (n - 1) q.1.re q.1.im * (q.1 - (q.2 : ℂ))⁻¹ ^ (p + 1)
  have hF_int : Integrable F (volume.prod (P.diag v)) := by
    have hmaj_prod := (integrable_dbarAlmostAnalyticExt_mul_abs_im_inv_pow hf hρ hχ hp).mul_prod
      (integrable_const (1 : ℝ) (μ := P.diag v))
    have hae_im : ∀ᵐ q : ℂ × ℝ ∂(volume.prod (P.diag v)), q ∈ {q : ℂ × ℝ | q.1.im ≠ 0} :=
      Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually ae_im_ne_zero
    have hcont_F : ContinuousOn F {q : ℂ × ℝ | q.1.im ≠ 0} :=
      (((continuous_dbarAlmostAnalyticExt (hf.contDiff.of_le (by exact_mod_cast (by omega :
        (n - 1 + 1 : ℕ) ≤ n))) hχ).comp
          ((Complex.continuous_re.comp continuous_fst).prodMk
            (Complex.continuous_im.comp continuous_fst))).continuousOn).mul
        (((continuous_fst.sub (Complex.continuous_ofReal.comp continuous_snd)).continuousOn.inv₀
          fun q (hq : q.1.im ≠ 0) h0 ↦ hq (by simpa using congrArg Complex.im h0)).pow (p + 1))
    have haes : AEStronglyMeasurable F (volume.prod (P.diag v)) := by
      rw [← Measure.restrict_eq_self_of_ae_mem hae_im]
      exact hcont_F.aestronglyMeasurable
        (isOpen_ne.preimage (Complex.continuous_im.comp continuous_fst)).measurableSet
    refine hmaj_prod.mono' haes ?_
    filter_upwards [hae_im] with q hq
    change q.1.im ≠ 0 at hq
    rw [mul_one, norm_mul, norm_pow, norm_inv]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have him : |q.1.im| ≤ ‖q.1 - (q.2 : ℂ)‖ := by
      simpa using Complex.abs_im_le_norm (q.1 - (q.2 : ℂ))
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (abs_pos.mpr hq) him) (p + 1)
  have hae_z : ∀ᵐ z : ℂ ∂volume,
      dbarAlmostAnalyticExt f χ (n - 1) z.re z.im * ⟪v, ((A.resolvent z) ^ (p + 1)) v⟫_ℂ =
        ∫ r : ℝ, F (z, r) ∂(P.diag v) := by
    filter_upwards [ae_im_ne_zero] with z hz
    rw [hdiag_res z hz, ← integral_const_mul]
  rw [hdiag_lhs, integral_congr_ae hae_z, integral_integral_swap hF_int, ← integral_const_mul]
  calc ∫ r : ℝ, (-(Real.pi⁻¹ : ℂ) * ∫ z : ℂ, F (z, r)) ∂(P.diag v)
      = ∫ r : ℝ, ((Nat.factorial p : ℝ)⁻¹ : ℂ) *
          (hf.toBoundedBorelFunction hρ.le (by omega : p ≤ n) r) ∂(P.diag v) := by
          congr 1; ext r; simpa [F] using helfferSjostrand_scalar_iteratedDeriv hf hρ hχ hp r
    _ = ((Nat.factorial p : ℝ)⁻¹ : ℂ) *
          ∫ r : ℝ, hf.toBoundedBorelFunction hρ.le (by omega : p ≤ n) r ∂(P.diag v) :=
          integral_const_mul _ _
    _ = ⟪v, (((Nat.factorial p : ℝ)⁻¹ : ℂ) •
          P.integral (hf.toBoundedBorelFunction hρ.le (by omega : p ≤ n))) v⟫_ℂ := by
          rw [_root_.smul_apply, inner_smul_right, P.integral_diag_eq_inner_integral]

/-- **Operator Helffer–Sjöstrand Representation Theorem (`p = 0`)**:
`helfferSjostrandOp A f χ (n - 1) = (A.spectralPVM hA).integral f`. -/
theorem helfferSjostrandOp_eq_spectralPVM {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f χ : ℝ → ℝ} {ρ : ℝ} {n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hρ : ρ < 0) (hn : 2 ≤ n)
    (hχ : IsHelfferSjostrandCutoff χ) :
    helfferSjostrandOp A f χ (n - 1) =
      (A.spectralPVM hA).integral (hf.toBoundedBorelFunction hρ.le (Nat.zero_le n)) := by
  simpa using helfferSjostrandPowOp_eq_spectralPVM_iteratedDeriv hA hf hρ hχ (p := 0) hn

/-- **Unbounded Borel Calculus Match**: as a `LinearPMap`, `helfferSjostrandOp A f χ (n - 1)`
agrees with `A.borelFunc hA f`. -/
theorem helfferSjostrandOp_toPMap_eq_borelFunc {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f χ : ℝ → ℝ} {ρ : ℝ} {n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hρ : ρ < 0) (hn : 2 ≤ n)
    (hχ : IsHelfferSjostrandCutoff χ) :
    (helfferSjostrandOp A f χ (n - 1)).toLinearMap.toPMap ⊤ =
      A.borelFunc hA f hf.measurable := by
  obtain ⟨M, hM0, hM⟩ := hf.exists_bound_iteratedDeriv hρ.le (Nat.zero_le n)
  rw [helfferSjostrandOp_eq_spectralPVM hA hf hρ hn hχ,
    borelFunc_eq_integral_of_bdd hA hf.measurable hM0 (by simpa using hM)]
  have hsym : hf.toBoundedBorelFunction hρ.le (Nat.zero_le n) =
      BoundedBorelFunction.ofFunction (fun r : ℝ ↦ (f r : ℂ))
        (Complex.continuous_ofReal.measurable.comp hf.measurable)
        ⟨M, hM0, by simpa using hM⟩ := by
    ext r; simp
  rw [hsym]

/-- **Derivative-Resolvent Formula**: integrating `dbar f̃(z)` against
`iteratedDeriv p A.resolvent z` recovers `(-1)^p • f^(p)(A)`. -/
theorem helfferSjostrand_iteratedDeriv_resolvent_eq_spectralPVM {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {f χ : ℝ → ℝ} {ρ : ℝ} {n p : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hρ : ρ < 0) (hχ : IsHelfferSjostrandCutoff χ)
    (hp : p + 2 ≤ n) :
    -(Real.pi⁻¹ : ℂ) •
        ∫ z : ℂ, dbarAlmostAnalyticExt f χ (n - 1) z.re z.im • iteratedDeriv p A.resolvent z =
      (-1 : ℂ) ^ p •
        (A.spectralPVM hA).integral (hf.toBoundedBorelFunction hρ.le (by omega : p ≤ n)) := by
  have hae : (fun z : ℂ ↦
      dbarAlmostAnalyticExt f χ (n - 1) z.re z.im • iteratedDeriv p A.resolvent z) =ᵐ[volume]
      fun z : ℂ ↦ ((-1 : ℂ) ^ p * (Nat.factorial p : ℂ)) •
        (dbarAlmostAnalyticExt f χ (n - 1) z.re z.im • (A.resolvent z) ^ (p + 1)) := by
    filter_upwards [ae_im_ne_zero] with z hz
    rw [iteratedDeriv_resolvent hA p hz, smul_comm]
  rw [integral_congr_ae hae, integral_smul, smul_comm,
    ← helfferSjostrandPowOp_def A f χ (n - 1) p,
    helfferSjostrandPowOp_eq_spectralPVM_iteratedDeriv hA hf hρ hχ hp]
  simp only [smul_smul]; congr 1
  have hfac : (Nat.factorial p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  push_cast; field_simp [hfac]

/-- Cutoff independence of `helfferSjostrandOp`. -/
theorem helfferSjostrandOp_eq_of_cutoff {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f χ₁ χ₂ : ℝ → ℝ} {ρ : ℝ} {n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hρ : ρ < 0) (hn : 2 ≤ n)
    (hχ₁ : IsHelfferSjostrandCutoff χ₁) (hχ₂ : IsHelfferSjostrandCutoff χ₂) :
    helfferSjostrandOp A f χ₁ (n - 1) = helfferSjostrandOp A f χ₂ (n - 1) := by
  rw [helfferSjostrandOp_eq_spectralPVM hA hf hρ hn hχ₁,
    helfferSjostrandOp_eq_spectralPVM hA hf hρ hn hχ₂]

/-- Multiplicativity of the Helffer–Sjöstrand functional calculus on `S^{ρ₁, n} × S^{ρ₂, n}`. -/
theorem helfferSjostrandOp_mul {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f g χ : ℝ → ℝ} {ρ₁ ρ₂ : ℝ} {n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ₁ n) (hg : IsHelfferSjostrandSymbol g ρ₂ n)
    (hρ₁ : ρ₁ < 0) (hρ₂ : ρ₂ < 0) (hn : 2 ≤ n) (hχ : IsHelfferSjostrandCutoff χ) :
    helfferSjostrandOp A (fun x ↦ f x * g x) χ (n - 1) =
      helfferSjostrandOp A f χ (n - 1) * helfferSjostrandOp A g χ (n - 1) := by
  have hfg := hf.mul hg
  rw [helfferSjostrandOp_eq_spectralPVM hA hfg (add_neg hρ₁ hρ₂) hn hχ,
    helfferSjostrandOp_eq_spectralPVM hA hf hρ₁ hn hχ,
    helfferSjostrandOp_eq_spectralPVM hA hg hρ₂ hn hχ, ← map_mul]
  congr 1; ext r; simp

/-- Self-adjointness of `helfferSjostrandPowOp A f χ (n - 1) p` for real symbols `f`. -/
theorem isSelfAdjoint_helfferSjostrandPowOp {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f χ : ℝ → ℝ} {ρ : ℝ} {n p : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hρ : ρ < 0) (hχ : IsHelfferSjostrandCutoff χ)
    (hp : p + 2 ≤ n) :
    IsSelfAdjoint (helfferSjostrandPowOp A f χ (n - 1) p) := by
  rw [helfferSjostrandPowOp_eq_spectralPVM_iteratedDeriv hA hf hρ hχ hp,
    ContinuousLinearMap.isSelfAdjoint_iff', ← ContinuousLinearMap.star_eq_adjoint, star_smul,
    ← map_star]
  congr 1
  · simp
  · congr 1; ext r; simp

/-- Self-adjointness of `helfferSjostrandOp A f χ (n - 1)` for real symbols `f`. -/
theorem isSelfAdjoint_helfferSjostrandOp {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f χ : ℝ → ℝ} {ρ : ℝ} {n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hρ : ρ < 0) (hn : 2 ≤ n)
    (hχ : IsHelfferSjostrandCutoff χ) :
    IsSelfAdjoint (helfferSjostrandOp A f χ (n - 1)) := by
  simpa using isSelfAdjoint_helfferSjostrandPowOp hA hf hρ hχ (p := 0) hn

/-- Operator-norm bound `‖helfferSjostrandOp A f χ (n - 1)‖ ≤ M` whenever `|f| ≤ M`. -/
theorem norm_helfferSjostrandOp_le {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f χ : ℝ → ℝ} {ρ M : ℝ} {n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hρ : ρ < 0) (hn : 2 ≤ n)
    (hχ : IsHelfferSjostrandCutoff χ) (hM0 : 0 ≤ M) (hM : ∀ r : ℝ, |f r| ≤ M) :
    ‖helfferSjostrandOp A f χ (n - 1)‖ ≤ M := by
  rw [helfferSjostrandOp_eq_spectralPVM hA hf hρ hn hχ]
  exact (A.spectralPVM hA).norm_integral_le hM0 fun r ↦ by simpa [Complex.norm_real] using hM r

/-- Action of `helfferSjostrandPowOp` on any eigenvector `A x = c • x` (`c : ℝ`). -/
theorem helfferSjostrandPowOp_apply_of_apply_eq_smul {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {f χ : ℝ → ℝ} {ρ : ℝ} {n p : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hρ : ρ < 0) (hχ : IsHelfferSjostrandCutoff χ)
    (hp : p + 2 ≤ n) {c : ℝ} (x : A.domain) (hx : A x = (c : ℂ) • (x : H)) :
    helfferSjostrandPowOp A f χ (n - 1) p (x : H) =
      (((Nat.factorial p : ℝ)⁻¹ * iteratedDeriv p f c : ℝ) : ℂ) • (x : H) := by
  have hint_op := integrable_dbarAlmostAnalyticExt_smul_resolvent_pow hA hf hρ hχ hp
  rw [helfferSjostrandPowOp_def, _root_.smul_apply,
    ContinuousLinearMap.integral_apply hint_op (x : H)]
  have hae : (fun z : ℂ ↦ (dbarAlmostAnalyticExt f χ (n - 1) z.re z.im •
      ((A.resolvent z) ^ (p + 1))) (x : H)) =ᵐ[volume]
      fun z : ℂ ↦ (dbarAlmostAnalyticExt f χ (n - 1) z.re z.im *
        (z - (c : ℂ))⁻¹ ^ (p + 1)) • (x : H) := by
    filter_upwards [ae_im_ne_zero] with z hz
    have hpow : ∀ k : ℕ, ((A.resolvent z) ^ k) (x : H) = (z - (c : ℂ))⁻¹ ^ k • (x : H) := by
      intro k; induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ', mul_apply_eq_comp, ihk, ContinuousLinearMap.map_smul,
          resolvent_apply_of_apply_eq_smul (hA.mem_resolventSet_of_im_ne_zero hz) x hx,
          smul_smul, mul_comm, ← pow_succ']
    rw [_root_.smul_apply, hpow (p + 1), smul_smul]
  rw [integral_congr_ae hae, integral_smul_const, smul_smul,
    helfferSjostrand_scalar_iteratedDeriv hf hρ hχ hp c]
  push_cast; rfl

end OperatorRepresentation

end PaperLib.LinearPMap

end
