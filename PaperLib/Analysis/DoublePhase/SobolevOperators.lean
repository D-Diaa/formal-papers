/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.DoublePhase.PowerFunctional
public import PaperLib.Analysis.DoublePhase.SobolevEmbeddings

import PaperLib.Analysis.DoublePhase.WeakDirectMethod
import PaperLib.Analysis.Sobolev.RobinEigenvalue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Double-Phase Variational Operators, $(S_+)$ Property, and Stampacchia Lattice Calculus

Under standard Lean axioms, this module develops the $C^1$ variational operators, $(S_+)$
convergence property, and Stampacchia truncation calculus on the Musielak--Orlicz double-phase
Sobolev space `DoublePhase.DoublePhaseW1H Ω p q a`:

1. **$L^r$ dual operator bound and oddness** (`DoublePhase.norm_lpNormRpowDeriv_le`,
   `DoublePhase.lpNormRpowDeriv_neg`).
2. **Value functional and dual operator** (`valPhi`, `valDualOperator`): convexity,
   decomposition into $L^p(\Omega)$ and weighted $L^q(a\,\mathrm{d}x)$ norm-power functionals,
   $C^1$ Fréchet differentiability, and modular--norm coercivity relations.
3. **Gradient $(p, q)$-Laplace operator and $(S_+)$ property** (`doublePhaseOperator`): $C^1$
   Fréchet derivative of `gradPhi`, monotonicity, unconditional gradient strong convergence under
   weak convergence and nonpositive $(S_+)$ `limsup`, and full `DoublePhaseW1H` $(S_+)$ convergence
   on bounded Lipschitz domains.
4. **Stampacchia lattice operations and boundary trace commutation** (`posPartAbove`, `posPart`,
   `negPart`, `abs`): a.e. value and weak-gradient formulas, zero/sign characterizations, Euclidean
   frontier trace compatibility, variational pairing identities against `-u⁻` and `(u - k)^+`, and
   a concrete realization on $B(0, 1) \subset \mathbb{R}^3$.

## Main declarations

* `DoublePhase.norm_lpNormRpowDeriv_le`, `DoublePhase.lpNormRpowDeriv_neg`
* `DoublePhase.DoublePhaseW1H.valPhi`, `DoublePhase.DoublePhaseW1H.valDualOperator`,
  `DoublePhase.DoublePhaseW1H.hasFDerivAt_valPhi`, `DoublePhase.DoublePhaseW1H.contDiff_valPhi`
* In `DoublePhase.DoublePhaseW1H`: `doublePhaseOperator`, `hasFDerivAt_gradPhi`,
  `contDiff_gradPhi`,
  `tendsto_grad_of_tendsto_toWeakSpace_of_limsup_doublePhaseOperator_sub_nonpos`,
  `tendsto_of_tendsto_toWeakSpace_of_limsup_doublePhaseOperator_sub_nonpos`
* `DoublePhase.DoublePhaseW1H.posPartAbove`, `DoublePhase.DoublePhaseW1H.posPart`,
  `DoublePhase.DoublePhaseW1H.negPart`, `DoublePhase.DoublePhaseW1H.abs`,
  `DoublePhase.DoublePhaseW1H.boundaryTraceCLM_posPartAbove_ae`,
  `DoublePhase.DoublePhaseW1H.doublePhaseOperator_neg_negPart`,
  `DoublePhase.DoublePhaseW1H.doublePhaseOperator_posPartAbove`,
  `DoublePhase.DoublePhaseW1H.norm_rpow_le_lpNormRpowDeriv_val_posPartAbove`,
  `DoublePhase.DoublePhaseW1H.doublePhaseOperators_unitBall_three`
-/

public section
noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace DoublePhase

private lemma real_inner_eq_mul (s t : ℝ) : ⟪s, t⟫ = t * s := rfl

/-! ### 1. Dual norm bound and oddness for `lpNormRpowDeriv` -/

section LpDerivHelpers

private lemma integral_norm_rpow_eq {E α : Type*} [NormedAddCommGroup E] [MeasurableSpace α]
    (μ : Measure α) {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)] (v : Lp E (ENNReal.ofReal r) μ) :
    ∫ x, ‖(v : α → E) x‖ ^ r ∂μ = ‖v‖ ^ r := by
  have hr0 : 0 < r := zero_lt_one.trans_le (ENNReal.one_le_ofReal.mp Fact.out)
  have h := lpNormRpowFunctional_eq_norm_rpow E μ r v
  rw [lpNormRpowFunctional_apply] at h
  exact mul_left_cancel₀ (one_div_ne_zero hr0.ne') h

private lemma integrable_rpowVec_inner_lp {E α : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace α] (μ : Measure α) {r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)] (hr : 1 < r) (u v : Lp E (ENNReal.ofReal r) μ) :
    Integrable (fun x ↦ ⟪rpowVec r ((u : α → E) x), (v : α → E) x⟫) μ ∧
      |∫ x, ⟪rpowVec r ((u : α → E) x), (v : α → E) x⟫ ∂μ| ≤ ‖u‖ ^ (r - 1) * ‖v‖ := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  set r' : ℝ := r / (r - 1)
  have hconj : r'.HolderConjugate r := Real.holderConjugate_iff.mpr
    ⟨(one_lt_div hr1).mpr (by linarith), by dsimp only [r']; field_simp [hr0.ne', hr1.ne']; ring⟩
  let f : α → ℝ := fun x ↦ ‖rpowVec r ((u : α → E) x)‖
  let g : α → ℝ := fun x ↦ ‖(v : α → E) x‖
  have hf_eq : ∀ x, |f x| ^ r' = ‖(u : α → E) x‖ ^ r := fun x ↦ by
    dsimp only [f, r']
    rw [abs_of_nonneg (norm_nonneg _), norm_rpowVec hr, ← Real.rpow_mul (norm_nonneg _),
      mul_div_cancel₀ _ hr1.ne']
  have hvec_m := (continuous_rpowVec hr).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  have hf_mem : MemLp f (ENNReal.ofReal r') μ := by
    refine memLp_iff.mpr ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr hconj.pos).ne' ENNReal.ofReal_ne_top hvec_m.norm).mpr ?_)
    have heq : (fun x ↦ ‖f x‖ₑ ^ (ENNReal.ofReal r').toReal) =
        fun x ↦ ‖(u : α → E) x‖ₑ ^ (ENNReal.ofReal r).toReal := by
      ext x
      rw [ENNReal.toReal_ofReal hconj.pos.le, ENNReal.toReal_ofReal hr0.le, ← ofReal_norm,
        ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hconj.pos.le,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le, Real.norm_eq_abs, hf_eq]
    rw [heq]
    exact (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable u)).mp
      (Lp.memLp u).eLpNorm_lt_top
  have hg_mem : MemLp g (ENNReal.ofReal r) μ := (Lp.memLp v).norm
  have hfg_int : Integrable (fun x ↦ f x * g x) μ := by
    let _ : ENNReal.HolderTriple (ENNReal.ofReal r') (ENNReal.ofReal r) 1 := hconj.ennrealOfReal
    exact hf_mem.integrable_mul hg_mem
  have hpt : ∀ x, ‖⟪rpowVec r ((u : α → E) x), (v : α → E) x⟫‖ ≤ f x * g x := fun x ↦ by
    rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
  have hint := hfg_int.mono' (hvec_m.inner (Lp.aestronglyMeasurable v)) (.of_forall hpt)
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun _ ↦ norm_nonneg _) hf_mem hg_mem
  have hf_int : (∫ x, f x ^ r' ∂μ) ^ (1 / r') = ‖u‖ ^ (r - 1) := by
    have heq : (fun x ↦ f x ^ r') = fun x ↦ ‖(u : α → E) x‖ ^ r := by
      ext x; simpa [f, abs_of_nonneg (norm_nonneg _)] using hf_eq x
    rw [heq, integral_norm_rpow_eq μ u, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; dsimp only [r']; field_simp [hr0.ne', hr1.ne']
  have hg_int : (∫ x, g x ^ r ∂μ) ^ (1 / r) = ‖v‖ := by
    dsimp only [g]
    rw [integral_norm_rpow_eq μ v, ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel hr0.ne', Real.rpow_one]
  rw [hf_int, hg_int] at hhold
  exact ⟨hint, (abs_integral_le_integral_abs.trans
    (integral_mono hint.abs hfg_int fun x ↦ by simpa [Real.norm_eq_abs] using hpt x)).trans hhold⟩

/-- Operator-norm bound `‖lpNormRpowDeriv E μ r u‖ ≤ ‖u‖ ^ (r - 1)` for `1 < r`. -/
theorem norm_lpNormRpowDeriv_le {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace α] (μ : Measure α) {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    (hr : 1 < r) (u : Lp E (ENNReal.ofReal r) μ) :
    ‖lpNormRpowDeriv E μ r u‖ ≤ ‖u‖ ^ (r - 1) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
    rw [lpNormRpowDeriv_apply μ hr, Real.norm_eq_abs]
    exact (integrable_rpowVec_inner_lp μ hr u v).2

/-- Oddness `lpNormRpowDeriv E μ r (-u) = -lpNormRpowDeriv E μ r u` for `1 < r`. -/
@[simp] theorem lpNormRpowDeriv_neg {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace α] (μ : Measure α) {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    (hr : 1 < r) (u : Lp E (ENNReal.ofReal r) μ) :
    lpNormRpowDeriv E μ r (-u) = -lpNormRpowDeriv E μ r u := by
  ext v
  rw [neg_apply, lpNormRpowDeriv_apply μ hr, lpNormRpowDeriv_apply μ hr, ← integral_neg]
  refine integral_congr_ae ((Lp.coeFn_neg u).mono fun x hx ↦ ?_)
  dsimp only [Pi.neg_apply] at hx ⊢
  rw [hx, rpowVec_neg, inner_neg_left]

end LpDerivHelpers

namespace DoublePhaseW1H

/-! ### 2. Value normalized potential `valPhi` and dual operator `valDualOperator` -/

section ValueOperator

variable {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p q : ℝ}
  {a : EuclideanSpace ℝ (Fin N) → ℝ}
  [h : IsDoublePhase (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a]

/-- Normalized function-value double-phase functional
`φ_H(u) = (1 / p) ∫_Ω |u|^p dx + (1 / q) ∫_Ω a(x) |u|^q dx`. -/
def valPhi (u : DoublePhaseW1H Ω p q a) : ℝ :=
  (1 / p) * ∫ x, |u.val x| ^ p ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) +
    (1 / q) * ∫ x, a x * |u.val x| ^ q ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))

theorem valPhi_def (u : DoublePhaseW1H Ω p q a) :
    valPhi u =
      (1 / p) * ∫ x, |u.val x| ^ p ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) +
        (1 / q) * ∫ x, a x * |u.val x| ^ q
          ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by rfl

@[grind =] theorem valPhi_apply (u : DoublePhaseW1H Ω p q a) :
    valPhi u =
      (1 / p) * ∫ x, |u.val x| ^ p ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) +
        (1 / q) * ∫ x, a x * |u.val x| ^ q
          ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by rfl

theorem valPhi_eq_integral (u : DoublePhaseW1H Ω p q a) :
    valPhi u = ∫ x, (|u.val x| ^ p / p + a x * |u.val x| ^ q / q)
      ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  have hint := integrable_parts_of_mem (DoublePhaseLp.memDoublePhaseLp u.val)
  simp only [Real.norm_eq_abs] at hint
  rw [valPhi_apply, integral_add (hint.1.div_const p) (hint.2.div_const q),
    integral_div, integral_div]
  ring

theorem valPhi_nonneg (u : DoublePhaseW1H Ω p q a) : 0 ≤ valPhi u := by
  have hp0 : 0 ≤ 1 / p := div_nonneg zero_le_one h.p_pos.le
  have hq0 : 0 ≤ 1 / q := div_nonneg zero_le_one h.q_pos.le
  have h1 : 0 ≤ ∫ x, |u.val x| ^ p ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    integral_nonneg fun _ ↦ by positivity
  have h2 : 0 ≤ ∫ x, a x * |u.val x| ^ q
      ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    integral_nonneg_of_ae (h.weight_nonneg_ae.mono fun _ hx ↦ mul_nonneg hx (by positivity))
  exact add_nonneg (mul_nonneg hp0 h1) (mul_nonneg hq0 h2)

@[simp] theorem valPhi_zero : valPhi (0 : DoublePhaseW1H Ω p q a) = 0 := by
  have hae1 : (fun x ↦ |((0 : DoublePhaseW1H Ω p q a).val :
      EuclideanSpace ℝ (Fin N) → ℝ) x| ^ p)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] fun _ ↦ 0 :=
    DoublePhaseLp.coeFn_zero.mono fun _ hx ↦ by
      dsimp only [Pi.zero_apply] at hx ⊢
      rw [val_zero, hx, abs_zero, Real.zero_rpow h.p_pos.ne']
  have hae2 : (fun x ↦ a x * |((0 : DoublePhaseW1H Ω p q a).val :
      EuclideanSpace ℝ (Fin N) → ℝ) x| ^ q)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] fun _ ↦ 0 :=
    DoublePhaseLp.coeFn_zero.mono fun _ hx ↦ by
      dsimp only [Pi.zero_apply] at hx ⊢
      rw [val_zero, hx, abs_zero, Real.zero_rpow h.q_pos.ne', mul_zero]
  rw [valPhi_apply, integral_congr_ae hae1, integral_congr_ae hae2, integral_zero,
    mul_zero, mul_zero, add_zero]

@[simp] theorem valPhi_neg (u : DoublePhaseW1H Ω p q a) : valPhi (-u) = valPhi u := by
  have hae1 : (fun x ↦ |((-u).val : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ p)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] fun x ↦ |u.val x| ^ p :=
    (val_neg u ▸ DoublePhaseLp.coeFn_neg u.val).mono fun _ hx ↦ by
      dsimp only [Pi.neg_apply] at hx ⊢; rw [hx, abs_neg]
  have hae2 : (fun x ↦ a x * |((-u).val : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ q)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] fun x ↦ a x * |u.val x| ^ q :=
    (val_neg u ▸ DoublePhaseLp.coeFn_neg u.val).mono fun _ hx ↦ by
      dsimp only [Pi.neg_apply] at hx ⊢; rw [hx, abs_neg]
  rw [valPhi_apply, valPhi_apply, integral_congr_ae hae1, integral_congr_ae hae2]

theorem valModular_div_q_le_valPhi (u : DoublePhaseW1H Ω p q a) :
    valModular u / q ≤ valPhi u := by
  set ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  set I₁ := ∫ x, |u.val x| ^ p ∂ν
  set I₂ := ∫ x, a x * |u.val x| ^ q ∂ν
  have h1 : 0 ≤ I₁ := integral_nonneg fun _ ↦ by positivity
  have hdiv : 1 / q ≤ 1 / p := one_div_le_one_div_of_le h.p_pos h.p_le_q
  rw [valModular_apply, DoublePhaseLp.lpModular_eq_add_parts, valPhi_apply]
  simp only [Real.norm_eq_abs]
  calc (I₁ + I₂) / q = (1 / q) * I₁ + (1 / q) * I₂ := by ring
    _ ≤ (1 / p) * I₁ + (1 / q) * I₂ :=
        add_le_add (mul_le_mul_of_nonneg_right hdiv h1) le_rfl

theorem valPhi_le_valModular_div_p (u : DoublePhaseW1H Ω p q a) :
    valPhi u ≤ valModular u / p := by
  set ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  set I₁ := ∫ x, |u.val x| ^ p ∂ν
  set I₂ := ∫ x, a x * |u.val x| ^ q ∂ν
  have h2 : 0 ≤ I₂ :=
    integral_nonneg_of_ae (h.weight_nonneg_ae.mono fun _ hx ↦ mul_nonneg hx (by positivity))
  have hdiv : 1 / q ≤ 1 / p := one_div_le_one_div_of_le h.p_pos h.p_le_q
  rw [valModular_apply, DoublePhaseLp.lpModular_eq_add_parts, valPhi_apply]
  simp only [Real.norm_eq_abs]
  calc (1 / p) * I₁ + (1 / q) * I₂ ≤ (1 / p) * I₁ + (1 / p) * I₂ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hdiv h2)
    _ = (I₁ + I₂) / p := by ring

theorem valPhi_le_valModular (u : DoublePhaseW1H Ω p q a) : valPhi u ≤ valModular u :=
  (valPhi_le_valModular_div_p u).trans (div_le_self (valModular_nonneg u) h.one_lt_p.le)

@[simp] theorem valPhi_eq_zero_iff {u : DoublePhaseW1H Ω p q a} :
    valPhi u = 0 ↔ u.val = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hv ↦ by
    have h0 : valModular u = 0 := by rw [valModular_apply, hv, DoublePhaseLp.lpModular_zero]
    linarith [valPhi_nonneg u, valPhi_le_valModular u]⟩
  have hm0 : valModular u = 0 := by
    have h1 := valModular_div_q_le_valPhi u
    have h2 : valModular u / q ≤ 0 := h1.trans h0.le
    have h3 : 0 ≤ valModular u := valModular_nonneg u
    have hq : 0 < q := h.q_pos
    nlinarith [(div_le_iff₀ hq).mp h2]
  rwa [valModular_apply, DoublePhaseLp.lpModular_eq_zero_iff] at hm0

/-- Decomposition of `valPhi` as the sum of the $L^p(\Omega)$ and weighted $L^q(a\,\mathrm{d}x)$
norm-power functionals. -/
theorem valPhi_eq_add_lpNormRpowFunctional [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (u : DoublePhaseW1H Ω p q a) :
    valPhi u =
      lpNormRpowFunctional ℝ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p
        (toValLpCLM u) +
      lpNormRpowFunctional ℝ
        (weightedMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) a) q
        (toValWeightedLpCLM u) := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  rw [valPhi_apply, lpNormRpowFunctional_apply, lpNormRpowFunctional_apply]
  have h1 : ∫ x, ‖(toValLpCLM u : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ^ p ∂ν =
      ∫ x, |u.val x| ^ p ∂ν :=
    integral_congr_ae ((coeFn_toValLpCLM u).mono fun _ hx ↦ by
      dsimp only; simp only [hx, Real.norm_eq_abs])
  have h2_ae : (fun x ↦ ‖(toValWeightedLpCLM u : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ^ q)
      =ᵐ[weightedMeasure ν a] fun x ↦ |u.val x| ^ q :=
    (coeFn_toValWeightedLpCLM u).mono fun _ hx ↦ by dsimp only; rw [hx, Real.norm_eq_abs]
  have h2 : ∫ x, ‖(toValWeightedLpCLM u : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ^ q
        ∂(weightedMeasure ν a) =
      ∫ x, a x * |u.val x| ^ q ∂ν := by
    rw [integral_congr_ae h2_ae,
      integral_weightedMeasure h.aemeasurable_weight h.weight_nonneg_ae]
    exact integral_congr_ae (.of_forall fun _ ↦ smul_eq_mul _ _)
  rw [h1, h2]

/-- Convexity of `valPhi` on `DoublePhaseW1H Ω p q a`. -/
theorem convexOn_valPhi : ConvexOn ℝ univ (valPhi (Ω := Ω) (p := p) (q := q) (a := a)) := by
  let _hfp : Fact (1 ≤ ENNReal.ofReal p) := h.fact_one_le_ofReal_p
  let _hfq : Fact (1 ≤ ENNReal.ofReal q) := h.fact_one_le_ofReal_q
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have h1 : ConvexOn ℝ univ (fun u : DoublePhaseW1H Ω p q a ↦
      lpNormRpowFunctional ℝ ν p (toValLpCLM u)) :=
    (convexOn_lpNormRpowFunctional ℝ ν p).comp_linearMap toValLpCLM.toLinearMap
  have h2 : ConvexOn ℝ univ (fun u : DoublePhaseW1H Ω p q a ↦
      lpNormRpowFunctional ℝ (weightedMeasure ν a) q (toValWeightedLpCLM u)) :=
    (convexOn_lpNormRpowFunctional ℝ (weightedMeasure ν a) q).comp_linearMap
      toValWeightedLpCLM.toLinearMap
  convert h1.add h2 using 1
  exact funext valPhi_eq_add_lpNormRpowFunctional

/-- Dual pairing operator for the lower-order value terms:
`φ ↦ ∫_Ω (|u|^{p-2} u + a(x) |u|^{q-2} u) φ dx`. -/
def valDualOperator (u : DoublePhaseW1H Ω p q a) : StrongDual ℝ (DoublePhaseW1H Ω p q a) :=
  (DoublePhaseLp.dualPairingCLM u.val).comp valCLM

theorem valDualOperator_def (u : DoublePhaseW1H Ω p q a) :
    valDualOperator u = (DoublePhaseLp.dualPairingCLM u.val).comp valCLM := by rfl

@[grind =] theorem valDualOperator_apply (u v : DoublePhaseW1H Ω p q a) :
    valDualOperator u v =
      ∫ x, (|u.val x| ^ (p - 2) * u.val x + a x * |u.val x| ^ (q - 2) * u.val x) * v.val x
        ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  rw [valDualOperator_def, ContinuousLinearMap.comp_apply, valCLM_apply,
    DoublePhaseLp.dualPairingCLM_apply]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, real_inner_eq_mul]; ring

@[simp] theorem valDualOperator_zero :
    valDualOperator (0 : DoublePhaseW1H Ω p q a) = 0 := by
  ext v
  rw [valDualOperator_apply, zero_apply]
  have h0 : (0 : DoublePhaseW1H Ω p q a).val = 0 := val_zero
  have hz : ((0 : DoublePhaseLp ℝ
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a) :
      EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] 0 :=
    DoublePhaseLp.coeFn_zero
  refine integral_eq_zero_of_ae (hz.mono fun x hx ↦ ?_)
  dsimp only [Pi.zero_apply] at hx ⊢
  rw [h0, hx, mul_zero, mul_zero, add_zero, zero_mul]

@[simp] theorem valDualOperator_neg (u : DoublePhaseW1H Ω p q a) :
    valDualOperator (-u) = -valDualOperator u := by
  ext v
  rw [valDualOperator_apply, neg_apply, valDualOperator_apply, ← integral_neg]
  refine integral_congr_ae ((val_neg u ▸ DoublePhaseLp.coeFn_neg u.val).mono fun x hx ↦ ?_)
  dsimp only [Pi.neg_apply] at hx ⊢
  rw [hx, abs_neg]; ring

theorem valDualOperator_apply_self (u : DoublePhaseW1H Ω p q a) :
    valDualOperator u u = valModular u := by
  rw [valDualOperator_apply, valModular_apply, DoublePhaseLp.lpModular_def,
    DoublePhase.modular_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hp := inner_rpowVec_self (E := ℝ) h.one_lt_p (u.val x)
  have hq := inner_rpowVec_self (E := ℝ) h.one_lt_q (u.val x)
  simp only [rpowVec_apply, real_inner_eq_mul, smul_eq_mul, Real.norm_eq_abs] at hp hq ⊢
  linear_combination hp + a x * hq

/-- Decomposition of `valDualOperator` into `lpNormRpowDeriv` on `L^p(Ω)` and weighted
`L^q(a dx)`. -/
theorem valDualOperator_eq_add_lpNormRpowDeriv [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (u : DoublePhaseW1H Ω p q a) :
    valDualOperator u =
      (lpNormRpowDeriv ℝ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p
        (toValLpCLM u)).comp toValLpCLM +
      (lpNormRpowDeriv ℝ
        (weightedMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) a) q
        (toValWeightedLpCLM u)).comp toValWeightedLpCLM := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  ext v
  rw [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, lpNormRpowDeriv_apply ν h.one_lt_p,
    lpNormRpowDeriv_apply (weightedMeasure ν a) h.one_lt_q, valDualOperator_apply]
  have hp_int_lp := (integrable_rpowVec_inner_lp ν h.one_lt_p (toValLpCLM u) (toValLpCLM v)).1
  have hae_p : (fun x ↦ ⟪rpowVec p ((toValLpCLM u : EuclideanSpace ℝ (Fin N) → ℝ) x),
        (toValLpCLM v : EuclideanSpace ℝ (Fin N) → ℝ) x⟫) =ᵐ[ν]
      fun x ↦ |u.val x| ^ (p - 2) * u.val x * v.val x := by
    filter_upwards [coeFn_toValLpCLM u, coeFn_toValLpCLM v] with x hu hv
    rw [hu, hv, rpowVec_apply, smul_eq_mul, Real.norm_eq_abs, real_inner_eq_mul]; ring
  have hp_int : Integrable (fun x ↦ |u.val x| ^ (p - 2) * u.val x * v.val x) ν :=
    hp_int_lp.congr hae_p
  have hq_int_w : Integrable (fun x ↦ ⟪rpowVec q ((toValWeightedLpCLM u :
        EuclideanSpace ℝ (Fin N) → ℝ) x),
      (toValWeightedLpCLM v : EuclideanSpace ℝ (Fin N) → ℝ) x⟫) (weightedMeasure ν a) :=
    (integrable_rpowVec_inner_lp (weightedMeasure ν a) h.one_lt_q
      (toValWeightedLpCLM u) (toValWeightedLpCLM v)).1
  have hae_q_w : (fun x ↦ ⟪rpowVec q ((toValWeightedLpCLM u :
        EuclideanSpace ℝ (Fin N) → ℝ) x),
      (toValWeightedLpCLM v : EuclideanSpace ℝ (Fin N) → ℝ) x⟫) =ᵐ[weightedMeasure ν a]
      fun x ↦ |u.val x| ^ (q - 2) * u.val x * v.val x := by
    filter_upwards [coeFn_toValWeightedLpCLM u, coeFn_toValWeightedLpCLM v] with x hu hv
    rw [hu, hv, rpowVec_apply, smul_eq_mul, Real.norm_eq_abs, real_inner_eq_mul]; ring
  have hq_int : Integrable (fun x ↦ a x * |u.val x| ^ (q - 2) * u.val x * v.val x) ν := by
    have hq_int_w' : Integrable (fun x ↦ |u.val x| ^ (q - 2) * u.val x * v.val x)
        (ν.withDensity fun x ↦ ENNReal.ofReal (a x)) := by
      rw [← weightedMeasure_def]
      exact hq_int_w.congr hae_q_w
    have hw := (integrable_withDensity_iff_integrable_smul₀'
      h.aemeasurable_weight.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp
      hq_int_w'
    exact hw.congr (h.weight_nonneg_ae.mono fun _ hx ↦ by
      dsimp only [smul_eq_mul]; rw [ENNReal.toReal_ofReal hx]; ring)
  have hsum : (fun x ↦ |u.val x| ^ (p - 2) * u.val x * v.val x +
        a x * |u.val x| ^ (q - 2) * u.val x * v.val x) =
      fun x ↦ (|u.val x| ^ (p - 2) * u.val x + a x * |u.val x| ^ (q - 2) * u.val x) *
        v.val x := by
    ext x; ring
  rw [integral_congr_ae hae_p, integral_congr_ae hae_q_w,
    integral_weightedMeasure h.aemeasurable_weight h.weight_nonneg_ae]
  have hae_w : (fun x ↦ a x • (|u.val x| ^ (q - 2) * u.val x * v.val x)) =ᵐ[ν]
      fun x ↦ a x * |u.val x| ^ (q - 2) * u.val x * v.val x :=
    .of_forall fun _ ↦ by dsimp only [smul_eq_mul]; ring
  rw [integral_congr_ae hae_w, ← integral_add hp_int hq_int, hsum]

/-- Fréchet differentiability of `valPhi` with derivative `valDualOperator`. -/
theorem hasFDerivAt_valPhi (u : DoublePhaseW1H Ω p q a) :
    HasFDerivAt (valPhi (Ω := Ω) (p := p) (q := q) (a := a)) (valDualOperator u) u := by
  let _hfp : Fact (1 ≤ ENNReal.ofReal p) := h.fact_one_le_ofReal_p
  let _hfq : Fact (1 ≤ ENNReal.ofReal q) := h.fact_one_le_ofReal_q
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have h1 := (hasFDerivAt_lpNormRpowFunctional ν h.one_lt_p (toValLpCLM u)).comp u
    toValLpCLM.hasFDerivAt
  have h2 := (hasFDerivAt_lpNormRpowFunctional (weightedMeasure ν a) h.one_lt_q
    (toValWeightedLpCLM u)).comp u toValWeightedLpCLM.hasFDerivAt
  have hadd := h1.add h2
  rw [show (lpNormRpowFunctional ℝ ν p ∘ toValLpCLM +
      lpNormRpowFunctional ℝ (weightedMeasure ν a) q ∘ toValWeightedLpCLM) = valPhi from
      funext fun x ↦ (valPhi_eq_add_lpNormRpowFunctional x).symm,
    ← valDualOperator_eq_add_lpNormRpowDeriv u] at hadd
  exact hadd

/-- `valPhi` is of class `C^1` on `DoublePhaseW1H Ω p q a`. -/
theorem contDiff_valPhi : ContDiff ℝ 1 (valPhi (Ω := Ω) (p := p) (q := q) (a := a)) := by
  let _hfp : Fact (1 ≤ ENNReal.ofReal p) := h.fact_one_le_ofReal_p
  let _hfq : Fact (1 ≤ ENNReal.ofReal q) := h.fact_one_le_ofReal_q
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  rw [show (valPhi (Ω := Ω) (p := p) (q := q) (a := a)) =
      fun u ↦ lpNormRpowFunctional ℝ ν p (toValLpCLM u) +
        lpNormRpowFunctional ℝ (weightedMeasure ν a) q (toValWeightedLpCLM u) from
      funext valPhi_eq_add_lpNormRpowFunctional]
  exact ((contDiff_lpNormRpowFunctional ν h.one_lt_p).comp toValLpCLM.contDiff).add
    ((contDiff_lpNormRpowFunctional (weightedMeasure ν a) h.one_lt_q).comp
      toValWeightedLpCLM.contDiff)

theorem continuous_valPhi : Continuous (valPhi (Ω := Ω) (p := p) (q := q) (a := a)) :=
  contDiff_valPhi.continuous

theorem fderiv_valPhi_eq (u : DoublePhaseW1H Ω p q a) :
    fderiv ℝ (valPhi (Ω := Ω) (p := p) (q := q) (a := a)) u = valDualOperator u :=
  (hasFDerivAt_valPhi u).fderiv

theorem continuous_valDualOperator :
    Continuous (valDualOperator (Ω := Ω) (p := p) (q := q) (a := a)) := by
  rw [show (valDualOperator (Ω := Ω) (p := p) (q := q) (a := a)) = fderiv ℝ valPhi from
    (funext fderiv_valPhi_eq).symm]
  exact contDiff_valPhi.continuous_fderiv one_ne_zero

end ValueOperator

/-! ### 3. Double-phase operator `doublePhaseOperator`, $C^1$ differentiability, and $(S_+)$ -/

section GradientOperator

variable {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p q : ℝ}
  {a : EuclideanSpace ℝ (Fin N) → ℝ}
  [h : IsDoublePhase (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a]

/-- Decomposition of `gradPhi` as the sum of the $L^p(\Omega; \mathbb{R}^N)$ and weighted
$L^q(a\,\mathrm{d}x; \mathbb{R}^N)$ norm-power functionals. -/
theorem gradPhi_eq_add_lpNormRpowFunctional [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (u : DoublePhaseW1H Ω p q a) :
    gradPhi u =
      lpNormRpowFunctional (EuclideanSpace ℝ (Fin N))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p (toGradLpCLM u) +
      lpNormRpowFunctional (EuclideanSpace ℝ (Fin N))
        (weightedMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) a) q
        (toGradWeightedLpCLM u) := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  rw [gradPhi_apply, lpNormRpowFunctional_apply, lpNormRpowFunctional_apply]
  have h1 : ∫ x, ‖(toGradLpCLM u :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) x‖ ^ p ∂ν =
      ∫ x, ‖u.grad x‖ ^ p ∂ν :=
    integral_congr_ae ((coeFn_toGradLpCLM u).mono fun _ hx ↦ by dsimp only; rw [hx])
  have h2_ae : (fun x ↦ ‖(toGradWeightedLpCLM u :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) x‖ ^ q)
      =ᵐ[weightedMeasure ν a] fun x ↦ ‖u.grad x‖ ^ q :=
    (coeFn_toGradWeightedLpCLM u).mono fun _ hx ↦ by dsimp only; rw [hx]
  have h2 : ∫ x, ‖(toGradWeightedLpCLM u :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) x‖ ^ q
        ∂(weightedMeasure ν a) =
      ∫ x, a x * ‖u.grad x‖ ^ q ∂ν := by
    rw [integral_congr_ae h2_ae,
      integral_weightedMeasure h.aemeasurable_weight h.weight_nonneg_ae]
    exact integral_congr_ae (.of_forall fun _ ↦ smul_eq_mul _ _)
  rw [h1, h2]

/-- Convexity of `gradPhi` on `DoublePhaseW1H Ω p q a`. -/
theorem convexOn_gradPhi : ConvexOn ℝ univ (gradPhi (Ω := Ω) (p := p) (q := q) (a := a)) := by
  let _hfp : Fact (1 ≤ ENNReal.ofReal p) := h.fact_one_le_ofReal_p
  let _hfq : Fact (1 ≤ ENNReal.ofReal q) := h.fact_one_le_ofReal_q
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have h1 : ConvexOn ℝ univ (fun u : DoublePhaseW1H Ω p q a ↦
      lpNormRpowFunctional (EuclideanSpace ℝ (Fin N)) ν p (toGradLpCLM u)) :=
    (convexOn_lpNormRpowFunctional (EuclideanSpace ℝ (Fin N)) ν p).comp_linearMap
      toGradLpCLM.toLinearMap
  have h2 : ConvexOn ℝ univ (fun u : DoublePhaseW1H Ω p q a ↦
      lpNormRpowFunctional (EuclideanSpace ℝ (Fin N)) (weightedMeasure ν a) q
        (toGradWeightedLpCLM u)) :=
    (convexOn_lpNormRpowFunctional (EuclideanSpace ℝ (Fin N)) (weightedMeasure ν a) q)
      |>.comp_linearMap toGradWeightedLpCLM.toLinearMap
  convert h1.add h2 using 1
  exact funext gradPhi_eq_add_lpNormRpowFunctional

/-- The double-phase $(p, q)$-Laplace operator `L : W^{1,H}(Ω) → (W^{1,H}(Ω))^*` defined by
`⟨L u, v⟩ = ∫_Ω (‖∇u‖^{p-2} + a(x) ‖∇u‖^{q-2}) ⟨∇u, ∇v⟩ dx`. -/
def doublePhaseOperator (u : DoublePhaseW1H Ω p q a) :
    StrongDual ℝ (DoublePhaseW1H Ω p q a) :=
  (DoublePhaseLp.dualPairingCLM u.grad).comp gradCLM

theorem doublePhaseOperator_def (u : DoublePhaseW1H Ω p q a) :
    doublePhaseOperator u = (DoublePhaseLp.dualPairingCLM u.grad).comp gradCLM := by rfl

@[grind =] theorem doublePhaseOperator_apply (u v : DoublePhaseW1H Ω p q a) :
    doublePhaseOperator u v =
      ∫ x, (‖u.grad x‖ ^ (p - 2) + a x * ‖u.grad x‖ ^ (q - 2)) * ⟪u.grad x, v.grad x⟫
        ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  rw [doublePhaseOperator_def, ContinuousLinearMap.comp_apply, gradCLM_apply,
    DoublePhaseLp.dualPairingCLM_apply]

@[simp] theorem doublePhaseOperator_zero :
    doublePhaseOperator (0 : DoublePhaseW1H Ω p q a) = 0 := by
  ext v
  rw [doublePhaseOperator_apply, zero_apply]
  have h0 : (0 : DoublePhaseW1H Ω p q a).grad = 0 := grad_zero
  have hz : ((0 : DoublePhaseLp (EuclideanSpace ℝ (Fin N))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a) :
      EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] 0 :=
    DoublePhaseLp.coeFn_zero
  refine integral_eq_zero_of_ae (hz.mono fun x hx ↦ ?_)
  dsimp only [Pi.zero_apply] at hx ⊢
  rw [h0, hx, inner_zero_left, mul_zero]

@[simp] theorem doublePhaseOperator_neg (u : DoublePhaseW1H Ω p q a) :
    doublePhaseOperator (-u) = -doublePhaseOperator u := by
  ext v
  rw [doublePhaseOperator_apply, neg_apply, doublePhaseOperator_apply, ← integral_neg]
  refine integral_congr_ae ((grad_neg u ▸ DoublePhaseLp.coeFn_neg u.grad).mono fun x hx ↦ ?_)
  dsimp only [Pi.neg_apply] at hx ⊢
  rw [hx, norm_neg, inner_neg_left, mul_neg]

theorem doublePhaseOperator_apply_self (u : DoublePhaseW1H Ω p q a) :
    doublePhaseOperator u u = gradModular u := by
  rw [doublePhaseOperator_apply, gradModular_apply, DoublePhaseLp.lpModular_def,
    DoublePhase.modular_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hp := inner_rpowVec_self h.one_lt_p (u.grad x)
  have hq := inner_rpowVec_self h.one_lt_q (u.grad x)
  simp only [rpowVec_apply, real_inner_smul_left] at hp hq
  dsimp only
  rw [add_mul, hp, mul_assoc (a x), hq]

/-- Decomposition of `doublePhaseOperator` into `lpNormRpowDeriv` on `L^p` and weighted
`L^q(a dx)`. -/
theorem doublePhaseOperator_eq_add_lpNormRpowDeriv [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (u : DoublePhaseW1H Ω p q a) :
    doublePhaseOperator u =
      (lpNormRpowDeriv (EuclideanSpace ℝ (Fin N))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p (toGradLpCLM u)).comp
          toGradLpCLM +
      (lpNormRpowDeriv (EuclideanSpace ℝ (Fin N))
        (weightedMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) a) q
        (toGradWeightedLpCLM u)).comp toGradWeightedLpCLM := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  ext v
  rw [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, lpNormRpowDeriv_apply ν h.one_lt_p,
    lpNormRpowDeriv_apply (weightedMeasure ν a) h.one_lt_q, doublePhaseOperator_apply]
  have hp_int_lp := (integrable_rpowVec_inner_lp ν h.one_lt_p (toGradLpCLM u) (toGradLpCLM v)).1
  have hae_p : (fun x ↦ ⟪rpowVec p ((toGradLpCLM u :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) x),
      (toGradLpCLM v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) x⟫) =ᵐ[ν]
      fun x ↦ ‖u.grad x‖ ^ (p - 2) * ⟪u.grad x, v.grad x⟫ := by
    filter_upwards [coeFn_toGradLpCLM u, coeFn_toGradLpCLM v] with x hu hv
    rw [hu, hv, rpowVec_apply, real_inner_smul_left]
  have hp_int : Integrable (fun x ↦ ‖u.grad x‖ ^ (p - 2) * ⟪u.grad x, v.grad x⟫) ν :=
    hp_int_lp.congr hae_p
  have hq_int_w : Integrable (fun x ↦ ⟪rpowVec q ((toGradWeightedLpCLM u :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) x),
      (toGradWeightedLpCLM v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) x⟫)
        (weightedMeasure ν a) :=
    (integrable_rpowVec_inner_lp (weightedMeasure ν a) h.one_lt_q
      (toGradWeightedLpCLM u) (toGradWeightedLpCLM v)).1
  have hae_q_w : (fun x ↦ ⟪rpowVec q ((toGradWeightedLpCLM u :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) x),
      (toGradWeightedLpCLM v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) x⟫)
      =ᵐ[weightedMeasure ν a] fun x ↦ ‖u.grad x‖ ^ (q - 2) * ⟪u.grad x, v.grad x⟫ := by
    filter_upwards [coeFn_toGradWeightedLpCLM u, coeFn_toGradWeightedLpCLM v] with x hu hv
    rw [hu, hv, rpowVec_apply, real_inner_smul_left]
  have hq_int : Integrable
      (fun x ↦ a x * ‖u.grad x‖ ^ (q - 2) * ⟪u.grad x, v.grad x⟫) ν := by
    have hq_int_w' : Integrable (fun x ↦ ‖u.grad x‖ ^ (q - 2) * ⟪u.grad x, v.grad x⟫)
        (ν.withDensity fun x ↦ ENNReal.ofReal (a x)) := by
      rw [← weightedMeasure_def]
      exact hq_int_w.congr hae_q_w
    have hw := (integrable_withDensity_iff_integrable_smul₀'
      h.aemeasurable_weight.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp
      hq_int_w'
    exact hw.congr (h.weight_nonneg_ae.mono fun _ hx ↦ by
      dsimp only [smul_eq_mul]; rw [ENNReal.toReal_ofReal hx]; ring)
  have hsum : (fun x ↦ ‖u.grad x‖ ^ (p - 2) * ⟪u.grad x, v.grad x⟫ +
        a x * ‖u.grad x‖ ^ (q - 2) * ⟪u.grad x, v.grad x⟫) =
      fun x ↦ (‖u.grad x‖ ^ (p - 2) + a x * ‖u.grad x‖ ^ (q - 2)) * ⟪u.grad x, v.grad x⟫ := by
    ext x; ring
  rw [integral_congr_ae hae_p, integral_congr_ae hae_q_w,
    integral_weightedMeasure h.aemeasurable_weight h.weight_nonneg_ae]
  have hae_w : (fun x ↦ a x • (‖u.grad x‖ ^ (q - 2) * ⟪u.grad x, v.grad x⟫)) =ᵐ[ν]
      fun x ↦ a x * ‖u.grad x‖ ^ (q - 2) * ⟪u.grad x, v.grad x⟫ :=
    .of_forall fun _ ↦ by dsimp only [smul_eq_mul]; ring
  rw [integral_congr_ae hae_w, ← integral_add hp_int hq_int, hsum]

/-- Fréchet differentiability of `gradPhi` with derivative `doublePhaseOperator`. -/
theorem hasFDerivAt_gradPhi (u : DoublePhaseW1H Ω p q a) :
    HasFDerivAt (gradPhi (Ω := Ω) (p := p) (q := q) (a := a)) (doublePhaseOperator u) u := by
  let _hfp : Fact (1 ≤ ENNReal.ofReal p) := h.fact_one_le_ofReal_p
  let _hfq : Fact (1 ≤ ENNReal.ofReal q) := h.fact_one_le_ofReal_q
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have h1 := (hasFDerivAt_lpNormRpowFunctional ν h.one_lt_p (toGradLpCLM u)).comp u
    toGradLpCLM.hasFDerivAt
  have h2 := (hasFDerivAt_lpNormRpowFunctional (weightedMeasure ν a) h.one_lt_q
    (toGradWeightedLpCLM u)).comp u toGradWeightedLpCLM.hasFDerivAt
  have hadd := h1.add h2
  rw [show (lpNormRpowFunctional (EuclideanSpace ℝ (Fin N)) ν p ∘ toGradLpCLM +
      lpNormRpowFunctional (EuclideanSpace ℝ (Fin N)) (weightedMeasure ν a) q ∘
        toGradWeightedLpCLM) = gradPhi from
      funext fun x ↦ (gradPhi_eq_add_lpNormRpowFunctional x).symm,
    ← doublePhaseOperator_eq_add_lpNormRpowDeriv u] at hadd
  exact hadd

/-- `gradPhi` is of class `C^1` on `DoublePhaseW1H Ω p q a`. -/
theorem contDiff_gradPhi : ContDiff ℝ 1 (gradPhi (Ω := Ω) (p := p) (q := q) (a := a)) := by
  let _hfp : Fact (1 ≤ ENNReal.ofReal p) := h.fact_one_le_ofReal_p
  let _hfq : Fact (1 ≤ ENNReal.ofReal q) := h.fact_one_le_ofReal_q
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  rw [show (gradPhi (Ω := Ω) (p := p) (q := q) (a := a)) =
      fun u ↦ lpNormRpowFunctional (EuclideanSpace ℝ (Fin N)) ν p (toGradLpCLM u) +
        lpNormRpowFunctional (EuclideanSpace ℝ (Fin N)) (weightedMeasure ν a) q
          (toGradWeightedLpCLM u) from
      funext gradPhi_eq_add_lpNormRpowFunctional]
  exact ((contDiff_lpNormRpowFunctional ν h.one_lt_p).comp toGradLpCLM.contDiff).add
    ((contDiff_lpNormRpowFunctional (weightedMeasure ν a) h.one_lt_q).comp
      toGradWeightedLpCLM.contDiff)

theorem continuous_gradPhi : Continuous (gradPhi (Ω := Ω) (p := p) (q := q) (a := a)) :=
  contDiff_gradPhi.continuous

theorem fderiv_gradPhi_eq (u : DoublePhaseW1H Ω p q a) :
    fderiv ℝ (gradPhi (Ω := Ω) (p := p) (q := q) (a := a)) u = doublePhaseOperator u :=
  (hasFDerivAt_gradPhi u).fderiv

theorem continuous_doublePhaseOperator :
    Continuous (doublePhaseOperator (Ω := Ω) (p := p) (q := q) (a := a)) := by
  rw [show (doublePhaseOperator (Ω := Ω) (p := p) (q := q) (a := a)) = fderiv ℝ gradPhi from
    (funext fderiv_gradPhi_eq).symm]
  exact contDiff_gradPhi.continuous_fderiv one_ne_zero

/-- Monotonicity `0 ≤ (doublePhaseOperator u - doublePhaseOperator v) (u - v)`. -/
theorem doublePhaseOperator_sub_apply_self_nonneg (u v : DoublePhaseW1H Ω p q a) :
    0 ≤ (doublePhaseOperator u - doublePhaseOperator v) (u - v) :=
  fderiv_sub_apply_self_nonneg_of_convexOn convexOn_gradPhi
    (hasFDerivAt_gradPhi v) (hasFDerivAt_gradPhi u)

/-- Unconditional gradient $(S_+)$ convergence in `DoublePhaseW1H Ω p q a`: if `u_n ⇀ u₀`
weakly and `limsup ⟨L(u_n) - L(u_0), u_n - u_0⟩ ≤ 0`, then `∇u_n → ∇u_0` strongly in
`DoublePhaseLp (ℝ^N)`. -/
theorem tendsto_grad_of_tendsto_toWeakSpace_of_limsup_doublePhaseOperator_sub_nonpos
    {u : ℕ → DoublePhaseW1H Ω p q a} {u₀ : DoublePhaseW1H Ω p q a}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (DoublePhaseW1H Ω p q a) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (DoublePhaseW1H Ω p q a) u₀)))
    (hlimsup : ∀ ε > 0, ∀ᶠ n in atTop,
      (doublePhaseOperator (u n) - doublePhaseOperator u₀) (u n - u₀) < ε) :
    Tendsto (fun n ↦ (u n).grad) atTop (𝓝 u₀.grad) := by
  let _hfp : Fact (1 ≤ ENNReal.ofReal p) := h.fact_one_le_ofReal_p
  let _hfq : Fact (1 ≤ ENNReal.ofReal q) := h.fact_one_le_ofReal_q
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let E := EuclideanSpace ℝ (Fin N)
  have hsplit : ∀ n : ℕ, (doublePhaseOperator (u n) - doublePhaseOperator u₀) (u n - u₀) =
      (lpNormRpowDeriv E ν p (toGradLpCLM (u n)) -
          lpNormRpowDeriv E ν p (toGradLpCLM u₀)) (toGradLpCLM (u n) - toGradLpCLM u₀) +
        (lpNormRpowDeriv E (weightedMeasure ν a) q (toGradWeightedLpCLM (u n)) -
          lpNormRpowDeriv E (weightedMeasure ν a) q (toGradWeightedLpCLM u₀))
            (toGradWeightedLpCLM (u n) - toGradWeightedLpCLM u₀) := fun n ↦ by
    simp only [sub_apply, doublePhaseOperator_eq_add_lpNormRpowDeriv, add_apply,
      ContinuousLinearMap.comp_apply, map_sub]
    ring
  have hw_p : Tendsto (fun n ↦ toWeakSpace ℝ (Lp E (ENNReal.ofReal p) ν) (toGradLpCLM (u n)))
      atTop (𝓝 (toWeakSpace ℝ (Lp E (ENNReal.ofReal p) ν) (toGradLpCLM u₀))) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦
      ((WeakBilin.eval_continuous (topDualPairing ℝ (DoublePhaseW1H Ω p q a)).flip
        (f.comp toGradLpCLM)).tendsto _).comp hw
  have hw_q : Tendsto (fun n ↦ toWeakSpace ℝ (Lp E (ENNReal.ofReal q) (weightedMeasure ν a))
        (toGradWeightedLpCLM (u n)))
      atTop (𝓝 (toWeakSpace ℝ (Lp E (ENNReal.ofReal q) (weightedMeasure ν a))
        (toGradWeightedLpCLM u₀))) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦
      ((WeakBilin.eval_continuous (topDualPairing ℝ (DoublePhaseW1H Ω p q a)).flip
        (f.comp toGradWeightedLpCLM)).tendsto _).comp hw
  have hp_lim : Tendsto (fun n ↦ toGradLpCLM (u n)) atTop (𝓝 (toGradLpCLM u₀)) :=
    tendsto_lp_of_tendsto_toWeakSpace_of_limsup_lpNormRpowDeriv_sub_nonpos ν h.one_lt_p hw_p
      fun ε hε ↦ (hlimsup ε hε).mono fun n hn ↦ by
        have hq_nn := lpNormRpowDeriv_sub_apply_self_nonneg (weightedMeasure ν a) h.one_lt_q
          (toGradWeightedLpCLM (u n)) (toGradWeightedLpCLM u₀)
        linarith [hsplit n]
  have hq_lim : Tendsto (fun n ↦ toGradWeightedLpCLM (u n)) atTop
      (𝓝 (toGradWeightedLpCLM u₀)) :=
    tendsto_lp_of_tendsto_toWeakSpace_of_limsup_lpNormRpowDeriv_sub_nonpos (weightedMeasure ν a)
      h.one_lt_q hw_q fun ε hε ↦ (hlimsup ε hε).mono fun n hn ↦ by
        have hp_nn := lpNormRpowDeriv_sub_apply_self_nonneg ν h.one_lt_p
          (toGradLpCLM (u n)) (toGradLpCLM u₀)
        linarith [hsplit n]
  have hbd : ∀ n : ℕ, ‖(u n).grad - u₀.grad‖ ≤
      ‖toGradLpCLM (u n) - toGradLpCLM u₀‖ +
        ‖toGradWeightedLpCLM (u n) - toGradWeightedLpCLM u₀‖ := fun n ↦ by
    refine (DoublePhaseLp.norm_le_norm_toLp_add_weighted ((u n).grad - u₀.grad)).2.trans_eq ?_
    simp only [map_sub, toGradLpCLM_apply, toGradWeightedLpCLM_apply]
  have hsum_lim : Tendsto (fun n ↦ ‖toGradLpCLM (u n) - toGradLpCLM u₀‖ +
      ‖toGradWeightedLpCLM (u n) - toGradWeightedLpCLM u₀‖) atTop (𝓝 0) := by
    simpa only [add_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hp_lim).add
        (tendsto_iff_norm_sub_tendsto_zero.mp hq_lim)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) hbd hsum_lim

/-- Full $(S_+)$ property of `doublePhaseOperator` on `DoublePhaseW1H Ω p q a` over a bounded
Lipschitz domain (`2 ≤ N`, `p < N`, `q < p^*`, `a` essentially bounded above): if
`u_n ⇀ u_0` weakly and `limsup ⟨L(u_n) - L(u_0), u_n - u_0⟩ ≤ 0`, then
`u_n → u_0` strongly in `DoublePhaseW1H Ω p q a`. -/
theorem tendsto_of_tendsto_toWeakSpace_of_limsup_doublePhaseOperator_sub_nonpos
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hpN : p < (N : ℝ))
    (hq_sub : q < PaperLib.Analysis.Sobolev.sobolevCriticalExp N p)
    (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), a x ≤ M)
    {u : ℕ → DoublePhaseW1H Ω p q a} {u₀ : DoublePhaseW1H Ω p q a}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (DoublePhaseW1H Ω p q a) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (DoublePhaseW1H Ω p q a) u₀)))
    (hlimsup : ∀ ε > 0, ∀ᶠ n in atTop,
      (doublePhaseOperator (u n) - doublePhaseOperator u₀) (u n - u₀) < ε) :
    Tendsto u atTop (𝓝 u₀) := by
  have hv_lim : Tendsto (fun n ↦ (u n).val) atTop (𝓝 u₀.val) := by
    simpa only [valCLM_apply] using tendsto_compactOperator_of_tendsto_toWeakSpace'
      (isCompactOperator_valCLM hΩ hN hpN hq_sub ha_bdd) hw
  have hg_lim := tendsto_grad_of_tendsto_toWeakSpace_of_limsup_doublePhaseOperator_sub_nonpos
    hw hlimsup
  have hbd : ∀ n : ℕ, ‖u n - u₀‖ ≤ ‖(u n).val - u₀.val‖ + ‖(u n).grad - u₀.grad‖ := fun n ↦ by
    rw [norm_def, val_sub, grad_sub]
  have hsum_lim : Tendsto (fun n ↦ ‖(u n).val - u₀.val‖ + ‖(u n).grad - u₀.grad‖)
      atTop (𝓝 0) := by
    simpa only [add_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hv_lim).add
        (tendsto_iff_norm_sub_tendsto_zero.mp hg_lim)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) hbd hsum_lim

end GradientOperator

/-! ### 4. Stampacchia lattice operations, boundary trace compatibility, and pairing identities -/

section StampacchiaLattice

variable {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p q : ℝ}
  {a : EuclideanSpace ℝ (Fin N) → ℝ}
  [h : IsDoublePhase (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a]

private lemma memDoublePhaseLp_of_ae_norm_le {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedAddCommGroup F₂]
    {f : EuclideanSpace ℝ (Fin N) → F₁} {g : EuclideanSpace ℝ (Fin N) → F₂}
    (hf : MemDoublePhaseLp (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a f)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hle : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), ‖g x‖ ≤ ‖f x‖) :
    MemDoublePhaseLp (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a g := by
  refine memDoublePhaseLp_iff.mpr ⟨hg_meas, ?_⟩
  have hmod : eModular (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a g ≤
      eModular (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a f := by
    rw [eModular_def, eModular_def]
    refine lintegral_mono_ae (hle.mono fun x hx ↦ ENNReal.ofReal_le_ofReal ?_)
    exact add_le_add (Real.rpow_le_rpow (norm_nonneg _) hx h.p_pos.le)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hx h.q_pos.le)
        (le_max_right _ _))
  exact hmod.trans_lt (memDoublePhaseLp_iff.mp hf).2

/-- Shifted positive part `(u - k)^+` in `DoublePhaseW1H Ω p q a` for `k ≥ 0`. -/
def posPartAbove {k : ℝ} (hk : 0 ≤ k) (u : DoublePhaseW1H Ω p q a) : DoublePhaseW1H Ω p q a := by
  let _hfp : Fact (1 ≤ ENNReal.ofReal p) := h.fact_one_le_ofReal_p
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let w := TauCeti.W1p.posPartAbove ENNReal.ofReal_ne_top hk (toW1pCLM u)
  refine ofW1p w ?_ ?_
  · have hae : (TauCeti.W1p.value w : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[ν]
        fun x ↦ max (u.val x - k) 0 := by
      filter_upwards [TauCeti.W1p.value_posPartAbove_ae ENNReal.ofReal_ne_top hk (toW1pCLM u),
        value_toW1pCLM_ae u] with x h1 h2
      rw [h1, h2]
    refine memDoublePhaseLp_of_ae_norm_le (DoublePhaseLp.memDoublePhaseLp u.val)
      (Lp.aestronglyMeasurable _) (hae.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    rcases le_or_gt (u.val x) k with hle | hgt
    · rw [max_eq_right (sub_nonpos.mpr hle)]; exact abs_nonneg _
    · rw [max_eq_left (sub_pos.mpr hgt).le]; linarith [le_abs_self (u.val x)]
  · have hae : (TauCeti.W1p.gradient w :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) =ᵐ[ν]
        {x | k < (TauCeti.W1p.value (toW1pCLM u)) x}.indicator u.grad := by
      filter_upwards [TauCeti.W1p.gradient_posPartAbove_ae ENNReal.ofReal_ne_top hk (toW1pCLM u),
        gradient_toW1pCLM_ae u] with x h1 h2
      rw [h1]
      by_cases hx : k < (TauCeti.W1p.value (toW1pCLM u)) x
      · rw [indicator_of_mem hx, indicator_of_mem hx, h2]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]
    refine memDoublePhaseLp_of_ae_norm_le (DoublePhaseLp.memDoublePhaseLp u.grad)
      (Lp.aestronglyMeasurable _) (hae.mono fun x hx ↦ ?_)
    rw [hx]
    by_cases hx' : k < (TauCeti.W1p.value (toW1pCLM u)) x
    · rw [indicator_of_mem hx']
    · rw [indicator_of_notMem hx', norm_zero]; exact norm_nonneg _

theorem toW1pCLM_posPartAbove [Fact (1 ≤ ENNReal.ofReal p)] {k : ℝ} (hk : 0 ≤ k)
    (u : DoublePhaseW1H Ω p q a) :
    toW1pCLM (posPartAbove hk u) =
      TauCeti.W1p.posPartAbove ENNReal.ofReal_ne_top hk (toW1pCLM u) :=
  toW1pCLM_ofW1p _ _ _

theorem posPartAbove_val_ae {k : ℝ} (hk : 0 ≤ k) (u : DoublePhaseW1H Ω p q a) :
    ((posPartAbove hk u).val : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
        fun x ↦ max (u.val x - k) 0 := by
  let _hfp : Fact (1 ≤ ENNReal.ofReal p) := h.fact_one_le_ofReal_p
  filter_upwards [value_toW1pCLM_ae (posPartAbove hk u),
    TauCeti.W1p.value_posPartAbove_ae ENNReal.ofReal_ne_top hk (toW1pCLM u),
    value_toW1pCLM_ae u] with x h1 h2 h3
  rw [toW1pCLM_posPartAbove] at h1
  rw [← h1, h2, h3]

theorem posPartAbove_grad_ae {k : ℝ} (hk : 0 ≤ k) (u : DoublePhaseW1H Ω p q a) :
    ((posPartAbove hk u).grad : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
        {x | k < u.val x}.indicator u.grad := by
  let _hfp : Fact (1 ≤ ENNReal.ofReal p) := h.fact_one_le_ofReal_p
  filter_upwards [gradient_toW1pCLM_ae (posPartAbove hk u),
    TauCeti.W1p.gradient_posPartAbove_ae ENNReal.ofReal_ne_top hk (toW1pCLM u),
    value_toW1pCLM_ae u, gradient_toW1pCLM_ae u] with x h1 h2 hv hg
  rw [toW1pCLM_posPartAbove] at h1
  rw [← h1, h2]
  by_cases hx : k < u.val x
  · have hx' : k < (TauCeti.W1p.value (toW1pCLM u)) x := by rwa [hv]
    rw [indicator_of_mem hx', indicator_of_mem hx, hg]
  · have hx' : ¬ k < (TauCeti.W1p.value (toW1pCLM u)) x := by rwa [hv]
    rw [indicator_of_notMem hx', indicator_of_notMem hx]

/-- Positive part `u^+ = max u 0` in `DoublePhaseW1H Ω p q a`. -/
def posPart (u : DoublePhaseW1H Ω p q a) : DoublePhaseW1H Ω p q a := posPartAbove le_rfl u

theorem posPart_def (u : DoublePhaseW1H Ω p q a) : posPart u = posPartAbove le_rfl u := by rfl

theorem posPartAbove_zero (u : DoublePhaseW1H Ω p q a) :
    posPartAbove le_rfl u = posPart u := by rfl

theorem toW1pCLM_posPart [Fact (1 ≤ ENNReal.ofReal p)] (u : DoublePhaseW1H Ω p q a) :
    toW1pCLM (posPart u) = TauCeti.W1p.posPart ENNReal.ofReal_ne_top (toW1pCLM u) := by
  rw [posPart_def, toW1pCLM_posPartAbove, TauCeti.W1p.posPartAbove_zero]

theorem posPart_val_ae (u : DoublePhaseW1H Ω p q a) :
    ((posPart u).val : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] fun x ↦ max (u.val x) 0 := by
  filter_upwards [posPartAbove_val_ae le_rfl u] with x hx
  simpa only [posPart_def, sub_zero] using hx

theorem posPart_grad_ae (u : DoublePhaseW1H Ω p q a) :
    ((posPart u).grad : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
        {x | 0 < u.val x}.indicator u.grad :=
  posPartAbove_grad_ae le_rfl u

/-- Negative part `u^- = (-u)^+` in `DoublePhaseW1H Ω p q a`. -/
def negPart (u : DoublePhaseW1H Ω p q a) : DoublePhaseW1H Ω p q a := posPart (-u)

theorem negPart_def (u : DoublePhaseW1H Ω p q a) : negPart u = posPart (-u) := by rfl

theorem toW1pCLM_negPart [Fact (1 ≤ ENNReal.ofReal p)] (u : DoublePhaseW1H Ω p q a) :
    toW1pCLM (negPart u) = TauCeti.W1p.negPart ENNReal.ofReal_ne_top (toW1pCLM u) := by
  rw [negPart_def, toW1pCLM_posPart, map_neg, TauCeti.W1p.negPart_def]

theorem negPart_val_ae (u : DoublePhaseW1H Ω p q a) :
    ((negPart u).val : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] fun x ↦ max (-u.val x) 0 := by
  filter_upwards [posPart_val_ae (-u),
    (val_neg u ▸ DoublePhaseLp.coeFn_neg u.val)] with x h1 h2
  rw [negPart_def, h1, h2, Pi.neg_apply]

theorem negPart_grad_ae (u : DoublePhaseW1H Ω p q a) :
    ((negPart u).grad : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
        fun x ↦ -({y | u.val y < 0}.indicator u.grad x) := by
  filter_upwards [posPart_grad_ae (-u), (val_neg u ▸ DoublePhaseLp.coeFn_neg u.val),
    (grad_neg u ▸ DoublePhaseLp.coeFn_neg u.grad)] with x h1 hv hg
  rw [negPart_def, h1]
  by_cases hlt : u.val x < 0
  · rw [indicator_of_mem (by rw [mem_ofPred_eq, hv, Pi.neg_apply]; exact neg_pos.mpr hlt), hg,
      Pi.neg_apply, indicator_of_mem hlt]
  · rw [indicator_of_notMem (by rw [mem_ofPred_eq, hv, Pi.neg_apply]; linarith [not_lt.mp hlt]),
      indicator_of_notMem hlt, neg_zero]

/-- Modulus `|u| = u^+ + u^-` in `DoublePhaseW1H Ω p q a`. -/
def abs (u : DoublePhaseW1H Ω p q a) : DoublePhaseW1H Ω p q a := posPart u + negPart u

theorem abs_def (u : DoublePhaseW1H Ω p q a) : abs u = posPart u + negPart u := by rfl

theorem toW1pCLM_abs [Fact (1 ≤ ENNReal.ofReal p)] (u : DoublePhaseW1H Ω p q a) :
    toW1pCLM (abs u) = TauCeti.W1p.abs ENNReal.ofReal_ne_top (toW1pCLM u) := by
  rw [abs_def, map_add, toW1pCLM_posPart, toW1pCLM_negPart, TauCeti.W1p.abs_def]

theorem abs_val_ae (u : DoublePhaseW1H Ω p q a) :
    ((abs u).val : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] fun x ↦ |u.val x| := by
  filter_upwards [DoublePhaseLp.coeFn_add (posPart u).val (negPart u).val,
    posPart_val_ae u, negPart_val_ae u] with x hadd hpv hnv
  rw [abs_def, val_add, hadd, Pi.add_apply, hpv, hnv]
  rcases le_or_gt 0 (u.val x) with h0 | h0
  · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), add_zero, abs_of_nonneg h0]
  · rw [max_eq_right h0.le, max_eq_left (neg_nonneg.mpr h0.le), zero_add, abs_of_neg h0]

theorem abs_grad_ae (u : DoublePhaseW1H Ω p q a) :
    ((abs u).grad : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
        fun x ↦ TauCeti.realSign (u.val x) • u.grad x := by
  filter_upwards [DoublePhaseLp.coeFn_add (posPart u).grad (negPart u).grad,
    posPart_grad_ae u, negPart_grad_ae u] with x hadd hpg hng
  rw [abs_def, grad_add, hadd, Pi.add_apply, hpg, hng]
  rcases lt_trichotomy (u.val x) 0 with hlt | heq | hgt
  · rw [indicator_of_notMem (not_lt.mpr hlt.le), indicator_of_mem hlt,
      TauCeti.realSign_of_neg hlt, zero_add, neg_one_smul]
  · rw [indicator_of_notMem (by simp [heq]), indicator_of_notMem (by simp [heq]),
      heq, TauCeti.realSign_zero, zero_smul, neg_zero, add_zero]
  · rw [indicator_of_mem hgt, indicator_of_notMem (not_lt.mpr hgt.le),
      TauCeti.realSign_of_pos hgt, neg_zero, add_zero, one_smul]

@[simp] theorem posPart_zero : posPart (0 : DoublePhaseW1H Ω p q a) = 0 := by
  let _hfp : Fact (1 ≤ ENNReal.ofReal p) := h.fact_one_le_ofReal_p
  apply toW1pCLM_injective
  rw [toW1pCLM_posPart, map_zero, TauCeti.W1p.posPart_zero]

@[simp] theorem posPartAbove_zero_input {k : ℝ} (hk : 0 ≤ k) :
    posPartAbove hk (0 : DoublePhaseW1H Ω p q a) = 0 := by
  let _hfp : Fact (1 ≤ ENNReal.ofReal p) := h.fact_one_le_ofReal_p
  apply toW1pCLM_injective
  rw [toW1pCLM_posPartAbove, map_zero, TauCeti.W1p.posPartAbove_zero_input]

@[simp] theorem negPart_zero : negPart (0 : DoublePhaseW1H Ω p q a) = 0 := by
  rw [negPart_def, neg_zero, posPart_zero]

@[simp] theorem abs_zero : abs (0 : DoublePhaseW1H Ω p q a) = 0 := by
  rw [abs_def, posPart_zero, negPart_zero, add_zero]

@[simp] theorem abs_neg (u : DoublePhaseW1H Ω p q a) : abs (-u) = abs u := by
  rw [abs_def, abs_def, negPart_def, negPart_def, neg_neg, add_comm]

@[simp] theorem posPart_sub_negPart (u : DoublePhaseW1H Ω p q a) :
    posPart u - negPart u = u := by
  let _hfp : Fact (1 ≤ ENNReal.ofReal p) := h.fact_one_le_ofReal_p
  apply toW1pCLM_injective
  rw [map_sub, toW1pCLM_posPart, toW1pCLM_negPart, TauCeti.W1p.posPart_sub_negPart]

theorem posPartAbove_eq_zero_iff_ae_le {k : ℝ} (hk : 0 ≤ k) (u : DoublePhaseW1H Ω p q a) :
    posPartAbove hk u = 0 ↔
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), u.val x ≤ k := by
  have hz_ae : ((0 : DoublePhaseLp ℝ
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a) :
      EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] 0 :=
    DoublePhaseLp.coeFn_zero
  constructor <;> intro h0
  · filter_upwards [posPartAbove_val_ae hk u, hz_ae] with x hv hz
    rw [h0, val_zero] at hv
    have hm : max (u.val x - k) 0 = 0 := by rw [← hv, hz]; rfl
    exact sub_nonpos.mp (max_eq_right_iff.mp hm)
  · refine ext_val_ae ?_
    filter_upwards [posPartAbove_val_ae hk u, hz_ae, h0] with x hv hz hx
    rw [val_zero, hz, hv, max_eq_right (sub_nonpos.mpr hx)]; rfl

theorem posPart_eq_zero_iff_ae_nonpos (u : DoublePhaseW1H Ω p q a) :
    posPart u = 0 ↔
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), u.val x ≤ 0 :=
  posPartAbove_eq_zero_iff_ae_le le_rfl u

theorem negPart_eq_zero_iff_ae_nonneg (u : DoublePhaseW1H Ω p q a) :
    negPart u = 0 ↔
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ u.val x := by
  rw [negPart_def, posPart_eq_zero_iff_ae_nonpos]
  refine eventually_congr ((val_neg u ▸ DoublePhaseLp.coeFn_neg u.val).mono fun x hx ↦ ?_)
  dsimp only [Pi.neg_apply] at hx ⊢
  rw [hx, neg_nonpos]

theorem posPart_eq_self_of_ae_nonneg {u : DoublePhaseW1H Ω p q a}
    (hu : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ u.val x) :
    posPart u = u := by
  have hneg : negPart u = 0 := (negPart_eq_zero_iff_ae_nonneg u).mpr hu
  have hdec := posPart_sub_negPart u
  rwa [hneg, sub_zero] at hdec

theorem posPart_sub_const_eq_posPartAbove
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))]
    (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), a x ≤ M)
    {k : ℝ} (hk : 0 ≤ k) (u : DoublePhaseW1H Ω p q a) :
    posPart (u - const ha_bdd k) = posPartAbove hk u := by
  refine ext_val_ae ?_
  filter_upwards [posPart_val_ae (u - const ha_bdd k),
    DoublePhaseLp.coeFn_sub u.val (const ha_bdd k).val,
    const_val_ae (Ω := Ω) (p := p) (q := q) (a := a) ha_bdd k,
    posPartAbove_val_ae hk u] with x h1 hsub hc h2
  rw [h1, val_sub, hsub, Pi.sub_apply, hc, h2]

theorem boundaryTraceCLM_posPartAbove_ae [Fact (1 ≤ ENNReal.ofReal p)]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) (hN : 1 ≤ N)
    {k : ℝ} (hk : 0 ≤ k) (u : DoublePhaseW1H Ω p q a) :
    (boundaryTraceCLM hΩ hN (posPartAbove hk u) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ max ((boundaryTraceCLM hΩ hN u : EuclideanSpace ℝ (Fin N) → ℝ) x - k) 0 := by
  rw [boundaryTraceCLM_apply, boundaryTraceCLM_apply, toW1pCLM_posPartAbove]
  exact PaperLib.Analysis.Sobolev.euclideanFrontierTraceLpL_posPartAbove_ae
    ENNReal.ofReal_ne_top Ω hΩ hk (toW1pCLM u)

theorem boundaryTraceCLM_posPart_ae [Fact (1 ≤ ENNReal.ofReal p)]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) (hN : 1 ≤ N)
    (u : DoublePhaseW1H Ω p q a) :
    (boundaryTraceCLM hΩ hN (posPart u) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ max ((boundaryTraceCLM hΩ hN u : EuclideanSpace ℝ (Fin N) → ℝ) x) 0 := by
  rw [boundaryTraceCLM_apply, boundaryTraceCLM_apply, toW1pCLM_posPart]
  exact PaperLib.Analysis.Sobolev.euclideanFrontierTraceLpL_posPart_ae
    ENNReal.ofReal_ne_top Ω hΩ (toW1pCLM u)

theorem boundaryTraceCLM_negPart_ae [Fact (1 ≤ ENNReal.ofReal p)]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) (hN : 1 ≤ N)
    (u : DoublePhaseW1H Ω p q a) :
    (boundaryTraceCLM hΩ hN (negPart u) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ max (-(boundaryTraceCLM hΩ hN u : EuclideanSpace ℝ (Fin N) → ℝ) x) 0 := by
  rw [boundaryTraceCLM_apply, boundaryTraceCLM_apply, toW1pCLM_negPart]
  exact PaperLib.Analysis.Sobolev.euclideanFrontierTraceLpL_negPart_ae
    ENNReal.ofReal_ne_top Ω hΩ (toW1pCLM u)

theorem boundaryTraceCLM_abs_ae [Fact (1 ≤ ENNReal.ofReal p)]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) (hN : 1 ≤ N)
    (u : DoublePhaseW1H Ω p q a) :
    (boundaryTraceCLM hΩ hN (abs u) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ |(boundaryTraceCLM hΩ hN u : EuclideanSpace ℝ (Fin N) → ℝ) x| := by
  rw [boundaryTraceCLM_apply, boundaryTraceCLM_apply, toW1pCLM_abs]
  exact PaperLib.Analysis.Sobolev.euclideanFrontierTraceLpL_abs_ae
    ENNReal.ofReal_ne_top Ω hΩ (toW1pCLM u)

/-- Pairing `⟨L u, -u⁻⟩ = ϱ_H(∇u⁻)`. -/
theorem doublePhaseOperator_neg_negPart (u : DoublePhaseW1H Ω p q a) :
    doublePhaseOperator u (-negPart u) = gradModular (negPart u) := by
  rw [doublePhaseOperator_apply, gradModular_apply, DoublePhaseLp.lpModular_def,
    DoublePhase.modular_def]
  refine integral_congr_ae ?_
  filter_upwards [grad_neg (negPart u) ▸ DoublePhaseLp.coeFn_neg (negPart u).grad,
    negPart_grad_ae u] with x hneg hgrad
  rw [hneg, Pi.neg_apply, hgrad]
  have hp := inner_rpowVec_self h.one_lt_p (u.grad x)
  have hq := inner_rpowVec_self h.one_lt_q (u.grad x)
  simp only [rpowVec_apply, real_inner_smul_left] at hp hq
  by_cases hlt : u.val x < 0
  · rw [indicator_of_mem hlt, neg_neg, norm_neg, add_mul, hp, mul_assoc (a x), hq]
  · rw [indicator_of_notMem hlt, neg_zero, neg_zero, norm_zero, inner_zero_right, mul_zero,
      Real.zero_rpow h.p_pos.ne', Real.zero_rpow h.q_pos.ne', mul_zero, add_zero]

/-- Pairing `⟨L u, (u - k)^+⟩ = ϱ_H(∇(u - k)^+)` for `k ≥ 0`. -/
theorem doublePhaseOperator_posPartAbove {k : ℝ} (hk : 0 ≤ k) (u : DoublePhaseW1H Ω p q a) :
    doublePhaseOperator u (posPartAbove hk u) = gradModular (posPartAbove hk u) := by
  rw [doublePhaseOperator_apply, gradModular_apply, DoublePhaseLp.lpModular_def,
    DoublePhase.modular_def]
  refine integral_congr_ae ?_
  filter_upwards [posPartAbove_grad_ae hk u] with x hgrad
  rw [hgrad]
  have hp := inner_rpowVec_self h.one_lt_p (u.grad x)
  have hq := inner_rpowVec_self h.one_lt_q (u.grad x)
  simp only [rpowVec_apply, real_inner_smul_left] at hp hq
  by_cases hgt : k < u.val x
  · rw [indicator_of_mem hgt, add_mul, hp, mul_assoc (a x), hq]
  · rw [indicator_of_notMem hgt, norm_zero, inner_zero_right, mul_zero,
      Real.zero_rpow h.p_pos.ne', Real.zero_rpow h.q_pos.ne', mul_zero, add_zero]

/-- Pairing of `∇u` in `L^p` against `-∇u⁻`: equals `‖toGradLpCLM u⁻‖^p`. -/
theorem lpNormRpowDeriv_grad_neg_negPart [Fact (1 ≤ ENNReal.ofReal p)]
    (u : DoublePhaseW1H Ω p q a) :
    lpNormRpowDeriv (EuclideanSpace ℝ (Fin N))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p
        (toGradLpCLM u) (toGradLpCLM (-negPart u)) =
      ‖toGradLpCLM (negPart u)‖ ^ p := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  rw [lpNormRpowDeriv_apply ν h.one_lt_p, ← integral_norm_rpow_eq ν (toGradLpCLM (negPart u))]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toGradLpCLM u, coeFn_toGradLpCLM (-negPart u),
    coeFn_toGradLpCLM (negPart u),
    grad_neg (negPart u) ▸ DoublePhaseLp.coeFn_neg (negPart u).grad,
    negPart_grad_ae u] with x hu hneg hpos hn hgr
  rw [hu, hneg, hpos, hn, Pi.neg_apply, hgr]
  by_cases hlt : u.val x < 0
  · rw [indicator_of_mem hlt, neg_neg, norm_neg, inner_rpowVec_self h.one_lt_p]
  · rw [indicator_of_notMem hlt, neg_zero, neg_zero, norm_zero, inner_zero_right,
      Real.zero_rpow h.p_pos.ne']

/-- Pairing of `∇u` in weighted `L^q(a dx)` against `-∇u⁻`: equals
`‖toGradWeightedLpCLM u⁻‖^q`. -/
theorem lpNormRpowDeriv_weighted_grad_neg_negPart [Fact (1 ≤ ENNReal.ofReal q)]
    (u : DoublePhaseW1H Ω p q a) :
    lpNormRpowDeriv (EuclideanSpace ℝ (Fin N))
        (weightedMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) a) q
        (toGradWeightedLpCLM u) (toGradWeightedLpCLM (-negPart u)) =
      ‖toGradWeightedLpCLM (negPart u)‖ ^ q := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  rw [lpNormRpowDeriv_apply (weightedMeasure ν a) h.one_lt_q,
    ← integral_norm_rpow_eq (weightedMeasure ν a) (toGradWeightedLpCLM (negPart u))]
  refine integral_congr_ae ?_
  have hac := weightedMeasure_absolutelyContinuous ν a
  filter_upwards [coeFn_toGradWeightedLpCLM u, coeFn_toGradWeightedLpCLM (-negPart u),
    coeFn_toGradWeightedLpCLM (negPart u),
    hac (grad_neg (negPart u) ▸ DoublePhaseLp.coeFn_neg (negPart u).grad),
    hac (negPart_grad_ae u)] with x hu hneg hpos hn hgr
  rw [hu, hneg, hpos, hn, Pi.neg_apply, hgr]
  by_cases hlt : u.val x < 0
  · rw [indicator_of_mem hlt, neg_neg, norm_neg, inner_rpowVec_self h.one_lt_q]
  · rw [indicator_of_notMem hlt, neg_zero, neg_zero, norm_zero, inner_zero_right,
      Real.zero_rpow h.q_pos.ne']

/-- Pairing of `∇u` in `L^p` against `∇(u - k)^+`: equals `‖toGradLpCLM (u - k)^+‖^p`. -/
theorem lpNormRpowDeriv_grad_posPartAbove [Fact (1 ≤ ENNReal.ofReal p)] {k : ℝ} (hk : 0 ≤ k)
    (u : DoublePhaseW1H Ω p q a) :
    lpNormRpowDeriv (EuclideanSpace ℝ (Fin N))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p
        (toGradLpCLM u) (toGradLpCLM (posPartAbove hk u)) =
      ‖toGradLpCLM (posPartAbove hk u)‖ ^ p := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  rw [lpNormRpowDeriv_apply ν h.one_lt_p,
    ← integral_norm_rpow_eq ν (toGradLpCLM (posPartAbove hk u))]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toGradLpCLM u, coeFn_toGradLpCLM (posPartAbove hk u),
    posPartAbove_grad_ae hk u] with x hu hpos hgr
  rw [hu, hpos, hgr]
  by_cases hgt : k < u.val x
  · rw [indicator_of_mem hgt, inner_rpowVec_self h.one_lt_p]
  · rw [indicator_of_notMem hgt, norm_zero, inner_zero_right, Real.zero_rpow h.p_pos.ne']

/-- Pairing of `∇u` in weighted `L^q(a dx)` against `∇(u - k)^+`: equals
`‖toGradWeightedLpCLM (u - k)^+‖^q`. -/
theorem lpNormRpowDeriv_weighted_grad_posPartAbove [Fact (1 ≤ ENNReal.ofReal q)] {k : ℝ}
    (hk : 0 ≤ k) (u : DoublePhaseW1H Ω p q a) :
    lpNormRpowDeriv (EuclideanSpace ℝ (Fin N))
        (weightedMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) a) q
        (toGradWeightedLpCLM u) (toGradWeightedLpCLM (posPartAbove hk u)) =
      ‖toGradWeightedLpCLM (posPartAbove hk u)‖ ^ q := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  rw [lpNormRpowDeriv_apply (weightedMeasure ν a) h.one_lt_q,
    ← integral_norm_rpow_eq (weightedMeasure ν a) (toGradWeightedLpCLM (posPartAbove hk u))]
  refine integral_congr_ae ?_
  have hac := weightedMeasure_absolutelyContinuous ν a
  filter_upwards [coeFn_toGradWeightedLpCLM u, coeFn_toGradWeightedLpCLM (posPartAbove hk u),
    hac (posPartAbove_grad_ae hk u)] with x hu hpos hgr
  rw [hu, hpos, hgr]
  by_cases hgt : k < u.val x
  · rw [indicator_of_mem hgt, inner_rpowVec_self h.one_lt_q]
  · rw [indicator_of_notMem hgt, norm_zero, inner_zero_right, Real.zero_rpow h.q_pos.ne']

/-- Pairing of `u` in `L^p` against `-u⁻`: equals `‖toValLpCLM u⁻‖^p`. -/
theorem lpNormRpowDeriv_val_neg_negPart [Fact (1 ≤ ENNReal.ofReal p)]
    (u : DoublePhaseW1H Ω p q a) :
    lpNormRpowDeriv ℝ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p
        (toValLpCLM u) (toValLpCLM (-negPart u)) =
      ‖toValLpCLM (negPart u)‖ ^ p := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  rw [lpNormRpowDeriv_apply ν h.one_lt_p, ← integral_norm_rpow_eq ν (toValLpCLM (negPart u))]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toValLpCLM u, coeFn_toValLpCLM (-negPart u),
    coeFn_toValLpCLM (negPart u),
    val_neg (negPart u) ▸ DoublePhaseLp.coeFn_neg (negPart u).val,
    negPart_val_ae u] with x hu hneg hpos hn hv
  rw [hu, hneg, hpos, hn, Pi.neg_apply, hv]
  rcases lt_or_ge (u.val x) 0 with hlt | hge
  · rw [max_eq_left (neg_nonneg.mpr hlt.le), neg_neg, norm_neg, inner_rpowVec_self h.one_lt_p]
  · rw [max_eq_right (neg_nonpos.mpr hge), neg_zero, norm_zero, inner_zero_right,
      Real.zero_rpow h.p_pos.ne']

/-- Pairing of `u` in weighted `L^q(a dx)` against `-u⁻`: equals `‖toValWeightedLpCLM u⁻‖^q`. -/
theorem lpNormRpowDeriv_weighted_val_neg_negPart [Fact (1 ≤ ENNReal.ofReal q)]
    (u : DoublePhaseW1H Ω p q a) :
    lpNormRpowDeriv ℝ
        (weightedMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) a) q
        (toValWeightedLpCLM u) (toValWeightedLpCLM (-negPart u)) =
      ‖toValWeightedLpCLM (negPart u)‖ ^ q := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  rw [lpNormRpowDeriv_apply (weightedMeasure ν a) h.one_lt_q,
    ← integral_norm_rpow_eq (weightedMeasure ν a) (toValWeightedLpCLM (negPart u))]
  refine integral_congr_ae ?_
  have hac := weightedMeasure_absolutelyContinuous ν a
  filter_upwards [coeFn_toValWeightedLpCLM u, coeFn_toValWeightedLpCLM (-negPart u),
    coeFn_toValWeightedLpCLM (negPart u),
    hac (val_neg (negPart u) ▸ DoublePhaseLp.coeFn_neg (negPart u).val),
    hac (negPart_val_ae u)] with x hu hneg hpos hn hv
  rw [hu, hneg, hpos, hn, Pi.neg_apply, hv]
  rcases lt_or_ge (u.val x) 0 with hlt | hge
  · rw [max_eq_left (neg_nonneg.mpr hlt.le), neg_neg, norm_neg, inner_rpowVec_self h.one_lt_q]
  · rw [max_eq_right (neg_nonpos.mpr hge), neg_zero, norm_zero, inner_zero_right,
      Real.zero_rpow h.q_pos.ne']

/-- Pairing inequality in `L^p`: `‖toValLpCLM (u - k)^+‖^p ≤ ⟨|u|^{p-2}u, (u - k)^+⟩`. -/
theorem norm_rpow_le_lpNormRpowDeriv_val_posPartAbove [Fact (1 ≤ ENNReal.ofReal p)]
    {k : ℝ} (hk : 0 ≤ k) (u : DoublePhaseW1H Ω p q a) :
    ‖toValLpCLM (posPartAbove hk u)‖ ^ p ≤
      lpNormRpowDeriv ℝ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p
        (toValLpCLM u) (toValLpCLM (posPartAbove hk u)) := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have h1 : ‖toValLpCLM (posPartAbove hk u)‖ ^ p = ∫ x, (max (u.val x - k) 0) ^ p ∂ν := by
    rw [← integral_norm_rpow_eq ν]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_toValLpCLM (posPartAbove hk u), posPartAbove_val_ae hk u] with x hx hv
    rw [hx, hv, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  have h2 : lpNormRpowDeriv ℝ ν p (toValLpCLM u) (toValLpCLM (posPartAbove hk u)) =
      ∫ x, ⟪rpowVec p (u.val x), max (u.val x - k) 0⟫ ∂ν := by
    rw [lpNormRpowDeriv_apply ν h.one_lt_p]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_toValLpCLM u, coeFn_toValLpCLM (posPartAbove hk u),
      posPartAbove_val_ae hk u] with x hu hp hv
    rw [hu, hp, hv]
  have hint1 : Integrable (fun x ↦ (max (u.val x - k) 0) ^ p) ν := by
    refine ((Lp.memLp (toValLpCLM (posPartAbove hk u))).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr h.p_pos).ne' ENNReal.ofReal_ne_top).congr ?_
    filter_upwards [coeFn_toValLpCLM (posPartAbove hk u), posPartAbove_val_ae hk u] with x hp hv
    rw [ENNReal.toReal_ofReal h.p_pos.le, hp, hv, Real.norm_eq_abs,
      abs_of_nonneg (le_max_right _ _)]
  have hint2 : Integrable (fun x ↦ ⟪rpowVec p (u.val x), max (u.val x - k) 0⟫) ν := by
    refine (integrable_rpowVec_inner_lp ν h.one_lt_p (toValLpCLM u)
      (toValLpCLM (posPartAbove hk u))).1.congr ?_
    filter_upwards [coeFn_toValLpCLM u, coeFn_toValLpCLM (posPartAbove hk u),
      posPartAbove_val_ae hk u] with x hu hp hv
    rw [hu, hp, hv]
  rw [h1, h2]
  refine integral_mono hint1 hint2 fun x ↦ ?_
  rcases le_or_gt (u.val x) k with hle | hgt
  · rw [max_eq_right (sub_nonpos.mpr hle), Real.zero_rpow h.p_pos.ne', inner_zero_right]
  · have hpos : 0 < u.val x - k := sub_pos.mpr hgt
    have hu_pos : 0 < u.val x := hk.trans_lt hgt
    rw [max_eq_left hpos.le, rpowVec_apply, smul_eq_mul, real_inner_eq_mul, Real.norm_eq_abs,
      abs_of_pos hu_pos]
    have hsplit_l : (u.val x - k) ^ p = (u.val x - k) * (u.val x - k) ^ (p - 1) := by
      calc (u.val x - k) ^ p = (u.val x - k) ^ ((p - 1) + 1) := by ring_nf
        _ = (u.val x - k) ^ (p - 1) * (u.val x - k) := Real.rpow_add_one hpos.ne' (p - 1)
        _ = (u.val x - k) * (u.val x - k) ^ (p - 1) := mul_comm _ _
    have hsplit_r : (u.val x - k) * (u.val x ^ (p - 2) * u.val x) =
        (u.val x - k) * u.val x ^ (p - 1) := by
      congr 1; rw [← Real.rpow_add_one hu_pos.ne']; ring_nf
    rw [hsplit_l, hsplit_r]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hpos.le (by linarith) (sub_pos.mpr h.one_lt_p).le) hpos.le

/-- Pairing inequality in weighted `L^q(a dx)`:
`‖toValWeightedLpCLM (u - k)^+‖^q ≤ ⟨a |u|^{q-2}u, (u - k)^+⟩`. -/
theorem norm_rpow_le_lpNormRpowDeriv_weighted_val_posPartAbove [Fact (1 ≤ ENNReal.ofReal q)]
    {k : ℝ} (hk : 0 ≤ k) (u : DoublePhaseW1H Ω p q a) :
    ‖toValWeightedLpCLM (posPartAbove hk u)‖ ^ q ≤
      lpNormRpowDeriv ℝ
        (weightedMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) a) q
        (toValWeightedLpCLM u) (toValWeightedLpCLM (posPartAbove hk u)) := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let μa := weightedMeasure ν a
  have hac := weightedMeasure_absolutelyContinuous ν a
  have h1 : ‖toValWeightedLpCLM (posPartAbove hk u)‖ ^ q =
      ∫ x, (max (u.val x - k) 0) ^ q ∂μa := by
    rw [← integral_norm_rpow_eq μa]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_toValWeightedLpCLM (posPartAbove hk u),
      hac (posPartAbove_val_ae hk u)] with x hx hv
    rw [hx, hv, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  have h2 : lpNormRpowDeriv ℝ μa q (toValWeightedLpCLM u)
        (toValWeightedLpCLM (posPartAbove hk u)) =
      ∫ x, ⟪rpowVec q (u.val x), max (u.val x - k) 0⟫ ∂μa := by
    rw [lpNormRpowDeriv_apply μa h.one_lt_q]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_toValWeightedLpCLM u, coeFn_toValWeightedLpCLM (posPartAbove hk u),
      hac (posPartAbove_val_ae hk u)] with x hu hp hv
    rw [hu, hp, hv]
  have hint1 : Integrable (fun x ↦ (max (u.val x - k) 0) ^ q) μa := by
    refine ((Lp.memLp (toValWeightedLpCLM (posPartAbove hk u))).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr h.q_pos).ne' ENNReal.ofReal_ne_top).congr ?_
    filter_upwards [coeFn_toValWeightedLpCLM (posPartAbove hk u),
      hac (posPartAbove_val_ae hk u)] with x hp hv
    rw [ENNReal.toReal_ofReal h.q_pos.le, hp, hv, Real.norm_eq_abs,
      abs_of_nonneg (le_max_right _ _)]
  have hint2 : Integrable (fun x ↦ ⟪rpowVec q (u.val x), max (u.val x - k) 0⟫) μa := by
    refine (integrable_rpowVec_inner_lp μa h.one_lt_q (toValWeightedLpCLM u)
      (toValWeightedLpCLM (posPartAbove hk u))).1.congr ?_
    filter_upwards [coeFn_toValWeightedLpCLM u, coeFn_toValWeightedLpCLM (posPartAbove hk u),
      hac (posPartAbove_val_ae hk u)] with x hu hp hv
    rw [hu, hp, hv]
  rw [h1, h2]
  refine integral_mono hint1 hint2 fun x ↦ ?_
  rcases le_or_gt (u.val x) k with hle | hgt
  · rw [max_eq_right (sub_nonpos.mpr hle), Real.zero_rpow h.q_pos.ne', inner_zero_right]
  · have hpos : 0 < u.val x - k := sub_pos.mpr hgt
    have hu_pos : 0 < u.val x := hk.trans_lt hgt
    rw [max_eq_left hpos.le, rpowVec_apply, smul_eq_mul, real_inner_eq_mul, Real.norm_eq_abs,
      abs_of_pos hu_pos]
    have hsplit_l : (u.val x - k) ^ q = (u.val x - k) * (u.val x - k) ^ (q - 1) := by
      calc (u.val x - k) ^ q = (u.val x - k) ^ ((q - 1) + 1) := by ring_nf
        _ = (u.val x - k) ^ (q - 1) * (u.val x - k) := Real.rpow_add_one hpos.ne' (q - 1)
        _ = (u.val x - k) * (u.val x - k) ^ (q - 1) := mul_comm _ _
    have hsplit_r : (u.val x - k) * (u.val x ^ (q - 2) * u.val x) =
        (u.val x - k) * u.val x ^ (q - 1) := by
      congr 1; rw [← Real.rpow_add_one hu_pos.ne']; ring_nf
    rw [hsplit_l, hsplit_r]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hpos.le (by linarith) (sub_pos.mpr h.one_lt_q).le) hpos.le

end StampacchiaLattice

/-! ### 5. Concrete non-vacuity realization on the unit ball in $\mathbb{R}^3$ -/

section Witness

local instance instIsDoublePhaseUnitBallThree :
    IsDoublePhase
      (volume.restrict
        ((⟨ball (0 : EuclideanSpace ℝ (Fin 3)) 1, isOpen_ball⟩ :
          Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))))
      2 3 (fun x ↦ ‖x‖ ^ 2) where
  one_lt_p := by norm_num
  p_le_q := by norm_num
  aestronglyMeasurable_weight := (continuous_norm.pow 2).aestronglyMeasurable
  weight_nonneg_ae := .of_forall fun _ ↦ sq_nonneg _

/-- Non-vacuity realization on the unit ball $B(0, 1) \subset \mathbb{R}^3$ with $p = 2 < q = 3$
and $a(x) = \|x\|^2$: `valPhi` and `gradPhi` are $C^1$, the nonconstant smooth function
$x \mapsto 1 + \|x\|^2$ lifts to a strictly positive element $u \in W^{1,\mathcal{H}}(B(0, 1))$
with `u^+ = u`, `u^- = 0`, `0 < doublePhaseOperator u u`, and boundary trace $2$ a.e. on
$\partial B(0, 1)$. -/
theorem doublePhaseOperators_unitBall_three :
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball 0 1, isOpen_ball⟩
    let a : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖x‖ ^ 2
    let hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 3))) :=
      (TauCeti.PDE.isBoundedCkHolderDomain_ball (d := 3) (k := 1) (γ := 0)
        (by omega) le_rfl le_rfl zero_le_one zero_lt_one 0).isBoundedLipschitzDomain
    ContDiff ℝ 1 (valPhi (Ω := Ω) (p := 2) (q := 3) (a := a)) ∧
      ContDiff ℝ 1 (gradPhi (Ω := Ω) (p := 2) (q := 3) (a := a)) ∧
      ∃ u : DoublePhaseW1H Ω 2 3 a,
        posPart u = u ∧ negPart u = 0 ∧ 0 < doublePhaseOperator u u ∧
          (let _ : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
           (boundaryTraceCLM hΩ (by omega) u : EuclideanSpace ℝ (Fin 3) → ℝ)
             =ᵐ[TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 3)))]
               fun _ ↦ 2) := by
  intro Ω a hΩ
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))
  let _ : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
  have ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, a x ≤ M := by
    refine ⟨1, zero_le_one, (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ ?_⟩
    change x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 at hx
    rw [mem_ball, dist_zero_right] at hx
    dsimp only [a]
    nlinarith [norm_nonneg x]
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 1 + ‖x‖ ^ 2
  have hf_cd : ContDiff ℝ 1 f := contDiff_const.add (contDiff_norm_sq ℝ)
  obtain ⟨u, huf_val, huf_grad⟩ := exists_of_contDiff (p := 2) (q := 3) (a := a) hΩ ha_bdd hf_cd
  have hval_nn : ∀ᵐ x ∂ν, 0 ≤ u.val x := huf_val.mono fun x hx ↦ by
    rw [hx]; dsimp only [f]; positivity
  have hpos_u : posPart u = u := posPart_eq_self_of_ae_nonneg hval_nn
  have hneg_u : negPart u = 0 := (negPart_eq_zero_iff_ae_nonneg u).mpr hval_nn
  have hgrad_ne : u.grad ≠ 0 := by
    intro h0
    have hgrad0 : (fun x : EuclideanSpace ℝ (Fin 3) ↦ ∇ f x) =ᵐ[ν] 0 := by
      have hz : ((0 : DoublePhaseLp (EuclideanSpace ℝ (Fin 3)) ν 2 3 a) :
          EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =ᵐ[ν] 0 :=
        DoublePhaseLp.coeFn_zero
      have h0g : (u.grad : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =ᵐ[ν] 0 :=
        h0 ▸ hz
      exact huf_grad.symm.trans h0g
    have hball_pos : 0 < ν (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
      have hne01 : (0 : EuclideanSpace ℝ (Fin 3)) ≠ EuclideanSpace.single 0 1 := fun he ↦ by
        simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) he
      have : Nontrivial (EuclideanSpace ℝ (Fin 3)) := ⟨⟨0, EuclideanSpace.single 0 1, hne01⟩⟩
      change 0 < (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) (ball 0 1)
      rw [Measure.restrict_apply measurableSet_ball, inter_self]
      exact Metric.measure_ball_pos volume 0 zero_lt_one
    have hgrad_eq : ∀ y : EuclideanSpace ℝ (Fin 3), ∇ f y = (2 : ℝ) • y := fun y ↦ by
      have hd : HasFDerivAt f ((2 : ℝ) • innerSL ℝ y) y := by
        convert (hasFDerivAt_const (1 : ℝ) y).add (hasStrictFDerivAt_norm_sq y).hasFDerivAt using 1
        simp [two_smul]
      rw [gradient, hd.fderiv, map_smul]
      congr 1
      exact ext_inner_right ℝ fun w ↦ by rw [InnerProductSpace.toDual_symm_apply]; rfl
    have hx_sub := ae_iff.mp hgrad0
    have hsubset : (ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {0}) ⊆
        {y : EuclideanSpace ℝ (Fin 3) | ∇ f y ≠ 0} := fun y ⟨_, hy0⟩ ↦ by
      rw [mem_ofPred_eq, hgrad_eq]; exact smul_ne_zero two_ne_zero hy0
    have hpos_set : ν (ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {0}) ≠ 0 := by
      intro hnull
      have hcov : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ (ball 0 1 \ {0}) ∪ {0} := fun y hy ↦ by
        by_cases hy0 : y = 0 <;> simp [hy, hy0]
      have hle : ν (ball 0 1) ≤ ν (ball 0 1 \ {0}) + ν {0} :=
        (measure_mono hcov).trans (measure_union_le _ _)
      have hsing : ν ({0} : Set (EuclideanSpace ℝ (Fin 3))) = 0 :=
        le_zero_iff.mp ((Measure.restrict_le_self : ν ≤ volume) _ |>.trans_eq
          (measure_singleton 0))
      rw [hnull, hsing, zero_add] at hle
      exact hball_pos.not_ge hle
    exact hpos_set (measure_mono_null hsubset hx_sub)
  have hdp_pos : 0 < doublePhaseOperator u u := by
    rw [doublePhaseOperator_apply_self]
    have hgp := gradPhi_nonneg u
    have hne0 : gradPhi u ≠ 0 := fun h0 ↦ hgrad_ne (gradPhi_eq_zero_iff.mp h0)
    linarith [lt_of_le_of_ne hgp hne0.symm, gradPhi_le_gradModular u]
  have htr : (boundaryTraceCLM hΩ (by omega) u : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 3)))]
      fun _ ↦ (2 : ℝ) := by
    have hcl : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
      hf_cd.continuous.continuousOn
    refine (boundaryTraceCLM_ae_eq_of_continuousOn hΩ (by omega) hcl huf_val).trans ?_
    have hae_fr : ∀ᵐ x ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
      exact ae_restrict_mem isClosed_frontier.measurableSet
    refine hae_fr.mono fun x hx ↦ ?_
    have hball_cl : frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) =
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := frontier_ball 0 zero_ne_one.symm
    change x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) at hx
    rw [hball_cl, mem_sphere_zero_iff_norm] at hx
    dsimp only [f]; rw [hx]; norm_num
  exact ⟨contDiff_valPhi, contDiff_gradPhi, u, hpos_u, hneg_u, hdp_pos, htr⟩

end Witness

end DoublePhaseW1H
end DoublePhase
