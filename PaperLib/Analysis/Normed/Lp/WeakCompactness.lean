/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.MeanInequalities
import PaperLib.MeasureTheory.Function.Lp.Dual

/-!
# Weak Sequential Compactness, Lower Semicontinuity, and Mazur's Lemma in $L^p$ Spaces

This module develops textbook-general functional-analytic compactness, lower semicontinuity,
strong–weak product pairing, and convex-combination approximation theorems for real Lebesgue
spaces $L^p(\mu)$ and finite-dimensional $L^2(\mu; \mathbb{R}^\iota)$ spaces, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Hölder integrability and integral pairing bounds for arbitrary conjugate exponents
  `Real.HolderConjugate p q`.
* Riesz representation of continuous linear functionals on `Lp ℝ (ENNReal.ofReal q) μ` over
  `σ`-finite measure spaces via `MeasureTheory.Lp.dualEquivOfHolderConjugate`.
* Weak sequential compactness in $L^p(\mu)$ over `σ`-finite separable measure spaces, set-integral
  lower semicontinuity, and strong-$L^q \times$ weak-$L^p$ product pairing convergence.
* Weak sequential compactness in $L^2(\mu)$ and $L^2(\mu; \mathbb{R}^\iota)$ over separable
  measure spaces, together with weighted and set-integral $L^2$ lower semicontinuity.
* Mazur's lemma in arbitrary real Hilbert spaces and its componentwise specialization to
  $L^2(\mu; \mathbb{R}^\iota)$.

## Main results

* `PaperLib.Analysis.Normed.Lp.integrable_mul_of_memLp_holderConjugate`
* `PaperLib.Analysis.Normed.Lp.abs_integral_mul_le_of_memLp_holderConjugate`
* `PaperLib.Analysis.Normed.Lp.exists_riesz_rep_lp_dual`
* `PaperLib.Analysis.Normed.Lp.exists_subseq_weak_lp`
* `PaperLib.Analysis.Normed.Lp.weak_lp_setIntegral_lsc`
* `PaperLib.Analysis.Normed.Lp.tendsto_integral_mul_of_weak_lp_strong_lq`
* `PaperLib.Analysis.Normed.Lp.exists_subseq_weak_l2`
* `PaperLib.Analysis.Normed.Lp.sum_sq_weighted_lsc`
* `PaperLib.Analysis.Normed.Lp.sum_sq_setIntegral_lsc`
* `PaperLib.Analysis.Normed.Lp.exists_subseq_weak_l2_pi`
* `PaperLib.Analysis.Normed.Lp.exists_convex_comb_hilbert_close`
* `PaperLib.Analysis.Normed.Lp.exists_convex_comb_l2_pi_close`

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2010 (`doi:10.1007/978-0-387-70914-7`).
* K. Yosida, *Functional Analysis*, Springer, 1965 (`doi:10.1007/978-3-642-52814-9`).
* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., American Mathematical Society, 2001
  (`doi:10.1090/gsm/014`).
* W. F. Eberlein, *Weak Compactness in Banach Spaces*, Proc. Natl. Acad. Sci. 33 (1947), 51–53
  (`doi:10.1073/pnas.33.3.51`).
* S. Mazur, *Über konvexe Mengen in linearen normierten Räumen*, Studia Math. 4 (1933), 70–84
  (`doi:10.4064/sm-4-1-70-84`).

## Tags

weak compactness, Lp space, Riesz representation, lower semicontinuity, Mazur lemma
-/

public section

noncomputable section

namespace PaperLib.Analysis.Normed.Lp

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal RealInnerProductSpace

/-! ### Private exponent and $L^p$ norm helpers -/

private lemma ofReal_ne_zero_of_pos {p : ℝ} (hp : 0 < p) : ENNReal.ofReal p ≠ 0 := by
  rw [ne_eq, ENNReal.ofReal_eq_zero]
  linarith

private lemma one_le_ofReal_of_one_le {p : ℝ} (hp : 1 ≤ p) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hp

private lemma ennreal_holderConjugate_of_real {p q : ℝ} (hpq : Real.HolderConjugate p q) :
    (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := by
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos hpq.pos, ← ENNReal.ofReal_inv_of_pos hpq.symm.pos,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hpq.pos.le) (inv_nonneg.mpr hpq.symm.pos.le),
    hpq.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]

private lemma memLp_ofReal_iff_integrable_abs_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} (hp : 0 < p) {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    MemLp f (ENNReal.ofReal p) μ ↔ Integrable (fun x ↦ |f x| ^ p) μ := by
  have h := integrable_norm_rpow_iff hf (ofReal_ne_zero_of_pos hp) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at h
  simpa only [Real.norm_eq_abs] using h.symm

private lemma norm_Lp_ofReal_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 ≤ p) (h : Lp ℝ (ENNReal.ofReal p) μ) :
    ‖h‖ ^ p = ∫ x, |h x| ^ p ∂μ := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hnorm : ‖h‖ = (∫ x, |h x| ^ p ∂μ) ^ (1 / p) := by
    rw [Lp.norm_def, toReal_eLpNorm]
    have h1 := lpNorm_eq_integral_norm_rpow_toReal (μ := μ)
      (ofReal_ne_zero_of_pos hp0) ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable h)
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    simpa only [Real.norm_eq_abs, one_div] using h1
  have hnn : 0 ≤ ∫ x, |h x| ^ p ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [hnorm, ← Real.rpow_mul hnn, one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one]

private lemma norm_Lp_ofReal_eq_integral_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 ≤ p) (h : Lp ℝ (ENNReal.ofReal p) μ) :
    ‖h‖ = (∫ x, |h x| ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_le hp⟩
  rw [← norm_Lp_ofReal_rpow hp h, ← Real.rpow_mul (norm_nonneg h), one_div,
    mul_inv_cancel₀ hp0.ne', Real.rpow_one]

private lemma mul_sign_rpow_sub_one {p : ℝ} (hp : 1 < p) (r : ℝ) :
    r * ((if 0 ≤ r then (1 : ℝ) else -1) * |r| ^ (p - 1)) = |r| ^ p := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  by_cases hr : r = 0
  · simp [hr, Real.zero_rpow hp0.ne', Real.zero_rpow hp1.ne']
  · have hpos : 0 < |r| := abs_pos.mpr hr
    have hmul : r * (if 0 ≤ r then (1 : ℝ) else -1) = |r| := by
      by_cases h0 : 0 ≤ r
      · simp [h0, abs_of_nonneg h0]
      · simp [h0, abs_of_neg (lt_of_not_ge h0)]
    calc r * ((if 0 ≤ r then (1 : ℝ) else -1) * |r| ^ (p - 1))
        = (r * (if 0 ≤ r then (1 : ℝ) else -1)) * |r| ^ (p - 1) := by ring
      _ = |r| * |r| ^ (p - 1) := by rw [hmul]
      _ = |r| ^ (1 : ℝ) * |r| ^ (p - 1) := by rw [Real.rpow_one]
      _ = |r| ^ (1 + (p - 1)) := (Real.rpow_add hpos _ _).symm
      _ = |r| ^ p := by ring_nf

/-! ### Hölder pairing and $L^p$–$L^q$ Riesz representation -/

section HolderAndRiesz

/-- Pointwise product of functions in Hölder-conjugate Lebesgue spaces $L^p(\mu)$ and $L^q(\mu)$
is $\mu$-integrable. -/
theorem integrable_mul_of_memLp_holderConjugate {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q : ℝ} (hpq : Real.HolderConjugate p q) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    Integrable (fun x ↦ f x * g x) μ := by
  refine ⟨hf.aestronglyMeasurable.mul hg.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (∫⁻ x, ‖f x * g x‖ₑ ∂μ) = ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ :=
    lintegral_congr fun x ↦ by simp [eNorm_mul]
  rw [heq]
  have hle := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    hf.aestronglyMeasurable.eNorm hg.aestronglyMeasurable.eNorm
  refine hle.trans_lt (ENNReal.mul_lt_top ?_ ?_)
  · have h1 := hf.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ofReal_ne_zero_of_pos hpq.pos)
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hpq.pos.le] at h1
    simpa only [one_div] using h1
  · have h2 := hg.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ofReal_ne_zero_of_pos hpq.symm.pos)
      ENNReal.ofReal_ne_top hg.aestronglyMeasurable, ENNReal.toReal_ofReal hpq.symm.pos.le] at h2
    simpa only [one_div] using h2

/-- Hölder's inequality for the real integral pairing of $f \in L^p(\mu)$ and $g \in L^q(\mu)$
with conjugate exponents `Real.HolderConjugate p q`. -/
theorem abs_integral_mul_le_of_memLp_holderConjugate {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q : ℝ} (hpq : Real.HolderConjugate p q) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    |∫ x, f x * g x ∂μ| ≤
      (∫ x, |f x| ^ p ∂μ) ^ (1 / p) * (∫ x, |g x| ^ q ∂μ) ^ (1 / q) := by
  have h := integral_mul_norm_le_Lp_mul_Lq hpq hf hg
  calc |∫ x, f x * g x ∂μ|
      ≤ ∫ x, ‖f x * g x‖ ∂μ := abs_integral_le_integral_abs
    _ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := integral_congr_ae (Eventually.of_forall fun _ ↦ norm_mul _ _)
    _ ≤ (∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p) * (∫ x, ‖g x‖ ^ q ∂μ) ^ (1 / q) := h
    _ = (∫ x, |f x| ^ p ∂μ) ^ (1 / p) * (∫ x, |g x| ^ q ∂μ) ^ (1 / q) := by
          simp only [Real.norm_eq_abs]

/-- Riesz representation of continuous linear functionals on `Lp ℝ (ENNReal.ofReal q) μ` over
any `σ`-finite measure space for conjugate exponents `Real.HolderConjugate p q`. -/
theorem exists_riesz_rep_lp_dual {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {p q : ℝ} (hpq : Real.HolderConjugate p q)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q)]
    (Λ : StrongDual ℝ (Lp ℝ (ENNReal.ofReal q) μ)) :
    ∃ f : α → ℝ, Measurable f ∧ MemLp f (ENNReal.ofReal p) μ ∧
      (∫ x, |f x| ^ p ∂μ) = ‖Λ‖ ^ p ∧
      ∀ h : Lp ℝ (ENNReal.ofReal q) μ, Λ h = ∫ x, f x * (h : α → ℝ) x ∂μ := by
  have h1p : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_le hpq.lt.le⟩
  have henn : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) :=
    ennreal_holderConjugate_of_real hpq
  let e := MeasureTheory.Lp.dualEquivOfHolderConjugate ℝ μ
    (ENNReal.ofReal p) (ENNReal.ofReal q) ENNReal.ofReal_ne_top
  let G : Lp ℝ (ENNReal.ofReal p) μ := e.symm Λ
  let f : α → ℝ := (Lp.aestronglyMeasurable G).mk G
  have hf_meas : Measurable f := (Lp.aestronglyMeasurable G).stronglyMeasurable_mk.measurable
  have hf_ae : (G : α → ℝ) =ᵐ[μ] f := (Lp.aestronglyMeasurable G).ae_eq_mk
  have hf_lp : MemLp f (ENNReal.ofReal p) μ := (Lp.memLp G).ae_eq hf_ae
  have hnorm_G : ‖G‖ = ‖Λ‖ := by
    simpa only [G] using e.symm.norm_map Λ
  have hint_eq : ∫ x, |f x| ^ p ∂μ = ‖Λ‖ ^ p := by
    have hae_pow : (fun x ↦ |f x| ^ p) =ᵐ[μ] fun x ↦ |(G : α → ℝ) x| ^ p :=
      hf_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx]
    rw [integral_congr_ae hae_pow, ← norm_Lp_ofReal_rpow hpq.lt.le G, hnorm_G]
  refine ⟨f, hf_meas, hf_lp, hint_eq, fun h ↦ ?_⟩
  have hrep : ∫ x, (G : α → ℝ) x * (h : α → ℝ) x ∂μ = Λ h :=
    MeasureTheory.Lp.integral_dualEquivOfHolderConjugate_symm_mul ENNReal.ofReal_ne_top Λ h
  rw [← hrep]
  refine integral_congr_ae ?_
  filter_upwards [hf_ae] with x hx
  rw [hx]

end HolderAndRiesz

/-! ### Weak sequential compactness, LSC, and strong–weak pairing in $L^p(\mu)$ -/

section WeakCompactLp

private def toDualLq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ} (hpq : Real.HolderConjugate p q) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q)]
    (f : α → ℝ) (hf : MemLp f (ENNReal.ofReal p) μ) :
    StrongDual ℝ (Lp ℝ (ENNReal.ofReal q) μ) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ∫ x, f x * (h : α → ℝ) x ∂μ
      map_add' := fun h₁ h₂ ↦ by
        have h1 := integrable_mul_of_memLp_holderConjugate hpq hf (Lp.memLp h₁)
        have h2 := integrable_mul_of_memLp_holderConjugate hpq hf (Lp.memLp h₂)
        have heq : (fun x ↦ f x * ((h₁ + h₂ : Lp ℝ (ENNReal.ofReal q) μ) : α → ℝ) x) =ᵐ[μ]
            fun x ↦ f x * (h₁ : α → ℝ) x + f x * (h₂ : α → ℝ) x := by
          filter_upwards [Lp.coeFn_add h₁ h₂] with x hx
          rw [hx, Pi.add_apply, mul_add]
        rw [integral_congr_ae heq, integral_add h1 h2]
      map_smul' := fun c h ↦ by
        have heq : (fun x ↦ f x * ((c • h : Lp ℝ (ENNReal.ofReal q) μ) : α → ℝ) x) =ᵐ[μ]
            fun x ↦ c * (f x * (h : α → ℝ) x) := by
          filter_upwards [Lp.coeFn_smul c h] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae heq, integral_const_mul]; rfl }
    ((∫ x, |f x| ^ p ∂μ) ^ (1 / p))
    (fun h ↦ by
      change |∫ x, f x * (h : α → ℝ) x ∂μ| ≤ _
      simpa only [norm_Lp_ofReal_eq_integral_rpow hpq.symm.lt.le h] using
        abs_integral_mul_le_of_memLp_holderConjugate hpq hf (Lp.memLp h))

private lemma norm_toDualLq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ} (hpq : Real.HolderConjugate p q) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q)]
    (f : α → ℝ) (hf : MemLp f (ENNReal.ofReal p) μ) :
    ‖toDualLq hpq f hf‖ ≤ (∫ x, |f x| ^ p ∂μ) ^ (1 / p) := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _) fun h ↦ ?_
  change |∫ x, f x * (h : α → ℝ) x ∂μ| ≤ _
  simpa only [norm_Lp_ofReal_eq_integral_rpow hpq.symm.lt.le h] using
    abs_integral_mul_le_of_memLp_holderConjugate hpq hf (Lp.memLp h)

/-- Sequential weak compactness in $L^p(\mu)$ on a `σ`-finite separable measure space for
arbitrary Hölder-conjugate exponents `Real.HolderConjugate p q`. -/
theorem exists_subseq_weak_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] [IsSeparable μ] {p q : ℝ} (hpq : Real.HolderConjugate p q)
    {f : ℕ → α → ℝ} {C : ℝ}
    (hf_m : ∀ k, AEStronglyMeasurable (f k) μ)
    (hf_int : ∀ k, Integrable (fun x ↦ |f k x| ^ p) μ)
    (hbd : ∀ k, ∫ x, |f k x| ^ p ∂μ ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : α → ℝ), StrictMono φ ∧
      AEStronglyMeasurable g μ ∧
      Integrable (fun x ↦ |g x| ^ p) μ ∧
      (∫ x, |g x| ^ p ∂μ) ≤ C ∧
      ∀ h : α → ℝ, MemLp h (ENNReal.ofReal q) μ →
        Tendsto (fun k ↦ ∫ x, f (φ k) x * h x ∂μ) atTop (𝓝 (∫ x, g x * h x ∂μ)) := by
  have hC : 0 ≤ C :=
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _).trans (hbd 0)
  have h1q : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q) := ⟨one_le_ofReal_of_one_le hpq.symm.lt.le⟩
  have hqtop : Fact (ENNReal.ofReal q ≠ ∞) := ⟨ENNReal.ofReal_ne_top⟩
  have _ : SecondCountableTopology (Lp ℝ (ENNReal.ofReal q) μ) := Lp.SecondCountableTopology
  have hf_lp : ∀ k, MemLp (f k) (ENNReal.ofReal p) μ := fun k ↦
    (memLp_ofReal_iff_integrable_abs_rpow hpq.pos (hf_m k)).mpr (hf_int k)
  let R : ℝ := C ^ (1 / p)
  let L : ℕ → WeakDual ℝ (Lp ℝ (ENNReal.ofReal q) μ) := fun k ↦
    StrongDual.toWeakDual (toDualLq hpq (f k) (hf_lp k))
  have hmem : ∀ k, L k ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R := by
    intro k
    change dist (toDualLq hpq (f k) (hf_lp k)) 0 ≤ R
    rw [dist_zero_right]
    refine (norm_toDualLq_le hpq (f k) (hf_lp k)).trans ?_
    exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (hbd k) (one_div_nonneg.mpr hpq.pos.le)
  have hcp := WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (E := Lp ℝ (ENNReal.ofReal q) μ) 0 R
  obtain ⟨y', hy'_mem, φ, hφ_mono, htend⟩ := hcp hmem
  have hy_norm : ‖y'.toStrongDual‖ ≤ R := by
    have h1 : dist y'.toStrongDual 0 ≤ R := hy'_mem
    rwa [dist_zero_right] at h1
  obtain ⟨g, hg_meas, hg_lp, hg_eq, hrep⟩ := exists_riesz_rep_lp_dual (μ := μ) hpq y'.toStrongDual
  have hg_int : Integrable (fun x ↦ |g x| ^ p) μ :=
    (memLp_ofReal_iff_integrable_abs_rpow hpq.pos hg_meas.aestronglyMeasurable).mp hg_lp
  have hC_le : ∫ x, |g x| ^ p ∂μ ≤ C := by
    rw [hg_eq]
    calc ‖y'.toStrongDual‖ ^ p
        ≤ R ^ p := Real.rpow_le_rpow (norm_nonneg _) hy_norm hpq.pos.le
      _ = C := by
          dsimp only [R]
          rw [← Real.rpow_mul hC, one_div, inv_mul_cancel₀ hpq.pos.ne', Real.rpow_one]
  refine ⟨φ, g, hφ_mono, hg_meas.aestronglyMeasurable, hg_int, hC_le, fun h hh ↦ ?_⟩
  let H : Lp ℝ (ENNReal.ofReal q) μ := hh.toLp h
  have hev : Tendsto (fun k ↦ (L (φ k)) H) atTop (𝓝 (y' H)) :=
    ((WeakDual.eval_continuous H).tendsto y').comp htend
  have hL_eq : ∀ k, (L (φ k)) H = ∫ x, f (φ k) x * h x ∂μ := by
    intro k
    change ∫ x, f (φ k) x * (H : α → ℝ) x ∂μ = ∫ x, f (φ k) x * h x ∂μ
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp] with x hx; rw [hx]
  have hy_eq : y' H = ∫ x, g x * h x ∂μ := by
    change y'.toStrongDual H = _
    rw [hrep H]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp] with x hx; rw [hx]
  rw [hy_eq] at hev
  exact hev.congr hL_eq

/-- Set-integral lower semicontinuity of $\int_E |f|^p\,d\mu$ under weak $L^p(\mu)$ convergence
for arbitrary Hölder-conjugate exponents `Real.HolderConjugate p q`. -/
theorem weak_lp_setIntegral_lsc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ} (hpq : Real.HolderConjugate p q)
    {f : ℕ → α → ℝ} {g : α → ℝ} {E : Set α} {c : ℝ}
    (hE : MeasurableSet E)
    (hf_m : ∀ k, AEStronglyMeasurable (f k) μ)
    (hf_int : ∀ k, Integrable (fun x ↦ |f k x| ^ p) μ)
    (hg_m : AEStronglyMeasurable g μ)
    (hg_int : Integrable (fun x ↦ |g x| ^ p) μ)
    (hweak : ∀ h : α → ℝ, MemLp h (ENNReal.ofReal q) μ →
      Tendsto (fun k ↦ ∫ x, f k x * h x ∂μ) atTop (𝓝 (∫ x, g x * h x ∂μ)))
    (hle : ∀ᶠ k in atTop, ∫ x in E, |f k x| ^ p ∂μ ≤ c) :
    ∫ x in E, |g x| ^ p ∂μ ≤ c := by
  classical
  have hc : 0 ≤ c := by
    obtain ⟨k, hk⟩ := hle.exists
    exact (setIntegral_nonneg hE fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _).trans hk
  have hpq_mul : (p - 1) * q = p := by
    have hinv := hpq.inv_add_inv_eq_one
    have hp0 : p ≠ 0 := hpq.pos.ne'
    have hq0 : q ≠ 0 := hpq.symm.pos.ne'
    field_simp [hp0, hq0] at hinv
    linarith
  let gm : α → ℝ := hg_m.mk g
  have hgm_m : Measurable gm := hg_m.stronglyMeasurable_mk.measurable
  have hgm_abs_m : Measurable (fun x ↦ |gm x|) := continuous_abs.measurable.comp hgm_m
  have hgm_ae : g =ᵐ[μ] gm := hg_m.ae_eq_mk
  let ψ : α → ℝ := E.indicator fun z ↦ (if 0 ≤ gm z then (1 : ℝ) else -1) * |gm z| ^ (p - 1)
  have hψ_m : Measurable ψ :=
    ((Measurable.ite (measurableSet_le measurable_const hgm_m)
      measurable_const measurable_const).mul (hgm_abs_m.pow_const _)).indicator hE
  have hψ_pow : ∀ z, |ψ z| ^ q = E.indicator (fun z ↦ |gm z| ^ p) z := by
    intro z; dsimp only [ψ]
    by_cases hz : z ∈ E
    · simp only [hz, Set.indicator_of_mem]
      have habs : |(if 0 ≤ gm z then (1 : ℝ) else -1) * |gm z| ^ (p - 1)| =
          |gm z| ^ (p - 1) := by
        split_ifs <;> simp [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      rw [habs, ← Real.rpow_mul (abs_nonneg _), hpq_mul]
    · simp [hz, Real.zero_rpow hpq.symm.pos.ne']
  have hgm_intp : Integrable (fun z ↦ |gm z| ^ p) μ :=
    hg_int.congr (hgm_ae.mono fun z hz ↦ by dsimp only; rw [hz])
  have hψ_lp : MemLp ψ (ENNReal.ofReal q) μ := by
    refine (memLp_ofReal_iff_integrable_abs_rpow hpq.symm.pos hψ_m.aestronglyMeasurable).mpr ?_
    simp_rw [hψ_pow]
    exact hgm_intp.indicator hE
  let I : ℝ := ∫ z in E, |gm z| ^ p ∂μ
  have hI_eq_g : ∫ z in E, |g z| ^ p ∂μ = I :=
    setIntegral_congr_ae hE (hgm_ae.mono fun z hz _ ↦ by rw [hz])
  rw [hI_eq_g]
  have hI_nn : 0 ≤ I := setIntegral_nonneg hE fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hgψ_eq : ∫ z, g z * ψ z ∂μ = I := by
    have hae : (fun z ↦ g z * ψ z) =ᵐ[μ] fun z ↦ E.indicator (fun z ↦ |gm z| ^ p) z := by
      filter_upwards [hgm_ae] with z hz
      rw [hz]; dsimp only [ψ]
      by_cases hze : z ∈ E
      · simp only [hze, Set.indicator_of_mem]
        exact mul_sign_rpow_sub_one hpq.lt (gm z)
      · simp [hze]
    rw [integral_congr_ae hae, integral_indicator hE]
  have hbound : ∀ᶠ k in atTop, ∫ z, f k z * ψ z ∂μ ≤ c ^ (1 / p) * I ^ (1 / q) := by
    refine hle.mono fun k hk ↦ ?_
    have heq_k : ∫ z, f k z * ψ z ∂μ = ∫ z in E, f k z * ψ z ∂μ := by
      rw [← integral_indicator hE]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ E <;> simp [hz, ψ]
    rw [heq_k]
    have hfk_lp : MemLp (f k) (ENNReal.ofReal p) (μ.restrict E) :=
      ((memLp_ofReal_iff_integrable_abs_rpow hpq.pos (hf_m k)).mpr (hf_int k)).restrict E
    have hψk_lp : MemLp ψ (ENNReal.ofReal q) (μ.restrict E) := hψ_lp.restrict E
    have hholder := abs_integral_mul_le_of_memLp_holderConjugate hpq hfk_lp hψk_lp
    have hψE : ∫ z in E, |ψ z| ^ q ∂μ = I := by
      rw [← integral_indicator hE]
      refine (integral_congr_ae (Eventually.of_forall fun z ↦ ?_)).trans
        (integral_indicator (f := fun z ↦ |gm z| ^ p) hE)
      by_cases hz : z ∈ E <;> simp [hz, hψ_pow]
    rw [hψE] at hholder
    refine (le_abs_self _).trans (hholder.trans ?_)
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (setIntegral_nonneg hE fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hk (one_div_nonneg.mpr hpq.pos.le))
      (Real.rpow_nonneg hI_nn _)
  have hI_le : I ≤ c ^ (1 / p) * I ^ (1 / q) := by
    have ht := hweak ψ hψ_lp
    rw [hgψ_eq] at ht
    exact le_of_tendsto ht hbound
  by_cases h0 : I = 0
  · rw [h0]; exact hc
  · have hpos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm h0)
    have hIp : I ^ (1 / p) ≤ c ^ (1 / p) := by
      have hmul : I ^ (1 / p) * I ^ (1 / q) = I := by
        rw [← Real.rpow_add hpos, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
      have hposq : 0 < I ^ (1 / q) := Real.rpow_pos_of_pos hpos _
      nlinarith [hmul, hI_le]
    calc I = (I ^ (1 / p)) ^ p := by
            rw [← Real.rpow_mul hpos.le, one_div, inv_mul_cancel₀ hpq.pos.ne', Real.rpow_one]
      _ ≤ (c ^ (1 / p)) ^ p :=
            Real.rpow_le_rpow (Real.rpow_nonneg hpos.le _) hIp hpq.pos.le
      _ = c := by
            rw [← Real.rpow_mul hc, one_div, inv_mul_cancel₀ hpq.pos.ne', Real.rpow_one]

/-- Strong $L^q(\mu) \times$ weak $L^p(\mu)$ product pairing convergence for arbitrary
Hölder-conjugate exponents `Real.HolderConjugate p q`. -/
theorem tendsto_integral_mul_of_weak_lp_strong_lq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q : ℝ} (hpq : Real.HolderConjugate p q)
    {f : ℕ → α → ℝ} {g : α → ℝ} {h : ℕ → α → ℝ} {h₀ : α → ℝ} {C : ℝ}
    (hf_m : ∀ k, AEStronglyMeasurable (f k) μ)
    (hf_int : ∀ k, Integrable (fun z ↦ |f k z| ^ p) μ)
    (hf_bd : ∀ᶠ k in atTop, ∫ z, |f k z| ^ p ∂μ ≤ C)
    (hweak : ∀ ψ : α → ℝ, MemLp ψ (ENNReal.ofReal q) μ →
      Tendsto (fun k ↦ ∫ z, f k z * ψ z ∂μ) atTop (𝓝 (∫ z, g z * ψ z ∂μ)))
    (hh_lp : ∀ k, MemLp (h k) (ENNReal.ofReal q) μ)
    (hh₀_lp : MemLp h₀ (ENNReal.ofReal q) μ)
    (hh_tend : Tendsto (fun k ↦ ∫ z, |h k z - h₀ z| ^ q ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ z, f k z * h k z ∂μ) atTop (𝓝 (∫ z, g z * h₀ z ∂μ)) := by
  have h1 := hweak h₀ hh₀_lp
  have hdiff_tend : Tendsto (fun k ↦ ∫ z, f k z * (h k z - h₀ z) ∂μ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hdom : Tendsto (fun k ↦ C ^ (1 / p) *
        (∫ z, |h k z - h₀ z| ^ q ∂μ) ^ (1 / q)) atTop (𝓝 0) := by
      have hq_nn : (0 : ℝ) ≤ 1 / q := one_div_nonneg.mpr hpq.symm.pos.le
      have ht := ((Real.continuous_rpow_const hq_nn).continuousAt.tendsto
        |>.comp hh_tend).const_mul (C ^ (1 / p))
      simpa [Real.zero_rpow (inv_ne_zero hpq.symm.pos.ne')] using ht
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hf_bd.and ((tendsto_order.mp hdom).2 ε hε))
    refine ⟨N, fun k hk ↦ ?_⟩
    obtain ⟨hbd_k, hlt_k⟩ := hN k hk
    rw [Real.dist_eq, sub_zero]
    have hfk_lp : MemLp (f k) (ENNReal.ofReal p) μ :=
      (memLp_ofReal_iff_integrable_abs_rpow hpq.pos (hf_m k)).mpr (hf_int k)
    have hd_lp : MemLp (fun z ↦ h k z - h₀ z) (ENNReal.ofReal q) μ := (hh_lp k).sub hh₀_lp
    calc |∫ z, f k z * (h k z - h₀ z) ∂μ|
        ≤ (∫ z, |f k z| ^ p ∂μ) ^ (1 / p) * (∫ z, |h k z - h₀ z| ^ q ∂μ) ^ (1 / q) :=
          abs_integral_mul_le_of_memLp_holderConjugate hpq hfk_lp hd_lp
      _ ≤ C ^ (1 / p) * (∫ z, |h k z - h₀ z| ^ q ∂μ) ^ (1 / q) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
              hbd_k (one_div_nonneg.mpr hpq.pos.le))
            (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
      _ < ε := hlt_k
  have hsum := h1.add hdiff_tend
  rw [add_zero] at hsum
  refine hsum.congr fun k ↦ ?_
  have hfk_lp : MemLp (f k) (ENNReal.ofReal p) μ :=
    (memLp_ofReal_iff_integrable_abs_rpow hpq.pos (hf_m k)).mpr (hf_int k)
  have i1 := integrable_mul_of_memLp_holderConjugate hpq hfk_lp hh₀_lp
  have i2 : Integrable (fun z ↦ f k z * (h k z - h₀ z)) μ :=
    integrable_mul_of_memLp_holderConjugate hpq hfk_lp ((hh_lp k).sub hh₀_lp)
  rw [← integral_add i1 i2]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ by ring)

end WeakCompactLp

/-! ### Weak sequential compactness and weighted LSC in $L^2(\mu; \mathbb{R}^\iota)$ -/

section WeakCompactL2

private lemma norm_sq_Lp2_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  have hin : ⟪hf.toLp f, hf.toLp f⟫ = ‖hf.toLp f‖ ^ 2 := real_inner_self_eq_norm_sq _
  rw [← hin, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, sq]

private lemma inner_Lp2_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Sequential weak compactness in $L^2(\mu)$ on a separable measure space. -/
theorem exists_subseq_weak_l2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsSeparable μ] {f : ℕ → α → ℝ} {C : ℝ}
    (hf : ∀ k, MemLp (f k) 2 μ) (hbd : ∀ k, ∫ x, (f k x) ^ 2 ∂μ ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : α → ℝ), StrictMono φ ∧ MemLp g 2 μ ∧
      (∫ x, (g x) ^ 2 ∂μ) ≤ C ∧
      ∀ h : α → ℝ, MemLp h 2 μ →
        Tendsto (fun k ↦ ∫ x, f (φ k) x * h x ∂μ) atTop (𝓝 (∫ x, g x * h x ∂μ)) := by
  have hC : 0 ≤ C := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hbd 0)
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have _ : SecondCountableTopology (Lp ℝ 2 μ) := Lp.SecondCountableTopology
  let F : ℕ → Lp ℝ 2 μ := fun k ↦ (hf k).toLp (f k)
  let L : ℕ → WeakDual ℝ (Lp ℝ 2 μ) := fun k ↦
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) (F k))
  let R : ℝ := Real.sqrt C
  have hmem : ∀ k, L k ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R := by
    intro k
    change dist (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) (F k)) 0 ≤ R
    rw [dist_zero_right, LinearIsometryEquiv.norm_map]
    refine Real.le_sqrt_of_sq_le ?_
    change ‖(hf k).toLp (f k)‖ ^ 2 ≤ C
    rw [norm_sq_Lp2_eq (hf k)]
    exact hbd k
  have hcp := WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (E := Lp ℝ 2 μ) 0 R
  obtain ⟨y', hy'_mem, φ, hφ_mono, htend⟩ := hcp hmem
  let G : Lp ℝ 2 μ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm y'.toStrongDual
  let g : α → ℝ := (G : α → ℝ)
  have hg_lp : MemLp g 2 μ := Lp.memLp G
  have hg_sq : ∫ x, (g x) ^ 2 ∂μ ≤ C := by
    have hnorm : ‖G‖ ≤ R := by
      have h1 : dist y'.toStrongDual 0 ≤ R := hy'_mem
      rw [dist_zero_right] at h1
      simpa only [G, LinearIsometryEquiv.norm_map] using h1
    have hsq : ‖G‖ ^ 2 ≤ C := by
      have := sq_le_sq' (by linarith [norm_nonneg G, Real.sqrt_nonneg C]) hnorm
      rwa [Real.sq_sqrt hC] at this
    have heq : ‖G‖ ^ 2 = ∫ x, (g x) ^ 2 ∂μ := by
      have hin : ⟪G, G⟫ = ‖G‖ ^ 2 := real_inner_self_eq_norm_sq G
      rw [← hin, L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, sq]
    linarith
  refine ⟨φ, g, hφ_mono, hg_lp, hg_sq, fun h hh ↦ ?_⟩
  let H : Lp ℝ 2 μ := hh.toLp h
  have hev : Tendsto (fun k ↦ (L (φ k)) H) atTop (𝓝 (y' H)) :=
    ((WeakDual.eval_continuous H).tendsto y').comp htend
  refine hev.congr' ?_ |>.trans ?_
  · refine Eventually.of_forall fun k ↦ ?_
    change ⟪F (φ k), H⟫ = ∫ x, f (φ k) x * h x ∂μ
    exact inner_Lp2_eq (hf (φ k)) hh
  · have hlim : y' H = ∫ x, g x * h x ∂μ := by
      change (y'.toStrongDual) H = _
      have hG : (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)) G = y'.toStrongDual :=
        (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).apply_symm_apply _
      rw [← hG]
      change ⟪G, H⟫ = _
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hh.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hlim]

private lemma exists_subseq_weak_l2_fin {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsSeparable μ] :
    ∀ (n : ℕ) (f : Fin n → ℕ → α → ℝ) (C : ℝ),
      (∀ i k, MemLp (f i k) 2 μ) → (∀ i k, ∫ x, (f i k x) ^ 2 ∂μ ≤ C) →
      ∃ (φ : ℕ → ℕ) (g : Fin n → α → ℝ), StrictMono φ ∧ (∀ i, MemLp (g i) 2 μ) ∧
        ∀ i (h : α → ℝ), MemLp h 2 μ →
          Tendsto (fun k ↦ ∫ x, f i (φ k) x * h x ∂μ) atTop (𝓝 (∫ x, g i x * h x ∂μ))
  | 0, _, _, _, _ =>
      ⟨id, fun i ↦ Fin.elim0 i, strictMono_id, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | n + 1, f, C, hf, hbd => by
      obtain ⟨ψ, g₀, hψ_mono, hg₀_lp, hψ_tend⟩ := exists_subseq_weak_l2_fin n
        (fun i k ↦ f i.castSucc k) C (fun i k ↦ hf i.castSucc k) (fun i k ↦ hbd i.castSucc k)
      obtain ⟨ρ, gl, hρ_mono, hgl_lp, _, hρ_tend⟩ := exists_subseq_weak_l2
        (fun k ↦ hf (Fin.last n) (ψ k)) (fun k ↦ hbd (Fin.last n) (ψ k))
      refine ⟨ψ ∘ ρ, Fin.snoc g₀ gl, hψ_mono.comp hρ_mono, fun i ↦ ?_, fun i h hh ↦ ?_⟩
      · refine Fin.lastCases ?_ ?_ i
        · simpa using hgl_lp
        · intro j; simpa using hg₀_lp j
      · refine Fin.lastCases ?_ ?_ i
        · simpa using hρ_tend h hh
        · intro j
          simp only [Fin.snoc_castSucc, Function.comp_apply]
          exact (hψ_tend j h hh).comp hρ_mono.tendsto_atTop

private lemma memLp_pi_coord {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α}
    {G : α → ι → ℝ} (hGm : AEStronglyMeasurable G μ)
    (hGint : Integrable (fun z ↦ ∑ i : ι, G z i ^ 2) μ) (i : ι) :
    MemLp (fun z ↦ G z i) 2 μ := by
  have hm : AEStronglyMeasurable (fun z ↦ G z i) μ :=
    (continuous_apply i).comp_aestronglyMeasurable hGm
  refine (memLp_two_iff_integrable_sq hm).mpr ?_
  refine hGint.mono' (hm.pow 2) (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact Finset.single_le_sum (f := fun j ↦ G z j ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- Weighted lower semicontinuity of $\sum_{i \in \iota} (G(z)_i)^2$ under componentwise weak
$L^2(\mu)$ convergence for any finite index type `ι`. -/
theorem sum_sq_weighted_lsc {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α}
    {G : ℕ → α → ι → ℝ} {H : α → ι → ℝ} {w : α → ℝ} {M_w : ℝ} {a : ℕ → ℝ} {L : ℝ}
    (hGm : ∀ k, AEStronglyMeasurable (G k) μ)
    (hGint : ∀ k, Integrable (fun z ↦ ∑ i : ι, G k z i ^ 2) μ)
    (hHm : AEStronglyMeasurable H μ)
    (hHint : Integrable (fun z ↦ ∑ i : ι, H z i ^ 2) μ)
    (hweak : ∀ i : ι, ∀ h : α → ℝ, MemLp h 2 μ →
      Tendsto (fun k ↦ ∫ z, G k z i * h z ∂μ) atTop (𝓝 (∫ z, H z i * h z ∂μ)))
    (hw_m : AEStronglyMeasurable w μ) (hw_nn : ∀ᵐ z ∂μ, 0 ≤ w z)
    (hw_bd : ∀ᵐ z ∂μ, w z ≤ M_w)
    (ha : Tendsto a atTop (𝓝 L))
    (hle : ∀ᶠ k in atTop, ∫ z, w z * (∑ i : ι, G k z i ^ 2) ∂μ ≤ a k) :
    ∫ z, w z * (∑ i : ι, H z i ^ 2) ∂μ ≤ L := by
  let M : ℝ := max M_w 0
  have hM_nn : 0 ≤ M := le_max_right M_w 0
  have hw_bd' : ∀ᵐ z ∂μ, w z ≤ M := hw_bd.mono fun _ hz ↦ hz.trans (le_max_left M_w 0)
  have hH_lp : ∀ i : ι, MemLp (fun z ↦ H z i) 2 μ := fun i ↦ memLp_pi_coord hHm hHint i
  have hG_lp : ∀ k (i : ι), MemLp (fun z ↦ G k z i) 2 μ :=
    fun k i ↦ memLp_pi_coord (hGm k) (hGint k) i
  have hwH_lp : ∀ i : ι, MemLp (fun z ↦ w z * H z i) 2 μ := by
    intro i
    have hm : AEStronglyMeasurable (fun z ↦ w z * H z i) μ :=
      hw_m.mul (hH_lp i).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hm).mpr ?_
    refine (((memLp_two_iff_integrable_sq (hH_lp i).aestronglyMeasurable).mp
      (hH_lp i)).const_mul (M ^ 2)).mono' (hm.pow 2) ?_
    filter_upwards [hw_nn, hw_bd'] with z hnn hbd
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hbd) (sq_nonneg _)
  have hw_sq_int : ∀ (f : α → ℝ), MemLp f 2 μ → Integrable (fun z ↦ w z * f z ^ 2) μ := by
    intro f hf
    have hf2 := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
    refine (hf2.const_mul M).mono' (hw_m.mul (hf.aestronglyMeasurable.pow 2)) ?_
    filter_upwards [hw_nn, hw_bd'] with z hnn hbd
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right hbd (sq_nonneg _)
  have hdiff : ∀ k,
      2 * (∑ i : ι, ∫ z, G k z i * (w z * H z i) ∂μ) -
        (∫ z, w z * (∑ i : ι, H z i ^ 2) ∂μ) ≤
      ∫ z, w z * (∑ i : ι, G k z i ^ 2) ∂μ := by
    intro k
    have hcomp : ∀ i : ι,
        2 * (∫ z, G k z i * (w z * H z i) ∂μ) - (∫ z, w z * H z i ^ 2 ∂μ) ≤
          ∫ z, w z * G k z i ^ 2 ∂μ := by
      intro i
      have h1 := hw_sq_int (fun z ↦ G k z i) (hG_lp k i)
      have h2 := hw_sq_int (fun z ↦ H z i) (hH_lp i)
      have h3 : Integrable (fun z ↦ 2 * (G k z i * (w z * H z i))) μ :=
        ((hG_lp k i).integrable_mul (hwH_lp i)).const_mul 2
      have hnn : 0 ≤ ∫ z, (w z * G k z i ^ 2 - 2 * (G k z i * (w z * H z i)) +
          w z * H z i ^ 2) ∂μ := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [hw_nn] with z hnn
        have : w z * G k z i ^ 2 - 2 * (G k z i * (w z * H z i)) + w z * H z i ^ 2 =
            w z * (G k z i - H z i) ^ 2 := by ring
        rw [this]; exact mul_nonneg hnn (sq_nonneg _)
      have h13 : Integrable (fun z ↦ w z * G k z i ^ 2 -
          2 * (G k z i * (w z * H z i))) μ := h1.sub h3
      rw [integral_add h13 h2, integral_sub h1 h3, integral_const_mul] at hnn
      linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcomp i
    have hG_eq : ∫ z, w z * (∑ i : ι, G k z i ^ 2) ∂μ =
        ∑ i : ι, ∫ z, w z * G k z i ^ 2 ∂μ := by
      have hpt : (fun z ↦ w z * (∑ i : ι, G k z i ^ 2)) =
          fun z ↦ ∑ i : ι, w z * G k z i ^ 2 := funext fun z ↦ Finset.mul_sum _ _ _
      rw [hpt, integral_finsetSum Finset.univ fun i _ ↦ hw_sq_int _ (hG_lp k i)]
    have hH_eq : ∫ z, w z * (∑ i : ι, H z i ^ 2) ∂μ =
        ∑ i : ι, ∫ z, w z * H z i ^ 2 ∂μ := by
      have hpt : (fun z ↦ w z * (∑ i : ι, H z i ^ 2)) =
          fun z ↦ ∑ i : ι, w z * H z i ^ 2 := funext fun z ↦ Finset.mul_sum _ _ _
      rw [hpt, integral_finsetSum Finset.univ fun i _ ↦ hw_sq_int _ (hH_lp i)]
    rw [hG_eq, hH_eq]
    simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum] using hsum
  have hlhs_tend : Tendsto (fun k ↦
      2 * (∑ i : ι, ∫ z, G k z i * (w z * H z i) ∂μ) -
        (∫ z, w z * (∑ i : ι, H z i ^ 2) ∂μ))
      atTop (𝓝 (∫ z, w z * (∑ i : ι, H z i ^ 2) ∂μ)) := by
    have hsum_tend : Tendsto (fun k ↦
        ∑ i : ι, ∫ z, G k z i * (w z * H z i) ∂μ) atTop
        (𝓝 (∑ i : ι, ∫ z, H z i * (w z * H z i) ∂μ)) :=
      tendsto_finsetSum Finset.univ fun i _ ↦ hweak i _ (hwH_lp i)
    have heqH : (∑ i : ι, ∫ z, H z i * (w z * H z i) ∂μ) =
        ∫ z, w z * (∑ i : ι, H z i ^ 2) ∂μ := by
      have hpt : (fun z ↦ w z * (∑ i : ι, H z i ^ 2)) =
          fun z ↦ ∑ i : ι, H z i * (w z * H z i) := by
        ext z; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hH_mul : ∀ i : ι, Integrable (fun z ↦ H z i * (w z * H z i)) μ :=
        fun i ↦ (hH_lp i).integrable_mul (hwH_lp i)
      rw [hpt, integral_finsetSum Finset.univ fun i _ ↦ hH_mul i]
    have h2 := (hsum_tend.const_mul 2).sub_const (∫ z, w z * (∑ i : ι, H z i ^ 2) ∂μ)
    rw [heqH] at h2
    simpa [two_mul] using h2
  exact le_of_tendsto_of_tendsto hlhs_tend ha (hle.mono fun k hk ↦ (hdiff k).trans hk)

/-- Set-integral lower semicontinuity of $\sum_{i \in \iota} (G(z)_i)^2$ on any measurable subset
$E$ under componentwise weak $L^2(\mu)$ convergence. -/
theorem sum_sq_setIntegral_lsc {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α}
    {G : ℕ → α → ι → ℝ} {H : α → ι → ℝ} {E : Set α} {c : ℝ}
    (hE : MeasurableSet E)
    (hGm : ∀ k, AEStronglyMeasurable (G k) μ)
    (hGint : ∀ k, Integrable (fun z ↦ ∑ i : ι, G k z i ^ 2) μ)
    (hHm : AEStronglyMeasurable H μ)
    (hHint : Integrable (fun z ↦ ∑ i : ι, H z i ^ 2) μ)
    (hweak : ∀ i : ι, ∀ h : α → ℝ, MemLp h 2 μ →
      Tendsto (fun k ↦ ∫ z, G k z i * h z ∂μ) atTop (𝓝 (∫ z, H z i * h z ∂μ)))
    (hle : ∀ᶠ k in atTop, ∫ z in E, (∑ i : ι, G k z i ^ 2) ∂μ ≤ c) :
    ∫ z in E, (∑ i : ι, H z i ^ 2) ∂μ ≤ c := by
  let w : α → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hw_m : AEStronglyMeasurable w μ := aestronglyMeasurable_const.indicator hE
  have hw_nn : ∀ᵐ z ∂μ, 0 ≤ w z := Eventually.of_forall fun z ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
  have hw_bd : ∀ᵐ z ∂μ, w z ≤ 1 := Eventually.of_forall fun z ↦ by
    dsimp only [w]; by_cases hz : z ∈ E <;> simp [hz]
  have heq : ∀ (F : α → ι → ℝ),
      ∫ z, w z * (∑ i : ι, F z i ^ 2) ∂μ = ∫ z in E, (∑ i : ι, F z i ^ 2) ∂μ := fun F ↦ by
    rw [← integral_indicator hE]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only [w]; by_cases hz : z ∈ E <;> simp [hz]
  rw [← heq H]
  exact sum_sq_weighted_lsc hGm hGint hHm hHint hweak hw_m hw_nn hw_bd
    tendsto_const_nhds (hle.mono fun k hk ↦ by rwa [heq (G k)])

/-- Componentwise weak sequential compactness in $L^2(\mu; \mathbb{R}^\iota)$ for any finite
index type `ι` on a separable measure space. -/
theorem exists_subseq_weak_l2_pi {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α}
    [IsSeparable μ] {G : ℕ → α → ι → ℝ} {C : ℝ}
    (hGm : ∀ k, AEStronglyMeasurable (G k) μ)
    (hGint : ∀ k, Integrable (fun z ↦ ∑ i : ι, G k z i ^ 2) μ)
    (hbd : ∀ k, ∫ z, (∑ i : ι, G k z i ^ 2) ∂μ ≤ C) :
    ∃ (φ : ℕ → ℕ) (H : α → ι → ℝ), StrictMono φ ∧
      AEStronglyMeasurable H μ ∧
      Integrable (fun z ↦ ∑ i : ι, H z i ^ 2) μ ∧
      (∫ z, (∑ i : ι, H z i ^ 2) ∂μ) ≤ C ∧
      ∀ i : ι, ∀ h : α → ℝ, MemLp h 2 μ →
        Tendsto (fun k ↦ ∫ z, G (φ k) z i * h z ∂μ) atTop (𝓝 (∫ z, H z i * h z ∂μ)) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let f : Fin (Fintype.card ι) → ℕ → α → ℝ := fun r k z ↦ G k z (e.symm r)
  have hf_lp : ∀ r k, MemLp (f r k) 2 μ := fun r k ↦
    memLp_pi_coord (hGm k) (hGint k) (e.symm r)
  have hf_bd : ∀ r k, ∫ z, (f r k z) ^ 2 ∂μ ≤ C := by
    intro r k
    have hi : Integrable (fun z ↦ (f r k z) ^ 2) μ :=
      (memLp_two_iff_integrable_sq (hf_lp r k).aestronglyMeasurable).mp (hf_lp r k)
    refine (integral_mono hi (hGint k) fun z ↦ ?_).trans (hbd k)
    exact Finset.single_le_sum (f := fun j ↦ G k z j ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ (e.symm r))
  obtain ⟨φ, g, hφ_mono, hg_lp, hweak_fin⟩ :=
    exists_subseq_weak_l2_fin (Fintype.card ι) f C hf_lp hf_bd
  let H : α → ι → ℝ := fun z i ↦ g (e i) z
  have hHm : AEStronglyMeasurable H μ :=
    aestronglyMeasurable_iff_aemeasurable.mpr
      (aemeasurable_pi_iff.mpr fun i ↦ (hg_lp (e i)).aestronglyMeasurable.aemeasurable)
  have hHint : Integrable (fun z ↦ ∑ i : ι, H z i ^ 2) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (memLp_two_iff_integrable_sq (hg_lp (e i)).aestronglyMeasurable).mp (hg_lp (e i))
  have hweak : ∀ i : ι, ∀ h : α → ℝ, MemLp h 2 μ →
      Tendsto (fun k ↦ ∫ z, G (φ k) z i * h z ∂μ) atTop (𝓝 (∫ z, H z i * h z ∂μ)) := by
    intro i h hh
    have ht := hweak_fin (e i) h hh
    simpa only [f, H, e.symm_apply_apply] using ht
  have hH_le : ∫ z, (∑ i : ι, H z i ^ 2) ∂μ ≤ C := by
    have h := sum_sq_weighted_lsc (w := fun _ ↦ (1 : ℝ)) (M_w := 1)
      (fun k ↦ hGm (φ k)) (fun k ↦ hGint (φ k)) hHm hHint hweak
      aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ zero_le_one)
      (Eventually.of_forall fun _ ↦ le_rfl) tendsto_const_nhds
      (Eventually.of_forall fun k ↦ by simpa using hbd (φ k))
    simpa using h
  exact ⟨φ, H, hφ_mono, hHm, hHint, hH_le, hweak⟩

end WeakCompactL2

/-! ### Mazur's lemma in real Hilbert spaces and $L^2(\mu; \mathbb{R}^\iota)$ -/

section MazurLemma

/-- **Mazur's lemma in real Hilbert spaces**: if a sequence `(x k)` converges weakly to `x₀`,
then for every tail cutoff `N` and `ε > 0`, there exists a finite convex combination of
`{x k : k ≥ N}` within norm distance `ε` of `x₀`. -/
theorem exists_convex_comb_hilbert_close {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {x : ℕ → H} {x₀ : H}
    (hweak : ∀ u : H, Tendsto (fun k ↦ ⟪u, x k⟫) atTop (𝓝 ⟪u, x₀⟫))
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset ℕ) (c : ℕ → ℝ),
      (∀ k ∈ F, N ≤ k) ∧ (∀ k ∈ F, 0 ≤ c k) ∧ (∑ k ∈ F, c k = 1) ∧
      ‖(∑ k ∈ F, c k • x k) - x₀‖ < ε := by
  classical
  let C0 : Set H :=
    {y | ∃ (F : Finset ℕ) (c : ℕ → ℝ),
      (∀ k ∈ F, N ≤ k) ∧ (∀ k ∈ F, 0 ≤ c k) ∧ (∑ k ∈ F, c k = 1) ∧ y = ∑ k ∈ F, c k • x k}
  have hmem_x : ∀ k, N ≤ k → x k ∈ C0 := fun k hk ↦
    ⟨{k}, fun _ ↦ 1, fun m hm ↦ by simpa [Finset.mem_singleton.mp hm] using hk,
      fun _ _ ↦ zero_le_one, by simp, by simp⟩
  have hC0_conv : Convex ℝ C0 := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    rcases hy₁ with ⟨F₁, c₁, hN₁, hnn₁, hsum₁, rfl⟩
    rcases hy₂ with ⟨F₂, c₂, hN₂, hnn₂, hsum₂, rfl⟩
    let c : ℕ → ℝ := fun k ↦ a * (if k ∈ F₁ then c₁ k else 0) + b * (if k ∈ F₂ then c₂ k else 0)
    refine ⟨F₁ ∪ F₂, c, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_union.mp hk with h1 | h2
      exacts [hN₁ k h1, hN₂ k h2]
    · intro k _
      have t1 : 0 ≤ (if k ∈ F₁ then c₁ k else 0) := by
        split_ifs with h1; exacts [hnn₁ k h1, le_rfl]
      have t2 : 0 ≤ (if k ∈ F₂ then c₂ k else 0) := by
        split_ifs with h2; exacts [hnn₂ k h2, le_rfl]
      exact add_nonneg (mul_nonneg ha t1) (mul_nonneg hb t2)
    · have s1 : (∑ k ∈ F₁ ∪ F₂, if k ∈ F₁ then c₁ k else 0) = ∑ k ∈ F₁, c₁ k := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr
          Finset.subset_union_left]
      have s2 : (∑ k ∈ F₁ ∪ F₂, if k ∈ F₂ then c₂ k else 0) = ∑ k ∈ F₂, c₂ k := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr
          Finset.subset_union_right]
      calc ∑ k ∈ F₁ ∪ F₂, c k
          = a * (∑ k ∈ F₁ ∪ F₂, if k ∈ F₁ then c₁ k else 0) +
              b * (∑ k ∈ F₁ ∪ F₂, if k ∈ F₂ then c₂ k else 0) := by
            simp only [c, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = a * 1 + b * 1 := by rw [s1, s2, hsum₁, hsum₂]
        _ = 1 := by linarith
    · have t1 : (∑ k ∈ F₁ ∪ F₂, (a * if k ∈ F₁ then c₁ k else 0) • x k) =
          a • ∑ k ∈ F₁, c₁ k • x k := by
        rw [Finset.smul_sum]
        have heq : (∑ k ∈ F₁ ∪ F₂, (a * if k ∈ F₁ then c₁ k else 0) • x k) =
            ∑ k ∈ F₁ ∪ F₂, if k ∈ F₁ then a • (c₁ k • x k) else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by
            by_cases hk : k ∈ F₁ <;> simp [hk, mul_smul]
        rw [heq, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr Finset.subset_union_left]
      have t2 : (∑ k ∈ F₁ ∪ F₂, (b * if k ∈ F₂ then c₂ k else 0) • x k) =
          b • ∑ k ∈ F₂, c₂ k • x k := by
        rw [Finset.smul_sum]
        have heq : (∑ k ∈ F₁ ∪ F₂, (b * if k ∈ F₂ then c₂ k else 0) • x k) =
            ∑ k ∈ F₁ ∪ F₂, if k ∈ F₂ then b • (c₂ k • x k) else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by
            by_cases hk : k ∈ F₂ <;> simp [hk, mul_smul]
        rw [heq, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr Finset.subset_union_right]
      have hsplit : (∑ k ∈ F₁ ∪ F₂, c k • x k) =
          (∑ k ∈ F₁ ∪ F₂, (a * if k ∈ F₁ then c₁ k else 0) • x k) +
            ∑ k ∈ F₁ ∪ F₂, (b * if k ∈ F₂ then c₂ k else 0) • x k := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ add_smul _ _ _
      rw [hsplit, t1, t2]
  let K : Set H := closure C0
  have hK_ne : K.Nonempty := ⟨x N, subset_closure (hmem_x N le_rfl)⟩
  have hK_comp : IsComplete K := isClosed_closure.isComplete
  have hK_conv : Convex ℝ K := hC0_conv.closure
  obtain ⟨v, hvK, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hK_ne hK_comp hK_conv x₀
  have hproj : ∀ w ∈ K, ⟪x₀ - v, w - v⟫ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hK_conv hvK).mp hmin
  have hnorm_zero : ‖x₀ - v‖ ^ 2 ≤ 0 := by
    have ht : Tendsto (fun k ↦ ⟪x₀ - v, x k - v⟫) atTop (𝓝 ⟪x₀ - v, x₀ - v⟫) := by
      simpa only [inner_sub_right] using (hweak (x₀ - v)).sub_const ⟪x₀ - v, v⟫
    have hle : ∀ᶠ k in atTop, ⟪x₀ - v, x k - v⟫ ≤ 0 :=
      eventually_atTop.mpr ⟨N, fun k hk ↦ hproj (x k) (subset_closure (hmem_x k hk))⟩
    have h0le := le_of_tendsto ht hle
    rwa [real_inner_self_eq_norm_sq] at h0le
  have hx₀_eq_v : x₀ = v := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x₀ - v)]))
  have hx₀_mem : x₀ ∈ closure C0 := hx₀_eq_v ▸ hvK
  obtain ⟨y, hyC0, hdist⟩ := Metric.mem_closure_iff.mp hx₀_mem ε hε
  rcases hyC0 with ⟨F, c, hN, hnn, hsum, rfl⟩
  refine ⟨F, c, hN, hnn, hsum, ?_⟩
  rwa [dist_comm, dist_eq_norm] at hdist

private lemma norm_sq_toLp2_pi {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : ι, v i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma memLp_toLp2_pi {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α}
    {G : α → ι → ℝ} (hGm : AEStronglyMeasurable G μ)
    (hGint : Integrable (fun z ↦ ∑ i : ι, G z i ^ 2) μ) :
    MemLp (fun z ↦ WithLp.toLp 2 (G z)) 2 μ := by
  have hm : AEStronglyMeasurable (fun z ↦ WithLp.toLp 2 (G z)) μ :=
    (EuclideanSpace.equiv ι ℝ).symm.continuous.comp_aestronglyMeasurable hGm
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  simpa only [norm_sq_toLp2_pi] using hGint

/-- **Mazur's lemma** for componentwise weak $L^2(\mu)$ convergence of `ι → ℝ`-valued sequences:
for every tail cutoff `N` and `ε > 0`, there exists a finite convex combination of `{G k : k ≥ N}`
within `ε` of `H` in squared $L^2(\mu; \mathbb{R}^\iota)$ norm. -/
theorem exists_convex_comb_l2_pi_close {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {G : ℕ → α → ι → ℝ} {H : α → ι → ℝ}
    (hGm : ∀ k, AEStronglyMeasurable (G k) μ)
    (hGint : ∀ k, Integrable (fun z ↦ ∑ i : ι, G k z i ^ 2) μ)
    (hHm : AEStronglyMeasurable H μ)
    (hHint : Integrable (fun z ↦ ∑ i : ι, H z i ^ 2) μ)
    (hweak : ∀ i : ι, ∀ h : α → ℝ, MemLp h 2 μ →
      Tendsto (fun k ↦ ∫ z, G k z i * h z ∂μ) atTop (𝓝 (∫ z, H z i * h z ∂μ)))
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset ℕ) (c : ℕ → ℝ),
      (∀ k ∈ F, N ≤ k) ∧ (∀ k ∈ F, 0 ≤ c k) ∧ (∑ k ∈ F, c k = 1) ∧
      ∫ z, (∑ i : ι, ((∑ k ∈ F, c k * G k z i) - H z i) ^ 2) ∂μ < ε := by
  classical
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let x : ℕ → Lp (EuclideanSpace ℝ ι) 2 μ := fun k ↦
    (memLp_toLp2_pi (hGm k) (hGint k)).toLp (fun z ↦ WithLp.toLp 2 (G k z))
  let x₀ : Lp (EuclideanSpace ℝ ι) 2 μ :=
    (memLp_toLp2_pi hHm hHint).toLp (fun z ↦ WithLp.toLp 2 (H z))
  have hweak_H : ∀ u : Lp (EuclideanSpace ℝ ι) 2 μ,
      Tendsto (fun k ↦ ⟪u, x k⟫) atTop (𝓝 ⟪u, x₀⟫) := by
    intro u
    have hu_comp : ∀ i : ι, MemLp (fun z ↦ (u : α → EuclideanSpace ℝ ι) z i) 2 μ := by
      intro i
      have hc : Continuous (fun m : EuclideanSpace ℝ ι ↦ m i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
      have hm : AEStronglyMeasurable (fun z ↦ (u : α → EuclideanSpace ℝ ι) z i) μ :=
        hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
      refine (memLp_two_iff_integrable_sq hm).mpr ?_
      have h2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
      refine h2.mono' (hm.pow 2) (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), EuclideanSpace.norm_sq_eq]
      have hle : |(u : α → EuclideanSpace ℝ ι) z i| ^ 2 ≤
          ∑ j : ι, ‖(u : α → EuclideanSpace ℝ ι) z j‖ ^ 2 := by
        simpa only [Real.norm_eq_abs] using
          Finset.single_le_sum (f := fun j : ι ↦ ‖(u : α → EuclideanSpace ℝ ι) z j‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      simpa only [sq_abs] using hle
    have hx_eq : ∀ k, ⟪u, x k⟫ =
        ∑ i : ι, ∫ z, G k z i * (u : α → EuclideanSpace ℝ ι) z i ∂μ := by
      intro k
      rw [L2.inner_def]
      have hae : (fun z ↦ ⟪(u : α → EuclideanSpace ℝ ι) z, (x k : α → EuclideanSpace ℝ ι) z⟫) =ᵐ[μ]
          fun z ↦ ∑ i : ι, G k z i * (u : α → EuclideanSpace ℝ ι) z i := by
        filter_upwards [(memLp_toLp2_pi (hGm k) (hGint k)).coeFn_toLp] with z hz
        rw [hz, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [RCLike.inner_apply, conj_trivial]
      have hint_k : ∀ i : ι, Integrable (fun z ↦ G k z i * (u : α → EuclideanSpace ℝ ι) z i) μ :=
        fun i ↦ (memLp_pi_coord (hGm k) (hGint k) i).integrable_mul (hu_comp i)
      rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun i _ ↦ hint_k i]
    have hx₀_eq : ⟪u, x₀⟫ =
        ∑ i : ι, ∫ z, H z i * (u : α → EuclideanSpace ℝ ι) z i ∂μ := by
      rw [L2.inner_def]
      have hae : (fun z ↦ ⟪(u : α → EuclideanSpace ℝ ι) z, (x₀ : α → EuclideanSpace ℝ ι) z⟫) =ᵐ[μ]
          fun z ↦ ∑ i : ι, H z i * (u : α → EuclideanSpace ℝ ι) z i := by
        filter_upwards [(memLp_toLp2_pi hHm hHint).coeFn_toLp] with z hz
        rw [hz, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [RCLike.inner_apply, conj_trivial]
      have hint_0 : ∀ i : ι, Integrable (fun z ↦ H z i * (u : α → EuclideanSpace ℝ ι) z i) μ :=
        fun i ↦ (memLp_pi_coord hHm hHint i).integrable_mul (hu_comp i)
      rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun i _ ↦ hint_0 i]
    rw [hx₀_eq]
    refine (tendsto_finsetSum Finset.univ fun i _ ↦ hweak i _ (hu_comp i)).congr fun k ↦
      (hx_eq k).symm
  obtain ⟨F, c, hN, hnn, hsum, hlt⟩ :=
    exists_convex_comb_hilbert_close hweak_H N (Real.sqrt_pos.mpr hε)
  refine ⟨F, c, hN, hnn, hsum, ?_⟩
  have hcoe_sum : ∀ F' : Finset ℕ,
      ((∑ k ∈ F', c k • x k : Lp (EuclideanSpace ℝ ι) 2 μ) : α → EuclideanSpace ℝ ι) =ᵐ[μ]
      fun z ↦ WithLp.toLp 2 (fun i ↦ ∑ k ∈ F', c k * G k z i) := by
    intro F'
    induction F' using Finset.induction_on with
    | empty =>
        filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ ι) 2 μ] with z hz
        rw [Finset.sum_empty, hz]
        ext i; simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (c a • x a) (∑ k ∈ s, c k • x k),
          Lp.coeFn_smul (c a) (x a),
          (memLp_toLp2_pi (hGm a) (hGint a)).coeFn_toLp, ih] with z hadd hsm hxa his
        rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, hxa, his]
        ext i; simp [Finset.sum_insert ha]
  have hnorm_lt : ‖(∑ k ∈ F, c k • x k) - x₀‖ ^ 2 < ε := by
    have h2 : ‖(∑ k ∈ F, c k • x k) - x₀‖ ^ 2 < (Real.sqrt ε) ^ 2 :=
      pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt hε.le] at h2
  have hsq_eq : ‖(∑ k ∈ F, c k • x k) - x₀‖ ^ 2 =
      ∫ z, (∑ i : ι, ((∑ k ∈ F, c k * G k z i) - H z i) ^ 2) ∂μ := by
    have hin : ⟪(∑ k ∈ F, c k • x k) - x₀, (∑ k ∈ F, c k • x k) - x₀⟫ =
        ‖(∑ k ∈ F, c k • x k) - x₀‖ ^ 2 := real_inner_self_eq_norm_sq _
    rw [← hin, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (∑ k ∈ F, c k • x k) x₀, hcoe_sum F,
      (memLp_toLp2_pi hHm hHint).coeFn_toLp] with z hsub hsf hx₀'
    rw [hsub, Pi.sub_apply, hsf, hx₀', real_inner_self_eq_norm_sq]
    have hvec : WithLp.toLp 2 (fun i ↦ ∑ k ∈ F, c k * G k z i) - WithLp.toLp 2 (H z) =
        WithLp.toLp 2 (fun i ↦ (∑ k ∈ F, c k * G k z i) - H z i) := by
      ext i; simp
    rw [hvec, norm_sq_toLp2_pi]
  linarith

end MazurLemma

end PaperLib.Analysis.Normed.Lp

end
