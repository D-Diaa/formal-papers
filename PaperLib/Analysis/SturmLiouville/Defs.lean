module

public import PaperLib.Analysis.Convolution.WeightedMollification
public import PaperLib.Analysis.FunctionSpace.UniformLocalLp.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Three-Coefficient Sturm–Liouville Operators: Definitions, Weighted `L²`, and Maximal Operator

This module develops the foundational definitions and basic measure-theoretic, uniformly local
$L^1$, weight-neutralizer, and maximal-operator API for three-coefficient Sturm–Liouville
differential expressions
$$\tau f = \frac{1}{r}\bigl(-(p f')' + q f\bigr)$$
on $\mathbb{R}$ acting in the weighted Hilbert space $L^2_r(\mathbb{R}) = L^2(\mathbb{R};
r\,\mathrm{d}x)$.

## Main declarations

* **Unit-interval uniformly local $L^1$ space (`MeasureTheory`)**:
  `MeasureTheory.eUnitUlocL1Norm`, `MeasureTheory.unitUlocL1Norm`, `MeasureTheory.MemUnitUlocL1`,
  `MeasureTheory.eUnitUlocL1Norm_le_eUlocLpNorm`,
  `MeasureTheory.eUlocLpNorm_le_two_mul_eUnitUlocL1Norm`,
  `MeasureTheory.memUnitUlocL1_iff_memUlocLp`, `MeasureTheory.MemUnitUlocL1.of_memLp`,
  `MeasureTheory.MemUnitUlocL1.posPart`, `MeasureTheory.MemUnitUlocL1.negPart`,
  `MeasureTheory.MemUnitUlocL1.abs`, `MeasureTheory.unitUlocL1Norm_const`,
  `MeasureTheory.memUnitUlocL1_const`, `MeasureTheory.not_memUnitUlocL1_id`.
* **Weighted measure and $L^2_r(\mathbb{R})$ (`MeasureTheory.SturmLiouville`)**:
  `MeasureTheory.SturmLiouville.weightedMeasure`, `MeasureTheory.SturmLiouville.WeightedL2`,
  `MeasureTheory.SturmLiouville.weightedMeasure_absolutelyContinuous`,
  `MeasureTheory.SturmLiouville.volume_absolutelyContinuous_weightedMeasure`,
  `MeasureTheory.SturmLiouville.ae_weightedMeasure_iff_ae_volume`,
  `MeasureTheory.SturmLiouville.sigmaFinite_weightedMeasure`,
  `MeasureTheory.SturmLiouville.norm_sq_weightedL2_eq_integral`,
  `MeasureTheory.SturmLiouville.inner_weightedL2_eq_integral`,
  `MeasureTheory.SturmLiouville.memLp_two_weightedMeasure_iff`,
  `MeasureTheory.SturmLiouville.nontrivial_weightedL2`.
* **Coefficient hypotheses and weight neutralizers (`MeasureTheory.SturmLiouville`)**:
  `MeasureTheory.SturmLiouville.StandardCoeff`, `MeasureTheory.SturmLiouville.LimitPointHyp`,
  `MeasureTheory.SturmLiouville.LimitPointHyp.mk'`,
  `MeasureTheory.SturmLiouville.essInf_ofReal_pos_iff`,
  `MeasureTheory.SturmLiouville.neutralizerSet`,
  `MeasureTheory.SturmLiouville.volume_neutralizerSet_inv_eq_zero`,
  `MeasureTheory.SturmLiouville.exists_const_volume_neutralizerSet_lt`.
* **Maximal Sturm–Liouville operator and negative-form cone (`MeasureTheory.SturmLiouville`)**:
  `MeasureTheory.SturmLiouville.diffExpr`, `MeasureTheory.SturmLiouville.IsMaxDomainRep`,
  `MeasureTheory.SturmLiouville.ae_differentiableAt_of_locallyAbsolutelyContinuousOn`,
  `MeasureTheory.SturmLiouville.eq_of_continuous_of_ae_eq`,
  `MeasureTheory.SturmLiouville.maximalDomain`, `MeasureTheory.SturmLiouville.maximalOp`,
  `MeasureTheory.SturmLiouville.acRep`, `MeasureTheory.SturmLiouville.quasiDeriv`,
  `MeasureTheory.SturmLiouville.maximalOp_apply_ae`,
  `MeasureTheory.SturmLiouville.maximalOp_apply_eq_toLp`,
  `MeasureTheory.SturmLiouville.mem_maximalOp_domain_iff`,
  `MeasureTheory.SturmLiouville.negFormCone`.
* **Intended-domain non-vacuity witnesses (`MeasureTheory.SturmLiouville`)**:
  `MeasureTheory.SturmLiouville.limitPointHyp_one_zero_one`,
  `MeasureTheory.SturmLiouville.gaussianMemMaximalOpDomain`,
  `MeasureTheory.SturmLiouville.gaussianMaximalOpDomain_ne_zero`,
  `MeasureTheory.SturmLiouville.maximalOp_gaussian_apply_ae`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open PaperLib.MeasureTheory (eUlocLpNorm MemUlocLp eUlocLpNorm_le_iff le_eUlocLpNorm)
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

/-! ### Part A: Unit-Interval Uniformly Local `L¹` Space (`def:sl-uloc`) -/

namespace MeasureTheory

section UnitUlocL1

variable {h h₁ h₂ : ℝ → ℝ} {C : ℝ≥0∞}

/-- The extended unit-interval uniformly local $L^1$ norm of $h \colon \mathbb{R} \to \mathbb{R}$,
defined by $\sup_{n \in \mathbb{Z}} \int_{[n, n+1]} \lvert h(t) \rvert\,\mathrm{d}t$ in
$[0, \infty]$. -/
noncomputable def eUnitUlocL1Norm (h : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ n : ℤ, ∫⁻ t in Set.Icc (n : ℝ) ((n : ℝ) + 1), ‖h t‖ₑ

/-- The real-valued unit-interval uniformly local $L^1$ norm of
$h \colon \mathbb{R} \to \mathbb{R}$, equal to `(eUnitUlocL1Norm h).toReal`. -/
noncomputable def unitUlocL1Norm (h : ℝ → ℝ) : ℝ :=
  (eUnitUlocL1Norm h).toReal

/-- Membership in the unit-interval uniformly local $L^1$ space $L^1_{\mathrm{u}}(\mathbb{R})$:
`h` is locally integrable on $\mathbb{R}$ and has finite unit-interval uniformly local $L^1$
norm. -/
def MemUnitUlocL1 (h : ℝ → ℝ) : Prop :=
  LocallyIntegrable h volume ∧ eUnitUlocL1Norm h < ⊤

theorem eUnitUlocL1Norm_def (h : ℝ → ℝ) :
    eUnitUlocL1Norm h = ⨆ n : ℤ, ∫⁻ t in Set.Icc (n : ℝ) ((n : ℝ) + 1), ‖h t‖ₑ := rfl

theorem unitUlocL1Norm_def (h : ℝ → ℝ) :
    unitUlocL1Norm h = (eUnitUlocL1Norm h).toReal := rfl

theorem memUnitUlocL1_def (h : ℝ → ℝ) :
    MemUnitUlocL1 h = (LocallyIntegrable h volume ∧ eUnitUlocL1Norm h < ⊤) := rfl

theorem memUnitUlocL1_iff :
    MemUnitUlocL1 h ↔ LocallyIntegrable h volume ∧ eUnitUlocL1Norm h < ⊤ := Iff.rfl

/-- Nonnegativity of the real-valued unit-interval uniformly local $L^1$ norm. -/
theorem unitUlocL1Norm_nonneg (h : ℝ → ℝ) : 0 ≤ unitUlocL1Norm h :=
  ENNReal.toReal_nonneg

/-- Introduction bound for `eUnitUlocL1Norm` on the integer unit interval `[n, n + 1]`. -/
theorem le_eUnitUlocL1Norm (h : ℝ → ℝ) (n : ℤ) :
    ∫⁻ t in Set.Icc (n : ℝ) ((n : ℝ) + 1), ‖h t‖ₑ ≤ eUnitUlocL1Norm h :=
  le_iSup (fun k : ℤ ↦ ∫⁻ t in Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖h t‖ₑ) n

/-- Universal upper-bound characterization of `eUnitUlocL1Norm`. -/
theorem eUnitUlocL1Norm_le_iff :
    eUnitUlocL1Norm h ≤ C ↔ ∀ n : ℤ, ∫⁻ t in Set.Icc (n : ℝ) ((n : ℝ) + 1), ‖h t‖ₑ ≤ C :=
  iSup_le_iff

/-- Almost everywhere monotonicity of `eUnitUlocL1Norm` in the pointwise extended norm. -/
theorem eUnitUlocL1Norm_mono_ae (hle : ∀ᵐ t ∂volume, ‖h₁ t‖ₑ ≤ ‖h₂ t‖ₑ) :
    eUnitUlocL1Norm h₁ ≤ eUnitUlocL1Norm h₂ :=
  eUnitUlocL1Norm_le_iff.mpr fun n ↦
    (lintegral_mono_ae (ae_restrict_of_ae hle)).trans (le_eUnitUlocL1Norm h₂ n)

/-- Almost everywhere congruence of `eUnitUlocL1Norm`. -/
theorem eUnitUlocL1Norm_congr_ae (heq : h₁ =ᵐ[volume] h₂) :
    eUnitUlocL1Norm h₁ = eUnitUlocL1Norm h₂ :=
  iSup_congr fun _ ↦ lintegral_congr_ae ((ae_restrict_of_ae heq).mono fun _ hx ↦ by dsimp; rw [hx])

/-- Extraction of local integrability from `MemUnitUlocL1`. -/
theorem MemUnitUlocL1.locallyIntegrable (hh : MemUnitUlocL1 h) : LocallyIntegrable h volume := hh.1

/-- Extraction of finiteness of `eUnitUlocL1Norm` from `MemUnitUlocL1`. -/
theorem MemUnitUlocL1.eUnitUlocL1Norm_lt_top (hh : MemUnitUlocL1 h) :
    eUnitUlocL1Norm h < ⊤ := hh.2

/-- Non-top form of `MemUnitUlocL1.eUnitUlocL1Norm_lt_top`. -/
theorem MemUnitUlocL1.eUnitUlocL1Norm_ne_top (hh : MemUnitUlocL1 h) :
    eUnitUlocL1Norm h ≠ ⊤ := hh.2.ne

/-- For any locally integrable $h \colon \mathbb{R} \to \mathbb{R}$, `eUnitUlocL1Norm h` equals the
supremum of `ENNReal.ofReal (∫ t in (n : ℝ)..((n : ℝ) + 1), |h t|)` over $n \in \mathbb{Z}$. -/
theorem eUnitUlocL1Norm_eq_iSup_ofReal_intervalIntegral (hh : LocallyIntegrable h volume) :
    eUnitUlocL1Norm h =
      ⨆ n : ℤ, ENNReal.ofReal (∫ t in (n : ℝ)..((n : ℝ) + 1), |h t|) := by
  refine iSup_congr fun n ↦ ?_
  have hle : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hint_Icc : IntegrableOn h (Icc (n : ℝ) ((n : ℝ) + 1)) volume :=
    hh.integrableOn_isCompact isCompact_Icc
  have hlint_eq : ∫⁻ t in Icc (n : ℝ) ((n : ℝ) + 1), ‖h t‖ₑ =
      ENNReal.ofReal (∫ t in Icc (n : ℝ) ((n : ℝ) + 1), |h t|) := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_Icc.norm (.of_forall fun _ ↦ norm_nonneg _)
    simp only [Real.norm_eq_abs] at h1
    rw [h1]
    exact lintegral_congr fun t ↦ by rw [Real.eNorm_eq_ofReal_abs]
  rw [hlint_eq, intervalIntegral.integral_of_le hle, integral_Icc_eq_integral_Ioc]

/-- Every integer unit-interval integral of $|h|$ is bounded by `unitUlocL1Norm h` when
`MemUnitUlocL1 h`. -/
theorem intervalIntegral_abs_le_unitUlocL1Norm (hh : MemUnitUlocL1 h) (n : ℤ) :
    ∫ t in (n : ℝ)..((n : ℝ) + 1), |h t| ≤ unitUlocL1Norm h := by
  have hle : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hnonneg : 0 ≤ ∫ t in (n : ℝ)..((n : ℝ) + 1), |h t| :=
    intervalIntegral.integral_nonneg hle fun _ _ ↦ abs_nonneg _
  have hbound : ENNReal.ofReal (∫ t in (n : ℝ)..((n : ℝ) + 1), |h t|) ≤ eUnitUlocL1Norm h := by
    rw [eUnitUlocL1Norm_eq_iSup_ofReal_intervalIntegral hh.1]
    exact le_iSup (fun k : ℤ ↦ ENNReal.ofReal (∫ t in (k : ℝ)..((k : ℝ) + 1), |h t|)) n
  rw [unitUlocL1Norm_def, ← ENNReal.toReal_ofReal hnonneg]
  exact ENNReal.toReal_mono hh.eUnitUlocL1Norm_ne_top hbound

/-- For $h \in L^1_{\mathrm{u}}(\mathbb{R})$, the real-valued norm `unitUlocL1Norm h` equals the
real supremum $\sup_{n \in \mathbb{Z}} \int_n^{n+1} \lvert h(t) \rvert\,\mathrm{d}t$. -/
theorem unitUlocL1Norm_eq_iSup_intervalIntegral (hh : MemUnitUlocL1 h) :
    unitUlocL1Norm h = ⨆ n : ℤ, ∫ t in (n : ℝ)..((n : ℝ) + 1), |h t| := by
  have hbdd : BddAbove (range fun n : ℤ ↦ ∫ t in (n : ℝ)..((n : ℝ) + 1), |h t|) :=
    ⟨unitUlocL1Norm h, forall_mem_range.mpr (intervalIntegral_abs_le_unitUlocL1Norm hh)⟩
  refine le_antisymm ?_ (ciSup_le (intervalIntegral_abs_le_unitUlocL1Norm hh))
  rw [unitUlocL1Norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (le_ciSup_of_le hbdd 0
    (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ abs_nonneg _)) ?_
  rw [eUnitUlocL1Norm_eq_iSup_ofReal_intervalIntegral hh.1]
  exact iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd n)

/-- Pointwise formula $q^+(x) = (\lvert q(x) \rvert + q(x)) / 2$ for the positive part of a real
function. -/
theorem posPart_eq_abs_add_div_two (q : ℝ → ℝ) (x : ℝ) :
    q⁺ x = (|q x| + q x) / 2 := by
  change max (q x) 0 = (|q x| + q x) / 2
  rcases le_total (q x) 0 with hq | hq
  · rw [max_eq_right hq, abs_of_nonpos hq]; ring
  · rw [max_eq_left hq, abs_of_nonneg hq]; ring

/-- Pointwise formula $q^-(x) = (\lvert q(x) \rvert - q(x)) / 2$ for the negative part of a real
function. -/
theorem negPart_eq_abs_sub_div_two (q : ℝ → ℝ) (x : ℝ) :
    q⁻ x = (|q x| - q x) / 2 := by
  change max (-q x) 0 = (|q x| - q x) / 2
  rcases le_total (q x) 0 with hq | hq
  · rw [max_eq_left (neg_nonneg.mpr hq), abs_of_nonpos hq]; ring
  · rw [max_eq_right (neg_nonpos.mpr hq), abs_of_nonneg hq]; ring

/-- Pointwise decomposition $q(x) = q^+(x) - q^-(x)$. -/
theorem posPart_sub_negPart_apply (q : ℝ → ℝ) (x : ℝ) :
    q⁺ x - q⁻ x = q x := by
  rw [posPart_eq_abs_add_div_two, negPart_eq_abs_sub_div_two]; ring

/-- Pointwise identity $q^+(x) + q^-(x) = \lvert q(x) \rvert$. -/
theorem posPart_add_negPart_apply (q : ℝ → ℝ) (x : ℝ) :
    q⁺ x + q⁻ x = |q x| := by
  rw [posPart_eq_abs_add_div_two, negPart_eq_abs_sub_div_two]; ring

private lemma locallyIntegrable_abs_of_locallyIntegrable {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) : LocallyIntegrable (fun x ↦ |f x|) volume := by
  simpa only [Real.norm_eq_abs] using
    locallyIntegrableOn_univ.mp (locallyIntegrableOn_univ.mpr hf).norm

/-- Closure of `MemUnitUlocL1` under taking the absolute value. -/
theorem MemUnitUlocL1.abs (hh : MemUnitUlocL1 h) : MemUnitUlocL1 (fun x ↦ |h x|) := by
  refine ⟨locallyIntegrable_abs_of_locallyIntegrable hh.1, ?_⟩
  have heq : eUnitUlocL1Norm (fun x ↦ |h x|) = eUnitUlocL1Norm h :=
    iSup_congr fun _ ↦ lintegral_congr fun t ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_abs, Real.eNorm_eq_ofReal_abs]
  exact heq ▸ hh.2

/-- Closure of `MemUnitUlocL1` under taking the positive part `h⁺`. -/
theorem MemUnitUlocL1.posPart (hh : MemUnitUlocL1 h) : MemUnitUlocL1 h⁺ := by
  have hloc : LocallyIntegrable h⁺ volume := by
    have heq : h⁺ = (2 : ℝ)⁻¹ • ((fun x ↦ |h x|) + h) := funext fun x ↦ by
      rw [posPart_eq_abs_add_div_two, Pi.smul_apply, Pi.add_apply, smul_eq_mul, div_eq_inv_mul]
    rw [heq]
    exact ((locallyIntegrable_abs_of_locallyIntegrable hh.1).add hh.1).smul (2 : ℝ)⁻¹
  refine ⟨hloc, (eUnitUlocL1Norm_mono_ae (.of_forall fun t ↦ ?_)).trans_lt hh.2⟩
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_of_nonneg (posPart_nonneg h t), posPart_eq_abs_add_div_two]
  linarith [le_abs_self (h t)]

/-- Closure of `MemUnitUlocL1` under taking the negative part `h⁻`. -/
theorem MemUnitUlocL1.negPart (hh : MemUnitUlocL1 h) : MemUnitUlocL1 h⁻ := by
  have hloc : LocallyIntegrable h⁻ volume := by
    have heq : h⁻ = (2 : ℝ)⁻¹ • ((fun x ↦ |h x|) - h) := funext fun x ↦ by
      rw [negPart_eq_abs_sub_div_two, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_inv_mul]
    rw [heq]
    exact ((locallyIntegrable_abs_of_locallyIntegrable hh.1).sub hh.1).smul (2 : ℝ)⁻¹
  refine ⟨hloc, (eUnitUlocL1Norm_mono_ae (.of_forall fun t ↦ ?_)).trans_lt hh.2⟩
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_of_nonneg (negPart_nonneg h t), negPart_eq_abs_sub_div_two]
  linarith [neg_le_abs (h t)]

/-- Comparison with Kato's uniformly local $L^1$ norm at radius $1/2$:
`eUnitUlocL1Norm h ≤ eUlocLpNorm volume (1 / 2) 1 h`. -/
theorem eUnitUlocL1Norm_le_eUlocLpNorm (h : ℝ → ℝ) :
    eUnitUlocL1Norm h ≤ eUlocLpNorm (volume : Measure ℝ) (1 / 2) 1 h := by
  refine eUnitUlocL1Norm_le_iff.mpr fun n ↦ ?_
  have hball : Icc (n : ℝ) ((n : ℝ) + 1) = closedBall ((n : ℝ) + 1 / 2) (1 / 2) := by
    rw [Real.closedBall_eq_Icc]; congr 1 <;> ring
  rw [hball]
  exact lintegral_eNorm_le_eLpNorm_one.trans (le_eUlocLpNorm ((n : ℝ) + 1 / 2))

/-- Reverse comparison with Kato's uniformly local $L^1$ norm at radius $1/2$ for locally
integrable (or a.e. strongly measurable) functions:
`eUlocLpNorm volume (1 / 2) 1 h ≤ 2 * eUnitUlocL1Norm h`. -/
theorem eUlocLpNorm_le_two_mul_eUnitUlocL1Norm (hm : AEStronglyMeasurable h volume) :
    eUlocLpNorm (volume : Measure ℝ) (1 / 2) 1 h ≤ 2 * eUnitUlocL1Norm h := by
  refine eUlocLpNorm_le_iff.mpr fun x ↦ ?_
  let m : ℤ := ⌊x - 1 / 2⌋
  have hsub : closedBall x (1 / 2) ⊆
      Icc (m : ℝ) ((m : ℝ) + 1) ∪ Icc ((m + 1 : ℤ) : ℝ) (((m + 1 : ℤ) : ℝ) + 1) := by
    intro t ht
    rw [Real.closedBall_eq_Icc, mem_Icc] at ht
    have hm_le : (m : ℝ) ≤ x - 1 / 2 := Int.floor_le (x - 1 / 2)
    have hlt_m : x - 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (x - 1 / 2)
    rcases le_total t ((m : ℝ) + 1) with ht1 | ht1
    · exact Or.inl ⟨hm_le.trans ht.1, ht1⟩
    · exact Or.inr ⟨by push_cast; exact ht1, by push_cast; linarith [ht.2]⟩
  rw [eLpNorm_one_eq_lintegral_eNorm hm.restrict]
  calc ∫⁻ t in closedBall x (1 / 2), ‖h t‖ₑ
    _ ≤ ∫⁻ t in Icc (m : ℝ) ((m : ℝ) + 1) ∪
          Icc ((m + 1 : ℤ) : ℝ) (((m + 1 : ℤ) : ℝ) + 1), ‖h t‖ₑ :=
        lintegral_mono_set hsub
    _ ≤ (∫⁻ t in Icc (m : ℝ) ((m : ℝ) + 1), ‖h t‖ₑ) +
          ∫⁻ t in Icc ((m + 1 : ℤ) : ℝ) (((m + 1 : ℤ) : ℝ) + 1), ‖h t‖ₑ :=
        lintegral_union_le _ _ _
    _ ≤ eUnitUlocL1Norm h + eUnitUlocL1Norm h :=
        add_le_add (le_eUnitUlocL1Norm h m) (le_eUnitUlocL1Norm h (m + 1))
    _ = 2 * eUnitUlocL1Norm h := (two_mul _).symm

/-- Equivalence between `MemUnitUlocL1 h` and Kato's `MemUlocLp volume (1 / 2) 1 h`. -/
theorem memUnitUlocL1_iff_memUlocLp :
    MemUnitUlocL1 h ↔ MemUlocLp (volume : Measure ℝ) (1 / 2) 1 h := by
  constructor
  · intro hh
    refine ⟨hh.1.aestronglyMeasurable, ?_⟩
    exact (eUlocLpNorm_le_two_mul_eUnitUlocL1Norm hh.1.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofNat_ne_top.lt_top hh.2)
  · intro hh
    refine ⟨hh.locallyIntegrable (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
        (fun x ↦ by rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top),
      (eUnitUlocL1Norm_le_eUlocLpNorm h).trans_lt hh.2⟩

/-- Global `MemLp h s volume` with $1 \le s \le \infty$ embeds into `MemUnitUlocL1 h`. -/
theorem MemUnitUlocL1.of_memLp {s : ℝ≥0∞} (hs : 1 ≤ s) (hh : MemLp h s volume) :
    MemUnitUlocL1 h := by
  rw [memUnitUlocL1_iff_memUlocLp]
  exact (MemUlocLp.of_memLp hh).mono_exponent hs ENNReal.ofReal_ne_top
    fun x ↦ (Real.volume_closedBall x (1 / 2)).le

/-- Exact value of `unitUlocL1Norm` on constant functions. -/
theorem unitUlocL1Norm_const (c : ℝ) : unitUlocL1Norm (fun _ : ℝ ↦ c) = |c| := by
  have he : eUnitUlocL1Norm (fun _ : ℝ ↦ c) = ‖c‖ₑ := by
    refine le_antisymm (eUnitUlocL1Norm_le_iff.mpr fun n ↦ ?_) ?_
    · rw [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one, mul_one]
    · calc ‖c‖ₑ
        _ = ∫⁻ _ in Icc ((0 : ℤ) : ℝ) (((0 : ℤ) : ℝ) + 1), ‖c‖ₑ := by
            rw [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one,
              mul_one]
        _ ≤ eUnitUlocL1Norm (fun _ : ℝ ↦ c) := le_eUnitUlocL1Norm _ 0
  rw [unitUlocL1Norm_def, he, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg c)]

/-- Positive witness: every constant function belongs to `MemUnitUlocL1`. -/
theorem memUnitUlocL1_const (c : ℝ) : MemUnitUlocL1 (fun _ : ℝ ↦ c) := by
  refine ⟨locallyIntegrable_const c, ?_⟩
  have hle : eUnitUlocL1Norm (fun _ : ℝ ↦ c) ≤ ‖c‖ₑ := eUnitUlocL1Norm_le_iff.mpr fun n ↦ by
    rw [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one, mul_one]
  exact hle.trans_lt (by rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_lt_top)

/-- Negative witness: the identity function `id : ℝ → ℝ` does not belong to `MemUnitUlocL1`. -/
theorem not_memUnitUlocL1_id : ¬ MemUnitUlocL1 (id : ℝ → ℝ) := by
  intro hid
  obtain ⟨N, hN⟩ := exists_nat_gt (unitUlocL1Norm id)
  have hbound : (N : ℝ) ≤ ∫ t in ((N : ℤ) : ℝ)..(((N : ℤ) : ℝ) + 1), |id t| := by
    have hle : ((N : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) + 1 := by linarith
    calc (N : ℝ)
      _ = ∫ _ in ((N : ℤ) : ℝ)..(((N : ℤ) : ℝ) + 1), (N : ℝ) := by simp
      _ ≤ ∫ t in ((N : ℤ) : ℝ)..(((N : ℤ) : ℝ) + 1), |id t| := by
          refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
            ((continuous_abs.comp continuous_id).intervalIntegrable _ _)
            fun t ht ↦ ?_
          have ht_nonneg : 0 ≤ t := (Nat.cast_nonneg N).trans (by exact_mod_cast ht.1)
          simpa [id, abs_of_nonneg ht_nonneg] using ht.1
  linarith [intervalIntegral_abs_le_unitUlocL1Norm hid (N : ℤ)]

end UnitUlocL1

/-! ### Part B: Sturm–Liouville Weights, Hypotheses, Neutralizers, and Maximal Operator -/

namespace SturmLiouville

/-! #### 1. Weighted Measure and Weighted Hilbert Space `L²_r(ℝ)`
(`def:sl-max-op`, `prop:sl-basic-properties`) -/

section WeightedMeasure

variable {r : ℝ → ℝ}

/-- The weighted measure $\mu_r = r\,\mathrm{d}x$ on $\mathbb{R}$ associated with a weight
$r \colon \mathbb{R} \to \mathbb{R}$, defined as
`volume.withDensity (fun x ↦ ENNReal.ofReal (r x))`. -/
noncomputable def weightedMeasure (r : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (r x))

/-- The weighted Hilbert space $L^2_r(\mathbb{R}) = L^2(\mathbb{R}, \mu_r; \mathbb{C})$. -/
noncomputable abbrev WeightedL2 (r : ℝ → ℝ) := Lp ℂ 2 (weightedMeasure r)

theorem weightedMeasure_def (r : ℝ → ℝ) :
    weightedMeasure r = volume.withDensity (fun x ↦ ENNReal.ofReal (r x)) := rfl

/-- The weighted measure $\mu_r$ is always absolutely continuous with respect to Lebesgue
measure. -/
theorem weightedMeasure_absolutelyContinuous (r : ℝ → ℝ) :
    weightedMeasure r ≪ volume :=
  withDensity_absolutelyContinuous volume _

/-- When $r$ is locally integrable and strictly positive Lebesgue almost everywhere, Lebesgue
measure is absolutely continuous with respect to $\mu_r$. -/
theorem volume_absolutelyContinuous_weightedMeasure (hr_loc : LocallyIntegrable r volume)
    (hr_pos : ∀ᵐ x ∂volume, 0 < r x) :
    volume ≪ weightedMeasure r := by
  refine withDensity_absolutelyContinuous' ?_ ?_
  · exact ENNReal.measurable_ofReal.comp_aemeasurable hr_loc.aestronglyMeasurable.aemeasurable
  · filter_upwards [hr_pos] with x hx
    exact (ENNReal.ofReal_pos.mpr hx).ne'

/-- Under `LocallyIntegrable r volume` and `0 < r` a.e., almost-everywhere predicates with respect
to $\mu_r$ and Lebesgue measure coincide. -/
theorem ae_weightedMeasure_iff_ae_volume (hr_loc : LocallyIntegrable r volume)
    (hr_pos : ∀ᵐ x ∂volume, 0 < r x) {P : ℝ → Prop} :
    (∀ᵐ x ∂weightedMeasure r, P x) ↔ ∀ᵐ x ∂volume, P x :=
  ⟨fun h ↦ (volume_absolutelyContinuous_weightedMeasure hr_loc hr_pos).ae_le h,
   fun h ↦ (weightedMeasure_absolutelyContinuous r).ae_le h⟩

/-- Under `LocallyIntegrable r volume` and `0 < r` a.e., almost-everywhere equalities with respect
to $\mu_r$ and Lebesgue measure coincide. -/
theorem ae_eq_weightedMeasure_iff_ae_eq_volume {E : Type*} (hr_loc : LocallyIntegrable r volume)
    (hr_pos : ∀ᵐ x ∂volume, 0 < r x) {f g : ℝ → E} :
    f =ᵐ[weightedMeasure r] g ↔ f =ᵐ[volume] g :=
  ae_weightedMeasure_iff_ae_volume hr_loc hr_pos

/-- The weighted measure $\mu_r$ is $\sigma$-finite. -/
instance sigmaFinite_weightedMeasure (r : ℝ → ℝ) : SigmaFinite (weightedMeasure r) :=
  SigmaFinite.withDensity_ofReal r

/-- Characterization of `MemLp f 2 (weightedMeasure r)` in terms of Lebesgue measurability and
weighted square integrability $\int \lvert f(x) \rvert^2 r(x)\,\mathrm{d}x < \infty$. -/
theorem memLp_two_weightedMeasure_iff (hr_loc : LocallyIntegrable r volume)
    (hr_pos : ∀ᵐ x ∂volume, 0 < r x) {f : ℝ → ℂ} :
    MemLp f 2 (weightedMeasure r) ↔
      AEStronglyMeasurable f volume ∧ Integrable (fun x ↦ ‖f x‖ ^ 2 * r x) volume := by
  have hmeas_d : AEMeasurable (fun x ↦ ENNReal.ofReal (r x)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hr_loc.aestronglyMeasurable.aemeasurable
  have hlt_top : ∀ᵐ x ∂volume, ENNReal.ofReal (r x) < ⊤ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hmeas_iff : AEStronglyMeasurable f (weightedMeasure r) ↔ AEStronglyMeasurable f volume :=
    ⟨fun h ↦ h.mono_ac (volume_absolutelyContinuous_weightedMeasure hr_loc hr_pos),
     fun h ↦ h.mono_ac (weightedMeasure_absolutelyContinuous r)⟩
  constructor
  · intro hf
    have hf_meas : AEStronglyMeasurable f volume := hmeas_iff.mp hf.aestronglyMeasurable
    have hsq : Integrable (fun x ↦ ‖f x‖ ^ 2) (weightedMeasure r) :=
      (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
    rw [weightedMeasure_def, integrable_withDensity_iff_integrable_smul₀' hmeas_d hlt_top] at hsq
    refine ⟨hf_meas, hsq.congr ?_⟩
    filter_upwards [hr_pos] with x hx
    simp only [smul_eq_mul, ENNReal.toReal_ofReal hx.le, mul_comm]
  · rintro ⟨hf_meas, hint⟩
    have hf_wmeas : AEStronglyMeasurable f (weightedMeasure r) := hmeas_iff.mpr hf_meas
    refine (memLp_two_iff_integrable_sq_norm hf_wmeas).mpr ?_
    rw [weightedMeasure_def, integrable_withDensity_iff_integrable_smul₀' hmeas_d hlt_top]
    refine hint.congr ?_
    filter_upwards [hr_pos] with x hx
    simp only [smul_eq_mul, ENNReal.toReal_ofReal hx.le, mul_comm]

/-- Weighted $L^2_r(\mathbb{R})$ norm-squared formula:
$\lVert f \rVert_r^2 = \int_{\mathbb{R}} \lvert f(x) \rvert^2 r(x)\,\mathrm{d}x$. -/
theorem norm_sq_weightedL2_eq_integral (hr_loc : LocallyIntegrable r volume)
    (hr_pos : ∀ᵐ x ∂volume, 0 < r x) (f : WeightedL2 r) :
    ‖f‖ ^ 2 = ∫ x, ‖(f : ℝ → ℂ) x‖ ^ 2 * r x := by
  have hmeas_d : AEMeasurable (fun x ↦ ENNReal.ofReal (r x)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hr_loc.aestronglyMeasurable.aemeasurable
  have hlt_top : ∀ᵐ x ∂volume, ENNReal.ofReal (r x) < ⊤ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  have hinner_eq : ∫ x, inner ℂ ((f : ℝ → ℂ) x) ((f : ℝ → ℂ) x) ∂weightedMeasure r =
      ((∫ x, ‖(f : ℝ → ℂ) x‖ ^ 2 ∂weightedMeasure r : ℝ) : ℂ) := by
    have hpt : (fun x ↦ inner ℂ ((f : ℝ → ℂ) x) ((f : ℝ → ℂ) x)) =
        fun x ↦ ((‖(f : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) := funext fun x ↦ by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    rw [hpt]
    exact Complex.ofRealCLM.integral_comp_comm
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f))
  have hdens : ∫ x, ‖(f : ℝ → ℂ) x‖ ^ 2 ∂weightedMeasure r =
      ∫ x, (ENNReal.ofReal (r x)).toReal • ‖(f : ℝ → ℂ) x‖ ^ 2 :=
    integral_withDensity_eq_integral_toReal_smul₀ hmeas_d hlt_top (fun x ↦ ‖(f : ℝ → ℂ) x‖ ^ 2)
  rw [hinner_eq]
  change (((∫ x, ‖(f : ℝ → ℂ) x‖ ^ 2 ∂weightedMeasure r : ℝ) : ℂ)).re = _
  rw [Complex.ofReal_re, hdens]
  refine integral_congr_ae ?_
  filter_upwards [hr_pos] with x hx
  simp only [smul_eq_mul, ENNReal.toReal_ofReal hx.le, mul_comm]

/-- Weighted $L^2_r(\mathbb{R})$ inner-product formula:
$\langle f, g \rangle_r = \int_{\mathbb{R}} \overline{f(x)} g(x) r(x)\,\mathrm{d}x$. -/
theorem inner_weightedL2_eq_integral (hr_loc : LocallyIntegrable r volume)
    (hr_pos : ∀ᵐ x ∂volume, 0 < r x) (f g : WeightedL2 r) :
    ⟪f, g⟫_ℂ = ∫ x, starRingEnd ℂ ((f : ℝ → ℂ) x) * (g : ℝ → ℂ) x * (r x : ℂ) := by
  have hmeas_d : AEMeasurable (fun x ↦ ENNReal.ofReal (r x)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hr_loc.aestronglyMeasurable.aemeasurable
  have hlt_top : ∀ᵐ x ∂volume, ENNReal.ofReal (r x) < ⊤ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hdens : ∫ x, inner ℂ ((f : ℝ → ℂ) x) ((g : ℝ → ℂ) x) ∂weightedMeasure r =
      ∫ x, (ENNReal.ofReal (r x)).toReal • inner ℂ ((f : ℝ → ℂ) x) ((g : ℝ → ℂ) x) :=
    integral_withDensity_eq_integral_toReal_smul₀ hmeas_d hlt_top
      (fun x ↦ inner ℂ ((f : ℝ → ℂ) x) ((g : ℝ → ℂ) x))
  rw [L2.inner_def, hdens]
  refine integral_congr_ae ?_
  filter_upwards [hr_pos] with x hx
  simp only [RCLike.inner_apply', ENNReal.toReal_ofReal hx.le, Complex.real_smul]
  ring

/-- The weighted Hilbert space $L^2_r(\mathbb{R})$ is nontrivial whenever $r$ is locally integrable
and strictly positive almost everywhere. -/
theorem nontrivial_weightedL2 (hr_loc : LocallyIntegrable r volume)
    (hr_pos : ∀ᵐ x ∂volume, 0 < r x) :
    Nontrivial (WeightedL2 r) := by
  have hIcc_lt_top : weightedMeasure r (Icc (0 : ℝ) 1) < ⊤ := by
    rw [weightedMeasure_def, withDensity_apply _ measurableSet_Icc]
    have hint : IntegrableOn r (Icc (0 : ℝ) 1) volume := hr_loc.integrableOn_isCompact isCompact_Icc
    exact (lintegral_mono fun x ↦ Real.ofReal_le_eNorm (r x)).trans_lt hint.2
  have hIcc_ne_zero : weightedMeasure r (Icc (0 : ℝ) 1) ≠ 0 := by
    intro h0
    have hvol0 : volume (Icc (0 : ℝ) 1) = 0 :=
      volume_absolutelyContinuous_weightedMeasure hr_loc hr_pos h0
    simp [Real.volume_Icc] at hvol0
  let v : WeightedL2 r := indicatorConstLp 2 measurableSet_Icc hIcc_lt_top.ne (1 : ℂ)
  refine ⟨⟨v, 0, fun hv ↦ ?_⟩⟩
  have hnorm : ‖v‖ = 0 := by rw [hv, norm_zero]
  have hnorm_eq : ‖v‖ =
      ‖(1 : ℂ)‖ * (weightedMeasure r).real (Icc (0 : ℝ) 1) ^ (1 / (2 : ℝ≥0∞).toReal) :=
    norm_indicatorConstLp (p := (2 : ℝ≥0∞)) (μ := weightedMeasure r)
      (s := Icc (0 : ℝ) 1) (hs := measurableSet_Icc) (hμs := hIcc_lt_top.ne) (c := (1 : ℂ))
      two_ne_zero ENNReal.ofNat_ne_top
  rw [hnorm_eq, norm_one, one_mul, measureReal_def, ENNReal.toReal_ofNat,
    Real.rpow_eq_zero ENNReal.toReal_nonneg (by positivity)] at hnorm
  rcases (ENNReal.toReal_eq_zero_iff _).mp hnorm with h0 | htop
  · exact hIcc_ne_zero h0
  · exact hIcc_lt_top.ne htop

end WeightedMeasure

/-! #### 2. Coefficient Hypotheses (`def:sl-hyp`) -/

section Hypotheses

/-- Standard local integrability and a.e. positivity assumptions on the three Sturm–Liouville
coefficients $(p, q, r)$ on $\mathbb{R}$. -/
structure StandardCoeff (p q r : ℝ → ℝ) : Prop where
  /-- Local integrability of the weight $r$. -/
  r_locInt : LocallyIntegrable r volume
  /-- Local integrability of the reciprocal leading coefficient $1/p$. -/
  inv_p_locInt : LocallyIntegrable (fun x ↦ (p x)⁻¹) volume
  /-- Local integrability of the potential $q$. -/
  q_locInt : LocallyIntegrable q volume
  /-- Almost-everywhere positivity of $p$. -/
  p_pos_ae : ∀ᵐ x ∂volume, 0 < p x
  /-- Almost-everywhere positivity of $r$. -/
  r_pos_ae : ∀ᵐ x ∂volume, 0 < r x

/-- Behrndt–Schmitz–Trunk limit-point and semiboundedness hypotheses on $(p, q, r)$:
$1/p \in L^\eta(\mathbb{R})$ for some $\eta \in [1, \infty]$, $q \in L^1_{\mathrm{u}}(\mathbb{R})$,
and $\mathrm{ess\,inf}_{t \in \mathbb{R} \setminus [a, b]} r(t) > 0$ for some $a < b$. -/
structure LimitPointHyp (p q r : ℝ → ℝ) : Prop extends StandardCoeff p q r where
  /-- Global $L^\eta$ membership of $1/p$ for some $\eta \in [1, \infty]$. -/
  inv_p_memLp : ∃ η : ℝ≥0∞, 1 ≤ η ∧ MemLp (fun x ↦ (p x)⁻¹) η volume
  /-- Unit-interval uniformly local $L^1$ membership of $q$. -/
  q_memUloc : MemUnitUlocL1 q
  /-- Essential positivity of $r$ outside some compact interval $[a, b]$. -/
  r_essInf_pos :
    ∃ a b : ℝ, a < b ∧
      0 < essInf (fun t ↦ ENNReal.ofReal (r t)) (volume.restrict (Set.Icc a b)ᶜ)

/-- Characterization of positive essential infimum of `ENNReal.ofReal ∘ r` on `(Icc a b)ᶜ`:
`0 < essInf (fun t ↦ ENNReal.ofReal (r t)) (volume.restrict (Icc a b)ᶜ)` if and only if there
exists a real constant $c > 0$ such that $c \le r(t)$ for almost every $t \notin [a, b]$. -/
theorem essInf_ofReal_pos_iff {r : ℝ → ℝ} {a b : ℝ} :
    0 < essInf (fun t ↦ ENNReal.ofReal (r t)) (volume.restrict (Set.Icc a b)ᶜ) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᵐ t ∂volume.restrict (Set.Icc a b)ᶜ, c ≤ r t := by
  have hμ_ne : (volume : Measure ℝ).restrict (Set.Icc a b)ᶜ ≠ 0 := by
    intro h0
    have hval : ((volume : Measure ℝ).restrict (Set.Icc a b)ᶜ) (Ioi (max a b)) = 0 := by
      simp [h0]
    rw [Measure.restrict_apply measurableSet_Ioi] at hval
    have hsub : Ioi (max a b) ⊆ (Icc a b)ᶜ := fun x hx hmem ↦
      not_lt_of_ge (hmem.2.trans (le_max_right a b)) hx
    rw [inter_eq_left.mpr hsub, Real.volume_Ioi] at hval
    exact ENNReal.top_ne_zero hval
  constructor
  · intro hpos
    obtain ⟨d, hd0, hd_lt⟩ := exists_between hpos
    have hd_ne_top : d ≠ ⊤ := hd_lt.ne_top
    have hd_real_pos : 0 < d.toReal := ENNReal.toReal_pos hd0.ne' hd_ne_top
    refine ⟨d.toReal, hd_real_pos, ?_⟩
    have hae := ae_lt_of_lt_essInf hd_lt
    filter_upwards [hae] with t ht
    have hle : ENNReal.ofReal d.toReal ≤ ENNReal.ofReal (r t) := by
      rw [ENNReal.ofReal_toReal hd_ne_top]; exact ht.le
    by_contra hlt
    push Not at hlt
    have hr_lt : ENNReal.ofReal (r t) < ENNReal.ofReal d.toReal :=
      (ENNReal.ofReal_lt_ofReal_iff hd_real_pos).mpr hlt
    exact not_lt_of_ge hle hr_lt
  · rintro ⟨c, hc_pos, hae⟩
    have hle : ENNReal.ofReal c ≤
        essInf (fun t ↦ ENNReal.ofReal (r t)) (volume.restrict (Set.Icc a b)ᶜ) := by
      refine le_essInf_of_ae_le (ENNReal.ofReal c) ?_
      filter_upwards [hae] with t ht
      exact ENNReal.ofReal_le_ofReal ht
    exact (ENNReal.ofReal_pos.mpr hc_pos).trans_le hle

/-- Smart constructor for `LimitPointHyp` deriving `inv_p_locInt` and `q_locInt` automatically
from `inv_p_memLp` and `q_memUloc`. -/
theorem LimitPointHyp.mk' {p q r : ℝ → ℝ}
    (hr_loc : LocallyIntegrable r volume)
    (hp_pos : ∀ᵐ x ∂volume, 0 < p x)
    (hr_pos : ∀ᵐ x ∂volume, 0 < r x)
    (hinv_p : ∃ η : ℝ≥0∞, 1 ≤ η ∧ MemLp (fun x ↦ (p x)⁻¹) η volume)
    (hq_uloc : MemUnitUlocL1 q)
    (hr_inf : ∃ a b : ℝ, a < b ∧
      0 < essInf (fun t ↦ ENNReal.ofReal (r t)) (volume.restrict (Set.Icc a b)ᶜ)) :
    LimitPointHyp p q r := by
  obtain ⟨η, hη1, hη_mem⟩ := hinv_p
  exact {
    r_locInt := hr_loc
    inv_p_locInt := hη_mem.locallyIntegrable hη1
    q_locInt := hq_uloc.locallyIntegrable
    p_pos_ae := hp_pos
    r_pos_ae := hr_pos
    inv_p_memLp := ⟨η, hη1, hη_mem⟩
    q_memUloc := hq_uloc
    r_essInf_pos := hr_inf
  }

end Hypotheses

/-! #### 3. Weight Neutralizer Set `Ω_g` (`def:sl-max-op`, `prop:sl-basic-properties`) -/

section Neutralizer

/-- The weight-neutralizer exceptional set $\Omega_g = \{x \in \mathbb{R} : r(x) g(x) < 1\}$. -/
def neutralizerSet (r g : ℝ → ℝ) : Set ℝ :=
  {x : ℝ | r x * g x < 1}

theorem neutralizerSet_def (r g : ℝ → ℝ) :
    neutralizerSet r g = {x : ℝ | r x * g x < 1} := rfl

@[simp, grind =]
theorem mem_neutralizerSet_iff {r g : ℝ → ℝ} {x : ℝ} :
    x ∈ neutralizerSet r g ↔ r x * g x < 1 := Iff.rfl

/-- For the exact reciprocal neutralizer $g = 1/r$, $\Omega_{1/r}$ has Lebesgue measure zero
whenever $r > 0$ almost everywhere. -/
theorem volume_neutralizerSet_inv_eq_zero {r : ℝ → ℝ} (hr_pos : ∀ᵐ x ∂volume, 0 < r x) :
    volume (neutralizerSet r (fun x ↦ (r x)⁻¹)) = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hr_pos] with x hx
  rw [mem_neutralizerSet_iff, mul_inv_cancel₀ hx.ne']
  exact lt_irrefl 1

/-- Under almost-everywhere positivity of $r$ and positive essential infimum outside a compact
interval $[a, b]$, for every $\varepsilon > 0$ there exists a constant neutralizer $c \ge 0$ such
that $\mu(\Omega_c) < \varepsilon$. -/
theorem exists_const_volume_neutralizerSet_lt {r : ℝ → ℝ} (hr_meas : AEMeasurable r volume)
    (hr_pos : ∀ᵐ x ∂volume, 0 < r x)
    (hr_inf : ∃ a b : ℝ, a < b ∧
      0 < essInf (fun t ↦ ENNReal.ofReal (r t)) (volume.restrict (Set.Icc a b)ᶜ))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ volume (neutralizerSet r (fun _ ↦ c)) < ε := by
  obtain ⟨a, b, _, hinf⟩ := hr_inf
  obtain ⟨c₀, hc₀_pos, hc₀_ae⟩ := essInf_ofReal_pos_iff.mp hinf
  let r' : ℝ → ℝ := hr_meas.mk r
  have hr_eq : r =ᵐ[volume] r' := hr_meas.ae_eq_mk
  have hr'_meas : Measurable r' := hr_meas.measurable_mk
  let E : ℕ → Set ℝ := fun k ↦ Icc a b ∩ {x : ℝ | r' x < ((k : ℝ) + 1)⁻¹}
  have hE_meas : ∀ k : ℕ, MeasurableSet (E k) := fun k ↦
    measurableSet_Icc.inter (measurableSet_lt hr'_meas measurable_const)
  have hE_anti : Antitone E := fun i j hij x hx ↦
    ⟨hx.1, lt_of_lt_of_le hx.2
      (inv_anti₀ (by positivity : (0 : ℝ) < (i : ℝ) + 1)
        (by exact_mod_cast Nat.add_le_add_right hij 1))⟩
  have hE0_ne_top : volume (E 0) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt (by simp [Real.volume_Icc])).ne
  have hInter_zero : volume (⋂ k : ℕ, E k) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hr_pos, hr_eq] with x hx_pos hx_eq hx_mem
    obtain ⟨k, hk⟩ := exists_nat_gt (r x)⁻¹
    have hk_mem := mem_iInter.mp hx_mem k
    have hlt : r x < ((k : ℝ) + 1)⁻¹ := by simpa [E, hx_eq] using hk_mem.2
    have hinv_lt : ((k : ℝ) + 1)⁻¹ < r x := by
      have h1 : (r x)⁻¹ < (k : ℝ) + 1 := hk.trans (lt_add_one _)
      exact (inv_lt_comm₀ hx_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp h1
    exact not_lt_of_gt hlt hinv_lt
  have htend : Tendsto (fun k : ℕ ↦ volume (E k)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (fun k ↦ (hE_meas k).nullMeasurableSet) hE_anti
      ⟨0, hE0_ne_top⟩
    rwa [hInter_zero] at ht
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  let c : ℝ := max ((k : ℝ) + 1) c₀⁻¹
  have hc_nonneg : 0 ≤ c := le_trans (by positivity) (le_max_left _ _)
  refine ⟨c, hc_nonneg, lt_of_le_of_lt ?_ hk⟩
  have hae_sub : ∀ᵐ x ∂volume, x ∈ neutralizerSet r (fun _ ↦ c) → x ∈ E k := by
    have hc₀_ae' : ∀ᵐ x ∂volume, x ∉ Icc a b → c₀ ≤ r x := by
      rwa [ae_restrict_iff' measurableSet_Icc.compl] at hc₀_ae
    filter_upwards [hr_eq, hc₀_ae'] with x hx_eq hx_out hx_neut
    rw [mem_neutralizerSet_iff] at hx_neut
    have hx_in : x ∈ Icc a b := by
      by_contra hx_not
      have h1 : 1 ≤ r x * c := calc
        (1 : ℝ) = c₀ * c₀⁻¹ := (mul_inv_cancel₀ hc₀_pos.ne').symm
        _ ≤ r x * c := mul_le_mul (hx_out hx_not) (le_max_right _ _) (by positivity)
            (hc₀_pos.le.trans (hx_out hx_not))
      exact not_lt_of_ge h1 hx_neut
    refine ⟨hx_in, ?_⟩
    rw [mem_ofPred_eq, ← hx_eq]
    have hmul : r x * ((k : ℝ) + 1) < 1 := by
      by_cases hrx : 0 ≤ r x
      · exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hrx).trans_lt hx_neut
      · push Not at hrx
        exact (mul_neg_of_neg_of_pos hrx (by positivity)).trans zero_lt_one
    rw [← one_div]
    exact (lt_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr hmul
  have hnull : volume (neutralizerSet r (fun _ ↦ c) \ E k) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae_sub] with x hx ⟨h1, h2⟩
    exact h2 (hx h1)
  calc volume (neutralizerSet r (fun _ ↦ c))
    _ ≤ volume ((neutralizerSet r (fun _ ↦ c) \ E k) ∪ E k) :=
        measure_mono fun x hx ↦ by
          by_cases h : x ∈ E k
          · exact Or.inr h
          · exact Or.inl ⟨hx, h⟩
    _ ≤ volume (neutralizerSet r (fun _ ↦ c) \ E k) + volume (E k) := measure_union_le _ _
    _ = volume (E k) := by rw [hnull, zero_add]

end Neutralizer

/-! #### 4. Maximal Sturm–Liouville Operator `T_max` and Negative-Form Cone
(`def:sl-max-op`, `prop:sl-basic-properties`) -/

section MaximalOperator

/-- The Sturm–Liouville differential expression
$\tau(f_0, u)(x) = r(x)^{-1}(-u'(x) + q(x) f_0(x))$ associated with a representative $f_0$ and its
quasi-derivative $u$. -/
noncomputable def diffExpr (q r : ℝ → ℝ) (f₀ u : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((r x : ℝ) : ℂ)⁻¹ * (-deriv u x + ((q x : ℝ) : ℂ) * f₀ x)

theorem diffExpr_def (q r : ℝ → ℝ) (f₀ u : ℝ → ℂ) (x : ℝ) :
    diffExpr q r f₀ u x = ((r x : ℝ) : ℂ)⁻¹ * (-deriv u x + ((q x : ℝ) : ℂ) * f₀ x) := rfl

/-- Predicate expressing that $(f_0, u)$ is a valid locally absolutely continuous pair representing
an element of the maximal domain $D(T_{\max})$: both $f_0$ and $u$ are locally absolutely
continuous on $\mathbb{R}$, $p f_0' = u$ Lebesgue almost everywhere, and both $f_0$ and
$\tau(f_0, u)$ belong to $L^2_r(\mathbb{R})$. -/
def IsMaxDomainRep (p q r : ℝ → ℝ) (f₀ u : ℝ → ℂ) : Prop :=
  LocallyAbsolutelyContinuousOn f₀ univ ∧
  LocallyAbsolutelyContinuousOn u univ ∧
  (fun x ↦ ((p x : ℝ) : ℂ) * deriv f₀ x) =ᵐ[volume] u ∧
  MemLp f₀ 2 (weightedMeasure r) ∧
  MemLp (diffExpr q r f₀ u) 2 (weightedMeasure r)

theorem isMaxDomainRep_def (p q r : ℝ → ℝ) (f₀ u : ℝ → ℂ) :
    IsMaxDomainRep p q r f₀ u =
      (LocallyAbsolutelyContinuousOn f₀ univ ∧
        LocallyAbsolutelyContinuousOn u univ ∧
        (fun x ↦ ((p x : ℝ) : ℂ) * deriv f₀ x) =ᵐ[volume] u ∧
        MemLp f₀ 2 (weightedMeasure r) ∧
        MemLp (diffExpr q r f₀ u) 2 (weightedMeasure r)) := rfl

/-- Every complex-valued locally absolutely continuous function on $\mathbb{R}$ is differentiable
Lebesgue almost everywhere. -/
theorem ae_differentiableAt_of_locallyAbsolutelyContinuousOn {f : ℝ → ℂ}
    (hf : LocallyAbsolutelyContinuousOn f univ) :
    ∀ᵐ x ∂volume, DifferentiableAt ℝ f x := by
  have hcov : ∀ n : ℤ, ∀ᵐ x ∂volume, x ∈ Icc (n : ℝ) ((n : ℝ) + 1) → DifferentiableAt ℝ f x := by
    intro n
    have hle : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hac := hf.absolutelyContinuousOnInterval (n : ℝ) ((n : ℝ) + 1)
    simpa [uIcc_of_le hle] using hac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  rw [← ae_all_iff] at hcov
  filter_upwards [hcov] with x hx
  exact hx ⌊x⌋ ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩

/-- Uniqueness of continuous representatives: if two continuous functions
$\mathbb{R} \to \mathbb{C}$ agree Lebesgue almost everywhere, then they are identical
everywhere. -/
theorem eq_of_continuous_of_ae_eq {f₀ f₁ : ℝ → ℂ} (hf₀ : Continuous f₀) (hf₁ : Continuous f₁)
    (hae : f₀ =ᵐ[volume] f₁) : f₀ = f₁ :=
  MeasureTheory.Measure.eq_of_ae_eq hae hf₀ hf₁

private lemma locallyAbsolutelyContinuousOn_zero :
    LocallyAbsolutelyContinuousOn (0 : ℝ → ℂ) univ :=
  (LipschitzWith.const (0 : ℂ)).locallyAbsolutelyContinuousOn univ

private lemma locallyAbsolutelyContinuousOn_add {f g : ℝ → ℂ}
    (hf : LocallyAbsolutelyContinuousOn f univ) (hg : LocallyAbsolutelyContinuousOn g univ) :
    LocallyAbsolutelyContinuousOn (f + g) univ :=
  locallyAbsolutelyContinuousOn_iff.mpr fun a b _ _ ↦
    (hf.absolutelyContinuousOnInterval a b).add (hg.absolutelyContinuousOnInterval a b)

private lemma locallyAbsolutelyContinuousOn_smul {f : ℝ → ℂ} (c : ℂ)
    (hf : LocallyAbsolutelyContinuousOn f univ) :
    LocallyAbsolutelyContinuousOn (c • f) univ :=
  locallyAbsolutelyContinuousOn_iff.mpr fun a b _ _ ↦ by
    have hlip : LipschitzWith ‖c‖₊ (fun z : ℂ ↦ c * z) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simp only [dist_eq_norm, ← mul_sub, norm_mul, coe_nnNorm]; rfl
    exact (hlip.comp_absolutelyContinuousOnInterval (hf.absolutelyContinuousOnInterval a b)).congr
      fun _ _ ↦ rfl

/-- Zero is a valid maximal-domain representative pair. -/
theorem IsMaxDomainRep.zero (p q r : ℝ → ℝ) : IsMaxDomainRep p q r 0 0 := by
  refine ⟨locallyAbsolutelyContinuousOn_zero, locallyAbsolutelyContinuousOn_zero,
    .of_forall fun x ↦ by simp, MemLp.zero, ?_⟩
  have h0 : diffExpr q r 0 0 = 0 := funext fun x ↦ by simp [diffExpr]
  rw [h0]
  exact MemLp.zero

/-- Pointwise addition preserves `IsMaxDomainRep`. -/
theorem IsMaxDomainRep.add {p q r : ℝ → ℝ} {f₀ u₀ f₁ u₁ : ℝ → ℂ}
    (h₀ : IsMaxDomainRep p q r f₀ u₀) (h₁ : IsMaxDomainRep p q r f₁ u₁) :
    IsMaxDomainRep p q r (f₀ + f₁) (u₀ + u₁) := by
  refine ⟨locallyAbsolutelyContinuousOn_add h₀.1 h₁.1,
    locallyAbsolutelyContinuousOn_add h₀.2.1 h₁.2.1, ?_, h₀.2.2.2.1.add h₁.2.2.2.1, ?_⟩
  · filter_upwards [ae_differentiableAt_of_locallyAbsolutelyContinuousOn h₀.1,
      ae_differentiableAt_of_locallyAbsolutelyContinuousOn h₁.1, h₀.2.2.1, h₁.2.2.1] with
      x hdf₀ hdf₁ hu₀ hu₁
    simp only [Pi.add_apply, deriv_add hdf₀ hdf₁, mul_add]
    exact congrArg₂ (· + ·) hu₀ hu₁
  · have hae : diffExpr q r (f₀ + f₁) (u₀ + u₁) =ᵐ[volume]
        diffExpr q r f₀ u₀ + diffExpr q r f₁ u₁ := by
      filter_upwards [ae_differentiableAt_of_locallyAbsolutelyContinuousOn h₀.2.1,
        ae_differentiableAt_of_locallyAbsolutelyContinuousOn h₁.2.1] with x hdu₀ hdu₁
      simp only [diffExpr, Pi.add_apply, deriv_add hdu₀ hdu₁]
      ring
    exact (h₀.2.2.2.2.add h₁.2.2.2.2).ae_eq
      ((weightedMeasure_absolutelyContinuous r).ae_eq hae.symm)

/-- Scalar multiplication by `c : ℂ` preserves `IsMaxDomainRep`. -/
theorem IsMaxDomainRep.smul {p q r : ℝ → ℝ} {f₀ u₀ : ℝ → ℂ} (c : ℂ)
    (h₀ : IsMaxDomainRep p q r f₀ u₀) :
    IsMaxDomainRep p q r (c • f₀) (c • u₀) := by
  refine ⟨locallyAbsolutelyContinuousOn_smul c h₀.1,
    locallyAbsolutelyContinuousOn_smul c h₀.2.1, ?_, h₀.2.2.2.1.const_smul c, ?_⟩
  · filter_upwards [ae_differentiableAt_of_locallyAbsolutelyContinuousOn h₀.1, h₀.2.2.1] with
      x hdf₀ hu₀
    have hderiv : deriv (c • f₀) x = c * deriv f₀ x := by
      have hfun : (c • f₀) = fun t ↦ c * f₀ t := rfl
      rw [hfun]
      exact (hdf₀.hasDerivAt.const_mul c).deriv
    simp only [Pi.smul_apply, smul_eq_mul, hderiv]
    calc ((p x : ℝ) : ℂ) * (c * deriv f₀ x)
      _ = c * (((p x : ℝ) : ℂ) * deriv f₀ x) := by ring
      _ = c * u₀ x := by rw [hu₀]
  · have hae : diffExpr q r (c • f₀) (c • u₀) =ᵐ[volume] c • diffExpr q r f₀ u₀ := by
      filter_upwards [ae_differentiableAt_of_locallyAbsolutelyContinuousOn h₀.2.1] with x hdu₀
      have hderiv : deriv (c • u₀) x = c * deriv u₀ x := by
        have hfun : (c • u₀) = fun t ↦ c * u₀ t := rfl
        rw [hfun]
        exact (hdu₀.hasDerivAt.const_mul c).deriv
      simp only [diffExpr, Pi.smul_apply, smul_eq_mul, hderiv]
      ring
    exact (h₀.2.2.2.2.const_smul c).ae_eq
      ((weightedMeasure_absolutelyContinuous r).ae_eq hae.symm)

section DomainAndOperator

variable {p q r : ℝ → ℝ}

/-- Uniqueness of the locally AC pair `(f₀, u)` representing an element `f : WeightedL2 r`. -/
private lemma eq_of_isMaxDomainRep_of_ae_eq (hr_loc : LocallyIntegrable r volume)
    (hr_pos : ∀ᵐ x ∂volume, 0 < r x) {f : WeightedL2 r} {f₀ u₀ f₁ u₁ : ℝ → ℂ}
    (hf₀_eq : (f : ℝ → ℂ) =ᵐ[weightedMeasure r] f₀) (h₀ : IsMaxDomainRep p q r f₀ u₀)
    (hf₁_eq : (f : ℝ → ℂ) =ᵐ[weightedMeasure r] f₁) (h₁ : IsMaxDomainRep p q r f₁ u₁) :
    f₀ = f₁ ∧ u₀ = u₁ := by
  have hf_ae : f₀ =ᵐ[volume] f₁ :=
    (ae_eq_weightedMeasure_iff_ae_eq_volume hr_loc hr_pos).mp (hf₀_eq.symm.trans hf₁_eq)
  have hf_eq : f₀ = f₁ :=
    eq_of_continuous_of_ae_eq (continuousOn_univ.mp (h₀.1.continuousOn isOpen_univ))
      (continuousOn_univ.mp (h₁.1.continuousOn isOpen_univ)) hf_ae
  subst hf_eq
  have hu_ae : u₀ =ᵐ[volume] u₁ := h₀.2.2.1.symm.trans h₁.2.2.1
  have hu_eq : u₀ = u₁ :=
    eq_of_continuous_of_ae_eq (continuousOn_univ.mp (h₀.2.1.continuousOn isOpen_univ))
      (continuousOn_univ.mp (h₁.2.1.continuousOn isOpen_univ)) hu_ae
  exact ⟨rfl, hu_eq⟩

/-- The maximal domain $D(T_{\max}) \subseteq L^2_r(\mathbb{R})$ as a $\mathbb{C}$-submodule. -/
def maximalDomain (p q r : ℝ → ℝ) : Submodule ℂ (WeightedL2 r) where
  carrier := {f : WeightedL2 r |
    ∃ f₀ u : ℝ → ℂ, (f : ℝ → ℂ) =ᵐ[weightedMeasure r] f₀ ∧ IsMaxDomainRep p q r f₀ u}
  zero_mem' := ⟨0, 0, Lp.coeFn_zero ℂ 2 (weightedMeasure r), IsMaxDomainRep.zero p q r⟩
  add_mem' := by
    rintro f g ⟨f₀, u₀, hf₀, hrep₀⟩ ⟨g₀, v₀, hg₀, hrep₁⟩
    exact ⟨f₀ + g₀, u₀ + v₀, (Lp.coeFn_add f g).trans (hf₀.add hg₀), hrep₀.add hrep₁⟩
  smul_mem' := by
    rintro c f ⟨f₀, u₀, hf₀, hrep₀⟩
    exact ⟨c • f₀, c • u₀, (Lp.coeFn_smul c f).trans (hf₀.const_smul c), hrep₀.smul c⟩

theorem mem_maximalDomain_iff {f : WeightedL2 r} :
    f ∈ maximalDomain p q r ↔
      ∃ f₀ u : ℝ → ℂ, (f : ℝ → ℂ) =ᵐ[weightedMeasure r] f₀ ∧ IsMaxDomainRep p q r f₀ u :=
  Iff.rfl

/-- The canonical locally absolutely continuous representative of an element of
`maximalDomain p q r`. -/
noncomputable def acRep (f : maximalDomain p q r) : ℝ → ℂ :=
  f.property.choose

/-- The canonical locally absolutely continuous quasi-derivative $u = p f_0'$ of an element of
`maximalDomain p q r`. -/
noncomputable def quasiDeriv (f : maximalDomain p q r) : ℝ → ℂ :=
  f.property.choose_spec.choose

private lemma acRep_quasiDeriv_spec (f : maximalDomain p q r) :
    ((f : WeightedL2 r) : ℝ → ℂ) =ᵐ[weightedMeasure r] acRep f ∧
      IsMaxDomainRep p q r (acRep f) (quasiDeriv f) :=
  f.property.choose_spec.choose_spec

/-- The canonical representative `acRep f` is locally absolutely continuous on $\mathbb{R}$. -/
theorem locallyAbsolutelyContinuousOn_acRep (f : maximalDomain p q r) :
    LocallyAbsolutelyContinuousOn (acRep f) univ :=
  (acRep_quasiDeriv_spec f).2.1

/-- The canonical representative `acRep f` is continuous on $\mathbb{R}$. -/
theorem continuous_acRep (f : maximalDomain p q r) : Continuous (acRep f) :=
  continuousOn_univ.mp (locallyAbsolutelyContinuousOn_acRep f |>.continuousOn isOpen_univ)

/-- The canonical quasi-derivative `quasiDeriv f` is locally absolutely continuous on
$\mathbb{R}$. -/
theorem locallyAbsolutelyContinuousOn_quasiDeriv (f : maximalDomain p q r) :
    LocallyAbsolutelyContinuousOn (quasiDeriv f) univ :=
  (acRep_quasiDeriv_spec f).2.2.1

/-- The canonical quasi-derivative `quasiDeriv f` is continuous on $\mathbb{R}$. -/
theorem continuous_quasiDeriv (f : maximalDomain p q r) : Continuous (quasiDeriv f) :=
  continuousOn_univ.mp (locallyAbsolutelyContinuousOn_quasiDeriv f |>.continuousOn isOpen_univ)

/-- The quasi-derivative relation $p (f_0)' = u$ holds Lebesgue almost everywhere. -/
theorem ae_eq_quasiDeriv (f : maximalDomain p q r) :
    (fun x ↦ ((p x : ℝ) : ℂ) * deriv (acRep f) x) =ᵐ[volume] quasiDeriv f :=
  (acRep_quasiDeriv_spec f).2.2.2.1

/-- Membership of `acRep f` in `MemLp _ 2 (weightedMeasure r)`. -/
theorem memLp_acRep (f : maximalDomain p q r) :
    MemLp (acRep f) 2 (weightedMeasure r) :=
  (acRep_quasiDeriv_spec f).2.2.2.2.1

/-- Membership of `diffExpr q r (acRep f) (quasiDeriv f)` in `MemLp _ 2 (weightedMeasure r)`. -/
theorem memLp_diffExpr_acRep (f : maximalDomain p q r) :
    MemLp (diffExpr q r (acRep f) (quasiDeriv f)) 2 (weightedMeasure r) :=
  (acRep_quasiDeriv_spec f).2.2.2.2.2

/-- The representative `acRep f` agrees with `f` $\mu_r$-almost everywhere. -/
theorem ae_eq_weightedMeasure_acRep (f : maximalDomain p q r) :
    ((f : WeightedL2 r) : ℝ → ℂ) =ᵐ[weightedMeasure r] acRep f :=
  (acRep_quasiDeriv_spec f).1

/-- Under `LocallyIntegrable r volume` and `0 < r` a.e., `acRep f` agrees with `f` Lebesgue
almost everywhere. -/
theorem ae_eq_acRep (hr_loc : LocallyIntegrable r volume) (hr_pos : ∀ᵐ x ∂volume, 0 < r x)
    (f : maximalDomain p q r) :
    ((f : WeightedL2 r) : ℝ → ℂ) =ᵐ[volume] acRep f :=
  (ae_eq_weightedMeasure_iff_ae_eq_volume hr_loc hr_pos).mp (ae_eq_weightedMeasure_acRep f)

/-- Uniqueness of `acRep f`: any valid locally AC representative pair `(f₀, u)` for `f` satisfies
`acRep f = f₀`. -/
theorem acRep_eq_of_isMaxDomainRep (hr_loc : LocallyIntegrable r volume)
    (hr_pos : ∀ᵐ x ∂volume, 0 < r x) (f : maximalDomain p q r) {f₀ u : ℝ → ℂ}
    (hf₀_eq : ((f : WeightedL2 r) : ℝ → ℂ) =ᵐ[weightedMeasure r] f₀)
    (hrep : IsMaxDomainRep p q r f₀ u) :
    acRep f = f₀ :=
  (eq_of_isMaxDomainRep_of_ae_eq hr_loc hr_pos
    (ae_eq_weightedMeasure_acRep f) (acRep_quasiDeriv_spec f).2 hf₀_eq hrep).1

/-- Uniqueness of `quasiDeriv f`: any valid locally AC representative pair `(f₀, u)` for `f`
satisfies `quasiDeriv f = u`. -/
theorem quasiDeriv_eq_of_isMaxDomainRep (hr_loc : LocallyIntegrable r volume)
    (hr_pos : ∀ᵐ x ∂volume, 0 < r x) (f : maximalDomain p q r) {f₀ u : ℝ → ℂ}
    (hf₀_eq : ((f : WeightedL2 r) : ℝ → ℂ) =ᵐ[weightedMeasure r] f₀)
    (hrep : IsMaxDomainRep p q r f₀ u) :
    quasiDeriv f = u :=
  (eq_of_isMaxDomainRep_of_ae_eq hr_loc hr_pos
    (ae_eq_weightedMeasure_acRep f) (acRep_quasiDeriv_spec f).2 hf₀_eq hrep).2

/-- Additivity of canonical representatives under `LocallyIntegrable r volume` and `0 < r` a.e. -/
theorem acRep_add (hr_loc : LocallyIntegrable r volume) (hr_pos : ∀ᵐ x ∂volume, 0 < r x)
    (f g : maximalDomain p q r) :
    acRep (f + g) = acRep f + acRep g :=
  acRep_eq_of_isMaxDomainRep hr_loc hr_pos (f + g)
    ((Lp.coeFn_add (f : WeightedL2 r) (g : WeightedL2 r)).trans
      ((ae_eq_weightedMeasure_acRep f).add (ae_eq_weightedMeasure_acRep g)))
    ((acRep_quasiDeriv_spec f).2.add (acRep_quasiDeriv_spec g).2)

/-- Additivity of canonical quasi-derivatives under `LocallyIntegrable r volume` and
`0 < r` a.e. -/
theorem quasiDeriv_add (hr_loc : LocallyIntegrable r volume) (hr_pos : ∀ᵐ x ∂volume, 0 < r x)
    (f g : maximalDomain p q r) :
    quasiDeriv (f + g) = quasiDeriv f + quasiDeriv g :=
  quasiDeriv_eq_of_isMaxDomainRep hr_loc hr_pos (f + g)
    ((Lp.coeFn_add (f : WeightedL2 r) (g : WeightedL2 r)).trans
      ((ae_eq_weightedMeasure_acRep f).add (ae_eq_weightedMeasure_acRep g)))
    ((acRep_quasiDeriv_spec f).2.add (acRep_quasiDeriv_spec g).2)

/-- Homogeneity of canonical representatives under `LocallyIntegrable r volume` and `0 < r` a.e. -/
theorem acRep_smul (hr_loc : LocallyIntegrable r volume) (hr_pos : ∀ᵐ x ∂volume, 0 < r x)
    (c : ℂ) (f : maximalDomain p q r) :
    acRep (c • f) = c • acRep f :=
  acRep_eq_of_isMaxDomainRep hr_loc hr_pos (c • f)
    ((Lp.coeFn_smul c (f : WeightedL2 r)).trans ((ae_eq_weightedMeasure_acRep f).const_smul c))
    ((acRep_quasiDeriv_spec f).2.smul c)

/-- Homogeneity of canonical quasi-derivatives under `LocallyIntegrable r volume` and
`0 < r` a.e. -/
theorem quasiDeriv_smul (hr_loc : LocallyIntegrable r volume) (hr_pos : ∀ᵐ x ∂volume, 0 < r x)
    (c : ℂ) (f : maximalDomain p q r) :
    quasiDeriv (c • f) = c • quasiDeriv f :=
  quasiDeriv_eq_of_isMaxDomainRep hr_loc hr_pos (c • f)
    ((Lp.coeFn_smul c (f : WeightedL2 r)).trans ((ae_eq_weightedMeasure_acRep f).const_smul c))
    ((acRep_quasiDeriv_spec f).2.smul c)

/-- The maximal three-coefficient Sturm–Liouville operator
$T_{\max} \colon D(T_{\max}) \to L^2_r(\mathbb{R})$ as a partially defined complex linear operator
`WeightedL2 r →ₗ.[ℂ] WeightedL2 r`. -/
noncomputable def maximalOp (p q r : ℝ → ℝ) (hr_loc : LocallyIntegrable r volume)
    (hr_pos : ∀ᵐ x ∂volume, 0 < r x) :
    WeightedL2 r →ₗ.[ℂ] WeightedL2 r where
  domain := maximalDomain p q r
  toFun := {
    toFun := fun f ↦ (memLp_diffExpr_acRep f).toLp (diffExpr q r (acRep f) (quasiDeriv f))
    map_add' := fun f g ↦ by
      apply Lp.ext
      refine (MemLp.coeFn_toLp _).trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
      refine EventuallyEq.trans ?_ ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _)).symm
      rw [acRep_add hr_loc hr_pos, quasiDeriv_add hr_loc hr_pos]
      refine (weightedMeasure_absolutelyContinuous r).ae_eq ?_
      filter_upwards [ae_differentiableAt_of_locallyAbsolutelyContinuousOn
        (locallyAbsolutelyContinuousOn_quasiDeriv f),
        ae_differentiableAt_of_locallyAbsolutelyContinuousOn
        (locallyAbsolutelyContinuousOn_quasiDeriv g)] with x hdf hdg
      simp only [diffExpr, Pi.add_apply, deriv_add hdf hdg]
      ring
    map_smul' := fun c f ↦ by
      apply Lp.ext
      simp only [RingHom.id_apply]
      refine (MemLp.coeFn_toLp _).trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
      refine EventuallyEq.trans ?_ ((MemLp.coeFn_toLp _).const_smul c).symm
      rw [acRep_smul hr_loc hr_pos, quasiDeriv_smul hr_loc hr_pos]
      refine (weightedMeasure_absolutelyContinuous r).ae_eq ?_
      filter_upwards [ae_differentiableAt_of_locallyAbsolutelyContinuousOn
        (locallyAbsolutelyContinuousOn_quasiDeriv f)] with x hdf
      have hderiv : deriv (c • quasiDeriv f) x = c * deriv (quasiDeriv f) x := by
        have hfun : (c • quasiDeriv f) = fun t ↦ c * quasiDeriv f t := rfl
        rw [hfun]
        exact (hdf.hasDerivAt.const_mul c).deriv
      simp only [diffExpr, Pi.smul_apply, smul_eq_mul, hderiv]
      ring
  }

@[simp]
theorem maximalOp_domain (p q r : ℝ → ℝ) (hr_loc : LocallyIntegrable r volume)
    (hr_pos : ∀ᵐ x ∂volume, 0 < r x) :
    (maximalOp p q r hr_loc hr_pos).domain = maximalDomain p q r := rfl

/-- Membership characterization for the domain of `maximalOp`. -/
theorem mem_maximalOp_domain_iff (hr_loc : LocallyIntegrable r volume)
    (hr_pos : ∀ᵐ x ∂volume, 0 < r x) {f : WeightedL2 r} :
    f ∈ (maximalOp p q r hr_loc hr_pos).domain ↔
      ∃ f₀ u : ℝ → ℂ, (f : ℝ → ℂ) =ᵐ[weightedMeasure r] f₀ ∧ IsMaxDomainRep p q r f₀ u :=
  Iff.rfl

/-- Exact `toLp` evaluation formula for `maximalOp`. -/
theorem maximalOp_apply_eq_toLp (hr_loc : LocallyIntegrable r volume)
    (hr_pos : ∀ᵐ x ∂volume, 0 < r x) (f : (maximalOp p q r hr_loc hr_pos).domain) :
    maximalOp p q r hr_loc hr_pos f =
      (memLp_diffExpr_acRep f).toLp (diffExpr q r (acRep f) (quasiDeriv f)) := rfl

/-- Lebesgue almost-everywhere evaluation formula for `maximalOp`:
$(T_{\max} f)(x) = r(x)^{-1} (-u'(x) + q(x) f_0(x))$ almost everywhere. -/
theorem maximalOp_apply_ae (hr_loc : LocallyIntegrable r volume)
    (hr_pos : ∀ᵐ x ∂volume, 0 < r x) (f : (maximalOp p q r hr_loc hr_pos).domain) :
    ((maximalOp p q r hr_loc hr_pos f : WeightedL2 r) : ℝ → ℂ) =ᵐ[volume]
      diffExpr q r (acRep f) (quasiDeriv f) :=
  (ae_eq_weightedMeasure_iff_ae_eq_volume hr_loc hr_pos).mp
    (MemLp.coeFn_toLp (memLp_diffExpr_acRep f))

end DomainAndOperator

end MaximalOperator

/-! #### 5. Negative-Form Cone `D_-(T)` (`def:sl-max-op`) -/

section NegFormCone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The negative-form cone $D_-(T) = \{f \in D(T) : \mathrm{Re}\,\langle f, T f \rangle \le 0\}$
of a partially defined complex linear operator $T$ on a Hilbert space $H$. -/
def negFormCone (T : H →ₗ.[ℂ] H) : Set T.domain :=
  {f : T.domain | (⟪(f : H), T f⟫_ℂ).re ≤ 0}

theorem negFormCone_def (T : H →ₗ.[ℂ] H) :
    negFormCone T = {f : T.domain | (⟪(f : H), T f⟫_ℂ).re ≤ 0} := rfl

@[simp, grind =]
theorem mem_negFormCone_iff {T : H →ₗ.[ℂ] H} {f : T.domain} :
    f ∈ negFormCone T ↔ (⟪(f : H), T f⟫_ℂ).re ≤ 0 := Iff.rfl

/-- Zero always belongs to the negative-form cone `negFormCone T`. -/
theorem zero_mem_negFormCone (T : H →ₗ.[ℂ] H) : (0 : T.domain) ∈ negFormCone T := by
  simp [mem_negFormCone_iff]

/-- The negative-form cone `negFormCone T` is closed under complex scalar multiplication. -/
theorem smul_mem_negFormCone {T : H →ₗ.[ℂ] H} {f : T.domain} (c : ℂ) (hf : f ∈ negFormCone T) :
    c • f ∈ negFormCone T := by
  rw [mem_negFormCone_iff] at hf ⊢
  have hinner : ⟪((c • f : T.domain) : H), T (c • f)⟫_ℂ =
      ((‖c‖ ^ 2 : ℝ) : ℂ) * ⟪(f : H), T f⟫_ℂ := by
    rw [Submodule.coe_smul, T.map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
      Complex.conj_mul', Complex.ofReal_pow]
  rw [hinner, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hf

end NegFormCone

/-! #### 6. Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- The free 1D Laplacian triple $(p, q, r) = (1, 0, 1)$ satisfies `LimitPointHyp`. -/
theorem limitPointHyp_one_zero_one :
    LimitPointHyp (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine LimitPointHyp.mk' (locallyIntegrable_const 1) (.of_forall fun _ ↦ zero_lt_one)
    (.of_forall fun _ ↦ zero_lt_one) ⟨⊤, le_top, by simpa using memLp_top_const (1 : ℝ)⟩
    (memUnitUlocL1_const 0) ⟨0, 1, zero_lt_one, ?_⟩
  rw [essInf_ofReal_pos_iff]
  exact ⟨1, zero_lt_one, .of_forall fun _ ↦ le_rfl⟩

private lemma weightedMeasure_one : weightedMeasure (fun _ : ℝ ↦ (1 : ℝ)) = volume := by
  simp [weightedMeasure_def]

private lemma locallyAbsolutelyContinuousOn_of_continuous_hasDerivAt {f f' : ℝ → ℂ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hf' : Continuous f') :
    LocallyAbsolutelyContinuousOn f univ :=
  locallyAbsolutelyContinuousOn_iff.mpr fun a b _ _ ↦
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (continuous_iff_continuousAt.mpr fun x ↦ (hf x).continuousAt).continuousOn
      countable_empty (fun t _ ↦ hf t) (hf'.intervalIntegrable a b)

private lemma hasDerivAt_exp_neg_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2))) (-2 * x * Real.exp (-(x ^ 2))) x := by
  have hsq : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-(2 * x)) x := by
    simpa [mul_comm] using (hasDerivAt_pow 2 x).fun_neg
  have hexp := hsq.exp
  convert hexp using 1
  ring

private lemma hasDerivAt_gaussian_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((-2 * t * Real.exp (-(t ^ 2)) : ℝ) : ℂ))
      (((4 * x ^ 2 - 2) * Real.exp (-(x ^ 2)) : ℝ) : ℂ) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -2 * t * Real.exp (-(t ^ 2)))
      ((4 * x ^ 2 - 2) * Real.exp (-(x ^ 2))) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) x := by
      simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
    convert hlin.mul (hasDerivAt_exp_neg_sq x) using 1
    ring
  exact h1.ofReal_comp

/-- The Gaussian profile $f_0(x) = e^{-x^2}$ and its derivative $u(x) = -2 x e^{-x^2}$ form a
valid maximal-domain pair for the free 1D Laplacian $(p, q, r) = (1, 0, 1)$. -/
theorem isMaxDomainRep_gaussian_one_zero_one :
    IsMaxDomainRep (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ))
      (fun x : ℝ ↦ (Real.exp (-(x ^ 2)) : ℂ))
      (fun x : ℝ ↦ ((-2 * x * Real.exp (-(x ^ 2)) : ℝ) : ℂ)) := by
  let f₀ : ℝ → ℂ := fun x ↦ (Real.exp (-(x ^ 2)) : ℂ)
  let u : ℝ → ℂ := fun x ↦ ((-2 * x * Real.exp (-(x ^ 2)) : ℝ) : ℂ)
  let u' : ℝ → ℂ := fun x ↦ (((4 * x ^ 2 - 2) * Real.exp (-(x ^ 2)) : ℝ) : ℂ)
  have hf₀_deriv : ∀ x : ℝ, HasDerivAt f₀ (u x) x := fun x ↦ (hasDerivAt_exp_neg_sq x).ofReal_comp
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (u' x) x := hasDerivAt_gaussian_deriv
  have hf₀_ac : LocallyAbsolutelyContinuousOn f₀ univ :=
    locallyAbsolutelyContinuousOn_of_continuous_hasDerivAt hf₀_deriv (by fun_prop)
  have hu_ac : LocallyAbsolutelyContinuousOn u univ :=
    locallyAbsolutelyContinuousOn_of_continuous_hasDerivAt hu_deriv (by fun_prop)
  have hf₀_memLp : MemLp f₀ 2 (weightedMeasure (fun _ : ℝ ↦ (1 : ℝ))) := by
    rw [weightedMeasure_one, memLp_two_iff_integrable_sq_norm (by fun_prop)]
    have heq : (fun x : ℝ ↦ ‖f₀ x‖ ^ 2) = fun x : ℝ ↦ Real.exp (-2 * x ^ 2) := funext fun x ↦ by
      simp only [f₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        ← Real.exp_nat_mul]
      congr 1; ring
    rw [heq]
    exact integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
  have htau_eq : diffExpr (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) f₀ u =
      fun x : ℝ ↦ (((2 - 4 * x ^ 2) * Real.exp (-(x ^ 2)) : ℝ) : ℂ) := funext fun x ↦ by
    simp only [diffExpr, (hu_deriv x).deriv, u', Complex.ofReal_one, inv_one, one_mul,
      Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_neg]
    congr 1; ring
  have htau_memLp : MemLp (diffExpr (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) f₀ u) 2
      (weightedMeasure (fun _ : ℝ ↦ (1 : ℝ))) := by
    rw [weightedMeasure_one, htau_eq, memLp_two_iff_integrable_sq_norm (by fun_prop)]
    have hdom : Integrable (fun x : ℝ ↦ (4 + 16 * x ^ 4) * Real.exp (-2 * x ^ 2)) volume := by
      have h0 : Integrable (fun x : ℝ ↦ (4 : ℝ) * Real.exp (-2 * x ^ 2)) volume :=
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).const_mul 4
      have h4_raw : Integrable (fun x : ℝ ↦ x ^ (4 : ℝ) * Real.exp (-2 * x ^ 2)) volume :=
        integrable_rpow_mul_exp_neg_mul_sq (b := 2) (s := 4) (by norm_num) (by norm_num)
      have h4 : Integrable (fun x : ℝ ↦ (16 : ℝ) * (x ^ (4 : ℕ) * Real.exp (-2 * x ^ 2)))
          volume := by
        refine (h4_raw.const_mul 16).congr (.of_forall fun x ↦ ?_)
        have hx4 : x ^ (4 : ℝ) = x ^ (4 : ℕ) := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        dsimp only
        rw [hx4]
      refine (h0.add h4).congr (.of_forall fun x ↦ ?_)
      simp only [Pi.add_apply]; ring
    refine hdom.mono' (by fun_prop) (.of_forall fun x ↦ ?_)
    have hsq : ‖(((2 - 4 * x ^ 2) * Real.exp (-(x ^ 2)) : ℝ) : ℂ)‖ ^ 2 =
        (2 - 4 * x ^ 2) ^ 2 * Real.exp (-2 * x ^ 2) := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ← Real.exp_nat_mul]
      congr 2; ring
    rw [Real.norm_of_nonneg (sq_nonneg _), hsq]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    nlinarith [sq_nonneg x]
  refine ⟨hf₀_ac, hu_ac, .of_forall fun x ↦ ?_, hf₀_memLp, htau_memLp⟩
  change ((1 : ℝ) : ℂ) * deriv f₀ x = u x
  rw [Complex.ofReal_one, one_mul, (hf₀_deriv x).deriv]

/-- Explicit nonzero Gaussian element $x \mapsto e^{-x^2}$ in the domain of the free 1D Laplacian
maximal operator `maximalOp 1 0 1`. -/
noncomputable def gaussianMemMaximalOpDomain :
    (maximalOp (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ))
      limitPointHyp_one_zero_one.r_locInt limitPointHyp_one_zero_one.r_pos_ae).domain :=
  ⟨isMaxDomainRep_gaussian_one_zero_one.2.2.2.1.toLp _,
    ⟨fun x ↦ (Real.exp (-(x ^ 2)) : ℂ),
     fun x ↦ ((-2 * x * Real.exp (-(x ^ 2)) : ℝ) : ℂ),
     MemLp.coeFn_toLp isMaxDomainRep_gaussian_one_zero_one.2.2.2.1,
     isMaxDomainRep_gaussian_one_zero_one⟩⟩

/-- Non-vacuity witness: the Gaussian element `gaussianMemMaximalOpDomain` is nonzero in
$L^2(\mathbb{R})$. -/
theorem gaussianMaximalOpDomain_ne_zero :
    (gaussianMemMaximalOpDomain : WeightedL2 (fun _ : ℝ ↦ (1 : ℝ))) ≠ 0 := by
  intro h0
  have hae : (fun x : ℝ ↦ (Real.exp (-(x ^ 2)) : ℂ)) =ᵐ[volume] 0 := by
    have htoLp := MemLp.coeFn_toLp isMaxDomainRep_gaussian_one_zero_one.2.2.2.1
    have hzero : ((gaussianMemMaximalOpDomain : WeightedL2 (fun _ : ℝ ↦ (1 : ℝ))) : ℝ → ℂ)
        =ᵐ[weightedMeasure (fun _ : ℝ ↦ (1 : ℝ))] 0 := by
      rw [h0]
      exact Lp.coeFn_zero ℂ 2 (weightedMeasure (fun _ : ℝ ↦ (1 : ℝ)))
    have hcomb := htoLp.symm.trans hzero
    rwa [weightedMeasure_one] at hcomb
  have heq : (fun x : ℝ ↦ (Real.exp (-(x ^ 2)) : ℂ)) = 0 :=
    eq_of_continuous_of_ae_eq (by fun_prop) continuous_zero hae
  have hval := congrFun heq 0
  simp at hval

/-- Action of the free 1D Laplacian `maximalOp 1 0 1` on the Gaussian $f(x) = e^{-x^2}$:
$(T_{\max} f)(x) = -f''(x) = (2 - 4x^2) e^{-x^2}$ almost everywhere. -/
theorem maximalOp_gaussian_apply_ae :
    ((maximalOp (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ))
        limitPointHyp_one_zero_one.r_locInt limitPointHyp_one_zero_one.r_pos_ae
        gaussianMemMaximalOpDomain : WeightedL2 (fun _ : ℝ ↦ (1 : ℝ))) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ (((2 - 4 * x ^ 2) * Real.exp (-(x ^ 2)) : ℝ) : ℂ) := by
  have hac := acRep_eq_of_isMaxDomainRep limitPointHyp_one_zero_one.r_locInt
    limitPointHyp_one_zero_one.r_pos_ae gaussianMemMaximalOpDomain
    (MemLp.coeFn_toLp isMaxDomainRep_gaussian_one_zero_one.2.2.2.1)
    isMaxDomainRep_gaussian_one_zero_one
  have hqd := quasiDeriv_eq_of_isMaxDomainRep limitPointHyp_one_zero_one.r_locInt
    limitPointHyp_one_zero_one.r_pos_ae gaussianMemMaximalOpDomain
    (MemLp.coeFn_toLp isMaxDomainRep_gaussian_one_zero_one.2.2.2.1)
    isMaxDomainRep_gaussian_one_zero_one
  refine (maximalOp_apply_ae limitPointHyp_one_zero_one.r_locInt
    limitPointHyp_one_zero_one.r_pos_ae gaussianMemMaximalOpDomain).trans ?_
  rw [hac, hqd]
  refine .of_forall fun x ↦ ?_
  simp only [diffExpr, (hasDerivAt_gaussian_deriv x).deriv, Complex.ofReal_one, inv_one, one_mul,
    Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_neg]
  congr 1; ring

end Witnesses

end SturmLiouville

end MeasureTheory
