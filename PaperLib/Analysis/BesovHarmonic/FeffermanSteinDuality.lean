module

public import PaperLib.Analysis.BesovHarmonic.AtomicHardyBMO
public import Mathlib.Analysis.Normed.Module.Dual

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.MeasureTheory.Integral.Average

/-!
# Fefferman–Stein $H^1$–$\mathrm{BMO}$ Banach-Space Duality

This module establishes the real-variable Fefferman–Stein Banach-space duality between the atomic
Hardy Banach space `AtomicHardySpace E ℝ 2` and the quotient space `BMOQuotient E` (`BMO(E) / ℝ`)
on an arbitrary finite-dimensional real inner product space `E` equipped with Lebesgue measure,
together with completeness of `BMOQuotient E` and an explicit non-degenerate duality example on
`(ℝ, volume)`:

1. **Inner-product-space transport and universal pairing bound**: transports the John–Nirenberg
   `(1, q)`-atomic `BMO` pairing (`1 < q ≤ ∞`) from `EuclideanSpace ℝ (Fin d)` to `E`, defines
   the positive forward pairing constant `feffermanSteinUpperConst E`, and proves the universal
   bound `abs_integral_mul_le_of_memBMO_of_memAtomicHardy` via `BMO` truncation and dominated
   convergence.
2. **Forward continuous linear operator and `(1, ∞)`-atom lower bound**: extends the atomic
   pairing by density to `bmoToDualAtomicHardyCLM : BMOQuotient E →L[ℝ] StrongDual ℝ
   (AtomicHardySpace E ℝ 2)` with `‖bmoToDualAtomicHardyCLM‖ ≤ feffermanSteinUpperConst E`, and
   proves the converse lower bound `2⁻¹ * ‖q‖ ≤ ‖bmoToDualAtomicHardyCLM q‖`.
3. **Converse Riesz–gluing representation, duality isomorphism, and completeness of `BMO`**:
   constructs a representing `BMO` function for any continuous linear functional on
   `AtomicHardySpace E ℝ 2` by Riesz representation on zero-mean `L²` spaces of concentric balls
   and compatible gluing (`exists_memBMO_representing_dual_atomicHardy`), assembles the
   topological `ℝ`-linear isomorphism `bmoQuotientEquivDualAtomicHardy : BMOQuotient E ≃L[ℝ]
   StrongDual ℝ (AtomicHardySpace E ℝ 2)`, and deduces `CompleteSpace (BMOQuotient E)`.
4. **Concrete duality example on `(ℝ, volume)`**: constructs the symmetric radial `(1, ∞)`-atom
   `realRadialAtom`, computes `∫ x, Real.log |x| * realRadialAtom x = Real.log 2`, evaluates the
   Fefferman–Stein pairing on `Real.log |x|`, and proves `BMOQuotient.mk memBMO_log_abs_real ≠ 0`.

## Main declarations

* `MeasureTheory.exists_enorm_integral_mul_le_bmoSeminorm_of_innerProductSpace`,
  `MeasureTheory.feffermanSteinUpperConst`, `MeasureTheory.feffermanSteinUpperConst_pos`,
  `MeasureTheory.abs_integral_mul_le_of_memBMO_of_memAtomicHardy`.
* `MeasureTheory.bmoToDualAtomicHardyCLM`, `MeasureTheory.bmoToDualAtomicHardyCLM_mk_ofAtom`,
  `MeasureTheory.eq_bmoToDualAtomicHardyCLM_of_mk_ofAtom`,
  `MeasureTheory.norm_bmoToDualAtomicHardyCLM_apply_le`,
  `MeasureTheory.norm_bmoToDualAtomicHardyCLM_le`,
  `MeasureTheory.half_norm_le_norm_bmoToDualAtomicHardyCLM`.
* `MeasureTheory.exists_memBMO_representing_dual_atomicHardy`,
  `MeasureTheory.bmoToDualAtomicHardyCLM_surjective`,
  `MeasureTheory.bmoToDualAtomicHardyCLM_injective`,
  `MeasureTheory.bmoQuotientEquivDualAtomicHardy`,
  `MeasureTheory.bmoQuotientEquivDualAtomicHardy_apply`,
  `MeasureTheory.bmoQuotientEquivDualAtomicHardy_mk_ofAtom`,
  `MeasureTheory.norm_bmoQuotientEquivDualAtomicHardy_le`,
  `MeasureTheory.norm_bmoQuotientEquivDualAtomicHardy_symm_le`,
  `MeasureTheory.completeSpace_bmoQuotient`.
* `MeasureTheory.realRadialAtom`, `MeasureTheory.realRadialAtom_def`,
  `MeasureTheory.realRadialAtom_of_notMem`,
  `MeasureTheory.isBallHardyAtom_top_realRadialAtom`,
  `MeasureTheory.isBallHardyAtom_realRadialAtom`,
  `MeasureTheory.integral_log_abs_mul_realRadialAtom`,
  `MeasureTheory.bmoQuotientEquivDualAtomicHardy_log_abs_realRadialAtom`,
  `MeasureTheory.mk_memBMO_log_abs_real_ne_zero`.
-/

public section

open Filter Finset Metric MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace MeasureTheory

/-! ### 1. Inner-Product-Space Transport and Universal Pairing Bound -/

section LinearIsometryTransport

private lemma abs_clamp_le_min {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    |max (-M) (min M x)| ≤ M ∧ |max (-M) (min M x)| ≤ |x| := by
  constructor
  · rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · rcases le_total x (-M) with h1 | h1
    · have : max (-M) (min M x) = -M := by
        rw [min_eq_right (by linarith), max_eq_left h1]
      rw [this, abs_neg, abs_of_nonneg hM, abs_of_nonpos (by linarith)]; linarith
    · rcases le_total x M with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1]
      · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonneg hM,
          abs_of_nonneg (hM.trans h2)]
        exact h2

private lemma preimage_ball_of_isometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (c : Y) (r : ℝ) : e ⁻¹' ball c r = ball (e.symm c) r := by
  ext x
  simp only [Set.mem_preimage, mem_ball]
  rw [← e.dist_eq x (e.symm c), e.apply_symm_apply]

private lemma bmoSeminorm_comp_linearIsometryEquiv {E E' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] (e : E ≃ₗᵢ[ℝ] E') (b : E' → ℝ) :
    TauCeti.bmoSeminorm (b ∘ e) (volume : Measure E) =
      TauCeti.bmoSeminorm b (volume : Measure E') := by
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have hemb : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
  have hpre : ∀ (c : E') (r : ℝ), e ⁻¹' ball c r = ball (e.symm c) r :=
    preimage_ball_of_isometry e.toIsometryEquiv
  have hosc : ∀ (c : E') (r : ℝ),
      ⨍⁻ x in ball (e.symm c) r, ‖(b ∘ e) x - ⨍ y in ball (e.symm c) r, (b ∘ e) y‖ₑ =
        ⨍⁻ x in ball c r, ‖b x - ⨍ y in ball c r, b y‖ₑ := fun c r ↦ by
    have hvol : (volume : Measure E) (ball (e.symm c) r) = (volume : Measure E') (ball c r) := by
      rw [← hpre c r, hmp.measure_preimage measurableSet_ball.nullMeasurableSet]
    have havg : (⨍ y in ball (e.symm c) r, (b ∘ e) y) = ⨍ y in ball c r, b y := by
      simp only [setAverage_eq, measureReal_def, hvol]
      congr 1
      rw [← hpre c r]
      exact hmp.setIntegral_preimage_emb hemb b (ball c r)
    rw [havg, setLAverage_eq, setLAverage_eq, hvol]
    congr 1
    rw [← hpre c r]
    exact hmp.setLIntegral_comp_preimage_emb hemb
      (fun z ↦ ‖b z - ⨍ y in ball c r, b y‖ₑ) (ball c r)
  refine le_antisymm (TauCeti.bmoSeminorm_le fun c r ↦ ?_) (TauCeti.bmoSeminorm_le fun c r ↦ ?_)
  · have := hosc (e c) r
    rw [e.symm_apply_apply] at this
    rw [this]
    exact TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm b volume (e c) r
  · rw [← hosc c r]
    exact TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm (b ∘ e) volume (e.symm c) r

private lemma memBMO_comp_linearIsometryEquiv {E E' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] (e : E ≃ₗᵢ[ℝ] E') {b : E' → ℝ}
    (hb : TauCeti.MemBMO b (volume : Measure E')) :
    TauCeti.MemBMO (b ∘ e) (volume : Measure E) := by
  rw [TauCeti.memBMO_iff]
  refine ⟨fun x ↦ ?_, by
    rw [bmoSeminorm_comp_linearIsometryEquiv e b]
    exact hb.bmoSeminorm_lt_top⟩
  obtain ⟨s, hs, hint⟩ := hb.locallyIntegrable (e x)
  refine ⟨e ⁻¹' s, e.continuous.continuousAt hs, ?_⟩
  exact (e.measurePreserving.integrableOn_comp_preimage e.toMeasurableEquiv.measurableEmbedding).2
    hint

private lemma isBallHardyAtom_comp_linearIsometryEquiv {E E' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] (e : E ≃ₗᵢ[ℝ] E') {q : ℝ≥0∞} {a : E' → ℝ}
    (ha : IsBallHardyAtom (volume : Measure E') q a) :
    IsBallHardyAtom (volume : Measure E) q (a ∘ e) := by
  obtain ⟨hint, c, r, hr, hB0, hBtop, hsupp, hmean, hnorm⟩ := ha
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have hemb : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
  have hpre : e ⁻¹' ball c r = ball (e.symm c) r :=
    preimage_ball_of_isometry e.toIsometryEquiv c r
  have hvol : (volume : Measure E) (ball (e.symm c) r) = (volume : Measure E') (ball c r) := by
    rw [← hpre, hmp.measure_preimage measurableSet_ball.nullMeasurableSet]
  refine ⟨(hmp.integrable_comp_emb hemb).2 hint, e.symm c, r, hr, hvol ▸ hB0, hvol ▸ hBtop,
    fun x hx ↦ hsupp (e x) (by rwa [← Set.mem_preimage, hpre]),
    (hmp.integral_comp hemb a).trans hmean, ?_⟩
  rw [eLpNorm_comp_measurePreserving hint.1 hmp, hvol]
  exact hnorm

/-- John–Nirenberg `(1, q)`-atomic `BMO` pairing (`1 < q ≤ ∞`) on an arbitrary finite-dimensional
real inner product space `E` with Lebesgue measure. -/
theorem exists_enorm_integral_mul_le_bmoSeminorm_of_innerProductSpace (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {q : ℝ≥0∞} (hq : 1 < q) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {b a : E → ℝ}, TauCeti.MemBMO b (volume : Measure E) →
      IsBallHardyAtom (volume : Measure E) q a →
      Integrable (fun x ↦ b x * a x) (volume : Measure E) ∧
        ‖∫ x, b x * a x‖ₑ ≤ C * TauCeti.bmoSeminorm b (volume : Measure E) := by
  obtain ⟨C, hCpos, hC⟩ :=
    exists_enorm_integral_mul_le_bmoSeminorm_of_isBallHardyAtom (Fin (Module.finrank ℝ E)) hq
  refine ⟨C, hCpos, fun {b a} hb ha ↦ ?_⟩
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr
  have hmp : MeasurePreserving e.symm volume volume := e.symm.measurePreserving
  have hemb : MeasurableEmbedding e.symm := e.symm.toMeasurableEquiv.measurableEmbedding
  have hb' : TauCeti.MemBMO (b ∘ e.symm) volume := memBMO_comp_linearIsometryEquiv e.symm hb
  have ha' : IsBallHardyAtom volume q (a ∘ e.symm) :=
    isBallHardyAtom_comp_linearIsometryEquiv e.symm ha
  obtain ⟨hint', hbound'⟩ := hC hb' ha'
  have hint : Integrable (fun x ↦ b x * a x) volume :=
    (hmp.integrable_comp_emb hemb (g := fun x ↦ b x * a x)).1 hint'
  have heq_int : (∫ y, (b ∘ e.symm) y * (a ∘ e.symm) y) = ∫ x, b x * a x :=
    hmp.integral_comp hemb (fun x ↦ b x * a x)
  rw [heq_int, bmoSeminorm_comp_linearIsometryEquiv e.symm b] at hbound'
  exact ⟨hint, hbound'⟩

/-- Positive constant `C_E > 0` (twice the John–Nirenberg `(1, 2)`-atomic constant) for the
forward Fefferman–Stein pairing bound on `E`. -/
noncomputable def feffermanSteinUpperConst (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ :=
  2 * ((exists_enorm_integral_mul_le_bmoSeminorm_of_innerProductSpace E
    (by norm_num : (1 : ℝ≥0∞) < 2)).choose : ℝ)

/-- Strict positivity `0 < feffermanSteinUpperConst E`. -/
theorem feffermanSteinUpperConst_pos (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    0 < feffermanSteinUpperConst E := by
  have hpos := (exists_enorm_integral_mul_le_bmoSeminorm_of_innerProductSpace E
    (by norm_num : (1 : ℝ≥0∞) < 2)).choose_spec.1
  change 0 < 2 * (_ : ℝ)
  exact mul_pos two_pos (NNReal.coe_pos.2 hpos)

end LinearIsometryTransport

/-! ### 2. Forward Bounded Pairing Operator and `(1, ∞)`-Atom Lower Bound -/

section ForwardPairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma atom_pairing_const_spec {b a : E → ℝ} (hb : TauCeti.MemBMO b (volume : Measure E))
    (ha : IsBallHardyAtom (volume : Measure E) 2 a) :
    Integrable (fun x ↦ b x * a x) volume ∧
      ‖∫ x, b x * a x‖ₑ ≤
        ((exists_enorm_integral_mul_le_bmoSeminorm_of_innerProductSpace E
          (by norm_num : (1 : ℝ≥0∞) < 2)).choose : ℝ≥0∞) * TauCeti.bmoSeminorm b volume :=
  (exists_enorm_integral_mul_le_bmoSeminorm_of_innerProductSpace E
    (by norm_num : (1 : ℝ≥0∞) < 2)).choose_spec.2 hb ha

/-- Universal Fefferman–Stein pairing bound by truncation and dominated convergence: for every
`BMO` function `b` on `E` and every `f` satisfying `MemAtomicHardy volume 2 f` such that `b * f`
is integrable, `|∫ b * f| ≤ feffermanSteinUpperConst E * ‖b‖_{BMO} * ‖f‖_{H^{1, 2}_at}`. -/
theorem abs_integral_mul_le_of_memBMO_of_memAtomicHardy {b f : E → ℝ}
    (hb : TauCeti.MemBMO b (volume : Measure E))
    (hf : MemAtomicHardy (volume : Measure E) 2 f)
    (hbf : Integrable (fun x ↦ b x * f x) (volume : Measure E)) :
    |∫ x, b x * f x| ≤
      feffermanSteinUpperConst E * (TauCeti.bmoSeminorm b (volume : Measure E)).toReal *
        (eAtomicHardyNorm (volume : Measure E) 2 f).toReal := by
  set C₀ : ℝ≥0 := (exists_enorm_integral_mul_le_bmoSeminorm_of_innerProductSpace E
    (by norm_num : (1 : ℝ≥0∞) < 2)).choose
  have hC_eq : feffermanSteinUpperConst E = 2 * (C₀ : ℝ) := rfl
  let bM : ℕ → E → ℝ := fun M x ↦ max (-(M : ℝ)) (min (M : ℝ) (b x))
  have hbM_meas : ∀ M : ℕ, AEStronglyMeasurable (bM M) volume := fun M ↦
    (continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
      hb.locallyIntegrable.aestronglyMeasurable
  have hbM_bound : ∀ M : ℕ, |∫ x, bM M x * f x| ≤
      feffermanSteinUpperConst E * (TauCeti.bmoSeminorm b volume).toReal *
        (eAtomicHardyNorm volume 2 f).toReal := fun M ↦ by
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hbM_top : MemLp (bM M) ∞ volume :=
      memLp_top_of_bound (hbM_meas M) M
        (.of_forall fun x ↦ by
          simpa only [Real.norm_eq_abs] using (abs_clamp_le_min hM0 (b x)).1)
    have hbM_bmo : TauCeti.MemBMO (bM M) volume := hbM_top.memBMO
    have hbM_sem : TauCeti.bmoSeminorm (bM M) volume ≤ 2 * TauCeti.bmoSeminorm b volume :=
      bmoSeminorm_clamp_le hb.locallyIntegrable hM0
    have hdec_bd : ∀ {lam : ℕ → ℝ} {a : ℕ → E → ℝ},
        IsAtomicHardyDecomp volume 2 f lam a →
        ‖∫ x, bM M x * f x‖ₑ ≤ (2 * (C₀ : ℝ≥0∞) * TauCeti.bmoSeminorm b volume) *
          ∑' k, ‖lam k‖ₑ := fun {lam a} hdec ↦ by
      let g : ℕ → E → ℝ := fun k x ↦ bM M x * (lam k * a k x)
      have hg_int : ∀ k, Integrable (g k) volume := fun k ↦
        hbM_top.integrable_mul
          (memLp_one_iff_integrable.2 ((hdec.2.1 k).integrable.const_mul (lam k)))
      have hg_norm : ∀ k, ∫ x, ‖g k x‖ ≤ (M : ℝ) * |lam k| := fun k ↦ by
        have h1 : ∀ x, ‖g k x‖ ≤ (M : ℝ) * (|lam k| * ‖a k x‖) := fun x ↦ by
          simp only [g, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_clamp_le_min hM0 (b x)).1 (by positivity)
        calc ∫ x, ‖g k x‖
            ≤ ∫ x, (M : ℝ) * (|lam k| * ‖a k x‖) :=
              integral_mono (hg_int k).norm
                (((hdec.2.1 k).integrable.norm.const_mul |lam k|).const_mul M) h1
          _ = (M : ℝ) * (|lam k| * ∫ x, ‖a k x‖) := by
              rw [integral_const_mul, integral_const_mul]
          _ ≤ (M : ℝ) * (|lam k| * 1) := by
              have hint_le : ∫ x, ‖a k x‖ ≤ 1 := by
                rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ENNReal.ofReal_one,
                  ofReal_integral_norm_eq_lintegral_eNorm (hdec.2.1 k).integrable,
                  ← eLpNorm_one_eq_lintegral_eNorm (hdec.2.1 k).integrable.1]
                exact (hdec.2.1 k).eLpNorm_one_le (by norm_num)
              gcongr
          _ = (M : ℝ) * |lam k| := by rw [mul_one]
      have hg_sum : Summable fun k ↦ ∫ x, ‖g k x‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hg_norm
          (hdec.1.mul_left (M : ℝ))
      have hbf_ae : (fun x ↦ bM M x * f x) =ᵐ[volume] fun x ↦ ∑' k, g k x := by
        filter_upwards [hdec.2.2] with x hfx
        simp only [hfx, smul_eq_mul, g, tsum_mul_left]
      have hint_eq : ∫ x, bM M x * f x = ∑' k, lam k * ∫ x, bM M x * a k x := by
        rw [integral_congr_ae hbf_ae, ← integral_tsum_of_summable_integral_norm hg_int hg_sum]
        exact tsum_congr fun k ↦ by
          rw [show (fun x ↦ g k x) = fun x ↦ lam k * (bM M x * a k x) by ext x; simp [g]; ring,
            integral_const_mul]
      rw [hint_eq]
      calc ‖∑' k, lam k * ∫ x, bM M x * a k x‖ₑ
          ≤ ∑' k, ‖lam k * ∫ x, bM M x * a k x‖ₑ := eNorm_tsum_le_tsum_eNorm
        _ = ∑' k, ‖lam k‖ₑ * ‖∫ x, bM M x * a k x‖ₑ := by simp_rw [eNorm_mul]
        _ ≤ ∑' k, ‖lam k‖ₑ * ((C₀ : ℝ≥0∞) * TauCeti.bmoSeminorm (bM M) volume) :=
            _root_.tsum_le_tsum fun k ↦ mul_le_mul_right
              (atom_pairing_const_spec hbM_bmo (hdec.2.1 k)).2 _
        _ ≤ ∑' k, ‖lam k‖ₑ * (2 * (C₀ : ℝ≥0∞) * TauCeti.bmoSeminorm b volume) :=
            _root_.tsum_le_tsum fun k ↦ by
              have h1 : (C₀ : ℝ≥0∞) * TauCeti.bmoSeminorm (bM M) volume ≤
                  2 * (C₀ : ℝ≥0∞) * TauCeti.bmoSeminorm b volume := by
                calc (C₀ : ℝ≥0∞) * TauCeti.bmoSeminorm (bM M) volume
                    ≤ (C₀ : ℝ≥0∞) * (2 * TauCeti.bmoSeminorm b volume) := by gcongr
                  _ = 2 * (C₀ : ℝ≥0∞) * TauCeti.bmoSeminorm b volume := by ring
              exact mul_le_mul_right h1 _
        _ = (2 * (C₀ : ℝ≥0∞) * TauCeti.bmoSeminorm b volume) * ∑' k, ‖lam k‖ₑ := by
            rw [ENNReal.tsum_mul_right, mul_comm]
    set K : ℝ≥0∞ := 2 * (C₀ : ℝ≥0∞) * TauCeti.bmoSeminorm b volume
    have hK_ne_top : K ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)
        hb.bmoSeminorm_ne_top
    have hen_le : ‖∫ x, bM M x * f x‖ₑ ≤ K * eAtomicHardyNorm volume 2 f := by
      rcases eq_or_ne K 0 with hK0 | hK0
      · obtain ⟨_, _, hdec⟩ := hf; simpa [hK0] using hdec_bd hdec
      · rw [eAtomicHardyNorm_def, mul_comm,
          ← ENNReal.div_le_iff_le_mul (.inl hK0) (.inl hK_ne_top)]
        refine le_sInf fun S ⟨_, _, hdec, hS⟩ ↦ ?_
        rw [ENNReal.div_le_iff_le_mul (.inl hK0) (.inl hK_ne_top), mul_comm, hS]
        exact hdec_bd hdec
    have hf_ne_top : eAtomicHardyNorm volume 2 f ≠ ∞ :=
      (eAtomicHardyNorm_lt_top_iff_memAtomicHardy.2 hf).ne
    have hRHS_ne_top : K * eAtomicHardyNorm volume 2 f ≠ ∞ :=
      ENNReal.mul_ne_top hK_ne_top hf_ne_top
    have htoReal := ENNReal.toReal_mono hRHS_ne_top hen_le
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at htoReal
    simpa only [K, hC_eq, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.coe_toReal] using
      htoReal
  have htend : Tendsto (fun M : ℕ ↦ ∫ x, bM M x * f x) atTop (𝓝 (∫ x, b x * f x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖b x * f x‖)
      (fun M ↦ (hbM_meas M).mul (hf.integrable (by norm_num)).1) hbf.norm
      (fun M ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (abs_clamp_le_min (Nat.cast_nonneg M) (b x)).2 (abs_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (⌈|b x|⌉₊)] with M hM
      have hMx : |b x| ≤ M := (Nat.le_ceil |b x|).trans (Nat.cast_le.2 hM)
      have h1 : -(M : ℝ) ≤ b x := by linarith [(abs_le.1 hMx).1]
      have h2 : b x ≤ (M : ℝ) := (abs_le.1 hMx).2
      simp [bM, min_eq_right h2, max_eq_right h1]
  exact le_of_tendsto (continuous_abs.tendsto _ |>.comp htend) (.of_forall hbM_bound)

private lemma integrable_mul_of_mem_atomSpan {b : E → ℝ} (hb : TauCeti.MemBMO b volume)
    {u : AtomicHardySpace E ℝ 2} (hu : u ∈ AtomicHardySpace.atomSpan E ℝ 2) :
    Integrable (fun x ↦ b x * (u.toLp : E → ℝ) x) volume := by
  rw [AtomicHardySpace.atomSpan_def] at hu
  induction hu using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    refine (atom_pairing_const_spec hb ha).1.congr ?_
    filter_upwards [AtomicHardySpace.coeFn_ofAtom ha] with x hx
    rw [hx]
  | zero =>
    refine (integrable_zero E ℝ volume).congr ?_
    filter_upwards [Lp.coeFn_zero ℝ 1 (volume : Measure E)] with x hx
    rw [AtomicHardySpace.toLp_zero, hx, Pi.zero_apply, mul_zero]
  | add u₁ u₂ _ _ ih₁ ih₂ =>
    refine (ih₁.add ih₂).congr ?_
    filter_upwards [Lp.coeFn_add u₁.toLp u₂.toLp] with x hx
    simp only [AtomicHardySpace.toLp_add, Pi.add_apply] at hx ⊢
    rw [hx, mul_add]
  | smul c u _ ih =>
    refine (ih.const_mul c).congr ?_
    filter_upwards [Lp.coeFn_smul c u.toLp] with x hx
    simp only [AtomicHardySpace.toLp_smul, Pi.smul_apply, smul_eq_mul] at hx ⊢
    rw [hx]; ring

private noncomputable def bmoAtomSpanLM {b : E → ℝ} (hb : TauCeti.MemBMO b volume) :
    AtomicHardySpace.atomSpan E ℝ 2 →ₗ[ℝ] ℝ where
  toFun u := ∫ x, b x * (u.1.toLp : E → ℝ) x
  map_add' u v := by
    have hu := integrable_mul_of_mem_atomSpan hb u.2
    have hv := integrable_mul_of_mem_atomSpan hb v.2
    have hae : (fun x ↦ b x * ((u.1 + v.1).toLp : E → ℝ) x) =ᵐ[volume]
        fun x ↦ b x * (u.1.toLp : E → ℝ) x + b x * (v.1.toLp : E → ℝ) x := by
      filter_upwards [Lp.coeFn_add u.1.toLp v.1.toLp] with x hx
      simp only [AtomicHardySpace.toLp_add, Pi.add_apply] at hx ⊢
      rw [hx, mul_add]
    exact (integral_congr_ae hae).trans (integral_add hu hv)
  map_smul' c u := by
    have hae : (fun x ↦ b x * ((c • u.1).toLp : E → ℝ) x) =ᵐ[volume]
        fun x ↦ c * (b x * (u.1.toLp : E → ℝ) x) := by
      filter_upwards [Lp.coeFn_smul c u.1.toLp] with x hx
      simp only [AtomicHardySpace.toLp_smul, Pi.smul_apply, smul_eq_mul] at hx ⊢
      rw [hx]; ring
    simp only [RingHom.id_apply, smul_eq_mul]
    exact (integral_congr_ae hae).trans (integral_const_mul c _)

private lemma norm_bmoAtomSpanLM_le {b : E → ℝ} (hb : TauCeti.MemBMO b volume)
    (u : AtomicHardySpace.atomSpan E ℝ 2) :
    ‖bmoAtomSpanLM hb u‖ ≤
      (feffermanSteinUpperConst E * (TauCeti.bmoSeminorm b volume).toReal) * ‖u.1‖ := by
  simpa only [bmoAtomSpanLM, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs,
    AtomicHardySpace.norm_def] using
    abs_integral_mul_le_of_memBMO_of_memAtomicHardy hb u.1.mem
      (integrable_mul_of_mem_atomSpan hb u.2)

private noncomputable def bmoFunctional {b : E → ℝ} (hb : TauCeti.MemBMO b volume) :
    StrongDual ℝ (AtomicHardySpace E ℝ 2) :=
  (bmoAtomSpanLM hb).extendOfNorm (AtomicHardySpace.atomSpan E ℝ 2).subtype

private lemma denseRange_atomSpan_subtype :
    DenseRange (AtomicHardySpace.atomSpan E ℝ 2).subtype := by
  simpa [DenseRange, Submodule.coe_subtype, Subtype.range_coe_subtype] using
    (AtomicHardySpace.dense_span_atoms (E := E) (F := ℝ) (q := 2))

private lemma bmoFunctional_ofAtom {b : E → ℝ} (hb : TauCeti.MemBMO b volume) {a : E → ℝ}
    (ha : IsBallHardyAtom (volume : Measure E) 2 a) :
    bmoFunctional hb (AtomicHardySpace.ofAtom ha) = ∫ x, b x * a x := by
  let u : AtomicHardySpace.atomSpan E ℝ 2 :=
    ⟨AtomicHardySpace.ofAtom ha, AtomicHardySpace.ofAtom_mem_atomSpan ha⟩
  have h1 := LinearMap.extendOfNorm_eq denseRange_atomSpan_subtype
    ⟨_, norm_bmoAtomSpanLM_le hb⟩ u
  change bmoFunctional hb (AtomicHardySpace.ofAtom ha) =
    ∫ x, b x * ((AtomicHardySpace.ofAtom ha).toLp : E → ℝ) x at h1
  rw [h1]
  refine integral_congr_ae ?_
  filter_upwards [AtomicHardySpace.coeFn_ofAtom ha] with x hx
  rw [hx]

private lemma norm_bmoFunctional_le {b : E → ℝ} (hb : TauCeti.MemBMO b volume) :
    ‖bmoFunctional hb‖ ≤ feffermanSteinUpperConst E * (TauCeti.bmoSeminorm b volume).toReal := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (feffermanSteinUpperConst_pos E).le ENNReal.toReal_nonneg) fun f ↦ ?_
  exact LinearMap.norm_extendOfNorm_apply_le denseRange_atomSpan_subtype
    (feffermanSteinUpperConst E * (TauCeti.bmoSeminorm b volume).toReal)
    (norm_bmoAtomSpanLM_le hb) f

private noncomputable def bmoSubmoduleToDualLM :
    bmoSubmodule E →ₗ[ℝ] StrongDual ℝ (AtomicHardySpace E ℝ 2) where
  toFun f := bmoFunctional (mem_bmoSubmodule_iff.1 f.2)
  map_add' f g := by
    refine AtomicHardySpace.ext_of_ofAtom fun {a} ha ↦ ?_
    simp only [add_apply, bmoFunctional_ofAtom]
    have h1 := (atom_pairing_const_spec (mem_bmoSubmodule_iff.1 f.2) ha).1
    have h2 := (atom_pairing_const_spec (mem_bmoSubmodule_iff.1 g.2) ha).1
    simpa [Pi.add_apply, add_mul] using integral_add h1 h2
  map_smul' c f := by
    refine AtomicHardySpace.ext_of_ofAtom fun {a} ha ↦ ?_
    simp only [RingHom.id_apply, smul_apply, smul_eq_mul, bmoFunctional_ofAtom]
    simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using
      integral_const_mul c (fun x ↦ f.1 x * a x)

private lemma bmoConstSubmodule_le_ker_bmoSubmoduleToDualLM :
    bmoConstSubmodule E ≤ LinearMap.ker (bmoSubmoduleToDualLM (E := E)) := fun f hf ↦ by
  rw [LinearMap.mem_ker]
  have hle := norm_bmoFunctional_le (mem_bmoSubmodule_iff.1 f.2)
  rw [mem_bmoConstSubmodule_iff.1 hf, ENNReal.toReal_zero, mul_zero] at hle
  exact norm_le_zero_iff.1 hle

private noncomputable def bmoQuotientToDualLM :
    BMOQuotient E →ₗ[ℝ] StrongDual ℝ (AtomicHardySpace E ℝ 2) where
  toFun q := (bmoConstSubmodule E).liftQ bmoSubmoduleToDualLM
    bmoConstSubmodule_le_ker_bmoSubmoduleToDualLM q.toQuot
  map_add' p q := by rw [BMOQuotient.toQuot_add, map_add]
  map_smul' c p := by rw [BMOQuotient.toQuot_smul, map_smul, RingHom.id_apply]

private lemma bmoQuotientToDualLM_mk {b : E → ℝ} (hb : TauCeti.MemBMO b volume) :
    bmoQuotientToDualLM (BMOQuotient.mk hb) = bmoFunctional hb := by
  change (bmoConstSubmodule E).liftQ bmoSubmoduleToDualLM
    bmoConstSubmodule_le_ker_bmoSubmoduleToDualLM (BMOQuotient.mk hb).toQuot = _
  rw [BMOQuotient.toQuot_mk, Submodule.liftQ_apply]
  rfl

/-- The Fefferman–Stein continuous `ℝ`-linear map
`BMOQuotient E →L[ℝ] StrongDual ℝ (AtomicHardySpace E ℝ 2)`, acting on `(1, 2)`-atoms by
`b ↦ (a ↦ ∫ x, b x * a x)`. -/
noncomputable def bmoToDualAtomicHardyCLM :
    BMOQuotient E →L[ℝ] StrongDual ℝ (AtomicHardySpace E ℝ 2) :=
  bmoQuotientToDualLM.mkContinuous (feffermanSteinUpperConst E) fun q ↦ by
    induction q using BMOQuotient.induction_on with
    | h hb =>
      rw [bmoQuotientToDualLM_mk hb, BMOQuotient.norm_mk]
      exact norm_bmoFunctional_le hb

/-- Action of `bmoToDualAtomicHardyCLM` on any BMO class and any `(1, 2)`-atom. -/
theorem bmoToDualAtomicHardyCLM_mk_ofAtom {b a : E → ℝ}
    (hb : TauCeti.MemBMO b (volume : Measure E))
    (ha : IsBallHardyAtom (volume : Measure E) 2 a) :
    bmoToDualAtomicHardyCLM (BMOQuotient.mk hb) (AtomicHardySpace.ofAtom ha) =
      ∫ x, b x * a x := by
  change bmoQuotientToDualLM (BMOQuotient.mk hb) (AtomicHardySpace.ofAtom ha) = _
  rw [bmoQuotientToDualLM_mk hb]
  exact bmoFunctional_ofAtom hb ha

/-- Uniqueness of `bmoToDualAtomicHardyCLM`: any continuous `ℝ`-linear operator
`BMOQuotient E →L[ℝ] StrongDual ℝ (AtomicHardySpace E ℝ 2)` matching `∫ x, b x * a x` on every
BMO class and every `(1, 2)`-atom equals `bmoToDualAtomicHardyCLM`. -/
theorem eq_bmoToDualAtomicHardyCLM_of_mk_ofAtom
    {Φ : BMOQuotient E →L[ℝ] StrongDual ℝ (AtomicHardySpace E ℝ 2)}
    (hΦ : ∀ {b a : E → ℝ} (hb : TauCeti.MemBMO b (volume : Measure E))
      (ha : IsBallHardyAtom (volume : Measure E) 2 a),
      Φ (BMOQuotient.mk hb) (AtomicHardySpace.ofAtom ha) = ∫ x, b x * a x) :
    Φ = bmoToDualAtomicHardyCLM := by
  ext1 q
  induction q using BMOQuotient.induction_on with
  | h hb =>
    refine AtomicHardySpace.ext_of_ofAtom fun {a} ha ↦ ?_
    rw [hΦ hb ha, bmoToDualAtomicHardyCLM_mk_ofAtom hb ha]

/-- Upper operator norm bound on `bmoToDualAtomicHardyCLM q`. -/
theorem norm_bmoToDualAtomicHardyCLM_apply_le (q : BMOQuotient E) :
    ‖bmoToDualAtomicHardyCLM q‖ ≤ feffermanSteinUpperConst E * ‖q‖ := by
  induction q using BMOQuotient.induction_on with
  | h hb =>
    change ‖bmoQuotientToDualLM (BMOQuotient.mk hb)‖ ≤ _
    rw [bmoQuotientToDualLM_mk hb, BMOQuotient.norm_mk]
    exact norm_bmoFunctional_le hb

/-- Operator norm bound `‖bmoToDualAtomicHardyCLM‖ ≤ feffermanSteinUpperConst E`. -/
theorem norm_bmoToDualAtomicHardyCLM_le :
    ‖(bmoToDualAtomicHardyCLM (E := E))‖ ≤ feffermanSteinUpperConst E :=
  ContinuousLinearMap.opNorm_le_bound _ (feffermanSteinUpperConst_pos E).le
    norm_bmoToDualAtomicHardyCLM_apply_le

/-- Converse lower bound `(1 / 2) * ‖q‖ ≤ ‖bmoToDualAtomicHardyCLM q‖` via `(1, ∞)`-atom
testing. -/
theorem half_norm_le_norm_bmoToDualAtomicHardyCLM (q : BMOQuotient E) :
    (2 : ℝ)⁻¹ * ‖q‖ ≤ ‖bmoToDualAtomicHardyCLM q‖ := by
  induction q using BMOQuotient.induction_on with
  | @h b hb =>
    rw [BMOQuotient.norm_mk]
    have hb_on : ∀ (c : E) {r : ℝ}, 0 < r → (volume : Measure E) (ball c r) < ∞ →
        IntegrableOn b (ball c r) volume := fun c {r} _ _ ↦
      (hb.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall c r)).mono_set
        ball_subset_closedBall
    have hsup : sSup {S : ℝ≥0∞ | ∃ a : E → ℝ, IsBallHardyAtom (volume : Measure E) ∞ a ∧
        S = ‖∫ x, b x * a x‖ₑ} ≤ ‖bmoToDualAtomicHardyCLM (BMOQuotient.mk hb)‖ₑ := by
      refine sSup_le fun _ ⟨a, ha_top, hS⟩ ↦ ?_
      have ha2 : IsBallHardyAtom (volume : Measure E) 2 a :=
        ha_top.mono_exponent (by norm_num) le_top
      rw [hS, ← bmoToDualAtomicHardyCLM_mk_ofAtom hb ha2]
      have h1 : ‖bmoToDualAtomicHardyCLM (BMOQuotient.mk hb) (AtomicHardySpace.ofAtom ha2)‖ ≤
          ‖bmoToDualAtomicHardyCLM (BMOQuotient.mk hb)‖ * 1 :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (AtomicHardySpace.norm_ofAtom_le_one ha2) (norm_nonneg _))
      rw [mul_one] at h1
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal h1
    have hle := (two_inv_mul_bmoSeminorm_le_sSup_hardyAtom_pairing hb_on).trans hsup
    have htoReal := ENNReal.toReal_mono eNorm_ne_top hle
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] using htoReal

end ForwardPairing

/-! ### 3. Converse Riesz–Gluing Representation, Isomorphism, and Completeness -/

section ConverseDuality

private abbrev dualBall (E : Type*) [NormedAddCommGroup E] (m : ℕ) : Set E :=
  ball (0 : E) ((m : ℝ) + 1)

section ConcentricBallRiesz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
private noncomputable abbrev dualBallMeasure (m : ℕ) : Measure E :=
  (volume : Measure E).restrict (dualBall E m)

private lemma isFiniteMeasure_dualBall (m : ℕ) : IsFiniteMeasure (dualBallMeasure E m) :=
  isFiniteMeasure_restrict.2 measure_ball_lt_top.ne

variable (E) in
private noncomputable def oneBallLp (m : ℕ) : Lp ℝ 2 (dualBallMeasure E m) :=
  have : IsFiniteMeasure (dualBallMeasure E m) := isFiniteMeasure_dualBall m
  (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))

private lemma inner_oneBallLp (m : ℕ) (g : Lp ℝ 2 (dualBallMeasure E m)) :
    ⟪oneBallLp E m, g⟫_ℝ = ∫ x in dualBall E m, (g : E → ℝ) x := by
  have : IsFiniteMeasure (dualBallMeasure E m) := isFiniteMeasure_dualBall m
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_const (μ := dualBallMeasure E m) (p := 2) (1 : ℝ))]
    with x hx
  simp only [RCLike.inner_apply, RCLike.conj_to_real, oneBallLp, hx, mul_one]

variable (E) in
private noncomputable def l2ZeroMean (m : ℕ) :
    Submodule ℝ (Lp ℝ 2 (dualBallMeasure E m)) :=
  (Submodule.span ℝ {oneBallLp E m})ᗮ

private lemma mem_l2ZeroMean_iff (m : ℕ) (g : Lp ℝ 2 (dualBallMeasure E m)) :
    g ∈ l2ZeroMean E m ↔ ∫ x in dualBall E m, (g : E → ℝ) x = 0 := by
  rw [l2ZeroMean, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_oneBallLp]

private lemma ae_eq_const_of_orthogonal_l2ZeroMean (m : ℕ) (h : Lp ℝ 2 (dualBallMeasure E m))
    (horth : ∀ g ∈ l2ZeroMean E m, ⟪h, g⟫_ℝ = 0) :
    ∃ c : ℝ, (h : E → ℝ) =ᵐ[dualBallMeasure E m] fun _ ↦ c := by
  have : IsFiniteMeasure (dualBallMeasure E m) := isFiniteMeasure_dualBall m
  have hBm_pos : 0 < (volume : Measure E).real (dualBall E m) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 (by positivity)).ne' measure_ball_lt_top.ne
  let c : ℝ := ⨍ x in dualBall E m, (h : E → ℝ) x
  let g : Lp ℝ 2 (dualBallMeasure E m) := h - c • oneBallLp E m
  have hg_zero : g ∈ l2ZeroMean E m := by
    rw [mem_l2ZeroMean_iff, ← inner_oneBallLp]
    have hnorm1 :
        ⟪oneBallLp E m, oneBallLp E m⟫_ℝ = (volume : Measure E).real (dualBall E m) := by
      rw [inner_oneBallLp]
      have hae : (oneBallLp E m : E → ℝ) =ᵐ[dualBallMeasure E m] fun _ ↦ (1 : ℝ) :=
        MemLp.coeFn_toLp (memLp_const (μ := dualBallMeasure E m) (p := 2) (1 : ℝ))
      rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one]
    rw [inner_sub_right, inner_smul_right, inner_oneBallLp, hnorm1]
    simp only [c, setAverage_eq, smul_eq_mul]
    rw [mul_comm ((volume : Measure E).real (dualBall E m))⁻¹, mul_assoc,
      inv_mul_cancel₀ hBm_pos.ne', mul_one, sub_self]
  have hgg : ⟪g, g⟫_ℝ = 0 := by
    have h1 : ⟪h, g⟫_ℝ = 0 := horth g hg_zero
    have h2 : ⟪oneBallLp E m, g⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_right).1 hg_zero
    simp only [g, inner_sub_left, inner_smul_left, RCLike.conj_to_real, h1, h2, mul_zero,
      sub_self]
  have hg0 : g = 0 := inner_self_eq_zero.1 hgg
  have hhc : h = c • oneBallLp E m := sub_eq_zero.1 hg0
  refine ⟨c, ?_⟩
  rw [hhc]
  filter_upwards [Lp.coeFn_smul c (oneBallLp E m),
    MemLp.coeFn_toLp (memLp_const (μ := dualBallMeasure E m) (p := 2) (1 : ℝ))] with x h1 h2
  simp only [Pi.smul_apply, smul_eq_mul, oneBallLp] at h1 h2 ⊢
  rw [h1, h2, mul_one]

private lemma memAtomicHardy_indicator_of_l2ZeroMean (m : ℕ) (g : l2ZeroMean E m) :
    MemAtomicHardy (volume : Measure E) 2 ((dualBall E m).indicator (g.1 : E → ℝ)) ∧
      (eAtomicHardyNorm (volume : Measure E) 2 ((dualBall E m).indicator (g.1 : E → ℝ))).toReal ≤
        ((volume : Measure E).real (dualBall E m)) ^ (1 / 2 : ℝ) * ‖g.1‖ := by
  have : IsFiniteMeasure (dualBallMeasure E m) := isFiniteMeasure_dualBall m
  set B := dualBall E m
  have hBm : MeasurableSet B := measurableSet_ball
  have hB0 : 0 < (volume : Measure E) B := measure_ball_pos volume 0 (by positivity)
  have hBtop : (volume : Measure E) B < ∞ := measure_ball_lt_top
  have hBreal_pos : 0 < (volume : Measure E).real B := ENNReal.toReal_pos hB0.ne' hBtop.ne
  have hg_int_B : IntegrableOn (g.1 : E → ℝ) B volume := (Lp.memLp g.1).integrable one_le_two
  have hg_int : Integrable (B.indicator (g.1 : E → ℝ)) volume :=
    (integrable_indicator_iff hBm).2 hg_int_B
  have hg_mean : ∫ x, B.indicator (g.1 : E → ℝ) x = 0 := by
    rw [integral_indicator hBm]
    exact (mem_l2ZeroMean_iff m g.1).1 g.2
  have hg_eLp : eLpNorm (B.indicator (g.1 : E → ℝ)) 2 volume = ‖g.1‖ₑ := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hBm.nullMeasurableSet, Lp.eNorm_def]
  rcases eq_or_ne ‖g.1‖ 0 with h0 | hne
  · have hg0 : g.1 = 0 := norm_eq_zero.1 h0
    have hae0 : B.indicator (g.1 : E → ℝ) =ᵐ[volume] (0 : E → ℝ) := by
      have h1 : (g.1 : E → ℝ) =ᵐ[volume.restrict B] (0 : E → ℝ) := by
        simpa only [hg0] using Lp.coeFn_zero ℝ 2 (dualBallMeasure E m)
      rw [Filter.EventuallyEq, ae_restrict_iff' hBm] at h1
      filter_upwards [h1] with x hx
      by_cases hxB : x ∈ B
      · simp [indicator_of_mem hxB, hx hxB]
      · simp [indicator_of_notMem hxB]
    refine ⟨memAtomicHardy_zero.congr_ae hae0.symm, ?_⟩
    rw [eAtomicHardyNorm_congr_ae hae0, eAtomicHardyNorm_zero, ENNReal.toReal_zero, h0, mul_zero]
  · have hg_pos : 0 < ‖g.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    set lam : ℝ := ((volume : Measure E).real B) ^ (1 / 2 : ℝ) * ‖g.1‖
    have hlam_pos : 0 < lam := mul_pos (Real.rpow_pos_of_pos hBreal_pos _) hg_pos
    let a : E → ℝ := lam⁻¹ • B.indicator (g.1 : E → ℝ)
    have ha_atom : IsBallHardyAtom (volume : Measure E) 2 a := by
      refine isBallHardyAtom_iff.2 ⟨hg_int.smul lam⁻¹, 0, (m : ℝ) + 1, by positivity, hB0, hBtop,
        fun x hx ↦ by simp [a, B, dualBall, indicator_of_notMem hx], ?_, ?_⟩
      · change ∫ x, lam⁻¹ • B.indicator (g.1 : E → ℝ) x = 0
        rw [integral_smul, hg_mean, smul_zero]
      · have hexp : ((1 / (2 : ℝ≥0∞)).toReal - 1) = -(1 / 2 : ℝ) := by
          rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
        rw [hexp, eLpNorm_const_smul, hg_eLp]
        have hlam_en : ‖lam‖ₑ = (volume B) ^ (1 / 2 : ℝ) * ‖g.1‖ₑ := by
          rw [Real.eNorm_eq_ofReal hlam_pos.le,
            ENNReal.ofReal_mul (Real.rpow_nonneg hBreal_pos.le _),
            ← ENNReal.ofReal_rpow_of_pos hBreal_pos, measureReal_def,
            ENNReal.ofReal_toReal hBtop.ne, ofReal_norm]
        have hrpow_ne_zero : (volume B) ^ (1 / 2 : ℝ) ≠ 0 :=
          (ENNReal.rpow_pos hB0 hBtop.ne).ne'
        have hrpow_ne_top : (volume B) ^ (1 / 2 : ℝ) ≠ ∞ :=
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) hBtop.ne).ne
        rw [eNorm_inv hlam_pos.ne', hlam_en,
          ENNReal.mul_inv (.inl hrpow_ne_zero) (.inl hrpow_ne_top),
          mul_assoc,
          ENNReal.inv_mul_cancel (eNorm_ne_zero.2 (norm_ne_zero_iff.1 hne)) eNorm_ne_top,
          mul_one, ← ENNReal.rpow_neg]
    have hga : B.indicator (g.1 : E → ℝ) = lam • a := by
      ext x
      simp only [a, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hlam_pos.ne',
        one_mul]
    refine ⟨hga ▸ ha_atom.memAtomicHardy.const_smul lam, ?_⟩
    rw [hga, eAtomicHardyNorm_const_smul lam a]
    have hle : ‖lam‖ₑ * eAtomicHardyNorm volume 2 a ≤ ‖lam‖ₑ :=
      mul_le_of_le_one_right zero_le ha_atom.eAtomicHardyNorm_le_one
    exact (ENNReal.toReal_mono eNorm_ne_top hle).trans_eq
      (by rw [Real.eNorm_eq_ofReal hlam_pos.le, ENNReal.toReal_ofReal hlam_pos.le])

variable (E) in
private noncomputable def extZeroBall (m : ℕ) :
    l2ZeroMean E m →L[ℝ] AtomicHardySpace E ℝ 2 :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ AtomicHardySpace.ofMem (memAtomicHardy_indicator_of_l2ZeroMean m g).1
      map_add' := fun g₁ g₂ ↦ by
        apply AtomicHardySpace.ext
        rw [AtomicHardySpace.toLp_add]
        refine Lp.ext ?_
        have hBm : MeasurableSet (dualBall E m) := measurableSet_ball
        have hadd := Lp.coeFn_add g₁.1 g₂.1
        rw [Filter.EventuallyEq, ae_restrict_iff' hBm] at hadd
        filter_upwards [AtomicHardySpace.coeFn_ofMem
            (memAtomicHardy_indicator_of_l2ZeroMean m (g₁ + g₂)).1,
          Lp.coeFn_add
            (AtomicHardySpace.ofMem (memAtomicHardy_indicator_of_l2ZeroMean m g₁).1).toLp
            (AtomicHardySpace.ofMem (memAtomicHardy_indicator_of_l2ZeroMean m g₂).1).toLp,
          AtomicHardySpace.coeFn_ofMem (memAtomicHardy_indicator_of_l2ZeroMean m g₁).1,
          AtomicHardySpace.coeFn_ofMem (memAtomicHardy_indicator_of_l2ZeroMean m g₂).1, hadd]
          with x h12 hsum h1 h2 haddx
        simp only [Pi.add_apply, Submodule.coe_add] at h12 hsum haddx ⊢
        rw [h12, hsum, h1, h2]
        by_cases hx : x ∈ dualBall E m
        · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx, haddx hx]
        · simp [indicator_of_notMem hx]
      map_smul' := fun c g ↦ by
        apply AtomicHardySpace.ext
        rw [RingHom.id_apply, AtomicHardySpace.toLp_smul]
        refine Lp.ext ?_
        have hBm : MeasurableSet (dualBall E m) := measurableSet_ball
        have hsm := Lp.coeFn_smul c g.1
        rw [Filter.EventuallyEq, ae_restrict_iff' hBm] at hsm
        filter_upwards [AtomicHardySpace.coeFn_ofMem
            (memAtomicHardy_indicator_of_l2ZeroMean m (c • g)).1,
          Lp.coeFn_smul c
            (AtomicHardySpace.ofMem (memAtomicHardy_indicator_of_l2ZeroMean m g).1).toLp,
          AtomicHardySpace.coeFn_ofMem (memAtomicHardy_indicator_of_l2ZeroMean m g).1, hsm]
          with x hcg hcs hg hsmx
        simp only [Pi.smul_apply, smul_eq_mul, Submodule.coe_smul_of_tower] at hcg hcs hsmx ⊢
        rw [hcg, hcs, hg]
        by_cases hx : x ∈ dualBall E m
        · rw [indicator_of_mem hx, indicator_of_mem hx, hsmx hx]
        · simp [indicator_of_notMem hx] }
    (((volume : Measure E).real (dualBall E m)) ^ (1 / 2 : ℝ))
    fun g ↦ by
      change ‖AtomicHardySpace.ofMem (memAtomicHardy_indicator_of_l2ZeroMean m g).1‖ ≤ _
      rw [AtomicHardySpace.norm_ofMem]
      exact (memAtomicHardy_indicator_of_l2ZeroMean m g).2

private lemma extZeroBall_apply (m : ℕ) (g : l2ZeroMean E m) :
    extZeroBall E m g = AtomicHardySpace.ofMem (memAtomicHardy_indicator_of_l2ZeroMean m g).1 :=
  rfl

private lemma extZeroBall_of_mem_ball {a : E → ℝ} (ha : IsBallHardyAtom (volume : Measure E) 2 a)
    {m : ℕ} (hsupp : ∀ x ∉ dualBall E m, a x = 0) :
    ∃ g : l2ZeroMean E m,
      (g.1 : E → ℝ) =ᵐ[dualBallMeasure E m] a ∧
        extZeroBall E m g = AtomicHardySpace.ofAtom ha := by
  have hBm : MeasurableSet (dualBall E m) := measurableSet_ball
  obtain ⟨_, c, r, _, hB0, hBtop, _, hmean, hnorm⟩ := isBallHardyAtom_iff.1 ha
  have ha_memLp : MemLp a 2 (dualBallMeasure E m) := by
    have hexp : ((1 / (2 : ℝ≥0∞)).toReal - 1) = -(1 / 2 : ℝ) := by
      rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
    have hrpow_lt : (volume (ball c r)) ^ ((1 / (2 : ℝ≥0∞)).toReal - 1) < ∞ := by
      rw [hexp, ENNReal.rpow_neg]
      exact ENNReal.inv_lt_top.2 (ENNReal.rpow_pos hB0 hBtop.ne)
    exact memLp_iff.2
      (((eLpNorm_restrict_le a 2 volume (dualBall E m)).trans hnorm).trans_lt hrpow_lt)
  let gLp : Lp ℝ 2 (dualBallMeasure E m) := ha_memLp.toLp a
  have hg_ae : (gLp : E → ℝ) =ᵐ[dualBallMeasure E m] a := MemLp.coeFn_toLp ha_memLp
  have hg_zero : gLp ∈ l2ZeroMean E m := by
    rw [mem_l2ZeroMean_iff, integral_congr_ae hg_ae, ← integral_indicator hBm]
    have hsub : Function.support a ⊆ dualBall E m := fun x hx ↦ by
      by_contra hxB; exact hx (hsupp x hxB)
    rw [indicator_eq_self.2 hsub, hmean]
  refine ⟨⟨gLp, hg_zero⟩, hg_ae, ?_⟩
  rw [extZeroBall_apply]
  apply AtomicHardySpace.ext
  refine Lp.ext ?_
  have hg_ae' : ∀ᵐ x ∂(volume : Measure E), x ∈ dualBall E m → (gLp : E → ℝ) x = a x :=
    (ae_restrict_iff' hBm).1 hg_ae
  filter_upwards [AtomicHardySpace.coeFn_ofMem
      (memAtomicHardy_indicator_of_l2ZeroMean m ⟨gLp, hg_zero⟩).1,
    AtomicHardySpace.coeFn_ofAtom ha, hg_ae'] with x h1 h2 hx
  rw [h1, h2]
  by_cases hxB : x ∈ dualBall E m
  · simp [indicator_of_mem hxB, hx hxB]
  · simp [indicator_of_notMem hxB, hsupp x hxB]

/-- Converse Fefferman–Stein representation theorem: every continuous linear functional
`Λ : StrongDual ℝ (AtomicHardySpace E ℝ 2)` is represented by a `BMO` function `b : E → ℝ` whose
`BMO` seminorm is at most `2 * ‖Λ‖`. -/
theorem exists_memBMO_representing_dual_atomicHardy (Λ : StrongDual ℝ (AtomicHardySpace E ℝ 2)) :
    ∃ (b : E → ℝ) (hb : TauCeti.MemBMO b (volume : Measure E)),
      bmoToDualAtomicHardyCLM (BMOQuotient.mk hb) = Λ ∧
        (TauCeti.bmoSeminorm b (volume : Measure E)).toReal ≤ 2 * ‖Λ‖ := by
  have hcomplete : ∀ m : ℕ, CompleteSpace (l2ZeroMean E m) := fun m ↦
    completeSpace_coe_iff_isComplete.2 (Submodule.isClosed_orthogonal _).isComplete
  let v : ∀ m : ℕ, l2ZeroMean E m := fun m ↦
    have : CompleteSpace (l2ZeroMean E m) := hcomplete m
    (InnerProductSpace.toDual ℝ (l2ZeroMean E m)).symm (Λ.comp (extZeroBall E m))
  have hv_pair : ∀ (m : ℕ) (g : l2ZeroMean E m),
      Λ (extZeroBall E m g) = ∫ x in dualBall E m, (v m).1 x * (g.1 : E → ℝ) x := fun m g ↦ by
    have : CompleteSpace (l2ZeroMean E m) := hcomplete m
    have h1 := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := l2ZeroMean E m)
      (y := Λ.comp (extZeroBall E m)) (x := g)
    change ⟪(v m).1, g.1⟫_ℝ = Λ (extZeroBall E m g) at h1
    rw [← h1, L2.inner_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [RCLike.inner_apply, mul_comm]
  have hcompat_const : ∀ {k m : ℕ}, k ≤ m →
      ∃ c : ℝ, ((v m).1 : E → ℝ) =ᵐ[dualBallMeasure E k] fun x ↦ (v k).1 x + c := by
    intro k m hkm
    have hsub : dualBall E k ⊆ dualBall E m :=
      ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hkm 1)
    have hBk : MeasurableSet (dualBall E k) := measurableSet_ball
    have hBm : MeasurableSet (dualBall E m) := measurableSet_ball
    have hvm_k : MemLp ((v m).1 : E → ℝ) 2 (dualBallMeasure E k) :=
      (Lp.memLp (v m).1).mono_measure (Measure.restrict_mono hsub le_rfl)
    let diffLp : Lp ℝ 2 (dualBallMeasure E k) := hvm_k.toLp ((v m).1 : E → ℝ) - (v k).1
    have horth : ∀ g ∈ l2ZeroMean E k, ⟪diffLp, g⟫_ℝ = 0 := fun g hg ↦ by
      have hg_ext_memLp :
          MemLp ((dualBall E k).indicator (g : E → ℝ)) 2 (dualBallMeasure E m) := by
        refine (memLp_indicator_iff_restrict hBk.nullMeasurableSet).2 ?_
        rw [Measure.restrict_restrict_of_subset hsub]
        exact Lp.memLp g
      let gmLp : Lp ℝ 2 (dualBallMeasure E m) := hg_ext_memLp.toLp _
      have hgm_ae :
          (gmLp : E → ℝ) =ᵐ[dualBallMeasure E m] (dualBall E k).indicator (g : E → ℝ) :=
        MemLp.coeFn_toLp hg_ext_memLp
      have hgm_zero : gmLp ∈ l2ZeroMean E m := by
        rw [mem_l2ZeroMean_iff, integral_congr_ae hgm_ae, setIntegral_indicator hBk,
          inter_eq_right.2 hsub]
        exact (mem_l2ZeroMean_iff k g).1 hg
      have hext_eq : extZeroBall E m ⟨gmLp, hgm_zero⟩ = extZeroBall E k ⟨g, hg⟩ := by
        rw [extZeroBall_apply, extZeroBall_apply]
        apply AtomicHardySpace.ext
        refine Lp.ext ?_
        have h1 : ∀ᵐ x ∂(volume : Measure E), x ∈ dualBall E m →
            (gmLp : E → ℝ) x = (dualBall E k).indicator (g : E → ℝ) x :=
          (ae_restrict_iff' hBm).1 hgm_ae
        filter_upwards [AtomicHardySpace.coeFn_ofMem
            (memAtomicHardy_indicator_of_l2ZeroMean m ⟨gmLp, hgm_zero⟩).1,
          AtomicHardySpace.coeFn_ofMem
            (memAtomicHardy_indicator_of_l2ZeroMean k ⟨g, hg⟩).1, h1]
          with x hxm hxk hx
        rw [hxm, hxk]
        by_cases hxB : x ∈ dualBall E m
        · rw [indicator_of_mem hxB, hx hxB]
        · rw [indicator_of_notMem hxB, indicator_of_notMem (fun hk ↦ hxB (hsub hk))]
      have hint_m : ∫ x in dualBall E k, (v m).1 x * (g : E → ℝ) x =
          ∫ x in dualBall E m, (v m).1 x * (gmLp : E → ℝ) x := by
        have hae_prod : (fun x ↦ (v m).1 x * (gmLp : E → ℝ) x) =ᵐ[dualBallMeasure E m]
            (dualBall E k).indicator (fun x ↦ (v m).1 x * (g : E → ℝ) x) := by
          filter_upwards [hgm_ae] with x hx
          rw [hx]
          by_cases hxB : x ∈ dualBall E k <;> simp [hxB]
        rw [integral_congr_ae hae_prod, setIntegral_indicator hBk, inter_eq_right.2 hsub]
      have heq_int : ∫ x in dualBall E k, (v m).1 x * (g : E → ℝ) x =
          ∫ x in dualBall E k, (v k).1 x * (g : E → ℝ) x := by
        rw [hint_m, ← hv_pair m ⟨gmLp, hgm_zero⟩, hext_eq, hv_pair k ⟨g, hg⟩]
      rw [L2.inner_def]
      have hae_diff : (fun x ↦ ⟪(diffLp : E → ℝ) x, (g : E → ℝ) x⟫_ℝ) =ᵐ[dualBallMeasure E k]
          fun x ↦ (v m).1 x * (g : E → ℝ) x - (v k).1 x * (g : E → ℝ) x := by
        filter_upwards [Lp.coeFn_sub (hvm_k.toLp ((v m).1 : E → ℝ)) (v k).1,
          MemLp.coeFn_toLp hvm_k] with x h1 h2
        simp only [Pi.sub_apply, RCLike.inner_apply, RCLike.conj_to_real] at h1 ⊢
        rw [h1, h2]; ring
      have hint_sub : ∫ x, ((v m).1 x * (g : E → ℝ) x -
            (v k).1 x * (g : E → ℝ) x) ∂(dualBallMeasure E k) =
          (∫ x, (v m).1 x * (g : E → ℝ) x ∂(dualBallMeasure E k)) -
            ∫ x, (v k).1 x * (g : E → ℝ) x ∂(dualBallMeasure E k) :=
        integral_sub (hvm_k.integrable_mul (Lp.memLp g))
          ((Lp.memLp (v k).1).integrable_mul (Lp.memLp g))
      rw [integral_congr_ae hae_diff, hint_sub, heq_int, sub_self]
    obtain ⟨c, hc⟩ := ae_eq_const_of_orthogonal_l2ZeroMean k diffLp horth
    refine ⟨c, ?_⟩
    filter_upwards [hc, Lp.coeFn_sub (hvm_k.toLp ((v m).1 : E → ℝ)) (v k).1,
      MemLp.coeFn_toLp hvm_k] with x hcx hsubx h2
    simp only [Pi.sub_apply] at hsubx
    linarith
  let w : ℕ → E → ℝ := fun m x ↦ (v m).1 x - ⨍ y in dualBall E 0, (v m).1 y
  have hw_compat : ∀ k m : ℕ,
      w k =ᵐ[volume.restrict (dualBall E k ∩ dualBall E m)] w m := by
    have hw_le : ∀ {k m : ℕ}, k ≤ m → w m =ᵐ[dualBallMeasure E k] w k := fun {k m} hkm ↦ by
      obtain ⟨c, hc⟩ := hcompat_const hkm
      have h0k : dualBall E 0 ⊆ dualBall E k :=
        ball_subset_ball (by exact_mod_cast Nat.add_le_add_right (Nat.zero_le k) 1)
      have hc0 : ((v m).1 : E → ℝ) =ᵐ[dualBallMeasure E 0] fun x ↦ (v k).1 x + c :=
        ae_restrict_of_ae_restrict_of_subset h0k hc
      have hB0_pos : (volume : Measure E) (dualBall E 0) ≠ 0 := by
        simpa [dualBall] using (measure_ball_pos (volume : Measure E) (0 : E) zero_lt_one).ne'
      have hB0_top : (volume : Measure E) (dualBall E 0) ≠ ∞ := measure_ball_lt_top.ne
      have : IsFiniteMeasure (dualBallMeasure E 0) := isFiniteMeasure_dualBall 0
      have hvk0 : IntegrableOn ((v k).1 : E → ℝ) (dualBall E 0) volume :=
        ((Lp.memLp (v k).1).mono_measure (Measure.restrict_mono h0k le_rfl)).integrable one_le_two
      have havg : (⨍ y in dualBall E 0, (v m).1 y) = (⨍ y in dualBall E 0, (v k).1 y) + c := by
        have havg_eq : (⨍ y in dualBall E 0, (v m).1 y) =
            ⨍ y in dualBall E 0, (((v k).1 : E → ℝ) + fun _ : E ↦ c) y := by
          rw [setAverage_eq, setAverage_eq]
          exact congrArg _ (integral_congr_ae hc0)
        rw [havg_eq, setAverage_add hvk0 (integrableOn_const hB0_top),
          setAverage_const hB0_pos hB0_top c]
      filter_upwards [hc] with x hx
      simp only [w, hx, havg]; ring
    intro k m
    rcases le_total k m with hkm | hmk
    · have hsub : dualBall E k ⊆ dualBall E m :=
        ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hkm 1)
      rw [inter_eq_left.2 hsub]
      exact (hw_le hkm).symm
    · have hsub : dualBall E m ⊆ dualBall E k :=
        ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hmk 1)
      rw [inter_eq_right.2 hsub]
      exact hw_le hmk
  obtain ⟨b, hb_glue⟩ := TauCeti.exists_forall_ae_eq_restrict_of_ae_eq_restrict_inter
    (μ := (volume : Measure E)) (L := dualBall E) (fun _ ↦ measurableSet_ball) hw_compat
  have hb_loc : LocallyIntegrable b (volume : Measure E) := by
    intro x
    let m : ℕ := ⌊‖x‖⌋₊
    have hx_mem : x ∈ dualBall E m := by
      simp only [dualBall, mem_ball_zero_iff]
      exact Nat.lt_floor_add_one ‖x‖
    have : IsFiniteMeasure (dualBallMeasure E m) := isFiniteMeasure_dualBall m
    have hwm_int : IntegrableOn (w m) (dualBall E m) volume :=
      ((Lp.memLp (v m).1).integrable one_le_two).sub (integrableOn_const measure_ball_lt_top.ne)
    exact ⟨dualBall E m, isOpen_ball.mem_nhds hx_mem, hwm_int.congr (hb_glue m).symm⟩
  have hb_atom : ∀ {a : E → ℝ} (ha : IsBallHardyAtom (volume : Measure E) 2 a),
      Λ (AtomicHardySpace.ofAtom ha) = ∫ x, b x * a x := by
    intro a ha
    obtain ⟨ha_int, c, r, _, _, _, hsupp, hmean, _⟩ := isBallHardyAtom_iff.1 ha
    let m : ℕ := ⌈‖c‖ + r⌉₊
    have hsub_ball : ball c r ⊆ dualBall E m := fun x hx ↦ by
      simp only [dualBall, mem_ball_zero_iff]
      have hxc : ‖x - c‖ < r := mem_ball_iff_norm.1 hx
      have h1 : ‖x‖ ≤ ‖c‖ + ‖x - c‖ := by
        simpa [add_comm] using norm_add_le c (x - c)
      have h2 : ‖c‖ + r ≤ (m : ℝ) := Nat.le_ceil (‖c‖ + r)
      linarith
    have hsupp_m : ∀ x ∉ dualBall E m, a x = 0 := fun x hx ↦
      hsupp x fun hxc ↦ hx (hsub_ball hxc)
    obtain ⟨g, hg_ae, hg_ext⟩ := extZeroBall_of_mem_ball ha hsupp_m
    have hBm : MeasurableSet (dualBall E m) := measurableSet_ball
    have hint_a_m : ∫ x in dualBall E m, a x = 0 := by
      rw [← integral_indicator hBm, indicator_eq_self.2 (fun x hx ↦ by
        by_contra hxB; exact hx (hsupp_m x hxB)), hmean]
    have hvm_a_int : IntegrableOn (fun x ↦ (v m).1 x * a x) (dualBall E m) volume :=
      ((Lp.memLp (v m).1).integrable_mul (Lp.memLp g.1)).congr
        (hg_ae.mono fun x hx ↦ by simp [hx])
    have hconst_a_int : IntegrableOn (fun x ↦ (⨍ y in dualBall E 0, (v m).1 y) * a x)
        (dualBall E m) volume := ha_int.integrableOn.const_mul _
    rw [← hg_ext, hv_pair m g]
    have h1 : ∫ x in dualBall E m, (v m).1 x * (g.1 : E → ℝ) x =
        ∫ x in dualBall E m, (v m).1 x * a x :=
      integral_congr_ae (hg_ae.mono fun x hx ↦ by simp [hx])
    have h2 : ∫ x in dualBall E m, w m x * a x = ∫ x in dualBall E m, (v m).1 x * a x := by
      have hsplit : (fun x ↦ w m x * a x) =
          fun x ↦ (v m).1 x * a x - (⨍ y in dualBall E 0, (v m).1 y) * a x := by
        ext x; simp [w, sub_mul]
      rw [hsplit, integral_sub hvm_a_int hconst_a_int, integral_const_mul, hint_a_m, mul_zero,
        sub_zero]
    have h3 : ∫ x in dualBall E m, b x * a x = ∫ x in dualBall E m, w m x * a x :=
      integral_congr_ae ((hb_glue m).mono fun x hx ↦ by simp [hx])
    have h4 : ∫ x, b x * a x = ∫ x in dualBall E m, b x * a x := by
      rw [← integral_indicator hBm, indicator_eq_self.2]
      exact (Function.support_mul_subset_right b a).trans fun x hx ↦ by
        by_contra hxB; exact hx (hsupp_m x hxB)
    rw [h1, ← h2, ← h3, h4]
  have hb_on : ∀ (c : E) {r : ℝ}, 0 < r → (volume : Measure E) (ball c r) < ∞ →
      IntegrableOn b (ball c r) volume := fun c {r} _ _ ↦
    (hb_loc.integrableOn_isCompact (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  have hsup : sSup {S : ℝ≥0∞ | ∃ a : E → ℝ, IsBallHardyAtom (volume : Measure E) ∞ a ∧
      S = ‖∫ x, b x * a x‖ₑ} ≤ ‖Λ‖ₑ := by
    refine sSup_le fun _ ⟨a, ha_top, hS⟩ ↦ ?_
    have ha2 : IsBallHardyAtom (volume : Measure E) 2 a :=
      ha_top.mono_exponent (by norm_num) le_top
    rw [hS, ← hb_atom ha2]
    have h1 : ‖Λ (AtomicHardySpace.ofAtom ha2)‖ ≤ ‖Λ‖ * 1 :=
      (ContinuousLinearMap.le_opNorm Λ _).trans
        (mul_le_mul_of_nonneg_left (AtomicHardySpace.norm_ofAtom_le_one ha2) (norm_nonneg _))
    rw [mul_one] at h1
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal h1
  have hbmo_le : TauCeti.bmoSeminorm b (volume : Measure E) ≤ 2 * ‖Λ‖ₑ := by
    have hle := (two_inv_mul_bmoSeminorm_le_sSup_hardyAtom_pairing hb_on).trans hsup
    rwa [ENNReal.inv_mul_le_iff two_ne_zero ENNReal.ofNat_ne_top] at hle
  have hb_bmo : TauCeti.MemBMO b (volume : Measure E) :=
    TauCeti.memBMO_iff.2
      ⟨hb_loc, hbmo_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top eNorm_lt_top)⟩
  refine ⟨b, hb_bmo, AtomicHardySpace.ext_of_ofAtom fun {a} ha ↦ ?_, ?_⟩
  · rw [bmoToDualAtomicHardyCLM_mk_ofAtom hb_bmo ha, hb_atom ha]
  · have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top eNorm_ne_top)
      hbmo_le
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← ofReal_norm,
      ENNReal.toReal_ofReal (norm_nonneg _)] using htoReal

/-- Surjectivity of `bmoToDualAtomicHardyCLM`. -/
theorem bmoToDualAtomicHardyCLM_surjective :
    Function.Surjective (bmoToDualAtomicHardyCLM (E := E)) := fun Λ ↦
  let ⟨_, hb, hrep, _⟩ := exists_memBMO_representing_dual_atomicHardy Λ
  ⟨BMOQuotient.mk hb, hrep⟩

/-- Injectivity of `bmoToDualAtomicHardyCLM`. -/
theorem bmoToDualAtomicHardyCLM_injective :
    Function.Injective (bmoToDualAtomicHardyCLM (E := E)) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  have hle := half_norm_le_norm_bmoToDualAtomicHardyCLM q
  rw [hq, norm_zero] at hle
  exact norm_le_zero_iff.1 (by linarith)

/-- **Fefferman–Stein Banach-space duality**: topological `ℝ`-linear isomorphism
`BMOQuotient E ≃L[ℝ] StrongDual ℝ (AtomicHardySpace E ℝ 2)`. -/
noncomputable def bmoQuotientEquivDualAtomicHardy :
    BMOQuotient E ≃L[ℝ] StrongDual ℝ (AtomicHardySpace E ℝ 2) :=
  let eLin := LinearEquiv.ofBijective (bmoToDualAtomicHardyCLM (E := E)).toLinearMap
    ⟨bmoToDualAtomicHardyCLM_injective, bmoToDualAtomicHardyCLM_surjective⟩
  eLin.toContinuousLinearEquivOfBounds (feffermanSteinUpperConst E) 2
    norm_bmoToDualAtomicHardyCLM_apply_le
    (fun Λ ↦ by
      have h1 := half_norm_le_norm_bmoToDualAtomicHardyCLM (eLin.symm Λ)
      have h2 : bmoToDualAtomicHardyCLM (eLin.symm Λ) = Λ := eLin.apply_symm_apply Λ
      rw [h2] at h1
      linarith)

/-- Action of `bmoQuotientEquivDualAtomicHardy` coincides with `bmoToDualAtomicHardyCLM`. -/
@[simp] theorem bmoQuotientEquivDualAtomicHardy_apply (q : BMOQuotient E) :
    bmoQuotientEquivDualAtomicHardy q = bmoToDualAtomicHardyCLM q := by rfl

/-- Evaluation of `bmoQuotientEquivDualAtomicHardy` on a BMO class and a `(1, 2)`-atom. -/
theorem bmoQuotientEquivDualAtomicHardy_mk_ofAtom {b a : E → ℝ}
    (hb : TauCeti.MemBMO b (volume : Measure E))
    (ha : IsBallHardyAtom (volume : Measure E) 2 a) :
    bmoQuotientEquivDualAtomicHardy (BMOQuotient.mk hb) (AtomicHardySpace.ofAtom ha) =
      ∫ x, b x * a x :=
  bmoToDualAtomicHardyCLM_mk_ofAtom hb ha

/-- Forward operator norm bound for `bmoQuotientEquivDualAtomicHardy`. -/
theorem norm_bmoQuotientEquivDualAtomicHardy_le :
    ‖(bmoQuotientEquivDualAtomicHardy (E := E)).toContinuousLinearMap‖ ≤
      feffermanSteinUpperConst E :=
  ContinuousLinearMap.opNorm_le_bound _ (feffermanSteinUpperConst_pos E).le fun q ↦ by
    simpa only [ContinuousLinearEquiv.coe_coe, bmoQuotientEquivDualAtomicHardy_apply] using
      norm_bmoToDualAtomicHardyCLM_apply_le q

/-- Inverse operator norm bound `‖bmoQuotientEquivDualAtomicHardy.symm‖ ≤ 2`. -/
theorem norm_bmoQuotientEquivDualAtomicHardy_symm_le :
    ‖(bmoQuotientEquivDualAtomicHardy (E := E)).symm.toContinuousLinearMap‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun Λ ↦ ?_
  simp only [ContinuousLinearEquiv.coe_coe]
  have h1 := half_norm_le_norm_bmoToDualAtomicHardyCLM
    (bmoQuotientEquivDualAtomicHardy.symm Λ)
  rw [← bmoQuotientEquivDualAtomicHardy_apply, ContinuousLinearEquiv.apply_symm_apply] at h1
  linarith

/-- Completeness of `BMOQuotient E` (Banach space structure), deduced from the topological linear
isomorphism with `StrongDual ℝ (AtomicHardySpace E ℝ 2)`. -/
theorem completeSpace_bmoQuotient : CompleteSpace (BMOQuotient E) := by
  let e := bmoQuotientEquivDualAtomicHardy (E := E)
  let u : BMOQuotient E ≃ᵤ StrongDual ℝ (AtomicHardySpace E ℝ 2) :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous }
  exact u.completeSpace_iff.2 inferInstance

/-- `BMOQuotient E` is a Banach space (`CompleteSpace`). -/
noncomputable instance : CompleteSpace (BMOQuotient E) := completeSpace_bmoQuotient

end ConcentricBallRiesz

end ConverseDuality

/-! ### 4. Concrete Non-Degenerate Duality Witness on `(ℝ, volume)` -/

section RealDualityWitness

/-- Symmetric radial `(1, ∞)`-atom on `ℝ` supported on `(-1, 1)`: equal to `1/2` on
`(-1, -1/2) ∪ (1/2, 1)`, `-1/2` on `(-1/2, 1/2)`, and `0` elsewhere. -/
noncomputable def realRadialAtom (x : ℝ) : ℝ :=
  (Ioo (-1 : ℝ) (-(2 : ℝ)⁻¹)).indicator (fun _ ↦ (2 : ℝ)⁻¹) x +
    (Ioo ((2 : ℝ)⁻¹) (1 : ℝ)).indicator (fun _ ↦ (2 : ℝ)⁻¹) x -
    (Ioo (-(2 : ℝ)⁻¹) ((2 : ℝ)⁻¹)).indicator (fun _ ↦ (2 : ℝ)⁻¹) x

/-- Definitional unfolding of `MeasureTheory.realRadialAtom`. -/
theorem realRadialAtom_def (x : ℝ) :
    realRadialAtom x =
      (Ioo (-1 : ℝ) (-(2 : ℝ)⁻¹)).indicator (fun _ ↦ (2 : ℝ)⁻¹) x +
        (Ioo ((2 : ℝ)⁻¹) (1 : ℝ)).indicator (fun _ ↦ (2 : ℝ)⁻¹) x -
        (Ioo (-(2 : ℝ)⁻¹) ((2 : ℝ)⁻¹)).indicator (fun _ ↦ (2 : ℝ)⁻¹) x := by rfl

/-- `realRadialAtom` vanishes outside the unit ball `(-1, 1)`. -/
theorem realRadialAtom_of_notMem {x : ℝ} (hx : x ∉ ball (0 : ℝ) 1) :
    realRadialAtom x = 0 := by
  rw [Real.ball_eq_Ioo, sub_eq_neg_add, zero_add, add_zero] at hx
  have h1 : x ∉ Ioo (-1 : ℝ) (-(2 : ℝ)⁻¹) := fun h ↦ hx ⟨h.1, by linarith [h.2]⟩
  have h2 : x ∉ Ioo ((2 : ℝ)⁻¹) (1 : ℝ) := fun h ↦ hx ⟨by linarith [h.1], h.2⟩
  have h3 : x ∉ Ioo (-(2 : ℝ)⁻¹) ((2 : ℝ)⁻¹) := fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
  simp [realRadialAtom, indicator_of_notMem h1, indicator_of_notMem h2, indicator_of_notMem h3]

/-- `realRadialAtom` is a `(1, ∞)`-atom on `(ℝ, volume)`. -/
theorem isBallHardyAtom_top_realRadialAtom : IsBallHardyAtom volume ∞ realRadialAtom := by
  rw [isBallHardyAtom_top_iff]
  let f₁ : ℝ → ℝ := (Ioo (-1 : ℝ) (-(2 : ℝ)⁻¹)).indicator fun _ ↦ (2 : ℝ)⁻¹
  let f₂ : ℝ → ℝ := (Ioo ((2 : ℝ)⁻¹) (1 : ℝ)).indicator fun _ ↦ (2 : ℝ)⁻¹
  let f₃ : ℝ → ℝ := (Ioo (-(2 : ℝ)⁻¹) ((2 : ℝ)⁻¹)).indicator fun _ ↦ (2 : ℝ)⁻¹
  have h1 : Integrable f₁ volume :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo
  have h2 : Integrable f₂ volume :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo
  have h3 : Integrable f₃ volume :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo
  have heq : realRadialAtom = (f₁ + f₂) - f₃ := rfl
  have hint : Integrable realRadialAtom volume := heq ▸ (h1.add h2).sub h3
  have hvol : volume (ball (0 : ℝ) 1) = 2 := by rw [Real.ball_eq_Ioo, Real.volume_Ioo]; norm_num
  refine ⟨hint, 0, 1, one_pos, by simp [hvol], by simp [hvol],
    fun _ hx ↦ realRadialAtom_of_notMem hx, ?_, ?_⟩
  · rw [heq, Pi.sub_def, integral_sub (h1.add h2) h3, Pi.add_def, integral_add h1 h2]
    simp only [f₁, f₂, f₃, integral_indicator measurableSet_Ioo, setIntegral_const,
      Real.volume_real_Ioo]
    norm_num
  · rw [hvol, eLpNorm_exponent_top hint.1]
    refine essSup_le_of_ae_le (2⁻¹ : ℝ≥0∞) (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal ?_).trans_eq
      (by rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat])
    rw [Real.norm_eq_abs, realRadialAtom]
    by_cases hx1 : x ∈ Ioo (-1 : ℝ) (-(2 : ℝ)⁻¹)
    · have hx2 : x ∉ Ioo ((2 : ℝ)⁻¹) (1 : ℝ) := fun h ↦ by linarith [hx1.2, h.1]
      have hx3 : x ∉ Ioo (-(2 : ℝ)⁻¹) ((2 : ℝ)⁻¹) := fun h ↦ by linarith [hx1.2, h.1]
      simp [indicator_of_mem hx1, indicator_of_notMem hx2, indicator_of_notMem hx3]
    · by_cases hx2 : x ∈ Ioo ((2 : ℝ)⁻¹) (1 : ℝ)
      · have hx3 : x ∉ Ioo (-(2 : ℝ)⁻¹) ((2 : ℝ)⁻¹) := fun h ↦ by linarith [hx2.1, h.2]
        simp [indicator_of_notMem hx1, indicator_of_mem hx2, indicator_of_notMem hx3]
      · by_cases hx3 : x ∈ Ioo (-(2 : ℝ)⁻¹) ((2 : ℝ)⁻¹)
        · simp [indicator_of_notMem hx1, indicator_of_notMem hx2, indicator_of_mem hx3]
        · simp [indicator_of_notMem hx1, indicator_of_notMem hx2, indicator_of_notMem hx3]

/-- `realRadialAtom` is a `(1, q)`-atom on `(ℝ, volume)` for every `1 ≤ q ≤ ∞`. -/
theorem isBallHardyAtom_realRadialAtom {q : ℝ≥0∞} (hq : 1 ≤ q) :
    IsBallHardyAtom volume q realRadialAtom :=
  isBallHardyAtom_top_realRadialAtom.mono_exponent (zero_lt_one.trans_le hq) le_top

/-- Exact pairing computation `∫ x : ℝ, Real.log |x| * realRadialAtom x = Real.log 2`. -/
theorem integral_log_abs_mul_realRadialAtom :
    ∫ x : ℝ, Real.log |x| * realRadialAtom x = Real.log 2 := by
  have hlog_loc : LocallyIntegrable (fun x : ℝ ↦ Real.log |x|) volume :=
    memBMO_log_abs_real.locallyIntegrable
  let gIoo : ℝ → ℝ → ℝ → ℝ := fun a b ↦ (Ioo a b).indicator fun x : ℝ ↦ Real.log |x| * (2 : ℝ)⁻¹
  have hint_Ioo : ∀ a b : ℝ, Integrable (gIoo a b) volume := fun a b ↦ by
    refine (integrable_indicator_iff measurableSet_Ioo).2 ?_
    exact ((hlog_loc.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self).mul_const
      (2 : ℝ)⁻¹
  have hmul_ind : ∀ (s : Set ℝ) (x : ℝ),
      Real.log |x| * s.indicator (fun _ ↦ (2 : ℝ)⁻¹) x =
        s.indicator (fun y ↦ Real.log |y| * (2 : ℝ)⁻¹) x := fun s x ↦ by
    by_cases hs : x ∈ s
    · rw [indicator_of_mem hs, indicator_of_mem hs]
    · rw [indicator_of_notMem hs, indicator_of_notMem hs, mul_zero]
  have hsplit : (fun x : ℝ ↦ Real.log |x| * realRadialAtom x) =
      ((gIoo (-1) (-(2 : ℝ)⁻¹) + gIoo ((2 : ℝ)⁻¹) 1) - gIoo (-(2 : ℝ)⁻¹) ((2 : ℝ)⁻¹)) := by
    ext x
    simp only [realRadialAtom, gIoo, Pi.sub_apply, Pi.add_apply, mul_sub, mul_add, hmul_ind]
  have hcalc : ∀ {a b : ℝ}, a ≤ b →
      ∫ x in Ioo a b, Real.log |x| * (2 : ℝ)⁻¹ =
        (2 : ℝ)⁻¹ * (b * Real.log b - a * Real.log a - b + a) := fun {a b} hab ↦ by
    rw [integral_mul_const, mul_comm,
      show (fun x : ℝ ↦ Real.log |x|) = fun x : ℝ ↦ Real.log x from funext Real.log_abs,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hab, integral_log]
  rw [hsplit, Pi.sub_def, integral_sub ((hint_Ioo _ _).add (hint_Ioo _ _)) (hint_Ioo _ _),
    Pi.add_def, integral_add (hint_Ioo _ _) (hint_Ioo _ _)]
  simp only [gIoo, integral_indicator measurableSet_Ioo]
  rw [hcalc (by norm_num : (-1 : ℝ) ≤ -(2 : ℝ)⁻¹),
    hcalc (by norm_num : ((2 : ℝ)⁻¹ : ℝ) ≤ 1),
    hcalc (by norm_num : -(2 : ℝ)⁻¹ ≤ ((2 : ℝ)⁻¹ : ℝ))]
  simp only [Real.log_neg_eq_log, Real.log_one, Real.log_inv]
  ring

/-- The Fefferman–Stein dual functional of `log |x| ∈ BMOQuotient ℝ` evaluates to `Real.log 2 > 0`
on the symmetric radial atom `realRadialAtom`. -/
theorem bmoQuotientEquivDualAtomicHardy_log_abs_realRadialAtom :
    bmoQuotientEquivDualAtomicHardy (BMOQuotient.mk memBMO_log_abs_real)
      (AtomicHardySpace.ofAtom (isBallHardyAtom_realRadialAtom (q := 2) (by norm_num))) =
      Real.log 2 := by
  rw [bmoQuotientEquivDualAtomicHardy_mk_ofAtom, integral_log_abs_mul_realRadialAtom]

/-- `Real.log |x|` defines a nonzero element of `BMOQuotient ℝ`. -/
theorem mk_memBMO_log_abs_real_ne_zero :
    BMOQuotient.mk memBMO_log_abs_real ≠ 0 := by
  intro h0
  have hval := bmoQuotientEquivDualAtomicHardy_log_abs_realRadialAtom
  rw [h0, map_zero, zero_apply] at hval
  exact (Real.log_pos one_lt_two).ne hval

end RealDualityWitness

end MeasureTheory
