module

public import PaperLib.Analysis.HarmonicAnalysis.HardyAtom.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation

import TauCeti.MeasureTheory.Integral.JohnNirenberg

/-!
# Atomic–BMO Oscillation Duality and Converse Seminorm Recovery

This module establishes the oscillation pairing duality between real-variable `(1, q)`-atoms
(`MeasureTheory.IsHardyAtomOn`, `MeasureTheory.IsHardyAtom`) and functions of bounded mean
oscillation (`TauCeti.bmoSeminorm`, `TauCeti.MemBMO`):

1. **Sharp `(1, ∞)`-atom pairing**: global integrability of `x ↦ a x • f x`, additive constant
   invariance, and `‖∫ x, a x • f x ∂μ‖ₑ ≤ TauCeti.bmoSeminorm f μ` on general pseudometric
   measure spaces.
2. **Euclidean `(1, q)`-atom pairing (`1 < q < ∞`)**: uniform dimension-and-exponent pairing bound
   `‖∫ x, a x • f x ∂μ‖ₑ ≤ C * TauCeti.bmoSeminorm f μ` against additive Haar measures on
   `EuclideanSpace ℝ (Fin n)` via Hölder's inequality and the `L^p` John–Nirenberg oscillation
   estimate.
3. **Converse recovery and atomic BMO characterization**: the explicit centered sign test atom
   `MeasureTheory.oscillationSignAtom` recovering half the ball oscillation on every open ball,
   yielding the two-sided Fefferman–Stein seminorm equivalence
   `⨆_a ‖∫ a f‖ₑ ≤ ‖f‖_{BMO} ≤ 2 ⨆_a ‖∫ a f‖ₑ` and the atomic characterization of `TauCeti.MemBMO`.

## Main declarations

* `MeasureTheory.IsHardyAtomOn.integrable_smul_of_top`,
  `MeasureTheory.IsHardyAtom.integral_smul_add_const`,
  `MeasureTheory.IsHardyAtom.integral_smul_sub_const`,
  `MeasureTheory.IsHardyAtomOn.enorm_integral_smul_le_setLAverage`,
  `MeasureTheory.IsHardyAtom.enorm_integral_smul_le_bmoSeminorm`,
  `MeasureTheory.IsHardyAtom.enorm_integral_smul_le_bmoSeminorm_of_memBMO`:
  oscillation pairing bounds for `(1, ∞)`-atoms against `TauCeti.bmoSeminorm` and `TauCeti.MemBMO`.
* `MeasureTheory.exists_enorm_integral_smul_le_mul_bmoSeminorm`: Euclidean `(1, q)`-atom pairing
  bound (`1 < q < ∞`) via John–Nirenberg.
* `MeasureTheory.oscillationSignAtom`, `MeasureTheory.isHardyAtomOn_oscillationSignAtom`,
  `MeasureTheory.integral_oscillationSignAtom_mul`,
  `MeasureTheory.setLAverage_enorm_sub_setAverage_eq_two_mul_oscillationSignAtom`,
  `MeasureTheory.setLAverage_enorm_sub_setAverage_le_of_hardyAtom_top_le`,
  `MeasureTheory.bmoSeminorm_le_two_mul_iSup_hardyAtom_top`,
  `MeasureTheory.bmoSeminorm_le_of_hardyAtom_top_le`,
  `MeasureTheory.bmoSeminorm_equiv_iSup_hardyAtom_top`,
  `MeasureTheory.bmoSeminorm_equiv_iSup_hardyAtom_top_of_locallyIntegrable`,
  `MeasureTheory.memBMO_iff_locallyIntegrable_and_exists_hardyAtom_top_le`,
  `MeasureTheory.memBMO_iff_locallyIntegrable_and_exists_hardyAtom_top_le_of_ball`:
  explicit centered sign test atom, converse BMO bound, two-sided `⨆` seminorm equivalence, and
  atomic BMO characterization.
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Atomic–BMO oscillation pairing and converse atomic norm characterization -/

section BMODuality

section PairingTop

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X}

/-- Pairing a scalar `(1, ∞)`-atom on `Metric.ball x₀ r` with a function `f : X → F` integrable on
`Metric.ball x₀ r` produces a globally Bochner integrable function `x ↦ a x • f x`. -/
theorem IsHardyAtomOn.integrable_smul_of_top {x₀ : X} {r : ℝ} {a : X → ℝ} {f : X → F}
    (ha : IsHardyAtomOn μ ∞ x₀ r a) (hf : IntegrableOn f (Metric.ball x₀ r) μ) :
    Integrable (fun x ↦ a x • f x) μ :=
  (integrableOn_iff_integrable_of_support_subset
    (Function.support_subset_iff'.2 fun x hx ↦ by simp [ha.eq_zero_of_notMem_ball hx])).1
    (hf.smul_of_top_right (ha.memLp.restrict (Metric.ball x₀ r)))

/-- Shifting `f` by an additive constant `c : F` leaves `∫ x, a x • f x ∂μ` against any scalar
`(1, q)`-atom unchanged whenever `a • f` is integrable. -/
theorem IsHardyAtom.integral_smul_add_const [CompleteSpace F] {q : ℝ≥0∞} {a : X → ℝ} {f : X → F}
    (ha : IsHardyAtom μ q a) (hf : Integrable (fun x ↦ a x • f x) μ) (c : F) :
    ∫ x, a x • (f x + c) ∂μ = ∫ x, a x • f x ∂μ := by
  simp_rw [smul_add]
  rw [integral_add hf (ha.integrable.smul_const c), integral_smul_const, ha.integral_eq_zero,
    zero_smul, add_zero]

/-- Subtracting a constant `c : F` from `f` leaves `∫ x, a x • f x ∂μ` unchanged for any scalar
`(1, q)`-atom `a`. -/
theorem IsHardyAtom.integral_smul_sub_const [CompleteSpace F] {q : ℝ≥0∞} {a : X → ℝ} {f : X → F}
    (ha : IsHardyAtom μ q a) (hf : Integrable (fun x ↦ a x • f x) μ) (c : F) :
    ∫ x, a x • (f x - c) ∂μ = ∫ x, a x • f x ∂μ := by
  simpa [sub_eq_add_neg] using ha.integral_smul_add_const hf (-c)

/-- **Local oscillation bound for `(1, ∞)`-atoms**: on the supporting ball `B = Metric.ball x₀ r`,
`‖∫ x, a x • f x ∂μ‖ₑ` is bounded by the mean oscillation `⨍⁻ x in B, ‖f x - f_B‖ₑ ∂μ`. -/
theorem IsHardyAtomOn.enorm_integral_smul_le_setLAverage [CompleteSpace F] {x₀ : X} {r : ℝ}
    {a : X → ℝ} {f : X → F} (ha : IsHardyAtomOn μ ∞ x₀ r a)
    (hf : IntegrableOn f (Metric.ball x₀ r) μ) :
    ‖∫ x, a x • f x ∂μ‖ₑ ≤
      ⨍⁻ x in Metric.ball x₀ r, ‖f x - ⨍ y in Metric.ball x₀ r, f y ∂μ‖ₑ ∂μ := by
  set B := Metric.ball x₀ r
  set c := ⨍ y in B, f y ∂μ
  have hcompl : ∀ x ∉ B, a x • (f x - c) = 0 := fun x hx ↦ by simp [ha.eq_zero_of_notMem_ball hx]
  have hae : ∀ᵐ x ∂μ.restrict B, ‖a x‖ₑ ≤ (μ B)⁻¹ :=
    ae_restrict_of_ae (ae_le_eLpNormEssSup.mono fun _ hx ↦
      hx.trans (eLpNormEssSup_le_eLpNorm_top.trans (isHardyAtomOn_top_iff.1 ha).2.2.2.2.1))
  calc ‖∫ x, a x • f x ∂μ‖ₑ
      = ‖∫ x in B, a x • (f x - c) ∂μ‖ₑ := by
          rw [← ha.isHardyAtom.integral_smul_sub_const (ha.integrable_smul_of_top hf) c,
            ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    _ ≤ ∫⁻ x in B, (μ B)⁻¹ * ‖f x - c‖ₑ ∂μ :=
          (eNorm_integral_le_lintegral_eNorm _).trans
            (lintegral_mono_ae (hae.mono fun _ hx ↦ by rw [eNorm_smul]; gcongr))
    _ = ⨍⁻ x in B, ‖f x - c‖ₑ ∂μ := by
          rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 ha.measure_ball_ne_zero),
            setLAverage_eq, ENNReal.div_eq_inv_mul]

/-- **Oscillation pairing bound for `(1, ∞)`-atoms**: if `f : X → F` is integrable on every open
ball of finite positive measure, then for every scalar `(1, ∞)`-atom `a : X → ℝ`, `x ↦ a x • f x`
is globally integrable and `‖∫ x, a x • f x ∂μ‖ₑ ≤ TauCeti.bmoSeminorm f μ`. -/
theorem IsHardyAtom.enorm_integral_smul_le_bmoSeminorm [CompleteSpace F] {a : X → ℝ} {f : X → F}
    (ha : IsHardyAtom μ ∞ a)
    (hf : ∀ x₀ r, 0 < r → μ (Metric.ball x₀ r) ≠ 0 → μ (Metric.ball x₀ r) ≠ ∞ →
      IntegrableOn f (Metric.ball x₀ r) μ) :
    Integrable (fun x ↦ a x • f x) μ ∧ ‖∫ x, a x • f x ∂μ‖ₑ ≤ TauCeti.bmoSeminorm f μ := by
  obtain ⟨x₀, r, ha₀⟩ := isHardyAtom_iff.1 ha
  have hfB := hf x₀ r ha₀.radius_pos ha₀.measure_ball_ne_zero ha₀.measure_ball_ne_top
  exact ⟨ha₀.integrable_smul_of_top hfB,
    (ha₀.enorm_integral_smul_le_setLAverage hfB).trans
      (TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ x₀ r)⟩

/-- Real-norm form of the `(1, ∞)`-atom oscillation pairing bound when `TauCeti.bmoSeminorm f μ` is
finite. -/
theorem IsHardyAtom.norm_integral_smul_le_toReal_bmoSeminorm [CompleteSpace F] {a : X → ℝ}
    {f : X → F} (ha : IsHardyAtom μ ∞ a)
    (hf : ∀ x₀ r, 0 < r → μ (Metric.ball x₀ r) ≠ 0 → μ (Metric.ball x₀ r) ≠ ∞ →
      IntegrableOn f (Metric.ball x₀ r) μ)
    (hbmo : TauCeti.bmoSeminorm f μ ≠ ∞) :
    ‖∫ x, a x • f x ∂μ‖ ≤ (TauCeti.bmoSeminorm f μ).toReal :=
  toReal_eNorm (∫ x, a x • f x ∂μ) ▸
    ENNReal.toReal_mono hbmo (ha.enorm_integral_smul_le_bmoSeminorm hf).2

private lemma integrableOn_ball_of_memBMO [SecondCountableTopology X] {f : X → F}
    (hf : TauCeti.MemBMO f μ) {x₀ : X} {r : ℝ} (hBtop : μ (Metric.ball x₀ r) ≠ ∞) :
    IntegrableOn f (Metric.ball x₀ r) μ := by
  by_contra hnot
  have hosc := TauCeti.setLAverage_enorm_sub_const_eq_top
    hf.locallyIntegrable.aestronglyMeasurable.restrict hBtop hnot (⨍ z in Metric.ball x₀ r, f z ∂μ)
  exact hf.bmoSeminorm_ne_top (top_unique (hosc ▸
    TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ x₀ r))

/-- **`(1, ∞)`-atom pairing bound against `TauCeti.MemBMO`** on any second-countable pseudometric
measure space. -/
theorem IsHardyAtom.enorm_integral_smul_le_bmoSeminorm_of_memBMO [SecondCountableTopology X]
    [CompleteSpace F] {a : X → ℝ} {f : X → F} (ha : IsHardyAtom μ ∞ a)
    (hf : TauCeti.MemBMO f μ) :
    Integrable (fun x ↦ a x • f x) μ ∧ ‖∫ x, a x • f x ∂μ‖ₑ ≤ TauCeti.bmoSeminorm f μ :=
  ha.enorm_integral_smul_le_bmoSeminorm fun _ _ _ _ htop ↦ integrableOn_ball_of_memBMO hf htop

/-- Real-norm `(1, ∞)`-atom pairing bound against `TauCeti.MemBMO` on a second-countable
pseudometric measure space. -/
theorem IsHardyAtom.norm_integral_smul_le_toReal_bmoSeminorm_of_memBMO [SecondCountableTopology X]
    [CompleteSpace F] {a : X → ℝ} {f : X → F} (ha : IsHardyAtom μ ∞ a)
    (hf : TauCeti.MemBMO f μ) :
    ‖∫ x, a x • f x ∂μ‖ ≤ (TauCeti.bmoSeminorm f μ).toReal :=
  ha.norm_integral_smul_le_toReal_bmoSeminorm
    (fun _ _ _ _ htop ↦ integrableOn_ball_of_memBMO hf htop) hf.bmoSeminorm_ne_top

end PairingTop

section PairingEuclidean

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Oscillation pairing bound for `(1, q)`-atoms (`1 < q < ∞`) on Euclidean space**: for every
dimension `n : ℕ` and finite exponent `1 < q < ∞`, there exists `C > 0` depending only on `n` and
`q` such that for every additive Haar measure `μ` on `EuclideanSpace ℝ (Fin n)`, every
`f ∈ BMO(μ; F)`, and every scalar `(1, q)`-atom `a`, the product `x ↦ a x • f x` is Bochner
integrable and `‖∫ x, a x • f x ∂μ‖ₑ ≤ C * TauCeti.bmoSeminorm f μ`. -/
theorem exists_enorm_integral_smul_le_mul_bmoSeminorm (n : ℕ) {q : ℝ≥0∞}
    (hq₁ : 1 < q) (hq : q < ∞) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
      (f : EuclideanSpace ℝ (Fin n) → F), TauCeti.MemBMO f μ →
      ∀ (a : EuclideanSpace ℝ (Fin n) → ℝ), IsHardyAtom μ q a →
        Integrable (fun x ↦ a x • f x) μ ∧
          ‖∫ x, a x • f x ∂μ‖ₑ ≤ C * TauCeti.bmoSeminorm f μ := by
  set q₀ : ℝ := q.toReal
  have hq₀ : 1 < q₀ := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq.ne).2 hq₁
  set p₀ : ℝ := q₀.conjExponent
  have hconj : q₀.HolderConjugate p₀ := Real.HolderConjugate.conjExponent hq₀
  have hp₀_pos : 0 < p₀ := hconj.symm.pos
  obtain ⟨C₀, hJN⟩ :=
    TauCeti.exists_setLAverage_enorm_sub_setAverage_rpow_le_mul_bmoSeminorm_rpow
      (ι := Fin n) hp₀_pos
  set C : ℝ≥0 := C₀ ^ p₀⁻¹ + 1
  refine ⟨C, add_pos_of_nonneg_of_pos zero_le one_pos, fun {μ} _ f hf a ha_atom ↦ ?_⟩
  obtain ⟨x₀, r, ha⟩ := isHardyAtom_iff.1 ha_atom
  set B := Metric.ball x₀ r
  have : ENNReal.HolderTriple q (ENNReal.ofReal p₀) 1 := by
    simpa [q₀, ENNReal.ofReal_toReal hq.ne] using hconj.ennrealOfReal
  have hon : IntegrableOn (fun x ↦ a x • f x) B μ :=
    memLp_one_iff_integrable.1 <| (ha.memLp.restrict B).smul
      (hf.memLp_restrict_ball (p := ENNReal.ofReal p₀) ENNReal.ofReal_ne_top x₀ r)
  have haf : Integrable (fun x ↦ a x • f x) μ :=
    (integrableOn_iff_integrable_of_support_subset
      (Function.support_subset_iff'.2 fun x hx ↦ by simp [ha.eq_zero_of_notMem_ball hx])).1 hon
  refine ⟨haf, ?_⟩
  set c := ⨍ y in B, f y ∂μ
  have hcompl : ∀ x ∉ B, a x • (f x - c) = 0 := fun x hx ↦ by simp [ha.eq_zero_of_notMem_ball hx]
  have ha_lp : (∫⁻ x in B, ‖a x‖ₑ ^ q₀ ∂μ) ^ (1 / q₀) ≤ (μ B) ^ (q₀⁻¹ - 1) := by
    rw [← eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hq₁).ne' hq.ne
      ha.integrableOn.aestronglyMeasurable]
    exact (eLpNorm_restrict_le a q μ B).trans ha.eLpNorm_le
  have hf_lp : (∫⁻ x in B, ‖f x - c‖ₑ ^ p₀ ∂μ) ^ (1 / p₀) ≤
      (μ B) ^ p₀⁻¹ * ((C : ℝ≥0∞) * TauCeti.bmoSeminorm f μ) := by
    have havg : ∫⁻ x in B, ‖f x - c‖ₑ ^ p₀ ∂μ ≤
        μ B * ((C₀ : ℝ≥0∞) * TauCeti.bmoSeminorm f μ ^ p₀) := by
      rw [← measure_mul_setLAverage _ ha.measure_ball_ne_top]
      gcongr; exact hJN hf.locallyIntegrable x₀ r
    have hp₀_inv_nn : 0 ≤ p₀⁻¹ := inv_nonneg.2 hp₀_pos.le
    calc (∫⁻ x in B, ‖f x - c‖ₑ ^ p₀ ∂μ) ^ (1 / p₀)
        ≤ (μ B * ((C₀ : ℝ≥0∞) * TauCeti.bmoSeminorm f μ ^ p₀)) ^ p₀⁻¹ := by
          rw [one_div]; exact ENNReal.rpow_le_rpow havg hp₀_inv_nn
      _ = (μ B) ^ p₀⁻¹ * ((C₀ : ℝ≥0∞) ^ p₀⁻¹ * TauCeti.bmoSeminorm f μ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀_inv_nn, ENNReal.mul_rpow_of_nonneg _ _ hp₀_inv_nn,
            ← ENNReal.rpow_mul, mul_inv_cancel₀ hp₀_pos.ne', ENNReal.rpow_one]
      _ ≤ (μ B) ^ p₀⁻¹ * ((C : ℝ≥0∞) * TauCeti.bmoSeminorm f μ) := by
          gcongr
          rw [← ENNReal.coe_rpow_of_nonneg _ hp₀_inv_nn]
          exact_mod_cast le_add_of_nonneg_right zero_le_one
  have hf_meas : AEMeasurable (fun x ↦ ‖f x - c‖ₑ) (μ.restrict B) :=
    (hf.locallyIntegrable.aestronglyMeasurable.restrict.sub aestronglyMeasurable_const).eNorm
  calc ‖∫ x, a x • f x ∂μ‖ₑ
      = ‖∫ x in B, a x • (f x - c) ∂μ‖ₑ := by
          rw [← ha.isHardyAtom.integral_smul_sub_const haf c,
            ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    _ ≤ ∫⁻ x in B, ((fun x ↦ ‖a x‖ₑ) * fun x ↦ ‖f x - c‖ₑ) x ∂μ :=
          (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun _ ↦ eNorm_smul _ _)
    _ ≤ (∫⁻ x in B, ‖a x‖ₑ ^ q₀ ∂μ) ^ (1 / q₀) * (∫⁻ x in B, ‖f x - c‖ₑ ^ p₀ ∂μ) ^ (1 / p₀) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict B) hconj
            ha.integrableOn.aestronglyMeasurable.eNorm hf_meas
    _ ≤ (μ B) ^ (q₀⁻¹ - 1) * ((μ B) ^ p₀⁻¹ * ((C : ℝ≥0∞) * TauCeti.bmoSeminorm f μ)) := by gcongr
    _ = (C : ℝ≥0∞) * TauCeti.bmoSeminorm f μ := by
          rw [← mul_assoc, ← ENNReal.rpow_add _ _ ha.measure_ball_ne_zero ha.measure_ball_ne_top]
          have hexp : q₀⁻¹ - 1 + p₀⁻¹ = 0 := by linarith [hconj.inv_add_inv_eq_one]
          rw [hexp, ENNReal.rpow_zero, one_mul]

end PairingEuclidean

section ConverseRecovery

section OscillationSignDef

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The explicit centered sign test `(1, ∞)`-atom on `B = Metric.ball x₀ r` dualizing the mean
oscillation of `f : X → ℝ` on `B`:
`a(x) = (2 μ(B))⁻¹ 1_B(x) (sgn(f(x) - f_B) - ⨍_B sgn(f - f_B))`, where `sgn(t) = 1` for `0 ≤ t`
and `-1` for `t < 0`. -/
noncomputable def oscillationSignAtom (μ : Measure X) (x₀ : X) (r : ℝ) (f : X → ℝ) : X → ℝ :=
  (Metric.ball x₀ r).indicator fun x ↦
    (2 * μ.real (Metric.ball x₀ r))⁻¹ *
      ((if 0 ≤ f x - ⨍ y in Metric.ball x₀ r, f y ∂μ then (1 : ℝ) else -1) -
        ⨍ z in Metric.ball x₀ r,
          (if 0 ≤ f z - ⨍ y in Metric.ball x₀ r, f y ∂μ then (1 : ℝ) else -1) ∂μ)

/-- Definitional unfolding of `MeasureTheory.oscillationSignAtom`. -/
theorem oscillationSignAtom_def (μ : Measure X) (x₀ : X) (r : ℝ) (f : X → ℝ) :
    oscillationSignAtom μ x₀ r f =
      (Metric.ball x₀ r).indicator fun x ↦
        (2 * μ.real (Metric.ball x₀ r))⁻¹ *
          ((if 0 ≤ f x - ⨍ y in Metric.ball x₀ r, f y ∂μ then (1 : ℝ) else -1) -
            ⨍ z in Metric.ball x₀ r,
              (if 0 ≤ f z - ⨍ y in Metric.ball x₀ r, f y ∂μ then (1 : ℝ) else -1) ∂μ) := (rfl)

/-- Pointwise definitional unfolding of `MeasureTheory.oscillationSignAtom`. -/
theorem oscillationSignAtom_apply (μ : Measure X) (x₀ : X) (r : ℝ) (f : X → ℝ) (x : X) :
    oscillationSignAtom μ x₀ r f x =
      (Metric.ball x₀ r).indicator (fun w ↦
        (2 * μ.real (Metric.ball x₀ r))⁻¹ *
          ((if 0 ≤ f w - ⨍ y in Metric.ball x₀ r, f y ∂μ then (1 : ℝ) else -1) -
            ⨍ z in Metric.ball x₀ r,
              (if 0 ≤ f z - ⨍ y in Metric.ball x₀ r, f y ∂μ then (1 : ℝ) else -1) ∂μ)) x :=
  congrFun (oscillationSignAtom_def μ x₀ r f) x

/-- `MeasureTheory.oscillationSignAtom` vanishes outside `Metric.ball x₀ r`. -/
@[simp]
theorem oscillationSignAtom_of_notMem_ball {μ : Measure X} {x₀ : X} {r : ℝ} {f : X → ℝ} {x : X}
    (hx : x ∉ Metric.ball x₀ r) :
    oscillationSignAtom μ x₀ r f x = 0 := by
  rw [oscillationSignAtom_apply, Set.indicator_of_notMem hx]

/-- Supremum of `‖∫ x, a x * f x ∂μ‖ₑ` over `(1, ∞)`-atoms is at most `TauCeti.bmoSeminorm f μ`. -/
theorem iSup_hardyAtom_top_le_bmoSeminorm {μ : Measure X} {f : X → ℝ}
    (hf : ∀ x₀ r, 0 < r → μ (Metric.ball x₀ r) ≠ 0 → μ (Metric.ball x₀ r) ≠ ∞ →
      IntegrableOn f (Metric.ball x₀ r) μ) :
    (⨆ a : {a : X → ℝ // IsHardyAtom μ ∞ a}, ‖∫ x, a.1 x * f x ∂μ‖ₑ) ≤
      TauCeti.bmoSeminorm f μ :=
  iSup_le fun a ↦ (a.2.enorm_integral_smul_le_bmoSeminorm hf).2

end OscillationSignDef

section SubsetSignSpec

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}

private lemma subset_sign_atom_spec {x₀ : X} {r : ℝ} {S : Set X} {f : X → ℝ}
    (hr : 0 < r) (hB0 : μ (Metric.ball x₀ r) ≠ 0) (hBtop : μ (Metric.ball x₀ r) ≠ ∞)
    (hS_meas : MeasurableSet S) (hSB : S ⊆ Metric.ball x₀ r) (hfS : IntegrableOn f S μ) :
    let aS : X → ℝ := S.indicator fun x ↦
      (2 * μ.real (Metric.ball x₀ r))⁻¹ *
        ((if 0 ≤ f x - ⨍ y in S, f y ∂μ then (1 : ℝ) else -1) -
          ⨍ z in S, (if 0 ≤ f z - ⨍ y in S, f y ∂μ then (1 : ℝ) else -1) ∂μ)
    IsHardyAtomOn μ ∞ x₀ r aS ∧
      ∫ x, aS x * f x ∂μ =
        (2 * μ.real (Metric.ball x₀ r))⁻¹ * ∫ x in S, |f x - ⨍ y in S, f y ∂μ| ∂μ := by
  intro aS
  set B := Metric.ball x₀ r
  set c := ⨍ y in S, f y ∂μ
  set g : X → ℝ := fun x ↦ if 0 ≤ f x - c then 1 else -1
  set g_S : ℝ := ⨍ z in S, g z ∂μ
  have hStop : μ S ≠ ∞ := ne_top_of_le_ne_top hBtop (measure_mono hSB)
  have hB_pos : 0 < μ.real B := ENNReal.toReal_pos hB0 hBtop
  have hg_bound : ∀ x, ‖g x‖ ≤ 1 := fun x ↦ by simp only [g]; split_ifs <;> norm_num
  have hg_int : IntegrableOn g S μ :=
    ⟨AEMeasurable.aestronglyMeasurable <|
        (Measurable.ite (measurableSet_Ici (a := (0 : ℝ)))
          (measurable_const (a := (1 : ℝ))) (measurable_const (a := (-1 : ℝ)))).comp_aemeasurable
          (hfS.aestronglyMeasurable.sub aestronglyMeasurable_const).aemeasurable,
      .restrict_of_bounded 1 hStop.lt_top (Eventually.of_forall hg_bound)⟩
  have hgS_le : |g_S| ≤ 1 := by
    rw [← Real.norm_eq_abs, ← ENNReal.ofReal_le_one, ofReal_norm]
    exact (TauCeti.enorm_setAverage_le_setLAverage μ g S).trans <|
      (laverage_le_essSup _).trans <| essSup_le_of_ae_le 1 <| Eventually.of_forall fun z ↦ by
        simpa [← ofReal_norm] using ENNReal.ofReal_le_one.2 (hg_bound z)
  have ha_int_S : IntegrableOn aS S μ := by
    rw [integrableOn_indicator_iff hS_meas.nullMeasurableSet, Set.inter_self]
    exact (hg_int.sub (integrableOn_const hStop)).const_mul (2 * μ.real B)⁻¹
  have ha_int : Integrable aS μ :=
    (integrableOn_iff_integrable_of_support_subset
      (Function.support_subset_iff'.2 fun x hx ↦ Set.indicator_of_notMem hx _)).1 ha_int_S
  have hcomplS : ∀ x ∉ S, aS x = 0 := fun x hx ↦ Set.indicator_of_notMem hx _
  have hcomplB : ∀ x ∉ B, aS x = 0 := fun x hx ↦ hcomplS x fun hxS ↦ hx (hSB hxS)
  have ha_zero_S : ∫ x in S, aS x ∂μ = 0 := by
    rw [setIntegral_indicator hS_meas, Set.inter_self, integral_const_mul,
      setAverage_sub_setAverage hStop g, mul_zero]
  have ha_atom : IsHardyAtomOn μ ∞ x₀ r aS := by
    rw [isHardyAtomOn_top_iff]
    refine ⟨hr, hB0, hBtop, hcomplB, ?_, ha_int.integrableOn, ?_⟩
    · rw [eLpNorm_exponent_top ha_int.aestronglyMeasurable, ← ofReal_measureReal hBtop,
        ← ENNReal.ofReal_inv_of_pos hB_pos]
      refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ S
      · have haS_x : aS x = (2 * μ.real B)⁻¹ * (g x - g_S) := Set.indicator_of_mem hx _
        have hdiff : |g x - g_S| ≤ 2 :=
          (abs_sub _ _).trans (by linarith [Real.norm_eq_abs (g x) ▸ hg_bound x])
        rw [haS_x, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (mul_pos two_pos hB_pos)]
        calc (2 * μ.real B)⁻¹ * |g x - g_S| ≤ (2 * μ.real B)⁻¹ * 2 := by gcongr
          _ = (μ.real B)⁻¹ := by field_simp [hB_pos.ne']
      · simp [aS, hx, hB_pos.le]
    · rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcomplB,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hcomplS, ha_zero_S]
  refine ⟨ha_atom, ?_⟩
  have hafS_int : IntegrableOn (fun x ↦ aS x * f x) S μ :=
    hfS.smul_of_top_right (ha_atom.memLp.restrict S)
  have hsub_int : IntegrableOn (fun x ↦ f x - c) S μ := hfS.sub (integrableOn_const hStop)
  have hgsign : ∀ x, g x * (f x - c) = |f x - c| := fun x ↦ by
    simp only [g]; split_ifs with hx
    · rw [one_mul, abs_of_nonneg hx]
    · rw [neg_one_mul, abs_of_neg (not_le.1 hx)]
  have hcongr : EqOn (fun x ↦ aS x * (f x - c))
      (fun x ↦ (2 * μ.real B)⁻¹ * (|f x - c| - g_S * (f x - c))) S := fun x hx ↦ by
    have haS_x : aS x = (2 * μ.real B)⁻¹ * (g x - g_S) := Set.indicator_of_mem hx _
    change aS x * (f x - c) = (2 * μ.real B)⁻¹ * (|f x - c| - g_S * (f x - c))
    rw [haS_x, ← hgsign x]; ring
  have hshiftS : ∫ x in S, aS x * f x ∂μ = ∫ x in S, aS x * (f x - c) ∂μ := by
    rw [show (fun x ↦ aS x * (f x - c)) = fun x ↦ aS x * f x - aS x * c from
      funext fun x ↦ mul_sub (aS x) (f x) c, integral_sub hafS_int (ha_int_S.mul_const c),
      integral_mul_const, ha_zero_S, zero_mul, sub_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by simp [hcomplS x hx]),
    hshiftS, setIntegral_congr_fun hS_meas hcongr, integral_const_mul,
    integral_sub hsub_int.abs (hsub_int.const_mul g_S), integral_const_mul,
    setAverage_sub_setAverage hStop f, mul_zero, sub_zero]

end SubsetSignSpec

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X}

/-- Whenever `0 < r`, `0 < μ (Metric.ball x₀ r) < ∞`, and `f` is integrable on `Metric.ball x₀ r`,
`MeasureTheory.oscillationSignAtom μ x₀ r f` is a `(1, ∞)`-atom supported on `Metric.ball x₀ r`. -/
theorem isHardyAtomOn_oscillationSignAtom {x₀ : X} {r : ℝ} {f : X → ℝ} (hr : 0 < r)
    (hB0 : μ (Metric.ball x₀ r) ≠ 0) (hBtop : μ (Metric.ball x₀ r) ≠ ∞)
    (hf : IntegrableOn f (Metric.ball x₀ r) μ) :
    IsHardyAtomOn μ ∞ x₀ r (oscillationSignAtom μ x₀ r f) :=
  (subset_sign_atom_spec hr hB0 hBtop measurableSet_ball Subset.rfl hf).1

/-- Exact oscillation recovery identity: pairing `MeasureTheory.oscillationSignAtom μ x₀ r f`
against `f` equals half the real ball oscillation `(2 * μ.real B)⁻¹ * ∫ x in B, |f x - f_B| ∂μ`. -/
theorem integral_oscillationSignAtom_mul {x₀ : X} {r : ℝ} {f : X → ℝ} (hr : 0 < r)
    (hB0 : μ (Metric.ball x₀ r) ≠ 0) (hBtop : μ (Metric.ball x₀ r) ≠ ∞)
    (hf : IntegrableOn f (Metric.ball x₀ r) μ) :
    ∫ x, oscillationSignAtom μ x₀ r f x * f x ∂μ =
      (2 * μ.real (Metric.ball x₀ r))⁻¹ *
        ∫ x in Metric.ball x₀ r, |f x - ⨍ y in Metric.ball x₀ r, f y ∂μ| ∂μ :=
  (subset_sign_atom_spec hr hB0 hBtop measurableSet_ball Subset.rfl hf).2

/-- In `ℝ≥0∞`, the mean oscillation of `f` on `B = Metric.ball x₀ r` equals twice the extended norm
of its pairing against `MeasureTheory.oscillationSignAtom μ x₀ r f`. -/
theorem setLAverage_enorm_sub_setAverage_eq_two_mul_oscillationSignAtom {x₀ : X} {r : ℝ}
    {f : X → ℝ} (hr : 0 < r) (hB0 : μ (Metric.ball x₀ r) ≠ 0)
    (hBtop : μ (Metric.ball x₀ r) ≠ ∞) (hf : IntegrableOn f (Metric.ball x₀ r) μ) :
    ⨍⁻ x in Metric.ball x₀ r, ‖f x - ⨍ y in Metric.ball x₀ r, f y ∂μ‖ₑ ∂μ =
      2 * ‖∫ x, oscillationSignAtom μ x₀ r f x * f x ∂μ‖ₑ := by
  have hB_pos : 0 < μ.real (Metric.ball x₀ r) := ENNReal.toReal_pos hB0 hBtop
  have hsub_int : IntegrableOn (fun x ↦ f x - ⨍ y in Metric.ball x₀ r, f y ∂μ)
      (Metric.ball x₀ r) μ := hf.sub (integrableOn_const hBtop)
  have hint_nn : 0 ≤ ∫ x in Metric.ball x₀ r, |f x - ⨍ y in Metric.ball x₀ r, f y ∂μ| ∂μ :=
    integral_nonneg fun _ ↦ abs_nonneg _
  have hpair := integral_oscillationSignAtom_mul hr hB0 hBtop hf
  have hpair_nn : 0 ≤ ∫ x, oscillationSignAtom μ x₀ r f x * f x ∂μ := by rw [hpair]; positivity
  rw [TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm hsub_int, setAverage_eq, smul_eq_mul,
    ← ofReal_norm, Real.norm_of_nonneg hpair_nn, hpair, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul zero_le_two]
  simp_rw [Real.norm_eq_abs]
  congr 1; field_simp [hB_pos.ne']

/-- **Local converse oscillation bound**: if `|∫ x, a x * f x ∂μ| ≤ M` for every scalar
`(1, ∞)`-atom `a`, then on every open ball `B = Metric.ball x₀ r` of finite positive measure where
`f` is integrable, `⨍⁻ x in B, ‖f x - f_B‖ₑ ∂μ ≤ ENNReal.ofReal (2 * M)`. -/
theorem setLAverage_enorm_sub_setAverage_le_of_hardyAtom_top_le {x₀ : X} {r M : ℝ} {f : X → ℝ}
    (hr : 0 < r) (hB0 : μ (Metric.ball x₀ r) ≠ 0) (hBtop : μ (Metric.ball x₀ r) ≠ ∞)
    (hf : IntegrableOn f (Metric.ball x₀ r) μ)
    (hM : ∀ a : X → ℝ, IsHardyAtom μ ∞ a → |∫ x, a x * f x ∂μ| ≤ M) :
    ⨍⁻ x in Metric.ball x₀ r, ‖f x - ⨍ y in Metric.ball x₀ r, f y ∂μ‖ₑ ∂μ ≤
      ENNReal.ofReal (2 * M) := by
  rw [setLAverage_enorm_sub_setAverage_eq_two_mul_oscillationSignAtom hr hB0 hBtop hf,
    ← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (hM _ (isHardyAtomOn_oscillationSignAtom hr hB0 hBtop hf).isHardyAtom) zero_le_two)

/-- `TauCeti.bmoSeminorm f μ` is at most twice the supremum of `‖∫ x, a x * f x ∂μ‖ₑ` over all
real `(1, ∞)`-atoms. -/
theorem bmoSeminorm_le_two_mul_iSup_hardyAtom_top {f : X → ℝ}
    (hf : ∀ x₀ r, 0 < r → μ (Metric.ball x₀ r) ≠ 0 → μ (Metric.ball x₀ r) ≠ ∞ →
      IntegrableOn f (Metric.ball x₀ r) μ) :
    TauCeti.bmoSeminorm f μ ≤
      2 * ⨆ a : {a : X → ℝ // IsHardyAtom μ ∞ a}, ‖∫ x, a.1 x * f x ∂μ‖ₑ := by
  refine TauCeti.bmoSeminorm_le fun x₀ r ↦ ?_
  rcases le_or_gt r 0 with hr | hr
  · simp [Metric.ball_eq_empty.2 hr]
  rcases eq_or_ne (μ (Metric.ball x₀ r)) 0 with hB0 | hB0
  · simp [Measure.restrict_eq_zero.2 hB0]
  rcases eq_or_ne (μ (Metric.ball x₀ r)) ∞ with hBtop | hBtop
  · simp [setLAverage_eq, hBtop]
  have hfB := hf x₀ r hr hB0 hBtop
  rw [setLAverage_enorm_sub_setAverage_eq_two_mul_oscillationSignAtom hr hB0 hBtop hfB]
  gcongr
  exact le_iSup (fun a : {a : X → ℝ // IsHardyAtom μ ∞ a} ↦ ‖∫ x, a.1 x * f x ∂μ‖ₑ)
    ⟨oscillationSignAtom μ x₀ r f, (isHardyAtomOn_oscillationSignAtom hr hB0 hBtop hfB).isHardyAtom⟩

/-- **Global converse BMO seminorm bound**: if `f : X → ℝ` is integrable on every open ball of
finite positive measure and pairs boundedly (`≤ M`) against all real `(1, ∞)`-atoms, then
`TauCeti.bmoSeminorm f μ ≤ ENNReal.ofReal (2 * M)`. -/
theorem bmoSeminorm_le_of_hardyAtom_top_le {M : ℝ} {f : X → ℝ}
    (hf : ∀ x₀ r, 0 < r → μ (Metric.ball x₀ r) ≠ 0 → μ (Metric.ball x₀ r) ≠ ∞ →
      IntegrableOn f (Metric.ball x₀ r) μ)
    (hM : ∀ a : X → ℝ, IsHardyAtom μ ∞ a → |∫ x, a x * f x ∂μ| ≤ M) :
    TauCeti.bmoSeminorm f μ ≤ ENNReal.ofReal (2 * M) :=
  (bmoSeminorm_le_two_mul_iSup_hardyAtom_top hf).trans <| by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    gcongr
    exact iSup_le fun a ↦ by
      rw [← ofReal_norm, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (hM a.1 a.2)

/-- **Two-sided Fefferman–Stein atomic seminorm equivalence** for `TauCeti.bmoSeminorm`. -/
theorem bmoSeminorm_equiv_iSup_hardyAtom_top {f : X → ℝ}
    (hf : ∀ x₀ r, 0 < r → μ (Metric.ball x₀ r) ≠ 0 → μ (Metric.ball x₀ r) ≠ ∞ →
      IntegrableOn f (Metric.ball x₀ r) μ) :
    (⨆ a : {a : X → ℝ // IsHardyAtom μ ∞ a}, ‖∫ x, a.1 x * f x ∂μ‖ₑ) ≤
        TauCeti.bmoSeminorm f μ ∧
      TauCeti.bmoSeminorm f μ ≤
        2 * ⨆ a : {a : X → ℝ // IsHardyAtom μ ∞ a}, ‖∫ x, a.1 x * f x ∂μ‖ₑ :=
  ⟨iSup_hardyAtom_top_le_bmoSeminorm hf, bmoSeminorm_le_two_mul_iSup_hardyAtom_top hf⟩

/-- On any pseudometric measure space with measurable open balls, if `f : X → ℝ` is integrable on
open balls of finite positive measure, `TauCeti.MemBMO f μ` holds iff `f` is locally integrable and
pairs boundedly against all real `(1, ∞)`-atoms. -/
theorem memBMO_iff_locallyIntegrable_and_exists_hardyAtom_top_le_of_ball {f : X → ℝ}
    (hf_ball : ∀ x₀ r, 0 < r → μ (Metric.ball x₀ r) ≠ 0 → μ (Metric.ball x₀ r) ≠ ∞ →
      IntegrableOn f (Metric.ball x₀ r) μ) :
    TauCeti.MemBMO f μ ↔
      LocallyIntegrable f μ ∧
        ∃ M ≥ 0, ∀ a : X → ℝ, IsHardyAtom μ ∞ a → |∫ x, a x * f x ∂μ| ≤ M := by
  rw [TauCeti.memBMO_iff]
  refine and_congr_right fun _ ↦ ⟨fun hbmo ↦ ?_, fun ⟨M, _, hM⟩ ↦ ?_⟩
  · refine ⟨(TauCeti.bmoSeminorm f μ).toReal, ENNReal.toReal_nonneg, fun a ha ↦ ?_⟩
    simpa [Real.norm_eq_abs] using ha.norm_integral_smul_le_toReal_bmoSeminorm hf_ball hbmo.ne
  · exact (bmoSeminorm_le_of_hardyAtom_top_le hf_ball hM).trans_lt ENNReal.ofReal_lt_top

private lemma integrableOn_ball_of_locallyIntegrable_and_hardyAtom_le [SecondCountableTopology X]
    {f : X → ℝ} (hf : LocallyIntegrable f μ) {M : ℝ}
    (hM : ∀ a : X → ℝ, IsHardyAtom μ ∞ a → |∫ x, a x * f x ∂μ| ≤ M)
    {x₀ : X} {r : ℝ} (hr : 0 < r) (hB0 : μ (Metric.ball x₀ r) ≠ 0)
    (hBtop : μ (Metric.ball x₀ r) ≠ ∞) :
    IntegrableOn f (Metric.ball x₀ r) μ := by
  set B := Metric.ball x₀ r
  have hB_pos : 0 < μ.real B := ENNReal.toReal_pos hB0 hBtop
  have hfm : AEStronglyMeasurable f μ := hf.aestronglyMeasurable
  set f₀ : X → ℝ := hfm.mk f
  have hf_ae : f =ᵐ[μ] f₀ := hfm.ae_eq_mk
  have hf₀_meas : Measurable f₀ := hfm.stronglyMeasurable_mk.measurable
  suffices hf₀_int : IntegrableOn f₀ B μ from hf₀_int.congr_fun_ae hf_ae.symm.restrict
  have hM_f₀ : ∀ a : X → ℝ, IsHardyAtom μ ∞ a → |∫ x, a x * f₀ x ∂μ| ≤ M := fun a ha ↦ by
    rw [integral_congr_ae (hf_ae.symm.mono fun x hx ↦ congrArg (a x * ·) hx)]; exact hM a ha
  set E : ℕ → Set X := fun N ↦ B ∩ {x | |f₀ x| ≤ (N : ℝ)}
  have hE_meas : ∀ N, MeasurableSet (E N) := fun N ↦
    measurableSet_ball.inter (measurableSet_le (continuous_abs.measurable.comp hf₀_meas)
      measurable_const)
  have hE_sub : ∀ N, E N ⊆ B := fun _ ↦ Set.inter_subset_left
  have hE_mono : Monotone E := fun _ _ h12 _ hx ↦
    ⟨hx.1, le_trans (a := |f₀ _|) hx.2 (Nat.cast_le.2 h12)⟩
  have hE_iUnion : ⋃ N : ℕ, E N = B := by
    ext x; simp only [E, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨_, hxB, _⟩ ↦ hxB, fun hxB ↦ ⟨⌈|f₀ x|⌉₊, hxB, Nat.le_ceil _⟩⟩
  have hE_top : ∀ N, μ (E N) ≠ ∞ := fun N ↦ ne_top_of_le_ne_top hBtop (measure_mono (hE_sub N))
  have hE_int : ∀ N, IntegrableOn f₀ (E N) μ := fun N ↦
    Measure.integrableOn_of_bounded (hE_top N) hf₀_meas.aestronglyMeasurable
      ((ae_restrict_mem (hE_meas N)).mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx.2)
  have hosc_E : ∀ N, ∫ x in E N, |f₀ x - ⨍ y in E N, f₀ y ∂μ| ∂μ ≤ 2 * M * μ.real B := fun N ↦ by
    obtain ⟨haN, hpairN⟩ := subset_sign_atom_spec hr hB0 hBtop (hE_meas N) (hE_sub N) (hE_int N)
    have hbound := hM_f₀ _ haN.isHardyAtom
    have hnn : 0 ≤ (2 * μ.real B)⁻¹ * ∫ x in E N, |f₀ x - ⨍ y in E N, f₀ y ∂μ| ∂μ :=
      mul_nonneg (inv_nonneg.2 (mul_pos two_pos hB_pos).le) (integral_nonneg fun _ ↦ abs_nonneg _)
    rw [hpairN, abs_of_nonneg hnn] at hbound
    have hmul := mul_le_mul_of_nonneg_left hbound (mul_pos two_pos hB_pos).le
    rw [← mul_assoc, mul_inv_cancel₀ (mul_pos two_pos hB_pos).ne', one_mul] at hmul; linarith
  have htend : Tendsto (fun N ↦ μ (E N)) atTop (𝓝 (μ B)) := by
    simpa [Function.comp_def, hE_iUnion] using tendsto_measure_iUnion_atTop (μ := μ) hE_mono
  obtain ⟨N₀, hN₀_pos⟩ := (htend.eventually (lt_mem_nhds (pos_iff_ne_zero.2 hB0))).exists
  have hN₀_real_pos : 0 < μ.real (E N₀) := ENNReal.toReal_pos hN₀_pos.ne' (hE_top N₀)
  set cN : ℕ → ℝ := fun N ↦ ⨍ y in E N, f₀ y ∂μ
  have hcN_le : ∀ N, N₀ ≤ N → |cN N| ≤ (N₀ : ℝ) + 2 * M * μ.real B / μ.real (E N₀) :=
    fun N hN ↦ by
      have hsubN : E N₀ ⊆ E N := hE_mono hN
      have htri : |cN N| ≤ |cN N₀| + |cN N₀ - cN N| := by
        calc |cN N| = |cN N₀ - (cN N₀ - cN N)| := by ring_nf
          _ ≤ |cN N₀| + |cN N₀ - cN N| := abs_sub _ _
      have hcN₀ : |cN N₀| ≤ (N₀ : ℝ) := by
        have h : ‖cN N₀‖ₑ ≤ ENNReal.ofReal (N₀ : ℝ) :=
          (TauCeti.enorm_setAverage_le_setLAverage μ f₀ (E N₀)).trans <|
            (laverage_le_essSup _).trans <| essSup_le_of_ae_le _ <|
              (ae_restrict_mem (hE_meas N₀)).mono fun _ hx ↦ by
                simpa [← ofReal_norm, Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal hx.2
        rw [← ofReal_norm, Real.norm_eq_abs] at h
        exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg N₀)).1 h
      have hN_real_pos : 0 < μ.real (E N) :=
        hN₀_real_pos.trans_le (ENNReal.toReal_mono (hE_top N) (measure_mono hsubN))
      have hdiff : |cN N₀ - cN N| ≤ 2 * M * μ.real B / μ.real (E N₀) := by
        have hsub_le := TauCeti.norm_setAverage_sub_le_of_subset hsubN hN₀_pos.ne' (hE_top N)
          (hE_int N) (cN N)
        simp_rw [Real.norm_eq_abs] at hsub_le
        calc |cN N₀ - cN N|
            ≤ μ.real (E N) / μ.real (E N₀) * ⨍ x in E N, |f₀ x - cN N| ∂μ := hsub_le
          _ = (∫ x in E N, |f₀ x - cN N| ∂μ) / μ.real (E N₀) := by
                rw [setAverage_eq, smul_eq_mul]; field_simp [hN_real_pos.ne', hN₀_real_pos.ne']
          _ ≤ 2 * M * μ.real B / μ.real (E N₀) := by gcongr; exact hosc_E N
      linarith
  set K : ℝ := 2 * M * μ.real B + μ.real B * ((N₀ : ℝ) + 2 * M * μ.real B / μ.real (E N₀))
  have hlint_E : ∀ N, N₀ ≤ N → ∫⁻ x in E N, ‖f₀ x‖ₑ ∂μ ≤ ENNReal.ofReal K := fun N hN ↦ by
    have hsubN_abs : IntegrableOn (fun x ↦ |f₀ x - cN N|) (E N) μ :=
      ((hE_int N).sub (integrableOn_const (hE_top N))).abs
    have htri_int : ∫ x in E N, |f₀ x| ∂μ ≤ ∫ x in E N, (|f₀ x - cN N| + |cN N|) ∂μ :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (hsubN_abs.add (integrableOn_const (hE_top N)))
        (Eventually.of_forall fun x ↦ by
          calc |f₀ x| = |(f₀ x - cN N) + cN N| := by ring_nf
            _ ≤ |f₀ x - cN N| + |cN N| := abs_add_le _ _)
    rw [integral_add hsubN_abs (integrableOn_const (hE_top N)), setIntegral_const,
      smul_eq_mul] at htri_int
    have h2 : μ.real (E N) * |cN N| ≤
        μ.real B * ((N₀ : ℝ) + 2 * M * μ.real B / μ.real (E N₀)) :=
      mul_le_mul (ENNReal.toReal_mono hBtop (measure_mono (hE_sub N)))
        (hcN_le N hN) (abs_nonneg _) hB_pos.le
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hE_int N)]
    simp_rw [Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (by linarith [hosc_E N])
  have hind_meas : ∀ k : ℕ, Measurable ((E (N₀ + k)).indicator fun x ↦ ‖f₀ x‖ₑ) := fun k ↦
    hf₀_meas.eNorm.indicator (hE_meas (N₀ + k))
  have hind_mono : Monotone (fun k : ℕ ↦ (E (N₀ + k)).indicator fun x ↦ ‖f₀ x‖ₑ) :=
    fun _ _ hk x ↦ Set.indicator_le_indicator_of_subset (hE_mono (Nat.add_le_add_left hk N₀))
      (fun _ ↦ zero_le) x
  have hiSup_eq : (fun x ↦ ⨆ k : ℕ, (E (N₀ + k)).indicator (fun y ↦ ‖f₀ y‖ₑ) x) =
      B.indicator fun y ↦ ‖f₀ y‖ₑ := by
    ext x; by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB]
      refine le_antisymm (iSup_le fun k ↦ by by_cases hxE : x ∈ E (N₀ + k) <;> simp [hxE]) ?_
      let k₀ : ℕ := ⌈|f₀ x|⌉₊
      have hmem : x ∈ E (N₀ + k₀) :=
        ⟨hxB, (Nat.le_ceil |f₀ x|).trans (Nat.cast_le.2 (Nat.le_add_left k₀ N₀))⟩
      exact le_iSup_of_le k₀ (by simp [hmem])
    · rw [Set.indicator_of_notMem hxB, ENNReal.iSup_eq_zero]
      exact fun _ ↦ Set.indicator_of_notMem (fun hxE ↦ hxB (hE_sub _ hxE)) _
  have hlint_B : ∫⁻ x in B, ‖f₀ x‖ₑ ∂μ ≤ ENNReal.ofReal K := by
    rw [← lintegral_indicator measurableSet_ball, ← hiSup_eq, lintegral_iSup hind_meas hind_mono]
    exact iSup_le fun k ↦ (lintegral_indicator (hE_meas (N₀ + k)) _).trans_le
      (hlint_E (N₀ + k) (Nat.le_add_right N₀ k))
  exact ⟨hf₀_meas.aestronglyMeasurable, hlint_B.trans_lt ENNReal.ofReal_lt_top⟩

/-- **Atomic characterization of `TauCeti.MemBMO`** on any second-countable pseudometric space with
measurable open balls: a real-valued function `f : X → ℝ` belongs to `BMO(μ)` if and only if `f` is
locally integrable and pairs boundedly against every real `(1, ∞)`-atom. -/
theorem memBMO_iff_locallyIntegrable_and_exists_hardyAtom_top_le [SecondCountableTopology X]
    {f : X → ℝ} :
    TauCeti.MemBMO f μ ↔
      LocallyIntegrable f μ ∧
        ∃ M ≥ 0, ∀ a : X → ℝ, IsHardyAtom μ ∞ a → |∫ x, a x * f x ∂μ| ≤ M := by
  rw [TauCeti.memBMO_iff]
  refine and_congr_right fun hf_loc ↦ ⟨fun hbmo ↦ ?_, fun ⟨M, _, hM⟩ ↦ ?_⟩
  · have hbmo_mem : TauCeti.MemBMO f μ := TauCeti.memBMO_iff.2 ⟨hf_loc, hbmo⟩
    refine ⟨(TauCeti.bmoSeminorm f μ).toReal, ENNReal.toReal_nonneg, fun a ha ↦ ?_⟩
    simpa [Real.norm_eq_abs] using ha.norm_integral_smul_le_toReal_bmoSeminorm_of_memBMO hbmo_mem
  · exact (bmoSeminorm_le_of_hardyAtom_top_le
      (fun _ _ hr hB0 hBtop ↦
        integrableOn_ball_of_locallyIntegrable_and_hardyAtom_le hf_loc hM hr hB0 hBtop)
      hM).trans_lt ENNReal.ofReal_lt_top

/-- **Two-sided Fefferman–Stein atomic seminorm equivalence** for any locally integrable
`f : X → ℝ` on a second-countable pseudometric measure space with measurable open balls. -/
theorem bmoSeminorm_equiv_iSup_hardyAtom_top_of_locallyIntegrable [SecondCountableTopology X]
    {f : X → ℝ} (hf : LocallyIntegrable f μ) :
    (⨆ a : {a : X → ℝ // IsHardyAtom μ ∞ a}, ‖∫ x, a.1 x * f x ∂μ‖ₑ) ≤
        TauCeti.bmoSeminorm f μ ∧
      TauCeti.bmoSeminorm f μ ≤
        2 * ⨆ a : {a : X → ℝ // IsHardyAtom μ ∞ a}, ‖∫ x, a.1 x * f x ∂μ‖ₑ := by
  set S : ℝ≥0∞ := ⨆ a : {a : X → ℝ // IsHardyAtom μ ∞ a}, ‖∫ x, a.1 x * f x ∂μ‖ₑ
  refine ⟨?_, ?_⟩
  · rcases eq_or_ne (TauCeti.bmoSeminorm f μ) ∞ with htop | htop
    · exact htop ▸ le_top
    · have hbmo : TauCeti.MemBMO f μ := TauCeti.memBMO_iff.2 ⟨hf, htop.lt_top⟩
      exact iSup_le fun a ↦ (a.2.enorm_integral_smul_le_bmoSeminorm_of_memBMO hbmo).2
  · rcases eq_or_ne S ∞ with hStop | hStop
    · rw [hStop, ENNReal.mul_top two_ne_zero]; exact le_top
    · have hM : ∀ a : X → ℝ, IsHardyAtom μ ∞ a → |∫ x, a x * f x ∂μ| ≤ S.toReal := fun a ha ↦
        Real.norm_eq_abs _ ▸ toReal_eNorm (∫ x, a x * f x ∂μ) ▸ ENNReal.toReal_mono hStop
          (le_iSup (fun b : {b : X → ℝ // IsHardyAtom μ ∞ b} ↦ ‖∫ x, b.1 x * f x ∂μ‖ₑ) ⟨a, ha⟩)
      exact bmoSeminorm_le_two_mul_iSup_hardyAtom_top fun _ _ hr hB0 hBtop ↦
        integrableOn_ball_of_locallyIntegrable_and_hardyAtom_le hf hM hr hB0 hBtop

end ConverseRecovery

end BMODuality

end MeasureTheory
