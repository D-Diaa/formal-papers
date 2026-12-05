module

public import PaperLib.MeasureTheory.Geometric.MetricCurrent.CurveCurrent
import PaperLib.MeasureTheory.Geometric.MetricCurrent.KuratowskiLift
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Positivity

/-!
# The Paolini-Stepanov Curve-Measure Decomposition of Boundaryless One-Currents

This module formulates Paolini-Stepanov curve-measure families
`PaperLib.MeasureTheory.IsPaoliniStepanovFamily` and
`PaperLib.MeasureTheory.HasPaoliniStepanovDecomposition` for one-dimensional Ambrosio-Kirchheim
metric currents, establishes structural properties, base-case witnesses ($T = 0$ and the planar
loop `unitSquareCurrent`), and the boundary-sharpness counterexample `unitIntervalCurrent` on
$\mathbb{R}$, proves the Paolini-Stepanov curve-measure decomposition theorem
`PaperLib.MeasureTheory.MetricCurrent1.exists_isPaoliniStepanovFamily` unconditionally from
standard Lean axioms, and deduces the boundaryless characterization, unit-length curve
representation, and minimal mass identity $\mu_T(E) = \mathbb{M}(T)$.

## Main definitions

- `PaperLib.MeasureTheory.IsPaoliniStepanovFamily`,
  `PaperLib.MeasureTheory.HasPaoliniStepanovDecomposition`: Paolini–Stepanov curve-measure families
  and decomposability predicates.
- `PaperLib.MeasureTheory.shiftedUnitSquareLoop`, `PaperLib.MeasureTheory.unitSquarePSMeasure`:
  planar unit-square loop decomposition witnesses.

## Main results

- Scaling and structural API: `PaperLib.MeasureTheory.IsPaoliniStepanovFamily.isFiniteMeasure`,
  `PaperLib.MeasureTheory.IsPaoliniStepanovFamily.isProbabilityMeasure_of_totalMass_eq_one`,
  `PaperLib.MeasureTheory.IsPaoliniStepanovFamily.isBoundaryless`,
  `PaperLib.MeasureTheory.IsPaoliniStepanovFamily.massMeasure_univ_eq_eTotalMass`,
  `PaperLib.MeasureTheory.IsPaoliniStepanovFamily.massMeasure_real_univ_eq_totalMass`,
  `PaperLib.MeasureTheory.IsPaoliniStepanovFamily.smul`,
  `PaperLib.MeasureTheory.HasPaoliniStepanovDecomposition.smul`.
- Base-case and sharpness results:
  `PaperLib.MeasureTheory.hasPaoliniStepanovDecomposition_zero`,
  `PaperLib.MeasureTheory.unitSquareCurrent_massMeasure_eq_lengthMeasure`,
  `PaperLib.MeasureTheory.isPaoliniStepanovFamily_unitSquareCurrent`,
  `PaperLib.MeasureTheory.hasPaoliniStepanovDecomposition_unitSquareCurrent`,
  `PaperLib.MeasureTheory.not_hasPaoliniStepanovDecomposition_unitIntervalCurrent`.
- Paolini-Stepanov decomposition theorem and corollaries:
  `PaperLib.MeasureTheory.MetricCurrent1.exists_isPaoliniStepanovFamily`,
  `PaperLib.MeasureTheory.MetricCurrent1.isBoundaryless_iff_hasPaoliniStepanovDecomposition`,
  `PaperLib.MeasureTheory.MetricCurrent1.exists_unitLengthCurveMeasure`,
  `PaperLib.MeasureTheory.MetricCurrent1.massMeasure_univ_eq_eTotalMass_of_isBoundaryless`,
  `PaperLib.MeasureTheory.MetricCurrent1.massMeasure_real_univ_eq_totalMass_of_isBoundaryless`.

## References

- E. Paolini and E. Stepanov, *Decomposition of acyclic normal currents in a metric space*,
  J. Funct. Anal. **263** (2012), no. 11, 3358–3390,
  <https://doi.org/10.1016/j.jfa.2012.08.009>.
- E. Paolini and E. Stepanov, *Structure of metric cycles and normal one-dimensional currents*,
  J. Funct. Anal. **264** (2013), no. 6, 1269–1295,
  <https://doi.org/10.1016/j.jfa.2012.12.007>.
- L. Ambrosio and B. Kirchheim, *Currents in metric spaces*, Acta Math. **185** (2000),
  no. 1, 1–80, <https://doi.org/10.1007/bf02392711>.
-/

namespace PaperLib.MeasureTheory

public section

universe u

open _root_.MeasureTheory ArcLengthCurve Filter Set TopologicalSpace
open scoped ENNReal Topology

section PaoliniStepanovFamily

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

variable [BorelSpace E]

/-- A sequence of Borel measures $\overline{\eta}_l$ ($l \in \mathbb{N}$) on `ArcLengthCurve E` is
a Paolini–Stepanov decomposition family for a $1$-current $T \in \mathcal{M}_1(E)$ if for every
$l > 0$: (1) $\overline{\eta}_l(\Theta(E)) = \mathbb{M}(T)$, (2) $T(\omega) = l^{-1} \int
\llbracket \gamma \rrbracket(\omega)\, d\overline{\eta}_l(\gamma)$, (3) $b_\# \overline{\eta}_l =
e_\# \overline{\eta}_l = \mu_T$, (4) $\mathbb{M}(\llbracket \gamma \rrbracket) = \ell(\gamma) = l$
a.e., and (5) all unit subcurve marginals coincide with $\overline{\eta}_1$. -/
@[expose] def IsPaoliniStepanovFamily (T : MetricCurrent1 E)
    (η : ℕ → Measure (ArcLengthCurve E)) : Prop :=
  (∀ l : ℕ, 0 < l →
    η l univ = T.eTotalMass ∧
    (∀ ω : MetricForm1 E, T ω = (l : ℝ)⁻¹ * ∫ γ, γ.toMetricCurrent1 ω ∂(η l)) ∧
    (Measure.map ArcLengthCurve.startPt (η l) = T.massMeasure ∧
      Measure.map ArcLengthCurve.endPt (η l) = T.massMeasure) ∧
    (∀ᵐ γ ∂(η l), γ.toMetricCurrent1.totalMass = (l : ℝ) ∧ γ.length = (l : ℝ))) ∧
  ArcLengthCurve.HasUnitSubcurveMarginals η

lemma isPaoliniStepanovFamily_iff (T : MetricCurrent1 E)
    (η : ℕ → Measure (ArcLengthCurve E)) :
    IsPaoliniStepanovFamily T η ↔
      (∀ l : ℕ, 0 < l →
        η l univ = T.eTotalMass ∧
        (∀ ω : MetricForm1 E, T ω = (l : ℝ)⁻¹ * ∫ γ, γ.toMetricCurrent1 ω ∂(η l)) ∧
        (Measure.map ArcLengthCurve.startPt (η l) = T.massMeasure ∧
          Measure.map ArcLengthCurve.endPt (η l) = T.massMeasure) ∧
        (∀ᵐ γ ∂(η l), γ.toMetricCurrent1.totalMass = (l : ℝ) ∧ γ.length = (l : ℝ))) ∧
      ArcLengthCurve.HasUnitSubcurveMarginals η := Iff.rfl

/-- A $1$-current $T \in \mathcal{M}_1(E)$ admits a Paolini–Stepanov decomposition if there exists
a Paolini–Stepanov family $(\overline{\eta}_l)$ representing $T$. -/
@[expose] def HasPaoliniStepanovDecomposition (T : MetricCurrent1 E) : Prop :=
  ∃ η : ℕ → Measure (ArcLengthCurve E), IsPaoliniStepanovFamily T η

lemma hasPaoliniStepanovDecomposition_iff (T : MetricCurrent1 E) :
    HasPaoliniStepanovDecomposition T ↔ ∃ η, IsPaoliniStepanovFamily T η := Iff.rfl

lemma IsPaoliniStepanovFamily.measure_univ {T : MetricCurrent1 E}
    {η : ℕ → Measure (ArcLengthCurve E)} (h : IsPaoliniStepanovFamily T η) {l : ℕ} (hl : 0 < l) :
    η l univ = T.eTotalMass := (h.1 l hl).1

lemma IsPaoliniStepanovFamily.eval_eq {T : MetricCurrent1 E}
    {η : ℕ → Measure (ArcLengthCurve E)} (h : IsPaoliniStepanovFamily T η) {l : ℕ} (hl : 0 < l)
    (ω : MetricForm1 E) : T ω = (l : ℝ)⁻¹ * ∫ γ, γ.toMetricCurrent1 ω ∂(η l) := (h.1 l hl).2.1 ω

lemma IsPaoliniStepanovFamily.map_startPt {T : MetricCurrent1 E}
    {η : ℕ → Measure (ArcLengthCurve E)} (h : IsPaoliniStepanovFamily T η) {l : ℕ} (hl : 0 < l) :
    Measure.map ArcLengthCurve.startPt (η l) = T.massMeasure := (h.1 l hl).2.2.1.1

lemma IsPaoliniStepanovFamily.map_endPt {T : MetricCurrent1 E}
    {η : ℕ → Measure (ArcLengthCurve E)} (h : IsPaoliniStepanovFamily T η) {l : ℕ} (hl : 0 < l) :
    Measure.map ArcLengthCurve.endPt (η l) = T.massMeasure := (h.1 l hl).2.2.1.2

lemma IsPaoliniStepanovFamily.ae_mass_and_length {T : MetricCurrent1 E}
    {η : ℕ → Measure (ArcLengthCurve E)} (h : IsPaoliniStepanovFamily T η) {l : ℕ} (hl : 0 < l) :
    ∀ᵐ γ ∂(η l), γ.toMetricCurrent1.totalMass = (l : ℝ) ∧ γ.length = (l : ℝ) := (h.1 l hl).2.2.2

lemma IsPaoliniStepanovFamily.ae_length_eq {T : MetricCurrent1 E}
    {η : ℕ → Measure (ArcLengthCurve E)} (h : IsPaoliniStepanovFamily T η) {l : ℕ} (hl : 0 < l) :
    ∀ᵐ γ ∂(η l), γ.length = (l : ℝ) := (h.ae_mass_and_length hl).mono fun _ hγ ↦ hγ.2

lemma IsPaoliniStepanovFamily.ae_totalMass_eq {T : MetricCurrent1 E}
    {η : ℕ → Measure (ArcLengthCurve E)} (h : IsPaoliniStepanovFamily T η) {l : ℕ} (hl : 0 < l) :
    ∀ᵐ γ ∂(η l), γ.toMetricCurrent1.totalMass = (l : ℝ) :=
  (h.ae_mass_and_length hl).mono fun _ hγ ↦ hγ.1

lemma IsPaoliniStepanovFamily.hasUnitSubcurveMarginals {T : MetricCurrent1 E}
    {η : ℕ → Measure (ArcLengthCurve E)} (h : IsPaoliniStepanovFamily T η) :
    ArcLengthCurve.HasUnitSubcurveMarginals η := h.2

/-- Every measure $\overline{\eta}_l$ ($l > 0$) in a Paolini–Stepanov family is finite. -/
theorem IsPaoliniStepanovFamily.isFiniteMeasure {T : MetricCurrent1 E}
    {η : ℕ → Measure (ArcLengthCurve E)} (h : IsPaoliniStepanovFamily T η) {l : ℕ} (hl : 0 < l) :
    IsFiniteMeasure (η l) := ⟨by rw [h.measure_univ hl]; exact T.eTotalMass_ne_top.lt_top⟩

/-- When $\mathbb{M}(T) = 1$, every measure $\overline{\eta}_l$ ($l > 0$) in a Paolini–Stepanov
family is a probability measure. -/
theorem IsPaoliniStepanovFamily.isProbabilityMeasure_of_totalMass_eq_one {T : MetricCurrent1 E}
    {η : ℕ → Measure (ArcLengthCurve E)} (h : IsPaoliniStepanovFamily T η)
    (hM : T.totalMass = 1) {l : ℕ} (hl : 0 < l) : IsProbabilityMeasure (η l) := ⟨by
  rw [h.measure_univ hl, ← ENNReal.ofReal_toReal T.eTotalMass_ne_top]
  change ENNReal.ofReal T.totalMass = 1; rw [hM, ENNReal.ofReal_one]⟩

/-- Every $1$-current admitting a Paolini–Stepanov family is boundaryless ($\partial T = 0$). -/
theorem IsPaoliniStepanovFamily.isBoundaryless {T : MetricCurrent1 E}
    {η : ℕ → Measure (ArcLengthCurve E)} (h : IsPaoliniStepanovFamily T η) : T.IsBoundaryless := by
  have hfin : IsFiniteMeasure (η 1) := h.isFiniteMeasure Nat.zero_lt_one
  intro f hf
  rw [MetricCurrent1.boundary_apply, h.eval_eq Nat.zero_lt_one, Nat.cast_one, inv_one, one_mul]
  have hcongr : (fun γ : ArcLengthCurve E ↦ γ.toMetricCurrent1 (extDeriv1 f hf)) =
      fun γ ↦ f γ.endPt - f γ.startPt := funext fun γ ↦ γ.toMetricCurrent1_boundary f hf
  have hint : ∀ (g : ArcLengthCurve E → E), Measurable g → Integrable (fun γ ↦ f (g γ)) (η 1) :=
    fun g hg ↦ (integrable_const (supNorm f)).mono'
      (hf.continuous.measurable.comp hg).aestronglyMeasurable
      (Eventually.of_forall fun γ ↦ by rw [Real.norm_eq_abs]; exact hf.abs_le_supNorm _)
  rw [hcongr, integral_sub (hint endPt measurable_endPt) (hint startPt measurable_startPt),
    ← integral_map measurable_endPt.aemeasurable hf.continuous.measurable.aestronglyMeasurable,
    ← integral_map measurable_startPt.aemeasurable hf.continuous.measurable.aestronglyMeasurable,
    h.map_endPt Nat.zero_lt_one, h.map_startPt Nat.zero_lt_one, sub_self]

/-- Negative witness: `unitIntervalCurrent` does not admit a Paolini–Stepanov decomposition because
it is not boundaryless. -/
theorem not_hasPaoliniStepanovDecomposition_unitIntervalCurrent :
    ¬ HasPaoliniStepanovDecomposition unitIntervalCurrent :=
  fun ⟨_, hη⟩ ↦ not_isBoundaryless_unitIntervalCurrent hη.isBoundaryless

/-- Zero witness: the zero $1$-current admits the zero Paolini–Stepanov decomposition. -/
@[simp]
theorem hasPaoliniStepanovDecomposition_zero :
    HasPaoliniStepanovDecomposition (0 : MetricCurrent1 E) :=
  ⟨fun _ ↦ 0, ⟨fun _ _ ↦ ⟨by simp, fun _ ↦ by simp, ⟨by simp, by simp⟩, by simp⟩,
    fun _ _ _ _ ↦ by simp⟩⟩

/-- Positive scaling invariance of Paolini–Stepanov families: for $c > 0$, scaling $T$ by $c$
scales each $\overline{\eta}_l$ by $\mathrm{ofReal}(c)$. -/
theorem IsPaoliniStepanovFamily.smul {T : MetricCurrent1 E} {η : ℕ → Measure (ArcLengthCurve E)}
    (h : IsPaoliniStepanovFamily T η) {c : ℝ} (hc : 0 < c) :
    IsPaoliniStepanovFamily (c • T) (fun l ↦ ENNReal.ofReal c • η l) := by
  refine ⟨fun l hl ↦ ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩, fun l hl j hj ↦ ?_⟩
  · rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, h.measure_univ hl, T.eTotalMass_smul c,
      abs_of_pos hc]
  · intro ω; rw [MetricCurrent1.smul_apply, h.eval_eq hl ω, integral_smul_measure,
      ENNReal.toReal_ofReal hc.le, smul_eq_mul]; ring
  · rw [Measure.map_smul _ measurable_startPt.aemeasurable, h.map_startPt hl,
      T.massMeasure_smul_of_nonneg hc.le]
  · rw [Measure.map_smul _ measurable_endPt.aemeasurable, h.map_endPt hl,
      T.massMeasure_smul_of_nonneg hc.le]
  · have hae := h.ae_mass_and_length hl; rw [ae_iff] at hae ⊢
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hae, mul_zero]
  · rw [Measure.map_smul _ (measurable_unitSubcurve j).aemeasurable,
      h.hasUnitSubcurveMarginals l hl j hj]

/-- Positive scaling invariance of `HasPaoliniStepanovDecomposition`. -/
theorem HasPaoliniStepanovDecomposition.smul {T : MetricCurrent1 E}
    (h : HasPaoliniStepanovDecomposition T) {c : ℝ} (hc : 0 < c) :
    HasPaoliniStepanovDecomposition (c • T) :=
  let ⟨η, hη⟩ := h; ⟨fun l ↦ ENNReal.ofReal c • η l, hη.smul hc⟩


/-- For any $1$-current admitting a Paolini-Stepanov family, the total mass of the minimal mass
measure $\mu_T(E)$ equals the dual extended total mass $\mathbb{M}_{\mathrm{ext}}(T)$. -/
theorem IsPaoliniStepanovFamily.massMeasure_univ_eq_eTotalMass {T : MetricCurrent1 E}
    {η : ℕ → Measure (ArcLengthCurve E)} (h : IsPaoliniStepanovFamily T η) :
    T.massMeasure univ = T.eTotalMass := by
  rw [← h.map_startPt Nat.zero_lt_one, Measure.map_apply measurable_startPt MeasurableSet.univ,
    preimage_univ, h.measure_univ Nat.zero_lt_one]

/-- Real-valued form of `IsPaoliniStepanovFamily.massMeasure_univ_eq_eTotalMass`:
$\mu_T(E) = \mathbb{M}(T)$. -/
theorem IsPaoliniStepanovFamily.massMeasure_real_univ_eq_totalMass {T : MetricCurrent1 E}
    {η : ℕ → Measure (ArcLengthCurve E)} (h : IsPaoliniStepanovFamily T η) :
    T.massMeasure.real univ = T.totalMass := by
  rw [Measure.real_def, h.massMeasure_univ_eq_eTotalMass, MetricCurrent1.totalMass_def]

end PaoliniStepanovFamily

section UnitSquareWitness

private lemma riemannStieltjesIntegral_eq_setIntegral_of_add_const {F : ℝ → ℝ} {L a b c : ℝ}
    (hab : a ≤ b) (hL : 0 ≤ L) (hF : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F x - F y| ≤ L * |x - y|) :
    riemannStieltjesIntegral F (fun t ↦ t + c) a b = ∫ t in Icc a b, F t := by
  have hF_cont : ContinuousOn F (Icc a b) :=
    ((lipschitzOnWith_iff_dist_le_mul (K := Real.toNNReal L)).mpr fun x hx y hy ↦ by
      simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hF x hx y hy).continuousOn
  have hG : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |(x + c) - (y + c)| ≤ 1 * |x - y| :=
    fun x _ y _ ↦ by rw [add_sub_add_right_eq_sub, one_mul]
  refine sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_))
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (2 * L * (b - a) ^ 2 / ε)
  have hm_pos : 0 < m := Nat.cast_pos.mp ((div_nonneg (by positivity) hε.le).trans_lt hm_gt)
  have hm_r : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let t := uniformGridPt a b m
  have ht_le : ∀ i < m, t i ≤ t (i + 1) := fun i _ ↦ by
    have hdiv : (i : ℝ) / (m : ℝ) ≤ ((i : ℝ) + 1) / (m : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hm_r.le
    simp only [t, uniformGridPt_def]; push_cast; nlinarith [sub_nonneg.mpr hab]
  have ht_mem : ∀ i ≤ m, t i ∈ Icc a b := fun i hi ↦ by
    have h0 : 0 ≤ (i : ℝ) / (m : ℝ) := by positivity
    have h1 : (i : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_r).mpr (by exact_mod_cast hi)
    simp only [t, uniformGridPt_def]; constructor <;> nlinarith
  have hstep : ∀ i : ℕ, t (i + 1) - t i = (b - a) / (m : ℝ) := fun i ↦ by
    simp only [t, uniformGridPt_def]; push_cast; ring
  have ht0 : t 0 = a := uniformGridPt_zero a b m
  have htm : t m = b := by simp only [t, uniformGridPt_def]; field_simp [hm_r.ne']; ring
  let S : ℝ := ∑ i ∈ Finset.range m, F (t i) * (t (i + 1) - t i)
  have h_rs' : |riemannStieltjesIntegral F (fun x ↦ x + c) a b - S| ≤
      L * (b - a) ^ 2 / (m : ℝ) := by
    simpa [S, add_sub_add_right_eq_sub, mul_one] using
      abs_riemannStieltjesIntegral_sub_sum_le hab hm_pos hF hG t (fun i hi ↦ ⟨le_rfl, ht_le i hi⟩)
  have hint_sub : ∀ i < m, IntervalIntegrable F volume (t i) (t (i + 1)) := fun i hi ↦
    (hF_cont.mono (Icc_subset_Icc (ht_mem i hi.le).1
      (ht_mem (i + 1) hi).2)).intervalIntegrable_of_Icc (ht_le i hi)
  have h_int_eq : (∫ u in Icc a b, F u) = ∑ i ∈ Finset.range m, ∫ u in t i..t (i + 1), F u := by
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hab, ← ht0, ← htm]
    exact (intervalIntegral.sum_integral_adjacent_intervals hint_sub).symm
  have h_int_diff : |(∫ u in Icc a b, F u) - S| ≤ L * (b - a) ^ 2 / (m : ℝ) := by
    rw [h_int_eq, show (∑ i ∈ Finset.range m, ∫ u in t i..t (i + 1), F u) - S =
        ∑ i ∈ Finset.range m, ∫ u in t i..t (i + 1), (F u - F (t i)) by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [intervalIntegral.integral_sub (hint_sub i (Finset.mem_range.mp hi))
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, mul_comm]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun _ ↦ L * ((b - a) / (m : ℝ)) ^ 2) fun i hi ↦ ?_).trans_eq ?_
    · have him : i < m := Finset.mem_range.mp hi
      have hle_c := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := t i) (b := t (i + 1)) (C := L * ((b - a) / (m : ℝ))) fun u hu ↦ by
          rw [uIoc_of_le (ht_le i him)] at hu
          have hsub : Icc (t i) (t (i + 1)) ⊆ Icc a b :=
            Icc_subset_Icc (ht_mem i him.le).1 (ht_mem (i + 1) him).2
          rw [Real.norm_eq_abs]
          refine (hF u (hsub ⟨hu.1.le, hu.2⟩) (t i) (ht_mem i him.le)).trans
            (mul_le_mul_of_nonneg_left ?_ hL)
          rw [abs_of_nonneg (sub_nonneg.mpr hu.1.le), ← hstep i]; linarith [hu.2]
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (ht_le i him)), hstep i] at hle_c
      exact hle_c.trans_eq (by ring)
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hm_r.ne']
  have hlt : 2 * L * (b - a) ^ 2 / (m : ℝ) < ε :=
    (div_lt_iff₀ hm_r).mpr (by linarith [(div_lt_iff₀ hε).mp hm_gt])
  rw [show riemannStieltjesIntegral F (fun x ↦ x + c) a b - ∫ u in Icc a b, F u =
      (riemannStieltjesIntegral F (fun x ↦ x + c) a b - S) - ((∫ u in Icc a b, F u) - S) by ring]
  linarith [abs_sub (riemannStieltjesIntegral F (fun x ↦ x + c) a b - S)
      ((∫ u in Icc a b, F u) - S),
    show 2 * L * (b - a) ^ 2 / (m : ℝ) =
      L * (b - a) ^ 2 / (m : ℝ) + L * (b - a) ^ 2 / (m : ℝ) by ring]

private noncomputable def sqConeFun (k : Fin 4) (p : ℝ × ℝ) : ℝ :=
  match k with
  | 0 => -(p.2 - 1 / 8) - |p.1 - 1 / 8|
  | 1 => (p.1 - 1 / 8) - |p.2 - 1 / 8|
  | 2 => (p.2 - 1 / 8) - |p.1 - 1 / 8|
  | 3 => -(p.1 - 1 / 8) - |p.2 - 1 / 8|

private noncomputable def sqConeBump (δ : ℝ) (k : Fin 4) (p : ℝ × ℝ) : ℝ :=
  min 1 (max 0 (δ⁻¹ * sqConeFun k p))

private def sqConeCoord (k : Fin 4) (p : ℝ × ℝ) : ℝ :=
  match k with | 0 => p.1 | 1 => p.2 | 2 => -p.1 | 3 => -p.2

private noncomputable def sqStart (k : Fin 4) : ℝ := (k.val : ℝ) / 4

private noncomputable def sqEnd (k : Fin 4) : ℝ := ((k.val : ℝ) + 1) / 4

private lemma isLip_fst_prod : IsLip (fun p : ℝ × ℝ ↦ p.1) :=
  ⟨1, zero_le_one, fun _ _ ↦ by rw [one_mul]; exact le_max_left _ _⟩

private lemma isLip_snd_prod : IsLip (fun p : ℝ × ℝ ↦ p.2) :=
  ⟨1, zero_le_one, fun _ _ ↦ by rw [one_mul]; exact le_max_right _ _⟩

private lemma isBoundedLip_sqConeBump (δ : ℝ) (k : Fin 4) : IsBoundedLip (sqConeBump δ k) := by
  have h1 := isLip_fst_prod.sub (isLip_const (1 / 8))
  have h2 := isLip_snd_prod.sub (isLip_const (1 / 8))
  have hcf : IsLip (sqConeFun k) := by
    fin_cases k
    · exact h2.neg.sub h1.abs
    · exact h1.sub h2.abs
    · exact h2.sub h1.abs
    · exact h1.neg.sub h2.abs
  refine ⟨(isLip_const 1).min ((isLip_const 0).max (hcf.smul δ⁻¹)), 1, zero_le_one, fun p ↦ ?_⟩
  rw [abs_of_nonneg (le_min zero_le_one (le_max_left 0 _))]; exact min_le_left 1 _

private lemma sqConeBump_eq_zero_of_le {δ : ℝ} (hδ : 0 < δ) {k : Fin 4} {p : ℝ × ℝ}
    (hp : sqConeFun k p ≤ 0) : sqConeBump δ k p = 0 := by
  simp [sqConeBump, max_eq_left (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hδ.le) hp)]

private lemma sqConeBump_eq_one_of_ge {δ : ℝ} (hδ : 0 < δ) {k : Fin 4} {p : ℝ × ℝ}
    (hp : δ ≤ sqConeFun k p) : sqConeBump δ k p = 1 := by
  have hmul : 1 ≤ δ⁻¹ * sqConeFun k p :=
    (inv_mul_cancel₀ hδ.ne').symm.trans_le (mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hδ.le))
  simp [sqConeBump, max_eq_right (zero_le_one.trans hmul), min_eq_left hmul]

private lemma sum_sqConeBump_le_one {δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ) :
    ∑ k : Fin 4, sqConeBump δ k p ≤ 1 := by
  have hdisj : ∀ {j k : Fin 4}, j ≠ k → 0 < sqConeFun j p → sqConeFun k p ≤ 0 := by
    intro j k hjk hj
    fin_cases j <;> fin_cases k <;> simp_all only [ne_eq, not_true_eq_false, sqConeFun]
    all_goals linarith [le_abs_self (p.1 - 1 / 8), neg_le_abs (p.1 - 1 / 8),
      le_abs_self (p.2 - 1 / 8), neg_le_abs (p.2 - 1 / 8)]
  by_cases hex : ∃ j : Fin 4, 0 < sqConeFun j p
  · rcases hex with ⟨j, hj⟩
    rw [Finset.sum_eq_single j
      (fun k _ hkj ↦ sqConeBump_eq_zero_of_le hδ (hdisj hkj.symm hj))
      (fun hm ↦ absurd (Finset.mem_univ j) hm)]
    exact min_le_left 1 _
  · push Not at hex
    rw [Finset.sum_eq_zero fun k _ ↦ sqConeBump_eq_zero_of_le hδ (hex k)]; exact zero_le_one

private lemma isLip_and_lipConst_sqConeCoord (k : Fin 4) :
    IsLip (sqConeCoord k) ∧ lipConst (sqConeCoord k) ≤ 1 := by
  have h1 : lipConst (fun p : ℝ × ℝ ↦ p.1) ≤ 1 :=
    lipConst_le zero_le_one fun _ _ ↦ by rw [one_mul]; exact le_max_left _ _
  have h2 : lipConst (fun p : ℝ × ℝ ↦ p.2) ≤ 1 :=
    lipConst_le zero_le_one fun _ _ ↦ by rw [one_mul]; exact le_max_right _ _
  fin_cases k
  · exact ⟨isLip_fst_prod, h1⟩
  · exact ⟨isLip_snd_prod, h2⟩
  · exact ⟨isLip_fst_prod.neg, by change lipConst (fun p : ℝ × ℝ ↦ -p.1) ≤ 1; rwa [lipConst_neg]⟩
  · exact ⟨isLip_snd_prod.neg, by change lipConst (fun p : ℝ × ℝ ↦ -p.2) ≤ 1; rwa [lipConst_neg]⟩

private lemma unitSquareLoop_side_cone (k : Fin 4) :
    (∀ j : Fin 4, j ≠ k → ∀ t ∈ Icc (sqStart j) (sqEnd j), sqConeFun k (unitSquareLoop t) ≤ 0) ∧
    (∃ c : ℝ, ∀ t ∈ Icc (sqStart k) (sqEnd k), sqConeCoord k (unitSquareLoop t) = t + c) ∧
    (∀ t ∈ Ioo (sqStart k) (sqEnd k), 0 < sqConeFun k (unitSquareLoop t)) := by
  have hp : |(1 / 4 : ℝ) - 1 / 8| = 1 / 8 := by norm_num
  have hn : |(0 : ℝ) - 1 / 8| = 1 / 8 := by norm_num
  fin_cases k <;> refine ⟨fun j hjk t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · fin_cases j <;> (dsimp only [sqStart, sqEnd] at ht; norm_num at ht)
    · exact absurd rfl hjk
    · rw [unitSquareLoop_apply_side2 ht]; dsimp [sqConeFun]; rw [hp]; linarith [ht.1]
    · rw [unitSquareLoop_apply_side3 ht]; dsimp [sqConeFun]
      linarith [abs_nonneg (3 / 4 - t - 1 / 8)]
    · rw [unitSquareLoop_apply_side4 ht]; dsimp [sqConeFun]; rw [hn]; linarith [ht.2]
  · exact ⟨0, fun t ht ↦ by
      dsimp only [sqStart, sqEnd] at ht; norm_num at ht
      rw [unitSquareLoop_apply_side1 ht]; dsimp [sqConeCoord]; ring⟩
  · dsimp only [sqStart, sqEnd] at ht; norm_num at ht
    rw [unitSquareLoop_apply_side1 ⟨ht.1.le, ht.2.le⟩]; dsimp [sqConeFun]
    rcases abs_cases (t - 1 / 8) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [ht.1, ht.2]
  · fin_cases j <;> (dsimp only [sqStart, sqEnd] at ht; norm_num at ht)
    · rw [unitSquareLoop_apply_side1 ht]; dsimp [sqConeFun]; rw [hn]; linarith [ht.2]
    · exact absurd rfl hjk
    · rw [unitSquareLoop_apply_side3 ht]; dsimp [sqConeFun]; rw [hp]; linarith [ht.1]
    · rw [unitSquareLoop_apply_side4 ht]; dsimp [sqConeFun]; linarith [abs_nonneg (1 - t - 1 / 8)]
  · exact ⟨-(1 / 4), fun t ht ↦ by
      dsimp only [sqStart, sqEnd] at ht; norm_num at ht
      rw [unitSquareLoop_apply_side2 ht]; dsimp [sqConeCoord]; ring⟩
  · dsimp only [sqStart, sqEnd] at ht; norm_num at ht
    rw [unitSquareLoop_apply_side2 ⟨ht.1.le, ht.2.le⟩]; dsimp [sqConeFun]
    rcases abs_cases (t - 1 / 4 - 1 / 8) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [ht.1, ht.2]
  · fin_cases j <;> (dsimp only [sqStart, sqEnd] at ht; norm_num at ht)
    · rw [unitSquareLoop_apply_side1 ht]; dsimp [sqConeFun]; linarith [abs_nonneg (t - 1 / 8)]
    · rw [unitSquareLoop_apply_side2 ht]; dsimp [sqConeFun]; rw [hp]; linarith [ht.2]
    · exact absurd rfl hjk
    · rw [unitSquareLoop_apply_side4 ht]; dsimp [sqConeFun]; rw [hn]; linarith [ht.1]
  · exact ⟨-(3 / 4), fun t ht ↦ by
      dsimp only [sqStart, sqEnd] at ht; norm_num at ht
      rw [unitSquareLoop_apply_side3 ht]; dsimp [sqConeCoord]; ring⟩
  · dsimp only [sqStart, sqEnd] at ht; norm_num at ht
    rw [unitSquareLoop_apply_side3 ⟨ht.1.le, ht.2.le⟩]; dsimp [sqConeFun]
    rcases abs_cases (3 / 4 - t - 1 / 8) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [ht.1, ht.2]
  · fin_cases j <;> (dsimp only [sqStart, sqEnd] at ht; norm_num at ht)
    · rw [unitSquareLoop_apply_side1 ht]; dsimp [sqConeFun]; rw [hn]; linarith [ht.1]
    · rw [unitSquareLoop_apply_side2 ht]; dsimp [sqConeFun]
      linarith [abs_nonneg (t - 1 / 4 - 1 / 8)]
    · rw [unitSquareLoop_apply_side3 ht]; dsimp [sqConeFun]; rw [hp]; linarith [ht.2]
    · exact absurd rfl hjk
  · exact ⟨-1, fun t ht ↦ by
      dsimp only [sqStart, sqEnd] at ht; norm_num at ht
      rw [unitSquareLoop_apply_side4 ht]; dsimp [sqConeCoord]; ring⟩
  · dsimp only [sqStart, sqEnd] at ht; norm_num at ht
    rw [unitSquareLoop_apply_side4 ⟨ht.1.le, ht.2.le⟩]; dsimp [sqConeFun]
    rcases abs_cases (1 - t - 1 / 8) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [ht.1, ht.2]

private lemma unitSquareCurrent_mul_sqConeBump_eq {f : ℝ × ℝ → ℝ} (hf : IsBoundedLip f)
    {δ : ℝ} (hδ : 0 < δ) (k : Fin 4) :
    unitSquareCurrent
        ⟨fun p ↦ f p * sqConeBump δ k p, hf.mul (isBoundedLip_sqConeBump δ k),
          sqConeCoord k, (isLip_and_lipConst_sqConeCoord k).1⟩ =
      ∫ t in Icc (sqStart k) (sqEnd k),
        f (unitSquareLoop t) * sqConeBump δ k (unitSquareLoop t) := by
  let fk : ℝ × ℝ → ℝ := fun p ↦ f p * sqConeBump δ k p
  have hfk : IsBoundedLip fk := hf.mul (isBoundedLip_sqConeBump δ k)
  let F : ℝ → ℝ := fk ∘ unitSquareLoop
  let G : ℝ → ℝ := sqConeCoord k ∘ unitSquareLoop
  have hF_lip : ∀ s t : ℝ, |F s - F t| ≤ lipConst fk * |s - t| := fun s t ↦
    (abs_sub_le_lipConst_mul_dist hfk.isLip _ _).trans
      (mul_le_mul_of_nonneg_left (unitSquareLoop.dist_apply_le s t) (lipConst_nonneg fk))
  have hG_lip : ∀ s t : ℝ, |G s - G t| ≤ lipConst (sqConeCoord k) * |s - t| := fun s t ↦
    (abs_sub_le_lipConst_mul_dist (isLip_and_lipConst_sqConeCoord k).1 _ _).trans
      (mul_le_mul_of_nonneg_left (unitSquareLoop.dist_apply_le s t)
        (lipConst_nonneg (sqConeCoord k)))
  have hsplit : ∀ a b c : ℝ, a ≤ b → b ≤ c →
      riemannStieltjesIntegral F G a c =
        riemannStieltjesIntegral F G a b + riemannStieltjesIntegral F G b c :=
    fun a b c hab hbc ↦ (riemannStieltjesIntegral_add_interval hab hbc
      (fun s _ t _ ↦ hF_lip s t) (fun s _ t _ ↦ hG_lip s t)).symm
  change riemannStieltjesIntegral F G 0 unitSquareLoop.length = _
  rw [unitSquareLoop_length, hsplit 0 (1 / 4) 1 (by norm_num) (by norm_num),
    hsplit (1 / 4) (1 / 2) 1 (by norm_num) (by norm_num),
    hsplit (1 / 2) (3 / 4) 1 (by norm_num) (by norm_num)]
  obtain ⟨hother, ⟨c, hcoord⟩, _⟩ := unitSquareLoop_side_cone k
  have hzero : ∀ j : Fin 4, j ≠ k →
      riemannStieltjesIntegral F G (sqStart j) (sqEnd j) = 0 := fun j hjk ↦ by
    rw [riemannStieltjesIntegral_congr (f₂ := fun _ ↦ 0) (g₂ := G)
        (fun t ht ↦ by
          change f (unitSquareLoop t) * sqConeBump δ k (unitSquareLoop t) = 0
          rw [sqConeBump_eq_zero_of_le hδ (hother j hjk t ht), mul_zero])
        (fun _ _ ↦ rfl), riemannStieltjesIntegral_zero_left]
  have hsum4 :
      riemannStieltjesIntegral F G 0 (1 / 4) + (riemannStieltjesIntegral F G (1 / 4) (1 / 2) +
        (riemannStieltjesIntegral F G (1 / 2) (3 / 4) + riemannStieltjesIntegral F G (3 / 4) 1)) =
      ∑ j : Fin 4, riemannStieltjesIntegral F G (sqStart j) (sqEnd j) := by
    rw [Fin.sum_univ_four]; simp only [sqStart, sqEnd]; norm_num; ring
  rw [hsum4, Finset.sum_eq_single k (fun j _ hjk ↦ hzero j hjk)
      (fun hm ↦ absurd (Finset.mem_univ k) hm),
    riemannStieltjesIntegral_congr (f₂ := F) (g₁ := G) (g₂ := fun t ↦ t + c) (fun _ _ ↦ rfl) hcoord]
  exact riemannStieltjesIntegral_eq_setIntegral_of_add_const
    (by simp [sqStart, sqEnd]; linarith) (lipConst_nonneg fk) (fun s _ t _ ↦ hF_lip s t)

private lemma integral_lengthMeasure_unitSquareLoop_le {μ : Measure (ℝ × ℝ)}
    (hμ : IsMassDominatingMeasure1 unitSquareCurrent.toFun μ) {f : ℝ × ℝ → ℝ}
    (hf : IsBoundedLip f) (hf_nn : ∀ p, 0 ≤ f p) :
    ∫ p, f p ∂unitSquareLoop.lengthMeasure ≤ ∫ p, f p ∂μ := by
  have hfin_μ : IsFiniteMeasure μ := hμ.1
  have hbound : ∀ n : ℕ, ∑ k : Fin 4, ∫ t in Icc (sqStart k) (sqEnd k),
      f (unitSquareLoop t) * sqConeBump (1 / ((n : ℝ) + 1)) k (unitSquareLoop t) ≤
      ∫ p, f p ∂μ := fun n ↦ by
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    let fk : Fin 4 → ℝ × ℝ → ℝ := fun k p ↦ f p * sqConeBump (1 / ((n : ℝ) + 1)) k p
    have hfk_nn : ∀ k p, 0 ≤ fk k p := fun k p ↦
      mul_nonneg (hf_nn p) (le_min zero_le_one (le_max_left 0 _))
    have hfk_int : ∀ k : Fin 4, Integrable (fk k) μ := fun k ↦
      (integrable_const (supNorm f)).mono'
        ((hf.mul (isBoundedLip_sqConeBump _ k)).continuous.measurable).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hfk_nn k p)]
          exact (mul_le_of_le_one_right (hf_nn p) (min_le_left 1 _)).trans
            ((le_abs_self _).trans (hf.abs_le_supNorm p)))
    have hf_int : Integrable f μ :=
      (integrable_const (supNorm f)).mono' hf.continuous.measurable.aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hf.abs_le_supNorm p)
    have hsum_int_eq : (∑ k : Fin 4, ∫ p, fk k p ∂μ) = ∫ p, (∑ k : Fin 4, fk k p) ∂μ := by
      simp_rw [Fin.sum_univ_four]
      rw [← integral_add (hfk_int 0) (hfk_int 1),
        ← integral_add (f := fun p ↦ fk 0 p + fk 1 p) ((hfk_int 0).add (hfk_int 1)) (hfk_int 2),
        ← integral_add (f := fun p ↦ fk 0 p + fk 1 p + fk 2 p)
          (((hfk_int 0).add (hfk_int 1)).add (hfk_int 2)) (hfk_int 3)]
    have hsum_int : Integrable (fun p ↦ ∑ k : Fin 4, fk k p) μ := by
      simp_rw [Fin.sum_univ_four]
      exact (((hfk_int 0).add (hfk_int 1)).add (hfk_int 2)).add (hfk_int 3)
    calc ∑ k : Fin 4, ∫ t in Icc (sqStart k) (sqEnd k), fk k (unitSquareLoop t)
        = ∑ k : Fin 4, unitSquareCurrent ⟨fk k, hf.mul (isBoundedLip_sqConeBump _ k),
            sqConeCoord k, (isLip_and_lipConst_sqConeCoord k).1⟩ :=
          Finset.sum_congr rfl fun k _ ↦ (unitSquareCurrent_mul_sqConeBump_eq hf hδ k).symm
      _ ≤ ∑ k : Fin 4, ∫ p, fk k p ∂μ := Finset.sum_le_sum fun k _ ↦ by
          have hd := (le_abs_self _).trans (hμ.2 ⟨fk k, hf.mul (isBoundedLip_sqConeBump _ k),
            sqConeCoord k, (isLip_and_lipConst_sqConeCoord k).1⟩)
          change _ ≤ lipConst (sqConeCoord k) * ∫ p, |fk k p| ∂μ at hd
          rw [show (fun p ↦ |fk k p|) = fk k from funext fun p ↦ abs_of_nonneg (hfk_nn k p)] at hd
          exact hd.trans (mul_le_of_le_one_left (integral_nonneg (hfk_nn k))
            (isLip_and_lipConst_sqConeCoord k).2)
      _ = ∫ p, (∑ k : Fin 4, fk k p) ∂μ := hsum_int_eq
      _ ≤ ∫ p, f p ∂μ := integral_mono hsum_int hf_int fun p ↦ by
          simp only [fk, ← Finset.mul_sum]
          exact mul_le_of_le_one_right (hf_nn p) (sum_sqConeBump_le_one hδ p)
  have htend_k : ∀ k : Fin 4, Tendsto (fun n : ℕ ↦ ∫ t in Icc (sqStart k) (sqEnd k),
      f (unitSquareLoop t) * sqConeBump (1 / ((n : ℝ) + 1)) k (unitSquareLoop t))
      atTop (𝓝 (∫ t in Icc (sqStart k) (sqEnd k), f (unitSquareLoop t))) := fun k ↦ by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ supNorm f)
      (fun n ↦ ((hf.mul (isBoundedLip_sqConeBump _ k)).continuous.comp
        unitSquareLoop.continuous).measurable.aestronglyMeasurable) (integrableOn_const (by simp))
      (fun n ↦ Eventually.of_forall fun t ↦ by
        have hnn : 0 ≤ sqConeBump (1 / ((n : ℝ) + 1)) k (unitSquareLoop t) :=
          le_min zero_le_one (le_max_left 0 _)
        have hle1 : sqConeBump (1 / ((n : ℝ) + 1)) k (unitSquareLoop t) ≤ 1 := min_le_left 1 _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf_nn _) hnn)]
        exact (mul_le_of_le_one_right (hf_nn _) hle1).trans
          ((le_abs_self _).trans (hf.abs_le_supNorm _))) ?_
    have hae : ∀ᵐ t ∂volume.restrict (Icc (sqStart k) (sqEnd k)),
        t ∈ Ioo (sqStart k) (sqEnd k) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hae] with t ht
    have hpos : 0 < sqConeFun k (unitSquareLoop t) := (unitSquareLoop_side_cone k).2.2 t ht
    obtain ⟨N, hN⟩ := exists_nat_gt (sqConeFun k (unitSquareLoop t))⁻¹
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hle : 1 / ((n : ℝ) + 1) ≤ sqConeFun k (unitSquareLoop t) := by
      rw [one_div, inv_le_comm₀ (by positivity) hpos]
      exact hN.le.trans (by exact_mod_cast hn.trans (Nat.le_succ n))
    rw [sqConeBump_eq_one_of_ge (by positivity) hle, mul_one]
  have hsum_int : (∑ k : Fin 4, ∫ t in Icc (sqStart k) (sqEnd k), f (unitSquareLoop t)) =
      ∫ p, f p ∂unitSquareLoop.lengthMeasure := by
    rw [lengthMeasure_def, unitSquareLoop_length,
      integral_map unitSquareLoop.continuous.measurable.aemeasurable
        hf.continuous.measurable.aestronglyMeasurable]
    have hf_cont : Continuous (fun t : ℝ ↦ f (unitSquareLoop t)) :=
      hf.continuous.comp unitSquareLoop.continuous
    have hI : ∀ a b : ℝ, a ≤ b →
        ∫ t in Icc a b, f (unitSquareLoop t) = ∫ t in a..b, f (unitSquareLoop t) :=
      fun a b hab ↦ by rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
    rw [Fin.sum_univ_four]; simp only [sqStart, sqEnd]; norm_num
    rw [hI 0 (1 / 4) (by norm_num), hI (1 / 4) (1 / 2) (by norm_num),
      hI (1 / 2) (3 / 4) (by norm_num), hI (3 / 4) 1 (by norm_num), hI 0 1 zero_le_one,
      intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)]
  have htend : Tendsto (fun n : ℕ ↦ ∑ k : Fin 4, ∫ t in Icc (sqStart k) (sqEnd k),
        f (unitSquareLoop t) * sqConeBump (1 / ((n : ℝ) + 1)) k (unitSquareLoop t))
      atTop (𝓝 (∫ p, f p ∂unitSquareLoop.lengthMeasure)) := by
    rw [← hsum_int]; simp_rw [Fin.sum_univ_four]
    exact (((htend_k 0).add (htend_k 1)).add (htend_k 2)).add (htend_k 3)
  exact le_of_tendsto htend (Eventually.of_forall hbound)

/-- Exact mass measure of `unitSquareCurrent`: $\mu_{\llbracket \mathrm{unitSquareLoop} \rrbracket}
= \mu_{\mathrm{unitSquareLoop}}$. -/
theorem unitSquareCurrent_massMeasure_eq_lengthMeasure :
    unitSquareCurrent.massMeasure = unitSquareLoop.lengthMeasure := by
  refine le_antisymm
    (by rw [unitSquareCurrent_def]; exact unitSquareLoop.massMeasure_toMetricCurrent1_le)
    (le_sInf fun μ hμ ↦ ?_)
  have hfin_μ : IsFiniteMeasure μ := hμ.1
  have hcompact : ∀ K : Set (ℝ × ℝ), IsCompact K → unitSquareLoop.lengthMeasure K ≤ μ K := by
    intro K hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    · let g : ℕ → ℝ × ℝ → ℝ := fun n p ↦ max 0 (1 - ((n : ℝ) + 1) * Metric.infDist p K)
      have hg_le1 : ∀ n p, g n p ≤ 1 := fun n p ↦ by
        have hnn : 0 ≤ ((n : ℝ) + 1) * Metric.infDist p K :=
          mul_nonneg (by positivity) Metric.infDist_nonneg
        exact max_le zero_le_one (by linarith)
      have hg_lip : ∀ n : ℕ, IsBoundedLip (g n) := fun n ↦ by
        have hinf : IsLip (fun p : ℝ × ℝ ↦ Metric.infDist p K) :=
          ⟨1, zero_le_one, fun x y ↦ by
            simpa [Real.dist_eq, one_mul] using (Metric.lipschitz_infDist_pt K).dist_le_mul x y⟩
        refine ⟨(isLip_const 0).max ((isLip_const 1).sub (hinf.smul ((n : ℝ) + 1))),
          1, zero_le_one, fun p ↦ ?_⟩
        rw [abs_of_nonneg (le_max_left 0 _)]; exact hg_le1 n p
      have hconv : ∀ p, Tendsto (fun n ↦ g n p) atTop (𝓝 (K.indicator (1 : ℝ × ℝ → ℝ) p)) := by
        intro p; by_cases hp : p ∈ K
        · simp [g, hp, Metric.infDist_zero_of_mem hp]
        · have hpos : 0 < Metric.infDist p K := lt_of_le_of_ne Metric.infDist_nonneg
            (fun h0 ↦ hp ((hK.isClosed.mem_iff_infDist_zero hKne).mpr h0.symm))
          obtain ⟨N, hN⟩ := exists_nat_gt (Metric.infDist p K)⁻¹
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
          have hge : 1 ≤ ((n : ℝ) + 1) * Metric.infDist p K := by
            rw [← div_le_iff₀ hpos, one_div]
            exact hN.le.trans (by exact_mod_cast hn.trans (Nat.le_succ n))
          simp [g, hp, max_eq_left (sub_nonpos.mpr hge)]
      have hdom_tend : ∀ ν : Measure (ℝ × ℝ), [IsFiniteMeasure ν] →
          Tendsto (fun n ↦ ∫ p, g n p ∂ν) atTop (𝓝 (ν.real K)) := fun ν _ ↦ by
        rw [← integral_indicator_one hK.measurableSet]
        exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun n ↦ (hg_lip n).continuous.measurable.aestronglyMeasurable) (integrable_const 1)
          (fun n ↦ Eventually.of_forall fun p ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]; exact hg_le1 n p)
          (Eventually.of_forall hconv)
      have hreal : unitSquareLoop.lengthMeasure.real K ≤ μ.real K :=
        le_of_tendsto_of_tendsto (hdom_tend unitSquareLoop.lengthMeasure) (hdom_tend μ)
          (Eventually.of_forall fun n ↦
            integral_lengthMeasure_unitSquareLoop_le hμ (hg_lip n) fun p ↦ le_max_left 0 _)
      rw [← ENNReal.ofReal_toReal (measure_ne_top unitSquareLoop.lengthMeasure K),
        ← ENNReal.ofReal_toReal (measure_ne_top μ K)]
      exact ENNReal.ofReal_le_ofReal hreal
  refine Measure.le_iff.mpr fun S hS ↦ ?_
  rw [hS.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top unitSquareLoop.lengthMeasure S)]
  exact iSup₂_le fun K hKS ↦ iSup_le fun hK ↦ (hcompact K hK).trans (measure_mono hKS)

private noncomputable def repeatLoopAux {E : Type*} [PseudoMetricSpace E]
    (γ : ArcLengthCurve E) (hclosed : γ.IsClosed) :
    ℕ → { c : ArcLengthCurve E // c.endPt = γ.startPt }
  | 0 => ⟨const γ.startPt, by simp⟩
  | l + 1 => ⟨(repeatLoopAux γ hclosed l).1.append γ (repeatLoopAux γ hclosed l).2,
      by rw [endPt_append]; exact hclosed⟩

private noncomputable def repeatLoop {E : Type*} [PseudoMetricSpace E]
    (γ : ArcLengthCurve E) (hclosed : γ.IsClosed) (l : ℕ) : ArcLengthCurve E :=
  (repeatLoopAux γ hclosed l).1

private lemma repeatLoop_zero {E : Type*} [PseudoMetricSpace E]
    (γ : ArcLengthCurve E) (hclosed : γ.IsClosed) :
    repeatLoop γ hclosed 0 = const γ.startPt := rfl

private lemma repeatLoop_endPt {E : Type*} [PseudoMetricSpace E]
    (γ : ArcLengthCurve E) (hclosed : γ.IsClosed) (l : ℕ) :
    (repeatLoop γ hclosed l).endPt = γ.startPt := (repeatLoopAux γ hclosed l).2

private lemma repeatLoop_succ {E : Type*} [PseudoMetricSpace E]
    (γ : ArcLengthCurve E) (hclosed : γ.IsClosed) (l : ℕ) :
    repeatLoop γ hclosed (l + 1) =
      (repeatLoop γ hclosed l).append γ (repeatLoop_endPt γ hclosed l) := rfl

private lemma repeatLoop_length {E : Type*} [PseudoMetricSpace E]
    (γ : ArcLengthCurve E) (hclosed : γ.IsClosed) (l : ℕ) :
    (repeatLoop γ hclosed l).length = (l : ℝ) * γ.length := by
  induction l with
  | zero => simp [repeatLoop_zero]
  | succ l ih => rw [repeatLoop_succ, length_append, ih]; push_cast; ring

private lemma repeatLoop_startPt {E : Type*} [PseudoMetricSpace E]
    (γ : ArcLengthCurve E) (hclosed : γ.IsClosed) (l : ℕ) :
    (repeatLoop γ hclosed l).startPt = γ.startPt := by
  induction l with
  | zero => simp [repeatLoop_zero]
  | succ l ih => rw [repeatLoop_succ, startPt_append, ih]

private lemma repeatLoop_apply {E : Type*} [PseudoMetricSpace E]
    (γ : ArcLengthCurve E) (hclosed : γ.IsClosed) (h1 : γ.length = 1) :
    ∀ (l j : ℕ), j < l → ∀ s ∈ Icc (0 : ℝ) 1, repeatLoop γ hclosed l ((j : ℝ) + s) = γ s
  | 0, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | l + 1, j, hj, s, hs => by
    rw [repeatLoop_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · have hle : (j : ℝ) + s ≤ (repeatLoop γ hclosed l).length := by
        rw [repeatLoop_length, h1, mul_one]
        have : (j : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith [hs.2]
      rw [append_apply_left _ _ _ hle]; exact repeatLoop_apply γ hclosed h1 l j hlt s hs
    · have hge : (repeatLoop γ hclosed j).length ≤ (j : ℝ) + s := by
        rw [repeatLoop_length, h1, mul_one]; linarith [hs.1]
      rw [append_apply_right _ _ _ hge, repeatLoop_length, h1, mul_one, add_sub_cancel_left]

private lemma repeatLoop_unitSubcurve {E : Type*} [PseudoMetricSpace E]
    (γ : ArcLengthCurve E) (hclosed : γ.IsClosed) (h1 : γ.length = 1)
    {l j : ℕ} (hj : j < l) : (repeatLoop γ hclosed l).unitSubcurve j = γ := by
  have hlen : (j : ℝ) + 1 ≤ (repeatLoop γ hclosed l).length := by
    rw [repeatLoop_length, h1, mul_one]; exact_mod_cast Nat.succ_le_of_lt hj
  refine ArcLengthCurve.ext (by rw [unitSubcurve_length _ hlen, h1]) fun s ↦ ?_
  rw [← ((repeatLoop γ hclosed l).unitSubcurve j).apply_clamp s, ← γ.apply_clamp s,
    unitSubcurve_length _ hlen, h1]
  have hs : max 0 (min s 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_right s 1)⟩
  rw [unitSubcurve_apply _ hlen hs]; exact repeatLoop_apply γ hclosed h1 l j hj _ hs

private lemma repeatLoop_toMetricCurrent1 {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] (γ : ArcLengthCurve E) (hclosed : γ.IsClosed) (l : ℕ) :
    (repeatLoop γ hclosed l).toMetricCurrent1 = (l : ℝ) • γ.toMetricCurrent1 := by
  induction l with
  | zero => simp [repeatLoop_zero]
  | succ l ih => rw [repeatLoop_succ, toMetricCurrent1_append, ih]; ext ω; simp [add_mul]

/-- The $l$-fold periodic traversal of `unitSquareLoop` starting at parameter $t \in [0, 1]$
(clamped outside $[0, 1]$), giving a closed curve of length $l$ in $\mathbb{R} \times \mathbb{R}$.
-/
noncomputable def shiftedUnitSquareLoop (l : ℕ) (t : ℝ) : ArcLengthCurve (ℝ × ℝ) :=
  let t₀ : ℝ := max 0 (min t 1)
  let ht₀ : t₀ ∈ Icc (0 : ℝ) unitSquareLoop.length := by
    rw [unitSquareLoop_length]; exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_right t 1)⟩
  repeatLoop (unitSquareLoop.cyclicShift unitSquareLoop_isClosed t₀ ht₀)
    (unitSquareLoop.cyclicShift_isClosed unitSquareLoop_isClosed t₀ ht₀) l

@[simp]
lemma shiftedUnitSquareLoop_length (l : ℕ) (t : ℝ) :
    (shiftedUnitSquareLoop l t).length = (l : ℝ) := by
  dsimp only [shiftedUnitSquareLoop]
  rw [repeatLoop_length, length_cyclicShift, unitSquareLoop_length, mul_one]

lemma shiftedUnitSquareLoop_startPt (l : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (shiftedUnitSquareLoop l t).startPt = unitSquareLoop t := by
  dsimp only [shiftedUnitSquareLoop]
  rw [repeatLoop_startPt, startPt_cyclicShift, min_eq_left ht.2, max_eq_right ht.1]

lemma shiftedUnitSquareLoop_endPt (l : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (shiftedUnitSquareLoop l t).endPt = unitSquareLoop t := by
  dsimp only [shiftedUnitSquareLoop]
  rw [repeatLoop_endPt, startPt_cyclicShift, min_eq_left ht.2, max_eq_right ht.1]

lemma shiftedUnitSquareLoop_toMetricCurrent1 (l : ℕ) (t : ℝ) :
    (shiftedUnitSquareLoop l t).toMetricCurrent1 = (l : ℝ) • unitSquareCurrent := by
  dsimp only [shiftedUnitSquareLoop]
  rw [repeatLoop_toMetricCurrent1, cyclicShift_toMetricCurrent1, unitSquareCurrent_def]

lemma shiftedUnitSquareLoop_totalMass (l : ℕ) (t : ℝ) :
    (shiftedUnitSquareLoop l t).toMetricCurrent1.totalMass = (l : ℝ) := by
  rw [shiftedUnitSquareLoop_toMetricCurrent1, MetricCurrent1.totalMass_smul,
    abs_of_nonneg (Nat.cast_nonneg l), unitSquareCurrent_totalMass, mul_one]

lemma shiftedUnitSquareLoop_unitSubcurve {l j : ℕ} (hj : j < l) (t : ℝ) :
    (shiftedUnitSquareLoop l t).unitSubcurve j = shiftedUnitSquareLoop 1 t := by
  have h1 : ∀ c : ArcLengthCurve (ℝ × ℝ), (hclosed : c.IsClosed) →
      repeatLoop c hclosed 1 = c := fun c hclosed ↦ by
    refine ArcLengthCurve.ext (by rw [repeatLoop_length, Nat.cast_one, one_mul]) fun s ↦ ?_
    rw [repeatLoop_succ]
    by_cases hs : s ≤ (repeatLoop c hclosed 0).length
    · rw [append_apply_left _ _ _ hs, repeatLoop_zero, const_apply]
      rw [repeatLoop_zero, length_const] at hs; rw [c.toFun_of_le_zero s hs, startPt_def]
    · rw [append_apply_right _ _ _ (le_of_not_ge hs), repeatLoop_zero, length_const, sub_zero]
  dsimp only [shiftedUnitSquareLoop]
  have ht₀ : max 0 (min t 1) ∈ Icc (0 : ℝ) unitSquareLoop.length := by
    rw [unitSquareLoop_length]; exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_right t 1)⟩
  have hlen :
      (unitSquareLoop.cyclicShift unitSquareLoop_isClosed (max 0 (min t 1)) ht₀).length = 1 :=
    by rw [length_cyclicShift, unitSquareLoop_length]
  rw [repeatLoop_unitSubcurve _ _ hlen hj, h1]

@[fun_prop]
lemma measurable_shiftedUnitSquareLoop (l : ℕ) : Measurable (shiftedUnitSquareLoop l) := by
  refine measurable_toArcLengthCurve
    (by simp_rw [shiftedUnitSquareLoop_length]; exact measurable_const) fun q ↦ ?_
  have hclamp : Continuous (fun t : ℝ ↦ max (0 : ℝ) (min t 1)) :=
    continuous_const.max (continuous_id.min continuous_const)
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have heq : (fun t : ℝ ↦ shiftedUnitSquareLoop 0 t (q : ℝ)) =
        fun t ↦ unitSquareLoop (max 0 (min t 1)) := funext fun t ↦ by
      dsimp only [shiftedUnitSquareLoop]; rw [repeatLoop_zero, const_apply, startPt_cyclicShift]
    rw [heq]; exact (unitSquareLoop.continuous.comp hclamp).measurable
  · let u : ℝ := max 0 (min (q : ℝ) (l : ℝ))
    let j : ℕ := min ⌊u⌋₊ (l - 1)
    have hj_lt : j < l := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hl Nat.zero_lt_one)
    have hu_mem : u ∈ Icc (0 : ℝ) (l : ℝ) :=
      ⟨le_max_left 0 _, max_le (Nat.cast_nonneg l) (min_le_right _ _)⟩
    let s : ℝ := u - (j : ℝ)
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := by
      rcases le_or_gt ⌊u⌋₊ (l - 1) with hle | hgt
      · have hj_eq : j = ⌊u⌋₊ := min_eq_left hle
        exact ⟨sub_nonneg.mpr (hj_eq ▸ Nat.floor_le hu_mem.1),
          by linarith [hj_eq ▸ Nat.lt_floor_add_one u]⟩
      · have hfl : (l : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast (show l ≤ ⌊u⌋₊ by omega)
        have hj_cast : (j : ℝ) = (l : ℝ) - 1 := by
          dsimp only [j]; rw [min_eq_right hgt.le, Nat.cast_sub hl, Nat.cast_one]
        exact ⟨by linarith [Nat.floor_le hu_mem.1], by linarith [hu_mem.2]⟩
    have heq : (fun t : ℝ ↦ shiftedUnitSquareLoop l t (q : ℝ)) = fun t ↦
        if s ≤ 1 - max 0 (min t 1) then unitSquareLoop (max 0 (min t 1) + s)
        else unitSquareLoop (s - 1 + max 0 (min t 1)) := funext fun t ↦ by
      rw [← (shiftedUnitSquareLoop l t).apply_clamp (q : ℝ), shiftedUnitSquareLoop_length]
      change shiftedUnitSquareLoop l t u = _
      rw [show u = (j : ℝ) + s by dsimp [s]; ring]; dsimp only [shiftedUnitSquareLoop]
      have ht₀ : max 0 (min t 1) ∈ Icc (0 : ℝ) unitSquareLoop.length := by
        rw [unitSquareLoop_length]; exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_right t 1)⟩
      have hlen1 :
          (unitSquareLoop.cyclicShift unitSquareLoop_isClosed (max 0 (min t 1)) ht₀).length = 1 :=
        by rw [length_cyclicShift, unitSquareLoop_length]
      rw [repeatLoop_apply _ _ hlen1 l j hj_lt s hs_mem]
      by_cases hbr : s ≤ 1 - max 0 (min t 1)
      · simp only [hbr, ↓reduceIte]
        exact unitSquareLoop.cyclicShift_apply_first unitSquareLoop_isClosed ht₀
          ⟨hs_mem.1, by rw [unitSquareLoop_length]; exact hbr⟩
      · simp only [hbr, ↓reduceIte]
        simpa only [unitSquareLoop_length] using
          unitSquareLoop.cyclicShift_apply_second unitSquareLoop_isClosed ht₀
            ⟨by rw [unitSquareLoop_length]; linarith, by rw [unitSquareLoop_length]; exact hs_mem.2⟩
    rw [heq]
    exact Measurable.ite
      ((isClosed_le continuous_const (continuous_const.sub hclamp)).measurableSet)
      (unitSquareLoop.continuous.comp (hclamp.add continuous_const)).measurable
      (unitSquareLoop.continuous.comp (continuous_const.add hclamp)).measurable

private lemma exists_admissible_finset_ge {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {T : MetricCurrent1 E} {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < T.totalMass) :
    ∃ (ω : ℕ → MetricForm1 E) (N : ℕ), IsAdmissibleMassSeq ω ∧
      r ≤ ∑ p ∈ Finset.range N, |T (ω p)| := by
  have hlt : ENNReal.ofReal r < ⨆ (ω : ℕ → MetricForm1 E), ⨆ (_ : IsAdmissibleMassSeq ω),
      ∑' p : ℕ, ENNReal.ofReal |T (ω p)| := by
    change ENNReal.ofReal r < T.eTotalMass
    rw [← ENNReal.ofReal_toReal T.eTotalMass_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (hr0.trans_lt hr)).mpr hr
  obtain ⟨ω, hlt⟩ := lt_iSup_iff.mp hlt
  obtain ⟨hω, hlt⟩ := lt_iSup_iff.mp hlt
  have hsum := T.summable_abs_eval_of_admissible hω
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hsum] at hlt
  have hlt_r : r < ∑' p : ℕ, |T (ω p)| :=
    (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp (zero_le.trans_lt hlt))).mp hlt
  obtain ⟨N, hN⟩ := (hsum.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds hlt_r)).exists
  exact ⟨ω, N, hω, hN.le⟩

/-- Canonical Paolini–Stepanov measure family on `ArcLengthCurve (ℝ × ℝ)` for `unitSquareCurrent`:
the pushforward of Lebesgue measure on $[0, 1)$ under `shiftedUnitSquareLoop l`. -/
@[expose] noncomputable def unitSquarePSMeasure (l : ℕ) : Measure (ArcLengthCurve (ℝ × ℝ)) :=
  Measure.map (shiftedUnitSquareLoop l) (volume.restrict (Ico (0 : ℝ) 1))

/-- Explicit unconditional Paolini–Stepanov decomposition family for `unitSquareCurrent`. -/
theorem isPaoliniStepanovFamily_unitSquareCurrent :
    IsPaoliniStepanovFamily unitSquareCurrent unitSquarePSMeasure := by
  let μ₀ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
  have hμ₀_univ : μ₀ univ = 1 := by simp [μ₀, Real.volume_Ico]
  have hμ₀_Icc : μ₀ = volume.restrict (Icc (0 : ℝ) 1) := Measure.restrict_congr_set Ico_ae_eq_Icc
  have heTotal : unitSquareCurrent.eTotalMass = 1 := by
    rw [← ENNReal.ofReal_toReal unitSquareCurrent.eTotalMass_ne_top]
    change ENNReal.ofReal unitSquareCurrent.totalMass = 1
    rw [unitSquareCurrent_totalMass, ENNReal.ofReal_one]
  refine ⟨fun l hl ↦ ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩, fun l hl j hj ↦ ?_⟩
  · rw [unitSquarePSMeasure,
      Measure.map_apply (measurable_shiftedUnitSquareLoop l) MeasurableSet.univ,
      preimage_univ, heTotal]; exact hμ₀_univ
  · intro ω
    have hmeas_ω : Measurable (fun γ : ArcLengthCurve (ℝ × ℝ) ↦ γ.toMetricCurrent1 ω) :=
      measurable_currentEval ω.hf.isLip ω.hπ
    rw [unitSquarePSMeasure, integral_map (measurable_shiftedUnitSquareLoop l).aemeasurable
      hmeas_ω.aestronglyMeasurable]
    simp_rw [shiftedUnitSquareLoop_toMetricCurrent1, MetricCurrent1.smul_apply]
    rw [integral_const, Measure.real_def,
      show (volume.restrict (Ico (0 : ℝ) 1)) univ = 1 from hμ₀_univ,
      ENNReal.toReal_one, one_smul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hl.ne')]
  · rw [unitSquarePSMeasure,
      Measure.map_map measurable_startPt (measurable_shiftedUnitSquareLoop l),
      unitSquareCurrent_massMeasure_eq_lengthMeasure, lengthMeasure_def, unitSquareLoop_length,
      ← hμ₀_Icc]
    exact Measure.map_congr <| (ae_restrict_mem measurableSet_Ico).mono fun t ht ↦
      shiftedUnitSquareLoop_startPt l ⟨ht.1, ht.2.le⟩
  · rw [unitSquarePSMeasure,
      Measure.map_map measurable_endPt (measurable_shiftedUnitSquareLoop l),
      unitSquareCurrent_massMeasure_eq_lengthMeasure, lengthMeasure_def, unitSquareLoop_length,
      ← hμ₀_Icc]
    exact Measure.map_congr <| (ae_restrict_mem measurableSet_Ico).mono fun t ht ↦
      shiftedUnitSquareLoop_endPt l ⟨ht.1, ht.2.le⟩
  · have happrox : ∀ m : ℕ, ∃ (ω : ℕ → MetricForm1 (ℝ × ℝ)) (N : ℕ), IsAdmissibleMassSeq ω ∧
        1 - 1 / ((m : ℝ) + 1) ≤ ∑ p ∈ Finset.range N, |unitSquareCurrent (ω p)| := fun m ↦
      exists_admissible_finset_ge
        (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity)))
        (by rw [unitSquareCurrent_totalMass]
            linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
    let ωSeq : ℕ → ℕ → MetricForm1 (ℝ × ℝ) := fun m ↦ (happrox m).choose
    let NSeq : ℕ → ℕ := fun m ↦ (happrox m).choose_spec.choose
    let S : Set (ArcLengthCurve (ℝ × ℝ)) :=
      {γ | γ.length = (l : ℝ)} ∩ ⋂ m : ℕ,
        {γ | (l : ℝ) * (1 - 1 / ((m : ℝ) + 1)) ≤
          ∑ p ∈ Finset.range (NSeq m), |γ.toMetricCurrent1 (ωSeq m p)|}
    have hS_meas : MeasurableSet S :=
      (measurable_length (measurableSet_singleton (l : ℝ))).inter <|
        MeasurableSet.iInter fun m ↦
          (Finset.measurable_sum (Finset.range (NSeq m)) fun p _ ↦
            continuous_abs.measurable.comp
              (measurable_currentEval (ωSeq m p).hf.isLip (ωSeq m p).hπ)) measurableSet_Ici
    have hS_ae : ∀ᵐ γ ∂(unitSquarePSMeasure l), γ ∈ S := by
      rw [unitSquarePSMeasure,
        ae_map_iff (p := (· ∈ S)) (measurable_shiftedUnitSquareLoop l).aemeasurable hS_meas]
      refine Eventually.of_forall fun t ↦
        ⟨shiftedUnitSquareLoop_length l t, mem_iInter.mpr fun m ↦ ?_⟩
      change (l : ℝ) * (1 - 1 / ((m : ℝ) + 1)) ≤
        ∑ p ∈ Finset.range (NSeq m), |(shiftedUnitSquareLoop l t).toMetricCurrent1 (ωSeq m p)|
      simp_rw [shiftedUnitSquareLoop_toMetricCurrent1, MetricCurrent1.smul_apply,
        abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) l), ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (happrox m).choose_spec.choose_spec.2 (Nat.cast_nonneg l)
    filter_upwards [hS_ae] with γ ⟨hγlen, hγm⟩
    refine ⟨le_antisymm (γ.totalMass_toMetricCurrent1_le_length.trans_eq hγlen) ?_, hγlen⟩
    have hle_m : ∀ m : ℕ, (l : ℝ) * (1 - 1 / ((m : ℝ) + 1)) ≤ γ.toMetricCurrent1.totalMass :=
      fun m ↦ by
        have hadm := (happrox m).choose_spec.choose_spec.1
        have hsum := γ.toMetricCurrent1.summable_abs_eval_of_admissible hadm
        exact (mem_iInter.mp hγm m).trans <|
          (hsum.sum_le_tsum (Finset.range (NSeq m)) fun _ _ ↦ abs_nonneg _).trans
            (γ.toMetricCurrent1.tsum_abs_eval_le_totalMass hadm)
    have htend_l : Tendsto (fun m : ℕ ↦ (l : ℝ) * (1 - 1 / ((m : ℝ) + 1))) atTop (𝓝 (l : ℝ)) := by
      have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub h0).const_mul (l : ℝ)
    exact le_of_tendsto htend_l (Eventually.of_forall hle_m)
  · rw [unitSquarePSMeasure, unitSquarePSMeasure,
      Measure.map_map (measurable_unitSubcurve j) (measurable_shiftedUnitSquareLoop l)]
    exact Measure.map_congr (Eventually.of_forall fun t ↦ shiftedUnitSquareLoop_unitSubcurve hj t)

/-- Genuine non-zero witness: `unitSquareCurrent` ($\mathbb{M} = 1$) unconditionally admits a
Paolini–Stepanov decomposition. -/
theorem hasPaoliniStepanovDecomposition_unitSquareCurrent :
    HasPaoliniStepanovDecomposition unitSquareCurrent :=
  ⟨unitSquarePSMeasure, isPaoliniStepanovFamily_unitSquareCurrent⟩

end UnitSquareWitness

section DecompositionAndCorollaries

/-- **Paolini-Stepanov Curve-Measure Decomposition Theorem** (E. Paolini and E. Stepanov,
*J. Funct. Anal.* **263** (2012), 3358-3390, Theorem 5.1; *J. Funct. Anal.* **264** (2013),
1269-1295, Theorem 3.1, Proposition 4.2, and Remark 4.3): on every complete separable metric space
`E` equipped with its Borel $\sigma$-algebra, every boundaryless one-dimensional
Ambrosio-Kirchheim metric current `T : MetricCurrent1 E` admits a Paolini-Stepanov curve-measure
decomposition. -/
theorem MetricCurrent1.exists_isPaoliniStepanovFamily
    {E : Type u} [MetricSpace E] [CompleteSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (T : MetricCurrent1 E) (hT : T.IsBoundaryless) :
    HasPaoliniStepanovDecomposition T := by
  by_cases hT0 : T = 0
  · exact hT0 ▸ hasPaoliniStepanovDecomposition_zero
  · have hne : Nonempty E := by
      by_contra hempty
      exact hT0 (MetricCurrent1.ext fun ω ↦
        (T.locality ω 0 fun x _ ↦ (hempty ⟨x⟩).elim).trans (MetricCurrent1.zero_apply ω).symm)
    have hM_ne : T.totalMass ≠ 0 := mt T.totalMass_eq_zero_iff.mp hT0
    have hM_pos : 0 < T.totalMass := lt_of_le_of_ne T.totalMass_nonneg hM_ne.symm
    let S : MetricCurrent1 E := (T.totalMass)⁻¹ • T
    have hS_bdry : S.IsBoundaryless := hT.smul (T.totalMass)⁻¹
    have hS_mass : S.totalMass = 1 := by
      dsimp only [S]
      rw [MetricCurrent1.totalMass_smul, abs_of_pos (inv_pos.mpr hM_pos),
        inv_mul_cancel₀ hM_pos.ne']
    have hS_ps : HasPaoliniStepanovDecomposition S :=
      S.exists_unitMassPaoliniStepanovMeasures hS_bdry hS_mass
    have h_res := hS_ps.smul hM_pos
    have h_scale : T.totalMass • S = T := by
      dsimp only [S]
      rw [smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul]
    rwa [h_scale] at h_res

/-- **Characterization of boundaryless one-currents on Polish metric spaces**: on a complete
separable metric space `E` equipped with its Borel $\sigma$-algebra, a $1$-current
`T : MetricCurrent1 E` is boundaryless if and only if it admits a Paolini-Stepanov decomposition. -/
theorem MetricCurrent1.isBoundaryless_iff_hasPaoliniStepanovDecomposition
    {E : Type u} [MetricSpace E] [CompleteSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] (T : MetricCurrent1 E) :
    T.IsBoundaryless ↔ HasPaoliniStepanovDecomposition T :=
  ⟨T.exists_isPaoliniStepanovFamily, fun ⟨_, hη⟩ ↦ hη.isBoundaryless⟩

/-- **Unit-length curve measure representation**: every boundaryless $1$-current `T` on a complete
separable Borel metric space is represented by a single Borel measure `η₁` on unit-length full-mass
curves with start and end marginals equal to `T.massMeasure`. -/
theorem MetricCurrent1.exists_unitLengthCurveMeasure
    {E : Type u} [MetricSpace E] [CompleteSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (T : MetricCurrent1 E) (hT : T.IsBoundaryless) :
    ∃ η₁ : Measure (ArcLengthCurve E),
      η₁ univ = T.eTotalMass ∧
      (∀ ω : MetricForm1 E, T ω = ∫ γ, γ.toMetricCurrent1 ω ∂η₁) ∧
      Measure.map ArcLengthCurve.startPt η₁ = T.massMeasure ∧
      Measure.map ArcLengthCurve.endPt η₁ = T.massMeasure ∧
      (∀ᵐ γ ∂η₁, γ.toMetricCurrent1.totalMass = 1 ∧ γ.length = 1) := by
  obtain ⟨η, hη⟩ := T.exists_isPaoliniStepanovFamily hT
  refine ⟨η 1, hη.measure_univ Nat.zero_lt_one, fun ω ↦ ?_,
    hη.map_startPt Nat.zero_lt_one, hη.map_endPt Nat.zero_lt_one, ?_⟩
  · simpa using hη.eval_eq Nat.zero_lt_one ω
  · simpa using hη.ae_mass_and_length Nat.zero_lt_one

/-- **Extended minimal-mass identity for boundaryless one-currents**: on a complete separable Borel
metric space, `T.massMeasure univ = T.eTotalMass` whenever `T.IsBoundaryless`. -/
theorem MetricCurrent1.massMeasure_univ_eq_eTotalMass_of_isBoundaryless
    {E : Type u} [MetricSpace E] [CompleteSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (T : MetricCurrent1 E) (hT : T.IsBoundaryless) :
    T.massMeasure univ = T.eTotalMass :=
  let ⟨_, hη⟩ := T.exists_isPaoliniStepanovFamily hT
  hη.massMeasure_univ_eq_eTotalMass

/-- **Real minimal-mass identity for boundaryless one-currents**: on a complete separable Borel
metric space, `T.massMeasure.real univ = T.totalMass` whenever `T.IsBoundaryless`. -/
theorem MetricCurrent1.massMeasure_real_univ_eq_totalMass_of_isBoundaryless
    {E : Type u} [MetricSpace E] [CompleteSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (T : MetricCurrent1 E) (hT : T.IsBoundaryless) :
    T.massMeasure.real univ = T.totalMass :=
  let ⟨_, hη⟩ := T.exists_isPaoliniStepanovFamily hT
  hη.massMeasure_real_univ_eq_totalMass

end DecompositionAndCorollaries

end

end PaperLib.MeasureTheory
