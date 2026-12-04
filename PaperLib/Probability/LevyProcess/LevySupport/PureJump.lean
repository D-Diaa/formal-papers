module

public import PaperLib.Probability.LevyProcess.LevySupport.SmallJump

import PaperLib.Probability.LevyProcess.SubordinatorFourier
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# Canonical Pure-Jump Real Lévy Processes from Poisson Random Measures

Canonical one-sided large-jump subordinators, closure of càdlàg Lévy processes under independent
sums and differences, and the combined canonical pure-jump real Lévy process associated with an
arbitrary real Lévy measure `ν`:

1. **One-sided large-jump subordinator on `[1, ∞)`**: `oneSidedLargeJump` via `prmSubordinator`,
   inheriting subordinator law, characteristic function, and independence from `oneSidedSmallJump`.
2. **Independent Lévy closure and combined pure-jump process**: `IsLevyProcess.add_of_indepFun`,
   `IsLevyProcess.sub_of_indepFun`, `symmSmallJumpProcess`, `posLargeJumpProcess`,
   `negLargeJumpProcess`, `largeJumpProcess`, `canonicalPureJumpProcess`, exact characteristic
   functions (general and symmetric), and `IsLevyItoDecomposition`.

## Main definitions

* `PaperLib.ProbabilityTheory.oneSidedLargeJump`,
  `PaperLib.ProbabilityTheory.symmSmallJumpProcess`,
  `PaperLib.ProbabilityTheory.posLargeJumpProcess`,
  `PaperLib.ProbabilityTheory.negLargeJumpProcess`,
  `PaperLib.ProbabilityTheory.largeJumpProcess`,
  `PaperLib.ProbabilityTheory.canonicalPureJumpProcess`.

## Main results

* `PaperLib.ProbabilityTheory.isSubordinator_oneSidedLargeJump`,
  `PaperLib.ProbabilityTheory.hasZeroDriftSubordinatorLaw_oneSidedLargeJump`,
  `PaperLib.ProbabilityTheory.charFun_map_oneSidedLargeJump`,
  `PaperLib.ProbabilityTheory.indepFun_oneSidedSmallJump_oneSidedLargeJump`.
* `PaperLib.ProbabilityTheory.IsLevyProcess.add_of_indepFun`,
  `PaperLib.ProbabilityTheory.IsLevyProcess.sub_of_indepFun`,
  `PaperLib.ProbabilityTheory.isLevyProcess_canonicalPureJumpProcess`,
  `PaperLib.ProbabilityTheory.charFun_map_canonicalPureJumpProcess`,
  `PaperLib.ProbabilityTheory.charFun_map_canonicalPureJumpProcess_of_symm`,
  `PaperLib.ProbabilityTheory.isLevyItoDecomposition_canonicalPureJumpProcess`.

## References

* D. Applebaum, *Lévy Processes and Stochastic Calculus*, 2nd ed., Cambridge University Press,
  2009, DOI: `10.1017/CBO9780511809781`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  DOI: `10.1007/978-3-030-61871-1`.
* R. C. Dalang and T. Humeau, *Lévy processes and Lévy white noise as tempered distributions*,
  Ann. Probab. **45** (2017), 4389–4418, DOI: `10.1214/16-AOP1168`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open TauCeti.Probability (IsPoissonRandomMeasure)
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace PaperLib.ProbabilityTheory

private theorem isPRM_poissonLaw_prod' {ν : Measure ℝ} [SigmaFinite ν] :
    IsPoissonRandomMeasure (((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw) id
      ((volume.restrict (Ioi (0 : ℝ))).prod ν) :=
  TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
    fun _ hf ↦ Measure.laplaceFunctional_poissonLaw _ hf

private theorem norm_cexp_mul_I_sub_one_sub_le'' (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖ ≤ 3 * θ ^ 2 := by
  by_cases hθ : |θ| ≤ 1
  · have h1 := Complex.norm_exp_sub_one_sub_id_le
      (by simpa [Complex.norm_real, Real.norm_eq_abs] using hθ : ‖(θ : ℂ) * Complex.I‖ ≤ 1)
    rw [show ‖(θ : ℂ) * Complex.I‖ ^ 2 = θ ^ 2 by simp [Complex.norm_real, Real.norm_eq_abs]] at h1
    nlinarith [sq_nonneg θ]
  · have hgt : 1 < |θ| := not_le.mp hθ
    have hexp : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by simp [Complex.norm_exp_ofReal_mul_I]
    calc ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖
        ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ + ‖(θ : ℂ) * Complex.I‖ := norm_sub_le _ _
      _ ≤ (‖Complex.exp ((θ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖) + |θ| :=
          add_le_add (norm_sub_le _ _) (by simp [Complex.norm_real, Real.norm_eq_abs])
      _ = 2 + |θ| := by rw [hexp, norm_one]; ring
      _ ≤ 3 * θ ^ 2 := by nlinarith [sq_abs θ]

/-! ### Part 1: One-sided large-jump subordinator on `[1, ∞)` -/

section OneSidedLargeJump

/-- Canonical one-sided large-jump subordinator on `[1, ∞)` defined via `prmSubordinator`. -/
def oneSidedLargeJump (μ : Measure ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) : ℝ :=
  prmSubordinator (μ.restrict (Ici 1)) t (ω.restrict (univ ×ˢ Ici 1))

/-- Defining equation for `PaperLib.ProbabilityTheory.oneSidedLargeJump`. -/
theorem oneSidedLargeJump_def (μ : Measure ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) :
    oneSidedLargeJump μ t ω =
      prmSubordinator (μ.restrict (Ici 1)) t (ω.restrict (univ ×ˢ Ici 1)) := by rfl

@[simp, grind =]
theorem oneSidedLargeJump_zero (μ : Measure ℝ) (ω : Measure (ℝ × ℝ)) :
    oneSidedLargeJump μ 0 ω = 0 := by
  classical rw [oneSidedLargeJump_def, prmSubordinator_def]; split_ifs <;> simp

private theorem isSubordinatorLevyMeasure_restrict_Ici_one {μ : Measure ℝ}
    (hμ : IsLevyMeasure μ) : IsSubordinatorLevyMeasure (μ.restrict (Ici 1)) := by
  have hIic : (μ.restrict (Ici 1)) (Iic 0) = 0 := by
    rw [Measure.restrict_apply measurableSet_Iic,
      show Iic (0 : ℝ) ∩ Ici 1 = ∅ from eq_empty_iff_forall_notMem.mpr fun _ h ↦
        not_le_of_gt (lt_of_le_of_lt h.1 zero_lt_one) h.2, measure_empty]
  refine isSubordinatorLevyMeasure_iff.mpr ⟨⟨hμ.restrict (Ici 1), hIic⟩, ?_⟩
  rw [Measure.restrict_restrict measurableSet_Ioo,
    show Ioo (0 : ℝ) 1 ∩ Ici 1 = ∅ from eq_empty_iff_forall_notMem.mpr fun _ h ↦
      not_lt_of_ge h.2 h.1.2,
    Measure.restrict_empty, lintegral_zero_measure]
  exact ENNReal.zero_lt_top

private theorem isFiniteMeasure_restrict_Ici_one {μ : Measure ℝ} (hμ : IsLevyMeasure μ) :
    IsFiniteMeasure (μ.restrict (Ici 1)) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono fun x hx ↦ show (1 / 2 : ℝ) < |x| by
      have hx1 : (1 : ℝ) ≤ x := hx
      rw [abs_of_nonneg (zero_le_one.trans hx1)]; linarith).trans_lt
      (IsLevyMeasure.measure_abs_gt_lt_top hμ (by norm_num))⟩

private theorem measurePreserving_restrict_Ici_one {μ : Measure ℝ} (hμ : IsLevyMeasure μ) :
    have : SigmaFinite (μ.restrict (Ici 1)) := (isFiniteMeasure_restrict_Ici_one hμ).toSigmaFinite
    MeasurePreserving (fun ω : Measure (ℝ × ℝ) ↦ ω.restrict (univ ×ˢ Ici 1))
      (canonicalPureJumpLaw μ)
      (((volume.restrict (Ioi (0 : ℝ))).prod (μ.restrict (Ici 1))).poissonLaw) := by
  have : SigmaFinite (μ.restrict (Ici 1)) := (isFiniteMeasure_restrict_Ici_one hμ).toSigmaFinite
  have hm : Measurable (fun ω : Measure (ℝ × ℝ) ↦ ω.restrict (univ ×ˢ Ici 1)) :=
    Measure.measurable_measure.mpr fun A hA ↦ by
      simpa [Measure.restrict_apply hA] using
        Measure.measurable_coe (hA.inter (MeasurableSet.univ.prod measurableSet_Ici))
  refine ⟨hm, ?_⟩
  have hprm : IsPoissonRandomMeasure (canonicalPureJumpLaw μ)
      (fun ω : Measure (ℝ × ℝ) ↦ ω.restrict (univ ×ˢ Ici 1))
      ((volume.restrict (Ioi (0 : ℝ))).prod (μ.restrict (Ici 1))) := by
    let _ := hμ.sigmaFinite
    rw [show (volume.restrict (Ioi (0 : ℝ))).prod (μ.restrict (Ici 1)) =
        ((volume.restrict (Ioi (0 : ℝ))).prod μ).restrict (univ ×ˢ Ici 1) by
      simpa only [Measure.restrict_univ] using
        (Measure.prod_restrict (μ := volume.restrict (Ioi (0 : ℝ))) (ν := μ) univ (Ici 1))]
    exact (isPRM_canonicalPureJumpLaw hμ).restrict (MeasurableSet.univ.prod measurableSet_Ici)
  simpa only [Measure.map_id] using (hprm.identDistrib isPRM_poissonLaw_prod').map_eq

/-- Pointwise measurability of `oneSidedLargeJump μ t` for any Lévy measure `μ`. -/
@[fun_prop]
theorem measurable_oneSidedLargeJump {μ : Measure ℝ} (hμ : IsLevyMeasure μ) (t : ℝ) :
    Measurable (oneSidedLargeJump μ t) := by
  have : SigmaFinite (μ.restrict (Ici 1)) := (isFiniteMeasure_restrict_Ici_one hμ).toSigmaFinite
  by_cases ht : 0 ≤ t
  · have hm := (isSubordinator_prmSubordinator
      (isSubordinatorLevyMeasure_restrict_Ici_one hμ)).1.measurable_eval ht
    exact hm.comp (measurePreserving_restrict_Ici_one hμ).measurable
  · rw [show oneSidedLargeJump μ t = fun _ ↦ 0 from funext fun ω ↦ by
      classical simp [oneSidedLargeJump_def, prmSubordinator_def, ht]]
    exact measurable_const

/-- `oneSidedLargeJump μ` is a càdlàg subordinator under `canonicalPureJumpLaw μ`. -/
theorem isSubordinator_oneSidedLargeJump {μ : Measure ℝ} (hμ : IsLevyMeasure μ) :
    IsSubordinator (canonicalPureJumpLaw μ) (oneSidedLargeJump μ) := by
  have : SigmaFinite (μ.restrict (Ici 1)) := (isFiniteMeasure_restrict_Ici_one hμ).toSigmaFinite
  let _ := isProbabilityMeasure_canonicalPureJumpLaw hμ
  exact (isSubordinator_prmSubordinator
    (isSubordinatorLevyMeasure_restrict_Ici_one hμ)).comp_measurePreserving
    (measurePreserving_restrict_Ici_one hμ)

/-- `oneSidedLargeJump μ` has zero-drift subordinator law with Lévy measure `μ|_{[1, ∞)}`. -/
theorem hasZeroDriftSubordinatorLaw_oneSidedLargeJump {μ : Measure ℝ} (hμ : IsLevyMeasure μ) :
    HasZeroDriftSubordinatorLaw (canonicalPureJumpLaw μ) (oneSidedLargeJump μ)
      (μ.restrict (Ici 1)) := by
  have : SigmaFinite (μ.restrict (Ici 1)) := (isFiniteMeasure_restrict_Ici_one hμ).toSigmaFinite
  let _ := isProbabilityMeasure_canonicalPureJumpLaw hμ
  exact (hasZeroDriftSubordinatorLaw_prmSubordinator
    (isSubordinatorLevyMeasure_restrict_Ici_one hμ)).comp_measurePreserving
    (measurePreserving_restrict_Ici_one hμ)

/-- Characteristic function of `oneSidedLargeJump μ t` under `canonicalPureJumpLaw μ`. -/
theorem charFun_map_oneSidedLargeJump {μ : Measure ℝ} (hμ : IsLevyMeasure μ)
    {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    charFun ((canonicalPureJumpLaw μ).map (oneSidedLargeJump μ t)) u =
      Complex.exp ((t : ℂ) * ∫ x in Ici (1 : ℝ),
        (Complex.exp ((u * x : ℝ) * Complex.I) - 1) ∂μ) := by
  have hlaw := hasZeroDriftSubordinatorLaw_oneSidedLargeJump hμ
  rw [charFun_apply_real,
    integral_map (f := fun x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I))
      (measurable_oneSidedLargeJump hμ t).aemeasurable (by fun_prop),
    show (fun ω ↦ Complex.exp ((u : ℂ) * (oneSidedLargeJump μ t ω : ℂ) * Complex.I)) =
      fun ω ↦ Complex.exp (Complex.I * (u : ℂ) * (oneSidedLargeJump μ t ω : ℂ)) from
    funext fun _ ↦ by ring_nf, hlaw.charFun_eq ht u, subordinatorCharExponent_def,
    Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_right.mpr (Ici_subset_Ioi.mpr zero_lt_one),
    show -(t : ℂ) * ∫ x in Ici (1 : ℝ), (1 - Complex.exp (Complex.I * (u : ℂ) * (x : ℂ))) ∂μ =
      (t : ℂ) * -∫ x in Ici (1 : ℝ), (1 - Complex.exp (Complex.I * (u : ℂ) * (x : ℂ))) ∂μ by ring,
    ← integral_neg]
  congr 2; exact setIntegral_congr_fun measurableSet_Ici fun x _ ↦ by push_cast; ring_nf

/-- `oneSidedSmallJump μ` and `oneSidedLargeJump μ` are independent processes under
`canonicalPureJumpLaw μ`. -/
theorem indepFun_oneSidedSmallJump_oneSidedLargeJump {μ : Measure ℝ}
    (hμ : IsSpectrallyPositiveLevyMeasure μ) :
    IndepFun (fun ω (t : ℝ≥0) ↦ oneSidedSmallJump μ (t : ℝ) ω)
      (fun ω (t : ℝ≥0) ↦ oneSidedLargeJump μ (t : ℝ) ω) (canonicalPureJumpLaw μ) := by
  have hdisj : Disjoint ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) ((univ : Set ℝ) ×ˢ Ici (1 : ℝ)) :=
    Set.disjoint_prod.mpr (Or.inr (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.2))
  have hind := (isPRM_canonicalPureJumpLaw hμ.1).indepFun_restrict
    (MeasurableSet.univ.prod measurableSet_Ioo) (MeasurableSet.univ.prod measurableSet_Ici) hdisj
  let Φ₁ (ξ : Measure (ℝ × ℝ)) (t : ℝ≥0) : ℝ := oneSidedSmallJump μ (t : ℝ) ξ
  let Φ₂ (ξ : Measure (ℝ × ℝ)) (t : ℝ≥0) : ℝ := prmSubordinator (μ.restrict (Ici 1)) (t : ℝ) ξ
  have hΦ₁ : Measurable Φ₁ := Measurable.of_eval fun t ↦ measurable_oneSidedSmallJump μ (t : ℝ)
  have hΦ₂ : Measurable Φ₂ := by
    have : SigmaFinite (μ.restrict (Ici 1)) := (isFiniteMeasure_restrict_Ici_one hμ.1).toSigmaFinite
    exact Measurable.of_eval fun t ↦ (isSubordinator_prmSubordinator
      (isSubordinatorLevyMeasure_restrict_Ici_one hμ.1)).1.measurable_eval t.2
  refine (hind.comp hΦ₁ hΦ₂).congr (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
  · ext t; exact oneSidedSmallJump_restrict_Ioo μ (t : ℝ) ω
  · ext t; exact (oneSidedLargeJump_def μ (t : ℝ) ω).symm

end OneSidedLargeJump

/-! ### Part 2: Independent Lévy closure and combined canonical pure-jump process -/

section CombinedPureJump

private lemma iIndepFun_prod_pair' {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace E] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₂] {n : ℕ} {Y₁ : Fin n → Ω₁ → E} {Y₂ : Fin n → Ω₂ → E}
    (hY₁m : ∀ i, Measurable (Y₁ i)) (hY₂m : ∀ i, Measurable (Y₂ i))
    (hY₁ : iIndepFun Y₁ P₁) (hY₂ : iIndepFun Y₂ P₂) :
    iIndepFun (fun i (p : Ω₁ × Ω₂) ↦ (Y₁ i p.1, Y₂ i p.2)) (P₁.prod P₂) := by
  classical rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S s hs
  let g (i : Fin n) (x : E) : ℝ≥0∞ := (P₂.map (Y₂ i)) (Prod.mk x ⁻¹' if i ∈ S then s i else univ)
  have hm (i : Fin n) : Measurable (fun p : Ω₁ × Ω₂ ↦ (Y₁ i p.1, Y₂ i p.2)) :=
    ((hY₁m i).comp measurable_fst).prodMk ((hY₂m i).comp measurable_snd)
  have hgm (i : Fin n) : Measurable (g i) :=
    measurable_measure_prodMk_left (by by_cases hi : i ∈ S <;> simp [hi, hs])
  have hg_eq {i} (hi : i ∈ S) (x : E) : g i x = P₂ ((Y₂ i) ⁻¹' (Prod.mk x ⁻¹' s i)) := by
    simp only [g, ite_eq_left_iff.mpr fun h ↦ absurd hi h,
      Measure.map_apply (hY₂m i) (measurable_prodMk_left (hs i hi))]
  have hmi : MeasurableSet (⋂ i ∈ S, (fun p : Ω₁ × Ω₂ ↦ (Y₁ i p.1, Y₂ i p.2)) ⁻¹' s i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ hm i (hs i hi)
  rw [Measure.prod_apply hmi, show (fun ω₁ ↦ P₂ (Prod.mk ω₁ ⁻¹'
      ⋂ i ∈ S, (fun p : Ω₁ × Ω₂ ↦ (Y₁ i p.1, Y₂ i p.2)) ⁻¹' s i)) =
      fun ω₁ ↦ ∏ i ∈ S, g i (Y₁ i ω₁) from funext fun ω₁ ↦ by
    rw [show Prod.mk ω₁ ⁻¹' (⋂ i ∈ S, (fun p : Ω₁ × Ω₂ ↦ (Y₁ i p.1, Y₂ i p.2)) ⁻¹' s i) =
        ⋂ i ∈ S, (Y₂ i) ⁻¹' (Prod.mk (Y₁ i ω₁) ⁻¹' s i) by ext; simp,
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hY₂) S
        (fun i hi ↦ measurable_prodMk_left (hs i hi))]
    exact Finset.prod_congr rfl fun i hi ↦ (hg_eq hi _).symm,
    lintegral_prod_eq_prod_lintegral_of_indepFun S (fun i ω₁ ↦ g i (Y₁ i ω₁))
      (hY₁.comp g hgm) (fun i ↦ (hgm i).comp (hY₁m i))]
  exact Finset.prod_congr rfl fun i hi ↦ by
    rw [Measure.prod_apply (hm i (hs i hi))]; exact lintegral_congr fun ω₁ ↦ hg_eq hi (Y₁ i ω₁)

private lemma iIndepFun_eval_map {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {n : ℕ} {Δ : Ω → Fin n → E} (hΔm : Measurable Δ)
    (hΔ : iIndepFun (fun i ω ↦ Δ ω i) P) : iIndepFun (fun i (v : Fin n → E) ↦ v i) (P.map Δ) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S s hs
  have hmi : MeasurableSet (⋂ i ∈ S, (fun v : Fin n → E ↦ v i) ⁻¹' s i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ (measurable_pi_apply i) (hs i hi)
  rw [Measure.map_apply hΔm hmi, show Δ ⁻¹' (⋂ i ∈ S, (fun v : Fin n → E ↦ v i) ⁻¹' s i) =
      ⋂ i ∈ S, (fun ω ↦ Δ ω i) ⁻¹' s i by ext; simp,
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hΔ) S hs]
  exact Finset.prod_congr rfl fun i hi ↦
    (Measure.map_apply hΔm ((measurable_pi_apply i) (hs i hi))).symm

/-- The sum of two process-independent càdlàg Lévy processes on the same probability space is a
càdlàg Lévy process. -/
theorem IsLevyProcess.add_of_indepFun {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    {P : Measure Ω} {X₁ X₂ : ℝ → Ω → E} (h₁ : IsLevyProcess P X₁) (h₂ : IsLevyProcess P X₂)
    (hind : IndepFun (fun ω (t : ℝ≥0) ↦ X₁ (t : ℝ) ω) (fun ω (t : ℝ≥0) ↦ X₂ (t : ℝ) ω) P) :
    IsLevyProcess P (fun t ω ↦ X₁ t ω + X₂ t ω) := by
  have hP := h₁.isProbabilityMeasure
  refine isLevyProcess_iff.mpr ⟨isLevyProcessInProb_iff.mpr ⟨hP,
    fun t ht ↦ (h₁.measurable_eval ht).add (h₂.measurable_eval ht),
    ae_of_all _ fun ω ↦ by simp [h₁.zero_apply ω, h₂.zero_apply ω], ?_, ?_, ?_⟩,
    fun ω ↦ (h₁.isCadlag ω).add (h₂.isCadlag ω),
    fun ω ↦ by simp [h₁.zero_apply ω, h₂.zero_apply ω]⟩
  · intro n t ht
    let Δ₁ (ω : Ω) (i : Fin n) : E := X₁ (t (Fin.succ i) : ℝ) ω - X₁ (t (Fin.castSucc i) : ℝ) ω
    let Δ₂ (ω : Ω) (i : Fin n) : E := X₂ (t (Fin.succ i) : ℝ) ω - X₂ (t (Fin.castSucc i) : ℝ) ω
    have hΔ₁m : Measurable Δ₁ := measurable_pi_iff.mpr fun i ↦
      (h₁.measurable_eval (t (Fin.succ i)).2).sub (h₁.measurable_eval (t (Fin.castSucc i)).2)
    have hΔ₂m : Measurable Δ₂ := measurable_pi_iff.mpr fun i ↦
      (h₂.measurable_eval (t (Fin.succ i)).2).sub (h₂.measurable_eval (t (Fin.castSucc i)).2)
    have hindΔ : IndepFun Δ₁ Δ₂ P := (hind.comp
      (measurable_pi_iff.mpr fun i : Fin n ↦
        (measurable_pi_apply (t (Fin.succ i))).sub (measurable_pi_apply (t (Fin.castSucc i))))
      (measurable_pi_iff.mpr fun i : Fin n ↦ (measurable_pi_apply (t (Fin.succ i))).sub
        (measurable_pi_apply (t (Fin.castSucc i))))).congr
      (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun _ ↦ rfl)
    let P₁ := P.map Δ₁; let P₂ := P.map Δ₂
    have hP₁ : IsProbabilityMeasure P₁ :=
      ⟨by rw [Measure.map_apply hΔ₁m MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hP₂ : IsProbabilityMeasure P₂ :=
      ⟨by rw [Measure.map_apply hΔ₂m MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hmap_prod : P.map (fun ω ↦ (Δ₁ ω, Δ₂ ω)) = P₁.prod P₂ :=
      (indepFun_iff_map_prod_eq_prod_map_map hΔ₁m.aemeasurable hΔ₂m.aemeasurable).mp hindΔ
    have hprod_ind := (iIndepFun_prod_pair' (fun i ↦ measurable_pi_apply i)
      (fun i ↦ measurable_pi_apply i) (iIndepFun_eval_map hΔ₁m (h₁.hasIndepIncrements n t ht))
      (iIndepFun_eval_map hΔ₂m (h₂.hasIndepIncrements n t ht))).comp
      (fun (_ : Fin n) (q : E × E) ↦ q.1 + q.2) (fun _ ↦ measurable_add)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hprod_ind ⊢; intro S s hs
    have hmp : Measurable (fun ω ↦ (Δ₁ ω, Δ₂ ω)) := hΔ₁m.prodMk hΔ₂m
    have hmi (i : Fin n) (hi : i ∈ S) : MeasurableSet (((fun q : E × E ↦ q.1 + q.2) ∘
        fun p : (Fin n → E) × (Fin n → E) ↦ (p.1 i, p.2 i)) ⁻¹' s i) :=
      (measurable_add.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))) (hs i hi)
    have hmiS : MeasurableSet (⋂ i ∈ S, (((fun q : E × E ↦ q.1 + q.2) ∘
        fun p : (Fin n → E) × (Fin n → E) ↦ (p.1 i, p.2 i)) ⁻¹' s i)) :=
      MeasurableSet.biInter S.countable_toSet hmi
    have hprod_res := hprod_ind S hs
    rw [← hmap_prod, Measure.map_apply hmp hmiS] at hprod_res
    have hcongr : (fun ω ↦ (Δ₁ ω, Δ₂ ω)) ⁻¹' (⋂ i ∈ S, ((fun q : E × E ↦ q.1 + q.2) ∘
        fun p : (Fin n → E) × (Fin n → E) ↦ (p.1 i, p.2 i)) ⁻¹' s i) =
        ⋂ i ∈ S, (fun ω ↦ (X₁ (t i.succ : ℝ) ω + X₂ (t i.succ : ℝ) ω) -
          (X₁ (t i.castSucc : ℝ) ω + X₂ (t i.castSucc : ℝ) ω)) ⁻¹' s i := by
      ext ω; simp only [mem_preimage, mem_iInter, comp_apply, Δ₁, Δ₂, add_sub_add_comm]
    rw [← hcongr, hprod_res]
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [Measure.map_apply hmp (hmi i hi)]
      exact congr_arg (fun f : Ω → E ↦ P (f ⁻¹' s i))
        (funext fun ω ↦ by dsimp only [comp_apply, Δ₁, Δ₂]; abel)
  · intro s t hs hst
    have hm₁ : Measurable (fun ω ↦ X₁ t ω - X₁ s ω) :=
      (h₁.measurable_eval (hs.trans hst)).sub (h₁.measurable_eval hs)
    have hm₂ : Measurable (fun ω ↦ X₂ t ω - X₂ s ω) :=
      (h₂.measurable_eval (hs.trans hst)).sub (h₂.measurable_eval hs)
    have ht₁ := h₁.measurable_eval (sub_nonneg.mpr hst)
    have ht₂ := h₂.measurable_eval (sub_nonneg.mpr hst)
    have hind_sub : IndepFun (fun ω ↦ X₁ t ω - X₁ s ω) (fun ω ↦ X₂ t ω - X₂ s ω) P :=
      (hind.comp ((measurable_pi_apply ⟨t, hs.trans hst⟩).sub (measurable_pi_apply ⟨s, hs⟩))
        ((measurable_pi_apply ⟨t, hs.trans hst⟩).sub (measurable_pi_apply ⟨s, hs⟩))).congr
        (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun _ ↦ rfl)
    have hind_diff : IndepFun (X₁ (t - s)) (X₂ (t - s)) P :=
      (hind.comp (measurable_pi_apply ⟨t - s, sub_nonneg.mpr hst⟩)
        (measurable_pi_apply ⟨t - s, sub_nonneg.mpr hst⟩)).congr
        (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun _ ↦ rfl)
    rw [show (fun ω ↦ (X₁ t ω + X₂ t ω) - (X₁ s ω + X₂ s ω)) =
          (fun q : E × E ↦ q.1 + q.2) ∘ (fun ω ↦ (X₁ t ω - X₁ s ω, X₂ t ω - X₂ s ω)) from
        funext fun ω ↦ add_sub_add_comm _ _ _ _,
      ← Measure.map_map measurable_add (hm₁.prodMk hm₂),
      (indepFun_iff_map_prod_eq_prod_map_map hm₁.aemeasurable hm₂.aemeasurable).mp hind_sub,
      show Measure.map (fun ω ↦ X₁ t ω - X₁ s ω) P = Measure.map (X₁ (t - s)) P from
        h₁.map_sub_eq hs hst,
      show Measure.map (fun ω ↦ X₂ t ω - X₂ s ω) P = Measure.map (X₂ (t - s)) P from
        h₂.map_sub_eq hs hst,
      ← (indepFun_iff_map_prod_eq_prod_map_map ht₁.aemeasurable ht₂.aemeasurable).mp hind_diff,
      Measure.map_map measurable_add (ht₁.prodMk ht₂)]; rfl
  · intro t ht ε hε
    have hadd0 := (h₁.tendsto_measure_norm_sub_gt ht (half_pos hε)).add
      (h₂.tendsto_measure_norm_sub_gt ht (half_pos hε))
    rw [add_zero] at hadd0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hadd0
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    have hsub : {ω : Ω | ε < ‖X₁ s ω + X₂ s ω - (X₁ t ω + X₂ t ω)‖} ⊆
        {ω | ε / 2 < ‖X₁ s ω - X₁ t ω‖} ∪ {ω | ε / 2 < ‖X₂ s ω - X₂ t ω‖} := fun ω (hω : ε < _) ↦ by
      have htri : ‖X₁ s ω + X₂ s ω - (X₁ t ω + X₂ t ω)‖ ≤
          ‖X₁ s ω - X₁ t ω‖ + ‖X₂ s ω - X₂ t ω‖ := by
        simpa only [add_sub_add_comm] using norm_add_le (X₁ s ω - X₁ t ω) (X₂ s ω - X₂ t ω)
      by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot; linarith
    exact (measure_mono hsub).trans (measure_union_le _ _)

/-- The difference of two process-independent càdlàg Lévy processes on the same probability space is
a càdlàg Lévy process. -/
theorem IsLevyProcess.sub_of_indepFun {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableNeg E] [MeasurableAdd₂ E]
    [MeasurableSub₂ E] {P : Measure Ω} {X₁ X₂ : ℝ → Ω → E}
    (h₁ : IsLevyProcess P X₁) (h₂ : IsLevyProcess P X₂)
    (hind : IndepFun (fun ω (t : ℝ≥0) ↦ X₁ (t : ℝ) ω) (fun ω (t : ℝ≥0) ↦ X₂ (t : ℝ) ω) P) :
    IsLevyProcess P (fun t ω ↦ X₁ t ω - X₂ t ω) := by
  simpa only [sub_eq_add_neg] using IsLevyProcess.add_of_indepFun h₁ (isLevyProcess_neg h₂)
    (hind.comp measurable_id (Measurable.of_eval fun t ↦ (measurable_pi_apply t).neg))

/-- Symmetrized canonical small-jump process on `(-1, 0) ∪ (0, 1)`. -/
def symmSmallJumpProcess (ν : Measure ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) : ℝ :=
  oneSidedSmallJump (posLevyMeasure ν) t (posJumpPRM ω) -
    oneSidedSmallJump (negLevyMeasure ν) t (negJumpPRM ω)

/-- Defining equation for `PaperLib.ProbabilityTheory.symmSmallJumpProcess`. -/
theorem symmSmallJumpProcess_def (ν : Measure ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) :
    symmSmallJumpProcess ν t ω =
      oneSidedSmallJump (posLevyMeasure ν) t (posJumpPRM ω) -
        oneSidedSmallJump (negLevyMeasure ν) t (negJumpPRM ω) := by rfl

@[simp, grind =] theorem symmSmallJumpProcess_zero (ν : Measure ℝ) (ω : Measure (ℝ × ℝ)) :
    symmSmallJumpProcess ν 0 ω = 0 := by simp [symmSmallJumpProcess_def]

/-- Positive large-jump subordinator on `[1, ∞)` for a real Lévy measure `ν`. -/
def posLargeJumpProcess (ν : Measure ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) : ℝ :=
  oneSidedLargeJump (posLevyMeasure ν) t (posJumpPRM ω)

/-- Defining equation for `PaperLib.ProbabilityTheory.posLargeJumpProcess`. -/
theorem posLargeJumpProcess_def (ν : Measure ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) :
    posLargeJumpProcess ν t ω = oneSidedLargeJump (posLevyMeasure ν) t (posJumpPRM ω) := by rfl

@[simp, grind =] theorem posLargeJumpProcess_zero (ν : Measure ℝ) (ω : Measure (ℝ × ℝ)) :
    posLargeJumpProcess ν 0 ω = 0 := by simp [posLargeJumpProcess_def]

/-- Reflected negative large-jump subordinator on `(-∞, -1]` for a real Lévy measure `ν`. -/
def negLargeJumpProcess (ν : Measure ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) : ℝ :=
  oneSidedLargeJump (negLevyMeasure ν) t (negJumpPRM ω)

/-- Defining equation for `PaperLib.ProbabilityTheory.negLargeJumpProcess`. -/
theorem negLargeJumpProcess_def (ν : Measure ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) :
    negLargeJumpProcess ν t ω = oneSidedLargeJump (negLevyMeasure ν) t (negJumpPRM ω) := by rfl

@[simp, grind =] theorem negLargeJumpProcess_zero (ν : Measure ℝ) (ω : Measure (ℝ × ℝ)) :
    negLargeJumpProcess ν 0 ω = 0 := by simp [negLargeJumpProcess_def]

/-- Combined large-jump process `posLargeJumpProcess ν - negLargeJumpProcess ν` on `{|x| ≥ 1}`. -/
def largeJumpProcess (ν : Measure ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) : ℝ :=
  posLargeJumpProcess ν t ω - negLargeJumpProcess ν t ω

/-- Defining equation for `PaperLib.ProbabilityTheory.largeJumpProcess`. -/
theorem largeJumpProcess_def (ν : Measure ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) :
    largeJumpProcess ν t ω = posLargeJumpProcess ν t ω - negLargeJumpProcess ν t ω := by rfl

@[simp, grind =] theorem largeJumpProcess_zero (ν : Measure ℝ) (ω : Measure (ℝ × ℝ)) :
    largeJumpProcess ν 0 ω = 0 := by simp [largeJumpProcess_def]

/-- Canonical pure-jump real Lévy process associated with a real Lévy measure `ν`. -/
def canonicalPureJumpProcess (ν : Measure ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) : ℝ :=
  symmSmallJumpProcess ν t ω + largeJumpProcess ν t ω

/-- Defining equation for `PaperLib.ProbabilityTheory.canonicalPureJumpProcess`. -/
theorem canonicalPureJumpProcess_def (ν : Measure ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) :
    canonicalPureJumpProcess ν t ω = symmSmallJumpProcess ν t ω + largeJumpProcess ν t ω := by rfl

@[simp, grind =] theorem canonicalPureJumpProcess_zero (ν : Measure ℝ) (ω : Measure (ℝ × ℝ)) :
    canonicalPureJumpProcess ν 0 ω = 0 := by simp [canonicalPureJumpProcess_def]

/-- `symmSmallJumpProcess ν` is a càdlàg Lévy process under `canonicalPureJumpLaw ν`. -/
theorem isLevyProcess_symmSmallJumpProcess {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    IsLevyProcess (canonicalPureJumpLaw ν) (symmSmallJumpProcess ν) := by
  let _ := isProbabilityMeasure_canonicalPureJumpLaw hν
  have hpos := isSpectrallyPositiveLevyMeasure_posLevyMeasure hν
  have hneg := isSpectrallyPositiveLevyMeasure_negLevyMeasure hν
  have hm_pos : Measurable (fun ξ (t : ℝ≥0) ↦ oneSidedSmallJump (posLevyMeasure ν) (t : ℝ) ξ) :=
    Measurable.of_eval fun t ↦ measurable_oneSidedSmallJump (posLevyMeasure ν) (t : ℝ)
  have hm_neg : Measurable (fun ξ (t : ℝ≥0) ↦ oneSidedSmallJump (negLevyMeasure ν) (t : ℝ) ξ) :=
    Measurable.of_eval fun t ↦ measurable_oneSidedSmallJump (negLevyMeasure ν) (t : ℝ)
  exact IsLevyProcess.sub_of_indepFun
    ((isLevyProcess_oneSidedSmallJump hpos).comp_measurePreserving
      (measurePreserving_posJumpPRM hν))
    ((isLevyProcess_oneSidedSmallJump hneg).comp_measurePreserving
      (measurePreserving_negJumpPRM hν))
    ((indepFun_posJumpPRM_negJumpPRM hν).comp hm_pos hm_neg)

/-- `symmSmallJumpProcess ν t` lies in `L²(canonicalPureJumpLaw ν)` for every `t : ℝ`. -/
theorem memLp_two_symmSmallJumpProcess {ν : Measure ℝ} (hν : IsLevyMeasure ν) (t : ℝ) :
    MemLp (symmSmallJumpProcess ν t) 2 (canonicalPureJumpLaw ν) := by
  have hpos := isSpectrallyPositiveLevyMeasure_posLevyMeasure hν
  have hneg := isSpectrallyPositiveLevyMeasure_negLevyMeasure hν
  exact ((memLp_map_measure_iff (measurable_oneSidedSmallJump (posLevyMeasure ν)
      t).aestronglyMeasurable measurable_posJumpPRM.aemeasurable).mp <| by
        rw [(measurePreserving_posJumpPRM hν).map_eq]; exact memLp_two_oneSidedSmallJump hpos t).sub
    ((memLp_map_measure_iff (measurable_oneSidedSmallJump (negLevyMeasure ν)
      t).aestronglyMeasurable measurable_negJumpPRM.aemeasurable).mp <| by
        rw [(measurePreserving_negJumpPRM hν).map_eq]; exact memLp_two_oneSidedSmallJump hneg t)

/-- `symmSmallJumpProcess ν t` has zero mean under `canonicalPureJumpLaw ν`. -/
theorem integral_symmSmallJumpProcess_eq_zero {ν : Measure ℝ} (hν : IsLevyMeasure ν) (t : ℝ) :
    ∫ ω, symmSmallJumpProcess ν t ω ∂canonicalPureJumpLaw ν = 0 := by
  have hpos := isSpectrallyPositiveLevyMeasure_posLevyMeasure hν
  have hneg := isSpectrallyPositiveLevyMeasure_negLevyMeasure hν
  let _ := isProbabilityMeasure_canonicalPureJumpLaw hpos.1
  let _ := isProbabilityMeasure_canonicalPureJumpLaw hneg.1
  have h1 : Integrable (fun ω ↦ oneSidedSmallJump (posLevyMeasure ν) t (posJumpPRM ω))
      (canonicalPureJumpLaw ν) := (measurePreserving_posJumpPRM hν).integrable_comp_of_integrable
    ((memLp_two_oneSidedSmallJump hpos t).integrable one_le_two)
  have h2 : Integrable (fun ω ↦ oneSidedSmallJump (negLevyMeasure ν) t (negJumpPRM ω))
      (canonicalPureJumpLaw ν) := (measurePreserving_negJumpPRM hν).integrable_comp_of_integrable
    ((memLp_two_oneSidedSmallJump hneg t).integrable one_le_two)
  have heq1 := integral_map (μ := canonicalPureJumpLaw ν) measurable_posJumpPRM.aemeasurable
    (measurable_oneSidedSmallJump (posLevyMeasure ν) t).aestronglyMeasurable
  have heq2 := integral_map (μ := canonicalPureJumpLaw ν) measurable_negJumpPRM.aemeasurable
    (measurable_oneSidedSmallJump (negLevyMeasure ν) t).aestronglyMeasurable
  rw [(measurePreserving_posJumpPRM hν).map_eq] at heq1
  rw [(measurePreserving_negJumpPRM hν).map_eq] at heq2
  change ∫ ω, (oneSidedSmallJump (posLevyMeasure ν) t (posJumpPRM ω) -
      oneSidedSmallJump (negLevyMeasure ν) t (negJumpPRM ω)) ∂canonicalPureJumpLaw ν = 0
  rw [integral_sub h1 h2, ← heq1, ← heq2,
    integral_oneSidedSmallJump_eq_zero hpos t, integral_oneSidedSmallJump_eq_zero hneg t, sub_zero]

/-- `posLargeJumpProcess ν` is a càdlàg subordinator under `canonicalPureJumpLaw ν`. -/
theorem isSubordinator_posLargeJumpProcess {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    IsSubordinator (canonicalPureJumpLaw ν) (posLargeJumpProcess ν) := by
  let _ := isProbabilityMeasure_canonicalPureJumpLaw hν
  exact (isSubordinator_oneSidedLargeJump
    (isSpectrallyPositiveLevyMeasure_posLevyMeasure hν).1).comp_measurePreserving
    (measurePreserving_posJumpPRM hν)

/-- `posLargeJumpProcess ν` has zero-drift subordinator law with intensity
`(posLevyMeasure ν)|_{[1, ∞)}`. -/
theorem hasZeroDriftSubordinatorLaw_posLargeJumpProcess {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    HasZeroDriftSubordinatorLaw (canonicalPureJumpLaw ν) (posLargeJumpProcess ν)
      ((posLevyMeasure ν).restrict (Ici 1)) := by
  let _ := isProbabilityMeasure_canonicalPureJumpLaw hν
  exact (hasZeroDriftSubordinatorLaw_oneSidedLargeJump
    (isSpectrallyPositiveLevyMeasure_posLevyMeasure hν).1).comp_measurePreserving
    (measurePreserving_posJumpPRM hν)

/-- `negLargeJumpProcess ν` is a càdlàg subordinator under `canonicalPureJumpLaw ν`. -/
theorem isSubordinator_negLargeJumpProcess {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    IsSubordinator (canonicalPureJumpLaw ν) (negLargeJumpProcess ν) := by
  let _ := isProbabilityMeasure_canonicalPureJumpLaw hν
  exact (isSubordinator_oneSidedLargeJump
    (isSpectrallyPositiveLevyMeasure_negLevyMeasure hν).1).comp_measurePreserving
    (measurePreserving_negJumpPRM hν)

/-- `negLargeJumpProcess ν` has zero-drift subordinator law with intensity
`(negLevyMeasure ν)|_{[1, ∞)}`. -/
theorem hasZeroDriftSubordinatorLaw_negLargeJumpProcess {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    HasZeroDriftSubordinatorLaw (canonicalPureJumpLaw ν) (negLargeJumpProcess ν)
      ((negLevyMeasure ν).restrict (Ici 1)) := by
  let _ := isProbabilityMeasure_canonicalPureJumpLaw hν
  exact (hasZeroDriftSubordinatorLaw_oneSidedLargeJump
    (isSpectrallyPositiveLevyMeasure_negLevyMeasure hν).1).comp_measurePreserving
    (measurePreserving_negJumpPRM hν)

/-- `posLargeJumpProcess ν` and `negLargeJumpProcess ν` are independent processes under
`canonicalPureJumpLaw ν`. -/
theorem indepFun_posLargeJumpProcess_negLargeJumpProcess {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    IndepFun (fun ω (t : ℝ≥0) ↦ posLargeJumpProcess ν (t : ℝ) ω)
      (fun ω (t : ℝ≥0) ↦ negLargeJumpProcess ν (t : ℝ) ω) (canonicalPureJumpLaw ν) := by
  have hm_pos : Measurable (fun ξ (t : ℝ≥0) ↦ oneSidedLargeJump (posLevyMeasure ν) (t : ℝ) ξ) :=
    Measurable.of_eval fun t ↦
      measurable_oneSidedLargeJump (isSpectrallyPositiveLevyMeasure_posLevyMeasure hν).1 (t : ℝ)
  have hm_neg : Measurable (fun ξ (t : ℝ≥0) ↦ oneSidedLargeJump (negLevyMeasure ν) (t : ℝ) ξ) :=
    Measurable.of_eval fun t ↦
      measurable_oneSidedLargeJump (isSpectrallyPositiveLevyMeasure_negLevyMeasure hν).1 (t : ℝ)
  exact (indepFun_posJumpPRM_negJumpPRM hν).comp hm_pos hm_neg

/-- `largeJumpProcess ν` is a càdlàg Lévy process under `canonicalPureJumpLaw ν`. -/
theorem isLevyProcess_largeJumpProcess {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    IsLevyProcess (canonicalPureJumpLaw ν) (largeJumpProcess ν) := by
  exact IsLevyProcess.sub_of_indepFun (isSubordinator_posLargeJumpProcess hν).isLevyProcess
    (isSubordinator_negLargeJumpProcess hν).isLevyProcess
    (indepFun_posLargeJumpProcess_negLargeJumpProcess hν)

private theorem negJumpPRM_restrict_Ioo_one (ω : Measure (ℝ × ℝ)) :
    (negJumpPRM ω).restrict (univ ×ˢ Ioo 0 1) =
      ((ω.restrict (univ ×ˢ Ioo (-1) 0)).map (Prod.map id Neg.neg)) := by
  ext A hA
  rw [Measure.restrict_apply hA, negJumpPRM_def,
    Measure.map_apply (measurable_id.prodMap measurable_neg)
      (hA.inter (MeasurableSet.univ.prod measurableSet_Ioo)),
    Measure.map_apply (measurable_id.prodMap measurable_neg) hA,
    Measure.restrict_apply ((measurable_id.prodMap measurable_neg)
      (hA.inter (MeasurableSet.univ.prod measurableSet_Ioo))),
    Measure.restrict_apply ((measurable_id.prodMap measurable_neg) hA)]
  congr 1; ext ⟨t, x⟩
  simp only [mem_inter_iff, mem_preimage, Prod.map_apply, id_eq, mem_prod, mem_univ, mem_Ioo,
    mem_Iio, true_and, neg_pos]
  by_cases hA' : (t, -x) ∈ A <;> simp only [hA', true_and, false_and]
  · exact ⟨fun h ↦ ⟨by linarith [h.1.2], h.2⟩, fun h ↦ ⟨⟨by linarith, by linarith⟩, h.2⟩⟩

private theorem negJumpPRM_restrict_Ici_one (ω : Measure (ℝ × ℝ)) :
    (negJumpPRM ω).restrict (univ ×ˢ Ici 1) =
      ((ω.restrict (univ ×ˢ Iic (-1))).map (Prod.map id Neg.neg)) := by
  ext A hA
  rw [Measure.restrict_apply hA, negJumpPRM_def,
    Measure.map_apply (measurable_id.prodMap measurable_neg)
      (hA.inter (MeasurableSet.univ.prod measurableSet_Ici)),
    Measure.map_apply (measurable_id.prodMap measurable_neg) hA,
    Measure.restrict_apply ((measurable_id.prodMap measurable_neg)
      (hA.inter (MeasurableSet.univ.prod measurableSet_Ici))),
    Measure.restrict_apply ((measurable_id.prodMap measurable_neg) hA)]
  congr 1; ext ⟨t, x⟩
  simp only [mem_inter_iff, mem_preimage, Prod.map_apply, id_eq, mem_prod, mem_univ, mem_Ici,
    mem_Iio, mem_Iic, true_and]
  by_cases hA' : (t, -x) ∈ A <;> simp only [hA', true_and, false_and]
  · exact ⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- `symmSmallJumpProcess ν` and `largeJumpProcess ν` are independent processes under
`canonicalPureJumpLaw ν`. -/
theorem indepFun_symmSmallJumpProcess_largeJumpProcess {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    IndepFun (fun ω (t : ℝ≥0) ↦ symmSmallJumpProcess ν (t : ℝ) ω)
      (fun ω (t : ℝ≥0) ↦ largeJumpProcess ν (t : ℝ) ω) (canonicalPureJumpLaw ν) := by
  let S_sm : Set (ℝ × ℝ) := univ ×ˢ (Ioo (-1) 0 ∪ Ioo 0 1)
  let S_lg : Set (ℝ × ℝ) := univ ×ˢ (Iic (-1) ∪ Ici 1)
  have hdisj : Disjoint S_sm S_lg := Set.disjoint_prod.mpr
    (Or.inr <| disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        linarith [h1.1, h1.2, show _ ≤ _ from h2, show _ ≤ _ from h2])
  have hind := (isPRM_canonicalPureJumpLaw hν).indepFun_restrict
    (MeasurableSet.univ.prod (measurableSet_Ioo.union measurableSet_Ioo))
    (MeasurableSet.univ.prod (measurableSet_Iic.union measurableSet_Ici)) hdisj
  let Φ_sm (ξ : Measure (ℝ × ℝ)) (t : ℝ≥0) : ℝ :=
    oneSidedSmallJump (posLevyMeasure ν) (t : ℝ) (ξ.restrict (univ ×ˢ Ioo 0 1)) -
      oneSidedSmallJump (negLevyMeasure ν) (t : ℝ)
        ((ξ.restrict (univ ×ˢ Ioo (-1) 0)).map (Prod.map id Neg.neg))
  let Φ_lg (ξ : Measure (ℝ × ℝ)) (t : ℝ≥0) : ℝ :=
    prmSubordinator ((posLevyMeasure ν).restrict (Ici 1)) (t : ℝ) (ξ.restrict (univ ×ˢ Ici 1)) -
      prmSubordinator ((negLevyMeasure ν).restrict (Ici 1)) (t : ℝ)
        ((ξ.restrict (univ ×ˢ Iic (-1))).map (Prod.map id Neg.neg))
  have hm_res (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) :
      Measurable (fun ξ : Measure (ℝ × ℝ) ↦ ξ.restrict A) :=
    Measure.measurable_measure.mpr fun U hU ↦ by
      simpa [Measure.restrict_apply hU] using Measure.measurable_coe (hU.inter hA)
  have hΦ_sm : Measurable Φ_sm := Measurable.of_eval fun t ↦
    ((measurable_oneSidedSmallJump (posLevyMeasure ν) t).comp
      (hm_res _ (MeasurableSet.univ.prod measurableSet_Ioo))).sub
    ((measurable_oneSidedSmallJump (negLevyMeasure ν) t).comp
      ((Measure.measurable_map _ (measurable_id.prodMap measurable_neg)).comp
        (hm_res _ (MeasurableSet.univ.prod measurableSet_Ioo))))
  have hΦ_lg : Measurable Φ_lg := by
    have hpos := isSpectrallyPositiveLevyMeasure_posLevyMeasure hν
    have hneg := isSpectrallyPositiveLevyMeasure_negLevyMeasure hν
    have : SigmaFinite ((posLevyMeasure ν).restrict (Ici 1)) :=
      (isFiniteMeasure_restrict_Ici_one hpos.1).toSigmaFinite
    have : SigmaFinite ((negLevyMeasure ν).restrict (Ici 1)) :=
      (isFiniteMeasure_restrict_Ici_one hneg.1).toSigmaFinite
    exact Measurable.of_eval fun t ↦
      (((isSubordinator_prmSubordinator
        (isSubordinatorLevyMeasure_restrict_Ici_one hpos.1)).1.measurable_eval t.2).comp
        (hm_res _ (MeasurableSet.univ.prod measurableSet_Ici))).sub
      (((isSubordinator_prmSubordinator
        (isSubordinatorLevyMeasure_restrict_Ici_one hneg.1)).1.measurable_eval t.2).comp
        ((Measure.measurable_map _ (measurable_id.prodMap measurable_neg)).comp
          (hm_res _ (MeasurableSet.univ.prod measurableSet_Iic))))
  have hrr {A B : Set (ℝ × ℝ)} (hBm : MeasurableSet B) (hBA : B ⊆ A) (ω : Measure (ℝ × ℝ)) :
      (ω.restrict A).restrict B = ω.restrict B := by
    rw [Measure.restrict_restrict hBm, inter_eq_left.mpr hBA]
  refine (hind.comp hΦ_sm hΦ_lg).congr (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
  · ext t; dsimp only [Φ_sm, comp_apply, id_eq]
    rw [hrr (MeasurableSet.univ.prod measurableSet_Ioo)
        (Set.prod_mono Subset.rfl subset_union_right),
      hrr (MeasurableSet.univ.prod measurableSet_Ioo) (Set.prod_mono Subset.rfl subset_union_left),
      symmSmallJumpProcess_def,
      ← oneSidedSmallJump_restrict_Ioo (posLevyMeasure ν) _ (posJumpPRM ω),
      ← oneSidedSmallJump_restrict_Ioo (negLevyMeasure ν) _ (negJumpPRM ω), posJumpPRM_def,
      hrr (MeasurableSet.univ.prod measurableSet_Ioo)
        (Set.prod_mono Subset.rfl fun _ (h : _ ∈ Ioo 0 1) ↦ h.1), negJumpPRM_restrict_Ioo_one]
  · ext t; dsimp only [Φ_lg, comp_apply, id_eq]
    rw [hrr (MeasurableSet.univ.prod measurableSet_Ici)
        (Set.prod_mono Subset.rfl subset_union_right),
      hrr (MeasurableSet.univ.prod measurableSet_Iic) (Set.prod_mono Subset.rfl subset_union_left),
      largeJumpProcess_def, posLargeJumpProcess_def, negLargeJumpProcess_def, oneSidedLargeJump_def,
      oneSidedLargeJump_def, posJumpPRM_def, hrr (MeasurableSet.univ.prod measurableSet_Ici)
        (Set.prod_mono Subset.rfl fun _ (h : _ ∈ Ici 1) ↦ zero_lt_one.trans_le h),
      negJumpPRM_restrict_Ici_one]

/-- `canonicalPureJumpProcess ν` is a canonical càdlàg Lévy process under `canonicalPureJumpLaw ν`.
-/
theorem isLevyProcess_canonicalPureJumpProcess {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    IsLevyProcess (canonicalPureJumpLaw ν) (canonicalPureJumpProcess ν) := by
  exact IsLevyProcess.add_of_indepFun (isLevyProcess_symmSmallJumpProcess hν)
    (isLevyProcess_largeJumpProcess hν) (indepFun_symmSmallJumpProcess_largeJumpProcess hν)

private theorem charFun_map_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y P) (u : ℝ) :
    charFun (P.map (fun ω ↦ X ω + Y ω)) u = charFun (P.map X) u * charFun (P.map Y) u := by
  have hm := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hind
  have hadd : AEMeasurable (fun ω ↦ X ω + Y ω) P := (hX.add hY).aemeasurable
  have heq := integral_map (μ := P) (hX.prodMk hY).aemeasurable (by fun_prop :
    AEStronglyMeasurable (fun q : ℝ × ℝ ↦ Complex.exp ((u : ℂ) * (q.1 : ℂ) * Complex.I) *
      Complex.exp ((u : ℂ) * (q.2 : ℂ) * Complex.I)) _)
  rw [hm, integral_prod_mul (f := fun x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I))
      (g := fun y : ℝ ↦ Complex.exp ((u : ℂ) * (y : ℂ) * Complex.I)),
    ← charFun_apply_real, ← charFun_apply_real] at heq
  rw [charFun_apply_real, integral_map hadd (by fun_prop), heq]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by
    simp only [Complex.ofReal_add, ← Complex.exp_add]; congr 1; ring)

private theorem charFun_map_sub_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y P) (u : ℝ) :
    charFun (P.map (fun ω ↦ X ω - Y ω)) u = charFun (P.map X) u * charFun (P.map Y) (-u) := by
  have hneg : charFun (P.map (-Y)) u = charFun (P.map Y) (-u) := by
    rw [charFun_apply_real, integral_map hY.neg.aemeasurable (by fun_prop),
      charFun_apply_real, integral_map hY.aemeasurable (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      simp only [Pi.neg_apply, Complex.ofReal_neg]; ring_nf)
  rw [show (fun ω ↦ X ω - Y ω) = fun ω ↦ X ω + (-Y) ω from funext fun _ ↦ sub_eq_add_neg _ _,
    charFun_map_add_of_indepFun hX hY.neg (hind.comp measurable_id measurable_neg) u, hneg]

private theorem pureJumpKernel_integrable {ν : Measure ℝ} (hν : IsLevyMeasure ν) (u : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp ((u * x : ℝ) * Complex.I) - 1 -
      ((u * x : ℝ) : ℂ) * Complex.I * (if |x| < 1 then (1 : ℂ) else 0)) ν := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp ((u * x : ℝ) * Complex.I) - 1 -
      ((u * x : ℝ) : ℂ) * Complex.I * (if |x| < 1 then (1 : ℂ) else 0)) ν :=
    (((((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
      continuous_const).cexp.sub continuous_const).measurable).sub
      (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).measurable.mul
        measurable_const).mul (Measurable.ite (measurableSet_lt continuous_abs.measurable
        measurable_const) measurable_const measurable_const))).aestronglyMeasurable
  refine (hν.integrable_min_one_norm_sq.const_mul (2 + 3 * u ^ 2)).mono' hm (ae_of_all _ fun x ↦ ?_)
  by_cases hx : |x| < 1
  · simp only [hx, ↓reduceIte, mul_one, show min (1 : ℝ) (‖x‖ ^ 2) = x ^ 2 by
      rw [Real.norm_eq_abs, sq_abs, min_eq_right (by nlinarith [sq_abs x, abs_nonneg x])]]
    exact (norm_cexp_mul_I_sub_one_sub_le'' (u * x)).trans (by
      rw [mul_pow]; nlinarith [sq_nonneg u, sq_nonneg x])
  · simp only [hx, ↓reduceIte, mul_zero, sub_zero, show min (1 : ℝ) (‖x‖ ^ 2) = 1 by
      rw [Real.norm_eq_abs, sq_abs, min_eq_left (by nlinarith [not_lt.mp hx, sq_abs x])], mul_one]
    exact (norm_sub_le _ _).trans (by
      rw [Complex.norm_exp_ofReal_mul_I, norm_one]; nlinarith [sq_nonneg u])

private theorem integral_negLevyMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E] (ν : Measure ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) {f : ℝ → E} (hf : Measurable f) :
    ∫ x in s, f x ∂(negLevyMeasure ν) = ∫ x in Neg.neg ⁻¹' s ∩ Iio 0, f (-x) ∂ν := by
  rw [negLevyMeasure_def, Measure.restrict_map measurable_neg hs,
    integral_map measurable_neg.aemeasurable hf.aestronglyMeasurable,
    Measure.restrict_restrict (measurable_neg hs)]

/-- Exact characteristic function of `canonicalPureJumpProcess ν t` under `canonicalPureJumpLaw ν`.
-/
theorem charFun_map_canonicalPureJumpProcess {ν : Measure ℝ} (hν : IsLevyMeasure ν)
    {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    charFun ((canonicalPureJumpLaw ν).map (canonicalPureJumpProcess ν t)) u =
      Complex.exp ((t : ℂ) * ∫ x : ℝ, (Complex.exp ((u * x : ℝ) * Complex.I) - 1 -
        ((u * x : ℝ) : ℂ) * Complex.I * (if |x| < 1 then (1 : ℂ) else 0)) ∂ν) := by
  let _ := isProbabilityMeasure_canonicalPureJumpLaw hν
  have hpos := isSpectrallyPositiveLevyMeasure_posLevyMeasure hν
  have hneg := isSpectrallyPositiveLevyMeasure_negLevyMeasure hν
  let tt : ℝ≥0 := ⟨t, ht⟩
  have hcf_map {g : Measure (ℝ × ℝ) → ℝ} (hg : Measurable g)
      {f : Measure (ℝ × ℝ) → Measure (ℝ × ℝ)} {Q : Measure (Measure (ℝ × ℝ))}
      (hmp : MeasurePreserving f (canonicalPureJumpLaw ν) Q) (v : ℝ) :
      charFun ((canonicalPureJumpLaw ν).map (fun ω ↦ g (f ω))) v = charFun (Q.map g) v := by
    rw [← Function.comp_def g f, ← Measure.map_map hg hmp.measurable, hmp.map_eq]
  have hm_s1 : Measurable (fun ω ↦ oneSidedSmallJump (posLevyMeasure ν) t (posJumpPRM ω)) :=
    (measurable_oneSidedSmallJump (posLevyMeasure ν) t).comp measurable_posJumpPRM
  have hm_s2 : Measurable (fun ω ↦ oneSidedSmallJump (negLevyMeasure ν) t (negJumpPRM ω)) :=
    (measurable_oneSidedSmallJump (negLevyMeasure ν) t).comp measurable_negJumpPRM
  have hind_s : IndepFun (fun ω ↦ oneSidedSmallJump (posLevyMeasure ν) t (posJumpPRM ω))
      (fun ω ↦ oneSidedSmallJump (negLevyMeasure ν) t (negJumpPRM ω)) (canonicalPureJumpLaw ν) :=
    (indepFun_posJumpPRM_negJumpPRM hν).comp (measurable_oneSidedSmallJump _ t)
      (measurable_oneSidedSmallJump _ t)
  rw [show canonicalPureJumpProcess ν t =
        fun ω ↦ symmSmallJumpProcess ν t ω + largeJumpProcess ν t ω from rfl,
    charFun_map_add_of_indepFun ((isLevyProcess_symmSmallJumpProcess hν).measurable_eval ht)
      ((isLevyProcess_largeJumpProcess hν).measurable_eval ht)
      ((indepFun_symmSmallJumpProcess_largeJumpProcess hν).comp (measurable_pi_apply tt)
        (measurable_pi_apply tt)) u,
    show symmSmallJumpProcess ν t = fun ω ↦ oneSidedSmallJump (posLevyMeasure ν) t (posJumpPRM ω) -
      oneSidedSmallJump (negLevyMeasure ν) t (negJumpPRM ω) from rfl,
    show largeJumpProcess ν t =
      fun ω ↦ posLargeJumpProcess ν t ω - negLargeJumpProcess ν t ω from rfl,
    charFun_map_sub_of_indepFun hm_s1 hm_s2 hind_s u,
    charFun_map_sub_of_indepFun ((isSubordinator_posLargeJumpProcess hν).1.measurable_eval ht)
      ((isSubordinator_negLargeJumpProcess hν).1.measurable_eval ht)
      ((indepFun_posLargeJumpProcess_negLargeJumpProcess hν).comp (measurable_pi_apply tt)
        (measurable_pi_apply tt)) u,
    hcf_map (measurable_oneSidedSmallJump _ t) (measurePreserving_posJumpPRM hν) u,
    hcf_map (measurable_oneSidedSmallJump _ t) (measurePreserving_negJumpPRM hν) (-u),
    show posLargeJumpProcess ν t =
      fun ω ↦ oneSidedLargeJump (posLevyMeasure ν) t (posJumpPRM ω) from rfl,
    show negLargeJumpProcess ν t =
      fun ω ↦ oneSidedLargeJump (negLevyMeasure ν) t (negJumpPRM ω) from rfl,
    hcf_map (measurable_oneSidedLargeJump hpos.1 t) (measurePreserving_posJumpPRM hν) u,
    hcf_map (measurable_oneSidedLargeJump hneg.1 t) (measurePreserving_negJumpPRM hν) (-u),
    charFun_map_oneSidedSmallJump hpos ht u, charFun_map_oneSidedSmallJump hneg ht (-u),
    charFun_map_oneSidedLargeJump hpos.1 ht u, charFun_map_oneSidedLargeJump hneg.1 ht (-u),
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  let K (x : ℝ) : ℂ := Complex.exp ((u * x : ℝ) * Complex.I) - 1 -
    ((u * x : ℝ) : ℂ) * Complex.I * (if |x| < 1 then (1 : ℂ) else 0)
  have hKint := pureJumpKernel_integrable hν u
  have h1 : ∫ x in Ioo (0 : ℝ) 1, (Complex.exp ((u * x : ℝ) * Complex.I) - 1 -
        ((u * x : ℝ) : ℂ) * Complex.I) ∂(posLevyMeasure ν) = ∫ x in Ioo (0 : ℝ) 1, K x ∂ν := by
    rw [posLevyMeasure_def, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by simp [K, abs_of_pos hx.1, hx.2]
  have h2 : ∫ x in Ioo (0 : ℝ) 1, (Complex.exp ((-u * x : ℝ) * Complex.I) - 1 -
        ((-u * x : ℝ) : ℂ) * Complex.I) ∂(negLevyMeasure ν) = ∫ x in Ioo (-1 : ℝ) 0, K x ∂ν := by
    rw [integral_negLevyMeasure_eq ν measurableSet_Ioo (by fun_prop),
      show Neg.neg ⁻¹' Ioo (0 : ℝ) 1 ∩ Iio 0 = Ioo (-1 : ℝ) 0 by
        ext x; simp only [mem_inter_iff, mem_preimage, mem_Ioo, mem_Iio]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith [h1.2], h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, by linarith⟩, h2⟩⟩]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      simp only [K, abs_lt.mpr ⟨hx.1, hx.2.trans zero_lt_one⟩, ↓reduceIte, mul_one]
      push_cast; ring_nf
  have h3 : ∫ x in Ici (1 : ℝ), (Complex.exp ((u * x : ℝ) * Complex.I) - 1) ∂(posLevyMeasure ν) =
      ∫ x in Ici (1 : ℝ), K x ∂ν := by
    rw [posLevyMeasure_def, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_self_of_subset_left (Ici_subset_Ioi.mpr zero_lt_one)]
    exact setIntegral_congr_fun measurableSet_Ici fun x hx ↦ by
      have hnot : ¬ |x| < 1 := not_lt.mpr (by rw [abs_of_nonneg (zero_le_one.trans hx)]; exact hx)
      simp [K, hnot]
  have h4 : ∫ x in Ici (1 : ℝ), (Complex.exp ((-u * x : ℝ) * Complex.I) - 1) ∂(negLevyMeasure ν) =
      ∫ x in Iic (-1 : ℝ), K x ∂ν := by
    rw [integral_negLevyMeasure_eq ν measurableSet_Ici (by fun_prop),
      show Neg.neg ⁻¹' Ici (1 : ℝ) ∩ Iio 0 = Iic (-1 : ℝ) by
        ext x; simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Iio, mem_Iic]
        exact ⟨fun ⟨h1, _⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩]
    exact setIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
      have hnot : ¬ |x| < 1 := not_lt.mpr (by
        rw [abs_of_nonpos (hx.trans (by norm_num))]; linarith [show x ≤ -1 from hx])
      simp only [K, hnot, ↓reduceIte, mul_zero, sub_zero]; push_cast; ring_nf
  have huniv : ((Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1) ∪ (Iic (-1 : ℝ) ∪ Ici (1 : ℝ))) =ᵐ[ν] univ := by
    rw [ae_eq_set]; refine ⟨by simp, measure_mono_null (t := {(0 : ℝ)}) (fun x hx ↦ ?_) hν.1⟩
    by_contra hx0; apply hx.2; rcases lt_trichotomy x 0 with hlt | heq | hgt
    · exact if h' : x ≤ -1 then Or.inr (Or.inl h') else Or.inl (Or.inl ⟨not_le.mp h', hlt⟩)
    · exact absurd heq hx0
    · exact if h' : 1 ≤ x then Or.inr (Or.inr h') else Or.inl (Or.inr ⟨hgt, not_le.mp h'⟩)
  have hsm := setIntegral_union (disjoint_left.mpr fun _ (a : _ ∈ Ioo (-1 : ℝ) 0)
      (b : _ ∈ Ioo (0 : ℝ) 1) ↦ lt_asymm a.2 b.1) measurableSet_Ioo
    hKint.integrableOn hKint.integrableOn
  have hlg := setIntegral_union (disjoint_left.mpr fun _ (a : _ ∈ Iic (-1 : ℝ))
      (b : _ ∈ Ici (1 : ℝ)) ↦ by linarith [show _ ≤ (-1 : ℝ) from a, show (1 : ℝ) ≤ _ from b])
    measurableSet_Ici hKint.integrableOn hKint.integrableOn
  have hall := setIntegral_union (disjoint_left.mpr fun _
      (a : _ ∈ Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1) (b : _ ∈ Iic (-1 : ℝ) ∪ Ici (1 : ℝ)) ↦ by
      rcases a with a | a <;> rcases b with b | b <;>
        linarith [a.1, a.2, show _ ≤ _ from b, show _ ≤ _ from b])
    (measurableSet_Iic.union measurableSet_Ici) hKint.integrableOn hKint.integrableOn
  rw [setIntegral_congr_set huniv, setIntegral_univ] at hall
  rw [h1, h2, h3, h4, ← mul_add, ← mul_add, ← mul_add,
    show (∫ x in Ioo (0 : ℝ) 1, K x ∂ν) + (∫ x in Ioo (-1 : ℝ) 0, K x ∂ν) +
      ((∫ x in Ici (1 : ℝ), K x ∂ν) + ∫ x in Iic (-1 : ℝ), K x ∂ν) = ∫ x : ℝ, K x ∂ν by
      rw [hall, hsm, hlg]; abel]

/-- Symmetric specialization of `charFun_map_canonicalPureJumpProcess`: when `ν.map Neg.neg = ν`,
the characteristic function reduces to `exp (t * ∫ (cos (u * x) - 1) ∂ν)`. -/
theorem charFun_map_canonicalPureJumpProcess_of_symm {ν : Measure ℝ} (hν : IsLevyMeasure ν)
    (hsymm : ν.map Neg.neg = ν) {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    charFun ((canonicalPureJumpLaw ν).map (canonicalPureJumpProcess ν t)) u =
      Complex.exp ((t * ∫ x : ℝ, (Real.cos (u * x) - 1) ∂ν : ℝ) : ℂ) := by
  rw [charFun_map_canonicalPureJumpProcess hν ht u, Complex.ofReal_mul]; congr 2
  have hKint := pureJumpKernel_integrable hν u
  have hre : (∫ x : ℝ, (Complex.exp ((u * x : ℝ) * Complex.I) - 1 -
      ((u * x : ℝ) : ℂ) * Complex.I * (if |x| < 1 then (1 : ℂ) else 0)) ∂ν).re =
      ∫ x : ℝ, (Real.cos (u * x) - 1) ∂ν := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hKint]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [Complex.reCLM_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.exp_ofReal_mul_I_re]; split_ifs <;> norm_num
  have him_fn : (fun x : ℝ ↦ (Complex.exp ((u * x : ℝ) * Complex.I) - 1 -
      ((u * x : ℝ) : ℂ) * Complex.I * (if |x| < 1 then (1 : ℂ) else 0)).im) =
      fun x : ℝ ↦ Real.sin (u * x) - (if |x| < 1 then u * x else 0) := by
    ext x; simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.exp_ofReal_mul_I_im]
    split_ifs <;> norm_num
  have him_int : Integrable (fun x : ℝ ↦ Real.sin (u * x) - (if |x| < 1 then u * x else 0)) ν := by
    simpa only [Complex.imCLM_apply, him_fn] using Complex.imCLM.integrable_comp hKint
  have him_zero : ∫ x : ℝ, (Real.sin (u * x) - (if |x| < 1 then u * x else 0)) ∂ν = 0 := by
    have hmap : ∫ x : ℝ, (Real.sin (u * x) - (if |x| < 1 then u * x else 0)) ∂ν =
        -∫ x : ℝ, (Real.sin (u * x) - (if |x| < 1 then u * x else 0)) ∂ν := by
      have hm : AEStronglyMeasurable (fun x : ℝ ↦
          Real.sin (u * x) - (if |x| < 1 then u * x else 0)) (ν.map Neg.neg) := by
        rw [hsymm]; exact him_int.aestronglyMeasurable
      conv_lhs => rw [← hsymm, integral_map measurable_neg.aemeasurable hm]
      rw [← integral_neg]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [mul_neg, Real.sin_neg, abs_neg]; split_ifs <;> ring
    linarith
  have him : (∫ x : ℝ, (Complex.exp ((u * x : ℝ) * Complex.I) - 1 -
      ((u * x : ℝ) : ℂ) * Complex.I * (if |x| < 1 then (1 : ℂ) else 0)) ∂ν).im = 0 := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hKint]
    simpa only [Complex.imCLM_apply, him_fn] using him_zero
  exact Complex.ext hre him

private theorem tendsto_integral_sq_Ioo_zero {μ : Measure ℝ}
    (hμ : IsSpectrallyPositiveLevyMeasure μ) :
    Tendsto (fun ε : ℝ ↦ ∫ x in Ioo (0 : ℝ) ε, x ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hsq : IntegrableOn (fun x : ℝ ↦ x ^ 2) (Ioo (0 : ℝ) 1) μ :=
    integrableOn_sq_of_subset_Ioc hμ Ioo_subset_Ioc_self
  refine tendsto_of_seq_tendsto fun u hu ↦ ?_
  have hu_pos : ∀ᶠ n in atTop, 0 < u n ∧ u n < 1 := ((tendsto_nhdsWithin_iff.mp hu).2).and
    ((hu.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds one_pos))
  have hu0 : Tendsto u atTop (𝓝 0) := hu.mono_right nhdsWithin_le_nhds
  change Tendsto (fun n ↦ ∫ x in Ioo (0 : ℝ) (u n), x ^ 2 ∂μ) atTop (𝓝 0)
  have hdom : Tendsto (fun n ↦ ∫ x, (Ioo (0 : ℝ) (min (u n) 1)).indicator
      (fun y : ℝ ↦ y ^ 2) x ∂μ) atTop (𝓝 0) := by
    conv_rhs => rw [← integral_zero (μ := μ) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ (Ioo (0 : ℝ) 1).indicator (fun y : ℝ ↦ y ^ 2) x)
      (fun n ↦ (continuous_pow 2).aestronglyMeasurable.indicator measurableSet_Ioo)
      (hsq.integrable_indicator measurableSet_Ioo) (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
        exact indicator_le_indicator_of_subset (Ioo_subset_Ioo_right (min_le_right (u n) 1))
          (fun _ ↦ sq_nonneg _) x)
      (ae_of_all _ fun x ↦ by
        by_cases hx : 0 < x
        · obtain ⟨N, hN⟩ := eventually_atTop.mp (hu0.eventually (Iio_mem_nhds hx))
          exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦
            (indicator_of_notMem (fun (h : x ∈ Ioo (0 : ℝ) (min (u n) 1)) ↦
              not_lt_of_ge (le_trans (min_le_left _ _) (hN n hn).le) h.2) _).symm⟩)
        · exact tendsto_const_nhds.congr' (.of_forall fun n ↦
            (indicator_of_notMem (fun (h : x ∈ Ioo (0 : ℝ) (min (u n) 1)) ↦ hx h.1) _).symm))
  refine hdom.congr' ?_
  filter_upwards [hu_pos] with n hn; rw [integral_indicator measurableSet_Ioo, min_eq_left hn.2.le]

private theorem ae_prmGood_Ici_one {μ : Measure ℝ} (hμ : IsLevyMeasure μ) :
    ∀ᵐ ω ∂canonicalPureJumpLaw μ,
      ∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ici (1 : ℝ), ENNReal.ofReal p.2 ∂ω < ∞ := by
  let _ := hμ.sigmaFinite; rw [ae_all_iff]; intro n
  have hprm := isPRM_canonicalPureJumpLaw hμ
  let Λ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod μ
  let A (k : ℕ) : Set (ℝ × ℝ) := Ioc (0 : ℝ) n ×ˢ Ici ((k : ℝ) + 1)
  have hAm (k : ℕ) : MeasurableSet (A k) := measurableSet_Ioc.prod measurableSet_Ici
  have hΛ (k : ℕ) : Λ (A k) < ∞ := by
    have hμk : μ (Ici ((k : ℝ) + 1)) < ∞ := (measure_mono fun x hx ↦ show (1 / 2 : ℝ) < |x| by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [abs_of_nonneg (by linarith [show (k : ℝ) + 1 ≤ x from hx])]
      linarith [show (k : ℝ) + 1 ≤ x from hx]).trans_lt
        (IsLevyMeasure.measure_abs_gt_lt_top hμ (by norm_num))
    have hΛ_eq : Λ (A k) = ENNReal.ofReal n * μ (Ici ((k : ℝ) + 1)) := by
      dsimp only [A, Λ]; rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc,
        inter_eq_self_of_subset_left Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero]
    rw [hΛ_eq]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμk
  have hA_empty : (⋂ k : ℕ, A k) = ∅ := eq_empty_iff_forall_notMem.mpr fun ⟨_, x⟩ hx ↦
    let ⟨k, hk⟩ := exists_nat_gt x; hk.not_ge (le_trans (by linarith) (mem_iInter.mp hx k).2)
  filter_upwards [hprm.ae_lt_top (hAm 0) (hΛ 0),
    ae_all_iff.mpr fun k ↦ hprm.ae_exists_eq_natCast (hAm k) (hΛ k)] with ω hω0 hωnat
  have htend : Tendsto (fun k ↦ ω (A k)) atTop (𝓝 0) := by
    simpa [hA_empty, Function.comp_def] using tendsto_measure_iInter_atTop
      (fun k ↦ (hAm k).nullMeasurableSet) (fun _ _ hij _ hx ↦ ⟨hx.1, le_trans (by gcongr) hx.2⟩)
      ⟨0, hω0.ne⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds zero_lt_one))
  obtain ⟨m, hm⟩ := hωnat K; dsimp only [id_eq] at hm
  have hAK0 : ω (A K) = 0 := by
    have hm0 : m = 0 := Nat.lt_one_iff.mp (by exact_mod_cast (hm ▸ hK K le_rfl : (m : ℝ≥0∞) < 1))
    rw [hm, hm0, Nat.cast_zero]
  have hun : Ioc (0 : ℝ) n ×ˢ Ici (1 : ℝ) = (Ioc (0 : ℝ) n ×ˢ Ico (1 : ℝ) ((K : ℝ) + 1)) ∪ A K := by
    ext ⟨t, x⟩; simp only [A, mem_prod, mem_Ioc, mem_Ici, mem_union, mem_Ico]
    exact ⟨fun ⟨ht, hx⟩ ↦ (lt_or_ge x ((K : ℝ) + 1)).imp (fun h ↦ ⟨ht, ⟨hx, h⟩⟩) (fun h ↦ ⟨ht, h⟩),
      fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.1⟩) (fun h2 ↦ ⟨h2.1,
        (by linarith [Nat.cast_nonneg (α := ℝ) K] : (1 : ℝ) ≤ (K : ℝ) + 1).trans h2.2⟩)⟩
  rw [hun, lintegral_union (hAm K) (Set.disjoint_prod.mpr (Or.inr (disjoint_left.mpr fun x
      (h1 : x ∈ Ico 1 ((K : ℝ) + 1)) (h2 : x ∈ Ici ((K : ℝ) + 1)) ↦ not_lt_of_ge h2 h1.2))),
    Measure.restrict_eq_zero.mpr hAK0, lintegral_zero_measure, add_zero]
  have hle_K : ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ico (1 : ℝ) ((K : ℝ) + 1), ENNReal.ofReal p.2 ∂ω ≤
      ENNReal.ofReal ((K : ℝ) + 1) * ω (A 0) := by
    have hsub : Ioc (0 : ℝ) n ×ˢ Ico (1 : ℝ) ((K : ℝ) + 1) ⊆ A 0 :=
      Set.prod_mono Subset.rfl fun x (hx : x ∈ Ico (1 : ℝ) ((K : ℝ) + 1)) ↦ by
        simp only [mem_Ici, Nat.cast_zero, zero_add]; exact hx.1
    rw [← setLIntegral_const (A 0) (ENNReal.ofReal ((K : ℝ) + 1))]
    exact (setLIntegral_mono' (measurableSet_Ioc.prod measurableSet_Ico) fun p hp ↦
      ENNReal.ofReal_le_ofReal hp.2.2.le).trans (lintegral_mono_set hsub)
  exact hle_K.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω0)

private lemma spatialSliceMeasure_lintegral_pos {t : ℝ} (ω : Measure (ℝ × ℝ))
    {s : Set ℝ} (hs : MeasurableSet s) :
    ∫⁻ x in s, ENNReal.ofReal x ∂spatialSliceMeasure id (Ioc 0 t) ω =
      ∫⁻ p in Ioc 0 t ×ˢ s, ENNReal.ofReal p.2 ∂ω := by
  rw [spatialSliceMeasure_def, Measure.restrict_map measurable_snd hs,
    lintegral_map ENNReal.measurable_ofReal measurable_snd, Measure.restrict_restrict
      (measurable_snd hs),
    show Prod.snd ⁻¹' s ∩ (Ioc 0 t ×ˢ univ) = Ioc 0 t ×ˢ s by ext ⟨a, b⟩; simp [and_comm]]; rfl

private lemma spatialSliceMeasure_lintegral_neg {t : ℝ} (ω : Measure (ℝ × ℝ))
    {s : Set ℝ} (hs : MeasurableSet s) :
    ∫⁻ x in s, ENNReal.ofReal (-x) ∂spatialSliceMeasure id (Ioc 0 t) ω =
      ∫⁻ p in Ioc 0 t ×ˢ s, ENNReal.ofReal (-p.2) ∂ω := by
  have hof : Measurable (fun x : ℝ ↦ ENNReal.ofReal (-x)) :=
    ENNReal.measurable_ofReal.comp measurable_neg
  rw [spatialSliceMeasure_def, Measure.restrict_map measurable_snd hs,
    lintegral_map hof measurable_snd, Measure.restrict_restrict (measurable_snd hs),
    show Prod.snd ⁻¹' s ∩ (Ioc 0 t ×ˢ univ) = Ioc 0 t ×ˢ s by ext ⟨a, b⟩; simp [and_comm]]; rfl

private lemma negJumpPRM_lintegral_Ioc_eq {t : ℝ} {B : Set ℝ} (hBm : MeasurableSet B)
    (ω : Measure (ℝ × ℝ)) :
    ∫⁻ p in Ioc 0 t ×ˢ B, ENNReal.ofReal p.2 ∂(negJumpPRM ω) =
      ∫⁻ p in Ioc 0 t ×ˢ (Neg.neg ⁻¹' B ∩ Iio 0), ENNReal.ofReal (-p.2) ∂ω := by
  have hof : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2) :=
    ENNReal.measurable_ofReal.comp measurable_snd
  rw [negJumpPRM_def, Measure.restrict_map (measurable_id.prodMap measurable_neg)
      (measurableSet_Ioc.prod hBm), lintegral_map hof (measurable_id.prodMap measurable_neg),
    Measure.restrict_restrict ((measurable_id.prodMap measurable_neg) (measurableSet_Ioc.prod hBm)),
    show (Prod.map id Neg.neg ⁻¹' (Ioc 0 t ×ˢ B)) ∩ (univ ×ˢ Iio 0) =
      Ioc 0 t ×ˢ (Neg.neg ⁻¹' B ∩ Iio 0) by ext ⟨a, b⟩; simp; tauto]
  exact setLIntegral_congr_fun
    (measurableSet_Ioc.prod ((measurable_neg hBm).inter measurableSet_Iio)) fun _ _ ↦ rfl

private lemma ae_oneSidedLargeJump_eq_lintegral {μ : Measure ℝ} (hμ : IsLevyMeasure μ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂canonicalPureJumpLaw μ,
      (∫⁻ p in Ioc 0 t ×ˢ Ici 1, ENNReal.ofReal p.2 ∂ω < ∞) ∧
      oneSidedLargeJump μ t ω = (∫⁻ p in Ioc 0 t ×ˢ Ici 1, ENNReal.ofReal p.2 ∂ω).toReal := by
  obtain ⟨N, hN⟩ := exists_nat_ge t; filter_upwards [ae_prmGood_Ici_one hμ] with ω hω
  have hgood : ∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ), ENNReal.ofReal p.2
      ∂(ω.restrict (univ ×ˢ Ici 1)) < ∞ := fun n ↦ by
    rw [Measure.restrict_restrict (measurableSet_Ioc.prod measurableSet_Ioi), Set.prod_inter_prod,
      inter_univ, inter_eq_right.mpr (Ici_subset_Ioi.mpr zero_lt_one)]; exact hω n
  refine ⟨(lintegral_mono_set (Set.prod_mono (Ioc_subset_Ioc_right hN) Subset.rfl)).trans_lt
    (hω N), ?_⟩
  classical rw [oneSidedLargeJump_def, prmSubordinator_def, ite_eq_left_iff.mpr fun hc ↦ absurd
      ⟨isSubordinatorLevyMeasure_restrict_Ici_one hμ, ht, hgood⟩ hc,
    Measure.restrict_restrict (measurableSet_Ioc.prod measurableSet_Ioi), Set.prod_inter_prod,
    inter_univ, inter_eq_right.mpr (Ici_subset_Ioi.mpr zero_lt_one)]

/-- **Canonical Lévy–Itô decomposition** of `canonicalPureJumpProcess ν` with zero drift, zero
Gaussian part, `M = symmSmallJumpProcess ν`, and driving PRM `N = id`. -/
theorem isLevyItoDecomposition_canonicalPureJumpProcess {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    IsLevyItoDecomposition (canonicalPureJumpLaw ν) (canonicalPureJumpProcess ν)
      (fun _ _ ↦ 0) (symmSmallJumpProcess ν) id ν 0 := by
  let _ := isProbabilityMeasure_canonicalPureJumpLaw hν; let _ := hν.sigmaFinite
  let P := canonicalPureJumpLaw ν
  have hpos := isSpectrallyPositiveLevyMeasure_posLevyMeasure hν
  have hneg := isSpectrallyPositiveLevyMeasure_negLevyMeasure hν
  refine ⟨isLevyProcess_canonicalPureJumpProcess hν,
    by simpa using isLevyProcess_mul_const (P := P) (0 : ℝ), fun _ ↦ continuous_const,
    fun ξ ↦ ⟨0, fun t ht ↦ by simp⟩, isLevyProcess_symmSmallJumpProcess hν, hν,
    isPRM_canonicalPureJumpLaw hν, ?_, ?_⟩
  · intro t ht
    have hlim_rhs : Tendsto (fun ε : ℝ ↦
        2 * ENNReal.ofReal (t * ∫ x in Ioo (0 : ℝ) ε, x ^ 2 ∂(posLevyMeasure ν)) +
        2 * ENNReal.ofReal (t * ∫ x in Ioo (0 : ℝ) ε, x ^ 2 ∂(negLevyMeasure ν)))
        (𝓝[>] 0) (𝓝 0) := by
      have hp := ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_integral_sq_Ioo_zero hpos).const_mul t)) (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤))
      have hn := ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_integral_sq_Ioo_zero hneg).const_mul t)) (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤))
      simpa using hp.add hn
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, _⟩
    let S : Set ℝ := {x : ℝ | ε ≤ ‖x‖ ∧ ‖x‖ < 1}
    have hS_eq : S = Ioc (-1 : ℝ) (-ε) ∪ Ico ε 1 := by
      ext x; simp only [S, Real.norm_eq_abs, mem_ofPred_eq, mem_union, mem_Ioc, mem_Ico]
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]; exact ⟨Or.inr, fun h ↦ h.elim (fun h1 ↦ by linarith) id⟩
      · rw [abs_of_nonpos hx]; exact ⟨fun h ↦ Or.inl ⟨by linarith, by linarith⟩,
          fun h ↦ h.elim (fun h1 ↦ ⟨by linarith, by linarith⟩) (fun h2 ↦ by linarith)⟩
    have hS_disj : Disjoint (Ioc (-1 : ℝ) (-ε)) (Ico ε 1) :=
      disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
    have hneg_pre : Neg.neg ⁻¹' Ico ε 1 ∩ Iio 0 = Ioc (-1 : ℝ) (-ε) := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_Ico, mem_Iio, mem_Ioc]
      exact ⟨fun ⟨h1, _⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith⟩⟩
    have hν_split : ∫ x in S, x ∂ν =
        (∫ x in Ico ε 1, x ∂(posLevyMeasure ν)) - ∫ x in Ico ε 1, x ∂(negLevyMeasure ν) := by
      have hsub_pos : Ico ε 1 ⊆ Ioi 0 := fun _ (hx : _ ∈ Ico ε 1) ↦ hε0.trans_le hx.1
      have hi1 : IntegrableOn id (Ico ε 1) ν := by
        simpa only [IntegrableOn, posLevyMeasure_def, Measure.restrict_restrict measurableSet_Ico,
          inter_eq_self_of_subset_left hsub_pos] using
          integrableOn_id_of_subset_Ico_one hpos measurableSet_Ico hε0 Subset.rfl
      have hi2 : IntegrableOn id (Ioc (-1 : ℝ) (-ε)) ν := by
        have hfin : ν (Ioc (-1 : ℝ) (-ε)) < ∞ := by
          rw [← hneg_pre, ← negLevyMeasure_apply ν measurableSet_Ico]
          exact measure_lt_top_of_subset_Ici hneg hε0 fun _ (hx : _ ∈ Ico ε 1) ↦ hx.1
        have : IsFiniteMeasure (ν.restrict (Ioc (-1 : ℝ) (-ε))) := ⟨by simpa using hfin⟩
        refine Integrable.of_bound aestronglyMeasurable_id 1 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        dsimp only [id_eq]; rw [Real.norm_eq_abs, abs_of_nonpos (show x ≤ 0 by linarith [hx.2])]
        linarith [show (-1 : ℝ) < x from hx.1]
      have h1 : ∫ x in Ico ε 1, x ∂ν = ∫ x in Ico ε 1, x ∂(posLevyMeasure ν) := by
        rw [posLevyMeasure_def, Measure.restrict_restrict measurableSet_Ico,
          inter_eq_self_of_subset_left hsub_pos]
      have h2 : ∫ x in Ioc (-1 : ℝ) (-ε), x ∂ν = -∫ x in Ico ε 1, x ∂(negLevyMeasure ν) := by
        change ∫ x in Ioc (-1 : ℝ) (-ε), x ∂ν = -∫ x in Ico ε 1, id x ∂(negLevyMeasure ν)
        rw [integral_negLevyMeasure_eq ν measurableSet_Ico measurable_id, hneg_pre, ← integral_neg]
        exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by simp
      change (∫ x in S, id x ∂ν) = _
      rw [hS_eq, setIntegral_union hS_disj measurableSet_Ico hi2 hi1]
      change (∫ x in Ioc (-1 : ℝ) (-ε), x ∂ν) + ∫ x in Ico ε 1, x ∂ν = _; rw [h1, h2]; ring
    have hΛ_fin : ((volume.restrict (Ioi (0 : ℝ))).prod ν) (Ioc 0 t ×ˢ S) < ∞ := by
      have hS_fin : ν S < ∞ := (measure_mono fun y (hy : y ∈ S) ↦ show ε / 2 < |y| by
        rw [← Real.norm_eq_abs]; linarith [show ε ≤ ‖y‖ from hy.1]).trans_lt
        (IsLevyMeasure.measure_abs_gt_lt_top hν (half_pos hε0))
      simp only [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc,
        inter_eq_self_of_subset_left Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS_fin
    have hae_comp : ∀ᵐ ω ∂P,
        ((∫ x in S, x ∂spatialSliceMeasure id (Ioc 0 t) ω) - t • ∫ x in S, x ∂ν) =
          prmCompBand (posLevyMeasure ν) (Ico ε 1) t (posJumpPRM ω) -
            prmCompBand (negLevyMeasure ν) (Ico ε 1) t (negJumpPRM ω) := by
      filter_upwards [(isPRM_canonicalPureJumpLaw hν).ae_lt_top (measurableSet_Ioc.prod
          ((measurableSet_le measurable_const continuous_norm.measurable).inter
            (measurableSet_lt continuous_norm.measurable measurable_const))) hΛ_fin] with ω hω
      dsimp only [id_eq] at hω; let μ_ω := spatialSliceMeasure id (Ioc 0 t) ω
      have : IsFiniteMeasure (μ_ω.restrict (Ico ε 1)) := ⟨by
        simpa [μ_ω, spatialSliceMeasure_apply _ _ _ measurableSet_Ico] using
          (measure_mono (Set.prod_mono Subset.rfl
            (subset_union_right.trans hS_eq.symm.subset))).trans_lt hω⟩
      have : IsFiniteMeasure (μ_ω.restrict (Ioc (-1 : ℝ) (-ε))) := ⟨by
        simpa [μ_ω, spatialSliceMeasure_apply _ _ _ measurableSet_Ioc] using
          (measure_mono (Set.prod_mono Subset.rfl
            (subset_union_left.trans hS_eq.symm.subset))).trans_lt hω⟩
      have hi1 : IntegrableOn id (Ico ε 1) μ_ω := Integrable.of_bound aestronglyMeasurable_id 1
        (by filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
            dsimp only [id_eq]; rw [Real.norm_eq_abs, abs_of_pos (hε0.trans_le hx.1)]
            exact hx.2.le)
      have hi2 : IntegrableOn id (Ioc (-1 : ℝ) (-ε)) μ_ω := Integrable.of_bound
        aestronglyMeasurable_id 1 (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          dsimp only [id_eq]; rw [Real.norm_eq_abs, abs_of_nonpos (show x ≤ 0 by linarith [hx.2])]
          linarith [show (-1 : ℝ) < x from hx.1])
      have hint1 : ∫ x in Ico ε 1, x ∂μ_ω =
          (∫⁻ p in Ioc 0 t ×ˢ Ico ε 1, ENNReal.ofReal p.2 ∂(posJumpPRM ω)).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ico
              fun x (hx : x ∈ Ico ε 1) ↦ (hε0.trans_le hx.1).le) aestronglyMeasurable_id,
          spatialSliceMeasure_lintegral_pos ω measurableSet_Ico, posJumpPRM_def,
          Measure.restrict_restrict (measurableSet_Ioc.prod measurableSet_Ico),
          Set.prod_inter_prod, inter_univ,
          inter_eq_self_of_subset_left fun _ (hx : _ ∈ Ico ε 1) ↦ hε0.trans_le hx.1]
      have hint2 : ∫ x in Ioc (-1 : ℝ) (-ε), x ∂μ_ω =
          -(∫⁻ p in Ioc 0 t ×ˢ Ico ε 1, ENNReal.ofReal p.2 ∂(negJumpPRM ω)).toReal := by
        have hneg_l : (∫ x in Ioc (-1 : ℝ) (-ε), (-x) ∂μ_ω) =
            (∫⁻ x in Ioc (-1 : ℝ) (-ε), ENNReal.ofReal (-x) ∂μ_ω).toReal :=
          integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioc
            fun x (hx : x ∈ Ioc (-1) (-ε)) ↦ show (0 : ℝ) ≤ -x by linarith [hx.2])
            aestronglyMeasurable_id.neg
        rw [← neg_neg (∫ x in Ioc (-1 : ℝ) (-ε), x ∂μ_ω), ← integral_neg,
          show (∫ x in Ioc (-1 : ℝ) (-ε), -x ∂μ_ω) = ∫ x in Ioc (-1 : ℝ) (-ε), (-x) ∂μ_ω from rfl,
          hneg_l, spatialSliceMeasure_lintegral_neg ω measurableSet_Ioc,
          negJumpPRM_lintegral_Ioc_eq measurableSet_Ico ω, hneg_pre]
      change ((∫ x in S, id x ∂μ_ω) - t • ∫ x in S, x ∂ν) = _
      rw [hS_eq, setIntegral_union hS_disj measurableSet_Ico hi2 hi1]; dsimp only [id_eq]
      rw [hint1, hint2, ← hS_eq, hν_split, smul_eq_mul, prmCompBand_def, prmCompBand_def,
        ite_eq_left_iff.mpr fun hc ↦ absurd ht hc, ite_eq_left_iff.mpr fun hc ↦ absurd ht hc]; ring
    have hpt (a b : ℝ) : ‖a - b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _),
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq_abs, sq_abs,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a + b)])
    let g₁ (ω : Measure (ℝ × ℝ)) : ℝ≥0∞ := ‖oneSidedSmallJump (posLevyMeasure ν) t ω -
      prmCompBand (posLevyMeasure ν) (Ico ε 1) t ω‖ₑ ^ 2
    let g₂ (ω : Measure (ℝ × ℝ)) : ℝ≥0∞ := ‖oneSidedSmallJump (negLevyMeasure ν) t ω -
      prmCompBand (negLevyMeasure ν) (Ico ε 1) t ω‖ₑ ^ 2
    have hm1 : Measurable g₁ := ((measurable_oneSidedSmallJump _ t).sub
      (measurable_prmCompBand measurableSet_Ico t)).eNorm.pow_const 2
    have hm2 : Measurable g₂ := ((measurable_oneSidedSmallJump _ t).sub
      (measurable_prmCompBand measurableSet_Ico t)).eNorm.pow_const 2
    have hmono : ∫⁻ ω, ‖symmSmallJumpProcess ν t ω -
        ((∫ x in S, x ∂spatialSliceMeasure id (Ioc 0 t) ω) - t • ∫ x in S, x ∂ν)‖ₑ ^ 2 ∂P ≤
        ∫⁻ ω, (2 * g₁ (posJumpPRM ω) + 2 * g₂ (negJumpPRM ω)) ∂P :=
      lintegral_mono_ae (hae_comp.mono fun ω hω ↦ by
        rw [hω, symmSmallJumpProcess_def,
          show (oneSidedSmallJump (posLevyMeasure ν) t (posJumpPRM ω) -
            oneSidedSmallJump (negLevyMeasure ν) t (negJumpPRM ω)) -
            (prmCompBand (posLevyMeasure ν) (Ico ε 1) t (posJumpPRM ω) -
            prmCompBand (negLevyMeasure ν) (Ico ε 1) t (negJumpPRM ω)) =
            (oneSidedSmallJump (posLevyMeasure ν) t (posJumpPRM ω) -
            prmCompBand (posLevyMeasure ν) (Ico ε 1) t (posJumpPRM ω)) -
            (oneSidedSmallJump (negLevyMeasure ν) t (negJumpPRM ω) -
            prmCompBand (negLevyMeasure ν) (Ico ε 1) t (negJumpPRM ω)) by ring]
        exact hpt _ _)
    refine hmono.trans ?_
    change ∫⁻ ω, (((fun ξ ↦ 2 * g₁ ξ) ∘ posJumpPRM) ω + ((fun ξ ↦ 2 * g₂ ξ) ∘ negJumpPRM) ω) ∂P ≤ _
    rw [lintegral_add_left ((hm1.const_mul 2).comp measurable_posJumpPRM),
      show ∫⁻ ω, ((fun ξ ↦ 2 * g₁ ξ) ∘ posJumpPRM) ω ∂P = 2 * ∫⁻ ω, g₁ (posJumpPRM ω) ∂P from
        lintegral_const_mul _ (hm1.comp measurable_posJumpPRM),
      show ∫⁻ ω, ((fun ξ ↦ 2 * g₂ ξ) ∘ negJumpPRM) ω ∂P = 2 * ∫⁻ ω, g₂ (negJumpPRM ω) ∂P from
        lintegral_const_mul _ (hm2.comp measurable_negJumpPRM),
      (measurePreserving_posJumpPRM hν).lintegral_comp' hm1.aemeasurable,
      (measurePreserving_negJumpPRM hν).lintegral_comp' hm2.aemeasurable]
    exact add_le_add
      (by gcongr; exact lintegral_enorm_sq_oneSidedSmallJump_sub_prmCompBand_le hpos ht hε0)
      (by gcongr; exact lintegral_enorm_sq_oneSidedSmallJump_sub_prmCompBand_le hneg ht hε0)
  · intro t ht
    have hpos_ae := (measurePreserving_posJumpPRM hν).quasiMeasurePreserving.ae
      (ae_oneSidedLargeJump_eq_lintegral hpos.1 ht)
    have hneg_ae := (measurePreserving_negJumpPRM hν).quasiMeasurePreserving.ae
      (ae_oneSidedLargeJump_eq_lintegral hneg.1 ht)
    have hS_fin : ((volume.restrict (Ioi (0 : ℝ))).prod ν) (Ioc 0 t ×ˢ {x : ℝ | 1 ≤ ‖x‖}) < ∞ := by
      have h_eq : ((volume.restrict (Ioi (0 : ℝ))).prod ν) (Ioc 0 t ×ˢ {x : ℝ | 1 ≤ ‖x‖}) =
          ENNReal.ofReal t * ν {x : ℝ | 1 ≤ ‖x‖} := by
        simp [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc,
          inter_eq_self_of_subset_left Ioc_subset_Ioi_self, Real.volume_Ioc]
      rw [h_eq]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hν.measure_norm_ge_lt_top one_pos)
    filter_upwards [hpos_ae, hneg_ae, (isPRM_canonicalPureJumpLaw hν).ae_lt_top
        (measurableSet_Ioc.prod (measurableSet_le measurable_const continuous_norm.measurable))
        hS_fin] with ω hp hn _
    have hpos_lin : ∫⁻ p in Ioc 0 t ×ˢ Ici 1, ENNReal.ofReal p.2 ∂(posJumpPRM ω) =
        ∫⁻ p in Ioc 0 t ×ˢ Ici 1, ENNReal.ofReal p.2 ∂ω := by
      rw [posJumpPRM_def, Measure.restrict_restrict (measurableSet_Ioc.prod measurableSet_Ici),
        Set.prod_inter_prod, inter_univ,
        inter_eq_self_of_subset_left (Ici_subset_Ioi.mpr zero_lt_one)]
    have hneg_lin : ∫⁻ p in Ioc 0 t ×ˢ Ici 1, ENNReal.ofReal p.2 ∂(negJumpPRM ω) =
        ∫⁻ p in Ioc 0 t ×ˢ Iic (-1), ENNReal.ofReal (-p.2) ∂ω := by
      rw [negJumpPRM_lintegral_Ioc_eq measurableSet_Ici ω,
        show Neg.neg ⁻¹' Ici (1 : ℝ) ∩ Iio 0 = Iic (-1 : ℝ) by
          ext x; simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Iio, mem_Iic]
          exact ⟨fun ⟨h1, _⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩]
    let μ_ω := spatialSliceMeasure id (Ioc 0 t) ω
    have hi_pos : IntegrableOn id (Ici (1 : ℝ)) μ_ω := ⟨aestronglyMeasurable_id, by
      rw [HasFiniteIntegral]; change (∫⁻ x in Ici (1 : ℝ), ‖x‖ₑ ∂μ_ω) < ∞
      rw [setLIntegral_congr_fun measurableSet_Ici (fun x hx ↦ by
            rw [Real.eNorm_eq_ofReal (zero_le_one.trans hx)]),
        spatialSliceMeasure_lintegral_pos ω measurableSet_Ici, ← hpos_lin]; exact hp.1⟩
    have hi_neg : IntegrableOn id (Iic (-1 : ℝ)) μ_ω := ⟨aestronglyMeasurable_id, by
      rw [HasFiniteIntegral]; change (∫⁻ x in Iic (-1 : ℝ), ‖x‖ₑ ∂μ_ω) < ∞
      rw [setLIntegral_congr_fun measurableSet_Iic (fun x (hx : x ≤ -1) ↦ by
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonpos (by linarith)]),
        spatialSliceMeasure_lintegral_neg ω measurableSet_Iic, ← hneg_lin]; exact hn.1⟩
    have hint_pos : ∫ x in Ici (1 : ℝ), x ∂μ_ω = posLargeJumpProcess ν t ω := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ici fun x hx ↦
            zero_le_one.trans hx) aestronglyMeasurable_id,
        spatialSliceMeasure_lintegral_pos ω measurableSet_Ici, ← hpos_lin, posLargeJumpProcess_def,
        hp.2]
    have hint_neg : ∫ x in Iic (-1 : ℝ), x ∂μ_ω = -negLargeJumpProcess ν t ω := by
      have hneg_l : (∫ x in Iic (-1 : ℝ), (-x) ∂μ_ω) =
          (∫⁻ x in Iic (-1 : ℝ), ENNReal.ofReal (-x) ∂μ_ω).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Iic
          fun x (hx : x ≤ -1) ↦ show (0 : ℝ) ≤ -x by linarith) aestronglyMeasurable_id.neg
      rw [← neg_neg (∫ x in Iic (-1 : ℝ), x ∂μ_ω), ← integral_neg,
        show (∫ x in Iic (-1 : ℝ), -x ∂μ_ω) = ∫ x in Iic (-1 : ℝ), (-x) ∂μ_ω from rfl,
        hneg_l, spatialSliceMeasure_lintegral_neg ω measurableSet_Iic, ← hneg_lin,
        negLargeJumpProcess_def, hn.2]
    rw [smul_zero, zero_add, zero_add, canonicalPureJumpProcess_def,
      show {x : ℝ | 1 ≤ ‖x‖} = Iic (-1 : ℝ) ∪ Ici 1 by
        ext x; simp only [Real.norm_eq_abs, mem_ofPred_eq, mem_union, mem_Iic, mem_Ici]
        exact le_abs']
    change _ = _ + ∫ x in Iic (-1 : ℝ) ∪ Ici 1, id x ∂μ_ω
    rw [setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦ by
        linarith [show _ ≤ (-1 : ℝ) from h1, show (1 : ℝ) ≤ _ from h2])
      measurableSet_Ici hi_neg hi_pos]
    change _ = _ + ((∫ x in Iic (-1 : ℝ), x ∂μ_ω) + ∫ x in Ici 1, x ∂μ_ω)
    rw [hint_pos, hint_neg, largeJumpProcess_def]; ring

/-! ### Non-vacuity witness: symmetric unit-jump compound Poisson Lévy process -/

/-- The symmetric unit-jump measure `dirac 1 + dirac (-1)` is a symmetric real Lévy measure. -/
theorem isLevyMeasure_dirac_one_add_dirac_neg_one :
    IsLevyMeasure (Measure.dirac (1 : ℝ) + Measure.dirac (-1 : ℝ)) :=
  (isLevyMeasure_dirac one_ne_zero).add (isLevyMeasure_dirac (by norm_num))

/-- Non-vacuity witness for `canonicalPureJumpProcess`: for `ν₀ = δ₁ + δ₋₁`, the canonical
process is a symmetric Lévy process satisfying `IsLevyItoDecomposition` with characteristic
function `exp (2 * t * (cos u - 1))` and non-degenerate time-`1` marginal. -/
private theorem canonicalPureJumpProcess_symmUnit_witness :
    let ν₀ : Measure ℝ := Measure.dirac (1 : ℝ) + Measure.dirac (-1 : ℝ)
    IsLevyProcess (canonicalPureJumpLaw ν₀) (canonicalPureJumpProcess ν₀) ∧
      IsLevyItoDecomposition (canonicalPureJumpLaw ν₀) (canonicalPureJumpProcess ν₀)
        (fun _ _ ↦ 0) (symmSmallJumpProcess ν₀) id ν₀ 0 ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ u : ℝ,
        charFun ((canonicalPureJumpLaw ν₀).map (canonicalPureJumpProcess ν₀ t)) u =
          Complex.exp ((2 * t * (Real.cos u - 1) : ℝ) : ℂ)) ∧
      canonicalPureJumpLaw ν₀ {ω | canonicalPureJumpProcess ν₀ 1 ω ≠ 0} ≠ 0 := by
  intro ν₀; have hν₀ := isLevyMeasure_dirac_one_add_dirac_neg_one
  have hsymm : ν₀.map Neg.neg = ν₀ := by
    dsimp only [ν₀]; rw [Measure.map_add _ _ measurable_neg, Measure.map_dirac' measurable_neg 1,
      Measure.map_dirac' measurable_neg (-1), neg_neg, add_comm]
  have hcf : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ u : ℝ,
      charFun ((canonicalPureJumpLaw ν₀).map (canonicalPureJumpProcess ν₀ t)) u =
        Complex.exp ((2 * t * (Real.cos u - 1) : ℝ) : ℂ) := fun t ht u ↦ by
    rw [charFun_map_canonicalPureJumpProcess_of_symm hν₀ hsymm ht u]; congr 2
    rw [show ∫ x : ℝ, (Real.cos (u * x) - 1) ∂ν₀ =
        (∫ x : ℝ, (Real.cos (u * x) - 1) ∂Measure.dirac (1 : ℝ)) +
          ∫ x : ℝ, (Real.cos (u * x) - 1) ∂Measure.dirac (-1 : ℝ) from
      integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac' _ _ (by fun_prop), integral_dirac' _ _ (by fun_prop),
      mul_one, mul_neg_one, Real.cos_neg]; ring
  refine ⟨isLevyProcess_canonicalPureJumpProcess hν₀,
    isLevyItoDecomposition_canonicalPureJumpProcess hν₀, hcf, fun h0 ↦ ?_⟩
  let _ := isProbabilityMeasure_canonicalPureJumpLaw hν₀
  have hae : canonicalPureJumpProcess ν₀ 1 =ᵐ[canonicalPureJumpLaw ν₀] 0 := ae_iff.mpr h0
  have hcf_pi := hcf zero_le_one Real.pi
  rw [show charFun ((canonicalPureJumpLaw ν₀).map (canonicalPureJumpProcess ν₀ 1)) Real.pi = 1 by
      rw [Measure.map_congr hae, show (0 : Measure (ℝ × ℝ) → ℝ) = fun _ ↦ 0 from rfl,
        Measure.map_const, measure_univ, one_smul, charFun_dirac]; simp,
    mul_one, Real.cos_pi] at hcf_pi
  have hre := congrArg Complex.re hcf_pi; rw [Complex.one_re, Complex.exp_ofReal_re] at hre
  have hlt : Real.exp (2 * (-1 - 1)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith

end CombinedPureJump

end PaperLib.ProbabilityTheory
