module

public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Orthant Dependence and Multivariate Survival-Function Integral Identity

This module develops the multivariate survival-function expectation identity, positive and strong
positive upper and lower orthant dependence predicates, and their exact order-theoretic hierarchy
with mutual independence and Esary--Proschan--Walkup positive association.

1. **Multivariate Survival-Function Integral Identity**: For almost-everywhere measurable,
   almost-everywhere nonnegative real functions `(Y i)` on an `SFinite` measure space `(Ω, μ)`
   indexed by a finite type `ι`, the extended Lebesgue integral of `∏ i, ENNReal.ofReal (Y i ω)`
   equals the Lebesgue integral of the joint survival function `t ↦ μ {ω | ∀ i, t i ≤ Y i ω}` over
   both `(0, ∞)^ι` and `[0, ∞)^ι`, lifting to Bochner expectations under `[IsFiniteMeasure μ]` when
   `∏ i, Y i` is `μ`-integrable.
2. **Upper and Lower Orthant Dependence**: Extended-nonnegative formulations of
   `PaperLib.ProbabilityTheory.IsPosUpperOrthantDep` (PUOD),
   `PaperLib.ProbabilityTheory.IsStrongPosUpperOrthantDep` (SPUOD),
   `PaperLib.ProbabilityTheory.IsPosLowerOrthantDepPos`, and
   `PaperLib.ProbabilityTheory.IsStrongPosLowerOrthantDepPos`, together with finite-measure
   `Measure.real` equivalences, `Finset` characterizations, and invariance under almost-everywhere
   equality.
3. **Positive Dependence Hierarchy**: Disjoint-subset characterization of SPUOD via monotone
   threshold relaxation, and the implications
   `iIndepFun → IsStrongPosUpperOrthantDep → IsPosUpperOrthantDep` and
   `IsAssociated → IsStrongPosUpperOrthantDep → IsPosUpperOrthantDep`.

## Main declarations

* `PaperLib.ProbabilityTheory.lintegral_prod_eq_lintegral_measure_ge`,
  `PaperLib.ProbabilityTheory.lintegral_prod_eq_lintegral_Ici_measure_ge`: multivariate
  survival-function identities in `ℝ≥0∞` over `(0, ∞)^ι` and `[0, ∞)^ι`.
* `PaperLib.ProbabilityTheory.integrableOn_measureReal_ge_of_integrable_prod`,
  `PaperLib.ProbabilityTheory.integrableOn_Ici_measureReal_ge_of_integrable_prod`,
  `PaperLib.ProbabilityTheory.integral_prod_eq_integral_measureReal_ge`,
  `PaperLib.ProbabilityTheory.integral_prod_eq_integral_Ici_measureReal_ge`: Bochner integrability
  and survival-function expectation identities for finite measures.
* `PaperLib.ProbabilityTheory.IsPosUpperOrthantDep`,
  `PaperLib.ProbabilityTheory.isPosUpperOrthantDep_def`,
  `PaperLib.ProbabilityTheory.isPosUpperOrthantDep_iff`,
  `PaperLib.ProbabilityTheory.isPosUpperOrthantDep_iff_measureReal`,
  `PaperLib.ProbabilityTheory.IsPosUpperOrthantDep.congr_ae`: positive upper orthant dependence.
* `PaperLib.ProbabilityTheory.IsStrongPosUpperOrthantDep`,
  `PaperLib.ProbabilityTheory.isStrongPosUpperOrthantDep_def`,
  `PaperLib.ProbabilityTheory.isStrongPosUpperOrthantDep_iff`,
  `PaperLib.ProbabilityTheory.isStrongPosUpperOrthantDep_iff_finset`,
  `PaperLib.ProbabilityTheory.isStrongPosUpperOrthantDep_iff_measureReal`,
  `PaperLib.ProbabilityTheory.IsStrongPosUpperOrthantDep.congr_ae`: strong positive upper orthant
  dependence.
* `PaperLib.ProbabilityTheory.IsPosLowerOrthantDepPos`,
  `PaperLib.ProbabilityTheory.isPosLowerOrthantDepPos_def`,
  `PaperLib.ProbabilityTheory.isPosLowerOrthantDepPos_iff`,
  `PaperLib.ProbabilityTheory.isPosLowerOrthantDepPos_iff_measureReal`,
  `PaperLib.ProbabilityTheory.IsPosLowerOrthantDepPos.congr_ae`,
  `PaperLib.ProbabilityTheory.IsStrongPosLowerOrthantDepPos`,
  `PaperLib.ProbabilityTheory.isStrongPosLowerOrthantDepPos_def`,
  `PaperLib.ProbabilityTheory.isStrongPosLowerOrthantDepPos_iff`,
  `PaperLib.ProbabilityTheory.isStrongPosLowerOrthantDepPos_iff_finset`,
  `PaperLib.ProbabilityTheory.isStrongPosLowerOrthantDepPos_iff_measureReal`,
  `PaperLib.ProbabilityTheory.IsStrongPosLowerOrthantDepPos.congr_ae`: positive and strong
  positive lower orthant dependence on positive thresholds.
* `PaperLib.ProbabilityTheory.isStrongPosUpperOrthantDep_iff_disjoint`,
  `PaperLib.ProbabilityTheory.IsStrongPosUpperOrthantDep.isPosUpperOrthantDep`,
  `PaperLib.ProbabilityTheory.IsAssociated.isStrongPosUpperOrthantDep`,
  `PaperLib.ProbabilityTheory.IsAssociated.isPosUpperOrthantDep`,
  `PaperLib.ProbabilityTheory.iIndepFun.isStrongPosUpperOrthantDep`,
  `PaperLib.ProbabilityTheory.iIndepFun.isPosUpperOrthantDep`: disjoint-subset characterization
  and dependence hierarchy.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ProbabilityTheory ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Multivariate Survival-Function Integral Identity -/

section SurvivalMean

private abbrev posLeb : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))

private lemma volume_restrict_pi_Ioi_eq_pi (ι : Type*) [Fintype ι] :
    (volume : Measure (ι → ℝ)).restrict (Set.univ.pi fun _ ↦ Set.Ioi (0 : ℝ)) =
      Measure.pi (fun _ : ι ↦ posLeb) := by
  change (Measure.pi fun _ : ι ↦ (volume : Measure ℝ)).restrict
      (Set.univ.pi fun _ ↦ Set.Ioi (0 : ℝ)) =
    Measure.pi (fun _ : ι ↦ posLeb)
  exact Measure.restrict_pi_pi (fun _ : ι ↦ (volume : Measure ℝ)) (fun _ ↦ Set.Ioi (0 : ℝ))

private lemma volume_restrict_pi_Ioi_eq_Ici (ι : Type*) [Fintype ι] :
    (volume : Measure (ι → ℝ)).restrict (Set.univ.pi fun _ ↦ Set.Ioi (0 : ℝ)) =
      (volume : Measure (ι → ℝ)).restrict (Set.univ.pi fun _ ↦ Set.Ici (0 : ℝ)) := by
  change (Measure.pi fun _ : ι ↦ (volume : Measure ℝ)).restrict
      (Set.univ.pi fun _ ↦ Set.Ioi (0 : ℝ)) =
    (Measure.pi fun _ : ι ↦ (volume : Measure ℝ)).restrict
      (Set.univ.pi fun _ ↦ Set.Ici (0 : ℝ))
  rw [Measure.restrict_pi_pi (fun _ : ι ↦ (volume : Measure ℝ)) (fun _ ↦ Set.Ioi (0 : ℝ)),
    Measure.restrict_pi_pi (fun _ : ι ↦ (volume : Measure ℝ)) (fun _ ↦ Set.Ici (0 : ℝ))]
  congr 1
  funext _
  exact Measure.restrict_congr_set Ioi_ae_eq_Ici

private lemma lintegral_fin_prod_eq_prod {n : ℕ} {E : Fin n → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {ν : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (ν i)]
    {f : (i : Fin n) → E i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : Fin n) → E i, ∏ i, f i (x i) ∂(Measure.pi ν) =
      ∏ i, ∫⁻ x, f i x ∂(ν i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove ν 0).symm
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove E 0).symm.measurableEmbedding]
    have hfun : ∀ p : E 0 × ((j : Fin n) → E (Fin.succAbove 0 j)),
        (∏ i : Fin (n + 1), f i (((MeasurableEquiv.piFinSuccAbove E 0).symm p) i)) =
          f 0 p.1 * ∏ j : Fin n, f (Fin.succAbove 0 j) (p.2 j) := by
      rintro ⟨a, g⟩
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [hfun]
    have htail_meas : Measurable (fun g : (j : Fin n) → E (Fin.succAbove 0 j) ↦
        ∏ j, f (Fin.succAbove 0 j) (g j)) :=
      Finset.measurable_prod _ fun j _ ↦ (hf (Fin.succAbove 0 j)).comp (measurable_pi_apply j)
    rw [lintegral_prod_mul (hf 0).aemeasurable htail_meas.aemeasurable,
      ih (fun j ↦ hf (Fin.succAbove 0 j)), Fin.prod_univ_succ]
    simp only [Fin.succAbove_zero]
    rfl

private lemma lintegral_fintype_prod_eq_prod {ι : Type*} [Fintype ι] {E : ι → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {ν : (i : ι) → Measure (E i)} [∀ i, SigmaFinite (ν i)]
    {f : (i : ι) → E i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : ι) → E i, ∏ i, f i (x i) ∂(Measure.pi ν) =
      ∏ i, ∫⁻ x, f i x ∂(ν i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp := measurePreserving_piCongrLeft ν e
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.piCongrLeft E e).measurableEmbedding]
  have hfun : ∀ x : (k : Fin (Fintype.card ι)) → E (e k),
      (∏ i : ι, f i ((MeasurableEquiv.piCongrLeft E e x) i)) =
        ∏ k : Fin (Fintype.card ι), f (e k) (x k) := fun x ↦ by
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [MeasurableEquiv.piCongrLeft]
  simp_rw [hfun]
  rw [lintegral_fin_prod_eq_prod (fun k ↦ hf (e k))]
  exact e.prod_comp (fun i ↦ ∫⁻ x, f i x ∂(ν i))

private lemma lintegral_posLeb_indicator_le (y : ℝ) :
    ∫⁻ r, (Set.Iic y).indicator (fun _ ↦ (1 : ℝ≥0∞)) r ∂posLeb = ENNReal.ofReal y := by
  rw [lintegral_indicator measurableSet_Iic, setLIntegral_const, one_mul, posLeb,
    Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic,
    Real.volume_Ioc, sub_zero]

private lemma measurableSet_survival_joint {ι Ω : Type*} [Finite ι] [MeasurableSpace Ω]
    {Y : ι → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) :
    MeasurableSet {p : Ω × (ι → ℝ) | ∀ i, p.2 i ≤ Y i p.1} := by
  have heq : {p : Ω × (ι → ℝ) | ∀ i, p.2 i ≤ Y i p.1} =
      ⋂ i, {p : Ω × (ι → ℝ) | p.2 i ≤ Y i p.1} := by
    ext p; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_le ((measurable_pi_apply i).comp measurable_snd)
      ((hY i).comp measurable_fst)

private lemma measurable_measure_ge {ι Ω : Type*} [Finite ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] {Y : ι → Ω → ℝ} (hY : ∀ i, AEMeasurable (Y i) μ) :
    Measurable (fun t : ι → ℝ ↦ μ {ω | ∀ i, t i ≤ Y i ω}) := by
  let Z : ι → Ω → ℝ := fun i ↦ (hY i).mk (Y i)
  have hZ_meas (i : ι) : Measurable (Z i) := (hY i).measurable_mk
  have h_ae : ∀ t : ι → ℝ, {ω | ∀ i, t i ≤ Y i ω} =ᵐ[μ] {ω | ∀ i, t i ≤ Z i ω} := by
    intro t
    have h_all : ∀ᵐ ω ∂μ, ∀ i, Y i ω = Z i ω := ae_all_iff.mpr fun i ↦ (hY i).ae_eq_mk
    filter_upwards [h_all] with ω hω
    exact forall_congr' fun i ↦ by rw [hω i]
  have heq : (fun t : ι → ℝ ↦ μ {ω | ∀ i, t i ≤ Y i ω}) =
      fun t ↦ ∫⁻ ω, {p : Ω × (ι → ℝ) | ∀ i, p.2 i ≤ Z i p.1}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) (ω, t) ∂μ := by
    funext t
    rw [measure_congr (h_ae t)]
    have hslice : (fun ω ↦ {p : Ω × (ι → ℝ) | ∀ i, p.2 i ≤ Z i p.1}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) (ω, t)) =
        {ω | ∀ i, t i ≤ Z i ω}.indicator (fun _ ↦ (1 : ℝ≥0∞)) :=
      rfl
    have hset : MeasurableSet {ω | ∀ i, t i ≤ Z i ω} := by
      have : {ω | ∀ i, t i ≤ Z i ω} = ⋂ i, {ω | t i ≤ Z i ω} := by ext ω; simp
      rw [this]
      exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (hZ_meas i)
    rw [hslice, lintegral_indicator hset, setLIntegral_const, one_mul]
  rw [heq]
  exact (measurable_const.indicator (measurableSet_survival_joint hZ_meas)).lintegral_prod_left'

private lemma lintegral_prod_eq_lintegral_measure_ge_aux {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] {Z : ι → Ω → ℝ}
    (hZ_meas : ∀ i, Measurable (Z i)) :
    ∫⁻ ω, (∏ i, ENNReal.ofReal (Z i ω)) ∂μ =
      ∫⁻ t : ι → ℝ, μ {ω | ∀ i, t i ≤ Z i ω} ∂(Measure.pi fun _ : ι ↦ posLeb) := by
  let S : Set (Ω × (ι → ℝ)) := {p | ∀ i, p.2 i ≤ Z i p.1}
  have hS_meas : MeasurableSet S := measurableSet_survival_joint hZ_meas
  have hpt : ∀ ω : Ω, (∏ i, ENNReal.ofReal (Z i ω)) =
      ∫⁻ t : ι → ℝ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω, t) ∂(Measure.pi fun _ : ι ↦ posLeb) := by
    intro ω
    have hslice : (fun t : ι → ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω, t)) =
        fun t ↦ ∏ i, (Set.Iic (Z i ω)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (t i) := by
      ext t
      by_cases h : ∀ i, t i ≤ Z i ω
      · rw [Set.indicator_of_mem (show (ω, t) ∈ S from h)]
        symm
        exact Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (h i) _
      · rw [Set.indicator_of_notMem (show (ω, t) ∉ S from h)]
        push Not at h
        obtain ⟨i₀, hi₀⟩ := h
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀)
          (Set.indicator_of_notMem (not_le.mpr hi₀) _)
    rw [hslice, lintegral_fintype_prod_eq_prod fun i ↦ measurable_const.indicator measurableSet_Iic]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact (lintegral_posLeb_indicator_le (Z i ω)).symm
  have hunc : AEMeasurable (Function.uncurry fun ω (t : ι → ℝ) ↦
      S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω, t)) (μ.prod (Measure.pi fun _ : ι ↦ posLeb)) :=
    (measurable_const.indicator hS_meas).aemeasurable
  rw [lintegral_congr hpt, lintegral_lintegral_swap hunc]
  refine lintegral_congr fun t ↦ ?_
  have hslice : (fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω, t)) =
      {ω | ∀ i, t i ≤ Z i ω}.indicator (fun _ ↦ (1 : ℝ≥0∞)) :=
    rfl
  have hset : MeasurableSet {ω | ∀ i, t i ≤ Z i ω} := by
    have : {ω | ∀ i, t i ≤ Z i ω} = ⋂ i, {ω | t i ≤ Z i ω} := by ext ω; simp
    rw [this]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (hZ_meas i)
  rw [hslice, lintegral_indicator hset, setLIntegral_const, one_mul]

/-- **Multivariate survival-function integral identity in `ℝ≥0∞`**: for any finite family `Y` of
`AEMeasurable`, almost-everywhere nonnegative real functions on an `SFinite` measure space
`(Ω, μ)`, the extended Lebesgue integral of `∏ i, ENNReal.ofReal (Y i ω)` equals the Lebesgue
integral of the joint survival function `t ↦ μ {ω | ∀ i, t i ≤ Y i ω}` over `(0, ∞)^ι`. -/
theorem lintegral_prod_eq_lintegral_measure_ge {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] {Y : ι → Ω → ℝ} (hY_meas : ∀ i, AEMeasurable (Y i) μ)
    (hY_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω) :
    ∫⁻ ω, (∏ i, ENNReal.ofReal (Y i ω)) ∂μ =
      ∫⁻ t : ι → ℝ in Set.univ.pi (fun _ ↦ Set.Ioi (0 : ℝ)),
        μ {ω | ∀ i, t i ≤ Y i ω} ∂volume := by
  let Z : ι → Ω → ℝ := fun i ω ↦ max 0 ((hY_meas i).mk (Y i) ω)
  have hZ_meas (i : ι) : Measurable (Z i) := measurable_const.max (hY_meas i).measurable_mk
  have hYZ (i : ι) : Y i =ᵐ[μ] Z i := by
    filter_upwards [(hY_meas i).ae_eq_mk, hY_nn i] with ω hmk hnn
    have hm_nn : 0 ≤ (hY_meas i).mk (Y i) ω := by rwa [← hmk]
    simp [Z, max_eq_right hm_nn, hmk]
  have h_ae_all : ∀ᵐ ω ∂μ, ∀ i, Y i ω = Z i ω := ae_all_iff.mpr hYZ
  have hlhs : ∫⁻ ω, (∏ i, ENNReal.ofReal (Y i ω)) ∂μ =
      ∫⁻ ω, (∏ i, ENNReal.ofReal (Z i ω)) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [h_ae_all] with ω hω
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hω i]
  have hrhs : ∀ t : ι → ℝ, μ {ω | ∀ i, t i ≤ Y i ω} = μ {ω | ∀ i, t i ≤ Z i ω} := by
    intro t
    refine measure_congr ?_
    filter_upwards [h_ae_all] with ω hω
    exact forall_congr' fun i ↦ by rw [hω i]
  rw [hlhs, volume_restrict_pi_Ioi_eq_pi]
  simp_rw [hrhs]
  exact lintegral_prod_eq_lintegral_measure_ge_aux μ hZ_meas

/-- **Multivariate survival-function integral identity over `[0, ∞)^ι`**: equivalent `Set.Ici 0`
form of `PaperLib.ProbabilityTheory.lintegral_prod_eq_lintegral_measure_ge`. -/
theorem lintegral_prod_eq_lintegral_Ici_measure_ge {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] {Y : ι → Ω → ℝ} (hY_meas : ∀ i, AEMeasurable (Y i) μ)
    (hY_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω) :
    ∫⁻ ω, (∏ i, ENNReal.ofReal (Y i ω)) ∂μ =
      ∫⁻ t : ι → ℝ in Set.univ.pi (fun _ ↦ Set.Ici (0 : ℝ)),
        μ {ω | ∀ i, t i ≤ Y i ω} ∂volume := by
  rw [← volume_restrict_pi_Ioi_eq_Ici]
  exact lintegral_prod_eq_lintegral_measure_ge μ hY_meas hY_nn

/-- Under a finite measure `μ`, integrability of `ω ↦ ∏ i, Y i ω` for `AEMeasurable`
almost-everywhere nonnegative `(Y i)` implies `IntegrableOn` of the real-valued survival function
`t ↦ μ.real {ω | ∀ i, t i ≤ Y i ω}` on `(0, ∞)^ι`. -/
theorem integrableOn_measureReal_ge_of_integrable_prod {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {Y : ι → Ω → ℝ}
    (hY_meas : ∀ i, AEMeasurable (Y i) μ) (hY_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω)
    (hint : Integrable (fun ω ↦ ∏ i, Y i ω) μ) :
    IntegrableOn (fun t : ι → ℝ ↦ μ.real {ω | ∀ i, t i ≤ Y i ω})
      (Set.univ.pi fun _ ↦ Set.Ioi (0 : ℝ)) volume := by
  have hmeas : Measurable (fun t : ι → ℝ ↦ μ.real {ω | ∀ i, t i ≤ Y i ω}) :=
    (measurable_measure_ge μ hY_meas).ennreal_toReal
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have h_enorm : (fun t : ι → ℝ ↦ ‖μ.real {ω | ∀ i, t i ≤ Y i ω}‖ₑ) =
      fun t ↦ μ {ω | ∀ i, t i ≤ Y i ω} := by
    ext t
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg measureReal_nonneg, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rw [h_enorm, ← lintegral_prod_eq_lintegral_measure_ge μ hY_meas hY_nn]
  have hprod_nn : ∀ᵐ ω ∂μ, 0 ≤ ∏ i, Y i ω := by
    filter_upwards [ae_all_iff.mpr hY_nn] with ω hω
    exact Finset.prod_nonneg fun i _ ↦ hω i
  have h_ofReal : (fun ω ↦ ∏ i, ENNReal.ofReal (Y i ω)) =ᵐ[μ]
      fun ω ↦ ENNReal.ofReal (∏ i, Y i ω) := by
    filter_upwards [ae_all_iff.mpr hY_nn] with ω hω
    exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hω i).symm
  rw [lintegral_congr_ae h_ofReal, ← ofReal_integral_eq_lintegral_ofReal hint hprod_nn]
  exact ENNReal.ofReal_lt_top

/-- Under a finite measure `μ`, integrability of `ω ↦ ∏ i, Y i ω` for `AEMeasurable`
almost-everywhere nonnegative `(Y i)` implies `IntegrableOn` of the real-valued survival function
`t ↦ μ.real {ω | ∀ i, t i ≤ Y i ω}` on `[0, ∞)^ι`. -/
theorem integrableOn_Ici_measureReal_ge_of_integrable_prod {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {Y : ι → Ω → ℝ}
    (hY_meas : ∀ i, AEMeasurable (Y i) μ) (hY_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω)
    (hint : Integrable (fun ω ↦ ∏ i, Y i ω) μ) :
    IntegrableOn (fun t : ι → ℝ ↦ μ.real {ω | ∀ i, t i ≤ Y i ω})
      (Set.univ.pi fun _ ↦ Set.Ici (0 : ℝ)) volume := by
  rw [IntegrableOn, ← volume_restrict_pi_Ioi_eq_Ici]
  exact integrableOn_measureReal_ge_of_integrable_prod μ hY_meas hY_nn hint

/-- **Multivariate survival-function expectation identity (Bochner integral form)**: for a finite
measure `μ` and `AEMeasurable`, almost-everywhere nonnegative `(Y i)` whose product is
`μ`-integrable, `∫ ω, ∏ i, Y i ω ∂μ = ∫ t in (0, ∞)^ι, μ.real {ω | ∀ i, t i ≤ Y i ω}`. -/
theorem integral_prod_eq_integral_measureReal_ge {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {Y : ι → Ω → ℝ} (hY_meas : ∀ i, AEMeasurable (Y i) μ)
    (hY_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω) (hint : Integrable (fun ω ↦ ∏ i, Y i ω) μ) :
    ∫ ω, (∏ i, Y i ω) ∂μ =
      ∫ t : ι → ℝ in Set.univ.pi (fun _ ↦ Set.Ioi (0 : ℝ)),
        μ.real {ω | ∀ i, t i ≤ Y i ω} ∂volume := by
  have hint_surv : IntegrableOn (fun t : ι → ℝ ↦ μ.real {ω | ∀ i, t i ≤ Y i ω})
      (Set.univ.pi fun _ ↦ Set.Ioi (0 : ℝ)) volume :=
    integrableOn_measureReal_ge_of_integrable_prod μ hY_meas hY_nn hint
  have hprod_nn : ∀ᵐ ω ∂μ, 0 ≤ ∏ i, Y i ω := by
    filter_upwards [ae_all_iff.mpr hY_nn] with ω hω
    exact Finset.prod_nonneg fun i _ ↦ hω i
  have h_ofReal : (fun ω ↦ ENNReal.ofReal (∏ i, Y i ω)) =ᵐ[μ]
      fun ω ↦ ∏ i, ENNReal.ofReal (Y i ω) := by
    filter_upwards [ae_all_iff.mpr hY_nn] with ω hω
    exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hω i
  have hl := ofReal_integral_eq_lintegral_ofReal hint hprod_nn
  have hr := ofReal_integral_eq_lintegral_ofReal hint_surv (.of_forall fun _ ↦ measureReal_nonneg)
  have hr_eq : ∫⁻ t in Set.univ.pi (fun _ ↦ Set.Ioi (0 : ℝ)),
      ENNReal.ofReal (μ.real {ω | ∀ i, t i ≤ Y i ω}) ∂volume =
      ∫⁻ t in Set.univ.pi (fun _ ↦ Set.Ioi (0 : ℝ)),
        μ {ω | ∀ i, t i ≤ Y i ω} ∂volume := by
    refine lintegral_congr fun t ↦ ?_
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have h_eq_enn : ENNReal.ofReal (∫ ω, (∏ i, Y i ω) ∂μ) =
      ENNReal.ofReal (∫ t in Set.univ.pi (fun _ ↦ Set.Ioi (0 : ℝ)),
        μ.real {ω | ∀ i, t i ≤ Y i ω} ∂volume) := by
    rw [hl, hr, hr_eq, lintegral_congr_ae h_ofReal]
    exact lintegral_prod_eq_lintegral_measure_ge μ hY_meas hY_nn
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hprod_nn)
    (integral_nonneg fun _ ↦ measureReal_nonneg)).mp h_eq_enn

/-- **Multivariate survival-function expectation identity over `[0, ∞)^ι`**: equivalent `Set.Ici 0`
Bochner integral form of `PaperLib.ProbabilityTheory.integral_prod_eq_integral_measureReal_ge`. -/
theorem integral_prod_eq_integral_Ici_measureReal_ge {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {Y : ι → Ω → ℝ} (hY_meas : ∀ i, AEMeasurable (Y i) μ)
    (hY_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω) (hint : Integrable (fun ω ↦ ∏ i, Y i ω) μ) :
    ∫ ω, (∏ i, Y i ω) ∂μ =
      ∫ t : ι → ℝ in Set.univ.pi (fun _ ↦ Set.Ici (0 : ℝ)),
        μ.real {ω | ∀ i, t i ≤ Y i ω} ∂volume := by
  rw [← volume_restrict_pi_Ioi_eq_Ici]
  exact integral_prod_eq_integral_measureReal_ge μ hY_meas hY_nn hint

end SurvivalMean

/-! ### 2. Positive and Strong Positive Upper and Lower Orthant Dependence -/

section OrthantDependenceDefs

variable {ι Ω : Type*} [MeasurableSpace Ω]

/-- A finite family `X : ι → Ω → ℝ` is **positively upper orthant dependent** (PUOD) under `μ` if
`∏ i, μ {ω | t i ≤ X i ω} ≤ μ {ω | ∀ i, t i ≤ X i ω}` for all thresholds `t : ι → ℝ`. -/
@[expose] def IsPosUpperOrthantDep [Fintype ι] (X : ι → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∀ t : ι → ℝ, (∏ i : ι, μ {ω | t i ≤ X i ω}) ≤ μ {ω | ∀ i, t i ≤ X i ω}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsPosUpperOrthantDep`. -/
theorem isPosUpperOrthantDep_def [Fintype ι] (X : ι → Ω → ℝ) (μ : Measure Ω) :
    IsPosUpperOrthantDep X μ =
      ∀ t : ι → ℝ, (∏ i : ι, μ {ω | t i ≤ X i ω}) ≤ μ {ω | ∀ i, t i ≤ X i ω} :=
  rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsPosUpperOrthantDep`. -/
@[grind =]
theorem isPosUpperOrthantDep_iff [Fintype ι] {X : ι → Ω → ℝ} {μ : Measure Ω} :
    IsPosUpperOrthantDep X μ ↔
      ∀ t : ι → ℝ, (∏ i : ι, μ {ω | t i ≤ X i ω}) ≤ μ {ω | ∀ i, t i ≤ X i ω} :=
  Iff.rfl

/-- For a finite measure `μ`, `IsPosUpperOrthantDep` is equivalent to the real-valued inequality
`∏ i, μ.real {ω | t i ≤ X i ω} ≤ μ.real {ω | ∀ i, t i ≤ X i ω}`. -/
theorem isPosUpperOrthantDep_iff_measureReal [Fintype ι] {X : ι → Ω → ℝ} {μ : Measure Ω}
    [IsFiniteMeasure μ] :
    IsPosUpperOrthantDep X μ ↔
      ∀ t : ι → ℝ, (∏ i : ι, μ.real {ω | t i ≤ X i ω}) ≤ μ.real {ω | ∀ i, t i ≤ X i ω} := by
  refine forall_congr' fun t ↦ ?_
  have hl : (∏ i : ι, μ {ω | t i ≤ X i ω}) ≠ ⊤ :=
    ENNReal.prod_ne_top fun i _ ↦ measure_ne_top μ _
  have hr : μ {ω | ∀ i, t i ≤ X i ω} ≠ ⊤ := measure_ne_top μ _
  rw [← ENNReal.toReal_le_toReal hl hr, ENNReal.toReal_prod]
  simp only [measureReal_def]

/-- Positive upper orthant dependence is invariant under almost-everywhere coordinatewise
equality. -/
theorem IsPosUpperOrthantDep.congr_ae [Fintype ι] {X X' : ι → Ω → ℝ} {μ : Measure Ω}
    (h : IsPosUpperOrthantDep X μ) (hXX' : ∀ i, X i =ᵐ[μ] X' i) :
    IsPosUpperOrthantDep X' μ := by
  intro t
  have h_all : ∀ᵐ ω ∂μ, ∀ i, X i ω = X' i ω := ae_all_iff.mpr hXX'
  have h_joint : {ω | ∀ i, t i ≤ X i ω} =ᵐ[μ] {ω | ∀ i, t i ≤ X' i ω} := by
    filter_upwards [h_all] with ω hω
    exact forall_congr' fun i ↦ by rw [hω i]
  have h_marg (i : ι) : {ω | t i ≤ X i ω} =ᵐ[μ] {ω | t i ≤ X' i ω} := by
    filter_upwards [hXX' i] with ω hω
    rw [hω]
  calc
    ∏ i : ι, μ {ω | t i ≤ X' i ω} = ∏ i : ι, μ {ω | t i ≤ X i ω} :=
      Finset.prod_congr rfl fun i _ ↦ (measure_congr (h_marg i)).symm
    _ ≤ μ {ω | ∀ i, t i ≤ X i ω} := h t
    _ = μ {ω | ∀ i, t i ≤ X' i ω} := measure_congr h_joint

/-- A family `X : ι → Ω → ℝ` is **strongly positively upper orthant dependent** (SPUOD) under `μ`
if for every subset `I : Set ι` and every threshold vector `t : ι → ℝ`,
`μ {ω | ∀ i ∈ I, t i ≤ X i ω} * μ {ω | ∀ i ∈ Iᶜ, t i ≤ X i ω} ≤ μ {ω | ∀ i, t i ≤ X i ω}`. -/
@[expose] def IsStrongPosUpperOrthantDep (X : ι → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∀ (I : Set ι) (t : ι → ℝ),
    μ {ω | ∀ i ∈ I, t i ≤ X i ω} * μ {ω | ∀ i ∈ Iᶜ, t i ≤ X i ω} ≤ μ {ω | ∀ i, t i ≤ X i ω}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsStrongPosUpperOrthantDep`. -/
theorem isStrongPosUpperOrthantDep_def (X : ι → Ω → ℝ) (μ : Measure Ω) :
    IsStrongPosUpperOrthantDep X μ =
      ∀ (I : Set ι) (t : ι → ℝ),
        μ {ω | ∀ i ∈ I, t i ≤ X i ω} * μ {ω | ∀ i ∈ Iᶜ, t i ≤ X i ω} ≤
          μ {ω | ∀ i, t i ≤ X i ω} :=
  rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsStrongPosUpperOrthantDep`. -/
@[grind =]
theorem isStrongPosUpperOrthantDep_iff {X : ι → Ω → ℝ} {μ : Measure Ω} :
    IsStrongPosUpperOrthantDep X μ ↔
      ∀ (I : Set ι) (t : ι → ℝ),
        μ {ω | ∀ i ∈ I, t i ≤ X i ω} * μ {ω | ∀ i ∈ Iᶜ, t i ≤ X i ω} ≤
          μ {ω | ∀ i, t i ≤ X i ω} :=
  Iff.rfl

/-- On a finite index type, `IsStrongPosUpperOrthantDep` is equivalent to quantifying over
`I : Finset ι`. -/
theorem isStrongPosUpperOrthantDep_iff_finset [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ}
    {μ : Measure Ω} :
    IsStrongPosUpperOrthantDep X μ ↔
      ∀ (I : Finset ι) (t : ι → ℝ),
        μ {ω | ∀ i ∈ I, t i ≤ X i ω} * μ {ω | ∀ i ∈ Iᶜ, t i ≤ X i ω} ≤
          μ {ω | ∀ i, t i ≤ X i ω} := by
  classical
  constructor
  · intro h I t
    have h' := h (I : Set ι) t
    rwa [← Finset.coe_compl] at h'
  · intro h I t
    simpa [Set.Finite.coe_toFinset] using h I.toFinite.toFinset t

/-- For a finite measure `μ`, `IsStrongPosUpperOrthantDep` is equivalent to the real-valued
inequality `μ.real {ω | ∀ i ∈ I, t i ≤ X i ω} * μ.real {ω | ∀ i ∈ Iᶜ, t i ≤ X i ω} ≤
μ.real {ω | ∀ i, t i ≤ X i ω}`. -/
theorem isStrongPosUpperOrthantDep_iff_measureReal {X : ι → Ω → ℝ} {μ : Measure Ω}
    [IsFiniteMeasure μ] :
    IsStrongPosUpperOrthantDep X μ ↔
      ∀ (I : Set ι) (t : ι → ℝ),
        μ.real {ω | ∀ i ∈ I, t i ≤ X i ω} * μ.real {ω | ∀ i ∈ Iᶜ, t i ≤ X i ω} ≤
          μ.real {ω | ∀ i, t i ≤ X i ω} := by
  refine forall₂_congr fun I t ↦ ?_
  have hl : μ {ω | ∀ i ∈ I, t i ≤ X i ω} * μ {ω | ∀ i ∈ Iᶜ, t i ≤ X i ω} ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _)
  have hr : μ {ω | ∀ i, t i ≤ X i ω} ≠ ⊤ := measure_ne_top μ _
  rw [← ENNReal.toReal_le_toReal hl hr, ENNReal.toReal_mul]
  simp only [measureReal_def]

/-- Strong positive upper orthant dependence is invariant under almost-everywhere coordinatewise
equality when `ι` is countable (in particular, finite). -/
theorem IsStrongPosUpperOrthantDep.congr_ae [Countable ι] {X X' : ι → Ω → ℝ} {μ : Measure Ω}
    (h : IsStrongPosUpperOrthantDep X μ) (hXX' : ∀ i, X i =ᵐ[μ] X' i) :
    IsStrongPosUpperOrthantDep X' μ := by
  intro I t
  have h_all : ∀ᵐ ω ∂μ, ∀ i, X i ω = X' i ω := ae_all_iff.mpr hXX'
  have h_sub (S : Set ι) : {ω | ∀ i ∈ S, t i ≤ X i ω} =ᵐ[μ] {ω | ∀ i ∈ S, t i ≤ X' i ω} := by
    filter_upwards [h_all] with ω hω
    exact forall₂_congr fun i _ ↦ by rw [hω i]
  have h_joint : {ω | ∀ i, t i ≤ X i ω} =ᵐ[μ] {ω | ∀ i, t i ≤ X' i ω} := by
    filter_upwards [h_all] with ω hω
    exact forall_congr' fun i ↦ by rw [hω i]
  calc
    μ {ω | ∀ i ∈ I, t i ≤ X' i ω} * μ {ω | ∀ i ∈ Iᶜ, t i ≤ X' i ω}
        = μ {ω | ∀ i ∈ I, t i ≤ X i ω} * μ {ω | ∀ i ∈ Iᶜ, t i ≤ X i ω} := by
          rw [measure_congr (h_sub I), measure_congr (h_sub Iᶜ)]
    _ ≤ μ {ω | ∀ i, t i ≤ X i ω} := h I t
    _ = μ {ω | ∀ i, t i ≤ X' i ω} := measure_congr h_joint

/-- A finite family `Y : ι → Ω → ℝ` is **positively lower orthant dependent on positive
thresholds** under `μ` if `∏ i, μ {ω | Y i ω ≤ t i} ≤ μ {ω | ∀ i, Y i ω ≤ t i}` for every
`t : ι → ℝ` with `∀ i, 0 < t i`. -/
@[expose] def IsPosLowerOrthantDepPos [Fintype ι] (Y : ι → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∀ t : ι → ℝ, (∀ i, 0 < t i) → (∏ i : ι, μ {ω | Y i ω ≤ t i}) ≤ μ {ω | ∀ i, Y i ω ≤ t i}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsPosLowerOrthantDepPos`. -/
theorem isPosLowerOrthantDepPos_def [Fintype ι] (Y : ι → Ω → ℝ) (μ : Measure Ω) :
    IsPosLowerOrthantDepPos Y μ =
      ∀ t : ι → ℝ, (∀ i, 0 < t i) → (∏ i : ι, μ {ω | Y i ω ≤ t i}) ≤ μ {ω | ∀ i, Y i ω ≤ t i} :=
  rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsPosLowerOrthantDepPos`. -/
@[grind =]
theorem isPosLowerOrthantDepPos_iff [Fintype ι] {Y : ι → Ω → ℝ} {μ : Measure Ω} :
    IsPosLowerOrthantDepPos Y μ ↔
      ∀ t : ι → ℝ, (∀ i, 0 < t i) → (∏ i : ι, μ {ω | Y i ω ≤ t i}) ≤ μ {ω | ∀ i, Y i ω ≤ t i} :=
  Iff.rfl

/-- For a finite measure `μ`, `IsPosLowerOrthantDepPos` is equivalent to the real-valued
inequality `∏ i, μ.real {ω | Y i ω ≤ t i} ≤ μ.real {ω | ∀ i, Y i ω ≤ t i}` for `∀ i, 0 < t i`. -/
theorem isPosLowerOrthantDepPos_iff_measureReal [Fintype ι] {Y : ι → Ω → ℝ} {μ : Measure Ω}
    [IsFiniteMeasure μ] :
    IsPosLowerOrthantDepPos Y μ ↔
      ∀ t : ι → ℝ, (∀ i, 0 < t i) →
        (∏ i : ι, μ.real {ω | Y i ω ≤ t i}) ≤ μ.real {ω | ∀ i, Y i ω ≤ t i} := by
  refine forall₂_congr fun t _ ↦ ?_
  have hl : (∏ i : ι, μ {ω | Y i ω ≤ t i}) ≠ ⊤ :=
    ENNReal.prod_ne_top fun i _ ↦ measure_ne_top μ _
  have hr : μ {ω | ∀ i, Y i ω ≤ t i} ≠ ⊤ := measure_ne_top μ _
  rw [← ENNReal.toReal_le_toReal hl hr, ENNReal.toReal_prod]
  simp only [measureReal_def]

/-- Positive lower orthant dependence on positive thresholds is invariant under almost-everywhere
coordinatewise equality. -/
theorem IsPosLowerOrthantDepPos.congr_ae [Fintype ι] {Y Y' : ι → Ω → ℝ} {μ : Measure Ω}
    (h : IsPosLowerOrthantDepPos Y μ) (hYY' : ∀ i, Y i =ᵐ[μ] Y' i) :
    IsPosLowerOrthantDepPos Y' μ := by
  intro t ht
  have h_all : ∀ᵐ ω ∂μ, ∀ i, Y i ω = Y' i ω := ae_all_iff.mpr hYY'
  have h_joint : {ω | ∀ i, Y i ω ≤ t i} =ᵐ[μ] {ω | ∀ i, Y' i ω ≤ t i} := by
    filter_upwards [h_all] with ω hω
    exact forall_congr' fun i ↦ by rw [hω i]
  have h_marg (i : ι) : {ω | Y i ω ≤ t i} =ᵐ[μ] {ω | Y' i ω ≤ t i} := by
    filter_upwards [hYY' i] with ω hω
    rw [hω]
  calc
    ∏ i : ι, μ {ω | Y' i ω ≤ t i} = ∏ i : ι, μ {ω | Y i ω ≤ t i} :=
      Finset.prod_congr rfl fun i _ ↦ (measure_congr (h_marg i)).symm
    _ ≤ μ {ω | ∀ i, Y i ω ≤ t i} := h t ht
    _ = μ {ω | ∀ i, Y' i ω ≤ t i} := measure_congr h_joint

/-- A family `Y : ι → Ω → ℝ` is **strongly positively lower orthant dependent on positive
thresholds** under `μ` if for every subset `I : Set ι` and every `t : ι → ℝ` with `∀ i, 0 < t i`,
`μ {ω | ∀ i ∈ I, Y i ω ≤ t i} * μ {ω | ∀ i ∈ Iᶜ, Y i ω ≤ t i} ≤ μ {ω | ∀ i, Y i ω ≤ t i}`. -/
@[expose] def IsStrongPosLowerOrthantDepPos (Y : ι → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∀ (I : Set ι) (t : ι → ℝ), (∀ i, 0 < t i) →
    μ {ω | ∀ i ∈ I, Y i ω ≤ t i} * μ {ω | ∀ i ∈ Iᶜ, Y i ω ≤ t i} ≤ μ {ω | ∀ i, Y i ω ≤ t i}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsStrongPosLowerOrthantDepPos`. -/
theorem isStrongPosLowerOrthantDepPos_def (Y : ι → Ω → ℝ) (μ : Measure Ω) :
    IsStrongPosLowerOrthantDepPos Y μ =
      ∀ (I : Set ι) (t : ι → ℝ), (∀ i, 0 < t i) →
        μ {ω | ∀ i ∈ I, Y i ω ≤ t i} * μ {ω | ∀ i ∈ Iᶜ, Y i ω ≤ t i} ≤
          μ {ω | ∀ i, Y i ω ≤ t i} :=
  rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsStrongPosLowerOrthantDepPos`. -/
@[grind =]
theorem isStrongPosLowerOrthantDepPos_iff {Y : ι → Ω → ℝ} {μ : Measure Ω} :
    IsStrongPosLowerOrthantDepPos Y μ ↔
      ∀ (I : Set ι) (t : ι → ℝ), (∀ i, 0 < t i) →
        μ {ω | ∀ i ∈ I, Y i ω ≤ t i} * μ {ω | ∀ i ∈ Iᶜ, Y i ω ≤ t i} ≤
          μ {ω | ∀ i, Y i ω ≤ t i} :=
  Iff.rfl

/-- On a finite index type, `IsStrongPosLowerOrthantDepPos` is equivalent to quantifying over
`I : Finset ι`. -/
theorem isStrongPosLowerOrthantDepPos_iff_finset [Fintype ι] [DecidableEq ι] {Y : ι → Ω → ℝ}
    {μ : Measure Ω} :
    IsStrongPosLowerOrthantDepPos Y μ ↔
      ∀ (I : Finset ι) (t : ι → ℝ), (∀ i, 0 < t i) →
        μ {ω | ∀ i ∈ I, Y i ω ≤ t i} * μ {ω | ∀ i ∈ Iᶜ, Y i ω ≤ t i} ≤
          μ {ω | ∀ i, Y i ω ≤ t i} := by
  classical
  constructor
  · intro h I t ht
    have h' := h (I : Set ι) t ht
    rwa [← Finset.coe_compl] at h'
  · intro h I t ht
    simpa [Set.Finite.coe_toFinset] using h I.toFinite.toFinset t ht

/-- For a finite measure `μ`, `IsStrongPosLowerOrthantDepPos` is equivalent to the real-valued
inequality `μ.real {ω | ∀ i ∈ I, Y i ω ≤ t i} * μ.real {ω | ∀ i ∈ Iᶜ, Y i ω ≤ t i} ≤
μ.real {ω | ∀ i, Y i ω ≤ t i}` for `∀ i, 0 < t i`. -/
theorem isStrongPosLowerOrthantDepPos_iff_measureReal {Y : ι → Ω → ℝ} {μ : Measure Ω}
    [IsFiniteMeasure μ] :
    IsStrongPosLowerOrthantDepPos Y μ ↔
      ∀ (I : Set ι) (t : ι → ℝ), (∀ i, 0 < t i) →
        μ.real {ω | ∀ i ∈ I, Y i ω ≤ t i} * μ.real {ω | ∀ i ∈ Iᶜ, Y i ω ≤ t i} ≤
          μ.real {ω | ∀ i, Y i ω ≤ t i} := by
  refine forall₃_congr fun I t _ ↦ ?_
  have hl : μ {ω | ∀ i ∈ I, Y i ω ≤ t i} * μ {ω | ∀ i ∈ Iᶜ, Y i ω ≤ t i} ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _)
  have hr : μ {ω | ∀ i, Y i ω ≤ t i} ≠ ⊤ := measure_ne_top μ _
  rw [← ENNReal.toReal_le_toReal hl hr, ENNReal.toReal_mul]
  simp only [measureReal_def]

/-- Strong positive lower orthant dependence on positive thresholds is invariant under
almost-everywhere coordinatewise equality when `ι` is countable. -/
theorem IsStrongPosLowerOrthantDepPos.congr_ae [Countable ι] {Y Y' : ι → Ω → ℝ} {μ : Measure Ω}
    (h : IsStrongPosLowerOrthantDepPos Y μ) (hYY' : ∀ i, Y i =ᵐ[μ] Y' i) :
    IsStrongPosLowerOrthantDepPos Y' μ := by
  intro I t ht
  have h_all : ∀ᵐ ω ∂μ, ∀ i, Y i ω = Y' i ω := ae_all_iff.mpr hYY'
  have h_sub (S : Set ι) : {ω | ∀ i ∈ S, Y i ω ≤ t i} =ᵐ[μ] {ω | ∀ i ∈ S, Y' i ω ≤ t i} := by
    filter_upwards [h_all] with ω hω
    exact forall₂_congr fun i _ ↦ by rw [hω i]
  have h_joint : {ω | ∀ i, Y i ω ≤ t i} =ᵐ[μ] {ω | ∀ i, Y' i ω ≤ t i} := by
    filter_upwards [h_all] with ω hω
    exact forall_congr' fun i ↦ by rw [hω i]
  calc
    μ {ω | ∀ i ∈ I, Y' i ω ≤ t i} * μ {ω | ∀ i ∈ Iᶜ, Y' i ω ≤ t i}
        = μ {ω | ∀ i ∈ I, Y i ω ≤ t i} * μ {ω | ∀ i ∈ Iᶜ, Y i ω ≤ t i} := by
          rw [measure_congr (h_sub I), measure_congr (h_sub Iᶜ)]
    _ ≤ μ {ω | ∀ i, Y i ω ≤ t i} := h I t ht
    _ = μ {ω | ∀ i, Y' i ω ≤ t i} := measure_congr h_joint

end OrthantDependenceDefs

/-! ### 3. Hierarchy: Mutual Independence, Positive Association, SPUOD, and PUOD -/

section OrthantHierarchy

variable {ι Ω : Type*} [MeasurableSpace Ω]

/-- **Disjoint-subset characterization of SPUOD**: for a finite family `X` under a finite measure
`μ`, `IsStrongPosUpperOrthantDep X μ` is equivalent to requiring
`μ {ω | ∀ i ∈ I, t i ≤ X i ω} * μ {ω | ∀ j ∈ J, t j ≤ X j ω} ≤
μ {ω | ∀ k ∈ I ∪ J, t k ≤ X k ω}` for all disjoint `I, J : Set ι` and `t : ι → ℝ`. -/
theorem isStrongPosUpperOrthantDep_iff_disjoint [Finite ι] {X : ι → Ω → ℝ} {μ : Measure Ω}
    [IsFiniteMeasure μ] :
    IsStrongPosUpperOrthantDep X μ ↔
      ∀ (I J : Set ι), Disjoint I J → ∀ t : ι → ℝ,
        μ {ω | ∀ i ∈ I, t i ≤ X i ω} * μ {ω | ∀ j ∈ J, t j ≤ X j ω} ≤
          μ {ω | ∀ k ∈ I ∪ J, t k ≤ X k ω} := by
  classical
  let := Fintype.ofFinite ι
  constructor
  · intro hsp I J hdisj t
    let t_m : ℕ → ι → ℝ := fun m k ↦ if k ∈ I ∪ J then t k else -(m : ℝ)
    let E : ℕ → Set Ω := fun m ↦ {ω | ∀ j ∈ Iᶜ, t_m m j ≤ X j ω}
    have hE_mono : Monotone E := by
      intro m n hmn ω hω j hj
      have hle := hω j hj
      by_cases hIJ : j ∈ I ∪ J
      · simpa only [t_m, hIJ, ↓reduceIte] using hle
      · have hmn' : -(n : ℝ) ≤ -(m : ℝ) := neg_le_neg (Nat.cast_le.mpr hmn)
        simp only [t_m, hIJ, ↓reduceIte] at hle ⊢
        exact hmn'.trans hle
    have hE_union : (⋃ m : ℕ, E m) = {ω | ∀ j ∈ J, t j ≤ X j ω} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, E]
      constructor
      · rintro ⟨m, hm⟩ j hj
        have hjI : j ∈ Iᶜ := hdisj.symm.subset_compl_right hj
        have hjIJ : j ∈ I ∪ J := Or.inr hj
        have hle := hm j hjI
        simpa only [t_m, hjIJ, ↓reduceIte] using hle
      · intro hJ
        let M : NNReal := Finset.sup Finset.univ fun k : ι ↦ Real.toNNReal (-X k ω)
        obtain ⟨m, hm⟩ := exists_nat_ge (M : ℝ)
        refine ⟨m, fun k hk ↦ ?_⟩
        by_cases hkJ : k ∈ J
        · have hkIJ : k ∈ I ∪ J := Or.inr hkJ
          simp only [t_m, hkIJ, ↓reduceIte]
          exact hJ k hkJ
        · have hkI : k ∉ I := hk
          have hkIJ : k ∉ I ∪ J := by simp [hkI, hkJ]
          simp only [t_m, hkIJ, ↓reduceIte]
          have hle : ((Real.toNNReal (-X k ω) : NNReal) : ℝ) ≤ (m : ℝ) :=
            le_trans (NNReal.coe_le_coe.mpr
              (Finset.le_sup (f := fun k : ι ↦ Real.toNNReal (-X k ω)) (Finset.mem_univ k))) hm
          have hneg : -X k ω ≤ (m : ℝ) := (Real.le_coe_toNNReal (-X k ω)).trans hle
          linarith
    have h_tendsto : Tendsto (fun m ↦ μ (E m)) atTop (𝓝 (μ {ω | ∀ j ∈ J, t j ≤ X j ω})) := by
      rw [← hE_union]
      exact tendsto_measure_iUnion_atTop hE_mono
    have h_mul_tendsto :
        Tendsto (fun m ↦ μ {ω | ∀ i ∈ I, t i ≤ X i ω} * μ (E m)) atTop
          (𝓝 (μ {ω | ∀ i ∈ I, t i ≤ X i ω} * μ {ω | ∀ j ∈ J, t j ≤ X j ω})) :=
      ENNReal.Tendsto.const_mul h_tendsto (Or.inr (measure_ne_top μ _))
    have h_bound (m : ℕ) :
        μ {ω | ∀ i ∈ I, t i ≤ X i ω} * μ (E m) ≤ μ {ω | ∀ k ∈ I ∪ J, t k ≤ X k ω} := by
      have hI_eq : {ω | ∀ i ∈ I, t_m m i ≤ X i ω} = {ω | ∀ i ∈ I, t i ≤ X i ω} := by
        ext ω
        exact forall₂_congr fun i hi ↦ by
          have hiIJ : i ∈ I ∪ J := Or.inl hi
          simp only [t_m, hiIJ, ↓reduceIte]
      have h_sub : {ω | ∀ k, t_m m k ≤ X k ω} ⊆ {ω | ∀ k ∈ I ∪ J, t k ≤ X k ω} := by
        intro ω hω k hk
        have hle := hω k
        simpa only [t_m, hk, ↓reduceIte] using hle
      calc
        μ {ω | ∀ i ∈ I, t i ≤ X i ω} * μ (E m)
            = μ {ω | ∀ i ∈ I, t_m m i ≤ X i ω} * μ {ω | ∀ j ∈ Iᶜ, t_m m j ≤ X j ω} := by
              rw [hI_eq]
        _ ≤ μ {ω | ∀ k, t_m m k ≤ X k ω} := hsp I (t_m m)
        _ ≤ μ {ω | ∀ k ∈ I ∪ J, t k ≤ X k ω} := measure_mono h_sub
    exact le_of_tendsto' h_mul_tendsto h_bound
  · intro h I t
    simpa [Set.union_compl_self] using h I Iᶜ disjoint_compl_right t

/-- **SPUOD implies PUOD** for finite families under a probability measure. -/
theorem IsStrongPosUpperOrthantDep.isPosUpperOrthantDep [Fintype ι] {X : ι → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hsp : IsStrongPosUpperOrthantDep X μ) :
    IsPosUpperOrthantDep X μ := by
  classical
  have hdisj := isStrongPosUpperOrthantDep_iff_disjoint.mp hsp
  intro t
  have hsub (S : Finset ι) : (∏ i ∈ S, μ {ω | t i ≤ X i ω}) ≤ μ {ω | ∀ i ∈ S, t i ≤ X i ω} := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha]
      have haS : Disjoint ({a} : Set ι) (S : Set ι) := by
        simpa [Set.disjoint_singleton_left] using ha
      calc
        μ {ω | t a ≤ X a ω} * ∏ i ∈ S, μ {ω | t i ≤ X i ω}
            ≤ μ {ω | ∀ i ∈ ({a} : Set ι), t i ≤ X i ω} *
                μ {ω | ∀ i ∈ (S : Set ι), t i ≤ X i ω} := by
              refine mul_le_mul' ?_ ih
              simp
        _ ≤ μ {ω | ∀ k ∈ ({a} : Set ι) ∪ (S : Set ι), t k ≤ X k ω} := hdisj {a} S haS t
        _ = μ {ω | ∀ i ∈ insert a S, t i ≤ X i ω} := by
              congr 1; ext ω; simp
  simpa using hsub Finset.univ

/-- **Positive association implies SPUOD**: if the joint vector `ω ↦ (X i ω)` is positively
associated under a probability measure `μ`, then `X` is strongly positively upper orthant
dependent. -/
theorem IsAssociated.isStrongPosUpperOrthantDep [Finite ι] {X : ι → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : ∀ i, AEMeasurable (X i) μ)
    (hassoc : IsAssociated (fun ω i ↦ X i ω) μ) :
    IsStrongPosUpperOrthantDep X μ := by
  classical
  let := Fintype.ofFinite ι
  let Y : ι → Ω → ℝ := fun i ↦ (hX i).mk (X i)
  have hXY : ∀ i, X i =ᵐ[μ] Y i := fun i ↦ (hX i).ae_eq_mk
  have hvec_ae : (fun ω i ↦ X i ω) =ᵐ[μ] (fun ω i ↦ Y i ω) := by
    filter_upwards [ae_all_iff.mpr hXY] with ω hω
    ext i
    exact hω i
  have hassocY : IsAssociated (fun ω i ↦ Y i ω) μ := hassoc.congr_ae hvec_ae
  suffices hY : IsStrongPosUpperOrthantDep Y μ from hY.congr_ae fun i ↦ (hXY i).symm
  intro I t
  let f : (ι → ℝ) → ℝ := fun x ↦ if ∀ i ∈ I, t i ≤ x i then 1 else 0
  let g : (ι → ℝ) → ℝ := fun x ↦ if ∀ i ∈ Iᶜ, t i ≤ x i then 1 else 0
  have hf_mono : Monotone f := by
    intro x y hxy
    dsimp only [f]
    split_ifs with hx hy hy
    · exact le_rfl
    · exact absurd (fun i hi ↦ (hx i hi).trans (hxy i)) hy
    · exact zero_le_one
    · exact le_rfl
  have hg_mono : Monotone g := by
    intro x y hxy
    dsimp only [g]
    split_ifs with hx hy hy
    · exact le_rfl
    · exact absurd (fun i hi ↦ (hx i hi).trans (hxy i)) hy
    · exact zero_le_one
    · exact le_rfl
  let S_I : Set (ι → ℝ) := {x | ∀ i ∈ I, t i ≤ x i}
  let S_Ic : Set (ι → ℝ) := {x | ∀ i ∈ Iᶜ, t i ≤ x i}
  have hf_ind : f = S_I.indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; simp [f, S_I, Set.indicator_apply]
  have hg_ind : g = S_Ic.indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; simp [g, S_Ic, Set.indicator_apply]
  have hS_I_meas : MeasurableSet S_I := by
    have : S_I = ⋂ i ∈ I.toFinite.toFinset, {x : ι → ℝ | t i ≤ x i} := by
      ext x; simp [S_I]
    rw [this]
    exact MeasurableSet.biInter (Finset.countable_toSet _) fun i _ ↦
      measurableSet_le measurable_const (measurable_pi_apply i)
  have hS_Ic_meas : MeasurableSet S_Ic := by
    have : S_Ic = ⋂ i ∈ Iᶜ.toFinite.toFinset, {x : ι → ℝ | t i ≤ x i} := by
      ext x; simp [S_Ic]
    rw [this]
    exact MeasurableSet.biInter (Finset.countable_toSet _) fun i _ ↦
      measurableSet_le measurable_const (measurable_pi_apply i)
  have hf_meas : Measurable f := hf_ind ▸ measurable_const.indicator hS_I_meas
  have hg_meas : Measurable g := hg_ind ▸ measurable_const.indicator hS_Ic_meas
  let A : Set Ω := {ω | ∀ i ∈ I, t i ≤ Y i ω}
  let B : Set Ω := {ω | ∀ i ∈ Iᶜ, t i ≤ Y i ω}
  have hA_meas : MeasurableSet A := by
    have : A = ⋂ i ∈ I.toFinite.toFinset, {ω | t i ≤ Y i ω} := by ext ω; simp [A]
    rw [this]
    exact MeasurableSet.biInter (Finset.countable_toSet _) fun i _ ↦
      measurableSet_le measurable_const (hX i).measurable_mk
  have hB_meas : MeasurableSet B := by
    have : B = ⋂ i ∈ Iᶜ.toFinite.toFinset, {ω | t i ≤ Y i ω} := by ext ω; simp [B]
    rw [this]
    exact MeasurableSet.biInter (Finset.countable_toSet _) fun i _ ↦
      measurableSet_le measurable_const (hX i).measurable_mk
  have hf_comp : (fun ω ↦ f (fun i ↦ Y i ω)) = A.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; simp [f, A, Set.indicator_apply]
  have hg_comp : (fun ω ↦ g (fun i ↦ Y i ω)) = B.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; simp [g, B, Set.indicator_apply]
  have hfg_comp : (fun ω ↦ f (fun i ↦ Y i ω) * g (fun i ↦ Y i ω)) =
      (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    rw [congrFun hf_comp ω, congrFun hg_comp ω]
    by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ B <;> simp [h1, h2]
  have hf_Lp : MemLp (f ∘ fun ω i ↦ Y i ω) 2 μ :=
    MemLp.of_bound (hf_comp ▸ measurable_const.indicator hA_meas).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by
        change |f (fun i ↦ Y i ω)| ≤ 1
        rw [congrFun hf_comp ω]
        by_cases hω : ω ∈ A <;> simp [hω])
  have hg_Lp : MemLp (g ∘ fun ω i ↦ Y i ω) 2 μ :=
    MemLp.of_bound (hg_comp ▸ measurable_const.indicator hB_meas).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by
        change |g (fun i ↦ Y i ω)| ≤ 1
        rw [congrFun hg_comp ω]
        by_cases hω : ω ∈ B <;> simp [hω])
  have hcov := hassocY.covariance_comp_nonneg hf_mono hg_mono hf_meas hg_meas hf_Lp hg_Lp
  rw [covariance_eq_sub hf_Lp hg_Lp] at hcov
  change 0 ≤ ∫ ω, f (fun i ↦ Y i ω) * g (fun i ↦ Y i ω) ∂μ -
    (∫ ω, f (fun i ↦ Y i ω) ∂μ) * ∫ ω, g (fun i ↦ Y i ω) ∂μ at hcov
  rw [hfg_comp, hf_comp, hg_comp, integral_indicator_const _ (hA_meas.inter hB_meas),
    integral_indicator_const _ hA_meas, integral_indicator_const _ hB_meas,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one, mul_one] at hcov
  have hAB_eq : A ∩ B = {ω | ∀ i, t i ≤ Y i ω} := by
    ext ω
    simp only [A, B, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff]
    constructor
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i ∈ I <;> [exact h1 i hi; exact h2 i hi]
    · intro h
      exact ⟨fun i _ ↦ h i, fun i _ ↦ h i⟩
  rw [hAB_eq] at hcov
  have hreal : μ.real A * μ.real B ≤ μ.real {ω | ∀ i, t i ≤ Y i ω} := sub_nonneg.mp hcov
  have h_nn_mul : μ A * μ B ≠ ⊤ := ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _)
  have h_nn_joint : μ {ω | ∀ i, t i ≤ Y i ω} ≠ ⊤ := measure_ne_top μ _
  rw [← ENNReal.toReal_le_toReal h_nn_mul h_nn_joint, ENNReal.toReal_mul]
  simpa only [measureReal_def] using hreal

/-- **Positive association implies PUOD** for finite `AEMeasurable` families under a probability
measure. -/
theorem IsAssociated.isPosUpperOrthantDep [Fintype ι] {X : ι → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : ∀ i, AEMeasurable (X i) μ)
    (hassoc : IsAssociated (fun ω i ↦ X i ω) μ) :
    IsPosUpperOrthantDep X μ :=
  (IsAssociated.isStrongPosUpperOrthantDep hX hassoc).isPosUpperOrthantDep

/-- **Mutual independence implies SPUOD**: any mutually independent finite family of `AEMeasurable`
real random variables is strongly positively upper orthant dependent. -/
theorem iIndepFun.isStrongPosUpperOrthantDep [Finite ι] {X : ι → Ω → ℝ} {μ : Measure Ω}
    (hX_indep : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ) :
    IsStrongPosUpperOrthantDep X μ := by
  classical
  let := Fintype.ofFinite ι
  have := hX_indep.isProbabilityMeasure
  let Y : ι → Ω → ℝ := fun i ↦ (hX i).mk (X i)
  have hXY : ∀ i, X i =ᵐ[μ] Y i := fun i ↦ (hX i).ae_eq_mk
  have hY_indep : iIndepFun Y μ := hX_indep.congr fun i ↦ hXY i
  suffices hY : IsStrongPosUpperOrthantDep Y μ from hY.congr_ae fun i ↦ (hXY i).symm
  intro I t
  let S_I : Finset ι := I.toFinite.toFinset
  let S_Ic : Finset ι := Iᶜ.toFinite.toFinset
  have hS_meas (i : ι) (_ : i ∈ Finset.univ) :
      MeasurableSet[MeasurableSpace.comap (Y i) inferInstance] {ω | t i ≤ Y i ω} :=
    ⟨Set.Ici (t i), measurableSet_Ici, rfl⟩
  have h_all : (⋂ i ∈ (Finset.univ : Finset ι), {ω | t i ≤ Y i ω}) =
      {ω | ∀ i, t i ≤ Y i ω} := by ext ω; simp
  have h_I : (⋂ i ∈ S_I, {ω | t i ≤ Y i ω}) = {ω | ∀ i ∈ I, t i ≤ Y i ω} := by
    ext ω; simp [S_I]
  have h_Ic : (⋂ i ∈ S_Ic, {ω | t i ≤ Y i ω}) = {ω | ∀ i ∈ Iᶜ, t i ≤ Y i ω} := by
    ext ω; simp [S_Ic]
  rw [← h_I, ← h_Ic, ← h_all,
    hY_indep.meas_biInter (fun i _ ↦ hS_meas i (Finset.mem_univ i)),
    hY_indep.meas_biInter (fun i _ ↦ hS_meas i (Finset.mem_univ i)),
    hY_indep.meas_biInter (fun i _ ↦ hS_meas i (Finset.mem_univ i))]
  have hdisj : Disjoint S_I S_Ic := Finset.disjoint_iff_ne.mpr fun a ha b hb hab ↦ by
    subst hab
    have h1 : a ∈ I := by simpa [S_I] using ha
    have h2 : a ∈ Iᶜ := by simpa [S_Ic] using hb
    exact h2 h1
  have hunion : S_I ∪ S_Ic = Finset.univ := by
    ext i
    simp [S_I, S_Ic, em]
  rw [← Finset.prod_union hdisj, hunion]

/-- **Mutual independence implies PUOD**: any mutually independent finite family of `AEMeasurable`
real random variables is positively upper orthant dependent. -/
theorem iIndepFun.isPosUpperOrthantDep [Fintype ι] {X : ι → Ω → ℝ} {μ : Measure Ω}
    (hX_indep : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ) :
    IsPosUpperOrthantDep X μ :=
  have := hX_indep.isProbabilityMeasure
  (iIndepFun.isStrongPosUpperOrthantDep hX_indep hX).isPosUpperOrthantDep

end OrthantHierarchy

end PaperLib.ProbabilityTheory
