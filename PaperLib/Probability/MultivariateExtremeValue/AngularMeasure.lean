module

public import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic

/-!
# Angular Measures, Exponent Measures, and Multivariate Extreme-Value Laws

This module develops the canonical spectral and angular-measure foundation for multivariate
extreme-value (MEV) distributions with unit Fréchet margins on `Fin d → ℝ`:

1. **Standard simplex carrier**: `simplexSet d` as the image of `Convexity.StdSimplex ℝ (Fin d)`
   in `Fin d → ℝ`, with closedness, compactness, measurability, nonemptiness for `[NeZero d]`, and
   coordinate `[0, 1]` bounds.
2. **Angular measure class and bundled carrier**: `IsAngularMeasure d H` characterizing Borel
   probability measures supported on `simplexSet d` with equal first moments `∫ w, w i ∂H = d⁻¹`,
   the bundled structure `AngularMeasure d`, canonical independence (`indepAngularMeasure`),
   complete dependence (`perfectDepAngularMeasure`), bivariate density construction
   (`ofBivariateDensityAngularMeasure`) with exact integral formula, and nontriviality witnesses.
3. **Exponent measure and MEV joint CDF**: `exponentMeasure H z` and `mevJointCdf H z`,
   integrability of the spectral supremum, positive homogeneity `exponentMeasure_smul`,
   max-stability `mevJointCdf_pow_nat`, evaluations on independence and perfect dependence, and
   unit Fréchet marginal limits `tendsto_mevJointCdf_marginal`.
4. **Poisson spectral representation (`mevMeasure`)**: realization of the genuine `d`-dimensional
   MEV probability measure on `Fin d → ℝ` via the measurable spectral maximum `spectralMax` of a
   Poisson random measure with intensity `(volume.restrict (Ioi 0)).prod H.measure`, establishing
   almost-sure positivity, exact joint CDF `(mevMeasure H).real {z | ∀ i, z i ≤ x i} =
   mevJointCdf H x` on all of `Fin d → ℝ`, and exact unit Fréchet one-dimensional margins.

## Main declarations

* `ProbabilityTheory.simplexSet`, `ProbabilityTheory.mem_simplexSet_iff`,
  `ProbabilityTheory.isClosed_simplexSet`, `ProbabilityTheory.isCompact_simplexSet`,
  `ProbabilityTheory.measurableSet_simplexSet`, `ProbabilityTheory.simplexSet_nonempty`,
  `ProbabilityTheory.mem_Icc_of_mem_simplexSet`: standard `(d - 1)`-simplex carrier in
  `Fin d → ℝ`.
* `ProbabilityTheory.IsAngularMeasure`, `ProbabilityTheory.isAngularMeasure_iff`,
  `ProbabilityTheory.AngularMeasure`, `ProbabilityTheory.indepAngularMeasure`,
  `ProbabilityTheory.perfectDepAngularMeasure`,
  `ProbabilityTheory.ofBivariateDensityAngularMeasure`,
  `ProbabilityTheory.integral_ofBivariateDensityAngularMeasure`,
  `ProbabilityTheory.exists_isAngularMeasure`, `ProbabilityTheory.exists_not_isAngularMeasure`:
  angular measure predicate, bundled carrier, canonical examples, and sharpness witnesses.
* `ProbabilityTheory.exponentMeasure`, `ProbabilityTheory.mevJointCdf`,
  `ProbabilityTheory.exponentMeasure_smul`, `ProbabilityTheory.mevJointCdf_pow_nat`,
  `ProbabilityTheory.exponentMeasure_indep`, `ProbabilityTheory.exponentMeasure_perfectDep`,
  `ProbabilityTheory.tendsto_mevJointCdf_marginal`: exponent measure, MEV joint CDF,
  max-stability, and unit Fréchet marginal limit.
* `ProbabilityTheory.spectralIntensity`, `ProbabilityTheory.spectralMax`,
  `ProbabilityTheory.mevMeasure`, `ProbabilityTheory.isProbabilityMeasure_mevMeasure`,
  `ProbabilityTheory.ae_pos_mevMeasure`, `ProbabilityTheory.measureReal_mevMeasure_sublevel`,
  `ProbabilityTheory.map_eval_mevMeasure_eq_frechetMeasure`: Poisson spectral representation and
  exact joint-CDF and marginal identification.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Standard Simplex Carrier -/

/-- The standard `(d - 1)`-simplex in `Fin d → ℝ`, realized as the image of
`Convexity.StdSimplex ℝ (Fin d)` under `weights`. -/
def simplexSet (d : ℕ) : Set (Fin d → ℝ) :=
  Set.range (fun p : Convexity.StdSimplex ℝ (Fin d) ↦ (p.weights : Fin d → ℝ))

/-- Definitional unfolding of `simplexSet`. -/
theorem simplexSet_def (d : ℕ) : simplexSet d =
    Set.range (fun p : Convexity.StdSimplex ℝ (Fin d) ↦ (p.weights : Fin d → ℝ)) := (rfl)

/-- Membership in `simplexSet d` is nonnegativity of every coordinate together with unit sum. -/
@[simp, grind =] theorem mem_simplexSet_iff {d : ℕ} {w : Fin d → ℝ} :
    w ∈ simplexSet d ↔ (∀ i : Fin d, 0 ≤ w i) ∧ ∑ i : Fin d, w i = 1 := by
  rw [simplexSet_def, Convexity.StdSimplex.range_toFun_comp_weights]
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]

/-- `simplexSet d` is closed in `Fin d → ℝ`. -/
theorem isClosed_simplexSet (d : ℕ) : IsClosed (simplexSet d) :=
  (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ (Fin d)).isClosed_range

/-- `simplexSet d` is compact in `Fin d → ℝ`. -/
theorem isCompact_simplexSet (d : ℕ) : IsCompact (simplexSet d) := by
  simpa only [simplexSet_def, Set.image_univ] using isCompact_univ.image
    (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ (Fin d)).continuous

/-- `simplexSet d` is Borel measurable in `Fin d → ℝ`. -/
theorem measurableSet_simplexSet (d : ℕ) :
    MeasurableSet (simplexSet d) := (isClosed_simplexSet d).measurableSet

/-- For `d ≠ 0` (`[NeZero d]`), `simplexSet d` is nonempty. -/
theorem simplexSet_nonempty (d : ℕ) [NeZero d] : (simplexSet d).Nonempty := Set.range_nonempty _

/-- Every coordinate of a point in `simplexSet d` lies in `[0, 1]`. -/
theorem mem_Icc_of_mem_simplexSet {d : ℕ} {w : Fin d → ℝ} (hw : w ∈ simplexSet d) (i : Fin d) :
    w i ∈ Set.Icc (0 : ℝ) 1 := by
  rcases mem_simplexSet_iff.mp hw with ⟨hnn, hsum⟩
  exact ⟨hnn i, hsum ▸ Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)⟩

/-! ### 2. Angular Measure Class, Bundled Carrier, and Canonical Examples -/

/-- A Borel probability measure `H` on `Fin d → ℝ` is an **angular measure** (spectral measure on
the unit simplex with unit-Fréchet-normalized margins) if it concentrates a.s. on `simplexSet d`
and has equal coordinate expectations `∫ w, w i ∂H = (d : ℝ)⁻¹`. -/
class IsAngularMeasure (d : ℕ) (H : Measure (Fin d → ℝ)) : Prop extends
    IsProbabilityMeasure H where
  /-- Almost sure support on the standard simplex `simplexSet d`. -/
  ae_mem_simplexSet : ∀ᵐ w ∂H, w ∈ simplexSet d
  /-- Equal first-moment constraint `∫ w, w i ∂H = (d : ℝ)⁻¹` in every coordinate. -/
  integral_coord_eq : ∀ i : Fin d, ∫ w, w i ∂H = (d : ℝ)⁻¹

/-- Characterization of `IsAngularMeasure d H`. -/
@[simp, grind =] theorem isAngularMeasure_iff {d : ℕ} {H : Measure (Fin d → ℝ)} :
    IsAngularMeasure d H ↔ IsProbabilityMeasure H ∧ (∀ᵐ w ∂H, w ∈ simplexSet d) ∧
      (∀ i : Fin d, ∫ w, w i ∂H = (d : ℝ)⁻¹) :=
  ⟨fun h ↦ ⟨h.toIsProbabilityMeasure, h.ae_mem_simplexSet, h.integral_coord_eq⟩,
    fun ⟨hp, hs, hi⟩ ↦ @IsAngularMeasure.mk d H hp hs hi⟩

/-- Any angular measure has positive dimension `0 < d` (since `simplexSet 0 = ∅`). -/
theorem IsAngularMeasure.pos_dim {d : ℕ} {H : Measure (Fin d → ℝ)} (hH : IsAngularMeasure d H) :
    0 < d := by
  by_contra h0; obtain rfl : d = 0 := Nat.eq_zero_of_not_pos h0
  have hae : ∀ᵐ w ∂H, False := hH.ae_mem_simplexSet.mono fun _ hw ↦ by
    have hsum := (mem_simplexSet_iff.mp hw).2; simp at hsum
  rw [ae_iff] at hae; have hnull : H Set.univ = 0 := by simp at hae
  exact zero_ne_one (hnull.symm.trans (@measure_univ _ _ H hH.toIsProbabilityMeasure))

/-- Under an angular measure, every coordinate is almost surely nonnegative. -/
theorem IsAngularMeasure.ae_nonneg {d : ℕ} {H : Measure (Fin d → ℝ)} [IsAngularMeasure d H]
    (i : Fin d) : ∀ᵐ w ∂H, 0 ≤ w i :=
  IsAngularMeasure.ae_mem_simplexSet.mono fun _ hw ↦ (mem_simplexSet_iff.mp hw).1 i

/-- Under an angular measure, every coordinate is almost surely at most `1`. -/
theorem IsAngularMeasure.ae_le_one {d : ℕ} {H : Measure (Fin d → ℝ)} [IsAngularMeasure d H]
    (i : Fin d) : ∀ᵐ w ∂H, w i ≤ 1 :=
  IsAngularMeasure.ae_mem_simplexSet.mono fun _ hw ↦ (mem_Icc_of_mem_simplexSet hw i).2

/-- Under an angular measure, the coordinates sum to `1` almost surely. -/
theorem IsAngularMeasure.ae_sum_eq_one {d : ℕ} {H : Measure (Fin d → ℝ)} [IsAngularMeasure d H] :
    ∀ᵐ w ∂H, ∑ i : Fin d, w i = 1 :=
  IsAngularMeasure.ae_mem_simplexSet.mono fun _ hw ↦ (mem_simplexSet_iff.mp hw).2

/-- Every coordinate projection `w ↦ w i` is integrable with respect to any angular measure. -/
theorem IsAngularMeasure.integrable_coord {d : ℕ} {H : Measure (Fin d → ℝ)} [IsAngularMeasure d H]
    (i : Fin d) : Integrable (fun w : Fin d → ℝ ↦ w i) H :=
  Integrable.of_mem_Icc 0 1 (continuous_apply i).aemeasurable
    (IsAngularMeasure.ae_mem_simplexSet.mono fun _ hw ↦ mem_Icc_of_mem_simplexSet hw i)

/-- Bundled `d`-dimensional angular measure on `Fin d → ℝ`. -/
@[ext]
structure AngularMeasure (d : ℕ) where
  /-- The underlying Borel probability measure on `Fin d → ℝ`. -/
  measure : Measure (Fin d → ℝ)
  /-- Witness that `measure` is a `d`-dimensional angular measure. -/
  isAngularMeasure : IsAngularMeasure d measure

/-- Typeclass witness that `H.measure` is an angular measure. -/
instance AngularMeasure.instIsAngularMeasure {d : ℕ} (H : AngularMeasure d) :
    IsAngularMeasure d H.measure := H.isAngularMeasure

/-- Typeclass witness that `H.measure` is a probability measure. -/
instance AngularMeasure.instIsProbabilityMeasure {d : ℕ} (H : AngularMeasure d) :
    IsProbabilityMeasure H.measure := H.isAngularMeasure.toIsProbabilityMeasure

/-- Projection `measure` of a constructed `AngularMeasure`. -/
@[simp] theorem AngularMeasure.measure_mk {d : ℕ} (μ : Measure (Fin d → ℝ))
    (h : IsAngularMeasure d μ) : (AngularMeasure.mk μ h).measure = μ := (rfl)

/-- Coordinate expectation identity on a bundled `AngularMeasure`. -/
@[simp] theorem AngularMeasure.integral_coord_eq {d : ℕ} (H : AngularMeasure d) (i : Fin d) :
    ∫ w, w i ∂H.measure = (d : ℝ)⁻¹ := IsAngularMeasure.integral_coord_eq i

/-- Almost-sure support on `simplexSet d` for a bundled `AngularMeasure`. -/
theorem AngularMeasure.ae_mem_simplexSet {d : ℕ} (H : AngularMeasure d) :
    ∀ᵐ w ∂H.measure, w ∈ simplexSet d := IsAngularMeasure.ae_mem_simplexSet

/-- Integrability of coordinate projections under a bundled `AngularMeasure`. -/
theorem AngularMeasure.integrable_coord {d : ℕ} (H : AngularMeasure d) (i : Fin d) :
    Integrable (fun w : Fin d → ℝ ↦ w i) H.measure := IsAngularMeasure.integrable_coord i

/-- Every `AngularMeasure d` has positive dimension `0 < d`. -/
theorem AngularMeasure.pos_dim {d : ℕ} (H : AngularMeasure d) : 0 < d := H.isAngularMeasure.pos_dim

/-- Every `AngularMeasure d` satisfies `NeZero d`. -/
theorem AngularMeasure.neZero {d : ℕ} (H : AngularMeasure d) : NeZero d := ⟨H.pos_dim.ne'⟩

/-- The canonical **independence angular measure** `(d : ℝ≥0∞)⁻¹ • ∑ i, δ_{e_i}` placing equal
mass `d⁻¹` at each standard basis vertex `Pi.single i 1` (`[NeZero d]`). -/
def indepAngularMeasure (d : ℕ) [NeZero d] : AngularMeasure d where
  measure := (d : ℝ≥0∞)⁻¹ • ∑ i : Fin d, Measure.dirac (Pi.single i (1 : ℝ))
  isAngularMeasure := by
    let μ : Measure (Fin d → ℝ) :=
      (d : ℝ≥0∞)⁻¹ • ∑ i : Fin d, Measure.dirac (Pi.single i (1 : ℝ))
    have hprob : IsProbabilityMeasure μ := ⟨by
      simp [μ, smul_apply, sum_apply,
        ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne d)) (ENNReal.natCast_ne_top d)]⟩
    have hae : ∀ᵐ w ∂μ, w ∈ simplexSet d := by
      have hsingle (i : Fin d) : Pi.single i (1 : ℝ) ∈ simplexSet d := by
        rw [mem_simplexSet_iff]; refine ⟨fun j ↦ ?_, by simp⟩; by_cases hj : j = i <;> simp [hj]
      rw [ae_iff]; change μ (simplexSet d)ᶜ = 0
      simp only [μ, smul_apply, smul_eq_mul, sum_apply,
        Measure.dirac_apply' _ (measurableSet_simplexSet d).compl]; simp [hsingle]
    refine ⟨hae, fun j ↦ ?_⟩
    rw [integral_smul_measure, integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp))]
    simp_rw [integral_dirac]
    simp [Pi.single_apply, ENNReal.toReal_inv]

/-- Underlying measure of `indepAngularMeasure d`. -/
@[simp]
theorem measure_indepAngularMeasure (d : ℕ) [NeZero d] : (indepAngularMeasure d).measure =
    (d : ℝ≥0∞)⁻¹ • ∑ i : Fin d, Measure.dirac (Pi.single i (1 : ℝ)) := (rfl)

/-- The canonical **perfect-dependence angular measure** `δ_{(d⁻¹, ..., d⁻¹)}` concentrating unit
mass at the barycenter of `simplexSet d` (`[NeZero d]`). -/
def perfectDepAngularMeasure (d : ℕ) [NeZero d] : AngularMeasure d where
  measure := Measure.dirac (fun _ : Fin d ↦ (d : ℝ)⁻¹)
  isAngularMeasure := by
    have hbary : (fun _ : Fin d ↦ (d : ℝ)⁻¹) ∈ simplexSet d := by
      rw [mem_simplexSet_iff]
      exact ⟨fun _ ↦ by positivity, by
        simp [mul_inv_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr (NeZero.ne d))]⟩
    refine ⟨?_, fun i ↦ by simp [integral_dirac]⟩
    rw [ae_iff]; change (Measure.dirac fun _ : Fin d ↦ (d : ℝ)⁻¹) (simplexSet d)ᶜ = 0
    rw [Measure.dirac_apply' _ (measurableSet_simplexSet d).compl]; simp [hbary]

/-- Underlying measure of `perfectDepAngularMeasure d`. -/
@[simp]
theorem measure_perfectDepAngularMeasure (d : ℕ) [NeZero d] :
    (perfectDepAngularMeasure d).measure = Measure.dirac (fun _ : Fin d ↦ (d : ℝ)⁻¹) := (rfl)

private lemma integrableOn_of_bivariateDensity {h : ℝ → ℝ} (h1 : ∫ w in Set.Icc 0 1, h w = 1) :
    IntegrableOn h (Set.Icc 0 1) := by_contra fun hn ↦ one_ne_zero (h1 ▸ integral_undef hn)

private lemma bivariateDensity_ae_Icc (h : ℝ → ℝ) :
    ∀ᵐ w ∂(volume.withDensity (fun w ↦ ENNReal.ofReal (if w ∈ Set.Icc 0 1 then h w else 0))),
      w ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]; change (volume.withDensity _) (Set.Icc (0 : ℝ) 1)ᶜ = 0
  rw [withDensity_apply _ measurableSet_Icc.compl]
  exact setLIntegral_eq_zero measurableSet_Icc.compl fun w hw ↦ by
    dsimp; rw [ite_eq_right (Set.notMem_of_mem_compl hw), ENNReal.ofReal_zero]

private lemma isProbabilityMeasure_bivariateDensity_base {h : ℝ → ℝ}
    (h0 : ∀ w ∈ Set.Icc 0 1, 0 ≤ h w) (h1 : ∫ w in Set.Icc 0 1, h w = 1) : IsProbabilityMeasure
      (volume.withDensity (fun w ↦ ENNReal.ofReal (if w ∈ Set.Icc 0 1 then h w else 0))) := by
  have hind : (fun w ↦ ENNReal.ofReal (if w ∈ Set.Icc 0 1 then h w else 0)) =
      (Set.Icc 0 1).indicator (fun w ↦ ENNReal.ofReal (h w)) := by
    ext w; by_cases hw : w ∈ Set.Icc 0 1 <;> simp [hw]
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hind,
    lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_of_bivariateDensity h1)
      (ae_restrict_of_forall_mem measurableSet_Icc h0), h1, ENNReal.ofReal_one]

private lemma integral_bivariateDensity_map {h : ℝ → ℝ} (hm : Measurable h)
    (h0 : ∀ w ∈ Set.Icc 0 1, 0 ≤ h w) {f : (Fin 2 → ℝ) → ℝ} (hf : Measurable f) :
    ∫ v, f v ∂((volume.withDensity
        (fun w ↦ ENNReal.ofReal (if w ∈ Set.Icc 0 1 then h w else 0))).map
        (fun w ↦ ![w, 1 - w])) = ∫ w in (0 : ℝ)..1, f ![w, 1 - w] * h w := by
  let ρ : ℝ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (if w ∈ Set.Icc 0 1 then h w else 0)
  have hρ : Measurable ρ := (Measurable.ite measurableSet_Icc hm measurable_const).ennreal_ofReal
  have hφ : Measurable (fun w : ℝ ↦ ![w, 1 - w]) :=
    measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> fun_prop
  rw [integral_map hφ.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hρ (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hind : (fun w ↦ (ρ w).toReal • f ![w, 1 - w]) =
      (Set.Icc (0 : ℝ) 1).indicator (fun w ↦ f ![w, 1 - w] * h w) := by
    ext w; dsimp only [ρ]
    by_cases hw : w ∈ Set.Icc (0 : ℝ) 1
    · rw [ite_eq_left hw, ENNReal.toReal_ofReal (h0 w hw), smul_eq_mul, mul_comm,
        Set.indicator_of_mem hw]
    · rw [ite_eq_right hw, ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul,
        Set.indicator_of_notMem hw]
  rw [hind, integral_indicator measurableSet_Icc, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le zero_le_one]

/-- Construct a bivariate (`d = 2`) angular measure from a nonnegative measurable density `h` on
`[0, 1]` with total integral `1` and first moment `1 / 2`, as the pushforward along
`w ↦ ![w, 1 - w]` of `volume.withDensity (fun w ↦ ENNReal.ofReal (if w ∈ Icc 0 1 then h w else 0))`.
-/
def ofBivariateDensityAngularMeasure (h : ℝ → ℝ) (hm : Measurable h)
    (h0 : ∀ w ∈ Set.Icc 0 1, 0 ≤ h w) (h1 : ∫ w in Set.Icc 0 1, h w = 1)
    (hmom : ∫ w in Set.Icc 0 1, w * h w = 1 / 2) : AngularMeasure 2 where
  measure := (volume.withDensity
      (fun w ↦ ENNReal.ofReal (if w ∈ Set.Icc 0 1 then h w else 0))).map
      (fun w ↦ ![w, 1 - w])
  isAngularMeasure := by
    let ν := volume.withDensity (fun w ↦ ENNReal.ofReal (if w ∈ Set.Icc 0 1 then h w else 0))
    let φ : ℝ → Fin 2 → ℝ := fun w ↦ ![w, 1 - w]
    have hφ : Measurable φ := measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> fun_prop
    have : IsProbabilityMeasure ν := isProbabilityMeasure_bivariateDensity_base h0 h1
    have hae_simp : ∀ᵐ v ∂(ν.map φ), v ∈ simplexSet 2 :=
      (ae_map_iff hφ.aemeasurable (measurableSet_simplexSet 2)).mpr
        ((bivariateDensity_ae_Icc h).mono fun w hw ↦ by
          change φ w ∈ simplexSet 2
          rw [mem_simplexSet_iff, Fin.forall_fin_two, Fin.sum_univ_two]
          exact ⟨⟨hw.1, sub_nonneg.mpr hw.2⟩, by simp [φ]⟩)
    refine ⟨hae_simp, fun i ↦ ?_⟩
    rw [integral_bivariateDensity_map hm h0 (measurable_pi_apply i),
      intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    fin_cases i
    · dsimp; simp [hmom]
    · dsimp
      have hint_wh : IntegrableOn (fun w ↦ w * h w) (Set.Icc 0 1) :=
        by_contra fun hn ↦ by norm_num [integral_undef hn] at hmom
      rw [show (fun w ↦ (1 - w) * h w) = fun w ↦ h w - w * h w from by ext w; ring,
        integral_sub (integrableOn_of_bivariateDensity h1) hint_wh, h1, hmom]; norm_num

/-- Underlying measure of `ofBivariateDensityAngularMeasure`. -/
@[simp]
theorem measure_ofBivariateDensityAngularMeasure (h : ℝ → ℝ) (hm : Measurable h)
    (h0 : ∀ w ∈ Set.Icc 0 1, 0 ≤ h w) (h1 : ∫ w in Set.Icc 0 1, h w = 1)
    (hmom : ∫ w in Set.Icc 0 1, w * h w = 1 / 2) :
    (ofBivariateDensityAngularMeasure h hm h0 h1 hmom).measure =
      (volume.withDensity (fun w ↦ ENNReal.ofReal (if w ∈ Set.Icc 0 1 then h w else 0))).map
        (fun w ↦ ![w, 1 - w]) := (rfl)

/-- Integrability of bounded measurable observables under `ofBivariateDensityAngularMeasure`. -/
theorem integrable_ofBivariateDensityAngularMeasure {h : ℝ → ℝ} (hm : Measurable h)
    (h0 : ∀ w ∈ Set.Icc 0 1, 0 ≤ h w) (h1 : ∫ w in Set.Icc 0 1, h w = 1)
    (hmom : ∫ w in Set.Icc 0 1, w * h w = 1 / 2)
    {f : (Fin 2 → ℝ) → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ v ∈ simplexSet 2, |f v| ≤ C) :
    Integrable f (ofBivariateDensityAngularMeasure h hm h0 h1 hmom).measure :=
  Integrable.of_bound hf.aestronglyMeasurable C
    ((ofBivariateDensityAngularMeasure h hm h0 h1 hmom).ae_mem_simplexSet.mono fun v hv ↦ by
      simpa [Real.norm_eq_abs] using hC v hv)

/-- Exact integral formula for bounded measurable observables integrated against
`ofBivariateDensityAngularMeasure`. -/
theorem integral_ofBivariateDensityAngularMeasure {h : ℝ → ℝ} (hm : Measurable h)
    (h0 : ∀ w ∈ Set.Icc 0 1, 0 ≤ h w) (h1 : ∫ w in Set.Icc 0 1, h w = 1)
    (hmom : ∫ w in Set.Icc 0 1, w * h w = 1 / 2)
    {f : (Fin 2 → ℝ) → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ v ∈ simplexSet 2, |f v| ≤ C) :
    ∫ v, f v ∂(ofBivariateDensityAngularMeasure h hm h0 h1 hmom).measure =
      ∫ w in (0 : ℝ)..1, f ![w, 1 - w] * h w := by
  have _hint := integrable_ofBivariateDensityAngularMeasure hm h0 h1 hmom hf hC
  rw [measure_ofBivariateDensityAngularMeasure]; exact integral_bivariateDensity_map hm h0 hf

/-- Existence of an angular measure in every positive dimension `[NeZero d]`. -/
theorem exists_isAngularMeasure (d : ℕ) [NeZero d] :
    ∃ H : Measure (Fin d → ℝ), IsAngularMeasure d H :=
  ⟨(indepAngularMeasure d).measure, (indepAngularMeasure d).isAngularMeasure⟩

/-- Sharpness witness: in dimension `2`, the Dirac measure at `![1, 0]` is a probability measure
supported on `simplexSet 2` that fails `IsAngularMeasure 2` (violating the equal-mean constraint).
-/
theorem exists_not_isAngularMeasure : ∃ H : Measure (Fin 2 → ℝ),
    IsProbabilityMeasure H ∧ (∀ᵐ w ∂H, w ∈ simplexSet 2) ∧ ¬ IsAngularMeasure 2 H := by
  refine ⟨Measure.dirac ![1, 0], inferInstance, ?_, ?_⟩
  · have hmem : (![1, 0] : Fin 2 → ℝ) ∈ simplexSet 2 := by
      rw [mem_simplexSet_iff, Fin.forall_fin_two, Fin.sum_univ_two]; norm_num
    rw [ae_iff]; change (Measure.dirac ![1, 0]) (simplexSet 2)ᶜ = 0
    rw [Measure.dirac_apply' _ (measurableSet_simplexSet 2).compl]; simp [hmem]
  · intro h; have heq := h.integral_coord_eq 0; rw [integral_dirac] at heq; norm_num at heq

/-! ### 3. Exponent Measure and MEV Joint CDF -/

/-- The **exponent measure** `ℓ(z) = d ∫ (max_i w_i / z_i) dH(w)` associated with a
`d`-dimensional angular measure `H` (defined as `0` when `d = 0`). -/
def exponentMeasure {d : ℕ} (H : AngularMeasure d) (z : Fin d → ℝ) : ℝ :=
  if hd : 0 < d then (d : ℝ) *
    ∫ w, (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun i ↦ w i / z i) ∂H.measure
  else 0

/-- Definitional unfolding of `exponentMeasure`. -/
theorem exponentMeasure_def {d : ℕ} (H : AngularMeasure d) (z : Fin d → ℝ) :
    exponentMeasure H z = if hd : 0 < d then (d : ℝ) * ∫ w,
      (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun i ↦ w i / z i) ∂H.measure
    else 0 := (rfl)

/-- Unfolding of `exponentMeasure` for `0 < d`. -/
theorem exponentMeasure_of_pos {d : ℕ} (H : AngularMeasure d) (hd : 0 < d) (z : Fin d → ℝ) :
    exponentMeasure H z = (d : ℝ) * ∫ w,
      (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun i ↦ w i / z i) ∂H.measure :=
  by rw [exponentMeasure_def, dite_eq_left hd]

/-- The **multivariate extreme-value (MEV) joint CDF** `G(z) = exp(-ℓ(z))` for `z > 0`
coordinatewise and `0` otherwise. -/
def mevJointCdf {d : ℕ} (H : AngularMeasure d) (z : Fin d → ℝ) : ℝ :=
  if ∀ i : Fin d, 0 < z i then Real.exp (-exponentMeasure H z) else 0

/-- Definitional unfolding of `mevJointCdf`. -/
theorem mevJointCdf_def {d : ℕ} (H : AngularMeasure d) (z : Fin d → ℝ) :
    mevJointCdf H z = if ∀ i : Fin d, 0 < z i then Real.exp (-exponentMeasure H z) else 0 := (rfl)

/-- Evaluation of `mevJointCdf` on the positive orthant. -/
@[simp, grind =] theorem mevJointCdf_of_pos {d : ℕ} (H : AngularMeasure d) {z : Fin d → ℝ}
    (hz : ∀ i : Fin d, 0 < z i) : mevJointCdf H z = Real.exp (-exponentMeasure H z) := by
  rw [mevJointCdf_def, ite_eq_left hz]

/-- Vanishing of `mevJointCdf` outside the positive orthant. -/
theorem mevJointCdf_of_not_pos {d : ℕ} (H : AngularMeasure d) {z : Fin d → ℝ}
    (hz : ¬ ∀ i : Fin d, 0 < z i) : mevJointCdf H z = 0 := by
  rw [mevJointCdf_def, ite_eq_right hz]

private lemma abs_finset_sup'_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    |s.sup' hs f| ≤ s.sup' hs (fun i ↦ |f i|) := by
  rw [abs_le]; obtain ⟨i₀, hi₀⟩ := hs
  refine ⟨(neg_le_neg (Finset.le_sup' (fun i ↦ |f i|) hi₀)).trans
    ((neg_abs_le (f i₀)).trans (Finset.le_sup' f hi₀)),
    Finset.sup'_le _ _ fun i hi ↦ (le_abs_self (f i)).trans (Finset.le_sup' (fun j ↦ |f j|) hi)⟩

/-- For any `z : Fin d → ℝ`, the spectral supremum `w ↦ sup_i (w i / z i)` is integrable with
respect to `H.measure`. -/
theorem integrable_sup_div {d : ℕ} (H : AngularMeasure d) (hd : 0 < d) (z : Fin d → ℝ) :
    Integrable (fun w : Fin d → ℝ ↦
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun i ↦ w i / z i) H.measure := by
  let hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  have hcont : Continuous (fun w : Fin d → ℝ ↦ Finset.univ.sup' hne fun i ↦ w i / z i) :=
    Continuous.finset_sup'_apply hne fun i _ ↦ by fun_prop
  refine Integrable.of_bound hcont.aestronglyMeasurable (Finset.univ.sup' hne fun i ↦ |(z i)⁻¹|) ?_
  filter_upwards [H.ae_mem_simplexSet] with w hw; rw [Real.norm_eq_abs]
  refine (abs_finset_sup'_le _ hne _).trans (Finset.sup'_le _ _ fun i _ ↦ ?_)
  have hi := mem_Icc_of_mem_simplexSet hw i; rw [div_eq_mul_inv, abs_mul, abs_of_nonneg hi.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hi.2).trans
    (Finset.le_sup' (fun j ↦ |(z j)⁻¹|) (Finset.mem_univ i))

/-- Nonnegativity of `exponentMeasure H z` whenever `0 ≤ z i` for all `i`. -/
theorem exponentMeasure_nonneg {d : ℕ} (H : AngularMeasure d) {z : Fin d → ℝ}
    (hz : ∀ i : Fin d, 0 ≤ z i) : 0 ≤ exponentMeasure H z := by
  rw [exponentMeasure_def]; split_ifs with hd
  · refine mul_nonneg (Nat.cast_nonneg d) (integral_nonneg_of_ae ?_)
    filter_upwards [H.ae_mem_simplexSet] with w hw
    exact (div_nonneg ((mem_simplexSet_iff.mp hw).1 ⟨0, hd⟩) (hz ⟨0, hd⟩)).trans
      (Finset.le_sup' (fun i ↦ w i / z i) (Finset.mem_univ ⟨0, hd⟩))
  · exact le_rfl

/-- `mevJointCdf H z` is nonnegative for all `z`. -/
theorem mevJointCdf_nonneg {d : ℕ} (H : AngularMeasure d) (z : Fin d → ℝ) :
    0 ≤ mevJointCdf H z := by
  by_cases hz : ∀ i, 0 < z i
  · rw [mevJointCdf_of_pos H hz]; exact (Real.exp_pos _).le
  · rw [mevJointCdf_of_not_pos H hz]

/-- `mevJointCdf H z` is at most `1` for all `z`. -/
theorem mevJointCdf_le_one {d : ℕ} (H : AngularMeasure d) (z : Fin d → ℝ) :
    mevJointCdf H z ≤ 1 := by
  by_cases hz : ∀ i, 0 < z i
  · rw [mevJointCdf_of_pos H hz, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (exponentMeasure_nonneg H fun i ↦ (hz i).le)
  · rw [mevJointCdf_of_not_pos H hz]; exact zero_le_one

/-- Positive `(-1)`-homogeneity of the exponent measure: `ℓ(c • z) = c⁻¹ * ℓ(z)` for `c > 0`. -/
theorem exponentMeasure_smul {d : ℕ} (H : AngularMeasure d) {c : ℝ} (hc : 0 < c) (z : Fin d → ℝ) :
    exponentMeasure H (c • z) = c⁻¹ * exponentMeasure H z := by
  rw [exponentMeasure_def, exponentMeasure_def]; split_ifs with hd
  · let hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
    have heq (w : Fin d → ℝ) : Finset.univ.sup' hne (fun i ↦ w i / (c • z) i) =
        c⁻¹ * Finset.univ.sup' hne (fun i ↦ w i / z i) := by
      have hdiv (i : Fin d) : w i / (c • z) i = c⁻¹ * (w i / z i) := by
        simp [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]; ring
      simp_rw [hdiv]
      exact (Finset.mul₀_sup' (inv_nonneg.mpr hc.le) (fun i ↦ w i / z i) _ hne).symm
    simp_rw [heq, integral_const_mul]; ring
  · simp

/-- Max-stability of the MEV joint CDF: `G(n • z) ^ n = G(z)` for every `n > 0`. -/
theorem mevJointCdf_pow_nat {d : ℕ} (H : AngularMeasure d) {n : ℕ} (hn : 0 < n) (z : Fin d → ℝ) :
    mevJointCdf H (fun i ↦ (n : ℝ) * z i) ^ n = mevJointCdf H z := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hz : ∀ i, 0 < z i
  · have hnz : ∀ i, 0 < (n : ℝ) * z i := fun i ↦ mul_pos hnR (hz i)
    rw [mevJointCdf_of_pos H hnz, mevJointCdf_of_pos H hz, ← Real.exp_nat_mul,
      show (fun i ↦ (n : ℝ) * z i) = (n : ℝ) • z from rfl, exponentMeasure_smul H hnR]
    congr 1; field_simp [hnR.ne']
  · have hnz : ¬ ∀ i, 0 < (n : ℝ) * z i := fun h ↦ hz fun i ↦ (mul_pos_iff_of_pos_left hnR).mp (h i)
    rw [mevJointCdf_of_not_pos H hnz, mevJointCdf_of_not_pos H hz, zero_pow hn.ne']

/-- Exact evaluation of `exponentMeasure` for the independence angular measure on nonnegative
vectors: `ℓ(z) = ∑ i, (z i)⁻¹`. -/
theorem exponentMeasure_indep {d : ℕ} [NeZero d] {z : Fin d → ℝ} (hz : ∀ i : Fin d, 0 ≤ z i) :
    exponentMeasure (indepAngularMeasure d) z = ∑ i : Fin d, (z i)⁻¹ := by
  have hd : 0 < d := NeZero.pos d
  let hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty
  rw [exponentMeasure_of_pos _ hd, measure_indepAngularMeasure, integral_smul_measure,
    integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp))]
  simp_rw [integral_dirac]
  have hterm (i : Fin d) :
      Finset.univ.sup' hne (fun j ↦ (Pi.single i (1 : ℝ) : Fin d → ℝ) j / z j) = (z i)⁻¹ := by
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
    · by_cases hij : j = i
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij, inv_nonneg.mpr (hz i)]
    · simpa only [Pi.single_eq_same, one_div] using
        Finset.le_sup' (fun j ↦ (Pi.single i (1 : ℝ) : Fin d → ℝ) j / z j) (Finset.mem_univ i)
  simp_rw [hterm, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d)), one_mul]

/-- Exact evaluation of `exponentMeasure` for the perfect-dependence angular measure:
`ℓ(z) = max_i (z i)⁻¹`. -/
theorem exponentMeasure_perfectDep {d : ℕ} [NeZero d] (z : Fin d → ℝ) :
    exponentMeasure (perfectDepAngularMeasure d) z =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin d ↦ (z i)⁻¹ := by
  have hd : 0 < d := NeZero.pos d; have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [exponentMeasure_of_pos _ hd, measure_perfectDepAngularMeasure, integral_dirac,
    Finset.mul₀_sup' hdR.le _ _ Finset.univ_nonempty]
  congr 1; ext i; simp [div_eq_mul_inv, ← mul_assoc, mul_inv_cancel₀ hdR.ne']

/-- Closed-form CDF of the unit Fréchet measure `frechetMeasure 1`. -/
theorem cdf_frechetMeasure_one (x : ℝ) :
    cdf (frechetMeasure 1) x = if 0 < x then Real.exp (-x⁻¹) else 0 := by
  rw [cdf_frechetMeasure one_pos, Real.rpow_neg_one]

/-- Unit Fréchet marginal limit: fixing coordinate `i` at `x` and sending `z j → ∞` for all
`j ≠ i`, the MEV joint CDF `mevJointCdf H z` converges to `cdf (frechetMeasure 1) x`. -/
theorem tendsto_mevJointCdf_marginal {d : ℕ} (H : AngularMeasure d) (i : Fin d) (x : ℝ)
    {ι : Type*} {l : Filter ι} {z : ι → Fin d → ℝ}
    (hzi : ∀ᶠ a in l, z a i = x) (hzne : ∀ j ≠ i, Tendsto (fun a ↦ z a j) l atTop) :
    Tendsto (fun a ↦ mevJointCdf H (z a)) l (𝓝 (cdf (frechetMeasure 1) x)) := by
  rw [cdf_frechetMeasure_one]
  by_cases hx : 0 < x
  · rw [ite_eq_left hx]
    have hpos : ∀ᶠ a in l, ∀ j : Fin d, 0 < z a j := eventually_all.mpr fun j ↦ by
      by_cases hij : j = i
      · subst hij; exact hzi.mono fun a ha ↦ ha ▸ hx
      · exact (hzne j hij).eventually (eventually_gt_atTop 0)
    have hd : 0 < d := i.pos; have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    let hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
    have hsum : Tendsto (fun a ↦ ∑ k ∈ Finset.univ.erase i, (z a k)⁻¹) l (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.univ.erase i) fun k hk ↦
        tendsto_inv_atTop_zero.comp (hzne k (Finset.ne_of_mem_erase hk))
    have hupper : Tendsto (fun a ↦ x⁻¹ + (d : ℝ) * ∑ k ∈ Finset.univ.erase i, (z a k)⁻¹) l
        (𝓝 x⁻¹) := by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hsum)
    have hexp : Tendsto (fun a ↦ exponentMeasure H (z a)) l (𝓝 x⁻¹) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
      · filter_upwards [hzi, hpos] with a hai _; rw [exponentMeasure_of_pos H hd]
        have hle := integral_mono ((H.integrable_coord i).div_const x) (integrable_sup_div H hd _)
          fun w ↦ hai ▸ Finset.le_sup' (fun j ↦ w j / z a j) (Finset.mem_univ i)
        have hlhs : (d : ℝ) * ∫ w, w i / x ∂H.measure = x⁻¹ := by
          simp [div_eq_mul_inv, integral_mul_const, ← mul_assoc, mul_inv_cancel₀ hdR.ne']
        exact hlhs ▸ mul_le_mul_of_nonneg_left hle hdR.le
      · filter_upwards [hzi, hpos] with a hai hapos; rw [exponentMeasure_of_pos H hd]
        let R : ℝ := ∑ k ∈ Finset.univ.erase i, (z a k)⁻¹
        have hR : 0 ≤ R := Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (hapos k).le
        have hle : ∫ w, Finset.univ.sup' hne (fun j ↦ w j / z a j) ∂H.measure ≤
            ∫ w, (w i / x + R) ∂H.measure := by
          refine integral_mono_ae (integrable_sup_div H hd _)
            (((H.integrable_coord i).div_const x).add (integrable_const R)) ?_
          filter_upwards [H.ae_mem_simplexSet] with w hw
          refine Finset.sup'_le _ _ fun j _ ↦ ?_
          by_cases hij : j = i
          · subst hij; rw [hai]; exact le_add_of_nonneg_right hR
          · exact ((div_eq_mul_inv (w j) (z a j) ▸ mul_le_of_le_one_left (inv_nonneg.mpr
              (hapos j).le) (mem_Icc_of_mem_simplexSet hw j).2)).trans ((Finset.single_le_sum
              (fun k _ ↦ inv_nonneg.mpr (hapos k).le)
              (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)).trans
              (le_add_of_nonneg_left (div_nonneg (mem_Icc_of_mem_simplexSet hw i).1 hx.le)))
        have hrhs : (d : ℝ) * ∫ w, (w i / x + R) ∂H.measure = x⁻¹ + (d : ℝ) * R := by
          rw [integral_add ((H.integrable_coord i).div_const x) (integrable_const R), integral_div,
            H.integral_coord_eq i, integral_const, smul_eq_mul, probReal_univ, one_mul, mul_add]
          congr 1; rw [div_eq_mul_inv, ← mul_assoc, mul_inv_cancel₀ hdR.ne', one_mul]
        exact (mul_le_mul_of_nonneg_left hle hdR.le).trans_eq hrhs
    exact ((Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp hexp).congr'
      (hpos.mono fun a ha ↦ (mevJointCdf_of_pos H ha).symm)
  · rw [ite_eq_right hx]
    exact tendsto_const_nhds.congr'
      ((hzi.mono fun a hai h ↦ hx (hai ▸ h i) : ∀ᶠ a in l, ¬ ∀ j : Fin d, 0 < z a j).mono
        fun a ha ↦ (mevJointCdf_of_not_pos H ha).symm)

/-- Specialization of `tendsto_mevJointCdf_marginal` along `Function.update y i x` as all other
coordinates tend to `+∞`. -/
theorem tendsto_mevJointCdf_update {d : ℕ} (H : AngularMeasure d) (i : Fin d) (x : ℝ) :
    Tendsto (fun y : Fin d → ℝ ↦ mevJointCdf H (Function.update y i x))
      (Filter.pi fun _ ↦ atTop) (𝓝 (cdf (frechetMeasure 1) x)) :=
  tendsto_mevJointCdf_marginal H i x (Eventually.of_forall fun y ↦ Function.update_self i x y)
    fun j hj ↦ (Filter.tendsto_pi.mp tendsto_id j).congr fun y ↦
      (Function.update_of_ne hj x y).symm

/-! ### 4. Poisson Spectral Representation and `mevMeasure` -/

/-- Spectral Poisson intensity measure `Λ = (volume.restrict (Ioi 0)).prod H.measure` on
`ℝ × (Fin d → ℝ)`. -/
def spectralIntensity {d : ℕ} (H : AngularMeasure d) : Measure (ℝ × (Fin d → ℝ)) :=
  (volume.restrict (Set.Ioi (0 : ℝ))).prod H.measure

/-- Definitional unfolding of `spectralIntensity`. -/
theorem spectralIntensity_def {d : ℕ} (H : AngularMeasure d) :
    spectralIntensity H = (volume.restrict (Set.Ioi (0 : ℝ))).prod H.measure := (rfl)

/-- Every spectral intensity measure `spectralIntensity H` is `σ`-finite. -/
instance instSigmaFiniteSpectralIntensity {d : ℕ} (H : AngularMeasure d) :
    SigmaFinite (spectralIntensity H) :=
  inferInstanceAs (SigmaFinite ((volume.restrict (Set.Ioi (0 : ℝ))).prod H.measure))

private lemma measurableSet_spectralGe (d : ℕ) (i : Fin d) (r : ℝ) :
    MeasurableSet {(t, w) : ℝ × (Fin d → ℝ) | 0 < t ∧ r ≤ (d : ℝ) * w i / t} :=
  (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_le measurable_const
    (by fun_prop : Measurable fun p : ℝ × (Fin d → ℝ) ↦ (d : ℝ) * p.2 i / p.1))

private lemma measurableSet_spectralUnionGt (d : ℕ) (x : Fin d → ℝ) :
    MeasurableSet {(t, w) : ℝ × (Fin d → ℝ) | 0 < t ∧ ∃ i : Fin d, x i < (d : ℝ) * w i / t} := by
  rw [show {(t, w) : ℝ × (Fin d → ℝ) | 0 < t ∧ ∃ i : Fin d, x i < (d : ℝ) * w i / t} =
      ⋃ i : Fin d, {(t, w) : ℝ × (Fin d → ℝ) | 0 < t ∧ x i < (d : ℝ) * w i / t} from by
    ext p; simp [Set.mem_iUnion]]
  exact MeasurableSet.iUnion fun i ↦ (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const
      (by fun_prop : Measurable fun p : ℝ × (Fin d → ℝ) ↦ (d : ℝ) * p.2 i / p.1))

private lemma measurableSet_spectralPos (d : ℕ) (i : Fin d) :
    MeasurableSet {(t, w) : ℝ × (Fin d → ℝ) | 0 < t ∧ 0 < w i} :=
  (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_snd))

private lemma spectralIntensity_ge_eq {d : ℕ} [NeZero d] (H : AngularMeasure d) (i : Fin d)
    {r : ℝ} (hr : 0 < r) : spectralIntensity H {(t, w) : ℝ × (Fin d → ℝ) |
      0 < t ∧ r ≤ (d : ℝ) * w i / t} = ENNReal.ofReal r⁻¹ := by
  rw [spectralIntensity_def, Measure.prod_apply_symm (measurableSet_spectralGe d i r)]
  have hae : (fun w : Fin d → ℝ ↦ (volume.restrict (Set.Ioi (0 : ℝ)))
        ((fun t ↦ (t, w)) ⁻¹' {(t, w) | 0 < t ∧ r ≤ (d : ℝ) * w i / t})) =ᵐ[H.measure]
      fun w ↦ ENNReal.ofReal ((d : ℝ) * w i / r) := by
    filter_upwards [IsAngularMeasure.ae_nonneg (H := H.measure) i] with w _
    have hpre : (fun t : ℝ ↦ (t, w)) ⁻¹'
        {(t, w) : ℝ × (Fin d → ℝ) | 0 < t ∧ r ≤ (d : ℝ) * w i / t} =
        Set.Ioc (0 : ℝ) ((d : ℝ) * w i / r) := by
      ext t; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc, and_congr_right_iff]
      exact fun ht ↦ by rw [le_div_iff₀ ht, mul_comm, ← le_div_iff₀ hr]
    rw [hpre, Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero]
  rw [lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal (((H.integrable_coord i).const_mul (d : ℝ)).div_const r)
      ((IsAngularMeasure.ae_nonneg (H := H.measure) i).mono fun _ hw ↦ by positivity)]
  congr 1; rw [integral_div, integral_const_mul, H.integral_coord_eq i,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d)), one_div]

private lemma spectralIntensity_union_gt_eq {d : ℕ} [NeZero d] (H : AngularMeasure d)
    {x : Fin d → ℝ} (hx : ∀ i : Fin d, 0 < x i) :
    spectralIntensity H {(t, w) : ℝ × (Fin d → ℝ) |
        0 < t ∧ ∃ i : Fin d, x i < (d : ℝ) * w i / t} =
      ENNReal.ofReal (exponentMeasure H x) := by
  have hd : 0 < d := NeZero.pos d; have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty
  rw [spectralIntensity_def, Measure.prod_apply_symm (measurableSet_spectralUnionGt d x)]
  have hae : (fun w : Fin d → ℝ ↦ (volume.restrict (Set.Ioi (0 : ℝ))) ((fun t ↦ (t, w)) ⁻¹'
          {(t, w) | 0 < t ∧ ∃ i : Fin d, x i < (d : ℝ) * w i / t})) =ᵐ[H.measure]
      fun w ↦ ENNReal.ofReal ((d : ℝ) * Finset.univ.sup' hne (fun i ↦ w i / x i)) := by
    filter_upwards [H.ae_mem_simplexSet] with w _
    have hpre : (fun t : ℝ ↦ (t, w)) ⁻¹'
        {(t, w) : ℝ × (Fin d → ℝ) | 0 < t ∧ ∃ i : Fin d, x i < (d : ℝ) * w i / t} =
        Set.Ioo (0 : ℝ) ((d : ℝ) * Finset.univ.sup' hne (fun i ↦ w i / x i)) := by
      ext t; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioo, and_congr_right_iff]
      refine fun ht ↦ ⟨fun ⟨i, hi⟩ ↦ ?_, fun hlt ↦ ?_⟩
      · rw [lt_div_iff₀ ht, mul_comm, ← lt_div_iff₀ (hx i), mul_div_assoc] at hi
        exact hi.trans_le (mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun j ↦ w j / x j) (Finset.mem_univ i)) hdR.le)
      · obtain ⟨i, _, hi⟩ := (Finset.lt_sup'_iff hne).mp ((div_lt_iff₀' hdR).mpr hlt)
        refine ⟨i, ?_⟩; rw [lt_div_iff₀ ht, mul_comm, ← lt_div_iff₀ (hx i), mul_div_assoc]
        exact (div_lt_iff₀' hdR).mp hi
    rw [hpre, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self, Real.volume_Ioo, sub_zero]
  rw [lintegral_congr_ae hae]
  have hnn : ∀ᵐ w ∂H.measure, 0 ≤ (d : ℝ) * Finset.univ.sup' hne (fun i ↦ w i / x i) :=
    H.ae_mem_simplexSet.mono fun _ hw ↦ mul_nonneg hdR.le ((div_nonneg
      ((mem_simplexSet_iff.mp hw).1 ⟨0, hd⟩) (hx ⟨0, hd⟩).le).trans
        (Finset.le_sup' (fun j ↦ _ / x j) (Finset.mem_univ ⟨0, hd⟩)))
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_sup_div H hd x).const_mul (d : ℝ)) hnn,
    integral_const_mul, exponentMeasure_of_pos H hd]

private lemma spectralIntensity_pos_eq_top {d : ℕ} [NeZero d] (H : AngularMeasure d) (i : Fin d) :
    spectralIntensity H {(t, w) : ℝ × (Fin d → ℝ) | 0 < t ∧ 0 < w i} = ⊤ := by
  have hpos_meas : H.measure {w : Fin d → ℝ | 0 < w i} ≠ 0 := fun hzero ↦ by
    have hle : ∀ᵐ w ∂H.measure, w i ≤ 0 := by simpa only [ae_iff, not_le] using hzero
    have heq0 : ∀ᵐ w ∂H.measure, w i = 0 :=
      (IsAngularMeasure.ae_nonneg (H := H.measure) i).mp (hle.mono fun _ h2 h1 ↦ le_antisymm h2 h1)
    have hint0 : ∫ w, w i ∂H.measure = 0 := by rw [integral_congr_ae heq0, integral_zero]
    rw [H.integral_coord_eq i] at hint0
    exact (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))).ne' hint0
  rw [spectralIntensity_def, Measure.prod_apply_symm (measurableSet_spectralPos d i)]
  have hmeas_pos : MeasurableSet {w : Fin d → ℝ | 0 < w i} :=
    measurableSet_lt measurable_const (measurable_pi_apply i)
  have hle : {w : Fin d → ℝ | 0 < w i}.indicator (fun _ ↦ (⊤ : ℝ≥0∞)) ≤ fun w ↦
      (volume.restrict (Set.Ioi (0 : ℝ)))
        ((fun t ↦ (t, w)) ⁻¹' {(t, w) : ℝ × (Fin d → ℝ) | 0 < t ∧ 0 < w i}) := fun w ↦ by
    by_cases hw : 0 < w i
    · have hpre : (fun t : ℝ ↦ (t, w)) ⁻¹'
          {(t, w) : ℝ × (Fin d → ℝ) | 0 < t ∧ 0 < w i} = Set.Ioi (0 : ℝ) := by ext t; simp [hw]
      simp [hw, hpre, Measure.restrict_apply measurableSet_Ioi, Real.volume_Ioi]
    · simp [hw]
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞) = ⊤ * H.measure {w : Fin d → ℝ | 0 < w i} := (ENNReal.top_mul hpos_meas).symm
    _ = ∫⁻ w, {w : Fin d → ℝ | 0 < w i}.indicator (fun _ ↦ (⊤ : ℝ≥0∞)) w ∂H.measure :=
      (lintegral_indicator_const hmeas_pos (⊤ : ℝ≥0∞)).symm
    _ ≤ _ := lintegral_mono hle

/-- Spectral coordinate maximum extracted from a point measure `μ` on `ℝ × (Fin d → ℝ)`:
`M_i(μ) = sup {q ∈ ℚ_{>0} | μ {(t, w) | 0 < t ∧ q ≤ d * w_i / t} ≠ 0}`. -/
def spectralMax (d : ℕ) (i : Fin d) (μ : Measure (ℝ × (Fin d → ℝ))) : ℝ :=
  sSup {q : ℝ | ∃ r : ℚ, (q : ℝ) = r ∧ 0 < r ∧
    μ {(t, w) | 0 < t ∧ (r : ℝ) ≤ (d : ℝ) * w i / t} ≠ 0}

/-- Definitional unfolding of `spectralMax`. -/
theorem spectralMax_def (d : ℕ) (i : Fin d) (μ : Measure (ℝ × (Fin d → ℝ))) :
    spectralMax d i μ = sSup {q : ℝ | ∃ r : ℚ, (q : ℝ) = r ∧ 0 < r ∧
      μ {(t, w) | 0 < t ∧ (r : ℝ) ≤ (d : ℝ) * w i / t} ≠ 0} := (rfl)

/-- `spectralMax d i μ` is always nonnegative. -/
theorem spectralMax_nonneg (d : ℕ) (i : Fin d) (μ : Measure (ℝ × (Fin d → ℝ))) :
    0 ≤ spectralMax d i μ :=
  Real.sSup_nonneg (by rintro q ⟨r, rfl, hr, _⟩; exact_mod_cast hr.le)

/-- Measurability of `μ ↦ spectralMax d i μ` with respect to the Giry σ-algebra on
`Measure (ℝ × (Fin d → ℝ))`. -/
@[fun_prop]
theorem measurable_spectralMax (d : ℕ) (i : Fin d) : Measurable (spectralMax d i) := by
  let S (μ : Measure (ℝ × (Fin d → ℝ))) : Set ℝ :=
    {q : ℝ | ∃ r : ℚ, (q : ℝ) = r ∧ 0 < r ∧
      μ {(t, w) | 0 < t ∧ (r : ℝ) ≤ (d : ℝ) * w i / t} ≠ 0}
  let g (r : {r : ℚ // 0 < r}) (μ : Measure (ℝ × (Fin d → ℝ))) : ℝ :=
    if μ {(t, w) | 0 < t ∧ (r.1 : ℝ) ≤ (d : ℝ) * w i / t} ≠ 0 then (r.1 : ℝ) else 0
  have hg_meas (r : {r : ℚ // 0 < r}) : Measurable (g r) := Measurable.ite (measurableSet_eq_fun
    (Measure.measurable_coe (measurableSet_spectralGe d i (r.1 : ℝ))) measurable_const).compl
    measurable_const measurable_const
  let U : Set (Measure (ℝ × (Fin d → ℝ))) := {μ | BddAbove (S μ)}
  have hU_eq : U = ⋃ N : ℕ, ⋂ r : {r : ℚ // 0 < r}, {μ | g r μ ≤ (N : ℝ)} := by
    ext μ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, U]; constructor
    · rintro ⟨u, hu⟩; obtain ⟨N, hN⟩ := exists_nat_ge u; refine ⟨N, fun r ↦ ?_⟩
      by_cases hne : μ {(t, w) | 0 < t ∧ (r.1 : ℝ) ≤ (d : ℝ) * w i / t} ≠ 0
      · dsimp only [g]; rw [ite_eq_left hne]; exact (hu ⟨r.1, rfl, r.2, hne⟩).trans hN
      · dsimp only [g]; rw [ite_eq_right hne]; exact Nat.cast_nonneg N
    · rintro ⟨N, hN⟩; refine ⟨(N : ℝ), ?_⟩; rintro q ⟨r, hqr, hr, hne⟩; subst hqr
      have hrN := hN ⟨r, hr⟩; dsimp only [g] at hrN; rwa [ite_eq_left hne] at hrN
  have hU_meas : MeasurableSet U := hU_eq ▸ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun r ↦ measurableSet_le (hg_meas r) measurable_const
  refine measurable_of_Iic fun x ↦ ?_
  by_cases hx : x < 0
  · have hempty : spectralMax d i ⁻¹' Set.Iic x = ∅ := by
      ext μ; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact hx.trans_le (spectralMax_nonneg d i μ)
    exact hempty ▸ MeasurableSet.empty
  · push Not at hx
    have hpre : spectralMax d i ⁻¹' Set.Iic x =
        Uᶜ ∪ (U ∩ ⋂ r : {r : ℚ // 0 < r}, {μ | g r μ ≤ x}) := by
      ext μ; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_compl_iff,
        Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, U]
      by_cases hbdd : BddAbove (S μ)
      · simp only [hbdd, not_true_eq_false, true_and, false_or]; rw [spectralMax_def]; constructor
        · intro h r; by_cases hμ : μ {(t, w) | 0 < t ∧ (r.1 : ℝ) ≤ (d : ℝ) * w i / t} ≠ 0
          · dsimp only [g]; rw [ite_eq_left hμ]; exact (le_csSup hbdd ⟨r.1, rfl, r.2, hμ⟩).trans h
          · dsimp only [g]; rw [ite_eq_right hμ]; exact hx
        · refine fun h ↦ Real.sSup_le (fun q ⟨r, hqr, hr, hμ⟩ ↦ ?_) hx; subst hqr
          have hrx := h ⟨r, hr⟩; dsimp only [g] at hrx; rwa [ite_eq_left hμ] at hrx
      · simp only [hbdd, not_false_eq_true, false_and, or_false, iff_true]
        change sSup (S μ) ≤ x; rwa [Real.sSup_of_not_bddAbove hbdd]
    exact hpre ▸ hU_meas.compl.union
      (hU_meas.inter (MeasurableSet.iInter fun r ↦ measurableSet_le (hg_meas r) measurable_const))

private lemma measurable_spectralMax_pi (d : ℕ) :
    Measurable (fun μ (i : Fin d) ↦ spectralMax d i μ) :=
  measurable_pi_iff.mpr fun i ↦ measurable_spectralMax d i

/-- Under `(spectralIntensity H).poissonLaw`, the spectral-maximum threshold set is almost surely
nonempty for every coordinate `i`. -/
theorem ae_nonempty_spectralMaxSet {d : ℕ} [NeZero d] (H : AngularMeasure d) (i : Fin d) :
    ∀ᵐ μ ∂(spectralIntensity H).poissonLaw,
      {q : ℝ | ∃ r : ℚ, (q : ℝ) = r ∧ 0 < r ∧
        μ {(t, w) | 0 < t ∧ (r : ℝ) ≤ (d : ℝ) * w i / t} ≠ 0}.Nonempty := by
  have hprm := isPoissonRandomMeasure_poissonLaw (spectralIntensity H)
  filter_upwards [hprm.ae_eq_top (measurableSet_spectralPos d i)
    (spectralIntensity_pos_eq_top H i)] with μ hμ
  have hne : μ {(t, w) : ℝ × (Fin d → ℝ) | 0 < t ∧ 0 < w i} ≠ 0 := fun h0 ↦ by
    change (id μ) _ = ∞ at hμ; rw [id_eq, h0] at hμ; exact ENNReal.zero_ne_top hμ
  have hunion : {(t, w) : ℝ × (Fin d → ℝ) | 0 < t ∧ 0 < w i} = ⋃ n : ℕ,
      {(t, w) : ℝ × (Fin d → ℝ) | 0 < t ∧ ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) ≤ (d : ℝ) * w i / t} := by
    ext ⟨t, w⟩; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Rat.cast_div, Rat.cast_one,
      Rat.cast_add, Rat.cast_natCast]
    refine ⟨fun ⟨ht, hw⟩ ↦ ?_, fun ⟨n, ht, hle⟩ ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt
        (div_pos (mul_pos (Nat.cast_pos.mpr (NeZero.pos d)) hw) ht)
      exact ⟨n, ht, hn.le⟩
    · have hmul : 0 < (d : ℝ) * w i := by
        have := (lt_div_iff₀ ht).mp (lt_of_lt_of_le (by positivity) hle); linarith
      exact ⟨ht, pos_of_mul_pos_right hmul (Nat.cast_nonneg d)⟩
  by_contra hempty
  refine hne (hunion ▸ measure_iUnion_null fun n ↦ by_contra fun hnz ↦
    hempty ⟨_, 1 / ((n : ℚ) + 1), rfl, by positivity, hnz⟩)

/-- Under `(spectralIntensity H).poissonLaw`, the spectral-maximum threshold set is almost surely
bounded above for every coordinate `i`. -/
theorem ae_bddAbove_spectralMaxSet {d : ℕ} [NeZero d] (H : AngularMeasure d) (i : Fin d) :
    ∀ᵐ μ ∂(spectralIntensity H).poissonLaw,
      BddAbove {q : ℝ | ∃ r : ℚ, (q : ℝ) = r ∧ 0 < r ∧
        μ {(t, w) | 0 < t ∧ (r : ℝ) ≤ (d : ℝ) * w i / t} ≠ 0} := by
  let P := (spectralIntensity H).poissonLaw
  have hprm := isPoissonRandomMeasure_poissonLaw (spectralIntensity H)
  let F (n : ℕ) : Set (Measure (ℝ × (Fin d → ℝ))) :=
    {μ | μ {(t, w) | 0 < t ∧ ((n : ℝ) + 1) ≤ (d : ℝ) * w i / t} = 0}
  have hF_mono : Monotone F := fun m n hmn μ hμ ↦ measure_mono_null (by
    rintro ⟨t, w⟩ ⟨ht, hle⟩
    exact ⟨ht, (by exact_mod_cast Nat.add_le_add_right hmn 1 :
      (m : ℝ) + 1 ≤ (n : ℝ) + 1).trans hle⟩) hμ
  have hP_F (n : ℕ) : P (F n) = (ENNReal.expNeg (ENNReal.ofReal ((n : ℝ) + 1)⁻¹) : ℝ≥0∞) := by
    have hv := hprm.voidProb_eq (measurableSet_spectralGe d i ((n : ℝ) + 1))
    rw [Measure.voidProb_def, spectralIntensity_ge_eq H i (by positivity)] at hv; exact hv
  have hlim : Tendsto (fun n : ℕ ↦ P (F n)) atTop (𝓝 (1 : ℝ≥0∞)) := by
    simp_rw [hP_F]
    have hofReal : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [Function.comp_def] using
      (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp hofReal
  have hae_union : ∀ᵐ μ ∂P, μ ∈ ⋃ n : ℕ, F n := by
    rw [ae_iff]; change P (⋃ n : ℕ, F n)ᶜ = 0
    have hFm (n : ℕ) : MeasurableSet (F n) := measurableSet_eq_fun
      (Measure.measurable_coe (measurableSet_spectralGe d i ((n : ℝ) + 1))) measurable_const
    rw [measure_compl (MeasurableSet.iUnion hFm) (measure_ne_top P _),
      tendsto_nhds_unique (tendsto_measure_iUnion_atTop hF_mono) hlim, measure_univ, tsub_self]
  filter_upwards [hae_union] with μ hμ; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hμ
  refine ⟨(n : ℝ) + 1, fun q ⟨r, hqr, _, hne⟩ ↦ ?_⟩; subst hqr
  by_contra hlt; push Not at hlt
  exact hne (measure_mono_null (by rintro ⟨t, w⟩ ⟨ht, hle⟩; exact ⟨ht, hlt.le.trans hle⟩) hn)

/-- The canonical `d`-dimensional **multivariate extreme-value (MEV) probability measure**
associated with angular measure `H`, defined as the pushforward of
`(spectralIntensity H).poissonLaw` under `μ ↦ fun i ↦ spectralMax d i μ`. -/
def mevMeasure {d : ℕ} (H : AngularMeasure d) : Measure (Fin d → ℝ) :=
  (spectralIntensity H).poissonLaw.map (fun μ i ↦ spectralMax d i μ)

/-- Definitional unfolding of `mevMeasure`. -/
theorem mevMeasure_def {d : ℕ} (H : AngularMeasure d) :
    mevMeasure H = (spectralIntensity H).poissonLaw.map (fun μ i ↦ spectralMax d i μ) := (rfl)

/-- `mevMeasure H` is a Borel probability measure on `Fin d → ℝ`. -/
theorem isProbabilityMeasure_mevMeasure {d : ℕ} (H : AngularMeasure d) :
    IsProbabilityMeasure (mevMeasure H) := by rw [mevMeasure_def]; infer_instance

/-- Typeclass instance witnessing that `mevMeasure H` is a probability measure. -/
instance instIsProbabilityMeasureMevMeasure {d : ℕ} (H : AngularMeasure d) :
    IsProbabilityMeasure (mevMeasure H) := isProbabilityMeasure_mevMeasure H

/-- Every coordinate under `mevMeasure H` is almost surely strictly positive. -/
theorem ae_pos_mevMeasure {d : ℕ} [NeZero d] (H : AngularMeasure d) :
    ∀ᵐ z ∂mevMeasure H, ∀ i : Fin d, 0 < z i := by
  have hset : MeasurableSet {z : Fin d → ℝ | ∀ i : Fin d, 0 < z i} :=
    (show {z : Fin d → ℝ | ∀ i, 0 < z i} = ⋂ i, {z | 0 < z i} from Set.ext fun _ ↦ by simp) ▸
      MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)
  rw [mevMeasure_def]; refine (ae_map_iff (measurable_spectralMax_pi d).aemeasurable hset).mpr ?_
  filter_upwards [ae_all_iff.mpr (ae_nonempty_spectralMaxSet H),
    ae_all_iff.mpr (ae_bddAbove_spectralMaxSet H)] with μ hne hbdd i
  obtain ⟨q, r, rfl, hr, hμ⟩ := hne i
  exact ((Rat.cast_pos.mpr hr) : (0 : ℝ) < r).trans_le (le_csSup (hbdd i) ⟨r, rfl, hr, hμ⟩)

/-- Exact joint cumulative distribution function of `mevMeasure H` for every `x : Fin d → ℝ`:
`(mevMeasure H).real {z | ∀ i, z i ≤ x i} = mevJointCdf H x`. -/
theorem measureReal_mevMeasure_sublevel {d : ℕ} [NeZero d] (H : AngularMeasure d)
    (x : Fin d → ℝ) :
    (mevMeasure H).real {z : Fin d → ℝ | ∀ i : Fin d, z i ≤ x i} = mevJointCdf H x := by
  by_cases hx : ∀ i : Fin d, 0 < x i
  · rw [mevJointCdf_of_pos H hx]
    have hsub_meas : MeasurableSet {z : Fin d → ℝ | ∀ i : Fin d, z i ≤ x i} :=
      (show {z : Fin d → ℝ | ∀ i, z i ≤ x i} = ⋂ i, {z | z i ≤ x i} from Set.ext fun _ ↦
        by simp) ▸ MeasurableSet.iInter fun i ↦
          measurableSet_le (measurable_pi_apply i) measurable_const
    rw [mevMeasure_def, map_measureReal_apply (measurable_spectralMax_pi d) hsub_meas]
    let E : Set (ℝ × (Fin d → ℝ)) := {(t, w) | 0 < t ∧ ∃ i : Fin d, x i < (d : ℝ) * w i / t}
    have hE_union : E = ⋃ i : Fin d, ⋃ r : {r : ℚ // x i < (r : ℝ)},
        {(t, w) | 0 < t ∧ (r.1 : ℝ) ≤ (d : ℝ) * w i / t} := by
      ext ⟨t, w⟩; simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
      refine ⟨fun ⟨ht, i, hi⟩ ↦ ?_, fun ⟨i, r, hr, ht, hle⟩ ↦ ⟨ht, i, hr.trans_le hle⟩⟩
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hi; exact ⟨i, r, hr1, ht, hr2.le⟩
    have hae_eq : (fun μ i ↦ spectralMax d i μ) ⁻¹' {z : Fin d → ℝ | ∀ i, z i ≤ x i} =ᵐ[
        (spectralIntensity H).poissonLaw] {μ | μ E = 0} := by
      filter_upwards [ae_all_iff.mpr (ae_nonempty_spectralMaxSet H),
        ae_all_iff.mpr (ae_bddAbove_spectralMaxSet H)] with μ hne hbdd
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      have hiff_i (i : Fin d) : spectralMax d i μ ≤ x i ↔ ∀ r : {r : ℚ // x i < (r : ℝ)},
          μ {(t, w) | 0 < t ∧ (r.1 : ℝ) ≤ (d : ℝ) * w i / t} = 0 := by
        rw [spectralMax_def, csSup_le_iff (hbdd i) (hne i)]; constructor
        · rintro h ⟨r, hr⟩; by_contra hnz
          linarith [h (r : ℝ) ⟨r, rfl, (by exact_mod_cast (hx i).trans hr), hnz⟩]
        · rintro h q ⟨r, hqr, _, hnz⟩; subst hqr; by_contra hlt; push Not at hlt
          exact hnz (h ⟨r, hlt⟩)
      have hE_zero : μ E = 0 ↔ ∀ i : Fin d, ∀ r : {r : ℚ // x i < (r : ℝ)},
          μ {(t, w) | 0 < t ∧ (r.1 : ℝ) ≤ (d : ℝ) * w i / t} = 0 := by
        rw [hE_union, measure_iUnion_null_iff]; exact forall_congr' fun i ↦ measure_iUnion_null_iff
      rw [hE_zero]; exact forall_congr' hiff_i
    rw [measureReal_congr hae_eq, measureReal_def]
    have hv := (isPoissonRandomMeasure_poissonLaw (spectralIntensity H)).voidProb_eq
      (measurableSet_spectralUnionGt d x)
    rw [Measure.voidProb_def, spectralIntensity_union_gt_eq H hx] at hv
    rw [show (spectralIntensity H).poissonLaw {μ | μ E = 0} = _ from hv]
    have hexp_nn : 0 ≤ exponentMeasure H x := exponentMeasure_nonneg H fun i ↦ (hx i).le
    rw [ENNReal.ofReal_eq_coe_nnreal hexp_nn, ENNReal.expNeg_coe, ENNReal.coe_toReal,
      Real.coe_toNNReal _ (Real.exp_nonneg _)]; simp
  · rw [mevJointCdf_of_not_pos H hx, measureReal_eq_zero_iff]
    push Not at hx; obtain ⟨i₀, hi₀⟩ := hx
    refine measure_mono_null (t := {z : Fin d → ℝ | z i₀ ≤ 0}) (fun z hz ↦ (hz i₀).trans hi₀) ?_
    simpa [ae_iff] using ((ae_pos_mevMeasure H).mono fun _ hz ↦ not_le.mpr (hz i₀) :
      ∀ᵐ z ∂mevMeasure H, ¬ z i₀ ≤ 0)

/-- Every one-dimensional marginal `(mevMeasure H).map (· i)` equals the canonical unit Fréchet
measure `frechetMeasure 1`. -/
theorem map_eval_mevMeasure_eq_frechetMeasure {d : ℕ} [NeZero d] (H : AngularMeasure d)
    (i : Fin d) : (mevMeasure H).map (· i) = frechetMeasure 1 := by
  have : IsProbabilityMeasure (frechetMeasure 1) := isProbabilityMeasure_frechetMeasure one_pos
  refine Measure.eq_of_cdf _ _ ?_; ext x
  rw [cdf_eq_real, map_measureReal_apply (measurable_pi_apply i) measurableSet_Iic,
    cdf_frechetMeasure_one]
  change (mevMeasure H).real {z : Fin d → ℝ | z i ≤ x} = _
  by_cases hx : 0 < x
  · rw [ite_eq_left hx]
    let u : ℕ → Fin d → ℝ := fun n ↦ Function.update (fun _ ↦ (n : ℝ) + 1) i x
    let E : ℕ → Set (Fin d → ℝ) := fun n ↦ {z | ∀ j : Fin d, z j ≤ u n j}
    have hE_mono : Monotone E := fun m n hmn z hz j ↦ (hz j).trans (by
      by_cases hij : j = i
      · subst hij; simp [u]
      · simp only [u, Function.update_of_ne hij]; exact_mod_cast Nat.add_le_add_right hmn 1)
    have hE_union : ⋃ n : ℕ, E n = {z : Fin d → ℝ | z i ≤ x} := by
      ext z; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, E]
      refine ⟨fun ⟨n, hn⟩ ↦ by simpa [u] using hn i, fun hzi ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_ge (∑ j : Fin d, max (z j) 0)
      refine ⟨N, fun j ↦ ?_⟩
      by_cases hij : j = i
      · subst hij; simpa [u] using hzi
      · simp only [u, Function.update_of_ne hij]
        exact ((le_max_left (z j) 0).trans ((Finset.single_le_sum
          (fun k _ ↦ le_max_right (z k) 0) (Finset.mem_univ j)).trans hN)).trans (by linarith)
    have htend1 : Tendsto (fun n : ℕ ↦ (mevMeasure H).real (E n)) atTop
        (𝓝 ((mevMeasure H).real {z : Fin d → ℝ | z i ≤ x})) := by
      simpa only [Function.comp_def, hE_union, measureReal_def] using
        (ENNReal.tendsto_toReal (measure_ne_top (mevMeasure H) _)).comp
          (tendsto_measure_iUnion_atTop hE_mono)
    have htend2 : Tendsto (fun n : ℕ ↦ (mevMeasure H).real (E n)) atTop
        (𝓝 (Real.exp (-x⁻¹))) := by
      have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
      have hm := tendsto_mevJointCdf_marginal H i x
        (Eventually.of_forall fun n : ℕ ↦ Function.update_self i x (fun _ ↦ (n : ℝ) + 1))
        fun j hij ↦ hadd.congr fun n ↦ by simp [hij]
      rw [cdf_frechetMeasure_one, ite_eq_left hx] at hm
      simpa only [E, u, measureReal_mevMeasure_sublevel] using hm
    exact tendsto_nhds_unique htend1 htend2
  · rw [ite_eq_right hx, measureReal_eq_zero_iff]
    simpa [ae_iff] using ((ae_pos_mevMeasure H).mono fun _ hz ↦
      not_le.mpr ((not_lt.mp hx).trans_lt (hz i)) : ∀ᵐ z ∂mevMeasure H, ¬ z i ≤ x)

end ProbabilityTheory
