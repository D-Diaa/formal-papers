module

public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.MeasureTheory.OptimalTransport.MomentConvergence
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Constrained Quantizers, Quantization Error, and Optimal Codebooks

Foundational definitions and structural properties for constrained $r$-th quantization of finite
measures on pseudometric and metric spaces, reusing `TauCeti.HasFiniteMoment`,
`MeasureTheory.integrable_dist_rpow_of_hasFiniteMoment`, `Metric.voronoiCell`, and
`Metric.openVoronoiCell`:

1. **Quantization distortion (`PaperLib.InformationTheory.constrainedDistortion`)**: the $r$-th
   distortion error $V_r(P; \gamma) = \int \mathrm{dist}(x, \gamma)^r \, dP(x)$ for a finite
   codebook $\gamma \subseteq X$, together with nonnegativity, singleton/empty/zero-exponent
   evaluations, measure scaling and additivity, antitonicity in $\gamma$, moment-based
   integrability, and isometric invariance.
2. **Constrained quantization error (`PaperLib.InformationTheory.constrainedQuantizationError`)**:
   the $n$-point $r$-th constrained quantization error
   $V_{n,r}(P; S) = \inf \{ V_r(P; \gamma) :
     \emptyset \neq \gamma \subseteq S,\; |\gamma| \le n \}$,
   with nonnegativity, comparison bounds, antitonicity in $n$ and $S$, single-point
   specialization, and isometric invariance.
3. **Constrained optimal codebooks (`PaperLib.InformationTheory.IsConstrainedOptimalSet`,
   `PaperLib.InformationTheory.constrainedOptimalSets`)**: characterization of optimal $n$-point
   codebooks constrained to $S$, cardinality monotonicity, attainment characterization, and
   existence when $S$ is finite and nonempty.
4. **Moment transfer and Voronoi decomposition**: equivalence between
   `TauCeti.HasFiniteMoment (ENNReal.ofReal r) P`, basepoint-independent integrability of
   $x \mapsto \mathrm{dist}(x, a)^r$, and codebook distance integrability; existence of measurable
   Voronoi partitions; Voronoi cell distortion splitting; and strict distortion improvement when
   inserting a site whose open Voronoi cell has positive $P$-measure, yielding full-cardinality
   optimality when fewer than $n$ sites leave positive mass outside.
5. **Non-vacuity and benchmark witnesses on $\mathbb{R}$**: explicit unconstrained and constrained
   quantizer evaluations for a two-point symmetric probability measure and for the uniform law on
   $[0, 1]$, including positive and negative optimality witnesses.

## Main declarations

- `PaperLib.InformationTheory.constrainedDistortion`,
  `PaperLib.InformationTheory.constrainedDistortion_def`,
  `PaperLib.InformationTheory.constrainedDistortion_nonneg`,
  `PaperLib.InformationTheory.constrainedDistortion_singleton`,
  `PaperLib.InformationTheory.constrainedDistortion_antitone_finset`,
  `PaperLib.InformationTheory.integrable_infDist_rpow`,
  `PaperLib.InformationTheory.constrainedDistortion_map_isometryEquiv`.
- `PaperLib.InformationTheory.constrainedQuantizationError`,
  `PaperLib.InformationTheory.constrainedQuantizationError_def`,
  `PaperLib.InformationTheory.constrainedQuantizationError_nonneg`,
  `PaperLib.InformationTheory.constrainedQuantizationError_le`,
  `PaperLib.InformationTheory.le_constrainedQuantizationError`,
  `PaperLib.InformationTheory.constrainedQuantizationError_antitone_nat`,
  `PaperLib.InformationTheory.constrainedQuantizationError_antitone_set`,
  `PaperLib.InformationTheory.constrainedQuantizationError_one`.
- `PaperLib.InformationTheory.IsConstrainedOptimalSet`,
  `PaperLib.InformationTheory.constrainedOptimalSets`,
  `PaperLib.InformationTheory.isConstrainedOptimalSet_iff_le`,
  `PaperLib.InformationTheory.IsConstrainedOptimalSet.mono_card`,
  `PaperLib.InformationTheory.IsConstrainedOptimalSet.exists_isOptimal`,
  `PaperLib.InformationTheory.exists_isConstrainedOptimalSet_of_finite`.
- `PaperLib.InformationTheory.hasFiniteMoment_iff_exists_integrable_dist_rpow`,
  `PaperLib.InformationTheory.hasFiniteMoment_iff_forall_integrable_dist_rpow`,
  `PaperLib.InformationTheory.integrable_dist_rpow_iff`,
  `PaperLib.InformationTheory.integrable_infDist_rpow_iff_hasFiniteMoment`.
- `PaperLib.InformationTheory.exists_measurable_voronoiPartition`,
  `PaperLib.InformationTheory.constrainedDistortion_eq_sum_setIntegral_of_voronoiPartition`,
  `PaperLib.InformationTheory.constrainedDistortion_ge_sum_openVoronoiCell`,
  `PaperLib.InformationTheory.constrainedDistortion_le_sum_voronoiCell`,
  `PaperLib.InformationTheory.constrainedDistortion_eq_sum_voronoiCell_of_boundary_null`,
  `PaperLib.InformationTheory.constrainedDistortion_lt_of_openVoronoiCell_pos`,
  `PaperLib.InformationTheory.IsConstrainedOptimalSet.card_eq_of_exists_openVoronoiCell_pos`,
  `PaperLib.InformationTheory.IsConstrainedOptimalSet.card_eq_of_isOpenPosMeasure`.
- `PaperLib.InformationTheory.twoPointSymmMeasure`,
  `PaperLib.InformationTheory.unitIntervalUniformMeasure`,
  `PaperLib.InformationTheory.isConstrainedOptimalSet_twoPointSymmMeasure_univ`,
  `PaperLib.InformationTheory.isConstrainedOptimalSet_twoPointSymmMeasure_ici`,
  `PaperLib.InformationTheory.isConstrainedOptimalSet_unitIntervalUniformMeasure_univ`,
  `PaperLib.InformationTheory.isConstrainedOptimalSet_unitIntervalUniformMeasure_ici`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

noncomputable section

namespace PaperLib.InformationTheory

/-! ### Auxiliary Metric Distance Lemmas -/

section MetricAux

private theorem rpow_add_le_two_rpow_mul {u v r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r) :
    (u + v) ^ r ≤ 2 ^ r * (u ^ r + v ^ r) := by
  have huv : u + v ≤ 2 * max u v := by linarith [le_max_left u v, le_max_right u v]
  have hpow : (u + v) ^ r ≤ (2 * max u v) ^ r := Real.rpow_le_rpow (add_nonneg hu hv) huv hr
  rw [Real.mul_rpow zero_le_two (le_max_of_le_left hu)] at hpow
  refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two r))
  rcases le_total u v with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (Real.rpow_nonneg hu r)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (Real.rpow_nonneg hv r)

variable {X : Type*} [PseudoMetricSpace X]

/-- For a nonempty finite set `γ`, the infimal distance `Metric.infDist x (γ : Set X)` equals
the finite minimum `γ.inf' hγ (fun a ↦ dist x a)`. -/
theorem infDist_coe_finset_eq_inf' (x : X) {γ : Finset X} (hγ : γ.Nonempty) :
    Metric.infDist x (γ : Set X) = γ.inf' hγ (fun a ↦ dist x a) := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' hγ _ fun a ha ↦ ?_
    exact Metric.infDist_le_dist_of_mem (Finset.mem_coe.2 ha)
  · refine (Metric.le_infDist hγ).2 fun a ha ↦ ?_
    exact Finset.inf'_le (fun b ↦ dist x b) (Finset.mem_coe.1 ha)

/-- For a nonempty finite set `γ` and any point `b`, inserting `b` turns the infimal distance into
`min (dist x b) (Metric.infDist x (γ : Set X))`. -/
theorem infDist_coe_insert_eq_min [DecidableEq X] (x b : X) {γ : Finset X} (hγ : γ.Nonempty) :
    Metric.infDist x ((insert b γ : Finset X) : Set X) =
      min (dist x b) (Metric.infDist x (γ : Set X)) := by
  rw [infDist_coe_finset_eq_inf' x (Finset.insert_nonempty b γ),
    infDist_coe_finset_eq_inf' x hγ, Finset.inf'_insert]

/-- On the open Voronoi cell of a newly added point `b ∉ γ`, `dist x b` is strictly smaller than
`Metric.infDist x (γ : Set X)`. -/
theorem dist_lt_infDist_of_mem_openVoronoiCell [DecidableEq X] {γ : Finset X} (hγ : γ.Nonempty)
    {b x : X} (hb : b ∉ γ)
    (hx : x ∈ Metric.openVoronoiCell ((insert b γ : Finset X) : Set X) b) :
    dist x b < Metric.infDist x (γ : Set X) := by
  obtain ⟨a, ha, hdist⟩ := γ.finite_toSet.isCompact.exists_infDist_eq_dist hγ x
  have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
  rw [hdist]
  exact Metric.mem_openVoronoiCell_iff.1 hx a
    (Finset.mem_coe.2 (Finset.mem_insert_of_mem ha)) hab

end MetricAux

/-! ### Constrained Distortion -/

section Distortion

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The `r`-th quantization distortion `V_r(P; γ) = ∫ x, infDist x γ ^ r ∂P` of a finite codebook
`γ : Finset X` with respect to a measure `P`. -/
def constrainedDistortion (r : ℝ) (P : Measure X) (γ : Finset X) : ℝ :=
  ∫ x, Metric.infDist x (γ : Set X) ^ r ∂P

/-- Definitional unfolding of `PaperLib.InformationTheory.constrainedDistortion`. -/
theorem constrainedDistortion_def (r : ℝ) (P : Measure X) (γ : Finset X) :
    constrainedDistortion r P γ = ∫ x, Metric.infDist x (γ : Set X) ^ r ∂P := by rfl

/-- Quantization distortion is always nonnegative. -/
theorem constrainedDistortion_nonneg (r : ℝ) (P : Measure X) (γ : Finset X) :
    0 ≤ constrainedDistortion r P γ :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg r

/-- Quantization distortion of a singleton codebook `{a}` is the `r`-th moment about `a`. -/
@[simp, grind =]
theorem constrainedDistortion_singleton (r : ℝ) (P : Measure X) (a : X) :
    constrainedDistortion r P {a} = ∫ x, dist x a ^ r ∂P := by
  simp only [constrainedDistortion_def, Finset.coe_singleton, Metric.infDist_singleton]

/-- Quantization distortion with respect to the zero measure vanishes. -/
@[simp, grind =]
theorem constrainedDistortion_zero_measure (r : ℝ) (γ : Finset X) :
    constrainedDistortion r (0 : Measure X) γ = 0 := by
  simp [constrainedDistortion_def]

/-- For nonzero exponent `r ≠ 0`, the empty codebook has zero distortion. -/
theorem constrainedDistortion_empty {r : ℝ} (hr : r ≠ 0) (P : Measure X) :
    constrainedDistortion r P ∅ = 0 := by
  simp [constrainedDistortion_def, Real.zero_rpow hr]

/-- At exponent `0`, quantization distortion equals the total real mass `P.real Set.univ`. -/
theorem constrainedDistortion_zero_exp (P : Measure X) (γ : Finset X) :
    constrainedDistortion 0 P γ = P.real Set.univ := by
  simp [constrainedDistortion_def]

/-- Scaling the measure by `c : ℝ≥0∞` scales quantization distortion by `c.toReal`. -/
theorem constrainedDistortion_smul_measure (r : ℝ) (c : ℝ≥0∞) (P : Measure X) (γ : Finset X) :
    constrainedDistortion r (c • P) γ = c.toReal * constrainedDistortion r P γ := by
  simp [constrainedDistortion_def, integral_smul_measure, smul_eq_mul]

/-- Quantization distortion is additive in the measure under integrability on both summands. -/
theorem constrainedDistortion_add_measure {r : ℝ} {P₁ P₂ : Measure X} {γ : Finset X}
    (h₁ : Integrable (fun x ↦ Metric.infDist x (γ : Set X) ^ r) P₁)
    (h₂ : Integrable (fun x ↦ Metric.infDist x (γ : Set X) ^ r) P₂) :
    constrainedDistortion r (P₁ + P₂) γ =
      constrainedDistortion r P₁ γ + constrainedDistortion r P₂ γ :=
  integral_add_measure h₁ h₂

/-- Enlarging a nonempty finite codebook decreases quantization distortion for `0 ≤ r` when both
integrands are integrable. -/
theorem constrainedDistortion_mono_subset_of_integrable {r : ℝ} (hr : 0 ≤ r) {P : Measure X}
    {γ₁ γ₂ : Finset X} (hγ₁ : γ₁.Nonempty) (hsub : γ₁ ⊆ γ₂)
    (h₁ : Integrable (fun x ↦ Metric.infDist x (γ₁ : Set X) ^ r) P)
    (h₂ : Integrable (fun x ↦ Metric.infDist x (γ₂ : Set X) ^ r) P) :
    constrainedDistortion r P γ₂ ≤ constrainedDistortion r P γ₁ := by
  refine integral_mono h₂ h₁ fun x ↦ ?_
  exact Real.rpow_le_rpow Metric.infDist_nonneg
    (Metric.infDist_le_infDist_of_subset (Finset.coe_subset.2 hsub) hγ₁) hr

section OpensMeasurable

variable [OpensMeasurableSpace X]

/-- The map `x ↦ Metric.infDist x (γ : Set X) ^ r` is Borel-measurable. -/
theorem measurable_infDist_rpow (r : ℝ) (γ : Finset X) :
    Measurable fun x : X ↦ Metric.infDist x (γ : Set X) ^ r :=
  (Metric.continuous_infDist_pt (γ : Set X)).measurable.pow_const r

/-- If a finite measure `P` has finite `r`-moment (`0 ≤ r`), then `x ↦ Metric.infDist x γ ^ r`
is Bochner integrable against `P` for every finite codebook `γ`. -/
theorem integrable_infDist_rpow {r : ℝ} (hr : 0 ≤ r) {P : Measure X} [IsFiniteMeasure P]
    (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P) (γ : Finset X) :
    Integrable (fun x ↦ Metric.infDist x (γ : Set X) ^ r) P := by
  rcases γ.eq_empty_or_nonempty with rfl | hγ
  · simp [Finset.coe_empty, Metric.infDist_empty]
  obtain ⟨a, ha⟩ := hγ
  have hint : Integrable (fun x ↦ dist x a ^ r) P :=
    integrable_dist_rpow_of_hasFiniteMoment hP hr (ENNReal.toReal_ofReal hr).ge a
  refine hint.mono' (measurable_infDist_rpow r γ).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have hle : Metric.infDist x (γ : Set X) ^ r ≤ dist x a ^ r :=
    Real.rpow_le_rpow Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem (Finset.mem_coe.2 ha))
      hr
  rw [Real.norm_of_nonneg (Real.rpow_nonneg Metric.infDist_nonneg r)]
  exact hle

/-- Enlarging a nonempty finite codebook decreases quantization distortion for `0 ≤ r` whenever the
smaller codebook has integrable distortion. -/
theorem constrainedDistortion_antitone_finset {r : ℝ} (hr : 0 ≤ r) {P : Measure X}
    {γ₁ γ₂ : Finset X} (hγ₁ : γ₁.Nonempty) (hsub : γ₁ ⊆ γ₂)
    (h₁ : Integrable (fun x ↦ Metric.infDist x (γ₁ : Set X) ^ r) P) :
    constrainedDistortion r P γ₂ ≤ constrainedDistortion r P γ₁ := by
  have h₂ : Integrable (fun x ↦ Metric.infDist x (γ₂ : Set X) ^ r) P := by
    refine h₁.mono' (measurable_infDist_rpow r γ₂).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg Metric.infDist_nonneg r)]
    exact Real.rpow_le_rpow Metric.infDist_nonneg
      (Metric.infDist_le_infDist_of_subset (Finset.coe_subset.2 hsub) hγ₁) hr
  exact constrainedDistortion_mono_subset_of_integrable hr hγ₁ hsub h₁ h₂

/-- Under finite `r`-moment (`0 ≤ r`), enlarging a nonempty finite codebook decreases distortion. -/
theorem constrainedDistortion_mono_subset {r : ℝ} (hr : 0 ≤ r) {P : Measure X} [IsFiniteMeasure P]
    (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P) {γ₁ γ₂ : Finset X} (hγ₁ : γ₁.Nonempty)
    (hsub : γ₁ ⊆ γ₂) :
    constrainedDistortion r P γ₂ ≤ constrainedDistortion r P γ₁ :=
  constrainedDistortion_antitone_finset hr hγ₁ hsub (integrable_infDist_rpow hr hP γ₁)

/-- For `0 ≤ r`, adding sites to `{a}` can only decrease integrable distortion. -/
theorem constrainedDistortion_le_singleton {r : ℝ} (hr : 0 ≤ r) {P : Measure X}
    {γ : Finset X} {a : X} (ha : a ∈ γ) (hint : Integrable (fun x ↦ dist x a ^ r) P) :
    constrainedDistortion r P γ ≤ constrainedDistortion r P {a} := by
  refine constrainedDistortion_antitone_finset hr (Finset.singleton_nonempty a)
    (Finset.singleton_subset_iff.2 ha) ?_
  simpa only [Finset.coe_singleton, Metric.infDist_singleton] using hint

omit [OpensMeasurableSpace X] in
/-- For `0 ≤ r` and nonempty `γ`, integrable real distortion equals the `.toReal` of the extended
Lebesgue integral of `Metric.infEDist x (γ : Set X) ^ r`. -/
theorem constrainedDistortion_eq_toReal_lintegral {r : ℝ} (hr : 0 ≤ r) {P : Measure X}
    {γ : Finset X} (hγ : γ.Nonempty)
    (hint : Integrable (fun x ↦ Metric.infDist x (γ : Set X) ^ r) P) :
    constrainedDistortion r P γ = (∫⁻ x, Metric.infEDist x (γ : Set X) ^ r ∂P).toReal := by
  rw [constrainedDistortion_def, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all P fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg r) hint.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg Metric.infDist_nonneg hr, Metric.infDist,
    ENNReal.ofReal_toReal (Metric.infEDist_ne_top hγ)]

end OpensMeasurable

end Distortion

section DistortionIsometry

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- Isometric equivalences preserve quantization distortion under pushforward of the measure and
image of the finite codebook. -/
theorem constrainedDistortion_map_isometryEquiv [DecidableEq Y] (e : X ≃ᵢ Y) (r : ℝ)
    (P : Measure X) (γ : Finset X) :
    constrainedDistortion r (P.map e) (γ.image e) = constrainedDistortion r P γ := by
  rw [constrainedDistortion_def, constrainedDistortion_def]
  have hasm :
      AEStronglyMeasurable (fun y : Y ↦ Metric.infDist y ((γ.image e : Finset Y) : Set Y) ^ r)
        (P.map e) :=
    (measurable_infDist_rpow r (γ.image e)).aestronglyMeasurable
  rw [integral_map e.continuous.measurable.aemeasurable hasm]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Finset.coe_image, Metric.infDist_image e.isometry]

end DistortionIsometry

/-! ### Constrained Quantization Error -/

section QuantizationError

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The constrained `n`-point `r`-th quantization error
`V_{n,r}(P; S) = inf { V_r(P; γ) : γ nonempty, γ ⊆ S, γ.card ≤ n }`. -/
def constrainedQuantizationError (n : ℕ) (r : ℝ) (P : Measure X) (S : Set X) : ℝ :=
  sInf {v : ℝ | ∃ γ : Finset X, γ.Nonempty ∧ (γ : Set X) ⊆ S ∧ γ.card ≤ n ∧
    v = constrainedDistortion r P γ}

/-- Definitional unfolding of `PaperLib.InformationTheory.constrainedQuantizationError`. -/
theorem constrainedQuantizationError_def (n : ℕ) (r : ℝ) (P : Measure X) (S : Set X) :
    constrainedQuantizationError n r P S =
      sInf {v : ℝ | ∃ γ : Finset X, γ.Nonempty ∧ (γ : Set X) ⊆ S ∧ γ.card ≤ n ∧
        v = constrainedDistortion r P γ} := by rfl

/-- The set of admissible distortions in `constrainedQuantizationError` is bounded below by `0`. -/
theorem constrainedQuantizationError_bddBelow (n : ℕ) (r : ℝ) (P : Measure X) (S : Set X) :
    BddBelow {v : ℝ | ∃ γ : Finset X, γ.Nonempty ∧ (γ : Set X) ⊆ S ∧ γ.card ≤ n ∧
      v = constrainedDistortion r P γ} :=
  ⟨0, fun _ ⟨_, _, _, _, hv⟩ ↦ hv ▸ constrainedDistortion_nonneg r P _⟩

/-- Constrained quantization error is always nonnegative. -/
theorem constrainedQuantizationError_nonneg (n : ℕ) (r : ℝ) (P : Measure X) (S : Set X) :
    0 ≤ constrainedQuantizationError n r P S :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, hv⟩ ↦ hv ▸ constrainedDistortion_nonneg r P _

/-- Any admissible finite codebook `γ ⊆ S` with `1 ≤ γ.card ≤ n` bounds the constrained
quantization error from above. -/
theorem constrainedQuantizationError_le {n : ℕ} {r : ℝ} {P : Measure X} {S : Set X}
    {γ : Finset X} (hγ : γ.Nonempty) (hS : (γ : Set X) ⊆ S) (hcard : γ.card ≤ n) :
    constrainedQuantizationError n r P S ≤ constrainedDistortion r P γ :=
  csInf_le (constrainedQuantizationError_bddBelow n r P S) ⟨γ, hγ, hS, hcard, rfl⟩

/-- Lower-bound criterion for `constrainedQuantizationError` when `0 < n` and `S.Nonempty`. -/
theorem le_constrainedQuantizationError {n : ℕ} (hn : 0 < n) {r : ℝ} {P : Measure X}
    {S : Set X} (hS : S.Nonempty) {c : ℝ}
    (hc : ∀ γ : Finset X, γ.Nonempty → (γ : Set X) ⊆ S → γ.card ≤ n →
      c ≤ constrainedDistortion r P γ) :
    c ≤ constrainedQuantizationError n r P S := by
  obtain ⟨a, ha⟩ := hS
  have hne : {v : ℝ | ∃ γ : Finset X, γ.Nonempty ∧ (γ : Set X) ⊆ S ∧ γ.card ≤ n ∧
      v = constrainedDistortion r P γ}.Nonempty :=
    ⟨constrainedDistortion r P {a}, {a}, Finset.singleton_nonempty a,
      by simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using ha,
      by simpa using Nat.succ_le_of_lt hn, rfl⟩
  exact le_csInf hne fun _ ⟨γ, hγ, hγS, hcard, hv⟩ ↦ hv ▸ hc γ hγ hγS hcard

/-- For `n = 0`, no nonempty finite codebook has cardinality `≤ 0`, so
`constrainedQuantizationError` defaults to `sInf ∅ = 0`. -/
@[simp]
theorem constrainedQuantizationError_zero_left (r : ℝ) (P : Measure X) (S : Set X) :
    constrainedQuantizationError 0 r P S = 0 := by
  have hempty : {v : ℝ | ∃ γ : Finset X, γ.Nonempty ∧ (γ : Set X) ⊆ S ∧ γ.card ≤ 0 ∧
      v = constrainedDistortion r P γ} = ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Nat.le_zero, Finset.card_eq_zero, Set.mem_empty_iff_false,
      iff_false, not_exists, not_and]
    rintro γ hγ _ h0 _
    exact Finset.not_nonempty_empty (h0 ▸ hγ)
  rw [constrainedQuantizationError_def, hempty, Real.sInf_empty]

/-- For an empty constraint set `S = ∅`, no nonempty finite codebook lies in `S`, so
`constrainedQuantizationError` defaults to `sInf ∅ = 0`. -/
@[simp]
theorem constrainedQuantizationError_empty (n : ℕ) (r : ℝ) (P : Measure X) :
    constrainedQuantizationError n r P ∅ = 0 := by
  have hempty : {v : ℝ | ∃ γ : Finset X, γ.Nonempty ∧ (γ : Set X) ⊆ (∅ : Set X) ∧ γ.card ≤ n ∧
      v = constrainedDistortion r P γ} = ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.subset_empty_iff, Finset.coe_eq_empty,
      Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    rintro γ hγ h0 _ _
    exact Finset.not_nonempty_empty (h0 ▸ hγ)
  rw [constrainedQuantizationError_def, hempty, Real.sInf_empty]

/-- Constrained quantization error is antitone in the codebook size bound `n` when `S.Nonempty`
and `1 ≤ m ≤ n`. -/
theorem constrainedQuantizationError_antitone_nat {r : ℝ} {P : Measure X} {S : Set X}
    (hS : S.Nonempty) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    constrainedQuantizationError n r P S ≤ constrainedQuantizationError m r P S :=
  le_constrainedQuantizationError hm hS fun _ hγ hγS hcard ↦
    constrainedQuantizationError_le hγ hγS (hcard.trans hmn)

/-- Constrained quantization error is antitone in the constraint set `S` when `S₁.Nonempty` and
`1 ≤ n`. -/
theorem constrainedQuantizationError_antitone_set {n : ℕ} (hn : 1 ≤ n) {r : ℝ} {P : Measure X}
    {S₁ S₂ : Set X} (hS : S₁.Nonempty) (hsub : S₁ ⊆ S₂) :
    constrainedQuantizationError n r P S₂ ≤ constrainedQuantizationError n r P S₁ :=
  le_constrainedQuantizationError hn hS fun _ hγ hγS _ ↦
    constrainedQuantizationError_le hγ (hγS.trans hsub) (by assumption)

/-- For `n = 1`, constrained quantization error minimizes single-point moments over `a ∈ S`. -/
theorem constrainedQuantizationError_one (r : ℝ) (P : Measure X) (S : Set X) :
    constrainedQuantizationError 1 r P S =
      sInf {v : ℝ | ∃ a ∈ S, v = ∫ x, dist x a ^ r ∂P} := by
  rw [constrainedQuantizationError_def]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨γ, hγ, hγS, hcard, rfl⟩
    have hcard1 : γ.card = 1 := le_antisymm hcard (Finset.Nonempty.card_pos hγ)
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hcard1
    exact ⟨a, hγS (by simp), constrainedDistortion_singleton r P a⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨{a}, Finset.singleton_nonempty a, by simpa using ha, by simp, ?_⟩
    simp [constrainedDistortion_singleton]

/-- Every single point `a ∈ S` bounds `V_{n,r}(P; S)` from above for `1 ≤ n`. -/
theorem constrainedQuantizationError_le_singleton {n : ℕ} (hn : 1 ≤ n) {r : ℝ} {P : Measure X}
    {S : Set X} {a : X} (ha : a ∈ S) :
    constrainedQuantizationError n r P S ≤ ∫ x, dist x a ^ r ∂P := by
  calc constrainedQuantizationError n r P S
      ≤ constrainedDistortion r P {a} :=
        constrainedQuantizationError_le (Finset.singleton_nonempty a) (by simpa using ha)
          (by simpa using hn)
    _ = ∫ x, dist x a ^ r ∂P := constrainedDistortion_singleton r P a

/-- At exponent `0`, for `1 ≤ n` and `S.Nonempty`, `constrainedQuantizationError` equals
`P.real Set.univ`. -/
theorem constrainedQuantizationError_zero_exp {n : ℕ} (hn : 1 ≤ n) (P : Measure X)
    {S : Set X} (hS : S.Nonempty) :
    constrainedQuantizationError n 0 P S = P.real Set.univ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha⟩ := hS
    calc constrainedQuantizationError n 0 P S
        ≤ constrainedDistortion 0 P {a} :=
          constrainedQuantizationError_le (Finset.singleton_nonempty a) (by simpa using ha)
            (by simpa using hn)
      _ = P.real Set.univ := constrainedDistortion_zero_exp P {a}
  · exact le_constrainedQuantizationError hn hS fun γ _ _ _ ↦
      (constrainedDistortion_zero_exp P γ).ge

/-- For `1 ≤ n`, `S.Nonempty`, and `0 < ε`, there exists an admissible codebook within `ε` of
`constrainedQuantizationError n r P S`. -/
theorem exists_constrainedDistortion_lt_add {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (P : Measure X)
    {S : Set X} (hS : S.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : Finset X, γ.Nonempty ∧ (γ : Set X) ⊆ S ∧ γ.card ≤ n ∧
      constrainedDistortion r P γ < constrainedQuantizationError n r P S + ε := by
  obtain ⟨a, ha⟩ := hS
  have hne : {v : ℝ | ∃ γ : Finset X, γ.Nonempty ∧ (γ : Set X) ⊆ S ∧ γ.card ≤ n ∧
      v = constrainedDistortion r P γ}.Nonempty :=
    ⟨constrainedDistortion r P {a}, {a}, Finset.singleton_nonempty a,
      by simpa using ha, by simpa using hn, rfl⟩
  obtain ⟨v, ⟨γ, hγ, hγS, hcard, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  exact ⟨γ, hγ, hγS, hcard, hlt⟩

end QuantizationError

section ErrorIsometry

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- Isometric equivalences preserve `constrainedQuantizationError`. -/
theorem constrainedQuantizationError_map_isometryEquiv (e : X ≃ᵢ Y) (n : ℕ) (r : ℝ)
    (P : Measure X) (S : Set X) :
    constrainedQuantizationError n r (P.map e) (e '' S) =
      constrainedQuantizationError n r P S := by
  classical
  rw [constrainedQuantizationError_def, constrainedQuantizationError_def]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨δ, hδ, hδS, hcard, rfl⟩
    have hpre : ∀ y ∈ δ, ∃ x ∈ S, e x = y := fun y hy ↦ hδS hy
    let γ : Finset X := δ.map ⟨e.symm, e.symm.injective⟩
    have himg : γ.image e = δ := by
      ext y
      simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk, γ]
      exact ⟨fun ⟨x, ⟨z, hz, hzx⟩, hxy⟩ ↦ by rw [← hxy, ← hzx, e.apply_symm_apply]; exact hz,
        fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
    refine ⟨γ, by simpa [γ] using hδ, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_map.1 hx with ⟨y, hy, rfl⟩
      rcases hpre y hy with ⟨z, hzS, hze⟩
      simpa [← hze] using hzS
    · simpa [γ] using hcard
    · rw [← himg, constrainedDistortion_map_isometryEquiv]
  · rintro ⟨γ, hγ, hγS, hcard, rfl⟩
    refine ⟨γ.image e, hγ.image e, ?_, (Finset.card_image_le).trans hcard,
      (constrainedDistortion_map_isometryEquiv e r P γ).symm⟩
    rw [Finset.coe_image]
    exact Set.image_mono hγS

end ErrorIsometry

/-! ### Constrained Optimal Codebooks -/

section OptimalSets

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Predicate asserting that `γ : Finset X` is an optimal `n`-point `r`-th quantizer for `P`
constrained to `S`. -/
def IsConstrainedOptimalSet (n : ℕ) (r : ℝ) (P : Measure X) (S : Set X) (γ : Finset X) :
    Prop :=
  γ.Nonempty ∧ (γ : Set X) ⊆ S ∧ γ.card ≤ n ∧
    constrainedDistortion r P γ = constrainedQuantizationError n r P S

/-- Definitional unfolding of `PaperLib.InformationTheory.IsConstrainedOptimalSet`. -/
theorem isConstrainedOptimalSet_def (n : ℕ) (r : ℝ) (P : Measure X) (S : Set X) (γ : Finset X) :
    IsConstrainedOptimalSet n r P S γ =
      (γ.Nonempty ∧ (γ : Set X) ⊆ S ∧ γ.card ≤ n ∧
        constrainedDistortion r P γ = constrainedQuantizationError n r P S) := by rfl

/-- Characterization of `PaperLib.InformationTheory.IsConstrainedOptimalSet`. -/
@[grind =]
theorem isConstrainedOptimalSet_iff {n : ℕ} {r : ℝ} {P : Measure X} {S : Set X} {γ : Finset X} :
    IsConstrainedOptimalSet n r P S γ ↔
      γ.Nonempty ∧ (γ : Set X) ⊆ S ∧ γ.card ≤ n ∧
        constrainedDistortion r P γ = constrainedQuantizationError n r P S := by exact Iff.rfl

/-- The set `C_{n,r}(P; S)` of all constrained optimal `n`-point codebooks for `P` in `S`. -/
def constrainedOptimalSets (n : ℕ) (r : ℝ) (P : Measure X) (S : Set X) : Set (Finset X) :=
  {γ | IsConstrainedOptimalSet n r P S γ}

/-- Definitional unfolding of `PaperLib.InformationTheory.constrainedOptimalSets`. -/
theorem constrainedOptimalSets_def (n : ℕ) (r : ℝ) (P : Measure X) (S : Set X) :
    constrainedOptimalSets n r P S = {γ | IsConstrainedOptimalSet n r P S γ} := by rfl

/-- Membership characterization of `PaperLib.InformationTheory.constrainedOptimalSets`. -/
@[simp, grind =]
theorem mem_constrainedOptimalSets_iff {n : ℕ} {r : ℝ} {P : Measure X} {S : Set X}
    {γ : Finset X} :
    γ ∈ constrainedOptimalSets n r P S ↔ IsConstrainedOptimalSet n r P S γ := by exact Iff.rfl

namespace IsConstrainedOptimalSet

/-- An optimal codebook is nonempty. -/
theorem nonempty {n : ℕ} {r : ℝ} {P : Measure X} {S : Set X} {γ : Finset X}
    (h : IsConstrainedOptimalSet n r P S γ) : γ.Nonempty := h.1

/-- An optimal codebook for `S` is contained in `S`. -/
theorem subset {n : ℕ} {r : ℝ} {P : Measure X} {S : Set X} {γ : Finset X}
    (h : IsConstrainedOptimalSet n r P S γ) : (γ : Set X) ⊆ S := h.2.1

/-- An optimal `n`-point codebook has cardinality at most `n`. -/
theorem card_le {n : ℕ} {r : ℝ} {P : Measure X} {S : Set X} {γ : Finset X}
    (h : IsConstrainedOptimalSet n r P S γ) : γ.card ≤ n := h.2.2.1

/-- An optimal codebook achieves `constrainedQuantizationError n r P S`. -/
theorem distortion_eq {n : ℕ} {r : ℝ} {P : Measure X} {S : Set X} {γ : Finset X}
    (h : IsConstrainedOptimalSet n r P S γ) :
    constrainedDistortion r P γ = constrainedQuantizationError n r P S := h.2.2.2

/-- An optimal codebook minimizes distortion over all admissible codebooks. -/
theorem le_distortion {n : ℕ} {r : ℝ} {P : Measure X} {S : Set X} {γ α : Finset X}
    (h : IsConstrainedOptimalSet n r P S γ) (hα : α.Nonempty) (hαS : (α : Set X) ⊆ S)
    (hαcard : α.card ≤ n) :
    constrainedDistortion r P γ ≤ constrainedDistortion r P α :=
  h.distortion_eq.trans_le (constrainedQuantizationError_le hα hαS hαcard)

end IsConstrainedOptimalSet

/-- An admissible codebook is optimal if and only if its distortion is at most that of every other
admissible codebook. -/
theorem isConstrainedOptimalSet_iff_le {n : ℕ} {r : ℝ} {P : Measure X} {S : Set X}
    {γ : Finset X} (hγ : γ.Nonempty) (hS : (γ : Set X) ⊆ S) (hcard : γ.card ≤ n) :
    IsConstrainedOptimalSet n r P S γ ↔
      ∀ α : Finset X, α.Nonempty → (α : Set X) ⊆ S → α.card ≤ n →
        constrainedDistortion r P γ ≤ constrainedDistortion r P α := by
  refine ⟨fun h α hα hαS hαcard ↦ h.le_distortion hα hαS hαcard, fun hmin ↦ ?_⟩
  refine ⟨hγ, hS, hcard, le_antisymm ?_ (constrainedQuantizationError_le hγ hS hcard)⟩
  have hpos : 0 < γ.card := Finset.Nonempty.card_pos hγ
  obtain ⟨a, ha⟩ := hγ
  exact le_constrainedQuantizationError (lt_of_lt_of_le hpos hcard) ⟨a, hS ha⟩ hmin

namespace IsConstrainedOptimalSet

/-- If an `n`-point optimal codebook already has cardinality at most `m ≤ n`, it is also optimal at
level `m`. -/
theorem mono_card {m n : ℕ} (hmn : m ≤ n) {r : ℝ} {P : Measure X} {S : Set X} {γ : Finset X}
    (h : IsConstrainedOptimalSet n r P S γ) (hm : γ.card ≤ m) :
    IsConstrainedOptimalSet m r P S γ :=
  (isConstrainedOptimalSet_iff_le h.nonempty h.subset hm).2 fun _ hα hαS hαcard ↦
    h.le_distortion hα hαS (hαcard.trans hmn)

/-- If an optimal codebook for `S₂` already lies in a subset `S₁ ⊆ S₂`, it is also optimal for
`S₁`. -/
theorem mono_set {n : ℕ} {r : ℝ} {P : Measure X} {S₁ S₂ : Set X} (hsub : S₁ ⊆ S₂)
    {γ : Finset X} (h : IsConstrainedOptimalSet n r P S₂ γ) (hγ₁ : (γ : Set X) ⊆ S₁) :
    IsConstrainedOptimalSet n r P S₁ γ :=
  (isConstrainedOptimalSet_iff_le h.nonempty hγ₁ h.card_le).2 fun _ hα hαS₁ hαcard ↦
    h.le_distortion hα (hαS₁.trans hsub) hαcard

/-- Attainment characterization: a constrained optimal codebook exists if and only if some
admissible codebook minimizes distortion across all admissible codebooks. -/
theorem exists_isOptimal (n : ℕ) (r : ℝ) (P : Measure X) (S : Set X) :
    (∃ γ : Finset X, IsConstrainedOptimalSet n r P S γ) ↔
      ∃ γ : Finset X, γ.Nonempty ∧ (γ : Set X) ⊆ S ∧ γ.card ≤ n ∧
        ∀ α : Finset X, α.Nonempty → (α : Set X) ⊆ S → α.card ≤ n →
          constrainedDistortion r P γ ≤ constrainedDistortion r P α := by
  constructor
  · rintro ⟨γ, hγ⟩
    exact ⟨γ, hγ.nonempty, hγ.subset, hγ.card_le, fun _ hα hαS hαcard ↦
      hγ.le_distortion hα hαS hαcard⟩
  · rintro ⟨γ, hγ, hγS, hcard, hmin⟩
    exact ⟨γ, (isConstrainedOptimalSet_iff_le hγ hγS hcard).2 hmin⟩

end IsConstrainedOptimalSet

/-- For `n = 0`, the set of constrained optimal codebooks is empty. -/
@[simp]
theorem constrainedOptimalSets_zero_left (r : ℝ) (P : Measure X) (S : Set X) :
    constrainedOptimalSets 0 r P S = ∅ := by
  ext γ
  simp only [mem_constrainedOptimalSets_iff, isConstrainedOptimalSet_iff, Nat.le_zero,
    Finset.card_eq_zero, Set.mem_empty_iff_false, iff_false, not_and]
  rintro hγ _ h0 _
  exact Finset.not_nonempty_empty (h0 ▸ hγ)

/-- For `S = ∅`, the set of constrained optimal codebooks is empty. -/
@[simp]
theorem constrainedOptimalSets_empty (n : ℕ) (r : ℝ) (P : Measure X) :
    constrainedOptimalSets n r P ∅ = ∅ := by
  ext γ
  simp only [mem_constrainedOptimalSets_iff, isConstrainedOptimalSet_iff, Set.subset_empty_iff,
    Finset.coe_eq_empty, Set.mem_empty_iff_false, iff_false, not_and]
  rintro hγ h0 _ _
  exact Finset.not_nonempty_empty (h0 ▸ hγ)

/-- Whenever `S` is finite and nonempty and `1 ≤ n`, a constrained optimal `n`-point codebook
exists. -/
theorem exists_isConstrainedOptimalSet_of_finite {n : ℕ} (hn : 1 ≤ n) (r : ℝ) (P : Measure X)
    {S : Set X} (hfin : S.Finite) (hS : S.Nonempty) :
    ∃ γ : Finset X, IsConstrainedOptimalSet n r P S γ := by
  classical
  let A : Finset (Finset X) :=
    hfin.toFinset.powerset.filter fun γ ↦ γ.Nonempty ∧ γ.card ≤ n
  obtain ⟨a, ha⟩ := hS
  have ha_mem : ({a} : Finset X) ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff,
      Set.Finite.mem_toFinset, Finset.singleton_nonempty, Finset.card_singleton, true_and]
    exact ⟨ha, hn⟩
  obtain ⟨γ, hγA, hmin⟩ := A.exists_min_image (constrainedDistortion r P) ⟨{a}, ha_mem⟩
  have hγ_sub : (γ : Set X) ⊆ S := by
    intro x hx
    exact hfin.mem_toFinset.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hγA).1 hx)
  have hγ_ne : γ.Nonempty := (Finset.mem_filter.1 hγA).2.1
  have hγ_card : γ.card ≤ n := (Finset.mem_filter.1 hγA).2.2
  refine ⟨γ, (isConstrainedOptimalSet_iff_le hγ_ne hγ_sub hγ_card).2 fun α hα hαS hαcard ↦ ?_⟩
  refine hmin α ?_
  simp only [A, Finset.mem_filter, Finset.mem_powerset, hα, hαcard, and_true]
  intro x hx
  exact hfin.mem_toFinset.2 (hαS hx)

end OptimalSets

section OptimalIsometry

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- Isometric equivalences send constrained optimal codebooks to constrained optimal codebooks. -/
theorem IsConstrainedOptimalSet.image_isometryEquiv [DecidableEq Y] (e : X ≃ᵢ Y) {n : ℕ}
    {r : ℝ} {P : Measure X} {S : Set X} {γ : Finset X} (h : IsConstrainedOptimalSet n r P S γ) :
    IsConstrainedOptimalSet n r (P.map e) (e '' S) (γ.image e) := by
  refine ⟨h.nonempty.image e, ?_, (Finset.card_image_le).trans h.card_le, ?_⟩
  · rw [Finset.coe_image]
    exact Set.image_mono h.subset
  · rw [constrainedDistortion_map_isometryEquiv, constrainedQuantizationError_map_isometryEquiv,
      h.distortion_eq]

end OptimalIsometry

/-! ### Moment Transfer and Voronoi Decomposition -/

section MomentTransfer

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- For `0 < r` and a finite measure `P`, `TauCeti.HasFiniteMoment (ENNReal.ofReal r) P` holds
if and only if `x ↦ dist x a ^ r` is integrable for at least one basepoint `a : X`. -/
theorem hasFiniteMoment_iff_exists_integrable_dist_rpow {r : ℝ} (hr : 0 < r) (P : Measure X)
    [IsFiniteMeasure P] :
    TauCeti.HasFiniteMoment (ENNReal.ofReal r) P ↔
      ∃ a : X, Integrable (fun x ↦ dist x a ^ r) P := by
  constructor
  · intro hP
    obtain ⟨a, _⟩ := TauCeti.hasFiniteMoment_def.1 hP
    exact ⟨a, integrable_dist_rpow_of_hasFiniteMoment hP hr.le (ENNReal.toReal_ofReal hr.le).ge a⟩
  · rintro ⟨a, ha⟩
    have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
    have hp : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
    refine (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp a P).2 ?_
    have hfin := ha.hasFiniteIntegral
    change ∫⁻ x : X, ‖dist x a ^ r‖ₑ ∂P < ∞ at hfin
    rw [ENNReal.toReal_ofReal hr.le]
    have hcongr : (fun x : X ↦ edist a x ^ r) = fun x : X ↦ ‖dist x a ^ r‖ₑ := by
      ext x
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg dist_nonneg r), edist_dist, dist_comm,
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg hr.le]
    rw [hcongr]
    exact hfin.ne

/-- On a nonempty space with `0 < r` and a finite measure `P`, `TauCeti.HasFiniteMoment` at
`ENNReal.ofReal r` holds if and only if `x ↦ dist x a ^ r` is integrable for every basepoint `a`.
-/
theorem hasFiniteMoment_iff_forall_integrable_dist_rpow [Nonempty X] {r : ℝ} (hr : 0 < r)
    (P : Measure X) [IsFiniteMeasure P] :
    TauCeti.HasFiniteMoment (ENNReal.ofReal r) P ↔
      ∀ a : X, Integrable (fun x ↦ dist x a ^ r) P := by
  refine ⟨fun hP a ↦ integrable_dist_rpow_of_hasFiniteMoment hP hr.le
    (ENNReal.toReal_ofReal hr.le).ge a, fun hforall ↦ ?_⟩
  obtain ⟨a⟩ := ‹Nonempty X›
  exact (hasFiniteMoment_iff_exists_integrable_dist_rpow hr P).2 ⟨a, hforall a⟩

/-- Basepoint independence of `r`-th moment integrability for `0 ≤ r` and finite measures. -/
theorem integrable_dist_rpow_iff {r : ℝ} (hr : 0 ≤ r) (P : Measure X) [IsFiniteMeasure P]
    (a b : X) :
    Integrable (fun x ↦ dist x a ^ r) P ↔ Integrable (fun x ↦ dist x b ^ r) P := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [Real.rpow_zero, integrable_const]
  constructor
  · intro ha
    have hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P :=
      (hasFiniteMoment_iff_exists_integrable_dist_rpow hr_pos P).2 ⟨a, ha⟩
    exact integrable_dist_rpow_of_hasFiniteMoment hP hr_pos.le
      (ENNReal.toReal_ofReal hr_pos.le).ge b
  · intro hb
    have hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P :=
      (hasFiniteMoment_iff_exists_integrable_dist_rpow hr_pos P).2 ⟨b, hb⟩
    exact integrable_dist_rpow_of_hasFiniteMoment hP hr_pos.le
      (ENNReal.toReal_ofReal hr_pos.le).ge a

/-- For `0 < r` and a nonempty finite codebook `γ`, integrability of
`x ↦ Metric.infDist x γ ^ r` with respect to a finite measure `P` is equivalent to
`TauCeti.HasFiniteMoment (ENNReal.ofReal r) P`. -/
theorem integrable_infDist_rpow_iff_hasFiniteMoment {r : ℝ} (hr : 0 < r) (P : Measure X)
    [IsFiniteMeasure P] {γ : Finset X} (hγ : γ.Nonempty) :
    Integrable (fun x ↦ Metric.infDist x (γ : Set X) ^ r) P ↔
      TauCeti.HasFiniteMoment (ENNReal.ofReal r) P := by
  refine ⟨fun hint ↦ ?_, fun hP ↦ integrable_infDist_rpow hr.le hP γ⟩
  obtain ⟨a, ha⟩ := hγ
  have hmeas : Measurable fun x : X ↦ dist x a ^ r :=
    (continuous_id.dist continuous_const).measurable.pow_const r
  have hdom : Integrable (fun x ↦ 2 ^ r * (Metric.infDist x (γ : Set X) ^ r +
      Metric.diam (γ : Set X) ^ r)) P :=
    (hint.add (integrable_const _)).const_mul _
  have hint_a : Integrable (fun x ↦ dist x a ^ r) P := by
    refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    have hle : dist x a ≤ Metric.infDist x (γ : Set X) + Metric.diam (γ : Set X) :=
      Metric.dist_le_infDist_add_diam γ.finite_toSet.isBounded (Finset.mem_coe.2 ha)
    have hrpow : dist x a ^ r ≤ (Metric.infDist x (γ : Set X) + Metric.diam (γ : Set X)) ^ r :=
      Real.rpow_le_rpow dist_nonneg hle hr.le
    rw [Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg r)]
    exact hrpow.trans (rpow_add_le_two_rpow_mul Metric.infDist_nonneg Metric.diam_nonneg hr.le)
  exact (hasFiniteMoment_iff_exists_integrable_dist_rpow hr P).2 ⟨a, hint_a⟩

end MomentTransfer

section VoronoiDecomposition

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

omit [OpensMeasurableSpace X] in
/-- On any measurable subset `s` of the closed Voronoi cell of `a ∈ γ`, the set integral of
`Metric.infDist x (γ : Set X) ^ r` equals the set integral of `dist x a ^ r`. -/
theorem setIntegral_infDist_rpow_eq_dist_rpow_of_subset_voronoiCell (r : ℝ) (P : Measure X)
    {γ : Finset X} {a : X} (ha : a ∈ γ) {s : Set X} (hs_meas : MeasurableSet s)
    (hs_sub : s ⊆ Metric.voronoiCell (γ : Set X) a) :
    ∫ x in s, Metric.infDist x (γ : Set X) ^ r ∂P = ∫ x in s, dist x a ^ r ∂P := by
  refine setIntegral_congr_fun hs_meas fun x hx ↦ ?_
  rw [Metric.dist_eq_infDist_of_mem_voronoiCell (Finset.mem_coe.2 ha) (hs_sub hx)]

/-- Every nonempty finite codebook `γ` admits a Borel-measurable partition `V : X → Set X`
covering `X` such that `Metric.openVoronoiCell γ a ⊆ V a ⊆ Metric.voronoiCell γ a` for every
`a ∈ γ`. -/
theorem exists_measurable_voronoiPartition {γ : Finset X} (hγ : γ.Nonempty) :
    ∃ V : X → Set X,
      (∀ a ∈ γ, MeasurableSet (V a)) ∧
      (γ : Set X).PairwiseDisjoint V ∧
      (⋃ a ∈ γ, V a) = Set.univ ∧
      ∀ a ∈ γ, Metric.openVoronoiCell (γ : Set X) a ⊆ V a ∧
        V a ⊆ Metric.voronoiCell (γ : Set X) a := by
  classical
  refine Trunc.induction_on (Fintype.truncEquivFin γ) fun e ↦ ?_
  let f : Fin (Fintype.card ↥γ) → X := fun i ↦ (e.symm i).1
  let W : Fin (Fintype.card ↥γ) → Set X := fun i ↦
    Metric.voronoiCell (γ : Set X) (f i) \
      ⋃ j : {j : Fin (Fintype.card ↥γ) // j < i}, Metric.voronoiCell (γ : Set X) (f j.1)
  have hf_mem : ∀ i, f i ∈ γ := fun i ↦ (e.symm i).2
  have hf_inj : Function.Injective f := fun i j h ↦
    e.symm.injective (Subtype.ext h)
  have hW_meas : ∀ i, MeasurableSet (W i) := fun i ↦
    (Metric.isClosed_voronoiCell (γ : Set X) (f i)).measurableSet.diff
      (MeasurableSet.iUnion fun j ↦
        (Metric.isClosed_voronoiCell (γ : Set X) (f j.1)).measurableSet)
  have hW_sub : ∀ i, W i ⊆ Metric.voronoiCell (γ : Set X) (f i) :=
    fun _ ↦ Set.sdiff_subset
  have hW_open : ∀ i, Metric.openVoronoiCell (γ : Set X) (f i) ⊆ W i := by
    intro i x hx
    refine ⟨Metric.openVoronoiCell_subset_voronoiCell (γ : Set X) (f i) hx, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    rintro ⟨j, hj⟩ hxj
    have hne : f j ≠ f i := fun heq ↦ hj.ne (hf_inj heq)
    have hlt := Metric.mem_openVoronoiCell_iff.1 hx (f j) (Finset.mem_coe.2 (hf_mem j)) hne
    have hle := Metric.mem_voronoiCell_iff.1 hxj (f i) (Finset.mem_coe.2 (hf_mem i))
    exact (hlt.trans_le hle).false
  let V : X → Set X := fun a ↦ if ha : a ∈ γ then W (e ⟨a, ha⟩) else ∅
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro a ha
    dsimp only [V]
    split_ifs
    exact hW_meas _
  · intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    dsimp only [Function.onFun, V]
    split_ifs
    have hij : e ⟨a, ha⟩ ≠ e ⟨b, hb⟩ := fun heq ↦ hab (congrArg Subtype.val (e.injective heq))
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine Set.disjoint_left.2 fun x hxa hxb ↦ hxb.2 ?_
      exact Set.mem_iUnion.2 ⟨⟨e ⟨a, ha⟩, hlt⟩, by simpa [f] using hxa.1⟩
    · refine Set.disjoint_right.2 fun x hxb hxa ↦ hxa.2 ?_
      exact Set.mem_iUnion.2 ⟨⟨e ⟨b, hb⟩, hgt⟩, by simpa [f] using hxb.1⟩
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    have hcov : (⋃ a ∈ (γ : Set X), Metric.voronoiCell (γ : Set X) a) = Set.univ :=
      Metric.iUnion_voronoiCell_of_finite γ.finite_toSet hγ
    have hx : ∃ i : Fin (Fintype.card ↥γ), x ∈ Metric.voronoiCell (γ : Set X) (f i) := by
      have hmem : x ∈ ⋃ a ∈ (γ : Set X), Metric.voronoiCell (γ : Set X) a :=
        hcov.symm ▸ Set.mem_univ x
      rcases Set.mem_iUnion₂.1 hmem with ⟨a, ha, hxa⟩
      refine ⟨e ⟨a, ha⟩, ?_⟩
      simpa [f] using hxa
    let p : ℕ → Prop := fun k ↦
      ∃ hk : k < Fintype.card ↥γ, x ∈ Metric.voronoiCell (γ : Set X) (f ⟨k, hk⟩)
    have hp : ∃ k, p k := let ⟨i, hi⟩ := hx; ⟨i.1, i.2, hi⟩
    let i₀ : Fin (Fintype.card ↥γ) := ⟨Nat.find hp, (Nat.find_spec hp).1⟩
    have hi₀_mem : x ∈ W i₀ := by
      refine ⟨(Nat.find_spec hp).2, ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      rintro ⟨j, hj⟩ hxj
      exact Nat.find_min hp hj ⟨j.2, hxj⟩
    refine Set.mem_iUnion₂.2 ⟨f i₀, hf_mem i₀, ?_⟩
    dsimp only [V]
    split_ifs with hmem
    · have heq : (⟨f i₀, hmem⟩ : γ) = e.symm i₀ := Subtype.ext rfl
      simpa [heq] using hi₀_mem
    · exact absurd (hf_mem i₀) hmem
  · intro a ha
    have hfa : f (e ⟨a, ha⟩) = a := by simp [f]
    dsimp only [V]
    split_ifs
    have h1 := hW_open (e ⟨a, ha⟩)
    have h2 := hW_sub (e ⟨a, ha⟩)
    rw [hfa] at h1 h2
    exact ⟨h1, h2⟩

/-- Any Borel-measurable Voronoi partition splits `constrainedDistortion r P γ` as the sum of set
integrals over the partition cells. -/
theorem constrainedDistortion_eq_sum_setIntegral_of_voronoiPartition {r : ℝ} (hr : 0 ≤ r)
    {P : Measure X} [IsFiniteMeasure P] (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P)
    {γ : Finset X} {V : X → Set X}
    (hmeas : ∀ a ∈ γ, MeasurableSet (V a))
    (hdisj : (γ : Set X).PairwiseDisjoint V)
    (hcov : (⋃ a ∈ γ, V a) = Set.univ)
    (hsub : ∀ a ∈ γ, V a ⊆ Metric.voronoiCell (γ : Set X) a) :
    constrainedDistortion r P γ = ∑ a ∈ γ, ∫ x in V a, dist x a ^ r ∂P := by
  have hint : Integrable (fun x ↦ Metric.infDist x (γ : Set X) ^ r) P :=
    integrable_infDist_rpow hr hP γ
  rw [constrainedDistortion_def, ← setIntegral_univ, ← hcov]
  rw [integral_biUnion_finset γ (fun a ha ↦ hmeas a ha) hdisj
    (fun a _ ↦ hint.integrableOn)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  exact setIntegral_infDist_rpow_eq_dist_rpow_of_subset_voronoiCell r P ha
    (hmeas a ha) (hsub a ha)

/-- Lower bound for `constrainedDistortion r P γ` as the sum over open Voronoi cells. -/
theorem constrainedDistortion_ge_sum_openVoronoiCell {r : ℝ} (hr : 0 ≤ r) {P : Measure X}
    [IsFiniteMeasure P] (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P) (γ : Finset X) :
    ∑ a ∈ γ, ∫ x in Metric.openVoronoiCell (γ : Set X) a, dist x a ^ r ∂P ≤
      constrainedDistortion r P γ := by
  have hint : Integrable (fun x ↦ Metric.infDist x (γ : Set X) ^ r) P :=
    integrable_infDist_rpow hr hP γ
  have hmeas : ∀ a ∈ γ, MeasurableSet (Metric.openVoronoiCell (γ : Set X) a) := fun a _ ↦
    (Metric.isOpen_openVoronoiCell_of_finite γ.finite_toSet a).measurableSet
  have hdisj : (γ : Set X).PairwiseDisjoint (Metric.openVoronoiCell (γ : Set X)) :=
    fun a ha b hb hne ↦ Metric.disjoint_openVoronoiCell ha hb hne
  have hsum : ∑ a ∈ γ, ∫ x in Metric.openVoronoiCell (γ : Set X) a, dist x a ^ r ∂P =
      ∫ x in ⋃ a ∈ γ, Metric.openVoronoiCell (γ : Set X) a,
        Metric.infDist x (γ : Set X) ^ r ∂P := by
    rw [integral_biUnion_finset γ hmeas hdisj (fun a _ ↦ hint.integrableOn)]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    exact (setIntegral_infDist_rpow_eq_dist_rpow_of_subset_voronoiCell r P ha (hmeas a ha)
      (Metric.openVoronoiCell_subset_voronoiCell (γ : Set X) a)).symm
  rw [hsum, constrainedDistortion_def]
  exact setIntegral_le_integral hint (ae_of_all P fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg r)

/-- Upper bound for `constrainedDistortion r P γ` as the sum over closed Voronoi cells for a
nonempty finite codebook `γ`. -/
theorem constrainedDistortion_le_sum_voronoiCell {r : ℝ} (hr : 0 ≤ r) {P : Measure X}
    [IsFiniteMeasure P] (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P)
    {γ : Finset X} (hγ : γ.Nonempty) :
    constrainedDistortion r P γ ≤
      ∑ a ∈ γ, ∫ x in Metric.voronoiCell (γ : Set X) a, dist x a ^ r ∂P := by
  obtain ⟨V, hmeas, hdisj, hcov, hsub⟩ := exists_measurable_voronoiPartition hγ
  rw [constrainedDistortion_eq_sum_setIntegral_of_voronoiPartition hr hP hmeas hdisj hcov
    (fun a ha ↦ (hsub a ha).2)]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  have hint_a : Integrable (fun x ↦ dist x a ^ r) P :=
    integrable_dist_rpow_of_hasFiniteMoment hP hr (ENNReal.toReal_ofReal hr).ge a
  exact setIntegral_mono_set hint_a.integrableOn
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg dist_nonneg r)
    (Eventually.of_forall (hsub a ha).2)

/-- When Voronoi boundaries `voronoiCell γ a \ openVoronoiCell γ a` have `P`-measure zero for all
`a ∈ γ` (`γ` nonempty), distortion equals the sum of set integrals over the closed Voronoi cells.
-/
theorem constrainedDistortion_eq_sum_voronoiCell_of_boundary_null {r : ℝ} (hr : 0 ≤ r)
    {P : Measure X} [IsFiniteMeasure P] (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P)
    {γ : Finset X} (hγ : γ.Nonempty)
    (hbdy : ∀ a ∈ γ, P (Metric.voronoiCell (γ : Set X) a \
      Metric.openVoronoiCell (γ : Set X) a) = 0) :
    constrainedDistortion r P γ =
      ∑ a ∈ γ, ∫ x in Metric.voronoiCell (γ : Set X) a, dist x a ^ r ∂P := by
  refine le_antisymm (constrainedDistortion_le_sum_voronoiCell hr hP hγ) ?_
  refine le_trans ?_ (constrainedDistortion_ge_sum_openVoronoiCell hr hP γ)
  refine Finset.sum_le_sum fun a ha ↦ le_of_eq ?_
  have hae : (Metric.openVoronoiCell (γ : Set X) a : Set X) =ᵐ[P]
      Metric.voronoiCell (γ : Set X) a := by
    refine ae_eq_set.2 ⟨?_, ?_⟩
    · rw [Set.sdiff_eq_empty.2 (Metric.openVoronoiCell_subset_voronoiCell (γ : Set X) a),
        measure_empty]
    · exact hbdy a ha
  exact (setIntegral_congr_set hae).symm

/-- When Voronoi boundaries have `P`-measure zero for all `a ∈ γ` (`γ` nonempty), distortion
equals the sum of set integrals over the open Voronoi cells. -/
theorem constrainedDistortion_eq_sum_openVoronoiCell_of_boundary_null {r : ℝ} (hr : 0 ≤ r)
    {P : Measure X} [IsFiniteMeasure P] (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P)
    {γ : Finset X} (hγ : γ.Nonempty)
    (hbdy : ∀ a ∈ γ, P (Metric.voronoiCell (γ : Set X) a \
      Metric.openVoronoiCell (γ : Set X) a) = 0) :
    constrainedDistortion r P γ =
      ∑ a ∈ γ, ∫ x in Metric.openVoronoiCell (γ : Set X) a, dist x a ^ r ∂P := by
  refine le_antisymm ?_ (constrainedDistortion_ge_sum_openVoronoiCell hr hP γ)
  rw [constrainedDistortion_eq_sum_voronoiCell_of_boundary_null hr hP hγ hbdy]
  refine Finset.sum_le_sum fun a ha ↦ le_of_eq ?_
  have hae : (Metric.voronoiCell (γ : Set X) a : Set X) =ᵐ[P]
      Metric.openVoronoiCell (γ : Set X) a := by
    refine ae_eq_set.2 ⟨hbdy a ha, ?_⟩
    rw [Set.sdiff_eq_empty.2 (Metric.openVoronoiCell_subset_voronoiCell (γ : Set X) a),
      measure_empty]
  exact setIntegral_congr_set hae

/-- Inserting a new point `b ∉ γ` whose open Voronoi cell relative to `insert b γ` has strictly
positive `P`-measure strictly decreases the `r`-th quantization distortion (`0 < r`). -/
theorem constrainedDistortion_lt_of_openVoronoiCell_pos [DecidableEq X] {r : ℝ} (hr : 0 < r)
    {P : Measure X} [IsFiniteMeasure P] (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P)
    {γ : Finset X} (hγ : γ.Nonempty) {b : X} (hb : b ∉ γ)
    (hpos : 0 < P (Metric.openVoronoiCell ((insert b γ : Finset X) : Set X) b)) :
    constrainedDistortion r P (insert b γ) < constrainedDistortion r P γ := by
  let f : X → ℝ := fun x ↦ Metric.infDist x ((insert b γ : Finset X) : Set X) ^ r
  let g : X → ℝ := fun x ↦ Metric.infDist x (γ : Set X) ^ r
  have hf : Integrable f P := integrable_infDist_rpow hr.le hP (insert b γ)
  have hg : Integrable g P := integrable_infDist_rpow hr.le hP γ
  have hle : ∀ x : X, f x ≤ g x := fun x ↦
    Real.rpow_le_rpow Metric.infDist_nonneg
      (Metric.infDist_le_infDist_of_subset (Finset.coe_subset.2 (Finset.subset_insert b γ)) hγ)
      hr.le
  have hdiff : Integrable (fun x ↦ g x - f x) P := hg.sub hf
  have hnonneg : 0 ≤ᵐ[P] fun x ↦ g x - f x := ae_of_all P fun x ↦ sub_nonneg.2 (hle x)
  have hsupp : Metric.openVoronoiCell ((insert b γ : Finset X) : Set X) b ⊆
      Function.support fun x ↦ g x - f x := by
    intro x hx
    have hlt_dist : dist x b < Metric.infDist x (γ : Set X) :=
      dist_lt_infDist_of_mem_openVoronoiCell hγ hb hx
    have hinf_eq : Metric.infDist x ((insert b γ : Finset X) : Set X) = dist x b :=
      (Metric.dist_eq_infDist_of_mem_voronoiCell (Finset.mem_coe.2 (Finset.mem_insert_self b γ))
        (Metric.openVoronoiCell_subset_voronoiCell _ _ hx)).symm
    have hlt_pow : f x < g x := by
      dsimp only [f, g]
      rw [hinf_eq]
      exact Real.rpow_lt_rpow dist_nonneg hlt_dist hr
    exact sub_ne_zero.2 hlt_pow.ne'
  have hpos_supp : 0 < P (Function.support fun x ↦ g x - f x) :=
    hpos.trans_le (measure_mono hsupp)
  have hint_pos : 0 < ∫ x, (g x - f x) ∂P :=
    (integral_pos_iff_support_of_nonneg_ae hnonneg hdiff).2 hpos_supp
  rw [integral_sub hg hf] at hint_pos
  exact sub_pos.1 hint_pos

/-- If `γ` is an optimal `n`-point quantizer and some `b ∈ S \ γ` has positive `P`-measure on
`openVoronoiCell (insert b γ) b`, then `γ` must already exhaust the cardinality budget `n`. -/
theorem IsConstrainedOptimalSet.card_eq_of_exists_openVoronoiCell_pos [DecidableEq X] {n : ℕ}
    {r : ℝ} (hr : 0 < r) {P : Measure X} [IsFiniteMeasure P]
    (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P) {S : Set X} {γ : Finset X}
    (hopt : IsConstrainedOptimalSet n r P S γ)
    (hb : ∃ b ∈ S, b ∉ γ ∧ 0 < P (Metric.openVoronoiCell ((insert b γ : Finset X) : Set X) b)) :
    γ.card = n := by
  by_contra hne
  have hlt : γ.card < n := lt_of_le_of_ne hopt.card_le hne
  obtain ⟨b, hbS, hbnγ, hpos⟩ := hb
  have hsub : ((insert b γ : Finset X) : Set X) ⊆ S := by
    rw [Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨hbS, hopt.subset⟩
  have hcard : (insert b γ).card ≤ n := by
    rw [Finset.card_insert_of_notMem hbnγ]
    exact hlt
  have hlt_dist := constrainedDistortion_lt_of_openVoronoiCell_pos hr hP hopt.nonempty hbnγ hpos
  exact (hlt_dist.not_ge (hopt.le_distortion (Finset.insert_nonempty b γ) hsub hcard)).elim

end VoronoiDecomposition

section FullSupportCardinality

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- In a metric space where every nonempty open set has positive `P`-measure, any optimal
`n`-point quantizer constrained to `S` exhausts cardinality `n` whenever `S \ γ` is nonempty. -/
theorem IsConstrainedOptimalSet.card_eq_of_isOpenPosMeasure {n : ℕ} {r : ℝ}
    (hr : 0 < r) {P : Measure X} [IsFiniteMeasure P] [P.IsOpenPosMeasure]
    (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P) {S : Set X} {γ : Finset X}
    (hopt : IsConstrainedOptimalSet n r P S γ) (hrem : (S \ (γ : Set X)).Nonempty) :
    γ.card = n := by
  classical
  obtain ⟨b, hbS, hbnγ⟩ := hrem
  refine hopt.card_eq_of_exists_openVoronoiCell_pos hr hP ⟨b, hbS, hbnγ, ?_⟩
  have hopen : IsOpen (Metric.openVoronoiCell ((insert b γ : Finset X) : Set X) b) :=
    Metric.isOpen_openVoronoiCell_of_finite (insert b γ).finite_toSet b
  have hb_mem : b ∈ Metric.openVoronoiCell ((insert b γ : Finset X) : Set X) b :=
    Metric.self_mem_openVoronoiCell _ b
  exact hopen.measure_pos P ⟨b, hb_mem⟩

end FullSupportCardinality

/-! ### Non-Vacuity and Benchmark Witnesses on $\mathbb{R}$ -/

section RealWitnesses

/-- The symmetric two-point probability measure `1/2 δ_{-1} + 1/2 δ_1` on `ℝ`. -/
def twoPointSymmMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

/-- Definitional unfolding of `PaperLib.InformationTheory.twoPointSymmMeasure`. -/
theorem twoPointSymmMeasure_def :
    twoPointSymmMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := by rfl

instance isProbabilityMeasure_twoPointSymmMeasure : IsProbabilityMeasure twoPointSymmMeasure := by
  refine ⟨?_⟩
  simp only [twoPointSymmMeasure_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
  simpa using ENNReal.add_halves (1 : ℝ≥0∞)

/-- `twoPointSymmMeasure` has finite `p`-moment for every exponent `p : ℝ≥0∞`. -/
theorem hasFiniteMoment_twoPointSymmMeasure (p : ℝ≥0∞) :
    TauCeti.HasFiniteMoment p twoPointSymmMeasure := by
  refine TauCeti.hasFiniteMoment_of_ae_mem_finset (s := {(-1 : ℝ), 1}) 0 ?_
  rw [ae_iff]
  have hmeas : MeasurableSet {a : ℝ | ¬a = -1 ∧ ¬a = 1} :=
    (measurableSet_singleton (-1 : ℝ)).compl.inter (measurableSet_singleton (1 : ℝ)).compl
  simp only [twoPointSymmMeasure_def, Finset.mem_insert, Finset.mem_singleton, not_or,
    FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Measure.dirac_apply' _ hmeas, Measure.dirac_apply' _ hmeas]
  simp [Set.mem_ofPred_eq]

/-- For `twoPointSymmMeasure`, the singleton quadratic distortion at `a` equals `a ^ 2 + 1`. -/
theorem constrainedDistortion_twoPointSymmMeasure_singleton (a : ℝ) :
    constrainedDistortion 2 twoPointSymmMeasure {a} = a ^ 2 + 1 := by
  rw [constrainedDistortion_singleton]
  have h1 : Integrable (fun x : ℝ ↦ dist x a ^ (2 : ℝ)) ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1)) :=
    (integrable_dirac (by norm_num)).smul_measure (by simp)
  have h2 : Integrable (fun x : ℝ ↦ dist x a ^ (2 : ℝ)) ((1 / 2 : ℝ≥0∞) • Measure.dirac 1) :=
    (integrable_dirac (by norm_num)).smul_measure (by simp)
  rw [twoPointSymmMeasure_def, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
  simp only [Real.rpow_two, Real.dist_eq, sq_abs, smul_eq_mul, hhalf]
  ring

/-- Unconstrained `1`-point quadratic quantization error of `twoPointSymmMeasure` is `1`. -/
theorem constrainedQuantizationError_twoPointSymmMeasure_univ :
    constrainedQuantizationError 1 2 twoPointSymmMeasure Set.univ = 1 := by
  rw [constrainedQuantizationError_one]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, fun _ ⟨a, _, hv⟩ ↦ hv ▸ integral_nonneg fun _ ↦ by positivity⟩ ?_
    refine ⟨0, Set.mem_univ 0, ?_⟩
    have h0 := constrainedDistortion_twoPointSymmMeasure_singleton 0
    rw [constrainedDistortion_singleton] at h0
    simpa using h0.symm
  · refine le_csInf ⟨1, 0, Set.mem_univ 0, by
      have h0 := constrainedDistortion_twoPointSymmMeasure_singleton 0
      rw [constrainedDistortion_singleton] at h0
      simpa using h0.symm⟩ ?_
    rintro _ ⟨a, _, rfl⟩
    have ha := constrainedDistortion_twoPointSymmMeasure_singleton a
    rw [constrainedDistortion_singleton] at ha
    rw [ha]
    linarith [sq_nonneg a]

/-- `{0}` is a `1`-point unconstrained optimal quantizer for `twoPointSymmMeasure`. -/
theorem isConstrainedOptimalSet_twoPointSymmMeasure_univ :
    IsConstrainedOptimalSet 1 2 twoPointSymmMeasure Set.univ {0} := by
  refine ⟨Finset.singleton_nonempty 0, Set.subset_univ _, le_rfl, ?_⟩
  rw [constrainedDistortion_twoPointSymmMeasure_singleton,
    constrainedQuantizationError_twoPointSymmMeasure_univ]
  norm_num

/-- Negative witness: `{1}` is not unconstrained `1`-point optimal for `twoPointSymmMeasure`. -/
theorem not_isConstrainedOptimalSet_twoPointSymmMeasure_univ :
    ¬ IsConstrainedOptimalSet 1 2 twoPointSymmMeasure Set.univ {1} := by
  intro h
  have hd := h.distortion_eq
  rw [constrainedDistortion_twoPointSymmMeasure_singleton,
    constrainedQuantizationError_twoPointSymmMeasure_univ] at hd
  norm_num at hd

/-- Constrained to `[1, ∞)`, the `1`-point quadratic quantization error of `twoPointSymmMeasure`
increases from `1` to `2`. -/
theorem constrainedQuantizationError_twoPointSymmMeasure_ici :
    constrainedQuantizationError 1 2 twoPointSymmMeasure (Set.Ici 1) = 2 := by
  rw [constrainedQuantizationError_one]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, fun _ ⟨a, _, hv⟩ ↦ hv ▸ integral_nonneg fun _ ↦ by positivity⟩ ?_
    refine ⟨1, Set.self_mem_Ici, ?_⟩
    have h1 := constrainedDistortion_twoPointSymmMeasure_singleton 1
    rw [constrainedDistortion_singleton] at h1
    exact (by norm_num : (2 : ℝ) = 1 ^ 2 + 1).trans h1.symm
  · refine le_csInf ⟨2, 1, Set.self_mem_Ici, by
      have h1 := constrainedDistortion_twoPointSymmMeasure_singleton 1
      rw [constrainedDistortion_singleton] at h1
      exact (by norm_num : (2 : ℝ) = 1 ^ 2 + 1).trans h1.symm⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    have ha_eq := constrainedDistortion_twoPointSymmMeasure_singleton a
    rw [constrainedDistortion_singleton] at ha_eq
    rw [ha_eq]
    have hge : (1 : ℝ) ≤ a := ha
    nlinarith

/-- `{1}` is optimal for `twoPointSymmMeasure` when constrained to `[1, ∞)`. -/
theorem isConstrainedOptimalSet_twoPointSymmMeasure_ici :
    IsConstrainedOptimalSet 1 2 twoPointSymmMeasure (Set.Ici 1) {1} := by
  refine ⟨Finset.singleton_nonempty 1, by simp, le_rfl, ?_⟩
  rw [constrainedDistortion_twoPointSymmMeasure_singleton,
    constrainedQuantizationError_twoPointSymmMeasure_ici]
  norm_num

/-- Negative constrained witness: the unconstrained optimum `{0}` fails the constraint `[1, ∞)`. -/
theorem not_isConstrainedOptimalSet_twoPointSymmMeasure_ici_zero :
    ¬ IsConstrainedOptimalSet 1 2 twoPointSymmMeasure (Set.Ici 1) {0} := by
  intro h
  have hmem : (0 : ℝ) ∈ Set.Ici (1 : ℝ) := h.subset (by simp)
  norm_num at hmem

private theorem constrainedDistortion_twoPointSymmMeasure_pair :
    constrainedDistortion 2 twoPointSymmMeasure {-1, 1} = 0 := by
  rw [constrainedDistortion_def]
  have h1 : Integrable (fun x : ℝ ↦ Metric.infDist x (({-1, 1} : Finset ℝ) : Set ℝ) ^ (2 : ℝ))
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1)) :=
    (integrable_dirac (by norm_num)).smul_measure (by simp)
  have h2 : Integrable (fun x : ℝ ↦ Metric.infDist x (({-1, 1} : Finset ℝ) : Set ℝ) ^ (2 : ℝ))
      ((1 / 2 : ℝ≥0∞) • Measure.dirac 1) :=
    (integrable_dirac (by norm_num)).smul_measure (by simp)
  rw [twoPointSymmMeasure_def, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  have hz1 : Metric.infDist (-1 : ℝ) (({-1, 1} : Finset ℝ) : Set ℝ) = 0 :=
    Metric.infDist_zero_of_mem (by simp)
  have hz2 : Metric.infDist (1 : ℝ) (({-1, 1} : Finset ℝ) : Set ℝ) = 0 :=
    Metric.infDist_zero_of_mem (by simp)
  rw [hz1, hz2]
  simp

/-- With `n = 2`, `{-1, 1}` achieves zero quadratic quantization error for `twoPointSymmMeasure`. -/
theorem constrainedQuantizationError_twoPointSymmMeasure_two :
    constrainedQuantizationError 2 2 twoPointSymmMeasure Set.univ = 0 := by
  refine le_antisymm ?_ (constrainedQuantizationError_nonneg 2 2 twoPointSymmMeasure Set.univ)
  refine (constrainedQuantizationError_le (γ := {-1, 1}) (by simp) (Set.subset_univ _)
    ((Finset.card_insert_le _ _).trans (by simp))).trans_eq
    constrainedDistortion_twoPointSymmMeasure_pair

/-- `{-1, 1}` is a `2`-point unconstrained optimal quantizer for `twoPointSymmMeasure`. -/
theorem isConstrainedOptimalSet_twoPointSymmMeasure_two :
    IsConstrainedOptimalSet 2 2 twoPointSymmMeasure Set.univ {-1, 1} := by
  refine (isConstrainedOptimalSet_iff_le (by simp) (Set.subset_univ _)
    ((Finset.card_insert_le _ _).trans (by simp))).2 fun α _ _ _ ↦ ?_
  rw [constrainedDistortion_twoPointSymmMeasure_pair]
  exact constrainedDistortion_nonneg 2 twoPointSymmMeasure α

/-- The uniform probability measure on `[0, 1] ⊆ ℝ`. -/
def unitIntervalUniformMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `PaperLib.InformationTheory.unitIntervalUniformMeasure`. -/
theorem unitIntervalUniformMeasure_def :
    unitIntervalUniformMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by rfl

instance isProbabilityMeasure_unitIntervalUniformMeasure :
    IsProbabilityMeasure unitIntervalUniformMeasure := by
  refine ⟨?_⟩
  rw [unitIntervalUniformMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one]

/-- `unitIntervalUniformMeasure` has finite `p`-moment for every exponent `p : ℝ≥0∞`. -/
theorem hasFiniteMoment_unitIntervalUniformMeasure (p : ℝ≥0∞) :
    TauCeti.HasFiniteMoment p unitIntervalUniformMeasure := by
  refine TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (s := Set.Icc (0 : ℝ) 1) 0
    isCompact_Icc.isBounded ?_
  rw [unitIntervalUniformMeasure_def]
  exact ae_restrict_mem measurableSet_Icc

/-- For the uniform law on `[0, 1]`, the singleton quadratic distortion at `a` equals
`(a - 1 / 2) ^ 2 + 1 / 12`. -/
theorem constrainedDistortion_unitIntervalUniformMeasure_singleton (a : ℝ) :
    constrainedDistortion 2 unitIntervalUniformMeasure {a} = (a - 1 / 2) ^ 2 + 1 / 12 := by
  rw [constrainedDistortion_singleton, unitIntervalUniformMeasure_def,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hfun : (fun x : ℝ ↦ dist x a ^ (2 : ℝ)) = fun x : ℝ ↦ (x - a) ^ 2 := by
    ext x
    rw [Real.rpow_two, Real.dist_eq, sq_abs]
  rw [hfun, intervalIntegral.integral_comp_sub_right (fun y : ℝ ↦ y ^ 2) a]
  have hderiv : ∀ x ∈ Set.uIcc (0 - a) (1 - a),
      HasDerivAt (fun t : ℝ ↦ (1 / 3 : ℝ) * t ^ 3) (x ^ 2) x := fun x _ ↦ by
    convert (hasDerivAt_pow 3 x).const_mul (1 / 3 : ℝ) using 1
    norm_num
    ring
  have hint_pow : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) volume (0 - a) (1 - a) :=
    (continuous_pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_pow]
  ring

/-- Unconstrained `1`-point quadratic quantization error of the uniform law on `[0, 1]` is `1 / 12`.
-/
theorem constrainedQuantizationError_unitIntervalUniformMeasure_univ :
    constrainedQuantizationError 1 2 unitIntervalUniformMeasure Set.univ = 1 / 12 := by
  rw [constrainedQuantizationError_one]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, fun _ ⟨a, _, hv⟩ ↦ hv ▸ integral_nonneg fun _ ↦ by positivity⟩ ?_
    refine ⟨1 / 2, Set.mem_univ _, ?_⟩
    have hhalf := constrainedDistortion_unitIntervalUniformMeasure_singleton (1 / 2)
    rw [constrainedDistortion_singleton] at hhalf
    simpa using hhalf.symm
  · refine le_csInf ⟨1 / 12, 1 / 2, Set.mem_univ _, by
      have hhalf := constrainedDistortion_unitIntervalUniformMeasure_singleton (1 / 2)
      rw [constrainedDistortion_singleton] at hhalf
      simpa using hhalf.symm⟩ ?_
    rintro _ ⟨a, _, rfl⟩
    have ha := constrainedDistortion_unitIntervalUniformMeasure_singleton a
    rw [constrainedDistortion_singleton] at ha
    rw [ha]
    linarith [sq_nonneg (a - 1 / 2)]

/-- `{1 / 2}` is the `1`-point unconstrained optimal quantizer for the uniform law on `[0, 1]`. -/
theorem isConstrainedOptimalSet_unitIntervalUniformMeasure_univ :
    IsConstrainedOptimalSet 1 2 unitIntervalUniformMeasure Set.univ {1 / 2} := by
  refine ⟨Finset.singleton_nonempty _, Set.subset_univ _, le_rfl, ?_⟩
  rw [constrainedDistortion_unitIntervalUniformMeasure_singleton,
    constrainedQuantizationError_unitIntervalUniformMeasure_univ]
  norm_num

/-- Negative witness: `{0}` is suboptimal for the unconstrained uniform law on `[0, 1]`. -/
theorem not_isConstrainedOptimalSet_unitIntervalUniformMeasure_univ :
    ¬ IsConstrainedOptimalSet 1 2 unitIntervalUniformMeasure Set.univ {0} := by
  intro h
  have hd := h.distortion_eq
  rw [constrainedDistortion_unitIntervalUniformMeasure_singleton,
    constrainedQuantizationError_unitIntervalUniformMeasure_univ] at hd
  norm_num at hd

/-- Constrained to `[1, ∞)`, the `1`-point quadratic quantization error of the uniform law on
`[0, 1]` increases from `1 / 12` to `1 / 3`. -/
theorem constrainedQuantizationError_unitIntervalUniformMeasure_ici :
    constrainedQuantizationError 1 2 unitIntervalUniformMeasure (Set.Ici 1) = 1 / 3 := by
  rw [constrainedQuantizationError_one]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, fun _ ⟨a, _, hv⟩ ↦ hv ▸ integral_nonneg fun _ ↦ by positivity⟩ ?_
    refine ⟨1, Set.self_mem_Ici, ?_⟩
    have h1 := constrainedDistortion_unitIntervalUniformMeasure_singleton 1
    rw [constrainedDistortion_singleton] at h1
    exact (by norm_num : (1 / 3 : ℝ) = (1 - 1 / 2) ^ 2 + 1 / 12).trans h1.symm
  · refine le_csInf ⟨1 / 3, 1, Set.self_mem_Ici, by
      have h1 := constrainedDistortion_unitIntervalUniformMeasure_singleton 1
      rw [constrainedDistortion_singleton] at h1
      exact (by norm_num : (1 / 3 : ℝ) = (1 - 1 / 2) ^ 2 + 1 / 12).trans h1.symm⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    have ha_eq := constrainedDistortion_unitIntervalUniformMeasure_singleton a
    rw [constrainedDistortion_singleton] at ha_eq
    rw [ha_eq]
    have hge : (1 : ℝ) ≤ a := ha
    nlinarith

/-- `{1}` is optimal for the uniform law on `[0, 1]` when constrained to `[1, ∞)`. -/
theorem isConstrainedOptimalSet_unitIntervalUniformMeasure_ici :
    IsConstrainedOptimalSet 1 2 unitIntervalUniformMeasure (Set.Ici 1) {1} := by
  refine ⟨Finset.singleton_nonempty 1, by simp, le_rfl, ?_⟩
  rw [constrainedDistortion_unitIntervalUniformMeasure_singleton,
    constrainedQuantizationError_unitIntervalUniformMeasure_ici]
  norm_num

end RealWitnesses

end PaperLib.InformationTheory

end
