module

public import PaperLib.MeasureTheory.Measure.LocalWeakProkhorov
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Locally Finite Signed Measures and Canonical Jordan Differences

Develops boundedly finite signed measures (`MeasureTheory.LocalSignedMeasure`) via canonical
Jordan pairs `(μ⁺, μ⁻)` of mutually singular boundedly finite nonnegative measures, constructs
canonical signed differences `ofSub` via Radon–Nikodym derivatives, establishes uniqueness and
balance identities for Jordan decompositions, equips `LocalSignedMeasure X` with an additive
commutative group structure, and provides concrete non-degenerate witnesses on `ℝ`.

## Main declarations

- **Carrier, total variation, restriction, and integrals**: `MeasureTheory.LocalSignedMeasure`,
  `MeasureTheory.LocalSignedMeasure.ofMeasure`, `MeasureTheory.LocalSignedMeasure.totalVariation`,
  `MeasureTheory.LocalSignedMeasure.apply`, `MeasureTheory.LocalSignedMeasure.restrict`,
  `MeasureTheory.LocalSignedMeasure.integral`.
- **Canonical difference `ofSub`, uniqueness, and additive group structure**:
  `MeasureTheory.eq_of_mutuallySingular_of_add_eq`, `MeasureTheory.LocalSignedMeasure.ofSub`,
  `MeasureTheory.LocalSignedMeasure.ofSub_posPart_add_eq`,
  `MeasureTheory.LocalSignedMeasure.ofSub_eq_of_add_eq`,
  `MeasureTheory.LocalSignedMeasure.eq_ofSub_of_add_eq`,
  `MeasureTheory.LocalSignedMeasure.ofSub_eq_ofSub_iff`,
  `MeasureTheory.LocalSignedMeasure.instAddCommGroup`,
  `MeasureTheory.LocalSignedMeasure.add_posPart_add_eq`.
- **Concrete witnesses on `ℝ`**: `MeasureTheory.localSignedMeasure_volume_real`,
  `MeasureTheory.dirac_sub_dirac_witness_real`.
-/

public section

noncomputable section

open Bornology (IsBounded)
open Filter Function Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Locally finite signed measures, total variation, restriction, and integration -/

/-- A locally finite (boundedly finite) signed measure, represented canonically by its Jordan
decomposition `(μ⁺, μ⁻)` into mutually singular boundedly finite nonnegative measures. -/
@[ext]
structure LocalSignedMeasure (X : Type*) [Bornology X] [MeasurableSpace X] where
  /-- Positive Jordan part of the locally finite signed measure. -/
  posPart : Measure X
  /-- Negative Jordan part of the locally finite signed measure. -/
  negPart : Measure X
  /-- Bounded finiteness of the positive part. -/
  isBoundedlyFinite_posPart : IsBoundedlyFinite posPart
  /-- Bounded finiteness of the negative part. -/
  isBoundedlyFinite_negPart : IsBoundedlyFinite negPart
  /-- Mutual singularity of the positive and negative parts. -/
  mutuallySingular : posPart ⟂ₘ negPart

section MeasureCancel

variable {X : Type*} [MeasurableSpace X]

/-- Every boundedly finite measure on a pseudometric space is finite on compact sets. -/
theorem IsBoundedlyFinite.isFiniteMeasureOnCompacts [PseudoMetricSpace X] {μ : Measure X}
    (hμ : IsBoundedlyFinite μ) : IsFiniteMeasureOnCompacts μ :=
  ⟨fun _ hK ↦ hμ.measure_lt_top hK.isBounded⟩

/-- Two mutually singular pairs `(p₁, q₁)` and `(p₂, q₂)` satisfying `p₁ + q₂ = q₁ + p₂` must be
identical: `p₁ = p₂` and `q₁ = q₂`. -/
theorem eq_of_mutuallySingular_of_add_eq {p₁ q₁ p₂ q₂ : Measure X}
    (h1 : p₁ ⟂ₘ q₁) (h2 : p₂ ⟂ₘ q₂) (heq : p₁ + q₂ = q₁ + p₂) : p₁ = p₂ ∧ q₁ = q₂ := by
  have le_of_sing : ∀ {a b c d : Measure X}, a ⟂ₘ c → a + b = c + d → a ≤ d :=
    fun {a b c d} h hacd ↦ by
      have hres := congrArg (fun ν : Measure X ↦ ν.restrict h.nullSetᶜ) hacd
      simp only [Measure.restrict_add, h.restrict_compl_nullSet',
        h.restrict_compl_nullSet, zero_add] at hres
      exact (Measure.le_add_right le_rfl).trans
        ((le_of_eq hres).trans Measure.restrict_le_self)
  refine ⟨le_antisymm
    (le_of_sing h1 heq)
    (le_of_sing h2 (by rw [add_comm q₁ p₂, add_comm p₁ q₂] at heq; exact heq.symm)),
    le_antisymm
    (le_of_sing h1.symm heq.symm)
    (le_of_sing h2.symm (by rw [add_comm p₁ q₂, add_comm q₁ p₂] at heq; exact heq))⟩

private lemma measure_eq_of_add_eq_of_sigmaFinite {μ ν ξ : Measure X} [SigmaFinite ξ]
    (h : μ + ξ = ν + ξ) : μ = ν := by
  ext s hs
  let d : ℕ → Set X := disjointed (spanningSets ξ)
  have hd_meas : ∀ n, MeasurableSet (d n) :=
    fun n ↦ MeasurableSet.disjointed (measurableSet_spanningSets ξ) n
  have hs_eq : s = ⋃ n, s ∩ d n := by
    rw [← Set.inter_iUnion, iUnion_disjointed, iUnion_spanningSets, Set.inter_univ]
  have hpiece : ∀ n, μ (s ∩ d n) = ν (s ∩ d n) := fun n ↦ by
    have hfin : ξ (s ∩ d n) ≠ ⊤ := ((measure_mono (inter_subset_right.trans
      (disjointed_subset _ n))).trans_lt (measure_spanningSets_lt_top ξ n)).ne
    have heq_n := congrArg (fun ρ : Measure X ↦ ρ (s ∩ d n)) h
    simp only [add_apply] at heq_n
    rw [← ENNReal.add_sub_cancel_right hfin (a := μ (s ∩ d n)), heq_n,
      ENNReal.add_sub_cancel_right hfin]
  have hsd_disj : Pairwise (Disjoint on fun n ↦ s ∩ d n) :=
    (disjoint_disjointed _).mono fun _ _ hij ↦ hij.mono inter_subset_right inter_subset_right
  rw [hs_eq, measure_iUnion hsd_disj (fun n ↦ hs.inter (hd_meas n)),
    measure_iUnion hsd_disj (fun n ↦ hs.inter (hd_meas n))]
  simp_rw [hpiece]

private lemma eq_of_mutuallySingular_of_add_bal {p₁ q₁ p₂ q₂ a b : Measure X}
    (hs₁ : p₁ ⟂ₘ q₁) (hs₂ : p₂ ⟂ₘ q₂) [SigmaFinite a] [SigmaFinite b]
    (h₁ : p₁ + b = q₁ + a) (h₂ : p₂ + b = q₂ + a) : p₁ = p₂ ∧ q₁ = q₂ := by
  have hsum : (p₁ + q₂) + (a + b) = (q₁ + p₂) + (a + b) := by
    calc (p₁ + q₂) + (a + b) = (p₁ + b) + (q₂ + a) := by ac_rfl
      _ = (q₁ + a) + (p₂ + b) := by rw [h₁, h₂]
      _ = (q₁ + p₂) + (a + b) := by ac_rfl
  exact eq_of_mutuallySingular_of_add_eq hs₁ hs₂ (measure_eq_of_add_eq_of_sigmaFinite hsum)

private lemma withDensity_sub_rnDeriv_le (p q : Measure X) [SigmaFinite p] [SigmaFinite q] :
    (p + q).withDensity (fun x ↦ ENNReal.ofReal ((p.rnDeriv (p + q) x).toReal -
      (q.rnDeriv (p + q) x).toReal)) ≤ p := by
  have hle : (fun x ↦ ENNReal.ofReal ((p.rnDeriv (p + q) x).toReal -
      (q.rnDeriv (p + q) x).toReal)) ≤ᵐ[p + q] p.rnDeriv (p + q) := by
    filter_upwards [Measure.rnDeriv_lt_top p (p + q)] with x hx
    exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans_eq
      (ENNReal.ofReal_toReal hx.ne)
  exact (withDensity_mono hle).trans_eq
    (Measure.withDensity_rnDeriv_eq p (p + q)
      (Measure.le_add_right le_rfl).absolutelyContinuous)

end MeasureCancel

namespace LocalSignedMeasure

section Basic

variable {X : Type*} [Bornology X] [MeasurableSpace X]

/-- Embed a boundedly finite nonnegative measure as a `LocalSignedMeasure X`. -/
def ofMeasure (μ : Measure X) (hμ : IsBoundedlyFinite μ) : LocalSignedMeasure X where
  posPart := μ
  negPart := 0
  isBoundedlyFinite_posPart := hμ
  isBoundedlyFinite_negPart := .zero
  mutuallySingular := Measure.MutuallySingular.zero_right

/-- Definitional unfolding of `LocalSignedMeasure.ofMeasure`. -/
lemma ofMeasure_def (μ : Measure X) (hμ : IsBoundedlyFinite μ) :
    ofMeasure μ hμ = ⟨μ, 0, hμ, .zero, Measure.MutuallySingular.zero_right⟩ := by rfl

/-- Positive Jordan part of an embedded nonnegative measure. -/
@[simp, grind =]
lemma ofMeasure_posPart (μ : Measure X) (hμ : IsBoundedlyFinite μ) :
    (ofMeasure μ hμ).posPart = μ := by rfl

/-- Negative Jordan part of an embedded nonnegative measure. -/
@[simp, grind =]
lemma ofMeasure_negPart (μ : Measure X) (hμ : IsBoundedlyFinite μ) :
    (ofMeasure μ hμ).negPart = 0 := by rfl

/-- Injectivity of `LocalSignedMeasure.ofMeasure`. -/
theorem ofMeasure_injective {μ ν : Measure X} {hμ : IsBoundedlyFinite μ}
    {hν : IsBoundedlyFinite ν} (h : ofMeasure μ hμ = ofMeasure ν hν) : μ = ν :=
  congrArg posPart h

/-- Total variation measure `|μ| := μ⁺ + μ⁻`. -/
def totalVariation (μ : LocalSignedMeasure X) : Measure X := μ.posPart + μ.negPart

/-- Definitional unfolding of `LocalSignedMeasure.totalVariation`. -/
lemma totalVariation_def (μ : LocalSignedMeasure X) :
    μ.totalVariation = μ.posPart + μ.negPart := by rfl

/-- The total variation measure of a locally finite signed measure is boundedly finite. -/
theorem isBoundedlyFinite_totalVariation (μ : LocalSignedMeasure X) :
    IsBoundedlyFinite μ.totalVariation :=
  μ.isBoundedlyFinite_posPart.add μ.isBoundedlyFinite_negPart

/-- The positive Jordan part is bounded above by the total variation measure. -/
lemma posPart_le_totalVariation (μ : LocalSignedMeasure X) :
    μ.posPart ≤ μ.totalVariation := Measure.le_add_right le_rfl

/-- The negative Jordan part is bounded above by the total variation measure. -/
lemma negPart_le_totalVariation (μ : LocalSignedMeasure X) :
    μ.negPart ≤ μ.totalVariation := Measure.le_add_left le_rfl

/-- Total variation of an embedded nonnegative measure. -/
@[simp, grind =]
lemma totalVariation_ofMeasure (μ : Measure X) (hμ : IsBoundedlyFinite μ) :
    (ofMeasure μ hμ).totalVariation = μ := by simp [totalVariation_def]

/-- Signed set evaluation `μ(s) := μ⁺.real s - μ⁻.real s`. -/
def apply (μ : LocalSignedMeasure X) (s : Set X) : ℝ := μ.posPart.real s - μ.negPart.real s

/-- Definitional unfolding of `LocalSignedMeasure.apply`. -/
lemma apply_def (μ : LocalSignedMeasure X) (s : Set X) :
    μ.apply s = μ.posPart.real s - μ.negPart.real s := by rfl

/-- Set evaluation of an embedded nonnegative measure. -/
@[simp, grind =]
lemma apply_ofMeasure (μ : Measure X) (hμ : IsBoundedlyFinite μ) (s : Set X) :
    (ofMeasure μ hμ).apply s = μ.real s := by simp [apply_def]

/-- Signed set evaluation vanishes on the empty set. -/
@[simp, grind =]
lemma apply_empty (μ : LocalSignedMeasure X) : μ.apply ∅ = 0 := by simp [apply_def]

/-- Absolute set evaluation is bounded by total variation whenever `μ.totalVariation s ≠ ⊤`. -/
theorem abs_apply_le_totalVariation_of_ne_top (μ : LocalSignedMeasure X) {s : Set X}
    (hs : μ.totalVariation s ≠ ⊤) : |μ.apply s| ≤ μ.totalVariation.real s := by
  have hp := ne_top_of_le_ne_top hs (μ.posPart_le_totalVariation s)
  have hq := ne_top_of_le_ne_top hs (μ.negPart_le_totalVariation s)
  simp only [apply_def, totalVariation_def, Measure.real, add_apply, ENNReal.toReal_add hp hq]
  exact (abs_sub _ _).trans_eq (by
    rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg])

/-- Absolute set evaluation is bounded by total variation on every bounded set. -/
theorem abs_apply_le_totalVariation (μ : LocalSignedMeasure X) {s : Set X} (hs : IsBounded s) :
    |μ.apply s| ≤ μ.totalVariation.real s :=
  μ.abs_apply_le_totalVariation_of_ne_top (μ.isBoundedlyFinite_totalVariation.measure_ne_top hs)

/-- Finite additivity of signed set evaluation on disjoint sets of finite total variation. -/
theorem apply_union_of_ne_top (μ : LocalSignedMeasure X) {s t : Set X} (hd : Disjoint s t)
    (ht : MeasurableSet t) (hs_top : μ.totalVariation s ≠ ⊤)
    (ht_top : μ.totalVariation t ≠ ⊤) : μ.apply (s ∪ t) = μ.apply s + μ.apply t := by
  rw [apply_def, union_comm,
    measureReal_union' hd.symm ht (ne_top_of_le_ne_top ht_top (μ.posPart_le_totalVariation t))
      (ne_top_of_le_ne_top hs_top (μ.posPart_le_totalVariation s)),
    measureReal_union' hd.symm ht (ne_top_of_le_ne_top ht_top (μ.negPart_le_totalVariation t))
      (ne_top_of_le_ne_top hs_top (μ.negPart_le_totalVariation s)),
    apply_def, apply_def]
  ring

/-- Finite additivity of signed set evaluation on disjoint bounded sets. -/
theorem apply_union (μ : LocalSignedMeasure X) {s t : Set X} (hd : Disjoint s t)
    (ht : MeasurableSet t) (hs_bd : IsBounded s) (ht_bd : IsBounded t) :
    μ.apply (s ∪ t) = μ.apply s + μ.apply t :=
  μ.apply_union_of_ne_top hd ht (μ.isBoundedlyFinite_totalVariation.measure_ne_top hs_bd)
    (μ.isBoundedlyFinite_totalVariation.measure_ne_top ht_bd)

/-- Restrict a locally finite signed measure to a set `s : Set X`. -/
def restrict (μ : LocalSignedMeasure X) (s : Set X) : LocalSignedMeasure X where
  posPart := μ.posPart.restrict s
  negPart := μ.negPart.restrict s
  isBoundedlyFinite_posPart := μ.isBoundedlyFinite_posPart.restrict s
  isBoundedlyFinite_negPart := μ.isBoundedlyFinite_negPart.restrict s
  mutuallySingular := ((μ.mutuallySingular.restrict s).symm.restrict s).symm

/-- Definitional unfolding of `LocalSignedMeasure.restrict`. -/
lemma restrict_def (μ : LocalSignedMeasure X) (s : Set X) :
    μ.restrict s = ⟨μ.posPart.restrict s, μ.negPart.restrict s,
      μ.isBoundedlyFinite_posPart.restrict s, μ.isBoundedlyFinite_negPart.restrict s,
      ((μ.mutuallySingular.restrict s).symm.restrict s).symm⟩ := by rfl

/-- Positive Jordan part of a restricted signed measure. -/
@[simp, grind =]
lemma restrict_posPart (μ : LocalSignedMeasure X) (s : Set X) :
    (μ.restrict s).posPart = μ.posPart.restrict s := by rfl

/-- Negative Jordan part of a restricted signed measure. -/
@[simp, grind =]
lemma restrict_negPart (μ : LocalSignedMeasure X) (s : Set X) :
    (μ.restrict s).negPart = μ.negPart.restrict s := by rfl

/-- Total variation commutes with set restriction. -/
@[simp, grind =]
lemma totalVariation_restrict (μ : LocalSignedMeasure X) (s : Set X) :
    (μ.restrict s).totalVariation = μ.totalVariation.restrict s := by
  simp [totalVariation_def, Measure.restrict_add]

/-- Restriction to the whole space leaves a locally finite signed measure unchanged. -/
@[simp, grind =]
lemma restrict_univ (μ : LocalSignedMeasure X) :
    μ.restrict Set.univ = μ := by ext <;> simp

/-- Restriction commutes with embedding a nonnegative measure. -/
@[simp, grind =]
lemma restrict_ofMeasure (μ : Measure X) (hμ : IsBoundedlyFinite μ) (s : Set X) :
    (ofMeasure μ hμ).restrict s = ofMeasure (μ.restrict s) (hμ.restrict s) := by ext <;> simp

/-- Bochner integral of `f : X → ℝ` against a locally finite signed measure. -/
def integral (μ : LocalSignedMeasure X) (f : X → ℝ) : ℝ :=
  (∫ x, f x ∂μ.posPart) - (∫ x, f x ∂μ.negPart)

/-- Definitional unfolding of `LocalSignedMeasure.integral`. -/
lemma integral_def (μ : LocalSignedMeasure X) (f : X → ℝ) :
    μ.integral f = (∫ x, f x ∂μ.posPart) - (∫ x, f x ∂μ.negPart) := by rfl

/-- Integrating the zero function gives `0`. -/
@[simp, grind =]
lemma integral_zero_right (μ : LocalSignedMeasure X) :
    μ.integral (0 : X → ℝ) = 0 := by simp [integral_def]

/-- Signed integration respects negation of the integrand. -/
@[simp, grind =]
lemma integral_neg_right (μ : LocalSignedMeasure X) (f : X → ℝ) :
    μ.integral (-f) = -μ.integral f := by
  simp only [integral_def, Pi.neg_apply, integral_neg]
  ring

/-- Signed integration against an embedded nonnegative measure reduces to Bochner integration. -/
@[simp, grind =]
lemma integral_ofMeasure (μ : Measure X) (hμ : IsBoundedlyFinite μ) (f : X → ℝ) :
    (ofMeasure μ hμ).integral f = ∫ x, f x ∂μ := by simp [integral_def]

/-- Signed integration respects scalar multiplication of the integrand. -/
lemma integral_smul_right (μ : LocalSignedMeasure X) (c : ℝ) (f : X → ℝ) :
    μ.integral (c • f) = c * μ.integral f := by
  simp only [integral_def, Pi.smul_apply, smul_eq_mul, integral_const_mul]
  ring

/-- Additivity of signed integration in the integrand for `totalVariation`-integrable maps. -/
theorem integral_add_right (μ : LocalSignedMeasure X) {f g : X → ℝ}
    (hf : Integrable f μ.totalVariation) (hg : Integrable g μ.totalVariation) :
    μ.integral (f + g) = μ.integral f + μ.integral g := by
  rw [integral_def, Pi.add_def,
    integral_add (hf.mono_measure μ.posPart_le_totalVariation)
      (hg.mono_measure μ.posPart_le_totalVariation),
    integral_add (hf.mono_measure μ.negPart_le_totalVariation)
      (hg.mono_measure μ.negPart_le_totalVariation),
    integral_def, integral_def]
  ring

/-- Signed integration preserves differences of `totalVariation`-integrable functions. -/
theorem integral_sub_right (μ : LocalSignedMeasure X) {f g : X → ℝ}
    (hf : Integrable f μ.totalVariation) (hg : Integrable g μ.totalVariation) :
    μ.integral (f - g) = μ.integral f - μ.integral g := by
  rw [sub_eq_add_neg, μ.integral_add_right hf hg.neg, μ.integral_neg_right, sub_eq_add_neg]

/-- Triangle inequality for signed Bochner integration against total variation. -/
theorem abs_integral_le_integral_abs (μ : LocalSignedMeasure X) {f : X → ℝ}
    (hf : Integrable f μ.totalVariation) :
    |μ.integral f| ≤ ∫ x, |f x| ∂μ.totalVariation := by
  rw [integral_def, totalVariation_def,
    integral_add_measure (hf.abs.mono_measure μ.posPart_le_totalVariation)
      (hf.abs.mono_measure μ.negPart_le_totalVariation)]
  calc |(∫ x, f x ∂μ.posPart) - (∫ x, f x ∂μ.negPart)|
      ≤ ‖∫ x, f x ∂μ.posPart‖ + ‖∫ x, f x ∂μ.negPart‖ := by
          simpa [Real.norm_eq_abs] using abs_sub _ _
    _ ≤ (∫ x, ‖f x‖ ∂μ.posPart) + (∫ x, ‖f x‖ ∂μ.negPart) :=
        add_le_add (norm_integral_le_integral_norm f) (norm_integral_le_integral_norm f)
    _ = (∫ x, |f x| ∂μ.posPart) + (∫ x, |f x| ∂μ.negPart) := by
        simp [Real.norm_eq_abs]

/-- Sup-norm bound on signed integration for functions supported in a set of finite variation. -/
theorem abs_integral_le_mul_totalVariation [TopologicalSpace X] (μ : LocalSignedMeasure X)
    {f : X → ℝ} {K : Set X} {C : ℝ} (hK_meas : MeasurableSet K)
    (hK_top : μ.totalVariation K ≠ ⊤) (hf_int : Integrable f μ.totalVariation)
    (hfK : tsupport f ⊆ K) (hfC : ∀ x, |f x| ≤ C) :
    |μ.integral f| ≤ C * μ.totalVariation.real K := by
  have hdom : ∀ x, |f x| ≤ K.indicator (fun _ ↦ C) x := fun x ↦ by
    by_cases hx : x ∈ K
    · simp [hx, hfC x]
    · simp [hx, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hfK hm)]
  have hK_int : Integrable (K.indicator fun _ ↦ C) μ.totalVariation :=
    (integrableOn_const (C := C) (hs := hK_top)).integrable_indicator hK_meas
  calc |μ.integral f| ≤ ∫ x, |f x| ∂μ.totalVariation := μ.abs_integral_le_integral_abs hf_int
    _ ≤ ∫ x, K.indicator (fun _ ↦ C) x ∂μ.totalVariation := integral_mono hf_int.abs hK_int hdom
    _ = C * μ.totalVariation.real K := by
        rw [integral_indicator hK_meas, setIntegral_const, smul_eq_mul, mul_comm]

end Basic

/-! ### 2. Canonical signed difference `ofSub`, uniqueness, and additive group structure -/

section Pseudometric

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Canonical Jordan decomposition of a difference `p - q` of two boundedly finite measures. -/
def ofSub (p q : Measure X) (hp : IsBoundedlyFinite p) (hq : IsBoundedlyFinite q) :
    LocalSignedMeasure X where
  posPart := (p + q).withDensity fun x ↦
    ENNReal.ofReal ((p.rnDeriv (p + q) x).toReal - (q.rnDeriv (p + q) x).toReal)
  negPart := (p + q).withDensity fun x ↦
    ENNReal.ofReal ((q.rnDeriv (p + q) x).toReal - (p.rnDeriv (p + q) x).toReal)
  isBoundedlyFinite_posPart := by
    have _ := hp.sigmaFinite
    have _ := hq.sigmaFinite
    exact fun s hs ↦ ((withDensity_sub_rnDeriv_le p q) s).trans_lt (hp s hs)
  isBoundedlyFinite_negPart := by
    have _ := hp.sigmaFinite
    have _ := hq.sigmaFinite
    exact fun s hs ↦ ((add_comm p q ▸ withDensity_sub_rnDeriv_le q p) s).trans_lt (hq s hs)
  mutuallySingular := by
    have hf : Measurable fun x ↦
        (p.rnDeriv (p + q) x).toReal - (q.rnDeriv (p + q) x).toReal :=
      (Measure.measurable_rnDeriv p (p + q)).ennreal_toReal.sub
        (Measure.measurable_rnDeriv q (p + q)).ennreal_toReal
    simpa only [neg_sub] using withDensity_ofReal_mutuallySingular (μ := p + q) hf

/-- The positive Jordan part of `ofSub p q` is dominated by `p`. -/
lemma ofSub_posPart_le (p q : Measure X) (hp : IsBoundedlyFinite p) (hq : IsBoundedlyFinite q) :
    (ofSub p q hp hq).posPart ≤ p := by
  have _ := hp.sigmaFinite
  have _ := hq.sigmaFinite
  exact withDensity_sub_rnDeriv_le p q

/-- The negative Jordan part of `ofSub p q` is dominated by `q`. -/
lemma ofSub_negPart_le (p q : Measure X) (hp : IsBoundedlyFinite p) (hq : IsBoundedlyFinite q) :
    (ofSub p q hp hq).negPart ≤ q := by
  have _ := hp.sigmaFinite
  have _ := hq.sigmaFinite
  simpa only [ofSub, add_comm q p] using withDensity_sub_rnDeriv_le q p

/-- Total variation of `ofSub p q` is bounded above by `p + q`. -/
theorem totalVariation_ofSub_le (p q : Measure X) (hp : IsBoundedlyFinite p)
    (hq : IsBoundedlyFinite q) : (ofSub p q hp hq).totalVariation ≤ p + q :=
  add_le_add (ofSub_posPart_le p q hp hq) (ofSub_negPart_le p q hp hq)

private lemma ofReal_sub_add_ofReal_eq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal (a - b) + ENNReal.ofReal b = ENNReal.ofReal (b - a) + ENNReal.ofReal a := by
  rcases le_total a b with hab | hba
  · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hab), zero_add,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hab) ha, sub_add_cancel]
  · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hba), zero_add,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hba) hb, sub_add_cancel]

/-- Fundamental balance equation `(ofSub p q).posPart + q = (ofSub p q).negPart + p`. -/
theorem ofSub_posPart_add_eq (p q : Measure X) (hp : IsBoundedlyFinite p)
    (hq : IsBoundedlyFinite q) :
    (ofSub p q hp hq).posPart + q = (ofSub p q hp hq).negPart + p := by
  let σ : Measure X := p + q
  have _ := hp.sigmaFinite
  have _ := hq.sigmaFinite
  have _ := (hp.add hq).sigmaFinite
  have hp_meas : Measurable fun x ↦
      ENNReal.ofReal ((p.rnDeriv σ x).toReal - (q.rnDeriv σ x).toReal) :=
    ((Measure.measurable_rnDeriv p σ).ennreal_toReal.sub
      (Measure.measurable_rnDeriv q σ).ennreal_toReal).ennreal_ofReal
  have hq_meas : Measurable fun x ↦
      ENNReal.ofReal ((q.rnDeriv σ x).toReal - (p.rnDeriv σ x).toReal) :=
    ((Measure.measurable_rnDeriv q σ).ennreal_toReal.sub
      (Measure.measurable_rnDeriv p σ).ennreal_toReal).ennreal_ofReal
  have hp_eq : p = σ.withDensity fun x ↦ ENNReal.ofReal (p.rnDeriv σ x).toReal := by
    conv_lhs =>
      rw [← Measure.withDensity_rnDeriv_eq p σ
        (Measure.le_add_right le_rfl).absolutelyContinuous]
    exact withDensity_congr_ae (by
      filter_upwards [Measure.rnDeriv_lt_top p σ] with x hx
      exact (ENNReal.ofReal_toReal hx.ne).symm)
  have hq_eq : q = σ.withDensity fun x ↦ ENNReal.ofReal (q.rnDeriv σ x).toReal := by
    conv_lhs =>
      rw [← Measure.withDensity_rnDeriv_eq q σ
        (Measure.le_add_left le_rfl).absolutelyContinuous]
    exact withDensity_congr_ae (by
      filter_upwards [Measure.rnDeriv_lt_top q σ] with x hx
      exact (ENNReal.ofReal_toReal hx.ne).symm)
  change σ.withDensity (fun x ↦ ENNReal.ofReal ((p.rnDeriv σ x).toReal -
      (q.rnDeriv σ x).toReal)) + q =
    σ.withDensity (fun x ↦ ENNReal.ofReal ((q.rnDeriv σ x).toReal -
      (p.rnDeriv σ x).toReal)) + p
  conv_lhs => rhs; rw [hq_eq]
  conv_lhs => rw [← withDensity_add_left hp_meas]
  conv_rhs => rhs; rw [hp_eq]
  conv_rhs => rw [← withDensity_add_left hq_meas]
  exact congrArg σ.withDensity (funext fun x ↦
    ofReal_sub_add_ofReal_eq _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- Uniqueness of the canonical Jordan decomposition `ofSub p q`. -/
theorem ofSub_eq_of_add_eq {p q p' q' : Measure X}
    (hp : IsBoundedlyFinite p) (hq : IsBoundedlyFinite q)
    (hp' : IsBoundedlyFinite p') (hq' : IsBoundedlyFinite q')
    (hsing : p' ⟂ₘ q') (heq : p' + q = q' + p) :
    ofSub p q hp hq = ⟨p', q', hp', hq', hsing⟩ := by
  have _ := hp.sigmaFinite
  have _ := hq.sigmaFinite
  obtain ⟨hp_eq, hq_eq⟩ := eq_of_mutuallySingular_of_add_bal (ofSub p q hp hq).mutuallySingular
    hsing (ofSub_posPart_add_eq p q hp hq) heq
  ext s hs <;> simp [hp_eq, hq_eq]

/-- Recovering a locally finite signed measure as the canonical difference of its Jordan parts. -/
@[simp, grind =]
theorem ofSub_posPart_negPart (μ : LocalSignedMeasure X) :
    ofSub μ.posPart μ.negPart μ.isBoundedlyFinite_posPart μ.isBoundedlyFinite_negPart = μ :=
  ofSub_eq_of_add_eq μ.isBoundedlyFinite_posPart μ.isBoundedlyFinite_negPart
    μ.isBoundedlyFinite_posPart μ.isBoundedlyFinite_negPart μ.mutuallySingular (add_comm _ _)

/-- Characterization of equality with `ofSub p q` via the Jordan balance identity. -/
theorem eq_ofSub_of_add_eq (μ : LocalSignedMeasure X) {p q : Measure X}
    (hp : IsBoundedlyFinite p) (hq : IsBoundedlyFinite q)
    (heq : μ.posPart + q = μ.negPart + p) : μ = ofSub p q hp hq :=
  (ofSub_eq_of_add_eq hp hq μ.isBoundedlyFinite_posPart μ.isBoundedlyFinite_negPart
    μ.mutuallySingular heq).symm

/-- Equivalence criterion for canonical differences of boundedly finite measures. -/
theorem ofSub_eq_ofSub_iff {p₁ q₁ p₂ q₂ : Measure X}
    (hp₁ : IsBoundedlyFinite p₁) (hq₁ : IsBoundedlyFinite q₁)
    (hp₂ : IsBoundedlyFinite p₂) (hq₂ : IsBoundedlyFinite q₂) :
    ofSub p₁ q₁ hp₁ hq₁ = ofSub p₂ q₂ hp₂ hq₂ ↔ p₁ + q₂ = p₂ + q₁ := by
  have _ := hp₁.sigmaFinite
  have _ := hq₁.sigmaFinite
  have _ := hp₂.sigmaFinite
  have _ := hq₂.sigmaFinite
  have h1 := ofSub_posPart_add_eq p₁ q₁ hp₁ hq₁
  have h2 := ofSub_posPart_add_eq p₂ q₂ hp₂ hq₂
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hpos := congrArg posPart h
    have hneg := congrArg negPart h
    have _ := (ofSub p₁ q₁ hp₁ hq₁).isBoundedlyFinite_totalVariation.sigmaFinite
    have hsum : (p₁ + q₂) + (ofSub p₁ q₁ hp₁ hq₁).totalVariation =
        (p₂ + q₁) + (ofSub p₁ q₁ hp₁ hq₁).totalVariation := by
      calc (p₁ + q₂) + ((ofSub p₁ q₁ hp₁ hq₁).posPart + (ofSub p₁ q₁ hp₁ hq₁).negPart)
          = ((ofSub p₁ q₁ hp₁ hq₁).negPart + p₁) +
              ((ofSub p₂ q₂ hp₂ hq₂).posPart + q₂) := by rw [← hpos]; ac_rfl
        _ = ((ofSub p₁ q₁ hp₁ hq₁).posPart + q₁) +
              ((ofSub p₂ q₂ hp₂ hq₂).negPart + p₂) := by rw [h1, h2]
        _ = (p₂ + q₁) + ((ofSub p₁ q₁ hp₁ hq₁).posPart + (ofSub p₁ q₁ hp₁ hq₁).negPart) := by
            rw [← hneg]; ac_rfl
    exact measure_eq_of_add_eq_of_sigmaFinite hsum
  · have h2' : (ofSub p₂ q₂ hp₂ hq₂).posPart + q₁ = (ofSub p₂ q₂ hp₂ hq₂).negPart + p₁ := by
      have _ := (hp₂.add hq₂).sigmaFinite
      have hsum : ((ofSub p₂ q₂ hp₂ hq₂).posPart + q₁) + (p₂ + q₂) =
          ((ofSub p₂ q₂ hp₂ hq₂).negPart + p₁) + (p₂ + q₂) := by
        calc ((ofSub p₂ q₂ hp₂ hq₂).posPart + q₁) + (p₂ + q₂)
            = ((ofSub p₂ q₂ hp₂ hq₂).posPart + q₂) + (p₂ + q₁) := by ac_rfl
          _ = ((ofSub p₂ q₂ hp₂ hq₂).negPart + p₂) + (p₁ + q₂) := by rw [h2, h]
          _ = ((ofSub p₂ q₂ hp₂ hq₂).negPart + p₁) + (p₂ + q₂) := by ac_rfl
      exact measure_eq_of_add_eq_of_sigmaFinite hsum
    obtain ⟨hp_eq, hq_eq⟩ := eq_of_mutuallySingular_of_add_bal
      (ofSub p₁ q₁ hp₁ hq₁).mutuallySingular (ofSub p₂ q₂ hp₂ hq₂).mutuallySingular h1 h2'
    ext s hs <;> simp [hp_eq, hq_eq]

/-- Two locally finite signed measures are equal iff their cross-sums of Jordan parts agree. -/
theorem eq_iff_posPart_add_eq {μ ν : LocalSignedMeasure X} :
    μ = ν ↔ μ.posPart + ν.negPart = ν.posPart + μ.negPart := by
  simpa [ofSub_posPart_negPart] using ofSub_eq_ofSub_iff μ.isBoundedlyFinite_posPart
    μ.isBoundedlyFinite_negPart ν.isBoundedlyFinite_posPart ν.isBoundedlyFinite_negPart

/-- Canonical zero locally finite signed measure. -/
protected def zero : LocalSignedMeasure X :=
  ⟨0, 0, .zero, .zero, Measure.MutuallySingular.zero_left⟩

/-- Canonical negation of a locally finite signed measure. -/
protected def neg (μ : LocalSignedMeasure X) : LocalSignedMeasure X :=
  ⟨μ.negPart, μ.posPart, μ.isBoundedlyFinite_negPart,
    μ.isBoundedlyFinite_posPart, μ.mutuallySingular.symm⟩

/-- Canonical addition of two locally finite signed measures via `ofSub`. -/
protected def add (μ ν : LocalSignedMeasure X) : LocalSignedMeasure X :=
  ofSub (μ.posPart + ν.posPart) (μ.negPart + ν.negPart)
    (μ.isBoundedlyFinite_posPart.add ν.isBoundedlyFinite_posPart)
    (μ.isBoundedlyFinite_negPart.add ν.isBoundedlyFinite_negPart)

private lemma add_ofSub {p₁ q₁ p₂ q₂ : Measure X}
    (hp₁ : IsBoundedlyFinite p₁) (hq₁ : IsBoundedlyFinite q₁)
    (hp₂ : IsBoundedlyFinite p₂) (hq₂ : IsBoundedlyFinite q₂) :
    LocalSignedMeasure.add (ofSub p₁ q₁ hp₁ hq₁) (ofSub p₂ q₂ hp₂ hq₂) =
      ofSub (p₁ + p₂) (q₁ + q₂) (hp₁.add hp₂) (hq₁.add hq₂) := by
  rw [LocalSignedMeasure.add, ofSub_eq_ofSub_iff]
  have h1 := ofSub_posPart_add_eq p₁ q₁ hp₁ hq₁
  have h2 := ofSub_posPart_add_eq p₂ q₂ hp₂ hq₂
  calc ((ofSub p₁ q₁ hp₁ hq₁).posPart + (ofSub p₂ q₂ hp₂ hq₂).posPart) + (q₁ + q₂)
      = ((ofSub p₁ q₁ hp₁ hq₁).posPart + q₁) + ((ofSub p₂ q₂ hp₂ hq₂).posPart + q₂) := by ac_rfl
    _ = ((ofSub p₁ q₁ hp₁ hq₁).negPart + p₁) + ((ofSub p₂ q₂ hp₂ hq₂).negPart + p₂) := by
        rw [h1, h2]
    _ = (p₁ + p₂) + ((ofSub p₁ q₁ hp₁ hq₁).negPart + (ofSub p₂ q₂ hp₂ hq₂).negPart) := by ac_rfl

/-- Additive commutative group structure on locally finite signed measures. -/
instance instAddCommGroup : AddCommGroup (LocalSignedMeasure X) where
  add := LocalSignedMeasure.add
  zero := LocalSignedMeasure.zero
  neg := LocalSignedMeasure.neg
  sub μ ν := LocalSignedMeasure.add μ (LocalSignedMeasure.neg ν)
  nsmul := @nsmulRec _ ⟨LocalSignedMeasure.zero⟩ ⟨LocalSignedMeasure.add⟩
  zsmul := @zsmulRec _ ⟨LocalSignedMeasure.zero⟩ ⟨LocalSignedMeasure.add⟩
    ⟨LocalSignedMeasure.neg⟩ (@nsmulRec _ ⟨LocalSignedMeasure.zero⟩ ⟨LocalSignedMeasure.add⟩)
  add_assoc μ ν ρ := by
    change LocalSignedMeasure.add (LocalSignedMeasure.add μ ν) ρ =
      LocalSignedMeasure.add μ (LocalSignedMeasure.add ν ρ)
    conv_lhs =>
      rw [← ofSub_posPart_negPart μ, ← ofSub_posPart_negPart ν, ← ofSub_posPart_negPart ρ]
    conv_rhs =>
      rw [← ofSub_posPart_negPart μ, ← ofSub_posPart_negPart ν, ← ofSub_posPart_negPart ρ]
    simp only [add_ofSub, ofSub_eq_ofSub_iff]
    ac_rfl
  zero_add μ := by
    change LocalSignedMeasure.add LocalSignedMeasure.zero μ = μ
    exact ofSub_eq_of_add_eq _ _ μ.isBoundedlyFinite_posPart μ.isBoundedlyFinite_negPart
      μ.mutuallySingular (by simp [LocalSignedMeasure.zero, add_comm])
  add_zero μ := by
    change LocalSignedMeasure.add μ LocalSignedMeasure.zero = μ
    exact ofSub_eq_of_add_eq _ _ μ.isBoundedlyFinite_posPart μ.isBoundedlyFinite_negPart
      μ.mutuallySingular (by simp [LocalSignedMeasure.zero, add_comm])
  neg_add_cancel μ := by
    change LocalSignedMeasure.add (LocalSignedMeasure.neg μ) μ = LocalSignedMeasure.zero
    exact ofSub_eq_of_add_eq _ _ .zero .zero Measure.MutuallySingular.zero_left
      (by simp [LocalSignedMeasure.neg, add_comm])
  add_comm μ ν := by
    change LocalSignedMeasure.add μ ν = LocalSignedMeasure.add ν μ
    simp only [LocalSignedMeasure.add, add_comm]
  sub_eq_add_neg _ _ := by rfl

/-- Definitional unfolding of addition of locally finite signed measures. -/
lemma add_def (μ ν : LocalSignedMeasure X) :
    μ + ν = ofSub (μ.posPart + ν.posPart) (μ.negPart + ν.negPart)
      (μ.isBoundedlyFinite_posPart.add ν.isBoundedlyFinite_posPart)
      (μ.isBoundedlyFinite_negPart.add ν.isBoundedlyFinite_negPart) := by rfl

/-- Balance equation for the sum of two locally finite signed measures. -/
theorem add_posPart_add_eq (μ ν : LocalSignedMeasure X) :
    (μ + ν).posPart + (μ.negPart + ν.negPart) =
      (μ + ν).negPart + (μ.posPart + ν.posPart) := by
  rw [add_def]
  exact ofSub_posPart_add_eq (μ.posPart + ν.posPart) (μ.negPart + ν.negPart)
    (μ.isBoundedlyFinite_posPart.add ν.isBoundedlyFinite_posPart)
    (μ.isBoundedlyFinite_negPart.add ν.isBoundedlyFinite_negPart)

/-- Positive Jordan part of the zero signed measure. -/
@[simp, grind =]
lemma zero_posPart : (0 : LocalSignedMeasure X).posPart = 0 := by rfl

/-- Negative Jordan part of the zero signed measure. -/
@[simp, grind =]
lemma zero_negPart : (0 : LocalSignedMeasure X).negPart = 0 := by rfl

/-- Positive Jordan part of `-μ`. -/
@[simp, grind =]
lemma neg_posPart (μ : LocalSignedMeasure X) : (-μ).posPart = μ.negPart := by rfl

/-- Negative Jordan part of `-μ`. -/
@[simp, grind =]
lemma neg_negPart (μ : LocalSignedMeasure X) : (-μ).negPart = μ.posPart := by rfl

/-- Total variation of the zero signed measure vanishes. -/
@[simp, grind =]
lemma totalVariation_zero : (0 : LocalSignedMeasure X).totalVariation = 0 := by
  simp [totalVariation_def]

/-- Total variation is invariant under negation. -/
@[simp, grind =]
lemma totalVariation_neg (μ : LocalSignedMeasure X) :
    (-μ).totalVariation = μ.totalVariation := by simp [totalVariation_def, add_comm]

/-- A locally finite signed measure has zero total variation if and only if it is `0`. -/
@[simp, grind =]
theorem totalVariation_eq_zero_iff {μ : LocalSignedMeasure X} :
    μ.totalVariation = 0 ↔ μ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ totalVariation_zero⟩
  have h0 : ∀ s : Set X, μ.posPart s + μ.negPart s = 0 := fun s ↦ by
    simpa [totalVariation_def, add_apply] using congrArg (fun ν : Measure X ↦ ν s) h
  ext s hs <;> simp [(add_eq_zero.mp (h0 s)).1, (add_eq_zero.mp (h0 s)).2]

/-- Set evaluation of the zero signed measure vanishes identically. -/
@[simp, grind =]
lemma apply_zero (s : Set X) : (0 : LocalSignedMeasure X).apply s = 0 := by simp [apply_def]

/-- Set evaluation of `-μ` is the negative of set evaluation of `μ`. -/
@[simp, grind =]
lemma apply_neg (μ : LocalSignedMeasure X) (s : Set X) :
    (-μ).apply s = -μ.apply s := by simp [apply_def]

/-- Restricting the zero signed measure yields `0`. -/
@[simp, grind =]
lemma restrict_zero (s : Set X) : (0 : LocalSignedMeasure X).restrict s = 0 := by ext <;> simp

/-- Restriction commutes with negation of a locally finite signed measure. -/
@[simp, grind =]
lemma restrict_neg (μ : LocalSignedMeasure X) (s : Set X) :
    (-μ).restrict s = -(μ.restrict s) := by ext <;> rfl

/-- Restricting to the empty set yields the zero signed measure. -/
@[simp, grind =]
lemma restrict_empty (μ : LocalSignedMeasure X) : μ.restrict ∅ = 0 := by ext <;> simp

/-- Signed integration against the zero signed measure vanishes. -/
@[simp, grind =]
lemma integral_zero_left (f : X → ℝ) :
    (0 : LocalSignedMeasure X).integral f = 0 := by simp [integral_def]

/-- Signed integration against `-μ` is the negative of integration against `μ`. -/
@[simp, grind =]
lemma integral_neg_left (μ : LocalSignedMeasure X) (f : X → ℝ) :
    (-μ).integral f = -μ.integral f := by simp [integral_def]

/-- Additivity of canonical differences `ofSub`. -/
theorem ofSub_add_ofSub {p₁ q₁ p₂ q₂ : Measure X}
    (hp₁ : IsBoundedlyFinite p₁) (hq₁ : IsBoundedlyFinite q₁)
    (hp₂ : IsBoundedlyFinite p₂) (hq₂ : IsBoundedlyFinite q₂) :
    ofSub p₁ q₁ hp₁ hq₁ + ofSub p₂ q₂ hp₂ hq₂ =
      ofSub (p₁ + p₂) (q₁ + q₂) (hp₁.add hp₂) (hq₁.add hq₂) := add_ofSub hp₁ hq₁ hp₂ hq₂

/-- Embedding boundedly finite nonnegative measures is additive. -/
@[simp, grind =]
theorem ofMeasure_add (p q : Measure X) (hp : IsBoundedlyFinite p) (hq : IsBoundedlyFinite q) :
    ofMeasure p hp + ofMeasure q hq = ofMeasure (p + q) (hp.add hq) := by
  rw [add_def]
  exact ofSub_eq_of_add_eq (hp.add hq) _ (hp.add hq) .zero Measure.MutuallySingular.zero_right
    (by simp)

/-- Difference of embedded nonnegative measures equals their canonical difference `ofSub`. -/
theorem ofMeasure_sub_ofMeasure (p q : Measure X) (hp : IsBoundedlyFinite p)
    (hq : IsBoundedlyFinite q) : ofMeasure p hp - ofMeasure q hq = ofSub p q hp hq := by
  rw [sub_eq_add_neg, add_def]
  simp [ofMeasure_posPart, ofMeasure_negPart]

/-- Subadditivity of total variation under addition. -/
theorem totalVariation_add_le (μ ν : LocalSignedMeasure X) :
    (μ + ν).totalVariation ≤ μ.totalVariation + ν.totalVariation :=
  (totalVariation_ofSub_le (μ.posPart + ν.posPart) (μ.negPart + ν.negPart)
    (μ.isBoundedlyFinite_posPart.add ν.isBoundedlyFinite_posPart)
    (μ.isBoundedlyFinite_negPart.add ν.isBoundedlyFinite_negPart)).trans_eq
    (by simp only [totalVariation_def]; ac_rfl)

/-- Subadditivity of total variation under subtraction. -/
theorem totalVariation_sub_le (μ ν : LocalSignedMeasure X) :
    (μ - ν).totalVariation ≤ μ.totalVariation + ν.totalVariation := by
  rw [sub_eq_add_neg]
  exact (totalVariation_add_le μ (-ν)).trans_eq (by simp)

end Pseudometric

end LocalSignedMeasure

/-! ### 3. Concrete witnesses on `ℝ` -/

section Witnesses

/-- Infinite-mass `LocalSignedMeasure ℝ` from Lebesgue volume. -/
theorem localSignedMeasure_volume_real :
    ∃ μ : LocalSignedMeasure ℝ, μ.totalVariation Set.univ = ∞ ∧ μ.apply (Set.Icc 0 1) = 1 := by
  have hvol : IsBoundedlyFinite (volume : Measure ℝ) := fun s hs ↦ by
    obtain ⟨R, hR⟩ := isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hs
    refine (measure_mono hR).trans_lt ?_
    rw [Real.closedBall_eq_Icc, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  exact ⟨LocalSignedMeasure.ofMeasure volume hvol, by simp, by simp [Real.volume_real_Icc]⟩

/-- Nonzero signed measure `δ₁ - δ_{-1}` on `ℝ` with nontrivial positive and negative parts. -/
theorem dirac_sub_dirac_witness_real :
    let μ : LocalSignedMeasure ℝ :=
      LocalSignedMeasure.ofMeasure (Measure.dirac 1) (.dirac 1) -
        LocalSignedMeasure.ofMeasure (Measure.dirac (-1)) (.dirac (-1))
    μ.posPart = Measure.dirac 1 ∧ μ.negPart = Measure.dirac (-1) ∧
      μ.totalVariation Set.univ = 2 ∧ μ.apply {1} = 1 ∧ μ.apply {-1} = -1 ∧ μ ≠ 0 := by
  intro μ
  have hsing : Measure.dirac (1 : ℝ) ⟂ₘ Measure.dirac (-1 : ℝ) := by
    refine ⟨{-1}, measurableSet_singleton _, ?_, ?_⟩
    · have hne : (1 : ℝ) ≠ -1 := by norm_num
      simp [Measure.dirac_apply' _ (measurableSet_singleton (-1 : ℝ)), hne]
    · simp [Measure.dirac_apply' _ (measurableSet_singleton (-1 : ℝ)).compl]
  have hμ_eq : μ = ⟨Measure.dirac 1, Measure.dirac (-1), .dirac 1, .dirac (-1), hsing⟩ := by
    dsimp only [μ]
    rw [LocalSignedMeasure.ofMeasure_sub_ofMeasure]
    exact LocalSignedMeasure.ofSub_eq_of_add_eq (.dirac 1) (.dirac (-1)) (.dirac 1) (.dirac (-1))
      hsing (add_comm _ _)
  have hpos : μ.posPart = Measure.dirac 1 := congrArg LocalSignedMeasure.posPart hμ_eq
  have hneg : μ.negPart = Measure.dirac (-1) := congrArg LocalSignedMeasure.negPart hμ_eq
  have htv : μ.totalVariation Set.univ = 2 := by
    rw [LocalSignedMeasure.totalVariation_def, hpos, hneg, add_apply]
    norm_num
  have ha1 : μ.apply {1} = 1 := by
    have hne : (-1 : ℝ) ≠ 1 := by norm_num
    rw [LocalSignedMeasure.apply_def, hpos, hneg, measureReal_def, measureReal_def]
    simp [Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ)), hne]
  have ha2 : μ.apply {-1} = -1 := by
    have hne : (1 : ℝ) ≠ -1 := by norm_num
    rw [LocalSignedMeasure.apply_def, hpos, hneg, measureReal_def, measureReal_def]
    simp [Measure.dirac_apply' _ (measurableSet_singleton (-1 : ℝ)), hne]
  exact ⟨hpos, hneg, htv, ha1, ha2, fun h0 ↦ by
    have := congrArg (fun ν : LocalSignedMeasure ℝ ↦ ν.apply {1}) h0
    simp [ha1] at this⟩

end Witnesses

end MeasureTheory
