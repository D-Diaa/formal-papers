module

public import PaperLib.Probability.PointProcess.Determinantal.Projection

import Mathlib.MeasureTheory.Measure.Count

/-!
# Discrete Finite-Set Projection Determinantal Point Processes

This module specializes metric-space projection determinantal point processes to finite base sets
`ι` equipped with counting measure `Measure.count`:

- **Discrete projection DPP laws** (`ProbabilityTheory.dppFinsetOfTuple`,
  `ProbabilityTheory.dppFinsetMeasure`): pushing `dppTupleMeasure Measure.count φ` forward along
  `Finset.univ.image` to `Finset ι`, giving unit mass (`isProbabilityMeasure_dppFinsetMeasure`)
  and exact almost-sure cardinality `p` (`ae_card_dppFinsetMeasure_eq`).
- **Marginal subset inclusion identity** (`ProbabilityTheory.dppTupleMeasure_count_subset_prob`,
  `ProbabilityTheory.dppFinsetMeasure_subset_prob`): for any subset `A : Finset ι`,
  `P(A ⊆ S) = det (K(a, b))_{a, b ∈ A}` unconditionally from the `|A|`-point correlation identity.
- **Discrete linear-statistic mean and variance**
  (`ProbabilityTheory.integral_sum_dppFinsetMeasure`,
  `ProbabilityTheory.variance_sum_dppFinsetMeasure`): exact formulas for `∑ i ∈ S, f i` with
  mean `∑ t, f t * (dppTupleKernel φ t t).re` and variance
  `(1 / 2) * ∑ t, ∑ s, (f t - f s) ^ 2 * (dppTupleKernel φ t s).re ^ 2`.

## Main declarations

- `ProbabilityTheory.dppFinsetOfTuple`, `ProbabilityTheory.dppFinsetOfTuple_def`.
- `ProbabilityTheory.dppFinsetMeasure`, `ProbabilityTheory.dppFinsetMeasure_def`.
- `ProbabilityTheory.isProbabilityMeasure_dppFinsetMeasure`,
  `ProbabilityTheory.ae_card_dppFinsetMeasure_eq`.
- `ProbabilityTheory.dppTupleMeasure_count_subset_prob`,
  `ProbabilityTheory.dppFinsetMeasure_subset_prob`.
- `ProbabilityTheory.integral_sum_dppFinsetMeasure`,
  `ProbabilityTheory.variance_sum_dppFinsetMeasure`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

section DiscreteProjectionDPP

private lemma count_fintype_eq_sum_dirac {ι : Type*} [Fintype ι] [MeasurableSpace ι] :
    (Measure.count : Measure ι) = ∑ i : ι, Measure.dirac i := by
  ext s hs
  classical
  rw [Measure.count_apply hs, _root_.sum_apply]
  have hfin : s.Finite := Set.toFinite s
  rw [hfin.encard_eq_coe_toFinset_card]
  have hsum : (∑ i : ι, Measure.dirac i s) = ∑ i : ι, if i ∈ s then (1 : ℝ≥0∞) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.dirac_apply' _ hs]
    by_cases hi : i ∈ s <;> simp [hi]
  have hfilt : hfin.toFinset = Finset.univ.filter (fun i : ι ↦ i ∈ s) := by
    ext i; simp
  have hcard : (hfin.toFinset.card : ℝ≥0∞) = ∑ i : ι, if i ∈ s then (1 : ℝ≥0∞) else 0 := by
    rw [hfilt, Finset.card_filter, Nat.cast_sum (R := ℝ≥0∞)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ s <;> simp [hi]
  rw [hsum, ← hcard]
  simp only [ENat.toENNReal_coe]

private lemma integral_count_fintype {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (f : ι → ℝ) :
    ∫ t : ι, f t ∂Measure.count = ∑ t : ι, f t := by
  rw [count_fintype_eq_sum_dirac,
    integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp))]
  simp only [integral_dirac]

private lemma integrable_count_fintype {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (f : ι → ℝ) :
    Integrable f (Measure.count : Measure ι) := by
  let _ := Fintype.ofFinite ι
  rw [count_fintype_eq_sum_dirac]
  exact integrable_finsetSum_measure.mpr fun _ _ ↦ integrable_dirac (by simp)

private lemma dppTupleKernel_re_reproducing_count {ι : Type*} [Fintype ι]
    {p : ℕ} {φ : Fin p → ι → ℝ}
    (hortho : ∀ i j, ∑ t : ι, φ i t * φ j t = if i = j then 1 else 0) (x y : ι) :
    ∑ z : ι, (dppTupleKernel φ x z).re * (dppTupleKernel φ z y).re =
      (dppTupleKernel φ x y).re := by
  simp only [dppTupleKernel_apply]
  calc ∑ z : ι, (∑ i : Fin p, φ i x * φ i z) * (∑ j : Fin p, φ j z * φ j y)
      = ∑ i : Fin p, ∑ j : Fin p, (φ i x * φ j y) * ∑ z : ι, φ i z * φ j z := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
    _ = ∑ i : Fin p, ∑ j : Fin p, (φ i x * φ j y) * (if i = j then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hortho i j]
    _ = ∑ k : Fin p, φ k x * φ k y := by simp

/-- Image finset `{x 0, ..., x (p-1)} : Finset ι` of an ordered `p`-tuple `x : Fin p → ι`. -/
@[expose] def dppFinsetOfTuple {ι : Type*} [DecidableEq ι] {p : ℕ} (x : Fin p → ι) : Finset ι :=
  Finset.univ.image x

theorem dppFinsetOfTuple_def {ι : Type*} [DecidableEq ι] {p : ℕ} (x : Fin p → ι) :
    dppFinsetOfTuple x = Finset.univ.image x :=
  rfl

private lemma measurable_dppFinsetOfTuple {ι : Type*} [Finite ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace (Finset ι)] {p : ℕ} :
    Measurable (dppFinsetOfTuple (ι := ι) (p := p)) := by
  intro s _
  exact (Set.toFinite (dppFinsetOfTuple ⁻¹' s)).measurableSet

private lemma measurable_pi_discrete {ι β : Type*} [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] [MeasurableSpace β] {p : ℕ} (f : (Fin p → ι) → β) :
    Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

/-- Discrete finite-set projection DPP law on `Finset ι` obtained by pushing forward
`dppTupleMeasure Measure.count φ` along `dppFinsetOfTuple`. -/
@[expose] def dppFinsetMeasure {ι : Type*} [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSpace (Finset ι)] {p : ℕ} (φ : Fin p → ι → ℝ) : Measure (Finset ι) :=
  (dppTupleMeasure Measure.count φ).map dppFinsetOfTuple

theorem dppFinsetMeasure_def {ι : Type*} [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSpace (Finset ι)] {p : ℕ} (φ : Fin p → ι → ℝ) :
    dppFinsetMeasure φ = (dppTupleMeasure Measure.count φ).map dppFinsetOfTuple :=
  rfl

/-- `dppFinsetMeasure φ` is a probability measure whenever `φ` is orthonormal under counting sum. -/
theorem isProbabilityMeasure_dppFinsetMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace (Finset ι)] {p : ℕ}
    {φ : Fin p → ι → ℝ} (hortho : ∀ i j, ∑ t : ι, φ i t * φ j t = if i = j then 1 else 0) :
    IsProbabilityMeasure (dppFinsetMeasure φ) := by
  have hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) (Measure.count : Measure ι) :=
    fun i j ↦ integrable_count_fintype _
  have ho : ∀ i j, ∫ t, φ i t * φ j t ∂(Measure.count : Measure ι) = if i = j then 1 else 0 :=
    fun i j ↦ by rw [integral_count_fintype, hortho i j]
  have : IsProbabilityMeasure (dppTupleMeasure Measure.count φ) :=
    isProbabilityMeasure_dppTupleMeasure hφ ho
  exact ⟨by
    rw [dppFinsetMeasure_def,
      Measure.map_apply measurable_dppFinsetOfTuple MeasurableSet.univ,
      preimage_univ, measure_univ]⟩

/-- Almost every finite set drawn from `dppFinsetMeasure φ` has cardinality exactly `p`. -/
theorem ae_card_dppFinsetMeasure_eq {ι : Type*} [Finite ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace (Finset ι)]
    [DiscreteMeasurableSpace (Finset ι)] {p : ℕ} (φ : Fin p → ι → ℝ) :
    ∀ᵐ S ∂(dppFinsetMeasure φ), S.card = p := by
  rw [dppFinsetMeasure_def,
    ae_map_iff measurable_dppFinsetOfTuple.aemeasurable (MeasurableSet.of_discrete)]
  filter_upwards [ae_injective_dppTupleMeasure fun _ ↦ Measurable.of_discrete] with x hx
  rw [dppFinsetOfTuple_def, Finset.card_image_of_injective _ hx, Finset.card_fin]

/-- **Tuple marginal subset-inclusion formula** for finite projection DPPs: for any `A : Finset ι`,
the `dppTupleMeasure Measure.count φ`-probability that `A ⊆ Finset.univ.image x` equals
`det (dppTupleKernel φ a b).re` for `a, b ∈ A`. -/
theorem dppTupleMeasure_count_subset_prob {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {p : ℕ} {φ : Fin p → ι → ℝ}
    (hortho : ∀ i j, ∑ t : ι, φ i t * φ j t = if i = j then 1 else 0) (A : Finset ι) :
    (dppTupleMeasure Measure.count φ).real {x : Fin p → ι | A ⊆ Finset.univ.image x} =
      (Matrix.of fun a b : A ↦ (dppTupleKernel φ a.1 b.1).re).det := by
  classical
  let n := A.card
  let eA : Fin n ≃ A := A.equivFin.symm
  let y₀ : Fin n → ι := fun a ↦ (eA a).1
  let g : (Fin n → ι) → ℝ := fun y ↦ if y = y₀ then 1 else 0
  have hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) (Measure.count : Measure ι) :=
    fun i j ↦ integrable_count_fintype _
  have ho : ∀ i j, ∫ t, φ i t * φ j t ∂(Measure.count : Measure ι) = if i = j then 1 else 0 :=
    fun i j ↦ by rw [integral_count_fintype, hortho i j]
  have hind_eq : ∀ᵐ x ∂(dppTupleMeasure Measure.count φ),
      {x' : Fin p → ι | A ⊆ Finset.univ.image x'}.indicator (fun _ ↦ (1 : ℝ)) x =
        ∑ e : Fin n ↪ Fin p, g (fun a ↦ x (e a)) := by
    filter_upwards [ae_injective_dppTupleMeasure fun _ ↦ Measurable.of_discrete] with x hx
    by_cases hsub : A ⊆ Finset.univ.image x
    · rw [indicator_of_mem (show x ∈ {x' : Fin p → ι | A ⊆ Finset.univ.image x'} from hsub)]
      have hex : ∃! e : Fin n ↪ Fin p, (fun a ↦ x (e a)) = y₀ := by
        have hch : ∀ a : Fin n, ∃ j : Fin p, x j = y₀ a := fun a ↦ by
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hsub (eA a).2)
          exact ⟨j, hj⟩
        choose f hf using hch
        have hfinj : Function.Injective f := fun a b hab ↦ by
          have hxy : y₀ a = y₀ b := by rw [← hf a, ← hf b, hab]
          exact eA.injective (Subtype.ext hxy)
        refine ⟨⟨f, hfinj⟩, funext hf, fun e' he' ↦ ?_⟩
        exact Function.Embedding.ext fun a ↦ hx ((congrFun he' a).trans (hf a).symm)
      obtain ⟨e₀, he₀, he₀_uniq⟩ := hex
      rw [Finset.sum_eq_single e₀]
      · simp [g, he₀]
      · intro e _ hne
        have hne' : (fun a ↦ x (e a)) ≠ y₀ := fun h ↦ hne (he₀_uniq e h)
        simp [g, hne']
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · rw [indicator_of_notMem (show x ∉ {x' : Fin p → ι | A ⊆ Finset.univ.image x'} from hsub)]
      symm
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hne : (fun a ↦ x (e a)) ≠ y₀ := by
        intro heq
        apply hsub
        intro z hz
        let a := eA.symm ⟨z, hz⟩
        refine Finset.mem_image.mpr ⟨e a, Finset.mem_univ _, ?_⟩
        have := congrFun heq a
        simpa [y₀, a] using this
      simp [g, hne]
  have hprob : (dppTupleMeasure Measure.count φ).real {x' : Fin p → ι | A ⊆ Finset.univ.image x'} =
      ∫ x : Fin p → ι,
        {x' : Fin p → ι | A ⊆ Finset.univ.image x'}.indicator (fun _ ↦ (1 : ℝ)) x
        ∂(dppTupleMeasure Measure.count φ) := by
    change _ = ∫ x : Fin p → ι,
      {x' : Fin p → ι | A ⊆ Finset.univ.image x'}.indicator (1 : (Fin p → ι) → ℝ) x
      ∂(dppTupleMeasure Measure.count φ)
    rw [integral_indicator_one ((Set.toFinite _).measurableSet)]
  rw [hprob, integral_congr_ae hind_eq,
    integral_sum_emb_dppTupleMeasure (fun _ ↦ Measurable.of_discrete) hφ ho
      (measurable_pi_discrete g) ⟨1, fun y ↦ by dsimp [g]; split_ifs <;> norm_num⟩]
  have hfn : (fun y : Fin n → ι ↦ g y *
        (Matrix.of fun a b : Fin n ↦ (dppTupleKernel φ (y a) (y b)).re).det) =
      ({y₀} : Set (Fin n → ι)).indicator
        (fun _ ↦ (Matrix.of fun a b : Fin n ↦ (dppTupleKernel φ (y₀ a) (y₀ b)).re).det) := by
    ext y
    by_cases hy : y = y₀
    · subst hy; simp [g]
    · simp [g, hy]
  rw [hfn, integral_indicator_const _ (MeasurableSet.singleton y₀), measureReal_def,
    show ({y₀} : Set (Fin n → ι)) = Set.univ.pi (fun a ↦ {y₀ a}) by
      ext y; simp [funext_iff],
    Measure.pi_pi]
  have hpi1 : (∏ a : Fin n, (Measure.count : Measure ι) {y₀ a}) = 1 := by
    refine Finset.prod_eq_one fun a _ ↦ ?_
    rw [Measure.count_singleton]
  rw [hpi1, ENNReal.toReal_one, one_smul]
  have hreidx : (Matrix.of fun a b : Fin n ↦ (dppTupleKernel φ (y₀ a) (y₀ b)).re) =
      Matrix.reindex eA.symm eA.symm
        (Matrix.of fun a b : A ↦ (dppTupleKernel φ a.1 b.1).re) := by
    ext a b
    simp [y₀]
  rw [hreidx, Matrix.det_reindex_self]

/-- **Discrete subset-inclusion probability for `dppFinsetMeasure φ`**: for any subset
`A : Finset ι`, `P(A ⊆ S) = det (dppTupleKernel φ a b).re` for `a, b ∈ A`. -/
theorem dppFinsetMeasure_subset_prob {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace (Finset ι)]
    [DiscreteMeasurableSpace (Finset ι)] {p : ℕ} {φ : Fin p → ι → ℝ}
    (hortho : ∀ i j, ∑ t : ι, φ i t * φ j t = if i = j then 1 else 0) (A : Finset ι) :
    (dppFinsetMeasure φ).real {S : Finset ι | A ⊆ S} =
      (Matrix.of fun a b : A ↦ (dppTupleKernel φ a.1 b.1).re).det := by
  rw [dppFinsetMeasure_def, measureReal_def,
    Measure.map_apply (Measurable.of_discrete) (MeasurableSet.of_discrete), ← measureReal_def]
  exact dppTupleMeasure_count_subset_prob hortho A

/-- **Expectation of a discrete linear statistic `∑ i ∈ S, f i`** under `dppFinsetMeasure φ`. -/
theorem integral_sum_dppFinsetMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace (Finset ι)]
    [DiscreteMeasurableSpace (Finset ι)] {p : ℕ} {φ : Fin p → ι → ℝ}
    (hortho : ∀ i j, ∑ t : ι, φ i t * φ j t = if i = j then 1 else 0) (f : ι → ℝ) :
    ∫ S : Finset ι, (∑ i ∈ S, f i) ∂(dppFinsetMeasure φ) =
      ∑ t : ι, f t * (dppTupleKernel φ t t).re := by
  have hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) (Measure.count : Measure ι) :=
    fun i j ↦ integrable_count_fintype _
  have ho : ∀ i j, ∫ t, φ i t * φ j t ∂(Measure.count : Measure ι) = if i = j then 1 else 0 :=
    fun i j ↦ by rw [integral_count_fintype, hortho i j]
  rw [dppFinsetMeasure_def,
    integral_map (Measurable.of_discrete).aemeasurable
      (Measurable.of_discrete).aestronglyMeasurable]
  have hae : (fun x : Fin p → ι ↦ ∑ i ∈ dppFinsetOfTuple x, f i) =ᵐ[
      dppTupleMeasure Measure.count φ]
      fun x ↦ ∑ e : Fin 1 ↪ Fin p, f (x (e 0)) := by
    filter_upwards [ae_injective_dppTupleMeasure fun _ ↦ Measurable.of_discrete] with x hx
    rw [dppFinsetOfTuple_def, Finset.sum_image (fun a _ b _ h ↦ hx h)]
    let equiv1 : (Fin 1 ↪ Fin p) ≃ Fin p :=
      { toFun := fun e ↦ e 0
        invFun := fun k ↦ ⟨fun _ ↦ k, fun a b _ ↦ Subsingleton.elim a b⟩
        left_inv := fun e ↦ by ext i; fin_cases i; rfl
        right_inv := fun _ ↦ rfl }
    exact (Fintype.sum_equiv equiv1 _ _ fun _ ↦ rfl).symm
  rw [integral_congr_ae hae]
  let C : ℝ := ∑ t : ι, |f t|
  have hC : ∀ y : Fin 1 → ι, |f (y 0)| ≤ C := fun y ↦
    Finset.single_le_sum (f := fun t : ι ↦ |f t|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (y 0))
  rw [integral_sum_emb_dppTupleMeasure (fun _ ↦ Measurable.of_discrete) hφ ho
    (measurable_pi_discrete _) ⟨C, hC⟩]
  have hdet (y : Fin 1 → ι) :
      (Matrix.of fun a b : Fin 1 ↦ (dppTupleKernel φ (y a) (y b)).re).det =
        (dppTupleKernel φ (y 0) (y 0)).re :=
    Matrix.det_fin_one _
  simp_rw [hdet]
  have hmp := (measurePreserving_funUnique (Measure.count : Measure ι) (Fin 1)).integral_comp
    (MeasurableEquiv.funUnique (Fin 1) ι).measurableEmbedding
    (fun t : ι ↦ f t * (dppTupleKernel φ t t).re)
  simp only [MeasurableEquiv.funUnique_apply] at hmp
  rw [show (default : Fin 1) = 0 from Subsingleton.elim _ _] at hmp
  exact hmp.trans (integral_count_fintype _)

/-- **Variance of a discrete linear statistic `∑ i ∈ S, f i`** under `dppFinsetMeasure φ`:
`Var(∑ i ∈ S, f i) = (1 / 2) * ∑ t, ∑ s, (f t - f s) ^ 2 * (dppTupleKernel φ t s).re ^ 2`. -/
theorem variance_sum_dppFinsetMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace (Finset ι)]
    [DiscreteMeasurableSpace (Finset ι)] {p : ℕ} {φ : Fin p → ι → ℝ}
    (hortho : ∀ i j, ∑ t : ι, φ i t * φ j t = if i = j then 1 else 0) (f : ι → ℝ) :
    variance (fun S : Finset ι ↦ ∑ i ∈ S, f i) (dppFinsetMeasure φ) =
      (1 / 2 : ℝ) * ∑ t : ι, ∑ s : ι,
        (f t - f s) ^ 2 * (dppTupleKernel φ t s).re ^ 2 := by
  classical
  have : IsProbabilityMeasure (dppFinsetMeasure φ) :=
    isProbabilityMeasure_dppFinsetMeasure hortho
  let X : Finset ι → ℝ := fun S ↦ ∑ i ∈ S, f i
  have hX_int : Integrable X (dppFinsetMeasure φ) := Integrable.of_finite
  have hX_memLp : MemLp X 2 (dppFinsetMeasure φ) :=
    (memLp_two_iff_integrable_sq hX_int.aestronglyMeasurable).mpr Integrable.of_finite
  rw [variance_eq_sub hX_memLp]
  simp only [Pi.pow_apply]
  have hmean : ∫ S : Finset ι, X S ∂(dppFinsetMeasure φ) =
      ∑ t : ι, f t * (dppTupleKernel φ t t).re :=
    integral_sum_dppFinsetMeasure hortho f
  have hsq_split (S : Finset ι) :
      X S ^ 2 = (∑ i ∈ S, f i ^ 2) + ∑ p ∈ S.offDiag, f p.1 * f p.2 := by
    dsimp [X]
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    have hpart : S ×ˢ S = (S.image fun x ↦ (x, x)) ∪ S.offDiag := by
      ext ⟨x, y⟩
      simp only [Finset.mem_product, Finset.mem_union, Finset.mem_image,
        Finset.mem_offDiag, Prod.mk.injEq]
      grind
    have hdisj : Disjoint (S.image fun x ↦ (x, x)) S.offDiag := by
      rw [Finset.disjoint_left]; simp
    rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h ↦ (Prod.mk.inj h).1)]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ (sq (f x)).symm
  have hint1 : Integrable (fun S : Finset ι ↦ ∑ i ∈ S, f i ^ 2) (dppFinsetMeasure φ) :=
    Integrable.of_finite
  have hint2 : Integrable (fun S : Finset ι ↦ ∑ p ∈ S.offDiag, f p.1 * f p.2)
      (dppFinsetMeasure φ) :=
    Integrable.of_finite
  have hmean_sq : ∫ S : Finset ι, (∑ i ∈ S, f i ^ 2) ∂(dppFinsetMeasure φ) =
      ∑ t : ι, f t ^ 2 * (dppTupleKernel φ t t).re :=
    integral_sum_dppFinsetMeasure hortho (fun t ↦ f t ^ 2)
  have hoff_mean : ∫ S : Finset ι, (∑ p ∈ S.offDiag, f p.1 * f p.2) ∂(dppFinsetMeasure φ) =
      (∑ t : ι, f t * (dppTupleKernel φ t t).re) ^ 2 -
        ∑ t : ι, ∑ s : ι, f t * f s * (dppTupleKernel φ t s).re ^ 2 := by
    have hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) (Measure.count : Measure ι) :=
      fun i j ↦ integrable_count_fintype _
    have ho : ∀ i j, ∫ t, φ i t * φ j t ∂(Measure.count : Measure ι) = if i = j then 1 else 0 :=
      fun i j ↦ by rw [integral_count_fintype, hortho i j]
    rw [dppFinsetMeasure_def,
      integral_map measurable_dppFinsetOfTuple.aemeasurable
        (Measurable.of_discrete).aestronglyMeasurable]
    have hae2 : (fun x : Fin p → ι ↦ ∑ q ∈ (dppFinsetOfTuple x).offDiag, f q.1 * f q.2) =ᵐ[
        dppTupleMeasure Measure.count φ]
        fun x ↦ ∑ e : Fin 2 ↪ Fin p, f (x (e 0)) * f (x (e 1)) := by
      filter_upwards [ae_injective_dppTupleMeasure fun _ ↦ Measurable.of_discrete] with x hx
      rw [dppFinsetOfTuple_def]
      symm
      refine Finset.sum_bij (fun e _ ↦ (x (e 0), x (e 1)))
        (fun e _ ↦ Finset.mem_offDiag.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Finset.mem_image_of_mem _ (Finset.mem_univ _),
          fun h ↦ absurd (hx h) (e.injective.ne (by decide))⟩)
        (fun e₁ _ e₂ _ heq ↦ by
          apply Function.Embedding.ext; intro i; fin_cases i
          · exact hx (congrArg Prod.fst heq)
          · exact hx (congrArg Prod.snd heq))
        (fun q hq ↦ by
          rcases Finset.mem_offDiag.mp hq with ⟨hq1, hq2, hne⟩
          obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hq1
          obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp hq2
          have hi_ne : i₀ ≠ i₁ := fun h ↦ hne (hi₀.symm.trans (h ▸ hi₁))
          let e : Fin 2 ↪ Fin p := ⟨![i₀, i₁], fun a b hab ↦ by
            fin_cases a <;> fin_cases b <;> simp_all⟩
          exact ⟨e, Finset.mem_univ _, Prod.ext hi₀ hi₁⟩)
        (fun _ _ ↦ rfl)
    rw [integral_congr_ae hae2]
    let C : ℝ := ∑ t : ι, |f t|
    have hC2 : ∀ y : Fin 2 → ι, |f (y 0) * f (y 1)| ≤ C ^ 2 := fun y ↦ by
      rw [abs_mul, sq]
      exact mul_le_mul
        (Finset.single_le_sum (f := fun t : ι ↦ |f t|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ (y 0)))
        (Finset.single_le_sum (f := fun t : ι ↦ |f t|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ (y 1)))
        (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    let g₂ : (Fin 2 → ι) → ℝ := fun y ↦ f (y 0) * f (y 1)
    change (∫ x : Fin p → ι, ∑ e : Fin 2 ↪ Fin p, g₂ (fun k ↦ x (e k))
      ∂(dppTupleMeasure Measure.count φ)) = _
    rw [integral_sum_emb_dppTupleMeasure (fun _ ↦ Measurable.of_discrete) hφ ho
      (measurable_pi_discrete g₂) ⟨C ^ 2, hC2⟩]
    have hdet2 (y : Fin 2 → ι) :
        (Matrix.of fun a b : Fin 2 ↦ (dppTupleKernel φ (y a) (y b)).re).det =
          (dppTupleKernel φ (y 0) (y 0)).re * (dppTupleKernel φ (y 1) (y 1)).re -
            (dppTupleKernel φ (y 0) (y 1)).re ^ 2 := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, dppTupleKernel_apply]
      have hsym : ∑ k : Fin p, φ k (y 1) * φ k (y 0) =
          ∑ k : Fin p, φ k (y 0) * φ k (y 1) :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hsym, sq]
    simp_rw [hdet2]
    have hmp2 := (measurePreserving_finTwoArrow (Measure.count : Measure ι)).integral_comp
      (MeasurableEquiv.finTwoArrow (α := ι)).measurableEmbedding
      (fun q : ι × ι ↦ f q.1 * f q.2 *
        ((dppTupleKernel φ q.1 q.1).re * (dppTupleKernel φ q.2 q.2).re -
          (dppTupleKernel φ q.1 q.2).re ^ 2))
    simp only [MeasurableEquiv.finTwoArrow_apply] at hmp2
    dsimp only [g₂]
    rw [hmp2]
    have hint_prod : Integrable (fun q : ι × ι ↦
        f q.1 * f q.2 *
          ((dppTupleKernel φ q.1 q.1).re * (dppTupleKernel φ q.2 q.2).re -
            (dppTupleKernel φ q.1 q.2).re ^ 2))
        ((Measure.count : Measure ι).prod (Measure.count : Measure ι)) := by
      have : IsFiniteMeasure (Measure.count : Measure ι) := ⟨by simp⟩
      exact Integrable.of_finite
    rw [MeasureTheory.integral_prod _ hint_prod]
    simp_rw [integral_count_fintype]
    calc ∑ t : ι, ∑ s : ι,
          f t * f s *
            ((dppTupleKernel φ t t).re * (dppTupleKernel φ s s).re -
              (dppTupleKernel φ t s).re ^ 2)
        = (∑ t : ι, ∑ s : ι,
            (f t * (dppTupleKernel φ t t).re) * (f s * (dppTupleKernel φ s s).re)) -
            ∑ t : ι, ∑ s : ι, f t * f s * (dppTupleKernel φ t s).re ^ 2 := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ = (∑ t : ι, f t * (dppTupleKernel φ t t).re) ^ 2 -
            ∑ t : ι, ∑ s : ι, f t * f s * (dppTupleKernel φ t s).re ^ 2 := by
            rw [sq, Finset.sum_mul_sum]
  simp_rw [hsq_split]
  rw [integral_add hint1 hint2, hmean_sq, hoff_mean, hmean]
  have hdiag (t : ι) :
      (dppTupleKernel φ t t).re = ∑ s : ι, (dppTupleKernel φ t s).re ^ 2 := by
    rw [← dppTupleKernel_re_reproducing_count hortho t t]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsym : (dppTupleKernel φ s t).re = (dppTupleKernel φ t s).re := by
      simp only [dppTupleKernel_apply]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hsym, sq]
  have hsum_diag : ∑ t : ι, f t ^ 2 * (dppTupleKernel φ t t).re =
      ∑ t : ι, ∑ s : ι, f t ^ 2 * (dppTupleKernel φ t s).re ^ 2 := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hdiag t, Finset.mul_sum]
  have hsymm_sum : ∑ t : ι, ∑ s : ι, f t ^ 2 * (dppTupleKernel φ t s).re ^ 2 =
      ∑ t : ι, ∑ s : ι, f s ^ 2 * (dppTupleKernel φ t s).re ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    have hsym : (dppTupleKernel φ s t).re = (dppTupleKernel φ t s).re := by
      simp only [dppTupleKernel_apply]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hsym]
  have hdiff_id : (∑ t : ι, ∑ s : ι, (f t - f s) ^ 2 * (dppTupleKernel φ t s).re ^ 2) =
      (∑ t : ι, ∑ s : ι, f t ^ 2 * (dppTupleKernel φ t s).re ^ 2) +
        (∑ t : ι, ∑ s : ι, f s ^ 2 * (dppTupleKernel φ t s).re ^ 2) -
        2 * ∑ t : ι, ∑ s : ι, f t * f s * (dppTupleKernel φ t s).re ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  linarith [hsum_diag, hsymm_sum, hdiff_id]

end DiscreteProjectionDPP

end ProbabilityTheory
