module

public import PaperLib.Geometry.Discrete.MassPartition.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Walsh Moment Equivalence, Orthogonal Base Cases, and Dirac Sharpness

Measure-theoretic characterizations, unconditional low-complexity existence results, and
point-mass hypothesis sharpness for hyperplane and orthogonal hyperplane mass equipartitions in
`EuclideanSpace ℝ (Fin d)`:

1. **Orthant decomposition and signed Walsh moments (`PaperLib.MeasureTheory`)**: hyperplane-null
   open orthant mass decomposition `PaperLib.MeasureTheory.sum_measure_openOrthant_eq_univ` and
   `PaperLib.MeasureTheory.sum_measureReal_openOrthant_eq_univ`, pairwise orthant-mass equality
   characterization `PaperLib.MeasureTheory.forall_two_pow_mul_openOrthant_iff_forall_eq`, signed
   Walsh moments `PaperLib.MeasureTheory.walshMoment` with orthant expansion
   `PaperLib.MeasureTheory.walshMoment_eq_sum_openOrthant` and parameter continuity
   `PaperLib.MeasureTheory.continuousAt_walshMoment`, and equivalence of $(k, n)$-equipartitions
   with vanishing Walsh moments of order $1 \le |I| \le n$
   (`PaperLib.MeasureTheory.isNormalEquipartition_iff_walshMoment_eq_zero`,
   `PaperLib.MeasureTheory.isHyperplaneEquipartition_iff_walshMoment_eq_zero`).
2. **Single-measure orthogonal bisections (`PaperLib.MeasureTheory`)**: half-space offset bisection
   `PaperLib.MeasureTheory.exists_offset_bisect`, arbitrary unit-normal $(k, 1)$-equipartition
   offsets `PaperLib.MeasureTheory.exists_offsets_isNormalEquipartition_one`, orthogonal
   $(k, 1)$-equipartition admissibility
   `PaperLib.MeasureTheory.admitsOrthogonalEquipartition_one_one` and
   `PaperLib.MeasureTheory.admitsOrthogonalEquipartition_one_one_iff`, and exact threshold
   dimension $\Delta^*(1, k, 1) = k$ (`PaperLib.MeasureTheory.orthEquipartitionDim_one_one`).
3. **Planar orthogonal quartering (`PaperLib.MeasureTheory`)**: existence of an orthogonal
   $(2, 2)$-equipartition of any finite hyperplane-null open-positive Borel measure on
   `EuclideanSpace ℝ (Fin 2)`
   (`PaperLib.MeasureTheory.exists_isOrthogonalEquipartition_fin_two_of_isOpenPosMeasure`).
4. **Dirac point-mass sharpness (`PaperLib.MeasureTheory`)**: failure of hyperplane-nullity
   `PaperLib.MeasureTheory.not_isHyperplaneNull_dirac` and nonexistence of $(k, n)$-equipartitions
   `PaperLib.MeasureTheory.not_exists_isHyperplaneEquipartition_dirac` and
   `PaperLib.MeasureTheory.not_exists_isOrthogonalEquipartition_dirac` for Dirac measures when
   $1 \le n \le k$.

## Main declarations

- `PaperLib.MeasureTheory.sum_measure_openOrthant_eq_univ`,
  `PaperLib.MeasureTheory.sum_measureReal_openOrthant_eq_univ`,
  `PaperLib.MeasureTheory.forall_two_pow_mul_openOrthant_iff_forall_eq`.
- `PaperLib.MeasureTheory.walshMoment`, `PaperLib.MeasureTheory.walshMoment_def`,
  `PaperLib.MeasureTheory.walshMoment_empty`,
  `PaperLib.MeasureTheory.walshMoment_eq_sum_openOrthant`,
  `PaperLib.MeasureTheory.continuousAt_walshMoment`,
  `PaperLib.MeasureTheory.isNormalEquipartition_iff_walshMoment_eq_zero`,
  `PaperLib.MeasureTheory.isHyperplaneEquipartition_iff_walshMoment_eq_zero`.
- `PaperLib.MeasureTheory.exists_offset_bisect`,
  `PaperLib.MeasureTheory.exists_offsets_isNormalEquipartition_one`,
  `PaperLib.MeasureTheory.admitsOrthogonalEquipartition_one_one`,
  `PaperLib.MeasureTheory.admitsOrthogonalEquipartition_one_one_iff`,
  `PaperLib.MeasureTheory.orthEquipartitionDim_one_one`.
- `PaperLib.MeasureTheory.exists_isOrthogonalEquipartition_fin_two_of_isOpenPosMeasure`.
- `PaperLib.MeasureTheory.not_isHyperplaneNull_dirac`,
  `PaperLib.MeasureTheory.not_exists_isHyperplaneEquipartition_dirac`,
  `PaperLib.MeasureTheory.not_exists_isOrthogonalEquipartition_dirac`.
-/

public section

open scoped MeasureTheory RealInnerProductSpace Topology
open MeasureTheory

namespace PaperLib

/-! ### 1. Orthant Decomposition and Walsh Moment Equivalence -/

private lemma measure_biUnion_hyperplaneOfNormal_eq_zero {d k : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : MeasureTheory.IsHyperplaneNull μ)
    {u : Fin k → EuclideanSpace ℝ (Fin d)} (c : Fin k → ℝ) {I : Finset (Fin k)}
    (hu : ∀ i ∈ I, ‖u i‖ = 1) :
    μ (⋃ i ∈ I, (EuclideanSpace.hyperplaneOfNormal (u i) (c i) :
      Set (EuclideanSpace ℝ (Fin d)))) = 0 :=
  (measure_biUnion_null_iff I.countable_toSet).mpr fun i hi ↦
    hμ _ (EuclideanSpace.isEuclideanHyperplane_hyperplaneOfNormal (hu i hi) (c i))

private lemma compl_iUnion_openOrthant_subset {d k : ℕ}
    {u : Fin k → EuclideanSpace ℝ (Fin d)} (c : Fin k → ℝ) {I : Finset (Fin k)}
    (hu : ∀ i ∈ I, ‖u i‖ = 1) :
    (⋃ ε : I → Bool, EuclideanSpace.openOrthant u c I ε)ᶜ ⊆
      ⋃ i ∈ I, (EuclideanSpace.hyperplaneOfNormal (u i) (c i) :
        Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  intro x hx
  rw [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hx
  by_contra hmem
  rw [Set.mem_iUnion₂, not_exists] at hmem
  have hne : ∀ i ∈ I, inner ℝ (u i) x ≠ c i := fun i hi hEq ↦
    hmem i ⟨hi, (EuclideanSpace.mem_hyperplaneOfNormal_iff (hu i hi)).mpr hEq⟩
  refine hx (fun i ↦ if c i.1 < inner ℝ (u i.1) x then true else false) ?_
  rw [EuclideanSpace.mem_openOrthant_iff]
  intro i
  by_cases hlt : c i.1 < inner ℝ (u i.1) x
  · simp only [hlt, ↓reduceIte]
  · simp only [hlt, ↓reduceIte, Bool.false_eq_true]
    exact lt_of_le_of_ne (not_lt.mp hlt) (hne i.1 i.2)

private lemma measure_compl_iUnion_openOrthant_eq_zero {d k : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : MeasureTheory.IsHyperplaneNull μ)
    {u : Fin k → EuclideanSpace ℝ (Fin d)} (c : Fin k → ℝ) {I : Finset (Fin k)}
    (hu : ∀ i ∈ I, ‖u i‖ = 1) :
    μ ((⋃ ε : I → Bool, EuclideanSpace.openOrthant u c I ε)ᶜ) = 0 :=
  measure_mono_null (compl_iUnion_openOrthant_subset c hu)
    (measure_biUnion_hyperplaneOfNormal_eq_zero hμ c hu)

/-- For a hyperplane-null measure `μ` on `EuclideanSpace ℝ (Fin d)` and unit vectors `u i`
(`i ∈ I`), the measures of the $2^{|I|}$ open orthants `PaperLib.EuclideanSpace.openOrthant u c I ε`
sum to `μ Set.univ`. -/
theorem MeasureTheory.sum_measure_openOrthant_eq_univ {d k : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsHyperplaneNull μ)
    {u : Fin k → EuclideanSpace ℝ (Fin d)} {c : Fin k → ℝ} {I : Finset (Fin k)}
    (hu : ∀ i ∈ I, ‖u i‖ = 1) :
    ∑ ε : I → Bool, μ (EuclideanSpace.openOrthant u c I ε) = μ Set.univ := by
  have hdisj : Pairwise fun ε₁ ε₂ : I → Bool ↦
      Disjoint (EuclideanSpace.openOrthant u c I ε₁) (EuclideanSpace.openOrthant u c I ε₂) :=
    fun _ _ hne ↦ EuclideanSpace.disjoint_openOrthant_of_ne hne
  have hmeas : ∀ ε : I → Bool, MeasurableSet (EuclideanSpace.openOrthant u c I ε) :=
    EuclideanSpace.measurableSet_openOrthant u c I
  rw [← tsum_fintype (L := .unconditional _), ← measure_iUnion hdisj hmeas]
  have hadd := measure_add_measure_compl (μ := μ) (MeasurableSet.iUnion hmeas)
  rwa [measure_compl_iUnion_openOrthant_eq_zero hμ c hu, add_zero] at hadd

/-- Real-valued orthant decomposition for a finite hyperplane-null measure `μ`: the real masses
`μ.real (PaperLib.EuclideanSpace.openOrthant u c I ε)` sum to `μ.real Set.univ`. -/
theorem MeasureTheory.sum_measureReal_openOrthant_eq_univ {d k : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] (hμ : IsHyperplaneNull μ)
    {u : Fin k → EuclideanSpace ℝ (Fin d)} {c : Fin k → ℝ} {I : Finset (Fin k)}
    (hu : ∀ i ∈ I, ‖u i‖ = 1) :
    ∑ ε : I → Bool, μ.real (EuclideanSpace.openOrthant u c I ε) = μ.real Set.univ := by
  simp only [measureReal_def]
  rw [← ENNReal.toReal_sum fun ε _ ↦ measure_ne_top μ _, sum_measure_openOrthant_eq_univ hμ hu]

/-- For a hyperplane-null measure `μ` and unit vectors `u i` (`i ∈ I`) on an index set `I` of
cardinality `n`, each open orthant has mass $2^{-n} \mu(\mathbb{R}^d)$ if and only if all $2^n$
open orthants have pairwise equal mass. -/
theorem MeasureTheory.forall_two_pow_mul_openOrthant_iff_forall_eq {d k n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsHyperplaneNull μ)
    {u : Fin k → EuclideanSpace ℝ (Fin d)} {c : Fin k → ℝ} {I : Finset (Fin k)}
    (hu : ∀ i ∈ I, ‖u i‖ = 1) (hI : I.card = n) :
    (∀ ε : I → Bool, (2 : ENNReal) ^ n * μ (EuclideanSpace.openOrthant u c I ε) = μ Set.univ) ↔
      ∀ ε₁ ε₂ : I → Bool,
        μ (EuclideanSpace.openOrthant u c I ε₁) = μ (EuclideanSpace.openOrthant u c I ε₂) := by
  refine ⟨fun h ε₁ ε₂ ↦ ?_, fun h ε ↦ ?_⟩
  · exact (ENNReal.mul_right_inj (pow_ne_zero n two_ne_zero)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).mp ((h ε₁).trans (h ε₂).symm)
  · rw [← sum_measure_openOrthant_eq_univ (c := c) hμ hu,
      Finset.sum_congr rfl fun δ _ ↦ h δ ε, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hI, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]

/-- The signed Walsh moment
$W_I(\mu; u, c) = \int_{\mathbb{R}^d} \prod_{i \in I} \mathrm{sgn}(\langle u_i, x \rangle - c_i)\,
d\mu(x)$ of a measure `μ` on `EuclideanSpace ℝ (Fin d)` with respect to normal vectors `u`, offsets
`c`, and index subset `I`. -/
@[expose]
noncomputable def MeasureTheory.walshMoment {d k : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (u : Fin k → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℝ) (I : Finset (Fin k)) : ℝ :=
  ∫ x, (∏ i ∈ I, if c i < inner ℝ (u i) x then (1 : ℝ)
    else if inner ℝ (u i) x < c i then -1 else 0) ∂μ

/-- Definitional unfolding of `PaperLib.MeasureTheory.walshMoment`. -/
theorem MeasureTheory.walshMoment_def {d k : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (u : Fin k → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℝ) (I : Finset (Fin k)) :
    walshMoment μ u c I =
      ∫ x, (∏ i ∈ I, if c i < inner ℝ (u i) x then (1 : ℝ)
        else if inner ℝ (u i) x < c i then -1 else 0) ∂μ :=
  rfl

/-- On the empty index set, `PaperLib.MeasureTheory.walshMoment` equals the real total mass
`μ.real Set.univ`. -/
@[simp, grind =]
theorem MeasureTheory.walshMoment_empty {d k : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (u : Fin k → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℝ) :
    walshMoment μ u c ∅ = μ.real Set.univ := by
  rw [walshMoment_def]
  simp only [Finset.prod_empty, integral_const, smul_eq_mul, mul_one]

private noncomputable def coordSign (c t : ℝ) : ℝ :=
  if c < t then 1 else if t < c then -1 else 0

private lemma coordSign_neg (c t : ℝ) : coordSign (-c) (-t) = -coordSign c t := by
  dsimp only [coordSign]; split_ifs <;> linarith

private lemma norm_coordSign_le_one (c t : ℝ) : ‖coordSign c t‖ ≤ 1 := by
  dsimp only [coordSign]; split_ifs <;> norm_num

private lemma measurable_walshIntegrand {d k : ℕ}
    (u : Fin k → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℝ) (I : Finset (Fin k)) :
    Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      ∏ i ∈ I, coordSign (c i) (inner ℝ (u i) x) := by
  refine Finset.measurable_prod I fun i _ ↦ ?_
  dsimp only [coordSign]
  have hin : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ (u i) x := by fun_prop
  exact Measurable.ite (isOpen_lt continuous_const hin).measurableSet measurable_const
    (Measurable.ite (isOpen_lt hin continuous_const).measurableSet measurable_const
      measurable_const)

private lemma norm_walshIntegrand_le_one {d k : ℕ}
    (u : Fin k → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℝ) (I : Finset (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖∏ i ∈ I, coordSign (c i) (inner ℝ (u i) x)‖ ≤ 1 := by
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
    simpa only [Real.norm_eq_abs] using norm_coordSign_le_one (c i) (inner ℝ (u i) x)

private lemma integrable_walshIntegrand {d k : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (u : Fin k → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℝ) (I : Finset (Fin k)) :
    Integrable (fun x ↦ ∏ i ∈ I, coordSign (c i) (inner ℝ (u i) x)) μ :=
  ⟨(measurable_walshIntegrand u c I).aestronglyMeasurable,
    .of_bounded (Filter.Eventually.of_forall (norm_walshIntegrand_le_one u c I))⟩

private lemma walshMoment_eq_sum_openOrthant_of_subset {d k : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ : MeasureTheory.IsHyperplaneNull μ)
    {u : Fin k → EuclideanSpace ℝ (Fin d)} {c : Fin k → ℝ} {J I : Finset (Fin k)}
    (hJI : J ⊆ I) (hu : ∀ i ∈ I, ‖u i‖ = 1) :
    MeasureTheory.walshMoment μ u c J =
      ∑ ε : I → Bool,
        (∏ j : J, if ε ⟨j.1, hJI j.2⟩ then (1 : ℝ) else -1) *
          μ.real (EuclideanSpace.openOrthant u c I ε) := by
  rw [MeasureTheory.walshMoment_def]
  have hae : (fun x ↦ ∏ j ∈ J, coordSign (c j) (inner ℝ (u j) x)) =ᵐ[μ]
      fun x ↦ ∑ ε : I → Bool, (EuclideanSpace.openOrthant u c I ε).indicator
        (fun _ ↦ ∏ j : J, if ε ⟨j.1, hJI j.2⟩ then (1 : ℝ) else -1) x := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_)
      (measure_compl_iUnion_openOrthant_eq_zero hμ c hu)
    by_contra hmem
    rw [Set.mem_compl_iff, not_not, Set.mem_iUnion] at hmem
    obtain ⟨ε₀, hε₀⟩ := hmem
    refine hx ?_
    have hsum : ∑ ε : I → Bool, (EuclideanSpace.openOrthant u c I ε).indicator
        (fun _ ↦ ∏ j : J, if ε ⟨j.1, hJI j.2⟩ then (1 : ℝ) else -1) x =
        ∏ j : J, if ε₀ ⟨j.1, hJI j.2⟩ then (1 : ℝ) else -1 := by
      rw [Finset.sum_eq_single ε₀]
      · exact Set.indicator_of_mem hε₀ _
      · intro ε _ hne
        exact Set.indicator_of_notMem
          (Set.disjoint_left.mp (EuclideanSpace.disjoint_openOrthant_of_ne hne.symm) hε₀) _
      · exact fun habs ↦ absurd (Finset.mem_univ ε₀) habs
    rw [hsum, ← Finset.prod_coe_sort J]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj := hε₀ ⟨j.1, hJI j.2⟩
    dsimp only [coordSign]
    cases hval : ε₀ ⟨j.1, hJI j.2⟩
    · simp only [hval, Bool.false_eq_true, ↓reduceIte] at hj ⊢; split_ifs <;> linarith
    · simp only [hval, ↓reduceIte] at hj ⊢; split_ifs <;> linarith
  change (∫ x, (∏ j ∈ J, coordSign (c j) (inner ℝ (u j) x)) ∂μ) = _
  rw [integral_congr_ae hae, integral_finsetSum]
  · refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [integral_indicator_const _
      (EuclideanSpace.measurableSet_openOrthant u c I ε), smul_eq_mul, mul_comm]
  · exact fun ε _ ↦ (integrable_const _).indicator
      (EuclideanSpace.measurableSet_openOrthant u c I ε)

/-- For a finite hyperplane-null measure `μ` and unit vectors `u i` (`i ∈ I`), the Walsh moment
`PaperLib.MeasureTheory.walshMoment μ u c I` expands as the signed sum of the open-orthant masses
`μ.real (PaperLib.EuclideanSpace.openOrthant u c I ε)`. -/
theorem MeasureTheory.walshMoment_eq_sum_openOrthant {d k : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] (hμ : IsHyperplaneNull μ)
    {u : Fin k → EuclideanSpace ℝ (Fin d)} {c : Fin k → ℝ} {I : Finset (Fin k)}
    (hu : ∀ i ∈ I, ‖u i‖ = 1) :
    walshMoment μ u c I =
      ∑ ε : I → Bool,
        (∏ i : I, if ε i then (1 : ℝ) else -1) * μ.real (EuclideanSpace.openOrthant u c I ε) :=
  walshMoment_eq_sum_openOrthant_of_subset hμ Finset.Subset.rfl hu

private lemma continuousAt_finsetProd_real {X ι : Type*} [TopologicalSpace X] {x₀ : X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∏ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.prod_empty]; exact continuousAt_const
  | cons a t _ ih =>
    simp only [Finset.prod_cons]
    exact (hf a (Finset.mem_cons_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- For a finite hyperplane-null measure `μ`, the Walsh moment `(u, c) ↦ walshMoment μ u c I` is
continuous at every configuration `(u₀, c₀)` whose active normals `u₀ i` (`i ∈ I`) have unit
norm. -/
theorem MeasureTheory.continuousAt_walshMoment {d k : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] (hμ : IsHyperplaneNull μ)
    {I : Finset (Fin k)} {u₀ : Fin k → EuclideanSpace ℝ (Fin d)} {c₀ : Fin k → ℝ}
    (hu₀ : ∀ i ∈ I, ‖u₀ i‖ = 1) :
    ContinuousAt
      (fun p : (Fin k → EuclideanSpace ℝ (Fin d)) × (Fin k → ℝ) ↦ walshMoment μ p.1 p.2 I)
      (u₀, c₀) := by
  simp only [walshMoment_def]
  refine continuousAt_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · exact Filter.Eventually.of_forall fun p ↦
      (measurable_walshIntegrand p.1 p.2 I).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun p ↦
      Filter.Eventually.of_forall (norm_walshIntegrand_le_one p.1 p.2 I)
  · rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_)
      (measure_biUnion_hyperplaneOfNormal_eq_zero hμ c₀ hu₀)
    by_contra hmem
    rw [Set.mem_iUnion₂, not_exists] at hmem
    refine hx (continuousAt_finsetProd_real I fun i hi ↦ ?_)
    have hne : inner ℝ (u₀ i) x ≠ c₀ i := fun hEq ↦
      hmem i ⟨hi, (EuclideanSpace.mem_hyperplaneOfNormal_iff (hu₀ i hi)).mpr hEq⟩
    have hcont_in :
        Continuous fun p : (Fin k → EuclideanSpace ℝ (Fin d)) × (Fin k → ℝ) ↦
          inner ℝ (p.1 i) x := by fun_prop
    have hcont_c :
        Continuous fun p : (Fin k → EuclideanSpace ℝ (Fin d)) × (Fin k → ℝ) ↦ p.2 i := by fun_prop
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine (continuousAt_const (y := (-1 : ℝ))).congr ?_
      filter_upwards [(isOpen_lt hcont_in hcont_c).mem_nhds hlt] with p hp
      symm; split_ifs <;> linarith
    · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [(isOpen_lt hcont_c hcont_in).mem_nhds hgt] with p hp
      symm; split_ifs <;> linarith

private lemma sum_walshChar_eq_zero {k : ℕ} {J I : Finset (Fin k)}
    (hJI : J ⊆ I) (hJ : 1 ≤ J.card) :
    (∑ ε : I → Bool, ∏ j : J, if ε ⟨j.1, hJI j.2⟩ then (1 : ℝ) else -1) = 0 := by
  classical
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hJ
  let a₀ : J := ⟨j₀, hj₀⟩
  let i₀ : I := ⟨j₀, hJI hj₀⟩
  let swap : (I → Bool) ≃ (I → Bool) :=
    { toFun := fun ε ↦ Function.update ε i₀ (!ε i₀)
      invFun := fun ε ↦ Function.update ε i₀ (!ε i₀)
      left_inv := fun ε ↦ by ext i; by_cases h : i = i₀ <;> simp [h]
      right_inv := fun ε ↦ by ext i; by_cases h : i = i₀ <;> simp [h] }
  let ch : (I → Bool) → ℝ := fun ε ↦ ∏ j : J, if ε ⟨j.1, hJI j.2⟩ then (1 : ℝ) else -1
  have hneg : ∀ ε : I → Bool, ch (swap ε) = -ch ε := fun ε ↦ by
    dsimp only [ch, swap, Equiv.coe_fn_mk]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀)]
    have hhead : (if Function.update ε i₀ (!ε i₀) ⟨a₀.1, hJI a₀.2⟩ then (1 : ℝ) else -1) =
        -(if ε ⟨a₀.1, hJI a₀.2⟩ then (1 : ℝ) else -1) := by
      change (if Function.update ε i₀ (!ε i₀) i₀ then (1 : ℝ) else -1) = _
      rw [Function.update_self]; cases ε i₀ <;> norm_num
    have htail : (∏ j ∈ Finset.univ.erase a₀,
          if Function.update ε i₀ (!ε i₀) ⟨j.1, hJI j.2⟩ then (1 : ℝ) else -1) =
        ∏ j ∈ Finset.univ.erase a₀, if ε ⟨j.1, hJI j.2⟩ then (1 : ℝ) else -1 :=
      Finset.prod_congr rfl fun j hj ↦ by
        have hjne : (⟨j.1, hJI j.2⟩ : I) ≠ i₀ := fun hEq ↦
          Finset.ne_of_mem_erase hj (Subtype.ext (congr_arg (Subtype.val : I → Fin k) hEq))
        rw [Function.update_of_ne hjne]
    rw [hhead, htail, neg_mul]
  have hsum := (Equiv.sum_comp swap ch).symm
  simp_rw [hneg, Finset.sum_neg_distrib] at hsum
  linarith

/-- Walsh moment characterization of normal $(k, n)$-equipartitions: for finite hyperplane-null
measures `μ r` (`r : Fin m`), unit normal vectors `u`, and `n ≤ k`, `(u, c)` is a
$(k, n)$-equipartition of `μ` if and only if all signed Walsh moments of order $1 \le |I| \le n$
vanish. -/
theorem MeasureTheory.isNormalEquipartition_iff_walshMoment_eq_zero {d m k n : ℕ}
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} [∀ r, IsFiniteMeasure (μ r)]
    (hμ : ∀ r, IsHyperplaneNull (μ r)) {u : Fin k → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ i, ‖u i‖ = 1) {c : Fin k → ℝ} (hnk : n ≤ k) :
    IsNormalEquipartition n u c μ ↔
      ∀ (r : Fin m) (I : Finset (Fin k)),
        1 ≤ I.card → I.card ≤ n → walshMoment (μ r) u c I = 0 := by
  classical
  rw [isNormalEquipartition_def]
  refine ⟨fun heq r J hJ1 hJn ↦ ?_, fun hw r I hI ε ↦ ?_⟩
  · obtain ⟨I, hJI, -, hI⟩ :=
      Finset.exists_subsuperset_card_eq (Finset.subset_univ J) hJn (by simpa using hnk)
    rw [walshMoment_eq_sum_openOrthant_of_subset (hμ r) hJI (fun i _ ↦ hu i)]
    have horth : ∀ ε : I → Bool,
        (μ r).real (EuclideanSpace.openOrthant u c I ε) = (μ r).real Set.univ / (2 : ℝ) ^ n := by
      intro ε
      have hε := congr_arg ENNReal.toReal (heq r I hI ε)
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hε
      change (2 : ℝ) ^ n * (μ r).real (EuclideanSpace.openOrthant u c I ε) =
        (μ r).real Set.univ at hε
      exact eq_div_of_mul_eq (pow_ne_zero n two_ne_zero) (by linarith)
    simp_rw [horth, ← Finset.sum_mul, sum_walshChar_eq_zero hJI hJ1, zero_mul]
  · let sgnExt : Fin k → ℝ := fun i ↦ if hi : i ∈ I then (if ε ⟨i, hi⟩ then 1 else -1) else 0
    have hae :
        (EuclideanSpace.openOrthant u c I ε).indicator (fun _ ↦ (2 : ℝ) ^ n) =ᵐ[μ r]
          fun x ↦ ∏ i ∈ I, (1 + sgnExt i * coordSign (c i) (inner ℝ (u i) x)) := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_)
        (measure_biUnion_hyperplaneOfNormal_eq_zero (I := I) (hμ r) c (fun i _ ↦ hu i))
      by_contra hmem
      rw [Set.mem_iUnion₂, not_exists] at hmem
      have hne : ∀ i ∈ I, inner ℝ (u i) x ≠ c i := fun i hi hEq ↦
        hmem i ⟨hi, (EuclideanSpace.mem_hyperplaneOfNormal_iff (hu i)).mpr hEq⟩
      refine hx ?_
      by_cases hxorth : x ∈ EuclideanSpace.openOrthant u c I ε
      · rw [Set.indicator_of_mem hxorth]
        have hfac : ∀ i ∈ I, 1 + sgnExt i * coordSign (c i) (inner ℝ (u i) x) = 2 := by
          intro i hi
          have hi_orth := hxorth ⟨i, hi⟩
          simp only [sgnExt, hi, ↓reduceDIte, coordSign]
          cases hε : ε ⟨i, hi⟩
          · simp only [hε, Bool.false_eq_true, ↓reduceIte] at hi_orth ⊢; split_ifs <;> linarith
          · simp only [hε, ↓reduceIte] at hi_orth ⊢; split_ifs <;> linarith
        rw [Finset.prod_congr rfl hfac, Finset.prod_const, hI]
      · rw [Set.indicator_of_notMem hxorth]
        rw [EuclideanSpace.mem_openOrthant_iff, not_forall] at hxorth
        obtain ⟨⟨i₀, hi₀⟩, hnot⟩ := hxorth
        symm
        refine Finset.prod_eq_zero hi₀ ?_
        simp only [sgnExt, hi₀, ↓reduceDIte, coordSign]
        cases hε : ε ⟨i₀, hi₀⟩
        · simp only [hε, Bool.false_eq_true, ↓reduceIte] at hnot ⊢
          have hgt : c i₀ < inner ℝ (u i₀) x :=
            lt_of_le_of_ne (not_lt.mp hnot) (hne i₀ hi₀).symm
          split_ifs; linarith
        · simp only [hε, ↓reduceIte] at hnot ⊢
          have hlt : inner ℝ (u i₀) x < c i₀ :=
            lt_of_le_of_ne (not_lt.mp hnot) (hne i₀ hi₀)
          split_ifs; linarith
    have hexpand : ∀ x : EuclideanSpace ℝ (Fin d),
        (∏ i ∈ I, (1 + sgnExt i * coordSign (c i) (inner ℝ (u i) x))) =
          ∑ J ∈ I.powerset,
            (∏ i ∈ J, sgnExt i) * (∏ i ∈ J, coordSign (c i) (inner ℝ (u i) x)) := fun x ↦ by
      rw [Finset.prod_one_add]
      exact Finset.sum_congr rfl fun J _ ↦ Finset.prod_mul_distrib
    have hint :
        (2 : ℝ) ^ n * (μ r).real (EuclideanSpace.openOrthant u c I ε) =
          ∑ J ∈ I.powerset, (∏ i ∈ J, sgnExt i) * walshMoment (μ r) u c J := by
      have hlhs :
          ∫ x, (EuclideanSpace.openOrthant u c I ε).indicator (fun _ ↦ (2 : ℝ) ^ n) x ∂(μ r) =
            (2 : ℝ) ^ n * (μ r).real (EuclideanSpace.openOrthant u c I ε) := by
        rw [integral_indicator_const _ (EuclideanSpace.measurableSet_openOrthant u c I ε),
          smul_eq_mul, mul_comm]
      rw [← hlhs, integral_congr_ae hae]
      simp_rw [hexpand]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun J _ ↦ ?_
        rw [integral_const_mul]; rfl
      · exact fun J _ ↦ (integrable_walshIntegrand (μ r) u c J).const_mul _
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset I), Finset.prod_empty, one_mul,
      walshMoment_empty] at hint
    have hrest :
        ∑ J ∈ I.powerset.erase ∅, (∏ i ∈ J, sgnExt i) * walshMoment (μ r) u c J = 0 := by
      refine Finset.sum_eq_zero fun J hJ ↦ ?_
      have hJsub : J ⊆ I := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hJ)
      have hJ1 : 1 ≤ J.card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hJ))
      rw [hw r J hJ1 (hI ▸ Finset.card_le_card hJsub), mul_zero]
    rw [hrest, add_zero] at hint
    have hofReal := congr_arg ENNReal.ofReal hint
    rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
      ofReal_measureReal, ofReal_measureReal] at hofReal

/-- Walsh moment characterization of affine-hyperplane $(k, n)$-equipartitions parameterized by
unit normals `u` and offsets `c`. -/
theorem MeasureTheory.isHyperplaneEquipartition_iff_walshMoment_eq_zero {d m k n : ℕ}
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} [∀ r, IsFiniteMeasure (μ r)]
    (hμ : ∀ r, IsHyperplaneNull (μ r)) {u : Fin k → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ i, ‖u i‖ = 1) {c : Fin k → ℝ} (hnk : n ≤ k) :
    IsHyperplaneEquipartition n (fun i ↦ EuclideanSpace.hyperplaneOfNormal (u i) (c i)) μ ↔
      ∀ (r : Fin m) (I : Finset (Fin k)),
        1 ≤ I.card → I.card ≤ n → walshMoment (μ r) u c I = 0 :=
  (isHyperplaneEquipartition_hyperplaneOfNormal_iff hu c μ).trans
    (isNormalEquipartition_iff_walshMoment_eq_zero hμ hu hnk)

/-! ### 2. Single-Measure Orthogonal Bisection -/

private lemma continuousAt_halfSpace_measureReal {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ : MeasureTheory.IsHyperplaneNull μ)
    {u₀ : EuclideanSpace ℝ (Fin d)} (hu₀ : ‖u₀‖ = 1) (c₀ : ℝ) :
    ContinuousAt
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ μ.real {x | inner ℝ p.1 x < p.2}) (u₀, c₀) := by
  have hmeas_p : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
      MeasurableSet {y : EuclideanSpace ℝ (Fin d) | inner ℝ p.1 y < p.2} := fun p ↦ by
    have hin : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ inner ℝ p.1 y := by fun_prop
    exact (isOpen_lt hin continuous_const).measurableSet
  have hrep : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ μ.real {x | inner ℝ p.1 x < p.2}) =
      fun p ↦ ∫ x, ({y | inner ℝ p.1 y < p.2}).indicator (fun _ ↦ (1 : ℝ)) x ∂μ :=
    funext fun p ↦ (integral_indicator_one (hmeas_p p)).symm
  rw [hrep]
  refine continuousAt_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · exact Filter.Eventually.of_forall fun p ↦ aestronglyMeasurable_const.indicator (hmeas_p p)
  · exact Filter.Eventually.of_forall fun p ↦ Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : inner ℝ p.1 x < p.2 <;> simp [hx]
  · rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_)
      (hμ _ (EuclideanSpace.isEuclideanHyperplane_hyperplaneOfNormal hu₀ c₀))
    by_contra hmem
    have hne : inner ℝ u₀ x ≠ c₀ := fun hEq ↦
      hmem ((EuclideanSpace.mem_hyperplaneOfNormal_iff hu₀).mpr hEq)
    have hcont_in : Continuous fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ inner ℝ p.1 x := by fun_prop
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine hx ((continuousAt_const (y := (1 : ℝ))).congr ?_)
      filter_upwards [(isOpen_lt hcont_in continuous_snd).mem_nhds hlt] with p hp
      exact (Set.indicator_of_mem (s := {y | inner ℝ p.1 y < p.2}) hp (fun _ ↦ (1 : ℝ))).symm
    · refine hx ((continuousAt_const (y := (0 : ℝ))).congr ?_)
      filter_upwards [(isOpen_lt continuous_snd hcont_in).mem_nhds hgt] with p hp
      exact (Set.indicator_of_notMem (s := {y | inner ℝ p.1 y < p.2})
        (not_lt_of_gt hp) (fun _ ↦ (1 : ℝ))).symm

private lemma tendsto_halfSpace_atBot {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (u : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun c : ℝ ↦ μ.real {x | inner ℝ u x < c}) Filter.atBot (𝓝 0) := by
  have hin : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ u x := by fun_prop
  have hm : Monotone fun c : ℝ ↦ {x : EuclideanSpace ℝ (Fin d) | inner ℝ u x < c} :=
    fun _ _ hle _ hx ↦ lt_of_lt_of_le hx hle
  have hmeas : ∀ c : ℝ,
      NullMeasurableSet {x : EuclideanSpace ℝ (Fin d) | inner ℝ u x < c} μ :=
    fun _ ↦ (isOpen_lt hin continuous_const).measurableSet.nullMeasurableSet
  have hinter : (⋂ c : ℝ, {x : EuclideanSpace ℝ (Fin d) | inner ℝ u x < c}) = ∅ := by
    ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_forall]; exact ⟨inner ℝ u x, lt_irrefl _⟩
  have htend := tendsto_measure_iInter_atBot (μ := μ) hmeas hm ⟨0, measure_ne_top μ _⟩
  rw [hinter, measure_empty] at htend
  simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend

private lemma tendsto_halfSpace_atTop {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (u : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun c : ℝ ↦ μ.real {x | inner ℝ u x < c})
      Filter.atTop (𝓝 (μ.real Set.univ)) := by
  have hm : Monotone fun c : ℝ ↦ {x : EuclideanSpace ℝ (Fin d) | inner ℝ u x < c} :=
    fun _ _ hle _ hx ↦ lt_of_lt_of_le hx hle
  have hunion : (⋃ c : ℝ, {x : EuclideanSpace ℝ (Fin d) | inner ℝ u x < c}) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨inner ℝ u x + 1, lt_add_one _⟩
  have htend := tendsto_measure_iUnion_atTop (μ := μ) hm
  rw [hunion] at htend
  simpa only [Function.comp_def, measureReal_def] using
    (ENNReal.tendsto_toReal (measure_ne_top μ Set.univ)).comp htend

private lemma measure_halfSpace_lt_add_gt {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : MeasureTheory.IsHyperplaneNull μ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (c : ℝ) :
    μ {x | inner ℝ u x < c} + μ {x | c < inner ℝ u x} = μ Set.univ := by
  have hin : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ u x := by fun_prop
  have hlt_meas := (isOpen_lt hin (continuous_const (y := c))).measurableSet
  have hgt_meas := (isOpen_lt (continuous_const (y := c)) hin).measurableSet
  have hdisj : Disjoint {x : EuclideanSpace ℝ (Fin d) | inner ℝ u x < c}
      {x : EuclideanSpace ℝ (Fin d) | c < inner ℝ u x} :=
    Set.disjoint_left.mpr fun _ (hx₁ : _ < _) (hx₂ : _ < _) ↦ lt_asymm hx₁ hx₂
  rw [← measure_union hdisj hgt_meas]
  have hcompl : ({x : EuclideanSpace ℝ (Fin d) | inner ℝ u x < c} ∪
        {x : EuclideanSpace ℝ (Fin d) | c < inner ℝ u x})ᶜ =
      (EuclideanSpace.hyperplaneOfNormal u c : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x; rw [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_or,
      not_lt, not_lt, SetLike.mem_coe, EuclideanSpace.mem_hyperplaneOfNormal_iff hu]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₂ h₁, fun h ↦ ⟨h.ge, h.le⟩⟩
  have hadd := measure_add_measure_compl (μ := μ) (hlt_meas.union hgt_meas)
  rwa [hcompl, hμ _ (EuclideanSpace.isEuclideanHyperplane_hyperplaneOfNormal hu c),
    add_zero] at hadd

/-- Every finite hyperplane-null measure `μ` on `EuclideanSpace ℝ (Fin d)` admits an offset `c : ℝ`
along any unit vector `u` bisecting `μ` into two open half-spaces each of mass
$\frac{1}{2} \mu(\mathbb{R}^d)$. -/
theorem MeasureTheory.exists_offset_bisect {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] (hμ : IsHyperplaneNull μ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ∃ c : ℝ, 2 * μ {x | c < inner ℝ u x} = μ Set.univ ∧
      2 * μ {x | inner ℝ u x < c} = μ Set.univ := by
  rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ μ.real Set.univ) with h0 | hpos
  · have huniv0 : μ Set.univ = 0 := (measureReal_eq_zero_iff (measure_ne_top μ _)).mp h0.symm
    refine ⟨0, ?_, ?_⟩ <;> rw [measure_mono_null (Set.subset_univ _) huniv0, huniv0, mul_zero]
  · let f : ℝ → ℝ := fun c ↦ μ.real {x | inner ℝ u x < c}
    have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun c ↦
      show ContinuousAt ((fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ μ.real {x | inner ℝ p.1 x < p.2}) ∘
          fun t : ℝ ↦ (u, t)) c from
        ContinuousAt.comp (continuousAt_halfSpace_measureReal hμ hu c)
          (Continuous.continuousAt (by fun_prop))
    obtain ⟨a, ha_lt, ha_le⟩ := (((tendsto_order.1 (tendsto_halfSpace_atBot μ u)).2 _
      (half_pos hpos)).and (Filter.eventually_le_atBot 0)).exists
    obtain ⟨b, hb_gt, hb_ge⟩ := (((tendsto_order.1 (tendsto_halfSpace_atTop μ u)).1 _
      (half_lt_self hpos)).and (Filter.eventually_ge_atTop 0)).exists
    obtain ⟨c, -, hc⟩ := intermediate_value_Icc (ha_le.trans hb_ge) hf_cont.continuousOn
      ⟨ha_lt.le, hb_gt.le⟩
    have hlt_real : 2 * μ.real {x | inner ℝ u x < c} = μ.real Set.univ := by
      dsimp only [f] at hc; linarith
    have hsum_real :
        μ.real {x | inner ℝ u x < c} + μ.real {x | c < inner ℝ u x} = μ.real Set.univ := by
      have hsum := congr_arg ENNReal.toReal (measure_halfSpace_lt_add_gt hμ hu c)
      rwa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hsum
    have hgt_real : 2 * μ.real {x | c < inner ℝ u x} = μ.real Set.univ := by linarith
    have hconv : ∀ {s : Set (EuclideanSpace ℝ (Fin d))},
        2 * μ.real s = μ.real Set.univ → 2 * μ s = μ Set.univ := fun hs ↦ by
      have h := congr_arg ENNReal.ofReal hs
      rwa [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ofReal_measureReal,
        ofReal_measureReal] at h
    exact ⟨c, hconv hgt_real, hconv hlt_real⟩

private lemma isNormalEquipartition_one_of_forall_bisect {d k : ℕ}
    {μ : Fin 1 → Measure (EuclideanSpace ℝ (Fin d))}
    {u : Fin k → EuclideanSpace ℝ (Fin d)} {c : Fin k → ℝ}
    (hc : ∀ i, 2 * μ 0 {x | c i < inner ℝ (u i) x} = μ 0 Set.univ ∧
      2 * μ 0 {x | inner ℝ (u i) x < c i} = μ 0 Set.univ) :
    MeasureTheory.IsNormalEquipartition 1 u c μ := by
  rw [MeasureTheory.isNormalEquipartition_def]
  intro r I hI ε
  rw [Subsingleton.elim r 0, pow_one]
  obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hI
  let idx₀ : ({i₀} : Finset (Fin k)) := ⟨i₀, Finset.mem_singleton_self i₀⟩
  have hsingleton : ∀ (b : Bool) (hε : ε idx₀ = b),
      EuclideanSpace.openOrthant u c {i₀} ε =
        {x | if b then c i₀ < inner ℝ (u i₀) x else inner ℝ (u i₀) x < c i₀} := fun b hε ↦ by
    ext x; rw [EuclideanSpace.mem_openOrthant_iff, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ hε ▸ hx idx₀, fun hx j ↦ ?_⟩
    have hj : j = idx₀ := Subtype.ext (Finset.mem_singleton.mp j.2)
    rw [hj, hε]; exact hx
  cases hε : ε idx₀
  · rw [hsingleton false hε]; exact (hc i₀).2
  · rw [hsingleton true hε]; exact (hc i₀).1

/-- For any single finite hyperplane-null measure `μ : Fin 1 → Measure (EuclideanSpace ℝ (Fin d))`
and any family of `k` unit vectors `u`, there exist offsets `c : Fin k → ℝ` forming a normal
$(k, 1)$-equipartition of `μ`. -/
theorem MeasureTheory.exists_offsets_isNormalEquipartition_one {d k : ℕ}
    {μ : Fin 1 → Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure (μ 0)]
    (hμ : IsHyperplaneNull (μ 0)) {u : Fin k → EuclideanSpace ℝ (Fin d)} (hu : ∀ i, ‖u i‖ = 1) :
    ∃ c : Fin k → ℝ, IsNormalEquipartition 1 u c μ := by
  choose c hc using fun i ↦ exists_offset_bisect hμ (hu i)
  exact ⟨c, isNormalEquipartition_one_of_forall_bisect hc⟩

/-- Whenever `k ≤ d`, dimension `d` admits orthogonal $(k, 1)$-equipartitions of any single finite
hyperplane-null measure on `EuclideanSpace ℝ (Fin d)`. -/
theorem MeasureTheory.admitsOrthogonalEquipartition_one_one {d k : ℕ} (hkd : k ≤ d) :
    AdmitsOrthogonalEquipartition d 1 k 1 := by
  rw [admitsOrthogonalEquipartition_def]
  intro μ hfin hnull
  have _ : IsFiniteMeasure (μ 0) := hfin 0
  let u : Fin k → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ EuclideanSpace.single (Fin.castLE hkd i) (1 : ℝ)
  have hu : Orthonormal ℝ u :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).comp _ (Fin.castLE_injective hkd)
  obtain ⟨c, hc⟩ := exists_offsets_isNormalEquipartition_one (hnull 0) hu.1
  exact (exists_isOrthogonalEquipartition_iff μ).mpr ⟨u, c, hu, hc⟩

/-- Dimension `d` admits orthogonal $(k, 1)$-equipartitions of a single measure if and only if
`k ≤ d`. -/
@[simp, grind =]
theorem MeasureTheory.admitsOrthogonalEquipartition_one_one_iff {d k : ℕ} :
    AdmitsOrthogonalEquipartition d 1 k 1 ↔ k ≤ d := by
  refine ⟨fun h ↦ ?_, admitsOrthogonalEquipartition_one_one⟩
  rw [admitsOrthogonalEquipartition_def] at h
  obtain ⟨H, horth, -⟩ := h (fun _ ↦ 0) (fun _ ↦ inferInstance) (fun _ _ _ ↦ rfl)
  exact horth.le_dim

/-- For every `k : ℕ`, the minimum orthogonal $(k, 1)$-equipartition dimension of a single measure
is $\Delta^*(1, k, 1) = k$. -/
@[simp, grind =]
theorem MeasureTheory.orthEquipartitionDim_one_one (k : ℕ) :
    orthEquipartitionDim 1 k 1 = k := by
  rw [orthEquipartitionDim_def]
  simp only [admitsOrthogonalEquipartition_one_one_iff]
  exact le_antisymm (Nat.sInf_le (le_rfl : k ≤ k)) (le_csInf ⟨k, (le_rfl : k ≤ k)⟩ fun _ hd ↦ hd)

/-! ### 3. Planar Orthogonal Quartering of Open-Positive Measures -/

private lemma strictMono_halfSpace_of_isOpenPosMeasure {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    StrictMono fun c : ℝ ↦ μ.real {x | inner ℝ u x < c} := by
  intro c₁ c₂ hc₁₂
  have hin : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ u x := by fun_prop
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | c₁ < inner ℝ u x ∧ inner ℝ u x < c₂}
  have hS_open : IsOpen S := (isOpen_lt continuous_const hin).inter (isOpen_lt hin continuous_const)
  have hS_ne : S.Nonempty := by
    refine ⟨((c₁ + c₂) / 2) • u, ?_⟩
    have hval : inner ℝ u (((c₁ + c₂) / 2) • u) = (c₁ + c₂) / 2 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    simp only [S, Set.mem_ofPred_eq, hval]; constructor <;> linarith
  have hS_pos : 0 < μ.real S :=
    ENNReal.toReal_pos (hS_open.measure_pos μ hS_ne).ne' (measure_ne_top μ S)
  have hdisj : Disjoint {x : EuclideanSpace ℝ (Fin d) | inner ℝ u x < c₁} S :=
    Set.disjoint_left.mpr fun _ (hx₁ : _ < _) hx₂ ↦ lt_asymm hx₁ hx₂.1
  have hsub : {x : EuclideanSpace ℝ (Fin d) | inner ℝ u x < c₁} ∪ S ⊆
      {x : EuclideanSpace ℝ (Fin d) | inner ℝ u x < c₂} :=
    fun _ hx ↦ hx.elim (fun h : _ < _ ↦ lt_trans h hc₁₂) And.right
  have hle : μ.real {x : EuclideanSpace ℝ (Fin d) | inner ℝ u x < c₁} + μ.real S ≤
      μ.real {x : EuclideanSpace ℝ (Fin d) | inner ℝ u x < c₂} := by
    rw [← measureReal_union hdisj hS_open.measurableSet]
    exact measureReal_mono hsub
  linarith

private noncomputable def medianOffset {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Classical.epsilon fun c : ℝ ↦
    2 * μ {x | c < inner ℝ u x} = μ Set.univ ∧ 2 * μ {x | inner ℝ u x < c} = μ Set.univ

private lemma medianOffset_spec {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ : MeasureTheory.IsHyperplaneNull μ) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    2 * μ {x | medianOffset μ u < inner ℝ u x} = μ Set.univ ∧
      2 * μ {x | inner ℝ u x < medianOffset μ u} = μ Set.univ :=
  Classical.epsilon_spec (MeasureTheory.exists_offset_bisect hμ hu)

private lemma medianOffset_real_lt {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ : MeasureTheory.IsHyperplaneNull μ) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    μ.real {x | inner ℝ u x < medianOffset μ u} = μ.real Set.univ / 2 := by
  have h := congr_arg ENNReal.toReal (medianOffset_spec hμ hu).2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  change 2 * μ.real {x | inner ℝ u x < medianOffset μ u} = μ.real Set.univ at h; linarith

private lemma medianOffset_real_gt {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ : MeasureTheory.IsHyperplaneNull μ) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    μ.real {x | medianOffset μ u < inner ℝ u x} = μ.real Set.univ / 2 := by
  have h := congr_arg ENNReal.toReal (medianOffset_spec hμ hu).1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  change 2 * μ.real {x | medianOffset μ u < inner ℝ u x} = μ.real Set.univ at h; linarith

private lemma medianOffset_neg {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hμ : MeasureTheory.IsHyperplaneNull μ) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    medianOffset μ (-u) = -medianOffset μ u := by
  have hnu : ‖-u‖ = 1 := by rw [norm_neg, hu]
  have hset : {x : EuclideanSpace ℝ (Fin d) | inner ℝ (-u) x < -medianOffset μ u} =
      {x : EuclideanSpace ℝ (Fin d) | medianOffset μ u < inner ℝ u x} := by
    ext x; simp only [Set.mem_ofPred_eq, inner_neg_left, neg_lt_neg_iff]
  exact (strictMono_halfSpace_of_isOpenPosMeasure hnu).injective
    ((medianOffset_real_lt hμ hnu).trans (hset ▸ medianOffset_real_gt hμ hu).symm)

private lemma continuousOn_medianOffset {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hμ : MeasureTheory.IsHyperplaneNull μ) :
    ContinuousOn (medianOffset μ) {u : EuclideanSpace ℝ (Fin d) | ‖u‖ = 1} := by
  intro u₀ hu₀
  rw [Set.mem_ofPred_eq] at hu₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let c₀ := medianOffset μ u₀
  have hsm₀ := strictMono_halfSpace_of_isOpenPosMeasure (μ := μ) hu₀
  have hlow : μ.real {x | inner ℝ u₀ x < c₀ - ε} < μ.real Set.univ / 2 :=
    (medianOffset_real_lt hμ hu₀) ▸ hsm₀ (by linarith)
  have hhigh : μ.real Set.univ / 2 < μ.real {x | inner ℝ u₀ x < c₀ + ε} :=
    (medianOffset_real_lt hμ hu₀) ▸ hsm₀ (by linarith)
  have hcont_low : ContinuousAt
      (fun u : EuclideanSpace ℝ (Fin d) ↦ μ.real {x | inner ℝ u x < c₀ - ε}) u₀ :=
    show ContinuousAt ((fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ μ.real {x | inner ℝ p.1 x < p.2}) ∘
        fun u : EuclideanSpace ℝ (Fin d) ↦ (u, c₀ - ε)) u₀ from
      ContinuousAt.comp (continuousAt_halfSpace_measureReal hμ hu₀ (c₀ - ε))
        (Continuous.continuousAt (by fun_prop))
  have hcont_high : ContinuousAt
      (fun u : EuclideanSpace ℝ (Fin d) ↦ μ.real {x | inner ℝ u x < c₀ + ε}) u₀ :=
    show ContinuousAt ((fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ μ.real {x | inner ℝ p.1 x < p.2}) ∘
        fun u : EuclideanSpace ℝ (Fin d) ↦ (u, c₀ + ε)) u₀ from
      ContinuousAt.comp (continuousAt_halfSpace_measureReal hμ hu₀ (c₀ + ε))
        (Continuous.continuousAt (by fun_prop))
  obtain ⟨δ₁, hδ₁, hball₁⟩ :=
    Metric.eventually_nhds_iff.mp ((tendsto_order.1 hcont_low).2 _ hlow)
  obtain ⟨δ₂, hδ₂, hball₂⟩ :=
    Metric.eventually_nhds_iff.mp ((tendsto_order.1 hcont_high).1 _ hhigh)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu hdist ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hu
  have hsm := strictMono_halfSpace_of_isOpenPosMeasure (μ := μ) hu
  have hlt₁ : c₀ - ε < medianOffset μ u :=
    hsm.lt_iff_lt.mp ((medianOffset_real_lt hμ hu).symm ▸
      hball₁ (lt_of_lt_of_le hdist (min_le_left _ _)))
  have hlt₂ : medianOffset μ u < c₀ + ε :=
    hsm.lt_iff_lt.mp ((medianOffset_real_lt hμ hu) ▸
      hball₂ (lt_of_lt_of_le hdist (min_le_right _ _)))
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma inner_planarComb (a₁ b₁ a₂ b₂ : ℝ) :
    inner ℝ (a₁ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        b₁ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (a₂ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        b₂ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = a₁ * a₂ + b₁ * b₂ := by
  have he := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)
  have h00 : inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 := by
    rw [real_inner_self_eq_norm_sq, he.1 0, one_pow]
  have h11 : inner ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 1 := by
    rw [real_inner_self_eq_norm_sq, he.1 1, one_pow]
  have h01 := he.2 (by decide : (0 : Fin 2) ≠ 1)
  have h10 := he.2 (by decide : (1 : Fin 2) ≠ 0)
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
    h00, h11, h01, h10, mul_one, mul_zero, add_zero, zero_add]
  ring

private noncomputable def planarFrame₁ (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.cos θ • EuclideanSpace.single 0 (1 : ℝ) + Real.sin θ • EuclideanSpace.single 1 (1 : ℝ)

private noncomputable def planarFrame₂ (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (-Real.sin θ) • EuclideanSpace.single 0 (1 : ℝ) + Real.cos θ • EuclideanSpace.single 1 (1 : ℝ)

private lemma norm_planarFrame₁ (θ : ℝ) : ‖planarFrame₁ θ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, planarFrame₁, inner_planarComb, ← sq, ← sq,
    Real.cos_sq_add_sin_sq, Real.sqrt_one]

private lemma norm_planarFrame₂ (θ : ℝ) : ‖planarFrame₂ θ‖ = 1 := by
  have htrig : (-Real.sin θ) * -Real.sin θ + Real.cos θ * Real.cos θ = 1 := by
    linear_combination Real.cos_sq_add_sin_sq θ
  rw [norm_eq_sqrt_real_inner, planarFrame₂, inner_planarComb, htrig, Real.sqrt_one]

private lemma orthonormal_planarFrame (θ : ℝ) :
    Orthonormal ℝ ![planarFrame₁ θ, planarFrame₂ θ] := by
  have horth₁₂ : inner ℝ (planarFrame₁ θ) (planarFrame₂ θ) = 0 := by
    rw [planarFrame₁, planarFrame₂, inner_planarComb]; ring
  refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
  · fin_cases i
    · exact norm_planarFrame₁ θ
    · exact norm_planarFrame₂ θ
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact horth₁₂
    · rw [real_inner_comm]; exact horth₁₂
    · exact absurd rfl hij

/-- Every finite hyperplane-null Borel measure on `EuclideanSpace ℝ (Fin 2)` that assigns positive
measure to nonempty open sets admits an orthogonal $(2, 2)$-equipartition by two perpendicular
lines into four open quadrants of equal mass. -/
theorem MeasureTheory.exists_isOrthogonalEquipartition_fin_two_of_isOpenPosMeasure
    (μ : Fin 1 → Measure (EuclideanSpace ℝ (Fin 2)))
    [IsFiniteMeasure (μ 0)] [(μ 0).IsOpenPosMeasure] (hμ : IsHyperplaneNull (μ 0)) :
    ∃ H : Fin 2 → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      IsOrthogonalEquipartition 2 H μ := by
  let u : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun θ ↦ ![planarFrame₁ θ, planarFrame₂ θ]
  let c : ℝ → Fin 2 → ℝ := fun θ i ↦ medianOffset (μ 0) (u θ i)
  let g : ℝ → ℝ := fun θ ↦ walshMoment (μ 0) (u θ) (c θ) Finset.univ
  have hu₁_cont : Continuous planarFrame₁ := by unfold planarFrame₁; fun_prop
  have hu₂_cont : Continuous planarFrame₂ := by unfold planarFrame₂; fun_prop
  have hu_cont : Continuous u := continuous_pi fun i ↦ by
    fin_cases i
    · exact hu₁_cont
    · exact hu₂_cont
  have hc_cont : Continuous c := continuous_pi fun i ↦
    (continuousOn_medianOffset hμ).comp_continuous ((continuous_apply i).comp hu_cont) fun θ ↦
      (orthonormal_planarFrame θ).1 i
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦
    show ContinuousAt ((fun p : (Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → ℝ) ↦
        walshMoment (μ 0) p.1 p.2 Finset.univ) ∘ fun t : ℝ ↦ (u t, c t)) θ from
      ContinuousAt.comp (continuousAt_walshMoment hμ (I := Finset.univ)
        (fun i _ ↦ (orthonormal_planarFrame θ).1 i)) (hu_cont.prodMk hc_cont).continuousAt
  have hu₁_pi : planarFrame₁ (Real.pi / 2) = planarFrame₂ 0 := by simp [planarFrame₁, planarFrame₂]
  have hu₂_pi : planarFrame₂ (Real.pi / 2) = -planarFrame₁ 0 := by simp [planarFrame₁, planarFrame₂]
  have hg_eq : ∀ θ : ℝ,
      g θ = ∫ x, (coordSign (medianOffset (μ 0) (planarFrame₁ θ)) (inner ℝ (planarFrame₁ θ) x) *
        coordSign (medianOffset (μ 0) (planarFrame₂ θ)) (inner ℝ (planarFrame₂ θ) x)) ∂(μ 0) :=
    fun θ ↦ by
      dsimp only [g, u, c]; rw [walshMoment_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [Fin.prod_univ_two]; rfl
  have hg_anti : g (Real.pi / 2) = -g 0 := by
    rw [hg_eq (Real.pi / 2), hg_eq 0, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hu₁_pi, hu₂_pi, medianOffset_neg hμ (norm_planarFrame₁ 0), inner_neg_left, coordSign_neg]
    ring
  have hpi_nonneg : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  obtain ⟨θ₀, -, hθ₀⟩ : ∃ θ₀ ∈ Set.Icc 0 (Real.pi / 2), g θ₀ = 0 := by
    rcases le_total (g 0) 0 with hg0 | hg0
    · exact intermediate_value_Icc hpi_nonneg hg_cont.continuousOn ⟨hg0, by linarith⟩
    · exact intermediate_value_Icc' hpi_nonneg hg_cont.continuousOn ⟨by linarith, hg0⟩
  rw [exists_isOrthogonalEquipartition_iff]
  have hfin_all : ∀ r : Fin 1, IsFiniteMeasure (μ r) := fun r ↦
    Subsingleton.elim r 0 ▸ inferInstance
  have hnull_all : ∀ r : Fin 1, IsHyperplaneNull (μ r) := fun r ↦ Subsingleton.elim r 0 ▸ hμ
  have hbisect : IsNormalEquipartition 1 (u θ₀) (c θ₀) μ :=
    isNormalEquipartition_one_of_forall_bisect fun i ↦
      medianOffset_spec hμ ((orthonormal_planarFrame θ₀).1 i)
  have hw₁ := (isNormalEquipartition_iff_walshMoment_eq_zero hnull_all
    (orthonormal_planarFrame θ₀).1 (by decide : 1 ≤ 2)).mp hbisect
  refine ⟨u θ₀, c θ₀, orthonormal_planarFrame θ₀, ?_⟩
  rw [isNormalEquipartition_iff_walshMoment_eq_zero hnull_all
    (orthonormal_planarFrame θ₀).1 le_rfl]
  intro r I hI1 hI2
  interval_cases hcard : I.card
  · exact hw₁ r I (le_of_eq hcard.symm) (le_of_eq hcard)
  · rw [Subsingleton.elim r 0,
      Finset.eq_of_subset_of_card_le (Finset.subset_univ I) (by simp [hcard])]
    exact hθ₀

/-! ### 4. Dirac Point-Mass Sharpness -/

/-- In positive dimension `1 ≤ d`, no Dirac point mass `Measure.dirac x₀` on
`EuclideanSpace ℝ (Fin d)` is hyperplane-null. -/
theorem MeasureTheory.not_isHyperplaneNull_dirac {d : ℕ} (hd : 1 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin d)) : ¬ IsHyperplaneNull (Measure.dirac x₀) := by
  intro hnull
  let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have hu : ‖u‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd⟩
  let H := EuclideanSpace.hyperplaneOfNormal u (inner ℝ u x₀)
  have hx₀ : x₀ ∈ (H : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [SetLike.mem_coe, EuclideanSpace.mem_hyperplaneOfNormal_iff hu]
  have hzero := hnull H (EuclideanSpace.isEuclideanHyperplane_hyperplaneOfNormal hu _)
  rw [Measure.dirac_apply_of_mem hx₀] at hzero
  exact one_ne_zero hzero

/-- When `1 ≤ n` and `n ≤ k`, no Dirac point mass `Measure.dirac x₀` on
`EuclideanSpace ℝ (Fin d)` admits a $(k, n)$-equipartition by affine hyperplanes. -/
theorem MeasureTheory.not_exists_isHyperplaneEquipartition_dirac {d k n : ℕ}
    (hn : 1 ≤ n) (hnk : n ≤ k) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ¬ ∃ H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      IsHyperplaneEquipartition n H (fun _ : Fin 1 ↦ Measure.dirac x₀) := by
  rintro ⟨H, -, u, c, -, heq⟩
  rw [isNormalEquipartition_def] at heq
  obtain ⟨I, -, hI⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin k))) (by simpa using hnk)
  let ε : I → Bool := fun _ ↦ true
  have hmass := heq 0 I hI ε
  rw [Measure.dirac_apply' x₀ (EuclideanSpace.measurableSet_openOrthant u c I ε),
    Measure.dirac_apply_of_mem (Set.mem_univ x₀)] at hmass
  by_cases hx : x₀ ∈ EuclideanSpace.openOrthant u c I ε
  · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one] at hmass
    exact (one_lt_pow₀ (by norm_num : (1 : ENNReal) < 2) (by omega)).ne' hmass
  · rw [Set.indicator_of_notMem hx, mul_zero] at hmass
    exact zero_ne_one hmass

/-- When `1 ≤ n` and `n ≤ k`, no Dirac point mass `Measure.dirac x₀` on
`EuclideanSpace ℝ (Fin d)` admits an orthogonal $(k, n)$-equipartition. -/
theorem MeasureTheory.not_exists_isOrthogonalEquipartition_dirac {d k n : ℕ}
    (hn : 1 ≤ n) (hnk : n ≤ k) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ¬ ∃ H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      IsOrthogonalEquipartition n H (fun _ : Fin 1 ↦ Measure.dirac x₀) := by
  rintro ⟨H, -, heq⟩; exact not_exists_isHyperplaneEquipartition_dirac hn hnk x₀ ⟨H, heq⟩

end PaperLib
