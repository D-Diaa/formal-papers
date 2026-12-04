module

public import PaperLib.Probability.Independence.NegativeAssociation
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Combinatorics.Pigeonhole

/-!
# Feder–Mihail Negative Association Criterion for Binary Constant-Sum Families

This module formalizes the Feder–Mihail (1992) theorem: any finite family of `{0, 1}`-valued
random variables with almost surely constant sum that satisfies hereditary conditional negative
correlation (`ProbabilityTheory.IsCondNegCorr`, pairwise nonpositive covariance under all
elementary coordinate conditionings `ProbabilityTheory.binaryCondEvent`) is negatively associated
(`ProbabilityTheory.IsNegAssociated`).

## Main declarations

* `ProbabilityTheory.binaryCondEvent`, `ProbabilityTheory.mem_binaryCondEvent_iff`:
  elementary coordinate-fixing events `{ω | ∀ i ∈ S₀, X i ω = 0} ∩ {ω | ∀ j ∈ S₁, X j ω = 1}`.
* `ProbabilityTheory.IsCondNegCorr`, `ProbabilityTheory.isCondNegCorr_iff`,
  `ProbabilityTheory.IsCondNegCorr.covariance_nonpos`, `ProbabilityTheory.IsCondNegCorr.cond`:
  hereditary conditional negative correlation under arbitrary coordinate conditionings.
* `ProbabilityTheory.isNegAssociated_of_isCondNegCorr`,
  `ProbabilityTheory.IsCondNegCorr.isNegAssociated`,
  `ProbabilityTheory.isNegAssociated_of_isCondNegCorr_of_zero_or_one`:
  the Feder–Mihail criterion proving negative association from constant-sum binary hereditary
  conditional negative correlation.
* `ProbabilityTheory.exists_isCondNegCorr_const_sum_isNegAssociated`,
  `ProbabilityTheory.exists_pairwise_cov_nonpos_const_sum_not_isNegAssociated`:
  non-vacuity and sharpness witnesses showing nontrivial negative association via Feder–Mihail and
  that unconditional pairwise negative correlation with constant binary sum does not suffice.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Binary coordinate conditioning events and hereditary conditional negative correlation -/

section CondNegCorrCore

variable {Ω ι κ : Type*}

/-- Elementary binary coordinate conditioning event: coordinates in `S₀` equal `0` and coordinates
in `S₁` equal `1`. -/
def binaryCondEvent (X : ι → Ω → ℝ) (S₀ S₁ : Finset ι) : Set Ω :=
  (⋂ i ∈ S₀, {ω | X i ω = 0}) ∩ (⋂ j ∈ S₁, {ω | X j ω = 1})

/-- Definitional equality for `ProbabilityTheory.binaryCondEvent` . -/
theorem binaryCondEvent_def (X : ι → Ω → ℝ) (S₀ S₁ : Finset ι) :
    binaryCondEvent X S₀ S₁ = (⋂ i ∈ S₀, {ω | X i ω = 0}) ∩ (⋂ j ∈ S₁, {ω | X j ω = 1}) := by
  rfl

/-- Membership characterization for `ProbabilityTheory.binaryCondEvent` . -/
@[simp, grind =]
theorem mem_binaryCondEvent_iff {X : ι → Ω → ℝ} {S₀ S₁ : Finset ι} {ω : Ω} :
    ω ∈ binaryCondEvent X S₀ S₁ ↔ (∀ i ∈ S₀, X i ω = 0) ∧ (∀ j ∈ S₁, X j ω = 1) := by
  simp [binaryCondEvent]

/-- Conditioning on empty index sets gives the whole space `Set.univ` . -/
@[simp]
theorem binaryCondEvent_empty (X : ι → Ω → ℝ) :
    binaryCondEvent X ∅ ∅ = Set.univ := by
  ext ω; simp

/-- Conditioning on overlapping sets `S₀` and `S₁` yields the empty event. -/
theorem binaryCondEvent_eq_empty_of_not_disjoint (X : ι → Ω → ℝ) {S₀ S₁ : Finset ι}
    (h : ¬ Disjoint S₀ S₁) : binaryCondEvent X S₀ S₁ = ∅ := by
  rw [Finset.not_disjoint_iff] at h
  rcases h with ⟨i, hi₀, hi₁⟩
  ext ω; simp only [mem_binaryCondEvent_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro h0 h1
  have := (h0 i hi₀).symm.trans (h1 i hi₁)
  norm_num at this

/-- Inserting a `0`-fixed coordinate intersects with `{ω | X x ω = 0}` . -/
theorem binaryCondEvent_insert_left [DecidableEq ι] (X : ι → Ω → ℝ) (x : ι) (S₀ S₁ : Finset ι) :
    binaryCondEvent X (insert x S₀) S₁ = binaryCondEvent X S₀ S₁ ∩ {ω | X x ω = 0} := by
  ext ω; simp only [mem_binaryCondEvent_iff, Finset.mem_insert, forall_eq_or_imp,
    Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

/-- Inserting a `1`-fixed coordinate intersects with `{ω | X x ω = 1}` . -/
theorem binaryCondEvent_insert_right [DecidableEq ι] (X : ι → Ω → ℝ) (x : ι) (S₀ S₁ : Finset ι) :
    binaryCondEvent X S₀ (insert x S₁) = binaryCondEvent X S₀ S₁ ∩ {ω | X x ω = 1} := by
  ext ω; simp only [mem_binaryCondEvent_iff, Finset.mem_insert, forall_eq_or_imp,
    Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

/-- Intersecting two elementary conditioning events combines the fixed coordinate sets. -/
theorem binaryCondEvent_inter [DecidableEq ι] (X : ι → Ω → ℝ) (T₀ T₁ S₀ S₁ : Finset ι) :
    binaryCondEvent X T₀ T₁ ∩ binaryCondEvent X S₀ S₁ =
      binaryCondEvent X (T₀ ∪ S₀) (T₁ ∪ S₁) := by
  ext ω; simp only [Set.mem_inter_iff, mem_binaryCondEvent_iff, Finset.mem_union,
    or_imp, forall_and]
  tauto

/-- Reindexing coordinates by `σ : κ → ι` corresponds to mapping the conditioning sets. -/
theorem binaryCondEvent_map (X : ι → Ω → ℝ) (σ : κ ↪ ι) (S₀ S₁ : Finset κ) :
    binaryCondEvent (fun k ↦ X (σ k)) S₀ S₁ = binaryCondEvent X (S₀.map σ) (S₁.map σ) := by
  ext ω; simp

section Measurable

variable [MeasurableSpace Ω]

/-- An elementary conditioning event is measurable whenever the coordinates in `S₀ ∪ S₁` are
measurable. -/
theorem measurableSet_binaryCondEvent {X : ι → Ω → ℝ} {S₀ S₁ : Finset ι}
    (h0 : ∀ i ∈ S₀, Measurable (X i)) (h1 : ∀ j ∈ S₁, Measurable (X j)) :
    MeasurableSet (binaryCondEvent X S₀ S₁) := by
  refine (MeasurableSet.biInter S₀.countable_toSet fun i hi ↦ ?_).inter
    (MeasurableSet.biInter S₁.countable_toSet fun j hj ↦ ?_)
  · exact (h0 i hi) (measurableSet_singleton 0)
  · exact (h1 j hj) (measurableSet_singleton 1)

/-- Conditioning events are `P`-almost everywhere equal for coordinatewise `P`-almost everywhere
equal families. -/
theorem binaryCondEvent_ae_eq {X Y : ι → Ω → ℝ} {P : Measure Ω} (hXY : ∀ i, X i =ᵐ[P] Y i)
    (S₀ S₁ : Finset ι) : binaryCondEvent X S₀ S₁ =ᵐ[P] binaryCondEvent Y S₀ S₁ := by
  have h0 : (⋂ i ∈ S₀, {ω | X i ω = 0} : Set Ω) =ᵐ[P] ⋂ i ∈ S₀, {ω | Y i ω = 0} :=
    EventuallyEqSet.biInter S₀.finite_toSet fun i _ ↦
      (hXY i).mono fun _ hω ↦ by simp [hω]
  have h1 : (⋂ j ∈ S₁, {ω | X j ω = 1} : Set Ω) =ᵐ[P] ⋂ j ∈ S₁, {ω | Y j ω = 1} :=
    EventuallyEqSet.biInter S₁.finite_toSet fun j _ ↦
      (hXY j).mono fun _ hω ↦ by simp [hω]
  exact h0.inter h1

/-- A real-valued family `X : ι → Ω → ℝ` satisfies **hereditary conditional negative correlation**
(`IsCondNegCorr`) under `P` if under every positive-measure elementary binary conditioning fixing
disjoint finite sets `S₀` to `0` and `S₁` to `1`, every pair of distinct unfixed coordinates has
nonpositive covariance. -/
def IsCondNegCorr (X : ι → Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  ∀ (S₀ S₁ : Finset ι), Disjoint S₀ S₁ → P (binaryCondEvent X S₀ S₁) ≠ 0 →
    ∀ ⦃i j : ι⦄, i ∉ S₀ → i ∉ S₁ → j ∉ S₀ → j ∉ S₁ → i ≠ j →
      cov[X i, X j; P[|binaryCondEvent X S₀ S₁]] ≤ 0

/-- Definitional equality for `ProbabilityTheory.IsCondNegCorr` . -/
theorem isCondNegCorr_def (X : ι → Ω → ℝ) (P : Measure Ω) :
    IsCondNegCorr X P =
      ∀ (S₀ S₁ : Finset ι), Disjoint S₀ S₁ → P (binaryCondEvent X S₀ S₁) ≠ 0 →
        ∀ ⦃i j : ι⦄, i ∉ S₀ → i ∉ S₁ → j ∉ S₀ → j ∉ S₁ → i ≠ j →
          cov[X i, X j; P[|binaryCondEvent X S₀ S₁]] ≤ 0 := by rfl

/-- Characterization of `ProbabilityTheory.IsCondNegCorr` . -/
@[grind =]
theorem isCondNegCorr_iff {X : ι → Ω → ℝ} {P : Measure Ω} :
    IsCondNegCorr X P ↔
      ∀ (S₀ S₁ : Finset ι), Disjoint S₀ S₁ → P (binaryCondEvent X S₀ S₁) ≠ 0 →
        ∀ ⦃i j : ι⦄, i ∉ S₀ → i ∉ S₁ → j ∉ S₀ → j ∉ S₁ → i ≠ j →
          cov[X i, X j; P[|binaryCondEvent X S₀ S₁]] ≤ 0 := by rfl

/-- Hereditary conditional negative correlation under the zero measure holds automatically. -/
@[simp]
theorem isCondNegCorr_zero_measure (X : ι → Ω → ℝ) :
    IsCondNegCorr X (0 : Measure Ω) := fun _ _ _ h ↦ (h rfl).elim

/-- Every family indexed by a subsingleton type satisfies `ProbabilityTheory.IsCondNegCorr` . -/
theorem isCondNegCorr_of_subsingleton [Subsingleton ι] (X : ι → Ω → ℝ) (P : Measure Ω) :
    IsCondNegCorr X P := fun _ _ _ _ i j _ _ _ _ hij ↦ (hij (Subsingleton.elim i j)).elim

/-- Every deterministic family satisfies `ProbabilityTheory.IsCondNegCorr` under any finite
measure. -/
theorem isCondNegCorr_const {P : Measure Ω} [IsFiniteMeasure P] (c : ι → ℝ) :
    IsCondNegCorr (fun i _ ↦ c i) P := by
  intro S₀ S₁ _ hP i j _ _ _ _ _
  have : IsProbabilityMeasure P[|binaryCondEvent (fun i _ ↦ c i) S₀ S₁] :=
    cond_isProbabilityMeasure hP
  change cov[fun _ : Ω ↦ c i, fun _ : Ω ↦ c j; _] ≤ 0
  simp

/-- Elimination rule for `ProbabilityTheory.IsCondNegCorr` on any positive-measure conditioning
event without requiring an explicit disjointness proof. -/
theorem IsCondNegCorr.covariance_nonpos_cond {X : ι → Ω → ℝ} {P : Measure Ω}
    (hX : IsCondNegCorr X P) {S₀ S₁ : Finset ι} (hP : P (binaryCondEvent X S₀ S₁) ≠ 0)
    {i j : ι} (hi₀ : i ∉ S₀) (hi₁ : i ∉ S₁) (hj₀ : j ∉ S₀) (hj₁ : j ∉ S₁) (hij : i ≠ j) :
    cov[X i, X j; P[|binaryCondEvent X S₀ S₁]] ≤ 0 := by
  by_cases hd : Disjoint S₀ S₁
  · exact hX S₀ S₁ hd hP hi₀ hi₁ hj₀ hj₁ hij
  · exact (hP (by rw [binaryCondEvent_eq_empty_of_not_disjoint X hd, measure_empty])).elim

/-- Distinct coordinates of a family satisfying `ProbabilityTheory.IsCondNegCorr` on a probability
space have nonpositive unconditional covariance. -/
theorem IsCondNegCorr.covariance_nonpos {X : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsCondNegCorr X P) {i j : ι} (hij : i ≠ j) : cov[X i, X j; P] ≤ 0 := by
  have h := hX ∅ ∅ (Finset.disjoint_empty_left ∅) (by simp)
    (by simp) (by simp) (by simp) (by simp) hij
  simpa using h

/-- Coordinatewise `P`-almost everywhere equality preserves `ProbabilityTheory.IsCondNegCorr` . -/
theorem IsCondNegCorr.congr {X Y : ι → Ω → ℝ} {P : Measure Ω}
    (hX : IsCondNegCorr X P) (hXY : ∀ i, X i =ᵐ[P] Y i) : IsCondNegCorr Y P := by
  intro S₀ S₁ hd hPY i j hi₀ hi₁ hj₀ hj₁ hij
  have hev : binaryCondEvent X S₀ S₁ =ᵐ[P] binaryCondEvent Y S₀ S₁ :=
    binaryCondEvent_ae_eq hXY S₀ S₁
  have hmeas : P (binaryCondEvent X S₀ S₁) = P (binaryCondEvent Y S₀ S₁) := measure_congr hev
  have hcond : P[|binaryCondEvent X S₀ S₁] = P[|binaryCondEvent Y S₀ S₁] := by
    rw [cond, cond, hmeas, Measure.restrict_congr_set hev]
  have hPX : P (binaryCondEvent X S₀ S₁) ≠ 0 := hmeas ▸ hPY
  have hi_ae : X i =ᵐ[P[|binaryCondEvent Y S₀ S₁]] Y i := cond_absolutelyContinuous (hXY i)
  have hj_ae : X j =ᵐ[P[|binaryCondEvent Y S₀ S₁]] Y j := cond_absolutelyContinuous (hXY j)
  have hcov : cov[X i, X j; P[|binaryCondEvent X S₀ S₁]] =
      cov[Y i, Y j; P[|binaryCondEvent Y S₀ S₁]] := by
    rw [hcond]
    refine integral_congr_ae ?_
    filter_upwards [hi_ae, hj_ae] with ω hωi hωj
    rw [hωi, hωj, integral_congr_ae hi_ae, integral_congr_ae hj_ae]
  rw [← hcov]
  exact hX S₀ S₁ hd hPX hi₀ hi₁ hj₀ hj₁ hij

/-- Coordinatewise `P`-almost everywhere equal families have equivalent hereditary conditional
negative correlation. -/
theorem isCondNegCorr_congr {X Y : ι → Ω → ℝ} {P : Measure Ω} (hXY : ∀ i, X i =ᵐ[P] Y i) :
    IsCondNegCorr X P ↔ IsCondNegCorr Y P :=
  ⟨fun h ↦ h.congr hXY, fun h ↦ h.congr fun i ↦ (hXY i).symm⟩

/-- Injective reindexing preserves `ProbabilityTheory.IsCondNegCorr` . -/
theorem IsCondNegCorr.reindex {X : ι → Ω → ℝ} {P : Measure Ω}
    (hX : IsCondNegCorr X P) {σ : κ → ι} (hσ : Injective σ) :
    IsCondNegCorr (fun k ↦ X (σ k)) P := by
  intro S₀ S₁ _ hP i j hi₀ hi₁ hj₀ hj₁ hij
  let emb : κ ↪ ι := ⟨σ, hσ⟩
  have hmap : binaryCondEvent (fun k ↦ X (σ k)) S₀ S₁ =
      binaryCondEvent X (S₀.map emb) (S₁.map emb) :=
    binaryCondEvent_map X emb S₀ S₁
  rw [hmap] at hP ⊢
  exact hX.covariance_nonpos_cond hP (by simpa [emb, hσ.eq_iff] using hi₀)
    (by simpa [emb, hσ.eq_iff] using hi₁) (by simpa [emb, hσ.eq_iff] using hj₀)
    (by simpa [emb, hσ.eq_iff] using hj₁) (hσ.ne hij)

/-- Hereditary conditional negative correlation is preserved under conditioning on any
positive-measure elementary event `binaryCondEvent X T₀ T₁` when coordinates are measurable. -/
theorem IsCondNegCorr.cond {X : ι → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : IsCondNegCorr X P) (hX_meas : ∀ k, Measurable (X k)) {T₀ T₁ : Finset ι} :
    IsCondNegCorr X P[|binaryCondEvent X T₀ T₁] := by
  classical
  intro S₀ S₁ _ hPS i j hi₀ hi₁ hj₀ hj₁ hij
  have hET : MeasurableSet (binaryCondEvent X T₀ T₁) :=
    measurableSet_binaryCondEvent (fun k _ ↦ hX_meas k) (fun k _ ↦ hX_meas k)
  have hES : MeasurableSet (binaryCondEvent X S₀ S₁) :=
    measurableSet_binaryCondEvent (fun k _ ↦ hX_meas k) (fun k _ ↦ hX_meas k)
  have hPT : P (binaryCondEvent X T₀ T₁) ≠ 0 := by
    intro h0
    have hcond0 : P[|binaryCondEvent X T₀ T₁] = 0 := cond_eq_zero.mpr (Or.inr h0)
    rw [hcond0] at hPS
    exact hPS rfl
  have hPTS : P (binaryCondEvent X (T₀ ∪ S₀) (T₁ ∪ S₁)) ≠ 0 := by
    rw [← binaryCondEvent_inter]
    intro h0
    rw [cond_apply hET, h0, mul_zero] at hPS
    exact hPS rfl
  have hcc : P[|binaryCondEvent X T₀ T₁][|binaryCondEvent X S₀ S₁] =
      P[|binaryCondEvent X (T₀ ∪ S₀) (T₁ ∪ S₁)] := by
    rw [cond_cond_eq_cond_inter hET hES, binaryCondEvent_inter]
  rw [hcc]
  have hE_m : MeasurableSet (binaryCondEvent X (T₀ ∪ S₀) (T₁ ∪ S₁)) :=
    measurableSet_binaryCondEvent (fun k _ ↦ hX_meas k) (fun k _ ↦ hX_meas k)
  by_cases hiT0 : i ∈ T₀
  · have hi_ae : X i =ᵐ[P[|binaryCondEvent X (T₀ ∪ S₀) (T₁ ∪ S₁)]] 0 :=
      (ae_cond_mem hE_m).mono fun ω hω ↦
        (mem_binaryCondEvent_iff.mp hω).1 i (Finset.mem_union_left S₀ hiT0)
    have hcov0 : cov[X i, X j; P[|binaryCondEvent X (T₀ ∪ S₀) (T₁ ∪ S₁)]] =
        cov[0, X j; P[|binaryCondEvent X (T₀ ∪ S₀) (T₁ ∪ S₁)]] := by
      refine integral_congr_ae ?_
      filter_upwards [hi_ae] with ω hω
      rw [hω, integral_congr_ae hi_ae]
    rw [hcov0, covariance_zero_left]
  · by_cases hiT1 : i ∈ T₁
    · have hi_ae : X i =ᵐ[P[|binaryCondEvent X (T₀ ∪ S₀) (T₁ ∪ S₁)]] fun _ ↦ 1 :=
        (ae_cond_mem hE_m).mono fun ω hω ↦
          (mem_binaryCondEvent_iff.mp hω).2 i (Finset.mem_union_left S₁ hiT1)
      have : IsProbabilityMeasure P[|binaryCondEvent X (T₀ ∪ S₀) (T₁ ∪ S₁)] :=
        cond_isProbabilityMeasure hPTS
      have hcov1 : cov[X i, X j; P[|binaryCondEvent X (T₀ ∪ S₀) (T₁ ∪ S₁)]] =
          cov[fun _ ↦ 1, X j; P[|binaryCondEvent X (T₀ ∪ S₀) (T₁ ∪ S₁)]] := by
        refine integral_congr_ae ?_
        filter_upwards [hi_ae] with ω hω
        rw [hω, integral_congr_ae hi_ae]
      rw [hcov1, covariance_const_left]
    · by_cases hjT0 : j ∈ T₀
      · have hj_ae : X j =ᵐ[P[|binaryCondEvent X (T₀ ∪ S₀) (T₁ ∪ S₁)]] 0 :=
          (ae_cond_mem hE_m).mono fun ω hω ↦
            (mem_binaryCondEvent_iff.mp hω).1 j (Finset.mem_union_left S₀ hjT0)
        have hcov0 : cov[X i, X j; P[|binaryCondEvent X (T₀ ∪ S₀) (T₁ ∪ S₁)]] =
            cov[X i, 0; P[|binaryCondEvent X (T₀ ∪ S₀) (T₁ ∪ S₁)]] := by
          refine integral_congr_ae ?_
          filter_upwards [hj_ae] with ω hω
          rw [hω, integral_congr_ae hj_ae]
        rw [hcov0, covariance_zero_right]
      · by_cases hjT1 : j ∈ T₁
        · have hj_ae : X j =ᵐ[P[|binaryCondEvent X (T₀ ∪ S₀) (T₁ ∪ S₁)]] fun _ ↦ 1 :=
            (ae_cond_mem hE_m).mono fun ω hω ↦
              (mem_binaryCondEvent_iff.mp hω).2 j (Finset.mem_union_left S₁ hjT1)
          have : IsProbabilityMeasure P[|binaryCondEvent X (T₀ ∪ S₀) (T₁ ∪ S₁)] :=
            cond_isProbabilityMeasure hPTS
          have hcov1 : cov[X i, X j; P[|binaryCondEvent X (T₀ ∪ S₀) (T₁ ∪ S₁)]] =
              cov[X i, fun _ ↦ 1; P[|binaryCondEvent X (T₀ ∪ S₀) (T₁ ∪ S₁)]] := by
            refine integral_congr_ae ?_
            filter_upwards [hj_ae] with ω hω
            rw [hω, integral_congr_ae hj_ae]
          rw [hcov1, covariance_const_right]
        · exact hX.covariance_nonpos_cond hPTS
            (Finset.notMem_union.mpr ⟨hiT0, hi₀⟩) (Finset.notMem_union.mpr ⟨hiT1, hi₁⟩)
            (Finset.notMem_union.mpr ⟨hjT0, hj₀⟩) (Finset.notMem_union.mpr ⟨hjT1, hj₁⟩) hij

end Measurable

end CondNegCorrCore

/-! ### Auxiliary binary covariance decomposition and Feder–Mihail induction -/

section FederMihailProof

private lemma memLp_two_of_monotone_binary {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i))
    (hX_bin : ∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1)
    {A : Finset ι} {f : ((i : A) → ℝ) → ℝ}
    (hf : Monotone f) (hfm : Measurable f) :
    MemLp (fun ω ↦ f (fun i ↦ X i.1 ω)) 2 P := by
  let M : ℝ := max |f (fun _ ↦ 0)| |f (fun _ ↦ 1)|
  have hM : ∀ᵐ ω ∂P, ‖f (fun i ↦ X i.1 ω)‖ ≤ M := by
    have hall : ∀ᵐ ω ∂P, ∀ i : A, X i.1 ω = 0 ∨ X i.1 ω = 1 :=
      ae_all_iff.mpr fun i ↦ hX_bin i.1
    filter_upwards [hall] with ω hω
    have h0 : (fun _ : A ↦ (0 : ℝ)) ≤ fun i ↦ X i.1 ω := fun i ↦ by
      rcases hω i with h | h <;> simp [h]
    have h1 : (fun i : A ↦ X i.1 ω) ≤ fun _ ↦ (1 : ℝ) := fun i ↦ by
      rcases hω i with h | h <;> simp [h]
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (hf h0))
    · exact (hf h1).trans ((le_abs_self _).trans (le_max_right _ _))
  exact MemLp.of_bound
    (hfm.comp (measurable_pi_iff.mpr fun i : A ↦ hX_meas i.1)).aestronglyMeasurable M hM

private lemma memLp_two_binary_coord {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY_meas : Measurable Y) (hY_bin : ∀ᵐ ω ∂P, Y ω = 0 ∨ Y ω = 1) :
    MemLp Y 2 P := by
  refine MemLp.of_bound hY_meas.aestronglyMeasurable 1 ?_
  filter_upwards [hY_bin] with ω hω
  rw [Real.norm_eq_abs]
  rcases hω with h | h <;> simp [h]

private lemma binary_cond_memLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : Set Ω} (hPE : P E ≠ 0)
    {U : Ω → ℝ} (hU : MemLp U 2 P) :
    MemLp U 2 P[|E] := by
  have hlt : (P E)⁻¹ < ∞ := ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hPE)
  exact (hU.restrict E).smul_measure hlt.ne

private lemma binary_total_covariance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z U V : Ω → ℝ}
    (hZ_meas : Measurable Z) (hZ_bin : ∀ᵐ ω ∂P, Z ω = 0 ∨ Z ω = 1)
    (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    Var[Z; P] = P.real {ω | Z ω = 1} * P.real {ω | Z ω = 0} ∧
    Var[Z; P] * cov[U, V; P] =
      Var[Z; P] * (P.real {ω | Z ω = 1} * cov[U, V; P[|{ω | Z ω = 1}]] +
        P.real {ω | Z ω = 0} * cov[U, V; P[|{ω | Z ω = 0}]]) +
      cov[U, Z; P] * cov[V, Z; P] := by
  let E₁ : Set Ω := {ω | Z ω = 1}
  let E₀ : Set Ω := {ω | Z ω = 0}
  have hE₁_m : MeasurableSet E₁ := hZ_meas (measurableSet_singleton 1)
  have hE₀_m : MeasurableSet E₀ := hZ_meas (measurableSet_singleton 0)
  have hZ2 : MemLp Z 2 P := memLp_two_binary_coord hZ_meas hZ_bin
  have hdisj : Disjoint E₁ E₀ := Set.disjoint_left.mpr fun ω h1 h0 ↦ by
    have : (1 : ℝ) = 0 := h1.symm.trans h0
    norm_num at this
  have hunion_ae : (E₁ ∪ E₀ : Set Ω) =ᵐ[P] Set.univ := by
    filter_upwards [hZ_bin] with ω hω
    refine ⟨fun _ ↦ Set.mem_univ ω, fun _ ↦ ?_⟩
    rcases hω with h0 | h1
    · exact Or.inr h0
    · exact Or.inl h1
  have hp_sum : P.real E₁ + P.real E₀ = 1 := by
    rw [← measureReal_union hdisj hE₀_m, measureReal_congr hunion_ae, probReal_univ]
  have hZ_ind : Z =ᵐ[P] E₁.indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hZ_bin] with ω hω
    rcases hω with h0 | h1
    · have hnot : ω ∉ E₁ := fun h ↦ by simp [E₁, h0] at h
      simp [h0, Set.indicator_of_notMem hnot]
    · have hmem : ω ∈ E₁ := h1
      simp [h1, Set.indicator_of_mem hmem]
  have hEZ : ∫ ω, Z ω ∂P = P.real E₁ := by
    rw [integral_congr_ae hZ_ind, integral_indicator_const _ hE₁_m, smul_eq_mul, mul_one]
  have hZ_sq : (Z ^ 2 : Ω → ℝ) =ᵐ[P] Z := by
    filter_upwards [hZ_bin] with ω hω
    rcases hω with h0 | h1 <;> simp [*]
  have hvar : Var[Z; P] = P.real E₁ * P.real E₀ := by
    rw [variance_eq_sub hZ2, integral_congr_ae hZ_sq, hEZ]
    have hp0 : P.real E₀ = 1 - P.real E₁ := by linarith
    rw [hp0]; ring
  refine ⟨hvar, ?_⟩
  by_cases h1_zero : P E₁ = 0
  · have hp1 : P.real E₁ = 0 := by simp [measureReal_def, h1_zero]
    have hZ0 : Z =ᵐ[P] 0 := by
      filter_upwards [hZ_bin, (ae_iff.mpr (by simpa using h1_zero) : ∀ᵐ ω ∂P, ω ∉ E₁)] with
        ω hω hnot
      rcases hω with h0 | h1
      · exact h0
      · exact (hnot h1).elim
    have hcovU : cov[U, Z; P] = 0 := by
      have : cov[U, Z; P] = cov[U, 0; P] := by
        refine integral_congr_ae ?_
        filter_upwards [hZ0] with ω hω
        rw [hω, integral_congr_ae hZ0]
      rw [this, covariance_zero_right]
    have hcovV : cov[V, Z; P] = 0 := by
      have : cov[V, Z; P] = cov[V, 0; P] := by
        refine integral_congr_ae ?_
        filter_upwards [hZ0] with ω hω
        rw [hω, integral_congr_ae hZ0]
      rw [this, covariance_zero_right]
    rw [hvar, hp1, zero_mul, zero_mul, zero_mul, hcovU, hcovV, mul_zero, add_zero]
  by_cases h0_zero : P E₀ = 0
  · have hp0 : P.real E₀ = 0 := by simp [measureReal_def, h0_zero]
    have hZ1 : Z =ᵐ[P] fun _ ↦ 1 := by
      filter_upwards [hZ_bin, (ae_iff.mpr (by simpa using h0_zero) : ∀ᵐ ω ∂P, ω ∉ E₀)] with
        ω hω hnot
      rcases hω with h0 | h1
      · exact (hnot h0).elim
      · exact h1
    have hcovU : cov[U, Z; P] = 0 := by
      have : cov[U, Z; P] = cov[U, fun _ ↦ 1; P] := by
        refine integral_congr_ae ?_
        filter_upwards [hZ1] with ω hω
        rw [hω, integral_congr_ae hZ1]
      rw [this, covariance_const_right]
    have hcovV : cov[V, Z; P] = 0 := by
      have : cov[V, Z; P] = cov[V, fun _ ↦ 1; P] := by
        refine integral_congr_ae ?_
        filter_upwards [hZ1] with ω hω
        rw [hω, integral_congr_ae hZ1]
      rw [this, covariance_const_right]
    rw [hvar, hp0, mul_zero, zero_mul, zero_mul, hcovU, hcovV, mul_zero, add_zero]
  have hP1 : IsProbabilityMeasure P[|E₁] := cond_isProbabilityMeasure h1_zero
  have hP0 : IsProbabilityMeasure P[|E₀] := cond_isProbabilityMeasure h0_zero
  have hU1 : MemLp U 2 P[|E₁] := binary_cond_memLp h1_zero hU
  have hU0 : MemLp U 2 P[|E₀] := binary_cond_memLp h0_zero hU
  have hV1 : MemLp V 2 P[|E₁] := binary_cond_memLp h1_zero hV
  have hV0 : MemLp V 2 P[|E₀] := binary_cond_memLp h0_zero hV
  have hsplit_int {H : Ω → ℝ} (hH : Integrable H P) :
      ∫ ω, H ω ∂P = P.real E₁ * ∫ ω, H ω ∂P[|E₁] + P.real E₀ * ∫ ω, H ω ∂P[|E₀] := by
    have hp1_ne : P.real E₁ ≠ 0 := by
      rw [measureReal_def]; exact (ENNReal.toReal_pos h1_zero (measure_ne_top P E₁)).ne'
    have hp0_ne : P.real E₀ ≠ 0 := by
      rw [measureReal_def]; exact (ENNReal.toReal_pos h0_zero (measure_ne_top P E₀)).ne'
    have h1_res : ∫ ω in E₁, H ω ∂P = P.real E₁ * ∫ ω, H ω ∂P[|E₁] := by
      change ∫ ω in E₁, H ω ∂P = P.real E₁ * ∫ ω, H ω ∂((P E₁)⁻¹ • P.restrict E₁)
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← measureReal_def,
        mul_inv_cancel_left₀ hp1_ne]
    have h0_res : ∫ ω in E₀, H ω ∂P = P.real E₀ * ∫ ω, H ω ∂P[|E₀] := by
      change ∫ ω in E₀, H ω ∂P = P.real E₀ * ∫ ω, H ω ∂((P E₀)⁻¹ • P.restrict E₀)
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← measureReal_def,
        mul_inv_cancel_left₀ hp0_ne]
    rw [← setIntegral_univ, ← setIntegral_congr_set hunion_ae,
      setIntegral_union hdisj hE₀_m hH.integrableOn hH.integrableOn,
      h1_res, h0_res]
  have hEU := hsplit_int (hU.integrable one_le_two)
  have hEV := hsplit_int (hV.integrable one_le_two)
  have hEUV : ∫ ω, U ω * V ω ∂P =
      P.real E₁ * ∫ ω, U ω * V ω ∂P[|E₁] + P.real E₀ * ∫ ω, U ω * V ω ∂P[|E₀] :=
    hsplit_int (hU.integrable_mul hV)
  have hU_mul_Z : (fun ω ↦ U ω * Z ω) =ᵐ[P] E₁.indicator U := by
    filter_upwards [hZ_ind] with ω hω
    rw [hω]; by_cases hmem : ω ∈ E₁ <;> simp [hmem]
  have hV_mul_Z : (fun ω ↦ V ω * Z ω) =ᵐ[P] E₁.indicator V := by
    filter_upwards [hZ_ind] with ω hω
    rw [hω]; by_cases hmem : ω ∈ E₁ <;> simp [hmem]
  have hp1_ne : P.real E₁ ≠ 0 := by
    rw [measureReal_def]; exact (ENNReal.toReal_pos h1_zero (measure_ne_top P E₁)).ne'
  have hEUZ : ∫ ω, U ω * Z ω ∂P = P.real E₁ * ∫ ω, U ω ∂P[|E₁] := by
    rw [integral_congr_ae hU_mul_Z, integral_indicator hE₁_m]
    change ∫ ω in E₁, U ω ∂P = P.real E₁ * ∫ ω, U ω ∂((P E₁)⁻¹ • P.restrict E₁)
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← measureReal_def,
      mul_inv_cancel_left₀ hp1_ne]
  have hEVZ : ∫ ω, V ω * Z ω ∂P = P.real E₁ * ∫ ω, V ω ∂P[|E₁] := by
    rw [integral_congr_ae hV_mul_Z, integral_indicator hE₁_m]
    change ∫ ω in E₁, V ω ∂P = P.real E₁ * ∫ ω, V ω ∂((P E₁)⁻¹ • P.restrict E₁)
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← measureReal_def,
      mul_inv_cancel_left₀ hp1_ne]
  rw [covariance_eq_sub hU hV, covariance_eq_sub hU1 hV1, covariance_eq_sub hU0 hV0,
    covariance_eq_sub hU hZ2, covariance_eq_sub hV hZ2]
  change Var[Z; P] * (∫ ω, U ω * V ω ∂P - (∫ ω, U ω ∂P) * (∫ ω, V ω ∂P)) =
    Var[Z; P] * (P.real E₁ * (∫ ω, U ω * V ω ∂P[|E₁] - (∫ ω, U ω ∂P[|E₁]) * (∫ ω, V ω ∂P[|E₁])) +
      P.real E₀ * (∫ ω, U ω * V ω ∂P[|E₀] - (∫ ω, U ω ∂P[|E₀]) * (∫ ω, V ω ∂P[|E₀]))) +
    (∫ ω, U ω * Z ω ∂P - (∫ ω, U ω ∂P) * (∫ ω, Z ω ∂P)) *
    (∫ ω, V ω * Z ω ∂P - (∫ ω, V ω ∂P) * (∫ ω, Z ω ∂P))
  rw [hvar, hEUV, hEU, hEV, hEUZ, hEVZ, hEZ]
  have hp0' : P.real E₀ = 1 - P.real E₁ := by linarith
  rw [hp0']
  ring

private lemma isCondNegCorr_subtype_ne {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ι → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_cnc : IsCondNegCorr X P)
    (x : ι) (S₀ S₁ : Finset ι) :
    IsCondNegCorr (fun (k : {i : ι // i ≠ x}) ↦ X k.1) P[|binaryCondEvent X S₀ S₁] := by
  exact (hX_cnc.cond hX_meas (T₀ := S₀) (T₁ := S₁)).reindex Subtype.val_injective

private lemma isNegAssociated_of_card_le :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {X : ι → Ω → ℝ},
      Fintype.card ι ≤ n →
      (∀ i, Measurable (X i)) →
      (∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1) →
      (∃ r : ℝ, (fun ω ↦ ∑ i, X i ω) =ᵐ[P] fun _ ↦ r) →
      IsCondNegCorr X P →
      IsNegAssociated X P
  | 0, ι, _, Ω, _, P, _, X, hcard, _, _, _, _ => by
    have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (hcard.trans (Nat.zero_le 1))
    exact isNegAssociated_of_subsingleton X
  | n + 1, ι, _, Ω, _, P, _, X, hcard, hX_meas, hX_bin, hX_sum, hX_cnc => by
    classical
    by_cases hsub : Fintype.card ι ≤ 1
    · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hsub
      exact isNegAssociated_of_subsingleton X
    have hcard_ge2 : 2 ≤ Fintype.card ι := by omega
    rcases hX_sum with ⟨r, hr⟩
    have ih_const_coord (x : ι) {c : ℝ} (hc : X x =ᵐ[P] fun _ ↦ c)
        {A B : Finset ι} (hAB : Disjoint A B)
        {f : ((i : A) → ℝ) → ℝ} {g : ((j : B) → ℝ) → ℝ}
        (hf : Monotone f) (hg : Monotone g) (hfm : Measurable f) (hgm : Measurable g) :
        cov[fun ω ↦ f (fun i ↦ X i.1 ω), fun ω ↦ g (fun j ↦ X j.1 ω); P] ≤ 0 := by
      let ι' := {i : ι // i ≠ x}
      let X' : ι' → Ω → ℝ := fun i ↦ X i.1
      have hcard' : Fintype.card ι' ≤ n := by
        have := Fintype.card_subtype_compl (fun i : ι ↦ i = x)
        simp only [Fintype.card_unique] at this
        have hlt : Fintype.card ι' < Fintype.card ι := by
          change Fintype.card {i : ι // ¬ i = x} < Fintype.card ι
          rw [this]; exact Nat.sub_lt (by omega) Nat.one_pos
        omega
      have hX'_sum : ∃ r' : ℝ, (fun ω ↦ ∑ i : ι', X' i ω) =ᵐ[P] fun _ ↦ r' := by
        refine ⟨r - c, ?_⟩
        filter_upwards [hr, hc] with ω hωr hωc
        have hsum : ∑ i : ι', X' i ω + X x ω = ∑ i : ι, X i ω := by
          have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ X i ω) (Finset.mem_univ x)
          have h2 : ∑ i : ι', X' i ω = ∑ i ∈ Finset.univ.erase x, X i ω :=
            (Finset.sum_subtype (Finset.univ.erase x) (fun i ↦ by simp) (fun i ↦ X i ω)).symm
          linarith
        linarith
      have hNA' : IsNegAssociated X' P :=
        isNegAssociated_of_card_le n hcard' (fun i ↦ hX_meas i.1) (fun i ↦ hX_bin i.1) hX'_sum
          (hX_cnc.reindex Subtype.val_injective)
      let A' : Finset ι' := (A.erase x).subtype (· ≠ x)
      let B' : Finset ι' := (B.erase x).subtype (· ≠ x)
      have hAB' : Disjoint A' B' := Finset.disjoint_left.mpr fun u huA huB ↦
        Finset.disjoint_left.mp hAB (Finset.erase_subset x A (Finset.mem_subtype.mp huA))
          (Finset.erase_subset x B (Finset.mem_subtype.mp huB))
      let f' : ((i : A') → ℝ) → ℝ := fun u ↦
        f (fun i : A ↦ if h : i.1 = x then c else
          u ⟨⟨i.1, h⟩, Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨h, i.2⟩)⟩)
      let g' : ((j : B') → ℝ) → ℝ := fun v ↦
        g (fun j : B ↦ if h : j.1 = x then c else
          v ⟨⟨j.1, h⟩, Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨h, j.2⟩)⟩)
      have hf' : Monotone f' := fun _ _ huv ↦ hf fun i ↦ by
        split_ifs with h
        · exact le_rfl
        · exact huv _
      have hg' : Monotone g' := fun _ _ huv ↦ hg fun j ↦ by
        split_ifs with h
        · exact le_rfl
        · exact huv _
      have hf'm : Measurable f' := hfm.comp (measurable_pi_iff.mpr fun i ↦ by
        split_ifs with h
        · exact measurable_const
        · exact measurable_pi_apply _)
      have hg'm : Measurable g' := hgm.comp (measurable_pi_iff.mpr fun j ↦ by
        split_ifs with h
        · exact measurable_const
        · exact measurable_pi_apply _)
      have hF_ae :
          (fun ω ↦ f (fun i : A ↦ X i.1 ω)) =ᵐ[P] fun ω ↦ f' (fun i : A' ↦ X' i.1 ω) := by
        filter_upwards [hc] with ω hω
        congr 1; ext i; split_ifs with h
        · subst h; exact hω
        · rfl
      have hG_ae :
          (fun ω ↦ g (fun j : B ↦ X j.1 ω)) =ᵐ[P] fun ω ↦ g' (fun j : B' ↦ X' j.1 ω) := by
        filter_upwards [hc] with ω hω
        congr 1; ext j; split_ifs with h
        · subst h; exact hω
        · rfl
      have hcov : cov[fun ω ↦ f (fun i ↦ X i.1 ω), fun ω ↦ g (fun j ↦ X j.1 ω); P] =
          cov[fun ω ↦ f' (fun i ↦ X' i.1 ω), fun ω ↦ g' (fun j ↦ X' j.1 ω); P] := by
        refine integral_congr_ae ?_
        filter_upwards [hF_ae, hG_ae] with ω hωF hωG
        rw [hωF, hωG, integral_congr_ae hF_ae, integral_congr_ae hG_ae]
      rw [hcov]
      exact hNA'.covariance_comp_disjoint_nonpos hAB' hf' hg' hf'm hg'm
        (memLp_two_of_monotone_binary (fun i ↦ hX_meas i.1) (fun i ↦ hX_bin i.1) hf' hf'm)
        (memLp_two_of_monotone_binary (fun i ↦ hX_meas i.1) (fun i ↦ hX_bin i.1) hg' hg'm)
    have ih_cond_coord (x : ι) {c : ℝ} (hc : c = 0 ∨ c = 1)
        (hPc : P {ω | X x ω = c} ≠ 0)
        {A B : Finset ι} (hAB : Disjoint A B)
        {f : ((i : A) → ℝ) → ℝ} {g : ((j : B) → ℝ) → ℝ}
        (hf : Monotone f) (hg : Monotone g) (hfm : Measurable f) (hgm : Measurable g) :
        cov[fun ω ↦ f (fun i ↦ X i.1 ω), fun ω ↦ g (fun j ↦ X j.1 ω);
          P[|{ω | X x ω = c}]] ≤ 0 := by
      let μ := P[|{ω | X x ω = c}]
      have hμ_prob : IsProbabilityMeasure μ := cond_isProbabilityMeasure hPc
      let ι' := {i : ι // i ≠ x}
      let X' : ι' → Ω → ℝ := fun i ↦ X i.1
      have hcard' : Fintype.card ι' ≤ n := by
        have := Fintype.card_subtype_compl (fun i : ι ↦ i = x)
        simp only [Fintype.card_unique] at this
        have hlt : Fintype.card ι' < Fintype.card ι := by
          change Fintype.card {i : ι // ¬ i = x} < Fintype.card ι
          rw [this]; exact Nat.sub_lt (by omega) Nat.one_pos
        omega
      have hEx_m : MeasurableSet {ω | X x ω = c} := (hX_meas x) (measurableSet_singleton c)
      have hx_ae : X x =ᵐ[μ] fun _ ↦ c := ae_cond_mem hEx_m
      have hr_μ : (fun ω ↦ ∑ i, X i ω) =ᵐ[μ] fun _ ↦ r := cond_absolutelyContinuous hr
      have hX'_bin : ∀ i : ι', ∀ᵐ ω ∂μ, X' i ω = 0 ∨ X' i ω = 1 :=
        fun i ↦ cond_absolutelyContinuous (hX_bin i.1)
      have hX'_sum : ∃ r' : ℝ, (fun ω ↦ ∑ i : ι', X' i ω) =ᵐ[μ] fun _ ↦ r' := by
        refine ⟨r - c, ?_⟩
        filter_upwards [hr_μ, hx_ae] with ω hωr hωc
        have hsum : ∑ i : ι', X' i ω + X x ω = ∑ i : ι, X i ω := by
          have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ X i ω) (Finset.mem_univ x)
          have h2 : ∑ i : ι', X' i ω = ∑ i ∈ Finset.univ.erase x, X i ω :=
            (Finset.sum_subtype (Finset.univ.erase x) (fun i ↦ by simp) (fun i ↦ X i ω)).symm
          linarith
        linarith
      have hX'_cnc : IsCondNegCorr X' μ := by
        rcases hc with rfl | rfl
        · have hev : ({ω | X x ω = 0} : Set Ω) = binaryCondEvent X {x} ∅ := by
            ext ω; simp
          rw [show μ = P[|binaryCondEvent X {x} ∅] by simp [μ, hev]]
          exact isCondNegCorr_subtype_ne hX_meas hX_cnc x {x} ∅
        · have hev : ({ω | X x ω = 1} : Set Ω) = binaryCondEvent X ∅ {x} := by
            ext ω; simp
          rw [show μ = P[|binaryCondEvent X ∅ {x}] by simp [μ, hev]]
          exact isCondNegCorr_subtype_ne hX_meas hX_cnc x ∅ {x}
      have hNA' : IsNegAssociated X' μ :=
        isNegAssociated_of_card_le n hcard' (fun i ↦ hX_meas i.1) hX'_bin hX'_sum hX'_cnc
      let A' : Finset ι' := (A.erase x).subtype (· ≠ x)
      let B' : Finset ι' := (B.erase x).subtype (· ≠ x)
      have hAB' : Disjoint A' B' := Finset.disjoint_left.mpr fun u huA huB ↦
        Finset.disjoint_left.mp hAB (Finset.erase_subset x A (Finset.mem_subtype.mp huA))
          (Finset.erase_subset x B (Finset.mem_subtype.mp huB))
      let f' : ((i : A') → ℝ) → ℝ := fun u ↦
        f (fun i : A ↦ if h : i.1 = x then c else
          u ⟨⟨i.1, h⟩, Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨h, i.2⟩)⟩)
      let g' : ((j : B') → ℝ) → ℝ := fun v ↦
        g (fun j : B ↦ if h : j.1 = x then c else
          v ⟨⟨j.1, h⟩, Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨h, j.2⟩)⟩)
      have hf' : Monotone f' := fun _ _ huv ↦ hf fun i ↦ by
        split_ifs with h
        · exact le_rfl
        · exact huv _
      have hg' : Monotone g' := fun _ _ huv ↦ hg fun j ↦ by
        split_ifs with h
        · exact le_rfl
        · exact huv _
      have hf'm : Measurable f' := hfm.comp (measurable_pi_iff.mpr fun i ↦ by
        split_ifs with h
        · exact measurable_const
        · exact measurable_pi_apply _)
      have hg'm : Measurable g' := hgm.comp (measurable_pi_iff.mpr fun j ↦ by
        split_ifs with h
        · exact measurable_const
        · exact measurable_pi_apply _)
      have hF_ae :
          (fun ω ↦ f (fun i : A ↦ X i.1 ω)) =ᵐ[μ] fun ω ↦ f' (fun i : A' ↦ X' i.1 ω) := by
        filter_upwards [hx_ae] with ω hω
        congr 1; ext i; split_ifs with h
        · subst h; exact hω
        · rfl
      have hG_ae :
          (fun ω ↦ g (fun j : B ↦ X j.1 ω)) =ᵐ[μ] fun ω ↦ g' (fun j : B' ↦ X' j.1 ω) := by
        filter_upwards [hx_ae] with ω hω
        congr 1; ext j; split_ifs with h
        · subst h; exact hω
        · rfl
      have hcov : cov[fun ω ↦ f (fun i ↦ X i.1 ω), fun ω ↦ g (fun j ↦ X j.1 ω); μ] =
          cov[fun ω ↦ f' (fun i ↦ X' i.1 ω), fun ω ↦ g' (fun j ↦ X' j.1 ω); μ] := by
        refine integral_congr_ae ?_
        filter_upwards [hF_ae, hG_ae] with ω hωF hωG
        rw [hωF, hωG, integral_congr_ae hF_ae, integral_congr_ae hG_ae]
      rw [hcov]
      exact hNA'.covariance_comp_disjoint_nonpos hAB' hf' hg' hf'm hg'm
        (memLp_two_of_monotone_binary (fun i ↦ hX_meas i.1) hX'_bin hf' hf'm)
        (memLp_two_of_monotone_binary (fun i ↦ hX_meas i.1) hX'_bin hg' hg'm)
    -- Step 1: single-coordinate negative association `cov[F, X e; P] ≤ 0` when `e ∉ A`.
    have step1 (e : ι) {A : Finset ι} (heA : e ∉ A) {f : ((i : A) → ℝ) → ℝ}
        (hf : Monotone f) (hfm : Measurable f) :
        cov[fun ω ↦ f (fun i ↦ X i.1 ω), X e; P] ≤ 0 := by
      let F : Ω → ℝ := fun ω ↦ f (fun i ↦ X i.1 ω)
      have hF2 : MemLp F 2 P := memLp_two_of_monotone_binary hX_meas hX_bin hf hfm
      have hXe2 : MemLp (X e) 2 P := memLp_two_binary_coord (hX_meas e) (hX_bin e)
      by_contra hpos
      push Not at hpos
      have hA_ne : A.Nonempty := by
        by_contra hAe
        rw [Finset.not_nonempty_iff_eq_empty] at hAe
        subst hAe
        have hc : F = fun _ ↦ f (fun u ↦ (Finset.notMem_empty u.1 u.2).elim) :=
          funext fun _ ↦ congrArg f (funext fun u ↦ (Finset.notMem_empty u.1 u.2).elim)
        have h0 : cov[F, X e; P] = 0 := by rw [hc, covariance_const_left]
        linarith
      have hvar_e_pos : 0 < Var[X e; P] := by
        rcases (variance_nonneg (X e) P).eq_or_lt with h0 | hpos_v
        · have hae : ∀ᵐ ω ∂P, X e ω = ∫ y, X e y ∂P :=
            ae_eq_integral_of_variance_eq_zero hXe2 h0.symm
          have hcov0 : cov[F, X e; P] = 0 := by
            have : cov[F, X e; P] = cov[F, fun _ ↦ ∫ y, X e y ∂P; P] := by
              refine integral_congr_ae ?_
              filter_upwards [hae] with ω hω
              rw [hω, integral_congr_ae hae]
              simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
            rw [this, covariance_const_right]
          linarith
        · exact hpos_v
      let s : Finset ι := Finset.univ.erase e
      have hcoord_ineq : ∀ x ∈ s,
          0 < Var[X x; P] ∧
          cov[X e, X x; P] < 0 ∧
          cov[F, X x; P] < 0 ∧
          cov[F, X e; P] * Var[X x; P] ≤ (-cov[F, X x; P]) * (-cov[X e, X x; P]) := by
        intro x hx
        have hxe : x ≠ e := Finset.ne_of_mem_erase hx
        have hXx2 : MemLp (X x) 2 P := memLp_two_binary_coord (hX_meas x) (hX_bin x)
        let pt : ({e} : Finset ι) := ⟨e, Finset.mem_singleton_self e⟩
        let g_e : ((j : ({e} : Finset ι)) → ℝ) → ℝ := fun y ↦ y pt
        have hg_e_mono : Monotone g_e := fun _ _ hxy ↦ hxy pt
        have hg_e_meas : Measurable g_e := measurable_pi_apply pt
        have htot := binary_total_covariance (hX_meas x) (hX_bin x) hF2 hXe2
        have hvar_x_pos : 0 < Var[X x; P] := by
          rcases (variance_nonneg (X x) P).eq_or_lt with h0 | hpos_v
          · have hae : ∀ᵐ ω ∂P, X x ω = ∫ y, X x y ∂P :=
              ae_eq_integral_of_variance_eq_zero hXx2 h0.symm
            have hle := ih_const_coord x hae (Finset.disjoint_singleton_right.mpr heA)
              hf hg_e_mono hfm hg_e_meas
            change cov[F, X e; P] ≤ 0 at hle
            linarith
          · exact hpos_v
        have hP1 : P {ω | X x ω = 1} ≠ 0 := by
          intro h0
          have : P.real {ω | X x ω = 1} = 0 := by simp [measureReal_def, h0]
          rw [this, zero_mul] at htot
          linarith [htot.1]
        have hP0 : P {ω | X x ω = 0} ≠ 0 := by
          intro h0
          have : P.real {ω | X x ω = 0} = 0 := by simp [measureReal_def, h0]
          rw [this, mul_zero] at htot
          linarith [htot.1]
        have hcond1 : cov[F, X e; P[|{ω | X x ω = 1}]] ≤ 0 :=
          ih_cond_coord x (Or.inr rfl) hP1 (Finset.disjoint_singleton_right.mpr heA)
            hf hg_e_mono hfm hg_e_meas
        have hcond0 : cov[F, X e; P[|{ω | X x ω = 0}]] ≤ 0 :=
          ih_cond_coord x (Or.inl rfl) hP0 (Finset.disjoint_singleton_right.mpr heA)
            hf hg_e_mono hfm hg_e_meas
        have hcomb_nonpos : P.real {ω | X x ω = 1} * cov[F, X e; P[|{ω | X x ω = 1}]] +
            P.real {ω | X x ω = 0} * cov[F, X e; P[|{ω | X x ω = 0}]] ≤ 0 :=
          add_nonpos (mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg hcond1)
            (mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg hcond0)
        have hineq : Var[X x; P] * cov[F, X e; P] ≤ cov[F, X x; P] * cov[X e, X x; P] := by
          have h1 := htot.2
          have h2 : Var[X x; P] * (P.real {ω | X x ω = 1} * cov[F, X e; P[|{ω | X x ω = 1}]] +
              P.real {ω | X x ω = 0} * cov[F, X e; P[|{ω | X x ω = 0}]]) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hvar_x_pos.le hcomb_nonpos
          linarith
        have hprod_pos : 0 < cov[F, X x; P] * cov[X e, X x; P] :=
          (mul_pos hvar_x_pos hpos).trans_le hineq
        have hce_le : cov[X e, X x; P] ≤ 0 := hX_cnc.covariance_nonpos hxe.symm
        have hce_lt : cov[X e, X x; P] < 0 := by
          rcases hce_le.eq_or_lt with h0 | hlt
          · rw [h0, mul_zero] at hprod_pos; exact (lt_irrefl 0 hprod_pos).elim
          · exact hlt
        have hFx_lt : cov[F, X x; P] < 0 := by
          by_contra hge; push Not at hge
          have : cov[F, X x; P] * cov[X e, X x; P] ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hge hce_lt.le
          linarith
        refine ⟨hvar_x_pos, hce_lt, hFx_lt, ?_⟩
        nlinarith
      by_cases hs_card : s.card ≤ 1
      · have hs_eq1 : s.card = 1 := by
          have hcard_s := Finset.card_erase_of_mem (Finset.mem_univ e)
          rw [Finset.card_univ] at hcard_s
          have hge1 : 1 ≤ s.card := by rw [hcard_s]; omega
          omega
        rcases Finset.card_eq_one.mp hs_eq1 with ⟨x, hxs⟩
        have hA_sub : A ⊆ {x} := fun i hi ↦ by
          have : i ∈ s := Finset.mem_erase.mpr ⟨fun h ↦ heA (h ▸ hi), Finset.mem_univ i⟩
          rwa [hxs] at this
        have hAx : A = {x} := by
          rcases Finset.subset_singleton_iff.mp hA_sub with h | h
          · exact (hA_ne.ne_empty h).elim
          · exact h
        let φ : ℝ → ℝ := fun t ↦ f (fun _ : A ↦ t)
        have hφ_mono : Monotone φ := fun _ _ ht ↦ hf fun _ ↦ ht
        have hF_eq : F = fun ω ↦ φ (X x ω) := by
          ext ω; dsimp [F, φ]; congr 1; ext ⟨i, hi⟩
          have : i = x := Finset.mem_singleton.mp (hAx ▸ hi)
          subst this; rfl
        have hnonneg : 0 ≤ cov[F, X x; P] := by
          rw [hF_eq]
          exact hφ_mono.covariance_comp_nonneg monotone_id (X x)
            (hF_eq ▸ hF2) (memLp_two_binary_coord (hX_meas x) (hX_bin x))
        have hlt := (hcoord_ineq x (by rw [hxs]; exact Finset.mem_singleton_self x)).2.2.1
        linarith
      · have hs_ge2 : 2 ≤ s.card := by omega
        have hs_sum_eq : (fun ω ↦ ∑ x ∈ s, X x ω) =ᵐ[P] fun ω ↦ r - X e ω := by
          filter_upwards [hr] with ω hω
          have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ X i ω) (Finset.mem_univ e)
          change X e ω + ∑ x ∈ s, X x ω = ∑ i : ι, X i ω at h1
          linarith
        have hmem_s : ∀ x ∈ s, MemLp (X x) 2 P :=
          fun x _ ↦ memLp_two_binary_coord (hX_meas x) (hX_bin x)
        have hsum_cov_F : ∑ x ∈ s, (-cov[F, X x; P]) = cov[F, X e; P] := by
          rw [Finset.sum_neg_distrib, ← covariance_fun_sum_right' hmem_s hF2]
          have hcov_r : cov[F, fun ω ↦ ∑ x ∈ s, X x ω; P] = cov[F, fun ω ↦ r - X e ω; P] := by
            refine integral_congr_ae ?_
            filter_upwards [hs_sum_eq] with ω hω
            rw [hω, integral_congr_ae hs_sum_eq]
          rw [hcov_r, covariance_const_sub_right (hXe2.integrable one_le_two), neg_neg]
        have hsum_cov_e : ∑ x ∈ s, (-cov[X e, X x; P]) = Var[X e; P] := by
          rw [Finset.sum_neg_distrib, ← covariance_fun_sum_right' hmem_s hXe2]
          have hcov_r : cov[X e, fun ω ↦ ∑ x ∈ s, X x ω; P] =
              cov[X e, fun ω ↦ r - X e ω; P] := by
            refine integral_congr_ae ?_
            filter_upwards [hs_sum_eq] with ω hω
            rw [hω, integral_congr_ae hs_sum_eq]
          rw [hcov_r, covariance_const_sub_right (hXe2.integrable one_le_two), neg_neg,
            covariance_self (hX_meas e).aemeasurable]
        have hvar_le_sum : Var[X e; P] ≤ ∑ x ∈ s, Var[X x; P] := by
          have hvar_eq : Var[X e; P] = Var[fun ω ↦ ∑ x ∈ s, X x ω; P] := by
            rw [variance_congr hs_sum_eq, variance_const_sub (hX_meas e).aestronglyMeasurable r]
          rw [hvar_eq, variance_fun_sum' hmem_s]
          refine Finset.sum_le_sum fun x hx ↦ ?_
          rw [← Finset.add_sum_erase s _ hx, covariance_self (hX_meas x).aemeasurable]
          have hnonpos : ∑ y ∈ s.erase x, cov[X x, X y; P] ≤ 0 :=
            Finset.sum_nonpos fun y hy ↦
              hX_cnc.covariance_nonpos (Finset.ne_of_mem_erase hy).symm
          linarith
        have hsum_le : ∑ x ∈ s, (-cov[X e, X x; P]) ≤ ∑ x ∈ s, Var[X x; P] :=
          hsum_cov_e.symm ▸ hvar_le_sum
        obtain ⟨x₀, hx₀, hx₀_le⟩ :=
          Finset.exists_le_of_sum_le (Finset.card_pos.mp (by omega)) hsum_le
        have hx₀_prop := hcoord_ineq x₀ hx₀
        have hx₀_bound : cov[F, X e; P] ≤ -cov[F, X x₀; P] := by
          have h_neg_ce_pos : 0 < -cov[X e, X x₀; P] := neg_pos.mpr hx₀_prop.2.1
          have h1 : cov[F, X e; P] * (-cov[X e, X x₀; P]) ≤ cov[F, X e; P] * Var[X x₀; P] :=
            mul_le_mul_of_nonneg_left hx₀_le hpos.le
          have h2 : cov[F, X e; P] * (-cov[X e, X x₀; P]) ≤
              (-cov[F, X x₀; P]) * (-cov[X e, X x₀; P]) := h1.trans hx₀_prop.2.2.2
          exact le_of_mul_le_mul_right h2 h_neg_ce_pos
        have hs_erase_ne : (s.erase x₀).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hx₀]; omega
        rcases hs_erase_ne with ⟨x₁, hx₁_erase⟩
        have hx₁ : x₁ ∈ s := Finset.mem_of_mem_erase hx₁_erase
        have hx₁_ne : x₁ ≠ x₀ := Finset.ne_of_mem_erase hx₁_erase
        have hx₁_pos : 0 < -cov[F, X x₁; P] := neg_pos.mpr (hcoord_ineq x₁ hx₁).2.2.1
        have hpair_lt : cov[F, X e; P] < (-cov[F, X x₀; P]) + (-cov[F, X x₁; P]) := by linarith
        have hall_nonneg : ∀ x ∈ s, 0 ≤ -cov[F, X x; P] :=
          fun x hx ↦ neg_nonneg.mpr (hcoord_ineq x hx).2.2.1.le
        have hpair_le_sum : (-cov[F, X x₀; P]) + (-cov[F, X x₁; P]) ≤
            ∑ x ∈ s, (-cov[F, X x; P]) := by
          rw [← Finset.add_sum_erase s _ hx₀]
          have h1 : -cov[F, X x₁; P] ≤ ∑ x ∈ s.erase x₀, (-cov[F, X x; P]) :=
            Finset.single_le_sum (fun x hx ↦ hall_nonneg x (Finset.mem_of_mem_erase hx)) hx₁_erase
          linarith
        linarith
    -- Step 2: general disjoint blocks `A, B`.
    rw [isNegAssociated_iff]
    intro A B hAB f g hf hg hfm hgm hf2 hg2
    let F : Ω → ℝ := fun ω ↦ f (fun i ↦ X i.1 ω)
    let G : Ω → ℝ := fun ω ↦ g (fun j ↦ X j.1 ω)
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · have hc : F = fun _ ↦ f (fun u ↦ (Finset.notMem_empty u.1 u.2).elim) :=
        funext fun _ ↦ congrArg f (funext fun u ↦ (Finset.notMem_empty u.1 u.2).elim)
      change cov[F, G; P] ≤ 0; rw [hc, covariance_const_left]
    · have hF2 : MemLp F 2 P := memLp_two_of_monotone_binary hX_meas hX_bin hf hfm
      have hG2 : MemLp G 2 P := memLp_two_of_monotone_binary hX_meas hX_bin hg hgm
      have hmem_all : ∀ i : ι, MemLp (X i) 2 P :=
        fun i ↦ memLp_two_binary_coord (hX_meas i) (hX_bin i)
      have hsum_zero : ∑ i : ι, cov[F, X i; P] = 0 := by
        rw [← covariance_fun_sum_right hmem_all hF2]
        have hcov_r : cov[F, fun ω ↦ ∑ i, X i ω; P] = cov[F, fun _ ↦ r; P] := by
          refine integral_congr_ae ?_
          filter_upwards [hr] with ω hω
          rw [hω, integral_congr_ae hr]
        rw [hcov_r, covariance_const_right]
      have hAc_nonpos : ∑ j ∈ Finset.univ \ A, cov[F, X j; P] ≤ 0 :=
        Finset.sum_nonpos fun j hj ↦
          step1 j (Finset.mem_sdiff.mp hj).2 hf hfm
      have hA_nonneg : 0 ≤ ∑ i ∈ A, cov[F, X i; P] := by
        have hpart := Finset.sum_sdiff (s₁ := A) (s₂ := Finset.univ) (Finset.subset_univ A)
          (f := fun i ↦ cov[F, X i; P])
        linarith
      obtain ⟨i₀, hi₀, hi₀_nonneg⟩ : ∃ i₀ ∈ A, 0 ≤ cov[F, X i₀; P] := by
        by_contra hneg; push Not at hneg
        have : ∑ i ∈ A, cov[F, X i; P] < 0 := Finset.sum_neg hneg hAne
        linarith
      have hi₀B : i₀ ∉ B := Finset.disjoint_left.mp hAB hi₀
      have hGi₀ : cov[G, X i₀; P] ≤ 0 := step1 i₀ hi₀B hg hgm
      have htot := binary_total_covariance (hX_meas i₀) (hX_bin i₀) hF2 hG2
      rcases (variance_nonneg (X i₀) P).eq_or_lt with h0 | hvar_pos
      · have hXi₀2 : MemLp (X i₀) 2 P := hmem_all i₀
        have hae : ∀ᵐ ω ∂P, X i₀ ω = ∫ y, X i₀ y ∂P :=
          ae_eq_integral_of_variance_eq_zero hXi₀2 h0.symm
        exact ih_const_coord i₀ hae hAB hf hg hfm hgm
      · have hP1 : P {ω | X i₀ ω = 1} ≠ 0 := by
          intro h0
          have : P.real {ω | X i₀ ω = 1} = 0 := by simp [measureReal_def, h0]
          rw [this, zero_mul] at htot
          linarith [htot.1]
        have hP0 : P {ω | X i₀ ω = 0} ≠ 0 := by
          intro h0
          have : P.real {ω | X i₀ ω = 0} = 0 := by simp [measureReal_def, h0]
          rw [this, mul_zero] at htot
          linarith [htot.1]
        have hc1 : cov[F, G; P[|{ω | X i₀ ω = 1}]] ≤ 0 :=
          ih_cond_coord i₀ (Or.inr rfl) hP1 hAB hf hg hfm hgm
        have hc0 : cov[F, G; P[|{ω | X i₀ ω = 0}]] ≤ 0 :=
          ih_cond_coord i₀ (Or.inl rfl) hP0 hAB hf hg hfm hgm
        have h1 : Var[X i₀; P] * (P.real {ω | X i₀ ω = 1} * cov[F, G; P[|{ω | X i₀ ω = 1}]] +
            P.real {ω | X i₀ ω = 0} * cov[F, G; P[|{ω | X i₀ ω = 0}]]) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hvar_pos.le
            (add_nonpos (mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg hc1)
              (mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg hc0))
        have h2 : cov[F, X i₀; P] * cov[G, X i₀; P] ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hi₀_nonneg hGi₀
        have hmul_nonpos : Var[X i₀; P] * cov[F, G; P] ≤ 0 := by linarith [htot.2]
        exact nonpos_of_mul_nonpos_right hmul_nonpos hvar_pos

end FederMihailProof

/-! ### Feder–Mihail negative association theorems -/

section FederMihailTheorems

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- **Feder–Mihail theorem**: a finite family `X : ι → Ω → ℝ` of `P`-almost everywhere measurable
`{0, 1}`-valued random variables on a probability space `(Ω, P)` whose sum is `P`-almost surely
constant and which satisfies hereditary conditional negative correlation
(`ProbabilityTheory.IsCondNegCorr`) is negatively associated under `P` . -/
theorem isNegAssociated_of_isCondNegCorr {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_bin : ∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1)
    (hX_sum : ∃ r : ℝ, (fun ω ↦ ∑ i, X i ω) =ᵐ[P] fun _ ↦ r)
    (hX_cnc : IsCondNegCorr X P) :
    IsNegAssociated X P := by
  let Y : ι → Ω → ℝ := fun i ↦ (hX_meas i).mk (X i)
  have hXY : ∀ i, X i =ᵐ[P] Y i := fun i ↦ (hX_meas i).ae_eq_mk
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ (hX_meas i).measurable_mk
  have hY_bin : ∀ i, ∀ᵐ ω ∂P, Y i ω = 0 ∨ Y i ω = 1 := fun i ↦ by
    filter_upwards [hX_bin i, hXY i] with ω hω heq
    rwa [← heq]
  have hY_sum : ∃ r : ℝ, (fun ω ↦ ∑ i, Y i ω) =ᵐ[P] fun _ ↦ r := by
    rcases hX_sum with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have hall : ∀ᵐ ω ∂P, ∀ i : ι, X i ω = Y i ω := ae_all_iff.mpr hXY
    filter_upwards [hr, hall] with ω hω heq
    rw [← hω]
    exact Finset.sum_congr rfl fun i _ ↦ (heq i).symm
  have hY_cnc : IsCondNegCorr Y P := hX_cnc.congr hXY
  have hY_na : IsNegAssociated Y P :=
    isNegAssociated_of_card_le (Fintype.card ι) le_rfl hY_meas hY_bin hY_sum hY_cnc
  exact hY_na.congr fun i ↦ (hXY i).symm

/-- Dot-notation Feder–Mihail theorem from `ProbabilityTheory.IsCondNegCorr` . -/
theorem IsCondNegCorr.isNegAssociated {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX_cnc : IsCondNegCorr X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_bin : ∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1)
    (hX_sum : ∃ r : ℝ, (fun ω ↦ ∑ i, X i ω) =ᵐ[P] fun _ ↦ r) :
    IsNegAssociated X P :=
  isNegAssociated_of_isCondNegCorr hX_meas hX_bin hX_sum hX_cnc

/-- Pointwise binary constant-sum specialization of the Feder–Mihail theorem. -/
theorem isNegAssociated_of_isCondNegCorr_of_zero_or_one {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_bin : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    {r : ℝ} (hX_sum : ∀ ω, ∑ i, X i ω = r)
    (hX_cnc : IsCondNegCorr X P) :
    IsNegAssociated X P :=
  isNegAssociated_of_isCondNegCorr hX_meas (fun i ↦ Eventually.of_forall (hX_bin i))
    ⟨r, Eventually.of_forall hX_sum⟩ hX_cnc

/-- Zero-or-probability measure extension of the Feder–Mihail theorem. -/
theorem isNegAssociated_of_isCondNegCorr_of_isZeroOrProbabilityMeasure
    {P : Measure Ω} [IsZeroOrProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_bin : ∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1)
    (hX_sum : ∃ r : ℝ, (fun ω ↦ ∑ i, X i ω) =ᵐ[P] fun _ ↦ r)
    (hX_cnc : IsCondNegCorr X P) :
    IsNegAssociated X P := by
  rcases eq_zero_or_isProbabilityMeasure P with rfl | _
  · exact isNegAssociated_zero_measure X
  · exact isNegAssociated_of_isCondNegCorr hX_meas hX_bin hX_sum hX_cnc

end FederMihailTheorems

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

open TauCeti.Probability

private def rankOneBinaryCoord (i : Fin 3) (k : Fin 3 → ℕ) : ℝ := (k i : ℝ)

private def nonNegAssocBinaryTable : Fin 6 → Fin 6 → ℝ
  | 0 => ![1, 0, 1, 0, 1, 0]
  | 1 => ![0, 0, 1, 1, 1, 0]
  | 2 => ![1, 0, 1, 0, 0, 1]
  | 3 => ![1, 1, 0, 1, 0, 0]
  | 4 => ![0, 1, 0, 0, 1, 1]
  | 5 => ![0, 0, 1, 1, 0, 1]

/-- Non-vacuity witness for `ProbabilityTheory.isNegAssociated_of_isCondNegCorr`: on `Fin 3 → ℕ`
with the rank-1 uniform measure `multivariateHypergeometricMeasure (fun _ : Fin 3 ↦ 1) 1`, the
real cast coordinates take values in `{0, 1}` a.s., sum to `1` a.s., satisfy `IsCondNegCorr`,
and therefore form a negatively associated family via Feder–Mihail with strictly negative pairwise
covariance `-1 / 9 < 0` . -/
theorem exists_isCondNegCorr_const_sum_isNegAssociated :
    ∃ (X : Fin 3 → (Fin 3 → ℕ) → ℝ) (P : Measure (Fin 3 → ℕ)),
      IsProbabilityMeasure P ∧
      (∀ i, Measurable (X i)) ∧
      (∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1) ∧
      (∃ r : ℝ, (fun ω ↦ ∑ i, X i ω) =ᵐ[P] fun _ ↦ r) ∧
      IsCondNegCorr X P ∧
      IsNegAssociated X P ∧
      cov[X 0, X 1; P] = -(1 / 9 : ℝ) := by
  let P := multivariateHypergeometricMeasure (fun _ : Fin 3 ↦ 1) 1
  have hP : IsProbabilityMeasure P :=
    isProbabilityMeasure_multivariateHypergeometricMeasure (fun _ : Fin 3 ↦ 1) (by decide)
  let X : Fin 3 → (Fin 3 → ℕ) → ℝ := rankOneBinaryCoord
  have hX_meas : ∀ i, Measurable (X i) := fun _ ↦ Measurable.of_discrete
  have hsupp : ∀ᵐ k ∂P, (∀ i, k i ≤ 1) ∧ ∑ i : Fin 3, k i = 1 :=
    (ae_multivariateHypergeometricMeasure (fun _ : Fin 3 ↦ 1) 1).mono fun _ ⟨h1, h2⟩ ↦
      ⟨h2, h1⟩
  have hX_bin : ∀ i, ∀ᵐ k ∂P, X i k = 0 ∨ X i k = 1 := fun i ↦ by
    filter_upwards [hsupp] with k ⟨hle, _⟩
    have := hle i
    interval_cases hki : k i <;> simp [X, rankOneBinaryCoord, hki]
  have hX_sum : ∃ r : ℝ, (fun k ↦ ∑ i : Fin 3, X i k) =ᵐ[P] fun _ ↦ r := by
    refine ⟨1, ?_⟩
    filter_upwards [hsupp] with k ⟨_, hsum⟩
    dsimp [X, rankOneBinaryCoord]
    exact_mod_cast hsum
  have hX_cnc : IsCondNegCorr X P := by
    intro S₀ S₁ _ hPc i j _ _ _ _ hij
    let μ := P[|binaryCondEvent X S₀ S₁]
    have hμ : IsProbabilityMeasure μ := cond_isProbabilityMeasure hPc
    have hsupp_μ : ∀ᵐ k ∂μ, (∀ u, k u ≤ 1) ∧ ∑ u : Fin 3, k u = 1 :=
      cond_absolutelyContinuous hsupp
    have hprod_zero : X i * X j =ᵐ[μ] 0 := by
      filter_upwards [hsupp_μ] with k ⟨_, hsum⟩
      have hle : k i + k j ≤ ∑ u : Fin 3, k u := by
        rw [← Finset.sum_pair hij]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hk0 : k i = 0 ∨ k j = 0 := by omega
      rcases hk0 with hk_zero | hk_zero <;> simp [X, rankOneBinaryCoord, hk_zero]
    have hi2 : MemLp (X i) 2 μ := memLp_two_binary_coord (hX_meas i)
      (cond_absolutelyContinuous (hX_bin i))
    have hj2 : MemLp (X j) 2 μ := memLp_two_binary_coord (hX_meas j)
      (cond_absolutelyContinuous (hX_bin j))
    rw [covariance_eq_sub hi2 hj2,
      show ∫ k, (X i * X j) k ∂μ = 0 from integral_eq_zero_of_ae hprod_zero,
      zero_sub, neg_nonpos]
    have hni : 0 ≤ ∫ k, X i k ∂μ := integral_nonneg fun k ↦ Nat.cast_nonneg _
    have hnj : 0 ≤ ∫ k, X j k ∂μ := integral_nonneg fun k ↦ Nat.cast_nonneg _
    exact mul_nonneg hni hnj
  have hX_na : IsNegAssociated X P :=
    isNegAssociated_of_isCondNegCorr (fun i ↦ (hX_meas i).aemeasurable) hX_bin hX_sum hX_cnc
  have hcov : cov[X 0, X 1; P] = -(1 / 9 : ℝ) := by
    have hc := covariance_cast_apply_multivariateHypergeometricMeasure
      (K := fun _ : Fin 3 ↦ 1) (n := 1) (by decide) 0 1
    change cov[fun k : Fin 3 → ℕ ↦ (k 0 : ℝ), fun k : Fin 3 → ℕ ↦ (k 1 : ℝ); P] = -(1 / 9 : ℝ)
    rw [hc]
    norm_num [Fin.sum_univ_three]
  exact ⟨X, P, hP, hX_meas, hX_bin, hX_sum, hX_cnc, hX_na, hcov⟩

/-- Sharpness witness for `ProbabilityTheory.isNegAssociated_of_isCondNegCorr`: there exists a
probability space `(Fin 6, P)` and `{0, 1}`-valued coordinates `X : Fin 6 → Fin 6 → ℝ` with
constant sum `∑ i, X i ω = 3` and nonpositive unconditional pairwise covariances
`cov[X i, X j; P] ≤ 0` for all `i ≠ j`, which nevertheless fail both
`ProbabilityTheory.IsNegAssociated` and `ProbabilityTheory.IsCondNegCorr`. -/
theorem exists_pairwise_cov_nonpos_const_sum_not_isNegAssociated :
    ∃ (X : Fin 6 → Fin 6 → ℝ) (P : Measure (Fin 6)),
      IsProbabilityMeasure P ∧
      (∀ i ω, X i ω = 0 ∨ X i ω = 1) ∧
      (∀ ω, ∑ i, X i ω = 3) ∧
      (∀ i j : Fin 6, i ≠ j → cov[X i, X j; P] ≤ 0) ∧
      ¬ IsNegAssociated X P ∧
      ¬ IsCondNegCorr X P := by
  let P : Measure (Fin 6) := (6 : ℝ≥0∞)⁻¹ • ∑ k : Fin 6, Measure.dirac k
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, smul_apply, sum_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let X : Fin 6 → Fin 6 → ℝ := fun i ω ↦ nonNegAssocBinaryTable ω i
  have hbin : ∀ i ω, X i ω = 0 ∨ X i ω = 1 := by
    intro i ω; fin_cases ω <;> fin_cases i <;> simp [X, nonNegAssocBinaryTable]
  have hsum : ∀ ω, ∑ i, X i ω = 3 := by
    intro ω; fin_cases ω <;> norm_num [X, nonNegAssocBinaryTable, Fin.sum_univ_six]
  have hint (f : Fin 6 → ℝ) : ∫ ω, f ω ∂P = (6 : ℝ)⁻¹ * ∑ ω : Fin 6, f ω := by
    simp only [P, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    rw [integral_finsetSum_measure (fun k _ ↦ integrable_dirac (by simp))]
    simp [integral_dirac]
  have hcov_nonpos : ∀ i j : Fin 6, i ≠ j → cov[X i, X j; P] ≤ 0 := by
    intro i j hij
    have hi2 : MemLp (X i) 2 P :=
      memLp_two_binary_coord Measurable.of_discrete (Eventually.of_forall (hbin i))
    have hj2 : MemLp (X j) 2 P :=
      memLp_two_binary_coord Measurable.of_discrete (Eventually.of_forall (hbin j))
    rw [covariance_eq_sub hi2 hj2]
    change ∫ ω, X i ω * X j ω ∂P - (∫ ω, X i ω ∂P) * (∫ ω, X j ω ∂P) ≤ 0
    rw [hint, hint, hint]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij |
        norm_num [X, nonNegAssocBinaryTable, Fin.sum_univ_six]
  have hnot_na : ¬ IsNegAssociated X P := by
    classical
    intro hNA
    have hle := hNA.measureReal_iInter_ge_le_prod (fun _ ↦ Measurable.of_discrete.aemeasurable)
      ({0, 1, 3} : Finset (Fin 6)) (fun _ ↦ (1 : ℝ))
    have hreal (S : Set (Fin 6)) :
        P.real S = (6 : ℝ)⁻¹ * (Finset.univ.filter fun ω : Fin 6 ↦ ω ∈ S).card := by
      rw [measureReal_def]
      simp only [P, smul_apply, sum_apply, smul_eq_mul, Measure.dirac_apply' _ .of_discrete,
        Set.indicator_apply, Pi.one_apply]
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
        ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp)]
      congr 1
      simp only [apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero]
      rw [Finset.card_filter]
      norm_cast
    have hL : P.real (⋂ i ∈ ({0, 1, 3} : Finset (Fin 6)), {ω | 1 ≤ X i ω}) = 1 / 6 := by
      rw [hreal]
      have hsub : (Finset.univ.filter fun ω : Fin 6 ↦
          ω ∈ ⋂ i ∈ ({0, 1, 3} : Finset (Fin 6)), {ω | 1 ≤ X i ω}) = {3} := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iInter,
          Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq]
        fin_cases ω <;> norm_num [X, nonNegAssocBinaryTable]
      rw [hsub, Finset.card_singleton]; norm_num
    have hR0 : P.real {ω | 1 ≤ X 0 ω} = 1 / 2 := by
      rw [hreal]
      have hsub : (Finset.univ.filter fun ω : Fin 6 ↦ ω ∈ {ω | 1 ≤ X 0 ω}) = {0, 2, 3} := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Set.mem_ofPred_eq]
        fin_cases ω <;> norm_num [X, nonNegAssocBinaryTable]
      rw [hsub]; norm_num
    have hR1 : P.real {ω | 1 ≤ X 1 ω} = 1 / 3 := by
      rw [hreal]
      have hsub : (Finset.univ.filter fun ω : Fin 6 ↦ ω ∈ {ω | 1 ≤ X 1 ω}) = {3, 4} := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Set.mem_ofPred_eq]
        fin_cases ω <;> norm_num [X, nonNegAssocBinaryTable]
      rw [hsub]; norm_num
    have hR3 : P.real {ω | 1 ≤ X 3 ω} = 1 / 2 := by
      rw [hreal]
      have hsub : (Finset.univ.filter fun ω : Fin 6 ↦ ω ∈ {ω | 1 ≤ X 3 ω}) = {1, 3, 5} := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Set.mem_ofPred_eq]
        fin_cases ω <;> norm_num [X, nonNegAssocBinaryTable]
      rw [hsub]; norm_num
    have hprod : ∏ i ∈ ({0, 1, 3} : Finset (Fin 6)), P.real {ω | 1 ≤ X i ω} = 1 / 12 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
        hR0, hR1, hR3]
      norm_num
    rw [hL, hprod] at hle
    norm_num at hle
  have hnot_cnc : ¬ IsCondNegCorr X P := fun h_cnc ↦
    hnot_na (isNegAssociated_of_isCondNegCorr_of_zero_or_one
      (fun _ ↦ Measurable.of_discrete.aemeasurable) hbin hsum h_cnc)
  exact ⟨X, P, hP, hbin, hsum, hcov_nonpos, hnot_na, hnot_cnc⟩

end Witnesses

end ProbabilityTheory
