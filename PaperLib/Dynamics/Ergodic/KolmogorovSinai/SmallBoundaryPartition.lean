module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Small-Boundary Partitions, Open Cores, and Mesh-Zero Entropy Approximation

This module develops metric-measure partition constructions on compact metric spaces equipped with
finite Borel measures:

- `MeasureTheory.exists_smallBoundary_finpartition`: existence of arbitrarily fine measurable
  finite partitions of `Set.univ` whose atoms have $\mu$-null topological frontier.
- `MeasureTheory.exists_openCore_finpartition_and_cover`: extraction of inner open cores
  $V_C$ with $\overline{V_C} \subseteq C$ and an arbitrarily small open boundary cover $E$
  such that $E \cup \bigcup_{C \in P} V_C = X$.
- `MeasureTheory.smallDiameterRefinementSeq`: a canonical refining sequence of measurable finite
  partitions of mesh $< (k + 1)^{-1}$.
- `MeasureTheory.tendsto_condPartitionEntropy_of_diam_lt`,
  `MeasureTheory.tendsto_dynamicalPartitionEntropy_of_diam`, and
  `MeasureTheory.MeasurePreserving.kolmogorovSinaiEntropy_eq_iSup_smallDiameterRefinementSeq`:
  vanishing of conditional entropy as partition mesh tends to zero, convergence of dynamical
  partition entropies along mesh-zero sequences to Kolmogorov–Sinai entropy, and sequential
  realization of Kolmogorov–Sinai entropy along `smallDiameterRefinementSeq`.

## Main declarations

- `MeasureTheory.exists_smallBoundary_finpartition`
- `MeasureTheory.exists_openCore_finpartition_and_cover`
- `MeasureTheory.smallDiameterRefinementSeq`, `MeasureTheory.smallDiameterRefinementSeq_succ`,
  `MeasureTheory.smallDiameterRefinementSeq_antitone`,
  `MeasureTheory.measurableSet_smallDiameterRefinementSeq`,
  `MeasureTheory.diam_smallDiameterRefinementSeq_lt`
- `MeasureTheory.tendsto_condPartitionEntropy_of_diam_lt`,
  `MeasureTheory.tendsto_dynamicalPartitionEntropy_of_diam`,
  `MeasureTheory.MeasurePreserving.kolmogorovSinaiEntropy_eq_iSup_smallDiameterRefinementSeq`
-/

public section

open Filter Finset Function Set
open scoped ENNReal MeasureTheory Topology

namespace MeasureTheory

section SmallBoundary

private lemma frontier_inter_subset {X : Type*} [TopologicalSpace X] (A C : Set X) :
    frontier (A ∩ C) ⊆ frontier A ∪ frontier C := by
  intro x hx
  rcases hx with ⟨hxcl, hxint⟩
  have hxclAC := closure_inter_subset_inter_closure A C hxcl
  rw [interior_inter] at hxint
  by_cases hxintA : x ∈ interior A
  · exact Or.inr ⟨hxclAC.2, fun hxintC ↦ hxint ⟨hxintA, hxintC⟩⟩
  · exact Or.inl ⟨hxclAC.1, hxintA⟩

private lemma frontier_diff_subset {X : Type*} [TopologicalSpace X] (A B : Set X) :
    frontier (A \ B) ⊆ frontier A ∪ frontier B := by
  rw [Set.sdiff_eq, ← frontier_compl B]
  exact frontier_inter_subset A Bᶜ

private lemma frontier_biUnion_finset_subset {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → Set X) :
    frontier (⋃ i ∈ s, f i) ⊆ ⋃ i ∈ s, frontier (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    intro x hx
    have hunion : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
      ext y; simp
    rw [hunion] at hx
    have hsub : frontier (f a ∪ ⋃ i ∈ s, f i) ⊆ frontier (f a) ∪ frontier (⋃ i ∈ s, f i) := by
      intro y hy
      rcases hy with ⟨hycl, hyint⟩
      rw [closure_union] at hycl
      rcases hycl with hyclA | hyclB
      · exact Or.inl ⟨hyclA, fun h ↦ hyint (interior_mono Set.subset_union_left h)⟩
      · exact Or.inr ⟨hyclB, fun h ↦ hyint (interior_mono Set.subset_union_right h)⟩
    rcases hsub hx with hxa | hxs
    · exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_insert_self a s, hxa⟩
    · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (ih hxs)
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hi, hxi⟩

private lemma frontier_ball_subset_sphere' {X : Type*} [PseudoMetricSpace X] (x : X) (r : ℝ) :
    frontier (Metric.ball x r) ⊆ Metric.sphere x r := by
  intro y ⟨hycl, hyint⟩
  have hcl : y ∈ Metric.closedBall x r := Metric.closure_ball_subset_closedBall hycl
  have hnot : y ∉ Metric.ball x r := fun hyb ↦
    hyint (Metric.isOpen_ball.interior_eq.symm.subset hyb)
  rw [Metric.mem_sphere]
  exact le_antisymm (Metric.mem_closedBall.mp hcl)
    (not_lt.mp fun hlt ↦ hnot (Metric.mem_ball.mpr hlt))

private lemma exists_radius_measure_sphere_eq_zero {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, ε / 4 < r ∧ r < ε / 2 ∧ μ (Metric.sphere x r) = 0 := by
  let I := Set.Ioo (ε / 4) (ε / 2)
  have huncountable : ¬ I.Countable := fun hc ↦ by
    have h0 := hc.measure_zero volume
    rw [Real.volume_Ioo] at h0
    simp at h0
    linarith
  let S : I → Set X := fun r ↦ Metric.sphere x r.1
  have hS_meas : ∀ r : I, MeasurableSet (S r) := fun _ ↦ Metric.isClosed_sphere.measurableSet
  have hS_disj : Pairwise (Disjoint on S) := by
    intro r₁ r₂ hne
    refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne (Subtype.ext ?_)
    rw [Metric.mem_sphere] at hy₁ hy₂
    exact hy₁.symm.trans hy₂
  have hcount : {r : I | 0 < μ (S r)}.Countable := by
    have hunion_eq : {r : I | 0 < μ (S r)} =
        ⋃ n : ℕ, {r : I | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ μ (S r)} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun hpos ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
      · by_cases htop : μ (S r) = ⊤
        · exact ⟨0, by simp [htop]⟩
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hpos.ne' htop)
          refine ⟨n, (ENNReal.ofReal_le_ofReal hn.le).trans_eq (ENNReal.ofReal_toReal htop)⟩
      · exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hn
    rw [hunion_eq]
    refine Set.countable_iUnion fun n ↦ ?_
    let An : Set I := {r : I | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ μ (S r)}
    by_contra hcnt
    have hinf : An.Infinite := fun hfin ↦ hcnt hfin.countable
    obtain ⟨N, hN⟩ := exists_nat_gt (μ.real Set.univ * ((n : ℝ) + 1))
    obtain ⟨F, hF_sub, hF_card⟩ := hinf.exists_subset_card_eq N
    have hsum_le : (F.card : ℝ) * (1 / ((n : ℝ) + 1)) ≤ μ.real Set.univ := by
      have hdisjF : (F : Set I).PairwiseDisjoint S := fun r₁ _ r₂ _ hne ↦ hS_disj hne
      have hbi := measureReal_biUnion_finset (μ := μ) (s := F) (f := S)
        hdisjF (fun r _ ↦ hS_meas r)
      have hle_univ : μ.real (⋃ r ∈ F, S r) ≤ μ.real Set.univ :=
        measureReal_mono (Set.subset_univ _)
      have hterm : ∀ r ∈ F, 1 / ((n : ℝ) + 1) ≤ μ.real (S r) := fun r hr ↦ by
        have hle := hF_sub hr
        have htr := ENNReal.toReal_mono (measure_ne_top μ _) hle
        rwa [ENNReal.toReal_ofReal (by positivity), ← Measure.real] at htr
      calc (F.card : ℝ) * (1 / ((n : ℝ) + 1))
          = ∑ _r ∈ F, (1 / ((n : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r ∈ F, μ.real (S r) := Finset.sum_le_sum hterm
        _ = μ.real (⋃ r ∈ F, S r) := hbi.symm
        _ ≤ μ.real Set.univ := hle_univ
    rw [hF_card] at hsum_le
    have hmul := mul_le_mul_of_nonneg_right hsum_le (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    rw [mul_assoc, one_div_mul_cancel (by positivity : ((n : ℝ) + 1) ≠ 0), mul_one] at hmul
    linarith
  have hnot_all : ¬ ∀ r : I, 0 < μ (S r) := by
    intro hall
    have huniv_c : (Set.univ : Set I).Countable := hcount.mono fun r _ ↦ hall r
    have hI_c : I.Countable := by
      rw [← Subtype.range_coe (s := I), ← Set.image_univ]
      exact huniv_c.image Subtype.val
    exact huncountable hI_c
  push Not at hnot_all
  obtain ⟨⟨r, hr_lo, hr_hi⟩, hr0⟩ := hnot_all
  exact ⟨r, hr_lo, hr_hi, nonpos_iff_eq_zero.mp hr0⟩

private noncomputable def disjointBallPartition {X : Type*} [PseudoMetricSpace X]
    {n : ℕ} (c : Fin n → X) (r : Fin n → ℝ)
    (hcov : (⋃ i : Fin n, Metric.ball (c i) (r i)) = Set.univ) :
    Finpartition (Set.univ : Set X) := by
  classical
  let B : Fin n → Set X := fun i ↦ Metric.ball (c i) (r i)
  let D : Fin n → Set X := fun i ↦ B i \ ⋃ (j : Fin n) (_ : j < i), B j
  have hD_disj : Pairwise (Disjoint on D) := fun i₁ i₂ hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hx₂.2 (Set.mem_iUnion₂.mpr ⟨i₁, hlt, hx₁.1⟩)
    · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hx₁.2 (Set.mem_iUnion₂.mpr ⟨i₂, hgt, hx₂.1⟩)
  have hD_univ : (⋃ i : Fin n, D i) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i₀, hxi₀⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)
    have hex : ∃ m : ℕ, ∃ hm : m < n, x ∈ B ⟨m, hm⟩ := ⟨i₀.1, i₀.2, hxi₀⟩
    refine Set.mem_iUnion.mpr ⟨⟨Nat.find hex, (Nat.find_spec hex).1⟩, (Nat.find_spec hex).2, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    exact fun j hj hxj ↦ Nat.not_lt.mpr (Nat.find_min' hex ⟨j.2, hxj⟩) hj
  exact Finpartition.ofErase (Finset.univ.image D)
    (Finset.supIndep_iff_pairwiseDisjoint.mpr fun u hu v hv huv ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      exact hD_disj fun h ↦ huv (congrArg D h))
    (by rw [Finset.sup_id_set_eq_sUnion, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.sUnion_range, hD_univ])

/-- **Small-boundary finite partitions**: on a compact metric space with a finite Borel measure,
for every `ε > 0` there exists a measurable finite partition of `Set.univ` whose atoms have
diameter strictly less than `ε` and `μ`-null topological frontier. -/
theorem exists_smallBoundary_finpartition {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finpartition (Set.univ : Set X),
      (∀ C ∈ P.parts, MeasurableSet C) ∧
      (∀ C ∈ P.parts, μ (frontier C) = 0) ∧
      (∀ C ∈ P.parts, ∀ x ∈ C, ∀ y ∈ C, dist x y < ε) := by
  classical
  choose rad hrad_lo hrad_hi hrad_sph using fun x : X ↦ exists_radius_measure_sphere_eq_zero μ x hε
  have hopen_cov : (Set.univ : Set X) ⊆ ⋃ x : X, Metric.ball x (rad x) := fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by linarith [hrad_lo x])⟩
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ Metric.ball x (rad x))
    (fun _ ↦ Metric.isOpen_ball) hopen_cov
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let c : Fin s.card → X := fun i ↦ (e i).1
  let r : Fin s.card → ℝ := fun i ↦ rad (c i)
  have hcov_fin : (⋃ i : Fin s.card, Metric.ball (c i) (r i)) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨y, hy_s, hxy⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.mem_univ x))
    refine Set.mem_iUnion.mpr ⟨e.symm ⟨y, hy_s⟩, ?_⟩
    simpa [c, r] using hxy
  let P := disjointBallPartition c r hcov_fin
  refine ⟨P, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hC).2
    exact Metric.isOpen_ball.measurableSet.diff
      (MeasurableSet.biUnion (Set.to_countable _) fun _ _ ↦ Metric.isOpen_ball.measurableSet)
  · intro C hC
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hC).2
    have hfront_ball : ∀ j : Fin s.card, μ (frontier (Metric.ball (c j) (r j))) = 0 := fun j ↦
      measure_mono_null (frontier_ball_subset_sphere' (c j) (r j)) (hrad_sph (c j))
    have hfront_sub : frontier (Metric.ball (c i) (r i) \
        ⋃ (j : Fin s.card) (_ : j < i), Metric.ball (c j) (r j)) ⊆
        frontier (Metric.ball (c i) (r i)) ∪
          ⋃ (j ∈ Finset.univ.filter (· < i)), frontier (Metric.ball (c j) (r j)) := by
      have hunion_eq : (⋃ (j : Fin s.card) (_ : j < i), Metric.ball (c j) (r j)) =
          ⋃ j ∈ Finset.univ.filter (· < i), Metric.ball (c j) (r j) := by
        ext y; simp
      rw [hunion_eq]
      exact (frontier_diff_subset _ _).trans
        (Set.union_subset_union_right _ (frontier_biUnion_finset_subset _ _))
    refine measure_mono_null hfront_sub (measure_union_null (hfront_ball i) ?_)
    exact measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun j _ ↦ hfront_ball j
  · intro C hC x hx y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hC).2
    have hxB : dist x (c i) < r i := Metric.mem_ball.mp hx.1
    have hyB : dist y (c i) < r i := Metric.mem_ball.mp hy.1
    have hri : r i < ε / 2 := hrad_hi (c i)
    have htri := dist_triangle x (c i) y
    rw [dist_comm (c i) y] at htri
    linarith

/-- **Open-core partition and small boundary cover**: for any finite Borel measure `μ` on a
compact metric space and scales `ε > 0`, `η > 0`, there exist a measurable finite partition `P` of
mesh `< ε`, open cores `V C` with `closure (V C) ⊆ C` and `μ (C \ V C) < η`, and an open set `E`
with `μ E < η` covering the residual boundary `Set.univ \ ⋃ C ∈ P.parts, V C`. -/
theorem exists_openCore_finpartition_and_cover {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ (P : Finpartition (Set.univ : Set X)) (V : Set X → Set X) (E : Set X),
      (∀ C ∈ P.parts, MeasurableSet C) ∧
      (∀ C ∈ P.parts, ∀ x ∈ C, ∀ y ∈ C, dist x y < ε) ∧
      (∀ C ∈ P.parts, IsOpen (V C) ∧ closure (V C) ⊆ C ∧ μ (C \ V C) < η) ∧
      IsOpen E ∧ μ E < η ∧ (E ∪ ⋃ C ∈ P.parts, V C) = Set.univ := by
  classical
  obtain ⟨P, hP_meas, hP_front, hP_diam⟩ := exists_smallBoundary_finpartition μ hε
  let η₁ : ℝ≥0∞ := min η 1
  have hη₁_pos : 0 < η₁ := lt_min hη zero_lt_one
  have hη₁_ne_top : η₁ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  let N : ℕ := P.parts.card
  let η' : ℝ≥0∞ := η₁ / (2 * ((N : ℝ≥0∞) + 1))
  have hden_ne_top : (2 * ((N : ℝ≥0∞) + 1)) ≠ ⊤ := by finiteness
  have hden_pos : 0 < 2 * ((N : ℝ≥0∞) + 1) := by positivity
  have hη'_pos : 0 < η' := ENNReal.div_pos hη₁_pos.ne' hden_ne_top
  have hη'_lt_η : η' < η := by
    have hlt1 : η' < η₁ := by
      dsimp only [η']
      rw [ENNReal.div_lt_iff (Or.inl hden_pos.ne') (Or.inl hden_ne_top)]
      have hgt1 : (1 : ℝ≥0∞) < 2 * ((N : ℝ≥0∞) + 1) := by
        have h1N : (1 : ℝ≥0∞) ≤ (N : ℝ≥0∞) + 1 := le_add_self
        calc (1 : ℝ≥0∞) < 2 * 1 := by norm_num
          _ ≤ 2 * ((N : ℝ≥0∞) + 1) := mul_le_mul_right h1N 2
      calc η₁ = η₁ * 1 := (mul_one η₁).symm
        _ < η₁ * (2 * ((N : ℝ≥0∞) + 1)) := ENNReal.mul_lt_mul_right hη₁_pos.ne' hη₁_ne_top hgt1
    exact hlt1.trans_le (min_le_left _ _)
  have hcore_ex : ∀ C : P.parts, ∃ U : Set X, IsOpen U ∧ closure U ⊆ C.1 ∧ μ (C.1 \ U) < η' := by
    intro C
    have hdiff_int0 : μ (C.1 \ interior C.1) = 0 :=
      measure_mono_null (Set.sdiff_subset_sdiff_left subset_closure) (hP_front C.1 C.2)
    obtain ⟨K, hK_sub, hK_comp, hK_lt⟩ :=
      isOpen_interior.measurableSet.exists_isCompact_sdiff_lt (measure_ne_top μ _) hη'_pos.ne'
    obtain ⟨r, hr_pos, hr_sub⟩ := hK_comp.exists_thickening_subset_open isOpen_interior hK_sub
    refine ⟨Metric.thickening (r / 2) K, Metric.isOpen_thickening, ?_, ?_⟩
    · have hct : Metric.cthickening (r / 2) K ⊆ Metric.thickening r K :=
        Metric.cthickening_subset_thickening (δ₁ := ⟨r / 2, (half_pos hr_pos).le⟩)
          (δ₂ := r) (half_lt_self hr_pos) K
      exact (Metric.closure_thickening_subset_cthickening (r / 2) K).trans
        (hct.trans (hr_sub.trans interior_subset))
    · have hsub_sdiff : C.1 \ Metric.thickening (r / 2) K ⊆
          (C.1 \ interior C.1) ∪ (interior C.1 \ K) := fun x ⟨hxC, hxU⟩ ↦
        if hxI : x ∈ interior C.1 then
          Or.inr ⟨hxI, fun hxK ↦ hxU ((Metric.self_subset_thickening (half_pos hr_pos) K) hxK)⟩
        else Or.inl ⟨hxC, hxI⟩
      calc μ (C.1 \ Metric.thickening (r / 2) K)
          ≤ μ ((C.1 \ interior C.1) ∪ (interior C.1 \ K)) := measure_mono hsub_sdiff
        _ ≤ μ (C.1 \ interior C.1) + μ (interior C.1 \ K) := measure_union_le _ _
        _ = μ (interior C.1 \ K) := by rw [hdiff_int0, zero_add]
        _ < η' := hK_lt
  choose V₀ hV₀_open hV₀_cl hV₀_lt using hcore_ex
  let V : Set X → Set X := fun C ↦ if hC : C ∈ P.parts then V₀ ⟨C, hC⟩ else ∅
  have hV_eq : ∀ C (hC : C ∈ P.parts), V C = V₀ ⟨C, hC⟩ := fun C hC ↦ by
    dsimp only [V]; split_ifs; rfl
  let F : Set X := (⋃ C ∈ P.parts, V C)ᶜ
  have hF_closed : IsClosed F :=
    (isOpen_biUnion fun C hC ↦ hV_eq C hC ▸ hV₀_open ⟨C, hC⟩).isClosed_compl
  have hF_sub : F ⊆ ⋃ C ∈ P.parts, (C \ V C) := by
    intro x hxF
    have huniv : (⋃ C ∈ P.parts, C) = Set.univ := by
      simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
    obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp (huniv.symm ▸ Set.mem_univ x)
    refine Set.mem_iUnion₂.mpr ⟨C, hC, hxC, fun hxV ↦ hxF ?_⟩
    exact Set.mem_iUnion₂.mpr ⟨C, hC, hxV⟩
  have hF_lt : μ F < η₁ / 2 := by
    have hsum_le : (∑ C ∈ P.parts, μ (C \ V C)) ≤ (N : ℝ≥0∞) * η' := by
      calc (∑ C ∈ P.parts, μ (C \ V C))
          ≤ ∑ _C ∈ P.parts, η' := Finset.sum_le_sum fun C hC ↦ by
            rw [hV_eq C hC]; exact (hV₀_lt ⟨C, hC⟩).le
        _ = (N : ℝ≥0∞) * η' := by rw [Finset.sum_const, nsmul_eq_mul]
    have hN_mul_lt : (N : ℝ≥0∞) * η' < η₁ / 2 := by
      have hlt_den : (N : ℝ≥0∞) < (N : ℝ≥0∞) + 1 :=
        ENNReal.lt_add_right (ENNReal.natCast_ne_top N) one_ne_zero
      have hmul_lt : (N : ℝ≥0∞) * η₁ < ((N : ℝ≥0∞) + 1) * η₁ :=
        ENNReal.mul_lt_mul_left hη₁_pos.ne' hη₁_ne_top hlt_den
      calc (N : ℝ≥0∞) * η'
          = ((N : ℝ≥0∞) * η₁) / (2 * ((N : ℝ≥0∞) + 1)) := by
            dsimp only [η']; rw [mul_div_assoc]
        _ < (((N : ℝ≥0∞) + 1) * η₁) / (2 * ((N : ℝ≥0∞) + 1)) := by
            rw [ENNReal.div_lt_iff (Or.inl hden_pos.ne') (Or.inl hden_ne_top),
              ENNReal.div_mul_cancel hden_pos.ne' hden_ne_top]
            exact hmul_lt
        _ = η₁ / 2 := by
            rw [mul_comm (2 : ℝ≥0∞) _, ENNReal.mul_div_mul_left _ _
              (by positivity) (by finiteness)]
    calc μ F ≤ μ (⋃ C ∈ P.parts, (C \ V C)) := measure_mono hF_sub
      _ ≤ ∑ C ∈ P.parts, μ (C \ V C) := measure_biUnion_finset_le _ _
      _ ≤ (N : ℝ≥0∞) * η' := hsum_le
      _ < η₁ / 2 := hN_mul_lt
  have hhalf_pos : (0 : ℝ≥0∞) < η₁ / 2 := ENNReal.div_pos hη₁_pos.ne' (by norm_num)
  obtain ⟨E, hF_sub_E, hE_open, _, hE_diff⟩ :=
    hF_closed.measurableSet.exists_isOpen_sdiff_lt (measure_ne_top μ F) hhalf_pos.ne'
  refine ⟨P, V, E, hP_meas, hP_diam, fun C hC ↦ ?_, hE_open, ?_, ?_⟩
  · rw [hV_eq C hC]
    exact ⟨hV₀_open ⟨C, hC⟩, hV₀_cl ⟨C, hC⟩, (hV₀_lt ⟨C, hC⟩).trans hη'_lt_η⟩
  · calc μ E = μ (F ∪ (E \ F)) := by rw [Set.union_sdiff_cancel hF_sub_E]
      _ ≤ μ F + μ (E \ F) := measure_union_le F (E \ F)
      _ < η₁ / 2 + η₁ / 2 := ENNReal.add_lt_add hF_lt hE_diff
      _ = η₁ := ENNReal.add_halves η₁
      _ ≤ η := min_le_left _ _
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    by_cases hxU : x ∈ ⋃ C ∈ P.parts, V C
    · exact Or.inr hxU
    · exact Or.inl (hF_sub_E hxU)

end SmallBoundary

section SmallDiameterSequence

private noncomputable def levelSmallDiamPartition (X : Type*) [PseudoMetricSpace X]
    [CompactSpace X] (k : ℕ) : Finpartition (Set.univ : Set X) :=
  let r : ℝ := 1 / (2 * ((k : ℝ) + 1))
  have hr : 0 < r := by positivity
  let htb := Metric.totallyBounded_iff.mp (isCompact_univ (X := X)).totallyBounded r hr
  let s : Finset X := htb.choose_spec.1.toFinset
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  have hcov : (⋃ i : Fin s.card, Metric.ball (e i).1 r) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨c, hct, hxc⟩ := Set.mem_iUnion₂.mp (htb.choose_spec.2 (Set.mem_univ x))
    refine Set.mem_iUnion.mpr ⟨e.symm ⟨c, htb.choose_spec.1.mem_toFinset.mpr hct⟩, ?_⟩
    simpa using hxc
  disjointBallPartition (fun i ↦ (e i).1) (fun _ ↦ r) hcov

private lemma measurableSet_levelSmallDiamPartition {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (k : ℕ) {C : Set X}
    (hC : C ∈ (levelSmallDiamPartition X k).parts) : MeasurableSet C := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hC).2
  exact Metric.isOpen_ball.measurableSet.diff
    (MeasurableSet.biUnion (Set.to_countable _) fun _ _ ↦ Metric.isOpen_ball.measurableSet)

private lemma diam_levelSmallDiamPartition_lt {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] (k : ℕ) {C : Set X} (hC : C ∈ (levelSmallDiamPartition X k).parts)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) : dist x y < 1 / ((k : ℝ) + 1) := by
  obtain ⟨i, -, hEq⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hC).2
  rw [← hEq] at hx hy
  set c0 := ((Fintype.equivFinOfCardEq (Fintype.card_coe
    (Metric.totallyBounded_iff.mp (isCompact_univ (X := X)).totallyBounded
      (1 / (2 * ((k : ℝ) + 1))) (by positivity)).choose_spec.1.toFinset)).symm i).1
  have hxB : dist x c0 < 1 / (2 * ((k : ℝ) + 1)) := Metric.mem_ball.mp hx.1
  have hyB : dist y c0 < 1 / (2 * ((k : ℝ) + 1)) := Metric.mem_ball.mp hy.1
  have hsum : 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
    field_simp; ring
  calc dist x y ≤ dist x c0 + dist c0 y := dist_triangle x c0 y
    _ = dist x c0 + dist y c0 := by rw [dist_comm c0 y]
    _ < 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) := add_lt_add hxB hyB
    _ = 1 / ((k : ℝ) + 1) := hsum

/-- Canonical refining sequence of finite partitions of a compact pseudometric space `X`, where the
`k`-th partition has Borel-measurable atoms of diameter strictly less than `(k + 1)⁻¹`. -/
noncomputable def smallDiameterRefinementSeq (X : Type*) [PseudoMetricSpace X] [CompactSpace X] :
    ℕ → Finpartition (Set.univ : Set X)
  | 0 => levelSmallDiamPartition X 0
  | k + 1 => smallDiameterRefinementSeq X k ⊓ levelSmallDiamPartition X (k + 1)

/-- Successive refinement property of `MeasureTheory.smallDiameterRefinementSeq`: step `k + 1`
refines step `k`. -/
lemma smallDiameterRefinementSeq_succ (X : Type*) [PseudoMetricSpace X] [CompactSpace X] (k : ℕ) :
    smallDiameterRefinementSeq X (k + 1) ≤ smallDiameterRefinementSeq X k := by
  rw [smallDiameterRefinementSeq]
  exact inf_le_left

/-- The canonical small-diameter partition sequence is antitone under partition refinement:
`k ≤ m → smallDiameterRefinementSeq X m ≤ smallDiameterRefinementSeq X k`. -/
theorem smallDiameterRefinementSeq_antitone (X : Type*) [PseudoMetricSpace X] [CompactSpace X] :
    Antitone (smallDiameterRefinementSeq X) :=
  antitone_nat_of_succ_le (smallDiameterRefinementSeq_succ X)

/-- Every atom of `smallDiameterRefinementSeq X k` is Borel-measurable. -/
theorem measurableSet_smallDiameterRefinementSeq {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (k : ℕ) {C : Set X}
    (hC : C ∈ (smallDiameterRefinementSeq X k).parts) : MeasurableSet C := by
  induction k generalizing C with
  | zero => exact measurableSet_levelSmallDiamPartition 0 hC
  | succ k ih =>
    rw [smallDiameterRefinementSeq] at hC
    exact Finpartition.measurableSet_of_mem_inf (fun _ ↦ ih)
      (fun _ ↦ measurableSet_levelSmallDiamPartition (k + 1)) hC

/-- Every atom of `smallDiameterRefinementSeq X k` has diameter strictly less than `(k + 1)⁻¹`. -/
theorem diam_smallDiameterRefinementSeq_lt {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (k : ℕ) {C : Set X} (hC : C ∈ (smallDiameterRefinementSeq X k).parts)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) : dist x y < 1 / ((k : ℝ) + 1) := by
  have hle : smallDiameterRefinementSeq X k ≤ levelSmallDiamPartition X k := by
    cases k with
    | zero => exact le_rfl
    | succ m => rw [smallDiameterRefinementSeq]; exact inf_le_right
  obtain ⟨A, hA, hCA⟩ := hle hC
  exact diam_levelSmallDiamPartition_lt k hA (hCA hx) (hCA hy)

end SmallDiameterSequence

section MeshZeroApproximation

private lemma sum_measureReal_inter_parts' {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) {B : Set X} (hB : MeasurableSet B) :
    ∑ A ∈ P.parts, μ.real (A ∩ B) = μ.real B := by
  have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
  have hunion : (⋃ A ∈ P.parts, A ∩ B) = B := Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ ↦
    Set.inter_subset_right) fun x hxB ↦
    let ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
    Set.mem_iUnion₂.mpr ⟨A, hA, hxA, hxB⟩
  conv_rhs => rw [← hunion]
  exact (measureReal_biUnion_finset (μ := μ) (f := fun A ↦ A ∩ B)
    (fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
    (fun A hA ↦ (hP A hA).inter hB)).symm

private noncomputable def condPartTerm' {X : Type*} [MeasurableSpace X] (μ : Measure X) (A : Set X)
    (Q : Finpartition (Set.univ : Set X)) : ℝ :=
  ∑ B ∈ Q.parts, μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B)

private lemma condPartitionEntropy_eq_sum_condPartTerm' {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {P Q : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    condPartitionEntropy μ P Q = ∑ A ∈ P.parts, condPartTerm' μ A Q := by
  classical
  rw [condPartitionEntropy_def, partitionEntropy_def, partitionEntropy_def]
  have hinf_sum : ∑ C ∈ (P ⊓ Q).parts, Real.negMulLog (μ.real C) =
      ∑ A ∈ P.parts, ∑ B ∈ Q.parts, Real.negMulLog (μ.real (A ∩ B)) := by
    have herase : (P ⊓ Q).parts =
        ((P.parts ×ˢ Q.parts).filter fun bc ↦ bc.1 ∩ bc.2 ≠ ∅).image fun bc ↦ bc.1 ∩ bc.2 := by
      ext C
      simp only [Finpartition.parts_inf, Finset.mem_erase, Set.bot_eq_empty, Finset.mem_image,
        Finset.mem_filter, Finset.mem_product]
      exact ⟨fun ⟨hC, bc, hbc, h⟩ ↦ ⟨bc, ⟨hbc, h ▸ hC⟩, h⟩,
        fun ⟨bc, ⟨hbc, hne⟩, h⟩ ↦ ⟨h ▸ hne, bc, hbc, h⟩⟩
    have hinj : Set.InjOn (fun bc : Set X × Set X ↦ bc.1 ∩ bc.2)
        ↑((P.parts ×ˢ Q.parts).filter fun bc ↦ bc.1 ∩ bc.2 ≠ ∅) := by
      intro bc₁ h₁ bc₂ h₂ h12
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h₁ h₂
      have hne : (bc₁.1 ∩ bc₁.2).Nonempty := Set.nonempty_iff_ne_empty.mpr h₁.2
      obtain ⟨x, hx1, hx2⟩ := hne
      have hmem : x ∈ bc₁.1 ∩ bc₁.2 := ⟨hx1, hx2⟩
      change x ∈ (fun bc : Set X × Set X ↦ bc.1 ∩ bc.2) bc₁ at hmem
      rw [h12] at hmem
      have hA : bc₁.1 = bc₂.1 := by
        by_contra hneA
        exact Set.disjoint_left.mp (P.disjoint h₁.1.1 h₂.1.1 hneA) hx1 hmem.1
      have hB : bc₁.2 = bc₂.2 := by
        by_contra hneB
        exact Set.disjoint_left.mp (Q.disjoint h₁.1.2 h₂.1.2 hneB) hx2 hmem.2
      exact Prod.ext hA hB
    rw [herase, Finset.sum_image hinj]
    have hsplit : ∑ x ∈ P.parts ×ˢ Q.parts, Real.negMulLog (μ.real (x.1 ∩ x.2)) =
        (∑ x ∈ (P.parts ×ˢ Q.parts).filter (fun bc ↦ bc.1 ∩ bc.2 ≠ ∅),
          Real.negMulLog (μ.real (x.1 ∩ x.2))) +
        ∑ x ∈ (P.parts ×ˢ Q.parts).filter (fun bc ↦ ¬bc.1 ∩ bc.2 ≠ ∅),
          Real.negMulLog (μ.real (x.1 ∩ x.2)) :=
        (Finset.sum_filter_add_sum_filter_not (P.parts ×ˢ Q.parts)
          (fun bc ↦ bc.1 ∩ bc.2 ≠ ∅)
          (fun bc : Set X × Set X ↦ Real.negMulLog (μ.real (bc.1 ∩ bc.2)))).symm
    have hzero : ∑ x ∈ (P.parts ×ˢ Q.parts).filter (fun bc ↦ ¬bc.1 ∩ bc.2 ≠ ∅),
        Real.negMulLog (μ.real (x.1 ∩ x.2)) = 0 :=
      Finset.sum_eq_zero fun bc hbc ↦ by
        rw [Classical.not_not.mp (Finset.mem_filter.mp hbc).2, measureReal_empty,
          Real.negMulLog_zero]
    rw [hzero, add_zero] at hsplit
    rw [← hsplit, Finset.sum_product]
  rw [hinf_sum, Finset.sum_comm]
  have hterm (B : Set X) (hB : B ∈ Q.parts) : ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B)) =
      Real.negMulLog (μ.real B) +
        ∑ A ∈ P.parts, μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
    by_cases hB0 : μ.real B = 0
    · have hAB0 (A : Set X) : μ.real (A ∩ B) = 0 := le_antisymm
        ((measureReal_mono (μ := μ) Set.inter_subset_right).trans_eq hB0) measureReal_nonneg
      rw [Finset.sum_eq_zero fun A _ ↦ by rw [hAB0 A, Real.negMulLog_zero], hB0,
        Real.negMulLog_zero, zero_add, Finset.sum_eq_zero fun _ _ ↦ by simp]
    · have hexp (A : Set X) (_ : A ∈ P.parts) : Real.negMulLog (μ.real (A ∩ B)) =
          (μ.real (A ∩ B) / μ.real B) * Real.negMulLog (μ.real B) +
            μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
        conv_lhs => rw [show μ.real (A ∩ B) = μ.real B * (μ.real (A ∩ B) / μ.real B) from
          (mul_div_cancel₀ _ hB0).symm]
        exact Real.negMulLog_mul _ _
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
        sum_measureReal_inter_parts' μ hP (hQ B hB), div_self hB0, one_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, add_sub_cancel_left, Finset.sum_comm]
  rfl

private lemma mul_negMulLog_div_le_negMulLog {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    q * Real.negMulLog (p / q) ≤ Real.negMulLog p := by
  by_cases hq0 : q = 0
  · have hp0' : p = 0 := le_antisymm (hpq.trans_eq hq0) hp0
    simp [hq0, hp0']
  · have hq_pos : 0 < q := lt_of_le_of_ne (hp0.trans hpq) (Ne.symm hq0)
    have hexp : Real.negMulLog p =
        (p / q) * Real.negMulLog q + q * Real.negMulLog (p / q) := by
      conv_lhs => rw [show p = q * (p / q) from (mul_div_cancel₀ _ hq0).symm]
      exact Real.negMulLog_mul q (p / q)
    have hnn : 0 ≤ (p / q) * Real.negMulLog q :=
      mul_nonneg (div_nonneg hp0 hq_pos.le) (Real.negMulLog_nonneg hq_pos.le hq1)
    linarith

private lemma negMulLog_mono_of_le_exp_neg_one {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hq : q ≤ Real.exp (-1)) : Real.negMulLog p ≤ Real.negMulLog q := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · rw [Real.negMulLog_zero]
    exact Real.negMulLog_nonneg (hp0.trans hpq)
      (hq.trans (Real.exp_le_one_iff.mpr (by norm_num)))
  · rcases eq_or_lt_of_le hpq with rfl | hpq_lt
    · exact le_rfl
    · have hq_pos : 0 < q := hp_pos.trans hpq_lt
      have hlog_q : Real.log q ≤ -1 := by
        have h1 := Real.log_le_log hq_pos hq
        rwa [Real.log_exp] at h1
      have hlog_sub2 : Real.log q - Real.log p ≤ (q - p) / p := by
        rw [← Real.log_div hq_pos.ne' hp_pos.ne']
        have h1' := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
        calc Real.log (q / p) ≤ q / p - 1 := h1'
          _ = (q - p) / p := by field_simp
      have hmul2 : p * (Real.log q - Real.log p) ≤ q - p := by
        have h := mul_le_mul_of_nonneg_left hlog_sub2 hp_pos.le
        rwa [mul_div_cancel₀ _ hp_pos.ne'] at h
      have hmul3 : q * Real.log q - p * Real.log p ≤ 0 := by
        calc q * Real.log q - p * Real.log p
            = (q - p) * Real.log q + p * (Real.log q - Real.log p) := by ring
          _ ≤ (q - p) * (-1) + (q - p) :=
              add_le_add (mul_le_mul_of_nonneg_left hlog_q (sub_pos.mpr hpq_lt).le) hmul2
          _ = 0 := by ring
      simp only [Real.negMulLog]
      linarith

private noncomputable def finpartitionOfMap {X ι : Type*} [Fintype ι]
    (P : Finpartition (Set.univ : Set X)) (f : P.parts → ι) :
    Finpartition (Set.univ : Set X) :=
  let G : ι → Set X := fun i ↦ ⋃ (C : P.parts) (_ : f C = i), C.1
  have hG_disj : Pairwise (Disjoint on G) := fun i₁ i₂ hne ↦ by
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨C₁, hC₁, hx₁C⟩ := Set.mem_iUnion₂.mp hx₁
    obtain ⟨C₂, hC₂, hx₂C⟩ := Set.mem_iUnion₂.mp hx₂
    by_cases hC12 : C₁ = C₂
    · exact hne (hC₁.symm.trans (hC12 ▸ hC₂))
    · exact Set.disjoint_left.mp (P.disjoint C₁.2 C₂.2 (fun h ↦ hC12 (Subtype.ext h))) hx₁C hx₂C
  have hG_univ : (⋃ i : ι, G i) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    have huniv : (⋃ C ∈ P.parts, C) = Set.univ := by
      simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
    obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp (huniv.symm ▸ Set.mem_univ x)
    exact Set.mem_iUnion.mpr ⟨f ⟨C, hC⟩, Set.mem_iUnion₂.mpr ⟨⟨C, hC⟩, rfl, hxC⟩⟩
  Finpartition.ofErase (Finset.univ.image G)
    (Finset.supIndep_iff_pairwiseDisjoint.mpr fun u hu v hv huv ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      exact hG_disj fun h ↦ huv (congrArg G h))
    (by rw [Finset.sup_id_set_eq_sUnion, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.sUnion_range, hG_univ])

/-- **Mesh-zero conditional entropy vanishing**: for any measurable finite partition `Q` of a
compact metric probability space `(X, μ)` and any `ε > 0`, there exists `δ > 0` such that every
measurable finite partition `P` of diameter `< δ` satisfies `condPartitionEntropy μ Q P < ε`. -/
theorem tendsto_condPartitionEntropy_of_diam_lt {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {Q : Finpartition (Set.univ : Set X)} (hQ : ∀ B ∈ Q.parts, MeasurableSet B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P : Finpartition (Set.univ : Set X),
      (∀ C ∈ P.parts, MeasurableSet C) →
      (∀ C ∈ P.parts, ∀ x ∈ C, ∀ y ∈ C, dist x y < δ) →
      condPartitionEntropy μ Q P < ε := by
  classical
  have huniv_ne : (Set.univ : Set X) ≠ ⊥ := fun h ↦
    one_ne_zero ((measure_univ (μ := μ)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))
  have hQ_ne : Q.parts.Nonempty := Q.parts_nonempty huniv_ne
  let m : ℕ := Q.parts.card
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hQ_ne.card_pos
  have : Nonempty Q.parts := Finset.Nonempty.coe_sort hQ_ne
  let B₀ : Q.parts := Classical.arbitrary Q.parts
  let errFn : ℝ → ℝ := fun t ↦ (m : ℝ) * (t + (m : ℝ) * Real.negMulLog (t / (m : ℝ)))
  have herr_cont : Continuous errFn := by dsimp only [errFn]; fun_prop
  have herr_zero : errFn 0 = 0 := by simp [errFn]
  have hnhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), errFn t < ε :=
    (herr_cont.continuousAt (x := 0)).eventually (by rw [herr_zero]; exact gt_mem_nhds hε)
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp hnhds
  let γ : ℝ := min (r₀ / 2) (1 / 4)
  have hγ_pos : 0 < γ := lt_min (half_pos hr₀_pos) (by norm_num)
  have hγ_le_quarter : γ ≤ 1 / 4 := min_le_right _ _
  have hγ_err : errFn γ < ε := by
    refine hr₀ ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hγ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos)
  have hγ_each_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (γ / (m : ℝ)) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have hK_ex : ∀ B : Q.parts, ∃ K : Set X, K ⊆ B.1 ∧ IsCompact K ∧
      μ (B.1 \ K) < ENNReal.ofReal (γ / (m : ℝ)) := fun B ↦
    (hQ B.1 B.2).exists_isCompact_sdiff_lt (measure_ne_top μ B.1) hγ_each_pos.ne'
  choose K hKB hKcomp hKdiff using hK_ex
  have hsep_pair : ∀ (B₁ B₂ : Q.parts), B₁ ≠ B₂ →
      ∃ dB : ℝ, 0 < dB ∧ ∀ x ∈ K B₁, ∀ y ∈ K B₂, dB ≤ dist x y := by
    intro B₁ B₂ hne
    have hdisj : Disjoint (K B₁) (K B₂) :=
      (Q.disjoint B₁.2 B₂.2 (fun h ↦ hne (Subtype.ext h))).mono (hKB B₁) (hKB B₂)
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      (hKcomp B₁).exists_thickening_subset_open (hKcomp B₂).isClosed.isOpen_compl
        hdisj.subset_compl_right
    refine ⟨r, hr_pos, fun x hx y hy ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    exact hr_sub (Metric.mem_thickening_iff.mpr ⟨x, hx, by rwa [dist_comm]⟩) hy
  let pairs := (Finset.univ : Finset (Q.parts × Q.parts)).filter fun p ↦ p.1 ≠ p.2
  choose dPair hdPair_pos hdPair_le using fun (p : {p // p ∈ pairs}) ↦
    hsep_pair p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2
  let dMin : ℝ :=
    if hne : pairs.Nonempty then
      (pairs.attach.image dPair).min' (Finset.Nonempty.image (Finset.attach_nonempty_iff.mpr hne) _)
    else 1
  have hdMin_pos : 0 < dMin := by
    dsimp only [dMin]
    split_ifs with hne
    · rw [Finset.lt_min'_iff]
      intro d hd
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hd
      exact hdPair_pos p
    · exact zero_lt_one
  have hdMin_le : ∀ (B₁ B₂ : Q.parts), B₁ ≠ B₂ → ∀ x ∈ K B₁, ∀ y ∈ K B₂, dMin ≤ dist x y := by
    intro B₁ B₂ hne x hx y hy
    have hp : (B₁, B₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hle1 : dMin ≤ dPair ⟨(B₁, B₂), hp⟩ := by
      dsimp only [dMin]
      split_ifs with hneP
      · exact Finset.min'_le _ _ (Finset.mem_image_of_mem dPair (Finset.mem_attach _ _))
      · exact absurd ⟨(B₁, B₂), hp⟩ hneP
    exact hle1.trans (hdPair_le ⟨(B₁, B₂), hp⟩ x hx y hy)
  refine ⟨dMin, hdMin_pos, fun P hP_meas hP_diam ↦ ?_⟩
  let assign : P.parts → Q.parts := fun C ↦
    if hex : ∃ B : Q.parts, (C.1 ∩ K B).Nonempty then hex.choose else B₀
  have hassign_unique : ∀ (C : P.parts) (B : Q.parts), (C.1 ∩ K B).Nonempty → assign C = B := by
    intro C B hCB
    have hex : ∃ B' : Q.parts, (C.1 ∩ K B').Nonempty := ⟨B, hCB⟩
    simp only [assign, hex, ↓reduceDIte]
    by_contra hne
    obtain ⟨x, hxC, hxK1⟩ := hex.choose_spec
    obtain ⟨y, hyC, hyK2⟩ := hCB
    have hd1 : dMin ≤ dist x y := hdMin_le hex.choose B hne x hxK1 y hyK2
    have hd2 : dist x y < dMin := hP_diam C.1 C.2 x hxC y hyC
    linarith
  let Qtilde := finpartitionOfMap P assign
  have hPQtilde : P ≤ Qtilde := by
    intro C hC
    let G : Q.parts → Set X := fun B ↦ ⋃ (D : P.parts) (_ : assign D = B), D.1
    have hsub : C ⊆ G (assign ⟨C, hC⟩) := fun x hxC ↦
      Set.mem_iUnion₂.mpr ⟨⟨C, hC⟩, rfl, hxC⟩
    have hne : G (assign ⟨C, hC⟩) ≠ ∅ :=
      Set.nonempty_iff_ne_empty.mp ((Set.nonempty_iff_ne_empty.mpr (P.ne_bot hC)).mono hsub)
    refine ⟨G (assign ⟨C, hC⟩), ?_, hsub⟩
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_image.mpr ⟨assign ⟨C, hC⟩, Finset.mem_univ _, rfl⟩⟩
  have hQtilde_meas : ∀ E ∈ Qtilde.parts, MeasurableSet E := fun E hE ↦
    Finpartition.measurableSet_of_mem_of_le hP_meas hPQtilde hE
  let G : Q.parts → Set X := fun B ↦ ⋃ (D : P.parts) (_ : assign D = B), D.1
  have hKB_sub_GB : ∀ B : Q.parts, K B ⊆ G B := by
    intro B x hxK
    have huniv : (⋃ C ∈ P.parts, C) = Set.univ := by
      simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
    obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp (huniv.symm ▸ Set.mem_univ x)
    have hass : assign ⟨C, hC⟩ = B := hassign_unique ⟨C, hC⟩ B ⟨x, hxC, hxK⟩
    exact Set.mem_iUnion₂.mpr ⟨⟨C, hC⟩, hass, hxC⟩
  have hGB_meas : ∀ B : Q.parts, MeasurableSet (G B) := fun B ↦
    MeasurableSet.iUnion fun D ↦ MeasurableSet.iUnion fun _ ↦ hP_meas D.1 D.2
  have hGB_disj : Pairwise (Disjoint on G) := fun B₁ B₂ hne ↦ by
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨C₁, hC₁, hx₁C⟩ := Set.mem_iUnion₂.mp hx₁
    obtain ⟨C₂, hC₂, hx₂C⟩ := Set.mem_iUnion₂.mp hx₂
    by_cases hC12 : C₁ = C₂
    · exact hne (hC₁.symm.trans (hC12 ▸ hC₂))
    · exact Set.disjoint_left.mp (P.disjoint C₁.2 C₂.2 (fun h ↦ hC12 (Subtype.ext h))) hx₁C hx₂C
  have hdiff_sum_lt : (∑ B : Q.parts, μ.real (G B \ K B)) < γ := by
    have hdisj_diff : ((Finset.univ : Finset Q.parts) : Set Q.parts).PairwiseDisjoint
        (fun B ↦ G B \ K B) :=
      fun B₁ _ B₂ _ hne ↦ (hGB_disj hne).mono Set.sdiff_subset Set.sdiff_subset
    have hmeas_diff : ∀ B : Q.parts, MeasurableSet (G B \ K B) := fun B ↦
      (hGB_meas B).diff (hKcomp B).isClosed.measurableSet
    have hunion_diff : (⋃ B : Q.parts, (G B \ K B)) = (⋃ B : Q.parts, K B)ᶜ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_compl_iff, not_exists]
      refine ⟨fun ⟨B, hxG, hxnotK⟩ B' hxKB' ↦ ?_, fun hnotK ↦ ?_⟩
      · by_cases hBB' : B = B'
        · exact hxnotK (hBB' ▸ hxKB')
        · exact Set.disjoint_left.mp (hGB_disj hBB') hxG (hKB_sub_GB B' hxKB')
      · have hunivG : (⋃ B : Q.parts, G B) = Set.univ := by
          refine Set.eq_univ_of_forall fun y ↦ ?_
          have huniv : (⋃ C ∈ P.parts, C) = Set.univ := by
            simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
          obtain ⟨C, hC, hyC⟩ := Set.mem_iUnion₂.mp (huniv.symm ▸ Set.mem_univ y)
          exact Set.mem_iUnion.mpr ⟨assign ⟨C, hC⟩, Set.mem_iUnion₂.mpr ⟨⟨C, hC⟩, rfl, hyC⟩⟩
        obtain ⟨B, hxG⟩ := Set.mem_iUnion.mp (hunivG.symm ▸ Set.mem_univ x)
        exact ⟨B, hxG, hnotK B⟩
    have hcompl_sub : (⋃ B : Q.parts, K B)ᶜ ⊆ ⋃ B : Q.parts, (B.1 \ K B) := by
      intro x hx
      have huniv : (⋃ B ∈ Q.parts, B) = Set.univ := by
        simpa [Finset.sup_id_set_eq_sUnion] using Q.sup_parts
      obtain ⟨B, hB, hxB⟩ := Set.mem_iUnion₂.mp (huniv.symm ▸ Set.mem_univ x)
      exact Set.mem_iUnion.mpr ⟨⟨B, hB⟩, hxB, fun hxK ↦ hx (Set.mem_iUnion.mpr ⟨⟨B, hB⟩, hxK⟩)⟩
    have hbi_eq : ∑ B : Q.parts, μ.real (G B \ K B) = μ.real (⋃ B : Q.parts, (G B \ K B)) := by
      have h := measureReal_biUnion_finset (μ := μ) (s := Finset.univ)
        (f := fun B : Q.parts ↦ G B \ K B) hdisj_diff (fun B _ ↦ hmeas_diff B)
      simpa using h.symm
    have hsum_K : ∑ B : Q.parts, μ.real (B.1 \ K B) < γ := by
      calc ∑ B : Q.parts, μ.real (B.1 \ K B)
          < ∑ _B : Q.parts, (γ / (m : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun B _ ↦
              ((ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr
                (hKdiff B)).trans_eq (ENNReal.toReal_ofReal (by positivity))
        _ = (m : ℝ) * (γ / (m : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ = γ := mul_div_cancel₀ _ hm_pos.ne'
    calc ∑ B : Q.parts, μ.real (G B \ K B)
        = μ.real (⋃ B : Q.parts, (G B \ K B)) := hbi_eq
      _ = μ.real (⋃ B : Q.parts, K B)ᶜ := by rw [hunion_diff]
      _ ≤ μ.real (⋃ B : Q.parts, (B.1 \ K B)) := measureReal_mono hcompl_sub
      _ ≤ ∑ B : Q.parts, μ.real (B.1 \ K B) :=
          measureReal_iUnion_fintype_le (fun B : Q.parts ↦ B.1 \ K B)
      _ < γ := hsum_K
  have hterm_each (B : Q.parts) :
      condPartTerm' μ B.1 Qtilde < γ + (m : ℝ) * Real.negMulLog (γ / (m : ℝ)) := by
    have hsum_G : condPartTerm' μ B.1 Qtilde =
        ∑ B' : Q.parts, μ.real (G B') * Real.negMulLog (μ.real (B.1 ∩ G B') / μ.real (G B')) := by
      have hparts_eq : Qtilde.parts = (Finset.univ.image G).erase ∅ := rfl
      dsimp only [condPartTerm']
      have hparts : ((Finset.univ.image G).erase ∅) =
          (Finset.univ.filter fun B' : Q.parts ↦ G B' ≠ ∅).image G := by
        ext E
        simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨hE, B', h⟩ ↦ ⟨B', h ▸ hE, h⟩, fun ⟨B', hne, h⟩ ↦ ⟨h ▸ hne, B', h⟩⟩
      have hinj : Set.InjOn G ↑(Finset.univ.filter fun B' : Q.parts ↦ G B' ≠ ∅) := by
        intro B₁ h₁ B₂ h₂ heq
        by_contra hne
        have h1ne : G B₁ ≠ ∅ := (Finset.mem_filter.mp h₁).2
        obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr h1ne
        exact Set.disjoint_left.mp (hGB_disj hne) hx (heq ▸ hx)
      rw [hparts_eq, hparts, Finset.sum_image hinj]
      have hsplitG : ∑ B' : Q.parts,
            μ.real (G B') * Real.negMulLog (μ.real (B.1 ∩ G B') / μ.real (G B')) =
          (∑ B' ∈ Finset.univ.filter (fun B' : Q.parts ↦ G B' ≠ ∅),
            μ.real (G B') * Real.negMulLog (μ.real (B.1 ∩ G B') / μ.real (G B'))) +
          ∑ B' ∈ Finset.univ.filter (fun B' : Q.parts ↦ ¬G B' ≠ ∅),
            μ.real (G B') * Real.negMulLog (μ.real (B.1 ∩ G B') / μ.real (G B')) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun B' : Q.parts ↦ G B' ≠ ∅)
          (fun B' : Q.parts ↦
            μ.real (G B') * Real.negMulLog (μ.real (B.1 ∩ G B') / μ.real (G B')))).symm
      have hzero : ∑ B' ∈ Finset.univ.filter (fun B' : Q.parts ↦ ¬G B' ≠ ∅),
          μ.real (G B') * Real.negMulLog (μ.real (B.1 ∩ G B') / μ.real (G B')) = 0 :=
        Finset.sum_eq_zero fun B' hB' ↦ by
          have hE0 : G B' = ∅ := Classical.not_not.mp (Finset.mem_filter.mp hB').2
          simp [hE0]
      rw [hzero, add_zero] at hsplitG
      exact hsplitG.symm
    rw [hsum_G, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ B)]
    have hdiag : μ.real (G B) * Real.negMulLog (μ.real (B.1 ∩ G B) / μ.real (G B)) < γ := by
      by_cases hGB0 : μ.real (G B) = 0
      · simp [hGB0, hγ_pos]
      · have hq_nn : 0 ≤ μ.real (B.1 ∩ G B) / μ.real (G B) :=
          div_nonneg measureReal_nonneg measureReal_nonneg
        have h1 := mul_le_mul_of_nonneg_left (Real.negMulLog_le_one_sub_self hq_nn)
          (measureReal_nonneg (μ := μ) (s := G B))
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hGB0] at h1
        have hdiff_eq : μ.real (G B) - μ.real (B.1 ∩ G B) = μ.real (G B \ B.1) := by
          rw [← measureReal_inter_add_sdiff (μ := μ) (hQ B.1 B.2) (s := G B),
            Set.inter_comm, add_sub_cancel_left]
        have hsub_KB : μ.real (G B \ B.1) ≤ μ.real (G B \ K B) :=
          measureReal_mono (Set.sdiff_subset_sdiff_right (hKB B))
        have hle_diff : μ.real (G B \ K B) ≤ ∑ B' : Q.parts, μ.real (G B' \ K B') :=
          Finset.single_le_sum (f := fun B' : Q.parts ↦ μ.real (G B' \ K B'))
            (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ B)
        linarith
    have hoff (B' : Q.parts) (hB' : B' ∈ Finset.univ.erase B) :
        μ.real (G B') * Real.negMulLog (μ.real (B.1 ∩ G B') / μ.real (G B')) ≤
          Real.negMulLog (γ / (m : ℝ)) := by
      have hne : B' ≠ B := (Finset.mem_erase.mp hB').1
      have hp_le_q : μ.real (B.1 ∩ G B') ≤ μ.real (G B') :=
        measureReal_mono Set.inter_subset_right
      have hq_le1 : μ.real (G B') ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have hsub_K : B.1 ∩ G B' ⊆ B.1 \ K B := fun x ⟨hxB, hxGB'⟩ ↦
        ⟨hxB, fun hxK ↦ Set.disjoint_left.mp (hGB_disj hne.symm) (hKB_sub_GB B hxK) hxGB'⟩
      have hp_lt : μ.real (B.1 ∩ G B') < γ / (m : ℝ) :=
        (measureReal_mono hsub_K).trans_lt
          (((ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr
            (hKdiff B)).trans_eq (ENNReal.toReal_ofReal (by positivity)))
      have hgm_le : γ / (m : ℝ) ≤ Real.exp (-1) := by
        have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hQ_ne.card_pos
        have hhalf : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        have hexp_half : Real.exp (1 / 2) ≤ 2 := by
          rw [Real.exp_neg] at hhalf
          have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hhalf
          rw [inv_inv] at hinv
          norm_num at hinv
          exact hinv
        have hexp1 : Real.exp 1 ≤ 4 := by
          rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
          nlinarith [Real.exp_pos (1 / 2)]
        have hq_le_exp : (1 : ℝ) / 4 ≤ Real.exp (-1) := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (Real.exp_pos 1) hexp1
        calc γ / (m : ℝ) ≤ γ / 1 := div_le_div_of_nonneg_left hγ_pos.le zero_lt_one hm1
          _ = γ := div_one γ
          _ ≤ 1 / 4 := hγ_le_quarter
          _ ≤ Real.exp (-1) := hq_le_exp
      have hmono : Real.negMulLog (μ.real (B.1 ∩ G B')) ≤ Real.negMulLog (γ / (m : ℝ)) :=
        negMulLog_mono_of_le_exp_neg_one measureReal_nonneg hp_lt.le hgm_le
      exact (mul_negMulLog_div_le_negMulLog measureReal_nonneg hp_le_q hq_le1).trans hmono
    have hoff_sum : ∑ B' ∈ Finset.univ.erase B,
        μ.real (G B') * Real.negMulLog (μ.real (B.1 ∩ G B') / μ.real (G B')) ≤
          (m : ℝ) * Real.negMulLog (γ / (m : ℝ)) := by
      have hnml_nn : 0 ≤ Real.negMulLog (γ / (m : ℝ)) := by
        refine Real.negMulLog_nonneg (by positivity) ?_
        have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hQ_ne.card_pos
        calc γ / (m : ℝ) ≤ γ / 1 := div_le_div_of_nonneg_left hγ_pos.le zero_lt_one hm1
          _ = γ := div_one γ
          _ ≤ 1 := by linarith
      calc ∑ B' ∈ Finset.univ.erase B,
            μ.real (G B') * Real.negMulLog (μ.real (B.1 ∩ G B') / μ.real (G B'))
          ≤ ∑ _B' ∈ Finset.univ.erase B, Real.negMulLog (γ / (m : ℝ)) :=
            Finset.sum_le_sum hoff
        _ = ((Finset.univ.erase B).card : ℝ) * Real.negMulLog (γ / (m : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) * Real.negMulLog (γ / (m : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ hnml_nn
            have hsub_card : (Finset.univ.erase B).card ≤ m :=
              (Finset.card_erase_le).trans (by simp [m])
            exact_mod_cast hsub_card
    linarith
  have hcond_Qtilde : condPartitionEntropy μ Q Qtilde < ε := by
    rw [condPartitionEntropy_eq_sum_condPartTerm' μ hQ hQtilde_meas, ← Finset.sum_coe_sort Q.parts]
    calc ∑ B : Q.parts, condPartTerm' μ B.1 Qtilde
        < ∑ _B : Q.parts, (γ + (m : ℝ) * Real.negMulLog (γ / (m : ℝ))) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun B _ ↦ hterm_each B
      _ = errFn γ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ < ε := hγ_err
  exact (condPartitionEntropy_mono_right hQ hP_meas hPQtilde).trans_lt hcond_Qtilde

/-- **Mesh-zero dynamical entropy approximation**: for any measure-preserving transformation `T` on
a compact metric probability space `(X, μ)` and any sequence `P k` of measurable finite partitions
whose mesh tends to `0`, `ENNReal.ofReal (dynamicalPartitionEntropy T μ (P k))` converges to
`kolmogorovSinaiEntropy T μ`. -/
theorem tendsto_dynamicalPartitionEntropy_of_diam {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ)
    {P : ℕ → Finpartition (Set.univ : Set X)}
    (hP_meas : ∀ k, ∀ C ∈ (P k).parts, MeasurableSet C)
    {r : ℕ → ℝ} (hr_tendsto : Tendsto r atTop (𝓝 0))
    (hP_diam : ∀ k, ∀ C ∈ (P k).parts, ∀ x ∈ C, ∀ y ∈ C, dist x y < r k) :
    Tendsto (fun k ↦ ENNReal.ofReal (dynamicalPartitionEntropy T μ (P k))) atTop
      (𝓝 (kolmogorovSinaiEntropy T μ)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [kolmogorovSinaiEntropy_def] at ha
    obtain ⟨Q, hQ_lt⟩ := lt_iSup_iff.mp ha
    obtain ⟨hQ_meas, ha_lt_Q⟩ := lt_iSup_iff.mp hQ_lt
    have ha_ne_top : a ≠ ⊤ := ne_top_of_lt (ha_lt_Q.trans ENNReal.ofReal_lt_top)
    have hdiff_pos : 0 < dynamicalPartitionEntropy T μ Q - a.toReal := by
      have hlt : a.toReal < dynamicalPartitionEntropy T μ Q := by
        have := (ENNReal.toReal_lt_toReal ha_ne_top ENNReal.ofReal_ne_top).mpr ha_lt_Q
        rwa [ENNReal.toReal_ofReal (dynamicalPartitionEntropy_nonneg T Q)] at this
      linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := tendsto_condPartitionEntropy_of_diam_lt μ hQ_meas hdiff_pos
    filter_upwards [hr_tendsto.eventually (gt_mem_nhds hδ_pos)] with k hk
    have hcond_lt : condPartitionEntropy μ Q (P k) < dynamicalPartitionEntropy T μ Q - a.toReal :=
      hδ (P k) (hP_meas k) fun C hC x hx y hy ↦ (hP_diam k C hC x hx y hy).trans hk
    have hle_add := hT.dynamicalPartitionEntropy_le_add (hP_meas k) hQ_meas
    have ha_lt_Pk : a.toReal < dynamicalPartitionEntropy T μ (P k) := by linarith
    have hPk_pos : 0 < dynamicalPartitionEntropy T μ (P k) :=
      lt_of_le_of_lt ENNReal.toReal_nonneg ha_lt_Pk
    calc a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha_ne_top).symm
      _ < ENNReal.ofReal (dynamicalPartitionEntropy T μ (P k)) :=
          (ENNReal.ofReal_lt_ofReal_iff hPk_pos).mpr ha_lt_Pk
  · refine Eventually.of_forall fun k ↦ ?_
    refine lt_of_le_of_lt ?_ hb
    exact le_iSup₂ (f := fun (R : Finpartition (Set.univ : Set X))
      (_ : ∀ C ∈ R.parts, MeasurableSet C) ↦ ENNReal.ofReal (dynamicalPartitionEntropy T μ R))
      (P k) (hP_meas k)

/-- **Sequential realization of Kolmogorov–Sinai entropy**: for any measure-preserving
transformation `T` on a compact metric probability space `(X, μ)`,
`kolmogorovSinaiEntropy T μ` equals the supremum of `ENNReal.ofReal (dynamicalPartitionEntropy T μ
(smallDiameterRefinementSeq X k))` over `k : ℕ`. -/
theorem MeasurePreserving.kolmogorovSinaiEntropy_eq_iSup_smallDiameterRefinementSeq
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ) :
    kolmogorovSinaiEntropy T μ =
      ⨆ k : ℕ, ENNReal.ofReal (dynamicalPartitionEntropy T μ (smallDiameterRefinementSeq X k)) := by
  refine le_antisymm ?_ (iSup_le fun k ↦ le_iSup₂ (f := fun (R : Finpartition (Set.univ : Set X))
    (_ : ∀ C ∈ R.parts, MeasurableSet C) ↦ ENNReal.ofReal (dynamicalPartitionEntropy T μ R))
    (smallDiameterRefinementSeq X k) (fun _ hC ↦ measurableSet_smallDiameterRefinementSeq k hC))
  have hr_tendsto : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := tendsto_dynamicalPartitionEntropy_of_diam hT
    (fun k _ hC ↦ measurableSet_smallDiameterRefinementSeq k hC) hr_tendsto
    (fun k C hC x hx y hy ↦ diam_smallDiameterRefinementSeq_lt k hC hx hy)
  refine le_of_tendsto ht (Eventually.of_forall fun k ↦ ?_)
  exact le_iSup (fun m : ℕ ↦
    ENNReal.ofReal (dynamicalPartitionEntropy T μ (smallDiameterRefinementSeq X m))) k

end MeshZeroApproximation

end MeasureTheory
