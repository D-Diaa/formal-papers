module

public import PaperLib.Geometry.Metric.Alexandrov.TangentConeHilbert
public import PaperLib.Geometry.Metric.CATKappa.FrechetBarycenter
public import PaperLib.Geometry.Metric.CATKappa.Projection
public import PaperLib.Geometry.RiemannianMetric.ConeTransport.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Analysis.Convex.Caratheodory

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.Disjointed

/-!
# Barycenter First-Order Vanishing and Hilbert Support Splitting

Building on the flat geodesic cone addition and reversible Hilbert subcone `ReversibleSubcone`
from `PaperLib.Geometry.Metric.Alexandrov.TangentConeHilbert`, this module establishes the
Ohta–Yokota barycenter splitting theorems on separable $\mathrm{CAT}(\kappa) + \mathrm{CBB}(k)$
spaces:

1. **Separable cone set-integral representation** (`Metric.existsUnique_coneSetIntegralTangentLog`,
   `Metric.coneSetIntegralTangentLog`): unique vector $s_E \in C_b X$ representing
   $w \mapsto \int_E \langle w, \log_b y \rangle \, d\mu(y)$ on measurable subsets $E$ of a
   bounded $\kappa$-domain $D = \overline{B}(o, r)$.
2. **Barycenter first-order vanishing and Hilbert support splitting**: exact first-order vanishing,
   reversibility $\log_b(\mathrm{supp}\,\mu) \subseteq L_b$, vanishing Hilbert Bochner
   integral, $\mathrm{CAT}(0)$ specialization, and Carathéodory
   $(\dim_{\mathbb{R}} L_b + 1)$-point splitting.
3. **Base case on $\mathbb{R}$ and metric tripod sharpness**: antipodal witness on $\mathbb{R}$
   and sharpness on `Metric.MetricCone Metric.TripodPoles`.

## Main declarations

- `Metric.existsUnique_coneSetIntegralTangentLog`, `Metric.coneSetIntegralTangentLog`,
  `Metric.inner_coneSetIntegralTangentLog`: separable cone set-integral representation.
- `Metric.setIntegral_inner_tangentLog_eq_zero_of_isLocalMin`,
  `Metric.setIntegral_inner_tangentLog_eq_zero_of_isFrechetBarycenter_two`,
  `Metric.integral_inner_tangentLog_eq_zero_of_isFrechetBarycenter_two`: first-order vanishing.
- `Metric.isReversible_tangentLog_of_mem_support_of_isLocalMin`,
  `Metric.isReversible_tangentLog_of_mem_support_of_isFrechetBarycenter_two`,
  `Metric.integral_toReversibleSubcone_tangentLog_eq_zero_of_isFrechetBarycenter_two`,
  `Metric.isReversible_and_integral_eq_zero_of_isCATZeroSpace`: Hilbert support splitting.
- `Metric.exists_convex_combination_support_tangentLog_eq_zero_of_dimH_lt_top`: Carathéodory
  $(\\dim_{\\mathbb{R}} L_b + 1)$-point splitting for finite Hausdorff dimension.
- `Metric.barycenterSplitting_twoPoint_real_witness`, `Metric.TripodPoles`,
  `Metric.not_isCBB_and_barycenter_inner_neg_metricCone_tripodPoles`: base-case and sharpness
  witnesses.

## References

- S. Ohta, *Barycenters in Alexandrov spaces of curvature bounded below*, Adv. Geom. **12** (2012),
  571–587, Lemma 4.6 and Theorem 4.11.
- T. Yokota, *Rigidity of spaces with curvature bounded from below and above*, Adv. Geom. **12**
  (2012), 243–274, Theorem 45.
- D. Burago, Yu. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics, vol. 33, AMS, 2001, Chapters 4 and 10.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology

namespace Metric

/-! ### Part 3: Separable Cone Set-Integral Representation -/

section ConeSetIntegral

private lemma dist_closedBall_le_two_mul {X : Type*} [PseudoMetricSpace X]
    {o b y : X} {r : ℝ} (hb : b ∈ Metric.closedBall o r) (hy : y ∈ Metric.closedBall o r) :
    dist b y ≤ 2 * r := by
  have := dist_triangle b o y
  linarith [Metric.mem_closedBall.1 hb, (dist_comm o y).symm ▸ Metric.mem_closedBall.1 hy]

private lemma edist_lt_catKappaDiameter_of_closedBall {κ : ℝ} {X : Type*} [PseudoMetricSpace X]
    {o b y : X} {r : ℝ} (hr : IsKappaDomainRadius κ r)
    (hb : b ∈ Metric.closedBall o r) (hy : y ∈ Metric.closedBall o r) :
    edist b y < catKappaDiameter κ := by
  rw [edist_dist]
  exact (ENNReal.ofReal_le_ofReal (dist_closedBall_le_two_mul hb hy)).trans_lt
    hr.two_mul_lt_catKappaDiameter

private lemma integrableOn_inner_tangentLog {κ : ℝ} {X : Type*} [MetricSpace X]
    (hX : IsCATKappaSpace κ X) [MeasurableSpace X] [OpensMeasurableSpace X]
    {o b : X} {r : ℝ} (hr : IsKappaDomainRadius κ r) (hb : b ∈ Metric.closedBall o r)
    (μ : Measure X) [IsFiniteMeasure μ] (w : TangentCone κ hX b) {E : Set X}
    (hEm : MeasurableSet E) (hED : E ⊆ Metric.closedBall o r) :
    IntegrableOn (fun y ↦ TangentCone.inner w (tangentLog κ hX b y)) E μ := by
  have hsub : E ⊆ {y : X | edist b y < catKappaDiameter κ} := fun y hy ↦
    edist_lt_catKappaDiameter_of_closedBall hr hb (hED hy)
  refine ⟨((TangentCone.continuous_inner.comp (continuous_const.prodMk continuous_id))
      |>.comp_continuousOn (continuousOn_tangentLog hX b) |>.mono hsub).aestronglyMeasurable hEm,
    HasFiniteIntegral.of_bounded (C := w.norm * (2 * r)) ?_⟩
  rw [ae_restrict_iff' hEm]; filter_upwards with y hy; rw [Real.norm_eq_abs]
  exact (TangentCone.abs_inner_le_norm_mul_norm w _).trans (mul_le_mul_of_nonneg_left
    (by rw [norm_tangentLog hX (hsub hy)]; exact dist_closedBall_le_two_mul hb (hED hy))
    (TangentCone.norm_nonneg w))

private lemma dist_lt_of_inner_approx {κ : ℝ} {X : Type*} [MetricSpace X]
    {hX : IsCATKappaSpace κ X} {b : X} {u v : TangentCone κ hX b} {η ε : ℝ}
    (hε : 0 < ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηε : η ≤ ε ^ 2 / (4 * v.norm + 4))
    (hbd : ∀ w : TangentCone κ hX b, |TangentCone.inner w u - TangentCone.inner w v| ≤ η * w.norm) :
    dist u v < ε := by
  have hu_norm : u.norm ≤ v.norm + 1 := by
    have h1 := (abs_le.1 (hbd u)).2; rw [TangentCone.inner_self] at h1
    have hcs := (abs_le.1 (TangentCone.abs_inner_le_norm_mul_norm u v)).2
    have hnu : u.norm ^ 2 ≤ (v.norm + 1) * u.norm := by nlinarith [TangentCone.norm_nonneg u]
    rcases (TangentCone.norm_nonneg u).eq_or_lt with h0 | hpos
    · rw [← h0]; linarith [TangentCone.norm_nonneg v]
    · exact le_of_mul_le_mul_right (by simpa [sq] using hnu) hpos
  have hdsq : dist u v ^ 2 ≤ η * (2 * v.norm + 1) := by
    rw [TangentCone.dist_sq_eq_sub_inner]
    nlinarith [(abs_le.1 (hbd u)).2, (abs_le.1 (hbd v)).1]
  have hden : 0 < 4 * v.norm + 4 := by nlinarith [TangentCone.norm_nonneg v]
  exact (sq_lt_sq₀ dist_nonneg hε.le).1 (calc
    dist u v ^ 2 ≤ η * (2 * v.norm + 1) := hdsq
    _ ≤ (ε ^ 2 / (4 * v.norm + 4)) * (2 * v.norm + 1) :=
        mul_le_mul_of_nonneg_right hηε (by nlinarith [TangentCone.norm_nonneg v])
    _ < (ε ^ 2 / (4 * v.norm + 4)) * (4 * v.norm + 4) :=
        mul_lt_mul_of_pos_left (by linarith [TangentCone.norm_nonneg v])
          (div_pos (sq_pos_of_pos hε) hden)
    _ = ε ^ 2 := div_mul_cancel₀ _ hden.ne')

private noncomputable def finConeSum {κ : ℝ} {X : Type*} [MetricSpace X]
    (hX : IsCATKappaSpace κ X) (b : X) :
    ℕ → (ℕ → ℝ) → (ℕ → TangentCone κ hX b) → TangentCone κ hX b
  | 0, _, _ => 0
  | n + 1, c, z => TangentCone.coneAdd (finConeSum hX b n c z) (TangentCone.smul (c n) (z n))

private lemma inner_finConeSum {κ k : ℝ} {X : Type*} [MetricSpace X]
    (hX : IsCATKappaSpace κ X) (hcbb : IsCBB k X) (b : X) (N : ℕ) {c : ℕ → ℝ}
    (hc : ∀ j < N, 0 ≤ c j) (z : ℕ → TangentCone κ hX b) (w : TangentCone κ hX b) :
    TangentCone.inner w (finConeSum hX b N c z) =
      ∑ j ∈ Finset.range N, c j * TangentCone.inner w (z j) := by
  induction N with
  | zero => simp [finConeSum]
  | succ n ih =>
    rw [finConeSum, TangentCone.inner_coneAdd_right hcbb,
      ih (fun j hj ↦ hc j (Nat.lt_succ_of_lt hj)),
      TangentCone.inner_smul_right (hc n (Nat.lt_succ_self n)), Finset.sum_range_succ]

private lemma norm_finConeSum_le {κ k : ℝ} {X : Type*} [MetricSpace X]
    (hX : IsCATKappaSpace κ X) (hcbb : IsCBB k X) (b : X) (N : ℕ) {c : ℕ → ℝ}
    (hc : ∀ j < N, 0 ≤ c j) (z : ℕ → TangentCone κ hX b) :
    (finConeSum hX b N c z).norm ≤ ∑ j ∈ Finset.range N, c j * (z j).norm := by
  induction N with
  | zero => simp [finConeSum]
  | succ n ih =>
    rw [finConeSum, Finset.sum_range_succ, ← TangentCone.norm_smul (hc n (Nat.lt_succ_self n))]
    exact (TangentCone.norm_coneAdd_le hcbb _ _).trans
      (add_le_add_left (ih fun j hj ↦ hc j (Nat.lt_succ_of_lt hj)) _)

/-- **Separable cone set-integral representation**: for any measurable subset $E$ of a bounded
$\kappa$-domain $\overline{B}(o, r)$ containing $b$, there exists a unique $s_E \in C_b X$
representing $w \mapsto \int_E \langle w, \log_b y \rangle \, d\mu(y)$. -/
theorem existsUnique_coneSetIntegralTangentLog {κ k : ℝ} {X : Type*} [MetricSpace X]
    [SeparableSpace X] (hX : IsCATKappaSpace κ X) (hcbb : IsCBB k X)
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {o b : X} {r : ℝ} (hr : IsKappaDomainRadius κ r) (hb : b ∈ Metric.closedBall o r)
    (μ : Measure X) [IsProbabilityMeasure μ] {E : Set X}
    (hEm : MeasurableSet E) (hED : E ⊆ Metric.closedBall o r) :
    ∃! s : TangentCone κ hX b, ∀ w : TangentCone κ hX b,
      TangentCone.inner w s = ∫ y in E, TangentCone.inner w (tangentLog κ hX b y) ∂μ := by
  refine existsUnique_of_exists_of_unique ?_ fun s₁ s₂ h₁ h₂ ↦
    TangentCone.eq_of_forall_inner_eq fun w ↦ (h₁ w).trans (h₂ w).symm
  rcases E.eq_empty_or_nonempty with rfl | hEne
  · exact ⟨0, fun w ↦ by simp⟩
  have hr0 : 0 ≤ r := hr.1
  have hsubU : E ⊆ {y : X | edist b y < catKappaDiameter κ} := fun y hy ↦
    edist_lt_catKappaDiameter_of_closedBall hr hb (hED hy)
  have hcontU := continuousOn_tangentLog hX b
  have instSepE : SeparableSpace ↥E := (IsSeparable.of_separableSpace E).separableSpace
  have instNonemptyE : Nonempty ↥E := hEne.to_subtype
  obtain ⟨dseq, hdseq⟩ := TopologicalSpace.exists_dense_seq ↥E
  let z : ℕ → TangentCone κ hX b := fun j ↦ tangentLog κ hX b (dseq j).1
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by positivity
  let U : ℕ → ℕ → Set X := fun n j ↦ E ∩ (tangentLog κ hX b) ⁻¹' Metric.ball (z j) (ε n)
  let A : ℕ → ℕ → Set X := fun n ↦ disjointed (U n)
  have hA_meas (n j : ℕ) : MeasurableSet (A n j) := by
    refine MeasurableSet.disjointed (fun k ↦ ?_) j
    have heq : U n k = E ∩ ({y : X | edist b y < catKappaDiameter κ} ∩
        (tangentLog κ hX b) ⁻¹' Metric.ball (z k) (ε n)) :=
      Set.ext fun y ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hsubU h1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [heq]; exact hEm.inter (hcontU.isOpen_inter_preimage
      (isOpen_lt (continuous_const.edist continuous_id) continuous_const)
      Metric.isOpen_ball).measurableSet
  have hA_disj (n : ℕ) : Pairwise (Disjoint on A n) := disjoint_disjointed (U n)
  have hA_sub_U (n j : ℕ) : A n j ⊆ U n j := disjointed_subset (U n) j
  have hA_union (n : ℕ) : (⋃ j : ℕ, A n j) = E := by
    rw [iUnion_disjointed]
    refine subset_antisymm (iUnion_subset fun _ ↦ inter_subset_left) fun y hy ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1
      (((hcontU.mono hsubU).comp_continuous continuous_subtype_val
        fun q ↦ q.2).continuousAt (x := (⟨y, hy⟩ : ↥E)))
      (ε n) (hε_pos n)
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.1 (hdseq ⟨y, hy⟩) δ hδ
    have hdj : dist (dseq j) (⟨y, hy⟩ : ↥E) < δ := by simpa [dist_comm] using hj
    exact mem_iUnion.2 ⟨j, hy, by rw [mem_preimage, Metric.mem_ball, dist_comm]; exact hball hdj⟩
  have hexN (n : ℕ) : ∃ N : ℕ, μ.real (E \ ⋃ j ∈ Finset.range N, A n j) ≤ ε n := by
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 ((ENNReal.tendsto_toReal (measure_ne_top μ E)).comp
      (by rw [← hA_union n]; exact MeasureTheory.tendsto_measure_iUnion_accumulate))
      (ε n) (hε_pos n)
    have hacc : Set.accumulate (A n) M = ⋃ j ∈ Finset.range (M + 1), A n j := by
      ext y; simp [Set.accumulate]
    have hsub : Set.accumulate (A n) M ⊆ E :=
      hacc ▸ iUnion₂_subset fun j _ ↦ (hA_sub_U n j).trans inter_subset_left
    have hmeas : MeasurableSet (Set.accumulate (A n) M) :=
      hacc ▸ Finset.measurableSet_biUnion _ fun j _ ↦ hA_meas n j
    refine ⟨M + 1, ?_⟩
    rw [← hacc, measureReal_def, measure_sdiff hsub hmeas.nullMeasurableSet (measure_ne_top μ _),
      ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top μ E)]
    have hdist := hM M le_rfl; simp only [Function.comp_apply, Real.dist_eq, abs_lt] at hdist
    linarith
  choose N hN using hexN
  let s : ℕ → TangentCone κ hX b := fun n ↦ finConeSum hX b (N n) (fun j ↦ μ.real (A n j)) z
  have hs_norm (n : ℕ) : (s n).norm ≤ 2 * r := by
    have hsum_le : (∑ j ∈ Finset.range (N n), μ.real (A n j)) ≤ 1 := by
      rw [← measureReal_biUnion_finset (s := Finset.range (N n)) (f := A n) (μ := μ)
        (fun j _ k _ hjk ↦ hA_disj n hjk) (fun j _ ↦ hA_meas n j) (fun _ _ ↦ measure_ne_top μ _)]
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    calc (s n).norm ≤ ∑ j ∈ Finset.range (N n), μ.real (A n j) * (z j).norm :=
          norm_finConeSum_le hX hcbb b (N n) (fun j _ ↦ measureReal_nonneg) z
      _ ≤ (∑ j ∈ Finset.range (N n), μ.real (A n j)) * (2 * r) := by
          rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (by rw [norm_tangentLog hX (hsubU (dseq j).2)]
                exact dist_closedBall_le_two_mul hb (hED (dseq j).2)) measureReal_nonneg
      _ ≤ 2 * r := by nlinarith
  have hs_approx (n : ℕ) (w : TangentCone κ hX b) :
      |TangentCone.inner w (s n) - ∫ y in E, TangentCone.inner w (tangentLog κ hX b y) ∂μ| ≤
        (1 + 2 * r) * ε n * w.norm := by
    set F := ⋃ j ∈ Finset.range (N n), A n j
    have hFm : MeasurableSet F := Finset.measurableSet_biUnion _ fun j _ ↦ hA_meas n j
    have hFE : F ⊆ E := iUnion₂_subset fun j _ ↦ (hA_sub_U n j).trans inter_subset_left
    have hintE := integrableOn_inner_tangentLog hX hr hb μ w hEm hED
    have hsplit : ∫ y in E, TangentCone.inner w (tangentLog κ hX b y) ∂μ =
        (∑ j ∈ Finset.range (N n), ∫ y in A n j, TangentCone.inner w (tangentLog κ hX b y) ∂μ) +
          ∫ y in E \ F, TangentCone.inner w (tangentLog κ hX b y) ∂μ := by
      rw [← integral_biUnion_finset (Finset.range (N n)) (fun j _ ↦ hA_meas n j)
          (fun j _ k _ hjk ↦ hA_disj n hjk)
          (fun j _ ↦ hintE.mono_set ((hA_sub_U n j).trans inter_subset_left)),
        ← setIntegral_union disjoint_sdiff_self_right (hEm.diff hFm)
          (hintE.mono_set hFE) (hintE.mono_set sdiff_subset), union_sdiff_cancel hFE]
    have hinner_sn : TangentCone.inner w (s n) =
        ∑ j ∈ Finset.range (N n), ∫ _ in A n j, TangentCone.inner w (z j) ∂μ := by
      rw [inner_finConeSum hX hcbb b (N n) (fun _ _ ↦ measureReal_nonneg) z w]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [setIntegral_const, smul_eq_mul]
    have hdiff_eq : TangentCone.inner w (s n) -
        ∫ y in E, TangentCone.inner w (tangentLog κ hX b y) ∂μ =
        (∑ j ∈ Finset.range (N n), ∫ y in A n j,
          (TangentCone.inner w (z j) - TangentCone.inner w (tangentLog κ hX b y)) ∂μ) -
          ∫ y in E \ F, TangentCone.inner w (tangentLog κ hX b y) ∂μ := by
      rw [hsplit, hinner_sn, ← sub_sub, ← Finset.sum_sub_distrib]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ (integral_sub (integrableOn_const
        (hs := (measure_lt_top μ _).ne)) (hintE.mono_set
        ((hA_sub_U n j).trans inter_subset_left))).symm
    have hsum_bd : |∑ j ∈ Finset.range (N n), ∫ y in A n j,
        (TangentCone.inner w (z j) - TangentCone.inner w (tangentLog κ hX b y)) ∂μ| ≤
        ε n * w.norm := calc
      _ ≤ ∑ j ∈ Finset.range (N n), |∫ y in A n j,
            (TangentCone.inner w (z j) - TangentCone.inner w (tangentLog κ hX b y)) ∂μ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (N n), (w.norm * ε n) * μ.real (A n j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_; rw [← Real.norm_eq_abs]
          refine norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _) fun y hy ↦ ?_
          rw [Real.norm_eq_abs]
          exact (TangentCone.abs_inner_sub_inner_le_norm_mul_dist hcbb w _ _).trans
            (mul_le_mul_of_nonneg_left (by rw [dist_comm]; exact (hA_sub_U n j hy).2.le)
              (TangentCone.norm_nonneg w))
      _ = (w.norm * ε n) * μ.real F := by
          rw [← Finset.mul_sum, ← measureReal_biUnion_finset (s := Finset.range (N n)) (f := A n)
            (μ := μ) (fun j _ k _ hjk ↦ hA_disj n hjk) (fun j _ ↦ hA_meas n j)
            (fun _ _ ↦ measure_ne_top μ _)]
      _ ≤ ε n * w.norm := by
          have hF : μ.real F ≤ 1 := (measureReal_mono (subset_univ F)).trans_eq probReal_univ
          calc (w.norm * ε n) * μ.real F ≤ (w.norm * ε n) * 1 :=
                mul_le_mul_of_nonneg_left hF (mul_nonneg (TangentCone.norm_nonneg w) (hε_pos n).le)
            _ = ε n * w.norm := by ring
    have htail_bd : |∫ y in E \ F, TangentCone.inner w (tangentLog κ hX b y) ∂μ| ≤
        2 * r * ε n * w.norm := by
      rw [← Real.norm_eq_abs]
      refine (norm_setIntegral_le_of_norm_le_const (C := w.norm * (2 * r))
        (measure_lt_top μ _) fun y hy ↦ ?_).trans ?_
      · rw [Real.norm_eq_abs]
        exact (TangentCone.abs_inner_le_norm_mul_norm w _).trans (mul_le_mul_of_nonneg_left
          (by rw [norm_tangentLog hX (hsubU hy.1)]; exact dist_closedBall_le_two_mul hb (hED hy.1))
          (TangentCone.norm_nonneg w))
      · calc w.norm * (2 * r) * μ.real (E \ F)
            ≤ w.norm * (2 * r) * ε n := mul_le_mul_of_nonneg_left (hN n)
              (mul_nonneg (TangentCone.norm_nonneg w) (by positivity))
          _ = 2 * r * ε n * w.norm := by ring
    rw [hdiff_eq]; exact (abs_sub _ _).trans (by linarith)
  have hcauchy : CauchySeq s := Metric.cauchySeq_iff.2 fun δ hδ ↦ by
    have hC_pos : 0 < 4 * r * (1 + 2 * r) + 1 := by positivity
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto ε atTop (𝓝 0))
      (δ ^ 2 / (2 * (4 * r * (1 + 2 * r) + 1))) (by positivity)
    refine ⟨M, fun n hn m hm ↦ (sq_lt_sq₀ dist_nonneg hδ.le).1 ?_⟩
    have hεn := hM n hn; rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)] at hεn
    have hεm := hM m hm; rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos m)] at hεm
    have hdsq : dist (s n) (s m) ^ 2 ≤ (1 + 2 * r) * (ε n + ε m) * ((s n).norm + (s m).norm) := by
      rw [TangentCone.dist_sq_eq_sub_inner]
      linarith [(abs_le.1 (hs_approx n (s n))).2, (abs_le.1 (hs_approx m (s n))).1,
        (abs_le.1 (hs_approx m (s m))).2, (abs_le.1 (hs_approx n (s m))).1]
    have hsum_ε : ε n + ε m < δ ^ 2 / (4 * r * (1 + 2 * r) + 1) := by
      have hhalf : δ ^ 2 / (2 * (4 * r * (1 + 2 * r) + 1)) +
          δ ^ 2 / (2 * (4 * r * (1 + 2 * r) + 1)) = δ ^ 2 / (4 * r * (1 + 2 * r) + 1) := by
        field_simp [hC_pos.ne']; ring
      linarith
    calc dist (s n) (s m) ^ 2 ≤ (1 + 2 * r) * (ε n + ε m) * ((s n).norm + (s m).norm) := hdsq
      _ ≤ (1 + 2 * r) * (ε n + ε m) * (4 * r) :=
          mul_le_mul_of_nonneg_left (by linarith [hs_norm n, hs_norm m]) (by positivity)
      _ ≤ (4 * r * (1 + 2 * r) + 1) * (ε n + ε m) := by nlinarith [hε_pos n, hε_pos m]
      _ < (4 * r * (1 + 2 * r) + 1) * (δ ^ 2 / (4 * r * (1 + 2 * r) + 1)) :=
          mul_lt_mul_of_pos_left hsum_ε hC_pos
      _ = δ ^ 2 := mul_div_cancel₀ _ hC_pos.ne'
  obtain ⟨sE, hsE⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨sE, fun w ↦ tendsto_nhds_unique ((TangentCone.continuous_inner.comp
    (continuous_const.prodMk continuous_id)).tendsto sE |>.comp hsE) ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n ↦ (1 + 2 * r) * ε n * w.norm) (fun _ ↦ norm_nonneg _)
    (fun n ↦ by rw [Real.norm_eq_abs]; exact hs_approx n w) ?_
  simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 + 2 * r)).mul_const w.norm

/-- Canonical cone set integral $s_E \in C_b X$. -/
noncomputable def coneSetIntegralTangentLog {κ k : ℝ} {X : Type*} [MetricSpace X]
    [SeparableSpace X] (hX : IsCATKappaSpace κ X) (hcbb : IsCBB k X)
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {o b : X} {r : ℝ} (hr : IsKappaDomainRadius κ r) (hb : b ∈ Metric.closedBall o r)
    (μ : Measure X) [IsProbabilityMeasure μ] {E : Set X}
    (hEm : MeasurableSet E) (hED : E ⊆ Metric.closedBall o r) : TangentCone κ hX b :=
  (existsUnique_coneSetIntegralTangentLog hX hcbb hr hb μ hEm hED).choose

/-- The cone set integral `coneSetIntegralTangentLog` represents integration against `tangentLog`
for every pairing vector `w : TangentCone κ hX b`. -/
@[simp, grind =]
theorem inner_coneSetIntegralTangentLog {κ k : ℝ} {X : Type*} [MetricSpace X]
    [SeparableSpace X] (hX : IsCATKappaSpace κ X) (hcbb : IsCBB k X)
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {o b : X} {r : ℝ} (hr : IsKappaDomainRadius κ r) (hb : b ∈ Metric.closedBall o r)
    (μ : Measure X) [IsProbabilityMeasure μ] {E : Set X}
    (hEm : MeasurableSet E) (hED : E ⊆ Metric.closedBall o r) (w : TangentCone κ hX b) :
    TangentCone.inner w (coneSetIntegralTangentLog hX hcbb hr hb μ hEm hED) =
      ∫ y in E, TangentCone.inner w (tangentLog κ hX b y) ∂μ :=
  (existsUnique_coneSetIntegralTangentLog hX hcbb hr hb μ hEm hED).choose_spec.1 w

end ConeSetIntegral

/-! ### Part 4: Barycenter First-Order Vanishing and Hilbert Support Splitting -/

section BarycenterSplitting

private lemma integrableOn_dist_sq_closedBall {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {o : X} {r : ℝ}
    (μ : Measure X) [IsFiniteMeasure μ] (x : X) :
    IntegrableOn (fun y ↦ dist x y ^ 2) (Metric.closedBall o r) μ := by
  have hm : MeasurableSet (Metric.closedBall o r) := Metric.isClosed_closedBall.measurableSet
  refine ⟨((continuous_const.dist continuous_id).pow 2).continuousOn.aestronglyMeasurable hm,
    HasFiniteIntegral.of_bounded (C := (dist x o + r) ^ 2) ?_⟩
  rw [ae_restrict_iff' hm]; filter_upwards with y hy
  have htri := dist_triangle x o y; rw [dist_comm o y] at htri
  have hdy : dist x y ≤ dist x o + r := by linarith [Metric.mem_closedBall.1 hy]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq' (by linarith [dist_nonneg (x := x) (y := y)]) hdy

private lemma toReal_frechetPower_two_eq_setIntegral {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {o : X} {r : ℝ}
    (μ : Measure X) [IsProbabilityMeasure μ] (hsupp : μ (Metric.closedBall o r)ᶜ = 0) (x : X) :
    (TauCeti.frechetPower 2 μ x).toReal = ∫ y in Metric.closedBall o r, dist x y ^ 2 ∂μ := by
  have hae : ∀ᵐ y ∂μ, y ∈ Metric.closedBall o r := ae_iff.2 hsupp
  have hint : Integrable (fun y ↦ dist x y ^ 2) μ :=
    (Measure.restrict_eq_self_of_ae_mem hae) ▸ integrableOn_dist_sq_closedBall μ x
  have hlint : TauCeti.frechetPower 2 μ x = ∫⁻ y, ENNReal.ofReal (dist x y ^ 2) ∂μ := by
    rw [TauCeti.frechetPower_def, ENNReal.toReal_ofNat]
    exact lintegral_congr fun y ↦ by
      rw [edist_dist, ENNReal.rpow_ofNat, ENNReal.ofReal_pow dist_nonneg]
  rw [hlint, ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hint.aestronglyMeasurable, Measure.restrict_eq_self_of_ae_mem hae]

private lemma isLocalMin_frechetPower_of_isFrechetBarycenter_two {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {o b : X} {r : ℝ}
    (μ : Measure X) [IsProbabilityMeasure μ] (hsupp : μ (Metric.closedBall o r)ᶜ = 0)
    (hb : TauCeti.IsFrechetBarycenter 2 μ b) :
    IsLocalMin (fun x ↦ (TauCeti.frechetPower 2 μ x).toReal) b := by
  have hm_ae (z : X) : AEMeasurable (fun y ↦ edist z y) μ :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hle := (TauCeti.isFrechetBarycenter_iff_forall_frechetPower_le
    two_ne_zero ENNReal.ofNat_ne_top hm_ae).1 hb
  refine Eventually.of_forall fun x ↦ ENNReal.toReal_mono ?_ (hle.2 x)
  have hbd : ∀ᵐ y ∂μ, edist x y ^ (2 : ℝ) ≤ ENNReal.ofReal ((dist x o + r) ^ 2) :=
    (ae_iff.2 hsupp).mono fun y hy ↦ by
      have htri := dist_triangle x o y; rw [dist_comm o y] at htri
      have hdy : dist x y ≤ dist x o + r := by linarith [Metric.mem_closedBall.1 hy]
      rw [edist_dist, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow dist_nonneg]
      exact ENNReal.ofReal_le_ofReal (sq_le_sq' (by linarith [dist_nonneg (x := x) (y := y)]) hdy)
  rw [TauCeti.frechetPower_def, ENNReal.toReal_ofNat]
  exact ((lintegral_mono_ae hbd).trans_lt (by simp)).ne

private lemma continuous_setIntegral_inner_tangentLog {κ k : ℝ} {X : Type*} [MetricSpace X]
    (hX : IsCATKappaSpace κ X) (hcbb : IsCBB k X) [MeasurableSpace X] [OpensMeasurableSpace X]
    {o b : X} {r : ℝ} (hr : IsKappaDomainRadius κ r) (hbD : b ∈ Metric.closedBall o r)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    Continuous (fun u : TangentCone κ hX b ↦
      ∫ y in Metric.closedBall o r, TangentCone.inner u (tangentLog κ hX b y) ∂μ) := by
  have hr0 : 0 ≤ r := hr.1
  have hmD : MeasurableSet (Metric.closedBall o r) := Metric.isClosed_closedBall.measurableSet
  have hsubD : Metric.closedBall o r ⊆ {y : X | edist b y < catKappaDiameter κ} := fun y hy ↦
    edist_lt_catKappaDiameter_of_closedBall hr hbD hy
  refine continuous_iff_continuousAt.2 fun u₀ ↦ Metric.continuousAt_iff.2 fun ε hε ↦
    ⟨ε / (2 * r + 1), by positivity, fun u (hu : dist u u₀ < ε / (2 * r + 1)) ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (integrableOn_inner_tangentLog hX hr hbD μ u hmD Subset.rfl)
    (integrableOn_inner_tangentLog hX hr hbD μ u₀ hmD Subset.rfl), ← Real.norm_eq_abs]
  have hbd : ‖∫ y in Metric.closedBall o r, (TangentCone.inner u (tangentLog κ hX b y) -
      TangentCone.inner u₀ (tangentLog κ hX b y)) ∂μ‖ ≤
      (dist u u₀ * (2 * r)) * μ.real (Metric.closedBall o r) := by
    refine norm_setIntegral_le_of_norm_le_const (C := dist u u₀ * (2 * r))
      (measure_lt_top μ _) fun y hy ↦ ?_
    rw [Real.norm_eq_abs, TangentCone.inner_comm u, TangentCone.inner_comm u₀]
    refine (TangentCone.abs_inner_sub_inner_le_norm_mul_dist hcbb _ u u₀).trans ?_
    calc (tangentLog κ hX b y).norm * dist u u₀
        ≤ (2 * r) * dist u u₀ := mul_le_mul_of_nonneg_right
            (by rw [norm_tangentLog hX (hsubD hy)]; exact dist_closedBall_le_two_mul hbD hy)
            dist_nonneg
      _ = dist u u₀ * (2 * r) := mul_comm _ _
  have hprob : μ.real (Metric.closedBall o r) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hmul_bd : (dist u u₀ * (2 * r)) * μ.real (Metric.closedBall o r) ≤
      dist u u₀ * (2 * r + 1) := by
    have hdu : 0 ≤ dist u u₀ := dist_nonneg
    nlinarith [mul_le_mul_of_nonneg_left hprob (mul_nonneg hdu (by linarith : 0 ≤ 2 * r))]
  have hden : (0 : ℝ) < 2 * r + 1 := by linarith
  have hε_lt : dist u u₀ * (2 * r + 1) < ε :=
    (mul_lt_mul_of_pos_right hu hden).trans_eq (div_mul_cancel₀ ε hden.ne')
  linarith [hbd, hmul_bd, hε_lt]

private lemma setIntegral_inner_tangentLog_nonpos_of_isLocalMin {κ k : ℝ} {X : Type*}
    [MetricSpace X] (hX : IsCATKappaSpace κ X) (hcbb : IsCBB k X)
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {o b : X} {r : ℝ} (hr : IsKappaDomainRadius κ r) (hbD : b ∈ Metric.closedBall o r)
    (μ : Measure X) [IsProbabilityMeasure μ] (hsupp : μ (Metric.closedBall o r)ᶜ = 0)
    (hmin : IsLocalMin (fun x ↦ (TauCeti.frechetPower 2 μ x).toReal) b)
    (w : TangentCone κ hX b) :
    ∫ y in Metric.closedBall o r, TangentCone.inner w (tangentLog κ hX b y) ∂μ ≤ 0 := by
  have hr0 : 0 ≤ r := hr.1
  have hmD : MeasurableSet (Metric.closedBall o r) := Metric.isClosed_closedBall.measurableSet
  have hsubD : Metric.closedBall o r ⊆ {y : X | edist b y < catKappaDiameter κ} := fun y hy ↦
    edist_lt_catKappaDiameter_of_closedBall hr hbD hy
  refine TangentCone.induction_on w
    (isClosed_le (continuous_setIntegral_inner_tangentLog hX hcbb hr hbD μ) continuous_const)
    fun a ↦ ?_
  cases a with
  | vertex => simp [TangentCone.ofPre_vertex]
  | ray d r₀ hr₀ =>
    refine Quotient.inductionOn d fun γ₀ ↦ ?_
    set t₀ : ℝ := min γ₀.len (1 / (Real.sqrt |κ| + 1))
    have ht₀_pos : 0 < t₀ := lt_min γ₀.len_pos (by positivity)
    have ht₀_le : t₀ ≤ γ₀.len := min_le_left _ _
    have ht₀_diam : edist b (γ₀ t₀) < catKappaDiameter κ := by
      have hbd : dist b (γ₀ t₀) ≤ 1 / (Real.sqrt |κ| + 1) :=
        (γ₀.dist_zero_apply ⟨ht₀_pos.le, ht₀_le⟩).trans_le (min_le_right _ _)
      rw [edist_dist]
      rcases le_or_gt κ 0 with hκ | hκ
      · rw [catKappaDiameter_of_nonpos hκ]; exact ENNReal.ofReal_lt_top
      · rw [catKappaDiameter_of_pos hκ]
        refine (ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos (Real.sqrt_pos.2 hκ))).2 ?_
        have hsr := Real.sqrt_pos.2 hκ
        have hlt1 : 1 / (Real.sqrt |κ| + 1) < 1 / Real.sqrt κ := by
          simp only [abs_of_pos hκ]; exact one_div_lt_one_div_of_lt hsr (by linarith)
        exact hbd.trans_lt (hlt1.trans (div_lt_div_of_pos_right (by linarith [Real.two_le_pi]) hsr))
    set z : X := γ₀ t₀
    have hdz : dist b z = t₀ := γ₀.dist_zero_apply ⟨ht₀_pos.le, ht₀_le⟩
    have hzb : z ≠ b := fun heq ↦ by rw [heq, dist_self] at hdz; linarith
    let σ : ℝ → X := fun t ↦ γ₀ (t * t₀)
    have hσ : TauCeti.IsGeodesicSegment σ b z :=
      { source := by simp [σ], target := by simp [σ, z]
        dist_eq := fun s hs t ht ↦ by
          dsimp only [σ]
          rw [γ₀.dist_apply ⟨mul_nonneg hs.1 ht₀_pos.le,
              (mul_le_of_le_one_left ht₀_pos.le hs.2).trans ht₀_le⟩
            ⟨mul_nonneg ht.1 ht₀_pos.le, (mul_le_of_le_one_left ht₀_pos.le ht.2).trans ht₀_le⟩,
            hdz, ← sub_mul, abs_mul, abs_of_pos ht₀_pos] }
    have hofPre : TangentCone.ofPre (.ray (⟦γ₀⟧ : CATKappaSpaceOfDirections κ hX b) r₀ hr₀) =
        TangentCone.smul (r₀ / t₀) (tangentLog κ hX b z) := by
      let γu := UnitGeodesicGerm.ofIsGeodesicSegment hzb hσ
      have hgerm : CATKappaSpaceOfDirections.mk hX γ₀ = CATKappaSpaceOfDirections.mk hX γu := by
        rw [CATKappaSpaceOfDirections.mk_eq_mk_iff]
        refine alexandrovAngle_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
        filter_upwards [Filter.prod_mem_prod (Ioc_mem_nhdsGT ht₀_pos) (Ioc_mem_nhdsGT ht₀_pos)]
          with q ⟨hs, ht⟩
        have hgq (u : ℝ) : γu u = γ₀ u := by
          simp [γu, UnitGeodesicGerm.ofIsGeodesicSegment_apply, σ, hdz,
            div_mul_cancel₀ _ ht₀_pos.ne']
        have hds : dist b (γ₀ q.1) = q.1 := γ₀.dist_zero_apply ⟨hs.1.le, hs.2.trans ht₀_le⟩
        have hdt : dist b (γ₀ q.2) = q.2 := γ₀.dist_zero_apply ⟨ht.1.le, ht.2.trans ht₀_le⟩
        symm; rw [hgq q.2, γ₀.apply_zero, comparisonAngle_eq_zero_iff
          (fun h0 ↦ hs.1.ne' (by simpa [h0] using hds.symm))
          (fun h0 ↦ ht.1.ne' (by simpa [h0] using hdt.symm)), hds, hdt,
          γ₀.dist_apply ⟨hs.1.le, hs.2.trans ht₀_le⟩ ⟨ht.1.le, ht.2.trans ht₀_le⟩]
      change TangentCone.ofPre (.ray (CATKappaSpaceOfDirections.mk hX γ₀) r₀ hr₀) = _
      rw [hgerm, ← TangentCone.mk_of_pos hX _ hr₀, tangentLog_eq_mk hX hzb ht₀_diam hσ,
        TangentCone.smul_mk hX _ (div_nonneg hr₀.le ht₀_pos.le) dist_nonneg, hdz,
        div_mul_cancel₀ _ ht₀_pos.ne']
    rw [hofPre]
    have hlogz : ∫ y in Metric.closedBall o r,
        TangentCone.inner (tangentLog κ hX b z) (tangentLog κ hX b y) ∂μ ≤ 0 := by
      let f : ℝ → X → ℝ := fun t y ↦ (dist (σ t) y ^ 2 - dist b y ^ 2) / (2 * t)
      have h_le_Icc : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] 0 := le_inf nhdsWithin_le_nhds
        (le_principal_iff.2 (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self))
      have hσ_lim : Tendsto σ (𝓝[>] 0) (𝓝 b) := by
        simpa [hσ.source] using (hσ.continuousOn 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left h_le_Icc
      have ht_lim (y : X) (hy : y ∈ Metric.closedBall o r) :
          Tendsto (fun t ↦ f t y) (𝓝[>] 0)
            (𝓝 (-TangentCone.inner (tangentLog κ hX b z) (tangentLog κ hX b y))) := by
        by_cases hyb : y = b
        · rw [hyb]; simp only [f, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, sub_zero, tangentLog_self, TangentCone.inner_zero_right, neg_zero]
          refine (show Tendsto (fun t : ℝ ↦ t * t₀ ^ 2 / 2) (𝓝[>] 0) (𝓝 0) by
            simpa using (((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
              nhdsWithin_le_nhds).mul_const (t₀ ^ 2)).div_const 2).congr' ?_
          filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
          rw [dist_comm (σ t) b, hσ.dist_source_apply ⟨ht.1.le, ht.2⟩, hdz]; field_simp [ht.1.ne']
        · have hlim := (tendsto_dist_sub_div_of_isGeodesicSegment hX hzb hyb ht₀_diam (hsubD hy)
            hσ).mul (by simpa [two_mul, add_div] using ((hσ_lim.dist (tendsto_const_nhds
              (x := y))).add (tendsto_const_nhds (x := dist b y))).div_const 2)
          rw [div_mul_cancel₀ _ (dist_pos.2 (Ne.symm hyb)).ne'] at hlim
          refine hlim.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          dsimp only [f]; field_simp [ht.ne']; ring
      have hmeas (t : ℝ) : AEStronglyMeasurable (f t) (μ.restrict (Metric.closedBall o r)) :=
        ((((continuous_const.dist continuous_id).pow 2).sub
          ((continuous_const.dist continuous_id).pow 2)).div_const
            (2 * t)).continuousOn.aestronglyMeasurable hmD
      have hdom : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ y ∂μ.restrict (Metric.closedBall o r),
          ‖f t y‖ ≤ t₀ * (2 * r + t₀ / 2) := by
        filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
        rw [ae_restrict_iff' hmD]; filter_upwards with y hy
        have hσb : dist (σ t) b = t * t₀ := by
          rw [dist_comm, hσ.dist_source_apply ⟨ht.1.le, ht.2⟩, hdz]
        have hdiff : |dist (σ t) y - dist b y| ≤ t * t₀ := hσb ▸ abs_dist_sub_le (σ t) b y
        have hsum2 : dist (σ t) y + dist b y ≤ 4 * r + t₀ := by
          have := dist_triangle (σ t) b y; have := dist_closedBall_le_two_mul hbD hy
          nlinarith [ht.2, ht₀_pos]
        rw [Real.norm_eq_abs]; dsimp only [f]
        have ht2 : 0 < 2 * t := mul_pos two_pos ht.1
        rw [abs_div, abs_of_pos ht2, div_le_iff₀ ht2,
          show dist (σ t) y ^ 2 - dist b y ^ 2 =
            (dist (σ t) y - dist b y) * (dist (σ t) y + dist b y) by ring, abs_mul,
          abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
        exact (mul_le_mul hdiff hsum2 (add_nonneg dist_nonneg dist_nonneg)
          (mul_nonneg ht.1.le ht₀_pos.le)).trans_eq (by ring)
      have htend_int : Tendsto (fun t ↦ ∫ y in Metric.closedBall o r, f t y ∂μ) (𝓝[>] 0)
          (𝓝 (∫ y in Metric.closedBall o r,
            -TangentCone.inner (tangentLog κ hX b z) (tangentLog κ hX b y) ∂μ)) :=
        tendsto_integral_filter_of_dominated_convergence (fun _ ↦ t₀ * (2 * r + t₀ / 2))
          (Eventually.of_forall hmeas) hdom (integrableOn_const (hs := (measure_lt_top μ _).ne))
          ((ae_restrict_iff' hmD).2 (Eventually.of_forall ht_lim))
      have hge0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ ∫ y in Metric.closedBall o r, f t y ∂μ := by
        filter_upwards [hσ_lim.eventually hmin, self_mem_nhdsWithin] with t hmin_t (ht : 0 < t)
        have hpow_le : (TauCeti.frechetPower 2 μ b).toReal ≤
            (TauCeti.frechetPower 2 μ (σ t)).toReal := hmin_t
        rw [toReal_frechetPower_two_eq_setIntegral μ hsupp b,
          toReal_frechetPower_two_eq_setIntegral μ hsupp (σ t)] at hpow_le
        have heq_div : ∫ y in Metric.closedBall o r, f t y ∂μ =
            ((∫ y in Metric.closedBall o r, dist (σ t) y ^ 2 ∂μ) -
              ∫ y in Metric.closedBall o r, dist b y ^ 2 ∂μ) / (2 * t) := by
          simp only [f, div_eq_inv_mul, integral_const_mul,
            integral_sub (integrableOn_dist_sq_closedBall μ (σ t))
              (integrableOn_dist_sq_closedBall μ b)]
        rw [heq_div]; exact div_nonneg (sub_nonneg.2 hpow_le) (mul_pos two_pos ht).le
      have hneg_ge := ge_of_tendsto htend_int hge0
      rwa [integral_neg, Left.nonneg_neg_iff] at hneg_ge
    simpa only [TangentCone.inner_smul_left (div_nonneg hr₀.le ht₀_pos.le),
      integral_const_mul] using
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg hr₀.le ht₀_pos.le) hlogz

/-- **First-order vanishing for local Fréchet minimizers**: for any local minimizer $b \in D$ of
$x \mapsto F_2(\mu, x)$ with $\mu(D^{\mathrm{c}}) = 0$,
$\int_D \langle u, \log_b y \rangle \, d\mu(y) = 0$ for every $u \in C_b X$. -/
theorem setIntegral_inner_tangentLog_eq_zero_of_isLocalMin {κ k : ℝ} {X : Type*} [MetricSpace X]
    [SeparableSpace X] (hX : IsCATKappaSpace κ X) (hcbb : IsCBB k X)
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {o b : X} {r : ℝ} (hr : IsKappaDomainRadius κ r) (hbD : b ∈ Metric.closedBall o r)
    (μ : Measure X) [IsProbabilityMeasure μ] (hsupp : μ (Metric.closedBall o r)ᶜ = 0)
    (hmin : IsLocalMin (fun x ↦ (TauCeti.frechetPower 2 μ x).toReal) b)
    (u : TangentCone κ hX b) :
    ∫ y in Metric.closedBall o r, TangentCone.inner u (tangentLog κ hX b y) ∂μ = 0 := by
  let sD := coneSetIntegralTangentLog hX hcbb hr hbD μ
    Metric.isClosed_closedBall.measurableSet Subset.rfl
  have hsD_nonpos : sD.norm ^ 2 ≤ 0 := by
    rw [← TangentCone.inner_self sD, inner_coneSetIntegralTangentLog hX hcbb hr hbD μ
      Metric.isClosed_closedBall.measurableSet Subset.rfl sD]
    exact setIntegral_inner_tangentLog_nonpos_of_isLocalMin hX hcbb hr hbD μ hsupp hmin sD
  have hsD_zero : sD = 0 := TangentCone.norm_eq_zero_iff.1
    (sq_eq_zero_iff.1 (le_antisymm hsD_nonpos (sq_nonneg _)))
  have hu := inner_coneSetIntegralTangentLog hX hcbb hr hbD μ
    Metric.isClosed_closedBall.measurableSet Subset.rfl u
  change TangentCone.inner u sD = _ at hu
  rw [← hu, hsD_zero, TangentCone.inner_zero_right]

/-- **First-order vanishing at a quadratic Fréchet barycenter** (set-integral form over $D$). -/
theorem setIntegral_inner_tangentLog_eq_zero_of_isFrechetBarycenter_two {κ k : ℝ} {X : Type*}
    [MetricSpace X] [SeparableSpace X] (hX : IsCATKappaSpace κ X) (hcbb : IsCBB k X)
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {o b : X} {r : ℝ} (hr : IsKappaDomainRadius κ r) (hbD : b ∈ Metric.closedBall o r)
    (μ : Measure X) [IsProbabilityMeasure μ] (hsupp : μ (Metric.closedBall o r)ᶜ = 0)
    (hb : TauCeti.IsFrechetBarycenter 2 μ b) (u : TangentCone κ hX b) :
    ∫ y in Metric.closedBall o r, TangentCone.inner u (tangentLog κ hX b y) ∂μ = 0 :=
  setIntegral_inner_tangentLog_eq_zero_of_isLocalMin hX hcbb hr hbD μ hsupp
    (isLocalMin_frechetPower_of_isFrechetBarycenter_two μ hsupp hb) u

/-- **Global first-order vanishing** at a quadratic Fréchet barycenter $b \in \overline{B}(o, r)$.
-/
theorem integral_inner_tangentLog_eq_zero_of_isFrechetBarycenter_two {κ k : ℝ} {X : Type*}
    [MetricSpace X] [SeparableSpace X] (hX : IsCATKappaSpace κ X) (hcbb : IsCBB k X)
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {o b : X} {r : ℝ} (hr : IsKappaDomainRadius κ r) (hbD : b ∈ Metric.closedBall o r)
    (μ : Measure X) [IsProbabilityMeasure μ] (hsupp : μ (Metric.closedBall o r)ᶜ = 0)
    (hb : TauCeti.IsFrechetBarycenter 2 μ b) (u : TangentCone κ hX b) :
    ∫ y, TangentCone.inner u (tangentLog κ hX b y) ∂μ = 0 := by
  rw [integral_eq_setIntegral (ae_iff.2 hsupp)]
  exact setIntegral_inner_tangentLog_eq_zero_of_isFrechetBarycenter_two hX hcbb hr hbD μ hsupp hb u

/-- **Support reversibility for local Fréchet minimizers** (Ohta Lemma 4.6 / Yokota Theorem 45):
for any $y_0 \in \mathrm{supp}\,\mu$, $\log_b y_0 \in L_b \subseteq C_b X$. -/
theorem isReversible_tangentLog_of_mem_support_of_isLocalMin {κ k : ℝ} {X : Type*} [MetricSpace X]
    [SeparableSpace X] (hX : IsCATKappaSpace κ X) (hcbb : IsCBB k X)
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {o b : X} {r : ℝ} (hr : IsKappaDomainRadius κ r) (hbD : b ∈ Metric.closedBall o r)
    (μ : Measure X) [IsProbabilityMeasure μ] (hsupp : μ (Metric.closedBall o r)ᶜ = 0)
    (hmin : IsLocalMin (fun x ↦ (TauCeti.frechetPower 2 μ x).toReal) b)
    {y₀ : X} (hy₀ : y₀ ∈ μ.support) :
    TangentCone.IsReversible (tangentLog κ hX b y₀) := by
  have hmD : MeasurableSet (Metric.closedBall o r) := Metric.isClosed_closedBall.measurableSet
  have hy₀D : y₀ ∈ Metric.closedBall o r :=
    Measure.support_subset_of_isClosed Metric.isClosed_closedBall hsupp hy₀
  have hsubD : Metric.closedBall o r ⊆ {y : X | edist b y < catKappaDiameter κ} := fun y hy ↦
    edist_lt_catKappaDiameter_of_closedBall hr hbD hy
  let B : ℕ → Set X := fun n ↦ Metric.closedBall o r ∩ Metric.ball y₀ (1 / ((n : ℝ) + 1))
  have hB_meas (n : ℕ) : MeasurableSet (B n) := hmD.inter Metric.isOpen_ball.measurableSet
  have hB_sub (n : ℕ) : B n ⊆ Metric.closedBall o r := inter_subset_left
  have hB_pos (n : ℕ) : 0 < μ.real (B n) := by
    have hball_pos : 0 < μ (Metric.ball y₀ (1 / ((n : ℝ) + 1))) :=
      (Measure.mem_support_iff_forall y₀).1 hy₀ _
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
    have hsplit := measure_inter_add_sdiff (μ := μ) (Metric.ball y₀ (1 / ((n : ℝ) + 1))) hmD
    have hnull : μ (Metric.ball y₀ (1 / ((n : ℝ) + 1)) \ Metric.closedBall o r) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) hsupp
    rw [inter_comm, hnull, add_zero] at hsplit
    exact ENNReal.toReal_pos (hsplit.symm ▸ hball_pos).ne' (measure_ne_top μ _)
  let u : ℕ → TangentCone κ hX b := fun n ↦ TangentCone.smul (μ.real (B n))⁻¹
    (coneSetIntegralTangentLog hX hcbb hr hbD μ (hB_meas n) (hB_sub n))
  have hu_rev (n : ℕ) : TangentCone.IsReversible (u n) := by
    refine ⟨TangentCone.smul (μ.real (B n))⁻¹
      (coneSetIntegralTangentLog hX hcbb hr hbD μ (hmD.diff (hB_meas n)) sdiff_subset),
      fun w ↦ ?_⟩
    have hm_inv : 0 ≤ (μ.real (B n))⁻¹ := inv_nonneg.2 measureReal_nonneg
    have hint_D := integrableOn_inner_tangentLog hX hr hbD μ w hmD Subset.rfl
    rw [TangentCone.inner_smul_right hm_inv, TangentCone.inner_smul_right hm_inv, ← mul_add,
      inner_coneSetIntegralTangentLog hX hcbb hr hbD μ (hB_meas n) (hB_sub n) w,
      inner_coneSetIntegralTangentLog hX hcbb hr hbD μ (hmD.diff (hB_meas n)) sdiff_subset w,
      ← setIntegral_union disjoint_sdiff_self_right (hmD.diff (hB_meas n))
        (hint_D.mono_set (hB_sub n)) (hint_D.mono_set sdiff_subset), union_sdiff_cancel (hB_sub n),
      setIntegral_inner_tangentLog_eq_zero_of_isLocalMin hX hcbb hr hbD μ hsupp hmin w, mul_zero]
  have hu_lim : Tendsto u atTop (𝓝 (tangentLog κ hX b y₀)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    set η : ℝ := min (ε ^ 2 / (4 * (tangentLog κ hX b y₀).norm + 4)) 1
    have hη_pos : 0 < η := lt_min (div_pos (sq_pos_of_pos hε)
      (by nlinarith [TangentCone.norm_nonneg (tangentLog κ hX b y₀)])) one_pos
    obtain ⟨δ, hδ, hball_log⟩ := Metric.continuousWithinAt_iff.1
      (continuousOn_tangentLog hX b y₀ (hsubD hy₀D)) η hη_pos
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ dist_lt_of_inner_approx hε hη_pos.le (min_le_right _ _)
      (min_le_left _ _) fun w ↦ ?_⟩
    have hm_pos := hB_pos n
    have hε_small : 1 / ((n : ℝ) + 1) < δ := (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN
    have hconst : TangentCone.inner w (tangentLog κ hX b y₀) =
        (μ.real (B n))⁻¹ * ∫ _ in B n, TangentCone.inner w (tangentLog κ hX b y₀) ∂μ := by
      rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
    rw [TangentCone.inner_smul_right (inv_nonneg.2 hm_pos.le),
      inner_coneSetIntegralTangentLog hX hcbb hr hbD μ (hB_meas n) (hB_sub n) w, hconst,
      ← mul_sub, ← integral_sub ((integrableOn_inner_tangentLog hX hr hbD μ w hmD
        Subset.rfl).mono_set (hB_sub n)) (integrableOn_const (hs := (measure_lt_top μ _).ne)),
      abs_mul, abs_of_pos (inv_pos.2 hm_pos)]
    have hnorm_int : ‖∫ y in B n, (TangentCone.inner w (tangentLog κ hX b y) -
        TangentCone.inner w (tangentLog κ hX b y₀)) ∂μ‖ ≤ (w.norm * η) * μ.real (B n) := by
      refine norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _) fun y hy ↦ ?_
      rw [Real.norm_eq_abs]
      exact (TangentCone.abs_inner_sub_inner_le_norm_mul_dist hcbb w _ _).trans
        (mul_le_mul_of_nonneg_left
          (hball_log (hsubD hy.1) (by simpa [dist_comm] using hy.2.trans hε_small)).le
          (TangentCone.norm_nonneg w))
    rw [Real.norm_eq_abs] at hnorm_int
    exact (mul_le_mul_of_nonneg_left hnorm_int (inv_pos.2 hm_pos).le).trans_eq
      (by field_simp [hm_pos.ne'])
  exact (TangentCone.isClosed_setOf_isReversible hX b).mem_of_tendsto hu_lim
    (Eventually.of_forall hu_rev)

/-- **Support reversibility at a quadratic Fréchet barycenter**: every point in $\mathrm{supp}\,\mu$
maps under $\log_b$ into the reversible Hilbert subcone $L_b \subseteq C_b X$. -/
theorem isReversible_tangentLog_of_mem_support_of_isFrechetBarycenter_two {κ k : ℝ} {X : Type*}
    [MetricSpace X] [SeparableSpace X] (hX : IsCATKappaSpace κ X) (hcbb : IsCBB k X)
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {o b : X} {r : ℝ} (hr : IsKappaDomainRadius κ r) (hbD : b ∈ Metric.closedBall o r)
    (μ : Measure X) [IsProbabilityMeasure μ] (hsupp : μ (Metric.closedBall o r)ᶜ = 0)
    (hb : TauCeti.IsFrechetBarycenter 2 μ b) {y₀ : X} (hy₀ : y₀ ∈ μ.support) :
    TangentCone.IsReversible (tangentLog κ hX b y₀) :=
  isReversible_tangentLog_of_mem_support_of_isLocalMin hX hcbb hr hbD μ hsupp
    (isLocalMin_frechetPower_of_isFrechetBarycenter_two μ hsupp hb) hy₀

private lemma continuousOn_toReversibleSubcone_support {κ k : ℝ} {X : Type*} [MetricSpace X]
    [SeparableSpace X] (hX : IsCATKappaSpace κ X) (hcbb : IsCBB k X)
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {o b : X} {r : ℝ} (hr : IsKappaDomainRadius κ r) (hbD : b ∈ Metric.closedBall o r)
    (μ : Measure X) [IsProbabilityMeasure μ] (hsupp : μ (Metric.closedBall o r)ᶜ = 0)
    (hmin : IsLocalMin (fun x ↦ (TauCeti.frechetPower 2 μ x).toReal) b) :
    ContinuousOn (fun y ↦ TangentCone.toReversibleSubcone hcbb (tangentLog κ hX b y))
      μ.support := by
  have hsupp_sub := Measure.support_subset_of_isClosed Metric.isClosed_closedBall hsupp
  have hsubU : Metric.closedBall o r ⊆ {y : X | edist b y < catKappaDiameter κ} := fun y hy ↦
    edist_lt_catKappaDiameter_of_closedBall hr hbD hy
  exact (TangentCone.ReversibleSubcone.isometry_val (hX := hX) (hcbb := hcbb)
    (b := b)).isEmbedding.continuousOn_iff.2 (((continuousOn_tangentLog hX b).mono
      (hsupp_sub.trans hsubU)).congr fun y hy ↦ TangentCone.val_toReversibleSubcone_of_isReversible
        (isReversible_tangentLog_of_mem_support_of_isLocalMin hX hcbb hr hbD μ hsupp hmin hy))

private lemma integrable_toReversibleSubcone_tangentLog {κ k : ℝ} {X : Type*} [MetricSpace X]
    [SeparableSpace X] (hX : IsCATKappaSpace κ X) (hcbb : IsCBB k X)
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {o b : X} {r : ℝ} (hr : IsKappaDomainRadius κ r) (hbD : b ∈ Metric.closedBall o r)
    (μ : Measure X) [IsProbabilityMeasure μ] (hsupp : μ (Metric.closedBall o r)ᶜ = 0)
    (hmin : IsLocalMin (fun x ↦ (TauCeti.frechetPower 2 μ x).toReal) b) :
    Integrable (fun y ↦ TangentCone.toReversibleSubcone hcbb (tangentLog κ hX b y)) μ := by
  have hsupp_sub := Measure.support_subset_of_isClosed Metric.isClosed_closedBall hsupp
  have hm_supp : MeasurableSet μ.support := Measure.isClosed_support.measurableSet
  have hae_supp : ∀ᵐ y ∂μ, y ∈ μ.support := ae_iff.2 Measure.measure_compl_support
  rw [← Measure.restrict_eq_self_of_ae_mem hae_supp]
  refine ⟨(continuousOn_toReversibleSubcone_support hX hcbb hr hbD μ hsupp
      hmin).aestronglyMeasurable hm_supp, HasFiniteIntegral.of_bounded (C := 2 * r) ?_⟩
  rw [ae_restrict_iff' hm_supp]; filter_upwards with y hy
  calc ‖TangentCone.toReversibleSubcone hcbb (tangentLog κ hX b y)‖
      ≤ (tangentLog κ hX b y).norm := TangentCone.norm_toReversibleSubcone_le _
    _ = dist b y :=
        norm_tangentLog hX (edist_lt_catKappaDiameter_of_closedBall hr hbD (hsupp_sub hy))
    _ ≤ 2 * r := dist_closedBall_le_two_mul hbD (hsupp_sub hy)

/-- **Hilbert Bochner integral vanishing** (Ohta Theorem 4.11 / Yokota Theorem 45): at a
quadratic Fréchet barycenter $b \in \overline{B}(o, r)$, the retracted logarithmic field
$y \mapsto \iota_b(\log_b y)$ has vanishing Bochner integral in `ReversibleSubcone hX hcbb b`. -/
theorem integral_toReversibleSubcone_tangentLog_eq_zero_of_isFrechetBarycenter_two {κ k : ℝ}
    {X : Type*} [MetricSpace X] [SeparableSpace X] (hX : IsCATKappaSpace κ X) (hcbb : IsCBB k X)
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {o b : X} {r : ℝ} (hr : IsKappaDomainRadius κ r) (hbD : b ∈ Metric.closedBall o r)
    (μ : Measure X) [IsProbabilityMeasure μ] (hsupp : μ (Metric.closedBall o r)ᶜ = 0)
    (hb : TauCeti.IsFrechetBarycenter 2 μ b) :
    ∫ y, TangentCone.toReversibleSubcone hcbb (tangentLog κ hX b y) ∂μ = 0 := by
  have hmin := isLocalMin_frechetPower_of_isFrechetBarycenter_two μ hsupp hb
  refine integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _
    (integrable_toReversibleSubcone_tangentLog hX hcbb hr hbD μ hsupp hmin) fun z ↦ ?_
  have hcongr : ∀ᵐ y ∂μ, ⟪z, TangentCone.toReversibleSubcone hcbb (tangentLog κ hX b y)⟫_ℝ =
      TangentCone.inner z.val (tangentLog κ hX b y) :=
    (ae_iff.2 Measure.measure_compl_support).mono fun y hy ↦ by
      rw [TangentCone.ReversibleSubcone.inner_eq,
        TangentCone.val_toReversibleSubcone_of_isReversible
        (isReversible_tangentLog_of_mem_support_of_isLocalMin hX hcbb hr hbD μ hsupp hmin hy)]
  rw [integral_congr_ae hcongr,
    integral_inner_tangentLog_eq_zero_of_isFrechetBarycenter_two hX hcbb hr hbD μ hsupp hb z.val]

/-- **Global $\mathrm{CAT}(0)$ specialization**: when $\kappa = 0$, $b \in \overline{B}(o, r)$ holds
automatically by geodesic convexity, yielding support reversibility and vanishing integral. -/
theorem isReversible_and_integral_eq_zero_of_isCATZeroSpace {k : ℝ} {X : Type*} [MetricSpace X]
    [SeparableSpace X] (hX : IsCATKappaSpace 0 X) (hcbb : IsCBB k X)
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {o b : X} {r : ℝ} (hr : 0 ≤ r) (μ : Measure X) [IsProbabilityMeasure μ]
    (hsupp : μ (Metric.closedBall o r)ᶜ = 0) (hb : TauCeti.IsFrechetBarycenter 2 μ b) :
    (∀ y₀ ∈ μ.support, TangentCone.IsReversible (tangentLog 0 hX b y₀)) ∧
      ∫ y, TangentCone.toReversibleSubcone hcbb (tangentLog 0 hX b y) ∂μ = 0 := by
  have hcat0 : TauCeti.IsCATZeroSpace X := (isCATKappaSpace_zero_iff.1 hX).2
  have hcomp : CompleteSpace X := (isCATKappaSpace_zero_iff.1 hX).1
  have hr_rad : IsKappaDomainRadius 0 r := isKappaDomainRadius_of_nonpos le_rfl hr
  have hbD : b ∈ Metric.closedBall o r := mem_of_isFrechetBarycenter_two_of_isGeodesicallyConvex
    Metric.isClosed_closedBall (hX.isGeodesicallyConvex_closedBall o hr_rad) hsupp hb
  exact ⟨fun y₀ hy₀ ↦ isReversible_tangentLog_of_mem_support_of_isFrechetBarycenter_two
      hX hcbb hr_rad hbD μ hsupp hb hy₀,
    integral_toReversibleSubcone_tangentLog_eq_zero_of_isFrechetBarycenter_two
      hX hcbb hr_rad hbD μ hsupp hb⟩

private lemma zero_mem_convexHull_of_integral_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {X : Type*} [TopologicalSpace X]
    [HereditarilyLindelofSpace X] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (ι : X → H) (hint : Integrable ι μ) (hzero : ∫ y, ι y ∂μ = 0)
    (hcomp : IsCompact (ι '' μ.support)) :
    (0 : H) ∈ convexHull ℝ (ι '' μ.support) := by
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hcomp.convexHull.exists_isMinOn
    (((Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)).image ι).convexHull (𝕜 := ℝ))
    continuous_norm.continuousOn
  have hp₀_inner (v : H) (hv : v ∈ convexHull ℝ (ι '' μ.support)) : ‖p₀‖ ^ 2 ≤ ⟪p₀, v⟫_ℝ := by
    have hpoly : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ 2 * (⟪p₀, v⟫_ℝ - ‖p₀‖ ^ 2) + t * ‖v - p₀‖ ^ 2 :=
      fun t ht ↦ by
        have hconv : Convex ℝ (convexHull ℝ (ι '' μ.support)) :=
          convex_convexHull ℝ (ι '' μ.support)
        have h1 := pow_le_pow_left₀ (norm_nonneg _)
          (hp₀_min (hconv hp₀_mem hv (sub_nonneg.2 ht.2.le) ht.1.le (by ring))) 2
        have hid : (1 - t) • p₀ + t • v = p₀ + t • (v - p₀) := by module
        rw [hid, norm_add_sq_real, real_inner_smul_right, inner_sub_right,
          real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, mul_pow] at h1
        exact nonneg_of_mul_nonneg_right (by linarith) ht.1
    by_contra! hlt
    set δ := ‖p₀‖ ^ 2 - ⟪p₀, v⟫_ℝ; set t := min (1 / 2) (δ / (‖v - p₀‖ ^ 2 + 1))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos (sub_pos.2 hlt) (by positivity))
    have hmul : t * ‖v - p₀‖ ^ 2 ≤ δ := (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (sq_nonneg _)).trans <| (mul_le_mul_of_nonneg_left (by linarith)
        (div_nonneg (sub_pos.2 hlt).le (by positivity))).trans_eq
          (div_mul_cancel₀ _ (by positivity))
    linarith [hpoly t ⟨ht0, (min_le_left _ _).trans_lt (by norm_num)⟩]
  have hle_int := integral_mono_ae (integrable_const (‖p₀‖ ^ 2))
    (by simpa only [innerSL_apply_apply] using (innerSL ℝ p₀).integrable_comp hint)
    ((ae_iff.2 Measure.measure_compl_support).mono fun y hy ↦
      hp₀_inner (ι y) (subset_convexHull ℝ (ι '' μ.support) ⟨y, hy, rfl⟩))
  rw [integral_const, probReal_univ, one_smul, integral_inner hint p₀, hzero,
    inner_zero_right] at hle_int
  exact (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hle_int (sq_nonneg _)))) ▸ hp₀_mem

/-- **Finite-dimensional Carathéodory support splitting**: when $(X, d)$ is geodesic of finite
Hausdorff dimension $\dim_{\mathrm{H}}(X) < \infty$, $0 \in L_b$ is a convex combination of
at most $m + 1$ points $\iota_b(\log_b y_i)$ with $y_i \in \mathrm{supp}\,\mu$, where
$m = \dim_{\mathbb{R}} L_b \le \dim_{\mathrm{H}}(X)$. -/
theorem exists_convex_combination_support_tangentLog_eq_zero_of_dimH_lt_top {κ k : ℝ} {X : Type*}
    [MetricSpace X] [TauCeti.IsGeodesicSpace X] (hX : IsCATKappaSpace κ X) (hcbb : IsCBB k X)
    (hdim : dimH (Set.univ : Set X) < ⊤) [MeasurableSpace X] [OpensMeasurableSpace X]
    {o b : X} {r : ℝ} (hr : IsKappaDomainRadius κ r) (hbD : b ∈ Metric.closedBall o r)
    (μ : Measure X) [IsProbabilityMeasure μ] (hsupp : μ (Metric.closedBall o r)ᶜ = 0)
    (hb : TauCeti.IsFrechetBarycenter 2 μ b) :
    let m := Module.finrank ℝ (TangentCone.ReversibleSubcone hX hcbb b)
    (m : ℝ≥0∞) ≤ dimH (Set.univ : Set X) ∧
      ∃ (y : Fin (m + 1) → X) (w : Fin (m + 1) → ℝ),
        (∀ i, y i ∈ μ.support) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
        (∑ i, w i • TangentCone.toReversibleSubcone hcbb (tangentLog κ hX b (y i)) = 0) ∧
        (∀ u : TangentCone κ hX b,
          ∑ i, w i * TangentCone.inner u (tangentLog κ hX b (y i)) = 0) := by
  intro m
  have hcomp : CompleteSpace X := hX.1
  have instProp : ProperSpace X := properSpace_of_isCBB_of_dimH_lt_top hcbb hdim
  have instSep : SeparableSpace X := separableSpace_of_isCBB_of_dimH_lt_top hcbb hdim
  have instFD : FiniteDimensional ℝ (TangentCone.ReversibleSubcone hX hcbb b) :=
    TangentCone.finiteDimensional_reversibleSubcone_of_dimH_lt_top hX hcbb hdim b
  refine ⟨TangentCone.finrank_reversibleSubcone_le_dimH hX hcbb hdim b, ?_⟩
  have hsupp_comp : IsCompact μ.support := (isCompact_closedBall o r).of_isClosed_subset
    Measure.isClosed_support (Measure.support_subset_of_isClosed Metric.isClosed_closedBall hsupp)
  have hmin := isLocalMin_frechetPower_of_isFrechetBarycenter_two μ hsupp hb
  let ι : X → TangentCone.ReversibleSubcone hX hcbb b :=
    fun y ↦ TangentCone.toReversibleSubcone hcbb (tangentLog κ hX b y)
  have h0_mem := zero_mem_convexHull_of_integral_eq_zero ι
    (integrable_toReversibleSubcone_tangentLog hX hcbb hr hbD μ hsupp hmin)
    (integral_toReversibleSubcone_tangentLog_eq_zero_of_isFrechetBarycenter_two
      hX hcbb hr hbD μ hsupp hb)
    (hsupp_comp.image_of_continuousOn
      (continuousOn_toReversibleSubcone_support hX hcbb hr hbD μ hsupp hmin))
  obtain ⟨ι0, _, z0, w0, hz0_S, hz0_ind, hw0_pos, hw0_sum, hsum0⟩ :=
    eq_pos_convex_span_of_mem_convexHull h0_mem
  obtain ⟨i₀⟩ : Nonempty ι0 := by by_contra hne; simp [not_nonempty_iff.1 hne] at hw0_sum
  have hcard : Fintype.card ι0 ≤ Fintype.card (Fin (m + 1)) := by
    rw [Fintype.card_fin]
    have hle_fin : Module.finrank ℝ (vectorSpan ℝ (Set.range z0)) ≤ m :=
      Submodule.finrank_le (vectorSpan ℝ (Set.range z0))
    exact hz0_ind.card_le_finrank_succ.trans (Nat.add_le_add_right hle_fin 1)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hz0_ex (i : ι0) : ∃ y ∈ μ.support, ι y = z0 i := hz0_S (mem_range_self i)
  choose y_pre hy_supp hy_eq using hz0_ex
  let y : Fin (m + 1) → X := Function.extend g y_pre (fun _ ↦ y_pre i₀)
  let w : Fin (m + 1) → ℝ := Function.extend g w0 0
  have hy_mem (j : Fin (m + 1)) : y j ∈ μ.support := by
    dsimp only [y]; by_cases hj : ∃ i, g i = j
    · obtain ⟨i, rfl⟩ := hj; rw [g.injective.extend_apply]; exact hy_supp i
    · rw [Function.extend_apply' _ _ _ hj]; exact hy_supp i₀
  have hw_nn (j : Fin (m + 1)) : 0 ≤ w j := by
    dsimp only [w]; by_cases hj : ∃ i, g i = j
    · obtain ⟨i, rfl⟩ := hj; rw [g.injective.extend_apply]; exact (hw0_pos i).le
    · simp [Function.extend_apply' _ _ _ hj]
  have hw_sum : ∑ j, w j = 1 :=
    (Fintype.sum_of_injective g g.injective w0 w
      (fun j hj ↦ Function.extend_apply' w0 (0 : Fin (m + 1) → ℝ) j hj)
      fun i ↦ (g.injective.extend_apply w0 0 i).symm).symm.trans hw0_sum
  have hι_sum : ∑ j, w j • ι (y j) = 0 := by
    have heq_sum := Fintype.sum_of_injective g g.injective (fun i ↦ w0 i • z0 i)
      (fun j ↦ w j • ι (y j)) (fun j hj ↦ by
        dsimp only [w]; rw [Function.extend_apply' _ _ _ hj, Pi.zero_apply, zero_smul])
      fun i ↦ by dsimp only [w, y]; rw [g.injective.extend_apply, g.injective.extend_apply, hy_eq i]
    rw [← heq_sum, hsum0]
  refine ⟨y, w, hy_mem, hw_nn, hw_sum, hι_sum, fun u ↦ ?_⟩
  have hpair (j : Fin (m + 1)) :
      TangentCone.inner u (tangentLog κ hX b (y j)) = TangentCone.inner u (ι (y j)).val := by
    rw [TangentCone.val_toReversibleSubcone_of_isReversible
      (isReversible_tangentLog_of_mem_support_of_isLocalMin hX hcbb hr hbD μ hsupp hmin
        (hy_mem j))]
  simp_rw [hpair]
  have hind (s : Finset (Fin (m + 1))) (hs : ∀ j ∈ s, 0 ≤ w j) :
      ∑ j ∈ s, w j * TangentCone.inner u (ι (y j)).val =
        TangentCone.inner u (∑ j ∈ s, w j • ι (y j)).val := by
    classical induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      have hwj := hs j (Finset.mem_insert_self j s)
      rw [Finset.sum_insert hj, Finset.sum_insert hj, TangentCone.ReversibleSubcone.val_add,
        TangentCone.inner_coneAdd_right hcbb, ← ih (fun a ha ↦ hs a (Finset.mem_insert_of_mem ha)),
        TangentCone.ReversibleSubcone.val_smul_of_nonneg hwj, TangentCone.inner_smul_right hwj,
        add_comm]
  rw [hind Finset.univ (fun j _ ↦ hw_nn j), hι_sum, TangentCone.ReversibleSubcone.val_zero,
    TangentCone.inner_zero_right]

end BarycenterSplitting

/-! ### Part 5: Base Case on $\mathbb{R}$ and Metric Tripod Sharpness -/

section Witnesses

private lemma isFrechetBarycenter_of_frechetPower_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) (b : X) (c : ℝ)
    (hfin0 : TauCeti.frechetPower 2 μ b = ENNReal.ofReal c)
    (hle : ∀ x : X, TauCeti.frechetPower 2 μ b ≤ TauCeti.frechetPower 2 μ x) :
    TauCeti.IsFrechetBarycenter 2 μ b := by
  have hm_ae (z : X) : AEMeasurable (fun y ↦ edist z y) μ :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  refine (TauCeti.isFrechetBarycenter_iff_forall_frechetPower_le
    two_ne_zero ENNReal.ofNat_ne_top hm_ae).2 ⟨fun htop ↦ ?_, hle⟩
  have hsq : TauCeti.frechetPower 2 μ b = TauCeti.frechetRadius 2 μ b ^ 2 := by
    simpa [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] using
      (TauCeti.frechetRadius_rpow_eq_frechetPower two_ne_zero ENNReal.ofNat_ne_top (hm_ae b)).symm
  have htop2 : (⊤ : ℝ≥0∞) ^ 2 = ⊤ := by simp
  rw [hfin0, htop, htop2] at hsq; exact ENNReal.ofReal_ne_top hsq

/-- Base-case witness on $\mathbb{R}$ ($\mathrm{CAT}(\kappa)$ and $\mathrm{CBB}(0)$ with
$\dim_{\mathrm{H}}(\mathbb{R}) = 1$): at $r = \frac{1}{2}(\sqrt{|\kappa|} + 1)^{-1}$,
$\mu = \frac{1}{2}\delta_r + \frac{1}{2}\delta_{-r}$ has barycenter $0$, antipodal reversible
support vectors, $\dim_{\mathbb{R}} L_0 \le 1$, and vanishing Hilbert Bochner integral. -/
theorem barycenterSplitting_twoPoint_real_witness (κ : ℝ) :
    let h := isCATKappaSpace_real κ
    let hcbb : IsCBB 0 ℝ :=
      (isAlexandrovSpace_iff.1
        (isAlexandrovSpaceOfDim_iff.1 (isAlexandrovSpaceOfDim_real_of_nonpos le_rfl)).1).2.2.2
    let r : ℝ := 1 / (2 * (Real.sqrt |κ| + 1))
    let μ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac r + (1 / 2 : ℝ≥0∞) • Measure.dirac (-r)
    ∃ (_ : IsProbabilityMeasure μ),
      IsKappaDomainRadius κ r ∧ TauCeti.IsFrechetBarycenter 2 μ (0 : ℝ) ∧
      TangentCone.IsReversible (tangentLog κ h (0 : ℝ) r) ∧
      TangentCone.coneAdd (tangentLog κ h (0 : ℝ) r) (tangentLog κ h (0 : ℝ) (-r)) = 0 ∧
      (Module.finrank ℝ (TangentCone.ReversibleSubcone h hcbb (0 : ℝ)) : ℝ≥0∞) ≤ 1 ∧
      ∫ y, TangentCone.toReversibleSubcone hcbb (tangentLog κ h (0 : ℝ) y) ∂μ = 0 := by
  intro h hcbb r μ
  have instProb : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]; exact ENNReal.add_halves 1⟩
  have hr_pos : 0 < r := by positivity
  have hr_rad : IsKappaDomainRadius κ r := ⟨hr_pos.le, fun hκ ↦ by
    have hsr := Real.sqrt_pos.2 hκ
    have hr_lt : r < 1 / (2 * Real.sqrt κ) := by
      dsimp only [r]; rw [abs_of_pos hκ]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    exact hr_lt.trans (div_lt_div_of_pos_right (by linarith [Real.two_le_pi]) (by positivity))⟩
  have hsupp : μ (Metric.closedBall (0 : ℝ) r)ᶜ = 0 := by
    simp [μ, Metric.isClosed_closedBall.measurableSet.compl, Metric.mem_closedBall,
      abs_of_pos hr_pos]
  have hpow (x : ℝ) : TauCeti.frechetPower 2 μ x = ENNReal.ofReal (x ^ 2 + r ^ 2) := by
    have hm : Measurable (fun z : ℝ ↦ edist x z ^ (2 : ℝ)) :=
      ((continuous_const.edist continuous_id).measurable).pow_const (2 : ℝ)
    rw [TauCeti.frechetPower_def, ENNReal.toReal_ofNat]; dsimp only [μ]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hm, lintegral_dirac' _ hm]
    simp only [smul_eq_mul, edist_dist, Real.dist_eq, ENNReal.rpow_ofNat,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [hhalf, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hb0 : TauCeti.IsFrechetBarycenter 2 μ (0 : ℝ) :=
    isFrechetBarycenter_of_frechetPower_le μ 0 (0 ^ 2 + r ^ 2) (hpow 0) fun z ↦ by
      rw [hpow 0, hpow z]; exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg z])
  have hmem_supp : r ∈ μ.support := (Measure.mem_support_iff_forall r).2 fun U hU ↦ by
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hU
    have hpos : (1 / 2 : ℝ≥0∞) ≤ μ (Metric.ball r δ) := by
      simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
        Set.indicator_of_mem (Metric.mem_ball_self hδ), Pi.one_apply, smul_eq_mul, mul_one]
      exact le_self_add
    exact (lt_of_lt_of_le (by norm_num) hpos).trans_le (measure_mono hsub)
  have hbD : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) r := Metric.mem_closedBall_self hr_pos.le
  have hrev := isReversible_tangentLog_of_mem_support_of_isFrechetBarycenter_two h hcbb hr_rad hbD
    μ hsupp hb0 hmem_supp
  have hadd0 :
      TangentCone.coneAdd (tangentLog κ h (0 : ℝ) r) (tangentLog κ h (0 : ℝ) (-r)) = 0 := by
    have hd1 : dist (0 : ℝ) r = r := by rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hr_pos]
    have hd2 : dist (0 : ℝ) (-r) = r := by rw [Real.dist_eq, zero_sub, neg_neg, abs_of_pos hr_pos]
    have hdr_pos : edist (0 : ℝ) r < catKappaDiameter κ := by
      rw [edist_dist, hd1]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hr_rad.two_mul_lt_catKappaDiameter
    have hdr_neg : edist (0 : ℝ) (-r) < catKappaDiameter κ := by
      rw [edist_dist, hd2]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hr_rad.two_mul_lt_catKappaDiameter
    let γ₁ : ℝ → ℝ := fun t ↦ t * r; let γ₂ : ℝ → ℝ := fun t ↦ t * (-r)
    have hγ₁ : TauCeti.IsGeodesicSegment γ₁ 0 r :=
      { source := zero_mul r, target := one_mul r, dist_eq := fun s _ t _ ↦ by
          rw [hd1, Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos hr_pos] }
    have hγ₂ : TauCeti.IsGeodesicSegment γ₂ 0 (-r) :=
      { source := zero_mul (-r), target := one_mul (-r), dist_eq := fun s _ t _ ↦ by
          rw [hd2, Real.dist_eq, ← sub_mul, abs_mul, abs_neg, abs_of_pos hr_pos] }
    have hang : alexandrovAngle (UnitGeodesicGerm.ofIsGeodesicSegment hr_pos.ne' hγ₁)
        (UnitGeodesicGerm.ofIsGeodesicSegment (neg_ne_zero.2 hr_pos.ne') hγ₂) = Real.pi := by
      refine alexandrovAngle_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
      filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with
        q ⟨(hs : 0 < q.1), (ht : 0 < q.2)⟩
      symm
      simp only [UnitGeodesicGerm.ofIsGeodesicSegment_apply, γ₁, γ₂, hd1, hd2,
        div_mul_cancel₀ _ hr_pos.ne']
      rw [show (q.2 / r) * (-r) = -q.2 by field_simp [hr_pos.ne'],
        comparisonAngle_eq_pi_iff hs.ne' (neg_ne_zero.2 ht.ne'), Real.dist_eq, Real.dist_eq,
        Real.dist_eq, sub_neg_eq_add, sub_zero, zero_sub, neg_neg, abs_of_pos hs, abs_of_pos ht,
        abs_of_pos (add_pos hs ht)]
    have hinner : TangentCone.inner (tangentLog κ h (0 : ℝ) r)
        (tangentLog κ h (0 : ℝ) (-r)) = -(r ^ 2) := by
      rw [inner_tangentLog h hr_pos.ne' (neg_ne_zero.2 hr_pos.ne') hdr_pos hdr_neg hγ₁ hγ₂,
        hd1, hd2, hang, Real.cos_pi]; ring
    exact TangentCone.norm_eq_zero_iff.1 (sq_eq_zero_iff.1 (by
      rw [TangentCone.norm_coneAdd_sq hcbb, norm_tangentLog h hdr_pos, norm_tangentLog h hdr_neg,
        hd1, hd2, hinner]; ring))
  have hfinrank :
      (Module.finrank ℝ (TangentCone.ReversibleSubcone h hcbb (0 : ℝ)) : ℝ≥0∞) ≤ 1 :=
    (TangentCone.finrank_reversibleSubcone_le_dimH h hcbb
      (by rw [Real.dimH_univ]; exact ENNReal.one_lt_top) (0 : ℝ)).trans_eq Real.dimH_univ
  exact ⟨instProb, hr_rad, hb0, hrev, hadd0, hfinrank,
    integral_toReversibleSubcone_tangentLog_eq_zero_of_isFrechetBarycenter_two
      h hcbb hr_rad hbD μ hsupp hb0⟩

/-- Three discrete tripod directions $\{0, 1, 2\}$ with pairwise distance $4 > \pi$. -/
@[ext]
structure TripodPoles where
  /-- Index in `Fin 3` identifying the pole. -/
  val : Fin 3
  deriving DecidableEq

namespace TripodPoles

instance instFintype : Fintype TripodPoles :=
  Fintype.ofEquiv (Fin 3) ⟨TripodPoles.mk, TripodPoles.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

instance instNonempty : Nonempty TripodPoles := ⟨⟨0⟩⟩

instance instMetricSpace : MetricSpace TripodPoles where
  dist a b := if a = b then 0 else 4
  dist_self a := by simp
  dist_comm a b := by by_cases hab : a = b <;> simp [hab, eq_comm]
  dist_triangle a b c := by
    by_cases hac : a = c
    · subst hac; simp; split_ifs <;> norm_num
    · by_cases hab : a = b
      · subst hab; simp [hac]
      · by_cases hbc : b = c
        · subst hbc; simp [hab]
        · simp [hac, hab, hbc]
  eq_of_dist_eq_zero {a b} h := by by_contra hab; simp [hab] at h

instance instSecondCountableTopology : SecondCountableTopology TripodPoles :=
  UniformSpace.secondCountable_of_separable TripodPoles

instance instCompleteSpace : CompleteSpace TripodPoles := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu 1 one_pos
  refine ⟨u N, Metric.tendsto_atTop.2 fun ε hε ↦ ⟨N, fun n hn ↦ ?_⟩⟩
  have hlt := hN n hn N le_rfl
  have heq : u n = u N := by
    by_contra hne; change (if u n = u N then (0 : ℝ) else 4) < 1 at hlt
    rw [ite_eq_right hne] at hlt; linarith
  simpa [heq]

/-- `Metric.TripodPoles` is a $\mathrm{CAT}(1)$ metric space. -/
theorem isCATKappaSpace_one : IsCATKappaSpace 1 TripodPoles := by
  have hlt_diam : ∀ a b : TripodPoles, edist a b < catKappaDiameter 1 → a = b := fun a b hab ↦ by
    by_contra hne
    rw [edist_dist, catKappaDiameter_of_pos one_pos, Real.sqrt_one, div_one] at hab
    change ENNReal.ofReal (if a = b then (0 : ℝ) else 4) < ENNReal.ofReal Real.pi at hab
    rw [ite_eq_right hne] at hab
    linarith [(ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).1 hab, Real.pi_lt_four]
  refine ⟨inferInstance, fun a b hab ↦ ?_, fun p x y γ σ hxp hyp hγ hσ hperim s hs t ht ↦ ?_⟩
  · obtain rfl := hlt_diam a b hab; exact ⟨fun _ ↦ a, TauCeti.isGeodesicSegment_const a⟩
  · exfalso
    rw [catKappaDiameter_of_pos one_pos, Real.sqrt_one, div_one, edist_dist, edist_dist,
      edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two] at hperim
    have hsum := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hperim
    have hdpx : dist p x = 4 := by
      change (if p = x then (0 : ℝ) else 4) = 4; exact ite_eq_right (Ne.symm hxp)
    have hdpy : dist p y = 4 := by
      change (if p = y then (0 : ℝ) else 4) = 4; exact ite_eq_right (Ne.symm hyp)
    linarith [Real.pi_lt_four, dist_nonneg (x := x) (y := y)]

end TripodPoles

private lemma frechetPower_two_tripod_eq (p : Fin 3 → MetricCone TripodPoles)
    (x : MetricCone TripodPoles) :
    TauCeti.frechetPower 2
        ((1 / 3 : ℝ≥0∞) • Measure.dirac (p 0) + (1 / 3 : ℝ≥0∞) • Measure.dirac (p 1) +
          (1 / 3 : ℝ≥0∞) • Measure.dirac (p 2)) x =
      ENNReal.ofReal ((1 / 3 : ℝ) * (dist x (p 0) ^ 2 + dist x (p 1) ^ 2 + dist x (p 2) ^ 2)) := by
  have hm_meas : Measurable (fun z : MetricCone TripodPoles ↦ edist x z ^ (2 : ℝ)) :=
    ((continuous_const.edist continuous_id).measurable).pow_const (2 : ℝ)
  rw [TauCeti.frechetPower_def, ENNReal.toReal_ofNat, lintegral_add_measure, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hm_meas, lintegral_dirac' _ hm_meas, lintegral_dirac' _ hm_meas]
  simp only [smul_eq_mul, edist_dist, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow dist_nonneg]
  have hthird : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [hthird, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- **Metric tripod sharpness counterexample**: on $T = \mathrm{MetricCone}(\mathrm{TripodPoles})$,
uniform measure on the three unit rays has barycenter `vertex`, yet $T$ fails `IsCBB k` for all
$k$, $C_{\mathrm{vertex}} T$ fails `IsCBB 0`, first-order vanishing fails ($-\frac{1}{3} < 0$),
and $\log_o(\mathrm{supp}\,\mu) \cup \{0\}$ embeds into no real inner product space. -/
theorem not_isCBB_and_barycenter_inner_neg_metricCone_tripodPoles :
    let T := MetricCone TripodPoles
    let hT : IsCATKappaSpace 0 T := isCATKappaSpace_zero_iff.2
      ⟨inferInstance, TripodPoles.isCATKappaSpace_one.metricCone_isCATZeroSpace⟩
    let p : Fin 3 → T := fun i ↦ MetricCone.ray ⟨i⟩ 1 one_pos
    let μ : Measure T :=
      (1 / 3 : ℝ≥0∞) • Measure.dirac (p 0) + (1 / 3 : ℝ≥0∞) • Measure.dirac (p 1) +
        (1 / 3 : ℝ≥0∞) • Measure.dirac (p 2)
    ∃ (_ : IsProbabilityMeasure μ), CompleteSpace T ∧ SeparableSpace T ∧
      TauCeti.IsFrechetBarycenter 2 μ (.vertex : T) ∧ (∀ k : ℝ, ¬ IsCBB k T) ∧
      ¬ IsCBB 0 (TangentCone 0 hT (.vertex : T)) ∧
      (∫ y in Metric.closedBall (.vertex : T) 1,
        TangentCone.inner (tangentLog 0 hT (.vertex : T) (p 0))
          (tangentLog 0 hT (.vertex : T) y) ∂μ = -(1 / 3 : ℝ)) ∧
      (¬ ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
          (Φ : TangentCone 0 hT (.vertex : T) → E),
        ∀ u v, u ∈ ({0} ∪ range (fun i : Fin 3 ↦ tangentLog 0 hT (.vertex : T) (p i))) →
          v ∈ ({0} ∪ range (fun i : Fin 3 ↦ tangentLog 0 hT (.vertex : T) (p i))) →
          dist (Φ u) (Φ v) = dist u v) := by
  intro T hT p μ
  have instProb : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    have h3 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
    rw [add_assoc, ← two_mul, show (1 / 3 : ℝ≥0∞) + 2 * (1 / 3 : ℝ≥0∞) =
      (3 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ by simp [one_div]; ring,
      ENNReal.mul_inv_cancel h3 ENNReal.ofNat_ne_top]⟩
  have hpi_poles : ∀ i j : Fin 3, i ≠ j → Real.pi ≤ dist (⟨i⟩ : TripodPoles) ⟨j⟩ :=
    fun i j hij ↦ by
      have hne : (⟨i⟩ : TripodPoles) ≠ ⟨j⟩ := fun h ↦ hij (congrArg TripodPoles.val h)
      change Real.pi ≤ if (⟨i⟩ : TripodPoles) = ⟨j⟩ then (0 : ℝ) else 4
      rw [ite_eq_right hne]; exact Real.pi_lt_four.le
  have hp_dist : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = 2 := fun i j hij ↦ by
    dsimp only [p]; rw [dist_ray_ray_eq_add_of_pi_le_dist (hpi_poles i j hij) one_pos one_pos]
    norm_num
  have hp_vertex (i : Fin 3) : dist (p i) (.vertex : T) = 1 := by
    dsimp only [p]; rw [MetricCone.dist_ray_vertex]
  have hb_vertex : TauCeti.IsFrechetBarycenter 2 μ (.vertex : T) := by
    have hv_sum : dist (.vertex : T) (p 0) ^ 2 + dist (.vertex : T) (p 1) ^ 2 +
        dist (.vertex : T) (p 2) ^ 2 = 3 := by
      rw [dist_comm _ (p 0), hp_vertex 0, dist_comm _ (p 1), hp_vertex 1, dist_comm _ (p 2),
        hp_vertex 2]; norm_num
    refine isFrechetBarycenter_of_frechetPower_le μ .vertex 1
      (by rw [frechetPower_two_tripod_eq p .vertex, hv_sum]; norm_num) fun x ↦ ?_
    rw [frechetPower_two_tripod_eq p .vertex, frechetPower_two_tripod_eq p x, hv_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (1 / 3 : ℝ) * 3 = 1 by norm_num]
    cases x with
    | vertex => rw [hv_sum]; norm_num
    | ray dir ρ hρ =>
      have hray_ge (i : Fin 3) : dist (MetricCone.ray dir ρ hρ) (p i) =
          if dir = ⟨i⟩ then |ρ - 1| else ρ + 1 := by
        split_ifs with hdir
        · subst hdir; exact MetricCone.dist_ray_same_dir _ ρ 1 hρ one_pos
        · have hpi_d : Real.pi ≤ dist dir ⟨i⟩ := by
            change Real.pi ≤ if dir = ⟨i⟩ then (0 : ℝ) else 4
            rw [ite_eq_right hdir]; exact Real.pi_lt_four.le
          exact dist_ray_ray_eq_add_of_pi_le_dist hpi_d hρ one_pos
      rw [hray_ge 0, hray_ge 1, hray_ge 2]
      have h3 : 3 ≤ (if dir = ⟨0⟩ then |ρ - 1| else ρ + 1) ^ 2 +
          (if dir = ⟨1⟩ then |ρ - 1| else ρ + 1) ^ 2 +
          (if dir = ⟨2⟩ then |ρ - 1| else ρ + 1) ^ 2 := by
        rcases dir with ⟨⟨k, hk⟩⟩; interval_cases k <;> simp [TripodPoles.ext_iff, sq_abs] <;>
          nlinarith [sq_nonneg ρ, hρ]
      linarith
  have hnot_cbb_T : ∀ k : ℝ, ¬ IsCBB k T := fun k hcbb ↦ by
    rcases le_or_gt k 0 with hk | hk
    · rw [isCBB_iff_of_nonpos hk] at hcbb
      have hne : ∀ i : Fin 3, p i ≠ (.vertex : T) := fun i ↦ MetricCone.ray_ne_vertex _ _ _
      have ha (i j : Fin 3) (hij : i ≠ j) :
          comparisonAngleK k (.vertex : T) (p i) (p j) = Real.pi := by
        rw [comparisonAngleK_eq_pi_iff_of_nonpos hk (hne i) (hne j), hp_dist i j hij,
          hp_vertex i, dist_comm (.vertex : T) (p j), hp_vertex j]; norm_num
      have hineq := hcbb (.vertex : T) (p 0) (p 1) (p 2) (hne 0) (hne 1) (hne 2)
      rw [ha 0 1 (by decide), ha 1 2 (by decide), ha 2 0 (by decide)] at hineq
      linarith [Real.pi_pos]
    · set R : ℝ := Real.pi / Real.sqrt k + 1; have hR : 0 < R := by positivity
      have hdist_le :=
        hcbb.dist_le_pi_div_sqrt hk (MetricCone.ray ⟨0⟩ R hR) (MetricCone.ray ⟨1⟩ R hR)
      rw [dist_ray_ray_eq_add_of_pi_le_dist (hpi_poles 0 1 (by decide)) hR hR] at hdist_le
      have hpi_pos : 0 < Real.pi / Real.sqrt k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
      dsimp only [R] at hdist_le; linarith
  let v : Fin 3 → TangentCone 0 hT (.vertex : T) := fun i ↦ tangentLog 0 hT (.vertex : T) (p i)
  have hv_norm (i : Fin 3) : (v i).norm = 1 := by
    rw [norm_tangentLog hT (by rw [catKappaDiameter_zero]; exact edist_lt_top _ _),
      dist_comm, hp_vertex i]
  have hv_inner {i j : Fin 3} (hij : i ≠ j) : TangentCone.inner (v i) (v j) = -1 := by
    have hγ (k : Fin 3) : TauCeti.IsGeodesicSegment (fun t ↦ coneGeodesicRay (⟨k⟩ : TripodPoles) t)
        (.vertex : T) (p k) := by
      simpa only [mul_one] using isGeodesicSegment_coneGeodesicRay (⟨k⟩ : TripodPoles) one_pos
    have hpv (k : Fin 3) : p k ≠ (.vertex : T) := MetricCone.ray_ne_vertex _ _ _
    have hd (k : Fin 3) : dist (.vertex : T) (p k) = 1 := by rw [dist_comm, hp_vertex k]
    have hang : alexandrovAngle (UnitGeodesicGerm.ofIsGeodesicSegment (hpv i) (hγ i))
        (UnitGeodesicGerm.ofIsGeodesicSegment (hpv j) (hγ j)) = Real.pi := by
      refine alexandrovAngle_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
      filter_upwards [Filter.prod_mem_prod (Ioc_mem_nhdsGT one_pos) (Ioc_mem_nhdsGT one_pos)]
        with q ⟨hs, ht⟩
      have h1 (k : Fin 3) {t : ℝ} (ht0 : 0 < t) :
          UnitGeodesicGerm.ofIsGeodesicSegment (hpv k) (hγ k) t = MetricCone.ray ⟨k⟩ t ht0 := by
        simp [UnitGeodesicGerm.ofIsGeodesicSegment_apply, hd k, ht0]
      symm; rw [(UnitGeodesicGerm.ofIsGeodesicSegment (hpv i) (hγ i)).apply_zero,
        comparisonAngle_eq_pi_iff (by rw [h1 i hs.1]; exact MetricCone.ray_ne_vertex _ _ _)
          (by rw [h1 j ht.1]; exact MetricCone.ray_ne_vertex _ _ _),
        h1 i hs.1, h1 j ht.1, dist_ray_ray_eq_add_of_pi_le_dist (hpi_poles i j hij) hs.1 ht.1,
        MetricCone.dist_ray_vertex, MetricCone.dist_vertex_ray]
    rw [inner_tangentLog hT (hpv i) (hpv j) (by rw [catKappaDiameter_zero]; exact edist_lt_top _ _)
        (by rw [catKappaDiameter_zero]; exact edist_lt_top _ _) (hγ i) (hγ j),
      hd i, hd j, hang, Real.cos_pi]; norm_num
  have hv_dist {i j : Fin 3} (hij : i ≠ j) : dist (v i) (v j) = 2 :=
    (sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2)).1 (by
      rw [TangentCone.dist_sq_eq_inner, TangentCone.inner_self, TangentCone.inner_self,
        hv_norm i, hv_norm j, hv_inner hij]; norm_num)
  have hnot_cbb_cone : ¬ IsCBB 0 (TangentCone 0 hT (.vertex : T)) := fun hcbb ↦ by
    rw [isCBB_iff_of_nonpos le_rfl] at hcbb
    have hv_ne (i : Fin 3) : v i ≠ 0 := fun h0 ↦ by
      have hn := hv_norm i; rw [h0, TangentCone.norm_zero] at hn; linarith
    have ha (i j : Fin 3) (hij : i ≠ j) :
        comparisonAngleK 0 (0 : TangentCone 0 hT (.vertex : T)) (v i) (v j) = Real.pi := by
      rw [comparisonAngleK_eq_pi_iff_of_nonpos le_rfl (hv_ne i) (hv_ne j), hv_dist hij,
        dist_comm 0 (v j), ← TangentCone.norm_def, ← TangentCone.norm_def,
        hv_norm i, hv_norm j]; norm_num
    have hineq := hcbb 0 (v 0) (v 1) (v 2) (hv_ne 0) (hv_ne 1) (hv_ne 2)
    rw [ha 0 1 (by decide), ha 1 2 (by decide), ha 2 0 (by decide)] at hineq; linarith [Real.pi_pos]
  have hint_neg : ∫ y in Metric.closedBall (.vertex : T) 1,
      TangentCone.inner (v 0) (tangentLog 0 hT (.vertex : T) y) ∂μ = -(1 / 3 : ℝ) := by
    have hball_ae : ∀ᵐ y ∂μ, y ∈ Metric.closedBall (.vertex : T) 1 := by
      rw [ae_iff, FunLike.coe_add, FunLike.coe_add, Pi.add_apply, Pi.add_apply]
      have hdirac_zero (i : Fin 3) :
          ((1 / 3 : ℝ≥0∞) • Measure.dirac (p i)) (Metric.closedBall (.vertex : T) 1)ᶜ = 0 := by
        rw [smul_apply, Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet.compl,
          Set.indicator_of_notMem (notMem_compl_iff.2 (Metric.mem_closedBall.2
            (hp_vertex i).le)), smul_eq_mul, mul_zero]
      change ((1 / 3 : ℝ≥0∞) • Measure.dirac (p 0)) (Metric.closedBall (.vertex : T) 1)ᶜ +
          ((1 / 3 : ℝ≥0∞) • Measure.dirac (p 1)) (Metric.closedBall (.vertex : T) 1)ᶜ +
          ((1 / 3 : ℝ≥0∞) • Measure.dirac (p 2)) (Metric.closedBall (.vertex : T) 1)ᶜ = 0
      rw [hdirac_zero 0, hdirac_zero 1, hdirac_zero 2, zero_add, zero_add]
    rw [← integral_eq_setIntegral hball_ae]
    have hsmul_int (i : Fin 3) : Integrable (fun y : T ↦
        TangentCone.inner (v 0) (tangentLog 0 hT (.vertex : T) y))
        ((1 / 3 : ℝ≥0∞) • Measure.dirac (p i)) :=
      (integrable_dirac (a := p i) (f := fun y : T ↦
        TangentCone.inner (v 0) (tangentLog 0 hT (.vertex : T) y))
        eNorm_lt_top).smul_measure (by simp)
    dsimp only [μ]
    rw [integral_add_measure ((hsmul_int 0).add_measure (hsmul_int 1)) (hsmul_int 2),
      integral_add_measure (hsmul_int 0) (hsmul_int 1),
      integral_smul_measure, integral_smul_measure, integral_smul_measure]
    have hsm : StronglyMeasurable (fun y : T ↦
        TangentCone.inner (v 0) (tangentLog 0 hT (.vertex : T) y)) :=
      (TangentCone.continuous_inner.comp (continuous_const.prodMk (continuousOn_univ.1
        ((continuousOn_tangentLog hT (.vertex : T)).mono fun y _ ↦ by
          rw [catKappaDiameter_zero]; exact edist_lt_top _ _)))).stronglyMeasurable
    rw [integral_dirac' _ _ hsm, integral_dirac' _ _ hsm, integral_dirac' _ _ hsm]
    have hv00 : TangentCone.inner (v 0) (v 0) = 1 := by
      rw [TangentCone.inner_self, hv_norm 0]; norm_num
    have h13 : (1 / 3 : ℝ≥0∞).toReal = (1 / 3 : ℝ) := by
      rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    simp only [smul_eq_mul, h13]
    change (1 / 3 : ℝ) * TangentCone.inner (v 0) (v 0) +
        (1 / 3 : ℝ) * TangentCone.inner (v 0) (v 1) +
        (1 / 3 : ℝ) * TangentCone.inner (v 0) (v 2) = -(1 / 3 : ℝ)
    rw [hv00, hv_inner (by decide), hv_inner (by decide)]; norm_num
  have hno_embed : ¬ ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (Φ : TangentCone 0 hT (.vertex : T) → E),
      ∀ u v, u ∈ ({0} ∪ range (fun i : Fin 3 ↦ tangentLog 0 hT (.vertex : T) (p i))) →
        v ∈ ({0} ∪ range (fun i : Fin 3 ↦ tangentLog 0 hT (.vertex : T) (p i))) →
        dist (Φ u) (Φ v) = dist u v := by
    rintro ⟨E, _, _, Φ, hΦ⟩
    let u : Fin 3 → E := fun i ↦ Φ (v i) - Φ 0
    have h0_mem : (0 : TangentCone 0 hT (.vertex : T)) ∈ ({0} ∪ range fun i : Fin 3 ↦ v i) :=
      Or.inl rfl
    have hv_mem (i : Fin 3) : v i ∈ ({0} ∪ range fun j : Fin 3 ↦ v j) := Or.inr ⟨i, rfl⟩
    have hu_norm (i : Fin 3) : ‖u i‖ = 1 := by
      rw [← dist_eq_norm, hΦ (v i) 0 (hv_mem i) h0_mem, ← TangentCone.norm_def, hv_norm i]
    have hu_dist {i j : Fin 3} (hij : i ≠ j) : ‖u i - u j‖ = 2 := by
      have hsub : u i - u j = Φ (v i) - Φ (v j) := by dsimp only [u]; abel
      rw [hsub, ← dist_eq_norm, hΦ (v i) (v j) (hv_mem i) (hv_mem j), hv_dist hij]
    have hu_inner {i j : Fin 3} (hij : i ≠ j) : ⟪u i, u j⟫_ℝ = -1 := by
      have hsq := norm_sub_sq_real (u i) (u j); rw [hu_norm i, hu_norm j, hu_dist hij] at hsq
      linarith
    have hsum_sq : ‖u 0 + u 1 + u 2‖ ^ 2 = -3 := by
      calc ‖u 0 + u 1 + u 2‖ ^ 2
          = ‖u 0 + u 1‖ ^ 2 + 2 * ⟪u 0 + u 1, u 2⟫_ℝ + ‖u 2‖ ^ 2 := norm_add_sq_real _ _
        _ = (‖u 0‖ ^ 2 + 2 * ⟪u 0, u 1⟫_ℝ + ‖u 1‖ ^ 2) +
              (2 * (⟪u 0, u 2⟫_ℝ + ⟪u 1, u 2⟫_ℝ) + ‖u 2‖ ^ 2) := by
            rw [norm_add_sq_real, inner_add_left]; ring
        _ = -3 := by
            rw [hu_norm 0, hu_norm 1, hu_norm 2, hu_inner (by decide), hu_inner (by decide),
              hu_inner (by decide)]; norm_num
    linarith [sq_nonneg ‖u 0 + u 1 + u 2‖]
  exact ⟨instProb, inferInstance, inferInstance, hb_vertex, hnot_cbb_T, hnot_cbb_cone, hint_neg,
    hno_embed⟩

end Witnesses

end Metric

end
