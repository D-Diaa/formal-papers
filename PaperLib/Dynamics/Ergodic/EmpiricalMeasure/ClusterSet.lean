module

public import PaperLib.Dynamics.BirkhoffSum.IrregularSet
public import PaperLib.Dynamics.Ergodic.EmpiricalMeasure.Defs

import PaperLib.Dynamics.BirkhoffSum.Basic
import PaperLib.Dynamics.Topological.AlmostWeakSpecification
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Empirical Cluster Sets: Connectedness, Birkhoff Extremes, Borel Complexity, and Residuality

Topological, variational, descriptive, and Baire-generic theory of empirical measure cluster
sets $V_T(x)$ (`PaperLib.Dynamics.empMeasureClusterSet`) for continuous dynamical systems on
compact metric Borel spaces: dynamical invariance and connectedness, Birkhoff integral extremes
and irregular points, Borel measurability, Baire residuality, and `[Nontrivial]` concrete
witnesses.

## Main declarations

* `PaperLib.Dynamics.empMeasureClusterSet_apply`,
  `PaperLib.Dynamics.empMeasureClusterSet_iterate`,
  `PaperLib.Dynamics.preimage_empMeasureClusterSet`,
  `PaperLib.Dynamics.preimage_supEmpiricalTargetSet`,
  `PaperLib.Dynamics.preimage_interEmpiricalTargetSet`,
  `PaperLib.Dynamics.preimage_saturatedSet`.
* `PaperLib.Dynamics.weakStarSeqDist_empMeasureSeq_succ_le`,
  `PaperLib.Dynamics.tendsto_weakStarSeqDist_empMeasureSeq_succ`,
  `PaperLib.Dynamics.isPreconnected_empMeasureClusterSet`,
  `PaperLib.Dynamics.isConnected_empMeasureClusterSet`.
* `PaperLib.Dynamics.abs_birkhoffAverage_le_norm`,
  `PaperLib.Dynamics.liminf_birkhoffAverage_eq_sInf_integral_empMeasureClusterSet`,
  `PaperLib.Dynamics.limsup_birkhoffAverage_eq_sSup_integral_empMeasureClusterSet`,
  `PaperLib.Dynamics.mem_birkhoffIrregularSet_iff_liminf_lt_limsup`,
  `PaperLib.Dynamics.mem_birkhoffIrregularSet_iff_exists_integral_ne_empMeasureClusterSet`,
  `PaperLib.Dynamics.empMeasureClusterSet_eq_singleton_iff_forall_notMem_birkhoffIrregularSet`,
  `PaperLib.Dynamics.iUnion_birkhoffIrregularSet_eq_setOf_nontrivial_empMeasureClusterSet`,
  `PaperLib.Dynamics.iUnion_birkhoffIrregularSet_eq_biUnion_of_dense`,
  `PaperLib.Dynamics.supEmpiricalTargetSet_subset_iUnion_birkhoffIrregularSet_of_nontrivial`.
* `PaperLib.Dynamics.interEmpiricalTargetSet_weakStarBall_eq`,
  `PaperLib.Dynamics.measurableSet_interEmpiricalTargetSet_weakStarBall`,
  `PaperLib.Dynamics.measurableSet_interEmpiricalTargetSet`,
  `PaperLib.Dynamics.measurableSet_supEmpiricalTargetSet`,
  `PaperLib.Dynamics.measurableSet_setOf_empMeasureClusterSet_subset`,
  `PaperLib.Dynamics.measurableSet_saturatedSet`,
  `PaperLib.Dynamics.measurableSet_birkhoffIrregularSet`,
  `PaperLib.Dynamics.measurableSet_iUnion_birkhoffIrregularSet`.
* `PaperLib.Dynamics.residual_interEmpiricalTargetSet_closure`,
  `PaperLib.Dynamics.residual_interEmpiricalTargetSet_closure_of_isOpen`,
  `PaperLib.Dynamics.isGδ_mem_empMeasureClusterSet`,
  `PaperLib.Dynamics.residual_mem_empMeasureClusterSet_of_dense`,
  `PaperLib.Dynamics.residual_supEmpiricalTargetSet_closure`,
  `PaperLib.Dynamics.residual_supEmpiricalTargetSet_closure_of_isOpen`,
  `PaperLib.Dynamics.isCompact_denseEmpiricalMeasures`,
  `PaperLib.Dynamics.isGδ_supEmpiricalTargetSet`,
  `PaperLib.Dynamics.residual_supEmpiricalTargetSet_denseEmpiricalMeasures`.
-/

public section

open Filter MeasureTheory Set Topology Dynamics
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace PaperLib.Dynamics

private lemma tendsto_div_nat_add (c k : ℝ) :
    Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + k)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [div_eq_mul_inv] using hinv.const_mul c

/-! ### 1. Dynamical Invariance and Connectedness of Empirical Cluster Sets -/

section Invariance

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [MeasurableSingletonClass X]

omit [OpensMeasurableSpace X] in
private lemma tendsto_integral_empMeasureSeq_apply_sub (T : X → X) (x : X) (g : X →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦
        (∫ y, g y ∂(empMeasureSeq T (T x) n : Measure X)) -
          ∫ y, g y ∂(empMeasureSeq T x n : Measure X))
      atTop (𝓝 0) := by
  have hdiff : ∀ n : ℕ,
      (∫ y, g y ∂(empMeasureSeq T (T x) n : Measure X)) -
        ∫ y, g y ∂(empMeasureSeq T x n : Measure X) =
      ((n : ℝ) + 1)⁻¹ * (g (T^[n + 1] x) - g x) := fun n ↦ by
    rw [integral_empMeasureSeq_eq_birkhoffAverage, integral_empMeasureSeq_eq_birkhoffAverage,
      birkhoffAverage_apply_sub_birkhoffAverage, smul_eq_mul]; push_cast; rfl
  simp_rw [hdiff]
  refine squeeze_zero_norm (fun n ↦ ?_) ((tendsto_div_nat_add (‖g‖ + ‖g‖) 1).congr fun n ↦ by
    rw [div_eq_mul_inv, mul_comm])
  have hnn : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
  rw [norm_mul, Real.norm_of_nonneg hnn, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _))) hnn

/-- Shifting the starting point one step forward along an orbit preserves `empMeasureClusterSet`. -/
@[simp]
theorem empMeasureClusterSet_apply (T : X → X) (x : X) :
    empMeasureClusterSet T (T x) = empMeasureClusterSet T x := by
  refine Subset.antisymm (fun μ hμ ↦ ?_) (fun μ hμ ↦ ?_) <;>
  · rw [mem_empMeasureClusterSet_iff, mapClusterPt_iff_ultrafilter] at hμ ⊢
    rcases hμ with ⟨U, hUl, hUtend⟩
    refine ⟨U, hUl, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g ↦ ?_⟩
    have hsub := (tendsto_integral_empMeasureSeq_apply_sub T x g).mono_left hUl
    first
    | simpa only [sub_zero, sub_sub_cancel] using
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hUtend g).sub hsub
    | simpa only [zero_add, sub_add_cancel] using
        hsub.add (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hUtend g)

/-- Shifting the starting point by any forward iterate `T^[k]` preserves `empMeasureClusterSet`. -/
@[simp]
theorem empMeasureClusterSet_iterate (T : X → X) (k : ℕ) (x : X) :
    empMeasureClusterSet T (T^[k] x) = empMeasureClusterSet T x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', empMeasureClusterSet_apply, ih]

/-- For every probability measure `μ`, `{x | μ ∈ empMeasureClusterSet T x}` is strictly
`T`-invariant. -/
theorem preimage_empMeasureClusterSet (T : X → X) (μ : ProbabilityMeasure X) :
    T ⁻¹' {x : X | μ ∈ empMeasureClusterSet T x} = {x : X | μ ∈ empMeasureClusterSet T x} := by
  ext x; simp only [mem_preimage, mem_ofPred_eq, empMeasureClusterSet_apply]

/-- `supEmpiricalTargetSet T K` is strictly `T`-invariant. -/
@[simp]
theorem preimage_supEmpiricalTargetSet (T : X → X) (K : Set (ProbabilityMeasure X)) :
    T ⁻¹' supEmpiricalTargetSet T K = supEmpiricalTargetSet T K := by
  ext x; simp only [mem_preimage, mem_supEmpiricalTargetSet_iff, empMeasureClusterSet_apply]

/-- `interEmpiricalTargetSet T K` is strictly `T`-invariant. -/
@[simp]
theorem preimage_interEmpiricalTargetSet (T : X → X) (K : Set (ProbabilityMeasure X)) :
    T ⁻¹' interEmpiricalTargetSet T K = interEmpiricalTargetSet T K := by
  ext x; simp only [mem_preimage, mem_interEmpiricalTargetSet_iff, empMeasureClusterSet_apply]

/-- `saturatedSet T K` is strictly `T`-invariant. -/
@[simp]
theorem preimage_saturatedSet (T : X → X) (K : Set (ProbabilityMeasure X)) :
    T ⁻¹' saturatedSet T K = saturatedSet T K := by
  ext x; simp only [mem_preimage, mem_saturatedSet_iff, empMeasureClusterSet_apply]

end Invariance

section Connectedness

private lemma abs_integral_empMeasureSeq_succ_sub_le {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [MeasurableSingletonClass X] (T : X → X) (x : X)
    (n : ℕ) {f : C(X, ℝ)} (hf : ‖f‖ ≤ 1) :
    |∫ y, f y ∂(empMeasureSeq T x (n + 1) : Measure X) -
        ∫ y, f y ∂(empMeasureSeq T x n : Measure X)| ≤ 2 / ((n : ℝ) + 2) := by
  rw [integral_empMeasureSeq_eq_birkhoffAverage, integral_empMeasureSeq_eq_birkhoffAverage,
    birkhoffAverage, birkhoffAverage, birkhoffSum, birkhoffSum, smul_eq_mul, smul_eq_mul,
    Finset.sum_range_succ _ (n + 1)]
  let S : ℝ := ∑ k ∈ Finset.range (n + 1), f (T^[k] x)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hsplit : ((n + 1 + 1 : ℕ) : ℝ)⁻¹ * (S + f (T^[n + 1] x)) -
      ((n + 1 : ℕ) : ℝ)⁻¹ * S =
      f (T^[n + 1] x) / ((n : ℝ) + 2) - S / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    push_cast; field_simp [hn1.ne', hn2.ne']; ring
  have hf_le : ∀ z : X, |f z| ≤ 1 := fun z ↦ (ContinuousMap.norm_coe_le_norm f z).trans hf
  have hS_le : |S| ≤ (n : ℝ) + 1 := (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun k _ ↦ hf_le (T^[k] x)).trans (by simp)
  change |((n + 1 + 1 : ℕ) : ℝ)⁻¹ * (S + f (T^[n + 1] x)) - ((n + 1 : ℕ) : ℝ)⁻¹ * S| ≤ _
  rw [hsplit]
  calc |f (T^[n + 1] x) / ((n : ℝ) + 2) - S / (((n : ℝ) + 1) * ((n : ℝ) + 2))|
      ≤ |f (T^[n + 1] x)| / ((n : ℝ) + 2) + |S| / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
        simpa only [abs_div, abs_of_pos hn2, abs_of_pos (mul_pos hn1 hn2)] using
          abs_sub (f (T^[n + 1] x) / ((n : ℝ) + 2)) (S / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
    _ ≤ 1 / ((n : ℝ) + 2) + ((n : ℝ) + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
        gcongr; exact hf_le _
    _ = 2 / ((n : ℝ) + 2) := by field_simp [hn1.ne', hn2.ne']; ring

/-- Consecutive empirical measures along an orbit satisfy
`weakStarSeqDist γ (empMeasureSeq T x (n + 1)) (empMeasureSeq T x n) ≤ 2 / (n + 2)` whenever
`∀ i, ‖γ i‖ ≤ 1`. -/
theorem weakStarSeqDist_empMeasureSeq_succ_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {γ : ℕ → C(X, ℝ)} (hγ : ∀ i, ‖γ i‖ ≤ 1)
    (T : X → X) (x : X) (n : ℕ) :
    weakStarSeqDist γ (empMeasureSeq T x (n + 1)) (empMeasureSeq T x n) ≤ 2 / ((n : ℝ) + 2) := by
  rw [weakStarSeqDist_def]
  let a : ℕ → ℝ := fun i ↦ (2 : ℝ)⁻¹ ^ (i + 1) *
    |∫ y, γ i y ∂(empMeasureSeq T x (n + 1) : Measure X) -
      ∫ y, γ i y ∂(empMeasureSeq T x n : Measure X)|
  have hgeom : Summable (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ i * ((n : ℝ) + 2)⁻¹) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hterm : ∀ i : ℕ, a i ≤ (2 : ℝ)⁻¹ ^ i * ((n : ℝ) + 2)⁻¹ := fun i ↦
    (mul_le_mul_of_nonneg_left (abs_integral_empMeasureSeq_succ_sub_le T x n (hγ i))
      (by positivity)).trans_eq (by rw [pow_succ']; ring)
  have htsum : (∑' i : ℕ, (2 : ℝ)⁻¹ ^ i) = 2 := by simpa only [one_div] using tsum_geometric_two
  calc ∑' i : ℕ, a i
      ≤ ∑' i : ℕ, (2 : ℝ)⁻¹ ^ i * ((n : ℝ) + 2)⁻¹ :=
        (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hgeom).tsum_le_tsum hterm hgeom
    _ = (∑' i : ℕ, (2 : ℝ)⁻¹ ^ i) * ((n : ℝ) + 2)⁻¹ := tsum_mul_right
    _ = 2 / ((n : ℝ) + 2) := by rw [htsum, div_eq_mul_inv]

/-- Consecutive empirical measures along any orbit converge to zero distance in any unit-norm
Walters weak-$*$ metric. -/
theorem tendsto_weakStarSeqDist_empMeasureSeq_succ {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {γ : ℕ → C(X, ℝ)} (hγ : ∀ i, ‖γ i‖ ≤ 1)
    (T : X → X) (x : X) :
    Tendsto (fun n : ℕ ↦ weakStarSeqDist γ (empMeasureSeq T x (n + 1)) (empMeasureSeq T x n))
      atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ weakStarSeqDist_nonneg γ _ _)
    (weakStarSeqDist_empMeasureSeq_succ_le hγ T x) (tendsto_div_nat_add 2 2)

private lemma isPreconnected_clusterSet_of_tendsto_succ {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ} (hd : IsWeakStarMetric d)
    {u : ℕ → ProbabilityMeasure X}
    (hstep : Tendsto (fun n : ℕ ↦ d (u (n + 1)) (u n)) atTop (𝓝 0)) :
    IsPreconnected {μ : ProbabilityMeasure X | MapClusterPt μ atTop u} := by
  let S : Set (ProbabilityMeasure X) := {μ : ProbabilityMeasure X | MapClusterPt μ atTop u}
  have hS_cl : IsClosed S := isClosed_setOfPred_clusterPt
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hS_cl]
  intro U V hU_cl hV_cl hSUV hdisj; by_contra hnot; rw [not_or] at hnot
  have hA_ne : (S ∩ U).Nonempty :=
    let ⟨a, haS, haV⟩ := Set.not_subset.mp hnot.2; ⟨a, haS, (hSUV haS).resolve_right haV⟩
  have hB_ne : (S ∩ V).Nonempty :=
    let ⟨b, hbS, hbU⟩ := Set.not_subset.mp hnot.1; ⟨b, hbS, (hSUV hbS).resolve_left hbU⟩
  let A := S ∩ U; let B := S ∩ V
  have hA_cpt := isCompact_probabilityMeasure_univ.of_isClosed_subset (hS_cl.inter hU_cl)
    (subset_univ _)
  have hB_cpt := isCompact_probabilityMeasure_univ.of_isClosed_subset (hS_cl.inter hV_cl)
    (subset_univ _)
  obtain ⟨⟨α₀, β₀⟩, ⟨hα₀A, hβ₀B⟩, hmin⟩ :=
    (hA_cpt.prod hB_cpt).exists_isMinOn (hA_ne.prod hB_ne) hd.continuous.continuousOn
  let η : ℝ := d α₀ β₀
  have hη_pos : 0 < η := hd.pos_of_ne fun heq ↦ hdisj.le_bot ⟨hα₀A.2, heq ▸ hβ₀B.2⟩
  let WA := weakStarSetBall d A (η / 3); let WB := weakStarSetBall d B (η / 3)
  have hA_sub : A ⊆ WA := fun α hα ↦
    mem_weakStarSetBall_iff.mpr ⟨α, hα, by simpa only [hd.self] using div_pos hη_pos (by norm_num)⟩
  have hB_sub : B ⊆ WB := fun β hβ ↦
    mem_weakStarSetBall_iff.mpr ⟨β, hβ, by simpa only [hd.self] using div_pos hη_pos (by norm_num)⟩
  have hS_sub_W : S ⊆ WA ∪ WB := fun μ hμ ↦
    (hSUV hμ).imp (fun hU ↦ hA_sub ⟨hμ, hU⟩) (fun hV ↦ hB_sub ⟨hμ, hV⟩)
  have hsep : ∀ ν₁ ∈ WA, ∀ ν₂ ∈ WB, η / 3 < d ν₁ ν₂ := fun ν₁ hν₁ ν₂ hν₂ ↦ by
    obtain ⟨α, hαA, hα_dist⟩ := mem_weakStarSetBall_iff.mp hν₁
    obtain ⟨β, hβB, hβ_dist⟩ := mem_weakStarSetBall_iff.mp hν₂
    have hle : η ≤ d α β := hmin (mk_mem_prod hαA hβB)
    rw [hd.comm ν₁ α] at hα_dist; linarith [hd.triangle α ν₁ β, hd.triangle ν₁ ν₂ β]
  have hev_in_W : ∀ᶠ n in atTop, u n ∈ WA ∪ WB := by
    by_contra hnot_ev; rw [not_eventually] at hnot_ev
    have hcpt : IsCompact ((WA ∪ WB)ᶜ) := isCompact_probabilityMeasure_univ.of_isClosed_subset
      ((hd.isOpen_weakStarSetBall A _).union (hd.isOpen_weakStarSetBall B _)).isClosed_compl
      (subset_univ _)
    obtain ⟨μ, hμ_compl, hμ_cl⟩ := hcpt.exists_mapClusterPt_of_frequently hnot_ev
    exact hμ_compl (hS_sub_W hμ_cl)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_in_W
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hstep (η / 3) (by positivity)
  let N : ℕ := max N₁ N₂
  have hstay : ∀ k : ℕ, u (N + k) ∈ WA ↔ u N ∈ WA := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hdist_lt : d (u (N + k + 1)) (u (N + k)) < η / 3 := by
        have hlt := hN₂ (N + k) (by omega)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)] at hlt
      exact Iff.trans ⟨fun h1 ↦ (hN₁ (N + k) (by omega)).resolve_right fun h0 ↦
          absurd (hsep _ h1 _ h0) (not_lt.mpr hdist_lt.le),
        fun h0 ↦ (hN₁ (N + k + 1) (by omega)).resolve_right fun h1 ↦
          absurd (hsep _ h0 _ h1) (not_lt.mpr (by rw [hd.comm]; exact hdist_lt.le))⟩ ih
  obtain ⟨α, hαA⟩ := hA_ne; obtain ⟨β, hβB⟩ := hB_ne
  obtain ⟨n₁, hn₁, hn₁A⟩ := (frequently_atTop.mp (mapClusterPt_iff_frequently.mp hαA.1 WA
    ((hd.isOpen_weakStarSetBall A _).mem_nhds (hA_sub ⟨hαA.1, hαA.2⟩)))) N
  obtain ⟨n₂, hn₂, hn₂B⟩ := (frequently_atTop.mp (mapClusterPt_iff_frequently.mp hβB.1 WB
    ((hd.isOpen_weakStarSetBall B _).mem_nhds (hB_sub ⟨hβB.1, hβB.2⟩)))) N
  have hNA : u N ∈ WA := (hstay (n₁ - N)).mp (by rwa [Nat.add_sub_cancel' hn₁])
  have h1 : u (N + (n₂ - N)) ∈ WA := (hstay (n₂ - N)).mpr hNA
  rw [Nat.add_sub_cancel' hn₂] at h1
  linarith [hsep _ h1 _ hn₂B, hd.self (u n₂)]

/-- On a compact metric Borel space, `empMeasureClusterSet T x` is weak-$*$ preconnected. -/
theorem isPreconnected_empMeasureClusterSet {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (T : X → X) (x : X) :
    IsPreconnected (empMeasureClusterSet T x) := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨γ, hγ, hd⟩ := isWeakStarMetric_weakStarSeqDist (X := X)
  simpa only [empMeasureClusterSet_def] using
    isPreconnected_clusterSet_of_tendsto_succ hd
      (tendsto_weakStarSeqDist_empMeasureSeq_succ (fun i ↦ (hγ i).le) T x)

/-- On a compact metric Borel space, `empMeasureClusterSet T x` is weak-$*$ connected. -/
theorem isConnected_empMeasureClusterSet {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (T : X → X) (x : X) :
    IsConnected (empMeasureClusterSet T x) :=
  ⟨nonempty_empMeasureClusterSet T x, isPreconnected_empMeasureClusterSet T x⟩

end Connectedness

/-! ### 2. Birkhoff Integral Extremes and Irregular Points -/

section BirkhoffExtremes

/-- On a compact space, the Birkhoff averages of `f : C(X, ℝ)` are bounded by `‖f‖`. -/
theorem abs_birkhoffAverage_le_norm {X : Type*} [TopologicalSpace X] [CompactSpace X] (T : X → X)
    (f : C(X, ℝ)) (n : ℕ) (x : X) : |birkhoffAverage ℝ T f n x| ≤ ‖f‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [birkhoffAverage_zero_apply]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    rw [abs_le]
    exact ⟨le_birkhoffAverage_of_forall_le hpos fun k _ ↦
        (abs_le.mp (ContinuousMap.norm_coe_le_norm f (T^[k] x))).1,
      birkhoffAverage_le_of_forall_le hpos fun k _ ↦
        (abs_le.mp (ContinuousMap.norm_coe_le_norm f (T^[k] x))).2⟩

private lemma isCompact_integral_image_empMeasureClusterSet {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] (T : X → X) (f : C(X, ℝ))
    (x : X) :
    IsCompact ((fun μ : ProbabilityMeasure X ↦ ∫ y, f y ∂(μ : Measure X)) ''
      empMeasureClusterSet T x) :=
  (isCompact_empMeasureClusterSet T x).image
    (ProbabilityMeasure.continuous_integral_continuousMap f)

private lemma mapClusterPt_integral_succ_of_mem {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] {T : X → X} {f : C(X, ℝ)} {x : X}
    {μ : ProbabilityMeasure X} (hμ : μ ∈ empMeasureClusterSet T x) :
    MapClusterPt (∫ y, f y ∂(μ : Measure X)) atTop
      (fun n ↦ birkhoffAverage ℝ T f (n + 1) x) :=
  ((mem_empMeasureClusterSet_iff.mp hμ).continuousAt_comp
    (ProbabilityMeasure.continuous_integral_continuousMap f).continuousAt).congrFun
    (Eventually.of_forall fun n ↦ integral_empMeasureSeq_eq_birkhoffAverage T x n f)

private lemma exists_mem_empMeasureClusterSet_integral_eq_of_subseq {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {T : X → X} {f : C(X, ℝ)}
    {x : X} {φ : ℕ → ℕ} {L : ℝ} (hφ_atTop : Tendsto φ atTop atTop)
    (hφ_tend : Tendsto (fun k ↦ birkhoffAverage ℝ T f (φ k + 1) x) atTop (𝓝 L)) :
    ∃ μ ∈ empMeasureClusterSet T x, ∫ y, f y ∂(μ : Measure X) = L := by
  obtain ⟨μ, -, hμ_cl⟩ := isCompact_probabilityMeasure_univ.exists_mapClusterPt
    (u := empMeasureSeq T x ∘ φ) (f := atTop) (by simp)
  have hclust := (hμ_cl.continuousAt_comp
    (ProbabilityMeasure.continuous_integral_continuousMap f).continuousAt).congrFun
    (Eventually.of_forall fun k ↦ integral_empMeasureSeq_eq_birkhoffAverage T x (φ k) f)
  exact ⟨μ, mem_empMeasureClusterSet_iff.mpr (MapClusterPt.of_comp hφ_atTop hμ_cl),
    eq_of_nhds_neBot (hclust.clusterPt.mono hφ_tend)⟩

/-- On a compact Hausdorff Borel space, the lower Birkhoff average of `f : C(X, ℝ)` at `x`
equals the infimum of `∫ f dμ` over `μ ∈ empMeasureClusterSet T x`. -/
theorem liminf_birkhoffAverage_eq_sInf_integral_empMeasureClusterSet {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (T : X → X) (f : C(X, ℝ)) (x : X) :
    Filter.liminf (fun n ↦ birkhoffAverage ℝ T f n x) atTop =
      sInf ((fun μ : ProbabilityMeasure X ↦ ∫ y, f y ∂(μ : Measure X)) ''
        empMeasureClusterSet T x) := by
  have hle : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ birkhoffAverage ℝ T f (n + 1) x) :=
    Filter.isBoundedUnder_of ⟨‖f‖, fun n ↦ (abs_le.mp (abs_birkhoffAverage_le_norm T f _ x)).2⟩
  have hge : atTop.IsBoundedUnder (· ≥ ·) (fun n ↦ birkhoffAverage ℝ T f (n + 1) x) :=
    Filter.isBoundedUnder_of ⟨-‖f‖, fun n ↦ (abs_le.mp (abs_birkhoffAverage_le_norm T f _ x)).1⟩
  rw [← Filter.liminf_nat_add (fun n ↦ birkhoffAverage ℝ T f n x) 1]
  refine le_antisymm (le_csInf ((nonempty_empMeasureClusterSet T x).image _) ?_) ?_
  · rintro _ ⟨μ, hμ, rfl⟩
    exact (isLeast_mapClusterPt_liminf hle.isCoboundedUnder_ge hge).2
      (mapClusterPt_integral_succ_of_mem hμ)
  · obtain ⟨φ, hφ_tend, hφ_atTop⟩ := exists_seq_tendsto_liminf hle.isCoboundedUnder_ge hge
    obtain ⟨μ, hμ_mem, heq⟩ :=
      exists_mem_empMeasureClusterSet_integral_eq_of_subseq hφ_atTop hφ_tend
    exact csInf_le (isCompact_integral_image_empMeasureClusterSet T f x).bddBelow ⟨μ, hμ_mem, heq⟩

/-- On a compact Hausdorff Borel space, the upper Birkhoff average of `f : C(X, ℝ)` at `x`
equals the supremum of `∫ f dμ` over `μ ∈ empMeasureClusterSet T x`. -/
theorem limsup_birkhoffAverage_eq_sSup_integral_empMeasureClusterSet {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (T : X → X) (f : C(X, ℝ)) (x : X) :
    Filter.limsup (fun n ↦ birkhoffAverage ℝ T f n x) atTop =
      sSup ((fun μ : ProbabilityMeasure X ↦ ∫ y, f y ∂(μ : Measure X)) ''
        empMeasureClusterSet T x) := by
  have hle : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ birkhoffAverage ℝ T f (n + 1) x) :=
    Filter.isBoundedUnder_of ⟨‖f‖, fun n ↦ (abs_le.mp (abs_birkhoffAverage_le_norm T f _ x)).2⟩
  have hge : atTop.IsBoundedUnder (· ≥ ·) (fun n ↦ birkhoffAverage ℝ T f (n + 1) x) :=
    Filter.isBoundedUnder_of ⟨-‖f‖, fun n ↦ (abs_le.mp (abs_birkhoffAverage_le_norm T f _ x)).1⟩
  rw [← Filter.limsup_nat_add (fun n ↦ birkhoffAverage ℝ T f n x) 1]
  refine le_antisymm ?_ (csSup_le ((nonempty_empMeasureClusterSet T x).image _) ?_)
  · obtain ⟨φ, hφ_tend, hφ_atTop⟩ := exists_seq_tendsto_limsup hge.isCoboundedUnder_le hle
    obtain ⟨μ, hμ_mem, heq⟩ :=
      exists_mem_empMeasureClusterSet_integral_eq_of_subseq hφ_atTop hφ_tend
    exact le_csSup (isCompact_integral_image_empMeasureClusterSet T f x).bddAbove ⟨μ, hμ_mem, heq⟩
  · rintro _ ⟨μ, hμ, rfl⟩
    exact (isGreatest_mapClusterPt_limsup hge.isCoboundedUnder_le hle).2
      (mapClusterPt_integral_succ_of_mem hμ)

section IrregularCharacterizations

/-- On a compact space, `x ∈ birkhoffIrregularSet T f` for `f : C(X, ℝ)` iff `liminf < limsup`. -/
theorem mem_birkhoffIrregularSet_iff_liminf_lt_limsup {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {T : X → X} {f : C(X, ℝ)} {x : X} :
    x ∈ birkhoffIrregularSet T f ↔
      Filter.liminf (fun n ↦ birkhoffAverage ℝ T f n x) atTop <
        Filter.limsup (fun n ↦ birkhoffAverage ℝ T f n x) atTop := by
  have hle : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ birkhoffAverage ℝ T f n x) :=
    Filter.isBoundedUnder_of ⟨‖f‖, fun n ↦ (abs_le.mp (abs_birkhoffAverage_le_norm T f n x)).2⟩
  have hge : atTop.IsBoundedUnder (· ≥ ·) (fun n ↦ birkhoffAverage ℝ T f n x) :=
    Filter.isBoundedUnder_of ⟨-‖f‖, fun n ↦ (abs_le.mp (abs_birkhoffAverage_le_norm T f n x)).1⟩
  rw [mem_birkhoffIrregularSet_iff_not_exists]
  refine ⟨fun hnot ↦ lt_of_le_of_ne (liminf_le_limsup hle hge) fun heq ↦ hnot
      ⟨Filter.liminf (fun n ↦ birkhoffAverage ℝ T f n x) atTop,
        tendsto_of_le_liminf_of_limsup_le le_rfl heq.ge hle hge⟩,
    fun hlt ⟨α, hα⟩ ↦ by rw [hα.liminf_eq, hα.limsup_eq] at hlt; exact lt_irrefl α hlt⟩

/-- On a compact Hausdorff Borel space, `x ∈ birkhoffIrregularSet T f` for `f : C(X, ℝ)` holds iff
two measures in `empMeasureClusterSet T x` assign distinct integrals to `f`. -/
theorem mem_birkhoffIrregularSet_iff_exists_integral_ne_empMeasureClusterSet {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} {f : C(X, ℝ)} {x : X} :
    x ∈ birkhoffIrregularSet T f ↔
      ∃ μ₁ ∈ empMeasureClusterSet T x, ∃ μ₂ ∈ empMeasureClusterSet T x,
        ∫ y, f y ∂(μ₁ : Measure X) ≠ ∫ y, f y ∂(μ₂ : Measure X) := by
  rw [mem_birkhoffIrregularSet_iff_liminf_lt_limsup,
    liminf_birkhoffAverage_eq_sInf_integral_empMeasureClusterSet,
    limsup_birkhoffAverage_eq_sSup_integral_empMeasureClusterSet]
  have hne := (nonempty_empMeasureClusterSet T x).image
    (fun μ : ProbabilityMeasure X ↦ ∫ y, f y ∂(μ : Measure X))
  have hcpt := isCompact_integral_image_empMeasureClusterSet T f x
  refine ⟨fun hlt ↦ let ⟨μ₁, hμ₁, h1⟩ := hcpt.sInf_mem hne
      let ⟨μ₂, hμ₂, h2⟩ := hcpt.sSup_mem hne
      ⟨μ₁, hμ₁, μ₂, hμ₂, by linarith⟩,
    fun ⟨μ₁, hμ₁, μ₂, hμ₂, hne_val⟩ ↦ ?_⟩
  have h1_lo := csInf_le hcpt.bddBelow ⟨μ₁, hμ₁, rfl⟩
  have h2_lo := csInf_le hcpt.bddBelow ⟨μ₂, hμ₂, rfl⟩
  have h1_hi := le_csSup hcpt.bddAbove ⟨μ₁, hμ₁, rfl⟩
  have h2_hi := le_csSup hcpt.bddAbove ⟨μ₂, hμ₂, rfl⟩
  rcases lt_or_gt_of_ne hne_val with h | h <;> linarith

/-- On a compact Hausdorff Borel space with `HasOuterApproxClosed`, `empMeasureClusterSet T x` is
a singleton if and only if `x` is Birkhoff regular for every continuous real observable. -/
theorem empMeasureClusterSet_eq_singleton_iff_forall_notMem_birkhoffIrregularSet {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [HasOuterApproxClosed X] [MeasurableSpace X]
    [BorelSpace X] {T : X → X} {x : X} :
    (∃ μ : ProbabilityMeasure X, empMeasureClusterSet T x = {μ}) ↔
      ∀ f : C(X, ℝ), x ∉ birkhoffIrregularSet T f := by
  refine ⟨fun ⟨μ, hμ⟩ f hf ↦ ?_, fun hreg ↦ ?_⟩
  · obtain ⟨μ₁, h₁, μ₂, h₂, hne⟩ :=
      mem_birkhoffIrregularSet_iff_exists_integral_ne_empMeasureClusterSet.mp hf
    rw [hμ, Set.mem_singleton_iff] at h₁ h₂; exact hne (by rw [h₁, h₂])
  · obtain ⟨μ₀, hμ₀⟩ := nonempty_empMeasureClusterSet T x
    refine ⟨μ₀, Set.eq_singleton_iff_unique_mem.mpr ⟨hμ₀, fun μ hμ ↦ ?_⟩⟩
    have hint_eq : ∀ g : X →ᵇ ℝ, ∫ y, g y ∂(μ : Measure X) = ∫ y, g y ∂(μ₀ : Measure X) :=
      fun g ↦ by
        by_contra hne
        exact hreg g.toContinuousMap
          (mem_birkhoffIrregularSet_iff_exists_integral_ne_empMeasureClusterSet.mpr
            ⟨μ, hμ, μ₀, hμ₀, hne⟩)
    have h1 : Tendsto (fun _ : ℕ ↦ μ) atTop (𝓝 μ) := tendsto_const_nhds
    have h2 : Tendsto (fun _ : ℕ ↦ μ) atTop (𝓝 μ₀) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g ↦ by
        simpa only [hint_eq g] using tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2

/-- On a compact Hausdorff Borel space with `HasOuterApproxClosed`, the complete irregular set
`⋃ f : C(X, ℝ), birkhoffIrregularSet T f` equals `{x | (empMeasureClusterSet T x).Nontrivial}`. -/
theorem iUnion_birkhoffIrregularSet_eq_setOf_nontrivial_empMeasureClusterSet {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [HasOuterApproxClosed X] [MeasurableSpace X]
    [BorelSpace X] (T : X → X) :
    (⋃ f : C(X, ℝ), birkhoffIrregularSet T f) =
      {x : X | (empMeasureClusterSet T x).Nontrivial} := by
  ext x; rw [Set.mem_iUnion, mem_ofPred_eq]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun hnt ↦ ?_⟩
  · obtain ⟨μ₁, h₁, μ₂, h₂, hne⟩ :=
      mem_birkhoffIrregularSet_iff_exists_integral_ne_empMeasureClusterSet.mp hf
    exact ⟨μ₁, h₁, μ₂, h₂, fun heq ↦ hne (by rw [heq])⟩
  · by_contra hnot; rw [not_exists] at hnot
    obtain ⟨μ, hμ⟩ :=
      empMeasureClusterSet_eq_singleton_iff_forall_notMem_birkhoffIrregularSet.mpr hnot
    obtain ⟨μ₁, h₁, μ₂, h₂, hne⟩ := hnt
    rw [hμ, Set.mem_singleton_iff] at h₁ h₂; exact hne (h₁.trans h₂.symm)

private lemma dist_birkhoffAverage_continuousMap_le {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (T : X → X) (f g : C(X, ℝ)) {k : ℕ} (hk : 1 ≤ k) (x : X) :
    |birkhoffAverage ℝ T f k x - birkhoffAverage ℝ T g k x| ≤ dist f g := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [birkhoffAverage, birkhoffAverage, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hk_pos.le), birkhoffSum, birkhoffSum, ← Finset.sum_sub_distrib]
  calc (k : ℝ)⁻¹ * |∑ i ∈ Finset.range k, (f (T^[i] x) - g (T^[i] x))|
      ≤ (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, |f (T^[i] x) - g (T^[i] x)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (k : ℝ)⁻¹ * ∑ _i ∈ Finset.range k, dist f g := by
        gcongr with i _
        simpa only [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := f) (g := g) (T^[i] x)
    _ = dist f g := by simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hk_pos.ne']

/-- On a compact space, `⋃ f : C(X, ℝ), birkhoffIrregularSet T f` is exhausted by
`⋃ f ∈ D, birkhoffIrregularSet T f` for any dense subset `D ⊆ C(X, ℝ)`. -/
theorem iUnion_birkhoffIrregularSet_eq_biUnion_of_dense {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (T : X → X) {D : Set C(X, ℝ)} (hD : Dense D) :
    (⋃ f : C(X, ℝ), birkhoffIrregularSet T f) = ⋃ f ∈ D, birkhoffIrregularSet T f := by
  refine Subset.antisymm ?_ (iUnion₂_subset fun f _ ↦
    subset_iUnion (fun g : C(X, ℝ) ↦ birkhoffIrregularSet T g) f)
  intro x hx; obtain ⟨f, hf⟩ := mem_iUnion.mp hx
  have hnc : ¬ CauchySeq (fun n ↦ birkhoffAverage ℝ T f n x) := fun hc ↦
    mem_birkhoffIrregularSet_iff_not_exists.mp hf (cauchySeq_tendsto_of_complete hc)
  rw [Metric.cauchySeq_iff] at hnc; push Not at hnc
  obtain ⟨ε, hε, hstep⟩ := hnc
  obtain ⟨g, hgd, hgD⟩ := Metric.dense_iff.mp hD f (ε / 3) (by positivity)
  rw [Metric.mem_ball, dist_comm] at hgd
  refine mem_iUnion₂.mpr ⟨g, hgD, mem_birkhoffIrregularSet_iff_not_exists.mpr fun ⟨α, hα⟩ ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hα.cauchySeq (ε / 3) (by positivity)
  obtain ⟨m, hm, n, hn, hmn⟩ := hstep (max N 1)
  have h1 := dist_birkhoffAverage_continuousMap_le T f g ((le_max_right N 1).trans hm) x
  have h2 := hN m ((le_max_left N 1).trans hm) n ((le_max_left N 1).trans hn)
  have h3 := dist_birkhoffAverage_continuousMap_le T f g ((le_max_right N 1).trans hn) x
  rw [Real.dist_eq] at h2 hmn; rw [abs_sub_comm (birkhoffAverage ℝ T f n x)] at h3
  linarith [abs_sub_le (birkhoffAverage ℝ T f m x) (birkhoffAverage ℝ T g m x)
      (birkhoffAverage ℝ T f n x),
    abs_sub_le (birkhoffAverage ℝ T g m x) (birkhoffAverage ℝ T g n x)
      (birkhoffAverage ℝ T f n x)]

/-- Whenever `K : Set (ProbabilityMeasure X)` has at least two distinct measures,
`supEmpiricalTargetSet T K ⊆ ⋃ f : C(X, ℝ), birkhoffIrregularSet T f`. -/
theorem supEmpiricalTargetSet_subset_iUnion_birkhoffIrregularSet_of_nontrivial {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [HasOuterApproxClosed X] [MeasurableSpace X]
    [BorelSpace X] {T : X → X} {K : Set (ProbabilityMeasure X)} (hK : K.Nontrivial) :
    supEmpiricalTargetSet T K ⊆ ⋃ f : C(X, ℝ), birkhoffIrregularSet T f := by
  intro x hx
  rw [iUnion_birkhoffIrregularSet_eq_setOf_nontrivial_empMeasureClusterSet, mem_ofPred_eq]
  exact hK.mono (mem_supEmpiricalTargetSet_iff.mp hx)

end IrregularCharacterizations

end BirkhoffExtremes

/-! ### 3. Borel Measurability -/

section BorelMeasurability

private lemma tendsto_of_forall_dist_lt_two_div {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ} (hd : IsWeakStarMetric d)
    {η : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (h : ∀ q : ℕ, d (η q) μ < 2 / ((q : ℝ) + 1)) : Tendsto η atTop (𝓝 μ) :=
  hd.tendsto_iff.mpr <|
    squeeze_zero (fun _ ↦ hd.nonneg _ _) (fun q ↦ (h q).le) (tendsto_div_nat_add 2 1)

/-- Representation of `interEmpiricalTargetSet T (weakStarBall d ν ζ)` as a countable union of
countable intersections of open time sets `empiricalOpenTimeSet`. -/
theorem interEmpiricalTargetSet_weakStarBall_eq {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ} (hd : IsWeakStarMetric d) (T : X → X)
    (ν : ProbabilityMeasure X) {ζ : ℝ} (hζ : 0 < ζ) :
    interEmpiricalTargetSet T (weakStarBall d ν ζ) =
      ⋃ l : ℕ, ⋂ N : ℕ,
        empiricalOpenTimeSet T N (weakStarBall d ν ((1 - 1 / ((l : ℝ) + 2)) * ζ)) := by
  ext x; simp only [mem_interEmpiricalTargetSet_iff, mem_iUnion, mem_iInter,
    mem_empiricalOpenTimeSet_iff, mem_weakStarBall_iff]
  constructor
  · rintro ⟨μ, hμ_cl, hμ_ball⟩
    obtain ⟨l, hl⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hμ_ball) hζ)
    refine ⟨l, fun N ↦ ?_⟩
    have hsub : 1 / ((l : ℝ) + 2) < 1 / ((l : ℝ) + 1) := by gcongr; linarith
    have hl_lt : (1 / ((l : ℝ) + 2)) * ζ < ζ - d ν μ := by
      linarith [(lt_div_iff₀ hζ).mp (hsub.trans hl)]
    exact mem_empiricalOpenTimeSet_iff.mp
      (interEmpiricalTargetSet_subset_empiricalOpenTimeSet T N (hd.isOpen_weakStarBall ν _)
        ⟨μ, hμ_cl, mem_weakStarBall_iff.mpr (by linarith)⟩)
  · rintro ⟨l, hl⟩
    let r : ℝ := (1 - 1 / ((l : ℝ) + 2)) * ζ
    have hr_lt : r < ζ := by
      have hpos : 0 < 1 / ((l : ℝ) + 2) * ζ := by positivity
      dsimp only [r]; rw [sub_mul, one_mul]; linarith
    have hcpt := isCompact_probabilityMeasure_univ.of_isClosed_subset
      (hd.isClosed_weakStarClosedBall ν r) (subset_univ _)
    obtain ⟨μ, hμ_ball, hμ_cl⟩ := hcpt.exists_mapClusterPt_of_frequently
      (frequently_atTop.mpr fun N ↦ let ⟨n, hn, hball⟩ := hl N; ⟨n, hn, hball.le⟩)
    exact ⟨μ, hμ_cl, (mem_weakStarClosedBall_iff.mp hμ_ball).trans_lt hr_lt⟩

/-- For any weak-$*$ metric `d` and continuous `T` on a compact Hausdorff Borel space,
`interEmpiricalTargetSet T (weakStarBall d ν ζ)` is Borel measurable. -/
theorem measurableSet_interEmpiricalTargetSet_weakStarBall {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ} (hd : IsWeakStarMetric d) {T : X → X}
    (hT : Continuous T) (ν : ProbabilityMeasure X) (ζ : ℝ) :
    MeasurableSet (interEmpiricalTargetSet T (weakStarBall d ν ζ)) := by
  rcases le_or_gt ζ 0 with hζ | hζ
  · have hemp : weakStarBall d ν ζ = ∅ := by
      ext μ; simp only [mem_weakStarBall_iff, mem_empty_iff_false, iff_false, not_lt]
      exact hζ.trans (hd.nonneg ν μ)
    rw [hemp, interEmpiricalTargetSet_empty]; exact MeasurableSet.empty
  · rw [interEmpiricalTargetSet_weakStarBall_eq hd T ν hζ]
    exact MeasurableSet.iUnion fun l ↦ MeasurableSet.iInter fun N ↦
      (isOpen_empiricalOpenTimeSet hT N (hd.isOpen_weakStarBall ν _)).measurableSet

private lemma exists_countable_ball_cover_of_isCompact {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ} (hd : IsWeakStarMetric d)
    {K : Set (ProbabilityMeasure X)} (hK : IsCompact K) :
    ∃ F : ℕ → Set (ProbabilityMeasure X), (∀ q, F q ⊆ K) ∧ (∀ q, (F q).Finite) ∧
      (∀ q, K ⊆ ⋃ μ ∈ F q, weakStarBall d μ (1 / ((q : ℝ) + 1))) := by
  choose F hF_sub hF_fin hF_cov using fun q : ℕ ↦
    hK.elim_finite_subcover_image (fun μ _ ↦ hd.isOpen_weakStarBall μ (1 / ((q : ℝ) + 1)))
      fun μ hμK ↦ mem_iUnion₂.mpr ⟨μ, hμK, mem_weakStarBall_iff.mpr (by rw [hd.self]; positivity)⟩
  exact ⟨F, hF_sub, hF_fin, hF_cov⟩

/-- On a compact metric Borel space, `interEmpiricalTargetSet T K` is Borel measurable for every
compact set `K : Set (ProbabilityMeasure X)` and continuous `T : X → X`. -/
theorem measurableSet_interEmpiricalTargetSet {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    {K : Set (ProbabilityMeasure X)} (hK : IsCompact K) :
    MeasurableSet (interEmpiricalTargetSet T K) := by
  rcases isEmpty_or_nonempty X with _ | _
  · rw [Set.eq_empty_of_isEmpty (interEmpiricalTargetSet T K)]; exact MeasurableSet.empty
  · rcases K.eq_empty_or_nonempty with rfl | _
    · rw [interEmpiricalTargetSet_empty]; exact MeasurableSet.empty
    · obtain ⟨γ, -, hd⟩ := isWeakStarMetric_weakStarSeqDist (X := X)
      obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := exists_countable_ball_cover_of_isCompact hd hK
      have heq : interEmpiricalTargetSet T K = ⋂ q : ℕ, ⋃ μ ∈ F q,
          interEmpiricalTargetSet T (weakStarBall (weakStarSeqDist γ) μ (1 / ((q : ℝ) + 1))) := by
        ext x; simp only [mem_interEmpiricalTargetSet_iff, mem_iInter, mem_iUnion, exists_prop]
        refine ⟨fun ⟨η, hη_cl, hηK⟩ q ↦ let ⟨μ, hμF, hηb⟩ := mem_iUnion₂.mp (hF_cov q hηK);
            ⟨μ, hμF, η, hη_cl, hηb⟩, fun hq ↦ ?_⟩
        choose μ hμF η hη_cl hη_ball using hq
        obtain ⟨ν, hνK, φ, hφ_mono, hφ_tend⟩ :=
          isSeqCompact_of_isCompact_probabilityMeasure hK fun q ↦ hF_sub q (hμF q)
        have hd_tend : Tendsto (fun k ↦ weakStarSeqDist γ (μ (φ k)) ν) atTop (𝓝 0) :=
          hd.tendsto_iff.mp hφ_tend
        have hd_ball : Tendsto (fun k ↦ weakStarSeqDist γ (μ (φ k)) (η (φ k))) atTop (𝓝 0) :=
          squeeze_zero (fun _ ↦ hd.nonneg _ _)
            (fun k ↦ (mem_weakStarBall_iff.mp (hη_ball (φ k))).le)
            ((tendsto_div_nat_add 1 1).comp hφ_mono.tendsto_atTop)
        have hle_tri : ∀ k : ℕ, weakStarSeqDist γ (η (φ k)) ν ≤
            weakStarSeqDist γ (μ (φ k)) (η (φ k)) + weakStarSeqDist γ (μ (φ k)) ν := fun k ↦ by
          rw [hd.comm (μ (φ k)) (η (φ k))]; exact hd.triangle _ _ _
        have hη_dist : Tendsto (fun k ↦ weakStarSeqDist γ (η (φ k)) ν) atTop (𝓝 0) :=
          squeeze_zero (fun _ ↦ hd.nonneg _ _) hle_tri
            (by simpa only [add_zero] using hd_ball.add hd_tend)
        exact ⟨ν, (isClosed_empMeasureClusterSet T x).mem_of_tendsto
          (hd.tendsto_iff.mpr hη_dist) (Eventually.of_forall fun k ↦ hη_cl (φ k)), hνK⟩
      rw [heq]
      exact MeasurableSet.iInter fun q ↦ MeasurableSet.biUnion (hF_fin q).countable fun μ _ ↦
        measurableSet_interEmpiricalTargetSet_weakStarBall hd hT μ _

/-- On a compact metric Borel space, `supEmpiricalTargetSet T K` is Borel measurable for every
compact set `K : Set (ProbabilityMeasure X)` and continuous `T : X → X`. -/
theorem measurableSet_supEmpiricalTargetSet {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    {K : Set (ProbabilityMeasure X)} (hK : IsCompact K) :
    MeasurableSet (supEmpiricalTargetSet T K) := by
  rcases isEmpty_or_nonempty X with _ | _
  · rw [Set.eq_empty_of_isEmpty (supEmpiricalTargetSet T K)]; exact MeasurableSet.empty
  · obtain ⟨γ, -, hd⟩ := isWeakStarMetric_weakStarSeqDist (X := X)
    obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := exists_countable_ball_cover_of_isCompact hd hK
    have heq : supEmpiricalTargetSet T K = ⋂ q : ℕ, ⋂ μ ∈ F q,
        interEmpiricalTargetSet T (weakStarBall (weakStarSeqDist γ) μ (1 / ((q : ℝ) + 1))) := by
      ext x; simp only [mem_supEmpiricalTargetSet_iff, mem_iInter, mem_interEmpiricalTargetSet_iff]
      refine ⟨fun hx q μ hμF ↦ ⟨μ, hx (hF_sub q hμF),
          mem_weakStarBall_iff.mpr (by rw [hd.self]; positivity)⟩, fun hq ν hνK ↦ ?_⟩
      have hchoose : ∀ q : ℕ, ∃ η ∈ empMeasureClusterSet T x,
          weakStarSeqDist γ η ν < 2 / ((q : ℝ) + 1) := fun q ↦ by
        obtain ⟨μ, hμF, hν_ball⟩ := mem_iUnion₂.mp (hF_cov q hνK)
        obtain ⟨η, hη_cl, hη_ball⟩ := hq q μ hμF
        rw [mem_weakStarBall_iff] at hν_ball hη_ball
        rw [hd.comm μ η] at hη_ball
        have hsum : 1 / ((q : ℝ) + 1) + 1 / ((q : ℝ) + 1) = 2 / ((q : ℝ) + 1) := by
          field_simp; ring
        exact ⟨η, hη_cl, (hd.triangle η μ ν).trans_lt (by linarith)⟩
      choose η hη_cl hη_dist using hchoose
      exact (isClosed_empMeasureClusterSet T x).mem_of_tendsto
        (tendsto_of_forall_dist_lt_two_div hd hη_dist) (Eventually.of_forall hη_cl)
    rw [heq]
    exact MeasurableSet.iInter fun q ↦ MeasurableSet.biInter (hF_fin q).countable fun μ _ ↦
      measurableSet_interEmpiricalTargetSet_weakStarBall hd hT μ _

/-- On a compact metric Borel space, `{x : X | empMeasureClusterSet T x ⊆ K}` is Borel measurable
for every compact set `K : Set (ProbabilityMeasure X)` and continuous `T : X → X`. -/
lemma measurableSet_setOf_empMeasureClusterSet_subset {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    {K : Set (ProbabilityMeasure X)} (hK : IsCompact K) :
    MeasurableSet {x : X | empMeasureClusterSet T x ⊆ K} := by
  rcases isEmpty_or_nonempty X with _ | _
  · rw [Set.eq_empty_of_isEmpty {x : X | empMeasureClusterSet T x ⊆ K}]; exact MeasurableSet.empty
  · rcases K.eq_empty_or_nonempty with rfl | _
    · have hemp : {x : X | empMeasureClusterSet T x ⊆ ∅} = ∅ := by
        ext x; simp only [mem_ofPred_eq, subset_empty_iff, mem_empty_iff_false, iff_false]
        exact (nonempty_empMeasureClusterSet T x).ne_empty
      rw [hemp]; exact MeasurableSet.empty
    · obtain ⟨γ, -, hd⟩ := isWeakStarMetric_weakStarSeqDist (X := X)
      have heq : {x : X | empMeasureClusterSet T x ⊆ K} = ⋂ q : ℕ, ⋃ N : ℕ, ⋂ n ≥ N,
          {x : X | empMeasureSeq T x n ∈ weakStarSetBall (weakStarSeqDist γ) K
            (1 / ((q : ℝ) + 1))} := by
        ext x; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
        constructor
        · intro hx_sub q
          let V := weakStarSetBall (weakStarSeqDist γ) K (1 / ((q : ℝ) + 1))
          have hKV : K ⊆ V := fun μ hμK ↦
            mem_weakStarSetBall_iff.mpr ⟨μ, hμK, by rw [hd.self]; positivity⟩
          by_contra hnot; push Not at hnot
          have hcpt : IsCompact Vᶜ := isCompact_probabilityMeasure_univ.of_isClosed_subset
            (hd.isOpen_weakStarSetBall K _).isClosed_compl (subset_univ _)
          obtain ⟨μ, hμ_compl, hμ_cl⟩ :=
            hcpt.exists_mapClusterPt_of_frequently (frequently_atTop.mpr hnot)
          exact hμ_compl (hKV (hx_sub hμ_cl))
        · intro hx μ hμ_cl
          have hchoose : ∀ q : ℕ, ∃ ν ∈ K, weakStarSeqDist γ ν μ < 2 / ((q : ℝ) + 1) :=
            fun q ↦ by
              obtain ⟨N, hN⟩ := hx q
              have hq_pos : (0 : ℝ) < 1 / ((q : ℝ) + 1) := by positivity
              obtain ⟨n, hn, hn_ball⟩ := (frequently_atTop.mp (mapClusterPt_iff_frequently.mp
                hμ_cl _ (hd.weakStarBall_mem_nhds μ hq_pos))) N
              obtain ⟨ν, hνK, hν_dist⟩ := mem_weakStarSetBall_iff.mp (hN n hn)
              rw [mem_weakStarBall_iff, hd.comm μ _] at hn_ball; rw [hd.comm _ ν] at hν_dist
              have hsum : 1 / ((q : ℝ) + 1) + 1 / ((q : ℝ) + 1) = 2 / ((q : ℝ) + 1) := by
                field_simp; ring
              exact ⟨ν, hνK, (hd.triangle ν (empMeasureSeq T x n) μ).trans_lt (by linarith)⟩
          choose ν hνK hν_dist using hchoose
          exact hK.isClosed.mem_of_tendsto (tendsto_of_forall_dist_lt_two_div hd hν_dist)
            (Eventually.of_forall hνK)
      rw [heq]
      exact MeasurableSet.iInter fun q ↦ MeasurableSet.iUnion fun N ↦
        MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
          ((hd.isOpen_weakStarSetBall K _).preimage (continuous_empMeasureSeq hT n)).measurableSet

/-- On a compact metric Borel space, `saturatedSet T K` is Borel measurable for every compact set
`K : Set (ProbabilityMeasure X)` and continuous `T : X → X`. -/
theorem measurableSet_saturatedSet {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    {K : Set (ProbabilityMeasure X)} (hK : IsCompact K) :
    MeasurableSet (saturatedSet T K) := by
  have heq : saturatedSet T K =
      supEmpiricalTargetSet T K ∩ {x : X | empMeasureClusterSet T x ⊆ K} := by
    ext x; simp only [mem_saturatedSet_iff, mem_inter_iff, mem_supEmpiricalTargetSet_iff,
      mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.symm.subset, h.subset⟩, fun ⟨h1, h2⟩ ↦ Subset.antisymm h2 h1⟩
  rw [heq]
  exact (measurableSet_supEmpiricalTargetSet hT hK).inter
    (measurableSet_setOf_empMeasureClusterSet_subset hT hK)

/-- For any continuous `T` on a topological measurable space with measurable open sets and any
`f : C(X, ℝ)`, `birkhoffIrregularSet T f` is Borel measurable. -/
theorem measurableSet_birkhoffIrregularSet {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T : X → X} (hT : Continuous T) (f : C(X, ℝ)) :
    MeasurableSet (birkhoffIrregularSet T f) := by
  have heq : birkhoffIrregularSet T f = ⋃ k : ℕ, ⋂ N : ℕ, ⋃ n ≥ N, ⋃ m ≥ N,
      {x : X | 1 / ((k : ℝ) + 1) ≤ |birkhoffAverage ℝ T f n x - birkhoffAverage ℝ T f m x|} := by
    ext x
    simp only [mem_birkhoffIrregularSet_iff_not_exists, mem_iUnion, mem_iInter, mem_ofPred_eq]
    refine ⟨fun hnot ↦ ?_, fun ⟨k, hk⟩ ⟨α, hα⟩ ↦ ?_⟩
    · have hnc : ¬ CauchySeq (fun n ↦ birkhoffAverage ℝ T f n x) :=
        fun hc ↦ hnot (cauchySeq_tendsto_of_complete hc)
      rw [Metric.cauchySeq_iff] at hnc; push Not at hnc
      obtain ⟨ε, hε, hstep⟩ := hnc; obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      refine ⟨k, fun N ↦ ?_⟩
      obtain ⟨n, hn, m, hm, hnm⟩ := hstep N; rw [Real.dist_eq] at hnm
      exact ⟨n, hn, m, hm, hk.le.trans hnm⟩
    · obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hα.cauchySeq (1 / ((k : ℝ) + 1)) (by positivity)
      obtain ⟨n, hn, m, hm, hnm⟩ := hk N
      have hlt := hN n hn m hm; rw [Real.dist_eq] at hlt; linarith
  rw [heq]
  refine MeasurableSet.iUnion fun k ↦ MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun n ↦
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ ?_
  have hcont : ∀ j : ℕ, Continuous (fun x : X ↦ birkhoffAverage ℝ T f j x) := fun j ↦ by
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]; fun_prop
  exact (isClosed_le continuous_const ((hcont n).sub (hcont m)).abs).measurableSet

/-- On a compact Hausdorff second-countable space with measurable open sets,
`⋃ f : C(X, ℝ), birkhoffIrregularSet T f` is Borel measurable for every continuous `T : X → X`. -/
theorem measurableSet_iUnion_birkhoffIrregularSet {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {T : X → X} (hT : Continuous T) :
    MeasurableSet (⋃ f : C(X, ℝ), birkhoffIrregularSet T f) := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(X, ℝ)
  rw [iUnion_birkhoffIrregularSet_eq_biUnion_of_dense T hD_dense]
  exact MeasurableSet.biUnion hD_count fun f _ ↦ measurableSet_birkhoffIrregularSet hT f

end BorelMeasurability

/-! ### 4. Baire Genericity and Residuality -/

section BaireResiduality

private lemma exists_strictMono_of_forall_exists_ge {P : ℕ → ℕ → Prop}
    (hP : ∀ m N₀ : ℕ, ∃ n ≥ N₀, P m n) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ ∀ m : ℕ, P m (N m) := by
  let N : ℕ → ℕ := Nat.rec (hP 0 0).choose fun m prev ↦ (hP (m + 1) (prev + 1)).choose
  exact ⟨N, strictMono_nat_of_lt_succ fun m ↦ by
      change N m < (hP (m + 1) (N m + 1)).choose
      have hge := (hP (m + 1) (N m + 1)).choose_spec.1; omega,
    fun m ↦ by cases m with
      | zero => exact (hP 0 0).choose_spec.2
      | succ m => exact (hP (m + 1) (N m + 1)).choose_spec.2⟩

private lemma exists_countable_dense_subset_of_isWeakStarMetric {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ} (hd : IsWeakStarMetric d)
    (K : Set (ProbabilityMeasure X)) :
    ∃ D : Set (ProbabilityMeasure X), D ⊆ K ∧ D.Countable ∧ K ⊆ closure D := by
  classical
  choose F hF using fun q : ℕ ↦ isCompact_probabilityMeasure_univ.elim_finite_subcover
    (fun ν ↦ weakStarBall d ν (1 / (2 * ((q : ℝ) + 1))))
    (fun ν ↦ hd.isOpen_weakStarBall ν _) fun ν _ ↦
    mem_iUnion.mpr ⟨ν, mem_weakStarBall_iff.mpr (by rw [hd.self]; positivity)⟩
  let pick : ℕ → ProbabilityMeasure X → ProbabilityMeasure X := fun q ν ↦
    if h : (K ∩ weakStarBall d ν (1 / (2 * ((q : ℝ) + 1)))).Nonempty then h.some else ν
  let Dq : ℕ → Set (ProbabilityMeasure X) := fun q ↦
    pick q '' {ν ∈ (F q : Set (ProbabilityMeasure X)) |
      (K ∩ weakStarBall d ν (1 / (2 * ((q : ℝ) + 1)))).Nonempty}
  refine ⟨⋃ q : ℕ, Dq q, iUnion_subset fun q ↦ ?_,
    countable_iUnion fun q ↦ (((F q).finite_toSet.sep _).image (pick q)).countable,
    fun μ hμK ↦ mem_closure_iff_nhds.mpr fun U hU ↦ ?_⟩
  · rintro _ ⟨ν, ⟨_, hne⟩, rfl⟩; dsimp only [pick]; rw [dite_eq_left hne]; exact hne.some_mem.1
  · obtain ⟨r, hr, hsub⟩ := (hd.mem_nhds_iff μ U).mp hU
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt hr
    obtain ⟨ν, hνF, hμ_ball⟩ := mem_iUnion₂.mp (hF q (mem_univ μ))
    have hne : (K ∩ weakStarBall d ν (1 / (2 * ((q : ℝ) + 1)))).Nonempty := ⟨μ, hμK, hμ_ball⟩
    refine ⟨pick q ν, hsub (mem_weakStarBall_iff.mpr ?_), mem_iUnion.mpr ⟨q, ν, ⟨hνF, hne⟩, rfl⟩⟩
    have h1 := mem_weakStarBall_iff.mp hμ_ball
    have h2 : d ν (pick q ν) < 1 / (2 * ((q : ℝ) + 1)) := by
      dsimp only [pick]; rw [dite_eq_left hne]; exact mem_weakStarBall_iff.mp hne.some_mem.2
    rw [hd.comm ν μ] at h1
    have htri := (hd.triangle μ ν (pick q ν)).trans_lt (add_lt_add h1 h2)
    have hhalf : 1 / (2 * ((q : ℝ) + 1)) + 1 / (2 * ((q : ℝ) + 1)) = 1 / ((q : ℝ) + 1) := by
      field_simp; ring
    linarith [hq]

private lemma supEmpiricalTargetSet_eq_biInter_of_dense_subset {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (T : X → X) {K D : Set (ProbabilityMeasure X)}
    (hDK : D ⊆ K) (hKD : K ⊆ closure D) :
    supEmpiricalTargetSet T K = ⋂ μ ∈ D, {x : X | μ ∈ empMeasureClusterSet T x} := by
  have hclos : closure K = closure D :=
    Subset.antisymm (isClosed_closure.closure_subset_iff.mpr hKD) (closure_mono hDK)
  rw [← supEmpiricalTargetSet_closure, hclos, supEmpiricalTargetSet_closure]
  ext x; simp only [mem_supEmpiricalTargetSet_iff, subset_def, mem_iInter, mem_ofPred_eq]

/-- If `K : Set (ProbabilityMeasure X)` is nonempty and
`interEmpiricalTargetSet T (weakStarSetBall d K ε)` is dense in `X` for every `ε > 0` under a
weak-$*$ metric `d`, then `interEmpiricalTargetSet T (closure K)` is residual in `X`. -/
theorem residual_interEmpiricalTargetSet_closure {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    {d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ} (hd : IsWeakStarMetric d)
    {K : Set (ProbabilityMeasure X)}
    (hdense : ∀ ε > 0, Dense (interEmpiricalTargetSet T (weakStarSetBall d K ε))) :
    interEmpiricalTargetSet T (closure K) ∈ residual X := by
  let V : ℕ → Set (ProbabilityMeasure X) := fun m ↦ weakStarSetBall d K (1 / ((m : ℝ) + 1))
  have hR_mem : (⋂ m : ℕ, ⋂ N₀ : ℕ, empiricalOpenTimeSet T N₀ (V m)) ∈ residual X :=
    countable_iInter_mem.mpr fun m ↦ countable_iInter_mem.mpr fun N₀ ↦
      residual_of_dense_open (isOpen_empiricalOpenTimeSet hT N₀ (hd.isOpen_weakStarSetBall K _))
        ((hdense (1 / ((m : ℝ) + 1)) (by positivity)).mono
          (interEmpiricalTargetSet_subset_empiricalOpenTimeSet T N₀
            (hd.isOpen_weakStarSetBall K _)))
  refine mem_of_superset hR_mem fun x hx ↦ ?_
  simp only [mem_iInter, mem_empiricalOpenTimeSet_iff] at hx
  obtain ⟨N, hN_mono, hN_mem⟩ := exists_strictMono_of_forall_exists_ge hx
  choose ν hνK hν_dist using fun m ↦ mem_weakStarSetBall_iff.mp (hN_mem m)
  obtain ⟨μ, -, hμ_cl⟩ := isCompact_probabilityMeasure_univ.exists_mapClusterPt
    (u := fun m ↦ empMeasureSeq T x (N m)) (f := atTop) (by simp)
  refine mem_interEmpiricalTargetSet_iff.mpr ⟨μ,
    mem_empMeasureClusterSet_iff.mpr (MapClusterPt.of_comp hN_mono.tendsto_atTop hμ_cl),
    mem_closure_iff_nhds.mpr fun U hU ↦ ?_⟩
  obtain ⟨ε, hε, hsub⟩ := (hd.mem_nhds_iff μ U).mp hU
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨m, hm, hm_ball⟩ := (frequently_atTop.mp (mapClusterPt_iff_frequently.mp hμ_cl _
    (hd.weakStarBall_mem_nhds μ (half_pos hε)))) m₀
  have h1 : d μ (empMeasureSeq T x (N m)) < ε / 2 := mem_weakStarBall_iff.mp hm_ball
  have h2 : d (empMeasureSeq T x (N m)) (ν m) < ε / 2 :=
    (hν_dist m).trans (lt_of_le_of_lt (by gcongr) hm₀)
  have htri := (hd.triangle μ (empMeasureSeq T x (N m)) (ν m)).trans_lt (add_lt_add h1 h2)
  rw [add_halves] at htri
  exact ⟨ν m, hsub (mem_weakStarBall_iff.mpr htri), hνK m⟩

/-- Open-neighborhood version of `residual_interEmpiricalTargetSet_closure`: on a compact metric
Borel space, if `K` is nonempty and `interEmpiricalTargetSet T V` is dense in `X` for every
weak-$*$ open superset `V ⊇ K`, then `interEmpiricalTargetSet T (closure K)` is residual in `X`.
-/
theorem residual_interEmpiricalTargetSet_closure_of_isOpen {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    {K : Set (ProbabilityMeasure X)} (hK : K.Nonempty)
    (hdense : ∀ V : Set (ProbabilityMeasure X), IsOpen V → K ⊆ V →
      Dense (interEmpiricalTargetSet T V)) :
    interEmpiricalTargetSet T (closure K) ∈ residual X := by
  have : Nonempty X := hK.some.nonempty
  obtain ⟨γ, -, hd⟩ := isWeakStarMetric_weakStarSeqDist (X := X)
  exact residual_interEmpiricalTargetSet_closure hT hd fun ε hε ↦
    hdense _ (hd.isOpen_weakStarSetBall K ε) fun μ hμK ↦
      mem_weakStarSetBall_iff.mpr ⟨μ, hμK, by rw [hd.self]; exact hε⟩

/-- On a Hausdorff Borel space with a weak-$*$ metric `d` and continuous `T`,
`{x : X | μ ∈ empMeasureClusterSet T x}` is a $G_\delta$ set. -/
lemma isGδ_mem_empMeasureClusterSet {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    {d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ} (hd : IsWeakStarMetric d)
    (μ : ProbabilityMeasure X) :
    IsGδ {x : X | μ ∈ empMeasureClusterSet T x} := by
  have heq : {x : X | μ ∈ empMeasureClusterSet T x} =
      ⋂ m : ℕ, ⋂ N₀ : ℕ, empiricalOpenTimeSet T N₀ (weakStarBall d μ (1 / ((m : ℝ) + 1))) := by
    ext x; simp only [mem_ofPred_eq, mem_iInter, mem_empiricalOpenTimeSet_iff]
    refine ⟨fun hμ m N₀ ↦ mem_empiricalOpenTimeSet_iff.mp
        (interEmpiricalTargetSet_subset_empiricalOpenTimeSet T N₀ (hd.isOpen_weakStarBall μ _)
          ⟨μ, hμ, mem_weakStarBall_iff.mpr (by rw [hd.self]; positivity)⟩),
      fun hx ↦ ?_⟩
    obtain ⟨N, hN_mono, hN_mem⟩ := exists_strictMono_of_forall_exists_ge hx
    have htend : Tendsto (fun m ↦ d (empMeasureSeq T x (N m)) μ) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ hd.nonneg _ _)
        (fun m ↦ by rw [hd.comm]; exact (mem_weakStarBall_iff.mp (hN_mem m)).le)
        (tendsto_div_nat_add 1 1)
    exact mem_empMeasureClusterSet_iff.mpr
      (MapClusterPt.of_comp hN_mono.tendsto_atTop (hd.tendsto_iff.mpr htend).mapClusterPt)
  rw [heq]
  exact IsGδ.iInter fun m ↦ IsGδ.iInter_of_isOpen fun N₀ ↦
    isOpen_empiricalOpenTimeSet hT N₀ (hd.isOpen_weakStarBall μ _)

/-- If `interEmpiricalTargetSet T (weakStarBall d μ ε)` is dense in `X` for every `ε > 0` under a
weak-$*$ metric `d`, then `{x : X | μ ∈ empMeasureClusterSet T x}` is residual in `X`. -/
theorem residual_mem_empMeasureClusterSet_of_dense {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    {d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ} (hd : IsWeakStarMetric d)
    {μ : ProbabilityMeasure X}
    (hdense : ∀ ε > 0, Dense (interEmpiricalTargetSet T (weakStarBall d μ ε))) :
    {x : X | μ ∈ empMeasureClusterSet T x} ∈ residual X := by
  have hcl_single : closure ({μ} : Set (ProbabilityMeasure X)) = {μ} := by
    refine IsClosed.closure_eq (isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun ν hν ↦ ?_))
    have hne : μ ≠ ν := fun heq ↦ hν (mem_singleton_iff.mpr heq.symm)
    refine ⟨weakStarBall d ν (d μ ν), fun ρ hρ hρμ ↦ ?_, hd.isOpen_weakStarBall ν _,
      mem_weakStarBall_iff.mpr (by rw [hd.self]; exact hd.pos_of_ne hne)⟩
    rw [mem_weakStarBall_iff, mem_singleton_iff.mp hρμ, hd.comm] at hρ; exact lt_irrefl _ hρ
  have heq : {x : X | μ ∈ empMeasureClusterSet T x} = interEmpiricalTargetSet T (closure {μ}) := by
    rw [hcl_single]; ext x; simp [mem_interEmpiricalTargetSet_iff]
  rw [heq]
  refine residual_interEmpiricalTargetSet_closure hT hd fun ε hε ↦ ?_
  have hball_eq : weakStarSetBall d {μ} ε = weakStarBall d μ ε := by
    ext ν; simp only [mem_weakStarSetBall_iff, mem_singleton_iff, exists_eq_left,
      mem_weakStarBall_iff, hd.comm]
  rw [hball_eq]; exact hdense ε hε

/-- If `interEmpiricalTargetSet T (weakStarBall d μ ε)` is dense in `X` for every `μ ∈ K` and
every `ε > 0` under a weak-$*$ metric `d`, then `supEmpiricalTargetSet T (closure K)` is residual
in `X`. -/
theorem residual_supEmpiricalTargetSet_closure {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    {d : ProbabilityMeasure X → ProbabilityMeasure X → ℝ} (hd : IsWeakStarMetric d)
    (K : Set (ProbabilityMeasure X))
    (hdense : ∀ μ ∈ K, ∀ ε > 0, Dense (interEmpiricalTargetSet T (weakStarBall d μ ε))) :
    supEmpiricalTargetSet T (closure K) ∈ residual X := by
  obtain ⟨D, hDK, hD_count, hKD⟩ := exists_countable_dense_subset_of_isWeakStarMetric hd K
  rw [supEmpiricalTargetSet_closure, supEmpiricalTargetSet_eq_biInter_of_dense_subset T hDK hKD,
    ← sInter_image]
  exact (countable_sInter_mem (hD_count.image _)).mpr fun _ ⟨μ, hμD, hμeq⟩ ↦
    hμeq ▸ residual_mem_empMeasureClusterSet_of_dense hT hd (hdense μ (hDK hμD))

/-- Open-neighborhood version of `residual_supEmpiricalTargetSet_closure`: on a compact metric
Borel space, if `interEmpiricalTargetSet T V` is dense in `X` for every `μ ∈ K` and every
weak-$*$ open neighborhood `V` of `μ`, then `supEmpiricalTargetSet T (closure K)` is residual in
`X`. -/
theorem residual_supEmpiricalTargetSet_closure_of_isOpen {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    (K : Set (ProbabilityMeasure X))
    (hdense : ∀ μ ∈ K, ∀ V : Set (ProbabilityMeasure X), IsOpen V → μ ∈ V →
      Dense (interEmpiricalTargetSet T V)) :
    supEmpiricalTargetSet T (closure K) ∈ residual X := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · simp only [closure_empty, supEmpiricalTargetSet_empty]; exact Filter.univ_mem
  · have : Nonempty X := hK.some.nonempty
    obtain ⟨γ, -, hd⟩ := isWeakStarMetric_weakStarSeqDist (X := X)
    exact residual_supEmpiricalTargetSet_closure hT hd K fun μ hμK ↦
      (dense_interEmpiricalTargetSet_weakStarBall_iff hd T μ).mpr (hdense μ hμK)

/-- On a compact Hausdorff Borel space with `HasOuterApproxClosed`, `denseEmpiricalMeasures T` is
weak-$*$ compact for any continuous `T`. -/
theorem isCompact_denseEmpiricalMeasures {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) :
    IsCompact (denseEmpiricalMeasures T) :=
  isCompact_probabilityMeasure_univ.of_isClosed_subset (isClosed_denseEmpiricalMeasures hT)
    (subset_univ _)

/-- On a compact metric Borel space, `supEmpiricalTargetSet T K` is always a $G_\delta$ subset of
`X` for any continuous `T` and any `K : Set (ProbabilityMeasure X)`. -/
theorem isGδ_supEmpiricalTargetSet {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {T : X → X} (hT : Continuous T) (K : Set (ProbabilityMeasure X)) :
    IsGδ (supEmpiricalTargetSet T K) := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · simp only [supEmpiricalTargetSet_empty]; exact IsGδ.univ
  · have : Nonempty X := hK.some.nonempty
    obtain ⟨γ, -, hd⟩ := isWeakStarMetric_weakStarSeqDist (X := X)
    obtain ⟨D, hDK, hD_count, hKD⟩ := exists_countable_dense_subset_of_isWeakStarMetric hd K
    rw [supEmpiricalTargetSet_eq_biInter_of_dense_subset T hDK hKD]
    exact IsGδ.biInter hD_count fun μ _ ↦ isGδ_mem_empMeasureClusterSet hT hd μ

/-- On a compact metric Borel space, `supEmpiricalTargetSet T (denseEmpiricalMeasures T)` is
residual in `X` for every continuous `T : X → X`. -/
theorem residual_supEmpiricalTargetSet_denseEmpiricalMeasures {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T) :
    supEmpiricalTargetSet T (denseEmpiricalMeasures T) ∈ residual X := by
  rw [← (isClosed_denseEmpiricalMeasures hT).closure_eq]
  exact residual_supEmpiricalTargetSet_closure_of_isOpen hT (denseEmpiricalMeasures T)
    fun μ hμ ↦ (mem_denseEmpiricalMeasures_iff.mp hμ).2

end BaireResiduality

/-! ### 5. `[Nontrivial]` Concrete Witnesses -/

section Witnesses

private lemma empMeasureClusterSet_eq_dirac_of_isFixedPt {X : Type*} [TopologicalSpace X]
    [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X]
    {T : X → X} {x : X} (hx : Function.IsFixedPt T x) :
    empMeasureClusterSet T x = {⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩} := by
  refine empMeasureClusterSet_eq_singleton_of_tendsto (tendsto_const_nhds.congr fun n ↦ ?_)
  symm; apply ProbabilityMeasure.toMeasure_injective; ext s hs
  have hfix : ∀ k : ℕ, T^[k] x = x := fun k ↦ hx.iterate k
  simp only [empMeasureSeq_eq_occupationProbMeasure, coe_occupationProbMeasure,
    occupationMeasure_apply _ _ hs, hfix, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ProbabilityMeasure.coe_mk, Measure.dirac_apply' _ hs, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      (ENNReal.natCast_ne_top (n + 1)), one_mul]

private noncomputable def shiftConstProb (b : Bool) : ProbabilityMeasure (ℕ → Bool) :=
  ⟨Measure.dirac (fun _ ↦ b), Measure.dirac.isProbabilityMeasure⟩

private lemma shiftConstProb_ne : shiftConstProb false ≠ shiftConstProb true := fun heq ↦ by
  have hval := congrArg (fun μ : ProbabilityMeasure (ℕ → Bool) ↦
    (μ : Measure (ℕ → Bool)) {fun _ ↦ false}) heq
  simp only [shiftConstProb, ProbabilityMeasure.coe_mk,
    Measure.dirac_apply_of_mem (mem_singleton _)] at hval
  rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_notMem] at hval
  · simp at hval
  · intro hmem; have h0 := congrFun (Set.mem_singleton_iff.mp hmem) 0; simp at h0

private lemma shiftConstProb_mem_denseEmpiricalMeasures (b : Bool) :
    shiftConstProb b ∈ denseEmpiricalMeasures (oneSidedShift (A := Bool)) := by
  rw [mem_denseEmpiricalMeasures_iff]; refine ⟨?_, fun V hV hμV ↦ ?_⟩
  · rw [mem_invariantProbMeasures_iff_map_eq continuous_oneSidedShift.measurable]
    apply ProbabilityMeasure.toMeasure_injective; rw [ProbabilityMeasure.toMeasure_map]
    change (Measure.dirac (fun _ : ℕ ↦ b)).map (oneSidedShift (A := Bool)) = _
    rw [Measure.map_dirac' continuous_oneSidedShift.measurable]; rfl
  · rw [dense_iff_inter_open]; intro U hU ⟨y, hyU⟩
    obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hU y hyU; obtain ⟨N, hN⟩ := I.bddAbove
    let z : ℕ → Bool := fun k ↦ if k < N + 1 then y k else b
    have hzU : z ∈ U := hIu fun i hi ↦ by
      simpa only [z, ite_eq_left (Nat.lt_succ_of_le (hN hi))] using (hu i hi).2
    have hz_shift : (oneSidedShift (A := Bool))^[N + 1] z = fun _ ↦ b := by
      funext k; rw [oneSidedShift_iterate_apply]; dsimp only [z]; rw [ite_eq_right (by omega)]
    have hcl_z : empMeasureClusterSet (oneSidedShift (A := Bool)) z = {shiftConstProb b} := by
      rw [← empMeasureClusterSet_iterate (oneSidedShift (A := Bool)) (N + 1) z, hz_shift]
      exact empMeasureClusterSet_eq_dirac_of_isFixedPt
        (show Function.IsFixedPt (oneSidedShift (A := Bool)) (fun _ ↦ b) from rfl)
    exact ⟨z, hzU, shiftConstProb b, by rw [hcl_z]; exact mem_singleton _, hμV⟩

/-- `[Nontrivial]` concrete witness on `ℕ → Bool` under `Dynamics.oneSidedShift`, witnessing a
nontrivial connected empirical cluster set from `exists_mem_birkhoffIrregularSet_shift_bool`,
regular fixed points outside the complete irregular set, distinct dense empirical measures, and
residual target and complete irregular sets. -/
private theorem empMeasureClusterSet_shift_bool_witness :
    let _ : MetricSpace (ℕ → Bool) := oneSidedShiftMetricSpace Bool
    Nontrivial (ℕ → Bool) ∧
      (∃ s : ℕ → Bool,
        (empMeasureClusterSet (oneSidedShift (A := Bool)) s).Nontrivial ∧
        IsConnected (empMeasureClusterSet (oneSidedShift (A := Bool)) s)) ∧
      (fun _ : ℕ ↦ false) ∉ ⋃ f : C(ℕ → Bool, ℝ),
        birkhoffIrregularSet (oneSidedShift (A := Bool)) f ∧
      (∃ μ₀ μ₁ : ProbabilityMeasure (ℕ → Bool), μ₀ ≠ μ₁ ∧
        μ₀ ∈ denseEmpiricalMeasures (oneSidedShift (A := Bool)) ∧
        μ₁ ∈ denseEmpiricalMeasures (oneSidedShift (A := Bool))) ∧
      supEmpiricalTargetSet (oneSidedShift (A := Bool))
        (denseEmpiricalMeasures (oneSidedShift (A := Bool))) ∈ residual (ℕ → Bool) ∧
      (⋃ f : C(ℕ → Bool, ℝ), birkhoffIrregularSet (oneSidedShift (A := Bool)) f) ∈
        residual (ℕ → Bool) := by
  let _ : MetricSpace (ℕ → Bool) := oneSidedShiftMetricSpace Bool
  obtain ⟨s, hs⟩ := exists_mem_birkhoffIrregularSet_shift_bool
  let f₀ : C(ℕ → Bool, ℝ) := ⟨fun x ↦ if x 0 then (1 : ℝ) else 0,
    (continuous_of_discreteTopology : Continuous fun b : Bool ↦ if b then (1 : ℝ) else 0).comp
      (continuous_apply 0)⟩
  have hsh : oneSidedShift (A := Bool) = fun x k ↦ x (k + 1) := funext fun x ↦ oneSidedShift_def x
  have hs_nontriv : (empMeasureClusterSet (oneSidedShift (A := Bool)) s).Nontrivial := by
    rw [← mem_ofPred_eq
        (p := fun x ↦ (empMeasureClusterSet (oneSidedShift (A := Bool)) x).Nontrivial),
      ← iUnion_birkhoffIrregularSet_eq_setOf_nontrivial_empMeasureClusterSet]
    exact mem_iUnion.mpr ⟨f₀, by rw [hsh]; exact hs⟩
  have hfalse_reg : (fun _ : ℕ ↦ false) ∉ ⋃ f : C(ℕ → Bool, ℝ),
      birkhoffIrregularSet (oneSidedShift (A := Bool)) f := by
    rw [iUnion_birkhoffIrregularSet_eq_setOf_nontrivial_empMeasureClusterSet, mem_ofPred_eq,
      empMeasureClusterSet_eq_dirac_of_isFixedPt
        (show Function.IsFixedPt (oneSidedShift (A := Bool)) (fun _ ↦ false) from rfl)]
    exact not_nontrivial_singleton
  have hdense_res :=
    residual_supEmpiricalTargetSet_denseEmpiricalMeasures (continuous_oneSidedShift (A := Bool))
  have hsub_irreg := supEmpiricalTargetSet_subset_iUnion_birkhoffIrregularSet_of_nontrivial
    (T := oneSidedShift (A := Bool))
    ⟨shiftConstProb false, shiftConstProb_mem_denseEmpiricalMeasures false,
     shiftConstProb true, shiftConstProb_mem_denseEmpiricalMeasures true, shiftConstProb_ne⟩
  exact ⟨inferInstance, ⟨s, hs_nontriv, isConnected_empMeasureClusterSet _ s⟩, hfalse_reg,
    ⟨shiftConstProb false, shiftConstProb true, shiftConstProb_ne,
      shiftConstProb_mem_denseEmpiricalMeasures false,
      shiftConstProb_mem_denseEmpiricalMeasures true⟩,
    hdense_res, mem_of_superset hdense_res hsub_irreg⟩

private noncomputable def boolUniformProbMeasure : ProbabilityMeasure Bool :=
  ⟨(2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true), ⟨by
    simp only [smul_apply, add_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul]
    rw [← two_mul, mul_one, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩⟩

private lemma empMeasureClusterSet_bool_not_eq (b : Bool) :
    empMeasureClusterSet Bool.not b = {boolUniformProbMeasure} := by
  refine empMeasureClusterSet_eq_singleton_of_tendsto
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ ?_)
  have hlim := (by cases b <;> rfl : Function.IsPeriodicPt Bool.not 2 b).tendsto_birkhoffAverage
    (by norm_num : 0 < 2) (f : Bool → ℝ)
  have havg : birkhoffAverage ℝ Bool.not (f : Bool → ℝ) 2 b = (f b + f (!b)) / 2 := by
    simp only [birkhoffAverage, birkhoffSum, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Function.iterate_zero, id_eq, Function.iterate_one, smul_eq_mul,
      Nat.cast_ofNat]
    ring
  have hint : ∫ z, f z ∂(boolUniformProbMeasure : Measure Bool) = (f b + f (!b)) / 2 := by
    change ∫ z, f z ∂((2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)) = _
    simp only [integral_smul_measure,
      integral_add_measure (BoundedContinuousFunction.integrable _ f)
        (BoundedContinuousFunction.integrable _ f),
      integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    cases b <;> simp <;> ring
  rw [havg, ← hint] at hlim
  exact ((tendsto_add_atTop_iff_nat 1).mpr hlim).congr fun n ↦
    (integral_empMeasureSeq_eq_birkhoffAverage Bool.not b n (f : Bool → ℝ)).symm

/-- `[Nontrivial]` concrete witness on `Bool` under `Bool.not` (and `id`), contrasting uniquely
ergodic singleton cluster sets (empty complete irregular set and full residual target sets)
against a non-residual single-measure locus `{b | ν ∈ empMeasureClusterSet id b}` for `id`. -/
private theorem empMeasureClusterSet_bool_not_witness :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    Nontrivial Bool ∧
      ∃ μ : ProbabilityMeasure Bool,
        (μ : Measure Bool) = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true) ∧
        (∀ b : Bool, empMeasureClusterSet Bool.not b = {μ}) ∧
        supEmpiricalTargetSet Bool.not (denseEmpiricalMeasures Bool.not) ∈ residual Bool ∧
        interEmpiricalTargetSet Bool.not {μ} ∈ residual Bool ∧
        {b : Bool | μ ∈ empMeasureClusterSet Bool.not b} ∈ residual Bool ∧
        (⋃ f : C(Bool, ℝ), birkhoffIrregularSet Bool.not f) = ∅ ∧
        ∃ ν : ProbabilityMeasure Bool, (ν : Measure Bool) = Measure.dirac false ∧
          {b : Bool | ν ∈ empMeasureClusterSet (id : Bool → Bool) b} ∉ residual Bool := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  have hdense_res := residual_supEmpiricalTargetSet_denseEmpiricalMeasures
    (continuous_of_discreteTopology (f := Bool.not))
  have hinter_res : interEmpiricalTargetSet Bool.not {boolUniformProbMeasure} ∈ residual Bool := by
    have huniv : interEmpiricalTargetSet Bool.not {boolUniformProbMeasure} = Set.univ :=
      eq_univ_of_forall fun b ↦ ⟨boolUniformProbMeasure,
        by rw [empMeasureClusterSet_bool_not_eq b]; exact mem_singleton _, mem_singleton _⟩
    rw [huniv]; exact Filter.univ_mem
  have hmem_res : {b : Bool | boolUniformProbMeasure ∈ empMeasureClusterSet Bool.not b} ∈
      residual Bool := by
    have huniv : {b : Bool | boolUniformProbMeasure ∈ empMeasureClusterSet Bool.not b} = Set.univ :=
      eq_univ_of_forall fun b ↦ by
        simp only [mem_ofPred_eq, empMeasureClusterSet_bool_not_eq b, mem_singleton_iff]
    rw [huniv]; exact Filter.univ_mem
  have hirreg_empty : (⋃ f : C(Bool, ℝ), birkhoffIrregularSet Bool.not f) = ∅ := by
    rw [iUnion_birkhoffIrregularSet_eq_setOf_nontrivial_empMeasureClusterSet,
      eq_empty_iff_forall_notMem]
    intro b hb; rw [mem_ofPred_eq, empMeasureClusterSet_bool_not_eq b] at hb
    exact not_nontrivial_singleton hb
  let ν : ProbabilityMeasure Bool := ⟨Measure.dirac false, Measure.dirac.isProbabilityMeasure⟩
  have hid_not_res : {b : Bool | ν ∈ empMeasureClusterSet (id : Bool → Bool) b} ∉
      residual Bool := fun hres ↦ by
    obtain ⟨b, hb_true, hb_mem⟩ := (dense_of_mem_residual hres).inter_open_nonempty
      {true} (isOpen_discrete _) (singleton_nonempty true)
    have htrue : b = true := mem_singleton_iff.mp hb_true
    subst htrue
    rw [mem_ofPred_eq, empMeasureClusterSet_eq_dirac_of_isFixedPt (Function.isFixedPt_id true)]
      at hb_mem
    have hval := congrArg (fun m : ProbabilityMeasure Bool ↦ (m : Measure Bool) {false})
      (Set.mem_singleton_iff.mp hb_mem)
    simp [ν, Measure.dirac_apply'] at hval
  exact ⟨inferInstance, boolUniformProbMeasure, rfl, empMeasureClusterSet_bool_not_eq,
    hdense_res, hinter_res, hmem_res, hirreg_empty, ν, rfl, hid_not_res⟩

end Witnesses

end PaperLib.Dynamics
