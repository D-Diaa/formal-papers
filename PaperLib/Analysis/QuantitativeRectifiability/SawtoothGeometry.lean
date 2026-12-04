module

public import PaperLib.Analysis.QuantitativeRectifiability.CoronaGraph
public import PaperLib.Analysis.QuantitativeRectifiability.RieszPotentialCarleson

/-!
# Sawtooth Geometry and Tree Carleson Overlap for Flat Trees

This module provides the geometric and combinatorial ingredients for the Dahlberg–Kenig–Stein
sawtooth $L^2$ stopping-time estimate on a `FlatTree`:

- `MeasureTheory.treeCarlesonSet`, `MeasureTheory.sum_treeCarlesonEnergy_le`: tree Carleson
  regions built from `rieszShellSet` shells with bounded overlap across disjoint trees.
- `MeasureTheory.FlatTree.flip`, `MeasureTheory.treeNodesUpTo`, `MeasureTheory.stopDist`:
  sign-flipped trees, finite-depth node sets, and the 1-Lipschitz stopping-time distance `d_N`.
- `MeasureTheory.abs_vertCoord_sub_graph_le`, `MeasureTheory.stopDist_bounds_on_stopBall`,
  `MeasureTheory.exists_matched_ancestor`: vertical graph approximation and scale matching.
-/

open scoped BigOperators NNReal ENNReal RealInnerProductSpace
open MeasureTheory Set Filter Topology

@[expose] public section

namespace MeasureTheory

section TreeCarlesonOverlap

variable {n : ℕ}

/-- Tree Carleson region associated with a predicate `P` on tree nodes `(k, x)` and shell depth
`M`: union of `rieszShellSet E x (tenScale k) M` over `(k, x)` with `x ∈ H.net k` and `P k x`. -/
noncomputable def treeCarlesonSet {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (P : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Prop) (M : ℕ) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  ⋃ (k : ℕ) (x ∈ H.net k) (_ : P k x), rieszShellSet E x (tenScale k) M

@[simp]
lemma mem_treeCarlesonSet_iff {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (P : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Prop) (M : ℕ)
    {z : EuclideanSpace ℝ (Fin (n + 1))} :
    z ∈ treeCarlesonSet H E P M ↔
      ∃ k, ∃ x ∈ H.net k, P k x ∧ z ∈ rieszShellSet E x (tenScale k) M := by
  simp [treeCarlesonSet, and_left_comm]

lemma measurableSet_rieszShellSet (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) (M : ℕ) :
    MeasurableSet (rieszShellSet E x r M) := by
  have heq : rieszShellSet E x r M =
      Metric.ball x (20 * r) ∩ {z | tenScale M * r ≤ Metric.infDist z E} := rfl
  rw [heq]
  exact measurableSet_ball.inter (measurableSet_le measurable_const
    (Metric.continuous_infDist_pt E).measurable)

lemma measurableSet_treeCarlesonSet {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (P : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Prop) (M : ℕ) :
    MeasurableSet (treeCarlesonSet H E P M) := by
  refine MeasurableSet.iUnion fun k ↦
    MeasurableSet.biUnion (H.net k).countable_toSet fun x _ ↦ ?_
  exact MeasurableSet.iUnion fun _ ↦ measurableSet_rieszShellSet E x (tenScale k) M

lemma treeCarlesonSet_subset_compl {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (P : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Prop) (M : ℕ) :
    treeCarlesonSet H E P M ⊆ Eᶜ := by
  intro z hz
  obtain ⟨k, x, _, _, hz_shell⟩ := (mem_treeCarlesonSet_iff H E P M).mp hz
  intro hzE
  have hpos : 0 < tenScale M * tenScale k :=
    mul_pos (tenScale_pos M) (tenScale_pos k)
  have hzero : Metric.infDist z E = 0 := Metric.infDist_zero_of_mem hzE
  linarith [hz_shell.2]

lemma treeCarlesonSet_subset_ball_25 {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (P : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Prop) (M : ℕ)
    (hP3 : ∀ k x, P k x → ‖x‖ ≤ 3) :
    treeCarlesonSet H E P M ⊆ Metric.ball 0 25 ∩ Eᶜ := by
  intro z hz
  refine ⟨?_, treeCarlesonSet_subset_compl H E P M hz⟩
  obtain ⟨k, x, _, hPkx, hz_shell⟩ := (mem_treeCarlesonSet_iff H E P M).mp hz
  have hsc : tenScale k ≤ 1 := by
    simpa [dyadicScale_zero] using dyadicScale_antitone (Nat.zero_le k)
  have hd : ‖z - x‖ < 20 * tenScale k := by
    simpa [dist_eq_norm] using Metric.mem_ball.mp hz_shell.1
  have htri : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
    simpa [sub_add_cancel] using norm_add_le (z - x) x
  have hx3 := hP3 k x hPkx
  rw [Metric.mem_ball, dist_zero_right]
  linarith

/-- For every `α > 0`, some dyadic scale `10^{-M}` satisfies `tenScale M ≤ α`. -/
lemma exists_dyadicScale_le {α : ℝ} (hα : 0 < α) : ∃ M : ℕ, tenScale M ≤ α := by
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hα (by norm_num : (1 / 10 : ℝ) < 1)
  exact ⟨M, by rw [dyadicScale_eq_pow]; exact hM.le⟩

/-- Pointwise bounded overlap of `treeCarlesonSet` across any finite family of predicates `P i`
whose tree-node sets are pairwise disjoint. -/
lemma sum_indicator_treeCarlesonSet_le {ι : Type*}
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K) (hKE : K ⊆ E)
    (s : Finset ι) (P : ι → ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Prop)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ k x, P i k x → ¬ P j k x)
    (M : ℕ) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ i ∈ s, (treeCarlesonSet H E (P i) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ≤
      ENNReal.ofReal (((M : ℝ) + 3) * (41 : ℝ) ^ (n + 1)) := by
  by_cases hz : 0 < Metric.infDist z E
  · obtain ⟨L, hL⟩ := exists_dyadicScale_le (div_pos hz (by norm_num : (0 : ℝ) < 20))
    let sHit : Finset ι := s.filter fun i ↦
      @Decidable.decide (z ∈ treeCarlesonSet H E (P i) M) (Classical.propDecidable _)
    have hLHS : ∑ i ∈ s, (treeCarlesonSet H E (P i) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z =
        (sHit.card : ℝ≥0∞) := by
      have hite : ∀ i ∈ s,
          (treeCarlesonSet H E (P i) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z =
          if @Decidable.decide (z ∈ treeCarlesonSet H E (P i) M)
              (Classical.propDecidable _) = true then (1 : ℝ≥0∞) else 0 := by
        intro i _
        by_cases hm : z ∈ treeCarlesonSet H E (P i) M <;> simp [hm]
      rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]
      simp [sHit]
    let pairHit : Finset (ℕ × EuclideanSpace ℝ (Fin (n + 1))) :=
      (Finset.range L).biUnion fun k ↦
        ((H.net k).filter fun x ↦
          @Decidable.decide (z ∈ rieszShellSet E x (tenScale k) M)
            (Classical.propDecidable _)).image (fun x ↦ (k, x))
    have hcard_le : sHit.card ≤ pairHit.card := by
      classical
      have hex : ∀ i ∈ sHit, ∃ p ∈ pairHit, P i p.1 p.2 := by
        intro i hi
        have hmem : z ∈ treeCarlesonSet H E (P i) M := by
          simpa [sHit] using (Finset.mem_filter.mp hi).2
        obtain ⟨k, x, hx_net, hPikx, hz_sh⟩ := (mem_treeCarlesonSet_iff H E (P i) M).mp hmem
        have hinf_lt : Metric.infDist z E < 20 * tenScale k := by
          calc Metric.infDist z E
              ≤ dist z x := Metric.infDist_le_dist_of_mem (hKE (H.subset k hx_net))
            _ < 20 * tenScale k := Metric.mem_ball.mp hz_sh.1
        have hk_lt : k < L := by
          by_contra hge
          push Not at hge
          have h1 : tenScale k ≤ tenScale L := dyadicScale_antitone hge
          have h2 : 20 * tenScale L ≤ Metric.infDist z E := by
            have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 20)).mp hL
            linarith
          linarith
        refine ⟨(k, x), ?_, hPikx⟩
        refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
        refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx_net, ?_⟩, rfl⟩
        simp [hz_sh]
      choose f hf_mem hf_P using hex
      refine Finset.card_le_card_of_injOn (fun i ↦ if hi : i ∈ sHit then f i hi else (0, 0)) ?_ ?_
      · intro i hi
        have hi' : i ∈ sHit := hi
        simp only [Finset.mem_coe, hi', ↓reduceDIte]
        exact hf_mem i hi'
      · intro i hi j hj heq
        have hi' : i ∈ sHit := hi
        have hj' : j ∈ sHit := hj
        simp only [hi', hj', ↓reduceDIte] at heq
        by_contra hne
        have hPi := hf_P i hi'
        have hPj := hf_P j hj'
        rw [heq] at hPi
        exact hdisj i (Finset.mem_filter.mp hi').1
          j (Finset.mem_filter.mp hj').1 hne _ _ hPi hPj
    have hpair_eq : (pairHit.card : ℝ≥0∞) =
        ∑ k ∈ Finset.range L, ∑ x ∈ H.net k,
          (rieszShellSet E x (tenScale k) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z := by
      have hcard_pair : pairHit.card = ∑ k ∈ Finset.range L,
          ((H.net k).filter fun x ↦
            @Decidable.decide (z ∈ rieszShellSet E x (tenScale k) M)
              (Classical.propDecidable _)).card := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun k _ ↦ Finset.card_image_of_injective _ fun _ _ h ↦ by
            simpa using h
        · intro k₁ _ k₂ _ hne
          refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
          obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨x₂, _, hEq⟩ := Finset.mem_image.mp hp2
          exact hne (Prod.mk.inj hEq).1.symm
      rw [hcard_pair, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hite : ∀ x ∈ H.net k,
          (rieszShellSet E x (tenScale k) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z =
          if @Decidable.decide (z ∈ rieszShellSet E x (tenScale k) M)
              (Classical.propDecidable _) = true then (1 : ℝ≥0∞) else 0 := by
        intro x _
        by_cases hm : z ∈ rieszShellSet E x (tenScale k) M <;> simp [hm]
      rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]
      simp
    calc ∑ i ∈ s, (treeCarlesonSet H E (P i) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z
        = (sHit.card : ℝ≥0∞) := hLHS
      _ ≤ (pairHit.card : ℝ≥0∞) := Nat.cast_le.mpr hcard_le
      _ = ∑ k ∈ Finset.range L, ∑ x ∈ H.net k,
            (rieszShellSet E x (tenScale k) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z := hpair_eq
      _ ≤ ENNReal.ofReal (((M : ℝ) + 3) * (41 : ℝ) ^ (n + 1)) :=
          sum_indicator_rieszShellSet_le H hKE M L z
  · have h0 : Metric.infDist z E = 0 := le_antisymm (not_lt.mp hz) Metric.infDist_nonneg
    have hzero : ∀ i ∈ s,
        (treeCarlesonSet H E (P i) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z = 0 := fun i _ ↦ by
      have hnot : z ∉ treeCarlesonSet H E (P i) M := by
        intro hm
        obtain ⟨k, _, _, _, hsh⟩ := (mem_treeCarlesonSet_iff H E (P i) M).mp hm
        have hpos : 0 < tenScale M * tenScale k :=
          mul_pos (tenScale_pos M) (tenScale_pos k)
        linarith [hsh.2]
      simp [hnot]
    rw [Finset.sum_eq_zero hzero]
    exact bot_le

/-- Summed Carleson energy across any finite family of disjoint-node trees inside `closedBall 0 3`
is bounded by `((M + 3) * 41^(n+1))` times the energy on `ball 0 25 ∩ Eᶜ`. -/
theorem sum_treeCarlesonEnergy_le {ι : Type*}
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K) (hKE : K ⊆ E)
    (s : Finset ι) (P : ι → ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Prop)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ k x, P i k x → ¬ P j k x)
    (hP3 : ∀ i ∈ s, ∀ k x, P i k x → ‖x‖ ≤ 3) (M : ℕ)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞} (hg : Measurable g) :
    ∑ i ∈ s, ∫⁻ w in treeCarlesonSet H E (P i) M, g w ∂volume ≤
      ENNReal.ofReal (((M : ℝ) + 3) * (41 : ℝ) ^ (n + 1)) *
        ∫⁻ w in Metric.ball 0 25 ∩ Eᶜ, g w ∂volume := by
  let D : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.ball 0 25 ∩ Eᶜ
  have hrewrite : ∀ i ∈ s,
      ∫⁻ w in treeCarlesonSet H E (P i) M, g w ∂volume =
      ∫⁻ w in D, (treeCarlesonSet H E (P i) M).indicator g w ∂volume := fun i hi ↦ by
    rw [lintegral_indicator (measurableSet_treeCarlesonSet H E (P i) M),
      Measure.restrict_restrict_of_subset (treeCarlesonSet_subset_ball_25 H E (P i) M (hP3 i hi))]
  rw [Finset.sum_congr rfl hrewrite,
    ← lintegral_finsetSum _ fun i _ ↦ hg.indicator (measurableSet_treeCarlesonSet H E (P i) M)]
  calc ∫⁻ w in D, ∑ i ∈ s, (treeCarlesonSet H E (P i) M).indicator g w ∂volume
      ≤ ∫⁻ w in D, ENNReal.ofReal (((M : ℝ) + 3) * (41 : ℝ) ^ (n + 1)) * g w ∂volume := by
        refine lintegral_mono fun w ↦ ?_
        have hfac : ∑ i ∈ s, (treeCarlesonSet H E (P i) M).indicator g w =
            (∑ i ∈ s, (treeCarlesonSet H E (P i) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) w) * g w := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hw : w ∈ treeCarlesonSet H E (P i) M <;> simp [hw]
        rw [hfac]
        exact mul_le_mul_left (sum_indicator_treeCarlesonSet_le H hKE s P hdisj M w) (g w)
    _ = ENNReal.ofReal (((M : ℝ) + 3) * (41 : ℝ) ^ (n + 1)) * ∫⁻ w in D, g w ∂volume :=
        lintegral_const_mul _ hg

end TreeCarlesonOverlap

/-! ## 2. Stopping Distance, Graph Approximation, and Sawtooth Geometry -/

section SawtoothGeometry

variable {n : ℕ}

/-- Negating the reference normal of a `FlatTree` yields a `FlatTree` with identical tree nodes,
stopping cubes, and good set. -/
def FlatTree.flip {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} {k₀ : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))} {ε₂ α : ℝ}
    (T : FlatTree (E := E) H k₀ x₀ ν₀ ε₂ α) :
    FlatTree (E := E) H k₀ x₀ (-ν₀) ε₂ α where
  mem := T.mem
  hν₀ := by rw [norm_neg]; exact T.hν₀
  root_net := T.root_net
  root_mem := T.root_mem
  scale_ge := T.scale_ge
  net_mem := T.net_mem
  ancestor_root := T.ancestor_root
  ancestor_closed := T.ancestor_closed
  flat_and_angle := fun k x hx ↦ by
    obtain ⟨p, ν, hν, hflat, hang⟩ := T.flat_and_angle k x hx
    refine ⟨p, ν, hν, hflat, ?_⟩
    rcases hang with h1 | h2
    · exact Or.inr (by simpa [sub_eq_add_neg] using h1)
    · exact Or.inl (by simpa [sub_neg_eq_add] using h2)

@[simp]
lemma FlatTree.flip_mem {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} {k₀ : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))} {ε₂ α : ℝ}
    (T : FlatTree (E := E) H k₀ x₀ ν₀ ε₂ α) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    T.flip.mem k x ↔ T.mem k x := Iff.rfl

@[simp]
lemma FlatTree.isStop_flip_iff {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} {k₀ : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))} {ε₂ α : ℝ}
    (T : FlatTree (E := E) H k₀ x₀ ν₀ ε₂ α) (k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    T.flip.IsStop k x ↔ T.IsStop k x := Iff.rfl

/-- Finite set of tree nodes of `T` up to scale depth `N`. -/
noncomputable def treeNodesUpTo {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} {k₀ : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))} {ε₂ α : ℝ}
    (T : FlatTree (E := E) H k₀ x₀ ν₀ ε₂ α) (N : ℕ) :
    Finset (ℕ × EuclideanSpace ℝ (Fin (n + 1))) :=
  (Finset.Icc k₀ N).biUnion fun k ↦
    ((H.net k).filter fun x ↦ @Decidable.decide (T.mem k x) (Classical.propDecidable _)).image
      (fun x ↦ (k, x))

@[simp]
lemma mem_treeNodesUpTo_iff {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} {k₀ : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))} {ε₂ α : ℝ}
    (T : FlatTree (E := E) H k₀ x₀ ν₀ ε₂ α) (N : ℕ)
    (p : ℕ × EuclideanSpace ℝ (Fin (n + 1))) :
    p ∈ treeNodesUpTo T N ↔ k₀ ≤ p.1 ∧ p.1 ≤ N ∧ T.mem p.1 p.2 := by
  simp only [treeNodesUpTo, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_filter]
  constructor
  · rintro ⟨k, ⟨hk1, hk2⟩, x, ⟨_, hTx⟩, rfl⟩
    exact ⟨hk1, hk2, by simpa using hTx⟩
  · rintro ⟨hk1, hk2, hTp⟩
    exact ⟨p.1, ⟨hk1, hk2⟩, p.2, ⟨T.net_mem p.1 p.2 hTp, by simp [hTp]⟩, Prod.mk.eta⟩

lemma root_mem_treeNodesUpTo {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} {k₀ : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))} {ε₂ α : ℝ}
    (T : FlatTree (E := E) H k₀ x₀ ν₀ ε₂ α) {N : ℕ} (hN : k₀ ≤ N) :
    (k₀, x₀) ∈ treeNodesUpTo T N :=
  (mem_treeNodesUpTo_iff T N (k₀, x₀)).mpr ⟨le_rfl, hN, T.root_mem⟩

/-- Finite-depth stopping-time distance function `d_N(x') = inf_{(k, q) ∈ T_N} (‖x' - π(q)‖ + r_k)`.
-/
noncomputable def stopDist {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} {k₀ : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))} {ε₂ α : ℝ}
    (T : FlatTree (E := E) H k₀ x₀ ν₀ ε₂ α) (N : ℕ) (hN : k₀ ≤ N)
    (x' : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (treeNodesUpTo T N).inf' ⟨(k₀, x₀), root_mem_treeNodesUpTo T hN⟩
    (fun p ↦ ‖x' - horizProj T.hν₀ p.2‖ + tenScale p.1)

lemma stopDist_le_of_mem {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} {k₀ : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))} {ε₂ α : ℝ}
    (T : FlatTree (E := E) H k₀ x₀ ν₀ ε₂ α) {N : ℕ} (hN : k₀ ≤ N)
    {k : ℕ} {q : EuclideanSpace ℝ (Fin (n + 1))} (hkN : k ≤ N) (hq : T.mem k q)
    (x' : EuclideanSpace ℝ (Fin n)) :
    stopDist T N hN x' ≤ ‖x' - horizProj T.hν₀ q‖ + tenScale k :=
  Finset.inf'_le (f := fun p : ℕ × EuclideanSpace ℝ (Fin (n + 1)) ↦
      ‖x' - horizProj T.hν₀ p.2‖ + tenScale p.1)
    ((mem_treeNodesUpTo_iff T N (k, q)).mpr ⟨T.scale_ge k q hq, hkN, hq⟩)

lemma exists_minimizer_stopDist {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} {k₀ : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))} {ε₂ α : ℝ}
    (T : FlatTree (E := E) H k₀ x₀ ν₀ ε₂ α) {N : ℕ} (hN : k₀ ≤ N)
    (x' : EuclideanSpace ℝ (Fin n)) :
    ∃ k q, k₀ ≤ k ∧ k ≤ N ∧ T.mem k q ∧
      stopDist T N hN x' = ‖x' - horizProj T.hν₀ q‖ + tenScale k := by
  obtain ⟨⟨k, q⟩, hp, heq⟩ := Finset.exists_mem_eq_inf'
    ⟨(k₀, x₀), root_mem_treeNodesUpTo T hN⟩
    (fun p ↦ ‖x' - horizProj T.hν₀ p.2‖ + tenScale p.1)
  obtain ⟨hk1, hk2, hTq⟩ := (mem_treeNodesUpTo_iff T N (k, q)).mp hp
  exact ⟨k, q, hk1, hk2, hTq, heq⟩

lemma dyadicScale_le_stopDist {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} {k₀ : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))} {ε₂ α : ℝ}
    (T : FlatTree (E := E) H k₀ x₀ ν₀ ε₂ α) {N : ℕ} (hN : k₀ ≤ N)
    (x' : EuclideanSpace ℝ (Fin n)) :
    tenScale N ≤ stopDist T N hN x' := by
  obtain ⟨k, q, _, hkN, _, heq⟩ := exists_minimizer_stopDist T hN x'
  rw [heq]
  have h1 : tenScale N ≤ tenScale k := dyadicScale_antitone hkN
  linarith [norm_nonneg (x' - horizProj T.hν₀ q)]

lemma abs_stopDist_sub_le {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} {k₀ : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))} {ε₂ α : ℝ}
    (T : FlatTree (E := E) H k₀ x₀ ν₀ ε₂ α) {N : ℕ} (hN : k₀ ≤ N)
    (x' y' : EuclideanSpace ℝ (Fin n)) :
    |stopDist T N hN x' - stopDist T N hN y'| ≤ ‖x' - y'‖ := by
  have hone : ∀ u v : EuclideanSpace ℝ (Fin n),
      stopDist T N hN u - stopDist T N hN v ≤ ‖u - v‖ := fun u v ↦ by
    obtain ⟨k, q, _, hkN, hTq, heq⟩ := exists_minimizer_stopDist T hN v
    have hle := stopDist_le_of_mem T hN hkN hTq u
    have htri : ‖u - horizProj T.hν₀ q‖ ≤ ‖u - v‖ + ‖v - horizProj T.hν₀ q‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (u - v) (v - horizProj T.hν₀ q)
    linarith
  exact abs_le.mpr ⟨by linarith [hone y' x', norm_sub_rev y' x'], hone x' y'⟩

/-- Every tree node `(k, q)` of `T` lies within vertical distance `11 * α * tenScale k` of
the global `4 * α`-Lipschitz graph `A` produced by `FlatTree.exists_lipschitz_graph`. -/
lemma abs_vertCoord_sub_graph_of_mem {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} (hK : IsClosed K) (hKE : K ⊆ E) {k₀ : ℕ}
    {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))} {ε₂ α : ℝ}
    (hε₂ : 0 ≤ ε₂) (hεα : 2000 * ε₂ ≤ α) (T : FlatTree (E := E) H k₀ x₀ ν₀ ε₂ α)
    {A : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA_lip : ∀ u v, |A u - A v| ≤ 4 * α * ‖u - v‖)
    (hA_eq : ∀ y, (y ∈ T.goodSet ∨ ∃ k', T.IsStop k' y) →
      A (horizProj T.hν₀ y) = vertCoord T.hν₀ y)
    {k : ℕ} {q : EuclideanSpace ℝ (Fin (n + 1))} (hq : T.mem k q) :
    |vertCoord T.hν₀ q - A (horizProj T.hν₀ q)| ≤ 11 * α * tenScale k := by
  have hα_nn : 0 ≤ α := by linarith
  have hq_net : q ∈ H.net k := T.net_mem k q hq
  have hq_root : q ∈ H.cube k₀ x₀ := by
    have h1 := H.cube_subset_ancUp (T.scale_ge k q hq) hq_net
    rw [T.ancestor_root k q hq] at h1
    exact h1 (H.self_mem_cube hK hq_net)
  by_cases hgood : q ∈ T.goodSet
  · rw [hA_eq q (Or.inl hgood), sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hα_nn) (tenScale_pos k).le
  · have hmem_u : q ∈ ⋃ (k' : ℕ) (q' : EuclideanSpace ℝ (Fin (n + 1))) (_ : T.IsStop k' q'),
        H.cube k' q' := by
      by_contra hnot
      exact hgood ⟨hq_root, hnot⟩
    rcases mem_iUnion.mp hmem_u with ⟨k', hmem1⟩
    rcases mem_iUnion.mp hmem1 with ⟨q', hmem2⟩
    rcases mem_iUnion.mp hmem2 with ⟨hstop', hq_in'⟩
    have hk_lt : k < k' := by
      by_contra hle
      push Not at hle
      have hq_in_anc : q ∈ H.cube k' (H.ancUp k' k q) :=
        H.cube_subset_ancUp hle hq_net (H.self_mem_cube hK hq_net)
      have heq_q' : H.ancUp k' k q = q' := by
        by_contra hne
        exact Set.disjoint_left.mp
          (H.pairwiseDisjoint_cube k' (H.ancUp_mem_net hle hq_net) hstop'.2.1 hne)
          hq_in_anc hq_in'
      have hmem_k' : T.mem k' q' := by
        rw [← heq_q']
        exact T.ancestor_closed k q k' hq (le_of_lt hstop'.1) hle
      exact hstop'.2.2.1 hmem_k'
    have hanc_eq : H.ancUp k k' q' = q := by
      have hq_in_anc : q ∈ H.cube k (H.ancUp k k' q') :=
        H.cube_subset_ancUp (le_of_lt hk_lt) hstop'.2.1 hq_in'
      by_contra hne
      exact Set.disjoint_left.mp
        (H.pairwiseDisjoint_cube k (H.ancUp_mem_net (le_of_lt hk_lt) hstop'.2.1) hq_net hne)
        hq_in_anc (H.self_mem_cube hK hq_net)
    have hq'_in_q : q' ∈ H.cube k q := by
      have hsub := H.cube_subset_ancUp (le_of_lt hk_lt) hstop'.2.1
      rw [hanc_eq] at hsub
      exact hsub (H.self_mem_cube hK hstop'.2.1)
    have hdist : ‖q' - q‖ ≤ 2 * tenScale k := by
      have hcb := H.cube_subset_closedBall k q hq'_in_q
      rw [Metric.mem_closedBall, dist_eq_norm] at hcb
      linarith [tenScale_pos k]
    obtain ⟨p, ν, hν, hflat, hang⟩ := T.flat_and_angle k q hq
    have hq_E : q ∈ E ∩ Metric.closedBall q (10 * tenScale k) :=
      ⟨hKE (H.subset k hq_net), Metric.mem_closedBall_self (by positivity [tenScale_pos k])⟩
    have hq'_E : q' ∈ E ∩ Metric.closedBall q (10 * tenScale k) :=
      ⟨hKE (H.subset k' hstop'.2.1), Metric.mem_closedBall.mpr (by
        rw [dist_eq_norm]; linarith [tenScale_pos k])⟩
    have hflat_diff : |⟪q' - q, ν⟫| ≤ 20 * ε₂ * tenScale k := by
      have h1 := hflat q' hq'_E
      have h2 := hflat q hq_E
      have heq : ⟪q' - q, ν⟫ = ⟪q' - p, ν⟫ - ⟪q - p, ν⟫ := by
        rw [← inner_sub_left]; congr 1; abel
      rw [heq]
      exact (abs_sub _ _).trans (by linarith)
    have hvert_diff : |vertCoord T.hν₀ q' - vertCoord T.hν₀ q| ≤ 3 * α * tenScale k := by
      rw [vertCoord_eq_inner, vertCoord_eq_inner, ← inner_sub_left]
      rcases hang with h1 | h2
      · have heq : ⟪q' - q, ν₀⟫ = ⟪q' - q, ν⟫ - ⟪q' - q, ν - ν₀⟫ := by
          rw [← inner_sub_right]; congr 1; abel
        rw [heq]
        have hcs : |⟪q' - q, ν - ν₀⟫| ≤ ‖q' - q‖ * ‖ν - ν₀‖ := abs_real_inner_le_norm _ _
        have hprod : ‖q' - q‖ * ‖ν - ν₀‖ ≤ 2 * tenScale k * α :=
          mul_le_mul hdist h1 (norm_nonneg _) (by positivity [tenScale_pos k])
        exact (abs_sub _ _).trans (by nlinarith [tenScale_pos k, hεα])
      · have heq : ⟪q' - q, ν₀⟫ = -⟪q' - q, ν⟫ + ⟪q' - q, ν + ν₀⟫ := by
          rw [inner_add_right]; ring
        rw [heq]
        have hcs : |⟪q' - q, ν + ν₀⟫| ≤ ‖q' - q‖ * ‖ν + ν₀‖ := abs_real_inner_le_norm _ _
        have hprod : ‖q' - q‖ * ‖ν + ν₀‖ ≤ 2 * tenScale k * α :=
          mul_le_mul hdist h2 (norm_nonneg _) (by positivity [tenScale_pos k])
        have habs : |-⟪q' - q, ν⟫ + ⟪q' - q, ν + ν₀⟫| ≤ |⟪q' - q, ν⟫| + |⟪q' - q, ν + ν₀⟫| := by
          simpa [abs_neg] using abs_add_le (-⟪q' - q, ν⟫) ⟪q' - q, ν + ν₀⟫
        exact habs.trans (by nlinarith [tenScale_pos k, hεα])
    have hA_diff : |A (horizProj T.hν₀ q') - A (horizProj T.hν₀ q)| ≤ 8 * α * tenScale k := by
      have h1 := hA_lip (horizProj T.hν₀ q') (horizProj T.hν₀ q)
      have h2 : ‖horizProj T.hν₀ q' - horizProj T.hν₀ q‖ ≤ 2 * tenScale k := by
        rw [← horizProj_sub]
        exact (norm_horizProj_le T.hν₀ (q' - q)).trans hdist
      calc |A (horizProj T.hν₀ q') - A (horizProj T.hν₀ q)|
          ≤ 4 * α * ‖horizProj T.hν₀ q' - horizProj T.hν₀ q‖ := h1
        _ ≤ 4 * α * (2 * tenScale k) := by gcongr
        _ = 8 * α * tenScale k := by ring
    have heq_q' : A (horizProj T.hν₀ q') = vertCoord T.hν₀ q' := hA_eq q' (Or.inr ⟨k', hstop'⟩)
    have hsplit : vertCoord T.hν₀ q - A (horizProj T.hν₀ q) =
        -(vertCoord T.hν₀ q' - vertCoord T.hν₀ q) +
          (A (horizProj T.hν₀ q') - A (horizProj T.hν₀ q)) := by
      rw [heq_q']; ring
    rw [hsplit]
    have habs : |-(vertCoord T.hν₀ q' - vertCoord T.hν₀ q) +
        (A (horizProj T.hν₀ q') - A (horizProj T.hν₀ q))| ≤
        |vertCoord T.hν₀ q' - vertCoord T.hν₀ q| +
          |A (horizProj T.hν₀ q') - A (horizProj T.hν₀ q)| := by
      calc |-(vertCoord T.hν₀ q' - vertCoord T.hν₀ q) +
            (A (horizProj T.hν₀ q') - A (horizProj T.hν₀ q))|
          ≤ |-(vertCoord T.hν₀ q' - vertCoord T.hν₀ q)| +
              |A (horizProj T.hν₀ q') - A (horizProj T.hν₀ q)| := abs_add_le _ _
        _ = |vertCoord T.hν₀ q' - vertCoord T.hν₀ q| +
              |A (horizProj T.hν₀ q') - A (horizProj T.hν₀ q)| := by rw [abs_neg]
    linarith

/-- Graph approximation on `E ∩ closedBall x₀ (20 * r₀)`: every point of `E` in the large root
ball stays within vertical distance `31 * α * stopDist T N hN (horizProj y)` of the graph `A`. -/
lemma abs_vertCoord_sub_graph_le {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} (hK : IsClosed K) (hKE : K ⊆ E) {k₀ : ℕ}
    {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))} {ε₂ α ε_slab : ℝ}
    (hε₂ : 0 ≤ ε₂) (hεα : 2000 * ε₂ ≤ α) (hα_le : α ≤ 1 / 8)
    (hε_slab : 10 * ε_slab ≤ α)
    (T : FlatTree (E := E) H k₀ x₀ ν₀ ε₂ α)
    (hslab : ∀ k q, T.mem k q →
      ∃ ν_q : EuclideanSpace ℝ (Fin (n + 1)), ‖ν_q‖ = 1 ∧ ‖ν_q - ν₀‖ ≤ α ∧
        ∀ y ∈ E ∩ Metric.closedBall q (81 * tenScale k),
          |⟪y - q, ν_q⟫| ≤ 10 * ε_slab * tenScale k)
    {A : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA_lip : ∀ u v, |A u - A v| ≤ 4 * α * ‖u - v‖)
    (hA_eq : ∀ y, (y ∈ T.goodSet ∨ ∃ k', T.IsStop k' y) →
      A (horizProj T.hν₀ y) = vertCoord T.hν₀ y)
    {N : ℕ} (hN : k₀ ≤ N)
    {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : y ∈ E ∩ Metric.closedBall x₀ (20 * tenScale k₀)) :
    |vertCoord T.hν₀ y - A (horizProj T.hν₀ y)| ≤
      31 * α * stopDist T N hN (horizProj T.hν₀ y) := by
  have hα_nn : 0 ≤ α := by linarith
  set d := stopDist T N hN (horizProj T.hν₀ y)
  obtain ⟨k, q, hk0, hkN, hTq, hd_eq⟩ := exists_minimizer_stopDist T hN (horizProj T.hν₀ y)
  have hq_net : q ∈ H.net k := T.net_mem k q hTq
  let S_j : Finset ℕ := (Finset.Icc k₀ k).filter fun j ↦
    @Decidable.decide (y ∈ Metric.closedBall (H.ancUp j k q) (81 * tenScale j))
      (Classical.propDecidable _)
  have hk0_mem : k₀ ∈ S_j := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hk0⟩, ?_⟩
    have hanc0 : H.ancUp k₀ k q = x₀ := T.ancestor_root k q hTq
    have hy81 : y ∈ Metric.closedBall x₀ (81 * tenScale k₀) :=
      Metric.closedBall_subset_closedBall (by linarith [tenScale_pos k₀]) hy.2
    simp [hanc0, hy81]
  let j : ℕ := S_j.max' ⟨k₀, hk0_mem⟩
  have hj_mem : j ∈ S_j := Finset.max'_mem S_j ⟨k₀, hk0_mem⟩
  have hj_icc : k₀ ≤ j ∧ j ≤ k := Finset.mem_Icc.mp (Finset.mem_filter.mp hj_mem).1
  set a := H.ancUp j k q
  have ha_mem : T.mem j a := T.ancestor_closed k q j hTq hj_icc.1 hj_icc.2
  have hy_a : y ∈ Metric.closedBall a (81 * tenScale j) := by
    simpa [S_j, a] using (Finset.mem_filter.mp hj_mem).2
  obtain ⟨ν_a, _, hνa_ang, hνa_flat⟩ := hslab j a ha_mem
  have hva : |vertCoord T.hν₀ y - vertCoord T.hν₀ a| ≤
      α * tenScale j + α * ‖y - a‖ := by
    rw [vertCoord_eq_inner, vertCoord_eq_inner, ← inner_sub_left]
    have h1 : |⟪y - a, ν_a⟫| ≤ 10 * ε_slab * tenScale j := hνa_flat y ⟨hy.1, hy_a⟩
    have h2 : 10 * ε_slab * tenScale j ≤ α * tenScale j :=
      mul_le_mul_of_nonneg_right hε_slab (tenScale_pos j).le
    have h3 : |⟪y - a, ν_a - ν₀⟫| ≤ ‖y - a‖ * α :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hνa_ang (norm_nonneg _))
    have heq : ⟪y - a, ν₀⟫ = ⟪y - a, ν_a⟫ - ⟪y - a, ν_a - ν₀⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    rw [heq]
    exact (abs_sub _ _).trans (by linarith)
  have hnorm_ya : ‖y - a‖ ≤ ‖horizProj T.hν₀ y - horizProj T.hν₀ a‖ +
      |vertCoord T.hν₀ y - vertCoord T.hν₀ a| := by
    have hsq := norm_sq_eq_horizProj_add_vertCoord T.hν₀ (y - a)
    have hv_eq : vertCoord T.hν₀ (y - a) = vertCoord T.hν₀ y - vertCoord T.hν₀ a := by
      rw [vertCoord_eq_inner, vertCoord_eq_inner, vertCoord_eq_inner, inner_sub_left]
    rw [horizProj_sub, hv_eq] at hsq
    nlinarith [norm_nonneg (y - a), norm_nonneg (horizProj T.hν₀ y - horizProj T.hν₀ a),
      abs_nonneg (vertCoord T.hν₀ y - vertCoord T.hν₀ a),
      sq_abs (vertCoord T.hν₀ y - vertCoord T.hν₀ a)]
  have hqa_dist : ‖q - a‖ ≤ 2 * tenScale j := by
    have hq_in : q ∈ H.cube j a := H.cube_subset_ancUp hj_icc.2 hq_net (H.self_mem_cube hK hq_net)
    have hcb := H.cube_subset_closedBall j a hq_in
    rw [Metric.mem_closedBall, dist_eq_norm] at hcb
    linarith [tenScale_pos j]
  have hrj_le_d : tenScale j ≤ d := by
    rcases eq_or_lt_of_le hj_icc.2 with hjk_eq | hj_lt
    · rw [hjk_eq]; linarith [hd_eq, norm_nonneg (horizProj T.hν₀ y - horizProj T.hν₀ q)]
    · have hj1_not : j + 1 ∉ S_j := fun hmem ↦ by
        have hle := Finset.le_max' S_j (j + 1) hmem
        omega
      set a' := H.ancUp (j + 1) k q
      have hy_not : y ∉ Metric.closedBall a' (81 * tenScale (j + 1)) := by
        intro hin
        apply hj1_not
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        simp [a', hin]
      have hya'_gt : 81 * tenScale (j + 1) < ‖y - a'‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy_not
        exact hy_not
      have ha'_in : a' ∈ H.cube j a := by
        have h1 : H.ancUp j (j + 1) a' = a := H.ancUp_trans (Nat.le_succ j) (by omega) q
        have hsub := H.cube_subset_ancUp (Nat.le_succ j) (H.ancUp_mem_net (by omega) hq_net)
        rw [h1] at hsub
        exact hsub (H.self_mem_cube hK (H.ancUp_mem_net (by omega) hq_net))
      have ha'a : ‖a' - a‖ ≤ 2 * tenScale j := by
        have hcb := H.cube_subset_closedBall j a ha'_in
        rw [Metric.mem_closedBall, dist_eq_norm] at hcb
        linarith [tenScale_pos j]
      have hya_gt : 6 * tenScale j < ‖y - a‖ := by
        have htri : ‖y - a'‖ ≤ ‖y - a‖ + ‖a - a'‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (y - a) (a - a')
        rw [norm_sub_rev a a'] at htri
        rw [tenScale_succ j] at hya'_gt
        linarith [tenScale_pos j]
      have hhor_ya : 4 * tenScale j ≤ ‖horizProj T.hν₀ y - horizProj T.hν₀ a‖ := by
        have hvert_small : |vertCoord T.hν₀ y - vertCoord T.hν₀ a| ≤ (1 / 4 : ℝ) * ‖y - a‖ := by
          nlinarith [hva, hya_gt, hα_le, tenScale_pos j]
        linarith [hnorm_ya, hya_gt, hvert_small, tenScale_pos j]
      have hhor_qa : ‖horizProj T.hν₀ q - horizProj T.hν₀ a‖ ≤ 2 * tenScale j := by
        rw [← horizProj_sub]
        exact (norm_horizProj_le T.hν₀ (q - a)).trans hqa_dist
      have htri_h : ‖horizProj T.hν₀ y - horizProj T.hν₀ a‖ ≤
          ‖horizProj T.hν₀ y - horizProj T.hν₀ q‖ + ‖horizProj T.hν₀ q - horizProj T.hν₀ a‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (horizProj T.hν₀ y - horizProj T.hν₀ q)
            (horizProj T.hν₀ q - horizProj T.hν₀ a)
      linarith [tenScale_pos k, tenScale_pos j]
  have hhor_ya_le : ‖horizProj T.hν₀ y - horizProj T.hν₀ a‖ ≤ 3 * d := by
    have hhor_qa : ‖horizProj T.hν₀ q - horizProj T.hν₀ a‖ ≤ 2 * tenScale j := by
      rw [← horizProj_sub]
      exact (norm_horizProj_le T.hν₀ (q - a)).trans hqa_dist
    have htri_h : ‖horizProj T.hν₀ y - horizProj T.hν₀ a‖ ≤
        ‖horizProj T.hν₀ y - horizProj T.hν₀ q‖ + ‖horizProj T.hν₀ q - horizProj T.hν₀ a‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (horizProj T.hν₀ y - horizProj T.hν₀ q)
          (horizProj T.hν₀ q - horizProj T.hν₀ a)
    linarith [tenScale_pos k]
  have hvert_ya_le : |vertCoord T.hν₀ y - vertCoord T.hν₀ a| ≤ 5 * α * d := by
    have h1 : (1 - α) * |vertCoord T.hν₀ y - vertCoord T.hν₀ a| ≤
        α * tenScale j + α * ‖horizProj T.hν₀ y - horizProj T.hν₀ a‖ := by
      nlinarith
    have h2 : α * tenScale j + α * ‖horizProj T.hν₀ y - horizProj T.hν₀ a‖ ≤ 4 * α * d := by
      nlinarith
    have h3 : (7 / 8 : ℝ) * |vertCoord T.hν₀ y - vertCoord T.hν₀ a| ≤
        (1 - α) * |vertCoord T.hν₀ y - vertCoord T.hν₀ a| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hαd : 0 ≤ α * d := mul_nonneg (by linarith [hε₂, hεα])
      (by linarith [hd_eq, norm_nonneg (horizProj T.hν₀ y - horizProj T.hν₀ q), tenScale_pos k])
    linarith
  have hA_ya : |A (horizProj T.hν₀ y) - A (horizProj T.hν₀ a)| ≤ 12 * α * d := by
    calc |A (horizProj T.hν₀ y) - A (horizProj T.hν₀ a)|
        ≤ 4 * α * ‖horizProj T.hν₀ y - horizProj T.hν₀ a‖ :=
          hA_lip (horizProj T.hν₀ y) (horizProj T.hν₀ a)
      _ ≤ 4 * α * (3 * d) := by gcongr
      _ = 12 * α * d := by ring
  have hAa : |vertCoord T.hν₀ a - A (horizProj T.hν₀ a)| ≤ 11 * α * d :=
    (abs_vertCoord_sub_graph_of_mem hK hKE hε₂ hεα T hA_lip hA_eq ha_mem).trans
      (mul_le_mul_of_nonneg_left hrj_le_d (by positivity))
  have hsplit : vertCoord T.hν₀ y - A (horizProj T.hν₀ y) =
      (vertCoord T.hν₀ y - vertCoord T.hν₀ a) +
        (vertCoord T.hν₀ a - A (horizProj T.hν₀ a)) -
        (A (horizProj T.hν₀ y) - A (horizProj T.hν₀ a)) := by ring
  rw [hsplit]
  have htri1 := abs_sub ((vertCoord T.hν₀ y - vertCoord T.hν₀ a) +
    (vertCoord T.hν₀ a - A (horizProj T.hν₀ a))) (A (horizProj T.hν₀ y) - A (horizProj T.hν₀ a))
  have htri2 := abs_add_le (vertCoord T.hν₀ y - vertCoord T.hν₀ a)
    (vertCoord T.hν₀ a - A (horizProj T.hν₀ a))
  have hd_nn : 0 ≤ d := (tenScale_pos N).le.trans (dyadicScale_le_stopDist T hN _)
  nlinarith

/-- Sandwich bounds for `stopDist T N hN x'` on a stopping projected ball
`ball (horizProj q) (tenScale k / 40)` with `k ≤ N`. -/
lemma stopDist_bounds_on_stopBall {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} (hK : IsClosed K) (hKE : K ⊆ E) {k₀ : ℕ}
    {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))} {ε₂ α ε_slab : ℝ}
    (hα_le : α ≤ 1 / 8) (hε_slab_α : 2000 * ε_slab ≤ α)
    (T : FlatTree (E := E) H k₀ x₀ ν₀ ε₂ α)
    (hslab : ∀ k q, T.mem k q →
      ∃ ν_q : EuclideanSpace ℝ (Fin (n + 1)), ‖ν_q‖ = 1 ∧ ‖ν_q - ν₀‖ ≤ α ∧
        ∀ y ∈ E ∩ Metric.closedBall q (81 * tenScale k),
          |⟪y - q, ν_q⟫| ≤ 10 * ε_slab * tenScale k)
    {N k : ℕ} (hN : k₀ ≤ N) (hkN : k ≤ N) {q : EuclideanSpace ℝ (Fin (n + 1))}
    (hstop : T.IsStop k q) {x' : EuclideanSpace ℝ (Fin n)}
    (hx' : x' ∈ Metric.ball (horizProj T.hν₀ q) (tenScale k / 40)) :
    tenScale k / 40 ≤ stopDist T N hN x' ∧ stopDist T N hN x' ≤ 31 * tenScale k := by
  have hx'_lt : ‖x' - horizProj T.hν₀ q‖ < tenScale k / 40 := by
    simpa [dist_eq_norm] using Metric.mem_ball.mp hx'
  have hk_ge1 : k₀ ≤ k - 1 := Nat.le_sub_one_of_lt hstop.1
  constructor
  · obtain ⟨j, w, hj0, _, hTw, heq⟩ := exists_minimizer_stopDist T hN x'
    rw [heq]
    by_cases hjk : j < k
    · have h1 : tenScale k ≤ tenScale j := dyadicScale_antitone (le_of_lt hjk)
      linarith [norm_nonneg (x' - horizProj T.hν₀ w), tenScale_pos k]
    · push Not at hjk
      have hw_net : w ∈ H.net j := T.net_mem j w hTw
      have hwk_mem : T.mem k (H.ancUp k j w) :=
        T.ancestor_closed j w k hTw (le_of_lt hstop.1) hjk
      have hwk_ne : H.ancUp k j w ≠ q := fun hEq ↦ hstop.2.2.1 (hEq ▸ hwk_mem)
      have hw_not_cube : w ∉ H.cube k q := fun hw_in ↦
        Set.disjoint_left.mp
          (H.pairwiseDisjoint_cube k (H.ancUp_mem_net hjk hw_net) hstop.2.1 hwk_ne)
          (H.cube_subset_ancUp hjk hw_net (H.self_mem_cube hK hw_net)) hw_in
      have hnorm_wq : tenScale k / 10 ≤ ‖w - q‖ := by
        by_contra hlt
        push Not at hlt
        exact hw_not_cube (H.inter_tenth_ball_subset_cube hK k hstop.2.1
          ⟨H.subset j hw_net, Metric.mem_ball.mpr (by rwa [dist_eq_norm])⟩)
      have hw_root : w ∈ H.cube k₀ x₀ := by
        have h1 := H.cube_subset_ancUp hj0 hw_net
        rw [T.ancestor_root j w hTw] at h1
        exact h1 (H.self_mem_cube hK hw_net)
      have hq_root : q ∈ H.cube k₀ x₀ := T.isStop_subset_root hstop (H.self_mem_cube hK hstop.2.1)
      have hwq_root : ‖w - q‖ ≤ 4 * tenScale k₀ := by
        have h1 : ‖w - x₀‖ ≤ 2 * tenScale k₀ := by
          have hcb := H.cube_subset_closedBall k₀ x₀ hw_root
          rw [Metric.mem_closedBall, dist_eq_norm] at hcb; linarith [tenScale_pos k₀]
        have h2 : ‖q - x₀‖ ≤ 2 * tenScale k₀ := by
          have hcb := H.cube_subset_closedBall k₀ x₀ hq_root
          rw [Metric.mem_closedBall, dist_eq_norm] at hcb; linarith [tenScale_pos k₀]
        have htri : ‖w - q‖ ≤ ‖w - x₀‖ + ‖x₀ - q‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (w - x₀) (x₀ - q)
        rw [norm_sub_rev x₀ q] at htri; linarith
      let S_m : Finset ℕ := (Finset.Icc k₀ (k - 1)).filter fun m ↦
        @Decidable.decide (‖w - q‖ ≤ 70 * tenScale m) (Classical.propDecidable _)
      have hk0_m : k₀ ∈ S_m := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hk_ge1⟩, ?_⟩
        simp [show ‖w - q‖ ≤ 70 * tenScale k₀ by linarith [tenScale_pos k₀]]
      let m : ℕ := S_m.max' ⟨k₀, hk0_m⟩
      have hm_mem : m ∈ S_m := Finset.max'_mem S_m ⟨k₀, hk0_m⟩
      have hm_icc : k₀ ≤ m ∧ m ≤ k - 1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1
      have hwq_m : ‖w - q‖ ≤ 70 * tenScale m := by
        simpa [S_m] using (Finset.mem_filter.mp hm_mem).2
      have hrm_le : tenScale m ≤ 100 * ‖w - q‖ := by
        rcases eq_or_lt_of_le hm_icc.2 with hmk_eq | hm_lt
        · have hk_pos : 1 ≤ k := by have := hstop.1; omega
          have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
          have hsc : tenScale k = tenScale (k - 1) / 10 := by
            conv_lhs => rw [hk_eq, tenScale_succ]
          rw [hmk_eq]; linarith
        · have hm1_not : m + 1 ∉ S_m := fun hin ↦ by
            have := Finset.le_max' S_m (m + 1) hin; omega
          have hgt : 70 * tenScale (m + 1) < ‖w - q‖ := by
            by_contra hle
            push Not at hle
            apply hm1_not
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [hle]⟩
          rw [tenScale_succ m] at hgt
          linarith [tenScale_pos m]
      set a := H.ancUp m k q
      have ha_mem : T.mem m a := by
        have h1 : H.ancUp m (k - 1) (H.ancUp (k - 1) k q) = a :=
          H.ancUp_trans hm_icc.2 (Nat.sub_le k 1) q
        rw [← h1]
        exact T.ancestor_closed (k - 1) (H.ancUp (k - 1) k q) m hstop.2.2.2 hm_icc.1 hm_icc.2
      have hqa : ‖q - a‖ ≤ 2 * tenScale m := by
        have hq_in : q ∈ H.cube m a :=
          H.cube_subset_ancUp (by omega) hstop.2.1 (H.self_mem_cube hK hstop.2.1)
        have hcb := H.cube_subset_closedBall m a hq_in
        rw [Metric.mem_closedBall, dist_eq_norm] at hcb; linarith [tenScale_pos m]
      have hwa : ‖w - a‖ ≤ 81 * tenScale m := by
        have htri : ‖w - a‖ ≤ ‖w - q‖ + ‖q - a‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (w - q) (q - a)
        linarith [tenScale_pos m]
      obtain ⟨ν_a, _, hνa_ang, hνa_flat⟩ := hslab m a ha_mem
      have hflat_wq : |⟪w - q, ν_a⟫| ≤ 20 * ε_slab * tenScale m := by
        have h1 := hνa_flat w ⟨hKE (H.subset j hw_net),
          Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])⟩
        have h2 := hνa_flat q ⟨hKE (H.subset k hstop.2.1),
          Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith [tenScale_pos m])⟩
        have heq : ⟪w - q, ν_a⟫ = ⟪w - a, ν_a⟫ - ⟪q - a, ν_a⟫ := by
          rw [← inner_sub_left]; congr 1; abel
        rw [heq]; exact (abs_sub _ _).trans (by linarith)
      have hα_nn : 0 ≤ α := by linarith [norm_nonneg (ν_a - ν₀)]
      have hvert_wq : |vertCoord T.hν₀ w - vertCoord T.hν₀ q| ≤ (1 / 4 : ℝ) * ‖w - q‖ := by
        rw [vertCoord_eq_inner, vertCoord_eq_inner, ← inner_sub_left]
        have heq : ⟪w - q, ν₀⟫ = ⟪w - q, ν_a⟫ - ⟪w - q, ν_a - ν₀⟫ := by
          rw [← inner_sub_right]; congr 1; abel
        rw [heq]
        have hcs : |⟪w - q, ν_a - ν₀⟫| ≤ ‖w - q‖ * α :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hνa_ang (norm_nonneg _))
        have h1 : 20 * ε_slab * tenScale m ≤ α * ‖w - q‖ := by
          by_cases hεs : 0 ≤ ε_slab
          · calc 20 * ε_slab * tenScale m
                ≤ 20 * ε_slab * (100 * ‖w - q‖) := by gcongr
              _ = (2000 * ε_slab) * ‖w - q‖ := by ring
              _ ≤ α * ‖w - q‖ := by gcongr
          · push Not at hεs
            have hneg : 20 * ε_slab * tenScale m ≤ 0 := by nlinarith [tenScale_pos m]
            exact hneg.trans (mul_nonneg hα_nn (norm_nonneg _))
        exact (abs_sub _ _).trans (by nlinarith [norm_nonneg (w - q)])
      have hhor_wq : (1 / 2 : ℝ) * ‖w - q‖ ≤ ‖horizProj T.hν₀ w - horizProj T.hν₀ q‖ := by
        have hsq := norm_sq_eq_horizProj_add_vertCoord T.hν₀ (w - q)
        have hv_eq : vertCoord T.hν₀ (w - q) = vertCoord T.hν₀ w - vertCoord T.hν₀ q := by
          rw [vertCoord_eq_inner, vertCoord_eq_inner, vertCoord_eq_inner, inner_sub_left]
        rw [horizProj_sub, hv_eq] at hsq
        have hvsq : (vertCoord T.hν₀ w - vertCoord T.hν₀ q) ^ 2 ≤ ((1 / 4 : ℝ) * ‖w - q‖) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hvert_wq 2
        nlinarith [norm_nonneg (w - q), norm_nonneg (horizProj T.hν₀ w - horizProj T.hν₀ q), hvsq]
      have htri_h : ‖horizProj T.hν₀ w - horizProj T.hν₀ q‖ ≤
          ‖x' - horizProj T.hν₀ w‖ + ‖x' - horizProj T.hν₀ q‖ := by
        have h1 := norm_add_le (horizProj T.hν₀ w - x') (x' - horizProj T.hν₀ q)
        rw [sub_add_sub_cancel, norm_sub_rev (horizProj T.hν₀ w) x'] at h1
        exact h1
      linarith [tenScale_pos j]
  · set p := H.ancUp (k - 1) k q
    have hp_mem : T.mem (k - 1) p := hstop.2.2.2
    have hle := stopDist_le_of_mem T hN (by omega : k - 1 ≤ N) hp_mem x'
    have hqp : ‖q - p‖ ≤ 2 * tenScale (k - 1) := by
      have hq_in : q ∈ H.cube (k - 1) p :=
        H.cube_subset_ancUp (Nat.sub_le k 1) hstop.2.1 (H.self_mem_cube hK hstop.2.1)
      have hcb := H.cube_subset_closedBall (k - 1) p hq_in
      rw [Metric.mem_closedBall, dist_eq_norm] at hcb; linarith [tenScale_pos (k - 1)]
    have hsc : tenScale (k - 1) = 10 * tenScale k := by
      have hk_pos : 1 ≤ k := by have := hstop.1; omega
      have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
      have h1 : tenScale k = tenScale (k - 1) / 10 := by
        conv_lhs => rw [hk_eq, tenScale_succ]
      linarith
    have htri : ‖x' - horizProj T.hν₀ p‖ ≤
        ‖x' - horizProj T.hν₀ q‖ + ‖horizProj T.hν₀ q - horizProj T.hν₀ p‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (x' - horizProj T.hν₀ q) (horizProj T.hν₀ q - horizProj T.hν₀ p)
    have hhor_qp : ‖horizProj T.hν₀ q - horizProj T.hν₀ p‖ ≤ ‖q - p‖ := by
      rw [← horizProj_sub]; exact norm_horizProj_le T.hν₀ (q - p)
    linarith [tenScale_pos k]

/-- Scale-matching ancestor lemma: for any `t ∈ [r_k, 6 * r₀]`, some ancestor `j ∈ [k₀, k]`
satisfies `(1 / 6) * t ≤ r_j ≤ 10 * t`, with `j = k₀` whenever `r₀ ≤ t`. -/
lemma exists_matched_ancestor {k₀ k : ℕ} (hk : k₀ ≤ k) {t : ℝ}
    (ht_lo : tenScale k ≤ t) (ht_hi : t ≤ 6 * tenScale k₀) :
    ∃ j : ℕ, k₀ ≤ j ∧ j ≤ k ∧ (1 / 6 : ℝ) * t ≤ tenScale j ∧
      tenScale j ≤ 10 * t ∧ (tenScale k₀ ≤ t → j = k₀) := by
  by_cases ht0 : tenScale k₀ ≤ t
  · exact ⟨k₀, le_rfl, hk, by linarith, by linarith [tenScale_pos k₀], fun _ ↦ rfl⟩
  · push Not at ht0
    let S : Finset ℕ := (Finset.Icc k₀ k).filter fun j ↦
      @Decidable.decide (t ≤ tenScale j) (Classical.propDecidable _)
    have hk0_mem : k₀ ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, by simp [ht0.le]⟩
    let j := S.max' ⟨k₀, hk0_mem⟩
    have hj_mem : j ∈ S := Finset.max'_mem S ⟨k₀, hk0_mem⟩
    have hj_icc : k₀ ≤ j ∧ j ≤ k := Finset.mem_Icc.mp (Finset.mem_filter.mp hj_mem).1
    have hj_ge : t ≤ tenScale j := by simpa [S] using (Finset.mem_filter.mp hj_mem).2
    have hj_le : tenScale j ≤ 10 * t := by
      rcases eq_or_lt_of_le hj_icc.2 with hjk_eq | hlt
      · rw [hjk_eq]; linarith [tenScale_pos k]
      · have hnot : j + 1 ∉ S := fun hin ↦ by
          have := Finset.le_max' S (j + 1) hin; omega
        have hlt' : tenScale (j + 1) < t := by
          by_contra hge
          push Not at hge
          apply hnot
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [hge]⟩
        rw [tenScale_succ j] at hlt'
        linarith
    exact ⟨j, hj_icc.1, hj_icc.2, by linarith [tenScale_pos k], hj_le,
      fun h ↦ absurd h (not_le.mpr ht0)⟩

end SawtoothGeometry

section CoordIsoSnoc

variable {n : ℕ}

@[simp]
lemma horizProj_coordIso_symm_snocCoords {ν : EuclideanSpace ℝ (Fin (n + 1))} (hν : ‖ν‖ = 1)
    (x' : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    horizProj hν ((coordIsoOfUnitVec hν).symm (x'.snocCoords h)) = x' := by
  set w := (coordIsoOfUnitVec hν).symm (x'.snocCoords h)
  have hrec : (coordIsoOfUnitVec hν).symm ((horizProj hν w).snocCoords (vertCoord hν w)) =
      (coordIsoOfUnitVec hν).symm (x'.snocCoords h) :=
    reconstruct_horizProj_vertCoord hν w
  have hsnoc : (horizProj hν w).snocCoords (vertCoord hν w) = x'.snocCoords h :=
    (coordIsoOfUnitVec hν).symm.injective hrec
  ext i
  have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v i.castSucc) hsnoc
  simpa only [EuclideanSpace.snocCoords_castSucc] using hi

@[simp]
lemma vertCoord_coordIso_symm_snocCoords {ν : EuclideanSpace ℝ (Fin (n + 1))} (hν : ‖ν‖ = 1)
    (x' : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    vertCoord hν ((coordIsoOfUnitVec hν).symm (x'.snocCoords h)) = h := by
  set w := (coordIsoOfUnitVec hν).symm (x'.snocCoords h)
  have hrec : (coordIsoOfUnitVec hν).symm ((horizProj hν w).snocCoords (vertCoord hν w)) =
      (coordIsoOfUnitVec hν).symm (x'.snocCoords h) :=
    reconstruct_horizProj_vertCoord hν w
  have hsnoc : (horizProj hν w).snocCoords (vertCoord hν w) = x'.snocCoords h :=
    (coordIsoOfUnitVec hν).symm.injective hrec
  have hlast := congr_arg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v (Fin.last n)) hsnoc
  simpa only [EuclideanSpace.snocCoords_last] using hlast

end CoordIsoSnoc

end MeasureTheory
