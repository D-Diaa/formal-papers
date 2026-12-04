module

public import PaperLib.Probability.RandomWalk.RandomEnvironment.Regeneration

/-!
# Zero-Measure Escape and Trapping Dichotomies for Nearest-Neighbor RWRE

Building on the half-space Markov factorization of
`PaperLib.Probability.RandomWalk.RandomEnvironment.Regeneration`, this module establishes the
four zero-measure escape and trapping dichotomies for arbitrary nearest-neighbor i.i.d. RWRE on
`ℤ^d` without ellipticity assumptions (Sznitman–Zerner 1999; Zerner 2002; Holmes–Salisbury 2014):

1. **Geometric trial decay** (`annealed_iInter_regenStage_both_ne_top_eq_zero`): whenever
   `ℙ(backtrackTime i = ⊤) ≠ 0`, almost no trajectory reaches infinitely many slab stages and
   fails at every stage.
2. **Escape necessity** (`annealed_coordTransient_eq_zero_of_backtrack_eq_zero`): if
   `ℙ(backtrackTime i = ⊤) = 0`, then directional transience `x n i → +∞` has annealed probability
   `0`.
3. **Unbounded oscillation vanishing** (`annealed_unbounded_not_transient_eq_zero`): if
   `ℙ(backtrackTime i = ⊤) ≠ 0`, then almost every trajectory unbounded above in coordinate `i`
   diverges to `+∞`.
4. **Bounded trapping vanishing and regeneration equivalence**
   (`annealed_transient_firstRegenTime_eq_top_eq_zero`, `annealed_backtrack_top_bounded_eq_zero`,
   `annealed_backtrack_top_firstRegen_top_eq_zero`,
   `annealed_firstRegen_ne_top_not_transient_eq_zero`): when directional transience has positive
   annealed probability, `{firstRegenTime i ≠ ⊤}` agrees `ℙ`-almost everywhere with
   `{Tendsto (fun n ↦ x n i) atTop atTop}` and holds `ℙ`-almost surely on `{backtrackTime i = ⊤}`.

## Main declarations

- `ProbabilityTheory.RWRE.measurableSet_coordTransient`,
  `ProbabilityTheory.RWRE.annealed_iInter_regenStage_both_ne_top_eq_zero`
- `ProbabilityTheory.RWRE.annealed_coordTransient_eq_zero_of_backtrack_eq_zero`,
  `ProbabilityTheory.RWRE.annealed_unbounded_not_transient_eq_zero`,
  `ProbabilityTheory.RWRE.annealed_transient_firstRegenTime_eq_top_eq_zero`,
  `ProbabilityTheory.RWRE.annealed_backtrack_top_bounded_eq_zero`,
  `ProbabilityTheory.RWRE.annealed_backtrack_top_firstRegen_top_eq_zero`,
  `ProbabilityTheory.RWRE.annealed_firstRegen_ne_top_not_transient_eq_zero`,
  `ProbabilityTheory.RWRE.backtrackTime_detOrbit_const`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset Topology

namespace ProbabilityTheory.RWRE

/-- Measurability of directional transience `{x | Tendsto (fun n ↦ x n i) atTop atTop}`. -/
theorem measurableSet_coordTransient {d : ℕ} (i : Fin d) :
    MeasurableSet {x : ℕ → Site d | Tendsto (fun n : ℕ ↦ x n i) atTop atTop} := by
  have heq : {x : ℕ → Site d | Tendsto (fun n : ℕ ↦ x n i) atTop atTop} =
      ⋂ M : ℤ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
        (fun x : ℕ → Site d ↦ x n) ⁻¹' {z : Site d | M ≤ z i} := by
    ext x; simp [Filter.tendsto_atTop_atTop]
  rw [heq]
  refine MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact (measurable_pi_apply n) ((Set.to_countable {z : Site d | M ≤ z i}).measurableSet)

/-- Deterministic witness: along the ballistic orbit in direction `(i, true)`, `backtrackTime i`
is `⊤`. -/
theorem backtrackTime_detOrbit_const {d : ℕ} (i : Fin d) :
    backtrackTime i (detOrbit fun _ : Site d ↦ (i, true)) = ⊤ := by
  let x := detOrbit fun _ : Site d ↦ (i, true)
  have hxcoord : ∀ n : ℕ, x n i = (n : ℤ) := by
    intro n; induction n with
    | zero => simp [x]
    | succ n ih => simp [x, detOrbit_succ, ih]
  change backtrackTime i x = ⊤
  rw [backtrackTime_eq_top_iff]
  intro n; rw [hxcoord 0, hxcoord n]; exact Nat.cast_nonneg n

/-- **Geometric Decay of Failed Slab Regeneration Trials**: whenever `{y | backtrackTime i y = ⊤}`
has nonzero annealed probability, almost no trajectory can reach infinitely many regeneration stages
and fail at every stage. -/
theorem annealed_iInter_regenStage_both_ne_top_eq_zero {d : ℕ} (i : Fin d)
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν] {m₀ : ℤ} (hm₀ : 1 ≤ m₀)
    (hD : annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
      {y | backtrackTime i y = ⊤} ≠ 0) :
    annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
      (⋂ k : ℕ, {x | (regenStage i m₀ k x).1 ≠ ⊤ ∧ (regenStage i m₀ k x).2 ≠ ⊤}) = 0 := by
  let P := annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
  let Dtop : Set (ℕ → Site d) := {y | backtrackTime i y = ⊤}
  have : NeZero d := neZero_of_measure_localEnv ν
  have hD_meas : MeasurableSet Dtop := measurableSet_backtrackTime_eq_top i
  have hD_loc : ∀ ω₁ ω₂ : Env d, (∀ z : Site d, 0 ≤ z i → ω₁ z = ω₂ z) →
      quenchedPathLaw ω₁ Dtop = quenchedPathLaw ω₂ Dtop := fun _ _ hω ↦ by
    simpa [Dtop] using quenchedPathLaw_inter_backtrackTime_eq_top_congr hω MeasurableSet.univ
  have hfact (k : ℕ) :
      P {x | (regenStage i m₀ k x).1 ≠ ⊤ ∧ (regenStage i m₀ k x).2 = ⊤} =
        P {x | (regenStage i m₀ k x).1 ≠ ⊤} * P Dtop := by
    let A (t : ℕ) : Set (ℕ → Site d) :=
      {x | (regenStage i m₀ k x).1 = (t : ℕ∞) ∧ pathDelta t x ∈ Dtop}
    let B (t : ℕ) : Set (ℕ → Site d) := {x | (regenStage i m₀ k x).1 = (t : ℕ∞)}
    have hB_meas (t : ℕ) : MeasurableSet (B t) := measurableSet_regenStage_fst_eq_coe i hm₀ k t
    have hA_meas (t : ℕ) : MeasurableSet (A t) :=
      (hB_meas t).inter ((measurable_pathDelta t) hD_meas)
    have hB_disj : Pairwise fun t₁ t₂ ↦ Disjoint (B t₁) (B t₂) := fun _ _ hne ↦
      Set.disjoint_left.mpr fun _ (hx1 : _ = _) (hx2 : _ = _) ↦
        hne (ENat.natCast_inj.mp (hx1.symm.trans hx2))
    have hA_disj : Pairwise fun t₁ t₂ ↦ Disjoint (A t₁) (A t₂) := fun _ _ hne ↦
      (hB_disj hne).mono (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.1)
    have hA_union : {x | (regenStage i m₀ k x).1 ≠ ⊤ ∧ (regenStage i m₀ k x).2 = ⊤} = ⋃ t, A t := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A, Dtop]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨((regenStage i m₀ k x).1).toNat, (ENat.natCast_toNat h1).symm,
          (regenStage_snd_eq_top_iff_of_fst_eq_coe i m₀ k _ (ENat.natCast_toNat h1).symm).mp h2⟩,
        fun ⟨t, ht, hb⟩ ↦ ⟨ht ▸ ENat.natCast_ne_top t,
          (regenStage_snd_eq_top_iff_of_fst_eq_coe i m₀ k t ht).mpr hb⟩⟩
    have hB_union : {x | (regenStage i m₀ k x).1 ≠ ⊤} = ⋃ t, B t := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, B]
      exact ⟨fun h1 ↦ ⟨((regenStage i m₀ k x).1).toNat, (ENat.natCast_toNat h1).symm⟩,
        fun ⟨t, ht⟩ ↦ ht ▸ ENat.natCast_ne_top t⟩
    rw [hA_union, hB_union, measure_iUnion hA_disj hA_meas, measure_iUnion hB_disj hB_meas,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun t ↦ annealedPathLaw_prefix_inter_of_nonneg_local i ν t
      ((regenStage_props i hm₀ k).1 t)
      (fun x _ hx ↦ ((regenStage_props i hm₀ k).2 t x hx).2.2) hD_meas hD_loc
  set q : ℝ := (P Dtop).toReal
  have hq_pos : 0 < q := ENNReal.toReal_pos hD (measure_ne_top _ _)
  have hq_le : q ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using le_trans (measure_mono (Set.subset_univ _)) (by simp : P Set.univ ≤ 1))
  have hpow (k : ℕ) :
      (P {x | (regenStage i m₀ k x).1 ≠ ⊤ ∧ (regenStage i m₀ k x).2 ≠ ⊤}).toReal ≤
        (1 - q) ^ (k + 1) := by
    have hstep (j : ℕ) :
        (P {x | (regenStage i m₀ j x).1 ≠ ⊤ ∧ (regenStage i m₀ j x).2 ≠ ⊤}).toReal =
          (P {x | (regenStage i m₀ j x).1 ≠ ⊤}).toReal * (1 - q) := by
      let E1 := {x | (regenStage i m₀ j x).1 ≠ ⊤ ∧ (regenStage i m₀ j x).2 = ⊤}
      let E2 := {x | (regenStage i m₀ j x).1 ≠ ⊤ ∧ (regenStage i m₀ j x).2 ≠ ⊤}
      have hE2m : MeasurableSet E2 := measurableSet_regenStage_both_ne_top i hm₀ j
      have hE_union : {x | (regenStage i m₀ j x).1 ≠ ⊤} = E1 ∪ E2 := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, E1, E2]; tauto
      have hE_disj : Disjoint E1 E2 := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
      have hsum : P {x | (regenStage i m₀ j x).1 ≠ ⊤} = P E1 + P E2 := by
        rw [hE_union, measure_union hE_disj hE2m]
      have hsumR :
          (P {x | (regenStage i m₀ j x).1 ≠ ⊤}).toReal = (P E1).toReal + (P E2).toReal := by
        rw [hsum, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      have hE1R : (P E1).toReal = (P {x | (regenStage i m₀ j x).1 ≠ ⊤}).toReal * q := by
        dsimp [E1, q]; rw [hfact j, ENNReal.toReal_mul]
      linarith
    induction k with
    | zero =>
      rw [pow_one, hstep 0]
      have hp0 : (P {x | (regenStage i m₀ 0 x).1 ≠ ⊤}).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa using le_trans (measure_mono (Set.subset_univ _)) (by simp : P Set.univ ≤ 1))
      nlinarith
    | succ k ih =>
      rw [pow_succ, hstep (k + 1)]
      have hsub : {x | (regenStage i m₀ (k + 1) x).1 ≠ ⊤} ⊆
          {x | (regenStage i m₀ k x).1 ≠ ⊤ ∧ (regenStage i m₀ k x).2 ≠ ⊤} := by
        intro x hx
        dsimp only [Set.mem_ofPred_eq] at hx
        cases hr : (regenStage i m₀ k x).2 with
        | top => rw [regenStage_succ_fst_of_snd_eq_top i m₀ k hr] at hx; exact absurd rfl hx
        | coe r =>
          obtain ⟨s, -, hs, -⟩ := (regenStage_snd_eq_coe_iff i m₀ k x r).mp hr
          exact ⟨hs ▸ ENat.natCast_ne_top s, hr ▸ ENat.natCast_ne_top r⟩
      have hmono : (P {x | (regenStage i m₀ (k + 1) x).1 ≠ ⊤}).toReal ≤
          (P {x | (regenStage i m₀ k x).1 ≠ ⊤ ∧ (regenStage i m₀ k x).2 ≠ ⊤}).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      exact mul_le_mul_of_nonneg_right (le_trans hmono ih) (by linarith)
  by_contra hne
  have hpos :
      0 < (P (⋂ k, {x | (regenStage i m₀ k x).1 ≠ ⊤ ∧ (regenStage i m₀ k x).2 ≠ ⊤})).toReal :=
    ENNReal.toReal_pos hne (measure_ne_top _ _)
  have hle_all : ∀ k : ℕ,
      (P (⋂ j, {x | (regenStage i m₀ j x).1 ≠ ⊤ ∧ (regenStage i m₀ j x).2 ≠ ⊤})).toReal ≤
        (1 - q) ^ (k + 1) := fun k ↦
    le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.iInter_subset _ k)))
      (hpow k)
  have htend : Tendsto (fun k : ℕ ↦ (1 - q) ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp
      (tendsto_add_atTop_nat 1)
  exact not_le_of_gt hpos (ge_of_tendsto' htend hle_all)

/-- If `{y | backtrackTime i y = ⊤}` has annealed probability `0`, then directional transience
`x n i → +∞` has annealed probability `0`. -/
theorem annealed_coordTransient_eq_zero_of_backtrack_eq_zero {d : ℕ} (i : Fin d)
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν]
    (h0 : annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
      {y | backtrackTime i y = ⊤} = 0) :
    annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
      {x | Tendsto (fun n : ℕ ↦ x n i) atTop atTop} = 0 := by
  let Q := Measure.infinitePi fun _ : Site d ↦ ν
  let Dtop : Set (ℕ → Site d) := {y | backtrackTime i y = ⊤}
  have hsub : {x : ℕ → Site d | IsNearestNeighborPath x ∧ Tendsto (fun n ↦ x n i) atTop atTop} ⊆
      ⋃ t : ℕ, pathDelta t ⁻¹' Dtop := by
    rintro x ⟨hx0, hxt⟩
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hxt 0
    have hne : (Finset.range (N + 1)).Nonempty := by simp
    obtain ⟨t, ht_mem, ht_min⟩ := Finset.exists_mem_eq_inf' hne fun k ↦ x k i
    rw [Finset.mem_range] at ht_mem
    refine Set.mem_iUnion.mpr ⟨t, (backtrackTime_eq_top_iff i (pathDelta t x)).mpr fun m ↦ ?_⟩
    simp only [pathDelta_apply, Pi.sub_apply, Nat.add_zero, sub_self, le_sub_iff_add_le, zero_add]
    rcases le_or_gt (t + m) N with hle | hgt
    · have hinf := Finset.inf'_le (fun k ↦ x k i)
        (Finset.mem_range.mpr (show t + m < N + 1 by omega))
      rw [ht_min] at hinf; exact hinf
    · have hinf0 := Finset.inf'_le (fun k ↦ x k i)
        (Finset.mem_range.mpr (show 0 < N + 1 by omega))
      rw [ht_min] at hinf0
      have hx0i : x 0 i = 0 := by rw [((isNearestNeighborPath_iff _).mp hx0).1]; rfl
      have hge0 := hN (t + m) (by omega)
      omega
  have h_union_zero : annealedPathLaw Q (⋃ t : ℕ, pathDelta t ⁻¹' Dtop) = 0 :=
    measure_iUnion_null fun t ↦
      annealed_preimage_pathDelta_eq_zero ν t (measurableSet_backtrackTime_eq_top i) h0
  have h_inter_zero : annealedPathLaw Q
      {x | IsNearestNeighborPath x ∧ Tendsto (fun n ↦ x n i) atTop atTop} = 0 :=
    measure_mono_null hsub h_union_zero
  have hnn_null : annealedPathLaw Q {x | ¬ IsNearestNeighborPath x} = 0 :=
    ae_iff.mp (ae_isNearestNeighborPath_annealedPathLaw Q)
  refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null h_inter_zero hnn_null)
  by_cases hnn : IsNearestNeighborPath x
  · exact Or.inl ⟨hnn, hx⟩
  · exact Or.inr hnn

/-- **Unbounded Oscillation Vanishing**: whenever `ℙ(backtrackTime i = ⊤) ≠ 0`, almost no
trajectory can be unbounded above in coordinate `i` without diverging to `+∞`. -/
theorem annealed_unbounded_not_transient_eq_zero {d : ℕ} (i : Fin d)
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν]
    (hD : annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
      {y | backtrackTime i y = ⊤} ≠ 0) :
    annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
      {x | (∀ m : ℤ, ∃ n : ℕ, m ≤ x n i) ∧ ¬ Tendsto (fun n : ℕ ↦ x n i) atTop atTop} = 0 := by
  let Q := Measure.infinitePi fun _ : Site d ↦ ν
  let P := annealedPathLaw Q
  let E (M : ℤ) : Set (ℕ → Site d) :=
    {x | x 0 = 0 ∧ (∀ m : ℤ, ∃ n : ℕ, m ≤ x n i) ∧ ∀ N : ℕ, ∃ n ≥ N, x n i < max M 1}
  have hE_zero (M : ℤ) : P (E M) = 0 := by
    set m₀ : ℤ := max M 1
    have hm₀ : 1 ≤ m₀ := le_max_right M 1
    refine measure_mono_null (fun x ⟨hx0, hunb, hdrop⟩ ↦ ?_)
      (annealed_iInter_regenStage_both_ne_top_eq_zero i ν hm₀ hD)
    rw [Set.mem_iInter]
    intro k
    induction k with
    | zero =>
      have hs : (regenStage i m₀ 0 x).1 ≠ ⊤ := by
        rw [regenStage_zero_fst]
        exact (hitLevel_ne_top_iff i (x 0 i + m₀) x).mpr (hunb _)
      refine ⟨hs, ?_⟩
      set t := ((regenStage i m₀ 0 x).1).toNat
      have ht : (regenStage i m₀ 0 x).1 = (t : ℕ∞) := (ENat.natCast_toNat hs).symm
      rw [ne_eq, regenStage_snd_eq_top_iff_of_fst_eq_coe i m₀ 0 t ht, backtrackTime_eq_top_iff]
      push Not
      obtain ⟨_, hlow, -⟩ := (regenStage_props i hm₀ 0).2 t x ht
      have hx0i : x 0 i = 0 := by rw [hx0]; rfl
      obtain ⟨n, hnt, hnlt⟩ := hdrop t
      refine ⟨n - t, ?_⟩
      simp only [pathDelta_apply, Pi.sub_apply, Nat.add_zero, sub_self,
        show t + (n - t) = n by omega]
      omega
    | succ k ih =>
      obtain ⟨_, hr_ne⟩ := ih
      set r := ((regenStage i m₀ k x).2).toNat
      have hr : (regenStage i m₀ k x).2 = (r : ℕ∞) := (ENat.natCast_toNat hr_ne).symm
      have hs : (regenStage i m₀ (k + 1) x).1 ≠ ⊤ := by
        rw [regenStage_succ_fst_of_snd_eq_coe i m₀ k r hr]
        exact (hitLevel_ne_top_iff i _ x).mpr (hunb _)
      refine ⟨hs, ?_⟩
      set t := ((regenStage i m₀ (k + 1) x).1).toNat
      have ht : (regenStage i m₀ (k + 1) x).1 = (t : ℕ∞) := (ENat.natCast_toNat hs).symm
      rw [ne_eq, regenStage_snd_eq_top_iff_of_fst_eq_coe i m₀ (k + 1) t ht,
        backtrackTime_eq_top_iff]
      push Not
      obtain ⟨_, hlow, -⟩ := (regenStage_props i hm₀ (k + 1)).2 t x ht
      have hx0i : x 0 i = 0 := by rw [hx0]; rfl
      obtain ⟨n, hnt, hnlt⟩ := hdrop t
      refine ⟨n - t, ?_⟩
      simp only [pathDelta_apply, Pi.sub_apply, Nat.add_zero, sub_self,
        show t + (n - t) = n by omega]
      omega
  have h_union_zero : P (⋃ M : ℤ, E M) = 0 := measure_iUnion_null hE_zero
  have h0_null : P {x | ¬ x 0 = 0} = 0 :=
    ae_iff.mp ((ae_isNearestNeighborPath_annealedPathLaw Q).mono fun _ h ↦
      ((isNearestNeighborPath_iff _).mp h).1)
  refine measure_mono_null (fun x ⟨hunb, hnt⟩ ↦ ?_) (measure_union_null h_union_zero h0_null)
  by_cases hx0 : x 0 = 0
  · left
    rw [Filter.tendsto_atTop_atTop] at hnt
    push Not at hnt
    obtain ⟨M, hM⟩ := hnt
    exact Set.mem_iUnion.mpr ⟨M, hx0, hunb, fun N ↦
      let ⟨n, hnN, hnM⟩ := hM N; ⟨n, hnN, lt_of_lt_of_le hnM (le_max_left M 1)⟩⟩
  · exact Or.inr hx0

/-- Almost every directionally transient trajectory (`x n i → +∞`) admits a finite first slab
regeneration time (`firstRegenTime i x ≠ ⊤`). -/
theorem annealed_transient_firstRegenTime_eq_top_eq_zero {d : ℕ} (i : Fin d)
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν] :
    annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
      {x | Tendsto (fun n : ℕ ↦ x n i) atTop atTop ∧ firstRegenTime i x = ⊤} = 0 := by
  let P := annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
  by_cases hD : P {y | backtrackTime i y = ⊤} = 0
  · exact measure_mono_null (fun _ hx ↦ hx.1)
      (annealed_coordTransient_eq_zero_of_backtrack_eq_zero i ν hD)
  · refine measure_mono_null (fun x ⟨hxt, htop⟩ ↦ ?_)
      (annealed_iInter_regenStage_both_ne_top_eq_zero i ν le_rfl hD)
    have hunb : ∀ m : ℤ, ∃ n : ℕ, m ≤ x n i := fun m ↦
      let ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hxt m; ⟨N, hN N le_rfl⟩
    have hall := (firstRegenTime_eq_top_iff i x).mp htop
    rw [Set.mem_iInter]
    intro k
    induction k with
    | zero =>
      have hs : (regenStage i 1 0 x).1 ≠ ⊤ := by
        rw [regenStage_zero_fst]
        exact (hitLevel_ne_top_iff i (x 0 i + 1) x).mpr (hunb _)
      exact ⟨hs, hall 0 hs⟩
    | succ k ih =>
      obtain ⟨_, hr_ne⟩ := ih
      set r := ((regenStage i 1 k x).2).toNat
      have hr : (regenStage i 1 k x).2 = (r : ℕ∞) := (ENat.natCast_toNat hr_ne).symm
      have hs : (regenStage i 1 (k + 1) x).1 ≠ ⊤ := by
        rw [regenStage_succ_fst_of_snd_eq_coe i 1 k r hr]
        exact (hitLevel_ne_top_iff i _ x).mpr (hunb _)
      exact ⟨hs, hall (k + 1) hs⟩

/-- **Bounded Trapping Vanishing**: whenever directional transience has nonzero annealed
probability, almost no trajectory with `backtrackTime i = ⊤` remains bounded above in coordinate
`i`. -/
theorem annealed_backtrack_top_bounded_eq_zero {d : ℕ} (i : Fin d)
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν]
    (hA : annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
      {x | Tendsto (fun n : ℕ ↦ x n i) atTop atTop} ≠ 0) :
    annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
      {x | backtrackTime i x = ⊤ ∧ ¬ ∀ m : ℤ, ∃ n : ℕ, m ≤ x n i} = 0 := by
  have : NeZero d := neZero_of_measure_localEnv ν
  let Q := Measure.infinitePi fun _ : Site d ↦ ν
  let P := annealedPathLaw Q
  let Trap (L : ℕ) : Set (ℕ → Site d) :=
    {y | backtrackTime i y = ⊤ ∧ hitLevel i ((L + 1 : ℕ) : ℤ) y = ⊤}
  have hTrap_zero (L : ℕ) : P (Trap L) = 0 := by
    by_contra hne
    have hTrap_meas : MeasurableSet (Trap L) :=
      (measurableSet_backtrackTime_eq_top i).inter (measurableSet_hitLevel_eq_top i _)
    have hTrap_loc : ∀ ω₁ ω₂ : Env d, (∀ z : Site d, 0 ≤ z i → ω₁ z = ω₂ z) →
        quenchedPathLaw ω₁ (Trap L) = quenchedPathLaw ω₂ (Trap L) := fun _ _ hω ↦ by
      have heq : Trap L =
          {y | hitLevel i ((L + 1 : ℕ) : ℤ) y = ⊤} ∩ {y | backtrackTime i y = ⊤} := by
        ext y; simp [Trap]; tauto
      rw [heq]
      exact quenchedPathLaw_inter_backtrackTime_eq_top_congr hω (measurableSet_hitLevel_eq_top i _)
    let S : ℕ → ℤ := fun k ↦ ((k + 1) * (L + 1) : ℕ)
    have hstep (k : ℕ) :
        (P {x | hitLevel i (S (k + 1)) x ≠ ⊤}).toReal ≤
          (1 - (P (Trap L)).toReal) * (P {x | hitLevel i (S k) x ≠ ⊤}).toReal := by
      let E_trap : Set (ℕ → Site d) :=
        ⋃ t : ℕ, ({x | hitLevel i (S k) x = (t : ℕ∞)} ∩ pathDelta t ⁻¹' Trap L)
      have hEt_meas (t : ℕ) :
          MeasurableSet ({x | hitLevel i (S k) x = (t : ℕ∞)} ∩ pathDelta t ⁻¹' Trap L) :=
        (measurableSet_hitLevel_eq_coe i (S k) t).inter ((measurable_pathDelta t) hTrap_meas)
      have hEt_disj : Pairwise fun t₁ t₂ : ℕ ↦
          Disjoint ({x | hitLevel i (S k) x = (t₁ : ℕ∞)} ∩ pathDelta t₁ ⁻¹' Trap L)
            ({x | hitLevel i (S k) x = (t₂ : ℕ∞)} ∩ pathDelta t₂ ⁻¹' Trap L) := fun _ _ h12 ↦
        Set.disjoint_left.mpr fun _ (hx1 : _ = _ ∧ _) (hx2 : _ = _ ∧ _) ↦
          h12 (ENat.natCast_inj.mp (hx1.1.symm.trans hx2.1))
      have hE_eq : P E_trap = P {x | hitLevel i (S k) x ≠ ⊤} * P (Trap L) := by
        have hhit_u : {x | hitLevel i (S k) x ≠ ⊤} =
            ⋃ t : ℕ, {x | hitLevel i (S k) x = (t : ℕ∞)} := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
          exact ⟨fun h ↦ ⟨(hitLevel i (S k) x).toNat, (ENat.natCast_toNat h).symm⟩,
            fun ⟨t, ht⟩ ↦ ht ▸ ENat.natCast_ne_top t⟩
        rw [measure_iUnion hEt_disj hEt_meas, hhit_u,
          measure_iUnion (fun _ _ h12 ↦ Set.disjoint_left.mpr fun _ (hx1 : _ = _) (hx2 : _ = _) ↦
            h12 (ENat.natCast_inj.mp (hx1.symm.trans hx2))) (measurableSet_hitLevel_eq_coe i (S k)),
          ← ENNReal.tsum_mul_right]
        refine tsum_congr fun t ↦ annealedPathLaw_prefix_inter_of_nonneg_local i ν t
          (fun _ _ hxy ↦ hitLevel_prefix_congr i (S k) t hxy)
          (fun x _ hx j hj ↦ lt_of_lt_of_le (((hitLevel_eq_coe_iff i (S k) x t).mp hx).2 j hj)
            ((hitLevel_eq_coe_iff i (S k) x t).mp hx).1)
          hTrap_meas hTrap_loc
      have hS_mono : S k ≤ S (k + 1) := by
        dsimp [S]
        exact_mod_cast Nat.mul_le_mul_right (L + 1) (Nat.le_succ (k + 1))
      have hsub_nn : ({x | IsNearestNeighborPath x ∧ hitLevel i (S (k + 1)) x ≠ ⊤} ∪ E_trap) ⊆
          {x | hitLevel i (S k) x ≠ ⊤} ∪ {x | ¬ IsNearestNeighborPath x} := by
        intro x hx
        rcases hx with ⟨_, hhit⟩ | hex
        · left
          obtain ⟨n, hn⟩ := (hitLevel_ne_top_iff i (S (k + 1)) x).mp hhit
          exact (hitLevel_ne_top_iff i (S k) x).mpr ⟨n, le_trans hS_mono hn⟩
        · obtain ⟨t, ht, _⟩ := Set.mem_iUnion.mp hex
          have htx : hitLevel i (S k) x = (t : ℕ∞) := ht
          exact Or.inl (show hitLevel i (S k) x ≠ ⊤ from htx ▸ ENat.natCast_ne_top t)
      have hdisj_nn :
          Disjoint {x | IsNearestNeighborPath x ∧ hitLevel i (S (k + 1)) x ≠ ⊤} E_trap := by
        refine Set.disjoint_left.mpr fun x ⟨hnn, hhit⟩ hex ↦ ?_
        obtain ⟨t, ht, -, hlt_top⟩ := Set.mem_iUnion.mp hex
        obtain ⟨hge, hlt_prev⟩ := (hitLevel_eq_coe_iff i (S k) x t).mp ht
        have hSk_pos : 1 ≤ S k := by
          dsimp [S]
          exact_mod_cast Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos L)
        have ht_pos : 1 ≤ t := by
          by_contra! ht0; interval_cases t
          have hx0i : x 0 i = 0 := by rw [((isNearestNeighborPath_iff _).mp hnn).1]; rfl
          omega
        have hxt_eq : x t i = S k := by
          have hprev := hlt_prev (t - 1) (by omega)
          have hstep1 := abs_sub_coord_le_one_of_isNearestNeighborPath hnn (t - 1) i
          rw [show t - 1 + 1 = t by omega, abs_le] at hstep1; omega
        have hall_lt := (hitLevel_eq_top_iff i ((L + 1 : ℕ) : ℤ) (pathDelta t x)).mp hlt_top
        obtain ⟨n, hn⟩ := (hitLevel_ne_top_iff i (S (k + 1)) x).mp hhit
        rcases lt_or_ge n t with hnt | htn
        · have h1 := hlt_prev n hnt
          omega
        · have h2 := hall_lt (n - t)
          simp only [pathDelta_apply, Pi.sub_apply, show t + (n - t) = n by omega, hxt_eq] at h2
          have hSeq : S (k + 1) = S k + ((L + 1 : ℕ) : ℤ) := by
            simp only [S, ← Nat.cast_add, add_one_mul]
          omega
      have hnn0 : P {x | ¬ IsNearestNeighborPath x} = 0 :=
        ae_iff.mp (ae_isNearestNeighborPath_annealedPathLaw Q)
      have h_eq1 : P {x | IsNearestNeighborPath x ∧ hitLevel i (S (k + 1)) x ≠ ⊤} =
          P {x | hitLevel i (S (k + 1)) x ≠ ⊤} := by
        refine le_antisymm (measure_mono fun _ hx ↦ hx.2) ?_
        calc P {x | hitLevel i (S (k + 1)) x ≠ ⊤}
            ≤ P ({x | IsNearestNeighborPath x ∧ hitLevel i (S (k + 1)) x ≠ ⊤} ∪
                {x | ¬ IsNearestNeighborPath x}) :=
              measure_mono fun x hx ↦ by by_cases h : IsNearestNeighborPath x <;> tauto
          _ ≤ P {x | IsNearestNeighborPath x ∧ hitLevel i (S (k + 1)) x ≠ ⊤} + 0 := by
              rw [← hnn0]; exact measure_union_le _ _
          _ = _ := add_zero _
      have hle_sum : P {x | hitLevel i (S (k + 1)) x ≠ ⊤} + P E_trap ≤
          P {x | hitLevel i (S k) x ≠ ⊤} := by
        rw [← h_eq1, ← measure_union hdisj_nn (MeasurableSet.iUnion hEt_meas)]
        calc P ({x | IsNearestNeighborPath x ∧ hitLevel i (S (k + 1)) x ≠ ⊤} ∪ E_trap)
            ≤ P ({x | hitLevel i (S k) x ≠ ⊤} ∪ {x | ¬ IsNearestNeighborPath x}) :=
              measure_mono hsub_nn
          _ ≤ P {x | hitLevel i (S k) x ≠ ⊤} + P {x | ¬ IsNearestNeighborPath x} :=
              measure_union_le _ _
          _ = P {x | hitLevel i (S k) x ≠ ⊤} := by rw [hnn0, add_zero]
      have hleR := ENNReal.toReal_mono (measure_ne_top _ _) hle_sum
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hE_eq,
        ENNReal.toReal_mul] at hleR
      linarith
    have hpow (k : ℕ) :
        (P {x | hitLevel i (S k) x ≠ ⊤}).toReal ≤ (1 - (P (Trap L)).toReal) ^ k := by
      induction k with
      | zero =>
        simp only [pow_zero]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa using le_trans (measure_mono (Set.subset_univ _)) (by simp : P Set.univ ≤ 1))
      | succ k ih =>
        rw [pow_succ']
        have hnn : 0 ≤ 1 - (P (Trap L)).toReal := by
          have h1 : (P (Trap L)).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
            (by simpa using le_trans (measure_mono (Set.subset_univ _)) (by simp : P Set.univ ≤ 1))
          linarith
        exact le_trans (hstep k) (mul_le_mul_of_nonneg_left ih hnn)
    have hA_pos : 0 < (P {x | Tendsto (fun n ↦ x n i) atTop atTop}).toReal :=
      ENNReal.toReal_pos hA (measure_ne_top _ _)
    have hq_pos : 0 < (P (Trap L)).toReal := ENNReal.toReal_pos hne (measure_ne_top _ _)
    have hq_le : (P (Trap L)).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using le_trans (measure_mono (Set.subset_univ _)) (by simp : P Set.univ ≤ 1))
    have hle_A (k : ℕ) :
        (P {x | Tendsto (fun n ↦ x n i) atTop atTop}).toReal ≤ (1 - (P (Trap L)).toReal) ^ k := by
      refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx ↦ ?_))
        (hpow k)
      obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hx (S k)
      exact (hitLevel_ne_top_iff i (S k) x).mpr ⟨N, hN N le_rfl⟩
    exact not_le_of_gt hA_pos (ge_of_tendsto'
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)) hle_A)
  have hsub : {x : ℕ → Site d | backtrackTime i x = ⊤ ∧ ¬ ∀ m : ℤ, ∃ n : ℕ, m ≤ x n i} ⊆
      ⋃ L : ℕ, Trap L := by
    rintro x ⟨hbt, hnb⟩
    push Not at hnb
    obtain ⟨m, hm⟩ := hnb
    refine Set.mem_iUnion.mpr ⟨m.toNat, hbt, (hitLevel_eq_top_iff i _ x).mpr fun n ↦ ?_⟩
    have h1 := hm n; omega
  exact measure_mono_null hsub (measure_iUnion_null hTrap_zero)

/-- When directional transience has positive annealed probability, almost every trajectory with
`backtrackTime i = ⊤` admits a finite first slab regeneration time. -/
theorem annealed_backtrack_top_firstRegen_top_eq_zero {d : ℕ} (i : Fin d)
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν]
    (hA : annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
      {x | Tendsto (fun n : ℕ ↦ x n i) atTop atTop} ≠ 0) :
    annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
      {x | backtrackTime i x = ⊤ ∧ firstRegenTime i x = ⊤} = 0 := by
  let P := annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
  have hD : P {y | backtrackTime i y = ⊤} ≠ 0 := fun h0 ↦
    hA (annealed_coordTransient_eq_zero_of_backtrack_eq_zero i ν h0)
  have h1 := annealed_backtrack_top_bounded_eq_zero i ν hA
  have h2 := annealed_unbounded_not_transient_eq_zero i ν hD
  have h3 := annealed_transient_firstRegenTime_eq_top_eq_zero i ν
  refine measure_mono_null (fun x ⟨hbt, htop⟩ ↦ ?_)
    (measure_union_null (measure_union_null h1 h2) h3)
  by_cases hunb : ∀ m : ℤ, ∃ n : ℕ, m ≤ x n i
  · by_cases htr : Tendsto (fun n : ℕ ↦ x n i) atTop atTop
    · exact Or.inr ⟨htr, htop⟩
    · exact Or.inl (Or.inr ⟨hunb, htr⟩)
  · exact Or.inl (Or.inl ⟨hbt, hunb⟩)

/-- When directional transience has positive annealed probability, almost every trajectory with a
finite first slab regeneration time is directionally transient (`x n i → +∞`). -/
theorem annealed_firstRegen_ne_top_not_transient_eq_zero {d : ℕ} (i : Fin d)
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν]
    (hA : annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
      {x | Tendsto (fun n : ℕ ↦ x n i) atTop atTop} ≠ 0) :
    annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
      {x | firstRegenTime i x ≠ ⊤ ∧ ¬ Tendsto (fun n : ℕ ↦ x n i) atTop atTop} = 0 := by
  let P := annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
  have hD : P {y | backtrackTime i y = ⊤} ≠ 0 := fun h0 ↦
    hA (annealed_coordTransient_eq_zero_of_backtrack_eq_zero i ν h0)
  let Bnd : Set (ℕ → Site d) :=
    {y | backtrackTime i y = ⊤ ∧ ¬ ∀ m : ℤ, ∃ n : ℕ, m ≤ y n i}
  have hBnd_meas : MeasurableSet Bnd := by
    have heq : Bnd = {y | backtrackTime i y = ⊤} ∩
        (⋂ m : ℤ, {y | hitLevel i m y ≠ ⊤})ᶜ := by
      ext y; simp [Bnd, hitLevel_ne_top_iff]
    rw [heq]
    exact (measurableSet_backtrackTime_eq_top i).inter
      (MeasurableSet.iInter fun m ↦ measurableSet_hitLevel_ne_top i m).compl
  have hBnd_zero : P (⋃ t : ℕ, pathDelta t ⁻¹' Bnd) = 0 :=
    measure_iUnion_null fun t ↦ annealed_preimage_pathDelta_eq_zero ν t hBnd_meas
      (annealed_backtrack_top_bounded_eq_zero i ν hA)
  have hunb_zero := annealed_unbounded_not_transient_eq_zero i ν hD
  refine measure_mono_null (fun x ⟨hfin, hnt⟩ ↦ ?_) (measure_union_null hunb_zero hBnd_zero)
  by_cases hunb : ∀ m : ℤ, ∃ n : ℕ, m ≤ x n i
  · exact Or.inl ⟨hunb, hnt⟩
  · right
    set t := (firstRegenTime i x).toNat
    have ht : firstRegenTime i x = (t : ℕ∞) := (ENat.natCast_toNat hfin).symm
    obtain ⟨_, _, hbt⟩ := (firstRegenTime_eq_coe_iff i x t).mp ht
    refine Set.mem_iUnion.mpr ⟨t, hbt, fun hall ↦ hunb fun m ↦ ?_⟩
    obtain ⟨n, hn⟩ := hall (m - x t i)
    exact ⟨t + n, by simp only [pathDelta_apply, Pi.sub_apply] at hn; omega⟩

end ProbabilityTheory.RWRE

end

end
