module

public import PaperLib.Probability.ContactProcessPhaseTransition.TreeCriticalExtinction

/-!
# Metric Ball Localization and Exponential-Decay Local Extinction on Trees

This module establishes metric-ball and horocycle-height bounds on
`SimpleGraph.regularTreeBranchGraph k`, finite-ball localization limits for root occupancy and
survival, and the exponential-decay criterion for local extinction:

1. **Metric balls & horocycle height bounds**
   (`SimpleGraph.treeClosedBall_mono`, `SimpleGraph.abs_treeHorHeight_le_dist`,
   `SimpleGraph.zpow_treeHorHeight_le_inv_pow_dist`,
   `SimpleGraph.sum_card_neighbor_inter_eq_two_mul_parent`).
2. **Finite-ball localization limits**
   (`ProbabilityTheory.exists_treeClosedBall_hasOpenPath`,
   `ProbabilityTheory.tendsto_contactSemigroup_ball_rootOcc`,
   `ProbabilityTheory.contactSemigroup_ball_surv_le`).
3. **Exponential-decay criterion for local extinction**
   (`ProbabilityTheory.contactLocalTheta_eq_zero_of_exp_decay`,
   `ProbabilityTheory.le_contactStrongCritRate_of_exp_decay`):
   if $\mathbb{P}(o \in \xi_t^{\{o\}}) \le C e^{-\delta t}$ for all $t \ge 0$ ($\delta > 0$), then
   local survival at $o$ has probability $0$ (proved via recovery-stream masking on half-integer
   intervals $[m/2, (m+1)/2]$ and Borel–Cantelli).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph Set Function TauCeti.Probability
open scoped ENNReal NNReal Topology BigOperators

namespace SimpleGraph

/-! ### Metric balls and horocycle height bounds -/

section TreeMetricHorocycle

/-- Monotonicity of `treeClosedBall k u` in the radius. -/
theorem treeClosedBall_mono {k : ℕ} {u : RegularTreeBranch k} {R₁ R₂ : ℕ}
    (h : R₁ ≤ R₂) :
    treeClosedBall k u R₁ ⊆ treeClosedBall k u R₂ := fun _ hv ↦
  mem_treeClosedBall_iff.mpr ((mem_treeClosedBall_iff.mp hv).trans h)

/-- The base vertex belongs to `treeClosedBall k .base R` for every `R`. -/
theorem base_mem_treeClosedBall (k R : ℕ) :
    RegularTreeBranch.base ∈ treeClosedBall k .base R := by
  rw [mem_treeClosedBall_iff, SimpleGraph.dist_self]
  exact Nat.zero_le R

/-- Adjacent vertices in `regularTreeBranchGraph k` ($k \ge 1$) differ in `treeHorHeight` by $1$.
-/
theorem abs_sub_treeHorHeight_of_adj {k : ℕ} (hk : 1 ≤ k) {u v : RegularTreeBranch k}
    (h : (regularTreeBranchGraph k).Adj u v) :
    |treeHorHeight v - treeHorHeight u| = 1 := by
  rcases (regularTreeBranchGraph_adj_iff_treeHorParent hk).mp h with rfl | rfl
  · rw [treeHorHeight_treeHorParent]
    norm_num
  · rw [treeHorHeight_treeHorParent]
    norm_num

/-- Along any walk in `regularTreeBranchGraph k` ($k \ge 1$), the change in `treeHorHeight` is
bounded by the walk length. -/
theorem abs_sub_treeHorHeight_le_walk_length {k : ℕ} (hk : 1 ≤ k) {u v : RegularTreeBranch k}
    (p : (regularTreeBranchGraph k).Walk u v) :
    |treeHorHeight v - treeHorHeight u| ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have hstep := abs_sub_treeHorHeight_of_adj hk hab
    have htri : |treeHorHeight c - treeHorHeight a| ≤
        |treeHorHeight c - treeHorHeight b| + |treeHorHeight b - treeHorHeight a| := by
      have heq : treeHorHeight c - treeHorHeight a =
          (treeHorHeight c - treeHorHeight b) + (treeHorHeight b - treeHorHeight a) := by ring
      rw [heq]
      exact abs_add_le _ _
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- The horocycle height `|treeHorHeight x|` is bounded by the graph distance from `.base`. -/
theorem abs_treeHorHeight_le_dist {k : ℕ} (hk : 1 ≤ k) (x : RegularTreeBranch k) :
    |treeHorHeight x| ≤ ((regularTreeBranchGraph k).dist .base x : ℤ) := by
  have hconn : (regularTreeBranchGraph k).Connected := connected_regularTreeGraph (k + 1)
  obtain ⟨p, hp⟩ := (hconn .base x).exists_walk_length_eq_dist
  have h := abs_sub_treeHorHeight_le_walk_length hk p
  rw [treeHorHeight_base, sub_zero, hp] at h
  exact h

/-- For $0 < r \le 1$, the horocycle weight $r^{\ell(x)}$ is bounded by
$(r^{-1})^{\mathrm{dist}(o, x)}$. -/
theorem zpow_treeHorHeight_le_inv_pow_dist {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) (x : RegularTreeBranch k) :
    r ^ treeHorHeight x ≤ r⁻¹ ^ (regularTreeBranchGraph k).dist .base x := by
  have habs := abs_treeHorHeight_le_dist hk x
  have hneg : -((regularTreeBranchGraph k).dist .base x : ℤ) ≤ treeHorHeight x :=
    (abs_le.mp habs).1
  have h1 : r ^ treeHorHeight x ≤ r ^ (-((regularTreeBranchGraph k).dist .base x : ℤ)) :=
    zpow_le_zpow_right_of_le_one₀ hr0 hr1 hneg
  rwa [zpow_neg, zpow_natCast, ← inv_pow] at h1

/-- Horocycle double-counting identity: for any finite set `A` in `regularTreeBranchGraph k`
($k \ge 1$), the number of internal directed edges `(u, v)` with `u ∈ A` and `v ∈ A` is twice the
number of `u ∈ A` whose horocycle parent lies in `A`. -/
theorem sum_card_neighbor_inter_eq_two_mul_parent {k : ℕ} (hk : 1 ≤ k)
    (A : Finset (RegularTreeBranch k)) :
    ∑ u ∈ A, ((regularTreeBranchGraph k).neighborFinset u ∩ A).card =
      2 * (A.filter fun u ↦ treeHorParent hk u ∈ A).card := by
  have hsplit (u : RegularTreeBranch k) :
      ((regularTreeBranchGraph k).neighborFinset u ∩ A).card =
        (if treeHorParent hk u ∈ A then 1 else 0) +
          (Finset.univ.filter fun c : Fin k ↦ treeHorChild u c ∈ A).card := by
    rw [neighborFinset_regularTreeBranchGraph_eq_hor hk u]
    have hnot : treeHorParent hk u ∉ Finset.univ.image (treeHorChild u) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro c hc
      exact treeHorParent_ne_treeHorChild hk u c hc.symm
    have hch_eq : (Finset.univ.image (treeHorChild u)) ∩ A =
        (Finset.univ.filter fun c : Fin k ↦ treeHorChild u c ∈ A).image (treeHorChild u) := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨⟨c, rfl⟩, hy⟩
        exact ⟨c, hy, rfl⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨⟨c, rfl⟩, hc⟩
    have hch : ((Finset.univ.image (treeHorChild u)) ∩ A).card =
        (Finset.univ.filter fun c : Fin k ↦ treeHorChild u c ∈ A).card := by
      rw [hch_eq, Finset.card_image_of_injective _ (injective_treeHorChild u)]
    by_cases hp : treeHorParent hk u ∈ A
    · rw [Finset.insert_inter_of_mem hp, Finset.card_insert_of_notMem
        (fun h ↦ hnot (Finset.mem_inter.mp h).1), hch]
      simp [hp, add_comm]
    · rw [Finset.insert_inter_of_notMem hp, hch]
      simp [hp]
  have hchild_sum :
      ∑ u ∈ A, (Finset.univ.filter fun c : Fin k ↦ treeHorChild u c ∈ A).card =
        (A.filter fun v ↦ treeHorParent hk v ∈ A).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ treeHorChild p.1 p.2) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.2, by rw [treeHorParent_treeHorChild]; exact hp.1⟩
    · intro p₁ _ p₂ _ hEq
      have h1 : p₁.1 = p₂.1 := by
        have hp := congrArg (treeHorParent hk) hEq
        simpa only [treeHorParent_treeHorChild] using hp
      rcases p₁ with ⟨u₁, c₁⟩
      rcases p₂ with ⟨u₂, c₂⟩
      dsimp only at h1 hEq
      subst h1
      have h2 := injective_treeHorChild u₁ hEq
      subst h2
      rfl
    · intro v hv
      simp only [Finset.mem_filter] at hv
      obtain ⟨c, hc⟩ := (treeHorParent_eq_iff hk (treeHorParent hk v) v).mp rfl
      refine ⟨⟨treeHorParent hk v, c⟩, ?_, hc.symm⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hv.2, hc ▸ hv.1⟩
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.card_filter, hchild_sum, two_mul]

end TreeMetricHorocycle

end SimpleGraph

namespace ProbabilityTheory

/-! ### Path localization in metric balls and ball-measure limits -/

section TreeBallLocalization

/-- Every open path in `regularTreeBranchGraph k` is contained in `treeClosedBall k .base R` for
some `R`. -/
theorem exists_treeClosedBall_hasOpenPath {k : ℕ} {env : HarrisEnv (RegularTreeBranch k)}
    {rate s t : ℝ} {u v : RegularTreeBranch k}
    (hp : env.HasOpenPath (regularTreeBranchGraph k) rate s u t v) :
    ∃ R : ℕ, env.HasOpenPath
      ((regularTreeBranchGraph k).subgraphOn (treeClosedBall k .base R : Set _))
      rate s u t v := by
  induction hp with
  | @residence a b x hab hfree =>
    exact ⟨(regularTreeBranchGraph k).dist .base x, .residence hab hfree⟩
  | @arrowStep a τ b x y z haτ hτb hfree harr _ ih =>
    obtain ⟨R', hR'⟩ := ih
    let dx := (regularTreeBranchGraph k).dist .base x
    let dy := (regularTreeBranchGraph k).dist .base y
    let R := max R' (max dx dy)
    refine ⟨R, .arrowStep haτ hτb hfree ⟨?_, harr.2⟩ ?_⟩
    · refine ⟨?_, ?_, harr.1⟩
      · exact Finset.mem_coe.mpr (mem_treeClosedBall_iff.mpr
          ((le_max_left dx dy).trans (le_max_right R' _)))
      · exact Finset.mem_coe.mpr (mem_treeClosedBall_iff.mpr
          ((le_max_right dx dy).trans (le_max_right R' _)))
    · refine hR'.mono (subgraphOn_mono _ ?_) le_rfl
      exact Finset.coe_subset.mpr (treeClosedBall_mono (le_max_left R' _))

/-- Finite-ball root-occupancy probability converges to the infinite-tree root-occupancy
probability as the radius `R → ∞`. -/
theorem tendsto_contactSemigroup_ball_rootOcc {k : ℕ} {rate t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun R : ℕ ↦
        let B := treeClosedBall k .base R
        let H := (regularTreeBranchGraph k).induce (B : Set (RegularTreeBranch k))
        let oR : ↥(B : Set (RegularTreeBranch k)) :=
          ⟨RegularTreeBranch.base, Finset.mem_coe.mpr (base_mem_treeClosedBall k R)⟩
        contactSemigroup H rate t (fun η ↦ if oR ∈ η then (1 : ℝ) else 0) {oR})
      atTop
      (𝓝 ((contactGraphicalMeasure (RegularTreeBranch k)).real
        {ω | RegularTreeBranch.base ∈
          (canonicalHarrisEnv rate ω).infectedSet (regularTreeBranchGraph k) rate {.base} t}))
    := by
  classical
  let T := regularTreeBranchGraph k
  let μ := contactGraphicalMeasure (RegularTreeBranch k)
  let E (R : ℕ) : Set (ContactGraphicalSample (RegularTreeBranch k)) :=
    {ω | RegularTreeBranch.base ∈ (canonicalHarrisEnv rate ω).infectedSet
      (T.subgraphOn (treeClosedBall k .base R : Set (RegularTreeBranch k))) rate {.base} t}
  have hE_eq (R : ℕ) :
      (let B := treeClosedBall k .base R
       let H := T.induce (B : Set (RegularTreeBranch k))
       let oR : ↥(B : Set (RegularTreeBranch k)) :=
         ⟨RegularTreeBranch.base, Finset.mem_coe.mpr (base_mem_treeClosedBall k R)⟩
       contactSemigroup H rate t (fun η ↦ if oR ∈ η then (1 : ℝ) else 0) {oR}) =
      μ.real (E R) := by
    dsimp only
    let B := treeClosedBall k .base R
    let H := T.induce (B : Set (RegularTreeBranch k))
    let oR : ↥(B : Set (RegularTreeBranch k)) :=
      ⟨RegularTreeBranch.base, Finset.mem_coe.mpr (base_mem_treeClosedBall k R)⟩
    let obs : Finset ↥(B : Set (RegularTreeBranch k)) → ℝ := fun η ↦ if oR ∈ η then 1 else 0
    rw [← integral_canonicalHarrisEnv_eq_contactSemigroup H rate obs {oR} ht]
    let S' : Set (ContactGraphicalSample ↥(B : Set (RegularTreeBranch k))) :=
      {ω' | oR ∈ (canonicalHarrisEnv rate ω').infectedSet H rate (({oR} : Finset _) : Set _) t}
    have hS'_meas : MeasurableSet S' :=
      measurableSet_mem_infectedSet H rate _ oR measurable_const
    have hfun : (fun ω' : ContactGraphicalSample ↥(B : Set (RegularTreeBranch k)) ↦
        obs (Finset.univ.filter fun x ↦
          @decide (x ∈ (canonicalHarrisEnv rate ω').infectedSet H rate
            (({oR} : Finset _) : Set _) t) (Classical.propDecidable _))) =
        S'.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω'
      rw [Set.indicator_apply]
      by_cases hω' : oR ∈ (canonicalHarrisEnv rate ω').infectedSet H rate
          (({oR} : Finset _) : Set _) t
      · simp only [obs, S', mem_ofPred_eq, hω', Finset.mem_filter, Finset.mem_univ, true_and,
          decide_true, ↓reduceIte]
      · simp only [obs, S', mem_ofPred_eq, hω', Finset.mem_filter, Finset.mem_univ, true_and,
          decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hfun, integral_indicator_const _ hS'_meas, smul_eq_mul, mul_one]
    have hpre :
        comapGraphicalSample
          (Subtype.val : ↥(B : Set (RegularTreeBranch k)) → RegularTreeBranch k) ⁻¹' S' =
        E R := by
      ext ω
      simp only [S', E, mem_preimage, mem_ofPred_eq, Finset.coe_singleton,
        HarrisEnv.mem_infectedSet, Set.mem_singleton_iff, exists_eq_left]
      exact (hasOpenPath_subgraphOn_iff_induce T (B : Set (RegularTreeBranch k)) rate 0 t
        (Finset.mem_coe.mpr (base_mem_treeClosedBall k R))
        (Finset.mem_coe.mpr (base_mem_treeClosedBall k R)) ω).symm
    rw [← (measurePreserving_comapGraphicalSample Subtype.val_injective).measureReal_preimage
      hS'_meas.nullMeasurableSet, hpre]
  have hE_mono : Monotone E := fun R₁ R₂ hR ω ⟨u, hu, hp⟩ ↦
    ⟨u, hu, hp.mono (subgraphOn_mono _ (Finset.coe_subset.mpr (treeClosedBall_mono hR))) le_rfl⟩
  have hE_union : (⋃ R : ℕ, E R) =
      {ω | RegularTreeBranch.base ∈
        (canonicalHarrisEnv rate ω).infectedSet T rate {.base} t} := by
    ext ω
    simp only [Set.mem_iUnion, E, mem_ofPred_eq, HarrisEnv.mem_infectedSet, Set.mem_singleton_iff,
      exists_eq_left]
    constructor
    · rintro ⟨R, hp⟩
      exact hp.mono (subgraphOn_le _ _) le_rfl
    · intro hp
      exact exists_treeClosedBall_hasOpenPath hp
  have hfun_eq : (fun R : ℕ ↦
      let B := treeClosedBall k .base R
      let H := T.induce (B : Set (RegularTreeBranch k))
      let oR : ↥(B : Set (RegularTreeBranch k)) :=
        ⟨RegularTreeBranch.base, Finset.mem_coe.mpr (base_mem_treeClosedBall k R)⟩
      contactSemigroup H rate t (fun η ↦ if oR ∈ η then (1 : ℝ) else 0) {oR}) =
      fun R : ℕ ↦ (μ (E R)).toReal := funext fun R ↦ by
    rw [hE_eq R, measureReal_def]
  rw [hfun_eq, measureReal_def, ← hE_union]
  exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
    (tendsto_measure_iUnion_atTop hE_mono)

/-- Finite-ball survival probability is bounded above by the infinite-tree survival probability at
every time `t ≥ 0`. -/
theorem contactSemigroup_ball_surv_le {k : ℕ} (R : ℕ) {rate t : ℝ} (ht : 0 ≤ t) :
    let B := treeClosedBall k .base R
    let H := (regularTreeBranchGraph k).induce (B : Set (RegularTreeBranch k))
    let oR : ↥(B : Set (RegularTreeBranch k)) :=
      ⟨RegularTreeBranch.base, Finset.mem_coe.mpr (base_mem_treeClosedBall k R)⟩
    contactSemigroup H rate t contactSurvObs {oR} ≤
      (contactGraphicalMeasure (RegularTreeBranch k)).real
        {ω | ((canonicalHarrisEnv rate ω).infectedSet
          (regularTreeBranchGraph k) rate {.base} t).Nonempty} := by
  dsimp only
  let B := treeClosedBall k .base R
  let T := regularTreeBranchGraph k
  let H := T.induce (B : Set (RegularTreeBranch k))
  let oR : ↥(B : Set (RegularTreeBranch k)) :=
    ⟨RegularTreeBranch.base, Finset.mem_coe.mpr (base_mem_treeClosedBall k R)⟩
  rw [← contactGraphicalMeasure_real_nonempty_infectedSet_eq_contactSemigroup H rate {oR} ht]
  let S' : Set (ContactGraphicalSample ↥(B : Set (RegularTreeBranch k))) :=
    {ω' | ((canonicalHarrisEnv rate ω').infectedSet H rate
      (({oR} : Finset _) : Set _) t).Nonempty}
  have hS'_meas : MeasurableSet S' :=
    measurableSet_nonempty_infectedSet H rate _ measurable_const
  rw [← (measurePreserving_comapGraphicalSample
    (Subtype.val_injective (p := fun x ↦ x ∈ (B : Set (RegularTreeBranch k)))))
      |>.measureReal_preimage hS'_meas.nullMeasurableSet]
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [S', mem_preimage, mem_ofPred_eq, Finset.coe_singleton, Set.Nonempty,
    HarrisEnv.mem_infectedSet, Set.mem_singleton_iff, exists_eq_left] at hω ⊢
  obtain ⟨x, hx⟩ := hω
  have hsub := (hasOpenPath_subgraphOn_iff_induce T (B : Set (RegularTreeBranch k)) rate 0 t
    (Finset.mem_coe.mpr (base_mem_treeClosedBall k R)) x.2 ω).mpr hx
  exact ⟨x.1, hsub.mono (subgraphOn_le _ _) le_rfl⟩

end TreeBallLocalization

/-! ### Exponential-decay criterion for local extinction -/

section LocalExtinctionOfExpDecay

private lemma streamPartialSum_eq_sum (n : ℕ) (w : ℕ → ℝ) :
    streamPartialSum n w = ∑ j ∈ Finset.range n, max (w j) 0 := by
  induction n with
  | zero => rw [streamPartialSum_zero, Finset.range_zero, Finset.sum_empty]
  | succ m ih => rw [streamPartialSum_succ, Finset.sum_range_succ, ih]

private lemma mem_recoveries_streamBefore_of_le {a : ℝ≥0} {τ : ℝ} (hτ : τ < (a : ℝ) + 1)
    {w : ℕ → ℝ} (hlim : Tendsto (fun n ↦ arrival streamCoord n w) atTop atTop) :
    (∃ n : ℕ, streamArrival 1 n (streamBefore a w) = τ) →
      (∃ n : ℕ, streamArrival 1 n w = τ) ∧ τ ≤ (a : ℝ) := by
  rintro ⟨n, hn⟩
  let N := renewalCountNat streamCoord a w
  rw [streamArrival_def, ite_eq_left one_pos, div_one] at hn
  by_cases hlt : n < N
  · have hpart : streamPartialSum (n + 1) (streamBefore a w) = streamPartialSum (n + 1) w := by
      rw [streamPartialSum_eq_sum, streamPartialSum_eq_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjN : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) hlt
      simp only [streamBefore_apply, N, hjN, ↓reduceIte, streamCoord_apply, Real.coe_toNNReal']
      exact max_eq_left (le_max_right _ 0)
    have hle : (arrival streamCoord (n + 1) w : ℝ) ≤ (a : ℝ) := by
      exact_mod_cast (le_renewalCountNat_iff hlim).mp (Nat.succ_le_of_lt hlt)
    rw [coe_arrival_streamCoord] at hle
    refine ⟨⟨n, ?_⟩, ?_⟩
    · rw [streamArrival_def, ite_eq_left one_pos, div_one, ← hpart]; exact hn
    · linarith
  · have hge : (a : ℝ) + 1 ≤ streamPartialSum (n + 1) (streamBefore a w) := by
      rw [streamPartialSum_eq_sum]
      have hmem : N ∈ Finset.range (n + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hlt))
      have hle := Finset.single_le_sum (f := fun j ↦ max (streamBefore a w j) 0)
        (fun _ _ ↦ le_max_right _ 0) hmem
      have hval : streamBefore a w N = (a : ℝ) + 1 := by simp [streamBefore_apply, N]
      rw [hval] at hle
      exact (le_max_left _ _).trans hle
    linarith

private lemma not_mem_recoveries_of_streamRestart_gt {a : ℝ≥0} {δ τ : ℝ}
    (hτ1 : (a : ℝ) < τ) (hτ2 : τ ≤ (a : ℝ) + δ) {w : ℕ → ℝ}
    (hlim : Tendsto (fun n ↦ arrival streamCoord n w) atTop atTop)
    (hrest : δ < streamRestart a w 0) :
    ∀ n : ℕ, streamArrival 1 n w ≠ τ := by
  intro n hn
  let N := renewalCountNat streamCoord a w
  rw [streamArrival_def, ite_eq_left one_pos, div_one] at hn
  by_cases hlt : n < N
  · have hle : (arrival streamCoord (n + 1) w : ℝ) ≤ (a : ℝ) := by
      exact_mod_cast (le_renewalCountNat_iff hlim).mp (Nat.succ_le_of_lt hlt)
    rw [coe_arrival_streamCoord] at hle
    linarith
  · have hN_le : N ≤ n := not_lt.mp hlt
    have hadd := congrArg NNReal.toReal (add_arrival_renewalRestart hlim a 0)
    simp only [NNReal.coe_add, add_zero, coe_arrival_streamCoord] at hadd
    have hfirst :
        arrival (renewalRestart streamCoord a) 1 w = renewalRestart streamCoord a 0 w := by
      simp [arrival_def]
    rw [hfirst] at hadd
    have hmon : streamPartialSum (N + 1) w ≤ streamPartialSum (n + 1) w :=
      monotone_streamPartialSum w (Nat.succ_le_succ hN_le)
    have h0 : (renewalRestart streamCoord a 0 w : ℝ) = streamRestart a w 0 := rfl
    linarith

/-- **Exponential-decay criterion for local extinction**: on any countable graph `G`, if
$\mathbb{P}(o \in \xi_t^{\{o\}}) \le C e^{-\delta t}$ for all $t \ge 0$ with $\delta > 0$, then
`contactLocalTheta G rate {o} o = 0`. -/
theorem contactLocalTheta_eq_zero_of_exp_decay {V : Type*} [Countable V]
    (G : SimpleGraph V) (o : V) {rate C δ : ℝ} (hr : 0 < rate) (hδ : 0 < δ)
    (hdec : ∀ t : ℝ, 0 ≤ t →
      (contactGraphicalMeasure V).real
        {ω | o ∈ (canonicalHarrisEnv rate ω).infectedSet G rate {o} t} ≤
        C * Real.exp (-δ * t)) :
    contactLocalTheta G rate {o} o = 0 := by
  classical
  let μ := contactGraphicalMeasure V
  let a (m : ℕ) : ℝ≥0 := (m : ℝ≥0) / 2
  let b (m : ℕ) : ℝ := (m : ℝ) / 2 + 1 / 2
  have ha_coe (m : ℕ) : ((a m : ℝ≥0) : ℝ) = (m : ℝ) / 2 := by
    simp [a]
  let HitQ (m : ℕ) : Set (ContactGraphicalSample V) :=
    ⋃ q : {q : ℚ // (a m : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ b m},
      {ω | o ∈ (canonicalHarrisEnv rate ω).infectedSet G rate {o} (q.1 : ℝ)}
  have hHitQ_meas (m : ℕ) : MeasurableSet (HitQ m) :=
    MeasurableSet.iUnion fun q ↦ measurableSet_mem_infectedSet G rate {o} o measurable_const
  -- Mask recovery marks at `o` after time `a m`
  let maskBase (m : ℕ) (ω : ContactGraphicalSample V) : ContactGraphicalSample V :=
    fun e ↦ if e = .inl o then streamBefore (a m) (ω e) else ω e
  let restBase (m : ℕ) (ω : ContactGraphicalSample V) : ℕ → ℝ :=
    streamRestart (a m) (ω (.inl o))
  have hmask_meas (m : ℕ) : Measurable (maskBase m) := by
    refine measurable_pi_iff.mpr fun e ↦ ?_
    by_cases he : e = .inl o
    · subst he
      have hfn : (fun ω : ContactGraphicalSample V ↦ maskBase m ω (Sum.inl o)) =
          streamBefore (a m) ∘ fun ω ↦ ω (Sum.inl o) := by
        funext ω; simp [maskBase]
      rw [hfn]
      exact (measurable_streamBefore (a m)).comp
        (measurable_pi_apply (Sum.inl o : ContactStreamIndex V))
    · simpa only [maskBase, he, ↓reduceIte] using measurable_pi_apply e
  have hrest_meas (m : ℕ) : Measurable (restBase m) :=
    (measurable_streamRestart (a m)).comp (measurable_pi_apply (Sum.inl o : ContactStreamIndex V))
  have hind (m : ℕ) : IndepFun (maskBase m) (restBase m) μ := by
    let f : ContactStreamIndex V → (ℕ → ℝ) → ℕ → ℝ := fun e ↦
      if e = .inl o then streamBefore (a m) else id
    let g : ContactStreamIndex V → (ℕ → ℝ) → ℕ → ℝ := fun e ↦
      if e = .inl o then streamRestart (a m) else fun _ _ ↦ 0
    have hfg : IndepFun (fun (ω : ContactGraphicalSample V) e ↦ f e (ω e))
        (fun (ω : ContactGraphicalSample V) e ↦ g e (ω e)) μ := by
      dsimp only [μ]
      rw [contactGraphicalMeasure_def]
      refine indepFun_pi_of_coordwise (fun e ↦ ?_) (fun e ↦ ?_) (fun e ↦ ?_)
      · dsimp only [f]; split_ifs
        · exact measurable_streamBefore (a m)
        · exact measurable_id
      · dsimp only [g]; split_ifs
        · exact measurable_streamRestart (a m)
        · exact measurable_const
      · dsimp only [f, g]; split_ifs
        · exact indepFun_streamBefore_streamRestart (a m)
        · rw [indepFun_iff_measure_inter_preimage_eq_mul]
          intro s t _ _
          by_cases h0 : (fun _ : ℕ ↦ (0 : ℝ)) ∈ t
          · simp [Set.preimage_const_of_mem h0]
          · simp [Set.preimage_const_of_notMem h0]
    have h1 : (fun (ω : ContactGraphicalSample V) e ↦ f e (ω e)) = maskBase m := by
      funext ω e; dsimp only [f, maskBase]; split_ifs <;> rfl
    have h2 : restBase m = (fun (h : ContactGraphicalSample V) ↦ h (.inl o)) ∘
        (fun (ω : ContactGraphicalSample V) e ↦ g e (ω e)) := by
      funext ω; simp [restBase, g]
    rw [h1] at hfg
    rw [h2]
    exact hfg.comp measurable_id (measurable_pi_apply (Sum.inl o : ContactStreamIndex V))
  -- Key half-interval estimate: exp(-1/2) * μ.real (HitQ m) ≤ μ.real (HitAt (b m))
  have hHitQ_le (m : ℕ) :
      μ.real (HitQ m) ≤ Real.exp (1 / 2) * (C * Real.exp (-δ * b m)) := by
    let NoRec : Set (ℕ → ℝ) := {w | 1 / 2 < w 0}
    have hNoRec_meas : MeasurableSet NoRec := measurableSet_Ioi.preimage (measurable_pi_apply 0)
    have hNoRec_prob : μ (restBase m ⁻¹' NoRec) = ENNReal.ofReal (Real.exp (-(1 / 2))) := by
      have hmp1 := measurePreserving_eval_infinitePi
        (fun _ : ContactStreamIndex V ↦ poissonStreamMeasure) (.inl o)
      have hmp2 := measurePreserving_streamRestart (a m)
      have hmp_comp : MeasurePreserving (restBase m) μ poissonStreamMeasure := by
        dsimp only [μ]
        rw [contactGraphicalMeasure_def]
        exact hmp2.comp hmp1
      rw [hmp_comp.measure_preimage hNoRec_meas.nullMeasurableSet]
      let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
      have hmp0 := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure (1 : ℝ)) 0
      rw [poissonStreamMeasure_def,
        show NoRec = eval 0 ⁻¹' Set.Ioi (1 / 2) from rfl,
        hmp0.measure_preimage measurableSet_Ioi.nullMeasurableSet,
        measure_Ioi_expMeasure one_pos, ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), one_mul]
    -- HitQ m ⊆ᵐ maskBase m ⁻¹' HitQ m
    have hsub1 : ∀ᵐ ω ∂μ, ω ∈ HitQ m → ω ∈ maskBase m ⁻¹' HitQ m := by
      filter_upwards [ae_nonexplosive_contactGraphicalMeasure] with ω hlim hω
      simp only [HitQ, mem_preimage, Set.mem_iUnion, Subtype.exists, mem_ofPred_eq,
        HarrisEnv.mem_infectedSet, Set.mem_singleton_iff, exists_eq_left] at hω ⊢
      obtain ⟨q, ⟨hq1, hq2⟩, hp⟩ := hω
      refine ⟨q, ⟨hq1, hq2⟩, ?_⟩
      have hrec_sub : ∀ x τ, τ ≤ b m →
          τ ∈ (canonicalHarrisEnv rate (maskBase m ω)).recoveries x →
          τ ∈ (canonicalHarrisEnv rate ω).recoveries x := by
        intro x τ hτ hmem
        simp only [mem_recoveries_canonicalHarrisEnv_iff, recoveryArrival_def] at hmem ⊢
        by_cases hx : x = o
        · rcases hx with rfl
          simp only [maskBase, ↓reduceIte] at hmem
          have hlt : τ < (a m : ℝ) + 1 := by
            have := ha_coe m; dsimp only [b] at hτ; linarith
          exact (mem_recoveries_streamBefore_of_le hlt (hlim (.inl x)) hmem).1
        · have hne : (Sum.inl x : ContactStreamIndex V) ≠ .inl o :=
            fun h ↦ hx (Sum.inl.inj h)
          simpa only [maskBase, hne, ↓reduceIte] using hmem
      have haux : ∀ {s t : ℝ} {u v : V},
          (canonicalHarrisEnv rate ω).HasOpenPath G rate s u t v → t ≤ b m →
          (canonicalHarrisEnv rate (maskBase m ω)).HasOpenPath G rate s u t v := by
        intro s t u v hpath ht
        induction hpath with
        | @residence s₁ t₁ x hst hfree =>
          refine .residence hst ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ hm ↦ ?_)
          exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hfree τ hτ
            (hrec_sub x τ (hτ.2.trans ht) hm)
        | @arrowStep s₁ τ t₁ x y z hsτ hτt hfree harr _ ih =>
          refine .arrowStep hsτ hτt ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr
            fun r hr hm ↦ (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hfree r hr
              (hrec_sub x r (hr.2.trans (hτt.trans ht)) hm)) ?_ (ih ht)
          simpa only [hasActiveArrow_canonicalHarrisEnv_iff, maskBase, reduceCtorEq, ↓reduceIte]
            using harr
      exact haux hp hq2
    -- (maskBase m ⁻¹' HitQ m) ∩ (restBase m ⁻¹' NoRec) ⊆ᵐ HitAt (b m)
    have hsub2 : ∀ᵐ ω ∂μ,
        ω ∈ maskBase m ⁻¹' HitQ m ∩ restBase m ⁻¹' NoRec →
        ω ∈ {ω' | o ∈ (canonicalHarrisEnv rate ω').infectedSet G rate {o} (b m)} := by
      filter_upwards [ae_nonexplosive_contactGraphicalMeasure,
        ae_noArrival_at_contactGraphicalMeasure hr (a m : ℝ)] with
        ω hlim ⟨hno_rec, _⟩ ⟨hm1, hm2⟩
      simp only [HitQ, mem_preimage, Set.mem_iUnion, Subtype.exists, mem_ofPred_eq,
        HarrisEnv.mem_infectedSet, Set.mem_singleton_iff, exists_eq_left] at hm1 ⊢
      obtain ⟨q, ⟨hq1, hq2⟩, hp⟩ := hm1
      have hrest_gt : 1 / 2 < streamRestart (a m) (ω (.inl o)) 0 := hm2
      -- On [0, b m], ω and maskBase m ω have identical recoveries
      have hrec_iff : ∀ x τ, τ ≤ b m →
          τ ∈ (canonicalHarrisEnv rate ω).recoveries x →
          τ ∈ (canonicalHarrisEnv rate (maskBase m ω)).recoveries x := by
        intro x τ hτ hmem
        simp only [mem_recoveries_canonicalHarrisEnv_iff, recoveryArrival_def] at hmem ⊢
        by_cases hx : x = o
        · rcases hx with rfl
          simp only [maskBase, ↓reduceIte]
          obtain ⟨n, hn⟩ := hmem
          have hτ_le_a : τ ≤ (a m : ℝ) := by
            by_contra hgt
            push Not at hgt
            have hτ_le : τ ≤ (a m : ℝ) + 1 / 2 := by
              have := ha_coe m; dsimp only [b] at hτ; linarith
            exact not_mem_recoveries_of_streamRestart_gt hgt hτ_le (hlim (.inl x)) hrest_gt n hn
          rw [streamArrival_def, ite_eq_left one_pos, div_one] at hn
          have hle_arr : arrival streamCoord (n + 1) (ω (.inl x)) ≤ a m := by
            have : (arrival streamCoord (n + 1) (ω (.inl x)) : ℝ) ≤ (a m : ℝ) := by
              rw [coe_arrival_streamCoord]; linarith
            exact_mod_cast this
          have hnN : n < renewalCountNat streamCoord (a m) (ω (.inl x)) :=
            Nat.lt_of_succ_le ((le_renewalCountNat_iff (hlim (.inl x))).mpr hle_arr)
          refine ⟨n, ?_⟩
          rw [streamArrival_def, ite_eq_left one_pos, div_one]
          have hsum_eq :
              streamPartialSum (n + 1) (streamBefore (a m) (ω (.inl x))) =
                streamPartialSum (n + 1) (ω (.inl x)) := by
            rw [streamPartialSum_eq_sum, streamPartialSum_eq_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjN : j < renewalCountNat streamCoord (a m) (ω (.inl x)) :=
              lt_of_lt_of_le (Finset.mem_range.mp hj) hnN
            simp only [streamBefore_apply, hjN, ↓reduceIte, streamCoord_apply, Real.coe_toNNReal']
            exact max_eq_left (le_max_right _ 0)
          rw [hsum_eq]; exact hn
        · have hne : (Sum.inl x : ContactStreamIndex V) ≠ .inl o :=
            fun h ↦ hx (Sum.inl.inj h)
          simpa only [maskBase, hne, ↓reduceIte] using hmem
      have hback : ∀ {s t : ℝ} {u v : V},
          (canonicalHarrisEnv rate (maskBase m ω)).HasOpenPath G rate s u t v → t ≤ b m →
          (canonicalHarrisEnv rate ω).HasOpenPath G rate s u t v := by
        intro s t u v hpath ht
        induction hpath with
        | @residence s₁ t₁ x hst hfree =>
          refine .residence hst ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ hm ↦ ?_)
          exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hfree τ hτ
            (hrec_iff x τ (hτ.2.trans ht) hm)
        | @arrowStep s₁ τ t₁ x y z hsτ hτt hfree harr _ ih =>
          refine .arrowStep hsτ hτt ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr
            fun r hr hm ↦ (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hfree r hr
              (hrec_iff x r (hr.2.trans (hτt.trans ht)) hm)) ?_ (ih ht)
          simpa only [hasActiveArrow_canonicalHarrisEnv_iff, maskBase, reduceCtorEq, ↓reduceIte]
            using harr
      have hp_orig := hback hp hq2
      refine hp_orig.trans (.residence hq2 ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr
        fun τ hτ hm ↦ ?_))
      rw [mem_recoveries_canonicalHarrisEnv_iff] at hm
      obtain ⟨n, hn⟩ := hm
      have hτ_gt_a : (a m : ℝ) < τ := by
        rcases eq_or_lt_of_le (hq1.trans hτ.1) with heq | hlt
        · exact absurd (hn.trans heq.symm) (hno_rec o n)
        · exact hlt
      have hτ_le : τ ≤ (a m : ℝ) + 1 / 2 := by
        have := ha_coe m; dsimp only [b] at hτ; linarith [hτ.2]
      exact not_mem_recoveries_of_streamRestart_gt hτ_gt_a hτ_le (hlim (.inl o)) hrest_gt n
        (by simpa only [recoveryArrival_def] using hn)
    have hmeas_mul : ENNReal.ofReal (Real.exp (-(1 / 2))) * μ (HitQ m) ≤
        μ {ω | o ∈ (canonicalHarrisEnv rate ω).infectedSet G rate {o} (b m)} := by
      calc
        ENNReal.ofReal (Real.exp (-(1 / 2))) * μ (HitQ m)
            = μ (HitQ m) * μ (restBase m ⁻¹' NoRec) := by rw [hNoRec_prob, mul_comm]
        _ ≤ μ (maskBase m ⁻¹' HitQ m) * μ (restBase m ⁻¹' NoRec) :=
            mul_le_mul_of_nonneg_right (measure_mono_ae hsub1) zero_le
        _ = μ (maskBase m ⁻¹' HitQ m ∩ restBase m ⁻¹' NoRec) :=
            ((indepFun_iff_measure_inter_preimage_eq_mul.mp (hind m)) _ _ (hHitQ_meas m)
              hNoRec_meas).symm
        _ ≤ μ {ω | o ∈ (canonicalHarrisEnv rate ω).infectedSet G rate {o} (b m)} :=
            measure_mono_ae hsub2
    have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hmeas_mul
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), ← measureReal_def,
      ← measureReal_def] at hreal
    have hb_nn : 0 ≤ b m := by dsimp only [b]; positivity
    have hle2 := hreal.trans (hdec (b m) hb_nn)
    have hmul := mul_le_mul_of_nonneg_left hle2 (Real.exp_nonneg (1 / 2))
    have hcancel :
        Real.exp (1 / 2) * (Real.exp (-(1 / 2)) * μ.real (HitQ m)) = μ.real (HitQ m) := by
      rw [← mul_assoc, ← Real.exp_add]
      norm_num
    rwa [hcancel] at hmul
  -- Borel-Cantelli: ∑' m, μ (HitQ m) < ⊤
  have hsum_ne_top : ∑' m : ℕ, μ (HitQ m) ≠ ⊤ := by
    let K : ℝ := max 0 (Real.exp (1 / 2) * C * Real.exp (-δ / 2))
    let q : ℝ := Real.exp (-δ / 2)
    have hq_nn : 0 ≤ q := Real.exp_nonneg _
    have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hterm (m : ℕ) : μ (HitQ m) ≤ ENNReal.ofReal (K * q ^ m) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (HitQ m))]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := hHitQ_le m
      rw [measureReal_def] at h1
      have hexp_eq : Real.exp (1 / 2) * (C * Real.exp (-δ * b m)) =
          (Real.exp (1 / 2) * C * Real.exp (-δ / 2)) * q ^ m := by
        dsimp only [b, q]
        rw [← Real.exp_nat_mul]
        have : -δ * ((m : ℝ) / 2 + 1 / 2) = -δ / 2 + (m : ℝ) * (-δ / 2) := by ring
        rw [this, Real.exp_add]
        ring
      rw [hexp_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hq_nn m))
    have hsumm : Summable (fun m : ℕ ↦ K * q ^ m) :=
      (summable_geometric_of_lt_one hq_nn hq_lt).mul_left K
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hterm) ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ mul_nonneg (le_max_left _ _) (pow_nonneg hq_nn m)) hsumm]
    exact ENNReal.ofReal_lt_top
  have hlimsup_zero : μ (limsup HitQ atTop) = 0 :=
    measure_limsup_atTop_eq_zero hsum_ne_top
  -- localSurvivalEvent G rate {o} o ⊆ limsup HitQ atTop
  have hsub_lim : localSurvivalEvent G rate {o} o ⊆ limsup HitQ atTop := by
    intro ω hω
    rw [limsup_eq_iInf_iSup_of_nat]
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion]
    intro N
    obtain ⟨t₁, ht₁, u, hu, hp⟩ := mem_localSurvivalEvent_iff.mp hω (N : ℝ)
    -- Find a rational q > t₁ with o still infected at q
    have hq_ex : ∃ q : ℚ, (N : ℝ) < (q : ℝ) ∧
        o ∈ (canonicalHarrisEnv rate ω).infectedSet G rate {o} (q : ℝ) := by
      have hnot_rec : ∀ n : ℕ, recoveryArrival o n ω ≠ t₁ := fun n hn ↦
        hp.not_mem_recoveries_right ⟨n, hn⟩
      by_cases hex : ∃ n : ℕ, t₁ < recoveryArrival o n ω
      · let idx : ℕ := Nat.find hex
        have hidx_gt : t₁ < recoveryArrival o idx ω := Nat.find_spec hex
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hidx_gt
        refine ⟨q, ht₁.trans hq1, u, hu,
          hp.trans (.residence hq1.le ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr
            fun τ hmem hτ ↦ ?_))⟩
        obtain ⟨j, rfl⟩ := (mem_recoveries_canonicalHarrisEnv_iff rate ω o τ).mp hτ
        rcases lt_or_ge j idx with hji | hij
        · have hle : recoveryArrival o j ω ≤ t₁ := not_lt.mp (Nat.find_min hex hji)
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact hnot_rec j heq
          · exact not_lt.mpr hmem.1 hlt
        · have hge : recoveryArrival o idx ω ≤ recoveryArrival o j ω := by
            simp only [recoveryArrival_def, streamArrival_def, one_pos, ↓reduceIte, div_one]
            exact monotone_streamPartialSum _ (Nat.succ_le_succ hij)
          linarith [hmem.2]
      · push Not at hex
        obtain ⟨q, hq1, _⟩ := exists_rat_btwn (lt_add_one t₁)
        refine ⟨q, ht₁.trans hq1, u, hu,
          hp.trans (.residence hq1.le ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr
            fun τ hmem hτ ↦ ?_))⟩
        obtain ⟨j, rfl⟩ := (mem_recoveries_canonicalHarrisEnv_iff rate ω o τ).mp hτ
        rcases eq_or_lt_of_le (hex j) with heq | hlt
        · exact hnot_rec j heq
        · exact not_lt.mpr hmem.1 hlt
    obtain ⟨q, hqN, hq_mem⟩ := hq_ex
    let m : ℕ := Nat.floor (2 * (q : ℝ))
    have hm_le : (m : ℝ) ≤ 2 * (q : ℝ) :=
      Nat.floor_le (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hm_gt : 2 * (q : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one (2 * (q : ℝ))
    have hm_ge_N : N ≤ m := by
      have h1 : (N : ℝ) ≤ (m : ℝ) := by
        have h2N : (2 * N : ℕ) ≤ m := by
          exact_mod_cast Nat.le_floor (by push_cast; linarith)
        exact_mod_cast le_trans (Nat.le_mul_of_pos_left N zero_lt_two) h2N
      exact_mod_cast h1
    refine ⟨m, hm_ge_N, ?_⟩
    simp only [HitQ, Set.mem_iUnion, Subtype.exists, mem_ofPred_eq]
    refine ⟨q, ⟨?_, ?_⟩, hq_mem⟩
    · rw [ha_coe]; linarith
    · dsimp only [b]; linarith
  have hmeas_zero : μ (localSurvivalEvent G rate {o} o) = 0 :=
    le_antisymm ((measure_mono hsub_lim).trans hlimsup_zero.le) zero_le
  rw [contactLocalTheta_def, measureReal_def, hmeas_zero, ENNReal.toReal_zero]

/-- If root-occupancy decays exponentially on `regularTreeBranchGraph k` ($k \ge 2$), then
`ENNReal.ofReal rate ≤ contactStrongCritRate (regularTreeBranchGraph k) .base`. -/
theorem le_contactStrongCritRate_of_exp_decay {k : ℕ} (hk : 2 ≤ k) {rate C δ : ℝ}
    (hr : 0 < rate) (hδ : 0 < δ)
    (hdec : ∀ t : ℝ, 0 ≤ t →
      (contactGraphicalMeasure (RegularTreeBranch k)).real
        {ω | RegularTreeBranch.base ∈
          (canonicalHarrisEnv rate ω).infectedSet (regularTreeBranchGraph k) rate {.base} t} ≤
        C * Real.exp (-δ * t)) :
    ENNReal.ofReal rate ≤ contactStrongCritRate (regularTreeBranchGraph k) .base := by
  by_contra hlt
  push Not at hlt
  have hhalf_pos := contactLocalTheta_regularHalfTreeGraph_pos_of_strongCritRate_lt hk hlt
  have hbranch_pos :
      0 < contactLocalTheta (regularTreeBranchGraph k) rate {.branch 0 []} (.branch 0 []) := by
    have hle := (halfTreeToBranchEmb k 0).toHom.contactLocalTheta_le_of_injective
      (halfTreeToBranchEmb k 0).injective rate {[]} []
    simp only [Set.image_singleton, SimpleGraph.Embedding.coe_toHom,
      halfTreeToBranchEmb_apply] at hle
    exact hhalf_pos.trans_le hle
  have hconn : (regularTreeBranchGraph k).Connected := connected_regularTreeGraph (k + 1)
  have hbase_pos : 0 < contactLocalTheta (regularTreeBranchGraph k) rate {.base} .base :=
    contactLocalTheta_pos_of_reachable (regularTreeBranchGraph k) hr
      (hconn .base (.branch 0 [])) hbranch_pos
  have hzero := contactLocalTheta_eq_zero_of_exp_decay (regularTreeBranchGraph k) .base hr hδ hdec
  linarith

end LocalExtinctionOfExpDecay

end ProbabilityTheory
