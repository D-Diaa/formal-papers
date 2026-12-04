module

public import PaperLib.Probability.ContactProcessPhaseTransition.TreeMacroSurvival
public import PaperLib.Probability.ContactProcessPhaseTransition.StrongCritFinite

/-!
# Critical Local Extinction (C4) and Conditional Local Survival (C5) on Regular Trees

This module builds on `TreeMacroSurvival` to establish:

1. **Critical local extinction (C4)**
   (`ProbabilityTheory.contactLocalTheta_regularTreeBranchGraph_eq_zero_of_le`):
   if `ENNReal.ofReal rate ≤ contactStrongCritRate (regularTreeBranchGraph k) .base` ($k \ge 2$),
   then `contactLocalTheta (regularTreeBranchGraph k) rate {.base} .base = 0`.
2. **Half-tree strong survival**
   (`ProbabilityTheory.contactLocalTheta_regularHalfTreeGraph_pos_of_strongCritRate_lt`):
   for every `rate` strictly above `contactStrongCritRate (regularTreeBranchGraph k) .base`,
   `0 < contactLocalTheta (regularHalfTreeGraph k) rate {[]} []`.
3. **Conditional local survival (C5)**
   (`ProbabilityTheory.cond_localSurvivalEvent_regularTreeBranchGraph_eq_one`):
   for every `rate` strictly above `contactStrongCritRate`, conditional on global survival from
   `{.base}`, local survival at `.base` has probability `1`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph Set Function
open scoped ENNReal NNReal Topology BigOperators

namespace ProbabilityTheory

/-! ### Critical local extinction (C4), half-tree strong survival, and conditional survival (C5) -/

section CriticalLocalAndConditional

/-- If `contactLocalTheta (regularTreeBranchGraph k) rate {.base} .base > 0` (`2 ≤ k`), then
there exists `n₀ ≥ 1` with `(1 / √k)^{n₀} < treeHitProb hk rate n₀`. -/
theorem exists_hitProb_gt_of_contactLocalTheta_pos {k : ℕ} (hk : 2 ≤ k) {rate : ℝ}
    (hpos : 0 < contactLocalTheta (regularTreeBranchGraph k) rate {.base} .base) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      (1 / Real.sqrt (k : ℝ)) ^ n₀ < treeHitProb (by omega : 1 ≤ k) rate n₀ := by
  have hr : 0 < rate := by
    by_contra hle
    push Not at hle
    have h0 := contactLocalTheta_eq_zero_of_nonpos (regularTreeBranchGraph k) hle {.base} .base
    simp only [Finset.coe_singleton] at h0
    linarith
  have hk1 : 1 ≤ k := by omega
  have hbase_le : ∀ n : ℕ,
      contactLocalTheta (regularTreeBranchGraph k) rate {.base} .base ≤
        treeHitProb hk1 rate n := by
    intro n
    have hconn : (regularTreeBranchGraph k).Connected := connected_regularTreeGraph (k + 1)
    have hae := ae_localSurvivalEvent_eq_of_reachable (G := regularTreeBranchGraph k) hr {.base}
      (hconn .base (treeRayVertex hk1 n))
    have hsub : localSurvivalEvent (regularTreeBranchGraph k) rate {.base} (treeRayVertex hk1 n) ⊆
        contactHitEvent (regularTreeBranchGraph k) rate {.base} (treeRayVertex hk1 n) := by
      intro ω hω
      obtain ⟨s, hsgt, hmem⟩ := hω 0
      exact ⟨s, hsgt.le, hmem⟩
    rw [contactLocalTheta_def, treeHitProb_def, measureReal_def, measure_congr hae,
      ← measureReal_def]
    exact measureReal_mono hsub
  have hlt1 : (1 / Real.sqrt (k : ℝ)) < 1 := by
    have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
    have hsq_gt1 : (1 : ℝ) < Real.sqrt (k : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one hk_gt1
    exact (div_lt_one (by positivity)).mpr hsq_gt1
  have htend : Tendsto (fun n : ℕ ↦ (1 / Real.sqrt (k : ℝ)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1
  have hev := htend.eventually (eventually_lt_nhds hpos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  exact ⟨max N 1, le_max_right N 1, (hN (max N 1) (le_max_left N 1)).trans_le (hbase_le _)⟩

/-- **Critical Local Extinction (C4)** on `regularTreeBranchGraph k` ($k \ge 2$):
for every `rate` with `ENNReal.ofReal rate ≤ contactStrongCritRate (regularTreeBranchGraph k) .base`
the local survival probability vanishes. -/
theorem contactLocalTheta_regularTreeBranchGraph_eq_zero_of_le {k : ℕ} (hk : 2 ≤ k) {rate : ℝ}
    (hle : ENNReal.ofReal rate ≤ contactStrongCritRate (regularTreeBranchGraph k) .base) :
    contactLocalTheta (regularTreeBranchGraph k) rate {.base} .base = 0 := by
  by_contra hne
  have hpos : 0 < contactLocalTheta (regularTreeBranchGraph k) rate {.base} .base :=
    lt_of_le_of_ne (contactLocalTheta_nonneg _ _ _ _) (Ne.symm hne)
  have hr : 0 < rate := by
    by_contra hnp
    push Not at hnp
    have h0 := contactLocalTheta_eq_zero_of_nonpos (regularTreeBranchGraph k) hnp {.base} .base
    simp only [Finset.coe_singleton] at h0
    linarith
  have hk1 : 1 ≤ k := by omega
  obtain ⟨n₀, hn₀, hhit⟩ := exists_hitProb_gt_of_contactLocalTheta_pos hk hpos
  let rateSeq : ℕ → ℝ := fun j ↦ rate - rate / (2 * ((j + 1 : ℕ) : ℝ))
  have htend_seq : Tendsto rateSeq atTop (𝓝 rate) := by
    have hdiv : Tendsto (fun j : ℕ ↦ rate / (2 * ((j + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j : ℕ ↦ 2 * ((j + 1 : ℕ) : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop zero_lt_two
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
      exact tendsto_const_nhds.div_atTop h1
    simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
  have hliminf := hitProb_le_liminf (regularTreeBranchGraph k) {.base} (treeRayVertex hk1 n₀)
    hr htend_seq
  have hlt_enn : ENNReal.ofReal ((1 / Real.sqrt (k : ℝ)) ^ n₀) <
      liminf (fun j ↦ (contactGraphicalMeasure (RegularTreeBranch k))
        (contactHitEvent (regularTreeBranchGraph k) (rateSeq j) {.base} (treeRayVertex hk1 n₀)))
        atTop := by
    have h1 : ENNReal.ofReal ((1 / Real.sqrt (k : ℝ)) ^ n₀) <
        (contactGraphicalMeasure (RegularTreeBranch k))
          (contactHitEvent (regularTreeBranchGraph k) rate {.base} (treeRayVertex hk1 n₀)) := by
      rw [treeHitProb_def, measureReal_def] at hhit
      exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top _ _)).mpr hhit
    exact h1.trans_le hliminf
  obtain ⟨j, hj⟩ := (Filter.eventually_lt_of_lt_liminf hlt_enn).exists
  let rate' : ℝ := rateSeq j
  have hr'_pos : 0 < rate' := by
    dsimp only [rate', rateSeq]
    have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    have hdiv_lt : rate / (2 * ((j + 1 : ℕ) : ℝ)) ≤ rate / 2 :=
      div_le_div_of_nonneg_left hr.le zero_lt_two (by linarith)
    linarith
  have hr'_lt : rate' < rate := by
    dsimp only [rate', rateSeq]
    have hpos_d : 0 < rate / (2 * ((j + 1 : ℕ) : ℝ)) := by positivity
    linarith
  have hhit' : (1 / Real.sqrt (k : ℝ)) ^ n₀ < treeHitProb hk1 rate' n₀ := by
    rw [treeHitProb_def, measureReal_def]
    exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top _ _)).mp hj
  have hhalf_pos : 0 < contactLocalTheta (regularHalfTreeGraph k) rate' {[]} [] :=
    contactLocalTheta_regularHalfTreeGraph_pos_of_hitProb_gt hk hr'_pos hn₀ hhit'
  have htree_pos : 0 < contactLocalTheta (regularTreeBranchGraph k) rate' {.base} .base := by
    have h1 : contactLocalTheta (regularHalfTreeGraph k) rate' {[]} [] ≤
        contactLocalTheta (regularTreeBranchGraph k) rate' {.branch 0 []} (.branch 0 []) := by
      simpa only [Set.image_singleton, SimpleGraph.Embedding.coe_toHom,
        halfTreeToBranchEmb_apply] using
        (halfTreeToBranchEmb k 0).toHom.contactLocalTheta_le_of_injective
          (halfTreeToBranchEmb k 0).injective rate' {[]} []
    have hconn : (regularTreeBranchGraph k).Connected := connected_regularTreeGraph (k + 1)
    exact contactLocalTheta_pos_of_reachable (regularTreeBranchGraph k) hr'_pos
      (hconn .base (.branch 0 [])) (hhalf_pos.trans_le h1)
  have hcrit_le : contactStrongCritRate (regularTreeBranchGraph k) .base ≤ ENNReal.ofReal rate' :=
    sInf_le ⟨rate', ⟨hr'_pos.le, htree_pos⟩, rfl⟩
  have hlt_rate : ENNReal.ofReal rate' < ENNReal.ofReal rate :=
    (ENNReal.ofReal_lt_ofReal_iff hr).mpr hr'_lt
  exact not_lt_of_ge (hle.trans hcrit_le) hlt_rate

/-- **Half-Tree Strong Survival**: for every `rate` strictly above `contactStrongCritRate` on
`regularTreeBranchGraph k` ($k \ge 2$), the contact process on `regularHalfTreeGraph k` survives
locally at `[]` with strictly positive probability. -/
theorem contactLocalTheta_regularHalfTreeGraph_pos_of_strongCritRate_lt {k : ℕ} (hk : 2 ≤ k)
    {rate : ℝ}
    (hlt : contactStrongCritRate (regularTreeBranchGraph k) .base < ENNReal.ofReal rate) :
    0 < contactLocalTheta (regularHalfTreeGraph k) rate {[]} [] := by
  rw [contactStrongCritRate_def, sInf_lt_iff] at hlt
  obtain ⟨_, ⟨r, ⟨hr0, hpos_r⟩, rfl⟩, hr_lt⟩ := hlt
  have hr_pos : 0 < r := by
    rcases eq_or_lt_of_le hr0 with rfl | hgt
    · have h0 := contactLocalTheta_eq_zero_of_nonpos (regularTreeBranchGraph k) le_rfl
        {.base} .base
      simp only [Finset.coe_singleton] at h0
      linarith
    · exact hgt
  have hr_lt_rate : r < rate := by
    by_contra hge
    push Not at hge
    exact not_le_of_gt hr_lt (ENNReal.ofReal_le_ofReal hge)
  have hrate_pos : 0 < rate := hr_pos.trans hr_lt_rate
  obtain ⟨n₀, hn₀, hhit_r⟩ := exists_hitProb_gt_of_contactLocalTheta_pos hk hpos_r
  obtain ⟨R₀, L, T, p_slab, hL, hT, hp, hsuper, hprob_r⟩ :=
    exists_tube_slab_supercritical hk hr_pos hn₀ hhit_r
  refine contactLocalTheta_regularHalfTreeGraph_pos_of_tube_slab hk hrate_pos hL hT hp hsuper
    fun u v hdist ↦ (hprob_r u v hdist).trans ?_
  have hu : u ∈ treeTube k u v R₀ := by rw [mem_treeTube_iff]; simp
  have hv : v ∈ treeTube k u v R₀ := by rw [mem_treeTube_iff]; simp
  exact mem_infectedSet_subgraphOn_mono_rate (regularTreeBranchGraph k) (treeTube k u v R₀)
    hr_lt_rate.le (Nat.cast_nonneg T) hu hv

/-- Combinatorial extraction of `M` pairwise disjoint free half-tree subtrees attached to vertices
of a finite set `A ⊆ RegularTreeBranch k` with `4 * M ≤ A.card`. -/
theorem exists_disjoint_free_halfTrees_of_card_ge {k M : ℕ} (hk : 2 ≤ k)
    (A : Finset (RegularTreeBranch k)) (hcard : 4 * M ≤ A.card) :
    ∃ (v w : Fin M → RegularTreeBranch k)
      (e : Fin M → regularHalfTreeGraph k ↪g regularTreeBranchGraph k),
      (∀ i, v i ∈ A) ∧
      (∀ i, (regularTreeBranchGraph k).Adj (v i) (w i)) ∧
      (∀ i, e i [] = w i) ∧
      Pairwise (Disjoint on fun i : Fin M ↦ ({v i} : Set (RegularTreeBranch k)) ∪ Set.range (e i))
    := by
  classical
  have hk1 : 1 ≤ k := by omega
  let f₀ : regularHalfTreeGraph k ↪g regularTreeBranchGraph k := halfTreeToBranchEmb k 0
  let f₁ : regularHalfTreeGraph k ↪g regularTreeBranchGraph k := halfTreeCompEmb k
  let A₀ : Finset (RegularTreeBranch k) := A.filter fun x ↦ x ∈ Set.range f₀
  let A₁ : Finset (RegularTreeBranch k) := A.filter fun x ↦ x ∈ Set.range f₁
  have hsum_card : A.card ≤ A₀.card + A₁.card := by
    have hsub : A ⊆ A₀ ∪ A₁ := by
      intro x hx
      rw [Finset.mem_union]
      have huniv : x ∈ Set.range f₀ ∪ Set.range f₁ := by
        rw [union_range_halfTreeToBranchEmb_zero_compEmb]; trivial
      rcases huniv with h0 | h1
      · exact Or.inl (Finset.mem_filter.mpr ⟨hx, h0⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hx, h1⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le A₀ A₁)
  have hA₀_mem : ∀ x ∈ A₀, x ∈ A ∧ x ∈ Set.range f₀ := fun x hx ↦ Finset.mem_filter.mp hx
  have hA₁_mem : ∀ x ∈ A₁, x ∈ A ∧ x ∈ Set.range f₁ := fun x hx ↦ Finset.mem_filter.mp hx
  have hex_half : ∃ (f : regularHalfTreeGraph k ↪g regularTreeBranchGraph k)
      (S : Finset (List (Fin k))), 2 * M ≤ S.card ∧ ∀ u ∈ S, f u ∈ A := by
    by_cases h0 : 2 * M ≤ A₀.card
    · let S : Finset (List (Fin k)) :=
        A₀.attach.image fun x ↦ Classical.choose (Set.mem_range.mp (hA₀_mem x.1 x.2).2)
      have hScard : S.card = A₀.card := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_attach
        · intro x y hxy
          dsimp only at hxy
          apply Subtype.ext
          have hx := Classical.choose_spec (Set.mem_range.mp (hA₀_mem x.1 x.2).2)
          have hy := Classical.choose_spec (Set.mem_range.mp (hA₀_mem y.1 y.2).2)
          rw [← hx, ← hy, hxy]
      refine ⟨f₀, S, hScard ▸ h0, fun u hu ↦ ?_⟩
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
      rw [Classical.choose_spec (Set.mem_range.mp (hA₀_mem x.1 x.2).2)]
      exact (hA₀_mem x.1 x.2).1
    · have h1 : 2 * M ≤ A₁.card := by omega
      let S : Finset (List (Fin k)) :=
        A₁.attach.image fun x ↦ Classical.choose (Set.mem_range.mp (hA₁_mem x.1 x.2).2)
      have hScard : S.card = A₁.card := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_attach
        · intro x y hxy
          dsimp only at hxy
          apply Subtype.ext
          have hx := Classical.choose_spec (Set.mem_range.mp (hA₁_mem x.1 x.2).2)
          have hy := Classical.choose_spec (Set.mem_range.mp (hA₁_mem y.1 y.2).2)
          rw [← hx, ← hy, hxy]
      refine ⟨f₁, S, hScard ▸ h1, fun u hu ↦ ?_⟩
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
      rw [Classical.choose_spec (Set.mem_range.mp (hA₁_mem x.1 x.2).2)]
      exact (hA₁_mem x.1 x.2).1
  obtain ⟨f, S, hScard, hSf⟩ := hex_half
  have hfree_card : M ≤ (halfTreeFreeVertices S).card := by
    have h2 := card_le_two_mul_card_halfTreeFreeVertices hk S
    omega
  obtain ⟨ch, hch_disjS, hch_pair⟩ := exists_disjoint_freeChild_subtrees hk1 S
  obtain ⟨g, hg_inj⟩ : ∃ g : Fin M → ↥(halfTreeFreeVertices S), Function.Injective g := by
    have hle : Fintype.card (Fin M) ≤ Fintype.card ↥(halfTreeFreeVertices S) := by
      simpa using hfree_card
    exact Function.Embedding.nonempty_of_card_le hle |>.elim fun e ↦ ⟨e, e.injective⟩
  let u (i : Fin M) : List (Fin k) := (g i).1
  have hu_free (i : Fin M) : u i ∈ halfTreeFreeVertices S := (g i).2
  have hu_S (i : Fin M) : u i ∈ S := (mem_halfTreeFreeVertices_iff.mp (hu_free i)).1
  have hu_inj : Function.Injective u := fun i j h ↦ hg_inj (Subtype.ext h)
  refine ⟨fun i ↦ f (u i), fun i ↦ f (ch (u i) :: u i),
    fun i ↦ (halfTreeSubtreeEmb k (ch (u i) :: u i)).trans f,
    fun i ↦ hSf (u i) (hu_S i),
    fun i ↦ f.map_rel_iff.mpr (regularHalfTreeGraph_adj.mpr (Or.inl rfl)),
    fun i ↦ by simp, ?_⟩
  intro i j hij
  change Disjoint ({f (u i)} ∪ Set.range ((halfTreeSubtreeEmb k (ch (u i) :: u i)).trans f))
    ({f (u j)} ∪ Set.range ((halfTreeSubtreeEmb k (ch (u j) :: u j)).trans f))
  rw [Set.disjoint_left]
  intro y hyi hyj
  have hrange (m : Fin M) :
      Set.range ((halfTreeSubtreeEmb k (ch (u m) :: u m)).trans f) =
        f '' Set.range (halfTreeSubtreeEmb k (ch (u m) :: u m)) := by
    ext x; simp [Set.mem_range]
  rw [hrange i] at hyi
  rw [hrange j] at hyj
  rcases hyi with rfl | ⟨x₁, hx₁, rfl⟩ <;> rcases hyj with heq | ⟨x₂, hx₂, heq⟩
  · exact hij (hu_inj (f.injective heq))
  · have hx₂_eq : x₂ = u i := f.injective heq
    subst hx₂_eq
    exact Set.disjoint_left.mp (hch_disjS (u j) (hu_free j)) (hu_S i) hx₂
  · have hx₁_eq : x₁ = u j := f.injective heq
    subst hx₁_eq
    exact Set.disjoint_left.mp (hch_disjS (u i) (hu_free i)) (hu_S j) hx₁
  · have hx_eq : x₁ = x₂ := f.injective heq.symm
    subst hx_eq
    exact Set.disjoint_left.mp (hch_pair (hu_free i) (hu_free j) (fun h ↦ hij (hu_inj h)))
      hx₁ hx₂

/-- **Conditional Local Survival (C5)** on `regularTreeBranchGraph k` ($k \ge 2$):
for every `rate` strictly above `contactStrongCritRate`, conditional on global survival from
`{.base}`, local survival at `.base` has probability `1`. -/
theorem cond_localSurvivalEvent_regularTreeBranchGraph_eq_one {k : ℕ} (hk : 2 ≤ k) {rate : ℝ}
    (hlt : contactStrongCritRate (regularTreeBranchGraph k) .base < ENNReal.ofReal rate) :
    ((contactGraphicalMeasure (RegularTreeBranch k))[|
      globalSurvivalEvent (regularTreeBranchGraph k) rate {.base}]).real
      (localSurvivalEvent (regularTreeBranchGraph k) rate {.base} .base) = 1 := by
  let T := regularTreeBranchGraph k
  let o : RegularTreeBranch k := RegularTreeBranch.base
  let μ := contactGraphicalMeasure (RegularTreeBranch k)
  have hhalf_pos : 0 < contactLocalTheta (regularHalfTreeGraph k) rate {[]} [] :=
    contactLocalTheta_regularHalfTreeGraph_pos_of_strongCritRate_lt hk hlt
  have hr : 0 < rate := by
    by_contra hnp
    push Not at hnp
    have h0 := contactLocalTheta_eq_zero_of_nonpos (regularHalfTreeGraph k) hnp {[]} []
    simp only [Finset.coe_singleton] at h0
    linarith
  have hconn : T.Connected := connected_regularTreeGraph (k + 1)
  have hloc_pos : 0 < contactLocalTheta T rate {o} o := by
    have h1 : contactLocalTheta (regularHalfTreeGraph k) rate {[]} [] ≤
        contactLocalTheta T rate {.branch 0 []} (.branch 0 []) := by
      simpa only [Set.image_singleton, SimpleGraph.Embedding.coe_toHom,
        halfTreeToBranchEmb_apply] using
        (halfTreeToBranchEmb k 0).toHom.contactLocalTheta_le_of_injective
          (halfTreeToBranchEmb k 0).injective rate {[]} []
    exact contactLocalTheta_pos_of_reachable T hr (hconn o (.branch 0 [])) (hhalf_pos.trans_le h1)
  have hglob_pos : 0 < μ (globalSurvivalEvent T rate {o}) := by
    have hle : contactLocalTheta T rate {o} o ≤ μ.real (globalSurvivalEvent T rate {o}) := by
      rw [contactLocalTheta_def]
      exact measureReal_mono (localSurvivalEvent_subset_globalSurvivalEvent T rate {o} o)
    have hrpos : 0 < μ.real (globalSurvivalEvent T rate {o}) := hloc_pos.trans_le hle
    rw [measureReal_def] at hrpos
    exact (ENNReal.toReal_pos_iff.mp hrpos).1
  -- Main step: prove μ.real (globalSurvival \ localSurvival) = 0
  let D : Set (ContactGraphicalSample (RegularTreeBranch k)) :=
    globalSurvivalEvent T rate {o} \ localSurvivalEvent T rate {o} o
  have hD_zero : μ.real D = 0 := by
    let p_jump : ℝ := Real.exp (-2) * (1 - Real.exp (-rate))
    let θ_half : ℝ := contactLocalTheta (regularHalfTreeGraph k) rate {[]} []
    let q₀ : ℝ := p_jump * θ_half
    have hp_jump_pos : 0 < p_jump := by
      refine mul_pos (Real.exp_pos _) ?_
      linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)]
    have hq₀_pos : 0 < q₀ := mul_pos hp_jump_pos hhalf_pos
    have hq₀_le_one : q₀ ≤ 1 := by
      have hp1 : p_jump ≤ 1 := by
        have he1 : Real.exp (-2 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        have he2 : 1 - Real.exp (-rate) ≤ 1 := by linarith [Real.exp_pos (-rate)]
        have he2_nn : 0 ≤ 1 - Real.exp (-rate) := by
          linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr.le)]
        nlinarith
      exact (mul_le_mul hp1 (contactLocalTheta_le_one _ _ _ _) hhalf_pos.le zero_le_one).trans_eq
        (one_mul 1)
    -- Show μ.real D ≤ (1 - q₀)^M for every M : ℕ
    have hD_le : ∀ M : ℕ, μ.real D ≤ (1 - q₀) ^ M := by
      intro M
      -- For fixed n : ℕ, bound P(|ξ_n| ≥ 4M ∧ ξ_n finite ∧ ¬localSurvival) ≤ (1 - q₀)^M
      let E_big (n : ℕ) : Set (ContactGraphicalSample (RegularTreeBranch k)) :=
        {ω | ((canonicalHarrisEnv rate ω).infectedSet T rate {o} (n : ℝ)).Finite ∧
          (4 * M : ℕ∞) ≤ ((canonicalHarrisEnv rate ω).infectedSet T rate {o} (n : ℝ)).encard}
      have hstep_n : ∀ n : ℕ,
          μ.real (E_big n \ localSurvivalEvent T rate {o} o) ≤ (1 - q₀) ^ M := by
        intro n
        let BigFin := {A : Finset (RegularTreeBranch k) // 4 * M ≤ A.card}
        let C (A : BigFin) : Set (ContactGraphicalSample (RegularTreeBranch k)) :=
          {ω | (canonicalHarrisEnv rate (sampleBefore rate (n : ℝ) ω)).infectedSet T rate {o}
            (n : ℝ) = (A.1 : Set (RegularTreeBranch k))}
        have hC_comap (A : BigFin) :
            MeasurableSet[MeasurableSpace.comap (sampleBefore rate (n : ℝ)) inferInstance] (C A) :=
          by
          let S_A : Set (ContactGraphicalSample (RegularTreeBranch k)) :=
            ⋂ v : RegularTreeBranch k,
              if v ∈ A.1 then
                {ω' | v ∈ (canonicalHarrisEnv rate ω').infectedSet T rate {o} (n : ℝ)}
              else
                {ω' | v ∈ (canonicalHarrisEnv rate ω').infectedSet T rate {o} (n : ℝ)}ᶜ
          have hS_A_meas : MeasurableSet S_A := by
            refine MeasurableSet.iInter fun v ↦ ?_
            split_ifs
            · exact measurableSet_mem_infectedSet T rate {o} v measurable_const
            · exact (measurableSet_mem_infectedSet T rate {o} v measurable_const).compl
          refine MeasurableSpace.measurableSet_comap.mpr ⟨S_A, hS_A_meas, ?_⟩
          ext ω
          simp only [S_A, C, mem_preimage, mem_iInter, mem_ofPred_eq, Set.ext_iff, Finset.mem_coe]
          refine forall_congr' fun v ↦ ?_
          by_cases hv : v ∈ A.1 <;> simp [hv]
        have hC_meas (A : BigFin) : MeasurableSet (C A) :=
          (measurable_sampleBefore rate (n : ℝ)).comap_le _ (hC_comap A)
        have hC_disj : Pairwise (Disjoint on C) := by
          intro A₁ A₂ hne
          change Disjoint (C A₁) (C A₂)
          rw [Set.disjoint_left]
          intro ω h1 h2
          exact hne (Subtype.ext (Finset.coe_injective (h1.symm.trans h2)))
        -- For each A : BigFin, construct Fail_A with P(Fail_A) ≤ (1 - q₀)^M
        have hA_bound (A : BigFin) :
            μ (C A \ localSurvivalEvent T rate {o} o) ≤
              μ (C A) * ENNReal.ofReal ((1 - q₀) ^ M) := by
          obtain ⟨v, w, e, hvA, hadj, he0, hV_disj⟩ :=
            exists_disjoint_free_halfTrees_of_card_ge hk A.1 A.2
          let Vset (i : Fin M) : Set (RegularTreeBranch k) := {v i} ∪ Set.range (e i)
          let Good (i : Fin M) : Set (ContactGraphicalSample (RegularTreeBranch k)) :=
            {ω' | (canonicalHarrisEnv rate (sampleBefore rate 1 ω')).HasOpenPath
                (T.subgraphOn {v i, w i}) rate 0 (v i) 1 (w i) ∧
              sampleRestart rate 1 ω' ∈
                comapGraphicalSample (e i) ⁻¹'
                  localSurvivalEvent (regularHalfTreeGraph k) rate {[]} []}
          -- Express Good i as a preimage under comapGraphicalSample (Subtype.val : Vset i → _)
          have hGood_V (i : Fin M) : ∃ G_i : Set (ContactGraphicalSample ↥(Vset i)),
              MeasurableSet G_i ∧
              Good i = comapGraphicalSample (Subtype.val : ↥(Vset i) → RegularTreeBranch k) ⁻¹' G_i
              := by
            let v_sub : ↥(Vset i) := ⟨v i, Or.inl rfl⟩
            let w_sub : ↥(Vset i) := ⟨w i, Or.inr ⟨[], he0 i⟩⟩
            let e_sub : List (Fin k) → ↥(Vset i) := fun x ↦ ⟨e i x, Or.inr ⟨x, rfl⟩⟩
            let S_sub : Set ↥(Vset i) := {v_sub, w_sub}
            let G1 : Set (ContactGraphicalSample ↥(Vset i)) :=
              sampleBefore rate 1 ⁻¹'
                {ω' | w_sub ∈ (canonicalHarrisEnv rate ω').infectedSet
                  ((T.induce (Vset i)).subgraphOn S_sub) rate {v_sub} 1}
            let G2 : Set (ContactGraphicalSample ↥(Vset i)) :=
              sampleRestart rate 1 ⁻¹'
                (comapGraphicalSample e_sub ⁻¹'
                  localSurvivalEvent (regularHalfTreeGraph k) rate {[]} [])
            refine ⟨G1 ∩ G2,
              ((measurableSet_mem_infectedSet _ _ _ _ measurable_const).preimage
                (measurable_sampleBefore rate 1)).inter
                (((measurableSet_localSurvivalEvent _ _ _ _).preimage
                  (measurable_comapGraphicalSample _)).preimage
                  (measurable_sampleRestart rate 1)), ?_⟩
            ext ω'
            simp only [Good, G1, G2, mem_inter_iff, mem_preimage, mem_ofPred_eq,
              HarrisEnv.mem_infectedSet, Set.mem_singleton_iff, exists_eq_left]
            refine and_congr ?_ Iff.rfl
            have hsub_eq : (T.induce (Vset i)).subgraphOn S_sub =
                (T.subgraphOn {v i, w i}).induce (Vset i) := by
              ext a b
              simp only [subgraphOn_adj, SimpleGraph.induce_adj, S_sub, Set.mem_insert_iff,
                Set.mem_singleton_iff, Subtype.ext_iff, v_sub, w_sub]
            have h2 := hasOpenPath_subgraphOn_iff_induce (T.subgraphOn {v i, w i}) (Vset i)
              rate 0 1 v_sub.2 w_sub.2 (sampleBefore rate 1 ω')
            have hsame : (T.subgraphOn {v i, w i}).subgraphOn (Vset i) =
                T.subgraphOn {v i, w i} := by
              ext a b
              simp only [subgraphOn_adj]
              constructor
              · rintro ⟨_, _, h⟩; exact h
              · rintro ⟨ha, hb, hab⟩
                have ha' : a ∈ Vset i := by
                  rcases ha with rfl | rfl
                  · exact v_sub.2
                  · exact w_sub.2
                have hb' : b ∈ Vset i := by
                  rcases hb with rfl | rfl
                  · exact v_sub.2
                  · exact w_sub.2
                exact ⟨ha', hb', ha, hb, hab⟩
            rw [hsame] at h2
            rw [hsub_eq]
            exact h2
          have hGood_meas (i : Fin M) : MeasurableSet (Good i) := by
            obtain ⟨G_i, hG_i, hEq⟩ := hGood_V i
            exact hEq ▸ hG_i.preimage (measurable_comapGraphicalSample _)
          have hGood_prob (i : Fin M) : q₀ ≤ μ.real (Good i) := by
            let E1' : Set (ContactGraphicalSample (RegularTreeBranch k)) :=
              {ω' | (canonicalHarrisEnv rate ω').HasOpenPath
                (T.subgraphOn {v i, w i}) rate 0 (v i) 1 (w i)}
            let E2' : Set (ContactGraphicalSample (RegularTreeBranch k)) :=
              comapGraphicalSample (e i) ⁻¹'
                localSurvivalEvent (regularHalfTreeGraph k) rate {[]} []
            have hE1'_meas : MeasurableSet E1' := by
              convert measurableSet_mem_infectedSet (T.subgraphOn {v i, w i}) rate {v i} (w i)
                (ft := fun _ ↦ (1 : ℝ)) measurable_const using 1
              ext ω'; simp [E1', HarrisEnv.mem_infectedSet]
            have hE2'_meas : MeasurableSet E2' :=
              (measurableSet_localSurvivalEvent _ _ _ _).preimage
                (measurable_comapGraphicalSample _)
            have hGood_eq : Good i = sampleBefore rate 1 ⁻¹' E1' ∩ sampleRestart rate 1 ⁻¹' E2' :=
              rfl
            have hE1_ae : sampleBefore rate 1 ⁻¹' E1' =ᵐ[μ] E1' := by
              filter_upwards [ae_nonexplosive_contactGraphicalMeasure] with ω' hlim
              exact hasOpenPath_sampleBefore_iff hr zero_le_one le_rfl le_rfl hlim
            have hE1_ge : p_jump ≤ μ.real (sampleBefore rate 1 ⁻¹' E1') := by
              rw [measureReal_def, measure_congr hE1_ae, ← measureReal_def]
              exact singleEdgeJump_prob_ge T hr (hadj i)
            have hE2_eq : μ.real (sampleRestart rate 1 ⁻¹' E2') = θ_half := by
              rw [(measurePreserving_sampleRestart rate 1).measureReal_preimage
                hE2'_meas.nullMeasurableSet,
                (measurePreserving_comapGraphicalSample (e i).injective).measureReal_preimage
                (measurableSet_localSurvivalEvent _ _ _ _).nullMeasurableSet]
              rfl
            have hind := indepFun_sampleBefore_sampleRestart (V := RegularTreeBranch k) rate 1
            rw [hGood_eq, measureReal_def,
              hind.measure_inter_preimage_eq_mul E1' E2' hE1'_meas hE2'_meas,
              ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hE2_eq]
            exact mul_le_mul_of_nonneg_right hE1_ge hhalf_pos.le
          let Fail : Set (ContactGraphicalSample (RegularTreeBranch k)) := ⋂ i : Fin M, (Good i)ᶜ
          have hFail_meas : MeasurableSet Fail :=
            MeasurableSet.iInter fun i ↦ (hGood_meas i).compl
          have hFail_prob : μ Fail ≤ ENNReal.ofReal ((1 - q₀) ^ M) := by
            have hind := iIndepFun_comapGraphicalSample_of_pairwise_disjoint hV_disj
            choose G hG_meas hG_eq using hGood_V
            have hFail_eq : Fail = ⋂ i ∈ (Finset.univ : Finset (Fin M)),
                comapGraphicalSample (Subtype.val : ↥(Vset i) → RegularTreeBranch k) ⁻¹' (G i)ᶜ :=
              by
              ext ω'
              simp only [Fail, mem_iInter, Finset.mem_univ, forall_const, mem_compl_iff,
                mem_preimage, hG_eq]
            rw [hFail_eq,
              (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) Finset.univ
                (fun i _ ↦ (hG_meas i).compl)]
            have hle_i (i : Fin M) :
                μ (comapGraphicalSample (Subtype.val : ↥(Vset i) → RegularTreeBranch k) ⁻¹' (G i)ᶜ)
                  ≤ ENNReal.ofReal (1 - q₀) := by
              have hcompl_eq :
                  comapGraphicalSample (Subtype.val : ↥(Vset i) → RegularTreeBranch k) ⁻¹' (G i)ᶜ =
                    (Good i)ᶜ := by rw [hG_eq i]; rfl
              rw [hcompl_eq, prob_compl_eq_one_sub (hGood_meas i)]
              have hgi : ENNReal.ofReal q₀ ≤ μ (Good i) := by
                have h := hGood_prob i
                rw [measureReal_def] at h
                exact (ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_toReal_le
              rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hq₀_pos.le]
              exact tsub_le_tsub_left hgi _
            calc
              ∏ i : Fin M,
                  μ (comapGraphicalSample (Subtype.val : ↥(Vset i) → RegularTreeBranch k) ⁻¹'
                    (G i)ᶜ)
                  ≤ ∏ _i : Fin M, ENNReal.ofReal (1 - q₀) := Finset.prod_le_prod fun i _ ↦ hle_i i
              _ = ENNReal.ofReal (1 - q₀) ^ M := by simp
              _ = ENNReal.ofReal ((1 - q₀) ^ M) := (ENNReal.ofReal_pow (by linarith) M).symm
          -- Show C A \ localSurvival ⊆ᵐ C A ∩ sampleRestart rate n ⁻¹' Fail
          have hsub_A : ∀ᵐ ω ∂μ,
              ω ∈ C A \ localSurvivalEvent T rate {o} o →
                ω ∈ C A ∩ sampleRestart rate (n : ℝ) ⁻¹' Fail := by
            have hall_loc : ∀ᵐ ω ∂μ, ∀ i : Fin M,
                (ω ∈ localSurvivalEvent T rate {o} (w i) ↔ ω ∈ localSurvivalEvent T rate {o} o) :=
              by
              rw [ae_all_iff]
              intro i
              exact ae_localSurvivalEvent_eq_of_reachable (G := T) hr {o} (hconn (w i) o)
            have hmp_n := measurePreserving_sampleRestart (V := RegularTreeBranch k) rate (n : ℝ)
            filter_upwards [ae_nonexplosive_contactGraphicalMeasure,
              hmp_n.quasiMeasurePreserving.ae ae_nonexplosive_contactGraphicalMeasure,
              ae_noArrival_at_contactGraphicalMeasure hr (n : ℝ),
              hmp_n.quasiMeasurePreserving.ae (ae_noArrival_at_contactGraphicalMeasure hr 1),
              ae_infectedSet_sampleBefore T hr (Nat.cast_nonneg n) le_rfl {o},
              hall_loc] with ω hlim hlim_n ⟨hno_rec_n, hno_arr_n⟩ ⟨hno_rec_1, hno_arr_1⟩ hbef hloc
                ⟨hCA, hnloc⟩
            refine ⟨hCA, ?_⟩
            rw [mem_preimage]
            simp only [Fail, mem_iInter, mem_compl_iff]
            intro i ⟨hjump, hsurv⟩
            apply hnloc
            rw [← hloc i]
            -- Concatenate: o (0) -> v i (n) -> w i (n+1) -> w i (n + (1 + s) > t)
            have hv_mem : v i ∈ (canonicalHarrisEnv rate ω).infectedSet T rate {o} (n : ℝ) := by
              rw [← hbef, hCA]; exact hvA i
            obtain ⟨u0, hu0, hp0⟩ := hv_mem
            simp only [Set.mem_singleton_iff] at hu0
            rw [hu0] at hp0
            have hp_jump_n : (canonicalHarrisEnv rate (sampleRestart rate (n : ℝ) ω)).HasOpenPath
                T rate 0 (v i) 1 (w i) :=
              ((hasOpenPath_sampleBefore_iff hr zero_le_one le_rfl le_rfl hlim_n).mp hjump).mono
                (subgraphOn_le T _) le_rfl
            intro t
            obtain ⟨s, hsgt, u2, hu2, hp2⟩ := hsurv (max t 0)
            simp only [Set.mem_singleton_iff] at hu2
            rw [hu2] at hp2
            rw [canonicalHarrisEnv_comapGraphicalSample] at hp2
            have hp2_T : (canonicalHarrisEnv rate
                (sampleRestart rate 1 (sampleRestart rate (n : ℝ) ω))).HasOpenPath
                T rate 0 (w i) s (w i) := by
              simpa only [SimpleGraph.Embedding.coe_toHom, he0 i] using hp2.map_hom (e i).toHom
            have hp2_n : (canonicalHarrisEnv rate (sampleRestart rate (n : ℝ) ω)).HasOpenPath
                T rate 1 (w i) (1 + s) (w i) := by
              have hiff := hasOpenPath_sampleRestart_iff (G := T) hr zero_le_one
                (a := 0) (b := s) le_rfl hlim_n hno_rec_1 hno_arr_1 (u := w i) (v := w i)
              simpa only [add_zero] using hiff.mp hp2_T
            have hp_tail_n : (canonicalHarrisEnv rate (sampleRestart rate (n : ℝ) ω)).HasOpenPath
                T rate 0 (v i) (1 + s) (w i) := hp_jump_n.trans hp2_n
            have hp_tail_full : (canonicalHarrisEnv rate ω).HasOpenPath
                T rate (n : ℝ) (v i) ((n : ℝ) + (1 + s)) (w i) := by
              have hiff := hasOpenPath_sampleRestart_iff (G := T) hr (Nat.cast_nonneg n)
                (a := 0) (b := 1 + s) le_rfl hlim hno_rec_n hno_arr_n (u := v i) (v := w i)
              simpa only [add_zero] using hiff.mp hp_tail_n
            refine ⟨(n : ℝ) + (1 + s), ?_, o, rfl, hp0.trans hp_tail_full⟩
            have hts : t < s := (le_max_left t 0).trans_lt hsgt
            have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            linarith
          obtain ⟨S_A, hS_A, hCA_eq⟩ := MeasurableSpace.measurableSet_comap.mp (hC_comap A)
          have hprod : μ (C A ∩ sampleRestart rate (n : ℝ) ⁻¹' Fail) = μ (C A) * μ Fail := by
            rw [← hCA_eq,
              (indepFun_sampleBefore_sampleRestart rate (n : ℝ)).measure_inter_preimage_eq_mul
                S_A Fail hS_A hFail_meas,
              (measurePreserving_sampleRestart rate (n : ℝ)).measure_preimage
                hFail_meas.nullMeasurableSet]
          exact (measure_mono_ae hsub_A).trans
            (hprod ▸ mul_le_mul_of_nonneg_left hFail_prob zero_le)
        -- Sum over countable BigFin
        have hE_sub_union : ∀ᵐ ω ∂μ,
            ω ∈ E_big n \ localSurvivalEvent T rate {o} o →
              ω ∈ ⋃ A : BigFin, (C A \ localSurvivalEvent T rate {o} o) := by
          filter_upwards [ae_infectedSet_sampleBefore T hr (Nat.cast_nonneg n) le_rfl {o}]
            with ω hbef ⟨⟨hfin, hcard_ge⟩, hnloc⟩
          rw [Set.mem_iUnion]
          let Af : Finset (RegularTreeBranch k) := hfin.toFinset
          have hAf_coe : (Af : Set (RegularTreeBranch k)) =
              (canonicalHarrisEnv rate ω).infectedSet T rate {o} (n : ℝ) := hfin.coe_toFinset
          have hAf_card : 4 * M ≤ Af.card := by
            rw [← hAf_coe, Set.encard_coe_eq_coe_finsetCard] at hcard_ge
            exact_mod_cast hcard_ge
          refine ⟨⟨Af, hAf_card⟩, ?_, hnloc⟩
          simp only [C, mem_ofPred_eq, hbef, hAf_coe]
        have hmeas_le : μ (E_big n \ localSurvivalEvent T rate {o} o) ≤
            ENNReal.ofReal ((1 - q₀) ^ M) := by
          calc
            μ (E_big n \ localSurvivalEvent T rate {o} o)
                ≤ μ (⋃ A : BigFin, (C A \ localSurvivalEvent T rate {o} o)) :=
                  measure_mono_ae hE_sub_union
            _ ≤ ∑' A : BigFin, μ (C A \ localSurvivalEvent T rate {o} o) := measure_iUnion_le _
            _ ≤ ∑' A : BigFin, μ (C A) * ENNReal.ofReal ((1 - q₀) ^ M) :=
                  tsum_le_tsum hA_bound
            _ = (∑' A : BigFin, μ (C A)) * ENNReal.ofReal ((1 - q₀) ^ M) := ENNReal.tsum_mul_right
            _ = μ (⋃ A : BigFin, C A) * ENNReal.ofReal ((1 - q₀) ^ M) := by
                  rw [measure_iUnion hC_disj hC_meas]
            _ ≤ 1 * ENNReal.ofReal ((1 - q₀) ^ M) :=
                  mul_le_mul_of_nonneg_right prob_le_one zero_le
            _ = ENNReal.ofReal ((1 - q₀) ^ M) := one_mul _
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmeas_le
      -- Exhaust D by U N := D ∩ (⋂ n ≥ N, E_big n) using tendsto_encard_atTop + ae_finite
      let U (N : ℕ) : Set (ContactGraphicalSample (RegularTreeBranch k)) :=
        D ∩ ⋂ n ≥ N, E_big n
      have hU_mono : Monotone U := fun N₁ N₂ hN ω ⟨hD, hI⟩ ↦
        ⟨hD, Set.mem_iInter₂.mpr fun n hn ↦ Set.mem_iInter₂.mp hI n (hN.trans hn)⟩
      have hD_ae_U : D =ᵐ[μ] ⋃ N : ℕ, U N := by
        have hdeg : ∀ v : RegularTreeBranch k, T.degree v ≤ k + 1 := fun v ↦
          (degree_regularTreeGraph (k + 1) v).le
        have hfin_all : ∀ᵐ ω ∂μ, ∀ n : ℕ,
            ((canonicalHarrisEnv rate ω).infectedSet T rate {o} (n : ℝ)).Finite := by
          rw [ae_all_iff]
          intro n
          simpa only [Finset.coe_singleton] using
            ae_finite_infectedSet_of_degree_le T rate hdeg (Nat.cast_nonneg n) {o}
        have hbig := ae_tendsto_encard_infectedSet_atTop_of_globalSurvival T hr hdeg {o} (4 * M)
        filter_upwards [hfin_all, hbig] with ω hfin hgrow
        simp only [Finset.coe_singleton] at hgrow
        constructor
        · intro hDω
          obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hgrow hDω.1)
          refine Set.mem_iUnion.mpr ⟨N, hDω, Set.mem_iInter₂.mpr fun n hn ↦ ⟨hfin n, ?_⟩⟩
          exact_mod_cast (hN n hn).le
        · intro hmem
          obtain ⟨_, hDω, _⟩ := Set.mem_iUnion.mp hmem
          exact hDω
      have hU_le (N : ℕ) : μ.real (U N) ≤ (1 - q₀) ^ M := by
        have hsub : U N ⊆ E_big N \ localSurvivalEvent T rate {o} o := fun ω ⟨hDω, hI⟩ ↦
          ⟨Set.mem_iInter₂.mp hI N le_rfl, hDω.2⟩
        exact (measureReal_mono hsub).trans (hstep_n N)
      have htend_U : Tendsto (fun N ↦ μ.real (U N)) atTop (𝓝 (μ.real D)) := by
        rw [measureReal_def, measure_congr hD_ae_U]
        exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
          (tendsto_measure_iUnion_atTop hU_mono)
      exact le_of_tendsto htend_U (Eventually.of_forall hU_le)
    have htend_zero : Tendsto (fun M : ℕ ↦ (1 - q₀) ^ M) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    exact le_antisymm (ge_of_tendsto htend_zero (Eventually.of_forall hD_le)) measureReal_nonneg
  -- Conclude conditional probability = 1
  have hD_meas_zero : μ D = 0 := by
    rw [measureReal_def] at hD_zero
    exact (ENNReal.toReal_eq_zero_iff (μ D)).mp hD_zero |>.resolve_right (measure_ne_top _ _)
  have hG_meas : MeasurableSet (globalSurvivalEvent T rate {o}) :=
    measurableSet_globalSurvivalEvent T rate {o}
  have hinter_eq : μ (globalSurvivalEvent T rate {o} ∩ localSurvivalEvent T rate {o} o) =
      μ (globalSurvivalEvent T rate {o}) := by
    have hunion : (globalSurvivalEvent T rate {o} ∩ localSurvivalEvent T rate {o} o) ∪ D =
        globalSurvivalEvent T rate {o} := Set.inter_union_sdiff _ _
    have hdisj : Disjoint (globalSurvivalEvent T rate {o} ∩ localSurvivalEvent T rate {o} o) D :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    calc
      μ (globalSurvivalEvent T rate {o} ∩ localSurvivalEvent T rate {o} o)
          = μ (globalSurvivalEvent T rate {o} ∩ localSurvivalEvent T rate {o} o) + μ D := by
            rw [hD_meas_zero, add_zero]
      _ = μ ((globalSurvivalEvent T rate {o} ∩ localSurvivalEvent T rate {o} o) ∪ D) := by
            have hD_meas := hG_meas.diff (measurableSet_localSurvivalEvent T rate {o} o)
            exact (measure_union hdisj hD_meas).symm
      _ = μ (globalSurvivalEvent T rate {o}) := by rw [hunion]
  rw [measureReal_def, cond_apply hG_meas, hinter_eq,
    ENNReal.inv_mul_cancel hglob_pos.ne' (measure_ne_top _ _), ENNReal.toReal_one]

end CriticalLocalAndConditional

end ProbabilityTheory
