module

public import PaperLib.Probability.ContactProcessPhaseTransition.TreeLocalSurvival

/-!
# Critical Global Extinction (C3) on Regular Trees

This module proves **Critical Global Extinction (C3)** for the contact process on the
$(k + 1)$-regular tree `SimpleGraph.regularTreeBranchGraph k` ($k \ge 2$):

1. **Half-tree finite balls and path localization**:
   `SimpleGraph.halfTreeBall`, `SimpleGraph.mem_halfTreeBall_iff`,
   `ProbabilityTheory.exists_halfTreeBall_hasOpenPath`, and
   `ProbabilityTheory.hasOpenPath_of_subgraphOn_range_emb`.
2. **Half-tree critical extinction**
   (`ProbabilityTheory.contactThetaVert_regularHalfTreeGraph_eq_zero_of_le`):
   if `ENNReal.ofReal rate ≤ contactCritRate (regularTreeBranchGraph k) .base`, then
   `contactThetaVert (regularHalfTreeGraph k) rate [] = 0`. The proof uses a three-slab
   finite-polynomial extinction recursion $q_{m + 1} \le f(q_m)$ with $f(1) = 1$, $f'(1) > 1$
   built from the tree handshake lemma `card_le_two_mul_card_halfTreeFreeVertices` and
   `continuous_contactSemigroup_rate`.
3. **Edge-cutting lemma and (C3)**
   (`ProbabilityTheory.contactThetaVert_regularTreeBranchGraph_eq_zero_of_half_and_local`,
   `ProbabilityTheory.globalSurvivalEvent_regularTreeBranchGraph_eq_zero_of_le`):
   when both half-tree global survival and tree local survival vanish, cutting the edge
   `{.base, .branch 0 []}` after its last infection time splits the process into two independent
   dying half-trees, yielding `contactThetaVert (regularTreeBranchGraph k) rate .base = 0`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph Set Function
open scoped ENNReal NNReal Topology BigOperators

namespace SimpleGraph

/-- Finite ball of radius `R` around `[]` in `regularHalfTreeGraph k`: all words of length `≤ R`.
-/
def halfTreeBall (k : ℕ) : ℕ → Finset (List (Fin k))
  | 0 => {[]}
  | R + 1 =>
      halfTreeBall k R ∪
        (halfTreeBall k R).biUnion fun u ↦ Finset.univ.image fun c : Fin k ↦ c :: u

/-- Membership in `halfTreeBall k R` is equivalent to `u.length ≤ R`. -/
theorem mem_halfTreeBall_iff {k R : ℕ} {u : List (Fin k)} :
    u ∈ halfTreeBall k R ↔ u.length ≤ R := by
  induction R generalizing u with
  | zero =>
    simp [halfTreeBall]
  | succ R ih =>
    simp only [halfTreeBall, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_univ, true_and, ih]
    constructor
    · rintro (h | ⟨v, hv, c, rfl⟩)
      · omega
      · simp only [List.length_cons]; omega
    · intro h
      cases u with
      | nil => exact Or.inl (Nat.zero_le R)
      | cons c v =>
        simp only [List.length_cons] at h
        exact Or.inr ⟨v, by omega, c, rfl⟩

/-- Monotonicity of `halfTreeBall k` in the radius. -/
theorem halfTreeBall_mono {k R₁ R₂ : ℕ} (h : R₁ ≤ R₂) :
    halfTreeBall k R₁ ⊆ halfTreeBall k R₂ := fun _ hu ↦
  mem_halfTreeBall_iff.mpr ((mem_halfTreeBall_iff.mp hu).trans h)

end SimpleGraph

namespace ProbabilityTheory

/-! ### Path localization and general embedding pullback -/

section PathLocalization

/-- Every open path in `regularHalfTreeGraph k` is contained in `halfTreeBall k R` for some `R`. -/
theorem exists_halfTreeBall_hasOpenPath {k : ℕ} {env : HarrisEnv (List (Fin k))}
    {rate s t : ℝ} {u v : List (Fin k)}
    (hp : env.HasOpenPath (regularHalfTreeGraph k) rate s u t v) :
    ∃ R : ℕ, env.HasOpenPath
      ((regularHalfTreeGraph k).subgraphOn (halfTreeBall k R : Set (List (Fin k)))) rate s u t v
    := by
  induction hp with
  | @residence a b x hab hfree =>
    exact ⟨x.length, .residence hab hfree⟩
  | @arrowStep a τ b x y z haτ hτb hfree harr _ ih =>
    obtain ⟨R', hR'⟩ := ih
    let R := max R' (max x.length y.length)
    refine ⟨R, .arrowStep haτ hτb hfree ⟨?_, harr.2⟩ ?_⟩
    · refine ⟨?_, ?_, harr.1⟩
      · exact Finset.mem_coe.mpr (mem_halfTreeBall_iff.mpr
          ((le_max_left x.length y.length).trans (le_max_right R' _)))
      · exact Finset.mem_coe.mpr (mem_halfTreeBall_iff.mpr
          ((le_max_right x.length y.length).trans (le_max_right R' _)))
    · refine hR'.mono (subgraphOn_mono _ ?_) le_rfl
      exact Finset.coe_subset.mpr (halfTreeBall_mono (le_max_left R' _))

/-- Any open path in `G.subgraphOn (Set.range e)` for a graph embedding `e : H ↪g G` pulls back to
an open path in `H` on `comapGraphicalSample e ω`. -/
theorem hasOpenPath_of_subgraphOn_range_emb {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (e : H ↪g G) (rate s t : ℝ) {u v : W} (ω : ContactGraphicalSample V)
    (hp : (canonicalHarrisEnv rate ω).HasOpenPath (G.subgraphOn (Set.range e)) rate s (e u) t (e v))
    : (canonicalHarrisEnv rate (comapGraphicalSample e ω)).HasOpenPath H rate s u t v := by
  rw [canonicalHarrisEnv_comapGraphicalSample]
  have haux : ∀ {a b : ℝ} {x y : V},
      (canonicalHarrisEnv rate ω).HasOpenPath (G.subgraphOn (Set.range e)) rate a x b y →
      ∀ (ux uy : W), x = e ux → y = e uy →
        ((canonicalHarrisEnv rate ω).comap e).HasOpenPath H rate a ux b uy := by
    intro a b x y hpath
    induction hpath with
    | @residence a b x hab hfree =>
      intro ux uy hx hy
      have huxy : ux = uy := e.injective (hx.symm.trans hy)
      subst huxy
      exact .residence hab (by rwa [HarrisEnv.isRecoveryFree_comap_iff, ← hx])
    | @arrowStep a τ b x y z haτ hτb hfree harr _ ih =>
      intro ux uz hx hz
      obtain ⟨_, hy_range, hxy⟩ := harr.1
      obtain ⟨uy, huy⟩ := hy_range
      refine .arrowStep haτ hτb (by rwa [HarrisEnv.isRecoveryFree_comap_iff, ← hx])
        ⟨e.map_rel_iff.mp (by rw [← hx, huy]; exact hxy), ?_⟩
        (ih uy uz huy.symm hz)
      simpa only [HarrisEnv.comap_arrows, ← hx, huy] using harr.2
  exact haux hp u v rfl rfl

end PathLocalization

/-! ### Half-tree critical extinction via finite-polynomial recursion -/

section HalfTreeCriticalExtinction

/-- **Half-tree critical extinction**: for $k \ge 2$ and `rate` at or below the weak critical rate
of `regularTreeBranchGraph k`, the contact process on `regularHalfTreeGraph k` dies out almost
surely. -/
theorem contactThetaVert_regularHalfTreeGraph_eq_zero_of_le {k : ℕ} (hk : 2 ≤ k) {rate : ℝ}
    (hle : ENNReal.ofReal rate ≤ contactCritRate (regularTreeBranchGraph k) .base) :
    contactThetaVert (regularHalfTreeGraph k) rate [] = 0 := by
  classical
  by_contra hne
  have hk1 : 1 ≤ k := by omega
  let G := regularHalfTreeGraph k
  let μ := contactGraphicalMeasure (List (Fin k))
  let θ : ℝ := contactThetaVert G rate []
  have hθ_nn : 0 ≤ θ := by
    dsimp only [θ]
    rw [← contactGraphicalMeasure_real_globalSurvivalEvent_singleton_eq]
    exact measureReal_nonneg
  have hθ_pos : 0 < θ := lt_of_le_of_ne hθ_nn (Ne.symm hne)
  have hr : 0 < rate := by
    by_contra hnp
    push Not at hnp
    have h0 := contactThetaVert_eq_zero_of_nonpos G hnp []
    linarith
  have hθ_eq : μ.real (globalSurvivalEvent G rate {[]}) = θ :=
    contactGraphicalMeasure_real_globalSurvivalEvent_singleton_eq G rate []
  -- Step 1: pick M, T₀ ≥ 1, R so that E_{B_R, rate}[|ξ_{T₀}|] > 4 / p_jump_half
  let p_jump_half : ℝ := Real.exp (-2) * (1 - Real.exp (-(rate / 2)))
  have hp_half_pos : 0 < p_jump_half := by
    refine mul_pos (Real.exp_pos _) ?_
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hr))]
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (12 / (p_jump_half * θ))
  have hM_mul : 4 / p_jump_half < (M : ℝ) * (θ / 3) := by
    have hpos_den : 0 < p_jump_half * θ := mul_pos hp_half_pos hθ_pos
    have h1 : 12 < (M : ℝ) * (p_jump_half * θ) := (div_lt_iff₀ hpos_den).mp hM_gt
    rw [div_lt_iff₀ hp_half_pos]
    linarith
  -- Find T₀ ≥ 1 with P(ξ_{T₀} finite ∧ M ≤ |ξ_{T₀}|) > θ / 2
  have hT₀_ex : ∃ T₀ : ℕ, 1 ≤ T₀ ∧
      θ / 2 < μ.real {ω | ((canonicalHarrisEnv rate ω).infectedSet G rate {[]} (T₀ : ℝ)).Finite ∧
        (M : ℕ∞) ≤ ((canonicalHarrisEnv rate ω).infectedSet G rate {[]} (T₀ : ℝ)).encard} := by
    let U (N : ℕ) : Set (ContactGraphicalSample (List (Fin k))) :=
      globalSurvivalEvent G rate {[]} ∩ ⋂ n ≥ N,
        {ω | ((canonicalHarrisEnv rate ω).infectedSet G rate {[]} (n : ℝ)).Finite ∧
          (M : ℕ∞) ≤ ((canonicalHarrisEnv rate ω).infectedSet G rate {[]} (n : ℝ)).encard}
    have hU_mono : Monotone U := fun N₁ N₂ hN ω ⟨hS, hI⟩ ↦
      ⟨hS, Set.mem_iInter₂.mpr fun n hn ↦ Set.mem_iInter₂.mp hI n (hN.trans hn)⟩
    have hfin_all : ∀ᵐ ω ∂μ, ∀ n : ℕ,
        ((canonicalHarrisEnv rate ω).infectedSet G rate {[]} (n : ℝ)).Finite := by
      rw [ae_all_iff]
      intro n
      simpa only [Finset.coe_singleton] using
        ae_finite_infectedSet_of_degree_le G rate (degree_regularHalfTreeGraph_le k)
          (Nat.cast_nonneg n) {[]}
    have hgrow := ae_tendsto_encard_infectedSet_atTop_of_globalSurvival G hr
      (degree_regularHalfTreeGraph_le k) {[]} M
    have hG_ae : globalSurvivalEvent G rate {[]} =ᵐ[μ] ⋃ N : ℕ, U N := by
      filter_upwards [hfin_all, hgrow] with ω hfin hg
      simp only [Finset.coe_singleton] at hg
      constructor
      · intro hS
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hg hS)
        refine Set.mem_iUnion.mpr ⟨N, hS, Set.mem_iInter₂.mpr fun n hn ↦ ⟨hfin n, ?_⟩⟩
        exact_mod_cast (hN n hn).le
      · intro hmem
        obtain ⟨_, hS, _⟩ := Set.mem_iUnion.mp hmem
        exact hS
    have htend : Tendsto (fun N ↦ μ.real (U N)) atTop (𝓝 θ) := by
      rw [← hθ_eq, measureReal_def, measure_congr hG_ae]
      exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
        (tendsto_measure_iUnion_atTop hU_mono)
    obtain ⟨N, hN⟩ := (htend.eventually (eventually_gt_nhds (by linarith : θ / 2 < θ))).exists
    refine ⟨max N 1, le_max_right N 1, hN.trans_le (measureReal_mono ?_)⟩
    intro ω ⟨_, hI⟩
    exact Set.mem_iInter₂.mp hI (max N 1) (le_max_left N 1)
  obtain ⟨T₀, hT₀, hT₀_prob⟩ := hT₀_ex
  -- Localize to a finite ball halfTreeBall k R with P(|ξ_{T₀}^{B_R}| ≥ M) > θ / 3
  let BallBig (R : ℕ) : Set (ContactGraphicalSample (List (Fin k))) :=
    {ω | M ≤ ((halfTreeBall k R).filter fun x ↦
      x ∈ (canonicalHarrisEnv rate ω).infectedSet
        (G.subgraphOn (halfTreeBall k R : Set (List (Fin k)))) rate {[]} (T₀ : ℝ)).card}
  have hBall_mono : Monotone BallBig := fun R₁ R₂ hR ω hω ↦ by
    refine hω.trans (Finset.card_le_card fun x hx ↦ ?_)
    simp only [Finset.mem_filter] at hx ⊢
    refine ⟨halfTreeBall_mono hR hx.1, ?_⟩
    obtain ⟨u, hu, hp⟩ := hx.2
    exact ⟨u, hu, hp.mono (subgraphOn_mono G (Finset.coe_subset.mpr (halfTreeBall_mono hR))) le_rfl⟩
  have hBall_sub :
      {ω | ((canonicalHarrisEnv rate ω).infectedSet G rate {[]} (T₀ : ℝ)).Finite ∧
        (M : ℕ∞) ≤ ((canonicalHarrisEnv rate ω).infectedSet G rate {[]} (T₀ : ℝ)).encard} ⊆
        ⋃ R : ℕ, BallBig R := by
    intro ω ⟨hfin, hcard⟩
    let F : Finset (List (Fin k)) := hfin.toFinset
    have hF_card : M ≤ F.card := by
      rw [← hfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard] at hcard
      exact_mod_cast hcard
    have hex_R : ∀ v ∈ F, ∃ R_v : ℕ,
        v ∈ (canonicalHarrisEnv rate ω).infectedSet
          (G.subgraphOn (halfTreeBall k R_v : Set (List (Fin k)))) rate {[]} (T₀ : ℝ) := by
      intro v hv
      have hv_mem : v ∈ (canonicalHarrisEnv rate ω).infectedSet G rate {[]} (T₀ : ℝ) :=
        hfin.mem_toFinset.mp hv
      obtain ⟨u, hu, hp⟩ := hv_mem
      obtain ⟨R_v, hRv⟩ := exists_halfTreeBall_hasOpenPath hp
      exact ⟨R_v, u, hu, hRv⟩
    let Rf : List (Fin k) → ℕ := fun v ↦
      if hv : v ∈ F then max v.length (Classical.choose (hex_R v hv)) else 0
    let R : ℕ := F.sup Rf
    refine Set.mem_iUnion.mpr ⟨R, ?_⟩
    refine hF_card.trans (Finset.card_le_card fun v hv ↦ ?_)
    have hle_R : Rf v ≤ R := Finset.le_sup hv
    simp only [Rf, hv, ↓reduceDIte] at hle_R
    rw [Finset.mem_filter]
    refine ⟨mem_halfTreeBall_iff.mpr ((le_max_left _ _).trans hle_R), ?_⟩
    obtain ⟨u, hu, hp⟩ := Classical.choose_spec (hex_R v hv)
    exact ⟨u, hu, hp.mono (subgraphOn_mono G
      (Finset.coe_subset.mpr (halfTreeBall_mono ((le_max_right _ _).trans hle_R)))) le_rfl⟩
  have hR_ex : ∃ R : ℕ, θ / 3 < μ.real (BallBig R) := by
    have hlim_ge : θ / 2 < μ.real (⋃ R : ℕ, BallBig R) :=
      hT₀_prob.trans_le (measureReal_mono hBall_sub)
    have htend : Tendsto (fun R ↦ μ.real (BallBig R)) atTop (𝓝 (μ.real (⋃ R : ℕ, BallBig R))) := by
      rw [measureReal_def]
      exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
        (tendsto_measure_iUnion_atTop hBall_mono)
    exact (htend.eventually (eventually_gt_nhds (by linarith : θ / 3 < _))).exists
  obtain ⟨R, hR_prob⟩ := hR_ex
  -- Step 2: express E[|ξ_{T₀}^{B_R, r}|] via contactSemigroup on H := G.induce B_R and lower rate
  let B : Finset (List (Fin k)) := halfTreeBall k R
  let H : SimpleGraph ↥(B : Set (List (Fin k))) := G.induce (B : Set (List (Fin k)))
  have hroot_mem : ([] : List (Fin k)) ∈ (B : Set (List (Fin k))) :=
    Finset.mem_coe.mpr (mem_halfTreeBall_iff.mpr (Nat.zero_le R))
  let root' : ↥(B : Set (List (Fin k))) := ⟨[], hroot_mem⟩
  let f_card : Finset ↥(B : Set (List (Fin k))) → ℝ := fun η ↦ (η.card : ℝ)
  have hsemi_rate_gt : 4 / p_jump_half < contactSemigroup H rate (T₀ : ℝ) f_card {root'} := by
    rw [← integral_canonicalHarrisEnv_eq_contactSemigroup H rate f_card {root'}
      (Nat.cast_nonneg T₀)]
    let S' : Set (ContactGraphicalSample ↥(B : Set (List (Fin k)))) :=
      {ω' | M ≤ (Finset.univ.filter fun x : ↥(B : Set (List (Fin k))) ↦
        @decide (x ∈ (canonicalHarrisEnv rate ω').infectedSet H rate (({root'} : Finset _) : Set _)
          (T₀ : ℝ)) (Classical.propDecidable _)).card}
    have hS'_meas : MeasurableSet S' := by
      have hcard_meas : Measurable (fun ω' : ContactGraphicalSample ↥(B : Set (List (Fin k))) ↦
          (Finset.univ.filter fun x : ↥(B : Set (List (Fin k))) ↦
            @decide (x ∈ (canonicalHarrisEnv rate ω').infectedSet H rate
              (({root'} : Finset _) : Set _) (T₀ : ℝ)) (Classical.propDecidable _)).card) := by
        have hsum : (fun ω' : ContactGraphicalSample ↥(B : Set (List (Fin k))) ↦
            (Finset.univ.filter fun x : ↥(B : Set (List (Fin k))) ↦
              @decide (x ∈ (canonicalHarrisEnv rate ω').infectedSet H rate
                (({root'} : Finset _) : Set _) (T₀ : ℝ)) (Classical.propDecidable _)).card) =
            fun ω' ↦ ∑ x : ↥(B : Set (List (Fin k))),
              ({ω'' | x ∈ (canonicalHarrisEnv rate ω'').infectedSet H rate
                (({root'} : Finset _) : Set _) (T₀ : ℝ)}).indicator (fun _ ↦ (1 : ℕ)) ω' := by
          ext ω'
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Set.indicator_apply]
          by_cases hx : x ∈ (canonicalHarrisEnv rate ω').infectedSet H rate
              (({root'} : Finset _) : Set _) (T₀ : ℝ)
          · simp only [mem_ofPred_eq, hx, ↓reduceIte, decide_true]
          · simp only [mem_ofPred_eq, hx, ↓reduceIte, decide_false, Bool.false_eq_true]
        rw [hsum]
        refine Finset.measurable_sum Finset.univ fun x _ ↦ measurable_const.indicator ?_
        exact measurableSet_mem_infectedSet H rate _ x measurable_const
      exact measurableSet_Ici.preimage hcard_meas
    have hpre_eq : comapGraphicalSample (Subtype.val : ↥(B : Set (List (Fin k))) → List (Fin k)) ⁻¹'
        S' = BallBig R := by
      ext ω
      simp only [S', BallBig, mem_preimage, mem_ofPred_eq]
      have hcard_eq : (Finset.univ.filter fun x : ↥(B : Set (List (Fin k))) ↦
          @decide (x ∈ (canonicalHarrisEnv rate (comapGraphicalSample Subtype.val ω)).infectedSet
            H rate (({root'} : Finset _) : Set _) (T₀ : ℝ)) (Classical.propDecidable _)).card =
          (B.filter fun x ↦ x ∈ (canonicalHarrisEnv rate ω).infectedSet
            (G.subgraphOn (B : Set (List (Fin k)))) rate {[]} (T₀ : ℝ)).card := by
        refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
            Finset.coe_singleton, HarrisEnv.mem_infectedSet, Set.mem_singleton_iff,
            exists_eq_left] at hx ⊢
          exact ⟨x.2, (hasOpenPath_subgraphOn_iff_induce G (B : Set _) rate 0 (T₀ : ℝ)
            hroot_mem x.2 ω).mpr hx⟩
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro y hy
          simp only [Finset.mem_filter, HarrisEnv.mem_infectedSet, Set.mem_singleton_iff,
            exists_eq_left] at hy
          refine ⟨⟨y, hy.1⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
            Finset.coe_singleton, HarrisEnv.mem_infectedSet, Set.mem_singleton_iff,
            exists_eq_left]
          exact (hasOpenPath_subgraphOn_iff_induce G (B : Set _) rate 0 (T₀ : ℝ)
            hroot_mem hy.1 ω).mp hy.2
      rw [hcard_eq]
    have hS'_prob : θ / 3 < (contactGraphicalMeasure ↥(B : Set (List (Fin k)))).real S' := by
      rw [← (measurePreserving_comapGraphicalSample (Subtype.val_injective)).measureReal_preimage
        hS'_meas.nullMeasurableSet, hpre_eq]
      exact hR_prob
    have hint_g : Integrable (fun ω' : ContactGraphicalSample ↥(B : Set (List (Fin k))) ↦
        f_card (Finset.univ.filter fun x ↦
          @decide (x ∈ (canonicalHarrisEnv rate ω').infectedSet H rate
            (({root'} : Finset _) : Set _) (T₀ : ℝ)) (Classical.propDecidable _)))
        (contactGraphicalMeasure ↥(B : Set (List (Fin k)))) := by
      have hsum : (fun ω' : ContactGraphicalSample ↥(B : Set (List (Fin k))) ↦
          f_card (Finset.univ.filter fun x ↦
            @decide (x ∈ (canonicalHarrisEnv rate ω').infectedSet H rate
              (({root'} : Finset _) : Set _) (T₀ : ℝ)) (Classical.propDecidable _))) =
          fun ω' ↦ ∑ x : ↥(B : Set (List (Fin k))),
            ({ω'' | x ∈ (canonicalHarrisEnv rate ω'').infectedSet H rate
              (({root'} : Finset _) : Set _) (T₀ : ℝ)}).indicator (fun _ ↦ (1 : ℝ)) ω' := by
        ext ω'
        simp only [f_card, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Set.indicator_apply]
        by_cases hx : x ∈ (canonicalHarrisEnv rate ω').infectedSet H rate
            (({root'} : Finset _) : Set _) (T₀ : ℝ)
        · simp only [mem_ofPred_eq, hx, ↓reduceIte, decide_true, Nat.cast_one]
        · simp only [mem_ofPred_eq, hx, ↓reduceIte, decide_false, Bool.false_eq_true, Nat.cast_zero]
      rw [hsum]
      exact integrable_finsetSum Finset.univ fun x _ ↦
        (integrable_const (1 : ℝ)).indicator (measurableSet_mem_infectedSet H rate _ x
          measurable_const)
    have hmarkov : (M : ℝ) * (contactGraphicalMeasure ↥(B : Set (List (Fin k)))).real S' ≤
        ∫ ω', f_card (Finset.univ.filter fun x ↦
          @decide (x ∈ (canonicalHarrisEnv rate ω').infectedSet H rate
            (({root'} : Finset _) : Set _) (T₀ : ℝ)) (Classical.propDecidable _))
          ∂(contactGraphicalMeasure ↥(B : Set (List (Fin k)))) := by
      have hle_ind : ∀ ω', S'.indicator (fun _ ↦ (M : ℝ)) ω' ≤
          f_card (Finset.univ.filter fun x ↦
            @decide (x ∈ (canonicalHarrisEnv rate ω').infectedSet H rate
              (({root'} : Finset _) : Set _) (T₀ : ℝ)) (Classical.propDecidable _)) := by
        intro ω'
        by_cases hω' : ω' ∈ S'
        · rw [Set.indicator_of_mem hω']
          dsimp only [S', mem_ofPred_eq] at hω'
          dsimp only [f_card]
          exact_mod_cast hω'
        · rw [Set.indicator_of_notMem hω']
          exact Nat.cast_nonneg _
      have hint_ind : Integrable (S'.indicator (fun _ ↦ (M : ℝ)))
          (contactGraphicalMeasure ↥(B : Set (List (Fin k)))) :=
        (integrable_const (M : ℝ)).indicator hS'_meas
      calc
        (M : ℝ) * (contactGraphicalMeasure ↥(B : Set (List (Fin k)))).real S'
            = ∫ ω', S'.indicator (fun _ ↦ (M : ℝ)) ω'
                ∂(contactGraphicalMeasure ↥(B : Set (List (Fin k)))) := by
              rw [integral_indicator_const _ hS'_meas, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω', f_card (Finset.univ.filter fun x ↦
              @decide (x ∈ (canonicalHarrisEnv rate ω').infectedSet H rate
                (({root'} : Finset _) : Set _) (T₀ : ℝ)) (Classical.propDecidable _))
              ∂(contactGraphicalMeasure ↥(B : Set (List (Fin k)))) :=
              integral_mono hint_ind hint_g hle_ind
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hmul_strict : (M : ℝ) * (θ / 3) ≤
        (M : ℝ) * (contactGraphicalMeasure ↥(B : Set (List (Fin k)))).real S' :=
      mul_le_mul_of_nonneg_left hS'_prob.le hM_nn
    exact hM_mul.trans_le (hmul_strict.trans hmarkov)
  -- Use continuity in rate to drop to rate' ∈ (rate / 2, rate)
  have hcont := continuous_contactSemigroup_rate H (T₀ : ℝ) f_card {root'}
  have hopen := hcont.continuousAt.eventually
    (eventually_gt_nhds hsemi_rate_gt)
  rw [Metric.eventually_nhds_iff] at hopen
  obtain ⟨ε, hε_pos, hε⟩ := hopen
  let rate' : ℝ := rate - min (rate / 4) (ε / 2)
  have hr'_pos : 0 < rate' := by
    dsimp only [rate']
    have hmin : min (rate / 4) (ε / 2) ≤ rate / 4 := min_le_left _ _
    linarith
  have hr'_ge_half : rate / 2 ≤ rate' := by
    dsimp only [rate']
    have hmin : min (rate / 4) (ε / 2) ≤ rate / 4 := min_le_left _ _
    linarith
  have hr'_lt : rate' < rate := by
    dsimp only [rate']
    have hmin_pos : 0 < min (rate / 4) (ε / 2) := lt_min (by positivity) (by positivity)
    linarith
  have hsemi_rate'_gt : 4 / p_jump_half < contactSemigroup H rate' (T₀ : ℝ) f_card {root'} := by
    apply hε
    rw [Real.dist_eq]
    have hmin_pos : 0 < min (rate / 4) (ε / 2) := lt_min (by positivity) (by positivity)
    have hmin_le : min (rate / 4) (ε / 2) ≤ ε / 2 := min_le_right _ _
    have habs : |rate' - rate| = min (rate / 4) (ε / 2) := by
      rw [show rate' - rate = -min (rate / 4) (ε / 2) by dsimp only [rate']; ring,
        abs_neg, abs_of_pos hmin_pos]
    linarith
  -- Step 3: Three-slab finite-polynomial extinction recursion at rate'
  let p_jump' : ℝ := Real.exp (-2) * (1 - Real.exp (-rate'))
  have hp'_ge : p_jump_half ≤ p_jump' := by
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    have hexp : Real.exp (-rate') ≤ Real.exp (-(rate / 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hp'_pos : 0 < p_jump' := hp_half_pos.trans_le hp'_ge
  -- Define A-events and J-events on single slabs of lengths T₀ and 1
  let evA0 (A : Finset (List (Fin k))) : Set (ContactGraphicalSample (List (Fin k))) :=
    {ω' | (canonicalHarrisEnv rate' ω').infectedSet (G.subgraphOn (B : Set _)) rate' {[]} (T₀ : ℝ)
      = (A : Set (List (Fin k)))}
  have hevA0_meas (A : Finset (List (Fin k))) : MeasurableSet (evA0 A) := by
    have heq : evA0 A = ⋂ x : List (Fin k),
        if x ∈ A then
          {ω' | x ∈ (canonicalHarrisEnv rate' ω').infectedSet
            (G.subgraphOn (B : Set _)) rate' {[]} (T₀ : ℝ)}
        else
          {ω' | x ∈ (canonicalHarrisEnv rate' ω').infectedSet
            (G.subgraphOn (B : Set _)) rate' {[]} (T₀ : ℝ)}ᶜ := by
      ext ω'
      simp only [evA0, mem_ofPred_eq, Set.ext_iff, Finset.mem_coe, mem_iInter]
      refine forall_congr' fun x ↦ ?_
      by_cases hx : x ∈ A <;> simp [hx]
    rw [heq]
    refine MeasurableSet.iInter fun x ↦ ?_
    split_ifs
    · exact measurableSet_mem_infectedSet _ _ _ _ measurable_const
    · exact (measurableSet_mem_infectedSet _ _ _ _ measurable_const).compl
  have hevA0_disj : Pairwise (Disjoint on evA0) := fun A₁ A₂ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (Finset.coe_injective (h1.symm.trans h2))
  have hevA0_cover : (⋃ A ∈ B.powerset, evA0 A) = Set.univ := by
    ext ω'
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Finset.mem_powerset]
    let Af : Finset (List (Fin k)) := B.filter fun x ↦
      x ∈ (canonicalHarrisEnv rate' ω').infectedSet (G.subgraphOn (B : Set _)) rate' {[]} (T₀ : ℝ)
    refine ⟨Af, Finset.filter_subset _ _, ?_⟩
    ext x
    simp only [Af, Finset.mem_coe, Finset.mem_filter, iff_and_self]
    intro hx
    obtain ⟨u, hu, hp⟩ := hx
    simp only [Set.mem_singleton_iff] at hu
    rw [hu] at hp
    cases hp with
    | residence _ _ => exact hroot_mem
    | arrowStep _ _ _ harr hrest =>
      have hlast : ∀ {a b : ℝ} {y z : List (Fin k)},
          (canonicalHarrisEnv rate' ω').HasOpenPath (G.subgraphOn (B : Set _)) rate' a y b z →
          y ∈ B → z ∈ B := by
        intro a b y z hpath hy
        induction hpath with
        | residence _ _ => exact hy
        | arrowStep _ _ _ ha _ ih => exact ih ha.1.2.1
      exact hlast hrest harr.1.2.1
  -- Free-child choice for each A : Finset (List (Fin k))
  choose ch hch_disj hch_pair using fun A : Finset (List (Fin k)) ↦
    exists_disjoint_freeChild_subtrees hk1 A
  let jumpSet (A : Finset (List (Fin k))) (v : List (Fin k)) :
      Set (ContactGraphicalSample (List (Fin k))) :=
    {ω' | (canonicalHarrisEnv rate' ω').HasOpenPath (G.subgraphOn {v, ch A v :: v}) rate'
      0 v 1 (ch A v :: v)}
  have hjumpSet_meas (A : Finset (List (Fin k))) (v : List (Fin k)) :
      MeasurableSet (jumpSet A v) := by
    convert measurableSet_mem_infectedSet (G.subgraphOn {v, ch A v :: v}) rate' {v} (ch A v :: v)
      (ft := fun _ ↦ (1 : ℝ)) measurable_const using 1
    ext ω'; simp [jumpSet, HarrisEnv.mem_infectedSet]
  let evJ0 (A J : Finset (List (Fin k))) : Set (ContactGraphicalSample (List (Fin k))) :=
    ⋂ v ∈ halfTreeFreeVertices A, if v ∈ J then jumpSet A v else (jumpSet A v)ᶜ
  have hevJ0_meas (A J : Finset (List (Fin k))) : MeasurableSet (evJ0 A J) := by
    refine MeasurableSet.biInter (Finset.countable_toSet _) fun v _ ↦ ?_
    split_ifs
    · exact hjumpSet_meas A v
    · exact (hjumpSet_meas A v).compl
  have hevJ0_disj (A : Finset (List (Fin k))) :
      Set.Pairwise ((halfTreeFreeVertices A).powerset : Set (Finset (List (Fin k))))
        (Disjoint on evJ0 A) := by
    intro J₁ hJ₁ J₂ hJ₂ hne
    change Disjoint (evJ0 A J₁) (evJ0 A J₂)
    rw [Set.disjoint_left]
    intro ω' h1 h2
    apply hne
    ext v
    have hsub₁ : J₁ ⊆ halfTreeFreeVertices A := Finset.mem_powerset.mp hJ₁
    have hsub₂ : J₂ ⊆ halfTreeFreeVertices A := Finset.mem_powerset.mp hJ₂
    by_cases hv : v ∈ halfTreeFreeVertices A
    · have h1v := Set.mem_iInter₂.mp h1 v hv
      have h2v := Set.mem_iInter₂.mp h2 v hv
      by_cases hv1 : v ∈ J₁ <;> by_cases hv2 : v ∈ J₂
      · simp only [hv1, hv2]
      · simp only [hv1, hv2, ↓reduceIte, Set.mem_compl_iff] at h1v h2v
        exact absurd h1v h2v
      · simp only [hv1, hv2, ↓reduceIte, Set.mem_compl_iff] at h1v h2v
        exact absurd h2v h1v
      · simp only [hv1, hv2]
    · exact ⟨fun h ↦ absurd (hsub₁ h) hv, fun h ↦ absurd (hsub₂ h) hv⟩
  have hevJ0_cover (A : Finset (List (Fin k))) :
      (⋃ J ∈ (halfTreeFreeVertices A).powerset, evJ0 A J) = Set.univ := by
    ext ω'
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Finset.mem_powerset]
    refine ⟨(halfTreeFreeVertices A).filter fun v ↦ ω' ∈ jumpSet A v, Finset.filter_subset _ _, ?_⟩
    simp only [evJ0, mem_iInter]
    intro v hv
    by_cases h : ω' ∈ jumpSet A v <;> simp [hv, h]
  -- Define the polynomial f(s) = ∑_{A ⊆ B} ∑_{J ⊆ F(A)} pA(A) * pJ(A, J) * s ^ J.card
  let pA (A : Finset (List (Fin k))) : ℝ := μ.real (evA0 A)
  let pJ (A J : Finset (List (Fin k))) : ℝ := μ.real (evJ0 A J)
  let f : ℝ → ℝ := fun s ↦
    ∑ A ∈ B.powerset, ∑ J ∈ (halfTreeFreeVertices A).powerset, pA A * pJ A J * s ^ J.card
  have hpJ_sum_one (A : Finset (List (Fin k))) :
      ∑ J ∈ (halfTreeFreeVertices A).powerset, pJ A J = 1 := by
    have h := measure_biUnion_finset (μ := μ) (hevJ0_disj A) fun J _ ↦ hevJ0_meas A J
    rw [hevJ0_cover A, measure_univ] at h
    have hreal := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)] at hreal
    simpa only [pJ, measureReal_def] using hreal.symm
  have hpA_sum_one : ∑ A ∈ B.powerset, pA A = 1 := by
    have h := measure_biUnion_finset (μ := μ) (s := B.powerset)
      (hevA0_disj.set_pairwise _) fun A _ ↦ hevA0_meas A
    rw [hevA0_cover, measure_univ] at h
    have hreal := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)] at hreal
    simpa only [pA, measureReal_def] using hreal.symm
  have hf_one : f 1 = 1 := by
    simp only [f, one_pow, mul_one, ← Finset.mul_sum, hpJ_sum_one, mul_one, hpA_sum_one]
  have hf_mono : MonotoneOn f (Set.Icc 0 1) := by
    intro s₁ hs₁ s₂ hs₂ h12
    refine Finset.sum_le_sum fun A _ ↦ Finset.sum_le_sum fun J _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₁.1 h12 _)
      (mul_nonneg measureReal_nonneg measureReal_nonneg)
  -- Compute expected infected size in B at rate' as ∑ A ∈ B.powerset, pA A * A.card
  have hmean_A : ∑ A ∈ B.powerset, pA A * (A.card : ℝ) =
      contactSemigroup H rate' (T₀ : ℝ) f_card {root'} := by
    rw [← integral_canonicalHarrisEnv_eq_contactSemigroup H rate' f_card {root'}
      (Nat.cast_nonneg T₀)]
    let g_B : ContactGraphicalSample (List (Fin k)) → ℝ := fun ω' ↦
      ∑ A ∈ B.powerset, (evA0 A).indicator (fun _ ↦ (A.card : ℝ)) ω'
    have hg_B_int : ∫ ω', g_B ω' ∂μ = ∑ A ∈ B.powerset, pA A * (A.card : ℝ) := by
      dsimp only [g_B]
      rw [integral_finsetSum _ fun A _ ↦ (integrable_const (A.card : ℝ)).indicator (hevA0_meas A)]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [integral_indicator_const _ (hevA0_meas A), smul_eq_mul]
    have hg_B_eq : g_B = fun ω' ↦
        f_card (Finset.univ.filter fun x : ↥(B : Set (List (Fin k))) ↦
          @decide (x ∈ (canonicalHarrisEnv rate' (comapGraphicalSample Subtype.val ω')).infectedSet
            H rate' (({root'} : Finset _) : Set _) (T₀ : ℝ)) (Classical.propDecidable _)) := by
      ext ω'
      have hcov : ω' ∈ ⋃ A ∈ B.powerset, evA0 A := by rw [hevA0_cover]; trivial
      obtain ⟨A₀, hA₀_pow, hA₀_mem⟩ := Set.mem_iUnion₂.mp hcov
      have hsum_single : g_B ω' = (A₀.card : ℝ) := by
        dsimp only [g_B]
        rw [Finset.sum_eq_single A₀]
        · rw [Set.indicator_of_mem hA₀_mem]
        · intro A _ hne
          rw [Set.indicator_of_notMem]
          intro hmem
          exact Set.disjoint_left.mp (hevA0_disj hne) hmem hA₀_mem
        · intro hnot; exact absurd hA₀_pow hnot
      rw [hsum_single]
      dsimp only [f_card]
      congr 1
      refine Finset.card_bij (fun x _ ↦ ⟨x, Finset.mem_powerset.mp hA₀_pow ‹_›⟩) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          Finset.coe_singleton, HarrisEnv.mem_infectedSet, Set.mem_singleton_iff, exists_eq_left]
        have hx_inf : x ∈ (canonicalHarrisEnv rate' ω').infectedSet
            (G.subgraphOn (B : Set _)) rate' {[]} (T₀ : ℝ) := by
          rw [show (canonicalHarrisEnv rate' ω').infectedSet (G.subgraphOn (B : Set _)) rate'
            {[]} (T₀ : ℝ) = (A₀ : Set _) from hA₀_mem]
          exact hx
        obtain ⟨u, hu, hp⟩ := hx_inf
        simp only [Set.mem_singleton_iff] at hu
        rw [hu] at hp
        exact (hasOpenPath_subgraphOn_iff_induce G (B : Set _) rate' 0 (T₀ : ℝ)
          hroot_mem (Finset.mem_powerset.mp hA₀_pow hx) ω').mp hp
      · intro x₁ _ x₂ _ h
        exact congrArg Subtype.val h
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          Finset.coe_singleton, HarrisEnv.mem_infectedSet, Set.mem_singleton_iff,
          exists_eq_left] at hy
        have hy_inf : y.1 ∈ (canonicalHarrisEnv rate' ω').infectedSet
            (G.subgraphOn (B : Set _)) rate' {[]} (T₀ : ℝ) :=
          ⟨[], rfl, (hasOpenPath_subgraphOn_iff_induce G (B : Set _) rate' 0 (T₀ : ℝ)
            hroot_mem y.2 ω').mpr hy⟩
        rw [show (canonicalHarrisEnv rate' ω').infectedSet (G.subgraphOn (B : Set _)) rate'
          {[]} (T₀ : ℝ) = (A₀ : Set _) from hA₀_mem] at hy_inf
        exact ⟨y.1, hy_inf, Subtype.ext rfl⟩
    rw [← hg_B_int, hg_B_eq]
    have hmeas_int : Measurable (fun ω' : ContactGraphicalSample ↥(B : Set (List (Fin k))) ↦
        f_card (Finset.univ.filter fun x ↦
          @decide (x ∈ (canonicalHarrisEnv rate' ω').infectedSet H rate'
            (({root'} : Finset _) : Set _) (T₀ : ℝ)) (Classical.propDecidable _))) := by
      have hsum : (fun ω' : ContactGraphicalSample ↥(B : Set (List (Fin k))) ↦
          f_card (Finset.univ.filter fun x ↦
            @decide (x ∈ (canonicalHarrisEnv rate' ω').infectedSet H rate'
              (({root'} : Finset _) : Set _) (T₀ : ℝ)) (Classical.propDecidable _))) =
          fun ω' ↦ ∑ x : ↥(B : Set (List (Fin k))),
            ({ω'' | x ∈ (canonicalHarrisEnv rate' ω'').infectedSet H rate'
              (({root'} : Finset _) : Set _) (T₀ : ℝ)}).indicator (fun _ ↦ (1 : ℝ)) ω' := by
        ext ω'
        simp only [f_card, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Set.indicator_apply]
        by_cases hx : x ∈ (canonicalHarrisEnv rate' ω').infectedSet H rate'
            (({root'} : Finset _) : Set _) (T₀ : ℝ)
        · simp only [mem_ofPred_eq, hx, ↓reduceIte, decide_true, Nat.cast_one]
        · simp only [mem_ofPred_eq, hx, ↓reduceIte, decide_false, Bool.false_eq_true, Nat.cast_zero]
      rw [hsum]
      exact Finset.measurable_sum Finset.univ fun x _ ↦
        measurable_const.indicator (measurableSet_mem_infectedSet H rate' _ x measurable_const)
    rw [← (measurePreserving_comapGraphicalSample (Subtype.val_injective)).map_eq,
      integral_map (measurable_comapGraphicalSample _).aemeasurable
        hmeas_int.aestronglyMeasurable]
  -- Derivative f'(1) > 1
  let d1 : ℝ := ∑ A ∈ B.powerset, ∑ J ∈ (halfTreeFreeVertices A).powerset,
    pA A * pJ A J * (J.card : ℝ)
  have hf_deriv : HasDerivAt f d1 1 := by
    have hinner (A : Finset (List (Fin k))) :
        HasDerivAt (fun s ↦ ∑ J ∈ (halfTreeFreeVertices A).powerset, pA A * pJ A J * s ^ J.card)
          (∑ J ∈ (halfTreeFreeVertices A).powerset, pA A * pJ A J * (J.card : ℝ)) 1 := by
      have hterm (J : Finset (List (Fin k))) :
          HasDerivAt (fun s : ℝ ↦ pA A * pJ A J * s ^ J.card)
            (pA A * pJ A J * (J.card : ℝ)) 1 := by
        simpa only [one_pow, mul_one] using
          (hasDerivAt_pow J.card (1 : ℝ)).const_mul (pA A * pJ A J)
      exact HasDerivAt.fun_sum fun J _ ↦ hterm J
    exact HasDerivAt.fun_sum fun A _ ↦ hinner A
  have hd1_gt_one : 1 < d1 := by
    have hinner_ge (A : Finset (List (Fin k))) :
        (p_jump' / 2) * (A.card : ℝ) ≤
          ∑ J ∈ (halfTreeFreeVertices A).powerset, pJ A J * (J.card : ℝ) := by
      have hsum_v : ∑ J ∈ (halfTreeFreeVertices A).powerset, pJ A J * (J.card : ℝ) =
          ∑ v ∈ halfTreeFreeVertices A, μ.real (jumpSet A v) := by
        have hswap : ∀ J ∈ (halfTreeFreeVertices A).powerset,
            pJ A J * (J.card : ℝ) =
              ∑ v ∈ halfTreeFreeVertices A, if v ∈ J then pJ A J else 0 := by
          intro J hJ
          have hsub : J ⊆ halfTreeFreeVertices A := Finset.mem_powerset.mp hJ
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr hsub, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hpart : jumpSet A v =
            ⋃ J ∈ (halfTreeFreeVertices A).powerset.filter (fun J ↦ v ∈ J), evJ0 A J := by
          ext ω'
          simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset]
          constructor
          · intro hω'
            refine ⟨(halfTreeFreeVertices A).filter fun u ↦ ω' ∈ jumpSet A u,
              ⟨Finset.filter_subset _ _, Finset.mem_filter.mpr ⟨hv, hω'⟩⟩, ?_⟩
            simp only [evJ0, mem_iInter]
            intro u hu
            by_cases h : ω' ∈ jumpSet A u <;> simp [hu, h]
          · rintro ⟨J, ⟨_, hvJ⟩, hJω⟩
            have := Set.mem_iInter₂.mp hJω v hv
            simpa only [hvJ, ↓reduceIte] using this
        have hdisj' : Set.Pairwise
            (((halfTreeFreeVertices A).powerset.filter fun J ↦ v ∈ J) :
              Set (Finset (List (Fin k)))) (Disjoint on evJ0 A) :=
          (hevJ0_disj A).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
        have hmeas_union := measure_biUnion_finset (μ := μ) hdisj' fun J _ ↦ hevJ0_meas A J
        rw [← hpart] at hmeas_union
        have hreal := congrArg ENNReal.toReal hmeas_union
        rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)] at hreal
        rw [← Finset.sum_filter]
        simpa only [pJ, measureReal_def] using hreal.symm
      rw [hsum_v]
      have hge_v : ∀ v ∈ halfTreeFreeVertices A, p_jump' ≤ μ.real (jumpSet A v) := fun v _ ↦
        singleEdgeJump_prob_ge G hr'_pos (regularHalfTreeGraph_adj.mpr (Or.inl rfl))
      have hhand : (A.card : ℝ) ≤ 2 * ((halfTreeFreeVertices A).card : ℝ) := by
        exact_mod_cast card_le_two_mul_card_halfTreeFreeVertices hk A
      calc
        (p_jump' / 2) * (A.card : ℝ)
            ≤ (p_jump' / 2) * (2 * ((halfTreeFreeVertices A).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hhand (by positivity)
        _ = ((halfTreeFreeVertices A).card : ℝ) * p_jump' := by ring
        _ = ∑ _v ∈ halfTreeFreeVertices A, p_jump' := by simp
        _ ≤ ∑ v ∈ halfTreeFreeVertices A, μ.real (jumpSet A v) := Finset.sum_le_sum hge_v
    have hd1_ge : (p_jump' / 2) * contactSemigroup H rate' (T₀ : ℝ) f_card {root'} ≤ d1 := by
      rw [← hmean_A, Finset.mul_sum]
      refine Finset.sum_le_sum fun A _ ↦ ?_
      have h := mul_le_mul_of_nonneg_left (hinner_ge A) (measureReal_nonneg (μ := μ) (s := evA0 A))
      rw [Finset.mul_sum] at h
      calc
        p_jump' / 2 * (pA A * (A.card : ℝ))
            = pA A * (p_jump' / 2 * (A.card : ℝ)) := by ring
        _ ≤ ∑ J ∈ (halfTreeFreeVertices A).powerset, pA A * (pJ A J * (J.card : ℝ)) := h
        _ = ∑ J ∈ (halfTreeFreeVertices A).powerset, pA A * pJ A J * (J.card : ℝ) := by
              refine Finset.sum_congr rfl fun J _ ↦ by ring
    have hgt2 : 1 < (p_jump' / 2) * contactSemigroup H rate' (T₀ : ℝ) f_card {root'} := by
      have h1 : 2 < (p_jump_half / 2) * contactSemigroup H rate' (T₀ : ℝ) f_card {root'} := by
        have h := mul_lt_mul_of_pos_left hsemi_rate'_gt (show 0 < p_jump_half / 2 by positivity)
        have hcancel : p_jump_half / 2 * (4 / p_jump_half) = 2 := by
          field_simp [hp_half_pos.ne']
          ring
        linarith
      have hsemi_nn : 0 ≤ contactSemigroup H rate' (T₀ : ℝ) f_card {root'} :=
        contactSemigroup_nonneg H rate' (Nat.cast_nonneg T₀) (fun _ ↦ Nat.cast_nonneg _) {root'}
      have h2 : (p_jump_half / 2) * contactSemigroup H rate' (T₀ : ℝ) f_card {root'} ≤
          (p_jump' / 2) * contactSemigroup H rate' (T₀ : ℝ) f_card {root'} :=
        mul_le_mul_of_nonneg_right (by linarith) hsemi_nn
      linarith
    exact hgt2.trans_le hd1_ge
  -- Obtain s₀ ∈ (0, 1) with f s₀ < s₀
  have hs₀_ex : ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < 1 ∧ f s₀ < s₀ := by
    have hslope := hasDerivAt_iff_tendsto_slope.mp hf_deriv
    have hev := hslope.eventually (eventually_gt_nhds hd1_gt_one)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    let s₀ : ℝ := 1 - min (1 / 2) (δ / 2)
    have hmin_pos : 0 < min (1 / 2) (δ / 2) := lt_min (by norm_num) (by positivity)
    have hmin_le1 : min (1 / 2) (δ / 2) ≤ 1 / 2 := min_le_left _ _
    have hmin_le2 : min (1 / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
    have hs₀_lt1 : s₀ < 1 := by dsimp only [s₀]; linarith
    have hs₀_pos : 0 < s₀ := by dsimp only [s₀]; linarith
    have hdist : dist s₀ 1 < δ := by
      rw [Real.dist_eq, show s₀ - 1 = -min (1 / 2) (δ / 2) by dsimp only [s₀]; ring,
        abs_neg, abs_of_pos hmin_pos]
      linarith
    have hgt : 1 < slope f 1 s₀ := hδ hdist (ne_of_lt hs₀_lt1)
    rw [slope_def_field, hf_one] at hgt
    have hneg : s₀ - 1 < 0 := by linarith
    have hmul := (lt_div_iff_of_neg hneg).mp hgt
    exact ⟨s₀, hs₀_pos, hs₀_lt1, by linarith⟩
  obtain ⟨s₀, hs₀_pos, hs₀_lt1, hfs₀_lt⟩ := hs₀_ex
  -- Step 4: Extinction recursion q (m + 1) ≤ f (q m) using 3 independent slabs
  let ΔT : ℝ := (T₀ : ℝ) + 1
  have hΔT_pos : 0 < ΔT := by dsimp only [ΔT]; positivity
  let q (m : ℕ) : ℝ :=
    μ.real {ω | (canonicalHarrisEnv rate' ω).infectedSet G rate' {[]} ((m : ℝ) * ΔT) = ∅}
  have hq_zero : q 0 = 0 := by
    have hae : {ω : ContactGraphicalSample (List (Fin k)) |
        (canonicalHarrisEnv rate' ω).infectedSet G rate' {[]} (((0 : ℕ) : ℝ) * ΔT) = ∅}
        =ᵐ[μ] (∅ : Set (ContactGraphicalSample (List (Fin k)))) := by
      filter_upwards [ae_noArrival_at_contactGraphicalMeasure (V := List (Fin k)) hr'_pos 0]
        with ω ⟨hno_rec, _⟩
      simp only [Nat.cast_zero, zero_mul, Set.mem_empty_iff_false, iff_false,
        Set.eq_empty_iff_forall_notMem,
        not_forall, Classical.not_not]
      refine ⟨[], [], rfl, .residence le_rfl ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr
        fun τ ⟨h1, h2⟩ hτ ↦ ?_)⟩
      have hτ0 : τ = 0 := le_antisymm h2 h1
      subst hτ0
      obtain ⟨n, hn⟩ := (mem_recoveries_canonicalHarrisEnv_iff rate' ω [] 0).mp hτ
      exact hno_rec [] n hn
    dsimp only [q]
    rw [measureReal_def, measure_congr hae, measure_empty, ENNReal.toReal_zero]
  have hq_rec : ∀ m : ℕ, q (m + 1) ≤ f (q m) := by
    intro m
    let Δm : ℕ → ℝ := fun i ↦ if i = 0 then (T₀ : ℝ) else if i = 1 then 1 else (m : ℝ) * ΔT
    have hΔm_nn : ∀ i, 0 ≤ Δm i := by
      intro i
      dsimp only [Δm]
      split_ifs <;> positivity
    let DieSub (A : Finset (List (Fin k))) (v : List (Fin k)) :
        Set (ContactGraphicalSample (List (Fin k))) :=
      {ω' | (canonicalHarrisEnv rate'
          (comapGraphicalSample (halfTreeSubtreeEmb k (ch A v :: v)) ω')).infectedSet
            G rate' {[]} ((m : ℝ) * ΔT) = ∅}
    have hDieSub_meas (A : Finset (List (Fin k))) (v : List (Fin k)) :
        MeasurableSet (DieSub A v) := by
      have heq : DieSub A v = comapGraphicalSample (halfTreeSubtreeEmb k (ch A v :: v)) ⁻¹'
          {ω'' | ((canonicalHarrisEnv rate' ω'').infectedSet G rate' {[]} ((m : ℝ) * ΔT)).Nonempty}ᶜ
          := by
        ext ω'; simp [DieSub, Set.not_nonempty_iff_eq_empty]
      rw [heq]
      exact (measurableSet_nonempty_infectedSet G rate' {[]} measurable_const).compl.preimage
        (measurable_comapGraphicalSample _)
    let DieAll (A J : Finset (List (Fin k))) : Set (ContactGraphicalSample (List (Fin k))) :=
      ⋂ v ∈ J, DieSub A v
    have hDieAll_meas (A J : Finset (List (Fin k))) : MeasurableSet (DieAll A J) :=
      MeasurableSet.biInter (Finset.countable_toSet J) fun v _ ↦ hDieSub_meas A v
    -- Compute P(slab 2 ∈ DieAll A J) = (q m) ^ J.card for J ⊆ halfTreeFreeVertices A
    have hDieAll_prob (A J : Finset (List (Fin k))) (hJ : J ⊆ halfTreeFreeVertices A) :
        μ.real (slabSample rate' Δm 2 ⁻¹' DieAll A J) = (q m) ^ J.card := by
      have hid2 := identDistrib_slabSample (V := List (Fin k)) rate' Δm 2
      rw [measureReal_def, hid2.measure_mem_eq (hDieAll_meas A J)]
      have hΔm2 : Δm 2 = (m : ℝ) * ΔT := rfl
      rw [hΔm2]
      let Vset (v : ↥(J : Set (List (Fin k)))) : Set (List (Fin k)) :=
        Set.range (halfTreeSubtreeEmb k (ch A v.1 :: v.1))
      have hV_disj : Pairwise (Disjoint on Vset) := fun v₁ v₂ hne ↦
        hch_pair A (hJ v₁.2) (hJ v₂.2) (fun h ↦ hne (Subtype.ext h))
      let eSub (v : ↥(J : Set (List (Fin k)))) : List (Fin k) → ↥(Vset v) :=
        fun x ↦ ⟨halfTreeSubtreeEmb k (ch A v.1 :: v.1) x, ⟨x, rfl⟩⟩
      let Gsub (v : ↥(J : Set (List (Fin k)))) : Set (ContactGraphicalSample ↥(Vset v)) :=
        sampleBefore rate' ((m : ℝ) * ΔT) ⁻¹'
          (comapGraphicalSample (eSub v) ⁻¹'
            {ω'' | (canonicalHarrisEnv rate' ω'').infectedSet G rate' {[]} ((m : ℝ) * ΔT) = ∅})
      have hGsub_meas (v : ↥(J : Set (List (Fin k)))) : MeasurableSet (Gsub v) := by
        have h0 : MeasurableSet {ω'' : ContactGraphicalSample (List (Fin k)) |
            (canonicalHarrisEnv rate' ω'').infectedSet G rate' {[]} ((m : ℝ) * ΔT) = ∅} := by
          have heq : {ω'' : ContactGraphicalSample (List (Fin k)) |
              (canonicalHarrisEnv rate' ω'').infectedSet G rate' {[]} ((m : ℝ) * ΔT) = ∅} =
              {ω'' | ((canonicalHarrisEnv rate' ω'').infectedSet G rate' {[]}
                ((m : ℝ) * ΔT)).Nonempty}ᶜ := by
            ext ω''; simp [Set.not_nonempty_iff_eq_empty]
          rw [heq]
          exact (measurableSet_nonempty_infectedSet G rate' {[]} measurable_const).compl
        exact (h0.preimage (measurable_comapGraphicalSample _)).preimage
          (measurable_sampleBefore rate' _)
      have hpre_eq : sampleBefore rate' ((m : ℝ) * ΔT) ⁻¹' DieAll A J =
          ⋂ v ∈ (Finset.univ : Finset ↥(J : Set (List (Fin k)))),
            comapGraphicalSample (Subtype.val : ↥(Vset v) → List (Fin k)) ⁻¹' Gsub v := by
        ext ω
        simp only [DieAll, DieSub, Gsub, mem_preimage, mem_iInter, Finset.mem_univ, forall_const,
          mem_ofPred_eq]
        constructor
        · intro h v; exact h v.1 v.2
        · intro h v hv; exact h ⟨v, hv⟩
      have hind := iIndepFun_comapGraphicalSample_of_pairwise_disjoint hV_disj
      rw [hpre_eq,
        (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) Finset.univ (fun v _ ↦ hGsub_meas v),
        ENNReal.toReal_prod]
      have hfac (v : ↥(J : Set (List (Fin k)))) :
          (μ (comapGraphicalSample (Subtype.val : ↥(Vset v) → List (Fin k)) ⁻¹' Gsub v)).toReal =
            q m := by
        have hEq_v : comapGraphicalSample (Subtype.val : ↥(Vset v) → List (Fin k)) ⁻¹' Gsub v =
            comapGraphicalSample (halfTreeSubtreeEmb k (ch A v.1 :: v.1)) ⁻¹'
              (sampleBefore rate' ((m : ℝ) * ΔT) ⁻¹'
                {ω'' | (canonicalHarrisEnv rate' ω'').infectedSet G rate' {[]} ((m : ℝ) * ΔT) = ∅})
            := rfl
        have h0_meas : MeasurableSet
            (sampleBefore rate' ((m : ℝ) * ΔT) ⁻¹'
              {ω'' | (canonicalHarrisEnv rate' ω'').infectedSet G rate' {[]} ((m : ℝ) * ΔT) = ∅})
            := by
          have heq : {ω'' : ContactGraphicalSample (List (Fin k)) |
              (canonicalHarrisEnv rate' ω'').infectedSet G rate' {[]} ((m : ℝ) * ΔT) = ∅} =
              {ω'' | ((canonicalHarrisEnv rate' ω'').infectedSet G rate' {[]}
                ((m : ℝ) * ΔT)).Nonempty}ᶜ := by
            ext ω''; simp [Set.not_nonempty_iff_eq_empty]
          rw [heq]
          exact (measurableSet_nonempty_infectedSet G rate' {[]} measurable_const).compl.preimage
            (measurable_sampleBefore rate' _)
        rw [hEq_v, ← measureReal_def,
          (measurePreserving_comapGraphicalSample
            (halfTreeSubtreeEmb k (ch A v.1 :: v.1)).injective).measureReal_preimage
            h0_meas.nullMeasurableSet]
        have hae_v : sampleBefore rate' ((m : ℝ) * ΔT) ⁻¹'
            {ω'' | (canonicalHarrisEnv rate' ω'').infectedSet G rate' {[]} ((m : ℝ) * ΔT) = ∅}
            =ᵐ[μ]
            {ω'' | (canonicalHarrisEnv rate' ω'').infectedSet G rate' {[]} ((m : ℝ) * ΔT) = ∅} := by
          filter_upwards [ae_infectedSet_sampleBefore G hr'_pos
            (mul_nonneg (Nat.cast_nonneg m) hΔT_pos.le) (le_refl ((m : ℝ) * ΔT)) {[]}]
            with ω'' hω''
          simp only [mem_preimage, mem_ofPred_eq, hω'']
        rw [measureReal_def, measure_congr hae_v, ← measureReal_def]
      rw [Finset.prod_congr rfl fun v _ ↦ hfac v, Finset.prod_const, Finset.card_univ]
      congr 1
      exact Fintype.card_coe J
    -- Compute P(slab 0 ∈ evA0 A) = pA A and P(slab 1 ∈ evJ0 A J) = pJ A J
    have hslab0 (A : Finset (List (Fin k))) :
        μ.real (slabSample rate' Δm 0 ⁻¹' evA0 A) = pA A := by
      have hid0 := identDistrib_slabSample (V := List (Fin k)) rate' Δm 0
      rw [measureReal_def, hid0.measure_mem_eq (hevA0_meas A)]
      have hΔ0 : Δm 0 = (T₀ : ℝ) := rfl
      rw [hΔ0]
      have hae0 : sampleBefore rate' (T₀ : ℝ) ⁻¹' evA0 A =ᵐ[μ] evA0 A := by
        filter_upwards [ae_infectedSet_sampleBefore (G.subgraphOn (B : Set _)) hr'_pos
          (Nat.cast_nonneg T₀) le_rfl {[]}] with ω' hω'
        simp only [evA0, mem_preimage, mem_ofPred_eq, hω']
      rw [measure_congr hae0, ← measureReal_def]
    have hslab1 (A J : Finset (List (Fin k))) :
        μ.real (slabSample rate' Δm 1 ⁻¹' evJ0 A J) = pJ A J := by
      have hid1 := identDistrib_slabSample (V := List (Fin k)) rate' Δm 1
      rw [measureReal_def, hid1.measure_mem_eq (hevJ0_meas A J)]
      have hΔ1 : Δm 1 = 1 := rfl
      rw [hΔ1]
      have hae1 : sampleBefore rate' 1 ⁻¹' evJ0 A J =ᵐ[μ] evJ0 A J := by
        filter_upwards [ae_nonexplosive_contactGraphicalMeasure] with ω' hlim
        simp only [evJ0, mem_preimage, mem_iInter]
        refine forall₂_congr fun v _ ↦ ?_
        have hiff := hasOpenPath_sampleBefore_iff (G := G.subgraphOn {v, ch A v :: v})
          hr'_pos zero_le_one (a := 0) (b := 1) le_rfl le_rfl hlim (u := v) (v := ch A v :: v)
        by_cases hvJ : v ∈ J
        · simp only [hvJ, ↓reduceIte, jumpSet, mem_ofPred_eq]; exact hiff
        · simp only [hvJ, ↓reduceIte, mem_compl_iff, jumpSet, mem_ofPred_eq]; exact not_congr hiff
      rw [measure_congr hae1, ← measureReal_def]
    -- Show {ξ_{(m+1)*ΔT} = ∅} ⊆ᵐ ⋃_{A, J} (slab 0 ∈ evA0 A ∩ slab 1 ∈ evJ0 A J ∩ slab 2 ∈ DieAll)
    have hsub_union : ∀ᵐ ω ∂μ,
        (canonicalHarrisEnv rate' ω).infectedSet G rate' {[]} (((m + 1 : ℕ) : ℝ) * ΔT) = ∅ →
        ω ∈ ⋃ A ∈ B.powerset, ⋃ J ∈ (halfTreeFreeVertices A).powerset,
          slabSample rate' Δm 0 ⁻¹' evA0 A ∩ slabSample rate' Δm 1 ⁻¹' evJ0 A J ∩
            slabSample rate' Δm 2 ⁻¹' DieAll A J := by
      filter_upwards [ae_slabSample_hasOpenPath_iff G hr'_pos hΔm_nn 0,
        ae_slabSample_hasOpenPath_iff G hr'_pos hΔm_nn 1,
        ae_slabSample_hasOpenPath_iff G hr'_pos hΔm_nn 2] with ω h0 h1 h2 hemp
      have hcov0 : slabSample rate' Δm 0 ω ∈ ⋃ A ∈ B.powerset, evA0 A := by
        rw [hevA0_cover]; trivial
      obtain ⟨A, hA_pow, hA_mem⟩ := Set.mem_iUnion₂.mp hcov0
      have hcov1 : slabSample rate' Δm 1 ω ∈ ⋃ J ∈ (halfTreeFreeVertices A).powerset, evJ0 A J := by
        rw [hevJ0_cover A]; trivial
      obtain ⟨J, hJ_pow, hJ_mem⟩ := Set.mem_iUnion₂.mp hcov1
      refine Set.mem_iUnion₂.mpr ⟨A, hA_pow, Set.mem_iUnion₂.mpr ⟨J, hJ_pow, ⟨hA_mem, hJ_mem⟩, ?_⟩⟩
      simp only [DieAll, DieSub, mem_preimage, mem_iInter, mem_ofPred_eq]
      intro v hvJ
      by_contra hne_empty
      obtain ⟨x, u, hu, hp_sub⟩ := Set.nonempty_iff_ne_empty.mpr hne_empty
      simp only [Set.mem_singleton_iff] at hu
      rw [hu] at hp_sub
      rw [canonicalHarrisEnv_comapGraphicalSample] at hp_sub
      have hp_slab2 : (canonicalHarrisEnv rate' (slabSample rate' Δm 2 ω)).HasOpenPath G rate'
          0 (ch A v :: v) ((m : ℝ) * ΔT) (halfTreeSubtreeEmb k (ch A v :: v) x) := by
        simpa only [SimpleGraph.Embedding.coe_toHom, halfTreeSubtreeEmb_apply, List.nil_append]
          using hp_sub.map_hom (halfTreeSubtreeEmb k (ch A v :: v)).toHom
      have hv_free : v ∈ halfTreeFreeVertices A := Finset.mem_powerset.mp hJ_pow hvJ
      have hv_A : v ∈ A := (mem_halfTreeFreeVertices_iff.mp hv_free).1
      have hp_slab0 : (canonicalHarrisEnv rate' (slabSample rate' Δm 0 ω)).HasOpenPath G rate'
          0 [] (T₀ : ℝ) v := by
        have hinf : v ∈ (canonicalHarrisEnv rate' (slabSample rate' Δm 0 ω)).infectedSet
            (G.subgraphOn (B : Set _)) rate' {[]} (T₀ : ℝ) := by
          rw [show (canonicalHarrisEnv rate' (slabSample rate' Δm 0 ω)).infectedSet
            (G.subgraphOn (B : Set _)) rate' {[]} (T₀ : ℝ) = (A : Set _) from hA_mem]
          exact hv_A
        obtain ⟨u0, hu0, hp0⟩ := hinf
        simp only [Set.mem_singleton_iff] at hu0
        rw [hu0] at hp0
        exact hp0.mono (subgraphOn_le G _) le_rfl
      have hp_slab1 : (canonicalHarrisEnv rate' (slabSample rate' Δm 1 ω)).HasOpenPath G rate'
          0 v 1 (ch A v :: v) := by
        have hjump := Set.mem_iInter₂.mp hJ_mem v hv_free
        simp only [hvJ, ↓reduceIte] at hjump
        exact hjump.mono (subgraphOn_le G _) le_rfl
      have hp0_full : (canonicalHarrisEnv rate' ω).HasOpenPath G rate' 0 [] (T₀ : ℝ) v := by
        have := (h0 0 (T₀ : ℝ) [] v le_rfl le_rfl).mp hp_slab0
        simpa only [Finset.range_zero, Finset.sum_empty, zero_add] using this
      have hp1_full : (canonicalHarrisEnv rate' ω).HasOpenPath G rate'
          (T₀ : ℝ) v ΔT (ch A v :: v) := by
        have := (h1 0 1 v (ch A v :: v) le_rfl le_rfl).mp hp_slab1
        simpa only [Finset.sum_range_one, Δm, ↓reduceIte, add_zero, ΔT] using this
      have hp2_full : (canonicalHarrisEnv rate' ω).HasOpenPath G rate'
          ΔT (ch A v :: v) (((m + 1 : ℕ) : ℝ) * ΔT) (halfTreeSubtreeEmb k (ch A v :: v) x) := by
        have hsum2 : ∑ i ∈ Finset.range 2, Δm i = ΔT := by
          rw [Finset.sum_range_succ, Finset.sum_range_one]
          rfl
        have htime : ΔT + (m : ℝ) * ΔT = ((m + 1 : ℕ) : ℝ) * ΔT := by push_cast; ring
        have := (h2 0 ((m : ℝ) * ΔT) (ch A v :: v) (halfTreeSubtreeEmb k (ch A v :: v) x)
          le_rfl le_rfl).mp hp_slab2
        rwa [hsum2, add_zero, htime] at this
      have hmem : halfTreeSubtreeEmb k (ch A v :: v) x ∈
          (canonicalHarrisEnv rate' ω).infectedSet G rate' {[]} (((m + 1 : ℕ) : ℝ) * ΔT) :=
        ⟨[], rfl, (hp0_full.trans hp1_full).trans hp2_full⟩
      rw [hemp] at hmem
      exact hmem
    -- Bound measure of the finite union by f (q m) using 3-slab independence
    have htriple (A J : Finset (List (Fin k))) (hJ : J ⊆ halfTreeFreeVertices A) :
        μ.real (slabSample rate' Δm 0 ⁻¹' evA0 A ∩ slabSample rate' Δm 1 ⁻¹' evJ0 A J ∩
            slabSample rate' Δm 2 ⁻¹' DieAll A J) =
          pA A * pJ A J * (q m) ^ J.card := by
      have hind := iIndepFun_slabSample (V := List (Fin k)) rate' Δm 3
      let S3 : Fin 3 → Set (ContactGraphicalSample (List (Fin k))) :=
        fun i ↦ if i.1 = 0 then evA0 A else if i.1 = 1 then evJ0 A J else DieAll A J
      have hS3_meas : ∀ i : Fin 3, MeasurableSet (S3 i) := by
        intro i
        dsimp only [S3]
        split_ifs
        · exact hevA0_meas A
        · exact hevJ0_meas A J
        · exact hDieAll_meas A J
      have hInter3 : slabSample rate' Δm 0 ⁻¹' evA0 A ∩ slabSample rate' Δm 1 ⁻¹' evJ0 A J ∩
          slabSample rate' Δm 2 ⁻¹' DieAll A J =
          ⋂ i ∈ (Finset.univ : Finset (Fin 3)), slabSample rate' Δm i.1 ⁻¹' S3 i := by
        ext ω
        simp only [mem_inter_iff, mem_iInter, Finset.mem_univ, forall_const]
        constructor
        · rintro ⟨⟨h0, h1⟩, h2⟩ i
          fin_cases i
          · exact h0
          · exact h1
          · exact h2
        · intro h
          exact ⟨⟨h 0, h 1⟩, h 2⟩
      rw [hInter3, measureReal_def,
        (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) Finset.univ (fun i _ ↦ hS3_meas i),
        ENNReal.toReal_prod, Fin.prod_univ_three]
      change (μ (slabSample rate' Δm 0 ⁻¹' evA0 A)).toReal *
          (μ (slabSample rate' Δm 1 ⁻¹' evJ0 A J)).toReal *
          (μ (slabSample rate' Δm 2 ⁻¹' DieAll A J)).toReal = _
      rw [← measureReal_def, ← measureReal_def, ← measureReal_def,
        hslab0 A, hslab1 A J, hDieAll_prob A J hJ]
    calc
      q (m + 1)
          ≤ μ.real (⋃ A ∈ B.powerset, ⋃ J ∈ (halfTreeFreeVertices A).powerset,
              slabSample rate' Δm 0 ⁻¹' evA0 A ∩ slabSample rate' Δm 1 ⁻¹' evJ0 A J ∩
                slabSample rate' Δm 2 ⁻¹' DieAll A J) := by
            dsimp only [q]
            rw [measureReal_def, measureReal_def]
            exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_union)
      _ ≤ ∑ A ∈ B.powerset, μ.real (⋃ J ∈ (halfTreeFreeVertices A).powerset,
            slabSample rate' Δm 0 ⁻¹' evA0 A ∩ slabSample rate' Δm 1 ⁻¹' evJ0 A J ∩
              slabSample rate' Δm 2 ⁻¹' DieAll A J) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ A ∈ B.powerset, ∑ J ∈ (halfTreeFreeVertices A).powerset,
            μ.real (slabSample rate' Δm 0 ⁻¹' evA0 A ∩ slabSample rate' Δm 1 ⁻¹' evJ0 A J ∩
              slabSample rate' Δm 2 ⁻¹' DieAll A J) :=
            Finset.sum_le_sum fun A _ ↦ measureReal_biUnion_finset_le _ _
      _ = f (q m) := by
            refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun J hJ ↦ ?_
            exact htriple A J (Finset.mem_powerset.mp hJ)
  -- Step 5: Induction gives q m ≤ s₀ for all m, hence θ_half(rate') ≥ 1 - s₀ > 0
  have hq_le : ∀ m : ℕ, q m ≤ s₀ := by
    intro m
    induction m with
    | zero => rw [hq_zero]; exact hs₀_pos.le
    | succ m ih =>
      have hqm_mem : q m ∈ Set.Icc 0 1 := ⟨measureReal_nonneg, ih.trans hs₀_lt1.le⟩
      have hs₀_mem : s₀ ∈ Set.Icc 0 1 := ⟨hs₀_pos.le, hs₀_lt1.le⟩
      exact (hq_rec m).trans ((hf_mono hqm_mem hs₀_mem ih).trans hfs₀_lt.le)
  have hsurv'_pos : 0 < contactThetaVert G rate' [] := by
    rw [← contactGraphicalMeasure_real_globalSurvivalEvent_singleton_eq]
    let Surv (m : ℕ) : Set (ContactGraphicalSample (List (Fin k))) :=
      {ω | ((canonicalHarrisEnv rate' ω).infectedSet G rate' {[]} ((m : ℝ) * ΔT)).Nonempty}
    have hSurv_meas (m : ℕ) : MeasurableSet (Surv m) :=
      measurableSet_nonempty_infectedSet G rate' {[]} measurable_const
    have hSurv_anti : Antitone Surv := fun m₁ m₂ hm ω ⟨x, u, hu, hp⟩ ↦ by
      have hle_t : (m₁ : ℝ) * ΔT ≤ (m₂ : ℝ) * ΔT :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hΔT_pos.le
      obtain ⟨w, hp1, _⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid
        (mul_nonneg (Nat.cast_nonneg m₁) hΔT_pos.le) hle_t).mp hp
      exact ⟨w, u, hu, hp1⟩
    have hSurv_eq : globalSurvivalEvent G rate' {[]} = ⋂ m : ℕ, Surv m := by
      ext ω
      simp only [mem_globalSurvivalEvent_iff, mem_iInter, Surv, mem_ofPred_eq]
      constructor
      · intro h m; exact h ((m : ℝ) * ΔT) (mul_nonneg (Nat.cast_nonneg m) hΔT_pos.le)
      · intro h t ht
        obtain ⟨m, hm⟩ := exists_nat_gt t
        have ht_le : t ≤ (m : ℝ) * ΔT := by
          have hΔ1 : (1 : ℝ) ≤ ΔT := by
            have : (0 : ℝ) ≤ (T₀ : ℝ) := Nat.cast_nonneg T₀
            dsimp only [ΔT]; linarith
          nlinarith
        obtain ⟨x, u, hu, hp⟩ := h m
        obtain ⟨w, hp1, _⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid ht ht_le).mp hp
        exact ⟨w, u, hu, hp1⟩
    have hSurv_ge (m : ℕ) : 1 - s₀ ≤ μ.real (Surv m) := by
      have hcompl : (Surv m)ᶜ =
          {ω | (canonicalHarrisEnv rate' ω).infectedSet G rate' {[]} ((m : ℝ) * ΔT) = ∅} := by
        ext ω; simp [Surv, Set.not_nonempty_iff_eq_empty]
      have h1 : μ.real (Surv m) = 1 - q m := by
        have hprob := prob_compl_eq_one_sub (μ := μ) (hSurv_meas m)
        rw [hcompl] at hprob
        have hto := congrArg ENNReal.toReal hprob
        rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at hto
        dsimp only [q]
        rw [measureReal_def, measureReal_def] at ⊢
        linarith
      linarith [hq_le m]
    have htend : Tendsto (fun m ↦ μ.real (Surv m)) atTop
        (𝓝 (μ.real (globalSurvivalEvent G rate' {[]}))) := by
      rw [hSurv_eq, measureReal_def]
      exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
        (tendsto_measure_iInter_atTop (fun m ↦ (hSurv_meas m).nullMeasurableSet)
          hSurv_anti ⟨0, measure_ne_top _ _⟩)
    have hge : 1 - s₀ ≤ μ.real (globalSurvivalEvent G rate' {[]}) :=
      ge_of_tendsto htend (Eventually.of_forall hSurv_ge)
    linarith
  -- Step 6: Push from half-tree to regularTreeBranchGraph k, contradicting rate ≤ λ₁
  have htree'_pos : 0 < contactThetaVert (regularTreeBranchGraph k) rate' .base := by
    have h1 : contactThetaVert G rate' [] ≤
        contactThetaVert (regularTreeBranchGraph k) rate' (.branch 0 []) := by
      simpa only [contactThetaVert_apply, Finset.map_singleton, Function.Embedding.coeFn_mk,
        SimpleGraph.Embedding.coe_toHom, halfTreeToBranchEmb_apply] using
        (halfTreeToBranchEmb k 0).toHom.contactTheta_le_of_injective
          (halfTreeToBranchEmb k 0).injective rate' {[]}
    have hconn : (regularTreeBranchGraph k).Connected := connected_regularTreeGraph (k + 1)
    exact (hconn.contactThetaVert_pos_iff rate' .base (.branch 0 [])).mpr
      (hsurv'_pos.trans_le h1)
  have hcrit_le : contactCritRate (regularTreeBranchGraph k) .base ≤ ENNReal.ofReal rate' :=
    sInf_le ⟨rate', ⟨hr'_pos.le, htree'_pos⟩, rfl⟩
  have hlt_rate : ENNReal.ofReal rate' < ENNReal.ofReal rate :=
    (ENNReal.ofReal_lt_ofReal_iff hr).mpr hr'_lt
  exact not_lt_of_ge (hle.trans hcrit_le) hlt_rate

end HalfTreeCriticalExtinction

/-! ### Edge-cutting lemma and Critical Global Extinction (C3) -/

section EdgeCuttingAndC3

/-- If an open path in `regularTreeBranchGraph k` starts at time `a ≥ m` from a vertex `y` that is
infected at time `a` from `{.base}` and neither `.base` nor `.branch 0 []` is ever infected at any
time `s ≥ m`, then the path remains entirely within whichever half-tree contains `y`. -/
theorem hasOpenPath_subgraphOn_half_of_no_cut_edge {k : ℕ} {env : HarrisEnv (RegularTreeBranch k)}
    {rate m a b : ℝ} {y z : RegularTreeBranch k}
    (hma : m ≤ a)
    (hcut : ∀ s : ℝ, m ≤ s →
      RegularTreeBranch.base ∉ env.infectedSet (regularTreeBranchGraph k) rate {.base} s ∧
      RegularTreeBranch.branch 0 [] ∉ env.infectedSet (regularTreeBranchGraph k) rate {.base} s)
    (hy_inf : y ∈ env.infectedSet (regularTreeBranchGraph k) rate {.base} a)
    (hp : env.HasOpenPath (regularTreeBranchGraph k) rate a y b z) :
    (y ∈ Set.range (halfTreeToBranchEmb k 0) →
      env.HasOpenPath
        ((regularTreeBranchGraph k).subgraphOn (Set.range (halfTreeToBranchEmb k 0)))
        rate a y b z) ∧
    (y ∈ Set.range (halfTreeCompEmb k) →
      env.HasOpenPath
        ((regularTreeBranchGraph k).subgraphOn (Set.range (halfTreeCompEmb k)))
        rate a y b z) := by
  induction hp with
  | @residence s t x hst hfree =>
    exact ⟨fun _ ↦ .residence hst hfree, fun _ ↦ .residence hst hfree⟩
  | @arrowStep s τ t u w v hsτ hτt hfree harr hrest ih =>
    have hmτ : m ≤ τ := hma.trans hsτ
    obtain ⟨u0, hu0, hp_u⟩ := hy_inf
    have hu_inf_τ : u ∈ env.infectedSet (regularTreeBranchGraph k) rate {.base} τ :=
      ⟨u0, hu0, hp_u.trans (.residence hsτ hfree)⟩
    have hw_inf_τ : w ∈ env.infectedSet (regularTreeBranchGraph k) rate {.base} τ :=
      ⟨u0, hu0, hp_u.trans (.arrowStep hsτ le_rfl hfree harr (.residence le_rfl (by
        have hnot := hrest.not_mem_recoveries_left
        rw [HarrisEnv.isRecoveryFree_iff]
        intro r ⟨h1, h2⟩ hr
        have heq : r = τ := le_antisymm h2 h1
        exact hnot (heq ▸ hr))))⟩
    have hu_ne_base : u ≠ .base := fun h ↦ (hcut τ hmτ).1 (h ▸ hu_inf_τ)
    have hu_ne_b0 : u ≠ .branch 0 [] := fun h ↦ (hcut τ hmτ).2 (h ▸ hu_inf_τ)
    have hw_ne_base : w ≠ .base := fun h ↦ (hcut τ hmτ).1 (h ▸ hw_inf_τ)
    have hw_ne_b0 : w ≠ .branch 0 [] := fun h ↦ (hcut τ hmτ).2 (h ▸ hw_inf_τ)
    have hw_in_union : w ∈ Set.range (halfTreeToBranchEmb k 0) ∪ Set.range (halfTreeCompEmb k) := by
      rw [union_range_halfTreeToBranchEmb_zero_compEmb]; trivial
    obtain ⟨ih0, ih1⟩ := ih hmτ hw_inf_τ
    constructor
    · intro hu0_range
      have hw0_range : w ∈ Set.range (halfTreeToBranchEmb k 0) := by
        rcases hw_in_union with hw0 | hw1
        · exact hw0
        · obtain ⟨h1, _⟩ := eq_cut_edge_of_adj_branch_zero_comp hu0_range hw1 harr.1
          exact absurd h1 hu_ne_b0
      exact .arrowStep hsτ hτt hfree ⟨⟨hu0_range, hw0_range, harr.1⟩, harr.2⟩ (ih0 hw0_range)
    · intro hu1_range
      have hw1_range : w ∈ Set.range (halfTreeCompEmb k) := by
        rcases hw_in_union with hw0 | hw1
        · obtain ⟨_, h2⟩ := eq_cut_edge_of_adj_branch_zero_comp hw0 hu1_range harr.1.symm
          exact absurd h2 hu_ne_base
        · exact hw1
      exact .arrowStep hsτ hτt hfree ⟨⟨hu1_range, hw1_range, harr.1⟩, harr.2⟩ (ih1 hw1_range)

/-- **Edge-Cutting Lemma**: on `regularTreeBranchGraph k`, if `0 < rate`, half-tree
global survival vanishes, and tree local survival vanishes, then tree global survival vanishes. -/
theorem contactThetaVert_regularTreeBranchGraph_eq_zero_of_half_and_local {k : ℕ}
    {rate : ℝ} (hr : 0 < rate)
    (h_half : contactThetaVert (regularHalfTreeGraph k) rate [] = 0)
    (h_loc : contactLocalTheta (regularTreeBranchGraph k) rate {.base} .base = 0) :
    contactThetaVert (regularTreeBranchGraph k) rate .base = 0 := by
  classical
  let T := regularTreeBranchGraph k
  let o : RegularTreeBranch k := RegularTreeBranch.base
  let μ := contactGraphicalMeasure (RegularTreeBranch k)
  let f₀ := halfTreeToBranchEmb k 0
  let f₁ := halfTreeCompEmb k
  have hconn_T : T.Connected := connected_regularTreeGraph (k + 1)
  have hconn_H : (regularHalfTreeGraph k).Connected := connected_regularHalfTreeGraph k
  -- Every vertex u in regularHalfTreeGraph k has zero global survival probability
  have h_half_all : ∀ u : List (Fin k), contactThetaVert (regularHalfTreeGraph k) rate u = 0 := by
    intro u
    by_contra hne
    have hnn : 0 ≤ contactThetaVert (regularHalfTreeGraph k) rate u := by
      rw [← contactGraphicalMeasure_real_globalSurvivalEvent_singleton_eq]
      exact measureReal_nonneg
    have hpos : 0 < contactThetaVert (regularHalfTreeGraph k) rate u :=
      lt_of_le_of_ne hnn (Ne.symm hne)
    have h0_pos := (hconn_H.contactThetaVert_pos_iff rate [] u).mpr hpos
    linarith
  -- Both .base and .branch 0 [] have zero local survival probability
  have hloc_zero_o : μ (localSurvivalEvent T rate {o} o) = 0 := by
    rw [contactLocalTheta_def, measureReal_def] at h_loc
    exact (ENNReal.toReal_eq_zero_iff _).mp h_loc |>.resolve_right (measure_ne_top _ _)
  have hloc_zero_b0 : μ (localSurvivalEvent T rate {o} (.branch 0 [])) = 0 := by
    rw [measure_congr (ae_localSurvivalEvent_eq_of_reachable (G := T) hr {o}
      (hconn_T (.branch 0 []) o))]
    exact hloc_zero_o
  -- For each m : ℕ and y, the restarted half-tree global survival event has measure 0
  let halfSurv (y : RegularTreeBranch k) : Set (ContactGraphicalSample (RegularTreeBranch k)) :=
    if hy : y ∈ Set.range f₀ then
      comapGraphicalSample f₀ ⁻¹'
        globalSurvivalEvent (regularHalfTreeGraph k) rate {Classical.choose (Set.mem_range.mp hy)}
    else
      have hy1 : y ∈ Set.range f₁ := by
        have hu : y ∈ Set.range f₀ ∪ Set.range f₁ := by
          rw [union_range_halfTreeToBranchEmb_zero_compEmb]; trivial
        exact hu.resolve_left hy
      comapGraphicalSample f₁ ⁻¹'
        globalSurvivalEvent (regularHalfTreeGraph k) rate {Classical.choose (Set.mem_range.mp hy1)}
  have hhalfSurv_zero (m : ℕ) (y : RegularTreeBranch k) :
      μ (sampleRestart rate (m : ℝ) ⁻¹' halfSurv y) = 0 := by
    have hmeas_zero (u : List (Fin k)) :
        contactGraphicalMeasure (List (Fin k))
          (globalSurvivalEvent (regularHalfTreeGraph k) rate {u}) = 0 := by
      have h0 : (contactGraphicalMeasure (List (Fin k))).real
          (globalSurvivalEvent (regularHalfTreeGraph k) rate {u}) = 0 := by
        rw [contactGraphicalMeasure_real_globalSurvivalEvent_singleton_eq]
        exact h_half_all u
      rw [measureReal_def] at h0
      exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
    dsimp only [halfSurv]
    split_ifs with hy
    · have hmeas : MeasurableSet (comapGraphicalSample f₀ ⁻¹'
          globalSurvivalEvent (regularHalfTreeGraph k) rate
            {Classical.choose (Set.mem_range.mp hy)}) :=
        (measurableSet_globalSurvivalEvent _ _ _).preimage (measurable_comapGraphicalSample _)
      rw [(measurePreserving_sampleRestart rate (m : ℝ)).measure_preimage hmeas.nullMeasurableSet,
        (measurePreserving_comapGraphicalSample f₀.injective).measure_preimage
          (measurableSet_globalSurvivalEvent _ _ _).nullMeasurableSet]
      exact hmeas_zero _
    · have hy1 : y ∈ Set.range f₁ := by
        have hu : y ∈ Set.range f₀ ∪ Set.range f₁ := by
          rw [union_range_halfTreeToBranchEmb_zero_compEmb]; trivial
        exact hu.resolve_left hy
      have hmeas : MeasurableSet (comapGraphicalSample f₁ ⁻¹'
          globalSurvivalEvent (regularHalfTreeGraph k) rate
            {Classical.choose (Set.mem_range.mp hy1)}) :=
        (measurableSet_globalSurvivalEvent _ _ _).preimage (measurable_comapGraphicalSample _)
      rw [(measurePreserving_sampleRestart rate (m : ℝ)).measure_preimage hmeas.nullMeasurableSet,
        (measurePreserving_comapGraphicalSample f₁.injective).measure_preimage
          (measurableSet_globalSurvivalEvent _ _ _).nullMeasurableSet]
      exact hmeas_zero _
  -- Show globalSurvivalEvent ⊆ᵐ ⋃ m, ⋃ y, sampleRestart rate m ⁻¹' halfSurv y
  have hdeg : ∀ v : RegularTreeBranch k, T.degree v ≤ k + 1 := fun v ↦
    (degree_regularTreeGraph (k + 1) v).le
  have hfin_all : ∀ᵐ ω ∂μ, ∀ m : ℕ,
      ((canonicalHarrisEnv rate ω).infectedSet T rate {o} (m : ℝ)).Finite := by
    rw [ae_all_iff]
    intro m
    simpa only [Finset.coe_singleton] using
      ae_finite_infectedSet_of_degree_le T rate hdeg (Nat.cast_nonneg m) {o}
  have hno_arr_all : ∀ᵐ ω ∂μ, ∀ m : ℕ,
      (∀ u n, recoveryArrival u n ω ≠ (m : ℝ)) ∧
        (∀ u v n, streamArrival rate n (ω (.inr (u, v))) ≠ (m : ℝ)) := by
    rw [ae_all_iff]
    exact fun m ↦ ae_noArrival_at_contactGraphicalMeasure hr (m : ℝ)
  have hnot_loc_o : ∀ᵐ ω ∂μ, ω ∉ localSurvivalEvent T rate {o} o := by
    rw [ae_iff]; simpa only [Classical.not_not, Set.ofPred_mem_eq] using hloc_zero_o
  have hnot_loc_b0 : ∀ᵐ ω ∂μ, ω ∉ localSurvivalEvent T rate {o} (.branch 0 []) := by
    rw [ae_iff]; simpa only [Classical.not_not, Set.ofPred_mem_eq] using hloc_zero_b0
  have hsub : ∀ᵐ ω ∂μ, ω ∈ globalSurvivalEvent T rate {o} →
      ω ∈ ⋃ m : ℕ, ⋃ y : RegularTreeBranch k, sampleRestart rate (m : ℝ) ⁻¹' halfSurv y := by
    filter_upwards [ae_nonexplosive_contactGraphicalMeasure, hfin_all, hno_arr_all,
      hnot_loc_o, hnot_loc_b0] with ω hlim hfin hno_arr hno_o hno_b0 hglob
    simp only [mem_localSurvivalEvent_iff, not_forall, not_exists, not_and] at hno_o hno_b0
    obtain ⟨t₁, ht₁⟩ := hno_o
    obtain ⟨t₂, ht₂⟩ := hno_b0
    obtain ⟨m, hm⟩ := exists_nat_gt (max t₁ t₂)
    have hcut : ∀ s : ℝ, (m : ℝ) ≤ s →
        o ∉ (canonicalHarrisEnv rate ω).infectedSet T rate {o} s ∧
        .branch 0 [] ∉ (canonicalHarrisEnv rate ω).infectedSet T rate {o} s := fun s hs ↦
      ⟨ht₁ s ((le_max_left t₁ t₂).trans_lt (hm.trans_le hs)),
       ht₂ s ((le_max_right t₁ t₂).trans_lt (hm.trans_le hs))⟩
    by_contra hnone
    simp only [Set.mem_iUnion, mem_preimage, not_exists] at hnone
    let A : Finset (RegularTreeBranch k) := (hfin m).toFinset
    have hA_coe : (A : Set (RegularTreeBranch k)) =
        (canonicalHarrisEnv rate ω).infectedSet T rate {o} (m : ℝ) := (hfin m).coe_toFinset
    -- For each y ∈ A, pick t_y ≥ 0 where its restarted half-tree infected set is empty
    have hex_die : ∀ y : RegularTreeBranch k, ∃ t_y : ℝ, 0 ≤ t_y ∧
        (∀ hy : y ∈ Set.range f₀,
          (canonicalHarrisEnv rate
            (comapGraphicalSample f₀ (sampleRestart rate (m : ℝ) ω))).infectedSet
            (regularHalfTreeGraph k) rate {Classical.choose (Set.mem_range.mp hy)} t_y = ∅) ∧
        (∀ hy : y ∉ Set.range f₀,
          have hy1 : y ∈ Set.range f₁ :=
            (by rw [union_range_halfTreeToBranchEmb_zero_compEmb]; trivial :
              y ∈ Set.range f₀ ∪ Set.range f₁).resolve_left hy
          (canonicalHarrisEnv rate
            (comapGraphicalSample f₁ (sampleRestart rate (m : ℝ) ω))).infectedSet
            (regularHalfTreeGraph k) rate {Classical.choose (Set.mem_range.mp hy1)} t_y = ∅) := by
      intro y
      have hny := hnone m y
      dsimp only [halfSurv] at hny
      split_ifs at hny with hy
      · simp only [mem_preimage, mem_globalSurvivalEvent_iff, not_forall,
          Set.not_nonempty_iff_eq_empty] at hny
        obtain ⟨t_y, ht_y, hemp⟩ := hny
        exact ⟨t_y, ht_y, fun _ ↦ hemp, fun hnot ↦ absurd hy hnot⟩
      · simp only [mem_preimage, mem_globalSurvivalEvent_iff, not_forall,
          Set.not_nonempty_iff_eq_empty] at hny
        obtain ⟨t_y, ht_y, hemp⟩ := hny
        exact ⟨t_y, ht_y, fun h0 ↦ absurd h0 hy, fun _ ↦ hemp⟩
    choose ty hty_nn hty0 hty1 using hex_die
    let T_max : ℝ := ∑ y ∈ A, ty y
    have hTmax_nn : 0 ≤ T_max := Finset.sum_nonneg fun y _ ↦ hty_nn y
    have hty_le : ∀ y ∈ A, ty y ≤ T_max := fun y hy ↦
      Finset.single_le_sum (fun z _ ↦ hty_nn z) hy
    obtain ⟨z, u0, hu0, hp⟩ := hglob ((m : ℝ) + T_max) (by positivity)
    simp only [Set.mem_singleton_iff] at hu0
    rw [hu0] at hp
    obtain ⟨y, hp1, hp2⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid
      (Nat.cast_nonneg m) (by linarith : (m : ℝ) ≤ (m : ℝ) + T_max)).mp hp
    have hy_inf : y ∈ (canonicalHarrisEnv rate ω).infectedSet T rate {o} (m : ℝ) := ⟨o, rfl, hp1⟩
    have hy_A : y ∈ A := by rw [← Finset.mem_coe, hA_coe]; exact hy_inf
    have hsplit := hasOpenPath_subgraphOn_half_of_no_cut_edge le_rfl hcut hy_inf hp2
    by_cases hy0 : y ∈ Set.range f₀
    · have hp2_sub := hsplit.1 hy0
      have hz0 : z ∈ Set.range f₀ := by
        cases hp2_sub with
        | residence _ _ => exact hy0
        | arrowStep _ _ _ harr hrest =>
          have hlast : ∀ {a b : ℝ} {x w : RegularTreeBranch k},
              (canonicalHarrisEnv rate ω).HasOpenPath (T.subgraphOn (Set.range f₀)) rate a x b w →
              x ∈ Set.range f₀ → w ∈ Set.range f₀ := by
            intro a b x w hpath hx
            induction hpath with
            | residence _ _ => exact hx
            | arrowStep _ _ _ ha _ ih => exact ih ha.1.2.1
          exact hlast hrest harr.1.2.1
      have hp2_rest : (canonicalHarrisEnv rate (sampleRestart rate (m : ℝ) ω)).HasOpenPath
          (T.subgraphOn (Set.range f₀)) rate 0 y T_max z := by
        have hiff := hasOpenPath_sampleRestart_iff (G := T.subgraphOn (Set.range f₀)) hr
          (Nat.cast_nonneg m) (a := 0) (b := T_max) le_rfl hlim (hno_arr m).1 (hno_arr m).2
          (u := y) (v := z)
        exact hiff.mpr (by simpa only [add_zero] using hp2_sub)
      let uy := Classical.choose (Set.mem_range.mp hy0)
      have huy : f₀ uy = y := Classical.choose_spec (Set.mem_range.mp hy0)
      obtain ⟨uz, huz⟩ := Set.mem_range.mp hz0
      rw [← huy, ← huz] at hp2_rest
      have hp2_half := hasOpenPath_of_subgraphOn_range_emb f₀ rate 0 T_max
        (sampleRestart rate (m : ℝ) ω) hp2_rest
      obtain ⟨w, hpw, _⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid (hty_nn y) (hty_le y hy_A)).mp
        hp2_half
      have hmem : w ∈ (canonicalHarrisEnv rate
          (comapGraphicalSample f₀ (sampleRestart rate (m : ℝ) ω))).infectedSet
          (regularHalfTreeGraph k) rate {uy} (ty y) := ⟨uy, rfl, hpw⟩
      rw [hty0 y hy0] at hmem
      exact hmem
    · have hy1 : y ∈ Set.range f₁ :=
        (by rw [union_range_halfTreeToBranchEmb_zero_compEmb]; trivial :
          y ∈ Set.range f₀ ∪ Set.range f₁).resolve_left hy0
      have hp2_sub := hsplit.2 hy1
      have hz1 : z ∈ Set.range f₁ := by
        cases hp2_sub with
        | residence _ _ => exact hy1
        | arrowStep _ _ _ harr hrest =>
          have hlast : ∀ {a b : ℝ} {x w : RegularTreeBranch k},
              (canonicalHarrisEnv rate ω).HasOpenPath (T.subgraphOn (Set.range f₁)) rate a x b w →
              x ∈ Set.range f₁ → w ∈ Set.range f₁ := by
            intro a b x w hpath hx
            induction hpath with
            | residence _ _ => exact hx
            | arrowStep _ _ _ ha _ ih => exact ih ha.1.2.1
          exact hlast hrest harr.1.2.1
      have hp2_rest : (canonicalHarrisEnv rate (sampleRestart rate (m : ℝ) ω)).HasOpenPath
          (T.subgraphOn (Set.range f₁)) rate 0 y T_max z := by
        have hiff := hasOpenPath_sampleRestart_iff (G := T.subgraphOn (Set.range f₁)) hr
          (Nat.cast_nonneg m) (a := 0) (b := T_max) le_rfl hlim (hno_arr m).1 (hno_arr m).2
          (u := y) (v := z)
        exact hiff.mpr (by simpa only [add_zero] using hp2_sub)
      let uy := Classical.choose (Set.mem_range.mp hy1)
      have huy : f₁ uy = y := Classical.choose_spec (Set.mem_range.mp hy1)
      obtain ⟨uz, huz⟩ := Set.mem_range.mp hz1
      rw [← huy, ← huz] at hp2_rest
      have hp2_half := hasOpenPath_of_subgraphOn_range_emb f₁ rate 0 T_max
        (sampleRestart rate (m : ℝ) ω) hp2_rest
      obtain ⟨w, hpw, _⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid (hty_nn y) (hty_le y hy_A)).mp
        hp2_half
      have hmem : w ∈ (canonicalHarrisEnv rate
          (comapGraphicalSample f₁ (sampleRestart rate (m : ℝ) ω))).infectedSet
          (regularHalfTreeGraph k) rate {uy} (ty y) := ⟨uy, rfl, hpw⟩
      rw [hty1 y hy0] at hmem
      exact hmem
  have hmeas_zero : μ (globalSurvivalEvent T rate {o}) = 0 := by
    refine le_antisymm ?_ zero_le
    calc
      μ (globalSurvivalEvent T rate {o})
          ≤ μ (⋃ m : ℕ, ⋃ y : RegularTreeBranch k, sampleRestart rate (m : ℝ) ⁻¹' halfSurv y) :=
            measure_mono_ae hsub
      _ ≤ ∑' m : ℕ, μ (⋃ y : RegularTreeBranch k, sampleRestart rate (m : ℝ) ⁻¹' halfSurv y) :=
            measure_iUnion_le _
      _ ≤ ∑' m : ℕ, ∑' y : RegularTreeBranch k, μ (sampleRestart rate (m : ℝ) ⁻¹' halfSurv y) :=
            tsum_le_tsum fun m ↦ measure_iUnion_le _
      _ = 0 := by simp [hhalfSurv_zero]
  rw [← contactGraphicalMeasure_real_globalSurvivalEvent_singleton_eq, measureReal_def, hmeas_zero,
    ENNReal.toReal_zero]

/-- **Critical Global Extinction (C3)** on `regularTreeBranchGraph k` ($k \ge 2$):
for every `rate` with `ENNReal.ofReal rate ≤ contactCritRate (regularTreeBranchGraph k) .base`,
the global survival probability from `{.base}` vanishes. -/
theorem globalSurvivalEvent_regularTreeBranchGraph_eq_zero_of_le {k : ℕ} (hk : 2 ≤ k) {rate : ℝ}
    (hle : ENNReal.ofReal rate ≤ contactCritRate (regularTreeBranchGraph k) .base) :
    (contactGraphicalMeasure (RegularTreeBranch k)).real
      (globalSurvivalEvent (regularTreeBranchGraph k) rate {.base}) = 0 := by
  rw [contactGraphicalMeasure_real_globalSurvivalEvent_singleton_eq]
  rcases le_or_gt rate 0 with hnp | hr
  · exact contactThetaVert_eq_zero_of_nonpos (regularTreeBranchGraph k) hnp .base
  · have h_half : contactThetaVert (regularHalfTreeGraph k) rate [] = 0 :=
      contactThetaVert_regularHalfTreeGraph_eq_zero_of_le hk hle
    have h_loc : contactLocalTheta (regularTreeBranchGraph k) rate {.base} .base = 0 :=
      contactLocalTheta_regularTreeBranchGraph_eq_zero_of_le hk
        (hle.trans (contactCritRate_le_contactStrongCritRate _ _))
    exact contactThetaVert_regularTreeBranchGraph_eq_zero_of_half_and_local hr h_half h_loc

end EdgeCuttingAndC3

end ProbabilityTheory
