module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.DeckRank
public import PaperLib.Dynamics.TopologicalAnosovRigidity.LeafSeparation

/-!
# Unstable-Leaf Half-Space Separation, Leaf Order, and Global Intersection under Hausdorffness

Establishes half-space separation `E \ W^u(f, y) = V_-(y) ⊔ V_+(y)` for every unstable leaf in a
simply connected locally path-connected metric space `E` carrying positively oriented `(1, u)`
local product charts with exponential contraction, derives connectedness of each half-space, the
strict leaf partial order `LeafLt`, and uniform metric separation `r₀ ≤ dist a b` for
incomparable leaves.
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric Set Topology

/-! ### 1. Half-space separation by unstable leaves -/

section HalfSpaceSeparation

variable {E : Type*} [MetricSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  {u : ℕ} {f : E ≃ₜ E} {lam ε r₀ : ℝ}

private lemma norm_realEquivEuclideanOne (t : ℝ) : ‖realEquivEuclideanOne t‖ = |t| := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_one, realEquivEuclideanOne_apply, Real.norm_eq_abs, sq_abs,
    Real.sqrt_sq_eq_abs]

omit [LocallyPathConnectedSpace E] in
/-- On a positively oriented `(1, u)`-product chart overlap containing `w ∈ W^u(f, y)`, the sign
of `chartCoordS` agrees on a neighborhood of `w`. -/
private lemma chartCoordS_nonneg_iff_near_unstableSet
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcon_s : ∀ a b : E, b ∈ localStableSet f ε a →
      ∀ k : ℕ, dist ((f ^ (k : ℤ)) a) ((f ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet f ε a →
      ∀ k : ℕ, dist ((f ^ (-(k : ℤ))) a) ((f ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u f ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 u f ε (hpos a))
      (hb : IsLocalProductChart 1 u f ε (hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂,
          hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y)))
    {y a b w : E} (ha : a ∈ unstableSet f y) (hb : b ∈ unstableSet f y)
    (hw : w ∈ unstableSet f y) (hwa : w ∈ Set.range (hpos a)) (hwb : w ∈ Set.range (hpos b)) :
    ∃ W : Set E, IsOpen W ∧ w ∈ W ∧ W ⊆ Set.range (hpos a) ∩ Set.range (hpos b) ∧
      ∀ z ∈ W, (0 ≤ chartCoordS (hpos a) (hh a).1.1 z ↔
        0 ≤ chartCoordS (hpos b) (hh b).1.1 z) := by
  have ha0 : chartCoordS (hpos a) (hh a).1.1 w = 0 := by
    have hcut := unstableSet_inter_range_chart_eq_plaque hlam hε hr₀ hcon_s hcon_u hpos hh hinc
      ha ⟨(0, 0), (hh a).2.1⟩
    have hw_loc : w ∈ localUnstableSet f ε a := by
      have : w ∈ localUnstableSet f ε a ∩ Set.range (hpos a) := by
        rw [← hcut]; exact ⟨hw, hwa⟩
      exact this.1
    have h1 :=
      (mem_localUnstableSet_iff_chartCoordS_eq (hh a).1 ⟨(0, 0), (hh a).2.1⟩ hwa).mp hw_loc
    have h2 : chartCoordS (hpos a) (hh a).1.1 a = 0 := by
      calc chartCoordS (hpos a) (hh a).1.1 a
          = chartCoordS (hpos a) (hh a).1.1 (hpos a (0, 0)) := congrArg _ (hh a).2.1.symm
        _ = 0 := by rw [chartCoordS_apply]; rfl
    exact h1.symm.trans h2
  let u₀ : EuclideanSpace ℝ (Fin u) := chartCoordU (hpos a) (hh a).1.1 w
  have hw_eq : hpos a (0, u₀) = w := by
    have h1 := chart_apply_coords (hh a).1.1 hwa
    rwa [ha0, realEquivEuclideanOne_zero] at h1
  have hopen_pre : IsOpen (hpos a ⁻¹' Set.range (hpos b)) :=
    (hh b).1.1.isOpen_range.preimage (hh a).1.1.continuous
  have hmem_pre :
      ((0 : EuclideanSpace ℝ (Fin 1)), u₀) ∈ hpos a ⁻¹' Set.range (hpos b) := by
    change hpos a (0, u₀) ∈ Set.range (hpos b); rwa [hw_eq]
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_pre _ hmem_pre
  let B : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u)) :=
    Metric.ball 0 δ ×ˢ Metric.ball u₀ δ
  have hB_open : IsOpen B := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hB_sub : B ⊆ hpos a ⁻¹' Set.range (hpos b) := fun ⟨p, q⟩ ⟨hp, hq⟩ ↦
    hδ_sub (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hp hq)
  let W : Set E := hpos a '' B
  refine ⟨W, (hh a).1.1.isOpenMap _ hB_open,
    ⟨(0, u₀), ⟨Metric.mem_ball_self hδ_pos, Metric.mem_ball_self hδ_pos⟩, hw_eq⟩,
    ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨p, rfl⟩, hB_sub hp⟩
  · rintro z ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
    let t : ℝ := realEquivEuclideanOne.symm p
    have hp_eq : p = realEquivEuclideanOne t := (realEquivEuclideanOne.apply_symm_apply p).symm
    have ht_lt : |t| < δ := by
      have : dist p 0 < δ := hp
      rwa [hp_eq, dist_zero_right, norm_realEquivEuclideanOne] at this
    have hza_s : chartCoordS (hpos a) (hh a).1.1 (hpos a (p, q)) = t := by
      rw [hp_eq, chartCoordS_apply, realEquivEuclideanOne_apply]
    have h0q_in_u : hpos a (0, q) ∈ unstableSet f y := by
      have h1 : hpos a (0, q) ∈ hpos a '' ({0} ×ˢ Set.univ) :=
        ⟨(0, q), ⟨rfl, Set.mem_univ _⟩, rfl⟩
      rw [((hh a).1.2 0 0).2, (hh a).2.1] at h1
      exact mem_unstableSet_trans ha (localUnstableSet_subset_unstableSet_of_exp hlam hcon_u a h1.1)
    have h0q_in_b : hpos a (0, q) ∈ Set.range (hpos b) :=
      hB_sub ⟨Metric.mem_ball_self hδ_pos, hq⟩
    have hb0 : chartCoordS (hpos b) (hh b).1.1 (hpos a (0, q)) = 0 := by
      have hcut := unstableSet_inter_range_chart_eq_plaque hlam hε hr₀ hcon_s hcon_u hpos hh hinc
        hb ⟨(0, 0), (hh b).2.1⟩
      have h_loc : hpos a (0, q) ∈ localUnstableSet f ε b := by
        have : hpos a (0, q) ∈ localUnstableSet f ε b ∩ Set.range (hpos b) := by
          rw [← hcut]; exact ⟨h0q_in_u, h0q_in_b⟩
        exact this.1
      have h1 := (mem_localUnstableSet_iff_chartCoordS_eq (hh b).1 ⟨(0, 0), (hh b).2.1⟩
        h0q_in_b).mp h_loc
      have h2 : chartCoordS (hpos b) (hh b).1.1 b = 0 := by
        calc chartCoordS (hpos b) (hh b).1.1 b
            = chartCoordS (hpos b) (hh b).1.1 (hpos b (0, 0)) := congrArg _ (hh b).2.1.symm
          _ = 0 := by rw [chartCoordS_apply]; rfl
      exact h1.symm.trans h2
    rw [hza_s, hp_eq]
    rcases lt_trichotomy t 0 with hneg | ht0 | hpos_t
    · have hseg :
          ∀ τ ∈ Set.Icc t 0, hpos a (realEquivEuclideanOne τ, q) ∈ Set.range (hpos b) :=
        fun τ hτ ↦ hB_sub ⟨by
          rw [Metric.mem_ball, dist_zero_right, norm_realEquivEuclideanOne, abs_of_nonpos hτ.2]
          rw [abs_of_neg hneg] at ht_lt; linarith [hτ.1], hq⟩
      have hlt := hinc a b (hh a).1 (hh b).1 q hneg hseg
      rw [realEquivEuclideanOne_zero, hb0] at hlt
      exact iff_of_false (not_le.mpr hneg) (not_le.mpr hlt)
    · rw [ht0, realEquivEuclideanOne_zero, hb0]
    · have hseg :
          ∀ τ ∈ Set.Icc 0 t, hpos a (realEquivEuclideanOne τ, q) ∈ Set.range (hpos b) :=
        fun τ hτ ↦ hB_sub ⟨by
          rw [Metric.mem_ball, dist_zero_right, norm_realEquivEuclideanOne, abs_of_nonneg hτ.1]
          rw [abs_of_pos hpos_t] at ht_lt; linarith [hτ.2], hq⟩
      have hlt := hinc a b (hh a).1 (hh b).1 q hpos_t hseg
      rw [realEquivEuclideanOne_zero, hb0] at hlt
      exact iff_of_true hpos_t.le hlt.le

/-- **Half-space separation theorem**: every unstable leaf `W^u(f, y)` separates the simply
connected space `E` into two disjoint open `W^u`-saturated half-spaces `V_neg ⊔ V_pos` matching
the positive transverse orientation along every positively oriented chart centered on `W^u(f, y)`.
-/
theorem exists_unstableSet_halfSpaces
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcon_s : ∀ a b : E, b ∈ localStableSet f ε a →
      ∀ k : ℕ, dist ((f ^ (k : ℤ)) a) ((f ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet f ε a →
      ∀ k : ℕ, dist ((f ^ (-(k : ℤ))) a) ((f ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u f ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 u f ε (hpos a))
      (hb : IsLocalProductChart 1 u f ε (hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂,
          hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y)))
    (y : E) :
    ∃ V_neg V_pos : Set E,
      IsOpen V_neg ∧ IsOpen V_pos ∧ Disjoint V_neg V_pos ∧
      V_neg ∪ V_pos = (unstableSet f y)ᶜ ∧
      (∀ a ∈ unstableSet f y, ∀ z ∈ Set.range (hpos a),
        (chartCoordS (hpos a) (hh a).1.1 z < 0 → z ∈ V_neg) ∧
        (0 < chartCoordS (hpos a) (hh a).1.1 z → z ∈ V_pos)) := by
  classical
  let L : Set E := unstableSet f y
  have hL_closed : IsClosed L :=
    isClosed_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc y
  have hLc_open : IsOpen Lᶜ := hL_closed.isOpen_compl
  -- Build a 2-sheeted covering space `(E × Bool, tHalf)` over `E` that swaps sheets across `L`.
  let U (a : E) : Set E := if a ∈ L then Set.range (hpos a) else Lᶜ
  have hU_open : ∀ a : E, IsOpen (U a) := fun a ↦ by
    by_cases ha : a ∈ L
    · simp only [U, ha, ↓reduceIte]; exact (hh a).1.1.isOpen_range
    · simp only [U, ha, ↓reduceIte]; exact hLc_open
  have hU_self : ∀ a : E, a ∈ U a := fun a ↦ by
    by_cases ha : a ∈ L
    · simp only [U, ha, ↓reduceIte]; exact ⟨(0, 0), (hh a).2.1⟩
    · simp only [U, ha, ↓reduceIte]; exact ha
  let sgn (a w : E) : Bool :=
    if a ∈ L then decide (0 ≤ chartCoordS (hpos a) (hh a).1.1 w) else true
  have hsgn_eq_zero_iff : ∀ a ∈ L, ∀ z ∈ Set.range (hpos a),
      chartCoordS (hpos a) (hh a).1.1 z = 0 ↔ z ∈ L := fun a ha z hz ↦ by
    have hcut := unstableSet_inter_range_chart_eq_plaque hlam hε hr₀ hcon_s hcon_u hpos hh hinc
      ha ⟨(0, 0), (hh a).2.1⟩
    have ha0 : chartCoordS (hpos a) (hh a).1.1 a = 0 := by
      calc chartCoordS (hpos a) (hh a).1.1 a
          = chartCoordS (hpos a) (hh a).1.1 (hpos a (0, 0)) := congrArg _ (hh a).2.1.symm
        _ = 0 := by rw [chartCoordS_apply]; rfl
    constructor
    · intro h0
      have hloc : z ∈ localUnstableSet f ε a :=
        (mem_localUnstableSet_iff_chartCoordS_eq (hh a).1 ⟨(0, 0), (hh a).2.1⟩ hz).mpr
          (ha0.trans h0.symm)
      have hmem : z ∈ L ∩ Set.range (hpos a) := by rw [hcut]; exact ⟨hloc, hz⟩
      exact hmem.1
    · intro hzL
      have hmem : z ∈ localUnstableSet f ε a ∩ Set.range (hpos a) := by
        rw [← hcut]; exact ⟨hzL, hz⟩
      have h1 := (mem_localUnstableSet_iff_chartCoordS_eq (hh a).1
        ⟨(0, 0), (hh a).2.1⟩ hz).mp hmem.1
      exact h1.symm.trans ha0
  have hsgn_loc : ∀ a b w, w ∈ U a ∩ U b →
      ∃ W : Set E, IsOpen W ∧ w ∈ W ∧ W ⊆ U a ∩ U b ∧
        ∀ z ∈ W, (sgn a z == sgn b z) = (sgn a w == sgn b w) := by
    intro a b w ⟨hwa, hwb⟩
    by_cases hwL : w ∈ L
    · have haL : a ∈ L := by
        by_contra hna; simp only [U, hna, ↓reduceIte] at hwa; exact hwa hwL
      have hbL : b ∈ L := by
        by_contra hnb; simp only [U, hnb, ↓reduceIte] at hwb; exact hwb hwL
      simp only [U, haL, hbL, ↓reduceIte] at hwa hwb ⊢
      obtain ⟨W, hWo, hwW, hWsub, hWiff⟩ :=
        chartCoordS_nonneg_iff_near_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          haL hbL hwL hwa hwb
      refine ⟨W, hWo, hwW, hWsub, fun z hz ↦ ?_⟩
      simp only [sgn, haL, hbL, ↓reduceIte]
      have hz_eq : decide (0 ≤ chartCoordS (hpos a) (hh a).1.1 z) =
          decide (0 ≤ chartCoordS (hpos b) (hh b).1.1 z) := by
        by_cases hza : 0 ≤ chartCoordS (hpos a) (hh a).1.1 z
        · simp only [hza, (hWiff z hz).mp hza, decide_true]
        · have hzb : ¬ 0 ≤ chartCoordS (hpos b) (hh b).1.1 z := mt (hWiff z hz).mpr hza
          simp only [hza, hzb, decide_false]
      have hw_eq : decide (0 ≤ chartCoordS (hpos a) (hh a).1.1 w) =
          decide (0 ≤ chartCoordS (hpos b) (hh b).1.1 w) := by
        by_cases hwa' : 0 ≤ chartCoordS (hpos a) (hh a).1.1 w
        · simp only [hwa', (hWiff w hwW).mp hwa', decide_true]
        · have hwb' : ¬ 0 ≤ chartCoordS (hpos b) (hh b).1.1 w := mt (hWiff w hwW).mpr hwa'
          simp only [hwa', hwb', decide_false]
      rw [hz_eq, hw_eq, beq_self_eq_true, beq_self_eq_true]
    · -- `w ∉ L`: both `sgn a` and `sgn b` are locally constant near `w`!
      have hloc_one : ∀ c : E, w ∈ U c →
          ∃ W : Set E, IsOpen W ∧ w ∈ W ∧ W ⊆ U c ∧ ∀ z ∈ W, sgn c z = sgn c w := by
        intro c hwc
        by_cases hcL : c ∈ L
        · simp only [U, hcL, ↓reduceIte] at hwc ⊢
          have hne0 : chartCoordS (hpos c) (hh c).1.1 w ≠ 0 :=
            mt (hsgn_eq_zero_iff c hcL w hwc).mp hwL
          have hcont : ContinuousOn (chartCoordS (hpos c) (hh c).1.1) (Set.range (hpos c)) :=
            continuousOn_chartCoordS (hh c).1.1
          rcases lt_or_gt_of_ne hne0 with hlt | hgt
          · have hpre : IsOpen {z ∈ Set.range (hpos c) |
                chartCoordS (hpos c) (hh c).1.1 z < 0} :=
              hcont.isOpen_inter_preimage (hh c).1.1.isOpen_range isOpen_Iio
            refine ⟨_, hpre, ⟨hwc, hlt⟩, fun z hz ↦ hz.1, fun z hz ↦ ?_⟩
            simp only [sgn, hcL, ↓reduceIte, decide_eq_false (not_le.mpr hz.2),
              decide_eq_false (not_le.mpr hlt)]
          · have hpre : IsOpen {z ∈ Set.range (hpos c) |
                0 < chartCoordS (hpos c) (hh c).1.1 z} :=
              hcont.isOpen_inter_preimage (hh c).1.1.isOpen_range isOpen_Ioi
            refine ⟨_, hpre, ⟨hwc, hgt⟩, fun z hz ↦ hz.1, fun z hz ↦ ?_⟩
            simp only [sgn, hcL, ↓reduceIte, decide_eq_true hz.2.le, decide_eq_true hgt.le]
        · refine ⟨Lᶜ, hLc_open, hwL, by simp only [U, hcL, ↓reduceIte]; exact Subset.rfl,
            fun z _ ↦ by simp only [sgn, hcL, ↓reduceIte]⟩
      obtain ⟨Wa, hWao, hwWa, hWasub, hWaeq⟩ := hloc_one a hwa
      obtain ⟨Wb, hWbo, hwWb, hWbsub, hWbeq⟩ := hloc_one b hwb
      exact ⟨Wa ∩ Wb, hWao.inter hWbo, ⟨hwWa, hwWb⟩,
        fun z hz ↦ ⟨hWasub hz.1, hWbsub hz.2⟩,
        fun z hz ↦ by rw [hWaeq z hz.1, hWbeq z hz.2]⟩
  let φ (a : E) : U a × Bool → E × Bool := fun p ↦ (p.1.1, sgn a p.1.1 == p.2)
  let tHalf : TopologicalSpace (E × Bool) :=
    { IsOpen := fun V ↦ ∀ a : E, IsOpen (φ a ⁻¹' V)
      isOpen_univ := fun _ ↦ isOpen_univ
      isOpen_inter := fun _ _ h1 h2 a ↦ (h1 a).inter (h2 a)
      isOpen_sUnion := fun S hS a ↦ by
        rw [Set.preimage_sUnion]
        exact isOpen_biUnion fun V hV ↦ hS V hV a }
  have hφ_open_img : ∀ (a : E) (W : Set (U a × Bool)), IsOpen W →
      @IsOpen (E × Bool) tHalf (φ a '' W) := by
    intro a W hW b
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨⟨w, hwb⟩, s⟩ ⟨⟨⟨w', hwa⟩, s'⟩, hmemW, heq⟩
    have hww : w' = w := (Prod.ext_iff.mp heq).1
    subst w'
    have hss : (sgn a w == s') = (sgn b w == s) := (Prod.ext_iff.mp heq).2
    obtain ⟨O, hOo, hwO, hOsub, hOeq⟩ := hsgn_loc a b w ⟨hwa, hwb⟩
    have hW_pre : IsOpen {z : U a | (z, s') ∈ W} :=
      hW.preimage (continuous_id.prodMk continuous_const)
    obtain ⟨V₁, hV₁o, hV₁_eq⟩ := isOpen_induced_iff.mp hW_pre
    have hwV₁ : w ∈ V₁ := by
      have : (⟨w, hwa⟩ : U a) ∈ Subtype.val ⁻¹' V₁ := hV₁_eq.symm ▸ hmemW
      exact this
    let O' : Set (U b × Bool) := (Subtype.val ⁻¹' (O ∩ V₁)) ×ˢ {s}
    refine ⟨O', ?_,
      (hOo.inter hV₁o).preimage continuous_subtype_val |>.prod (isOpen_discrete _),
      ⟨⟨hwO, hwV₁⟩, rfl⟩⟩
    rintro ⟨⟨z, hzb⟩, sz⟩ ⟨⟨hzO, hzV₁⟩, hsz⟩
    simp only [Set.mem_singleton_iff] at hsz; subst sz
    have hza : z ∈ U a := (hOsub hzO).1
    have hzW : (⟨z, hza⟩, s') ∈ W := by
      have : (⟨z, hza⟩ : U a) ∈ Subtype.val ⁻¹' V₁ := hzV₁
      rwa [hV₁_eq] at this
    refine ⟨(⟨z, hza⟩, s'), hzW, Prod.ext rfl ?_⟩
    have hzeq := hOeq z hzO
    change (sgn a z == s') = (sgn b z == s)
    revert hss hzeq
    cases sgn a z <;> cases sgn b z <;> cases sgn a w <;> cases sgn b w <;>
      cases s <;> cases s' <;> decide
  have hcov : @IsCoveringMap (E × Bool) E tHalf _ Prod.fst := by
    intro a
    have hopen_pre : @IsOpen (E × Bool) tHalf (Prod.fst ⁻¹' U a) := by
      have heq : Prod.fst ⁻¹' U a = φ a '' Set.univ := by
        ext ⟨w, b⟩
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_univ, true_and, Prod.exists,
          Subtype.exists, φ]
        constructor
        · intro hw
          refine ⟨w, hw, sgn a w == b, Prod.ext rfl ?_⟩
          cases sgn a w <;> cases b <;> rfl
        · rintro ⟨w', hw', _, heq⟩
          have h1 : w' = w := (Prod.ext_iff.mp heq).1
          exact h1 ▸ hw'
      rw [heq]; exact hφ_open_img a Set.univ isOpen_univ
    let H : @Homeomorph (Prod.fst ⁻¹' U a) (U a × Bool)
        (@instTopologicalSpaceSubtype _ _ tHalf) _ :=
      { toFun := fun p ↦ (⟨p.1.1, p.2⟩, sgn a p.1.1 == p.1.2)
        invFun := fun q ↦ ⟨φ a q, q.1.2⟩
        left_inv := fun ⟨⟨w, b⟩, hw⟩ ↦ Subtype.ext (Prod.ext rfl (by
          dsimp [φ]; cases sgn a w <;> cases b <;> rfl))
        right_inv := fun ⟨⟨w, hw⟩, s⟩ ↦ Prod.ext rfl (by
          dsimp [φ]; cases sgn a w <;> cases s <;> rfl)
        continuous_toFun := by
          rw [@continuous_def _ _ (@instTopologicalSpaceSubtype _ _ tHalf)]
          intro W hW
          have hpre_eq : (fun p : Prod.fst ⁻¹' U a ↦
              (⟨p.1.1, p.2⟩, sgn a p.1.1 == p.1.2)) ⁻¹' W =
              Subtype.val ⁻¹' (φ a '' W) := by
            ext ⟨⟨w, b⟩, hw⟩
            simp only [Set.mem_preimage, Set.mem_image, Prod.exists, Subtype.exists, φ]
            constructor
            · intro hm
              refine ⟨w, hw, sgn a w == b, hm, Prod.ext rfl ?_⟩
              cases sgn a w <;> cases b <;> rfl
            · rintro ⟨w', hw', s, hsW, heq⟩
              have h1 : w' = w := (Prod.ext_iff.mp heq).1
              have h2 : (sgn a w' == s) = b := (Prod.ext_iff.mp heq).2
              subst w'
              have hs_eq : (sgn a w == b) = s := by
                rw [← h2]; cases sgn a w <;> cases s <;> rfl
              rwa [hs_eq]
          rw [hpre_eq]
          exact @isOpen_induced _ _ tHalf _ _ (hφ_open_img a W hW)
        continuous_invFun := by
          have hφc : @Continuous (U a × Bool) (E × Bool) _ tHalf (φ a) := by
            rw [@continuous_def _ _ _ tHalf]; intro V hV; exact hV a
          exact @Continuous.subtype_mk (E × Bool) (U a × Bool) tHalf _ _ (φ a) hφc _ }
    have heven : @IsEvenlyCovered (E × Bool) E tHalf _ Prod.fst a Bool _ :=
      ⟨inferInstance, U a, hU_self a, hU_open a, hopen_pre, H, fun _ ↦ rfl⟩
    exact heven.to_isEvenlyCovered_preimage
  -- Lift `id : E → E` to a continuous global section `sec` with `sec y = (y, true)`.
  obtain ⟨sec, ⟨hsec_y, hsec_comp⟩, -⟩ :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id E) y (y, true) rfl
  have hsec_fst : ∀ z : E, (sec z).1 = z := fun z ↦ congrFun hsec_comp z
  have hsec_loc_const : ∀ a : E,
      Continuous (fun z : U a ↦ sgn a z.1 == (sec z.1).2) := fun a ↦ by
    rw [continuous_def]
    intro S _
    have hW_open : IsOpen (Set.univ ×ˢ S : Set (U a × Bool)) :=
      isOpen_univ.prod (isOpen_discrete S)
    have hV_open : @IsOpen (E × Bool) tHalf (φ a '' (Set.univ ×ˢ S)) :=
      hφ_open_img a _ hW_open
    have hpre_open : IsOpen (sec ⁻¹' (φ a '' (Set.univ ×ˢ S))) :=
      (@Continuous.isOpen_preimage E (E × Bool) _ tHalf sec sec.continuous _ hV_open)
    have heq : (fun z : U a ↦ sgn a z.1 == (sec z.1).2) ⁻¹' S =
        Subtype.val ⁻¹' (sec ⁻¹' (φ a '' (Set.univ ×ˢ S))) := by
      ext ⟨z, hz⟩
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_prod, Set.mem_univ, true_and,
        Prod.exists, Subtype.exists, φ]
      constructor
      · intro hm
        refine ⟨z, hz, sgn a z == (sec z).2, hm, Prod.ext (hsec_fst z).symm ?_⟩
        cases sgn a z <;> cases (sec z).2 <;> rfl
      · rintro ⟨w', hw', s, hsS, heq⟩
        have h1 : w' = z := (Prod.ext_iff.mp heq).1.trans (hsec_fst z)
        have h2 : (sgn a w' == s) = (sec z).2 := (Prod.ext_iff.mp heq).2
        subst w'
        have hs_eq : (sgn a z == (sec z).2) = s := by
          rw [← h2]; cases sgn a z <;> cases s <;> rfl
        rwa [hs_eq]
    rw [heq]
    exact hpre_open.preimage continuous_subtype_val
  -- On every connected `Set.range (hpos a)` (`a ∈ L`), `sgn a z == (sec z).2` is constant!
  have hconst_chart : ∀ a ∈ L, ∀ z ∈ Set.range (hpos a),
      (sgn a z == (sec z).2) = (sgn a a == (sec a).2) := by
    intro a ha z hz
    have hconn : IsConnected (Set.range (hpos a)) := by
      rw [← Set.image_univ]
      exact isConnected_univ.image (hpos a) (hh a).1.1.continuous.continuousOn
    have hconn_sub : ConnectedSpace (U a) := by
      have : U a = Set.range (hpos a) := by simp only [U, ha, ↓reduceIte]
      rw [this]; exact isConnected_iff_connectedSpace.mp hconn
    have haU : a ∈ U a := hU_self a
    have hzU : z ∈ U a := by simpa only [U, ha, ↓reduceIte] using hz
    exact IsPreconnected.subsingleton (isPreconnected_univ.image _ (hsec_loc_const a).continuousOn)
      ⟨⟨z, hzU⟩, Set.mem_univ _, rfl⟩ ⟨⟨a, haU⟩, Set.mem_univ _, rfl⟩
  -- On the connected leaf `L ≃ₜ ℝ^u`, `a ↦ (sec a).2` is locally constant, hence `true`.
  have hsec_on_L : ∀ a ∈ L, (sec a).2 = true := by
    have hL_conn : ConnectedSpace ↥L := by
      obtain ⟨e_u⟩ := exists_unstableSet_homeomorph_euclideanSpace
        hlam hε hr₀ hcon_s hcon_u hpos hh hinc y
      exact e_u.symm.surjective.connectedSpace e_u.symm.continuous
    have hcont_L : Continuous (fun a : ↥L ↦ (sec a.1).2) := by
      rw [continuous_iff_continuousAt]
      intro ⟨a, ha⟩
      have ha_sgn : ∀ z ∈ Set.range (hpos a), z ∈ L → sgn a z = true := fun z hz hzL ↦ by
        simp only [sgn, ha, ↓reduceIte, decide_eq_true_eq]
        rw [(hsgn_eq_zero_iff a ha z hz).mpr hzL]
      have hev : (fun b : ↥L ↦ (sec b.1).2) =ᶠ[nhds ⟨a, ha⟩] fun _ ↦ (sec a).2 := by
        have hopen : IsOpen ((Subtype.val : ↥L → E) ⁻¹' Set.range (hpos a)) :=
          (hh a).1.1.isOpen_range.preimage continuous_subtype_val
        filter_upwards [hopen.mem_nhds ⟨(0, 0), (hh a).2.1⟩] with ⟨b, hb⟩ hba
        have h1 := hconst_chart a ha b hba
        rw [ha_sgn b hba hb, ha_sgn a ⟨(0, 0), (hh a).2.1⟩ ha] at h1
        simpa using h1
      exact continuousAt_const.congr hev.symm
    intro a ha
    have heq := IsPreconnected.subsingleton (isPreconnected_univ.image _ hcont_L.continuousOn)
      ⟨⟨a, ha⟩, Set.mem_univ _, rfl⟩
      ⟨⟨y, mem_unstableSet_self f y⟩, Set.mem_univ _, rfl⟩
    have hy_val : (sec y).2 = true := congrArg Prod.snd hsec_y
    exact heq.trans hy_val
  -- Define `V_neg` and `V_pos` via `(sec z).2` on `Lᶜ`.
  let V_neg : Set E := {z ∈ Lᶜ | (sec z).2 = false}
  let V_pos : Set E := {z ∈ Lᶜ | (sec z).2 = true}
  have hopen_side : ∀ b : Bool, IsOpen {z ∈ Lᶜ | (sec z).2 = b} := fun b ↦ by
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨hzLc, hzb⟩
    have hzn : z ∉ L := hzLc
    have hsub : IsOpen ((fun w : U z ↦ sgn z w.1 == (sec w.1).2) ⁻¹' {b}) :=
      (isOpen_discrete _).preimage (hsec_loc_const z)
    obtain ⟨O, hOo, hOeq⟩ := isOpen_induced_iff.mp hsub
    have hzUz : z ∈ U z := hU_self z
    have hUz_eq : U z = Lᶜ := by simp only [U, hzn, ↓reduceIte]
    have hzO : z ∈ O := by
      have : (⟨z, hzUz⟩ : U z) ∈ Subtype.val ⁻¹' O := by
        rw [hOeq]; simp only [Set.mem_preimage, Set.mem_singleton_iff, sgn, hzn, ↓reduceIte,
          Bool.true_beq, hzb]
      exact this
    refine ⟨O ∩ Lᶜ, ?_, hOo.inter hLc_open, ⟨hzO, hzLc⟩⟩
    rintro w ⟨hwO, hwLc⟩
    refine ⟨hwLc, ?_⟩
    have hwUz : w ∈ U z := hUz_eq.symm ▸ hwLc
    have hmem : (⟨w, hwUz⟩ : U z) ∈ Subtype.val ⁻¹' O := hwO
    rw [hOeq] at hmem
    simpa only [Set.mem_preimage, Set.mem_singleton_iff, sgn, hzn, ↓reduceIte, Bool.true_beq]
      using hmem
  refine ⟨V_neg, V_pos, hopen_side false, hopen_side true, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro z ⟨-, h1⟩ ⟨-, h2⟩; rw [h1] at h2; exact Bool.false_ne_true h2
  · ext z; simp only [V_neg, V_pos, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; cases hb : (sec z).2
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr ⟨h, rfl⟩
  · intro a ha z hz
    have haL : a ∈ L := ha
    have h1 := hconst_chart a haL z hz
    have ha_sgn : sgn a a = true := by
      simp only [sgn, haL, ↓reduceIte, decide_eq_true_eq]
      rw [(hsgn_eq_zero_iff a haL a ⟨(0, 0), (hh a).2.1⟩).mpr haL]
    rw [ha_sgn, hsec_on_L a haL] at h1
    have hsec_eq : (sec z).2 = sgn a z := by
      cases hs : sgn a z <;> cases hb : (sec z).2 <;> simp_all
    constructor
    · intro hneg
      have hzLc : z ∈ Lᶜ := mt (hsgn_eq_zero_iff a haL z hz).mpr hneg.ne
      have hsgn_f : sgn a z = false := by
        simp only [sgn, haL, ↓reduceIte, decide_eq_false (not_le.mpr hneg)]
      exact ⟨hzLc, hsec_eq.trans hsgn_f⟩
    · intro hpos_z
      have hzLc : z ∈ Lᶜ := mt (hsgn_eq_zero_iff a haL z hz).mpr hpos_z.ne'
      have hsgn_t : sgn a z = true := by
        simp only [sgn, haL, ↓reduceIte, decide_eq_true hpos_z.le]
      exact ⟨hzLc, hsec_eq.trans hsgn_t⟩

end HalfSpaceSeparation

/-! ### 2. Connectedness of half-spaces, strict leaf partial order, and uniform separation -/

section LeafPartialOrder

/-- The positive half-space of the unstable leaf `W^u(f, y)` determined by positively oriented
charts `hpos`: the path component in `(W^u(f, y))ᶜ` of `hpos y (realEquivEuclideanOne 1, 0)`. -/
def unstableHalfPos {E : Type*} [PseudoMetricSpace E] {u : ℕ} (f : E ≃ₜ E)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E) (y : E) : Set E :=
  {z | JoinedIn (unstableSet f y)ᶜ (hpos y (realEquivEuclideanOne 1, 0)) z}

/-- The negative half-space of the unstable leaf `W^u(f, y)` determined by positively oriented
charts `hpos`: the path component in `(W^u(f, y))ᶜ` of
`hpos y (realEquivEuclideanOne (-1), 0)`. -/
def unstableHalfNeg {E : Type*} [PseudoMetricSpace E] {u : ℕ} (f : E ≃ₜ E)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E) (y : E) : Set E :=
  {z | JoinedIn (unstableSet f y)ᶜ (hpos y (realEquivEuclideanOne (-1), 0)) z}

/-- Strict partial order on unstable leaves: `LeafLt f hpos a b` means `b` lies in the positive
half-space of `a` and `a` lies in the negative half-space of `b`. -/
def LeafLt {E : Type*} [PseudoMetricSpace E] {u : ℕ} (f : E ≃ₜ E)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (a b : E) : Prop :=
  b ∈ unstableHalfPos f hpos a ∧ a ∈ unstableHalfNeg f hpos b

lemma mem_unstableHalfPos_iff {E : Type*} [PseudoMetricSpace E] {u : ℕ} (f : E ≃ₜ E)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E) (y z : E) :
    z ∈ unstableHalfPos f hpos y ↔
      JoinedIn (unstableSet f y)ᶜ (hpos y (realEquivEuclideanOne 1, 0)) z := Iff.rfl

lemma mem_unstableHalfNeg_iff {E : Type*} [PseudoMetricSpace E] {u : ℕ} (f : E ≃ₜ E)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E) (y z : E) :
    z ∈ unstableHalfNeg f hpos y ↔
      JoinedIn (unstableSet f y)ᶜ (hpos y (realEquivEuclideanOne (-1), 0)) z := Iff.rfl

lemma leafLt_def {E : Type*} [PseudoMetricSpace E] {u : ℕ} (f : E ≃ₜ E)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E) (a b : E) :
    LeafLt f hpos a b ↔
      b ∈ unstableHalfPos f hpos a ∧ a ∈ unstableHalfNeg f hpos b := Iff.rfl

@[simp] lemma notMem_unstableHalfPos_self {E : Type*} [PseudoMetricSpace E] {u : ℕ}
    (f : E ≃ₜ E) (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (y : E) : y ∉ unstableHalfPos f hpos y :=
  fun h ↦ ((mem_unstableHalfPos_iff f hpos y y).mp h).target_mem (mem_unstableSet_self f y)

@[simp] lemma notMem_unstableHalfNeg_self {E : Type*} [PseudoMetricSpace E] {u : ℕ}
    (f : E ≃ₜ E) (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (y : E) : y ∉ unstableHalfNeg f hpos y :=
  fun h ↦ ((mem_unstableHalfNeg_iff f hpos y y).mp h).target_mem (mem_unstableSet_self f y)

@[simp] lemma leafLt_irrefl {E : Type*} [PseudoMetricSpace E] {u : ℕ} (f : E ≃ₜ E)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E) (a : E) :
    ¬ LeafLt f hpos a a :=
  fun h ↦ notMem_unstableHalfPos_self f hpos a h.1

section OrderLemmas

variable {E : Type*} [MetricSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  {u : ℕ} {f : E ≃ₜ E} {lam ε r₀ : ℝ}
  (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
  (hcon_s : ∀ a b : E, b ∈ localStableSet f ε a →
    ∀ k : ℕ, dist ((f ^ (k : ℤ)) a) ((f ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
  (hcon_u : ∀ a b : E, b ∈ localUnstableSet f ε a →
    ∀ k : ℕ, dist ((f ^ (-(k : ℤ))) a) ((f ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
  (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
  (hh : ∀ a : E, IsLocalProductChart 1 u f ε (hpos a) ∧ hpos a (0, 0) = a ∧
    Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
  (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 u f ε (hpos a))
    (hb : IsLocalProductChart 1 u f ε (hpos b)),
    ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
      (∀ t ∈ Set.Icc t₁ t₂,
        hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
      chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y)))

include hlam hε hr₀ hcon_s hcon_u hh hinc

omit [LocallyPathConnectedSpace E] in
/-- Unified path-connectedness proof for either side (`sgn = 1` or `sgn = -1`) of a half-space
separation of `(W^u(f, y))ᶜ`. -/
private lemma isPathConnected_halfSpace_of_chart_side
    {y : E} {V W : Set E} {sgn : ℝ} (hsgn : sgn * sgn = 1)
    (hVo : IsOpen V) (hWo : IsOpen W) (hdisj : Disjoint V W)
    (hunion : V ∪ W = (unstableSet f y)ᶜ)
    (hchart : ∀ a ∈ unstableSet f y, ∀ z ∈ Set.range (hpos a),
      (0 < sgn * chartCoordS (hpos a) (hh a).1.1 z → z ∈ V) ∧
      (sgn * chartCoordS (hpos a) (hh a).1.1 z < 0 → z ∈ W)) :
    IsPathConnected V := by
  let L : Set E := unstableSet f y
  have hL_closed : IsClosed L :=
    isClosed_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc y
  have hV_sub : V ⊆ Lᶜ := fun z hz ↦ hunion ▸ Or.inl hz
  have hsgn_pos_of_mem : ∀ a ∈ L, ∀ z ∈ Set.range (hpos a), z ∈ V →
      0 < sgn * chartCoordS (hpos a) (hh a).1.1 z := by
    intro a ha z hz hzV
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Set.disjoint_left.mp hdisj hzV ((hchart a ha z hz).2 hlt)
    · have hs0 : chartCoordS (hpos a) (hh a).1.1 z = 0 := by
        have hne : sgn ≠ 0 := by intro h0; rw [h0, zero_mul] at hsgn; exact zero_ne_one hsgn
        exact (mul_eq_zero.mp heq).resolve_left hne
      have ha0 : chartCoordS (hpos a) (hh a).1.1 a = 0 := by
        calc chartCoordS (hpos a) (hh a).1.1 a
            = chartCoordS (hpos a) (hh a).1.1 (hpos a (0, 0)) := congrArg _ (hh a).2.1.symm
          _ = 0 := by rw [chartCoordS_apply]; rfl
      have hloc : z ∈ localUnstableSet f ε a :=
        (mem_localUnstableSet_iff_chartCoordS_eq (hh a).1 ⟨(0, 0), (hh a).2.1⟩ hz).mpr
          (ha0.trans hs0.symm)
      exact hV_sub hzV (mem_unstableSet_trans ha
        (localUnstableSet_subset_unstableSet_of_exp hlam hcon_u a hloc))
  let basePt (a : E) : E := hpos a (realEquivEuclideanOne sgn, 0)
  have hbase_mem : ∀ a ∈ L, basePt a ∈ V := fun a ha ↦ by
    apply (hchart a ha (basePt a) ⟨_, rfl⟩).1
    rw [chartCoordS_apply, realEquivEuclideanOne_apply, hsgn]; exact zero_lt_one
  have hjoined_chart : ∀ a ∈ L, ∀ z₁ ∈ Set.range (hpos a),
      ∀ z₂ ∈ Set.range (hpos a), z₁ ∈ V → z₂ ∈ V → JoinedIn V z₁ z₂ := by
    intro a ha z₁ hz₁ z₂ hz₂ hz₁V hz₂V
    let s₁ := chartCoordS (hpos a) (hh a).1.1 z₁
    let u₁ := chartCoordU (hpos a) (hh a).1.1 z₁
    let s₂ := chartCoordS (hpos a) (hh a).1.1 z₂
    let u₂ := chartCoordU (hpos a) (hh a).1.1 z₂
    have hs₁ : 0 < sgn * s₁ := hsgn_pos_of_mem a ha z₁ hz₁ hz₁V
    have hs₂ : 0 < sgn * s₂ := hsgn_pos_of_mem a ha z₂ hz₂ hz₂V
    let g : ℝ → E := fun τ ↦
      hpos a (realEquivEuclideanOne ((1 - τ) * s₁ + τ * s₂), (1 - τ) • u₁ + τ • u₂)
    have hg_cont : Continuous g :=
      (hh a).1.1.continuous.comp
        ((realEquivEuclideanOne.continuous.comp
          (((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const))).prodMk
          (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)))
    refine JoinedIn.ofLine hg_cont.continuousOn ?_ ?_ ?_
    · change hpos a (realEquivEuclideanOne ((1 - 0) * s₁ + 0 * s₂),
        (1 - (0 : ℝ)) • u₁ + (0 : ℝ) • u₂) = z₁
      simp only [sub_zero, one_mul, zero_mul, add_zero, one_smul, zero_smul]
      exact chart_apply_coords (hh a).1.1 hz₁
    · change hpos a (realEquivEuclideanOne ((1 - 1) * s₁ + 1 * s₂),
        (1 - (1 : ℝ)) • u₁ + (1 : ℝ) • u₂) = z₂
      simp only [sub_self, zero_mul, one_mul, zero_add, zero_smul, one_smul]
      exact chart_apply_coords (hh a).1.1 hz₂
    · rintro _ ⟨τ, hτ, rfl⟩
      apply (hchart a ha (g τ) ⟨_, rfl⟩).1
      rw [chartCoordS_apply, realEquivEuclideanOne_apply]
      have hlin : sgn * ((1 - τ) * s₁ + τ * s₂) =
          (1 - τ) * (sgn * s₁) + τ * (sgn * s₂) := by ring
      rw [hlin]
      rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
      · linarith
      · have h1 : 0 ≤ (1 - τ) * (sgn * s₁) := mul_nonneg (sub_nonneg.mpr hτ.2) hs₁.le
        have h2 : 0 < τ * (sgn * s₂) := mul_pos hτ_pos hs₂
        linarith
  let p₀ : E := basePt y
  have hp₀V : p₀ ∈ V := hbase_mem y (mem_unstableSet_self f y)
  -- Show `basePt a` is joined to `p₀` in `V` for every `a ∈ L` via `L ≃ₜ ℝ^u`.
  let P : Set ↥L := {a | JoinedIn V p₀ (basePt a.1)}
  have hP_step : ∀ a ∈ L, ∀ b ∈ L, b ∈ Set.range (hpos a) →
      (JoinedIn V p₀ (basePt a) ↔ JoinedIn V p₀ (basePt b)) := by
    intro a ha b hb hba
    have hopen : IsOpen (hpos b ⁻¹' Set.range (hpos a)) :=
      (hh a).1.1.isOpen_range.preimage (hh b).1.1.continuous
    have h0 : ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin u))) ∈
        hpos b ⁻¹' Set.range (hpos a) := by
      change hpos b (0, 0) ∈ Set.range (hpos a); rwa [(hh b).2.1]
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen _ h0
    let w : E := hpos b (realEquivEuclideanOne (sgn * (δ / 2)), 0)
    have hw_a : w ∈ Set.range (hpos a) := by
      apply hδ_sub
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ (by simpa using hδ_pos)
      rw [dist_zero_right, norm_realEquivEuclideanOne, abs_mul]
      have hsgn_abs : |sgn| = 1 := by
        have : |sgn| * |sgn| = 1 := by rw [← abs_mul, hsgn, abs_one]
        nlinarith [abs_nonneg sgn]
      rw [hsgn_abs, one_mul, abs_of_pos (half_pos hδ_pos)]
      linarith
    have hwV : w ∈ V := by
      apply (hchart b hb w ⟨_, rfl⟩).1
      rw [chartCoordS_apply, realEquivEuclideanOne_apply]
      have : sgn * (sgn * (δ / 2)) = (sgn * sgn) * (δ / 2) := by ring
      rw [this, hsgn, one_mul]; exact half_pos hδ_pos
    have hwa_join : JoinedIn V (basePt a) w :=
      hjoined_chart a ha (basePt a) ⟨_, rfl⟩ w hw_a (hbase_mem a ha) hwV
    have hwb_join : JoinedIn V (basePt b) w :=
      hjoined_chart b hb (basePt b) ⟨_, rfl⟩ w ⟨_, rfl⟩ (hbase_mem b hb) hwV
    exact ⟨fun h ↦ h.trans (hwa_join.trans hwb_join.symm),
      fun h ↦ h.trans (hwb_join.trans hwa_join.symm)⟩
  have hP_open : IsOpen P := by
    rw [isOpen_iff_forall_mem_open]
    intro ⟨a, ha⟩ haP
    refine ⟨Subtype.val ⁻¹' Set.range (hpos a), ?_,
      (hh a).1.1.isOpen_range.preimage continuous_subtype_val, ⟨(0, 0), (hh a).2.1⟩⟩
    intro ⟨b, hb⟩ hba
    exact (hP_step a ha b hb hba).mp haP
  have hPc_open : IsOpen Pᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro ⟨a, ha⟩ haP
    refine ⟨Subtype.val ⁻¹' Set.range (hpos a), ?_,
      (hh a).1.1.isOpen_range.preimage continuous_subtype_val, ⟨(0, 0), (hh a).2.1⟩⟩
    intro ⟨b, hb⟩ hba hbP
    exact haP ((hP_step a ha b hb hba).mpr hbP)
  have hL_conn : ConnectedSpace ↥L := by
    obtain ⟨e_u⟩ := exists_unstableSet_homeomorph_euclideanSpace
      hlam hε hr₀ hcon_s hcon_u hpos hh hinc y
    exact e_u.symm.surjective.connectedSpace e_u.symm.continuous
  have hP_univ : P = Set.univ :=
    IsClopen.eq_univ ⟨isOpen_compl_iff.mp hPc_open, hP_open⟩
      ⟨⟨y, mem_unstableSet_self f y⟩, JoinedIn.refl hp₀V⟩
  -- Join any `z ∈ V` to `p₀` inside `V` via a first-hit path to `L`.
  refine ⟨p₀, hp₀V, fun z hzV ↦ ?_⟩
  let γ : Path z y := (PathConnectedSpace.joined z y).somePath
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | γ.extend t ∈ L}
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (hL_closed.preimage γ.continuous_extend)
  have hS_ne : S.Nonempty :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [γ.extend_one]; exact mem_unstableSet_self f y⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀_mem.1.1 with h0 | hpos_t
    · exfalso; apply hV_sub hzV
      have hmem := ht₀_mem.2; rw [← h0, γ.extend_zero] at hmem; exact hmem
    · exact hpos_t
  have hIco_in_V : ∀ t ∈ Set.Ico 0 t₀, γ.extend t ∈ V := by
    have hIco_sub : γ.extend '' Set.Ico 0 t₀ ⊆ V ∪ W := by
      rintro _ ⟨t, ht, rfl⟩
      rw [hunion]
      intro hmemL
      have htS : t ∈ S := ⟨⟨ht.1, ht.2.le.trans ht₀_mem.1.2⟩, hmemL⟩
      exact not_lt.mpr (csInf_le hS_bdd htS) ht.2
    have hconn : IsPreconnected (γ.extend '' Set.Ico 0 t₀) :=
      isPreconnected_Ico.image γ.extend γ.continuous_extend.continuousOn
    have h0_in : z ∈ γ.extend '' Set.Ico 0 t₀ :=
      ⟨0, ⟨le_rfl, ht₀_pos⟩, γ.extend_zero⟩
    have hsubV : γ.extend '' Set.Ico 0 t₀ ⊆ V := by
      intro w hw
      by_contra hwV
      have hwW : w ∈ W := (hIco_sub hw).resolve_left hwV
      have hne := hconn V W hVo hWo hIco_sub ⟨z, h0_in, hzV⟩ ⟨w, hw, hwW⟩
      rcases hne with ⟨q, -, hqV, hqW⟩
      exact Set.disjoint_left.mp hdisj hqV hqW
    exact fun t ht ↦ hsubV ⟨t, ht, rfl⟩
  let a : E := γ.extend t₀
  have haL : a ∈ L := ht₀_mem.2
  have hpre_open : IsOpen (γ.extend ⁻¹' Set.range (hpos a)) :=
    (hh a).1.1.isOpen_range.preimage γ.continuous_extend
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.isOpen_iff.mp hpre_open t₀ (show γ.extend t₀ ∈ Set.range (hpos a) from
      ⟨(0, 0), (hh a).2.1⟩)
  let t₁ : ℝ := max (t₀ / 2) (t₀ - δ / 2)
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (half_pos ht₀_pos) (le_max_left _ _)
  have ht₁_lt : t₁ < t₀ := max_lt (half_lt_self ht₀_pos) (by linarith)
  have ht₁_chart : γ.extend t₁ ∈ Set.range (hpos a) := by
    apply hδ_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt)]
    have : t₀ - δ / 2 ≤ t₁ := le_max_right _ _
    linarith
  have hz_to_t₁ : JoinedIn V z (γ.extend t₁) := by
    refine JoinedIn.ofLine
      (f := fun τ : ℝ ↦ γ.extend (τ * t₁))
      (γ.continuous_extend.comp (continuous_id.mul continuous_const)).continuousOn
      ?_ ?_ ?_
    · simp only [zero_mul, γ.extend_zero]
    · simp only [one_mul]
    · rintro _ ⟨τ, hτ, rfl⟩
      exact hIco_in_V (τ * t₁) ⟨mul_nonneg hτ.1 ht₁_pos.le,
        lt_of_le_of_lt (mul_le_of_le_one_left ht₁_pos.le hτ.2) ht₁_lt⟩
  have ht₁_to_base : JoinedIn V (γ.extend t₁) (basePt a) :=
    hjoined_chart a haL (γ.extend t₁) ht₁_chart (basePt a) ⟨_, rfl⟩
      (hIco_in_V t₁ ⟨ht₁_pos.le, ht₁_lt⟩) (hbase_mem a haL)
  have hbase_to_p₀ : JoinedIn V p₀ (basePt a) := by
    have : (⟨a, haL⟩ : ↥L) ∈ P := hP_univ.symm ▸ Set.mem_univ _
    exact this
  exact hbase_to_p₀.trans (ht₁_to_base.symm.trans hz_to_t₁.symm)

/-- Full half-space specification for `unstableHalfNeg` and `unstableHalfPos`. -/
theorem unstableHalfSpaces_spec (y : E) :
    IsOpen (unstableHalfNeg f hpos y) ∧ IsOpen (unstableHalfPos f hpos y) ∧
      IsPathConnected (unstableHalfNeg f hpos y) ∧ IsPathConnected (unstableHalfPos f hpos y) ∧
      Disjoint (unstableHalfNeg f hpos y) (unstableHalfPos f hpos y) ∧
      unstableHalfNeg f hpos y ∪ unstableHalfPos f hpos y = (unstableSet f y)ᶜ ∧
      (∀ a ∈ unstableSet f y, ∀ z ∈ Set.range (hpos a),
        (chartCoordS (hpos a) (hh a).1.1 z < 0 → z ∈ unstableHalfNeg f hpos y) ∧
        (0 < chartCoordS (hpos a) (hh a).1.1 z → z ∈ unstableHalfPos f hpos y)) := by
  obtain ⟨V_neg, V_pos, hneg_o, hpos_o, hdisj, hunion, hchart⟩ :=
    exists_unstableSet_halfSpaces hlam hε hr₀ hcon_s hcon_u hpos hh hinc y
  have hpos_pc : IsPathConnected V_pos :=
    isPathConnected_halfSpace_of_chart_side hlam hε hr₀ hcon_s hcon_u hpos hh hinc
      (sgn := 1) (mul_one 1) hpos_o hneg_o hdisj.symm (Set.union_comm V_neg V_pos ▸ hunion)
      (fun a ha z hz ↦ ⟨fun h ↦ (hchart a ha z hz).2 (by simpa using h),
        fun h ↦ (hchart a ha z hz).1 (by simpa using h)⟩)
  have hneg_pc : IsPathConnected V_neg :=
    isPathConnected_halfSpace_of_chart_side hlam hε hr₀ hcon_s hcon_u hpos hh hinc
      (sgn := -1) (by norm_num) hneg_o hpos_o hdisj hunion
      (fun a ha z hz ↦ ⟨fun h ↦ (hchart a ha z hz).1 (by linarith),
        fun h ↦ (hchart a ha z hz).2 (by linarith)⟩)
  have hp_pos : hpos y (realEquivEuclideanOne 1, 0) ∈ V_pos := by
    apply (hchart y (mem_unstableSet_self f y) _ ⟨_, rfl⟩).2
    rw [chartCoordS_apply, realEquivEuclideanOne_apply]; exact zero_lt_one
  have hp_neg : hpos y (realEquivEuclideanOne (-1), 0) ∈ V_neg := by
    apply (hchart y (mem_unstableSet_self f y) _ ⟨_, rfl⟩).1
    rw [chartCoordS_apply, realEquivEuclideanOne_apply]; norm_num
  have hEq_pos : unstableHalfPos f hpos y = V_pos := by
    ext z; constructor
    · intro hz
      have hj := (mem_unstableHalfPos_iff f hpos y z).mp hz
      have hconn : IsPreconnected (Set.range hj.somePath) :=
        isPreconnected_range hj.somePath.continuous
      have hsub : Set.range hj.somePath ⊆ V_pos ∪ V_neg := by
        rintro _ ⟨t, rfl⟩; rw [Set.union_comm, hunion]; exact hj.somePath_mem t
      by_contra hz_not
      have hz_neg : z ∈ V_neg := (hsub ⟨1, hj.somePath.target⟩).resolve_left hz_not
      obtain ⟨w, -, hw1, hw2⟩ := hconn V_pos V_neg hpos_o hneg_o hsub
        ⟨_, ⟨0, hj.somePath.source⟩, hp_pos⟩ ⟨z, ⟨1, hj.somePath.target⟩, hz_neg⟩
      exact Set.disjoint_left.mp hdisj hw2 hw1
    · intro hz
      exact (mem_unstableHalfPos_iff f hpos y z).mpr
        ((hpos_pc.joinedIn _ hp_pos z hz).mono (fun w hw ↦ by rw [← hunion]; exact Or.inr hw))
  have hEq_neg : unstableHalfNeg f hpos y = V_neg := by
    ext z; constructor
    · intro hz
      have hj := (mem_unstableHalfNeg_iff f hpos y z).mp hz
      have hconn : IsPreconnected (Set.range hj.somePath) :=
        isPreconnected_range hj.somePath.continuous
      have hsub : Set.range hj.somePath ⊆ V_neg ∪ V_pos := by
        rintro _ ⟨t, rfl⟩; rw [hunion]; exact hj.somePath_mem t
      by_contra hz_not
      have hz_pos : z ∈ V_pos := (hsub ⟨1, hj.somePath.target⟩).resolve_left hz_not
      obtain ⟨w, -, hw1, hw2⟩ := hconn V_neg V_pos hneg_o hpos_o hsub
        ⟨_, ⟨0, hj.somePath.source⟩, hp_neg⟩ ⟨z, ⟨1, hj.somePath.target⟩, hz_pos⟩
      exact Set.disjoint_left.mp hdisj hw1 hw2
    · intro hz
      exact (mem_unstableHalfNeg_iff f hpos y z).mpr
        ((hneg_pc.joinedIn _ hp_neg z hz).mono (fun w hw ↦ by rw [← hunion]; exact Or.inl hw))
  rw [hEq_neg, hEq_pos]
  exact ⟨hneg_o, hpos_o, hneg_pc, hpos_pc, hdisj, hunion, hchart⟩

/-- Half-spaces depend only on the unstable leaf `W^u(f, y)`, not on its representative `y`. -/
theorem unstableHalfSpaces_eq_of_mem_unstableSet {y y' : E} (hy' : y' ∈ unstableSet f y) :
    unstableHalfNeg f hpos y' = unstableHalfNeg f hpos y ∧
      unstableHalfPos f hpos y' = unstableHalfPos f hpos y := by
  have hLeaf : unstableSet f y' = unstableSet f y :=
    Set.ext fun z ↦ ⟨fun h ↦ mem_unstableSet_trans hy' h,
      fun h ↦ mem_unstableSet_trans (mem_unstableSet_comm.mp hy') h⟩
  have hspec := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc y
  have hpos_pt : hpos y' (realEquivEuclideanOne 1, 0) ∈ unstableHalfPos f hpos y := by
    apply (hspec.2.2.2.2.2.2 y' hy' _ ⟨_, rfl⟩).2
    rw [chartCoordS_apply, realEquivEuclideanOne_apply]; exact zero_lt_one
  have hneg_pt : hpos y' (realEquivEuclideanOne (-1), 0) ∈ unstableHalfNeg f hpos y := by
    apply (hspec.2.2.2.2.2.2 y' hy' _ ⟨_, rfl⟩).1
    rw [chartCoordS_apply, realEquivEuclideanOne_apply]; norm_num
  have hj_pos := (mem_unstableHalfPos_iff f hpos y _).mp hpos_pt
  have hj_neg := (mem_unstableHalfNeg_iff f hpos y _).mp hneg_pt
  constructor
  · ext z
    simp only [mem_unstableHalfNeg_iff, hLeaf]
    exact ⟨fun h ↦ hj_neg.trans h, fun h ↦ hj_neg.symm.trans h⟩
  · ext z
    simp only [mem_unstableHalfPos_iff, hLeaf]
    exact ⟨fun h ↦ hj_pos.trans h, fun h ↦ hj_pos.symm.trans h⟩

omit [LocallyPathConnectedSpace E] in
/-- Both half-spaces `unstableHalfNeg f hpos y` and `unstableHalfPos f hpos y` are `W^u`-saturated.
-/
theorem unstableHalfSpaces_saturated {y z z' : E} (hz' : z' ∈ unstableSet f z) :
    (z ∈ unstableHalfNeg f hpos y → z' ∈ unstableHalfNeg f hpos y) ∧
      (z ∈ unstableHalfPos f hpos y → z' ∈ unstableHalfPos f hpos y) := by
  have hpc_z : IsPathConnected (unstableSet f z) := by
    obtain ⟨e_u⟩ := exists_unstableSet_homeomorph_euclideanSpace
      hlam hε hr₀ hcon_s hcon_u hpos hh hinc z
    have hpc : PathConnectedSpace ↥(unstableSet f z) :=
      e_u.symm.surjective.pathConnectedSpace e_u.symm.continuous
    exact isPathConnected_iff_pathConnectedSpace.mpr hpc
  have hjoin_disj : z ∉ unstableSet f y → JoinedIn (unstableSet f y)ᶜ z z' := by
    intro hzn
    have hsub : unstableSet f z ⊆ (unstableSet f y)ᶜ := fun w hw hw' ↦
      hzn (mem_unstableSet_trans hw' (mem_unstableSet_comm.mp hw))
    exact (hpc_z.joinedIn z (mem_unstableSet_self f z) z' hz').mono hsub
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · have hj := (mem_unstableHalfNeg_iff f hpos y z).mp hz
    exact (mem_unstableHalfNeg_iff f hpos y z').mpr (hj.trans (hjoin_disj hj.target_mem))
  · have hj := (mem_unstableHalfPos_iff f hpos y z).mp hz
    exact (mem_unstableHalfPos_iff f hpos y z').mpr (hj.trans (hjoin_disj hj.target_mem))

/-- Nesting of half-spaces under `LeafLt`: if `LeafLt f hpos a b`, then
`unstableHalfPos f hpos b ⊆ unstableHalfPos f hpos a` and
`unstableHalfNeg f hpos a ⊆ unstableHalfNeg f hpos b`. -/
theorem unstableHalfSpaces_subset_of_leafLt {a b : E} (hab : LeafLt f hpos a b) :
    unstableHalfPos f hpos b ⊆ unstableHalfPos f hpos a ∧
      unstableHalfNeg f hpos a ⊆ unstableHalfNeg f hpos b := by
  have hspec_a := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc a
  have hspec_b := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc b
  constructor
  · have hdisj_a : unstableHalfPos f hpos b ⊆ (unstableSet f a)ᶜ := by
      intro w hw hwa
      have hwb : w ∈ unstableHalfNeg f hpos b :=
        (unstableHalfSpaces_saturated hlam hε hr₀ hcon_s hcon_u hpos hh hinc hwa).1 hab.2
      exact Set.disjoint_left.mp hspec_b.2.2.2.2.1 hwb hw
    have hopen : IsOpen (hpos b ⁻¹' unstableHalfPos f hpos a) :=
      hspec_a.2.1.preimage (hh b).1.1.continuous
    have h0 : ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin u))) ∈
        hpos b ⁻¹' unstableHalfPos f hpos a := by
      change hpos b (0, 0) ∈ unstableHalfPos f hpos a; rw [(hh b).2.1]; exact hab.1
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen _ h0
    let w₀ : E := hpos b (realEquivEuclideanOne (δ / 2), 0)
    have hw₀_a : w₀ ∈ unstableHalfPos f hpos a := by
      apply hδ_sub
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ (by simpa using hδ_pos)
      rw [dist_zero_right, norm_realEquivEuclideanOne, abs_of_pos (half_pos hδ_pos)]; linarith
    have hw₀_b : w₀ ∈ unstableHalfPos f hpos b := by
      apply (hspec_b.2.2.2.2.2.2 b (mem_unstableSet_self f b) w₀ ⟨_, rfl⟩).2
      rw [chartCoordS_apply, realEquivEuclideanOne_apply]; exact half_pos hδ_pos
    intro z hz
    exact (mem_unstableHalfPos_iff f hpos a z).mpr
      (((mem_unstableHalfPos_iff f hpos a w₀).mp hw₀_a).trans
        ((hspec_b.2.2.2.1.joinedIn w₀ hw₀_b z hz).mono hdisj_a))
  · have hdisj_b : unstableHalfNeg f hpos a ⊆ (unstableSet f b)ᶜ := by
      intro w hw hwb
      have hwa : w ∈ unstableHalfPos f hpos a :=
        (unstableHalfSpaces_saturated hlam hε hr₀ hcon_s hcon_u hpos hh hinc hwb).2 hab.1
      exact Set.disjoint_left.mp hspec_a.2.2.2.2.1 hw hwa
    have hopen : IsOpen (hpos a ⁻¹' unstableHalfNeg f hpos b) :=
      hspec_b.1.preimage (hh a).1.1.continuous
    have h0 : ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin u))) ∈
        hpos a ⁻¹' unstableHalfNeg f hpos b := by
      change hpos a (0, 0) ∈ unstableHalfNeg f hpos b; rw [(hh a).2.1]; exact hab.2
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen _ h0
    let w₀ : E := hpos a (realEquivEuclideanOne (-(δ / 2)), 0)
    have hw₀_b : w₀ ∈ unstableHalfNeg f hpos b := by
      apply hδ_sub
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ (by simpa using hδ_pos)
      rw [dist_zero_right, norm_realEquivEuclideanOne, abs_neg, abs_of_pos (half_pos hδ_pos)]
      linarith
    have hw₀_a : w₀ ∈ unstableHalfNeg f hpos a := by
      apply (hspec_a.2.2.2.2.2.2 a (mem_unstableSet_self f a) w₀ ⟨_, rfl⟩).1
      rw [chartCoordS_apply, realEquivEuclideanOne_apply]; linarith
    intro z hz
    exact (mem_unstableHalfNeg_iff f hpos b z).mpr
      (((mem_unstableHalfNeg_iff f hpos b w₀).mp hw₀_b).trans
        ((hspec_a.2.2.1.joinedIn w₀ hw₀_a z hz).mono hdisj_b))

/-- `LeafLt` is transitive. -/
theorem leafLt_trans {a b c : E} (hab : LeafLt f hpos a b) (hbc : LeafLt f hpos b c) :
    LeafLt f hpos a c :=
  ⟨(unstableHalfSpaces_subset_of_leafLt hlam hε hr₀ hcon_s hcon_u hpos hh hinc hab).1 hbc.1,
    (unstableHalfSpaces_subset_of_leafLt hlam hε hr₀ hcon_s hcon_u hpos hh hinc hbc).2 hab.2⟩

/-- `LeafLt` is asymmetric. -/
theorem leafLt_asymm {a b : E} (hab : LeafLt f hpos a b) : ¬ LeafLt f hpos b a := fun hba ↦
  leafLt_irrefl f hpos a (leafLt_trans hlam hε hr₀ hcon_s hcon_u hpos hh hinc hab hba)

/-- `LeafLt` is invariant under replacing either argument by another point on the same unstable
leaf. -/
theorem leafLt_of_mem_unstableSet {a a' b b' : E}
    (ha : a' ∈ unstableSet f a) (hb : b' ∈ unstableSet f b)
    (hab : LeafLt f hpos a b) : LeafLt f hpos a' b' := by
  have h1 := unstableHalfSpaces_eq_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc ha
  have h2 := unstableHalfSpaces_eq_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc hb
  refine ⟨?_, ?_⟩
  · rw [h1.2]
    exact (unstableHalfSpaces_saturated hlam hε hr₀ hcon_s hcon_u hpos hh hinc hb).2 hab.1
  · rw [h2.1]
    exact (unstableHalfSpaces_saturated hlam hε hr₀ hcon_s hcon_u hpos hh hinc ha).1 hab.2

/-- Local comparability inside a positively oriented chart: comparing `s`-coordinates on a chart
gives `LeafLt`. -/
theorem leafLt_of_chartCoordS_lt {c a b : E}
    (ha : a ∈ Set.range (hpos c)) (hb : b ∈ Set.range (hpos c))
    (hlt : chartCoordS (hpos c) (hh c).1.1 a < chartCoordS (hpos c) (hh c).1.1 b) :
    LeafLt f hpos a b := by
  let s₁ := chartCoordS (hpos c) (hh c).1.1 a
  let s₂ := chartCoordS (hpos c) (hh c).1.1 b
  let u₀ := chartCoordU (hpos c) (hh c).1.1 b
  let a' : E := hpos c (realEquivEuclideanOne s₁, u₀)
  have ha'_u : a' ∈ unstableSet f a := by
    have hloc : a' ∈ localUnstableSet f ε a := by
      rw [mem_localUnstableSet_iff_chartCoordS_eq (hh c).1 ha ⟨_, rfl⟩,
        chartCoordS_apply, realEquivEuclideanOne_apply]
    exact localUnstableSet_subset_unstableSet_of_exp hlam hcon_u a hloc
  have hb_eq : hpos c (realEquivEuclideanOne s₂, u₀) = b := chart_apply_coords (hh c).1.1 hb
  let γ : ℝ → E := fun t ↦ hpos c (realEquivEuclideanOne t, u₀)
  have hγ_cont : Continuous γ :=
    (hh c).1.1.continuous.comp (realEquivEuclideanOne.continuous.prodMk continuous_const)
  have hγ_s : ∀ t₁ t₂ : ℝ, γ t₂ ∈ stableSet f (γ t₁) := fun t₁ t₂ ↦ by
    have h1 : γ t₂ ∈ hpos c '' (Set.univ ×ˢ {u₀}) :=
      ⟨(realEquivEuclideanOne t₂, u₀), ⟨Set.mem_univ _, rfl⟩, rfl⟩
    rw [((hh c).1.2 (realEquivEuclideanOne t₁) u₀).1] at h1
    exact localStableSet_subset_stableSet_of_exp hlam hcon_s (γ t₁) h1.1
  have hγ_inj : Function.Injective γ := fun t₁ t₂ heq ↦ by
    have := (hh c).1.1.injective heq
    exact realEquivEuclideanOne.injective (Prod.ext_iff.mp this).1
  have hγ_not_u : ∀ t₁ t₂ : ℝ, t₁ ≠ t₂ → γ t₂ ∉ unstableSet f (γ t₁) := by
    intro t₁ t₂ hne hu
    have hsub := subsingleton_stableSet_inter_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
      (γ t₁) (γ t₁)
    have heq :=
      hsub ⟨hγ_s t₁ t₂, hu⟩ ⟨mem_stableSet_self f _, mem_unstableSet_self f _⟩
    exact hne (hγ_inj heq).symm
  -- Step 1: `b ∈ unstableHalfPos f hpos a'`.
  have hb_pos : b ∈ unstableHalfPos f hpos a' := by
    have hspec := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc a'
    have hopen : IsOpen (γ ⁻¹' Set.range (hpos a')) :=
      (hh a').1.1.isOpen_range.preimage hγ_cont
    have hs₁_mem : γ s₁ ∈ Set.range (hpos a') := ⟨(0, 0), (hh a').2.1⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen s₁ hs₁_mem
    let t₁ : ℝ := min s₂ (s₁ + δ / 2)
    have ht₁_gt : s₁ < t₁ := lt_min hlt (by linarith)
    have ht₁_le : t₁ ≤ s₂ := min_le_left _ _
    have hseg_in : ∀ t ∈ Set.Icc s₁ t₁, γ t ∈ Set.range (hpos a') := fun t ht ↦ by
      apply hδ_sub
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have : t₁ ≤ s₁ + δ / 2 := min_le_right _ _
      linarith [ht.2]
    have hlt_a' := hinc c a' (hh c).1 (hh a').1 u₀ ht₁_gt hseg_in
    have ha'0 : chartCoordS (hpos a') (hh a').1.1 (γ s₁) = 0 := by
      calc chartCoordS (hpos a') (hh a').1.1 (γ s₁)
          = chartCoordS (hpos a') (hh a').1.1 (hpos a' (0, 0)) := congrArg _ (hh a').2.1.symm
        _ = 0 := by rw [chartCoordS_apply]; rfl
    rw [ha'0] at hlt_a'
    have ht₁_pos : γ t₁ ∈ unstableHalfPos f hpos a' :=
      (hspec.2.2.2.2.2.2 a' (mem_unstableSet_self f a') (γ t₁)
        (hseg_in t₁ ⟨ht₁_gt.le, le_rfl⟩)).2 hlt_a'
    have hjoin : JoinedIn (unstableSet f a')ᶜ (γ t₁) b := by
      refine JoinedIn.ofLine (f := fun τ : ℝ ↦ γ (t₁ + τ * (s₂ - t₁)))
        (hγ_cont.comp (continuous_const.add (continuous_id.mul continuous_const))).continuousOn
        (by simp) (by simp [γ, hb_eq]) ?_
      rintro _ ⟨τ, hτ, rfl⟩
      have hgt : s₁ < t₁ + τ * (s₂ - t₁) := by
        have : 0 ≤ τ * (s₂ - t₁) := mul_nonneg hτ.1 (sub_nonneg.mpr ht₁_le)
        linarith
      exact hγ_not_u s₁ _ hgt.ne
    exact (mem_unstableHalfPos_iff f hpos a' b).mpr
      (((mem_unstableHalfPos_iff f hpos a' (γ t₁)).mp ht₁_pos).trans hjoin)
  -- Step 2: `a' ∈ unstableHalfNeg f hpos b`.
  have ha'_neg : a' ∈ unstableHalfNeg f hpos b := by
    have hspec := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc b
    have hopen : IsOpen (γ ⁻¹' Set.range (hpos b)) :=
      (hh b).1.1.isOpen_range.preimage hγ_cont
    have hs₂_mem : γ s₂ ∈ Set.range (hpos b) := by
      rw [show γ s₂ = b from hb_eq]; exact ⟨(0, 0), (hh b).2.1⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen s₂ hs₂_mem
    let t₂ : ℝ := max s₁ (s₂ - δ / 2)
    have ht₂_lt : t₂ < s₂ := max_lt hlt (by linarith)
    have ht₂_ge : s₁ ≤ t₂ := le_max_left _ _
    have hseg_in : ∀ t ∈ Set.Icc t₂ s₂, γ t ∈ Set.range (hpos b) := fun t ht ↦ by
      apply hδ_sub
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      have : s₂ - δ / 2 ≤ t₂ := le_max_right _ _
      linarith [ht.1]
    have hlt_b := hinc c b (hh c).1 (hh b).1 u₀ ht₂_lt hseg_in
    have hb0 : chartCoordS (hpos b) (hh b).1.1 (γ s₂) = 0 := by
      calc chartCoordS (hpos b) (hh b).1.1 (γ s₂)
          = chartCoordS (hpos b) (hh b).1.1 (hpos b (0, 0)) :=
            congrArg (chartCoordS (hpos b) (hh b).1.1) (hb_eq.trans (hh b).2.1.symm)
        _ = 0 := by rw [chartCoordS_apply]; rfl
    rw [hb0] at hlt_b
    have ht₂_neg : γ t₂ ∈ unstableHalfNeg f hpos b :=
      (hspec.2.2.2.2.2.2 b (mem_unstableSet_self f b) (γ t₂)
        (hseg_in t₂ ⟨le_rfl, ht₂_lt.le⟩)).1 hlt_b
    have hjoin : JoinedIn (unstableSet f b)ᶜ (γ t₂) a' := by
      refine JoinedIn.ofLine (f := fun τ : ℝ ↦ γ (t₂ - τ * (t₂ - s₁)))
        (hγ_cont.comp (continuous_const.sub (continuous_id.mul continuous_const))).continuousOn
        (by simp) (by simp [a', γ]) ?_
      rintro _ ⟨τ, hτ, rfl⟩
      have hlt' : t₂ - τ * (t₂ - s₁) < s₂ := by
        have : 0 ≤ τ * (t₂ - s₁) := mul_nonneg hτ.1 (sub_nonneg.mpr ht₂_ge)
        linarith
      intro hu
      exact hγ_not_u s₂ _ hlt'.ne' (by rwa [show γ s₂ = b from hb_eq])
    exact (mem_unstableHalfNeg_iff f hpos b a').mpr
      (((mem_unstableHalfNeg_iff f hpos b (γ t₂)).mp ht₂_neg).trans hjoin)
  exact leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
    (mem_unstableSet_comm.mp ha'_u) (mem_unstableSet_self f b) ⟨hb_pos, ha'_neg⟩

/-- **Uniform metric separation**: any two points at distance `< r₀` lie on comparable unstable
leaves (equivalently, incomparable unstable leaves are separated by distance at least `r₀`). -/
theorem mem_unstableSet_or_leafLt_of_dist_lt {a b : E} (hdist : dist a b < r₀) :
    b ∈ unstableSet f a ∨ LeafLt f hpos a b ∨ LeafLt f hpos b a := by
  have ha_in : a ∈ Set.range (hpos a) := ⟨(0, 0), (hh a).2.1⟩
  have hb_in : b ∈ Set.range (hpos a) := (hh a).2.2.1 (by rwa [Metric.mem_ball, dist_comm])
  rcases lt_trichotomy (chartCoordS (hpos a) (hh a).1.1 a)
      (chartCoordS (hpos a) (hh a).1.1 b) with hlt | heq | hgt
  · exact Or.inr (Or.inl (leafLt_of_chartCoordS_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc
      ha_in hb_in hlt))
  · left
    have hloc : b ∈ localUnstableSet f ε a :=
      (mem_localUnstableSet_iff_chartCoordS_eq (hh a).1 ha_in hb_in).mpr heq
    exact localUnstableSet_subset_unstableSet_of_exp hlam hcon_u a hloc
  · exact Or.inr (Or.inr (leafLt_of_chartCoordS_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc
      hb_in ha_in hgt))

/-- Every positively oriented stable leaf homeomorphism `e_s : ℝ ≃ₜ ↥(W^s(f, x))` is
strictly increasing for `LeafLt`. -/
theorem leafLt_of_positively_oriented_stableSet_homeomorph {x : E}
    (e_s : ℝ ≃ₜ ↥(stableSet f x))
    (hpos_es : ∀ (a : E) (t₁ t₂ : ℝ), t₁ < t₂ →
      (∀ t ∈ Set.Icc t₁ t₂, (e_s t : E) ∈ Set.range (hpos a)) →
      chartCoordS (hpos a) (hh a).1.1 (e_s t₁ : E) <
        chartCoordS (hpos a) (hh a).1.1 (e_s t₂ : E))
    {t₁ t₂ : ℝ} (hlt : t₁ < t₂) :
    LeafLt f hpos (e_s t₁ : E) (e_s t₂ : E) := by
  let γ : ℝ → E := fun t ↦ (e_s t : E)
  have hγ_cont : Continuous γ := continuous_subtype_val.comp e_s.continuous
  have hγ_not_u : ∀ s₁ s₂ : ℝ, s₁ ≠ s₂ → γ s₂ ∉ unstableSet f (γ s₁) := by
    intro s₁ s₂ hne hu
    have hsub := subsingleton_stableSet_inter_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
      x (γ s₁)
    have heq := hsub ⟨(e_s s₂).2, hu⟩ ⟨(e_s s₁).2, mem_unstableSet_self f _⟩
    exact hne (e_s.injective (Subtype.ext heq)).symm
  constructor
  · have hspec := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc (γ t₁)
    have hopen : IsOpen (γ ⁻¹' Set.range (hpos (γ t₁))) :=
      (hh (γ t₁)).1.1.isOpen_range.preimage hγ_cont
    obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
      Metric.isOpen_iff.mp hopen t₁
        (show γ t₁ ∈ Set.range (hpos (γ t₁)) from ⟨(0, 0), (hh (γ t₁)).2.1⟩)
    let s : ℝ := min t₂ (t₁ + δ / 2)
    have hs_gt : t₁ < s := lt_min hlt (by linarith)
    have hs_le : s ≤ t₂ := min_le_left _ _
    have hseg : ∀ t ∈ Set.Icc t₁ s, γ t ∈ Set.range (hpos (γ t₁)) := fun t ht ↦ by
      apply hδ_sub
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have : s ≤ t₁ + δ / 2 := min_le_right _ _
      linarith [ht.2]
    have hlt_s := hpos_es (γ t₁) t₁ s hs_gt hseg
    have h0 : chartCoordS (hpos (γ t₁)) (hh (γ t₁)).1.1 (γ t₁) = 0 := by
      calc chartCoordS (hpos (γ t₁)) (hh (γ t₁)).1.1 (γ t₁)
          = chartCoordS (hpos (γ t₁)) (hh (γ t₁)).1.1 (hpos (γ t₁) (0, 0)) :=
            congrArg _ (hh (γ t₁)).2.1.symm
        _ = 0 := by rw [chartCoordS_apply]; rfl
    rw [h0] at hlt_s
    have hs_pos : γ s ∈ unstableHalfPos f hpos (γ t₁) :=
      (hspec.2.2.2.2.2.2 (γ t₁) (mem_unstableSet_self f _) (γ s)
        (hseg s ⟨hs_gt.le, le_rfl⟩)).2 hlt_s
    refine (mem_unstableHalfPos_iff f hpos (γ t₁) (γ t₂)).mpr
      (((mem_unstableHalfPos_iff f hpos (γ t₁) (γ s)).mp hs_pos).trans
        (JoinedIn.ofLine (f := fun τ : ℝ ↦ γ (s + τ * (t₂ - s)))
          (hγ_cont.comp (continuous_const.add (continuous_id.mul continuous_const))).continuousOn
          (by simp) (by simp) ?_))
    rintro _ ⟨τ, hτ, rfl⟩
    have hgt : t₁ < s + τ * (t₂ - s) := by
      have : 0 ≤ τ * (t₂ - s) := mul_nonneg hτ.1 (sub_nonneg.mpr hs_le); linarith
    exact hγ_not_u t₁ _ hgt.ne
  · have hspec := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc (γ t₂)
    have hopen : IsOpen (γ ⁻¹' Set.range (hpos (γ t₂))) :=
      (hh (γ t₂)).1.1.isOpen_range.preimage hγ_cont
    obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
      Metric.isOpen_iff.mp hopen t₂
        (show γ t₂ ∈ Set.range (hpos (γ t₂)) from ⟨(0, 0), (hh (γ t₂)).2.1⟩)
    let s : ℝ := max t₁ (t₂ - δ / 2)
    have hs_lt : s < t₂ := max_lt hlt (by linarith)
    have hs_ge : t₁ ≤ s := le_max_left _ _
    have hseg : ∀ t ∈ Set.Icc s t₂, γ t ∈ Set.range (hpos (γ t₂)) := fun t ht ↦ by
      apply hδ_sub
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      have : t₂ - δ / 2 ≤ s := le_max_right _ _
      linarith [ht.1]
    have hlt_s := hpos_es (γ t₂) s t₂ hs_lt hseg
    have h0 : chartCoordS (hpos (γ t₂)) (hh (γ t₂)).1.1 (γ t₂) = 0 := by
      calc chartCoordS (hpos (γ t₂)) (hh (γ t₂)).1.1 (γ t₂)
          = chartCoordS (hpos (γ t₂)) (hh (γ t₂)).1.1 (hpos (γ t₂) (0, 0)) :=
            congrArg _ (hh (γ t₂)).2.1.symm
        _ = 0 := by rw [chartCoordS_apply]; rfl
    rw [h0] at hlt_s
    have hs_neg : γ s ∈ unstableHalfNeg f hpos (γ t₂) :=
      (hspec.2.2.2.2.2.2 (γ t₂) (mem_unstableSet_self f _) (γ s)
        (hseg s ⟨le_rfl, hs_lt.le⟩)).1 hlt_s
    refine (mem_unstableHalfNeg_iff f hpos (γ t₂) (γ t₁)).mpr
      (((mem_unstableHalfNeg_iff f hpos (γ t₂) (γ s)).mp hs_neg).trans
        (JoinedIn.ofLine (f := fun τ : ℝ ↦ γ (s - τ * (s - t₁)))
          (hγ_cont.comp (continuous_const.sub (continuous_id.mul continuous_const))).continuousOn
          (by simp) (by simp) ?_))
    rintro _ ⟨τ, hτ, rfl⟩
    have hlt' : s - τ * (s - t₁) < t₂ := by
      have : 0 ≤ τ * (s - t₁) := mul_nonneg hτ.1 (sub_nonneg.mpr hs_ge); linarith
    exact hγ_not_u t₂ _ hlt'.ne'

/-- **Hausdorff leaf space implies trichotomy of `LeafLt`**: if the unstable-leaf equivalence
relation `{(x, y) | y ∈ W^u(f, x)}` is sequentially closed in `E × E`, then
`b ∈ unstableHalfPos f hpos a ↔ LeafLt f hpos a b`, so every pair of leaves is comparable. -/
theorem leafLt_iff_mem_unstableHalfPos_of_t2
    (ht2 : ∀ (x₁ x₂ : E) (y z : ℕ → E),
      Tendsto y atTop (nhds x₁) → Tendsto z atTop (nhds x₂) →
      (∀ k : ℕ, z k ∈ unstableSet f (y k)) → x₂ ∈ unstableSet f x₁)
    (a b : E) :
    LeafLt f hpos a b ↔ b ∈ unstableHalfPos f hpos a := by
  refine ⟨fun h ↦ h.1, fun hb_pos ↦ ?_⟩
  let A : Set E := {z ∈ unstableHalfPos f hpos a | a ∈ unstableHalfNeg f hpos z}
  let B : Set E := {z ∈ unstableHalfPos f hpos a | a ∈ unstableHalfPos f hpos z}
  have hspec_a := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc a
  have hAB_union : unstableHalfPos f hpos a ⊆ A ∪ B := by
    intro z hz
    have hspec_z := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc z
    have ha_not : a ∈ (unstableSet f z)ᶜ := fun ha ↦
      ((mem_unstableHalfPos_iff f hpos a z).mp hz).target_mem (mem_unstableSet_comm.mp ha)
    rw [← hspec_z.2.2.2.2.2.1] at ha_not
    rcases ha_not with hneg | hpos_z
    · exact Or.inl ⟨hz, hneg⟩
    · exact Or.inr ⟨hz, hpos_z⟩
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    rintro z ⟨hz_pos, ha_neg⟩
    by_contra hnot
    push Not at hnot
    have hex : ∀ n : ℕ, ∃ w ∈ Metric.ball z (min (r₀ / 2) (1 / ((n : ℝ) + 1))),
        w ∉ A := fun n ↦ by
      have hrad : 0 < min (r₀ / 2) (1 / ((n : ℝ) + 1)) :=
        lt_min (half_pos hr₀) (by positivity)
      obtain ⟨w, hw1, hw2⟩ := Set.not_subset.mp (hnot _ hrad)
      exact ⟨w, hw1, hw2⟩
    choose zn hzn_ball hzn_notA using hex
    have hzn_tend : Tendsto zn atTop (nhds z) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun n hn ↦ lt_of_lt_of_le (hzn_ball n) ?_⟩
      exact (min_le_right _ _).trans
        (le_trans (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hn 1)) hN.le)
    have hspec_z := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc z
    let p₀ : E := hpos z (realEquivEuclideanOne (-1), 0)
    have hp₀_neg : p₀ ∈ unstableHalfNeg f hpos z := by
      apply (hspec_z.2.2.2.2.2.2 z (mem_unstableSet_self f z) p₀ ⟨_, rfl⟩).1
      rw [chartCoordS_apply, realEquivEuclideanOne_apply]; norm_num
    have hjoin := hspec_z.2.2.1.joinedIn a ha_neg p₀ hp₀_neg
    let γ := hjoin.somePath
    have hev_a : ∀ᶠ n in atTop, zn n ∈ unstableHalfPos f hpos a :=
      hzn_tend.eventually (hspec_a.2.1.mem_nhds hz_pos)
    have hcont_s : ContinuousAt (chartCoordS (hpos z) (hh z).1.1) z :=
      (continuousOn_chartCoordS (hh z).1.1).continuousAt
        ((hh z).1.1.isOpen_range.mem_nhds ⟨(0, 0), (hh z).2.1⟩)
    have hz0 : chartCoordS (hpos z) (hh z).1.1 z = 0 := by
      calc chartCoordS (hpos z) (hh z).1.1 z
          = chartCoordS (hpos z) (hh z).1.1 (hpos z (0, 0)) := congrArg _ (hh z).2.1.symm
        _ = 0 := by rw [chartCoordS_apply]; rfl
    have hev_s : ∀ᶠ n in atTop, (-1 : ℝ) < chartCoordS (hpos z) (hh z).1.1 (zn n) :=
      (hcont_s.tendsto.comp hzn_tend).eventually (by rw [hz0]; exact Ioi_mem_nhds (by norm_num))
    obtain ⟨N, hN⟩ := (hev_a.and hev_s).exists_forall_of_atTop
    have hhit : ∀ k : ℕ, ∃ t : unitInterval,
        γ t ∈ unstableSet f (zn (k + N)) := fun k ↦ by
      let n := k + N
      have hn_a : zn n ∈ unstableHalfPos f hpos a := (hN n (Nat.le_add_left N k)).1
      have hn_s : (-1 : ℝ) < chartCoordS (hpos z) (hh z).1.1 (zn n) :=
        (hN n (Nat.le_add_left N k)).2
      have hn_B : a ∈ unstableHalfPos f hpos (zn n) := by
        rcases hAB_union hn_a with h | h
        · exact (hzn_notA n h).elim
        · exact h.2
      have hn_in_z : zn n ∈ Set.range (hpos z) :=
        (hh z).2.2.1 (lt_of_lt_of_le (hzn_ball n) ((min_le_left _ _).trans (half_lt_self hr₀).le))
      have hp₀_lt : LeafLt f hpos p₀ (zn n) := by
        apply leafLt_of_chartCoordS_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          ⟨_, rfl⟩ hn_in_z
        rwa [chartCoordS_apply, realEquivEuclideanOne_apply]
      have hspec_n := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc (zn n)
      by_contra hno
      push Not at hno
      have hsub : Set.range γ ⊆
          unstableHalfPos f hpos (zn n) ∪ unstableHalfNeg f hpos (zn n) := by
        rintro _ ⟨t, rfl⟩; rw [Set.union_comm, hspec_n.2.2.2.2.2.1]; exact hno t
      have hconn : IsPreconnected (Set.range γ) := isPreconnected_range γ.continuous
      obtain ⟨w, -, hw1, hw2⟩ := hconn _ _ hspec_n.2.1 hspec_n.1 hsub
        ⟨a, ⟨0, γ.source⟩, hn_B⟩ ⟨p₀, ⟨1, γ.target⟩, hp₀_lt.2⟩
      exact Set.disjoint_left.mp hspec_n.2.2.2.2.1 hw2 hw1
    choose tk htk using hhit
    obtain ⟨t₀, -, φ, hφ_mono, hφ_tend⟩ :=
      isCompact_univ.tendsto_subseq (fun k ↦ Set.mem_univ (tk k))
    have hγ_tend : Tendsto (fun k ↦ γ (tk (φ k))) atTop (nhds (γ t₀)) :=
      γ.continuous.continuousAt.tendsto.comp hφ_tend
    have hzn_sub : Tendsto (fun k ↦ zn (φ k + N)) atTop (nhds z) :=
      hzn_tend.comp ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop)
    have hmem_z : γ t₀ ∈ unstableSet f z :=
      ht2 z (γ t₀) (fun k ↦ zn (φ k + N)) (fun k ↦ γ (tk (φ k)))
        hzn_sub hγ_tend (fun k ↦ htk (φ k))
    exact ((mem_unstableHalfNeg_iff f hpos z (γ t₀)).mp
      (hjoin.somePath_mem t₀)).target_mem hmem_z
  have hB_open : IsOpen B := by
    rw [Metric.isOpen_iff]
    rintro z ⟨hz_pos, ha_pos⟩
    by_contra hnot
    push Not at hnot
    have hex : ∀ n : ℕ, ∃ w ∈ Metric.ball z (min (r₀ / 2) (1 / ((n : ℝ) + 1))),
        w ∉ B := fun n ↦ by
      have hrad : 0 < min (r₀ / 2) (1 / ((n : ℝ) + 1)) :=
        lt_min (half_pos hr₀) (by positivity)
      obtain ⟨w, hw1, hw2⟩ := Set.not_subset.mp (hnot _ hrad)
      exact ⟨w, hw1, hw2⟩
    choose zn hzn_ball hzn_notB using hex
    have hzn_tend : Tendsto zn atTop (nhds z) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun n hn ↦ lt_of_lt_of_le (hzn_ball n) ?_⟩
      exact (min_le_right _ _).trans
        (le_trans (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hn 1)) hN.le)
    have hspec_z := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc z
    let q₀ : E := hpos z (realEquivEuclideanOne 1, 0)
    have hq₀_pos : q₀ ∈ unstableHalfPos f hpos z := by
      apply (hspec_z.2.2.2.2.2.2 z (mem_unstableSet_self f z) q₀ ⟨_, rfl⟩).2
      rw [chartCoordS_apply, realEquivEuclideanOne_apply]; exact zero_lt_one
    have hjoin := hspec_z.2.2.2.1.joinedIn a ha_pos q₀ hq₀_pos
    let γ := hjoin.somePath
    have hev_a : ∀ᶠ n in atTop, zn n ∈ unstableHalfPos f hpos a :=
      hzn_tend.eventually (hspec_a.2.1.mem_nhds hz_pos)
    have hcont_s : ContinuousAt (chartCoordS (hpos z) (hh z).1.1) z :=
      (continuousOn_chartCoordS (hh z).1.1).continuousAt
        ((hh z).1.1.isOpen_range.mem_nhds ⟨(0, 0), (hh z).2.1⟩)
    have hz0 : chartCoordS (hpos z) (hh z).1.1 z = 0 := by
      calc chartCoordS (hpos z) (hh z).1.1 z
          = chartCoordS (hpos z) (hh z).1.1 (hpos z (0, 0)) := congrArg _ (hh z).2.1.symm
        _ = 0 := by rw [chartCoordS_apply]; rfl
    have hev_s : ∀ᶠ n in atTop, chartCoordS (hpos z) (hh z).1.1 (zn n) < (1 : ℝ) :=
      (hcont_s.tendsto.comp hzn_tend).eventually (by rw [hz0]; exact Iio_mem_nhds zero_lt_one)
    obtain ⟨N, hN⟩ := (hev_a.and hev_s).exists_forall_of_atTop
    have hhit : ∀ k : ℕ, ∃ t : unitInterval,
        γ t ∈ unstableSet f (zn (k + N)) := fun k ↦ by
      let n := k + N
      have hn_a : zn n ∈ unstableHalfPos f hpos a := (hN n (Nat.le_add_left N k)).1
      have hn_s : chartCoordS (hpos z) (hh z).1.1 (zn n) < (1 : ℝ) :=
        (hN n (Nat.le_add_left N k)).2
      have hn_A : a ∈ unstableHalfNeg f hpos (zn n) := by
        rcases hAB_union hn_a with h | h
        · exact h.2
        · exact (hzn_notB n h).elim
      have hn_in_z : zn n ∈ Set.range (hpos z) :=
        (hh z).2.2.1 (lt_of_lt_of_le (hzn_ball n) ((min_le_left _ _).trans (half_lt_self hr₀).le))
      have hq₀_gt : LeafLt f hpos (zn n) q₀ := by
        apply leafLt_of_chartCoordS_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          hn_in_z ⟨_, rfl⟩
        rwa [chartCoordS_apply, realEquivEuclideanOne_apply]
      have hspec_n := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc (zn n)
      by_contra hno
      push Not at hno
      have hsub : Set.range γ ⊆
          unstableHalfNeg f hpos (zn n) ∪ unstableHalfPos f hpos (zn n) := by
        rintro _ ⟨t, rfl⟩; rw [hspec_n.2.2.2.2.2.1]; exact hno t
      have hconn : IsPreconnected (Set.range γ) := isPreconnected_range γ.continuous
      obtain ⟨w, -, hw1, hw2⟩ := hconn _ _ hspec_n.1 hspec_n.2.1 hsub
        ⟨a, ⟨0, γ.source⟩, hn_A⟩ ⟨q₀, ⟨1, γ.target⟩, hq₀_gt.1⟩
      exact Set.disjoint_left.mp hspec_n.2.2.2.2.1 hw1 hw2
    choose tk htk using hhit
    obtain ⟨t₀, -, φ, hφ_mono, hφ_tend⟩ :=
      isCompact_univ.tendsto_subseq (fun k ↦ Set.mem_univ (tk k))
    have hγ_tend : Tendsto (fun k ↦ γ (tk (φ k))) atTop (nhds (γ t₀)) :=
      γ.continuous.continuousAt.tendsto.comp hφ_tend
    have hzn_sub : Tendsto (fun k ↦ zn (φ k + N)) atTop (nhds z) :=
      hzn_tend.comp ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop)
    have hmem_z : γ t₀ ∈ unstableSet f z :=
      ht2 z (γ t₀) (fun k ↦ zn (φ k + N)) (fun k ↦ γ (tk (φ k)))
        hzn_sub hγ_tend (fun k ↦ htk (φ k))
    exact ((mem_unstableHalfPos_iff f hpos z (γ t₀)).mp
      (hjoin.somePath_mem t₀)).target_mem hmem_z
  have hA_ne : (unstableHalfPos f hpos a ∩ A).Nonempty := by
    let p₁ : E := hpos a (realEquivEuclideanOne 1, 0)
    have hlt : LeafLt f hpos a p₁ := by
      apply leafLt_of_chartCoordS_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc
        ⟨(0, 0), (hh a).2.1⟩ ⟨_, rfl⟩
      have ha0 : chartCoordS (hpos a) (hh a).1.1 a = 0 := by
        calc chartCoordS (hpos a) (hh a).1.1 a
            = chartCoordS (hpos a) (hh a).1.1 (hpos a (0, 0)) := congrArg _ (hh a).2.1.symm
          _ = 0 := by rw [chartCoordS_apply]; rfl
      rw [ha0, chartCoordS_apply, realEquivEuclideanOne_apply]; exact zero_lt_one
    exact ⟨p₁, hlt.1, hlt.1, hlt.2⟩
  rcases hAB_union hb_pos with hbA | hbB
  · exact ⟨hb_pos, hbA.2⟩
  · exfalso
    obtain ⟨w, -, hwA, hwB⟩ := hspec_a.2.2.2.1.isConnected.isPreconnected A B hA_open hB_open
      hAB_union hA_ne ⟨b, hb_pos, hbB⟩
    have hspec_w := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc w
    exact Set.disjoint_left.mp hspec_w.2.2.2.2.1 hwA.2 hwB.2

end OrderLemmas

end LeafPartialOrder

end Dynamics
