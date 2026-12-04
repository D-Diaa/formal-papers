module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.LeafTransversality

/-!
# Single-Intersection Theorem, Closedness, and Subspace Leaf Topology

Derives the fundamental geometric consequences of `not_exists_posTransverse_loop`:
- `subsingleton_stableSet_inter_unstableSet`: every stable leaf meets every unstable leaf in at
  most one point.
- `unstableSet_inter_range_chart_eq_plaque` and `stableSet_inter_range_chart_eq_plaque`: single-
  plaque cutout in every local product chart.
- `isClosed_unstableSet` and `isClosed_stableSet`: every leaf is closed in `E`.
- `exists_positively_oriented_stableSet_homeomorph_real` and
  `exists_unstableSet_homeomorph_euclideanSpace`: the intrinsic leaf topology agrees with the
  subspace topology inherited from `E`.
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric Set Topology

/-! ### 4. Single-intersection theorem, plaque cutouts, closedness, and subspace topology -/

section LeafTransversalityConsequences

/-- Two piecewise locally-positively-transverse segments glued at `s₀` are locally positively
transverse across the junction `s₀`. -/
private lemma local_posTransverse_glue {E : Type*} [MetricSpace E] {u : ℕ}
    {f : E ≃ₜ E} {ε r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u f ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    {γ : ℝ → E} {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hγ_cont : ContinuousAt γ θ)
    (hleft : ∃ δ₁ > 0, ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      θ - δ₁ < t₁ → t₁ < t₂ → t₂ ≤ θ →
      γ t₁ ∈ Set.range (hpos (γ θ)) ∧ γ t₂ ∈ Set.range (hpos (γ θ)) ∧
      chartCoordS (hpos (γ θ)) (hh (γ θ)).1.1 (γ t₁) <
        chartCoordS (hpos (γ θ)) (hh (γ θ)).1.1 (γ t₂))
    (hright : ∃ δ₂ > 0, ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      θ ≤ t₁ → t₁ < t₂ → t₂ < θ + δ₂ →
      γ t₁ ∈ Set.range (hpos (γ θ)) ∧ γ t₂ ∈ Set.range (hpos (γ θ)) ∧
      chartCoordS (hpos (γ θ)) (hh (γ θ)).1.1 (γ t₁) <
        chartCoordS (hpos (γ θ)) (hh (γ θ)).1.1 (γ t₂)) :
    ∃ δ > 0, ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      |t₁ - θ| < δ → |t₂ - θ| < δ →
      γ t₁ ∈ Set.range (hpos (γ θ)) ∧ γ t₂ ∈ Set.range (hpos (γ θ)) ∧
      (t₁ < t₂ →
        chartCoordS (hpos (γ θ)) (hh (γ θ)).1.1 (γ t₁) <
          chartCoordS (hpos (γ θ)) (hh (γ θ)).1.1 (γ t₂)) := by
  obtain ⟨δ₁, hδ₁, hl⟩ := hleft
  obtain ⟨δ₂, hδ₂, hr⟩ := hright
  obtain ⟨δ₃, hδ₃, hball⟩ := Metric.continuousAt_iff.mp hγ_cont r₀ hr₀
  refine ⟨min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ₁ hδ₂) hδ₃, ?_⟩
  intro t₁ ht₁ t₂ ht₂ hd1 hd2
  have h1_in : γ t₁ ∈ Set.range (hpos (γ θ)) :=
    (hh (γ θ)).2.2.1 (hball (by rw [Real.dist_eq]; exact lt_of_lt_of_le hd1 (min_le_right _ _)))
  have h2_in : γ t₂ ∈ Set.range (hpos (γ θ)) :=
    (hh (γ θ)).2.2.1 (hball (by rw [Real.dist_eq]; exact lt_of_lt_of_le hd2 (min_le_right _ _)))
  refine ⟨h1_in, h2_in, fun hlt ↦ ?_⟩
  have h1d1 : θ - δ₁ < t₁ := by
    have := (abs_lt.mp (lt_of_lt_of_le hd1 ((min_le_left _ _).trans (min_le_left _ _)))).1
    linarith
  have h2d2 : t₂ < θ + δ₂ := by
    have := (abs_lt.mp (lt_of_lt_of_le hd2 ((min_le_left _ _).trans (min_le_right _ _)))).2
    linarith
  by_cases h2_le : t₂ ≤ θ
  · exact (hl t₁ ht₁ t₂ ht₂ h1d1 hlt h2_le).2.2
  · by_cases h1_ge : θ ≤ t₁
    · exact (hr t₁ ht₁ t₂ ht₂ h1_ge hlt h2d2).2.2
    · have hlt1 : t₁ < θ := not_le.mp h1_ge
      have hlt2 : θ < t₂ := not_le.mp h2_le
      exact (hl t₁ ht₁ θ hθ h1d1 hlt1 le_rfl).2.2.trans
        (hr θ hθ t₂ ht₂ le_rfl hlt2 h2d2).2.2

/-- Glue `K + 1` continuous locally positively transverse segments `seg 0, ..., seg K` on `[0, 1]`
whose endpoints match cyclically into a single positively transverse closed loop on `[0, 1]`. -/
private lemma exists_posTransverse_loop_of_chain {E : Type*} [MetricSpace E]
    {u : ℕ} {f : E ≃ₜ E} {ε r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u f ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (K : ℕ) (seg : ℕ → ℝ → E)
    (hseg_cont : ∀ i : ℕ, Continuous (seg i))
    (hseg_join : ∀ i < K, seg i 1 = seg (i + 1) 0)
    (hseg_close : seg K 1 = seg 0 0)
    (hseg_loc : ∀ i ≤ K, ∀ τ₀ : ℝ, ∃ δ_τ > 0, ∀ τ₁ τ₂ : ℝ,
      |τ₁ - τ₀| < δ_τ → |τ₂ - τ₀| < δ_τ →
      seg i τ₁ ∈ Set.range (hpos (seg i τ₀)) ∧ seg i τ₂ ∈ Set.range (hpos (seg i τ₀)) ∧
      (τ₁ < τ₂ → chartCoordS (hpos (seg i τ₀)) (hh (seg i τ₀)).1.1 (seg i τ₁) <
        chartCoordS (hpos (seg i τ₀)) (hh (seg i τ₀)).1.1 (seg i τ₂))) :
    ∃ γ : ℝ → E, ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧ γ 0 = γ 1 ∧
      ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∃ δ > 0,
        ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
          |t₁ - θ| < δ → |t₂ - θ| < δ →
          γ t₁ ∈ Set.range (hpos (γ θ)) ∧ γ t₂ ∈ Set.range (hpos (γ θ)) ∧
          (t₁ < t₂ → chartCoordS (hpos (γ θ)) (hh (γ θ)).1.1 (γ t₁) <
            chartCoordS (hpos (γ θ)) (hh (γ θ)).1.1 (γ t₂)) := by
  let M : ℕ := K + 1
  have hM_eq : (M : ℝ) = (K : ℝ) + 1 := by simp [M]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.succ_pos K)
  let γ (t : ℝ) : E :=
    if t < 0 then seg 0 0
    else if 1 ≤ t then seg K 1
    else seg (Nat.floor (t * (M : ℝ))) (t * (M : ℝ) - (Nat.floor (t * (M : ℝ)) : ℝ))
  have hγ_on_piece : ∀ (i : ℕ) (hi : i < M) (t : ℝ),
      (i : ℝ) / (M : ℝ) ≤ t → t ≤ ((i + 1 : ℕ) : ℝ) / (M : ℝ) →
      γ t = seg i (t * (M : ℝ) - (i : ℝ)) := by
    intro i hi t ht1 ht2
    have ht_nn : 0 ≤ t := le_trans (div_nonneg (Nat.cast_nonneg _) hM_pos.le) ht1
    have h1 : (i : ℝ) ≤ t * (M : ℝ) := (div_le_iff₀ hM_pos).mp ht1
    have h2 : t * (M : ℝ) ≤ (i : ℝ) + 1 := by
      have h2' : t * (M : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := (le_div_iff₀ hM_pos).mp ht2
      have hi1 : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; rfl
      linarith
    by_cases hlt : t * (M : ℝ) < (i : ℝ) + 1
    · have hlt1 : t < 1 := by
        have hi1 : (i : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hi
        have : t * (M : ℝ) < (M : ℝ) := lt_of_lt_of_le hlt hi1
        nlinarith
      have hfl : Nat.floor (t * (M : ℝ)) = i :=
        (Nat.floor_eq_iff (mul_nonneg ht_nn hM_pos.le)).mpr ⟨h1, hlt⟩
      simp only [γ, not_lt.mpr ht_nn, not_le.mpr hlt1, ite_false, hfl]
    · have heq : t * (M : ℝ) = (i : ℝ) + 1 := le_antisymm h2 (not_lt.mp hlt)
      have hsub : t * (M : ℝ) - (i : ℝ) = 1 := by linarith
      rw [hsub]
      by_cases hiK : i = K
      · subst hiK
        have ht1' : t = 1 := by nlinarith
        simp only [γ, ht1', not_lt.mpr zero_le_one, le_rfl, ite_false, ite_true]
      · have hi_lt : i < K := by omega
        have hlt1 : t < 1 := by
          have h1' : (i : ℝ) + 1 < (M : ℝ) := by exact_mod_cast (show i + 1 < M by omega)
          nlinarith
        have hfl : Nat.floor (t * (M : ℝ)) = i + 1 := by
          rw [heq, ← Nat.cast_one, ← Nat.cast_add, Nat.floor_natCast]
        have hstep : γ t = seg (i + 1) 0 := by
          simp only [γ, not_lt.mpr ht_nn, not_le.mpr hlt1, ite_false]
          rw [hfl, heq, Nat.cast_add, Nat.cast_one, sub_self]
        exact hstep.trans (hseg_join i hi_lt).symm
  have hγ_closed : γ 0 = γ 1 := by
    have h0 := hγ_on_piece 0 (Nat.succ_pos K) 0 (by simp)
      (div_nonneg (Nat.cast_nonneg _) hM_pos.le)
    have h1 := hγ_on_piece K (Nat.lt_succ_self K) 1
      ((div_le_one hM_pos).mpr (by linarith))
      (by rw [show K + 1 = M by rfl, div_self hM_pos.ne'])
    rw [h0, h1]
    simp only [zero_mul, Nat.cast_zero, sub_zero, one_mul]
    rw [show (M : ℝ) - (K : ℝ) = 1 by linarith, hseg_close]
  have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by
    have hcov : Set.Icc (0 : ℝ) 1 =
        ⋃ i : Fin M,
          Set.Icc ((i.1 : ℝ) / (M : ℝ)) (((i.1 + 1 : ℕ) : ℝ) / (M : ℝ)) := by
      ext t
      simp only [Set.mem_Icc, Set.mem_iUnion]
      constructor
      · intro ⟨ht0, ht1⟩
        by_cases h1 : t = 1
        · subst h1
          refine ⟨⟨K, Nat.lt_succ_self K⟩, (div_le_one hM_pos).mpr (by linarith), ?_⟩
          rw [show K + 1 = M by rfl, div_self hM_pos.ne']
        · have hlt1 : t < 1 := lt_of_le_of_ne ht1 h1
          have hfl_lt : Nat.floor (t * (M : ℝ)) < M :=
            (Nat.floor_lt (mul_nonneg ht0 hM_pos.le)).mpr (by nlinarith)
          refine ⟨⟨Nat.floor (t * (M : ℝ)), hfl_lt⟩, (div_le_iff₀ hM_pos).mpr
            (Nat.floor_le (mul_nonneg ht0 hM_pos.le)), (le_div_iff₀ hM_pos).mpr ?_⟩
          calc t * (M : ℝ) ≤ (Nat.floor (t * (M : ℝ)) : ℝ) + 1 := (Nat.lt_floor_add_one _).le
            _ = ((Nat.floor (t * (M : ℝ)) + 1 : ℕ) : ℝ) := by push_cast; rfl
      · rintro ⟨⟨i, hi⟩, h1, h2⟩
        exact ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hM_pos.le) h1,
          h2.trans ((div_le_one hM_pos).mpr (by exact_mod_cast hi))⟩
    rw [hcov]
    exact LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _)
      (fun _ ↦ isClosed_Icc) (fun ⟨i, hi⟩ ↦
        ((hseg_cont i).comp ((continuous_id.mul continuous_const).sub
          continuous_const)).continuousOn.congr (fun t ht ↦ hγ_on_piece i hi t ht.1 ht.2))
  have hγ_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∃ δ > 0,
      ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
        |t₁ - θ| < δ → |t₂ - θ| < δ →
        γ t₁ ∈ Set.range (hpos (γ θ)) ∧ γ t₂ ∈ Set.range (hpos (γ θ)) ∧
        (t₁ < t₂ → chartCoordS (hpos (γ θ)) (hh (γ θ)).1.1 (γ t₁) <
          chartCoordS (hpos (γ θ)) (hh (γ θ)).1.1 (γ t₂)) := by
    intro θ hθ
    have hpiece_loc : ∀ (i : ℕ) (hi : i < M),
        (i : ℝ) / (M : ℝ) ≤ θ → θ ≤ ((i + 1 : ℕ) : ℝ) / (M : ℝ) →
        ∃ δ_p > 0, ∀ t₁ t₂ : ℝ,
          (i : ℝ) / (M : ℝ) ≤ t₁ → t₁ ≤ ((i + 1 : ℕ) : ℝ) / (M : ℝ) →
          (i : ℝ) / (M : ℝ) ≤ t₂ → t₂ ≤ ((i + 1 : ℕ) : ℝ) / (M : ℝ) →
          |t₁ - θ| < δ_p → |t₂ - θ| < δ_p →
          γ t₁ ∈ Set.range (hpos (γ θ)) ∧ γ t₂ ∈ Set.range (hpos (γ θ)) ∧
          (t₁ < t₂ → chartCoordS (hpos (γ θ)) (hh (γ θ)).1.1 (γ t₁) <
            chartCoordS (hpos (γ θ)) (hh (γ θ)).1.1 (γ t₂)) := by
      intro i hi hθ1 hθ2
      obtain ⟨δ_τ, hδ_τ, hloc⟩ := hseg_loc i (by omega) (θ * (M : ℝ) - (i : ℝ))
      refine ⟨δ_τ / (M : ℝ), div_pos hδ_τ hM_pos,
        fun t₁ t₂ h1l h1r h2l h2r hd1 hd2 ↦ ?_⟩
      rw [hγ_on_piece i hi θ hθ1 hθ2, hγ_on_piece i hi t₁ h1l h1r,
        hγ_on_piece i hi t₂ h2l h2r]
      have heq1 : |(t₁ * (M : ℝ) - (i : ℝ)) - (θ * (M : ℝ) - (i : ℝ))| < δ_τ := by
        have hs : (t₁ * (M : ℝ) - (i : ℝ)) - (θ * (M : ℝ) - (i : ℝ)) =
            (t₁ - θ) * (M : ℝ) := by ring
        rw [hs, abs_mul, abs_of_pos hM_pos]
        exact (lt_div_iff₀ hM_pos).mp hd1
      have heq2 : |(t₂ * (M : ℝ) - (i : ℝ)) - (θ * (M : ℝ) - (i : ℝ))| < δ_τ := by
        have hs : (t₂ * (M : ℝ) - (i : ℝ)) - (θ * (M : ℝ) - (i : ℝ)) =
            (t₂ - θ) * (M : ℝ) := by ring
        rw [hs, abs_mul, abs_of_pos hM_pos]
        exact (lt_div_iff₀ hM_pos).mp hd2
      have hres := hloc _ _ heq1 heq2
      exact ⟨hres.1, hres.2.1, fun hlt ↦ hres.2.2 (by nlinarith)⟩
    by_cases hθ0 : θ = 0
    · subst hθ0
      obtain ⟨δ_p, hδ_p, hp⟩ := hpiece_loc 0 (Nat.succ_pos K) (by simp)
        (div_nonneg (Nat.cast_nonneg _) hM_pos.le)
      refine ⟨min δ_p (1 / (M : ℝ)), lt_min hδ_p (div_pos one_pos hM_pos),
        fun t₁ ht₁ t₂ ht₂ hd1 hd2 ↦ ?_⟩
      have h1r : t₁ ≤ ((0 + 1 : ℕ) : ℝ) / (M : ℝ) := by
        simp only [zero_add, Nat.cast_one]
        have := (abs_lt.mp (lt_of_lt_of_le hd1 (min_le_right _ _))).2; linarith
      have h2r : t₂ ≤ ((0 + 1 : ℕ) : ℝ) / (M : ℝ) := by
        simp only [zero_add, Nat.cast_one]
        have := (abs_lt.mp (lt_of_lt_of_le hd2 (min_le_right _ _))).2; linarith
      exact hp t₁ t₂ (by simpa using ht₁.1) h1r (by simpa using ht₂.1) h2r
        (lt_of_lt_of_le hd1 (min_le_left _ _)) (lt_of_lt_of_le hd2 (min_le_left _ _))
    · by_cases hθ1 : θ = 1
      · subst hθ1
        obtain ⟨δ_p, hδ_p, hp⟩ := hpiece_loc K (Nat.lt_succ_self K)
          ((div_le_one hM_pos).mpr (by linarith))
          (by rw [show K + 1 = M by rfl, div_self hM_pos.ne'])
        have hKM : (K : ℝ) / (M : ℝ) = 1 - 1 / (M : ℝ) := by
          rw [hM_eq]; field_simp [show (K : ℝ) + 1 ≠ 0 by linarith]; ring
        refine ⟨min δ_p (1 / (M : ℝ)), lt_min hδ_p (div_pos one_pos hM_pos),
          fun t₁ ht₁ t₂ ht₂ hd1 hd2 ↦ ?_⟩
        have h1l : (K : ℝ) / (M : ℝ) ≤ t₁ := by
          have := (abs_lt.mp (lt_of_lt_of_le hd1 (min_le_right _ _))).1; linarith
        have h2l : (K : ℝ) / (M : ℝ) ≤ t₂ := by
          have := (abs_lt.mp (lt_of_lt_of_le hd2 (min_le_right _ _))).1; linarith
        have h1r : t₁ ≤ ((K + 1 : ℕ) : ℝ) / (M : ℝ) := by
          rw [show K + 1 = M by rfl, div_self hM_pos.ne']; exact ht₁.2
        have h2r : t₂ ≤ ((K + 1 : ℕ) : ℝ) / (M : ℝ) := by
          rw [show K + 1 = M by rfl, div_self hM_pos.ne']; exact ht₂.2
        exact hp t₁ t₂ h1l h1r h2l h2r
          (lt_of_lt_of_le hd1 (min_le_left _ _)) (lt_of_lt_of_le hd2 (min_le_left _ _))
      · have hθ_ioo : θ ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hθ.1 (Ne.symm hθ0), lt_of_le_of_ne hθ.2 hθ1⟩
        have hcont_at : ContinuousAt γ θ :=
          hγ_cont.continuousAt (Icc_mem_nhds hθ_ioo.1 hθ_ioo.2)
        let j : ℕ := Nat.floor (θ * (M : ℝ))
        have hj_lt : j < M :=
          (Nat.floor_lt (mul_nonneg hθ.1 hM_pos.le)).mpr (by nlinarith [hθ_ioo.2])
        have hj_le : (j : ℝ) / (M : ℝ) ≤ θ :=
          (div_le_iff₀ hM_pos).mpr (Nat.floor_le (mul_nonneg hθ.1 hM_pos.le))
        have hj_gt : θ < ((j + 1 : ℕ) : ℝ) / (M : ℝ) := by
          rw [lt_div_iff₀ hM_pos]
          calc θ * (M : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
            _ = ((j + 1 : ℕ) : ℝ) := by push_cast; rfl
        by_cases hgrid : θ = (j : ℝ) / (M : ℝ)
        · have hj_pos : 0 < j := by
            by_contra h
            have hj0 : j = 0 := by omega
            rw [hj0, Nat.cast_zero, zero_div] at hgrid
            exact hθ0 hgrid
          obtain ⟨δ₁, hδ₁, hp1⟩ := hpiece_loc (j - 1) (by omega)
            ((div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le j 1)
              hM_pos.le).trans hj_le)
            (by rw [show j - 1 + 1 = j by omega, hgrid])
          obtain ⟨δ₂, hδ₂, hp2⟩ := hpiece_loc j hj_lt hj_le hj_gt.le
          apply local_posTransverse_glue hr₀ hpos hh hθ hcont_at
          · refine ⟨min δ₁ (1 / (M : ℝ)), lt_min hδ₁ (div_pos one_pos hM_pos),
              fun t₁ _ t₂ _ h1 hlt h2 ↦ ?_⟩
            have h1l : ((j - 1 : ℕ) : ℝ) / (M : ℝ) ≤ t₁ := by
              have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
                rw [Nat.cast_sub hj_pos, Nat.cast_one]
              rw [hj1, sub_div, ← hgrid]
              have := lt_of_le_of_lt (by linarith [min_le_right δ₁ (1 / (M : ℝ))] :
                θ - 1 / (M : ℝ) ≤ θ - min δ₁ (1 / (M : ℝ))) h1
              exact this.le
            have h2r : t₂ ≤ ((j - 1 + 1 : ℕ) : ℝ) / (M : ℝ) := by
              rwa [show j - 1 + 1 = j by omega, ← hgrid]
            have hd1 : |t₁ - θ| < δ₁ := by
              rw [abs_of_neg (by linarith)]
              linarith [min_le_left δ₁ (1 / (M : ℝ))]
            have hd2 : |t₂ - θ| < δ₁ := by
              rw [abs_of_nonpos (by linarith)]
              linarith [min_le_left δ₁ (1 / (M : ℝ))]
            have hres := hp1 t₁ t₂ h1l (hlt.le.trans h2r) (h1l.trans hlt.le) h2r hd1 hd2
            exact ⟨hres.1, hres.2.1, hres.2.2 hlt⟩
          · refine ⟨min δ₂ (1 / (M : ℝ)), lt_min hδ₂ (div_pos one_pos hM_pos),
              fun t₁ _ t₂ _ h1 hlt h2 ↦ ?_⟩
            have h2r : t₂ ≤ ((j + 1 : ℕ) : ℝ) / (M : ℝ) := by
              have hja : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; rfl
              rw [hja, add_div, ← hgrid]
              have := lt_of_lt_of_le h2 (by linarith [min_le_right δ₂ (1 / (M : ℝ))] :
                θ + min δ₂ (1 / (M : ℝ)) ≤ θ + 1 / (M : ℝ))
              exact this.le
            have hd1 : |t₁ - θ| < δ₂ := by
              rw [abs_of_nonneg (by linarith)]
              linarith [min_le_left δ₂ (1 / (M : ℝ))]
            have hd2 : |t₂ - θ| < δ₂ := by
              rw [abs_of_pos (by linarith)]
              linarith [min_le_left δ₂ (1 / (M : ℝ))]
            have hres := hp2 t₁ t₂ (hj_le.trans h1) (hlt.le.trans h2r)
              (hj_le.trans (h1.trans hlt.le)) h2r hd1 hd2
            exact ⟨hres.1, hres.2.1, hres.2.2 hlt⟩
        · have hj_lt' : (j : ℝ) / (M : ℝ) < θ := lt_of_le_of_ne hj_le (Ne.symm hgrid)
          obtain ⟨δ_p, hδ_p, hp⟩ := hpiece_loc j hj_lt hj_le hj_gt.le
          let dL : ℝ := θ - (j : ℝ) / (M : ℝ)
          let dR : ℝ := ((j + 1 : ℕ) : ℝ) / (M : ℝ) - θ
          let δ_in : ℝ := min δ_p (min dL dR)
          have hml : min dL dR ≤ dL := min_le_left _ _
          have hmr : min dL dR ≤ dR := min_le_right _ _
          refine ⟨δ_in, lt_min hδ_p (lt_min (by linarith) (by linarith)),
            fun t₁ _ t₂ _ hd1 hd2 ↦ ?_⟩
          have h1_in : (j : ℝ) / (M : ℝ) ≤ t₁ ∧ t₁ ≤ ((j + 1 : ℕ) : ℝ) / (M : ℝ) := by
            have h := abs_lt.mp (lt_of_lt_of_le hd1 (min_le_right _ _))
            exact ⟨by linarith, by linarith⟩
          have h2_in : (j : ℝ) / (M : ℝ) ≤ t₂ ∧ t₂ ≤ ((j + 1 : ℕ) : ℝ) / (M : ℝ) := by
            have h := abs_lt.mp (lt_of_lt_of_le hd2 (min_le_right _ _))
            exact ⟨by linarith, by linarith⟩
          exact hp t₁ t₂ h1_in.1 h1_in.2 h2_in.1 h2_in.2
            (lt_of_lt_of_le hd1 (min_le_left _ _)) (lt_of_lt_of_le hd2 (min_le_left _ _))
  exact ⟨γ, hγ_cont, hγ_closed, hγ_pos⟩

/-- **Single-Intersection Theorem**: in a simply connected space `E` carrying a globally positively
oriented `(1, u)` local product atlas with uniform local exponential contraction, every stable leaf
`W^s(f, x)` meets every unstable leaf `W^u(f, y)` in at most one point. -/
theorem subsingleton_stableSet_inter_unstableSet {E : Type*} [MetricSpace E]
    [SimplyConnectedSpace E] {u : ℕ} {f : E ≃ₜ E} {lam ε r₀ : ℝ}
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
    (x y : E) :
    (stableSet f x ∩ unstableSet f y).Subsingleton := by
  classical
  intro z₁ hz₁ z₂ hz₂
  by_contra hne
  -- Step 1: Orientation-preserving parameterization `α : ℝ → E` of `W^s(f, x)`.
  let tS := stableLeafTopology hpos (localStableSet_subset_stableSet_of_exp hlam hcon_s)
    (fun w ↦ ⟨(hh w).1, (hh w).2.1⟩) x
  obtain ⟨e_s, hval_s, he_mono⟩ :=
    exists_positively_oriented_stableLeaf_homeomorph_real hlam hε hr₀ hcon_s hpos hh hinc x
  have hord : ∀ (p q : E) (hp : p ∈ stableSet f x ∩ unstableSet f y)
      (hq : q ∈ stableSet f x ∩ unstableSet f y),
      e_s ⟨p, hp.1⟩ < e_s ⟨q, hq.1⟩ → False := by
    intro p q hp hq hab
    let a : ℝ := e_s ⟨p, hp.1⟩
    let b : ℝ := e_s ⟨q, hq.1⟩
    let α (s : ℝ) : E := (e_s.symm s).1
    have hα_cont : Continuous α := @Continuous.comp _ _ _ _ tS _ _ _ hval_s e_s.symm.continuous
    have hα_a : α a = p :=
      congrArg Subtype.val (@Homeomorph.symm_apply_apply _ _ tS _ e_s ⟨p, hp.1⟩)
    have hα_b : α b = q :=
      congrArg Subtype.val (@Homeomorph.symm_apply_apply _ _ tS _ e_s ⟨q, hq.1⟩)
    -- Local positive transversality of `α` around every `s : ℝ`.
    have hα_loc : ∀ s : ℝ, ∃ δ > 0,
        ∀ s₁ s₂ : ℝ, |s₁ - s| < δ → |s₂ - s| < δ →
        α s₁ ∈ Set.range (hpos (α s)) ∧ α s₂ ∈ Set.range (hpos (α s)) ∧
        (s₁ < s₂ → chartCoordS (hpos (α s)) (hh (α s)).1.1 (α s₁) <
          chartCoordS (hpos (α s)) (hh (α s)).1.1 (α s₂)) ∧
        (α s₁ = hpos (α s) (realEquivEuclideanOne (chartCoordS (hpos (α s))
          (hh (α s)).1.1 (α s₁)), 0)) := by
      intro s
      let w : E := α s
      have hw : w ∈ stableSet f x := (e_s.symm s).2
      have hpl_mem : ∀ t : ℝ, hpos w (realEquivEuclideanOne t, 0) ∈ stableSet f x := fun t ↦
        mem_stableSet_trans hw (localStableSet_subset_stableSet_of_exp hlam hcon_s w (by
          have h1 : hpos w (realEquivEuclideanOne t, 0) ∈ hpos w '' (Set.univ ×ˢ {0}) :=
            ⟨(realEquivEuclideanOne t, 0), ⟨Set.mem_univ _, rfl⟩, rfl⟩
          rw [((hh w).1.2 0 0).1, (hh w).2.1] at h1; exact h1.1))
      let φ (t : ℝ) : ℝ := e_s ⟨hpos w (realEquivEuclideanOne t, 0), hpl_mem t⟩
      have hφ_mono : StrictMono φ := he_mono w hw
      have hφ0 : φ 0 = s := by
        simp only [φ, realEquivEuclideanOne_zero, (hh w).2.1]
        exact @Homeomorph.apply_symm_apply _ _ tS _ e_s s
      obtain ⟨_, _, hpl_open⟩ :=
        exists_stableLeaf_homeomorph_euclideanSpace hlam hε hr₀ hcon_s hpos hh x
      have hφ_cont : Continuous φ :=
        @Continuous.comp _ _ _ _ tS _ _ _ e_s.continuous
          (@Continuous.comp _ _ _ _ _ tS _ _ (hpl_open w hw).continuous
            realEquivEuclideanOne.continuous)
      have hlt_neg : φ (-1) < s := hφ0 ▸ hφ_mono (by norm_num : (-1 : ℝ) < 0)
      have hlt_pos : s < φ 1 := hφ0 ▸ hφ_mono (by norm_num : (0 : ℝ) < 1)
      let δ : ℝ := min (s - φ (-1)) (φ 1 - s)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      have hsurj : ∀ u : ℝ, |u - s| < δ → ∃ t : ℝ, φ t = u := fun u hu ↦ by
        have h1 : φ (-1) ≤ u := by
          have := (abs_lt.mp hu).1; linarith [min_le_left (s - φ (-1)) (φ 1 - s)]
        have h2 : u ≤ φ 1 := by
          have := (abs_lt.mp hu).2; linarith [min_le_right (s - φ (-1)) (φ 1 - s)]
        obtain ⟨t, -, ht⟩ :=
          intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hφ_cont.continuousOn ⟨h1, h2⟩
        exact ⟨t, ht⟩
      refine ⟨δ, hδ, fun s₁ s₂ h1 h2 ↦ ?_⟩
      obtain ⟨t₁, ht₁⟩ := hsurj s₁ h1
      obtain ⟨t₂, ht₂⟩ := hsurj s₂ h2
      have hα1 : α s₁ = hpos w (realEquivEuclideanOne t₁, 0) := by
        have : e_s.symm s₁ = ⟨hpos w (realEquivEuclideanOne t₁, 0), hpl_mem t₁⟩ := by
          rw [← ht₁]; exact @Homeomorph.symm_apply_apply _ _ tS _ e_s _
        exact congrArg Subtype.val this
      have hα2 : α s₂ = hpos w (realEquivEuclideanOne t₂, 0) := by
        have : e_s.symm s₂ = ⟨hpos w (realEquivEuclideanOne t₂, 0), hpl_mem t₂⟩ := by
          rw [← ht₂]; exact @Homeomorph.symm_apply_apply _ _ tS _ e_s _
        exact congrArg Subtype.val this
      have hc1 : chartCoordS (hpos w) (hh w).1.1 (α s₁) = t₁ := by
        rw [hα1, chartCoordS_apply, realEquivEuclideanOne_apply]
      have hc2 : chartCoordS (hpos w) (hh w).1.1 (α s₂) = t₂ := by
        rw [hα2, chartCoordS_apply, realEquivEuclideanOne_apply]
      refine ⟨⟨_, hα1.symm⟩, ⟨_, hα2.symm⟩, fun hlt ↦ ?_, by rw [hc1, hα1]⟩
      rw [hc1, hc2]
      exact hφ_mono.lt_iff_lt.mp (by rw [ht₁, ht₂]; exact hlt)
    -- Step 2: Connect `q` to `p` by a finite chain of overlapping `W^u`-plaques in `W^u(f, y)`.
    obtain ⟨⟨e_u⟩, hval_u, -⟩ :=
      exists_unstableLeaf_homeomorph_euclideanSpace hlam hε hr₀ hcon_u hpos hh y
    let tU := unstableLeafTopology hpos (localUnstableSet_subset_unstableSet_of_exp hlam hcon_u)
      (fun w ↦ ⟨(hh w).1, (hh w).2.1⟩) y
    let u0 := e_u ⟨q, hq.2⟩
    let u1 := e_u ⟨p, hp.2⟩
    let β (t : ℝ) : E := (e_u.symm ((1 - t) • u0 + t • u1)).1
    have hβ_mem : ∀ t : ℝ, β t ∈ unstableSet f y := fun t ↦ (e_u.symm _).2
    have hβ_cont : Continuous β :=
      @Continuous.comp _ _ _ _ tU _ _ _ hval_u
        (@Continuous.comp _ _ _ _ _ tU _ _ e_u.symm.continuous
          (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)))
    have hβ0 : β 0 = q := by
      simp only [β, sub_zero, one_smul, zero_smul, add_zero, u0]
      exact congrArg Subtype.val (@Homeomorph.symm_apply_apply _ _ tU _ e_u ⟨q, hq.2⟩)
    have hβ1 : β 1 = p := by
      simp only [β, sub_self, zero_smul, one_smul, zero_add, u1]
      exact congrArg Subtype.val (@Homeomorph.symm_apply_apply _ _ tU _ e_u ⟨p, hp.2⟩)
    have hβ_unif := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      hβ_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hβ_unif
    obtain ⟨δ_β, hδ_β, hβ_osc⟩ := hβ_unif (r₀ / 2) (by positivity)
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / δ_β)
    let K : ℕ := K₀ + 1
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.succ_pos K₀)
    let c (i : ℕ) : E := β ((i : ℝ) / (K : ℝ))
    have hc0 : c 0 = q := by simp only [c, Nat.cast_zero, zero_div]; exact hβ0
    have hcK : c K = p := by simp only [c, div_self hK_pos.ne']; exact hβ1
    have hc_step : ∀ i < K, c (i + 1) ∈ Metric.ball (c i) (r₀ / 2) := fun i hi ↦ by
      rw [Metric.mem_ball]
      have h1 : (i : ℝ) / (K : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hK_pos.le,
          (div_le_one hK_pos).mpr (by exact_mod_cast hi.le)⟩
      have h2 : ((i + 1 : ℕ) : ℝ) / (K : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hK_pos.le,
          (div_le_one hK_pos).mpr (by exact_mod_cast hi)⟩
      apply hβ_osc _ h2 _ h1
      rw [Real.dist_eq, Nat.cast_add, Nat.cast_one]
      have heq : ((i : ℝ) + 1) / (K : ℝ) - (i : ℝ) / (K : ℝ) = 1 / (K : ℝ) := by ring
      rw [heq, abs_of_pos (div_pos one_pos hK_pos)]
      have h1' : 1 / δ_β < (K : ℝ) := hK₀.trans (by exact_mod_cast Nat.lt_succ_self K₀)
      rw [div_lt_iff₀ hK_pos]
      have h2' := (div_lt_iff₀ hδ_β).mp h1'
      linarith
    have hc_in : ∀ i < K, c (i + 1) ∈ Set.range (hpos (c i)) := fun i hi ↦
      (hh (c i)).2.2.1 (Metric.ball_subset_ball (by linarith) (hc_step i hi))
    have hc_s0 : ∀ i < K, chartCoordS (hpos (c i)) (hh (c i)).1.1 (c (i + 1)) = 0 := by
      -- Since `β` is continuous in `tU`? No, wait: `c (i+1)` lies in `localUnstableSet` via `β`!
      -- `β` connects `c i` to `c (i+1)` in `Metric.ball (c i) (r₀ / 2) ⊆ range (hpos (c i))`,
      -- and `β` is continuous into `(W^u(f, y), tU)`, so `chartCoordS (hpos (c i)) ∘ β` is
      -- locally constant along `[i/K, (i+1)/K]`, hence constant `= 0`.
      intro i hi
      let I_i : Set ℝ := Set.Icc ((i : ℝ) / (K : ℝ)) (((i + 1 : ℕ) : ℝ) / (K : ℝ))
      have hI_in : ∀ t ∈ I_i, β t ∈ Set.range (hpos (c i)) := fun t ht ↦ by
        apply (hh (c i)).2.2.1
        rw [Metric.mem_ball]
        have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hK_pos.le) ht.1,
            ht.2.trans ((div_le_one hK_pos).mpr (by exact_mod_cast hi))⟩
        have hi_mem : (i : ℝ) / (K : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (Nat.cast_nonneg _) hK_pos.le,
            (div_le_one hK_pos).mpr (by exact_mod_cast hi.le)⟩
        have hd : dist t ((i : ℝ) / (K : ℝ)) < δ_β := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          have hsub : t - (i : ℝ) / (K : ℝ) ≤ 1 / (K : ℝ) := by
            have := ht.2; rw [Nat.cast_add, Nat.cast_one, add_div] at this; linarith
          have h1' : 1 / δ_β < (K : ℝ) := hK₀.trans (by exact_mod_cast Nat.lt_succ_self K₀)
          have h2' := (div_lt_iff₀ hδ_β).mp h1'
          have h3' : 1 / (K : ℝ) < δ_β := (div_lt_iff₀ hK_pos).mpr (by linarith)
          linarith
        exact (hβ_osc t ht_mem _ hi_mem hd).trans (by linarith)
      let g (t : ℝ) : ℝ := chartCoordS (hpos (c i)) (hh (c i)).1.1 (β t)
      have hg_loc : ∀ t ∈ I_i, ∃ δ > 0, ∀ t' ∈ I_i, |t' - t| < δ → g t' = g t := by
        intro t ht
        obtain ⟨_, _, hpl_u⟩ :=
          exists_unstableLeaf_homeomorph_euclideanSpace hlam hε hr₀ hcon_u hpos hh y
        have hβ_tU : @Continuous ℝ ↥(unstableSet f y) _ tU (fun s ↦ ⟨β s, hβ_mem s⟩) :=
          e_u.symm.continuous.comp
            (((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const))
        let U_pl : Set ↥(unstableSet f y) :=
          Set.range (fun v : EuclideanSpace ℝ (Fin u) ↦
            ⟨hpos (β t) (0, v), mem_unstableSet_trans (hβ_mem t)
              (localUnstableSet_subset_unstableSet_of_exp hlam hcon_u (β t) (by
                have h1 : hpos (β t) (0, v) ∈ hpos (β t) '' ({0} ×ˢ Set.univ) :=
                  ⟨(0, v), ⟨rfl, Set.mem_univ _⟩, rfl⟩
                rw [((hh (β t)).1.2 0 0).2, (hh (β t)).2.1] at h1; exact h1.1))⟩)
        have hU_open : @IsOpen ↥(unstableSet f y) tU U_pl :=
          (hpl_u (β t) (hβ_mem t)).isOpen_range
        have ht_in : (⟨β t, hβ_mem t⟩ : ↥(unstableSet f y)) ∈ U_pl :=
          ⟨0, Subtype.ext (hh (β t)).2.1⟩
        have hpre :
            IsOpen ((fun s ↦ (⟨β s, hβ_mem s⟩ : ↥(unstableSet f y))) ⁻¹' U_pl) :=
          @IsOpen.preimage _ _ _ tU _ hβ_tU U_pl hU_open
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hpre t ht_in
        refine ⟨δ, hδ, fun t' ht' hdt' ↦ ?_⟩
        obtain ⟨v, hv⟩ := hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hdt')
        have hloc_u : β t' ∈ localUnstableSet f ε (β t) := by
          have hv' : hpos (β t) (0, v) = β t' := congrArg Subtype.val hv
          have h1 : hpos (β t) (0, v) ∈ hpos (β t) '' ({0} ×ˢ Set.univ) :=
            ⟨(0, v), ⟨rfl, Set.mem_univ _⟩, rfl⟩
          rw [((hh (β t)).1.2 0 0).2, (hh (β t)).2.1, hv'] at h1
          exact h1.1
        exact ((mem_localUnstableSet_iff_chartCoordS_eq (hh (c i)).1
          (hI_in t ht) (hI_in t' ht')).mp hloc_u).symm
      have hg_eq : g (((i + 1 : ℕ) : ℝ) / (K : ℝ)) = g ((i : ℝ) / (K : ℝ)) := by
        let S : Set ℝ := {t ∈ I_i | g t = g ((i : ℝ) / (K : ℝ))}
        let Sc : Set ℝ := {t ∈ I_i | g t ≠ g ((i : ℝ) / (K : ℝ))}
        have hconn : IsConnected I_i := isConnected_Icc (div_le_div_of_nonneg_right
          (by exact_mod_cast Nat.le_succ i) hK_pos.le)
        have hS_open : ∀ t ∈ S, ∃ δ > 0, ∀ t' ∈ I_i, |t' - t| < δ → t' ∈ S :=
          fun t ht ↦ by
          obtain ⟨δ, hδ, hloc⟩ := hg_loc t ht.1
          exact ⟨δ, hδ, fun t' ht' hd ↦ ⟨ht', (hloc t' ht' hd).trans ht.2⟩⟩
        have hSc_open : ∀ t ∈ Sc, ∃ δ > 0, ∀ t' ∈ I_i, |t' - t| < δ → t' ∈ Sc :=
          fun t ht ↦ by
          obtain ⟨δ, hδ, hloc⟩ := hg_loc t ht.1
          exact ⟨δ, hδ, fun t' ht' hd ↦
            ⟨ht', fun h ↦ ht.2 ((hloc t' ht' hd).symm.trans h)⟩⟩
        let rS (t : ℝ) : ℝ := if h : t ∈ S then (hS_open t h).choose else 1
        let rSc (t : ℝ) : ℝ := if h : t ∈ Sc then (hSc_open t h).choose else 1
        have hrS_pos : ∀ t ∈ S, 0 < rS t := fun t ht ↦ by
          simp only [rS, ht, ↓reduceDIte]; exact (hS_open t ht).choose_spec.1
        have hrS_spec : ∀ t ∈ S, ∀ t' ∈ I_i, |t' - t| < rS t → t' ∈ S := fun t ht ↦ by
          simp only [rS, ht, ↓reduceDIte]; exact (hS_open t ht).choose_spec.2
        have hrSc_pos : ∀ t ∈ Sc, 0 < rSc t := fun t ht ↦ by
          simp only [rSc, ht, ↓reduceDIte]; exact (hSc_open t ht).choose_spec.1
        have hrSc_spec : ∀ t ∈ Sc, ∀ t' ∈ I_i, |t' - t| < rSc t → t' ∈ Sc := fun t ht ↦ by
          simp only [rSc, ht, ↓reduceDIte]; exact (hSc_open t ht).choose_spec.2
        have hU1 : IsOpen (⋃ t ∈ S, Metric.ball t (rS t)) :=
          isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
        have hU2 : IsOpen (⋃ t ∈ Sc, Metric.ball t (rSc t)) :=
          isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
        have hsub : I_i ⊆ (⋃ t ∈ S, Metric.ball t (rS t)) ∪
            (⋃ t ∈ Sc, Metric.ball t (rSc t)) := fun t ht ↦ by
          by_cases h : g t = g ((i : ℝ) / (K : ℝ))
          · exact Or.inl (Set.mem_biUnion ⟨ht, h⟩ (Metric.mem_ball_self (hrS_pos t ⟨ht, h⟩)))
          · exact Or.inr (Set.mem_biUnion ⟨ht, h⟩ (Metric.mem_ball_self (hrSc_pos t ⟨ht, h⟩)))
        have hdisj : (I_i ∩ ((⋃ t ∈ S, Metric.ball t (rS t)) ∩
            (⋃ t ∈ Sc, Metric.ball t (rSc t)))).Nonempty → False := by
          rintro ⟨w, hwI, hw1, hw2⟩
          rw [Set.mem_iUnion₂] at hw1 hw2
          obtain ⟨t₁, ht₁, hbt₁⟩ := hw1
          obtain ⟨t₂, ht₂, hbt₂⟩ := hw2
          rw [Metric.mem_ball, Real.dist_eq] at hbt₁ hbt₂
          have h1 := hrS_spec t₁ ht₁ w hwI hbt₁
          have h2 := hrSc_spec t₂ ht₂ w hwI hbt₂
          exact h2.2 h1.2
        have hstartI : (i : ℝ) / (K : ℝ) ∈ I_i :=
          ⟨le_rfl, div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hK_pos.le⟩
        have hne1 : (I_i ∩ (⋃ t ∈ S, Metric.ball t (rS t))).Nonempty :=
          ⟨(i : ℝ) / (K : ℝ), hstartI,
            Set.mem_biUnion ⟨hstartI, rfl⟩ (Metric.mem_ball_self (hrS_pos _ ⟨hstartI, rfl⟩))⟩
        by_contra hne_end
        have hendI : ((i + 1 : ℕ) : ℝ) / (K : ℝ) ∈ I_i :=
          ⟨div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hK_pos.le, le_rfl⟩
        have hne2 : (I_i ∩ (⋃ t ∈ Sc, Metric.ball t (rSc t))).Nonempty :=
          ⟨((i + 1 : ℕ) : ℝ) / (K : ℝ), hendI,
            Set.mem_biUnion ⟨hendI, hne_end⟩ (Metric.mem_ball_self (hrSc_pos _ ⟨hendI, hne_end⟩))⟩
        exact hdisj (hconn.isPreconnected _ _ hU1 hU2 hsub hne1 hne2)
      have hc0_val : g ((i : ℝ) / (K : ℝ)) = 0 := by
        simp only [g]
        calc chartCoordS (hpos (c i)) (hh (c i)).1.1 (c i)
            = chartCoordS (hpos (c i)) (hh (c i)).1.1 (hpos (c i) (0, 0)) :=
              congrArg _ (hh (c i)).2.1.symm
          _ = 0 := by rw [chartCoordS_apply]; rfl
      exact hg_eq.trans hc0_val
    -- Step 3: Push `w_0 = α (b - η)` along `c 0, ..., c (K - 1)` staying on the `< 0` side.
    let stepMap (i : ℕ) (w : E) : E :=
      hpos (c i) (realEquivEuclideanOne (chartCoordS (hpos (c i)) (hh (c i)).1.1 w / 2),
        chartCoordU (hpos (c i)) (hh (c i)).1.1 (c (i + 1)))
    let W (i : ℕ) : E → E := Nat.rec id (fun k prev w ↦ stepMap k (prev w)) i
    have hW_at : ∀ i ≤ K, W i (c 0) = c i := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
        change stepMap i (W i (c 0)) = c (i + 1)
        rw [ih (Nat.le_of_succ_le hi)]
        have hs0 : chartCoordS (hpos (c i)) (hh (c i)).1.1 (c i) = 0 := by
          calc chartCoordS (hpos (c i)) (hh (c i)).1.1 (c i)
              = chartCoordS (hpos (c i)) (hh (c i)).1.1 (hpos (c i) (0, 0)) :=
                congrArg _ (hh (c i)).2.1.symm
            _ = 0 := by rw [chartCoordS_apply]; rfl
        simp only [stepMap, hs0, zero_div]
        have hcs : chartCoordS (hpos (c i)) (hh (c i)).1.1 (c (i + 1)) = 0 := hc_s0 i hi
        rw [← hcs]
        exact chart_apply_coords (hh (c i)).1.1 (hc_in i hi)
    have hW_cont : ∀ i ≤ K, ContinuousAt (W i) (c 0) := by
      intro i hi
      induction i with
      | zero => exact continuousAt_id
      | succ i ih =>
        have hi_lt : i < K := hi
        have hpre := ih (Nat.le_of_succ_le hi)
        have hstep_cont : ContinuousAt (stepMap i) (c i) := by
          have hc_open : Set.range (hpos (c i)) ∈ nhds (c i) :=
            (hh (c i)).1.1.isOpen_range.mem_nhds ⟨(0, 0), (hh (c i)).2.1⟩
          have hcs_cont : ContinuousAt (chartCoordS (hpos (c i)) (hh (c i)).1.1) (c i) :=
            (continuousOn_chartCoordS (hh (c i)).1.1).continuousAt hc_open
          exact (hh (c i)).1.1.continuous.continuousAt.comp
            ((realEquivEuclideanOne.continuous.continuousAt.comp
              (hcs_cont.div_const 2)).prodMk continuousAt_const)
        rw [← hW_at i (Nat.le_of_succ_le hi)] at hstep_cont
        exact hstep_cont.comp hpre
    -- For small `η > 0`, `w i = W i (α (b - η))` lies in `range (hpos (c i))` with `< 0`.
    have hW_neg : ∀ i < K, ∀ᶠ w in nhds (c 0),
        (chartCoordS (hpos (c 0)) (hh (c 0)).1.1 w < 0 →
          W i w ∈ Set.range (hpos (c i)) ∧
            chartCoordS (hpos (c i)) (hh (c i)).1.1 (W i w) < 0) := by
      intro i hi
      induction i with
      | zero =>
        have hmem : Set.range (hpos (c 0)) ∈ nhds (c 0) :=
          (hh (c 0)).1.1.isOpen_range.mem_nhds ⟨(0, 0), (hh (c 0)).2.1⟩
        exact Filter.eventually_of_mem hmem fun w hw hlt ↦ ⟨hw, hlt⟩
      | succ i ih =>
        have hi_lt : i < K := Nat.lt_of_succ_lt hi
        have hih := ih hi_lt
        let bi := chartCoordU (hpos (c i)) (hh (c i)).1.1 (c (i + 1))
        have hray_cont : Continuous (fun t : ℝ ↦ hpos (c i) (realEquivEuclideanOne t, bi)) :=
          (hh (c i)).1.1.continuous.comp (realEquivEuclideanOne.continuous.prodMk continuous_const)
        have hray0 : hpos (c i) (realEquivEuclideanOne 0, bi) = c (i + 1) := by
          rw [← hc_s0 i hi_lt]; exact chart_apply_coords (hh (c i)).1.1 (hc_in i hi_lt)
        have hopen_next : Set.range (hpos (c (i + 1))) ∈ nhds (c (i + 1)) :=
          (hh (c (i + 1))).1.1.isOpen_range.mem_nhds ⟨(0, 0), (hh (c (i + 1))).2.1⟩
        obtain ⟨δ_i, hδ_i, hray_in⟩ := Metric.mem_nhds_iff.mp
          (hray_cont.continuousAt.preimage_mem_nhds (by rwa [hray0]))
        have hcs_tend : Filter.Tendsto
            (fun w ↦ chartCoordS (hpos (c i)) (hh (c i)).1.1 (W i w)) (nhds (c 0)) (nhds 0) := by
          have hc_open : Set.range (hpos (c i)) ∈ nhds (c i) :=
            (hh (c i)).1.1.isOpen_range.mem_nhds ⟨(0, 0), (hh (c i)).2.1⟩
          have hcs0 : chartCoordS (hpos (c i)) (hh (c i)).1.1 (c i) = 0 := by
            calc chartCoordS (hpos (c i)) (hh (c i)).1.1 (c i)
                = chartCoordS (hpos (c i)) (hh (c i)).1.1 (hpos (c i) (0, 0)) :=
                  congrArg _ (hh (c i)).2.1.symm
              _ = 0 := by rw [chartCoordS_apply]; rfl
          have h1 : Filter.Tendsto (fun z ↦ chartCoordS (hpos (c i)) (hh (c i)).1.1 z)
              (nhds (W i (c 0))) (nhds 0) := by
            rw [hW_at i hi_lt.le, ← hcs0]
            exact ((continuousOn_chartCoordS (hh (c i)).1.1).continuousAt hc_open).tendsto
          exact h1.comp (hW_cont i hi_lt.le).tendsto
        have hsmall : ∀ᶠ w in nhds (c 0),
            |chartCoordS (hpos (c i)) (hh (c i)).1.1 (W i w)| < δ_i := by
          have h := hcs_tend.eventually (Metric.ball_mem_nhds 0 hδ_i)
          filter_upwards [h] with w hw
          rwa [Real.dist_eq, sub_zero] at hw
        filter_upwards [hih, hsmall] with w hprev hsm hlt0
        obtain ⟨-, hneg_i⟩ := hprev hlt0
        let r_i : ℝ := chartCoordS (hpos (c i)) (hh (c i)).1.1 (W i w) / 2
        have hr_neg : r_i < 0 := div_neg_of_neg_of_pos hneg_i two_pos
        have hr_in : ∀ t ∈ Set.Icc r_i 0,
            hpos (c i) (realEquivEuclideanOne t, bi) ∈ Set.range (hpos (c (i + 1))) :=
          fun t ht ↦ by
          apply hray_in
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos ht.2]
          rw [abs_of_neg hneg_i] at hsm
          have hr_def : r_i = chartCoordS (hpos (c i)) (hh (c i)).1.1 (W i w) / 2 := rfl
          linarith [ht.1]
        have hmem_next : stepMap i (W i w) ∈ Set.range (hpos (c (i + 1))) :=
          hr_in r_i ⟨le_rfl, hr_neg.le⟩
        have hlt_next := hinc (c i) (c (i + 1)) (hh _).1 (hh _).1 bi hr_neg hr_in
        rw [hray0] at hlt_next
        have h0_next : chartCoordS (hpos (c (i + 1))) (hh (c (i + 1))).1.1 (c (i + 1)) = 0 := by
          calc chartCoordS (hpos (c (i + 1))) (hh (c (i + 1))).1.1 (c (i + 1))
              = chartCoordS (hpos (c (i + 1))) (hh (c (i + 1))).1.1
                  (hpos (c (i + 1)) (0, 0)) := congrArg _ (hh (c (i + 1))).2.1.symm
            _ = 0 := by rw [chartCoordS_apply]; rfl
        rw [h0_next] at hlt_next
        exact ⟨hmem_next, hlt_next⟩
    -- Pick small `η > 0` for `w_0 = α (b - η)` and small `δ > 0` for `w_K = α (a + δ)`.
    have hW_all : ∀ᶠ w in nhds (c 0),
        ∀ i : Fin K, chartCoordS (hpos (c 0)) (hh (c 0)).1.1 w < 0 →
          W i.1 w ∈ Set.range (hpos (c i.1)) ∧
            chartCoordS (hpos (c i.1)) (hh (c i.1)).1.1 (W i.1 w) < 0 :=
      Filter.eventually_all.mpr (fun i ↦ hW_neg i.1 i.2)
    obtain ⟨δ_b, hδ_b, hαb_loc⟩ := hα_loc b
    have hα_tend_b : Filter.Tendsto (fun η : ℝ ↦ α (b - η)) (nhds 0) (nhds (c 0)) := by
      have h1 : Filter.Tendsto (fun η : ℝ ↦ b - η) (nhds 0) (nhds b) := by
        simpa only [sub_zero, id_eq] using
          (tendsto_const_nhds (x := b) (f := nhds (0 : ℝ))).sub (tendsto_id (x := nhds (0 : ℝ)))
      rw [hc0, ← hα_b]
      exact hα_cont.continuousAt.tendsto.comp h1
    obtain ⟨η₁, hη₁, hη₁_good⟩ := Metric.mem_nhds_iff.mp (hα_tend_b.eventually hW_all)
    let η : ℝ := min (min (η₁ / 2) (δ_b / 2)) ((b - a) / 4)
    have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by linarith [hab])
    have hw0_lt0 : chartCoordS (hpos (c 0)) (hh (c 0)).1.1 (α (b - η)) < 0 := by
      have h1 := hαb_loc (b - η) b
        (by
          rw [show b - η - b = -η by ring, abs_neg, abs_of_pos hη_pos]
          exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith))
        (by simp [hδ_b])
      have h2 := h1.2.2.1 (by linarith)
      rw [hα_b, ← hc0] at h2
      have h0 : chartCoordS (hpos (c 0)) (hh (c 0)).1.1 (c 0) = 0 := by
        calc chartCoordS (hpos (c 0)) (hh (c 0)).1.1 (c 0)
            = chartCoordS (hpos (c 0)) (hh (c 0)).1.1 (hpos (c 0) (0, 0)) :=
              congrArg _ (hh (c 0)).2.1.symm
          _ = 0 := by rw [chartCoordS_apply]; rfl
      rwa [h0] at h2
    have hW_good : ∀ i : Fin K,
        W i.1 (α (b - η)) ∈ Set.range (hpos (c i.1)) ∧
          chartCoordS (hpos (c i.1)) (hh (c i.1)).1.1 (W i.1 (α (b - η))) < 0 := by
      have hball : η ∈ Metric.ball (0 : ℝ) η₁ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη_pos]
        exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
      exact fun i ↦ hη₁_good hball i hw0_lt0
    -- Choose `δ > 0` for `w_K = α (a + δ)` on the `> 0` side of `c (K - 1)`.
    obtain ⟨δ_a, hδ_a, hαa_loc⟩ := hα_loc a
    have hray_last_cont : Continuous (fun t : ℝ ↦ hpos p (realEquivEuclideanOne t, 0)) :=
      (hh p).1.1.continuous.comp (realEquivEuclideanOne.continuous.prodMk continuous_const)
    have hray_last0 : hpos p (realEquivEuclideanOne 0, 0) = p := by
      rw [realEquivEuclideanOne_zero]; exact (hh p).2.1
    have hp_in_last : p ∈ Set.range (hpos (c (K - 1))) := by
      have h := hc_in (K - 1) (by omega)
      rwa [show K - 1 + 1 = K by omega, hcK] at h
    have hopen_last : Set.range (hpos (c (K - 1))) ∈ nhds p :=
      (hh (c (K - 1))).1.1.isOpen_range.mem_nhds hp_in_last
    obtain ⟨δ_r, hδ_r, hray_last_in⟩ := Metric.mem_nhds_iff.mp
      (hray_last_cont.continuousAt.preimage_mem_nhds (by rwa [hray_last0]))
    have hcs_a_cont : ContinuousAt
        (fun s ↦ chartCoordS (hpos p) (hh p).1.1 (α s)) a := by
      have h1 : ContinuousAt (fun z ↦ chartCoordS (hpos p) (hh p).1.1 z) (α a) := by
        rw [hα_a]
        exact (continuousOn_chartCoordS (hh p).1.1).continuousAt
          ((hh p).1.1.isOpen_range.mem_nhds ⟨(0, 0), (hh p).2.1⟩)
      exact h1.comp hα_cont.continuousAt
    have hcs_a0 : chartCoordS (hpos p) (hh p).1.1 (α a) = 0 := by
      rw [hα_a]
      calc chartCoordS (hpos p) (hh p).1.1 p
          = chartCoordS (hpos p) (hh p).1.1 (hpos p (0, 0)) := congrArg _ (hh p).2.1.symm
        _ = 0 := by rw [chartCoordS_apply]; rfl
    obtain ⟨δ_s, hδ_s, hcs_a_small⟩ := Metric.continuousAt_iff.mp hcs_a_cont δ_r hδ_r
    let δ : ℝ := min (min (δ_a / 2) (δ_s / 2)) ((b - a) / 4)
    have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by linarith [hab])
    have hwK_spec : α (a + δ) ∈ Set.range (hpos (c (K - 1))) ∧
        0 < chartCoordS (hpos (c (K - 1))) (hh (c (K - 1))).1.1 (α (a + δ)) := by
      have hloc := hαa_loc a (a + δ) (by simp [hδ_a])
        (by rw [show a + δ - a = δ by ring, abs_of_pos hδ_pos]
            exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith))
      rw [hα_a] at hloc
      let t_pos : ℝ := chartCoordS (hpos p) (hh p).1.1 (α (a + δ))
      have ht_pos : 0 < t_pos := by
        have h := hloc.2.2.1 (by linarith)
        have h0 : chartCoordS (hpos p) (hh p).1.1 p = 0 := by
          calc chartCoordS (hpos p) (hh p).1.1 p
              = chartCoordS (hpos p) (hh p).1.1 (hpos p (0, 0)) := congrArg _ (hh p).2.1.symm
            _ = 0 := by rw [chartCoordS_apply]; rfl
        rwa [h0] at h
      have ht_lt : t_pos < δ_r := by
        have hd : dist (a + δ) a < δ_s := by
          rw [Real.dist_eq, show a + δ - a = δ by ring, abs_of_pos hδ_pos]
          exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
        have h1 := hcs_a_small hd
        rw [hcs_a0, Real.dist_eq, sub_zero, abs_of_pos ht_pos] at h1
        exact h1
      have hseg_in : ∀ t ∈ Set.Icc 0 t_pos,
          hpos p (realEquivEuclideanOne t, 0) ∈ Set.range (hpos (c (K - 1))) := fun t ht ↦
        hray_last_in (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
                         exact lt_of_le_of_lt ht.2 ht_lt)
      have hα_eq : α (a + δ) = hpos p (realEquivEuclideanOne t_pos, 0) := by
        have h := (hαa_loc (a + δ) a (by
            rw [show a + δ - a = δ by ring, abs_of_pos hδ_pos]
            exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith))
          (by simp [hδ_a])).2.2.2
        rwa [hα_a] at h
      have hlt_last := hinc p (c (K - 1)) (hh p).1 (hh _).1 0 ht_pos hseg_in
      rw [hray_last0, ← hα_eq] at hlt_last
      have hp_0 : chartCoordS (hpos (c (K - 1))) (hh (c (K - 1))).1.1 p = 0 := by
        have h := hc_s0 (K - 1) (by omega)
        rwa [show K - 1 + 1 = K by omega, hcK] at h
      rw [hp_0] at hlt_last
      exact ⟨by rw [hα_eq]; exact hseg_in t_pos ⟨ht_pos.le, le_rfl⟩, hlt_last⟩
    -- Step 4: Concatenate the `K + 1` positively transverse segments into a loop `γ`.
    let wPt (i : ℕ) : E := if i < K then W i (α (b - η)) else α (a + δ)
    let seg (i : ℕ) (τ : ℝ) : E :=
      if i < K then
        segChart (hpos (c i)) (hh (c i)).1.1 (wPt i) (wPt (i + 1)) τ
      else
        α ((1 - τ) * (a + δ) + τ * (b - η))
    have hseg_0 : ∀ i ≤ K, seg i 0 = wPt i := fun i hi ↦ by
      simp only [seg]
      split_ifs with hlt
      · exact segChart_zero (hh (c i)).1.1
          (by simp only [wPt, hlt, ite_true]; exact (hW_good ⟨i, hlt⟩).1)
      · have hiK : i = K := by omega
        subst hiK
        simp only [wPt, Nat.lt_irrefl, ite_false, sub_zero, one_mul, zero_mul, add_zero]
    have hseg_1 : ∀ i ≤ K, seg i 1 = if i < K then wPt (i + 1) else wPt 0 := fun i hi ↦ by
      simp only [seg]
      split_ifs with hlt
      · apply segChart_one (hh (c i)).1.1
        by_cases hlt1 : i + 1 < K
        · simp only [wPt, hlt1, ite_true]
          exact ⟨_, rfl⟩
        · have hiK : i = K - 1 := by omega
          simp only [wPt, hlt1, ite_false]
          rw [hiK]
          exact hwK_spec.1
      · simp only [wPt, show 0 < K by omega, ite_true, sub_self, zero_mul, one_mul, zero_add]
        rfl
    have hseg_cont : ∀ i : ℕ, Continuous (seg i) := fun i ↦ by
      simp only [seg]
      split_ifs
      · exact continuous_segChart (hh (c i)).1.1 _ _
      · exact hα_cont.comp (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const))
    have hseg_mono_in_ci : ∀ (i : ℕ) (hi : i < K),
        StrictMono (fun τ ↦ chartCoordS (hpos (c i)) (hh (c i)).1.1 (seg i τ)) :=
      fun i hi ↦ by
      have hlt : chartCoordS (hpos (c i)) (hh (c i)).1.1 (wPt i) <
          chartCoordS (hpos (c i)) (hh (c i)).1.1 (wPt (i + 1)) := by
        simp only [wPt, hi, ite_true]
        split_ifs with hlt1
        · have hneg := (hW_good ⟨i, hi⟩).2
          change chartCoordS (hpos (c i)) (hh (c i)).1.1 (W i (α (b - η))) <
            chartCoordS (hpos (c i)) (hh (c i)).1.1 (stepMap i (W i (α (b - η))))
          simp only [stepMap, chartCoordS_apply, realEquivEuclideanOne_apply]
          linarith
        · have hiK : i = K - 1 := by omega
          have hneg := (hW_good ⟨i, hi⟩).2
          have hpos' := hwK_spec.2
          rw [← hiK] at hpos'
          exact hneg.trans hpos'
      intro τ₁ τ₂ hτ
      simp only [seg, hi, ite_true, chartCoordS_segChart]
      nlinarith
    have hseg_loc : ∀ (i : ℕ) (hi : i ≤ K) (τ₀ : ℝ),
        ∃ δ_τ > 0,
          ∀ τ₁ τ₂ : ℝ, |τ₁ - τ₀| < δ_τ → |τ₂ - τ₀| < δ_τ →
          seg i τ₁ ∈ Set.range (hpos (seg i τ₀)) ∧
          seg i τ₂ ∈ Set.range (hpos (seg i τ₀)) ∧
          (τ₁ < τ₂ → chartCoordS (hpos (seg i τ₀)) (hh (seg i τ₀)).1.1 (seg i τ₁) <
            chartCoordS (hpos (seg i τ₀)) (hh (seg i τ₀)).1.1 (seg i τ₂)) := by
      intro i hi τ₀
      by_cases hlt : i < K
      · obtain ⟨η_b, hη_b, ρ_b, hρ_b, -, hball_b, hbox_b⟩ :=
          exists_convexBox_ball hr₀ hpos hh (seg i τ₀)
        have hmem_ci : seg i τ₀ ∈ Set.range (hpos (c i)) := by
          simp only [seg, hlt, ite_true]; exact ⟨_, rfl⟩
        obtain ⟨ρ_c, hρ_c, hball_ci⟩ :=
          Metric.isOpen_iff.mp (hh (c i)).1.1.isOpen_range _ hmem_ci
        -- Shrink box around `seg i τ₀` inside `range (hpos (c i))`.
        have hpre_open : IsOpen (hpos (seg i τ₀) ⁻¹' Set.range (hpos (c i))) :=
          (hh (c i)).1.1.isOpen_range.preimage (hh (seg i τ₀)).1.1.continuous
        obtain ⟨η_s, hη_s, hη_sub⟩ := Metric.isOpen_iff.mp hpre_open (0, 0) (by
          rw [Set.mem_preimage, (hh (seg i τ₀)).2.1]; exact hmem_ci)
        let box_s := hpos (seg i τ₀) '' (Metric.ball 0 η_s ×ˢ Metric.ball 0 η_s)
        have hbox_s_sub : box_s ⊆ Set.range (hpos (c i)) := by
          rintro _ ⟨⟨u1, u2⟩, ⟨hu1, hu2⟩, rfl⟩
          exact hη_sub (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hu1 hu2)
        have hbox_s_open : IsOpen box_s :=
          (hh (seg i τ₀)).1.1.isOpenMap _ (Metric.isOpen_ball.prod Metric.isOpen_ball)
        have h0_in : seg i τ₀ ∈ box_s :=
          ⟨(0, 0), ⟨Metric.mem_ball_self hη_s, Metric.mem_ball_self hη_s⟩,
            (hh (seg i τ₀)).2.1⟩
        obtain ⟨δ_τ, hδ_τ, hseg_in_box⟩ := Metric.mem_nhds_iff.mp
          ((hseg_cont i).continuousAt.preimage_mem_nhds (hbox_s_open.mem_nhds h0_in))
        refine ⟨δ_τ, hδ_τ, fun τ₁ τ₂ h1 h2 ↦ ?_⟩
        have hb1 : seg i τ₁ ∈ box_s :=
          hseg_in_box (by rw [Metric.mem_ball, Real.dist_eq]; exact h1)
        have hb2 : seg i τ₂ ∈ box_s :=
          hseg_in_box (by rw [Metric.mem_ball, Real.dist_eq]; exact h2)
        refine ⟨Set.image_subset_range _ _ hb1, Set.image_subset_range _ _ hb2, fun hτ ↦ ?_⟩
        exact (chartCoordS_lt_iff_of_convexBox hpos (fun w ↦ (hh w).1) hinc
          hbox_s_sub hb1 hb2).mpr (hseg_mono_in_ci i hlt hτ)
      · let s₀ : ℝ := (1 - τ₀) * (a + δ) + τ₀ * (b - η)
        have hgap : 0 < (b - η) - (a + δ) := by
          have h1 : η ≤ (b - a) / 4 := min_le_right _ _
          have h2 : δ ≤ (b - a) / 4 := min_le_right _ _
          linarith [hab]
        obtain ⟨δ_s0, hδ_s0, hloc_s0⟩ := hα_loc s₀
        refine ⟨δ_s0 / ((b - η) - (a + δ)), div_pos hδ_s0 hgap,
          fun τ₁ τ₂ h1 h2 ↦ ?_⟩
        have hs1 : |((1 - τ₁) * (a + δ) + τ₁ * (b - η)) - s₀| < δ_s0 := by
          have heq : ((1 - τ₁) * (a + δ) + τ₁ * (b - η)) - s₀ =
              (τ₁ - τ₀) * ((b - η) - (a + δ)) := by
            simp only [s₀]; ring
          rw [heq, abs_mul, abs_of_pos hgap]
          exact (lt_div_iff₀ hgap).mp h1
        have hs2 : |((1 - τ₂) * (a + δ) + τ₂ * (b - η)) - s₀| < δ_s0 := by
          have heq : ((1 - τ₂) * (a + δ) + τ₂ * (b - η)) - s₀ =
              (τ₂ - τ₀) * ((b - η) - (a + δ)) := by
            simp only [s₀]; ring
          rw [heq, abs_mul, abs_of_pos hgap]
          exact (lt_div_iff₀ hgap).mp h2
        have hres := hloc_s0 _ _ hs1 hs2
        simp only [seg, hlt, ite_false]
        exact ⟨hres.1, hres.2.1, fun hτ ↦ hres.2.2.1 (by nlinarith)⟩
    obtain ⟨γ, hγ_cont, hγ_closed, hγ_pos⟩ :=
      exists_posTransverse_loop_of_chain hr₀ hpos hh K seg hseg_cont
        (fun i hi ↦ by rw [hseg_1 i (by omega), hseg_0 (i + 1) (by omega)]; simp [hi])
        (by rw [hseg_1 K le_rfl, hseg_0 0 (Nat.zero_le K)]; simp) hseg_loc
    exact not_exists_posTransverse_loop hlam hε hr₀ hcon_u hpos hh hinc
      γ hγ_cont hγ_closed hγ_pos
  have hne_e : e_s ⟨z₁, hz₁.1⟩ ≠ e_s ⟨z₂, hz₂.1⟩ := fun heq ↦
    hne (congrArg Subtype.val (e_s.injective heq))
  rcases lt_or_gt_of_ne hne_e with hlt | hgt
  · exact hord z₁ z₂ hz₁ hz₂ hlt
  · exact hord z₂ z₁ hz₂ hz₁ hgt

/-- **Single-plaque cutout for `W^u`**: an unstable leaf meets the range of any product chart
`hpos c` in at most one horizontal `W^u`-plaque. -/
theorem unstableSet_inter_range_chart_eq_plaque {E : Type*} [MetricSpace E]
    [SimplyConnectedSpace E] {u : ℕ} {f : E ≃ₜ E} {lam ε r₀ : ℝ}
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
    {x c q : E} (hq_mem : q ∈ unstableSet f x) (hq_in : q ∈ Set.range (hpos c)) :
    unstableSet f x ∩ Set.range (hpos c) = localUnstableSet f ε q ∩ Set.range (hpos c) := by
  ext w
  constructor
  · rintro ⟨hw_mem, hw_in⟩
    refine ⟨?_, hw_in⟩
    let z : E := hpos c (realEquivEuclideanOne (chartCoordS (hpos c) (hh c).1.1 q),
      chartCoordU (hpos c) (hh c).1.1 w)
    have hz_u : z ∈ localUnstableSet f ε q :=
      (mem_localUnstableSet_iff_chartCoordS_eq (hh c).1 hq_in ⟨_, rfl⟩).mpr (by
        simp only [chartCoordS_apply, realEquivEuclideanOne_apply])
    have hz_s : z ∈ localStableSet f ε w :=
      (mem_localStableSet_iff_chartCoordU_eq (hh c).1 hw_in ⟨_, rfl⟩).mpr (by
        simp only [chartCoordU_apply])
    have hzw : z = w :=
      subsingleton_stableSet_inter_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc w x
        ⟨localStableSet_subset_stableSet_of_exp hlam hcon_s w hz_s,
          mem_unstableSet_trans hq_mem
            (localUnstableSet_subset_unstableSet_of_exp hlam hcon_u q hz_u)⟩
        ⟨mem_stableSet_self f w, hw_mem⟩
    rwa [← hzw]
  · rintro ⟨hw_loc, hw_in⟩
    exact ⟨mem_unstableSet_trans hq_mem
      (localUnstableSet_subset_unstableSet_of_exp hlam hcon_u q hw_loc), hw_in⟩

/-- **Single-plaque cutout for `W^s`**: a stable leaf meets the range of any product chart
`hpos c` in at most one vertical `W^s`-plaque. -/
theorem stableSet_inter_range_chart_eq_plaque {E : Type*} [MetricSpace E]
    [SimplyConnectedSpace E] {u : ℕ} {f : E ≃ₜ E} {lam ε r₀ : ℝ}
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
    {x c q : E} (hq_mem : q ∈ stableSet f x) (hq_in : q ∈ Set.range (hpos c)) :
    stableSet f x ∩ Set.range (hpos c) = localStableSet f ε q ∩ Set.range (hpos c) := by
  ext w
  constructor
  · rintro ⟨hw_mem, hw_in⟩
    refine ⟨?_, hw_in⟩
    let z : E := hpos c (realEquivEuclideanOne (chartCoordS (hpos c) (hh c).1.1 w),
      chartCoordU (hpos c) (hh c).1.1 q)
    have hz_s : z ∈ localStableSet f ε q :=
      (mem_localStableSet_iff_chartCoordU_eq (hh c).1 hq_in ⟨_, rfl⟩).mpr (by
        simp only [chartCoordU_apply])
    have hz_u : z ∈ localUnstableSet f ε w :=
      (mem_localUnstableSet_iff_chartCoordS_eq (hh c).1 hw_in ⟨_, rfl⟩).mpr (by
        simp only [chartCoordS_apply, realEquivEuclideanOne_apply])
    have hzw : z = w :=
      subsingleton_stableSet_inter_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc x w
        ⟨mem_stableSet_trans hq_mem (localStableSet_subset_stableSet_of_exp hlam hcon_s q hz_s),
          localUnstableSet_subset_unstableSet_of_exp hlam hcon_u w hz_u⟩
        ⟨hw_mem, mem_unstableSet_self f w⟩
    rwa [← hzw]
  · rintro ⟨hw_loc, hw_in⟩
    exact ⟨mem_stableSet_trans hq_mem
      (localStableSet_subset_stableSet_of_exp hlam hcon_s q hw_loc), hw_in⟩

/-- Every unstable leaf `W^u(f, x)` is a closed subset of `E`. -/
theorem isClosed_unstableSet {E : Type*} [MetricSpace E] [SimplyConnectedSpace E]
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
    (x : E) :
    IsClosed (unstableSet f x) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro c hc
  by_cases hinter : (unstableSet f x ∩ Set.range (hpos c)).Nonempty
  · obtain ⟨q, hq_mem, hq_in⟩ := hinter
    let V : Set E := Set.range (hpos c) ∩
      chartCoordS (hpos c) (hh c).1.1 ⁻¹' {chartCoordS (hpos c) (hh c).1.1 q}ᶜ
    have hV_open : IsOpen V :=
      (continuousOn_chartCoordS (hh c).1.1).isOpen_inter_preimage
        (hh c).1.1.isOpen_range isClosed_singleton.isOpen_compl
    have hc_in : c ∈ Set.range (hpos c) := ⟨(0, 0), (hh c).2.1⟩
    have hcut := unstableSet_inter_range_chart_eq_plaque hlam hε hr₀ hcon_s hcon_u hpos hh hinc
      hq_mem hq_in
    refine ⟨V, ?_, hV_open, ⟨hc_in, fun heq ↦ hc ?_⟩⟩
    · intro w hw hwu
      have h1 : w ∈ localUnstableSet f ε q ∩ Set.range (hpos c) := by
        rw [← hcut]; exact ⟨hwu, hw.1⟩
      exact hw.2 ((mem_localUnstableSet_iff_chartCoordS_eq (hh c).1 hq_in hw.1).mp h1.1).symm
    · have h1 : c ∈ localUnstableSet f ε q :=
        (mem_localUnstableSet_iff_chartCoordS_eq (hh c).1 hq_in hc_in).mpr heq.symm
      exact mem_unstableSet_trans hq_mem
        (localUnstableSet_subset_unstableSet_of_exp hlam hcon_u q h1)
  · refine ⟨Set.range (hpos c), fun w hw hwu ↦ hinter ⟨w, hwu, hw⟩,
      (hh c).1.1.isOpen_range, ⟨(0, 0), (hh c).2.1⟩⟩

/-- Every stable leaf `W^s(f, x)` is a closed subset of `E`. -/
theorem isClosed_stableSet {E : Type*} [MetricSpace E] [SimplyConnectedSpace E]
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
    (x : E) :
    IsClosed (stableSet f x) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro c hc
  by_cases hinter : (stableSet f x ∩ Set.range (hpos c)).Nonempty
  · obtain ⟨q, hq_mem, hq_in⟩ := hinter
    let V : Set E := Set.range (hpos c) ∩
      chartCoordU (hpos c) (hh c).1.1 ⁻¹' {chartCoordU (hpos c) (hh c).1.1 q}ᶜ
    have hV_open : IsOpen V :=
      (continuousOn_chartCoordU (hh c).1.1).isOpen_inter_preimage
        (hh c).1.1.isOpen_range isClosed_singleton.isOpen_compl
    have hc_in : c ∈ Set.range (hpos c) := ⟨(0, 0), (hh c).2.1⟩
    have hcut := stableSet_inter_range_chart_eq_plaque hlam hε hr₀ hcon_s hcon_u hpos hh hinc
      hq_mem hq_in
    refine ⟨V, ?_, hV_open, ⟨hc_in, fun heq ↦ hc ?_⟩⟩
    · intro w hw hws
      have h1 : w ∈ localStableSet f ε q ∩ Set.range (hpos c) := by
        rw [← hcut]; exact ⟨hws, hw.1⟩
      exact hw.2 ((mem_localStableSet_iff_chartCoordU_eq (hh c).1 hq_in hw.1).mp h1.1).symm
    · have h1 : c ∈ localStableSet f ε q :=
        (mem_localStableSet_iff_chartCoordU_eq (hh c).1 hq_in hc_in).mpr heq.symm
      exact mem_stableSet_trans hq_mem
        (localStableSet_subset_stableSet_of_exp hlam hcon_s q h1)
  · refine ⟨Set.range (hpos c), fun w hw hws ↦ hinter ⟨w, hws, hw⟩,
      (hh c).1.1.isOpen_range, ⟨(0, 0), (hh c).2.1⟩⟩

/-- The intrinsic leaf topology on `W^s(f, x)` agrees with the subspace topology inherited from `E`,
giving a globally positively oriented homeomorphism `↥(stableSet f x) ≃ₜ ℝ`. -/
theorem exists_positively_oriented_stableSet_homeomorph_real {E : Type*} [MetricSpace E]
    [SimplyConnectedSpace E] {u : ℕ} {f : E ≃ₜ E} {lam ε r₀ : ℝ}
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
    (x : E) :
    ∃ e : ↥(stableSet f x) ≃ₜ ℝ,
      ∀ (q : E) (hq : q ∈ stableSet f x),
        StrictMono (fun t : ℝ ↦ e ⟨hpos q (realEquivEuclideanOne t, 0),
          mem_stableSet_trans hq (localStableSet_subset_stableSet_of_exp hlam hcon_s q (by
            have h1 : hpos q (realEquivEuclideanOne t, 0) ∈ hpos q '' (Set.univ ×ˢ {0}) :=
              ⟨(realEquivEuclideanOne t, 0), ⟨Set.mem_univ _, rfl⟩, rfl⟩
            rw [((hh q).1.2 0 0).1, (hh q).2.1] at h1; exact h1.1))⟩) := by
  let tS := stableLeafTopology hpos (localStableSet_subset_stableSet_of_exp hlam hcon_s)
    (fun a ↦ ⟨(hh a).1, (hh a).2.1⟩) x
  obtain ⟨e₀, hval_cont, hmono⟩ :=
    exists_positively_oriented_stableLeaf_homeomorph_real hlam hε hr₀ hcon_s hpos hh hinc x
  obtain ⟨_, _, hpl_open⟩ :=
    exists_stableLeaf_homeomorph_euclideanSpace hlam hε hr₀ hcon_s hpos hh x
  have ht_eq : tS = instTopologicalSpaceSubtype := by
    apply le_antisymm
    · exact continuous_iff_le_induced.mp hval_cont
    · rw [← @continuous_id_iff_le ↥(stableSet f x) instTopologicalSpaceSubtype tS,
        @continuous_iff_continuousAt _ _ instTopologicalSpaceSubtype tS]
      intro q
      let ι : EuclideanSpace ℝ (Fin 1) → ↥(stableSet f x) := fun a ↦
        ⟨hpos q.1 (a, 0), mem_stableSet_trans q.2
          (localStableSet_subset_stableSet_of_exp hlam hcon_s q.1 (by
            have h1 : hpos q.1 (a, 0) ∈ hpos q.1 '' (Set.univ ×ˢ {0}) :=
              ⟨(a, 0), ⟨Set.mem_univ _, rfl⟩, rfl⟩
            rw [((hh q.1).1.2 0 0).1, (hh q.1).2.1] at h1; exact h1.1))⟩
      let g : ↥(stableSet f x) → ↥(stableSet f x) :=
        fun w ↦ ι (realEquivEuclideanOne (chartCoordS (hpos q.1) (hh q.1).1.1 w.1))
      have hV_open : @IsOpen ↥(stableSet f x) instTopologicalSpaceSubtype
          ((Subtype.val : ↥(stableSet f x) → E) ⁻¹' Set.range (hpos q.1)) :=
        @IsOpen.preimage _ _ instTopologicalSpaceSubtype _ Subtype.val
          continuous_subtype_val _ (hh q.1).1.1.isOpen_range
      have hq_in : q.1 ∈ Set.range (hpos q.1) := ⟨(0, 0), (hh q.1).2.1⟩
      have hcs_cont : @ContinuousAt ↥(stableSet f x) ℝ instTopologicalSpaceSubtype _
          (fun w : ↥(stableSet f x) ↦ chartCoordS (hpos q.1) (hh q.1).1.1 w.1) q :=
        @ContinuousAt.comp ↥(stableSet f x) E ℝ instTopologicalSpaceSubtype _ _ _ _ _
          ((continuousOn_chartCoordS (hh q.1).1.1).continuousAt
            ((hh q.1).1.1.isOpen_range.mem_nhds hq_in))
          (@Continuous.continuousAt _ _ instTopologicalSpaceSubtype _ _ _ continuous_subtype_val)
      have hg_cont : @ContinuousAt ↥(stableSet f x) ↥(stableSet f x)
          instTopologicalSpaceSubtype tS g q :=
        @ContinuousAt.comp _ _ _ instTopologicalSpaceSubtype _ tS _ _ _
          (hpl_open q.1 q.2).continuous.continuousAt
          (@ContinuousAt.comp _ _ _ instTopologicalSpaceSubtype _ _ _ _ _
            realEquivEuclideanOne.continuous.continuousAt hcs_cont)
      have hcut := stableSet_inter_range_chart_eq_plaque hlam hε hr₀ hcon_s hcon_u hpos hh hinc
        q.2 hq_in
      have hev : g =ᶠ[@nhds ↥(stableSet f x) instTopologicalSpaceSubtype q] id :=
        Filter.eventually_of_mem
          (@IsOpen.mem_nhds _ instTopologicalSpaceSubtype _ _ hV_open hq_in) (fun w hw ↦ by
          apply Subtype.ext
          have hw_loc : w.1 ∈ localStableSet f ε q.1 := by
            have h1 : w.1 ∈ localStableSet f ε q.1 ∩ Set.range (hpos q.1) := by
              rw [← hcut]; exact ⟨w.2, hw⟩
            exact h1.1
          have hu0 : chartCoordU (hpos q.1) (hh q.1).1.1 w.1 = 0 := by
            have h1 := (mem_localStableSet_iff_chartCoordU_eq (hh q.1).1 hq_in hw).mp hw_loc
            have hq0 : chartCoordU (hpos q.1) (hh q.1).1.1 q.1 = 0 := by
              calc chartCoordU (hpos q.1) (hh q.1).1.1 q.1
                  = chartCoordU (hpos q.1) (hh q.1).1.1 (hpos q.1 (0, 0)) :=
                    congrArg _ (hh q.1).2.1.symm
                _ = 0 := by rw [chartCoordU_apply]
            exact h1.symm.trans hq0
          change hpos q.1 (realEquivEuclideanOne (chartCoordS (hpos q.1) (hh q.1).1.1 w.1), 0) = w.1
          calc hpos q.1 (realEquivEuclideanOne (chartCoordS (hpos q.1) (hh q.1).1.1 w.1), 0)
              = hpos q.1 (realEquivEuclideanOne (chartCoordS (hpos q.1) (hh q.1).1.1 w.1),
                  chartCoordU (hpos q.1) (hh q.1).1.1 w.1) := by rw [hu0]
            _ = w.1 := chart_apply_coords (hh q.1).1.1 hw)
      exact @ContinuousAt.congr _ _ instTopologicalSpaceSubtype tS _ _ _ hg_cont hev
  let e : @Homeomorph ↥(stableSet f x) ℝ instTopologicalSpaceSubtype _ :=
    @Homeomorph.mk ↥(stableSet f x) ℝ instTopologicalSpaceSubtype _ e₀.toEquiv
      (ht_eq ▸ e₀.continuous_toFun) (ht_eq ▸ e₀.continuous_invFun)
  exact ⟨e, hmono⟩

/-- The intrinsic leaf topology on `W^u(f, x)` agrees with the subspace topology inherited from `E`,
giving a homeomorphism `↥(unstableSet f x) ≃ₜ EuclideanSpace ℝ (Fin u)`. -/
theorem exists_unstableSet_homeomorph_euclideanSpace {E : Type*} [MetricSpace E]
    [SimplyConnectedSpace E] {u : ℕ} {f : E ≃ₜ E} {lam ε r₀ : ℝ}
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
    (x : E) :
    Nonempty (↥(unstableSet f x) ≃ₜ EuclideanSpace ℝ (Fin u)) := by
  let tU := unstableLeafTopology hpos (localUnstableSet_subset_unstableSet_of_exp hlam hcon_u)
    (fun a ↦ ⟨(hh a).1, (hh a).2.1⟩) x
  obtain ⟨⟨e₀⟩, hval_cont, hpl_open⟩ :=
    exists_unstableLeaf_homeomorph_euclideanSpace hlam hε hr₀ hcon_u hpos hh x
  have ht_eq : tU = instTopologicalSpaceSubtype := by
    apply le_antisymm
    · exact continuous_iff_le_induced.mp hval_cont
    · rw [← @continuous_id_iff_le ↥(unstableSet f x) instTopologicalSpaceSubtype tU,
        @continuous_iff_continuousAt _ _ instTopologicalSpaceSubtype tU]
      intro q
      let ι : EuclideanSpace ℝ (Fin u) → ↥(unstableSet f x) := fun b ↦
        ⟨hpos q.1 (0, b), mem_unstableSet_trans q.2
          (localUnstableSet_subset_unstableSet_of_exp hlam hcon_u q.1 (by
            have h1 : hpos q.1 (0, b) ∈ hpos q.1 '' ({0} ×ˢ Set.univ) :=
              ⟨(0, b), ⟨rfl, Set.mem_univ _⟩, rfl⟩
            rw [((hh q.1).1.2 0 0).2, (hh q.1).2.1] at h1; exact h1.1))⟩
      let g : ↥(unstableSet f x) → ↥(unstableSet f x) :=
        fun w ↦ ι (chartCoordU (hpos q.1) (hh q.1).1.1 w.1)
      have hV_open : @IsOpen ↥(unstableSet f x) instTopologicalSpaceSubtype
          ((Subtype.val : ↥(unstableSet f x) → E) ⁻¹' Set.range (hpos q.1)) :=
        @IsOpen.preimage _ _ instTopologicalSpaceSubtype _ Subtype.val
          continuous_subtype_val _ (hh q.1).1.1.isOpen_range
      have hq_in : q.1 ∈ Set.range (hpos q.1) := ⟨(0, 0), (hh q.1).2.1⟩
      have hcu_cont : @ContinuousAt ↥(unstableSet f x) (EuclideanSpace ℝ (Fin u))
          instTopologicalSpaceSubtype _
          (fun w : ↥(unstableSet f x) ↦ chartCoordU (hpos q.1) (hh q.1).1.1 w.1) q :=
        @ContinuousAt.comp ↥(unstableSet f x) E _ instTopologicalSpaceSubtype _ _ _ _ _
          ((continuousOn_chartCoordU (hh q.1).1.1).continuousAt
            ((hh q.1).1.1.isOpen_range.mem_nhds hq_in))
          (@Continuous.continuousAt _ _ instTopologicalSpaceSubtype _ _ _ continuous_subtype_val)
      have hg_cont : @ContinuousAt ↥(unstableSet f x) ↥(unstableSet f x)
          instTopologicalSpaceSubtype tU g q :=
        @ContinuousAt.comp _ _ _ instTopologicalSpaceSubtype _ tU _ _ _
          (hpl_open q.1 q.2).continuous.continuousAt hcu_cont
      have hcut := unstableSet_inter_range_chart_eq_plaque hlam hε hr₀ hcon_s hcon_u hpos hh hinc
        q.2 hq_in
      have hev : g =ᶠ[@nhds ↥(unstableSet f x) instTopologicalSpaceSubtype q] id :=
        Filter.eventually_of_mem
          (@IsOpen.mem_nhds _ instTopologicalSpaceSubtype _ _ hV_open hq_in) (fun w hw ↦ by
          apply Subtype.ext
          have hw_loc : w.1 ∈ localUnstableSet f ε q.1 := by
            have h1 : w.1 ∈ localUnstableSet f ε q.1 ∩ Set.range (hpos q.1) := by
              rw [← hcut]; exact ⟨w.2, hw⟩
            exact h1.1
          have hs0 : chartCoordS (hpos q.1) (hh q.1).1.1 w.1 = 0 := by
            have h1 := (mem_localUnstableSet_iff_chartCoordS_eq (hh q.1).1 hq_in hw).mp hw_loc
            have hq0 : chartCoordS (hpos q.1) (hh q.1).1.1 q.1 = 0 := by
              calc chartCoordS (hpos q.1) (hh q.1).1.1 q.1
                  = chartCoordS (hpos q.1) (hh q.1).1.1 (hpos q.1 (0, 0)) :=
                    congrArg _ (hh q.1).2.1.symm
                _ = 0 := by rw [chartCoordS_apply]; rfl
            exact h1.symm.trans hq0
          change hpos q.1 (0, chartCoordU (hpos q.1) (hh q.1).1.1 w.1) = w.1
          have h2 := chart_apply_coords (hh q.1).1.1 hw
          rw [hs0, realEquivEuclideanOne_zero] at h2
          exact h2)
      exact @ContinuousAt.congr _ _ instTopologicalSpaceSubtype tU _ _ _ hg_cont hev
  exact ⟨@Homeomorph.mk ↥(unstableSet f x) (EuclideanSpace ℝ (Fin u))
    instTopologicalSpaceSubtype _ e₀.toEquiv
    (ht_eq ▸ e₀.continuous_toFun) (ht_eq ▸ e₀.continuous_invFun)⟩

end LeafTransversalityConsequences

end Dynamics
