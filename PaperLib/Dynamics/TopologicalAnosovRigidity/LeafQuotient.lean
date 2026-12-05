module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.LeafOrder
public import PaperLib.Dynamics.TopologicalAnosovRigidity.CoverDynamics
public import PaperLib.Dynamics.TopologicalAnosovRigidity.CoverMetric
public import PaperLib.Dynamics.TopologicalAnosovRigidity.LocalProduct.Basic
public import PaperLib.Algebra.Order.OrderedGroup

/-!
# Leaf Quotient, Orientation-Preserving Deck Group, and Global Intersection under Hausdorffness

Establishes the orientation-preserving deck subgroup `Γ⁺ ≤ deck P` of index at most `2`,
cocompactness of `Γ⁺` on the universal cover `E`, existence of periodic points from two-sided
expansivity and shadowing on compact `M`, fixed points in `H`-invariant unstable leaves via
backward contraction, and the reduction from Hausdorffness of the unstable leaf space
`E / W^u(F)` to global intersection `∀ x y : E, (W^s(F, x) ∩ W^u(F, y)).Nonempty`.
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric Set Topology

/-! ### 1. Deck and iterate invariance of foliations and half-space orientation -/

section LeafPreservingOrientation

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

/-- Any homeomorphism `φ : E ≃ₜ E` preserving both the stable and unstable foliations either
globally preserves both half-spaces (and `LeafLt`) or globally swaps them (reversing `LeafLt`). -/
theorem leafPreserving_halfSpaces_dichotomy (φ : E ≃ₜ E)
    (_hφ_s : ∀ a b : E, b ∈ stableSet f a ↔ φ b ∈ stableSet f (φ a))
    (hφ_u : ∀ a b : E, b ∈ unstableSet f a ↔ φ b ∈ unstableSet f (φ a)) :
    (∀ y : E, φ '' unstableHalfPos f hpos y = unstableHalfPos f hpos (φ y) ∧
        φ '' unstableHalfNeg f hpos y = unstableHalfNeg f hpos (φ y)) ∨
    (∀ y : E, φ '' unstableHalfPos f hpos y = unstableHalfNeg f hpos (φ y) ∧
        φ '' unstableHalfNeg f hpos y = unstableHalfPos f hpos (φ y)) := by
  have himg_u : ∀ y : E, φ '' unstableSet f y = unstableSet f (φ y) := fun y ↦ by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩; exact (hφ_u y z).mp hz
    · intro hw
      refine ⟨φ.symm w, (hφ_u y (φ.symm w)).mpr ?_, φ.apply_symm_apply w⟩
      rwa [φ.apply_symm_apply]
  have hpt : ∀ y : E,
      (φ '' unstableHalfPos f hpos y = unstableHalfPos f hpos (φ y) ∧
        φ '' unstableHalfNeg f hpos y = unstableHalfNeg f hpos (φ y)) ∨
      (φ '' unstableHalfPos f hpos y = unstableHalfNeg f hpos (φ y) ∧
        φ '' unstableHalfNeg f hpos y = unstableHalfPos f hpos (φ y)) := fun y ↦ by
    have hsy := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc y
    have hsφ := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc (φ y)
    have himg_compl : φ '' (unstableSet f y)ᶜ = (unstableSet f (φ y))ᶜ := by
      rw [← himg_u y, Set.image_compl_eq φ.bijective]
    have hunion : φ '' unstableHalfNeg f hpos y ∪ φ '' unstableHalfPos f hpos y =
        (unstableSet f (φ y))ᶜ := by
      rw [← Set.image_union, hsy.2.2.2.2.2.1, himg_compl]
    have hdisj : Disjoint (φ '' unstableHalfNeg f hpos y) (φ '' unstableHalfPos f hpos y) :=
      Set.disjoint_image_of_injective φ.injective hsy.2.2.2.2.1
    have hpc_pos : IsPreconnected (φ '' unstableHalfPos f hpos y) :=
      hsy.2.2.2.1.isConnected.isPreconnected.image φ φ.continuous.continuousOn
    have hpc_neg : IsPreconnected (φ '' unstableHalfNeg f hpos y) :=
      hsy.2.2.1.isConnected.isPreconnected.image φ φ.continuous.continuousOn
    have hsub_pos : φ '' unstableHalfPos f hpos y ⊆
        unstableHalfNeg f hpos (φ y) ∪ unstableHalfPos f hpos (φ y) := by
      rw [hsφ.2.2.2.2.2.1, ← hunion]; exact Set.subset_union_right
    have hsub_neg : φ '' unstableHalfNeg f hpos y ⊆
        unstableHalfNeg f hpos (φ y) ∪ unstableHalfPos f hpos (φ y) := by
      rw [hsφ.2.2.2.2.2.1, ← hunion]; exact Set.subset_union_left
    have hpos_ne : (φ '' unstableHalfPos f hpos y).Nonempty :=
      hsy.2.2.2.1.nonempty.image φ
    have hneg_ne : (φ '' unstableHalfNeg f hpos y).Nonempty :=
      hsy.2.2.1.nonempty.image φ
    have hpos_side : φ '' unstableHalfPos f hpos y ⊆ unstableHalfPos f hpos (φ y) ∨
        φ '' unstableHalfPos f hpos y ⊆ unstableHalfNeg f hpos (φ y) := by
      by_cases h1 : (φ '' unstableHalfPos f hpos y ∩ unstableHalfPos f hpos (φ y)).Nonempty
      · left
        intro w hw
        rcases hsub_pos hw with hw_n | hw_p
        · exfalso
          obtain ⟨z, -, hzn, hzp⟩ :=
            hpc_pos _ _ hsφ.1 hsφ.2.1 hsub_pos ⟨w, hw, hw_n⟩ h1
          exact Set.disjoint_left.mp hsφ.2.2.2.2.1 hzn hzp
        · exact hw_p
      · right
        intro w hw
        rcases hsub_pos hw with hw_n | hw_p
        · exact hw_n
        · exact (h1 ⟨w, hw, hw_p⟩).elim
    have hneg_side : φ '' unstableHalfNeg f hpos y ⊆ unstableHalfNeg f hpos (φ y) ∨
        φ '' unstableHalfNeg f hpos y ⊆ unstableHalfPos f hpos (φ y) := by
      by_cases h1 : (φ '' unstableHalfNeg f hpos y ∩ unstableHalfNeg f hpos (φ y)).Nonempty
      · left
        intro w hw
        rcases hsub_neg hw with hw_n | hw_p
        · exact hw_n
        · exfalso
          obtain ⟨z, -, hzn, hzp⟩ :=
            hpc_neg _ _ hsφ.1 hsφ.2.1 hsub_neg h1 ⟨w, hw, hw_p⟩
          exact Set.disjoint_left.mp hsφ.2.2.2.2.1 hzn hzp
      · right
        intro w hw
        rcases hsub_neg hw with hw_n | hw_p
        · exact (h1 ⟨w, hw, hw_n⟩).elim
        · exact hw_p
    rcases hpos_side with hp | hp <;> rcases hneg_side with hn | hn
    · left
      refine ⟨Set.Subset.antisymm hp fun w hw ↦ ?_, Set.Subset.antisymm hn fun w hw ↦ ?_⟩
      · rcases (hunion.symm ▸ (hsφ.2.2.2.2.2.1 ▸ Or.inr hw :
            w ∈ (unstableSet f (φ y))ᶜ)) with h | h
        · exact (Set.disjoint_left.mp hsφ.2.2.2.2.1 (hn h) hw).elim
        · exact h
      · rcases (hunion.symm ▸ (hsφ.2.2.2.2.2.1 ▸ Or.inl hw :
            w ∈ (unstableSet f (φ y))ᶜ)) with h | h
        · exact h
        · exact (Set.disjoint_left.mp hsφ.2.2.2.2.1 hw (hp h)).elim
    · exfalso
      obtain ⟨w, hw⟩ := hsφ.2.2.1.nonempty
      rcases (hunion.symm ▸ (hsφ.2.2.2.2.2.1 ▸ Or.inl hw :
          w ∈ (unstableSet f (φ y))ᶜ)) with h | h
      · exact Set.disjoint_left.mp hsφ.2.2.2.2.1 hw (hn h)
      · exact Set.disjoint_left.mp hsφ.2.2.2.2.1 hw (hp h)
    · exfalso
      obtain ⟨w, hw⟩ := hsφ.2.2.2.1.nonempty
      rcases (hunion.symm ▸ (hsφ.2.2.2.2.2.1 ▸ Or.inr hw :
          w ∈ (unstableSet f (φ y))ᶜ)) with h | h
      · exact Set.disjoint_left.mp hsφ.2.2.2.2.1 (hn h) hw
      · exact Set.disjoint_left.mp hsφ.2.2.2.2.1 (hp h) hw
    · right
      refine ⟨Set.Subset.antisymm hp fun w hw ↦ ?_, Set.Subset.antisymm hn fun w hw ↦ ?_⟩
      · rcases (hunion.symm ▸ (hsφ.2.2.2.2.2.1 ▸ Or.inl hw :
            w ∈ (unstableSet f (φ y))ᶜ)) with h | h
        · exact (Set.disjoint_left.mp hsφ.2.2.2.2.1 hw (hn h)).elim
        · exact h
      · rcases (hunion.symm ▸ (hsφ.2.2.2.2.2.1 ▸ Or.inr hw :
            w ∈ (unstableSet f (φ y))ᶜ)) with h | h
        · exact h
        · exact (Set.disjoint_left.mp hsφ.2.2.2.2.1 (hp h) hw).elim
  -- Partition `E` into `S_pos` and `S_neg` and show both are open.
  let S_pos : Set E :=
    {y | φ '' unstableHalfPos f hpos y = unstableHalfPos f hpos (φ y)}
  let S_neg : Set E :=
    {y | φ '' unstableHalfPos f hpos y = unstableHalfNeg f hpos (φ y)}
  have hS_disj : Disjoint S_pos S_neg := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    have heq : unstableHalfPos f hpos (φ y) = unstableHalfNeg f hpos (φ y) :=
      hy1.symm.trans hy2
    have hsφ := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc (φ y)
    obtain ⟨w, hw⟩ := hsφ.2.2.2.1.nonempty
    exact Set.disjoint_left.mp hsφ.2.2.2.2.1 (heq ▸ hw) hw
  have hS_union : S_pos ∪ S_neg = Set.univ := by
    ext y; simp only [Set.mem_union, Set.mem_univ, iff_true]
    rcases hpt y with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hre0 : realEquivEuclideanOne 0 = 0 := by
    ext i; fin_cases i; simp
  -- Helper: local openness of `S_pos` and `S_neg` via chart coordinates on `W^s`.
  have hopen_of : ∀ y : E,
      (y ∈ S_pos → ∀ᶠ z in nhds y, z ∈ S_pos) ∧
      (y ∈ S_neg → ∀ᶠ z in nhds y, z ∈ S_neg) := fun y ↦ by
    have hopen_y : IsOpen (Set.range (hpos y)) := (hh y).1.1.isOpen_range
    have hopen_φ : IsOpen (φ ⁻¹' Set.range (hpos (φ y))) :=
      (hh (φ y)).1.1.isOpen_range.preimage φ.continuous
    have hy_in : y ∈ Set.range (hpos y) ∩ (φ ⁻¹' Set.range (hpos (φ y))) :=
      ⟨⟨(0, 0), (hh y).2.1⟩, ⟨(0, 0), (hh (φ y)).2.1⟩⟩
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ :=
      Metric.isOpen_iff.mp (hopen_y.inter hopen_φ) y hy_in
    have hcont_ray : Continuous (fun t : ℝ ↦ hpos y (realEquivEuclideanOne t, 0)) :=
      (hh y).1.1.continuous.comp
        ((realEquivEuclideanOne.continuous.comp continuous_id).prodMk continuous_const)
    have hray_pre : IsOpen
        ((fun t : ℝ ↦ hpos y (realEquivEuclideanOne t, 0)) ⁻¹' Metric.ball y δ₁) :=
      Metric.isOpen_ball.preimage hcont_ray
    have h0_mem : (0 : ℝ) ∈
        (fun t : ℝ ↦ hpos y (realEquivEuclideanOne t, 0)) ⁻¹' Metric.ball y δ₁ := by
      change hpos y (realEquivEuclideanOne 0, 0) ∈ Metric.ball y δ₁
      rw [hre0, (hh y).2.1]; exact Metric.mem_ball_self hδ₁_pos
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hray_pre 0 h0_mem
    -- Along `(-ρ, ρ)`, `g` is continuous and injective.
    let g : ℝ → ℝ := fun t ↦
      chartCoordS (hpos (φ y)) (hh (φ y)).1.1 (φ (hpos y (realEquivEuclideanOne t, 0)))
    have hray_in : ∀ t ∈ Metric.ball (0 : ℝ) ρ,
        φ (hpos y (realEquivEuclideanOne t, 0)) ∈ Set.range (hpos (φ y)) :=
      fun t ht ↦ (hδ₁_sub (hρ_sub ht)).2
    have hg_cont : ContinuousOn g (Set.Icc (-(ρ / 2)) (ρ / 2)) := fun t ht ↦ by
      have ht_ball : t ∈ Metric.ball (0 : ℝ) ρ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        constructor <;> linarith [ht.1, ht.2]
      have h1 : ContinuousAt (chartCoordS (hpos (φ y)) (hh (φ y)).1.1)
          (φ (hpos y (realEquivEuclideanOne t, 0))) :=
        (continuousOn_chartCoordS (hh (φ y)).1.1).continuousAt
          ((hh (φ y)).1.1.isOpen_range.mem_nhds (hray_in t ht_ball))
      have h2 : ContinuousAt (fun s : ℝ ↦ φ (hpos y (realEquivEuclideanOne s, 0))) t :=
        (φ.continuous.comp hcont_ray).continuousAt
      exact (ContinuousAt.comp (f := fun s : ℝ ↦ φ (hpos y (realEquivEuclideanOne s, 0)))
        h1 h2).continuousWithinAt
    have hg_inj : Set.InjOn g (Set.Icc (-(ρ / 2)) (ρ / 2)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have ht₁_b : t₁ ∈ Metric.ball (0 : ℝ) ρ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        constructor <;> linarith [ht₁.1, ht₁.2]
      have ht₂_b : t₂ ∈ Metric.ball (0 : ℝ) ρ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        constructor <;> linarith [ht₂.1, ht₂.2]
      have hloc_u : φ (hpos y (realEquivEuclideanOne t₂, 0)) ∈
          localUnstableSet f ε (φ (hpos y (realEquivEuclideanOne t₁, 0))) :=
        (mem_localUnstableSet_iff_chartCoordS_eq (hh (φ y)).1
          (hray_in t₁ ht₁_b) (hray_in t₂ ht₂_b)).mpr heq
      have hu : hpos y (realEquivEuclideanOne t₂, 0) ∈
          unstableSet f (hpos y (realEquivEuclideanOne t₁, 0)) :=
        (hφ_u _ _).mpr (localUnstableSet_subset_unstableSet_of_exp hlam hcon_u _ hloc_u)
      have hloc_s : hpos y (realEquivEuclideanOne t₂, 0) ∈
          localStableSet f ε (hpos y (realEquivEuclideanOne t₁, 0)) := by
        have hmem : hpos y (realEquivEuclideanOne t₂, 0) ∈ hpos y '' (Set.univ ×ˢ {0}) :=
          ⟨(realEquivEuclideanOne t₂, 0), ⟨Set.mem_univ _, rfl⟩, rfl⟩
        rw [((hh y).1.2 (realEquivEuclideanOne t₁) 0).1] at hmem
        exact hmem.1
      have hs : hpos y (realEquivEuclideanOne t₂, 0) ∈
          stableSet f (hpos y (realEquivEuclideanOne t₁, 0)) :=
        localStableSet_subset_stableSet_of_exp hlam hcon_s _ hloc_s
      have hsub := subsingleton_stableSet_inter_unstableSet hlam hε hr₀ hcon_s hcon_u
        hpos hh hinc (hpos y (realEquivEuclideanOne t₁, 0))
        (hpos y (realEquivEuclideanOne t₁, 0))
      have heq_pt : hpos y (realEquivEuclideanOne t₂, 0) =
          hpos y (realEquivEuclideanOne t₁, 0) :=
        hsub ⟨hs, hu⟩ ⟨mem_stableSet_self f _, mem_unstableSet_self f _⟩
      exact realEquivEuclideanOne.injective
        (Prod.mk.inj ((hh y).1.1.injective heq_pt)).1.symm
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      rw [hre0, (hh y).2.1]
      calc chartCoordS (hpos (φ y)) (hh (φ y)).1.1 (φ y)
          = chartCoordS (hpos (φ y)) (hh (φ y)).1.1 (hpos (φ y) (0, 0)) :=
            congrArg _ (hh (φ y)).2.1.symm
        _ = 0 := by rw [chartCoordS_apply]; rfl
    -- Monotonicity of `g` on `[-(ρ/2), ρ/2]` by IVT.
    have hg_mono_or_anti :
        (∀ t₁ ∈ Set.Icc (-(ρ / 2)) (ρ / 2), ∀ t₂ ∈ Set.Icc (-(ρ / 2)) (ρ / 2),
          t₁ < t₂ → g t₁ < g t₂) ∨
        (∀ t₁ ∈ Set.Icc (-(ρ / 2)) (ρ / 2), ∀ t₂ ∈ Set.Icc (-(ρ / 2)) (ρ / 2),
          t₁ < t₂ → g t₂ < g t₁) := by
      have hne_end : g (-(ρ / 2)) ≠ g (ρ / 2) := fun h ↦ by
        have := hg_inj (Set.left_mem_Icc.mpr (by linarith))
          (Set.right_mem_Icc.mpr (by linarith)) h
        linarith
      rcases lt_or_gt_of_ne hne_end with hinc_e | hdec_e
      · left
        intro t₁ ht₁ t₂ ht₂ hlt
        by_contra hle
        push Not at hle
        have hgt : g t₂ < g t₁ := lt_of_le_of_ne hle (fun h ↦ hlt.ne' (hg_inj ht₂ ht₁ h))
        -- Either `g t₁ > g (ρ/2)` or `g t₂ < g (-(ρ/2))` or IVT violates injectivity.
        by_cases h1 : g (-(ρ / 2)) < g t₁
        · rcases le_total (g (-(ρ / 2))) (g t₂) with hle2 | hle2
          · -- `g (-(ρ/2)) ≤ g t₂ < g t₁`: IVT on `[-(ρ/2), t₁]` hits `g t₂`.
            obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc ht₁.1
              (hg_cont.mono (Set.Icc_subset_Icc_right ht₁.2)) ⟨hle2, hgt.le⟩
            have hc_eq := hg_inj ⟨hc.1, hc.2.trans ht₁.2⟩ ht₂ hgc
            linarith [hc.2]
          · -- `g t₂ < g (-(ρ/2)) < g t₁`: IVT on `[t₁, t₂]` hits `g (-(ρ/2))`.
            obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' hlt.le
              (hg_cont.mono (Set.Icc_subset_Icc ht₁.1 ht₂.2)) ⟨hle2, h1.le⟩
            have hc_eq := hg_inj ⟨ht₁.1.trans hc.1, hc.2.trans ht₂.2⟩
              (Set.left_mem_Icc.mpr (by linarith)) hgc
            have ht₁_ne : t₁ ≠ -(ρ / 2) := fun h ↦ h1.ne (congrArg g h.symm)
            have ht₁_gt : -(ρ / 2) < t₁ := lt_of_le_of_ne ht₁.1 ht₁_ne.symm
            linarith [hc.1, hc_eq]
        · push Not at h1
          -- `g t₂ < g t₁ ≤ g (-(ρ/2)) < g (ρ/2)`: IVT on `[t₂, ρ/2]` hits `g t₁`.
          obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc ht₂.2
            (hg_cont.mono (Set.Icc_subset_Icc_left ht₂.1)) ⟨hgt.le, h1.trans hinc_e.le⟩
          have hc_eq := hg_inj ⟨ht₂.1.trans hc.1, hc.2⟩ ht₁ hgc
          linarith [hc.1]
      · right
        intro t₁ ht₁ t₂ ht₂ hlt
        by_contra hle
        push Not at hle
        have hgt : g t₁ < g t₂ := lt_of_le_of_ne hle (fun h ↦ hlt.ne (hg_inj ht₁ ht₂ h))
        by_cases h1 : g t₁ < g (-(ρ / 2))
        · rcases le_total (g t₂) (g (-(ρ / 2))) with hle2 | hle2
          · obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' ht₁.1
              (hg_cont.mono (Set.Icc_subset_Icc_right ht₁.2)) ⟨hgt.le, hle2⟩
            have hc_eq := hg_inj ⟨hc.1, hc.2.trans ht₁.2⟩ ht₂ hgc
            linarith [hc.2]
          · obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc hlt.le
              (hg_cont.mono (Set.Icc_subset_Icc ht₁.1 ht₂.2)) ⟨h1.le, hle2⟩
            have hc_eq := hg_inj ⟨ht₁.1.trans hc.1, hc.2.trans ht₂.2⟩
              (Set.left_mem_Icc.mpr (by linarith)) hgc
            have ht₁_ne : t₁ ≠ -(ρ / 2) := fun h ↦ h1.ne (congrArg g h)
            have ht₁_gt : -(ρ / 2) < t₁ := lt_of_le_of_ne ht₁.1 ht₁_ne.symm
            linarith [hc.1, hc_eq]
        · push Not at h1
          obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' ht₂.2
            (hg_cont.mono (Set.Icc_subset_Icc_left ht₂.1)) ⟨hdec_e.le.trans h1, hgt.le⟩
          have hc_eq := hg_inj ⟨ht₂.1.trans hc.1, hc.2⟩ ht₁ hgc
          linarith [hc.1]
    -- Open neighborhood `U` of `y` inside `hpos y` with `|chartCoordS| < ρ / 4`.
    let U : Set E :=
      {z ∈ Set.range (hpos y) |
        chartCoordS (hpos y) (hh y).1.1 z ∈ Set.Ioo (-(ρ / 4)) (ρ / 4)}
    have hU_open : IsOpen U := by
      rw [isOpen_iff_mem_nhds]
      intro z hz
      have h1 : Set.range (hpos y) ∈ nhds z := (hh y).1.1.isOpen_range.mem_nhds hz.1
      have h2 : ContinuousAt (chartCoordS (hpos y) (hh y).1.1) z :=
        (continuousOn_chartCoordS (hh y).1.1).continuousAt h1
      have h3 : (chartCoordS (hpos y) (hh y).1.1) ⁻¹' Set.Ioo (-(ρ / 4)) (ρ / 4) ∈ nhds z :=
        h2.preimage_mem_nhds (isOpen_Ioo.mem_nhds hz.2)
      exact Filter.inter_mem h1 h3
    have hyU : y ∈ U := by
      refine ⟨⟨(0, 0), (hh y).2.1⟩, ?_⟩
      have hy0 : chartCoordS (hpos y) (hh y).1.1 y = 0 := by
        calc chartCoordS (hpos y) (hh y).1.1 y
            = chartCoordS (hpos y) (hh y).1.1 (hpos y (0, 0)) := congrArg _ (hh y).2.1.symm
          _ = 0 := by rw [chartCoordS_apply]; rfl
      rw [hy0]; exact ⟨by linarith, by linarith⟩
    have hU_nhds : U ∈ nhds y := hU_open.mem_nhds hyU
    have hside_at : ∀ z ∈ U,
        (∀ t₁ ∈ Set.Icc (-(ρ / 2)) (ρ / 2), ∀ t₂ ∈ Set.Icc (-(ρ / 2)) (ρ / 2),
          t₁ < t₂ → g t₁ < g t₂) → z ∈ S_pos := fun z hz hgm ↦ by
      let sz : ℝ := chartCoordS (hpos y) (hh y).1.1 z
      let sz' : ℝ := sz + ρ / 8
      have hsz_in : sz ∈ Set.Icc (-(ρ / 2)) (ρ / 2) :=
        ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
      have hsz'_in : sz' ∈ Set.Icc (-(ρ / 2)) (ρ / 2) := by
        dsimp only [sz, sz']
        exact ⟨by linarith [hz.2.1, hρ_pos], by linarith [hz.2.2, hρ_pos]⟩
      let a := hpos y (realEquivEuclideanOne sz, 0)
      let b := hpos y (realEquivEuclideanOne sz', 0)
      have ha_u : a ∈ unstableSet f z := by
        have hloc : a ∈ localUnstableSet f ε z :=
          (mem_localUnstableSet_iff_chartCoordS_eq (hh y).1 hz.1 ⟨_, rfl⟩).mpr (by
            rw [chartCoordS_apply, realEquivEuclideanOne_apply])
        exact localUnstableSet_subset_unstableSet_of_exp hlam hcon_u z hloc
      have hab_lt : LeafLt f hpos a b := by
        apply leafLt_of_chartCoordS_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          ⟨_, rfl⟩ ⟨_, rfl⟩
        rw [chartCoordS_apply, chartCoordS_apply, realEquivEuclideanOne_apply,
          realEquivEuclideanOne_apply]
        dsimp only [sz, sz']; linarith [hρ_pos]
      have hzb_lt : LeafLt f hpos z b :=
        leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          (mem_unstableSet_comm.mp ha_u) (mem_unstableSet_self f b) hab_lt
      have hφab_lt : LeafLt f hpos (φ a) (φ b) := by
        have ha_b : sz ∈ Metric.ball (0 : ℝ) ρ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
          constructor <;> linarith [hz.2.1, hz.2.2]
        have hb_b : sz' ∈ Metric.ball (0 : ℝ) ρ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
          dsimp only [sz, sz']
          constructor <;> linarith [hz.2.1, hz.2.2, hρ_pos]
        exact leafLt_of_chartCoordS_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          (hray_in sz ha_b) (hray_in sz' hb_b)
          (hgm sz hsz_in sz' hsz'_in (by dsimp only [sz, sz']; linarith [hρ_pos]))
      have hφzb_lt : LeafLt f hpos (φ z) (φ b) :=
        leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          (mem_unstableSet_comm.mp ((hφ_u z a).mp ha_u)) (mem_unstableSet_self f (φ b)) hφab_lt
      rcases hpt z with h | h
      · exact h.1
      · exfalso
        have hmem : φ b ∈ unstableHalfNeg f hpos (φ z) := h.1 ▸ ⟨b, hzb_lt.1, rfl⟩
        have hszφ := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc (φ z)
        exact Set.disjoint_left.mp hszφ.2.2.2.2.1 hmem hφzb_lt.1
    have hside_at_neg : ∀ z ∈ U,
        (∀ t₁ ∈ Set.Icc (-(ρ / 2)) (ρ / 2), ∀ t₂ ∈ Set.Icc (-(ρ / 2)) (ρ / 2),
          t₁ < t₂ → g t₂ < g t₁) → z ∈ S_neg := fun z hz hga ↦ by
      let sz : ℝ := chartCoordS (hpos y) (hh y).1.1 z
      let sz' : ℝ := sz + ρ / 8
      have hsz_in : sz ∈ Set.Icc (-(ρ / 2)) (ρ / 2) :=
        ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
      have hsz'_in : sz' ∈ Set.Icc (-(ρ / 2)) (ρ / 2) := by
        dsimp only [sz, sz']
        exact ⟨by linarith [hz.2.1, hρ_pos], by linarith [hz.2.2, hρ_pos]⟩
      let a := hpos y (realEquivEuclideanOne sz, 0)
      let b := hpos y (realEquivEuclideanOne sz', 0)
      have ha_u : a ∈ unstableSet f z := by
        have hloc : a ∈ localUnstableSet f ε z :=
          (mem_localUnstableSet_iff_chartCoordS_eq (hh y).1 hz.1 ⟨_, rfl⟩).mpr (by
            rw [chartCoordS_apply, realEquivEuclideanOne_apply])
        exact localUnstableSet_subset_unstableSet_of_exp hlam hcon_u z hloc
      have hab_lt : LeafLt f hpos a b := by
        apply leafLt_of_chartCoordS_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          ⟨_, rfl⟩ ⟨_, rfl⟩
        rw [chartCoordS_apply, chartCoordS_apply, realEquivEuclideanOne_apply,
          realEquivEuclideanOne_apply]
        dsimp only [sz, sz']; linarith [hρ_pos]
      have hzb_lt : LeafLt f hpos z b :=
        leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          (mem_unstableSet_comm.mp ha_u) (mem_unstableSet_self f b) hab_lt
      have hφba_lt : LeafLt f hpos (φ b) (φ a) := by
        have ha_b : sz ∈ Metric.ball (0 : ℝ) ρ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
          constructor <;> linarith [hz.2.1, hz.2.2]
        have hb_b : sz' ∈ Metric.ball (0 : ℝ) ρ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
          dsimp only [sz, sz']
          constructor <;> linarith [hz.2.1, hz.2.2, hρ_pos]
        exact leafLt_of_chartCoordS_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          (hray_in sz' hb_b) (hray_in sz ha_b)
          (hga sz hsz_in sz' hsz'_in (by dsimp only [sz, sz']; linarith [hρ_pos]))
      have hφbz_lt : LeafLt f hpos (φ b) (φ z) :=
        leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          (mem_unstableSet_self f (φ b)) (mem_unstableSet_comm.mp ((hφ_u z a).mp ha_u)) hφba_lt
      rcases hpt z with h | h
      · exfalso
        have hmem : φ b ∈ unstableHalfPos f hpos (φ z) := h.1 ▸ ⟨b, hzb_lt.1, rfl⟩
        have hszφ := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc (φ z)
        exact Set.disjoint_left.mp hszφ.2.2.2.2.1 hφbz_lt.2 hmem
      · exact h.1
    constructor
    · intro hy_pos
      rcases hg_mono_or_anti with hgm | hga
      · exact Filter.mem_of_superset hU_nhds fun z hz ↦ hside_at z hz hgm
      · exact (Set.disjoint_left.mp hS_disj hy_pos (hside_at_neg y hyU hga)).elim
    · intro hy_neg
      rcases hg_mono_or_anti with hgm | hga
      · exact (Set.disjoint_left.mp hS_disj (hside_at y hyU hgm) hy_neg).elim
      · exact Filter.mem_of_superset hU_nhds fun z hz ↦ hside_at_neg z hz hga
  have hS_pos_open : IsOpen S_pos :=
    isOpen_iff_mem_nhds.mpr fun y hy ↦ (hopen_of y).1 hy
  have hS_neg_open : IsOpen S_neg :=
    isOpen_iff_mem_nhds.mpr fun y hy ↦ (hopen_of y).2 hy
  have hS_pos_closed : IsClosed S_pos := by
    have heq : S_posᶜ = S_neg := by
      ext y; constructor
      · intro h; rcases (hS_union ▸ Set.mem_univ y) with hp | hn
        · exact (h hp).elim
        · exact hn
      · intro hn hp; exact Set.disjoint_left.mp hS_disj hp hn
    rw [← isOpen_compl_iff, heq]; exact hS_neg_open
  obtain ⟨y₀⟩ := PathConnectedSpace.nonempty (X := E)
  rcases isClopen_iff.mp ⟨hS_pos_closed, hS_pos_open⟩ with hemp | huniv
  · right
    intro y
    rcases hpt y with h | h
    · exact (hemp ▸ h.1 : y ∈ (∅ : Set E)).elim
    · exact h
  · left
    intro y
    rcases hpt y with h | h
    · exact h
    · exact (Set.disjoint_left.mp hS_disj (huniv ▸ Set.mem_univ y) h.1).elim

/-- Any homeomorphism preserving both `W^s` and `W^u` either preserves `LeafLt` everywhere or
reverses `LeafLt` everywhere. -/
theorem leafPreserving_leafLt_dichotomy (φ : E ≃ₜ E)
    (hφ_s : ∀ a b : E, b ∈ stableSet f a ↔ φ b ∈ stableSet f (φ a))
    (hφ_u : ∀ a b : E, b ∈ unstableSet f a ↔ φ b ∈ unstableSet f (φ a)) :
    (∀ a b : E, LeafLt f hpos a b ↔ LeafLt f hpos (φ a) (φ b)) ∨
    (∀ a b : E, LeafLt f hpos a b ↔ LeafLt f hpos (φ b) (φ a)) := by
  rcases leafPreserving_halfSpaces_dichotomy hlam hε hr₀ hcon_s hcon_u hpos hh hinc
      φ hφ_s hφ_u with hpos_φ | hneg_φ
  · left
    intro a b
    have h1 : b ∈ unstableHalfPos f hpos a ↔ φ b ∈ unstableHalfPos f hpos (φ a) := by
      rw [← (hpos_φ a).1, φ.injective.mem_set_image]
    have h2 : a ∈ unstableHalfNeg f hpos b ↔ φ a ∈ unstableHalfNeg f hpos (φ b) := by
      rw [← (hpos_φ b).2, φ.injective.mem_set_image]
    exact and_congr h1 h2
  · right
    intro a b
    have h1 : b ∈ unstableHalfPos f hpos a ↔ φ b ∈ unstableHalfNeg f hpos (φ a) := by
      rw [← (hneg_φ a).1, φ.injective.mem_set_image]
    have h2 : a ∈ unstableHalfNeg f hpos b ↔ φ a ∈ unstableHalfPos f hpos (φ b) := by
      rw [← (hneg_φ b).2, φ.injective.mem_set_image]
    exact (and_congr h1 h2).trans and_comm

end LeafPreservingOrientation

/-! ### 2. Deck invariance, orientation subgroup `Γ⁺`, cocompactness, and periodic points -/

section DeckAndPeriodic

/-- Every isometric deck transformation commutes with `F^m` up to a deck isometry and therefore
preserves both `stableSet F` and `unstableSet F`. -/
theorem deck_preserves_stableSet_and_unstableSet {E M : Type*} [MetricSpace E] [TopologicalSpace M]
    {P : E → M} (hdeck_iso : ∀ g : deck P, Isometry (fun x : E ↦ g • x))
    {f : M ≃ₜ M} {F : E ≃ₜ E} (hsem : ∀ u : E, P (F u) = f (P u)) (g : deck P) :
    (∀ a b : E, b ∈ stableSet F a ↔ g • b ∈ stableSet F (g • a)) ∧
    (∀ a b : E, b ∈ unstableSet F a ↔ g • b ∈ unstableSet F (g • a)) := by
  have hdist_zpow : ∀ (m : ℤ) (a b : E),
      dist ((F ^ m) (g • b)) ((F ^ m) (g • a)) =
        dist ((F ^ m) b) ((F ^ m) a) := fun m a b ↦ by
    obtain ⟨h, -, hh_eq⟩ := exists_deck_conj_zpow hsem m g
    rw [hh_eq b, hh_eq a, (hdeck_iso h).dist_eq]
  constructor
  · intro a b
    simp only [mem_stableSet_iff, hdist_zpow]
  · intro a b
    simp only [mem_unstableSet_iff, hdist_zpow]

/-- Every integer iterate `F ^ m` preserves both `stableSet F` and `unstableSet F`. -/
theorem zpow_preserves_stableSet_and_unstableSet {E : Type*} [MetricSpace E]
    (F : E ≃ₜ E) (m : ℤ) :
    (∀ a b : E, b ∈ stableSet F a ↔ (F ^ m) b ∈ stableSet F ((F ^ m) a)) ∧
    (∀ a b : E, b ∈ unstableSet F a ↔ (F ^ m) b ∈ unstableSet F ((F ^ m) a)) := by
  have hzpow_add : ∀ (k : ℤ) (x : E), (F ^ k) ((F ^ m) x) = (F ^ (k + m)) x := fun k x ↦ by
    rw [← Homeomorph.mul_apply, ← zpow_add]
  have hs : ∀ (x y : E),
      y ∈ stableSet F x ↔ (F ^ m) y ∈ stableSet F ((F ^ m) x) := fun x y ↦ by
    simp only [mem_stableSet_iff, hzpow_add]
    constructor
    · intro h
      rw [Metric.tendsto_atTop] at h ⊢
      intro δ hδ
      obtain ⟨N, hN⟩ := h δ hδ
      refine ⟨N + m.natAbs, fun k hk ↦ ?_⟩
      have hkm : (N : ℤ) ≤ (k : ℤ) + m := by omega
      have hnn : 0 ≤ (k : ℤ) + m := by omega
      have heq : (((k : ℤ) + m).toNat : ℤ) = (k : ℤ) + m := Int.toNat_of_nonneg hnn
      rw [← heq]
      exact hN _ (by omega)
    · intro h
      rw [Metric.tendsto_atTop] at h ⊢
      intro δ hδ
      obtain ⟨N, hN⟩ := h δ hδ
      refine ⟨N + m.natAbs, fun k hk ↦ ?_⟩
      have hkm : (N : ℤ) ≤ (k : ℤ) - m := by omega
      have hnn : 0 ≤ (k : ℤ) - m := by omega
      have heq : (((k : ℤ) - m).toNat : ℤ) + m = (k : ℤ) := by
        rw [Int.toNat_of_nonneg hnn]; ring
      rw [← heq]
      exact hN _ (by omega)
  refine ⟨hs, fun x y ↦ ?_⟩
  rw [unstableSet_eq_stableSet_symm, unstableSet_eq_stableSet_symm]
  have h1 : ∀ a b : E, b ∈ stableSet F.symm a ↔
      (F.symm ^ (-m)) b ∈ stableSet F.symm ((F.symm ^ (-m)) a) := by
    intro a b
    have := zpow_neg F.symm m
    have hsymm : ∀ (k : ℤ) (z : E),
        (F.symm ^ k) ((F.symm ^ (-m)) z) = (F.symm ^ (k + -m)) z := fun k z ↦ by
      rw [← Homeomorph.mul_apply, ← zpow_add]
    simp only [mem_stableSet_iff, hsymm]
    constructor
    · intro h
      rw [Metric.tendsto_atTop] at h ⊢
      intro δ hδ
      obtain ⟨N, hN⟩ := h δ hδ
      refine ⟨N + m.natAbs, fun k hk ↦ ?_⟩
      have hnn : 0 ≤ (k : ℤ) + -m := by omega
      have heq : (((k : ℤ) + -m).toNat : ℤ) = (k : ℤ) + -m := Int.toNat_of_nonneg hnn
      rw [← heq]
      exact hN _ (by omega)
    · intro h
      rw [Metric.tendsto_atTop] at h ⊢
      intro δ hδ
      obtain ⟨N, hN⟩ := h δ hδ
      refine ⟨N + m.natAbs, fun k hk ↦ ?_⟩
      have hnn : 0 ≤ (k : ℤ) - -m := by omega
      have heq : (((k : ℤ) - -m).toNat : ℤ) + -m = (k : ℤ) := by
        rw [Int.toNat_of_nonneg hnn]; ring
      rw [← heq]
      exact hN _ (by omega)
  have hinv_eq : (F.symm ^ (-m)) = (F ^ m) := by
    change (F⁻¹) ^ (-m) = F ^ m
    rw [inv_zpow, zpow_neg, inv_inv]
  simpa only [hinv_eq] using h1 x y

/-- Existence of the orientation-preserving deck subgroup `Γ⁺ ≤ deck P` of index at most `2`,
normalized by `F`. -/
theorem exists_orientationPreservingDeck_subgroup {E M : Type*}
    [MetricSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [TopologicalSpace M]
    {P : E → M} (hdeck_iso : ∀ g : deck P, Isometry (fun x : E ↦ g • x))
    {f : M ≃ₜ M} {u : ℕ} {F : E ≃ₜ E} (hsem : ∀ x : E, P (F x) = f (P x))
    {lam ε r₀ : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcon_s : ∀ a b : E, b ∈ localStableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (k : ℤ)) a) ((F ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (-(k : ℤ))) a) ((F ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u F ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 u F ε (hpos a))
      (hb : IsLocalProductChart 1 u F ε (hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂,
          hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y))) :
    ∃ Γ : Subgroup (deck P),
      (∀ g : deck P,
        g ∈ Γ ↔ ∀ a b : E, LeafLt F hpos a b ↔ LeafLt F hpos (g • a) (g • b)) ∧
      (∀ g₁ g₂ : deck P, g₁ ∉ Γ → g₂ ∉ Γ → g₁⁻¹ * g₂ ∈ Γ) ∧
      (∀ g ∈ Γ, ∀ m : ℤ,
        ∃ h ∈ Γ, ∀ x : E, (F ^ m) (g • x) = h • (F ^ m) x) := by
  have hdich : ∀ g : deck P,
      (∀ a b : E, LeafLt F hpos a b ↔ LeafLt F hpos (g • a) (g • b)) ∨
      (∀ a b : E, LeafLt F hpos a b ↔ LeafLt F hpos (g • b) (g • a)) := fun g ↦ by
    obtain ⟨hs, hu⟩ := deck_preserves_stableSet_and_unstableSet hdeck_iso hsem g
    exact leafPreserving_leafLt_dichotomy hlam hε hr₀ hcon_s hcon_u hpos hh hinc g.1 hs hu
  have hex_lt : ∃ a₀ b₀ : E, LeafLt F hpos a₀ b₀ := by
    obtain ⟨a₀⟩ := PathConnectedSpace.nonempty (X := E)
    refine ⟨a₀, hpos a₀ (realEquivEuclideanOne 1, 0), ?_⟩
    apply leafLt_of_chartCoordS_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc
      ⟨(0, 0), (hh a₀).2.1⟩ ⟨_, rfl⟩
    have ha0 : chartCoordS (hpos a₀) (hh a₀).1.1 a₀ = 0 := by
      calc chartCoordS (hpos a₀) (hh a₀).1.1 a₀
          = chartCoordS (hpos a₀) (hh a₀).1.1 (hpos a₀ (0, 0)) :=
            congrArg _ (hh a₀).2.1.symm
        _ = 0 := by rw [chartCoordS_apply]; rfl
    rw [ha0, chartCoordS_apply, realEquivEuclideanOne_apply]; exact zero_lt_one
  let Γ : Subgroup (deck P) :=
    { carrier := {g | ∀ a b : E, LeafLt F hpos a b ↔ LeafLt F hpos (g • a) (g • b)}
      one_mem' := fun a b ↦ by simp only [one_smul]
      mul_mem' := fun {g₁ g₂} h₁ h₂ a b ↦ by
        simp only [mul_smul]
        exact (h₂ a b).trans (h₁ (g₂ • a) (g₂ • b))
      inv_mem' := fun {g} hg a b ↦ by
        have h := hg (g⁻¹ • a) (g⁻¹ • b)
        simpa only [smul_inv_smul] using h.symm }
  refine ⟨Γ, fun g ↦ Iff.rfl, fun g₁ g₂ h₁ h₂ a b ↦ ?_, fun g hg m ↦ ?_⟩
  · have hrev₁ : ∀ x y : E, LeafLt F hpos x y ↔ LeafLt F hpos (g₁ • y) (g₁ • x) :=
      (hdich g₁).resolve_left h₁
    have hrev₂ : ∀ x y : E, LeafLt F hpos x y ↔ LeafLt F hpos (g₂ • y) (g₂ • x) :=
      (hdich g₂).resolve_left h₂
    have hrev₁_inv : ∀ x y : E,
        LeafLt F hpos x y ↔ LeafLt F hpos (g₁⁻¹ • y) (g₁⁻¹ • x) :=
      fun x y ↦ by
        have := hrev₁ (g₁⁻¹ • y) (g₁⁻¹ • x)
        simpa only [smul_inv_smul] using this.symm
    simp only [mul_smul]
    exact (hrev₂ a b).trans (hrev₁_inv (g₂ • b) (g₂ • a))
  · obtain ⟨h, -, hh_eq⟩ := exists_deck_conj_zpow hsem m g
    refine ⟨h, ?_, hh_eq⟩
    obtain ⟨hFs, hFu⟩ := zpow_preserves_stableSet_and_unstableSet F m
    have hFm_dich := leafPreserving_leafLt_dichotomy hlam hε hr₀ hcon_s hcon_u hpos hh hinc
      (F ^ m) hFs hFu
    intro a b
    rcases hFm_dich with hFp | hFr
    · have h1 := hFp ((F ^ (-m)) a) ((F ^ (-m)) b)
      have h2 := hg ((F ^ (-m)) a) ((F ^ (-m)) b)
      have h3 := hFp (g • (F ^ (-m)) a) (g • (F ^ (-m)) b)
      have hinv : ∀ x : E, (F ^ m) ((F ^ (-m)) x) = x := fun x ↦ by
        rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply]
      rw [hinv a, hinv b] at h1
      rw [hh_eq, hh_eq, hinv a, hinv b] at h3
      exact h1.symm.trans (h2.trans h3)
    · have h1 := hFr ((F ^ (-m)) b) ((F ^ (-m)) a)
      have h2 := hg ((F ^ (-m)) b) ((F ^ (-m)) a)
      have h3 := hFr (g • (F ^ (-m)) b) (g • (F ^ (-m)) a)
      have hinv : ∀ x : E, (F ^ m) ((F ^ (-m)) x) = x := fun x ↦ by
        rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply]
      rw [hinv a, hinv b] at h1
      rw [hh_eq, hh_eq, hinv a, hinv b] at h3
      exact h1.symm.trans (h2.trans h3)

/-- Deck transformations of a universal covering act transitively on fibers. -/
theorem exists_deck_smul_eq {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    {P : E → M} (hP : IsCoveringMap P) {x y : E} (hxy : P x = P y) :
    ∃ g : deck P, g • x = y := by
  let Pm : C(E, M) := ⟨P, hP.continuous⟩
  obtain ⟨g, ⟨hgx, hgc⟩, -⟩ := hP.existsUnique_continuousMap_lifts Pm x y hxy.symm
  obtain ⟨k, ⟨hky, hkc⟩, -⟩ := hP.existsUnique_continuousMap_lifts Pm y x hxy
  have hkg : ∀ u : E, k (g u) = u := by
    have hcomp : (P ∘ fun u ↦ k (g u)) = P ∘ id := by
      funext u
      calc P (k (g u)) = P (g u) := congrFun hkc (g u)
        _ = P u := congrFun hgc u
    exact congrFun (hP.eq_of_comp_eq (k.continuous.comp g.continuous) continuous_id hcomp x
      (by simp [hgx, hky]))
  have hgk : ∀ u : E, g (k u) = u := by
    have hcomp : (P ∘ fun u ↦ g (k u)) = P ∘ id := by
      funext u
      calc P (g (k u)) = P (k u) := congrFun hgc (k u)
        _ = P u := congrFun hkc u
    exact congrFun (hP.eq_of_comp_eq (g.continuous.comp k.continuous) continuous_id hcomp y
      (by simp [hky, hgx]))
  exact ⟨⟨⟨⟨g, k, hkg, hgk⟩, g.continuous, k.continuous⟩, hgc⟩, hgx⟩

/-- Any subgroup `Γ ≤ deck P` of index at most `2` acts cocompactly on the universal cover `E` of
a compact metric space `M`. -/
theorem exists_compact_fundamental_domain {E M : Type*} [MetricSpace E] [MetricSpace M]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [CompactSpace M] [ConnectedSpace M]
    {P : E → M} (hP : IsCoveringMap P) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hP_lift : ∀ (a : E) (y : M), dist (P a) y < r₁ → ∃! b : E, dist a b < r₁ ∧ P b = y)
    (hP_loc_iso : ∀ a b : E, dist a b < r₁ → dist a b = dist (P a) (P b))
    (Γ : Subgroup (deck P))
    (hidx : ∀ g₁ g₂ : deck P, g₁ ∉ Γ → g₂ ∉ Γ → g₁⁻¹ * g₂ ∈ Γ) :
    ∃ K : Set E, IsCompact K ∧ ∀ x : E, ∃ g ∈ Γ, g • x ∈ K := by
  have hsurj : Function.Surjective P := by
    obtain ⟨e₀⟩ := PathConnectedSpace.nonempty (X := E)
    have hopen : IsOpen (Set.range P) := hP.isOpenMap.isOpen_range
    have hclosed : IsClosed (Set.range P) := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro x hx
      obtain ⟨_, U, hxU, hU, _, H, _⟩ := hP x
      refine Filter.mem_of_superset (hU.mem_nhds hxU) fun y hy hyR ↦ ?_
      obtain ⟨e, rfl⟩ := hyR
      exact hx ⟨(H ⟨e, hy⟩).2.1, (H ⟨e, hy⟩).2.2⟩
    exact Set.range_eq_univ.mp
      ((isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left
        (Set.Nonempty.ne_empty ⟨P e₀, e₀, rfl⟩))
  -- Cover `M` by finitely many balls of radius `r₁ / 3`.
  have hr3 : 0 < r₁ / 3 := by positivity
  have hcov : (Set.univ : Set M) ⊆ ⋃ m : M, Metric.ball m (r₁ / 3) :=
    fun m _ ↦ Set.mem_iUnion.mpr ⟨m, Metric.mem_ball_self hr3⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun m : M ↦ Metric.ball m (r₁ / 3)) (fun _ ↦ Metric.isOpen_ball) hcov
  choose lift hlift using hsurj
  -- Each closed ball `closedBall (lift m) (r₁ / 3)` is isometric to `closedBall m (r₁ / 3)`.
  have hcb_comp : ∀ m : M, IsCompact (Metric.closedBall (lift m) (r₁ / 3)) := fun m ↦ by
    have hcbM : IsCompact (Metric.closedBall m (r₁ / 3)) := Metric.isClosed_closedBall.isCompact
    have hex : ∀ y : ↥(Metric.closedBall m (r₁ / 3)),
        ∃ b : E, dist (lift m) b < r₁ ∧ P b = y.1 := fun y ↦ by
      have hy : dist (P (lift m)) y.1 < r₁ := by
        rw [hlift m, dist_comm]
        exact (Metric.mem_closedBall.mp y.2).trans_lt (by linarith)
      obtain ⟨b, hb, -⟩ := hP_lift (lift m) y.1 hy
      exact ⟨b, hb⟩
    choose inv hinv_dist hinv_P using hex
    have hinv_iso : Isometry inv := by
      rw [isometry_iff_dist_eq]
      intro y₁ y₂
      have hd₁ : dist (lift m) (inv y₁) ≤ r₁ / 3 := by
        rw [hP_loc_iso _ _ (hinv_dist y₁), hlift m, hinv_P y₁, dist_comm]
        exact Metric.mem_closedBall.mp y₁.2
      have hd₂ : dist (lift m) (inv y₂) ≤ r₁ / 3 := by
        rw [hP_loc_iso _ _ (hinv_dist y₂), hlift m, hinv_P y₂, dist_comm]
        exact Metric.mem_closedBall.mp y₂.2
      have hd12 : dist (inv y₁) (inv y₂) < r₁ :=
        (dist_triangle_left (inv y₁) (inv y₂) (lift m)).trans_lt (by linarith)
      exact (hP_loc_iso _ _ hd12).trans (by rw [hinv_P, hinv_P]; rfl)
    have hrange : Set.range inv = Metric.closedBall (lift m) (r₁ / 3) := by
      ext b
      constructor
      · rintro ⟨y, rfl⟩
        rw [Metric.mem_closedBall, dist_comm, hP_loc_iso _ _ (hinv_dist y), hlift m, hinv_P y,
          dist_comm]
        exact Metric.mem_closedBall.mp y.2
      · intro hb
        have hlt : dist (lift m) b < r₁ :=
          (dist_comm b (lift m) ▸ Metric.mem_closedBall.mp hb).trans_lt (by linarith)
        have hPm : P b ∈ Metric.closedBall m (r₁ / 3) := by
          rw [Metric.mem_closedBall, dist_comm, ← hlift m, ← hP_loc_iso _ _ hlt, dist_comm]
          exact Metric.mem_closedBall.mp hb
        refine ⟨⟨P b, hPm⟩, ?_⟩
        have hy : dist (P (lift m)) (P b) < r₁ := by rwa [← hP_loc_iso _ _ hlt]
        obtain ⟨b₀, -, huniq⟩ := hP_lift (lift m) (P b) hy
        exact (huniq _ ⟨hinv_dist ⟨P b, hPm⟩, hinv_P ⟨P b, hPm⟩⟩).trans
          (huniq b ⟨hlt, rfl⟩).symm
    rw [← hrange]
    have : CompactSpace ↥(Metric.closedBall m (r₁ / 3)) := isCompact_iff_compactSpace.mp hcbM
    exact isCompact_range hinv_iso.continuous
  let K₀ : Set E := ⋃ m ∈ s, Metric.closedBall (lift m) (r₁ / 3)
  have hK₀_comp : IsCompact K₀ := s.isCompact_biUnion fun m _ ↦ hcb_comp m
  have hK₀_cov : ∀ x : E, ∃ g : deck P, g • x ∈ K₀ := fun x ↦ by
    have hxM : P x ∈ ⋃ m ∈ s, Metric.ball m (r₁ / 3) := hs (Set.mem_univ (P x))
    simp only [Set.mem_iUnion] at hxM
    obtain ⟨m, hm_s, hxm⟩ := hxM
    have hlt : dist (P (lift m)) (P x) < r₁ := by
      rw [hlift m, dist_comm]; exact (Metric.mem_ball.mp hxm).trans (by linarith)
    obtain ⟨b, ⟨hb_dist, hb_P⟩, -⟩ := hP_lift (lift m) (P x) hlt
    obtain ⟨g, hg⟩ := exists_deck_smul_eq hP hb_P.symm
    refine ⟨g, Set.mem_iUnion₂.mpr ⟨m, hm_s, ?_⟩⟩
    rw [hg, Metric.mem_closedBall, dist_comm, hP_loc_iso _ _ hb_dist, hlift m, hb_P, dist_comm]
    exact (Metric.mem_ball.mp hxm).le
  by_cases hall : ∀ g : deck P, g ∈ Γ
  · exact ⟨K₀, hK₀_comp, fun x ↦ by
      obtain ⟨g, hg⟩ := hK₀_cov x; exact ⟨g, hall g, hg⟩⟩
  · push Not at hall
    obtain ⟨g₀, hg₀⟩ := hall
    let K : Set E := K₀ ∪ (fun x : E ↦ g₀⁻¹ • x) '' K₀
    refine ⟨K, hK₀_comp.union (hK₀_comp.image g₀⁻¹.1.continuous), fun x ↦ ?_⟩
    obtain ⟨g, hg⟩ := hK₀_cov x
    by_cases hmem : g ∈ Γ
    · exact ⟨g, hmem, Or.inl hg⟩
    · refine ⟨g₀⁻¹ * g, hidx g₀ g hg₀ hmem, Or.inr ⟨g • x, hg, ?_⟩⟩
      rw [mul_smul]

/-- **Closing Lemma**: every two-sided expansive homeomorphism with two-sided shadowing on a
compact nonempty metric space admits a periodic point. -/
theorem exists_periodicPt_of_expansive_shadowing {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] {f : M ≃ₜ M} (hexp : IsTwoSidedExpansive f)
    (hshad : HasTwoSidedShadowing f) :
    ∃ x : M, ∃ k : ℕ, 0 < k ∧ (f ^ (k : ℤ)) x = x := by
  obtain ⟨c, hc_pos, hexp_c⟩ := hexp
  obtain ⟨δ, hδ_pos, hshad_δ⟩ := hshad (c / 3) (by positivity)
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨y_lim, -, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (fun n : ℕ ↦ Set.mem_univ ((f ^ (n : ℤ)) x₀))
  have hdist_tend : Tendsto (fun j : ℕ ↦ dist ((f ^ ((φ j : ℕ) : ℤ)) x₀) y_lim)
      atTop (nhds 0) := tendsto_iff_dist_tendsto_zero.mp hφ_tend
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdist_tend) (δ / 2) (half_pos hδ_pos)
  let m : ℕ := φ N
  let m' : ℕ := φ (N + 1)
  have hm_lt : m < m' := hφ_mono (Nat.lt_succ_self N)
  let k : ℕ := m' - m
  have hk_pos : 0 < k := Nat.sub_pos_of_lt hm_lt
  have hmk : m + k = m' := Nat.add_sub_cancel' hm_lt.le
  have hclose : dist ((f ^ ((m + k : ℕ) : ℤ)) x₀) ((f ^ (m : ℤ)) x₀) < δ := by
    rw [hmk]
    have h1 : dist ((f ^ (m' : ℤ)) x₀) y_lim < δ / 2 := by
      have := hN (N + 1) (Nat.le_succ N)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at this; exact this
    have h2 : dist ((f ^ (m : ℤ)) x₀) y_lim < δ / 2 := by
      have := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at this; exact this
    calc dist ((f ^ (m' : ℤ)) x₀) ((f ^ (m : ℤ)) x₀)
        ≤ dist ((f ^ (m' : ℤ)) x₀) y_lim + dist y_lim ((f ^ (m : ℤ)) x₀) :=
          dist_triangle _ _ _
      _ = dist ((f ^ (m' : ℤ)) x₀) y_lim + dist ((f ^ (m : ℤ)) x₀) y_lim := by
          rw [dist_comm y_lim]
      _ < δ / 2 + δ / 2 := add_lt_add h1 h2
      _ = δ := add_halves δ
  let ξ : ℤ → M := fun j ↦ (f ^ ((m : ℤ) + j % (k : ℤ))) x₀
  have hkZ_pos : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk_pos
  have hξ_po : IsTwoSidedPseudoOrbit f δ ξ := ⟨hδ_pos, fun j ↦ by
    dsimp only [ξ]
    have hmod_nn : 0 ≤ j % (k : ℤ) := Int.emod_nonneg j hkZ_pos.ne'
    have hmod_lt : j % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos j hkZ_pos
    have hf_step : f ((f ^ ((m : ℤ) + j % (k : ℤ))) x₀) =
        (f ^ ((m : ℤ) + (j % (k : ℤ) + 1))) x₀ := by
      rw [show (m : ℤ) + (j % (k : ℤ) + 1) = 1 + ((m : ℤ) + j % (k : ℤ)) by ring,
        zpow_add f 1 _, Homeomorph.mul_apply, zpow_one]
    rw [hf_step]
    have hdiv : (k : ℤ) * (j / (k : ℤ)) + j % (k : ℤ) = j := Int.mul_ediv_add_emod j (k : ℤ)
    by_cases hwrap : j % (k : ℤ) + 1 = (k : ℤ)
    · have hnext : (j + 1) % (k : ℤ) = 0 := by
        rw [show j + 1 = (k : ℤ) * (j / (k : ℤ) + 1) by linarith, Int.mul_emod_right]
      rw [hwrap, hnext, add_zero]
      simpa only [Nat.cast_add] using hclose
    · have hnext : (j + 1) % (k : ℤ) = j % (k : ℤ) + 1 := by
        rw [show j + 1 = (k : ℤ) * (j / (k : ℤ)) + (j % (k : ℤ) + 1) by linarith,
          Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hnext, dist_self]
      exact hδ_pos⟩
  obtain ⟨z, -, hz_shad⟩ := hshad_δ ξ hξ_po
  have hξ_per : ∀ j : ℤ, ξ (j + (k : ℤ)) = ξ j := fun j ↦ by
    dsimp only [ξ]; rw [Int.add_emod_right]
  refine ⟨z, k, hk_pos, hexp_c fun j ↦ ?_⟩
  have h1 : (f ^ j) ((f ^ (k : ℤ)) z) = (f ^ (j + (k : ℤ))) z := by
    rw [← Homeomorph.mul_apply, ← zpow_add]
  rw [h1]
  have ha : dist ((f ^ (j + (k : ℤ))) z) (ξ (j + (k : ℤ))) < c / 3 := hz_shad (j + (k : ℤ))
  have hb : dist ((f ^ j) z) (ξ j) < c / 3 := hz_shad j
  rw [hξ_per j] at ha
  calc dist ((f ^ (j + (k : ℤ))) z) ((f ^ j) z)
      ≤ dist ((f ^ (j + (k : ℤ))) z) (ξ j) + dist (ξ j) ((f ^ j) z) := dist_triangle _ _ _
    _ = dist ((f ^ (j + (k : ℤ))) z) (ξ j) + dist ((f ^ j) z) (ξ j) := by rw [dist_comm (ξ j)]
    _ ≤ c / 3 + c / 3 := add_le_add ha.le hb.le
    _ ≤ c := by linarith

/-- Backward contraction along an invariant unstable leaf: if `H = g • F^k` (`k ≥ 1`) maps `p`
into `W^u(F, p)` on complete `E`, then `H` has a fixed point `q_* ∈ W^u(F, p)`. -/
theorem exists_fixedPt_in_unstableSet_of_map_mem {E M : Type*}
    [MetricSpace E] [CompleteSpace E] [SimplyConnectedSpace E]
    [TopologicalSpace M] {P : E → M}
    (hdeck_iso : ∀ g : deck P, Isometry (fun x : E ↦ g • x))
    {f : M ≃ₜ M} {u : ℕ} {F : E ≃ₜ E} (hsem : ∀ x : E, P (F x) = f (P x))
    {lam ε r₀ : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcon_s : ∀ a b : E, b ∈ localStableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (k : ℤ)) a) ((F ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (-(k : ℤ))) a) ((F ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u F ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 u F ε (hpos a))
      (hb : IsLocalProductChart 1 u F ε (hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂,
          hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y)))
    {k : ℕ} (hk : 0 < k) (g : deck P) {p : E}
    (hp : g • (F ^ (k : ℤ)) p ∈ unstableSet F p) :
    ∃ q ∈ unstableSet F p, g • (F ^ (k : ℤ)) q = q := by
  let H : E ≃ₜ E := (F ^ (k : ℤ)).trans g.1
  have hH_apply : ∀ x : E, H x = g • (F ^ (k : ℤ)) x := fun _ ↦ rfl
  -- Every iterate `H ^ (-j)` has the form `g_j • F ^ (-(j * k))` for some deck isometry `g_j`.
  have hH_neg_iter : ∀ j : ℕ, ∃ d : deck P,
      ∀ x : E, (H ^ (-(j : ℤ))) x = d • (F ^ (-((j * k : ℕ) : ℤ))) x := fun j ↦ by
    induction j with
    | zero =>
      refine ⟨1, fun x ↦ by simp⟩
    | succ j ih =>
      obtain ⟨d, hd⟩ := ih
      have hstep : ∀ x : E, (H ^ (-((j + 1 : ℕ) : ℤ))) x =
          (F ^ (-(k : ℤ))) (g⁻¹ • (H ^ (-(j : ℤ))) x) := fun x ↦ by
        rw [show -((j + 1 : ℕ) : ℤ) = -1 + -(j : ℤ) by omega, zpow_add, zpow_neg_one,
          Homeomorph.mul_apply]
        change H.symm ((H ^ (-(j : ℤ))) x) = _
        have hHsymm : ∀ y : E, H.symm y = (F ^ (-(k : ℤ))) (g⁻¹ • y) := fun y ↦ by
          apply H.injective
          rw [H.apply_symm_apply, hH_apply, ← Homeomorph.mul_apply, ← zpow_add,
            add_neg_cancel, zpow_zero, Homeomorph.one_apply, smul_inv_smul]
        exact hHsymm _
      obtain ⟨d', -, hd'⟩ := exists_deck_conj_zpow hsem (-(k : ℤ)) (g⁻¹ * d)
      refine ⟨d', fun x ↦ ?_⟩
      rw [hstep, hd x, ← mul_smul, hd', ← Homeomorph.mul_apply, ← zpow_add]
      congr 3; push_cast; ring
  have hH_pres_u : ∀ a b : E,
      b ∈ unstableSet F a ↔ H b ∈ unstableSet F (H a) := fun a b ↦ by
    obtain ⟨-, hu_F⟩ := zpow_preserves_stableSet_and_unstableSet F (k : ℤ)
    obtain ⟨-, hu_g⟩ := deck_preserves_stableSet_and_unstableSet hdeck_iso hsem g
    exact (hu_F a b).trans (hu_g _ _)
  have hp_symm : H.symm p ∈ unstableSet F p := by
    have h1 := (hH_pres_u p (H.symm p)).mpr
      (by rw [H.apply_symm_apply]; exact mem_unstableSet_comm.mp hp)
    exact h1
  -- Join `p` to `H.symm p` inside path-connected `W^u(F, p)` by a finite `< r₀`-chain.
  have hpc : IsPathConnected (unstableSet F p) := by
    obtain ⟨e_u⟩ := exists_unstableSet_homeomorph_euclideanSpace
      hlam hε hr₀ hcon_s hcon_u hpos hh hinc p
    exact isPathConnected_iff_pathConnectedSpace.mpr
      (e_u.symm.surjective.pathConnectedSpace e_u.symm.continuous)
  obtain ⟨γ, hγ_mem⟩ := hpc.joinedIn p (mem_unstableSet_self F p) (H.symm p) hp_symm
  have huc := isCompact_univ.uniformContinuousOn_of_continuous γ.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc r₀ hr₀
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ_pos
  let N : ℕ := m + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let tpt : ℕ → unitInterval := fun i ↦
    ⟨min 1 ((i : ℝ) / (N : ℝ)), ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩
  let a : ℕ → E := fun i ↦ γ (tpt i)
  have ha0 : a 0 = p := by
    have h0 : tpt 0 = 0 := by ext; simp [tpt]
    change γ (tpt 0) = p
    rw [h0, γ.source]
  have haN : a N = H.symm p := by
    have hN1 : tpt N = 1 := by ext; simp [tpt]
    change γ (tpt N) = H.symm p
    rw [hN1, γ.target]
  have ha_loc : ∀ i < N,
      a (i + 1) ∈ localUnstableSet F ε (a i) ∧ dist (a i) (a (i + 1)) < r₀ := by
    intro i hi
    have hi_le : (i : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hi.le)
    have hi1_le : ((i + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 :=
      (div_le_one hN_pos).mpr (by exact_mod_cast hi)
    have hdist_t : dist (tpt i) (tpt (i + 1)) < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      change |(min 1 ((i : ℝ) / (N : ℝ))) - (min 1 (((i + 1 : ℕ) : ℝ) / (N : ℝ)))| < δ
      rw [min_eq_right hi_le, min_eq_right hi1_le]
      have hsub : (i : ℝ) / (N : ℝ) - ((i + 1 : ℕ) : ℝ) / (N : ℝ) = -(1 / (N : ℝ)) := by
        push_cast; field_simp; ring
      rw [hsub, abs_neg, abs_of_pos (by positivity)]
      simpa only [N, Nat.cast_add, Nat.cast_one] using hm
    have hdist_a : dist (a i) (a (i + 1)) < r₀ :=
      hδ _ (Set.mem_univ _) _ (Set.mem_univ _) hdist_t
    have hu : a (i + 1) ∈ unstableSet F (a i) :=
      mem_unstableSet_trans (mem_unstableSet_comm.mp (hγ_mem _)) (hγ_mem _)
    have hin : a (i + 1) ∈ Set.range (hpos (a i)) :=
      (hh (a i)).2.2.1 (by rwa [Metric.mem_ball, dist_comm])
    have hloc : a (i + 1) ∈ localUnstableSet F ε (a i) := by
      have hmem : a (i + 1) ∈ unstableSet F (a i) ∩ Set.range (hpos (a i)) := ⟨hu, hin⟩
      rw [unstableSet_inter_range_chart_eq_plaque hlam hε hr₀ hcon_s hcon_u hpos hh hinc
        (mem_unstableSet_self F (a i)) ⟨(0, 0), (hh (a i)).2.1⟩] at hmem
      exact hmem.1
    exact ⟨hloc, hdist_a⟩
  -- Geometric contraction bound on `dist ((H ^ (-j)) p) ((H ^ (-(j+1))) p)`.
  let r : ℝ := lam ^ k
  have hr_nn : 0 ≤ r := pow_nonneg hlam.1.le k
  have hr_lt : r < 1 := pow_lt_one₀ hlam.1.le hlam.2 hk.ne'
  have hstep_bound : ∀ j : ℕ,
      dist ((H ^ (-(j : ℤ))) p) ((H ^ (-((j + 1 : ℕ) : ℤ))) p) ≤
        (N : ℝ) * r₀ * r ^ j := fun j ↦ by
    obtain ⟨d, hd⟩ := hH_neg_iter j
    have h1 : (H ^ (-((j + 1 : ℕ) : ℤ))) p = (H ^ (-(j : ℤ))) (H.symm p) := by
      rw [show -((j + 1 : ℕ) : ℤ) = -(j : ℤ) + -1 by omega, zpow_add, zpow_neg_one,
        Homeomorph.mul_apply]; rfl
    rw [h1, ← haN, ← ha0]
    have hsum : ∀ n : ℕ, n ≤ N →
        dist ((H ^ (-(j : ℤ))) (a 0)) ((H ^ (-(j : ℤ))) (a n)) ≤
          (n : ℝ) * r₀ * r ^ j := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        have hprev := ih (Nat.le_of_succ_le hn)
        have hstep_n : dist ((H ^ (-(j : ℤ))) (a n)) ((H ^ (-(j : ℤ))) (a (n + 1))) ≤
            r₀ * r ^ j := by
          rw [hd (a n), hd (a (n + 1)), (hdeck_iso d).dist_eq]
          have hcon := hcon_u (a n) (a (n + 1)) (ha_loc n (by omega)).1 (j * k)
          have hpow : lam ^ (j * k) = r ^ j := by rw [mul_comm, pow_mul]
          rw [hpow] at hcon
          calc dist ((F ^ (-((j * k : ℕ) : ℤ))) (a n))
                ((F ^ (-((j * k : ℕ) : ℤ))) (a (n + 1)))
              ≤ r ^ j * dist (a n) (a (n + 1)) := hcon
            _ ≤ r ^ j * r₀ :=
                mul_le_mul_of_nonneg_left (ha_loc n (by omega)).2.le (pow_nonneg hr_nn j)
            _ = r₀ * r ^ j := mul_comm _ _
        calc dist ((H ^ (-(j : ℤ))) (a 0)) ((H ^ (-(j : ℤ))) (a (n + 1)))
            ≤ dist ((H ^ (-(j : ℤ))) (a 0)) ((H ^ (-(j : ℤ))) (a n)) +
                dist ((H ^ (-(j : ℤ))) (a n)) ((H ^ (-(j : ℤ))) (a (n + 1))) :=
              dist_triangle _ _ _
          _ ≤ (n : ℝ) * r₀ * r ^ j + r₀ * r ^ j := add_le_add hprev hstep_n
          _ = ((n + 1 : ℕ) : ℝ) * r₀ * r ^ j := by push_cast; ring
    exact hsum N le_rfl
  have hcauchy : CauchySeq (fun j : ℕ ↦ (H ^ (-(j : ℤ))) p) :=
    cauchySeq_of_le_geometric r ((N : ℝ) * r₀) hr_lt fun j ↦ by
      simpa only [mul_comm ((N : ℝ) * r₀)] using hstep_bound j
  obtain ⟨q, hq_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hmem_iter : ∀ j : ℕ, (H ^ (-(j : ℤ))) p ∈ unstableSet F p := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : (H ^ (-((j + 1 : ℕ) : ℤ))) p = H.symm ((H ^ (-(j : ℤ))) p) := by
        rw [show -((j + 1 : ℕ) : ℤ) = -1 + -(j : ℤ) by omega, zpow_add, zpow_neg_one,
          Homeomorph.mul_apply]; rfl
      rw [h1]
      have h2 : H.symm ((H ^ (-(j : ℤ))) p) ∈ unstableSet F (H.symm p) :=
        (hH_pres_u (H.symm p) (H.symm ((H ^ (-(j : ℤ))) p))).mpr
          (by rw [H.apply_symm_apply, H.apply_symm_apply]; exact ih)
      exact mem_unstableSet_trans hp_symm h2
  have hq_u : q ∈ unstableSet F p :=
    (isClosed_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc p).mem_of_tendsto hq_tend
      (Eventually.of_forall hmem_iter)
  have hq_fix_symm : H.symm q = q := by
    have h1 : Tendsto (fun j : ℕ ↦ H.symm ((H ^ (-(j : ℤ))) p)) atTop (nhds (H.symm q)) :=
      H.symm.continuous.continuousAt.tendsto.comp hq_tend
    have h2 : (fun j : ℕ ↦ H.symm ((H ^ (-(j : ℤ))) p)) =
        (fun j : ℕ ↦ (H ^ (-((j + 1 : ℕ) : ℤ))) p) := by
      funext j
      rw [show -((j + 1 : ℕ) : ℤ) = -1 + -(j : ℤ) by omega, zpow_add, zpow_neg_one,
        Homeomorph.mul_apply]; rfl
    rw [h2] at h1
    have h3 : Tendsto (fun j : ℕ ↦ (H ^ (-((j + 1 : ℕ) : ℤ))) p) atTop (nhds q) :=
      hq_tend.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h1 h3
  refine ⟨q, hq_u, ?_⟩
  rw [← hH_apply]
  calc H q = H (H.symm q) := congrArg H hq_fix_symm.symm
    _ = q := H.apply_symm_apply q

/-- Existence of a lifted periodic point `x_* : E` fixed by an orientation-preserving map
`H = g • F^k` (`k ≥ 1`). -/
theorem exists_lifted_periodic_orientationPreserving {E M : Type*}
    [MetricSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    {P : E → M} (hP : IsCoveringMap P)
    (hdeck_iso : ∀ g : deck P, Isometry (fun x : E ↦ g • x))
    {f : M ≃ₜ M} {u : ℕ} {F : E ≃ₜ E} (hsem : ∀ x : E, P (F x) = f (P x))
    (hexp : IsTwoSidedExpansive f) (hshad : HasTwoSidedShadowing f)
    {lam ε r₀ : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcon_s : ∀ a b : E, b ∈ localStableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (k : ℤ)) a) ((F ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (-(k : ℤ))) a) ((F ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u F ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 u F ε (hpos a))
      (hb : IsLocalProductChart 1 u F ε (hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂,
          hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y))) :
    ∃ (x₀ : E) (k : ℕ) (_ : 0 < k) (g : deck P),
      g • (F ^ (k : ℤ)) x₀ = x₀ ∧
      (∀ a b : E, LeafLt F hpos a b ↔
        LeafLt F hpos (g • (F ^ (k : ℤ)) a) (g • (F ^ (k : ℤ)) b)) := by
  obtain ⟨e₀⟩ := PathConnectedSpace.nonempty (X := E)
  have : Nonempty M := ⟨P e₀⟩
  obtain ⟨m₀, k, hk_pos, hm₀⟩ := exists_periodicPt_of_expansive_shadowing hexp hshad
  have hsurj : Function.Surjective P := by
    have hopen : IsOpen (Set.range P) := hP.isOpenMap.isOpen_range
    have hclosed : IsClosed (Set.range P) := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro x hx
      obtain ⟨_, U, hxU, hU, _, H, _⟩ := hP x
      refine Filter.mem_of_superset (hU.mem_nhds hxU) fun y hy hyR ↦ ?_
      obtain ⟨e, rfl⟩ := hyR
      exact hx ⟨(H ⟨e, hy⟩).2.1, (H ⟨e, hy⟩).2.2⟩
    exact Set.range_eq_univ.mp
      ((isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left
        (Set.Nonempty.ne_empty ⟨P e₀, e₀, rfl⟩))
  obtain ⟨x₀, hx₀⟩ := hsurj m₀
  have hsem_zpow : ∀ (j : ℕ) (x : E),
      P ((F ^ (j : ℤ)) x) = (f ^ (j : ℤ)) (P x) := fun j x ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show ((j + 1 : ℕ) : ℤ) = 1 + (j : ℤ) by omega, zpow_add, zpow_add,
        zpow_one, zpow_one, Homeomorph.mul_apply, Homeomorph.mul_apply, hsem, ih]
  have hPx : P ((F ^ (k : ℤ)) x₀) = P x₀ := by rw [hsem_zpow, hx₀, hm₀]
  obtain ⟨g, hg⟩ := exists_deck_smul_eq hP hPx
  let H : E ≃ₜ E := (F ^ (k : ℤ)).trans g.1
  obtain ⟨hFs, hFu⟩ := zpow_preserves_stableSet_and_unstableSet F (k : ℤ)
  obtain ⟨hgs, hgu⟩ := deck_preserves_stableSet_and_unstableSet hdeck_iso hsem g
  have hH_dich := leafPreserving_leafLt_dichotomy hlam hε hr₀ hcon_s hcon_u hpos hh hinc H
    (fun a b ↦ (hFs a b).trans (hgs _ _)) (fun a b ↦ (hFu a b).trans (hgu _ _))
  rcases hH_dich with hHp | hHr
  · exact ⟨x₀, k, hk_pos, g, hg, hHp⟩
  · -- Square `H`: `H (H x) = (g * g') • (F ^ (2 * k)) x` preserves orientation & fixes `x₀`.
    obtain ⟨g', -, hg'_eq⟩ := exists_deck_conj_zpow hsem (k : ℤ) g
    refine ⟨x₀, 2 * k, by omega, g * g', ?_, ?_⟩
    · have hsq : ∀ x : E, (g * g') • (F ^ ((2 * k : ℕ) : ℤ)) x = H (H x) := fun x ↦ by
        rw [show ((2 * k : ℕ) : ℤ) = (k : ℤ) + (k : ℤ) by push_cast; ring, zpow_add,
          Homeomorph.mul_apply, mul_smul, ← hg'_eq]
        rfl
      rw [hsq, show H x₀ = x₀ from hg, show H x₀ = x₀ from hg]
    · intro a b
      have hsq : ∀ x : E, (g * g') • (F ^ ((2 * k : ℕ) : ℤ)) x = H (H x) := fun x ↦ by
        rw [show ((2 * k : ℕ) : ℤ) = (k : ℤ) + (k : ℤ) by push_cast; ring, zpow_add,
          Homeomorph.mul_apply, mul_smul, ← hg'_eq]
        rfl
      rw [hsq a, hsq b]
      exact (hHr a b).trans (hHr (H b) (H a))

end DeckAndPeriodic

/-! ### 3. Leaf-order trichotomy under Hausdorffness and openness of unstable saturations -/

section GlobalIntersectionOfHausdorff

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

/-- Symmetric Hausdorff comparability: if `E / W^u(f)` is Hausdorff, then `b ∈ V_-(a)` implies
`LeafLt f hpos b a`, giving full trichotomy on unstable leaves. -/
theorem leafLt_trichotomy_of_t2
    (ht2 : ∀ x₁ x₂ : E, ∀ y z : ℕ → E,
      Tendsto y atTop (nhds x₁) → Tendsto z atTop (nhds x₂) →
      (∀ k : ℕ, z k ∈ unstableSet f (y k)) → x₂ ∈ unstableSet f x₁)
    (a b : E) :
    b ∈ unstableSet f a ∨ LeafLt f hpos a b ∨ LeafLt f hpos b a := by
  by_cases hu : b ∈ unstableSet f a
  · exact Or.inl hu
  · have hsa := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc a
    have hsb := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc b
    rcases (hsa.2.2.2.2.2.1 ▸ hu :
        b ∈ unstableHalfNeg f hpos a ∪ unstableHalfPos f hpos a) with hb_neg | hb_pos
    · -- Need `a ∈ unstableHalfPos f hpos b`.
      have ha_not_u : a ∉ unstableSet f b := fun h ↦ hu (mem_unstableSet_comm.mp h)
      rcases (hsb.2.2.2.2.2.1 ▸ ha_not_u :
          a ∈ unstableHalfNeg f hpos b ∪ unstableHalfPos f hpos b) with ha_neg | ha_pos
      · -- Rule out `b ∈ V_-(a) ∧ a ∈ V_-(b)` via the same clopen partition on `V_-(a)`.
        exfalso
        let A : Set E := {z ∈ unstableHalfNeg f hpos a | a ∈ unstableHalfPos f hpos z}
        let B : Set E := {z ∈ unstableHalfNeg f hpos a | a ∈ unstableHalfNeg f hpos z}
        have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun z hzA hzB ↦
          Set.disjoint_left.mp
            (unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc z).2.2.2.2.1
            hzB.2 hzA.2
        have hAB_union : unstableHalfNeg f hpos a ⊆ A ∪ B := fun z hz ↦ by
          have haz : a ∉ unstableSet f z := fun h ↦
            notMem_unstableHalfNeg_self f hpos a
              ((unstableHalfSpaces_saturated hlam hε hr₀ hcon_s hcon_u hpos hh hinc h).1 hz)
          have hsz := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc z
          rcases (hsz.2.2.2.2.2.1 ▸ haz :
              a ∈ unstableHalfNeg f hpos z ∪ unstableHalfPos f hpos z) with h1 | h2
          · exact Or.inr ⟨hz, h1⟩
          · exact Or.inl ⟨hz, h2⟩
        have hA_open : IsOpen A := by
          rw [Metric.isOpen_iff]
          rintro z ⟨hz_neg, ha_pos'⟩
          by_contra hnot; push Not at hnot
          have hex : ∀ n : ℕ, ∃ w ∈ Metric.ball z (min (r₀ / 2) (1 / ((n : ℝ) + 1))),
              w ∉ A := fun n ↦ by
            obtain ⟨w, hw1, hw2⟩ := Set.not_subset.mp
              (hnot (min (r₀ / 2) (1 / ((n : ℝ) + 1)))
                (lt_min (half_pos hr₀) (by positivity)))
            exact ⟨w, hw1, hw2⟩
          choose zn hzn_ball hzn_notA using hex
          have hzn_tend : Tendsto zn atTop (nhds z) := by
            rw [Metric.tendsto_atTop]; intro δ hδ
            obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
            refine ⟨N, fun n hn ↦ lt_of_lt_of_le (hzn_ball n) ((min_le_right _ _).trans ?_)⟩
            exact (one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le
          have hsz := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc z
          let p₀ : E := hpos z (realEquivEuclideanOne 1, 0)
          have hp₀_pos : p₀ ∈ unstableHalfPos f hpos z := by
            apply (hsz.2.2.2.2.2.2 z (mem_unstableSet_self f z) p₀ ⟨_, rfl⟩).2
            rw [chartCoordS_apply, realEquivEuclideanOne_apply]; exact zero_lt_one
          have hjoin := hsz.2.2.2.1.joinedIn a ha_pos' p₀ hp₀_pos
          let γ := hjoin.somePath
          have hev_a : ∀ᶠ n in atTop, zn n ∈ unstableHalfNeg f hpos a :=
            hzn_tend.eventually (hsa.1.mem_nhds hz_neg)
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
            have hn_a : zn n ∈ unstableHalfNeg f hpos a := (hN n (Nat.le_add_left N k)).1
            have hn_s : chartCoordS (hpos z) (hh z).1.1 (zn n) < 1 := (hN n (Nat.le_add_left N k)).2
            have hn_B : a ∈ unstableHalfNeg f hpos (zn n) := by
              rcases hAB_union hn_a with h | h
              · exact (hzn_notA n h).elim
              · exact h.2
            have hn_in : zn n ∈ Set.range (hpos z) := (hh z).2.2.1
              (lt_of_lt_of_le (hzn_ball n) ((min_le_left _ _).trans (half_lt_self hr₀).le))
            have hp₀_gt : LeafLt f hpos (zn n) p₀ := by
              apply leafLt_of_chartCoordS_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc
                hn_in ⟨_, rfl⟩
              rwa [chartCoordS_apply, realEquivEuclideanOne_apply]
            have hsn := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc (zn n)
            by_contra hno; push Not at hno
            have hsub : Set.range γ ⊆
                unstableHalfNeg f hpos (zn n) ∪ unstableHalfPos f hpos (zn n) := by
              rintro _ ⟨t, rfl⟩; rw [hsn.2.2.2.2.2.1]; exact hno t
            obtain ⟨w, -, hw1, hw2⟩ := (isPreconnected_range γ.continuous) _ _
              hsn.1 hsn.2.1 hsub
              ⟨a, ⟨0, γ.source⟩, hn_B⟩ ⟨p₀, ⟨1, γ.target⟩, hp₀_gt.1⟩
            exact Set.disjoint_left.mp hsn.2.2.2.2.1 hw1 hw2
          choose tk htk using hhit
          obtain ⟨t₀, -, φ, hφ_mono, hφ_tend⟩ :=
            isCompact_univ.tendsto_subseq (fun k ↦ Set.mem_univ (tk k))
          have hmem_z : γ t₀ ∈ unstableSet f z := ht2 z (γ t₀) (fun k ↦ zn (φ k + N))
            (fun k ↦ γ (tk (φ k)))
            (hzn_tend.comp ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop))
            (γ.continuous.continuousAt.tendsto.comp hφ_tend) (fun k ↦ htk (φ k))
          exact ((mem_unstableHalfPos_iff f hpos z (γ t₀)).mp
            (hjoin.somePath_mem t₀)).target_mem hmem_z
        have hB_open : IsOpen B := by
          rw [Metric.isOpen_iff]
          rintro z ⟨hz_neg, ha_neg'⟩
          by_contra hnot; push Not at hnot
          have hex : ∀ n : ℕ, ∃ w ∈ Metric.ball z (min (r₀ / 2) (1 / ((n : ℝ) + 1))),
              w ∉ B := fun n ↦ by
            obtain ⟨w, hw1, hw2⟩ := Set.not_subset.mp
              (hnot (min (r₀ / 2) (1 / ((n : ℝ) + 1)))
                (lt_min (half_pos hr₀) (by positivity)))
            exact ⟨w, hw1, hw2⟩
          choose zn hzn_ball hzn_notB using hex
          have hzn_tend : Tendsto zn atTop (nhds z) := by
            rw [Metric.tendsto_atTop]; intro δ hδ
            obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
            refine ⟨N, fun n hn ↦ lt_of_lt_of_le (hzn_ball n) ((min_le_right _ _).trans ?_)⟩
            exact (one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le
          have hsz := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc z
          let q₀ : E := hpos z (realEquivEuclideanOne (-1), 0)
          have hq₀_neg : q₀ ∈ unstableHalfNeg f hpos z := by
            apply (hsz.2.2.2.2.2.2 z (mem_unstableSet_self f z) q₀ ⟨_, rfl⟩).1
            rw [chartCoordS_apply, realEquivEuclideanOne_apply]; norm_num
          have hjoin := hsz.2.2.1.joinedIn a ha_neg' q₀ hq₀_neg
          let γ := hjoin.somePath
          have hev_a : ∀ᶠ n in atTop, zn n ∈ unstableHalfNeg f hpos a :=
            hzn_tend.eventually (hsa.1.mem_nhds hz_neg)
          have hcont_s : ContinuousAt (chartCoordS (hpos z) (hh z).1.1) z :=
            (continuousOn_chartCoordS (hh z).1.1).continuousAt
              ((hh z).1.1.isOpen_range.mem_nhds ⟨(0, 0), (hh z).2.1⟩)
          have hz0 : chartCoordS (hpos z) (hh z).1.1 z = 0 := by
            calc chartCoordS (hpos z) (hh z).1.1 z
                = chartCoordS (hpos z) (hh z).1.1 (hpos z (0, 0)) := congrArg _ (hh z).2.1.symm
              _ = 0 := by rw [chartCoordS_apply]; rfl
          have hev_s : ∀ᶠ n in atTop, (-1 : ℝ) < chartCoordS (hpos z) (hh z).1.1 (zn n) :=
            (hcont_s.tendsto.comp hzn_tend).eventually
              (by rw [hz0]; exact Ioi_mem_nhds (by norm_num))
          obtain ⟨N, hN⟩ := (hev_a.and hev_s).exists_forall_of_atTop
          have hhit : ∀ k : ℕ, ∃ t : unitInterval,
              γ t ∈ unstableSet f (zn (k + N)) := fun k ↦ by
            let n := k + N
            have hn_a : zn n ∈ unstableHalfNeg f hpos a := (hN n (Nat.le_add_left N k)).1
            have hn_s : (-1 : ℝ) < chartCoordS (hpos z) (hh z).1.1 (zn n) :=
              (hN n (Nat.le_add_left N k)).2
            have hn_A : a ∈ unstableHalfPos f hpos (zn n) := by
              rcases hAB_union hn_a with h | h
              · exact h.2
              · exact (hzn_notB n h).elim
            have hn_in : zn n ∈ Set.range (hpos z) := (hh z).2.2.1
              (lt_of_lt_of_le (hzn_ball n) ((min_le_left _ _).trans (half_lt_self hr₀).le))
            have hq₀_lt : LeafLt f hpos q₀ (zn n) := by
              apply leafLt_of_chartCoordS_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc
                ⟨_, rfl⟩ hn_in
              rwa [chartCoordS_apply, realEquivEuclideanOne_apply]
            have hsn := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc (zn n)
            by_contra hno; push Not at hno
            have hsub : Set.range γ ⊆
                unstableHalfPos f hpos (zn n) ∪ unstableHalfNeg f hpos (zn n) := by
              rintro _ ⟨t, rfl⟩; rw [Set.union_comm, hsn.2.2.2.2.2.1]; exact hno t
            obtain ⟨w, -, hw1, hw2⟩ := (isPreconnected_range γ.continuous) _ _
              hsn.2.1 hsn.1 hsub
              ⟨a, ⟨0, γ.source⟩, hn_A⟩ ⟨q₀, ⟨1, γ.target⟩, hq₀_lt.2⟩
            exact Set.disjoint_left.mp hsn.2.2.2.2.1 hw2 hw1
          choose tk htk using hhit
          obtain ⟨t₀, -, φ, hφ_mono, hφ_tend⟩ :=
            isCompact_univ.tendsto_subseq (fun k ↦ Set.mem_univ (tk k))
          have hmem_z : γ t₀ ∈ unstableSet f z := ht2 z (γ t₀) (fun k ↦ zn (φ k + N))
            (fun k ↦ γ (tk (φ k)))
            (hzn_tend.comp ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop))
            (γ.continuous.continuousAt.tendsto.comp hφ_tend) (fun k ↦ htk (φ k))
          exact ((mem_unstableHalfNeg_iff f hpos z (γ t₀)).mp
            (hjoin.somePath_mem t₀)).target_mem hmem_z
        have hA_ne : (unstableHalfNeg f hpos a ∩ A).Nonempty := by
          let p₁ : E := hpos a (realEquivEuclideanOne (-1), 0)
          have hlt : LeafLt f hpos p₁ a := by
            apply leafLt_of_chartCoordS_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc
              ⟨_, rfl⟩ ⟨(0, 0), (hh a).2.1⟩
            have ha0 : chartCoordS (hpos a) (hh a).1.1 a = 0 := by
              calc chartCoordS (hpos a) (hh a).1.1 a
                  = chartCoordS (hpos a) (hh a).1.1 (hpos a (0, 0)) := congrArg _ (hh a).2.1.symm
                _ = 0 := by rw [chartCoordS_apply]; rfl
            rw [ha0, chartCoordS_apply, realEquivEuclideanOne_apply]; norm_num
          exact ⟨p₁, hlt.2, hlt.2, hlt.1⟩
        obtain ⟨w, -, hwA, hwB⟩ := hsa.2.2.1.isConnected.isPreconnected A B hA_open hB_open
          hAB_union hA_ne ⟨b, hb_neg, hb_neg, ha_neg⟩
        exact Set.disjoint_left.mp hAB_disj hwA hwB
      · exact Or.inr (Or.inr ⟨ha_pos, hb_neg⟩)
    · exact Or.inr (Or.inl
        ((leafLt_iff_mem_unstableHalfPos_of_t2 hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          ht2 a b).mpr hb_pos))

omit [LocallyPathConnectedSpace E] in
/-- Saturation `U(x) := ⋃_{z ∈ W^s(f, x)} W^u(f, z)` is open in `E`. -/
theorem isOpen_unstableSaturation_stableSet (x : E) :
    IsOpen {y : E | (stableSet f x ∩ unstableSet f y).Nonempty} := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨z, hzs, hzu⟩
  let U : Set E := {w : E | (stableSet f x ∩ unstableSet f w).Nonempty}
  let L : Set E := unstableSet f z
  -- Helper: within a single chart `hpos a`, `U ∈ nhds` transfers along unstable plaques.
  have hstep : ∀ a ∈ L, ∀ b ∈ L,
      b ∈ Set.range (hpos a) → (U ∈ nhds a ↔ U ∈ nhds b) := by
    intro a ha b hb hba
    have hsat : ∀ w₁ w₂ : E, w₁ ∈ Set.range (hpos a) → w₂ ∈ Set.range (hpos a) →
        chartCoordS (hpos a) (hh a).1.1 w₁ = chartCoordS (hpos a) (hh a).1.1 w₂ →
        (w₁ ∈ U ↔ w₂ ∈ U) := fun w₁ w₂ hw₁ hw₂ hs ↦ by
      have hu : w₂ ∈ unstableSet f w₁ :=
        localUnstableSet_subset_unstableSet_of_exp hlam hcon_u w₁
          ((mem_localUnstableSet_iff_chartCoordS_eq (hh a).1 hw₁ hw₂).mpr hs)
      constructor <;> rintro ⟨v, hvs, hvu⟩
      · exact ⟨v, hvs, mem_unstableSet_trans (mem_unstableSet_comm.mp hu) hvu⟩
      · exact ⟨v, hvs, mem_unstableSet_trans hu hvu⟩
    have hdir : ∀ c₁ c₂ : E, c₁ ∈ Set.range (hpos a) → c₂ ∈ Set.range (hpos a) →
        chartCoordS (hpos a) (hh a).1.1 c₁ = chartCoordS (hpos a) (hh a).1.1 c₂ →
        U ∈ nhds c₁ → U ∈ nhds c₂ := by
      intro c₁ c₂ hc₁ hc₂ hsc hc₁U
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hc₁U
      let sc : ℝ := chartCoordS (hpos a) (hh a).1.1 c₁
      let uc₁ := chartCoordU (hpos a) (hh a).1.1 c₁
      have hc₁_eq : hpos a (realEquivEuclideanOne sc, uc₁) = c₁ := by
        obtain ⟨⟨s₀, u₀⟩, rfl⟩ := hc₁
        dsimp only [sc, uc₁]; rw [chartCoordS_apply, chartCoordU_apply]
        congr 1
        exact Prod.ext (by ext i; fin_cases i; simp [realEquivEuclideanOne_apply]) rfl
      have hcont : Continuous (fun s : ℝ ↦ hpos a (realEquivEuclideanOne s, uc₁)) :=
        (hh a).1.1.continuous.comp
          ((realEquivEuclideanOne.continuous.comp continuous_id).prodMk continuous_const)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp
        (Metric.isOpen_ball.preimage hcont) sc
        (show hpos a (realEquivEuclideanOne sc, uc₁) ∈ Metric.ball c₁ r from
          hc₁_eq.symm ▸ Metric.mem_ball_self hr_pos)
      have hopen_s : IsOpen {w ∈ Set.range (hpos a) |
          chartCoordS (hpos a) (hh a).1.1 w ∈ Metric.ball sc δ} := by
        rw [isOpen_iff_mem_nhds]
        intro w hw
        have h1 : Set.range (hpos a) ∈ nhds w := (hh a).1.1.isOpen_range.mem_nhds hw.1
        have h2 : ContinuousAt (chartCoordS (hpos a) (hh a).1.1) w :=
          (continuousOn_chartCoordS (hh a).1.1).continuousAt h1
        exact Filter.inter_mem h1 (h2.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hw.2))
      refine Filter.mem_of_superset
        (hopen_s.mem_nhds ⟨hc₂, hsc ▸ Metric.mem_ball_self hδ_pos⟩) fun w hw ↦ ?_
      let sw := chartCoordS (hpos a) (hh a).1.1 w
      have hw'_in : hpos a (realEquivEuclideanOne sw, uc₁) ∈ U := hr_sub (hδ_sub hw.2)
      exact (hsat _ w ⟨_, rfl⟩ hw.1
        (by rw [chartCoordS_apply, realEquivEuclideanOne_apply])).mp hw'_in
    have ha_in : a ∈ Set.range (hpos a) := ⟨(0, 0), (hh a).2.1⟩
    have hba_u : b ∈ unstableSet f a := mem_unstableSet_trans (mem_unstableSet_comm.mp ha) hb
    have hloc_ba : b ∈ localUnstableSet f ε a := by
      have hmem : b ∈ unstableSet f a ∩ Set.range (hpos a) := ⟨hba_u, hba⟩
      rw [unstableSet_inter_range_chart_eq_plaque hlam hε hr₀ hcon_s hcon_u hpos hh hinc
        (mem_unstableSet_self f a) ha_in] at hmem
      exact hmem.1
    have hs_eq : chartCoordS (hpos a) (hh a).1.1 a = chartCoordS (hpos a) (hh a).1.1 b :=
      (mem_localUnstableSet_iff_chartCoordS_eq (hh a).1 ha_in hba).mp hloc_ba
    exact ⟨hdir a b ha_in hba hs_eq, hdir b a hba ha_in hs_eq.symm⟩
  let S : Set ↥L := {a | U ∈ nhds a.1}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨a, ha⟩ haS
    refine Filter.mem_of_superset
      (((hh a).1.1.isOpen_range.preimage continuous_subtype_val).mem_nhds
        ⟨(0, 0), (hh a).2.1⟩) fun ⟨b, hb⟩ hba ↦ (hstep a ha b hb hba).mp haS
  have hSc_open : IsOpen Sᶜ := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨a, ha⟩ haS
    refine Filter.mem_of_superset
      (((hh a).1.1.isOpen_range.preimage continuous_subtype_val).mem_nhds
        ⟨(0, 0), (hh a).2.1⟩) fun ⟨b, hb⟩ hba hbS ↦ haS ((hstep a ha b hb hba).mpr hbS)
  have hz_mem : (⟨z, mem_unstableSet_self f z⟩ : ↥L) ∈ S := by
    refine Filter.mem_of_superset ((hh z).1.1.isOpen_range.mem_nhds ⟨(0, 0), (hh z).2.1⟩)
      fun w hw ↦ ?_
    obtain ⟨⟨s, v⟩, rfl⟩ := hw
    refine ⟨hpos z (s, 0), ?_, ?_⟩
    · have hloc : hpos z (s, 0) ∈ localStableSet f ε z := by
        have h1 : hpos z (s, 0) ∈ localStableSet f ε (hpos z (0, 0)) ∩ Set.range (hpos z) :=
          ((hh z).1.2 0 0).1 ▸ ⟨(s, 0), ⟨Set.mem_univ _, rfl⟩, rfl⟩
        rw [(hh z).2.1] at h1; exact h1.1
      exact mem_stableSet_trans hzs (localStableSet_subset_stableSet_of_exp hlam hcon_s z hloc)
    · have hloc : hpos z (s, 0) ∈ localUnstableSet f ε (hpos z (s, v)) := by
        have h1 : hpos z (s, 0) ∈ hpos z '' ({s} ×ˢ Set.univ) :=
          ⟨(s, 0), ⟨rfl, Set.mem_univ _⟩, rfl⟩
        rw [((hh z).1.2 s v).2] at h1
        exact h1.1
      exact localUnstableSet_subset_unstableSet_of_exp hlam hcon_u _ hloc
  have hL_conn : ConnectedSpace ↥L := by
    obtain ⟨e_u⟩ := exists_unstableSet_homeomorph_euclideanSpace
      hlam hε hr₀ hcon_s hcon_u hpos hh hinc z
    exact e_u.symm.surjective.connectedSpace e_u.symm.continuous
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩
      ⟨⟨z, mem_unstableSet_self f z⟩, hz_mem⟩
  exact (hS_univ ▸ Set.mem_univ (⟨y, mem_unstableSet_comm.mp hzu⟩ : ↥L) :
    (⟨y, mem_unstableSet_comm.mp hzu⟩ : ↥L) ∈ S)

end GlobalIntersectionOfHausdorff

end Dynamics

