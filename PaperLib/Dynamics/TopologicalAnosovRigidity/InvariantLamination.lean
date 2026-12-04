module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.StableTube

/-!
# Proper Invariant Unstable-Saturated Laminations and One-Sided Fixed Points

This module establishes the first half of unstable-leaf orbit density (Link A, Steps A1–A2) on the
universal cover `E` of a codimension-one topological Anosov homeomorphism:

- `Dynamics.closure_unstableSaturated`: the closure of any `W^u`-saturated set is `W^u`-saturated.
- `Dynamics.mem_unstableSet_of_posRay_disjoint_of_dist_lt`: two `< r₀`-close points in a
  `W^u`-saturated set `Λ` whose positive stable rays avoid `Λ` lie on the same unstable leaf.
- `Dynamics.exists_proper_invariant_unstableSaturated_of_not_dense`: if the `Γ`-orbit of an
  unstable leaf `W^u(z₀)` is not dense, the closing lemma yields a proper closed nonempty
  `Γ`-invariant `W^u`-saturated set `Λ` invariant under an orientation-preserving iterate `F^m`.
- `Dynamics.exists_boundary_stable_gap`: every proper closed nonempty `W^u`-saturated set admits a
  maximal open complementary stable interval `(a₀, b₀)` (in either the positive or negative `LeafLt`
  direction).
- `Dynamics.exists_fixedPt_posRay_disjoint_of_boundary_gap`: transporting a positive stable gap
  backward under `F^{-m}` and closing up produces a lifted periodic point `p₁ ∈ Λ` fixed by an
  orientation- and `Λ`-preserving map `H₁ = g₁ • F^{k₁}` (`k₁ > 0`, `g₁ ∈ Γ`) whose entire open
  positive stable ray `W^s_+(p₁)` is disjoint from `Λ`.
-/

open Filter Topology

namespace Dynamics

@[expose] public section

section SaturationHelpers

variable {E : Type*} [MetricSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
variable {u : ℕ} {F : E ≃ₜ E} {lam ε r₀ : ℝ}

omit [LocallyPathConnectedSpace E] in
/-- The closure of any `W^u`-saturated subset of `E` is again `W^u`-saturated. -/
theorem closure_unstableSaturated
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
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
    {S : Set E} (hS : ∀ x ∈ S, unstableSet F x ⊆ S) :
    ∀ x ∈ closure S, unstableSet F x ⊆ closure S := by
  intro x hx y hyx
  rw [Metric.mem_closure_iff]
  intro δ hδ
  have hcont : ContinuousAt (fun s : EuclideanSpace ℝ (Fin 1) ↦ hpos y (s, 0)) 0 :=
    ((hh y).1.1.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  have h0eq : hpos y (0, 0) = y := (hh y).2.1
  obtain ⟨δs, hδs_pos, hδs⟩ := Metric.continuousAt_iff.mp hcont δ hδ
  let V : Set E := {q : E |
    (hpos y '' (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) δs ×ˢ {(0 : _)}) ∩
      unstableSet F q).Nonempty}
  have hV_open : IsOpen V :=
    isOpen_unstableSaturation_plaque hlam hε hr₀ hcon_s hcon_u hpos hh hinc y δs
  have hxV : x ∈ V :=
    ⟨y, ⟨(0, 0), ⟨Metric.mem_ball_self hδs_pos, rfl⟩, h0eq⟩, hyx⟩
  obtain ⟨x', hx'V, hx'S⟩ := mem_closure_iff.mp hx V hV_open hxV
  obtain ⟨w, ⟨⟨s, v⟩, ⟨hs, hv⟩, rfl⟩, hwu⟩ := hx'V
  simp only [Set.mem_singleton_iff] at hv
  subst hv
  refine ⟨hpos y (s, 0), hS x' hx'S hwu, ?_⟩
  rw [dist_comm]
  have hds := hδs (by simpa only [Metric.mem_ball] using hs)
  rwa [h0eq] at hds

/-- If two points `x, y ∈ Λ` in a `W^u`-saturated set `Λ` satisfy `dist x y < r₀` and neither has
any point of `Λ` on its open positive stable ray, then `y ∈ unstableSet F x`. -/
theorem mem_unstableSet_of_posRay_disjoint_of_dist_lt
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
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
    {Λ : Set E} (hΛ_u : ∀ z ∈ Λ, unstableSet F z ⊆ Λ)
    {x y : E} (hxΛ : x ∈ Λ) (hyΛ : y ∈ Λ) (hdist : dist x y < r₀)
    (hx_disj : ∀ w ∈ stableSet F x, LeafLt F hpos x w → w ∉ Λ)
    (hy_disj : ∀ w ∈ stableSet F y, LeafLt F hpos y w → w ∉ Λ) :
    y ∈ unstableSet F x := by
  have hno_lt : ∀ a b : E, a ∈ Λ → b ∈ Λ → dist a b < r₀ →
      (∀ w ∈ stableSet F a, LeafLt F hpos a w → w ∉ Λ) → ¬ LeafLt F hpos a b := by
    intro a b _ hbΛ hab ha_disj hlt
    have hb_in : b ∈ Set.range (hpos a) := (hh a).2.2.1 (by rwa [Metric.mem_ball, dist_comm])
    let sb : ℝ := chartCoordS (hpos a) (hh a).1.1 b
    let q : E := hpos a (realEquivEuclideanOne sb, 0)
    have hq_s : q ∈ stableSet F a := by
      have hloc : q ∈ localStableSet F ε a := by
        rw [mem_localStableSet_iff_chartCoordU_eq (hh a).1 ⟨(0, 0), (hh a).2.1⟩ ⟨_, rfl⟩,
          chartCoordU_apply]
        calc chartCoordU (hpos a) (hh a).1.1 a
            = chartCoordU (hpos a) (hh a).1.1 (hpos a (0, 0)) := congrArg _ (hh a).2.1.symm
          _ = 0 := chartCoordU_apply (hh a).1.1 0 0
      exact localStableSet_subset_stableSet_of_exp hlam hcon_s a hloc
    have hq_u : q ∈ unstableSet F b := by
      have hloc : q ∈ localUnstableSet F ε b := by
        rw [mem_localUnstableSet_iff_chartCoordS_eq (hh a).1 hb_in ⟨_, rfl⟩,
          chartCoordS_apply, realEquivEuclideanOne_apply]
      exact localUnstableSet_subset_unstableSet_of_exp hlam hcon_u b hloc
    have haq : LeafLt F hpos a q :=
      leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
        (mem_unstableSet_self F a) hq_u hlt
    exact ha_disj q hq_s haq (hΛ_u b hbΛ hq_u)
  rcases mem_unstableSet_or_leafLt_of_dist_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc hdist with
    hu | hxy | hyx
  · exact hu
  · exact (hno_lt x y hxΛ hyΛ hdist hx_disj hxy).elim
  · exact (hno_lt y x hyΛ hxΛ (dist_comm x y ▸ hdist) hy_disj hyx).elim

end SaturationHelpers

section ProperInvariantLamination

variable {E M : Type*} [MetricSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
variable [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
variable {P : E → M} {f : M ≃ₜ M} {u : ℕ} {F : E ≃ₜ E} {lam ε r₀ r₁ : ℝ}

/-- **Step A1**: If the `Γ`-orbit of an unstable leaf `W^u(F, z₀)` is not dense in `E`, then the
closing lemma produces a proper closed nonempty `Γ`-invariant `W^u`-saturated subset `Λ ⊆ E`
invariant under both `F^m` and `F^{-m}` for some `m > 0` such that `F^m` preserves `LeafLt`. -/
theorem exists_proper_invariant_unstableSaturated_of_not_dense
    (hP : IsCoveringMap P) (hr₁ : 0 < r₁)
    (hP_lip : ∀ a b : E, dist (P a) (P b) ≤ dist a b)
    (hP_lift : ∀ (a : E) (y : M), dist (P a) y < r₁ → ∃! b : E, dist a b < r₁ ∧ P b = y)
    (hP_loc_iso : ∀ a b : E, dist a b < r₁ → dist a b = dist (P a) (P b))
    (hdeck_iso : ∀ g : deck P, Isometry (fun x : E ↦ g • x))
    (hsem : ∀ x : E, P (F x) = f (P x))
    (hexp : IsTwoSidedExpansive f) (hshad : HasTwoSidedShadowing f)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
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
    (Γ : Subgroup (deck P))
    (hΓ_idx : ∀ g₁ g₂ : deck P, g₁ ∉ Γ → g₂ ∉ Γ → g₁⁻¹ * g₂ ∈ Γ)
    (hΓ_norm : ∀ g ∈ Γ, ∀ m : ℤ, ∃ h ∈ Γ, ∀ x : E, (F ^ m) (g • x) = h • (F ^ m) x)
    (z₀ : E)
    (hnd : closure (⋃ g ∈ Γ, (fun x : E ↦ g • x) '' unstableSet F z₀) ≠ Set.univ) :
    ∃ (Λ : Set E) (m : ℕ), 0 < m ∧
      IsClosed Λ ∧ Λ.Nonempty ∧ Λ ≠ Set.univ ∧
      (∀ g ∈ Γ, ∀ x ∈ Λ, g • x ∈ Λ) ∧
      (∀ x ∈ Λ, unstableSet F x ⊆ Λ) ∧
      (∀ x ∈ Λ, (F ^ (m : ℤ)) x ∈ Λ) ∧
      (∀ x ∈ Λ, (F ^ (-(m : ℤ))) x ∈ Λ) ∧
      (∀ a b : E, LeafLt F hpos a b ↔ LeafLt F hpos ((F ^ (m : ℤ)) a) ((F ^ (m : ℤ)) b)) := by
  have hsem_zpow : ∀ (n : ℤ) (x : E), P ((F ^ n) x) = (f ^ n) (P x) := by
    intro n
    have hnat : ∀ (k : ℕ) (x : E), P ((F ^ (k : ℤ)) x) = (f ^ (k : ℤ)) (P x) := fun k ↦ by
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [show ((k + 1 : ℕ) : ℤ) = 1 + (k : ℤ) by omega, zpow_add, zpow_one,
          Homeomorph.mul_apply, hsem, ih, zpow_add, zpow_one, Homeomorph.mul_apply]
    intro x
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · exact hnat k x
    · apply (f ^ (k : ℤ)).injective
      rw [← hnat k, ← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
        Homeomorph.one_apply, ← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
        Homeomorph.one_apply]
  let S₀ : Set E := ⋃ g ∈ Γ, (fun x : E ↦ g • x) '' unstableSet F z₀
  let K₀ : Set E := closure S₀
  have hS₀_u : ∀ x ∈ S₀, unstableSet F x ⊆ S₀ := by
    intro x hx y hyx
    rcases Set.mem_iUnion₂.mp hx with ⟨g, hg, w, hw, rfl⟩
    have hgu := (deck_preserves_stableSet_and_unstableSet hdeck_iso hsem g).2
    have hwy : g⁻¹ • y ∈ unstableSet F w := by
      exact (hgu w (g⁻¹ • y)).mpr (by rwa [smul_inv_smul])
    exact Set.mem_iUnion₂.mpr ⟨g, hg, g⁻¹ • y, mem_unstableSet_trans hw hwy, smul_inv_smul g y⟩
  have hK₀_u : ∀ x ∈ K₀, unstableSet F x ⊆ K₀ :=
    closure_unstableSaturated hlam hε hr₀ hcon_s hcon_u hpos hh hinc hS₀_u
  have hK₀_Γ : ∀ g ∈ Γ, ∀ x ∈ K₀, g • x ∈ K₀ := by
    intro g hg x hx
    have himg : g.1 '' S₀ ⊆ S₀ := by
      rintro _ ⟨y, hy, rfl⟩
      rcases Set.mem_iUnion₂.mp hy with ⟨g', hg', w, hw, rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨g * g', Γ.mul_mem hg hg', w, hw, by
        change (g * g') • w = g • (g' • w); rw [mul_smul]⟩
    have hmem : g • x ∈ g.1 '' closure S₀ := ⟨x, hx, rfl⟩
    rw [g.1.image_closure S₀] at hmem
    exact closure_mono himg hmem
  obtain ⟨K, hK_comp, hK_cov⟩ :=
    exists_compact_fundamental_domain hP hr₁ hP_lift hP_loc_iso Γ hΓ_idx
  -- Backward `Γ`-limit set `A` of `z₀`.
  let A : Set E := {a : E | ∀ η > 0, ∀ N : ℕ,
    ∃ j ≥ N, ∃ g ∈ Γ, dist (g • (F ^ (-(j : ℤ))) z₀) a < η}
  have hA_ne : A.Nonempty := by
    choose gseq hgseq_mem hgseq_K using fun j : ℕ ↦ hK_cov ((F ^ (-(j : ℤ))) z₀)
    obtain ⟨a₀, -, φ, hφ_mono, hφ_tend⟩ := hK_comp.tendsto_subseq hgseq_K
    refine ⟨a₀, fun η hη N ↦ ?_⟩
    obtain ⟨I, hI⟩ := Metric.tendsto_atTop.mp hφ_tend η hη
    let i := max I N
    exact ⟨φ i, le_trans (le_max_right I N) (hφ_mono.id_le i),
      gseq (φ i), hgseq_mem (φ i), hI i (le_max_left I N)⟩
  have hA_Γ : ∀ g ∈ Γ, ∀ a ∈ A, g • a ∈ A := by
    intro g hg a ha η hη N
    obtain ⟨j, hj, g', hg', hd⟩ := ha η hη N
    refine ⟨j, hj, g * g', Γ.mul_mem hg hg', ?_⟩
    rw [mul_smul, (hdeck_iso g).dist_eq]; exact hd
  have hA_F : ∀ a ∈ A, F a ∈ A := by
    intro a ha η hη N
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp F.continuous.continuousAt η hη
    obtain ⟨j, hj, g, hg, hd⟩ := ha δ hδ_pos (N + 1)
    obtain ⟨h, hhΓ, hconj⟩ := hΓ_norm g hg 1
    refine ⟨j - 1, by omega, h, hhΓ, ?_⟩
    have h1 := hconj ((F ^ (-(j : ℤ))) z₀)
    rw [zpow_one] at h1
    have hexp_eq : F ((F ^ (-(j : ℤ))) z₀) = (F ^ (-((j - 1 : ℕ) : ℤ))) z₀ := by
      have hadd : (1 : ℤ) + -(j : ℤ) = -((j - 1 : ℕ) : ℤ) := by omega
      calc F ((F ^ (-(j : ℤ))) z₀) = ((F ^ (1 : ℤ)) * (F ^ (-(j : ℤ)))) z₀ := by
            rw [Homeomorph.mul_apply, zpow_one]
        _ = (F ^ ((1 : ℤ) + -(j : ℤ))) z₀ := by rw [zpow_add]
        _ = (F ^ (-((j - 1 : ℕ) : ℤ))) z₀ := by rw [hadd]
    rw [← hexp_eq, ← h1]
    exact hδ hd
  have hA_Fpow : ∀ (n : ℕ) (a : E), a ∈ A → (F ^ (n : ℤ)) a ∈ A := fun n ↦ by
    induction n with
    | zero => intro a ha; simpa using ha
    | succ n ih =>
      intro a ha
      rw [show ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) by omega, zpow_add, zpow_one, Homeomorph.mul_apply]
      exact hA_F _ (ih a ha)
  -- Find a periodic shadowing point `p̃` within `η₀` of some `u₁ ∈ A`.
  obtain ⟨a₀, ha₀⟩ := hA_ne
  obtain ⟨c, hc_pos, hexp_c⟩ := hexp
  let η₀ : ℝ := min (min (c / 3) (r₁ / 2)) (r₀ / 4)
  have hη₀_pos : 0 < η₀ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hη₀_c : η₀ ≤ c / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hη₀_r₁ : η₀ < r₁ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hη₀_r₀ : 2 * η₀ < r₀ := by
    have h1 : η₀ ≤ r₀ / 4 := min_le_right _ _
    linarith
  obtain ⟨δ', hδ'_pos, hshad_δ'⟩ := hshad η₀ hη₀_pos
  choose g' hg'_mem hg'_K using fun n : ℕ ↦ hK_cov ((F ^ (n : ℤ)) a₀)
  let useq : ℕ → E := fun n ↦ g' n • (F ^ (n : ℤ)) a₀
  obtain ⟨ulim, -, ψ, hψ_mono, hψ_tend⟩ := hK_comp.tendsto_subseq hg'_K
  obtain ⟨I, hI⟩ := Metric.tendsto_atTop.mp hψ_tend (δ' / 2) (half_pos hδ'_pos)
  let m₁ : ℕ := ψ I
  let m₂ : ℕ := ψ (I + 1)
  have hm_lt : m₁ < m₂ := hψ_mono (Nat.lt_succ_self I)
  let k : ℕ := m₂ - m₁
  have hk_pos : 0 < k := Nat.sub_pos_of_lt hm_lt
  have hmk : m₁ + k = m₂ := Nat.add_sub_cancel' hm_lt.le
  let u₁ : E := useq m₁
  have hu₁_A : u₁ ∈ A := hA_Γ (g' m₁) (hg'_mem m₁) _ (hA_Fpow m₁ a₀ ha₀)
  have hclose_u : dist (useq m₂) u₁ < δ' := by
    have h1 : dist (useq m₂) ulim < δ' / 2 := hI (I + 1) (Nat.le_succ I)
    have h2 : dist u₁ ulim < δ' / 2 := hI I le_rfl
    calc dist (useq m₂) u₁ ≤ dist (useq m₂) ulim + dist ulim u₁ := dist_triangle _ _ _
      _ = dist (useq m₂) ulim + dist u₁ ulim := by rw [dist_comm ulim u₁]
      _ < δ' / 2 + δ' / 2 := add_lt_add h1 h2
      _ = δ' := add_halves δ'
  have hPu_step : (f ^ (k : ℤ)) (P u₁) = P (useq m₂) := by
    have hPn : ∀ n : ℕ, P (useq n) = (f ^ (n : ℤ)) (P a₀) := fun n ↦ by
      have hPg : P (g' n • (F ^ (n : ℤ)) a₀) = P ((F ^ (n : ℤ)) a₀) := congrFun (g' n).2 _
      change P (g' n • (F ^ (n : ℤ)) a₀) = _
      rw [hPg, hsem_zpow]
    rw [hPn m₁, hPn m₂, ← Homeomorph.mul_apply, ← zpow_add, ← Nat.cast_add, add_comm k m₁, hmk]
  have hclose_M : dist ((f ^ (k : ℤ)) (P u₁)) (P u₁) < δ' := by
    rw [hPu_step]; exact (hP_lip (useq m₂) u₁).trans_lt hclose_u
  let ξ : ℤ → M := fun j ↦ (f ^ (j % (k : ℤ))) (P u₁)
  have hkZ_pos : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk_pos
  have hξ_po : IsTwoSidedPseudoOrbit f δ' ξ := ⟨hδ'_pos, fun j ↦ by
    dsimp only [ξ]
    have hmod_nn : 0 ≤ j % (k : ℤ) := Int.emod_nonneg j hkZ_pos.ne'
    have hmod_lt : j % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos j hkZ_pos
    have hf_step : f ((f ^ (j % (k : ℤ))) (P u₁)) = (f ^ (j % (k : ℤ) + 1)) (P u₁) := by
      rw [show j % (k : ℤ) + 1 = 1 + j % (k : ℤ) by ring, zpow_add, Homeomorph.mul_apply, zpow_one]
    rw [hf_step]
    have hdiv : (k : ℤ) * (j / (k : ℤ)) + j % (k : ℤ) = j := Int.mul_ediv_add_emod j (k : ℤ)
    by_cases hwrap : j % (k : ℤ) + 1 = (k : ℤ)
    · have hnext : (j + 1) % (k : ℤ) = 0 := by
        rw [show j + 1 = (k : ℤ) * (j / (k : ℤ) + 1) by linarith, Int.mul_emod_right]
      rw [hwrap, hnext, zpow_zero, Homeomorph.one_apply]
      exact hclose_M
    · have hnext : (j + 1) % (k : ℤ) = j % (k : ℤ) + 1 := by
        rw [show j + 1 = (k : ℤ) * (j / (k : ℤ)) + (j % (k : ℤ) + 1) by linarith,
          Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hnext, dist_self]; exact hδ'_pos⟩
  obtain ⟨pδ, -, hpδ_shad⟩ := hshad_δ' ξ hξ_po
  have hpδ_per : (f ^ (k : ℤ)) pδ = pδ := hexp_c fun j ↦ by
    have h1 : (f ^ j) ((f ^ (k : ℤ)) pδ) = (f ^ (j + (k : ℤ))) pδ := by
      rw [← Homeomorph.mul_apply, ← zpow_add]
    rw [h1]
    have ha : dist ((f ^ (j + (k : ℤ))) pδ) (ξ (j + (k : ℤ))) < η₀ := hpδ_shad (j + (k : ℤ))
    have hb : dist ((f ^ j) pδ) (ξ j) < η₀ := hpδ_shad j
    have hper : ξ (j + (k : ℤ)) = ξ j := by dsimp only [ξ]; rw [Int.add_emod_right]
    rw [hper] at ha
    calc dist ((f ^ (j + (k : ℤ))) pδ) ((f ^ j) pδ)
        ≤ dist ((f ^ (j + (k : ℤ))) pδ) (ξ j) + dist (ξ j) ((f ^ j) pδ) := dist_triangle _ _ _
      _ = dist ((f ^ (j + (k : ℤ))) pδ) (ξ j) + dist ((f ^ j) pδ) (ξ j) := by rw [dist_comm (ξ j)]
      _ ≤ η₀ + η₀ := add_le_add ha.le hb.le
      _ ≤ c := by linarith
  have hpδ_dist0 : dist (P u₁) pδ < η₀ := by
    have h0 := hpδ_shad 0
    simp only [ξ, Int.zero_emod, zpow_zero, Homeomorph.one_apply] at h0
    rwa [dist_comm]
  obtain ⟨pt, ⟨hpt_r₁, hpt_P⟩, -⟩ := hP_lift u₁ pδ (hpδ_dist0.trans hη₀_r₁)
  have hpt_dist : dist u₁ pt < η₀ := by
    rwa [hP_loc_iso u₁ pt hpt_r₁, hpt_P]
  -- Show `(F ^ (2 * k)) pt = h • pt` for some `h ∈ Γ` and `F ^ (2 * k)` preserves `LeafLt`.
  let m : ℕ := 2 * k
  have hm_pos : 0 < m := by omega
  have hPk : P ((F ^ (k : ℤ)) pt) = P pt := by
    rw [hsem_zpow, hpt_P, hpδ_per]
  obtain ⟨d, hd⟩ := exists_deck_smul_eq hP hPk.symm
  obtain ⟨h, hhΓ, hFm_pt⟩ : ∃ h ∈ Γ, (F ^ (m : ℤ)) pt = h • pt := by
    obtain ⟨d', -, hd'⟩ := exists_deck_conj_zpow hsem (k : ℤ) d
    have h2k : (F ^ (m : ℤ)) pt = (d' * d) • pt := by
      have heq : (m : ℤ) = (k : ℤ) + (k : ℤ) := by omega
      rw [heq, zpow_add, Homeomorph.mul_apply, ← hd, hd' pt, ← hd, mul_smul]
    refine ⟨d' * d, ?_, h2k⟩
    by_cases hdΓ : d ∈ Γ
    · obtain ⟨d₁, hd₁Γ, hd₁⟩ := hΓ_norm d hdΓ (k : ℤ)
      have hd'_eq : d' = d₁ := by
        apply Subtype.ext; ext x
        have hx : (F ^ (k : ℤ)) (d • (F ^ (-(k : ℤ))) x) = d' • x := by
          rw [hd', ← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
            Homeomorph.one_apply]
        have hx₁ : (F ^ (k : ℤ)) (d • (F ^ (-(k : ℤ))) x) = d₁ • x := by
          rw [hd₁, ← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
            Homeomorph.one_apply]
        exact hx.symm.trans hx₁
      rw [hd'_eq]
      exact Γ.mul_mem hd₁Γ hdΓ
    · have hd'Γ : d' ∉ Γ := by
        intro hd'in
        obtain ⟨d₂, hd₂Γ, hd₂⟩ := hΓ_norm d' hd'in (-(k : ℤ))
        have hd_eq : d = d₂ := by
          apply Subtype.ext; ext x
          have h1 : (F ^ (-(k : ℤ))) (d' • (F ^ (k : ℤ)) x) = d • x := by
            rw [← hd' x, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
              Homeomorph.one_apply]
          have h2 : (F ^ (-(k : ℤ))) (d' • (F ^ (k : ℤ)) x) = d₂ • x := by
            rw [hd₂, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
              Homeomorph.one_apply]
          exact h1.symm.trans h2
        exact hdΓ (hd_eq ▸ hd₂Γ)
      have hinv : d'⁻¹ ∉ Γ := fun h1 ↦ hd'Γ (by simpa using Γ.inv_mem h1)
      simpa using hΓ_idx d'⁻¹ d hinv hdΓ
  have hFm_lt : ∀ a b : E,
      LeafLt F hpos a b ↔ LeafLt F hpos ((F ^ (m : ℤ)) a) ((F ^ (m : ℤ)) b) := by
    obtain ⟨hFs, hFu⟩ := zpow_preserves_stableSet_and_unstableSet F (k : ℤ)
    have hdich := leafPreserving_leafLt_dichotomy hlam hε hr₀ hcon_s hcon_u hpos hh hinc
      (F ^ (k : ℤ)) hFs hFu
    have h2k_app : ∀ x : E, (F ^ (m : ℤ)) x = (F ^ (k : ℤ)) ((F ^ (k : ℤ)) x) := fun x ↦ by
      rw [show (m : ℤ) = (k : ℤ) + (k : ℤ) by omega, zpow_add, Homeomorph.mul_apply]
    intro a b
    rw [h2k_app a, h2k_app b]
    rcases hdich with hp | hr
    · exact (hp a b).trans (hp _ _)
    · exact (hr a b).trans (hr _ _)
  -- Show `∃ r < m, (F ^ (r : ℤ)) pt ∈ K₀`.
  have hFm_q_pt : ∀ q : ℕ, ∃ hq ∈ Γ, (F ^ ((q * m : ℕ) : ℤ)) pt = hq • pt := fun q ↦ by
    induction q with
    | zero => exact ⟨1, Γ.one_mem, by simp⟩
    | succ q ih =>
      obtain ⟨hq, hqΓ, hq_eq⟩ := ih
      obtain ⟨hq', hq'Γ, hq'_conj⟩ := hΓ_norm hq hqΓ (m : ℤ)
      refine ⟨hq' * h, Γ.mul_mem hq'Γ hhΓ, ?_⟩
      rw [show (((q + 1) * m : ℕ) : ℤ) = (m : ℤ) + ((q * m : ℕ) : ℤ) by push_cast; ring,
        zpow_add, Homeomorph.mul_apply, hq_eq, hq'_conj, hFm_pt, mul_smul]
  have hex_r : ∃ r : Fin m, (F ^ (r.1 : ℤ)) pt ∈ K₀ := by
    by_contra hnone
    push Not at hnone
    have hball : ∀ r : Fin m, ∃ ρ > 0, Metric.ball ((F ^ (r.1 : ℤ)) pt) ρ ⊆ K₀ᶜ := fun r ↦
      Metric.isOpen_iff.mp isClosed_closure.isOpen_compl _ (hnone r)
    choose ρ hρ_pos hρ_sub using hball
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    let ρ₀ : ℝ := Finset.univ.inf' hne ρ
    have hρ₀_pos : 0 < ρ₀ := (Finset.lt_inf'_iff hne).mpr fun r _ ↦ hρ_pos r
    have hρ₀_le : ∀ r : Fin m, ρ₀ ≤ ρ r := fun r ↦ Finset.inf'_le ρ (Finset.mem_univ r)
    have htend : Tendsto (fun j : ℕ ↦ lam ^ j * (ε / 4)) atTop (nhds 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hlam.1.le hlam.2).mul_const (ε / 4)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ρ₀ hρ₀_pos
    obtain ⟨j, hjN, g, hgΓ, hdist_u⟩ := hu₁_A η₀ hη₀_pos N
    let w : E := g • (F ^ (-(j : ℤ))) z₀
    have hdist_pw : dist pt w < r₀ := by
      calc dist pt w ≤ dist pt u₁ + dist u₁ w := dist_triangle _ _ _
        _ = dist u₁ pt + dist w u₁ := by rw [dist_comm pt u₁, dist_comm u₁ w]
        _ < η₀ + η₀ := add_lt_add hpt_dist hdist_u
        _ = 2 * η₀ := by ring
        _ < r₀ := hη₀_r₀
    have hw_in : w ∈ Set.range (hpos pt) := (hh pt).2.2.1 (by rwa [Metric.mem_ball, dist_comm])
    let y : E := hpos pt (realEquivEuclideanOne (chartCoordS (hpos pt) (hh pt).1.1 w), 0)
    have hy_loc_s : y ∈ localStableSet F ε pt := by
      rw [mem_localStableSet_iff_chartCoordU_eq (hh pt).1 ⟨(0, 0), (hh pt).2.1⟩ ⟨_, rfl⟩,
        chartCoordU_apply]
      calc chartCoordU (hpos pt) (hh pt).1.1 pt
          = chartCoordU (hpos pt) (hh pt).1.1 (hpos pt (0, 0)) := congrArg _ (hh pt).2.1.symm
        _ = 0 := chartCoordU_apply (hh pt).1.1 0 0
    have hy_u : y ∈ unstableSet F w := by
      have hloc : y ∈ localUnstableSet F ε w := by
        rw [mem_localUnstableSet_iff_chartCoordS_eq (hh pt).1 hw_in ⟨_, rfl⟩,
          chartCoordS_apply, realEquivEuclideanOne_apply]
      exact localUnstableSet_subset_unstableSet_of_exp hlam hcon_u w hloc
    have hy_dist : dist pt y < ε / 4 := by
      have h1 : y ∈ Metric.ball pt (ε / 4) := (hh pt).2.2.2 ⟨_, rfl⟩
      rwa [Metric.mem_ball, dist_comm] at h1
    have hFj_dist : dist ((F ^ (j : ℤ)) pt) ((F ^ (j : ℤ)) y) < ρ₀ := by
      have h1 := hcon_s pt y hy_loc_s j
      have h2 := hN j hjN
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (pow_nonneg hlam.1.le j) (by positivity))] at h2
      calc dist ((F ^ (j : ℤ)) pt) ((F ^ (j : ℤ)) y)
          ≤ lam ^ j * dist pt y := h1
        _ ≤ lam ^ j * (ε / 4) := mul_le_mul_of_nonneg_left hy_dist.le (pow_nonneg hlam.1.le j)
        _ < ρ₀ := h2
    have hFj_y_K₀ : (F ^ (j : ℤ)) y ∈ K₀ := by
      obtain ⟨g₁, hg₁Γ, hg₁_conj⟩ := hΓ_norm g hgΓ (j : ℤ)
      have h1 : (F ^ (j : ℤ)) y ∈ unstableSet F ((F ^ (j : ℤ)) w) :=
        ((zpow_preserves_stableSet_and_unstableSet F (j : ℤ)).2 w y).mp hy_u
      have h2 : (F ^ (j : ℤ)) w = g₁ • z₀ := by
        dsimp only [w]
        rw [hg₁_conj, ← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
          Homeomorph.one_apply]
      rw [h2] at h1
      have h3 : g₁⁻¹ • (F ^ (j : ℤ)) y ∈ unstableSet F z₀ :=
        ((deck_preserves_stableSet_and_unstableSet hdeck_iso hsem g₁).2 z₀ _).mpr
          (by rwa [smul_inv_smul])
      exact subset_closure (Set.mem_iUnion₂.mpr ⟨g₁, hg₁Γ, _, h3, smul_inv_smul g₁ _⟩)
    let q' : ℕ := j / m
    let r' : Fin m := ⟨j % m, Nat.mod_lt j hm_pos⟩
    have hj_eq : j = r'.1 + q' * m := by
      have := Nat.div_add_mod j m
      dsimp only [q', r']; linarith
    obtain ⟨hq', hq'Γ, hq'_eq⟩ := hFm_q_pt q'
    obtain ⟨h''', hh'''Γ, hh'''_conj⟩ := hΓ_norm hq' hq'Γ (r'.1 : ℤ)
    have hFj_pt : (F ^ (j : ℤ)) pt = h''' • (F ^ (r'.1 : ℤ)) pt := by
      rw [hj_eq, Nat.cast_add, zpow_add, Homeomorph.mul_apply, hq'_eq, hh'''_conj]
    have hmem_K₀ : h'''⁻¹ • (F ^ (j : ℤ)) y ∈ K₀ := hK₀_Γ h'''⁻¹ (Γ.inv_mem hh'''Γ) _ hFj_y_K₀
    have hmem_ball : h'''⁻¹ • (F ^ (j : ℤ)) y ∈ Metric.ball ((F ^ (r'.1 : ℤ)) pt) (ρ r') := by
      rw [Metric.mem_ball]
      calc dist (h'''⁻¹ • (F ^ (j : ℤ)) y) ((F ^ (r'.1 : ℤ)) pt)
          = dist (h''' • (h'''⁻¹ • (F ^ (j : ℤ)) y)) (h''' • (F ^ (r'.1 : ℤ)) pt) :=
            ((hdeck_iso h''').dist_eq _ _).symm
        _ = dist ((F ^ (j : ℤ)) y) ((F ^ (j : ℤ)) pt) := by rw [smul_inv_smul, hFj_pt]
        _ = dist ((F ^ (j : ℤ)) pt) ((F ^ (j : ℤ)) y) := dist_comm _ _
        _ < ρ₀ := hFj_dist
        _ ≤ ρ r' := hρ₀_le r'
    exact hρ_sub r' hmem_ball hmem_K₀
  obtain ⟨r, hr_K₀⟩ := hex_r
  let pstar : E := (F ^ (r.1 : ℤ)) pt
  let SΛ : Set E := ⋃ g ∈ Γ, (fun x : E ↦ g • x) '' unstableSet F pstar
  let Λ : Set E := closure SΛ
  have hSΛ_u : ∀ x ∈ SΛ, unstableSet F x ⊆ SΛ := by
    intro x hx y hyx
    rcases Set.mem_iUnion₂.mp hx with ⟨g, hg, w, hw, rfl⟩
    have hwy : g⁻¹ • y ∈ unstableSet F w :=
      ((deck_preserves_stableSet_and_unstableSet hdeck_iso hsem g).2 w (g⁻¹ • y)).mpr
        (by rwa [smul_inv_smul])
    exact Set.mem_iUnion₂.mpr ⟨g, hg, g⁻¹ • y, mem_unstableSet_trans hw hwy, smul_inv_smul g y⟩
  have hΛ_sub_K₀ : Λ ⊆ K₀ := by
    refine closure_minimal ?_ isClosed_closure
    rintro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨g, hg, w, hw, rfl⟩
    exact hK₀_Γ g hg w (hK₀_u pstar hr_K₀ hw)
  obtain ⟨hr_deck, hr_deckΓ, hr_conj⟩ := hΓ_norm h hhΓ (r.1 : ℤ)
  have hFm_pstar : (F ^ (m : ℤ)) pstar = hr_deck • pstar := by
    dsimp only [pstar]
    rw [← Homeomorph.mul_apply, ← zpow_add, add_comm (m : ℤ) (r.1 : ℤ), zpow_add,
      Homeomorph.mul_apply, hFm_pt, hr_conj]
  obtain ⟨hr_inv, hr_invΓ, hr_inv_conj⟩ := hΓ_norm hr_deck hr_deckΓ (-(m : ℤ))
  have hFnegm_pstar : (F ^ (-(m : ℤ))) pstar = hr_inv⁻¹ • pstar := by
    have h1 : (F ^ (-(m : ℤ))) ((F ^ (m : ℤ)) pstar) = pstar := by
      rw [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Homeomorph.one_apply]
    rw [hFm_pstar, hr_inv_conj] at h1
    calc (F ^ (-(m : ℤ))) pstar
        = hr_inv⁻¹ • (hr_inv • (F ^ (-(m : ℤ))) pstar) := (inv_smul_smul _ _).symm
      _ = hr_inv⁻¹ • pstar := congrArg (hr_inv⁻¹ • ·) h1
  have hmap_Λ : ∀ (n : ℤ) (d₀ : deck P), d₀ ∈ Γ → (F ^ n) pstar = d₀ • pstar →
      ∀ x ∈ Λ, (F ^ n) x ∈ Λ := by
    intro n d₀ hd₀Γ hp_eq x hx
    have himg : (F ^ n) '' SΛ ⊆ SΛ := by
      rintro _ ⟨y, hy, rfl⟩
      rcases Set.mem_iUnion₂.mp hy with ⟨g, hg, w, hw, rfl⟩
      obtain ⟨g₁, hg₁Γ, hg₁_conj⟩ := hΓ_norm g hg n
      rw [hg₁_conj]
      have h1 : (F ^ n) w ∈ unstableSet F (d₀ • pstar) := by
        rw [← hp_eq]
        exact ((zpow_preserves_stableSet_and_unstableSet F n).2 pstar w).mp hw
      have h2 : d₀⁻¹ • (F ^ n) w ∈ unstableSet F pstar :=
        ((deck_preserves_stableSet_and_unstableSet hdeck_iso hsem d₀).2 pstar _).mpr
          (by rwa [smul_inv_smul])
      exact Set.mem_iUnion₂.mpr ⟨g₁ * d₀, Γ.mul_mem hg₁Γ hd₀Γ, _, h2, by
        change (g₁ * d₀) • (d₀⁻¹ • (F ^ n) w) = g₁ • (F ^ n) w
        rw [mul_smul, smul_inv_smul]⟩
    have hmem : (F ^ n) x ∈ (F ^ n) '' closure SΛ := ⟨x, hx, rfl⟩
    rw [(F ^ n).image_closure SΛ] at hmem
    exact closure_mono himg hmem
  refine ⟨Λ, m, hm_pos, isClosed_closure,
    ⟨pstar, subset_closure (Set.mem_iUnion₂.mpr ⟨1, Γ.one_mem, pstar, mem_unstableSet_self F pstar,
      one_smul _ _⟩)⟩,
    fun hEq ↦ hnd (Set.eq_univ_of_univ_subset (hEq ▸ hΛ_sub_K₀)),
    ?_, closure_unstableSaturated hlam hε hr₀ hcon_s hcon_u hpos hh hinc hSΛ_u,
    hmap_Λ (m : ℤ) hr_deck hr_deckΓ hFm_pstar,
    hmap_Λ (-(m : ℤ)) hr_inv⁻¹ (Γ.inv_mem hr_invΓ) hFnegm_pstar, hFm_lt⟩
  intro g hg x hx
  have himg : g.1 '' SΛ ⊆ SΛ := by
    rintro _ ⟨y, hy, rfl⟩
    rcases Set.mem_iUnion₂.mp hy with ⟨g', hg', w, hw, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨g * g', Γ.mul_mem hg hg', w, hw, by
      change (g * g') • w = g • (g' • w); rw [mul_smul]⟩
  have hmem : g • x ∈ g.1 '' closure SΛ := ⟨x, hx, rfl⟩
  rw [g.1.image_closure SΛ] at hmem
  exact closure_mono himg hmem

end ProperInvariantLamination

section BoundaryGapAndFixedPoint

variable {E M : Type*} [MetricSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
variable {u : ℕ} {F : E ≃ₜ E} {lam ε r₀ : ℝ}

/-- Every proper closed nonempty `W^u`-saturated subset `Λ ⊆ E` admits a boundary point `a₀ ∈ Λ`
and a stable neighbor `b₀ ∈ W^s(F, a₀)` such that the open stable interval between `a₀` and `b₀`
is disjoint from `Λ` (in either the positive or negative `LeafLt` direction). -/
theorem exists_boundary_stable_gap
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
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
    {Λ : Set E} (hΛ_cl : IsClosed Λ) (hΛ_ne : Λ.Nonempty) (hΛ_prop : Λ ≠ Set.univ)
    (hΛ_u : ∀ x ∈ Λ, unstableSet F x ⊆ Λ) :
    ∃ a₀ b₀ : E, a₀ ∈ Λ ∧ b₀ ∈ stableSet F a₀ ∧
      ((LeafLt F hpos a₀ b₀ ∧
        ∀ w ∈ stableSet F a₀, LeafLt F hpos a₀ w → LeafLt F hpos w b₀ → w ∉ Λ) ∨
       (LeafLt F hpos b₀ a₀ ∧
        ∀ w ∈ stableSet F a₀, LeafLt F hpos b₀ w → LeafLt F hpos w a₀ → w ∉ Λ)) := by
  obtain ⟨x₀, hx₀⟩ := hΛ_ne
  have hcompl_ne : Λᶜ.Nonempty := Set.nonempty_compl.mpr hΛ_prop
  obtain ⟨y₀, hy₀⟩ := hcompl_ne
  let γ : Path x₀ y₀ := PathConnectedSpace.somePath x₀ y₀
  let T : Set ℝ := {t : ℝ | ∃ ht : t ∈ Set.Icc (0 : ℝ) 1, γ ⟨t, ht⟩ ∈ Λ}
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, by
    change γ (0 : unitInterval) ∈ Λ; rwa [γ.source]⟩
  have hT_ne : T.Nonempty := ⟨0, h0T⟩
  have hT_bdd : BddAbove T := ⟨1, fun t ⟨ht, _⟩ ↦ ht.2⟩
  let tstar : ℝ := sSup T
  have htstar_mem : tstar ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csSup hT_bdd h0T, csSup_le hT_ne fun _ ⟨ht, _⟩ ↦ ht.2⟩
  let c : E := γ ⟨tstar, htstar_mem⟩
  have hcΛ : c ∈ Λ := by
    have hcl : tstar ∈ closure T := csSup_mem_closure hT_ne hT_bdd
    rw [Metric.mem_closure_iff] at hcl
    have hcont : Continuous (fun t : ℝ ↦ γ (Set.projIcc (0 : ℝ) 1 zero_le_one t)) :=
      γ.continuous.comp continuous_projIcc
    have hc_cl : c ∈ closure Λ := by
      rw [Metric.mem_closure_iff]
      intro δ hδ
      obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont.continuousAt δ hδ
      obtain ⟨t, ⟨ht, hγt⟩, hdist⟩ := hcl η hη_pos
      refine ⟨γ ⟨t, ht⟩, hγt, ?_⟩
      have h1 := hη (by rwa [dist_comm])
      have hp1 : Set.projIcc (0 : ℝ) 1 zero_le_one t = ⟨t, ht⟩ := Set.projIcc_of_mem _ ht
      have hp2 : Set.projIcc (0 : ℝ) 1 zero_le_one tstar = ⟨tstar, htstar_mem⟩ :=
        Set.projIcc_of_mem _ htstar_mem
      rw [hp1, hp2] at h1
      rwa [dist_comm]
    exact hΛ_cl.closure_eq ▸ hc_cl
  have htstar_lt : tstar < 1 := by
    refine lt_of_le_of_ne htstar_mem.2 fun h1 ↦ hy₀ ?_
    have hc_eq : c = y₀ := by
      dsimp only [c]
      have : (⟨tstar, htstar_mem⟩ : unitInterval) = 1 := Subtype.ext h1
      rw [this, γ.target]
    exact hc_eq ▸ hcΛ
  -- Pick `t₁ ∈ (tstar, 1]` with `q := γ t₁ ∈ range (hpos c)` (hence `q ∉ Λ`).
  have hcont_c : ContinuousAt (fun t : ℝ ↦ γ (Set.projIcc (0 : ℝ) 1 zero_le_one t)) tstar :=
    (γ.continuous.comp continuous_projIcc).continuousAt
  have hnhds : {t : ℝ | γ (Set.projIcc (0 : ℝ) 1 zero_le_one t) ∈ Set.range (hpos c)} ∈
      nhds tstar := by
    refine hcont_c.preimage_mem_nhds ((hh c).1.1.isOpen_range.mem_nhds ?_)
    rw [Set.projIcc_of_mem _ htstar_mem]
    exact ⟨(0, 0), (hh c).2.1⟩
  obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhds_iff.mp hnhds
  let t₁ : ℝ := min 1 (tstar + η / 2)
  have ht₁_gt : tstar < t₁ := lt_min htstar_lt (by linarith)
  have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨htstar_mem.1.trans ht₁_gt.le, min_le_left _ _⟩
  let q : E := γ ⟨t₁, ht₁_mem⟩
  have hq_notΛ : q ∉ Λ := fun hqΛ ↦
    not_lt_of_ge (le_csSup hT_bdd ⟨ht₁_mem, hqΛ⟩) ht₁_gt
  have hq_in : q ∈ Set.range (hpos c) := by
    have hdist : dist t₁ tstar < η := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
      have h1 : t₁ ≤ tstar + η / 2 := min_le_right _ _
      linarith
    have hmem := hη (Metric.mem_ball.mpr hdist)
    rwa [Set.mem_ofPred_eq, Set.projIcc_of_mem _ ht₁_mem] at hmem
  let sq : ℝ := chartCoordS (hpos c) (hh c).1.1 q
  let ps : ℝ → E := fun s ↦ hpos c (realEquivEuclideanOne s, 0)
  have hps_cont : Continuous ps :=
    (hh c).1.1.continuous.comp (realEquivEuclideanOne.continuous.prodMk continuous_const)
  have hps0 : ps 0 = c := by
    dsimp only [ps]; rw [realEquivEuclideanOne_zero]; exact (hh c).2.1
  have hps_s : ∀ s : ℝ, ps s ∈ stableSet F c := fun s ↦ by
    have hloc : ps s ∈ localStableSet F ε c := by
      rw [mem_localStableSet_iff_chartCoordU_eq (hh c).1 ⟨(0, 0), (hh c).2.1⟩ ⟨_, rfl⟩,
        chartCoordU_apply]
      calc chartCoordU (hpos c) (hh c).1.1 c
          = chartCoordU (hpos c) (hh c).1.1 (hpos c (0, 0)) := congrArg _ (hh c).2.1.symm
        _ = 0 := chartCoordU_apply (hh c).1.1 0 0
    exact localStableSet_subset_stableSet_of_exp hlam hcon_s c hloc
  have hps_lt : ∀ {s₁ s₂ : ℝ}, s₁ < s₂ → LeafLt F hpos (ps s₁) (ps s₂) := fun {s₁ s₂} hlt ↦ by
    apply leafLt_of_chartCoordS_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc ⟨_, rfl⟩ ⟨_, rfl⟩
    rw [chartCoordS_apply, chartCoordS_apply, realEquivEuclideanOne_apply,
      realEquivEuclideanOne_apply]
    exact hlt
  have hps_sq_notΛ : ps sq ∉ Λ := by
    intro hmem
    have hqu : q ∈ unstableSet F (ps sq) := by
      have hloc : q ∈ localUnstableSet F ε (ps sq) := by
        rw [mem_localUnstableSet_iff_chartCoordS_eq (hh c).1 ⟨_, rfl⟩ hq_in,
          chartCoordS_apply, realEquivEuclideanOne_apply]
      exact localUnstableSet_subset_unstableSet_of_exp hlam hcon_u _ hloc
    exact hq_notΛ (hΛ_u (ps sq) hmem hqu)
  have hsq_ne : sq ≠ 0 := fun h0 ↦ hps_sq_notΛ (by rwa [h0, hps0])
  -- Helper: any point `w ∈ W^s(c)` strictly between `ps s₁` and `ps s₂` equals `ps s` for some
  -- `s ∈ (s₁, s₂)`.
  have hps_surj : ∀ {s₁ s₂ : ℝ}, s₁ < s₂ → ∀ w ∈ stableSet F c,
      LeafLt F hpos (ps s₁) w → LeafLt F hpos w (ps s₂) →
      ∃ s ∈ Set.Ioo s₁ s₂, ps s = w := by
    intro s₁ s₂ hlt w hw h1 h2
    obtain ⟨ec, -, hec_lt⟩ :=
      exists_centered_leafLt_stableSet_homeomorph hlam hε hr₀ hcon_s hcon_u hpos hh hinc c
    have hec_lt_iff : ∀ (p₁ p₂ : ↥(stableSet F c)),
        LeafLt F hpos p₁.1 p₂.1 ↔ ec.symm p₁ < ec.symm p₂ := by
      intro p₁ p₂
      constructor
      · intro hlp
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · have hp : p₁ = p₂ := ec.symm.injective heq.symm
          exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hlp (hp ▸ hlp)
        · have hrev : LeafLt F hpos p₂.1 p₁.1 := by
            simpa only [ec.apply_symm_apply] using hec_lt hgt
          exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hlp hrev
      · intro hl
        simpa only [ec.apply_symm_apply] using hec_lt hl
    let g : ℝ → ℝ := fun s ↦ ec.symm ⟨ps s, hps_s s⟩
    have hg_cont : Continuous g := ec.symm.continuous.comp (hps_cont.subtype_mk hps_s)
    have hmem_Icc : ec.symm ⟨w, hw⟩ ∈ Set.Icc (g s₁) (g s₂) :=
      ⟨((hec_lt_iff ⟨ps s₁, hps_s s₁⟩ ⟨w, hw⟩).mp h1).le,
        ((hec_lt_iff ⟨w, hw⟩ ⟨ps s₂, hps_s s₂⟩).mp h2).le⟩
    obtain ⟨s, hsIcc, hgs⟩ := intermediate_value_Icc hlt.le hg_cont.continuousOn hmem_Icc
    have hps_eq : ps s = w := congrArg Subtype.val (ec.symm.injective hgs)
    have hs1 : s₁ < s := lt_of_le_of_ne hsIcc.1 fun h0 ↦ by
      have hww : LeafLt F hpos w w := by rw [← hps_eq, ← h0]; rwa [← hps_eq, ← h0] at h1
      exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hww hww
    have hs2 : s < s₂ := lt_of_le_of_ne hsIcc.2 fun h0 ↦ by
      have hww : LeafLt F hpos w w := by rw [← hps_eq, h0]; rwa [← hps_eq, h0] at h2
      exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hww hww
    exact ⟨s, ⟨hs1, hs2⟩, hps_eq⟩
  rcases lt_or_gt_of_ne hsq_ne with hneg | hpos_sq
  · -- Negative direction `sq < 0`: take `s_* = sInf {s ∈ [sq, 0] | ps s ∈ Λ}`.
    let Aset : Set ℝ := {s ∈ Set.Icc sq 0 | ps s ∈ Λ}
    have hA_ne : Aset.Nonempty := ⟨0, ⟨hneg.le, le_rfl⟩, hps0.symm ▸ hcΛ⟩
    have hA_bdd : BddBelow Aset := ⟨sq, fun _ hs ↦ hs.1.1⟩
    let sstar : ℝ := sInf Aset
    have hsstar_mem : sstar ∈ Set.Icc sq 0 :=
      ⟨le_csInf hA_ne fun _ hs ↦ hs.1.1, csInf_le hA_bdd ⟨⟨hneg.le, le_rfl⟩, hps0.symm ▸ hcΛ⟩⟩
    have hsstar_Λ : ps sstar ∈ Λ := by
      have hcl : sstar ∈ closure Aset := csInf_mem_closure hA_ne hA_bdd
      have h1 : ps sstar ∈ closure (ps '' Aset) :=
        image_closure_subset_closure_image hps_cont ⟨sstar, hcl, rfl⟩
      have hsub : ps '' Aset ⊆ Λ := by rintro _ ⟨s, ⟨-, hsΛ⟩, rfl⟩; exact hsΛ
      exact hΛ_cl.closure_eq ▸ closure_mono hsub h1
    have hsstar_gt : sq < sstar := lt_of_le_of_ne hsstar_mem.1 fun h0 ↦
      hps_sq_notΛ (h0 ▸ hsstar_Λ)
    refine ⟨ps sstar, ps sq, hsstar_Λ,
      mem_stableSet_trans (mem_stableSet_comm.mp (hps_s sstar)) (hps_s sq),
      Or.inr ⟨hps_lt hsstar_gt, fun w hw h1 h2 ↦ ?_⟩⟩
    have hwc : w ∈ stableSet F c := mem_stableSet_trans (hps_s sstar) hw
    obtain ⟨s, hsIoo, rfl⟩ := hps_surj hsstar_gt w hwc h1 h2
    intro hsΛ
    exact not_lt_of_ge (csInf_le hA_bdd ⟨⟨hsIoo.1.le, hsIoo.2.le.trans hsstar_mem.2⟩, hsΛ⟩) hsIoo.2
  · -- Positive direction `0 < sq`: take `s_* = sSup {s ∈ [0, sq] | ps s ∈ Λ}`.
    let Aset : Set ℝ := {s ∈ Set.Icc 0 sq | ps s ∈ Λ}
    have hA_ne : Aset.Nonempty := ⟨0, ⟨le_rfl, hpos_sq.le⟩, hps0.symm ▸ hcΛ⟩
    have hA_bdd : BddAbove Aset := ⟨sq, fun _ hs ↦ hs.1.2⟩
    let sstar : ℝ := sSup Aset
    have hsstar_mem : sstar ∈ Set.Icc 0 sq :=
      ⟨le_csSup hA_bdd ⟨⟨le_rfl, hpos_sq.le⟩, hps0.symm ▸ hcΛ⟩, csSup_le hA_ne fun _ hs ↦ hs.1.2⟩
    have hsstar_Λ : ps sstar ∈ Λ := by
      have hcl : sstar ∈ closure Aset := csSup_mem_closure hA_ne hA_bdd
      have h1 : ps sstar ∈ closure (ps '' Aset) :=
        image_closure_subset_closure_image hps_cont ⟨sstar, hcl, rfl⟩
      have hsub : ps '' Aset ⊆ Λ := by rintro _ ⟨s, ⟨-, hsΛ⟩, rfl⟩; exact hsΛ
      exact hΛ_cl.closure_eq ▸ closure_mono hsub h1
    have hsstar_lt : sstar < sq := lt_of_le_of_ne hsstar_mem.2 fun h0 ↦
      hps_sq_notΛ (h0 ▸ hsstar_Λ)
    refine ⟨ps sstar, ps sq, hsstar_Λ,
      mem_stableSet_trans (mem_stableSet_comm.mp (hps_s sstar)) (hps_s sq),
      Or.inl ⟨hps_lt hsstar_lt, fun w hw h1 h2 ↦ ?_⟩⟩
    have hwc : w ∈ stableSet F c := mem_stableSet_trans (hps_s sstar) hw
    obtain ⟨s, hsIoo, rfl⟩ := hps_surj hsstar_lt w hwc h1 h2
    intro hsΛ
    exact not_lt_of_ge (le_csSup hA_bdd ⟨⟨hsstar_mem.1.trans hsIoo.1.le, hsIoo.2.le⟩, hsΛ⟩) hsIoo.1

/-- **Step A2**: Given a closed `Γ`-invariant `W^u`-saturated set `Λ` invariant under an
orientation-preserving iterate `F^m` (`m > 0`) and admitting a positive stable gap `(a₀, b₀)`,
there exists a point `p₁ ∈ Λ` fixed by an orientation- and `Λ`-preserving map `g₁ • F^{k₁}`
(`k₁ > 0`, `g₁ ∈ Γ`) whose entire open positive stable ray `W^s_+(p₁)` avoids `Λ`. -/
theorem exists_fixedPt_posRay_disjoint_of_boundary_gap
    [CompleteSpace E] [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    {P : E → M} (hP : IsCoveringMap P) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hP_lift : ∀ (a : E) (y : M), dist (P a) y < r₁ → ∃! b : E, dist a b < r₁ ∧ P b = y)
    (hP_loc_iso : ∀ a b : E, dist a b < r₁ → dist a b = dist (P a) (P b))
    (hdeck_iso : ∀ g : deck P, Isometry (fun x : E ↦ g • x))
    {f : M ≃ₜ M} (hsem : ∀ x : E, P (F x) = f (P x))
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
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
    (Γ : Subgroup (deck P))
    (hΓ_mem : ∀ g : deck P,
      g ∈ Γ ↔ ∀ a b : E, LeafLt F hpos a b ↔ LeafLt F hpos (g • a) (g • b))
    (hΓ_idx : ∀ g₁ g₂ : deck P, g₁ ∉ Γ → g₂ ∉ Γ → g₁⁻¹ * g₂ ∈ Γ)
    (hΓ_norm : ∀ g ∈ Γ, ∀ n : ℤ, ∃ h ∈ Γ, ∀ x : E, (F ^ n) (g • x) = h • (F ^ n) x)
    {Λ : Set E} {m : ℕ} (hm : 0 < m)
    (hΛ_cl : IsClosed Λ) (hΛ_Γ : ∀ g ∈ Γ, ∀ x ∈ Λ, g • x ∈ Λ)
    (hΛ_u : ∀ x ∈ Λ, unstableSet F x ⊆ Λ)
    (hΛ_Fm : ∀ x ∈ Λ, (F ^ (m : ℤ)) x ∈ Λ)
    (hΛ_Fnegm : ∀ x ∈ Λ, (F ^ (-(m : ℤ))) x ∈ Λ)
    (hFm_lt : ∀ a b : E, LeafLt F hpos a b ↔ LeafLt F hpos ((F ^ (m : ℤ)) a) ((F ^ (m : ℤ)) b))
    {a₀ b₀ : E} (ha₀Λ : a₀ ∈ Λ) (hb₀_s : b₀ ∈ stableSet F a₀) (hab₀ : LeafLt F hpos a₀ b₀)
    (hgap : ∀ w ∈ stableSet F a₀, LeafLt F hpos a₀ w → LeafLt F hpos w b₀ → w ∉ Λ) :
    ∃ (p₁ : E) (k₁ : ℕ) (_ : 0 < k₁) (g₁ : deck P),
      g₁ ∈ Γ ∧ p₁ ∈ Λ ∧ g₁ • (F ^ (k₁ : ℤ)) p₁ = p₁ ∧
      (∀ x : E, x ∈ Λ ↔ g₁ • (F ^ (k₁ : ℤ)) x ∈ Λ) ∧
      (∀ a b : E, LeafLt F hpos a b ↔
        LeafLt F hpos (g₁ • (F ^ (k₁ : ℤ)) a) (g₁ • (F ^ (k₁ : ℤ)) b)) ∧
      (∀ w ∈ stableSet F p₁, LeafLt F hpos p₁ w → w ∉ Λ) := by
  -- Helper properties of iterates `F ^ (j * m)` and `F ^ (-(j * m))`.
  have hFjm_Λ : ∀ (j : ℕ) (x : E), x ∈ Λ ↔ (F ^ ((j * m : ℕ) : ℤ)) x ∈ Λ := fun j ↦ by
    induction j with
    | zero => intro x; simp
    | succ j ih =>
      intro x
      have h1 : (((j + 1) * m : ℕ) : ℤ) = (m : ℤ) + ((j * m : ℕ) : ℤ) := by push_cast; ring
      rw [h1, zpow_add, Homeomorph.mul_apply]
      refine (ih x).trans ⟨hΛ_Fm _, fun hx ↦ ?_⟩
      have h2 := hΛ_Fnegm _ hx
      rwa [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
        Homeomorph.one_apply] at h2
  have hFnegjm_Λ : ∀ (j : ℕ) (x : E), x ∈ Λ ↔ (F ^ (-((j * m : ℕ) : ℤ))) x ∈ Λ := fun j x ↦ by
    have h := hFjm_Λ j ((F ^ (-((j * m : ℕ) : ℤ))) x)
    rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply] at h
    exact h.symm
  have hFjm_lt : ∀ (j : ℕ) (a b : E),
      LeafLt F hpos a b ↔ LeafLt F hpos ((F ^ ((j * m : ℕ) : ℤ)) a) ((F ^ ((j * m : ℕ) : ℤ)) b) :=
    fun j ↦ by
      induction j with
      | zero => intro a b; simp
      | succ j ih =>
        intro a b
        have h1 : (((j + 1) * m : ℕ) : ℤ) = (m : ℤ) + ((j * m : ℕ) : ℤ) := by push_cast; ring
        rw [h1, zpow_add, Homeomorph.mul_apply, Homeomorph.mul_apply]
        exact (ih a b).trans (hFm_lt _ _)
  have hFnegjm_lt : ∀ (j : ℕ) (a b : E), LeafLt F hpos a b ↔
      LeafLt F hpos ((F ^ (-((j * m : ℕ) : ℤ))) a) ((F ^ (-((j * m : ℕ) : ℤ))) b) := fun j a b ↦ by
    have h := hFjm_lt j ((F ^ (-((j * m : ℕ) : ℤ))) a) ((F ^ (-((j * m : ℕ) : ℤ))) b)
    rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply,
      ← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply] at h
    exact h.symm
  have hΛ_Γ_iff : ∀ g ∈ Γ, ∀ x : E, x ∈ Λ ↔ g • x ∈ Λ := fun g hg x ↦
    ⟨hΛ_Γ g hg x, fun hx ↦ by simpa only [inv_smul_smul] using hΛ_Γ g⁻¹ (Γ.inv_mem hg) _ hx⟩
  obtain ⟨K, hK_comp, hK_cov⟩ :=
    exists_compact_fundamental_domain hP hr₁ hP_lift hP_loc_iso Γ hΓ_idx
  -- Step 1: Pull `(a₀, b₀)` backward under `F ^ (-(j * m))` and shift into `K`.
  choose gj hgjΓ hgjK using fun j : ℕ ↦ hK_cov ((F ^ (-((j * m : ℕ) : ℤ))) a₀)
  let zseq : ℕ → E := fun j ↦ gj j • (F ^ (-((j * m : ℕ) : ℤ))) a₀
  let bseq : ℕ → E := fun j ↦ gj j • (F ^ (-((j * m : ℕ) : ℤ))) b₀
  have hz_Λ : ∀ j : ℕ, zseq j ∈ Λ := fun j ↦
    hΛ_Γ (gj j) (hgjΓ j) _ ((hFnegjm_Λ j a₀).mp ha₀Λ)
  have hzb_s : ∀ j : ℕ, bseq j ∈ stableSet F (zseq j) := fun j ↦
    ((deck_preserves_stableSet_and_unstableSet hdeck_iso hsem (gj j)).1 _ _).mp
      (((zpow_preserves_stableSet_and_unstableSet F (-((j * m : ℕ) : ℤ))).1 a₀ b₀).mp hb₀_s)
  have hzb_lt : ∀ j : ℕ, LeafLt F hpos (zseq j) (bseq j) := fun j ↦
    ((hΓ_mem (gj j)).mp (hgjΓ j) _ _).mp ((hFnegjm_lt j a₀ b₀).mp hab₀)
  have hzb_gap : ∀ (j : ℕ) (w : E), w ∈ stableSet F (zseq j) →
      LeafLt F hpos (zseq j) w → LeafLt F hpos w (bseq j) → w ∉ Λ := by
    intro j w hws hlt1 hlt2 hwΛ
    let w₀ : E := (F ^ ((j * m : ℕ) : ℤ)) ((gj j)⁻¹ • w)
    have hw_eq : w = gj j • (F ^ (-((j * m : ℕ) : ℤ))) w₀ := by
      dsimp only [w₀]
      rw [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Homeomorph.one_apply,
        smul_inv_smul]
    rw [hw_eq] at hws hlt1 hlt2 hwΛ
    have hw₀_s : w₀ ∈ stableSet F a₀ :=
      ((zpow_preserves_stableSet_and_unstableSet F (-((j * m : ℕ) : ℤ))).1 a₀ w₀).mpr
        (((deck_preserves_stableSet_and_unstableSet hdeck_iso hsem (gj j)).1 _ _).mpr hws)
    have h1 : LeafLt F hpos a₀ w₀ :=
      (hFnegjm_lt j a₀ w₀).mpr (((hΓ_mem (gj j)).mp (hgjΓ j) _ _).mpr hlt1)
    have h2 : LeafLt F hpos w₀ b₀ :=
      (hFnegjm_lt j w₀ b₀).mpr (((hΓ_mem (gj j)).mp (hgjΓ j) _ _).mpr hlt2)
    have hw₀_Λ : w₀ ∈ Λ := (hFnegjm_Λ j w₀).mpr ((hΛ_Γ_iff (gj j) (hgjΓ j) _).mpr hwΛ)
    exact hgap w₀ hw₀_s h1 h2 hw₀_Λ
  obtain ⟨w₀, -, φ, hφ_mono, hφ_tend⟩ := hK_comp.tendsto_subseq hgjK
  have hw₀_Λ : w₀ ∈ Λ := hΛ_cl.mem_of_tendsto hφ_tend (Eventually.of_forall fun i ↦ hz_Λ (φ i))
  -- Step 2: Prove `W^s_+(w₀) ∩ Λ = ∅` via `exists_stableSegment_tube` + forward contraction.
  have hw₀_disj : ∀ c ∈ stableSet F w₀, LeafLt F hpos w₀ c → c ∉ Λ := by
    intro c hc_s hw₀c hcΛ
    obtain ⟨δ, hδ_pos, Φ, hΦ_cont, hΦ0, hΦ1, hΦ_init, hΦ_u, hΦ_s, hΦ_lt, hΦ_surj⟩ :=
      exists_stableSegment_tube hlam hε hr₀ hcon_s hcon_u hpos hh hinc hc_s hw₀c
    let Kbox : Set (EuclideanSpace ℝ (Fin u) × ℝ) :=
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin u)) (δ / 2) ×ˢ Set.Icc (0 : ℝ) 1
    have hKbox_sub : Kbox ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin u)) δ ×ˢ Set.Icc (0 : ℝ) 1 :=
      Set.prod_mono (Metric.closedBall_subset_ball (half_lt_self hδ_pos)) Set.Subset.rfl
    have hKbox_comp : IsCompact Kbox :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin u)) (δ / 2)).prod isCompact_Icc
    have huc := hKbox_comp.uniformContinuousOn_of_continuous (hΦ_cont.mono hKbox_sub)
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η, hη_pos, hη⟩ := huc r₀ hr₀
    obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hη_pos
    let N : ℕ := M₀ + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have h1N_lt : 1 / (N : ℝ) < η := by simpa only [N, Nat.cast_add, Nat.cast_one] using hM₀
    -- Uniform forward contraction bound on `[Φ y 0, Φ y t]` for `y ∈ closedBall 0 (δ / 2)`.
    have htube_bound : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin u)) (δ / 2),
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ L : ℕ,
          dist ((F ^ (L : ℤ)) (Φ y 0)) ((F ^ (L : ℤ)) (Φ y t)) ≤
            ((N + 1 : ℕ) : ℝ) * r₀ * lam ^ L := by
      intro y hy t ht L
      have hy_ball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin u)) δ :=
        Metric.closedBall_subset_ball (half_lt_self hδ_pos) hy
      have hstep_con : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1,
          |s₁ - s₂| < η →
          dist ((F ^ (L : ℤ)) (Φ y s₁)) ((F ^ (L : ℤ)) (Φ y s₂)) ≤ r₀ * lam ^ L := by
        intro s₁ hs₁ s₂ hs₂ hsd
        have hdist_p : dist (y, s₁) (y, s₂) < η := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]; exact hsd
        have hdist_Φ : dist (Φ y s₁) (Φ y s₂) < r₀ :=
          hη (y, s₁) ⟨hy, hs₁⟩ (y, s₂) ⟨hy, hs₂⟩ hdist_p
        have hΦ_st : Φ y s₂ ∈ stableSet F (Φ y s₁) :=
          mem_stableSet_trans (mem_stableSet_comm.mp (hΦ_s y hy_ball s₁ hs₁))
            (hΦ_s y hy_ball s₂ hs₂)
        have hloc : Φ y s₂ ∈ localStableSet F ε (Φ y s₁) := by
          have hmem : Φ y s₂ ∈ stableSet F (Φ y s₁) ∩ Set.range (hpos (Φ y s₁)) :=
            ⟨hΦ_st, (hh (Φ y s₁)).2.2.1 (by rwa [Metric.mem_ball, dist_comm])⟩
          rw [stableSet_inter_range_chart_eq_plaque hlam hε hr₀ hcon_s hcon_u hpos hh hinc
            (mem_stableSet_self F (Φ y s₁)) ⟨(0, 0), (hh (Φ y s₁)).2.1⟩] at hmem
          exact hmem.1
        calc dist ((F ^ (L : ℤ)) (Φ y s₁)) ((F ^ (L : ℤ)) (Φ y s₂))
            ≤ lam ^ L * dist (Φ y s₁) (Φ y s₂) := hcon_s _ _ hloc L
          _ ≤ lam ^ L * r₀ := mul_le_mul_of_nonneg_left hdist_Φ.le (pow_nonneg hlam.1.le L)
          _ = r₀ * lam ^ L := mul_comm _ _
      have hgrid : ∀ n : ℕ, n ≤ N →
          dist ((F ^ (L : ℤ)) (Φ y 0)) ((F ^ (L : ℤ)) (Φ y ((n : ℝ) / (N : ℝ)))) ≤
            (n : ℝ) * r₀ * lam ^ L := fun n ↦ by
        induction n with
        | zero => intro _; simp
        | succ n ih =>
          intro hn
          have hprev := ih (Nat.le_of_succ_le hn)
          have hs1 : (n : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast (Nat.le_of_succ_le hn))⟩
          have hs2 : ((n + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hn)⟩
          have hdiff : |(n : ℝ) / (N : ℝ) - ((n + 1 : ℕ) : ℝ) / (N : ℝ)| < η := by
            have h1 : (n : ℝ) / (N : ℝ) - ((n + 1 : ℕ) : ℝ) / (N : ℝ) = -(1 / (N : ℝ)) := by
              push_cast; field_simp; ring
            rw [h1, abs_neg, abs_of_pos (by positivity)]; exact h1N_lt
          have hst := hstep_con _ hs1 _ hs2 hdiff
          calc dist ((F ^ (L : ℤ)) (Φ y 0)) ((F ^ (L : ℤ)) (Φ y (((n + 1 : ℕ) : ℝ) / (N : ℝ))))
              ≤ dist ((F ^ (L : ℤ)) (Φ y 0)) ((F ^ (L : ℤ)) (Φ y ((n : ℝ) / (N : ℝ)))) +
                  dist ((F ^ (L : ℤ)) (Φ y ((n : ℝ) / (N : ℝ))))
                    ((F ^ (L : ℤ)) (Φ y (((n + 1 : ℕ) : ℝ) / (N : ℝ)))) := dist_triangle _ _ _
            _ ≤ (n : ℝ) * r₀ * lam ^ L + r₀ * lam ^ L := add_le_add hprev hst
            _ = ((n + 1 : ℕ) : ℝ) * r₀ * lam ^ L := by push_cast; ring
      let k₀ : ℕ := min N (Nat.floor (t * (N : ℝ)))
      have hk₀_le : k₀ ≤ N := min_le_left _ _
      have hk₀_Icc : (k₀ : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hk₀_le)⟩
      have hdiff_t : |(k₀ : ℝ) / (N : ℝ) - t| < η := by
        have hfl_nn : 0 ≤ t * (N : ℝ) := mul_nonneg ht.1 hN_pos.le
        have hfl_le : (Nat.floor (t * (N : ℝ)) : ℝ) ≤ t * (N : ℝ) := Nat.floor_le hfl_nn
        have hfl_lt : t * (N : ℝ) < (Nat.floor (t * (N : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
        have hle_t : (k₀ : ℝ) / (N : ℝ) ≤ t := by
          rw [div_le_iff₀ hN_pos]
          have : (k₀ : ℝ) ≤ (Nat.floor (t * (N : ℝ)) : ℝ) := by exact_mod_cast min_le_right _ _
          linarith
        have hlt_add : t - (k₀ : ℝ) / (N : ℝ) < 1 / (N : ℝ) := by
          by_cases hmin : Nat.floor (t * (N : ℝ)) ≤ N
          · have hk_eq : (k₀ : ℝ) = (Nat.floor (t * (N : ℝ)) : ℝ) := by
              simp [k₀, min_eq_right hmin]
            rw [hk_eq, sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hN_pos]
            linarith
          · push Not at hmin
            have hk_eq : (k₀ : ℝ) = (N : ℝ) := by simp [k₀, min_eq_left hmin.le]
            rw [hk_eq, div_self hN_pos.ne']
            linarith [ht.2, (show (0 : ℝ) < 1 / (N : ℝ) by positivity)]
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_t)]
        exact hlt_add.trans h1N_lt
      calc dist ((F ^ (L : ℤ)) (Φ y 0)) ((F ^ (L : ℤ)) (Φ y t))
          ≤ dist ((F ^ (L : ℤ)) (Φ y 0)) ((F ^ (L : ℤ)) (Φ y ((k₀ : ℝ) / (N : ℝ)))) +
              dist ((F ^ (L : ℤ)) (Φ y ((k₀ : ℝ) / (N : ℝ)))) ((F ^ (L : ℤ)) (Φ y t)) :=
            dist_triangle _ _ _
        _ ≤ (k₀ : ℝ) * r₀ * lam ^ L + r₀ * lam ^ L :=
            add_le_add (hgrid k₀ hk₀_le) (hstep_con _ hk₀_Icc t ht hdiff_t)
        _ ≤ (N : ℝ) * r₀ * lam ^ L + r₀ * lam ^ L := by
            have hkn : (k₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk₀_le
            have hnn : 0 ≤ r₀ * lam ^ L := mul_nonneg hr₀.le (pow_nonneg hlam.1.le L)
            nlinarith
        _ = ((N + 1 : ℕ) : ℝ) * r₀ * lam ^ L := by push_cast; ring
    -- Since `z (φ i) → w₀`, eventually `z (φ i)` lies near `w₀` in `hpos w₀` and in `H_-(c)`.
    have hdist_ab : 0 < dist a₀ b₀ := dist_pos.mpr fun h0 ↦
      leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hab₀ (h0 ▸ hab₀)
    let C₀ : ℝ := max (((N + 2 : ℕ) : ℝ) * r₀) (ε / 2)
    have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have htend_lam : Tendsto (fun i : ℕ ↦ C₀ * lam ^ (φ i * m)) atTop (nhds 0) := by
      have hsub : Tendsto (fun i : ℕ ↦ φ i * m) atTop atTop :=
        (tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.mul_le_mul_right m hab)
          fun b ↦ ⟨b, Nat.le_mul_of_pos_right b hm⟩).comp hφ_mono.tendsto_atTop
      have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hlam.1.le hlam.2).comp hsub).const_mul C₀
      simpa only [Function.comp_def, mul_zero] using h1
    have hcu_cont : ContinuousAt (chartCoordU (hpos w₀) (hh w₀).1.1) w₀ :=
      (continuousOn_chartCoordU (hh w₀).1.1).continuousAt
        ((hh w₀).1.1.isOpen_range.mem_nhds ⟨(0, 0), (hh w₀).2.1⟩)
    have hcu_w₀ : chartCoordU (hpos w₀) (hh w₀).1.1 w₀ = 0 := by
      calc chartCoordU (hpos w₀) (hh w₀).1.1 w₀
          = chartCoordU (hpos w₀) (hh w₀).1.1 (hpos w₀ (0, 0)) := congrArg _ (hh w₀).2.1.symm
        _ = 0 := chartCoordU_apply (hh w₀).1.1 0 0
    have hΦ0_cont : ContinuousAt (fun x : E ↦ hpos w₀ (0, chartCoordU (hpos w₀) (hh w₀).1.1 x))
        w₀ :=
      ((hh w₀).1.1.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.comp
        hcu_cont
    have hev1 : ∀ᶠ i in atTop, dist (zseq (φ i)) w₀ < r₀ :=
      hφ_tend.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
    have hev2 : ∀ᶠ i in atTop,
        chartCoordU (hpos w₀) (hh w₀).1.1 (zseq (φ i)) ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin u)) (δ / 2) := by
      refine (hcu_cont.tendsto.comp hφ_tend).eventually ?_
      rw [hcu_w₀]
      exact Metric.closedBall_mem_nhds 0 (half_pos hδ_pos)
    have hev3 : ∀ᶠ i in atTop, zseq (φ i) ∈ unstableHalfNeg F hpos c :=
      hφ_tend.eventually
        ((unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc c).1.mem_nhds hw₀c.2)
    have hev4 : ∀ᶠ i in atTop,
        dist (zseq (φ i)) (hpos w₀ (0, chartCoordU (hpos w₀) (hh w₀).1.1 (zseq (φ i)))) < r₀ := by
      have hdist_tend : Tendsto (fun i ↦
          dist (zseq (φ i)) (hpos w₀ (0, chartCoordU (hpos w₀) (hh w₀).1.1 (zseq (φ i)))))
          atTop (nhds (dist w₀ (hpos w₀ (0, chartCoordU (hpos w₀) (hh w₀).1.1 w₀)))) :=
        hφ_tend.dist (hΦ0_cont.tendsto.comp hφ_tend)
      have hlim : dist w₀ (hpos w₀ (0, chartCoordU (hpos w₀) (hh w₀).1.1 w₀)) = 0 := by
        rw [hcu_w₀, (hh w₀).2.1, dist_self]
      rw [hlim] at hdist_tend
      exact hdist_tend.eventually (Iio_mem_nhds hr₀)
    have hev5 : ∀ᶠ i in atTop, C₀ * lam ^ (φ i * m) < dist a₀ b₀ :=
      htend_lam.eventually (Iio_mem_nhds hdist_ab)
    obtain ⟨i, hi1, hi2, hi3, hi4, hi5⟩ :=
      (hev1.and (hev2.and (hev3.and (hev4.and hev5)))).exists
    let j : ℕ := φ i
    let L : ℕ := j * m
    let ui : EuclideanSpace ℝ (Fin u) := chartCoordU (hpos w₀) (hh w₀).1.1 (zseq j)
    have hui_ball : ui ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin u)) δ :=
      Metric.closedBall_subset_ball (half_lt_self hδ_pos) hi2
    have hzj_in : zseq j ∈ Set.range (hpos w₀) := (hh w₀).2.2.1 (Metric.mem_ball.mpr hi1)
    have hΦ0_eq : Φ ui 0 = hpos w₀ (0, ui) := hΦ_init ui hui_ball
    have hzj_loc_Φ0 : zseq j ∈ localStableSet F ε (Φ ui 0) := by
      rw [hΦ0_eq, mem_localStableSet_iff_chartCoordU_eq (hh w₀).1 ⟨_, rfl⟩ hzj_in,
        chartCoordU_apply]
    have hzj_s_Φ0 : zseq j ∈ stableSet F (Φ ui 0) :=
      localStableSet_subset_stableSet_of_exp hlam hcon_s _ hzj_loc_Φ0
    have hΦ1_s : Φ ui 1 ∈ stableSet F (zseq j) :=
      mem_stableSet_trans (mem_stableSet_comm.mp hzj_s_Φ0)
        (hΦ_s ui hui_ball 1 ⟨zero_le_one, le_rfl⟩)
    have hΦ1_u_c : Φ ui 1 ∈ unstableSet F c := by
      rw [← hΦ1]; exact hΦ_u ui hui_ball 1 ⟨zero_le_one, le_rfl⟩
    have hΦ1_Λ : Φ ui 1 ∈ Λ := hΛ_u c hcΛ hΦ1_u_c
    -- `LeafLt (zseq j) (Φ ui 1)` since `zseq j ∈ H_-(c) = H_-(Φ ui 1)`.
    have hzj_lt_Φ1 : LeafLt F hpos (zseq j) (Φ ui 1) := by
      have hneg_eq : unstableHalfNeg F hpos (Φ ui 1) = unstableHalfNeg F hpos c :=
        (unstableHalfSpaces_eq_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          hΦ1_u_c).1
      have hzj_neg : zseq j ∈ unstableHalfNeg F hpos (Φ ui 1) := hneg_eq.symm ▸ hi3
      obtain ⟨ez, hez0, hez_lt⟩ :=
        exists_centered_leafLt_stableSet_homeomorph hlam hε hr₀ hcon_s hcon_u hpos hh hinc (zseq j)
      let t1 : ℝ := ez.symm ⟨Φ ui 1, hΦ1_s⟩
      have ht1_eq : (ez t1 : E) = Φ ui 1 :=
        congrArg Subtype.val (ez.apply_symm_apply ⟨Φ ui 1, hΦ1_s⟩)
      have hsp1 := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc (Φ ui 1)
      have ht1_pos : 0 < t1 := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with h0 | hneg
        · have heq : Φ ui 1 = zseq j := by rw [← ht1_eq, h0, hez0]
          have hmem : zseq j ∈ (unstableSet F (Φ ui 1))ᶜ := hsp1.2.2.2.2.2.1 ▸ Or.inl hzj_neg
          exact hmem (heq ▸ mem_unstableSet_self F (zseq j))
        · have hlt : LeafLt F hpos (Φ ui 1) (zseq j) := by
            simpa only [ht1_eq, hez0] using hez_lt hneg
          exact Set.disjoint_left.mp hsp1.2.2.2.2.1 hzj_neg hlt.1
      simpa only [ht1_eq, hez0] using hez_lt ht1_pos
    -- Since `(zseq j, bseq j) ∩ Λ = ∅` and `Φ ui 1 ∈ Λ`, we have `bseq j ≤ Φ ui 1` along `W^s`.
    have hb_le_Φ1 : bseq j = Φ ui 1 ∨ LeafLt F hpos (bseq j) (Φ ui 1) := by
      obtain ⟨ez, -, hez_lt⟩ :=
        exists_centered_leafLt_stableSet_homeomorph hlam hε hr₀ hcon_s hcon_u hpos hh hinc (zseq j)
      let tb := ez.symm ⟨bseq j, hzb_s j⟩
      let t1 := ez.symm ⟨Φ ui 1, hΦ1_s⟩
      have htb : (ez tb : E) = bseq j := congrArg Subtype.val (ez.apply_symm_apply _)
      have ht1 : (ez t1 : E) = Φ ui 1 := congrArg Subtype.val (ez.apply_symm_apply _)
      rcases lt_trichotomy tb t1 with hlt | heq | hgt
      · exact Or.inr (by simpa only [htb, ht1] using hez_lt hlt)
      · exact Or.inl (by rw [← htb, ← ht1, heq])
      · exfalso
        have hlt : LeafLt F hpos (Φ ui 1) (bseq j) := by simpa only [htb, ht1] using hez_lt hgt
        exact hzb_gap j (Φ ui 1) hΦ1_s hzj_lt_Φ1 hlt hΦ1_Λ
    -- Forward distance identity: `dist a₀ b₀ = dist (F^L (zseq j)) (F^L (bseq j))`.
    have hdist_FL : dist a₀ b₀ = dist ((F ^ (L : ℤ)) (zseq j)) ((F ^ (L : ℤ)) (bseq j)) := by
      obtain ⟨hL, -, hL_conj⟩ := hΓ_norm (gj j) (hgjΓ j) (L : ℤ)
      dsimp only [zseq, bseq]
      rw [hL_conj, hL_conj, (hdeck_iso hL).dist_eq, ← Homeomorph.mul_apply, ← zpow_add,
        add_neg_cancel, zpow_zero, Homeomorph.one_apply, ← Homeomorph.mul_apply, ← zpow_add,
        add_neg_cancel, zpow_zero, Homeomorph.one_apply]
    -- Compare `bseq j` with `Φ ui 0` along `W^s(Φ ui 0)`.
    have hb_s_Φ0 : bseq j ∈ stableSet F (Φ ui 0) := mem_stableSet_trans hzj_s_Φ0 (hzb_s j)
    have hbound : dist a₀ b₀ ≤ C₀ * lam ^ L := by
      rw [hdist_FL]
      obtain ⟨e0, -, he0_lt⟩ :=
        exists_centered_leafLt_stableSet_homeomorph hlam hε hr₀ hcon_s hcon_u hpos hh hinc (Φ ui 0)
      let tb := e0.symm ⟨bseq j, hb_s_Φ0⟩
      let t0 := e0.symm ⟨Φ ui 0, mem_stableSet_self F (Φ ui 0)⟩
      have htb : (e0 tb : E) = bseq j := congrArg Subtype.val (e0.apply_symm_apply _)
      have ht0 : (e0 t0 : E) = Φ ui 0 := congrArg Subtype.val (e0.apply_symm_apply _)
      rcases lt_or_ge tb t0 with hlt | hge
      · -- Case 2: `LeafLt (bseq j) (Φ ui 0)`, so `bseq j` lies in the local chart `hpos w₀`.
        have hb_lt_Φ0 : LeafLt F hpos (bseq j) (Φ ui 0) := by
          simpa only [htb, ht0] using he0_lt hlt
        let sj : ℝ := chartCoordS (hpos w₀) (hh w₀).1.1 (zseq j)
        have hzj_eq : hpos w₀ (realEquivEuclideanOne sj, ui) = zseq j :=
          chart_apply_coords (hh w₀).1.1 hzj_in
        have hsj_neg : sj < 0 := by
          by_contra hnn; push Not at hnn
          have h1 : zseq j = Φ ui 0 ∨ LeafLt F hpos (Φ ui 0) (zseq j) := by
            rcases eq_or_lt_of_le hnn with h0 | hpos_s
            · left; rw [← hzj_eq, ← h0, realEquivEuclideanOne_zero, hΦ0_eq]
            · right
              rw [← hzj_eq, hΦ0_eq]
              apply leafLt_of_chartCoordS_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc
                ⟨_, rfl⟩ ⟨_, rfl⟩
              rw [chartCoordS_apply, chartCoordS_apply, realEquivEuclideanOne_apply]
              exact hpos_s
          rcases h1 with heq | hgt
          · exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc (hzb_lt j)
              (heq ▸ hb_lt_Φ0)
          · exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc
              (leafLt_trans hlam hε hr₀ hcon_s hcon_u hpos hh hinc hgt (hzb_lt j)) hb_lt_Φ0
        -- IVT along `s ↦ hpos w₀ (realEquivEuclideanOne s, ui)` for `s ∈ [sj, 0]`.
        have hseg_s : ∀ s : ℝ, hpos w₀ (realEquivEuclideanOne s, ui) ∈ stableSet F (Φ ui 0) :=
          fun s ↦ localStableSet_subset_stableSet_of_exp hlam hcon_s _ (by
            rw [hΦ0_eq, mem_localStableSet_iff_chartCoordU_eq (hh w₀).1 ⟨_, rfl⟩ ⟨_, rfl⟩,
              chartCoordU_apply, chartCoordU_apply])
        let g : ℝ → ℝ := fun s ↦ e0.symm ⟨hpos w₀ (realEquivEuclideanOne s, ui), hseg_s s⟩
        have hg_cont : Continuous g :=
          e0.symm.continuous.comp
            (((hh w₀).1.1.continuous.comp
              (realEquivEuclideanOne.continuous.prodMk continuous_const)).subtype_mk hseg_s)
        have hg_sj : g sj = e0.symm ⟨zseq j, hzj_s_Φ0⟩ := by
          dsimp only [g]; congr 1; exact Subtype.ext hzj_eq
        have hg_0 : g 0 = t0 := by
          dsimp only [g, t0]; congr 1
          exact Subtype.ext (show hpos w₀ (realEquivEuclideanOne 0, ui) = Φ ui 0 by
            rw [realEquivEuclideanOne_zero, hΦ0_eq])
        have htz_lt_tb : e0.symm ⟨zseq j, hzj_s_Φ0⟩ < tb := by
          by_contra hge'; push Not at hge'
          rcases eq_or_lt_of_le hge' with heq | hgt
          · have h1 : bseq j = zseq j := congrArg Subtype.val (e0.symm.injective heq)
            exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc (hzb_lt j) (h1 ▸ hzb_lt j)
          · have h1 : LeafLt F hpos (bseq j) (zseq j) := by
              simpa only [htb, e0.apply_symm_apply] using he0_lt hgt
            exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc (hzb_lt j) h1
        have hmem_Icc : tb ∈ Set.Icc (g sj) (g 0) := by
          rw [hg_sj, hg_0]; exact ⟨htz_lt_tb.le, hlt.le⟩
        obtain ⟨sb, -, hgsb⟩ := intermediate_value_Icc hsj_neg.le hg_cont.continuousOn hmem_Icc
        have hb_eq : hpos w₀ (realEquivEuclideanOne sb, ui) = bseq j :=
          congrArg Subtype.val (e0.symm.injective hgsb)
        have hb_loc_s : bseq j ∈ localStableSet F ε (zseq j) := by
          rw [← hb_eq, mem_localStableSet_iff_chartCoordU_eq (hh w₀).1 hzj_in ⟨_, rfl⟩,
            chartCoordU_apply]
        have hdist_zb : dist (zseq j) (bseq j) < ε / 2 := by
          have h1 : dist (zseq j) w₀ < ε / 4 := (hh w₀).2.2.2 hzj_in
          have h2 : dist (bseq j) w₀ < ε / 4 := (hh w₀).2.2.2 ⟨_, hb_eq⟩
          calc dist (zseq j) (bseq j) ≤ dist (zseq j) w₀ + dist w₀ (bseq j) := dist_triangle _ _ _
            _ = dist (zseq j) w₀ + dist (bseq j) w₀ := by rw [dist_comm w₀]
            _ < ε / 4 + ε / 4 := add_lt_add h1 h2
            _ = ε / 2 := by ring
        calc dist ((F ^ (L : ℤ)) (zseq j)) ((F ^ (L : ℤ)) (bseq j))
            ≤ lam ^ L * dist (zseq j) (bseq j) := hcon_s _ _ hb_loc_s L
          _ ≤ lam ^ L * (ε / 2) := mul_le_mul_of_nonneg_left hdist_zb.le (pow_nonneg hlam.1.le L)
          _ = (ε / 2) * lam ^ L := mul_comm _ _
          _ ≤ C₀ * lam ^ L := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hlam.1.le L)
      · -- Case 1: `Φ ui 0 ≤ bseq j ≤ Φ ui 1`, so `bseq j = Φ ui t` for some `t ∈ [0, 1]`.
        have hlo : bseq j = Φ ui 0 ∨ LeafLt F hpos (Φ ui 0) (bseq j) := by
          rcases eq_or_lt_of_le hge with heq | hgt
          · exact Or.inl (htb.symm.trans ((congrArg (fun r ↦ (e0 r : E)) heq.symm).trans ht0))
          · exact Or.inr (by simpa only [htb, ht0] using he0_lt hgt)
        obtain ⟨t, ht, hΦt⟩ := hΦ_surj ui hui_ball (bseq j) hb_s_Φ0 hlo hb_le_Φ1
        have hstep1 : dist ((F ^ (L : ℤ)) (zseq j)) ((F ^ (L : ℤ)) (Φ ui 0)) ≤ r₀ * lam ^ L := by
          rw [dist_comm]
          calc dist ((F ^ (L : ℤ)) (Φ ui 0)) ((F ^ (L : ℤ)) (zseq j))
              ≤ lam ^ L * dist (Φ ui 0) (zseq j) := hcon_s _ _ hzj_loc_Φ0 L
            _ ≤ lam ^ L * r₀ := mul_le_mul_of_nonneg_left
                (by rw [dist_comm, hΦ0_eq]; exact hi4.le) (pow_nonneg hlam.1.le L)
            _ = r₀ * lam ^ L := mul_comm _ _
        have hstep2 : dist ((F ^ (L : ℤ)) (Φ ui 0)) ((F ^ (L : ℤ)) (bseq j)) ≤
            ((N + 1 : ℕ) : ℝ) * r₀ * lam ^ L := by
          rw [← hΦt]; exact htube_bound ui hi2 t ht L
        calc dist ((F ^ (L : ℤ)) (zseq j)) ((F ^ (L : ℤ)) (bseq j))
            ≤ dist ((F ^ (L : ℤ)) (zseq j)) ((F ^ (L : ℤ)) (Φ ui 0)) +
                dist ((F ^ (L : ℤ)) (Φ ui 0)) ((F ^ (L : ℤ)) (bseq j)) := dist_triangle _ _ _
          _ ≤ r₀ * lam ^ L + ((N + 1 : ℕ) : ℝ) * r₀ * lam ^ L := add_le_add hstep1 hstep2
          _ = ((N + 2 : ℕ) : ℝ) * r₀ * lam ^ L := by push_cast; ring
          _ ≤ C₀ * lam ^ L := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hlam.1.le L)
    exact not_lt_of_ge hbound hi5
  -- Step 3: Pull `w₀` backward into `K` and find a recurrence `w_{j₂} ∈ W^u(w_{j₁})`.
  choose hj hhjΓ hhjK using fun j : ℕ ↦ hK_cov ((F ^ (-((j * m : ℕ) : ℤ))) w₀)
  let wseq : ℕ → E := fun j ↦ hj j • (F ^ (-((j * m : ℕ) : ℤ))) w₀
  have hw_Λ : ∀ j : ℕ, wseq j ∈ Λ := fun j ↦
    hΛ_Γ (hj j) (hhjΓ j) _ ((hFnegjm_Λ j w₀).mp hw₀_Λ)
  have hw_disj : ∀ (j : ℕ) (c : E), c ∈ stableSet F (wseq j) →
      LeafLt F hpos (wseq j) c → c ∉ Λ := by
    intro j c hcs hlt hcΛ
    let c₀ : E := (F ^ ((j * m : ℕ) : ℤ)) ((hj j)⁻¹ • c)
    have hc_eq : c = hj j • (F ^ (-((j * m : ℕ) : ℤ))) c₀ := by
      dsimp only [c₀]
      rw [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Homeomorph.one_apply,
        smul_inv_smul]
    rw [hc_eq] at hcs hlt hcΛ
    have hc₀_s : c₀ ∈ stableSet F w₀ :=
      ((zpow_preserves_stableSet_and_unstableSet F (-((j * m : ℕ) : ℤ))).1 w₀ c₀).mpr
        (((deck_preserves_stableSet_and_unstableSet hdeck_iso hsem (hj j)).1 _ _).mpr hcs)
    have hc₀_lt : LeafLt F hpos w₀ c₀ :=
      (hFnegjm_lt j w₀ c₀).mpr (((hΓ_mem (hj j)).mp (hhjΓ j) _ _).mpr hlt)
    have hc₀_Λ : c₀ ∈ Λ := (hFnegjm_Λ j c₀).mpr ((hΛ_Γ_iff (hj j) (hhjΓ j) _).mpr hcΛ)
    exact hw₀_disj c₀ hc₀_s hc₀_lt hc₀_Λ
  obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover (fun c : E ↦ Metric.ball c (r₀ / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hr₀)⟩)
  have hpick : ∀ j : ℕ, ∃ c : s, wseq j ∈ Metric.ball c.1 (r₀ / 2) := fun j ↦ by
    obtain ⟨c, hc_s, hball⟩ := Set.mem_iUnion₂.mp (hs (hhjK j))
    exact ⟨⟨c, hc_s⟩, hball⟩
  choose idx hidx using hpick
  obtain ⟨j₁, j₂, hne, hidx_eq⟩ := Finite.exists_ne_map_eq_of_infinite idx
  wlog hlt_j : j₁ < j₂ generalizing j₁ j₂ with hsym
  · exact hsym j₂ j₁ hne.symm hidx_eq.symm (lt_of_le_of_ne (not_lt.mp hlt_j) hne.symm)
  have hdist_w : dist (wseq j₁) (wseq j₂) < r₀ := by
    have h1 : dist (wseq j₁) (idx j₁).1 < r₀ / 2 := Metric.mem_ball.mp (hidx j₁)
    have h2 : dist (wseq j₂) (idx j₁).1 < r₀ / 2 := by
      rw [hidx_eq]; exact Metric.mem_ball.mp (hidx j₂)
    calc dist (wseq j₁) (wseq j₂)
        ≤ dist (wseq j₁) (idx j₁).1 + dist (idx j₁).1 (wseq j₂) := dist_triangle _ _ _
      _ = dist (wseq j₁) (idx j₁).1 + dist (wseq j₂) (idx j₁).1 := by rw [dist_comm (idx j₁).1]
      _ < r₀ / 2 + r₀ / 2 := add_lt_add h1 h2
      _ = r₀ := add_halves r₀
  have hw_u : wseq j₁ ∈ unstableSet F (wseq j₂) :=
    mem_unstableSet_comm.mp (mem_unstableSet_of_posRay_disjoint_of_dist_lt
      hlam hε hr₀ hcon_s hcon_u hpos hh hinc hΛ_u (hw_Λ j₁) (hw_Λ j₂) hdist_w
      (hw_disj j₁) (hw_disj j₂))
  -- Step 4: Build `H₁ = g₁ • F^{k₁}` (`k₁ = (j₂ - j₁) * m`) and fixpoint `p₁ ∈ W^u(w_{j₂})`.
  let d_j : ℕ := j₂ - j₁
  let k₁ : ℕ := d_j * m
  have hk₁_pos : 0 < k₁ := Nat.mul_pos (Nat.sub_pos_of_lt hlt_j) hm
  obtain ⟨h', hh'Γ, hh'_conj⟩ := hΓ_norm (hj j₂) (hhjΓ j₂) (k₁ : ℤ)
  let g₁ : deck P := hj j₁ * h'⁻¹
  have hg₁Γ : g₁ ∈ Γ := Γ.mul_mem (hhjΓ j₁) (Γ.inv_mem hh'Γ)
  have hH₁_w : g₁ • (F ^ (k₁ : ℤ)) (wseq j₂) = wseq j₁ := by
    dsimp only [wseq, g₁]
    rw [hh'_conj, mul_smul, inv_smul_smul, ← Homeomorph.mul_apply, ← zpow_add]
    have hexp : (k₁ : ℤ) + -((j₂ * m : ℕ) : ℤ) = -((j₁ * m : ℕ) : ℤ) := by
      have : d_j + j₁ = j₂ := Nat.sub_add_cancel hlt_j.le
      dsimp only [k₁]; push_cast
      have hcast : (d_j : ℤ) + (j₁ : ℤ) = (j₂ : ℤ) := by exact_mod_cast this
      nlinarith
    rw [hexp]
  have hH₁_mem : g₁ • (F ^ (k₁ : ℤ)) (wseq j₂) ∈ unstableSet F (wseq j₂) := hH₁_w ▸ hw_u
  obtain ⟨p₁, hp₁_u, hp₁_fix⟩ := exists_fixedPt_in_unstableSet_of_map_mem hdeck_iso hsem
    hlam hε hr₀ hcon_s hcon_u hpos hh hinc hk₁_pos g₁ hH₁_mem
  have hp₁_Λ : p₁ ∈ Λ := hΛ_u (wseq j₂) (hw_Λ j₂) hp₁_u
  have hH₁_Λ : ∀ x : E, x ∈ Λ ↔ g₁ • (F ^ (k₁ : ℤ)) x ∈ Λ := fun x ↦
    (hFjm_Λ d_j x).trans (hΛ_Γ_iff g₁ hg₁Γ _)
  have hH₁_lt : ∀ a b : E, LeafLt F hpos a b ↔
      LeafLt F hpos (g₁ • (F ^ (k₁ : ℤ)) a) (g₁ • (F ^ (k₁ : ℤ)) b) := fun a b ↦
    (hFjm_lt d_j a b).trans ((hΓ_mem g₁).mp hg₁Γ _ _)
  -- Step 5: Show `W^s_+(p₁) ∩ Λ = ∅` using `H₁^{-n}(w_{j₂}) → p₁` and `exists_stableSegment_tube`.
  have hp₁_disj : ∀ w ∈ stableSet F p₁, LeafLt F hpos p₁ w → w ∉ Λ := by
    intro w hw_s hp₁w hwΛ
    let H₁ : E ≃ₜ E := (F ^ (k₁ : ℤ)).trans g₁.1
    have hH₁_app : ∀ y : E, g₁ • (F ^ (k₁ : ℤ)) y = H₁ y := fun _ ↦ rfl
    have hH₁_s : ∀ a b : E, b ∈ stableSet F a ↔ H₁ b ∈ stableSet F (H₁ a) := fun a b ↦
      ((zpow_preserves_stableSet_and_unstableSet F (k₁ : ℤ)).1 a b).trans
        ((deck_preserves_stableSet_and_unstableSet hdeck_iso hsem g₁).1 _ _)
    have hH₁_u : ∀ a b : E, b ∈ unstableSet F a ↔ H₁ b ∈ unstableSet F (H₁ a) := fun a b ↦
      ((zpow_preserves_stableSet_and_unstableSet F (k₁ : ℤ)).2 a b).trans
        ((deck_preserves_stableSet_and_unstableSet hdeck_iso hsem g₁).2 _ _)
    have hH₁_symm_lt : ∀ a b : E, LeafLt F hpos a b ↔ LeafLt F hpos (H₁.symm a) (H₁.symm b) :=
      fun a b ↦ by
        have h := hH₁_lt (H₁.symm a) (H₁.symm b)
        rw [hH₁_app, hH₁_app, H₁.apply_symm_apply, H₁.apply_symm_apply] at h
        exact h.symm
    have hH₁_symm_s : ∀ a b : E, b ∈ stableSet F a ↔ H₁.symm b ∈ stableSet F (H₁.symm a) :=
      fun a b ↦ by
        have h := hH₁_s (H₁.symm a) (H₁.symm b)
        exact (by simpa only [H₁.apply_symm_apply] using h.symm)
    have hH₁_symm_u : ∀ a b : E, b ∈ unstableSet F a ↔ H₁.symm b ∈ unstableSet F (H₁.symm a) :=
      fun a b ↦ by
        have h := hH₁_u (H₁.symm a) (H₁.symm b)
        exact (by simpa only [H₁.apply_symm_apply] using h.symm)
    have hiter_disj : ∀ (n : ℕ) (q : E), q ∈ stableSet F ((H₁ ^ (-(n : ℤ))) (wseq j₂)) →
        LeafLt F hpos ((H₁ ^ (-(n : ℤ))) (wseq j₂)) q → q ∉ Λ := by
      intro n
      induction n with
      | zero => simpa using hw_disj j₂
      | succ n ih =>
        intro q hqs hlt hqΛ
        have hstep : (H₁ ^ (-((n + 1 : ℕ) : ℤ))) (wseq j₂) =
            H₁.symm ((H₁ ^ (-(n : ℤ))) (wseq j₂)) := by
          rw [show -((n + 1 : ℕ) : ℤ) = -1 + -(n : ℤ) by omega, zpow_add, zpow_neg_one,
            Homeomorph.mul_apply]; rfl
        rw [hstep] at hqs hlt
        exact ih (H₁ q) ((hH₁_symm_s _ _).mpr (by simpa only [H₁.symm_apply_apply] using hqs))
          ((hH₁_symm_lt _ _).mpr (by simpa only [H₁.symm_apply_apply] using hlt))
          ((hH₁_Λ q).mp hqΛ)
    have hiter_u : ∀ n : ℕ, (H₁ ^ (-(n : ℤ))) (wseq j₂) ∈ unstableSet F p₁ := fun n ↦ by
      induction n with
      | zero => simpa using mem_unstableSet_comm.mp hp₁_u
      | succ n ih =>
        have hstep : (H₁ ^ (-((n + 1 : ℕ) : ℤ))) (wseq j₂) =
            H₁.symm ((H₁ ^ (-(n : ℤ))) (wseq j₂)) := by
          rw [show -((n + 1 : ℕ) : ℤ) = -1 + -(n : ℤ) by omega, zpow_add, zpow_neg_one,
            Homeomorph.mul_apply]; rfl
        rw [hstep]
        have hfix : H₁.symm p₁ = p₁ := by
          apply H₁.injective; rw [H₁.apply_symm_apply]; exact hp₁_fix.symm
        rw [← hfix]
        exact (hH₁_symm_u p₁ _).mp ih
    obtain ⟨δ, hδ_pos, Φ, -, -, hΦ1, hΦ_init, hΦ_u, hΦ_s, hΦ_lt, -⟩ :=
      exists_stableSegment_tube hlam hε hr₀ hcon_s hcon_u hpos hh hinc hw_s hp₁w
    have htend : Tendsto (fun n : ℕ ↦ (H₁ ^ (-(n : ℤ))) (wseq j₂)) atTop (nhds p₁) :=
      tendsto_unstableSet_of_fixedPt hdeck_iso hsem hk₁_pos g₁ hp₁_fix
        (mem_unstableSet_comm.mp hp₁_u)
    have hcu_cont : ContinuousAt (chartCoordU (hpos p₁) (hh p₁).1.1) p₁ :=
      (continuousOn_chartCoordU (hh p₁).1.1).continuousAt
        ((hh p₁).1.1.isOpen_range.mem_nhds ⟨(0, 0), (hh p₁).2.1⟩)
    have hcu_p₁ : chartCoordU (hpos p₁) (hh p₁).1.1 p₁ = 0 := by
      calc chartCoordU (hpos p₁) (hh p₁).1.1 p₁
          = chartCoordU (hpos p₁) (hh p₁).1.1 (hpos p₁ (0, 0)) := congrArg _ (hh p₁).2.1.symm
        _ = 0 := chartCoordU_apply (hh p₁).1.1 0 0
    have hev1 : ∀ᶠ (n : ℕ) in atTop, dist ((H₁ ^ (-(n : ℤ))) (wseq j₂)) p₁ < r₀ :=
      htend.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
    have hev2 : ∀ᶠ (n : ℕ) in atTop,
        chartCoordU (hpos p₁) (hh p₁).1.1 ((H₁ ^ (-(n : ℤ))) (wseq j₂)) ∈
          Metric.ball (0 : EuclideanSpace ℝ (Fin u)) δ := by
      refine (hcu_cont.tendsto.comp htend).eventually ?_
      rw [hcu_p₁]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)
    obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
    let yn : E := (H₁ ^ (-(n : ℤ))) (wseq j₂)
    let un : EuclideanSpace ℝ (Fin u) := chartCoordU (hpos p₁) (hh p₁).1.1 yn
    have hyn_in : yn ∈ Set.range (hpos p₁) := (hh p₁).2.2.1 (Metric.mem_ball.mpr hn1)
    have hyn_loc : yn ∈ localUnstableSet F ε p₁ := by
      have hmem : yn ∈ unstableSet F p₁ ∩ Set.range (hpos p₁) := ⟨hiter_u n, hyn_in⟩
      rw [unstableSet_inter_range_chart_eq_plaque hlam hε hr₀ hcon_s hcon_u hpos hh hinc
        (mem_unstableSet_self F p₁) ⟨(0, 0), (hh p₁).2.1⟩] at hmem
      exact hmem.1
    have hyn_s0 : chartCoordS (hpos p₁) (hh p₁).1.1 yn = 0 := by
      have h1 := (mem_localUnstableSet_iff_chartCoordS_eq (hh p₁).1
        ⟨(0, 0), (hh p₁).2.1⟩ hyn_in).mp hyn_loc
      have h0 : chartCoordS (hpos p₁) (hh p₁).1.1 p₁ = 0 := by
        calc chartCoordS (hpos p₁) (hh p₁).1.1 p₁
            = chartCoordS (hpos p₁) (hh p₁).1.1 (hpos p₁ (0, 0)) := congrArg _ (hh p₁).2.1.symm
          _ = 0 := by rw [chartCoordS_apply]; rfl
      exact h1.symm.trans h0
    have hyn_eq : Φ un 0 = yn := by
      rw [hΦ_init un hn2, ← realEquivEuclideanOne_zero, ← hyn_s0]
      exact chart_apply_coords (hh p₁).1.1 hyn_in
    have hq_s : Φ un 1 ∈ stableSet F yn := by
      rw [← hyn_eq]; exact hΦ_s un hn2 1 ⟨zero_le_one, le_rfl⟩
    have hq_lt : LeafLt F hpos yn (Φ un 1) := by
      rw [← hyn_eq]; exact hΦ_lt un hn2 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_lt_one
    have hq_Λ : Φ un 1 ∈ Λ := by
      have h1 : Φ un 1 ∈ unstableSet F w := by
        rw [← hΦ1]; exact hΦ_u un hn2 1 ⟨zero_le_one, le_rfl⟩
      exact hΛ_u w hwΛ h1
    exact hiter_disj n (Φ un 1) hq_s hq_lt hq_Λ
  exact ⟨p₁, k₁, hk₁_pos, g₁, hg₁Γ, hp₁_Λ, hp₁_fix, hH₁_Λ, hH₁_lt, hp₁_disj⟩

end BoundaryGapAndFixedPoint

end

end Dynamics
