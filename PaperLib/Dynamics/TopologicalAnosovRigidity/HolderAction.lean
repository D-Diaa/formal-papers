module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.DeckRank
public import PaperLib.Dynamics.TopologicalAnosovRigidity.LeafQuotient

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.ConditionallyCompleteLattice.Group
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Periodic Unstable Saturation and Hölder Semiconjugacy for Free Line Actions

This module provides two foundational ingredients for deducing global leaf intersection from
Hausdorffness of the unstable leaf space `E / W^u(F)`:

1. **Full saturation of lifted periodic points (`unstableSaturation_eq_univ_of_periodic_of_t2`)**:
   Under Hausdorffness of `E / W^u(F)`, for every orientation-preserving lifted periodic map
   `H = g • F^k` (`k ≥ 1`) fixing `x₀`, the unstable saturation
   `U(x₀) = {y | (W^s(F, x₀) ∩ W^u(F, y)).Nonempty}` equals `Set.univ`.
2. **Hölder real embedding and semiconjugacy (`exists_holder_semiconjugacy_or_discrete`)**:
   Any nontrivial group `G` acting freely by homeomorphisms `φ : G →* (ℝ ≃ₜ ℝ)` admits an injective
   order-preserving homomorphism `τ : G → ℝ` such that either `τ(G)` is discrete
   (`∃ δ > 0, ∀ g ≠ 1, δ ≤ |τ g|`), or `τ(G)` is dense in `ℝ` and `ψ t := sInf {τ g | t ≤ φ g 0}`
   is a continuous monotone equivariant semiconjugacy (`ψ (φ g t) = ψ t + τ g`) scaled by every
   normalizing homeomorphism fixing `0`.
-/

@[expose] public section

namespace Dynamics

open Filter Metric Set Topology

/-! ### 1. Positive parametrization helper and full saturation of lifted periodic points -/

section PeriodicSaturationOfHausdorff

variable {E M : Type*} [MetricSpace E] [CompleteSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] [TopologicalSpace M]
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
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y)))

omit [CompleteSpace E] in
/-- Positively oriented real parametrization `e_s : ℝ ≃ₜ ↥(W^s(F, x))` centered at `x`
(`e_s 0 = x`) and strictly increasing for `LeafLt`. -/
theorem exists_centered_leafLt_stableSet_homeomorph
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
    (x : E) :
    ∃ e_s : ℝ ≃ₜ ↥(stableSet F x),
      (e_s 0 : E) = x ∧
      ∀ {t₁ t₂ : ℝ}, t₁ < t₂ → LeafLt F hpos (e_s t₁ : E) (e_s t₂ : E) := by
  obtain ⟨e₀, he₀_mono⟩ :=
    exists_positively_oriented_stableSet_homeomorph_real hlam hε hr₀ hcon_s hcon_u hpos hh hinc x
  let c₀ : ℝ := e₀ ⟨x, mem_stableSet_self F x⟩
  let shift : ℝ ≃ₜ ℝ := Homeomorph.addRight (-c₀)
  let e : ↥(stableSet F x) ≃ₜ ℝ := e₀.trans shift
  let e_s : ℝ ≃ₜ ↥(stableSet F x) := e.symm
  have he_mono : ∀ (q : E) (hq : q ∈ stableSet F x),
      StrictMono (fun t : ℝ ↦ e ⟨hpos q (realEquivEuclideanOne t, 0),
        mem_stableSet_trans hq (localStableSet_subset_stableSet_of_exp hlam hcon_s q (by
          have h1 : hpos q (realEquivEuclideanOne t, 0) ∈ hpos q '' (Set.univ ×ˢ {0}) :=
            ⟨(realEquivEuclideanOne t, 0), ⟨Set.mem_univ _, rfl⟩, rfl⟩
          rw [((hh q).1.2 0 0).1, (hh q).2.1] at h1; exact h1.1))⟩) := fun q hq t₁ t₂ hlt ↦ by
    change e₀ _ + (-c₀) < e₀ _ + (-c₀)
    linarith [he₀_mono q hq hlt]
  have hpos_es : ∀ (a : E) (t₁ t₂ : ℝ), t₁ < t₂ →
      (∀ t ∈ Set.Icc t₁ t₂, (e_s t : E) ∈ Set.range (hpos a)) →
      chartCoordS (hpos a) (hh a).1.1 (e_s t₁ : E) <
        chartCoordS (hpos a) (hh a).1.1 (e_s t₂ : E) := by
    intro a t₁ t₂ hlt hseg
    have h1_in : (e_s t₁ : E) ∈ Set.range (hpos a) := hseg t₁ ⟨le_rfl, hlt.le⟩
    have h2_in : (e_s t₂ : E) ∈ Set.range (hpos a) := hseg t₂ ⟨hlt.le, le_rfl⟩
    let q : E := (e_s t₁ : E)
    have hq_s : q ∈ stableSet F x := (e_s t₁).2
    let s_fn : ℝ → ℝ := fun t ↦ chartCoordS (hpos a) (hh a).1.1 (e_s t : E)
    -- On `[t₁, t₂]`, `s_fn` is continuous and injective, and locally strictly increasing.
    have hs_cont : ContinuousOn s_fn (Set.Icc t₁ t₂) :=
      (continuousOn_chartCoordS (hh a).1.1).comp
        (continuous_subtype_val.comp e_s.continuous).continuousOn hseg
    have hs_inj : Set.InjOn s_fn (Set.Icc t₁ t₂) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have hloc_r1 : (e_s r₁ : E) ∈ localStableSet F ε q := by
        have hm : (e_s r₁ : E) ∈ stableSet F x ∩ Set.range (hpos a) :=
          ⟨(e_s r₁).2, hseg r₁ hr₁⟩
        rw [stableSet_inter_range_chart_eq_plaque hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          hq_s h1_in] at hm
        exact hm.1
      have hloc_r2 : (e_s r₂ : E) ∈ localStableSet F ε q := by
        have hm : (e_s r₂ : E) ∈ stableSet F x ∩ Set.range (hpos a) :=
          ⟨(e_s r₂).2, hseg r₂ hr₂⟩
        rw [stableSet_inter_range_chart_eq_plaque hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          hq_s h1_in] at hm
        exact hm.1
      have hu1 := (mem_localStableSet_iff_chartCoordU_eq (hh a).1 h1_in (hseg r₁ hr₁)).mp hloc_r1
      have hu2 := (mem_localStableSet_iff_chartCoordU_eq (hh a).1 h1_in (hseg r₂ hr₂)).mp hloc_r2
      have hpt_eq : (e_s r₁ : E) = (e_s r₂ : E) := by
        obtain ⟨⟨s1, u1⟩, h1⟩ := hseg r₁ hr₁
        obtain ⟨⟨s2, u2⟩, h2⟩ := hseg r₂ hr₂
        have hs12 : s1 = s2 := by
          have hs' : s1 0 = s2 0 := by
            have := heq; dsimp only [s_fn] at this
            rw [← h1, ← h2, chartCoordS_apply, chartCoordS_apply] at this; exact this
          ext i; fin_cases i; exact hs'
        have hu12 : u1 = u2 := by
          have := hu1.symm.trans hu2
          rw [← h1, ← h2, chartCoordU_apply, chartCoordU_apply] at this; exact this
        rw [← h1, ← h2, hs12, hu12]
      exact e_s.injective (Subtype.ext hpt_eq)
    -- At `t₁`, moving positively along `hpos q` increases both `e` and `chartCoordS (hpos a)`.
    have hopen_q : IsOpen {r : ℝ | hpos q (realEquivEuclideanOne r, 0) ∈ Set.range (hpos a)} :=
      (hh a).1.1.isOpen_range.preimage ((hh q).1.1.continuous.comp
        ((realEquivEuclideanOne.continuous.comp continuous_id).prodMk continuous_const))
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_q 0
      (show hpos q (realEquivEuclideanOne 0, 0) ∈ Set.range (hpos a) by
        have hz : realEquivEuclideanOne 0 = 0 := by ext i; fin_cases i; simp
        rw [hz, (hh q).2.1]; exact h1_in)
    have hq_pl : ∀ r : ℝ, hpos q (realEquivEuclideanOne r, 0) ∈ stableSet F x := fun r ↦
      mem_stableSet_trans hq_s (localStableSet_subset_stableSet_of_exp hlam hcon_s q (by
        have h1 : hpos q (realEquivEuclideanOne r, 0) ∈ hpos q '' (Set.univ ×ˢ {0}) :=
          ⟨(realEquivEuclideanOne r, 0), ⟨Set.mem_univ _, rfl⟩, rfl⟩
        rw [((hh q).1.2 0 0).1, (hh q).2.1] at h1; exact h1.1))
    let q_t : ℝ → ℝ := fun r ↦ e ⟨hpos q (realEquivEuclideanOne r, 0), hq_pl r⟩
    have hqt0 : q_t 0 = t₁ := by
      have hz : realEquivEuclideanOne 0 = 0 := by ext i; fin_cases i; simp
      dsimp only [q_t]
      have : (⟨hpos q (realEquivEuclideanOne 0, 0), hq_pl 0⟩ : ↥(stableSet F x)) = e_s t₁ :=
        Subtype.ext (by dsimp only; rw [hz, (hh q).2.1])
      rw [this]; exact e.apply_symm_apply t₁
    have hqt_cont : Continuous q_t :=
      e.continuous.comp (Continuous.subtype_mk ((hh q).1.1.continuous.comp
        ((realEquivEuclideanOne.continuous.comp continuous_id).prodMk continuous_const)) _)
    have hqt_pos : t₁ < q_t (δ / 2) := by
      rw [← hqt0]; exact he_mono q hq_s (half_pos hδ_pos)
    have hmid_in : min t₂ (q_t (δ / 2)) ∈ Set.Icc (q_t 0) (q_t (δ / 2)) :=
      ⟨by rw [hqt0]; exact (lt_min hlt hqt_pos).le, min_le_right _ _⟩
    obtain ⟨r_star, hr_mem, hr_eq⟩ := intermediate_value_Icc (half_pos hδ_pos).le
      hqt_cont.continuousOn hmid_in
    have hr_pos : 0 < r_star := by
      rcases eq_or_lt_of_le hr_mem.1 with h0 | hpos'
      · exfalso; rw [← h0, hqt0] at hr_eq
        exact (lt_min hlt hqt_pos).ne hr_eq
      · exact hpos'
    have hr_seg : ∀ r ∈ Set.Icc (0 : ℝ) r_star,
        hpos q (realEquivEuclideanOne r, 0) ∈ Set.range (hpos a) := fun r hr ↦
      hδ_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
        linarith [hr.2, hr_mem.2])
    have hs_inc0 : s_fn t₁ < s_fn (min t₂ (q_t (δ / 2))) := by
      have hinc_q := hinc q a (hh q).1 (hh a).1 0 hr_pos hr_seg
      have h0_eq : hpos q (realEquivEuclideanOne 0, 0) = (e_s t₁ : E) := by
        have hz : realEquivEuclideanOne 0 = 0 := by ext i; fin_cases i; simp
        rw [hz, (hh q).2.1]
      have hr_pt : hpos q (realEquivEuclideanOne r_star, 0) =
          (e_s (min t₂ (q_t (δ / 2))) : E) := by
        have h1 : e_s (q_t r_star) = ⟨hpos q (realEquivEuclideanOne r_star, 0), hq_pl r_star⟩ :=
          e.symm_apply_apply _
        rw [← hr_eq]
        exact (congrArg Subtype.val h1).symm
      rw [h0_eq, hr_pt] at hinc_q
      exact hinc_q
    -- Now `s_fn t₁ < s_fn t₂` by IVT on `[t₁, t₂]`.
    by_contra hnot
    have hgt : s_fn t₂ < s_fn t₁ :=
      lt_of_le_of_ne (le_of_not_gt hnot)
        (fun heq ↦ hlt.ne (hs_inj ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ heq.symm))
    let t_mid := min t₂ (q_t (δ / 2))
    have htmid_gt : t₁ < t_mid := lt_min hlt hqt_pos
    have htmid_le : t_mid ≤ t₂ := min_le_left _ _
    rcases eq_or_lt_of_le htmid_le with hmid_eq | hmid_lt
    · have hs_inc0' : s_fn t₁ < s_fn t_mid := hs_inc0
      rw [hmid_eq] at hs_inc0'; linarith
    · obtain ⟨t_hit, ht_hit, hhit_eq⟩ := intermediate_value_Icc' hmid_lt.le
        (hs_cont.mono (Set.Icc_subset_Icc htmid_gt.le le_rfl)) ⟨hgt.le, hs_inc0.le⟩
      have hne : t₁ ≠ t_hit := ne_of_lt (htmid_gt.trans_le ht_hit.1)
      exact hne (hs_inj ⟨le_rfl, hlt.le⟩ ⟨htmid_gt.le.trans ht_hit.1, ht_hit.2⟩ hhit_eq.symm)
  refine ⟨e_s, ?_, fun {t₁ t₂} hlt ↦
    leafLt_of_positively_oriented_stableSet_homeomorph hlam hε hr₀ hcon_s hcon_u hpos hh hinc
      e_s hpos_es hlt⟩
  have h0 : e ⟨x, mem_stableSet_self F x⟩ = 0 := by
    change e₀ ⟨x, mem_stableSet_self F x⟩ + (-c₀) = 0
    ring
  have he0 : e_s 0 = ⟨x, mem_stableSet_self F x⟩ := by
    rw [← h0]; exact e.symm_apply_apply _
  exact congrArg Subtype.val he0

/-- Under Hausdorffness of `E / W^u(F)`, every lifted orientation-preserving periodic point `x₀`
has full unstable saturation: every unstable leaf intersects `W^s(F, x₀)`. -/
theorem unstableSaturation_eq_univ_of_periodic_of_t2
    (hdeck_iso : ∀ g : deck P, Isometry (fun x : E ↦ g • x))
    (hsem : ∀ x : E, P (F x) = f (P x))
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
    (ht2 : ∀ x₁ x₂ : E, ∀ y z : ℕ → E,
      Tendsto y atTop (nhds x₁) → Tendsto z atTop (nhds x₂) →
      (∀ m : ℕ, z m ∈ unstableSet F (y m)) → x₂ ∈ unstableSet F x₁)
    {x₀ : E} {k : ℕ} (hk : 0 < k) {g : deck P}
    (hfix : g • (F ^ (k : ℤ)) x₀ = x₀)
    (hpres : ∀ a b : E, LeafLt F hpos a b ↔
      LeafLt F hpos (g • (F ^ (k : ℤ)) a) (g • (F ^ (k : ℤ)) b)) :
    ∀ y : E, (stableSet F x₀ ∩ unstableSet F y).Nonempty := by
  let U : Set E := {y : E | (stableSet F x₀ ∩ unstableSet F y).Nonempty}
  change ∀ y : E, y ∈ U
  by_contra hnot
  have hU_ne_univ : U ≠ Set.univ := fun huniv ↦ hnot fun y ↦ huniv ▸ Set.mem_univ y
  have hU_open : IsOpen U :=
    isOpen_unstableSaturation_stableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc x₀
  have hx₀U : x₀ ∈ U := ⟨x₀, mem_stableSet_self F x₀, mem_unstableSet_self F x₀⟩
  -- `U` is connected, being the union of connected `W^u(z)` meeting connected `W^s(x₀)`.
  have hU_conn : IsConnected U := by
    refine ⟨⟨x₀, hx₀U⟩, ?_⟩
    have hWs_pc : IsPreconnected (stableSet F x₀) := by
      obtain ⟨e_s, -, -⟩ :=
        exists_centered_leafLt_stableSet_homeomorph hlam hε hr₀ hcon_s hcon_u hpos hh hinc x₀
      have hcs : ConnectedSpace ↥(stableSet F x₀) :=
        e_s.surjective.connectedSpace e_s.continuous
      exact isPreconnected_iff_subset_of_disjoint_closed.mpr fun A B hA hB hsub hdisj ↦ by
        rw [← isConnected_iff_connectedSpace] at hcs
        exact isPreconnected_iff_subset_of_disjoint_closed.mp hcs.isPreconnected A B hA hB hsub
          hdisj
    have hU_eq : U = ⋃ z ∈ stableSet F x₀, unstableSet F z := by
      ext y; constructor
      · rintro ⟨z, hzs, hzu⟩
        exact Set.mem_biUnion hzs (mem_unstableSet_comm.mp hzu)
      · intro hy
        obtain ⟨z, hzs, hzu⟩ := Set.mem_iUnion₂.mp hy
        exact ⟨z, hzs, mem_unstableSet_comm.mp hzu⟩
    rw [hU_eq]
    have hWu_pc : ∀ z : E, IsPreconnected (unstableSet F z) := fun z ↦ by
      obtain ⟨e_u⟩ :=
        exists_unstableSet_homeomorph_euclideanSpace hlam hε hr₀ hcon_s hcon_u hpos hh hinc z
      exact (isConnected_iff_connectedSpace.mpr
        (e_u.symm.surjective.connectedSpace e_u.symm.continuous)).isPreconnected
    intro A B hA hB hcov ⟨y₁, hy₁U, hy₁A⟩ ⟨y₂, hy₂U, hy₂B⟩
    obtain ⟨z₁, hz₁s, hz₁u⟩ := Set.mem_iUnion₂.mp hy₁U
    obtain ⟨z₂, hz₂s, hz₂u⟩ := Set.mem_iUnion₂.mp hy₂U
    by_cases hz₁A : z₁ ∈ A
    · by_cases hz₂B : z₂ ∈ B
      · have hws_cov : stableSet F x₀ ⊆ A ∪ B := fun z hz ↦
          hcov (Set.mem_iUnion₂.mpr ⟨z, hz, mem_unstableSet_self F z⟩)
        obtain ⟨w, hws, hwAB⟩ := hWs_pc A B hA hB hws_cov ⟨z₁, hz₁s, hz₁A⟩ ⟨z₂, hz₂s, hz₂B⟩
        exact ⟨w, Set.mem_iUnion₂.mpr ⟨w, hws, mem_unstableSet_self F w⟩, hwAB⟩
      · have hwu_cov : unstableSet F z₂ ⊆ A ∪ B := fun w hw ↦
          hcov (Set.mem_iUnion₂.mpr ⟨z₂, hz₂s, hw⟩)
        have hz₂A : z₂ ∈ A := (hwu_cov (mem_unstableSet_self F z₂)).resolve_right hz₂B
        obtain ⟨w, hwu, hwAB⟩ := hWu_pc z₂ A B hA hB hwu_cov
          ⟨z₂, mem_unstableSet_self F z₂, hz₂A⟩ ⟨y₂, hz₂u, hy₂B⟩
        exact ⟨w, Set.mem_iUnion₂.mpr ⟨z₂, hz₂s, hwu⟩, hwAB⟩
    · have hwu_cov : unstableSet F z₁ ⊆ A ∪ B := fun w hw ↦
        hcov (Set.mem_iUnion₂.mpr ⟨z₁, hz₁s, hw⟩)
      have hz₁B : z₁ ∈ B := (hwu_cov (mem_unstableSet_self F z₁)).resolve_left hz₁A
      obtain ⟨w, hwu, hwAB⟩ := hWu_pc z₁ A B hA hB hwu_cov
        ⟨y₁, hz₁u, hy₁A⟩ ⟨z₁, mem_unstableSet_self F z₁, hz₁B⟩
      exact ⟨w, Set.mem_iUnion₂.mpr ⟨z₁, hz₁s, hwu⟩, hwAB⟩
  -- Since `E` is connected and `U` is open, nonempty, proper, `closure U \ U` is nonempty.
  have hbd_ne : (closure U \ U).Nonempty := by
    by_contra hemp
    have hcl : closure U ⊆ U := fun a ha ↦ by_contra fun ha' ↦ hemp ⟨a, ha, ha'⟩
    have hU_closed : IsClosed U := closure_subset_iff_isClosed.mp hcl
    exact hU_ne_univ (IsClopen.eq_univ ⟨hU_closed, hU_open⟩ ⟨x₀, hx₀U⟩)
  obtain ⟨p, hp_cl, hp_notU⟩ := hbd_ne
  let H : E ≃ₜ E := (F ^ (k : ℤ)).trans g.1
  have hH_apply : ∀ a : E, H a = g • (F ^ (k : ℤ)) a := fun _ ↦ rfl
  obtain ⟨hFs, hFu⟩ := zpow_preserves_stableSet_and_unstableSet F (k : ℤ)
  obtain ⟨hgs, hgu⟩ := deck_preserves_stableSet_and_unstableSet hdeck_iso hsem g
  have hHs : ∀ a b : E, b ∈ stableSet F a ↔ H b ∈ stableSet F (H a) :=
    fun a b ↦ (hFs a b).trans (hgs _ _)
  have hHu : ∀ a b : E, b ∈ unstableSet F a ↔ H b ∈ unstableSet F (H a) :=
    fun a b ↦ (hFu a b).trans (hgu _ _)
  have hH_half : ∀ y : E,
      H '' unstableHalfPos F hpos y = unstableHalfPos F hpos (H y) ∧
      H '' unstableHalfNeg F hpos y = unstableHalfNeg F hpos (H y) := by
    rcases leafPreserving_halfSpaces_dichotomy hlam hε hr₀ hcon_s hcon_u hpos hh hinc
        H hHs hHu with hkeep | hswap
    · exact hkeep
    · exfalso
      let b₀ : E := hpos x₀ (realEquivEuclideanOne 1, 0)
      have hlt : LeafLt F hpos x₀ b₀ := by
        apply leafLt_of_chartCoordS_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          ⟨(0, 0), (hh x₀).2.1⟩ ⟨_, rfl⟩
        have hx0 : chartCoordS (hpos x₀) (hh x₀).1.1 x₀ = 0 := by
          calc chartCoordS (hpos x₀) (hh x₀).1.1 x₀
              = chartCoordS (hpos x₀) (hh x₀).1.1 (hpos x₀ (0, 0)) := congrArg _ (hh x₀).2.1.symm
            _ = 0 := by rw [chartCoordS_apply]; rfl
        rw [hx0, chartCoordS_apply, realEquivEuclideanOne_apply]; exact zero_lt_one
      have hlt' : LeafLt F hpos (H x₀) (H b₀) := (hpres x₀ b₀).mp hlt
      have hneg : H b₀ ∈ unstableHalfNeg F hpos (H x₀) :=
        (hswap x₀).1 ▸ ⟨b₀, hlt.1, rfl⟩
      exact Set.disjoint_left.mp
        (unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc (H x₀)).2.2.2.2.1
        hneg hlt'.1
  have hH_U : H '' U = U := by
    ext y; constructor
    · rintro ⟨w, ⟨z, hzs, hzu⟩, rfl⟩
      exact ⟨H z, hfix ▸ (hHs x₀ z).mp hzs, (hHu w z).mp hzu⟩
    · intro ⟨z, hzs, hzu⟩
      refine ⟨H.symm y, ⟨H.symm z, ?_, ?_⟩, H.apply_symm_apply y⟩
      · exact (hHs x₀ (H.symm z)).mpr (by rw [hH_apply, hfix, H.apply_symm_apply]; exact hzs)
      · exact (hHu (H.symm y) (H.symm z)).mpr (by
          rw [H.apply_symm_apply, H.apply_symm_apply]; exact hzu)
  have hHp_cl : H p ∈ closure U := by
    rw [← hH_U, ← H.image_closure]; exact ⟨p, hp_cl, rfl⟩
  -- `U` is disjoint from `W^u(F, p)`, so connected `U` lies in `V_-(p)` or `V_+(p)`.
  have hU_disj_p : Disjoint U (unstableSet F p) := Set.disjoint_left.mpr fun y ⟨z, hzs, hzu⟩ hyp ↦
    hp_notU ⟨z, hzs, mem_unstableSet_trans hyp hzu⟩
  have hsp := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc p
  have hU_sub : U ⊆ unstableHalfNeg F hpos p ∪ unstableHalfPos F hpos p := by
    rw [hsp.2.2.2.2.2.1]; exact hU_disj_p.subset_compl_right
  have hU_side : U ⊆ unstableHalfNeg F hpos p ∨ U ⊆ unstableHalfPos F hpos p := by
    by_contra hnot
    rw [not_or, Set.not_subset, Set.not_subset] at hnot
    obtain ⟨⟨a, haU, ha_nneg⟩, ⟨b, hbU, hb_npos⟩⟩ := hnot
    have ha_pos : a ∈ unstableHalfPos F hpos p := (hU_sub haU).resolve_left ha_nneg
    have hb_neg : b ∈ unstableHalfNeg F hpos p := (hU_sub hbU).resolve_right hb_npos
    obtain ⟨c, -, hc_neg, hc_pos⟩ := hU_conn.isPreconnected _ _ hsp.1 hsp.2.1 hU_sub
      ⟨b, hbU, hb_neg⟩ ⟨a, haU, ha_pos⟩
    exact Set.disjoint_left.mp hsp.2.2.2.2.1 hc_neg hc_pos
  have hHp_in_Wu : H p ∈ unstableSet F p := by
    rcases leafLt_trichotomy_of_t2 hlam hε hr₀ hcon_s hcon_u hpos hh hinc ht2 p (H p) with
      hu | hlt | hgt
    · exact hu
    · exfalso
      rcases hU_side with hU_neg | hU_pos
      · have hopen_Hp : unstableHalfPos F hpos p ∈ nhds (H p) := hsp.2.1.mem_nhds hlt.1
        obtain ⟨y, hy_pos, hy_U⟩ := mem_closure_iff_nhds.mp hHp_cl _ hopen_Hp
        exact Set.disjoint_left.mp hsp.2.2.2.2.1 (hU_neg hy_U) hy_pos
      · have hU_pos_H : U ⊆ unstableHalfPos F hpos (H p) := by
          rw [← hH_U, ← (hH_half p).1]; exact Set.image_mono hU_pos
        have hsHp := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc (H p)
        have hopen_p : unstableHalfNeg F hpos (H p) ∈ nhds p := hsHp.1.mem_nhds hlt.2
        obtain ⟨y, hy_neg, hy_U⟩ := mem_closure_iff_nhds.mp hp_cl _ hopen_p
        exact Set.disjoint_left.mp hsHp.2.2.2.2.1 hy_neg (hU_pos_H hy_U)
    · exfalso
      rcases hU_side with hU_neg | hU_pos
      · have hU_neg_H : U ⊆ unstableHalfNeg F hpos (H p) := by
          rw [← hH_U, ← (hH_half p).2]; exact Set.image_mono hU_neg
        have hsHp := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc (H p)
        have hopen_p : unstableHalfPos F hpos (H p) ∈ nhds p := hsHp.2.1.mem_nhds hgt.1
        obtain ⟨y, hy_pos, hy_U⟩ := mem_closure_iff_nhds.mp hp_cl _ hopen_p
        exact Set.disjoint_left.mp hsHp.2.2.2.2.1 (hU_neg_H hy_U) hy_pos
      · have hopen_Hp : unstableHalfNeg F hpos p ∈ nhds (H p) := hsp.1.mem_nhds hgt.2
        obtain ⟨y, hy_neg, hy_U⟩ := mem_closure_iff_nhds.mp hHp_cl _ hopen_Hp
        exact Set.disjoint_left.mp hsp.2.2.2.2.1 hy_neg (hU_pos hy_U)
  -- By backward contraction along `W^u(F, p)`, obtain an `H`-fixed point `q_* ∈ W^u(F, p)`.
  obtain ⟨q_star, hq_u, hq_fix⟩ := exists_fixedPt_in_unstableSet_of_map_mem hdeck_iso hsem
    hlam hε hr₀ hcon_s hcon_u hpos hh hinc hk g hHp_in_Wu
  -- `closure U` is `W^u`-saturated, so `q_star ∈ closure U \ U`.
  have hq_notU : q_star ∉ U := fun hqU ↦ Set.disjoint_left.mp hU_disj_p hqU hq_u
  have hq_cl : q_star ∈ closure U := by
    let S : Set ↥(unstableSet F p) := {a | a.1 ∈ closure U}
    have hstep : ∀ a ∈ unstableSet F p, ∀ b ∈ unstableSet F p,
        b ∈ Set.range (hpos a) → (a ∈ closure U ↔ b ∈ closure U) := by
      intro a ha b hb hba
      have hdir : ∀ c₁ c₂ : E, c₁ ∈ Set.range (hpos a) → c₂ ∈ Set.range (hpos a) →
          chartCoordS (hpos a) (hh a).1.1 c₁ = chartCoordS (hpos a) (hh a).1.1 c₂ →
          c₁ ∈ closure U → c₂ ∈ closure U := by
        intro c₁ c₂ hc₁ hc₂ hsc hc₁_cl
        rw [mem_closure_iff_nhds]
        intro V hV
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hV
        let sc : ℝ := chartCoordS (hpos a) (hh a).1.1 c₁
        let uc₂ := chartCoordU (hpos a) (hh a).1.1 c₂
        have hc₂_eq : hpos a (realEquivEuclideanOne sc, uc₂) = c₂ := by
          obtain ⟨⟨s₂, u₂⟩, rfl⟩ := hc₂
          dsimp only [sc, uc₂]
          rw [hsc, chartCoordS_apply, chartCoordU_apply]
          congr 1
          exact Prod.ext (by ext i; fin_cases i; simp [realEquivEuclideanOne_apply]) rfl
        have hcont : Continuous (fun s : ℝ ↦ hpos a (realEquivEuclideanOne s, uc₂)) :=
          (hh a).1.1.continuous.comp
            ((realEquivEuclideanOne.continuous.comp continuous_id).prodMk continuous_const)
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp
          (Metric.isOpen_ball.preimage hcont) sc
          (show hpos a (realEquivEuclideanOne sc, uc₂) ∈ Metric.ball c₂ r from
            hc₂_eq.symm ▸ Metric.mem_ball_self hr_pos)
        have hopen_c₁ : IsOpen {w ∈ Set.range (hpos a) |
            chartCoordS (hpos a) (hh a).1.1 w ∈ Metric.ball sc δ} := by
          rw [isOpen_iff_mem_nhds]; intro w hw
          have h1 : Set.range (hpos a) ∈ nhds w := (hh a).1.1.isOpen_range.mem_nhds hw.1
          have h2 : ContinuousAt (chartCoordS (hpos a) (hh a).1.1) w :=
            (continuousOn_chartCoordS (hh a).1.1).continuousAt h1
          exact Filter.inter_mem h1 (h2.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hw.2))
        obtain ⟨w, hw_nbhd, hw_U⟩ := mem_closure_iff_nhds.mp hc₁_cl _
          (hopen_c₁.mem_nhds ⟨hc₁, Metric.mem_ball_self hδ_pos⟩)
        let w' : E := hpos a (realEquivEuclideanOne (chartCoordS (hpos a) (hh a).1.1 w), uc₂)
        have hw'_V : w' ∈ V := hr_sub (hδ_sub hw_nbhd.2)
        have hw'_u : w' ∈ unstableSet F w :=
          localUnstableSet_subset_unstableSet_of_exp hlam hcon_u w
            ((mem_localUnstableSet_iff_chartCoordS_eq (hh a).1 hw_nbhd.1 ⟨_, rfl⟩).mpr
              (by rw [chartCoordS_apply, realEquivEuclideanOne_apply]))
        obtain ⟨z, hzs, hzu⟩ := hw_U
        exact ⟨w', hw'_V, ⟨z, hzs, mem_unstableSet_trans (mem_unstableSet_comm.mp hw'_u) hzu⟩⟩
      have ha_in : a ∈ Set.range (hpos a) := ⟨(0, 0), (hh a).2.1⟩
      have hba_u : b ∈ unstableSet F a := mem_unstableSet_trans (mem_unstableSet_comm.mp ha) hb
      have hloc : b ∈ localUnstableSet F ε a := by
        have hm : b ∈ unstableSet F a ∩ Set.range (hpos a) := ⟨hba_u, hba⟩
        rw [unstableSet_inter_range_chart_eq_plaque hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          (mem_unstableSet_self F a) ha_in] at hm
        exact hm.1
      have hsc := (mem_localUnstableSet_iff_chartCoordS_eq (hh a).1 ha_in hba).mp hloc
      exact ⟨hdir a b ha_in hba hsc, hdir b a hba ha_in hsc.symm⟩
    have hS_open : IsOpen S := by
      rw [isOpen_iff_mem_nhds]; rintro ⟨a, ha⟩ haS
      exact Filter.mem_of_superset
        (((hh a).1.1.isOpen_range.preimage continuous_subtype_val).mem_nhds
          ⟨(0, 0), (hh a).2.1⟩) fun ⟨b, hb⟩ hba ↦ (hstep a ha b hb hba).mp haS
    have hS_closed : IsClosed S := isClosed_closure.preimage continuous_subtype_val
    have hL_conn : ConnectedSpace ↥(unstableSet F p) := by
      obtain ⟨e_u⟩ :=
        exists_unstableSet_homeomorph_euclideanSpace hlam hε hr₀ hcon_s hcon_u hpos hh hinc p
      exact e_u.symm.surjective.connectedSpace e_u.symm.continuous
    have hS_univ : S = Set.univ :=
      IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨⟨p, mem_unstableSet_self F p⟩, hp_cl⟩
    exact show (⟨q_star, hq_u⟩ : ↥(unstableSet F p)) ∈ S by rw [hS_univ]; trivial
  -- Pick `z ∈ U ∩ localStableSet F ε q_star` and `w ∈ W^s(F, x₀) ∩ W^u(F, z)`.
  obtain ⟨y₀, hy₀_ran, hy₀_U⟩ := mem_closure_iff_nhds.mp hq_cl _
    ((hh q_star).1.1.isOpen_range.mem_nhds ⟨(0, 0), (hh q_star).2.1⟩)
  obtain ⟨⟨s₀, u₀⟩, rfl⟩ := hy₀_ran
  let z : E := hpos q_star (s₀, 0)
  have hz_loc_s : z ∈ localStableSet F ε q_star := by
    have h1 : z ∈ hpos q_star '' (Set.univ ×ˢ {0}) := ⟨(s₀, 0), ⟨Set.mem_univ _, rfl⟩, rfl⟩
    rw [((hh q_star).1.2 0 0).1, (hh q_star).2.1] at h1; exact h1.1
  have hz_u_y₀ : z ∈ unstableSet F (hpos q_star (s₀, u₀)) :=
    localUnstableSet_subset_unstableSet_of_exp hlam hcon_u _ (by
      have h1 : z ∈ hpos q_star '' ({s₀} ×ˢ Set.univ) := ⟨(s₀, 0), ⟨rfl, Set.mem_univ _⟩, rfl⟩
      rw [((hh q_star).1.2 s₀ u₀).2] at h1; exact h1.1)
  obtain ⟨w, hws, hwu⟩ := hy₀_U
  have hzw_u : z ∈ unstableSet F w := mem_unstableSet_trans (mem_unstableSet_comm.mp hwu) hz_u_y₀
  -- Every positive iterate `H ^ m` has the form `d_m • F ^ (m * k)` for some deck isometry `d_m`.
  have hH_pos_iter : ∀ m : ℕ, ∃ d : deck P,
      ∀ a : E, (H ^ (m : ℤ)) a = d • (F ^ ((m * k : ℕ) : ℤ)) a := fun m ↦ by
    induction m with
    | zero => exact ⟨1, fun a ↦ by simp⟩
    | succ m ih =>
      obtain ⟨d, hd⟩ := ih
      obtain ⟨d', -, hd'⟩ := exists_deck_conj_zpow hsem (k : ℤ) d
      refine ⟨g * d', fun a ↦ ?_⟩
      rw [show ((m + 1 : ℕ) : ℤ) = 1 + (m : ℤ) by omega, zpow_add, zpow_one,
        Homeomorph.mul_apply, hH_apply, hd a, hd', ← Homeomorph.mul_apply, ← zpow_add, mul_smul]
      congr 4; push_cast; ring
  have hH_fix_iter : ∀ a : E, H a = a → ∀ m : ℕ, (H ^ (m : ℤ)) a = a := fun a ha m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show ((m + 1 : ℕ) : ℤ) = 1 + (m : ℤ) by omega, zpow_add, zpow_one,
        Homeomorph.mul_apply, ih, ha]
  have hH_z_tend : Tendsto (fun m : ℕ ↦ (H ^ (m : ℤ)) z) atTop (nhds q_star) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    have hmul : Tendsto (fun m : ℕ ↦ lam ^ m * dist q_star z) atTop (nhds (0 * dist q_star z)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hlam.1.le hlam.2).mul_const _
    rw [zero_mul] at hmul
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hmul δ hδ)
    refine ⟨N, fun m hm ↦ ?_⟩
    obtain ⟨d, hd⟩ := hH_pos_iter m
    have hfix_q : (H ^ (m : ℤ)) q_star = q_star := hH_fix_iter q_star hq_fix m
    rw [← hfix_q, hd z, hd q_star, (hdeck_iso d).dist_eq, dist_comm]
    have hle1 : dist ((F ^ ((m * k : ℕ) : ℤ)) q_star) ((F ^ ((m * k : ℕ) : ℤ)) z) ≤
        lam ^ (m * k) * dist q_star z := hcon_s q_star z hz_loc_s (m * k)
    have hle2 : lam ^ (m * k) ≤ lam ^ m :=
      pow_le_pow_of_le_one hlam.1.le hlam.2.le (Nat.le_mul_of_pos_right m hk)
    have hle3 : lam ^ m * dist q_star z < δ := by
      have h := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hlam.1.le m) dist_nonneg)]
        at h
      exact h
    exact lt_of_le_of_lt (hle1.trans (mul_le_mul_of_nonneg_right hle2 dist_nonneg)) hle3
  have hH_w_tend : Tendsto (fun m : ℕ ↦ (H ^ (m : ℤ)) w) atTop (nhds x₀) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hws δ hδ
    refine ⟨N, fun m hm ↦ ?_⟩
    obtain ⟨d, hd⟩ := hH_pos_iter m
    have hfix_x : (H ^ (m : ℤ)) x₀ = x₀ := hH_fix_iter x₀ hfix m
    rw [← hfix_x, hd w, hd x₀, (hdeck_iso d).dist_eq]
    have hmk : N ≤ m * k := hm.trans (Nat.le_mul_of_pos_right m hk)
    rw [dist_comm]
    simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN (m * k) hmk
  have hH_iter_u : ∀ m : ℕ, (H ^ (m : ℤ)) z ∈ unstableSet F ((H ^ (m : ℤ)) w) := fun m ↦ by
    induction m with
    | zero => simpa using hzw_u
    | succ m ih =>
      rw [show ((m + 1 : ℕ) : ℤ) = 1 + (m : ℤ) by omega, zpow_add, zpow_one,
        Homeomorph.mul_apply, Homeomorph.mul_apply]
      exact (hHu _ _).mp ih
  have hq_u_x₀ : q_star ∈ unstableSet F x₀ := ht2 x₀ q_star
    (fun m ↦ (H ^ (m : ℤ)) w) (fun m ↦ (H ^ (m : ℤ)) z) hH_w_tend hH_z_tend hH_iter_u
  exact hq_notU ⟨x₀, mem_stableSet_self F x₀, mem_unstableSet_comm.mp hq_u_x₀⟩

end PeriodicSaturationOfHausdorff

/-! ### 2. Hölder real embedding and equivariant semiconjugacy for free line actions -/

section HolderSemiconjugacy

/-- Given a nontrivial group `G` acting freely by homeomorphisms `φ : G →* (ℝ ≃ₜ ℝ)`, either the
Hölder real embedding `τ : G → ℝ` is discrete (`∃ δ > 0, ∀ g ≠ 1, δ ≤ |τ g|`), or `Set.range τ` is
dense in `ℝ` and `ψ t := sInf {τ g | t ≤ φ g 0}` is a continuous monotone `φ`-equivariant
semiconjugacy scaled by any strictly increasing homeomorphism `H_Q` fixing `0` that normalizes
`φ(G)`. -/
theorem exists_holder_semiconjugacy_or_discrete {G : Type*} [Group G] [Nontrivial G]
    (φ : G →* (ℝ ≃ₜ ℝ)) (hfree : ∀ g : G, g ≠ 1 → ∀ t : ℝ, φ g t ≠ t) :
    ∃ (τ : G → ℝ),
      τ 1 = 0 ∧
      (∀ g h : G, τ (g * h) = τ g + τ h) ∧
      (∀ g h : G, φ g 0 < φ h 0 ↔ τ g < τ h) ∧
      (∀ g h : G, ∀ x y : ℝ, φ g x < φ h x → φ g y < φ h y) ∧
      (∀ g : G, StrictMono (φ g)) ∧
      ((∃ δ : ℝ, 0 < δ ∧ ∀ g : G, g ≠ 1 → δ ≤ |τ g|) ∨
        (Dense (Set.range τ) ∧
          ∃ ψ : ℝ → ℝ,
            Continuous ψ ∧
            Monotone ψ ∧
            (∀ g : G, ∀ t : ℝ, ψ (φ g t) = ψ t + τ g) ∧
            (∀ (H_Q : ℝ ≃ₜ ℝ) (α : G ≃* G),
              StrictMono H_Q → H_Q 0 = 0 →
              (∀ g : G, ∀ t : ℝ, H_Q (φ g t) = φ (α g) (H_Q t)) →
              ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, ψ (H_Q t) = c * ψ t))) := by
  have hmono : ∀ g : G, StrictMono (φ g) := fun g ↦ by
    by_cases hg : g = 1
    · subst hg; intro a b hab; simpa using hab
    · exact strictMono_of_no_fixedPt_real (φ g) (hfree g hg)
  have heval_lt : ∀ g h : G, ∀ x y : ℝ, φ g x < φ h x → φ g y < φ h y := by
    intro g h x y hxy
    by_contra hge; push Not at hge
    have hgh : g ≠ h := fun heq ↦ (heq ▸ hxy).false
    have hne : h⁻¹ * g ≠ 1 := fun h1 ↦ hgh (inv_mul_eq_one.mp h1).symm
    let d : ℝ → ℝ := fun t ↦ φ (h⁻¹ * g) t - t
    have hd : Continuous d := (φ (h⁻¹ * g)).continuous.sub continuous_id
    have hdx : d x < 0 := by
      dsimp only [d]; rw [map_mul, Homeomorph.mul_apply, map_inv]
      have h1 : φ h ((φ h).symm (φ g x)) < φ h x := by rwa [Homeomorph.apply_symm_apply]
      have hlt : (φ h)⁻¹ (φ g x) < x := (hmono h).lt_iff_lt.mp h1
      linarith
    have hdy : 0 ≤ d y := by
      dsimp only [d]; rw [map_mul, Homeomorph.mul_apply, map_inv]
      have h1 : φ h y ≤ φ h ((φ h).symm (φ g y)) := by rwa [Homeomorph.apply_symm_apply]
      have hle' : y ≤ (φ h)⁻¹ (φ g y) := (hmono h).le_iff_le.mp h1
      linarith
    rcases le_total x y with hle | hle
    · obtain ⟨t, -, ht⟩ := intermediate_value_Icc hle hd.continuousOn ⟨hdx.le, hdy⟩
      exact hfree (h⁻¹ * g) hne t (sub_eq_zero.mp ht)
    · obtain ⟨t, -, ht⟩ := intermediate_value_Icc' hle hd.continuousOn ⟨hdx.le, hdy⟩
      exact hfree (h⁻¹ * g) hne t (sub_eq_zero.mp ht)
  have heval_inj : Function.Injective (fun g : G ↦ φ g 0) := by
    intro g h hgh; by_contra hne
    have h1 : h⁻¹ * g ≠ 1 := fun h0 ↦ hne (inv_mul_eq_one.mp h0).symm
    refine hfree (h⁻¹ * g) h1 0 ?_
    rw [map_mul, Homeomorph.mul_apply, map_inv]
    change (φ h).symm (φ g 0) = 0
    rw [show φ g 0 = φ h 0 from hgh]; exact (φ h).symm_apply_apply 0
  let loG : LinearOrder G := LinearOrder.lift' (fun g : G ↦ φ g 0) heval_inj
  let : LinearOrder G := loG
  have hml : MulLeftMono G := ⟨fun a b c hbc ↦ by
    change φ (a * b) 0 ≤ φ (a * c) 0
    rw [map_mul, map_mul, Homeomorph.mul_apply, Homeomorph.mul_apply]
    exact (hmono a).monotone hbc⟩
  have hmr : MulRightMono G := ⟨fun a b c hbc ↦ by
    change φ (b * a) 0 ≤ φ (c * a) 0
    rw [map_mul, map_mul, Homeomorph.mul_apply, Homeomorph.mul_apply]
    rcases lt_or_eq_of_le (show φ b 0 ≤ φ c 0 from hbc) with hlt | heq
    · exact (heval_lt b c 0 (φ a 0) hlt).le
    · rw [heval_inj heq]⟩
  have harch : IsArchimedeanGroup G := isArchimedeanGroup_iff.mpr fun g h hh ↦ by
    by_contra hnot; push Not at hnot
    have hbdd : BddAbove (Set.range fun n : ℕ ↦ φ (h ^ n) 0) :=
      ⟨φ g 0, by rintro _ ⟨n, rfl⟩; exact (hnot n).le⟩
    have h1 : (0 : ℝ) < φ h 0 := by
      have hh' : φ 1 0 < φ h 0 := hh; rwa [map_one, Homeomorph.one_apply] at hh'
    have hinc_pow : StrictMono (fun n : ℕ ↦ φ (h ^ n) 0) := strictMono_nat_of_lt_succ fun n ↦ by
      have hlt : φ (h ^ n * 1) 0 < φ (h ^ n * h) 0 := by
        rw [map_mul, map_mul, Homeomorph.mul_apply, Homeomorph.mul_apply, map_one,
          Homeomorph.one_apply]
        exact hmono (h ^ n) h1
      simpa only [mul_one, pow_succ] using hlt
    let s : ℝ := ⨆ n : ℕ, φ (h ^ n) 0
    have htend : Tendsto (fun n : ℕ ↦ φ (h ^ n) 0) atTop (nhds s) :=
      tendsto_atTop_ciSup hinc_pow.monotone hbdd
    have htend_shift : Tendsto (fun n : ℕ ↦ φ (h ^ (n + 1)) 0) atTop (nhds s) :=
      htend.comp (tendsto_add_atTop_nat 1)
    have htend_h : Tendsto (fun n : ℕ ↦ φ (h ^ (n + 1)) 0) atTop (nhds (φ h s)) := by
      have heq : (fun n : ℕ ↦ φ (h ^ (n + 1)) 0) = fun n : ℕ ↦ φ h (φ (h ^ n) 0) := by
        ext n; rw [pow_succ', map_mul, Homeomorph.mul_apply]
      rw [heq]; exact (φ h).continuous.continuousAt.tendsto.comp htend
    exact hfree h (ne_of_gt hh) s (tendsto_nhds_unique htend_h htend_shift)
  obtain ⟨τm, hτm_inj⟩ := IsArchimedeanGroup.exists_orderMonoidHom_real_injective G
  let τ : G → ℝ := fun g ↦ Multiplicative.toAdd (τm g)
  have hτ_one : τ 1 = 0 := by dsimp only [τ]; rw [map_one]; rfl
  have hτ_mul : ∀ g h : G, τ (g * h) = τ g + τ h := fun g h ↦ by
    dsimp only [τ]; rw [map_mul]; rfl
  have hτ_inv : ∀ g : G, τ g⁻¹ = -τ g := fun g ↦ by
    have h1 := hτ_mul g g⁻¹; rw [mul_inv_cancel, hτ_one] at h1; linarith
  have hτ_zpow : ∀ (g : G) (m : ℤ), τ (g ^ m) = (m : ℝ) * τ g := fun g m ↦ by
    have hnat : ∀ n : ℕ, τ (g ^ n) = (n : ℝ) * τ g := fun n ↦ by
      induction n with
      | zero => simp [hτ_one]
      | succ n ih => rw [pow_succ, hτ_mul, ih]; push_cast; ring
    cases m with
    | ofNat n => simpa using hnat n
    | negSucc n =>
      rw [zpow_negSucc, hτ_inv, hnat (n + 1)]; push_cast; ring
  have hτ_sm : StrictMono τ := fun a b hab ↦ by
    have h1 : τm a < τm b := (τm.strictMono_iff_injective.mpr hτm_inj) hab
    exact h1
  have hτ_lt : ∀ g h : G, φ g 0 < φ h 0 ↔ τ g < τ h := fun g h ↦ hτ_sm.lt_iff_lt.symm
  -- Find a strictly positive element `g₀ > 1` using `[Nontrivial G]`.
  obtain ⟨g₁, hg₁⟩ := exists_ne (1 : G)
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : G, (1 : G) < g₀ := by
    rcases lt_or_gt_of_ne hg₁ with hlt | hgt
    · exact ⟨g₁⁻¹, one_lt_inv'.mpr hlt⟩
    · exact ⟨g₁, hgt⟩
  have hτg₀_pos : 0 < τ g₀ := by rw [← hτ_one]; exact hτ_sm hg₀
  have hφ_unbdd_top : ∀ t : ℝ, ∃ g : G, t ≤ φ g 0 := fun t ↦ by
    by_contra hnot; push Not at hnot
    have hbdd : BddAbove (Set.range fun n : ℕ ↦ φ (g₀ ^ n) 0) :=
      ⟨t, by rintro _ ⟨n, rfl⟩; exact (hnot (g₀ ^ n)).le⟩
    have h1 : (0 : ℝ) < φ g₀ 0 := by
      have : φ 1 0 < φ g₀ 0 := hg₀; rwa [map_one, Homeomorph.one_apply] at this
    have hinc_pow : StrictMono (fun n : ℕ ↦ φ (g₀ ^ n) 0) := strictMono_nat_of_lt_succ fun n ↦ by
      have hlt : φ (g₀ ^ n * 1) 0 < φ (g₀ ^ n * g₀) 0 := by
        rw [map_mul, map_mul, Homeomorph.mul_apply, Homeomorph.mul_apply, map_one,
          Homeomorph.one_apply]
        exact hmono (g₀ ^ n) h1
      simpa only [mul_one, pow_succ] using hlt
    let s : ℝ := ⨆ n : ℕ, φ (g₀ ^ n) 0
    have htend : Tendsto (fun n : ℕ ↦ φ (g₀ ^ n) 0) atTop (nhds s) :=
      tendsto_atTop_ciSup hinc_pow.monotone hbdd
    have htend_shift : Tendsto (fun n : ℕ ↦ φ (g₀ ^ (n + 1)) 0) atTop (nhds s) :=
      htend.comp (tendsto_add_atTop_nat 1)
    have htend_h : Tendsto (fun n : ℕ ↦ φ (g₀ ^ (n + 1)) 0) atTop (nhds (φ g₀ s)) := by
      have heq : (fun n : ℕ ↦ φ (g₀ ^ (n + 1)) 0) = fun n : ℕ ↦ φ g₀ (φ (g₀ ^ n) 0) := by
        ext n; rw [pow_succ', map_mul, Homeomorph.mul_apply]
      rw [heq]; exact (φ g₀).continuous.continuousAt.tendsto.comp htend
    exact hfree g₀ hg₀.ne' s (tendsto_nhds_unique htend_h htend_shift)
  have hφ_unbdd_bot : ∀ t : ℝ, ∃ g : G, φ g 0 ≤ t := fun t ↦ by
    by_contra hnot; push Not at hnot
    have hbdd : BddBelow (Set.range fun n : ℕ ↦ φ (g₀⁻¹ ^ n) 0) :=
      ⟨t, by rintro _ ⟨n, rfl⟩; exact (hnot (g₀⁻¹ ^ n)).le⟩
    have h1 : φ g₀⁻¹ 0 < (0 : ℝ) := by
      have : φ g₀⁻¹ 0 < φ 1 0 := inv_lt_one'.mpr hg₀
      rwa [map_one, Homeomorph.one_apply] at this
    have hdec_pow : StrictAnti (fun n : ℕ ↦ φ (g₀⁻¹ ^ n) 0) :=
      strictAnti_nat_of_succ_lt fun n ↦ by
        have hlt : φ (g₀⁻¹ ^ n * g₀⁻¹) 0 < φ (g₀⁻¹ ^ n * 1) 0 := by
          rw [map_mul, map_mul, Homeomorph.mul_apply, Homeomorph.mul_apply, map_one,
            Homeomorph.one_apply]
          exact hmono (g₀⁻¹ ^ n) h1
        simpa only [mul_one, pow_succ] using hlt
    let s : ℝ := ⨅ n : ℕ, φ (g₀⁻¹ ^ n) 0
    have htend : Tendsto (fun n : ℕ ↦ φ (g₀⁻¹ ^ n) 0) atTop (nhds s) :=
      tendsto_atTop_ciInf hdec_pow.antitone hbdd
    have htend_shift : Tendsto (fun n : ℕ ↦ φ (g₀⁻¹ ^ (n + 1)) 0) atTop (nhds s) :=
      htend.comp (tendsto_add_atTop_nat 1)
    have htend_h : Tendsto (fun n : ℕ ↦ φ (g₀⁻¹ ^ (n + 1)) 0) atTop (nhds (φ g₀⁻¹ s)) := by
      have heq : (fun n : ℕ ↦ φ (g₀⁻¹ ^ (n + 1)) 0) = fun n : ℕ ↦ φ g₀⁻¹ (φ (g₀⁻¹ ^ n) 0) := by
        ext n; rw [pow_succ', map_mul, Homeomorph.mul_apply]
      rw [heq]; exact (φ g₀⁻¹).continuous.continuousAt.tendsto.comp htend
    exact hfree g₀⁻¹ (inv_ne_one.mpr hg₀.ne') s (tendsto_nhds_unique htend_h htend_shift)
  refine ⟨τ, hτ_one, hτ_mul, hτ_lt, heval_lt, hmono, ?_⟩
  by_cases hdisc : ∃ δ : ℝ, 0 < δ ∧ ∀ g : G, g ≠ 1 → δ ≤ |τ g|
  · exact Or.inl hdisc
  · right
    push Not at hdisc
    -- `Set.range τ` is dense in `ℝ`.
    have hdense : Dense (Set.range τ) := by
      rw [Metric.dense_iff]
      intro x r hr
      obtain ⟨g, hg_ne, hg_lt⟩ := hdisc r hr
      have hτg_ne : τ g ≠ 0 := fun h0 ↦ hg_ne (hτ_sm.injective (h0.trans hτ_one.symm))
      obtain ⟨h, hh_pos, hh_lt⟩ : ∃ h : G, 0 < τ h ∧ τ h < r := by
        rcases lt_or_gt_of_ne hτg_ne with hlt | hgt
        · refine ⟨g⁻¹, by rw [hτ_inv]; linarith, ?_⟩
          rw [hτ_inv]; rw [abs_of_neg hlt] at hg_lt; exact hg_lt
        · exact ⟨g, hgt, by rwa [abs_of_pos hgt] at hg_lt⟩
      let m : ℤ := ⌊x / τ h⌋
      refine ⟨τ (h ^ m), ?_, ⟨h ^ m, rfl⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, hτ_zpow]
      have h1 : (m : ℝ) ≤ x / τ h := Int.floor_le (x / τ h)
      have h2 : x / τ h < (m : ℝ) + 1 := Int.lt_floor_add_one (x / τ h)
      have hm1 : (m : ℝ) * τ h ≤ x := (le_div_iff₀ hh_pos).mp h1
      have hm2 : x < ((m : ℝ) + 1) * τ h := (div_lt_iff₀ hh_pos).mp h2
      rw [abs_of_nonpos (sub_nonpos.mpr hm1)]
      linarith
    -- Define `ψ t := sInf {τ g | t ≤ φ g 0}`.
    let S : ℝ → Set ℝ := fun t ↦ {r : ℝ | ∃ g : G, t ≤ φ g 0 ∧ τ g = r}
    have hS_ne : ∀ t : ℝ, (S t).Nonempty := fun t ↦ by
      obtain ⟨g, hg⟩ := hφ_unbdd_top t; exact ⟨τ g, g, hg, rfl⟩
    have hS_bdd : ∀ t : ℝ, BddBelow (S t) := fun t ↦ by
      obtain ⟨g_lo, hg_lo⟩ := hφ_unbdd_bot t
      refine ⟨τ g_lo, ?_⟩
      rintro _ ⟨g, hg, rfl⟩
      exact hτ_sm.monotone (show φ g_lo 0 ≤ φ g 0 from hg_lo.trans hg)
    let ψ : ℝ → ℝ := fun t ↦ sInf (S t)
    have hψ_mono : Monotone ψ := fun t₁ t₂ hle ↦
      csInf_le_csInf (hS_bdd t₁) (hS_ne t₂) fun r ⟨g, hg, hr⟩ ↦ ⟨g, hle.trans hg, hr⟩
    have hψ_eqv : ∀ g : G, ∀ t : ℝ, ψ (φ g t) = ψ t + τ g := fun g t ↦ by
      have hS_eq : S (φ g t) = (fun r : ℝ ↦ r + τ g) '' S t := by
        ext r; constructor
        · rintro ⟨h, hh, rfl⟩
          refine ⟨τ (g⁻¹ * h), ⟨g⁻¹ * h, ?_, rfl⟩, ?_⟩
          · rw [map_mul, Homeomorph.mul_apply, map_inv]
            exact (hmono g).le_iff_le.mp (by simpa [Homeomorph.apply_symm_apply] using hh)
          · rw [hτ_mul, hτ_inv]; ring
        · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
          refine ⟨g * h, ?_, by rw [hτ_mul, add_comm]⟩
          rw [map_mul, Homeomorph.mul_apply]
          exact (hmono g).monotone hh
      dsimp only [ψ]
      rw [hS_eq]
      have hne_im : ((fun r : ℝ ↦ r + τ g) '' S t).Nonempty := (hS_ne t).image _
      have hbdd_im : BddBelow ((fun r : ℝ ↦ r + τ g) '' S t) := by
        obtain ⟨b, hb⟩ := hS_bdd t
        exact ⟨b + τ g, by rintro _ ⟨r, hr, rfl⟩; linarith [hb hr]⟩
      apply le_antisymm
      · have hle : sInf ((fun r : ℝ ↦ r + τ g) '' S t) - τ g ≤ sInf (S t) :=
          le_csInf (hS_ne t) fun r hr ↦ sub_le_iff_le_add.mpr (csInf_le hbdd_im ⟨r, hr, rfl⟩)
        linarith
      · refine le_csInf hne_im ?_
        rintro _ ⟨r, hr, rfl⟩
        linarith [csInf_le (hS_bdd t) hr]
    have hψ_at_orbit : ∀ g : G, ψ (φ g 0) = τ g := fun g ↦ by
      have h0 : ψ 0 = 0 := by
        apply le_antisymm
        · exact csInf_le (hS_bdd 0) ⟨1, by simp, hτ_one⟩
        · refine le_csInf (hS_ne 0) ?_
          rintro _ ⟨h, hh, rfl⟩
          rw [← hτ_one]
          exact hτ_sm.monotone (show φ 1 0 ≤ φ h 0 by simpa using hh)
      rw [hψ_eqv g 0, h0, zero_add]
    -- Continuity of `ψ` from monotonicity + density of `Set.range τ`.
    have hψ_cont : Continuous ψ := by
      rw [Metric.continuous_iff]
      intro t ε' hε'
      have hopen_lo : (Set.Ioo (ψ t - ε') (ψ t)).Nonempty :=
        ⟨ψ t - ε' / 2, by linarith, by linarith⟩
      have hopen_hi : (Set.Ioo (ψ t) (ψ t + ε')).Nonempty :=
        ⟨ψ t + ε' / 2, by linarith, by linarith⟩
      obtain ⟨_, ⟨hlo1, hlo2⟩, g_lo, rfl⟩ :=
        hdense.inter_open_nonempty _ isOpen_Ioo hopen_lo
      obtain ⟨_, ⟨hhi1, hhi2⟩, g_hi, rfl⟩ :=
        hdense.inter_open_nonempty _ isOpen_Ioo hopen_hi
      have ht_gt : φ g_lo 0 < t := by
        by_contra hle; push Not at hle
        have : ψ t ≤ τ g_lo := hψ_at_orbit g_lo ▸ hψ_mono hle
        linarith
      have ht_lt : t < φ g_hi 0 := by
        by_contra hle; push Not at hle
        have : τ g_hi ≤ ψ t := hψ_at_orbit g_hi ▸ hψ_mono hle
        linarith
      let δ' : ℝ := min (t - φ g_lo 0) (φ g_hi 0 - t)
      have hδ'_pos : 0 < δ' := lt_min (by linarith) (by linarith)
      refine ⟨δ', hδ'_pos, fun x hx ↦ ?_⟩
      rw [Real.dist_eq] at hx ⊢
      have hx_lo : φ g_lo 0 ≤ x := by
        have := (abs_lt.mp hx).1; have := min_le_left (t - φ g_lo 0) (φ g_hi 0 - t); linarith
      have hx_hi : x ≤ φ g_hi 0 := by
        have := (abs_lt.mp hx).2; have := min_le_right (t - φ g_lo 0) (φ g_hi 0 - t); linarith
      have hψ_lo : τ g_lo ≤ ψ x := hψ_at_orbit g_lo ▸ hψ_mono hx_lo
      have hψ_hi : ψ x ≤ τ g_hi := hψ_at_orbit g_hi ▸ hψ_mono hx_hi
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    -- Scaling by any strictly increasing `H_Q` fixing `0` normalizing `φ(G)`.
    have hψ_scale : ∀ (H_Q : ℝ ≃ₜ ℝ) (α : G ≃* G),
        StrictMono H_Q → H_Q 0 = 0 →
        (∀ g : G, ∀ t : ℝ, H_Q (φ g t) = φ (α g) (H_Q t)) →
        ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, ψ (H_Q t) = c * ψ t := by
      intro H_Q α hHQ_sm hHQ0 hHQ_conj
      have hα_sm : StrictMono α := fun a b hab ↦ by
        change φ (α a) 0 < φ (α b) 0
        rw [← hHQ0, ← hHQ_conj a 0, ← hHQ_conj b 0]
        exact hHQ_sm hab
      have hτ_αg₀_pos : 0 < τ (α g₀) := by
        rw [← hτ_one, ← map_one α]; exact hτ_sm (hα_sm hg₀)
      let c : ℝ := τ (α g₀) / τ g₀
      have hc_pos : 0 < c := div_pos hτ_αg₀_pos hτg₀_pos
      have hτ_α : ∀ g : G, τ (α g) = c * τ g := fun g ↦ by
        have hrat : ∀ (p : ℤ) (q : ℕ), 0 < q →
            ((p : ℝ) / (q : ℝ) < τ g / τ g₀ ↔ (p : ℝ) / (q : ℝ) < τ (α g) / τ (α g₀)) := by
          intro p q hq
          have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
          have h1 : (p : ℝ) / (q : ℝ) < τ g / τ g₀ ↔ τ (g₀ ^ p) < τ (g ^ (q : ℤ)) := by
            rw [hτ_zpow, hτ_zpow, Int.cast_natCast, div_lt_div_iff₀ hq_pos hτg₀_pos,
              mul_comm (τ g) (q : ℝ)]
          have h2 : (p : ℝ) / (q : ℝ) < τ (α g) / τ (α g₀) ↔
              τ (α g₀ ^ p) < τ (α g ^ (q : ℤ)) := by
            rw [hτ_zpow, hτ_zpow, Int.cast_natCast, div_lt_div_iff₀ hq_pos hτ_αg₀_pos,
              mul_comm (τ (α g)) (q : ℝ)]
          rw [h1, h2, hτ_sm.lt_iff_lt, hτ_sm.lt_iff_lt, ← map_zpow, ← map_zpow, hα_sm.lt_iff_lt]
        have heq_div : τ g / τ g₀ = τ (α g) / τ (α g₀) := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
            have hiff := hrat r.num r.den r.pos
            rw [← Rat.cast_def] at hiff
            exact (hiff.mpr hr2).not_ge hr1.le
          · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hgt
            have hiff := hrat r.num r.den r.pos
            rw [← Rat.cast_def] at hiff
            exact (hiff.mp hr2).not_ge hr1.le
        dsimp only [c]
        calc τ (α g) = (τ (α g) / τ (α g₀)) * τ (α g₀) :=
              (div_mul_cancel₀ _ hτ_αg₀_pos.ne').symm
          _ = (τ g / τ g₀) * τ (α g₀) := by rw [heq_div]
          _ = (τ (α g₀) / τ g₀) * τ g := by ring
      refine ⟨c, hc_pos, fun t ↦ ?_⟩
      have hS_HQ : S (H_Q t) = (fun r : ℝ ↦ c * r) '' S t := by
        ext r; constructor
        · rintro ⟨h, hh, rfl⟩
          refine ⟨τ (α.symm h), ⟨α.symm h, ?_, rfl⟩, ?_⟩
          · have h1 : H_Q t ≤ H_Q (φ (α.symm h) 0) := by
              rw [hHQ_conj, α.apply_symm_apply, hHQ0]; exact hh
            exact hHQ_sm.le_iff_le.mp h1
          · dsimp only; rw [← hτ_α (α.symm h), α.apply_symm_apply]
        · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
          refine ⟨α g, ?_, hτ_α g⟩
          rw [← hHQ0, ← hHQ_conj g 0]
          exact hHQ_sm.monotone hg
      dsimp only [ψ]
      rw [hS_HQ]
      have hne_im : ((fun r : ℝ ↦ c * r) '' S t).Nonempty := (hS_ne t).image _
      have hbdd_im : BddBelow ((fun r : ℝ ↦ c * r) '' S t) := by
        obtain ⟨b, hb⟩ := hS_bdd t
        exact ⟨c * b, by rintro _ ⟨r, hr, rfl⟩; exact mul_le_mul_of_nonneg_left (hb hr) hc_pos.le⟩
      apply le_antisymm
      · have hle : sInf ((fun r : ℝ ↦ c * r) '' S t) / c ≤ sInf (S t) :=
          le_csInf (hS_ne t) fun r hr ↦
            (div_le_iff₀ hc_pos).mpr (by rw [mul_comm]; exact csInf_le hbdd_im ⟨r, hr, rfl⟩)
        exact ((div_le_iff₀ hc_pos).mp hle).trans_eq (mul_comm _ _)
      · refine le_csInf hne_im ?_
        rintro _ ⟨r, hr, rfl⟩
        exact mul_le_mul_of_nonneg_left (csInf_le (hS_bdd t) hr) hc_pos.le
    exact ⟨hdense, ψ, hψ_cont, hψ_mono, hψ_eqv, hψ_scale⟩

end HolderSemiconjugacy

end Dynamics
