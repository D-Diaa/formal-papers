module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.CoverDynamics
public import PaperLib.Dynamics.TopologicalAnosovRigidity.CoverMetric
public import PaperLib.Dynamics.TopologicalAnosovRigidity.DeckRank
public import PaperLib.Dynamics.TopologicalAnosovRigidity.GlobalProduct.Covers
public import PaperLib.Dynamics.TopologicalAnosovRigidity.LeafQuotient
public import PaperLib.Dynamics.TopologicalAnosovRigidity.Rigidity.Descent

import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Topology.Covering.Clopen

/-!
# Global Product Assembly from Leaf Intersection

Assembles `Dynamics.HasGlobalProductSplit 1 u ftilde` and
`Dynamics.AdmitsCodimensionOneGlobalProductCover n f` from global leaf intersection
`∀ x y : E, (stableSet ftilde x ∩ unstableSet ftilde y).Nonempty` on the universal cover, using
open plaque saturations for continuity of the global bracket, `DeckRank` for Hölder's theorem and
homological rank equality, and `f.symm` duality for index `n - 1`.
-/

@[expose] public section

universe u

namespace Dynamics

open Filter Function Metric Set Topology

/-! ### 1. Open plaque saturations and continuity of the global bracket -/

section GlobalBracketContinuity

variable {E : Type*} [MetricSpace E] [SimplyConnectedSpace E] {v : ℕ} {f : E ≃ₜ E}
  {lam ε r₀ : ℝ}
  (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
  (hcon_s : ∀ a b : E, b ∈ localStableSet f ε a →
    ∀ k : ℕ, dist ((f ^ (k : ℤ)) a) ((f ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
  (hcon_u : ∀ a b : E, b ∈ localUnstableSet f ε a →
    ∀ k : ℕ, dist ((f ^ (-(k : ℤ))) a) ((f ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
  (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin v) → E)
  (hh : ∀ a : E, IsLocalProductChart 1 v f ε (hpos a) ∧ hpos a (0, 0) = a ∧
    Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
  (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 v f ε (hpos a))
    (hb : IsLocalProductChart 1 v f ε (hpos b)),
    ∀ (y : EuclideanSpace ℝ (Fin v)) {t₁ t₂ : ℝ}, t₁ < t₂ →
      (∀ t ∈ Set.Icc t₁ t₂,
        hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
      chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y)))

include hlam hε hr₀ hcon_s hcon_u hh hinc

/-- The `W^u`-saturation of an open `W^s`-plaque `hpos z₀ '' (B(0, δs) × {0})` is open in `E`. -/
theorem isOpen_unstableSaturation_plaque (z₀ : E) (δs : ℝ) :
    IsOpen {y : E | (hpos z₀ '' (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) δs ×ˢ {(0 : _)}) ∩
      unstableSet f y).Nonempty} := by
  let I : Set E := hpos z₀ '' (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) δs ×ˢ {(0 : _)})
  let V : Set E := {y : E | (I ∩ unstableSet f y).Nonempty}
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨w, hwI, hwu⟩
  let L : Set E := unstableSet f w
  have hstep : ∀ a ∈ L, ∀ b ∈ L,
      b ∈ Set.range (hpos a) → (V ∈ nhds a ↔ V ∈ nhds b) := by
    intro a ha b hb hba
    have hsat : ∀ w₁ w₂ : E, w₁ ∈ Set.range (hpos a) → w₂ ∈ Set.range (hpos a) →
        chartCoordS (hpos a) (hh a).1.1 w₁ = chartCoordS (hpos a) (hh a).1.1 w₂ →
        (w₁ ∈ V ↔ w₂ ∈ V) := fun w₁ w₂ hw₁ hw₂ hs ↦ by
      have hu : w₂ ∈ unstableSet f w₁ :=
        localUnstableSet_subset_unstableSet_of_exp hlam hcon_u w₁
          ((mem_localUnstableSet_iff_chartCoordS_eq (hh a).1 hw₁ hw₂).mpr hs)
      constructor <;> rintro ⟨p, hpI, hpu⟩
      · exact ⟨p, hpI, mem_unstableSet_trans (mem_unstableSet_comm.mp hu) hpu⟩
      · exact ⟨p, hpI, mem_unstableSet_trans hu hpu⟩
    have hdir : ∀ c₁ c₂ : E, c₁ ∈ Set.range (hpos a) → c₂ ∈ Set.range (hpos a) →
        chartCoordS (hpos a) (hh a).1.1 c₁ = chartCoordS (hpos a) (hh a).1.1 c₂ →
        V ∈ nhds c₁ → V ∈ nhds c₂ := by
      intro c₁ c₂ hc₁ hc₂ hsc hc₁V
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hc₁V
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
      have hopen_s : IsOpen {q ∈ Set.range (hpos a) |
          chartCoordS (hpos a) (hh a).1.1 q ∈ Metric.ball sc δ} := by
        rw [isOpen_iff_mem_nhds]
        intro q hq
        have h1 : Set.range (hpos a) ∈ nhds q := (hh a).1.1.isOpen_range.mem_nhds hq.1
        have h2 : ContinuousAt (chartCoordS (hpos a) (hh a).1.1) q :=
          (continuousOn_chartCoordS (hh a).1.1).continuousAt h1
        exact Filter.inter_mem h1 (h2.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hq.2))
      refine Filter.mem_of_superset
        (hopen_s.mem_nhds ⟨hc₂, hsc ▸ Metric.mem_ball_self hδ_pos⟩) fun q hq ↦ ?_
      let sq := chartCoordS (hpos a) (hh a).1.1 q
      have hq'_in : hpos a (realEquivEuclideanOne sq, uc₁) ∈ V := hr_sub (hδ_sub hq.2)
      exact (hsat _ q ⟨_, rfl⟩ hq.1
        (by rw [chartCoordS_apply, realEquivEuclideanOne_apply])).mp hq'_in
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
  let S : Set ↥L := {a | V ∈ nhds a.1}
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
  have hw_mem : (⟨w, mem_unstableSet_self f w⟩ : ↥L) ∈ S := by
    rcases hwI with ⟨⟨s₀, u₀⟩, ⟨hs₀, rfl⟩, rfl⟩
    have hopen_box : IsOpen (hpos z₀ '' (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) δs ×ˢ
        Set.univ)) :=
      (hh z₀).1.1.isOpenMap _ (Metric.isOpen_ball.prod isOpen_univ)
    refine Filter.mem_of_superset (hopen_box.mem_nhds ⟨(s₀, 0), ⟨hs₀, Set.mem_univ _⟩, rfl⟩)
      fun q hq ↦ ?_
    rcases hq with ⟨⟨s, vq⟩, ⟨hs, -⟩, rfl⟩
    refine ⟨hpos z₀ (s, 0), ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩, ?_⟩
    have hloc : hpos z₀ (s, 0) ∈ localUnstableSet f ε (hpos z₀ (s, vq)) := by
      have h1 : hpos z₀ (s, 0) ∈ hpos z₀ '' ({s} ×ˢ Set.univ) :=
        ⟨(s, 0), ⟨rfl, Set.mem_univ _⟩, rfl⟩
      rw [((hh z₀).1.2 s vq).2] at h1
      exact h1.1
    exact localUnstableSet_subset_unstableSet_of_exp hlam hcon_u _ hloc
  have hL_conn : ConnectedSpace ↥L := by
    obtain ⟨e_u⟩ := exists_unstableSet_homeomorph_euclideanSpace
      hlam hε hr₀ hcon_s hcon_u hpos hh hinc w
    exact e_u.symm.surjective.connectedSpace e_u.symm.continuous
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩
      ⟨⟨w, mem_unstableSet_self f w⟩, hw_mem⟩
  exact (hS_univ ▸ Set.mem_univ (⟨y, mem_unstableSet_comm.mp hwu⟩ : ↥L) :
    (⟨y, mem_unstableSet_comm.mp hwu⟩ : ↥L) ∈ S)

/-- The `W^s`-saturation of an open `W^u`-plaque `hpos z₀ '' ({0} × B(0, δu))` is open in `E`. -/
theorem isOpen_stableSaturation_plaque (z₀ : E) (δu : ℝ) :
    IsOpen {x : E | (hpos z₀ '' ({(0 : EuclideanSpace ℝ (Fin 1))} ×ˢ
      Metric.ball (0 : EuclideanSpace ℝ (Fin v)) δu) ∩ stableSet f x).Nonempty} := by
  let I : Set E := hpos z₀ '' ({(0 : EuclideanSpace ℝ (Fin 1))} ×ˢ
    Metric.ball (0 : EuclideanSpace ℝ (Fin v)) δu)
  let U : Set E := {x : E | (I ∩ stableSet f x).Nonempty}
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨w, hwI, hws⟩
  let L : Set E := stableSet f w
  have hstep : ∀ a ∈ L, ∀ b ∈ L,
      b ∈ Set.range (hpos a) → (U ∈ nhds a ↔ U ∈ nhds b) := by
    intro a ha b hb hba
    have hsat : ∀ w₁ w₂ : E, w₁ ∈ Set.range (hpos a) → w₂ ∈ Set.range (hpos a) →
        chartCoordU (hpos a) (hh a).1.1 w₁ = chartCoordU (hpos a) (hh a).1.1 w₂ →
        (w₁ ∈ U ↔ w₂ ∈ U) := fun w₁ w₂ hw₁ hw₂ hu ↦ by
      have hs : w₂ ∈ stableSet f w₁ :=
        localStableSet_subset_stableSet_of_exp hlam hcon_s w₁
          ((mem_localStableSet_iff_chartCoordU_eq (hh a).1 hw₁ hw₂).mpr hu)
      constructor <;> rintro ⟨p, hpI, hps⟩
      · exact ⟨p, hpI, mem_stableSet_trans (mem_stableSet_comm.mp hs) hps⟩
      · exact ⟨p, hpI, mem_stableSet_trans hs hps⟩
    have hdir : ∀ c₁ c₂ : E, c₁ ∈ Set.range (hpos a) → c₂ ∈ Set.range (hpos a) →
        chartCoordU (hpos a) (hh a).1.1 c₁ = chartCoordU (hpos a) (hh a).1.1 c₂ →
        U ∈ nhds c₁ → U ∈ nhds c₂ := by
      intro c₁ c₂ hc₁ hc₂ huc hc₁U
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hc₁U
      let sc₁ : ℝ := chartCoordS (hpos a) (hh a).1.1 c₁
      let uc := chartCoordU (hpos a) (hh a).1.1 c₁
      have hc₁_eq : hpos a (realEquivEuclideanOne sc₁, uc) = c₁ := by
        obtain ⟨⟨s₀, u₀⟩, rfl⟩ := hc₁
        dsimp only [sc₁, uc]; rw [chartCoordS_apply, chartCoordU_apply]
        congr 1
        exact Prod.ext (by ext i; fin_cases i; simp [realEquivEuclideanOne_apply]) rfl
      have hcont : Continuous
          (fun u : EuclideanSpace ℝ (Fin v) ↦ hpos a (realEquivEuclideanOne sc₁, u)) :=
        (hh a).1.1.continuous.comp (continuous_const.prodMk continuous_id)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp
        (Metric.isOpen_ball.preimage hcont) uc
        (show hpos a (realEquivEuclideanOne sc₁, uc) ∈ Metric.ball c₁ r from
          hc₁_eq.symm ▸ Metric.mem_ball_self hr_pos)
      have hopen_u : IsOpen {q ∈ Set.range (hpos a) |
          chartCoordU (hpos a) (hh a).1.1 q ∈ Metric.ball uc δ} := by
        rw [isOpen_iff_mem_nhds]
        intro q hq
        have h1 : Set.range (hpos a) ∈ nhds q := (hh a).1.1.isOpen_range.mem_nhds hq.1
        have h2 : ContinuousAt (chartCoordU (hpos a) (hh a).1.1) q :=
          (continuousOn_chartCoordU (hh a).1.1).continuousAt h1
        exact Filter.inter_mem h1 (h2.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hq.2))
      refine Filter.mem_of_superset
        (hopen_u.mem_nhds ⟨hc₂, huc ▸ Metric.mem_ball_self hδ_pos⟩) fun q hq ↦ ?_
      let uq := chartCoordU (hpos a) (hh a).1.1 q
      have hq'_in : hpos a (realEquivEuclideanOne sc₁, uq) ∈ U := hr_sub (hδ_sub hq.2)
      exact (hsat _ q ⟨_, rfl⟩ hq.1 (by rw [chartCoordU_apply])).mp hq'_in
    have ha_in : a ∈ Set.range (hpos a) := ⟨(0, 0), (hh a).2.1⟩
    have hba_s : b ∈ stableSet f a := mem_stableSet_trans (mem_stableSet_comm.mp ha) hb
    have hloc_ba : b ∈ localStableSet f ε a := by
      have hmem : b ∈ stableSet f a ∩ Set.range (hpos a) := ⟨hba_s, hba⟩
      rw [stableSet_inter_range_chart_eq_plaque hlam hε hr₀ hcon_s hcon_u hpos hh hinc
        (mem_stableSet_self f a) ha_in] at hmem
      exact hmem.1
    have hu_eq : chartCoordU (hpos a) (hh a).1.1 a = chartCoordU (hpos a) (hh a).1.1 b :=
      (mem_localStableSet_iff_chartCoordU_eq (hh a).1 ha_in hba).mp hloc_ba
    exact ⟨hdir a b ha_in hba hu_eq, hdir b a hba ha_in hu_eq.symm⟩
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
  have hw_mem : (⟨w, mem_stableSet_self f w⟩ : ↥L) ∈ S := by
    rcases hwI with ⟨⟨s₀, u₀⟩, ⟨rfl, hu₀⟩, rfl⟩
    have hopen_box : IsOpen (hpos z₀ '' (Set.univ ×ˢ
        Metric.ball (0 : EuclideanSpace ℝ (Fin v)) δu)) :=
      (hh z₀).1.1.isOpenMap _ (isOpen_univ.prod Metric.isOpen_ball)
    refine Filter.mem_of_superset (hopen_box.mem_nhds ⟨(0, u₀), ⟨Set.mem_univ _, hu₀⟩, rfl⟩)
      fun q hq ↦ ?_
    rcases hq with ⟨⟨sq, uq⟩, ⟨-, huq⟩, rfl⟩
    refine ⟨hpos z₀ (0, uq), ⟨(0, uq), ⟨rfl, huq⟩, rfl⟩, ?_⟩
    have hloc : hpos z₀ (0, uq) ∈ localStableSet f ε (hpos z₀ (sq, uq)) := by
      have h1 : hpos z₀ (0, uq) ∈ hpos z₀ '' (Set.univ ×ˢ {uq}) :=
        ⟨(0, uq), ⟨Set.mem_univ _, rfl⟩, rfl⟩
      rw [((hh z₀).1.2 sq uq).1] at h1
      exact h1.1
    exact localStableSet_subset_stableSet_of_exp hlam hcon_s _ hloc
  have hL_conn : ConnectedSpace ↥L := by
    obtain ⟨e_s, -⟩ := exists_positively_oriented_stableSet_homeomorph_real
      hlam hε hr₀ hcon_s hcon_u hpos hh hinc w
    exact e_s.symm.surjective.connectedSpace e_s.symm.continuous
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩
      ⟨⟨w, mem_stableSet_self f w⟩, hw_mem⟩
  exact (hS_univ ▸ Set.mem_univ (⟨x, mem_stableSet_comm.mp hws⟩ : ↥L) :
    (⟨x, mem_stableSet_comm.mp hws⟩ : ↥L) ∈ S)

/-- Continuity of the global bracket `(x, y) ↦ globalBracket f x y` whenever every stable leaf
intersects every unstable leaf. -/
theorem continuous_globalBracket_of_global_inter
    (hinter : ∀ x y : E, (stableSet f x ∩ unstableSet f y).Nonempty) :
    Continuous (fun p : E × E ↦ globalBracket f p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  rw [ContinuousAt, _root_.tendsto_nhds]
  intro W hW hz₀W
  let z₀ : E := globalBracket f x₀ y₀
  have hz₀_mem : z₀ ∈ stableSet f x₀ ∩ unstableSet f y₀ :=
    globalBracket_mem_of_nonempty (hinter x₀ y₀)
  have hpre_open : IsOpen ((hpos z₀) ⁻¹' W) := hW.preimage (hh z₀).1.1.continuous
  have h0_mem : ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin v))) ∈
      (hpos z₀) ⁻¹' W := by
    change hpos z₀ (0, 0) ∈ W; rw [(hh z₀).2.1]; exact hz₀W
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hpre_open (0, 0) h0_mem
  let U : Set E := {x : E | (hpos z₀ '' ({(0 : EuclideanSpace ℝ (Fin 1))} ×ˢ
    Metric.ball (0 : EuclideanSpace ℝ (Fin v)) δ) ∩ stableSet f x).Nonempty}
  let V : Set E := {y : E | (hpos z₀ '' (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) δ ×ˢ
    {(0 : EuclideanSpace ℝ (Fin v))}) ∩ unstableSet f y).Nonempty}
  have hU_open : IsOpen U := isOpen_stableSaturation_plaque hlam hε hr₀ hcon_s hcon_u hpos hh hinc
    z₀ δ
  have hV_open : IsOpen V := isOpen_unstableSaturation_plaque hlam hε hr₀ hcon_s hcon_u hpos hh hinc
    z₀ δ
  have hx₀U : x₀ ∈ U :=
    ⟨z₀, ⟨(0, 0), ⟨rfl, Metric.mem_ball_self hδ_pos⟩, (hh z₀).2.1⟩, hz₀_mem.1⟩
  have hy₀V : y₀ ∈ V :=
    ⟨z₀, ⟨(0, 0), ⟨Metric.mem_ball_self hδ_pos, rfl⟩, (hh z₀).2.1⟩, hz₀_mem.2⟩
  refine Filter.mem_of_superset ((hU_open.prod hV_open).mem_nhds ⟨hx₀U, hy₀V⟩) ?_
  rintro ⟨x, y⟩ ⟨hxU, hyV⟩
  rcases hxU with ⟨w_u, ⟨⟨_, vu⟩, ⟨rfl, hvu⟩, rfl⟩, hwu_s⟩
  rcases hyV with ⟨w_s, ⟨⟨ss, _⟩, ⟨hss, rfl⟩, rfl⟩, hws_u⟩
  let z : E := hpos z₀ (ss, vu)
  have hz_s : z ∈ stableSet f x := by
    have hloc : z ∈ localStableSet f ε (hpos z₀ (0, vu)) :=
      (mem_localStableSet_iff_chartCoordU_eq (hh z₀).1 ⟨_, rfl⟩ ⟨_, rfl⟩).mpr (by
        simp only [chartCoordU_apply])
    exact mem_stableSet_trans hwu_s
      (localStableSet_subset_stableSet_of_exp hlam hcon_s _ hloc)
  have hz_u : z ∈ unstableSet f y := by
    have hloc : z ∈ localUnstableSet f ε (hpos z₀ (ss, 0)) :=
      (mem_localUnstableSet_iff_chartCoordS_eq (hh z₀).1 ⟨_, rfl⟩ ⟨_, rfl⟩).mpr (by
        simp only [chartCoordS_apply])
    exact mem_unstableSet_trans hws_u
      (localUnstableSet_subset_unstableSet_of_exp hlam hcon_u _ hloc)
  have hz_eq : globalBracket f x y = z :=
    subsingleton_stableSet_inter_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc x y
      (globalBracket_mem_of_nonempty (hinter x y)) ⟨hz_s, hz_u⟩
  change globalBracket f x y ∈ W
  rw [hz_eq]
  apply hδ_sub
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨Metric.mem_ball.mp hss, Metric.mem_ball.mp hvu⟩

/-- Promotion from global leaf intersection to `HasGlobalProductSplit 1 v f`. -/
theorem hasGlobalProductSplit_of_global_inter
    (hinter : ∀ x y : E, (stableSet f x ∩ unstableSet f y).Nonempty) :
    HasGlobalProductSplit 1 v f := by
  refine ⟨fun x y ↦ ?_, continuous_globalBracket_of_global_inter hlam hε hr₀ hcon_s hcon_u
    hpos hh hinc hinter, ε, hε, r₀, hr₀,
    fun x ↦ ⟨hpos x, (hh x).1, (hh x).2.1, (hh x).2.2.1⟩, fun η hη ↦ ?_⟩
  · obtain ⟨z, hz⟩ := hinter x y
    exact ⟨z, hz, fun w hw ↦
      subsingleton_stableSet_inter_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc x y hw hz⟩
  · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hη hε) hlam.2
    refine ⟨N, fun m hm x ↦ ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩⟩
    · have hdxw : dist x w ≤ ε := by
        simpa only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply] using hw 0
      have h1 : dist ((f ^ (m : ℤ)) w) ((f ^ (m : ℤ)) x) ≤ lam ^ m * dist x w := by
        rw [dist_comm]; exact hcon_s x w hw m
      have h2 : lam ^ m ≤ lam ^ N := pow_le_pow_of_le_one hlam.1.le hlam.2.le hm
      calc dist ((f ^ (m : ℤ)) w) ((f ^ (m : ℤ)) x)
          ≤ lam ^ m * dist x w := h1
        _ ≤ lam ^ N * ε := mul_le_mul h2 hdxw dist_nonneg (pow_nonneg hlam.1.le N)
        _ ≤ (η / ε) * ε := mul_le_mul_of_nonneg_right hN.le hε.le
        _ = η := div_mul_cancel₀ η hε.ne'
    · have hdxw : dist x w ≤ ε := by
        simpa only [Nat.cast_zero, neg_zero, zpow_zero, Homeomorph.one_apply] using hw 0
      have h1 : dist ((f ^ (-(m : ℤ))) w) ((f ^ (-(m : ℤ))) x) ≤ lam ^ m * dist x w := by
        rw [dist_comm]; exact hcon_u x w hw m
      have h2 : lam ^ m ≤ lam ^ N := pow_le_pow_of_le_one hlam.1.le hlam.2.le hm
      calc dist ((f ^ (-(m : ℤ))) w) ((f ^ (-(m : ℤ))) x)
          ≤ lam ^ m * dist x w := h1
        _ ≤ lam ^ N * ε := mul_le_mul h2 hdxw dist_nonneg (pow_nonneg hlam.1.le N)
        _ ≤ (η / ε) * ε := mul_le_mul_of_nonneg_right hN.le hε.le
        _ = η := div_mul_cancel₀ η hε.ne'

end GlobalBracketContinuity

/-! ### 2. Deck group rank and final global-product cover assembly -/

section CoverAssembly

/-- Given `HasGlobalProductSplit 1 (n - 1) ft` on a universal cover `P : E → M` of a compact
connected metric `n`-manifold `M : Type` (`2 ≤ n`) with `deck P` acting by isometries and uniform
deck separation `r₁ > 0`, proves `deck P ≃* Multiplicative (Fin n → ℤ)`. -/
theorem exists_deck_mulEquiv_of_globalProductSplit {n : ℕ} (hn : 2 ≤ n)
    {M E : Type} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [MetricSpace E] [Nonempty E] [SimplyConnectedSpace E]
    {P : E → M} (hP : IsCoveringMap P) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hdeck_iso : ∀ g : deck P, Isometry (fun x : E ↦ g • x))
    (hdeck_sep : ∀ g : deck P, g ≠ 1 → ∀ u : E, r₁ ≤ dist u (g • u))
    {ft : E ≃ₜ E} {lam ε r₀ : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcon_s : ∀ a b : E, b ∈ localStableSet ft ε a →
      ∀ k : ℕ, dist ((ft ^ (k : ℤ)) a) ((ft ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet ft ε a →
      ∀ k : ℕ, dist ((ft ^ (-(k : ℤ))) a) ((ft ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (n - 1)) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 (n - 1) ft ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 (n - 1) ft ε (hpos a))
      (hb : IsLocalProductChart 1 (n - 1) ft ε (hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂,
          hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y)))
    {f : M ≃ₜ M} (hsem : ∀ a : E, P (ft a) = f (P a))
    (hglob : HasGlobalProductSplit 1 (n - 1) ft) :
    Nonempty (deck P ≃* Multiplicative (Fin n → ℤ)) := by
  obtain ⟨x₀⟩ := ‹Nonempty E›
  obtain ⟨e_s, -⟩ := exists_positively_oriented_stableSet_homeomorph_real
    hlam hε hr₀ hcon_s hcon_u hpos hh hinc x₀
  have hdeck_u : ∀ (g : deck P) (a b : E),
      b ∈ unstableSet ft a → g • b ∈ unstableSet ft (g • a) := fun g a b hab ↦
    ((deck_preserves_stableSet_and_unstableSet hdeck_iso hsem g).2 a b).mp hab
  let actS (g : deck P) : ↥(stableSet ft x₀) ≃ₜ ↥(stableSet ft x₀) :=
    { toFun := fun z ↦ ⟨globalBracket ft x₀ (g • z.1), hglob.mem_stableSet_globalBracket _ _⟩
      invFun := fun z ↦ ⟨globalBracket ft x₀ (g⁻¹ • z.1), hglob.mem_stableSet_globalBracket _ _⟩
      left_inv := fun z ↦ by
        apply Subtype.ext
        have hmem1 : globalBracket ft x₀ (g • z.1) ∈ unstableSet ft (g • z.1) :=
          hglob.mem_unstableSet_globalBracket x₀ (g • z.1)
        have hmem2 : g⁻¹ • globalBracket ft x₀ (g • z.1) ∈ unstableSet ft z.1 := by
          simpa only [inv_smul_smul] using hdeck_u g⁻¹ (g • z.1) _ hmem1
        exact (hglob.eq_globalBracket_iff.mpr ⟨z.2, mem_unstableSet_comm.mp hmem2⟩).symm
      right_inv := fun z ↦ by
        apply Subtype.ext
        have hmem1 : globalBracket ft x₀ (g⁻¹ • z.1) ∈ unstableSet ft (g⁻¹ • z.1) :=
          hglob.mem_unstableSet_globalBracket x₀ (g⁻¹ • z.1)
        have hmem2 : g • globalBracket ft x₀ (g⁻¹ • z.1) ∈ unstableSet ft z.1 := by
          simpa only [smul_inv_smul] using hdeck_u g (g⁻¹ • z.1) _ hmem1
        exact (hglob.eq_globalBracket_iff.mpr ⟨z.2, mem_unstableSet_comm.mp hmem2⟩).symm
      continuous_toFun :=
        (hglob.2.1.comp (continuous_const.prodMk
          (g.1.continuous.comp continuous_subtype_val))).subtype_mk _
      continuous_invFun :=
        (hglob.2.1.comp (continuous_const.prodMk
          ((g⁻¹).1.continuous.comp continuous_subtype_val))).subtype_mk _ }
  have hactS_mul : ∀ (g₁ g₂ : deck P) (z : ↥(stableSet ft x₀)),
      actS (g₁ * g₂) z = actS g₁ (actS g₂ z) := fun g₁ g₂ z ↦ by
    apply Subtype.ext
    change globalBracket ft x₀ ((g₁ * g₂) • z.1) =
      globalBracket ft x₀ (g₁ • globalBracket ft x₀ (g₂ • z.1))
    have hmem2 : globalBracket ft x₀ (g₂ • z.1) ∈ unstableSet ft (g₂ • z.1) :=
      hglob.mem_unstableSet_globalBracket _ _
    have hmem12 : g₁ • globalBracket ft x₀ (g₂ • z.1) ∈ unstableSet ft ((g₁ * g₂) • z.1) := by
      simpa only [mul_smul] using hdeck_u g₁ _ _ hmem2
    have hmem_rhs : globalBracket ft x₀ (g₁ • globalBracket ft x₀ (g₂ • z.1)) ∈
        unstableSet ft ((g₁ * g₂) • z.1) :=
      mem_unstableSet_trans hmem12 (hglob.mem_unstableSet_globalBracket _ _)
    exact (hglob.eq_globalBracket_iff.mpr
      ⟨hglob.mem_stableSet_globalBracket _ _, hmem_rhs⟩).symm
  let φ : deck P →* (ℝ ≃ₜ ℝ) :=
    { toFun := fun g ↦ e_s.symm.trans ((actS g).trans e_s)
      map_one' := by
        ext t
        have h1 : actS 1 (e_s.symm t) = e_s.symm t := by
          apply Subtype.ext
          exact (hglob.eq_globalBracket_iff.mpr
            ⟨(e_s.symm t).2, by simp only [one_smul]; exact mem_unstableSet_self ft _⟩).symm
        simp only [Homeomorph.trans_apply, Homeomorph.one_apply, h1, e_s.apply_symm_apply]
      map_mul' := fun g₁ g₂ ↦ by
        ext t
        simp only [Homeomorph.mul_apply, Homeomorph.trans_apply, e_s.symm_apply_apply,
          hactS_mul] }
  have hfree : ∀ g : deck P, g ≠ 1 → ∀ t : ℝ, φ g t ≠ t := by
    intro g hg t ht
    have hfix : globalBracket ft x₀ (g • (e_s.symm t).1) = (e_s.symm t).1 := by
      have h1 : actS g (e_s.symm t) = e_s.symm t := by
        apply e_s.injective
        simpa only [φ, MonoidHom.coe_mk, OneHom.coe_mk, Homeomorph.trans_apply,
          e_s.apply_symm_apply] using ht
      exact congrArg Subtype.val h1
    have hu : g • (e_s.symm t).1 ∈ unstableSet ft (e_s.symm t).1 := by
      have hm := hglob.mem_unstableSet_globalBracket x₀ (g • (e_s.symm t).1)
      rw [hfix] at hm
      exact mem_unstableSet_comm.mp hm
    exact deck_smul_notMem_unstableSet hr₁ hdeck_sep hsem hg (e_s.symm t).1 hu
  have hsurj : Function.Surjective P := IsCoveringMap.surjective hP
  have hU : TopologicalSpace.IsUniversalCoveringMap P := hglob.isUniversalCoveringMap hP hsurj
  have hpi_iso : deck P ≃* FundamentalGroup M (P x₀) :=
    hU.deckMulEquivFundamentalGroup x₀
  have hfg_pi : Group.FG (FundamentalGroup M (P x₀)) :=
    group_fg_fundamentalGroup_of_compactManifold (n := n) (P x₀)
  have hfg_deck : Group.FG (deck P) :=
    Group.fg_of_surjective (f := hpi_iso.symm.toMonoidHom) hpi_iso.symm.surjective
  obtain ⟨r, ⟨he_r⟩⟩ := exists_mulEquiv_multiplicative_pi_int_of_free_line_action φ hfree
  have hcontr : ContractibleSpace E := hglob.contractibleSpace
  have hr_eq : r = n :=
    rank_eq_dim_of_contractible_universalCover (by omega) hU ⟨he_r⟩
  subst hr_eq
  exact ⟨he_r⟩

/-- Universe-`0`, index-`1` assembly: given a proof of global leaf intersection on every
locally isometric universal cover carrying positively oriented `(1, n - 1)` charts with uniform
exponential contraction, every compact connected metric `n`-manifold `M : Type` (`2 ≤ n`) with
`HasUniformLocalProductIndex n 1 f` admits a codimension-one global-product cover of rank `n`. -/
theorem admitsCodimensionOneGlobalProductCover_of_index_one_type0
    (hglobal : ∀ {n : ℕ} (_ : 2 ≤ n) {M E : Type} [MetricSpace M] [CompactSpace M]
      [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [MetricSpace E] [Nonempty E] [CompleteSpace E] [SimplyConnectedSpace E]
      [LocallyPathConnectedSpace E] {P : E → M} (_ : IsCoveringMap P) {r₁ : ℝ} (_ : 0 < r₁)
      (_ : ∀ a b : E, dist (P a) (P b) ≤ dist a b)
      (_ : ∀ (a : E) (y : M), dist (P a) y < r₁ → ∃! b : E, dist a b < r₁ ∧ P b = y)
      (_ : ∀ a b : E, dist a b < r₁ → dist a b = dist (P a) (P b))
      (_ : ∀ g : deck P, Isometry (fun x : E ↦ g • x))
      (_ : ∀ g : deck P, g ≠ 1 → ∀ a : E, r₁ ≤ dist a (g • a))
      {f : M ≃ₜ M} (_ : IsHyperbolicMetric f) (_ : HasUniformLocalProductSplit 1 (n - 1) f)
      {ft : E ≃ₜ E} (_ : ∀ a : E, P (ft a) = f (P a))
      {lam ε r₀ : ℝ} (_ : lam ∈ Set.Ioo (0 : ℝ) 1) (_ : 0 < ε) (_ : 0 < r₀)
      (_ : ∀ a b : E, b ∈ localStableSet ft ε a →
        ∀ k : ℕ, dist ((ft ^ (k : ℤ)) a) ((ft ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
      (_ : ∀ a b : E, b ∈ localUnstableSet ft ε a →
        ∀ k : ℕ, dist ((ft ^ (-(k : ℤ))) a) ((ft ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
      (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (n - 1)) → E)
      (_ : ∀ a : E, IsLocalProductChart 1 (n - 1) ft ε (hpos a) ∧ hpos a (0, 0) = a ∧
        Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
      (_ : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 (n - 1) ft ε (hpos a))
        (hb : IsLocalProductChart 1 (n - 1) ft ε (hpos b)),
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) {t₁ t₂ : ℝ}, t₁ < t₂ →
          (∀ t ∈ Set.Icc t₁ t₂,
            hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
            chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y))),
      ∀ x y : E, (stableSet ft x ∩ unstableSet ft y).Nonempty)
    {n : ℕ} (hn : 2 ≤ n) {M : Type} [m₀ : MetricSpace M] [hcM : CompactSpace M]
    [hconnM : ConnectedSpace M] [hchM : ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {f : M ≃ₜ M} (hf : HasUniformLocalProductIndex n 1 f) :
    AdmitsCodimensionOneGlobalProductCover n f := by
  have hsplit0 : HasUniformLocalProductSplit 1 (n - 1) f := hf.2
  obtain ⟨m, hm, hhyp, hsplit⟩ := exists_hyperbolicMetric_of_hasUniformLocalProductSplit hsplit0
  let mM : MetricSpace M := @MetricSpace.replaceTopology M m₀.toUniformSpace.toTopologicalSpace
    m hm.symm
  -- Switch to the compatible hyperbolic metric `mM` (identical topology!).
  let : MetricSpace M := mM
  have : ChartedSpace (EuclideanSpace ℝ (Fin n)) M := hchM
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  have : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  have : TauCeti.SemilocallySimplyConnectedSpace M :=
    semilocallySimplyConnectedSpace_of_chartedSpace (n := n)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  let E : Type := TauCeti.UniversalCover x₀
  let P : E → M := TauCeti.UniversalCover.proj (x₀ := x₀)
  have hP : IsCoveringMap P := TauCeti.UniversalCover.isCoveringMap x₀
  have : SimplyConnectedSpace E := TauCeti.UniversalCover.simplyConnectedSpace x₀
  have : LocallyPathConnectedSpace E := TauCeti.UniversalCover.locallyPathConnectedSpace x₀
  have : PathConnectedSpace E := TauCeti.UniversalCover.pathConnectedSpace x₀
  have : Nonempty E := inferInstance
  obtain ⟨mE, hmE, r₁, hr₁, hcompE, hP_lip, hP_lift, hP_loc_iso, hdeck_iso, hdeck_sep⟩ :=
    exists_locallyIsometric_coverMetric hP
  let mE' : MetricSpace E := @MetricSpace.replaceTopology E _ mE hmE.symm
  obtain ⟨ft, hsem⟩ := exists_lift_homeomorph hP f
  let : MetricSpace E := mE'
  have : CompleteSpace E := hcompE
  obtain ⟨lam, hlam, ε, hε, r₀, hr₀, hcharts, hcon_s, hcon_u⟩ :=
    exists_lifted_uniform_charts_and_contraction (n := n) hr₁ hP_lip hP_lift hP_loc_iso
      hhyp hsplit hsem
  obtain ⟨hpos, hh, hinc⟩ :=
    exists_positively_oriented_charts hlam hr₀ hcon_s hcon_u hcharts
  have hinter : ∀ x y : E, (stableSet ft x ∩ unstableSet ft y).Nonempty :=
    hglobal hn hP hr₁ hP_lip hP_lift hP_loc_iso hdeck_iso hdeck_sep hhyp hsplit hsem
      hlam hε hr₀ hcon_s hcon_u hpos hh hinc
  have hglob : HasGlobalProductSplit 1 (n - 1) ft :=
    hasGlobalProductSplit_of_global_inter hlam hε hr₀ hcon_s hcon_u hpos hh hinc hinter
  have hdeck : Nonempty (deck P ≃* Multiplicative (Fin n → ℤ)) :=
    exists_deck_mulEquiv_of_globalProductSplit hn hP hr₁ hdeck_iso hdeck_sep hlam hε hr₀
      hcon_s hcon_u hpos hh hinc hsem hglob
  exact ⟨1, by omega, Or.inl rfl, E, mE', inferInstance, P, ft, hP, hsem, hglob, hdeck⟩

/-- Full universe-polymorphic codimension-one global-product cover assembly from global leaf
intersection on universal covers (handling both index `1` and index `n - 1` via `f.symm`). -/
theorem admitsCodimensionOneGlobalProductCover_of_global_inter
    (hglobal : ∀ {n : ℕ} (_ : 2 ≤ n) {M E : Type} [MetricSpace M] [CompactSpace M]
      [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [MetricSpace E] [Nonempty E] [CompleteSpace E] [SimplyConnectedSpace E]
      [LocallyPathConnectedSpace E] {P : E → M} (_ : IsCoveringMap P) {r₁ : ℝ} (_ : 0 < r₁)
      (_ : ∀ a b : E, dist (P a) (P b) ≤ dist a b)
      (_ : ∀ (a : E) (y : M), dist (P a) y < r₁ → ∃! b : E, dist a b < r₁ ∧ P b = y)
      (_ : ∀ a b : E, dist a b < r₁ → dist a b = dist (P a) (P b))
      (_ : ∀ g : deck P, Isometry (fun x : E ↦ g • x))
      (_ : ∀ g : deck P, g ≠ 1 → ∀ a : E, r₁ ≤ dist a (g • a))
      {f : M ≃ₜ M} (_ : IsHyperbolicMetric f) (_ : HasUniformLocalProductSplit 1 (n - 1) f)
      {ft : E ≃ₜ E} (_ : ∀ a : E, P (ft a) = f (P a))
      {lam ε r₀ : ℝ} (_ : lam ∈ Set.Ioo (0 : ℝ) 1) (_ : 0 < ε) (_ : 0 < r₀)
      (_ : ∀ a b : E, b ∈ localStableSet ft ε a →
        ∀ k : ℕ, dist ((ft ^ (k : ℤ)) a) ((ft ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
      (_ : ∀ a b : E, b ∈ localUnstableSet ft ε a →
        ∀ k : ℕ, dist ((ft ^ (-(k : ℤ))) a) ((ft ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
      (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (n - 1)) → E)
      (_ : ∀ a : E, IsLocalProductChart 1 (n - 1) ft ε (hpos a) ∧ hpos a (0, 0) = a ∧
        Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
      (_ : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 (n - 1) ft ε (hpos a))
        (hb : IsLocalProductChart 1 (n - 1) ft ε (hpos b)),
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) {t₁ t₂ : ℝ}, t₁ < t₂ →
          (∀ t ∈ Set.Icc t₁ t₂,
            hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
            chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y))),
      ∀ x y : E, (stableSet ft x ∩ unstableSet ft y).Nonempty)
    {n : ℕ} (hn : 2 ≤ n) {M : Type u} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {f : M ≃ₜ M}
    (hf : HasCodimensionOneUniformLocalProduct n f) :
    AdmitsCodimensionOneGlobalProductCover n f := by
  -- Step 1: Lower `M : Type u` to `M₀ : Type 0` via an isometry equivalence.
  have : Small.{0} M := small_zero_of_separableSpace
  let M₀ : Type := Shrink.{0} M
  let eqv : M₀ ≃ M := (equivShrink.{0} M).symm
  let mM₀ : MetricSpace M₀ := MetricSpace.induced eqv eqv.injective inferInstance
  let : MetricSpace M₀ := mM₀
  let eM : M₀ ≃ᵢ M :=
    { toEquiv := eqv
      isometry_toFun := isometry_iff_dist_eq.mpr fun _ _ ↦ rfl }
  have : CompactSpace M₀ := eM.toHomeomorph.symm.compactSpace
  have : ConnectedSpace M₀ :=
    eM.toHomeomorph.symm.surjective.connectedSpace eM.toHomeomorph.symm.continuous
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) M₀ :=
    eM.toHomeomorph.symm.chartedSpace
  let f₀ : M₀ ≃ₜ M₀ := eM.toHomeomorph.trans (f.trans eM.toHomeomorph.symm)
  have hconj : ∀ x : M₀, eM.toHomeomorph (f₀ x) = f (eM.toHomeomorph x) := fun x ↦ by
    simp only [f₀, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  suffices hcov₀ : AdmitsCodimensionOneGlobalProductCover n f₀ from
    hcov₀.ulift_of_homeomorph eM.toHomeomorph hconj
  -- Step 2: Reduce index `n - 1` to index `1` via `f₀.symm`.
  rcases hf.2 with hf1 | hfn1
  · have hf₀1 : HasUniformLocalProductIndex n 1 f₀ := by
      refine ⟨by omega, (hasUniformLocalProductSplit_iff_of_homeomorph_compactSpace
        (e := eM.toHomeomorph) hconj).mpr hf1.2⟩
    exact admitsCodimensionOneGlobalProductCover_of_index_one_type0 hglobal hn hf₀1
  · have hf₀n1 : HasUniformLocalProductSplit (n - 1) 1 f₀ := by
      have h1 : HasUniformLocalProductSplit (n - 1) (n - (n - 1)) f₀ :=
        (hasUniformLocalProductSplit_iff_of_homeomorph_compactSpace
          (e := eM.toHomeomorph) hconj).mpr hfn1.2
      rwa [show n - (n - 1) = 1 by omega] at h1
    have hf₀_symm : HasUniformLocalProductIndex n 1 f₀.symm := ⟨by omega, hf₀n1.symm⟩
    obtain ⟨r, hr, hcod, X, mX, hneX, P, ft, hP, hsem, hglob, hdeck⟩ :=
      admitsCodimensionOneGlobalProductCover_of_index_one_type0 hglobal hn hf₀_symm
    let : MetricSpace X := mX
    have : Nonempty X := hneX
    have hsem' : Function.Semiconj P ft.symm f₀ := fun x ↦ by
      apply f₀.symm.injective
      rw [← hsem (ft.symm x), ft.apply_symm_apply, f₀.symm_apply_apply]
    have hglob' : HasGlobalProductSplit (n - r) (n - (n - r)) ft.symm := by
      have hsub : n - (n - r) = r := by omega
      rw [hsub]
      exact hglob.symm
    refine ⟨n - r, by omega, ?_, X, mX, hneX, P, ft.symm, hP, hsem', hglob', hdeck⟩
    rcases hcod with rfl | hcod'
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)

end CoverAssembly

end Dynamics
