module

public import PaperLib.Dynamics.LinearDynamics.Defs

import PaperLib.Dynamics.PeriodicPts.TransitiveInterval
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Order.IntermediateValue

/-!
# Topological Mixing versus the Period-2 Swap Dichotomy on Compact Intervals

This module establishes the topological mixing dichotomy for continuous, topologically transitive
self-maps $f : [a, b] \to [a, b]$ of a nondegenerate compact real interval ($a < b$), following
Block and Coppel (1992) and Ruette (2017):

1. **Total transitivity implies mixing**
   (`Dynamics.isTopologicallyMixing_of_isTopologicallyTransitive_forall_iterate`):
   if every positive iterate $f^{[n]}$ ($n \ge 1$) is topologically transitive, then $f$ is
   topologically mixing.
2. **Mixing versus period-2 swap dichotomy**
   (`Dynamics.isTopologicallyMixing_or_swap_of_isTopologicallyTransitive`): every continuous,
   topologically transitive self-map $f : [a, b] \to [a, b]$ is either topologically mixing or
   admits an interior fixed point $c \in (a, b)$ such that $f([a, c]) = [c, b]$ and
   $f([c, b]) = [a, c]$.

## Main declarations

- `Dynamics.isTopologicallyMixing_of_isTopologicallyTransitive_forall_iterate`: total transitivity
  implies topological mixing on nondegenerate compact intervals $[a, b]$.
- `Dynamics.isTopologicallyMixing_or_swap_of_isTopologicallyTransitive`: every continuous,
  topologically transitive self-map on $[a, b]$ ($a < b$) is either topologically mixing or swaps
  $[a, c]$ and $[c, b]$ across an interior fixed point $c \in (a, b)$.
-/

public section

namespace Dynamics

section IntervalTopologyHelpers

private lemma noIsolated_Icc {a b : ℝ} (hab : a < b) (x : Set.Icc a b) :
    ¬ IsOpen ({x} : Set (Set.Icc a b)) :=
  not_isOpen_singleton_of_ordConnected_interior_nonempty Set.ordConnected_Icc
    (by rw [interior_Icc]; exact Set.nonempty_Ioo.mpr hab) x

private lemma exists_Ioo_subset_of_isOpen {a b : ℝ} (hab : a < b)
    {U : Set (Set.Icc a b)} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ u v : ℝ, u < v ∧ a < u ∧ v < b ∧ (Subtype.val ⁻¹' Set.Ioo u v : Set (Set.Icc a b)) ⊆ U := by
  obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨⟨x, hx⟩, hxW⟩ := hUne
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hW_open x hxW
  let δ : ℝ := min (ε / 2) ((b - a) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (half_pos (sub_pos.mpr hab))
  have hy_mem : ∃ y : ℝ, y ∈ Set.Ioo a b ∩ W := by
    by_cases hx_mid : x ≤ (a + b) / 2
    · refine ⟨x + δ / 2, ⟨by linarith [hx.1], ?_⟩, hε_sub ?_⟩
      · have : δ ≤ (b - a) / 2 := min_le_right _ _
        linarith
      · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
        have : δ ≤ ε / 2 := min_le_left _ _
        linarith
    · refine ⟨x - δ / 2, ⟨?_, by linarith [hx.2]⟩, hε_sub ?_⟩
      · have : δ ≤ (b - a) / 2 := min_le_right _ _
        linarith
      · rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
          abs_of_pos (half_pos hδ_pos)]
        have : δ ≤ ε / 2 := min_le_left _ _
        linarith
  obtain ⟨y, hy_Ioo, hyW⟩ := hy_mem
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.mp (isOpen_Ioo.inter hW_open) y ⟨hy_Ioo, hyW⟩
  let u : ℝ := y - r / 2
  let v : ℝ := y + r / 2
  have huv_ball : Set.Icc u v ⊆ Metric.ball y r := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by dsimp [u] at ht; linarith [ht.1], by dsimp [v] at ht; linarith [ht.2]⟩
  have hu_Ioo : u ∈ Set.Ioo a b := (hr_sub (huv_ball ⟨le_rfl, by dsimp [u, v]; linarith⟩)).1
  have hv_Ioo : v ∈ Set.Ioo a b := (hr_sub (huv_ball ⟨by dsimp [u, v]; linarith, le_rfl⟩)).1
  refine ⟨u, v, by dsimp [u, v]; linarith, hu_Ioo.1, hv_Ioo.2, fun z hz ↦ ?_⟩
  exact (hr_sub (huv_ball ⟨le_of_lt hz.1, le_of_lt hz.2⟩)).2

private lemma isPreconnected_preimage_Ioo {a b u v : ℝ} :
    IsPreconnected (Subtype.val ⁻¹' Set.Ioo u v : Set (Set.Icc a b)) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_val]
  exact ((Set.ordConnected_Icc : Set.OrdConnected (Set.Icc a b)).inter
    Set.ordConnected_Ioo).isPreconnected

private lemma isPreconnected_preimage_Icc {a b u v : ℝ} :
    IsPreconnected (Subtype.val ⁻¹' Set.Icc u v : Set (Set.Icc a b)) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_val]
  exact ((Set.ordConnected_Icc : Set.OrdConnected (Set.Icc a b)).inter
    (Set.ordConnected_Icc : Set.OrdConnected (Set.Icc u v))).isPreconnected

private lemma preimage_Icc_subset_of_isPreconnected_of_mem {a b : ℝ} {S : Set (Set.Icc a b)}
    (hS : IsPreconnected S) {x y : Set.Icc a b} (hx : x ∈ S) (hy : y ∈ S) :
    (Subtype.val ⁻¹' Set.Icc x.1 y.1 : Set (Set.Icc a b)) ⊆ S := by
  intro z hz
  have hord : (Subtype.val '' S).OrdConnected :=
    (hS.image Subtype.val continuous_subtype_val.continuousOn).ordConnected
  obtain ⟨w, hwS, hw_eq⟩ := hord.out ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hz
  exact (Subtype.ext hw_eq : w = z) ▸ hwS

private lemma interior_nonempty_of_isPreconnected_of_nontrivial {a b : ℝ} {S : Set (Set.Icc a b)}
    (hS : IsPreconnected S) {x y : Set.Icc a b} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    (interior S).Nonempty := by
  rcases lt_or_gt_of_ne (fun h ↦ hxy (Subtype.ext h)) with hlt | hgt
  · have hsub : (Subtype.val ⁻¹' Set.Ioo x.1 y.1 : Set (Set.Icc a b)) ⊆ S := fun z hz ↦
      preimage_Icc_subset_of_isPreconnected_of_mem hS hx hy ⟨le_of_lt hz.1, le_of_lt hz.2⟩
    have hmid : (x.1 + y.1) / 2 ∈ Set.Icc a b :=
      ⟨by linarith [x.2.1, y.2.1], by linarith [x.2.2, y.2.2]⟩
    exact ⟨⟨(x.1 + y.1) / 2, hmid⟩,
      (isOpen_Ioo.preimage continuous_subtype_val).subset_interior_iff.mpr hsub
        ⟨by linarith, by linarith⟩⟩
  · have hsub : (Subtype.val ⁻¹' Set.Ioo y.1 x.1 : Set (Set.Icc a b)) ⊆ S := fun z hz ↦
      preimage_Icc_subset_of_isPreconnected_of_mem hS hy hx ⟨le_of_lt hz.1, le_of_lt hz.2⟩
    have hmid : (y.1 + x.1) / 2 ∈ Set.Icc a b :=
      ⟨by linarith [x.2.1, y.2.1], by linarith [x.2.2, y.2.2]⟩
    exact ⟨⟨(y.1 + x.1) / 2, hmid⟩,
      (isOpen_Ioo.preimage continuous_subtype_val).subset_interior_iff.mpr hsub
        ⟨by linarith, by linarith⟩⟩

private lemma preimage_Ioo_subset_of_isPreconnected_dense {a b : ℝ} {S : Set (Set.Icc a b)}
    (hS_conn : IsPreconnected S) (hS_dense : Dense S) :
    (Subtype.val ⁻¹' Set.Ioo a b : Set (Set.Icc a b)) ⊆ S := by
  intro z hz
  have hza : a < z.1 := hz.1
  have hzb : z.1 < b := hz.2
  have hU₁_ne : (Subtype.val ⁻¹' Set.Ioo a z.1 : Set (Set.Icc a b)).Nonempty :=
    ⟨⟨(a + z.1) / 2, by linarith, by linarith⟩, by dsimp; linarith, by dsimp; linarith⟩
  have hU₂_ne : (Subtype.val ⁻¹' Set.Ioo z.1 b : Set (Set.Icc a b)).Nonempty :=
    ⟨⟨(z.1 + b) / 2, by linarith, by linarith⟩, by dsimp; linarith, by dsimp; linarith⟩
  obtain ⟨x₁, hx₁_Ioo, hx₁_S⟩ :=
    hS_dense.inter_open_nonempty _ (isOpen_Ioo.preimage continuous_subtype_val) hU₁_ne
  obtain ⟨x₂, hx₂_Ioo, hx₂_S⟩ :=
    hS_dense.inter_open_nonempty _ (isOpen_Ioo.preimage continuous_subtype_val) hU₂_ne
  exact preimage_Icc_subset_of_isPreconnected_of_mem hS_conn hx₁_S hx₂_S
    ⟨hx₁_Ioo.2.le, hx₂_Ioo.1.le⟩

private lemma exists_two_periodicPts_in_open {a b : ℝ} (hab : a < b)
    {f : Set.Icc a b → Set.Icc a b} (hf_dense : Dense (Function.periodicPts f))
    {U : Set (Set.Icc a b)} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ p₁ p₂ : Set.Icc a b,
      p₁ ∈ U ∧ p₂ ∈ U ∧ p₁ ∈ Function.periodicPts f ∧ p₂ ∈ Function.periodicPts f ∧ p₁ ≠ p₂ := by
  obtain ⟨p₁, hp₁U, hp₁_per⟩ := hf_dense.inter_open_nonempty U hU hUne
  have hU'_ne : (U \ {p₁}).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h_empty
    have h_eq : U = {p₁} := Set.Subset.antisymm h_empty (Set.singleton_subset_iff.mpr hp₁U)
    exact noIsolated_Icc hab p₁ (h_eq ▸ hU)
  obtain ⟨p₂, ⟨hp₂U, hp₂_ne⟩, hp₂_per⟩ :=
    hf_dense.inter_open_nonempty (U \ {p₁}) (hU.sdiff isClosed_singleton) hU'_ne
  exact ⟨p₁, p₂, hp₁U, hp₂U, hp₁_per, hp₂_per, fun h ↦ hp₂_ne h.symm⟩

private lemma iterate_injOn_periodicPts {X : Type*} (f : X → X) (r : ℕ) :
    Set.InjOn (f^[r]) (Function.periodicPts f) := by
  rintro p₁ ⟨k₁, hk₁, hfix₁⟩ p₂ ⟨k₂, hk₂, hfix₂⟩ hreq
  let N : ℕ := (r + 1) * k₁ * k₂
  have hrN : r ≤ N := by
    have hk12 : 1 ≤ k₁ * k₂ := Nat.mul_pos hk₁ hk₂
    have hmul : r + 1 ≤ (r + 1) * (k₁ * k₂) := Nat.le_mul_of_pos_right (r + 1) hk12
    have hN : N = (r + 1) * (k₁ * k₂) := mul_assoc _ _ _
    omega
  have hp₁N : f^[N] p₁ = p₁ := by
    have hmul : N = k₁ * ((r + 1) * k₂) := by ring
    rw [hmul, Function.iterate_mul]
    exact Function.iterate_fixed hfix₁ ((r + 1) * k₂)
  have hp₂N : f^[N] p₂ = p₂ := by
    have hmul : N = k₂ * ((r + 1) * k₁) := by ring
    rw [hmul, Function.iterate_mul]
    exact Function.iterate_fixed hfix₂ ((r + 1) * k₁)
  calc
    p₁ = f^[N] p₁ := hp₁N.symm
    _ = f^[N - r + r] p₁ := by rw [Nat.sub_add_cancel hrN]
    _ = f^[N - r] (f^[r] p₁) := Function.iterate_add_apply f (N - r) r p₁
    _ = f^[N - r] (f^[r] p₂) := by rw [hreq]
    _ = f^[N - r + r] p₂ := (Function.iterate_add_apply f (N - r) r p₂).symm
    _ = f^[N] p₂ := by rw [Nat.sub_add_cancel hrN]
    _ = p₂ := hp₂N

private lemma interior_iterate_image_nonempty {a b : ℝ} (hab : a < b)
    {f : Set.Icc a b → Set.Icc a b} (hf_cont : Continuous f)
    (hf_dense : Dense (Function.periodicPts f)) {S : Set (Set.Icc a b)}
    (hS_conn : IsPreconnected S) (hS_int : (interior S).Nonempty) (r : ℕ) :
    (interior (f^[r] '' S)).Nonempty := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hp₁_per, hp₂_per, hp_ne⟩ :=
    exists_two_periodicPts_in_open hab hf_dense isOpen_interior hS_int
  have hconn : IsPreconnected (f^[r] '' S) :=
    hS_conn.image (f^[r]) (hf_cont.iterate r).continuousOn
  have hne : f^[r] p₁ ≠ f^[r] p₂ := fun heq ↦
    hp_ne (iterate_injOn_periodicPts f r hp₁_per hp₂_per heq)
  exact interior_nonempty_of_isPreconnected_of_nontrivial hconn
    ⟨p₁, interior_subset hp₁, rfl⟩ ⟨p₂, interior_subset hp₂, rfl⟩ hne

end IntervalTopologyHelpers

section TotallyTransitiveImpliesMixing

/-- If $f : [a, b] \to [a, b]$ ($a < b$) is continuous and every positive iterate $f^{[n]}$
($n \ge 1$) is topologically transitive, then $f$ is topologically mixing. -/
theorem isTopologicallyMixing_of_isTopologicallyTransitive_forall_iterate
    {a b : ℝ} (hab : a < b) {f : Set.Icc a b → Set.Icc a b}
    (hf_cont : Continuous f) (hf_tot : ∀ n : ℕ, 1 ≤ n → IsTopologicallyTransitive (f^[n])) :
    IsTopologicallyMixing f := by
  classical
  have hf_tr : IsTopologicallyTransitive f := by
    simpa only [Function.iterate_one] using hf_tot 1 le_rfl
  have hf_dense : Dense (Function.periodicPts f) :=
    dense_periodicPts_of_isTopologicallyTransitive_Icc hab hf_cont hf_tr
  rw [isTopologicallyMixing_iff]
  intro U V hU hUne hV hVne
  obtain ⟨u, v, huv, hau, hvb, hV_sub⟩ := exists_Ioo_subset_of_isOpen hab hV hVne
  obtain ⟨p, hpU, k, hk_pos, hkp⟩ := hf_dense.inter_open_nonempty U hU hUne
  have hU₁_ne : (Subtype.val ⁻¹' Set.Ioo a u : Set (Set.Icc a b)).Nonempty :=
    ⟨⟨(a + u) / 2, by linarith, by linarith⟩, by dsimp; linarith, by dsimp; linarith⟩
  obtain ⟨q₁, hq₁_Ioo, k₁, hk₁_pos, hk₁q₁⟩ := hf_dense.inter_open_nonempty _
    (isOpen_Ioo.preimage continuous_subtype_val) hU₁_ne
  have hU₂_ne : (Subtype.val ⁻¹' Set.Ioo v b : Set (Set.Icc a b)).Nonempty :=
    ⟨⟨(v + b) / 2, by linarith, by linarith⟩, by dsimp; linarith, by dsimp; linarith⟩
  obtain ⟨q₂, hq₂_Ioo, k₂, hk₂_pos, hk₂q₂⟩ := hf_dense.inter_open_nonempty _
    (isOpen_Ioo.preimage continuous_subtype_val) hU₂_ne
  let P : ℕ := k * k₁ * k₂
  have hP_pos : 0 < P := Nat.mul_pos (Nat.mul_pos hk_pos hk₁_pos) hk₂_pos
  let h : Set.Icc a b → Set.Icc a b := f^[P]
  have hh_cont : Continuous h := hf_cont.iterate P
  have hh_tr : IsTopologicallyTransitive h := hf_tot P hP_pos
  have hhp : h p = p := by
    have hmul : P = k * (k₁ * k₂) := mul_assoc _ _ _
    dsimp [h]
    rw [hmul, Function.iterate_mul]
    exact Function.iterate_fixed hkp (k₁ * k₂)
  have hhq₁ : h q₁ = q₁ := by
    have hmul : P = k₁ * (k * k₂) := by ring
    dsimp [h]
    rw [hmul, Function.iterate_mul]
    exact Function.iterate_fixed hk₁q₁ (k * k₂)
  have hhq₂ : h q₂ = q₂ := by
    have hmul : P = k₂ * (k * k₁) := by ring
    dsimp [h]
    rw [hmul, Function.iterate_mul]
    exact Function.iterate_fixed hk₂q₂ (k * k₁)
  obtain ⟨W_open, hW_open, hU_eq⟩ := isOpen_induced_iff.mp hU
  have hpW : p.1 ∈ W_open := by rw [← hU_eq] at hpU; exact hpU
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hW_open p.1 hpW
  let W₀ : Set (Set.Icc a b) := Subtype.val ⁻¹' Set.Ioo (p.1 - δ) (p.1 + δ)
  have hW₀_sub : W₀ ⊆ U := fun z hz ↦ by
    rw [← hU_eq]
    refine hδ_sub ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hW₀_open : IsOpen W₀ := isOpen_Ioo.preimage continuous_subtype_val
  have hpW₀ : p ∈ W₀ := ⟨by linarith, by linarith⟩
  have hW₀_conn : IsPreconnected W₀ := isPreconnected_preimage_Ioo
  let w₀ : Set.Icc a b := ⟨(u + v) / 2, by linarith, by linarith⟩
  have hw₀V : w₀ ∈ V := hV_sub ⟨by dsimp [w₀]; linarith, by dsimp [w₀]; linarith⟩
  have hq₁_le_w₀ : q₁.1 ≤ w₀.1 := by dsimp [w₀]; linarith [hq₁_Ioo.2]
  have hw₀_le_q₂ : w₀.1 ≤ q₂.1 := by dsimp [w₀]; linarith [hq₂_Ioo.1]
  have hper_r : ∀ r : Fin P, ∃ M : ℕ, ∀ m ≥ M, w₀ ∈ f^[m * P + r.1] '' U := by
    intro r
    let J : Set (Set.Icc a b) := f^[r.1] '' W₀
    have hJ_conn : IsPreconnected J := hW₀_conn.image _ (hf_cont.iterate r.1).continuousOn
    have hJ_int : (interior J).Nonempty :=
      interior_iterate_image_nonempty hab hf_cont hf_dense hW₀_conn
        (by rw [hW₀_open.interior_eq]; exact ⟨p, hpW₀⟩) r.1
    have hfrp_J : f^[r.1] p ∈ J := ⟨p, hpW₀, rfl⟩
    have hh_frp : h (f^[r.1] p) = f^[r.1] p := by
      dsimp [h]
      rw [← Function.iterate_add_apply, add_comm P r.1, Function.iterate_add_apply]
      change f^[r.1] (h p) = f^[r.1] p
      rw [hhp]
    let K : Set (Set.Icc a b) := ⋃ m : ℕ, h^[m] '' J
    have hK_conn : IsPreconnected K := by
      refine isPreconnected_iUnion (ι := ℕ) ?_ fun m ↦
        hJ_conn.image _ (hh_cont.iterate m).continuousOn
      exact ⟨f^[r.1] p, Set.mem_iInter.mpr fun m ↦
        ⟨f^[r.1] p, hfrp_J, Function.iterate_fixed hh_frp m⟩⟩
    have hK_dense : Dense K := by
      rw [dense_iff_inter_open]
      intro O hO hOne
      obtain ⟨m, y, ⟨x, hxJ, rfl⟩, hyO⟩ :=
        hh_tr (interior J) O isOpen_interior hJ_int hO hOne
      exact ⟨h^[m] x, hyO, Set.mem_iUnion.mpr ⟨m, x, interior_subset hxJ, rfl⟩⟩
    have hK_Ioo : (Subtype.val ⁻¹' Set.Ioo a b : Set (Set.Icc a b)) ⊆ K :=
      preimage_Ioo_subset_of_isPreconnected_dense hK_conn hK_dense
    have hq₁_K : q₁ ∈ K := hK_Ioo ⟨hq₁_Ioo.1, hq₁_Ioo.2.trans (huv.trans hvb)⟩
    have hq₂_K : q₂ ∈ K := hK_Ioo ⟨hau.trans (huv.trans hq₂_Ioo.1), hq₂_Ioo.2⟩
    obtain ⟨m₁, hm₁⟩ := Set.mem_iUnion.mp hq₁_K
    obtain ⟨m₂, hm₂⟩ := Set.mem_iUnion.mp hq₂_K
    refine ⟨max m₁ m₂, fun m hm ↦ ?_⟩
    have hq₁_m : q₁ ∈ h^[m] '' J := by
      obtain ⟨x₁, hx₁J, hx₁_eq⟩ := hm₁
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (le_max_left m₁ m₂) hm)
      refine ⟨x₁, hx₁J, ?_⟩
      rw [add_comm m₁ d, Function.iterate_add_apply, hx₁_eq]
      exact Function.iterate_fixed hhq₁ d
    have hq₂_m : q₂ ∈ h^[m] '' J := by
      obtain ⟨x₂, hx₂J, hx₂_eq⟩ := hm₂
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (le_max_right m₁ m₂) hm)
      refine ⟨x₂, hx₂J, ?_⟩
      rw [add_comm m₂ d, Function.iterate_add_apply, hx₂_eq]
      exact Function.iterate_fixed hhq₂ d
    have hm_conn : IsPreconnected (h^[m] '' J) :=
      hJ_conn.image _ (hh_cont.iterate m).continuousOn
    have hw₀_hm : w₀ ∈ h^[m] '' J :=
      preimage_Icc_subset_of_isPreconnected_of_mem hm_conn hq₁_m hq₂_m
        ⟨hq₁_le_w₀, hw₀_le_q₂⟩
    obtain ⟨y, ⟨x, hxW₀, rfl⟩, hy_eq⟩ := hw₀_hm
    refine ⟨x, hW₀_sub hxW₀, ?_⟩
    rw [← hy_eq]
    dsimp [h]
    rw [← Function.iterate_mul, ← Function.iterate_add_apply, mul_comm P m]
  let M_fn : Fin P → ℕ := fun r ↦ Classical.choose (hper_r r)
  have hM_fn : ∀ r : Fin P, ∀ m ≥ M_fn r, w₀ ∈ f^[m * P + r.1] '' U :=
    fun r ↦ Classical.choose_spec (hper_r r)
  let M : ℕ := Finset.univ.sup M_fn
  refine ⟨P * M, fun n hn ↦ ?_⟩
  let r : Fin P := ⟨n % P, Nat.mod_lt n hP_pos⟩
  have hm_ge : M_fn r ≤ n / P :=
    le_trans (Finset.le_sup (Finset.mem_univ r)) ((Nat.le_div_iff_mul_le hP_pos).mpr
      (by simpa [mul_comm] using hn))
  have hmem := hM_fn r (n / P) hm_ge
  have hdecomp : n / P * P + r.1 = n := by
    dsimp [r]; rw [mul_comm, Nat.div_add_mod]
  rw [hdecomp] at hmem
  exact ⟨w₀, hmem, hw₀V⟩

end TotallyTransitiveImpliesMixing

section PointTransitiveAndOmegaLimits

private lemma exists_isTransitivePoint_Icc {a b : ℝ} (hab : a < b)
    {f : Set.Icc a b → Set.Icc a b} (hf_cont : Continuous f)
    (hf_tr : IsTopologicallyTransitive f) :
    ∃ x₀ : Set.Icc a b, IsTransitivePoint f x₀ := by
  have : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.mpr hab.le⟩⟩
  let B := {U : Set (Set.Icc a b) |
    U ∈ TopologicalSpace.countableBasis (Set.Icc a b) ∧ U.Nonempty}
  have hB : B.Countable :=
    (TopologicalSpace.countable_countableBasis (Set.Icc a b)).mono fun _ hu ↦ hu.1
  have : Countable B := hB.to_subtype
  have hres : (⋂ u : B, ⋃ n : ℕ, f^[n] ⁻¹' u.1) ∈ residual (Set.Icc a b) := by
    refine countable_iInter_mem.mpr fun u ↦ residual_of_dense_open
      (isOpen_iUnion fun n ↦
        ((TopologicalSpace.isBasis_countableBasis (Set.Icc a b)).isOpen u.2.1).preimage
          (hf_cont.iterate n))
      ((TopologicalSpace.isBasis_countableBasis (Set.Icc a b)).dense_iff.mpr fun V hV hVne ↦ ?_)
    obtain ⟨n, y, hyV, hyb⟩ := (isTopologicallyTransitive_iff_preimage.mp hf_tr) V u.1
      ((TopologicalSpace.isBasis_countableBasis (Set.Icc a b)).isOpen hV) hVne
      ((TopologicalSpace.isBasis_countableBasis (Set.Icc a b)).isOpen u.2.1) u.2.2
    exact ⟨y, hyV, Set.mem_iUnion.mpr ⟨n, hyb⟩⟩
  obtain ⟨x₀, hx₀⟩ := (dense_of_mem_residual hres).nonempty
  refine ⟨x₀, isTransitivePoint_iff.mpr
    ((TopologicalSpace.isBasis_countableBasis (Set.Icc a b)).dense_iff.mpr fun U hU hUne ↦ ?_)⟩
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx₀ ⟨U, hU, hUne⟩)
  exact ⟨f^[n] x₀, hn, ⟨n, rfl⟩⟩

private lemma eventually_mem_open_of_isTransitivePoint {a b : ℝ} (hab : a < b)
    {f : Set.Icc a b → Set.Icc a b} {x₀ : Set.Icc a b} (hx₀ : IsTransitivePoint f x₀)
    {U : Set (Set.Icc a b)} (hU : IsOpen U) (hUne : U.Nonempty) (N : ℕ) :
    ∃ n ≥ N, f^[n] x₀ ∈ U := by
  let S : Finset (Set.Icc a b) := (Finset.range N).image fun i ↦ f^[i] x₀
  have hne : (U \ (S : Set (Set.Icc a b))).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h_empty
    obtain ⟨u, v, huv, hau, hvb, hU_sub⟩ := exists_Ioo_subset_of_isOpen hab hU hUne
    have hinf : (Set.Ioo u v).Infinite := Set.Ioo_infinite huv
    refine hinf ((S.finite_toSet.image Subtype.val).subset fun t ht ↦ ?_)
    have ht_Icc : t ∈ Set.Icc a b := ⟨hau.le.trans ht.1.le, ht.2.le.trans hvb.le⟩
    exact ⟨⟨t, ht_Icc⟩, Finset.mem_coe.mpr (h_empty (hU_sub ht)), rfl⟩
  obtain ⟨_, ⟨hyU, hyS⟩, n, rfl⟩ :=
    (isTransitivePoint_iff.mp hx₀).inter_open_nonempty _ (hU.sdiff S.finite_toSet.isClosed) hne
  refine ⟨n, ?_, hyU⟩
  by_contra hlt
  exact hyS (Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨n, Finset.mem_range.mpr (Nat.lt_of_not_ge hlt), rfl⟩))

private lemma isTopologicallyTransitive_of_isTransitivePoint_Icc {a b : ℝ} (hab : a < b)
    {g : Set.Icc a b → Set.Icc a b} {x₀ : Set.Icc a b} (hx₀ : IsTransitivePoint g x₀) :
    IsTopologicallyTransitive g := by
  intro U V hU hUne hV hVne
  obtain ⟨_, hxU, m₁, rfl⟩ := (isTransitivePoint_iff.mp hx₀).inter_open_nonempty U hU hUne
  obtain ⟨m₂, hm₂, hxV⟩ := eventually_mem_open_of_isTransitivePoint hab hx₀ hV hVne (m₁ + 1)
  refine ⟨m₂ - m₁, g^[m₂] x₀, ⟨g^[m₁] x₀, hxU, ?_⟩, hxV⟩
  rw [← Function.iterate_add_apply g, Nat.sub_add_cancel (by omega)]

private lemma surjective_of_isTopologicallyTransitive_Icc {a b : ℝ} (hab : a < b)
    {f : Set.Icc a b → Set.Icc a b} (hf_cont : Continuous f)
    (hf_tr : IsTopologicallyTransitive f) :
    Function.Surjective f := by
  have hf_dense : Dense (Function.periodicPts f) :=
    dense_periodicPts_of_isTopologicallyTransitive_Icc hab hf_cont hf_tr
  have hsub : Function.periodicPts f ⊆ Set.range f := by
    rintro p ⟨k, hk, hfix⟩
    exact ⟨f^[k - 1] p, by
      rw [← Function.iterate_succ_apply' f (k - 1) p, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hk, hfix]⟩
  rw [← Set.range_eq_univ]
  exact (isCompact_range hf_cont).isClosed.closure_eq ▸ (hf_dense.mono hsub).closure_eq

private lemma closed_mapsTo_eq_univ_of_interior_nonempty {X : Type*} [TopologicalSpace X]
    {f : X → X} (hf_tr : IsTopologicallyTransitive f) {Z : Set X} (hZ_closed : IsClosed Z)
    (hZ_maps : Set.MapsTo f Z Z) (hZ_int : (interior Z).Nonempty) :
    Z = Set.univ := by
  by_contra hne
  have hcompl_ne : Zᶜ.Nonempty := Set.nonempty_compl.mpr hne
  obtain ⟨n, y, ⟨x, hx_int, rfl⟩, hyc⟩ :=
    hf_tr (interior Z) Zᶜ isOpen_interior hZ_int hZ_closed.isOpen_compl hcompl_ne
  exact hyc ((hZ_maps.iterate n) (interior_subset hx_int))

private lemma exists_inter_interior_nonempty_of_biUnion_closed {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {F : ι → Set X} (hF : ∀ i ∈ s, IsClosed (F i)) {U : Set X} (hU : IsOpen U)
    (hUne : U.Nonempty) (hcov : U ⊆ ⋃ i ∈ s, F i) :
    ∃ i ∈ s, (U ∩ interior (F i)).Nonempty := by
  classical
  induction s using Finset.induction generalizing U with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_false, Set.iUnion_empty, Set.subset_empty_iff]
      at hcov
    exact absurd hcov hUne.ne_empty
  | @insert a s ha ih =>
    by_cases h_hit : (U ∩ interior (F a)).Nonempty
    · exact ⟨a, Finset.mem_insert_self a s, h_hit⟩
    · rw [Set.not_nonempty_iff_eq_empty] at h_hit
      let U' : Set X := U \ F a
      have hU'_open : IsOpen U' := hU.sdiff (hF a (Finset.mem_insert_self a s))
      have hU'_ne : U'.Nonempty := by
        by_contra hU'_empty
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hU'_empty
        have hU_sub : U ⊆ interior (F a) := hU.subset_interior_iff.mpr hU'_empty
        have h_inter : U ∩ interior (F a) = U := Set.inter_eq_left.mpr hU_sub
        rw [h_inter] at h_hit
        exact hUne.ne_empty h_hit
      have hU'_cov : U' ⊆ ⋃ i ∈ s, F i := fun x ⟨hxU, hxFa⟩ ↦ by
        have hx_in := hcov hxU
        simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, Set.mem_union] at hx_in
        exact hx_in.resolve_left hxFa
      obtain ⟨i, his, hi_hit⟩ :=
        ih (fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)) hU'_open hU'_ne hU'_cov
      obtain ⟨y, ⟨hyU, _⟩, hy_int⟩ := hi_hit
      exact ⟨i, Finset.mem_insert_of_mem his, y, hyU, hy_int⟩

private def orbitTail {X : Type*} (f : X → X) (x₀ : X) (k j N : ℕ) : Set X :=
  { y : X | ∃ m ≥ N, f^[m * k + j] x₀ = y }

private def phaseOmega {X : Type*} [TopologicalSpace X] (f : X → X) (x₀ : X) (k j : ℕ) :
    Set X :=
  ⋂ N : ℕ, closure (orbitTail f x₀ k j N)

private lemma isClosed_phaseOmega {X : Type*} [TopologicalSpace X] (f : X → X) (x₀ : X)
    (k j : ℕ) : IsClosed (phaseOmega f x₀ k j) :=
  isClosed_iInter fun _ ↦ isClosed_closure

private lemma phaseOmega_add_self {X : Type*} [TopologicalSpace X] (f : X → X) (x₀ : X)
    (k j : ℕ) : phaseOmega f x₀ k (j + k) = phaseOmega f x₀ k j := by
  have htail : ∀ N : ℕ, orbitTail f x₀ k (j + k) N = orbitTail f x₀ k j (N + 1) := by
    intro N
    ext y
    simp only [orbitTail, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨m, hm, rfl⟩
      refine ⟨m + 1, by omega, ?_⟩
      rw [show (m + 1) * k + j = m * k + (j + k) by ring]
    · rintro ⟨m, hm, rfl⟩
      refine ⟨m - 1, by omega, ?_⟩
      have hm1 : 1 ≤ m := by omega
      rw [show m * k + j = (m - 1) * k + (j + k) by
        calc m * k + j = ((m - 1) + 1) * k + j := by rw [Nat.sub_add_cancel hm1]
          _ = (m - 1) * k + (j + k) := by ring]
  apply Set.Subset.antisymm
  · refine Set.subset_iInter fun N ↦ ?_
    rcases N with _ | N
    · have hsub : orbitTail f x₀ k (j + k) 0 ⊆ orbitTail f x₀ k j 0 := by
        rw [htail 0]
        exact fun y ⟨m, hm, hy⟩ ↦ ⟨m, Nat.zero_le m, hy⟩
      exact Set.Subset.trans (Set.iInter_subset _ 0) (closure_mono hsub)
    · rw [← htail N]
      exact Set.iInter_subset _ N
  · refine Set.subset_iInter fun N ↦ ?_
    rw [htail N]
    exact Set.iInter_subset _ (N + 1)

private lemma phaseOmega_mod {X : Type*} [TopologicalSpace X] (f : X → X) (x₀ : X)
    {k : ℕ} (hk : 0 < k) (j : ℕ) : phaseOmega f x₀ k j = phaseOmega f x₀ k (j % k) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j < k
    · rw [Nat.mod_eq_of_lt hj]
    · have hkj : k ≤ j := not_lt.mp hj
      calc
        phaseOmega f x₀ k j = phaseOmega f x₀ k ((j - k) + k) := by rw [Nat.sub_add_cancel hkj]
        _ = phaseOmega f x₀ k (j - k) := phaseOmega_add_self f x₀ k (j - k)
        _ = phaseOmega f x₀ k ((j - k) % k) := ih (j - k) (Nat.sub_lt (lt_of_lt_of_le hk hkj) hk)
        _ = phaseOmega f x₀ k (j % k) := by rw [Nat.mod_eq_sub_mod hkj]

private lemma image_phaseOmega {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {f : X → X} (hf_cont : Continuous f) (x₀ : X) (k j : ℕ) :
    f '' phaseOmega f x₀ k j = phaseOmega f x₀ k (j + 1) := by
  have himg_tail : ∀ N : ℕ, f '' orbitTail f x₀ k j N = orbitTail f x₀ k (j + 1) N := by
    intro N
    ext y
    simp only [orbitTail, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      refine ⟨m, hm, ?_⟩
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
    · rintro ⟨m, hm, rfl⟩
      refine ⟨f^[m * k + j] x₀, ⟨m, hm, rfl⟩, ?_⟩
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine Set.mem_iInter.mpr fun N ↦ ?_
    have hxN : x ∈ closure (orbitTail f x₀ k j N) := Set.mem_iInter.mp hx N
    have hfx : f x ∈ f '' closure (orbitTail f x₀ k j N) := ⟨x, hxN, rfl⟩
    have hsub := image_closure_subset_closure_image hf_cont hfx
    rwa [himg_tail N] at hsub
  · intro z hz
    let K : ℕ → Set X := fun N ↦ f ⁻¹' {z} ∩ closure (orbitTail f x₀ k j N)
    have hK_closed : ∀ N : ℕ, IsClosed (K N) := fun N ↦
      (isClosed_singleton.preimage hf_cont).inter isClosed_closure
    have hK_step : ∀ N : ℕ, K (N + 1) ⊆ K N := fun N w ⟨hwz, hwcl⟩ ↦
      ⟨hwz, closure_mono (by rintro _ ⟨m, hm, rfl⟩; exact ⟨m, by omega, rfl⟩) hwcl⟩
    have hK_ne : ∀ N : ℕ, (K N).Nonempty := fun N ↦ by
      have hzN : z ∈ closure (orbitTail f x₀ k (j + 1) N) := Set.mem_iInter.mp hz N
      have hcl_compact : IsCompact (closure (orbitTail f x₀ k j N)) :=
        isClosed_closure.isCompact
      have himg_closed : IsClosed (f '' closure (orbitTail f x₀ k j N)) :=
        (hcl_compact.image hf_cont).isClosed
      have htail_sub : orbitTail f x₀ k (j + 1) N ⊆ f '' closure (orbitTail f x₀ k j N) := by
        rw [← himg_tail N]
        exact Set.image_mono subset_closure
      have hz_img : z ∈ f '' closure (orbitTail f x₀ k j N) :=
        closure_minimal htail_sub himg_closed hzN
      obtain ⟨w, hw_cl, hwz⟩ := hz_img
      exact ⟨w, hwz, hw_cl⟩
    obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hK_step
      hK_ne (hK_closed 0).isCompact hK_closed
    refine ⟨w, Set.mem_iInter.mpr fun N ↦ (Set.mem_iInter.mp hw N).2, ?_⟩
    exact (Set.mem_iInter.mp hw 0).1

private lemma iterate_image_phaseOmega {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {f : X → X} (hf_cont : Continuous f) (x₀ : X) (k j n : ℕ) :
    f^[n] '' phaseOmega f x₀ k j = phaseOmega f x₀ k (j + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ', Set.image_comp, ih, image_phaseOmega hf_cont, Nat.add_assoc]

private lemma iUnion_phaseOmega_eq_univ {a b : ℝ} (hab : a < b)
    {f : Set.Icc a b → Set.Icc a b} {x₀ : Set.Icc a b} (hx₀ : IsTransitivePoint f x₀)
    {k : ℕ} (hk : 0 < k) :
    (⋃ j : Fin k, phaseOmega f x₀ k j.1) = Set.univ := by
  ext y
  refine ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ ?_⟩
  by_contra hy_not
  simp only [Set.mem_iUnion, not_exists] at hy_not
  have hN_fn : ∀ j : Fin k, ∃ N : ℕ, y ∉ closure (orbitTail f x₀ k j.1 N) := fun j ↦ by
    have := hy_not j
    simpa only [phaseOmega, Set.mem_iInter, not_forall] using this
  let N_fn : Fin k → ℕ := fun j ↦ Classical.choose (hN_fn j)
  have hN_spec : ∀ j : Fin k, y ∉ closure (orbitTail f x₀ k j.1 (N_fn j)) :=
    fun j ↦ Classical.choose_spec (hN_fn j)
  let U : Set (Set.Icc a b) := ⋂ j : Fin k, (closure (orbitTail f x₀ k j.1 (N_fn j)))ᶜ
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun j ↦ isClosed_closure.isOpen_compl
  have hyU : y ∈ U := Set.mem_iInter.mpr fun j ↦ hN_spec j
  let N : ℕ := Finset.univ.sup N_fn
  obtain ⟨n, hn, hfnU⟩ :=
    eventually_mem_open_of_isTransitivePoint hab hx₀ hU_open ⟨y, hyU⟩ (N * k)
  let j : Fin k := ⟨n % k, Nat.mod_lt n hk⟩
  have hm_ge : N_fn j ≤ n / k :=
    le_trans (Finset.le_sup (Finset.mem_univ j)) ((Nat.le_div_iff_mul_le hk).mpr hn)
  have hmem_tail : f^[n] x₀ ∈ orbitTail f x₀ k j.1 (N_fn j) := by
    refine ⟨n / k, hm_ge, ?_⟩
    dsimp [j]
    rw [mul_comm (n / k) k, Nat.div_add_mod]
  exact (Set.mem_iInter.mp hfnU j) (subset_closure hmem_tail)

private lemma phaseOmega_zero_ne_univ {a b : ℝ} (hab : a < b)
    {f : Set.Icc a b → Set.Icc a b} {x₀ : Set.Icc a b} {k : ℕ}
    (hnot : ¬ IsTopologicallyTransitive (f^[k])) :
    phaseOmega f x₀ k 0 ≠ Set.univ := by
  intro heq
  apply hnot
  refine isTopologicallyTransitive_of_isTransitivePoint_Icc hab (x₀ := x₀) ?_
  rw [isTransitivePoint_iff, Dense]
  intro y
  have hy : y ∈ closure (orbitTail f x₀ k 0 0) :=
    Set.mem_iInter.mp (heq.symm ▸ Set.mem_univ y) 0
  have htail_eq : orbitTail f x₀ k 0 0 = Set.range fun m : ℕ ↦ (f^[k])^[m] x₀ := by
    ext z
    simp only [orbitTail, add_zero, Nat.zero_le, true_and, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨m, by rw [← Function.iterate_mul, mul_comm]⟩
    · rintro ⟨m, rfl⟩
      exact ⟨m, by rw [← Function.iterate_mul, mul_comm]⟩
  rwa [htail_eq] at hy

private lemma phaseOmega_eq_of_inter_interior_nonempty {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {f : X → X} (hf_cont : Continuous f) (x₀ : X)
    {k : ℕ} {i j : ℕ}
    (hinter : (interior (phaseOmega f x₀ k i) ∩ interior (phaseOmega f x₀ k j)).Nonempty) :
    phaseOmega f x₀ k i = phaseOmega f x₀ k j := by
  have hsub : ∀ p q : ℕ,
      (interior (phaseOmega f x₀ k p) ∩ interior (phaseOmega f x₀ k q)).Nonempty →
      phaseOmega f x₀ k p ⊆ phaseOmega f x₀ k q := by
    intro p q ⟨z, hz_p, hz_q⟩
    let U : Set X := interior (phaseOmega f x₀ k p) ∩ interior (phaseOmega f x₀ k q)
    have hU_open : IsOpen U := isOpen_interior.inter isOpen_interior
    have hzU : z ∈ U := ⟨hz_p, hz_q⟩
    have hz_cl : z ∈ closure (orbitTail f x₀ k p 0) :=
      Set.mem_iInter.mp (interior_subset hz_p) 0
    obtain ⟨y, hyU, hy_tail⟩ := mem_closure_iff.mp hz_cl U hU_open hzU
    obtain ⟨m₀, _, rfl⟩ := hy_tail
    have hy_q : f^[m₀ * k + p] x₀ ∈ phaseOmega f x₀ k q := interior_subset hyU.2
    have hfk_maps : Set.MapsTo (f^[k]) (phaseOmega f x₀ k q) (phaseOmega f x₀ k q) := by
      intro w hw
      have hmem : f^[k] w ∈ f^[k] '' phaseOmega f x₀ k q := ⟨w, hw, rfl⟩
      rwa [iterate_image_phaseOmega hf_cont, phaseOmega_add_self] at hmem
    have htail_sub : orbitTail f x₀ k p m₀ ⊆ phaseOmega f x₀ k q := by
      rintro _ ⟨m, hm, rfl⟩
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
      have hpow : f^[(m₀ + t) * k + p] x₀ = (f^[k])^[t] (f^[m₀ * k + p] x₀) := by
        rw [← Function.iterate_mul, ← Function.iterate_add_apply,
          show k * t + (m₀ * k + p) = (m₀ + t) * k + p by ring]
      rw [hpow]
      exact (hfk_maps.iterate t) hy_q
    refine Set.Subset.trans (Set.iInter_subset _ m₀) ?_
    exact closure_minimal htail_sub (isClosed_phaseOmega f x₀ k q)
  exact Set.Subset.antisymm (hsub i j hinter)
    (hsub j i (by rwa [Set.inter_comm]))

end PointTransitiveAndOmegaLimits

section FiniteIntervalComponents

private noncomputable def leftEnd {a b : ℝ} (K : Set (Set.Icc a b)) : ℝ :=
  sInf (Subtype.val '' K)

private noncomputable def rightEnd {a b : ℝ} (K : Set (Set.Icc a b)) : ℝ :=
  sSup (Subtype.val '' K)

private lemma eq_preimage_Icc_of_isClosed_isPreconnected {a b : ℝ} (hab : a < b)
    {K : Set (Set.Icc a b)} (hK_closed : IsClosed K) (hK_conn : IsPreconnected K)
    (hK_int : (interior K).Nonempty) :
    a ≤ leftEnd K ∧ leftEnd K < rightEnd K ∧ rightEnd K ≤ b ∧
      K = Subtype.val ⁻¹' Set.Icc (leftEnd K) (rightEnd K) := by
  let S : Set ℝ := Subtype.val '' K
  have hS_closed : IsClosed S :=
    (hK_closed.isCompact.image continuous_subtype_val).isClosed
  have hS_conn : IsPreconnected S := hK_conn.image Subtype.val continuous_subtype_val.continuousOn
  obtain ⟨u, v, huv, hau, hvb, hsub⟩ := exists_Ioo_subset_of_isOpen hab isOpen_interior hK_int
  let x₁ : Set.Icc a b := ⟨(2 * u + v) / 3, by linarith, by linarith⟩
  let x₂ : Set.Icc a b := ⟨(u + 2 * v) / 3, by linarith, by linarith⟩
  have hx₁_S : x₁.1 ∈ S := ⟨x₁, interior_subset (hsub ⟨by dsimp [x₁]; linarith,
    by dsimp [x₁]; linarith⟩), rfl⟩
  have hx₂_S : x₂.1 ∈ S := ⟨x₂, interior_subset (hsub ⟨by dsimp [x₂]; linarith,
    by dsimp [x₂]; linarith⟩), rfl⟩
  have hS_ne : S.Nonempty := ⟨x₁.1, hx₁_S⟩
  have hS_bddL : BddBelow S := ⟨a, fun _ hw ↦ let ⟨w, _, heq⟩ := hw; heq ▸ w.2.1⟩
  have hS_bddU : BddAbove S := ⟨b, fun _ hw ↦ let ⟨w, _, heq⟩ := hw; heq ▸ w.2.2⟩
  have hleft_mem : leftEnd K ∈ S := hS_closed.csInf_mem hS_ne hS_bddL
  have hright_mem : rightEnd K ∈ S := hS_closed.csSup_mem hS_ne hS_bddU
  have ha_le : a ≤ leftEnd K := le_csInf hS_ne fun _ hw ↦ let ⟨w, _, heq⟩ := hw; heq ▸ w.2.1
  have hle_b : rightEnd K ≤ b := csSup_le hS_ne fun _ hw ↦ let ⟨w, _, heq⟩ := hw; heq ▸ w.2.2
  have hlt : leftEnd K < rightEnd K := by
    have h1 : leftEnd K ≤ x₁.1 := csInf_le hS_bddL hx₁_S
    have h2 : x₂.1 ≤ rightEnd K := le_csSup hS_bddU hx₂_S
    have h12 : x₁.1 < x₂.1 := by dsimp [x₁, x₂]; linarith
    linarith
  have hS_eq : S = Set.Icc (leftEnd K) (rightEnd K) := by
    refine Set.Subset.antisymm (fun t ht ↦ ⟨csInf_le hS_bddL ht, le_csSup hS_bddU ht⟩) ?_
    exact hS_conn.Icc_subset hleft_mem hright_mem
  refine ⟨ha_le, hlt, hle_b, ?_⟩
  ext z
  constructor
  · intro hz
    have hzS : z.1 ∈ S := ⟨z, hz, rfl⟩
    rwa [hS_eq] at hzS
  · intro hz
    change z.1 ∈ Set.Icc (leftEnd K) (rightEnd K) at hz
    rw [← hS_eq] at hz
    obtain ⟨w, hwK, hwz⟩ := hz
    exact (Subtype.ext hwz : w = z) ▸ hwK

private def unionComps {X : Type*} [TopologicalSpace X] (W : Set X) : Set (Set X) :=
  { K : Set X | ∃ x ∈ W, K = connectedComponentIn W x }

private lemma unionComps_mem_props {a b : ℝ} {m : ℕ} {F : Fin m → Set (Set.Icc a b)}
    (hF_closed : ∀ i : Fin m, IsClosed (F i))
    (hF_conn : ∀ i : Fin m, IsPreconnected (F i))
    (hF_int : ∀ i : Fin m, (interior (F i)).Nonempty)
    {W : Set (Set.Icc a b)} (hW : W = ⋃ i : Fin m, F i)
    {K : Set (Set.Icc a b)} (hK : K ∈ unionComps W) :
    IsClosed K ∧ IsPreconnected K ∧ (interior K).Nonempty ∧ K ⊆ W := by
  classical
  obtain ⟨x, hxW, rfl⟩ := hK
  have hK_sub : connectedComponentIn W x ⊆ W := connectedComponentIn_subset W x
  have hK_conn : IsPreconnected (connectedComponentIn W x) := isPreconnected_connectedComponentIn
  let S : Finset (Fin m) := Finset.univ.filter fun i ↦ (F i ∩ connectedComponentIn W x).Nonempty
  have hK_eq : connectedComponentIn W x = ⋃ i ∈ S, F i := by
    apply Set.Subset.antisymm
    · intro y hyK
      have hyW : y ∈ W := hK_sub hyK
      rw [hW] at hyW
      obtain ⟨i, hyFi⟩ := Set.mem_iUnion.mp hyW
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ i, y, hyFi, hyK⟩) hyFi
    · intro y hyU
      obtain ⟨i, hiS, hyFi⟩ := Set.mem_iUnion₂.mp hyU
      obtain ⟨w, hwFi, hwK⟩ := (Finset.mem_filter.mp hiS).2
      rw [connectedComponentIn_eq hwK]
      have hFi_sub : F i ⊆ W := by rw [hW]; exact Set.subset_iUnion F i
      exact (hF_conn i).subset_connectedComponentIn hwFi hFi_sub hyFi
  have hK_closed : IsClosed (connectedComponentIn W x) := by
    rw [hK_eq]
    exact isClosed_biUnion_finset fun i _ ↦ hF_closed i
  have hK_int : (interior (connectedComponentIn W x)).Nonempty := by
    have hxW' : x ∈ W := hxW
    rw [hW] at hxW'
    obtain ⟨i, hxFi⟩ := Set.mem_iUnion.mp hxW'
    have hFi_sub : F i ⊆ connectedComponentIn W x :=
      (hF_conn i).subset_connectedComponentIn hxFi (by rw [hW]; exact Set.subset_iUnion F i)
    exact (hF_int i).mono (interior_mono hFi_sub)
  exact ⟨hK_closed, hK_conn, hK_int, hK_sub⟩

private lemma unionComps_finite {a b : ℝ} {m : ℕ} {F : Fin m → Set (Set.Icc a b)}
    (hF_conn : ∀ i : Fin m, IsPreconnected (F i))
    (hF_ne : ∀ i : Fin m, (F i).Nonempty)
    {W : Set (Set.Icc a b)} (hW : W = ⋃ i : Fin m, F i) :
    (unionComps W).Finite := by
  have hex : ∀ K : unionComps W, ∃ i : Fin m, F i ⊆ K.1 := by
    rintro ⟨K, x, hxW, rfl⟩
    have hxW' : x ∈ W := hxW
    rw [hW] at hxW'
    obtain ⟨i, hxFi⟩ := Set.mem_iUnion.mp hxW'
    exact ⟨i, (hF_conn i).subset_connectedComponentIn hxFi
      (by rw [hW]; exact Set.subset_iUnion F i)⟩
  let pick : unionComps W → Fin m := fun K ↦ Classical.choose (hex K)
  have hpick : Function.Injective pick := by
    intro ⟨K₁, x₁, hx₁, hK₁⟩ ⟨K₂, x₂, hx₂, hK₂⟩ heq
    have h1 : F (pick ⟨K₁, x₁, hx₁, hK₁⟩) ⊆ K₁ :=
      Classical.choose_spec (hex ⟨K₁, x₁, hx₁, hK₁⟩)
    have h2 : F (pick ⟨K₂, x₂, hx₂, hK₂⟩) ⊆ K₂ :=
      Classical.choose_spec (hex ⟨K₂, x₂, hx₂, hK₂⟩)
    rw [← heq] at h2
    obtain ⟨y, hy⟩ := hF_ne (pick ⟨K₁, x₁, hx₁, hK₁⟩)
    have hy1 : y ∈ connectedComponentIn W x₁ := hK₁ ▸ h1 hy
    have hy2 : y ∈ connectedComponentIn W x₂ := hK₂ ▸ h2 hy
    subst hK₁ hK₂
    exact Subtype.ext ((connectedComponentIn_eq hy1).trans (connectedComponentIn_eq hy2).symm)
  exact Set.finite_coe_iff.mp (Finite.of_injective pick hpick)

private lemma unionComps_disjoint {X : Type*} [TopologicalSpace X] {W : Set X}
    {K₁ K₂ : Set X} (hK₁ : K₁ ∈ unionComps W) (hK₂ : K₂ ∈ unionComps W) (hne : K₁ ≠ K₂) :
    Disjoint K₁ K₂ := by
  obtain ⟨x₁, _, rfl⟩ := hK₁
  obtain ⟨x₂, _, rfl⟩ := hK₂
  rw [Set.disjoint_left]
  intro y hy1 hy2
  apply hne
  exact (connectedComponentIn_eq hy1).trans (connectedComponentIn_eq hy2).symm

private lemma subset_unionComps_of_isPreconnected {X : Type*} [TopologicalSpace X] {W S : Set X}
    (hSne : S.Nonempty) (hS_conn : IsPreconnected S) (hSW : S ⊆ W) :
    ∃ K ∈ unionComps W, S ⊆ K := by
  obtain ⟨x, hxS⟩ := hSne
  exact ⟨connectedComponentIn W x, ⟨x, hSW hxS, rfl⟩,
    hS_conn.subset_connectedComponentIn hxS hSW⟩

private lemma perm_pathGraph_of_adj {T : ℕ} (hT : 2 ≤ T) (σ : Equiv.Perm (Fin T))
    (hnoFix : ∀ i : Fin T, σ i ≠ i)
    (hadj : ∀ i : ℕ, (hi : i + 1 < T) →
      (σ ⟨i, Nat.lt_of_succ_lt hi⟩).1 + 1 = (σ ⟨i + 1, hi⟩).1 ∨
      (σ ⟨i + 1, hi⟩).1 + 1 = (σ ⟨i, Nat.lt_of_succ_lt hi⟩).1) :
    (σ ⟨0, by omega⟩).1 = T - 1 ∧ (σ ⟨T - 1, by omega⟩).1 = 0 := by
  let j₀ : Fin T := σ.symm ⟨0, by omega⟩
  have hj₀_spec : σ j₀ = ⟨0, by omega⟩ := σ.apply_symm_apply _
  have hj₀_ltT : j₀.1 < T := j₀.2
  have hj₀_bd : j₀.1 = 0 ∨ j₀.1 = T - 1 := by
    by_contra hmid
    have hj₀_lt : j₀.1 + 1 < T := by omega
    have hL := hadj (j₀.1 - 1) (by omega)
    have hR := hadj j₀.1 hj₀_lt
    have hL_eq : ∀ h, (σ ⟨j₀.1 - 1 + 1, h⟩).1 = 0 := fun h ↦ by
      have : (⟨j₀.1 - 1 + 1, h⟩ : Fin T) = j₀ := Fin.ext (by dsimp; omega)
      rw [this, hj₀_spec]
    have hR_eq : ∀ h, (σ ⟨j₀.1, h⟩).1 = 0 := fun h ↦ by
      have : (⟨j₀.1, h⟩ : Fin T) = j₀ := Fin.ext rfl
      rw [this, hj₀_spec]
    have hL1 : (σ ⟨j₀.1 - 1, by omega⟩).1 = 1 := by
      rcases hL with h | h
      · rw [hL_eq _] at h; omega
      · rw [hL_eq _] at h; omega
    have hR1 : (σ ⟨j₀.1 + 1, hj₀_lt⟩).1 = 1 := by
      rcases hR with h | h
      · rw [hR_eq _] at h; omega
      · rw [hR_eq _] at h; omega
    have hinj : (⟨j₀.1 - 1, by omega⟩ : Fin T) = ⟨j₀.1 + 1, hj₀_lt⟩ :=
      σ.injective (Fin.ext (hL1.trans hR1.symm))
    have hval := congrArg Fin.val hinj
    dsimp at hval
    omega
  have hσ_last : (σ ⟨T - 1, by omega⟩).1 = 0 := by
    rcases hj₀_bd with hj0 | hjT
    · exact absurd ((congrArg σ (Fin.ext hj0.symm)).trans hj₀_spec) (hnoFix ⟨0, by omega⟩)
    · rw [congrArg σ (Fin.ext hjT.symm), hj₀_spec]
  let j₁ : Fin T := σ.symm ⟨T - 1, by omega⟩
  have hj₁_spec : σ j₁ = ⟨T - 1, by omega⟩ := σ.apply_symm_apply _
  have hj₁_ltT : j₁.1 < T := j₁.2
  have hj₁_bd : j₁.1 = 0 ∨ j₁.1 = T - 1 := by
    by_contra hmid
    have hj₁_lt : j₁.1 + 1 < T := by omega
    have hL := hadj (j₁.1 - 1) (by omega)
    have hR := hadj j₁.1 hj₁_lt
    have hL_eq : ∀ h, (σ ⟨j₁.1 - 1 + 1, h⟩).1 = T - 1 := fun h ↦ by
      have : (⟨j₁.1 - 1 + 1, h⟩ : Fin T) = j₁ := Fin.ext (by dsimp; omega)
      rw [this, hj₁_spec]
    have hR_eq : ∀ h, (σ ⟨j₁.1, h⟩).1 = T - 1 := fun h ↦ by
      have : (⟨j₁.1, h⟩ : Fin T) = j₁ := Fin.ext rfl
      rw [this, hj₁_spec]
    have hL_bd : (σ ⟨j₁.1 - 1, by omega⟩).1 < T := (σ ⟨j₁.1 - 1, by omega⟩).2
    have hR_bd : (σ ⟨j₁.1 + 1, hj₁_lt⟩).1 < T := (σ ⟨j₁.1 + 1, hj₁_lt⟩).2
    have hL1 : (σ ⟨j₁.1 - 1, by omega⟩).1 = T - 2 := by
      rcases hL with h | h
      · rw [hL_eq _] at h; omega
      · rw [hL_eq _] at h; omega
    have hR1 : (σ ⟨j₁.1 + 1, hj₁_lt⟩).1 = T - 2 := by
      rcases hR with h | h
      · rw [hR_eq _] at h; omega
      · rw [hR_eq _] at h; omega
    have hinj : (⟨j₁.1 - 1, by omega⟩ : Fin T) = ⟨j₁.1 + 1, hj₁_lt⟩ :=
      σ.injective (Fin.ext (hL1.trans hR1.symm))
    have hval := congrArg Fin.val hinj
    dsimp at hval
    omega
  have hσ_first : (σ ⟨0, by omega⟩).1 = T - 1 := by
    rcases hj₁_bd with hj0 | hjT
    · rw [congrArg σ (Fin.ext hj0.symm), hj₁_spec]
    · exact absurd ((congrArg σ (Fin.ext hjT.symm)).trans hj₁_spec)
        (hnoFix ⟨T - 1, by omega⟩)
  exact ⟨hσ_first, hσ_last⟩

end FiniteIntervalComponents

section MixingOrSwapDichotomy

private lemma periodic_set_mod {α : Type*} {Y : ℕ → Set α} {s : ℕ} (hs : 0 < s)
    (hshift : ∀ j : ℕ, Y (j + s) = Y j) (n : ℕ) : Y n = Y (n % s) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < s
    · rw [Nat.mod_eq_of_lt hn]
    · have hsn : s ≤ n := not_lt.mp hn
      calc
        Y n = Y ((n - s) + s) := by rw [Nat.sub_add_cancel hsn]
        _ = Y (n - s) := hshift (n - s)
        _ = Y ((n - s) % s) := ih (n - s) (Nat.sub_lt (lt_of_lt_of_le hs hsn) hs)
        _ = Y (n % s) := by rw [Nat.mod_eq_sub_mod hsn]

private lemma exists_swap_of_omega_cycle {a b : ℝ} (hab : a < b)
    {f : Set.Icc a b → Set.Icc a b} (hf_cont : Continuous f) (hf_tr : IsTopologicallyTransitive f)
    {s : ℕ} (hs2 : 2 ≤ s) {Y : ℕ → Set (Set.Icc a b)}
    (hY_closed : ∀ j : ℕ, IsClosed (Y j))
    (hY_image : ∀ j : ℕ, f '' Y j = Y (j + 1))
    (hY_shift : ∀ j : ℕ, Y (j + s) = Y j)
    (hY_disj : ∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → Disjoint (interior (Y r₁.1)) (interior (Y r₂.1)))
    (hY_int0 : (interior (Y 0)).Nonempty) :
    ∃ c : Set.Icc a b, c.1 ∈ Set.Ioo a b ∧ f c = c ∧
      f '' (Subtype.val ⁻¹' Set.Icc a c.1) = Subtype.val ⁻¹' Set.Icc c.1 b ∧
      f '' (Subtype.val ⁻¹' Set.Icc c.1 b) = Subtype.val ⁻¹' Set.Icc a c.1 := by
  classical
  have hs_pos : 0 < s := by omega
  have hf_dense : Dense (Function.periodicPts f) :=
    dense_periodicPts_of_isTopologicallyTransitive_Icc hab hf_cont hf_tr
  have hf_surj : Function.Surjective f :=
    surjective_of_isTopologicallyTransitive_Icc hab hf_cont hf_tr
  have hY_mod : ∀ n : ℕ, Y n = Y (n % s) := periodic_set_mod hs_pos hY_shift
  have hY_iter : ∀ n j : ℕ, f^[n] '' Y j = Y (j + n) := by
    intro n j
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ', Set.image_comp, ih, hY_image, Nat.add_assoc]
  obtain ⟨q, hq_int, m, hm_pos, hmq⟩ :=
    hf_dense.inter_open_nonempty (interior (Y 0)) isOpen_interior hY_int0
  obtain ⟨U_open, hU_open, hU_eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := Y 0))
  have hqU_open : q.1 ∈ U_open := by rw [← hU_eq] at hq_int; exact hq_int
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open q.1 hqU_open
  let U₀ : Set (Set.Icc a b) := Subtype.val ⁻¹' Set.Ioo (q.1 - δ) (q.1 + δ)
  have hU₀_sub : U₀ ⊆ interior (Y 0) := fun z hz ↦ by
    rw [← hU_eq]
    refine hδ_sub ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hU₀_open : IsOpen U₀ := isOpen_Ioo.preimage continuous_subtype_val
  have hqU₀ : q ∈ U₀ := ⟨by linarith, by linarith⟩
  have hU₀_conn : IsPreconnected U₀ := isPreconnected_preimage_Ioo
  let C : Set (Set.Icc a b) := closure (⋃ t : ℕ, f^[t * (m * s)] '' U₀)
  have hC_closed : IsClosed C := isClosed_closure
  have hC_sub_Y0 : C ⊆ Y 0 := by
    refine closure_minimal (Set.iUnion_subset fun t ↦ ?_) (hY_closed 0)
    have hsub : U₀ ⊆ Y 0 := hU₀_sub.trans interior_subset
    have h1 : f^[t * (m * s)] '' U₀ ⊆ f^[t * (m * s)] '' Y 0 := Set.image_mono hsub
    have hmod : (t * (m * s)) % s = 0 := by rw [← Nat.mul_assoc, Nat.mul_mod_left]
    rwa [hY_iter, Nat.zero_add, hY_mod, hmod] at h1
  have hq_fix_ms : f^[m * s] q = q := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hmq s
  have hC_conn : IsPreconnected C := by
    refine IsPreconnected.closure ?_
    refine isPreconnected_iUnion (ι := ℕ) ?_ fun t ↦
      hU₀_conn.image _ (hf_cont.iterate (t * (m * s))).continuousOn
    refine ⟨q, Set.mem_iInter.mpr fun t ↦ ⟨q, hqU₀, ?_⟩⟩
    rw [mul_comm t (m * s), Function.iterate_mul]
    exact Function.iterate_fixed hq_fix_ms t
  have hC_int : (interior C).Nonempty := by
    have hU₀_C : U₀ ⊆ C := fun x hx ↦
      subset_closure (Set.mem_iUnion.mpr ⟨0, x, hx, by simp⟩)
    exact ⟨q, hU₀_open.subset_interior_iff.mpr hU₀_C hqU₀⟩
  have hC_maps : Set.MapsTo (f^[m * s]) C C := by
    intro x hx
    refine closure_mono ?_ (image_closure_subset_closure_image (hf_cont.iterate (m * s))
      ⟨x, hx, rfl⟩)
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨t, z, hzU₀, rfl⟩ := Set.mem_iUnion.mp hy
    refine Set.mem_iUnion.mpr ⟨t + 1, z, hzU₀, ?_⟩
    rw [← Function.iterate_add_apply, show m * s + t * (m * s) = (t + 1) * (m * s) by ring]
  have hC_cover : (⋃ j : Fin (m * s), f^[j.1] '' C) = Set.univ := by
    let Z : Set (Set.Icc a b) := ⋃ j : Fin (m * s), f^[j.1] '' C
    refine closed_mapsTo_eq_univ_of_interior_nonempty hf_tr ?_ ?_ ?_
    · exact isClosed_iUnion_of_finite fun j ↦
        (hC_closed.isCompact.image (hf_cont.iterate j.1)).isClosed
    · intro x hx
      obtain ⟨j, y, hyC, rfl⟩ := Set.mem_iUnion.mp hx
      by_cases hj : j.1 + 1 < m * s
      · refine Set.mem_iUnion.mpr ⟨⟨j.1 + 1, hj⟩, y, hyC, ?_⟩
        exact Function.iterate_succ_apply' f j.1 y
      · have hj_eq : j.1 + 1 = m * s := by omega
        refine Set.mem_iUnion.mpr ⟨⟨0, Nat.mul_pos hm_pos hs_pos⟩, f^[m * s] y, hC_maps hyC, ?_⟩
        rw [Function.iterate_zero_apply, ← Function.iterate_succ_apply' f j.1 y,
          Nat.succ_eq_add_one, hj_eq]
    · have h0_sub : C ⊆ Z := by
        have h := Set.subset_iUnion (fun j : Fin (m * s) ↦ f^[j.1] '' C)
          ⟨0, Nat.mul_pos hm_pos hs_pos⟩
        simpa only [Function.iterate_zero, Set.image_id] using h
      exact hC_int.mono (interior_mono h0_sub)
  let F : Fin s → Fin m → Set (Set.Icc a b) := fun r i ↦ f^[i.1 * s + r.1] '' C
  let W : Fin s → Set (Set.Icc a b) := fun r ↦ ⋃ i : Fin m, F r i
  have hF_closed : ∀ r i, IsClosed (F r i) := fun r i ↦
    (hC_closed.isCompact.image (hf_cont.iterate (i.1 * s + r.1))).isClosed
  have hF_conn : ∀ r i, IsPreconnected (F r i) := fun r i ↦
    hC_conn.image _ (hf_cont.iterate (i.1 * s + r.1)).continuousOn
  have hF_int : ∀ r i, (interior (F r i)).Nonempty := fun r i ↦
    interior_iterate_image_nonempty hab hf_cont hf_dense hC_conn hC_int (i.1 * s + r.1)
  have hF_ne : ∀ r i, (F r i).Nonempty := fun r i ↦
    (hF_int r i).mono interior_subset
  have hW_sub_Y : ∀ r : Fin s, W r ⊆ Y r.1 := fun r ↦ Set.iUnion_subset fun i ↦ by
    have h1 : f^[i.1 * s + r.1] '' C ⊆ f^[i.1 * s + r.1] '' Y 0 := Set.image_mono hC_sub_Y0
    rwa [hY_iter, Nat.zero_add, hY_mod (i.1 * s + r.1),
      show (i.1 * s + r.1) % s = r.1 by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]] at h1
  have hW_cover : (⋃ r : Fin s, W r) = Set.univ := by
    ext x
    refine ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ ?_⟩
    have hx_univ : x ∈ ⋃ j : Fin (m * s), f^[j.1] '' C := hC_cover.symm ▸ Set.mem_univ x
    obtain ⟨j, y, hyC, rfl⟩ := Set.mem_iUnion.mp hx_univ
    let r : Fin s := ⟨j.1 % s, Nat.mod_lt j.1 hs_pos⟩
    have hi_lt : j.1 / s < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.2 (mul_comm m s))
    refine Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨⟨j.1 / s, hi_lt⟩, y, hyC, ?_⟩⟩
    dsimp [r]
    rw [mul_comm (j.1 / s) s, Nat.div_add_mod]
  have hW_step : ∀ r : Fin s, f '' W r ⊆ W ⟨(r.1 + 1) % s, Nat.mod_lt _ hs_pos⟩ := by
    rintro r _ ⟨x, hxW, rfl⟩
    obtain ⟨i, y, hyC, rfl⟩ := Set.mem_iUnion.mp hxW
    rw [← Function.iterate_succ_apply' f (i.1 * s + r.1) y]
    by_cases hr1 : r.1 + 1 < s
    · refine Set.mem_iUnion.mpr ⟨i, y, hyC, ?_⟩
      simp [Nat.mod_eq_of_lt hr1, Nat.add_assoc]
    · have hr_eq : r.1 + 1 = s := by omega
      have hmod0 : (r.1 + 1) % s = 0 := by rw [hr_eq, Nat.mod_self]
      by_cases hi1 : i.1 + 1 < m
      · refine Set.mem_iUnion.mpr ⟨⟨i.1 + 1, hi1⟩, y, hyC, ?_⟩
        simp only [hmod0, add_zero]
        rw [Nat.succ_eq_add_one, Nat.add_assoc, hr_eq, ← Nat.succ_mul]
      · have hi_eq : i.1 + 1 = m := by omega
        refine Set.mem_iUnion.mpr ⟨⟨0, hm_pos⟩, f^[m * s] y, hC_maps hyC, ?_⟩
        simp only [hmod0, zero_mul, add_zero, Function.iterate_zero_apply]
        rw [Nat.succ_eq_add_one, Nat.add_assoc, hr_eq, ← Nat.succ_mul,
          Nat.succ_eq_add_one, hi_eq]
  let 𝒜 : Set (Set (Set.Icc a b)) := ⋃ r : Fin s, unionComps (W r)
  have h𝒜_fin : 𝒜.Finite :=
    Set.finite_iUnion fun r ↦ unionComps_finite (hF_conn r) (hF_ne r) rfl
  have h𝒜_props : ∀ K ∈ 𝒜, IsClosed K ∧ IsPreconnected K ∧ (interior K).Nonempty := by
    intro K hK
    obtain ⟨r, hKr⟩ := Set.mem_iUnion.mp hK
    have hp := unionComps_mem_props (hF_closed r) (hF_conn r) (hF_int r) rfl hKr
    exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have h𝒜_uniq_r : ∀ K ∈ 𝒜, ∀ r₁ r₂ : Fin s,
      K ∈ unionComps (W r₁) → K ∈ unionComps (W r₂) → r₁ = r₂ := by
    intro K hK r₁ r₂ hK₁ hK₂
    by_contra hne
    have hp₁ := unionComps_mem_props (hF_closed r₁) (hF_conn r₁) (hF_int r₁) rfl hK₁
    have hp₂ := unionComps_mem_props (hF_closed r₂) (hF_conn r₂) (hF_int r₂) rfl hK₂
    have hint : interior K ⊆ interior (Y r₁.1) ∩ interior (Y r₂.1) :=
      Set.subset_inter (interior_mono (hp₁.2.2.2.trans (hW_sub_Y r₁)))
        (interior_mono (hp₂.2.2.2.trans (hW_sub_Y r₂)))
    obtain ⟨z, hz⟩ := hp₁.2.2.1
    exact Set.disjoint_left.mp (hY_disj r₁ r₂ hne) (hint hz).1 (hint hz).2
  have h𝒜_disj_int : ∀ K₁ ∈ 𝒜, ∀ K₂ ∈ 𝒜, K₁ ≠ K₂ → Disjoint (interior K₁) (interior K₂) := by
    intro K₁ hK₁ K₂ hK₂ hne
    obtain ⟨r₁, hr₁⟩ := Set.mem_iUnion.mp hK₁
    obtain ⟨r₂, hr₂⟩ := Set.mem_iUnion.mp hK₂
    by_cases hr_eq : r₁ = r₂
    · subst hr_eq
      exact (unionComps_disjoint hr₁ hr₂ hne).mono interior_subset interior_subset
    · have hp₁ := unionComps_mem_props (hF_closed r₁) (hF_conn r₁) (hF_int r₁) rfl hr₁
      have hp₂ := unionComps_mem_props (hF_closed r₂) (hF_conn r₂) (hF_int r₂) rfl hr₂
      exact (hY_disj r₁ r₂ hr_eq).mono
        (interior_mono (hp₁.2.2.2.trans (hW_sub_Y r₁)))
        (interior_mono (hp₂.2.2.2.trans (hW_sub_Y r₂)))
  have h𝒜_Icc : ∀ K ∈ 𝒜, a ≤ leftEnd K ∧ leftEnd K < rightEnd K ∧ rightEnd K ≤ b ∧
      K = Subtype.val ⁻¹' Set.Icc (leftEnd K) (rightEnd K) := fun K hK ↦
    let ⟨hc, hcn, hin⟩ := h𝒜_props K hK
    eq_preimage_Icc_of_isClosed_isPreconnected hab hc hcn hin
  have h𝒜_disj_ends : ∀ K₁ ∈ 𝒜, ∀ K₂ ∈ 𝒜, K₁ ≠ K₂ →
      rightEnd K₁ ≤ leftEnd K₂ ∨ rightEnd K₂ ≤ leftEnd K₁ := by
    intro K₁ hK₁ K₂ hK₂ hne
    by_contra hnot
    push Not at hnot
    have ha1 := h𝒜_Icc K₁ hK₁
    have ha2 := h𝒜_Icc K₂ hK₂
    let u₀ : ℝ := max (leftEnd K₁) (leftEnd K₂)
    let v₀ : ℝ := min (rightEnd K₁) (rightEnd K₂)
    have huv₀ : u₀ < v₀ := lt_min (max_lt ha1.2.1 hnot.1) (max_lt hnot.2 ha2.2.1)
    have hsub1 : (Subtype.val ⁻¹' Set.Ioo u₀ v₀ : Set (Set.Icc a b)) ⊆ K₁ := fun z hz ↦ by
      rw [ha1.2.2.2]
      exact ⟨(le_max_left _ _).trans hz.1.le, hz.2.le.trans (min_le_left _ _)⟩
    have hsub2 : (Subtype.val ⁻¹' Set.Ioo u₀ v₀ : Set (Set.Icc a b)) ⊆ K₂ := fun z hz ↦ by
      rw [ha2.2.2.2]
      exact ⟨(le_max_right _ _).trans hz.1.le, hz.2.le.trans (min_le_right _ _)⟩
    let z₀ : Set.Icc a b := ⟨(u₀ + v₀) / 2,
      by linarith [ha1.1, le_max_left (leftEnd K₁) (leftEnd K₂)],
      by linarith [ha1.2.2.1, min_le_left (rightEnd K₁) (rightEnd K₂)]⟩
    have hz₀_Ioo : z₀ ∈ (Subtype.val ⁻¹' Set.Ioo u₀ v₀ : Set (Set.Icc a b)) :=
      ⟨by dsimp [z₀]; linarith, by dsimp [z₀]; linarith⟩
    have hz₀_int1 : z₀ ∈ interior K₁ :=
      (isOpen_Ioo.preimage continuous_subtype_val).subset_interior_iff.mpr hsub1 hz₀_Ioo
    have hz₀_int2 : z₀ ∈ interior K₂ :=
      (isOpen_Ioo.preimage continuous_subtype_val).subset_interior_iff.mpr hsub2 hz₀_Ioo
    exact Set.disjoint_left.mp (h𝒜_disj_int K₁ hK₁ K₂ hK₂ hne) hz₀_int1 hz₀_int2
  let 𝒜_fin : Finset (Set (Set.Icc a b)) := h𝒜_fin.toFinset
  let L : Finset ℝ := 𝒜_fin.image leftEnd
  let T : ℕ := L.card
  let eL : Fin T ↪o ℝ := L.orderEmbOfFin rfl
  have hI_ex : ∀ i : Fin T, ∃ K ∈ 𝒜, leftEnd K = eL i := fun i ↦ by
    have hiL : eL i ∈ L := Finset.orderEmbOfFin_mem L rfl i
    obtain ⟨K, hK_fin, hKe⟩ := Finset.mem_image.mp hiL
    exact ⟨K, h𝒜_fin.mem_toFinset.mp hK_fin, hKe⟩
  let I : Fin T → Set (Set.Icc a b) := fun i ↦ Classical.choose (hI_ex i)
  have hI_mem : ∀ i : Fin T, I i ∈ 𝒜 := fun i ↦ (Classical.choose_spec (hI_ex i)).1
  have hI_left : ∀ i : Fin T, leftEnd (I i) = eL i := fun i ↦ (Classical.choose_spec (hI_ex i)).2
  have hI_left_inj : Set.InjOn leftEnd 𝒜 := fun K₁ hK₁ K₂ hK₂ heq ↦ by
    by_contra hne
    rcases h𝒜_disj_ends K₁ hK₁ K₂ hK₂ hne with h12 | h21
    · have := (h𝒜_Icc K₁ hK₁).2.1; linarith
    · have := (h𝒜_Icc K₂ hK₂).2.1; linarith
  have hI_surj : ∀ K ∈ 𝒜, ∃ i : Fin T, I i = K := fun K hK ↦ by
    have hKL : leftEnd K ∈ L := Finset.mem_image.mpr ⟨K, h𝒜_fin.mem_toFinset.mpr hK, rfl⟩
    have hK_range : leftEnd K ∈ Set.range eL := by
      dsimp [eL]
      rw [Finset.range_orderEmbOfFin L rfl]
      exact hKL
    obtain ⟨i, hi⟩ := hK_range
    exact ⟨i, hI_left_inj (hI_mem i) hK ((hI_left i).trans hi)⟩
  have hI_inj : Function.Injective I := fun i j heq ↦
    eL.injective (by rw [← hI_left i, ← hI_left j, heq])
  have hT2 : 2 ≤ T := by
    have hr_ex : ∀ r : Fin s, ∃ K ∈ unionComps (W r), True := fun r ↦ by
      obtain ⟨y, hy⟩ := hF_ne r ⟨0, hm_pos⟩
      exact ⟨connectedComponentIn (W r) y, ⟨y, Set.mem_iUnion.mpr ⟨⟨0, hm_pos⟩, hy⟩, rfl⟩,
        trivial⟩
    let pickK : Fin s → Set (Set.Icc a b) := fun r ↦ Classical.choose (hr_ex r)
    have hpickK_mem : ∀ r : Fin s, pickK r ∈ unionComps (W r) :=
      fun r ↦ (Classical.choose_spec (hr_ex r)).1
    have hpickK_𝒜 : ∀ r : Fin s, pickK r ∈ 𝒜 := fun r ↦ Set.mem_iUnion.mpr ⟨r, hpickK_mem r⟩
    let phi : Fin s → Fin T := fun r ↦ Classical.choose (hI_surj (pickK r) (hpickK_𝒜 r))
    have hphi_inj : Function.Injective phi := fun r₁ r₂ heq ↦ by
      have h1 : I (phi r₁) = pickK r₁ := Classical.choose_spec (hI_surj (pickK r₁) (hpickK_𝒜 r₁))
      have h2 : I (phi r₂) = pickK r₂ := Classical.choose_spec (hI_surj (pickK r₂) (hpickK_𝒜 r₂))
      have hK_eq : pickK r₁ = pickK r₂ := by rw [← h1, ← h2, heq]
      exact h𝒜_uniq_r (pickK r₁) (hpickK_𝒜 r₁) r₁ r₂ (hpickK_mem r₁) (hK_eq ▸ hpickK_mem r₂)
    have hcard := Fintype.card_le_of_injective phi hphi_inj
    simp only [Fintype.card_fin] at hcard
    omega
  have hT_pos : 0 < T := by omega
  have hI_cover : (⋃ i : Fin T, I i) = Set.univ := by
    ext x
    refine ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ ?_⟩
    have hxW : x ∈ ⋃ r : Fin s, W r := hW_cover.symm ▸ Set.mem_univ x
    obtain ⟨r, hxWr⟩ := Set.mem_iUnion.mp hxW
    have hK_𝒜 : connectedComponentIn (W r) x ∈ 𝒜 :=
      Set.mem_iUnion.mpr ⟨r, x, hxWr, rfl⟩
    obtain ⟨i, hi⟩ := hI_surj _ hK_𝒜
    exact Set.mem_iUnion.mpr ⟨i, hi.symm ▸ mem_connectedComponentIn hxWr⟩
  have hI_mono_ends : ∀ i j : Fin T, i < j → rightEnd (I i) ≤ leftEnd (I j) := by
    intro i j hij
    have hlt : leftEnd (I i) < leftEnd (I j) := by
      rw [hI_left i, hI_left j]
      exact eL.strictMono hij
    have hne : I i ≠ I j := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
    rcases h𝒜_disj_ends (I i) (hI_mem i) (I j) (hI_mem j) hne with h | h
    · exact h
    · exfalso
      have := (h𝒜_Icc (I j) (hI_mem j)).2.1
      linarith
  have hI_first : leftEnd (I ⟨0, hT_pos⟩) = a := by
    refine le_antisymm ?_ (h𝒜_Icc (I ⟨0, hT_pos⟩) (hI_mem ⟨0, hT_pos⟩)).1
    let x₀_a : Set.Icc a b := ⟨a, le_rfl, hab.le⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hI_cover.symm ▸ Set.mem_univ x₀_a)
    rw [(h𝒜_Icc (I i) (hI_mem i)).2.2.2] at hi
    have hle : leftEnd (I ⟨0, hT_pos⟩) ≤ leftEnd (I i) := by
      rw [hI_left, hI_left]
      exact eL.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
    exact hle.trans hi.1
  have hI_last : rightEnd (I ⟨T - 1, by omega⟩) = b := by
    refine le_antisymm (h𝒜_Icc (I ⟨T - 1, by omega⟩) (hI_mem ⟨T - 1, by omega⟩)).2.2.1 ?_
    let x₀_b : Set.Icc a b := ⟨b, hab.le, le_rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hI_cover.symm ▸ Set.mem_univ x₀_b)
    rw [(h𝒜_Icc (I i) (hI_mem i)).2.2.2] at hi
    have hle : rightEnd (I i) ≤ rightEnd (I ⟨T - 1, by omega⟩) := by
      rcases eq_or_lt_of_le (Nat.le_pred_of_lt i.2) with hieq | hilt
      · have : i = ⟨T - 1, by omega⟩ := Fin.ext hieq
        rw [this]
      · exact (hI_mono_ends i ⟨T - 1, by omega⟩ hilt).trans
          (h𝒜_Icc (I ⟨T - 1, by omega⟩) (hI_mem ⟨T - 1, by omega⟩)).2.1.le
    exact hi.2.trans hle
  have hI_adj_eq : ∀ i : ℕ, (hi : i + 1 < T) →
      rightEnd (I ⟨i, Nat.lt_of_succ_lt hi⟩) = leftEnd (I ⟨i + 1, hi⟩) := by
    intro i hi
    have hle := hI_mono_ends ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ (by simp [Fin.lt_def])
    refine le_antisymm hle ?_
    by_contra hlt
    rw [not_le] at hlt
    let mid : ℝ := (rightEnd (I ⟨i, Nat.lt_of_succ_lt hi⟩) + leftEnd (I ⟨i + 1, hi⟩)) / 2
    have ha_mid : a ≤ mid := by
      dsimp [mid]
      linarith [(h𝒜_Icc _ (hI_mem ⟨i, Nat.lt_of_succ_lt hi⟩)).1,
        (h𝒜_Icc _ (hI_mem ⟨i, Nat.lt_of_succ_lt hi⟩)).2.1]
    have hmid_b : mid ≤ b := by
      dsimp [mid]
      linarith [(h𝒜_Icc _ (hI_mem ⟨i + 1, hi⟩)).2.1,
        (h𝒜_Icc _ (hI_mem ⟨i + 1, hi⟩)).2.2.1]
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp
      (hI_cover.symm ▸ Set.mem_univ (⟨mid, ha_mid, hmid_b⟩ : Set.Icc a b))
    rw [(h𝒜_Icc (I j) (hI_mem j)).2.2.2] at hj
    by_cases hji : j.1 ≤ i
    · have hj_le : rightEnd (I j) ≤ rightEnd (I ⟨i, Nat.lt_of_succ_lt hi⟩) := by
        rcases eq_or_lt_of_le hji with hjeq | hjlt
        · have : j = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext hjeq
          rw [this]
        · exact (hI_mono_ends j ⟨i, Nat.lt_of_succ_lt hi⟩ hjlt).trans
            (h𝒜_Icc _ (hI_mem ⟨i, Nat.lt_of_succ_lt hi⟩)).2.1.le
      have : rightEnd (I ⟨i, Nat.lt_of_succ_lt hi⟩) < mid := by dsimp [mid]; linarith
      linarith [hj.2, hj_le]
    · have hi1_j : i + 1 ≤ j.1 := by omega
      have hle_j : leftEnd (I ⟨i + 1, hi⟩) ≤ leftEnd (I j) := by
        rw [hI_left, hI_left]
        exact eL.monotone (by simp [Fin.le_def, hi1_j])
      have : mid < leftEnd (I ⟨i + 1, hi⟩) := by dsimp [mid]; linarith
      linarith [hj.1, hle_j]
  have hI_inter_adj : ∀ p q : Fin T, (I p ∩ I q).Nonempty → p ≠ q →
      p.1 + 1 = q.1 ∨ q.1 + 1 = p.1 := by
    rintro p q ⟨x, hxp, hxq⟩ hpq
    rw [(h𝒜_Icc (I p) (hI_mem p)).2.2.2] at hxp
    rw [(h𝒜_Icc (I q) (hI_mem q)).2.2.2] at hxq
    by_contra hnot
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with hlt | hgt
    · have hp1_lt : p.1 + 1 < q.1 := by omega
      have h1 : rightEnd (I p) ≤ leftEnd (I ⟨p.1 + 1, by omega⟩) :=
        hI_mono_ends p ⟨p.1 + 1, by omega⟩ (by simp [Fin.lt_def])
      have h2 := (h𝒜_Icc (I ⟨p.1 + 1, by omega⟩) (hI_mem ⟨p.1 + 1, by omega⟩)).2.1
      have h3 : rightEnd (I ⟨p.1 + 1, by omega⟩) ≤ leftEnd (I q) :=
        hI_mono_ends ⟨p.1 + 1, by omega⟩ q (by simp [Fin.lt_def, hp1_lt])
      linarith [hxp.2, hxq.1]
    · have hq1_lt : q.1 + 1 < p.1 := by omega
      have h1 : rightEnd (I q) ≤ leftEnd (I ⟨q.1 + 1, by omega⟩) :=
        hI_mono_ends q ⟨q.1 + 1, by omega⟩ (by simp [Fin.lt_def])
      have h2 := (h𝒜_Icc (I ⟨q.1 + 1, by omega⟩) (hI_mem ⟨q.1 + 1, by omega⟩)).2.1
      have h3 : rightEnd (I ⟨q.1 + 1, by omega⟩) ≤ leftEnd (I p) :=
        hI_mono_ends ⟨q.1 + 1, by omega⟩ p (by simp [Fin.lt_def, hq1_lt])
      linarith [hxq.2, hxp.1]
  let rOf : Fin T → Fin s := fun i ↦ Classical.choose (Set.mem_iUnion.mp (hI_mem i))
  have hrOf_mem : ∀ i : Fin T, I i ∈ unionComps (W (rOf i)) :=
    fun i ↦ Classical.choose_spec (Set.mem_iUnion.mp (hI_mem i))
  have hσ_ex : ∀ i : Fin T, ∃ j : Fin T,
      I j ∈ unionComps (W ⟨((rOf i).1 + 1) % s, Nat.mod_lt _ hs_pos⟩) ∧ f '' I i ⊆ I j := by
    intro i
    have hprops := unionComps_mem_props (hF_closed (rOf i)) (hF_conn (rOf i)) (hF_int (rOf i))
      rfl (hrOf_mem i)
    have himg_ne : (f '' I i).Nonempty := (hprops.2.2.1.mono interior_subset).image f
    have himg_conn : IsPreconnected (f '' I i) := hprops.2.1.image f hf_cont.continuousOn
    have himg_sub : f '' I i ⊆ W ⟨((rOf i).1 + 1) % s, Nat.mod_lt _ hs_pos⟩ :=
      (Set.image_mono hprops.2.2.2).trans (hW_step (rOf i))
    obtain ⟨K', hK'_mem, hsub_K'⟩ :=
      subset_unionComps_of_isPreconnected himg_ne himg_conn himg_sub
    obtain ⟨j, hj⟩ := hI_surj K' (Set.mem_iUnion.mpr ⟨_, hK'_mem⟩)
    exact ⟨j, hj ▸ hK'_mem, hj ▸ hsub_K'⟩
  let σFun : Fin T → Fin T := fun i ↦ Classical.choose (hσ_ex i)
  have hσ_mem : ∀ i : Fin T,
      I (σFun i) ∈ unionComps (W ⟨((rOf i).1 + 1) % s, Nat.mod_lt _ hs_pos⟩) :=
    fun i ↦ (Classical.choose_spec (hσ_ex i)).1
  have hσ_sub : ∀ i : Fin T, f '' I i ⊆ I (σFun i) :=
    fun i ↦ (Classical.choose_spec (hσ_ex i)).2
  have hσ_noFix : ∀ i : Fin T, σFun i ≠ i := by
    intro i heq
    have h1 : I i ∈ unionComps (W ⟨((rOf i).1 + 1) % s, Nat.mod_lt _ hs_pos⟩) := by
      have h0 := hσ_mem i
      rwa [heq] at h0
    have hreq := h𝒜_uniq_r (I i) (hI_mem i) (rOf i)
      ⟨((rOf i).1 + 1) % s, Nat.mod_lt _ hs_pos⟩ (hrOf_mem i) h1
    have hval := congrArg Fin.val hreq
    dsimp at hval
    have hr_lt : (rOf i).1 < s := (rOf i).2
    by_cases h1lt : (rOf i).1 + 1 < s
    · rw [Nat.mod_eq_of_lt h1lt] at hval; omega
    · have hreq' : (rOf i).1 + 1 = s := by omega
      rw [hreq', Nat.mod_self] at hval
      omega
  have hσ_surj : Function.Surjective σFun := by
    intro q
    let y : Set.Icc a b := ⟨(leftEnd (I q) + rightEnd (I q)) / 2,
      by linarith [(h𝒜_Icc (I q) (hI_mem q)).1, (h𝒜_Icc (I q) (hI_mem q)).2.1],
      by linarith [(h𝒜_Icc (I q) (hI_mem q)).2.1, (h𝒜_Icc (I q) (hI_mem q)).2.2.1]⟩
    have hy_in : ∀ p : Fin T, y ∈ I p → p = q := fun p hyp ↦ by
      rw [(h𝒜_Icc (I p) (hI_mem p)).2.2.2] at hyp
      by_contra hpq
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with hlt | hgt
      · have := hI_mono_ends p q hlt
        have := (h𝒜_Icc (I q) (hI_mem q)).2.1
        have : y.1 = (leftEnd (I q) + rightEnd (I q)) / 2 := rfl
        linarith [hyp.2]
      · have := hI_mono_ends q p hgt
        have := (h𝒜_Icc (I q) (hI_mem q)).2.1
        have : y.1 = (leftEnd (I q) + rightEnd (I q)) / 2 := rfl
        linarith [hyp.1]
    obtain ⟨x, hfx⟩ := hf_surj y
    obtain ⟨p, hxp⟩ := Set.mem_iUnion.mp (hI_cover.symm ▸ Set.mem_univ x)
    exact ⟨p, hy_in (σFun p) (hfx ▸ hσ_sub p ⟨x, hxp, rfl⟩)⟩
  let σ : Equiv.Perm (Fin T) :=
    Equiv.ofBijective σFun ((Fintype.bijective_iff_surjective_and_card σFun).mpr ⟨hσ_surj, rfl⟩)
  have hσ_noFix' : ∀ i : Fin T, σ i ≠ i := hσ_noFix
  have hσ_adj : ∀ i : ℕ, (hi : i + 1 < T) →
      (σ ⟨i, Nat.lt_of_succ_lt hi⟩).1 + 1 = (σ ⟨i + 1, hi⟩).1 ∨
      (σ ⟨i + 1, hi⟩).1 + 1 = (σ ⟨i, Nat.lt_of_succ_lt hi⟩).1 := by
    intro i hi
    have h_l := h𝒜_Icc (I ⟨i, Nat.lt_of_succ_lt hi⟩) (hI_mem _)
    have h_r := h𝒜_Icc (I ⟨i + 1, hi⟩) (hI_mem _)
    have hadj_eq := hI_adj_eq i hi
    let c₀ : Set.Icc a b := ⟨rightEnd (I ⟨i, Nat.lt_of_succ_lt hi⟩),
      h_l.1.trans h_l.2.1.le, h_l.2.2.1⟩
    have hc₀_l : c₀ ∈ I ⟨i, Nat.lt_of_succ_lt hi⟩ := by
      rw [h_l.2.2.2]; exact ⟨h_l.2.1.le, le_rfl⟩
    have hc₀_val : c₀.1 = rightEnd (I ⟨i, Nat.lt_of_succ_lt hi⟩) := rfl
    have hc₀_r : c₀ ∈ I ⟨i + 1, hi⟩ := by
      rw [h_r.2.2.2, Set.mem_preimage, Set.mem_Icc, hc₀_val]
      exact ⟨hadj_eq.ge, hadj_eq.trans_le h_r.2.1.le⟩
    have hfc₀ : f c₀ ∈ I (σ ⟨i, Nat.lt_of_succ_lt hi⟩) ∩ I (σ ⟨i + 1, hi⟩) :=
      ⟨hσ_sub _ ⟨c₀, hc₀_l, rfl⟩, hσ_sub _ ⟨c₀, hc₀_r, rfl⟩⟩
    have hne : σ ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ σ ⟨i + 1, hi⟩ := fun h ↦ by
      have := congrArg Fin.val (σ.injective h)
      dsimp at this
      omega
    exact hI_inter_adj _ _ ⟨f c₀, hfc₀⟩ hne
  obtain ⟨hσ0, hσT⟩ := perm_pathGraph_of_adj hT2 σ hσ_noFix' hσ_adj
  have hσ0_eq : σ ⟨0, hT_pos⟩ = ⟨T - 1, by omega⟩ := Fin.ext hσ0
  have hσT_eq : σ ⟨T - 1, by omega⟩ = ⟨0, hT_pos⟩ := Fin.ext hσT
  let Z₀ : Set (Set.Icc a b) := I ⟨0, hT_pos⟩ ∪ I ⟨T - 1, by omega⟩
  have hZ₀_univ : Z₀ = Set.univ := by
    refine closed_mapsTo_eq_univ_of_interior_nonempty hf_tr ?_ ?_ ?_
    · exact (h𝒜_props _ (hI_mem ⟨0, hT_pos⟩)).1.union (h𝒜_props _ (hI_mem ⟨T - 1, by omega⟩)).1
    · intro x hx
      rcases hx with hx0 | hxT
      · exact Or.inr (hσ0_eq ▸ hσ_sub ⟨0, hT_pos⟩ ⟨x, hx0, rfl⟩)
      · exact Or.inl (hσT_eq ▸ hσ_sub ⟨T - 1, by omega⟩ ⟨x, hxT, rfl⟩)
    · exact (h𝒜_props _ (hI_mem ⟨0, hT_pos⟩)).2.2.mono (interior_mono Set.subset_union_left)
  have hT_eq2 : T = 2 := by
    by_contra hne2
    have hT3 : 3 ≤ T := by omega
    have h1_Icc := h𝒜_Icc (I ⟨1, by omega⟩) (hI_mem ⟨1, by omega⟩)
    let z : Set.Icc a b := ⟨(leftEnd (I ⟨1, by omega⟩) + rightEnd (I ⟨1, by omega⟩)) / 2,
      by linarith [h1_Icc.1, h1_Icc.2.1], by linarith [h1_Icc.2.1, h1_Icc.2.2.1]⟩
    have hz_Z₀ : z ∈ Z₀ := hZ₀_univ.symm ▸ Set.mem_univ z
    have hm01 := hI_mono_ends ⟨0, hT_pos⟩ ⟨1, by omega⟩ (by simp [Fin.lt_def])
    have hm1T := hI_mono_ends ⟨1, by omega⟩ ⟨T - 1, by omega⟩ (by simp [Fin.lt_def]; omega)
    rcases hz_Z₀ with hz0 | hzT
    · rw [(h𝒜_Icc _ (hI_mem ⟨0, hT_pos⟩)).2.2.2] at hz0
      have : z.1 = (leftEnd (I ⟨1, by omega⟩) + rightEnd (I ⟨1, by omega⟩)) / 2 := rfl
      linarith [hz0.2, h1_Icc.2.1]
    · rw [(h𝒜_Icc _ (hI_mem ⟨T - 1, by omega⟩)).2.2.2] at hzT
      have : z.1 = (leftEnd (I ⟨1, by omega⟩) + rightEnd (I ⟨1, by omega⟩)) / 2 := rfl
      linarith [hzT.1, h1_Icc.2.1]
  have h1_lt : 1 < T := by omega
  have hTm1_lt : T - 1 < T := by omega
  have h0_Icc := h𝒜_Icc (I ⟨0, hT_pos⟩) (hI_mem ⟨0, hT_pos⟩)
  have h1_Icc := h𝒜_Icc (I ⟨1, h1_lt⟩) (hI_mem ⟨1, h1_lt⟩)
  have h1_eq_T : (⟨1, h1_lt⟩ : Fin T) = ⟨T - 1, hTm1_lt⟩ :=
    Fin.ext (by change 1 = T - 1; omega)
  have h0_eq : I ⟨0, hT_pos⟩ = Subtype.val ⁻¹' Set.Icc a (rightEnd (I ⟨0, hT_pos⟩)) := by
    conv_lhs => rw [h0_Icc.2.2.2, hI_first]
  have h1_eq : I ⟨1, h1_lt⟩ = Subtype.val ⁻¹' Set.Icc (rightEnd (I ⟨0, hT_pos⟩)) b := by
    conv_lhs => rw [h1_Icc.2.2.2, h1_eq_T, hI_last, ← h1_eq_T, ← hI_adj_eq 0 h1_lt]
  let c : Set.Icc a b := ⟨rightEnd (I ⟨0, hT_pos⟩), h0_Icc.1.trans h0_Icc.2.1.le, h0_Icc.2.2.1⟩
  have hc_Ioo : c.1 ∈ Set.Ioo a b := by
    change rightEnd (I ⟨0, hT_pos⟩) ∈ Set.Ioo a b
    refine ⟨lt_of_le_of_lt h0_Icc.1 h0_Icc.2.1, ?_⟩
    rw [hI_adj_eq 0 h1_lt]
    calc leftEnd (I ⟨1, h1_lt⟩) < rightEnd (I ⟨1, h1_lt⟩) := h1_Icc.2.1
      _ = b := by rw [h1_eq_T, hI_last]
  have hc0 : c ∈ I ⟨0, hT_pos⟩ := by rw [h0_eq]; exact ⟨le_of_lt hc_Ioo.1, le_rfl⟩
  have hc1 : c ∈ I ⟨1, h1_lt⟩ := by rw [h1_eq]; exact ⟨le_rfl, le_of_lt hc_Ioo.2⟩
  have h01_sub : f '' I ⟨0, hT_pos⟩ ⊆ I ⟨1, h1_lt⟩ := by
    rw [h1_eq_T, ← hσ0_eq]; exact hσ_sub ⟨0, hT_pos⟩
  have h10_sub : f '' I ⟨1, h1_lt⟩ ⊆ I ⟨0, hT_pos⟩ := by
    rw [h1_eq_T, ← hσT_eq]; exact hσ_sub ⟨T - 1, hTm1_lt⟩
  have hfc : f c = c := by
    have hfc1 : f c ∈ I ⟨1, h1_lt⟩ := h01_sub ⟨c, hc0, rfl⟩
    have hfc0 : f c ∈ I ⟨0, hT_pos⟩ := h10_sub ⟨c, hc1, rfl⟩
    rw [h0_eq] at hfc0
    rw [h1_eq] at hfc1
    exact Subtype.ext (le_antisymm hfc0.2 hfc1.1)
  have h01_eq : f '' I ⟨0, hT_pos⟩ = I ⟨1, h1_lt⟩ := by
    refine Set.Subset.antisymm h01_sub fun y hy1 ↦ ?_
    by_cases hyc : y = c
    · subst hyc; exact ⟨c, hc0, hfc⟩
    · obtain ⟨x, rfl⟩ := hf_surj y
      have hx_univ : x ∈ I ⟨0, hT_pos⟩ ∪ I ⟨1, h1_lt⟩ := by
        rw [h1_eq_T]
        change x ∈ Z₀
        rw [hZ₀_univ]
        exact Set.mem_univ x
      rcases hx_univ with hx0 | hx1
      · exact ⟨x, hx0, rfl⟩
      · exfalso
        have hfx0 : f x ∈ I ⟨0, hT_pos⟩ := h10_sub ⟨x, hx1, rfl⟩
        rw [h0_eq] at hfx0
        rw [h1_eq] at hy1
        exact hyc (Subtype.ext (le_antisymm hfx0.2 hy1.1))
  have h10_eq : f '' I ⟨1, h1_lt⟩ = I ⟨0, hT_pos⟩ := by
    refine Set.Subset.antisymm h10_sub fun y hy0 ↦ ?_
    by_cases hyc : y = c
    · subst hyc; exact ⟨c, hc1, hfc⟩
    · obtain ⟨x, rfl⟩ := hf_surj y
      have hx_univ : x ∈ I ⟨0, hT_pos⟩ ∪ I ⟨1, h1_lt⟩ := by
        rw [h1_eq_T]
        change x ∈ Z₀
        rw [hZ₀_univ]
        exact Set.mem_univ x
      rcases hx_univ with hx0 | hx1
      · exfalso
        have hfx1 : f x ∈ I ⟨1, h1_lt⟩ := h01_sub ⟨x, hx0, rfl⟩
        rw [h0_eq] at hy0
        rw [h1_eq] at hfx1
        exact hyc (Subtype.ext (le_antisymm hy0.2 hfx1.1))
      · exact ⟨x, hx1, rfl⟩
  rw [h0_eq] at h01_eq h10_eq
  rw [h1_eq] at h01_eq h10_eq
  exact ⟨c, hc_Ioo, hfc, h01_eq, h10_eq⟩

/-- **Block--Coppel / Ruette mixing dichotomy on compact intervals**: every continuous,
topologically transitive self-map $f : [a, b] \to [a, b]$ ($a < b$) is either topologically mixing
or admits an interior fixed point $c \in (a, b)$ such that $f([a, c]) = [c, b]$ and
$f([c, b]) = [a, c]$. -/
theorem isTopologicallyMixing_or_swap_of_isTopologicallyTransitive
    {a b : ℝ} (hab : a < b) {f : Set.Icc a b → Set.Icc a b}
    (hf_cont : Continuous f) (hf_tr : IsTopologicallyTransitive f) :
    IsTopologicallyMixing f ∨
      ∃ c : Set.Icc a b, c.1 ∈ Set.Ioo a b ∧ f c = c ∧
        f '' (Subtype.val ⁻¹' Set.Icc a c.1) = Subtype.val ⁻¹' Set.Icc c.1 b ∧
        f '' (Subtype.val ⁻¹' Set.Icc c.1 b) = Subtype.val ⁻¹' Set.Icc a c.1 := by
  classical
  by_cases htot : ∀ n : ℕ, 1 ≤ n → IsTopologicallyTransitive (f^[n])
  · exact Or.inl
      (isTopologicallyMixing_of_isTopologicallyTransitive_forall_iterate hab hf_cont htot)
  · right
    push Not at htot
    obtain ⟨k, hk_ge, hk_not⟩ := htot
    have hk_pos : 0 < k := hk_ge
    obtain ⟨x₀, hx₀⟩ := exists_isTransitivePoint_Icc hab hf_cont hf_tr
    have hf_dense : Dense (Function.periodicPts f) :=
      dense_periodicPts_of_isTopologicallyTransitive_Icc hab hf_cont hf_tr
    let Y : ℕ → Set (Set.Icc a b) := phaseOmega f x₀ k
    have hY_closed : ∀ j : ℕ, IsClosed (Y j) := isClosed_phaseOmega f x₀ k
    have hY_image : ∀ j : ℕ, f '' Y j = Y (j + 1) := image_phaseOmega hf_cont x₀ k
    have hY_cov : (⋃ j : Fin k, Y j.1) = Set.univ := iUnion_phaseOmega_eq_univ hab hx₀ hk_pos
    have hY_ne0 : Y 0 ≠ Set.univ := phaseOmega_zero_ne_univ hab hk_not
    obtain ⟨j₀, _, hj₀_int⟩ := exists_inter_interior_nonempty_of_biUnion_closed Finset.univ
      (fun (j : Fin k) _ ↦ hY_closed j.1) isOpen_univ
      ⟨⟨a, Set.left_mem_Icc.mpr hab.le⟩, trivial⟩
      (by rw [← hY_cov]; simp)
    have hY_int_step : ∀ j : ℕ, (interior (Y j)).Nonempty → (interior (Y (j + 1))).Nonempty := by
      intro j hj_int
      obtain ⟨u, v, huv, hau, hvb, hsub⟩ :=
        exists_Ioo_subset_of_isOpen hab isOpen_interior hj_int
      let J : Set (Set.Icc a b) := Subtype.val ⁻¹' Set.Ioo u v
      have hJ_int : (interior J).Nonempty := by
        have hmid : (u + v) / 2 ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
        refine ⟨⟨(u + v) / 2, hmid⟩, ?_⟩
        rw [(isOpen_Ioo.preimage continuous_subtype_val).interior_eq]
        exact ⟨by dsimp; linarith, by dsimp; linarith⟩
      have h1 := interior_iterate_image_nonempty hab hf_cont hf_dense
        isPreconnected_preimage_Ioo hJ_int 1
      rw [Function.iterate_one] at h1
      rw [← hY_image j]
      exact h1.mono (interior_mono (Set.image_mono (hsub.trans interior_subset)))
    have hY_int_add : ∀ d : ℕ, (interior (Y (j₀.1 + d))).Nonempty := by
      intro d
      induction d with
      | zero => simpa using hj₀_int
      | succ d ih =>
        rw [← Nat.add_assoc]
        exact hY_int_step (j₀.1 + d) ih
    have hY_int0 : (interior (Y 0)).Nonempty := by
      have hmod : Y 0 = Y (k * j₀.1) := by
        dsimp [Y]
        rw [phaseOmega_mod f x₀ hk_pos (k * j₀.1), Nat.mul_mod_right]
      have hle : j₀.1 ≤ k * j₀.1 := Nat.le_mul_of_pos_left j₀.1 hk_pos
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hmod, hd]
      exact hY_int_add d
    have hex_s : ∃ s : ℕ, 0 < s ∧ Y s = Y 0 :=
      ⟨k, hk_pos, (congrArg (phaseOmega f x₀ k) (Nat.zero_add k).symm).trans
        (phaseOmega_add_self f x₀ k 0)⟩
    let s : ℕ := Nat.find hex_s
    have hs_pos : 0 < s := (Nat.find_spec hex_s).1
    have hs_eq : Y s = Y 0 := (Nat.find_spec hex_s).2
    have hY_iter : ∀ n j : ℕ, f^[n] '' Y j = Y (j + n) := by
      intro n j
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ', Set.image_comp, ih, hY_image, Nat.add_assoc]
    have hY_shift : ∀ j : ℕ, Y (j + s) = Y j := fun j ↦ by
      rw [add_comm j s, ← hY_iter j s, hs_eq, hY_iter j 0, Nat.zero_add]
    have hY_mod_s : ∀ n : ℕ, Y n = Y (n % s) := periodic_set_mod hs_pos hY_shift
    have hs2 : 2 ≤ s := by
      by_contra hlt
      have hs1 : s = 1 := by omega
      have hY_all : ∀ j : ℕ, Y j = Y 0 := fun j ↦ by
        rw [hY_mod_s j, hs1, Nat.mod_one]
      exact hY_ne0 (hY_cov ▸ Set.Subset.antisymm
        (Set.subset_iUnion (fun j : Fin k ↦ Y j.1) ⟨0, hk_pos⟩)
        (Set.iUnion_subset fun (j : Fin k) ↦ (hY_all j.1).subset))
    have hY_disj : ∀ r₁ r₂ : Fin s, r₁ ≠ r₂ →
        Disjoint (interior (Y r₁.1)) (interior (Y r₂.1)) := by
      have hlt_contra : ∀ p q : Fin s, p.1 < q.1 →
          (interior (Y p.1) ∩ interior (Y q.1)).Nonempty → False := by
        intro p q hpq hinter
        have hY_eq : Y p.1 = Y q.1 := phaseOmega_eq_of_inter_interior_nonempty hf_cont x₀ hinter
        have himg := congrArg (fun S ↦ f^[s - q.1] '' S) hY_eq
        rw [hY_iter (s - q.1) p.1, hY_iter (s - q.1) q.1,
          show q.1 + (s - q.1) = s by omega, hs_eq] at himg
        have hlt_s : p.1 + (s - q.1) < s := by omega
        have hpos_s : 0 < p.1 + (s - q.1) := by omega
        exact Nat.find_min hex_s hlt_s ⟨hpos_s, himg⟩
      intro r₁ r₂ hne
      rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
      intro hinter
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hlt_contra r₁ r₂ hlt hinter
      · exact hlt_contra r₂ r₁ hgt (by rwa [Set.inter_comm])
    exact exists_swap_of_omega_cycle hab hf_cont hf_tr hs2 hY_closed hY_image hY_shift
      hY_disj hY_int0

end MixingOrSwapDichotomy

end Dynamics
