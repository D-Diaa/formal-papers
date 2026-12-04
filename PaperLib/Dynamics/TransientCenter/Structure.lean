module

public import PaperLib.Dynamics.TransientCenter.Basic

import Mathlib.Topology.Compactness.Compact

/-!
# Continuous-Time Transient Centers: Structural Properties and Escape Criteria

This module establishes the finite-time escape characterizations and structural properties of
continuous-time transient centers and reachable transient centers on real normed spaces.

## Main declarations

- `Dynamics.isClosed_candidateSet`: the candidate set $\Xi$ is closed whenever the orbital
  derivative is continuous.
- `Dynamics.slowExitTime_apply_add_of_forall_abs_le`: exact additivity of the slow exit time under
  a nonnegative shift along which the observable speed stays within the threshold.
- `Dynamics.exists_nhds_forall_ofReal_lt_slowExitTime`: uniform local slowness on a compact time
  interval around a trajectory along which the observable speed vanishes.
- `Dynamics.isTransientCenter_iff_exists_forall_slowExitTime_lt_top`: finite-time escape
  characterization of transient centers inside the candidate set $\Xi$.
- `Dynamics.orbitalDeriv_apply_eq_zero_of_isTransientCenter`,
  `Dynamics.orbitalDeriv_eq_zero_of_isTransientCenter`: vanishing of the orbital derivative along
  the forward orbit of any transient center.
- `Dynamics.IsTransientCenter.apply_nonneg`,
  `Dynamics.IsTransientCenter.apply_of_forall_neg_eq_zero`,
  `Dynamics.IsTransientCenter.affine_observable`,
  `Dynamics.IsTransientCenter.mem_closure_orbit`: invariance of transient centers under forward
  flow, full flow under backward vanishing, nondegenerate affine observable changes, and orbit
  closures inside $\Xi$.
- `Dynamics.IsReachableTransientCenter.isTransientCenter_and_reverse`,
  `Dynamics.IsReachableTransientCenter.mem_candidateSet`,
  `Dynamics.IsReachableTransientCenter.apply_all`,
  `Dynamics.IsReachableTransientCenter.reverse`,
  `Dynamics.IsReachableTransientCenter.affine_observable`,
  `Dynamics.IsReachableTransientCenter.mem_closure_orbit`: structural properties of reachable
  transient centers.
- `Dynamics.isReachableTransientCenter_iff_exists_forall_slowExitTime_lt_top`: two-sided
  finite-time escape characterization of reachable transient centers inside $\Xi$.
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace Dynamics

/-! ### Auxiliary exit-time and compactness lemmas -/

section SlowExitTime

variable {E : Type*} [TopologicalSpace E]

/-- If a trajectory remains within the `s`-slow regime throughout `[0, τ]`, then its slow exit
time splits additively at time `τ`. -/
theorem slowExitTime_apply_add_of_forall_abs_le {φ : Flow ℝ E} {g : E → ℝ} {s τ : ℝ} {ξ : E}
    (hτ : 0 ≤ τ) (h : ∀ u ∈ Set.Icc 0 τ, |g (φ u ξ)| ≤ s) :
    slowExitTime φ g s ξ = ENNReal.ofReal τ + slowExitTime φ g s (φ τ ξ) := by
  refine le_antisymm (slowExitTime_shift_le φ g s hτ ξ) ?_
  rw [slowExitTime_def]
  refine le_sInf ?_
  rintro _ ⟨u, ⟨hu, hgt⟩, rfl⟩
  have hτu : τ < u := by
    by_contra hle
    push Not at hle
    exact not_le_of_gt hgt (h u ⟨hu, hle⟩)
  have hsub : 0 ≤ u - τ := sub_nonneg.mpr (le_of_lt hτu)
  have hstep : slowExitTime φ g s (φ τ ξ) ≤ ENNReal.ofReal (u - τ) := by
    refine slowExitTime_le_ofReal hsub ?_
    rwa [← φ.map_add, sub_add_cancel]
  calc
    ENNReal.ofReal τ + slowExitTime φ g s (φ τ ξ)
      ≤ ENNReal.ofReal τ + ENNReal.ofReal (u - τ) := add_le_add_right hstep _
    _ = ENNReal.ofReal (τ + (u - τ)) := (ENNReal.ofReal_add hτ hsub).symm
    _ = ENNReal.ofReal u := by rw [add_sub_cancel]

/-- If `g` is continuous and vanishes along the trajectory of `x` on `[0, T]` with `0 ≤ T`, then
for every positive threshold `s` there is a neighborhood of `x` on which the slow exit time
strictly exceeds `T`. -/
theorem exists_nhds_forall_ofReal_lt_slowExitTime {φ : Flow ℝ E} {g : E → ℝ} {x : E}
    (hg : Continuous g) {s T : ℝ} (hs : 0 < s) (hT : 0 ≤ T)
    (hzero : ∀ t ∈ Set.Icc 0 T, g (φ t x) = 0) :
    ∃ V ∈ 𝓝 x, ∀ ξ ∈ V, ENNReal.ofReal T < slowExitTime φ g s ξ := by
  have hopen : IsOpen {p : ℝ × E | |g (φ p.1 p.2)| < s} :=
    isOpen_lt (hg.comp (φ.continuous continuous_fst continuous_snd)).abs continuous_const
  have hsub : Set.Icc 0 T ×ˢ ({x} : Set E) ⊆ {p : ℝ × E | |g (φ p.1 p.2)| < s} := by
    rintro ⟨t, y⟩ ⟨ht, rfl⟩
    simp only [Set.mem_ofPred_eq, hzero t ht, abs_zero, hs]
  obtain ⟨u, v, -, hv_open, hu_sub, hx_sub, huv⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hopen hsub
  refine ⟨v, hv_open.mem_nhds (hx_sub rfl), fun ξ hξ ↦ ?_⟩
  refine ofReal_lt_slowExitTime_of_forall_abs_lt hT ?_ fun t ht ↦ ?_
  · exact hg.comp (φ.continuous continuous_id continuous_const)
  · exact huv (show (t, ξ) ∈ u ×ˢ v from ⟨hu_sub ht, hξ⟩)

end SlowExitTime

/-! ### Finite-time escape criterion and structural properties of transient centers -/

section TransientCenterStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma slowExitTime_orbitalDeriv_affine (φ : Flow ℝ E) (f : E → E) (v : E → ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (β s : ℝ) (ξ : E) :
    slowExitTime φ (orbitalDeriv f (fun y ↦ σ * v y + β)) s ξ =
      slowExitTime φ (orbitalDeriv f v) (s / |σ|) ξ := by
  have hobs : orbitalDeriv f (fun y ↦ σ * v y + β) = fun y ↦ σ * orbitalDeriv f v y :=
    funext (orbitalDeriv_affine f σ β v)
  have hσ_pos : 0 < |σ| := abs_pos.mpr hσ
  rw [hobs]
  conv_lhs => rw [← mul_div_cancel₀ s hσ_pos.ne']
  exact slowExitTime_scale φ (orbitalDeriv f v) hσ (s / |σ|) ξ

private lemma slowExitTime_reverse_neg_field (φ : Flow ℝ E) (f : E → E) (v : E → ℝ)
    (s : ℝ) (ξ : E) :
    slowExitTime φ.reverse (orbitalDeriv (fun y ↦ -f y) v) s ξ =
      slowExitTime φ.reverse (orbitalDeriv f v) s ξ := by
  have hobs : orbitalDeriv (fun y ↦ -f y) v = fun y ↦ -orbitalDeriv f v y :=
    funext (orbitalDeriv_neg_field f v)
  rw [hobs, slowExitTime_neg_obs]

/-- The candidate set `candidateSet φ f v` is closed whenever the orbital derivative is
continuous. -/
theorem isClosed_candidateSet {φ : Flow ℝ E} {f : E → E} {v : E → ℝ}
    (hg : Continuous (orbitalDeriv f v)) :
    IsClosed (candidateSet φ f v) := by
  have heq : candidateSet φ f v = ⋂ t : ℝ, (fun x ↦ orbitalDeriv f v (φ t x)) ⁻¹' {0} := by
    ext x
    simp only [mem_candidateSet_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
  rw [heq]
  exact isClosed_iInter fun t ↦ isClosed_singleton.preimage (hg.comp (φ.continuous_toFun t))

/-- **Finite-time escape criterion for transient centers.** A point `x` in the candidate set
`candidateSet φ f v` is a `v`-transient center if and only if there exists `S > 0` such that
every neighborhood of `x` contains a point escaping the `S`-slow regime in finite forward time. -/
theorem isTransientCenter_iff_exists_forall_slowExitTime_lt_top
    {φ : Flow ℝ E} {f : E → E} {v : E → ℝ} {x : E}
    (hx : x ∈ candidateSet φ f v) (hg : Continuous (orbitalDeriv f v)) :
    IsTransientCenter φ f v x ↔
      ∃ S > 0, ∀ U ∈ 𝓝 x, ∃ ξ ∈ U, slowExitTime φ (orbitalDeriv f v) S ξ < ⊤ := by
  rw [isTransientCenter_iff]
  constructor
  · rintro ⟨S, hS, htc⟩
    refine ⟨S / 2, half_pos hS, fun U hU ↦ ?_⟩
    obtain ⟨ξ, hξU, hξ⟩ :=
      htc (S / 2) (half_pos hS) (half_lt_self hS) 1 zero_lt_one U hU
    exact ⟨ξ, hξU, (isTransientPoint_iff.mp hξ).2⟩
  · rintro ⟨S, hS, hesc⟩
    refine ⟨S, hS, fun s hs0 hsS T hT U hU ↦ ?_⟩
    obtain ⟨V, hV, hslow⟩ := exists_nhds_forall_ofReal_lt_slowExitTime hg hs0 (le_of_lt hT)
      fun t _ ↦ (mem_candidateSet_iff φ f v x).mp hx t
    obtain ⟨ξ, ⟨hξU, hξV⟩, hfin⟩ := hesc (U ∩ V) (Filter.inter_mem hU hV)
    exact ⟨ξ, hξU, isTransientPoint_iff.mpr
      ⟨hslow ξ hξV, lt_of_le_of_lt (slowExitTime_mono_threshold φ _ (le_of_lt hsS) ξ) hfin⟩⟩

/-- Along the forward orbit of any `v`-transient center, the orbital derivative vanishes at every
point where it is continuous. -/
theorem orbitalDeriv_apply_eq_zero_of_isTransientCenter
    {φ : Flow ℝ E} {f : E → E} {v : E → ℝ} {x : E}
    (hx : IsTransientCenter φ f v x) {t : ℝ} (ht : 0 ≤ t)
    (hg : ContinuousAt (orbitalDeriv f v) (φ t x)) :
    orbitalDeriv f v (φ t x) = 0 := by
  by_contra hne
  have hpos : 0 < |orbitalDeriv f v (φ t x)| := abs_pos.mpr hne
  obtain ⟨S, hS, htc⟩ := isTransientCenter_iff.mp hx
  let s : ℝ := min S |orbitalDeriv f v (φ t x)| / 2
  have hs0 : 0 < s := half_pos (lt_min hS hpos)
  have hsS : s < S :=
    lt_of_lt_of_le (half_lt_self (lt_min hS hpos)) (min_le_left _ _)
  have hs_lt : s < |orbitalDeriv f v (φ t x)| :=
    lt_of_lt_of_le (half_lt_self (lt_min hS hpos)) (min_le_right _ _)
  have hcomp : ContinuousAt (fun ξ ↦ |orbitalDeriv f v (φ t ξ)|) x :=
    hg.abs.comp (φ.continuous_toFun t).continuousAt
  have hmem : {ξ : E | s < |orbitalDeriv f v (φ t ξ)|} ∈ 𝓝 x :=
    hcomp.preimage_mem_nhds (Ioi_mem_nhds hs_lt)
  obtain ⟨ξ, hξ, htp⟩ := htc s hs0 hsS (t + 1) (by linarith) _ hmem
  have hgt : ENNReal.ofReal (t + 1) < slowExitTime φ (orbitalDeriv f v) s ξ :=
    (isTransientPoint_iff.mp htp).1
  have hle : slowExitTime φ (orbitalDeriv f v) s ξ ≤ ENNReal.ofReal t :=
    slowExitTime_le_ofReal ht hξ
  have hlt : ENNReal.ofReal t < ENNReal.ofReal (t + 1) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  exact not_lt_of_ge hle (lt_trans hlt hgt)

/-- The orbital derivative vanishes at any `v`-transient center where it is continuous. -/
theorem orbitalDeriv_eq_zero_of_isTransientCenter
    {φ : Flow ℝ E} {f : E → E} {v : E → ℝ} {x : E}
    (hx : IsTransientCenter φ f v x) (hg : ContinuousAt (orbitalDeriv f v) x) :
    orbitalDeriv f v x = 0 := by
  have hg0 : ContinuousAt (orbitalDeriv f v) (φ 0 x) := by
    simpa only [φ.map_zero_apply] using hg
  simpa only [φ.map_zero_apply] using
    orbitalDeriv_apply_eq_zero_of_isTransientCenter hx le_rfl hg0

private lemma isTransientCenter_witness_apply_nonneg
    {φ : Flow ℝ E} {f : E → E} {v : E → ℝ} {x : E} {S : ℝ}
    (htc : ∀ s, 0 < s → s < S → ∀ T > 0, ∀ U ∈ 𝓝 x,
      ∃ ξ ∈ U, IsTransientPoint φ f v s T ξ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ s, 0 < s → s < S → ∀ T > 0, ∀ U ∈ 𝓝 (φ t x),
      ∃ ξ ∈ U, IsTransientPoint φ f v s T ξ := by
  intro s hs0 hsS T hT U hU
  have hpre : (φ t) ⁻¹' U ∈ 𝓝 x := (φ.continuous_toFun t).continuousAt.preimage_mem_nhds hU
  obtain ⟨η, hη, htp⟩ := htc s hs0 hsS (T + t) (by linarith) _ hpre
  obtain ⟨hgt, hfin⟩ := isTransientPoint_iff.mp htp
  have htlt : ENNReal.ofReal t < slowExitTime φ (orbitalDeriv f v) s η :=
    lt_trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hgt
  have hadd := slowExitTime_apply_add ht htlt
  refine ⟨φ t η, hη, isTransientPoint_iff.mpr ⟨?_, ?_⟩⟩
  · rw [hadd, ENNReal.ofReal_add (le_of_lt hT) ht, add_comm (ENNReal.ofReal T)] at hgt
    exact (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mp hgt
  · rw [hadd] at hfin
    exact lt_of_le_of_lt le_add_self hfin

/-- The set of `v`-transient centers is positively invariant under the flow `φ`. -/
theorem IsTransientCenter.apply_nonneg {φ : Flow ℝ E} {f : E → E} {v : E → ℝ} {x : E}
    (hx : IsTransientCenter φ f v x) {t : ℝ} (ht : 0 ≤ t) :
    IsTransientCenter φ f v (φ t x) := by
  obtain ⟨S, hS, htc⟩ := isTransientCenter_iff.mp hx
  exact isTransientCenter_iff.mpr ⟨S, hS, isTransientCenter_witness_apply_nonneg htc ht⟩

private lemma exists_mem_slowExitTime_lt_top_apply
    {φ : Flow ℝ E} {f : E → E} {v : E → ℝ} {x : E} {S : ℝ} (hS : 0 < S)
    (htc : ∀ s, 0 < s → s < S → ∀ T > 0, ∀ U ∈ 𝓝 x,
      ∃ ξ ∈ U, IsTransientPoint φ f v s T ξ)
    (t : ℝ) {U : Set E} (hU : U ∈ 𝓝 (φ t x)) :
    ∃ ξ ∈ U, slowExitTime φ (orbitalDeriv f v) (S / 2) ξ < ⊤ := by
  by_cases ht : 0 ≤ t
  · obtain ⟨ξ, hξU, htp⟩ :=
      isTransientCenter_witness_apply_nonneg htc ht (S / 2) (half_pos hS) (half_lt_self hS)
        1 zero_lt_one U hU
    exact ⟨ξ, hξU, (isTransientPoint_iff.mp htp).2⟩
  · push Not at ht
    have hpre : (φ t) ⁻¹' U ∈ 𝓝 x := (φ.continuous_toFun t).continuousAt.preimage_mem_nhds hU
    obtain ⟨η, hη, htp⟩ :=
      htc (S / 2) (half_pos hS) (half_lt_self hS) 1 zero_lt_one _ hpre
    have hfin : slowExitTime φ (orbitalDeriv f v) (S / 2) η < ⊤ :=
      (isTransientPoint_iff.mp htp).2
    refine ⟨φ t η, hη, ?_⟩
    have hshift :=
      slowExitTime_shift_le φ (orbitalDeriv f v) (S / 2) (neg_nonneg.mpr (le_of_lt ht)) (φ t η)
    rw [Flow.map_neg_apply_map] at hshift
    exact lt_of_le_of_lt hshift (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hfin⟩)

/-- If `x` is a `v`-transient center whose orbital derivative is continuous and vanishes along
the backward orbit of `x`, then every point on the full orbit of `x` is a `v`-transient center. -/
theorem IsTransientCenter.apply_of_forall_neg_eq_zero
    {φ : Flow ℝ E} {f : E → E} {v : E → ℝ} {x : E}
    (hx : IsTransientCenter φ f v x) (hg : Continuous (orbitalDeriv f v))
    (hneg : ∀ t > 0, orbitalDeriv f v (φ (-t) x) = 0) (t : ℝ) :
    IsTransientCenter φ f v (φ t x) := by
  have hxc : x ∈ candidateSet φ f v := by
    rw [mem_candidateSet_iff]
    intro u
    by_cases hu : 0 ≤ u
    · exact orbitalDeriv_apply_eq_zero_of_isTransientCenter hx hu hg.continuousAt
    · push Not at hu
      simpa only [neg_neg] using hneg (-u) (neg_pos.mpr hu)
  have htc_cand : φ t x ∈ candidateSet φ f v := isInvariant_candidateSet φ f v t hxc
  obtain ⟨S, hS, htc⟩ := isTransientCenter_iff.mp hx
  refine (isTransientCenter_iff_exists_forall_slowExitTime_lt_top htc_cand hg).mpr ?_
  exact ⟨S / 2, half_pos hS, fun U hU ↦ exists_mem_slowExitTime_lt_top_apply hS htc t hU⟩

/-- Nondegenerate affine transformations of the observable preserve `v`-transient centers. -/
theorem IsTransientCenter.affine_observable {φ : Flow ℝ E} {f : E → E} {v : E → ℝ} {x : E}
    (hx : IsTransientCenter φ f v x) {σ : ℝ} (hσ : σ ≠ 0) (β : ℝ) :
    IsTransientCenter φ f (fun y ↦ σ * v y + β) x := by
  obtain ⟨S, hS, htc⟩ := isTransientCenter_iff.mp hx
  have hσ_pos : 0 < |σ| := abs_pos.mpr hσ
  refine isTransientCenter_iff.mpr ⟨|σ| * S, mul_pos hσ_pos hS, fun s hs0 hsS T hT U hU ↦ ?_⟩
  have hs'_pos : 0 < s / |σ| := div_pos hs0 hσ_pos
  have hs'_lt : s / |σ| < S := (div_lt_iff₀ hσ_pos).mpr (by simpa only [mul_comm] using hsS)
  obtain ⟨ξ, hξU, htp⟩ := htc (s / |σ|) hs'_pos hs'_lt T hT U hU
  refine ⟨ξ, hξU, ?_⟩
  rw [isTransientPoint_iff, slowExitTime_orbitalDeriv_affine φ f v hσ β s ξ]
  exact isTransientPoint_iff.mp htp

/-- If `x` is a `v`-transient center in the candidate set `candidateSet φ f v` and the orbital
derivative is continuous, then every point in the closure of the full orbit of `x` is also a
`v`-transient center. -/
theorem IsTransientCenter.mem_closure_orbit
    {φ : Flow ℝ E} {f : E → E} {v : E → ℝ} {x : E}
    (hx : IsTransientCenter φ f v x) (hg : Continuous (orbitalDeriv f v))
    (hxc : x ∈ candidateSet φ f v) {y : E} (hy : y ∈ closure (Flow.orbit φ x)) :
    IsTransientCenter φ f v y := by
  have horb : Flow.orbit φ x ⊆ candidateSet φ f v := by
    intro z hz
    obtain ⟨t, rfl⟩ := (Flow.mem_orbit_iff φ).mp hz
    exact isInvariant_candidateSet φ f v t hxc
  have hyc : y ∈ candidateSet φ f v := closure_minimal horb (isClosed_candidateSet hg) hy
  obtain ⟨S, hS, htc⟩ := isTransientCenter_iff.mp hx
  refine (isTransientCenter_iff_exists_forall_slowExitTime_lt_top hyc hg).mpr
    ⟨S / 2, half_pos hS, fun U hU ↦ ?_⟩
  obtain ⟨z, hz_int, hz_orb⟩ :=
    mem_closure_iff.mp hy (interior U) isOpen_interior (mem_interior_iff_mem_nhds.mpr hU)
  obtain ⟨t, rfl⟩ := (Flow.mem_orbit_iff φ).mp hz_orb
  obtain ⟨ξ, hξ_int, hfin⟩ :=
    exists_mem_slowExitTime_lt_top_apply hS htc t (isOpen_interior.mem_nhds hz_int)
  exact ⟨ξ, interior_subset hξ_int, hfin⟩

/-! ### Structural properties and finite-time escape criterion for reachable transient centers -/

/-- Every reachable `v`-transient center is a `v`-transient center for both the forward flow
and the time-reversed flow. -/
theorem IsReachableTransientCenter.isTransientCenter_and_reverse
    {φ : Flow ℝ E} {f : E → E} {v : E → ℝ} {x : E}
    (hx : IsReachableTransientCenter φ f v x) :
    IsTransientCenter φ f v x ∧ IsTransientCenter φ.reverse (fun y ↦ -f y) v x :=
  ⟨hx.isTransientCenter,
    ((isReachableTransientCenter_reverse_iff φ f v x).mpr hx).isTransientCenter⟩

/-- Every reachable `v`-transient center belongs to the candidate set `candidateSet φ f v`
whenever the orbital derivative is continuous. -/
theorem IsReachableTransientCenter.mem_candidateSet
    {φ : Flow ℝ E} {f : E → E} {v : E → ℝ} {x : E}
    (hx : IsReachableTransientCenter φ f v x) (hg : Continuous (orbitalDeriv f v)) :
    x ∈ candidateSet φ f v := by
  obtain ⟨hfwd, hrev⟩ := hx.isTransientCenter_and_reverse
  rw [mem_candidateSet_iff]
  intro t
  by_cases ht : 0 ≤ t
  · exact orbitalDeriv_apply_eq_zero_of_isTransientCenter hfwd ht hg.continuousAt
  · push Not at ht
    have hcont_rev : Continuous (orbitalDeriv (fun y ↦ -f y) v) := by
      have hobs : orbitalDeriv (fun y ↦ -f y) v = fun y ↦ -orbitalDeriv f v y :=
        funext (orbitalDeriv_neg_field f v)
      rw [hobs]
      exact hg.neg
    have hzero := orbitalDeriv_apply_eq_zero_of_isTransientCenter hrev
      (neg_nonneg.mpr (le_of_lt ht)) hcont_rev.continuousAt
    simpa only [Flow.reverse_apply, neg_neg, orbitalDeriv_neg_field, neg_eq_zero] using hzero

/-- Every reachable `v`-transient center is also a reachable `v`-transient center for the
time-reversed system. -/
theorem IsReachableTransientCenter.reverse {φ : Flow ℝ E} {f : E → E} {v : E → ℝ} {x : E}
    (hx : IsReachableTransientCenter φ f v x) :
    IsReachableTransientCenter φ.reverse (fun y ↦ -f y) v x :=
  (isReachableTransientCenter_reverse_iff φ f v x).mpr hx

private lemma isReachableTransientCenter_witness_apply_nonneg
    {φ : Flow ℝ E} {f : E → E} {v : E → ℝ} {x : E} {S : ℝ}
    (hreach : ∀ s, 0 < s → s < S → ∀ T > 0, ∀ U ∈ 𝓝 x,
      ∃ ξ ∈ U, IsReachableTransientPoint φ f v s T ξ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ s, 0 < s → s < S → ∀ T > 0, ∀ U ∈ 𝓝 (φ t x),
      ∃ ξ ∈ U, IsReachableTransientPoint φ f v s T ξ := by
  intro s hs0 hsS T hT U hU
  have hpre : (φ t) ⁻¹' U ∈ 𝓝 x := (φ.continuous_toFun t).continuousAt.preimage_mem_nhds hU
  obtain ⟨η, hη, hrtp⟩ := hreach s hs0 hsS (T + t) (by linarith) _ hpre
  obtain ⟨hfwd_tp, hrev_tp⟩ := isReachableTransientPoint_iff.mp hrtp
  obtain ⟨hfwd_gt, hfwd_fin⟩ := isTransientPoint_iff.mp hfwd_tp
  obtain ⟨hrev_gt, hrev_fin⟩ := isTransientPoint_iff.mp hrev_tp
  have htlt : ENNReal.ofReal t < slowExitTime φ (orbitalDeriv f v) s η :=
    lt_trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hfwd_gt
  have hfwd_add := slowExitTime_apply_add ht htlt
  have hfwd_new : IsTransientPoint φ f v s T (φ t η) := by
    refine isTransientPoint_iff.mpr ⟨?_, ?_⟩
    · rw [hfwd_add, ENNReal.ofReal_add (le_of_lt hT) ht, add_comm (ENNReal.ofReal T)] at hfwd_gt
      exact (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mp hfwd_gt
    · rw [hfwd_add] at hfwd_fin
      exact lt_of_le_of_lt le_add_self hfwd_fin
  have habs : ∀ u ∈ Set.Icc 0 t,
      |orbitalDeriv (fun y ↦ -f y) v (φ.reverse u (φ t η))| ≤ s := by
    intro u hu
    rw [orbitalDeriv_neg_field, abs_neg, Flow.reverse_apply, ← φ.map_add, neg_add_eq_sub]
    have hsub_lt : ENNReal.ofReal (t - u) < slowExitTime φ (orbitalDeriv f v) s η :=
      lt_trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith [hu.1])) hfwd_gt
    exact abs_le_of_ofReal_lt_slowExitTime (sub_nonneg.mpr hu.2) hsub_lt
  have hrev_add := slowExitTime_apply_add_of_forall_abs_le ht habs
  rw [Flow.reverse_apply, Flow.map_neg_apply_map] at hrev_add
  have hrev_new : IsTransientPoint φ.reverse (fun y ↦ -f y) v s T (φ t η) := by
    refine isTransientPoint_iff.mpr ⟨?_, ?_⟩
    · rw [hrev_add]
      have hTle : ENNReal.ofReal T ≤ ENNReal.ofReal (T + t) :=
        ENNReal.ofReal_le_ofReal (by linarith)
      exact lt_of_le_of_lt hTle (lt_of_lt_of_le hrev_gt le_add_self)
    · rw [hrev_add]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hrev_fin⟩
  exact ⟨φ t η, hη, isReachableTransientPoint_iff.mpr ⟨hfwd_new, hrev_new⟩⟩

private lemma isReachableTransientCenter_witness_apply_all
    {φ : Flow ℝ E} {f : E → E} {v : E → ℝ} {x : E} {S : ℝ}
    (hreach : ∀ s, 0 < s → s < S → ∀ T > 0, ∀ U ∈ 𝓝 x,
      ∃ ξ ∈ U, IsReachableTransientPoint φ f v s T ξ)
    (t : ℝ) :
    ∀ s, 0 < s → s < S → ∀ T > 0, ∀ U ∈ 𝓝 (φ t x),
      ∃ ξ ∈ U, IsReachableTransientPoint φ f v s T ξ := by
  by_cases ht : 0 ≤ t
  · exact isReachableTransientCenter_witness_apply_nonneg hreach ht
  · push Not at ht
    have hreach_rev : ∀ s, 0 < s → s < S → ∀ T > 0, ∀ U ∈ 𝓝 x,
        ∃ ξ ∈ U, IsReachableTransientPoint φ.reverse (fun y ↦ -f y) v s T ξ := by
      intro s hs0 hsS T hT U hU
      obtain ⟨ξ, hξU, hξ⟩ := hreach s hs0 hsS T hT U hU
      exact ⟨ξ, hξU, (isReachableTransientPoint_reverse_iff φ f v s T ξ).mpr hξ⟩
    intro s hs0 hsS T hT U hU
    have hU' : U ∈ 𝓝 (φ.reverse (-t) x) := by
      simpa only [Flow.reverse_apply, neg_neg] using hU
    obtain ⟨ξ, hξU, hξ⟩ :=
      isReachableTransientCenter_witness_apply_nonneg hreach_rev (neg_nonneg.mpr (le_of_lt ht))
        s hs0 hsS T hT U hU'
    exact ⟨ξ, hξU, (isReachableTransientPoint_reverse_iff φ f v s T ξ).mp hξ⟩

/-- The set of reachable `v`-transient centers is invariant under the full flow `φ`. -/
theorem IsReachableTransientCenter.apply_all {φ : Flow ℝ E} {f : E → E} {v : E → ℝ} {x : E}
    (hx : IsReachableTransientCenter φ f v x) (t : ℝ) :
    IsReachableTransientCenter φ f v (φ t x) := by
  obtain ⟨S, hS, hreach⟩ := isReachableTransientCenter_iff.mp hx
  exact isReachableTransientCenter_iff.mpr
    ⟨S, hS, isReachableTransientCenter_witness_apply_all hreach t⟩

/-- Nondegenerate affine transformations of the observable preserve reachable `v`-transient
centers. -/
theorem IsReachableTransientCenter.affine_observable
    {φ : Flow ℝ E} {f : E → E} {v : E → ℝ} {x : E}
    (hx : IsReachableTransientCenter φ f v x) {σ : ℝ} (hσ : σ ≠ 0) (β : ℝ) :
    IsReachableTransientCenter φ f (fun y ↦ σ * v y + β) x := by
  obtain ⟨S, hS, hreach⟩ := isReachableTransientCenter_iff.mp hx
  have hσ_pos : 0 < |σ| := abs_pos.mpr hσ
  refine isReachableTransientCenter_iff.mpr
    ⟨|σ| * S, mul_pos hσ_pos hS, fun s hs0 hsS T hT U hU ↦ ?_⟩
  have hs'_pos : 0 < s / |σ| := div_pos hs0 hσ_pos
  have hs'_lt : s / |σ| < S := (div_lt_iff₀ hσ_pos).mpr (by simpa only [mul_comm] using hsS)
  obtain ⟨ξ, hξU, hrtp⟩ := hreach (s / |σ|) hs'_pos hs'_lt T hT U hU
  obtain ⟨hfwd, hrev⟩ := isReachableTransientPoint_iff.mp hrtp
  refine ⟨ξ, hξU, isReachableTransientPoint_iff.mpr ⟨?_, ?_⟩⟩
  · rw [isTransientPoint_iff, slowExitTime_orbitalDeriv_affine φ f v hσ β s ξ]
    exact isTransientPoint_iff.mp hfwd
  · rw [isTransientPoint_iff, slowExitTime_orbitalDeriv_affine φ.reverse (fun y ↦ -f y) v hσ β s ξ]
    exact isTransientPoint_iff.mp hrev

/-- Every point in the closure of the full orbit of a reachable `v`-transient center is again a
reachable `v`-transient center. -/
theorem IsReachableTransientCenter.mem_closure_orbit
    {φ : Flow ℝ E} {f : E → E} {v : E → ℝ} {x : E}
    (hx : IsReachableTransientCenter φ f v x) {y : E} (hy : y ∈ closure (Flow.orbit φ x)) :
    IsReachableTransientCenter φ f v y := by
  obtain ⟨S, hS, hreach⟩ := isReachableTransientCenter_iff.mp hx
  refine isReachableTransientCenter_iff.mpr ⟨S, hS, fun s hs0 hsS T hT U hU ↦ ?_⟩
  obtain ⟨z, hz_int, hz_orb⟩ :=
    mem_closure_iff.mp hy (interior U) isOpen_interior (mem_interior_iff_mem_nhds.mpr hU)
  obtain ⟨t, rfl⟩ := (Flow.mem_orbit_iff φ).mp hz_orb
  obtain ⟨ξ, hξ_int, hξ⟩ :=
    isReachableTransientCenter_witness_apply_all hreach t s hs0 hsS T hT
      (interior U) (isOpen_interior.mem_nhds hz_int)
  exact ⟨ξ, interior_subset hξ_int, hξ⟩

/-- **Finite-time escape criterion for reachable transient centers.** A point `x` in the
candidate set `candidateSet φ f v` is a reachable `v`-transient center if and only if there
exists `S > 0` such that every neighborhood of `x` contains a point escaping the `S`-slow regime
in finite time both forward and backward. -/
theorem isReachableTransientCenter_iff_exists_forall_slowExitTime_lt_top
    {φ : Flow ℝ E} {f : E → E} {v : E → ℝ} {x : E}
    (hx : x ∈ candidateSet φ f v) (hg : Continuous (orbitalDeriv f v)) :
    IsReachableTransientCenter φ f v x ↔
      ∃ S > 0, ∀ U ∈ 𝓝 x, ∃ ξ ∈ U,
        slowExitTime φ (orbitalDeriv f v) S ξ < ⊤ ∧
          slowExitTime φ.reverse (orbitalDeriv f v) S ξ < ⊤ := by
  rw [isReachableTransientCenter_iff]
  constructor
  · rintro ⟨S, hS, hreach⟩
    refine ⟨S / 2, half_pos hS, fun U hU ↦ ?_⟩
    obtain ⟨ξ, hξU, hrtp⟩ :=
      hreach (S / 2) (half_pos hS) (half_lt_self hS) 1 zero_lt_one U hU
    obtain ⟨hfwd, hrev⟩ := isReachableTransientPoint_iff.mp hrtp
    have hrev_fin : slowExitTime φ.reverse (orbitalDeriv f v) (S / 2) ξ < ⊤ := by
      rw [← slowExitTime_reverse_neg_field]
      exact (isTransientPoint_iff.mp hrev).2
    exact ⟨ξ, hξU, (isTransientPoint_iff.mp hfwd).2, hrev_fin⟩
  · rintro ⟨S, hS, hesc⟩
    refine ⟨S, hS, fun s hs0 hsS T hT U hU ↦ ?_⟩
    obtain ⟨V₁, hV₁, hslow₁⟩ := exists_nhds_forall_ofReal_lt_slowExitTime hg hs0 (le_of_lt hT)
      fun t _ ↦ (mem_candidateSet_iff φ f v x).mp hx t
    obtain ⟨V₂, hV₂, hslow₂⟩ :=
      exists_nhds_forall_ofReal_lt_slowExitTime (φ := φ.reverse) hg hs0 (le_of_lt hT)
        fun t _ ↦ by
          simpa only [Flow.reverse_apply] using (mem_candidateSet_iff φ f v x).mp hx (-t)
    obtain ⟨ξ, ⟨hξU, hξV₁, hξV₂⟩, hfwd_fin, hrev_fin⟩ :=
      hesc (U ∩ (V₁ ∩ V₂)) (Filter.inter_mem hU (Filter.inter_mem hV₁ hV₂))
    refine ⟨ξ, hξU, isReachableTransientPoint_iff.mpr ⟨?_, ?_⟩⟩
    · exact isTransientPoint_iff.mpr
        ⟨hslow₁ ξ hξV₁,
          lt_of_le_of_lt (slowExitTime_mono_threshold φ _ (le_of_lt hsS) ξ) hfwd_fin⟩
    · rw [isTransientPoint_iff, slowExitTime_reverse_neg_field]
      exact ⟨hslow₂ ξ hξV₂,
        lt_of_le_of_lt (slowExitTime_mono_threshold φ.reverse _ (le_of_lt hsS) ξ) hrev_fin⟩

end TransientCenterStructure

end Dynamics
