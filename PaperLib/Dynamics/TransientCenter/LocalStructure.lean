module

public import PaperLib.Dynamics.TransientCenter.LocalFlow
public import PaperLib.Dynamics.TransientCenter.Structure

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Compactness.Compact

/-!
# Local-Flow Exit Times, Hitting Times, and Transient-Center Structure

This module lifts exit times, level hitting times, transient centers, and reachable transient
centers from global flows `Flow ℝ E` to the canonical open-domain maximal local flow
`Dynamics.localFlow` of `f : E → E` on normed and Banach spaces. Uniform local slowness and
hitting-time attainment require observable continuity only on `Dynamics.regDomain f`.

## Main declarations

- `Dynamics.localSlowExitTime`, `Dynamics.IsLocalTransientPoint`,
  `Dynamics.IsLocalTransientCenter`, `Dynamics.localCandidateSet`,
  `Dynamics.IsLocalReachableTransientPoint`, `Dynamics.IsLocalReachableTransientCenter`,
  `Dynamics.localLevelHitTime`: local-flow exit/hitting times, (reachable) transient centers, and
  global-flow compatibility bridges.
- `Dynamics.exists_nhds_forall_ofReal_lt_localSlowExitTime`,
  `Dynamics.localLevelHitTime_attained`: uniform local slowness on `regDomain f` and attainment of
  finite local level hitting times.
- `Dynamics.isLocalTransientCenter_of_forall_nhds_localSlowExitTime_lt_top`,
  `Dynamics.isLocalTransientCenter_iff_exists_forall_localSlowExitTime_lt_top`,
  `Dynamics.IsLocalTransientCenter.apply_nonneg`,
  `Dynamics.IsLocalTransientCenter.of_localFlow_nonneg`,
  `Dynamics.IsLocalTransientCenter.apply_of_forall_neg_eq_zero`,
  `Dynamics.IsLocalTransientCenter.mem_closure_orbit`,
  `Dynamics.IsLocalReachableTransientCenter.apply_all`,
  `Dynamics.IsLocalReachableTransientCenter.mem_closure_orbit`,
  `Dynamics.isLocalReachableTransientCenter_iff_exists_forall_localSlowExitTime_lt_top`:
  finite-time escape characterizations and structural propagation theorems.
- `Dynamics.isLocalTransientCenter_id_zero`,
  `Dynamics.not_isLocalTransientCenter_zero_field`: concrete active and negative witnesses (under
  standard Lean axioms).
-/

@[expose] public section

open Filter Function Metric Set
open PaperLib.Dynamics
open scoped ContDiff ENNReal Topology

namespace Dynamics

section LocalTransientCenter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extended nonnegative first exit time along `localFlow`. -/
noncomputable def localSlowExitTime (f : E → E) (g : E → ℝ) (s : ℝ) (ξ : E) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' {t : ℝ | 0 ≤ t ∧ t ∈ localFlowInterval f ξ ∧ s < |g (localFlow f t ξ)|})

/-- Definitional expansion of `Dynamics.localSlowExitTime`. -/
theorem localSlowExitTime_def (f : E → E) (g : E → ℝ) (s : ℝ) (ξ : E) :
    localSlowExitTime f g s ξ = sInf (ENNReal.ofReal ''
      {t : ℝ | 0 ≤ t ∧ t ∈ localFlowInterval f ξ ∧ s < |g (localFlow f t ξ)|}) := rfl

/-- Local `(v, s, T)`-transient point: `T < localSlowExitTime f (orbitalDeriv f v) s ξ < ∞`. -/
def IsLocalTransientPoint (f : E → E) (v : E → ℝ) (s T : ℝ) (ξ : E) : Prop :=
  ENNReal.ofReal T < localSlowExitTime f (orbitalDeriv f v) s ξ ∧
    localSlowExitTime f (orbitalDeriv f v) s ξ < ⊤

/-- Definitional expansion of `Dynamics.IsLocalTransientPoint`. -/
theorem isLocalTransientPoint_def (f : E → E) (v : E → ℝ) (s T : ℝ) (ξ : E) :
    IsLocalTransientPoint f v s T ξ = (ENNReal.ofReal T < localSlowExitTime f (orbitalDeriv f v) s ξ
      ∧ localSlowExitTime f (orbitalDeriv f v) s ξ < ⊤) := rfl

/-- Characterization of `Dynamics.IsLocalTransientPoint`. -/
theorem isLocalTransientPoint_iff {f : E → E} {v : E → ℝ} {s T : ℝ} {ξ : E} :
    IsLocalTransientPoint f v s T ξ ↔ ENNReal.ofReal T < localSlowExitTime f (orbitalDeriv f v) s ξ
      ∧ localSlowExitTime f (orbitalDeriv f v) s ξ < ⊤ := Iff.rfl

/-- Local `v`-transient center for `f`. -/
def IsLocalTransientCenter (f : E → E) (v : E → ℝ) (x : E) : Prop :=
  ∃ S > 0, ∀ s, 0 < s → s < S → ∀ T > 0, ∀ U ∈ 𝓝 x, ∃ ξ ∈ U, IsLocalTransientPoint f v s T ξ

/-- Definitional expansion of `Dynamics.IsLocalTransientCenter`. -/
theorem isLocalTransientCenter_def (f : E → E) (v : E → ℝ) (x : E) :
    IsLocalTransientCenter f v x = ∃ S > 0, ∀ s, 0 < s → s < S → ∀ T > 0, ∀ U ∈ 𝓝 x,
      ∃ ξ ∈ U, IsLocalTransientPoint f v s T ξ := rfl

/-- Characterization of `Dynamics.IsLocalTransientCenter`. -/
theorem isLocalTransientCenter_iff {f : E → E} {v : E → ℝ} {x : E} :
    IsLocalTransientCenter f v x ↔ ∃ S > 0, ∀ s, 0 < s → s < S → ∀ T > 0, ∀ U ∈ 𝓝 x,
      ∃ ξ ∈ U, IsLocalTransientPoint f v s T ξ := Iff.rfl

/-- Local candidate set `{x | localFlowInterval f x = univ ∧ ∀ t, orbitalDeriv f v (φ_t x) = 0}`. -/
def localCandidateSet (f : E → E) (v : E → ℝ) : Set E :=
  {x : E | localFlowInterval f x = univ ∧ ∀ t : ℝ, orbitalDeriv f v (localFlow f t x) = 0}

/-- Definitional expansion of `Dynamics.localCandidateSet`. -/
theorem localCandidateSet_def (f : E → E) (v : E → ℝ) :
    localCandidateSet f v = {x : E | localFlowInterval f x = univ ∧
      ∀ t : ℝ, orbitalDeriv f v (localFlow f t x) = 0} := rfl

/-- Membership characterization for `Dynamics.localCandidateSet`. -/
@[simp, grind =]
theorem mem_localCandidateSet_iff {f : E → E} {v : E → ℝ} {x : E} :
    x ∈ localCandidateSet f v ↔
      localFlowInterval f x = univ ∧ ∀ t : ℝ, orbitalDeriv f v (localFlow f t x) = 0 := Iff.rfl

/-- Local reachable `(v, s, T)`-transient point (transient for both `f` and `-f`). -/
def IsLocalReachableTransientPoint (f : E → E) (v : E → ℝ) (s T : ℝ) (ξ : E) : Prop :=
  IsLocalTransientPoint f v s T ξ ∧ IsLocalTransientPoint (fun y ↦ -f y) v s T ξ

/-- Definitional expansion of `Dynamics.IsLocalReachableTransientPoint`. -/
theorem isLocalReachableTransientPoint_def (f : E → E) (v : E → ℝ) (s T : ℝ) (ξ : E) :
    IsLocalReachableTransientPoint f v s T ξ =
      (IsLocalTransientPoint f v s T ξ ∧ IsLocalTransientPoint (fun y ↦ -f y) v s T ξ) := rfl

/-- Characterization of `Dynamics.IsLocalReachableTransientPoint`. -/
theorem isLocalReachableTransientPoint_iff {f : E → E} {v : E → ℝ} {s T : ℝ} {ξ : E} :
    IsLocalReachableTransientPoint f v s T ξ ↔
      IsLocalTransientPoint f v s T ξ ∧ IsLocalTransientPoint (fun y ↦ -f y) v s T ξ := Iff.rfl

/-- Local reachable `v`-transient center for `f`. -/
def IsLocalReachableTransientCenter (f : E → E) (v : E → ℝ) (x : E) : Prop :=
  ∃ S > 0, ∀ s, 0 < s → s < S → ∀ T > 0, ∀ U ∈ 𝓝 x,
    ∃ ξ ∈ U, IsLocalReachableTransientPoint f v s T ξ

/-- Definitional expansion of `Dynamics.IsLocalReachableTransientCenter`. -/
theorem isLocalReachableTransientCenter_def (f : E → E) (v : E → ℝ) (x : E) :
    IsLocalReachableTransientCenter f v x = ∃ S > 0, ∀ s, 0 < s → s < S → ∀ T > 0, ∀ U ∈ 𝓝 x,
      ∃ ξ ∈ U, IsLocalReachableTransientPoint f v s T ξ := rfl

/-- Characterization of `Dynamics.IsLocalReachableTransientCenter`. -/
theorem isLocalReachableTransientCenter_iff {f : E → E} {v : E → ℝ} {x : E} :
    IsLocalReachableTransientCenter f v x ↔ ∃ S > 0, ∀ s, 0 < s → s < S → ∀ T > 0, ∀ U ∈ 𝓝 x,
      ∃ ξ ∈ U, IsLocalReachableTransientPoint f v s T ξ := Iff.rfl

/-- Extended nonnegative first level hitting time along `localFlow`. -/
noncomputable def localLevelHitTime (f : E → E) (ψ : E → ℝ) (κ : ℝ) (z : E) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' {t : ℝ | 0 ≤ t ∧ t ∈ localFlowInterval f z ∧ κ ≤ ψ (localFlow f t z)})

/-- Definitional expansion of `Dynamics.localLevelHitTime`. -/
theorem localLevelHitTime_def (f : E → E) (ψ : E → ℝ) (κ : ℝ) (z : E) :
    localLevelHitTime f ψ κ z = sInf (ENNReal.ofReal ''
      {t : ℝ | 0 ≤ t ∧ t ∈ localFlowInterval f z ∧ κ ≤ ψ (localFlow f t z)}) := rfl

/-- Global-flow compatibility for `Dynamics.localSlowExitTime`. -/
theorem localSlowExitTime_eq_slowExitTime {φ : Flow ℝ E} {f : E → E}
    (hφ : IsFlowOf φ f) (hf : ContDiff ℝ 1 f) (g : E → ℝ) (s : ℝ) (ξ : E) :
    localSlowExitTime f g s ξ = slowExitTime φ g s ξ := by
  simp only [localSlowExitTime_def, slowExitTime_def, localFlowInterval_eq_univ_of_isFlowOf hφ hf,
    mem_univ, true_and, localFlow_eq_of_isFlowOf hφ hf]

/-- Global-flow compatibility for `Dynamics.IsLocalTransientPoint`. -/
theorem isLocalTransientPoint_iff_isTransientPoint {φ : Flow ℝ E} {f : E → E}
    (hφ : IsFlowOf φ f) (hf : ContDiff ℝ 1 f) {v : E → ℝ} {s T : ℝ} {ξ : E} :
    IsLocalTransientPoint f v s T ξ ↔ IsTransientPoint φ f v s T ξ := by
  rw [isLocalTransientPoint_iff, isTransientPoint_iff, localSlowExitTime_eq_slowExitTime hφ hf]

/-- Global-flow compatibility for `Dynamics.IsLocalTransientCenter`. -/
theorem isLocalTransientCenter_iff_isTransientCenter {φ : Flow ℝ E} {f : E → E}
    (hφ : IsFlowOf φ f) (hf : ContDiff ℝ 1 f) {v : E → ℝ} {x : E} :
    IsLocalTransientCenter f v x ↔ IsTransientCenter φ f v x := by
  simp only [isLocalTransientCenter_iff, isTransientCenter_iff,
    isLocalTransientPoint_iff_isTransientPoint hφ hf]

/-- Global-flow compatibility for `Dynamics.localCandidateSet`. -/
theorem localCandidateSet_eq_candidateSet {φ : Flow ℝ E} {f : E → E}
    (hφ : IsFlowOf φ f) (hf : ContDiff ℝ 1 f) (v : E → ℝ) :
    localCandidateSet f v = candidateSet φ f v := by
  ext x; simp only [mem_localCandidateSet_iff, mem_candidateSet_iff,
    localFlowInterval_eq_univ_of_isFlowOf hφ hf, true_and, localFlow_eq_of_isFlowOf hφ hf]

/-- Global-flow compatibility for `Dynamics.IsLocalReachableTransientPoint`. -/
theorem isLocalReachableTransientPoint_iff_isReachableTransientPoint {φ : Flow ℝ E} {f : E → E}
    (hφ : IsFlowOf φ f) (hf : ContDiff ℝ 1 f) {v : E → ℝ} {s T : ℝ} {ξ : E} :
    IsLocalReachableTransientPoint f v s T ξ ↔ IsReachableTransientPoint φ f v s T ξ := by
  rw [isLocalReachableTransientPoint_iff, isReachableTransientPoint_iff,
    isLocalTransientPoint_iff_isTransientPoint hφ hf,
    isLocalTransientPoint_iff_isTransientPoint hφ.reverse hf.neg]

/-- Global-flow compatibility for `Dynamics.IsLocalReachableTransientCenter`. -/
theorem isLocalReachableTransientCenter_iff_isReachableTransientCenter {φ : Flow ℝ E} {f : E → E}
    (hφ : IsFlowOf φ f) (hf : ContDiff ℝ 1 f) {v : E → ℝ} {x : E} :
    IsLocalReachableTransientCenter f v x ↔ IsReachableTransientCenter φ f v x := by
  simp only [isLocalReachableTransientCenter_iff, isReachableTransientCenter_iff,
    isLocalReachableTransientPoint_iff_isReachableTransientPoint hφ hf]

/-- Global-flow compatibility for `Dynamics.localLevelHitTime`. -/
theorem localLevelHitTime_eq_levelHitTime {φ : Flow ℝ E} {f : E → E}
    (hφ : IsFlowOf φ f) (hf : ContDiff ℝ 1 f) (ψ : E → ℝ) (κ : ℝ) (z : E) :
    localLevelHitTime f ψ κ z = levelHitTime φ ψ κ z := by
  simp only [localLevelHitTime_def, levelHitTime_def, localFlowInterval_eq_univ_of_isFlowOf hφ hf,
    mem_univ, true_and, localFlow_eq_of_isFlowOf hφ hf]

private lemma sInf_image_ofReal_eq_top_iff {S : Set ℝ} :
    sInf (ENNReal.ofReal '' S) = ⊤ ↔ ∀ t, t ∉ S := by
  rw [sInf_eq_top]
  exact ⟨fun h t ht ↦ ENNReal.ofReal_ne_top (h _ ⟨t, ht, rfl⟩),
    fun h _ ⟨t, ht, _⟩ ↦ (h t ht).elim⟩

/-- `localSlowExitTime` is infinite iff `|g (localFlow f t ξ)| ≤ s` for all nonnegative
`t ∈ localFlowInterval f ξ`. -/
theorem localSlowExitTime_eq_top_iff (f : E → E) (g : E → ℝ) (s : ℝ) (ξ : E) :
    localSlowExitTime f g s ξ = ⊤ ↔
      ∀ t : ℝ, 0 ≤ t → t ∈ localFlowInterval f ξ → |g (localFlow f t ξ)| ≤ s := by
  rw [localSlowExitTime_def, sInf_image_ofReal_eq_top_iff]
  simp only [Set.mem_ofPred_eq, not_and, not_lt]

/-- `localSlowExitTime` is finite iff `s < |g (localFlow f t ξ)|` at some nonnegative
`t ∈ localFlowInterval f ξ`. -/
theorem localSlowExitTime_lt_top_iff (f : E → E) (g : E → ℝ) (s : ℝ) (ξ : E) :
    localSlowExitTime f g s ξ < ⊤ ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ∈ localFlowInterval f ξ ∧ s < |g (localFlow f t ξ)| := by
  rw [lt_top_iff_ne_top, ne_eq, localSlowExitTime_eq_top_iff]; push Not; rfl

/-- Any nonnegative `t ∈ localFlowInterval f ξ` with `s < |g (localFlow f t ξ)|` bounds
`localSlowExitTime` from above. -/
theorem localSlowExitTime_le_ofReal {f : E → E} {g : E → ℝ} {s t : ℝ} {ξ : E}
    (ht0 : 0 ≤ t) (htJ : t ∈ localFlowInterval f ξ) (hgt : s < |g (localFlow f t ξ)|) :
    localSlowExitTime f g s ξ ≤ ENNReal.ofReal t := sInf_le ⟨t, ⟨ht0, htJ, hgt⟩, rfl⟩

/-- Strictly before `localSlowExitTime`, `|g (localFlow f t ξ)| ≤ s` at valid times. -/
theorem abs_le_of_ofReal_lt_localSlowExitTime {f : E → E} {g : E → ℝ} {s t : ℝ} {ξ : E}
    (ht0 : 0 ≤ t) (htJ : t ∈ localFlowInterval f ξ)
    (hlt : ENNReal.ofReal t < localSlowExitTime f g s ξ) : |g (localFlow f t ξ)| ≤ s := by
  by_contra h; push Not at h; exact not_le_of_gt hlt (localSlowExitTime_le_ofReal ht0 htJ h)

/-- If `0 ≤ T` and `T < localSlowExitTime f g s ξ < ⊤`, then `Icc 0 T ⊆ localFlowInterval f ξ`. -/
theorem Icc_subset_localFlowInterval_of_lt_localSlowExitTime_of_lt_top
    {f : E → E} {g : E → ℝ} {s T : ℝ} {ξ : E} (hT : 0 ≤ T)
    (hlt : ENNReal.ofReal T < localSlowExitTime f g s ξ)
    (hfin : localSlowExitTime f g s ξ < ⊤) : Icc 0 T ⊆ localFlowInterval f ξ := by
  obtain ⟨u, hu0, huJ, hgt⟩ := (localSlowExitTime_lt_top_iff f g s ξ).mp hfin
  have hTu : T < u := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hT).mp
    (lt_of_lt_of_le hlt (localSlowExitTime_le_ofReal hu0 huJ hgt))
  exact fun t ht ↦ (ordConnected_localFlowInterval f ξ).out
    (zero_mem_localFlowInterval_of_mem huJ) huJ ⟨ht.1, ht.2.trans hTu.le⟩

/-- Increasing the threshold cannot decrease `localSlowExitTime`. -/
theorem localSlowExitTime_mono_threshold (f : E → E) (g : E → ℝ) {s₁ s₂ : ℝ}
    (hs : s₁ ≤ s₂) (ξ : E) : localSlowExitTime f g s₁ ξ ≤ localSlowExitTime f g s₂ ξ :=
  sInf_le_sInf <| image_mono fun _ ht ↦ ⟨ht.1, ht.2.1, lt_of_le_of_lt hs ht.2.2⟩

/-- Negating the observable speed leaves `localSlowExitTime` unchanged. -/
@[simp]
theorem localSlowExitTime_neg_obs (f : E → E) (g : E → ℝ) (s : ℝ) (ξ : E) :
    localSlowExitTime f (fun x ↦ -g x) s ξ = localSlowExitTime f g s ξ := by
  simp only [localSlowExitTime_def, abs_neg]

/-- Rescaling both the observable speed and threshold by `σ ≠ 0` preserves `localSlowExitTime`. -/
theorem localSlowExitTime_scale (f : E → E) (g : E → ℝ) {σ : ℝ} (hσ : σ ≠ 0) (s : ℝ) (ξ : E) :
    localSlowExitTime f (fun x ↦ σ * g x) (|σ| * s) ξ = localSlowExitTime f g s ξ := by
  simp only [localSlowExitTime_def, abs_mul, mul_lt_mul_iff_right₀ (abs_pos.mpr hσ)]

/-- Subadditivity of `localSlowExitTime` under a nonnegative shift inside `localFlowInterval`. -/
theorem localSlowExitTime_shift_le {f : E → E} (g : E → ℝ) (s : ℝ) {τ : ℝ} {ξ : E}
    (hτ0 : 0 ≤ τ) (hτJ : τ ∈ localFlowInterval f ξ) :
    localSlowExitTime f g s ξ ≤ ENNReal.ofReal τ + localSlowExitTime f g s (localFlow f τ ξ) := by
  rw [← tsub_le_iff_left]; refine le_sInf ?_
  rintro _ ⟨u, ⟨hu0, huJ, hgt⟩, rfl⟩
  rw [tsub_le_iff_left, ← ENNReal.ofReal_add hτ0 hu0]
  have hτu : τ + u ∈ localFlowInterval f ξ := (mem_localFlowInterval_localFlow_iff hτJ).mp huJ
  exact localSlowExitTime_le_ofReal (add_nonneg hτ0 hu0) hτu (by rwa [localFlow_add hτJ hτu])

/-- Exact additivity of `localSlowExitTime` when the trajectory stays `s`-slow on `[0, τ]`. -/
theorem localSlowExitTime_apply_add_of_forall_abs_le {f : E → E} {g : E → ℝ} {s τ : ℝ} {ξ : E}
    (hτ0 : 0 ≤ τ) (hτJ : τ ∈ localFlowInterval f ξ)
    (h : ∀ u ∈ Icc 0 τ, |g (localFlow f u ξ)| ≤ s) :
    localSlowExitTime f g s ξ = ENNReal.ofReal τ + localSlowExitTime f g s (localFlow f τ ξ) := by
  refine le_antisymm (localSlowExitTime_shift_le g s hτ0 hτJ) (le_sInf ?_)
  rintro _ ⟨t, ⟨ht0, htJ, hgt⟩, rfl⟩
  have hτt : τ < t := by by_contra hle; push Not at hle; exact not_le_of_gt hgt (h t ⟨ht0, hle⟩)
  have hsub0 : 0 ≤ t - τ := sub_nonneg.mpr hτt.le
  have hsubJ : t - τ ∈ localFlowInterval f (localFlow f τ ξ) := by
    rw [mem_localFlowInterval_localFlow_iff hτJ, add_sub_cancel]; exact htJ
  have hstep : localSlowExitTime f g s (localFlow f τ ξ) ≤ ENNReal.ofReal (t - τ) := by
    refine localSlowExitTime_le_ofReal hsub0 hsubJ ?_
    rw [← localFlow_add hτJ (by rwa [add_sub_cancel]), add_sub_cancel]; exact hgt
  calc ENNReal.ofReal τ + localSlowExitTime f g s (localFlow f τ ξ)
      ≤ ENNReal.ofReal τ + ENNReal.ofReal (t - τ) := add_le_add_right hstep _
    _ = ENNReal.ofReal t := by rw [← ENNReal.ofReal_add hτ0 hsub0, add_sub_cancel]

/-- Exact additivity of `localSlowExitTime` strictly before a finite exit time. -/
theorem localSlowExitTime_apply_add {f : E → E} {g : E → ℝ} {s τ : ℝ} {ξ : E}
    (hτ0 : 0 ≤ τ) (hlt : ENNReal.ofReal τ < localSlowExitTime f g s ξ)
    (hfin : localSlowExitTime f g s ξ < ⊤) :
    localSlowExitTime f g s ξ = ENNReal.ofReal τ + localSlowExitTime f g s (localFlow f τ ξ) := by
  have hIcc := Icc_subset_localFlowInterval_of_lt_localSlowExitTime_of_lt_top hτ0 hlt hfin
  exact localSlowExitTime_apply_add_of_forall_abs_le hτ0 (hIcc ⟨hτ0, le_rfl⟩) fun u hu ↦
    abs_le_of_ofReal_lt_localSlowExitTime hu.1 (hIcc hu)
      (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hu.2) hlt)

/-- **Uniform local slowness along a vanishing trajectory**: if `g` is continuous on `regDomain f`
and vanishes along `localFlow f · x` on `[0, T]` (`0 ≤ T`, `T ∈ localFlowInterval f x`), then for
every `s > 0` there is `V ∈ 𝓝 x` on which `Icc 0 T ⊆ localFlowInterval f ξ` and
`ENNReal.ofReal T < localSlowExitTime f g s ξ`. -/
theorem exists_nhds_forall_ofReal_lt_localSlowExitTime [CompleteSpace E] {f : E → E} {g : E → ℝ}
    {x : E} (hg : ∀ z ∈ regDomain f, ContinuousAt g z) {s T : ℝ} (hs : 0 < s) (hT : 0 ≤ T)
    (hTJ : T ∈ localFlowInterval f x) (hzero : ∀ t ∈ Icc 0 T, g (localFlow f t x) = 0) :
    ∃ V ∈ 𝓝 x, ∀ ξ ∈ V,
      Icc 0 T ⊆ localFlowInterval f ξ ∧ ENNReal.ofReal T < localSlowExitTime f g s ξ := by
  let Ω : Set (E × ℝ) := {p | p.2 ∈ localFlowInterval f p.1 ∧ |g (localFlow f p.2 p.1)| < s}
  have hΩ_open : IsOpen Ω := isOpen_iff_mem_nhds.mpr fun ⟨y, t⟩ ⟨ht, hlt⟩ ↦ Filter.inter_mem
    ((isOpen_localFlowDomain f).mem_nhds ht)
    ((ContinuousAt.comp (g := fun z ↦ |g z|) (f := fun p : E × ℝ ↦ localFlow f p.2 p.1)
      (hg _ (localFlow_mem_regDomain ht)).abs (continuousAt_localFlow ht)).preimage_mem_nhds
      (Iio_mem_nhds hlt))
  have hsub : ({x} : Set E) ×ˢ Icc 0 T ⊆ Ω := fun ⟨y, t⟩ ⟨rfl, ht⟩ ↦
    ⟨(ordConnected_localFlowInterval f y).out (zero_mem_localFlowInterval_of_mem hTJ) hTJ ht,
      by simp only [hzero t ht, abs_zero, hs]⟩
  obtain ⟨V, U_t, hV_open, hUt_open, hx_sub, hUt_sub, hVU⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hΩ_open hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUt_open T (hUt_sub ⟨hT, le_rfl⟩)
  refine ⟨V, hV_open.mem_nhds (hx_sub rfl), fun ξ hξ ↦ ?_⟩
  have hIcc_ext : ∀ t ∈ Icc 0 (T + ε / 2), (ξ, t) ∈ Ω := fun t ht ↦ hVU ⟨hξ, by
    by_cases htT : t ≤ T
    · exact hUt_sub ⟨ht.1, htT⟩
    · push Not at htT; refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr htT)]; linarith [ht.2]⟩
  have hT_lt : ENNReal.ofReal T < ENNReal.ofReal (T + ε / 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  refine ⟨fun t ht ↦ (hIcc_ext t ⟨ht.1, by linarith [ht.2]⟩).1, lt_of_lt_of_le hT_lt (le_sInf ?_)⟩
  rintro _ ⟨t, ⟨ht0, _, hgt⟩, rfl⟩
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra hlt; push Not at hlt; exact not_lt_of_ge hgt.le (hIcc_ext t ⟨ht0, hlt.le⟩).2

/-- If `v` is `C¹` and `z ∈ regDomain f`, then `orbitalDeriv f v` is continuous at `z`. -/
theorem continuousAt_orbitalDeriv_of_mem_regDomain {f : E → E} {v : E → ℝ} {z : E}
    (hv : ContDiff ℝ 1 v) (hz : z ∈ regDomain f) : ContinuousAt (orbitalDeriv f v) z := by
  rw [funext (orbitalDeriv_def f v)]
  exact (hv.continuous_fderiv one_ne_zero).continuousAt.clm_apply
    (mem_regDomain_iff.mp hz).continuousAt

/-- `localLevelHitTime` is infinite iff `ψ (localFlow f t z) < κ` for all nonnegative
`t ∈ localFlowInterval f z`. -/
theorem localLevelHitTime_eq_top_iff (f : E → E) (ψ : E → ℝ) (κ : ℝ) (z : E) :
    localLevelHitTime f ψ κ z = ⊤ ↔
      ∀ t : ℝ, 0 ≤ t → t ∈ localFlowInterval f z → ψ (localFlow f t z) < κ := by
  rw [localLevelHitTime_def, sInf_image_ofReal_eq_top_iff]
  simp only [Set.mem_ofPred_eq, not_and, not_le]

/-- `localLevelHitTime` is finite iff `κ ≤ ψ (localFlow f t z)` at some nonnegative
`t ∈ localFlowInterval f z`. -/
theorem localLevelHitTime_lt_top_iff (f : E → E) (ψ : E → ℝ) (κ : ℝ) (z : E) :
    localLevelHitTime f ψ κ z < ⊤ ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ∈ localFlowInterval f z ∧ κ ≤ ψ (localFlow f t z) := by
  rw [lt_top_iff_ne_top, ne_eq, localLevelHitTime_eq_top_iff]; push Not; rfl

/-- Any nonnegative `t ∈ localFlowInterval f z` with `κ ≤ ψ (localFlow f t z)` bounds
`localLevelHitTime` from above. -/
theorem localLevelHitTime_le_ofReal {f : E → E} {ψ : E → ℝ} {κ t : ℝ} {z : E}
    (ht0 : 0 ≤ t) (htJ : t ∈ localFlowInterval f z) (hκ : κ ≤ ψ (localFlow f t z)) :
    localLevelHitTime f ψ κ z ≤ ENNReal.ofReal t := sInf_le ⟨t, ⟨ht0, htJ, hκ⟩, rfl⟩

/-- Strictly before `localLevelHitTime`, `ψ (localFlow f t z) < κ` at valid times. -/
theorem lt_of_ofReal_lt_localLevelHitTime {f : E → E} {ψ : E → ℝ} {κ t : ℝ} {z : E}
    (ht0 : 0 ≤ t) (htJ : t ∈ localFlowInterval f z)
    (hlt : ENNReal.ofReal t < localLevelHitTime f ψ κ z) : ψ (localFlow f t z) < κ := by
  by_contra h; push Not at h; exact not_le_of_gt hlt (localLevelHitTime_le_ofReal ht0 htJ h)

/-- Attainment of finite `localLevelHitTime` when `ψ` is continuous on `regDomain f` and
`ψ z < κ`. -/
theorem localLevelHitTime_attained {f : E → E} {ψ : E → ℝ} {κ : ℝ} {z : E}
    (hψ : ∀ y ∈ regDomain f, ContinuousAt ψ y) (hψz : ψ z < κ)
    (hfin : localLevelHitTime f ψ κ z < ⊤) :
    let τ := (localLevelHitTime f ψ κ z).toReal
    0 < τ ∧ τ ∈ localFlowInterval f z ∧ ψ (localFlow f τ z) = κ ∧
      ∀ s ∈ Ico 0 τ, s ∈ localFlowInterval f z ∧ ψ (localFlow f s z) < κ := by
  set τ : ℝ := (localLevelHitTime f ψ κ z).toReal
  have hτ0 : 0 ≤ τ := ENNReal.toReal_nonneg
  have hτ_eq : ENNReal.ofReal τ = localLevelHitTime f ψ κ z := ENNReal.ofReal_toReal hfin.ne
  have hlt_succ : localLevelHitTime f ψ κ z < ENNReal.ofReal (τ + 1) := by
    rw [← hτ_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  obtain ⟨_, ⟨t₁, ⟨ht₁0, ht₁J, hκ₁⟩, rfl⟩, -⟩ := sInf_lt_iff.mp hlt_succ
  have hτ_le_t₁ : τ ≤ t₁ := (ENNReal.ofReal_le_ofReal_iff ht₁0).mp
    (hτ_eq.le.trans (localLevelHitTime_le_ofReal ht₁0 ht₁J hκ₁))
  have hIcc_J : Icc 0 τ ⊆ localFlowInterval f z := fun s hs ↦
    (ordConnected_localFlowInterval f z).out (zero_mem_localFlowInterval_of_mem ht₁J) ht₁J
      ⟨hs.1, hs.2.trans hτ_le_t₁⟩
  have hτJ : τ ∈ localFlowInterval f z := hIcc_J ⟨hτ0, le_rfl⟩
  have hcont_at : ∀ s ∈ localFlowInterval f z, ContinuousAt (fun r ↦ ψ (localFlow f r z)) s :=
    fun s hs ↦ ContinuousAt.comp (g := ψ) (f := fun r ↦ localFlow f r z)
      (hψ _ (localFlow_mem_regDomain hs)) (hasDerivAt_localFlow hs).continuousAt
  have hstrict : ∀ t₀ ≥ 0, t₀ ∈ localFlowInterval f z →
      ENNReal.ofReal t₀ ≤ localLevelHitTime f ψ κ z → ψ (localFlow f t₀ z) < κ →
      ENNReal.ofReal t₀ < localLevelHitTime f ψ κ z := fun t₀ ht₀ ht₀J hle₀ hlt₀ ↦ by
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhds_iff.mp ((hcont_at t₀ ht₀J).preimage_mem_nhds (Iio_mem_nhds hlt₀))
    refine lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith : t₀ < t₀ + δ / 2))
      (le_sInf ?_)
    rintro _ ⟨t, ⟨ht0, htJ, hκ⟩, rfl⟩
    have ht₀t : t₀ ≤ t :=
      (ENNReal.ofReal_le_ofReal_iff ht0).mp (hle₀.trans (localLevelHitTime_le_ofReal ht0 htJ hκ))
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra htlt; push Not at htlt
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₀t)]; linarith
    exact not_lt_of_ge hκ (hball hdist)
  have hτ_pos : 0 < τ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg le_rfl).mp
    (hτ_eq ▸ hstrict 0 le_rfl (hIcc_J ⟨le_rfl, hτ0⟩) (by simp) (by rwa [localFlow_zero]))
  have hbefore : ∀ s ∈ Ico 0 τ, s ∈ localFlowInterval f z ∧ ψ (localFlow f s z) < κ := fun s hs ↦
    ⟨hIcc_J ⟨hs.1, hs.2.le⟩, lt_of_ofReal_lt_localLevelHitTime hs.1 (hIcc_J ⟨hs.1, hs.2.le⟩) <| by
      rw [← hτ_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hs.1 hs.2)).mpr hs.2⟩
  have hge : κ ≤ ψ (localFlow f τ z) := by
    by_contra hlt; push Not at hlt; exact lt_irrefl _ (hτ_eq ▸ hstrict τ hτ0 hτJ hτ_eq.le hlt)
  have hle_κ : ψ (localFlow f τ z) ≤ κ := by
    by_contra hgt; push Not at hgt
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhds_iff.mp ((hcont_at τ hτJ).preimage_mem_nhds (Ioi_mem_nhds hgt))
    let ε : ℝ := min (τ / 2) (δ / 2)
    have hdist : dist (τ - ε) τ < δ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (lt_min (half_pos hτ_pos)
        (half_pos hδ))]
      linarith [min_le_right (τ / 2) (δ / 2)]
    exact not_lt_of_ge (hball hdist).le
      (hbefore (τ - ε) ⟨by linarith [min_le_left (τ / 2) (δ / 2)],
        by linarith [lt_min (half_pos hτ_pos) (half_pos hδ)]⟩).2
  exact ⟨hτ_pos, hτJ, le_antisymm hle_κ hge, hbefore⟩

private lemma localSlowExitTime_orbitalDeriv_affine (f : E → E) (v : E → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (β s : ℝ) (ξ : E) :
    localSlowExitTime f (orbitalDeriv f (fun y ↦ σ * v y + β)) s ξ =
      localSlowExitTime f (orbitalDeriv f v) (s / |σ|) ξ := by
  rw [funext (orbitalDeriv_affine f σ β v)]
  conv_lhs => rw [← mul_div_cancel₀ s (abs_pos.mpr hσ).ne']
  exact localSlowExitTime_scale f (orbitalDeriv f v) hσ (s / |σ|) ξ

private lemma isLocalTransientPoint_affine_iff {f : E → E} {v : E → ℝ} {σ : ℝ} (hσ : σ ≠ 0)
    (β s T : ℝ) (ξ : E) :
    IsLocalTransientPoint f (fun y ↦ σ * v y + β) s T ξ ↔
      IsLocalTransientPoint f v (s / |σ|) T ξ := by
  rw [isLocalTransientPoint_iff, isLocalTransientPoint_iff,
    localSlowExitTime_orbitalDeriv_affine f v hσ β s ξ]

private lemma localSlowExitTime_neg_field_obs (f : E → E) (v : E → ℝ) (s : ℝ) (ξ : E) :
    localSlowExitTime (fun y ↦ -f y) (orbitalDeriv (fun y ↦ -f y) v) s ξ =
      localSlowExitTime (fun y ↦ -f y) (orbitalDeriv f v) s ξ := by
  rw [funext (orbitalDeriv_neg_field f v), localSlowExitTime_neg_obs]

private lemma eventually_mem_localFlowInterval_and_mem [CompleteSpace E] {f : E → E} {x : E}
    {t : ℝ} (ht : t ∈ localFlowInterval f x) {U : Set E} (hU : U ∈ 𝓝 (localFlow f t x)) :
    {η : E | t ∈ localFlowInterval f η ∧ localFlow f t η ∈ U} ∈ 𝓝 x :=
  Filter.inter_mem
    (((isOpen_localFlowDomain f).preimage (continuous_id.prodMk continuous_const)).mem_nhds ht)
    ((ContinuousAt.comp (g := fun p : E × ℝ ↦ localFlow f p.2 p.1) (f := fun η : E ↦ (η, t))
      (continuousAt_localFlow ht) (continuousAt_id.prodMk continuousAt_const)).preimage_mem_nhds hU)

private lemma isLocalTransientPoint_localFlow_of_add {f : E → E} {v : E → ℝ} {s T t : ℝ} {η : E}
    (hT : 0 < T) (ht0 : 0 ≤ t) (htp : IsLocalTransientPoint f v s (T + t) η) :
    IsLocalTransientPoint f v s T (localFlow f t η) := by
  obtain ⟨hgt, hfin⟩ := isLocalTransientPoint_iff.mp htp
  have htlt : ENNReal.ofReal t < localSlowExitTime f (orbitalDeriv f v) s η :=
    lt_trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hgt
  have hadd := localSlowExitTime_apply_add ht0 htlt hfin
  refine isLocalTransientPoint_iff.mpr
    ⟨?_, by rw [hadd] at hfin; exact lt_of_le_of_lt le_add_self hfin⟩
  rw [hadd, ENNReal.ofReal_add hT.le ht0, add_comm (ENNReal.ofReal T)] at hgt
  exact (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mp hgt

/-- **Forward finite-time escape sufficiency**: if `Ici 0 ⊆ localFlowInterval f x`,
`orbitalDeriv f v` vanishes along the forward orbit of `x` and is continuous on `regDomain f`, and
every neighborhood of `x` contains a point escaping the `S`-slow regime (`S > 0`) in finite time,
then `x` is a local `v`-transient center. -/
theorem isLocalTransientCenter_of_forall_nhds_localSlowExitTime_lt_top [CompleteSpace E]
    {f : E → E} {v : E → ℝ} {x : E} (hIci : Ici 0 ⊆ localFlowInterval f x)
    (hzero : ∀ t ≥ 0, orbitalDeriv f v (localFlow f t x) = 0)
    (hg : ∀ z ∈ regDomain f, ContinuousAt (orbitalDeriv f v) z) {S : ℝ} (hS : 0 < S)
    (hesc : ∀ U ∈ 𝓝 x, ∃ ξ ∈ U, localSlowExitTime f (orbitalDeriv f v) S ξ < ⊤) :
    IsLocalTransientCenter f v x := by
  refine isLocalTransientCenter_iff.mpr ⟨S, hS, fun s hs0 hsS T hT U hU ↦ ?_⟩
  obtain ⟨V, hV, hslow⟩ := exists_nhds_forall_ofReal_lt_localSlowExitTime hg hs0 hT.le
    (hIci hT.le) fun t ht ↦ hzero t ht.1
  obtain ⟨ξ, ⟨hξU, hξV⟩, hfin⟩ := hesc (U ∩ V) (Filter.inter_mem hU hV)
  exact ⟨ξ, hξU, isLocalTransientPoint_iff.mpr
    ⟨(hslow ξ hξV).2, lt_of_le_of_lt (localSlowExitTime_mono_threshold f _ hsS.le ξ) hfin⟩⟩

/-- **Finite-time escape criterion for local transient centers** inside `localCandidateSet`. -/
theorem isLocalTransientCenter_iff_exists_forall_localSlowExitTime_lt_top [CompleteSpace E]
    {f : E → E} {v : E → ℝ} {x : E} (hx : x ∈ localCandidateSet f v)
    (hg : ∀ z ∈ regDomain f, ContinuousAt (orbitalDeriv f v) z) :
    IsLocalTransientCenter f v x ↔
      ∃ S > 0, ∀ U ∈ 𝓝 x, ∃ ξ ∈ U, localSlowExitTime f (orbitalDeriv f v) S ξ < ⊤ := by
  refine ⟨?_, fun ⟨S, hS, hesc⟩ ↦
    isLocalTransientCenter_of_forall_nhds_localSlowExitTime_lt_top
      (fun t _ ↦ hx.1 ▸ mem_univ t) (fun t _ ↦ hx.2 t) hg hS hesc⟩
  rintro ⟨S, hS, htc⟩
  refine ⟨S / 2, half_pos hS, fun U hU ↦ ?_⟩
  obtain ⟨ξ, hξU, htp⟩ := htc (S / 2) (half_pos hS) (half_lt_self hS) 1 zero_lt_one U hU
  exact ⟨ξ, hξU, (isLocalTransientPoint_iff.mp htp).2⟩

/-- Along the forward maximal orbit of any local `v`-transient center, `orbitalDeriv f v` vanishes
at every point where it is continuous. -/
theorem orbitalDeriv_localFlow_eq_zero_of_isLocalTransientCenter [CompleteSpace E]
    {f : E → E} {v : E → ℝ} {x : E} (hx : IsLocalTransientCenter f v x) {t : ℝ} (ht0 : 0 ≤ t)
    (htJ : t ∈ localFlowInterval f x) (hg : ContinuousAt (orbitalDeriv f v) (localFlow f t x)) :
    orbitalDeriv f v (localFlow f t x) = 0 := by
  by_contra hne
  obtain ⟨S, hS, htc⟩ := isLocalTransientCenter_iff.mp hx
  let s : ℝ := min S |orbitalDeriv f v (localFlow f t x)| / 2
  have hm_pos : 0 < min S |orbitalDeriv f v (localFlow f t x)| := lt_min hS (abs_pos.mpr hne)
  have hs_lt : s < |orbitalDeriv f v (localFlow f t x)| :=
    lt_of_lt_of_le (half_lt_self hm_pos) (min_le_right _ _)
  obtain ⟨ξ, ⟨hξJ, hξgt⟩, htp⟩ := htc s (half_pos hm_pos)
    (lt_of_lt_of_le (half_lt_self hm_pos) (min_le_left _ _)) (t + 1) (by linarith) _
    (eventually_mem_localFlowInterval_and_mem htJ (hg.abs.preimage_mem_nhds (Ioi_mem_nhds hs_lt)))
  exact not_lt_of_ge (localSlowExitTime_le_ofReal ht0 hξJ hξgt)
    (((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)).trans
      (isLocalTransientPoint_iff.mp htp).1)

/-- At any local `v`-transient center `x` with `0 ∈ localFlowInterval f x` and continuous
`orbitalDeriv f v` at `x`, `orbitalDeriv f v x = 0`. -/
theorem orbitalDeriv_eq_zero_of_isLocalTransientCenter [CompleteSpace E]
    {f : E → E} {v : E → ℝ} {x : E} (hx : IsLocalTransientCenter f v x)
    (h0 : (0 : ℝ) ∈ localFlowInterval f x) (hg : ContinuousAt (orbitalDeriv f v) x) :
    orbitalDeriv f v x = 0 := by
  simpa only [localFlow_zero] using
    orbitalDeriv_localFlow_eq_zero_of_isLocalTransientCenter hx le_rfl h0 (by simpa using hg)

private lemma isLocalTransientCenter_witness_apply_nonneg [CompleteSpace E]
    {f : E → E} {v : E → ℝ} {x : E} {S : ℝ}
    (htc : ∀ s, 0 < s → s < S → ∀ T > 0, ∀ U ∈ 𝓝 x, ∃ ξ ∈ U, IsLocalTransientPoint f v s T ξ)
    {t : ℝ} (ht0 : 0 ≤ t) (htJ : t ∈ localFlowInterval f x) :
    ∀ s, 0 < s → s < S → ∀ T > 0, ∀ U ∈ 𝓝 (localFlow f t x),
      ∃ ξ ∈ U, IsLocalTransientPoint f v s T ξ := fun s hs0 hsS T hT U hU ↦ by
  obtain ⟨η, ⟨_, hηU⟩, htp⟩ :=
    htc s hs0 hsS (T + t) (by linarith) _ (eventually_mem_localFlowInterval_and_mem htJ hU)
  exact ⟨localFlow f t η, hηU, isLocalTransientPoint_localFlow_of_add hT ht0 htp⟩

/-- Forward propagation of `IsLocalTransientCenter` along `localFlow`. -/
theorem IsLocalTransientCenter.apply_nonneg [CompleteSpace E] {f : E → E} {v : E → ℝ} {x : E}
    (hx : IsLocalTransientCenter f v x) {t : ℝ} (ht0 : 0 ≤ t) (htJ : t ∈ localFlowInterval f x) :
    IsLocalTransientCenter f v (localFlow f t x) := by
  obtain ⟨S, hS, htc⟩ := isLocalTransientCenter_iff.mp hx
  exact isLocalTransientCenter_iff.mpr
    ⟨S, hS, isLocalTransientCenter_witness_apply_nonneg htc ht0 htJ⟩

/-- Backward-from-future propagation of `IsLocalTransientCenter` along a `[0, t]` orbit segment on
which `orbitalDeriv f v` vanishes. -/
theorem IsLocalTransientCenter.of_localFlow_nonneg [CompleteSpace E] {f : E → E} {v : E → ℝ}
    {x : E} {t : ℝ} (ht0 : 0 ≤ t) (htJ : t ∈ localFlowInterval f x)
    (hzero : ∀ u ∈ Icc 0 t, orbitalDeriv f v (localFlow f u x) = 0)
    (hg : ∀ z ∈ regDomain f, ContinuousAt (orbitalDeriv f v) z)
    (hft : IsLocalTransientCenter f v (localFlow f t x)) : IsLocalTransientCenter f v x := by
  obtain ⟨S, hS, htc⟩ := isLocalTransientCenter_iff.mp hft
  refine isLocalTransientCenter_iff.mpr ⟨S, hS, fun s hs0 hsS T hT U hU ↦ ?_⟩
  obtain ⟨V, hV, hslow⟩ := exists_nhds_forall_ofReal_lt_localSlowExitTime hg hs0 ht0 htJ hzero
  have hnegJ : -t ∈ localFlowInterval f (localFlow f t x) := by
    rw [mem_localFlowInterval_localFlow_iff htJ, add_neg_cancel]
    exact zero_mem_localFlowInterval_of_mem htJ
  have hUV : U ∩ V ∈ 𝓝 (localFlow f (-t) (localFlow f t x)) := by
    rw [localFlow_neg_apply_localFlow htJ]; exact Filter.inter_mem hU hV
  obtain ⟨η, ⟨hη_negJ, hηUV⟩, htp⟩ :=
    htc s hs0 hsS T hT _ (eventually_mem_localFlowInterval_and_mem hnegJ hUV)
  let ξ : E := localFlow f (-t) η
  obtain ⟨hξ_Icc, hξ_slow⟩ := hslow ξ hηUV.2
  have hadd := localSlowExitTime_apply_add_of_forall_abs_le ht0 (hξ_Icc ⟨ht0, le_rfl⟩) fun u hu ↦
    abs_le_of_ofReal_lt_localSlowExitTime hu.1 (hξ_Icc hu)
      (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hu.2) hξ_slow)
  have hft_ξ : localFlow f t ξ = η := by
    simpa only [ξ, neg_neg] using localFlow_neg_apply_localFlow hη_negJ
  rw [hft_ξ] at hadd
  obtain ⟨hη_gt, hη_fin⟩ := isLocalTransientPoint_iff.mp htp
  refine ⟨ξ, hηUV.1, isLocalTransientPoint_iff.mpr ⟨?_, ?_⟩⟩
  · rw [hadd]; exact lt_of_lt_of_le hη_gt le_add_self
  · rw [hadd]; exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hη_fin⟩

/-- Full-orbit invariance of `IsLocalTransientCenter` when `localFlowInterval f x = univ` and
`orbitalDeriv f v` vanishes on the backward orbit. -/
theorem IsLocalTransientCenter.apply_of_forall_neg_eq_zero [CompleteSpace E] {f : E → E}
    {v : E → ℝ} {x : E} (hx : IsLocalTransientCenter f v x) (huniv : localFlowInterval f x = univ)
    (hg : ∀ z ∈ regDomain f, ContinuousAt (orbitalDeriv f v) z)
    (hneg : ∀ t > 0, orbitalDeriv f v (localFlow f (-t) x) = 0) (t : ℝ) :
    IsLocalTransientCenter f v (localFlow f t x) := by
  have htJ : t ∈ localFlowInterval f x := huniv ▸ mem_univ t
  by_cases ht0 : 0 ≤ t
  · exact hx.apply_nonneg ht0 htJ
  · push Not at ht0
    have hneg_tJ : -t ∈ localFlowInterval f (localFlow f t x) := by
      rw [mem_localFlowInterval_localFlow_iff htJ, add_neg_cancel, huniv]; exact mem_univ 0
    refine IsLocalTransientCenter.of_localFlow_nonneg (neg_nonneg.mpr ht0.le) hneg_tJ ?_ hg ?_
    · intro u hu
      rw [← localFlow_add htJ (huniv ▸ mem_univ _)]
      rcases eq_or_lt_of_le (by linarith [hu.2] : t + u ≤ 0) with heq | hlt
      · rw [heq, localFlow_zero]
        exact orbitalDeriv_eq_zero_of_isLocalTransientCenter hx (huniv ▸ mem_univ 0)
          (hg x (mem_regDomain_of_mem_localFlowInterval htJ))
      · simpa only [neg_neg] using hneg (-(t + u)) (neg_pos.mpr hlt)
    · rwa [localFlow_neg_apply_localFlow htJ]

/-- Nondegenerate affine transformations of the observable preserve `IsLocalTransientCenter`. -/
theorem IsLocalTransientCenter.affine_observable {f : E → E} {v : E → ℝ} {x : E}
    (hx : IsLocalTransientCenter f v x) {σ : ℝ} (hσ : σ ≠ 0) (β : ℝ) :
    IsLocalTransientCenter f (fun y ↦ σ * v y + β) x := by
  obtain ⟨S, hS, htc⟩ := isLocalTransientCenter_iff.mp hx
  have hσ_pos : 0 < |σ| := abs_pos.mpr hσ
  refine isLocalTransientCenter_iff.mpr ⟨|σ| * S, mul_pos hσ_pos hS, fun s hs0 hsS T hT U hU ↦ ?_⟩
  obtain ⟨ξ, hξU, htp⟩ := htc (s / |σ|) (div_pos hs0 hσ_pos)
    ((div_lt_iff₀ hσ_pos).mpr (by simpa only [mul_comm] using hsS)) T hT U hU
  exact ⟨ξ, hξU, (isLocalTransientPoint_affine_iff hσ β s T ξ).mpr htp⟩

private lemma exists_mem_localSlowExitTime_lt_top_apply [CompleteSpace E] {f : E → E} {v : E → ℝ}
    {x : E} (huniv : localFlowInterval f x = univ) {S : ℝ} (hS : 0 < S)
    (htc : ∀ s, 0 < s → s < S → ∀ T > 0, ∀ U ∈ 𝓝 x, ∃ ξ ∈ U, IsLocalTransientPoint f v s T ξ)
    (t : ℝ) {U : Set E} (hU : U ∈ 𝓝 (localFlow f t x)) :
    ∃ ξ ∈ U, localSlowExitTime f (orbitalDeriv f v) (S / 2) ξ < ⊤ := by
  have htJ : t ∈ localFlowInterval f x := huniv ▸ mem_univ t
  by_cases ht0 : 0 ≤ t
  · obtain ⟨ξ, hξU, htp⟩ := isLocalTransientCenter_witness_apply_nonneg htc ht0 htJ
      (S / 2) (half_pos hS) (half_lt_self hS) 1 zero_lt_one U hU
    exact ⟨ξ, hξU, (isLocalTransientPoint_iff.mp htp).2⟩
  · push Not at ht0
    obtain ⟨η, ⟨hηtJ, hηU⟩, htp⟩ := htc (S / 2) (half_pos hS) (half_lt_self hS) 1 zero_lt_one _
      (eventually_mem_localFlowInterval_and_mem htJ hU)
    have hnegJ : -t ∈ localFlowInterval f (localFlow f t η) := by
      rw [mem_localFlowInterval_localFlow_iff hηtJ, add_neg_cancel]
      exact zero_mem_localFlowInterval_of_mem hηtJ
    have hshift := localSlowExitTime_shift_le (orbitalDeriv f v) (S / 2)
      (neg_nonneg.mpr ht0.le) hnegJ
    rw [localFlow_neg_apply_localFlow hηtJ] at hshift
    exact ⟨localFlow f t η, hηU, lt_of_le_of_lt hshift
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, (isLocalTransientPoint_iff.mp htp).2⟩)⟩

/-- Orbit-closure propagation of `IsLocalTransientCenter`. -/
theorem IsLocalTransientCenter.mem_closure_orbit [CompleteSpace E] {f : E → E} {v : E → ℝ}
    {x y : E} (hx : IsLocalTransientCenter f v x) (hxc : x ∈ localCandidateSet f v)
    (hIy : Ici 0 ⊆ localFlowInterval f y)
    (hy0 : ∀ t ≥ 0, orbitalDeriv f v (localFlow f t y) = 0)
    (hg : ∀ z ∈ regDomain f, ContinuousAt (orbitalDeriv f v) z)
    (hy : y ∈ closure (range fun t : ℝ ↦ localFlow f t x)) : IsLocalTransientCenter f v y := by
  obtain ⟨S, hS, htc⟩ := isLocalTransientCenter_iff.mp hx
  refine isLocalTransientCenter_of_forall_nhds_localSlowExitTime_lt_top hIy hy0 hg (half_pos hS)
    fun U hU ↦ ?_
  obtain ⟨_, ⟨hz_int, ⟨t, rfl⟩⟩⟩ :=
    mem_closure_iff.mp hy (interior U) isOpen_interior (mem_interior_iff_mem_nhds.mpr hU)
  obtain ⟨ξ, hξ_int, hfin⟩ :=
    exists_mem_localSlowExitTime_lt_top_apply hxc.1 hS htc t (isOpen_interior.mem_nhds hz_int)
  exact ⟨ξ, interior_subset hξ_int, hfin⟩

/-- Time-reversal symmetry for `IsLocalReachableTransientPoint`. -/
theorem isLocalReachableTransientPoint_reverse_iff (f : E → E) (v : E → ℝ) (s T : ℝ) (ξ : E) :
    IsLocalReachableTransientPoint (fun y ↦ -f y) v s T ξ ↔
      IsLocalReachableTransientPoint f v s T ξ := by
  have hneg : (fun y ↦ -(-f y)) = f := funext fun y ↦ neg_neg (f y)
  rw [isLocalReachableTransientPoint_iff, isLocalReachableTransientPoint_iff, hneg, and_comm]

/-- Time-reversal symmetry for `IsLocalReachableTransientCenter`. -/
theorem isLocalReachableTransientCenter_reverse_iff (f : E → E) (v : E → ℝ) (x : E) :
    IsLocalReachableTransientCenter (fun y ↦ -f y) v x ↔ IsLocalReachableTransientCenter f v x := by
  simp only [isLocalReachableTransientCenter_iff, isLocalReachableTransientPoint_reverse_iff]

/-- Every local reachable `v`-transient center is a local `v`-transient center. -/
theorem IsLocalReachableTransientCenter.isLocalTransientCenter {f : E → E} {v : E → ℝ} {x : E}
    (hx : IsLocalReachableTransientCenter f v x) : IsLocalTransientCenter f v x := by
  rcases hx with ⟨S, hS, hreach⟩
  exact ⟨S, hS, fun s hs0 hsS T hT U hU ↦
    let ⟨ξ, hξU, hξ⟩ := hreach s hs0 hsS T hT U hU; ⟨ξ, hξU, hξ.1⟩⟩

/-- Every local reachable `v`-transient center is also one for `-f`. -/
theorem IsLocalReachableTransientCenter.reverse {f : E → E} {v : E → ℝ} {x : E}
    (hx : IsLocalReachableTransientCenter f v x) :
    IsLocalReachableTransientCenter (fun y ↦ -f y) v x :=
  (isLocalReachableTransientCenter_reverse_iff f v x).mpr hx

/-- Every local reachable `v`-transient center is a local `v`-transient center for both `f` and
`-f`. -/
theorem IsLocalReachableTransientCenter.isLocalTransientCenter_and_reverse {f : E → E} {v : E → ℝ}
    {x : E} (hx : IsLocalReachableTransientCenter f v x) :
    IsLocalTransientCenter f v x ∧ IsLocalTransientCenter (fun y ↦ -f y) v x :=
  ⟨hx.isLocalTransientCenter, hx.reverse.isLocalTransientCenter⟩

/-- If `x` is a local reachable `v`-transient center with `localFlowInterval f x = univ` and
`orbitalDeriv f v` continuous on `regDomain f`, then `x ∈ localCandidateSet f v`. -/
theorem IsLocalReachableTransientCenter.mem_localCandidateSet [CompleteSpace E] {f : E → E}
    {v : E → ℝ} {x : E} (hx : IsLocalReachableTransientCenter f v x)
    (huniv : localFlowInterval f x = univ)
    (hg : ∀ z ∈ regDomain f, ContinuousAt (orbitalDeriv f v) z) : x ∈ localCandidateSet f v := by
  obtain ⟨hfwd, hrev⟩ := hx.isLocalTransientCenter_and_reverse
  refine mem_localCandidateSet_iff.mpr ⟨huniv, fun t ↦ ?_⟩
  have htJ : t ∈ localFlowInterval f x := huniv ▸ mem_univ t
  by_cases ht0 : 0 ≤ t
  · exact orbitalDeriv_localFlow_eq_zero_of_isLocalTransientCenter hfwd ht0 htJ
      (hg _ (localFlow_mem_regDomain htJ))
  · push Not at ht0
    have hnegtJ : -t ∈ localFlowInterval (fun y ↦ -f y) x := by
      rwa [mem_localFlowInterval_neg_iff, neg_neg]
    have hg_rev : ContinuousAt (orbitalDeriv (fun y ↦ -f y) v)
        (localFlow (fun y ↦ -f y) (-t) x) := by
      rw [funext (orbitalDeriv_neg_field f v), localFlow_neg, neg_neg]
      exact (hg _ (localFlow_mem_regDomain htJ)).neg
    simpa only [localFlow_neg, neg_neg, orbitalDeriv_neg_field, neg_eq_zero] using
      orbitalDeriv_localFlow_eq_zero_of_isLocalTransientCenter hrev (neg_nonneg.mpr ht0.le) hnegtJ
        hg_rev

private lemma isLocalReachableTransientCenter_witness_apply_nonneg [CompleteSpace E]
    {f : E → E} {v : E → ℝ} {x : E} {S : ℝ}
    (hreach : ∀ s, 0 < s → s < S → ∀ T > 0, ∀ U ∈ 𝓝 x,
      ∃ ξ ∈ U, IsLocalReachableTransientPoint f v s T ξ)
    {t : ℝ} (ht0 : 0 ≤ t) (htJ : t ∈ localFlowInterval f x) :
    ∀ s, 0 < s → s < S → ∀ T > 0, ∀ U ∈ 𝓝 (localFlow f t x),
      ∃ ξ ∈ U, IsLocalReachableTransientPoint f v s T ξ := fun s hs0 hsS T hT U hU ↦ by
  obtain ⟨η, ⟨hηJ, hηU⟩, hrtp⟩ :=
    hreach s hs0 hsS (T + t) (by linarith) _ (eventually_mem_localFlowInterval_and_mem htJ hU)
  obtain ⟨hfwd_tp, hrev_tp⟩ := isLocalReachableTransientPoint_iff.mp hrtp
  obtain ⟨hfwd_gt, hfwd_fin⟩ := isLocalTransientPoint_iff.mp hfwd_tp
  obtain ⟨hrev_gt, hrev_fin⟩ := isLocalTransientPoint_iff.mp hrev_tp
  have htlt : ENNReal.ofReal t < localSlowExitTime f (orbitalDeriv f v) s η :=
    lt_trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hfwd_gt
  have hIcc_η := Icc_subset_localFlowInterval_of_lt_localSlowExitTime_of_lt_top ht0 htlt hfwd_fin
  have htJ_rev : t ∈ localFlowInterval (fun y ↦ -f y) (localFlow f t η) := by
    rw [mem_localFlowInterval_neg_iff, mem_localFlowInterval_localFlow_iff hηJ, add_neg_cancel]
    exact zero_mem_localFlowInterval_of_mem hηJ
  have habs : ∀ u ∈ Icc 0 t,
      |orbitalDeriv (fun y ↦ -f y) v (localFlow (fun y ↦ -f y) u (localFlow f t η))| ≤ s := by
    intro u hu
    have hsub_mem : t - u ∈ localFlowInterval f η :=
      hIcc_η ⟨sub_nonneg.mpr hu.2, by linarith [hu.1]⟩
    have hadd_mem : t + -u ∈ localFlowInterval f η := by rwa [← sub_eq_add_neg]
    rw [orbitalDeriv_neg_field, abs_neg, localFlow_neg, ← localFlow_add hηJ hadd_mem,
      ← sub_eq_add_neg]
    exact abs_le_of_ofReal_lt_localSlowExitTime (sub_nonneg.mpr hu.2) hsub_mem
      (lt_trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith [hu.1])) hfwd_gt)
  have hrev_add := localSlowExitTime_apply_add_of_forall_abs_le ht0 htJ_rev habs
  rw [localFlow_neg, localFlow_neg_apply_localFlow hηJ] at hrev_add
  refine ⟨localFlow f t η, hηU, isLocalReachableTransientPoint_iff.mpr
    ⟨isLocalTransientPoint_localFlow_of_add hT ht0 hfwd_tp, isLocalTransientPoint_iff.mpr ⟨?_, ?_⟩⟩⟩
  · rw [hrev_add]
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith))
      (lt_of_lt_of_le hrev_gt le_add_self)
  · rw [hrev_add]; exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hrev_fin⟩

private lemma isLocalReachableTransientCenter_witness_apply_all [CompleteSpace E]
    {f : E → E} {v : E → ℝ} {x : E} {S : ℝ}
    (hreach : ∀ s, 0 < s → s < S → ∀ T > 0, ∀ U ∈ 𝓝 x,
      ∃ ξ ∈ U, IsLocalReachableTransientPoint f v s T ξ)
    {t : ℝ} (htJ : t ∈ localFlowInterval f x) :
    ∀ s, 0 < s → s < S → ∀ T > 0, ∀ U ∈ 𝓝 (localFlow f t x),
      ∃ ξ ∈ U, IsLocalReachableTransientPoint f v s T ξ := by
  by_cases ht0 : 0 ≤ t
  · exact isLocalReachableTransientCenter_witness_apply_nonneg hreach ht0 htJ
  · push Not at ht0
    have hreach_rev : ∀ s, 0 < s → s < S → ∀ T > 0, ∀ U ∈ 𝓝 x,
        ∃ ξ ∈ U, IsLocalReachableTransientPoint (fun y ↦ -f y) v s T ξ :=
      fun s hs0 hsS T hT U hU ↦
        let ⟨ξ, hξU, hξ⟩ := hreach s hs0 hsS T hT U hU
        ⟨ξ, hξU, (isLocalReachableTransientPoint_reverse_iff f v s T ξ).mpr hξ⟩
    have hnegtJ : -t ∈ localFlowInterval (fun y ↦ -f y) x := by
      rwa [mem_localFlowInterval_neg_iff, neg_neg]
    intro s hs0 hsS T hT U hU
    obtain ⟨ξ, hξU, hξ⟩ := isLocalReachableTransientCenter_witness_apply_nonneg hreach_rev
      (neg_nonneg.mpr ht0.le) hnegtJ s hs0 hsS T hT U
      (by simpa only [localFlow_neg, neg_neg] using hU)
    exact ⟨ξ, hξU, (isLocalReachableTransientPoint_reverse_iff f v s T ξ).mp hξ⟩

/-- Full invariance of `IsLocalReachableTransientCenter` along `localFlowInterval f x`. -/
theorem IsLocalReachableTransientCenter.apply_all [CompleteSpace E] {f : E → E} {v : E → ℝ}
    {x : E} (hx : IsLocalReachableTransientCenter f v x) {t : ℝ} (ht : t ∈ localFlowInterval f x) :
    IsLocalReachableTransientCenter f v (localFlow f t x) := by
  obtain ⟨S, hS, hreach⟩ := isLocalReachableTransientCenter_iff.mp hx
  exact isLocalReachableTransientCenter_iff.mpr
    ⟨S, hS, isLocalReachableTransientCenter_witness_apply_all hreach ht⟩

/-- Nondegenerate affine transformations of the observable preserve
`IsLocalReachableTransientCenter`. -/
theorem IsLocalReachableTransientCenter.affine_observable {f : E → E} {v : E → ℝ} {x : E}
    (hx : IsLocalReachableTransientCenter f v x) {σ : ℝ} (hσ : σ ≠ 0) (β : ℝ) :
    IsLocalReachableTransientCenter f (fun y ↦ σ * v y + β) x := by
  obtain ⟨S, hS, hreach⟩ := isLocalReachableTransientCenter_iff.mp hx
  have hσ_pos : 0 < |σ| := abs_pos.mpr hσ
  refine isLocalReachableTransientCenter_iff.mpr
    ⟨|σ| * S, mul_pos hσ_pos hS, fun s hs0 hsS T hT U hU ↦ ?_⟩
  obtain ⟨ξ, hξU, hrtp⟩ := hreach (s / |σ|) (div_pos hs0 hσ_pos)
    ((div_lt_iff₀ hσ_pos).mpr (by simpa only [mul_comm] using hsS)) T hT U hU
  obtain ⟨hfwd, hrev⟩ := isLocalReachableTransientPoint_iff.mp hrtp
  exact ⟨ξ, hξU, isLocalReachableTransientPoint_iff.mpr
    ⟨(isLocalTransientPoint_affine_iff hσ β s T ξ).mpr hfwd,
      (isLocalTransientPoint_affine_iff hσ β s T ξ).mpr hrev⟩⟩

/-- Orbit-closure invariance of `IsLocalReachableTransientCenter` for globally defined orbits. -/
theorem IsLocalReachableTransientCenter.mem_closure_orbit [CompleteSpace E] {f : E → E}
    {v : E → ℝ} {x y : E} (hx : IsLocalReachableTransientCenter f v x)
    (huniv : localFlowInterval f x = univ)
    (hy : y ∈ closure (range fun t : ℝ ↦ localFlow f t x)) :
    IsLocalReachableTransientCenter f v y := by
  obtain ⟨S, hS, hreach⟩ := isLocalReachableTransientCenter_iff.mp hx
  refine isLocalReachableTransientCenter_iff.mpr ⟨S, hS, fun s hs0 hsS T hT U hU ↦ ?_⟩
  obtain ⟨_, ⟨hz_int, ⟨t, rfl⟩⟩⟩ :=
    mem_closure_iff.mp hy (interior U) isOpen_interior (mem_interior_iff_mem_nhds.mpr hU)
  obtain ⟨ξ, hξ_int, hξ⟩ := isLocalReachableTransientCenter_witness_apply_all hreach
    (huniv ▸ mem_univ t) s hs0 hsS T hT (interior U) (isOpen_interior.mem_nhds hz_int)
  exact ⟨ξ, interior_subset hξ_int, hξ⟩

/-- **Finite-time escape criterion for local reachable transient centers** inside
`localCandidateSet`. -/
theorem isLocalReachableTransientCenter_iff_exists_forall_localSlowExitTime_lt_top
    [CompleteSpace E] {f : E → E} {v : E → ℝ} {x : E} (hx : x ∈ localCandidateSet f v)
    (hg : ∀ z ∈ regDomain f, ContinuousAt (orbitalDeriv f v) z) :
    IsLocalReachableTransientCenter f v x ↔
      ∃ S > 0, ∀ U ∈ 𝓝 x, ∃ ξ ∈ U,
        localSlowExitTime f (orbitalDeriv f v) S ξ < ⊤ ∧
          localSlowExitTime (fun y ↦ -f y) (orbitalDeriv f v) S ξ < ⊤ := by
  rw [isLocalReachableTransientCenter_iff]
  constructor
  · rintro ⟨S, hS, hreach⟩
    refine ⟨S / 2, half_pos hS, fun U hU ↦ ?_⟩
    obtain ⟨ξ, hξU, hrtp⟩ := hreach (S / 2) (half_pos hS) (half_lt_self hS) 1 zero_lt_one U hU
    obtain ⟨hfwd, hrev⟩ := isLocalReachableTransientPoint_iff.mp hrtp
    refine ⟨ξ, hξU, (isLocalTransientPoint_iff.mp hfwd).2, ?_⟩
    rw [← localSlowExitTime_neg_field_obs]; exact (isLocalTransientPoint_iff.mp hrev).2
  · rintro ⟨S, hS, hesc⟩
    refine ⟨S, hS, fun s hs0 hsS T hT U hU ↦ ?_⟩
    obtain ⟨V₁, hV₁, hslow₁⟩ := exists_nhds_forall_ofReal_lt_localSlowExitTime hg hs0 hT.le
      (hx.1 ▸ mem_univ T) fun t _ ↦ hx.2 t
    have hTJ_rev : T ∈ localFlowInterval (fun y ↦ -f y) x := by
      rw [mem_localFlowInterval_neg_iff, hx.1]; exact mem_univ _
    obtain ⟨V₂, hV₂, hslow₂⟩ := exists_nhds_forall_ofReal_lt_localSlowExitTime
      (f := fun y ↦ -f y) (fun z hz ↦ hg z (regDomain_neg f ▸ hz)) hs0 hT.le hTJ_rev
      fun t _ ↦ by simpa only [localFlow_neg] using hx.2 (-t)
    obtain ⟨ξ, ⟨hξU, hξV₁, hξV₂⟩, hfwd_fin, hrev_fin⟩ :=
      hesc (U ∩ (V₁ ∩ V₂)) (Filter.inter_mem hU (Filter.inter_mem hV₁ hV₂))
    refine ⟨ξ, hξU, isLocalReachableTransientPoint_iff.mpr ⟨?_, ?_⟩⟩
    · exact isLocalTransientPoint_iff.mpr
        ⟨(hslow₁ ξ hξV₁).2,
          lt_of_le_of_lt (localSlowExitTime_mono_threshold f _ hsS.le ξ) hfwd_fin⟩
    · rw [isLocalTransientPoint_iff, localSlowExitTime_neg_field_obs]
      exact ⟨(hslow₂ ξ hξV₂).2,
        lt_of_le_of_lt (localSlowExitTime_mono_threshold (fun y ↦ -f y) _ hsS.le ξ) hrev_fin⟩

end LocalTransientCenter

/-! ### Active and Negative Witnesses -/

section Witnesses

/-- Active witness: the origin is a local transient center for `x' = x` on `ℝ` with `v(x) = x`. -/
theorem isLocalTransientCenter_id_zero :
    IsLocalTransientCenter (fun x : ℝ ↦ x) (fun x : ℝ ↦ x) 0 :=
  (isLocalTransientCenter_iff_isTransientCenter isFlowOf_expFlow contDiff_id).mpr
    isTransientCenter_expFlow_zero

/-- Negative witness: stationary systems `x' = 0` have no local transient centers. -/
theorem not_isLocalTransientCenter_zero_field {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : E → ℝ) (x : E) :
    ¬ IsLocalTransientCenter (fun _ : E ↦ (0 : E)) v x := by
  rw [isLocalTransientCenter_iff_isTransientCenter isFlowOf_id_zero contDiff_const]
  exact not_isTransientCenter_zero_field (Flow.id ℝ E) v x

end Witnesses

end Dynamics
