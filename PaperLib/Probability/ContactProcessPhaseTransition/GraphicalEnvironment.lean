module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Tactic.Linarith

/-!
# Harris Graphical Environments, Open Infection Paths, and Pathwise Coalescing Self-Duality

This module develops Harris's space-time graphical representation for continuous-time contact
processes over arbitrary vertex types `V` and simple graphs `SimpleGraph V`, coupling all initial
configurations `A : Set V` and all transmission rates `rate : ℝ` simultaneously on a single marked
space-time environment:

1. **Harris graphical environments and space-time transformations**:
   `ProbabilityTheory.HarrisEnv` bundling site-indexed recovery mark sets `recoveries : V → Set ℝ`
   and ordered-pair-indexed rate-marked transmission arrow sets `arrows : V → V → Set (ℝ × ℝ)`,
   the empty environment `ProbabilityTheory.HarrisEnv.empty`, interval recovery-freeness
   `ProbabilityTheory.HarrisEnv.IsRecoveryFree`, active rate-`λ` transmission arrows
   `ProbabilityTheory.HarrisEnv.HasActiveArrow`, time translations
   `ProbabilityTheory.HarrisEnv.timeShift`, time reversals `ProbabilityTheory.HarrisEnv.timeRev`,
   and vertex pullbacks `ProbabilityTheory.HarrisEnv.comap`.
2. **Open infection paths, Chapman–Kolmogorov splicing, self-duality, and finite exhaustion**:
   `ProbabilityTheory.HarrisEnv.HasOpenPath` and pathwise infected sets
   `ProbabilityTheory.HarrisEnv.infectedSet`, together with time order, endpoint recovery-freeness,
   parameter and subgraph monotonicity, arbitrary-union additivity, transitivity and
   intermediate-time splitting, pathwise Chapman–Kolmogorov splicing, time-reversal involution and
   coalescing self-duality, graph-homomorphism pushforward, graph-isomorphism equivariance, and
   finite induced-subgraph exhaustion.
3. **Environment comparison and separation witnesses**:
   monotonicity across environments with fewer recoveries and more arrows, together with explicit
   environments `ProbabilityTheory.HarrisEnv.spreadEnv` and `ProbabilityTheory.HarrisEnv.blockEnv`
   witnessing multi-step infection propagation around later recovery and early-recovery blocking.

## Main declarations

- `ProbabilityTheory.HarrisEnv`: space-time Harris graphical environment on a vertex type `V`.
- `ProbabilityTheory.HarrisEnv.IsRecoveryFree`, `ProbabilityTheory.HarrisEnv.HasActiveArrow`:
  recovery-freeness on `[s, t]` and active rate-`rate` transmission arrows across edges of `G`.
- `ProbabilityTheory.HarrisEnv.timeShift`, `ProbabilityTheory.HarrisEnv.timeRev`,
  `ProbabilityTheory.HarrisEnv.comap`: space-time translation, horizon-`T` time reversal, and
  vertex pullback of Harris environments.
- `ProbabilityTheory.HarrisEnv.HasOpenPath`, `ProbabilityTheory.HarrisEnv.infectedSet`: inductive
  open infection path relation and pathwise infected set starting from `A` at time `0`.
- `ProbabilityTheory.HarrisEnv.hasOpenPath_iff_exists_mid`,
  `ProbabilityTheory.HarrisEnv.infectedSet_eq_infectedSet_timeShift`: intermediate-time path
  splitting and pathwise Chapman–Kolmogorov splicing.
- `ProbabilityTheory.HarrisEnv.hasOpenPath_timeRev_iff`,
  `ProbabilityTheory.HarrisEnv.nonempty_infectedSet_inter_iff_timeRev`,
  `ProbabilityTheory.HarrisEnv.disjoint_infectedSet_iff_timeRev`: time-reversal path duality and
  pathwise coalescing self-duality.
- `ProbabilityTheory.HarrisEnv.HasOpenPath.map_hom`,
  `ProbabilityTheory.HarrisEnv.image_infectedSet_comap_iso`,
  `ProbabilityTheory.HarrisEnv.hasOpenPath_iff_exists_finset_induce`: graph-homomorphism
  pushforward, isomorphism equivariance, and finite induced-subgraph exhaustion.
- `ProbabilityTheory.HarrisEnv.spreadEnv`, `ProbabilityTheory.HarrisEnv.blockEnv`,
  `ProbabilityTheory.HarrisEnv.infectedSet_spreadEnv_eq_singleton`,
  `ProbabilityTheory.HarrisEnv.infectedSet_blockEnv_eq_empty`,
  `ProbabilityTheory.HarrisEnv.exists_isRecoveryFree_and_not`,
  `ProbabilityTheory.HarrisEnv.exists_hasActiveArrow_and_not`: explicit environments separating
  bypass transmission from early-recovery blocking and positive/negative witnesses.
-/

@[expose] public section

namespace ProbabilityTheory

/-! ### Harris graphical environments, recovery-freeness, and active arrows -/

/-- A Harris space-time graphical environment on a vertex type `V`, consisting of site-indexed
recovery mark sets `recoveries u ⊆ ℝ` and ordered-pair-indexed rate-marked transmission arrow sets
`arrows u v ⊆ ℝ × ℝ`. -/
@[ext]
structure HarrisEnv (V : Type*) where
  /-- Recovery mark times `δ_u ⊆ ℝ` at vertex `u`. -/
  recoveries : V → Set ℝ
  /-- Rate-marked transmission arrows `𝒜_{u, v} ⊆ ℝ × ℝ` from `u` to `v`. -/
  arrows : V → V → Set (ℝ × ℝ)

namespace HarrisEnv

section Basic

variable {V W X : Type*}

/-- The empty Harris graphical environment with no recovery marks and no transmission arrows. -/
def empty : HarrisEnv V where
  recoveries _ := ∅
  arrows _ _ := ∅

/-- Definitional expansion of `HarrisEnv.empty`. -/
theorem empty_def : (empty : HarrisEnv V) = ⟨fun _ ↦ ∅, fun _ _ ↦ ∅⟩ := rfl

/-- `HarrisEnv V` carries an `EmptyCollection` instance given by `HarrisEnv.empty`. -/
instance instEmptyCollection : EmptyCollection (HarrisEnv V) := ⟨empty⟩

/-- `HarrisEnv V` is inhabited by the empty environment `∅`. -/
instance instInhabited : Inhabited (HarrisEnv V) := ⟨∅⟩

/-- The empty Harris environment has no recovery marks at any vertex `u`. -/
@[simp, grind =]
theorem empty_recoveries (u : V) : (∅ : HarrisEnv V).recoveries u = ∅ := rfl

/-- The empty Harris environment has no transmission arrows between any pair of vertices. -/
@[simp, grind =]
theorem empty_arrows (u v : V) : (∅ : HarrisEnv V).arrows u v = ∅ := rfl

/-- Vertex `u` is recovery-free on the closed time interval `[s, t]` in `ω` if no recovery mark at
`u` lies in `[s, t]`. -/
def IsRecoveryFree (ω : HarrisEnv V) (u : V) (s t : ℝ) : Prop :=
  Disjoint (ω.recoveries u) (Set.Icc s t)

/-- Definitional expansion of `IsRecoveryFree`. -/
theorem isRecoveryFree_def (ω : HarrisEnv V) (u : V) (s t : ℝ) :
    ω.IsRecoveryFree u s t = Disjoint (ω.recoveries u) (Set.Icc s t) := rfl

/-- Pointwise characterization of recovery-freeness on `[s, t]`. -/
@[simp, grind =]
theorem isRecoveryFree_iff (ω : HarrisEnv V) (u : V) (s t : ℝ) :
    ω.IsRecoveryFree u s t ↔ ∀ τ ∈ Set.Icc s t, τ ∉ ω.recoveries u :=
  Set.disjoint_right

/-- Every vertex is recovery-free on every interval in the empty Harris environment `∅`. -/
theorem isRecoveryFree_empty (u : V) (s t : ℝ) : (∅ : HarrisEnv V).IsRecoveryFree u s t := by
  simp

/-- Recovery-freeness is antitone with respect to inclusion of closed intervals
`[s₂, t₂] ⊆ [s₁, t₁]`. -/
theorem IsRecoveryFree.mono {ω : HarrisEnv V} {u : V} {s₁ t₁ s₂ t₂ : ℝ}
    (h : ω.IsRecoveryFree u s₁ t₁) (hs : s₁ ≤ s₂) (ht : t₂ ≤ t₁) :
    ω.IsRecoveryFree u s₂ t₂ :=
  h.mono_right (Set.Icc_subset_Icc hs ht)

/-- When `t < s`, `[s, t]` is empty so every vertex is vacuously recovery-free on `[s, t]`. -/
theorem isRecoveryFree_of_gt {ω : HarrisEnv V} {u : V} {s t : ℝ} (hst : t < s) :
    ω.IsRecoveryFree u s t := by
  rw [isRecoveryFree_def, Set.Icc_eq_empty_of_lt hst]
  exact disjoint_bot_right

/-- At a degenerate singleton interval `[t, t]`, recovery-freeness is `t ∉ ω.recoveries u`. -/
theorem isRecoveryFree_self_iff (ω : HarrisEnv V) (u : V) (t : ℝ) :
    ω.IsRecoveryFree u t t ↔ t ∉ ω.recoveries u := by
  simp

/-- Splitting characterization of recovery-freeness on `[s, t]` at an intermediate time
`m ∈ [s, t]`. -/
theorem isRecoveryFree_union_iff {ω : HarrisEnv V} {u : V} {s m t : ℝ}
    (hsm : s ≤ m) (hmt : m ≤ t) :
    ω.IsRecoveryFree u s t ↔ ω.IsRecoveryFree u s m ∧ ω.IsRecoveryFree u m t := by
  rw [isRecoveryFree_def, isRecoveryFree_def, isRecoveryFree_def,
    ← Set.Icc_union_Icc_eq_Icc hsm hmt, Set.disjoint_union_right]

/-- An ordered vertex pair `(u, v)` carries an active rate-`rate` transmission arrow at time `t` in
`(G, rate, ω)` if `u` and `v` are adjacent in `G` and `(t, r) ∈ ω.arrows u v` for some rate mark
`r ∈ [0, rate)`. -/
def HasActiveArrow (ω : HarrisEnv V) (G : SimpleGraph V) (rate : ℝ) (u v : V) (t : ℝ) : Prop :=
  G.Adj u v ∧ ∃ r ∈ Set.Ico 0 rate, (t, r) ∈ ω.arrows u v

/-- Definitional characterization of `HasActiveArrow`. -/
@[simp, grind =]
theorem hasActiveArrow_iff (ω : HarrisEnv V) (G : SimpleGraph V) (rate : ℝ) (u v : V) (t : ℝ) :
    ω.HasActiveArrow G rate u v t ↔
      G.Adj u v ∧ ∃ r ∈ Set.Ico 0 rate, (t, r) ∈ ω.arrows u v := Iff.rfl

/-- No active transmission arrows occur in the empty Harris environment `∅`. -/
theorem not_hasActiveArrow_empty (G : SimpleGraph V) (rate : ℝ) (u v : V) (t : ℝ) :
    ¬ (∅ : HarrisEnv V).HasActiveArrow G rate u v t := by
  simp

/-- An active transmission arrow from `u` to `v` implies adjacency `G.Adj u v`. -/
theorem HasActiveArrow.adj {ω : HarrisEnv V} {G : SimpleGraph V} {rate : ℝ} {u v : V} {t : ℝ}
    (h : ω.HasActiveArrow G rate u v t) : G.Adj u v := h.1

/-- An active transmission arrow from `u` to `v` implies `u ≠ v`. -/
theorem HasActiveArrow.ne {ω : HarrisEnv V} {G : SimpleGraph V} {rate : ℝ} {u v : V} {t : ℝ}
    (h : ω.HasActiveArrow G rate u v t) : u ≠ v := h.1.ne

/-- At nonpositive transmission rate `rate ≤ 0`, `[0, rate)` is empty so no active transmission
arrows exist. -/
theorem not_hasActiveArrow_of_nonpos {ω : HarrisEnv V} {G : SimpleGraph V} {rate : ℝ}
    (hrate : rate ≤ 0) (u v : V) (t : ℝ) : ¬ ω.HasActiveArrow G rate u v t := by
  rintro ⟨_, r, hr, _⟩
  exact not_lt_of_ge hrate (hr.1.trans_lt hr.2)

/-- No active transmission arrows occur on the edgeless graph `⊥`. -/
theorem not_hasActiveArrow_bot (ω : HarrisEnv V) (rate : ℝ) (u v : V) (t : ℝ) :
    ¬ ω.HasActiveArrow ⊥ rate u v t := by
  rintro ⟨hadj, _⟩
  exact hadj

/-- Active transmission arrows are monotone with respect to spanning subgraph inclusion `G₁ ≤ G₂`
and transmission rate inequality `rate₁ ≤ rate₂`. -/
theorem HasActiveArrow.mono {ω : HarrisEnv V} {G₁ G₂ : SimpleGraph V} {rate₁ rate₂ : ℝ}
    {u v : V} {t : ℝ} (hG : G₁ ≤ G₂) (hrate : rate₁ ≤ rate₂)
    (h : ω.HasActiveArrow G₁ rate₁ u v t) : ω.HasActiveArrow G₂ rate₂ u v t := by
  rcases h with ⟨hadj, r, hr, hmem⟩
  exact ⟨hG hadj, r, ⟨hr.1, hr.2.trans_le hrate⟩, hmem⟩

/-! ### Space-time transformations: time shift, time reversal, and vertex pullback -/

/-- Time-shifted Harris environment `θ_s ω`, placing at time `τ` the marks carried by `ω` at time
`s + τ`. -/
def timeShift (s : ℝ) (ω : HarrisEnv V) : HarrisEnv V where
  recoveries u := {τ | s + τ ∈ ω.recoveries u}
  arrows u v := {p | (s + p.1, p.2) ∈ ω.arrows u v}

/-- Definitional expansion of `timeShift`. -/
theorem timeShift_def (s : ℝ) (ω : HarrisEnv V) :
    ω.timeShift s = ⟨fun u ↦ {τ | s + τ ∈ ω.recoveries u},
      fun u v ↦ {p | (s + p.1, p.2) ∈ ω.arrows u v}⟩ := rfl

/-- Membership characterization for recovery marks in the time-shifted environment `θ_s ω`. -/
@[simp, grind =]
theorem mem_recoveries_timeShift (s : ℝ) (ω : HarrisEnv V) (u : V) (τ : ℝ) :
    τ ∈ (ω.timeShift s).recoveries u ↔ s + τ ∈ ω.recoveries u := Iff.rfl

/-- Membership characterization for transmission arrows in the time-shifted environment `θ_s ω`. -/
@[simp, grind =]
theorem mem_arrows_timeShift (s : ℝ) (ω : HarrisEnv V) (u v : V) (p : ℝ × ℝ) :
    p ∈ (ω.timeShift s).arrows u v ↔ (s + p.1, p.2) ∈ ω.arrows u v := Iff.rfl

/-- Shifting a Harris environment by `0` is the identity. -/
@[simp]
theorem timeShift_zero (ω : HarrisEnv V) : ω.timeShift 0 = ω := by
  ext
  · simp
  · simp

/-- Additive action law `θ_{s₂} (θ_{s₁} ω) = θ_{s₁ + s₂} ω` for time shifts on Harris
environments. -/
theorem timeShift_timeShift (s₁ s₂ : ℝ) (ω : HarrisEnv V) :
    (ω.timeShift s₁).timeShift s₂ = ω.timeShift (s₁ + s₂) := by
  ext
  · simp [add_assoc]
  · simp [add_assoc]

/-- Shifting by `s` then `-s` recovers the original Harris environment. -/
@[simp]
theorem timeShift_neg_cancel_left (s : ℝ) (ω : HarrisEnv V) :
    (ω.timeShift s).timeShift (-s) = ω := by
  rw [timeShift_timeShift, add_neg_cancel, timeShift_zero]

/-- Shifting by `-s` then `s` recovers the original Harris environment. -/
@[simp]
theorem timeShift_neg_cancel_right (s : ℝ) (ω : HarrisEnv V) :
    (ω.timeShift (-s)).timeShift s = ω := by
  rw [timeShift_timeShift, neg_add_cancel, timeShift_zero]

/-- Recovery-freeness in `θ_s ω` on `[a, b]` coincides with recovery-freeness in `ω` on
`[s + a, s + b]`. -/
theorem isRecoveryFree_timeShift_iff (s : ℝ) (ω : HarrisEnv V) (u : V) (a b : ℝ) :
    (ω.timeShift s).IsRecoveryFree u a b ↔ ω.IsRecoveryFree u (s + a) (s + b) := by
  simp only [isRecoveryFree_iff, Set.mem_Icc, mem_recoveries_timeShift]
  refine ⟨fun h τ ⟨h1, h2⟩ ↦ ?_, fun h τ ⟨h1, h2⟩ ↦ h (s + τ) ⟨by linarith, by linarith⟩⟩
  have hsub := h (τ - s) ⟨by linarith, by linarith⟩
  rwa [add_sub_cancel] at hsub

/-- Active transmission arrows in `θ_s ω` at time `τ` coincide with active arrows in `ω` at
time `s + τ`. -/
theorem hasActiveArrow_timeShift_iff (s : ℝ) (ω : HarrisEnv V) (G : SimpleGraph V) (rate : ℝ)
    (u v : V) (τ : ℝ) :
    (ω.timeShift s).HasActiveArrow G rate u v τ ↔ ω.HasActiveArrow G rate u v (s + τ) := by
  simp

/-- Horizon-`T` time-reversed Harris environment `ℛ_T ω`, reflecting mark times via `τ ↦ T - τ` and
reversing directed arrow endpoints `(u, v) ↦ (v, u)`. -/
def timeRev (T : ℝ) (ω : HarrisEnv V) : HarrisEnv V where
  recoveries u := {τ | T - τ ∈ ω.recoveries u}
  arrows u v := {p | (T - p.1, p.2) ∈ ω.arrows v u}

/-- Definitional expansion of `timeRev`. -/
theorem timeRev_def (T : ℝ) (ω : HarrisEnv V) :
    ω.timeRev T = ⟨fun u ↦ {τ | T - τ ∈ ω.recoveries u},
      fun u v ↦ {p | (T - p.1, p.2) ∈ ω.arrows v u}⟩ := rfl

/-- Membership characterization for recovery marks in the time-reversed environment `ℛ_T ω`. -/
@[simp, grind =]
theorem mem_recoveries_timeRev (T : ℝ) (ω : HarrisEnv V) (u : V) (τ : ℝ) :
    τ ∈ (ω.timeRev T).recoveries u ↔ T - τ ∈ ω.recoveries u := Iff.rfl

/-- Membership characterization for transmission arrows in the time-reversed environment
`ℛ_T ω`. -/
@[simp, grind =]
theorem mem_arrows_timeRev (T : ℝ) (ω : HarrisEnv V) (u v : V) (p : ℝ × ℝ) :
    p ∈ (ω.timeRev T).arrows u v ↔ (T - p.1, p.2) ∈ ω.arrows v u := Iff.rfl

/-- Time reversal at horizon `T` is an involution: `ℛ_T (ℛ_T ω) = ω`. -/
@[simp]
theorem timeRev_timeRev (T : ℝ) (ω : HarrisEnv V) : (ω.timeRev T).timeRev T = ω := by
  ext
  · simp
  · simp

/-- Recovery-freeness in `ℛ_T ω` on `[a, b]` coincides with recovery-freeness in `ω` on
`[T - b, T - a]`. -/
theorem isRecoveryFree_timeRev_iff (T : ℝ) (ω : HarrisEnv V) (u : V) (a b : ℝ) :
    (ω.timeRev T).IsRecoveryFree u a b ↔ ω.IsRecoveryFree u (T - b) (T - a) := by
  simp only [isRecoveryFree_iff, Set.mem_Icc, mem_recoveries_timeRev]
  refine ⟨fun h τ ⟨h1, h2⟩ ↦ ?_, fun h τ ⟨h1, h2⟩ ↦ h (T - τ) ⟨by linarith, by linarith⟩⟩
  have hsub := h (T - τ) ⟨by linarith, by linarith⟩
  rwa [sub_sub_cancel] at hsub

/-- Active transmission arrows `(u, v)` in `ℛ_T ω` at time `τ` correspond to reversed active
arrows `(v, u)` in `ω` at time `T - τ`. -/
theorem hasActiveArrow_timeRev_iff (T : ℝ) (ω : HarrisEnv V) (G : SimpleGraph V) (rate : ℝ)
    (u v : V) (τ : ℝ) :
    (ω.timeRev T).HasActiveArrow G rate u v τ ↔ ω.HasActiveArrow G rate v u (T - τ) := by
  simp only [hasActiveArrow_iff, mem_arrows_timeRev, G.adj_comm]

/-- Contravariant pullback `f^* ω` of a Harris graphical environment along a vertex map
`f : W → V`. -/
def comap (f : W → V) (ω : HarrisEnv V) : HarrisEnv W where
  recoveries w := ω.recoveries (f w)
  arrows w₁ w₂ := ω.arrows (f w₁) (f w₂)

/-- Definitional expansion of `comap`. -/
theorem comap_def (f : W → V) (ω : HarrisEnv V) :
    ω.comap f = ⟨fun w ↦ ω.recoveries (f w), fun w₁ w₂ ↦ ω.arrows (f w₁) (f w₂)⟩ := rfl

/-- Recovery mark sets of the pullback environment `ω.comap f`. -/
@[simp, grind =]
theorem comap_recoveries (f : W → V) (ω : HarrisEnv V) (w : W) :
    (ω.comap f).recoveries w = ω.recoveries (f w) := rfl

/-- Transmission arrow sets of the pullback environment `ω.comap f`. -/
@[simp, grind =]
theorem comap_arrows (f : W → V) (ω : HarrisEnv V) (w₁ w₂ : W) :
    (ω.comap f).arrows w₁ w₂ = ω.arrows (f w₁) (f w₂) := rfl

/-- Pulling back a Harris environment along `id` is the identity. -/
@[simp]
theorem comap_id (ω : HarrisEnv V) : ω.comap id = ω := rfl

/-- Contravariant functoriality of `HarrisEnv.comap` under function composition. -/
theorem comap_comp (f : X → W) (g : W → V) (ω : HarrisEnv V) :
    (ω.comap g).comap f = ω.comap (g ∘ f) := rfl

/-- Recovery-freeness in `f^* ω` at `w` coincides with recovery-freeness in `ω` at `f w`. -/
theorem isRecoveryFree_comap_iff (f : W → V) (ω : HarrisEnv V) (w : W) (s t : ℝ) :
    (ω.comap f).IsRecoveryFree w s t ↔ ω.IsRecoveryFree (f w) s t := Iff.rfl

/-- Pushforward of active arrows from `f^* ω` on `H` to `ω` on `G` along a graph homomorphism
`f : H →g G`. -/
theorem hasActiveArrow_comap {H : SimpleGraph W} {G : SimpleGraph V} (f : H →g G)
    {ω : HarrisEnv V} {rate : ℝ} {w₁ w₂ : W} {t : ℝ}
    (h : (ω.comap f).HasActiveArrow H rate w₁ w₂ t) :
    ω.HasActiveArrow G rate (f w₁) (f w₂) t :=
  ⟨f.map_adj h.1, h.2⟩

/-- Active transmission arrows are invariant under pullback along a graph isomorphism
`e : H ≃g G`. -/
theorem hasActiveArrow_comap_iso_iff {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G)
    (ω : HarrisEnv V) (rate : ℝ) (w₁ w₂ : W) (t : ℝ) :
    (ω.comap e).HasActiveArrow H rate w₁ w₂ t ↔ ω.HasActiveArrow G rate (e w₁) (e w₂) t := by
  simp [e.map_adj_iff]

end Basic

/-! ### Open infection paths and pathwise infected sets -/

section OpenPaths

variable {V W : Type*}

/-- Inductive open infection path relation `(s, u) ⇝_{G, rate, ω} (t, v)` in a Harris graphical
environment `ω` on a simple graph `G` at transmission rate `rate`. -/
inductive HasOpenPath (ω : HarrisEnv V) (G : SimpleGraph V) (rate : ℝ) :
    ℝ → V → ℝ → V → Prop where
  /-- Pure recovery-free residence at vertex `u` across `[s, t]` (`s ≤ t`). -/
  | residence {s t : ℝ} {u : V} (hst : s ≤ t) (hfree : ω.IsRecoveryFree u s t) :
      HasOpenPath ω G rate s u t u
  /-- Recovery-free residence at `u` across `[s, m]`, followed by an active rate-`rate` arrow from
  `u` to `w` at time `m` and a continuation open path from `(m, w)` to `(t, v)`. -/
  | arrowStep {s m t : ℝ} {u w v : V} (hsm : s ≤ m) (hmt : m ≤ t)
      (hfree : ω.IsRecoveryFree u s m) (harrow : ω.HasActiveArrow G rate u w m)
      (hrest : HasOpenPath ω G rate m w t v) :
      HasOpenPath ω G rate s u t v

/-- The pathwise infected vertex set `ξ_t^A(G, rate, ω)` at horizon `t` starting from initial
infected subset `A ⊆ V` at time `0`. -/
def infectedSet (ω : HarrisEnv V) (G : SimpleGraph V) (rate : ℝ) (A : Set V) (t : ℝ) : Set V :=
  {v | ∃ u ∈ A, ω.HasOpenPath G rate 0 u t v}

/-- Definitional expansion of `infectedSet`. -/
theorem infectedSet_def (ω : HarrisEnv V) (G : SimpleGraph V) (rate : ℝ) (A : Set V) (t : ℝ) :
    ω.infectedSet G rate A t = {v | ∃ u ∈ A, ω.HasOpenPath G rate 0 u t v} := rfl

/-- Membership characterization for the pathwise infected set `ω.infectedSet G rate A t`. -/
@[simp, grind =]
theorem mem_infectedSet {ω : HarrisEnv V} {G : SimpleGraph V} {rate : ℝ} {A : Set V} {t : ℝ}
    {v : V} :
    v ∈ ω.infectedSet G rate A t ↔ ∃ u ∈ A, ω.HasOpenPath G rate 0 u t v := Iff.rfl

/-- Every open infection path from `(s, u)` to `(t, v)` satisfies `s ≤ t`. -/
theorem HasOpenPath.le {ω : HarrisEnv V} {G : SimpleGraph V} {rate s t : ℝ} {u v : V}
    (h : ω.HasOpenPath G rate s u t v) : s ≤ t := by
  induction h with
  | residence hst _ => exact hst
  | arrowStep hsm hmt _ _ _ => exact hsm.trans hmt

/-- Every open infection path from `(s, u)` to `(t, v)` avoids recovery at `(s, u)`. -/
theorem HasOpenPath.not_mem_recoveries_left {ω : HarrisEnv V} {G : SimpleGraph V} {rate s t : ℝ}
    {u v : V} (h : ω.HasOpenPath G rate s u t v) : s ∉ ω.recoveries u := by
  cases h with
  | residence hst hfree => exact isRecoveryFree_iff ω _ _ _ |>.mp hfree s ⟨le_rfl, hst⟩
  | arrowStep hsm _ hfree _ _ => exact isRecoveryFree_iff ω _ _ _ |>.mp hfree s ⟨le_rfl, hsm⟩

/-- Every open infection path from `(s, u)` to `(t, v)` avoids recovery at `(t, v)`. -/
theorem HasOpenPath.not_mem_recoveries_right {ω : HarrisEnv V} {G : SimpleGraph V} {rate s t : ℝ}
    {u v : V} (h : ω.HasOpenPath G rate s u t v) : t ∉ ω.recoveries v := by
  induction h with
  | residence hst hfree => exact isRecoveryFree_iff ω _ _ _ |>.mp hfree _ ⟨hst, le_rfl⟩
  | arrowStep _ _ _ _ _ ih => exact ih

/-- For nonpositive transmission rate `rate ≤ 0`, open infection paths reduce purely to same-site
recovery-free residence. -/
theorem hasOpenPath_iff_of_nonpos {ω : HarrisEnv V} {G : SimpleGraph V} {rate s t : ℝ}
    (hrate : rate ≤ 0) {u v : V} :
    ω.HasOpenPath G rate s u t v ↔ u = v ∧ s ≤ t ∧ ω.IsRecoveryFree u s t := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases h with
    | residence hst hfree => exact ⟨rfl, hst, hfree⟩
    | arrowStep _ _ _ harrow _ => exact (not_hasActiveArrow_of_nonpos hrate _ _ _ harrow).elim
  · rintro ⟨rfl, hst, hfree⟩
    exact .residence hst hfree

/-- On the edgeless graph `⊥`, open infection paths reduce purely to same-site recovery-free
residence. -/
@[simp]
theorem hasOpenPath_bot_iff {ω : HarrisEnv V} {rate s t : ℝ} {u v : V} :
    ω.HasOpenPath ⊥ rate s u t v ↔ u = v ∧ s ≤ t ∧ ω.IsRecoveryFree u s t := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases h with
    | residence hst hfree => exact ⟨rfl, hst, hfree⟩
    | arrowStep _ _ _ harrow _ => exact (not_hasActiveArrow_bot ω rate _ _ _ harrow).elim
  · rintro ⟨rfl, hst, hfree⟩
    exact .residence hst hfree

/-- In the empty Harris environment `∅`, open infection paths hold if and only if the endpoints
coincide and `s ≤ t`. -/
@[simp]
theorem hasOpenPath_empty_iff {G : SimpleGraph V} {rate s t : ℝ} {u v : V} :
    (∅ : HarrisEnv V).HasOpenPath G rate s u t v ↔ u = v ∧ s ≤ t := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases h with
    | residence hst _ => exact ⟨rfl, hst⟩
    | arrowStep _ _ _ harrow _ => exact (not_hasActiveArrow_empty G rate _ _ _ harrow).elim
  · rintro ⟨rfl, hst⟩
    exact .residence hst (isRecoveryFree_empty u s t)

/-- Open infection paths are monotone in the spanning subgraph `G` and transmission rate `rate`. -/
theorem HasOpenPath.mono {ω : HarrisEnv V} {G₁ G₂ : SimpleGraph V} {rate₁ rate₂ s t : ℝ}
    {u v : V} (hG : G₁ ≤ G₂) (hrate : rate₁ ≤ rate₂)
    (h : ω.HasOpenPath G₁ rate₁ s u t v) : ω.HasOpenPath G₂ rate₂ s u t v := by
  induction h with
  | residence hst hfree => exact .residence hst hfree
  | arrowStep hsm hmt hfree harrow _ ih =>
    exact .arrowStep hsm hmt hfree (harrow.mono hG hrate) ih

/-- The pathwise infected set is jointly monotone in the graph `G`, rate `rate`, and initial subset
`A`. -/
theorem infectedSet_mono {ω : HarrisEnv V} {G₁ G₂ : SimpleGraph V} {rate₁ rate₂ t : ℝ}
    {A B : Set V} (hG : G₁ ≤ G₂) (hrate : rate₁ ≤ rate₂) (hAB : A ⊆ B) :
    ω.infectedSet G₁ rate₁ A t ⊆ ω.infectedSet G₂ rate₂ B t :=
  fun _ ⟨u, hu, hp⟩ ↦ ⟨u, hAB hu, hp.mono hG hrate⟩

/-- The empty initial set is absorbing for `infectedSet` at all times `t`. -/
@[simp]
theorem infectedSet_empty (ω : HarrisEnv V) (G : SimpleGraph V) (rate t : ℝ) :
    ω.infectedSet G rate ∅ t = ∅ := by
  ext v
  simp

/-- At negative horizons `t < 0`, no open infection path starts at time `0`, so `infectedSet` is
empty. -/
theorem infectedSet_eq_empty_of_neg {ω : HarrisEnv V} {G : SimpleGraph V} {rate t : ℝ}
    (ht : t < 0) (A : Set V) : ω.infectedSet G rate A t = ∅ := by
  ext v
  simp only [mem_infectedSet, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro u _ hp
  exact not_lt_of_ge hp.le ht

/-- At time `0` and nonpositive rate `rate ≤ 0`, `infectedSet` retains precisely those initial
vertices in `A` without a simultaneous recovery mark at `0`. -/
theorem infectedSet_zero_of_nonpos {ω : HarrisEnv V} {G : SimpleGraph V} {rate : ℝ}
    (hrate : rate ≤ 0) (A : Set V) :
    ω.infectedSet G rate A 0 = {u ∈ A | 0 ∉ ω.recoveries u} := by
  ext v
  simp only [mem_infectedSet, hasOpenPath_iff_of_nonpos hrate, le_rfl, true_and,
    isRecoveryFree_self_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨u, hu, huv, hrec⟩ ↦ huv ▸ ⟨hu, hrec⟩, fun ⟨hv, hrec⟩ ↦ ⟨v, hv, rfl, hrec⟩⟩

/-- Binary set additivity of `infectedSet` in the initial configuration. -/
theorem infectedSet_union (ω : HarrisEnv V) (G : SimpleGraph V) (rate : ℝ) (A B : Set V)
    (t : ℝ) :
    ω.infectedSet G rate (A ∪ B) t = ω.infectedSet G rate A t ∪ ω.infectedSet G rate B t := by
  ext v
  simp only [mem_infectedSet, Set.mem_union]
  exact ⟨fun ⟨u, hu, hp⟩ ↦ hu.elim (fun ha ↦ .inl ⟨u, ha, hp⟩) (fun hb ↦ .inr ⟨u, hb, hp⟩),
    fun h ↦ h.elim (fun ⟨u, ha, hp⟩ ↦ ⟨u, .inl ha, hp⟩) (fun ⟨u, hb, hp⟩ ↦ ⟨u, .inr hb, hp⟩)⟩

/-- Arbitrary indexed union additivity `ξ_t^{⋃_i A_i} = ⋃_i ξ_t^{A_i}` of the pathwise infected
set. -/
theorem infectedSet_iUnion {ι : Sort*} (ω : HarrisEnv V) (G : SimpleGraph V) (rate : ℝ)
    (A : ι → Set V) (t : ℝ) :
    ω.infectedSet G rate (⋃ i, A i) t = ⋃ i, ω.infectedSet G rate (A i) t := by
  ext v
  simp only [mem_infectedSet, Set.mem_iUnion]
  exact ⟨fun ⟨u, ⟨i, hu⟩, hp⟩ ↦ ⟨i, u, hu, hp⟩, fun ⟨i, u, hu, hp⟩ ↦ ⟨u, ⟨i, hu⟩, hp⟩⟩

/-! ### Transitivity, intermediate-time splitting, Chapman–Kolmogorov splicing, and self-duality -/

/-- Open infection paths compose transitively at any shared intermediate space-time point
`(m, w)`. -/
theorem HasOpenPath.trans {ω : HarrisEnv V} {G : SimpleGraph V} {rate s m t : ℝ} {u w v : V}
    (h₁ : ω.HasOpenPath G rate s u m w) (h₂ : ω.HasOpenPath G rate m w t v) :
    ω.HasOpenPath G rate s u t v := by
  induction h₁ with
  | residence hsm hfree₁ =>
    cases h₂ with
    | residence hmt hfree₂ =>
      exact .residence (hsm.trans hmt) ((isRecoveryFree_union_iff hsm hmt).mpr ⟨hfree₁, hfree₂⟩)
    | arrowStep hmn hnt hfree₂ harrow hrest =>
      exact .arrowStep (hsm.trans hmn) hnt
        ((isRecoveryFree_union_iff hsm hmn).mpr ⟨hfree₁, hfree₂⟩) harrow hrest
  | arrowStep hsn hnm hfree harrow _ ih =>
    exact .arrowStep hsn (hnm.trans h₂.le) hfree harrow (ih h₂)

/-- Intermediate-time splitting: for every `m ∈ [s, t]`, an open infection path from `(s, u)` to
`(t, v)` exists if and only if it factors through `(m, w)` for some vertex `w : V`. -/
theorem hasOpenPath_iff_exists_mid {ω : HarrisEnv V} {G : SimpleGraph V} {rate s m t : ℝ}
    {u v : V} (hsm : s ≤ m) (hmt : m ≤ t) :
    ω.HasOpenPath G rate s u t v ↔
      ∃ w : V, ω.HasOpenPath G rate s u m w ∧ ω.HasOpenPath G rate m w t v := by
  refine ⟨fun h ↦ ?_, fun ⟨w, h₁, h₂⟩ ↦ h₁.trans h₂⟩
  induction h generalizing m with
  | residence _ hfree =>
    rcases (isRecoveryFree_union_iff hsm hmt).mp hfree with ⟨hf₁, hf₂⟩
    exact ⟨_, .residence hsm hf₁, .residence hmt hf₂⟩
  | @arrowStep s₀ m₁ t₀ u₀ w₁ v₀ hsm₁ hm₁t hfree harrow hrest ih =>
    rcases le_total m m₁ with hmm₁ | hm₁m
    · rcases (isRecoveryFree_union_iff hsm hmm₁).mp hfree with ⟨hf₁, hf₂⟩
      exact ⟨u₀, .residence hsm hf₁, .arrowStep hmm₁ hm₁t hf₂ harrow hrest⟩
    · obtain ⟨w, hp₁, hp₂⟩ := ih hm₁m hmt
      exact ⟨w, .arrowStep hsm₁ hm₁m hfree harrow hp₁, hp₂⟩

private theorem hasOpenPath_of_timeShift {ω : HarrisEnv V} {G : SimpleGraph V} {rate s a b : ℝ}
    {u v : V} (h : (ω.timeShift s).HasOpenPath G rate a u b v) :
    ω.HasOpenPath G rate (s + a) u (s + b) v := by
  induction h with
  | residence hab hfree =>
    exact .residence (add_le_add_right hab s) ((isRecoveryFree_timeShift_iff s ω _ _ _).mp hfree)
  | arrowStep ham hmb hfree harrow _ ih =>
    exact .arrowStep (add_le_add_right ham s) (add_le_add_right hmb s)
      ((isRecoveryFree_timeShift_iff s ω _ _ _).mp hfree)
      ((hasActiveArrow_timeShift_iff s ω G rate _ _ _).mp harrow) ih

/-- Equivalence between open infection paths in `θ_s ω` on `[a, b]` and open infection paths in
`ω` on `[s + a, s + b]`. -/
@[simp]
theorem hasOpenPath_timeShift_iff {ω : HarrisEnv V} {G : SimpleGraph V} {rate s a b : ℝ}
    {u v : V} :
    (ω.timeShift s).HasOpenPath G rate a u b v ↔
      ω.HasOpenPath G rate (s + a) u (s + b) v := by
  refine ⟨hasOpenPath_of_timeShift, fun h ↦ ?_⟩
  have h' : ((ω.timeShift s).timeShift (-s)).HasOpenPath G rate (s + a) u (s + b) v := by
    rwa [timeShift_neg_cancel_left]
  have h'' := hasOpenPath_of_timeShift h'
  rwa [neg_add_cancel_left, neg_add_cancel_left] at h''

/-- Pathwise Chapman–Kolmogorov splicing: for `0 ≤ s ≤ t`, evolving from `A` for time `t` in `ω`
coincides with evolving from `ξ_s^A(ω)` for time `t - s` in the shifted environment `θ_s ω`. -/
theorem infectedSet_eq_infectedSet_timeShift {ω : HarrisEnv V} {G : SimpleGraph V} {rate : ℝ}
    {A : Set V} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ω.infectedSet G rate A t =
      (ω.timeShift s).infectedSet G rate (ω.infectedSet G rate A s) (t - s) := by
  ext v
  simp only [mem_infectedSet, hasOpenPath_timeShift_iff, add_zero, add_sub_cancel]
  refine ⟨fun ⟨u, hu, hp⟩ ↦ ?_, fun ⟨w, ⟨u, hu, hp₁⟩, hp₂⟩ ↦ ⟨u, hu, hp₁.trans hp₂⟩⟩
  obtain ⟨w, hp₁, hp₂⟩ := (hasOpenPath_iff_exists_mid hs hst).mp hp
  exact ⟨w, ⟨u, hu, hp₁⟩, hp₂⟩

private theorem hasOpenPath_timeRev_of_hasOpenPath {ω : HarrisEnv V} {G : SimpleGraph V}
    {rate T s t : ℝ} {u v : V} (h : ω.HasOpenPath G rate s u t v) :
    (ω.timeRev T).HasOpenPath G rate (T - t) v (T - s) u := by
  induction h with
  | residence hst hfree =>
    exact .residence (sub_le_sub_left hst T)
      ((isRecoveryFree_timeRev_iff T ω _ _ _).mpr (by simpa only [sub_sub_cancel] using hfree))
  | @arrowStep s₀ m t₀ u₀ w v₀ hsm _ hfree harrow hrest ih =>
    have hw : (ω.timeRev T).IsRecoveryFree w (T - m) (T - m) := by
      rw [isRecoveryFree_self_iff, mem_recoveries_timeRev, sub_sub_cancel]
      exact hrest.not_mem_recoveries_left
    have harrow' : (ω.timeRev T).HasActiveArrow G rate w u₀ (T - m) := by
      rw [hasActiveArrow_timeRev_iff, sub_sub_cancel]
      exact harrow
    have hstep : (ω.timeRev T).HasOpenPath G rate (T - m) w (T - s₀) u₀ :=
      .arrowStep le_rfl (sub_le_sub_left hsm T) hw harrow'
        (.residence (sub_le_sub_left hsm T)
          ((isRecoveryFree_timeRev_iff T ω _ _ _).mpr
            (by simpa only [sub_sub_cancel] using hfree)))
    exact ih.trans hstep

/-- Time-reversal open-path duality: `(T - t, v) ⇝_{ℛ_T ω} (T - s, u)` holds if and only if
`(s, u) ⇝_ω (t, v)` holds on the undirected simple graph `G`. -/
@[simp]
theorem hasOpenPath_timeRev_iff {ω : HarrisEnv V} {G : SimpleGraph V} {rate T s t : ℝ}
    {u v : V} :
    (ω.timeRev T).HasOpenPath G rate (T - t) v (T - s) u ↔
      ω.HasOpenPath G rate s u t v := by
  refine ⟨fun h ↦ ?_, hasOpenPath_timeRev_of_hasOpenPath⟩
  have h' := hasOpenPath_timeRev_of_hasOpenPath (T := T) h
  simpa only [timeRev_timeRev, sub_sub_cancel] using h'

/-- Pathwise coalescing self-duality of the contact process: `ξ_t^A(ω)` meets `B` if and only if
`ξ_t^B(ℛ_t ω)` meets `A`. -/
theorem nonempty_infectedSet_inter_iff_timeRev {ω : HarrisEnv V} {G : SimpleGraph V} {rate t : ℝ}
    {A B : Set V} :
    (ω.infectedSet G rate A t ∩ B).Nonempty ↔
      ((ω.timeRev t).infectedSet G rate B t ∩ A).Nonempty := by
  simp only [Set.Nonempty, Set.mem_inter_iff, mem_infectedSet]
  refine ⟨fun ⟨v, ⟨u, hu, hp⟩, hv⟩ ↦ ⟨u, ⟨v, hv, ?_⟩, hu⟩,
    fun ⟨u, ⟨v, hv, hp⟩, hu⟩ ↦ ⟨v, ⟨u, hu, ?_⟩, hv⟩⟩
  · have hrev := (hasOpenPath_timeRev_iff (T := t)).mpr hp
    simpa only [sub_self, sub_zero] using hrev
  · have hrev := (hasOpenPath_timeRev_iff (T := t)).mpr hp
    simpa only [timeRev_timeRev, sub_self, sub_zero] using hrev

/-- Disjointness form of pathwise coalescing self-duality: `ξ_t^A(ω)` is disjoint from `B` if and
only if `ξ_t^B(ℛ_t ω)` is disjoint from `A`. -/
theorem disjoint_infectedSet_iff_timeRev {ω : HarrisEnv V} {G : SimpleGraph V} {rate t : ℝ}
    {A B : Set V} :
    Disjoint (ω.infectedSet G rate A t) B ↔
      Disjoint ((ω.timeRev t).infectedSet G rate B t) A := by
  rw [Set.disjoint_iff_inter_eq_empty, Set.disjoint_iff_inter_eq_empty,
    ← Set.not_nonempty_iff_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    nonempty_infectedSet_inter_iff_timeRev]

/-! ### Graph homomorphisms, isomorphisms, and finite induced-subgraph exhaustion -/

/-- Pushforward of open infection paths along a graph homomorphism `f : H →g G`. -/
theorem HasOpenPath.map_hom {H : SimpleGraph W} {G : SimpleGraph V} (f : H →g G)
    {ω : HarrisEnv V} {rate s t : ℝ} {w₁ w₂ : W}
    (h : (ω.comap f).HasOpenPath H rate s w₁ t w₂) :
    ω.HasOpenPath G rate s (f w₁) t (f w₂) := by
  induction h with
  | residence hst hfree =>
    exact .residence hst ((isRecoveryFree_comap_iff f ω _ _ _).mp hfree)
  | arrowStep hsm hmt hfree harrow _ ih =>
    exact .arrowStep hsm hmt ((isRecoveryFree_comap_iff f ω _ _ _).mp hfree)
      (hasActiveArrow_comap f harrow) ih

/-- Image inclusion `f(ξ_t^A(H, rate, f^* ω)) ⊆ ξ_t^{f(A)}(G, rate, ω)` along a graph homomorphism
`f : H →g G`. -/
theorem image_infectedSet_comap_subset {H : SimpleGraph W} {G : SimpleGraph V} (f : H →g G)
    (ω : HarrisEnv V) (rate : ℝ) (A : Set W) (t : ℝ) :
    f '' ((ω.comap f).infectedSet H rate A t) ⊆ ω.infectedSet G rate (f '' A) t := by
  rintro _ ⟨w, ⟨w₀, hw₀, hp⟩, rfl⟩
  exact ⟨f w₀, ⟨w₀, hw₀, rfl⟩, hp.map_hom f⟩

/-- Open infection paths are invariant under pullback along a graph isomorphism `e : H ≃g G`. -/
@[simp]
theorem hasOpenPath_comap_iso_iff {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G)
    {ω : HarrisEnv V} {rate s t : ℝ} {w₁ w₂ : W} :
    (ω.comap e).HasOpenPath H rate s w₁ t w₂ ↔
      ω.HasOpenPath G rate s (e w₁) t (e w₂) := by
  refine ⟨fun h ↦ h.map_hom e.toHom, fun h ↦ ?_⟩
  have heq : (ω.comap e).comap e.symm = ω := by
    ext
    · simp
    · simp
  have hcomap : ((ω.comap e).comap e.symm).HasOpenPath G rate s (e w₁) t (e w₂) := by
    rwa [heq]
  have hmap := hcomap.map_hom e.symm.toHom
  simpa using hmap

/-- Equivariance `e(ξ_t^A(H, rate, e^* ω)) = ξ_t^{e(A)}(G, rate, ω)` of the pathwise infected set
along a graph isomorphism `e : H ≃g G`. -/
theorem image_infectedSet_comap_iso {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G)
    (ω : HarrisEnv V) (rate : ℝ) (A : Set W) (t : ℝ) :
    e '' ((ω.comap e).infectedSet H rate A t) = ω.infectedSet G rate (e '' A) t := by
  refine Set.Subset.antisymm (image_infectedSet_comap_subset e.toHom ω rate A t) ?_
  rintro v ⟨_, ⟨w₀, hw₀, rfl⟩, hp⟩
  refine ⟨e.symm v, ⟨w₀, hw₀, ?_⟩, e.apply_symm_apply v⟩
  rw [hasOpenPath_comap_iso_iff, e.apply_symm_apply]
  exact hp

/-- Finite-set exhaustion of open infection paths: `(s, u) ⇝_{G, rate, ω} (t, v)` holds if and
only if it holds inside the induced subgraph `G.induce S` on some `Set.Finite` vertex subset
`S ⊆ V` containing `u` and `v`. -/
theorem hasOpenPath_iff_exists_finite_induce {ω : HarrisEnv V} {G : SimpleGraph V} {rate s t : ℝ}
    {u v : V} :
    ω.HasOpenPath G rate s u t v ↔
      ∃ (S : Set V) (_ : S.Finite) (hu : u ∈ S) (hv : v ∈ S),
        (ω.comap (Subtype.val : ↑S → V)).HasOpenPath (G.induce S) rate s ⟨u, hu⟩ t ⟨v, hv⟩ := by
  refine ⟨fun h ↦ ?_, fun ⟨S, _, hu, hv, hp⟩ ↦ hp.map_hom (SimpleGraph.Hom.comap Subtype.val G)⟩
  induction h with
  | @residence s₀ t₀ u₀ hst hfree =>
    exact ⟨{u₀}, Set.finite_singleton u₀, rfl, rfl, .residence hst hfree⟩
  | @arrowStep s₀ m t₀ u₀ w v₀ hsm hmt hfree harrow _ ih =>
    obtain ⟨S₀, hS₀, hw, hv₀, hp₀⟩ := ih
    refine ⟨insert u₀ S₀, hS₀.insert u₀, Set.mem_insert u₀ S₀, Set.mem_insert_of_mem u₀ hv₀, ?_⟩
    let ι : G.induce S₀ →g G.induce (insert u₀ S₀) :=
      (G.induceHomOfLE (Set.subset_insert u₀ S₀)).toHom
    have hp₁ : (ω.comap (Subtype.val : ↑(insert u₀ S₀) → V)).HasOpenPath
        (G.induce (insert u₀ S₀)) rate m ⟨w, Set.mem_insert_of_mem u₀ hw⟩ t₀
        ⟨v₀, Set.mem_insert_of_mem u₀ hv₀⟩ := by
      have hp₀' : (((ω.comap (Subtype.val : ↑(insert u₀ S₀) → V)).comap ι)).HasOpenPath
          (G.induce S₀) rate m ⟨w, hw⟩ t₀ ⟨v₀, hv₀⟩ := hp₀
      exact hp₀'.map_hom ι
    have harrow' : (ω.comap (Subtype.val : ↑(insert u₀ S₀) → V)).HasActiveArrow
        (G.induce (insert u₀ S₀)) rate ⟨u₀, Set.mem_insert u₀ S₀⟩
        ⟨w, Set.mem_insert_of_mem u₀ hw⟩ m := ⟨harrow.1, harrow.2⟩
    exact .arrowStep hsm hmt hfree harrow' hp₁

/-- `Finset` exhaustion of open infection paths: `(s, u) ⇝_{G, rate, ω} (t, v)` holds in `G` if
and only if there exists a finite vertex subset `F : Finset V` containing `u` and `v` in whose
induced subgraph `G.induce (F : Set V)` the pulled-back open path holds. -/
theorem hasOpenPath_iff_exists_finset_induce {ω : HarrisEnv V} {G : SimpleGraph V} {rate s t : ℝ}
    {u v : V} :
    ω.HasOpenPath G rate s u t v ↔
      ∃ (F : Finset V) (hu : u ∈ F) (hv : v ∈ F),
        (ω.comap (Subtype.val : ↑(F : Set V) → V)).HasOpenPath
          (G.induce (F : Set V)) rate s ⟨u, hu⟩ t ⟨v, hv⟩ := by
  rw [hasOpenPath_iff_exists_finite_induce]
  refine ⟨fun ⟨S, hS, hu, hv, hp⟩ ↦ ?_, fun ⟨F, hu, hv, hp⟩ ↦ ⟨F, F.finite_toSet, hu, hv, hp⟩⟩
  refine ⟨hS.toFinset, hS.mem_toFinset.mpr hu, hS.mem_toFinset.mpr hv, ?_⟩
  let e : G.induce S ≃g G.induce (hS.toFinset : Set V) :=
    SimpleGraph.Iso.refl.induce
      ⟨fun x hx ↦ hS.mem_toFinset.mpr hx, Set.injOn_id S,
        fun x hx ↦ ⟨x, hS.mem_toFinset.mp hx, rfl⟩⟩
  have hp' : (((ω.comap (Subtype.val : ↑(hS.toFinset : Set V) → V)).comap e)).HasOpenPath
      (G.induce S) rate s ⟨u, hu⟩ t ⟨v, hv⟩ := hp
  exact hp'.map_hom e.toHom

/-! ### Environment comparison and explicit propagation/blocking separation witnesses -/

/-- Environment comparison for open infection paths: shrinking recovery sets and enlarging arrow
sets preserves all open paths. -/
theorem HasOpenPath.mono_env {ω₁ ω₂ : HarrisEnv V} {G : SimpleGraph V} {rate s t : ℝ} {u v : V}
    (hrec : ∀ x, ω₂.recoveries x ⊆ ω₁.recoveries x)
    (harr : ∀ x y, ω₁.arrows x y ⊆ ω₂.arrows x y)
    (h : ω₁.HasOpenPath G rate s u t v) : ω₂.HasOpenPath G rate s u t v := by
  induction h with
  | residence hst hfree =>
    exact .residence hst (hfree.mono_left (hrec _))
  | arrowStep hsm hmt hfree harrow _ ih =>
    rcases harrow with ⟨hadj, r, hr, hmem⟩
    exact .arrowStep hsm hmt (hfree.mono_left (hrec _)) ⟨hadj, r, hr, harr _ _ hmem⟩ ih

/-- Environment comparison for pathwise infected sets: shrinking recovery sets and enlarging arrow
sets enlarges `infectedSet`. -/
theorem infectedSet_mono_env {ω₁ ω₂ : HarrisEnv V} {G : SimpleGraph V} {rate t : ℝ} {A : Set V}
    (hrec : ∀ x, ω₂.recoveries x ⊆ ω₁.recoveries x)
    (harr : ∀ x y, ω₁.arrows x y ⊆ ω₂.arrows x y) :
    ω₁.infectedSet G rate A t ⊆ ω₂.infectedSet G rate A t :=
  fun _ ⟨u, hu, hp⟩ ↦ ⟨u, hu, hp.mono_env hrec harr⟩

/-- Witness Harris environment `ω_spread(u, v)` placing a single recovery mark at `(u, 2)` and a
single zero-threshold arrow `(1, 0)` from `u` to `v`, allowing infection from `{u}` to jump to `v`
at `t = 1` before `u` recovers at `t = 2`. -/
def spreadEnv (u v : V) : HarrisEnv V where
  recoveries z := {τ | z = u ∧ τ = 2}
  arrows x y := {p | x = u ∧ y = v ∧ p = (1, 0)}

/-- Definitional expansion of `spreadEnv`. -/
theorem spreadEnv_def (u v : V) :
    spreadEnv u v =
      ⟨fun z ↦ {τ | z = u ∧ τ = 2}, fun x y ↦ {p | x = u ∧ y = v ∧ p = (1, 0)}⟩ := rfl

/-- Membership characterization for recovery marks in `spreadEnv u v`. -/
@[simp, grind =]
theorem mem_recoveries_spreadEnv {u v z : V} {τ : ℝ} :
    τ ∈ (spreadEnv u v).recoveries z ↔ z = u ∧ τ = 2 := Iff.rfl

/-- Membership characterization for transmission arrows in `spreadEnv u v`. -/
@[simp, grind =]
theorem mem_arrows_spreadEnv {u v x y : V} {p : ℝ × ℝ} :
    p ∈ (spreadEnv u v).arrows x y ↔ x = u ∧ y = v ∧ p = (1, 0) := Iff.rfl

/-- Witness Harris environment `ω_block(u, v)` placing an early recovery mark at `(u, 1 / 2)` prior
to the sole arrow `(1, 0)` from `u` to `v`, blocking all infection propagation from `{u}`. -/
def blockEnv (u v : V) : HarrisEnv V where
  recoveries z := {τ | z = u ∧ τ = 1 / 2}
  arrows x y := {p | x = u ∧ y = v ∧ p = (1, 0)}

/-- Definitional expansion of `blockEnv`. -/
theorem blockEnv_def (u v : V) :
    blockEnv u v =
      ⟨fun z ↦ {τ | z = u ∧ τ = 1 / 2}, fun x y ↦ {p | x = u ∧ y = v ∧ p = (1, 0)}⟩ := rfl

/-- Membership characterization for recovery marks in `blockEnv u v`. -/
@[simp, grind =]
theorem mem_recoveries_blockEnv {u v z : V} {τ : ℝ} :
    τ ∈ (blockEnv u v).recoveries z ↔ z = u ∧ τ = 1 / 2 := Iff.rfl

/-- Membership characterization for transmission arrows in `blockEnv u v`. -/
@[simp, grind =]
theorem mem_arrows_blockEnv {u v x y : V} {p : ℝ × ℝ} :
    p ∈ (blockEnv u v).arrows x y ↔ x = u ∧ y = v ∧ p = (1, 0) := Iff.rfl

/-- Whenever `u` and `v` are adjacent in `G` and `0 < rate`, infection in `spreadEnv u v` starting
from `{u}` bypasses the later recovery at `(u, 2)` via the arrow at `t = 1` and yields
`ξ_3^{{u}} = {v}`. -/
theorem infectedSet_spreadEnv_eq_singleton {G : SimpleGraph V} {u v : V} {rate : ℝ}
    (hadj : G.Adj u v) (hrate : 0 < rate) :
    (spreadEnv u v).infectedSet G rate {u} 3 = {v} := by
  ext z
  simp only [mem_infectedSet, Set.mem_singleton_iff, exists_eq_left]
  refine ⟨fun hp ↦ ?_, fun hz ↦ ?_⟩
  · cases hp with
    | residence _ hfree =>
      exfalso
      exact isRecoveryFree_iff _ _ _ _ |>.mp hfree 2 ⟨by norm_num, by norm_num⟩ ⟨rfl, rfl⟩
    | arrowStep _ _ _ harrow hrest =>
      rcases harrow with ⟨_, _, _, _, rfl, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      cases hrest with
      | residence _ _ => rfl
      | arrowStep _ _ _ harrow₂ _ =>
        rcases harrow₂ with ⟨_, _, _, hvu, _, _⟩
        exact (hadj.ne hvu.symm).elim
  · subst hz
    refine .arrowStep (m := 1) (by norm_num) (by norm_num) ?_
      ⟨hadj, 0, ⟨le_rfl, hrate⟩, rfl, rfl, rfl⟩ (.residence (by norm_num) ?_)
    · rw [isRecoveryFree_iff]
      rintro τ hτ ⟨_, rfl⟩
      linarith [hτ.2]
    · rw [isRecoveryFree_iff]
      rintro τ _ ⟨hvu, _⟩
      exact hadj.ne hvu.symm

/-- In `blockEnv u v`, early recovery at `t = 1 / 2` blocks both residence up to `t = 3` and the
arrow at `t = 1`, yielding `ξ_3^{{u}} = ∅` for every graph `G` and rate `rate`. -/
theorem infectedSet_blockEnv_eq_empty {G : SimpleGraph V} {u v : V} {rate : ℝ} :
    (blockEnv u v).infectedSet G rate {u} 3 = ∅ := by
  ext z
  simp only [mem_infectedSet, Set.mem_singleton_iff, exists_eq_left, Set.mem_empty_iff_false,
    iff_false]
  intro hp
  cases hp with
  | residence _ hfree =>
    exact isRecoveryFree_iff _ _ _ _ |>.mp hfree (1 / 2) ⟨by norm_num, by norm_num⟩ ⟨rfl, rfl⟩
  | arrowStep _ _ hfree harrow _ =>
    rcases harrow with ⟨_, _, _, _, _, hpair⟩
    rcases Prod.mk.inj hpair with ⟨rfl, _⟩
    exact isRecoveryFree_iff _ _ _ _ |>.mp hfree (1 / 2) ⟨by norm_num, by norm_num⟩ ⟨rfl, rfl⟩

/-- Non-vacuity and separation witness for `IsRecoveryFree` on any nontrivial vertex type `V`:
in `spreadEnv u v`, vertex `v` is recovery-free on `[0, 3]` whereas `u` is not. -/
theorem exists_isRecoveryFree_and_not [Nontrivial V] :
    ∃ (ω : HarrisEnv V) (u v : V),
      u ≠ v ∧ ω.IsRecoveryFree v 0 3 ∧ ¬ ω.IsRecoveryFree u 0 3 := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  refine ⟨spreadEnv u v, u, v, huv, ?_, ?_⟩
  · rw [isRecoveryFree_iff]
    rintro τ _ ⟨hvu, _⟩
    exact huv hvu.symm
  · intro hfree
    exact (isRecoveryFree_iff _ _ _ _).mp hfree 2 ⟨by norm_num, by norm_num⟩ ⟨rfl, rfl⟩

/-- Non-vacuity and separation witness for `HasActiveArrow` on any nontrivial vertex type `V`:
on `⊤ : SimpleGraph V` at rate `1` in `spreadEnv u v`, there is an active arrow from `u` to `v`
at time `1` but none from `v` to `u`. -/
theorem exists_hasActiveArrow_and_not [Nontrivial V] :
    ∃ (G : SimpleGraph V) (ω : HarrisEnv V) (u v : V),
      u ≠ v ∧ ω.HasActiveArrow G 1 u v 1 ∧ ¬ ω.HasActiveArrow G 1 v u 1 := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  refine ⟨⊤, spreadEnv u v, u, v, huv, ⟨huv, 0, ⟨le_rfl, zero_lt_one⟩, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨_, _, _, hvu, _, _⟩
  exact huv hvu.symm

/-- Non-vacuity and separation witness on any `[Nontrivial V]` carrier: on `⊤ : SimpleGraph V` at
unit rate, `spreadEnv` transports infection strictly across distinct vertices (`ξ_3^{{u}} = {v}`)
whereas `blockEnv` extinguishes infection completely (`ξ_3^{{u}} = ∅`). -/
theorem exists_nontrivial_spread_and_block [Nontrivial V] :
    ∃ (G : SimpleGraph V) (u v : V) (ω₁ ω₂ : HarrisEnv V),
      G.Adj u v ∧ u ≠ v ∧
        ω₁.infectedSet G 1 {u} 3 = {v} ∧
        ω₂.infectedSet G 1 {u} 3 = ∅ := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hadj : (⊤ : SimpleGraph V).Adj u v := SimpleGraph.top_adj u v |>.mpr huv
  exact ⟨⊤, u, v, spreadEnv u v, blockEnv u v, hadj, huv,
    infectedSet_spreadEnv_eq_singleton hadj zero_lt_one, infectedSet_blockEnv_eq_empty⟩

end OpenPaths

end HarrisEnv

end ProbabilityTheory
