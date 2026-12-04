module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.Basic

import Mathlib.Topology.Algebra.Ring.Real

/-!
# Interval Covering Relations, Fixed-Point Existence, and Pullback Chains

This module develops the topological and order-theoretic calculus of interval covering
(`Dynamics.CoversInterval`, $I \xrightarrow{f} J$, meaning $J \subseteq f(I)$), self-covering sets
(`Dynamics.IsSelfCovering`), finite and periodic covering chains (`Dynamics.IsCoveringChain`,
`Dynamics.IsPeriodicCoveringLoop`), finite itinerary realization (`Dynamics.FollowsItineraryUpTo`),
fixed-point and periodic-point theorems on ordered and unordered intervals, and the subinterval
pullback and finite covering-chain realization theorems on $\mathbb{R}$.

## Main declarations

- `Dynamics.CoversInterval`, `Dynamics.IsSelfCovering`: interval covering $J \subseteq f(I)$ and
  self-covering $I \subseteq f(I)$.
- `Dynamics.IsCoveringChain`, `Dynamics.IsInfiniteCoveringChain`,
  `Dynamics.IsPeriodicCoveringLoop`, `Dynamics.FollowsItineraryUpTo`: finite, infinite, and
  periodic covering chains and finite itinerary tracking.
- `Dynamics.coversInterval_Icc_of_exists_le_ge`, `Dynamics.coversInterval_Icc_of_le_of_le`,
  `Dynamics.coversInterval_Icc_of_ge_of_le`, `Dynamics.coversInterval_Icc_of_subset_uIcc`:
  intermediate-value criteria for $[a, b] \xrightarrow{f} [c, d]$.
- `Dynamics.exists_mem_Icc_isFixedPt_of_isSelfCovering`,
  `Dynamics.exists_mem_uIcc_isFixedPt_of_isSelfCovering`,
  `Dynamics.exists_mem_Icc_isPeriodicPt_of_coversInterval_iterate`: fixed-point and periodic-point
  existence from self-covering.
- `Dynamics.exists_Icc_subset_and_image_eq_of_coversInterval`,
  `Dynamics.exists_Icc_subset_itinerary_and_coversInterval_iterate`,
  `Dynamics.exists_mem_itinerary_and_iterate_eq_of_isCoveringChain`,
  `Dynamics.exists_isPeriodicPt_and_itinerary_of_isCoveringChain`: subinterval pullback, finite
  covering-chain pullback, and periodic orbit realization for closed covering loops.
- `Dynamics.not_isCoveringChain_id_disjoint`, `Dynamics.not_isInfiniteCoveringChain_id_disjoint`,
  `Dynamics.not_isPeriodicCoveringLoop_id_disjoint`, `Dynamics.exists_not_isCoveringChain_and_loop`:
  concrete `[Nontrivial]` negative witnesses on $\mathbb{R}$.
-/

@[expose] public section

namespace Dynamics

open Set Function

section GeneralCovering

variable {α β : Type*}

/-- Subset $I$ covers subset $J$ under $f : \alpha \to \alpha$ ($I \xrightarrow{f} J$) if
$J \subseteq f(I)$. -/
def CoversInterval (f : α → α) (I J : Set α) : Prop :=
  J ⊆ f '' I

/-- Definitional equality for `Dynamics.CoversInterval`. -/
theorem coversInterval_def (f : α → α) (I J : Set α) :
    CoversInterval f I J = (J ⊆ f '' I) := rfl

/-- Pointwise characterization of `Dynamics.CoversInterval`. -/
@[simp, grind =]
theorem coversInterval_iff {f : α → α} {I J : Set α} :
    CoversInterval f I J ↔ ∀ y ∈ J, ∃ x ∈ I, f x = y := by
  simp [CoversInterval, subset_def]

/-- Bridge from `Dynamics.CoversInterval` to `Set.SurjOn`. -/
theorem coversInterval_iff_surjOn {f : α → α} {I J : Set α} :
    CoversInterval f I J ↔ SurjOn f I J := Iff.rfl

/-- Subset $I$ self-covers under $f : \alpha \to \alpha$ if $I \xrightarrow{f} I$. -/
def IsSelfCovering (f : α → α) (I : Set α) : Prop :=
  CoversInterval f I I

/-- Definitional equality for `Dynamics.IsSelfCovering`. -/
theorem isSelfCovering_def (f : α → α) (I : Set α) :
    IsSelfCovering f I = CoversInterval f I I := rfl

/-- Characterization of `Dynamics.IsSelfCovering` in terms of `Dynamics.CoversInterval`. -/
@[simp, grind =]
theorem isSelfCovering_iff {f : α → α} {I : Set α} :
    IsSelfCovering f I ↔ CoversInterval f I I := Iff.rfl

/-- A sequence of sets $\mathcal{I} : \mathbb{N} \to \mathrm{Set}\,\alpha$ is an $n$-step
$f$-covering chain if $I_k \xrightarrow{f} I_{k+1}$ for all $k < n$. -/
def IsCoveringChain (f : α → α) (I : ℕ → Set α) (n : ℕ) : Prop :=
  ∀ k < n, CoversInterval f (I k) (I (k + 1))

/-- Definitional equality for `Dynamics.IsCoveringChain`. -/
theorem isCoveringChain_def (f : α → α) (I : ℕ → Set α) (n : ℕ) :
    IsCoveringChain f I n = (∀ k < n, CoversInterval f (I k) (I (k + 1))) := rfl

/-- Characterization of `Dynamics.IsCoveringChain`. -/
@[simp, grind =]
theorem isCoveringChain_iff {f : α → α} {I : ℕ → Set α} {n : ℕ} :
    IsCoveringChain f I n ↔ ∀ k < n, CoversInterval f (I k) (I (k + 1)) := Iff.rfl

/-- Every sequence of subsets is trivially a $0$-step $f$-covering chain. -/
theorem isCoveringChain_zero (f : α → α) (I : ℕ → Set α) :
    IsCoveringChain f I 0 := fun _ hk ↦ absurd hk (Nat.not_lt_zero _)

/-- Inductive step characterization of an $(n + 1)$-step $f$-covering chain: it is an $n$-step
covering chain together with the final covering step $I_n \xrightarrow{f} I_{n+1}$. -/
theorem isCoveringChain_succ_iff {f : α → α} {I : ℕ → Set α} {n : ℕ} :
    IsCoveringChain f I (n + 1) ↔
      IsCoveringChain f I n ∧ CoversInterval f (I n) (I (n + 1)) := by
  simp only [isCoveringChain_iff]
  refine ⟨fun h ↦ ⟨fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)⟩, ?_⟩
  rintro ⟨hn, hlast⟩ k hk
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
  · exact hn k hlt
  · exact hlast

/-- A sequence of sets $\mathcal{I} : \mathbb{N} \to \mathrm{Set}\,\alpha$ is an infinite
$f$-covering chain if $I_k \xrightarrow{f} I_{k+1}$ for all $k \in \mathbb{N}$. -/
def IsInfiniteCoveringChain (f : α → α) (I : ℕ → Set α) : Prop :=
  ∀ k : ℕ, CoversInterval f (I k) (I (k + 1))

/-- Definitional equality for `Dynamics.IsInfiniteCoveringChain`. -/
theorem isInfiniteCoveringChain_def (f : α → α) (I : ℕ → Set α) :
    IsInfiniteCoveringChain f I = (∀ k : ℕ, CoversInterval f (I k) (I (k + 1))) := rfl

/-- Characterization of `Dynamics.IsInfiniteCoveringChain`. -/
@[simp, grind =]
theorem isInfiniteCoveringChain_iff {f : α → α} {I : ℕ → Set α} :
    IsInfiniteCoveringChain f I ↔ ∀ k : ℕ, CoversInterval f (I k) (I (k + 1)) := Iff.rfl

/-- Every finite prefix of length $n$ of an infinite $f$-covering chain is an $n$-step
$f$-covering chain. -/
theorem IsInfiniteCoveringChain.isCoveringChain {f : α → α} {I : ℕ → Set α}
    (h : IsInfiniteCoveringChain f I) (n : ℕ) : IsCoveringChain f I n :=
  fun k _ ↦ h k

/-- A sequence of sets $\mathcal{I} : \mathbb{N} \to \mathrm{Set}\,\alpha$ is a periodic
$f$-covering loop of period $n$ if it is an $n$-step $f$-covering chain with $I_n = I_0$. -/
def IsPeriodicCoveringLoop (f : α → α) (I : ℕ → Set α) (n : ℕ) : Prop :=
  IsCoveringChain f I n ∧ I n = I 0

/-- Definitional equality for `Dynamics.IsPeriodicCoveringLoop`. -/
theorem isPeriodicCoveringLoop_def (f : α → α) (I : ℕ → Set α) (n : ℕ) :
    IsPeriodicCoveringLoop f I n = (IsCoveringChain f I n ∧ I n = I 0) := rfl

/-- Characterization of `Dynamics.IsPeriodicCoveringLoop`. -/
@[simp, grind =]
theorem isPeriodicCoveringLoop_iff {f : α → α} {I : ℕ → Set α} {n : ℕ} :
    IsPeriodicCoveringLoop f I n ↔ IsCoveringChain f I n ∧ I n = I 0 := Iff.rfl

/-- A point $x \in \alpha$ follows the $n$-step itinerary $I : \mathbb{N} \to \mathrm{Set}\,\alpha$
under $f$ if $f^k(x) \in I_k$ for all $k \le n$. -/
def FollowsItineraryUpTo (f : α → α) (I : ℕ → Set α) (n : ℕ) (x : α) : Prop :=
  ∀ k ≤ n, (f^[k]) x ∈ I k

/-- Definitional equality for `Dynamics.FollowsItineraryUpTo`. -/
theorem followsItineraryUpTo_def (f : α → α) (I : ℕ → Set α) (n : ℕ) (x : α) :
    FollowsItineraryUpTo f I n x = (∀ k ≤ n, (f^[k]) x ∈ I k) := rfl

/-- Characterization of `Dynamics.FollowsItineraryUpTo`. -/
@[simp, grind =]
theorem followsItineraryUpTo_iff {f : α → α} {I : ℕ → Set α} {n : ℕ} {x : α} :
    FollowsItineraryUpTo f I n x ↔ ∀ k ≤ n, (f^[k]) x ∈ I k := Iff.rfl

/-- A point $x$ follows a $0$-step itinerary under $f$ if and only if $x \in I_0$. -/
theorem followsItineraryUpTo_zero_iff {f : α → α} {I : ℕ → Set α} {x : α} :
    FollowsItineraryUpTo f I 0 x ↔ x ∈ I 0 := by
  simp only [followsItineraryUpTo_iff, Nat.le_zero, forall_eq, iterate_zero, id_eq]

/-- Any point following an $n$-step itinerary $(I_k)_{k \le n}$ belongs to the initial set
$I_0$. -/
theorem FollowsItineraryUpTo.mem_zero {f : α → α} {I : ℕ → Set α} {n : ℕ} {x : α}
    (h : FollowsItineraryUpTo f I n x) : x ∈ I 0 :=
  h 0 (Nat.zero_le n)

/-- Any point following an $n$-step itinerary $(I_k)_{k \le n}$ under $f$ satisfies
$f^n(x) \in I_n$. -/
theorem FollowsItineraryUpTo.iterate_mem_last {f : α → α} {I : ℕ → Set α} {n : ℕ} {x : α}
    (h : FollowsItineraryUpTo f I n x) : (f^[n]) x ∈ I n :=
  h n le_rfl

/-- Under the identity map, $I$ covers $J$ if and only if $J \subseteq I$. -/
theorem coversInterval_id_iff {I J : Set α} :
    CoversInterval (id : α → α) I J ↔ J ⊆ I := by
  simp [CoversInterval]

/-- Every subset $I \subseteq \alpha$ self-covers under the identity map. -/
theorem isSelfCovering_id (I : Set α) : IsSelfCovering (id : α → α) I := by
  simp [IsSelfCovering]

/-- Monotonicity of `Dynamics.CoversInterval`: enlarging the domain set or shrinking the target set
preserves covering. -/
theorem CoversInterval.mono {f : α → α} {I I' J J' : Set α}
    (h : CoversInterval f I J) (hI : I ⊆ I') (hJ : J' ⊆ J) :
    CoversInterval f I' J' :=
  hJ.trans (h.trans (image_mono hI))

/-- Composition law for interval covering: if $I \xrightarrow{f} J$ and $J \xrightarrow{g} K$, then
$I \xrightarrow{g \circ f} K$. -/
theorem CoversInterval.comp {f g : α → α} {I J K : Set α}
    (hf : CoversInterval f I J) (hg : CoversInterval g J K) :
    CoversInterval (g ∘ f) I K := by
  rw [CoversInterval, image_comp]
  exact hg.trans (image_mono hf)

/-- If $I$ self-covers under $f$, then $I$ self-covers under every iterate $f^n$. -/
theorem IsSelfCovering.iterate {f : α → α} {I : Set α}
    (h : IsSelfCovering f I) (n : ℕ) : IsSelfCovering (f^[n]) I := by
  induction n with
  | zero => simp [IsSelfCovering]
  | succ n ih =>
    rw [IsSelfCovering, iterate_succ]
    exact h.comp ih

/-- Along any $n$-step $f$-covering chain $(I_k)_{k \in \mathbb{N}}$, the initial set $I_0$ covers
$I_n$ under $f^n$. -/
theorem IsCoveringChain.coversInterval_iterate {f : α → α} {I : ℕ → Set α} {n : ℕ}
    (h : IsCoveringChain f I n) : CoversInterval (f^[n]) (I 0) (I n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [isCoveringChain_succ_iff] at h
    rw [iterate_succ']
    exact (ih h.1).comp h.2

/-- If $I \xrightarrow{f} J_1$ and $I \xrightarrow{f} J_2$, then
$I \xrightarrow{f} J_1 \cup J_2$. -/
theorem CoversInterval.union_right {f : α → α} {I J₁ J₂ : Set α}
    (h₁ : CoversInterval f I J₁) (h₂ : CoversInterval f I J₂) :
    CoversInterval f I (J₁ ∪ J₂) :=
  union_subset h₁ h₂

/-- If $I_1 \xrightarrow{f} J_1$ and $I_2 \xrightarrow{f} J_2$, then
$I_1 \cup I_2 \xrightarrow{f} J_1 \cup J_2$. -/
theorem CoversInterval.union_union {f : α → α} {I₁ I₂ J₁ J₂ : Set α}
    (h₁ : CoversInterval f I₁ J₁) (h₂ : CoversInterval f I₂ J₂) :
    CoversInterval f (I₁ ∪ I₂) (J₁ ∪ J₂) := by
  rw [CoversInterval, image_union]
  exact union_subset_union h₁ h₂

/-- Semiconjugacy transport for `Dynamics.CoversInterval`: if $\pi \circ f = g \circ \pi$ and
$I \xrightarrow{f} J$, then $\pi(I) \xrightarrow{g} \pi(J)$. -/
theorem CoversInterval.image_semiconj {f : α → α} {g : β → β} {π : α → β}
    (hπ : Semiconj π f g) {I J : Set α} (h : CoversInterval f I J) :
    CoversInterval g (π '' I) (π '' J) := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, rfl⟩ := h hy
  exact ⟨π x, mem_image_of_mem π hx, (hπ x).symm⟩

end GeneralCovering

section OrderedTopologicalCovering

variable {α : Type*} [TopologicalSpace α] [ConditionallyCompleteLinearOrder α]
  [OrderTopology α] [DenselyOrdered α]

/-- **Intermediate value covering criterion**: if $f$ is continuous on $[a, b]$ and takes a value
$\le c$ and a value $\ge d$ on $[a, b]$, then $[a, b] \xrightarrow{f} [c, d]$. -/
theorem coversInterval_Icc_of_exists_le_ge {f : α → α} {a b c d : α}
    (hf : ContinuousOn f (Icc a b))
    (hu : ∃ u ∈ Icc a b, f u ≤ c) (hv : ∃ v ∈ Icc a b, d ≤ f v) :
    CoversInterval f (Icc a b) (Icc c d) := by
  rintro y ⟨hcy, hyd⟩
  rcases hu with ⟨u, huI, hfu⟩
  rcases hv with ⟨v, hvI, hfv⟩
  exact isPreconnected_Icc.intermediate_value huI hvI hf ⟨hfu.trans hcy, hyd.trans hfv⟩

/-- If $a \le b$, $f$ is continuous on $[a, b]$, $f(a) \le c$, and $d \le f(b)$, then
$[a, b] \xrightarrow{f} [c, d]$. -/
theorem coversInterval_Icc_of_le_of_le {f : α → α} {a b c d : α}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hac : f a ≤ c) (hdb : d ≤ f b) :
    CoversInterval f (Icc a b) (Icc c d) :=
  coversInterval_Icc_of_exists_le_ge hf
    ⟨a, left_mem_Icc.mpr hab, hac⟩ ⟨b, right_mem_Icc.mpr hab, hdb⟩

/-- If $a \le b$, $f$ is continuous on $[a, b]$, $f(b) \le c$, and $d \le f(a)$, then
$[a, b] \xrightarrow{f} [c, d]$. -/
theorem coversInterval_Icc_of_ge_of_le {f : α → α} {a b c d : α}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hbc : f b ≤ c) (hda : d ≤ f a) :
    CoversInterval f (Icc a b) (Icc c d) :=
  coversInterval_Icc_of_exists_le_ge hf
    ⟨b, right_mem_Icc.mpr hab, hbc⟩ ⟨a, left_mem_Icc.mpr hab, hda⟩

/-- If $a \le b$, $f$ is continuous on $[a, b]$, and
$[c, d] \subseteq \llbracket f(a), f(b) \rrbracket$,
then $[a, b] \xrightarrow{f} [c, d]$. -/
theorem coversInterval_Icc_of_subset_uIcc {f : α → α} {a b c d : α}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hsub : Icc c d ⊆ uIcc (f a) (f b)) :
    CoversInterval f (Icc a b) (Icc c d) :=
  hsub.trans (hf.surjOn_uIcc (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab))

/-- **Fixed-point theorem for self-covering intervals**: if $a \le b$, $f$ is continuous on
$[a, b]$, and $[a, b] \xrightarrow{f} [a, b]$, then $f$ has a fixed point in $[a, b]$. -/
theorem exists_mem_Icc_isFixedPt_of_isSelfCovering {f : α → α} {a b : α}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hcov : IsSelfCovering f (Icc a b)) :
    ∃ c ∈ Icc a b, IsFixedPt f c :=
  exists_mem_Icc_isFixedPt_of_surjOn hf hab hcov

/-- **Unified fixed-point theorem on ordered intervals**: if $a \le b$, $f$ is continuous on
$[a, b]$, and $f$ either maps $[a, b]$ into $[a, b]$ or self-covers $[a, b]$, then $f$ has a fixed
point in $[a, b]$. -/
theorem exists_mem_Icc_isFixedPt_of_mapsTo_or_isSelfCovering {f : α → α} {a b : α}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h : MapsTo f (Icc a b) (Icc a b) ∨ IsSelfCovering f (Icc a b)) :
    ∃ c ∈ Icc a b, IsFixedPt f c :=
  h.elim (exists_mem_Icc_isFixedPt_of_mapsTo hf hab)
    (exists_mem_Icc_isFixedPt_of_isSelfCovering hab hf)

/-- **Fixed-point theorem for self-covering unordered intervals**: if $f$ is continuous on
$\llbracket a, b \rrbracket$ and
$\llbracket a, b \rrbracket \xrightarrow{f} \llbracket a, b \rrbracket$,
then $f$ has a fixed point in $\llbracket a, b \rrbracket$. -/
theorem exists_mem_uIcc_isFixedPt_of_isSelfCovering {f : α → α} {a b : α}
    (hf : ContinuousOn f (uIcc a b)) (hcov : IsSelfCovering f (uIcc a b)) :
    ∃ c ∈ uIcc a b, IsFixedPt f c :=
  exists_mem_uIcc_isFixedPt_of_surjOn hf hcov

/-- **Unified fixed-point theorem on unordered intervals**: if $f$ is continuous on
$\llbracket a, b \rrbracket$ and either maps $\llbracket a, b \rrbracket$ into itself or
self-covers $\llbracket a, b \rrbracket$, then $f$ has a fixed point in
$\llbracket a, b \rrbracket$. -/
theorem exists_mem_uIcc_isFixedPt_of_mapsTo_or_isSelfCovering {f : α → α} {a b : α}
    (hf : ContinuousOn f (uIcc a b))
    (h : MapsTo f (uIcc a b) (uIcc a b) ∨ IsSelfCovering f (uIcc a b)) :
    ∃ c ∈ uIcc a b, IsFixedPt f c :=
  h.elim (exists_mem_uIcc_isFixedPt_of_mapsTo hf)
    (exists_mem_uIcc_isFixedPt_of_isSelfCovering hf)

/-- **Periodic-point theorem for iterate-covering intervals**: if $a \le b$, $f^n$ is continuous on
$[a, b]$, and $[a, b] \xrightarrow{f^n} [a, b]$, then $f$ has an $n$-periodic point in $[a, b]$. -/
theorem exists_mem_Icc_isPeriodicPt_of_coversInterval_iterate {f : α → α} {a b : α} {n : ℕ}
    (hab : a ≤ b) (hf : ContinuousOn (f^[n]) (Icc a b))
    (hcov : CoversInterval (f^[n]) (Icc a b) (Icc a b)) :
    ∃ c ∈ Icc a b, IsPeriodicPt f n c :=
  exists_mem_Icc_isFixedPt_of_isSelfCovering hab hf hcov

end OrderedTopologicalCovering

section RealPullbackAndChains

/-- **Subinterval pullback lemma**: if $a \le b$, $c \le d$, $f : \mathbb{R} \to \mathbb{R}$ is
continuous on $[a, b]$, and $[a, b] \xrightarrow{f} [c, d]$, then there exist
$a', b' \in \mathbb{R}$
with $a \le a' \le b' \le b$ such that $[a', b'] \xrightarrow{f} [c, d]$ and either
($f(a') = c$ and $f(b') = d$) or ($f(a') = d$ and $f(b') = c$). -/
theorem exists_Icc_subset_and_coversInterval_and_endpoints {f : ℝ → ℝ} {a b c d : ℝ}
    (hcd : c ≤ d) (hf : ContinuousOn f (Icc a b))
    (hcov : CoversInterval f (Icc a b) (Icc c d)) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧
      CoversInterval f (Icc a' b') (Icc c d) ∧
      ((f a' = c ∧ f b' = d) ∨ (f a' = d ∧ f b' = c)) := by
  obtain ⟨u, hu, hfu⟩ := hcov (left_mem_Icc.mpr hcd)
  obtain ⟨v, hv, hfv⟩ := hcov (right_mem_Icc.mpr hcd)
  rcases le_total u v with huv | hvu
  · refine ⟨u, v, hu.1, huv, hv.2, ?_, Or.inl ⟨hfu, hfv⟩⟩
    exact coversInterval_Icc_of_le_of_le huv
      (hf.mono (Icc_subset_Icc hu.1 hv.2)) hfu.le hfv.ge
  · refine ⟨v, u, hv.1, hvu, hu.2, ?_, Or.inr ⟨hfv, hfu⟩⟩
    exact coversInterval_Icc_of_ge_of_le hvu
      (hf.mono (Icc_subset_Icc hv.1 hu.2)) hfu.le hfv.ge

/-- **Minimal subinterval pullback with exact image**: if $c \le d$, $f : \mathbb{R} \to \mathbb{R}$
is continuous, and $[a, b] \xrightarrow{f} [c, d]$, then there exist $a', b' \in \mathbb{R}$ with
$a \le a' \le b' \le b$ such that $f([a', b']) = [c, d]$ and either ($f(a') = c$ and $f(b') = d$)
or ($f(a') = d$ and $f(b') = c$). -/
theorem exists_Icc_subset_and_image_eq_of_coversInterval {f : ℝ → ℝ} {a b c d : ℝ}
    (hcd : c ≤ d) (hf : Continuous f)
    (hcov : CoversInterval f (Icc a b) (Icc c d)) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧
      f '' Icc a' b' = Icc c d ∧
      ((f a' = c ∧ f b' = d) ∨ (f a' = d ∧ f b' = c)) := by
  rcases eq_or_lt_of_le hcd with rfl | hcd_lt
  · obtain ⟨u, hu, hfu⟩ := hcov (left_mem_Icc.mpr le_rfl)
    refine ⟨u, u, hu.1, le_rfl, hu.2, ?_, Or.inl ⟨hfu, hfu⟩⟩
    simp [hfu]
  · obtain ⟨u, hu, hfu⟩ := hcov (left_mem_Icc.mpr hcd)
    obtain ⟨v, hv, hfv⟩ := hcov (right_mem_Icc.mpr hcd)
    rcases le_total u v with huv | hvu
    · let S₁ : Set ℝ := Icc u v ∩ f ⁻¹' {c}
      have hS₁_ne : S₁.Nonempty := ⟨u, left_mem_Icc.mpr huv, hfu⟩
      have hS₁_cl : IsClosed S₁ := isClosed_Icc.inter (isClosed_singleton.preimage hf)
      have hS₁_bdd : BddAbove S₁ := bddAbove_Icc.mono inter_subset_left
      let a' : ℝ := sSup S₁
      have ha'_mem : a' ∈ S₁ := hS₁_cl.csSup_mem hS₁_ne hS₁_bdd
      have hua' : u ≤ a' := le_csSup hS₁_bdd ⟨left_mem_Icc.mpr huv, hfu⟩
      have ha'v : a' ≤ v := ha'_mem.1.2
      have hfa' : f a' = c := ha'_mem.2
      let S₂ : Set ℝ := Icc a' v ∩ f ⁻¹' {d}
      have hS₂_ne : S₂.Nonempty := ⟨v, right_mem_Icc.mpr ha'v, hfv⟩
      have hS₂_cl : IsClosed S₂ := isClosed_Icc.inter (isClosed_singleton.preimage hf)
      have hS₂_bdd : BddBelow S₂ := bddBelow_Icc.mono inter_subset_left
      let b' : ℝ := sInf S₂
      have hb'_mem : b' ∈ S₂ := hS₂_cl.csInf_mem hS₂_ne hS₂_bdd
      have ha'b' : a' ≤ b' := hb'_mem.1.1
      have hb'v : b' ≤ v := csInf_le hS₂_bdd ⟨right_mem_Icc.mpr ha'v, hfv⟩
      have hfb' : f b' = d := hb'_mem.2
      have hcov' : CoversInterval f (Icc a' b') (Icc c d) :=
        coversInterval_Icc_of_le_of_le ha'b' hf.continuousOn hfa'.le hfb'.ge
      have hmaps : f '' Icc a' b' ⊆ Icc c d := by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨?_, ?_⟩
        · by_contra! hlt
          have hxb' : x ≤ b' := hx.2
          have h_ivt : c ∈ f '' Icc x b' :=
            intermediate_value_Icc hxb' hf.continuousOn ⟨hlt.le, hfb' ▸ hcd⟩
          rcases h_ivt with ⟨w, hw, hfw⟩
          have hw_mem : w ∈ S₁ := ⟨⟨hua'.trans (hx.1.trans hw.1), hw.2.trans hb'v⟩, hfw⟩
          have hwa' : w ≤ a' := le_csSup hS₁_bdd hw_mem
          have hxw : x < w := lt_of_le_of_ne hw.1 (by rintro rfl; exact hlt.ne hfw)
          linarith [hx.1]
        · by_contra! hgt
          have ha'x : a' ≤ x := hx.1
          have h_ivt : d ∈ f '' Icc a' x :=
            intermediate_value_Icc ha'x hf.continuousOn ⟨hfa' ▸ hcd, hgt.le⟩
          rcases h_ivt with ⟨w, hw, hfw⟩
          have hw_mem : w ∈ S₂ := ⟨⟨hw.1, hw.2.trans (hx.2.trans hb'v)⟩, hfw⟩
          have hb'w : b' ≤ w := csInf_le hS₂_bdd hw_mem
          have hwx : w < x := lt_of_le_of_ne hw.2 (by rintro rfl; exact hgt.ne' hfw)
          linarith [hx.2]
      exact ⟨a', b', hu.1.trans hua', ha'b', hb'v.trans hv.2,
        Subset.antisymm hmaps hcov', Or.inl ⟨hfa', hfb'⟩⟩
    · let S₁ : Set ℝ := Icc v u ∩ f ⁻¹' {d}
      have hS₁_ne : S₁.Nonempty := ⟨v, left_mem_Icc.mpr hvu, hfv⟩
      have hS₁_cl : IsClosed S₁ := isClosed_Icc.inter (isClosed_singleton.preimage hf)
      have hS₁_bdd : BddAbove S₁ := bddAbove_Icc.mono inter_subset_left
      let a' : ℝ := sSup S₁
      have ha'_mem : a' ∈ S₁ := hS₁_cl.csSup_mem hS₁_ne hS₁_bdd
      have hva' : v ≤ a' := le_csSup hS₁_bdd ⟨left_mem_Icc.mpr hvu, hfv⟩
      have ha'u : a' ≤ u := ha'_mem.1.2
      have hfa' : f a' = d := ha'_mem.2
      let S₂ : Set ℝ := Icc a' u ∩ f ⁻¹' {c}
      have hS₂_ne : S₂.Nonempty := ⟨u, right_mem_Icc.mpr ha'u, hfu⟩
      have hS₂_cl : IsClosed S₂ := isClosed_Icc.inter (isClosed_singleton.preimage hf)
      have hS₂_bdd : BddBelow S₂ := bddBelow_Icc.mono inter_subset_left
      let b' : ℝ := sInf S₂
      have hb'_mem : b' ∈ S₂ := hS₂_cl.csInf_mem hS₂_ne hS₂_bdd
      have ha'b' : a' ≤ b' := hb'_mem.1.1
      have hb'u : b' ≤ u := csInf_le hS₂_bdd ⟨right_mem_Icc.mpr ha'u, hfu⟩
      have hfb' : f b' = c := hb'_mem.2
      have hcov' : CoversInterval f (Icc a' b') (Icc c d) :=
        coversInterval_Icc_of_ge_of_le ha'b' hf.continuousOn hfb'.le hfa'.ge
      have hmaps : f '' Icc a' b' ⊆ Icc c d := by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨?_, ?_⟩
        · by_contra! hlt
          have ha'x : a' ≤ x := hx.1
          have h_ivt : c ∈ f '' Icc a' x :=
            intermediate_value_Icc' ha'x hf.continuousOn ⟨hlt.le, hfa' ▸ hcd⟩
          rcases h_ivt with ⟨w, hw, hfw⟩
          have hw_mem : w ∈ S₂ := ⟨⟨hw.1, hw.2.trans (hx.2.trans hb'u)⟩, hfw⟩
          have hb'w : b' ≤ w := csInf_le hS₂_bdd hw_mem
          have hwx : w < x := lt_of_le_of_ne hw.2 (by rintro rfl; exact hlt.ne hfw)
          linarith [hx.2]
        · by_contra! hgt
          have hxb' : x ≤ b' := hx.2
          have h_ivt : d ∈ f '' Icc x b' :=
            intermediate_value_Icc' hxb' hf.continuousOn ⟨hfb' ▸ hcd, hgt.le⟩
          rcases h_ivt with ⟨w, hw, hfw⟩
          have hw_mem : w ∈ S₁ := ⟨⟨hva'.trans (hx.1.trans hw.1), hw.2.trans hb'u⟩, hfw⟩
          have hwa' : w ≤ a' := le_csSup hS₁_bdd hw_mem
          have hxw : x < w := lt_of_le_of_ne hw.1 (by rintro rfl; exact hgt.ne' hfw)
          linarith [hx.1]
      exact ⟨a', b', hv.1.trans hva', ha'b', hb'u.trans hu.2,
        Subset.antisymm hmaps hcov', Or.inr ⟨hfa', hfb'⟩⟩

/-- **Finite covering-chain pullback theorem**: given non-empty compact intervals
$I_k = [a_k, b_k] \subseteq \mathbb{R}$ ($a_k \le b_k$) forming an $n$-step $f$-covering chain
under a continuous map $f : \mathbb{R} \to \mathbb{R}$, there exists a compact subinterval
$[u, v] \subseteq I_0$ ($a_0 \le u \le v \le b_0$) such that every $x \in [u, v]$ follows the
$n$-step itinerary $(I_k)_{k \le n}$ and $f^n([u, v]) = I_n$ (so $[u, v] \xrightarrow{f^n} I_n$). -/
theorem exists_Icc_subset_itinerary_and_coversInterval_iterate {f : ℝ → ℝ}
    (hf : Continuous f) {a b : ℕ → ℝ} {n : ℕ}
    (hab : ∀ k ≤ n, a k ≤ b k)
    (hchain : IsCoveringChain f (fun k ↦ Icc (a k) (b k)) n) :
    ∃ u v : ℝ, a 0 ≤ u ∧ u ≤ v ∧ v ≤ b 0 ∧
      (∀ x ∈ Icc u v, FollowsItineraryUpTo f (fun k ↦ Icc (a k) (b k)) n x) ∧
      f^[n] '' Icc u v = Icc (a n) (b n) ∧
      CoversInterval (f^[n]) (Icc u v) (Icc (a n) (b n)) := by
  induction n with
  | zero =>
    refine ⟨a 0, b 0, le_rfl, hab 0 le_rfl, le_rfl, ?_, by simp, by simp⟩
    intro x hx k hk
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    simpa using hx
  | succ n ih =>
    obtain ⟨u₁, v₁, hau₁, hu₁v₁, hv₁b, hitin₁, himg₁, _⟩ :=
      ih (fun k hk ↦ hab k (Nat.le_succ_of_le hk))
        (fun k hk ↦ hchain k (Nat.lt_succ_of_lt hk))
    have hcov_step : CoversInterval f (Icc (a n) (b n)) (Icc (a (n + 1)) (b (n + 1))) :=
      hchain n (Nat.lt_succ_self n)
    obtain ⟨c', d', hac', hc'd', hd'b, himg_step, _⟩ :=
      exists_Icc_subset_and_image_eq_of_coversInterval (hab (n + 1) le_rfl) hf hcov_step
    have hcov_iter : CoversInterval (f^[n]) (Icc u₁ v₁) (Icc c' d') := by
      rw [CoversInterval, himg₁]
      exact Icc_subset_Icc hac' hd'b
    obtain ⟨u, v, hu₁u, huv, hvv₁, himg_fn, _⟩ :=
      exists_Icc_subset_and_image_eq_of_coversInterval hc'd' (hf.iterate n) hcov_iter
    have huv_sub : Icc u v ⊆ Icc u₁ v₁ := Icc_subset_Icc hu₁u hvv₁
    have himg_succ : f^[n + 1] '' Icc u v = Icc (a (n + 1)) (b (n + 1)) := by
      rw [iterate_succ', image_comp, himg_fn, himg_step]
    refine ⟨u, v, hau₁.trans hu₁u, huv, hvv₁.trans hv₁b, ?_, himg_succ, himg_succ.symm.subset⟩
    intro x hx k hk
    rcases Nat.of_le_succ hk with hle | rfl
    · exact hitin₁ x (huv_sub hx) k hle
    · change f^[n + 1] x ∈ Icc (a (n + 1)) (b (n + 1))
      rw [← himg_succ]
      exact mem_image_of_mem (f^[n + 1]) hx

/-- **Target point realization along a finite covering chain**: for every $y \in I_n$, there exists
$x \in I_0$ that follows the $n$-step itinerary $(I_k)_{k \le n}$ and satisfies $f^n(x) = y$. -/
theorem exists_mem_itinerary_and_iterate_eq_of_isCoveringChain {f : ℝ → ℝ}
    (hf : Continuous f) {a b : ℕ → ℝ} {n : ℕ}
    (hab : ∀ k ≤ n, a k ≤ b k)
    (hchain : IsCoveringChain f (fun k ↦ Icc (a k) (b k)) n)
    {y : ℝ} (hy : y ∈ Icc (a n) (b n)) :
    ∃ x ∈ Icc (a 0) (b 0),
      FollowsItineraryUpTo f (fun k ↦ Icc (a k) (b k)) n x ∧ (f^[n]) x = y := by
  obtain ⟨u, v, hau, _, hvb, hitin, _, hcov⟩ :=
    exists_Icc_subset_itinerary_and_coversInterval_iterate hf hab hchain
  obtain ⟨x, hx, hfx⟩ := hcov hy
  exact ⟨x, Icc_subset_Icc hau hvb hx, hitin x hx, hfx⟩

/-- **Periodic itinerary realization for closed covering chains**: if $I_0 \subseteq I_n$ along an
$n$-step covering chain of non-empty compact intervals $I_k = [a_k, b_k] \subseteq \mathbb{R}$, then
there exists an $n$-periodic point $x \in I_0$ ($f^n(x) = x$) following $(I_k)_{k \le n}$. -/
theorem exists_isPeriodicPt_and_itinerary_of_isCoveringChain {f : ℝ → ℝ}
    (hf : Continuous f) {a b : ℕ → ℝ} {n : ℕ}
    (hab : ∀ k ≤ n, a k ≤ b k)
    (hchain : IsCoveringChain f (fun k ↦ Icc (a k) (b k)) n)
    (hloop : Icc (a 0) (b 0) ⊆ Icc (a n) (b n)) :
    ∃ x ∈ Icc (a 0) (b 0),
      IsPeriodicPt f n x ∧ FollowsItineraryUpTo f (fun k ↦ Icc (a k) (b k)) n x := by
  obtain ⟨u, v, hau, huv, hvb, hitin, _, hcov⟩ :=
    exists_Icc_subset_itinerary_and_coversInterval_iterate hf hab hchain
  have huv_sub : Icc u v ⊆ Icc (a 0) (b 0) := Icc_subset_Icc hau hvb
  have hself : IsSelfCovering (f^[n]) (Icc u v) :=
    (huv_sub.trans hloop).trans hcov
  obtain ⟨x, hx, hper⟩ :=
    exists_mem_Icc_isFixedPt_of_isSelfCovering huv (hf.iterate n).continuousOn hself
  exact ⟨x, huv_sub hx, hper, hitin x hx⟩

/-- **Periodic itinerary realization for periodic covering loops**: if $(I_k)_{k \in \mathbb{N}}$
is a periodic $f$-covering loop of period $n$ of non-empty compact real intervals, then there
exists an $n$-periodic point $x \in I_0$ following $(I_k)_{k \le n}$. -/
theorem exists_isPeriodicPt_and_itinerary_of_isPeriodicCoveringLoop {f : ℝ → ℝ}
    (hf : Continuous f) {a b : ℕ → ℝ} {n : ℕ}
    (hab : ∀ k ≤ n, a k ≤ b k)
    (hloop : IsPeriodicCoveringLoop f (fun k ↦ Icc (a k) (b k)) n) :
    ∃ x ∈ Icc (a 0) (b 0),
      IsPeriodicPt f n x ∧ FollowsItineraryUpTo f (fun k ↦ Icc (a k) (b k)) n x :=
  exists_isPeriodicPt_and_itinerary_of_isCoveringChain hf hab hloop.1 hloop.2.symm.subset

/-- Non-vacuity witness: on $\mathbb{R}$, the affine expansion $x \mapsto 2 x - 1$ self-covers
$[0, 2]$ while the contraction $x \mapsto x / 2$ does not self-cover $[0, 2]$. -/
theorem exists_coversInterval_and_not_coversInterval_real :
    (∃ f : ℝ → ℝ, IsSelfCovering f (Icc 0 2)) ∧
      (∃ g : ℝ → ℝ, ¬ IsSelfCovering g (Icc 0 2)) := by
  refine ⟨⟨fun x ↦ 2 * x - 1, ?_⟩, ⟨fun x ↦ x / 2, ?_⟩⟩
  · refine coversInterval_Icc_of_le_of_le (by norm_num) ?_ (by norm_num) (by norm_num)
    fun_prop
  · intro h
    obtain ⟨x, hx, hgx⟩ := h (right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 2))
    linarith [hx.2]

/-- Negative witness on $\mathbb{R}$: under the identity map, alternating the disjoint intervals
$[0, 1]$ and $[2, 3]$ does not form a $1$-step covering chain. -/
theorem not_isCoveringChain_id_disjoint :
    ¬ IsCoveringChain (id : ℝ → ℝ)
        (fun k ↦ if k % 2 = 0 then Icc (0 : ℝ) 1 else Icc 2 3) 1 := by
  intro h
  have hcov := h 0 (Nat.zero_lt_one)
  simp only [Nat.zero_mod, ↓reduceIte, zero_add, Nat.one_mod, one_ne_zero] at hcov
  obtain ⟨x, hx, hfx⟩ := coversInterval_iff.mp hcov 2 (by norm_num)
  dsimp only [id_eq] at hfx
  linarith [hx.2]

/-- Negative witness on $\mathbb{R}$: under the identity map, alternating the disjoint intervals
$[0, 1]$ and $[2, 3]$ does not form an infinite covering chain. -/
theorem not_isInfiniteCoveringChain_id_disjoint :
    ¬ IsInfiniteCoveringChain (id : ℝ → ℝ)
        (fun k ↦ if k % 2 = 0 then Icc (0 : ℝ) 1 else Icc 2 3) :=
  fun h ↦ not_isCoveringChain_id_disjoint (h.isCoveringChain 1)

/-- Negative witness on $\mathbb{R}$: under the identity map, alternating the disjoint intervals
$[0, 1]$ and $[2, 3]$ does not form a $2$-periodic covering loop, even though $I_2 = I_0$. -/
theorem not_isPeriodicCoveringLoop_id_disjoint :
    ¬ IsPeriodicCoveringLoop (id : ℝ → ℝ)
        (fun k ↦ if k % 2 = 0 then Icc (0 : ℝ) 1 else Icc 2 3) 2 :=
  fun h ↦ not_isCoveringChain_id_disjoint fun k hk ↦ h.1 k (hk.trans Nat.one_lt_two)

/-- Non-tautology witnesses on a nontrivial carrier ($\mathbb{R}$) for `Dynamics.IsCoveringChain`,
`Dynamics.IsInfiniteCoveringChain`, and `Dynamics.IsPeriodicCoveringLoop`. -/
theorem exists_not_isCoveringChain_and_loop :
    (∃ (α : Type) (_ : Nontrivial α) (f : α → α) (I : ℕ → Set α) (n : ℕ),
        ¬ IsCoveringChain f I n) ∧
      (∃ (α : Type) (_ : Nontrivial α) (f : α → α) (I : ℕ → Set α),
        ¬ IsInfiniteCoveringChain f I) ∧
      (∃ (α : Type) (_ : Nontrivial α) (f : α → α) (I : ℕ → Set α) (n : ℕ),
        I n = I 0 ∧ ¬ IsPeriodicCoveringLoop f I n) :=
  ⟨⟨ℝ, inferInstance, id, fun k ↦ if k % 2 = 0 then Icc 0 1 else Icc 2 3, 1,
      not_isCoveringChain_id_disjoint⟩,
    ⟨ℝ, inferInstance, id, fun k ↦ if k % 2 = 0 then Icc 0 1 else Icc 2 3,
      not_isInfiniteCoveringChain_id_disjoint⟩,
    ⟨ℝ, inferInstance, id, fun k ↦ if k % 2 = 0 then Icc 0 1 else Icc 2 3, 2, rfl,
      not_isPeriodicCoveringLoop_id_disjoint⟩⟩

end RealPullbackAndChains

end Dynamics
