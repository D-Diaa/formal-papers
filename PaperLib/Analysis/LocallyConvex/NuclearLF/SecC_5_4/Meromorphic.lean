module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_4.Holomorphic
public import Mathlib.Analysis.Meromorphic.Basic
public import TauCeti.Analysis.Contour.Cycle.Basic
public import TauCeti.Analysis.Contour.Residue.Basic

import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_4.VectorIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Vector-Valued Meromorphic Functions and Residues in Locally Convex Spaces

This module develops relatively closed discrete subsets of $\mathbb{C}$, vector-valued meromorphic
functions $f : \mathbb{C} \to E$ taking values in a complex topological vector space $E$, the
vector-valued residue operator in Hausdorff quasi-complete locally convex spaces, and the
$\mathbb{C}$-linear spaces of holomorphic and meromorphic functions.

## Main declarations

- `LocallyConvex.IsClosedDiscreteIn`: relatively closed discrete subsets $D \subseteq \Omega$,
  together with finite intersection with compact subsets of $\Omega$, isolated disk neighborhoods,
  openness of $\Omega \setminus D$, and density of $\Omega \setminus D$ in $\Omega$.
- `LocallyConvex.VectorMeromorphicAt`, `LocallyConvex.VectorMeromorphicOn`, and
  `LocallyConvex.vectorSingularSet`: vector-valued meromorphicity and singular sets, algebraic
  closure properties, discrete singularity sets, weak-scalar compatibility with `MeromorphicAt`,
  and exact agreement with Mathlib's `MeromorphicAt` / `MeromorphicOn` in complex Banach spaces.
- `LocallyConvex.vectorResidue` and `LocallyConvex.apply_vectorResidue`: the constructive
  vector-valued residue operator, its weak characterization via `TauCeti.Contour.residue`,
  linearity, congruence on punctured neighborhoods, Laurent monomial evaluations, and agreement
  with `TauCeti.Contour.residue` in complex Banach spaces.
- `LocallyConvex.holomorphicSubmodule`, `LocallyConvex.meromorphicSubmodule`, and
  `LocallyConvex.meromorphicOffTraceSubmodule`: $\mathbb{C}$-linear subspaces of `ℂ → E`.

## Source correspondence

- Helper module for vector-valued meromorphic functions and residues in Hausdorff quasi-complete
  locally convex spaces.
-/

public section

open Filter Metric Set Topology

namespace LocallyConvex

/-! ### Relatively closed discrete subsets of $\mathbb{C}$ -/

section ClosedDiscrete

/-- A subset $D \subseteq \mathbb{C}$ is relatively closed and discrete in $\Omega \subseteq
\mathbb{C}$ if $D \subseteq \Omega$ and no point of $\Omega$ is an accumulation point of $D$. -/
def IsClosedDiscreteIn (D Ω : Set ℂ) : Prop :=
  D ⊆ Ω ∧ ∀ z ∈ Ω, ∀ᶠ w in 𝓝[≠] z, w ∉ D

/-- Characterization of `IsClosedDiscreteIn`. -/
theorem isClosedDiscreteIn_iff {D Ω : Set ℂ} :
    IsClosedDiscreteIn D Ω ↔ D ⊆ Ω ∧ ∀ z ∈ Ω, ∀ᶠ w in 𝓝[≠] z, w ∉ D :=
  Iff.rfl

/-- The empty set is relatively closed and discrete in every subset of $\mathbb{C}$. -/
@[simp]
theorem isClosedDiscreteIn_empty (Ω : Set ℂ) : IsClosedDiscreteIn ∅ Ω :=
  ⟨empty_subset Ω, fun _ _ ↦ Eventually.of_forall fun _ h ↦ h⟩

/-- A relatively closed discrete subset of $\Omega$ is contained in $\Omega$. -/
theorem IsClosedDiscreteIn.subset_domain {D Ω : Set ℂ} (h : IsClosedDiscreteIn D Ω) : D ⊆ Ω :=
  h.1

/-- Monotonicity of `IsClosedDiscreteIn` in the discrete set. -/
theorem IsClosedDiscreteIn.mono_left {D₁ D₂ Ω : Set ℂ} (h : IsClosedDiscreteIn D₂ Ω)
    (hsub : D₁ ⊆ D₂) : IsClosedDiscreteIn D₁ Ω :=
  ⟨hsub.trans h.1, fun z hz ↦ (h.2 z hz).mono fun _ hw hD₁ ↦ hw (hsub hD₁)⟩

/-- Finite unions preserve relative closed discreteness. -/
theorem IsClosedDiscreteIn.union {D₁ D₂ Ω : Set ℂ} (h₁ : IsClosedDiscreteIn D₁ Ω)
    (h₂ : IsClosedDiscreteIn D₂ Ω) : IsClosedDiscreteIn (D₁ ∪ D₂) Ω := by
  refine ⟨union_subset h₁.1 h₂.1, fun z hz ↦ ?_⟩
  filter_upwards [h₁.2 z hz, h₂.2 z hz] with w hw₁ hw₂ hw
  exact hw.elim hw₁ hw₂

/-- Every finite subset of $\Omega$ is relatively closed and discrete in $\Omega$. -/
theorem IsClosedDiscreteIn.of_finite {D Ω : Set ℂ} (hD : D.Finite) (hsub : D ⊆ Ω) :
    IsClosedDiscreteIn D Ω := by
  refine ⟨hsub, fun z _ ↦ ?_⟩
  have hclosed : IsClosed (D \ {z}) := hD.sdiff.isClosed
  have hmem : (D \ {z})ᶜ ∈ 𝓝 z :=
    hclosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hmem] with w hw hne hD_mem
  exact hw ⟨hD_mem, hne⟩

/-- Removing a relatively closed discrete subset from an open set $\Omega$ leaves an open set. -/
theorem IsClosedDiscreteIn.isOpen_diff {D Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hD : IsClosedDiscreteIn D Ω) : IsOpen (Ω \ D) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hnotD : ∀ᶠ w in 𝓝 z, w ∉ D := by
    filter_upwards [eventually_nhdsWithin_iff.mp (hD.2 z hz.1)] with w hw
    by_cases heq : w = z
    · exact heq ▸ hz.2
    · exact hw heq
  filter_upwards [hΩ.mem_nhds hz.1, hnotD] with w hwΩ hwD
  exact ⟨hwΩ, hwD⟩

/-- A relatively closed discrete subset of $\Omega$ meets every compact subset of $\Omega$ in a
finite set. -/
theorem IsClosedDiscreteIn.finite_inter_isCompact {D Ω K : Set ℂ} (hD : IsClosedDiscreteIn D Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) : (D ∩ K).Finite := by
  let U : ℂ → Set ℂ := fun z ↦ {w | w ≠ z → w ∉ D}
  have hU : ∀ z ∈ K, U z ∈ 𝓝 z := fun z hz ↦
    eventually_nhdsWithin_iff.mp (hD.2 z (hKΩ hz))
  obtain ⟨t, -, hcover⟩ := hK.elim_nhds_subcover U hU
  refine t.finite_toSet.subset fun w hw ↦ ?_
  obtain ⟨z, hzt, hwz⟩ := mem_iUnion₂.mp (hcover hw.2)
  by_contra hwt
  have hne : w ≠ z := fun h ↦ hwt (h ▸ hzt)
  exact hwz hne hw.1

/-- On an open set $\Omega \subseteq \mathbb{C}$, relative closed discreteness is equivalent to
having finite intersection with every compact subset of $\Omega$. -/
theorem isClosedDiscreteIn_iff_forall_isCompact_finite {D Ω : Set ℂ} (hΩ : IsOpen Ω) :
    IsClosedDiscreteIn D Ω ↔ D ⊆ Ω ∧ ∀ K ⊆ Ω, IsCompact K → (D ∩ K).Finite := by
  refine ⟨fun hD ↦ ⟨hD.subset_domain, fun K hKΩ hK ↦ hD.finite_inter_isCompact hK hKΩ⟩, ?_⟩
  rintro ⟨hsub, hfin⟩
  refine ⟨hsub, fun z hz ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ z hz
  let K : Set ℂ := Metric.closedBall z (ε / 2)
  have hKΩ : K ⊆ Ω := (closedBall_subset_ball (half_lt_self hε)).trans hball
  have hDK_fin : (D ∩ K).Finite := hfin K hKΩ (isCompact_closedBall z (ε / 2))
  have hDK_cd : IsClosedDiscreteIn (D ∩ K) Ω :=
    IsClosedDiscreteIn.of_finite hDK_fin (inter_subset_left.trans hsub)
  have hK_nhds : K ∈ 𝓝[≠] z :=
    nhdsWithin_le_nhds (closedBall_mem_nhds z (half_pos hε))
  filter_upwards [hDK_cd.2 z hz, hK_nhds] with w hwDK hwK hwD
  exact hwDK ⟨hwD, hwK⟩

/-- Every point of an open set $\Omega$ has a positive-radius closed ball inside $\Omega$ whose
intersection with a relatively closed discrete set $D$ is contained in $\{z_0\}$. -/
theorem IsClosedDiscreteIn.exists_closedBall_inter_subset_singleton {D Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hD : IsClosedDiscreteIn D Ω) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall z₀ r ⊆ Ω ∧ Metric.closedBall z₀ r ∩ D ⊆ {z₀} := by
  have hmem : Ω ∩ {w | w ≠ z₀ → w ∉ D} ∈ 𝓝 z₀ :=
    inter_mem (hΩ.mem_nhds hz₀) (eventually_nhdsWithin_iff.mp (hD.2 z₀ hz₀))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨ε / 2, half_pos hε, ?_, ?_⟩
  · exact ((closedBall_subset_ball (half_lt_self hε)).trans hball).trans inter_subset_left
  · intro w hw
    have hw' := (closedBall_subset_ball (half_lt_self hε)).trans hball hw.1
    by_contra hne
    exact hw'.2 hne hw.2

/-- Every point of an open set $\Omega$ has a positive-radius open ball inside $\Omega$ whose
intersection with a relatively closed discrete set $D$ is contained in $\{z_0\}$. -/
theorem IsClosedDiscreteIn.exists_ball_inter_subset_singleton {D Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hD : IsClosedDiscreteIn D Ω) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball z₀ r ⊆ Ω ∧ Metric.ball z₀ r ∩ D ⊆ {z₀} := by
  obtain ⟨r, hr, hsub, hinter⟩ := hD.exists_closedBall_inter_subset_singleton hΩ hz₀
  exact ⟨r, hr, ball_subset_closedBall.trans hsub,
    (inter_subset_inter_left D ball_subset_closedBall).trans hinter⟩

/-- For any relatively closed discrete subset $D$ of an open set $\Omega \subseteq \mathbb{C}$,
the complement $\Omega \setminus D$ is dense in $\Omega$. -/
theorem IsClosedDiscreteIn.subset_closure_diff {D Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hD : IsClosedDiscreteIn D Ω) : Ω ⊆ closure (Ω \ D) := by
  intro z₀ hz₀
  obtain ⟨r, hr, hball, hinter⟩ := hD.exists_ball_inter_subset_singleton hΩ hz₀
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min ε r / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hε hr)
  have hδ_lt_ε : δ < ε := (half_lt_self (lt_min hε hr)).trans_le (min_le_left ε r)
  have hδ_lt_r : δ < r := (half_lt_self (lt_min hε hr)).trans_le (min_le_right ε r)
  let w : ℂ := z₀ + (δ : ℂ)
  have hdist : dist w z₀ = δ := by
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
  have hw_ball : w ∈ Metric.ball z₀ r := by
    rw [Metric.mem_ball, hdist]
    exact hδ_lt_r
  have hw_ne : w ≠ z₀ := by
    intro h
    have h0 : dist w z₀ = 0 := by rw [h, dist_self]
    linarith [hdist, h0]
  refine ⟨w, ⟨hball hw_ball, fun hwD ↦ hw_ne (hinter ⟨hw_ball, hwD⟩)⟩, ?_⟩
  rw [dist_comm, hdist]
  exact hδ_lt_ε

end ClosedDiscrete

/-! ### Vector-valued meromorphicity -/

section MeromorphicDefs

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- A function $f : \mathbb{C} \to E$ into a complex topological vector space is meromorphic at
$z_0 \in \mathbb{C}$ if there exists $n \in \mathbb{N}$ such that $(z - z_0)^n f(z)$ is
vector-valued holomorphic at $z_0$. -/
def VectorMeromorphicAt (f : ℂ → E) (z₀ : ℂ) : Prop :=
  ∃ n : ℕ, VectorHolomorphicAt (fun z ↦ (z - z₀) ^ n • f z) z₀

/-- A function $f : \mathbb{C} \to E$ is vector-valued meromorphic on $\Omega \subseteq \mathbb{C}$
if it is vector-valued meromorphic at every point $z \in \Omega$. -/
def VectorMeromorphicOn (f : ℂ → E) (Ω : Set ℂ) : Prop :=
  ∀ z ∈ Ω, VectorMeromorphicAt f z

/-- The singular set of $f : \mathbb{C} \to E$ inside $\Omega \subseteq \mathbb{C}$ consists of
all points $z \in \Omega$ where $f$ fails to be vector-valued holomorphic. -/
def vectorSingularSet (f : ℂ → E) (Ω : Set ℂ) : Set ℂ :=
  {z ∈ Ω | ¬ VectorHolomorphicAt f z}

/-- Characterization of `VectorMeromorphicAt`. -/
theorem vectorMeromorphicAt_iff {f : ℂ → E} {z₀ : ℂ} :
    VectorMeromorphicAt f z₀ ↔ ∃ n : ℕ, VectorHolomorphicAt (fun z ↦ (z - z₀) ^ n • f z) z₀ :=
  Iff.rfl

/-- Characterization of `VectorMeromorphicOn`. -/
theorem vectorMeromorphicOn_iff {f : ℂ → E} {Ω : Set ℂ} :
    VectorMeromorphicOn f Ω ↔ ∀ z ∈ Ω, VectorMeromorphicAt f z :=
  Iff.rfl

/-- Membership characterization for `vectorSingularSet`. -/
@[simp]
theorem mem_vectorSingularSet_iff {f : ℂ → E} {Ω : Set ℂ} {z : ℂ} :
    z ∈ vectorSingularSet f Ω ↔ z ∈ Ω ∧ ¬ VectorHolomorphicAt f z :=
  Iff.rfl

/-- Every function holomorphic at $z_0$ is meromorphic at $z_0$. -/
theorem VectorHolomorphicAt.vectorMeromorphicAt {f : ℂ → E} {z₀ : ℂ}
    (hf : VectorHolomorphicAt f z₀) : VectorMeromorphicAt f z₀ :=
  ⟨0, by simpa only [pow_zero, one_smul] using hf⟩

/-- Every function holomorphic on an open set $\Omega$ is meromorphic on $\Omega$. -/
theorem VectorHolomorphicOn.vectorMeromorphicOn {f : ℂ → E} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hf : VectorHolomorphicOn f Ω) : VectorMeromorphicOn f Ω := fun z hz ↦
  ((vectorHolomorphicOn_iff_forall_vectorHolomorphicAt hΩ).mp hf z hz).vectorMeromorphicAt

/-- Every function is holomorphic on the complement of its singular set inside $\Omega$. -/
theorem vectorHolomorphicOn_diff_vectorSingularSet (f : ℂ → E) (Ω : Set ℂ) :
    VectorHolomorphicOn f (Ω \ vectorSingularSet f Ω) := fun z hz ↦ by
  by_contra hnd
  have hnh : ¬ VectorHolomorphicAt f z := fun h ↦ hnd h.complexDifferentiableAt
  exact hz.2 ⟨hz.1, hnh⟩

/-- Postcomposing a function holomorphic at $z_0$ with a continuous linear functional yields a
scalar function analytic at $z_0$. -/
theorem VectorHolomorphicAt.analyticAt_comp_strongDual {f : ℂ → E} {z₀ : ℂ}
    (hf : VectorHolomorphicAt f z₀) (φ : StrongDual ℂ E) :
    AnalyticAt ℂ (fun z ↦ φ (f z)) z₀ := by
  obtain ⟨U, hUopen, hz₀U, hU⟩ := hf.exists_isOpen_vectorHolomorphicOn
  exact (hU.isWeaklyHolomorphicOn φ).analyticAt (hUopen.mem_nhds hz₀U)

/-- Postcomposing a function meromorphic at $z_0$ with a continuous linear functional yields a
scalar meromorphic function at $z_0$. -/
theorem VectorMeromorphicAt.comp_strongDual {f : ℂ → E} {z₀ : ℂ}
    (hf : VectorMeromorphicAt f z₀) (φ : StrongDual ℂ E) :
    MeromorphicAt (fun z ↦ φ (f z)) z₀ := by
  obtain ⟨n, hn⟩ := hf
  refine ⟨n, ?_⟩
  have han : AnalyticAt ℂ (fun z ↦ φ ((z - z₀) ^ n • f z)) z₀ :=
    hn.analyticAt_comp_strongDual φ
  simpa only [map_smul] using han

/-- Postcomposing a function meromorphic on $\Omega$ with a continuous linear functional yields a
scalar meromorphic function on $\Omega$. -/
theorem VectorMeromorphicOn.comp_strongDual {f : ℂ → E} {Ω : Set ℂ}
    (hf : VectorMeromorphicOn f Ω) (φ : StrongDual ℂ E) :
    MeromorphicOn (fun z ↦ φ (f z)) Ω := fun z hz ↦
  (hf z hz).comp_strongDual φ

/-- Every constant function is meromorphic at every point. -/
theorem VectorMeromorphicAt.const (c : E) (z₀ : ℂ) : VectorMeromorphicAt (fun _ ↦ c) z₀ :=
  (VectorHolomorphicAt.const c z₀).vectorMeromorphicAt

/-- The zero function is meromorphic at every point. -/
@[simp]
theorem VectorMeromorphicAt.zero (z₀ : ℂ) : VectorMeromorphicAt (fun _ : ℂ ↦ (0 : E)) z₀ :=
  VectorMeromorphicAt.const 0 z₀

/-- Negation preserves `VectorMeromorphicAt`. -/
theorem VectorMeromorphicAt.neg [ContinuousNeg E] {f : ℂ → E} {z₀ : ℂ}
    (hf : VectorMeromorphicAt f z₀) : VectorMeromorphicAt (fun z ↦ -f z) z₀ := by
  obtain ⟨n, hn⟩ := hf
  exact ⟨n, by simpa only [smul_neg] using hn.neg⟩

/-- Constant scalar multiplication preserves `VectorMeromorphicAt`. -/
theorem VectorMeromorphicAt.const_smul [ContinuousConstSMul ℂ E] {f : ℂ → E} {z₀ : ℂ}
    (hf : VectorMeromorphicAt f z₀) (c : ℂ) : VectorMeromorphicAt (fun z ↦ c • f z) z₀ := by
  obtain ⟨n, hn⟩ := hf
  exact ⟨n, by simpa only [smul_comm _ c] using hn.const_smul c⟩

/-- Monotonicity of `VectorMeromorphicOn` under subset inclusion. -/
theorem VectorMeromorphicOn.mono {f : ℂ → E} {Ω Ω' : Set ℂ}
    (hf : VectorMeromorphicOn f Ω) (hsub : Ω' ⊆ Ω) : VectorMeromorphicOn f Ω' :=
  fun z hz ↦ hf z (hsub hz)

/-- Every constant function is meromorphic on every set. -/
theorem VectorMeromorphicOn.const (c : E) (Ω : Set ℂ) : VectorMeromorphicOn (fun _ ↦ c) Ω :=
  fun z _ ↦ VectorMeromorphicAt.const c z

/-- The zero function is meromorphic on every set. -/
@[simp]
theorem VectorMeromorphicOn.zero (Ω : Set ℂ) : VectorMeromorphicOn (fun _ : ℂ ↦ (0 : E)) Ω :=
  VectorMeromorphicOn.const 0 Ω

/-- Negation preserves `VectorMeromorphicOn`. -/
theorem VectorMeromorphicOn.neg [ContinuousNeg E] {f : ℂ → E} {Ω : Set ℂ}
    (hf : VectorMeromorphicOn f Ω) : VectorMeromorphicOn (fun z ↦ -f z) Ω :=
  fun z hz ↦ (hf z hz).neg

/-- Constant scalar multiplication preserves `VectorMeromorphicOn`. -/
theorem VectorMeromorphicOn.const_smul [ContinuousConstSMul ℂ E] {f : ℂ → E} {Ω : Set ℂ}
    (hf : VectorMeromorphicOn f Ω) (c : ℂ) : VectorMeromorphicOn (fun z ↦ c • f z) Ω :=
  fun z hz ↦ (hf z hz).const_smul c

end MeromorphicDefs

section MeromorphicTVS

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]

/-- Vector-valued meromorphicity at $z_0$ is equivalent to the existence of $n \in \mathbb{N}$ and
a holomorphic function $g$ at $z_0$ agreeing with $(z - z_0)^n f(z)$ on a punctured neighborhood
of $z_0$. -/
theorem vectorMeromorphicAt_iff_exists_eventuallyEq_pow_smul {f : ℂ → E} {z₀ : ℂ} :
    VectorMeromorphicAt f z₀ ↔
      ∃ n : ℕ, ∃ g : ℂ → E,
        VectorHolomorphicAt g z₀ ∧ (fun z ↦ (z - z₀) ^ n • f z) =ᶠ[𝓝[≠] z₀] g := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, fun z ↦ (z - z₀) ^ n • f z, hn, EventuallyEq.rfl⟩
  · rintro ⟨n, g, hg, hfg⟩
    refine ⟨n + 1, ?_⟩
    have hmul : VectorHolomorphicAt (fun z ↦ (z - z₀) • g z) z₀ :=
      hg.smul_of_analyticAt (analyticAt_id.sub analyticAt_const)
    refine hmul.congr_of_eventuallyEq ?_
    filter_upwards [eventually_nhdsWithin_iff.mp hfg] with z hz
    by_cases hzeq : z = z₀
    · subst hzeq
      simp only [sub_self, zero_smul, zero_pow (Nat.succ_ne_zero n)]
    · rw [← hz hzeq, smul_smul, ← pow_succ']

/-- `VectorMeromorphicAt` depends only on the germ of $f$ on a punctured neighborhood of $z_0$. -/
theorem VectorMeromorphicAt.congr_of_eventuallyEq_nhdsNE {f g : ℂ → E} {z₀ : ℂ}
    (hf : VectorMeromorphicAt f z₀) (h : f =ᶠ[𝓝[≠] z₀] g) : VectorMeromorphicAt g z₀ := by
  rw [vectorMeromorphicAt_iff_exists_eventuallyEq_pow_smul] at hf ⊢
  obtain ⟨n, h₀, hh₀, hfh₀⟩ := hf
  refine ⟨n, h₀, hh₀, ?_⟩
  filter_upwards [h, hfh₀] with z hz hfz
  rw [← hz, hfz]

/-- Congruence equivalence for `VectorMeromorphicAt` on a punctured neighborhood. -/
theorem vectorMeromorphicAt_congr_nhdsNE {f g : ℂ → E} {z₀ : ℂ} (h : f =ᶠ[𝓝[≠] z₀] g) :
    VectorMeromorphicAt f z₀ ↔ VectorMeromorphicAt g z₀ :=
  ⟨fun hf ↦ hf.congr_of_eventuallyEq_nhdsNE h, fun hg ↦ hg.congr_of_eventuallyEq_nhdsNE h.symm⟩

/-- Sum of functions meromorphic at $z_0$ is meromorphic at $z_0$. -/
theorem VectorMeromorphicAt.add {f g : ℂ → E} {z₀ : ℂ}
    (hf : VectorMeromorphicAt f z₀) (hg : VectorMeromorphicAt g z₀) :
    VectorMeromorphicAt (fun z ↦ f z + g z) z₀ := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  refine ⟨max m n, ?_⟩
  have h1 : VectorHolomorphicAt (fun z ↦ (z - z₀) ^ (max m n - m) • ((z - z₀) ^ m • f z)) z₀ :=
    hm.smul_of_analyticAt ((analyticAt_id.sub analyticAt_const).pow _)
  have h2 : VectorHolomorphicAt (fun z ↦ (z - z₀) ^ (max m n - n) • ((z - z₀) ^ n • g z)) z₀ :=
    hn.smul_of_analyticAt ((analyticAt_id.sub analyticAt_const).pow _)
  have heq : (fun z ↦ (z - z₀) ^ max m n • (f z + g z)) =
      fun z ↦ (z - z₀) ^ (max m n - m) • ((z - z₀) ^ m • f z) +
        (z - z₀) ^ (max m n - n) • ((z - z₀) ^ n • g z) := by
    funext z
    rw [smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add,
      Nat.sub_add_cancel (le_max_left m n), Nat.sub_add_cancel (le_max_right m n)]
  rw [heq]
  exact h1.add h2

/-- Difference of functions meromorphic at $z_0$ is meromorphic at $z_0$. -/
theorem VectorMeromorphicAt.sub {f g : ℂ → E} {z₀ : ℂ}
    (hf : VectorMeromorphicAt f z₀) (hg : VectorMeromorphicAt g z₀) :
    VectorMeromorphicAt (fun z ↦ f z - g z) z₀ := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Multiplying a function meromorphic at $z_0$ by a scalar function analytic at $z_0$ yields a
function meromorphic at $z_0$. -/
theorem VectorMeromorphicAt.smul_of_analyticAt {c : ℂ → ℂ} {f : ℂ → E} {z₀ : ℂ}
    (hc : AnalyticAt ℂ c z₀) (hf : VectorMeromorphicAt f z₀) :
    VectorMeromorphicAt (fun z ↦ c z • f z) z₀ := by
  obtain ⟨n, hn⟩ := hf
  exact ⟨n, by simpa only [smul_comm ((_ - z₀) ^ n) (c _)] using hn.smul_of_analyticAt hc⟩

/-- Dividing a function meromorphic at $z_0$ by $(z - z_0)^k$ preserves meromorphicity at $z_0$. -/
theorem VectorMeromorphicAt.inv_sub_pow_smul {f : ℂ → E} {z₀ : ℂ}
    (hf : VectorMeromorphicAt f z₀) (k : ℕ) :
    VectorMeromorphicAt (fun z ↦ ((z - z₀) ^ k)⁻¹ • f z) z₀ := by
  rw [vectorMeromorphicAt_iff_exists_eventuallyEq_pow_smul] at hf ⊢
  obtain ⟨n, g, hg, hfg⟩ := hf
  refine ⟨n + k, g, hg, ?_⟩
  filter_upwards [hfg, self_mem_nhdsWithin] with z hfz hz
  have hne : (z - z₀) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hz)
  rw [pow_add, mul_smul, smul_inv_smul₀ hne, hfz]

/-- A Laurent monomial $((z - z_0)^k)^{-1} v$ is meromorphic at every point $w \in \mathbb{C}$. -/
theorem vectorMeromorphicAt_inv_sub_pow_smul_const (v : E) (z₀ w : ℂ) (k : ℕ) :
    VectorMeromorphicAt (fun z ↦ ((z - z₀) ^ k)⁻¹ • v) w := by
  by_cases hw : w = z₀
  · subst hw
    exact (VectorMeromorphicAt.const v w).inv_sub_pow_smul k
  · have hne : (w - z₀) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hw)
    have han : AnalyticAt ℂ (fun z ↦ ((z - z₀) ^ k)⁻¹) w :=
      ((analyticAt_id.sub analyticAt_const).pow k).inv hne
    exact ((VectorHolomorphicAt.const v w).smul_of_analyticAt han).vectorMeromorphicAt

/-- A simple pole $(z - z_0)^{-1} v$ is meromorphic at every point $w \in \mathbb{C}$. -/
theorem vectorMeromorphicAt_inv_sub_smul_const (v : E) (z₀ w : ℂ) :
    VectorMeromorphicAt (fun z ↦ (z - z₀)⁻¹ • v) w := by
  simpa only [pow_one] using vectorMeromorphicAt_inv_sub_pow_smul_const v z₀ w 1

/-- Sum of functions meromorphic on $\Omega$ is meromorphic on $\Omega$. -/
theorem VectorMeromorphicOn.add {f g : ℂ → E} {Ω : Set ℂ}
    (hf : VectorMeromorphicOn f Ω) (hg : VectorMeromorphicOn g Ω) :
    VectorMeromorphicOn (fun z ↦ f z + g z) Ω :=
  fun z hz ↦ (hf z hz).add (hg z hz)

/-- Difference of functions meromorphic on $\Omega$ is meromorphic on $\Omega$. -/
theorem VectorMeromorphicOn.sub {f g : ℂ → E} {Ω : Set ℂ}
    (hf : VectorMeromorphicOn f Ω) (hg : VectorMeromorphicOn g Ω) :
    VectorMeromorphicOn (fun z ↦ f z - g z) Ω :=
  fun z hz ↦ (hf z hz).sub (hg z hz)

/-- A function meromorphic at $z_0$ is holomorphic on a punctured neighborhood of $z_0$. -/
theorem VectorMeromorphicAt.eventually_vectorHolomorphicAt_nhdsNE {f : ℂ → E} {z₀ : ℂ}
    (hf : VectorMeromorphicAt f z₀) : ∀ᶠ z in 𝓝[≠] z₀, VectorHolomorphicAt f z := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨U, hUopen, hz₀U, hU⟩ := hn.exists_isOpen_vectorHolomorphicOn
  have hVopen : IsOpen (U \ {z₀}) := hUopen.sdiff isClosed_singleton
  have hV_mem : U \ {z₀} ∈ 𝓝[≠] z₀ :=
    inter_mem (nhdsWithin_le_nhds (hUopen.mem_nhds hz₀U)) self_mem_nhdsWithin
  have hinv_diff : DifferentiableOn ℂ (fun w ↦ ((w - z₀) ^ n)⁻¹) (U \ {z₀}) := fun w hw ↦
    (((differentiableAt_id.sub (differentiableAt_const z₀)).pow n).inv
      (pow_ne_zero n (sub_ne_zero.mpr hw.2))).differentiableWithinAt
  have hprod : VectorHolomorphicOn (fun w ↦ ((w - z₀) ^ n)⁻¹ • ((w - z₀) ^ n • f w)) (U \ {z₀}) :=
    (hU.mono sdiff_subset).smul hVopen hinv_diff
  have hfV : VectorHolomorphicOn f (U \ {z₀}) := by
    refine hprod.congr hVopen fun w hw ↦ ?_
    have hne : (w - z₀) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.mpr hw.2)
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
  filter_upwards [hV_mem] with z hz
  exact ⟨U \ {z₀}, hVopen.mem_nhds hz, hfV⟩

/-- The singular set of a function meromorphic on $\Omega$ is relatively closed and discrete in
$\Omega$. -/
theorem VectorMeromorphicOn.isClosedDiscreteIn_vectorSingularSet {f : ℂ → E} {Ω : Set ℂ}
    (hf : VectorMeromorphicOn f Ω) : IsClosedDiscreteIn (vectorSingularSet f Ω) Ω := by
  refine ⟨fun _ hz ↦ hz.1, fun z hz ↦ ?_⟩
  filter_upwards [(hf z hz).eventually_vectorHolomorphicAt_nhdsNE] with w hw hsing
  exact hsing.2 hw

/-- Removing the singular set of a function meromorphic on an open set $\Omega$ leaves an open
set. -/
theorem VectorMeromorphicOn.isOpen_diff_vectorSingularSet {f : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : VectorMeromorphicOn f Ω) :
    IsOpen (Ω \ vectorSingularSet f Ω) :=
  hf.isClosedDiscreteIn_vectorSingularSet.isOpen_diff hΩ

/-- A function meromorphic on $\Omega$ is holomorphic on $\Omega \setminus \mathrm{sing}(f, \Omega)$
(dot-notation companion to `vectorHolomorphicOn_diff_vectorSingularSet`). -/
theorem VectorMeromorphicOn.vectorHolomorphicOn_diff_vectorSingularSet {f : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : VectorMeromorphicOn f Ω) :
    VectorHolomorphicOn f (Ω \ vectorSingularSet f Ω) := by
  have hopen := hf.isOpen_diff_vectorSingularSet hΩ
  exact (vectorHolomorphicOn_iff_forall_vectorHolomorphicAt hopen).mpr fun z hz ↦ by
    by_contra hnh
    exact hz.2 ⟨hz.1, hnh⟩

end MeromorphicTVS

section MeromorphicBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- In a complex Banach space, `VectorMeromorphicAt` coincides with Mathlib's `MeromorphicAt`. -/
theorem vectorMeromorphicAt_iff_meromorphicAt {f : ℂ → E} {z₀ : ℂ} :
    VectorMeromorphicAt f z₀ ↔ MeromorphicAt f z₀ :=
  exists_congr fun _ ↦ vectorHolomorphicAt_iff_analyticAt

/-- In a complex Banach space, `VectorMeromorphicOn` coincides with Mathlib's `MeromorphicOn`. -/
theorem vectorMeromorphicOn_iff_meromorphicOn {f : ℂ → E} {Ω : Set ℂ} :
    VectorMeromorphicOn f Ω ↔ MeromorphicOn f Ω :=
  forall₂_congr fun _ _ ↦ vectorMeromorphicAt_iff_meromorphicAt

end MeromorphicBanach

/-! ### The vector-valued residue operator -/

section VectorResidueDef

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- The vector-valued residue of $f : \mathbb{C} \to E$ at $z_0 \in \mathbb{C}$. When $f$ is
meromorphic at $z_0$ with chosen pole order bound $n \in \mathbb{N}$, it is the $n$-th Taylor
coefficient $(n!)^{-1} \partial^n((z - z_0)^{n + 1} f(z))\big|_{z = z_0}$, and `0` otherwise. -/
noncomputable def vectorResidue (f : ℂ → E) (z₀ : ℂ) : E := by
  classical
  exact if h : VectorMeromorphicAt f z₀ then
    ((h.choose.factorial : ℂ)⁻¹) •
      iteratedComplexDeriv h.choose (fun z ↦ (z - z₀) ^ (h.choose + 1) • f z) z₀
  else 0

/-- If $f$ is not meromorphic at $z_0$, its vector-valued residue is `0`. -/
@[simp]
theorem vectorResidue_of_not_vectorMeromorphicAt {f : ℂ → E} {z₀ : ℂ}
    (h : ¬ VectorMeromorphicAt f z₀) : vectorResidue f z₀ = 0 := by
  classical
  simp only [vectorResidue, dite_eq_right h]

/-- The vector-valued residue of the zero function is `0`. -/
@[simp]
theorem vectorResidue_zero [T2Space E] (z₀ : ℂ) :
    vectorResidue (fun _ : ℂ ↦ (0 : E)) z₀ = 0 := by
  classical
  have h0 : VectorMeromorphicAt (fun _ : ℂ ↦ (0 : E)) z₀ := VectorMeromorphicAt.zero z₀
  rw [vectorResidue, dite_eq_left h0]
  have hfun : (fun z ↦ (z - z₀) ^ (h0.choose + 1) • (0 : E)) = (0 : ℂ → E) := by
    funext z
    exact smul_zero _
  rw [hfun, iteratedComplexDeriv_zero_fun, Pi.zero_apply, smul_zero]

end VectorResidueDef

section VectorResidueQuasiComplete

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
  [LocallyConvexSpace ℝ E] [T2Space E]

/-- Weak characterization of `vectorResidue`: in a Hausdorff quasi-complete locally convex complex
topological vector space, applying any continuous linear functional $\varphi \in E'$ to
`vectorResidue f z₀` yields the scalar residue `TauCeti.Contour.residue (φ ∘ f) z₀` whenever $f$
is vector-valued meromorphic at $z_0$. -/
theorem apply_vectorResidue [QuasiCompleteSpace ℂ E] {f : ℂ → E} {z₀ : ℂ}
    (hf : VectorMeromorphicAt f z₀) (φ : StrongDual ℂ E) :
    φ (vectorResidue f z₀) = TauCeti.Contour.residue (fun z ↦ φ (f z)) z₀ := by
  classical
  set n : ℕ := hf.choose
  set g : ℂ → E := fun z ↦ (z - z₀) ^ (n + 1) • f z
  have hg : VectorHolomorphicAt g z₀ := by
    have hmul : VectorHolomorphicAt (fun z ↦ (z - z₀) • ((z - z₀) ^ n • f z)) z₀ :=
      hf.choose_spec.smul_of_analyticAt (analyticAt_id.sub analyticAt_const)
    refine hmul.congr_of_eventuallyEq (EventuallyEq.of_eq ?_)
    funext z
    rw [smul_smul, ← pow_succ']
  have hres_def : vectorResidue f z₀ = ((n.factorial : ℂ)⁻¹) • iteratedComplexDeriv n g z₀ := by
    simp only [vectorResidue, dite_eq_left hf, n, g]
  have hφg_an : AnalyticAt ℂ (fun z ↦ φ (g z)) z₀ := hg.analyticAt_comp_strongDual φ
  have hfg : (fun z ↦ φ (f z)) =ᶠ[𝓝[≠] z₀]
      fun z ↦ (z - z₀) ^ (-(n + 1 : ℕ) : ℤ) • φ (g z) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hne : (z - z₀) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (sub_ne_zero.mpr hz)
    simp only [g, map_smul, smul_eq_mul, zpow_neg, zpow_natCast]
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hidx : (-1 - (-(n + 1 : ℕ) : ℤ)).toNat = n := by omega
  rw [hres_def, map_smul, apply_iteratedComplexDeriv_of_vectorHolomorphicAt hg n φ,
    TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (by omega) hφg_an hfg, hidx]

/-- Independence of presentation for `vectorResidue`: if $(z - z_0)^{n + 1} f(z)$ agrees with a
holomorphic function $g$ on a punctured neighborhood of $z_0$, then `vectorResidue f z₀` equals
$(n!)^{-1} \partial^n g(z_0)$. -/
theorem vectorResidue_eq_of_eventuallyEq_pow_smul [QuasiCompleteSpace ℂ E] {f g : ℂ → E} {z₀ : ℂ}
    {n : ℕ} (hg : VectorHolomorphicAt g z₀)
    (hfg : (fun z ↦ (z - z₀) ^ (n + 1) • f z) =ᶠ[𝓝[≠] z₀] g) :
    vectorResidue f z₀ = ((n.factorial : ℂ)⁻¹) • iteratedComplexDeriv n g z₀ := by
  have hf : VectorMeromorphicAt f z₀ :=
    vectorMeromorphicAt_iff_exists_eventuallyEq_pow_smul.mpr ⟨n + 1, g, hg, hfg⟩
  refine eq_iff_forall_strongDual_eq.mpr fun φ ↦ ?_
  have hφg_an : AnalyticAt ℂ (fun z ↦ φ (g z)) z₀ := hg.analyticAt_comp_strongDual φ
  have hφfg : (fun z ↦ φ (f z)) =ᶠ[𝓝[≠] z₀]
      fun z ↦ (z - z₀) ^ (-(n + 1 : ℕ) : ℤ) • φ (g z) := by
    filter_upwards [hfg, self_mem_nhdsWithin] with z hfz hz
    have hne : (z - z₀) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (sub_ne_zero.mpr hz)
    rw [← hfz, map_smul, smul_eq_mul, smul_eq_mul, zpow_neg, zpow_natCast,
      ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hidx : (-1 - (-(n + 1 : ℕ) : ℤ)).toNat = n := by omega
  rw [apply_vectorResidue hf φ, map_smul,
    apply_iteratedComplexDeriv_of_vectorHolomorphicAt hg n φ,
    TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (by omega) hφg_an hφfg, hidx]

/-- The vector-valued residue vanishes at every point where $f$ is holomorphic. -/
@[simp]
theorem vectorResidue_eq_zero_of_vectorHolomorphicAt [QuasiCompleteSpace ℂ E] {f : ℂ → E} {z₀ : ℂ}
    (hf : VectorHolomorphicAt f z₀) : vectorResidue f z₀ = 0 :=
  eq_zero_iff_forall_strongDual_eq_zero.mpr fun φ ↦ by
    rw [apply_vectorResidue hf.vectorMeromorphicAt φ,
      TauCeti.Contour.residue_eq_zero_of_analyticAt (hf.analyticAt_comp_strongDual φ)]

/-- The vector-valued residue depends only on the germ of $f$ on a punctured neighborhood of
$z_0$. -/
theorem vectorResidue_congr_nhdsNE [QuasiCompleteSpace ℂ E] {f g : ℂ → E} {z₀ : ℂ}
    (h : f =ᶠ[𝓝[≠] z₀] g) : vectorResidue f z₀ = vectorResidue g z₀ := by
  by_cases hf : VectorMeromorphicAt f z₀
  · have hg : VectorMeromorphicAt g z₀ := hf.congr_of_eventuallyEq_nhdsNE h
    refine eq_iff_forall_strongDual_eq.mpr fun φ ↦ ?_
    rw [apply_vectorResidue hf φ, apply_vectorResidue hg φ]
    exact TauCeti.Contour.residue_congr_nhdsNE (h.mono fun _ hz ↦ congrArg φ hz)
  · have hg : ¬ VectorMeromorphicAt g z₀ := fun hg' ↦ hf (hg'.congr_of_eventuallyEq_nhdsNE h.symm)
    rw [vectorResidue_of_not_vectorMeromorphicAt hf, vectorResidue_of_not_vectorMeromorphicAt hg]

/-- Additivity of `vectorResidue` on functions meromorphic at $z_0$. -/
theorem vectorResidue_add [QuasiCompleteSpace ℂ E] {f g : ℂ → E} {z₀ : ℂ}
    (hf : VectorMeromorphicAt f z₀) (hg : VectorMeromorphicAt g z₀) :
    vectorResidue (fun z ↦ f z + g z) z₀ = vectorResidue f z₀ + vectorResidue g z₀ := by
  refine eq_iff_forall_strongDual_eq.mpr fun φ ↦ ?_
  rw [apply_vectorResidue (hf.add hg) φ, map_add, apply_vectorResidue hf φ,
    apply_vectorResidue hg φ]
  have hadd : (fun z ↦ φ (f z + g z)) = (fun z ↦ φ (f z)) + fun z ↦ φ (g z) := by
    funext z
    exact map_add φ (f z) (g z)
  rw [hadd]
  exact TauCeti.Contour.residue_add (hf.comp_strongDual φ) (hg.comp_strongDual φ)

/-- Negation commutes with `vectorResidue` for functions meromorphic at $z_0$. -/
theorem vectorResidue_neg [QuasiCompleteSpace ℂ E] {f : ℂ → E} {z₀ : ℂ}
    (hf : VectorMeromorphicAt f z₀) :
    vectorResidue (fun z ↦ -f z) z₀ = -vectorResidue f z₀ := by
  refine eq_iff_forall_strongDual_eq.mpr fun φ ↦ ?_
  rw [apply_vectorResidue hf.neg φ, map_neg, apply_vectorResidue hf φ]
  have hneg : (fun z ↦ φ (-f z)) = (-1 : ℂ) • (fun z ↦ φ (f z)) := by
    funext z
    simp only [map_neg, Pi.smul_apply, neg_smul, one_smul]
  rw [hneg, TauCeti.Contour.residue_const_smul, neg_smul, one_smul]

/-- Subtractivity of `vectorResidue` on functions meromorphic at $z_0$. -/
theorem vectorResidue_sub [QuasiCompleteSpace ℂ E] {f g : ℂ → E} {z₀ : ℂ}
    (hf : VectorMeromorphicAt f z₀) (hg : VectorMeromorphicAt g z₀) :
    vectorResidue (fun z ↦ f z - g z) z₀ = vectorResidue f z₀ - vectorResidue g z₀ := by
  refine eq_iff_forall_strongDual_eq.mpr fun φ ↦ ?_
  rw [apply_vectorResidue (hf.sub hg) φ, map_sub, apply_vectorResidue hf φ,
    apply_vectorResidue hg φ]
  have hsub : (fun z ↦ φ (f z - g z)) = (fun z ↦ φ (f z)) - fun z ↦ φ (g z) := by
    funext z
    exact map_sub φ (f z) (g z)
  rw [hsub]
  exact TauCeti.Contour.residue_sub (hf.comp_strongDual φ) (hg.comp_strongDual φ)

/-- Complex scalar multiplication commutes with `vectorResidue` for functions meromorphic at
$z_0$. -/
theorem vectorResidue_const_smul [QuasiCompleteSpace ℂ E] (c : ℂ) {f : ℂ → E} {z₀ : ℂ}
    (hf : VectorMeromorphicAt f z₀) :
    vectorResidue (fun z ↦ c • f z) z₀ = c • vectorResidue f z₀ := by
  refine eq_iff_forall_strongDual_eq.mpr fun φ ↦ ?_
  rw [apply_vectorResidue (hf.const_smul c) φ, map_smul, apply_vectorResidue hf φ]
  simpa only [map_smul, smul_eq_mul] using
    TauCeti.Contour.residue_const_mul (f := fun z ↦ φ (f z)) (z₀ := z₀) c

/-- The vector-valued residue of a simple pole $(z - z_0)^{-1} v$ at $z_0$ is $v$. -/
theorem vectorResidue_simplePole [QuasiCompleteSpace ℂ E] (v : E) (z₀ : ℂ) :
    vectorResidue (fun z ↦ (z - z₀)⁻¹ • v) z₀ = v := by
  have hfg : (fun z ↦ (z - z₀) ^ (0 + 1) • ((z - z₀)⁻¹ • v)) =ᶠ[𝓝[≠] z₀] fun _ ↦ v := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [zero_add, pow_one, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hz), one_smul]
  rw [vectorResidue_eq_of_eventuallyEq_pow_smul (VectorHolomorphicAt.const v z₀) hfg]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, iteratedComplexDeriv_zero]

/-- The vector-valued residue of $((z - z_0)^k)^{-1} v$ at $z_0$ vanishes whenever $k \neq 1$. -/
theorem vectorResidue_inv_sub_pow_smul [QuasiCompleteSpace ℂ E] (v : E) (z₀ : ℂ)
    {k : ℕ} (hk : k ≠ 1) :
    vectorResidue (fun z ↦ ((z - z₀) ^ k)⁻¹ • v) z₀ = 0 := by
  rcases k with _ | m
  · simpa only [pow_zero, inv_one, one_smul] using
      vectorResidue_eq_zero_of_vectorHolomorphicAt (VectorHolomorphicAt.const v z₀)
  · have hm : m ≠ 0 := fun h ↦ hk (by omega)
    have hf : VectorMeromorphicAt (fun z ↦ ((z - z₀) ^ (m + 1))⁻¹ • v) z₀ :=
      vectorMeromorphicAt_inv_sub_pow_smul_const v z₀ z₀ (m + 1)
    refine eq_zero_iff_forall_strongDual_eq_zero.mpr fun φ ↦ ?_
    rw [apply_vectorResidue hf φ]
    have hrew : (fun z ↦ φ (((z - z₀) ^ (m + 1))⁻¹ • v)) =
        fun z ↦ φ v / (z - z₀) ^ (m + 1) := by
      funext z
      rw [map_smul, smul_eq_mul, inv_mul_eq_div]
    rw [hrew, TauCeti.Contour.residue_const_div_sub_pow, ite_eq_right hm]

end VectorResidueQuasiComplete

section VectorResidueBanach

/-- In a complex Banach space, `vectorResidue` agrees unconditionally with
`TauCeti.Contour.residue`. -/
theorem vectorResidue_eq_tauCeti_residue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f : ℂ → E) (z₀ : ℂ) :
    vectorResidue f z₀ = TauCeti.Contour.residue f z₀ := by
  by_cases hf : VectorMeromorphicAt f z₀
  · classical
    set n : ℕ := hf.choose
    set g : ℂ → E := fun z ↦ (z - z₀) ^ (n + 1) • f z
    have hg : VectorHolomorphicAt g z₀ := by
      have hmul : VectorHolomorphicAt (fun z ↦ (z - z₀) • ((z - z₀) ^ n • f z)) z₀ :=
        hf.choose_spec.smul_of_analyticAt (analyticAt_id.sub analyticAt_const)
      refine hmul.congr_of_eventuallyEq (EventuallyEq.of_eq ?_)
      funext z
      rw [smul_smul, ← pow_succ']
    have hg_an : AnalyticAt ℂ g z₀ := vectorHolomorphicAt_iff_analyticAt.mp hg
    have hfg : f =ᶠ[𝓝[≠] z₀] fun z ↦ (z - z₀) ^ (-(n + 1 : ℕ) : ℤ) • g z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hne : (z - z₀) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (sub_ne_zero.mpr hz)
      simp only [g, zpow_neg, zpow_natCast, smul_smul, inv_mul_cancel₀ hne, one_smul]
    have hidx : (-1 - (-(n + 1 : ℕ) : ℤ)).toNat = n := by omega
    have hres_def : vectorResidue f z₀ = ((n.factorial : ℂ)⁻¹) • iteratedComplexDeriv n g z₀ := by
      simp only [vectorResidue, dite_eq_left hf, n, g]
    rw [hres_def, iteratedComplexDeriv_eq_iteratedDeriv,
      TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (by omega) hg_an hfg, hidx]
  · have hnm : ¬ MeromorphicAt f z₀ := fun hm ↦ hf (vectorMeromorphicAt_iff_meromorphicAt.mpr hm)
    rw [vectorResidue_of_not_vectorMeromorphicAt hf,
      TauCeti.Contour.residue_of_not_meromorphicAt hnm]

end VectorResidueBanach

/-! ### $\mathbb{C}$-linear spaces of holomorphic and meromorphic functions -/

section Submodules

/-- The $\mathbb{C}$-linear space $\mathcal{H}(\Omega, E)$ of vector-valued holomorphic functions
on $\Omega \subseteq \mathbb{C}$. -/
def holomorphicSubmodule (Ω : Set ℂ) (E : Type*) [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousConstSMul ℂ E] : Submodule ℂ (ℂ → E) where
  carrier := {f | VectorHolomorphicOn f Ω}
  zero_mem' := VectorHolomorphicOn.const 0 Ω
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

/-- Membership characterization for `holomorphicSubmodule`. -/
@[simp]
theorem mem_holomorphicSubmodule_iff {Ω : Set ℂ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousConstSMul ℂ E] {f : ℂ → E} :
    f ∈ holomorphicSubmodule Ω E ↔ VectorHolomorphicOn f Ω :=
  Iff.rfl

/-- The $\mathbb{C}$-linear space $\mathcal{M}(\Omega, E)$ of vector-valued meromorphic functions
on $\Omega \subseteq \mathbb{C}$. -/
def meromorphicSubmodule (Ω : Set ℂ) (E : Type*) [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] : Submodule ℂ (ℂ → E) where
  carrier := {f | VectorMeromorphicOn f Ω}
  zero_mem' := VectorMeromorphicOn.zero Ω
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

/-- Membership characterization for `meromorphicSubmodule`. -/
@[simp]
theorem mem_meromorphicSubmodule_iff {Ω : Set ℂ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] {f : ℂ → E} :
    f ∈ meromorphicSubmodule Ω E ↔ VectorMeromorphicOn f Ω :=
  Iff.rfl

/-- The $\mathbb{C}$-linear space of functions meromorphic on $\Omega \subseteq \mathbb{C}$ that
are holomorphic at every point of the trace of a contour cycle $\Gamma$. -/
def meromorphicOffTraceSubmodule (Ω : Set ℂ) (Γ : TauCeti.Contour.Cycle) (E : Type*)
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] : Submodule ℂ (ℂ → E) where
  carrier := {f | VectorMeromorphicOn f Ω ∧ ∀ z ∈ Γ.trace, VectorHolomorphicAt f z}
  zero_mem' := ⟨VectorMeromorphicOn.zero Ω, fun z _ ↦ VectorHolomorphicAt.const 0 z⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, fun z hz ↦ (hf.2 z hz).add (hg.2 z hz)⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, fun z hz ↦ (hf.2 z hz).const_smul c⟩

/-- Membership characterization for `meromorphicOffTraceSubmodule`. -/
@[simp]
theorem mem_meromorphicOffTraceSubmodule_iff {Ω : Set ℂ} {Γ : TauCeti.Contour.Cycle}
    {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] {f : ℂ → E} :
    f ∈ meromorphicOffTraceSubmodule Ω Γ E ↔
      VectorMeromorphicOn f Ω ∧ ∀ z ∈ Γ.trace, VectorHolomorphicAt f z :=
  Iff.rfl

/-- Every function in `meromorphicOffTraceSubmodule Ω Γ E` is continuous on the trace of $\Gamma$.
-/
theorem ContinuousOn.of_mem_meromorphicOffTraceSubmodule {Ω : Set ℂ} {Γ : TauCeti.Contour.Cycle}
    {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] {f : ℂ → E} (hf : f ∈ meromorphicOffTraceSubmodule Ω Γ E) :
    ContinuousOn f Γ.trace :=
  fun z hz ↦ (hf.2 z hz).continuousAt.continuousWithinAt

end Submodules

end LocallyConvex
