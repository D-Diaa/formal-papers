module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Real

/-!
# Symmetric-Difference Continuous Set Functions and Lebesgue-Smooth Utilities

This module develops set functions $u : \mathcal{P}(\alpha) \to \mathbb{R}$ that are uniformly
continuous with respect to the Fréchet–Nikodym symmetric-difference pseudometric
$d_\mu(A, B) = \mu_{\mathbb{R}}(A \triangle B)$ on measurable subsets of a set $S \subseteq \alpha$
(`PaperLib.Topology.BorsukUlam.IsSymmDiffUniformContinuousOn`), together with their specialization
to Lebesgue-smooth utility functions on $[0, 1]$ (`PaperLib.Topology.BorsukUlam.IsSmoothUtility`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Topology.BorsukUlam.IsSymmDiffUniformContinuousOn`: $\varepsilon$-$\delta$ uniform
  continuity of a real-valued set function with respect to $\mu_{\mathbb{R}}(A \triangle B)$ on
  measurable subsets of $S \subseteq \alpha$.
- `PaperLib.Topology.BorsukUlam.IsSmoothUtility`: specialization of
  `IsSymmDiffUniformContinuousOn` to Lebesgue measure on $[0, 1]$.

## Main results

- `PaperLib.Topology.BorsukUlam.isSymmDiffUniformContinuousOn_iff`,
  `PaperLib.Topology.BorsukUlam.IsSymmDiffUniformContinuousOn.mono_set`,
  `PaperLib.Topology.BorsukUlam.IsSymmDiffUniformContinuousOn.eq_of_measureReal_symmDiff_eq_zero`,
  `PaperLib.Topology.BorsukUlam.IsSymmDiffUniformContinuousOn.eq_of_measure_symmDiff_eq_zero`:
  characterization, subset restriction, and null-difference invariance.
- `PaperLib.Topology.BorsukUlam.isSymmDiffUniformContinuousOn_const`,
  `PaperLib.Topology.BorsukUlam.IsSymmDiffUniformContinuousOn.neg`,
  `PaperLib.Topology.BorsukUlam.IsSymmDiffUniformContinuousOn.add`,
  `PaperLib.Topology.BorsukUlam.IsSymmDiffUniformContinuousOn.sub`,
  `PaperLib.Topology.BorsukUlam.IsSymmDiffUniformContinuousOn.const_smul`,
  `PaperLib.Topology.BorsukUlam.IsSymmDiffUniformContinuousOn.abs`: real vector space and lattice
  closure.
- `PaperLib.Topology.BorsukUlam.abs_measureReal_sub_le_symmDiff`,
  `PaperLib.Topology.BorsukUlam.abs_measureReal_sub_le_symmDiff_of_subset`,
  `PaperLib.Topology.BorsukUlam.isSymmDiffUniformContinuousOn_measureReal`,
  `PaperLib.Topology.BorsukUlam.isSymmDiffUniformContinuousOn_measureReal_inter`,
  `PaperLib.Topology.BorsukUlam.not_isSymmDiffUniformContinuousOn_indicator`: Lipschitz control of
  real-valued measures by symmetric differences, smoothness of restricted finite measures, and
  non-smoothness of point-evaluation indicators at null singletons.
- `PaperLib.Topology.BorsukUlam.IsSymmDiffUniformContinuousOn.uniformContinuousOn_comp`:
  pullback of uniform continuity along Lipschitz set-valued maps from a pseudometric space.
- `PaperLib.Topology.BorsukUlam.symmDiff_Icc_subset_union_Icc_min_max`,
  `PaperLib.Topology.BorsukUlam.symmDiff_Ioc_subset_union_Icc_min_max`,
  `PaperLib.Topology.BorsukUlam.volume_union_Icc_min_max_ne_top`,
  `PaperLib.Topology.BorsukUlam.volume_real_symmDiff_Icc_le`,
  `PaperLib.Topology.BorsukUlam.volume_real_symmDiff_Ioc_le`: four-endpoint symmetric-difference
  bounds for closed and left-open, right-closed intervals.
- `PaperLib.Topology.BorsukUlam.IsSymmDiffUniformContinuousOn.uniformContinuousOn_Icc_left`,
  `PaperLib.Topology.BorsukUlam.IsSymmDiffUniformContinuousOn.uniformContinuousOn_Ioc_right`,
  `PaperLib.Topology.BorsukUlam.IsSymmDiffUniformContinuousOn.continuousOn_Icc_left`,
  `PaperLib.Topology.BorsukUlam.IsSymmDiffUniformContinuousOn.continuousOn_Ioc_right`,
  `PaperLib.Topology.BorsukUlam.IsSymmDiffUniformContinuousOn.Icc_self_eq_empty`,
  `PaperLib.Topology.BorsukUlam.IsSymmDiffUniformContinuousOn.Ioc_eq_Icc`: endpoint uniform
  continuity and null-boundary equalities on arbitrary closed intervals $[a, b]$, together with
  their `[0, 1]` specializations on `IsSmoothUtility`.

## References

* V. I. Bogachev, *Measure Theory*, Vols. I–II, Springer-Verlag, Berlin, 2007,
  ISBN 978-3-540-34513-8, `doi:10.1007/978-3-540-34514-5`.
* N. Alon, *Splitting necklaces*, Advances in Mathematics 63 (1987), no. 3, 247–253,
  `doi:10.1016/0001-8708(87)90055-7`.
* C. R. Hobby and J. R. Rice, *A moment problem in $L_1$ approximation*, Proceedings of the
  American Mathematical Society 16 (1965), no. 4, 665–670, `doi:10.2307/2033900`.
* J. Matoušek, *Using the Borsuk–Ulam Theorem*, Universitext, Springer, Berlin, 2008,
  `doi:10.1007/978-3-540-76649-0`.

## Tags

Borsuk-Ulam, symmetric difference, measure continuity, Lebesgue-smooth utility, interval partition
-/

namespace PaperLib.Topology.BorsukUlam

section SymmDiffUniformContinuous

open MeasureTheory

/-- A set function $u : \mathcal{P}(\alpha) \to \mathbb{R}$ is uniformly continuous with respect
to the symmetric-difference pseudometric $d_\mu(A, B) = \mu_{\mathbb{R}}(A \triangle B)$ on
measurable subsets of $S \subseteq \alpha$ if for every $\varepsilon > 0$ there exists
$\delta > 0$ such that $\lvert u(A) - u(B) \rvert \le \varepsilon$ for all measurable
$A, B \subseteq S$ with $\mu_{\mathbb{R}}(A \triangle B) \le \delta$. -/
public def IsSymmDiffUniformContinuousOn {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (S : Set α) (u : Set α → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ A B : Set α, MeasurableSet A → MeasurableSet B →
      A ⊆ S → B ⊆ S → μ.real (symmDiff A B) ≤ δ → |u A - u B| ≤ ε

/-- Explicit $\varepsilon$-$\delta$ characterization of `IsSymmDiffUniformContinuousOn`. -/
public theorem isSymmDiffUniformContinuousOn_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {u : Set α → ℝ} :
    IsSymmDiffUniformContinuousOn μ S u ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ A B : Set α, MeasurableSet A → MeasurableSet B →
          A ⊆ S → B ⊆ S → μ.real (symmDiff A B) ≤ δ → |u A - u B| ≤ ε :=
  Iff.rfl

/-- Symmetric-difference uniform continuity restricts to any subset $T \subseteq S$. -/
public theorem IsSymmDiffUniformContinuousOn.mono_set {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S T : Set α} {u : Set α → ℝ}
    (hu : IsSymmDiffUniformContinuousOn μ S u) (hTS : T ⊆ S) :
    IsSymmDiffUniformContinuousOn μ T u := fun ε hε ↦ by
  obtain ⟨δ, hδ, hbound⟩ := hu ε hε
  exact ⟨δ, hδ, fun A B hA hB hAT hBT hAB ↦
    hbound A B hA hB (hAT.trans hTS) (hBT.trans hTS) hAB⟩

/-- If $u$ satisfies `IsSymmDiffUniformContinuousOn μ S` and $A, B \subseteq S$ are measurable sets
whose symmetric difference has real $\mu$-measure zero, then $u(A) = u(B)$. -/
public theorem IsSymmDiffUniformContinuousOn.eq_of_measureReal_symmDiff_eq_zero {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {S : Set α} {u : Set α → ℝ}
    (hu : IsSymmDiffUniformContinuousOn μ S u) {A B : Set α}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAS : A ⊆ S) (hBS : B ⊆ S)
    (hzero : μ.real (symmDiff A B) = 0) :
    u A = u B := by
  apply eq_of_abs_sub_nonpos
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hbound⟩ := hu ε hε
  rw [zero_add]
  exact hbound A B hA hB hAS hBS (hzero.trans_le hδ.le)

/-- If $u$ satisfies `IsSymmDiffUniformContinuousOn μ S` and $A, B \subseteq S$ are measurable sets
with $\mu(A \triangle B) = 0$, then $u(A) = u(B)$. -/
public theorem IsSymmDiffUniformContinuousOn.eq_of_measure_symmDiff_eq_zero {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {S : Set α} {u : Set α → ℝ}
    (hu : IsSymmDiffUniformContinuousOn μ S u) {A B : Set α}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAS : A ⊆ S) (hBS : B ⊆ S)
    (hzero : μ (symmDiff A B) = 0) :
    u A = u B :=
  hu.eq_of_measureReal_symmDiff_eq_zero hA hB hAS hBS (by simp [Measure.real, hzero])

/-- Every constant set function $A \mapsto c$ satisfies `IsSymmDiffUniformContinuousOn`. -/
public theorem isSymmDiffUniformContinuousOn_const {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Set α) (c : ℝ) :
    IsSymmDiffUniformContinuousOn μ S (fun _ : Set α ↦ c) := fun _ hε ↦
  ⟨1, one_pos, fun _ _ _ _ _ _ _ ↦ by simp only [sub_self, abs_zero, hε.le]⟩

/-- If $u$ satisfies `IsSymmDiffUniformContinuousOn μ S`, then so does $-u$. -/
public theorem IsSymmDiffUniformContinuousOn.neg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {u : Set α → ℝ} (hu : IsSymmDiffUniformContinuousOn μ S u) :
    IsSymmDiffUniformContinuousOn μ S (-u) := by
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hu ε hε
  refine ⟨δ, hδ, fun A B hA hB hAS hBS hAB ↦ ?_⟩
  have habs : |(-u) A - (-u) B| = |u A - u B| := by
    simp only [Pi.neg_apply]
    rw [← abs_neg]
    ring_nf
  rw [habs]
  exact hbound A B hA hB hAS hBS hAB

/-- If $u$ and $v$ satisfy `IsSymmDiffUniformContinuousOn μ S`, then so does $u + v$. -/
public theorem IsSymmDiffUniformContinuousOn.add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {u v : Set α → ℝ} (hu : IsSymmDiffUniformContinuousOn μ S u)
    (hv : IsSymmDiffUniformContinuousOn μ S v) :
    IsSymmDiffUniformContinuousOn μ S (u + v) := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, hbound₁⟩ := hu (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hbound₂⟩ := hv (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun A B hA hB hAS hBS hAB ↦ ?_⟩
  have h1 := hbound₁ A B hA hB hAS hBS (hAB.trans (min_le_left _ _))
  have h2 := hbound₂ A B hA hB hAS hBS (hAB.trans (min_le_right _ _))
  calc
    |(u + v) A - (u + v) B| = |(u A - u B) + (v A - v B)| := by
      simp only [Pi.add_apply]
      ring_nf
    _ ≤ |u A - u B| + |v A - v B| := abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := add_halves ε

/-- If $u$ and $v$ satisfy `IsSymmDiffUniformContinuousOn μ S`, then so does $u - v$. -/
public theorem IsSymmDiffUniformContinuousOn.sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {u v : Set α → ℝ} (hu : IsSymmDiffUniformContinuousOn μ S u)
    (hv : IsSymmDiffUniformContinuousOn μ S v) :
    IsSymmDiffUniformContinuousOn μ S (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

/-- If $u$ satisfies `IsSymmDiffUniformContinuousOn μ S`, then so does $c \cdot u$ for any
$c \in \mathbb{R}$. -/
public theorem IsSymmDiffUniformContinuousOn.const_smul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} {u : Set α → ℝ} (hu : IsSymmDiffUniformContinuousOn μ S u)
    (c : ℝ) :
    IsSymmDiffUniformContinuousOn μ S (c • u) := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul]
    exact isSymmDiffUniformContinuousOn_const μ S 0
  · intro ε hε
    have hcpos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨δ, hδ, hbound⟩ := hu (ε / |c|) (div_pos hε hcpos)
    refine ⟨δ, hδ, fun A B hA hB hAS hBS hAB ↦ ?_⟩
    have h1 := hbound A B hA hB hAS hBS hAB
    calc
      |(c • u) A - (c • u) B| = |c| * |u A - u B| := by
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
      _ ≤ |c| * (ε / |c|) := mul_le_mul_of_nonneg_left h1 hcpos.le
      _ = ε := mul_div_cancel₀ ε hcpos.ne'

/-- If $u$ satisfies `IsSymmDiffUniformContinuousOn μ S`, then so does $A \mapsto \lvert u(A)
\rvert$. -/
public theorem IsSymmDiffUniformContinuousOn.abs {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {u : Set α → ℝ} (hu : IsSymmDiffUniformContinuousOn μ S u) :
    IsSymmDiffUniformContinuousOn μ S (fun A ↦ |u A|) := fun ε hε ↦ by
  obtain ⟨δ, hδ, hbound⟩ := hu ε hε
  exact ⟨δ, hδ, fun A B hA hB hAS hBS hAB ↦
    (abs_abs_sub_abs_le_abs_sub (u A) (u B)).trans (hbound A B hA hB hAS hBS hAB)⟩

/-- If $u$ satisfies `IsSymmDiffUniformContinuousOn μ S` and $f : \beta \to \mathcal{P}(\alpha)$
maps a subset $t$ of a pseudometric space $\beta$ into measurable subsets of $S$ with Lipschitz
control $\mu_{\mathbb{R}}(f(x) \triangle f(y)) \le C\,\mathrm{dist}(x, y)$ ($C \ge 0$), then
$x \mapsto u(f(x))$ is uniformly continuous on $t$. -/
public theorem IsSymmDiffUniformContinuousOn.uniformContinuousOn_comp {α β : Type*}
    [MeasurableSpace α] [PseudoMetricSpace β] {μ : Measure α} {S : Set α} {u : Set α → ℝ}
    (hu : IsSymmDiffUniformContinuousOn μ S u) {t : Set β} {f : β → Set α} {C : ℝ} (hC : 0 ≤ C)
    (hf_meas : ∀ x ∈ t, MeasurableSet (f x)) (hf_sub : ∀ x ∈ t, f x ⊆ S)
    (hbound : ∀ x ∈ t, ∀ y ∈ t, μ.real (symmDiff (f x) (f y)) ≤ C * dist x y) :
    UniformContinuousOn (fun x : β ↦ u (f x)) t := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hu_bound⟩ := hu (ε / 2) (half_pos hε)
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · refine ⟨1, one_pos, fun x hx y hy _ ↦ ?_⟩
    rw [Real.dist_eq]
    have hzero : μ.real (symmDiff (f x) (f y)) ≤ δ := by
      have h0 := hbound x hx y hy
      rw [zero_mul] at h0
      exact h0.trans hδ.le
    have hle := hu_bound (f x) (f y) (hf_meas x hx) (hf_meas y hy)
      (hf_sub x hx) (hf_sub y hy) hzero
    linarith
  · refine ⟨δ / C, div_pos hδ hCpos, fun x hx y hy hxy ↦ ?_⟩
    rw [Real.dist_eq]
    have hsymm : μ.real (symmDiff (f x) (f y)) ≤ δ := by
      calc
        μ.real (symmDiff (f x) (f y)) ≤ C * dist x y := hbound x hx y hy
        _ ≤ C * (δ / C) := mul_le_mul_of_nonneg_left hxy.le hCpos.le
        _ = δ := mul_div_cancel₀ δ hCpos.ne'
    have hle := hu_bound (f x) (f y) (hf_meas x hx) (hf_meas y hy)
      (hf_sub x hx) (hf_sub y hy) hsymm
    linarith

/-- For any measure $\mu$ and sets $A, B$ of finite $\mu$-measure, the absolute difference of their
real measures is bounded above by the real measure of their symmetric difference. -/
public theorem abs_measureReal_sub_le_symmDiff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A B : Set α} (hA : μ A ≠ ⊤) (hB : μ B ≠ ⊤) :
    |μ.real A - μ.real B| ≤ μ.real (symmDiff A B) := by
  have hstep : ∀ {X Y : Set α}, μ X ≠ ⊤ → μ Y ≠ ⊤ →
      μ.real X ≤ μ.real Y + μ.real (symmDiff X Y) := by
    intro X Y hX hY
    have hsub : X ⊆ Y ∪ symmDiff X Y := fun x hxX ↦ by
      by_cases hxY : x ∈ Y
      · exact .inl hxY
      · exact .inr (.inl ⟨hxX, hxY⟩)
    have hfin : μ (Y ∪ symmDiff X Y) ≠ ⊤ :=
      measure_ne_top_of_subset
        (Set.union_subset Set.subset_union_right Set.symmDiff_subset_union)
        (measure_union_ne_top hX hY)
    exact (measureReal_mono hsub hfin).trans (measureReal_union_le _ _)
  rw [abs_sub_le_iff]
  refine ⟨by linarith [hstep hA hB], ?_⟩
  have hBA := hstep hB hA
  rw [symmDiff_comm B A] at hBA
  linarith

/-- For any measure $\mu$ and sets $A, B$ contained in a set $S$ of finite $\mu$-measure,
$\lvert \mu_{\mathbb{R}}(A) - \mu_{\mathbb{R}}(B) \rvert \le \mu_{\mathbb{R}}(A \triangle B)$. -/
public theorem abs_measureReal_sub_le_symmDiff_of_subset {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S A B : Set α} (hS : μ S ≠ ⊤) (hA : A ⊆ S) (hB : B ⊆ S) :
    |μ.real A - μ.real B| ≤ μ.real (symmDiff A B) :=
  abs_measureReal_sub_le_symmDiff (measure_ne_top_of_subset hA hS)
    (measure_ne_top_of_subset hB hS)

/-- On any set $S$ of finite $\mu$-measure, the real measure function
$A \mapsto \mu_{\mathbb{R}}(A)$ satisfies `IsSymmDiffUniformContinuousOn μ S`. -/
public theorem isSymmDiffUniformContinuousOn_measureReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (hS : μ S ≠ ⊤) :
    IsSymmDiffUniformContinuousOn μ S (fun A : Set α ↦ μ.real A) :=
  fun ε hε ↦ ⟨ε, hε, fun _ _ _ _ hAS hBS hAB ↦
    (abs_measureReal_sub_le_symmDiff_of_subset hS hAS hBS).trans hAB⟩

/-- On any set $S$ of finite $\mu$-measure and any target set $T \subseteq \alpha$, the restricted
measure function $A \mapsto \mu_{\mathbb{R}}(A \cap T)$ satisfies
`IsSymmDiffUniformContinuousOn μ S`. -/
public theorem isSymmDiffUniformContinuousOn_measureReal_inter {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (hS : μ S ≠ ⊤) (T : Set α) :
    IsSymmDiffUniformContinuousOn μ S (fun A : Set α ↦ μ.real (A ∩ T)) := by
  intro ε hε
  refine ⟨ε, hε, fun A B _ _ hAS hBS hAB ↦ ?_⟩
  have hsub : symmDiff (A ∩ T) (B ∩ T) ⊆ symmDiff A B := by
    rintro x (⟨⟨hxA, hxT⟩, hnotB⟩ | ⟨⟨hxB, hxT⟩, hnotA⟩)
    · exact .inl ⟨hxA, fun hxB ↦ hnotB ⟨hxB, hxT⟩⟩
    · exact .inr ⟨hxB, fun hxA ↦ hnotA ⟨hxA, hxT⟩⟩
  have hfin : μ (symmDiff A B) ≠ ⊤ :=
    measure_ne_top_of_subset
      (Set.symmDiff_subset_union.trans (Set.union_subset hAS hBS)) hS
  have h1 : |μ.real (A ∩ T) - μ.real (B ∩ T)| ≤ μ.real (symmDiff (A ∩ T) (B ∩ T)) :=
    abs_measureReal_sub_le_symmDiff_of_subset hS (Set.inter_subset_left.trans hAS)
      (Set.inter_subset_left.trans hBS)
  exact h1.trans ((measureReal_mono hsub hfin).trans hAB)

/-- If $x \in S$ has a measurable $\mu$-null singleton $\{x\}$, then the point-evaluation indicator
$A \mapsto \mathbf{1}_A(x)$ does not satisfy `IsSymmDiffUniformContinuousOn μ S`. -/
public theorem not_isSymmDiffUniformContinuousOn_indicator {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} {x : α} (hxS : x ∈ S) (hx_meas : MeasurableSet ({x} : Set α))
    (hx_null : μ {x} = 0) :
    ¬ IsSymmDiffUniformContinuousOn μ S (fun A : Set α ↦ A.indicator (fun _ ↦ (1 : ℝ)) x) := by
  rw [isSymmDiffUniformContinuousOn_iff]
  push Not
  refine ⟨1 / 2, by norm_num, fun δ hδ ↦ ?_⟩
  refine ⟨{x}, ∅, hx_meas, MeasurableSet.empty, Set.singleton_subset_iff.mpr hxS,
    Set.empty_subset _, ?_, ?_⟩
  · rw [show symmDiff ({x} : Set α) ∅ = {x} from symmDiff_bot _]
    simp only [Measure.real, hx_null, ENNReal.toReal_zero, hδ.le]
  · simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Set.indicator_empty]
    norm_num

end SymmDiffUniformContinuous

section IntervalSymmDiff

open MeasureTheory

/-- In any linear order, the symmetric difference $[a_1, b_1] \triangle [a_2, b_2]$ of two closed
intervals is contained in $[\min(a_1, a_2), \max(a_1, a_2)] \cup [\min(b_1, b_2), \max(b_1, b_2)]$.
-/
public theorem symmDiff_Icc_subset_union_Icc_min_max {α : Type*} [LinearOrder α]
    (a₁ b₁ a₂ b₂ : α) :
    symmDiff (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) ⊆
      Set.Icc (min a₁ a₂) (max a₁ a₂) ∪ Set.Icc (min b₁ b₂) (max b₁ b₂) := by
  rintro x (⟨⟨ha₁, hb₁⟩, hnot₂⟩ | ⟨⟨ha₂, hb₂⟩, hnot₁⟩)
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot₂
    rcases hnot₂ with hxa₂ | hb₂x
    · exact .inl ⟨(min_le_left a₁ a₂).trans ha₁, hxa₂.le.trans (le_max_right a₁ a₂)⟩
    · exact .inr ⟨(min_le_right b₁ b₂).trans hb₂x.le, hb₁.trans (le_max_left b₁ b₂)⟩
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot₁
    rcases hnot₁ with hxa₁ | hb₁x
    · exact .inl ⟨(min_le_right a₁ a₂).trans ha₂, hxa₁.le.trans (le_max_left a₁ a₂)⟩
    · exact .inr ⟨(min_le_left b₁ b₂).trans hb₁x.le, hb₂.trans (le_max_right b₁ b₂)⟩

/-- In any linear order, the symmetric difference $(a_1, b_1] \triangle (a_2, b_2]$ of two
left-open, right-closed intervals is contained in
$[\min(a_1, a_2), \max(a_1, a_2)] \cup [\min(b_1, b_2), \max(b_1, b_2)]$. -/
public theorem symmDiff_Ioc_subset_union_Icc_min_max {α : Type*} [LinearOrder α]
    (a₁ b₁ a₂ b₂ : α) :
    symmDiff (Set.Ioc a₁ b₁) (Set.Ioc a₂ b₂) ⊆
      Set.Icc (min a₁ a₂) (max a₁ a₂) ∪ Set.Icc (min b₁ b₂) (max b₁ b₂) := by
  rintro x (⟨⟨ha₁, hb₁⟩, hnot₂⟩ | ⟨⟨ha₂, hb₂⟩, hnot₁⟩)
  · rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot₂
    rcases hnot₂ with hxa₂ | hb₂x
    · exact .inl ⟨(min_le_left a₁ a₂).trans ha₁.le, hxa₂.trans (le_max_right a₁ a₂)⟩
    · exact .inr ⟨(min_le_right b₁ b₂).trans hb₂x.le, hb₁.trans (le_max_left b₁ b₂)⟩
  · rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot₁
    rcases hnot₁ with hxa₁ | hb₁x
    · exact .inl ⟨(min_le_right a₁ a₂).trans ha₂.le, hxa₁.trans (le_max_left a₁ a₂)⟩
    · exact .inr ⟨(min_le_left b₁ b₂).trans hb₁x.le, hb₂.trans (le_max_right b₁ b₂)⟩

/-- The union $[\min(a_1, a_2), \max(a_1, a_2)] \cup [\min(b_1, b_2), \max(b_1, b_2)]$ has finite
Lebesgue measure on $\mathbb{R}$. -/
public theorem volume_union_Icc_min_max_ne_top (a₁ b₁ a₂ b₂ : ℝ) :
    volume (Set.Icc (min a₁ a₂) (max a₁ a₂) ∪ Set.Icc (min b₁ b₂) (max b₁ b₂)) ≠ ⊤ :=
  measure_union_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne

private lemma volume_real_le_abs_add_abs_of_subset_union_Icc {s : Set ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (h : s ⊆ Set.Icc (min a₁ a₂) (max a₁ a₂) ∪ Set.Icc (min b₁ b₂) (max b₁ b₂)) :
    volume.real s ≤ |a₁ - a₂| + |b₁ - b₂| := by
  calc
    volume.real s ≤
        volume.real (Set.Icc (min a₁ a₂) (max a₁ a₂) ∪ Set.Icc (min b₁ b₂) (max b₁ b₂)) :=
      measureReal_mono h (volume_union_Icc_min_max_ne_top a₁ b₁ a₂ b₂)
    _ ≤ volume.real (Set.Icc (min a₁ a₂) (max a₁ a₂)) +
          volume.real (Set.Icc (min b₁ b₂) (max b₁ b₂)) :=
      measureReal_union_le _ _
    _ = |a₁ - a₂| + |b₁ - b₂| := by
      rw [Real.volume_real_Icc_of_le min_le_max, Real.volume_real_Icc_of_le min_le_max,
        max_sub_min_eq_abs, max_sub_min_eq_abs, abs_sub_comm a₁ a₂, abs_sub_comm b₁ b₂]

/-- For all $a_1, b_1, a_2, b_2 \in \mathbb{R}$, the real Lebesgue measure of
$[a_1, b_1] \triangle [a_2, b_2]$ is at most $\lvert a_1 - a_2 \rvert + \lvert b_1 - b_2 \rvert$. -/
public theorem volume_real_symmDiff_Icc_le (a₁ b₁ a₂ b₂ : ℝ) :
    volume.real (symmDiff (Set.Icc a₁ b₁) (Set.Icc a₂ b₂)) ≤ |a₁ - a₂| + |b₁ - b₂| :=
  volume_real_le_abs_add_abs_of_subset_union_Icc
    (symmDiff_Icc_subset_union_Icc_min_max a₁ b₁ a₂ b₂)

/-- For all $a_1, b_1, a_2, b_2 \in \mathbb{R}$, the real Lebesgue measure of
$(a_1, b_1] \triangle (a_2, b_2]$ is at most $\lvert a_1 - a_2 \rvert + \lvert b_1 - b_2 \rvert$. -/
public theorem volume_real_symmDiff_Ioc_le (a₁ b₁ a₂ b₂ : ℝ) :
    volume.real (symmDiff (Set.Ioc a₁ b₁) (Set.Ioc a₂ b₂)) ≤ |a₁ - a₂| + |b₁ - b₂| :=
  volume_real_le_abs_add_abs_of_subset_union_Icc
    (symmDiff_Ioc_subset_union_Icc_min_max a₁ b₁ a₂ b₂)

/-- If $u$ satisfies `IsSymmDiffUniformContinuousOn volume (Set.Icc a b)`, then
$t \mapsto u([a, t])$ is uniformly continuous on $[a, b]$. -/
public theorem IsSymmDiffUniformContinuousOn.uniformContinuousOn_Icc_left {a b : ℝ}
    {u : Set ℝ → ℝ} (hu : IsSymmDiffUniformContinuousOn volume (Set.Icc a b) u) :
    UniformContinuousOn (fun t : ℝ ↦ u (Set.Icc a t)) (Set.Icc a b) :=
  hu.uniformContinuousOn_comp (C := 1) zero_le_one
    (fun _ _ ↦ measurableSet_Icc)
    (fun _ ht ↦ Set.Icc_subset_Icc_right ht.2)
    (fun s _ t _ ↦ by
      simpa only [sub_self, abs_zero, zero_add, one_mul, Real.dist_eq] using
        volume_real_symmDiff_Icc_le a s a t)

/-- If $u$ satisfies `IsSymmDiffUniformContinuousOn volume (Set.Icc a b)`, then
$t \mapsto u((t, b])$ is uniformly continuous on $[a, b]$. -/
public theorem IsSymmDiffUniformContinuousOn.uniformContinuousOn_Ioc_right {a b : ℝ}
    {u : Set ℝ → ℝ} (hu : IsSymmDiffUniformContinuousOn volume (Set.Icc a b) u) :
    UniformContinuousOn (fun t : ℝ ↦ u (Set.Ioc t b)) (Set.Icc a b) :=
  hu.uniformContinuousOn_comp (C := 1) zero_le_one
    (fun _ _ ↦ measurableSet_Ioc)
    (fun _ ht ↦ Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left ht.1))
    (fun s _ t _ ↦ by
      simpa only [sub_self, abs_zero, add_zero, one_mul, Real.dist_eq] using
        volume_real_symmDiff_Ioc_le s b t b)

/-- If $u$ satisfies `IsSymmDiffUniformContinuousOn volume (Set.Icc a b)`, then
$t \mapsto u([a, t])$ is continuous on $[a, b]$. -/
public theorem IsSymmDiffUniformContinuousOn.continuousOn_Icc_left {a b : ℝ} {u : Set ℝ → ℝ}
    (hu : IsSymmDiffUniformContinuousOn volume (Set.Icc a b) u) :
    ContinuousOn (fun t : ℝ ↦ u (Set.Icc a t)) (Set.Icc a b) :=
  hu.uniformContinuousOn_Icc_left.continuousOn

/-- If $u$ satisfies `IsSymmDiffUniformContinuousOn volume (Set.Icc a b)`, then
$t \mapsto u((t, b])$ is continuous on $[a, b]$. -/
public theorem IsSymmDiffUniformContinuousOn.continuousOn_Ioc_right {a b : ℝ} {u : Set ℝ → ℝ}
    (hu : IsSymmDiffUniformContinuousOn volume (Set.Icc a b) u) :
    ContinuousOn (fun t : ℝ ↦ u (Set.Ioc t b)) (Set.Icc a b) :=
  hu.uniformContinuousOn_Ioc_right.continuousOn

/-- If $u$ satisfies `IsSymmDiffUniformContinuousOn volume (Set.Icc a b)` and $x \in [a, b]$, then
$u([x, x]) = u(\emptyset)$. -/
public theorem IsSymmDiffUniformContinuousOn.Icc_self_eq_empty {a b x : ℝ}
    {u : Set ℝ → ℝ} (hu : IsSymmDiffUniformContinuousOn volume (Set.Icc a b) u)
    (hx : x ∈ Set.Icc a b) :
    u (Set.Icc x x) = u ∅ := by
  refine hu.eq_of_measure_symmDiff_eq_zero measurableSet_Icc MeasurableSet.empty
    (Set.Icc_subset_Icc hx.1 hx.2) (Set.empty_subset _) ?_
  rw [Set.Icc_self, show symmDiff ({x} : Set ℝ) ∅ = {x} from symmDiff_bot _]
  exact Real.volume_singleton

/-- If $u$ satisfies `IsSymmDiffUniformContinuousOn volume (Set.Icc a b)` and $a \le c$,
$d \le b$, then $u((c, d]) = u([c, d])$. -/
public theorem IsSymmDiffUniformContinuousOn.Ioc_eq_Icc {a b c d : ℝ} {u : Set ℝ → ℝ}
    (hu : IsSymmDiffUniformContinuousOn volume (Set.Icc a b) u) (hc : a ≤ c) (hd : d ≤ b) :
    u (Set.Ioc c d) = u (Set.Icc c d) := by
  refine hu.eq_of_measure_symmDiff_eq_zero measurableSet_Ioc measurableSet_Icc
    (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc hc hd)) (Set.Icc_subset_Icc hc hd) ?_
  have hsub : symmDiff (Set.Ioc c d) (Set.Icc c d) ⊆ ({c} : Set ℝ) := by
    rintro x (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
    · exact False.elim (hx2 ⟨hx1.1.le, hx1.2⟩)
    · rw [Set.mem_singleton_iff]
      exact le_antisymm (not_lt.mp fun h0 ↦ hx2 ⟨h0, hx1.2⟩) hx1.1
  exact measure_mono_null hsub Real.volume_singleton

end IntervalSymmDiff

section SmoothUtility

open MeasureTheory

/-- A utility function $u : \mathcal{P}(\mathbb{R}) \to \mathbb{R}$ is Lebesgue-smooth on $[0, 1]$
if it is uniformly continuous with respect to the Lebesgue symmetric-difference pseudometric on
Borel measurable subsets of $[0, 1]$. -/
public abbrev IsSmoothUtility (u : Set ℝ → ℝ) : Prop :=
  IsSymmDiffUniformContinuousOn volume (Set.Icc (0 : ℝ) 1) u

/-- Explicit $\varepsilon$-$\delta$ characterization of `IsSmoothUtility`. -/
public theorem isSmoothUtility_iff {u : Set ℝ → ℝ} :
    IsSmoothUtility u ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
          A ⊆ Set.Icc (0 : ℝ) 1 → B ⊆ Set.Icc (0 : ℝ) 1 →
          volume.real (symmDiff A B) ≤ δ → |u A - u B| ≤ ε :=
  isSymmDiffUniformContinuousOn_iff

/-- The Lebesgue measure utility $A \mapsto \lambda(A)$ satisfies `IsSmoothUtility`. -/
public theorem isSmoothUtility_volume_real :
    IsSmoothUtility (fun A : Set ℝ ↦ volume.real A) :=
  isSymmDiffUniformContinuousOn_measureReal measure_Icc_lt_top.ne

/-- For any target set $T \subseteq \mathbb{R}$, the restricted Lebesgue measure utility
$A \mapsto \lambda(A \cap T)$ satisfies `IsSmoothUtility`. -/
public theorem isSmoothUtility_volume_real_inter (T : Set ℝ) :
    IsSmoothUtility (fun A : Set ℝ ↦ volume.real (A ∩ T)) :=
  isSymmDiffUniformContinuousOn_measureReal_inter measure_Icc_lt_top.ne T

/-- The point-evaluation indicator sending $A \subseteq \mathbb{R}$ to $\mathbf{1}_A(0)$ (`1` if
$0 \in A$ and `0` otherwise) does not satisfy `IsSmoothUtility`. -/
public theorem not_isSmoothUtility_indicator_zero :
    ¬ IsSmoothUtility (fun A : Set ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ)) 0) :=
  not_isSymmDiffUniformContinuousOn_indicator ⟨le_rfl, zero_le_one⟩
    (MeasurableSet.singleton 0) Real.volume_singleton

/-- If $u$ satisfies `IsSmoothUtility`, then $t \mapsto u([0, t])$ is uniformly continuous on
$[0, 1]$. -/
public theorem IsSmoothUtility.uniformContinuousOn_Icc_zero {u : Set ℝ → ℝ}
    (hu : IsSmoothUtility u) :
    UniformContinuousOn (fun t : ℝ ↦ u (Set.Icc (0 : ℝ) t)) (Set.Icc (0 : ℝ) 1) :=
  hu.uniformContinuousOn_Icc_left

/-- If $u$ satisfies `IsSmoothUtility`, then $t \mapsto u((t, 1])$ is uniformly continuous on
$[0, 1]$. -/
public theorem IsSmoothUtility.uniformContinuousOn_Ioc_one {u : Set ℝ → ℝ}
    (hu : IsSmoothUtility u) :
    UniformContinuousOn (fun t : ℝ ↦ u (Set.Ioc t (1 : ℝ))) (Set.Icc (0 : ℝ) 1) :=
  hu.uniformContinuousOn_Ioc_right

/-- If $u$ satisfies `IsSmoothUtility`, then $t \mapsto u([0, t])$ is continuous on $[0, 1]$. -/
public theorem IsSmoothUtility.continuousOn_Icc_zero {u : Set ℝ → ℝ} (hu : IsSmoothUtility u) :
    ContinuousOn (fun t : ℝ ↦ u (Set.Icc (0 : ℝ) t)) (Set.Icc (0 : ℝ) 1) :=
  hu.continuousOn_Icc_left

/-- If $u$ satisfies `IsSmoothUtility`, then $t \mapsto u((t, 1])$ is continuous on $[0, 1]$. -/
public theorem IsSmoothUtility.continuousOn_Ioc_one {u : Set ℝ → ℝ} (hu : IsSmoothUtility u) :
    ContinuousOn (fun t : ℝ ↦ u (Set.Ioc t (1 : ℝ))) (Set.Icc (0 : ℝ) 1) :=
  hu.continuousOn_Ioc_right

/-- If $u$ satisfies `IsSmoothUtility`, then $u([0, 0]) = u(\emptyset)$. -/
public theorem IsSmoothUtility.Icc_zero_zero_eq_empty {u : Set ℝ → ℝ} (hu : IsSmoothUtility u) :
    u (Set.Icc (0 : ℝ) 0) = u ∅ :=
  hu.Icc_self_eq_empty ⟨le_rfl, zero_le_one⟩

/-- If $u$ satisfies `IsSmoothUtility`, then $u((0, 1]) = u([0, 1])$. -/
public theorem IsSmoothUtility.Ioc_zero_one_eq_Icc_zero_one {u : Set ℝ → ℝ}
    (hu : IsSmoothUtility u) :
    u (Set.Ioc (0 : ℝ) 1) = u (Set.Icc (0 : ℝ) 1) :=
  hu.Ioc_eq_Icc le_rfl le_rfl

-- Non-vacuity witnesses (positive and negative) for `IsSmoothUtility`.
example : ∃ u : Set ℝ → ℝ, IsSmoothUtility u :=
  ⟨_, isSmoothUtility_volume_real⟩

example : ∃ u : Set ℝ → ℝ, ¬ IsSmoothUtility u :=
  ⟨_, not_isSmoothUtility_indicator_zero⟩

end SmoothUtility

end PaperLib.Topology.BorsukUlam
