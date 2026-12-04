module

public import PaperLib.Dynamics.LinearDynamics.Defs
public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic

import PaperLib.Dynamics.LinearDynamics.UpperDensity.Extraction

/-!
# Distributional Chaos and Distributional Irregularity on Seminormed Spaces

This module introduces uniformly distributionally chaotic pairs, uniformly distributionally chaotic
continuous linear operators, and distributionally irregular vectors on seminormed spaces,
establishes their level-set upper natural density characterizations and Li--Yorke chaos
implications, and proves that over any uncountable normed field the $1$-dimensional subspace
spanned by a distributionally irregular vector is uncountable and uniformly distributionally
scrambled at every scale.

## Main declarations

- `Dynamics.IsDistributionallyChaoticPairWith`, `Dynamics.isDistributionallyChaoticPairWith_def`,
  `Dynamics.isDistributionallyChaoticPairWith_iff`,
  `Dynamics.not_isDistributionallyChaoticPairWith_self`,
  `Dynamics.IsDistributionallyChaoticPairWith.symm`,
  `Dynamics.isDistributionallyChaoticPairWith_comm`,
  `Dynamics.isDistributionallyChaoticPairWith_iff_sub_zero`: distributionally chaotic pairs at
  scale $\varepsilon$.
- `Dynamics.IsDistributionallyChaotic`, `Dynamics.isDistributionallyChaotic_def`,
  `Dynamics.isDistributionallyChaotic_iff`,
  `Dynamics.IsDistributionallyChaoticPairWith.isLiYorkePair`,
  `Dynamics.IsDistributionallyChaotic.isLiYorkeChaotic`,
  `Dynamics.IsDistributionallyChaotic.exists_isDistributionallyChaoticPairWith`: uniform
  distributional chaos and implication to Li--Yorke chaos.
- `Dynamics.IsDistributionallyIrregularVector`, `Dynamics.isDistributionallyIrregularVector_def`,
  `Dynamics.isDistributionallyIrregularVector_iff`,
  `Dynamics.isDistributionallyIrregularVector_iff_upperNaturalDensity`,
  `Dynamics.isDistributionallyIrregularVector_iff_inv_upperNaturalDensity`,
  `Dynamics.IsDistributionallyIrregularVector.ne_zero`: distributionally irregular vectors and
  upper-density level-set characterizations.
- `Dynamics.IsDistributionallyIrregularVector.smul`,
  `Dynamics.IsDistributionallyIrregularVector.isDistributionallyChaoticPairWith_smul`,
  `Dynamics.IsDistributionallyIrregularVector.pairwise_span_isDistributionallyChaoticPairWith`,
  `Dynamics.IsDistributionallyIrregularVector.not_countable_span`,
  `IsDistributionallyIrregularVector.exists_uncountable_pairwise_isDistributionallyChaoticPairWith`,
  `Dynamics.IsDistributionallyIrregularVector.isDistributionallyChaotic`: uncountable scrambled
  $1$-dimensional subspaces over uncountable normed fields.
-/

@[expose] public section

namespace Dynamics

section DistributionalChaosSeminormed
variable {𝕜 X : Type*} [Semiring 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]

/-- Two vectors $x, y \in X$ in a seminormed space form a distributionally chaotic pair at scale
$\varepsilon \in \mathbb{R}$ for $T : X \to_L[\mathbb{K}] X$ if
$\overline{d}(\{n \in \mathbb{N} \mid \varepsilon \le \|T^n x - T^n y\|\}) = 1$ and
$\overline{d}(\{n \in \mathbb{N} \mid \|T^n x - T^n y\| < \delta\}) = 1$ for every $\delta > 0$. -/
def IsDistributionallyChaoticPairWith (T : X →L[𝕜] X) (ε : ℝ) (x y : X) : Prop :=
  upperNaturalDensity {n : ℕ | ε ≤ ‖(T ^ n) x - (T ^ n) y‖} = 1 ∧
    ∀ δ > 0, upperNaturalDensity {n : ℕ | ‖(T ^ n) x - (T ^ n) y‖ < δ} = 1

/-- Definitional equality for `Dynamics.IsDistributionallyChaoticPairWith`. -/
lemma isDistributionallyChaoticPairWith_def (T : X →L[𝕜] X) (ε : ℝ) (x y : X) :
    IsDistributionallyChaoticPairWith T ε x y =
      (upperNaturalDensity {n : ℕ | ε ≤ ‖(T ^ n) x - (T ^ n) y‖} = 1 ∧
        ∀ δ > 0, upperNaturalDensity {n : ℕ | ‖(T ^ n) x - (T ^ n) y‖ < δ} = 1) :=
  rfl

/-- Characterization of `Dynamics.IsDistributionallyChaoticPairWith` in terms of upper natural
density. -/
@[simp, grind =]
lemma isDistributionallyChaoticPairWith_iff {T : X →L[𝕜] X} {ε : ℝ} {x y : X} :
    IsDistributionallyChaoticPairWith T ε x y ↔
      upperNaturalDensity {n : ℕ | ε ≤ ‖(T ^ n) x - (T ^ n) y‖} = 1 ∧
        ∀ δ > 0, upperNaturalDensity {n : ℕ | ‖(T ^ n) x - (T ^ n) y‖ < δ} = 1 :=
  Iff.rfl

/-- At any positive scale $\varepsilon > 0$, no vector forms a distributionally chaotic pair with
itself. -/
lemma not_isDistributionallyChaoticPairWith_self (T : X →L[𝕜] X) {ε : ℝ} (hε : 0 < ε) (x : X) :
    ¬ IsDistributionallyChaoticPairWith T ε x x := by
  rintro ⟨h1, _⟩
  have hemp : {n : ℕ | ε ≤ ‖(T ^ n) x - (T ^ n) x‖} = ∅ := by ext n; simp [not_le_of_gt hε]
  rw [hemp, upperNaturalDensity_empty] at h1
  norm_num at h1

/-- Symmetry of `Dynamics.IsDistributionallyChaoticPairWith`. -/
lemma IsDistributionallyChaoticPairWith.symm {T : X →L[𝕜] X} {ε : ℝ} {x y : X}
    (h : IsDistributionallyChaoticPairWith T ε x y) :
    IsDistributionallyChaoticPairWith T ε y x := by
  simpa only [isDistributionallyChaoticPairWith_iff, norm_sub_rev] using h

/-- Commutativity of `Dynamics.IsDistributionallyChaoticPairWith`. -/
lemma isDistributionallyChaoticPairWith_comm (T : X →L[𝕜] X) (ε : ℝ) (x y : X) :
    IsDistributionallyChaoticPairWith T ε x y ↔ IsDistributionallyChaoticPairWith T ε y x :=
  ⟨IsDistributionallyChaoticPairWith.symm, IsDistributionallyChaoticPairWith.symm⟩

/-- By linearity, $(x, y)$ is a distributionally chaotic pair at scale $\varepsilon$ for $T$ if and
only if $(x - y, 0)$ is a distributionally chaotic pair at scale $\varepsilon$ for $T$. -/
lemma isDistributionallyChaoticPairWith_iff_sub_zero (T : X →L[𝕜] X) (ε : ℝ) (x y : X) :
    IsDistributionallyChaoticPairWith T ε x y ↔
      IsDistributionallyChaoticPairWith T ε (x - y) 0 := by
  simp only [isDistributionallyChaoticPairWith_iff, map_sub, map_zero, sub_zero]

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ on a seminormed space $X$ is
(uniformly) distributionally chaotic if there exist an uncountable set $\Gamma \subseteq X$ and a
scale $\varepsilon > 0$ such that every pair of distinct points in $\Gamma$ is a distributionally
chaotic pair at scale $\varepsilon$ for $T$. -/
def IsDistributionallyChaotic (T : X →L[𝕜] X) : Prop :=
  ∃ Γ : Set X, ∃ ε > 0, ¬ Γ.Countable ∧ Γ.Pairwise (IsDistributionallyChaoticPairWith T ε)

/-- Definitional equality for `Dynamics.IsDistributionallyChaotic`. -/
lemma isDistributionallyChaotic_def (T : X →L[𝕜] X) :
    IsDistributionallyChaotic T =
      (∃ Γ : Set X, ∃ ε > 0, ¬ Γ.Countable ∧ Γ.Pairwise (IsDistributionallyChaoticPairWith T ε)) :=
  rfl

/-- Characterization of `Dynamics.IsDistributionallyChaotic` via an uncountable scrambled set at a
positive scale. -/
@[simp, grind =]
lemma isDistributionallyChaotic_iff {T : X →L[𝕜] X} :
    IsDistributionallyChaotic T ↔
      ∃ Γ : Set X, ∃ ε > 0, ¬ Γ.Countable ∧ Γ.Pairwise (IsDistributionallyChaoticPairWith T ε) :=
  Iff.rfl

/-- Every distributionally chaotic pair $(x, y)$ at a positive scale $\varepsilon > 0$ is a
Li--Yorke pair for $T$. -/
theorem IsDistributionallyChaoticPairWith.isLiYorkePair {T : X →L[𝕜] X} {ε : ℝ} (hε : 0 < ε)
    {x y : X} (h : IsDistributionallyChaoticPairWith T ε x y) :
    IsLiYorkePair T x y := by
  obtain ⟨hbig, hsmall⟩ := isDistributionallyChaoticPairWith_iff.mp h
  rw [isLiYorkePair_iff]
  refine ⟨fun V hV ↦ ?_, Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
    have hdens : 0 < upperNaturalDensity ({n : ℕ | ‖(T ^ n) x - (T ^ n) y‖ < δ} \ {0}) := by
      rw [upperNaturalDensity_diff_finite _ (Set.finite_singleton 0), hsmall δ hδ]
      exact zero_lt_one
    obtain ⟨n, hnlt, hn0⟩ := (infinite_of_upperNaturalDensity_pos hdens).nonempty
    exact ⟨n, Nat.one_le_iff_ne_zero.mpr hn0, hball (by simpa [dist_zero_right] using hnlt)⟩
  · have hinf : {n : ℕ | ε ≤ ‖(T ^ n) x - (T ^ n) y‖}.Infinite :=
      infinite_of_upperNaturalDensity_pos (by linarith)
    refine Filter.frequently_atTop.mpr fun N ↦ ?_
    obtain ⟨n, hge, hnN⟩ := (hinf.sdiff (Set.finite_Iio N)).nonempty
    exact ⟨n, not_lt.mp hnN, fun hmem ↦ not_lt_of_ge hge (by simpa [dist_zero_right] using hmem)⟩

/-- Every uniformly distributionally chaotic continuous linear operator on a seminormed space is
Li--Yorke chaotic. -/
theorem IsDistributionallyChaotic.isLiYorkeChaotic {T : X →L[𝕜] X}
    (h : IsDistributionallyChaotic T) : IsLiYorkeChaotic T := by
  obtain ⟨Γ, ε, hε, hunc, hpair⟩ := isDistributionallyChaotic_iff.mp h
  exact isLiYorkeChaotic_iff.mpr ⟨Γ, hunc, fun _ hx _ hy hne ↦ (hpair hx hy hne).isLiYorkePair hε⟩

/-- A vector $x \in X$ in a seminormed space is distributionally irregular for
$T : X \to_L[\mathbb{K}] X$ if there exist subsets $A, B \subseteq \mathbb{N}$ of upper natural
density $1$ such that $\lim_{n \to \infty, n \in A} \|T^n x\| = 0$ and
$\lim_{n \to \infty, n \in B} \|T^n x\| = +\infty$. -/
def IsDistributionallyIrregularVector (T : X →L[𝕜] X) (x : X) : Prop :=
  ∃ A B : Set ℕ,
    upperNaturalDensity A = 1 ∧
      upperNaturalDensity B = 1 ∧
        Filter.Tendsto (fun n : ℕ ↦ ‖(T ^ n) x‖) (Filter.atTop ⊓ Filter.principal A) (nhds 0) ∧
          Filter.Tendsto (fun n : ℕ ↦ ‖(T ^ n) x‖) (Filter.atTop ⊓ Filter.principal B) Filter.atTop

/-- Definitional equality for `Dynamics.IsDistributionallyIrregularVector`. -/
lemma isDistributionallyIrregularVector_def (T : X →L[𝕜] X) (x : X) :
    IsDistributionallyIrregularVector T x =
      (∃ A B : Set ℕ,
        upperNaturalDensity A = 1 ∧
          upperNaturalDensity B = 1 ∧
            Filter.Tendsto (fun n : ℕ ↦ ‖(T ^ n) x‖) (Filter.atTop ⊓ Filter.principal A) (nhds 0) ∧
              Filter.Tendsto (fun n : ℕ ↦ ‖(T ^ n) x‖)
                (Filter.atTop ⊓ Filter.principal B) Filter.atTop) :=
  rfl

/-- Characterization of `Dynamics.IsDistributionallyIrregularVector` via unit-upper-density decay
and growth subsets. -/
@[simp, grind =]
lemma isDistributionallyIrregularVector_iff {T : X →L[𝕜] X} {x : X} :
    IsDistributionallyIrregularVector T x ↔
      ∃ A B : Set ℕ,
        upperNaturalDensity A = 1 ∧
          upperNaturalDensity B = 1 ∧
            Filter.Tendsto (fun n : ℕ ↦ ‖(T ^ n) x‖) (Filter.atTop ⊓ Filter.principal A) (nhds 0) ∧
              Filter.Tendsto (fun n : ℕ ↦ ‖(T ^ n) x‖)
                (Filter.atTop ⊓ Filter.principal B) Filter.atTop :=
  Iff.rfl

/-- Level-set characterization of distributionally irregular vectors: $x \in X$ is
distributionally irregular for $T : X \to_L[\mathbb{K}] X$ if and only if
$\overline{d}(\{n \in \mathbb{N} \mid \|T^n x\| < \tau\}) = 1$ for every $\tau > 0$ and
$\overline{d}(\{n \in \mathbb{N} \mid M \le \|T^n x\|\}) = 1$ for every $M \in \mathbb{R}$. -/
theorem isDistributionallyIrregularVector_iff_upperNaturalDensity (T : X →L[𝕜] X) (x : X) :
    IsDistributionallyIrregularVector T x ↔
      (∀ τ > 0, upperNaturalDensity {n : ℕ | ‖(T ^ n) x‖ < τ} = 1) ∧
        (∀ M : ℝ, upperNaturalDensity {n : ℕ | M ≤ ‖(T ^ n) x‖} = 1) := by
  rw [isDistributionallyIrregularVector_iff]
  refine ⟨fun ⟨A, B, hdA, hdB, hlimA, hlimB⟩ ↦
      ⟨fun τ hτ ↦ upperNaturalDensity_eq_one_of_eventually_inf_principal hdA ?_,
       fun M ↦ upperNaturalDensity_eq_one_of_eventually_inf_principal hdB
         (Filter.tendsto_atTop.mp hlimB M)⟩,
    fun ⟨hsmall, hlarge⟩ ↦ ?_⟩
  · filter_upwards [(Metric.tendsto_nhds.mp hlimA) τ hτ] with n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn
  · obtain ⟨A, hdA, hlimA⟩ :=
      exists_upperNaturalDensity_one_tendsto_zero_of_forall (fun _ ↦ norm_nonneg _) hsmall
    obtain ⟨B, hdB, hlimB⟩ := exists_upperNaturalDensity_one_tendsto_atTop_of_forall hlarge
    exact ⟨A, B, hdA, hdB, hlimA, hlimB⟩

/-- Symmetric single-scale characterization of distributionally irregular vectors: $x \in X$ is
distributionally irregular for $T : X \to_L[\mathbb{K}] X$ if and only if for every
$\varepsilon > 0$, both $\{n \in \mathbb{N} \mid \|T^n x\| < \varepsilon\}$ and
$\{n \in \mathbb{N} \mid \varepsilon⁻¹ < \|T^n x\|\}$ have upper natural density $1$. -/
theorem isDistributionallyIrregularVector_iff_inv_upperNaturalDensity (T : X →L[𝕜] X) (x : X) :
    IsDistributionallyIrregularVector T x ↔
      ∀ ε > 0, upperNaturalDensity {n : ℕ | ‖(T ^ n) x‖ < ε} = 1 ∧
        upperNaturalDensity {n : ℕ | ε⁻¹ < ‖(T ^ n) x‖} = 1 := by
  rw [isDistributionallyIrregularVector_iff_upperNaturalDensity]
  refine ⟨fun ⟨hsmall, hlarge⟩ ε hε ↦ ⟨hsmall ε hε, le_antisymm (upperNaturalDensity_le_one _) ?_⟩,
    fun h ↦ ⟨fun τ hτ ↦ (h τ hτ).1, fun M ↦ ?_⟩⟩
  · rw [← hlarge (ε⁻¹ + 1)]
    exact upperNaturalDensity_mono fun n (hn : ε⁻¹ + 1 ≤ ‖(T ^ n) x‖) ↦ by
      rw [Set.mem_ofPred_eq]; linarith
  · let r : ℝ := max M 1
    have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    refine le_antisymm (upperNaturalDensity_le_one _) ?_
    have hinv := (h r⁻¹ (inv_pos.mpr hr)).2
    rw [inv_inv] at hinv
    rw [← hinv]
    exact upperNaturalDensity_mono fun n (hn : r < ‖(T ^ n) x‖) ↦ le_trans (le_max_left M 1) hn.le

private lemma set_nontrivial_of_not_countable {α : Type*} {S : Set α} (h : ¬ S.Countable) :
    S.Nontrivial := by
  by_contra hsub
  exact h (Set.not_nontrivial_iff.mp hsub).countable

/-- Every uniformly distributionally chaotic continuous linear operator $T : X \to_L[\mathbb{K}] X$
admits a distributionally chaotic pair at some positive scale $\varepsilon > 0$. -/
theorem IsDistributionallyChaotic.exists_isDistributionallyChaoticPairWith {T : X →L[𝕜] X}
    (hT : IsDistributionallyChaotic T) :
    ∃ ε > 0, ∃ x y : X, IsDistributionallyChaoticPairWith T ε x y := by
  obtain ⟨Γ, ε, hε, hunc, hpair⟩ := isDistributionallyChaotic_iff.mp hT
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := set_nontrivial_of_not_countable hunc
  exact ⟨ε, hε, x₁, x₂, hpair hx₁ hx₂ hne⟩

/-- Every distributionally irregular vector for $T : X \to_L[\mathbb{K}] X$ is nonzero. -/
theorem IsDistributionallyIrregularVector.ne_zero {T : X →L[𝕜] X} {x : X}
    (hx : IsDistributionallyIrregularVector T x) : x ≠ 0 := by
  rintro rfl
  have h1 := ((isDistributionallyIrregularVector_iff_upperNaturalDensity T 0).mp hx).2 1
  have hemp : {n : ℕ | (1 : ℝ) ≤ ‖(T ^ n) (0 : X)‖} = ∅ := by ext n; simp
  rw [hemp, upperNaturalDensity_empty] at h1
  norm_num at h1

end DistributionalChaosSeminormed

section IrregularVectorNormedField
variable {𝕜 X : Type*} [NormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Any nonzero scalar multiple of a distributionally irregular vector is distributionally
irregular. -/
theorem IsDistributionallyIrregularVector.smul {T : X →L[𝕜] X} {x : X}
    (hx : IsDistributionallyIrregularVector T x) {c : 𝕜} (hc : c ≠ 0) :
    IsDistributionallyIrregularVector T (c • x) := by
  obtain ⟨A, B, hdA, hdB, hlimA, hlimB⟩ := isDistributionallyIrregularVector_iff.mp hx
  refine isDistributionallyIrregularVector_iff.mpr ⟨A, B, hdA, hdB, ?_, ?_⟩
  · simpa only [mul_zero] using (hlimA.const_mul ‖c‖).congr fun n ↦ by rw [map_smul, norm_smul]
  · exact (Filter.Tendsto.const_mul_atTop (norm_pos_iff.mpr hc) hlimB).congr fun n ↦ by
      rw [map_smul, norm_smul]

/-- For a distributionally irregular vector $x$, any two distinct scalar multiples $c_1 \cdot x$
and $c_2 \cdot x$ ($c_1 \ne c_2$ in $\mathbb{K}$) form a distributionally chaotic pair at every
scale $\varepsilon \in \mathbb{R}$. -/
theorem IsDistributionallyIrregularVector.isDistributionallyChaoticPairWith_smul
    {T : X →L[𝕜] X} {x : X} (hx : IsDistributionallyIrregularVector T x) (ε : ℝ)
    {c₁ c₂ : 𝕜} (hc : c₁ ≠ c₂) :
    IsDistributionallyChaoticPairWith T ε (c₁ • x) (c₂ • x) := by
  rw [isDistributionallyChaoticPairWith_iff_sub_zero, ← sub_smul]
  obtain ⟨hsmall, hlarge⟩ :=
    (isDistributionallyIrregularVector_iff_upperNaturalDensity T ((c₁ - c₂) • x)).mp
      (hx.smul (sub_ne_zero.mpr hc))
  simpa only [isDistributionallyChaoticPairWith_iff, map_zero, sub_zero] using ⟨hlarge ε, hsmall⟩

/-- Every pair of distinct vectors in the $1$-dimensional subspace $\mathbb{K} \cdot x$ spanned by
a distributionally irregular vector $x$ is distributionally chaotic at every scale
$\varepsilon \in \mathbb{R}$. -/
theorem IsDistributionallyIrregularVector.pairwise_span_isDistributionallyChaoticPairWith
    {T : X →L[𝕜] X} {x : X} (hx : IsDistributionallyIrregularVector T x) (ε : ℝ) :
    ((𝕜 ∙ x : Submodule 𝕜 X) : Set X).Pairwise (IsDistributionallyChaoticPairWith T ε) := by
  intro u hu v hv huv
  obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hv
  exact hx.isDistributionallyChaoticPairWith_smul ε fun hc ↦ huv (congrArg (· • x) hc)

end IrregularVectorNormedField

section IrregularVectorUncountable
variable {𝕜 X : Type*} [NormedField 𝕜] [Uncountable 𝕜] [SeminormedAddCommGroup X]
  [NormedSpace 𝕜 X]

namespace IsDistributionallyIrregularVector

/-- Over an uncountable normed field $\mathbb{K}$, the $1$-dimensional subspace
$\mathbb{K} \cdot x$ spanned by a distributionally irregular vector $x$ is uncountable. -/
theorem not_countable_span {T : X →L[𝕜] X} {x : X}
    (hx : IsDistributionallyIrregularVector T x) :
    ¬ ((𝕜 ∙ x : Submodule 𝕜 X) : Set X).Countable := by
  let S : Set X := (𝕜 ∙ x : Submodule 𝕜 X)
  have hinj : Function.Injective (fun c : 𝕜 ↦
      (⟨c • x, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩⟩ : S)) := fun c₁ c₂ h ↦ by
    by_contra hne
    have hc0 : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
    have hsub : (c₁ - c₂) • x = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact Subtype.ext_iff.mp h
    exact hx.ne_zero (by rw [← inv_smul_smul₀ hc0 x, hsub, smul_zero])
  intro (hcnt : S.Countable)
  have : Countable S := hcnt.to_subtype
  exact not_countable hinj.countable

/-- Over an uncountable normed field $\mathbb{K}$, if $T : X \to_L[\mathbb{K}] X$ admits a
distributionally irregular vector $x$ in a seminormed space $X$, then at every scale
$\varepsilon \in \mathbb{R}$ there exists an uncountable subset $\Gamma \subseteq X$ whose distinct
elements are pairwise distributionally chaotic at scale $\varepsilon$ for $T$. -/
theorem exists_uncountable_pairwise_isDistributionallyChaoticPairWith
    {T : X →L[𝕜] X} {x : X} (hx : IsDistributionallyIrregularVector T x) (ε : ℝ) :
    ∃ Γ : Set X, ¬ Γ.Countable ∧ Γ.Pairwise (IsDistributionallyChaoticPairWith T ε) :=
  ⟨(𝕜 ∙ x : Submodule 𝕜 X), hx.not_countable_span,
    hx.pairwise_span_isDistributionallyChaoticPairWith ε⟩

/-- Over an uncountable normed field $\mathbb{K}$, if $T : X \to_L[\mathbb{K}] X$ admits a
distributionally irregular vector in a seminormed space $X$, then $T$ is uniformly distributionally
chaotic. -/
theorem isDistributionallyChaotic {T : X →L[𝕜] X} {x : X}
    (hx : IsDistributionallyIrregularVector T x) :
    IsDistributionallyChaotic T :=
  let ⟨Γ, hunc, hpair⟩ := hx.exists_uncountable_pairwise_isDistributionallyChaoticPairWith 1
  isDistributionallyChaotic_iff.mpr ⟨Γ, 1, zero_lt_one, hunc, hpair⟩

end IsDistributionallyIrregularVector

end IrregularVectorUncountable

end Dynamics
