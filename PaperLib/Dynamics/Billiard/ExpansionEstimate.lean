module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Reciprocal Expansion Sums and the One-Step Expansion Estimate

This module formalizes finite and countable reciprocal expansion sums
(`Dynamics.reciprocalExpansionSum`, `Dynamics.tsumReciprocalExpansion`), short-curve sets and
suprema (`Dynamics.shortCurveSet`, `Dynamics.supOverShortCurves`), the Chernov–Markarian one-step
and $N$-step expansion estimate predicate `Dynamics.SatisfiesExpansionEstimate`, its frequent and
$\varepsilon$-$\delta$ characterizations, and the derivation of an $N$-step expansion estimate from
subexponential complexity and uniform hyperbolicity, following.

## Main declarations

- `Dynamics.reciprocalExpansionSum`, `Dynamics.tsumReciprocalExpansion`, `Dynamics.shortCurveSet`,
  `Dynamics.supOverShortCurves`: finite and countable reciprocal expansion sums and short-curve
  suprema.
- `Dynamics.SatisfiesExpansionEstimate`, `Dynamics.satisfiesExpansionEstimate_iff_frequently`,
  `Dynamics.satisfiesExpansionEstimate_iff_exists_lt_one`,
  `Dynamics.satisfiesExpansionEstimate_of_eventually_le`,
  `Dynamics.satisfiesExpansionEstimate_supOverShortCurves_of_complexity_bound`: the expansion
  estimate predicate, its filter and $\varepsilon$-$\delta$ equivalences, and the
  subexponential-complexity criterion on `Dynamics.supOverShortCurves`.
- `Dynamics.satisfiesExpansionEstimate_supOverShortCurves_abs`,
  `Dynamics.exists_satisfiesExpansionEstimate`, `Dynamics.exists_not_satisfiesExpansionEstimate`:
  non-vacuity and non-tautology witnesses on `ℝ`.
-/

@[expose] public section

namespace Dynamics

section ReciprocalExpansionSum

variable {ι : Type*}

/-- The finite reciprocal expansion sum $\sum_{i \in I} \Lambda(i)^{-1}$ over a finite index set
$I$ of connected components (or homogeneity components) with minimum expansion factors
$\Lambda : \iota \to \mathbb{R}$. -/
noncomputable def reciprocalExpansionSum (I : Finset ι) (Λ : ι → ℝ) : ℝ :=
  ∑ i ∈ I, (Λ i)⁻¹

/-- Definitional expansion of `Dynamics.reciprocalExpansionSum`. -/
lemma reciprocalExpansionSum_def (I : Finset ι) (Λ : ι → ℝ) :
    reciprocalExpansionSum I Λ = ∑ i ∈ I, (Λ i)⁻¹ :=
  rfl

/-- The reciprocal expansion sum over the empty index set vanishes. -/
@[simp, grind =]
lemma reciprocalExpansionSum_empty (Λ : ι → ℝ) :
    reciprocalExpansionSum ∅ Λ = 0 := by
  simp [reciprocalExpansionSum_def]

/-- The reciprocal expansion sum over a singleton `{a}` equals `(Λ a)⁻¹`. -/
@[simp, grind =]
lemma reciprocalExpansionSum_singleton (a : ι) (Λ : ι → ℝ) :
    reciprocalExpansionSum {a} Λ = (Λ a)⁻¹ := by
  simp [reciprocalExpansionSum_def]

/-- Inserting a fresh component $a \notin I$ adds $(\Lambda(a))^{-1}$ to
`Dynamics.reciprocalExpansionSum`. -/
lemma reciprocalExpansionSum_insert [DecidableEq ι] {a : ι} {I : Finset ι} (ha : a ∉ I)
    (Λ : ι → ℝ) :
    reciprocalExpansionSum (insert a I) Λ = (Λ a)⁻¹ + reciprocalExpansionSum I Λ := by
  simp [reciprocalExpansionSum_def, Finset.sum_insert ha]

/-- If every component expansion rate $\Lambda(i)$ on $I$ is non-negative, then
`Dynamics.reciprocalExpansionSum` is non-negative. -/
lemma reciprocalExpansionSum_nonneg {I : Finset ι} {Λ : ι → ℝ} (hΛ : ∀ i ∈ I, 0 ≤ Λ i) :
    0 ≤ reciprocalExpansionSum I Λ :=
  Finset.sum_nonneg fun i hi ↦ inv_nonneg.mpr (hΛ i hi)

/-- If every component $i \in I$ has expansion rate at least $\Lambda_{\min} > 0$, then
$\sum_{i \in I} \Lambda(i)^{-1} \le |I| \cdot \Lambda_{\min}^{-1}$. -/
lemma reciprocalExpansionSum_le_card_mul_inv {I : Finset ι} {Λ : ι → ℝ} {Λmin : ℝ}
    (hΛmin : 0 < Λmin) (hΛ : ∀ i ∈ I, Λmin ≤ Λ i) :
    reciprocalExpansionSum I Λ ≤ (I.card : ℝ) * Λmin⁻¹ := by
  rw [reciprocalExpansionSum_def]
  calc
    ∑ i ∈ I, (Λ i)⁻¹ ≤ ∑ _i ∈ I, Λmin⁻¹ :=
      Finset.sum_le_sum fun i hi ↦ inv_anti₀ hΛmin (hΛ i hi)
    _ = (I.card : ℝ) * Λmin⁻¹ := by
      simp [Finset.sum_const, nsmul_eq_mul]

/-- Under uniform $N$-step hyperbolicity $\Lambda(i) \ge c^{-1} \Lambda_*^N$ ($c > 0$,
$\Lambda_* > 0$) and complexity bound $|I| \le K$, `Dynamics.reciprocalExpansionSum` is bounded by
$K c (\Lambda_*^N)^{-1}$. -/
theorem reciprocalExpansionSum_le_of_hyperbolic {I : Finset ι} {Λ : ι → ℝ} {c Λstar K : ℝ}
    {N : ℕ} (hc : 0 < c) (hΛstar : 0 < Λstar) (hcard : (I.card : ℝ) ≤ K)
    (hΛ : ∀ i ∈ I, c⁻¹ * Λstar ^ N ≤ Λ i) :
    reciprocalExpansionSum I Λ ≤ K * c * (Λstar ^ N)⁻¹ := by
  have hmin_pos : 0 < c⁻¹ * Λstar ^ N := mul_pos (inv_pos.mpr hc) (pow_pos hΛstar N)
  have h1 := reciprocalExpansionSum_le_card_mul_inv hmin_pos hΛ
  have h2 : (c⁻¹ * Λstar ^ N)⁻¹ = c * (Λstar ^ N)⁻¹ := by
    rw [mul_inv_rev, inv_inv, mul_comm]
  rw [h2] at h1
  have hc_pow : 0 ≤ c * (Λstar ^ N)⁻¹ :=
    mul_nonneg (le_of_lt hc) (inv_nonneg.mpr (pow_nonneg (le_of_lt hΛstar) N))
  calc
    reciprocalExpansionSum I Λ ≤ (I.card : ℝ) * (c * (Λstar ^ N)⁻¹) := h1
    _ ≤ K * (c * (Λstar ^ N)⁻¹) := mul_le_mul_of_nonneg_right hcard hc_pow
    _ = K * c * (Λstar ^ N)⁻¹ := (mul_assoc K c (Λstar ^ N)⁻¹).symm

/-- The unconditional reciprocal expansion sum $\sum'_{i : \iota} \Lambda(i)^{-1}$ over an indexed
family of expansion rates $\Lambda : \iota \to \mathbb{R}$. -/
noncomputable def tsumReciprocalExpansion (Λ : ι → ℝ) : ℝ :=
  ∑' i : ι, (Λ i)⁻¹

/-- Evaluation formula for `Dynamics.tsumReciprocalExpansion`. -/
@[simp, grind =]
lemma tsumReciprocalExpansion_apply (Λ : ι → ℝ) :
    tsumReciprocalExpansion Λ = ∑' i : ι, (Λ i)⁻¹ :=
  rfl

/-- If every component expansion rate $\Lambda(i)$ is non-negative, then
`Dynamics.tsumReciprocalExpansion` is non-negative. -/
lemma tsumReciprocalExpansion_nonneg {Λ : ι → ℝ} (hΛ : ∀ i : ι, 0 ≤ Λ i) :
    0 ≤ tsumReciprocalExpansion Λ :=
  tsum_nonneg fun i ↦ inv_nonneg.mpr (hΛ i)

/-- On a finite index type $\iota$, `Dynamics.tsumReciprocalExpansion` coincides with
`Dynamics.reciprocalExpansionSum` over `Finset.univ`. -/
lemma tsumReciprocalExpansion_eq_reciprocalExpansionSum_univ [Fintype ι] (Λ : ι → ℝ) :
    tsumReciprocalExpansion Λ = reciprocalExpansionSum Finset.univ Λ := by
  rw [tsumReciprocalExpansion_apply, reciprocalExpansionSum_def, tsum_fintype]

/-- When all expansion rates $\Lambda(i)$ are non-negative and $(\Lambda(i)^{-1})_{i \in \iota}$
is summable, any finite `Dynamics.reciprocalExpansionSum` is bounded above by
`Dynamics.tsumReciprocalExpansion`. -/
lemma reciprocalExpansionSum_le_tsumReciprocalExpansion (I : Finset ι) {Λ : ι → ℝ}
    (hΛ : ∀ i : ι, 0 ≤ Λ i) (hsum : Summable (fun i : ι ↦ (Λ i)⁻¹)) :
    reciprocalExpansionSum I Λ ≤ tsumReciprocalExpansion Λ :=
  hsum.sum_le_tsum I fun i _ ↦ inv_nonneg.mpr (hΛ i)

end ReciprocalExpansionSum

section ShortCurveSupremum

variable {W : Type*}

/-- The set of unstable curves $w \in \mathcal{W}$ of length $\mathrm{len}(w) \le \delta$. -/
def shortCurveSet (len : W → ℝ) (δ : ℝ) : Set W :=
  {w : W | len w ≤ δ}

/-- Definitional expansion of `Dynamics.shortCurveSet`. -/
lemma shortCurveSet_def (len : W → ℝ) (δ : ℝ) :
    shortCurveSet len δ = {w : W | len w ≤ δ} :=
  rfl

/-- Membership characterization for `Dynamics.shortCurveSet`. -/
@[simp, grind =]
lemma mem_shortCurveSet_iff {len : W → ℝ} {δ : ℝ} {w : W} :
    w ∈ shortCurveSet len δ ↔ len w ≤ δ :=
  Iff.rfl

/-- Monotonicity of `Dynamics.shortCurveSet` in the length threshold $\delta$. -/
lemma shortCurveSet_mono (len : W → ℝ) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    shortCurveSet len δ₁ ⊆ shortCurveSet len δ₂ :=
  fun _ hw ↦ le_trans hw hδ

/-- Nonemptiness of `Dynamics.shortCurveSet` from existence of a curve of length $\le \delta$. -/
lemma shortCurveSet_nonempty_of_exists_le {len : W → ℝ} {δ : ℝ} (h : ∃ w : W, len w ≤ δ) :
    (shortCurveSet len δ).Nonempty :=
  h

/-- The supremum $\sup \{L(w) \mid \mathrm{len}(w) \le \delta\}$ of an expansion-sum functional
$L : \mathcal{W} \to \mathbb{R}$ over `Dynamics.shortCurveSet`, defined as `sSup` of the image
under $L$. -/
noncomputable def supOverShortCurves (len L : W → ℝ) (δ : ℝ) : ℝ :=
  sSup (L '' shortCurveSet len δ)

/-- Evaluation formula for `Dynamics.supOverShortCurves`. -/
@[simp, grind =]
lemma supOverShortCurves_apply (len L : W → ℝ) (δ : ℝ) :
    supOverShortCurves len L δ = sSup (L '' shortCurveSet len δ) :=
  rfl

/-- Upper bound criterion for `BddAbove` of the image of `Dynamics.shortCurveSet` under $L$. -/
lemma bddAbove_image_shortCurveSet_of_le {len L : W → ℝ} {δ B : ℝ}
    (hB : ∀ w : W, len w ≤ δ → L w ≤ B) :
    BddAbove (L '' shortCurveSet len δ) := by
  refine ⟨B, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact hB w hw

/-- Nonemptiness of the image of `Dynamics.shortCurveSet` under $L$. -/
lemma image_shortCurveSet_nonempty {len : W → ℝ} (L : W → ℝ) {δ : ℝ}
    (hne : (shortCurveSet len δ).Nonempty) :
    (L '' shortCurveSet len δ).Nonempty :=
  hne.image L

/-- Pointwise domination $L(w) \le \mathrm{supOverShortCurves}(\mathrm{len}, L, \delta)$ for any
curve of length $\mathrm{len}(w) \le \delta$ when $L$ is bounded above on
`Dynamics.shortCurveSet`. -/
lemma le_supOverShortCurves {len L : W → ℝ} {δ : ℝ} {w : W} (hw : len w ≤ δ)
    (hbdd : BddAbove (L '' shortCurveSet len δ)) :
    L w ≤ supOverShortCurves len L δ :=
  le_csSup hbdd ⟨w, hw, rfl⟩

/-- Least-upper-bound bound on `Dynamics.supOverShortCurves` when `Dynamics.shortCurveSet` is
nonempty and $L(w) \le B$ whenever $\mathrm{len}(w) \le \delta$. -/
lemma supOverShortCurves_le {len L : W → ℝ} {δ B : ℝ} (hne : (shortCurveSet len δ).Nonempty)
    (hB : ∀ w : W, len w ≤ δ → L w ≤ B) :
    supOverShortCurves len L δ ≤ B := by
  refine csSup_le (image_shortCurveSet_nonempty L hne) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact hB w hw

/-- Non-negativity of `Dynamics.supOverShortCurves` when `Dynamics.shortCurveSet` is nonempty and
$L$ is bounded above and non-negative on `Dynamics.shortCurveSet`. -/
lemma supOverShortCurves_nonneg {len L : W → ℝ} {δ : ℝ} (hne : (shortCurveSet len δ).Nonempty)
    (hbdd : BddAbove (L '' shortCurveSet len δ)) (h0 : ∀ w : W, len w ≤ δ → 0 ≤ L w) :
    0 ≤ supOverShortCurves len L δ := by
  obtain ⟨w, hw⟩ := hne
  exact le_trans (h0 w hw) (le_supOverShortCurves hw hbdd)

/-- Monotonicity of `Dynamics.supOverShortCurves` in $\delta_1 \le \delta_2$ when
`Dynamics.shortCurveSet` at $\delta_1$ is nonempty and $L$ is bounded above on
`Dynamics.shortCurveSet` at $\delta_2$. -/
lemma supOverShortCurves_mono {len L : W → ℝ} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (hne : (shortCurveSet len δ₁).Nonempty) (hbdd : BddAbove (L '' shortCurveSet len δ₂)) :
    supOverShortCurves len L δ₁ ≤ supOverShortCurves len L δ₂ :=
  csSup_le_csSup hbdd (image_shortCurveSet_nonempty L hne)
    (Set.image_mono (shortCurveSet_mono len hδ))

end ShortCurveSupremum

section ExpansionEstimateCriterion

open Filter
open scoped Topology

/-- A scale functional $L_{\mathrm{scale}} : \mathbb{R} \to \mathbb{R}$ satisfies the expansion
estimate if it is eventually bounded below and frequently bounded above along $\mathcal{N}_{>0}(0)$
and $\liminf_{\delta \to 0^+} L_{\mathrm{scale}}(\delta) < 1$. -/
def SatisfiesExpansionEstimate (Lscale : ℝ → ℝ) : Prop :=
  IsBoundedUnder (· ≥ ·) (𝓝[>] 0) Lscale ∧
    IsCoboundedUnder (· ≥ ·) (𝓝[>] 0) Lscale ∧
    Filter.liminf Lscale (𝓝[>] 0) < 1

/-- Definitional expansion of `Dynamics.SatisfiesExpansionEstimate`. -/
lemma satisfiesExpansionEstimate_def (Lscale : ℝ → ℝ) :
    SatisfiesExpansionEstimate Lscale =
      (IsBoundedUnder (· ≥ ·) (𝓝[>] 0) Lscale ∧
        IsCoboundedUnder (· ≥ ·) (𝓝[>] 0) Lscale ∧
        Filter.liminf Lscale (𝓝[>] 0) < 1) :=
  rfl

/-- Characterization of `Dynamics.SatisfiesExpansionEstimate`. -/
@[simp, grind =]
lemma satisfiesExpansionEstimate_iff (Lscale : ℝ → ℝ) :
    SatisfiesExpansionEstimate Lscale ↔
      IsBoundedUnder (· ≥ ·) (𝓝[>] 0) Lscale ∧
        IsCoboundedUnder (· ≥ ·) (𝓝[>] 0) Lscale ∧
        Filter.liminf Lscale (𝓝[>] 0) < 1 :=
  Iff.rfl

/-- Any scale functional $L_{\mathrm{scale}}$ that is non-negative on $(0, \infty)$ is bounded
below along $\mathcal{N}_{>0}(0)$. -/
lemma isBoundedUnder_ge_of_nonneg {Lscale : ℝ → ℝ} (h0 : ∀ δ > 0, 0 ≤ Lscale δ) :
    IsBoundedUnder (· ≥ ·) (𝓝[>] 0) Lscale := by
  refine isBoundedUnder_of_eventually_ge (a := 0) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ using h0 δ hδ

/-- Characterization of frequent upper bounds $L_{\mathrm{scale}}(\delta) \le \vartheta$ along
$\mathcal{N}_{>0}(0)$ in terms of open intervals $(0, \varepsilon)$. -/
lemma frequently_nhdsGT_zero_le_iff (Lscale : ℝ → ℝ) (ϑ : ℝ) :
    (∃ᶠ δ in 𝓝[>] (0 : ℝ), Lscale δ ≤ ϑ) ↔
      ∀ ε > 0, ∃ δ, 0 < δ ∧ δ < ε ∧ Lscale δ ≤ ϑ := by
  rw [Filter.frequently_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ, ⟨hδ0, hδε⟩, hδL⟩ := h (Ioo_mem_nhdsGT hε)
    exact ⟨δ, hδ0, hδε, hδL⟩
  · intro h U hU
    rw [mem_nhdsGT_iff_exists_Ioo_subset] at hU
    obtain ⟨ε, hε, hsub⟩ := hU
    obtain ⟨δ, hδ0, hδε, hδL⟩ := h ε hε
    exact ⟨δ, hsub ⟨hδ0, hδε⟩, hδL⟩

/-- For any scale functional $L_{\mathrm{scale}} : \mathbb{R} \to \mathbb{R}$ that is eventually
bounded below as $\delta \to 0^+$, `Dynamics.SatisfiesExpansionEstimate` holds if and only if there
exists $\vartheta < 1$ such that $L_{\mathrm{scale}}(\delta) \le \vartheta$ frequently along
$\mathcal{N}_{>0}(0)$. -/
theorem satisfiesExpansionEstimate_iff_frequently {Lscale : ℝ → ℝ}
    (hbdd : IsBoundedUnder (· ≥ ·) (𝓝[>] 0) Lscale) :
    SatisfiesExpansionEstimate Lscale ↔
      ∃ ϑ < 1, ∃ᶠ δ in 𝓝[>] (0 : ℝ), Lscale δ ≤ ϑ := by
  constructor
  · rintro ⟨_, hcob, hlt⟩
    obtain ⟨ϑ, hϑ1, hϑ2⟩ := exists_between hlt
    refine ⟨ϑ, hϑ2, ?_⟩
    exact (Filter.frequently_lt_of_liminf_lt hcob hϑ1).mono fun _ hδ ↦ le_of_lt hδ
  · rintro ⟨ϑ, hϑ, hfreq⟩
    have hcob : IsCoboundedUnder (· ≥ ·) (𝓝[>] 0) Lscale :=
      IsCoboundedUnder.of_frequently_le hfreq
    exact ⟨hbdd, hcob, lt_of_le_of_lt (Filter.liminf_le_of_frequently_le hfreq hbdd) hϑ⟩

/-- Explicit $\varepsilon$-$\delta$ characterization of `Dynamics.SatisfiesExpansionEstimate` for a
scale functional eventually bounded below as $\delta \to 0^+$. -/
theorem satisfiesExpansionEstimate_iff_exists_lt_one {Lscale : ℝ → ℝ}
    (hbdd : IsBoundedUnder (· ≥ ·) (𝓝[>] 0) Lscale) :
    SatisfiesExpansionEstimate Lscale ↔
      ∃ ϑ < 1, ∀ ε > 0, ∃ δ, 0 < δ ∧ δ < ε ∧ Lscale δ ≤ ϑ := by
  rw [satisfiesExpansionEstimate_iff_frequently hbdd]
  refine exists_congr fun ϑ ↦ and_congr_right fun _ ↦ ?_
  exact frequently_nhdsGT_zero_le_iff Lscale ϑ

/-- If $0 \le L_{\mathrm{scale}}(\delta) \le \vartheta < 1$ for all $\delta \in (0, \delta_0]$,
then $L_{\mathrm{scale}}$ satisfies `Dynamics.SatisfiesExpansionEstimate`. -/
theorem satisfiesExpansionEstimate_of_eventually_le {Lscale : ℝ → ℝ} {δ₀ ϑ : ℝ}
    (hδ₀ : 0 < δ₀) (hϑ : ϑ < 1) (h0 : ∀ δ, 0 < δ → δ ≤ δ₀ → 0 ≤ Lscale δ)
    (hle : ∀ δ, 0 < δ → δ ≤ δ₀ → Lscale δ ≤ ϑ) :
    SatisfiesExpansionEstimate Lscale := by
  have hbdd : IsBoundedUnder (· ≥ ·) (𝓝[>] 0) Lscale := by
    refine isBoundedUnder_of_eventually_ge (a := 0) ?_
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ using h0 δ hδ.1 (le_of_lt hδ.2)
  rw [satisfiesExpansionEstimate_iff_exists_lt_one hbdd]
  refine ⟨ϑ, hϑ, fun ε hε ↦ ?_⟩
  refine ⟨min δ₀ (ε / 2), lt_min hδ₀ (half_pos hε),
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε), ?_⟩
  exact hle _ (lt_min hδ₀ (half_pos hε)) (min_le_left _ _)

/-- Subexponential complexity and uniform hyperbolicity imply the $N$-step expansion estimate: if
for all $\delta \in (0, \delta_0]$ the short-curve set is nonempty and every curve $w$ of length
$\mathrm{len}(w) \le \delta_0$ satisfies $0 \le L_N(w) \le K_N c (\Lambda_*^N)^{-1} \le \vartheta <
1$, then $\mathrm{supOverShortCurves}(\mathrm{len}, L_N)$ satisfies
`Dynamics.SatisfiesExpansionEstimate`. -/
theorem satisfiesExpansionEstimate_supOverShortCurves_of_complexity_bound
    {W : Type*} {len LN : W → ℝ} {δ₀ KN c Λstar ϑ : ℝ} {N : ℕ}
    (hδ₀ : 0 < δ₀) (hϑ : ϑ < 1) (hK : KN * c * (Λstar ^ N)⁻¹ ≤ ϑ)
    (hne : ∀ δ, 0 < δ → δ ≤ δ₀ → (shortCurveSet len δ).Nonempty)
    (h0 : ∀ w : W, len w ≤ δ₀ → 0 ≤ LN w)
    (hLN : ∀ w : W, len w ≤ δ₀ → LN w ≤ KN * c * (Λstar ^ N)⁻¹) :
    SatisfiesExpansionEstimate (supOverShortCurves len LN) := by
  refine satisfiesExpansionEstimate_of_eventually_le hδ₀ hϑ ?_ ?_
  · intro δ hδ0 hδle
    have hbdd : BddAbove (LN '' shortCurveSet len δ) :=
      bddAbove_image_shortCurveSet_of_le fun w hw ↦ hLN w (le_trans hw hδle)
    exact supOverShortCurves_nonneg (hne δ hδ0 hδle) hbdd fun w hw ↦ h0 w (le_trans hw hδle)
  · intro δ hδ0 hδle
    exact le_trans (supOverShortCurves_le (hne δ hδ0 hδle)
      fun w hw ↦ hLN w (le_trans hw hδle)) hK

/-- The constant scale functional $\delta \mapsto 1/2$ satisfies
`Dynamics.SatisfiesExpansionEstimate`. -/
lemma satisfiesExpansionEstimate_const_half :
    SatisfiesExpansionEstimate (fun _ : ℝ ↦ (1 / 2 : ℝ)) :=
  satisfiesExpansionEstimate_of_eventually_le (δ₀ := 1) (ϑ := 1 / 2)
    zero_lt_one (by norm_num) (fun _ _ _ ↦ by norm_num) (fun _ _ _ ↦ le_rfl)

/-- The constant scale functional $\delta \mapsto 2$ does not satisfy
`Dynamics.SatisfiesExpansionEstimate`. -/
lemma not_satisfiesExpansionEstimate_const_two :
    ¬ SatisfiesExpansionEstimate (fun _ : ℝ ↦ (2 : ℝ)) := by
  intro h
  have hbdd : IsBoundedUnder (· ≥ ·) (𝓝[>] 0) (fun _ : ℝ ↦ (2 : ℝ)) :=
    isBoundedUnder_ge_of_nonneg fun _ _ ↦ by norm_num
  rw [satisfiesExpansionEstimate_iff_exists_lt_one hbdd] at h
  obtain ⟨ϑ, hϑ, hε⟩ := h
  obtain ⟨δ, _, _, hle⟩ := hε 1 zero_lt_one
  linarith

/-- Nonconstant short-curve supremum witness on `ℝ` satisfying
`Dynamics.SatisfiesExpansionEstimate` via
`Dynamics.satisfiesExpansionEstimate_supOverShortCurves_of_complexity_bound`. -/
lemma satisfiesExpansionEstimate_supOverShortCurves_abs :
    SatisfiesExpansionEstimate
      (supOverShortCurves (fun w : ℝ ↦ |w|) (fun w : ℝ ↦ (1 + |w|) / 3)) := by
  refine satisfiesExpansionEstimate_supOverShortCurves_of_complexity_bound
    (δ₀ := 1) (KN := 2) (c := 1) (Λstar := 3) (ϑ := 2 / 3) (N := 1)
    zero_lt_one (by norm_num) (by norm_num) ?_ ?_ ?_
  · intro δ hδ0 _
    exact ⟨0, by simp [le_of_lt hδ0]⟩
  · intro w _
    positivity
  · intro w hw
    linarith

/-- Positive witness: there exists a scale functional on `ℝ` satisfying
`Dynamics.SatisfiesExpansionEstimate`. -/
lemma exists_satisfiesExpansionEstimate :
    ∃ Lscale : ℝ → ℝ, SatisfiesExpansionEstimate Lscale :=
  ⟨fun _ ↦ 1 / 2, satisfiesExpansionEstimate_const_half⟩

/-- Negative witness: there exists a scale functional on `ℝ` not satisfying
`Dynamics.SatisfiesExpansionEstimate`. -/
lemma exists_not_satisfiesExpansionEstimate :
    ∃ Lscale : ℝ → ℝ, ¬ SatisfiesExpansionEstimate Lscale :=
  ⟨fun _ ↦ 2, not_satisfiesExpansionEstimate_const_two⟩

end ExpansionEstimateCriterion

end Dynamics
