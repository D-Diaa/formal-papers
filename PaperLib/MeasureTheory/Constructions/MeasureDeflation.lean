module

public import PaperLib.MeasureTheory.Constructions.MeasureGrafting

import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Real

/-!
# Generalized-Inverse Collapsing, Lebesgue-Measure-Preserving Deflation, and Rectangle Deflation

Building on `PaperLib.MeasureTheory.Constructions.MeasureGrafting`, this module formalizes the
generalized-inverse collapsing map, the Lebesgue-measure-preserving deflation map on the grafted
support locus, and two-dimensional Euclidean rectangle deflation coordinates:

- Generalized-inverse collapsing `MeasureTheory.measureCollapse` and deflation
  `MeasureTheory.measureDeflate`, $1$-Lipschitz regularity, inverse identities, translated-gap
  isometries, and atomless factorization $D = f \circ \kappa$.
- Open-interval surjectivity $(0, f(b)) \subseteq D(\widehat{L})$, endpoint attainment, closed
  deflation range $D(\widehat{L}) = [0, f(b)]$ in the atomless nonempty compact case, and Lebesgue
  measure preservation $D_*(\mathrm{Leb}|_{\widehat{L}}) = \mathrm{Leb}|_{(0, f(b))}$.
- Two-dimensional rectangle deflation `MeasureTheory.rectangleDeflate` onto
  $[0, f_{\mu, a}(b)] \times [0, f_{\nu, c}(d)]$.

## Main declarations

- `MeasureTheory.measureCollapse`, `MeasureTheory.measureDeflate`,
  `MeasureTheory.rectangleDeflate`: generalized-inverse collapsing map, one-dimensional deflation
  map, and two-dimensional rectangle deflation map.
- `MeasureTheory.lipschitzWith_measureCollapse`, `MeasureTheory.lipschitzWith_measureDeflate`,
  `MeasureTheory.measureCollapse_measureGraft`, `MeasureTheory.measureGraft_measureCollapse`,
  `MeasureTheory.bijOn_measureCollapse_translated_gap`,
  `MeasureTheory.measureDeflate_eq_on_translated_gap`,
  `MeasureTheory.measureDeflate_eq_intervalCDF_measureCollapse`: $1$-Lipschitz regularity, inverse
  identities, gap isometries, and atomless factorization.
- `MeasureTheory.Ioo_subset_image_measureDeflate_graftedSupport`,
  `MeasureTheory.image_measureDeflate_graftedSupport_eq_Icc`,
  `MeasureTheory.not_image_measureDeflate_graftedSupport_eq_Ioo`,
  `MeasureTheory.volume_preimage_measureDeflate_Icc_inter_graftedSupport`,
  `MeasureTheory.map_measureDeflate_volume_restrict_graftedSupport`,
  `MeasureTheory.measurePreserving_measureDeflate_graftedSupport`: deflation range and pushforward
  Lebesgue measure preservation on `MeasureTheory.graftedSupport`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section CollapseAndDeflate

/-- The generalized-inverse collapsing map $\kappa_{\mu, a, b} : \mathbb{R} \to \mathbb{R}$ defined
by $\kappa_{\mu, a, b}(y) := \sup \{x \in [a, b] \mid g_{\mu, a}(x) \le y\}$ for $a \le b$ and
$a \le y$, and clamped to $a$ otherwise. -/
noncomputable def measureCollapse (μ : Measure ℝ) (a b y : ℝ) : ℝ :=
  if a ≤ b ∧ a ≤ y then sSup {x : ℝ | x ∈ Icc a b ∧ measureGraft μ a x ≤ y} else a

/-- Pointwise evaluation formula for `MeasureTheory.measureCollapse`. -/
@[grind =]
lemma measureCollapse_apply (μ : Measure ℝ) (a b y : ℝ) :
    measureCollapse μ a b y =
      if a ≤ b ∧ a ≤ y then sSup {x : ℝ | x ∈ Icc a b ∧ measureGraft μ a x ≤ y} else a := rfl

/-- Definitional unfolding of `MeasureTheory.measureCollapse`. -/
lemma measureCollapse_def (μ : Measure ℝ) (a b : ℝ) :
    measureCollapse μ a b = fun y ↦
      if a ≤ b ∧ a ≤ y then sSup {x : ℝ | x ∈ Icc a b ∧ measureGraft μ a x ≤ y} else a := rfl

private lemma collapseSet_nonempty (μ : Measure ℝ) {a b y : ℝ} (hab : a ≤ b) (hay : a ≤ y) :
    {x : ℝ | x ∈ Icc a b ∧ measureGraft μ a x ≤ y}.Nonempty :=
  ⟨a, ⟨le_rfl, hab⟩, by simpa [measureGraft_self] using hay⟩

private lemma collapseSet_bddAbove (μ : Measure ℝ) (a b y : ℝ) :
    BddAbove {x : ℝ | x ∈ Icc a b ∧ measureGraft μ a x ≤ y} := ⟨b, fun _ hx ↦ hx.1.2⟩

/-- Clamping of `MeasureTheory.measureCollapse` to $a$ for $y < a$. -/
lemma measureCollapse_of_lt_left (μ : Measure ℝ) (a b : ℝ) {y : ℝ} (hy : y < a) :
    measureCollapse μ a b y = a := by
  rw [measureCollapse_apply, ite_eq_right_iff]; exact fun h ↦ (not_le.mpr hy h.2).elim

/-- Evaluation of `MeasureTheory.measureCollapse` at the left anchor $a$:
$\kappa_{\mu, a, b}(a) = a$. -/
@[simp, grind =]
lemma measureCollapse_left (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : ℝ) :
    measureCollapse μ a b a = a := by
  by_cases hab : a ≤ b
  · rw [measureCollapse_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hab, le_rfl⟩ h]
    refine le_antisymm (csSup_le (collapseSet_nonempty μ hab le_rfl) fun x hx ↦ ?_)
      (le_csSup (collapseSet_bddAbove μ a b a) ⟨⟨le_rfl, hab⟩, by simp⟩)
    by_contra hax
    exact ((measureGraft_self μ a ▸ strictMono_measureGraft μ a (not_le.mp hax)).trans_le
      hx.2).false
  · rw [measureCollapse_apply, ite_eq_right_iff.mpr fun h ↦ (hab h.1).elim]

/-- Clamping of `MeasureTheory.measureCollapse` to $b$ for $y \ge b + \mu_{\mathbb{R}}((a, b))$. -/
lemma measureCollapse_of_ge_right (μ : Measure ℝ) {a b y : ℝ} (hab : a ≤ b)
    (hy : b + intervalCDF μ a b ≤ y) :
    measureCollapse μ a b y = b := by
  have hay : a ≤ y := (hab.trans (le_add_of_nonneg_right (intervalCDF_nonneg μ a b))).trans hy
  rw [measureCollapse_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hab, hay⟩ h]
  refine le_antisymm (csSup_le (collapseSet_nonempty μ hab hay) fun _ hx ↦ hx.1.2)
    (le_csSup (collapseSet_bddAbove μ a b y) ⟨⟨hab, le_rfl⟩, ?_⟩)
  rwa [measureGraft_apply]

/-- For $a \le b$, `MeasureTheory.measureCollapse` takes values in $[a, b]$. -/
theorem measureCollapse_mem_Icc (μ : Measure ℝ) {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    measureCollapse μ a b y ∈ Icc a b := by
  by_cases hay : a ≤ y
  · rw [measureCollapse_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hab, hay⟩ h]
    exact ⟨le_csSup (collapseSet_bddAbove μ a b y) ⟨⟨le_rfl, hab⟩, by simpa using hay⟩,
      csSup_le (collapseSet_nonempty μ hab hay) fun _ hx ↦ hx.1.2⟩
  · rw [measureCollapse_of_lt_left μ a b (not_le.mp hay)]
    exact ⟨le_rfl, hab⟩

private lemma apply_sSup_le_of_tendsto_nhdsLT {F : ℝ → ℝ} {a b t : ℝ} (hab : a ≤ b)
    (ha : F a ≤ t) (htend : ∀ x, Tendsto F (𝓝[<] x) (𝓝 (F x))) :
    F (sSup {x : ℝ | x ∈ Icc a b ∧ F x ≤ t}) ≤ t := by
  set S := {x : ℝ | x ∈ Icc a b ∧ F x ≤ t}
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, hab⟩, ha⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ hx ↦ hx.1.2⟩
  set x₀ := sSup S
  have hx₀_ge : a ≤ x₀ := le_csSup hS_bdd ⟨⟨le_rfl, hab⟩, ha⟩
  rcases eq_or_lt_of_le hx₀_ge with h_eq | hax₀
  · rwa [← h_eq]
  · by_contra hgt
    have hlt_t : t < F x₀ := not_le.mp hgt
    have h_ev := (htend x₀).eventually (Ioi_mem_nhds hlt_t)
    rw [eventually_nhdsWithin_iff] at h_ev
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h_ev
    set x₁ := max a (x₀ - δ / 2)
    obtain ⟨z, hzS, hx₁_z⟩ := exists_lt_of_lt_csSup hS_ne (max_lt hax₀ (by linarith) : x₁ < x₀)
    rcases lt_or_eq_of_le (le_csSup hS_bdd hzS) with hzx₀ | rfl
    · have hdist : dist z x₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hzx₀)]
        linarith [le_max_right a (x₀ - δ / 2)]
      exact ((hball hdist hzx₀).trans_le hzS.2).false
    · exact (hlt_t.trans_le hzS.2).false

/-- Attainment of the supremum in `MeasureTheory.measureCollapse`: for $a \le b$ and $a \le y$,
$g_{\mu, a}(\kappa_{\mu, a, b}(y)) \le y$. -/
lemma measureGraft_measureCollapse_le (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b y : ℝ} (hab : a ≤ b) (hay : a ≤ y) :
    measureGraft μ a (measureCollapse μ a b y) ≤ y := by
  rw [measureCollapse_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hab, hay⟩ h]
  refine apply_sSup_le_of_tendsto_nhdsLT hab
    (by simpa only [measureGraft_self] using hay) fun x ↦ ?_
  rw [measureGraft_def]
  exact continuousAt_id.continuousWithinAt.add (tendsto_intervalCDF_nhdsLT μ a x)

/-- Galois connection characterization of `MeasureTheory.measureCollapse`: for $a \le b$, $a \le y$,
and $x \in [a, b]$, we have $x \le \kappa(y) \iff g(x) \le y$. -/
lemma le_measureCollapse_iff (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b x y : ℝ} (hab : a ≤ b) (hay : a ≤ y) (hx : x ∈ Icc a b) :
    x ≤ measureCollapse μ a b y ↔ measureGraft μ a x ≤ y := by
  refine ⟨fun hle ↦ ((strictMono_measureGraft μ a).monotone hle).trans
    (measureGraft_measureCollapse_le μ hab hay), fun hgy ↦ ?_⟩
  rw [measureCollapse_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hab, hay⟩ h]
  exact le_csSup (collapseSet_bddAbove μ a b y) ⟨hx, hgy⟩

/-- Strict Galois characterization $\kappa(y) < x \iff y < g(x)$ on $[a, b]$. -/
lemma measureCollapse_lt_iff (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b x y : ℝ} (hab : a ≤ b) (hay : a ≤ y) (hx : x ∈ Icc a b) :
    measureCollapse μ a b y < x ↔ y < measureGraft μ a x := by
  rw [← not_le, le_measureCollapse_iff μ hab hay hx, not_le]

/-- Upper right-limit bound: for $a \le b$ and $y \in [a, b + \mu_{\mathbb{R}}((a, b))]$,
$y \le \kappa(y) + \mu_{\mathbb{R}}((a, \kappa(y)])$. -/
lemma le_measureCollapse_add_measureReal_Ioc (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b y : ℝ} (hab : a ≤ b) (hy : y ∈ Icc a (b + intervalCDF μ a b)) :
    y ≤ measureCollapse μ a b y + μ.real (Ioc a (measureCollapse μ a b y)) := by
  set x₀ := measureCollapse μ a b y
  have hx₀ : x₀ ∈ Icc a b := measureCollapse_mem_Icc μ hab y
  rcases eq_or_lt_of_le hx₀.2 with h_eq | hlt_b
  · refine hy.2.trans ?_
    rw [h_eq, intervalCDF_apply]
    exact add_le_add_right (measureReal_mono Ioo_subset_Ioc_self) b
  · have h_tend : Tendsto (measureGraft μ a) (𝓝[>] x₀) (𝓝 (x₀ + μ.real (Ioc a x₀))) := by
      rw [measureGraft_def]
      exact Tendsto.add continuousWithinAt_id (tendsto_intervalCDF_nhdsGT μ a x₀)
    refine ge_of_tendsto h_tend ?_
    filter_upwards [Ioo_mem_nhdsGT hlt_b] with z hz
    exact ((measureCollapse_lt_iff μ hab hy.1 ⟨hx₀.1.trans hz.1.le, hz.2.le⟩).mp hz.1).le

/-- Monotonicity of `MeasureTheory.measureCollapse` on $\mathbb{R}$. -/
theorem monotone_measureCollapse (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : ℝ) :
    Monotone (measureCollapse μ a b) := by
  by_cases hab : a ≤ b
  · intro y₁ y₂ hy
    by_cases hay₁ : a ≤ y₁
    · rw [le_measureCollapse_iff μ hab (hay₁.trans hy) (measureCollapse_mem_Icc μ hab y₁)]
      exact (measureGraft_measureCollapse_le μ hab hay₁).trans hy
    · rw [measureCollapse_of_lt_left μ a b (not_le.mp hay₁)]
      exact (measureCollapse_mem_Icc μ hab y₂).1
  · intro _ _ _
    simp [measureCollapse_apply, hab]

/-- The one-dimensional deflation map $D_{\mu, a, b}(y) := y - \kappa_{\mu, a, b}(y)$. -/
noncomputable def measureDeflate (μ : Measure ℝ) (a b y : ℝ) : ℝ :=
  y - measureCollapse μ a b y

/-- Pointwise evaluation formula for `MeasureTheory.measureDeflate`. -/
@[grind =]
lemma measureDeflate_apply (μ : Measure ℝ) (a b y : ℝ) :
    measureDeflate μ a b y = y - measureCollapse μ a b y := rfl

/-- Definitional unfolding of `MeasureTheory.measureDeflate`. -/
lemma measureDeflate_def (μ : Measure ℝ) (a b : ℝ) :
    measureDeflate μ a b = fun y ↦ y - measureCollapse μ a b y := rfl

/-- Evaluation of `MeasureTheory.measureDeflate` at the left anchor $a$:
$D_{\mu, a, b}(a) = 0$. -/
@[simp, grind =]
lemma measureDeflate_left (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : ℝ) :
    measureDeflate μ a b a = 0 := by
  rw [measureDeflate_apply, measureCollapse_left, sub_self]

/-- Key increment inequality: for any $y_1 \le y_2$, $\kappa(y_2) - \kappa(y_1) \le y_2 - y_1$. -/
lemma measureCollapse_sub_le_sub (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : ℝ)
    {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    measureCollapse μ a b y₂ - measureCollapse μ a b y₁ ≤ y₂ - y₁ := by
  by_cases hab : a ≤ b
  · by_cases hay₂ : a ≤ y₂
    · by_cases hay₁ : a ≤ y₁
      · set x₁ := measureCollapse μ a b y₁
        set x₂ := measureCollapse μ a b y₂
        rcases eq_or_lt_of_le (monotone_measureCollapse μ a b hy) with h_eq | hlt
        · linarith
        · have hx₁_icc : x₁ ∈ Icc a b := measureCollapse_mem_Icc μ hab y₁
          have hx₂_icc : x₂ ∈ Icc a b := measureCollapse_mem_Icc μ hab y₂
          have h_g₂ : x₂ + intervalCDF μ a x₂ ≤ y₂ := by
            simpa only [measureGraft_apply] using measureGraft_measureCollapse_le μ hab hay₂
          have h_y₁_le : y₁ ≤ x₁ + intervalCDF μ a x₂ := by
            by_contra h_not
            set z := min x₂ ((x₁ + (y₁ - intervalCDF μ a x₂)) / 2)
            have hz_gt : x₁ < z := lt_min hlt (by linarith)
            have hz_le : z ≤ x₂ := min_le_left _ _
            have hz_icc : z ∈ Icc a b := ⟨hx₁_icc.1.trans hz_gt.le, hz_le.trans hx₂_icc.2⟩
            have hy₁_lt : y₁ < z + intervalCDF μ a z := by
              simpa only [measureGraft_apply] using
                (measureCollapse_lt_iff μ hab hay₁ hz_icc).mp hz_gt
            linarith [monotone_intervalCDF μ a hz_le,
              min_le_right x₂ ((x₁ + (y₁ - intervalCDF μ a x₂)) / 2)]
          linarith
      · have h_eq₁ : measureCollapse μ a b y₁ = a :=
          measureCollapse_of_lt_left μ a b (not_le.mp hay₁)
        have h_g₂ : measureCollapse μ a b y₂ + intervalCDF μ a (measureCollapse μ a b y₂) ≤ y₂ := by
          simpa only [measureGraft_apply] using measureGraft_measureCollapse_le μ hab hay₂
        linarith [intervalCDF_nonneg μ a (measureCollapse μ a b y₂), not_le.mp hay₁]
    · rw [measureCollapse_of_lt_left μ a b (not_le.mp hay₂),
        measureCollapse_of_lt_left μ a b (hy.trans_lt (not_le.mp hay₂)), sub_self]
      linarith
  · simp [measureCollapse_apply, hab]
    linarith

private lemma lipschitzWith_one_of_monotone_sub_le {f : ℝ → ℝ} (hmono : Monotone f)
    (hsub : ∀ {y₁ y₂ : ℝ}, y₁ ≤ y₂ → f y₂ - f y₁ ≤ y₂ - y₁) :
    LipschitzWith 1 f := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  wlog hy : y₁ ≤ y₂ generalizing y₁ y₂
  · simpa [dist_comm] using this y₂ y₁ (le_of_not_ge hy)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rw [abs_of_nonpos (sub_nonpos.mpr (hmono hy)), abs_of_nonpos (sub_nonpos.mpr hy)]
  linarith [hsub hy]

/-- The collapsing map `MeasureTheory.measureCollapse` is globally $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_measureCollapse (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : ℝ) :
    LipschitzWith 1 (measureCollapse μ a b) :=
  lipschitzWith_one_of_monotone_sub_le (monotone_measureCollapse μ a b)
    (measureCollapse_sub_le_sub μ a b)

/-- Global continuity of `MeasureTheory.measureCollapse` on $\mathbb{R}$. -/
lemma continuous_measureCollapse (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : ℝ) :
    Continuous (measureCollapse μ a b) := (lipschitzWith_measureCollapse μ a b).continuous

/-- Monotonicity of `MeasureTheory.measureDeflate` on $\mathbb{R}$. -/
theorem monotone_measureDeflate (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : ℝ) :
    Monotone (measureDeflate μ a b) := fun _ _ hy ↦ by
  simp only [measureDeflate_apply]; linarith [measureCollapse_sub_le_sub μ a b hy]

/-- The deflation map `MeasureTheory.measureDeflate` is globally $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_measureDeflate (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : ℝ) :
    LipschitzWith 1 (measureDeflate μ a b) :=
  lipschitzWith_one_of_monotone_sub_le (monotone_measureDeflate μ a b) fun hy ↦ by
    simp only [measureDeflate_apply]; linarith [monotone_measureCollapse μ a b hy]

/-- Global continuity of `MeasureTheory.measureDeflate` on $\mathbb{R}$. -/
lemma continuous_measureDeflate (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : ℝ) :
    Continuous (measureDeflate μ a b) := (lipschitzWith_measureDeflate μ a b).continuous

/-- Left-inverse property on $[a, b]$: for $x \in [a, b]$, $\kappa(g_{\mu, a}(x)) = x$. -/
@[simp, grind =]
theorem measureCollapse_measureGraft (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b x : ℝ} (hx : x ∈ Icc a b) :
    measureCollapse μ a b (measureGraft μ a x) = x := by
  have hab : a ≤ b := hx.1.trans hx.2
  have hay : a ≤ measureGraft μ a x := hx.1.trans (le_measureGraft μ a x)
  refine le_antisymm ?_ ((le_measureCollapse_iff μ hab hay hx).mpr le_rfl)
  by_contra hlt_not
  exact (strictMono_measureGraft μ a (not_le.mp hlt_not)).not_ge
    (measureGraft_measureCollapse_le μ hab hay)

/-- Composition of `MeasureTheory.measureDeflate` with `MeasureTheory.measureGraft` on $[a, b]$
recovers `MeasureTheory.intervalCDF`: $D_{\mu, a, b}(g_{\mu, a}(x)) = f_{\mu, a}(x)$. -/
@[simp, grind =]
lemma measureDeflate_measureGraft (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b x : ℝ} (hx : x ∈ Icc a b) :
    measureDeflate μ a b (measureGraft μ a x) = intervalCDF μ a x := by
  rw [measureDeflate_apply, measureCollapse_measureGraft μ hx, measureGraft_apply,
    add_sub_cancel_left]

/-- For any point $x \in (a, b) \setminus L$, $\kappa(g_{\mu, a}(x)) = x$. -/
theorem measureCollapse_measureGraft_of_notMem (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b x : ℝ} {L : Set ℝ} (hx : x ∈ Ioo a b \ L) :
    measureCollapse μ a b (measureGraft μ a x) = x :=
  measureCollapse_measureGraft μ (Ioo_subset_Icc_self hx.1)

/-- Right-inverse property in the atomless case: for $a \le b$ and
$y \in [a, b + \mu_{\mathbb{R}}((a, b))]$, $g_{\mu, a}(\kappa_{\mu, a, b}(y)) = y$. -/
theorem measureGraft_measureCollapse (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {a b y : ℝ} (hab : a ≤ b) (hy : y ∈ Icc a (b + intervalCDF μ a b)) :
    measureGraft μ a (measureCollapse μ a b y) = y := by
  refine le_antisymm (measureGraft_measureCollapse_le μ hab hy.1) ?_
  refine (le_measureCollapse_add_measureReal_Ioc μ hab hy).trans ?_
  rw [measureGraft_apply, intervalCDF_apply, Measure.real, Measure.real,
    measure_congr (Ioo_ae_eq_Ioc' (measure_singleton _))]

/-- In the atomless case with $a < b$, `MeasureTheory.measureCollapse` maps
$(a, b + \mu_{\mathbb{R}}((a, b)))$ into $(a, b)$. -/
theorem measureCollapse_mem_Ioo_of_noAtoms (μ : Measure ℝ) [IsFiniteMeasure μ]
    [NullSingletonClass μ] {a b y : ℝ} (hab : a < b)
    (hy : y ∈ Ioo a (b + intervalCDF μ a b)) :
    measureCollapse μ a b y ∈ Ioo a b := by
  have hx_icc := measureCollapse_mem_Icc μ hab.le y
  have hgy := measureGraft_measureCollapse μ hab.le (Ioo_subset_Icc_self hy)
  refine ⟨lt_of_le_of_ne hx_icc.1 fun h_eq ↦ ?_, lt_of_le_of_ne hx_icc.2 fun h_eq ↦ ?_⟩
  · exact hy.1.ne (by rwa [← h_eq, measureGraft_self] at hgy)
  · exact hy.2.ne' (by rwa [h_eq, measureGraft_apply] at hgy)

/-- In the atomless case with $a < b$, `MeasureTheory.measureCollapse` restricts to a bijection
from $(a, b + \mu_{\mathbb{R}}((a, b)))$ onto $(a, b)$ inverse to `MeasureTheory.measureGraft`. -/
theorem bijOn_measureCollapse_Ioo_of_noAtoms (μ : Measure ℝ) [IsFiniteMeasure μ]
    [NullSingletonClass μ] {a b : ℝ} (hab : a < b) :
    BijOn (measureCollapse μ a b) (Ioo a (b + intervalCDF μ a b)) (Ioo a b) := by
  refine ⟨fun _ hy ↦ measureCollapse_mem_Ioo_of_noAtoms μ hab hy, ?_, fun x hx ↦
    ⟨measureGraft μ a x, measureGraft_mem_Ioo μ hx,
      measureCollapse_measureGraft μ (Ioo_subset_Icc_self hx)⟩⟩
  intro y₁ hy₁ y₂ hy₂ h_eq
  calc
    y₁ = measureGraft μ a (measureCollapse μ a b y₁) :=
          (measureGraft_measureCollapse μ hab.le (Ioo_subset_Icc_self hy₁)).symm
    _ = measureGraft μ a (measureCollapse μ a b y₂) := congrArg (measureGraft μ a) h_eq
    _ = y₂ := measureGraft_measureCollapse μ hab.le (Ioo_subset_Icc_self hy₂)

/-- On any translated open gap $(u + f(v), v + f(v))$ with $(u, v) \subseteq (a, b) \setminus L$,
$\kappa(y) = y - f(v)$. -/
theorem measureCollapse_eq_sub_on_translated_gap (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} {L : Set ℝ} (hμL : μ (Ioo a b \ L) = 0)
    {u v : ℝ} (huv : u < v) (huv_sub : Ioo u v ⊆ Ioo a b \ L) {y : ℝ}
    (hy : y ∈ Ioo (u + intervalCDF μ a v) (v + intervalCDF μ a v)) :
    measureCollapse μ a b y = y - intervalCDF μ a v := by
  rw [← image_measureGraft_Ioo_disjoint μ hμL huv huv_sub] at hy
  obtain ⟨x, hx_uv, rfl⟩ := hy
  have hx_eq : intervalCDF μ a x = intervalCDF μ a v :=
    intervalCDF_eq_of_Ioo_subset_compl μ hμL huv_sub (Ioo_subset_Ioc_self hx_uv)
      (right_mem_Ioc.mpr huv)
  rw [measureCollapse_measureGraft μ (Ioo_subset_Icc_self (huv_sub hx_uv).1),
    measureGraft_apply, hx_eq, add_sub_cancel_right]

/-- `MeasureTheory.measureCollapse` preserves pairwise distances on every translated open gap
$(u + f(v), v + f(v))$ with $(u, v) \subseteq (a, b) \setminus L$. -/
theorem dist_measureCollapse_eq_on_translated_gap (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} {L : Set ℝ} (hμL : μ (Ioo a b \ L) = 0)
    {u v : ℝ} (huv : u < v) (huv_sub : Ioo u v ⊆ Ioo a b \ L)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Ioo (u + intervalCDF μ a v) (v + intervalCDF μ a v))
    (hy₂ : y₂ ∈ Ioo (u + intervalCDF μ a v) (v + intervalCDF μ a v)) :
    dist (measureCollapse μ a b y₁) (measureCollapse μ a b y₂) = dist y₁ y₂ := by
  simp only [Real.dist_eq, measureCollapse_eq_sub_on_translated_gap μ hμL huv huv_sub hy₁,
    measureCollapse_eq_sub_on_translated_gap μ hμL huv huv_sub hy₂, sub_sub_sub_cancel_right]

/-- `MeasureTheory.measureCollapse` maps every translated open gap $(u + f(v), v + f(v))$ onto
$(u, v)$. -/
theorem measureCollapse_image_Ioo_disjoint (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} {L : Set ℝ} (hμL : μ (Ioo a b \ L) = 0)
    {u v : ℝ} (huv : u < v) (huv_sub : Ioo u v ⊆ Ioo a b \ L) :
    measureCollapse μ a b '' Ioo (u + intervalCDF μ a v) (v + intervalCDF μ a v) = Ioo u v := by
  rw [← image_measureGraft_Ioo_disjoint μ hμL huv huv_sub, ← image_comp]
  refine (image_congr (g := id) fun x hx ↦ ?_).trans (image_id _)
  exact measureCollapse_measureGraft μ (Ioo_subset_Icc_self (huv_sub hx).1)

/-- `MeasureTheory.measureCollapse` restricts to a bijection from any translated open gap
$(u + f(v), v + f(v))$ onto $(u, v)$. -/
theorem bijOn_measureCollapse_translated_gap (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} {L : Set ℝ} (hμL : μ (Ioo a b \ L) = 0)
    {u v : ℝ} (huv : u < v) (huv_sub : Ioo u v ⊆ Ioo a b \ L) :
    BijOn (measureCollapse μ a b)
      (Ioo (u + intervalCDF μ a v) (v + intervalCDF μ a v)) (Ioo u v) := by
  refine ⟨image_subset_iff.mp (measureCollapse_image_Ioo_disjoint μ hμL huv huv_sub).le,
    fun y₁ hy₁ y₂ hy₂ h_eq ↦ ?_,
    (measureCollapse_image_Ioo_disjoint μ hμL huv huv_sub).ge⟩
  rw [measureCollapse_eq_sub_on_translated_gap μ hμL huv huv_sub hy₁,
    measureCollapse_eq_sub_on_translated_gap μ hμL huv huv_sub hy₂] at h_eq
  linarith

/-- Left-endpoint form of gap-collapsing when $\mu(\{u\}) = 0$: `MeasureTheory.measureCollapse`
maps $(u + f(u), v + f(u))$ onto $(u, v)$. -/
theorem measureCollapse_image_Ioo_eq (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} {L : Set ℝ} (hμL : μ (Ioo a b \ L) = 0)
    {u v : ℝ} (huv : u < v) (huv_sub : Ioo u v ⊆ Ioo a b \ L) (hu0 : μ {u} = 0) :
    measureCollapse μ a b '' Ioo (u + intervalCDF μ a u) (v + intervalCDF μ a u) = Ioo u v := by
  rw [← image_measureGraft_Ioo_eq μ hμL huv huv_sub hu0, ← image_comp]
  refine (image_congr (g := id) fun x hx ↦ ?_).trans (image_id _)
  exact measureCollapse_measureGraft μ (Ioo_subset_Icc_self (huv_sub hx).1)

/-- Left-endpoint form of gap bijectivity when $\mu(\{u\}) = 0$. -/
theorem bijOn_measureCollapse_translated_gap_left (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} {L : Set ℝ} (hμL : μ (Ioo a b \ L) = 0)
    {u v : ℝ} (huv : u < v) (huv_sub : Ioo u v ⊆ Ioo a b \ L) (hu0 : μ {u} = 0) :
    BijOn (measureCollapse μ a b)
      (Ioo (u + intervalCDF μ a u) (v + intervalCDF μ a u)) (Ioo u v) := by
  have hau : a ≤ u := ((Ioo_subset_Ioo_iff huv).mp (huv_sub.trans sdiff_subset)).1
  have hvu := intervalCDF_eq_of_measure_Ioo_zero μ hau ⟨huv.le, le_rfl⟩
    (measure_mono_null huv_sub hμL) fun _ _ ↦ hu0
  exact hvu ▸ bijOn_measureCollapse_translated_gap μ hμL huv huv_sub

/-- On any translated open gap $(u + f(v), v + f(v))$ with $(u, v) \subseteq (a, b) \setminus L$,
the deflation map $D(y)$ equals the constant $f(v) = \mu_{\mathbb{R}}((a, v))$. -/
theorem measureDeflate_eq_on_translated_gap (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} {L : Set ℝ} (hμL : μ (Ioo a b \ L) = 0)
    {u v : ℝ} (huv : u < v) (huv_sub : Ioo u v ⊆ Ioo a b \ L) {y : ℝ}
    (hy : y ∈ Ioo (u + intervalCDF μ a v) (v + intervalCDF μ a v)) :
    measureDeflate μ a b y = intervalCDF μ a v := by
  rw [measureDeflate_apply, measureCollapse_eq_sub_on_translated_gap μ hμL huv huv_sub hy,
    sub_sub_cancel]

/-- Left-endpoint form of deflation constancy on translated gaps when $\mu(\{u\}) = 0$. -/
theorem measureDeflate_eq_on_translated_gap_left (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} {L : Set ℝ} (hμL : μ (Ioo a b \ L) = 0)
    {u v : ℝ} (huv : u < v) (huv_sub : Ioo u v ⊆ Ioo a b \ L) (hu0 : μ {u} = 0) {y : ℝ}
    (hy : y ∈ Ioo (u + intervalCDF μ a u) (v + intervalCDF μ a u)) :
    measureDeflate μ a b y = intervalCDF μ a u := by
  have hau : a ≤ u := ((Ioo_subset_Ioo_iff huv).mp (huv_sub.trans sdiff_subset)).1
  have hvu := intervalCDF_eq_of_measure_Ioo_zero μ hau ⟨huv.le, le_rfl⟩
    (measure_mono_null huv_sub hμL) fun _ _ ↦ hu0
  rw [← hvu] at hy ⊢; exact measureDeflate_eq_on_translated_gap μ hμL huv huv_sub hy

/-- Lower cumulative-mass bound $f_{\mu, a}(\kappa_{\mu, a, b}(y)) \le D_{\mu, a, b}(y)$. -/
lemma intervalCDF_measureCollapse_le_measureDeflate (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b y : ℝ} (hab : a ≤ b) (hay : a ≤ y) :
    intervalCDF μ a (measureCollapse μ a b y) ≤ measureDeflate μ a b y := by
  linarith [measureGraft_apply μ a (measureCollapse μ a b y) ▸
    measureGraft_measureCollapse_le μ hab hay, measureDeflate_apply μ a b y]

/-- Upper right-limit bound $D_{\mu, a, b}(y) \le \mu_{\mathbb{R}}((a, \kappa_{\mu, a, b}(y)])$. -/
lemma measureDeflate_le_measureReal_Ioc_measureCollapse (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b y : ℝ} (hab : a ≤ b) (hy : y ∈ Icc a (b + intervalCDF μ a b)) :
    measureDeflate μ a b y ≤ μ.real (Ioc a (measureCollapse μ a b y)) := by
  linarith [le_measureCollapse_add_measureReal_Ioc μ hab hy, measureDeflate_apply μ a b y]

/-- Right-endpoint evaluation $D_{\mu, a, b}(b + f_{\mu, a}(b)) = f_{\mu, a}(b)$ for $a \le b$. -/
lemma measureDeflate_right (μ : Measure ℝ) {a b : ℝ} (hab : a ≤ b) :
    measureDeflate μ a b (b + intervalCDF μ a b) = intervalCDF μ a b := by
  rw [measureDeflate_apply, measureCollapse_of_ge_right μ hab le_rfl, add_sub_cancel_left]

/-- Range inclusion $D_{\mu, a, b}(y) \in [0, f_{\mu, a}(b)]$ for $y \in [a, b + f_{\mu, a}(b)]$. -/
lemma measureDeflate_mem_Icc (μ : Measure ℝ) [IsFiniteMeasure μ] {a b y : ℝ} (hab : a ≤ b)
    (hy : y ∈ Icc a (b + intervalCDF μ a b)) :
    measureDeflate μ a b y ∈ Icc 0 (intervalCDF μ a b) :=
  ⟨by simpa only [measureDeflate_left] using monotone_measureDeflate μ a b hy.1,
    by simpa only [measureDeflate_right μ hab] using monotone_measureDeflate μ a b hy.2⟩

/-- Atomless factorization $D(y) = f(\kappa(y))$ for all $y \in [a, b + \mu_{\mathbb{R}}((a, b))]$
when $\mu$ has no atoms. -/
theorem measureDeflate_eq_intervalCDF_measureCollapse (μ : Measure ℝ) [IsFiniteMeasure μ]
    [NullSingletonClass μ] {a b y : ℝ} (hab : a ≤ b)
    (hy : y ∈ Icc a (b + intervalCDF μ a b)) :
    measureDeflate μ a b y = intervalCDF μ a (measureCollapse μ a b y) := by
  refine le_antisymm ?_ (intervalCDF_measureCollapse_le_measureDeflate μ hab hy.1)
  refine (measureDeflate_le_measureReal_Ioc_measureCollapse μ hab hy).trans ?_
  rw [intervalCDF_apply, Measure.real, Measure.real,
    measure_congr (Ioo_ae_eq_Ioc' (measure_singleton _))]

end CollapseAndDeflate

section DeflateSurjectionAndMeasurePreserving

private noncomputable def deflateSection (μ : Measure ℝ) (a b t : ℝ) : ℝ :=
  sSup {x : ℝ | x ∈ Icc a b ∧ intervalCDF μ a x ≤ t} + t

private lemma deflateSection_mem_graftedSupport_and_eq (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} {L : Set ℝ} (hL : IsClosed L) (hμL : μ (Ioo a b \ L) = 0) {t : ℝ}
    (ht : t ∈ Ioo 0 (intervalCDF μ a b)) :
    deflateSection μ a b t ∈ graftedSupport μ a b L ∧
      measureDeflate μ a b (deflateSection μ a b t) = t := by
  have hab : a < b := lt_of_not_ge fun hba ↦ by linarith [intervalCDF_of_le μ hba, ht.1, ht.2]
  set S := {x : ℝ | x ∈ Icc a b ∧ intervalCDF μ a x ≤ t}
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, hab.le⟩, by simpa [intervalCDF_self] using ht.1.le⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ hx ↦ hx.1.2⟩
  set x₀ := sSup S
  have hx₀_icc : x₀ ∈ Icc a b :=
    ⟨le_csSup hS_bdd ⟨⟨le_rfl, hab.le⟩, by simpa [intervalCDF_self] using ht.1.le⟩,
      csSup_le hS_ne fun _ hx ↦ hx.1.2⟩
  have hfx₀_le : intervalCDF μ a x₀ ≤ t :=
    apply_sSup_le_of_tendsto_nhdsLT hab.le (by simpa only [intervalCDF_self] using ht.1.le)
      (tendsto_intervalCDF_nhdsLT μ a)
  have hy_ioo : x₀ + t ∈ Ioo a (b + intervalCDF μ a b) :=
    ⟨by linarith [hx₀_icc.1, ht.1], by linarith [hx₀_icc.2, ht.2]⟩
  have hκ_eq : measureCollapse μ a b (x₀ + t) = x₀ := by
    have hay : a ≤ x₀ + t := hy_ioo.1.le
    have hge : x₀ ≤ measureCollapse μ a b (x₀ + t) := by
      rw [le_measureCollapse_iff μ hab.le hay hx₀_icc, measureGraft_apply]
      linarith
    refine le_antisymm ?_ hge
    by_contra hlt_not
    set z := measureCollapse μ a b (x₀ + t)
    have hlt : x₀ < z := not_le.mp hlt_not
    have hz_icc : z ∈ Icc a b := measureCollapse_mem_Icc μ hab.le (x₀ + t)
    have hgz : z + intervalCDF μ a z ≤ x₀ + t := by
      simpa only [measureGraft_apply] using measureGraft_measureCollapse_le μ hab.le hay
    have hfz_gt : t < intervalCDF μ a z := by
      by_contra hfz_le
      exact hlt.not_ge (le_csSup hS_bdd ⟨hz_icc, not_lt.mp hfz_le⟩)
    linarith
  have hdef : deflateSection μ a b t = x₀ + t := rfl
  have hD_eq : measureDeflate μ a b (deflateSection μ a b t) = t := by
    rw [hdef, measureDeflate_apply, hκ_eq, add_sub_cancel_left]
  refine ⟨mem_graftedSupport_iff.mpr ⟨hy_ioo, ?_⟩, hD_eq⟩
  rintro ⟨w, hw_sdiff, hw_eq⟩
  have hw_eq_x₀ : w = x₀ := by
    have h1 := congrArg (measureCollapse μ a b) hw_eq
    rwa [measureCollapse_measureGraft μ (Ioo_subset_Icc_self hw_sdiff.1), hdef, hκ_eq] at h1
  obtain ⟨l, u, ⟨hlw, hwu⟩, hlu⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp ((isOpen_Ioo.sdiff hL).mem_nhds hw_sdiff)
  have hw'_mem : (w + u) / 2 ∈ Ioo l u := ⟨by linarith, by linarith⟩
  have hfw' : intervalCDF μ a ((w + u) / 2) = intervalCDF μ a w :=
    intervalCDF_eq_of_Ioo_subset_compl μ hμL hlu (Ioo_subset_Ioc_self hw'_mem)
      (Ioo_subset_Ioc_self ⟨hlw, hwu⟩)
  rw [hdef, measureGraft_apply, hw_eq_x₀] at hw_eq
  have hw'_t : intervalCDF μ a ((w + u) / 2) ≤ t := by rw [hfw', hw_eq_x₀]; linarith
  have hw'_le : (w + u) / 2 ≤ x₀ := le_csSup hS_bdd ⟨Ioo_subset_Icc_self (hlu hw'_mem).1, hw'_t⟩
  linarith [hw_eq_x₀, hwu]

/-- Whenever $L \subseteq \mathbb{R}$ is closed and $\mu((a, b) \setminus L) = 0$, the open
interval $(0, \mu_{\mathbb{R}}((a, b)))$ is contained in $D_{\mu, a, b}(\widehat{L})$. -/
theorem Ioo_subset_image_measureDeflate_graftedSupport (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} {L : Set ℝ} (hL : IsClosed L) (hμL : μ (Ioo a b \ L) = 0) :
    Ioo 0 (intervalCDF μ a b) ⊆ measureDeflate μ a b '' graftedSupport μ a b L :=
  fun t ht ↦ ⟨deflateSection μ a b t,
    (deflateSection_mem_graftedSupport_and_eq μ hL hμL ht).1,
    (deflateSection_mem_graftedSupport_and_eq μ hL hμL ht).2⟩

private lemma intervalCDF_eq_zero_and_measureGraft_eq_of_disjoint_left (μ : Measure ℝ)
    {a b u : ℝ} {L : Set ℝ} (hμL : μ (Ioo a b \ L) = 0)
    (hu_ab : u ∈ Ioo a b) (hau : Disjoint (Ioo a u) L) :
    intervalCDF μ a u = 0 ∧ measureGraft μ a u = u := by
  have hau_sub : Ioo a u ⊆ Ioo a b \ L := fun z hz ↦
    ⟨⟨hz.1, hz.2.trans hu_ab.2⟩, disjoint_left.mp hau hz⟩
  have hfu : intervalCDF μ a u = 0 := by
    rw [intervalCDF_apply, Measure.real, measure_mono_null hau_sub hμL, ENNReal.toReal_zero]
  exact ⟨hfu, by rw [measureGraft_apply, hfu, add_zero]⟩

private lemma intervalCDF_eq_and_measureGraft_eq_of_disjoint_right (μ : Measure ℝ)
    {a b v : ℝ} {L : Set ℝ} (hμL : μ (Ioo a b \ L) = 0)
    (hv_ab : v ∈ Ioo a b) (hvb : Disjoint (Ioo v b) L) (hv0 : μ {v} = 0) :
    intervalCDF μ a b = intervalCDF μ a v ∧ measureGraft μ a v = v + intervalCDF μ a b := by
  have hvb_sub : Ioo v b ⊆ Ioo a b \ L := fun z hz ↦
    ⟨⟨hv_ab.1.trans hz.1, hz.2⟩, disjoint_left.mp hvb hz⟩
  have hfv : intervalCDF μ a b = intervalCDF μ a v :=
    intervalCDF_eq_of_measure_Ioo_zero μ hv_ab.1.le ⟨hv_ab.2.le, le_rfl⟩
      (measure_mono_null hvb_sub hμL) fun _ _ ↦ hv0
  exact ⟨hfv, by rw [measureGraft_apply, hfv]⟩

/-- Left-endpoint membership in `MeasureTheory.graftedSupport`: if $u \in L \cap (a, b)$ and
$(a, u) \cap L = \emptyset$ with $\mu((a, b) \setminus L) = 0$, then $u \in \widehat{L}$. -/
theorem mem_graftedSupport_of_disjoint_Ioo_left (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b u : ℝ} {L : Set ℝ} (hμL : μ (Ioo a b \ L) = 0)
    (hu_ab : u ∈ Ioo a b) (huL : u ∈ L) (hau : Disjoint (Ioo a u) L) :
    u ∈ graftedSupport μ a b L := by
  obtain ⟨_, hgu⟩ := intervalCDF_eq_zero_and_measureGraft_eq_of_disjoint_left μ hμL hu_ab hau
  rw [mem_graftedSupport_iff]
  refine ⟨hgu ▸ measureGraft_mem_Ioo μ hu_ab, ?_⟩
  rintro ⟨w, ⟨_, hw_notL⟩, hw_eq⟩
  exact hw_notL (((strictMono_measureGraft μ a).injective (hw_eq.trans hgu.symm)) ▸ huL)

/-- Left-endpoint deflation evaluation: if $u \in (a, b)$, $(a, u) \cap L = \emptyset$, and
$\mu((a, b) \setminus L) = 0$, then $D_{\mu, a, b}(u) = 0$. -/
theorem measureDeflate_eq_zero_of_disjoint_Ioo_left (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b u : ℝ} {L : Set ℝ} (hμL : μ (Ioo a b \ L) = 0)
    (hu_ab : u ∈ Ioo a b) (hau : Disjoint (Ioo a u) L) :
    measureDeflate μ a b u = 0 := by
  obtain ⟨hfu, hgu⟩ := intervalCDF_eq_zero_and_measureGraft_eq_of_disjoint_left μ hμL hu_ab hau
  rw [← hgu, measureDeflate_measureGraft μ (Ioo_subset_Icc_self hu_ab), hfu]

/-- Left-endpoint attainment: if $u \in L \cap (a, b)$ and $(a, u) \cap L = \emptyset$ with
$\mu((a, b) \setminus L) = 0$, then $0 \in D(\widehat{L})$. -/
theorem zero_mem_image_measureDeflate_graftedSupport (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b u : ℝ} {L : Set ℝ} (hμL : μ (Ioo a b \ L) = 0)
    (hu_ab : u ∈ Ioo a b) (huL : u ∈ L) (hau : Disjoint (Ioo a u) L) :
    0 ∈ measureDeflate μ a b '' graftedSupport μ a b L :=
  ⟨u, mem_graftedSupport_of_disjoint_Ioo_left μ hμL hu_ab huL hau,
    measureDeflate_eq_zero_of_disjoint_Ioo_left μ hμL hu_ab hau⟩

/-- Right-endpoint membership in `MeasureTheory.graftedSupport`: if $v \in L \cap (a, b)$,
$(v, b) \cap L = \emptyset$, $\mu((a, b) \setminus L) = 0$, and $\mu(\{v\}) = 0$, then
$v + f_{\mu, a}(b) \in \widehat{L}$. -/
theorem add_intervalCDF_mem_graftedSupport_of_disjoint_Ioo_right (μ : Measure ℝ)
    [IsFiniteMeasure μ] {a b v : ℝ} {L : Set ℝ} (hμL : μ (Ioo a b \ L) = 0)
    (hv_ab : v ∈ Ioo a b) (hvL : v ∈ L) (hvb : Disjoint (Ioo v b) L) (hv0 : μ {v} = 0) :
    v + intervalCDF μ a b ∈ graftedSupport μ a b L := by
  obtain ⟨_, hgv⟩ := intervalCDF_eq_and_measureGraft_eq_of_disjoint_right μ hμL hv_ab hvb hv0
  rw [mem_graftedSupport_iff]
  refine ⟨hgv ▸ measureGraft_mem_Ioo μ hv_ab, ?_⟩
  rintro ⟨w, ⟨_, hw_notL⟩, hw_eq⟩
  exact hw_notL (((strictMono_measureGraft μ a).injective (hw_eq.trans hgv.symm)) ▸ hvL)

/-- Right-endpoint deflation evaluation: if $v \in (a, b)$, $(v, b) \cap L = \emptyset$,
$\mu((a, b) \setminus L) = 0$, and $\mu(\{v\}) = 0$, then
$D_{\mu, a, b}(v + f_{\mu, a}(b)) = f_{\mu, a}(b)$. -/
theorem measureDeflate_add_intervalCDF_of_disjoint_Ioo_right (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b v : ℝ} {L : Set ℝ} (hμL : μ (Ioo a b \ L) = 0)
    (hv_ab : v ∈ Ioo a b) (hvb : Disjoint (Ioo v b) L) (hv0 : μ {v} = 0) :
    measureDeflate μ a b (v + intervalCDF μ a b) = intervalCDF μ a b := by
  obtain ⟨hfv, hgv⟩ := intervalCDF_eq_and_measureGraft_eq_of_disjoint_right μ hμL hv_ab hvb hv0
  rw [← hgv, measureDeflate_measureGraft μ (Ioo_subset_Icc_self hv_ab), hfv]

/-- Right-endpoint attainment: if $v \in L \cap (a, b)$, $(v, b) \cap L = \emptyset$,
$\mu((a, b) \setminus L) = 0$, and $\mu(\{v\}) = 0$, then
$\mu_{\mathbb{R}}((a, b)) \in D(\widehat{L})$. -/
theorem intervalCDF_mem_image_measureDeflate_graftedSupport (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b v : ℝ} {L : Set ℝ} (hμL : μ (Ioo a b \ L) = 0)
    (hv_ab : v ∈ Ioo a b) (hvL : v ∈ L) (hvb : Disjoint (Ioo v b) L) (hv0 : μ {v} = 0) :
    intervalCDF μ a b ∈ measureDeflate μ a b '' graftedSupport μ a b L :=
  ⟨v + intervalCDF μ a b,
    add_intervalCDF_mem_graftedSupport_of_disjoint_Ioo_right μ hμL hv_ab hvL hvb hv0,
    measureDeflate_add_intervalCDF_of_disjoint_Ioo_right μ hμL hv_ab hvb hv0⟩

/-- When $L \subseteq (a, b)$ is closed and nonempty, $\mu((a, b) \setminus L) = 0$, and $\mu$ is
atomless, $D_{\mu, a, b}(\widehat{L}) = [0, \mu_{\mathbb{R}}((a, b))]$. -/
theorem image_measureDeflate_graftedSupport_eq_Icc (μ : Measure ℝ) [IsFiniteMeasure μ]
    [NullSingletonClass μ] {a b : ℝ} {L : Set ℝ} (hL : IsClosed L) (hL_sub : L ⊆ Ioo a b)
    (hL_ne : L.Nonempty) (hμL : μ (Ioo a b \ L) = 0) :
    measureDeflate μ a b '' graftedSupport μ a b L = Icc 0 (intervalCDF μ a b) := by
  rcases hL_ne with ⟨x₀, hx₀L⟩
  have hab : a < b := (hL_sub hx₀L).1.trans (hL_sub hx₀L).2
  have hL_bddBelow : BddBelow L := bddBelow_Ioo.mono hL_sub
  have hL_bddAbove : BddAbove L := bddAbove_Ioo.mono hL_sub
  have huL : sInf L ∈ L := hL.csInf_mem ⟨x₀, hx₀L⟩ hL_bddBelow
  have hvL : sSup L ∈ L := hL.csSup_mem ⟨x₀, hx₀L⟩ hL_bddAbove
  have hau : Disjoint (Ioo a (sInf L)) L :=
    disjoint_left.mpr fun z hz hzL ↦ hz.2.not_ge (csInf_le hL_bddBelow hzL)
  have hvb : Disjoint (Ioo (sSup L) b) L :=
    disjoint_left.mpr fun z hz hzL ↦ hz.1.not_ge (le_csSup hL_bddAbove hzL)
  have h0 := zero_mem_image_measureDeflate_graftedSupport μ hμL (hL_sub huL) huL hau
  have hmax := intervalCDF_mem_image_measureDeflate_graftedSupport μ hμL (hL_sub hvL) hvL hvb
    (measure_singleton _)
  refine Subset.antisymm (image_subset_iff.mpr fun y hy ↦
    measureDeflate_mem_Icc μ hab.le
      (Ioo_subset_Icc_self (graftedSupport_subset_Ioo μ a b L hy))) fun t ht ↦ ?_
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos; · exact h0
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt; · exact hmax
  exact Ioo_subset_image_measureDeflate_graftedSupport μ hL hμL ⟨ht_pos, ht_lt⟩

/-- Whenever $L \subseteq (a, b)$ is closed and nonempty and $\mu((a, b) \setminus L) = 0$,
$0 \in D(\widehat{L})$, so $D(\widehat{L}) \ne (0, \mu_{\mathbb{R}}((a, b)))$. -/
theorem not_image_measureDeflate_graftedSupport_eq_Ioo (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} {L : Set ℝ} (hL : IsClosed L) (hL_sub : L ⊆ Ioo a b) (hL_ne : L.Nonempty)
    (hμL : μ (Ioo a b \ L) = 0) :
    measureDeflate μ a b '' graftedSupport μ a b L ≠ Ioo 0 (intervalCDF μ a b) := by
  have hL_bddBelow : BddBelow L := bddBelow_Ioo.mono hL_sub
  have huL : sInf L ∈ L := hL.csInf_mem hL_ne hL_bddBelow
  have hau : Disjoint (Ioo a (sInf L)) L :=
    disjoint_left.mpr fun z hz hzL ↦ hz.2.not_ge (csInf_le hL_bddBelow hzL)
  intro h_eq
  exact ((h_eq ▸ zero_mem_image_measureDeflate_graftedSupport μ hμL (hL_sub huL) huL hau).1).false

private lemma volume_graftedSupport_inter_preimage_Ioo_ge (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} {L : Set ℝ} (hL : IsClosed L) (hμL : μ (Ioo a b \ L) = 0)
    {c d : ℝ} (hc : 0 ≤ c) (hd : d ≤ intervalCDF μ a b) :
    ENNReal.ofReal (d - c) ≤
      volume (measureDeflate μ a b ⁻¹' Ioo c d ∩ graftedSupport μ a b L) := by
  by_cases hcd : c < d
  · set E := measureDeflate μ a b ⁻¹' Ioo c d ∩ graftedSupport μ a b L
    have h_surj : Ioo c d ⊆ measureDeflate μ a b '' E := fun t ⟨hct, htd⟩ ↦ by
      obtain ⟨y, hy_gs, hy_eq⟩ :=
        Ioo_subset_image_measureDeflate_graftedSupport μ hL hμL ⟨hc.trans_lt hct, htd.trans_le hd⟩
      exact ⟨y, ⟨by rw [mem_preimage, hy_eq]; exact ⟨hct, htd⟩, hy_gs⟩, hy_eq⟩
    have himg : volume (measureDeflate μ a b '' E) ≤ volume E := by
      simpa [hausdorffMeasure_real] using
        (lipschitzWith_measureDeflate μ a b).hausdorffMeasure_image_le zero_le_one E
    calc
      ENNReal.ofReal (d - c) = volume (Ioo c d) := Real.volume_Ioo.symm
      _ ≤ volume (measureDeflate μ a b '' E) := measure_mono h_surj
      _ ≤ volume E := himg
  · rw [ENNReal.ofReal_of_nonpos (by linarith)]; exact bot_le

/-- Subinterval conservation identity on $\widehat{L}$: for $a \le b$, closed Lebesgue-null $L$
with $\mu((a, b) \setminus L) = 0$, and $0 \le c \le d \le f(b)$,
$\mathrm{Leb}(D^{-1}([c, d]) \cap \widehat{L}) = d - c$. -/
theorem volume_preimage_measureDeflate_Icc_inter_graftedSupport (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a ≤ b) {L : Set ℝ} (hL : IsClosed L) (hμL : μ (Ioo a b \ L) = 0)
    (hvolL : volume (Ioo a b ∩ L) = 0) {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d)
    (hd : d ≤ intervalCDF μ a b) :
    volume (measureDeflate μ a b ⁻¹' Icc c d ∩ graftedSupport μ a b L) =
      ENNReal.ofReal (d - c) := by
  set E₀ := measureDeflate μ a b ⁻¹' Iio c ∩ graftedSupport μ a b L
  set E₁ := measureDeflate μ a b ⁻¹' Icc c d ∩ graftedSupport μ a b L
  set E₂ := measureDeflate μ a b ⁻¹' Ioi d ∩ graftedSupport μ a b L
  have h_measD : Measurable (measureDeflate μ a b) := (continuous_measureDeflate μ a b).measurable
  have h_measL : MeasurableSet (graftedSupport μ a b L) := measurableSet_graftedSupport μ hL hμL
  have hE₁_meas : MeasurableSet E₁ := (isClosed_Icc.measurableSet.preimage h_measD).inter h_measL
  have hE₂_meas : MeasurableSet E₂ := (measurableSet_Ioi.preimage h_measD).inter h_measL
  have h_union : graftedSupport μ a b L = E₀ ∪ E₁ ∪ E₂ := by
    ext y
    simp only [E₀, E₁, E₂, mem_union, mem_inter_iff, mem_preimage, mem_Iio, mem_Icc, mem_Ioi]
    refine ⟨fun hy ↦ ?_, fun h ↦ by rcases h with (⟨_, hy⟩ | ⟨_, hy⟩) | ⟨_, hy⟩ <;> exact hy⟩
    by_cases hyc : measureDeflate μ a b y < c; · exact Or.inl (Or.inl ⟨hyc, hy⟩)
    by_cases hyd : measureDeflate μ a b y ≤ d
    · exact Or.inl (Or.inr ⟨⟨not_lt.mp hyc, hyd⟩, hy⟩)
    · exact Or.inr ⟨not_le.mp hyd, hy⟩
  have h_disj01 : Disjoint E₀ E₁ := disjoint_left.mpr fun _ hy0 hy1 ↦ hy0.1.not_ge hy1.1.1
  have h_disj01_2 : Disjoint (E₀ ∪ E₁) E₂ := disjoint_left.mpr fun _ hy01 hy2 ↦ by
    rcases hy01 with hy0 | hy1
    · exact (hy0.1.trans_le (hcd.trans hy2.1.le)).false
    · exact hy2.1.not_ge hy1.1.2
  have h_sum : volume (graftedSupport μ a b L) = volume E₀ + volume E₁ + volume E₂ := by
    rw [h_union, measure_union h_disj01_2 hE₂_meas, measure_union h_disj01 hE₁_meas]
  have hE₀_ge : ENNReal.ofReal c ≤ volume E₀ := by
    simpa only [sub_zero] using
      (volume_graftedSupport_inter_preimage_Ioo_ge μ hL hμL le_rfl (hcd.trans hd)).trans
        (measure_mono (inter_subset_inter_left _ (preimage_mono Ioo_subset_Iio_self)))
  have hE₁_ge : ENNReal.ofReal (d - c) ≤ volume E₁ :=
    (volume_graftedSupport_inter_preimage_Ioo_ge μ hL hμL hc hd).trans
      (measure_mono (inter_subset_inter_left _ (preimage_mono Ioo_subset_Icc_self)))
  have hE₂_ge : ENNReal.ofReal (intervalCDF μ a b - d) ≤ volume E₂ :=
    (volume_graftedSupport_inter_preimage_Ioo_ge μ hL hμL (hc.trans hcd) le_rfl).trans
      (measure_mono (inter_subset_inter_left _ (preimage_mono Ioo_subset_Ioi_self)))
  refine le_antisymm ?_ hE₁_ge
  have h_tot : volume (graftedSupport μ a b L) = ENNReal.ofReal (intervalCDF μ a b) := by
    rw [volume_graftedSupport μ hab hL hμL hvolL, intervalCDF_apply, ofReal_measureReal]
  have h_split : ENNReal.ofReal (intervalCDF μ a b) =
      ENNReal.ofReal c + ENNReal.ofReal (d - c) + ENNReal.ofReal (intervalCDF μ a b - d) := by
    rw [← ENNReal.ofReal_add hc (sub_nonneg.mpr hcd), add_sub_cancel,
      ← ENNReal.ofReal_add (hc.trans hcd) (sub_nonneg.mpr hd), add_sub_cancel]
  have h_ineq : (ENNReal.ofReal c + ENNReal.ofReal (intervalCDF μ a b - d)) + volume E₁ ≤
      (ENNReal.ofReal c + ENNReal.ofReal (intervalCDF μ a b - d)) + ENNReal.ofReal (d - c) := calc
    (ENNReal.ofReal c + ENNReal.ofReal (intervalCDF μ a b - d)) + volume E₁
      = ENNReal.ofReal c + volume E₁ + ENNReal.ofReal (intervalCDF μ a b - d) := by ac_rfl
    _ ≤ volume E₀ + volume E₁ + volume E₂ := by gcongr
    _ = ENNReal.ofReal (intervalCDF μ a b) := by rw [← h_sum, h_tot]
    _ = ENNReal.ofReal c + ENNReal.ofReal (d - c) + ENNReal.ofReal (intervalCDF μ a b - d) :=
          h_split
    _ = (ENNReal.ofReal c + ENNReal.ofReal (intervalCDF μ a b - d)) + ENNReal.ofReal (d - c) := by
          ac_rfl
  exact (ENNReal.add_le_add_iff_left
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)).mp h_ineq

/-- Pushing forward $\mathrm{Leb}|_{\widehat{L}}$ along `MeasureTheory.measureDeflate` yields
$\mathrm{Leb}|_{(0, \mu_{\mathbb{R}}((a, b)))}$. -/
theorem map_measureDeflate_volume_restrict_graftedSupport (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a ≤ b) {L : Set ℝ} (hL : IsClosed L) (hμL : μ (Ioo a b \ L) = 0)
    (hvolL : volume (Ioo a b ∩ L) = 0) :
    Measure.map (measureDeflate μ a b) (volume.restrict (graftedSupport μ a b L)) =
      volume.restrict (Ioo 0 (intervalCDF μ a b)) := by
  have h_measD : Measurable (measureDeflate μ a b) := (continuous_measureDeflate μ a b).measurable
  have : IsFiniteMeasure (volume.restrict (graftedSupport μ a b L)) := ⟨by
    rw [Measure.restrict_apply_univ, volume_graftedSupport μ hab hL hμL hvolL]
    exact measure_lt_top μ _⟩
  have : IsFiniteMeasure (Measure.map (measureDeflate μ a b)
      (volume.restrict (graftedSupport μ a b L))) :=
    Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [Measure.map_apply h_measD measurableSet_Iic, Measure.restrict_apply
    (measurableSet_Iic.preimage h_measD), Measure.restrict_apply measurableSet_Iic]
  by_cases ht0 : t < 0
  · have h_emp1 : measureDeflate μ a b ⁻¹' Iic t ∩ graftedSupport μ a b L = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun y ⟨hyt, hy_gs⟩ ↦ ?_
      have hy_ioo := graftedSupport_subset_Ioo μ a b L hy_gs
      linarith [mem_Iic.mp hyt, (measureDeflate_mem_Icc μ hab (Ioo_subset_Icc_self hy_ioo)).1]
    have h_emp2 : Iic t ∩ Ioo 0 (intervalCDF μ a b) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ⟨hzt, hz0, _⟩ ↦ by linarith [mem_Iic.mp hzt]
    rw [h_emp1, h_emp2, measure_empty]
  · have h0t : 0 ≤ t := not_lt.mp ht0
    by_cases htf : t ≤ intervalCDF μ a b
    · have h_eq1 : measureDeflate μ a b ⁻¹' Iic t ∩ graftedSupport μ a b L =
          measureDeflate μ a b ⁻¹' Icc 0 t ∩ graftedSupport μ a b L := by
        ext y
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc]
        refine ⟨fun ⟨hyt, hy_gs⟩ ↦
          ⟨⟨(measureDeflate_mem_Icc μ hab
            (Ioo_subset_Icc_self (graftedSupport_subset_Ioo μ a b L hy_gs))).1, hyt⟩, hy_gs⟩,
          fun ⟨⟨_, hyt⟩, hy_gs⟩ ↦ ⟨hyt, hy_gs⟩⟩
      rw [h_eq1, volume_preimage_measureDeflate_Icc_inter_graftedSupport μ hab hL hμL hvolL
        le_rfl h0t htf, sub_zero]
      have h_ae : (Iic t ∩ Ioo 0 (intervalCDF μ a b) : Set ℝ) =ᵐ[volume] Ioo 0 t := by
        filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := t))] with z hz
        simp only [mem_compl_iff] at hz
        exact ⟨fun ⟨hzt, hz0, _⟩ ↦ ⟨hz0, lt_of_le_of_ne hzt hz⟩,
          fun ⟨hz0, hzt⟩ ↦ ⟨hzt.le, hz0, hzt.trans_le htf⟩⟩
      rw [measure_congr h_ae, Real.volume_Ioo, sub_zero]
    · have hft : intervalCDF μ a b < t := not_le.mp htf
      have h_eq1 : measureDeflate μ a b ⁻¹' Iic t ∩ graftedSupport μ a b L =
          graftedSupport μ a b L := inter_eq_right.mpr fun y hy_gs ↦
        ((measureDeflate_mem_Icc μ hab
          (Ioo_subset_Icc_self (graftedSupport_subset_Ioo μ a b L hy_gs))).2).trans hft.le
      have h_eq2 : Iic t ∩ Ioo 0 (intervalCDF μ a b) = Ioo 0 (intervalCDF μ a b) :=
        inter_eq_right.mpr fun _ hz ↦ hz.2.le.trans hft.le
      rw [h_eq1, h_eq2, volume_graftedSupport μ hab hL hμL hvolL, Real.volume_Ioo, sub_zero,
        intervalCDF_apply, ofReal_measureReal]

/-- Pushforward measure identity onto the closed target interval $[0, \mu_{\mathbb{R}}((a, b))]$. -/
theorem map_measureDeflate_volume_restrict_graftedSupport_eq_restrict_Icc (μ : Measure ℝ)
    [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b) {L : Set ℝ} (hL : IsClosed L)
    (hμL : μ (Ioo a b \ L) = 0) (hvolL : volume (Ioo a b ∩ L) = 0) :
    Measure.map (measureDeflate μ a b) (volume.restrict (graftedSupport μ a b L)) =
      volume.restrict (Icc 0 (intervalCDF μ a b)) := by
  exact (map_measureDeflate_volume_restrict_graftedSupport μ hab hL hμL hvolL).trans
    (Measure.restrict_congr_set Ioo_ae_eq_Icc)

/-- Preimage Lebesgue measure identity on `MeasureTheory.graftedSupport` for Borel sets
$s \subseteq \mathbb{R}$: $\mathrm{Leb}(D^{-1}(s) \cap \widehat{L}) =
\mathrm{Leb}(s \cap (0, \mu_{\mathbb{R}}((a, b))))$. -/
theorem volume_preimage_measureDeflate_inter_graftedSupport (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a ≤ b) {L : Set ℝ} (hL : IsClosed L) (hμL : μ (Ioo a b \ L) = 0)
    (hvolL : volume (Ioo a b ∩ L) = 0) {s : Set ℝ} (hs : MeasurableSet s) :
    volume (measureDeflate μ a b ⁻¹' s ∩ graftedSupport μ a b L) =
      volume (s ∩ Ioo 0 (intervalCDF μ a b)) := by
  have h_measD : Measurable (measureDeflate μ a b) := (continuous_measureDeflate μ a b).measurable
  have h_map := congrArg (fun ν : Measure ℝ ↦ ν s)
    (map_measureDeflate_volume_restrict_graftedSupport μ hab hL hμL hvolL)
  simpa only [Measure.map_apply h_measD hs, Measure.restrict_apply (hs.preimage h_measD),
    Measure.restrict_apply hs] using h_map

/-- Measure preservation of `MeasureTheory.measureDeflate` onto $(0, f_{\mu, a}(b))$. -/
theorem measurePreserving_measureDeflate_graftedSupport (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a ≤ b) {L : Set ℝ} (hL : IsClosed L) (hμL : μ (Ioo a b \ L) = 0)
    (hvolL : volume (Ioo a b ∩ L) = 0) :
    MeasurePreserving (measureDeflate μ a b) (volume.restrict (graftedSupport μ a b L))
      (volume.restrict (Ioo 0 (intervalCDF μ a b))) :=
  ⟨(continuous_measureDeflate μ a b).measurable,
    map_measureDeflate_volume_restrict_graftedSupport μ hab hL hμL hvolL⟩

/-- Measure preservation of `MeasureTheory.measureDeflate` onto $[0, f_{\mu, a}(b)]$. -/
theorem measurePreserving_measureDeflate_graftedSupport_Icc (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a ≤ b) {L : Set ℝ} (hL : IsClosed L) (hμL : μ (Ioo a b \ L) = 0)
    (hvolL : volume (Ioo a b ∩ L) = 0) :
    MeasurePreserving (measureDeflate μ a b) (volume.restrict (graftedSupport μ a b L))
      (volume.restrict (Icc 0 (intervalCDF μ a b))) :=
  ⟨(continuous_measureDeflate μ a b).measurable,
    map_measureDeflate_volume_restrict_graftedSupport_eq_restrict_Icc μ hab hL hμL hvolL⟩

end DeflateSurjectionAndMeasurePreserving

section RectangleDeflate

/-- Two-dimensional Euclidean rectangle deflation map
$F_{\mu, \nu, a, c}(x, y) := (\mu_{\mathbb{R}}((a, x)), \nu_{\mathbb{R}}((c, y)))$ on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def rectangleDeflate (μ ν : Measure ℝ) (a c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (intervalCDF μ a p.1, intervalCDF ν c p.2)

/-- Pointwise evaluation formula for `MeasureTheory.rectangleDeflate`. -/
@[grind =]
lemma rectangleDeflate_apply (μ ν : Measure ℝ) (a c : ℝ) (p : ℝ × ℝ) :
    rectangleDeflate μ ν a c p = (intervalCDF μ a p.1, intervalCDF ν c p.2) := rfl

/-- Definitional unfolding of `MeasureTheory.rectangleDeflate`. -/
lemma rectangleDeflate_def (μ ν : Measure ℝ) (a c : ℝ) :
    rectangleDeflate μ ν a c = fun p ↦ (intervalCDF μ a p.1, intervalCDF ν c p.2) := rfl

/-- First coordinate of `MeasureTheory.rectangleDeflate`. -/
@[simp, grind =]
lemma fst_rectangleDeflate (μ ν : Measure ℝ) (a c : ℝ) (p : ℝ × ℝ) :
    (rectangleDeflate μ ν a c p).1 = intervalCDF μ a p.1 := rfl

/-- Second coordinate of `MeasureTheory.rectangleDeflate`. -/
@[simp, grind =]
lemma snd_rectangleDeflate (μ ν : Measure ℝ) (a c : ℝ) (p : ℝ × ℝ) :
    (rectangleDeflate μ ν a c p).2 = intervalCDF ν c p.2 := rfl

/-- For finite atomless measures $\mu$ and $\nu$ on $\mathbb{R}$,
`MeasureTheory.rectangleDeflate` is globally continuous on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_rectangleDeflate (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] (a c : ℝ) :
    Continuous (rectangleDeflate μ ν a c) :=
  ((continuous_intervalCDF μ a).comp continuous_fst).prodMk
    ((continuous_intervalCDF ν c).comp continuous_snd)

private lemma image_intervalCDF_Icc_of_noAtoms (μ : Measure ℝ) [IsFiniteMeasure μ]
    [NullSingletonClass μ] {a b : ℝ} (hab : a ≤ b) :
    intervalCDF μ a '' Icc a b = Icc 0 (intervalCDF μ a b) := by
  refine Subset.antisymm (image_subset_iff.mpr fun x hx ↦
    ⟨intervalCDF_nonneg μ a x, monotone_intervalCDF μ a hx.2⟩) fun u hu ↦ ?_
  have hu' : u ∈ Icc (intervalCDF μ a a) (intervalCDF μ a b) := by
    simpa only [intervalCDF_self] using hu
  exact intermediate_value_Icc hab (continuous_intervalCDF μ a).continuousOn hu'

/-- For finite atomless measures $\mu$ and $\nu$ on $\mathbb{R}$, $a \le b$, and $c \le d$,
`MeasureTheory.rectangleDeflate` maps $[a, b] \times [c, d]$ surjectively onto
$[0, \mu_{\mathbb{R}}((a, b))] \times [0, \nu_{\mathbb{R}}((c, d))]$. -/
theorem image_rectangleDeflate_Icc_prod_Icc (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν]
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    rectangleDeflate μ ν a c '' (Icc a b ×ˢ Icc c d) =
      Icc 0 (intervalCDF μ a b) ×ˢ Icc 0 (intervalCDF ν c d) := by
  rw [rectangleDeflate_def, ← Prod.map_def, prodMap_image_prod,
    image_intervalCDF_Icc_of_noAtoms μ hab, image_intervalCDF_Icc_of_noAtoms ν hcd]

end RectangleDeflate

end MeasureTheory
