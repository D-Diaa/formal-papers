module

public import TauCeti.MeasureTheory.Measure.FrechetMean.CATZero
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Order.Monotone

/-!
# Quadratic Fréchet Barycenters on Hadamard Spaces and the 1D Wasserstein Quantile Cone

This module establishes Sturm's variance inequality and existence-uniqueness theory for quadratic
Fréchet barycenters on Hadamard (complete $\mathrm{CAT}(0)$) spaces without properness, together
with the Hilbert-space geometry of the one-dimensional Wasserstein-$2$ quantile cone in
$L^2(0, 1)$:

- **Sturm's variance inequality** (`TauCeti.IsFrechetBarycenter.frechetPower_two_add_edist_sq_le`,
  `TauCeti.IsFrechetBarycenter.integral_dist_sq_add_dist_sq_mul_le`,
  `TauCeti.IsFrechetBarycenter.integral_dist_sq_add_dist_sq_le`): on any $\mathrm{CAT}(0)$
  pseudometric space, every quadratic Fréchet barycenter $b$ of $\mu$ satisfies
  $F(b) + d(b, z)^2\,\mu(X) \le F(z)$ in $\mathbb{R}_{\ge 0}^{\infty}$, and for finite (in
  particular probability) measures the matching real Bochner-integral inequality holds without
  redundant integrability hypotheses.
- **Existence and uniqueness without properness**
  (`MeasureTheory.exists_isFrechetBarycenter_two_of_complete`,
  `MeasureTheory.existsUnique_isFrechetBarycenter_two_of_complete`,
  `MeasureTheory.existsUnique_isMinOn_integral_dist_sq_of_complete`): on a complete
  $\mathrm{CAT}(0)$ space, strong convexity at geodesic midpoints makes minimizing sequences
  Cauchy, and Fatou's lemma yields a global quadratic Fréchet barycenter; combining with `CAT(0)`
  uniqueness yields existence and uniqueness in both extended-valued and Bochner-integral forms.
- **The 1D Wasserstein quantile cone in $L^p(0, 1)$ and $L^2(0, 1)$**
  (`MeasureTheory.nonempty_range_quantileLp`,
  `MeasureTheory.convex_range_quantileLp`,
  `MeasureTheory.isClosed_range_quantileLp`,
  `MeasureTheory.nonempty_range_quantileLp_two`,
  `MeasureTheory.convex_range_quantileLp_two`,
  `MeasureTheory.isClosed_range_quantileLp_two`,
  `MeasureTheory.existsUnique_isMinOn_dist_sq_quantileLp_two`,
  `MeasureTheory.norm_sub_sq_add_dist_sq_le_of_isMinOn_quantileLp_two`): the image of
  `quantileLp` is a nonempty closed convex cone in $L^p(0, 1)$ ($1 \le p \le \infty$), and for
  $p = 2$ every $h \in L^2(0, 1)$ admits a unique best Wasserstein-$2$ quantile approximation
  $\nu \in P_2(\mathbb{R})$ satisfying the Hilbert obtuse-angle inequality.
- **Concrete examples** on $\mathbb{R}$ and $L^2(0, 1)$ illustrating quadratic Fréchet
  barycenters and membership in the Wasserstein-$2$ quantile cone.

## Main declarations

- `TauCeti.IsFrechetBarycenter.frechetPower_two_add_edist_sq_le`: Sturm's variance inequality in
  $\mathbb{R}_{\ge 0}^{\infty}$ on $\mathrm{CAT}(0)$ pseudometric spaces.
- `TauCeti.IsFrechetBarycenter.integral_dist_sq_add_dist_sq_mul_le`,
  `TauCeti.IsFrechetBarycenter.integral_dist_sq_add_dist_sq_le`: Bochner-integral variance
  inequalities for finite and probability measures.
- `MeasureTheory.exists_isFrechetBarycenter_two_of_complete`,
  `MeasureTheory.existsUnique_isFrechetBarycenter_two_of_complete`,
  `MeasureTheory.existsUnique_isMinOn_integral_dist_sq_of_complete`: existence and uniqueness of
  quadratic Fréchet barycenters on complete $\mathrm{CAT}(0)$ spaces without `ProperSpace`.
- `MeasureTheory.nonempty_range_quantileLp_two`,
  `MeasureTheory.convex_range_quantileLp_two`,
  `MeasureTheory.isClosed_range_quantileLp_two`: nonemptiness, convexity, and closedness
  of the 1D Wasserstein-$2$ quantile cone in $L^2(0, 1)$ (with general-$p$ versions
  `nonempty_range_quantileLp`, `convex_range_quantileLp`, `isClosed_range_quantileLp`).
- `MeasureTheory.existsUnique_isMinOn_dist_sq_quantileLp_two`,
  `MeasureTheory.norm_sub_sq_add_dist_sq_le_of_isMinOn_quantileLp_two`: unique best
  $L^2(0, 1)$ approximation onto the Wasserstein-$2$ quantile cone.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Private analytic and measure-theoretic helpers -/

/-- Passing to the limit $t \downarrow 0$ in a linear inequality $a + (1 - t)\, b \le c$ valid on
$(0, 1)$ when $b \ge 0$. -/
private lemma add_le_of_forall_Ioo_add_one_sub_mul_le {a b c : ℝ} (hb : 0 ≤ b)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, a + (1 - t) * b ≤ c) : a + b ≤ c := by
  by_contra! hlt
  rcases hb.eq_or_lt with rfl | hbpos
  · linarith [h (1 / 2) ⟨by norm_num, by norm_num⟩]
  set δ := a + b - c
  have hδ : 0 < δ := sub_pos.2 hlt
  set t := min (1 / 2) (δ / (2 * b))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_mul : t * b ≤ δ / 2 := by
    calc t * b ≤ (δ / (2 * b)) * b := mul_le_mul_of_nonneg_right (min_le_right _ _) hb
      _ = δ / 2 := by field_simp
  linarith [h t ⟨ht0, ht1⟩]

/-- Any full-measure subset $S \subseteq (0, 1)$ meets every nonempty open subinterval
$(a, b) \subseteq (0, 1)$. -/
private lemma nonempty_inter_Ioo_of_ae_mem {S : Set ℝ}
    (hS : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), t ∈ S) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) : (S ∩ Ioo a b).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hsub : Ioo a b ⊆ Sᶜ := fun x hx hxS ↦ Set.notMem_empty x (h ▸ ⟨hxS, hx⟩)
  have hIoo_sub : Ioo a b ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo ha hb
  have hzero : volume.restrict (Ioo (0 : ℝ) 1) Sᶜ = 0 := ae_iff.1 hS
  have hle : volume.restrict (Ioo (0 : ℝ) 1) (Ioo a b) ≤ 0 := hzero ▸ measure_mono hsub
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 hIoo_sub, Real.volume_Ioo] at hle
  exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).not_ge hle

/-- A real function that is monotone on a full-measure subset $S \subseteq (0, 1)$ agrees almost
everywhere on $(0, 1)$ with a function monotone on the whole interval $(0, 1)$. -/
private lemma exists_monotoneOn_ae_eq_of_monotoneOn_ae {f : ℝ → ℝ} {S : Set ℝ}
    (hS_sub : S ⊆ Ioo (0 : ℝ) 1) (hS_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), t ∈ S)
    (hf : MonotoneOn f S) :
    ∃ g : ℝ → ℝ, MonotoneOn g (Ioo 0 1) ∧ f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g := by
  let g : ℝ → ℝ := fun t ↦ sSup (f '' (S ∩ Ioo 0 t))
  have hne (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : (f '' (S ∩ Ioo 0 t)).Nonempty :=
    (nonempty_inter_Ioo_of_ae_mem hS_ae le_rfl ht.1 ht.2.le).image f
  have hbdd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : BddAbove (f '' (S ∩ Ioo 0 t)) := by
    obtain ⟨u, huS, hut, _⟩ := nonempty_inter_Ioo_of_ae_mem hS_ae ht.1.le ht.2 le_rfl
    refine ⟨f u, ?_⟩
    rintro _ ⟨s, ⟨hsS, _, hst⟩, rfl⟩
    exact hf hsS huS (hst.trans hut).le
  have hg_mono : MonotoneOn g (Ioo 0 1) := by
    intro s hs t ht hst
    exact csSup_le_csSup (hbdd t ht) (hne s hs)
      (image_mono (inter_subset_inter_right S (Ioo_subset_Ioo_right hst)))
  have hgx_le (x : ℝ) (hx : x ∈ S) : g x ≤ f x := by
    refine csSup_le (hne x (hS_sub hx)) ?_
    rintro _ ⟨s, ⟨hsS, _, hsx⟩, rfl⟩
    exact hf hsS hx hsx.le
  have hfx_le (x : ℝ) (hx : x ∈ S) {y : ℝ} (hy : y ∈ Ioo x 1) : f x ≤ g y := by
    have hy01 : y ∈ Ioo (0 : ℝ) 1 := ⟨(hS_sub hx).1.trans hy.1, hy.2⟩
    exact le_csSup (hbdd y hy01) ⟨x, ⟨hx, (hS_sub hx).1, hy.1⟩, rfl⟩
  have hD_null : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      x ∉ {x ∈ Ioo (0 : ℝ) 1 | ¬ ContinuousWithinAt g (Ioo 0 1) x} := by
    rw [ae_iff]
    simp only [not_not]
    refine le_antisymm ?_ zero_le
    calc volume.restrict (Ioo (0 : ℝ) 1)
          {x ∈ Ioo (0 : ℝ) 1 | ¬ ContinuousWithinAt g (Ioo 0 1) x}
        ≤ volume {x ∈ Ioo (0 : ℝ) 1 | ¬ ContinuousWithinAt g (Ioo 0 1) x} :=
          Measure.restrict_apply_le _ _
      _ = 0 := hg_mono.countable_not_continuousWithinAt.measure_zero volume
  refine ⟨g, hg_mono, ?_⟩
  filter_upwards [hS_ae, hD_null] with x hxS hxD
  have hx01 : x ∈ Ioo (0 : ℝ) 1 := hS_sub hxS
  have hcont : ContinuousWithinAt g (Ioo 0 1) x := by
    by_contra hnc
    exact hxD ⟨hx01, hnc⟩
  refine le_antisymm ?_ (hgx_le x hxS)
  let seq : ℕ → ℝ := fun n ↦ x + (1 - x) / (n + 2 : ℝ)
  have hseq_mem (n : ℕ) : seq n ∈ Ioo x 1 := by
    have h1x : 0 < 1 - x := sub_pos.2 hx01.2
    have hn2 : (1 : ℝ) < n + 2 := by linarith
    have hdiv_pos : 0 < (1 - x) / (n + 2 : ℝ) := div_pos h1x (by positivity)
    have hdiv_lt : (1 - x) / (n + 2 : ℝ) < 1 - x := (div_lt_self h1x hn2)
    exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
  have hseq_tendsto : Tendsto seq atTop (𝓝[Ioo 0 1] x) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ ⟨hx01.1.trans (hseq_mem n).1, (hseq_mem n).2⟩⟩
    have hinv : Tendsto (fun n : ℕ ↦ (1 - x) / (n + 2 : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun n : ℕ ↦ (1 - x) * (1 / (n + 2 : ℝ))) atTop (𝓝 ((1 - x) * 0)) := by
        refine tendsto_const_nhds.mul ?_
        convert h1 using 1
        ext n
        push_cast
        ring
      simpa only [mul_one_div, mul_zero] using h2
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  exact ge_of_tendsto (hcont.tendsto.comp hseq_tendsto)
    (Eventually.of_forall fun n ↦ hfx_le x hxS (hseq_mem n))

/-! ### Sturm's variance inequality and existence on Hadamard spaces -/

open TauCeti

section Variance

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Sturm's variance inequality in $\mathbb{R}_{\ge 0}^{\infty}$.** On a $\mathrm{CAT}(0)$
pseudometric space, every quadratic Fréchet barycenter $b$ of a measure $\mu$ satisfies
$\int d(b, w)^2\, d\mu(w) + d(b, z)^2\,\mu(X) \le \int d(z, w)^2\, d\mu(w)$ for every
$z \in X$. -/
theorem TauCeti.IsFrechetBarycenter.frechetPower_two_add_edist_sq_le [IsCATZeroSpace X]
    {μ : Measure X} {b : X} (hb : IsFrechetBarycenter 2 μ b) (z : X) :
    frechetPower 2 μ b + edist b z ^ 2 * μ univ ≤ frechetPower 2 μ z := by
  rcases eq_or_ne (frechetPower 2 μ z) ⊤ with hz_top | hz_top
  · rw [hz_top]
    exact le_top
  have hm (w : X) : AEMeasurable (fun y ↦ edist w y) μ :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hb_iff :=
    (isFrechetBarycenter_iff_forall_frechetPower_le two_ne_zero ENNReal.ofNat_ne_top hm).1 hb
  have hb_top : frechetPower 2 μ b ≠ ⊤ := by
    rw [← frechetRadius_rpow_eq_frechetPower two_ne_zero ENNReal.ofNat_ne_top (hm b)]
    exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hb_iff.1
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment b z
  have hstep (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      frechetPower 2 μ b + ENNReal.ofReal (1 - t) * (edist b z ^ 2 * μ univ) ≤
        frechetPower 2 μ z := by
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2.le
    have hseg := hγ.frechetPower_two_add_le μ ⟨ht.1.le, ht.2.le⟩
    have hle : frechetPower 2 μ b + ENNReal.ofReal (t * (1 - t)) * edist b z ^ 2 * μ univ ≤
        ENNReal.ofReal (1 - t) * frechetPower 2 μ b + ENNReal.ofReal t * frechetPower 2 μ z :=
      (add_le_add (hb_iff.2 (γ t)) le_rfl).trans hseg
    have hsplit : frechetPower 2 μ b =
        ENNReal.ofReal (1 - t) * frechetPower 2 μ b + ENNReal.ofReal t * frechetPower 2 μ b := by
      rw [← add_mul, ← ENNReal.ofReal_add h1t ht.1.le, sub_add_cancel, ENNReal.ofReal_one, one_mul]
    conv_lhs at hle => rw [hsplit, add_assoc]
    have hcancel := ENNReal.le_of_add_le_add_left
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb_top) hle
    rw [ENNReal.ofReal_mul ht.1.le, mul_assoc, mul_assoc, ← mul_add] at hcancel
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 ht.1).ne'
      ENNReal.ofReal_ne_top).1 hcancel
  have hc_top : edist b z ^ 2 * μ univ ≠ ⊤ := by
    intro htop
    have hhalf := hstep (1 / 2) ⟨by norm_num, by norm_num⟩
    have hpos : ENNReal.ofReal (1 - (1 / 2 : ℝ)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (by norm_num)).ne'
    rw [htop, ENNReal.mul_top hpos, add_top] at hhalf
    exact hz_top (top_le_iff.1 hhalf)
  rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨hb_top, hc_top⟩) hz_top,
    ENNReal.toReal_add hb_top hc_top]
  refine add_le_of_forall_Ioo_add_one_sub_mul_le ENNReal.toReal_nonneg fun t ht ↦ ?_
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2.le
  have hmul_top : ENNReal.ofReal (1 - t) * (edist b z ^ 2 * μ univ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc_top
  have hreal := (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨hb_top, hmul_top⟩) hz_top).2
    (hstep t ht)
  rw [ENNReal.toReal_add hb_top hmul_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1t] at hreal
  exact hreal

namespace MeasureTheory

/-- On a pseudometric space equipped with a finite measure $\mu$, finiteness of the quadratic
Fréchet radius at one point implies finiteness at every point. -/
theorem frechetRadius_two_ne_top_of_isFiniteMeasure {μ : Measure X} [IsFiniteMeasure μ] {x₀ : X}
    (h₀ : frechetRadius 2 μ x₀ ≠ ⊤) (z : X) : frechetRadius 2 μ z ≠ ⊤ := by
  have hm (w : X) : AEMeasurable (fun y ↦ edist w y) μ :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hpow₀ : frechetPower 2 μ x₀ ≠ ⊤ := by
    rw [← frechetRadius_rpow_eq_frechetPower two_ne_zero ENNReal.ofNat_ne_top (hm x₀)]
    exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg h₀
  have hpt (w : X) : edist z w ^ 2 ≤ 2 * edist z x₀ ^ 2 + 2 * edist x₀ w ^ 2 := by
    have hreal : dist z w ^ 2 ≤ 2 * dist z x₀ ^ 2 + 2 * dist x₀ w ^ 2 := by
      have htri := dist_triangle z x₀ w
      nlinarith [sq_nonneg (dist z x₀ - dist x₀ w), dist_nonneg (x := z) (y := w),
        dist_nonneg (x := z) (y := x₀), dist_nonneg (x := x₀) (y := w)]
    have hof : ENNReal.ofReal (dist z w ^ 2) ≤
        ENNReal.ofReal (2 * dist z x₀ ^ 2 + 2 * dist x₀ w ^ 2) :=
      ENNReal.ofReal_le_ofReal hreal
    have h1 : 0 ≤ 2 * dist z x₀ ^ 2 := by positivity
    have h2 : 0 ≤ 2 * dist x₀ w ^ 2 := by positivity
    rw [ENNReal.ofReal_pow dist_nonneg, ENNReal.ofReal_add h1 h2,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_pow dist_nonneg,
      ENNReal.ofReal_pow dist_nonneg] at hof
    simpa only [edist_dist] using hof
  have hmeas : Measurable (fun w : X ↦ edist x₀ w ^ 2) :=
    (continuous_const.edist continuous_id).measurable.pow_const 2
  have hpow_le : frechetPower 2 μ z ≤ 2 * edist z x₀ ^ 2 * μ univ + 2 * frechetPower 2 μ x₀ := by
    simp only [frechetPower_def, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    calc ∫⁻ w, edist z w ^ 2 ∂μ
        ≤ ∫⁻ w, (2 * edist z x₀ ^ 2 + 2 * edist x₀ w ^ 2) ∂μ := lintegral_mono hpt
      _ = 2 * edist z x₀ ^ 2 * μ univ + 2 * ∫⁻ w, edist x₀ w ^ 2 ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _ hmeas]
  have hpow_z : frechetPower 2 μ z ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ hpow_le
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top (edist_ne_top z x₀)))
      (measure_ne_top μ univ), ENNReal.mul_ne_top ENNReal.ofNat_ne_top hpow₀⟩
  intro htop
  have heq := frechetRadius_rpow_eq_frechetPower two_ne_zero ENNReal.ofNat_ne_top (hm z)
  rw [htop, ENNReal.toReal_ofNat, ENNReal.top_rpow_of_pos (by norm_num)] at heq
  exact hpow_z heq.symm

/-- Integrability of $w \mapsto d(z, w)^2$ with respect to $\mu$ is equivalent to finiteness of
`frechetRadius 2 μ z`. -/
theorem integrable_dist_sq_iff_frechetRadius_two_ne_top {μ : Measure X} (z : X) :
    Integrable (fun w ↦ dist z w ^ 2) μ ↔ frechetRadius 2 μ z ≠ ⊤ := by
  have hmeas : Measurable (fun w : X ↦ dist z w ^ 2) :=
    (continuous_const.dist continuous_id).measurable.pow_const 2
  have hm : AEMeasurable (fun y ↦ edist z y) μ :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hlint : ∫⁻ w, ‖dist z w ^ 2‖ₑ ∂μ = frechetPower 2 μ z := by
    rw [frechetPower_def]
    refine lintegral_congr fun w ↦ ?_
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, Real.eNorm_eq_ofReal (sq_nonneg _),
      ENNReal.ofReal_pow dist_nonneg, edist_dist]
  constructor
  · intro hint htop
    have hpow := frechetRadius_rpow_eq_frechetPower two_ne_zero ENNReal.ofNat_ne_top hm
    rw [htop, ENNReal.toReal_ofNat, ENNReal.top_rpow_of_pos (by norm_num)] at hpow
    have hfin := hint.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm, hlint, ← hpow] at hfin
    exact lt_irrefl ⊤ hfin
  · intro hne
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, hlint, lt_top_iff_ne_top,
      ← frechetRadius_rpow_eq_frechetPower two_ne_zero ENNReal.ofNat_ne_top hm]
    exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hne

/-- The Bochner integral $\int d(z, w)^2\, d\mu(w)$ equals the real part of `frechetPower 2 μ z`. -/
theorem integral_dist_sq_eq_toReal_frechetPower_two (μ : Measure X) (z : X) :
    ∫ w, dist z w ^ 2 ∂μ = (frechetPower 2 μ z).toReal := by
  have hmeas : Measurable (fun w : X ↦ dist z w ^ 2) :=
    (continuous_const.dist continuous_id).measurable.pow_const 2
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hmeas.aestronglyMeasurable, frechetPower_def]
  congr 1
  refine lintegral_congr fun w ↦ ?_
  rw [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, ENNReal.ofReal_pow dist_nonneg, edist_dist]

end MeasureTheory

namespace TauCeti.IsFrechetBarycenter

open MeasureTheory

/-- For a finite measure $\mu$ on a pseudometric space, any quadratic Fréchet barycenter $b$
guarantees integrability of $w \mapsto d(z, w)^2$ for every $z \in X$. -/
theorem integrable_dist_sq {μ : Measure X} [IsFiniteMeasure μ] {b : X}
    (hb : IsFrechetBarycenter 2 μ b) (z : X) : Integrable (fun w ↦ dist z w ^ 2) μ :=
  (integrable_dist_sq_iff_frechetRadius_two_ne_top z).2
    (frechetRadius_two_ne_top_of_isFiniteMeasure (isFrechetBarycenter_iff.1 hb).1 z)

/-- **Bochner-integral variance inequality for finite measures.** On a $\mathrm{CAT}(0)$
pseudometric space with a finite measure $\mu$, every quadratic Fréchet barycenter $b$ satisfies
$\int d(b, w)^2\, d\mu(w) + d(b, z)^2\,\mu_{\mathbb{R}}(X) \le \int d(z, w)^2\, d\mu(w)$ for
every $z \in X$ (integrability of $w \mapsto d(z, w)^2$ holds automatically by
`TauCeti.IsFrechetBarycenter.integrable_dist_sq`). -/
theorem integral_dist_sq_add_dist_sq_mul_le [IsCATZeroSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {b : X} (hb : IsFrechetBarycenter 2 μ b) (z : X) :
    ∫ w, dist b w ^ 2 ∂μ + dist b z ^ 2 * μ.real univ ≤ ∫ w, dist z w ^ 2 ∂μ := by
  have hm (w : X) : AEMeasurable (fun y ↦ edist w y) μ :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hpow (w : X) : frechetPower 2 μ w ≠ ⊤ := by
    rw [← frechetRadius_rpow_eq_frechetPower two_ne_zero ENNReal.ofNat_ne_top (hm w)]
    exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      (frechetRadius_two_ne_top_of_isFiniteMeasure (isFrechetBarycenter_iff.1 hb).1 w)
  have hmul : edist b z ^ 2 * μ univ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (edist_ne_top b z)) (measure_ne_top μ univ)
  have hreal := (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨hpow b, hmul⟩) (hpow z)).2
    (hb.frechetPower_two_add_edist_sq_le z)
  rw [ENNReal.toReal_add (hpow b) hmul, ENNReal.toReal_mul, ENNReal.toReal_pow, ← dist_edist,
    ← measureReal_def, ← integral_dist_sq_eq_toReal_frechetPower_two,
    ← integral_dist_sq_eq_toReal_frechetPower_two] at hreal
  exact hreal

/-- **Bochner-integral Sturm variance inequality for probability measures.** On a $\mathrm{CAT}(0)$
pseudometric space with a probability measure $\mu$, every quadratic Fréchet barycenter $b$
satisfies $\int d(b, w)^2\, d\mu(w) + d(b, z)^2 \le \int d(z, w)^2\, d\mu(w)$ for every $z \in X$
(integrability of $w \mapsto d(z, w)^2$ holds automatically by
`TauCeti.IsFrechetBarycenter.integrable_dist_sq`). -/
theorem integral_dist_sq_add_dist_sq_le [IsCATZeroSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {b : X} (hb : IsFrechetBarycenter 2 μ b) (z : X) :
    ∫ w, dist b w ^ 2 ∂μ + dist b z ^ 2 ≤ ∫ w, dist z w ^ 2 ∂μ := by
  have h := hb.integral_dist_sq_add_dist_sq_mul_le z
  rwa [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] at h

end TauCeti.IsFrechetBarycenter

end Variance

namespace MeasureTheory

section Existence

/-- **Existence of quadratic Fréchet barycenters on complete $\mathrm{CAT}(0)$ spaces (Sturm).**
Without any `ProperSpace` assumption, on a complete $\mathrm{CAT}(0)$ pseudometric space every
measure $\mu$ whose quadratic Fréchet radius is finite at some point admits a quadratic Fréchet
barycenter. -/
theorem exists_isFrechetBarycenter_two_of_complete {X : Type*} [PseudoMetricSpace X]
    [CompleteSpace X] [IsCATZeroSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} (h₀ : ∃ x₀, frechetRadius 2 μ x₀ ≠ ⊤) :
    ∃ b, IsFrechetBarycenter 2 μ b := by
  obtain ⟨x₀, hx₀⟩ := h₀
  by_cases hμ : μ = 0
  · refine ⟨x₀, ?_⟩
    simp [isFrechetBarycenter_iff, isFrechetMinimizer_iff, frechetRadius_def, hμ]
  have hμ_univ : μ univ ≠ 0 := mt Measure.measure_univ_eq_zero.1 hμ
  have hm (w : X) : AEMeasurable (fun y ↦ edist w y) μ :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  set I : ℝ≥0∞ := ⨅ x : X, frechetPower 2 μ x
  have hpow₀ : frechetPower 2 μ x₀ ≠ ⊤ := by
    rw [← frechetRadius_rpow_eq_frechetPower two_ne_zero ENNReal.ofNat_ne_top (hm x₀)]
    exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hx₀
  have hI_top : I ≠ ⊤ := ne_top_of_le_ne_top hpow₀ (iInf_le _ x₀)
  have hchoose (n : ℕ) : ∃ x : X, frechetPower 2 μ x < I + ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (n + 1 : ℝ)) :=
      ENNReal.ofReal_pos.2 (by positivity)
    exact iInf_lt_iff.1 (ENNReal.lt_add_right hI_top hpos.ne')
  choose u hu_lt using hchoose
  have hu_ge (n : ℕ) : I ≤ frechetPower 2 μ (u n) := iInf_le _ (u n)
  have hu_top (n : ℕ) : frechetPower 2 μ (u n) ≠ ⊤ :=
    ne_top_of_lt ((hu_lt n).trans_le (le_of_lt (ENNReal.add_lt_top.2
      ⟨hI_top.lt_top, ENNReal.ofReal_lt_top⟩)))
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    by_cases hfin : μ univ = ⊤
    · refine ⟨0, fun j _ k _ ↦ ?_⟩
      obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment (u j) (u k)
      have hseg := hγ.frechetPower_two_add_le μ (t := 1 / 2) ⟨by norm_num, by norm_num⟩
      have hrhs_top : ENNReal.ofReal (1 - (1 / 2 : ℝ)) * frechetPower 2 μ (u j) +
          ENNReal.ofReal (1 / 2 : ℝ) * frechetPower 2 μ (u k) ≠ ⊤ :=
        ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hu_top j),
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hu_top k)⟩
      have hmid_top : ENNReal.ofReal ((1 / 2 : ℝ) * (1 - 1 / 2)) * edist (u j) (u k) ^ 2 *
          μ univ ≠ ⊤ :=
        ne_top_of_le_ne_top hrhs_top (le_add_self.trans hseg)
      have hed0 : edist (u j) (u k) = 0 := by
        by_contra hne
        have hpos : ENNReal.ofReal ((1 / 2 : ℝ) * (1 - 1 / 2)) * edist (u j) (u k) ^ 2 ≠ 0 :=
          mul_ne_zero (ENNReal.ofReal_pos.2 (by norm_num)).ne' (pow_ne_zero 2 hne)
        rw [hfin, ENNReal.mul_top hpos] at hmid_top
        exact hmid_top rfl
      have hd0 : dist (u j) (u k) = 0 := by
        rw [dist_edist, hed0, ENNReal.toReal_zero]
      linarith
    · set M : ℝ := (μ univ).toReal
      have hM : 0 < M := ENNReal.toReal_pos hμ_univ hfin
      obtain ⟨N, hN⟩ := exists_nat_gt (4 / (M * ε ^ 2))
      refine ⟨N, fun j hj k hk ↦ ?_⟩
      obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment (u j) (u k)
      have hseg := hγ.frechetPower_two_add_le μ (t := 1 / 2) ⟨by norm_num, by norm_num⟩
      have hle : I + ENNReal.ofReal ((1 / 2 : ℝ) * (1 - 1 / 2)) * edist (u j) (u k) ^ 2 *
            μ univ ≤
          ENNReal.ofReal (1 - (1 / 2 : ℝ)) * frechetPower 2 μ (u j) +
            ENNReal.ofReal (1 / 2 : ℝ) * frechetPower 2 μ (u k) :=
        (add_le_add (iInf_le _ (γ (1 / 2))) le_rfl).trans hseg
      have hlhs_top : I + ENNReal.ofReal ((1 / 2 : ℝ) * (1 - 1 / 2)) * edist (u j) (u k) ^ 2 *
          μ univ ≠ ⊤ :=
        ENNReal.add_ne_top.2 ⟨hI_top, ENNReal.mul_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (edist_ne_top _ _))) hfin⟩
      have hrhs_top : ENNReal.ofReal (1 - (1 / 2 : ℝ)) * frechetPower 2 μ (u j) +
          ENNReal.ofReal (1 / 2 : ℝ) * frechetPower 2 μ (u k) ≠ ⊤ :=
        ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hu_top j),
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hu_top k)⟩
      have hreal := (ENNReal.toReal_le_toReal hlhs_top hrhs_top).2 hle
      rw [ENNReal.toReal_add hI_top
          (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.pow_ne_top (edist_ne_top _ _))) hfin),
        ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hu_top j))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hu_top k)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ← dist_edist,
        ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
        ENNReal.toReal_ofReal (by norm_num)] at hreal
      have hbound (n : ℕ) (hn : N ≤ n) :
          (frechetPower 2 μ (u n)).toReal < I.toReal + 1 / (N + 1 : ℝ) := by
        have hlt := (ENNReal.toReal_lt_toReal (hu_top n)
          (ENNReal.add_ne_top.2 ⟨hI_top, ENNReal.ofReal_ne_top⟩)).2 (hu_lt n)
        rw [ENNReal.toReal_add hI_top ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by positivity)] at hlt
        have hinv : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        linarith
      have hbj := hbound j hj
      have hbk := hbound k hk
      have hN_lt : 1 / (N + 1 : ℝ) < (1 / 4) * ε ^ 2 * M := by
        have hden : 0 < M * ε ^ 2 := mul_pos hM (sq_pos_of_pos hε)
        rw [div_lt_iff₀ hden] at hN
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < N + 1)]
        nlinarith
      have hsq : dist (u j) (u k) ^ 2 < ε ^ 2 := by
        have hmul : (1 / 4 : ℝ) * dist (u j) (u k) ^ 2 * M < (1 / 4 : ℝ) * ε ^ 2 * M := by
          linarith
        nlinarith
      nlinarith [dist_nonneg (x := u j) (y := u k)]
  obtain ⟨b, hub⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hmeas (n : ℕ) : Measurable (fun w : X ↦ edist (u n) w ^ 2) :=
    (continuous_const.edist continuous_id).measurable.pow_const 2
  have hfatou : frechetPower 2 μ b ≤ liminf (fun n ↦ frechetPower 2 μ (u n)) atTop := by
    simp only [frechetPower_def, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    calc ∫⁻ w, edist b w ^ 2 ∂μ
        = ∫⁻ w, liminf (fun n ↦ edist (u n) w ^ 2) atTop ∂μ := by
          refine lintegral_congr fun w ↦ ?_
          have hlim : Tendsto (fun n ↦ edist (u n) w ^ 2) atTop (𝓝 (edist b w ^ 2)) :=
            ((ENNReal.continuous_pow 2).comp
              (continuous_id.edist continuous_const)).continuousAt.tendsto.comp hub
          exact hlim.liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ w, edist (u n) w ^ 2 ∂μ) atTop :=
          lintegral_liminf_le hmeas
  have hF_lim : Tendsto (fun n ↦ frechetPower 2 μ (u n)) atTop (𝓝 I) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hu_ge
      fun n ↦ (hu_lt n).le
    have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
      have hc : Tendsto (ENNReal.ofReal ∘ fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop
          (𝓝 (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using hc
    simpa only [add_zero] using tendsto_const_nhds.add h0
  rw [hF_lim.liminf_eq] at hfatou
  refine ⟨b, (isFrechetBarycenter_iff_forall_frechetPower_le two_ne_zero ENNReal.ofNat_ne_top hm).2
    ⟨?_, fun z ↦ hfatou.trans (iInf_le _ z)⟩⟩
  intro htop
  have hpow := frechetRadius_rpow_eq_frechetPower two_ne_zero ENNReal.ofNat_ne_top (hm b)
  rw [htop, ENNReal.toReal_ofNat, ENNReal.top_rpow_of_pos (by norm_num)] at hpow
  exact hI_top (top_le_iff.1 (hpow ▸ hfatou))

/-- **Existence and uniqueness of quadratic Fréchet barycenters on Hadamard spaces.** On a complete
$\mathrm{CAT}(0)$ metric space, every nonzero measure $\mu$ whose quadratic Fréchet radius is
finite at some point admits a unique quadratic Fréchet barycenter. -/
theorem existsUnique_isFrechetBarycenter_two_of_complete {X : Type*} [MetricSpace X]
    [CompleteSpace X] [IsCATZeroSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [NeZero μ] (h₀ : ∃ x₀, frechetRadius 2 μ x₀ ≠ ⊤) :
    ∃! b, IsFrechetBarycenter 2 μ b := by
  obtain ⟨b, hb⟩ := exists_isFrechetBarycenter_two_of_complete h₀
  exact ⟨b, hb, fun b' hb' ↦
    subsingleton_frechetBarycenters_two μ (mem_frechetBarycenters.2 hb')
      (mem_frechetBarycenters.2 hb)⟩

/-- On a pseudometric space with a finite measure $\mu$ having finite second moment about some
point, minimizing the Bochner integral $z \mapsto \int d(z, w)^2\, d\mu(w)$ over all of $X$ is
equivalent to being a quadratic Fréchet barycenter. -/
theorem isMinOn_integral_dist_sq_iff_isFrechetBarycenter_two {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (h₀ : ∃ x₀, Integrable (fun w ↦ dist x₀ w ^ 2) μ) (b : X) :
    IsMinOn (fun z ↦ ∫ w, dist z w ^ 2 ∂μ) univ b ↔ IsFrechetBarycenter 2 μ b := by
  obtain ⟨x₀, hx₀⟩ := h₀
  have hrad₀ : frechetRadius 2 μ x₀ ≠ ⊤ :=
    (integrable_dist_sq_iff_frechetRadius_two_ne_top x₀).1 hx₀
  have hrad (z : X) : frechetRadius 2 μ z ≠ ⊤ :=
    frechetRadius_two_ne_top_of_isFiniteMeasure hrad₀ z
  have hm (z : X) : AEMeasurable (fun y ↦ edist z y) μ :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hpow (z : X) : frechetPower 2 μ z ≠ ⊤ := by
    rw [← frechetRadius_rpow_eq_frechetPower two_ne_zero ENNReal.ofNat_ne_top (hm z)]
    exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (hrad z)
  rw [isFrechetBarycenter_iff_forall_frechetPower_le two_ne_zero ENNReal.ofNat_ne_top hm,
    and_iff_right (hrad b)]
  simp only [isMinOn_univ_iff, integral_dist_sq_eq_toReal_frechetPower_two]
  exact forall_congr' fun z ↦ ENNReal.toReal_le_toReal (hpow b) (hpow z)

/-- **Existence and uniqueness of Bochner-integral quadratic Fréchet minimizers on Hadamard
spaces.** On a complete $\mathrm{CAT}(0)$ metric space, for every nonzero finite measure $\mu$ (in
particular, every probability measure) with finite second moment about some point, there exists a
unique global minimizer of $z \mapsto \int d(z, w)^2\, d\mu(w)$. -/
theorem existsUnique_isMinOn_integral_dist_sq_of_complete {X : Type*} [MetricSpace X]
    [CompleteSpace X] [IsCATZeroSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ]
    (h₀ : ∃ x₀, Integrable (fun w ↦ dist x₀ w ^ 2) μ) :
    ∃! b : X, IsMinOn (fun z ↦ ∫ w, dist z w ^ 2 ∂μ) univ b := by
  obtain ⟨x₀, hx₀⟩ := h₀
  have hrad : ∃ x₀, frechetRadius 2 μ x₀ ≠ ⊤ :=
    ⟨x₀, (integrable_dist_sq_iff_frechetRadius_two_ne_top x₀).1 hx₀⟩
  obtain ⟨b, hb, huniq⟩ := existsUnique_isFrechetBarycenter_two_of_complete hrad
  refine ⟨b, (isMinOn_integral_dist_sq_iff_isFrechetBarycenter_two ⟨x₀, hx₀⟩ b).2 hb,
    fun b' hb' ↦ huniq b'
      ((isMinOn_integral_dist_sq_iff_isFrechetBarycenter_two ⟨x₀, hx₀⟩ b').1 hb')⟩

end Existence

/-! ### Examples of quadratic Fréchet barycenters on $\mathbb{R}$ -/

/-- Exact characterization of quadratic Fréchet barycenters of the symmetric two-point probability
measure $\frac{1}{2}\delta_0 + \frac{1}{2}\delta_2$ on $\mathbb{R}$: $b = 1$ is the unique
barycenter. -/
theorem isFrechetBarycenter_two_half_dirac_iff (b : ℝ) :
    IsFrechetBarycenter 2
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 2) b ↔
      b = 1 := by
  set μ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 2
  have hμ_eq : μ = ∑ i : Fin 2, (fun _ ↦ (1 / 2 : ℝ≥0∞)) i • Measure.dirac (![(0 : ℝ), 2] i) := by
    simp [μ, Fin.sum_univ_two]
  have hpow (x : ℝ) : frechetPower 2 μ x = ENNReal.ofReal ((x ^ 2 + (x - 2) ^ 2) / 2) := by
    rw [hμ_eq, frechetPower_sum_smul_dirac, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat,
      smul_eq_mul, edist_dist, Real.dist_eq, sub_zero]
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [hhalf, ← ENNReal.ofReal_pow (abs_nonneg x), ← ENNReal.ofReal_pow (abs_nonneg (x - 2)),
      sq_abs, sq_abs, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hm (w : ℝ) : AEMeasurable (fun y ↦ edist w y) μ :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hrad (x : ℝ) : frechetRadius 2 μ x ≠ ⊤ := by
    intro htop
    have heq := frechetRadius_rpow_eq_frechetPower two_ne_zero ENNReal.ofNat_ne_top (hm x)
    rw [htop, ENNReal.toReal_ofNat, ENNReal.top_rpow_of_pos (by norm_num), hpow] at heq
    exact ENNReal.ofReal_ne_top heq.symm
  rw [isFrechetBarycenter_iff_forall_frechetPower_le two_ne_zero ENNReal.ofNat_ne_top hm,
    and_iff_right (hrad b)]
  constructor
  · intro hmin
    have h1 := hmin 1
    rw [hpow b, hpow 1, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h1
    nlinarith [sq_nonneg (b - 1)]
  · rintro rfl z
    rw [hpow 1, hpow z, ENNReal.ofReal_le_ofReal_iff (by positivity)]
    nlinarith [sq_nonneg (z - 1)]

/-- On $\mathbb{R}$, $b = 1$ is a quadratic Fréchet barycenter of
$\frac{1}{2}\delta_0 + \frac{1}{2}\delta_2$. -/
theorem isFrechetBarycenter_two_one_half_dirac :
    IsFrechetBarycenter 2
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 2) 1 :=
  (isFrechetBarycenter_two_half_dirac_iff 1).2 rfl

/-- On $\mathbb{R}$, $b = 0$ is not a quadratic Fréchet barycenter of
$\frac{1}{2}\delta_0 + \frac{1}{2}\delta_2$. -/
theorem not_isFrechetBarycenter_two_zero_half_dirac :
    ¬ IsFrechetBarycenter 2
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 2) 0 := by
  rw [isFrechetBarycenter_two_half_dirac_iff]
  norm_num

end MeasureTheory

/-! ### Closedness, convexity, and projection onto the 1D Wasserstein quantile cone -/

namespace MeasureTheory

open TauCeti TauCeti.WassersteinSpace

/-- The image of `quantileLp` in $L^p(0, 1)$ is nonempty for every exponent $p \in [0, \infty]$. -/
theorem nonempty_range_quantileLp {p : ℝ≥0∞} :
    (range (quantileLp (p := p))).Nonempty :=
  ⟨quantileLp (mk (diracProba (0 : ℝ)) (hasFiniteMoment_dirac p 0)), _, rfl⟩

/-- The image of `quantileLp` in $L^2(0, 1)$ is nonempty. -/
theorem nonempty_range_quantileLp_two :
    (range (quantileLp (p := 2))).Nonempty :=
  nonempty_range_quantileLp

/-- For every exponent $p$, the image of `quantileLp` in $L^p(0, 1)$ is a convex subset of
$L^p(0, 1)$. -/
theorem convex_range_quantileLp {p : ℝ≥0∞} :
    Convex ℝ (range (quantileLp (p := p))) := by
  intro f₁ hf₁ f₂ hf₂ a b ha hb _
  rw [range_quantileLp] at hf₁ hf₂ ⊢
  obtain ⟨g₁, hg₁, hfg₁⟩ := hf₁
  obtain ⟨g₂, hg₂, hfg₂⟩ := hf₂
  refine ⟨fun t ↦ a * g₁ t + b * g₂ t, fun s hs t ht hst ↦
      add_le_add (mul_le_mul_of_nonneg_left (hg₁ hs ht hst) ha)
        (mul_le_mul_of_nonneg_left (hg₂ hs ht hst) hb), ?_⟩
  filter_upwards [Lp.coeFn_add (a • f₁) (b • f₂), Lp.coeFn_smul a f₁, Lp.coeFn_smul b f₂,
    hfg₁, hfg₂] with t hadd hsmul₁ hsmul₂ h₁ h₂
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsmul₁ hsmul₂
  rw [hadd, hsmul₁, hsmul₂, h₁, h₂]

/-- The image of `quantileLp` in $L^2(0, 1)$ is convex. -/
theorem convex_range_quantileLp_two :
    Convex ℝ (range (quantileLp (p := 2))) :=
  convex_range_quantileLp

/-- For every exponent $1 \le p \le \infty$, the image of `quantileLp` is closed in
$L^p(0, 1)$. -/
theorem isClosed_range_quantileLp {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    IsClosed (range (quantileLp (p := p))) := by
  refine IsSeqClosed.isClosed fun u f hu hlim ↦ ?_
  obtain ⟨ns, _, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hrep (k : ℕ) : ∃ g : ℝ → ℝ, MonotoneOn g (Ioo 0 1) ∧
      (u (ns k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g := by
    have hk := hu (ns k)
    rw [range_quantileLp] at hk
    exact hk
  choose g hg_mono hg_ae using hrep
  have hgood : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      t ∈ Ioo (0 : ℝ) 1 ∧ Tendsto (fun k ↦ u (ns k) t) atTop (𝓝 (f t)) ∧
        ∀ k, u (ns k) t = g k t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hns_ae, ae_all_iff.2 hg_ae] with
      t ht hlim_t hgk
    exact ⟨ht, hlim_t, hgk⟩
  set S : Set ℝ :=
    {t ∈ Ioo (0 : ℝ) 1 |
      Tendsto (fun k ↦ u (ns k) t) atTop (𝓝 (f t)) ∧ ∀ k, u (ns k) t = g k t}
  have hf_mono : MonotoneOn (f : ℝ → ℝ) S := by
    intro s hs t ht hst
    refine le_of_tendsto_of_tendsto hs.2.1 ht.2.1 (Eventually.of_forall fun k ↦ ?_)
    dsimp only
    rw [hs.2.2 k, ht.2.2 k]
    exact hg_mono k hs.1 ht.1 hst
  obtain ⟨g₀, hg₀_mono, hg₀_ae⟩ :=
    exists_monotoneOn_ae_eq_of_monotoneOn_ae (S := S) (fun _ ht ↦ ht.1) hgood hf_mono
  rw [range_quantileLp]
  exact ⟨g₀, hg₀_mono, hg₀_ae⟩

/-- The image of `quantileLp` is closed in $L^2(0, 1)$. -/
theorem isClosed_range_quantileLp_two :
    IsClosed (range (quantileLp (p := 2))) :=
  isClosed_range_quantileLp

/-- Every $h \in L^2(0, 1)$ admits a unique best approximation $\nu \in P_2(\mathbb{R})$
minimizing $\|Q_\mu - h\|_{L^2(0, 1)}^2$. -/
theorem existsUnique_isMinOn_dist_sq_quantileLp_two
    (h : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∃! ν : WassersteinSpace 2 ℝ, IsMinOn (fun μ ↦ ‖quantileLp μ - h‖ ^ 2) univ ν := by
  set K : Set (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) := range (quantileLp (p := 2))
  obtain ⟨v, hvK, hv_min⟩ := exists_norm_eq_iInf_of_complete_convex
    nonempty_range_quantileLp_two isClosed_range_quantileLp_two.isComplete
    convex_range_quantileLp_two h
  obtain ⟨ν, rfl⟩ := hvK
  have hν_min : IsMinOn (fun μ ↦ ‖quantileLp μ - h‖ ^ 2) univ ν := by
    rw [isMinOn_univ_iff]
    intro μ
    have hle : ‖h - quantileLp ν‖ ≤ ‖h - quantileLp μ‖ := by
      rw [hv_min]
      exact ciInf_le (f := fun w : K ↦ ‖h - (w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))‖)
        ⟨0, forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ ⟨quantileLp μ, μ, rfl⟩
    rw [norm_sub_rev (quantileLp ν) h, norm_sub_rev (quantileLp μ) h]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  refine ⟨ν, hν_min, fun ν' hν' ↦ ?_⟩
  have heq_sq : ‖quantileLp ν' - h‖ ^ 2 = ‖quantileLp ν - h‖ ^ 2 :=
    le_antisymm ((isMinOn_univ_iff.1 hν') ν) ((isMinOn_univ_iff.1 hν_min) ν')
  set x := quantileLp ν
  set y := quantileLp ν'
  have hmK : (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y ∈ K :=
    convex_range_quantileLp_two ⟨ν, rfl⟩ ⟨ν', rfl⟩ (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨η, hη⟩ := hmK
  have hmid_le : ‖x - h‖ ^ 2 ≤ ‖((2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y) - h‖ ^ 2 := by
    simpa only [hη] using (isMinOn_univ_iff.1 hν_min) η
  have hpar := parallelogram_law_with_norm ℝ (x - h) (y - h)
  have hsum : (x - h) + (y - h) = (2 : ℝ) • (((2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y) - h) := by
    rw [smul_sub, smul_add, smul_smul, smul_smul]
    norm_num
    rw [two_smul]
    abel
  have hdiff : (x - h) - (y - h) = x - y := sub_sub_sub_cancel_right x y h
  rw [hsum, hdiff, norm_smul, Real.norm_ofNat, mul_pow] at hpar
  have hxy0 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact isometry_quantileLp.injective (sub_eq_zero.1 (norm_eq_zero.1 hxy0)).symm

/-- **Hilbert obtuse-angle inequality for the Wasserstein-$2$ quantile projection.** If
$\nu \in P_2(\mathbb{R})$ minimizes $\mu \mapsto \|Q_\mu - h\|_{L^2(0, 1)}^2$, then for every
$\mu \in P_2(\mathbb{R})$,
$\|Q_\nu - h\|_{L^2(0, 1)}^2 + W_2(\nu, \mu)^2 \le \|Q_\mu - h\|_{L^2(0, 1)}^2$. -/
theorem norm_sub_sq_add_dist_sq_le_of_isMinOn_quantileLp_two
    {h : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))} {ν : WassersteinSpace 2 ℝ}
    (hν : IsMinOn (fun μ ↦ ‖quantileLp μ - h‖ ^ 2) univ ν) (μ : WassersteinSpace 2 ℝ) :
    ‖quantileLp ν - h‖ ^ 2 + dist ν μ ^ 2 ≤ ‖quantileLp μ - h‖ ^ 2 := by
  rw [← dist_quantileLp ν μ, dist_eq_norm]
  refine add_le_of_forall_Ioo_add_one_sub_mul_le (sq_nonneg _) fun t ht ↦ ?_
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2.le
  obtain ⟨η, hη⟩ := convex_range_quantileLp_two ⟨ν, rfl⟩ ⟨μ, rfl⟩ h1t ht.1.le (sub_add_cancel 1 t)
  have hmin : ‖quantileLp ν - h‖ ^ 2 ≤ ‖((1 - t) • quantileLp ν + t • quantileLp μ) - h‖ ^ 2 := by
    simpa only [hη] using (isMinOn_univ_iff.1 hν) η
  have hcomb : ((1 - t) • quantileLp ν + t • quantileLp μ) - h =
      (quantileLp ν - h) + t • (quantileLp μ - quantileLp ν) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hexp : ‖((1 - t) • quantileLp ν + t • quantileLp μ) - h‖ ^ 2 =
      (1 - t) * ‖quantileLp ν - h‖ ^ 2 + t * ‖quantileLp μ - h‖ ^ 2 -
        t * (1 - t) * ‖quantileLp ν - quantileLp μ‖ ^ 2 := by
    have hdiff : quantileLp μ - h = (quantileLp ν - h) + (quantileLp μ - quantileLp ν) := by abel
    have h1 := norm_add_sq_real (quantileLp ν - h) (t • (quantileLp μ - quantileLp ν))
    have h2 := norm_add_sq_real (quantileLp ν - h) (quantileLp μ - quantileLp ν)
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.1.le, mul_pow] at h1
    rw [hcomb, h1, hdiff, h2, norm_sub_rev (quantileLp μ) (quantileLp ν)]
    ring
  have ht_ineq :
      t * (‖quantileLp ν - h‖ ^ 2 + (1 - t) * ‖quantileLp ν - quantileLp μ‖ ^ 2) ≤
        t * ‖quantileLp μ - h‖ ^ 2 := by
    linarith
  exact le_of_mul_le_mul_left ht_ineq ht.1

/-! ### Examples for the Wasserstein-$2$ quantile cone in $L^2(0, 1)$ -/

/-- The identity map $t \mapsto t$ defines an element of $L^2(0, 1)$ lying in the range of
`quantileLp`. -/
theorem exists_ae_eq_id_mem_range_quantileLp_two :
    ∃ f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
      (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun t ↦ t) ∧
        f ∈ range (quantileLp (p := 2)) := by
  have hmem : MemLp (fun t : ℝ ↦ t) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine MemLp.of_bound continuous_id.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_pos ht.1]
    exact ht.2.le
  refine ⟨hmem.toLp (fun t ↦ t), hmem.coeFn_toLp, ?_⟩
  rw [range_quantileLp]
  exact ⟨fun t ↦ t, monotoneOn_id, hmem.coeFn_toLp⟩

/-- Any $L^2(0, 1)$ class agreeing almost everywhere with $t \mapsto -t$ lies outside the range of
`quantileLp`. -/
theorem notMem_range_quantileLp_two_of_ae_eq_neg_id
    {f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    (hf : (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun t ↦ -t)) :
    f ∉ range (quantileLp (p := 2)) := by
  rw [range_quantileLp]
  rintro ⟨g, hg_mono, hfg⟩
  have hS : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), t ∈ {t ∈ Ioo (0 : ℝ) 1 | -t = g t} := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hf, hfg] with t ht h1 h2
    exact ⟨ht, h1.symm.trans h2⟩
  obtain ⟨s, ⟨hs01, hsg⟩, _, hs_half⟩ :=
    nonempty_inter_Ioo_of_ae_mem hS le_rfl (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  obtain ⟨t, ⟨ht01, htg⟩, ht_half, _⟩ :=
    nonempty_inter_Ioo_of_ae_mem hS (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1) le_rfl
  have hst : s < t := hs_half.trans ht_half
  have hle : g s ≤ g t := hg_mono hs01 ht01 hst.le
  linarith

/-- The negated identity map $t \mapsto -t$ defines an element of $L^2(0, 1)$ lying outside the
range of `quantileLp`. -/
theorem exists_ae_eq_neg_id_notMem_range_quantileLp_two :
    ∃ f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
      (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun t ↦ -t) ∧
        f ∉ range (quantileLp (p := 2)) := by
  have hmem : MemLp (fun t : ℝ ↦ -t) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine MemLp.of_bound continuous_neg.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos ht.1]
    exact ht.2.le
  exact ⟨hmem.toLp (fun t ↦ -t), hmem.coeFn_toLp,
    notMem_range_quantileLp_two_of_ae_eq_neg_id hmem.coeFn_toLp⟩

end MeasureTheory
