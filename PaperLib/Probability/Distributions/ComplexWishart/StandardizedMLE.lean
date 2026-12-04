module

public import PaperLib.Probability.Distributions.ComplexWishart.SampleCorrelation

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Standardized Wishart Correlation Cubic, MLE Definitions, and Global Optimality

Standardized unit-variance complex and signed-real Wishart correlation MLEs and their exact
finite-sample optimality:

1. **Standardized cubic and unique root**: $P_{B, q}(r) = r^3 - q r^2 + (B - 1) r - q$, its
   strict monotonicity on $[0, \infty)$ for $0 < B$, $0 < q$, $2 q < B$, and its unique root
   `stdWishartCubicRoot B q` in $(0, 1)$.
2. **Standardized complex and signed-real MLEs**: `hermitianStdComplexCorrMLE`,
   `stdComplexWishartCorrMLE`, `hermitianStdRealCorrMLE`, `stdRealWishartCorrMLE`, pointwise
   open-disk/interval bounds, and Borel measurability.
3. **Global finite-sample MLE optimality**: global optimality and strict uniqueness over
   $\{\Sigma(1, 1, \rho) : \rho \in \mathbb{D}\}$ and $\{\Sigma(1, 1, r) : r \in (-1, 1)\}$.

## Main declarations

- `stdWishartCubic`, `existsUnique_root_stdWishartCubic`, `stdWishartCubicRoot`,
  `hermitianStdComplexCorrMLE`, `stdComplexWishartCorrMLE`, `hermitianStdRealCorrMLE`,
  `stdRealWishartCorrMLE`,
  `prod_scaledComplexWishart2PDFReal_corrCovMatrix2_one_le_stdComplexWishartCorrMLE`,
  `prod_scaledComplexWishart2PDFReal_eq_stdComplexWishartCorrMLE_iff`,
  `prod_scaledComplexWishart2PDFReal_le_stdRealWishartCorrMLE`,
  `prod_scaledComplexWishart2PDFReal_eq_stdRealWishartCorrMLE_iff`
-/

@[expose] public section

namespace ProbabilityTheory

open Filter Matrix MeasureTheory Real Set
open scoped BigOperators ComplexOrder ENNReal NNReal Topology

/-! ### Section 1: Standardized Cubic, Root Uniqueness, and Estimators -/

/-- Standardized Wishart correlation cubic polynomial
$P_{B, q}(r) = r^3 - q r^2 + (B - 1) r - q$. -/
noncomputable def stdWishartCubic (B q r : ℝ) : ℝ :=
  r ^ 3 - q * r ^ 2 + (B - 1) * r - q

lemma stdWishartCubic_def (B q r : ℝ) :
    stdWishartCubic B q r = r ^ 3 - q * r ^ 2 + (B - 1) * r - q := rfl

@[simp, grind =]
lemma stdWishartCubic_zero (B q : ℝ) : stdWishartCubic B q 0 = -q := by
  simp [stdWishartCubic_def]

@[simp, grind =]
lemma stdWishartCubic_one (B q : ℝ) : stdWishartCubic B q 1 = B - 2 * q := by
  simp [stdWishartCubic_def]; ring

/-- Derivative $P'_{B, q}(r) = 3 r^2 - 2 q r + (B - 1)$ of `stdWishartCubic B q` with respect to
$r$. -/
theorem hasDerivAt_stdWishartCubic (B q r : ℝ) :
    HasDerivAt (stdWishartCubic B q) (3 * r ^ 2 - 2 * q * r + (B - 1)) r := by
  refine (((((hasDerivAt_pow 3 r).sub ((hasDerivAt_pow 2 r).const_mul q)).add
    ((hasDerivAt_id r).const_mul (B - 1))).sub_const q).congr_of_eventuallyEq
    (.of_forall fun _ ↦ rfl)).congr_deriv ?_
  push_cast; ring

private noncomputable def stdWishartReduced (B r : ℝ) : ℝ :=
  r * (r ^ 2 + B - 1) / (1 + r ^ 2)

private lemma stdWishartCubic_eq_reduced (B q r : ℝ) :
    stdWishartCubic B q r = (1 + r ^ 2) * (stdWishartReduced B r - q) := by
  have hd : 1 + r ^ 2 ≠ 0 := by positivity
  rw [stdWishartCubic_def, stdWishartReduced]
  field_simp [hd]; ring

private lemma hasDerivAt_stdWishartReduced (B r : ℝ) :
    HasDerivAt (stdWishartReduced B)
      ((2 * r ^ 4 + 2 * r ^ 2 + (r ^ 2 + B - 1) * (1 - r ^ 2)) / (1 + r ^ 2) ^ 2) r := by
  have hd : 1 + r ^ 2 ≠ 0 := by positivity
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have hnum : HasDerivAt (fun x : ℝ ↦ x * (x ^ 2 + B - 1)) (1 * (r ^ 2 + B - 1) + r * (2 * r)) r :=
    (hasDerivAt_id r).mul ((hpow.add_const B).sub_const 1)
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (0 + 2 * r) r :=
    (hasDerivAt_const r 1).add hpow
  refine (hnum.div hden hd).congr_deriv ?_
  field_simp [hd]; ring

private lemma strictMonoOn_stdWishartReduced {B : ℝ} :
    StrictMonoOn (stdWishartReduced B) (Icc (√(max 0 (1 - B))) 1) := by
  set a := √(max 0 (1 - B))
  refine strictMonoOn_of_deriv_pos (convex_Icc a 1) ?_ fun r hr ↦ ?_
  · exact (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_stdWishartReduced B x).continuousAt).continuousOn
  · rw [interior_Icc] at hr
    rw [(hasDerivAt_stdWishartReduced B r).deriv]
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hr0 : 0 < r := lt_of_le_of_lt ha0 hr.1
    have hr1 : 0 < 1 - r ^ 2 := by nlinarith [hr.2, hr0]
    have ha_sq : a ^ 2 = max 0 (1 - B) := Real.sq_sqrt (le_max_left 0 (1 - B))
    have hquad : 0 < r ^ 2 + B - 1 := by
      have hsq_lt : a ^ 2 < r ^ 2 := by nlinarith [hr.1, ha0]
      linarith [le_max_right 0 (1 - B), ha_sq]
    exact div_pos (by positivity) (by positivity)

private lemma stdWishartReduced_base {B : ℝ} :
    stdWishartReduced B (√(max 0 (1 - B))) = 0 := by
  rcases le_or_gt (1 - B) 0 with hle | hgt
  · simp [stdWishartReduced, max_eq_left hle]
  · simp [stdWishartReduced, max_eq_right hgt.le, Real.sq_sqrt hgt.le]

/-- **Existence and uniqueness of the root in $(0, 1)$**: whenever $0 < B$, $0 < q$, and
$2 q < B$, there exists a unique $r \in (0, 1)$ solving `stdWishartCubic B q r = 0`. -/
theorem existsUnique_root_stdWishartCubic {B q : ℝ} (hB : 0 < B) (hq : 0 < q) (h2q : 2 * q < B) :
    ∃! r ∈ Ioo (0 : ℝ) 1, stdWishartCubic B q r = 0 := by
  set a := √(max 0 (1 - B))
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : a < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by rw [one_pow]; exact max_lt zero_lt_one (sub_lt_self 1 hB))
  have hcont : ContinuousOn (stdWishartReduced B) (Icc a 1) :=
    (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_stdWishartReduced B x).continuousAt).continuousOn
  have h_lo : stdWishartReduced B a ≤ q := by rw [stdWishartReduced_base]; exact hq.le
  have h_hi : q ≤ stdWishartReduced B 1 := by
    rw [stdWishartReduced]; norm_num; linarith
  obtain ⟨r, hr_icc, hr_red⟩ := intermediate_value_Icc ha1.le hcont ⟨h_lo, h_hi⟩
  have hr_gt_a : a < r := lt_of_le_of_ne hr_icc.1 fun h ↦ by
    rw [← h, stdWishartReduced_base] at hr_red; linarith
  have hr_lt_1 : r < 1 := lt_of_le_of_ne hr_icc.2 fun h ↦ by
    rw [h, stdWishartReduced] at hr_red; norm_num at hr_red; linarith
  have hr_ioo : r ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt ha0 hr_gt_a, hr_lt_1⟩
  have hr_cub : stdWishartCubic B q r = 0 := by
    rw [stdWishartCubic_eq_reduced, hr_red, sub_self, mul_zero]
  refine ⟨r, ⟨hr_ioo, hr_cub⟩, fun r' ⟨hr'_ioo, hr'_cub⟩ ↦ ?_⟩
  have hr'_red : stdWishartReduced B r' = q := by
    rw [stdWishartCubic_eq_reduced] at hr'_cub
    have hd : 1 + r' ^ 2 ≠ 0 := by positivity
    linarith [(mul_eq_zero.mp hr'_cub).resolve_left hd]
  have hr'_ge_a : a ≤ r' := by
    have hnum_pos : 0 < r' * (r' ^ 2 + B - 1) := by
      have hd : 0 < 1 + r' ^ 2 := by positivity
      have hdiv : 0 < r' * (r' ^ 2 + B - 1) / (1 + r' ^ 2) := by
        rw [← stdWishartReduced, hr'_red]; exact hq
      exact (div_pos_iff_of_pos_right hd).mp hdiv
    have hquad_pos : 0 < r' ^ 2 + B - 1 := by nlinarith [hr'_ioo.1]
    have hmax : max 0 (1 - B) ≤ r' ^ 2 := max_le (sq_nonneg r') (by linarith)
    exact (Real.sqrt_le_sqrt hmax).trans_eq (Real.sqrt_sq hr'_ioo.1.le)
  exact strictMonoOn_stdWishartReduced.injOn ⟨hr'_ge_a, hr'_ioo.2.le⟩ hr_icc
    (hr'_red.trans hr_red.symm)

/-- Unique root $r^*(B, q) \in (0, 1)$ of `stdWishartCubic B q r = 0` when $0 < B$, $0 < q$, and
$2 q < B$, totalized to $0$ otherwise. -/
noncomputable def stdWishartCubicRoot (B q : ℝ) : ℝ :=
  if h : 0 < B ∧ 0 < q ∧ 2 * q < B then
    Classical.choose (existsUnique_root_stdWishartCubic h.1 h.2.1 h.2.2)
  else 0

lemma stdWishartCubicRoot_def (B q : ℝ) :
    stdWishartCubicRoot B q =
      if h : 0 < B ∧ 0 < q ∧ 2 * q < B then
        Classical.choose (existsUnique_root_stdWishartCubic h.1 h.2.1 h.2.2)
      else 0 := rfl

/-- Specification of `stdWishartCubicRoot B q` inside the admissible domain $0 < B$, $0 < q$,
$2 q < B$. -/
theorem stdWishartCubicRoot_spec {B q : ℝ} (hB : 0 < B) (hq : 0 < q) (h2q : 2 * q < B) :
    stdWishartCubicRoot B q ∈ Ioo (0 : ℝ) 1 ∧
      stdWishartCubic B q (stdWishartCubicRoot B q) = 0 := by
  rw [stdWishartCubicRoot_def, dite_eq_left ⟨hB, hq, h2q⟩]
  exact (Classical.choose_spec (existsUnique_root_stdWishartCubic hB hq h2q)).1

/-- Uniqueness characterization of `stdWishartCubicRoot B q`: any $r \in (0, 1)$ solving
`stdWishartCubic B q r = 0` equals `stdWishartCubicRoot B q`. -/
theorem stdWishartCubicRoot_eq_of_mem_Ioo {B q r : ℝ} (hB : 0 < B) (hq : 0 < q)
    (h2q : 2 * q < B) (hr : r ∈ Ioo (0 : ℝ) 1) (heq : stdWishartCubic B q r = 0) :
    stdWishartCubicRoot B q = r := by
  have hspec := stdWishartCubicRoot_spec hB hq h2q
  exact (existsUnique_root_stdWishartCubic hB hq h2q).unique hspec ⟨hr, heq⟩

@[simp, grind =]
theorem stdWishartCubicRoot_of_nonpos_q {B q : ℝ} (hq : q ≤ 0) :
    stdWishartCubicRoot B q = 0 := by
  rw [stdWishartCubicRoot_def, dite_eq_right (fun h ↦ hq.not_gt h.2.1)]

private lemma stdWishartCubic_neg_of_lt_root {B q r : ℝ} (hB : 0 < B) (hq : 0 < q)
    (h2q : 2 * q < B) (hr0 : 0 ≤ r) (hrlt : r < stdWishartCubicRoot B q) :
    stdWishartCubic B q r < 0 := by
  set rstar := stdWishartCubicRoot B q
  have hspec := stdWishartCubicRoot_spec hB hq h2q
  have hrstar_red : stdWishartReduced B rstar = q := by
    have h0 := hspec.2
    rw [stdWishartCubic_eq_reduced] at h0
    have hd : 1 + rstar ^ 2 ≠ 0 := by positivity
    linarith [(mul_eq_zero.mp h0).resolve_left hd]
  set a := √(max 0 (1 - B))
  have hrstar_ge_a : a ≤ rstar := by
    have hd : 0 < 1 + rstar ^ 2 := by positivity
    have hdiv : 0 < rstar * (rstar ^ 2 + B - 1) / (1 + rstar ^ 2) := by
      rw [← stdWishartReduced, hrstar_red]; exact hq
    have hnum_pos : 0 < rstar * (rstar ^ 2 + B - 1) := (div_pos_iff_of_pos_right hd).mp hdiv
    have hquad_pos : 0 < rstar ^ 2 + B - 1 := by nlinarith [hspec.1.1]
    exact (Real.sqrt_le_sqrt (max_le (sq_nonneg rstar) (by linarith))).trans_eq
      (Real.sqrt_sq hspec.1.1.le)
  rw [stdWishartCubic_eq_reduced]
  refine mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr ?_)
  rcases le_or_gt r a with hra | har
  · have hred_np : stdWishartReduced B r ≤ 0 := by
      rw [stdWishartReduced]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      rcases le_or_gt (1 - B) 0 with hle | hgt
      · have ha0 : a = 0 := by simp [a, max_eq_left hle]
        have hr_eq0 : r = 0 := le_antisymm (hra.trans_eq ha0) hr0
        simp [hr_eq0]
      · have ha_sq : a ^ 2 = 1 - B := by simp [a, max_eq_right hgt.le, Real.sq_sqrt hgt.le]
        have hr_sq : r ^ 2 ≤ 1 - B := by nlinarith [hra, hr0, Real.sqrt_nonneg (max 0 (1 - B))]
        exact mul_nonpos_of_nonneg_of_nonpos hr0 (by linarith)
    exact hred_np.trans_lt hq
  · rw [← hrstar_red]
    exact strictMonoOn_stdWishartReduced ⟨har.le, (hrlt.trans hspec.1.2).le⟩
      ⟨hrstar_ge_a, hspec.1.2.le⟩ hrlt

private lemma stdWishartCubic_pos_of_root_lt {B q r : ℝ} (hB : 0 < B) (hq : 0 < q)
    (h2q : 2 * q < B) (hrgt : stdWishartCubicRoot B q < r) (hr1 : r ≤ 1) :
    0 < stdWishartCubic B q r := by
  set rstar := stdWishartCubicRoot B q
  have hspec := stdWishartCubicRoot_spec hB hq h2q
  have hrstar_red : stdWishartReduced B rstar = q := by
    have h0 := hspec.2
    rw [stdWishartCubic_eq_reduced] at h0
    have hd : 1 + rstar ^ 2 ≠ 0 := by positivity
    linarith [(mul_eq_zero.mp h0).resolve_left hd]
  set a := √(max 0 (1 - B))
  have hrstar_ge_a : a ≤ rstar := by
    have hd : 0 < 1 + rstar ^ 2 := by positivity
    have hdiv : 0 < rstar * (rstar ^ 2 + B - 1) / (1 + rstar ^ 2) := by
      rw [← stdWishartReduced, hrstar_red]; exact hq
    have hnum_pos : 0 < rstar * (rstar ^ 2 + B - 1) := (div_pos_iff_of_pos_right hd).mp hdiv
    have hquad_pos : 0 < rstar ^ 2 + B - 1 := by nlinarith [hspec.1.1]
    exact (Real.sqrt_le_sqrt (max_le (sq_nonneg rstar) (by linarith))).trans_eq
      (Real.sqrt_sq hspec.1.1.le)
  rw [stdWishartCubic_eq_reduced]
  refine mul_pos (by positivity) (sub_pos.mpr ?_)
  rw [← hrstar_red]
  exact strictMonoOn_stdWishartReduced ⟨hrstar_ge_a, hspec.1.2.le⟩
    ⟨hrstar_ge_a.trans hrgt.le, hr1⟩ hrgt

private lemma continuousWithinAt_stdWishartCubicRoot_Ioi {B₀ q₀ : ℝ} (hB₀ : 0 < B₀)
    (hq₀ : 0 < q₀) (h2q₀ : 2 * q₀ < B₀) :
    ContinuousAt (fun p : ℝ × ℝ ↦ stdWishartCubicRoot p.1 p.2) (B₀, q₀) := by
  let r₀ := stdWishartCubicRoot B₀ q₀
  have hspec := stdWishartCubicRoot_spec hB₀ hq₀ h2q₀
  have hr₀_01 : r₀ ∈ Ioo (0 : ℝ) 1 := hspec.1
  rw [Metric.continuousAt_iff]
  intro ε hε
  let η := min (min (r₀ / 2) ((1 - r₀) / 2)) (ε / 2)
  have hη : 0 < η :=
    lt_min (lt_min (by linarith [hr₀_01.1]) (by linarith [hr₀_01.2])) (by linarith)
  have hm_ioo : r₀ - η ∈ Ioo (0 : ℝ) 1 ∧ r₀ + η ∈ Ioo (0 : ℝ) 1 := by
    have h1 : η ≤ r₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : η ≤ (1 - r₀) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    refine ⟨⟨by linarith [hr₀_01.1], by linarith [hr₀_01.2]⟩,
      ⟨by linarith [hr₀_01.1], by linarith [hr₀_01.2]⟩⟩
  have hP_lo : stdWishartCubic B₀ q₀ (r₀ - η) < 0 :=
    stdWishartCubic_neg_of_lt_root hB₀ hq₀ h2q₀ hm_ioo.1.1.le (by linarith)
  have hP_hi : 0 < stdWishartCubic B₀ q₀ (r₀ + η) :=
    stdWishartCubic_pos_of_root_lt hB₀ hq₀ h2q₀ (by linarith) hm_ioo.2.2.le
  have hcont_lo : ContinuousAt (fun p : ℝ × ℝ ↦ stdWishartCubic p.1 p.2 (r₀ - η)) (B₀, q₀) := by
    unfold stdWishartCubic; fun_prop
  have hcont_hi : ContinuousAt (fun p : ℝ × ℝ ↦ stdWishartCubic p.1 p.2 (r₀ + η)) (B₀, q₀) := by
    unfold stdWishartCubic; fun_prop
  have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ 2 * p.2 < p.1} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ ↦ 2 * p.2) continuous_fst))
  have hm0 : ∀ᶠ p : ℝ × ℝ in 𝓝 (B₀, q₀), 0 < p.1 ∧ 0 < p.2 ∧ 2 * p.2 < p.1 :=
    hopen.mem_nhds (show (B₀, q₀) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ 2 * p.2 < p.1} from
      ⟨hB₀, hq₀, h2q₀⟩)
  have hev : ∀ᶠ p in 𝓝 (B₀, q₀),
      (0 < p.1 ∧ 0 < p.2 ∧ 2 * p.2 < p.1) ∧
        stdWishartCubic p.1 p.2 (r₀ - η) < 0 ∧
        0 < stdWishartCubic p.1 p.2 (r₀ + η) :=
    hm0.and
      ((hcont_lo.eventually (Iio_mem_nhds hP_lo)).and (hcont_hi.eventually (Ioi_mem_nhds hP_hi)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun {p} hp ↦ ?_⟩
  obtain ⟨⟨hpB, hpq, hp2q⟩, hp_lo, hp_hi⟩ := hball hp
  have hcont_r : ContinuousOn (stdWishartCubic p.1 p.2) (Icc (r₀ - η) (r₀ + η)) :=
    (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_stdWishartCubic p.1 p.2 x).continuousAt).continuousOn
  obtain ⟨r', hr'_icc, hr'_eq⟩ :=
    intermediate_value_Icc (by linarith : r₀ - η ≤ r₀ + η) hcont_r ⟨hp_lo.le, hp_hi.le⟩
  have hr'_ioo : r' ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hm_ioo.1.1 hr'_icc.1, lt_of_le_of_lt hr'_icc.2 hm_ioo.2.2⟩
  have hr_eq : stdWishartCubicRoot p.1 p.2 = r' :=
    stdWishartCubicRoot_eq_of_mem_Ioo hpB hpq hp2q hr'_ioo hr'_eq
  rw [hr_eq, Real.dist_eq]
  have hsub : |r' - r₀| ≤ η :=
    abs_sub_le_iff.mpr ⟨by linarith [hr'_icc.2], by linarith [hr'_icc.1]⟩
  exact hsub.trans_lt (by linarith [min_le_right (min (r₀ / 2) ((1 - r₀) / 2)) (ε / 2)])

private theorem continuousOn_stdWishartCubicRoot_domain :
    ContinuousOn (fun p : ℝ × ℝ ↦ stdWishartCubicRoot p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ 2 * p.2 < p.1} :=
  fun _ hp ↦ (continuousWithinAt_stdWishartCubicRoot_Ioi hp.1 hp.2.1 hp.2.2).continuousWithinAt

private theorem measurable_stdWishartCubicRoot :
    Measurable (fun p : ℝ × ℝ ↦ stdWishartCubicRoot p.1 p.2) := by
  classical
  have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ 2 * p.2 < p.1} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ ↦ 2 * p.2) continuous_fst))
  have heq : (fun p : ℝ × ℝ ↦ stdWishartCubicRoot p.1 p.2) =
      Set.piecewise {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ 2 * p.2 < p.1}
        (fun p : ℝ × ℝ ↦ stdWishartCubicRoot p.1 p.2) 0 := by
    funext p
    simp only [Set.piecewise]
    split_ifs with hp
    · rfl
    · rw [stdWishartCubicRoot_def,
        dite_eq_right (show ¬(0 < p.1 ∧ 0 < p.2 ∧ 2 * p.2 < p.1) from hp)]
      rfl
  rw [heq]
  exact continuousOn_stdWishartCubicRoot_domain.measurable_piecewise
    continuousOn_const hopen.measurableSet

/-- Standardized $2 \times 2$ complex Wishart correlation MLE on Hermitian coordinates
$x = ((s_1, s_2), z)$: equals $0$ when $B := s_1 + s_2 \le 2 \lVert z \rVert$ or when $z = 0$ and
$B \ge 1$; equals $\sqrt{1 - B}$ when $z = 0$ and $0 < B < 1$; and equals
$r^*(B, \lVert z \rVert) \cdot z / \lVert z \rVert$ when $z \ne 0$ and $B > 2 \lVert z \rVert$. -/
noncomputable def hermitianStdComplexCorrMLE (x : (ℝ × ℝ) × ℂ) : ℂ :=
  let B := x.1.1 + x.1.2
  let q := ‖x.2‖
  if B ≤ 2 * q then 0
  else if x.2 = 0 then (if B < 1 then (√(1 - B) : ℂ) else 0)
  else ((stdWishartCubicRoot B q / q : ℝ) : ℂ) * x.2

lemma hermitianStdComplexCorrMLE_def (x : (ℝ × ℝ) × ℂ) :
    hermitianStdComplexCorrMLE x =
      let B := x.1.1 + x.1.2
      let q := ‖x.2‖
      if B ≤ 2 * q then 0
      else if x.2 = 0 then (if B < 1 then (√(1 - B) : ℂ) else 0)
      else ((stdWishartCubicRoot B q / q : ℝ) : ℂ) * x.2 := rfl

@[simp, grind =]
lemma hermitianStdComplexCorrMLE_zero : hermitianStdComplexCorrMLE 0 = 0 := by
  simp [hermitianStdComplexCorrMLE_def]

private lemma isComplexPosDef2_cond_stdMLE {x : (ℝ × ℝ) × ℂ} (hx : IsComplexPosDef2 x) :
    0 < x.1.1 + x.1.2 ∧ 2 * ‖x.2‖ < x.1.1 + x.1.2 := by
  obtain ⟨h₁, h₂, hdet⟩ := (isComplexPosDef2_def x).mp hx
  have hsum : 0 < x.1.1 + x.1.2 := add_pos h₁ h₂
  have hsq : (2 * ‖x.2‖) ^ 2 < (x.1.1 + x.1.2) ^ 2 := by
    nlinarith [sq_nonneg (x.1.1 - x.1.2), hdet]
  exact ⟨hsum, by nlinarith [norm_nonneg x.2, hsum]⟩

/-- For every `x : (ℝ × ℝ) × ℂ`, `‖hermitianStdComplexCorrMLE x‖ < 1`. -/
theorem norm_hermitianStdComplexCorrMLE_lt_one (x : (ℝ × ℝ) × ℂ) :
    ‖hermitianStdComplexCorrMLE x‖ < 1 := by
  rw [hermitianStdComplexCorrMLE_def]
  dsimp only
  split_ifs with hle hz hB1
  · simp
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hB0 : 0 < x.1.1 + x.1.2 := by linarith [norm_nonneg x.2]
    exact (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  · simp
  · have hq : 0 < ‖x.2‖ := norm_pos_iff.mpr hz
    have hB : 0 < x.1.1 + x.1.2 := by linarith
    have h2q : 2 * ‖x.2‖ < x.1.1 + x.1.2 := not_le.mp hle
    have hspec := (stdWishartCubicRoot_spec hB hq h2q).1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos hspec.1, abs_of_pos hq, div_mul_cancel₀ _ hq.ne']
    exact hspec.2

/-- Measurability of `hermitianStdComplexCorrMLE`. -/
@[fun_prop]
theorem measurable_hermitianStdComplexCorrMLE : Measurable hermitianStdComplexCorrMLE := by
  unfold hermitianStdComplexCorrMLE
  have hm_B : Measurable (fun x : (ℝ × ℝ) × ℂ ↦ x.1.1 + x.1.2) := by fun_prop
  have hm_q : Measurable (fun x : (ℝ × ℝ) × ℂ ↦ ‖x.2‖) := by fun_prop
  have hm_r : Measurable (fun x : (ℝ × ℝ) × ℂ ↦ stdWishartCubicRoot (x.1.1 + x.1.2) ‖x.2‖) :=
    measurable_stdWishartCubicRoot.comp (hm_B.prodMk hm_q)
  refine Measurable.ite (measurableSet_le hm_B (measurable_const.mul hm_q)) measurable_const ?_
  refine Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) ?_ ?_
  · exact Measurable.ite (measurableSet_lt hm_B measurable_const)
      (Complex.measurable_ofReal.comp ((measurable_const.sub hm_B).sqrt)) measurable_const
  · exact (Complex.measurable_ofReal.comp (hm_r.div hm_q)).mul measurable_snd

/-- Empirical $N$-sample standardized complex Wishart correlation MLE
$\widehat{\rho}_N^{\mathrm{MLE}}(\omega) = \varrho_{\mathrm{MLE}}(\overline{x}_N(\omega))$. -/
noncomputable def stdComplexWishartCorrMLE {N : ℕ} (ω : Fin N → (ℝ × ℝ) × ℂ) : ℂ :=
  hermitianStdComplexCorrMLE (wishart2SampleMean ω)

lemma stdComplexWishartCorrMLE_def {N : ℕ} (ω : Fin N → (ℝ × ℝ) × ℂ) :
    stdComplexWishartCorrMLE ω = hermitianStdComplexCorrMLE (wishart2SampleMean ω) := rfl

@[simp, grind =]
lemma stdComplexWishartCorrMLE_zero (ω : Fin 0 → (ℝ × ℝ) × ℂ) : stdComplexWishartCorrMLE ω = 0 := by
  simp [stdComplexWishartCorrMLE_def]

/-- Measurability of `stdComplexWishartCorrMLE`. -/
@[fun_prop]
theorem measurable_stdComplexWishartCorrMLE {N : ℕ} :
    Measurable (stdComplexWishartCorrMLE (N := N)) :=
  measurable_hermitianStdComplexCorrMLE.comp measurable_wishart2SampleMean

/-- Pointwise unit-disk bound `‖stdComplexWishartCorrMLE ω‖ < 1` for every `ω`. -/
theorem norm_stdComplexWishartCorrMLE_lt_one {N : ℕ} (ω : Fin N → (ℝ × ℝ) × ℂ) :
    ‖stdComplexWishartCorrMLE ω‖ < 1 :=
  norm_hermitianStdComplexCorrMLE_lt_one (wishart2SampleMean ω)

/-- Signed-real standardized Wishart correlation MLE on Hermitian coordinates
$x = ((s_1, s_2), z)$: equals `Re (hermitianStdComplexCorrMLE ((s₁, s₂), (Re z : ℂ)))`. -/
noncomputable def hermitianStdRealCorrMLE (x : (ℝ × ℝ) × ℂ) : ℝ :=
  (hermitianStdComplexCorrMLE (x.1, (x.2.re : ℂ))).re

lemma hermitianStdRealCorrMLE_def (x : (ℝ × ℝ) × ℂ) :
    hermitianStdRealCorrMLE x = (hermitianStdComplexCorrMLE (x.1, (x.2.re : ℂ))).re := rfl

@[simp, grind =]
lemma hermitianStdRealCorrMLE_zero : hermitianStdRealCorrMLE 0 = 0 := by
  simp [hermitianStdRealCorrMLE_def, hermitianStdComplexCorrMLE_def]

/-- Pointwise interval bound `|hermitianStdRealCorrMLE x| < 1` for every `x`. -/
theorem abs_hermitianStdRealCorrMLE_lt_one (x : (ℝ × ℝ) × ℂ) :
    |hermitianStdRealCorrMLE x| < 1 :=
  (Complex.abs_re_le_norm _).trans_lt (norm_hermitianStdComplexCorrMLE_lt_one _)

/-- Measurability of `hermitianStdRealCorrMLE`. -/
@[fun_prop]
theorem measurable_hermitianStdRealCorrMLE : Measurable hermitianStdRealCorrMLE := by
  unfold hermitianStdRealCorrMLE
  have hm : Measurable (fun x : (ℝ × ℝ) × ℂ ↦ (x.1, (x.2.re : ℂ))) :=
    measurable_fst.prodMk
      (Complex.measurable_ofReal.comp (Complex.continuous_re.measurable.comp measurable_snd))
  exact Complex.continuous_re.measurable.comp (measurable_hermitianStdComplexCorrMLE.comp hm)

/-- Empirical $N$-sample signed-real standardized Wishart correlation MLE. -/
noncomputable def stdRealWishartCorrMLE {N : ℕ} (ω : Fin N → (ℝ × ℝ) × ℂ) : ℝ :=
  hermitianStdRealCorrMLE (wishart2SampleMean ω)

lemma stdRealWishartCorrMLE_def {N : ℕ} (ω : Fin N → (ℝ × ℝ) × ℂ) :
    stdRealWishartCorrMLE ω = hermitianStdRealCorrMLE (wishart2SampleMean ω) := rfl

@[simp, grind =]
lemma stdRealWishartCorrMLE_zero (ω : Fin 0 → (ℝ × ℝ) × ℂ) : stdRealWishartCorrMLE ω = 0 := by
  simp [stdRealWishartCorrMLE_def]

/-- Measurability of `stdRealWishartCorrMLE`. -/
@[fun_prop]
theorem measurable_stdRealWishartCorrMLE {N : ℕ} :
    Measurable (stdRealWishartCorrMLE (N := N)) :=
  measurable_hermitianStdRealCorrMLE.comp measurable_wishart2SampleMean

/-- Pointwise interval bound `|stdRealWishartCorrMLE ω| < 1` for every `ω`. -/
theorem abs_stdRealWishartCorrMLE_lt_one {N : ℕ} (ω : Fin N → (ℝ × ℝ) × ℂ) :
    |stdRealWishartCorrMLE ω| < 1 :=
  abs_hermitianStdRealCorrMLE_lt_one (wishart2SampleMean ω)

/-! ### Section 2: Global Finite-Sample MLE Optimality in Standardized Submodels -/

private lemma stdComplexNLL_eq {B : ℝ} (x : (ℝ × ℝ) × ℂ) (hB : B = x.1.1 + x.1.2) (ρ : ℂ) :
    Real.log (corrCovMatrix2 1 1 ρ).det.re +
        ((corrCovMatrix2 1 1 ρ)⁻¹ * hermitianFin2 x).trace.re =
      Real.log (1 - ‖ρ‖ ^ 2) + (B - 2 * (star ρ * x.2).re) / (1 - ‖ρ‖ ^ 2) := by
  rw [re_det_corrCovMatrix2 zero_le_one zero_le_one, one_mul, one_mul,
    corrCovMatrix2_def, show √((1 : ℝ) * 1) = 1 by simp, Complex.ofReal_one, one_mul,
    re_trace_inv_mul_hermitianFin2]
  simp [hB]; ring

private noncomputable def stdRadialProfile (B q r : ℝ) : ℝ :=
  Real.log (1 - r ^ 2) + (B - 2 * q * r) / (1 - r ^ 2)

private lemma hasDerivAt_stdRadialProfile (B q : ℝ) {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (stdRadialProfile B q) (2 * stdWishartCubic B q r / (1 - r ^ 2) ^ 2) r := by
  have hd_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (0 - 2 * r) r :=
    (hasDerivAt_const r 1).sub (by simpa using hasDerivAt_pow 2 r)
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x ^ 2)) ((0 - 2 * r) / (1 - r ^ 2)) r :=
    hd1.log hd_pos.ne'
  have hnum : HasDerivAt (fun x : ℝ ↦ B - 2 * q * x) (0 - 2 * q * 1) r :=
    (hasDerivAt_const r B).sub ((hasDerivAt_id r).const_mul (2 * q))
  have hquot := hnum.div hd1 hd_pos.ne'
  refine (hlog.add hquot).congr_deriv ?_
  rw [stdWishartCubic_def]
  field_simp [hd_pos.ne']; ring

private lemma stdRadialProfile_lt_of_lt_root {B q r : ℝ} (hB : 0 < B) (hq : 0 < q)
    (h2q : 2 * q < B) (hr0 : 0 ≤ r) (hrlt : r < stdWishartCubicRoot B q) :
    stdRadialProfile B q (stdWishartCubicRoot B q) < stdRadialProfile B q r := by
  let rstar := stdWishartCubicRoot B q
  have hspec := stdWishartCubicRoot_spec hB hq h2q
  have hderiv (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (stdRadialProfile B q) (2 * stdWishartCubic B q x / (1 - x ^ 2) ^ 2) x :=
    hasDerivAt_stdRadialProfile B q hx
  have hcont_sub : ContinuousOn (stdRadialProfile B q) (Icc r rstar) := fun x hx ↦
    (hderiv x ⟨by linarith [hx.1, hr0],
      by linarith [hx.2, hspec.1.2]⟩).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (stdRadialProfile B q)
    (fun x ↦ 2 * stdWishartCubic B q x / (1 - x ^ 2) ^ 2) hrlt hcont_sub
    fun x hx ↦ hderiv x ⟨by linarith [hx.1, hr0], by linarith [hx.2, hspec.1.2]⟩
  have hc_neg : stdWishartCubic B q c < 0 :=
    stdWishartCubic_neg_of_lt_root hB hq h2q (hr0.trans hc.1.le) hc.2
  have hden : 0 < (1 - c ^ 2) ^ 2 := by
    have : 0 < 1 - c ^ 2 := by nlinarith [hr0, hc.1, hc.2, hspec.1.2]
    positivity
  have hslope_neg : (stdRadialProfile B q rstar - stdRadialProfile B q r) / (rstar - r) < 0 := by
    rw [← hslope]; exact div_neg_of_neg_of_pos (by linarith) hden
  have hnum_neg : stdRadialProfile B q rstar - stdRadialProfile B q r < 0 := by
    simpa using (div_lt_iff₀ (sub_pos.mpr hrlt)).mp hslope_neg
  linarith

private lemma stdRadialProfile_lt_of_root_lt {B q r : ℝ} (hB : 0 < B) (hq : 0 < q)
    (h2q : 2 * q < B) (hrgt : stdWishartCubicRoot B q < r) (hr1 : r < 1) :
    stdRadialProfile B q (stdWishartCubicRoot B q) < stdRadialProfile B q r := by
  let rstar := stdWishartCubicRoot B q
  have hspec := stdWishartCubicRoot_spec hB hq h2q
  have hderiv (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (stdRadialProfile B q) (2 * stdWishartCubic B q x / (1 - x ^ 2) ^ 2) x :=
    hasDerivAt_stdRadialProfile B q hx
  have hcont_sub : ContinuousOn (stdRadialProfile B q) (Icc rstar r) := fun x hx ↦
    (hderiv x ⟨by linarith [hx.1, hspec.1.1],
      by linarith [hx.2, hr1]⟩).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (stdRadialProfile B q)
    (fun x ↦ 2 * stdWishartCubic B q x / (1 - x ^ 2) ^ 2) hrgt hcont_sub
    fun x hx ↦ hderiv x ⟨by linarith [hx.1, hspec.1.1], by linarith [hx.2, hr1]⟩
  have hc_pos : 0 < stdWishartCubic B q c :=
    stdWishartCubic_pos_of_root_lt hB hq h2q hc.1 (hc.2.trans hr1).le
  have hden : 0 < (1 - c ^ 2) ^ 2 := by
    have : 0 < 1 - c ^ 2 := by nlinarith [hspec.1.1, hc.1, hc.2, hr1]
    positivity
  have hslope_pos : 0 < (stdRadialProfile B q r - stdRadialProfile B q rstar) / (r - rstar) := by
    rw [← hslope]; exact div_pos (by linarith) hden
  have hnum_pos : 0 < stdRadialProfile B q r - stdRadialProfile B q rstar := by
    simpa using (lt_div_iff₀ (sub_pos.mpr hrgt)).mp hslope_pos
  linarith

private lemma stdRadialProfile_gt_root_of_ne {B q : ℝ} (hB : 0 < B) (hq : 0 < q) (h2q : 2 * q < B)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (hne : r ≠ stdWishartCubicRoot B q) :
    stdRadialProfile B q (stdWishartCubicRoot B q) < stdRadialProfile B q r := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact stdRadialProfile_lt_of_lt_root hB hq h2q hr.1 hlt
  · exact stdRadialProfile_lt_of_root_lt hB hq h2q hgt hr.2

private lemma stdRadialProfile_ge_root {B q : ℝ} (hB : 0 < B) (hq : 0 < q) (h2q : 2 * q < B)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    stdRadialProfile B q (stdWishartCubicRoot B q) ≤ stdRadialProfile B q r := by
  rcases eq_or_ne r (stdWishartCubicRoot B q) with rfl | hne
  · exact le_rfl
  · exact (stdRadialProfile_gt_root_of_ne hB hq h2q hr hne).le

private lemma star_mul_re_le_norm_mul {a b : ℂ} : (star a * b).re ≤ ‖a‖ * ‖b‖ := by
  have hre : (star a * b).re ≤ ‖star a * b‖ := Complex.re_le_norm _
  simpa [norm_mul, norm_star] using hre

private lemma star_mul_re_eq_norm_mul_iff {a b : ℂ} (hb : b ≠ 0) :
    (star a * b).re = ‖a‖ * ‖b‖ ↔ a = ((‖a‖ / ‖b‖ : ℝ) : ℂ) * b := by
  constructor
  · intro heq
    have hdiff_sq : ‖((‖b‖ : ℝ) : ℂ) * a - ((‖a‖ : ℝ) : ℂ) * b‖ ^ 2 = 0 := by
      have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hn]
      have hna := hn a; have hnb := hn b
      have hre_ab : (star a * b).re = a.re * b.re + a.im * b.im := by
        simp [RCLike.star_def, Complex.mul_re]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      have hid : (‖b‖ * a.re - ‖a‖ * b.re) ^ 2 + (‖b‖ * a.im - ‖a‖ * b.im) ^ 2 =
          ‖b‖ ^ 2 * (a.re ^ 2 + a.im ^ 2) + ‖a‖ ^ 2 * (b.re ^ 2 + b.im ^ 2) -
            2 * (‖a‖ * ‖b‖) * (a.re * b.re + a.im * b.im) := by ring
      rw [hid, ← hna, ← hnb, ← hre_ab, heq]; ring
    have hzero := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
    have hnb_ne : (((‖b‖ : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb)
    calc a = (((‖b‖ : ℝ) : ℂ) * a) / ((‖b‖ : ℝ) : ℂ) := (mul_div_cancel_left₀ a hnb_ne).symm
      _ = (((‖a‖ : ℝ) : ℂ) * b) / ((‖b‖ : ℝ) : ℂ) := by rw [hzero]
      _ = ((‖a‖ / ‖b‖ : ℝ) : ℂ) * b := by push_cast; ring
  · intro ha_eq
    have hb_ne : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
    have hnb : b.re ^ 2 + b.im ^ 2 = ‖b‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    conv_lhs => rw [ha_eq]
    simp only [RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, neg_mul, sub_neg_eq_add]
    calc (‖a‖ / ‖b‖ * b.re) * b.re + (‖a‖ / ‖b‖ * b.im) * b.im
        = ‖a‖ / ‖b‖ * (b.re ^ 2 + b.im ^ 2) := by ring
      _ = ‖a‖ / ‖b‖ * ‖b‖ ^ 2 := by rw [hnb]
      _ = ‖a‖ * ‖b‖ := by field_simp [hb_ne]

private lemma zero_case_nll_ge {B t : ℝ} (hB : 0 < B) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (if B < 1 then Real.log B + 1 else B) ≤ Real.log (1 - t) + B / (1 - t) := by
  have hd : 0 < 1 - t := by linarith
  split_ifs with hB1
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hB hd)
    have hlog_eq : Real.log (B / (1 - t)) = Real.log B - Real.log (1 - t) :=
      Real.log_div hB.ne' hd.ne'
    linarith
  · have hB_ge1 : 1 ≤ B := le_of_not_gt hB1
    have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hd)
    have hlog_inv : Real.log (1 / (1 - t)) = -Real.log (1 - t) := by
      rw [one_div, Real.log_inv]
    have hdiff : B / (1 - t) - (1 / (1 - t) - 1) - B = (B - 1) * t / (1 - t) := by
      field_simp [hd.ne']; ring
    have hnn : 0 ≤ (B - 1) * t / (1 - t) :=
      div_nonneg (mul_nonneg (by linarith) ht0) hd.le
    linarith

private lemma zero_case_nll_gt_of_B_ge_one {B t : ℝ} (hB1 : 1 ≤ B) (ht0 : 0 < t) (ht1 : t < 1) :
    B < Real.log (1 - t) + B / (1 - t) := by
  have hd : 0 < 1 - t := by linarith
  have hne : 1 / (1 - t) ≠ 1 := by
    intro h; have := (div_eq_iff hd.ne').mp h; linarith
  have hlog := log_lt_sub_one_of_pos_ne_one (one_div_pos.mpr hd) hne
  have hlog_inv : Real.log (1 / (1 - t)) = -Real.log (1 - t) := by
    rw [one_div, Real.log_inv]
  have hdiff : B / (1 - t) - (1 / (1 - t) - 1) - B = (B - 1) * t / (1 - t) := by
    field_simp [hd.ne']; ring
  have hnn : 0 ≤ (B - 1) * t / (1 - t) :=
    div_nonneg (mul_nonneg (by linarith) ht0.le) hd.le
  linarith

private lemma stdComplexNLL_nonzero_branch_eq {x : (ℝ × ℝ) × ℂ} (hx : IsComplexPosDef2 x)
    (hz : x.2 ≠ 0) :
    let B := x.1.1 + x.1.2
    let q := ‖x.2‖
    hermitianStdComplexCorrMLE x = ((stdWishartCubicRoot B q / q : ℝ) : ℂ) * x.2 ∧
      ‖hermitianStdComplexCorrMLE x‖ = stdWishartCubicRoot B q ∧
      (star (hermitianStdComplexCorrMLE x) * x.2).re = stdWishartCubicRoot B q * q := by
  obtain ⟨hB, h2q⟩ := isComplexPosDef2_cond_stdMLE hx
  set B := x.1.1 + x.1.2
  set q := ‖x.2‖
  have hq_pos : 0 < q := norm_pos_iff.mpr hz
  have hnotle : ¬ B ≤ 2 * q := by linarith
  have hmle_eq : hermitianStdComplexCorrMLE x = ((stdWishartCubicRoot B q / q : ℝ) : ℂ) * x.2 := by
    simp [hermitianStdComplexCorrMLE_def, hnotle, hz, B, q]
  have hmle_norm : ‖hermitianStdComplexCorrMLE x‖ = stdWishartCubicRoot B q := by
    rw [hmle_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (stdWishartCubicRoot_spec hB hq_pos h2q).1.1, abs_of_pos hq_pos,
      div_mul_cancel₀ _ hq_pos.ne']
  have hstar_mle : (star (hermitianStdComplexCorrMLE x) * x.2).re =
      stdWishartCubicRoot B q * q := by
    have hiff := (star_mul_re_eq_norm_mul_iff hz).mpr (by rw [hmle_norm]; exact hmle_eq)
    simpa [hmle_norm, q] using hiff
  exact ⟨hmle_eq, hmle_norm, hstar_mle⟩

private lemma stdComplexNLL_ge_mle (x : (ℝ × ℝ) × ℂ) (hx : IsComplexPosDef2 x) {ρ : ℂ}
    (hρ : ‖ρ‖ < 1) :
    Real.log (corrCovMatrix2 1 1 (hermitianStdComplexCorrMLE x)).det.re +
        ((corrCovMatrix2 1 1 (hermitianStdComplexCorrMLE x))⁻¹ * hermitianFin2 x).trace.re ≤
      Real.log (corrCovMatrix2 1 1 ρ).det.re +
        ((corrCovMatrix2 1 1 ρ)⁻¹ * hermitianFin2 x).trace.re := by
  obtain ⟨hB, h2q⟩ := isComplexPosDef2_cond_stdMLE hx
  rw [stdComplexNLL_eq x rfl ρ, stdComplexNLL_eq x rfl (hermitianStdComplexCorrMLE x)]
  by_cases hz : x.2 = 0
  · set B := x.1.1 + x.1.2
    have hnotle : ¬ B ≤ 2 * ‖x.2‖ := by simpa [hz] using hB
    have hleft : Real.log (1 - ‖hermitianStdComplexCorrMLE x‖ ^ 2) +
          (B - 2 * (star (hermitianStdComplexCorrMLE x) * x.2).re) /
            (1 - ‖hermitianStdComplexCorrMLE x‖ ^ 2) =
        if B < 1 then Real.log B + 1 else B := by
      rw [hermitianStdComplexCorrMLE_def, ite_eq_right hnotle, ite_eq_left hz]
      split_ifs with hB1
      · have hsq : ‖((√(1 - B) : ℝ) : ℂ)‖ ^ 2 = 1 - B := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (by linarith)]
        rw [hsq, hz]
        simp only [mul_zero, Complex.zero_re, sub_zero, sub_sub_cancel]
        field_simp [hB.ne']
      · rw [hz]; simp [B]
    have hright : Real.log (1 - ‖ρ‖ ^ 2) + (B - 2 * (star ρ * x.2).re) / (1 - ‖ρ‖ ^ 2) =
        Real.log (1 - ‖ρ‖ ^ 2) + B / (1 - ‖ρ‖ ^ 2) := by
      rw [hz]; simp
    rw [hleft, hright]
    exact zero_case_nll_ge hB (sq_nonneg ‖ρ‖) (by nlinarith [norm_nonneg ρ])
  · obtain ⟨_, hmle_norm, hstar_mle⟩ := stdComplexNLL_nonzero_branch_eq hx hz
    have hq_pos : 0 < ‖x.2‖ := norm_pos_iff.mpr hz
    have hstep1 := stdRadialProfile_ge_root hB hq_pos h2q ⟨norm_nonneg ρ, hρ⟩
    have hstep2 : stdRadialProfile (x.1.1 + x.1.2) ‖x.2‖ ‖ρ‖ ≤
        Real.log (1 - ‖ρ‖ ^ 2) + (x.1.1 + x.1.2 - 2 * (star ρ * x.2).re) / (1 - ‖ρ‖ ^ 2) := by
      rw [stdRadialProfile]
      refine add_le_add_right ?_ _
      have hd : 0 < 1 - ‖ρ‖ ^ 2 := by nlinarith [norm_nonneg ρ]
      refine div_le_div_of_nonneg_right ?_ hd.le
      nlinarith [star_mul_re_le_norm_mul (a := ρ) (b := x.2)]
    rw [hmle_norm, hstar_mle]
    have hprof_eq : stdRadialProfile (x.1.1 + x.1.2) ‖x.2‖
          (stdWishartCubicRoot (x.1.1 + x.1.2) ‖x.2‖) =
        Real.log (1 - stdWishartCubicRoot (x.1.1 + x.1.2) ‖x.2‖ ^ 2) +
          (x.1.1 + x.1.2 - 2 * (stdWishartCubicRoot (x.1.1 + x.1.2) ‖x.2‖ * ‖x.2‖)) /
            (1 - stdWishartCubicRoot (x.1.1 + x.1.2) ‖x.2‖ ^ 2) := by
      unfold stdRadialProfile; ring
    rw [← hprof_eq]
    exact hstep1.trans hstep2

private lemma stdComplexNLL_eq_mle_iff_nonzero {x : (ℝ × ℝ) × ℂ} (hx : IsComplexPosDef2 x)
    (hz : x.2 ≠ 0) {ρ : ℂ} (hρ : ‖ρ‖ < 1)
    (heq : Real.log (1 - ‖ρ‖ ^ 2) + (x.1.1 + x.1.2 - 2 * (star ρ * x.2).re) / (1 - ‖ρ‖ ^ 2) =
      Real.log (1 - ‖hermitianStdComplexCorrMLE x‖ ^ 2) +
        (x.1.1 + x.1.2 - 2 * (star (hermitianStdComplexCorrMLE x) * x.2).re) /
          (1 - ‖hermitianStdComplexCorrMLE x‖ ^ 2)) :
    ρ = hermitianStdComplexCorrMLE x := by
  obtain ⟨hB, h2q⟩ := isComplexPosDef2_cond_stdMLE hx
  obtain ⟨hmle_eq, hmle_norm, hstar_mle⟩ := stdComplexNLL_nonzero_branch_eq hx hz
  set B := x.1.1 + x.1.2
  set q := ‖x.2‖
  have hq_pos : 0 < q := norm_pos_iff.mpr hz
  have hprof_root : stdRadialProfile B q (stdWishartCubicRoot B q) =
      Real.log (1 - stdWishartCubicRoot B q ^ 2) +
        (B - 2 * (stdWishartCubicRoot B q * q)) / (1 - stdWishartCubicRoot B q ^ 2) := by
    unfold stdRadialProfile; ring
  rw [hmle_norm, hstar_mle, ← hprof_root] at heq
  have hd : 0 < 1 - ‖ρ‖ ^ 2 := by nlinarith [norm_nonneg ρ]
  have hstep2 : stdRadialProfile B q ‖ρ‖ ≤
      Real.log (1 - ‖ρ‖ ^ 2) + (B - 2 * (star ρ * x.2).re) / (1 - ‖ρ‖ ^ 2) := by
    rw [stdRadialProfile]
    refine add_le_add_right ?_ _
    refine div_le_div_of_nonneg_right ?_ hd.le
    nlinarith [star_mul_re_le_norm_mul (a := ρ) (b := x.2)]
  have hnorm_eq : ‖ρ‖ = stdWishartCubicRoot B q := by
    by_contra hne
    linarith [stdRadialProfile_gt_root_of_ne hB hq_pos h2q ⟨norm_nonneg ρ, hρ⟩ hne, hstep2, heq]
  have hstar_eq : (star ρ * x.2).re = ‖ρ‖ * q := by
    rw [← hnorm_eq] at heq
    unfold stdRadialProfile at heq
    have hdiv_eq : (B - 2 * (star ρ * x.2).re) / (1 - ‖ρ‖ ^ 2) =
        (B - 2 * q * ‖ρ‖) / (1 - ‖ρ‖ ^ 2) := by linarith
    have hnum := (div_left_inj₀ hd.ne').mp hdiv_eq
    linarith
  rw [(star_mul_re_eq_norm_mul_iff hz).mp hstar_eq, hmle_eq, hnorm_eq]

private lemma stdComplexNLL_eq_mle_iff (x : (ℝ × ℝ) × ℂ) (hx : IsComplexPosDef2 x)
    (huniq : x.2 ≠ 0 ∨ 1 ≤ x.1.1 + x.1.2) {ρ : ℂ} (hρ : ‖ρ‖ < 1) :
    (Real.log (corrCovMatrix2 1 1 ρ).det.re +
        ((corrCovMatrix2 1 1 ρ)⁻¹ * hermitianFin2 x).trace.re =
      Real.log (corrCovMatrix2 1 1 (hermitianStdComplexCorrMLE x)).det.re +
        ((corrCovMatrix2 1 1 (hermitianStdComplexCorrMLE x))⁻¹ * hermitianFin2 x).trace.re) ↔
      ρ = hermitianStdComplexCorrMLE x := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  obtain ⟨hB, _⟩ := isComplexPosDef2_cond_stdMLE hx
  rw [stdComplexNLL_eq x rfl ρ, stdComplexNLL_eq x rfl (hermitianStdComplexCorrMLE x)] at heq
  rcases huniq with hz | hB_ge1
  · exact stdComplexNLL_eq_mle_iff_nonzero hx hz hρ heq
  · by_cases hz : x.2 = 0
    · have hnotlt : ¬ (x.1.1 + x.1.2) < 1 := not_lt.mpr hB_ge1
      have hmle0 : hermitianStdComplexCorrMLE x = 0 := by
        have hnotle : ¬ (x.1.1 + x.1.2) ≤ 2 * ‖x.2‖ := by simpa [hz] using hB
        rw [hermitianStdComplexCorrMLE_def, ite_eq_right hnotle, ite_eq_left hz,
          ite_eq_right hnotlt]
      rw [hmle0, hz] at heq
      rw [hmle0]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
        Real.log_one, zero_add, div_one, star_zero, Complex.zero_re, mul_zero] at heq
      by_contra hρ0
      have hρ_pos : 0 < ‖ρ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hρ0)
      have hρ_lt : ‖ρ‖ ^ 2 < 1 := by nlinarith [norm_nonneg ρ]
      linarith [zero_case_nll_gt_of_B_ge_one hB_ge1 hρ_pos hρ_lt]
    · exact stdComplexNLL_eq_mle_iff_nonzero hx hz hρ heq

/-- **Global finite-sample MLE optimality in the standardized complex Wishart submodel**: for
$N > 0$, $L > 1$, $\omega_k \in \mathcal{C}_2^+$, and every $\rho \in \mathbb{D}$,
`stdComplexWishartCorrMLE ω` maximizes the $N$-sample standardized likelihood
$\prod_k f_{\mathcal{W}_2^{\mathrm{sc}}(L, \Sigma(1, 1, \rho))}(\omega_k)$. -/
theorem prod_scaledComplexWishart2PDFReal_corrCovMatrix2_one_le_stdComplexWishartCorrMLE
    {N : ℕ} (hN : 0 < N) {L : ℝ} (hL : 1 < L) {ω : Fin N → (ℝ × ℝ) × ℂ}
    (hω : ∀ k, IsComplexPosDef2 (ω k)) {ρ : ℂ} (hρ : ‖ρ‖ < 1) :
    ∏ k : Fin N, scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 ρ) (ω k) ≤
      ∏ k : Fin N, scaledComplexWishart2PDFReal L
        (corrCovMatrix2 1 1 (stdComplexWishartCorrMLE ω)) (ω k) := by
  have hxbar := isComplexPosDef2_wishart2SampleMean hN hω
  have hMLE := norm_stdComplexWishartCorrMLE_lt_one ω
  have hS : (corrCovMatrix2 1 1 ρ).PosDef :=
    (posDef_corrCovMatrix2_iff 1 1 ρ).mpr ⟨zero_lt_one, zero_lt_one, hρ⟩
  have hSmle : (corrCovMatrix2 1 1 (stdComplexWishartCorrMLE ω)).PosDef :=
    (posDef_corrCovMatrix2_iff 1 1 (stdComplexWishartCorrMLE ω)).mpr
      ⟨zero_lt_one, zero_lt_one, hMLE⟩
  rw [prod_scaledComplexWishart2PDFReal_eq_exp hN hL hS hω,
    prod_scaledComplexWishart2PDFReal_eq_exp hN hL hSmle hω]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (wishart2SampleBaseFactor_pos hL hω).le
  have hNL : 0 < (N : ℝ) * L := mul_pos (Nat.cast_pos.mpr hN) (by linarith)
  exact mul_le_mul_of_nonpos_left (stdComplexNLL_ge_mle (wishart2SampleMean ω) hxbar hρ)
    (by linarith)

/-- **Strict uniqueness of the standardized complex Wishart MLE**: whenever $\overline{z} \ne 0$
or $\overline{s}_1 + \overline{s}_2 \ge 1$, the $N$-sample standardized likelihood at
$\rho \in \mathbb{D}$ equals its maximum if and only if
$\rho = \widehat{\rho}_N^{\mathrm{MLE}}(\omega)$. -/
theorem prod_scaledComplexWishart2PDFReal_eq_stdComplexWishartCorrMLE_iff
    {N : ℕ} (hN : 0 < N) {L : ℝ} (hL : 1 < L) {ω : Fin N → (ℝ × ℝ) × ℂ}
    (hω : ∀ k, IsComplexPosDef2 (ω k))
    (huniq : (wishart2SampleMean ω).2 ≠ 0 ∨
      1 ≤ (wishart2SampleMean ω).1.1 + (wishart2SampleMean ω).1.2)
    {ρ : ℂ} (hρ : ‖ρ‖ < 1) :
    (∏ k : Fin N, scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 ρ) (ω k) =
      ∏ k : Fin N, scaledComplexWishart2PDFReal L
        (corrCovMatrix2 1 1 (stdComplexWishartCorrMLE ω)) (ω k)) ↔
      ρ = stdComplexWishartCorrMLE ω := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hxbar := isComplexPosDef2_wishart2SampleMean hN hω
  have hMLE := norm_stdComplexWishartCorrMLE_lt_one ω
  have hS : (corrCovMatrix2 1 1 ρ).PosDef :=
    (posDef_corrCovMatrix2_iff 1 1 ρ).mpr ⟨zero_lt_one, zero_lt_one, hρ⟩
  have hSmle : (corrCovMatrix2 1 1 (stdComplexWishartCorrMLE ω)).PosDef :=
    (posDef_corrCovMatrix2_iff 1 1 (stdComplexWishartCorrMLE ω)).mpr
      ⟨zero_lt_one, zero_lt_one, hMLE⟩
  rw [prod_scaledComplexWishart2PDFReal_eq_exp hN hL hS hω,
    prod_scaledComplexWishart2PDFReal_eq_exp hN hL hSmle hω] at heq
  have hexp_arg :=
    Real.exp_injective (mul_left_cancel₀ (wishart2SampleBaseFactor_pos hL hω).ne' heq)
  have hNL : -(N : ℝ) * L ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Nat.cast_pos.mpr hN).ne') (by linarith)
  have hphi_eq := mul_left_cancel₀ hNL hexp_arg
  exact (stdComplexNLL_eq_mle_iff (wishart2SampleMean ω) hxbar huniq hρ).mp hphi_eq

private lemma stdRealReduction_setup {N : ℕ} (hN : 0 < N) {ω : Fin N → (ℝ × ℝ) × ℂ}
    (hω : ∀ k, IsComplexPosDef2 (ω k)) :
    let xR : (ℝ × ℝ) × ℂ := ((wishart2SampleMean ω).1, ((wishart2SampleMean ω).2.re : ℂ))
    IsComplexPosDef2 xR ∧ (stdRealWishartCorrMLE ω : ℂ) = hermitianStdComplexCorrMLE xR ∧
      (∀ s : ℝ, |s| < 1 →
        Real.log (corrCovMatrix2 1 1 (s : ℂ)).det.re +
            ((corrCovMatrix2 1 1 (s : ℂ))⁻¹ * hermitianFin2 (wishart2SampleMean ω)).trace.re =
          Real.log (corrCovMatrix2 1 1 (s : ℂ)).det.re +
            ((corrCovMatrix2 1 1 (s : ℂ))⁻¹ * hermitianFin2 xR).trace.re) := by
  intro xR
  have hxbar := isComplexPosDef2_wishart2SampleMean hN hω
  have hxR : IsComplexPosDef2 xR := by
    obtain ⟨h1, h2, hdet⟩ := (isComplexPosDef2_def _).mp hxbar
    rw [isComplexPosDef2_def]
    dsimp only [xR]
    refine ⟨h1, h2, ?_⟩
    have hre : ‖((wishart2SampleMean ω).2.re : ℂ)‖ ≤ ‖(wishart2SampleMean ω).2‖ := by
      simpa using Complex.abs_re_le_norm (wishart2SampleMean ω).2
    exact (pow_le_pow_left₀ (norm_nonneg _) hre 2).trans_lt hdet
  have hR_mle : (stdRealWishartCorrMLE ω : ℂ) = hermitianStdComplexCorrMLE xR := by
    rw [stdRealWishartCorrMLE_def, hermitianStdRealCorrMLE_def]
    have him : (hermitianStdComplexCorrMLE xR).im = 0 := by
      rw [hermitianStdComplexCorrMLE_def]
      dsimp only [xR]
      split_ifs <;> simp
    exact Complex.ext rfl him.symm
  have hnll_eq : ∀ s : ℝ, |s| < 1 →
      Real.log (corrCovMatrix2 1 1 (s : ℂ)).det.re +
          ((corrCovMatrix2 1 1 (s : ℂ))⁻¹ * hermitianFin2 (wishart2SampleMean ω)).trace.re =
        Real.log (corrCovMatrix2 1 1 (s : ℂ)).det.re +
          ((corrCovMatrix2 1 1 (s : ℂ))⁻¹ * hermitianFin2 xR).trace.re := fun s _ ↦ by
    rw [stdComplexNLL_eq (wishart2SampleMean ω) rfl (s : ℂ), stdComplexNLL_eq xR rfl (s : ℂ)]
    simp [xR, RCLike.star_def]
  exact ⟨hxR, hR_mle, hnll_eq⟩

/-- **Global finite-sample MLE optimality in the standardized signed-real Wishart submodel**: for
$N > 0$, $L > 1$, $\omega_k \in \mathcal{C}_2^+$, and every $r \in (-1, 1)$,
`stdRealWishartCorrMLE ω` maximizes the $N$-sample standardized signed-real likelihood
$\prod_k f_{\mathcal{W}_2^{\mathrm{sc}}(L, \Sigma(1, 1, r))}(\omega_k)$. -/
theorem prod_scaledComplexWishart2PDFReal_le_stdRealWishartCorrMLE
    {N : ℕ} (hN : 0 < N) {L : ℝ} (hL : 1 < L) {ω : Fin N → (ℝ × ℝ) × ℂ}
    (hω : ∀ k, IsComplexPosDef2 (ω k)) {r : ℝ} (hr : |r| < 1) :
    ∏ k : Fin N, scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 (r : ℂ)) (ω k) ≤
      ∏ k : Fin N, scaledComplexWishart2PDFReal L
        (corrCovMatrix2 1 1 (stdRealWishartCorrMLE ω : ℂ)) (ω k) := by
  obtain ⟨hxR, hR_mle, hnll_eq⟩ := stdRealReduction_setup hN hω
  have hr_norm : ‖(r : ℂ)‖ < 1 := by simpa using hr
  have hRmle_norm : ‖(stdRealWishartCorrMLE ω : ℂ)‖ < 1 := by
    simpa using abs_stdRealWishartCorrMLE_lt_one ω
  have hS : (corrCovMatrix2 1 1 (r : ℂ)).PosDef :=
    (posDef_corrCovMatrix2_iff 1 1 (r : ℂ)).mpr ⟨zero_lt_one, zero_lt_one, hr_norm⟩
  have hSmle : (corrCovMatrix2 1 1 (stdRealWishartCorrMLE ω : ℂ)).PosDef :=
    (posDef_corrCovMatrix2_iff 1 1 (stdRealWishartCorrMLE ω : ℂ)).mpr
      ⟨zero_lt_one, zero_lt_one, hRmle_norm⟩
  rw [prod_scaledComplexWishart2PDFReal_eq_exp hN hL hS hω,
    prod_scaledComplexWishart2PDFReal_eq_exp hN hL hSmle hω]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (wishart2SampleBaseFactor_pos hL hω).le
  have hNL : 0 < (N : ℝ) * L := mul_pos (Nat.cast_pos.mpr hN) (by linarith)
  rw [hnll_eq r hr, hnll_eq (stdRealWishartCorrMLE ω) (abs_stdRealWishartCorrMLE_lt_one ω),
    hR_mle]
  exact mul_le_mul_of_nonpos_left (stdComplexNLL_ge_mle _ hxR hr_norm) (by linarith)

/-- **Strict uniqueness of the standardized signed-real Wishart MLE**: whenever
$\mathrm{Re}\,\overline{z} \ne 0$ or $\overline{s}_1 + \overline{s}_2 \ge 1$, the $N$-sample
standardized likelihood at $r \in (-1, 1)$ equals its maximum if and only if
$r = \widehat{r}_N^{\mathrm{MLE}}(\omega)$. -/
theorem prod_scaledComplexWishart2PDFReal_eq_stdRealWishartCorrMLE_iff
    {N : ℕ} (hN : 0 < N) {L : ℝ} (hL : 1 < L) {ω : Fin N → (ℝ × ℝ) × ℂ}
    (hω : ∀ k, IsComplexPosDef2 (ω k))
    (huniq : (wishart2SampleMean ω).2.re ≠ 0 ∨
      1 ≤ (wishart2SampleMean ω).1.1 + (wishart2SampleMean ω).1.2)
    {r : ℝ} (hr : |r| < 1) :
    (∏ k : Fin N, scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 (r : ℂ)) (ω k) =
      ∏ k : Fin N, scaledComplexWishart2PDFReal L
        (corrCovMatrix2 1 1 (stdRealWishartCorrMLE ω : ℂ)) (ω k)) ↔
      r = stdRealWishartCorrMLE ω := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  obtain ⟨hxR, hR_mle, hnll_eq⟩ := stdRealReduction_setup hN hω
  have hr_norm : ‖(r : ℂ)‖ < 1 := by simpa using hr
  have hRmle_norm : ‖(stdRealWishartCorrMLE ω : ℂ)‖ < 1 := by
    simpa using abs_stdRealWishartCorrMLE_lt_one ω
  have hS : (corrCovMatrix2 1 1 (r : ℂ)).PosDef :=
    (posDef_corrCovMatrix2_iff 1 1 (r : ℂ)).mpr ⟨zero_lt_one, zero_lt_one, hr_norm⟩
  have hSmle : (corrCovMatrix2 1 1 (stdRealWishartCorrMLE ω : ℂ)).PosDef :=
    (posDef_corrCovMatrix2_iff 1 1 (stdRealWishartCorrMLE ω : ℂ)).mpr
      ⟨zero_lt_one, zero_lt_one, hRmle_norm⟩
  rw [prod_scaledComplexWishart2PDFReal_eq_exp hN hL hS hω,
    prod_scaledComplexWishart2PDFReal_eq_exp hN hL hSmle hω] at heq
  have hexp_arg :=
    Real.exp_injective (mul_left_cancel₀ (wishart2SampleBaseFactor_pos hL hω).ne' heq)
  have hNL : -(N : ℝ) * L ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Nat.cast_pos.mpr hN).ne') (by linarith)
  have hphi_eq := mul_left_cancel₀ hNL hexp_arg
  rw [hnll_eq r hr, hnll_eq (stdRealWishartCorrMLE ω) (abs_stdRealWishartCorrMLE_lt_one ω),
    hR_mle] at hphi_eq
  have huniqR : ((wishart2SampleMean ω).1, ((wishart2SampleMean ω).2.re : ℂ)).2 ≠ 0 ∨
      1 ≤ ((wishart2SampleMean ω).1, ((wishart2SampleMean ω).2.re : ℂ)).1.1 +
        ((wishart2SampleMean ω).1, ((wishart2SampleMean ω).2.re : ℂ)).1.2 := by
    simpa [Complex.ofReal_eq_zero] using huniq
  have hceq := (stdComplexNLL_eq_mle_iff _ hxR huniqR hr_norm).mp hphi_eq
  exact Complex.ofReal_injective (hceq.trans hR_mle.symm)

end ProbabilityTheory

end
