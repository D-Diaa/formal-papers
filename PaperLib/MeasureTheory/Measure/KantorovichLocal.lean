module

public import PaperLib.MeasureTheory.Measure.LocalWeakProkhorov

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Topology.MetricSpace.Lipschitz.Extension

/-!
# Localized Kantorovich–Rubinstein Metrics

Bate's localized Kantorovich–Rubinstein metrics `F_x^{L, r}`, `F_x^L`, and `F_x` on boundedly
finite Borel measures, their metrization of sequential local weak* convergence on complete
separable metric spaces, completeness and separability of `(Mloc(X), F_x)`, and exact concrete
witnesses for Dirac measures on `ℝ`.
-/

@[expose] public section

open Bornology (IsBounded)
open Filter Function Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section Helpers
variable {X : Type*}
private lemma ind_const_int [MeasurableSpace X] {μ : Measure X} {s : Set X} (hs : MeasurableSet s)
    (hfin : μ s ≠ ∞) (c : ℝ) : Integrable (s.indicator fun _ ↦ c) μ :=
  (integrableOn_const (C := c) (hs := hfin)).integrable_indicator hs

private lemma real_le_int [MeasurableSpace X] {μ : Measure X} {s : Set X} {g : X → ℝ}
    (hs : MeasurableSet s) (hfin : μ s ≠ ∞) (hg : Integrable g μ) (h0 : ∀ y, 0 ≤ g y)
    (h1 : ∀ y ∈ s, 1 ≤ g y) : μ.real s ≤ ∫ y, g y ∂μ :=
  (integral_indicator_one hs).symm.trans_le <| integral_mono (ind_const_int hs hfin 1) hg fun y ↦ by
    by_cases hy : y ∈ s <;> simp [hy, h0, h1]

private lemma int_le_real [MeasurableSpace X] {μ : Measure X} {s : Set X} {g : X → ℝ}
    (hs : MeasurableSet s) (hfin : μ s ≠ ∞) (hg : Integrable g μ) (h1 : ∀ y ∈ s, g y ≤ 1)
    (h0 : ∀ y ∉ s, g y ≤ 0) : ∫ y, g y ∂μ ≤ μ.real s :=
  (integral_mono hg (ind_const_int hs hfin 1) fun y ↦ by
    by_cases hy : y ∈ s <;> simp [hy, h1, h0]).trans_eq (integral_indicator_one hs)

private lemma ofReal_toReal_le_of_le {a : ℝ≥0∞} {b : ℝ} (hb : 0 ≤ b)
    (h : a ≤ ENNReal.ofReal b) : a.toReal ≤ b :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hb)

private lemma lt_of_dist_zero_lt {a ε : ℝ} (h0 : 0 ≤ a) (h : dist a 0 < ε) : a < ε := by
  simpa [Real.dist_eq, abs_of_nonneg h0] using h

private lemma dist_zero_lt_of_lt {a ε : ℝ} (h0 : 0 ≤ a) (h : a < ε) : dist a 0 < ε := by
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg h0]

private lemma isBounded_range_Icc {g : X → ℝ} {c d : ℝ} (h : ∀ y, g y ∈ Icc c d) :
    IsBounded (range g) := (isBounded_Icc c d).subset (range_subset_iff.mpr h)

private lemma abs_min_const_sub_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  have h := abs_min_sub_min_le_max c a c b
  rwa [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at h

private lemma tsupport_const_mul_subset [TopologicalSpace X] (c : ℝ) (g : X → ℝ) :
    tsupport (fun y ↦ c * g y) ⊆ tsupport g :=
  closure_mono fun _ hy ↦ mem_support.mpr (right_ne_zero_of_mul (mem_support.mp hy))

variable [PseudoMetricSpace X]
private lemma IsBoundedlyFinite.cb_ne [MeasurableSpace X] {μ : Measure X}
    (hμ : IsBoundedlyFinite μ) (x : X) (r : ℝ) : μ (closedBall x r) ≠ ∞ :=
  (hμ.measure_closedBall_lt_top x r).ne

private lemma IsBoundedlyFinite.cb_sdiff_ne [MeasurableSpace X] {μ : Measure X}
    (hμ : IsBoundedlyFinite μ) (x : X) (r : ℝ) (s : Set X) : μ (closedBall x r \ s) ≠ ∞ :=
  (measure_mono sdiff_subset |>.trans_lt (hμ.measure_closedBall_lt_top x r)).ne

private lemma abs_infDist_sub_le (s : Set X) (y z : X) :
    |infDist y s - infDist z s| ≤ dist y z := abs_le.mpr
  ⟨by linarith [infDist_le_infDist_add_dist (x := z) (y := y) (s := s), dist_comm z y],
   by linarith [infDist_le_infDist_add_dist (x := y) (y := z) (s := s)]⟩
end Helpers

/-! ### Localized Kantorovich–Rubinstein metrics -/

section LocalKRTest
variable {X : Type*} [PseudoMetricSpace X]

/-- Admissible localized Kantorovich–Rubinstein test function: $L$-Lipschitz, valued in
$[-1, 1]$, with topological support contained in $\overline{B}(x, r)$. -/
def localKRTest (x : X) (L : ℝ≥0) (r : ℝ) (g : X → ℝ) : Prop :=
  (∀ y, g y ∈ Icc (-1 : ℝ) 1) ∧ LipschitzWith L g ∧ tsupport g ⊆ closedBall x r

/-- Definitional unfolding of `MeasureTheory.localKRTest`. -/
lemma localKRTest_def (x : X) (L : ℝ≥0) (r : ℝ) (g : X → ℝ) :
    localKRTest x L r g =
      ((∀ y, g y ∈ Icc (-1 : ℝ) 1) ∧ LipschitzWith L g ∧ tsupport g ⊆ closedBall x r) := rfl

@[simp, grind =]
lemma localKRTest_iff {x : X} {L : ℝ≥0} {r : ℝ} {g : X → ℝ} :
    localKRTest x L r g ↔
      (∀ y, g y ∈ Icc (-1 : ℝ) 1) ∧ LipschitzWith L g ∧ tsupport g ⊆ closedBall x r := Iff.rfl

lemma localKRTest.zero (x : X) (L : ℝ≥0) (r : ℝ) : localKRTest x L r 0 :=
  ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩,
    (LipschitzWith.const 0).weaken (NNReal.coe_nonneg _), by simp⟩

lemma localKRTest.neg {x : X} {L : ℝ≥0} {r : ℝ} {g : X → ℝ} (hg : localKRTest x L r g) :
    localKRTest x L r (-g) :=
  ⟨fun y ↦ ⟨neg_le_neg (hg.1 y).2, neg_le.mp (hg.1 y).1⟩,
    LipschitzWith.of_dist_le_mul fun y z ↦ by
      simpa [Real.dist_eq, sub_eq_add_neg, abs_neg] using hg.2.1.dist_le_mul y z,
    by simpa [tsupport, Function.support_neg] using hg.2.2⟩

lemma localKRTest.mono {x : X} {L₁ L₂ : ℝ≥0} {r₁ r₂ : ℝ} {g : X → ℝ} (hg : localKRTest x L₁ r₁ g)
    (hL : L₁ ≤ L₂) (hr : r₁ ≤ r₂) : localKRTest x L₂ r₂ g :=
  ⟨hg.1, hg.2.1.weaken hL, hg.2.2.trans (closedBall_subset_closedBall hr)⟩

lemma localKRTest.abs_le_one {x : X} {L : ℝ≥0} {r : ℝ} {g : X → ℝ} (hg : localKRTest x L r g)
    (y : X) : |g y| ≤ 1 := abs_le.mpr (hg.1 y)

lemma localKRTest.apply_eq_zero_of_notMem {x : X} {L : ℝ≥0} {r : ℝ} {g : X → ℝ}
    (hg : localKRTest x L r g) {y : X} (hy : y ∉ closedBall x r) : g y = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hg.2.2 hm)

lemma localKRTest.integrable [MeasurableSpace X] [OpensMeasurableSpace X] {x : X} {L : ℝ≥0} {r : ℝ}
    {g : X → ℝ} (hg : localKRTest x L r g) {μ : Measure X} (hμ : μ (closedBall x r) ≠ ∞) :
    Integrable g μ := by
  refine (ind_const_int isClosed_closedBall.measurableSet hμ 1).mono'
    hg.2.1.continuous.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ closedBall x r
  · simp only [hy, indicator_of_mem, Real.norm_eq_abs]; exact hg.abs_le_one y
  · simp [hy, hg.apply_eq_zero_of_notMem hy]

private lemma localKRTest_unitRadialCutoff (x : X) {L : ℝ≥0} (hL : 0 < L) {a b : ℝ}
    (hab : a + 1 / (L : ℝ) ≤ b) : localKRTest x L b (unitRadialCutoff x a b) := by
  have hlt : a < b := lt_of_lt_of_le (lt_add_of_pos_right a (by positivity)) hab
  refine ⟨fun y ↦ ⟨by linarith [unitRadialCutoff_nonneg x a b y], unitRadialCutoff_le_one x a b y⟩,
    (lipschitzWith_unitRadialCutoff x hlt).weaken ?_, tsupport_unitRadialCutoff_subset x hlt⟩
  rw [Real.toNNReal_le_iff_le_coe, one_div, inv_le_iff_one_le_mul₀ (sub_pos.mpr hlt)]
  have : 1 / (L : ℝ) ≤ b - a := by linarith
  rw [div_le_iff₀ (NNReal.coe_pos.mpr hL)] at this; linarith
end LocalKRTest

section LocalKRDefs
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Bounded localized Kantorovich–Rubinstein distance $F_x^{L, r}(\mu, \nu)$. -/
noncomputable def localKRBounded (x : X) (L : ℝ≥0) (r : ℝ) (μ ν : Measure X) : ℝ :=
  sSup { d : ℝ | ∃ g : X → ℝ, localKRTest x L r g ∧ d = |∫ y, g y ∂μ - ∫ y, g y ∂ν| }

/-- Definitional unfolding of `MeasureTheory.localKRBounded`. -/
lemma localKRBounded_def (x : X) (L : ℝ≥0) (r : ℝ) (μ ν : Measure X) :
    localKRBounded x L r μ ν =
      sSup { d : ℝ | ∃ g : X → ℝ, localKRTest x L r g ∧ d = |∫ y, g y ∂μ - ∫ y, g y ∂ν| } := rfl

/-- Fixed-Lipschitz localized Kantorovich–Rubinstein metric $F_x^L(\mu, \nu)$. -/
noncomputable def localKRLip (x : X) (L : ℝ≥0) (μ ν : Measure X) : ℝ :=
  sInf ({ε : ℝ | 0 < ε ∧ ε < 1 / 2 ∧ localKRBounded x L (1 / ε) μ ν < ε} ∪ {1 / 2})

/-- Definitional unfolding of `MeasureTheory.localKRLip`. -/
lemma localKRLip_def (x : X) (L : ℝ≥0) (μ ν : Measure X) :
    localKRLip x L μ ν =
      sInf ({ε : ℝ | 0 < ε ∧ ε < 1 / 2 ∧ localKRBounded x L (1 / ε) μ ν < ε} ∪ {1 / 2}) := rfl

/-- Scale-coupled localized Kantorovich–Rubinstein metric $F_x(\mu, \nu)$. -/
noncomputable def localKR (x : X) (μ ν : Measure X) : ℝ :=
  sInf ({ε : ℝ | 0 < ε ∧ ε < 1 / 2 ∧
    localKRBounded x (1 / ε).toNNReal (1 / ε) μ ν < ε} ∪ {1 / 2})

/-- Definitional unfolding of `MeasureTheory.localKR`. -/
lemma localKR_def (x : X) (μ ν : Measure X) :
    localKR x μ ν = sInf ({ε : ℝ | 0 < ε ∧ ε < 1 / 2 ∧
      localKRBounded x (1 / ε).toNNReal (1 / ε) μ ν < ε} ∪ {1 / 2}) := rfl

private lemma localKRBounded_nonempty (x : X) (L : ℝ≥0) (r : ℝ) (μ ν : Measure X) :
    { d : ℝ | ∃ g : X → ℝ, localKRTest x L r g ∧ d = |∫ y, g y ∂μ - ∫ y, g y ∂ν| }.Nonempty :=
  ⟨0, 0, localKRTest.zero x L r, by simp⟩

lemma localKRBounded_nonneg (x : X) (L : ℝ≥0) (r : ℝ) (μ ν : Measure X) :
    0 ≤ localKRBounded x L r μ ν := Real.sSup_nonneg fun _ ⟨_, _, hd⟩ ↦ hd ▸ abs_nonneg _

@[simp, grind =]
lemma localKRBounded_self (x : X) (L : ℝ≥0) (r : ℝ) (μ : Measure X) :
    localKRBounded x L r μ μ = 0 :=
  le_antisymm (csSup_le (localKRBounded_nonempty ..) fun _ ⟨_, _, hd⟩ ↦ by simp [hd])
    (localKRBounded_nonneg ..)

lemma localKRBounded_comm (x : X) (L : ℝ≥0) (r : ℝ) (μ ν : Measure X) :
    localKRBounded x L r μ ν = localKRBounded x L r ν μ := by
  simp only [localKRBounded_def]; congr 1; ext d; simp only [mem_ofPred_eq, abs_sub_comm]

lemma localKRBounded_le {x : X} {L : ℝ≥0} {r : ℝ} {μ ν : Measure X} {C : ℝ}
    (hC : ∀ g : X → ℝ, localKRTest x L r g → |∫ y, g y ∂μ - ∫ y, g y ∂ν| ≤ C) :
    localKRBounded x L r μ ν ≤ C :=
  csSup_le (localKRBounded_nonempty ..) fun _ ⟨g, hg, hd⟩ ↦ hd ▸ hC g hg

lemma localKRBounded_bddAbove [OpensMeasurableSpace X] {x : X} {L : ℝ≥0} {r : ℝ} {μ ν : Measure X}
    (hμ : μ (closedBall x r) ≠ ∞) (hν : ν (closedBall x r) ≠ ∞) :
    BddAbove { d : ℝ | ∃ g : X → ℝ, localKRTest x L r g ∧ d = |∫ y, g y ∂μ - ∫ y, g y ∂ν| } := by
  refine ⟨μ.real (closedBall x r) + ν.real (closedBall x r), ?_⟩; rintro _ ⟨g, hg, rfl⟩
  have hbd : ∀ (ρ : Measure X), ρ (closedBall x r) ≠ ∞ → |∫ y, g y ∂ρ| ≤ ρ.real (closedBall x r) :=
    fun ρ hρ ↦ abs_integral_le_integral_abs.trans <|
      int_le_real isClosed_closedBall.measurableSet hρ (hg.integrable hρ).norm
        (fun y _ ↦ hg.abs_le_one y) (fun y hy ↦ by simp [hg.apply_eq_zero_of_notMem hy])
  exact (abs_sub _ _).trans (add_le_add (hbd μ hμ) (hbd ν hν))

lemma abs_integral_sub_le_localKRBounded [OpensMeasurableSpace X] {x : X} {L : ℝ≥0} {r : ℝ}
    {μ ν : Measure X} (hμ : μ (closedBall x r) ≠ ∞) (hν : ν (closedBall x r) ≠ ∞)
    {g : X → ℝ} (hg : localKRTest x L r g) :
    |∫ y, g y ∂μ - ∫ y, g y ∂ν| ≤ localKRBounded x L r μ ν :=
  le_csSup (localKRBounded_bddAbove hμ hν) ⟨g, hg, rfl⟩

lemma localKRBounded_mono [OpensMeasurableSpace X] {x : X} {L₁ L₂ : ℝ≥0} {r₁ r₂ : ℝ}
    {μ ν : Measure X} (hμ : μ (closedBall x r₂) ≠ ∞) (hν : ν (closedBall x r₂) ≠ ∞)
    (hL : L₁ ≤ L₂) (hr : r₁ ≤ r₂) : localKRBounded x L₁ r₁ μ ν ≤ localKRBounded x L₂ r₂ μ ν :=
  localKRBounded_le fun _ hg ↦ abs_integral_sub_le_localKRBounded hμ hν (hg.mono hL hr)

lemma localKRBounded_triangle [OpensMeasurableSpace X] {x : X} {L : ℝ≥0} {r : ℝ}
    {μ ν ρ : Measure X} (hμ : μ (closedBall x r) ≠ ∞) (hν : ν (closedBall x r) ≠ ∞)
    (hρ : ρ (closedBall x r) ≠ ∞) :
    localKRBounded x L r μ ρ ≤ localKRBounded x L r μ ν + localKRBounded x L r ν ρ :=
  localKRBounded_le fun _ hg ↦ (abs_sub_le _ _ _).trans
    (add_le_add (abs_integral_sub_le_localKRBounded hμ hν hg)
      (abs_integral_sub_le_localKRBounded hν hρ hg))

/-- Lipschitz scaling bound for `MeasureTheory.localKRBounded`: for $0 < L \le L'$,
$F_x^{L', r}(\mu, \nu) \le (L' / L) F_x^{L, r}(\mu, \nu)$. -/
theorem localKRBounded_le_mul_of_le [OpensMeasurableSpace X] {x : X} {L L' : ℝ≥0} {r : ℝ}
    {μ ν : Measure X} (hμ : μ (closedBall x r) ≠ ∞) (hν : ν (closedBall x r) ≠ ∞)
    (hL : 0 < L) (hLL' : L ≤ L') :
    localKRBounded x L' r μ ν ≤ ((L' : ℝ) / L) * localKRBounded x L r μ ν := by
  have hLpos : (0 : ℝ) < L := NNReal.coe_pos.mpr hL
  have hL'pos : (0 : ℝ) < L' := hLpos.trans_le (NNReal.coe_le_coe.mpr hLL')
  let c : ℝ := (L : ℝ) / L'; have hc_pos : 0 < c := div_pos hLpos hL'pos
  have hc_le1 : c ≤ 1 := (div_le_one hL'pos).mpr (NNReal.coe_le_coe.mpr hLL')
  refine localKRBounded_le fun g hg ↦ ?_
  have hbd := abs_integral_sub_le_localKRBounded hμ hν
    (g := fun y ↦ c * g y) ⟨fun y ↦ ⟨by nlinarith [(hg.1 y).1], by nlinarith [(hg.1 y).2]⟩,
      LipschitzWith.of_dist_le_mul fun y z ↦ by
        rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hc_pos, ← Real.dist_eq]
        exact (mul_le_mul_of_nonneg_left (hg.2.1.dist_le_mul y z) hc_pos.le).trans_eq
          (by dsimp only [c]; field_simp), (tsupport_const_mul_subset c g).trans hg.2.2⟩
  rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos hc_pos] at hbd
  exact (by dsimp only [c]; field_simp : |∫ y, g y ∂μ - ∫ y, g y ∂ν| =
    ((L' : ℝ) / L) * (c * |∫ y, g y ∂μ - ∫ y, g y ∂ν|)).trans_le
      (mul_le_mul_of_nonneg_left hbd (by positivity))

lemma localKRBounded_le_max_mul [OpensMeasurableSpace X] {x : X} {L L' : ℝ≥0} {r : ℝ}
    {μ ν : Measure X} (hμ : μ (closedBall x r) ≠ ∞) (hν : ν (closedBall x r) ≠ ∞) (hL : 0 < L) :
    localKRBounded x L' r μ ν ≤ max 1 ((L' : ℝ) / L) * localKRBounded x L r μ ν := by
  by_cases hLL' : L ≤ L'
  · exact (localKRBounded_le_mul_of_le hμ hν hL hLL').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (localKRBounded_nonneg ..))
  · exact (localKRBounded_mono hμ hν (le_of_not_ge hLL') le_rfl).trans <| by
      simpa using mul_le_mul_of_nonneg_right (le_max_left 1 ((L' : ℝ) / L))
        (localKRBounded_nonneg ..)

/-- Restriction bound for `MeasureTheory.localKRBounded`: for any measurable $S \subseteq X$,
$F_x^{L, r}(\mu, \mu|_S) \le \mu(\overline{B}(x, r) \setminus S)$. -/
theorem localKRBounded_restrict_le [OpensMeasurableSpace X] {x : X} {L : ℝ≥0} {r : ℝ}
    {μ : Measure X} (hμ : μ (closedBall x r) ≠ ∞) {S : Set X} (hS : MeasurableSet S) :
    localKRBounded x L r μ (μ.restrict S) ≤ (μ (closedBall x r \ S)).toReal := by
  refine localKRBounded_le fun g hg ↦ ?_; have hint := hg.integrable hμ
  rw [show (∫ y, g y ∂μ) - (∫ y, g y ∂(μ.restrict S)) = ∫ y in Sᶜ, g y ∂μ by
    linarith [integral_add_compl hS hint]]
  have hm : MeasurableSet (closedBall x r \ S) := isClosed_closedBall.measurableSet.diff hS
  have hind := ind_const_int hm (measure_mono sdiff_subset |>.trans_lt hμ.lt_top).ne 1
  exact abs_integral_le_integral_abs.trans <|
    (integral_mono_ae hint.integrableOn.norm hind.integrableOn
      ((ae_restrict_mem hS.compl).mono fun y hyC ↦ by
        by_cases hy : y ∈ closedBall x r \ S
        · simp only [hy, indicator_of_mem]; exact hg.abs_le_one y
        · simp [hy, hg.apply_eq_zero_of_notMem fun hm' ↦ hy ⟨hm', hyC⟩])).trans <|
      (setIntegral_le_integral hind (ae_of_all _ fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        ).trans_eq (by
          rw [integral_indicator_const (1 : ℝ) hm, smul_eq_mul, mul_one, Measure.real_def])

private noncomputable abbrev localInfSet (P : ℝ → Prop) : Set ℝ :=
  {ε : ℝ | 0 < ε ∧ ε < 1 / 2 ∧ P ε} ∪ {1 / 2}

private lemma localInf_mem_nonneg {P : ℝ → Prop} {ε : ℝ} (h : ε ∈ localInfSet P) : 0 ≤ ε :=
  h.elim (fun h1 ↦ h1.1.le) (fun h2 ↦ by rw [mem_singleton_iff.mp h2]; norm_num)

private lemma localInf_bddBelow (P : ℝ → Prop) : BddBelow (localInfSet P) :=
  ⟨0, fun _ h ↦ localInf_mem_nonneg h⟩

private lemma localInf_nonneg (P : ℝ → Prop) : 0 ≤ sInf (localInfSet P) :=
  le_csInf ⟨1 / 2, Or.inr rfl⟩ fun _ h ↦ localInf_mem_nonneg h

private lemma localInf_le_half (P : ℝ → Prop) : sInf (localInfSet P) ≤ 1 / 2 :=
  csInf_le (localInf_bddBelow P) (Or.inr rfl)

private lemma localInf_le_of_mem {P : ℝ → Prop} {ε : ℝ} (hε0 : 0 < ε) (hεh : ε < 1 / 2)
    (hP : P ε) : sInf (localInfSet P) ≤ ε := csInf_le (localInf_bddBelow P) (Or.inl ⟨hε0, hεh, hP⟩)

private lemma localInf_eq_zero {P : ℝ → Prop} (hP : ∀ ε, 0 < ε → ε < 1 / 2 → P ε) :
    sInf (localInfSet P) = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (localInf_nonneg P)
  have hε : 0 < min (δ / 2) (1 / 4) := lt_min (half_pos hδ) (by norm_num)
  have hεh : min (δ / 2) (1 / 4 : ℝ) < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  linarith [localInf_le_of_mem hε hεh (hP _ hε hεh), min_le_left (δ / 2) (1 / 4 : ℝ)]

private lemma localInf_lt_imp {F : ℝ → ℝ}
    (hanti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → F b ≤ F a) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hlt : sInf (localInfSet fun δ ↦ F δ < δ) < ε) : F ε < ε := by
  obtain ⟨δ, (⟨hδ0, _, hFδ⟩ | hδhalf), hδε⟩ :=
    (csInf_lt_iff (localInf_bddBelow _) ⟨1 / 2, Or.inr rfl⟩).mp hlt
  · exact (hanti hδ0 hδε.le).trans_lt (hFδ.trans hδε)
  · rw [mem_singleton_iff.mp hδhalf] at hδε; linarith

private lemma localInf_le_of_imp {P Q : ℝ → Prop}
    (h : ∀ ε, 0 < ε → ε < 1 / 2 → P ε → Q ε) : sInf (localInfSet Q) ≤ sInf (localInfSet P) :=
  le_csInf ⟨1 / 2, Or.inr rfl⟩ fun _ hε ↦
    hε.elim (fun ⟨h0, hh, hP⟩ ↦ localInf_le_of_mem h0 hh (h _ h0 hh hP))
      fun hhalf ↦ (mem_singleton_iff.mp hhalf) ▸ localInf_le_half Q

private lemma localInf_triangle {F₁₂ F₂₃ F₁₃ : ℝ → ℝ}
    (h₁₂ : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → F₁₂ b ≤ F₁₂ a)
    (h₂₃ : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → F₂₃ b ≤ F₂₃ a)
    (htri : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → F₁₃ ε ≤ F₁₂ ε + F₂₃ ε) :
    sInf (localInfSet fun ε ↦ F₁₃ ε < ε) ≤
      sInf (localInfSet fun ε ↦ F₁₂ ε < ε) + sInf (localInfSet fun ε ↦ F₂₃ ε < ε) := by
  set d₁ := sInf (localInfSet fun ε ↦ F₁₂ ε < ε); set d₂ := sInf (localInfSet fun ε ↦ F₂₃ ε < ε)
  by_cases hsum : 1 / 2 ≤ d₁ + d₂; · exact (localInf_le_half _).trans hsum
  push Not at hsum; refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let η : ℝ := min (δ / 2) ((1 / 2 - (d₁ + d₂)) / 4)
  have hη : 0 < η := lt_min (half_pos hδ) (by linarith)
  have hε₁ : 0 < d₁ + η := by linarith [localInf_nonneg (fun ε ↦ F₁₂ ε < ε)]
  have hε₂ : 0 < d₂ + η := by linarith [localInf_nonneg (fun ε ↦ F₂₃ ε < ε)]
  have hε_lt : (d₁ + η) + (d₂ + η) < 1 / 2 := by
    linarith [min_le_right (δ / 2) ((1 / 2 - (d₁ + d₂)) / 4)]
  have hle := localInf_le_of_mem (P := fun ε ↦ F₁₃ ε < ε) (by linarith) hε_lt <|
    (htri _ (by linarith) hε_lt).trans_lt <| (add_le_add (h₁₂ hε₁ (by linarith))
      (h₂₃ hε₂ (by linarith))).trans_lt <| add_lt_add
        (localInf_lt_imp h₁₂ (by linarith) (by linarith))
        (localInf_lt_imp h₂₃ (by linarith) (by linarith))
  linarith [min_le_left (δ / 2) ((1 / 2 - (d₁ + d₂)) / 4)]

private lemma localKRBounded_anti_inv_r [OpensMeasurableSpace X] {x : X} {L : ℝ≥0} {μ ν : Measure X}
    (hμ : IsBoundedlyFinite μ) (hν : IsBoundedlyFinite ν) ⦃a b : ℝ⦄ (ha : 0 < a) (hab : a ≤ b) :
    localKRBounded x L (1 / b) μ ν ≤ localKRBounded x L (1 / a) μ ν :=
  localKRBounded_mono (hμ.cb_ne x _) (hν.cb_ne x _) le_rfl (one_div_le_one_div_of_le ha hab)

private lemma localKRBounded_anti_inv_pair [OpensMeasurableSpace X] {x : X} {μ ν : Measure X}
    (hμ : IsBoundedlyFinite μ) (hν : IsBoundedlyFinite ν) ⦃a b : ℝ⦄ (ha : 0 < a) (hab : a ≤ b) :
    localKRBounded x (1 / b).toNNReal (1 / b) μ ν ≤
      localKRBounded x (1 / a).toNNReal (1 / a) μ ν :=
  localKRBounded_mono (hμ.cb_ne x _) (hν.cb_ne x _)
    (Real.toNNReal_le_toNNReal (one_div_le_one_div_of_le ha hab)) (one_div_le_one_div_of_le ha hab)

lemma localKRLip_nonneg (x : X) (L : ℝ≥0) (μ ν : Measure X) : 0 ≤ localKRLip x L μ ν :=
  localInf_nonneg _

lemma localKRLip_le_half (x : X) (L : ℝ≥0) (μ ν : Measure X) : localKRLip x L μ ν ≤ 1 / 2 :=
  localInf_le_half _

@[simp, grind =]
lemma localKRLip_self (x : X) (L : ℝ≥0) (μ : Measure X) : localKRLip x L μ μ = 0 :=
  localInf_eq_zero fun _ hε _ ↦ by simpa using hε

lemma localKRLip_comm (x : X) (L : ℝ≥0) (μ ν : Measure X) :
    localKRLip x L μ ν = localKRLip x L ν μ := by simp only [localKRLip_def, localKRBounded_comm]

lemma localKRLip_le_of_lt {x : X} {L : ℝ≥0} {μ ν : Measure X} {ε : ℝ} (hε0 : 0 < ε)
    (hεh : ε < 1 / 2) (h : localKRBounded x L (1 / ε) μ ν < ε) : localKRLip x L μ ν ≤ ε :=
  localInf_le_of_mem hε0 hεh h

lemma localKRBounded_lt_of_localKRLip_lt [OpensMeasurableSpace X] {x : X} {L : ℝ≥0}
    {μ ν : Measure X} (hμ : IsBoundedlyFinite μ) (hν : IsBoundedlyFinite ν) {ε : ℝ}
    (hε : ε ≤ 1 / 2) (hlt : localKRLip x L μ ν < ε) : localKRBounded x L (1 / ε) μ ν < ε :=
  localInf_lt_imp (localKRBounded_anti_inv_r hμ hν) hε hlt

private lemma exists_delta_localKRBounded_lt_of_localKRLip [OpensMeasurableSpace X] {x : X}
    {L : ℝ≥0} (hL : 0 < L) (L' : ℝ≥0) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {μ ν : Measure X}, IsBoundedlyFinite μ → IsBoundedlyFinite ν →
      localKRLip x L μ ν < δ → localKRBounded x L' r μ ν < ε := by
  let C : ℝ := max 1 ((L' : ℝ) / L); have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ : ℝ := min (ε / (2 * C)) (min (1 / (max r 0 + 1)) (1 / 4))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hrδ : r ≤ 1 / δ := by
    have h1 : δ ≤ 1 / (max r 0 + 1) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < max r 0 + 1), ← le_div_iff₀' hδ] at h1
    linarith [le_max_left r 0]
  refine ⟨δ, hδ, fun {μ ν} hμ hν hlt ↦ ?_⟩
  have hbd := localKRBounded_lt_of_localKRLip_lt hμ hν
    ((min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))) hlt
  have hsc := (localKRBounded_mono (L₁ := L') (hμ.cb_ne x _) (hν.cb_ne x _) le_rfl hrδ).trans
    (localKRBounded_le_max_mul (hμ.cb_ne x _) (hν.cb_ne x _) hL)
  have hCδ : C * δ ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le).trans_eq (by field_simp)
  linarith [mul_lt_mul_of_pos_left hbd hC]

/-- Triangle inequality for `MeasureTheory.localKRLip` on boundedly finite Borel measures. -/
theorem localKRLip_triangle [OpensMeasurableSpace X] (x : X) (L : ℝ≥0) {μ ν ρ : Measure X}
    (hμ : IsBoundedlyFinite μ) (hν : IsBoundedlyFinite ν) (hρ : IsBoundedlyFinite ρ) :
    localKRLip x L μ ρ ≤ localKRLip x L μ ν + localKRLip x L ν ρ :=
  localInf_triangle (localKRBounded_anti_inv_r hμ hν) (localKRBounded_anti_inv_r hν hρ)
    fun _ _ _ ↦ localKRBounded_triangle (hμ.cb_ne x _) (hν.cb_ne x _) (hρ.cb_ne x _)

lemma localKR_nonneg (x : X) (μ ν : Measure X) : 0 ≤ localKR x μ ν := localInf_nonneg _

lemma localKR_le_half (x : X) (μ ν : Measure X) : localKR x μ ν ≤ 1 / 2 := localInf_le_half _

@[simp, grind =]
lemma localKR_self (x : X) (μ : Measure X) : localKR x μ μ = 0 :=
  localInf_eq_zero fun _ hε _ ↦ by simpa using hε

lemma localKR_comm (x : X) (μ ν : Measure X) : localKR x μ ν = localKR x ν μ := by
  simp only [localKR_def, localKRBounded_comm]

lemma localKR_le_of_lt {x : X} {μ ν : Measure X} {ε : ℝ} (hε0 : 0 < ε) (hεh : ε < 1 / 2)
    (h : localKRBounded x (1 / ε).toNNReal (1 / ε) μ ν < ε) : localKR x μ ν ≤ ε :=
  localInf_le_of_mem hε0 hεh h

lemma localKRBounded_lt_of_localKR_lt [OpensMeasurableSpace X] {x : X} {μ ν : Measure X}
    (hμ : IsBoundedlyFinite μ) (hν : IsBoundedlyFinite ν) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hlt : localKR x μ ν < ε) : localKRBounded x (1 / ε).toNNReal (1 / ε) μ ν < ε :=
  localInf_lt_imp (localKRBounded_anti_inv_pair hμ hν) hε hlt

/-- Triangle inequality for `MeasureTheory.localKR` on boundedly finite Borel measures. -/
theorem localKR_triangle [OpensMeasurableSpace X] (x : X) {μ ν ρ : Measure X}
    (hμ : IsBoundedlyFinite μ) (hν : IsBoundedlyFinite ν) (hρ : IsBoundedlyFinite ρ) :
    localKR x μ ρ ≤ localKR x μ ν + localKR x ν ρ :=
  localInf_triangle (localKRBounded_anti_inv_pair hμ hν) (localKRBounded_anti_inv_pair hν hρ)
    fun _ _ _ ↦ localKRBounded_triangle (hμ.cb_ne x _) (hν.cb_ne x _) (hρ.cb_ne x _)

/-- The $1$-Lipschitz localized Kantorovich–Rubinstein distance is bounded above by `localKR`. -/
lemma localKRLip_one_le_localKR [OpensMeasurableSpace X] (x : X) {μ ν : Measure X}
    (hμ : IsBoundedlyFinite μ) (hν : IsBoundedlyFinite ν) : localKRLip x 1 μ ν ≤ localKR x μ ν :=
  localInf_le_of_imp fun _ hε0 hεh hlt ↦ (localKRBounded_mono (hμ.cb_ne x _) (hν.cb_ne x _) (by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, Real.coe_toNNReal _ (by positivity), le_div_iff₀ hε0]
    linarith) le_rfl).trans_lt hlt
end LocalKRDefs

section AmbientMetricMono
/-- Ambient metric monotonicity for `MeasureTheory.localKRBounded`: if $d_1 \le d_2$ on the same
measurable space and $d_1(\cdot, x) = d_2(\cdot, x)$, then $F_x^{L, r, d_1} \le F_x^{L, r, d_2}$. -/
theorem localKRBounded_le_of_dist_le {Z : Type*} [MeasurableSpace Z] (m₁ m₂ : PseudoMetricSpace Z)
    (hOpens₂ : @OpensMeasurableSpace Z m₂.toUniformSpace.toTopologicalSpace _)
    (hle : ∀ u v : Z, @dist Z m₁.toDist u v ≤ @dist Z m₂.toDist u v)
    {x : Z} (hbase : ∀ u : Z, @dist Z m₁.toDist u x = @dist Z m₂.toDist u x)
    (L : ℝ≥0) (r : ℝ) {μ ν : Measure Z}
    (hμ : μ (@closedBall Z m₂ x r) ≠ ∞) (hν : ν (@closedBall Z m₂ x r) ≠ ∞) :
    @localKRBounded Z m₁ _ x L r μ ν ≤ @localKRBounded Z m₂ _ x L r μ ν := by
  refine @localKRBounded_le Z m₁ _ x L r μ ν _ fun g hg ↦
    @abs_integral_sub_le_localKRBounded Z m₂ _ hOpens₂ x L r μ ν hμ hν g
      ⟨hg.1, @LipschitzWith.of_dist_le_mul _ _ m₂ _ L g fun u v ↦
        (@LipschitzWith.dist_le_mul _ _ m₁ _ L g hg.2.1 u v).trans
          (mul_le_mul_of_nonneg_left (hle u v) L.2), ?_⟩
  have hball : @closedBall Z m₁ x r = @closedBall Z m₂ x r := by
    ext u; simp only [mem_closedBall, hbase u]
  exact @closure_minimal Z m₂.toUniformSpace.toTopologicalSpace _ _
    ((@subset_closure Z m₁.toUniformSpace.toTopologicalSpace (@support Z ℝ _ g)).trans
      (hball ▸ hg.2.2)) (@isClosed_closedBall Z m₂ x r)

/-- Ambient metric monotonicity for `MeasureTheory.localKR`: if $d_1 \le d_2$ and
$d_1(\cdot, x) = d_2(\cdot, x)$, then $F_x^{d_1}(\mu, \nu) \le F_x^{d_2}(\mu, \nu)$. -/
theorem localKR_le_of_dist_le {Z : Type*} [MeasurableSpace Z] (m₁ m₂ : PseudoMetricSpace Z)
    (hOpens₂ : @OpensMeasurableSpace Z m₂.toUniformSpace.toTopologicalSpace _)
    (hle : ∀ u v : Z, @dist Z m₁.toDist u v ≤ @dist Z m₂.toDist u v)
    {x : Z} (hbase : ∀ u : Z, @dist Z m₁.toDist u x = @dist Z m₂.toDist u x)
    {μ ν : Measure Z} (hμ : @IsBoundedlyFinite Z m₂.toBornology _ μ)
    (hν : @IsBoundedlyFinite Z m₂.toBornology _ ν) :
    @localKR Z m₁ _ x μ ν ≤ @localKR Z m₂ _ x μ ν :=
  localInf_le_of_imp fun _ _ _ hlt ↦ (localKRBounded_le_of_dist_le m₁ m₂ hOpens₂ hle hbase _ _
    (@IsBoundedlyFinite.cb_ne Z m₂ _ _ hμ x _) (@IsBoundedlyFinite.cb_ne Z m₂ _ _ hν x _)).trans_lt
    hlt
end AmbientMetricMono

/-! ### Equivalence with local weak* convergence -/

section LocalKRWeak
variable {X : Type*}

private lemma tendsto_localKR_of_tendsto_localKRBounded [PseudoMetricSpace X] [MeasurableSpace X]
    {x : X} {μs : ℕ → Measure X} {μ : Measure X}
    (hbd : ∀ (L' : ℝ≥0) (r : ℝ), Tendsto (fun i ↦ localKRBounded x L' r (μs i) μ) atTop (𝓝 0)) :
    Tendsto (fun i ↦ localKR x (μs i) μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 4); have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hbd (1 / δ).toNNReal (1 / δ)) δ hδ
  exact ⟨N, fun i hi ↦ dist_zero_lt_of_lt (localKR_nonneg ..) <|
    (localKR_le_of_lt hδ (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
      (lt_of_dist_zero_lt (localKRBounded_nonneg ..) (hN i hi))).trans_lt
      (by linarith [min_le_left (ε / 2) (1 / 4 : ℝ)])⟩

private lemma tendsto_localKRBounded_of_tendsto_localKRLip [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {x : X} {L : ℝ≥0} (hL : 0 < L) {μs : ℕ → Measure X} {μ : Measure X}
    (hμs : ∀ i, IsBoundedlyFinite (μs i)) (hμ : IsBoundedlyFinite μ)
    (ht : Tendsto (fun i ↦ localKRLip x L (μs i) μ) atTop (𝓝 0)) (L' : ℝ≥0) (r : ℝ) :
    Tendsto (fun i ↦ localKRBounded x L' r (μs i) μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at ht ⊢; intro ε hε
  obtain ⟨δ, hδ, hstep⟩ := exists_delta_localKRBounded_lt_of_localKRLip (x := x) hL L' r hε
  obtain ⟨N, hN⟩ := ht δ hδ
  exact ⟨N, fun i hi ↦ dist_zero_lt_of_lt (localKRBounded_nonneg ..)
    (hstep (hμs i) hμ (lt_of_dist_zero_lt (localKRLip_nonneg ..) (hN i hi)))⟩

/-- For every $L > 0$, convergence in `MeasureTheory.localKR` is equivalent to convergence in
`MeasureTheory.localKRLip` along sequences of boundedly finite Borel measures. -/
theorem tendsto_localKR_iff_tendsto_localKRLip [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {x : X} {L : ℝ≥0} (hL : 0 < L) {μs : ℕ → Measure X} {μ : Measure X}
    (hμs : ∀ i, IsBoundedlyFinite (μs i)) (hμ : IsBoundedlyFinite μ) :
    Tendsto (fun i ↦ localKR x (μs i) μ) atTop (𝓝 0) ↔
      Tendsto (fun i ↦ localKRLip x L (μs i) μ) atTop (𝓝 0) := by
  refine ⟨fun ht ↦ ?_, fun ht ↦ tendsto_localKR_of_tendsto_localKRBounded
    (tendsto_localKRBounded_of_tendsto_localKRLip hL hμs hμ ht)⟩
  rw [Metric.tendsto_atTop] at ht ⊢; intro ε hε
  let δ : ℝ := min (ε / 2) (min (1 / ((L : ℝ) + 1)) (1 / 4))
  have hδ : 0 < δ := lt_min (half_pos hε) (lt_min (by positivity) (by norm_num))
  have hδh : δ < 1 / 2 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have hLδ : L ≤ (1 / δ).toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), le_div_iff₀ hδ]
    have h1 : δ ≤ 1 / ((L : ℝ) + 1) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) + 1), mul_comm] at h1; linarith
  obtain ⟨N, hN⟩ := ht δ hδ; refine ⟨N, fun i hi ↦ dist_zero_lt_of_lt (localKRLip_nonneg ..) ?_⟩
  have hle : localKRLip x L (μs i) μ ≤ δ := localKRLip_le_of_lt hδ hδh <|
    (localKRBounded_mono ((hμs i).cb_ne x _) (hμ.cb_ne x _) hLδ le_rfl).trans_lt <|
      localKRBounded_lt_of_localKR_lt (hμs i) hμ hδh.le
        (lt_of_dist_zero_lt (localKR_nonneg ..) (hN i hi))
  linarith [min_le_left (ε / 2) (min (1 / ((L : ℝ) + 1)) (1 / 4))]

private lemma eventually_integral_sub_le_of_nonneg_localKR [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {x : X} {μs : ℕ → Measure X} {μ : Measure X}
    (hμs : ∀ i, IsBoundedlyFinite (μs i)) (hμ : IsBoundedlyFinite μ)
    (ht : ∀ (L' : ℝ≥0) (r : ℝ), Tendsto (fun i ↦ localKRBounded x L' r (μs i) μ) atTop (𝓝 0))
    {h : X → ℝ} (hc : Continuous h) {M R : ℝ} (hM : 1 ≤ M) (h0 : ∀ y, 0 ≤ h y)
    (hbd : ∀ y, h y ≤ M) (hsupp : tsupport h ⊆ closedBall x R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∫ y, h y ∂μ - ε ≤ ∫ y, h y ∂(μs i) := by
  have : Nonempty X := ⟨x⟩; let hk : ℕ → X → ℝ := fun k y ↦ ⨅ w : X, (h w + (k : ℝ) * dist w y)
  have hbdd : ∀ (k : ℕ) (y : X), BddBelow (range fun w : X ↦ h w + (k : ℝ) * dist w y) :=
    fun _ _ ↦ ⟨0, by rintro _ ⟨w, rfl⟩; exact add_nonneg (h0 w) (by positivity)⟩
  have hk0 : ∀ (k : ℕ) (y : X), 0 ≤ hk k y :=
    fun _ _ ↦ le_ciInf fun w ↦ add_nonneg (h0 w) (by positivity)
  have hk_le : ∀ (k : ℕ) (y : X), hk k y ≤ h y :=
    fun k y ↦ (ciInf_le (hbdd k y) y).trans_eq (by simp)
  have hk_lip : ∀ (k : ℕ), LipschitzWith (k : ℝ≥0) (hk k) := fun k ↦
    LipschitzWith.of_dist_le_mul fun y z ↦ by
      have h1 : ∀ a b, hk k a - hk k b ≤ (k : ℝ) * dist a b := fun a b ↦ by
        rw [sub_le_iff_le_add, ← sub_le_iff_le_add']; refine le_ciInf fun w ↦ ?_
        linarith [ciInf_le (hbdd k a) w, mul_le_mul_of_nonneg_left
          (dist_comm b a ▸ dist_triangle w b a) (Nat.cast_nonneg k)]
      rw [Real.dist_eq, NNReal.coe_natCast, abs_le]
      exact ⟨by have hzy := h1 z y; rw [dist_comm] at hzy; linarith, h1 y z⟩
  have hk_supp : ∀ k, tsupport (hk k) ⊆ closedBall x R := fun k ↦
    closure_minimal (fun y hy ↦ by_contra fun hnb ↦ mem_support.mp hy <| le_antisymm
      ((hk_le k y).trans_eq (image_eq_zero_of_notMem_tsupport fun hm ↦ hnb (hsupp hm))) (hk0 k y))
      isClosed_closedBall
  have hk_tendsto : ∀ y, Tendsto (fun k ↦ hk k y) atTop (𝓝 (h y)) := fun y ↦
    Metric.tendsto_atTop.mpr fun δ hδ ↦ by
      obtain ⟨ρ, hρ, hcont⟩ := continuousAt_iff.mp hc.continuousAt (δ / 2) (half_pos hδ)
      obtain ⟨K, hK⟩ := exists_nat_ge (M / ρ); refine ⟨K, fun k hkK ↦ ?_⟩
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hk_le k y)), neg_sub]
      have hlow : h y - δ / 2 ≤ hk k y := le_ciInf fun w ↦ by
        by_cases hw : dist w y < ρ
        · linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hcont hw)).1,
            show 0 ≤ (k : ℝ) * dist w y by positivity]
        · have hge : M ≤ (k : ℝ) * dist w y := (by field_simp : M = (M / ρ) * ρ).trans_le
            (mul_le_mul (hK.trans (Nat.cast_le.mpr hkK)) (not_lt.mp hw) hρ.le (Nat.cast_nonneg k))
          linarith [h0 w, hbd y]
      linarith
  obtain ⟨k, hk_close⟩ := Metric.tendsto_atTop.mp (tendsto_integral_of_dominated_convergence
    (fun y ↦ (closedBall x R).indicator (fun _ ↦ M) y)
    (fun k ↦ (hk_lip k).continuous.aestronglyMeasurable)
    (ind_const_int isClosed_closedBall.measurableSet (hμ.cb_ne x R) M)
    (fun k ↦ ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hk0 k y)]; by_cases hy : y ∈ closedBall x R
      · simp only [hy, indicator_of_mem]; exact (hk_le k y).trans (hbd y)
      · simp [hy, image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hk_supp k hm)])
    (ae_of_all _ hk_tendsto)) (ε / 2) (half_pos hε)
  have hMpos : 0 < M := by linarith
  have htest : localKRTest x (k : ℝ≥0) R (fun y ↦ M⁻¹ * hk k y) :=
    ⟨fun y ↦ ⟨by linarith [mul_nonneg (inv_nonneg.mpr hMpos.le) (hk0 k y)],
      (inv_mul_le_iff₀ hMpos).mpr (by simpa using (hk_le k y).trans (hbd y))⟩,
      LipschitzWith.of_dist_le_mul fun y z ↦ by
        rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hMpos), ← Real.dist_eq]
        exact (mul_le_mul (inv_le_one_of_one_le₀ hM) ((hk_lip k).dist_le_mul y z) dist_nonneg
          zero_le_one).trans_eq (one_mul _),
      (tsupport_const_mul_subset M⁻¹ (hk k)).trans (hk_supp k)⟩
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (ht (k : ℝ≥0) R)) (ε / (2 * M)) (by positivity)
  refine eventually_atTop.mpr ⟨N, fun i hi ↦ ?_⟩
  have hdiff := (abs_integral_sub_le_localKRBounded ((hμs i).cb_ne x R) (hμ.cb_ne x R) htest
    ).trans_lt (lt_of_dist_zero_lt (localKRBounded_nonneg ..) (hN i hi))
  rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hMpos),
    inv_mul_lt_iff₀ hMpos] at hdiff
  have hle_int : ∫ y, hk k y ∂(μs i) ≤ ∫ y, h y ∂(μs i) := integral_mono
    (by simpa [mul_inv_cancel_left₀ hMpos.ne'] using
      (htest.integrable ((hμs i).cb_ne x R)).const_mul M)
    ((hμs i).integrable_of_continuous hc (isBounded_range_Icc fun y ↦ ⟨h0 y, hbd y⟩)
      (isBounded_closedBall.subset hsupp)) (hk_le k)
  have hdiff' : |∫ y, hk k y ∂(μs i) - ∫ y, hk k y ∂μ| < ε / 2 := hdiff.trans_eq (by field_simp)
  linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hk_close k le_rfl)).1, (abs_lt.mp hdiff').1]

/-- Convergence in `MeasureTheory.localKRLip` ($L > 0$) implies local weak* convergence on any
pseudometric space with Borel-measurable open sets. -/
theorem tendstoLocalWeak_of_tendsto_localKRLip [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {x : X} {L : ℝ≥0} (hL : 0 < L) {μs : ℕ → Measure X} {μ : Measure X}
    (hμs : ∀ i, IsBoundedlyFinite (μs i)) (hμ : IsBoundedlyFinite μ)
    (ht : Tendsto (fun i ↦ localKRLip x L (μs i) μ) atTop (𝓝 0)) : TendstoLocalWeak μs μ := by
  have hkr := tendsto_localKRBounded_of_tendsto_localKRLip hL hμs hμ ht
  intro g hg hbd hsupp; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨C, hC⟩ := isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hbd
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_subset_closedBall x |>.mp hsupp
  let M : ℝ := max (max C 0) 1; let R : ℝ := max R₀ 0
  let φ : X → ℝ := unitRadialCutoff x R (R + 1)
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hgM : ∀ y, |g y| ≤ M := fun y ↦
    (show |g y| ≤ C by
      simpa [Real.dist_eq] using hC (mem_range_self y)).trans
        ((le_max_left C 0).trans (le_max_left _ 1))
  have hsuppR : tsupport g ⊆ closedBall x R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ 0))
  have hφ_test : localKRTest x 1 (R + 1) φ :=
    localKRTest_unitRadialCutoff x one_pos (by norm_num)
  obtain ⟨Nφ, hNφ⟩ := (Metric.tendsto_atTop.mp (hkr 1 (R + 1))) (ε / (4 * M)) (by positivity)
  have hside : ∀ s : ℝ, |s| = 1 →
      ∀ᶠ i in atTop, ∫ y, s * g y ∂μ - ε / 2 ≤ ∫ y, s * g y ∂(μs i) := fun s hs ↦ by
    let h : X → ℝ := fun y ↦ s * g y + M * φ y
    have hsgM : ∀ y, |s * g y| ≤ M := fun y ↦ by rw [abs_mul, hs, one_mul]; exact hgM y
    have h0 : ∀ y, 0 ≤ h y := fun y ↦ by
      by_cases hy : y ∈ closedBall x R
      · simp only [h, φ, unitRadialCutoff_eq_one (lt_add_one R) hy, mul_one]
        linarith [(abs_le.mp (hsgM y)).1]
      · simp only [h, image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hsuppR hm), mul_zero, zero_add]
        exact mul_nonneg hMpos.le (unitRadialCutoff_nonneg x R (R + 1) y)
    have hle : ∀ y, h y ≤ 2 * M := fun y ↦ by
      dsimp only [h]; nlinarith [(abs_le.mp (hsgM y)).2, unitRadialCutoff_le_one x R (R + 1) y]
    have hsupp_h : tsupport h ⊆ closedBall x (R + 1) :=
      closure_minimal (fun y hy ↦ by_contra fun hnb ↦ mem_support.mp hy <| by
        simp [h, image_eq_zero_of_notMem_tsupport fun hm ↦
          hnb (closedBall_subset_closedBall (by linarith) (hsuppR hm)),
          hφ_test.apply_eq_zero_of_notMem hnb]) isClosed_closedBall
    have hev_h := eventually_integral_sub_le_of_nonneg_localKR hμs hμ hkr
      ((continuous_const.mul hg).add (continuous_const.mul hφ_test.2.1.continuous))
      (by linarith [le_max_right (max C 0) 1] : (1 : ℝ) ≤ 2 * M) h0 hle hsupp_h
      (show 0 < ε / 4 by positivity)
    filter_upwards [hev_h, eventually_atTop.mpr ⟨Nφ, fun i hi ↦
      (abs_integral_sub_le_localKRBounded ((hμs i).cb_ne x _) (hμ.cb_ne x _) hφ_test).trans_lt
        (lt_of_dist_zero_lt (localKRBounded_nonneg ..) (hNφ i hi))⟩] with i hi_h hi_φ
    have hsplit : ∀ (ρ : Measure X), IsBoundedlyFinite ρ →
        ∫ y, h y ∂ρ = (∫ y, s * g y ∂ρ) + M * ∫ y, φ y ∂ρ := fun ρ hρ ↦ by
      simpa [h, integral_const_mul] using integral_add
        ((hρ.integrable_of_continuous hg hbd hsupp).const_mul s)
        ((hφ_test.integrable (hρ.cb_ne x _)).const_mul M)
    have hφ_err : M * (∫ y, φ y ∂(μs i) - ∫ y, φ y ∂μ) < ε / 4 :=
      (mul_lt_mul_of_pos_left (abs_lt.mp hi_φ).2 hMpos).trans_eq (by field_simp)
    change ∫ y, h y ∂μ - ε / 4 ≤ ∫ y, h y ∂(μs i) at hi_h
    linarith [hsplit (μs i) (hμs i), hsplit μ hμ]
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hside 1 (by norm_num)).and (hside (-1) (by norm_num)))
  refine ⟨N, fun i hi ↦ ?_⟩; obtain ⟨hi1, hi2⟩ := hN i hi
  simp only [one_mul, neg_one_mul, integral_neg] at hi1 hi2
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Convergence in `MeasureTheory.localKR` implies local weak* convergence on any pseudometric
space with Borel-measurable open sets. -/
theorem tendstoLocalWeak_of_tendsto_localKR [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {x : X} {μs : ℕ → Measure X} {μ : Measure X}
    (hμs : ∀ i, IsBoundedlyFinite (μs i)) (hμ : IsBoundedlyFinite μ)
    (ht : Tendsto (fun i ↦ localKR x (μs i) μ) atTop (𝓝 0)) : TendstoLocalWeak μs μ :=
  tendstoLocalWeak_of_tendsto_localKRLip one_pos hμs hμ
    ((tendsto_localKR_iff_tendsto_localKRLip one_pos hμs hμ).mp ht)

private lemma exists_localKRTest_extend_of_lipschitzOn [PseudoMetricSpace X] {x : X} {L : ℝ≥0}
    (hL : 0 < L) {r : ℝ} {K : Set X} {f : K → ℝ} (hf_bd : ∀ y : K, f y ∈ Icc (-1 : ℝ) 1)
    (hf_lip : LipschitzWith L f) (hf_zero : ∀ y : K, y.1 ∉ closedBall x r → f y = 0) :
    ∃ h : X → ℝ, localKRTest x L (r + 1 / (L : ℝ)) h ∧ ∀ y : K, h y.1 = f y := by
  classical
  let r' : ℝ := r + 1 / (L : ℝ); let F : X → ℝ := fun u ↦ if hu : u ∈ K then f ⟨u, hu⟩ else 0
  have hLpos : (0 : ℝ) < L := NNReal.coe_pos.mpr hL
  have hF0 : ∀ u, u ∉ closedBall x r' → F u = 0 := fun u hu ↦ by
    dsimp only [F]; split_ifs with hK
    · exact hf_zero ⟨u, hK⟩ fun hm ↦
        hu (closedBall_subset_closedBall (by linarith [div_pos one_pos hLpos]) hm)
    · rfl
  have hcross : ∀ a ∈ K, ∀ b ∉ closedBall x r',
      dist (F a) (F b) ≤ (L : ℝ) * dist a b := fun a ha b hb ↦ by
    rw [hF0 b hb, show F a = f ⟨a, ha⟩ by simp [F, ha], Real.dist_eq, sub_zero]
    by_cases har : a ∈ closedBall x r
    · have hab : 1 / (L : ℝ) ≤ dist a b := by
        linarith [mem_closedBall.mp har, not_le.mp (by simpa [mem_closedBall] using hb),
          dist_comm b a ▸ dist_triangle b a x]
      exact (abs_le.mpr (hf_bd ⟨a, ha⟩)).trans <|
        (by field_simp : (1 : ℝ) = (L : ℝ) * (1 / (L : ℝ))).trans_le
          (mul_le_mul_of_nonneg_left hab L.2)
    · rw [hf_zero ⟨a, ha⟩ har, abs_zero]; positivity
  have hF_lip : LipschitzOnWith L F (K ∪ (closedBall x r')ᶜ) :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun u hu v hv ↦ by
      rcases hu with huK | huO <;> rcases hv with hvK | hvO
      · simpa [F, huK, hvK, Subtype.dist_eq] using hf_lip.dist_le_mul ⟨u, huK⟩ ⟨v, hvK⟩
      · exact hcross u huK v hvO
      · rw [dist_comm (F u), dist_comm u v]; exact hcross v hvK u huO
      · rw [hF0 u huO, hF0 v hvO, dist_self]; positivity
  obtain ⟨h, hh_lip, hh_eq, hh_mem⟩ := hF_lip.extend_real_mem_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    fun u _ ↦ by
      dsimp only [F]; split_ifs with hK
      exacts [hf_bd ⟨u, hK⟩, ⟨by norm_num, by norm_num⟩]
  exact ⟨h, ⟨hh_mem, hh_lip, closure_minimal (fun u hu ↦ by_contra fun hnb ↦ mem_support.mp hu <|
    by rw [← hh_eq (Or.inr hnb), hF0 u hnb]) isClosed_closedBall⟩,
    fun y ↦ by rw [← hh_eq (Or.inl y.2)]; simp [F, y.2]⟩

private lemma tendsto_localKRBounded_of_tendstoLocalWeak [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {x : X} {μs : ℕ → Measure X}
    {μ : Measure X} (hμs : ∀ i, IsBoundedlyFinite (μs i)) (hμ : IsBoundedlyFinite μ)
    (hw : TendstoLocalWeak μs μ) (L : ℝ≥0) (r : ℝ) :
    Tendsto (fun i ↦ localKRBounded x L r (μs i) μ) atTop (𝓝 0) := by
  let L₁ : ℝ≥0 := max L 1; have hL₁ : 0 < L₁ := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  suffices hL₁_t : Tendsto (fun i ↦ localKRBounded x L₁ r (μs i) μ) atTop (𝓝 0) by
    exact squeeze_zero (fun _ ↦ localKRBounded_nonneg ..) (fun i ↦
      localKRBounded_mono ((hμs i).cb_ne x r) (hμ.cb_ne x r) (le_max_left L 1) le_rfl) hL₁_t
  rw [Metric.tendsto_atTop]; intro ε hε
  have hltb := isLocallyTightBounded_of_tendstoLocalWeak x hμs hμ hw
  let r' : ℝ := r + 1 / (L₁ : ℝ); let R : ℝ := max r' 0 + 1
  have hr'R : r' ≤ R := by linarith [le_max_left r' 0]
  obtain ⟨M₁, hM₁⟩ := hltb.1 R (by positivity); let M : ℝ := (M₁ : ℝ) + 1
  have hM_mem : ∀ ρ ∈ range μs ∪ {μ}, ρ.real (closedBall x r') ≤ M := fun ρ hρ ↦ by
    have h1 := (measure_mono (closedBall_subset_closedBall hr'R)).trans (hM₁ ρ hρ)
    linarith [show ρ.real (closedBall x r') ≤ (M₁ : ℝ) by
      simpa [Measure.real_def] using ENNReal.toReal_mono ENNReal.coe_ne_top h1]
  obtain ⟨K, hK_comp, hK_m⟩ := hltb.2 R (by positivity) (ENNReal.ofReal (ε / 12))
    (ENNReal.ofReal_pos.mpr (by positivity))
  have hK_mem : ∀ ρ ∈ range μs ∪ {μ}, ρ.real (closedBall x r' \ K) ≤ ε / 12 := fun ρ hρ ↦
    ofReal_toReal_le_of_le (by positivity) ((measure_mono <|
      sdiff_subset_sdiff_left (closedBall_subset_closedBall hr'R)).trans (hK_m ρ hρ))
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let A : Set (BoundedContinuousFunction K ℝ) := { f | (∀ y : K, f y ∈ Icc (-1 : ℝ) 1) ∧
    LipschitzWith L₁ f ∧ ∀ y : K, y.1 ∉ closedBall x r → f y = 0 }
  have hev : ∀ y : K, Continuous (fun f : BoundedContinuousFunction K ℝ ↦ f y) := fun y ↦
    (continuous_apply y).comp BoundedContinuousFunction.continuous_coe
  have hA_cl : IsClosed A := by
    rw [show A = (⋂ y : K, (fun f : BoundedContinuousFunction K ℝ ↦ f y) ⁻¹' Icc (-1 : ℝ) 1) ∩
      ((⋂ (y : K) (z : K), { f : BoundedContinuousFunction K ℝ |
        dist (f y) (f z) ≤ (L₁ : ℝ) * dist y z }) ∩
      ⋂ (y : K) (_ : y.1 ∉ closedBall x r), { f : BoundedContinuousFunction K ℝ | f y = 0 }) by
      ext f; simp [A, lipschitzWith_iff_dist_le_mul]]
    exact (isClosed_iInter fun y ↦ isClosed_Icc.preimage (hev y)).inter <|
      (isClosed_iInter fun y ↦ isClosed_iInter fun z ↦
        isClosed_le ((hev y).dist (hev z)) continuous_const).inter <|
      isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ isClosed_eq (hev y) continuous_const
  have hA_comp : IsCompact A := BoundedContinuousFunction.arzela_ascoli₂ (Icc (-1 : ℝ) 1)
    isCompact_Icc A hA_cl (fun _ _ hf ↦ hf.1 _) <| UniformEquicontinuous.equicontinuous <|
    uniformEquicontinuous_iff.mpr fun δ hδ ↦ ⟨δ / (L₁ : ℝ), by positivity, fun y z hyz f ↦
      (f.2.2.1.dist_le_mul y z).trans_lt <|
        (mul_lt_mul_of_pos_left hyz (NNReal.coe_pos.mpr hL₁)).trans_eq (by field_simp)⟩
  let δ : ℝ := ε / (12 * M); have hδ : 0 < δ := by positivity
  obtain ⟨F, hFA, hF_cov⟩ := hA_comp.elim_nhds_subcover (fun f ↦ ball f δ)
    (fun f _ ↦ ball_mem_nhds f hδ)
  choose H hH_test hH_eq using fun f : F ↦
    exists_localKRTest_extend_of_lipschitzOn hL₁ (hFA f.1 f.2).1 (hFA f.1 f.2).2.1 (hFA f.1 f.2).2.2
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_all.mpr fun f : F ↦
    (Metric.tendsto_atTop.mp (hw (H f) (hH_test f).2.1.continuous
      (isBounded_range_Icc (hH_test f).1) (isBounded_closedBall.subset (hH_test f).2.2))
      (ε / 4) (by positivity)).elim fun Nf hNf ↦
      eventually_atTop.mpr ⟨Nf, fun i hi ↦ by simpa [Real.dist_eq] using hNf i hi⟩)
  refine ⟨N, fun i hi ↦ dist_zero_lt_of_lt (localKRBounded_nonneg ..) <|
    (localKRBounded_le (C := 11 * ε / 12) fun g hg ↦ ?_).trans_lt (by linarith)⟩
  let gK : BoundedContinuousFunction K ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun y : K ↦ g y.1, hg.2.1.continuous.comp continuous_subtype_val⟩ 2 fun y z ↦ by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      linarith [abs_sub (g y.1) (g z.1), hg.abs_le_one y.1, hg.abs_le_one z.1]
  have hcov := hF_cov (⟨fun y ↦ hg.1 y.1, LipschitzWith.of_dist_le_mul fun y z ↦
    hg.2.1.dist_le_mul y.1 z.1, fun y hy ↦ hg.apply_eq_zero_of_notMem hy⟩ : gK ∈ A)
  simp only [mem_iUnion, mem_ball] at hcov; obtain ⟨f0, hf0, hdist⟩ := hcov; let f : F := ⟨f0, hf0⟩
  have hgH_K : ∀ y ∈ K, |g y - H f y| ≤ δ := fun y hy ↦ by
    have h1 := BoundedContinuousFunction.dist_coe_le_dist (f := gK) (g := f.1) ⟨y, hy⟩
    rw [show gK ⟨y, hy⟩ = g y from rfl, ← hH_eq f ⟨y, hy⟩, Real.dist_eq] at h1
    exact h1.trans hdist.le
  have herr : ∀ (ρ : Measure X), IsBoundedlyFinite ρ → ρ.real (closedBall x r') ≤ M →
      ρ.real (closedBall x r' \ K) ≤ ε / 12 → |∫ y, g y ∂ρ - ∫ y, H f y ∂ρ| ≤ ε / 4 := by
    intro ρ hρ hρM hρK
    have hrr' : r ≤ r' := by linarith [show (0 : ℝ) < 1 / (L₁ : ℝ) by positivity]
    have hint_g := (hg.mono le_rfl hrr').integrable (hρ.cb_ne x r')
    have hint_H := (hH_test f).integrable (hρ.cb_ne x r')
    have hm2 : MeasurableSet (closedBall x r' \ K) :=
      isClosed_closedBall.measurableSet.diff hK_comp.isClosed.measurableSet
    have hint1 := ind_const_int isClosed_closedBall.measurableSet (hρ.cb_ne x r') δ
    have hint2 := ind_const_int hm2 (hρ.cb_sdiff_ne x r' K) (2 : ℝ)
    rw [← integral_sub hint_g hint_H]
    refine abs_integral_le_integral_abs.trans <|
      (integral_mono (hint_g.sub hint_H).norm (hint1.add hint2) fun y ↦ by
        change |g y - H f y| ≤ (closedBall x r').indicator (fun _ ↦ δ) y +
          (closedBall x r' \ K).indicator (fun _ ↦ 2) y
        by_cases hyr : y ∈ closedBall x r'
        · by_cases hyK : y ∈ K
          · simp [hyr, show y ∉ closedBall x r' \ K from fun h ↦ h.2 hyK, hgH_K y hyK]
          · simp only [hyr, show y ∈ closedBall x r' \ K from ⟨hyr, hyK⟩, indicator_of_mem]
            linarith [abs_sub (g y) (H f y), hg.abs_le_one y, (hH_test f).abs_le_one y]
        · simp [hyr, show y ∉ closedBall x r' \ K from fun h ↦ hyr h.1,
            hg.apply_eq_zero_of_notMem fun hm ↦ hyr (closedBall_subset_closedBall hrr' hm),
            (hH_test f).apply_eq_zero_of_notMem hyr]).trans <| ?_
    simp only [Pi.add_apply]
    rw [integral_add hint1 hint2, integral_indicator_const _ isClosed_closedBall.measurableSet,
      integral_indicator_const _ hm2]; simp only [smul_eq_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_right hρM hδ.le)
      (mul_le_mul_of_nonneg_right hρK (by norm_num))).trans_eq
      (by dsimp only [δ]; field_simp [show M ≠ 0 by positivity]; ring)
  linarith [herr (μs i) (hμs i) (hM_mem _ (Or.inl ⟨i, rfl⟩)) (hK_mem _ (Or.inl ⟨i, rfl⟩)),
    herr μ hμ (hM_mem _ (Or.inr rfl)) (hK_mem _ (Or.inr rfl)),
    abs_sub_le (∫ y, g y ∂(μs i)) (∫ y, H f y ∂(μs i)) (∫ y, g y ∂μ),
    abs_sub_le (∫ y, H f y ∂(μs i)) (∫ y, H f y ∂μ) (∫ y, g y ∂μ),
    abs_sub_comm (∫ y, H f y ∂μ) (∫ y, g y ∂μ), hN i hi f]

/-- On a complete separable metric Borel space, convergence in `MeasureTheory.localKR` is
equivalent to local weak* convergence along sequences of boundedly finite Borel measures. -/
theorem tendsto_localKR_iff_tendstoLocalWeak [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {x : X}
    {μs : ℕ → Measure X} {μ : Measure X} (hμs : ∀ i, IsBoundedlyFinite (μs i))
    (hμ : IsBoundedlyFinite μ) :
    Tendsto (fun i ↦ localKR x (μs i) μ) atTop (𝓝 0) ↔ TendstoLocalWeak μs μ :=
  ⟨tendstoLocalWeak_of_tendsto_localKR hμs hμ, fun hw ↦ tendsto_localKR_of_tendsto_localKRBounded
    (tendsto_localKRBounded_of_tendstoLocalWeak hμs hμ hw)⟩

/-- On a complete separable metric Borel space, convergence in `MeasureTheory.localKRLip` ($L > 0$)
is equivalent to local weak* convergence along sequences of boundedly finite Borel measures. -/
theorem tendsto_localKRLip_iff_tendstoLocalWeak [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {x : X} {L : ℝ≥0} (hL : 0 < L)
    {μs : ℕ → Measure X} {μ : Measure X} (hμs : ∀ i, IsBoundedlyFinite (μs i))
    (hμ : IsBoundedlyFinite μ) :
    Tendsto (fun i ↦ localKRLip x L (μs i) μ) atTop (𝓝 0) ↔ TendstoLocalWeak μs μ :=
  (tendsto_localKR_iff_tendsto_localKRLip hL hμs hμ).symm.trans
    (tendsto_localKR_iff_tendstoLocalWeak hμs hμ)
end LocalKRWeak

/-! ### Metric definiteness, completeness, and separability -/

section LocalKRMetricSpace
variable {X : Type*}

/-- For every $L > 0$, `MeasureTheory.localKRLip` separates boundedly finite Borel measures on a
metric space. -/
theorem localKRLip_eq_zero_iff [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (x : X)
    {L : ℝ≥0} (hL : 0 < L) {μ ν : Measure X} (hμ : IsBoundedlyFinite μ)
    (hν : IsBoundedlyFinite ν) : localKRLip x L μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ localKRLip_self x L μ⟩
  have hw₁ := tendstoLocalWeak_of_tendsto_localKRLip (x := x) hL (fun _ ↦ hμ) hν
    (h0 ▸ tendsto_const_nhds)
  have hw₂ := tendstoLocalWeak_of_tendsto_localKRLip (x := x) hL (fun _ ↦ hν) hμ
    (by simp only [localKRLip_comm, h0]; exact tendsto_const_nhds)
  have hcl : ∀ C : Set X, IsClosed C → IsBounded C → μ C = ν C := fun C hC hCbd ↦
    le_antisymm ((limsup_const _).symm.trans_le (hw₁.limsup_closed_le (fun _ ↦ hμ) hν hC hCbd))
      ((limsup_const _).symm.trans_le (hw₂.limsup_closed_le (fun _ ↦ hν) hμ hC hCbd))
  have hrestr : ∀ k : ℕ, μ.restrict (closedBall x k) = ν.restrict (closedBall x k) := fun k ↦ by
    have := hμ.isFiniteMeasure_restrict (isBounded_closedBall (x := x) (r := (k : ℝ)))
    have := hν.isFiniteMeasure_restrict (isBounded_closedBall (x := x) (r := (k : ℝ)))
    exact ext_of_generate_finite { s : Set X | IsClosed s }
      (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
      (fun s hs ↦ by
        simp only [Measure.restrict_apply hs.measurableSet]
        exact hcl _ (hs.inter isClosed_closedBall) (isBounded_closedBall.subset inter_subset_right))
      (by
        simpa only [Measure.restrict_apply_univ] using
          hcl _ isClosed_closedBall isBounded_closedBall)
  refine Measure.ext fun s hs ↦ ?_
  have hcov : (⋃ k : ℕ, s ∩ closedBall x (k : ℝ)) = s := by
    ext y; simp only [mem_iUnion, mem_inter_iff, mem_closedBall]
    exact ⟨fun ⟨_, hy, _⟩ ↦ hy, fun hy ↦ let ⟨k, hk⟩ := exists_nat_ge (dist y x); ⟨k, hy, hk⟩⟩
  have hmono : Monotone fun k : ℕ ↦ s ∩ closedBall x (k : ℝ) :=
    fun _ _ hab ↦ inter_subset_inter_right s (closedBall_subset_closedBall (Nat.cast_le.mpr hab))
  have heq : ∀ k : ℕ, μ (s ∩ closedBall x k) = ν (s ∩ closedBall x k) := fun k ↦ by
    simpa only [Measure.restrict_apply hs] using congrArg (fun m : Measure X ↦ m s) (hrestr k)
  exact tendsto_nhds_unique
    (by simpa only [hcov, Function.comp_def] using tendsto_measure_iUnion_atTop (μ := μ) hmono)
    (by simpa only [heq, hcov, Function.comp_def] using tendsto_measure_iUnion_atTop (μ := ν) hmono)

/-- `MeasureTheory.localKR` separates boundedly finite Borel measures on a metric space. -/
theorem localKR_eq_zero_iff [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (x : X)
    {μ ν : Measure X} (hμ : IsBoundedlyFinite μ) (hν : IsBoundedlyFinite ν) :
    localKR x μ ν = 0 ↔ μ = ν :=
  ⟨fun h0 ↦ (localKRLip_eq_zero_iff x one_pos hμ hν).mp
    (le_antisymm ((localKRLip_one_le_localKR x hμ hν).trans_eq h0) (localKRLip_nonneg ..)),
   fun h ↦ h ▸ localKR_self x μ⟩

private lemma exists_finset_cover_of_cauchy_localKR [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {x : X} {μs : ℕ → Measure X}
    (hμs : ∀ i, IsBoundedlyFinite (μs i))
    (hcauchy_bd : ∀ (L' : ℝ≥0) (r ε : ℝ), 0 < ε →
      ∃ N, ∀ i ≥ N, ∀ j ≥ N, localKRBounded x L' r (μs i) (μs j) < ε)
    {r δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ F : Finset X, ∀ i : ℕ,
      μs i (closedBall x r \ ⋃ y ∈ F, closedBall y δ) ≤ ENNReal.ofReal τ := by
  classical
  have : Nonempty X := ⟨x⟩; obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq X
  let Lδ : ℝ≥0 := max 1 (2 / δ).toNNReal
  obtain ⟨N, hN⟩ := hcauchy_bd Lδ (r + 1) (τ / 2) (half_pos hτ)
  let ρ : Measure X := Measure.sum fun k : Fin (N + 1) ↦ (μs k.1).restrict (closedBall x (r + 1))
  have : IsFiniteMeasure ρ := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun k _ ↦ by
      rw [Measure.restrict_apply_univ]; exact (hμs k.1).measure_closedBall_lt_top x _⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp <|
    (tendsto_measure_compl_biUnion_lt_ball ρ hu (half_pos hδ)).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hτ)))
  let F : Finset X := (Finset.range (M₀ + 1)).image u; let U : Set X := ⋃ y ∈ F, ball y (δ / 2)
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion F fun _ _ ↦ isOpen_ball.measurableSet
  have hU_ne : U.Nonempty := ⟨u 0, mem_iUnion₂.mpr ⟨u 0,
    Finset.mem_image_of_mem u (Finset.mem_range.mpr (Nat.succ_pos M₀)),
    mem_ball_self (half_pos hδ)⟩⟩
  have hk_small : ∀ k ≤ N, μs k (closedBall x (r + 1) \ U) ≤ ENNReal.ofReal (τ / 2) := fun k hk ↦ by
    rw [Set.sdiff_eq, inter_comm, ← Measure.restrict_apply hUm.compl]
    exact ((le_tsum (fun j : Fin (N + 1) ↦ ((μs j.1).restrict (closedBall x (r + 1))) Uᶜ)
      ⟨k, Nat.lt_succ_of_le hk⟩).trans_eq (Measure.sum_apply _ hUm.compl).symm).trans
      ((show (⋃ k < M₀ + 1, ball (u k) (δ / 2)) = U by ext z; simp [U, F]) ▸
        (hM₀ (M₀ + 1) (Nat.le_succ M₀)).le)
  refine ⟨F, fun i ↦ ?_⟩; by_cases hi : i ≤ N
  · exact (measure_mono (sdiff_subset_sdiff (closedBall_subset_closedBall (by linarith))
      (iUnion₂_mono fun _ _ ↦ ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith))))).trans
      ((hk_small i hi).trans (ENNReal.ofReal_le_ofReal (by linarith)))
  · let g : X → ℝ := fun z ↦ min (unitRadialCutoff x r (r + 1) z) (min 1 ((2 / δ) * infDist z U))
    have hg0 : ∀ z, 0 ≤ g z := fun _ ↦ le_min (unitRadialCutoff_nonneg ..)
      (le_min zero_le_one (mul_nonneg (by positivity) infDist_nonneg))
    have hg1 : ∀ z, g z ≤ 1 := fun _ ↦ (min_le_left _ _).trans (unitRadialCutoff_le_one ..)
    have hg_test : localKRTest x Lδ (r + 1) g := by
      refine ⟨fun z ↦ ⟨by linarith [hg0 z], hg1 z⟩, LipschitzWith.of_dist_le_mul fun y z ↦ ?_,
        closure_minimal (fun z hz ↦ by_contra fun hnb ↦ mem_support.mp hz <| le_antisymm
          ((min_le_left _ _).trans_eq <| (localKRTest_unitRadialCutoff x one_pos
            (by norm_num)).apply_eq_zero_of_notMem hnb) (hg0 z)) isClosed_closedBall⟩
      have h1 := (lipschitzWith_unitRadialCutoff x (lt_add_one r)).dist_le_mul y z
      rw [Real.dist_eq, show ((1 / ((r + 1) - r)).toNNReal : ℝ) = 1 by simp] at h1
      rw [Real.dist_eq]; refine (abs_min_sub_min_le_max ..).trans (max_le
        (h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left 1 (2 / δ).toNNReal)
          dist_nonneg)) ((abs_min_const_sub_le 1 ..).trans ?_))
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 / δ)]
      have hLδ : 2 / δ ≤ (Lδ : ℝ) := by
        have := le_max_right (1 : ℝ≥0) (2 / δ).toNNReal
        rwa [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)] at this
      exact (mul_le_mul_of_nonneg_left (abs_infDist_sub_le U y z) (by positivity)).trans
        (mul_le_mul_of_nonneg_right hLδ dist_nonneg)
    have hlow : (μs i).real (closedBall x r \ ⋃ y ∈ F, closedBall y δ) ≤ ∫ z, g z ∂(μs i) :=
      real_le_int (isClosed_closedBall.measurableSet.diff
        (Finset.measurableSet_biUnion F fun _ _ ↦ isClosed_closedBall.measurableSet))
        ((hμs i).cb_sdiff_ne x r _) (hg_test.integrable ((hμs i).cb_ne x _)) hg0 fun z hz ↦ by
          have hinf : δ / 2 ≤ infDist z U := (le_infDist hU_ne).mpr fun w hw ↦ by
            obtain ⟨y, hyF, hwy⟩ := mem_iUnion₂.mp hw
            linarith [dist_triangle z w y, mem_ball.mp hwy, not_le.mp fun hle ↦
              hz.2 (mem_iUnion₂.mpr ⟨y, hyF, mem_closedBall.mpr hle⟩)]
          simp [g, unitRadialCutoff_eq_one (lt_add_one r) hz.1, min_eq_left
            ((by field_simp : (1 : ℝ) = (2 / δ) * (δ / 2)).trans_le
              (mul_le_mul_of_nonneg_left hinf (by positivity)))]
    have hhigh : ∫ z, g z ∂(μs N) ≤ (μs N).real (closedBall x (r + 1) \ U) :=
      int_le_real (isClosed_closedBall.measurableSet.diff hUm) ((hμs N).cb_sdiff_ne x _ U)
        (hg_test.integrable ((hμs N).cb_ne x _)) (fun z _ ↦ hg1 z) fun z hz ↦ by
          by_cases hzU : z ∈ U
          · exact (min_le_right _ _).trans
              ((min_le_right _ _).trans_eq (by simp [infDist_zero_of_mem hzU]))
          · exact le_of_eq (hg_test.apply_eq_zero_of_notMem fun hm ↦ hz ⟨hm, hzU⟩)
    have hdiff := (abs_integral_sub_le_localKRBounded ((hμs i).cb_ne x _)
      ((hμs N).cb_ne x _) hg_test).trans_lt (hN i (le_of_not_ge hi) N le_rfl)
    have hN_real : (μs N).real (closedBall x (r + 1) \ U) ≤ τ / 2 :=
      ofReal_toReal_le_of_le (by positivity) (hk_small N le_rfl)
    rw [← ENNReal.ofReal_toReal ((hμs i).cb_sdiff_ne x r _)]
    exact ENNReal.ofReal_le_ofReal (by change (μs i).real _ ≤ τ; linarith [(abs_lt.mp hdiff).2])

/-- Completeness of `MeasureTheory.localKRLip` ($L > 0$) on boundedly finite Borel measures over a
complete separable metric space. -/
theorem exists_tendsto_localKRLip_of_cauchy [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (x : X) {L : ℝ≥0} (hL : 0 < L)
    {μs : ℕ → Measure X} (hμs : ∀ i, IsBoundedlyFinite (μs i))
    (hcauchy : ∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, localKRLip x L (μs i) (μs j) < ε) :
    ∃ μ : Measure X, IsBoundedlyFinite μ ∧
      Tendsto (fun i ↦ localKRLip x L (μs i) μ) atTop (𝓝 0) := by
  have hcauchy_bd : ∀ (L' : ℝ≥0) (r ε : ℝ), 0 < ε →
      ∃ N, ∀ i ≥ N, ∀ j ≥ N, localKRBounded x L' r (μs i) (μs j) < ε := fun L' r ε hε ↦ by
    obtain ⟨δ, hδ, hstep⟩ := exists_delta_localKRBounded_lt_of_localKRLip (x := x) hL L' r hε
    obtain ⟨N, hN⟩ := hcauchy δ hδ; exact ⟨N, fun i hi j hj ↦ hstep (hμs i) (hμs j) (hN i hi j hj)⟩
  have hltb : IsLocallyTightBounded x (range μs) := ⟨fun r _ ↦ by
    obtain ⟨N, hN⟩ := hcauchy_bd 1 (r + 1) 1 one_pos
    have hφ := localKRTest_unitRadialCutoff x one_pos (a := r) (b := r + 1) (by norm_num)
    let B0 : ℝ≥0 := (Finset.range (N + 1)).sup fun k ↦ ((μs k) (closedBall x (r + 1))).toNNReal
    refine ⟨B0 + 1, ?_⟩; rintro _ ⟨i, rfl⟩; by_cases hi : i ≤ N
    · exact (measure_mono (closedBall_subset_closedBall (by linarith))).trans
        (ENNReal.coe_toNNReal ((hμs i).cb_ne x _) ▸ ENNReal.coe_le_coe.mpr
          ((Finset.le_sup (f := fun k ↦ (μs k (closedBall x (r + 1))).toNNReal)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans
              (le_add_of_nonneg_right zero_le_one)))
    · have hdiff := (abs_integral_sub_le_localKRBounded ((hμs i).cb_ne x _)
        ((hμs N).cb_ne x _) hφ).trans_lt (hN i (le_of_not_ge hi) N le_rfl)
      have h1 := real_le_int isClosed_closedBall.measurableSet ((hμs i).cb_ne x r)
        (hφ.integrable ((hμs i).cb_ne x _)) (unitRadialCutoff_nonneg x r (r + 1))
        fun _ hy ↦ (unitRadialCutoff_eq_one (lt_add_one r) hy).ge
      have h2 := int_le_real isClosed_closedBall.measurableSet ((hμs N).cb_ne x _)
        (hφ.integrable ((hμs N).cb_ne x _)) (fun _ _ ↦ unitRadialCutoff_le_one ..)
        fun _ hy ↦ (hφ.apply_eq_zero_of_notMem hy).le
      have hNle : (μs N).real (closedBall x (r + 1)) ≤ (B0 : ℝ) := NNReal.coe_le_coe.mpr <|
        Finset.le_sup (f := fun k ↦ (μs k (closedBall x (r + 1))).toNNReal)
          (Finset.mem_range.mpr (Nat.lt_succ_self N))
      rw [← ENNReal.ofReal_toReal ((hμs i).cb_ne x r), ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by
        change (μs i).real _ ≤ (B0 : ℝ) + 1; linarith [(abs_lt.mp hdiff).2]),
    fun r _ ε hε ↦ by
      by_cases hεtop : ε = ∞; · exact ⟨∅, isCompact_empty, fun _ _ ↦ hεtop ▸ le_top⟩
      have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
      refine exists_isCompact_sdiff_le_of_finset_covers fun m ↦ ?_
      obtain ⟨F, hF⟩ := exists_finset_cover_of_cauchy_localKR hμs hcauchy_bd
        (by positivity : 0 < 1 / ((m : ℝ) + 1)) (by positivity : 0 < ε.toReal / (2 : ℝ) ^ (m + 2))
      refine ⟨F, ?_⟩; rintro _ ⟨i, rfl⟩; refine (hF i).trans ?_
      rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 2)),
        ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
      exact ENNReal.div_le_div_right ENNReal.ofReal_toReal_le _⟩
  obtain ⟨μ, φ, hμ, hφ_mono, hφ_weak⟩ := (isLocallyTightBounded_iff_seqPrecompact x
    (by rintro _ ⟨i, rfl⟩; exact hμs i)).mp hltb μs (fun i ↦ ⟨i, rfl⟩)
  refine ⟨μ, hμ, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := hcauchy (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ((tendsto_localKRLip_iff_tendstoLocalWeak (x := x) hL
    (fun k ↦ hμs (φ k)) hμ).mpr hφ_weak) (ε / 2) (half_pos hε)
  refine ⟨N₁, fun i hi ↦ dist_zero_lt_of_lt (localKRLip_nonneg ..) ?_⟩
  linarith [localKRLip_triangle x L (hμs i) (hμs (φ (max K N₁))) hμ,
    hN₁ i hi (φ (max K N₁)) ((le_max_right K N₁).trans (hφ_mono.id_le _)),
    lt_of_dist_zero_lt (localKRLip_nonneg ..) (hK (max K N₁) (le_max_left K N₁))]

/-- Completeness of `MeasureTheory.localKR` on boundedly finite Borel measures over a complete
separable metric space. -/
theorem exists_tendsto_localKR_of_cauchy [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (x : X) {μs : ℕ → Measure X}
    (hμs : ∀ i, IsBoundedlyFinite (μs i))
    (hcauchy : ∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, localKR x (μs i) (μs j) < ε) :
    ∃ μ : Measure X, IsBoundedlyFinite μ ∧ Tendsto (fun i ↦ localKR x (μs i) μ) atTop (𝓝 0) :=
  let ⟨μ, hμ, hlim⟩ := exists_tendsto_localKRLip_of_cauchy x one_pos hμs fun ε hε ↦
    let ⟨N, hN⟩ := hcauchy ε hε
    ⟨N, fun i hi j hj ↦ (localKRLip_one_le_localKR x (hμs i) (hμs j)).trans_lt (hN i hi j hj)⟩
  ⟨μ, hμ, (tendsto_localKR_iff_tendsto_localKRLip one_pos hμs hμ).mpr hlim⟩

private lemma exists_countable_dense_localKRBounded [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (x : X) :
    ∃ D : Set (Measure X), D.Countable ∧ (∀ ν ∈ D, IsBoundedlyFinite ν) ∧
      ∀ (μ : Measure X), IsBoundedlyFinite μ → ∀ (L : ℝ≥0) (R ε : ℝ), 0 < ε →
        ∃ ν ∈ D, localKRBounded x L R μ ν < ε := by
  have : Nonempty X := ⟨x⟩; obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq X
  let mkMeas : (Σ N : ℕ, Fin N → ℚ) → Measure X :=
    fun p ↦ ∑ k : Fin p.1, ENNReal.ofReal (max 0 (p.2 k : ℝ)) • Measure.dirac (u k.1)
  refine ⟨range mkMeas, countable_range mkMeas, fun _ ⟨⟨_, _⟩, h⟩ ↦ h ▸
    IsBoundedlyFinite.finset_sum fun k _ ↦
      (IsBoundedlyFinite.dirac (u k.1)).smul ENNReal.ofReal_ne_top, fun μ hμ L R ε hε ↦ ?_⟩
  let M : ℝ := μ.real (closedBall x R) + 1; let δ : ℝ := min 1 (ε / (4 * ((L : ℝ) + 1) * M))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_bd : (L : ℝ) * δ * μ.real (closedBall x R) ≤ ε / 4 :=
    (mul_le_mul (mul_le_mul (by linarith : (L : ℝ) ≤ L + 1) (min_le_right _ _) hδ.le
      (by positivity)) (by linarith : μ.real (closedBall x R) ≤ M) ENNReal.toReal_nonneg
      (by positivity)).trans_eq
      (by field_simp [show M ≠ 0 by positivity, show (L : ℝ) + 1 ≠ 0 by positivity])
  let B : ℕ → Set X := fun k ↦ ball (u k) δ; let A : ℕ → Set X := disjointed B
  have hA_meas : ∀ k, MeasurableSet (A k) :=
    MeasurableSet.disjointed fun _ ↦ isOpen_ball.measurableSet
  have := hμ.isFiniteMeasure_restrict (isBounded_closedBall (x := x) (r := R))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <|
    (tendsto_measure_compl_biUnion_lt_ball (μ.restrict (closedBall x R)) hu hδ).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 4)))
  let N : ℕ := N₀ + 1; let S : Set X := ⋃ k < N, A k
  have hSm : MeasurableSet S := MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ hA_meas _
  have htail : (μ (closedBall x R \ S)).toReal ≤ ε / 4 :=
    ofReal_toReal_le_of_le (by positivity) <| by
      have heq : S = ⋃ k < N, B k := by
        rw [show S = partialSups B N₀ by
          simpa only [S, A, Finset.mem_range] using biUnion_range_succ_disjointed B N₀]
        ext y; simp only [partialSups_apply, Finset.sup'_eq_sup, Finset.sup_eq_iSup, mem_iUnion,
          Finset.mem_Iic, iSup_eq_iUnion, exists_prop, N, Nat.lt_succ_iff]
      rw [heq, Set.sdiff_eq, inter_comm, ← Measure.restrict_apply
        (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ isOpen_ball.measurableSet).compl]
      exact (hN₀ N (Nat.le_succ _)).le
  let Ck : Fin N → Set X := fun k ↦ closedBall x R ∩ A k.1
  have hCkm : ∀ k : Fin N, MeasurableSet (Ck k) :=
    fun k ↦ isClosed_closedBall.measurableSet.inter (hA_meas k.1)
  have hdisj : Pairwise fun a b : Fin N ↦ Disjoint (Ck a) (Ck b) := fun _ _ hab ↦
    ((disjoint_disjointed B) (Fin.val_ne_of_ne hab)).mono inter_subset_right inter_subset_right
  have hCk_ne : ∀ k : Fin N, μ (Ck k) ≠ ∞ :=
    fun k ↦ (measure_mono inter_subset_left |>.trans_lt (hμ.measure_closedBall_lt_top x R)).ne
  choose q hq0 hq using fun k : Fin N ↦ show ∃ q : ℚ, 0 ≤ (q : ℝ) ∧
      |(q : ℝ) - μ.real (Ck k)| < ε / (4 * ((N : ℝ) + 1)) by
    let m := μ.real (Ck k); let τ := ε / (4 * ((N : ℝ) + 1))
    have hm : 0 ≤ m := ENNReal.toReal_nonneg; have hτ : 0 < τ := by positivity
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
      (max_lt (by linarith : (0 : ℝ) < m + τ / 2) (by linarith : m - τ / 2 < m + τ / 2))
    exact ⟨r, (le_max_left 0 (m - τ / 2)).trans hr1.le,
      abs_lt.mpr ⟨by linarith [le_max_right 0 (m - τ / 2)], by linarith⟩⟩
  refine ⟨mkMeas ⟨N, q⟩, ⟨⟨N, q⟩, rfl⟩,
    (localKRBounded_le (C := 3 * ε / 4) fun g hg ↦ ?_).trans_lt (by linarith)⟩
  have hint := hg.integrable (hμ.cb_ne x R)
  have hμ_eq : ∫ y, g y ∂μ = (∫ y in closedBall x R \ S, g y ∂μ) +
      ∑ k : Fin N, ∫ y in Ck k, g y ∂μ :=
    calc ∫ y, g y ∂μ = ∫ y in closedBall x R, g y ∂μ := by
          rw [← integral_indicator isClosed_closedBall.measurableSet]; congr 1; ext y
          by_cases hy : y ∈ closedBall x R <;> simp [hy, hg.apply_eq_zero_of_notMem]
      _ = ∫ y in (closedBall x R \ S) ∪ (closedBall x R ∩ S), g y ∂μ := by rw [sdiff_union_inter]
      _ = (∫ y in closedBall x R \ S, g y ∂μ) + ∫ y in closedBall x R ∩ S, g y ∂μ :=
          setIntegral_union disjoint_sdiff_inter (isClosed_closedBall.measurableSet.inter hSm)
            hint.integrableOn hint.integrableOn
      _ = (∫ y in closedBall x R \ S, g y ∂μ) + ∑ k : Fin N, ∫ y in Ck k, g y ∂μ := by
          rw [show closedBall x R ∩ S = ⋃ k ∈ (Finset.univ : Finset (Fin N)), Ck k by
              ext y; simp [S, Ck, Fin.exists_iff],
            integral_biUnion_finset Finset.univ (fun k _ ↦ hCkm k) (fun _ _ _ _ hab ↦ hdisj hab)
              (fun _ _ ↦ hint.integrableOn)]
  have hν_eq : ∫ y, g y ∂(mkMeas ⟨N, q⟩) = ∑ k : Fin N, (q k : ℝ) * g (u k.1) := by
    rw [show mkMeas ⟨N, q⟩ = ∑ k : Fin N, ENNReal.ofReal (q k : ℝ) • Measure.dirac (u k.1) from
      Finset.sum_congr rfl fun k _ ↦ by simp [max_eq_right (hq0 k)], integral_finsetSum_measure
        fun k _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hq0 k)]
  have he1 : |∫ y in closedBall x R \ S, g y ∂μ| ≤ ε / 4 := abs_integral_le_integral_abs.trans <|
    ((integral_mono hint.integrableOn.norm (integrableOn_const (hs := hμ.cb_sdiff_ne x R S))
      fun y ↦ hg.abs_le_one y).trans_eq (by simp [Measure.real_def])).trans htail
  have he2 : |∑ k : Fin N, ((∫ y in Ck k, g y ∂μ) - μ.real (Ck k) * g (u k.1))| ≤ ε / 4 := by
    have hcell : ∀ k : Fin N, |(∫ y in Ck k, g y ∂μ) - μ.real (Ck k) * g (u k.1)| ≤
        (L : ℝ) * δ * μ.real (Ck k) := fun k ↦ by
      rw [show μ.real (Ck k) * g (u k.1) = ∫ _ in Ck k, g (u k.1) ∂μ by simp [smul_eq_mul],
        ← integral_sub hint.integrableOn (integrableOn_const (hs := hCk_ne k))]
      exact (abs_integral_le_integral_abs.trans <| integral_mono_ae
        (hint.integrableOn.sub (integrableOn_const (hs := hCk_ne k))).norm
        (integrableOn_const (hs := hCk_ne k)) <| (ae_restrict_mem (hCkm k)).mono fun y hy ↦
          (hg.2.1.dist_le_mul y (u k.1)).trans <| mul_le_mul_of_nonneg_left
            (mem_ball.mp (disjointed_subset B k.1 hy.2)).le L.2).trans_eq
        (by simp [smul_eq_mul, mul_comm])
    have hsum_m : (∑ k : Fin N, μ.real (Ck k)) ≤ μ.real (closedBall x R) := by
      simp_rw [Measure.real_def]
      rw [← ENNReal.toReal_sum fun k _ ↦ hCk_ne k,
        ← measure_biUnion_finset (fun _ _ _ _ hab ↦ hdisj hab) (fun k _ ↦ hCkm k)]
      exact ENNReal.toReal_mono (hμ.cb_ne x R)
        (measure_mono (iUnion₂_subset fun _ _ ↦ inter_subset_left))
    exact ((Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun k _ ↦ hcell k).trans_eq
      (Finset.mul_sum ..).symm).trans <|
      (mul_le_mul_of_nonneg_left hsum_m (by positivity)).trans hδ_bd
  have he3 : |∑ k : Fin N, (μ.real (Ck k) * g (u k.1) - (q k : ℝ) * g (u k.1))| ≤ ε / 4 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun _ : Fin N ↦ ε / (4 * ((N : ℝ) + 1))) fun k _ ↦ ?_).trans ?_
    · rw [← sub_mul, abs_mul, abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left (hg.abs_le_one (u k.1)) (abs_nonneg _)).trans
        (by simpa using (hq k).le)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc',
        div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  let t1 := ∫ y in closedBall x R \ S, g y ∂μ
  let t2 := ∑ k : Fin N, ((∫ y in Ck k, g y ∂μ) - μ.real (Ck k) * g (u k.1))
  let t3 := ∑ k : Fin N, (μ.real (Ck k) * g (u k.1) - (q k : ℝ) * g (u k.1))
  rw [hμ_eq, hν_eq, show t1 + (∑ k : Fin N, ∫ y in Ck k, g y ∂μ) -
      ∑ k : Fin N, (q k : ℝ) * g (u k.1) = t1 + (t2 + t3) by
    dsimp only [t1, t2, t3]; simp [Finset.sum_sub_distrib]; ring]
  linarith [abs_add_le t1 (t2 + t3), abs_add_le t2 t3]

/-- Separability of `MeasureTheory.localKR` on boundedly finite Borel measures over a separable
metric space. -/
theorem exists_countable_dense_localKR [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (x : X) :
    ∃ D : Set (Measure X), D.Countable ∧ (∀ ν ∈ D, IsBoundedlyFinite ν) ∧
      ∀ (μ : Measure X), IsBoundedlyFinite μ → ∀ ε > 0, ∃ ν ∈ D, localKR x μ ν < ε :=
  let ⟨D, hDc, hDbf, hD⟩ := exists_countable_dense_localKRBounded x
  ⟨D, hDc, hDbf, fun μ hμ ε hε ↦ let η : ℝ := min (ε / 2) (1 / 4)
    let ⟨ν, hνD, hlt⟩ := hD μ hμ (1 / η).toNNReal (1 / η) η (lt_min (half_pos hε) (by norm_num))
    ⟨ν, hνD, (localKR_le_of_lt (lt_min (half_pos hε) (by norm_num))
      ((min_le_right _ _).trans_lt (by norm_num)) hlt).trans_lt
      (by linarith [min_le_left (ε / 2) (1 / 4 : ℝ)])⟩⟩

/-- Separability of `MeasureTheory.localKRLip` on boundedly finite Borel measures over a separable
metric space. -/
theorem exists_countable_dense_localKRLip [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (x : X) (L : ℝ≥0) :
    ∃ D : Set (Measure X), D.Countable ∧ (∀ ν ∈ D, IsBoundedlyFinite ν) ∧
      ∀ (μ : Measure X), IsBoundedlyFinite μ → ∀ ε > 0, ∃ ν ∈ D, localKRLip x L μ ν < ε :=
  let ⟨D, hDc, hDbf, hD⟩ := exists_countable_dense_localKRBounded x
  ⟨D, hDc, hDbf, fun μ hμ ε hε ↦ let η : ℝ := min (ε / 2) (1 / 4)
    let ⟨ν, hνD, hlt⟩ := hD μ hμ L (1 / η) η (lt_min (half_pos hε) (by norm_num))
    ⟨ν, hνD, (localKRLip_le_of_lt (lt_min (half_pos hε) (by norm_num))
      ((min_le_right _ _).trans_lt (by norm_num)) hlt).trans_lt
      (by linarith [min_le_left (ε / 2) (1 / 4 : ℝ)])⟩⟩
end LocalKRMetricSpace

/-! ### Concrete witnesses on $\mathbb{R}$ -/

section ConcreteWitnesses
private lemma localKRTest_realTent (L : ℝ≥0) {r R : ℝ} (hrR : r ≤ R) :
    localKRTest (0 : ℝ) L R (fun y ↦ min 1 ((L : ℝ) * max 0 (r - |y|))) := by
  refine ⟨fun y ↦ ⟨by linarith [le_min zero_le_one (mul_nonneg (NNReal.coe_nonneg L)
      (le_max_left 0 (r - |y|)))], min_le_left _ _⟩, LipschitzWith.of_dist_le_mul fun y z ↦ ?_,
    closure_minimal (fun y hy ↦ by_contra fun hnb ↦ mem_support.mp hy <| by
      have hlt : R < |y| := not_le.mp (by simpa [mem_closedBall, Real.dist_eq] using hnb)
      simp [max_eq_left (by linarith : r - |y| ≤ 0)]) isClosed_closedBall⟩
  rw [Real.dist_eq, Real.dist_eq]; refine (abs_min_const_sub_le 1 ..).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (NNReal.coe_nonneg L)]
  refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg L)
  rw [max_comm 0, max_comm 0]
  exact (abs_max_sub_max_le_abs ..).trans <| (by ring_nf : |(r - |y|) - (r - |z|)| =
    |(|z| - |y|)|).trans_le ((abs_abs_sub_abs_le_abs_sub z y).trans_eq (abs_sub_comm z y))

/-- Exact evaluation of `localKRBounded` between $\delta_0$ and $0$ on $\mathbb{R}$. -/
theorem localKRBounded_dirac_zero_zero_real (L : ℝ≥0) {r : ℝ} (hr : 0 ≤ r) :
    localKRBounded (0 : ℝ) L r (Measure.dirac 0) 0 = min 1 ((L : ℝ) * r) := by
  refine le_antisymm (localKRBounded_le fun g hg ↦ ?_) ?_
  · simp only [integral_dirac, integral_zero_measure, sub_zero]
    refine le_min (hg.abs_le_one 0) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    have hpos : 0 ≤ r + ε / ((L : ℝ) + 1) := add_nonneg hr (by positivity)
    have h0 := hg.apply_eq_zero_of_notMem (y := r + ε / ((L : ℝ) + 1)) <| by
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hpos, not_le]
      linarith [show 0 < ε / ((L : ℝ) + 1) by positivity]
    have hlip := hg.2.1.dist_le_mul 0 (r + ε / ((L : ℝ) + 1))
    rw [h0, Real.dist_eq, sub_zero, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hpos] at hlip
    have : (L : ℝ) * (ε / ((L : ℝ) + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) + 1)]; nlinarith
    linarith
  · have hbd := abs_integral_sub_le_localKRBounded ((IsBoundedlyFinite.dirac (0 : ℝ)).cb_ne 0 r)
      (IsBoundedlyFinite.zero.cb_ne 0 r) (localKRTest_realTent L le_rfl)
    rwa [integral_dirac, integral_zero_measure, sub_zero, abs_zero, sub_zero, max_eq_right hr,
      abs_of_nonneg (le_min zero_le_one (mul_nonneg (NNReal.coe_nonneg L) hr))] at hbd

/-- Exact evaluation of `MeasureTheory.localKR` between $\delta_0$ and $0$ on $\mathbb{R}$. -/
theorem localKR_dirac_zero_zero_real : localKR (0 : ℝ) (Measure.dirac 0) 0 = 1 / 2 := by
  refine le_antisymm (localKR_le_half ..) (le_csInf ⟨1 / 2, Or.inr rfl⟩ fun ε hε ↦ ?_)
  rcases hε with ⟨hε0, hεh, hlt⟩ | hhalf
  · rw [localKRBounded_dirac_zero_zero_real _ (by positivity)] at hlt
    have hmul : 1 ≤ ((1 / ε).toNNReal : ℝ) * (1 / ε) := by
      rw [Real.coe_toNNReal _ (by positivity)]
      have : 2 < 1 / ε := (lt_div_iff₀ hε0).mpr (by linarith); nlinarith
    rw [min_eq_left hmul] at hlt; linarith
  · rw [mem_singleton_iff.mp hhalf]

/-- Exact evaluation of `MeasureTheory.localKR` between $\delta_0$ and $\delta_t$ on $\mathbb{R}$
for $t \in [0, 1 / 4]$: $F_0(\delta_0, \delta_t) = \sqrt{t}$. -/
theorem localKR_dirac_zero_dirac_real {t : ℝ} (ht0 : 0 ≤ t) (ht4 : t ≤ 1 / 4) :
    localKR (0 : ℝ) (Measure.dirac 0) (Measure.dirac t) = Real.sqrt t := by
  have hsq_le : Real.sqrt t ≤ 1 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
  refine le_antisymm ?_ (le_csInf ⟨1 / 2, Or.inr rfl⟩ fun ε hε ↦ ?_)
  · by_cases ht : t = 1 / 4
    · subst ht; rw [show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
      exact localKR_le_half ..
    · have hsq_lt : Real.sqrt t < 1 / 2 := lt_of_le_of_ne hsq_le fun heq ↦ ht <| by
        have := congrArg (· ^ 2) heq; rw [Real.sq_sqrt ht0] at this; linarith
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      let ε : ℝ := min (Real.sqrt t + δ) ((Real.sqrt t + 1 / 2) / 2)
      have hε_gt : Real.sqrt t < ε := lt_min (by linarith) (by linarith)
      have hε0 : 0 < ε := lt_of_le_of_lt (Real.sqrt_nonneg t) hε_gt
      have hle : localKRBounded (0 : ℝ) (1 / ε).toNNReal (1 / ε) (Measure.dirac 0)
          (Measure.dirac t) ≤ t / ε := localKRBounded_le fun g hg ↦ by
        simp only [integral_dirac]; have hlip := hg.2.1.dist_le_mul 0 t
        rw [Real.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht0,
          Real.coe_toNNReal _ (by positivity)] at hlip
        linarith [show (1 / ε) * t = t / ε by ring]
      have hlt' : t / ε < ε := by
        rw [div_lt_iff₀ hε0]; have : Real.sqrt t ^ 2 < ε ^ 2 := by nlinarith [Real.sqrt_nonneg t]
        rw [Real.sq_sqrt ht0] at this; linarith
      exact (localKR_le_of_lt hε0 ((min_le_right _ _).trans_lt (by linarith))
        (hle.trans_lt hlt')).trans (min_le_left _ _)
  · rcases hε with ⟨hε0, hεh, hlt⟩ | hhalf
    · by_contra hlt_sq; push Not at hlt_sq
      have ht_le : t ≤ 1 / ε := by linarith [(lt_div_iff₀ hε0).mpr (by linarith : 2 * ε < 1)]
      have hge := abs_integral_sub_le_localKRBounded ((IsBoundedlyFinite.dirac (0 : ℝ)).cb_ne 0 _)
        ((IsBoundedlyFinite.dirac t).cb_ne 0 _) (localKRTest_realTent (1 / ε).toNNReal ht_le)
      have hval : ε < min 1 (t / ε) := lt_min (by linarith) <| by
        rw [lt_div_iff₀ hε0]; have : ε ^ 2 < Real.sqrt t ^ 2 := by nlinarith
        rw [Real.sq_sqrt ht0] at this; linarith
      have hg0 : min 1 (((1 / ε).toNNReal : ℝ) * max 0 (t - |(0 : ℝ)|)) = min 1 (t / ε) := by
        rw [abs_zero, sub_zero, max_eq_right ht0, Real.coe_toNNReal _ (by positivity),
          one_div, inv_mul_eq_div]
      rw [integral_dirac, integral_dirac, show min 1 (((1 / ε).toNNReal : ℝ) * max 0 (t - |t|)) = 0
        by simp [abs_of_nonneg ht0], hg0, sub_zero, abs_of_pos (lt_trans hε0 hval)] at hge
      linarith
    · rw [mem_singleton_iff.mp hhalf]; exact hsq_le
end ConcreteWitnesses

end MeasureTheory
