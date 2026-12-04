module

public import PaperLib.Probability.HypoellipticDiffusion.MatrixFlow

/-!
# Quantitative Norris Lemma for Bounded Multi-Brownian Itô Processes

This module establishes the quantitative single-step Norris bounds (`norris_step_diff`,
`norris_step_drift`, and `norris_step_combined`) for bounded multi-Brownian Itô processes
using quadratic bump functions and the continuous exponential martingale inequality.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Bump Polynomial and Integral Helpers -/

section BumpAndIntegralHelpers

variable {κ : Type*} [Fintype κ]

/-- Smooth quadratic bump polynomial $\phi_{a,b}(x) = (x - a)(b - x)$ vanishing at `a` and `b`. -/
def bumpPoly (a b : ℝ≥0) (x : ℝ) : ℝ := ((x - (a : ℝ)) * ((b : ℝ) - x))

/-- Derivative $\phi'_{a,b}(x) = a + b - 2x$ of `bumpPoly a b`. -/
def bumpPolyDeriv (a b : ℝ≥0) (x : ℝ) : ℝ := (a : ℝ) + (b : ℝ) - 2 * x

/-- Left endpoint of the middle half of `[a, b]`. -/
def midLeft (a b : ℝ≥0) : ℝ≥0 := a + (b - a) / 4

/-- Right endpoint of the middle half of `[a, b]`. -/
def midRight (a b : ℝ≥0) : ℝ≥0 := b - (b - a) / 4

@[simp] lemma bumpPoly_left (a b : ℝ≥0) : bumpPoly a b (a : ℝ) = 0 := by
  simp [bumpPoly]

@[simp] lemma bumpPoly_right (a b : ℝ≥0) : bumpPoly a b (b : ℝ) = 0 := by
  simp [bumpPoly]

lemma hasDerivAt_bumpPoly (a b : ℝ≥0) (x : ℝ) :
    HasDerivAt (bumpPoly a b) (bumpPolyDeriv a b x) x := by
  have h1 : HasDerivAt (fun r : ℝ ↦ r - (a : ℝ)) 1 x := (hasDerivAt_id x).sub_const _
  have h2 : HasDerivAt (fun r : ℝ ↦ (b : ℝ) - r) (0 - 1) x :=
    (hasDerivAt_const x (b : ℝ)).sub (hasDerivAt_id x)
  exact (h1.mul h2).congr_deriv (by dsimp only [bumpPolyDeriv]; ring)

lemma hasDerivAt_bumpPoly_sq (a b : ℝ≥0) (x : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (bumpPoly a b r) ^ 2)
      (2 * bumpPoly a b x * bumpPolyDeriv a b x) x := by
  have h := (hasDerivAt_bumpPoly a b x).pow 2
  refine h.congr_deriv ?_
  ring

lemma bumpPoly_nonneg {a b : ℝ≥0} {x : ℝ} (ha : (a : ℝ) ≤ x) (hb : x ≤ (b : ℝ)) :
    0 ≤ bumpPoly a b x :=
  mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)

lemma bumpPoly_le_sq {a b : ℝ≥0} {x : ℝ} (ha : (a : ℝ) ≤ x) (hb : x ≤ (b : ℝ)) :
    bumpPoly a b x ≤ ((b : ℝ) - (a : ℝ)) ^ 2 := by
  have h1 : x - (a : ℝ) ≤ (b : ℝ) - (a : ℝ) := by linarith
  have h2 : (b : ℝ) - x ≤ (b : ℝ) - (a : ℝ) := by linarith
  rw [bumpPoly, sq]
  exact mul_le_mul h1 h2 (sub_nonneg.mpr hb) (by linarith)

lemma abs_bumpPoly_le_sq_right {a b : ℝ≥0} (hab : a ≤ b) {x : ℝ} (hx0 : 0 ≤ x)
    (hxb : x ≤ (b : ℝ)) : |bumpPoly a b x| ≤ (b : ℝ) ^ 2 := by
  have hab' : (a : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hab
  have h1 : |x - (a : ℝ)| ≤ (b : ℝ) := abs_le.mpr ⟨by linarith, by linarith [a.coe_nonneg]⟩
  have h2 : |(b : ℝ) - x| ≤ (b : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [bumpPoly, abs_mul, sq]
  exact mul_le_mul h1 h2 (abs_nonneg _) b.coe_nonneg

lemma abs_bumpPolyDeriv_le {a b : ℝ≥0} {x : ℝ} (ha : (a : ℝ) ≤ x) (hb : x ≤ (b : ℝ)) :
    |bumpPolyDeriv a b x| ≤ (b : ℝ) - (a : ℝ) := by
  rw [bumpPolyDeriv, abs_le]
  constructor <;> linarith

lemma midLeft_coe {a b : ℝ≥0} (hab : a ≤ b) :
    ((midLeft a b : ℝ≥0) : ℝ) = (a : ℝ) + ((b : ℝ) - (a : ℝ)) / 4 := by
  simp [midLeft, NNReal.coe_sub hab]

lemma midRight_coe {a b : ℝ≥0} (hab : a ≤ b) :
    ((midRight a b : ℝ≥0) : ℝ) = (b : ℝ) - ((b : ℝ) - (a : ℝ)) / 4 := by
  have hq : (b - a) / 4 ≤ b := by
    refine (div_le_self zero_le (by norm_num : (1 : ℝ≥0) ≤ 4)).trans tsub_le_self
  simp [midRight, NNReal.coe_sub hq, NNReal.coe_sub hab]

lemma midLeft_le_midRight {a b : ℝ≥0} (hab : a ≤ b) : midLeft a b ≤ midRight a b := by
  rw [← NNReal.coe_le_coe, midLeft_coe hab, midRight_coe hab]
  have : (a : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hab
  linarith

lemma left_le_midLeft (a b : ℝ≥0) : a ≤ midLeft a b := le_self_add

lemma midRight_le_right (a b : ℝ≥0) : midRight a b ≤ b := tsub_le_self

lemma midRight_sub_midLeft {a b : ℝ≥0} (hab : a ≤ b) :
    ((midRight a b : ℝ≥0) : ℝ) - ((midLeft a b : ℝ≥0) : ℝ) = ((b : ℝ) - (a : ℝ)) / 2 := by
  rw [midRight_coe hab, midLeft_coe hab]; ring

lemma bumpPoly_ge_on_mid {a b : ℝ≥0} (hab : a ≤ b) {x : ℝ}
    (hl : ((midLeft a b : ℝ≥0) : ℝ) ≤ x) (hr : x ≤ ((midRight a b : ℝ≥0) : ℝ)) :
    (3 / 16 : ℝ) * ((b : ℝ) - (a : ℝ)) ^ 2 ≤ bumpPoly a b x := by
  rw [midLeft_coe hab] at hl
  rw [midRight_coe hab] at hr
  have hident : bumpPoly a b x - (3 / 16 : ℝ) * ((b : ℝ) - (a : ℝ)) ^ 2 =
      (x - ((a : ℝ) + ((b : ℝ) - (a : ℝ)) / 4)) *
        (((b : ℝ) - ((b : ℝ) - (a : ℝ)) / 4) - x) := by
    dsimp only [bumpPoly]; ring
  have hnn : 0 ≤ (x - ((a : ℝ) + ((b : ℝ) - (a : ℝ)) / 4)) *
      (((b : ℝ) - ((b : ℝ) - (a : ℝ)) / 4) - x) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

lemma bumpPoly_sq_ge_on_mid {a b : ℝ≥0} (hab : a ≤ b) {x : ℝ}
    (hl : ((midLeft a b : ℝ≥0) : ℝ) ≤ x) (hr : x ≤ ((midRight a b : ℝ≥0) : ℝ)) :
    (9 / 256 : ℝ) * ((b : ℝ) - (a : ℝ)) ^ 4 ≤ (bumpPoly a b x) ^ 2 := by
  have h1 := bumpPoly_ge_on_mid hab hl hr
  have hnn : 0 ≤ (3 / 16 : ℝ) * ((b : ℝ) - (a : ℝ)) ^ 2 := by positivity
  have h2 := mul_le_mul h1 h1 hnn (hnn.trans h1)
  nlinarith

lemma isBoundedMultiItoProcess_bumpPoly (a b : ℝ≥0) :
    IsBoundedMultiItoProcess (κ := κ) (fun t _ ↦ bumpPoly a b (t : ℝ))
      (fun _ ↦ bumpPoly a b 0) (fun t _ ↦ bumpPolyDeriv a b (t : ℝ)) (fun _ _ _ ↦ 0) :=
  isBoundedMultiItoProcess_deterministic (bumpPoly a b) (bumpPolyDeriv a b)
    (hasDerivAt_bumpPoly a b) (by unfold bumpPolyDeriv; fun_prop)

lemma isBoundedMultiItoProcess_bumpPoly_sq (a b : ℝ≥0) :
    IsBoundedMultiItoProcess (κ := κ) (fun t _ ↦ (bumpPoly a b (t : ℝ)) ^ 2)
      (fun _ ↦ (bumpPoly a b 0) ^ 2)
      (fun t _ ↦ 2 * bumpPoly a b (t : ℝ) * bumpPolyDeriv a b (t : ℝ)) (fun _ _ _ ↦ 0) :=
  isBoundedMultiItoProcess_deterministic (fun r ↦ (bumpPoly a b r) ^ 2)
    (fun r ↦ 2 * bumpPoly a b r * bumpPolyDeriv a b r) (hasDerivAt_bumpPoly_sq a b)
    (by unfold bumpPoly bumpPolyDeriv; fun_prop)

/-- Any measurable function uniformly bounded on `[0, b]` is integrable on `Set.Ioc a b` against
`nnvolume`. -/
lemma integrableOn_Ioc_of_meas_bound {f : ℝ≥0 → ℝ} {a b : ℝ≥0} {M : ℝ}
    (hm : Measurable f) (hbdd : ∀ s ≤ b, |f s| ≤ M) :
    IntegrableOn f (Set.Ioc a b) nnvolume :=
  IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top) hm.aestronglyMeasurable M
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
      rw [Real.norm_eq_abs]; exact hbdd s hs.2)

omit [Fintype κ] in
/-- Pathwise time-measurability of a strongly predictable process on `MultiWienerSpace κ`. -/
lemma measurable_eval_of_isStronglyPredictable {H : ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hpred : IsStronglyPredictable (multiWienerFiltration κ) H) (ω : MultiWienerSpace κ) :
    Measurable (fun s ↦ H s ω) :=
  (hpred.mono (multiWienerFiltration κ).predictable_le_prod).measurable.comp
    (measurable_id.prodMk measurable_const)

omit [Fintype κ] in
/-- Any strongly predictable process uniformly bounded on `[0, b]` is pathwise integrable on
`Set.Ioc a b` against `nnvolume`. -/
lemma integrableOn_Ioc_of_pred_bound {H : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : ℝ≥0} {M : ℝ}
    (hpred : IsStronglyPredictable (multiWienerFiltration κ) H)
    (hbdd : ∀ s ≤ b, ∀ ω, |H s ω| ≤ M) (a : ℝ≥0) (ω : MultiWienerSpace κ) :
    IntegrableOn (fun s ↦ H s ω) (Set.Ioc a b) nnvolume :=
  integrableOn_Ioc_of_meas_bound (measurable_eval_of_isStronglyPredictable hpred ω)
    fun s hs ↦ hbdd s hs ω

/-- Increment form of a bounded multi-Brownian Itô process on `(a, b]`. -/
lemma IsBoundedMultiItoProcess.sub_ae_eq
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {drift : ℝ≥0 → MultiWienerSpace κ → ℝ} {diff : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsBoundedMultiItoProcess X X₀ drift diff) {a b : ℝ≥0} (hab : a ≤ b) :
    ∀ᵐ ω ∂(multiWienerMeasure κ),
      X b ω - X a ω =
        (∫ s in Set.Ioc a b, drift s ω ∂nnvolume) +
          (multiItoIntegral diff b ω - multiItoIntegral diff a ω) := by
  obtain ⟨M, hM⟩ := hX.local_bound_drift b
  filter_upwards [hX.ae_eq b, hX.ae_eq a] with ω hb ha
  have hi_b := integrableOn_Ioc_of_pred_bound hX.isStronglyPredictable_drift hM 0 ω
  have hi_a := hi_b.mono_set (Set.Ioc_subset_Ioc_right hab)
  have hi_ab := hi_b.mono_set (Set.Ioc_subset_Ioc_left (zero_le (a := a)))
  have hsplit : ∫ s in Set.Ioc 0 b, drift s ω ∂nnvolume =
      (∫ s in Set.Ioc 0 a, drift s ω ∂nnvolume) +
        (∫ s in Set.Ioc a b, drift s ω ∂nnvolume) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le hab,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi_a hi_ab]
  rw [hb, ha, hsplit]; ring

/-- Quadratic variation increment on `(a, b]` for bounded predictable integrands. -/
lemma multiQuadVar_sub_eq {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ} {b : ℝ≥0} {K : ℝ}
    (hpred : ∀ k, IsStronglyPredictable (multiWienerFiltration κ) (H k))
    (hbdd : ∀ k s, s ≤ b → ∀ ω, |H k s ω| ≤ K) {a : ℝ≥0} (hab : a ≤ b)
    (ω : MultiWienerSpace κ) :
    multiQuadVar H b ω - multiQuadVar H a ω =
      ∑ k : κ, ∫ s in Set.Ioc a b, (H k s ω) ^ 2 ∂nnvolume := by
  simp only [multiQuadVar_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hi_b : IntegrableOn (fun s ↦ (H k s ω) ^ 2) (Set.Ioc 0 b) nnvolume :=
    integrableOn_Ioc_of_meas_bound
      ((measurable_eval_of_isStronglyPredictable (hpred k) ω).pow_const 2) (M := K ^ 2)
      fun s hs ↦ by rw [abs_sq]; exact sq_le_sq.mpr ((hbdd k s hs ω).trans (le_abs_self K))
  have hi_a := hi_b.mono_set (Set.Ioc_subset_Ioc_right hab)
  have hi_ab := hi_b.mono_set (Set.Ioc_subset_Ioc_left (zero_le (a := a)))
  simp only [itoQuadVar_apply]
  rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le hab,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi_a hi_ab,
    add_sub_cancel_left]

/-- Elementary Cauchy–Schwarz inequality for integrals on `Set.Ioc a b` wrt `nnvolume`. -/
lemma abs_setIntegral_mul_le_sqrt {f g : ℝ≥0 → ℝ} {a b : ℝ≥0}
    (hf2 : IntegrableOn (fun s ↦ (f s) ^ 2) (Set.Ioc a b) nnvolume)
    (hg2 : IntegrableOn (fun s ↦ (g s) ^ 2) (Set.Ioc a b) nnvolume)
    (hfg : IntegrableOn (fun s ↦ f s * g s) (Set.Ioc a b) nnvolume) :
    |∫ s in Set.Ioc a b, f s * g s ∂nnvolume| ≤
      Real.sqrt (∫ s in Set.Ioc a b, (f s) ^ 2 ∂nnvolume) *
        Real.sqrt (∫ s in Set.Ioc a b, (g s) ^ 2 ∂nnvolume) := by
  set A := ∫ s in Set.Ioc a b, (f s) ^ 2 ∂nnvolume
  set B := ∫ s in Set.Ioc a b, f s * g s ∂nnvolume
  set C := ∫ s in Set.Ioc a b, (g s) ^ 2 ∂nnvolume
  have hA : 0 ≤ A := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  have hC : 0 ≤ C := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  have hquad (t : ℝ) : 0 ≤ A * t ^ 2 + 2 * B * t + C := by
    have hnn : 0 ≤ ∫ s in Set.Ioc a b, (t * f s + g s) ^ 2 ∂nnvolume :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
    have h1 : IntegrableOn (fun s ↦ t ^ 2 * (f s) ^ 2) (Set.Ioc a b) nnvolume :=
      hf2.const_mul (t ^ 2)
    have h2 : IntegrableOn (fun s ↦ (2 * t) * (f s * g s)) (Set.Ioc a b) nnvolume :=
      hfg.const_mul (2 * t)
    have hexp : (fun s ↦ (t * f s + g s) ^ 2) =
        fun s ↦ (t ^ 2 * (f s) ^ 2 + (2 * t) * (f s * g s)) + (g s) ^ 2 :=
      funext fun s ↦ by ring
    have h12 : IntegrableOn (fun s ↦ t ^ 2 * (f s) ^ 2 + (2 * t) * (f s * g s))
        (Set.Ioc a b) nnvolume := h1.add h2
    rw [hexp, integral_add (f := fun s ↦ t ^ 2 * (f s) ^ 2 + (2 * t) * (f s * g s))
        (g := fun s ↦ (g s) ^ 2) h12 hg2,
      integral_add (f := fun s ↦ t ^ 2 * (f s) ^ 2) (g := fun s ↦ (2 * t) * (f s * g s)) h1 h2,
      integral_const_mul, integral_const_mul] at hnn
    linarith
  have hsq : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · by_contra hgt
      push Not at hgt
      have hBne : B ≠ 0 := by
        intro h0; simp [h0, hA0] at hgt
      have h1 := hquad (-(C + 1) / (2 * B))
      rw [hA0, zero_mul, zero_add] at h1
      have hmul : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := by field_simp
      rw [hmul] at h1
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have h1 := hquad (-B / A)
      have hsimp : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = C - B ^ 2 / A := by
        field_simp; ring
      rw [hsimp] at h1
      have hdiv : B ^ 2 / A ≤ C := by linarith
      rw [mul_comm]
      exact (div_le_iff₀ hApos).mp hdiv
  rw [← Real.sqrt_mul hA]
  exact Real.abs_le_sqrt hsq

/-- Interval Bernstein bound for a locally bounded predictable process `H` (truncated at `b`). -/
lemma measure_abs_multiItoIntegral_sub_ge_le_local
    (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) {b : ℝ≥0} {K : ℝ} (hK : 0 ≤ K)
    (hbdd : ∀ k s, s ≤ b → ∀ ω, |H k s ω| ≤ K)
    (hbi : ∀ k, BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {a : ℝ≥0} (hab : a ≤ b) {lam R : ℝ} (hlam : 0 < lam) (hR : 0 < R) :
    multiWienerMeasure κ {ω | lam ≤ |multiItoIntegral H b ω - multiItoIntegral H a ω| ∧
        (∑ k : κ, ∫ s in Set.Ioc a b, (H k s ω) ^ 2 ∂nnvolume) ≤ R} ≤
      ENNReal.ofReal (2 * Real.exp (-(lam ^ 2 / (2 * R)))) := by
  let P := multiWienerMeasure κ
  let H' (k : κ) (s : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ := if s ≤ b then H k s ω else 0
  have hpred' (k : κ) : IsStronglyPredictable (multiWienerFiltration κ) (H' k) :=
    ((hbi k).ite_le_const b).isStronglyPredictable
  have hbdd' (k : κ) (s : ℝ≥0) (ω : MultiWienerSpace κ) : |H' k s ω| ≤ K := by
    dsimp only [H']; split_ifs with hs
    · exact hbdd k s hs ω
    · simpa using hK
  have hbi' (k : κ) := brownianIntegrable_of_bound (P := P) (hpred' k) (hbdd' k)
  have hind_eq : (fun k s ω ↦ if a < s ∧ s ≤ b then H' k s ω else 0) =
      fun k s ω ↦ if a < s ∧ s ≤ b then H k s ω else 0 := by
    ext k s ω; dsimp only [H']
    by_cases h : a < s ∧ s ≤ b
    · simp [h]
    · simp [h]
  have haeM : (fun ω ↦ multiItoIntegral H b ω - multiItoIntegral H a ω) =ᵐ[P]
      fun ω ↦ multiItoIntegral H' b ω - multiItoIntegral H' a ω := by
    filter_upwards [multiItoIntegral_indicator_Ioc_ae_eq H hbi hab,
      multiItoIntegral_indicator_Ioc_ae_eq H' hbi' hab] with ω h1 h2
    rw [hind_eq] at h2
    exact h1.symm.trans h2
  have hQ_eq (ω : MultiWienerSpace κ) :
      multiQuadVar H' b ω - multiQuadVar H' a ω =
        ∑ k : κ, ∫ s in Set.Ioc a b, (H k s ω) ^ 2 ∂nnvolume := by
    rw [multiQuadVar_sub_eq hpred' (fun k s _ ω' ↦ hbdd' k s ω') hab ω]
    refine Finset.sum_congr rfl fun k _ ↦ setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp [H', hs.2]
  have hmeas_eq : P {ω | lam ≤ |multiItoIntegral H b ω - multiItoIntegral H a ω| ∧
      (∑ k : κ, ∫ s in Set.Ioc a b, (H k s ω) ^ 2 ∂nnvolume) ≤ R} =
      P {ω | lam ≤ |multiItoIntegral H' b ω - multiItoIntegral H' a ω| ∧
        multiQuadVar H' b ω - multiQuadVar H' a ω ≤ R} := by
    refine measure_congr ?_
    filter_upwards [haeM] with ω hω
    simp only [hQ_eq ω, show multiItoIntegral H b ω - multiItoIntegral H a ω =
      multiItoIntegral H' b ω - multiItoIntegral H' a ω from hω]
  rw [hmeas_eq]
  exact measure_abs_multiItoIntegral_sub_ge_le H' hK hpred' hbdd' hab hlam hR

end BumpAndIntegralHelpers

/-! ### Section 2: Single-Step Norris Lemma -/

section SingleStepNorris

variable {κ : Type*} [Fintype κ]

/-- Single-step Norris diffusion bound: if $\int_a^b Y^2 \le \delta$ then the bump-weighted
diffusion energy $\int_a^b \phi \sum_k B_k^2$ exceeds $\eta$ with exponentially small probability.
-/
lemma norris_step_diff
    {Y A : ℝ≥0 → MultiWienerSpace κ → ℝ} {Y_init : MultiWienerSpace κ → ℝ}
    {B : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hY : IsBoundedMultiItoProcess Y Y_init A B)
    {a b : ℝ≥0} (hab : a < b) {M : ℝ} (hM1 : 1 ≤ M)
    (hYb : ∀ s ≤ b, ∀ ω, |Y s ω| ≤ M)
    (hAb : ∀ s ≤ b, ∀ ω, |A s ω| ≤ M)
    (hBb : ∀ k s, s ≤ b → ∀ ω, |B k s ω| ≤ M)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hcond : ((b : ℝ) - a) * δ +
      2 * ((b : ℝ) - a) ^ 2 * M * Real.sqrt (((b : ℝ) - a) * δ) ≤ η / 2) :
    let L : ℝ := (b : ℝ) - a
    let Kκ : ℝ := (Fintype.card κ : ℝ) + 1
    multiWienerMeasure κ {ω |
      (∫ s in Set.Ioc a b, (Y s ω) ^ 2 ∂nnvolume) ≤ δ ∧
      η ≤ ∫ s in Set.Ioc a b, bumpPoly a b (s : ℝ) * (∑ k : κ, (B k s ω) ^ 2) ∂nnvolume} ≤
      ENNReal.ofReal (2 * Real.exp (-(η ^ 2 / (32 * Kκ * L ^ 4 * M ^ 2 * δ)))) := by
  intro L Kκ
  have hL : 0 < L := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hKκ : 1 ≤ Kκ := by dsimp only [Kκ]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card κ)]
  have hZ := (isBoundedMultiItoProcess_bumpPoly (κ := κ) a b).mul hY.sq
  let H (k : κ) (s : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
    bumpPoly a b (s : ℝ) * (2 * Y s ω * B k s ω) + (Y s ω) ^ 2 * 0
  have hH_pred (k : κ) : IsStronglyPredictable (multiWienerFiltration κ) (H k) :=
    hZ.isStronglyPredictable_diff k
  have hH_bi (k : κ) := hZ.brownianIntegrable_diff k
  have hH_bdd (k : κ) (s : ℝ≥0) (hs : s ≤ b) (ω : MultiWienerSpace κ) :
      |H k s ω| ≤ 2 * (b : ℝ) ^ 2 * M ^ 2 := by
    have hsimp : H k s ω = 2 * bumpPoly a b (s : ℝ) * Y s ω * B k s ω := by dsimp only [H]; ring
    rw [hsimp, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 := abs_bumpPoly_le_sq_right hab.le s.coe_nonneg (NNReal.coe_le_coe.mpr hs)
    have h2 := hYb s hs ω
    have h3 := hBb k s hs ω
    calc 2 * |bumpPoly a b (s : ℝ)| * |Y s ω| * |B k s ω|
        ≤ 2 * (b : ℝ) ^ 2 * M * M := by
          gcongr
      _ = 2 * (b : ℝ) ^ 2 * M ^ 2 := by ring
  have hsub_ae := hZ.sub_ae_eq hab.le
  let E := {ω | (∫ s in Set.Ioc a b, (Y s ω) ^ 2 ∂nnvolume) ≤ δ ∧
      η ≤ ∫ s in Set.Ioc a b, bumpPoly a b (s : ℝ) * (∑ k : κ, (B k s ω) ^ 2) ∂nnvolume}
  let R : ℝ := 4 * Kκ * L ^ 4 * M ^ 2 * δ
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  let Bad := {ω | η / 2 ≤ |multiItoIntegral H b ω - multiItoIntegral H a ω| ∧
      (∑ k : κ, ∫ s in Set.Ioc a b, (H k s ω) ^ 2 ∂nnvolume) ≤ R}
  have hsub : ∀ᵐ ω ∂(multiWienerMeasure κ), ω ∈ E → ω ∈ Bad := by
    filter_upwards [hsub_ae] with ω hω ⟨hYδ, hBη⟩
    have hzero_lhs : bumpPoly a b (b : ℝ) * (Y b ω) ^ 2 -
        bumpPoly a b (a : ℝ) * (Y a ω) ^ 2 = 0 := by simp
    rw [hzero_lhs] at hω
    have hmY := measurable_eval_of_isStronglyPredictable hY.isStronglyPredictable_X ω
    have hmA := measurable_eval_of_isStronglyPredictable hY.isStronglyPredictable_drift ω
    have hmB (k : κ) := measurable_eval_of_isStronglyPredictable (hY.isStronglyPredictable_diff k) ω
    have hm_phi : Measurable (fun s : ℝ≥0 ↦ bumpPoly a b (s : ℝ)) := by
      unfold bumpPoly; fun_prop
    have hm_phi' : Measurable (fun s : ℝ≥0 ↦ bumpPolyDeriv a b (s : ℝ)) := by
      unfold bumpPolyDeriv; fun_prop
    have hiY2 : IntegrableOn (fun s ↦ (Y s ω) ^ 2) (Set.Ioc a b) nnvolume :=
      integrableOn_Ioc_of_meas_bound (hmY.pow_const 2) (M := M ^ 2) fun s hs ↦ by
        rw [abs_sq]; exact sq_le_sq.mpr ((hYb s hs ω).trans (le_abs_self M))
    have hi_phiY2 : IntegrableOn (fun s ↦ (Y s ω) ^ 2 * bumpPolyDeriv a b (s : ℝ))
        (Set.Ioc a b) nnvolume :=
      integrableOn_Ioc_of_meas_bound ((hmY.pow_const 2).mul hm_phi') (M := M ^ 2 * (3 * (b : ℝ)))
        fun s hs ↦ by
          rw [abs_mul, abs_sq]
          have hpd : |bumpPolyDeriv a b (s : ℝ)| ≤ 3 * (b : ℝ) := by
            rw [bumpPolyDeriv, abs_le]
            have ha : (a : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hab.le
            have hs' : (s : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hs
            constructor <;> linarith [a.coe_nonneg, s.coe_nonneg, b.coe_nonneg]
          exact mul_le_mul (sq_le_sq.mpr ((hYb s hs ω).trans (le_abs_self M))) hpd
            (abs_nonneg _) (sq_nonneg M)
    have hi_phiYA : IntegrableOn (fun s : ℝ≥0 ↦ bumpPoly a b (s : ℝ) * (2 * Y s ω * A s ω))
        (Set.Ioc a b) nnvolume :=
      integrableOn_Ioc_of_meas_bound (f := fun s : ℝ≥0 ↦ bumpPoly a b (s : ℝ) * (2 * Y s ω * A s ω))
        (hm_phi.mul ((hmY.const_mul 2).mul hmA))
        (M := 2 * (b : ℝ) ^ 2 * M ^ 2) fun s hs ↦ by
          have hrew : bumpPoly a b (s : ℝ) * (2 * Y s ω * A s ω) =
              2 * bumpPoly a b (s : ℝ) * Y s ω * A s ω := by ring
          rw [hrew, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have h1 := abs_bumpPoly_le_sq_right hab.le s.coe_nonneg (NNReal.coe_le_coe.mpr hs)
          have h2 := hYb s hs ω
          have h3 := hAb s hs ω
          calc 2 * |bumpPoly a b (s : ℝ)| * |Y s ω| * |A s ω|
              ≤ 2 * (b : ℝ) ^ 2 * M * M := by gcongr
            _ = 2 * (b : ℝ) ^ 2 * M ^ 2 := by ring
    have hi_phiB2 : IntegrableOn
        (fun s : ℝ≥0 ↦ bumpPoly a b (s : ℝ) * ∑ k : κ, (B k s ω) ^ 2) (Set.Ioc a b) nnvolume :=
      integrableOn_Ioc_of_meas_bound
        (f := fun s : ℝ≥0 ↦ bumpPoly a b (s : ℝ) * ∑ k : κ, (B k s ω) ^ 2)
        (hm_phi.mul (Finset.measurable_sum Finset.univ fun k _ ↦ (hmB k).pow_const 2))
        (M := (b : ℝ) ^ 2 * (Fintype.card κ : ℝ) * M ^ 2) fun s hs ↦ by
          rw [abs_mul]
          have hsum : |∑ k : κ, (B k s ω) ^ 2| ≤ (Fintype.card κ : ℝ) * M ^ 2 := by
            rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
            calc ∑ k : κ, (B k s ω) ^ 2
                ≤ ∑ _k : κ, M ^ 2 := Finset.sum_le_sum fun k _ ↦
                  sq_le_sq.mpr ((hBb k s hs ω).trans (le_abs_self M))
              _ = (Fintype.card κ : ℝ) * M ^ 2 := by simp
          calc |bumpPoly a b (s : ℝ)| * |∑ k : κ, (B k s ω) ^ 2|
              ≤ (b : ℝ) ^ 2 * ((Fintype.card κ : ℝ) * M ^ 2) :=
                mul_le_mul (abs_bumpPoly_le_sq_right hab.le s.coe_nonneg (NNReal.coe_le_coe.mpr hs))
                  hsum (abs_nonneg _) (sq_nonneg _)
            _ = (b : ℝ) ^ 2 * (Fintype.card κ : ℝ) * M ^ 2 := by ring
    have hdrift_split : ∫ s in Set.Ioc a b,
          (bumpPoly a b (s : ℝ) * (2 * Y s ω * A s ω + ∑ k : κ, (B k s ω) ^ 2) +
            (Y s ω) ^ 2 * bumpPolyDeriv a b (s : ℝ) +
            ∑ k : κ, (0 : ℝ) * (2 * Y s ω * B k s ω)) ∂nnvolume =
        (∫ s in Set.Ioc a b, bumpPoly a b (s : ℝ) * (∑ k : κ, (B k s ω) ^ 2) ∂nnvolume) +
        (∫ s in Set.Ioc a b, bumpPoly a b (s : ℝ) * (2 * Y s ω * A s ω) ∂nnvolume) +
        (∫ s in Set.Ioc a b, (Y s ω) ^ 2 * bumpPolyDeriv a b (s : ℝ) ∂nnvolume) := by
      have hfun : (fun s : ℝ≥0 ↦
          bumpPoly a b (s : ℝ) * (2 * Y s ω * A s ω + ∑ k : κ, (B k s ω) ^ 2) +
            (Y s ω) ^ 2 * bumpPolyDeriv a b (s : ℝ) +
            ∑ k : κ, (0 : ℝ) * (2 * Y s ω * B k s ω)) =
          fun s : ℝ≥0 ↦ (bumpPoly a b (s : ℝ) * ∑ k : κ, (B k s ω) ^ 2 +
            bumpPoly a b (s : ℝ) * (2 * Y s ω * A s ω)) +
            (Y s ω) ^ 2 * bumpPolyDeriv a b (s : ℝ) := funext fun s ↦ by
        simp only [zero_mul, Finset.sum_const_zero, add_zero]; ring
      have h12 : IntegrableOn (fun s : ℝ≥0 ↦ bumpPoly a b (s : ℝ) * ∑ k : κ, (B k s ω) ^ 2 +
          bumpPoly a b (s : ℝ) * (2 * Y s ω * A s ω)) (Set.Ioc a b) nnvolume :=
        hi_phiB2.add hi_phiYA
      rw [hfun,
        integral_add (f := fun s : ℝ≥0 ↦ bumpPoly a b (s : ℝ) * ∑ k : κ, (B k s ω) ^ 2 +
          bumpPoly a b (s : ℝ) * (2 * Y s ω * A s ω))
          (g := fun s : ℝ≥0 ↦ (Y s ω) ^ 2 * bumpPolyDeriv a b (s : ℝ)) h12 hi_phiY2,
        integral_add (f := fun s : ℝ≥0 ↦ bumpPoly a b (s : ℝ) * ∑ k : κ, (B k s ω) ^ 2)
          (g := fun s : ℝ≥0 ↦ bumpPoly a b (s : ℝ) * (2 * Y s ω * A s ω)) hi_phiB2 hi_phiYA]
    rw [hdrift_split] at hω
    have ht1 : |∫ s in Set.Ioc a b, (Y s ω) ^ 2 * bumpPolyDeriv a b (s : ℝ) ∂nnvolume| ≤ L * δ := by
      calc |∫ s in Set.Ioc a b, (Y s ω) ^ 2 * bumpPolyDeriv a b (s : ℝ) ∂nnvolume|
          ≤ ∫ s in Set.Ioc a b, |(Y s ω) ^ 2 * bumpPolyDeriv a b (s : ℝ)| ∂nnvolume :=
            abs_integral_le_integral_abs
        _ ≤ ∫ s in Set.Ioc a b, L * (Y s ω) ^ 2 ∂nnvolume := by
            refine setIntegral_mono_on hi_phiY2.abs (hiY2.const_mul L) measurableSet_Ioc
              fun s hs ↦ ?_
            rw [abs_mul, abs_sq, ← sq_abs, mul_comm L]
            exact mul_le_mul_of_nonneg_left
              (abs_bumpPolyDeriv_le (NNReal.coe_le_coe.mpr hs.1.le) (NNReal.coe_le_coe.mpr hs.2))
              (sq_nonneg _)
        _ = L * ∫ s in Set.Ioc a b, (Y s ω) ^ 2 ∂nnvolume := integral_const_mul _ _
        _ ≤ L * δ := mul_le_mul_of_nonneg_left hYδ hL.le
    have ht2 : |∫ s in Set.Ioc a b, bumpPoly a b (s : ℝ) * (2 * Y s ω * A s ω) ∂nnvolume| ≤
        2 * L ^ 2 * M * Real.sqrt (L * δ) := by
      have hrew : (fun s : ℝ≥0 ↦ bumpPoly a b (s : ℝ) * (2 * Y s ω * A s ω)) =
          fun s : ℝ≥0 ↦ Y s ω * (2 * bumpPoly a b (s : ℝ) * A s ω) := funext fun _ ↦ by ring
      rw [hrew]
      have hg2 : IntegrableOn (fun s : ℝ≥0 ↦ (2 * bumpPoly a b (s : ℝ) * A s ω) ^ 2)
          (Set.Ioc a b) nnvolume :=
        integrableOn_Ioc_of_meas_bound
          (f := fun s : ℝ≥0 ↦ (2 * bumpPoly a b (s : ℝ) * A s ω) ^ 2)
          (((hm_phi.const_mul 2).mul hmA).pow_const 2)
          (M := (2 * (b : ℝ) ^ 2 * M) ^ 2) fun s hs ↦ by
            rw [abs_sq]; refine sq_le_sq.mpr ?_
            rw [abs_of_nonneg (by positivity : 0 ≤ 2 * (b : ℝ) ^ 2 * M), abs_mul, abs_mul,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            have h1 := abs_bumpPoly_le_sq_right hab.le s.coe_nonneg (NNReal.coe_le_coe.mpr hs)
            have h2 := hAb s hs ω
            gcongr
      have hcs := abs_setIntegral_mul_le_sqrt hiY2 hg2 (by simpa only [← hrew] using hi_phiYA)
      have hg2_le : ∫ s in Set.Ioc a b, (2 * bumpPoly a b (s : ℝ) * A s ω) ^ 2 ∂nnvolume ≤
          (2 * L ^ 2 * M) ^ 2 * L := by
        calc ∫ s in Set.Ioc a b, (2 * bumpPoly a b (s : ℝ) * A s ω) ^ 2 ∂nnvolume
            ≤ ∫ _s in Set.Ioc a b, (2 * L ^ 2 * M) ^ 2 ∂nnvolume := by
              refine setIntegral_mono_on hg2
                (integrableOn_const (hs := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
                measurableSet_Ioc fun s hs ↦ ?_
              have hphi : 0 ≤ bumpPoly a b (s : ℝ) :=
                bumpPoly_nonneg (NNReal.coe_le_coe.mpr hs.1.le) (NNReal.coe_le_coe.mpr hs.2)
              have hphi_le : bumpPoly a b (s : ℝ) ≤ L ^ 2 :=
                bumpPoly_le_sq (NNReal.coe_le_coe.mpr hs.1.le) (NNReal.coe_le_coe.mpr hs.2)
              have hA_le := hAb s hs.2 ω
              refine sq_le_sq.mpr ?_
              rw [abs_of_nonneg (by positivity : 0 ≤ 2 * L ^ 2 * M), abs_mul, abs_mul,
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hphi]
              gcongr
          _ = (2 * L ^ 2 * M) ^ 2 * L := by
              rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real, nnvolume_Ioc,
                ENNReal.coe_toReal, NNReal.coe_sub hab.le]
      calc |∫ s in Set.Ioc a b, Y s ω * (2 * bumpPoly a b (s : ℝ) * A s ω) ∂nnvolume|
          ≤ Real.sqrt (∫ s in Set.Ioc a b, (Y s ω) ^ 2 ∂nnvolume) *
              Real.sqrt (∫ s in Set.Ioc a b, (2 * bumpPoly a b (s : ℝ) * A s ω) ^ 2 ∂nnvolume) :=
            hcs
        _ ≤ Real.sqrt δ * Real.sqrt ((2 * L ^ 2 * M) ^ 2 * L) :=
            mul_le_mul (Real.sqrt_le_sqrt hYδ) (Real.sqrt_le_sqrt hg2_le)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = 2 * L ^ 2 * M * Real.sqrt (L * δ) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2 * L ^ 2 * M),
              mul_comm (Real.sqrt δ), mul_assoc, ← Real.sqrt_mul hL.le]
    have hM_ge : η / 2 ≤ |multiItoIntegral H b ω - multiItoIntegral H a ω| := by
      have h1 := (abs_le.mp ht1).1
      have h2 := (abs_le.mp ht2).1
      have hneg : -(multiItoIntegral H b ω - multiItoIntegral H a ω) ≥ η / 2 := by
        dsimp only [H]; linarith
      exact hneg.trans (neg_le_abs _)
    have hQ_le : ∑ k : κ, ∫ s in Set.Ioc a b, (H k s ω) ^ 2 ∂nnvolume ≤ R := by
      have hterm (k : κ) : ∫ s in Set.Ioc a b, (H k s ω) ^ 2 ∂nnvolume ≤
          4 * L ^ 4 * M ^ 2 * δ := by
        have hiH : IntegrableOn (fun s ↦ (H k s ω) ^ 2) (Set.Ioc a b) nnvolume :=
          integrableOn_Ioc_of_meas_bound
            ((measurable_eval_of_isStronglyPredictable (hH_pred k) ω).pow_const 2)
            (M := (2 * (b : ℝ) ^ 2 * M ^ 2) ^ 2) fun s hs ↦ by
              rw [abs_sq]; exact sq_le_sq.mpr ((hH_bdd k s hs ω).trans (le_abs_self _))
        calc ∫ s in Set.Ioc a b, (H k s ω) ^ 2 ∂nnvolume
            ≤ ∫ s in Set.Ioc a b, (4 * L ^ 4 * M ^ 2) * (Y s ω) ^ 2 ∂nnvolume := by
              refine setIntegral_mono_on hiH (hiY2.const_mul _) measurableSet_Ioc fun s hs ↦ ?_
              have hsimp : (H k s ω) ^ 2 =
                  4 * (bumpPoly a b (s : ℝ)) ^ 2 * (B k s ω) ^ 2 * (Y s ω) ^ 2 := by
                dsimp only [H]; ring
              rw [hsimp]
              have hphi : 0 ≤ bumpPoly a b (s : ℝ) :=
                bumpPoly_nonneg (NNReal.coe_le_coe.mpr hs.1.le) (NNReal.coe_le_coe.mpr hs.2)
              have hphi2 : (bumpPoly a b (s : ℝ)) ^ 2 ≤ L ^ 4 := by
                have := bumpPoly_le_sq (NNReal.coe_le_coe.mpr hs.1.le) (NNReal.coe_le_coe.mpr hs.2)
                have h2 := mul_le_mul this this hphi (sq_nonneg L)
                nlinarith
              have hB2 : (B k s ω) ^ 2 ≤ M ^ 2 :=
                sq_le_sq.mpr ((hBb k s hs.2 ω).trans (le_abs_self M))
              have hprod : 4 * (bumpPoly a b (s : ℝ)) ^ 2 * (B k s ω) ^ 2 ≤ 4 * L ^ 4 * M ^ 2 := by
                have := mul_le_mul hphi2 hB2 (sq_nonneg _) (by positivity : 0 ≤ L ^ 4)
                linarith
              exact mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
          _ = 4 * L ^ 4 * M ^ 2 * ∫ s in Set.Ioc a b, (Y s ω) ^ 2 ∂nnvolume :=
              integral_const_mul _ _
          _ ≤ 4 * L ^ 4 * M ^ 2 * δ := mul_le_mul_of_nonneg_left hYδ (by positivity)
      calc ∑ k : κ, ∫ s in Set.Ioc a b, (H k s ω) ^ 2 ∂nnvolume
          ≤ ∑ _k : κ, (4 * L ^ 4 * M ^ 2 * δ) := Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (Fintype.card κ : ℝ) * (4 * L ^ 4 * M ^ 2 * δ) := by simp
        _ ≤ Kκ * (4 * L ^ 4 * M ^ 2 * δ) := by
            have : (Fintype.card κ : ℝ) ≤ Kκ := by dsimp only [Kκ]; linarith
            exact mul_le_mul_of_nonneg_right this (by positivity)
        _ = R := by dsimp only [R]; ring
    exact ⟨hM_ge, hQ_le⟩
  have hmeas_le : multiWienerMeasure κ E ≤ multiWienerMeasure κ Bad := measure_mono_ae hsub
  refine hmeas_le.trans ?_
  have hbern := measure_abs_multiItoIntegral_sub_ge_le_local H (K := 2 * (b : ℝ) ^ 2 * M ^ 2)
    (by positivity) hH_bdd hH_bi hab.le (half_pos hη) hR_pos
  have hexp : (η / 2) ^ 2 / (2 * R) = η ^ 2 / (32 * Kκ * L ^ 4 * M ^ 2 * δ) := by
    dsimp only [R]; field_simp; ring
  rwa [hexp] at hbern

private lemma drift_qv_pointwise {φ L M y a b β : ℝ} (hφ0 : 0 ≤ φ) (hφL : φ ≤ L ^ 2)
    (ha : |a| ≤ M) (hβ : |β| ≤ M) :
    (φ ^ 2 * (y * β + a * b) + y * a * 0) ^ 2 ≤
      2 * L ^ 8 * M ^ 2 * y ^ 2 + 2 * L ^ 6 * M ^ 2 * (φ * b ^ 2) := by
  have hφ3 : φ ^ 3 ≤ L ^ 6 := by
    have := pow_le_pow_left₀ hφ0 hφL 3
    linarith [show (L ^ 2) ^ 3 = L ^ 6 by ring]
  have hφ4 : φ ^ 4 ≤ L ^ 8 := by
    have := pow_le_pow_left₀ hφ0 hφL 4
    linarith [show (L ^ 2) ^ 4 = L ^ 8 by ring]
  have ha2 : a ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (ha.trans (le_abs_self M))
  have hβ2 : β ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (hβ.trans (le_abs_self M))
  have hsq : (y * β + a * b) ^ 2 ≤ 2 * y ^ 2 * β ^ 2 + 2 * a ^ 2 * b ^ 2 := by
    nlinarith [sq_nonneg (y * β - a * b)]
  have h1 : φ ^ 4 * (2 * y ^ 2 * β ^ 2) ≤ 2 * L ^ 8 * M ^ 2 * y ^ 2 := by
    have hm1 := mul_le_mul hφ4 hβ2 (sq_nonneg _) (by positivity : 0 ≤ L ^ 8)
    have hm2 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg y)
    linarith
  have h2 : φ ^ 4 * (2 * a ^ 2 * b ^ 2) ≤ 2 * L ^ 6 * M ^ 2 * (φ * b ^ 2) := by
    have hm1 := mul_le_mul hφ3 ha2 (sq_nonneg _) (by positivity : 0 ≤ L ^ 6)
    have hm2 := mul_le_mul_of_nonneg_right hm1 (mul_nonneg hφ0 (sq_nonneg b))
    have heq : φ ^ 4 * (2 * a ^ 2 * b ^ 2) = 2 * (φ ^ 3 * a ^ 2 * (φ * b ^ 2)) := by ring
    linarith
  have h3 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ φ ^ 4)
  have hsimp : (φ ^ 2 * (y * β + a * b) + y * a * 0) ^ 2 = φ ^ 4 * (y * β + a * b) ^ 2 := by ring
  linarith

/-- Single-step Norris drift bound: if $\int_a^b Y^2 \le \delta$ and
$\int_a^b \phi \sum_k B_k^2 \le \eta$, then the doubly bump-weighted drift energy
$\int_a^b \phi^2 A^2$ exceeds $\zeta$ with exponentially small probability. -/
lemma norris_step_drift
    {Y A α : ℝ≥0 → MultiWienerSpace κ → ℝ} {Y_init A_init : MultiWienerSpace κ → ℝ}
    {B β : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hY : IsBoundedMultiItoProcess Y Y_init A B)
    (hA : IsBoundedMultiItoProcess A A_init α β)
    {a b : ℝ≥0} (hab : a < b) {M : ℝ} (hM1 : 1 ≤ M)
    (hYb : ∀ s ≤ b, ∀ ω, |Y s ω| ≤ M)
    (hAb : ∀ s ≤ b, ∀ ω, |A s ω| ≤ M)
    (hBb : ∀ k s, s ≤ b → ∀ ω, |B k s ω| ≤ M)
    (hαb : ∀ s ≤ b, ∀ ω, |α s ω| ≤ M)
    (hβb : ∀ k s, s ≤ b → ∀ ω, |β k s ω| ≤ M)
    {δ η ζ : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hζ : 0 < ζ)
    (hcond : (2 + ((b : ℝ) - a)) * ((b : ℝ) - a) ^ 3 * M * Real.sqrt (((b : ℝ) - a) * δ) +
      ((Fintype.card κ : ℝ) + 1) * ((b : ℝ) - a) ^ 3 * M * Real.sqrt (((b : ℝ) - a) * η) ≤
      ζ / 2) :
    let L : ℝ := (b : ℝ) - a
    let Kκ : ℝ := (Fintype.card κ : ℝ) + 1
    let R : ℝ := 2 * Kκ * L ^ 8 * M ^ 2 * δ + 2 * L ^ 6 * M ^ 2 * η
    multiWienerMeasure κ {ω |
      (∫ s in Set.Ioc a b, (Y s ω) ^ 2 ∂nnvolume) ≤ δ ∧
      (∫ s in Set.Ioc a b, bumpPoly a b (s : ℝ) * (∑ k : κ, (B k s ω) ^ 2) ∂nnvolume) ≤ η ∧
      ζ ≤ ∫ s in Set.Ioc a b, (bumpPoly a b (s : ℝ)) ^ 2 * (A s ω) ^ 2 ∂nnvolume} ≤
      ENNReal.ofReal (2 * Real.exp (-((ζ / 2) ^ 2 / (2 * R)))) := by
  intro L Kκ R
  have hL : 0 < L := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hKκ : 1 ≤ Kκ := by dsimp only [Kκ]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card κ)]
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hZ := (isBoundedMultiItoProcess_bumpPoly_sq (κ := κ) a b).mul (hY.mul hA)
  let H (k : κ) (s : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
    (bumpPoly a b (s : ℝ)) ^ 2 * (Y s ω * β k s ω + A s ω * B k s ω) +
      Y s ω * A s ω * 0
  have hH_pred (k : κ) : IsStronglyPredictable (multiWienerFiltration κ) (H k) :=
    hZ.isStronglyPredictable_diff k
  have hH_bi (k : κ) := hZ.brownianIntegrable_diff k
  have hH_bdd (k : κ) (s : ℝ≥0) (hs : s ≤ b) (ω : MultiWienerSpace κ) :
      |H k s ω| ≤ 2 * (b : ℝ) ^ 4 * M ^ 2 := by
    have hsimp : H k s ω = (bumpPoly a b (s : ℝ)) ^ 2 * (Y s ω * β k s ω + A s ω * B k s ω) := by
      dsimp only [H]; ring
    rw [hsimp, abs_mul, abs_sq]
    have hphi : |bumpPoly a b (s : ℝ)| ≤ (b : ℝ) ^ 2 :=
      abs_bumpPoly_le_sq_right hab.le s.coe_nonneg (NNReal.coe_le_coe.mpr hs)
    have hphi2 : (bumpPoly a b (s : ℝ)) ^ 2 ≤ (b : ℝ) ^ 4 := by
      have hsq := sq_le_sq.mpr (hphi.trans (le_abs_self ((b : ℝ) ^ 2)))
      nlinarith
    have hsum : |Y s ω * β k s ω + A s ω * B k s ω| ≤ 2 * M ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h1 := mul_le_mul (hYb s hs ω) (hβb k s hs ω) (abs_nonneg _) hM.le
      have h2 := mul_le_mul (hAb s hs ω) (hBb k s hs ω) (abs_nonneg _) hM.le
      nlinarith
    calc (bumpPoly a b (s : ℝ)) ^ 2 * |Y s ω * β k s ω + A s ω * B k s ω|
        ≤ (b : ℝ) ^ 4 * (2 * M ^ 2) := mul_le_mul hphi2 hsum (abs_nonneg _) (by positivity)
      _ = 2 * (b : ℝ) ^ 4 * M ^ 2 := by ring
  let E := {ω | (∫ s in Set.Ioc a b, (Y s ω) ^ 2 ∂nnvolume) ≤ δ ∧
      (∫ s in Set.Ioc a b, bumpPoly a b (s : ℝ) * (∑ k : κ, (B k s ω) ^ 2) ∂nnvolume) ≤ η ∧
      ζ ≤ ∫ s in Set.Ioc a b, (bumpPoly a b (s : ℝ)) ^ 2 * (A s ω) ^ 2 ∂nnvolume}
  let Bad := {ω | ζ / 2 ≤ |multiItoIntegral H b ω - multiItoIntegral H a ω| ∧
      (∑ k : κ, ∫ s in Set.Ioc a b, (H k s ω) ^ 2 ∂nnvolume) ≤ R}
  have hsub : ∀ᵐ ω ∂(multiWienerMeasure κ), ω ∈ E → ω ∈ Bad := by
    filter_upwards [hZ.sub_ae_eq hab.le] with ω hω ⟨hYδ, hBη, hAζ⟩
    have hzero_lhs : (bumpPoly a b (b : ℝ)) ^ 2 * (Y b ω * A b ω) -
        (bumpPoly a b (a : ℝ)) ^ 2 * (Y a ω * A a ω) = 0 := by simp
    rw [hzero_lhs] at hω
    have hmY := measurable_eval_of_isStronglyPredictable hY.isStronglyPredictable_X ω
    have hmA := measurable_eval_of_isStronglyPredictable hY.isStronglyPredictable_drift ω
    have hmB (k : κ) := measurable_eval_of_isStronglyPredictable (hY.isStronglyPredictable_diff k) ω
    have hmα := measurable_eval_of_isStronglyPredictable hA.isStronglyPredictable_drift ω
    have hmβ (k : κ) := measurable_eval_of_isStronglyPredictable (hA.isStronglyPredictable_diff k) ω
    have hm_phi : Measurable (fun s : ℝ≥0 ↦ bumpPoly a b (s : ℝ)) := by unfold bumpPoly; fun_prop
    have hm_phi' : Measurable (fun s : ℝ≥0 ↦ bumpPolyDeriv a b (s : ℝ)) := by
      unfold bumpPolyDeriv; fun_prop
    have hpd_b (s : ℝ≥0) (hs : s ≤ b) : |bumpPolyDeriv a b (s : ℝ)| ≤ 3 * (b : ℝ) := by
      rw [bumpPolyDeriv, abs_le]
      have ha : (a : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hab.le
      have hs' : (s : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hs
      constructor <;> linarith [a.coe_nonneg, s.coe_nonneg, b.coe_nonneg]
    have hphi2_b (s : ℝ≥0) (hs : s ≤ b) : (bumpPoly a b (s : ℝ)) ^ 2 ≤ (b : ℝ) ^ 4 := by
      have h1 := abs_bumpPoly_le_sq_right hab.le s.coe_nonneg (NNReal.coe_le_coe.mpr hs)
      have h2 := sq_le_sq.mpr (h1.trans (le_abs_self ((b : ℝ) ^ 2)))
      nlinarith
    have hiY2 : IntegrableOn (fun s ↦ (Y s ω) ^ 2) (Set.Ioc a b) nnvolume :=
      integrableOn_Ioc_of_meas_bound (hmY.pow_const 2) (M := M ^ 2) fun s hs ↦ by
        rw [abs_sq]; exact sq_le_sq.mpr ((hYb s hs ω).trans (le_abs_self M))
    have hi_phi2A2 : IntegrableOn (fun s : ℝ≥0 ↦ (bumpPoly a b (s : ℝ)) ^ 2 * (A s ω) ^ 2)
        (Set.Ioc a b) nnvolume :=
      integrableOn_Ioc_of_meas_bound (f := fun s : ℝ≥0 ↦ (bumpPoly a b (s : ℝ)) ^ 2 * (A s ω) ^ 2)
        ((hm_phi.pow_const 2).mul (hmA.pow_const 2))
        (M := (b : ℝ) ^ 4 * M ^ 2) fun s hs ↦ by
          rw [abs_mul, abs_sq, abs_sq]
          exact mul_le_mul (hphi2_b s hs)
            (sq_le_sq.mpr ((hAb s hs ω).trans (le_abs_self M))) (sq_nonneg _) (by positivity)
    have hi_g1 : IntegrableOn (fun s ↦ Y s ω *
        (2 * bumpPoly a b (s : ℝ) * bumpPolyDeriv a b (s : ℝ) * A s ω +
          (bumpPoly a b (s : ℝ)) ^ 2 * α s ω)) (Set.Ioc a b) nnvolume :=
      integrableOn_Ioc_of_meas_bound
        (hmY.mul ((((hm_phi.const_mul 2).mul hm_phi').mul hmA).add
          ((hm_phi.pow_const 2).mul hmα)))
        (M := M * (6 * (b : ℝ) ^ 3 * M + (b : ℝ) ^ 4 * M)) fun s hs ↦ by
          rw [abs_mul]
          refine mul_le_mul (hYb s hs ω) ((abs_add_le _ _).trans (add_le_add ?_ ?_))
            (abs_nonneg _) hM.le
          · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            have h1 := abs_bumpPoly_le_sq_right hab.le s.coe_nonneg (NNReal.coe_le_coe.mpr hs)
            have h2 := hpd_b s hs; have h3 := hAb s hs ω
            calc 2 * |bumpPoly a b (s : ℝ)| * |bumpPolyDeriv a b (s : ℝ)| * |A s ω|
                ≤ 2 * (b : ℝ) ^ 2 * (3 * (b : ℝ)) * M := by gcongr
              _ = 6 * (b : ℝ) ^ 3 * M := by ring
          · rw [abs_mul, abs_sq]
            exact mul_le_mul (hphi2_b s hs) (hαb s hs ω) (abs_nonneg _) (by positivity)
    have hi_Bβ (k : κ) : IntegrableOn
        (fun s : ℝ≥0 ↦ (bumpPoly a b (s : ℝ)) ^ 2 * (B k s ω * β k s ω)) (Set.Ioc a b) nnvolume :=
      integrableOn_Ioc_of_meas_bound
        (f := fun s : ℝ≥0 ↦ (bumpPoly a b (s : ℝ)) ^ 2 * (B k s ω * β k s ω))
        ((hm_phi.pow_const 2).mul ((hmB k).mul (hmβ k)))
        (M := (b : ℝ) ^ 4 * M ^ 2) fun s hs ↦ by
          rw [abs_mul, abs_sq, abs_mul]
          have h1 := mul_le_mul (hBb k s hs ω) (hβb k s hs ω) (abs_nonneg _) hM.le
          calc (bumpPoly a b (s : ℝ)) ^ 2 * (|B k s ω| * |β k s ω|)
              ≤ (b : ℝ) ^ 4 * (M * M) :=
                mul_le_mul (hphi2_b s hs) h1 (by positivity) (by positivity)
            _ = (b : ℝ) ^ 4 * M ^ 2 := by ring
    have hi_sumBβ : IntegrableOn
        (fun s : ℝ≥0 ↦ ∑ k : κ, (bumpPoly a b (s : ℝ)) ^ 2 * (B k s ω * β k s ω))
        (Set.Ioc a b) nnvolume :=
      integrable_finsetSum Finset.univ fun k _ ↦ hi_Bβ k
    have hdrift_split : ∫ s in Set.Ioc a b,
          ((bumpPoly a b (s : ℝ)) ^ 2 *
              (Y s ω * α s ω + A s ω * A s ω + ∑ k : κ, B k s ω * β k s ω) +
            Y s ω * A s ω * (2 * bumpPoly a b (s : ℝ) * bumpPolyDeriv a b (s : ℝ)) +
            ∑ k : κ, (0 : ℝ) * (Y s ω * β k s ω + A s ω * B k s ω)) ∂nnvolume =
        (∫ s in Set.Ioc a b, (bumpPoly a b (s : ℝ)) ^ 2 * (A s ω) ^ 2 ∂nnvolume) +
        (∫ s in Set.Ioc a b, Y s ω *
          (2 * bumpPoly a b (s : ℝ) * bumpPolyDeriv a b (s : ℝ) * A s ω +
            (bumpPoly a b (s : ℝ)) ^ 2 * α s ω) ∂nnvolume) +
        (∫ s in Set.Ioc a b, ∑ k : κ, (bumpPoly a b (s : ℝ)) ^ 2 * (B k s ω * β k s ω)
          ∂nnvolume) := by
      have hfun : (fun s : ℝ≥0 ↦
          (bumpPoly a b (s : ℝ)) ^ 2 *
              (Y s ω * α s ω + A s ω * A s ω + ∑ k : κ, B k s ω * β k s ω) +
            Y s ω * A s ω * (2 * bumpPoly a b (s : ℝ) * bumpPolyDeriv a b (s : ℝ)) +
            ∑ k : κ, (0 : ℝ) * (Y s ω * β k s ω + A s ω * B k s ω)) =
          fun s : ℝ≥0 ↦ ((bumpPoly a b (s : ℝ)) ^ 2 * (A s ω) ^ 2 +
            Y s ω * (2 * bumpPoly a b (s : ℝ) * bumpPolyDeriv a b (s : ℝ) * A s ω +
              (bumpPoly a b (s : ℝ)) ^ 2 * α s ω)) +
            ∑ k : κ, (bumpPoly a b (s : ℝ)) ^ 2 * (B k s ω * β k s ω) := funext fun s ↦ by
        simp only [zero_mul, Finset.sum_const_zero, add_zero, mul_add, Finset.mul_sum]; ring
      have h12 : IntegrableOn (fun s : ℝ≥0 ↦ (bumpPoly a b (s : ℝ)) ^ 2 * (A s ω) ^ 2 +
          Y s ω * (2 * bumpPoly a b (s : ℝ) * bumpPolyDeriv a b (s : ℝ) * A s ω +
            (bumpPoly a b (s : ℝ)) ^ 2 * α s ω)) (Set.Ioc a b) nnvolume :=
        hi_phi2A2.add hi_g1
      rw [hfun,
        integral_add (f := fun s : ℝ≥0 ↦ (bumpPoly a b (s : ℝ)) ^ 2 * (A s ω) ^ 2 +
          Y s ω * (2 * bumpPoly a b (s : ℝ) * bumpPolyDeriv a b (s : ℝ) * A s ω +
            (bumpPoly a b (s : ℝ)) ^ 2 * α s ω))
          (g := fun s : ℝ≥0 ↦ ∑ k : κ, (bumpPoly a b (s : ℝ)) ^ 2 * (B k s ω * β k s ω))
          h12 hi_sumBβ,
        integral_add (f := fun s : ℝ≥0 ↦ (bumpPoly a b (s : ℝ)) ^ 2 * (A s ω) ^ 2)
          (g := fun s : ℝ≥0 ↦ Y s ω * (2 * bumpPoly a b (s : ℝ) *
            bumpPolyDeriv a b (s : ℝ) * A s ω +
            (bumpPoly a b (s : ℝ)) ^ 2 * α s ω)) hi_phi2A2 hi_g1]
    rw [hdrift_split] at hω
    -- Bound term 1 by Cauchy–Schwarz: |∫ Y * g1| ≤ (2 + L) * L^3 * M * √(L * δ)
    have ht1 : |∫ s in Set.Ioc a b, Y s ω *
        (2 * bumpPoly a b (s : ℝ) * bumpPolyDeriv a b (s : ℝ) * A s ω +
          (bumpPoly a b (s : ℝ)) ^ 2 * α s ω) ∂nnvolume| ≤
        (2 + L) * L ^ 3 * M * Real.sqrt (L * δ) := by
      let g1 (s : ℝ≥0) : ℝ := 2 * bumpPoly a b (s : ℝ) * bumpPolyDeriv a b (s : ℝ) * A s ω +
        (bumpPoly a b (s : ℝ)) ^ 2 * α s ω
      have hg1_meas : Measurable g1 :=
        (((hm_phi.const_mul 2).mul hm_phi').mul hmA).add ((hm_phi.pow_const 2).mul hmα)
      have hg1_sq : IntegrableOn (fun s ↦ (g1 s) ^ 2) (Set.Ioc a b) nnvolume :=
        integrableOn_Ioc_of_meas_bound (hg1_meas.pow_const 2)
          (M := (6 * (b : ℝ) ^ 3 * M + (b : ℝ) ^ 4 * M) ^ 2) fun s hs ↦ by
            rw [abs_sq]; refine sq_le_sq.mpr ?_
            rw [abs_of_nonneg (by positivity : 0 ≤ 6 * (b : ℝ) ^ 3 * M + (b : ℝ) ^ 4 * M)]
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              have h1 := abs_bumpPoly_le_sq_right hab.le s.coe_nonneg (NNReal.coe_le_coe.mpr hs)
              have h2 := hpd_b s hs; have h3 := hAb s hs ω
              calc 2 * |bumpPoly a b (s : ℝ)| * |bumpPolyDeriv a b (s : ℝ)| * |A s ω|
                  ≤ 2 * (b : ℝ) ^ 2 * (3 * (b : ℝ)) * M := by gcongr
                _ = 6 * (b : ℝ) ^ 3 * M := by ring
            · rw [abs_mul, abs_sq]
              exact mul_le_mul (hphi2_b s hs) (hαb s hs ω) (abs_nonneg _) (by positivity)
      have hg1_le : ∫ s in Set.Ioc a b, (g1 s) ^ 2 ∂nnvolume ≤
          ((2 + L) * L ^ 3 * M) ^ 2 * L := by
        calc ∫ s in Set.Ioc a b, (g1 s) ^ 2 ∂nnvolume
            ≤ ∫ _s in Set.Ioc a b, ((2 + L) * L ^ 3 * M) ^ 2 ∂nnvolume := by
              refine setIntegral_mono_on hg1_sq
                (integrableOn_const (hs := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
                measurableSet_Ioc fun s hs ↦ ?_
              have hphi0 := bumpPoly_nonneg (NNReal.coe_le_coe.mpr hs.1.le)
                (NNReal.coe_le_coe.mpr hs.2)
              have hphiL := bumpPoly_le_sq (NNReal.coe_le_coe.mpr hs.1.le)
                (NNReal.coe_le_coe.mpr hs.2)
              have hpdL := abs_bumpPolyDeriv_le (NNReal.coe_le_coe.mpr hs.1.le)
                (NNReal.coe_le_coe.mpr hs.2)
              have hphi2L : (bumpPoly a b (s : ℝ)) ^ 2 ≤ L ^ 4 := by
                have := pow_le_pow_left₀ hphi0 hphiL 2
                linarith [show (L ^ 2) ^ 2 = L ^ 4 by ring]
              refine sq_le_sq.mpr ?_
              rw [abs_of_nonneg (by positivity : 0 ≤ (2 + L) * L ^ 3 * M)]
              refine (abs_add_le _ _).trans ?_
              have ht1' : |2 * bumpPoly a b (s : ℝ) * bumpPolyDeriv a b (s : ℝ) * A s ω| ≤
                  2 * L ^ 3 * M := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                  abs_of_nonneg hphi0]
                have hA' := hAb s hs.2 ω
                calc 2 * bumpPoly a b (s : ℝ) * |bumpPolyDeriv a b (s : ℝ)| * |A s ω|
                    ≤ 2 * L ^ 2 * L * M := by gcongr
                  _ = 2 * L ^ 3 * M := by ring
              have ht2' : |(bumpPoly a b (s : ℝ)) ^ 2 * α s ω| ≤ L ^ 4 * M := by
                rw [abs_mul, abs_sq]
                exact mul_le_mul hphi2L (hαb s hs.2 ω) (abs_nonneg _) (by positivity)
              linarith
          _ = ((2 + L) * L ^ 3 * M) ^ 2 * L := by
              rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real, nnvolume_Ioc,
                ENNReal.coe_toReal, NNReal.coe_sub hab.le]
      calc |∫ s in Set.Ioc a b, Y s ω * g1 s ∂nnvolume|
          ≤ Real.sqrt (∫ s in Set.Ioc a b, (Y s ω) ^ 2 ∂nnvolume) *
              Real.sqrt (∫ s in Set.Ioc a b, (g1 s) ^ 2 ∂nnvolume) :=
            abs_setIntegral_mul_le_sqrt hiY2 hg1_sq hi_g1
        _ ≤ Real.sqrt δ * Real.sqrt (((2 + L) * L ^ 3 * M) ^ 2 * L) :=
            mul_le_mul (Real.sqrt_le_sqrt hYδ) (Real.sqrt_le_sqrt hg1_le)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = (2 + L) * L ^ 3 * M * Real.sqrt (L * δ) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
              mul_comm (Real.sqrt δ), mul_assoc, ← Real.sqrt_mul hL.le]
    have hi_phiSum : IntegrableOn
        (fun s : ℝ≥0 ↦ bumpPoly a b (s : ℝ) * ∑ j : κ, (B j s ω) ^ 2) (Set.Ioc a b) nnvolume :=
      integrableOn_Ioc_of_meas_bound
        (f := fun s : ℝ≥0 ↦ bumpPoly a b (s : ℝ) * ∑ j : κ, (B j s ω) ^ 2)
        (hm_phi.mul (Finset.measurable_sum Finset.univ fun j _ ↦ (hmB j).pow_const 2))
        (M := (b : ℝ) ^ 2 * (Fintype.card κ : ℝ) * M ^ 2) fun s hs ↦ by
          rw [abs_mul]
          have hsum : |∑ j : κ, (B j s ω) ^ 2| ≤ (Fintype.card κ : ℝ) * M ^ 2 := by
            rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
            calc ∑ j : κ, (B j s ω) ^ 2
                ≤ ∑ _j : κ, M ^ 2 := Finset.sum_le_sum fun j _ ↦
                  sq_le_sq.mpr ((hBb j s hs ω).trans (le_abs_self M))
              _ = (Fintype.card κ : ℝ) * M ^ 2 := by simp
          calc |bumpPoly a b (s : ℝ)| * |∑ j : κ, (B j s ω) ^ 2|
              ≤ (b : ℝ) ^ 2 * ((Fintype.card κ : ℝ) * M ^ 2) :=
                mul_le_mul (abs_bumpPoly_le_sq_right hab.le s.coe_nonneg
                  (NNReal.coe_le_coe.mpr hs)) hsum (abs_nonneg _) (sq_nonneg _)
            _ = (b : ℝ) ^ 2 * (Fintype.card κ : ℝ) * M ^ 2 := by ring
    -- Bound term 2 by Cauchy–Schwarz on each k: |∫ ∑ φ^2 B_k β_k| ≤ Kκ * L^3 * M * √(L * η)
    have ht2 : |∫ s in Set.Ioc a b,
          ∑ k : κ, (bumpPoly a b (s : ℝ)) ^ 2 * (B k s ω * β k s ω) ∂nnvolume| ≤
        Kκ * L ^ 3 * M * Real.sqrt (L * η) := by
      rw [integral_finsetSum Finset.univ fun k _ ↦ hi_Bβ k]
      have hterm (k : κ) :
          |∫ s in Set.Ioc a b, (bumpPoly a b (s : ℝ)) ^ 2 * (B k s ω * β k s ω) ∂nnvolume| ≤
            L ^ 3 * M * Real.sqrt (L * η) := by
        have hrew : (fun s : ℝ≥0 ↦ (bumpPoly a b (s : ℝ)) ^ 2 * (B k s ω * β k s ω)) =
            fun s : ℝ≥0 ↦ (bumpPoly a b (s : ℝ) * B k s ω) * (bumpPoly a b (s : ℝ) * β k s ω) :=
          funext fun _ ↦ by ring
        rw [hrew]
        have hf2 : IntegrableOn (fun s : ℝ≥0 ↦ (bumpPoly a b (s : ℝ) * B k s ω) ^ 2)
            (Set.Ioc a b) nnvolume :=
          integrableOn_Ioc_of_meas_bound
            (f := fun s : ℝ≥0 ↦ (bumpPoly a b (s : ℝ) * B k s ω) ^ 2)
            ((hm_phi.mul (hmB k)).pow_const 2)
            (M := ((b : ℝ) ^ 2 * M) ^ 2) fun s hs ↦ by
              rw [abs_sq]; refine sq_le_sq.mpr ?_
              rw [abs_of_nonneg (by positivity : 0 ≤ (b : ℝ) ^ 2 * M), abs_mul]
              exact mul_le_mul (abs_bumpPoly_le_sq_right hab.le s.coe_nonneg
                (NNReal.coe_le_coe.mpr hs)) (hBb k s hs ω) (abs_nonneg _) (sq_nonneg _)
        have hg2 : IntegrableOn (fun s : ℝ≥0 ↦ (bumpPoly a b (s : ℝ) * β k s ω) ^ 2)
            (Set.Ioc a b) nnvolume :=
          integrableOn_Ioc_of_meas_bound
            (f := fun s : ℝ≥0 ↦ (bumpPoly a b (s : ℝ) * β k s ω) ^ 2)
            ((hm_phi.mul (hmβ k)).pow_const 2)
            (M := ((b : ℝ) ^ 2 * M) ^ 2) fun s hs ↦ by
              rw [abs_sq]; refine sq_le_sq.mpr ?_
              rw [abs_of_nonneg (by positivity : 0 ≤ (b : ℝ) ^ 2 * M), abs_mul]
              exact mul_le_mul (abs_bumpPoly_le_sq_right hab.le s.coe_nonneg
                (NNReal.coe_le_coe.mpr hs)) (hβb k s hs ω) (abs_nonneg _) (sq_nonneg _)
        have hf2_le : ∫ s in Set.Ioc a b, (bumpPoly a b (s : ℝ) * B k s ω) ^ 2 ∂nnvolume ≤
            L ^ 2 * η := by
          calc ∫ s in Set.Ioc a b, (bumpPoly a b (s : ℝ) * B k s ω) ^ 2 ∂nnvolume
              ≤ ∫ s in Set.Ioc a b, L ^ 2 *
                  (bumpPoly a b (s : ℝ) * ∑ j : κ, (B j s ω) ^ 2) ∂nnvolume := by
                refine setIntegral_mono_on hf2 (hi_phiSum.const_mul _) measurableSet_Ioc
                  fun s hs ↦ ?_
                have hphi0 := bumpPoly_nonneg (NNReal.coe_le_coe.mpr hs.1.le)
                  (NNReal.coe_le_coe.mpr hs.2)
                have hphiL := bumpPoly_le_sq (NNReal.coe_le_coe.mpr hs.1.le)
                  (NNReal.coe_le_coe.mpr hs.2)
                have hsingle : (B k s ω) ^ 2 ≤ ∑ j : κ, (B j s ω) ^ 2 :=
                  Finset.single_le_sum (f := fun j ↦ (B j s ω) ^ 2)
                    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
                calc (bumpPoly a b (s : ℝ) * B k s ω) ^ 2
                    = bumpPoly a b (s : ℝ) * (bumpPoly a b (s : ℝ) * (B k s ω) ^ 2) := by ring
                  _ ≤ L ^ 2 * (bumpPoly a b (s : ℝ) * ∑ j : κ, (B j s ω) ^ 2) :=
                      mul_le_mul hphiL (mul_le_mul_of_nonneg_left hsingle hphi0)
                        (mul_nonneg hphi0 (sq_nonneg _)) (sq_nonneg L)
            _ = L ^ 2 * ∫ s in Set.Ioc a b, bumpPoly a b (s : ℝ) *
                  ∑ j : κ, (B j s ω) ^ 2 ∂nnvolume := integral_const_mul _ _
            _ ≤ L ^ 2 * η := mul_le_mul_of_nonneg_left hBη (sq_nonneg L)
        have hg2_le : ∫ s in Set.Ioc a b, (bumpPoly a b (s : ℝ) * β k s ω) ^ 2 ∂nnvolume ≤
            (L ^ 2 * M) ^ 2 * L := by
          calc ∫ s in Set.Ioc a b, (bumpPoly a b (s : ℝ) * β k s ω) ^ 2 ∂nnvolume
              ≤ ∫ _s in Set.Ioc a b, (L ^ 2 * M) ^ 2 ∂nnvolume := by
                refine setIntegral_mono_on hg2
                  (integrableOn_const (hs := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
                  measurableSet_Ioc fun s hs ↦ ?_
                have hphi0 := bumpPoly_nonneg (NNReal.coe_le_coe.mpr hs.1.le)
                  (NNReal.coe_le_coe.mpr hs.2)
                have hphiL := bumpPoly_le_sq (NNReal.coe_le_coe.mpr hs.1.le)
                  (NNReal.coe_le_coe.mpr hs.2)
                refine sq_le_sq.mpr ?_
                rw [abs_of_nonneg (by positivity : 0 ≤ L ^ 2 * M), abs_mul, abs_of_nonneg hphi0]
                exact mul_le_mul hphiL (hβb k s hs.2 ω) (abs_nonneg _) (sq_nonneg L)
            _ = (L ^ 2 * M) ^ 2 * L := by
                rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real, nnvolume_Ioc,
                  ENNReal.coe_toReal, NNReal.coe_sub hab.le]
        calc |∫ s in Set.Ioc a b,
                (bumpPoly a b (s : ℝ) * B k s ω) * (bumpPoly a b (s : ℝ) * β k s ω) ∂nnvolume|
            ≤ Real.sqrt (∫ s in Set.Ioc a b, (bumpPoly a b (s : ℝ) * B k s ω) ^ 2 ∂nnvolume) *
                Real.sqrt (∫ s in Set.Ioc a b, (bumpPoly a b (s : ℝ) * β k s ω) ^ 2 ∂nnvolume) :=
              abs_setIntegral_mul_le_sqrt hf2 hg2 (by simpa only [← hrew] using hi_Bβ k)
          _ ≤ Real.sqrt (L ^ 2 * η) * Real.sqrt ((L ^ 2 * M) ^ 2 * L) :=
              mul_le_mul (Real.sqrt_le_sqrt hf2_le) (Real.sqrt_le_sqrt hg2_le)
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = L ^ 3 * M * Real.sqrt (L * η) := by
              rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le,
                Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ L ^ 2 * M),
                show L * Real.sqrt η * (L ^ 2 * M * Real.sqrt L) =
                  L ^ 3 * M * (Real.sqrt L * Real.sqrt η) by ring, ← Real.sqrt_mul hL.le]
      calc |∑ k : κ, ∫ s in Set.Ioc a b,
              (bumpPoly a b (s : ℝ)) ^ 2 * (B k s ω * β k s ω) ∂nnvolume|
          ≤ ∑ k : κ, |∫ s in Set.Ioc a b,
              (bumpPoly a b (s : ℝ)) ^ 2 * (B k s ω * β k s ω) ∂nnvolume| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : κ, (L ^ 3 * M * Real.sqrt (L * η)) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (Fintype.card κ : ℝ) * (L ^ 3 * M * Real.sqrt (L * η)) := by simp
        _ ≤ Kκ * (L ^ 3 * M * Real.sqrt (L * η)) := by
            have : (Fintype.card κ : ℝ) ≤ Kκ := by dsimp only [Kκ]; linarith
            exact mul_le_mul_of_nonneg_right this (by positivity)
        _ = Kκ * L ^ 3 * M * Real.sqrt (L * η) := by ring
    have hM_ge : ζ / 2 ≤ |multiItoIntegral H b ω - multiItoIntegral H a ω| := by
      have h1 := (abs_le.mp ht1).1
      have h2 := (abs_le.mp ht2).1
      have hneg : -(multiItoIntegral H b ω - multiItoIntegral H a ω) ≥ ζ / 2 := by
        dsimp only [H]; linarith
      exact hneg.trans (neg_le_abs _)
    -- Bound quadratic variation by R
    have hQ_le : ∑ k : κ, ∫ s in Set.Ioc a b, (H k s ω) ^ 2 ∂nnvolume ≤ R := by
      have hiH (k : κ) : IntegrableOn (fun s ↦ (H k s ω) ^ 2) (Set.Ioc a b) nnvolume :=
        integrableOn_Ioc_of_meas_bound
          ((measurable_eval_of_isStronglyPredictable (hH_pred k) ω).pow_const 2)
          (M := (2 * (b : ℝ) ^ 4 * M ^ 2) ^ 2) fun s hs ↦ by
            rw [abs_sq]; exact sq_le_sq.mpr ((hH_bdd k s hs ω).trans (le_abs_self _))
      have hi_rhs : IntegrableOn (fun s : ℝ≥0 ↦ (2 * Kκ * L ^ 8 * M ^ 2) * (Y s ω) ^ 2 +
          (2 * L ^ 6 * M ^ 2) * (bumpPoly a b (s : ℝ) * ∑ k : κ, (B k s ω) ^ 2))
          (Set.Ioc a b) nnvolume :=
        (hiY2.const_mul _).add (hi_phiSum.const_mul _)
      rw [← integral_finsetSum Finset.univ fun k _ ↦ hiH k]
      calc ∫ s in Set.Ioc a b, ∑ k : κ, (H k s ω) ^ 2 ∂nnvolume
          ≤ ∫ s in Set.Ioc a b, ((2 * Kκ * L ^ 8 * M ^ 2) * (Y s ω) ^ 2 +
              (2 * L ^ 6 * M ^ 2) * (bumpPoly a b (s : ℝ) * ∑ k : κ, (B k s ω) ^ 2))
              ∂nnvolume := by
            refine setIntegral_mono_on (integrable_finsetSum Finset.univ fun k _ ↦ hiH k)
              hi_rhs measurableSet_Ioc fun s hs ↦ ?_
            have hphi0 := bumpPoly_nonneg (NNReal.coe_le_coe.mpr hs.1.le)
              (NNReal.coe_le_coe.mpr hs.2)
            have hphiL := bumpPoly_le_sq (NNReal.coe_le_coe.mpr hs.1.le)
              (NNReal.coe_le_coe.mpr hs.2)
            have hpt (k : κ) : (H k s ω) ^ 2 ≤ 2 * L ^ 8 * M ^ 2 * (Y s ω) ^ 2 +
                2 * L ^ 6 * M ^ 2 * (bumpPoly a b (s : ℝ) * (B k s ω) ^ 2) :=
              drift_qv_pointwise hphi0 hphiL (hAb s hs.2 ω) (hβb k s hs.2 ω)
            calc ∑ k : κ, (H k s ω) ^ 2
                ≤ ∑ k : κ, (2 * L ^ 8 * M ^ 2 * (Y s ω) ^ 2 +
                    2 * L ^ 6 * M ^ 2 * (bumpPoly a b (s : ℝ) * (B k s ω) ^ 2)) :=
                  Finset.sum_le_sum fun k _ ↦ hpt k
              _ = (Fintype.card κ : ℝ) * (2 * L ^ 8 * M ^ 2 * (Y s ω) ^ 2) +
                    2 * L ^ 6 * M ^ 2 * (bumpPoly a b (s : ℝ) * ∑ k : κ, (B k s ω) ^ 2) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                    ← Finset.mul_sum, ← Finset.mul_sum]
              _ ≤ 2 * Kκ * L ^ 8 * M ^ 2 * (Y s ω) ^ 2 +
                    2 * L ^ 6 * M ^ 2 * (bumpPoly a b (s : ℝ) * ∑ k : κ, (B k s ω) ^ 2) := by
                  have hle : (Fintype.card κ : ℝ) ≤ Kκ := by dsimp only [Kκ]; linarith
                  have := mul_le_mul_of_nonneg_right hle
                    (by positivity : 0 ≤ 2 * L ^ 8 * M ^ 2 * (Y s ω) ^ 2)
                  linarith
        _ = (2 * Kκ * L ^ 8 * M ^ 2) * (∫ s in Set.Ioc a b, (Y s ω) ^ 2 ∂nnvolume) +
              (2 * L ^ 6 * M ^ 2) * (∫ s in Set.Ioc a b,
                bumpPoly a b (s : ℝ) * ∑ k : κ, (B k s ω) ^ 2 ∂nnvolume) := by
            rw [integral_add (f := fun s : ℝ≥0 ↦ (2 * Kκ * L ^ 8 * M ^ 2) * (Y s ω) ^ 2)
                (g := fun s : ℝ≥0 ↦ (2 * L ^ 6 * M ^ 2) *
                  (bumpPoly a b (s : ℝ) * ∑ k : κ, (B k s ω) ^ 2))
                (hiY2.const_mul _) (hi_phiSum.const_mul _),
              integral_const_mul, integral_const_mul]
        _ ≤ R := by
            have h1 := mul_le_mul_of_nonneg_left hYδ (by positivity : 0 ≤ 2 * Kκ * L ^ 8 * M ^ 2)
            have h2 := mul_le_mul_of_nonneg_left hBη (by positivity : 0 ≤ 2 * L ^ 6 * M ^ 2)
            dsimp only [R]; linarith
    exact ⟨hM_ge, hQ_le⟩
  exact (measure_mono_ae hsub).trans
    (measure_abs_multiItoIntegral_sub_ge_le_local H (K := 2 * (b : ℝ) ^ 4 * M ^ 2) (by positivity)
      hH_bdd hH_bi hab.le (half_pos hζ) hR_pos)

private lemma norris_arith_conds {L Kκ M ε : ℝ} (hL : 0 < L) (hKκ1 : 1 ≤ Kκ) (hM1 : 1 ≤ M)
    (hε_pos : 0 < ε) (hε1 : ε ≤ 1)
    (hε_mul : 65536 * Kκ ^ 2 * M ^ 2 * (2 + L) ^ 2 * ε ≤ L) :
    let δ := ε ^ 9
    let η := (3 / 32 : ℝ) * L ^ 2 * ε ^ 3
    let ζ := (9 / 512 : ℝ) * L ^ 4 * ε
    (L * δ + 2 * L ^ 2 * M * Real.sqrt (L * δ) ≤ η / 2) ∧
    ((2 + L) * L ^ 3 * M * Real.sqrt (L * δ) + Kκ * L ^ 3 * M * Real.sqrt (L * η) ≤ ζ / 2) := by
  intro δ η ζ
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hKκ : 0 < Kκ := lt_of_lt_of_le zero_lt_one hKκ1
  have hK2 : 1 ≤ Kκ ^ 2 := by nlinarith
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  have h2L : 4 ≤ (2 + L) ^ 2 := by nlinarith
  have hL2 : L ^ 2 ≤ (2 + L) ^ 2 := by nlinarith
  have hpow {n : ℕ} (hn : 1 ≤ n) : ε ^ n ≤ ε := by
    simpa only [pow_one] using pow_le_pow_of_le_one hε_pos.le hε1 hn
  have hKM2 : 1 ≤ Kκ ^ 2 * M ^ 2 := one_le_mul_of_one_le_of_one_le hK2 hM2
  have hprod : 1 ≤ Kκ ^ 2 * M ^ 2 * (2 + L) ^ 2 :=
    one_le_mul_of_one_le_of_one_le hKM2 (by linarith)
  have h64 : 64 * ε ≤ L := by
    have := mul_le_mul_of_nonneg_right hprod hε_pos.le; linarith
  have hKML : 65536 * Kκ ^ 2 * M ^ 2 * L * ε ≤ 1 := by
    have h1 : 65536 * Kκ ^ 2 * M ^ 2 * L ^ 2 * ε ≤ L := by
      have := mul_le_mul_of_nonneg_left hL2 (by positivity : 0 ≤ 65536 * Kκ ^ 2 * M ^ 2)
      have := mul_le_mul_of_nonneg_right this hε_pos.le
      linarith
    have h2 : L * (65536 * Kκ ^ 2 * M ^ 2 * L * ε) ≤ L * 1 := by linarith
    exact le_of_mul_le_mul_left h2 hL
  have hML : 65536 * M ^ 2 * L * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hK2 (by positivity : 0 ≤ 65536 * M ^ 2 * L * ε)
    linarith
  constructor
  · have ht1 : L * δ ≤ (1 / 64 : ℝ) * L ^ 2 * ε ^ 3 := by
      have h1 : L * ε ^ 9 = (L * ε ^ 3) * ε ^ 6 := by ring
      have h2 : (L * ε ^ 3) * ε ^ 6 ≤ (L * ε ^ 3) * ε :=
        mul_le_mul_of_nonneg_left (hpow (by norm_num)) (by positivity)
      have h3 : (L * ε ^ 3) * ε ≤ (L * ε ^ 3) * (L / 64) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      dsimp only [δ]; linarith
    have ht2 : 2 * L ^ 2 * M * Real.sqrt (L * δ) ≤ (1 / 32 : ℝ) * L ^ 2 * ε ^ 3 := by
      have hsq : (2 * L ^ 2 * M * Real.sqrt (L * δ)) ^ 2 ≤ ((1 / 32 : ℝ) * L ^ 2 * ε ^ 3) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ L * δ)]
        have hLHS : (2 * L ^ 2 * M) ^ 2 * (L * δ) = (4 * M ^ 2 * L * ε ^ 3) * (L ^ 4 * ε ^ 6) := by
          dsimp only [δ]; ring
        have hRHS : ((1 / 32 : ℝ) * L ^ 2 * ε ^ 3) ^ 2 = (1 / 1024 : ℝ) * (L ^ 4 * ε ^ 6) := by
          ring
        rw [hLHS, hRHS]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : 4 * M ^ 2 * L * ε ^ 3 ≤ 4 * M ^ 2 * L * ε :=
          mul_le_mul_of_nonneg_left (hpow (by norm_num)) (by positivity)
        linarith
      exact le_of_sq_le_sq hsq (by positivity)
    dsimp only [η]; linarith
  · have ht1 : (2 + L) * L ^ 3 * M * Real.sqrt (L * δ) ≤ (1 / 256 : ℝ) * L ^ 4 * ε := by
      have hsq : ((2 + L) * L ^ 3 * M * Real.sqrt (L * δ)) ^ 2 ≤
          ((1 / 256 : ℝ) * L ^ 4 * ε) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ L * δ)]
        have hLHS : ((2 + L) * L ^ 3 * M) ^ 2 * (L * δ) =
            ((2 + L) ^ 2 * M ^ 2 * ε ^ 7) * (L ^ 7 * ε ^ 2) := by dsimp only [δ]; ring
        have hRHS : ((1 / 256 : ℝ) * L ^ 4 * ε) ^ 2 = (L / 65536) * (L ^ 7 * ε ^ 2) := by ring
        rw [hLHS, hRHS]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hm : 65536 * (2 + L) ^ 2 * M ^ 2 * ε ≤ L := by
          have := mul_le_mul_of_nonneg_right hK2
            (by positivity : 0 ≤ 65536 * M ^ 2 * (2 + L) ^ 2 * ε)
          linarith
        have : (2 + L) ^ 2 * M ^ 2 * ε ^ 7 ≤ (2 + L) ^ 2 * M ^ 2 * ε :=
          mul_le_mul_of_nonneg_left (hpow (by norm_num)) (by positivity)
        linarith
      exact le_of_sq_le_sq hsq (by positivity)
    have ht2 : Kκ * L ^ 3 * M * Real.sqrt (L * η) ≤ (5 / 1024 : ℝ) * L ^ 4 * ε := by
      have hsq : (Kκ * L ^ 3 * M * Real.sqrt (L * η)) ^ 2 ≤
          ((5 / 1024 : ℝ) * L ^ 4 * ε) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ L * η)]
        have hLHS : (Kκ * L ^ 3 * M) ^ 2 * (L * η) =
            ((3 / 32 : ℝ) * Kκ ^ 2 * M ^ 2 * L * ε) * (L ^ 8 * ε ^ 2) := by
          dsimp only [η]; ring
        have hRHS : ((5 / 1024 : ℝ) * L ^ 4 * ε) ^ 2 =
            (25 / 1048576 : ℝ) * (L ^ 8 * ε ^ 2) := by ring
        rw [hLHS, hRHS]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith
      exact le_of_sq_le_sq hsq (by positivity)
    dsimp only [ζ]; linarith

private lemma norris_arith_exps {L Kκ M ε : ℝ} (hL : 0 < L) (hKκ1 : 1 ≤ Kκ) (hM1 : 1 ≤ M)
    (hε_pos : 0 < ε) (hε1 : ε ≤ 1) :
    let δ := ε ^ 9
    let η := (3 / 32 : ℝ) * L ^ 2 * ε ^ 3
    let ζ := (9 / 512 : ℝ) * L ^ 4 * ε
    (1 / (100000 * Kκ * M ^ 2 * ε) ≤ η ^ 2 / (32 * Kκ * L ^ 4 * M ^ 2 * δ)) ∧
    (1 / (100000 * Kκ * M ^ 2 * ε) ≤
      (ζ / 2) ^ 2 / (2 * (2 * Kκ * L ^ 8 * M ^ 2 * δ + 2 * L ^ 6 * M ^ 2 * η))) := by
  intro δ η ζ
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hKκ : 0 < Kκ := lt_of_lt_of_le zero_lt_one hKκ1
  have hε3 : ε ^ 3 ≤ ε := by
    simpa only [pow_one] using pow_le_pow_of_le_one hε_pos.le hε1 (by norm_num : 1 ≤ 3)
  have hδ_le : δ ≤ ε ^ 3 := pow_le_pow_of_le_one hε_pos.le hε1 (by norm_num : 3 ≤ 9)
  constructor
  · have hsimp : η ^ 2 / (32 * Kκ * L ^ 4 * M ^ 2 * δ) =
        9 / (32768 * Kκ * M ^ 2 * ε ^ 3) := by dsimp only [η, δ]; field_simp; ring
    rw [hsimp, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpos : 0 ≤ Kκ * M ^ 2 * ε := by positivity
    have := mul_le_mul_of_nonneg_left hε3 (by positivity : 0 ≤ 32768 * Kκ * M ^ 2)
    linarith
  · have hR_le : 2 * Kκ * L ^ 8 * M ^ 2 * δ + 2 * L ^ 6 * M ^ 2 * η ≤
        3 * Kκ * L ^ 8 * M ^ 2 * ε ^ 3 := by
      have h1' : 2 * Kκ * L ^ 8 * M ^ 2 * δ ≤ 2 * Kκ * L ^ 8 * M ^ 2 * ε ^ 3 :=
        mul_le_mul_of_nonneg_left hδ_le (by positivity)
      have h2' : 2 * L ^ 6 * M ^ 2 * η = (3 / 16 : ℝ) * L ^ 8 * M ^ 2 * ε ^ 3 := by
        dsimp only [η]; ring
      have h3' : (3 / 16 : ℝ) * L ^ 8 * M ^ 2 * ε ^ 3 ≤ Kκ * L ^ 8 * M ^ 2 * ε ^ 3 := by
        have hpos3 : 0 ≤ L ^ 8 * M ^ 2 * ε ^ 3 := by positivity
        have hkm : L ^ 8 * M ^ 2 * ε ^ 3 ≤ Kκ * (L ^ 8 * M ^ 2 * ε ^ 3) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hKκ1 hpos3
        linarith
      linarith
    have hdiv : (ζ / 2) ^ 2 / (2 * (3 * Kκ * L ^ 8 * M ^ 2 * ε ^ 3)) ≤
        (ζ / 2) ^ 2 / (2 * (2 * Kκ * L ^ 8 * M ^ 2 * δ + 2 * L ^ 6 * M ^ 2 * η)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have hsimp : (ζ / 2) ^ 2 / (2 * (3 * Kκ * L ^ 8 * M ^ 2 * ε ^ 3)) =
        27 / (2097152 * Kκ * M ^ 2 * ε) := by dsimp only [ζ]; field_simp; ring
    rw [hsimp] at hdiv
    have hnum : 1 / (100000 * Kκ * M ^ 2 * ε) ≤ 27 / (2097152 * Kκ * M ^ 2 * ε) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ Kκ * M ^ 2 * ε := by positivity
      linarith
    exact hnum.trans hdiv

/-- **Combined single-step quantitative Norris lemma**: if a bounded multi-Brownian Itô process
$dY = A\,dt + \sum_k B_k\,dW^{(k)}$ with $dA = \alpha\,dt + \sum_k \beta_k\,dW^{(k)}$ has small
$L^2$-energy $\int_a^b Y^2 \le \varepsilon^9$, then the combined drift+diffusion energy on the
middle half $[a', b']$ exceeds $\varepsilon$ with probability at most
$4 \exp(-c_{\mathrm{step}} / \varepsilon)$, uniformly for all $\varepsilon \in (0, \varepsilon_0]$.
-/
theorem norris_step_combined
    {Y A α : ℝ≥0 → MultiWienerSpace κ → ℝ} {Y_init A_init : MultiWienerSpace κ → ℝ}
    {B β : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hY : IsBoundedMultiItoProcess Y Y_init A B)
    (hA : IsBoundedMultiItoProcess A A_init α β)
    {a b : ℝ≥0} (hab : a < b) {M : ℝ} (hM1 : 1 ≤ M)
    (hYb : ∀ s ≤ b, ∀ ω, |Y s ω| ≤ M)
    (hAb : ∀ s ≤ b, ∀ ω, |A s ω| ≤ M)
    (hBb : ∀ k s, s ≤ b → ∀ ω, |B k s ω| ≤ M)
    (hαb : ∀ s ≤ b, ∀ ω, |α s ω| ≤ M)
    (hβb : ∀ k s, s ≤ b → ∀ ω, |β k s ω| ≤ M)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤ min 1 (((b : ℝ) - a) /
      (65536 * ((Fintype.card κ : ℝ) + 1) ^ 2 * M ^ 2 * (2 + ((b : ℝ) - a)) ^ 2))) :
    let Kκ : ℝ := (Fintype.card κ : ℝ) + 1
    multiWienerMeasure κ {ω |
      (∫ s in Set.Ioc a b, (Y s ω) ^ 2 ∂nnvolume) ≤ ε ^ 9 ∧
      ε < ∫ s in Set.Ioc (midLeft a b) (midRight a b),
        ((A s ω) ^ 2 + ∑ k : κ, (B k s ω) ^ 2) ∂nnvolume} ≤
      ENNReal.ofReal (4 * Real.exp (-(1 / (100000 * Kκ * M ^ 2 * ε)))) := by
  intro Kκ
  set L : ℝ := (b : ℝ) - a
  have hL : 0 < L := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hKκ1 : 1 ≤ Kκ := by dsimp only [Kκ]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card κ)]
  have hε1 : ε ≤ 1 := hε_le.trans (min_le_left _ _)
  have hε_frac : ε ≤ L / (65536 * Kκ ^ 2 * M ^ 2 * (2 + L) ^ 2) :=
    hε_le.trans (min_le_right _ _)
  have hε_mul : 65536 * Kκ ^ 2 * M ^ 2 * (2 + L) ^ 2 * ε ≤ L := by
    have hden : 0 < 65536 * Kκ ^ 2 * M ^ 2 * (2 + L) ^ 2 := by positivity
    have := (le_div_iff₀ hden).mp hε_frac
    linarith
  set δ : ℝ := ε ^ 9
  set η : ℝ := (3 / 32 : ℝ) * L ^ 2 * ε ^ 3
  set ζ : ℝ := (9 / 512 : ℝ) * L ^ 4 * ε
  have hδ : 0 < δ := by positivity
  have hη : 0 < η := by positivity
  have hζ : 0 < ζ := by positivity
  have hpow_le_one {n : ℕ} (hn : 1 ≤ n) : ε ^ n ≤ ε := by
    simpa only [pow_one] using pow_le_pow_of_le_one hε_pos.le hε1 hn
  obtain ⟨hcond_diff, hcond_drift⟩ := norris_arith_conds hL hKκ1 hM1 hε_pos hε1 hε_mul
  have h1 := norris_step_diff hY hab hM1 hYb hAb hBb hδ hη hcond_diff
  have h2 := norris_step_drift hY hA hab hM1 hYb hAb hBb hαb hβb hδ hη hζ hcond_drift
  obtain ⟨hexp1, hexp2⟩ := norris_arith_exps hL hKκ1 hM1 hε_pos hε1
  -- Set inclusion into E_diff ∪ E_drift
  let E_diff := {ω | (∫ s in Set.Ioc a b, (Y s ω) ^ 2 ∂nnvolume) ≤ δ ∧
      η ≤ ∫ s in Set.Ioc a b, bumpPoly a b (s : ℝ) * (∑ k : κ, (B k s ω) ^ 2) ∂nnvolume}
  let E_drift := {ω | (∫ s in Set.Ioc a b, (Y s ω) ^ 2 ∂nnvolume) ≤ δ ∧
      (∫ s in Set.Ioc a b, bumpPoly a b (s : ℝ) * (∑ k : κ, (B k s ω) ^ 2) ∂nnvolume) ≤ η ∧
      ζ ≤ ∫ s in Set.Ioc a b, (bumpPoly a b (s : ℝ)) ^ 2 * (A s ω) ^ 2 ∂nnvolume}
  have hunion : {ω | (∫ s in Set.Ioc a b, (Y s ω) ^ 2 ∂nnvolume) ≤ ε ^ 9 ∧
      ε < ∫ s in Set.Ioc (midLeft a b) (midRight a b),
        ((A s ω) ^ 2 + ∑ k : κ, (B k s ω) ^ 2) ∂nnvolume} ⊆ E_diff ∪ E_drift := by
    intro ω ⟨hYδ, hgt⟩
    by_cases hB : η ≤ ∫ s in Set.Ioc a b, bumpPoly a b (s : ℝ) * (∑ k : κ, (B k s ω) ^ 2) ∂nnvolume
    · exact Or.inl ⟨hYδ, hB⟩
    · right
      push Not at hB
      refine ⟨hYδ, hB.le, ?_⟩
      by_contra hA_lt
      push Not at hA_lt
      have hmA := measurable_eval_of_isStronglyPredictable hY.isStronglyPredictable_drift ω
      have hmB (k : κ) :=
        measurable_eval_of_isStronglyPredictable (hY.isStronglyPredictable_diff k) ω
      have hm_phi : Measurable (fun s : ℝ≥0 ↦ bumpPoly a b (s : ℝ)) := by unfold bumpPoly; fun_prop
      have hiA2 : IntegrableOn (fun s ↦ (A s ω) ^ 2) (Set.Ioc (midLeft a b) (midRight a b))
          nnvolume :=
        integrableOn_Ioc_of_meas_bound (hmA.pow_const 2) (M := M ^ 2) fun s hs ↦ by
          rw [abs_sq]; exact sq_le_sq.mpr ((hAb s (hs.trans (midRight_le_right a b)) ω).trans
            (le_abs_self M))
      have hiB2 : IntegrableOn (fun s ↦ ∑ k : κ, (B k s ω) ^ 2)
          (Set.Ioc (midLeft a b) (midRight a b)) nnvolume :=
        integrableOn_Ioc_of_meas_bound
          (Finset.measurable_sum Finset.univ fun k _ ↦ (hmB k).pow_const 2)
          (M := (Fintype.card κ : ℝ) * M ^ 2) fun s hs ↦ by
            rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
            calc ∑ k : κ, (B k s ω) ^ 2
                ≤ ∑ _k : κ, M ^ 2 := Finset.sum_le_sum fun k _ ↦
                  sq_le_sq.mpr ((hBb k s (hs.trans (midRight_le_right a b)) ω).trans
                    (le_abs_self M))
              _ = (Fintype.card κ : ℝ) * M ^ 2 := by simp
      have hsub_mid : Set.Ioc (midLeft a b) (midRight a b) ⊆ Set.Ioc a b :=
        Set.Ioc_subset_Ioc (left_le_midLeft a b) (midRight_le_right a b)
      have hi_phiB_ab : IntegrableOn
          (fun s : ℝ≥0 ↦ bumpPoly a b (s : ℝ) * ∑ k : κ, (B k s ω) ^ 2) (Set.Ioc a b) nnvolume :=
        integrableOn_Ioc_of_meas_bound
          (f := fun s : ℝ≥0 ↦ bumpPoly a b (s : ℝ) * ∑ k : κ, (B k s ω) ^ 2)
          (hm_phi.mul (Finset.measurable_sum Finset.univ fun k _ ↦ (hmB k).pow_const 2))
          (M := (b : ℝ) ^ 2 * (Fintype.card κ : ℝ) * M ^ 2) fun s hs ↦ by
            rw [abs_mul]
            have hsum : |∑ k : κ, (B k s ω) ^ 2| ≤ (Fintype.card κ : ℝ) * M ^ 2 := by
              rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
              calc ∑ k : κ, (B k s ω) ^ 2
                  ≤ ∑ _k : κ, M ^ 2 := Finset.sum_le_sum fun k _ ↦
                    sq_le_sq.mpr ((hBb k s hs ω).trans (le_abs_self M))
                _ = (Fintype.card κ : ℝ) * M ^ 2 := by simp
            calc |bumpPoly a b (s : ℝ)| * |∑ k : κ, (B k s ω) ^ 2|
                ≤ (b : ℝ) ^ 2 * ((Fintype.card κ : ℝ) * M ^ 2) :=
                  mul_le_mul (abs_bumpPoly_le_sq_right hab.le s.coe_nonneg
                    (NNReal.coe_le_coe.mpr hs)) hsum (abs_nonneg _) (sq_nonneg _)
              _ = (b : ℝ) ^ 2 * (Fintype.card κ : ℝ) * M ^ 2 := by ring
      have hi_phi2A_ab : IntegrableOn
          (fun s : ℝ≥0 ↦ (bumpPoly a b (s : ℝ)) ^ 2 * (A s ω) ^ 2) (Set.Ioc a b) nnvolume :=
        integrableOn_Ioc_of_meas_bound
          (f := fun s : ℝ≥0 ↦ (bumpPoly a b (s : ℝ)) ^ 2 * (A s ω) ^ 2)
          ((hm_phi.pow_const 2).mul (hmA.pow_const 2))
          (M := (b : ℝ) ^ 4 * M ^ 2) fun s hs ↦ by
            rw [abs_mul, abs_sq, abs_sq]
            have h1 := abs_bumpPoly_le_sq_right hab.le s.coe_nonneg (NNReal.coe_le_coe.mpr hs)
            have h2 := sq_le_sq.mpr (h1.trans (le_abs_self ((b : ℝ) ^ 2)))
            exact mul_le_mul (by nlinarith)
              (sq_le_sq.mpr ((hAb s hs ω).trans (le_abs_self M))) (sq_nonneg _) (by positivity)
      have hB_mid : ∫ s in Set.Ioc (midLeft a b) (midRight a b),
          ∑ k : κ, (B k s ω) ^ 2 ∂nnvolume ≤ ε / 2 := by
        have hstep1 : (3 / 16 : ℝ) * L ^ 2 *
            ∫ s in Set.Ioc (midLeft a b) (midRight a b), ∑ k : κ, (B k s ω) ^ 2 ∂nnvolume ≤ η := by
          rw [← integral_const_mul]
          refine (setIntegral_mono_on (hiB2.const_mul _) (hi_phiB_ab.mono_set hsub_mid)
            measurableSet_Ioc fun s hs ↦ ?_).trans ?_
          · exact mul_le_mul_of_nonneg_right
              (bumpPoly_ge_on_mid hab.le (NNReal.coe_le_coe.mpr hs.1.le)
                (NNReal.coe_le_coe.mpr hs.2))
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          · exact (setIntegral_mono_set hi_phiB_ab
              (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
                mul_nonneg (bumpPoly_nonneg (NNReal.coe_le_coe.mpr hs.1.le)
                  (NNReal.coe_le_coe.mpr hs.2)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
              hsub_mid.eventuallySubset).trans hB.le
        have hε3 : ε ^ 3 ≤ ε := hpow_le_one (by norm_num)
        have hpos : 0 < (3 / 16 : ℝ) * L ^ 2 := by positivity
        have hle_half : (3 / 16 : ℝ) * L ^ 2 *
            (∫ s in Set.Ioc (midLeft a b) (midRight a b), ∑ k : κ, (B k s ω) ^ 2 ∂nnvolume) ≤
            (3 / 16 : ℝ) * L ^ 2 * (ε / 2) := by
          dsimp only [η] at hstep1
          have := mul_le_mul_of_nonneg_left hε3 (by positivity : 0 ≤ (3 / 32 : ℝ) * L ^ 2)
          linarith
        exact le_of_mul_le_mul_left hle_half hpos
      have hA_mid : ∫ s in Set.Ioc (midLeft a b) (midRight a b), (A s ω) ^ 2 ∂nnvolume ≤
          ε / 2 := by
        have hstep1 : (9 / 256 : ℝ) * L ^ 4 *
            ∫ s in Set.Ioc (midLeft a b) (midRight a b), (A s ω) ^ 2 ∂nnvolume ≤ ζ := by
          rw [← integral_const_mul]
          refine (setIntegral_mono_on (hiA2.const_mul _) (hi_phi2A_ab.mono_set hsub_mid)
            measurableSet_Ioc fun s hs ↦ ?_).trans ?_
          · exact mul_le_mul_of_nonneg_right
              (bumpPoly_sq_ge_on_mid hab.le (NNReal.coe_le_coe.mpr hs.1.le)
                (NNReal.coe_le_coe.mpr hs.2)) (sq_nonneg _)
          · exact (setIntegral_mono_set hi_phi2A_ab
              (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ by positivity)
              hsub_mid.eventuallySubset).trans hA_lt.le
        have hpos : 0 < (9 / 256 : ℝ) * L ^ 4 := by positivity
        have hle_half : (9 / 256 : ℝ) * L ^ 4 *
            (∫ s in Set.Ioc (midLeft a b) (midRight a b), (A s ω) ^ 2 ∂nnvolume) ≤
            (9 / 256 : ℝ) * L ^ 4 * (ε / 2) := by dsimp only [ζ] at hstep1; linarith
        exact le_of_mul_le_mul_left hle_half hpos
      rw [integral_add hiA2 hiB2] at hgt
      linarith
  calc multiWienerMeasure κ {ω | (∫ s in Set.Ioc a b, (Y s ω) ^ 2 ∂nnvolume) ≤ ε ^ 9 ∧
        ε < ∫ s in Set.Ioc (midLeft a b) (midRight a b),
          ((A s ω) ^ 2 + ∑ k : κ, (B k s ω) ^ 2) ∂nnvolume}
      ≤ multiWienerMeasure κ E_diff + multiWienerMeasure κ E_drift :=
        (measure_mono hunion).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (2 * Real.exp (-(η ^ 2 / (32 * Kκ * L ^ 4 * M ^ 2 * δ)))) +
        ENNReal.ofReal (2 * Real.exp (-((ζ / 2) ^ 2 /
          (2 * (2 * Kκ * L ^ 8 * M ^ 2 * δ + 2 * L ^ 6 * M ^ 2 * η))))) := add_le_add h1 h2
    _ ≤ ENNReal.ofReal (2 * Real.exp (-(1 / (100000 * Kκ * M ^ 2 * ε)))) +
        ENNReal.ofReal (2 * Real.exp (-(1 / (100000 * Kκ * M ^ 2 * ε)))) :=
        add_le_add
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (neg_le_neg hexp1)) (by norm_num)))
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (neg_le_neg hexp2)) (by norm_num)))
    _ = ENNReal.ofReal (4 * Real.exp (-(1 / (100000 * Kκ * M ^ 2 * ε)))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

end SingleStepNorris

end ProbabilityTheory
