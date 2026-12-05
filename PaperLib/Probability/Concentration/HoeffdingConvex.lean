module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Moments.Basic

/-!
# Hoeffding's Convex Bernoulli Comparison for Independent Bounded Sums

This module proves Hoeffding's convex comparison inequalities for finite sums of mutually
independent `[0, 1]`-valued random variables under standard Lean axioms, comparing
`∫ ω, g (∑ i ∈ s, X i ω) ∂μ` against the real-cast binomial law `Bin(ℝ, s.card, p)`.

## Main declarations

- `ProbabilityTheory.convexOn_Icc_zero_one_le`,
  `ProbabilityTheory.integral_convexOn_Icc_zero_one_le`,
  `ProbabilityTheory.integral_convexOn_Icc_zero_one_le_of_continuousOn`.
- `ProbabilityTheory.iIndepFun.integral_sum_le_integral_binomial_of_convexOn_eq`,
  `ProbabilityTheory.iIndepFun.integral_sum_le_integral_binomial_of_convex_eq`,
  `ProbabilityTheory.iIndepFun.integral_sum_le_integral_binomial_of_convexOn`,
  `ProbabilityTheory.iIndepFun.integral_sum_le_integral_binomial_of_convex`,
  `ProbabilityTheory.exists_nontrivial_hoeffdingConvex_witness`.
-/

public section

open Filter MeasureTheory Real Set
open scoped ProbabilityTheory unitInterval NNReal ENNReal

namespace ProbabilityTheory

/-! ### Unit-interval chord convexity and clamped integrability helpers -/

/-- **Chord inequality on `[0, 1]`**: every `g : ℝ → ℝ` convex on `Set.Icc 0 1` is bounded above
on `Set.Icc 0 1` by `(1 - x) * g 0 + x * g 1`. -/
theorem convexOn_Icc_zero_one_le {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : g x ≤ (1 - x) * g 0 + x * g 1 := by
  have hcomb : (1 - x) * (0 : ℝ) + x * (1 : ℝ) = x := by ring
  simpa [smul_eq_mul, hcomb] using
    hg.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (sub_nonneg.mpr hx.2) hx.1 (by ring)

private def clampIcc (b x : ℝ) : ℝ := max 0 (min b x)

private lemma clampIcc_mem {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : clampIcc b x ∈ Set.Icc 0 b :=
  ⟨le_max_left _ _, max_le hb (min_le_left _ _)⟩

private lemma clampIcc_eq_of_mem {b x : ℝ} (hx : x ∈ Set.Icc 0 b) : clampIcc b x = x := by
  simp [clampIcc, min_eq_right hx.2, max_eq_right hx.1]

private lemma continuous_clampIcc (b : ℝ) : Continuous (clampIcc b) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma continuous_and_bounded_comp_clampIcc {b : ℝ} (hb : 0 ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 b)) :
    Continuous (fun x ↦ g (clampIcc b x)) ∧ ∃ C : ℝ, ∀ x : ℝ, ‖g (clampIcc b x)‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact ⟨hg.comp_continuous (continuous_clampIcc b) (clampIcc_mem hb), C,
    fun x ↦ hC (clampIcc b x) (clampIcc_mem hb x)⟩

private lemma integrable_comp_of_continuousOn_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {b : ℝ} (hb : 0 ≤ b) {X : Ω → ℝ} (hMeas : AEMeasurable X μ)
    (hBdd : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) b) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 b)) :
    Integrable (fun ω ↦ g (X ω)) μ := by
  obtain ⟨hcont, C, hC⟩ := continuous_and_bounded_comp_clampIcc hb hg
  exact (Integrable.of_bound (hcont.measurable.comp_aemeasurable hMeas).aestronglyMeasurable C
    (Eventually.of_forall fun ω ↦ hC (X ω))).congr
    (hBdd.mono fun _ hω ↦ congrArg g (clampIcc_eq_of_mem hω))

/-- **Single-variable chord convexity bound on `[0, 1]`** for integrable `g ∘ X`. -/
theorem integral_convexOn_Icc_zero_one_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hMeas : AEMeasurable X μ)
    (hBdd : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) {g : ℝ → ℝ}
    (hg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g) (hg_int : Integrable (fun ω ↦ g (X ω)) μ) :
    ∫ ω, g (X ω) ∂μ ≤ (1 - ∫ ω, X ω ∂μ) * g 0 + (∫ ω, X ω ∂μ) * g 1 := by
  have hX : Integrable X μ := Integrable.of_mem_Icc 0 1 hMeas hBdd
  have h1X : Integrable (fun ω ↦ 1 - X ω) μ := (integrable_const 1).sub hX
  refine (integral_mono_ae hg_int (Integrable.add (h1X.mul_const _) (hX.mul_const _))
    (hBdd.mono fun _ hω ↦ convexOn_Icc_zero_one_le hg_conv hω)).trans_eq ?_
  dsimp only [Pi.add_apply]
  rw [integral_add (h1X.mul_const _) (hX.mul_const _), integral_mul_const, integral_mul_const,
    integral_sub (integrable_const 1) hX]; simp

/-- **Single-variable chord convexity bound** for continuous convex functions on `[0, 1]`. -/
theorem integral_convexOn_Icc_zero_one_le_of_continuousOn {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hMeas : AEMeasurable X μ)
    (hBdd : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) {g : ℝ → ℝ}
    (hg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g) (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    ∫ ω, g (X ω) ∂μ ≤ (1 - ∫ ω, X ω ∂μ) * g 0 + (∫ ω, X ω ∂μ) * g 1 :=
  integral_convexOn_Icc_zero_one_le hMeas hBdd hg_conv
    (integrable_comp_of_continuousOn_Icc zero_le_one hMeas hBdd hg_cont)

/-! ### Heterogeneous Bernoulli multilinear functional and extremal equalization -/

private noncomputable def bernoulliSumFunctional {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ℝ → ℝ) (w : ι → ℝ) : ℝ :=
  ∑ A ∈ s.powerset, (∏ i ∈ A, w i) * (∏ i ∈ s \ A, (1 - w i)) * g (A.card : ℝ)

private lemma bernoulliSumFunctional_empty {ι : Type*} [DecidableEq ι] (g : ℝ → ℝ) (w : ι → ℝ) :
    bernoulliSumFunctional (∅ : Finset ι) g w = g 0 := by simp [bernoulliSumFunctional]

private lemma bernoulliSumFunctional_congr {ι : Type*} [DecidableEq ι] {s : Finset ι} (g : ℝ → ℝ)
    {w₁ w₂ : ι → ℝ} (hw : ∀ i ∈ s, w₁ i = w₂ i) :
    bernoulliSumFunctional s g w₁ = bernoulliSumFunctional s g w₂ := by
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAs : A ⊆ s := Finset.mem_powerset.mp hA
  congr 2
  · exact Finset.prod_congr rfl fun i hi ↦ hw i (hAs hi)
  · exact Finset.prod_congr rfl fun i hi ↦ by rw [hw i (Finset.sdiff_subset hi)]

private lemma bernoulliSumFunctional_insert {ι : Type*} [DecidableEq ι] {a : ι} {t : Finset ι}
    (hat : a ∉ t) (g : ℝ → ℝ) (w : ι → ℝ) :
    bernoulliSumFunctional (insert a t) g w =
      (1 - w a) * bernoulliSumFunctional t g w +
        w a * bernoulliSumFunctional t (fun y ↦ g (1 + y)) w := by
  unfold bernoulliSumFunctional; rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    · have h0 : ∑ A ∈ t.powerset,
          (∏ i ∈ A, w i) * (∏ i ∈ insert a t \ A, (1 - w i)) * g (A.card : ℝ) =
          (1 - w a) * ∑ A ∈ t.powerset,
            (∏ i ∈ A, w i) * (∏ i ∈ t \ A, (1 - w i)) * g (A.card : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A hA ↦ ?_
        have haA : a ∉ A := fun h ↦ hat (Finset.mem_powerset.mp hA h)
        rw [show insert a t \ A = insert a (t \ A) by
          ext x; by_cases hx : x = a <;> simp [hx, hat, haA],
          Finset.prod_insert (by simp [hat])]; ring
      have h1 : ∑ A ∈ t.powerset,
          (∏ i ∈ insert a A, w i) * (∏ i ∈ insert a t \ insert a A, (1 - w i)) *
            g ((insert a A).card : ℝ) =
          w a * ∑ A ∈ t.powerset,
            (∏ i ∈ A, w i) * (∏ i ∈ t \ A, (1 - w i)) * g (1 + (A.card : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A hA ↦ ?_
        have haA : a ∉ A := fun h ↦ hat (Finset.mem_powerset.mp hA h)
        rw [Finset.prod_insert haA, show insert a t \ insert a A = t \ A by
          ext x; by_cases hx : x = a <;> simp [hx, hat, haA],
          Finset.card_insert_of_notMem haA, Nat.cast_add, Nat.cast_one, add_comm (A.card : ℝ) 1]
        ring
      rw [h0, h1]
    · intro A hA B hB hAB
      have haA : a ∉ A := fun h ↦ hat (Finset.mem_powerset.mp hA h)
      have haB : a ∉ B := fun h ↦ hat (Finset.mem_powerset.mp hB h)
      have h1 : (insert a A).erase a = (insert a B).erase a := by rw [hAB]
      rwa [Finset.erase_insert haA, Finset.erase_insert haB] at h1
  · rw [Finset.disjoint_left]; intro C hC1 hC2
    rcases Finset.mem_image.mp hC2 with ⟨A, _, rfl⟩
    exact hat (Finset.mem_powerset.mp hC1 (Finset.mem_insert_self a A))

private lemma bernoulliSumFunctional_add {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g₁ g₂ : ℝ → ℝ) (w : ι → ℝ) : bernoulliSumFunctional s (fun x ↦ g₁ x + g₂ x) w =
      bernoulliSumFunctional s g₁ w + bernoulliSumFunctional s g₂ w := by
  simp only [bernoulliSumFunctional, mul_add, Finset.sum_add_distrib]

private lemma bernoulliSumFunctional_const_mul {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (c : ℝ) (g : ℝ → ℝ) (w : ι → ℝ) :
    bernoulliSumFunctional s (fun x ↦ c * g x) w = c * bernoulliSumFunctional s g w := by
  unfold bernoulliSumFunctional; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma bernoulliSumFunctional_const {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (c : ℝ) (w : ι → ℝ) : bernoulliSumFunctional s (fun _ ↦ c) w = c := by
  induction s using Finset.cons_induction with
  | empty => simp [bernoulliSumFunctional_empty]
  | cons a t hat ih => rw [Finset.cons_eq_insert, bernoulliSumFunctional_insert hat, ih]; ring

private lemma bernoulliSumFunctional_mono_fun {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {g₁ g₂ : ℝ → ℝ} {w : ι → ℝ} (hw : ∀ i ∈ s, w i ∈ Set.Icc (0 : ℝ) 1)
    (hg : ∀ k ≤ s.card, g₁ (k : ℝ) ≤ g₂ (k : ℝ)) :
    bernoulliSumFunctional s g₁ w ≤ bernoulliSumFunctional s g₂ w := by
  refine Finset.sum_le_sum fun A hA ↦ ?_
  have hAs : A ⊆ s := Finset.mem_powerset.mp hA
  exact mul_le_mul_of_nonneg_left (hg A.card (Finset.card_le_card hAs))
    (mul_nonneg (Finset.prod_nonneg fun i hi ↦ (hw i (hAs hi)).1)
      (Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hw i (Finset.sdiff_subset hi)).2))

private lemma bernoulliSumFunctional_mono_weights {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {g : ℝ → ℝ} {w w' : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ w' i ∧ w' i ≤ 1)
    (hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) (s.card : ℝ))) :
    bernoulliSumFunctional s g w ≤ bernoulliSumFunctional s g w' := by
  induction s using Finset.cons_induction generalizing g with
  | empty => simp [bernoulliSumFunctional_empty]
  | cons a t hat ih =>
    have hcard : ((Finset.cons a t hat).card : ℝ) = (t.card : ℝ) + 1 := by
      simp [Finset.card_insert_of_notMem hat]
    have hg0_mono : MonotoneOn g (Set.Icc (0 : ℝ) (t.card : ℝ)) :=
      hg_mono.mono (Set.Icc_subset_Icc_right (by linarith))
    have hg1_mono : MonotoneOn (fun y ↦ g (1 + y)) (Set.Icc (0 : ℝ) (t.card : ℝ)) :=
      fun x hx y hy hxy ↦ hg_mono ⟨by linarith [hx.1], by linarith [hx.2]⟩
        ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)
    have hwt : ∀ i ∈ t, 0 ≤ w i ∧ w i ≤ w' i ∧ w' i ≤ 1 :=
      fun i hi ↦ hw i (Finset.mem_cons_of_mem hi)
    have hwa := hw a (Finset.mem_cons_self a t)
    have hdiff : bernoulliSumFunctional t g w' ≤
        bernoulliSumFunctional t (fun y ↦ g (1 + y)) w' := by
      refine bernoulliSumFunctional_mono_fun
        (fun i hi ↦ ⟨(hwt i hi).1.trans (hwt i hi).2.1, (hwt i hi).2.2⟩) fun k hk ↦ ?_
      have hk_le : (k : ℝ) ≤ (t.card : ℝ) := by exact_mod_cast hk
      exact hg_mono ⟨Nat.cast_nonneg k, by linarith⟩ ⟨by positivity, by linarith⟩ (by linarith)
    rw [Finset.cons_eq_insert, bernoulliSumFunctional_insert hat,
      bernoulliSumFunctional_insert hat]
    have h1w : 0 ≤ 1 - w a := by linarith [hwa.2.1, hwa.2.2]
    linarith [add_le_add (mul_le_mul_of_nonneg_left (ih hwt hg0_mono) h1w)
      (mul_le_mul_of_nonneg_left (ih hwt hg1_mono) hwa.1),
      mul_nonneg (sub_nonneg.mpr hwa.2.1) (sub_nonneg.mpr hdiff)]

private lemma second_diff_nonneg_of_convexOn {N : ℝ} {g : ℝ → ℝ}
    (hg : ConvexOn ℝ (Set.Icc 0 N) g) {y : ℝ} (hy0 : 0 ≤ y) (hy2 : 2 + y ≤ N) :
    0 ≤ g (2 + y) - 2 * g (1 + y) + g y := by
  have hmid : (1 / 2 : ℝ) * y + (1 / 2 : ℝ) * (2 + y) = 1 + y := by ring
  have h := hg.2 ⟨hy0, by linarith⟩ ⟨by linarith, hy2⟩
    ((by norm_num) : (0 : ℝ) ≤ 1 / 2) ((by norm_num) : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, hmid] at h; linarith

private lemma bernoulliSumFunctional_pair_avg {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) {g : ℝ → ℝ}
    (hg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) (s.card : ℝ)) g) {ε : ℝ}
    {w : ι → ℝ} (hw : ∀ i ∈ s, w i ∈ Set.Icc (0 : ℝ) 1) :
    bernoulliSumFunctional s (fun x ↦ g x + ε * x ^ 2) w + ε * (w a - w b) ^ 2 / 2 ≤
      bernoulliSumFunctional s (fun x ↦ g x + ε * x ^ 2)
        (fun i ↦ if i = a ∨ i = b then (w a + w b) / 2 else w i) := by
  let gε : ℝ → ℝ := fun x ↦ g x + ε * x ^ 2
  let mid : ℝ := (w a + w b) / 2
  let w' : ι → ℝ := fun i ↦ if i = a ∨ i = b then mid else w i
  let r : Finset ι := (s.erase a).erase b
  have har : a ∉ r := by simp [r, hab]
  have hbr : b ∉ r := Finset.notMem_erase b (s.erase a)
  have hs_eq : s = insert a (insert b r) := by
    ext x; simp only [r, Finset.mem_insert, Finset.mem_erase]
    by_cases hxa : x = a
    · subst hxa; simp [ha]
    · by_cases hxb : x = b <;> [ (subst hxb; simp [hb]); simp [hxa, hxb] ]
  have hw_eq_r : ∀ i ∈ r, w' i = w i := fun i hi ↦ by
    simp [w', show i ≠ a from fun h ↦ har (h ▸ hi), show i ≠ b from fun h ↦ hbr (h ▸ hi)]
  let C0 := bernoulliSumFunctional r gε w
  let C1 := bernoulliSumFunctional r (fun y ↦ gε (1 + y)) w
  let C2 := bernoulliSumFunctional r (fun y ↦ gε (2 + y)) w
  have hexpand : ∀ u : ι → ℝ, (∀ i ∈ r, u i = w i) →
      bernoulliSumFunctional s gε u =
        C0 + (u a + u b) * (C1 - C0) + (u a * u b) * (C2 - 2 * C1 + C0) := by
    intro u hu
    rw [hs_eq, bernoulliSumFunctional_insert (by simp [hab, har]),
      bernoulliSumFunctional_insert hbr, bernoulliSumFunctional_insert hbr,
      bernoulliSumFunctional_congr gε hu, bernoulliSumFunctional_congr (fun y ↦ gε (1 + y)) hu,
      show (fun y : ℝ ↦ gε (1 + (1 + y))) = fun y ↦ gε (2 + y) by ext y; congr 1; ring,
      bernoulliSumFunctional_congr (fun y ↦ gε (2 + y)) hu]; ring
  have hcard_s : s.card = r.card + 2 := by
    rw [hs_eq, Finset.card_insert_of_notMem (by simp [hab, har]),
      Finset.card_insert_of_notMem hbr]
  have hcurv : 2 * ε ≤ C2 - 2 * C1 + C0 := by
    have hlin : C2 - 2 * C1 + C0 =
        bernoulliSumFunctional r (fun y ↦ gε (2 + y) - 2 * gε (1 + y) + gε y) w := by
      simp only [C0, C1, C2, bernoulliSumFunctional, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hr_sub : r ⊆ s := by
      rw [hs_eq]; exact (Finset.subset_insert b r).trans (Finset.subset_insert a _)
    have hge : bernoulliSumFunctional r (fun _ ↦ 2 * ε) w ≤
        bernoulliSumFunctional r (fun y ↦ gε (2 + y) - 2 * gε (1 + y) + gε y) w := by
      refine bernoulliSumFunctional_mono_fun (fun i hi ↦ hw i (hr_sub hi)) fun k hk ↦ ?_
      have hk2 : 2 + (k : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast (by omega : 2 + k ≤ s.card)
      dsimp only [gε]; linarith [second_diff_nonneg_of_convexOn hg_conv (Nat.cast_nonneg k) hk2,
        show (2 + (k : ℝ)) ^ 2 - 2 * (1 + (k : ℝ)) ^ 2 + (k : ℝ) ^ 2 = 2 by ring]
    rw [bernoulliSumFunctional_const] at hge; linarith
  have hprod_le : ((w a - w b) ^ 2 / 4) * (2 * ε) ≤
      (mid * mid - w a * w b) * (C2 - 2 * C1 + C0) := by
    rw [show mid * mid - w a * w b = (w a - w b) ^ 2 / 4 by dsimp [mid]; ring]
    exact mul_le_mul_of_nonneg_left hcurv (by positivity)
  change bernoulliSumFunctional s gε w + ε * (w a - w b) ^ 2 / 2 ≤ bernoulliSumFunctional s gε w'
  rw [hexpand w' hw_eq_r, show w' a = mid by simp [w'], show w' b = mid by simp [w'],
    show mid + mid = w a + w b by dsimp [mid]; ring, hexpand w (fun _ _ ↦ rfl)]; linarith

private lemma continuous_finset_sum_real {α β : Type*} [TopologicalSpace α] (t : Finset β)
    {f : β → α → ℝ} (hf : ∀ b ∈ t, Continuous (f b)) : Continuous (fun a ↦ ∑ b ∈ t, f b a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert b r hbr ih =>
    simp_rw [Finset.sum_insert hbr]
    exact (hf b (Finset.mem_insert_self b r)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma continuous_finset_prod_real {α β : Type*} [TopologicalSpace α] (t : Finset β)
    {f : β → α → ℝ} (hf : ∀ b ∈ t, Continuous (f b)) : Continuous (fun a ↦ ∏ b ∈ t, f b a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert b r hbr ih =>
    simp_rw [Finset.prod_insert hbr]
    exact (hf b (Finset.mem_insert_self b r)).mul
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma bernoulliSumFunctional_le_const_of_sum_eq {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {p : unitInterval} {g : ℝ → ℝ} (hg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) (s.card : ℝ)) g)
    {w : ι → ℝ} (hw : ∀ i ∈ s, w i ∈ Set.Icc (0 : ℝ) 1)
    (hsum : ∑ i ∈ s, w i = (s.card : ℝ) * (p : ℝ)) :
    bernoulliSumFunctional s g w ≤ bernoulliSumFunctional s g (fun _ ↦ (p : ℝ)) := by
  let extendW : (s → ℝ) → (ι → ℝ) := fun u i ↦ if hi : i ∈ s then u ⟨i, hi⟩ else 0
  let K : Set (s → ℝ) := (Set.pi Set.univ fun _ : s ↦ Set.Icc (0 : ℝ) 1) ∩
    {u : s → ℝ | ∑ i : s, u i = (s.card : ℝ) * (p : ℝ)}
  have hK_compact : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_eq (continuous_finset_sum_real _ fun i _ ↦ continuous_apply i) continuous_const)
  let uConst : s → ℝ := fun _ ↦ (p : ℝ)
  have huConst_mem : uConst ∈ K := ⟨fun _ _ ↦ ⟨p.2.1, p.2.2⟩, by simp [uConst]⟩
  have huW_mem : (fun i : s ↦ w i.1) ∈ K :=
    ⟨fun i _ ↦ hw i.1 i.2, (Finset.sum_attach s w).trans hsum⟩
  have hstep_eps : ∀ ε : ℝ, 0 < ε →
      bernoulliSumFunctional s (fun x ↦ g x + ε * x ^ 2) w ≤
        bernoulliSumFunctional s (fun x ↦ g x + ε * x ^ 2) (fun _ ↦ (p : ℝ)) := by
    intro ε hε
    let gε : ℝ → ℝ := fun x ↦ g x + ε * x ^ 2
    let Φ : (s → ℝ) → ℝ := fun u ↦ bernoulliSumFunctional s gε (extendW u)
    have hΦ_cont : Continuous Φ := by
      refine continuous_finset_sum_real _ fun A _ ↦ Continuous.mul ?_ continuous_const
      refine Continuous.mul (continuous_finset_prod_real _ fun i _ ↦ ?_)
        (continuous_finset_prod_real _ fun i _ ↦ ?_)
      · by_cases hi : i ∈ s <;> simp only [extendW, hi, ↓reduceDIte]
        · exact continuous_apply (⟨i, hi⟩ : s)
        · exact continuous_const
      · by_cases hi : i ∈ s <;> simp only [extendW, hi, ↓reduceDIte]
        · exact continuous_const.sub (continuous_apply (⟨i, hi⟩ : s))
        · exact continuous_const
    obtain ⟨uMax, huMaxK, huMax⟩ := hK_compact.exists_isMaxOn ⟨uConst, huConst_mem⟩
      hΦ_cont.continuousOn
    have huMax_const : ∀ i j : s, uMax i = uMax j := by
      intro i j; by_contra hij_val
      have hij : (i : ι) ≠ (j : ι) := fun h ↦ hij_val (by cases Subtype.ext h; rfl)
      have hij_sub : i ≠ j := fun h ↦ hij (congrArg Subtype.val h)
      have hwMax_s : ∀ k ∈ s, extendW uMax k ∈ Set.Icc (0 : ℝ) 1 := fun k hk ↦ by
        simpa [extendW, hk] using huMaxK.1 ⟨k, hk⟩ (Set.mem_univ _)
      have hpair := bernoulliSumFunctional_pair_avg (ε := ε) i.2 j.2 hij hg_conv hwMax_s
      let mid : ℝ := (uMax i + uMax j) / 2
      let uMid : s → ℝ := fun k ↦ if k = i ∨ k = j then mid else uMax k
      have huMid_mem : uMid ∈ K := by
        refine ⟨fun k _ ↦ ?_, ?_⟩
        · dsimp only [uMid]; split_ifs
          · have hi_m := huMaxK.1 i (Set.mem_univ _)
            have hj_m := huMaxK.1 j (Set.mem_univ _)
            exact ⟨by dsimp [mid]; linarith [hi_m.1, hj_m.1],
              by dsimp [mid]; linarith [hi_m.2, hj_m.2]⟩
          · exact huMaxK.1 k (Set.mem_univ _)
        · simp only [Set.mem_ofPred_eq]
          have h1 := (Finset.add_sum_erase Finset.univ uMid (Finset.mem_univ i)).symm
          have h2 := (Finset.add_sum_erase (Finset.univ.erase i) uMid
            (Finset.mem_erase.mpr ⟨hij_sub.symm, Finset.mem_univ j⟩)).symm
          have h3 := (Finset.add_sum_erase Finset.univ uMax (Finset.mem_univ i)).symm
          have h4 := (Finset.add_sum_erase (Finset.univ.erase i) uMax
            (Finset.mem_erase.mpr ⟨hij_sub.symm, Finset.mem_univ j⟩)).symm
          have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, uMid k =
              ∑ k ∈ (Finset.univ.erase i).erase j, uMax k :=
            Finset.sum_congr rfl fun k hk ↦ by
              simp [uMid, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
                (Finset.mem_erase.mp hk).1]
          have huMax_sum : ∑ k : s, uMax k = (s.card : ℝ) * (p : ℝ) := huMaxK.2
          rw [h1, h2, hrest]; simp only [uMid, true_or, or_true, ↓reduceIte, mid]
          linarith [h3, h4, huMax_sum]
      have hMid_le : Φ uMid ≤ Φ uMax := huMax huMid_mem
      have hΦ_mid : Φ uMid = bernoulliSumFunctional s gε
          (fun k ↦ if k = (i : ι) ∨ k = (j : ι) then
            (extendW uMax i + extendW uMax j) / 2 else extendW uMax k) :=
        bernoulliSumFunctional_congr gε fun k hk ↦ by
          have hor : (⟨k, hk⟩ : s) = i ∨ (⟨k, hk⟩ : s) = j ↔ k = (i : ι) ∨ k = (j : ι) := by
            simp [Subtype.ext_iff]
          simp [extendW, hk, i.2, j.2, uMid, mid, hor]
      have hne : extendW uMax i - extendW uMax j ≠ 0 := by
        simp only [extendW, i.2, j.2, ↓reduceDIte, sub_ne_zero]; exact hij_val
      have hpos : 0 < ε * (extendW uMax i - extendW uMax j) ^ 2 / 2 :=
        div_pos (mul_pos hε (sq_pos_of_ne_zero hne)) two_pos
      change Φ uMax + _ ≤ _ at hpair; rw [← hΦ_mid] at hpair; linarith
    have huMax_eq : uMax = uConst := by
      ext i
      have hconst_sum : ∑ j : s, uMax j = (s.card : ℝ) * uMax i := by
        rw [Finset.sum_congr rfl fun j _ ↦ huMax_const j i, Finset.sum_const,
          Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have hs_ne : s.Nonempty := ⟨i.1, i.2⟩
      have hcard_ne : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs_ne.card_pos.ne'
      have hsum_eq : ∑ j : s, uMax j = (s.card : ℝ) * (p : ℝ) := huMaxK.2
      exact mul_left_cancel₀ hcard_ne (hconst_sum ▸ hsum_eq)
    have hle : Φ (fun i : s ↦ w i.1) ≤ Φ uConst := huMax_eq ▸ huMax huW_mem
    dsimp only [Φ] at hle
    have hw_ext : bernoulliSumFunctional s gε (extendW fun i ↦ w ↑i) =
        bernoulliSumFunctional s gε w :=
      bernoulliSumFunctional_congr gε fun i hi ↦ by simp [extendW, hi]
    have hc_ext : bernoulliSumFunctional s gε (extendW uConst) =
        bernoulliSumFunctional s gε (fun _ ↦ (p : ℝ)) :=
      bernoulliSumFunctional_congr gε fun i hi ↦ by simp [extendW, hi, uConst]
    rwa [hw_ext, hc_ext] at hle
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let Csq : ℝ := bernoulliSumFunctional s (fun x ↦ x ^ 2) (fun _ ↦ (p : ℝ))
  have hCsq_nn : 0 ≤ Csq := by
    rw [← bernoulliSumFunctional_const s 0 (fun _ ↦ (p : ℝ))]
    exact bernoulliSumFunctional_mono_fun (fun _ _ ↦ ⟨p.2.1, p.2.2⟩) fun k _ ↦ sq_nonneg (k : ℝ)
  let ε : ℝ := δ / (Csq + 1)
  have hε_pos : 0 < ε := div_pos hδ (by linarith)
  have hstep := hstep_eps ε hε_pos
  rw [bernoulliSumFunctional_add, bernoulliSumFunctional_add,
    bernoulliSumFunctional_const_mul, bernoulliSumFunctional_const_mul] at hstep
  have hsq_w_nn : 0 ≤ bernoulliSumFunctional s (fun x ↦ x ^ 2) w := by
    rw [← bernoulliSumFunctional_const s 0 w]
    exact bernoulliSumFunctional_mono_fun hw fun k _ ↦ sq_nonneg (k : ℝ)
  have hεC : ε * Csq ≤ δ :=
    (show ε * Csq = δ * (Csq / (Csq + 1)) by dsimp [ε]; ring) ▸
      (mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) hδ.le).trans_eq
        (mul_one δ)
  have hterm_nn : 0 ≤ ε * bernoulliSumFunctional s (fun x ↦ x ^ 2) w :=
    mul_nonneg hε_pos.le hsq_w_nn
  change _ ≤ bernoulliSumFunctional s g (fun _ ↦ (p : ℝ)) + ε * Csq at hstep; linarith

private lemma bernoulliSumFunctional_const_eq_integral_binomial {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (p : unitInterval) (g : ℝ → ℝ) :
    bernoulliSumFunctional s g (fun _ ↦ (p : ℝ)) = ∫ x : ℝ, g x ∂Bin(ℝ, s.card, p) := by
  unfold bernoulliSumFunctional
  have hp_union : s.powerset = (Finset.Iic s.card).biUnion (fun k ↦ s.powersetCard k) := by
    ext A; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Iic,
      Finset.mem_powersetCard]
    exact ⟨fun h ↦ ⟨A.card, Finset.card_le_card h, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  have hp_disj : Set.PairwiseDisjoint (Finset.Iic s.card : Set ℕ) (fun k ↦ s.powersetCard k) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  rw [hp_union, Finset.sum_biUnion hp_disj, integral_map_cast_binomial]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∀ A ∈ s.powersetCard k,
      (∏ _i ∈ A, (p : ℝ)) * (∏ _i ∈ s \ A, (1 - (p : ℝ))) * g (A.card : ℝ) =
        (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (s.card - k) * g (k : ℝ) := fun A hA ↦ by
    obtain ⟨hAs, hAcard⟩ := Finset.mem_powersetCard.mp hA
    rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset hAs, hAcard]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
    smul_eq_mul]; ring

/-! ### Inductive chord domination and Hoeffding's convex Bernoulli comparison -/

namespace iIndepFun

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ}

private lemma indepFun_cons_sum [DecidableEq ι] (hIndep : iIndepFun X μ) {a : ι} {t : Finset ι}
    (hat : a ∉ t) (hMeas : ∀ i ∈ insert a t, AEMeasurable (X i) μ) :
    IndepFun (X a) (fun ω ↦ ∑ i ∈ t, X i ω) μ := by
  let Y : {j // j ∈ insert a t} → Ω → ℝ := fun j ↦ X j.1
  have hY_indep : iIndepFun Y μ := hIndep.precomp Subtype.val_injective
  have hY_meas : ∀ j, AEMeasurable (Y j) μ := fun j ↦ hMeas j.1 j.2
  let tSub : Finset {j // j ∈ insert a t} :=
    t.attach.map ⟨fun x ↦ ⟨x.1, Finset.mem_insert_of_mem x.2⟩,
      by intro x₁ x₂ h; exact Subtype.ext (Subtype.mk.inj h)⟩
  let aSub : {j // j ∈ insert a t} := ⟨a, Finset.mem_insert_self a t⟩
  have haSub : aSub ∉ tSub := by
    simp only [tSub, aSub, Finset.mem_map, Finset.mem_attach, true_and, not_exists]
    rintro ⟨x, hx⟩ hax; exact hat ((Subtype.mk.inj hax) ▸ hx)
  have h := (hY_indep.indepFun_finsetSum_of_notMem₀ hY_meas haSub).symm
  rwa [show (∑ j ∈ tSub, Y j) = fun ω ↦ ∑ i ∈ t, X i ω by
    ext ω; simp only [Finset.sum_apply, tSub, Finset.sum_map, Y]
    exact Finset.sum_attach t fun i ↦ X i ω] at h

private lemma ae_sum_mem_Icc_card {s : Finset ι}
    (hBdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂μ, (∑ i ∈ s, X i ω) ∈ Set.Icc (0 : ℝ) (s.card : ℝ) := by
  filter_upwards [(eventually_all_finset s).mpr hBdd] with ω hω
  exact ⟨Finset.sum_nonneg fun i hi ↦ (hω i hi).1,
    (Finset.sum_le_sum fun i hi ↦ (hω i hi).2).trans_eq (by simp)⟩

private lemma integral_mem_Icc_zero_one [IsProbabilityMeasure μ] {U : Ω → ℝ}
    (hMeas : AEMeasurable U μ) (hBdd : ∀ᵐ ω ∂μ, U ω ∈ Set.Icc (0 : ℝ) 1) :
    (∫ ω, U ω ∂μ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨integral_nonneg_of_ae (hBdd.mono fun _ hω ↦ hω.1),
    (integral_mono_ae (Integrable.of_mem_Icc 0 1 hMeas hBdd) (integrable_const 1)
      (hBdd.mono fun _ hω ↦ hω.2)).trans_eq (by simp)⟩

private lemma integral_sum_le_bernoulliSumFunctional [DecidableEq ι] (hIndep : iIndepFun X μ)
    {s : Finset ι} {g : ℝ → ℝ} (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) (s.card : ℝ)) g)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) (s.card : ℝ))) :
    ∫ ω, g (∑ i ∈ s, X i ω) ∂μ ≤ bernoulliSumFunctional s g (fun i ↦ ∫ ω, X i ω ∂μ) := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  induction s using Finset.cons_induction generalizing g with
  | empty => simp [bernoulliSumFunctional_empty]
  | cons a t hat ih =>
    have hMeas_ins : ∀ i ∈ insert a t, AEMeasurable (X i) μ := by
      simpa [Finset.cons_eq_insert] using hMeas
    have hBdd_t : ∀ i ∈ t, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1 :=
      fun i hi ↦ hBdd i (Finset.mem_cons_of_mem hi)
    have hMeas_t : ∀ i ∈ t, AEMeasurable (X i) μ := fun i hi ↦ hMeas i (Finset.mem_cons_of_mem hi)
    have hUa_meas : AEMeasurable (X a) μ := hMeas a (Finset.mem_cons_self a t)
    have hUa_bdd : ∀ᵐ ω ∂μ, X a ω ∈ Set.Icc (0 : ℝ) 1 := hBdd a (Finset.mem_cons_self a t)
    let S : Ω → ℝ := fun ω ↦ ∑ i ∈ t, X i ω
    have hS_meas : AEMeasurable S μ := Finset.aemeasurable_fun_sum t hMeas_t
    have hS_bdd : ∀ᵐ ω ∂μ, S ω ∈ Set.Icc (0 : ℝ) (t.card : ℝ) := ae_sum_mem_Icc_card hBdd_t
    have hindep_aS : IndepFun (X a) S μ := hIndep.indepFun_cons_sum hat hMeas_ins
    let N : ℝ := ((Finset.cons a t hat).card : ℝ)
    have hN_eq : N = (t.card : ℝ) + 1 := by simp [N, Finset.card_insert_of_notMem hat]
    obtain ⟨hg_ext_cont, C, hC⟩ :=
      continuous_and_bounded_comp_clampIcc (Nat.cast_nonneg _) hg_cont
    let gExt : ℝ → ℝ := fun z ↦ g (clampIcc N z)
    let H : ℝ × ℝ → ℝ := fun q ↦ gExt (q.1 + q.2)
    have hH_cont : Continuous H := hg_ext_cont.comp (continuous_fst.add continuous_snd)
    have : IsProbabilityMeasure (μ.map (X a)) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hUa_meas MeasurableSet.univ]; simp⟩
    have : IsProbabilityMeasure (μ.map S) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hS_meas MeasurableSet.univ]; simp⟩
    have hH_int_prod : Integrable H ((μ.map (X a)).prod (μ.map S)) :=
      Integrable.of_bound hH_cont.aestronglyMeasurable C
        (Eventually.of_forall fun q ↦ hC (q.1 + q.2))
    have hlhs_eq : ∫ ω, g (∑ i ∈ Finset.cons a t hat, X i ω) ∂μ =
        ∫ y, (∫ x, gExt (x + y) ∂(μ.map (X a))) ∂(μ.map S) := by
      have hae_eq : (fun ω ↦ g (∑ i ∈ Finset.cons a t hat, X i ω)) =ᵐ[μ]
          fun ω ↦ H (X a ω, S ω) := by
        filter_upwards [hUa_bdd, hS_bdd] with ω hωa hωS
        simp only [Finset.sum_cons, H, gExt, S]
        rw [clampIcc_eq_of_mem ⟨add_nonneg hωa.1 hωS.1, by linarith [hωa.2, hωS.2, hN_eq]⟩]
      rw [integral_congr_ae hae_eq,
        ← integral_map (hUa_meas.prodMk hS_meas) hH_cont.aestronglyMeasurable,
        hindep_aS.map_prod_eq_prod_map_map hUa_meas hS_meas, integral_prod_symm H hH_int_prod]
    let g1Ext : ℝ → ℝ := fun y ↦ gExt (1 + y)
    have hg1Ext_cont : Continuous g1Ext := hg_ext_cont.comp (continuous_const.add continuous_id)
    let ma : ℝ := ∫ ω, X a ω ∂μ
    have hma_mem : ma ∈ Set.Icc (0 : ℝ) 1 := integral_mem_Icc_zero_one hUa_meas hUa_bdd
    have hslice_le : ∀ᵐ y ∂(μ.map S),
        ∫ x, gExt (x + y) ∂(μ.map (X a)) ≤ (1 - ma) * gExt y + ma * g1Ext y := by
      filter_upwards [(ae_map_iff hS_meas isClosed_Icc.measurableSet).mpr hS_bdd] with y hy
      have hshift_cont : Continuous (fun x ↦ gExt (x + y)) :=
        hg_ext_cont.comp (continuous_id.add continuous_const)
      rw [integral_map hUa_meas (f := fun x ↦ gExt (x + y)) hshift_cont.aestronglyMeasurable]
      have hae_g : (fun ω ↦ gExt (X a ω + y)) =ᵐ[μ] fun ω ↦ g (X a ω + y) :=
        hUa_bdd.mono fun _ hω ↦ congrArg g
          (clampIcc_eq_of_mem ⟨add_nonneg hω.1 hy.1, by linarith [hω.2, hy.2, hN_eq]⟩)
      have hgy_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x ↦ g (x + y)) := by
        refine ⟨convex_Icc 0 1, fun x₁ hx₁ x₂ hx₂ u v hu hv huv ↦ ?_⟩
        have hlin : u • x₁ + v • x₂ + y = u • (x₁ + y) + v • (x₂ + y) := by
          simp only [smul_eq_mul]; linear_combination -y * huv
        dsimp only; rw [hlin]
        exact hg_conv.2 ⟨by linarith [hx₁.1, hy.1], by linarith [hx₁.2, hy.2, hN_eq]⟩
          ⟨by linarith [hx₂.1, hy.1], by linarith [hx₂.2, hy.2, hN_eq]⟩ hu hv huv
      have hgy_cont : ContinuousOn (fun x ↦ g (x + y)) (Set.Icc (0 : ℝ) 1) :=
        hg_cont.comp (continuous_id.add continuous_const).continuousOn fun _ hx ↦
          ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2, hN_eq]⟩
      rw [integral_congr_ae hae_g]
      have hcy0 : gExt y = g y :=
        congrArg g (clampIcc_eq_of_mem ⟨hy.1, by linarith [hy.2, hN_eq]⟩)
      have hcy1 : g1Ext y = g (1 + y) :=
        congrArg g (clampIcc_eq_of_mem ⟨by linarith [hy.1], by linarith [hy.2, hN_eq]⟩)
      simpa [hcy0, hcy1, ma] using
        integral_convexOn_Icc_zero_one_le_of_continuousOn hUa_meas hUa_bdd hgy_conv hgy_cont
    have hg0_int : Integrable gExt (μ.map S) :=
      Integrable.of_bound hg_ext_cont.aestronglyMeasurable C (Eventually.of_forall hC)
    have hg1_int : Integrable g1Ext (μ.map S) :=
      Integrable.of_bound hg1Ext_cont.aestronglyMeasurable C
        (Eventually.of_forall fun y ↦ hC (1 + y))
    have hae0 : (fun ω ↦ gExt (S ω)) =ᵐ[μ] fun ω ↦ g (S ω) :=
      hS_bdd.mono fun _ hω ↦ congrArg g (clampIcc_eq_of_mem ⟨hω.1, by linarith [hω.2, hN_eq]⟩)
    have hae1 : (fun ω ↦ g1Ext (S ω)) =ᵐ[μ] fun ω ↦ g (1 + S ω) :=
      hS_bdd.mono fun _ hω ↦ congrArg g
        (clampIcc_eq_of_mem ⟨by linarith [hω.1], by linarith [hω.2, hN_eq]⟩)
    have hstep1 : ∫ y, (∫ x, gExt (x + y) ∂(μ.map (X a))) ∂(μ.map S) ≤
        (1 - ma) * ∫ ω, g (S ω) ∂μ + ma * ∫ ω, g (1 + S ω) ∂μ := by
      refine (integral_mono_ae hH_int_prod.integral_prod_right
        (Integrable.add (hg0_int.const_mul _) (hg1_int.const_mul _)) hslice_le).trans_eq ?_
      dsimp only [Pi.add_apply]
      rw [integral_add (hg0_int.const_mul _) (hg1_int.const_mul _), integral_const_mul,
        integral_const_mul, integral_map hS_meas hg_ext_cont.aestronglyMeasurable,
        integral_map hS_meas hg1Ext_cont.aestronglyMeasurable, integral_congr_ae hae0,
        integral_congr_ae hae1]
    have hg0_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) (t.card : ℝ)) g :=
      hg_conv.subset (Set.Icc_subset_Icc_right (by linarith [hN_eq])) (convex_Icc _ _)
    have hg0_cont : ContinuousOn g (Set.Icc (0 : ℝ) (t.card : ℝ)) :=
      hg_cont.mono (Set.Icc_subset_Icc_right (by linarith [hN_eq]))
    have hg1_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) (t.card : ℝ)) (fun y ↦ g (1 + y)) := by
      refine ⟨convex_Icc _ _, fun x hx y hy u v hu hv huv ↦ ?_⟩
      have hlin : 1 + (u • x + v • y) = u • (1 + x) + v • (1 + y) := by
        simp only [smul_eq_mul]; linarith
      dsimp only; rw [hlin]
      exact hg_conv.2 ⟨by linarith [hx.1], by linarith [hx.2, hN_eq]⟩
        ⟨by linarith [hy.1], by linarith [hy.2, hN_eq]⟩ hu hv huv
    have hg1_cont : ContinuousOn (fun y ↦ g (1 + y)) (Set.Icc (0 : ℝ) (t.card : ℝ)) :=
      hg_cont.comp (continuous_const.add continuous_id).continuousOn fun _ hy ↦
        ⟨by linarith [hy.1], by linarith [hy.2, hN_eq]⟩
    rw [hlhs_eq, Finset.cons_eq_insert, bernoulliSumFunctional_insert hat]
    exact hstep1.trans (add_le_add
      (mul_le_mul_of_nonneg_left (ih hMeas_t hBdd_t hg0_conv hg0_cont) (sub_nonneg.mpr hma_mem.2))
      (mul_le_mul_of_nonneg_left (ih hMeas_t hBdd_t hg1_conv hg1_cont) hma_mem.1))

/-- **Hoeffding's exact-mean convex Bernoulli comparison on `[0, s.card]`**: if `(X i)` is
mutually independent with `X i ω ∈ [0, 1]` a.e. and `∑ i ∈ s, ∫ ω, X i ω ∂μ = s.card * p`, then
`∫ ω, g (∑ i ∈ s, X i ω) ∂μ ≤ ∫ x : ℝ, g x ∂Bin(ℝ, s.card, p)`. -/
theorem integral_sum_le_integral_binomial_of_convexOn_eq (hIndep : iIndepFun X μ)
    {s : Finset ι} {p : unitInterval} {g : ℝ → ℝ} (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∑ i ∈ s, ∫ ω, X i ω ∂μ = (s.card : ℝ) * (p : ℝ))
    (hg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) (s.card : ℝ)) g)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) (s.card : ℝ))) :
    ∫ ω, g (∑ i ∈ s, X i ω) ∂μ ≤ ∫ x : ℝ, g x ∂Bin(ℝ, s.card, p) := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  classical
  exact (hIndep.integral_sum_le_bernoulliSumFunctional hMeas hBdd hg_conv hg_cont).trans
    ((bernoulliSumFunctional_le_const_of_sum_eq hg_conv
      (fun i hi ↦ integral_mem_Icc_zero_one (hMeas i hi) (hBdd i hi)) hmean).trans_eq
      (bernoulliSumFunctional_const_eq_integral_binomial s p g))

/-- **Hoeffding's exact-mean convex Bernoulli comparison on `ℝ`**. -/
theorem integral_sum_le_integral_binomial_of_convex_eq (hIndep : iIndepFun X μ)
    {s : Finset ι} {p : unitInterval} {g : ℝ → ℝ} (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∑ i ∈ s, ∫ ω, X i ω ∂μ = (s.card : ℝ) * (p : ℝ))
    (hg_conv : ConvexOn ℝ Set.univ g) :
    ∫ ω, g (∑ i ∈ s, X i ω) ∂μ ≤ ∫ x : ℝ, g x ∂Bin(ℝ, s.card, p) :=
  hIndep.integral_sum_le_integral_binomial_of_convexOn_eq hMeas hBdd hmean
    (hg_conv.subset (Set.subset_univ _) (convex_Icc _ _))
    ((hg_conv.continuousOn isOpen_univ).mono (Set.subset_univ _))

/-- **Hoeffding's convex Bernoulli comparison for upper-bounded means on `[0, s.card]`** when `g`
is convex, continuous, and monotone on `[0, s.card]`. -/
theorem integral_sum_le_integral_binomial_of_convexOn (hIndep : iIndepFun X μ)
    {s : Finset ι} {p : unitInterval} {g : ℝ → ℝ} (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∑ i ∈ s, ∫ ω, X i ω ∂μ ≤ (s.card : ℝ) * (p : ℝ))
    (hg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) (s.card : ℝ)) g)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) (s.card : ℝ)))
    (hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) (s.card : ℝ))) :
    ∫ ω, g (∑ i ∈ s, X i ω) ∂μ ≤ ∫ x : ℝ, g x ∂Bin(ℝ, s.card, p) := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  classical
  let m : ι → ℝ := fun i ↦ ∫ ω, X i ω ∂μ
  have hm_bdd : ∀ i ∈ s, m i ∈ Set.Icc (0 : ℝ) 1 :=
    fun i hi ↦ integral_mem_Icc_zero_one (hMeas i hi) (hBdd i hi)
  have hsum_le_card : ∑ i ∈ s, m i ≤ (s.card : ℝ) :=
    (Finset.sum_le_sum fun i hi ↦ (hm_bdd i hi).2).trans_eq (by simp)
  have hp_le_card : (s.card : ℝ) * (p : ℝ) ≤ (s.card : ℝ) :=
    (mul_le_mul_of_nonneg_left p.2.2 (Nat.cast_nonneg _)).trans_eq (mul_one _)
  obtain ⟨w', hw'_ord, hw'_sum⟩ : ∃ w' : ι → ℝ,
      (∀ i ∈ s, 0 ≤ m i ∧ m i ≤ w' i ∧ w' i ≤ 1) ∧ ∑ i ∈ s, w' i = (s.card : ℝ) * (p : ℝ) := by
    rcases hsum_le_card.eq_or_lt with hsum_eq | hsum_lt
    · exact ⟨m, fun i hi ↦ ⟨(hm_bdd i hi).1, le_rfl, (hm_bdd i hi).2⟩, by linarith⟩
    · let S_m : ℝ := ∑ i ∈ s, m i
      have hden_pos : 0 < (s.card : ℝ) - S_m := sub_pos.mpr hsum_lt
      let θ : ℝ := ((s.card : ℝ) * (p : ℝ) - S_m) / ((s.card : ℝ) - S_m)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hmean) hden_pos.le
      have hθ1 : θ ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
      refine ⟨fun i ↦ m i + θ * (1 - m i), fun i hi ↦ ?_, ?_⟩
      · have hmi := hm_bdd i hi
        have h1mi : 0 ≤ 1 - m i := sub_nonneg.mpr hmi.2
        exact ⟨hmi.1, le_add_of_nonneg_right (mul_nonneg hθ0 h1mi),
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hθ1 h1mi)).trans_eq (by ring)⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, S_m, θ]
        rw [div_mul_cancel₀ _ hden_pos.ne']; ring
  have hw'_bdd : ∀ i ∈ s, w' i ∈ Set.Icc (0 : ℝ) 1 :=
    fun i hi ↦ ⟨(hw'_ord i hi).1.trans (hw'_ord i hi).2.1, (hw'_ord i hi).2.2⟩
  exact (hIndep.integral_sum_le_bernoulliSumFunctional hMeas hBdd hg_conv hg_cont).trans
    ((bernoulliSumFunctional_mono_weights hw'_ord hg_mono).trans
      ((bernoulliSumFunctional_le_const_of_sum_eq hg_conv hw'_bdd hw'_sum).trans_eq
        (bernoulliSumFunctional_const_eq_integral_binomial s p g)))

/-- **Hoeffding's convex Bernoulli comparison** for globally convex monotone functions on `ℝ`. -/
theorem integral_sum_le_integral_binomial_of_convex (hIndep : iIndepFun X μ)
    {s : Finset ι} {p : unitInterval} {g : ℝ → ℝ} (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∑ i ∈ s, ∫ ω, X i ω ∂μ ≤ (s.card : ℝ) * (p : ℝ))
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_mono : Monotone g) :
    ∫ ω, g (∑ i ∈ s, X i ω) ∂μ ≤ ∫ x : ℝ, g x ∂Bin(ℝ, s.card, p) :=
  hIndep.integral_sum_le_integral_binomial_of_convexOn hMeas hBdd hmean
    (hg_conv.subset (Set.subset_univ _) (convex_Icc _ _))
    ((hg_conv.continuousOn isOpen_univ).mono (Set.subset_univ _)) (hg_mono.monotoneOn _)

end iIndepFun

/-! ### Non-vacuity and strict separation witness -/

/-- **Non-vacuity and strict separation witness** for Hoeffding's convex comparison on
`Fin 2 → ℕ`. -/
theorem exists_nontrivial_hoeffdingConvex_witness :
    ∃ (p : unitInterval),
      let μ : Measure (Fin 2 → ℕ) := Measure.pi fun _ : Fin 2 ↦ Ber((1 : ℕ), 0, p)
      let X : Fin 2 → (Fin 2 → ℕ) → ℝ := fun _ _ ↦ 1 / 2
      let Y : Fin 2 → (Fin 2 → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ) / 2
      let g₁ : ℝ → ℝ := fun x ↦ (x - 1) ^ 2
      let g₂ : ℝ → ℝ := fun x ↦ max 0 (x - 1 / 2)
      Nontrivial (Fin 2 → ℕ) ∧ (p : ℝ) = 1 / 2 ∧ iIndepFun X μ ∧
        (∑ i : Fin 2, ∫ ω, X i ω ∂μ) = (2 : ℝ) * (p : ℝ) ∧
        ∫ ω, g₁ (∑ i : Fin 2, X i ω) ∂μ = 0 ∧ ∫ x : ℝ, g₁ x ∂Bin(ℝ, 2, p) = 1 / 2 ∧
        ∫ ω, g₁ (∑ i : Fin 2, X i ω) ∂μ < ∫ x : ℝ, g₁ x ∂Bin(ℝ, 2, p) ∧
        iIndepFun Y μ ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (0 : ℝ) 1) ∧
        (∑ i : Fin 2, ∫ ω, Y i ω ∂μ) = 1 / 2 ∧
        0 < ∫ ω, g₂ (∑ i : Fin 2, Y i ω) ∂μ ∧ ∫ ω, g₂ (∑ i : Fin 2, Y i ω) ∂μ = 1 / 8 ∧
        ∫ x : ℝ, g₂ x ∂Bin(ℝ, 2, p) = 5 / 8 ∧
        ∫ ω, g₂ (∑ i : Fin 2, Y i ω) ∂μ < ∫ x : ℝ, g₂ x ∂Bin(ℝ, 2, p) := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Measure (Fin 2 → ℕ) := Measure.pi fun _ : Fin 2 ↦ Ber((1 : ℕ), 0, p)
  let X : Fin 2 → (Fin 2 → ℕ) → ℝ := fun _ _ ↦ 1 / 2
  let Y : Fin 2 → (Fin 2 → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ) / 2
  let g₁ : ℝ → ℝ := fun x ↦ (x - 1) ^ 2
  let g₂ : ℝ → ℝ := fun x ↦ max 0 (x - 1 / 2)
  have hp_val : (p : ℝ) = 1 / 2 := rfl
  have hindep_eval := iIndepFun_eval_pi_bernoulliMeasure (Fin 2) p
  have : IsProbabilityMeasure μ := hindep_eval.isProbabilityMeasure
  have hindep_X : iIndepFun X μ := by
    simpa [X, Function.comp_def] using
      hindep_eval.comp (fun _ _ ↦ (1 / 2 : ℝ)) (fun _ ↦ measurable_const)
  have hmean_X : (∑ i : Fin 2, ∫ ω, X i ω ∂μ) = (2 : ℝ) * (p : ℝ) := by simp [X, hp_val]
  have hint_g1_X : ∫ ω, g₁ (∑ i : Fin 2, X i ω) ∂μ = 0 := by
    simp_rw [show ∀ ω : Fin 2 → ℕ, g₁ (∑ i : Fin 2, X i ω) = 0 from fun _ ↦ by simp [X, g₁]]
    simp
  have hint_g1_bin : ∫ x : ℝ, g₁ x ∂Bin(ℝ, 2, p) = 1 / 2 := by
    rw [integral_map_cast_binomial, show (Finset.Iic 2 : Finset ℕ) = {0, 1, 2} by decide]
    simp [g₁, hp_val, smul_eq_mul]; norm_num
  have hindep_Y : iIndepFun Y μ := by
    simpa [Y, Function.comp_def] using
      hindep_eval.comp (fun _ k ↦ (k : ℝ) / 2) (fun _ ↦ Measurable.of_discrete)
  have hbdd_Y : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro i _
    have hlaw := TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin 2 ↦ p) i
    have hm : Measurable (fun x : ℝ ↦ x ∈ Set.Icc (0 : ℝ) 1) :=
      measurableSet_setOfPred.mp isClosed_Icc.measurableSet
    have hae_raw : ∀ᵐ ω ∂μ, ((ω i : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [μ]; rw [hlaw.ae_iff hm, ae_iff]
      exact bernoulliMeasure_apply_of_notMem_of_notMem p isClosed_Icc.measurableSet.compl
        (by simp) (by simp)
    exact hae_raw.mono fun _ hω ↦ ⟨by dsimp [Y]; linarith [hω.1], by dsimp [Y]; linarith [hω.2]⟩
  have hmean_Y : (∑ i : Fin 2, ∫ ω, Y i ω ∂μ) = 1 / 2 := by
    have hcoord : ∀ i : Fin 2, ∫ ω, Y i ω ∂μ = 1 / 4 := fun i ↦ by
      have hexp : ∫ ω, ((ω i : ℕ) : ℝ) ∂μ = (p : ℝ) :=
        TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
          (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin 2 ↦ p) i)
      change ∫ ω, ((ω i : ℕ) : ℝ) / 2 ∂μ = 1 / 4; rw [integral_div, hexp, hp_val]; norm_num
    simp [hcoord]; norm_num
  have hsum_law : HasLaw (fun ω : Fin 2 → ℕ ↦ ∑ i : Fin 2, ω i) Bin(2, p) μ := by
    simpa [Fintype.card_fin] using hasLaw_sum_pi_bernoulliMeasure (Fin 2) p
  have hint_g2_Y : ∫ ω, g₂ (∑ i : Fin 2, Y i ω) ∂μ = 1 / 8 := by
    let φ : ℕ → ℝ := fun k ↦ g₂ ((k : ℝ) / 2)
    have hφ : AEStronglyMeasurable φ (μ.map fun ω ↦ ∑ i, ω i) :=
      (Measurable.of_discrete (f := φ)).aestronglyMeasurable
    simp_rw [show ∀ ω : Fin 2 → ℕ, g₂ (∑ i : Fin 2, Y i ω) = φ (∑ i : Fin 2, ω i) from
      fun _ ↦ by simp [Y, φ, Fin.sum_univ_two, add_div]]
    rw [← integral_map hsum_law.aemeasurable hφ, hsum_law.map_eq, integral_binomial,
      show (Finset.Iic 2 : Finset ℕ) = {0, 1, 2} by decide]
    simp [φ, g₂, hp_val, smul_eq_mul]; norm_num
  have hint_g2_bin : ∫ x : ℝ, g₂ x ∂Bin(ℝ, 2, p) = 5 / 8 := by
    rw [integral_map_cast_binomial, show (Finset.Iic 2 : Finset ℕ) = {0, 1, 2} by decide]
    simp [g₂, hp_val, smul_eq_mul]; norm_num
  exact ⟨p, inferInstance, hp_val, hindep_X, hmean_X, hint_g1_X, hint_g1_bin,
    by rw [hint_g1_X, hint_g1_bin]; norm_num, hindep_Y, hbdd_Y, hmean_Y,
    by rw [hint_g2_Y]; norm_num, hint_g2_Y, hint_g2_bin,
    by rw [hint_g2_Y, hint_g2_bin]; norm_num⟩

end ProbabilityTheory
