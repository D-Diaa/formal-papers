module

public import PaperLib.Probability.StochasticCalculus.StieltjesIntegral.ProcessIntegral
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub

import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# Jordan Decomposition and Predictable Measure Identity for BV Martingales

This module develops the finite-horizon Stieltjes–Jordan measure calculus for paths `V = S - A`
where `S` is monotone right-continuous and `A` is monotone continuous (or right-continuous), the
dyadic measurability of `eVariationOn` for right-continuous adapted processes, and the predictable
measure identity `E_Q[∫_{(0, T]} K_r dν⁺_r] = E_Q[∫_{(0, T]} K_r dν⁻_r]` for nonnegative
predictably measurable integrands `K` whenever `V = S - A` is a `Q`-martingale on `[0, T]`.

## Main declarations

* `ProbabilityTheory.clampedStieltjes`, `ProbabilityTheory.clampedStieltjes_apply`,
  `ProbabilityTheory.isFiniteMeasure_clampedStieltjes`,
  `ProbabilityTheory.monotone_boundedVariationOn_Icc`,
  `ProbabilityTheory.vectorMeasureIcc_sub_eq_toSignedMeasure_sub`,
  `ProbabilityTheory.nullSingletonClass_clampedStieltjes_of_continuous`,
  `ProbabilityTheory.variation_vectorMeasureIcc_clamped_eq_eVariationOn`,
  `ProbabilityTheory.measurable_eVariationOn_Icc_of_rightContinuous`,
  `ProbabilityTheory.predictable_measure_eq_and_measurable`,
  `ProbabilityTheory.stieltjesProcessIntegral_eq_sub_of_jordan`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section JordanAndPredictable

private lemma isRightContinuous_comp_toNNReal {f : ℝ≥0 → ℝ}
    (hf : ∀ t, ContinuousWithinAt f (Ici t) t) (r : ℝ) :
    ContinuousWithinAt (fun x : ℝ ↦ f x.toNNReal) (Ici r) r :=
  (hf r.toNNReal).comp continuous_real_toNNReal.continuousWithinAt fun _ hy ↦
    Real.toNNReal_mono hy

private lemma isRightContinuous_min_toNNReal {f : ℝ≥0 → ℝ}
    (hf : ∀ t, ContinuousWithinAt f (Ici t) t) (T : ℝ≥0) (r : ℝ) :
    ContinuousWithinAt (fun x : ℝ ↦ f (min x.toNNReal T)) (Ici r) r :=
  ContinuousWithinAt.comp (hf (min r.toNNReal T))
    ((continuous_real_toNNReal.min continuous_const).continuousAt.continuousWithinAt (s := Ici r))
    fun _ hy ↦ min_le_min_right T (Real.toNNReal_mono hy)

/-- Clamped Stieltjes function on `ℝ` induced by a monotone right-continuous path on `[0, T]`. -/
def clampedStieltjes (f : ℝ≥0 → ℝ) (hf_mono : Monotone f)
    (hf_rc : ∀ t, ContinuousWithinAt f (Ici t) t) (T : ℝ≥0) : StieltjesFunction ℝ where
  toFun r := f (min r.toNNReal T)
  mono' _ _ hxy := hf_mono (min_le_min_right T (Real.toNNReal_mono hxy))
  right_continuous' := isRightContinuous_min_toNNReal hf_rc T

/-- Evaluation of `clampedStieltjes` at `r : ℝ`. -/
@[simp, grind =]
theorem clampedStieltjes_apply (f : ℝ≥0 → ℝ) (hf_mono : Monotone f)
    (hf_rc : ∀ t, ContinuousWithinAt f (Ici t) t) (T : ℝ≥0) (r : ℝ) :
    clampedStieltjes f hf_mono hf_rc T r = f (min r.toNNReal T) := by rfl

/-- The Lebesgue–Stieltjes measure of `clampedStieltjes` is finite. -/
lemma isFiniteMeasure_clampedStieltjes (f : ℝ≥0 → ℝ) (hf_mono : Monotone f)
    (hf_rc : ∀ t, ContinuousWithinAt f (Ici t) t) (T : ℝ≥0) :
    IsFiniteMeasure (clampedStieltjes f hf_mono hf_rc T).measure := ⟨by
  rw [(clampedStieltjes f hf_mono hf_rc T).measure_univ
    (tendsto_const_nhds (x := f 0) |>.congr' <| by
      filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
      change f 0 = f (min x.toNNReal T)
      rw [Real.toNNReal_of_nonpos hx, min_eq_left zero_le])
    (tendsto_const_nhds (x := f T) |>.congr' <| by
      filter_upwards [eventually_ge_atTop (T : ℝ)] with x hx
      change f T = f (min x.toNNReal T)
      rw [min_eq_right (Real.le_toNNReal_iff_coe_le (T.coe_nonneg.trans hx) |>.mpr hx)])]
  exact ENNReal.ofReal_lt_top⟩

/-- A monotone function on `ℝ≥0` has bounded variation on `[0, T]` after composing with
`Real.toNNReal`. -/
lemma monotone_boundedVariationOn_Icc (f : ℝ≥0 → ℝ) (hf_mono : Monotone f) (T : ℝ≥0) :
    BoundedVariationOn (fun r : ℝ ↦ f r.toNNReal) (Icc 0 (T : ℝ)) := by
  have hmono : MonotoneOn (fun r : ℝ ↦ f r.toNNReal) (Icc 0 (T : ℝ)) :=
    fun _ _ _ _ hxy ↦ hf_mono (Real.toNNReal_mono hxy)
  refine hmono.boundedVariationOn (C := max |f 0| |f T|) fun r hr ↦ ?_
  have hlo : f 0 ≤ f r.toNNReal := hf_mono bot_le
  have hhi : f r.toNNReal ≤ f T := hf_mono (Real.toNNReal_le_iff_le_coe.mpr hr.2)
  rw [abs_le]
  exact ⟨by linarith [le_max_left |f 0| |f T|, neg_abs_le (f 0)],
    by linarith [le_max_right |f 0| |f T|, le_abs_self (f T)]⟩

private lemma clampedStieltjes_measure_restrict_Ioc (f : ℝ≥0 → ℝ) (hf_mono : Monotone f)
    (hf_rc : ∀ t, ContinuousWithinAt f (Ici t) t) (T : ℝ≥0) :
    ∀ x ∈ Icc 0 (T : ℝ),
      ((clampedStieltjes f hf_mono hf_rc T).measure.restrict (Ioc 0 (T : ℝ))) (Ioc 0 x) =
        ENNReal.ofReal (f x.toNNReal - f 0) := by
  intro x hx
  rw [Measure.restrict_apply measurableSet_Ioc,
    Set.Ioc_inter_Ioc, max_self, min_eq_left hx.2, (clampedStieltjes f hf_mono hf_rc T).measure_Ioc]
  change ENNReal.ofReal (f (min x.toNNReal T) - f (min (0 : ℝ).toNNReal T)) = _
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hx.2), Real.toNNReal_zero, min_eq_left zero_le]

/-- Jordan-difference representation of the finite-horizon Stieltjes vector measure of `S - A`. -/
lemma vectorMeasureIcc_sub_eq_toSignedMeasure_sub
    {S A : ℝ≥0 → ℝ} (hS_mono : Monotone S) (hS_rc : ∀ t, ContinuousWithinAt S (Ici t) t)
    (hA_mono : Monotone A) (hA_rc : ∀ t, ContinuousWithinAt A (Ici t) t)
    (T : ℝ≥0) :
    let V : ℝ → ℝ := fun r ↦ S r.toNNReal - A r.toNNReal
    let hV : BoundedVariationOn V (Icc 0 (T : ℝ)) :=
      (monotone_boundedVariationOn_Icc S hS_mono T).sub
        (monotone_boundedVariationOn_Icc A hA_mono T)
    let μS : Measure ℝ := (clampedStieltjes S hS_mono hS_rc T).measure.restrict (Ioc 0 (T : ℝ))
    let μA : Measure ℝ := (clampedStieltjes A hA_mono hA_rc T).measure.restrict (Ioc 0 (T : ℝ))
    let hS_fin : IsFiniteMeasure μS := by
      have := isFiniteMeasure_clampedStieltjes S hS_mono hS_rc T; infer_instance
    let hA_fin : IsFiniteMeasure μA := by
      have := isFiniteMeasure_clampedStieltjes A hA_mono hA_rc T; infer_instance
    hV.vectorMeasureIcc T.coe_nonneg =
      @Measure.toSignedMeasure ℝ _ (μS - μA)
          (isFiniteMeasure_of_le μS Measure.sub_le) -
        @Measure.toSignedMeasure ℝ _ (μA - μS)
          (isFiniteMeasure_of_le μA Measure.sub_le) := by
  dsimp only
  set V : ℝ → ℝ := fun r ↦ S r.toNNReal - A r.toNNReal
  set hV : BoundedVariationOn V (Icc 0 (T : ℝ)) :=
    (monotone_boundedVariationOn_Icc S hS_mono T).sub
      (monotone_boundedVariationOn_Icc A hA_mono T)
  set μS : Measure ℝ := (clampedStieltjes S hS_mono hS_rc T).measure.restrict (Ioc 0 (T : ℝ))
  set μA : Measure ℝ := (clampedStieltjes A hA_mono hA_rc T).measure.restrict (Ioc 0 (T : ℝ))
  have hfinS : IsFiniteMeasure μS := by
    have := isFiniteMeasure_clampedStieltjes S hS_mono hS_rc T
    infer_instance
  have hfinA : IsFiniteMeasure μA := by
    have := isFiniteMeasure_clampedStieltjes A hA_mono hA_rc T
    infer_instance
  have hrc : ∀ x ∈ Icc 0 (T : ℝ), ContinuousWithinAt V (Icc x (T : ℝ)) x := fun x _ ↦
    ((isRightContinuous_comp_toNNReal hS_rc x).sub
      (isRightContinuous_comp_toNNReal hA_rc x)).mono (fun _ hy ↦ hy.1)
  rw [← @Measure.sub_toSignedMeasure_eq_toSignedMeasure_sub ℝ _ μS μA hfinS hfinA]
  symm
  rw [hV.eq_vectorMeasureIcc_iff T.coe_nonneg hrc]
  refine ⟨?_, ?_⟩
  · have hμS_r : μS.restrict (Ioc 0 (T : ℝ)) = μS := by
      simp only [μS, Measure.restrict_restrict measurableSet_Ioc, Set.inter_self]
    have hμA_r : μA.restrict (Ioc 0 (T : ℝ)) = μA := by
      simp only [μA, Measure.restrict_restrict measurableSet_Ioc, Set.inter_self]
    ext s hs
    simp only [VectorMeasure.restrict_apply _ measurableSet_Ioc hs, sub_apply,
      Measure.toSignedMeasure_apply_measurable (hs.inter measurableSet_Ioc),
      Measure.toSignedMeasure_apply_measurable hs]
    have h1 : μS.real (s ∩ Ioc 0 (T : ℝ)) = μS.real s := by
      rw [Measure.real, Measure.real, ← Measure.restrict_apply hs, hμS_r]
    have h2 : μA.real (s ∩ Ioc 0 (T : ℝ)) = μA.real s := by
      rw [Measure.real, Measure.real, ← Measure.restrict_apply hs, hμA_r]
    rw [h1, h2]
  · intro x hx
    have hS0x : 0 ≤ S x.toNNReal - S 0 := sub_nonneg.mpr (hS_mono bot_le)
    have hA0x : 0 ≤ A x.toNNReal - A 0 := sub_nonneg.mpr (hA_mono bot_le)
    rw [sub_apply, Measure.toSignedMeasure_apply_measurable measurableSet_Ioc,
      Measure.toSignedMeasure_apply_measurable measurableSet_Ioc, Measure.real, Measure.real,
      clampedStieltjes_measure_restrict_Ioc S hS_mono hS_rc T x hx,
      clampedStieltjes_measure_restrict_Ioc A hA_mono hA_rc T x hx,
      ENNReal.toReal_ofReal hS0x, ENNReal.toReal_ofReal hA0x]
    simp only [V, Real.toNNReal_zero]
    ring

/-- The clamped Stieltjes measure of a continuous monotone function has no atoms. -/
lemma nullSingletonClass_clampedStieltjes_of_continuous {f : ℝ≥0 → ℝ} (hf_mono : Monotone f)
    (hf_cont : Continuous f) (T : ℝ≥0) :
    NullSingletonClass
      (clampedStieltjes f hf_mono (fun _ ↦ hf_cont.continuousAt.continuousWithinAt) T).measure := by
  refine ⟨fun x ↦ ?_⟩
  rw [StieltjesFunction.measure_singleton]
  have hc : Continuous (clampedStieltjes f hf_mono
      (fun _ ↦ hf_cont.continuousAt.continuousWithinAt) T) :=
    hf_cont.comp (continuous_real_toNNReal.min continuous_const)
  rw [hc.continuousAt.continuousWithinAt.leftLim_eq, sub_self, ENNReal.ofReal_zero]

/-- Variation of the finite-horizon Stieltjes vector measure of `S - A` on `(0, t]` equals
`eVariationOn (S - A) [0, t]`. -/
lemma variation_vectorMeasureIcc_clamped_eq_eVariationOn
    {S A : ℝ≥0 → ℝ} (hS_mono : Monotone S) (hS_rc : ∀ t, ContinuousWithinAt S (Ici t) t)
    (hA_mono : Monotone A) (hA_rc : ∀ t, ContinuousWithinAt A (Ici t) t)
    (T : ℝ≥0) {t : ℝ≥0} (ht : t ≤ T) :
    let V : ℝ → ℝ := fun r ↦ S r.toNNReal - A r.toNNReal
    let hV : BoundedVariationOn V (Icc 0 (T : ℝ)) :=
      (monotone_boundedVariationOn_Icc S hS_mono T).sub
        (monotone_boundedVariationOn_Icc A hA_mono T)
    (hV.vectorMeasureIcc T.coe_nonneg).variation (Ioc 0 (t : ℝ)) =
      eVariationOn (fun s : ℝ≥0 ↦ S s - A s) (Icc 0 t) := by
  intro V hV
  let Vext : ℝ → ℝ := fun r ↦ clampedStieltjes S hS_mono hS_rc T r -
    clampedStieltjes A hA_mono hA_rc T r
  have hS_bv_univ : BoundedVariationOn (clampedStieltjes S hS_mono hS_rc T) univ :=
    ((clampedStieltjes S hS_mono hS_rc T).mono.monotoneOn univ).boundedVariationOn
      (C := max |S 0| |S T|) fun r _ ↦ by
        change |S (min r.toNNReal T)| ≤ max |S 0| |S T|
        rw [abs_le]
        have h1 : S 0 ≤ S (min r.toNNReal T) := hS_mono bot_le
        have h2 : S (min r.toNNReal T) ≤ S T := hS_mono (min_le_right _ _)
        exact ⟨by linarith [le_max_left |S 0| |S T|, neg_abs_le (S 0)],
          by linarith [le_max_right |S 0| |S T|, le_abs_self (S T)]⟩
  have hA_bv_univ : BoundedVariationOn (clampedStieltjes A hA_mono hA_rc T) univ :=
    ((clampedStieltjes A hA_mono hA_rc T).mono.monotoneOn univ).boundedVariationOn
      (C := max |A 0| |A T|) fun r _ ↦ by
        change |A (min r.toNNReal T)| ≤ max |A 0| |A T|
        rw [abs_le]
        have h1 : A 0 ≤ A (min r.toNNReal T) := hA_mono bot_le
        have h2 : A (min r.toNNReal T) ≤ A T := hA_mono (min_le_right _ _)
        exact ⟨by linarith [le_max_left |A 0| |A T|, neg_abs_le (A 0)],
          by linarith [le_max_right |A 0| |A T|, le_abs_self (A T)]⟩
  have hVext_bv : BoundedVariationOn Vext univ := hS_bv_univ.sub hA_bv_univ
  have hVext_rc : ∀ x : ℝ, ContinuousWithinAt Vext (Ici x) x := fun x ↦
    (isRightContinuous_min_toNNReal hS_rc T x).sub (isRightContinuous_min_toNNReal hA_rc T x)
  have hvm_eq : hV.vectorMeasureIcc T.coe_nonneg =
      hVext_bv.vectorMeasure.restrict (Ioc 0 (T : ℝ)) := by
    have hrc : ∀ x ∈ Icc 0 (T : ℝ), ContinuousWithinAt V (Icc x (T : ℝ)) x := fun x _ ↦
      ((isRightContinuous_comp_toNNReal hS_rc x).sub
        (isRightContinuous_comp_toNNReal hA_rc x)).mono (fun _ hy ↦ hy.1)
    symm
    rw [hV.eq_vectorMeasureIcc_iff T.coe_nonneg hrc]
    refine ⟨by simp [VectorMeasure.restrict_restrict, measurableSet_Ioc], fun x hx ↦ ?_⟩
    rw [VectorMeasure.restrict_eq_self _ measurableSet_Ioc measurableSet_Ioc
      (Ioc_subset_Ioc le_rfl hx.2), hVext_bv.vectorMeasure_Ioc hx.1,
      (hVext_rc x).rightLim_eq, (hVext_rc 0).rightLim_eq]
    change S (min x.toNNReal T) - A (min x.toNNReal T) -
      (S (min (0 : ℝ).toNNReal T) - A (min (0 : ℝ).toNNReal T)) = V x - V 0
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hx.2), Real.toNNReal_zero, min_eq_left zero_le]
    simp only [V, Real.toNNReal_zero]
  rw [hvm_eq, VectorMeasure.variation_restrict measurableSet_Ioc,
    Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Ioc, max_self,
    min_eq_left (NNReal.coe_le_coe.mpr ht), hVext_bv.variation_vectorMeasure_Ioc,
    eVariationOn.congr (g := Vext) fun x _ ↦ (hVext_rc x).rightLim_eq,
    eVariationOn.eVariationOn_Ioc_eq_Icc_of_continuousWithinAt (hVext_rc 0)]
  have hcongr : eVariationOn Vext (Icc 0 (t : ℝ)) =
      eVariationOn (fun r : ℝ ↦ S r.toNNReal - A r.toNNReal) (Icc 0 (t : ℝ)) :=
    eVariationOn.congr fun r hr ↦ by
      change S (min r.toNNReal T) - A (min r.toNNReal T) = _
      rw [min_eq_left ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht)]
  rw [hcongr]
  have himg : Real.toNNReal '' Icc 0 (t : ℝ) = Icc 0 t := by
    ext s; simp only [Set.mem_image, Set.mem_Icc]
    exact ⟨by rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩; exact ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hr2⟩,
      fun ⟨hs1, hs2⟩ ↦ ⟨s, ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs2⟩, Real.toNNReal_coe⟩⟩
  have hev := eVariationOn.comp_eq_of_monotoneOn (fun s : ℝ≥0 ↦ S s - A s) Real.toNNReal
    (t := Icc 0 (t : ℝ)) (fun _ _ _ _ hle ↦ Real.toNNReal_mono hle)
  simpa only [Function.comp_def, himg] using hev

private lemma edist_le_sum_Ico_nat {g : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) :
    edist (g b) (g a) ≤ ∑ k ∈ Finset.Ico a b, edist (g (k + 1)) (g k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
    exact (edist_triangle _ (g (a + d)) _).trans
      ((add_le_add le_rfl ih).trans_eq (add_comm _ _))

private lemma sum_edist_monotone_le_range {g : ℕ → ℝ} (M n : ℕ) (a : ℕ → ℕ)
    (ha_mono : Monotone a) (ha_le : a n ≤ M) :
    ∑ i ∈ Finset.range n, edist (g (a (i + 1))) (g (a i)) ≤
      ∑ k ∈ Finset.range M, edist (g (k + 1)) (g k) := by
  have hind : ∀ N : ℕ, ∑ i ∈ Finset.range N, edist (g (a (i + 1))) (g (a i)) ≤
      ∑ k ∈ Finset.Ico (a 0) (a N), edist (g (k + 1)) (g k) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← Finset.sum_Ico_consecutive _ (ha_mono (Nat.zero_le N))
        (ha_mono (Nat.le_succ N))]
      exact add_le_add ih (edist_le_sum_Ico_nat (ha_mono (Nat.le_succ N)))
  exact (hind n).trans (Finset.sum_le_sum_of_subset fun _ hk ↦
    Finset.mem_range.mpr ((Finset.mem_Ico.mp hk).2.trans_le ha_le))

private lemma dyadic_pt_tendsto_nhdsWithin (t u : ℝ≥0) (ht_pos : (0 : ℝ) < (t : ℝ)) :
    let pt (m k : ℕ) : ℝ≥0 := (k : ℝ≥0) * t / (2 : ℝ≥0) ^ m
    let a (m : ℕ) : ℕ := ⌈(u : ℝ) * (2 : ℝ) ^ m / (t : ℝ)⌉₊
    Tendsto (fun m ↦ pt m (a m)) atTop (𝓝[Ici u] u) := by
  intro pt a
  have hu_le_pt (m : ℕ) : u ≤ pt m (a m) := by
    rw [← NNReal.coe_le_coe]
    dsimp [pt, a]
    push_cast
    rw [le_div_iff₀ (by positivity), ← div_le_iff₀ ht_pos]
    exact Nat.le_ceil _
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall hu_le_pt⟩
  rw [← NNReal.tendsto_coe]
  have hlo : Tendsto (fun _ : ℕ ↦ (u : ℝ)) atTop (𝓝 (u : ℝ)) := tendsto_const_nhds
  have hhi : Tendsto (fun m : ℕ ↦ (u : ℝ) + (t : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 (u : ℝ)) := by
    have hdiv : Tendsto (fun m : ℕ ↦ (t : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
      have hpow : Tendsto (fun m : ℕ ↦ ((1 / 2 : ℝ) ^ m)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa [div_eq_mul_inv, one_div] using hpow.const_mul (t : ℝ)
    simpa using tendsto_const_nhds.add hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
    (fun m ↦ NNReal.coe_le_coe.mpr (hu_le_pt m)) (fun m ↦ ?_)
  dsimp [pt, a]
  push_cast
  have hceil : ((⌈(u : ℝ) * (2 : ℝ) ^ m / (t : ℝ)⌉₊ : ℕ) : ℝ) <
      (u : ℝ) * (2 : ℝ) ^ m / (t : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [div_le_iff₀ (by positivity)]
  calc ((⌈(u : ℝ) * (2 : ℝ) ^ m / (t : ℝ)⌉₊ : ℕ) : ℝ) * (t : ℝ)
    _ ≤ ((u : ℝ) * (2 : ℝ) ^ m / (t : ℝ) + 1) * (t : ℝ) :=
        mul_le_mul_of_nonneg_right hceil.le ht_pos.le
    _ = (u : ℝ) * (2 : ℝ) ^ m + (t : ℝ) := by
        rw [add_mul, div_mul_cancel₀ _ ht_pos.ne', one_mul]
    _ = ((u : ℝ) + (t : ℝ) / (2 : ℝ) ^ m) * (2 : ℝ) ^ m := by
        rw [add_mul, div_mul_cancel₀ _ (by positivity)]

private lemma dyadic_sum_tendsto (f : ℝ≥0 → ℝ)
    (hf : ∀ t, ContinuousWithinAt f (Ici t) t) (t : ℝ≥0) (ht_pos : (0 : ℝ) < (t : ℝ))
    (n : ℕ) (u : ℕ → ℝ≥0) :
    Tendsto (fun m ↦ ∑ i ∈ Finset.range n,
        edist (f ((⌈(u (i + 1) : ℝ) * (2 : ℝ) ^ m / (t : ℝ)⌉₊ : ℝ≥0) * t / (2 : ℝ≥0) ^ m))
          (f ((⌈(u i : ℝ) * (2 : ℝ) ^ m / (t : ℝ)⌉₊ : ℝ≥0) * t / (2 : ℝ≥0) ^ m))) atTop
      (𝓝 (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)))) := by
  induction n with
  | zero => simp
  | succ N ih =>
    have hpt (j : ℕ) :
        Tendsto (fun m ↦ (⌈(u j : ℝ) * (2 : ℝ) ^ m / (t : ℝ)⌉₊ : ℝ≥0) * t / (2 : ℝ≥0) ^ m)
          atTop (𝓝[Ici (u j)] (u j)) :=
      dyadic_pt_tendsto_nhdsWithin t (u j) ht_pos
    have h1 : Tendsto (fun m ↦ f ((⌈(u (N + 1) : ℝ) * (2 : ℝ) ^ m / (t : ℝ)⌉₊ : ℝ≥0) * t /
        (2 : ℝ≥0) ^ m)) atTop (𝓝 (f (u (N + 1)))) :=
      (hf (u (N + 1))).tendsto.comp (hpt (N + 1))
    have h2 : Tendsto (fun m ↦ f ((⌈(u N : ℝ) * (2 : ℝ) ^ m / (t : ℝ)⌉₊ : ℝ≥0) * t /
        (2 : ℝ≥0) ^ m)) atTop (𝓝 (f (u N))) :=
      (hf (u N)).tendsto.comp (hpt N)
    have hpair : Tendsto (fun m ↦ edist
        (f ((⌈(u (N + 1) : ℝ) * (2 : ℝ) ^ m / (t : ℝ)⌉₊ : ℝ≥0) * t / (2 : ℝ≥0) ^ m))
        (f ((⌈(u N : ℝ) * (2 : ℝ) ^ m / (t : ℝ)⌉₊ : ℝ≥0) * t / (2 : ℝ≥0) ^ m))) atTop
        (𝓝 (edist (f (u (N + 1))) (f (u N)))) :=
      (continuous_edist.continuousAt.tendsto).comp (h1.prodMk_nhds h2)
    simpa only [Finset.sum_range_succ] using ih.add hpair

private lemma eVariationOn_le_dyadic_iSup {f : ℝ≥0 → ℝ}
    (hf : ∀ t, ContinuousWithinAt f (Ici t) t) {t : ℝ≥0} (ht0 : t ≠ 0) :
    eVariationOn f (Icc 0 t) ≤ ⨆ m : ℕ, ∑ k ∈ Finset.range (2 ^ m),
      edist (f ((k + 1 : ℕ) * t / (2 : ℝ≥0) ^ m)) (f ((k : ℕ) * t / (2 : ℝ≥0) ^ m)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
  refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
  let a (m i : ℕ) : ℕ := ⌈(u i : ℝ) * (2 : ℝ) ^ m / (t : ℝ)⌉₊
  have ha_le (m i : ℕ) : a m i ≤ 2 ^ m := by
    refine Nat.ceil_le.mpr ?_
    rw [div_le_iff₀ ht_pos]
    calc (u i : ℝ) * (2 : ℝ) ^ m
      _ ≤ (t : ℝ) * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hu_mem i).2) (by positivity)
      _ = ((2 ^ m : ℕ) : ℝ) * (t : ℝ) := by push_cast; ring
  have ha_mono (m : ℕ) : Monotone (a m) := fun _ _ h ↦ Nat.ceil_mono <|
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr (hu_mono h)) (by positivity)) ht_pos.le
  have hsum_tendsto := dyadic_sum_tendsto f hf t ht_pos n u
  refine le_of_tendsto hsum_tendsto (.of_forall fun m ↦ ?_)
  let g (m k : ℕ) : ℝ := f ((k : ℝ≥0) * t / (2 : ℝ≥0) ^ m)
  have h1 : (∑ i ∈ Finset.range n,
      edist (f ((a m (i + 1) : ℝ≥0) * t / (2 : ℝ≥0) ^ m))
        (f ((a m i : ℝ≥0) * t / (2 : ℝ≥0) ^ m))) =
      ∑ i ∈ Finset.range n, edist (g m (a m (i + 1))) (g m (a m i)) := rfl
  have h2 : (∑ k ∈ Finset.range (2 ^ m), edist (g m (k + 1)) (g m k)) =
      ∑ k ∈ Finset.range (2 ^ m),
        edist (f ((k + 1 : ℕ) * t / (2 : ℝ≥0) ^ m)) (f ((k : ℕ) * t / (2 : ℝ≥0) ^ m)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [g, Nat.cast_add, Nat.cast_one]
  calc ∑ i ∈ Finset.range n,
      edist (f ((a m (i + 1) : ℝ≥0) * t / (2 : ℝ≥0) ^ m))
        (f ((a m i : ℝ≥0) * t / (2 : ℝ≥0) ^ m))
    _ = ∑ i ∈ Finset.range n, edist (g m (a m (i + 1))) (g m (a m i)) := h1
    _ ≤ ∑ k ∈ Finset.range (2 ^ m), edist (g m (k + 1)) (g m k) :=
        sum_edist_monotone_le_range (2 ^ m) n (a m) (ha_mono m) (ha_le m n)
    _ = ∑ k ∈ Finset.range (2 ^ m),
        edist (f ((k + 1 : ℕ) * t / (2 : ℝ≥0) ^ m)) (f ((k : ℕ) * t / (2 : ℝ≥0) ^ m)) := h2
    _ ≤ ⨆ m : ℕ, ∑ k ∈ Finset.range (2 ^ m),
        edist (f ((k + 1 : ℕ) * t / (2 : ℝ≥0) ^ m)) (f ((k : ℕ) * t / (2 : ℝ≥0) ^ m)) :=
        le_iSup (fun m ↦ ∑ k ∈ Finset.range (2 ^ m),
          edist (f ((k + 1 : ℕ) * t / (2 : ℝ≥0) ^ m)) (f ((k : ℕ) * t / (2 : ℝ≥0) ^ m))) m

private lemma eVariationOn_Icc_eq_iSup_dyadic {f : ℝ≥0 → ℝ}
    (hf : ∀ t, ContinuousWithinAt f (Ici t) t) (t : ℝ≥0) :
    eVariationOn f (Icc 0 t) = ⨆ m : ℕ, ∑ k ∈ Finset.range (2 ^ m),
      edist (f ((k + 1 : ℕ) * t / (2 : ℝ≥0) ^ m)) (f ((k : ℕ) * t / (2 : ℝ≥0) ^ m)) := by
  by_cases ht0 : t = 0
  · subst ht0
    simp [eVariationOn.subsingleton]
  let pt (m k : ℕ) : ℝ≥0 := (k : ℝ≥0) * t / (2 : ℝ≥0) ^ m
  have hpt_mono (m : ℕ) : Monotone (pt m) := fun _ _ h ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) zero_le) zero_le
  have hpt_mem {m k : ℕ} (hk : k ≤ 2 ^ m) : pt m k ∈ Icc 0 t := by
    refine ⟨bot_le, ?_⟩
    dsimp [pt]
    rw [div_le_iff₀ (by positivity), mul_comm t _]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) zero_le
  refine le_antisymm (eVariationOn_le_dyadic_iSup hf ht0) (iSup_le fun m ↦ ?_)
  let v (k : ℕ) : ℝ≥0 := pt m (min k (2 ^ m))
  have hv_mono : Monotone v := fun _ _ h ↦ hpt_mono m (min_le_min_right _ h)
  have hv_mem (k : ℕ) : v k ∈ Icc 0 t := hpt_mem (min_le_right _ _)
  have heq : ∑ k ∈ Finset.range (2 ^ m),
      edist (f ((k + 1 : ℕ) * t / (2 : ℝ≥0) ^ m)) (f ((k : ℕ) * t / (2 : ℝ≥0) ^ m)) =
      ∑ k ∈ Finset.range (2 ^ m), edist (f (v (k + 1))) (f (v k)) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk
      simp only [v, pt, min_eq_left hk'.le, min_eq_left (Nat.succ_le_of_lt hk')]
  rw [heq]
  exact eVariationOn.sum_le hv_mono hv_mem

private lemma measurable_iSup_finset_sum_edist {Ω : Type*} (m₀ : MeasurableSpace Ω)
    {n : ℕ → ℕ} {f g : ℕ → ℕ → Ω → ℝ}
    (hf : ∀ m k, k < n m → Measurable[m₀] (f m k))
    (hg : ∀ m k, k < n m → Measurable[m₀] (g m k)) :
    Measurable[m₀] (fun ω ↦ ⨆ m : ℕ, ∑ k ∈ Finset.range (n m), edist (f m k ω) (g m k ω)) := by
  refine Measurable.iSup fun m ↦ ?_
  refine Finset.measurable_sum _ fun k hk ↦ ?_
  exact (hf m k (Finset.mem_range.mp hk)).edist (hg m k (Finset.mem_range.mp hk))

/-- Extended total variation on `[0, t]` of a right-continuous strongly adapted process is
`ℱ t`-measurable. -/
lemma measurable_eVariationOn_Icc_of_rightContinuous {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted ℱ X)
    (hX_rc : ∀ ω t, ContinuousWithinAt (fun s ↦ X s ω) (Ici t) t) (t : ℝ≥0) :
    Measurable[ℱ t] (fun ω ↦ eVariationOn (fun s ↦ X s ω) (Icc 0 t)) := by
  have heq : (fun ω ↦ eVariationOn (fun s ↦ X s ω) (Icc 0 t)) =
      fun ω ↦ ⨆ m : ℕ, ∑ k ∈ Finset.range (2 ^ m),
        edist (X ((k + 1 : ℕ) * t / (2 : ℝ≥0) ^ m) ω)
          (X ((k : ℕ) * t / (2 : ℝ≥0) ^ m) ω) :=
    funext fun ω ↦ eVariationOn_Icc_eq_iSup_dyadic (hX_rc ω) t
  rw [heq]
  refine measurable_iSup_finset_sum_edist (ℱ t) (n := fun m ↦ 2 ^ m)
    (f := fun m k ↦ X ((k + 1 : ℕ) * t / (2 : ℝ≥0) ^ m))
    (g := fun m k ↦ X ((k : ℕ) * t / (2 : ℝ≥0) ^ m)) ?_ ?_
  · intro m k hk
    have hle1 : (k + 1 : ℕ) * t / (2 : ℝ≥0) ^ m ≤ t := by
      rw [div_le_iff₀ (by positivity), mul_comm t _]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hk) zero_le
    exact ((hX _).mono (ℱ.mono hle1)).measurable
  · intro m k hk
    have hle0 : (k : ℕ) * t / (2 : ℝ≥0) ^ m ≤ t := by
      rw [div_le_iff₀ (by positivity), mul_comm t _]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) zero_le
    exact ((hX _).mono (ℱ.mono hle0)).measurable

private lemma jordan_basic_elem_eq
    {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {V S A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (νPos νNeg : Ω → Measure ℝ)
    (hfinPos : ∀ ω, IsFiniteMeasure (νPos ω)) (hfinNeg : ∀ ω, IsFiniteMeasure (νNeg ω))
    (hν_sum_sub : ∀ ω (u : ℝ≥0),
      (νPos ω (Ioc 0 (u : ℝ))).toReal - (νNeg ω (Ioc 0 (u : ℝ))).toReal =
        S (min u T) ω - A (min u T) ω)
    (hν_meas : ∀ u : ℝ≥0,
      Measurable[ℱ u] (fun ω ↦ νPos ω (Ioc 0 (u : ℝ))) ∧
        Measurable[ℱ u] (fun ω ↦ νNeg ω (Ioc 0 (u : ℝ))))
    (hS_int_le : ∀ {t : ℝ≥0}, t ≤ T → Integrable (S t) Q)
    (hA_int_le : ∀ {t : ℝ≥0}, t ≤ T → Integrable (A t) Q)
    (hPos_int : ∀ u : ℝ≥0, Integrable (fun ω ↦ (νPos ω (Ioc 0 (u : ℝ))).toReal) Q)
    (hNeg_int : ∀ u : ℝ≥0, Integrable (fun ω ↦ (νNeg ω (Ioc 0 (u : ℝ))).toReal) Q)
    (hV_eq : ∀ t ≤ T, ∀ ω, V t ω = S t ω - A t ω)
    (hV_mart : ∀ ⦃u v : ℝ≥0⦄, u ≤ v → v ≤ T → Q[V v | ℱ u] =ᵐ[Q] V u)
    {E : Set (ℝ≥0 × Ω)} (hE : E ∈ ℱ.elementarySets) :
    (∀ s : ℝ≥0,
      Measurable[ℱ s] (fun ω ↦ ∫⁻ r in Ioc 0 (s : ℝ),
        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νPos ω)) ∧
      Measurable[ℱ s] (fun ω ↦ ∫⁻ r in Ioc 0 (s : ℝ),
        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νNeg ω))) ∧
    ∫⁻ ω, (∫⁻ r in Ioc 0 (T : ℝ),
      E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νPos ω)) ∂Q =
      ∫⁻ ω, (∫⁻ r in Ioc 0 (T : ℝ),
        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νNeg ω)) ∂Q := by
  rcases (ℱ.mem_elementarySets_iff).mp hE with ⟨B, hB, rfl⟩ | ⟨a, b, B, hB, rfl⟩
  · have hzero (s : ℝ≥0) (μ : Measure ℝ) (ω : Ω) :
        (∫⁻ r in Ioc 0 (s : ℝ),
          (({0} : Set ℝ≥0) ×ˢ B).indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂μ) = 0 := by
      refine setLIntegral_eq_zero measurableSet_Ioc fun r hr ↦ ?_
      apply Set.indicator_of_notMem
      rintro ⟨h0, _⟩
      have hrpos : (0 : ℝ≥0) < r.toNNReal := Real.toNNReal_pos.mpr hr.1
      exact hrpos.ne' (Set.mem_singleton_iff.mp h0)
    refine ⟨fun s ↦ ⟨?_, ?_⟩, ?_⟩
    · simp [hzero s]
    · simp [hzero s]
    · simp [hzero T]
  · have heval (s : ℝ≥0) (μ : Measure ℝ) (ω : Ω) :
        (∫⁻ r in Ioc 0 (s : ℝ),
          (Ioc a b ×ˢ B).indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂μ) =
          B.indicator (fun ω ↦ μ (Ioc (a : ℝ) (min b s : ℝ))) ω := by
      by_cases hωB : ω ∈ B
      · rw [Set.indicator_of_mem hωB]
        have hind : (fun r : ℝ ↦
            (Ioc a b ×ˢ B).indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω)) =
            (fun r : ℝ ↦ (Ioc (a : ℝ) (b : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) r) := by
          ext r
          by_cases hr0 : 0 < r
          · have hiff : (r.toNNReal, ω) ∈ Ioc a b ×ˢ B ↔ r ∈ Ioc (a : ℝ) (b : ℝ) := by
              simp only [Set.mem_prod, Set.mem_Ioc, hωB, and_true,
                Real.lt_toNNReal_iff_coe_lt, Real.toNNReal_le_iff_le_coe]
            by_cases hmem : r ∈ Ioc (a : ℝ) (b : ℝ)
            · rw [Set.indicator_of_mem (hiff.mpr hmem), Set.indicator_of_mem hmem]
            · rw [Set.indicator_of_notMem (mt hiff.mp hmem), Set.indicator_of_notMem hmem]
          · have hr_le : r ≤ 0 := not_lt.mp hr0
            have hnot1 : (r.toNNReal, ω) ∉ Ioc a b ×ˢ B := by
              rintro ⟨⟨ha_lt, _⟩, _⟩
              rw [Real.toNNReal_of_nonpos hr_le] at ha_lt
              exact not_lt.mpr zero_le ha_lt
            have hnot2 : r ∉ Ioc (a : ℝ) (b : ℝ) := fun ⟨ha_lt, _⟩ ↦
              not_lt.mpr (hr_le.trans a.coe_nonneg) ha_lt
            rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
        have heq_set : Ioc (a : ℝ) (b : ℝ) ∩ Ioc 0 (s : ℝ) =
            Ioc (a : ℝ) (min b s : ℝ) := by
          ext r; simp only [Set.mem_inter_iff, Set.mem_Ioc, le_min_iff]
          exact ⟨fun ⟨⟨ha, hrb⟩, _, hrs⟩ ↦ ⟨ha, hrb, hrs⟩,
            fun ⟨ha, hrb, hrs⟩ ↦ ⟨⟨ha, hrb⟩, a.coe_nonneg.trans_lt ha, hrs⟩⟩
        rw [setLIntegral_congr_fun measurableSet_Ioc (fun r _ ↦ congrFun hind r),
          lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          heq_set, lintegral_const, one_mul, Measure.restrict_apply_univ]
      · rw [Set.indicator_of_notMem hωB]
        refine setLIntegral_eq_zero measurableSet_Ioc fun r _ ↦ ?_
        apply Set.indicator_of_notMem
        intro hmem
        exact hωB hmem.2
    have hIoc_sub (s : ℝ≥0) (μ : Measure ℝ) [IsFiniteMeasure μ] (has : a < min b s) :
        μ (Ioc (a : ℝ) (min b s : ℝ)) = μ (Ioc 0 (min b s : ℝ)) - μ (Ioc 0 (a : ℝ)) := by
      have hunion : Ioc 0 (a : ℝ) ∪ Ioc (a : ℝ) (min b s : ℝ) = Ioc 0 (min b s : ℝ) :=
        Set.Ioc_union_Ioc_eq_Ioc a.coe_nonneg (NNReal.coe_le_coe.mpr has.le)
      rw [← hunion, measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
        ENNReal.add_sub_cancel_left (measure_ne_top μ _)]
    refine ⟨fun s ↦ ?_, ?_⟩
    · by_cases has : a < min b s
      · have ha_le_s : a ≤ s := has.le.trans (min_le_right b s)
        have hmin_le_s : min b s ≤ s := min_le_right b s
        have hB_s : MeasurableSet[ℱ s] B := ℱ.mono ha_le_s _ hB
        have hPos_s : Measurable[ℱ s] (fun ω ↦ νPos ω (Ioc (a : ℝ) (min b s : ℝ))) := by
          simp_rw [hIoc_sub s (νPos _) has]
          exact ((hν_meas (min b s)).1.mono (ℱ.mono hmin_le_s) le_rfl).sub
            ((hν_meas a).1.mono (ℱ.mono ha_le_s) le_rfl)
        have hNeg_s : Measurable[ℱ s] (fun ω ↦ νNeg ω (Ioc (a : ℝ) (min b s : ℝ))) := by
          simp_rw [hIoc_sub s (νNeg _) has]
          exact ((hν_meas (min b s)).2.mono (ℱ.mono hmin_le_s) le_rfl).sub
            ((hν_meas a).2.mono (ℱ.mono ha_le_s) le_rfl)
        refine ⟨?_, ?_⟩
        · simp_rw [heval s (νPos _) _]
          exact hPos_s.indicator hB_s
        · simp_rw [heval s (νNeg _) _]
          exact hNeg_s.indicator hB_s
      · have hempty : Ioc (a : ℝ) (min b s : ℝ) = ∅ :=
          Set.Ioc_eq_empty (not_lt.mpr (NNReal.coe_le_coe.mpr (not_lt.mp has)))
        have h0 : (fun ω ↦ B.indicator (fun _ ↦ (0 : ℝ≥0∞)) ω) = 0 := by
          ext ω; simp [Set.indicator]
        refine ⟨?_, ?_⟩
        · simp_rw [heval s (νPos _) _, hempty, measure_empty, h0]
          exact measurable_const
        · simp_rw [heval s (νNeg _) _, hempty, measure_empty, h0]
          exact measurable_const
    · by_cases haT : a < min b T
      · let c : ℝ≥0 := min b T
        have hac : a < c := haT
        have hcT : c ≤ T := min_le_right b T
        have haT_le : a ≤ T := hac.le.trans hcT
        have hPos_diff : ∀ ω, (νPos ω (Ioc (a : ℝ) (c : ℝ))).toReal =
            (νPos ω (Ioc 0 (c : ℝ))).toReal - (νPos ω (Ioc 0 (a : ℝ))).toReal := fun ω ↦ by
          have hc_coe : (c : ℝ) = min (b : ℝ) (T : ℝ) := NNReal.coe_min b T
          rw [hc_coe, hIoc_sub T (νPos ω) haT,
            ENNReal.toReal_sub_of_le (measure_mono (Set.Ioc_subset_Ioc_right
              (by rw [← hc_coe]; exact NNReal.coe_le_coe.mpr hac.le))) (measure_ne_top _ _)]
        have hNeg_diff : ∀ ω, (νNeg ω (Ioc (a : ℝ) (c : ℝ))).toReal =
            (νNeg ω (Ioc 0 (c : ℝ))).toReal - (νNeg ω (Ioc 0 (a : ℝ))).toReal := fun ω ↦ by
          have hc_coe : (c : ℝ) = min (b : ℝ) (T : ℝ) := NNReal.coe_min b T
          rw [hc_coe, hIoc_sub T (νNeg ω) haT,
            ENNReal.toReal_sub_of_le (measure_mono (Set.Ioc_subset_Ioc_right
              (by rw [← hc_coe]; exact NNReal.coe_le_coe.mpr hac.le))) (measure_ne_top _ _)]
        have hPos_int_B :
            Integrable (B.indicator fun ω ↦ (νPos ω (Ioc (a : ℝ) (c : ℝ))).toReal) Q :=
          ((hPos_int c).sub (hPos_int a)).congr (.of_forall fun ω ↦ (hPos_diff ω).symm)
            |>.indicator (ℱ.le a _ hB)
        have hNeg_int_B :
            Integrable (B.indicator fun ω ↦ (νNeg ω (Ioc (a : ℝ) (c : ℝ))).toReal) Q :=
          ((hNeg_int c).sub (hNeg_int a)).congr (.of_forall fun ω ↦ (hNeg_diff ω).symm)
            |>.indicator (ℱ.le a _ hB)
        have hint_eq : ∫ ω, B.indicator (fun ω ↦ (νPos ω (Ioc (a : ℝ) (c : ℝ))).toReal) ω ∂Q =
            ∫ ω, B.indicator (fun ω ↦ (νNeg ω (Ioc (a : ℝ) (c : ℝ))).toReal) ω ∂Q := by
          rw [← sub_eq_zero, ← integral_sub hPos_int_B hNeg_int_B]
          have hsub_eq : (fun ω ↦
              B.indicator (fun ω ↦ (νPos ω (Ioc (a : ℝ) (c : ℝ))).toReal) ω -
              B.indicator (fun ω ↦ (νNeg ω (Ioc (a : ℝ) (c : ℝ))).toReal) ω) =
              B.indicator (fun ω ↦ V c ω - V a ω) := by
            ext ω
            by_cases hωB : ω ∈ B
            · simp only [Set.indicator_of_mem hωB, hPos_diff ω, hNeg_diff ω]
              have hc_sub := hν_sum_sub ω c
              have ha_sub := hν_sum_sub ω a
              rw [min_eq_left hcT, ← hV_eq c hcT ω] at hc_sub
              rw [min_eq_left haT_le, ← hV_eq a haT_le ω] at ha_sub
              linarith
            · simp [Set.indicator_of_notMem hωB]
          have hVc_int : Integrable (V c) Q := by
            have heq : V c = fun ω ↦ S c ω - A c ω := funext (hV_eq c hcT)
            rw [heq]; exact (hS_int_le hcT).sub (hA_int_le hcT)
          have hVa_int : Integrable (V a) Q := by
            have heq : V a = fun ω ↦ S a ω - A a ω := funext (hV_eq a haT_le)
            rw [heq]; exact (hS_int_le haT_le).sub (hA_int_le haT_le)
          rw [hsub_eq, integral_indicator (ℱ.le a _ hB),
            integral_sub hVc_int.integrableOn hVa_int.integrableOn,
            ← setIntegral_condExp (ℱ.le a) hVc_int hB,
            setIntegral_congr_ae (ℱ.le a _ hB) ((hV_mart hac.le hcT).mono fun ω hω _ ↦ hω),
            sub_self]
        have hPos_lint : ∫⁻ ω, B.indicator (fun ω ↦ νPos ω (Ioc (a : ℝ) (c : ℝ))) ω ∂Q =
            ENNReal.ofReal
              (∫ ω, B.indicator (fun ω ↦ (νPos ω (Ioc (a : ℝ) (c : ℝ))).toReal) ω ∂Q) := by
          have h1 : (fun ω ↦ B.indicator (fun ω ↦ νPos ω (Ioc (a : ℝ) (c : ℝ))) ω) =
              fun ω ↦ ENNReal.ofReal
                (B.indicator (fun ω ↦ (νPos ω (Ioc (a : ℝ) (c : ℝ))).toReal) ω) := by
            ext ω
            by_cases hωB : ω ∈ B
            · simp [Set.indicator_of_mem hωB, ENNReal.ofReal_toReal (measure_ne_top _ _)]
            · simp [Set.indicator_of_notMem hωB]
          rw [h1, ← ofReal_integral_eq_lintegral_ofReal hPos_int_B
            (.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _)]
        have hNeg_lint : ∫⁻ ω, B.indicator (fun ω ↦ νNeg ω (Ioc (a : ℝ) (c : ℝ))) ω ∂Q =
            ENNReal.ofReal
              (∫ ω, B.indicator (fun ω ↦ (νNeg ω (Ioc (a : ℝ) (c : ℝ))).toReal) ω ∂Q) := by
          have h1 : (fun ω ↦ B.indicator (fun ω ↦ νNeg ω (Ioc (a : ℝ) (c : ℝ))) ω) =
              fun ω ↦ ENNReal.ofReal
                (B.indicator (fun ω ↦ (νNeg ω (Ioc (a : ℝ) (c : ℝ))).toReal) ω) := by
            ext ω
            by_cases hωB : ω ∈ B
            · simp [Set.indicator_of_mem hωB, ENNReal.ofReal_toReal (measure_ne_top _ _)]
            · simp [Set.indicator_of_notMem hωB]
          rw [h1, ← ofReal_integral_eq_lintegral_ofReal hNeg_int_B
            (.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _)]
        simp_rw [heval T (νPos _) _, heval T (νNeg _) _]
        change ∫⁻ ω, B.indicator (fun ω ↦ νPos ω (Ioc (a : ℝ) (c : ℝ))) ω ∂Q =
          ∫⁻ ω, B.indicator (fun ω ↦ νNeg ω (Ioc (a : ℝ) (c : ℝ))) ω ∂Q
        rw [hPos_lint, hNeg_lint, hint_eq]
      · have hempty : Ioc (a : ℝ) (min b T : ℝ) = ∅ :=
          Set.Ioc_eq_empty (not_lt.mpr (NNReal.coe_le_coe.mpr (not_lt.mp haT)))
        simp_rw [heval T (νPos _) _, heval T (νNeg _) _, hempty, measure_empty]

private lemma jordan_compl_eq
    {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {V S A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (νPos νNeg : Ω → Measure ℝ)
    (hfinPos : ∀ ω, IsFiniteMeasure (νPos ω)) (hfinNeg : ∀ ω, IsFiniteMeasure (νNeg ω))
    (hS0 : ∀ ω, S 0 ω = 0) (hA0 : ∀ ω, A 0 ω = 0)
    (hν_sum_sub : ∀ ω (u : ℝ≥0),
      (νPos ω (Ioc 0 (u : ℝ))).toReal - (νNeg ω (Ioc 0 (u : ℝ))).toReal =
        S (min u T) ω - A (min u T) ω)
    (hν_meas : ∀ u : ℝ≥0,
      Measurable[ℱ u] (fun ω ↦ νPos ω (Ioc 0 (u : ℝ))) ∧
        Measurable[ℱ u] (fun ω ↦ νNeg ω (Ioc 0 (u : ℝ))))
    (hS_int : Integrable (S T) Q) (hA_int : Integrable (A T) Q)
    (hPos_int : ∀ u : ℝ≥0, Integrable (fun ω ↦ (νPos ω (Ioc 0 (u : ℝ))).toReal) Q)
    (hNeg_int : ∀ u : ℝ≥0, Integrable (fun ω ↦ (νNeg ω (Ioc 0 (u : ℝ))).toReal) Q)
    (hV_eq : ∀ t ≤ T, ∀ ω, V t ω = S t ω - A t ω)
    (hV_mart : ∀ ⦃u v : ℝ≥0⦄, u ≤ v → v ≤ T → Q[V v | ℱ u] =ᵐ[Q] V u)
    {E : Set (ℝ≥0 × Ω)} (hE : MeasurableSet[ℱ.predictable] E)
    (ih :
      (∀ s : ℝ≥0,
        Measurable[ℱ s] (fun ω ↦ ∫⁻ r in Ioc 0 (s : ℝ),
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νPos ω)) ∧
        Measurable[ℱ s] (fun ω ↦ ∫⁻ r in Ioc 0 (s : ℝ),
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νNeg ω))) ∧
      ∫⁻ ω, (∫⁻ r in Ioc 0 (T : ℝ),
        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νPos ω)) ∂Q =
        ∫⁻ ω, (∫⁻ r in Ioc 0 (T : ℝ),
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νNeg ω)) ∂Q) :
    (∀ s : ℝ≥0,
      Measurable[ℱ s] (fun ω ↦ ∫⁻ r in Ioc 0 (s : ℝ),
        Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νPos ω)) ∧
      Measurable[ℱ s] (fun ω ↦ ∫⁻ r in Ioc 0 (s : ℝ),
        Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νNeg ω))) ∧
    ∫⁻ ω, (∫⁻ r in Ioc 0 (T : ℝ),
      Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νPos ω)) ∂Q =
      ∫⁻ ω, (∫⁻ r in Ioc 0 (T : ℝ),
        Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νNeg ω)) ∂Q := by
  have hsec_m (ω : Ω) : MeasurableSet {r : ℝ | (r.toNNReal, ω) ∈ E} :=
    (ℱ.predictable_le_prod _ hE).preimage (measurable_real_toNNReal.prodMk measurable_const)
  have hcomp (s : ℝ≥0) (μ : Measure ℝ) [IsFiniteMeasure μ] (ω : Ω) :
      (∫⁻ r in Ioc 0 (s : ℝ), Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂μ) =
        μ (Ioc 0 (s : ℝ)) -
          ∫⁻ r in Ioc 0 (s : ℝ), E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂μ := by
    have hadd :
        (∫⁻ r in Ioc 0 (s : ℝ), Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂μ) +
          (∫⁻ r in Ioc 0 (s : ℝ), E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂μ) =
          μ (Ioc 0 (s : ℝ)) := by
      have hmEc : Measurable (fun r : ℝ ↦
          Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω)) :=
        measurable_const.indicator (hsec_m ω).compl
      rw [← lintegral_add_left hmEc]
      have hsum1 : (fun r : ℝ ↦
          Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) +
            E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω)) = fun _ ↦ (1 : ℝ≥0∞) := by
        ext r
        by_cases hmem : (r.toNNReal, ω) ∈ E
        · simp [Set.indicator_of_mem hmem,
            Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
        · simp [Set.indicator_of_notMem hmem, Set.indicator_of_mem (Set.mem_compl hmem)]
      simp_rw [hsum1, setLIntegral_const, one_mul]
    have hle : (∫⁻ r in Ioc 0 (s : ℝ),
        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂μ) ≤ μ (Ioc 0 (s : ℝ)) := by
      calc (∫⁻ r in Ioc 0 (s : ℝ),
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂μ)
        _ ≤ ∫⁻ _ in Ioc 0 (s : ℝ), (1 : ℝ≥0∞) ∂μ := lintegral_mono fun r ↦ by
            by_cases hmem : (r.toNNReal, ω) ∈ E <;> simp [hmem]
        _ = μ (Ioc 0 (s : ℝ)) := by simp
    exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top (measure_ne_top _ _) hle) hadd
  refine ⟨fun s ↦ ⟨?_, ?_⟩, ?_⟩
  · simp_rw [hcomp s (νPos _) _]
    exact (hν_meas s).1.sub (ih.1 s).1
  · simp_rw [hcomp s (νNeg _) _]
    exact (hν_meas s).2.sub (ih.1 s).2
  · have hPos_total_lt : ∫⁻ ω, νPos ω (Ioc 0 (T : ℝ)) ∂Q < ⊤ := by
      have h1 : (fun ω ↦ νPos ω (Ioc 0 (T : ℝ))) =
          fun ω ↦ ENNReal.ofReal ((νPos ω (Ioc 0 (T : ℝ))).toReal) :=
        funext fun ω ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      rw [h1, ← ofReal_integral_eq_lintegral_ofReal (hPos_int T)
        (.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
      exact ENNReal.ofReal_lt_top
    have htotal_eq : ∫⁻ ω, νPos ω (Ioc 0 (T : ℝ)) ∂Q = ∫⁻ ω, νNeg ω (Ioc 0 (T : ℝ)) ∂Q := by
      have hsub0 : ∫ ω, (νPos ω (Ioc 0 (T : ℝ))).toReal ∂Q -
          ∫ ω, (νNeg ω (Ioc 0 (T : ℝ))).toReal ∂Q = 0 := by
        rw [← integral_sub (hPos_int T) (hNeg_int T)]
        have heq_V : (fun ω ↦ (νPos ω (Ioc 0 (T : ℝ))).toReal -
            (νNeg ω (Ioc 0 (T : ℝ))).toReal) = V T := funext fun ω ↦ by
          have h := hν_sum_sub ω T
          rw [min_self, ← hV_eq T le_rfl ω] at h
          exact h
        have hVT_int : Integrable (V T) Q := by
          have heq : V T = fun ω ↦ S T ω - A T ω := funext (hV_eq T le_rfl)
          rw [heq]; exact hS_int.sub hA_int
        have hmart0 : Q[V T | ℱ 0] =ᵐ[Q] V 0 := hV_mart bot_le le_rfl
        rw [heq_V, ← setIntegral_univ,
          ← setIntegral_condExp (ℱ.le 0) hVT_int .univ,
          setIntegral_congr_ae .univ (hmart0.mono fun ω hω _ ↦ hω)]
        simp [hV_eq 0 bot_le, hS0, hA0]
      have hint_eq : ∫ ω, (νPos ω (Ioc 0 (T : ℝ))).toReal ∂Q =
          ∫ ω, (νNeg ω (Ioc 0 (T : ℝ))).toReal ∂Q := sub_eq_zero.mp hsub0
      have h1 : (fun ω ↦ νPos ω (Ioc 0 (T : ℝ))) =
          fun ω ↦ ENNReal.ofReal ((νPos ω (Ioc 0 (T : ℝ))).toReal) :=
        funext fun ω ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      have h2 : (fun ω ↦ νNeg ω (Ioc 0 (T : ℝ))) =
          fun ω ↦ ENNReal.ofReal ((νNeg ω (Ioc 0 (T : ℝ))).toReal) :=
        funext fun ω ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      rw [h1, h2, ← ofReal_integral_eq_lintegral_ofReal (hPos_int T)
          (.of_forall fun _ ↦ ENNReal.toReal_nonneg),
        ← ofReal_integral_eq_lintegral_ofReal (hNeg_int T)
          (.of_forall fun _ ↦ ENNReal.toReal_nonneg),
        hint_eq]
    have haddPos :
        (∫⁻ ω, ∫⁻ r in Ioc 0 (T : ℝ),
          Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νPos ω) ∂Q) +
          (∫⁻ ω, ∫⁻ r in Ioc 0 (T : ℝ),
            E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νPos ω) ∂Q) =
          ∫⁻ ω, νPos ω (Ioc 0 (T : ℝ)) ∂Q := by
      have hm1 : Measurable (fun ω ↦ ∫⁻ r in Ioc 0 (T : ℝ),
          Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νPos ω)) := by
        have hsub := ((hν_meas T).1.mono (ℱ.le T) le_rfl).sub
          ((ih.1 T).1.mono (ℱ.le T) le_rfl)
        have heq_f : (fun ω ↦ νPos ω (Ioc 0 (T : ℝ))) - (fun ω ↦ ∫⁻ r in Ioc 0 (T : ℝ),
            E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νPos ω)) =
            fun ω ↦ ∫⁻ r in Ioc 0 (T : ℝ),
              Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νPos ω) :=
          funext fun ω ↦ (hcomp T (νPos ω) ω).symm
        exact heq_f ▸ hsub
      rw [← lintegral_add_left hm1]
      refine lintegral_congr fun ω ↦ ?_
      rw [hcomp T (νPos _) ω, tsub_add_cancel_of_le]
      calc (∫⁻ r in Ioc 0 (T : ℝ),
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νPos ω))
        _ ≤ ∫⁻ _ in Ioc 0 (T : ℝ), (1 : ℝ≥0∞) ∂(νPos ω) := lintegral_mono fun r ↦ by
            by_cases hmem : (r.toNNReal, ω) ∈ E <;> simp [hmem]
        _ = νPos ω (Ioc 0 (T : ℝ)) := by simp
    have haddNeg :
        (∫⁻ ω, ∫⁻ r in Ioc 0 (T : ℝ),
          Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νNeg ω) ∂Q) +
          (∫⁻ ω, ∫⁻ r in Ioc 0 (T : ℝ),
            E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νNeg ω) ∂Q) =
          ∫⁻ ω, νNeg ω (Ioc 0 (T : ℝ)) ∂Q := by
      have hm2 : Measurable (fun ω ↦ ∫⁻ r in Ioc 0 (T : ℝ),
          Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νNeg ω)) := by
        have hsub := ((hν_meas T).2.mono (ℱ.le T) le_rfl).sub
          ((ih.1 T).2.mono (ℱ.le T) le_rfl)
        have heq_f : (fun ω ↦ νNeg ω (Ioc 0 (T : ℝ))) - (fun ω ↦ ∫⁻ r in Ioc 0 (T : ℝ),
            E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νNeg ω)) =
            fun ω ↦ ∫⁻ r in Ioc 0 (T : ℝ),
              Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νNeg ω) :=
          funext fun ω ↦ (hcomp T (νNeg ω) ω).symm
        exact heq_f ▸ hsub
      rw [← lintegral_add_left hm2]
      refine lintegral_congr fun ω ↦ ?_
      rw [hcomp T (νNeg _) ω, tsub_add_cancel_of_le]
      calc (∫⁻ r in Ioc 0 (T : ℝ),
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νNeg ω))
        _ ≤ ∫⁻ _ in Ioc 0 (T : ℝ), (1 : ℝ≥0∞) ∂(νNeg ω) := lintegral_mono fun r ↦ by
            by_cases hmem : (r.toNNReal, ω) ∈ E <;> simp [hmem]
        _ = νNeg ω (Ioc 0 (T : ℝ)) := by simp
    have hE_lt :
        (∫⁻ ω, ∫⁻ r in Ioc 0 (T : ℝ),
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νPos ω) ∂Q) < ⊤ := by
      refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hPos_total_lt
      calc (∫⁻ r in Ioc 0 (T : ℝ),
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νPos ω))
        _ ≤ ∫⁻ _ in Ioc 0 (T : ℝ), (1 : ℝ≥0∞) ∂(νPos ω) := lintegral_mono fun r ↦ by
            by_cases hmem : (r.toNNReal, ω) ∈ E <;> simp [hmem]
        _ = νPos ω (Ioc 0 (T : ℝ)) := by simp
    have hcancel :
        (∫⁻ ω, ∫⁻ r in Ioc 0 (T : ℝ),
          Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νPos ω) ∂Q) +
          (∫⁻ ω, ∫⁻ r in Ioc 0 (T : ℝ),
            E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νPos ω) ∂Q) =
        (∫⁻ ω, ∫⁻ r in Ioc 0 (T : ℝ),
          Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νNeg ω) ∂Q) +
          (∫⁻ ω, ∫⁻ r in Ioc 0 (T : ℝ),
            E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νPos ω) ∂Q) := by
      rw [haddPos, htotal_eq, ← haddNeg, ih.2]
    exact (WithTop.add_right_inj hE_lt.ne).mp hcancel

private lemma jordan_iUnion_eq
    {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m} {Q : Measure Ω}
    {T : ℝ≥0} (νPos νNeg : Ω → Measure ℝ)
    {f : ℕ → Set (ℝ≥0 × Ω)} (hf_disj : Pairwise (Function.onFun Disjoint f))
    (hf_meas : ∀ n, MeasurableSet[ℱ.predictable] (f n))
    (ih : ∀ n,
      (∀ s : ℝ≥0,
        Measurable[ℱ s] (fun ω ↦ ∫⁻ r in Ioc 0 (s : ℝ),
          (f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νPos ω)) ∧
        Measurable[ℱ s] (fun ω ↦ ∫⁻ r in Ioc 0 (s : ℝ),
          (f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νNeg ω))) ∧
      ∫⁻ ω, (∫⁻ r in Ioc 0 (T : ℝ),
        (f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νPos ω)) ∂Q =
        ∫⁻ ω, (∫⁻ r in Ioc 0 (T : ℝ),
          (f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νNeg ω)) ∂Q) :
    (∀ s : ℝ≥0,
      Measurable[ℱ s] (fun ω ↦ ∫⁻ r in Ioc 0 (s : ℝ),
        (⋃ n, f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νPos ω)) ∧
      Measurable[ℱ s] (fun ω ↦ ∫⁻ r in Ioc 0 (s : ℝ),
        (⋃ n, f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νNeg ω))) ∧
    ∫⁻ ω, (∫⁻ r in Ioc 0 (T : ℝ),
      (⋃ n, f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νPos ω)) ∂Q =
      ∫⁻ ω, (∫⁻ r in Ioc 0 (T : ℝ),
        (⋃ n, f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νNeg ω)) ∂Q := by
  have hsec_m (n : ℕ) (ω : Ω) : MeasurableSet {r : ℝ | (r.toNNReal, ω) ∈ f n} :=
    (ℱ.predictable_le_prod _ (hf_meas n)).preimage
      (measurable_real_toNNReal.prodMk measurable_const)
  have htsum_eq (r : ℝ) (ω : Ω) :
      (⋃ n, f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) =
        ∑' n, (f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) := by
    by_cases hex : ∃ n, (r.toNNReal, ω) ∈ f n
    · obtain ⟨n₀, hn₀⟩ := hex
      rw [Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨n₀, hn₀⟩),
        tsum_eq_single n₀ (fun m hm ↦ Set.indicator_of_notMem
          (Set.disjoint_left.mp (hf_disj hm.symm) hn₀) _),
        Set.indicator_of_mem hn₀]
    · push Not at hex
      rw [Set.indicator_of_notMem (by simpa using hex), tsum_eq_zero_iff.mpr fun n ↦
        Set.indicator_of_notMem (hex n) _]
  have hlint_iUnion (s : ℝ≥0) (μ : Measure ℝ) (ω : Ω) :
      (∫⁻ r in Ioc 0 (s : ℝ),
        (⋃ n, f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂μ) =
        ∑' n, ∫⁻ r in Ioc 0 (s : ℝ),
          (f n).indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂μ := by
    simp_rw [htsum_eq _ ω]
    exact lintegral_tsum fun n ↦ (measurable_const.indicator (hsec_m n ω)).aemeasurable
  refine ⟨fun s ↦ ⟨?_, ?_⟩, ?_⟩
  · simp_rw [hlint_iUnion s (νPos _) _, ENNReal.tsum_eq_iSup_nat]
    let : MeasurableSpace Ω := ℱ s
    exact Measurable.iSup fun N ↦ Finset.measurable_sum _ fun n _ ↦ (ih n).1 s |>.1
  · simp_rw [hlint_iUnion s (νNeg _) _, ENNReal.tsum_eq_iSup_nat]
    let : MeasurableSpace Ω := ℱ s
    exact Measurable.iSup fun N ↦ Finset.measurable_sum _ fun n _ ↦ (ih n).1 s |>.2
  · simp_rw [hlint_iUnion T (νPos _) _, hlint_iUnion T (νNeg _) _]
    rw [lintegral_tsum fun n ↦ ((ih n).1 T |>.1.mono (ℱ.le T) le_rfl).aemeasurable,
      lintegral_tsum fun n ↦ ((ih n).1 T |>.2.mono (ℱ.le T) le_rfl).aemeasurable]
    exact tsum_congr fun n ↦ (ih n).2

private lemma jordan_ennreal_eq_and_measurable
    {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {V S A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (νPos νNeg : Ω → Measure ℝ)
    (hfinPos : ∀ ω, IsFiniteMeasure (νPos ω)) (hfinNeg : ∀ ω, IsFiniteMeasure (νNeg ω))
    (hS0 : ∀ ω, S 0 ω = 0) (hA0 : ∀ ω, A 0 ω = 0)
    (hν_sum_sub : ∀ ω (u : ℝ≥0),
      (νPos ω (Ioc 0 (u : ℝ))).toReal - (νNeg ω (Ioc 0 (u : ℝ))).toReal =
        S (min u T) ω - A (min u T) ω)
    (hν_meas : ∀ u : ℝ≥0,
      Measurable[ℱ u] (fun ω ↦ νPos ω (Ioc 0 (u : ℝ))) ∧
        Measurable[ℱ u] (fun ω ↦ νNeg ω (Ioc 0 (u : ℝ))))
    (hS_int : Integrable (S T) Q) (hA_int : Integrable (A T) Q)
    (hS_int_le : ∀ {t : ℝ≥0}, t ≤ T → Integrable (S t) Q)
    (hA_int_le : ∀ {t : ℝ≥0}, t ≤ T → Integrable (A t) Q)
    (hPos_int : ∀ u : ℝ≥0, Integrable (fun ω ↦ (νPos ω (Ioc 0 (u : ℝ))).toReal) Q)
    (hNeg_int : ∀ u : ℝ≥0, Integrable (fun ω ↦ (νNeg ω (Ioc 0 (u : ℝ))).toReal) Q)
    (hV_eq : ∀ t ≤ T, ∀ ω, V t ω = S t ω - A t ω)
    (hV_mart : ∀ ⦃u v : ℝ≥0⦄, u ≤ v → v ≤ T → Q[V v | ℱ u] =ᵐ[Q] V u)
    {K : ℝ≥0 × Ω → ℝ≥0∞} (hK : Measurable[ℱ.predictable] K) :
    (∀ s : ℝ≥0,
      Measurable[ℱ s] (fun ω ↦ ∫⁻ r in Ioc 0 (s : ℝ), K (r.toNNReal, ω) ∂(νPos ω)) ∧
      Measurable[ℱ s] (fun ω ↦ ∫⁻ r in Ioc 0 (s : ℝ), K (r.toNNReal, ω) ∂(νNeg ω))) ∧
    ∫⁻ ω, (∫⁻ r in Ioc 0 (T : ℝ), K (r.toNNReal, ω) ∂(νPos ω)) ∂Q =
      ∫⁻ ω, (∫⁻ r in Ioc 0 (T : ℝ), K (r.toNNReal, ω) ∂(νNeg ω)) ∂Q := by
  have hset_eq : ∀ E : Set (ℝ≥0 × Ω), MeasurableSet[ℱ.predictable] E →
      (∀ s : ℝ≥0,
        Measurable[ℱ s] (fun ω ↦ ∫⁻ r in Ioc 0 (s : ℝ),
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νPos ω)) ∧
        Measurable[ℱ s] (fun ω ↦ ∫⁻ r in Ioc 0 (s : ℝ),
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νNeg ω))) ∧
      ∫⁻ ω, (∫⁻ r in Ioc 0 (T : ℝ),
        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νPos ω)) ∂Q =
        ∫⁻ ω, (∫⁻ r in Ioc 0 (T : ℝ),
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂(νNeg ω)) ∂Q := by
    intro E hE
    induction E, hE using MeasurableSpace.induction_on_inter
      (ℱ.predictable_eq_generateFrom_elementarySets) ℱ.isPiSystem_elementarySets with
    | empty => refine ⟨fun _ ↦ ⟨?_, ?_⟩, ?_⟩ <;> simp [measurable_const]
    | basic E hE =>
      exact jordan_basic_elem_eq νPos νNeg hfinPos hfinNeg hν_sum_sub hν_meas hS_int_le
        hA_int_le hPos_int hNeg_int hV_eq hV_mart hE
    | compl E hE ih =>
      exact jordan_compl_eq νPos νNeg hfinPos hfinNeg hS0 hA0 hν_sum_sub hν_meas hS_int
        hA_int hPos_int hNeg_int hV_eq hV_mart hE ih
    | iUnion f hf_disj hf_meas ih =>
      exact jordan_iUnion_eq νPos νNeg hf_disj hf_meas ih
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  refine @Measurable.ennreal_induction (ℝ≥0 × Ω) ℱ.predictable
    (fun K : ℝ≥0 × Ω → ℝ≥0∞ ↦
      (∀ s : ℝ≥0,
        Measurable[ℱ s] (fun ω ↦ ∫⁻ r in Ioc 0 (s : ℝ), K (r.toNNReal, ω) ∂(νPos ω)) ∧
        Measurable[ℱ s] (fun ω ↦ ∫⁻ r in Ioc 0 (s : ℝ), K (r.toNNReal, ω) ∂(νNeg ω))) ∧
      ∫⁻ ω, (∫⁻ r in Ioc 0 (T : ℝ), K (r.toNNReal, ω) ∂(νPos ω)) ∂Q =
        ∫⁻ ω, (∫⁻ r in Ioc 0 (T : ℝ), K (r.toNNReal, ω) ∂(νNeg ω)) ∂Q)
    ?_ ?_ ?_ K hK
  · intro c E hE
    have hsec_m (ω : Ω) : MeasurableSet {r : ℝ | (r.toNNReal, ω) ∈ E} :=
      (ℱ.predictable_le_prod _ hE).preimage (measurable_real_toNNReal.prodMk measurable_const)
    have hsm (s : ℝ≥0) (μ : Measure ℝ) (ω : Ω) :
        (∫⁻ r in Ioc 0 (s : ℝ), E.indicator (fun _ ↦ c) (r.toNNReal, ω) ∂μ) =
          c * ∫⁻ r in Ioc 0 (s : ℝ), E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) ∂μ := by
      have hind : (fun r : ℝ ↦ E.indicator (fun _ ↦ c) (r.toNNReal, ω)) =
          fun r : ℝ ↦ c * E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω) := by
        ext r; by_cases hmem : (r.toNNReal, ω) ∈ E <;> simp [hmem]
      rw [setLIntegral_congr_fun measurableSet_Ioc (fun r _ ↦ congrFun hind r)]
      exact lintegral_const_mul (μ := μ.restrict (Ioc 0 (s : ℝ))) c
        (by
          have heq : (fun r : ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.toNNReal, ω)) =
              {r : ℝ | (r.toNNReal, ω) ∈ E}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := rfl
          rw [heq]
          exact measurable_const.indicator (hsec_m ω))
    refine ⟨fun s ↦ ⟨?_, ?_⟩, ?_⟩
    · simp_rw [hsm s (νPos _) _]
      exact (hset_eq E hE).1 s |>.1.const_mul c
    · simp_rw [hsm s (νNeg _) _]
      exact (hset_eq E hE).1 s |>.2.const_mul c
    · simp_rw [hsm T (νPos _) _, hsm T (νNeg _) _,
        lintegral_const_mul _ (((hset_eq E hE).1 T).1.mono (ℱ.le T) le_rfl),
        lintegral_const_mul _ (((hset_eq E hE).1 T).2.mono (ℱ.le T) le_rfl), (hset_eq E hE).2]
  · intro f g _ hf hg ihf ihg
    have hf_sec (ω : Ω) : Measurable (fun r : ℝ ↦ f (r.toNNReal, ω)) :=
      (hf.mono ℱ.predictable_le_prod le_rfl).comp (measurable_real_toNNReal.prodMk measurable_const)
    have hadd (s : ℝ≥0) (μ : Measure ℝ) (ω : Ω) :
        (∫⁻ r in Ioc 0 (s : ℝ), (f + g) (r.toNNReal, ω) ∂μ) =
          (∫⁻ r in Ioc 0 (s : ℝ), f (r.toNNReal, ω) ∂μ) +
            ∫⁻ r in Ioc 0 (s : ℝ), g (r.toNNReal, ω) ∂μ :=
      lintegral_add_left (hf_sec ω) _
    refine ⟨fun s ↦ ⟨?_, ?_⟩, ?_⟩
    · simp_rw [hadd s (νPos _) _]
      exact (ihf.1 s).1.add (ihg.1 s).1
    · simp_rw [hadd s (νNeg _) _]
      exact (ihf.1 s).2.add (ihg.1 s).2
    · simp_rw [hadd T (νPos _) _, hadd T (νNeg _) _,
        lintegral_add_left ((ihf.1 T).1.mono (ℱ.le T) le_rfl),
        lintegral_add_left ((ihf.1 T).2.mono (ℱ.le T) le_rfl), ihf.2, ihg.2]
  · intro f hf_meas hf_mono ih
    have hf_sec (n : ℕ) (ω : Ω) : Measurable (fun r : ℝ ↦ f n (r.toNNReal, ω)) :=
      ((hf_meas n).mono ℱ.predictable_le_prod le_rfl).comp
        (measurable_real_toNNReal.prodMk measurable_const)
    have hiSup (s : ℝ≥0) (μ : Measure ℝ) (ω : Ω) :
        (∫⁻ r in Ioc 0 (s : ℝ), (⨆ n, f n (r.toNNReal, ω)) ∂μ) =
          ⨆ n, ∫⁻ r in Ioc 0 (s : ℝ), f n (r.toNNReal, ω) ∂μ :=
      lintegral_iSup (fun n ↦ hf_sec n ω) fun _ _ h r ↦ hf_mono h (r.toNNReal, ω)
    refine ⟨fun s ↦ ⟨?_, ?_⟩, ?_⟩
    · simp_rw [hiSup s (νPos _) _]
      exact Measurable.iSup fun n ↦ (ih n).1 s |>.1
    · simp_rw [hiSup s (νNeg _) _]
      exact Measurable.iSup fun n ↦ (ih n).1 s |>.2
    · simp_rw [hiSup T (νPos _) _, hiSup T (νNeg _) _,
        lintegral_iSup (fun n ↦ ((ih n).1 T).1.mono (ℱ.le T) le_rfl)
          (fun _ _ h ω ↦ lintegral_mono fun r ↦ hf_mono h (r.toNNReal, ω)),
        lintegral_iSup (fun n ↦ ((ih n).1 T).2.mono (ℱ.le T) le_rfl)
          (fun _ _ h ω ↦ lintegral_mono fun r ↦ hf_mono h (r.toNNReal, ω))]
      exact iSup_congr fun n ↦ (ih n).2

/-- Predictable measure identity and adaptedness for the Jordan decomposition `(νPos, νNeg)` of a
`Q`-martingale `V = S - A` on `[0, T]`. -/
lemma predictable_measure_eq_and_measurable
    {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {V S A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hS_adp : StronglyAdapted ℱ S) (hA_adp : StronglyAdapted ℱ A)
    (hS0 : ∀ ω, S 0 ω = 0) (hA0 : ∀ ω, A 0 ω = 0)
    (hS_mono : ∀ ω, Monotone (fun t ↦ S t ω))
    (hS_rc : ∀ ω t, ContinuousWithinAt (fun s ↦ S s ω) (Ici t) t)
    (hA_mono : ∀ ω, Monotone (fun t ↦ A t ω))
    (hA_cont : ∀ ω, Continuous (fun t ↦ A t ω))
    (hS_int : Integrable (S T) Q) (hA_int : Integrable (A T) Q)
    (hV_eq : ∀ t ≤ T, ∀ ω, V t ω = S t ω - A t ω)
    (hV_mart : ∀ ⦃u v : ℝ≥0⦄, u ≤ v → v ≤ T → Q[V v | ℱ u] =ᵐ[Q] V u) :
    let μS (ω : Ω) : Measure ℝ :=
      (clampedStieltjes (fun t ↦ S t ω) (hS_mono ω) (hS_rc ω) T).measure.restrict (Ioc 0 (T : ℝ))
    let μA (ω : Ω) : Measure ℝ :=
      (clampedStieltjes (fun t ↦ A t ω) (hA_mono ω)
        (fun _ ↦ (hA_cont ω).continuousAt.continuousWithinAt) T).measure.restrict (Ioc 0 (T : ℝ))
    let νPos (ω : Ω) : Measure ℝ := μS ω - μA ω
    let νNeg (ω : Ω) : Measure ℝ := μA ω - μS ω
    ∀ {K : ℝ≥0 × Ω → ℝ≥0∞}, Measurable[ℱ.predictable] K →
      (∀ s : ℝ≥0,
        Measurable[ℱ s] (fun ω ↦ ∫⁻ r in Ioc 0 (s : ℝ), K (r.toNNReal, ω) ∂(νPos ω)) ∧
        Measurable[ℱ s] (fun ω ↦ ∫⁻ r in Ioc 0 (s : ℝ), K (r.toNNReal, ω) ∂(νNeg ω))) ∧
      ∫⁻ ω, (∫⁻ r in Ioc 0 (T : ℝ), K (r.toNNReal, ω) ∂(νPos ω)) ∂Q =
        ∫⁻ ω, (∫⁻ r in Ioc 0 (T : ℝ), K (r.toNNReal, ω) ∂(νNeg ω)) ∂Q := by
  intro μS μA νPos νNeg
  have hA_rc : ∀ ω t, ContinuousWithinAt (fun s ↦ A s ω) (Ici t) t := fun ω _ ↦
    (hA_cont ω).continuousAt.continuousWithinAt
  have hfinS (ω : Ω) : IsFiniteMeasure (μS ω) := by
    have := isFiniteMeasure_clampedStieltjes (fun t ↦ S t ω) (hS_mono ω) (hS_rc ω) T
    infer_instance
  have hfinA (ω : Ω) : IsFiniteMeasure (μA ω) := by
    have := isFiniteMeasure_clampedStieltjes (fun t ↦ A t ω) (hA_mono ω) (hA_rc ω) T
    infer_instance
  have hfinPos (ω : Ω) : IsFiniteMeasure (νPos ω) := isFiniteMeasure_of_le (μS ω) Measure.sub_le
  have hfinNeg (ω : Ω) : IsFiniteMeasure (νNeg ω) := isFiniteMeasure_of_le (μA ω) Measure.sub_le
  have hV_bv (ω : Ω) :
      BoundedVariationOn (fun r : ℝ ↦ S r.toNNReal ω - A r.toNNReal ω) (Icc 0 (T : ℝ)) :=
    (monotone_boundedVariationOn_Icc (fun t ↦ S t ω) (hS_mono ω) T).sub
      (monotone_boundedVariationOn_Icc (fun t ↦ A t ω) (hA_mono ω) T)
  have hvm_eq (ω : Ω) :
      (hV_bv ω).vectorMeasureIcc T.coe_nonneg =
        (νPos ω).toSignedMeasure - (νNeg ω).toSignedMeasure :=
    vectorMeasureIcc_sub_eq_toSignedMeasure_sub (hS_mono ω) (hS_rc ω) (hA_mono ω) (hA_rc ω) T
  have hvar_eq (ω : Ω) :
      ((hV_bv ω).vectorMeasureIcc T.coe_nonneg).variation = νPos ω + νNeg ω := by
    rw [hvm_eq ω, ← SignedMeasure.totalVariation_eq_variation]
    have hjd : ((νPos ω).toSignedMeasure - (νNeg ω).toSignedMeasure).toJordanDecomposition =
        ⟨νPos ω, νNeg ω, (Measure.mutually_singular_measure_sub (μ := μS ω) (ν := μA ω))⟩ := by
      apply JordanDecomposition.toSignedMeasure_injective
      rw [SignedMeasure.toSignedMeasure_toJordanDecomposition]
      rfl
    rw [SignedMeasure.totalVariation, hjd]
  have hν_restrict_T (ω : Ω) :
      (νPos ω).restrict (Ioc 0 (T : ℝ)) = νPos ω ∧
        (νNeg ω).restrict (Ioc 0 (T : ℝ)) = νNeg ω := by
    refine ⟨Measure.restrict_eq_self_of_ae_mem ?_, Measure.restrict_eq_self_of_ae_mem ?_⟩
    · rw [ae_iff]
      refine measure_mono_null (fun _ hx ↦ hx) ?_
      have hle := Measure.sub_le (μ := μS ω) (ν := μA ω) (Ioc 0 (T : ℝ))ᶜ
      have h0 : μS ω (Ioc 0 (T : ℝ))ᶜ = 0 := by
        rw [Measure.restrict_apply measurableSet_Ioc.compl, compl_inter_self, measure_empty]
      exact le_bot_iff.mp (hle.trans_eq h0)
    · rw [ae_iff]
      refine measure_mono_null (fun _ hx ↦ hx) ?_
      have hle := Measure.sub_le (μ := μA ω) (ν := μS ω) (Ioc 0 (T : ℝ))ᶜ
      have h0 : μA ω (Ioc 0 (T : ℝ))ᶜ = 0 := by
        rw [Measure.restrict_apply measurableSet_Ioc.compl, compl_inter_self, measure_empty]
      exact le_bot_iff.mp (hle.trans_eq h0)
  have hν_Ioc_min (ω : Ω) (u : ℝ≥0) :
      νPos ω (Ioc 0 (u : ℝ)) = νPos ω (Ioc 0 ((min u T : ℝ≥0) : ℝ)) ∧
        νNeg ω (Ioc 0 (u : ℝ)) = νNeg ω (Ioc 0 ((min u T : ℝ≥0) : ℝ)) := by
    constructor
    · conv_lhs => rw [← (hν_restrict_T ω).1]
      rw [Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Ioc, max_self, ← NNReal.coe_min]
    · conv_lhs => rw [← (hν_restrict_T ω).2]
      rw [Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Ioc, max_self, ← NNReal.coe_min]
  have hν_sum_sub (ω : Ω) (u : ℝ≥0) :
      νPos ω (Ioc 0 (u : ℝ)) + νNeg ω (Ioc 0 (u : ℝ)) =
        eVariationOn (fun s ↦ S s ω - A s ω) (Icc 0 (min u T)) ∧
      (νPos ω (Ioc 0 (u : ℝ))).toReal - (νNeg ω (Ioc 0 (u : ℝ))).toReal =
        S (min u T) ω - A (min u T) ω := by
    rw [(hν_Ioc_min ω u).1, (hν_Ioc_min ω u).2]
    constructor
    · rw [← add_apply, ← hvar_eq ω]
      exact variation_vectorMeasureIcc_clamped_eq_eVariationOn (hS_mono ω) (hS_rc ω)
        (hA_mono ω) (hA_rc ω) T (min_le_right u T)
    · have happ := congrArg (fun ν : SignedMeasure ℝ ↦ ν (Ioc 0 ((min u T : ℝ≥0) : ℝ)))
        (hvm_eq ω)
      rw [sub_apply, Measure.toSignedMeasure_apply_measurable measurableSet_Ioc,
        Measure.toSignedMeasure_apply_measurable measurableSet_Ioc,
        Measure.real, Measure.real] at happ
      rw [← happ]
      have hrc : ∀ x ∈ Icc 0 (T : ℝ),
          ContinuousWithinAt (fun r : ℝ ↦ S r.toNNReal ω - A r.toNNReal ω) (Icc x (T : ℝ)) x :=
        fun x _ ↦ ((isRightContinuous_comp_toNNReal (hS_rc ω) x).sub
          (isRightContinuous_comp_toNNReal (hA_rc ω) x)).mono (fun _ hy ↦ hy.1)
      have hmin_mem : ((min u T : ℝ≥0) : ℝ) ∈ Icc 0 (T : ℝ) :=
        ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr (min_le_right u T)⟩
      rw [(hV_bv ω).vectorMeasureIcc_Ioc T.coe_nonneg (hrc 0 (left_mem_Icc.mpr T.coe_nonneg))
        (hrc _ hmin_mem) (left_mem_Icc.mpr T.coe_nonneg) hmin_mem (NNReal.coe_nonneg _)]
      change S ((min u T : ℝ≥0) : ℝ).toNNReal ω - A ((min u T : ℝ≥0) : ℝ).toNNReal ω -
          (S (0 : ℝ).toNNReal ω - A (0 : ℝ).toNNReal ω) = _
      rw [Real.toNNReal_coe, Real.toNNReal_zero, hS0 ω, hA0 ω, sub_zero, sub_zero]
  have hV_adp : StronglyAdapted ℱ (fun t ω ↦ S t ω - A t ω) := fun t ↦ (hS_adp t).sub (hA_adp t)
  have hV_rc : ∀ ω t, ContinuousWithinAt (fun s ↦ S s ω - A s ω) (Ici t) t := fun ω t ↦
    (hS_rc ω t).sub (hA_rc ω t)
  have hν_meas (u : ℝ≥0) :
      Measurable[ℱ u] (fun ω ↦ νPos ω (Ioc 0 (u : ℝ))) ∧
        Measurable[ℱ u] (fun ω ↦ νNeg ω (Ioc 0 (u : ℝ))) := by
    have hev_meas : Measurable[ℱ u] (fun ω ↦
        (eVariationOn (fun s ↦ S s ω - A s ω) (Icc 0 (min u T))).toReal) :=
      ((measurable_eVariationOn_Icc_of_rightContinuous hV_adp hV_rc (min u T)).mono
        (ℱ.mono (min_le_left u T)) le_rfl).ennreal_toReal
    have hVu_meas : Measurable[ℱ u] (fun ω ↦ S (min u T) ω - A (min u T) ω) :=
      ((hV_adp (min u T)).mono (ℱ.mono (min_le_left u T))).measurable
    have hNeg_eq (ω : Ω) : νNeg ω (Ioc 0 (u : ℝ)) =
        ENNReal.ofReal
          (((eVariationOn (fun s ↦ S s ω - A s ω) (Icc 0 (min u T))).toReal -
            (S (min u T) ω - A (min u T) ω)) / 2) := by
      have hadd : (νPos ω (Ioc 0 (u : ℝ))).toReal + (νNeg ω (Ioc 0 (u : ℝ))).toReal =
          (eVariationOn (fun s ↦ S s ω - A s ω) (Icc 0 (min u T))).toReal := by
        rw [← (hν_sum_sub ω u).1, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      have hsub := (hν_sum_sub ω u).2
      rw [← ENNReal.ofReal_toReal (measure_ne_top (νNeg ω) (Ioc 0 (u : ℝ)))]
      congr 1
      linarith
    have hPos_eq (ω : Ω) : νPos ω (Ioc 0 (u : ℝ)) =
        ENNReal.ofReal ((S (min u T) ω - A (min u T) ω) + (νNeg ω (Ioc 0 (u : ℝ))).toReal) := by
      have hsub := (hν_sum_sub ω u).2
      rw [← ENNReal.ofReal_toReal (measure_ne_top (νPos ω) (Ioc 0 (u : ℝ)))]
      congr 1
      linarith
    have hNeg_m : Measurable[ℱ u] (fun ω ↦ νNeg ω (Ioc 0 (u : ℝ))) := by
      rw [funext hNeg_eq]
      exact ((hev_meas.sub hVu_meas).div_const 2).ennreal_ofReal
    have hPos_m : Measurable[ℱ u] (fun ω ↦ νPos ω (Ioc 0 (u : ℝ))) := by
      rw [funext hPos_eq]
      exact (hVu_meas.add hNeg_m.ennreal_toReal).ennreal_ofReal
    exact ⟨hPos_m, hNeg_m⟩
  have hS_int_le {t : ℝ≥0} (ht : t ≤ T) : Integrable (S t) Q := by
    refine hS_int.mono' ((hS_adp t).mono (ℱ.le t)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    have h0 : 0 ≤ S t ω := hS0 ω ▸ hS_mono ω bot_le
    have hT : S t ω ≤ S T ω := hS_mono ω ht
    change |S t ω| ≤ S T ω
    rw [abs_of_nonneg h0]
    exact hT
  have hA_int_le {t : ℝ≥0} (ht : t ≤ T) : Integrable (A t) Q := by
    refine hA_int.mono' ((hA_adp t).mono (ℱ.le t)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    have h0 : 0 ≤ A t ω := hA0 ω ▸ hA_mono ω bot_le
    have hT : A t ω ≤ A T ω := hA_mono ω ht
    change |A t ω| ≤ A T ω
    rw [abs_of_nonneg h0]
    exact hT
  have hPos_int (u : ℝ≥0) : Integrable (fun ω ↦ (νPos ω (Ioc 0 (u : ℝ))).toReal) Q := by
    refine (hS_int_le le_rfl).mono'
      (((hν_meas u).1.mono (ℱ.le u) le_rfl).ennreal_toReal.aestronglyMeasurable)
      (.of_forall fun ω ↦ ?_)
    change |(νPos ω (Ioc 0 (u : ℝ))).toReal| ≤ S T ω
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    have hle : νPos ω (Ioc 0 (u : ℝ)) ≤ ENNReal.ofReal (S T ω) := by
      calc νPos ω (Ioc 0 (u : ℝ))
        _ = νPos ω (Ioc 0 ((min u T : ℝ≥0) : ℝ)) := (hν_Ioc_min ω u).1
        _ ≤ μS ω (Ioc 0 ((min u T : ℝ≥0) : ℝ)) := Measure.sub_le _
        _ = ENNReal.ofReal (S (min u T) ω - S 0 ω) := by
            simpa only [Real.toNNReal_coe] using
              clampedStieltjes_measure_restrict_Ioc (fun t ↦ S t ω) (hS_mono ω) (hS_rc ω) T
                ((min u T : ℝ≥0) : ℝ)
                ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr (min_le_right u T)⟩
        _ ≤ ENNReal.ofReal (S T ω) := by
            rw [hS0 ω, sub_zero]
            exact ENNReal.ofReal_le_ofReal (hS_mono ω (min_le_right u T))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans
      (by rw [ENNReal.toReal_ofReal (hS0 ω ▸ hS_mono ω bot_le)])
  have hNeg_int (u : ℝ≥0) : Integrable (fun ω ↦ (νNeg ω (Ioc 0 (u : ℝ))).toReal) Q := by
    refine (hA_int_le le_rfl).mono'
      (((hν_meas u).2.mono (ℱ.le u) le_rfl).ennreal_toReal.aestronglyMeasurable)
      (.of_forall fun ω ↦ ?_)
    change |(νNeg ω (Ioc 0 (u : ℝ))).toReal| ≤ A T ω
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    have hle : νNeg ω (Ioc 0 (u : ℝ)) ≤ ENNReal.ofReal (A T ω) := by
      calc νNeg ω (Ioc 0 (u : ℝ))
        _ = νNeg ω (Ioc 0 ((min u T : ℝ≥0) : ℝ)) := (hν_Ioc_min ω u).2
        _ ≤ μA ω (Ioc 0 ((min u T : ℝ≥0) : ℝ)) := Measure.sub_le _
        _ = ENNReal.ofReal (A (min u T) ω - A 0 ω) := by
            simpa only [Real.toNNReal_coe] using
              clampedStieltjes_measure_restrict_Ioc (fun t ↦ A t ω) (hA_mono ω) (hA_rc ω) T
                ((min u T : ℝ≥0) : ℝ)
                ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr (min_le_right u T)⟩
        _ ≤ ENNReal.ofReal (A T ω) := by
            rw [hA0 ω, sub_zero]
            exact ENNReal.ofReal_le_ofReal (hA_mono ω (min_le_right u T))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans
      (by rw [ENNReal.toReal_ofReal (hA0 ω ▸ hA_mono ω bot_le)])
  intro K hK
  exact jordan_ennreal_eq_and_measurable νPos νNeg hfinPos hfinNeg hS0 hA0
    (fun ω u ↦ (hν_sum_sub ω u).2) hν_meas hS_int hA_int hS_int_le hA_int_le
    hPos_int hNeg_int hV_eq hV_mart hK

/-- Splitting a deterministic `stieltjesProcessIntegral` at time `t ≤ T` as the difference of
Lebesgue integrals over `(0, t]` against `νPos` and `νNeg`. -/
lemma stieltjesProcessIntegral_eq_sub_of_jordan
    {H S A V : ℝ≥0 → ℝ} (hS_mono : Monotone S) (hS_rc : ∀ t, ContinuousWithinAt S (Ici t) t)
    (hA_mono : Monotone A) (hA_rc : ∀ t, ContinuousWithinAt A (Ici t) t)
    {T t : ℝ≥0} (ht : t ≤ T) (hV_eq : ∀ s ≤ T, V s = S s - A s)
    (hH_int : IntegrableOn (fun r : ℝ ↦ H r.toNNReal) (Ioc 0 (T : ℝ))
      (((clampedStieltjes S hS_mono hS_rc T).measure.restrict (Ioc 0 (T : ℝ)) -
        (clampedStieltjes A hA_mono hA_rc T).measure.restrict (Ioc 0 (T : ℝ))) +
        ((clampedStieltjes A hA_mono hA_rc T).measure.restrict (Ioc 0 (T : ℝ)) -
          (clampedStieltjes S hS_mono hS_rc T).measure.restrict (Ioc 0 (T : ℝ))))) :
    let μS : Measure ℝ := (clampedStieltjes S hS_mono hS_rc T).measure.restrict (Ioc 0 (T : ℝ))
    let μA : Measure ℝ := (clampedStieltjes A hA_mono hA_rc T).measure.restrict (Ioc 0 (T : ℝ))
    stieltjesProcessIntegral (fun s _ ↦ H s) (fun s _ ↦ V s) t () =
      (∫ r in Ioc 0 (t : ℝ), H r.toNNReal ∂(μS - μA)) -
        (∫ r in Ioc 0 (t : ℝ), H r.toNNReal ∂(μA - μS)) := by
  intro μS μA
  have hfinS : IsFiniteMeasure μS := by
    have := isFiniteMeasure_clampedStieltjes S hS_mono hS_rc T; infer_instance
  have hfinA : IsFiniteMeasure μA := by
    have := isFiniteMeasure_clampedStieltjes A hA_mono hA_rc T; infer_instance
  have hfinPos : IsFiniteMeasure (μS - μA) := isFiniteMeasure_of_le μS Measure.sub_le
  have hfinNeg : IsFiniteMeasure (μA - μS) := isFiniteMeasure_of_le μA Measure.sub_le
  have hV_bv : BoundedVariationOn (fun r : ℝ ↦ S r.toNNReal - A r.toNNReal) (Icc 0 (T : ℝ)) :=
    (monotone_boundedVariationOn_Icc S hS_mono T).sub
      (monotone_boundedVariationOn_Icc A hA_mono T)
  have hV_bv_V : BoundedVariationOn (fun r : ℝ ↦ V r.toNNReal) (Icc 0 (T : ℝ)) :=
    hV_bv.congr fun r hr ↦ (hV_eq r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)).symm
  have hVt_bv : BoundedVariationOn (fun r : ℝ ↦ V r.toNNReal) (Icc 0 (t : ℝ)) :=
    hV_bv_V.mono (Icc_subset_Icc le_rfl (NNReal.coe_le_coe.mpr ht))
  have hvm_T : hV_bv_V.vectorMeasureIcc T.coe_nonneg =
      (μS - μA).toSignedMeasure - (μA - μS).toSignedMeasure := by
    rw [← vectorMeasureIcc_sub_eq_toSignedMeasure_sub hS_mono hS_rc hA_mono hA_rc T]
    exact hV_bv_V.vectorMeasureIcc_congr hV_bv T.coe_nonneg
      fun r hr ↦ hV_eq r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)
  have hrc : ∀ x ∈ Icc 0 (T : ℝ),
      ContinuousWithinAt (fun r : ℝ ↦ V r.toNNReal) (Icc x (T : ℝ)) x := fun x hx ↦
    (((isRightContinuous_comp_toNNReal hS_rc x).sub
      (isRightContinuous_comp_toNNReal hA_rc x)).mono
        fun _ (hy : _ ∈ Icc x (T : ℝ)) ↦ hy.1).congr_of_eventuallyEq
      (eventually_nhdsWithin_iff.mpr (.of_forall fun y hy ↦
        hV_eq y.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hy.2)))
      (hV_eq x.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hx.2))
  have hvm_t : hVt_bv.vectorMeasureIcc t.coe_nonneg =
      ((μS - μA).restrict (Ioc 0 (t : ℝ))).toSignedMeasure -
        ((μA - μS).restrict (Ioc 0 (t : ℝ))).toSignedMeasure := by
    have hrest := (hV_bv_V.vectorMeasureIcc_restrict_Ioc T.coe_nonneg hrc
      ⟨le_rfl, T.coe_nonneg⟩ ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩ t.coe_nonneg).symm
    rw [hrest, hvm_T, VectorMeasure.restrict_sub,
      @Measure.toSignedMeasure_restrict_eq_restrict_toSignedMeasure ℝ _ (μS - μA) hfinPos
        (Ioc 0 (t : ℝ)) measurableSet_Ioc,
      @Measure.toSignedMeasure_restrict_eq_restrict_toSignedMeasure ℝ _ (μA - μS) hfinNeg
        (Ioc 0 (t : ℝ)) measurableSet_Ioc]
  have hH_pos : Integrable (fun r : ℝ ↦ H r.toNNReal) ((μS - μA).restrict (Ioc 0 (t : ℝ))) :=
    (hH_int.mono_measure (Measure.le_add_right le_rfl)).mono_set
      (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ht))
  have hH_neg : Integrable (fun r : ℝ ↦ H r.toNNReal) ((μA - μS).restrict (Ioc 0 (t : ℝ))) :=
    (hH_int.mono_measure (Measure.le_add_left le_rfl)).mono_set
      (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ht))
  rw [stieltjesProcessIntegral_def, dite_eq_left hVt_bv,
    ← VectorMeasure.integral_indicator measurableSet_Ioc]
  have hset : (Ioc 0 (t : ℝ)).indicator (fun r : ℝ ↦ H r.toNNReal) =ᵐ[
      (hVt_bv.vectorMeasureIcc t.coe_nonneg).variation]
      fun r : ℝ ↦ H r.toNNReal := by
    rw [hvm_t, ← SignedMeasure.totalVariation_eq_variation]
    have hvar_le :
        (((μS - μA).restrict (Ioc 0 (t : ℝ))).toSignedMeasure -
          ((μA - μS).restrict (Ioc 0 (t : ℝ))).toSignedMeasure).variation ≤
          (μS - μA).restrict (Ioc 0 (t : ℝ)) + (μA - μS).restrict (Ioc 0 (t : ℝ)) := by
      refine (VectorMeasure.variation_sub_le).trans ?_
      simp [Measure.variation_toSignedMeasure]
    rw [SignedMeasure.totalVariation_eq_variation]
    refine (Measure.absolutelyContinuous_of_le hvar_le).ae_eq ?_
    filter_upwards [ae_add_measure_iff.mpr
      ⟨ae_restrict_mem measurableSet_Ioc, ae_restrict_mem measurableSet_Ioc⟩] with r hr
    exact Set.indicator_of_mem hr _
  rw [VectorMeasure.integral_congr_ae hset, hvm_t]
  exact MeasureTheory.VectorMeasure.integral_mul_toSignedMeasure_sub hH_pos hH_neg

end JordanAndPredictable

end ProbabilityTheory
