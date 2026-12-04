/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Compact Embedding of Fractional Sobolev Spaces $W^{s, 1}(a, b)$ into $L^1(a, b)$

One-dimensional fractional Sobolev spaces $W^{s, 1}(a, b)$ of order $s \in (0, 1)$ on bounded
open intervals $(a, b) \subset \mathbb{R}$, piecewise-constant Steklov interval averaging, the
fractional Rellich–Kondrachov compact embedding $W^{s, 1}(a, b) \hookrightarrow L^1(a, b)$,
the algebraic power inequality $|x - y|^n \le |x^n - y^n|$ ($x, y \ge 0$, $n \ge 1$) yielding
$W^{s/n, n}(a, b)$ control from $u^n \in W^{s, 1}(a, b)$, and non-vacuity / sharpness witnesses on
`(0, 1)`.

## Main declarations

* `MeasureTheory.slobodeckijL1Energy`, `MeasureTheory.slobodeckijL1Seminorm`,
  `MeasureTheory.MemSlobodeckijL1`, `MeasureTheory.slobodeckijLpEnergy`:
  $W^{s, 1}(a, b)$ and $W^{s, p}(a, b)$ Gagliardo–Slobodeckij energies, seminorms, and
  membership predicate.
* `MeasureTheory.piecewiseAvgInterval`,
  `MeasureTheory.eLpNorm_one_sub_piecewiseAvgInterval_le`:
  uniform $m$-cell piecewise-constant interval averaging and quantitative $O(h^s)$ approximation
  in $L^1(a, b)$.
* `MeasureTheory.totallyBounded_memLp_one_of_slobodeckijL1Energy_le`,
  `MeasureTheory.exists_subseq_tendsto_of_slobodeckijL1Energy_le`:
  fractional Rellich–Kondrachov total boundedness in `Lp ℝ 1 (volume.restrict (Ioo a b))` and
  sequential compactness with simultaneous `L¹`, `a.e.`, and lower-semicontinuous energy bounds.
* `MeasureTheory.abs_sub_pow_le_abs_pow_sub`,
  `MeasureTheory.slobodeckijLpEnergy_le_slobodeckijL1Energy_pow`:
  algebraic power inequality and $W^{s/n, n}(a, b)$ energy domination by $W^{s, 1}(a, b)$ of
  $u^n$.
* `MeasureTheory.memSlobodeckijL1_id_Ioo_zero_one`,
  `MeasureTheory.exists_bounded_slobodeckijL1_seq_Ioo_zero_one`,
  `MeasureTheory.exists_integrableOn_not_memSlobodeckijL1`,
  `MeasureTheory.rademacherSeq`, `MeasureTheory.not_totallyBounded_rademacherSeq`:
  non-vacuity and sharpness witnesses on `(0, 1)`.
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Filter Metric Set Topology
open scoped ENNReal NNReal

/-! ### Private elementary helpers -/

section Helpers

private lemma exists_sm_ae_eq_Ioo {a b : ℝ} {u : ℝ → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo a b))) :
    ∃ u₀ : ℝ → ℝ, StronglyMeasurable u₀ ∧ u =ᵐ[volume.restrict (Ioo a b)] u₀ := by
  refine ⟨(Ioo a b).indicator (hu.mk u), hu.stronglyMeasurable_mk.indicator measurableSet_Ioo, ?_⟩
  filter_upwards [hu.ae_eq_mk, ae_restrict_mem measurableSet_Ioo] with x hx hm; simp [hx, hm]

private lemma measurable_slobodeckijL1Kernel (s : ℝ) {u : ℝ → ℝ} (hu : StronglyMeasurable u) :
    Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (|u p.1 - u p.2| / |p.1 - p.2| ^ (1 + s)) :=
  ((continuous_abs.measurable.comp
    ((hu.measurable.comp measurable_fst).sub (hu.measurable.comp measurable_snd))).div
    ((continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).pow_const
      (1 + s))).ennreal_ofReal

private lemma aemeasurable_lintegral_slobodeckijL1Kernel (s a b : ℝ) {u : ℝ → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo a b))) :
    AEMeasurable (fun x ↦ ∫⁻ y in Ioo a b, ENNReal.ofReal (|u x - u y| / |x - y| ^ (1 + s)))
      (volume.restrict (Ioo a b)) := by
  rcases exists_sm_ae_eq_Ioo hu with ⟨u₀, hu₀, hu_ae⟩
  refine Measurable.aemeasurable
    ((measurable_slobodeckijL1Kernel s hu₀).lintegral_prod_right'
      (ν := volume.restrict (Ioo a b))) |>.congr ?_
  filter_upwards [hu_ae] with x hx
  exact lintegral_congr_ae (hu_ae.mono fun y hy ↦ by dsimp only; rw [hx, hy])

private lemma map_volume_restrict_Ioo_mul_left {a b c : ℝ} (hc : 0 < c) :
    Measure.map (c * ·) (volume.restrict (Ioo a b)) =
      ENNReal.ofReal c⁻¹ • volume.restrict (Ioo (c * a) (c * b)) := by
  ext t ht
  rw [Measure.map_apply (measurable_const_mul c) ht,
    Measure.restrict_apply ((measurable_const_mul c) ht), smul_apply,
    Measure.restrict_apply ht, smul_eq_mul]
  have hpre : (c * ·) ⁻¹' t ∩ Ioo a b = (c * ·) ⁻¹' (t ∩ Ioo (c * a) (c * b)) := by
    ext x; simp [mul_lt_mul_iff_right₀ hc]
  rw [hpre, Real.volume_preimage_mul_left hc.ne', abs_of_pos (inv_pos.mpr hc)]

private lemma subinterval_subset_Ico {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m)
    {k : ℕ} (hk : k < m) :
    Ico (a + (k : ℝ) * ((b - a) / m)) (a + ((k : ℝ) + 1) * ((b - a) / m)) ⊆ Ico a b := by
  intro x hx
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hh_pos : 0 < (b - a) / m := div_pos (sub_pos.mpr hab) hm_pos
  have hk1 : ((k : ℝ) + 1) ≤ m := by exact_mod_cast Nat.succ_le_of_lt hk
  have hright : ((k : ℝ) + 1) * ((b - a) / m) ≤ b - a :=
    (mul_le_mul_of_nonneg_right hk1 hh_pos.le).trans_eq (mul_div_cancel₀ _ hm_pos.ne')
  exact ⟨by linarith [hx.1, mul_nonneg (Nat.cast_nonneg k) hh_pos.le], by linarith [hx.2]⟩

private lemma subinterval_disjoint (a b : ℝ) (m : ℕ) {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (Ico (a + (j : ℝ) * ((b - a) / m)) (a + ((j : ℝ) + 1) * ((b - a) / m)))
      (Ico (a + (k : ℝ) * ((b - a) / m)) (a + ((k : ℝ) + 1) * ((b - a) / m))) := by
  rw [Set.disjoint_left]; intro x hxj hxk
  rcases le_or_gt b a with hba | hab
  · have hnonpos : (b - a) / m ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hba) (Nat.cast_nonneg m)
    linarith [hxj.1, hxj.2]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp at hxj
  have hh_pos : 0 < (b - a) / m :=
    div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0))
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hj1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hxj.2, hxk.1, mul_le_mul_of_nonneg_right hj1 hh_pos.le]
  · have hk1 : (k : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [hxk.2, hxj.1, mul_le_mul_of_nonneg_right hk1 hh_pos.le]

private lemma iUnion_subinterval_eq_Ico {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m) :
    (⋃ k ∈ Finset.range m,
      Ico (a + (k : ℝ) * ((b - a) / m)) (a + ((k : ℝ) + 1) * ((b - a) / m))) = Ico a b := by
  refine Subset.antisymm (iUnion₂_subset fun k hk ↦
    subinterval_subset_Ico hab hm (Finset.mem_range.mp hk)) fun x hx ↦ ?_
  have hh_pos : 0 < (b - a) / m := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hm)
  set k : ℕ := ⌊(x - a) / ((b - a) / m)⌋₊
  have hq : 0 ≤ (x - a) / ((b - a) / m) := div_nonneg (sub_nonneg.mpr hx.1) hh_pos.le
  have hk_lt_m : k < m := (Nat.floor_lt hq).2 <|
    calc (x - a) / ((b - a) / m) < (b - a) / ((b - a) / m) := by gcongr; linarith [hx.2]
      _ = m := by field_simp [(sub_pos.mpr hab).ne']
  have hk_le : (k : ℝ) ≤ (x - a) / ((b - a) / m) := Nat.floor_le hq
  have hk_lt : (x - a) / ((b - a) / m) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  exact mem_biUnion (Finset.mem_range.mpr hk_lt_m)
    ⟨by linarith [(le_div_iff₀ hh_pos).mp hk_le], by linarith [(div_lt_iff₀ hh_pos).mp hk_lt]⟩

private lemma restrict_subinterval_le_Ioo {a b : ℝ} (hab : a < b) {m k : ℕ} (hm : 0 < m)
    (hk : k < m) :
    volume.restrict (Ico (a + (k : ℝ) * ((b - a) / m)) (a + ((k : ℝ) + 1) * ((b - a) / m))) ≤
      volume.restrict (Ioo a b) := by
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ico (a := a) (b := b)).symm]
  exact Measure.restrict_mono (subinterval_subset_Ico hab hm hk) le_rfl

private lemma norm_Lp_one_Ioo_eq_integral_abs {a b : ℝ} (f : Lp ℝ 1 (volume.restrict (Ioo a b))) :
    ‖f‖ = ∫ x in Ioo a b, |f x| := by
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
  have hf_int : Integrable (fun x ↦ |f x|) (volume.restrict (Ioo a b)) :=
    ((Lp.memLp f).integrable le_rfl).norm
  have heq : (∫⁻ x in Ioo a b, ‖f x‖ₑ) = ∫⁻ x in Ioo a b, ENNReal.ofReal |f x| :=
    lintegral_congr fun x ↦ Real.eNorm_eq_ofReal_abs (f x)
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]

end Helpers

/-! ### Fractional $W^{s, 1}(a, b)$ and $W^{s, p}(a, b)$ Energies -/

section Energies

/-- The Gagliardo–Slobodeckij $W^{s, 1}(a, b)$ energy of `u : ℝ → ℝ` on `(a, b)`:
$\int_a^b \int_a^b \frac{|u(x) - u(y)|}{|x - y|^{1 + s}}\,dy\,dx \in [0, \infty]$. -/
def slobodeckijL1Energy (s a b : ℝ) (u : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioo a b, ∫⁻ y in Ioo a b, ENNReal.ofReal (|u x - u y| / |x - y| ^ (1 + s))

theorem slobodeckijL1Energy_def (s a b : ℝ) (u : ℝ → ℝ) :
    slobodeckijL1Energy s a b u =
      ∫⁻ x in Ioo a b, ∫⁻ y in Ioo a b, ENNReal.ofReal (|u x - u y| / |x - y| ^ (1 + s)) :=
  rfl

/-- The real-valued Gagliardo–Slobodeckij $W^{s, 1}(a, b)$ seminorm of `u : ℝ → ℝ`. -/
def slobodeckijL1Seminorm (s a b : ℝ) (u : ℝ → ℝ) : ℝ :=
  (slobodeckijL1Energy s a b u).toReal

theorem slobodeckijL1Seminorm_def (s a b : ℝ) (u : ℝ → ℝ) :
    slobodeckijL1Seminorm s a b u = (slobodeckijL1Energy s a b u).toReal :=
  rfl

/-- Nonnegativity of `slobodeckijL1Seminorm`. -/
theorem slobodeckijL1Seminorm_nonneg (s a b : ℝ) (u : ℝ → ℝ) :
    0 ≤ slobodeckijL1Seminorm s a b u :=
  ENNReal.toReal_nonneg

/-- Membership of `u : ℝ → ℝ` in $W^{s, 1}(a, b)$: `u ∈ L¹(a, b)` with finite $W^{s, 1}$
Slobodeckij energy. -/
def MemSlobodeckijL1 (s a b : ℝ) (u : ℝ → ℝ) : Prop :=
  MemLp u 1 (volume.restrict (Ioo a b)) ∧ slobodeckijL1Energy s a b u < ⊤

@[simp, grind =]
theorem memSlobodeckijL1_iff (s a b : ℝ) (u : ℝ → ℝ) :
    MemSlobodeckijL1 s a b u ↔
      MemLp u 1 (volume.restrict (Ioo a b)) ∧ slobodeckijL1Energy s a b u < ⊤ :=
  Iff.rfl

/-- Almost-everywhere congruence on `(a, b)` for `slobodeckijL1Energy`. -/
theorem slobodeckijL1Energy_congr_ae {s a b : ℝ} {u v : ℝ → ℝ}
    (h : u =ᵐ[volume.restrict (Ioo a b)] v) :
    slobodeckijL1Energy s a b u = slobodeckijL1Energy s a b v := by
  simp only [slobodeckijL1Energy_def]
  exact lintegral_congr_ae (h.mono fun _ hx ↦
    lintegral_congr_ae (h.mono fun _ hy ↦ by dsimp only; rw [hx, hy]))

/-- Almost-everywhere congruence on `(a, b)` for `slobodeckijL1Seminorm`. -/
theorem slobodeckijL1Seminorm_congr_ae {s a b : ℝ} {u v : ℝ → ℝ}
    (h : u =ᵐ[volume.restrict (Ioo a b)] v) :
    slobodeckijL1Seminorm s a b u = slobodeckijL1Seminorm s a b v := by
  simp only [slobodeckijL1Seminorm_def, slobodeckijL1Energy_congr_ae h]

/-- Almost-everywhere congruence on `(a, b)` for `MemSlobodeckijL1`. -/
theorem memSlobodeckijL1_congr_ae {s a b : ℝ} {u v : ℝ → ℝ}
    (h : u =ᵐ[volume.restrict (Ioo a b)] v) :
    MemSlobodeckijL1 s a b u ↔ MemSlobodeckijL1 s a b v := by
  simp only [memSlobodeckijL1_iff, slobodeckijL1Energy_congr_ae h, memLp_congr_ae h]

@[simp]
theorem slobodeckijL1Energy_const (s a b c : ℝ) :
    slobodeckijL1Energy s a b (fun _ ↦ c) = 0 := by
  simp [slobodeckijL1Energy_def]

@[simp, grind =]
theorem slobodeckijL1Energy_zero (s a b : ℝ) :
    slobodeckijL1Energy s a b 0 = 0 := by
  simp [slobodeckijL1Energy_def]

@[simp]
theorem slobodeckijL1Seminorm_const (s a b c : ℝ) :
    slobodeckijL1Seminorm s a b (fun _ ↦ c) = 0 := by
  simp [slobodeckijL1Seminorm_def]

@[simp, grind =]
theorem slobodeckijL1Seminorm_zero (s a b : ℝ) :
    slobodeckijL1Seminorm s a b 0 = 0 := by
  simp [slobodeckijL1Seminorm_def]

@[simp, grind =]
theorem slobodeckijL1Energy_neg (s a b : ℝ) (u : ℝ → ℝ) :
    slobodeckijL1Energy s a b (-u) = slobodeckijL1Energy s a b u := by
  simp only [slobodeckijL1Energy_def, Pi.neg_apply]
  congr 1; ext x; congr 1; ext y
  rw [show -u x - -u y = -(u x - u y) by ring, abs_neg]

@[simp, grind =]
theorem slobodeckijL1Seminorm_neg (s a b : ℝ) (u : ℝ → ℝ) :
    slobodeckijL1Seminorm s a b (-u) = slobodeckijL1Seminorm s a b u := by
  simp [slobodeckijL1Seminorm_def]

@[simp, grind =]
theorem slobodeckijL1Energy_smul (s a b c : ℝ) (u : ℝ → ℝ) :
    slobodeckijL1Energy s a b (c • u) = ENNReal.ofReal |c| * slobodeckijL1Energy s a b u := by
  simp only [slobodeckijL1Energy_def, Pi.smul_apply, smul_eq_mul]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y ↦ ?_
  rw [← mul_sub, abs_mul, mul_div_assoc, ENNReal.ofReal_mul (abs_nonneg c)]

@[simp, grind =]
theorem slobodeckijL1Seminorm_smul (s a b c : ℝ) (u : ℝ → ℝ) :
    slobodeckijL1Seminorm s a b (c • u) = |c| * slobodeckijL1Seminorm s a b u := by
  simp [slobodeckijL1Seminorm_def, ENNReal.toReal_mul, abs_nonneg]

/-- Exact finite-energy conversion between `slobodeckijL1Seminorm` and `slobodeckijL1Energy`. -/
theorem ofReal_slobodeckijL1Seminorm {s a b : ℝ} {u : ℝ → ℝ}
    (hu : slobodeckijL1Energy s a b u < ⊤) :
    ENNReal.ofReal (slobodeckijL1Seminorm s a b u) = slobodeckijL1Energy s a b u :=
  ENNReal.ofReal_toReal hu.ne

/-- Subadditivity of `slobodeckijL1Energy` on `(a, b)`. -/
theorem slobodeckijL1Energy_add_le {s a b : ℝ} {u v : ℝ → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo a b)))
    (hv : AEStronglyMeasurable v (volume.restrict (Ioo a b))) :
    slobodeckijL1Energy s a b (u + v) ≤
      slobodeckijL1Energy s a b u + slobodeckijL1Energy s a b v := by
  rcases exists_sm_ae_eq_Ioo hu with ⟨u₀, hu₀, hu_ae⟩
  rcases exists_sm_ae_eq_Ioo hv with ⟨v₀, _, hv_ae⟩
  rw [slobodeckijL1Energy_congr_ae (hu_ae.add hv_ae), slobodeckijL1Energy_congr_ae hu_ae,
    slobodeckijL1Energy_congr_ae hv_ae, slobodeckijL1Energy_def, slobodeckijL1Energy_def,
    slobodeckijL1Energy_def,
    ← lintegral_add_left ((measurable_slobodeckijL1Kernel s hu₀).lintegral_prod_right'
      (ν := volume.restrict (Ioo a b)))]
  refine lintegral_mono fun x ↦ ?_
  have hu_meas_y : Measurable (fun y ↦ ENNReal.ofReal (|u₀ x - u₀ y| / |x - y| ^ (1 + s))) :=
    (measurable_slobodeckijL1Kernel s hu₀).comp (measurable_const.prodMk measurable_id)
  dsimp only
  rw [← lintegral_add_left hu_meas_y]
  refine lintegral_mono fun y ↦ ?_
  rw [← ENNReal.ofReal_add (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
    (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)), ← add_div]
  refine ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _))
  simpa [Pi.add_apply, add_sub_add_comm] using abs_add_le (u₀ x - u₀ y) (v₀ x - v₀ y)

/-- Dilation scaling of `slobodeckijL1Energy` under `x ↦ x / c` for `c > 0` and any
`s, a, b : ℝ`. -/
theorem slobodeckijL1Energy_scaling {s a b c : ℝ} (hc : 0 < c) (u : ℝ → ℝ) :
    slobodeckijL1Energy s (c * a) (c * b) (fun x ↦ u (x / c)) =
      ENNReal.ofReal (c ^ (1 - s)) * slobodeckijL1Energy s a b u := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv
  have he_fun : (⇑e : ℝ → ℝ) = fun x ↦ c * x := rfl
  have hmap := map_volume_restrict_Ioo_mul_left (a := a) (b := b) hc
  have hinner (x : ℝ) :
      (∫⁻ y in Ioo (c * a) (c * b), ENNReal.ofReal (|u (x / c) - u (y / c)| / |x - y| ^ (1 + s))) =
        ENNReal.ofReal c * ∫⁻ y' in Ioo a b,
          ENNReal.ofReal (|u (x / c) - u y'| / |x - c * y'| ^ (1 + s)) := by
    let g : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (|u (x / c) - u (y / c)| / |x - y| ^ (1 + s))
    have h1 := (lintegral_map_equiv g e (μ := volume.restrict (Ioo a b))).symm
    have he_eq : (fun y' ↦ g (e y')) =
        fun y' ↦ ENNReal.ofReal (|u (x / c) - u y'| / |x - c * y'| ^ (1 + s)) := by
      ext y'; change g (c * y') = _; dsimp only [g]; rw [mul_div_cancel_left₀ _ hc.ne']
    rw [he_eq, he_fun, hmap, lintegral_smul_measure] at h1
    rw [h1, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
      ENNReal.ofReal_one, one_mul]
  simp only [slobodeckijL1Energy_def]
  simp_rw [hinner, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have houter : (∫⁻ x in Ioo (c * a) (c * b), ∫⁻ y' in Ioo a b,
      ENNReal.ofReal (|u (x / c) - u y'| / |x - c * y'| ^ (1 + s))) =
      ENNReal.ofReal c * ∫⁻ x' in Ioo a b, ∫⁻ y' in Ioo a b,
        ENNReal.ofReal (|u x' - u y'| / |c * x' - c * y'| ^ (1 + s)) := by
    let G : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ y' in Ioo a b,
      ENNReal.ofReal (|u (x / c) - u y'| / |x - c * y'| ^ (1 + s))
    have h1 := (lintegral_map_equiv G e (μ := volume.restrict (Ioo a b))).symm
    have hG_eq : (fun x' ↦ G (e x')) = fun x' ↦ ∫⁻ y' in Ioo a b,
        ENNReal.ofReal (|u x' - u y'| / |c * x' - c * y'| ^ (1 + s)) := by
      ext x'; change G (c * x') = _; dsimp only [G]; simp_rw [mul_div_cancel_left₀ _ hc.ne']
    rw [hG_eq, he_fun, hmap, lintegral_smul_measure] at h1
    rw [h1, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
      ENNReal.ofReal_one, one_mul]
  rw [houter, ← mul_assoc]
  have hc2 : ENNReal.ofReal c * ENNReal.ofReal c ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [← lintegral_const_mul' _ _ hc2]
  conv_rhs => rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x' ↦ ?_
  rw [← lintegral_const_mul' _ _ hc2]
  conv_rhs => rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y' ↦ ?_
  rw [← mul_sub, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _),
    ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (mul_nonneg hc.le hc.le),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]
  congr 1
  have hpow : c * c / c ^ (1 + s) = c ^ (1 - s) := by
    rw [show c * c = c ^ (2 : ℝ) by rw [Real.rpow_two, sq], ← Real.rpow_sub hc]; ring_nf
  rcases eq_or_ne (|x' - y'| ^ (1 + s)) 0 with h0 | hne
  · simp [h0]
  · rw [← hpow]; ring

/-- Dilation scaling of `slobodeckijL1Seminorm` under `x ↦ x / c` for `c > 0` and any
`s, a, b : ℝ`. -/
theorem slobodeckijL1Seminorm_scaling {s a b c : ℝ} (hc : 0 < c) (u : ℝ → ℝ) :
    slobodeckijL1Seminorm s (c * a) (c * b) (fun x ↦ u (x / c)) =
      c ^ (1 - s) * slobodeckijL1Seminorm s a b u := by
  rw [slobodeckijL1Seminorm_def, slobodeckijL1Energy_scaling hc u,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hc.le _),
    slobodeckijL1Seminorm_def]

/-- The $p$-th power of the $W^{s, p}(a, b)$ Gagliardo–Slobodeckij seminorm of `u : ℝ → ℝ` on
`(a, b)`. -/
def slobodeckijLpEnergy (p s a b : ℝ) (u : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioo a b, ∫⁻ y in Ioo a b, ENNReal.ofReal (|u x - u y| ^ p / |x - y| ^ (1 + p * s))

theorem slobodeckijLpEnergy_def (p s a b : ℝ) (u : ℝ → ℝ) :
    slobodeckijLpEnergy p s a b u =
      ∫⁻ x in Ioo a b, ∫⁻ y in Ioo a b, ENNReal.ofReal (|u x - u y| ^ p / |x - y| ^ (1 + p * s)) :=
  rfl

@[simp, grind =]
theorem slobodeckijLpEnergy_one (s a b : ℝ) (u : ℝ → ℝ) :
    slobodeckijLpEnergy 1 s a b u = slobodeckijL1Energy s a b u := by
  simp [slobodeckijLpEnergy_def, slobodeckijL1Energy_def]

/-- Almost-everywhere congruence on `(a, b)` for `slobodeckijLpEnergy`. -/
theorem slobodeckijLpEnergy_congr_ae {p s a b : ℝ} {u v : ℝ → ℝ}
    (h : u =ᵐ[volume.restrict (Ioo a b)] v) :
    slobodeckijLpEnergy p s a b u = slobodeckijLpEnergy p s a b v := by
  simp only [slobodeckijLpEnergy_def]
  exact lintegral_congr_ae (h.mono fun _ hx ↦
    lintegral_congr_ae (h.mono fun _ hy ↦ by dsimp only; rw [hx, hy]))

/-- Fatou lower semicontinuity for `slobodeckijL1Energy` under almost-everywhere convergence on
`(a, b)`. -/
theorem slobodeckijL1Energy_le_liminf (s a b : ℝ) {u : ℕ → ℝ → ℝ} {v : ℝ → ℝ}
    (hu : ∀ k, AEStronglyMeasurable (u k) (volume.restrict (Ioo a b)))
    (hlim : ∀ᵐ x ∂volume.restrict (Ioo a b), Tendsto (fun k ↦ u k x) atTop (𝓝 (v x))) :
    slobodeckijL1Energy s a b v ≤ liminf (fun k ↦ slobodeckijL1Energy s a b (u k)) atTop := by
  let μ := volume.restrict (Ioo a b)
  let F : ℕ → ℝ → ℝ → ℝ≥0∞ := fun k x y ↦ ENNReal.ofReal (|u k x - u k y| / |x - y| ^ (1 + s))
  let G : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (|v x - v y| / |x - y| ^ (1 + s))
  have hinner : ∀ᵐ x ∂μ, G x ≤ᵐ[μ] fun y ↦ liminf (fun k ↦ F k x y) atTop := by
    filter_upwards [hlim] with x hx
    filter_upwards [hlim] with y hy
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hx.sub hy).abs.div_const (|x - y| ^ (1 + s)))).liminf_eq.ge
  have hstep1 : ∀ᵐ x ∂μ, ∫⁻ y, G x y ∂μ ≤ liminf (fun k ↦ ∫⁻ y, F k x y ∂μ) atTop := by
    filter_upwards [hinner] with x hx
    refine (lintegral_mono_ae hx).trans (lintegral_liminf_le' fun k ↦ ?_)
    rcases exists_sm_ae_eq_Ioo (hu k) with ⟨u₀, hu₀, hu₀_ae⟩
    let g : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (|u k x - u₀ y| / |x - y| ^ (1 + s))
    have hg_meas : Measurable g :=
      ((continuous_abs.measurable.comp (measurable_const.sub hu₀.measurable)).div
        ((continuous_abs.measurable.comp (measurable_const.sub measurable_id)).pow_const
          (1 + s))).ennreal_ofReal
    exact hg_meas.aemeasurable.congr (hu₀_ae.mono fun y hy ↦ by dsimp only [F, g]; rw [hy])
  calc slobodeckijL1Energy s a b v
      = ∫⁻ x, ∫⁻ y, G x y ∂μ ∂μ := rfl
    _ ≤ ∫⁻ x, liminf (fun k ↦ ∫⁻ y, F k x y ∂μ) atTop ∂μ := lintegral_mono_ae hstep1
    _ ≤ liminf (fun k ↦ ∫⁻ x, ∫⁻ y, F k x y ∂μ ∂μ) atTop :=
        lintegral_liminf_le' fun k ↦ aemeasurable_lintegral_slobodeckijL1Kernel s a b (hu k)
    _ = liminf (fun k ↦ slobodeckijL1Energy s a b (u k)) atTop := rfl

end Energies

/-! ### Piecewise-Constant Interval Averages and $L^1$ Approximation -/

section PiecewiseAverage

/-- Piecewise-constant average of `u : ℝ → ℝ` over the `m` uniform subintervals of `[a, b)` of
length `h = (b - a) / m`. -/
def piecewiseAvgInterval (a b : ℝ) (m : ℕ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  let h := (b - a) / m
  ∑ k ∈ Finset.range m,
    (Ico (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h)).indicator
      (fun _ ↦ h⁻¹ * ∫ y in Ico (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h), u y) x

theorem piecewiseAvgInterval_def (a b : ℝ) (m : ℕ) (u : ℝ → ℝ) (x : ℝ) :
    piecewiseAvgInterval a b m u x =
      let h := (b - a) / m
      ∑ k ∈ Finset.range m,
        (Ico (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h)).indicator
          (fun _ ↦ h⁻¹ * ∫ y in Ico (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h), u y) x :=
  rfl

@[simp, grind =]
theorem piecewiseAvgInterval_zero_cells (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    piecewiseAvgInterval a b 0 u x = 0 := by
  simp [piecewiseAvgInterval_def]

@[simp, grind =]
theorem piecewiseAvgInterval_zero (a b : ℝ) (m : ℕ) (x : ℝ) :
    piecewiseAvgInterval a b m 0 x = 0 := by
  simp [piecewiseAvgInterval_def]

/-- Evaluation of `piecewiseAvgInterval` on the `k`-th subinterval. -/
theorem piecewiseAvgInterval_eq_of_mem {a b : ℝ} {m k : ℕ} (hk : k < m) (u : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ Ico (a + (k : ℝ) * ((b - a) / m)) (a + ((k : ℝ) + 1) * ((b - a) / m))) :
    piecewiseAvgInterval a b m u x =
      ((b - a) / m)⁻¹ *
        ∫ y in Ico (a + (k : ℝ) * ((b - a) / m)) (a + ((k : ℝ) + 1) * ((b - a) / m)), u y := by
  rw [piecewiseAvgInterval_def, Finset.sum_eq_single k
    (fun j _ hjk ↦ indicator_of_notMem (Set.disjoint_left.mp
      (subinterval_disjoint a b m hjk.symm) hx) _)
    (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr hk))), indicator_of_mem hx]

/-- Almost-everywhere congruence on `(a, b)` for `piecewiseAvgInterval`. -/
theorem piecewiseAvgInterval_congr_ae {a b : ℝ} (m : ℕ) {u v : ℝ → ℝ}
    (h : u =ᵐ[volume.restrict (Ioo a b)] v) :
    piecewiseAvgInterval a b m u = piecewiseAvgInterval a b m v := by
  ext x
  rcases le_or_gt b a with hba | hab
  · simp only [piecewiseAvgInterval_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnonpos : (b - a) / m ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hba) (Nat.cast_nonneg m)
    rw [Ico_eq_empty (not_lt.mpr (by linarith))]; simp
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  simp only [piecewiseAvgInterval_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_congr_ae (ae_mono (restrict_subinterval_le_Ioo hab (Nat.pos_of_ne_zero hm0)
    (Finset.mem_range.mp hk)) h)]

/-- Quantitative $L^1(a, b)$ approximation by $m$-cell piecewise-constant interval averages for
`a < b` and `0 < s`: $\int_a^b |u(x) - \overline{u}_m(x)|\,dx \le h^s [u]_{W^{s, 1}(a, b)}$
where $h = (b - a) / m$. -/
theorem eLpNorm_one_sub_piecewiseAvgInterval_le {s a b : ℝ} (hab : a < b)
    (hs0 : 0 < s) {m : ℕ} (hm : 0 < m) {u : ℝ → ℝ}
    (hu : IntegrableOn u (Ioo a b) volume) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal |u x - piecewiseAvgInterval a b m u x| ≤
      ENNReal.ofReal (((b - a) / m) ^ s) * slobodeckijL1Energy s a b u := by
  let h : ℝ := (b - a) / m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hm_pos
  let cell : ℕ → Set ℝ := fun k ↦ Ico (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h)
  let cellIoo : ℕ → Set ℝ := fun k ↦ cell k ∩ Ioo a b
  have hcellIoo_meas : ∀ k, MeasurableSet (cellIoo k) := fun _ ↦
    measurableSet_Ico.inter measurableSet_Ioo
  have hcellIoo_disj : Set.PairwiseDisjoint (↑(Finset.range m)) cellIoo := fun j _ k _ hjk ↦
    (subinterval_disjoint a b m hjk).mono inter_subset_left inter_subset_left
  have hcov : (⋃ k ∈ Finset.range m, cellIoo k) = Ioo a b := by
    rw [← iUnion₂_inter, iUnion_subinterval_eq_Ico hab hm]
    exact inter_eq_right.mpr Ioo_subset_Ico_self
  have hsplit (f : ℝ → ℝ≥0∞) :
      (∫⁻ x in Ioo a b, f x) = ∑ k ∈ Finset.range m, ∫⁻ x in cellIoo k, f x := by
    have hdisj' : Set.PairwiseDisjoint (↑(Finset.range m)) cellIoo := hcellIoo_disj
    rw [← hcov, lintegral_biUnion_finset hdisj' (fun _ _ ↦ hcellIoo_meas _)]
  have hcell_bound : ∀ k ∈ Finset.range m,
      ∫⁻ x in cellIoo k, ENNReal.ofReal |u x - piecewiseAvgInterval a b m u x| ≤
        ENNReal.ofReal (h ^ s) * ∫⁻ x in cellIoo k, ∫⁻ y in Ioo a b,
          ENNReal.ofReal (|u x - u y| / |x - y| ^ (1 + s)) := fun k hk_mem ↦ by
    have hk : k < m := Finset.mem_range.mp hk_mem
    have hu_cell : IntegrableOn u (cell k) volume :=
      Integrable.mono_measure hu (restrict_subinterval_le_Ioo hab hm hk)
    have hvol_cell : volume.real (cell k) = h := by
      rw [Real.volume_real_Ico_of_le (by linarith)]; ring
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (hcellIoo_meas k) fun x hx ↦ ?_
    rw [piecewiseAvgInterval_eq_of_mem hk u hx.1]
    have hdiff_eq : u x - h⁻¹ * ∫ y in cell k, u y = h⁻¹ * ∫ y in cell k, (u x - u y) := by
      rw [integral_sub (integrableOn_const measure_Ico_lt_top.ne) hu_cell, setIntegral_const,
        hvol_cell, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ hh_pos.ne']
    have hnorm_le : |u x - h⁻¹ * ∫ y in cell k, u y| ≤ h⁻¹ * ∫ y in cell k, |u x - u y| := by
      rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun y ↦ u x - u y))
        (inv_nonneg.mpr hh_pos.le)
    have hint_diff : Integrable (fun y ↦ |u x - u y|) (volume.restrict (cell k)) :=
      ((integrableOn_const measure_Ico_lt_top.ne).sub hu_cell).norm
    have hcell_eq_Ioo : ∫⁻ y in cell k, ENNReal.ofReal |u x - u y| =
        ∫⁻ y in cellIoo k, ENNReal.ofReal |u x - u y| := by
      have hae : cellIoo k =ᵐ[volume] cell k := by
        have hsub_a : cell k \ cellIoo k ⊆ {a} := fun y hy ↦ by
          have hy_ico := subinterval_subset_Ico hab hm hk hy.1
          exact mem_singleton_iff.mpr (le_antisymm (by
            by_contra hgt; push Not at hgt; exact hy.2 ⟨hy.1, hgt, hy_ico.2⟩) hy_ico.1)
        exact ae_eq_set.mpr
          ⟨by rw [sdiff_eq_empty.mpr inter_subset_left, measure_empty],
           measure_mono_null hsub_a (measure_singleton a)⟩
      rw [Measure.restrict_congr_set hae.symm]
    have hpt_y : ∀ y ∈ cellIoo k, ENNReal.ofReal |u x - u y| ≤
        ENNReal.ofReal (h ^ (1 + s)) * ENNReal.ofReal (|u x - u y| / |x - y| ^ (1 + s)) := by
      intro y hy
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hh_pos.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases eq_or_ne x y with rfl | hxy
      · simp
      have hdist_pos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
      have hdist_le : |x - y| ≤ h := by
        have hx1 := hx.1.1; have hx2 := hx.1.2; have hy1 := hy.1.1; have hy2 := hy.1.2
        rw [abs_le]; constructor <;> linarith
      have hrpow_pos : 0 < |x - y| ^ (1 + s) := Real.rpow_pos_of_pos hdist_pos _
      calc |u x - u y|
          = |x - y| ^ (1 + s) * (|u x - u y| / |x - y| ^ (1 + s)) := by
            field_simp [hrpow_pos.ne']
        _ ≤ h ^ (1 + s) * (|u x - u y| / |x - y| ^ (1 + s)) := by gcongr
    calc ENNReal.ofReal |u x - h⁻¹ * ∫ y in cell k, u y|
        ≤ ENNReal.ofReal h⁻¹ * ENNReal.ofReal (∫ y in cell k, |u x - u y|) :=
          (ENNReal.ofReal_le_ofReal hnorm_le).trans_eq
            (ENNReal.ofReal_mul (inv_nonneg.mpr hh_pos.le))
      _ = ENNReal.ofReal h⁻¹ * ∫⁻ y in cellIoo k, ENNReal.ofReal |u x - u y| := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_diff (ae_of_all _ fun _ ↦ abs_nonneg _),
            hcell_eq_Ioo]
      _ ≤ ENNReal.ofReal h⁻¹ * ∫⁻ y in cellIoo k,
            ENNReal.ofReal (h ^ (1 + s)) * ENNReal.ofReal (|u x - u y| / |x - y| ^ (1 + s)) :=
          mul_le_mul_right (setLIntegral_mono' (hcellIoo_meas k) hpt_y) _
      _ = ENNReal.ofReal (h ^ s) * ∫⁻ y in cellIoo k,
            ENNReal.ofReal (|u x - u y| / |x - y| ^ (1 + s)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hh_pos.le),
            show h⁻¹ * h ^ (1 + s) = h ^ s by
              rw [Real.rpow_add hh_pos, Real.rpow_one, ← mul_assoc, inv_mul_cancel₀ hh_pos.ne',
                one_mul]]
      _ ≤ ENNReal.ofReal (h ^ s) * ∫⁻ y in Ioo a b,
            ENNReal.ofReal (|u x - u y| / |x - y| ^ (1 + s)) := by
          gcongr; exact inter_subset_right
  calc ∫⁻ x in Ioo a b, ENNReal.ofReal |u x - piecewiseAvgInterval a b m u x|
      = ∑ k ∈ Finset.range m,
          ∫⁻ x in cellIoo k, ENNReal.ofReal |u x - piecewiseAvgInterval a b m u x| := hsplit _
    _ ≤ ∑ k ∈ Finset.range m, ENNReal.ofReal (h ^ s) * ∫⁻ x in cellIoo k, ∫⁻ y in Ioo a b,
          ENNReal.ofReal (|u x - u y| / |x - y| ^ (1 + s)) := Finset.sum_le_sum hcell_bound
    _ = ENNReal.ofReal (h ^ s) * slobodeckijL1Energy s a b u := by
          rw [← Finset.mul_sum, ← hsplit, slobodeckijL1Energy_def]

end PiecewiseAverage

/-! ### Rellich–Kondrachov Compactness in $L^1(a, b)$ -/

section Compactness

/-- **Fractional $W^{s, 1}(a, b) \hookrightarrow L^1(a, b)$ Rellich–Kondrachov total
boundedness**: for `a < b`, `0 < s`, and `M : ℝ≥0`, every bounded $W^{s, 1}$ sublevel
`{f ∈ L¹(a, b) | ‖f‖ ≤ M ∧ slobodeckijL1Energy s a b f ≤ ENNReal.ofReal M}` is `TotallyBounded`
in `Lp ℝ 1 (volume.restrict (Ioo a b))`. -/
theorem totallyBounded_memLp_one_of_slobodeckijL1Energy_le {s a b : ℝ} (hab : a < b)
    (hs0 : 0 < s) (M : ℝ≥0) :
    TotallyBounded {f : Lp ℝ 1 (volume.restrict (Ioo a b)) |
      ‖f‖ ≤ M ∧ slobodeckijL1Energy s a b f ≤ ENNReal.ofReal M} := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  let B : ℝ := (M : ℝ) + 1
  have hB_pos : 0 < B := by positivity
  have hM_le_B : (M : ℝ) ≤ B := by linarith
  have hlim : Tendsto (fun m : ℕ ↦ ((b - a) / m) ^ s * B) atTop (𝓝 ((0 : ℝ) ^ s * B)) :=
    ((Real.continuous_rpow_const hs0.le).continuousAt.tendsto.comp
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).mul_const B
  rw [Real.zero_rpow hs0.ne', zero_mul] at hlim
  obtain ⟨m, hm_small, hm_pos⟩ := ((hlim.eventually (gt_mem_nhds
    (show 0 < ε / 4 by positivity))).and (eventually_ge_atTop 1)).exists
  let h : ℝ := (b - a) / m
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hm_pos)
  let cell : Fin m → Set ℝ := fun k ↦ Ico (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h)
  let ek : Fin m → Lp ℝ 1 (volume.restrict (Ioo a b)) := fun k ↦
    indicatorConstLp 1 measurableSet_Ico
      ((Measure.restrict_le_self (cell k)).trans_lt measure_Ico_lt_top).ne 1
  let Φ : (Fin m → ℝ) → Lp ℝ 1 (volume.restrict (Ioo a b)) := fun c ↦ ∑ k : Fin m, c k • ek k
  have hΦ_cont : Continuous Φ := by fun_prop
  let K : Set (Fin m → ℝ) := Set.univ.pi fun _ ↦ Icc (-(B / h)) (B / h)
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image hΦ_cont).totallyBounded (ε / 2) (half_pos hε)
  refine ⟨t, ht_fin, ?_⟩
  rintro f ⟨hf_norm, hf_en⟩
  let c : Fin m → ℝ := fun k ↦ h⁻¹ * ∫ y in cell k, f y
  have hf_int : IntegrableOn (⇑f) (Ioo a b) volume := (Lp.memLp f).integrable le_rfl
  have hc_mem : c ∈ K := fun k _ ↦ abs_le.mp <| by
    rw [show c k = h⁻¹ * ∫ y in cell k, f y from rfl, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
    calc h⁻¹ * |∫ y in cell k, f y|
        ≤ h⁻¹ * ∫ y in cell k, |f y| := mul_le_mul_of_nonneg_left
          (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y ↦ f y))
          (inv_nonneg.mpr hh_pos.le)
      _ ≤ h⁻¹ * ∫ y in Ioo a b, |f y| := mul_le_mul_of_nonneg_left
          (integral_mono_measure (restrict_subinterval_le_Ioo hab hm_pos k.isLt)
            (ae_of_all _ fun _ ↦ abs_nonneg _) hf_int.norm)
          (inv_nonneg.mpr hh_pos.le)
      _ = h⁻¹ * ‖f‖ := by rw [norm_Lp_one_Ioo_eq_integral_abs]
      _ ≤ B / h := by
          rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left (hf_norm.trans hM_le_B)
            (inv_nonneg.mpr hh_pos.le)
  have havg_ae : (Φ c : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] piecewiseAvgInterval a b m f := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k ↦ c k • ek k),
      ae_all_iff.mpr fun k : Fin m ↦ Lp.coeFn_smul (c k) (ek k),
      ae_all_iff.mpr fun k : Fin m ↦ indicatorConstLp_coeFn (p := 1)
        (hs := measurableSet_Ico (a := a + (k : ℝ) * h) (b := a + ((k : ℝ) + 1) * h))
        (hμs := ((Measure.restrict_le_self (cell k)).trans_lt measure_Ico_lt_top).ne)
        (c := (1 : ℝ))] with x hsum hsmul hind
    rw [hsum, piecewiseAvgInterval_def, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hsmul, Pi.smul_apply, hind, smul_eq_mul]
    by_cases hx : x ∈ cell k <;> simp [cell, c, h, hx]
  have hdist_avg : dist f (Φ c) < ε / 2 := by
    rw [dist_eq_norm, norm_Lp_one_Ioo_eq_integral_abs]
    have hdiff_ae : (fun x ↦ |(f - Φ c) x|) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ |f x - piecewiseAvgInterval a b m f x| := by
      filter_upwards [Lp.coeFn_sub f (Φ c), havg_ae] with x hsub havg
      rw [hsub, Pi.sub_apply, havg]
    have hdiff_int : Integrable (fun x ↦ |(f - Φ c) x|) (volume.restrict (Ioo a b)) :=
      ((Lp.memLp (f - Φ c)).integrable le_rfl).norm
    have hbound_enn :
        ENNReal.ofReal (∫ x in Ioo a b, |(f - Φ c) x|) ≤ ENNReal.ofReal (h ^ s * B) :=
      calc ENNReal.ofReal (∫ x in Ioo a b, |(f - Φ c) x|)
          = ∫⁻ x in Ioo a b, ENNReal.ofReal |f x - piecewiseAvgInterval a b m f x| := by
            rw [ofReal_integral_eq_lintegral_ofReal hdiff_int (ae_of_all _ fun _ ↦ abs_nonneg _)]
            exact lintegral_congr_ae (hdiff_ae.mono fun _ hx ↦ congrArg ENNReal.ofReal hx)
        _ ≤ ENNReal.ofReal (h ^ s) * slobodeckijL1Energy s a b f :=
            eLpNorm_one_sub_piecewiseAvgInterval_le hab hs0 hm_pos hf_int
        _ ≤ ENNReal.ofReal (h ^ s) * ENNReal.ofReal M := mul_le_mul_right hf_en _
        _ ≤ ENNReal.ofReal (h ^ s * B) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hh_pos.le _)]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hM_le_B
              (Real.rpow_nonneg hh_pos.le _))
    have hbound := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound_enn).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hh_pos.le _) hB_pos.le))
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)] at hbound
    exact hbound.trans_lt (hm_small.trans (by linarith))
  obtain ⟨g, hg_mem, hg_dist⟩ := mem_iUnion₂.mp (ht_cov ⟨c, hc_mem, rfl⟩)
  exact mem_iUnion₂.mpr ⟨g, hg_mem, (dist_triangle f (Φ c) g).trans_lt
    ((add_lt_add hdist_avg hg_dist).trans_eq (add_halves ε))⟩

/-- **Fractional Rellich–Kondrachov sequential compactness on `(a, b)`**: for `a < b` and `0 < s`,
every sequence `u_k : ℝ → ℝ` with uniform $L^1(a, b)$ and $W^{s, 1}(a, b)$ bounds admits a
strictly increasing subsequence `u ∘ φ` and a limit `v ∈ W^{s, 1}(a, b)` converging to `v` in
$L^1(a, b)$ and almost everywhere on `(a, b)`, with lower-semicontinuous Slobodeckij energy
bound. -/
theorem exists_subseq_tendsto_of_slobodeckijL1Energy_le {s a b M C : ℝ} (hab : a < b)
    (hs0 : 0 < s) {u : ℕ → ℝ → ℝ}
    (hu_int : ∀ k, IntegrableOn (u k) (Ioo a b) volume)
    (hu_l1 : ∀ k, ∫ x in Ioo a b, |u k x| ≤ M)
    (hu_en : ∀ k, slobodeckijL1Energy s a b (u k) ≤ ENNReal.ofReal C) :
    ∃ (φ : ℕ → ℕ) (v : ℝ → ℝ), StrictMono φ ∧ MemSlobodeckijL1 s a b v ∧
      Tendsto (fun k ↦ ∫ x in Ioo a b, |u (φ k) x - v x|) atTop (𝓝 0) ∧
      (∀ᵐ x ∂volume.restrict (Ioo a b), Tendsto (fun k ↦ u (φ k) x) atTop (𝓝 (v x))) ∧
      slobodeckijL1Energy s a b v ≤ ENNReal.ofReal C := by
  let K : ℝ := max (max M C) 0
  let Knn : ℝ≥0 := ⟨K, le_max_right _ _⟩
  let hu_lp : ∀ k, MemLp (u k) 1 (volume.restrict (Ioo a b)) := fun k ↦
    memLp_one_iff_integrable.mpr (hu_int k)
  let U : ℕ → Lp ℝ 1 (volume.restrict (Ioo a b)) := fun k ↦ (hu_lp k).toLp (u k)
  let S : Set (Lp ℝ 1 (volume.restrict (Ioo a b))) :=
    {f | ‖f‖ ≤ Knn ∧ slobodeckijL1Energy s a b f ≤ ENNReal.ofReal Knn}
  have hU_mem : ∀ k, U k ∈ S := fun k ↦ ⟨by
    have hae : (fun x ↦ |(U k) x|) =ᵐ[volume.restrict (Ioo a b)] fun x ↦ |u k x| :=
      (hu_lp k).coeFn_toLp.mono fun _ hx ↦ congrArg abs hx
    rw [norm_Lp_one_Ioo_eq_integral_abs, integral_congr_ae hae]
    exact (hu_l1 k).trans ((le_max_left M C).trans (le_max_left _ 0)), by
    rw [slobodeckijL1Energy_congr_ae (hu_lp k).coeFn_toLp]
    exact (hu_en k).trans (ENNReal.ofReal_le_ofReal ((le_max_right M C).trans (le_max_left _ 0)))⟩
  have hS_comp : IsCompact (closure S) :=
    (totallyBounded_memLp_one_of_slobodeckijL1Energy_le hab hs0 Knn).closure
      |>.isCompact_of_isClosed isClosed_closure
  obtain ⟨V, -, ψ, hψ_mono, hψ_tend⟩ :=
    hS_comp.tendsto_subseq fun k ↦ subset_closure (hU_mem k)
  obtain ⟨χ, hχ_mono, hχ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hψ_tend).exists_seq_tendsto_ae
  let φ : ℕ → ℕ := ψ ∘ χ
  have hφ_ae : ∀ᵐ x ∂volume.restrict (Ioo a b),
      Tendsto (fun k ↦ u (φ k) x) atTop (𝓝 (V x)) := by
    have h_all : ∀ᵐ x ∂volume.restrict (Ioo a b), ∀ k, U (φ k) x = u (φ k) x :=
      ae_all_iff.mpr fun k ↦ (hu_lp (φ k)).coeFn_toLp
    filter_upwards [hχ_ae, h_all] with x hx_lim hx_eq
    exact hx_lim.congr fun k ↦ hx_eq k
  have hφ_l1 : Tendsto (fun k ↦ ∫ x in Ioo a b, |u (φ k) x - V x|) atTop (𝓝 0) := by
    refine (tendsto_iff_dist_tendsto_zero.mp (hψ_tend.comp hχ_mono.tendsto_atTop)).congr fun k ↦ ?_
    rw [dist_eq_norm, norm_Lp_one_Ioo_eq_integral_abs]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (U (φ k)) V, (hu_lp (φ k)).coeFn_toLp] with x hsub hcoe
    change |(U (φ k) - V) x| = |u (φ k) x - V x|
    rw [hsub, Pi.sub_apply, hcoe]
  have hV_en : slobodeckijL1Energy s a b V ≤ ENNReal.ofReal C :=
    (slobodeckijL1Energy_le_liminf s a b (fun k ↦ (hu_lp (φ k)).aestronglyMeasurable) hφ_ae).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ hu_en (φ k)))
  exact ⟨φ, V, hψ_mono.comp hχ_mono, ⟨Lp.memLp V, hV_en.trans_lt ENNReal.ofReal_lt_top⟩,
    hφ_l1, hφ_ae, hV_en⟩

end Compactness

/-! ### Algebraic Power Inequality and $W^{s/n, n}$ Comparison -/

section PowerInequality

/-- Algebraic power inequality: for `n ≥ 1` and `x, y ≥ 0`, $|x - y|^n \le |x^n - y^n|$. -/
theorem abs_sub_pow_le_abs_pow_sub (n : ℕ) (hn : 1 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x - y| ^ n ≤ |x ^ n - y ^ n| := by
  have hle : ∀ {a b : ℝ}, 0 ≤ b → b ≤ a → (a - b) ^ n ≤ a ^ n - b ^ n := fun {a b} hb hba ↦ by
    have hsum : b ^ n + (a - b) ^ n ≤ a ^ n := by
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ k _ ih =>
          have h1 : b ^ (k + 1) + (a - b) ^ (k + 1) ≤ a * (b ^ k + (a - b) ^ k) := by
            have : 0 ≤ b * (a - b) ^ k + (a - b) * b ^ k :=
              add_nonneg (mul_nonneg hb (pow_nonneg (sub_nonneg.mpr hba) _))
                (mul_nonneg (sub_nonneg.mpr hba) (pow_nonneg hb _))
            linarith [show a * (b ^ k + (a - b) ^ k) =
                (b + (a - b)) * (b ^ k + (a - b) ^ k) by ring,
              show (b + (a - b)) * (b ^ k + (a - b) ^ k) =
                b ^ (k + 1) + (a - b) ^ (k + 1) + (b * (a - b) ^ k + (a - b) * b ^ k) by ring]
          exact h1.trans ((mul_le_mul_of_nonneg_left ih (hb.trans hba)).trans_eq (by ring))
    linarith
  rcases le_total y x with hyx | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy hyx n))]
    exact hle hy hyx
  · rw [abs_sub_comm x y, abs_sub_comm (x ^ n) (y ^ n),
      abs_of_nonneg (sub_nonneg.mpr hxy),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy n))]
    exact hle hx hxy

/-- Fractional $W^{s/n, n}(a, b)$ energy domination by $W^{s, 1}(a, b)$ of `u ^ n`:
for `n ≥ 1`, any `s, a, b : ℝ`, and `u ≥ 0` a.e. on `(a, b)`,
$[u]_{W^{s/n, n}(a, b)}^n \le [u^n]_{W^{s, 1}(a, b)}$. -/
theorem slobodeckijLpEnergy_le_slobodeckijL1Energy_pow {s a b : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {u : ℝ → ℝ} (hu : ∀ᵐ x ∂volume.restrict (Ioo a b), 0 ≤ u x) :
    slobodeckijLpEnergy n (s / n) a b u ≤ slobodeckijL1Energy s a b (fun x ↦ u x ^ n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simp only [slobodeckijLpEnergy_def, slobodeckijL1Energy_def, mul_div_cancel₀ _ hn_pos.ne']
  refine lintegral_mono_ae (hu.mono fun x hx ↦ lintegral_mono_ae (hu.mono fun y hy ↦ ?_))
  refine ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _))
  rw [Real.rpow_natCast]
  exact abs_sub_pow_le_abs_pow_sub n hn hx hy

end PowerInequality

/-! ### Non-Vacuity and Sharpness Witnesses on `(0, 1)` -/

section Witnesses

private lemma slobodeckijL1Energy_id_Ioo_zero_one_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    slobodeckijL1Energy s 0 1 id ≤ ENNReal.ofReal (2 / (1 - s)) := by
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs1
  have hinner : ∀ x ∈ Ioo (0 : ℝ) 1,
      ∫⁻ y in Ioo 0 1, ENNReal.ofReal (|x - y| / |x - y| ^ (1 + s)) ≤
        ENNReal.ofReal (2 / (1 - s)) := fun x hx ↦ by
    have hcov : Ioo (0 : ℝ) x ∪ Ioo x 1 =ᵐ[volume] Ioo (0 : ℝ) 1 := by
      refine ae_eq_set.mpr ⟨by
        rw [sdiff_eq_empty.mpr (union_subset (Ioo_subset_Ioo_right hx.2.le)
          (Ioo_subset_Ioo_left hx.1.le)), measure_empty], ?_⟩
      exact measure_mono_null (fun y hy ↦ by
        rcases lt_trichotomy y x with hlt | hyx | hgt
        · exact False.elim (hy.2 (Or.inl ⟨hy.1.1, hlt⟩))
        · exact hyx ▸ Set.mem_singleton x
        · exact False.elim (hy.2 (Or.inr ⟨hgt, hy.1.2⟩))) (measure_singleton x)
    have hsplit : (∫⁻ y in Ioo 0 1, ENNReal.ofReal (|x - y| / |x - y| ^ (1 + s))) =
        (∫⁻ y in Ioo 0 x, ENNReal.ofReal ((x - y) ^ (-s))) +
          (∫⁻ y in Ioo x 1, ENNReal.ofReal ((y - x) ^ (-s))) := by
      have hdisj : Disjoint (Ioo (0 : ℝ) x) (Ioo x 1) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h1.2 h2.1
      rw [← Measure.restrict_congr_set hcov, lintegral_union measurableSet_Ioo hdisj]
      congr 1
      · refine setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        have hp : 0 < x - y := sub_pos.mpr hy.2
        rw [abs_of_pos hp, div_eq_mul_inv, ← Real.rpow_neg hp.le,
          ← Real.rpow_one_add' hp.le (by linarith : 1 + -(1 + s) ≠ 0),
          show (1 : ℝ) + -(1 + s) = -s by ring]
      · refine setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        have hp : 0 < y - x := sub_pos.mpr hy.1
        rw [abs_sub_comm, abs_of_pos hp, div_eq_mul_inv, ← Real.rpow_neg hp.le,
          ← Real.rpow_one_add' hp.le (by linarith : 1 + -(1 + s) ≠ 0),
          show (1 : ℝ) + -(1 + s) = -s by ring]
    have hleft :
        ∫⁻ y in Ioo 0 x, ENNReal.ofReal ((x - y) ^ (-s)) ≤ ENNReal.ofReal (1 / (1 - s)) := by
      have hint_on : IntegrableOn (fun y ↦ (x - y) ^ (-s)) (Ioo 0 x) volume :=
        have hi : IntervalIntegrable (fun t ↦ t ^ (-s)) volume 0 x :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -s)
        ((hi.comp_sub_left x).symm.1).mono_set
          (by simpa [sub_self, sub_zero] using Ioo_subset_Ioc_self)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_on
        (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦
          Real.rpow_nonneg (sub_nonneg.mpr hy.2.le) _),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hx.1.le,
        intervalIntegral.integral_comp_sub_left (fun t ↦ t ^ (-s)) x, sub_self, sub_zero,
        integral_rpow (Or.inl (by linarith : -1 < -s)), show (-s + 1 : ℝ) = 1 - s by ring,
        Real.zero_rpow h1s_pos.ne', sub_zero]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (Real.rpow_le_one hx.1.le hx.2.le h1s_pos.le) (by linarith)) |>.trans_eq (by ring_nf)
    have hright :
        ∫⁻ y in Ioo x 1, ENNReal.ofReal ((y - x) ^ (-s)) ≤ ENNReal.ofReal (1 / (1 - s)) := by
      have hint_on : IntegrableOn (fun y ↦ (y - x) ^ (-s)) (Ioo x 1) volume :=
        have hi : IntervalIntegrable (fun t ↦ t ^ (-s)) volume 0 (1 - x) :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -s)
        ((hi.comp_sub_right x).1).mono_set
          (by simpa [zero_add, sub_add_cancel] using Ioo_subset_Ioc_self)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_on
        (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦
          Real.rpow_nonneg (sub_nonneg.mpr hy.1.le) _),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hx.2.le,
        intervalIntegral.integral_comp_sub_right (fun t ↦ t ^ (-s)) x, sub_self,
        integral_rpow (Or.inl (by linarith : -1 < -s)), show (-s + 1 : ℝ) = 1 - s by ring,
        Real.zero_rpow h1s_pos.ne', sub_zero]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (Real.rpow_le_one (sub_nonneg.mpr hx.2.le) (by linarith [hx.1]) h1s_pos.le)
        (by linarith)) |>.trans_eq (by ring_nf)
    rw [hsplit]
    exact (add_le_add hleft hright).trans_eq (by
      rw [← ENNReal.ofReal_add (div_nonneg zero_le_one h1s_pos.le)
        (div_nonneg zero_le_one h1s_pos.le)]; ring_nf)
  calc slobodeckijL1Energy s 0 1 id
      ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 / (1 - s)) :=
        setLIntegral_mono' measurableSet_Ioo hinner
    _ = ENNReal.ofReal (2 / (1 - s)) := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]

/-- Positive non-vacuity witness for `MemSlobodeckijL1` on `(0, 1)`: `id ∈ W^{s, 1}(0, 1)` with
`slobodeckijL1Energy s 0 1 id ≥ 1 > 0`. -/
theorem memSlobodeckijL1_id_Ioo_zero_one {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    MemSlobodeckijL1 s 0 1 id ∧ 1 ≤ slobodeckijL1Energy s 0 1 id := by
  have hid_mem : MemLp (id : ℝ → ℝ) 1 (volume.restrict (Ioo 0 1)) :=
    memLp_one_iff_integrable.mpr (continuous_id.continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self)
  have hfin : slobodeckijL1Energy s 0 1 id < ⊤ :=
    (slobodeckijL1Energy_id_Ioo_zero_one_le hs0 hs1).trans_lt ENNReal.ofReal_lt_top
  have hpos : 1 ≤ slobodeckijL1Energy s 0 1 id := by
    have hpt : ∀ x ∈ Ioo (0 : ℝ) 1,
        1 ≤ ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (|x - y| / |x - y| ^ (1 + s)) := fun x hx ↦ by
      have hge : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) 1),
          (1 : ℝ≥0∞) ≤ ENNReal.ofReal (|x - y| / |x - y| ^ (1 + s)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))] with y hy hxy
        have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hxy))
        have hlt_1 : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
        rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
        rw [div_eq_mul_inv, ← Real.rpow_neg hd.le,
          ← Real.rpow_one_add' hd.le (by linarith : 1 + -(1 + s) ≠ 0),
          show (1 : ℝ) + -(1 + s) = -s by ring]
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hlt_1 (by linarith)
      calc (1 : ℝ≥0∞) = ∫⁻ _ in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) := by
            rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
        _ ≤ _ := lintegral_mono_ae hge
    calc (1 : ℝ≥0∞) = ∫⁻ _ in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
      _ ≤ slobodeckijL1Energy s 0 1 id := setLIntegral_mono' measurableSet_Ioo hpt
  exact ⟨⟨hid_mem, hfin⟩, hpos⟩

/-- Active non-constant bounded $W^{s, 1}(0, 1)$ sequence witness satisfying all hypotheses of
`exists_subseq_tendsto_of_slobodeckijL1Energy_le` with strictly positive Slobodeckij energy. -/
theorem exists_bounded_slobodeckijL1_seq_Ioo_zero_one {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ (u : ℕ → ℝ → ℝ) (M C : ℝ), 0 < M ∧ 0 < C ∧
      (∀ k, MemSlobodeckijL1 s 0 1 (u k)) ∧
      (∀ k, ∫ x in Ioo 0 1, |u k x| ≤ M) ∧
      (∀ k, slobodeckijL1Energy s 0 1 (u k) ≤ ENNReal.ofReal C) ∧
      (∀ k, 1 ≤ slobodeckijL1Energy s 0 1 (u k)) ∧
      (∀ j k, j ≠ k → u j ≠ u k) := by
  let u : ℕ → ℝ → ℝ := fun k x ↦ (1 + (k + 1 : ℝ)⁻¹) * x
  have hc_le : ∀ k : ℕ, 1 + (k + 1 : ℝ)⁻¹ ≤ 2 := fun k ↦ by
    have hk1 : (1 : ℝ) ≤ k + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [inv_le_one_of_one_le₀ hk1]
  refine ⟨u, 2, 4 / (1 - s), by norm_num,
    div_pos (by norm_num) (sub_pos.mpr hs1), ?_, ?_, ?_, ?_, ?_⟩
  · intro k; have hid := (memSlobodeckijL1_id_Ioo_zero_one hs0 hs1).1
    refine ⟨?_, ?_⟩
    · change MemLp ((1 + (k + 1 : ℝ)⁻¹) • (id : ℝ → ℝ)) 1 (volume.restrict (Ioo 0 1))
      exact hid.1.const_smul _
    · rw [show u k = (1 + (k + 1 : ℝ)⁻¹) • (id : ℝ → ℝ) from rfl, slobodeckijL1Energy_smul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hid.2
  · intro k
    have hint_le : ∫ x in Ioo (0 : ℝ) 1, |u k x| ≤ ∫ _ in Ioo (0 : ℝ) 1, (2 : ℝ) :=
      setIntegral_mono_on
        (((continuous_const.mul continuous_id).abs.continuousOn.integrableOn_Icc).mono_set
          Ioo_subset_Icc_self)
        (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo
        fun x hx ↦ by
          dsimp only [u]
          rw [abs_mul, abs_of_pos (by positivity), abs_of_pos hx.1]
          calc (1 + (k + 1 : ℝ)⁻¹) * x
              ≤ 2 * 1 := mul_le_mul (hc_le k) hx.2.le hx.1.le (by norm_num)
            _ = 2 := mul_one 2
    simpa [Real.volume_real_Ioo_of_le zero_le_one] using hint_le
  · intro k
    rw [show u k = (1 + (k + 1 : ℝ)⁻¹) • (id : ℝ → ℝ) from rfl, slobodeckijL1Energy_smul,
      abs_of_pos (by positivity)]
    calc ENNReal.ofReal (1 + (k + 1 : ℝ)⁻¹) * slobodeckijL1Energy s 0 1 id
        ≤ ENNReal.ofReal 2 * ENNReal.ofReal (2 / (1 - s)) :=
          mul_le_mul (ENNReal.ofReal_le_ofReal (hc_le k))
            (slobodeckijL1Energy_id_Ioo_zero_one_le hs0 hs1) (by positivity) (by positivity)
      _ = ENNReal.ofReal (4 / (1 - s)) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; ring_nf
  · intro k
    rw [show u k = (1 + (k + 1 : ℝ)⁻¹) • (id : ℝ → ℝ) from rfl, slobodeckijL1Energy_smul,
      abs_of_pos (by positivity)]
    have h1_le : (1 : ℝ) ≤ 1 + (k + 1 : ℝ)⁻¹ :=
      by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < k + 1)]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 * 1 := by simp
      _ ≤ ENNReal.ofReal (1 + (k + 1 : ℝ)⁻¹) * slobodeckijL1Energy s 0 1 id :=
          mul_le_mul (ENNReal.ofReal_le_ofReal h1_le)
            (memSlobodeckijL1_id_Ioo_zero_one hs0 hs1).2 (by positivity) (by positivity)
  · intro j k hjk hfun
    have heval := congrArg (fun f : ℝ → ℝ ↦ f 1) hfun
    dsimp only [u] at heval
    have hj : (j + 1 : ℝ)⁻¹ = (k + 1 : ℝ)⁻¹ := by linarith
    exact hjk (Nat.cast_injective (by linarith [inv_injective hj] : (j : ℝ) = k))

/-- Negative witness for `MemSlobodeckijL1`: for every `s ∈ (0, 1)`, there exists an integrable
function `u ∈ L¹(0, 1)` with `slobodeckijL1Energy s 0 1 u = ⊤` (hence
`¬ MemSlobodeckijL1 s 0 1 u`). -/
theorem exists_integrableOn_not_memSlobodeckijL1 {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ u : ℝ → ℝ, IntegrableOn u (Ioo 0 1) volume ∧ ¬ MemSlobodeckijL1 s 0 1 u := by
  classical
  set p : ℝ := 1 + s / 2
  have hp1 : 1 < p := by dsimp only [p]; linarith
  let l : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) ^ (-p)
  have hl_pos : ∀ n, 0 < l n := fun n ↦ Real.rpow_pos_of_pos (by positivity) _
  have hl_sum : Summable l := by
    have h1 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ ^ p) :=
      (summable_nat_add_iff 1 (f := fun n : ℕ ↦ (n : ℝ)⁻¹ ^ p)).mpr
        (by simpa [Real.inv_rpow] using Real.summable_nat_rpow_inv.mpr hp1)
    refine h1.congr fun n ↦ ?_
    dsimp only [l]
    push_cast
    rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
  let S : ℝ := ∑' n, l n
  have hS_pos : 0 < S := hl_sum.tsum_pos (fun n ↦ (hl_pos n).le) 0 (hl_pos 0)
  let a : ℕ → ℝ := fun n ↦ S⁻¹ * ∑ j ∈ Finset.range n, l j
  have ha0 : a 0 = 0 := by simp [a]
  have ha_step : ∀ n, a (n + 1) - a n = S⁻¹ * l n := fun n ↦ by
    simp only [a, Finset.sum_range_succ]; ring
  have ha_mono : StrictMono a := strictMono_nat_of_lt_succ fun n ↦ by
    have := mul_pos (inv_pos.mpr hS_pos) (hl_pos n); linarith [ha_step n]
  have ha_lt_one : ∀ n, a n < 1 := fun n ↦ by
    have htail_pos : 0 < ∑' i : ℕ, l (i + n) :=
      (hl_sum.comp_injective (add_left_injective n)).tsum_pos
        (fun i ↦ (hl_pos (i + n)).le) 0 (hl_pos (0 + n))
    have hlt : ∑ j ∈ Finset.range n, l j < S := by
      linarith [hl_sum.sum_add_tsum_nat_add n]
    calc a n = S⁻¹ * ∑ j ∈ Finset.range n, l j := rfl
      _ < S⁻¹ * S := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hS_pos)
      _ = 1 := inv_mul_cancel₀ hS_pos.ne'
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ha0.ge
    · exact ha0.symm.trans_le (ha_mono.monotone hn.le)
  let part : ℕ → ℝ → ℝ := fun n x ↦
    ∑ k ∈ Finset.range n, (Ico (a k) (a (k + 1))).indicator (fun _ ↦ (-1 : ℝ) ^ k) x
  let u : ℝ → ℝ := fun x ↦
    if h : ∃ n : ℕ, x ∈ Ico (a n) (a (n + 1)) then (-1 : ℝ) ^ (Nat.find h) else 0
  have hpart_tend : ∀ x : ℝ, Tendsto (fun n ↦ part n x) atTop (𝓝 (u x)) := fun x ↦ by
    by_cases h : ∃ n : ℕ, x ∈ Ico (a n) (a (n + 1))
    · set n₀ := Nat.find h
      have hn₀ : x ∈ Ico (a n₀) (a (n₀ + 1)) := Nat.find_spec h
      refine tendsto_atTop_of_eventually_const (i₀ := n₀ + 1) fun n hn ↦ ?_
      simp only [part, u, h, ↓reduceDIte]
      rw [Finset.sum_eq_single n₀ (fun j _ hj ↦ indicator_of_notMem (fun hxj ↦ by
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · linarith [hxj.2, hn₀.1, ha_mono.monotone (Nat.succ_le_of_lt hlt)]
        · linarith [hn₀.2, hxj.1, ha_mono.monotone (Nat.succ_le_of_lt hgt)]) _)
        (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega))))]
      exact indicator_of_mem hn₀ _
    · have h0 : ∀ n, part n x = 0 := fun n ↦ Finset.sum_eq_zero fun k _ ↦
        indicator_of_notMem (fun hxk ↦ h ⟨k, hxk⟩) _
      have hu0 : u x = 0 := by dsimp only [u]; split_ifs; rfl
      simp only [h0, hu0]
      exact tendsto_const_nhds
  have hu_meas : Measurable u := measurable_of_tendsto_metrizable
    (fun n ↦ Finset.measurable_sum _ fun k _ ↦ measurable_const.indicator measurableSet_Ico)
    (tendsto_pi_nhds.mpr hpart_tend)
  have hu_int : IntegrableOn u (Ioo 0 1) volume :=
    (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
      hu_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by dsimp only [u]; split_ifs <;> simp)
  refine ⟨u, hu_int, fun hmem ↦ ?_⟩
  have hu_val : ∀ n : ℕ, ∀ x ∈ Ioo (a n) (a (n + 1)), u x = (-1 : ℝ) ^ n := fun n x hx ↦ by
    have hex : ∃ k : ℕ, x ∈ Ico (a k) (a (k + 1)) := ⟨n, hx.1.le, hx.2⟩
    have hfind : Nat.find hex = n := le_antisymm (Nat.find_min' hex ⟨hx.1.le, hx.2⟩) (by
      by_contra hlt; push Not at hlt
      linarith [(Nat.find_spec hex).2, hx.1, ha_mono.monotone (Nat.succ_le_of_lt hlt)])
    dsimp only [u]; split_ifs; exact congrArg ((-1 : ℝ) ^ ·) hfind
  let I : ℕ → Set ℝ := fun n ↦ Ioo (a n) (a (n + 1))
  have hI_meas : ∀ n, MeasurableSet (I n) := fun _ ↦ measurableSet_Ioo
  have hI_sub : ∀ n, I n ⊆ Ioo 0 1 := fun n x hx ↦
    ⟨(ha_nonneg n).trans_lt hx.1, hx.2.trans (ha_lt_one (n + 1))⟩
  have hI_disj : Pairwise fun m n ↦ Disjoint (I m) (I n) := fun m n hmn ↦
    Set.disjoint_left.mpr fun x hxm hxn ↦ by
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · linarith [hxm.2, hxn.1, ha_mono.monotone (Nat.succ_le_of_lt hlt)]
      · linarith [hxn.2, hxm.1, ha_mono.monotone (Nat.succ_le_of_lt hgt)]
  let c : ℝ := 2 * (2 * S⁻¹) ^ (-(1 + s)) * S⁻¹ ^ 2 * (2 : ℝ) ^ (-p)
  have hc_pos : 0 < c := by positivity
  have hterm_ge : ∀ n : ℕ, ENNReal.ofReal (c * (l n) ^ (1 - s)) ≤
      ∫⁻ x in I n, ∫⁻ y in Ioo 0 1, ENNReal.ofReal (|u x - u y| / |x - y| ^ (1 + s)) := by
    intro n
    have hln_pos : 0 < l n := hl_pos n
    have hln1_ge : (2 : ℝ) ^ (-p) * l n ≤ l (n + 1) := by
      have h1 : (n + 1 + 1 : ℝ) ≤ 2 * (n + 1 : ℝ) := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
      have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith : -p ≤ 0)
      rw [Real.mul_rpow (by norm_num) (by positivity)] at h2
      simpa only [l, Nat.cast_add, Nat.cast_one] using h2
    have hln1_le : l (n + 1) ≤ l n := by
      dsimp only [l]
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (by push_cast; linarith) (by linarith : -p ≤ 0)
    have hpt : ∀ x ∈ I n, ∀ y ∈ I (n + 1),
        (2 * (2 * S⁻¹) ^ (-(1 + s))) * (l n) ^ (-(1 + s)) ≤
          |u x - u y| / |x - y| ^ (1 + s) := fun x hx y hy ↦ by
      rw [hu_val n x hx, hu_val (n + 1) y hy, show |(-1 : ℝ) ^ n - (-1 : ℝ) ^ (n + 1)| = 2 by
        rw [pow_succ, mul_neg_one, sub_neg_eq_add, ← two_mul, abs_mul, abs_two, abs_pow,
          abs_neg, abs_one, one_pow, mul_one]]
      have hdist_pos : 0 < |x - y| := abs_pos.mpr (by linarith [hx.2, hy.1])
      have hdist_le : |x - y| ≤ 2 * S⁻¹ * l n := by
        rw [abs_of_neg (by linarith [hx.2, hy.1])]
        have hdiff : a (n + 2) - a n = S⁻¹ * (l n + l (n + 1)) := by
          linarith [ha_step n, ha_step (n + 1)]
        calc -(x - y) ≤ a (n + 2) - a n := by linarith [hx.1, hy.2]
          _ = S⁻¹ * (l n + l (n + 1)) := hdiff
          _ ≤ S⁻¹ * (l n + l n) := by gcongr
          _ = 2 * S⁻¹ * l n := by ring
      have hrpow_le := Real.rpow_le_rpow hdist_pos.le hdist_le (by linarith : 0 ≤ 1 + s)
      rw [Real.mul_rpow (by positivity) hln_pos.le] at hrpow_le
      rw [div_eq_mul_inv, Real.rpow_neg (by positivity), Real.rpow_neg hln_pos.le]
      calc 2 * ((2 * S⁻¹) ^ (1 + s))⁻¹ * ((l n) ^ (1 + s))⁻¹
          = 2 * ((2 * S⁻¹) ^ (1 + s) * (l n) ^ (1 + s))⁻¹ := by rw [mul_inv]; ring
        _ ≤ 2 * (|x - y| ^ (1 + s))⁻¹ := by gcongr
    have hvol_n : volume (I n) = ENNReal.ofReal (S⁻¹ * l n) := by rw [Real.volume_Ioo, ha_step n]
    have hvol_n1 : volume (I (n + 1)) = ENNReal.ofReal (S⁻¹ * l (n + 1)) := by
      rw [Real.volume_Ioo, ha_step (n + 1)]
    have hinner_ge : ∀ x ∈ I n,
        ENNReal.ofReal (2 * (2 * S⁻¹) ^ (-(1 + s)) * (l n) ^ (-(1 + s)) * (S⁻¹ * l (n + 1))) ≤
          ∫⁻ y in Ioo 0 1, ENNReal.ofReal (|u x - u y| / |x - y| ^ (1 + s)) := fun x hx ↦
      calc ENNReal.ofReal (2 * (2 * S⁻¹) ^ (-(1 + s)) * (l n) ^ (-(1 + s)) * (S⁻¹ * l (n + 1)))
          = ∫⁻ _ in I (n + 1),
              ENNReal.ofReal (2 * (2 * S⁻¹) ^ (-(1 + s)) * (l n) ^ (-(1 + s))) := by
            rw [setLIntegral_const, hvol_n1, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ∫⁻ y in I (n + 1), ENNReal.ofReal (|u x - u y| / |x - y| ^ (1 + s)) :=
            setLIntegral_mono' (hI_meas (n + 1)) fun y hy ↦ ENNReal.ofReal_le_ofReal (hpt x hx y hy)
        _ ≤ ∫⁻ y in Ioo 0 1, ENNReal.ofReal (|u x - u y| / |x - y| ^ (1 + s)) :=
            lintegral_mono' (Measure.restrict_mono (hI_sub (n + 1)) le_rfl) le_rfl
    have hln_rpow : (l n) ^ (-(1 + s)) * l n = (l n) ^ (-s) := by
      nth_rw 2 [← Real.rpow_one (l n)]; rw [← Real.rpow_add hln_pos]; ring_nf
    have hln_rpow2 : (l n) ^ (-s) * l n = (l n) ^ (1 - s) := by
      nth_rw 2 [← Real.rpow_one (l n)]; rw [← Real.rpow_add hln_pos]; ring_nf
    calc ENNReal.ofReal (c * (l n) ^ (1 - s))
        ≤ ENNReal.ofReal (2 * (2 * S⁻¹) ^ (-(1 + s)) * (l n) ^ (-(1 + s)) *
            (S⁻¹ * l (n + 1)) * (S⁻¹ * l n)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc c * (l n) ^ (1 - s)
              = 2 * (2 * S⁻¹) ^ (-(1 + s)) * S⁻¹ ^ 2 * (2 : ℝ) ^ (-p) *
                  ((l n) ^ (-s) * l n) := by rw [hln_rpow2]
            _ = 2 * (2 * S⁻¹) ^ (-(1 + s)) * (l n) ^ (-(1 + s)) *
                  (S⁻¹ * ((2 : ℝ) ^ (-p) * l n)) * (S⁻¹ * l n) := by rw [← hln_rpow]; ring
            _ ≤ _ := by gcongr
      _ = ∫⁻ _ in I n, ENNReal.ofReal (2 * (2 * S⁻¹) ^ (-(1 + s)) * (l n) ^ (-(1 + s)) *
            (S⁻¹ * l (n + 1))) := by
          rw [setLIntegral_const, hvol_n, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ∫⁻ x in I n, ∫⁻ y in Ioo 0 1, ENNReal.ofReal (|u x - u y| / |x - y| ^ (1 + s)) :=
          setLIntegral_mono' (hI_meas n) hinner_ge
  have hle_energy : ∑' n : ℕ, ENNReal.ofReal (c * (l n) ^ (1 - s)) ≤ slobodeckijL1Energy s 0 1 u :=
    (tsum_le_tsum hterm_ge).trans <|
      ((lintegral_iUnion hI_meas hI_disj _).symm.trans_le
        (lintegral_mono' (Measure.restrict_mono (iUnion_subset hI_sub) le_rfl) le_rfl))
  let g_nn : ℕ → ℝ≥0 := fun n ↦ ⟨c * (l n) ^ (1 - s), by positivity⟩
  have hcoe_ne_top : (∑' n : ℕ, (g_nn n : ℝ≥0∞)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hmem.2.ne (le_trans (le_of_eq ?_) hle_energy)
    exact tsum_congr fun n ↦ (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
  rw [ENNReal.tsum_coe_ne_top_iff_summable] at hcoe_ne_top
  have hsumm : Summable (fun n : ℕ ↦ c * (l n) ^ (1 - s)) := NNReal.summable_coe.mpr hcoe_ne_top
  have hsumm_rpow : Summable (fun n : ℕ ↦ (l n) ^ (1 - s)) :=
    (hsumm.mul_left c⁻¹).congr fun n ↦ by rw [inv_mul_cancel_left₀ hc_pos.ne']
  have hexp_lt : p * (1 - s) < 1 := by dsimp only [p]; nlinarith [sq_pos_of_pos hs0]
  have hnot : ¬ Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ ^ (p * (1 - s))) := by
    rw [summable_nat_add_iff 1 (f := fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (p * (1 - s)))]
    simpa [Real.inv_rpow] using Real.summable_nat_rpow_inv.not.mpr (not_lt.mpr hexp_lt.le)
  exact hnot (hsumm_rpow.congr fun n ↦ by
    dsimp only [l]; push_cast
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n + 1), neg_mul,
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ n + 1),
      Real.inv_rpow (by positivity : (0 : ℝ) ≤ n + 1)])

/-- The $k$-th Rademacher square-wave function on `ℝ`, oscillating with sign
`(-1) ^ ⌊2 ^ k * x⌋₊`. -/
def rademacherSeq (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ ⌊(2 : ℝ) ^ k * x⌋₊

theorem rademacherSeq_def (k : ℕ) (x : ℝ) :
    rademacherSeq k x = (-1 : ℝ) ^ ⌊(2 : ℝ) ^ k * x⌋₊ :=
  rfl

@[simp, grind =]
theorem abs_rademacherSeq (k : ℕ) (x : ℝ) : |rademacherSeq k x| = 1 := by
  simp [rademacherSeq_def]

/-- Measurability of `rademacherSeq k`. -/
theorem measurable_rademacherSeq (k : ℕ) : Measurable (rademacherSeq k) :=
  measurable_from_nat.comp (Nat.measurable_floor.comp (measurable_const_mul ((2 : ℝ) ^ k)))

/-- Every `rademacherSeq k` belongs to $L^1(0, 1)$ with unit $L^1$ norm. -/
theorem memLp_one_rademacherSeq (k : ℕ) :
    MemLp (rademacherSeq k) 1 (volume.restrict (Ioo 0 1)) ∧
      ∫ x in Ioo 0 1, |rademacherSeq k x| = 1 := by
  have hint : IntegrableOn (rademacherSeq k) (Ioo 0 1) volume :=
    (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
      (measurable_rademacherSeq k).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simp)
  refine ⟨memLp_one_iff_integrable.mpr hint, ?_⟩
  simp [Real.volume_real_Ioo_of_le zero_le_one]

/-- Exact unit $L^1(0, 1)$ separation between distinct Rademacher functions. -/
theorem integral_abs_rademacherSeq_sub {j k : ℕ} (hjk : j < k) :
    ∫ x in Ioo 0 1, |rademacherSeq j x - rademacherSeq k x| = 1 := by
  have hk1 : 1 ≤ k := Nat.one_le_of_lt hjk
  let m : ℕ := 2 ^ (k - 1)
  have hm_pos : 0 < m := pow_pos (by decide) _
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
  have h2k_eq : (2 : ℝ) ^ k = 2 * m := by
    dsimp only [m]; norm_cast; rw [← pow_succ', Nat.sub_add_cancel hk1]
  let A : ℕ → Set ℝ := fun p ↦ Ico ((2 * p : ℝ) / (2 : ℝ) ^ k) ((2 * p + 1 : ℝ) / (2 : ℝ) ^ k)
  let B : ℕ → Set ℝ := fun p ↦ Ico ((2 * p + 1 : ℝ) / (2 : ℝ) ^ k) ((2 * p + 2 : ℝ) / (2 : ℝ) ^ k)
  let P : ℕ → Set ℝ := fun p ↦ Ico ((2 * p : ℝ) / (2 : ℝ) ^ k) ((2 * p + 2 : ℝ) / (2 : ℝ) ^ k)
  have hP_eq : ∀ p, P p = Ico (0 + (p : ℝ) * ((1 - 0) / m)) (0 + ((p : ℝ) + 1) * ((1 - 0) / m)) :=
    fun p ↦ by dsimp only [P]; rw [h2k_eq]; congr 1 <;> field_simp [hm_pos.ne'] <;> ring
  have hP_union : (⋃ p ∈ Finset.range m, P p) = Ico 0 1 := by
    simp_rw [hP_eq]; exact iUnion_subinterval_eq_Ico zero_lt_one hm_pos
  have hP_disj : Set.PairwiseDisjoint (↑(Finset.range m)) P := by
    have hP_fun : P = fun p : ℕ ↦
        Ico (0 + (p : ℝ) * ((1 - 0) / m)) (0 + ((p : ℝ) + 1) * ((1 - 0) / m)) := funext hP_eq
    rw [hP_fun]
    exact fun p _ q _ hpq ↦ subinterval_disjoint 0 1 m hpq
  have hdiff_int :
      IntegrableOn (fun x ↦ |rademacherSeq j x - rademacherSeq k x|) (Ico 0 1) volume :=
    (integrableOn_const (hs := measure_Ico_lt_top.ne) (C := (2 : ℝ))).mono'
      (continuous_abs.measurable.comp
        ((measurable_rademacherSeq j).sub (measurable_rademacherSeq k))).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        calc |rademacherSeq j x - rademacherSeq k x|
            ≤ |rademacherSeq j x| + |rademacherSeq k x| := abs_sub _ _
          _ = 2 := by rw [abs_rademacherSeq, abs_rademacherSeq]; norm_num)
  have hj_const : ∀ p, ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      ∀ x ∈ P p, rademacherSeq j x = sgn := fun p ↦ by
    let d : ℕ := 2 ^ (k - 1 - j)
    have hd_pos : 0 < d := pow_pos (by decide) _
    have hpow_jk : (2 : ℝ) ^ k = (2 : ℝ) ^ j * (2 * d) := by
      dsimp only [d]; norm_cast; rw [← pow_succ', ← pow_add]; congr 1; omega
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos zero_lt_two j
    refine ⟨(-1 : ℝ) ^ (p / d), ?_, fun x hx ↦ ?_⟩
    · rcases Nat.even_or_odd (p / d) with h | h
      · exact Or.inl h.neg_one_pow
      · exact Or.inr h.neg_one_pow
    · have hd1 : (2 : ℝ) ^ j * ((2 * p : ℝ) / (2 : ℝ) ^ k) = (2 * p : ℝ) / (2 * d) := by
        rw [hpow_jk]; field_simp [h2j_pos.ne']
      have hd2 : (2 : ℝ) ^ j * ((2 * p + 2 : ℝ) / (2 : ℝ) ^ k) = (2 * p + 2 : ℝ) / (2 * d) := by
        rw [hpow_jk]; field_simp [h2j_pos.ne']
      have hx1 : (2 * p : ℝ) / (2 * d) ≤ (2 : ℝ) ^ j * x :=
        hd1 ▸ mul_le_mul_of_nonneg_left hx.1 h2j_pos.le
      have hx2 : (2 : ℝ) ^ j * x < (2 * p + 2 : ℝ) / (2 * d) :=
        hd2 ▸ mul_lt_mul_of_pos_left hx.2 h2j_pos
      have hleft : ((p / d : ℕ) : ℝ) ≤ (2 * p : ℝ) / (2 * d) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * d)]
        have : (d : ℝ) * (p / d : ℕ) ≤ p := by exact_mod_cast Nat.mul_div_le p d
        linarith
      have hright : (2 * p + 2 : ℝ) / (2 * d) ≤ (((p / d : ℕ) + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * d)]
        have hp_le : p + 1 ≤ d * (p / d + 1) := by
          linarith [Nat.lt_div_mul_add (a := p) hd_pos, Nat.mul_comm d (p / d + 1)]
        have : (p : ℝ) + 1 ≤ d * ((p / d : ℕ) + 1) := by exact_mod_cast hp_le
        push_cast; linarith
      have h2jx_nn : 0 ≤ (2 : ℝ) ^ j * x := (Nat.cast_nonneg (p / d)).trans (hleft.trans hx1)
      have hfl : ⌊(2 : ℝ) ^ j * x⌋₊ = p / d :=
        (Nat.floor_eq_iff h2jx_nn).mpr ⟨hleft.trans hx1, by simpa using hx2.trans_le hright⟩
      simp [rademacherSeq_def, hfl]
  have hP_int : ∀ p ∈ Finset.range m,
      ∫ x in P p, |rademacherSeq j x - rademacherSeq k x| = (m : ℝ)⁻¹ := fun p hp ↦ by
    obtain ⟨sgn, hsgn, hj_eq⟩ := hj_const p
    have hsubA : A p ⊆ P p := fun x hx ↦ ⟨hx.1, hx.2.trans (by gcongr; linarith)⟩
    have hsubB : B p ⊆ P p := fun x hx ↦ ⟨(by gcongr; linarith : _ ≤ _).trans hx.1, hx.2⟩
    have hA_val : ∀ x ∈ A p, rademacherSeq k x = 1 := fun x hx ↦ by
      have hx0 : 0 ≤ x := (div_nonneg (by positivity) h2k_pos.le).trans hx.1
      have hfl : ⌊(2 : ℝ) ^ k * x⌋₊ = 2 * p :=
        (Nat.floor_eq_iff (mul_nonneg h2k_pos.le hx0)).mpr
          ⟨by push_cast; linarith [(div_le_iff₀ h2k_pos).mp hx.1],
           by push_cast; linarith [(lt_div_iff₀ h2k_pos).mp hx.2]⟩
      simp [rademacherSeq_def, hfl]
    have hB_val : ∀ x ∈ B p, rademacherSeq k x = -1 := fun x hx ↦ by
      have hx0 : 0 ≤ x := (div_nonneg (by positivity) h2k_pos.le).trans hx.1
      have hfl : ⌊(2 : ℝ) ^ k * x⌋₊ = 2 * p + 1 :=
        (Nat.floor_eq_iff (mul_nonneg h2k_pos.le hx0)).mpr
          ⟨by push_cast; linarith [(div_le_iff₀ h2k_pos).mp hx.1],
           by push_cast; linarith [(lt_div_iff₀ h2k_pos).mp hx.2]⟩
      simp [rademacherSeq_def, hfl, pow_add]
    have hsubP : P p ⊆ Ico 0 1 := hP_union ▸ subset_biUnion_of_mem hp
    have hAB_union : A p ∪ B p = P p :=
      Ico_union_Ico_eq_Ico (by gcongr; linarith) (by gcongr; linarith)
    have hdisjAB : Disjoint (A p) (B p) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
    have hIA : ∫ x in A p, |rademacherSeq j x - rademacherSeq k x| =
        ((2 : ℝ) ^ k)⁻¹ * |sgn - 1| := by
      have hcongr : ∫ x in A p, |rademacherSeq j x - rademacherSeq k x| =
          ∫ _ in A p, |sgn - 1| :=
        setIntegral_congr_fun measurableSet_Ico fun x hx ↦ by
          rw [hj_eq x (hsubA hx), hA_val x hx]
      rw [hcongr, setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le (by gcongr; linarith),
        show ((2 * p + 1 : ℝ) / (2 : ℝ) ^ k - (2 * p : ℝ) / (2 : ℝ) ^ k) = ((2 : ℝ) ^ k)⁻¹ by
          rw [← sub_div]; ring_nf]
    have hIB : ∫ x in B p, |rademacherSeq j x - rademacherSeq k x| =
        ((2 : ℝ) ^ k)⁻¹ * |sgn - -1| := by
      have hcongr : ∫ x in B p, |rademacherSeq j x - rademacherSeq k x| =
          ∫ _ in B p, |sgn - -1| :=
        setIntegral_congr_fun measurableSet_Ico fun x hx ↦ by
          rw [hj_eq x (hsubB hx), hB_val x hx]
      rw [hcongr, setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le (by gcongr; linarith),
        show ((2 * p + 2 : ℝ) / (2 : ℝ) ^ k - (2 * p + 1 : ℝ) / (2 : ℝ) ^ k) = ((2 : ℝ) ^ k)⁻¹ by
          rw [← sub_div]; ring_nf]
    rw [← hAB_union, setIntegral_union hdisjAB measurableSet_Ico
      (hdiff_int.mono_set (hsubA.trans hsubP)) (hdiff_int.mono_set (hsubB.trans hsubP)),
      hIA, hIB, h2k_eq]
    rcases hsgn with rfl | rfl <;> norm_num <;> ring
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ico, ← hP_union,
    integral_biUnion_finset (Finset.range m) (fun _ _ ↦ measurableSet_Ico) hP_disj
      fun p hp ↦ hdiff_int.mono_set (show P p ⊆ Ico 0 1 from hP_union ▸ subset_biUnion_of_mem hp),
    Finset.sum_congr rfl hP_int, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm_pos.ne')]

/-- The Rademacher sequence has $W^{s, 1}(0, 1)$ energy diverging to `∞` and is not totally
bounded in $L^1(0, 1)$, witnessing the sharpness of the uniform $W^{s, 1}$ energy bound in
`totallyBounded_memLp_one_of_slobodeckijL1Energy_le` and
`exists_subseq_tendsto_of_slobodeckijL1Energy_le`. -/
theorem not_totallyBounded_rademacherSeq :
    (∀ {s : ℝ}, 0 < s → s < 1 →
      Tendsto (fun k ↦ slobodeckijL1Energy s 0 1 (rademacherSeq k)) atTop (𝓝 ⊤)) ∧
    ¬ TotallyBounded (Set.range fun k ↦ (memLp_one_rademacherSeq k).1.toLp (rademacherSeq k)) := by
  refine ⟨?_, ?_⟩
  · intro s hs0 _hs1
    have hlower : ∀ k : ℕ, 1 ≤ k →
        ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * s - s - 1)) ≤
          slobodeckijL1Energy s 0 1 (rademacherSeq k) := by
      intro k hk1
      let m : ℕ := 2 ^ (k - 1)
      have hm_pos : 0 < m := pow_pos (by decide) _
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
      have h2k_eq : (2 : ℝ) ^ k = 2 * m := by
        dsimp only [m]; norm_cast; rw [← pow_succ', Nat.sub_add_cancel hk1]
      let A : ℕ → Set ℝ :=
        fun p ↦ Ioo ((2 * p : ℝ) / (2 : ℝ) ^ k) ((2 * p + 1 : ℝ) / (2 : ℝ) ^ k)
      let B : ℕ → Set ℝ :=
        fun p ↦ Ioo ((2 * p + 1 : ℝ) / (2 : ℝ) ^ k) ((2 * p + 2 : ℝ) / (2 : ℝ) ^ k)
      have hA_sub : ∀ p ∈ Finset.range m, A p ⊆ Ioo 0 1 := fun p hp x hx ↦ by
        have hp2 : (2 * p + 1 : ℝ) ≤ (2 : ℝ) ^ k := by
          rw [h2k_eq]; have : (p + 1 : ℝ) ≤ m := by
            exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hp)
          linarith
        exact ⟨lt_of_le_of_lt (by positivity) hx.1,
          hx.2.trans_le (div_le_one_of_le₀ hp2 h2k_pos.le)⟩
      have hB_sub : ∀ p ∈ Finset.range m, B p ⊆ Ioo 0 1 := fun p hp x hx ↦ by
        have hp2 : (2 * p + 2 : ℝ) ≤ (2 : ℝ) ^ k := by
          rw [h2k_eq]; have : (p + 1 : ℝ) ≤ m := by
            exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hp)
          linarith
        exact ⟨lt_of_le_of_lt (by positivity) hx.1,
          hx.2.trans_le (div_le_one_of_le₀ hp2 h2k_pos.le)⟩
      have hA_disj : Set.PairwiseDisjoint (↑(Finset.range m)) A := fun p _ q _ hpq ↦
        Set.disjoint_left.mpr fun x hxp hxq ↦ by
          rcases lt_or_gt_of_ne hpq with hlt | hgt
          · have hpq_le : (p + 1 : ℝ) ≤ q := by exact_mod_cast Nat.succ_le_of_lt hlt
            have : (2 * p + 1 : ℝ) ≤ 2 * q := by linarith
            linarith [hxp.2, hxq.1, div_le_div_of_nonneg_right this h2k_pos.le]
          · have hqp_le : (q + 1 : ℝ) ≤ p := by exact_mod_cast Nat.succ_le_of_lt hgt
            have : (2 * q + 1 : ℝ) ≤ 2 * p := by linarith
            linarith [hxq.2, hxp.1, div_le_div_of_nonneg_right this h2k_pos.le]
      have hterm : ∀ p ∈ Finset.range m,
          ENNReal.ofReal ((m : ℝ)⁻¹ * (2 : ℝ) ^ ((k : ℝ) * s - s - 1)) ≤
            ∫⁻ x in A p, ∫⁻ y in Ioo 0 1,
              ENNReal.ofReal (|rademacherSeq k x - rademacherSeq k y| / |x - y| ^ (1 + s)) := by
        intro p hp
        have hvolA : volume (A p) = ENNReal.ofReal ((2 : ℝ) ^ k)⁻¹ := by
          rw [Real.volume_Ioo, ← sub_div]; ring_nf
        have hvolB : volume (B p) = ENNReal.ofReal ((2 : ℝ) ^ k)⁻¹ := by
          rw [Real.volume_Ioo, ← sub_div]; ring_nf
        have hpt : ∀ x ∈ A p, ∀ y ∈ B p,
            2 * (2 / (2 : ℝ) ^ k) ^ (-(1 + s)) ≤
              |rademacherSeq k x - rademacherSeq k y| / |x - y| ^ (1 + s) := fun x hx y hy ↦ by
          have hx0 : 0 ≤ x := (div_nonneg (by positivity) h2k_pos.le).trans hx.1.le
          have hy0 : 0 ≤ y := (div_nonneg (by positivity) h2k_pos.le).trans hy.1.le
          have hflx : ⌊(2 : ℝ) ^ k * x⌋₊ = 2 * p :=
            (Nat.floor_eq_iff (mul_nonneg h2k_pos.le hx0)).mpr
              ⟨by push_cast; linarith [(div_le_iff₀ h2k_pos).mp hx.1.le],
               by push_cast; linarith [(lt_div_iff₀ h2k_pos).mp hx.2]⟩
          have hfly : ⌊(2 : ℝ) ^ k * y⌋₊ = 2 * p + 1 :=
            (Nat.floor_eq_iff (mul_nonneg h2k_pos.le hy0)).mpr
              ⟨by push_cast; linarith [(div_le_iff₀ h2k_pos).mp hy.1.le],
               by push_cast; linarith [(lt_div_iff₀ h2k_pos).mp hy.2]⟩
          rw [show rademacherSeq k x = 1 by simp [rademacherSeq_def, hflx],
            show rademacherSeq k y = -1 by simp [rademacherSeq_def, hfly, pow_add],
            show |(1 : ℝ) - -1| = 2 by norm_num, Real.rpow_neg (by positivity),
            div_eq_mul_inv (2 : ℝ) (|x - y| ^ (1 + s))]
          have hdist_pos : 0 < |x - y| := abs_pos.mpr (by linarith [hx.2, hy.1])
          have hdist_le : |x - y| ≤ 2 / (2 : ℝ) ^ k := by
            rw [abs_of_neg (by linarith [hx.2, hy.1])]
            have hgap : (2 * p + 2 : ℝ) / (2 : ℝ) ^ k - (2 * p : ℝ) / (2 : ℝ) ^ k =
                2 / (2 : ℝ) ^ k := by
              rw [← sub_div]; ring_nf
            linarith [hx.1, hy.2]
          gcongr
        have hconst_eq : (m : ℝ)⁻¹ * (2 : ℝ) ^ ((k : ℝ) * s - s - 1) =
            2 * (2 / (2 : ℝ) ^ k) ^ (-(1 + s)) * ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹ := by
          have hm_r : (m : ℝ)⁻¹ = (2 : ℝ) ^ (1 - (k : ℝ)) := by
            dsimp only [m]
            rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
              ← Real.rpow_neg zero_lt_two.le, Nat.cast_sub hk1, Nat.cast_one]
            congr 1; ring
          have hk_inv : ((2 : ℝ) ^ k)⁻¹ = (2 : ℝ) ^ (-(k : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_neg zero_lt_two.le]
          have hdiv : (2 : ℝ) / (2 : ℝ) ^ k = (2 : ℝ) ^ (1 - (k : ℝ)) := by
            rw [Real.rpow_sub zero_lt_two, Real.rpow_one, Real.rpow_natCast]
          calc (m : ℝ)⁻¹ * (2 : ℝ) ^ ((k : ℝ) * s - s - 1)
              = (2 : ℝ) ^ (1 - (k : ℝ)) * (2 : ℝ) ^ ((k : ℝ) * s - s - 1) := by rw [hm_r]
            _ = (2 : ℝ) ^ ((1 - (k : ℝ)) + ((k : ℝ) * s - s - 1)) := by
                rw [← Real.rpow_add zero_lt_two]
            _ = (2 : ℝ) ^ ((1 : ℝ) + (1 - (k : ℝ)) * (-(1 + s)) + (-(k : ℝ)) + (-(k : ℝ))) := by
                congr 1; ring
            _ = (2 : ℝ) * ((2 : ℝ) ^ (1 - (k : ℝ))) ^ (-(1 + s)) * (2 : ℝ) ^ (-(k : ℝ)) *
                  (2 : ℝ) ^ (-(k : ℝ)) := by
                simp only [Real.rpow_add zero_lt_two, Real.rpow_one, Real.rpow_mul zero_lt_two.le]
            _ = 2 * (2 / (2 : ℝ) ^ k) ^ (-(1 + s)) * ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹ := by
                rw [← hdiv, ← hk_inv]
        rw [hconst_eq]
        calc ENNReal.ofReal (2 * (2 / (2 : ℝ) ^ k) ^ (-(1 + s)) * ((2 : ℝ) ^ k)⁻¹ *
              ((2 : ℝ) ^ k)⁻¹)
            = ∫⁻ _ in A p, ENNReal.ofReal
                (2 * (2 / (2 : ℝ) ^ k) ^ (-(1 + s)) * ((2 : ℝ) ^ k)⁻¹) := by
              rw [setLIntegral_const, hvolA, ← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ∫⁻ x in A p, ∫⁻ y in Ioo 0 1,
                ENNReal.ofReal (|rademacherSeq k x - rademacherSeq k y| / |x - y| ^ (1 + s)) := by
              refine setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_
              calc ENNReal.ofReal (2 * (2 / (2 : ℝ) ^ k) ^ (-(1 + s)) * ((2 : ℝ) ^ k)⁻¹)
                  = ∫⁻ _ in B p, ENNReal.ofReal (2 * (2 / (2 : ℝ) ^ k) ^ (-(1 + s))) := by
                    rw [setLIntegral_const, hvolB, ← ENNReal.ofReal_mul (by positivity)]
                _ ≤ ∫⁻ y in B p,
                      ENNReal.ofReal
                        (|rademacherSeq k x - rademacherSeq k y| / |x - y| ^ (1 + s)) :=
                    setLIntegral_mono' measurableSet_Ioo fun y hy ↦
                      ENNReal.ofReal_le_ofReal (hpt x hx y hy)
                _ ≤ _ := lintegral_mono' (Measure.restrict_mono (hB_sub p hp) le_rfl) le_rfl
      calc ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * s - s - 1))
          = ∑ _ ∈ Finset.range m, ENNReal.ofReal ((m : ℝ)⁻¹ * (2 : ℝ) ^ ((k : ℝ) * s - s - 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
              ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm_pos.ne'), one_mul]
        _ ≤ ∑ p ∈ Finset.range m, ∫⁻ x in A p, ∫⁻ y in Ioo 0 1,
              ENNReal.ofReal (|rademacherSeq k x - rademacherSeq k y| / |x - y| ^ (1 + s)) :=
            Finset.sum_le_sum hterm
        _ = ∫⁻ x in ⋃ p ∈ Finset.range m, A p, ∫⁻ y in Ioo 0 1,
              ENNReal.ofReal (|rademacherSeq k x - rademacherSeq k y| / |x - y| ^ (1 + s)) :=
            (lintegral_biUnion_finset hA_disj (fun _ _ ↦ measurableSet_Ioo) _).symm
        _ ≤ slobodeckijL1Energy s 0 1 (rademacherSeq k) :=
            lintegral_mono' (Measure.restrict_mono (iUnion₂_subset hA_sub) le_rfl) le_rfl
    refine ENNReal.tendsto_nhds_top fun N ↦ ?_
    have htend_exp : Tendsto (fun k : ℕ ↦ (k : ℝ) * s - s - 1) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.atTop_mul_const hs0).atTop_add tendsto_const_nhds).atTop_add
        tendsto_const_nhds
    have htend_pow : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ ((k : ℝ) * s - s - 1)) atTop atTop :=
      (_root_.tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp htend_exp
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      ((htend_pow.eventually_gt_atTop (N : ℝ)).and (eventually_ge_atTop 1))
    refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
    calc (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) := by simp
      _ < ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * s - s - 1)) :=
          (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos zero_lt_two _)).mpr (hK k hk).1
      _ ≤ slobodeckijL1Energy s 0 1 (rademacherSeq k) := hlower k (hK k hk).2
  · intro htb
    obtain ⟨t, ht_fin, hcov⟩ := Metric.totallyBounded_iff.mp htb (1 / 2) (by norm_num)
    let U := fun k : ℕ ↦ (memLp_one_rademacherSeq k).1.toLp (rademacherSeq k)
    have hsep : ∀ j k : ℕ, j ≠ k → dist (U j) (U k) = 1 := fun j k hjk ↦ by
      rw [dist_eq_norm, norm_Lp_one_Ioo_eq_integral_abs]
      have hae : (fun x ↦ |(U j - U k) x|) =ᵐ[volume.restrict (Ioo 0 1)]
          fun x ↦ |rademacherSeq j x - rademacherSeq k x| := by
        filter_upwards [Lp.coeFn_sub (U j) (U k), (memLp_one_rademacherSeq j).1.coeFn_toLp,
          (memLp_one_rademacherSeq k).1.coeFn_toLp] with x hsub hj hk
        rw [hsub, Pi.sub_apply, hj, hk]
      rw [integral_congr_ae hae]
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · exact integral_abs_rademacherSeq_sub hlt
      · simpa only [abs_sub_comm] using integral_abs_rademacherSeq_sub hgt
    choose g hg_mem hg_dist using fun k : ℕ ↦
      (by simpa using hcov (mem_range_self k) : ∃ y ∈ t, dist (U k) y < 1 / 2)
    have hinj : Function.Injective (fun k : ℕ ↦ (⟨g k, hg_mem k⟩ : t)) := fun j k hjk ↦ by
      by_contra hne
      have hgm : g j = g k := congrArg Subtype.val hjk
      have hg_j : dist (U j) (g k) < 1 / 2 := hgm ▸ hg_dist j
      have hlt : dist (U j) (U k) < 1 / 2 + 1 / 2 :=
        (dist_triangle (U j) (g k) (U k)).trans_lt
          (by rw [dist_comm (g k) (U k)]; exact add_lt_add hg_j (hg_dist k))
      linarith [hsep j k hne]
    have : Finite t := ht_fin.to_subtype
    exact Infinite.not_finite (Finite.of_injective _ hinj)

end Witnesses

end MeasureTheory
