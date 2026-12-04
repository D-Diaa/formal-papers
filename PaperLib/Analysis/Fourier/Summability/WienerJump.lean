module

public import PaperLib.Analysis.Fourier.Summability.Kernels
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import PaperLib.Analysis.Fourier.Modulus
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Topology.Algebra.Group.Order

/-!
# Wiener's Quantitative Jump Theorem on `UnitAddCircle`

One-sided limits and jumps of $1$-periodic BV functions on $\mathbb{R}$, periodic
Lebesgue--Stieltjes decomposition on `UnitAddCircle`, periodic Stieltjes integration by parts and
BV Fourier decay, and Wiener's quantitative jump theorem in Fejér, Cesàro, BV, and Abel-summed
logarithmic forms (Wiener 1924; Zygmund 2002, Ch. III §9).
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal Topology

namespace AddCircle

/-! ### 1. One-Sided Limits, Periodic Jumps, and Square-Wave Witness -/

/-- The right-hand limit `lim_{y → x⁺} g(y)` of `g : ℝ → ℂ` at `x : ℝ`. -/
def rightLimit (g : ℝ → ℂ) (x : ℝ) : ℂ := limUnder (𝓝[>] x) g

/-- Function-level definitional formula for `AddCircle.rightLimit`. -/
theorem rightLimit_def (g : ℝ → ℂ) : rightLimit g = fun x ↦ limUnder (𝓝[>] x) g := by rfl

@[simp] theorem rightLimit_apply (g : ℝ → ℂ) (x : ℝ) : rightLimit g x = limUnder (𝓝[>] x) g := by
  rfl

/-- The left-hand limit `lim_{y → x⁻} g(y)` of `g : ℝ → ℂ` at `x : ℝ`. -/
def leftLimit (g : ℝ → ℂ) (x : ℝ) : ℂ := limUnder (𝓝[<] x) g

/-- Function-level definitional formula for `AddCircle.leftLimit`. -/
theorem leftLimit_def (g : ℝ → ℂ) : leftLimit g = fun x ↦ limUnder (𝓝[<] x) g := by rfl

@[simp] theorem leftLimit_apply (g : ℝ → ℂ) (x : ℝ) : leftLimit g x = limUnder (𝓝[<] x) g := by rfl

/-- If `g : ℝ → ℂ` is `1`-periodic, then `AddCircle.rightLimit g` is `1`-periodic. -/
theorem rightLimit_periodic {g : ℝ → ℂ} (hg : Function.Periodic g 1) :
    Function.Periodic (rightLimit g) 1 := fun x ↦ by
  rw [rightLimit, rightLimit, ← Filter.map_add_right_nhdsGT, limUnder, limUnder, Filter.map_map]
  congr 2; ext y; exact hg y

/-- If `g : ℝ → ℂ` is `1`-periodic, then `AddCircle.leftLimit g` is `1`-periodic. -/
theorem leftLimit_periodic {g : ℝ → ℂ} (hg : Function.Periodic g 1) :
    Function.Periodic (leftLimit g) 1 := fun x ↦ by
  rw [leftLimit, leftLimit, ← Filter.map_add_right_nhdsLT, limUnder, limUnder, Filter.map_map]
  congr 2; ext y; exact hg y

/-- The periodic jump `g(x⁺) - g(x⁻)` of `g : ℝ → ℂ` at `x : UnitAddCircle`. -/
def periodicJump (g : ℝ → ℂ) (x : UnitAddCircle) : ℂ := rightLimit g x.out - leftLimit g x.out

/-- Function-level definitional formula for `AddCircle.periodicJump`. -/
theorem periodicJump_def (g : ℝ → ℂ) :
    periodicJump g = fun x : UnitAddCircle ↦ rightLimit g x.out - leftLimit g x.out := by rfl

@[simp] theorem periodicJump_apply (g : ℝ → ℂ) (x : UnitAddCircle) :
    periodicJump g x = limUnder (𝓝[>] x.out) g - limUnder (𝓝[<] x.out) g := by rfl

/-- Representative independence: for `1`-periodic `g`, `periodicJump g (t : UnitAddCircle)` equals
`rightLimit g t - leftLimit g t` for every `t : ℝ`. -/
theorem periodicJump_coe {g : ℝ → ℂ} (hg : Function.Periodic g 1) (t : ℝ) :
    periodicJump g (t : UnitAddCircle) = rightLimit g t - leftLimit g t := by
  have heq : (((t : UnitAddCircle).out : ℝ) : UnitAddCircle) = (t : UnitAddCircle) :=
    Quotient.out_eq' _
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp heq)
  rw [zsmul_eq_mul, mul_one] at hm
  rw [periodicJump, show (t : UnitAddCircle).out = t + ((-m : ℤ) : ℝ) * 1 by push_cast; linarith,
    (rightLimit_periodic hg).int_mul (-m) t, (leftLimit_periodic hg).int_mul (-m) t]

private lemma eVariationOn_shift {E : Type*} [PseudoEMetricSpace E] {g : ℝ → E}
    (hg : Function.Periodic g 1) (a b : ℝ) (k : ℤ) :
    eVariationOn g (Set.Icc (a + k) (b + k)) = eVariationOn g (Set.Icc a b) := by
  have hp (t : ℝ) : g (t + (k : ℝ)) = g t := by simpa [zsmul_eq_mul] using hg.int_mul k t
  exact le_antisymm
    ((eVariationOn.congr fun t _ ↦ by simpa [Function.comp_apply] using hp (t - k)).le.trans
      (eVariationOn.comp_le_of_monotoneOn g (fun t : ℝ ↦ t - k)
        (fun _ _ _ _ h ↦ by linarith) fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    ((eVariationOn.congr fun t _ ↦ by simp [Function.comp_apply, hp]).le.trans
      (eVariationOn.comp_le_of_monotoneOn g (fun t : ℝ ↦ t + k)
        (fun _ _ _ _ h ↦ by linarith) fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩))

private lemma boundedVariationOn_Icc_of_periodic {E : Type*} [PseudoEMetricSpace E] {g : ℝ → E}
    (hg_per : Function.Periodic g 1) (hg_bv : BoundedVariationOn g (Set.Icc 0 1)) (a b : ℝ) :
    BoundedVariationOn g (Set.Icc a b) := by
  have hstep (k : ℤ) (n : ℕ) : BoundedVariationOn g (Set.Icc (k : ℝ) (k + n)) := by
    induction n with
    | zero => simp
    | succ m ih =>
      have h1 : eVariationOn g (Set.Icc ((k : ℝ) + m) ((k : ℝ) + (m + 1 : ℕ))) ≠ ∞ := by
        rw [show Set.Icc ((k : ℝ) + m) ((k : ℝ) + (m + 1 : ℕ)) =
            Set.Icc (0 + ((k + m : ℤ) : ℝ)) (1 + ((k + m : ℤ) : ℝ)) by push_cast; ring_nf,
          eVariationOn_shift hg_per 0 1 (k + m)]; exact hg_bv
      have hadd := eVariationOn.Icc_add_Icc g (s := Set.univ) (a := (k : ℝ)) (b := (k : ℝ) + m)
        (c := (k : ℝ) + (m + 1 : ℕ)) (le_add_of_nonneg_right (Nat.cast_nonneg _))
        (by push_cast; linarith) (mem_univ _)
      simp only [univ_inter] at hadd; rw [BoundedVariationOn, ← hadd]
      exact ENNReal.add_ne_top.mpr ⟨ih, h1⟩
  refine (hstep ⌊a⌋ (⌈b⌉ - ⌊a⌋).toNat).mono fun _ ht ↦ ⟨(Int.floor_le a).trans ht.1, ht.2.trans ?_⟩
  exact (Int.le_ceil b).trans (by exact_mod_cast (show ⌈b⌉ ≤ ⌊a⌋ + ((⌈b⌉ - ⌊a⌋).toNat : ℤ) by
    have := Int.self_le_toNat (⌈b⌉ - ⌊a⌋); omega))

/-- Every `1`-periodic BV function `g : ℝ → ℂ` tends to `AddCircle.rightLimit g x` as `y → x⁺`. -/
theorem tendsto_rightLimit_of_periodic_boundedVariation {g : ℝ → ℂ}
    (hg_per : Function.Periodic g 1) (hg_bv : BoundedVariationOn g (Set.Icc 0 1)) (x : ℝ) :
    Tendsto g (𝓝[>] x) (𝓝 (rightLimit g x)) := by
  obtain ⟨l, hl⟩ :=
    (boundedVariationOn_Icc_of_periodic hg_per hg_bv (x - 1) (x + 1)).exists_tendsto_right x
  rw [show 𝓝[Set.Icc (x - 1) (x + 1) ∩ Set.Ioi x] x = 𝓝[>] x by
    rw [Set.inter_comm, nhdsWithin_inter_of_mem']
    exact nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith))] at hl
  exact tendsto_nhds_limUnder ⟨l, hl⟩

/-- Every `1`-periodic BV function `g : ℝ → ℂ` tends to `AddCircle.leftLimit g x` as `y → x⁻`. -/
theorem tendsto_leftLimit_of_periodic_boundedVariation {g : ℝ → ℂ}
    (hg_per : Function.Periodic g 1) (hg_bv : BoundedVariationOn g (Set.Icc 0 1)) (x : ℝ) :
    Tendsto g (𝓝[<] x) (𝓝 (leftLimit g x)) := by
  obtain ⟨l, hl⟩ :=
    (boundedVariationOn_Icc_of_periodic hg_per hg_bv (x - 1) (x + 1)).exists_tendsto_left x
  rw [show 𝓝[Set.Icc (x - 1) (x + 1) ∩ Set.Iio x] x = 𝓝[<] x by
    rw [Set.inter_comm, nhdsWithin_inter_of_mem']
    exact nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith))] at hl
  exact tendsto_nhds_limUnder ⟨l, hl⟩

/-- The `1`-periodic square wave (`1` on `[0, 1/2)` and `-1` on `[1/2, 1)` modulo `ℤ`). -/
def periodicSquareWave (t : ℝ) : ℂ := if Int.fract t < 1 / 2 then 1 else -1

/-- Function-level definitional formula for `AddCircle.periodicSquareWave`. -/
theorem periodicSquareWave_def :
    periodicSquareWave = fun t : ℝ ↦ if Int.fract t < 1 / 2 then (1 : ℂ) else -1 := by rfl

@[simp] theorem periodicSquareWave_apply (t : ℝ) :
    periodicSquareWave t = if Int.fract t < 2⁻¹ then 1 else -1 := by simp [periodicSquareWave]

/-- `AddCircle.periodicSquareWave` is `1`-periodic. -/
theorem periodicSquareWave_periodic : Function.Periodic periodicSquareWave 1 := fun t ↦ by
  simp [Int.fract_add_one]

/-- `AddCircle.periodicSquareWave` has bounded variation on `[0, 1]`. -/
theorem boundedVariationOn_periodicSquareWave :
    BoundedVariationOn periodicSquareWave (Set.Icc 0 1) := by
  have hmono (a b c : ℝ) :
      BoundedVariationOn (fun t : ℝ ↦ if t < c then (-1 : ℝ) else 1) (Set.Icc a b) := by
    have hm : MonotoneOn (fun t : ℝ ↦ if t < c then (-1 : ℝ) else 1) (Set.Icc a b) :=
      fun _ _ _ _ h ↦ by dsimp only; split_ifs <;> linarith
    exact hm.boundedVariationOn (C := 1) fun _ _ ↦ by split_ifs <;> norm_num
  have hsplit := (eVariationOn.Icc_add_Icc periodicSquareWave (s := Set.univ)
    (a := (0 : ℝ)) (b := 1 / 2) (c := 1) (by norm_num) (by norm_num) (mem_univ _)).symm
  simp only [univ_inter] at hsplit; rw [BoundedVariationOn, hsplit]
  refine ENNReal.add_ne_top.mpr ⟨ne_of_eq_of_ne (eVariationOn.congr fun t ht ↦ ?_)
      ((isometry_neg.comp Complex.isometry_ofReal).lipschitzWith.comp_boundedVariationOn
        (hmono 0 (1 / 2) (1 / 2))),
    ne_of_eq_of_ne (eVariationOn.congr fun t ht ↦ ?_)
      (Complex.isometry_ofReal.lipschitzWith.comp_boundedVariationOn (hmono (1 / 2) 1 1))⟩
  · simp only [periodicSquareWave, Int.fract_eq_self.mpr ⟨ht.1, ht.2.trans_lt (by norm_num)⟩,
      Function.comp_apply]; split_ifs <;> simp
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · simp
    · have hfr := Int.fract_eq_self.mpr ⟨by linarith [ht.1], hlt⟩
      have hnot : ¬ t < 1 / 2 := not_lt.mpr ht.1
      simp only [periodicSquareWave, hfr, hlt, hnot, ↓reduceIte, Function.comp_apply]; norm_num

/-- Squared jump sum of `AddCircle.periodicSquareWave`:
`∑' x : UnitAddCircle, ‖periodicJump periodicSquareWave x‖ ^ 2 = 8`. -/
theorem tsum_norm_sq_periodicJump_periodicSquareWave :
    ∑' x : UnitAddCircle, ‖periodicJump periodicSquareWave x‖ ^ 2 = 8 := by
  have h1_fact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hpos {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1 / 2) : periodicSquareWave s = 1 := by
    have hfr := Int.fract_eq_self.mpr ⟨h0, by linarith⟩
    rw [periodicSquareWave_apply, hfr]; split_ifs <;> first | rfl | linarith
  have hneg {s : ℝ} (h0 : 1 / 2 ≤ s) (h1 : s < 1) : periodicSquareWave s = -1 := by
    have hfr := Int.fract_eq_self.mpr ⟨by linarith, h1⟩
    rw [periodicSquareWave_apply, hfr]; split_ifs <;> first | rfl | linarith
  have hR {t b : ℝ} {c : ℂ} (hb : t < b) (h : ∀ s ∈ Set.Ioo t b, periodicSquareWave s = c) :
      rightLimit periodicSquareWave t = c :=
    (tendsto_const_nhds.congr' (Filter.mem_of_superset (Ioo_mem_nhdsGT hb)
      fun s hs ↦ (h s hs).symm)).limUnder_eq
  have hL {a t : ℝ} {c : ℂ} (ha : a < t) (h : ∀ s ∈ Set.Ioo a t, periodicSquareWave s = c) :
      leftLimit periodicSquareWave t = c :=
    (tendsto_const_nhds.congr' (Filter.mem_of_superset (Ioo_mem_nhdsLT ha)
      fun s hs ↦ (h s hs).symm)).limUnder_eq
  have hj0 : periodicJump periodicSquareWave (0 : UnitAddCircle) = 2 := by
    rw [show (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) from rfl,
      periodicJump_coe periodicSquareWave_periodic,
      hR (by norm_num : (0 : ℝ) < 1 / 2) (fun _ hs ↦ hpos hs.1.le hs.2),
      hL (by norm_num : (-1 / 2 : ℝ) < 0) (fun s hs ↦ by
        rw [← periodicSquareWave_periodic s]; exact hneg (by linarith [hs.1]) (by linarith [hs.2]))]
    norm_num
  have hjhalf : periodicJump periodicSquareWave ((1 / 2 : ℝ) : UnitAddCircle) = -2 := by
    rw [periodicJump_coe periodicSquareWave_periodic,
      hR (by norm_num : (1 / 2 : ℝ) < 1) (fun _ hs ↦ hneg hs.1.le hs.2),
      hL (by norm_num : (0 : ℝ) < 1 / 2) (fun _ hs ↦ hpos hs.1.le hs.2)]; norm_num
  have hne : (0 : UnitAddCircle) ≠ ((1 / 2 : ℝ) : UnitAddCircle) := fun h ↦ by
    obtain ⟨m, hm⟩ := (coe_eq_zero_iff (p := (1 : ℝ))).mp h.symm
    rw [zsmul_eq_mul, mul_one] at hm
    have h2m : (2 : ℤ) * m = 1 := by exact_mod_cast (show (2 : ℝ) * m = 1 by linarith)
    omega
  have hzero (x : UnitAddCircle) (hx : x ∉ ({(0 : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle)} :
      Finset UnitAddCircle)) : ‖periodicJump periodicSquareWave x‖ ^ 2 = 0 := by
    set t : ℝ := (AddCircle.equivIco 1 0 x : ℝ)
    have ht : t ∈ Set.Ico (0 : ℝ) 1 := by simpa using (AddCircle.equivIco (1 : ℝ) 0 x).2
    have hxt : (t : UnitAddCircle) = x := AddCircle.coe_equivIco
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rw [← hxt, periodicJump_coe periodicSquareWave_periodic]
    rcases lt_or_gt_of_ne (show t ≠ 1 / 2 from fun h ↦ hx.2 (by rw [← hxt, h])) with hlt | hgt
    · rw [hR hlt (fun _ hs ↦ hpos (ht.1.trans hs.1.le) hs.2),
        hL (lt_of_le_of_ne ht.1 fun h ↦ hx.1 (by rw [← hxt, ← h]; rfl))
          (fun _ hs ↦ hpos hs.1.le (hs.2.trans hlt))]; simp
    · rw [hR ht.2 (fun _ hs ↦ hneg (hgt.le.trans hs.1.le) hs.2),
        hL hgt (fun _ hs ↦ hneg hs.1.le (hs.2.trans ht.2))]; simp
  rw [tsum_eq_sum hzero, Finset.sum_pair hne, hj0, hjhalf]; norm_num

/-! ### 2. Periodic Stieltjes Measures, Integration by Parts, and BV Decay -/

/-- The `n`-th Fourier–Stieltjes coefficient `∫ x, fourier (-n) x ∂μ` on `UnitAddCircle`. -/
def fourierStieltjesCoeff (μ : Measure UnitAddCircle) (n : ℤ) : ℂ :=
  ∫ x : UnitAddCircle, fourier (-n) x ∂μ

/-- Function-level definitional formula for `AddCircle.fourierStieltjesCoeff`. -/
theorem fourierStieltjesCoeff_def (μ : Measure UnitAddCircle) :
    fourierStieltjesCoeff μ = fun n : ℤ ↦ ∫ x : UnitAddCircle, fourier (-n) x ∂μ := by rfl

@[simp] theorem fourierStieltjesCoeff_apply (μ : Measure UnitAddCircle) (n : ℤ) :
    fourierStieltjesCoeff μ n = ∫ x : UnitAddCircle, fourier (-n) x ∂μ := by rfl

/-- Uniform total-mass bound `‖fourierStieltjesCoeff μ n‖ ≤ (μ univ).toReal`. -/
theorem norm_fourierStieltjesCoeff_le (μ : Measure UnitAddCircle) (n : ℤ) :
    ‖fourierStieltjesCoeff μ n‖ ≤ (μ Set.univ).toReal :=
  (norm_integral_le_integral_norm _).trans_eq <|
    (integral_congr_ae (Eventually.of_forall fun x ↦ by
      change ‖(fourier (-n) x : ℂ)‖ = (1 : ℝ); rw [fourier_apply, Circle.norm_coe])).trans
      (by simp [Measure.real])

private lemma cont_int {f : UnitAddCircle → ℂ} (hf : Continuous f) (ρ : Measure UnitAddCircle)
    [IsFiniteMeasure ρ] : Integrable f ρ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private def jordanPart (s : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (variationOnFromTo h (Set.Icc (-1) 2) (-1) (max (-1) (min 2 x)) + s * h (max (-1) (min 2 x))) / 2

private lemma clamp_mem (x : ℝ) : max (-1 : ℝ) (min 2 x) ∈ Set.Icc (-1 : ℝ) 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clamp_eq {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 2) : max (-1 : ℝ) (min 2 x) = x := by
  simp only [min_eq_right hx.2, max_eq_right hx.1]

private lemma mono_jp1 {h : ℝ → ℝ} (hh : BoundedVariationOn h (Set.Icc (-1) 2)) :
    Monotone (jordanPart 1 h) := fun x y hxy ↦ by
  simp only [jordanPart, one_mul]; gcongr 1
  exact variationOnFromTo.add_self_monotoneOn hh.locallyBoundedVariationOn
    (by norm_num) (clamp_mem x) (clamp_mem y) (max_le_max_left (-1) (min_le_min_left 2 hxy))

private lemma mono_jp2 {h : ℝ → ℝ} (hh : BoundedVariationOn h (Set.Icc (-1) 2)) :
    Monotone (jordanPart (-1) h) := fun x y hxy ↦ by
  simp only [jordanPart, neg_one_mul, ← sub_eq_add_neg]; gcongr 1
  exact variationOnFromTo.sub_self_monotoneOn hh.locallyBoundedVariationOn
    (by norm_num) (clamp_mem x) (clamp_mem y) (max_le_max_left (-1) (min_le_min_left 2 hxy))

private lemma measurable_coe_unit : Measurable (fun x : ℝ ↦ (x : UnitAddCircle)) :=
  (show Continuous fun x : ℝ ↦ (x : UnitAddCircle) from continuous_quotient_mk').measurable

private lemma leftLim_stieltjes {f : ℝ → ℝ} (hf : Monotone f) (t : ℝ) :
    Function.leftLim hf.stieltjesFunction t = Function.leftLim f t :=
  leftLim_rightLim (hf.tendsto_leftLim t)

private def periodicStieltjesOf (s : ℝ) (h : ℝ → ℝ) : Measure UnitAddCircle := by
  classical
  exact if hm : Monotone (jordanPart s h) then
    (hm.stieltjesFunction.measure.restrict (Set.Ico 0 1)).map (fun x : ℝ ↦ (x : UnitAddCircle))
  else 0

/-- Positive periodic Stieltjes measure on `UnitAddCircle` for a real-valued `1`-periodic BV
function `h : ℝ → ℝ` (defaulting to `0` if the Jordan part is not monotone). -/
def periodicStieltjesPos (h : ℝ → ℝ) : Measure UnitAddCircle := periodicStieltjesOf 1 h

/-- Negative periodic Stieltjes measure on `UnitAddCircle` for a real-valued `1`-periodic BV
function `h : ℝ → ℝ` (defaulting to `0` if the Jordan part is not monotone). -/
def periodicStieltjesNeg (h : ℝ → ℝ) : Measure UnitAddCircle := periodicStieltjesOf (-1) h

private lemma isFiniteMeasure_periodicStieltjesOf (s : ℝ) (h : ℝ → ℝ) :
    IsFiniteMeasure (periodicStieltjesOf s h) := by
  classical
  rw [periodicStieltjesOf]; split_ifs with hm
  · exact ⟨by
      rw [Measure.map_apply measurable_coe_unit MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply_univ, hm.stieltjesFunction.measure_Ico]; exact ENNReal.ofReal_lt_top⟩
  · infer_instance

/-- `AddCircle.periodicStieltjesPos h` is always a finite Borel measure on `UnitAddCircle`. -/
instance isFiniteMeasure_periodicStieltjesPos (h : ℝ → ℝ) :
    IsFiniteMeasure (periodicStieltjesPos h) := isFiniteMeasure_periodicStieltjesOf 1 h

/-- `AddCircle.periodicStieltjesNeg h` is always a finite Borel measure on `UnitAddCircle`. -/
instance isFiniteMeasure_periodicStieltjesNeg (h : ℝ → ℝ) :
    IsFiniteMeasure (periodicStieltjesNeg h) := isFiniteMeasure_periodicStieltjesOf (-1) h

private lemma stieltjes_pushforward_singleton (F : StieltjesFunction ℝ) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ((F.measure.restrict (Set.Ico 0 1)).map (fun x : ℝ ↦ (x : UnitAddCircle)))
      {(t : UnitAddCircle)} = ENNReal.ofReal (F t - Function.leftLim F t) := by
  have h1_fact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [Measure.map_apply measurable_coe_unit (measurableSet_singleton _),
    Measure.restrict_apply (measurable_coe_unit (measurableSet_singleton _)),
    show ((fun x : ℝ ↦ (x : UnitAddCircle)) ⁻¹' {(t : UnitAddCircle)}) ∩ Set.Ico 0 1 = {t} by
      ext s; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
      refine ⟨fun ⟨hs_eq, hs_mem⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨rfl, ht⟩⟩
      have h1 := AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0) (by simpa using hs_mem)
      rw [hs_eq] at h1
      exact congrArg Subtype.val
        (h1.symm.trans (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0) (by simpa using ht))),
    F.measure_singleton]

private lemma tendsto_real_rightLim_sub {h : ℝ → ℝ} (hh : BoundedVariationOn h (Set.Icc (-1) 2))
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 2) :
    Tendsto h (𝓝[>] t)
      (𝓝 (Function.rightLim (jordanPart 1 h) t - Function.rightLim (jordanPart (-1) h) t)) :=
  (((mono_jp1 hh).tendsto_rightLim t).sub ((mono_jp2 hh).tendsto_rightLim t)).congr' <|
    Filter.mem_of_superset (nhdsWithin_le_nhds (Ioo_mem_nhds ht.1 ht.2)) fun _ hy ↦ by
      simp only [Set.mem_ofPred_eq, jordanPart, clamp_eq ⟨hy.1.le, hy.2.le⟩]; ring

private lemma tendsto_real_leftLim_sub {h : ℝ → ℝ} (hh : BoundedVariationOn h (Set.Icc (-1) 2))
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 2) :
    Tendsto h (𝓝[<] t)
      (𝓝 (Function.leftLim (jordanPart 1 h) t - Function.leftLim (jordanPart (-1) h) t)) :=
  (((mono_jp1 hh).tendsto_leftLim t).sub ((mono_jp2 hh).tendsto_leftLim t)).congr' <|
    Filter.mem_of_superset (nhdsWithin_le_nhds (Ioo_mem_nhds ht.1 ht.2)) fun _ hy ↦ by
      simp only [Set.mem_ofPred_eq, jordanPart, clamp_eq ⟨hy.1.le, hy.2.le⟩]; ring

private lemma lip_re : LipschitzWith 1 Complex.re := LipschitzWith.of_dist_le_mul fun z w ↦ by
  simpa [Complex.dist_eq, Real.dist_eq] using Complex.abs_re_le_norm (z - w)

private lemma lip_im : LipschitzWith 1 Complex.im := LipschitzWith.of_dist_le_mul fun z w ↦ by
  simpa [Complex.dist_eq, Real.dist_eq] using Complex.abs_im_le_norm (z - w)

private lemma periodicStieltjes_univ_add_le {h : ℝ → ℝ}
    (hh_per : Function.Periodic h 1) (hh_bv : BoundedVariationOn h (Set.Icc 0 1)) :
    (periodicStieltjesPos h Set.univ).toReal + (periodicStieltjesNeg h Set.univ).toReal ≤
      2 * (eVariationOn h (Set.Icc 0 1)).toReal := by
  classical
  have hbv2 := boundedVariationOn_Icc_of_periodic hh_per hh_bv (-1) 2
  have hp := mono_jp1 hbv2; have hq := mono_jp2 hbv2
  simp only [periodicStieltjesPos, periodicStieltjesNeg, periodicStieltjesOf, hp, hq, ↓reduceDIte,
    Measure.map_apply measurable_coe_unit MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ, StieltjesFunction.measure_Ico, leftLim_stieltjes]
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (hp.leftLim zero_le_one)),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hq.leftLim zero_le_one))]
  refine (show _ ≤ (jordanPart 1 h 1 - jordanPart 1 h (-1)) +
      (jordanPart (-1) h 1 - jordanPart (-1) h (-1)) by
    linarith [hp.leftLim_le (x := 1) le_rfl, hp.le_leftLim (by norm_num : (-1 : ℝ) < 0),
      hq.leftLim_le (x := 1) le_rfl, hq.le_leftLim (by norm_num : (-1 : ℝ) < 0)]).trans_eq ?_
  rw [show (jordanPart 1 h 1 - jordanPart 1 h (-1)) +
      (jordanPart (-1) h 1 - jordanPart (-1) h (-1)) =
      variationOnFromTo h (Set.Icc (-1) 2) (-1) 1 by
    simp only [jordanPart, clamp_eq (by norm_num : (1 : ℝ) ∈ Icc (-1) 2),
      clamp_eq (by norm_num : (-1 : ℝ) ∈ Icc (-1) 2), variationOnFromTo.self]; ring,
    variationOnFromTo.eq_of_le _ _ (by norm_num),
    Set.inter_eq_right.mpr (Set.Icc_subset_Icc le_rfl (by norm_num))]
  have hadd := (eVariationOn.Icc_add_Icc h (s := Set.univ) (a := (-1 : ℝ)) (b := 0) (c := 1)
    (by norm_num) zero_le_one (mem_univ _)).symm
  simp only [univ_inter] at hadd
  rw [hadd, show eVariationOn h (Set.Icc (-1 : ℝ) 0) = eVariationOn h (Set.Icc 0 1) by
    simpa using eVariationOn_shift hh_per 0 1 (-1), ENNReal.toReal_add hh_bv hh_bv]; ring

private lemma real_atom_eq {h : ℝ → ℝ} (hh_per : Function.Periodic h 1)
    (hh_bv : BoundedVariationOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    (periodicStieltjesPos h {(t : UnitAddCircle)}).toReal -
        (periodicStieltjesNeg h {(t : UnitAddCircle)}).toReal =
      limUnder (𝓝[>] t) h - limUnder (𝓝[<] t) h := by
  classical
  have hbv2 := boundedVariationOn_Icc_of_periodic hh_per hh_bv (-1) 2
  have hp := mono_jp1 hbv2; have hq := mono_jp2 hbv2
  simp only [periodicStieltjesPos, periodicStieltjesNeg, periodicStieltjesOf, hp, hq, ↓reduceDIte,
    stieltjes_pushforward_singleton _ ht, leftLim_stieltjes]
  rw [hp.stieltjesFunction_eq, hq.stieltjesFunction_eq,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hp.leftLim_le_rightLim le_rfl)),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hq.leftLim_le_rightLim le_rfl)),
    (tendsto_real_rightLim_sub hbv2 ⟨by linarith [ht.1], by linarith [ht.2]⟩).limUnder_eq,
    (tendsto_real_leftLim_sub hbv2 ⟨by linarith [ht.1], by linarith [ht.2]⟩).limUnder_eq]; ring

/-- Atomic mass identification: the complex Stieltjes measure of a `1`-periodic BV function
`g : ℝ → ℂ` assigns to every singleton `{x}` precisely `AddCircle.periodicJump g x`. -/
theorem periodicStieltjes_atom_eq {g : ℝ → ℂ}
    (hg_per : Function.Periodic g 1) (hg_bv : BoundedVariationOn g (Set.Icc 0 1))
    (x : UnitAddCircle) :
    (((periodicStieltjesPos (fun t ↦ (g t).re) {x}).toReal -
        (periodicStieltjesNeg (fun t ↦ (g t).re) {x}).toReal : ℝ) : ℂ) +
      Complex.I * (((periodicStieltjesPos (fun t ↦ (g t).im) {x}).toReal -
        (periodicStieltjesNeg (fun t ↦ (g t).im) {x}).toReal : ℝ) : ℂ) =
      periodicJump g x := by
  have h1_fact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  set t : ℝ := (AddCircle.equivIco 1 0 x : ℝ)
  have ht : t ∈ Set.Ico (0 : ℝ) 1 := by simpa using (AddCircle.equivIco (1 : ℝ) 0 x).2
  have hre : BoundedVariationOn (fun s ↦ (g s).re) (Set.Icc 0 1) :=
    lip_re.comp_boundedVariationOn hg_bv
  have him : BoundedVariationOn (fun s ↦ (g s).im) (Set.Icc 0 1) :=
    lip_im.comp_boundedVariationOn hg_bv
  rw [← (AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := x)),
    real_atom_eq (fun s ↦ congrArg Complex.re (hg_per s)) hre ht,
    real_atom_eq (fun s ↦ congrArg Complex.im (hg_per s)) him ht, periodicJump_coe hg_per]
  have hlim {l : Filter ℝ} [l.NeBot] {z : ℂ} (h : Tendsto g l (𝓝 z)) :
      ((l.limUnder fun s ↦ (g s).re : ℝ) : ℂ) +
        Complex.I * ((l.limUnder fun s ↦ (g s).im : ℝ) : ℂ) = z := by
    rw [show l.limUnder (fun s ↦ (g s).re) = z.re from
          (Complex.continuous_re.continuousAt.tendsto.comp h).limUnder_eq,
      show l.limUnder (fun s ↦ (g s).im) = z.im from
          (Complex.continuous_im.continuousAt.tendsto.comp h).limUnder_eq]
    apply Complex.ext <;> simp
  push_cast
  linear_combination hlim (tendsto_rightLimit_of_periodic_boundedVariation hg_per hg_bv t) -
    hlim (tendsto_leftLimit_of_periodic_boundedVariation hg_per hg_bv t)

private lemma summable_singleton_toReal (μ : Measure UnitAddCircle) [IsFiniteMeasure μ] :
    Summable (fun x : UnitAddCircle ↦ (μ {x}).toReal) ∧
      ∑' x : UnitAddCircle, (μ {x}).toReal ≤ (μ Set.univ).toReal := by
  have hfin (s : Finset UnitAddCircle) : ∑ x ∈ s, (μ {x}).toReal ≤ (μ Set.univ).toReal := by
    rw [← ENNReal.toReal_sum fun x _ ↦ measure_ne_top μ {x}]
    refine ENNReal.toReal_mono (measure_ne_top μ Set.univ) ?_
    rw [← measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun x _ ↦ measurableSet_singleton x)]; exact measure_mono (Set.subset_univ _)
  have hsum := summable_of_sum_le (fun _ ↦ ENNReal.toReal_nonneg) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

private lemma periodicJump_summable_and_le {g : ℝ → ℂ}
    (hg_per : Function.Periodic g 1) (hg_bv : BoundedVariationOn g (Set.Icc 0 1)) :
    Summable (fun x : UnitAddCircle ↦ ‖periodicJump g x‖) ∧
      ∑' x : UnitAddCircle, ‖periodicJump g x‖ ≤ 4 * (eVariationOn g (Set.Icc 0 1)).toReal := by
  set μ₁ := periodicStieltjesPos (fun t ↦ (g t).re)
  set μ₂ := periodicStieltjesNeg (fun t ↦ (g t).re)
  set μ₃ := periodicStieltjesPos (fun t ↦ (g t).im)
  set μ₄ := periodicStieltjesNeg (fun t ↦ (g t).im)
  have hpt (x : UnitAddCircle) : ‖periodicJump g x‖ ≤
      ((μ₁ {x}).toReal + (μ₂ {x}).toReal) + ((μ₃ {x}).toReal + (μ₄ {x}).toReal) := by
    rw [← periodicStieltjes_atom_eq hg_per hg_bv x]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [abs_sub (μ₁ {x}).toReal (μ₂ {x}).toReal, abs_sub (μ₃ {x}).toReal (μ₄ {x}).toReal,
      abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ (μ₁ {x}).toReal),
      abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ (μ₂ {x}).toReal),
      abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ (μ₃ {x}).toReal),
      abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ (μ₄ {x}).toReal)]
  have h1 := summable_singleton_toReal μ₁; have h2 := summable_singleton_toReal μ₂
  have h3 := summable_singleton_toReal μ₃; have h4 := summable_singleton_toReal μ₄
  have hsum : Summable (fun x : UnitAddCircle ↦ ‖periodicJump g x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt ((h1.1.add h2.1).add (h3.1.add h4.1))
  refine ⟨hsum, (Summable.tsum_le_tsum hpt hsum ((h1.1.add h2.1).add (h3.1.add h4.1))).trans ?_⟩
  rw [(h1.1.add h2.1).tsum_add (h3.1.add h4.1), h1.1.tsum_add h2.1, h3.1.tsum_add h4.1]
  have hre : eVariationOn (fun s ↦ (g s).re) (Set.Icc 0 1) ≤ eVariationOn g (Set.Icc 0 1) := by
    simpa [Function.comp_def] using
      lip_re.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ g (Icc 0 1))
  have him : eVariationOn (fun s ↦ (g s).im) (Set.Icc 0 1) ≤ eVariationOn g (Set.Icc 0 1) := by
    simpa [Function.comp_def] using
      lip_im.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ g (Icc 0 1))
  have hr := periodicStieltjes_univ_add_le (fun s ↦ congrArg Complex.re (hg_per s))
    (ne_top_of_le_ne_top hg_bv hre)
  have hi := periodicStieltjes_univ_add_le (fun s ↦ congrArg Complex.im (hg_per s))
    (ne_top_of_le_ne_top hg_bv him)
  linarith [h1.2, h2.2, h3.2, h4.2, ENNReal.toReal_mono hg_bv hre, ENNReal.toReal_mono hg_bv him]

/-- Absolute summability of `AddCircle.periodicJump g` for `1`-periodic BV `g : ℝ → ℂ`. -/
theorem summable_norm_periodicJump {g : ℝ → ℂ}
    (hg_per : Function.Periodic g 1) (hg_bv : BoundedVariationOn g (Set.Icc 0 1)) :
    Summable (fun x : UnitAddCircle ↦ ‖periodicJump g x‖) :=
  (periodicJump_summable_and_le hg_per hg_bv).1

/-- Total jump bound: `∑' x, ‖periodicJump g x‖ ≤ 4 * (eVariationOn g (Set.Icc 0 1)).toReal`. -/
theorem tsum_norm_periodicJump_le {g : ℝ → ℂ}
    (hg_per : Function.Periodic g 1) (hg_bv : BoundedVariationOn g (Set.Icc 0 1)) :
    ∑' x : UnitAddCircle, ‖periodicJump g x‖ ≤ 4 * (eVariationOn g (Set.Icc 0 1)).toReal :=
  (periodicJump_summable_and_le hg_per hg_bv).2

/-- Square-summability of `AddCircle.periodicJump g` for `1`-periodic BV `g : ℝ → ℂ`. -/
theorem summable_norm_sq_periodicJump {g : ℝ → ℂ}
    (hg_per : Function.Periodic g 1) (hg_bv : BoundedVariationOn g (Set.Icc 0 1)) :
    Summable (fun x : UnitAddCircle ↦ ‖periodicJump g x‖ ^ 2) := by
  have hs := summable_norm_periodicJump hg_per hg_bv
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun x ↦ ?_)
    (hs.mul_left (∑' y : UnitAddCircle, ‖periodicJump g y‖))
  rw [sq]; exact mul_le_mul_of_nonneg_right (hs.le_tsum x fun _ _ ↦ norm_nonneg _) (norm_nonneg _)

private lemma int_fourier_stieltjes (F : StieltjesFunction ℝ) (n : ℤ) :
    Integrable (fun t : ℝ ↦ (fourier (-n) (t : UnitAddCircle) : ℂ) * (F t : ℂ))
      (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  refine Integrable.of_bound
    (((fourier (-n)).continuous.comp continuous_quotient_mk').aestronglyMeasurable.mul
      (Complex.continuous_ofReal.measurable.comp F.mono.measurable).aestronglyMeasurable)
    (max |F 0| |F 1|) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [neg_abs_le (F 0), le_max_left |F 0| |F 1|, F.mono ht.1],
    by linarith [le_abs_self (F 1), le_max_right |F 0| |F 1|, F.mono ht.2.le]⟩

private lemma stieltjes_ibp_fourier (F : StieltjesFunction ℝ) (n : ℤ) :
    ∫ x in Set.Ico (0 : ℝ) 1, (fourier (-n) (x : UnitAddCircle) : ℂ) ∂F.measure =
      ((Function.leftLim F 1 - Function.leftLim F 0 : ℝ) : ℂ) +
        (2 * Real.pi * Complex.I * (n : ℂ)) *
          ∫ t in Set.Ico (0 : ℝ) 1, (fourier (-n) (t : UnitAddCircle) : ℂ) * (F t : ℂ) := by
  set φ : ℝ → ℂ := fun t ↦ fourier (-n) (t : UnitAddCircle)
  set c : ℂ := -2 * Real.pi * Complex.I * (n : ℂ)
  have hφc : Continuous φ := (fourier (-n)).continuous.comp continuous_quotient_mk'
  have hφ1 : φ 1 = 1 := by
    have h10 : ((1 : ℝ) : UnitAddCircle) = 0 := (coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨1, by simp⟩
    change (fourier (-n) ((1 : ℝ) : UnitAddCircle) : ℂ) = 1; rw [h10, fourier_eval_zero]
  have hderiv (t : ℝ) : HasDerivAt φ (c * φ t) t := by
    have heq (s : ℝ) : φ s = Complex.exp (c * (s : ℂ)) := by
      dsimp only [φ, c]; rw [fourier_coe_apply]; congr 1; push_cast; ring
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)))
        (Complex.exp (c * (t : ℂ)) * (c * 1)) t :=
      ((hasDerivAt_id t).ofReal_comp.const_mul c).cexp
    exact (show HasDerivAt φ (Complex.exp (c * (t : ℂ)) * (c * 1)) t by
      simpa only [← heq] using h1).congr_deriv (by rw [heq t]; ring)
  set μF : Measure ℝ := F.measure.restrict (Set.Ico (0 : ℝ) 1)
  set ν : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  have : IsFiniteMeasure μF :=
    ⟨by rw [Measure.restrict_apply_univ, F.measure_Ico]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  let K : ℝ → ℝ → ℂ := fun x t ↦ if x ≤ t then c * φ t else 0
  have hftc (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) : φ x = 1 - ∫ t, K x t ∂ν := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      ((continuous_const.mul hφc).intervalIntegrable x 1)
    rw [hφ1, intervalIntegral.integral_of_le hx.2.le, ← integral_Ico_eq_integral_Ioc,
      show Set.Ico x 1 = Set.Ici x ∩ Set.Ico (0 : ℝ) 1 by
        ext t; simp only [mem_Ico, mem_inter_iff, mem_Ici]
        exact ⟨fun h ↦ ⟨h.1, hx.1.trans h.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩,
      ← Measure.restrict_restrict measurableSet_Ici, ← integral_indicator measurableSet_Ici] at h1
    rw [show ∫ t, K x t ∂ν = ∫ t, (Set.Ici x).indicator (fun s ↦ c * φ s) t ∂ν from
      integral_congr_ae (Eventually.of_forall fun t ↦ by simp [K, Set.indicator]), h1]; ring
  have hprod : Integrable (Function.uncurry K) (μF.prod ν) := by
    refine Integrable.of_bound
      (Measurable.ite (isClosed_le continuous_fst continuous_snd).measurableSet
        (continuous_const.mul (hφc.comp continuous_snd)).measurable
        measurable_const).aestronglyMeasurable ‖c‖ (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, K]; split_ifs
    · rw [norm_mul, show ‖φ p.2‖ = 1 by dsimp only [φ]; rw [fourier_apply, Circle.norm_coe],
        mul_one]
    · simp
  have hinner (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      ∫ x, K x t ∂μF = ((F t - Function.leftLim F 0 : ℝ) : ℂ) * (c * φ t) := by
    rw [show (fun x : ℝ ↦ K x t) = (Set.Iic t).indicator (fun _ ↦ c * φ t) by
        ext x; simp [K, Set.indicator],
      integral_indicator measurableSet_Iic, integral_const, Measure.real,
      Measure.restrict_restrict measurableSet_Iic, Measure.restrict_apply_univ,
      show Set.Iic t ∩ Set.Ico (0 : ℝ) 1 = Set.Icc 0 t by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Ico, mem_Icc]
        exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans_lt ht.2⟩⟩,
      F.measure_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr (F.mono.leftLim_le ht.1)),
      Complex.real_smul]
  have hzero : ∫ t, c * φ t ∂ν = 0 := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
        ((continuous_const.mul hφc).intervalIntegrable 0 1), hφ1,
      show φ 0 = 1 by simp [φ], sub_self]
  have hKint : Integrable (fun x ↦ ∫ t, K x t ∂ν) μF := hprod.integral_prod_left
  change ∫ x, φ x ∂μF = _
  rw [show ∫ x, φ x ∂μF = ∫ x, (1 - ∫ t, K x t ∂ν) ∂μF from
      setIntegral_congr_fun measurableSet_Ico hftc,
    integral_sub (integrable_const _) hKint,
    integral_const, Complex.real_smul, mul_one, Measure.real, Measure.restrict_apply_univ,
    F.measure_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr (F.mono.leftLim zero_le_one)),
    MeasureTheory.integral_integral_swap hprod,
    show ∫ t, (∫ x, K x t ∂μF) ∂ν =
        ∫ t, ((F t - Function.leftLim F 0 : ℝ) : ℂ) * (c * φ t) ∂ν from
      setIntegral_congr_fun measurableSet_Ico hinner,
    show (fun t : ℝ ↦ ((F t - Function.leftLim F 0 : ℝ) : ℂ) * (c * φ t)) =
        fun t ↦ (F t : ℂ) * (c * φ t) - ((Function.leftLim F 0 : ℝ) : ℂ) * (c * φ t) by
          ext t; push_cast; ring,
    integral_sub (((int_fourier_stieltjes F n).const_mul c).congr
        (Eventually.of_forall fun _ ↦ by ring))
      ((by fun_prop : Continuous fun t : ℝ ↦ ((Function.leftLim F 0 : ℝ) : ℂ) *
        (c * φ t)).integrableOn_Icc.mono_set Ico_subset_Icc_self),
    integral_const_mul, hzero, mul_zero, sub_zero, sub_eq_add_neg, ← integral_neg,
    ← integral_const_mul]
  congr 1; exact integral_congr_ae (Eventually.of_forall fun t ↦ by simp only [c]; ring)

private lemma real_stieltjes_fourierCoeff_eq {h : ℝ → ℝ}
    (hh_per : Function.Periodic h 1) (hh_bv : BoundedVariationOn h (Set.Icc 0 1)) (n : ℤ) :
    fourierStieltjesCoeff (periodicStieltjesPos h) n -
        fourierStieltjesCoeff (periodicStieltjesNeg h) n =
      2 * Real.pi * Complex.I * (n : ℂ) *
        ∫ t in Set.Ico (0 : ℝ) 1, (fourier (-n) (t : UnitAddCircle) : ℂ) * (h t : ℂ) ∧
      Integrable (fun t : ℝ ↦ (fourier (-n) (t : UnitAddCircle) : ℂ) * (h t : ℂ))
        (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  classical
  have hbv2 := boundedVariationOn_Icc_of_periodic hh_per hh_bv (-1) 2
  have hp := mono_jp1 hbv2; have hq := mono_jp2 hbv2
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      (hp.stieltjesFunction t : ℂ) - (hq.stieltjesFunction t : ℂ) = (h t : ℂ) := by
    filter_upwards [ae_restrict_of_ae (ae_iff.mpr (hp.countable_not_continuousAt.measure_zero _)),
      ae_restrict_of_ae (ae_iff.mpr (hq.countable_not_continuousAt.measure_zero _)),
      ae_restrict_mem measurableSet_Ico] with t htp htq ht
    rw [hp.stieltjesFunction_eq, hq.stieltjesFunction_eq, htp.continuousWithinAt.rightLim_eq,
      htq.continuousWithinAt.rightLim_eq, ← Complex.ofReal_sub]
    congr 1; simp only [jordanPart, clamp_eq ⟨by linarith [ht.1], by linarith [ht.2]⟩]; ring
  refine ⟨?_, ((int_fourier_stieltjes hp.stieltjesFunction n).sub
      (int_fourier_stieltjes hq.stieltjesFunction n)).congr
      (hae.mono fun t ht ↦ by dsimp only [Pi.sub_apply]; rw [← mul_sub, ht])⟩
  simp only [fourierStieltjesCoeff, periodicStieltjesPos, periodicStieltjesNeg,
    periodicStieltjesOf, hp, hq, ↓reduceDIte]
  rw [integral_map measurable_coe_unit.aemeasurable (fourier (-n)).continuous.aestronglyMeasurable,
    integral_map measurable_coe_unit.aemeasurable (fourier (-n)).continuous.aestronglyMeasurable,
    stieltjes_ibp_fourier hp.stieltjesFunction n, stieltjes_ibp_fourier hq.stieltjesFunction n]
  have hB : ((Function.leftLim hp.stieltjesFunction 1 -
        Function.leftLim hp.stieltjesFunction 0 : ℝ) : ℂ) -
      ((Function.leftLim hq.stieltjesFunction 1 -
        Function.leftLim hq.stieltjesFunction 0 : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_sub, Complex.ofReal_eq_zero, leftLim_stieltjes, leftLim_stieltjes,
      leftLim_stieltjes, leftLim_stieltjes]
    have h1 := (tendsto_real_leftLim_sub hbv2 (by norm_num : (1 : ℝ) ∈ Set.Ioo (-1) 2)).limUnder_eq
    have h0 := (tendsto_real_leftLim_sub hbv2 (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 2)).limUnder_eq
    have hper : limUnder (𝓝[<] (1 : ℝ)) h = limUnder (𝓝[<] (0 : ℝ)) h := by
      rw [show (1 : ℝ) = 0 + 1 by norm_num, ← Filter.map_add_right_nhdsLT, limUnder, limUnder,
        Filter.map_map]; congr 2; ext y; exact hh_per y
    linarith
  have hI : (∫ t in Set.Ico (0 : ℝ) 1,
        (fourier (-n) (t : UnitAddCircle) : ℂ) * (hp.stieltjesFunction t : ℂ)) -
      (∫ t in Set.Ico (0 : ℝ) 1,
        (fourier (-n) (t : UnitAddCircle) : ℂ) * (hq.stieltjesFunction t : ℂ)) =
      ∫ t in Set.Ico (0 : ℝ) 1, (fourier (-n) (t : UnitAddCircle) : ℂ) * (h t : ℂ) := by
    rw [← integral_sub (int_fourier_stieltjes hp.stieltjesFunction n)
      (int_fourier_stieltjes hq.stieltjesFunction n)]
    exact integral_congr_ae (hae.mono fun t ht ↦ by dsimp only; rw [← mul_sub, ht])
  linear_combination hB + (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * hI

/-- **Periodic Stieltjes integration by parts** for Fourier coefficients of a `1`-periodic BV
function `g : ℝ → ℂ`. -/
theorem stieltjes_fourierCoeff_eq {g : ℝ → ℂ}
    (hg_per : Function.Periodic g 1) (hg_bv : BoundedVariationOn g (Set.Icc 0 1)) (n : ℤ) :
    fourierStieltjesCoeff (periodicStieltjesPos (fun t ↦ (g t).re)) n -
        fourierStieltjesCoeff (periodicStieltjesNeg (fun t ↦ (g t).re)) n +
      Complex.I *
        (fourierStieltjesCoeff (periodicStieltjesPos (fun t ↦ (g t).im)) n -
          fourierStieltjesCoeff (periodicStieltjesNeg (fun t ↦ (g t).im)) n) =
      2 * Real.pi * Complex.I * (n : ℂ) * fourierCoeff (Function.Periodic.lift hg_per) n := by
  have h1_fact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hre_bv : BoundedVariationOn (fun s ↦ (g s).re) (Set.Icc 0 1) :=
    lip_re.comp_boundedVariationOn hg_bv
  have him_bv : BoundedVariationOn (fun s ↦ (g s).im) (Set.Icc 0 1) :=
    lip_im.comp_boundedVariationOn hg_bv
  obtain ⟨hre_eq, hre_int⟩ :=
    real_stieltjes_fourierCoeff_eq (fun s ↦ congrArg Complex.re (hg_per s)) hre_bv n
  obtain ⟨him_eq, him_int⟩ :=
    real_stieltjes_fourierCoeff_eq (fun s ↦ congrArg Complex.im (hg_per s)) him_bv n
  rw [hre_eq, him_eq, show fourierCoeff (Function.Periodic.lift hg_per) n =
      ∫ t in Set.Ico (0 : ℝ) 1, (fourier (-n) (t : UnitAddCircle) : ℂ) * g t by
    rw [fourierCoeff_eq_intervalIntegral _ n 0, zero_add, div_one, one_smul,
      intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ico fun t _ ↦ by simp [Function.Periodic.lift_coe]]
  rw [← show (∫ t in Set.Ico (0 : ℝ) 1, (fourier (-n) (t : UnitAddCircle) : ℂ) * ((g t).re : ℂ)) +
      Complex.I * ∫ t in Set.Ico (0 : ℝ) 1,
        (fourier (-n) (t : UnitAddCircle) : ℂ) * ((g t).im : ℂ) =
      ∫ t in Set.Ico (0 : ℝ) 1, (fourier (-n) (t : UnitAddCircle) : ℂ) * g t by
    rw [← integral_const_mul, ← integral_add hre_int (him_int.const_mul Complex.I)]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only
      linear_combination (fourier (-n) (t : UnitAddCircle) : ℂ) * Complex.re_add_im (g t))]; ring

/-- **Bounded-variation Fourier decay** for `n ≠ 0`:
`‖f̂(n)‖ ≤ (eVariationOn g [0, 1]).toReal / (2π |n|)`. -/
theorem norm_fourierCoeff_le_of_boundedVariation {g : ℝ → ℂ}
    (hg_per : Function.Periodic g 1) (hg_bv : BoundedVariationOn g (Set.Icc 0 1))
    {n : ℤ} (hn : n ≠ 0) :
    ‖fourierCoeff (Function.Periodic.lift hg_per) n‖ ≤
      (eVariationOn g (Set.Icc 0 1)).toReal / (2 * Real.pi * |(n : ℝ)|) := by
  have h1_fact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hl : (fun t : ℝ ↦ Function.Periodic.lift hg_per (t : UnitAddCircle)) = g :=
    funext fun t ↦ Function.Periodic.lift_coe hg_per t
  simpa [hl] using AddCircle.norm_fourierCoeff_le_of_boundedVariationOn (T := (1 : ℝ)) 0
    (f := Function.Periodic.lift hg_per) (by simpa [hl] using hg_bv) hn

/-- **Uniform bounded-variation Fourier decay** for all `n : ℤ`:
`‖f̂(n)‖ ≤ (‖g 0‖ + (eVariationOn g [0, 1]).toReal) / (1 + |n|)`. -/
theorem norm_fourierCoeff_le_inv_one_add_of_boundedVariation {g : ℝ → ℂ}
    (hg_per : Function.Periodic g 1) (hg_bv : BoundedVariationOn g (Set.Icc 0 1)) (n : ℤ) :
    ‖fourierCoeff (Function.Periodic.lift hg_per) n‖ ≤
      (‖g 0‖ + (eVariationOn g (Set.Icc 0 1)).toReal) / (1 + |(n : ℝ)|) := by
  have h1_fact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  by_cases hn : n = 0
  · subst hn; simp only [Int.cast_zero, abs_zero, add_zero, div_one]
    rw [fourierCoeff_eq_intervalIntegral _ 0 0, zero_add, div_one, one_smul,
      intervalIntegral.integral_of_le zero_le_one]
    refine ((norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioc
      fun t _ ↦ by simp [Function.Periodic.lift_coe])).trans <|
      (setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (hg_bv.intervalIntegrable (a := (0 : ℝ)) (b := 1) (μ := volume)
          (by rw [uIcc_of_le zero_le_one])).norm)
        (integrableOn_const (C := ‖g 0‖ + (eVariationOn g (Set.Icc 0 1)).toReal) (hs := by simp))
        measurableSet_Ioc fun t ht ↦ by
          have hd := hg_bv.dist_le ⟨ht.1.le, ht.2⟩ (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
          rw [dist_eq_norm] at hd; linarith [norm_sub_norm_le (g t) (g 0)]).trans_eq (by simp)
  · have hge1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hpos1 : (0 : ℝ) < 1 + |(n : ℝ)| := by positivity
    exact (norm_fourierCoeff_le_of_boundedVariation hg_per hg_bv hn).trans <|
      (div_le_div_of_nonneg_left ENNReal.toReal_nonneg hpos1
        (by nlinarith [Real.pi_gt_three])).trans
        <| div_le_div_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) hpos1.le

/-- **Stieltjes representation of finite trigonometric blocks** for `S ⊆ ℤ \ {0}`. -/
theorem stieltjes_trigBlock_eq {g : ℝ → ℂ}
    (hg_per : Function.Periodic g 1) (hg_bv : BoundedVariationOn g (Set.Icc 0 1))
    (S : Finset ℤ) (hS : (0 : ℤ) ∉ S) (w : ℤ → ℂ) :
    ∑ n ∈ S, w n * fourierCoeff (Function.Periodic.lift hg_per) n =
      (∫ θ : UnitAddCircle,
          (∑ n ∈ S, w n / (2 * Real.pi * Complex.I * (n : ℂ)) * fourier (-n) θ)
          ∂periodicStieltjesPos (fun t ↦ (g t).re) -
        ∫ θ : UnitAddCircle,
          (∑ n ∈ S, w n / (2 * Real.pi * Complex.I * (n : ℂ)) * fourier (-n) θ)
          ∂periodicStieltjesNeg (fun t ↦ (g t).re)) +
      Complex.I *
        (∫ θ : UnitAddCircle,
          (∑ n ∈ S, w n / (2 * Real.pi * Complex.I * (n : ℂ)) * fourier (-n) θ)
          ∂periodicStieltjesPos (fun t ↦ (g t).im) -
        ∫ θ : UnitAddCircle,
          (∑ n ∈ S, w n / (2 * Real.pi * Complex.I * (n : ℂ)) * fourier (-n) θ)
          ∂periodicStieltjesNeg (fun t ↦ (g t).im)) := by
  have hs (μ : Measure UnitAddCircle) [IsFiniteMeasure μ] :
      ∫ θ : UnitAddCircle,
        (∑ n ∈ S, w n / (2 * Real.pi * Complex.I * (n : ℂ)) * fourier (-n) θ) ∂μ =
      ∑ n ∈ S, w n / (2 * Real.pi * Complex.I * (n : ℂ)) * fourierStieltjesCoeff μ n := by
    rw [integral_finsetSum S fun n _ ↦ cont_int (by fun_prop) μ]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [integral_const_mul, fourierStieltjesCoeff]
  rw [hs, hs, hs, hs, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn0 : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr fun h ↦ hS (h ▸ hn)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show w n * fourierCoeff (Function.Periodic.lift hg_per) n =
      w n / (2 * Real.pi * Complex.I * (n : ℂ)) *
        (2 * Real.pi * Complex.I * (n : ℂ) * fourierCoeff (Function.Periodic.lift hg_per) n) by
      field_simp [hn0, hpi, Complex.I_ne_zero], ← stieltjes_fourierCoeff_eq hg_per hg_bv n]; ring

/-! ### 3. Wiener's Quantitative Jump Theorems -/

private lemma norm_inv_fejer_le (N : ℕ) (t : UnitAddCircle) :
    ‖((N : ℝ)⁻¹ : ℂ) * circleFejerKernel N t‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hK : ‖circleFejerKernel N t‖ ≤ (N : ℝ) := by
    rw [circleFejerKernel_def]
    have hsum : ∑ k ∈ Finset.Ioo (-(N : ℤ)) N,
        ‖((1 - |(k : ℝ)| / N : ℝ) : ℂ) * fourier k t‖ =
        ∑ k ∈ Finset.Ioo (-(N : ℤ)) N, (1 - |(k : ℝ)| / N) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ioo] at hk
      have hnn : 0 ≤ 1 - |(k : ℝ)| / N := sub_nonneg.mpr ((div_le_one hN_pos).mpr
        (abs_le.mpr ⟨by exact_mod_cast hk.1.le, by exact_mod_cast hk.2.le⟩))
      rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hnn]
    refine ((norm_sum_le _ _).trans_eq hsum).trans_eq ?_
    rw [show ∑ k ∈ Finset.Ioo (-(N : ℤ)) N, (1 - |(k : ℝ)| / N) =
        (circleFejerKernel N (0 : UnitAddCircle)).re by
      rw [circleFejerKernel_def, Complex.re_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp]
    simp
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN_pos]
  exact (mul_le_mul_of_nonneg_left hK (inv_nonneg.mpr hN_pos.le)).trans_eq
    (inv_mul_cancel₀ hN_pos.ne')

private lemma tendsto_inv_fejer (t : UnitAddCircle) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℂ) * circleFejerKernel N t) atTop
      (𝓝 (if t = 0 then (1 : ℂ) else 0)) := by
  have h1_fact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  by_cases ht : t = 0
  · subst ht; simp only [↓reduceIte]
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only; rw [circleFejerKernel_zero_right]; push_cast; field_simp [hN_ne]
  · simp only [ht, ↓reduceIte]
    set s : ℝ := (AddCircle.equivIco 1 0 t : ℝ)
    have hs : s ∈ Set.Ico (0 : ℝ) 1 := by simpa using (AddCircle.equivIco (1 : ℝ) 0 t).2
    have hst : (s : UnitAddCircle) = t := AddCircle.coe_equivIco
    have hsin : 0 < Real.sin (Real.pi * s) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos (lt_of_le_of_ne hs.1 fun h ↦ ht (by rw [← hst, ← h]; rfl)))
      (by nlinarith [Real.pi_pos, hs.2])
    refine squeeze_zero_norm' ?_ (by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
        (Real.sin (Real.pi * s) ^ 2)⁻¹)
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [← hst, circleFejerKernel_coe_of_sin_ne_zero (by omega) (by simpa using hsin.ne'),
      div_one, div_one, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), div_pow, div_eq_mul_inv]
    have h1 : Real.sin ((N : ℝ) * Real.pi * s) ^ 2 ≤ 1 := by
      nlinarith [Real.sin_le_one ((N : ℝ) * Real.pi * s),
        Real.neg_one_le_sin ((N : ℝ) * Real.pi * s)]
    have h2 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
    calc (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * (Real.sin ((N : ℝ) * Real.pi * s) ^ 2 *
            (Real.sin (Real.pi * s) ^ 2)⁻¹))
        ≤ (N : ℝ)⁻¹ * (1 * (1 * (Real.sin (Real.pi * s) ^ 2)⁻¹)) := by gcongr
      _ = (N : ℝ)⁻¹ * (Real.sin (Real.pi * s) ^ 2)⁻¹ := by ring

private lemma integral_singleton_eq_tsum (μ ν : Measure UnitAddCircle)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∫ x : UnitAddCircle, ((ν {x}).toReal : ℂ) ∂μ =
      ((∑' x : UnitAddCircle, (μ {x}).toReal * (ν {x}).toReal : ℝ) : ℂ) := by
  set S : Set UnitAddCircle := Function.support (fun x : UnitAddCircle ↦ (ν {x}).toReal)
  have hS_cnt : S.Countable := (summable_singleton_toReal ν).1.countable_support
  have : Countable S := hS_cnt.to_subtype
  have hint : Integrable (fun x : UnitAddCircle ↦ ((ν {x}).toReal : ℂ)) μ :=
    Integrable.of_bound (measurable_zero.measurable_of_countable_ne <| hS_cnt.mono fun x hx ↦ by
        simp only [S, Function.mem_support]; exact fun h ↦ hx (by simp [h])).aestronglyMeasurable
      (ν Set.univ).toReal <| Eventually.of_forall fun x ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono (measure_ne_top ν Set.univ) (measure_mono (Set.subset_univ _))
  have hU : ⋃ x : S, ({(x : UnitAddCircle)} : Set UnitAddCircle) = S := by ext y; simp
  rw [(setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) fun x hx ↦ by
        simp [show (ν {x}).toReal = 0 by simpa [S, Function.mem_support] using hx]).symm,
    ← hU, integral_iUnion (s := fun x : S ↦ ({(x : UnitAddCircle)} : Set UnitAddCircle))
      (fun x ↦ measurableSet_singleton (x : UnitAddCircle))
      (fun x y hxy ↦ Set.disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hxy))
      (hU ▸ hint.integrableOn)]
  simp_rw [integral_singleton, Measure.real, Complex.real_smul, ← Complex.ofReal_mul]
  rw [← Complex.ofReal_tsum]; congr 1
  exact tsum_subtype_eq_of_support_subset (s := S)
    (f := fun y : UnitAddCircle ↦ (μ {y}).toReal * (ν {y}).toReal) fun y hy ↦
      Function.mem_support.mpr (mul_ne_zero_iff.mp (Function.mem_support.mp hy)).2

private lemma wiener_fejer_bilinear (μ ν : Measure UnitAddCircle)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.Ioo (-(N : ℤ)) N,
        ((1 - |(k : ℝ)| / N : ℝ) : ℂ) *
          (fourierStieltjesCoeff μ k * conj (fourierStieltjesCoeff ν k)))
      atTop (𝓝 ((∑' x : UnitAddCircle, (μ {x}).toReal * (ν {x}).toReal : ℝ) : ℂ)) := by
  let w : ℕ → ℤ → ℂ := fun N k ↦ ((1 - |(k : ℝ)| / N : ℝ) : ℂ)
  have hinner (N : ℕ) (x : UnitAddCircle) :
      ∫ y : UnitAddCircle, ((N : ℝ)⁻¹ : ℂ) * circleFejerKernel N (x - y) ∂ν =
        ((N : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.Ioo (-(N : ℤ)) N,
          w N k * (fourier (-k) x * conj (fourierStieltjesCoeff ν k)) := by
    rw [integral_const_mul]; congr 1
    simp_rw [show ∀ y : UnitAddCircle, circleFejerKernel N (x - y) =
        ∑ k ∈ Finset.Ioo (-(N : ℤ)) N, w N k * (fourier (-k) x * conj (fourier (-k) y)) from
      fun y ↦ by
        rw [← circleFejerKernel_neg, circleFejerKernel_def]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
        rw [← fourier_neg, neg_neg, fourier_apply, fourier_apply, fourier_apply, ← Circle.coe_mul,
          ← toCircle_add]; congr 2; rw [smul_neg, smul_sub, neg_smul, sub_eq_add_neg]; abel]
    rw [integral_finsetSum (Finset.Ioo (-(N : ℤ)) N) fun k _ ↦ cont_int (by fun_prop) ν]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_const_mul, integral_const_mul, integral_conj, fourierStieltjesCoeff]
  have hexp (N : ℕ) : ((N : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.Ioo (-(N : ℤ)) N,
        w N k * (fourierStieltjesCoeff μ k * conj (fourierStieltjesCoeff ν k)) =
      ∫ x : UnitAddCircle,
        (∫ y : UnitAddCircle, ((N : ℝ)⁻¹ : ℂ) * circleFejerKernel N (x - y) ∂ν) ∂μ := by
    simp_rw [hinner N]
    rw [integral_const_mul,
      integral_finsetSum (Finset.Ioo (-(N : ℤ)) N) fun k _ ↦ cont_int (by fun_prop) μ]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_const_mul, integral_mul_const, fourierStieltjesCoeff]
  change Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.Ioo (-(N : ℤ)) N,
    w N k * (fourierStieltjesCoeff μ k * conj (fourierStieltjesCoeff ν k))) atTop _
  simp_rw [hexp]; rw [← integral_singleton_eq_tsum μ ν]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (ν Set.univ).toReal)
    (fun N ↦ (show Continuous _ by simp_rw [hinner N]; fun_prop).aestronglyMeasurable)
    (integrable_const _) (fun N ↦ Eventually.of_forall fun x ↦
      (norm_integral_le_integral_norm _).trans <|
        (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const 1)
          (Eventually.of_forall fun y ↦ norm_inv_fejer_le N (x - y))).trans_eq
          (by simp [Measure.real]))
    (Eventually.of_forall fun x ↦ ?_)
  rw [show ((ν {x}).toReal : ℂ) = ∫ y : UnitAddCircle, (if x - y = 0 then (1 : ℂ) else 0) ∂ν by
    rw [show (fun y : UnitAddCircle ↦ if x - y = 0 then (1 : ℂ) else 0) =
        ({x} : Set UnitAddCircle).indicator (fun _ ↦ (1 : ℂ)) by
          ext y; simp [Set.indicator, sub_eq_zero, eq_comm],
      integral_indicator (measurableSet_singleton x), integral_const, Measure.real,
      Measure.restrict_apply_univ, Complex.real_smul, mul_one]]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun N ↦ (by fun_prop : Continuous fun y : UnitAddCircle ↦
      ((N : ℝ)⁻¹ : ℂ) * circleFejerKernel N (x - y)).aestronglyMeasurable)
    (integrable_const 1) (fun N ↦ Eventually.of_forall fun y ↦ norm_inv_fejer_le N (x - y))
    (Eventually.of_forall fun y ↦ tendsto_inv_fejer (x - y))

/-- **Fejér-averaged Wiener theorem** for a complex finite Borel measure represented by four
finite Borel measures `μ₁, μ₂, μ₃, μ₄` on `UnitAddCircle`. -/
theorem wiener_fejer_tendsto (μ₁ μ₂ μ₃ μ₄ : Measure UnitAddCircle)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure μ₃] [IsFiniteMeasure μ₄] :
    Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.Ioo (-(N : ℤ)) N,
        (1 - |(k : ℝ)| / N) *
          ‖fourierStieltjesCoeff μ₁ k - fourierStieltjesCoeff μ₂ k +
            Complex.I * (fourierStieltjesCoeff μ₃ k - fourierStieltjesCoeff μ₄ k)‖ ^ 2)
      atTop
      (𝓝 (∑' x : UnitAddCircle,
        ‖(((μ₁ {x}).toReal - (μ₂ {x}).toReal : ℝ) : ℂ) +
          Complex.I * (((μ₃ {x}).toReal - (μ₄ {x}).toReal : ℝ) : ℂ)‖ ^ 2)) := by
  let μs : Fin 4 → Measure UnitAddCircle | 0 => μ₁ | 1 => μ₂ | 2 => μ₃ | 3 => μ₄
  let αs : Fin 4 → ℂ | 0 => 1 | 1 => -1 | 2 => Complex.I | 3 => -Complex.I
  set fc : Fin 4 → ℤ → ℂ := fun r k ↦ fourierStieltjesCoeff (μs r) k
  set c : ℤ → ℂ := fun k ↦ fc 0 k - fc 1 k + Complex.I * (fc 2 k - fc 3 k)
  set a : UnitAddCircle → ℂ := fun x ↦ (((μ₁ {x}).toReal - (μ₂ {x}).toReal : ℝ) : ℂ) +
    Complex.I * (((μ₃ {x}).toReal - (μ₄ {x}).toReal : ℝ) : ℂ)
  have hfin (i : Fin 4) : IsFiniteMeasure (μs i) := by
    match i with | 0 | 1 | 2 | 3 => infer_instance
  have hsq (v : Fin 4 → ℂ) :
      ∑ p : Fin 4 × Fin 4, (αs p.1 * conj (αs p.2)) * (v p.1 * conj (v p.2)) =
        ((‖∑ r : Fin 4, αs r * v r‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul, Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum, map_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  set Fp : Fin 4 × Fin 4 → ℕ → ℂ := fun p N ↦ (αs p.1 * conj (αs p.2)) *
    (((N : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.Ioo (-(N : ℤ)) N, ((1 - |(k : ℝ)| / N : ℝ) : ℂ) *
      (fc p.1 k * conj (fc p.2 k)))
  set Lp : Fin 4 × Fin 4 → ℂ := fun p ↦ (αs p.1 * conj (αs p.2)) *
    ((∑' x : UnitAddCircle, (μs p.1 {x}).toReal * (μs p.2 {x}).toReal : ℝ) : ℂ)
  have hre := Complex.continuous_re.continuousAt.tendsto.comp <|
    tendsto_finsetSum (Finset.univ : Finset (Fin 4 × Fin 4)) fun p _ ↦ by
      have := hfin p.1; have := hfin p.2
      exact (wiener_fejer_bilinear (μs p.1) (μs p.2)).const_mul (αs p.1 * conj (αs p.2))
  have hN_eq (N : ℕ) : (∑ p : Fin 4 × Fin 4, Fp p N).re =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.Ioo (-(N : ℤ)) N, (1 - |(k : ℝ)| / N) * ‖c k‖ ^ 2 := by
    suffices h : ∑ p : Fin 4 × Fin 4, Fp p N =
        (((N : ℝ)⁻¹ * ∑ k ∈ Finset.Ioo (-(N : ℤ)) N, (1 - |(k : ℝ)| / N) * ‖c k‖ ^ 2 : ℝ) : ℂ) by
      rw [h, Complex.ofReal_re]
    have hsw : ∑ p : Fin 4 × Fin 4, Fp p N = ∑ k ∈ Finset.Ioo (-(N : ℤ)) N,
        (((N : ℝ)⁻¹ : ℂ) * ((1 - |(k : ℝ)| / N : ℝ) : ℂ)) *
          ∑ p : Fin 4 × Fin 4, (αs p.1 * conj (αs p.2)) * (fc p.1 k * conj (fc p.2 k)) := by
      simp only [Fp]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsw, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hsq (fun r ↦ fc r k), show ∑ r : Fin 4, αs r * fc r k = c k by
      simp only [c, Fin.sum_univ_four, αs]; ring]; push_cast; ring
  have hlim_eq : (∑ p : Fin 4 × Fin 4, Lp p).re = ∑' x : UnitAddCircle, ‖a x‖ ^ 2 := by
    suffices h : ∑ p : Fin 4 × Fin 4, Lp p = ((∑' x : UnitAddCircle, ‖a x‖ ^ 2 : ℝ) : ℂ) by
      rw [h, Complex.ofReal_re]
    have hterm (p : Fin 4 × Fin 4) : Summable (fun x : UnitAddCircle ↦
        (αs p.1 * conj (αs p.2)) * (((μs p.1 {x}).toReal * (μs p.2 {x}).toReal : ℝ) : ℂ)) := by
      have := hfin p.1; have := hfin p.2
      exact (Complex.ofRealCLM.summable <| Summable.of_nonneg_of_le
        (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (fun x ↦ mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top (μs p.2) Set.univ)
          (measure_mono (Set.subset_univ _))) ENNReal.toReal_nonneg)
        ((summable_singleton_toReal (μs p.1)).1.mul_right (μs p.2 Set.univ).toReal)).mul_left _
    simp only [Lp]; simp_rw [Complex.ofReal_tsum, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun p _ ↦ hterm p]
    refine tsum_congr fun x ↦ ?_
    have h1 := hsq (fun r ↦ ((μs r {x}).toReal : ℂ))
    simp_rw [Complex.conj_ofReal, ← Complex.ofReal_mul] at h1
    rw [h1, show ∑ r : Fin 4, αs r * ((μs r {x}).toReal : ℂ) = a x by
      simp only [a, Fin.sum_univ_four, μs, αs]; push_cast; ring]
  rw [← hlim_eq]; exact hre.congr hN_eq

private lemma cesaro_of_fejer_nonneg {a : ℤ → ℝ} (ha : ∀ k, 0 ≤ a k) {L : ℝ}
    (hF : Tendsto (fun N : ℕ ↦
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.Ioo (-(N : ℤ)) N, (1 - |(k : ℝ)| / N) * a k) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ (1 / (2 * (N : ℝ))) * ∑ k ∈ Finset.Icc (-(N : ℤ)) N, a k)
      atTop (𝓝 L) := by
  set S : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.Icc (-(m : ℤ)) m, a k
  set F : ℕ → ℝ := fun N ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.Ioo (-(N : ℤ)) N, (1 - |(k : ℝ)| / N) * a k
  have hL : 0 ≤ L := ge_of_tendsto' hF fun N ↦ by
    rcases Nat.eq_zero_or_pos N with rfl | hN; · simp [F]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk ↦ by
      rw [Finset.mem_Ioo] at hk
      exact mul_nonneg (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hN)).mpr
        (abs_le.mpr ⟨by exact_mod_cast hk.1.le, by exact_mod_cast hk.2.le⟩))) (ha k))
  have hS_mono : Monotone S := fun m n hmn ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc (by omega) (by omega)) fun k _ _ ↦ ha k
  have hsum_S (N : ℕ) : ∑ m ∈ Finset.range N, S m = (N : ℝ) ^ 2 * F N := by
    rw [show (N : ℝ) ^ 2 * F N = ∑ k ∈ Finset.Ioo (-(N : ℤ)) N, ((N : ℝ) - |(k : ℝ)|) * a k by
      rcases Nat.eq_zero_or_pos N with rfl | hN; · simp [F]
      have h0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      simp only [F]; rw [Finset.mul_sum]; field_simp [h0]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by field_simp [h0]]
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, show Finset.Ioo (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ) =
          Finset.Icc (-(n : ℤ)) n by ext k; simp only [Finset.mem_Ioo, Finset.mem_Icc]; omega,
        show ∑ k ∈ Finset.Icc (-(n : ℤ)) n, (((n + 1 : ℕ) : ℝ) - |(k : ℝ)|) * a k =
          ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ((n : ℝ) - |(k : ℝ)|) * a k + S n by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring]
      congr 1; refine Finset.sum_subset (fun k hk ↦ by
        simp only [Finset.mem_Ioo, Finset.mem_Icc] at hk ⊢; omega) fun k hk hnot ↦ ?_
      simp only [Finset.mem_Icc, Finset.mem_Ioo, not_and_or, not_lt] at hk hnot
      have habs : |(k : ℝ)| = n := by
        rcases hnot with h1 | h2
        · rw [show k = -(n : ℤ) by omega, Int.cast_neg, abs_neg, Int.cast_natCast,
            abs_of_nonneg (Nat.cast_nonneg n)]
        · rw [show k = (n : ℤ) by omega, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
      rw [habs, sub_self, zero_mul]
  have hdiff {N M : ℕ} (hNM : N ≤ M) :
      ((M - N : ℕ) : ℝ) * S N ≤ (M : ℝ) ^ 2 * F M - (N : ℝ) ^ 2 * F N ∧
        (M : ℝ) ^ 2 * F M - (N : ℝ) ^ 2 * F N ≤ ((M - N : ℕ) : ℝ) * S M := by
    rw [show (M : ℝ) ^ 2 * F M - (N : ℝ) ^ 2 * F N = ∑ m ∈ Finset.Ico N M, S m by
      rw [← hsum_S M, ← hsum_S N, ← Finset.sum_range_add_sum_Ico _ hNM]; ring]
    exact ⟨(by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] :
        ((M - N : ℕ) : ℝ) * S N = ∑ _ ∈ Finset.Ico N M, S N).trans_le
        (Finset.sum_le_sum fun m hm ↦ hS_mono (Finset.mem_Ico.mp hm).1),
      (Finset.sum_le_sum fun m hm ↦ hS_mono (Finset.mem_Ico.mp hm).2.le).trans_eq
        (by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul])⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (L / ε)
  set m : ℕ := max k 2; have hm2 : 2 ≤ m := le_max_right _ _; have hm_pos : 0 < m := by omega
  have hmε : L < (m : ℝ) * ε :=
    (div_lt_iff₀ hε).mp (hk.trans_le (by exact_mod_cast le_max_left k 2 : (k : ℝ) ≤ m))
  set η : ℝ := ε / (10 * (m : ℝ)); have hη : 0 < η := by positivity
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hF) η hη
  refine ⟨max (2 * N₁) (2 * m), fun N hN ↦ ?_⟩
  set d : ℕ := N / m
  have hN2N1 := le_trans (le_max_left _ _) hN; have hN2m := le_trans (le_max_right _ _) hN
  have hd_pos : 0 < d := Nat.div_pos (by omega) hm_pos
  have hmd_le : m * d ≤ N := Nat.mul_div_le N m
  have hN_lt : N < m * d + m := by
    have hlt := Nat.lt_div_mul_add hm_pos (a := N); rw [mul_comm] at hlt; omega
  have hd2 : 2 * d ≤ N := by nlinarith
  have hN2md : (N : ℝ) ≤ 2 * (m : ℝ) * (d : ℝ) := by
    exact_mod_cast (show N ≤ 2 * m * d by nlinarith)
  have hmdR : (m : ℝ) * (d : ℝ) ≤ N := by exact_mod_cast hmd_le
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hd_posR : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hNd : (d : ℝ) ≤ N := by exact_mod_cast (show d ≤ N by omega)
  have hF1 := abs_lt.mp (Real.dist_eq (F N) L ▸ hN₁ N (by omega))
  have hF2 := abs_lt.mp (Real.dist_eq (F (N + d)) L ▸ hN₁ (N + d) (by omega))
  have hF3 := abs_lt.mp (Real.dist_eq (F (N - d)) L ▸ hN₁ (N - d) (by omega))
  have hup := (hdiff (Nat.le_add_right N d)).1; rw [Nat.add_sub_cancel_left, Nat.cast_add] at hup
  have hlo := (hdiff (Nat.sub_le N d)).2
  rw [Nat.sub_sub_self (by omega), Nat.cast_sub (by omega)] at hlo
  have hB1 : ((N : ℝ) + d) ^ 2 * F (N + d) - (N : ℝ) ^ 2 * F N <
      ((N : ℝ) + d) ^ 2 * (L + η) - (N : ℝ) ^ 2 * (L - η) :=
    sub_lt_sub (mul_lt_mul_of_pos_left (by linarith [hF2.2]) (by positivity))
      (mul_lt_mul_of_pos_left (by linarith [hF1.1]) (by positivity))
  have hB2 : (N : ℝ) ^ 2 * (L - η) - ((N : ℝ) - d) ^ 2 * (L + η) <
      (N : ℝ) ^ 2 * F N - ((N : ℝ) - d) ^ 2 * F (N - d) :=
    sub_lt_sub (mul_lt_mul_of_pos_left (by linarith [hF1.1]) (by positivity))
      (mul_lt_mul_of_pos_left (by linarith [hF3.2]) (by
        have : (d : ℝ) < N := by exact_mod_cast (show d < N by omega)
        positivity))
  have hd2L : (d : ℝ) ^ 2 * L < (N : ℝ) * (d : ℝ) * ε :=
    calc (d : ℝ) ^ 2 * L < (d : ℝ) ^ 2 * ((m : ℝ) * ε) := by gcongr
      _ = ((m : ℝ) * d) * (d * ε) := by ring
      _ ≤ (N : ℝ) * (d * ε) := by gcongr
      _ = (N : ℝ) * d * ε := by ring
  have h5N2 : 5 * (N : ℝ) ^ 2 * η ≤ (N : ℝ) * (d : ℝ) * ε :=
    calc 5 * (N : ℝ) ^ 2 * η = 5 * (N : ℝ) * (N * η) := by ring
      _ ≤ 5 * (N : ℝ) * (2 * (m : ℝ) * d * η) := by gcongr
      _ = (N : ℝ) * d * (10 * (m : ℝ) * η) := by ring
      _ = (N : ℝ) * d * ε := by simp only [η]; field_simp
  have hq1 : (2 * (N : ℝ) ^ 2 + 2 * N * d + d ^ 2) * η ≤ 5 * (N : ℝ) ^ 2 * η :=
    mul_le_mul_of_nonneg_right (by nlinarith) hη.le
  have hq2 : (2 * (N : ℝ) ^ 2 - 2 * N * d + d ^ 2) * η ≤ 5 * (N : ℝ) ^ 2 * η :=
    mul_le_mul_of_nonneg_right (by nlinarith) hη.le
  have halg : (1 / (2 * (N : ℝ))) * S N * (2 * N * d) = (d : ℝ) * S N := by
    field_simp [hN_pos.ne']
  have h2Nd : (0 : ℝ) < 2 * N * d := by positivity
  rw [Real.dist_eq, abs_lt]
  exact ⟨by have := lt_of_mul_lt_mul_right (show (L - ε) * (2 * N * d) <
        (1 / (2 * (N : ℝ))) * S N * (2 * N * d) by linarith) h2Nd.le; linarith,
    by have := lt_of_mul_lt_mul_right (show (1 / (2 * (N : ℝ))) * S N * (2 * N * d) <
        (L + ε) * (2 * N * d) by linarith) h2Nd.le; linarith⟩

/-- **Sharp Cesàro Wiener theorem** for a complex finite Borel measure represented by four finite
Borel measures `μ₁, μ₂, μ₃, μ₄` on `UnitAddCircle`. -/
theorem wiener_cesaro_tendsto (μ₁ μ₂ μ₃ μ₄ : Measure UnitAddCircle)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure μ₃] [IsFiniteMeasure μ₄] :
    Tendsto
      (fun N : ℕ ↦ (1 / (2 * (N : ℝ))) * ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        ‖fourierStieltjesCoeff μ₁ k - fourierStieltjesCoeff μ₂ k +
          Complex.I * (fourierStieltjesCoeff μ₃ k - fourierStieltjesCoeff μ₄ k)‖ ^ 2)
      atTop
      (𝓝 (∑' x : UnitAddCircle,
        ‖(((μ₁ {x}).toReal - (μ₂ {x}).toReal : ℝ) : ℂ) +
          Complex.I * (((μ₃ {x}).toReal - (μ₄ {x}).toReal : ℝ) : ℂ)‖ ^ 2)) :=
  cesaro_of_fejer_nonneg (fun _ ↦ sq_nonneg _) (wiener_fejer_tendsto μ₁ μ₂ μ₃ μ₄)

/-- **Wiener's quantitative jump theorem for `1`-periodic BV functions**:
`(1 / (2 N)) ∑_{|n| ≤ N} ‖2π n f̂(n)‖² → ∑' x, ‖periodicJump g x‖²`. -/
theorem wiener_bv_cesaro_tendsto {g : ℝ → ℂ}
    (hg_per : Function.Periodic g 1) (hg_bv : BoundedVariationOn g (Set.Icc 0 1)) :
    Tendsto
      (fun N : ℕ ↦ (1 / (2 * (N : ℝ))) * ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        ‖2 * Real.pi * (n : ℂ) * fourierCoeff (Function.Periodic.lift hg_per) n‖ ^ 2)
      atTop (𝓝 (∑' x : UnitAddCircle, ‖periodicJump g x‖ ^ 2)) := by
  have hw := wiener_cesaro_tendsto
    (periodicStieltjesPos (fun t ↦ (g t).re)) (periodicStieltjesNeg (fun t ↦ (g t).re))
    (periodicStieltjesPos (fun t ↦ (g t).im)) (periodicStieltjesNeg (fun t ↦ (g t).im))
  rw [tsum_congr fun x ↦ by rw [periodicStieltjes_atom_eq hg_per hg_bv x]] at hw
  refine hw.congr fun N ↦ congrArg _ (Finset.sum_congr rfl fun n _ ↦ ?_)
  rw [stieltjes_fourierCoeff_eq hg_per hg_bv n,
    show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * fourierCoeff (Function.Periodic.lift hg_per) n =
      Complex.I * (2 * (Real.pi : ℂ) * (n : ℂ) * fourierCoeff (Function.Periodic.lift hg_per) n)
      by ring, norm_mul, Complex.norm_I, one_mul]

private lemma abel_log_of_cesaro {b : ℕ → ℝ} {L : ℝ}
    (hb : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, b k) atTop (𝓝 L)) :
    Tendsto (fun M : ℕ ↦ (Real.log (M : ℝ))⁻¹ * ∑ k ∈ Finset.Icc 1 M, b k / (k : ℝ))
      atTop (𝓝 L) := by
  set B : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.Icc 1 N, b k
  set u : ℕ → ℝ := fun N ↦ (N : ℝ)⁻¹ * B N
  have hinv : Tendsto (fun M : ℕ ↦ (Real.log (M : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hharm : Tendsto (fun M : ℕ ↦
      (Real.log (M : ℝ))⁻¹ * ∑ k ∈ Finset.Ico 1 M, ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
    refine (show Tendsto (fun M : ℕ ↦ 1 + (Real.log (M : ℝ))⁻¹ *
        (((harmonic M : ℚ) : ℝ) - Real.log (M : ℝ) - 1)) atTop (𝓝 1) by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (hinv.mul (Real.tendsto_harmonic_sub_log.sub tendsto_const_nhds))).congr'
      ((eventually_ge_atTop 2).mono fun M hM ↦ ?_)
    have hl : Real.log (M : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < M))).ne'
    dsimp only; rw [show ∑ k ∈ Finset.Ico 1 M, ((k + 1 : ℕ) : ℝ)⁻¹ = ((harmonic M : ℚ) : ℝ) - 1 by
      rw [harmonic, Rat.cast_sum, Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ M)]
      simp only [zero_add, Nat.cast_one, inv_one, Rat.cast_inv, Rat.cast_natCast]; ring]
    field_simp [hl]; ring
  have habel (M : ℕ) (hM : 1 ≤ M) : ∑ k ∈ Finset.Icc 1 M, b k / (k : ℝ) =
      u M + ∑ k ∈ Finset.Ico 1 M, u k / ((k + 1 : ℕ) : ℝ) := by
    induction M, hM using Nat.le_induction with
    | base => simp [u, B]
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, Finset.sum_Ico_succ_top hm]
      have hBs : B (m + 1) = B m + b (m + 1) := Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1) b
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [u, hBs]; push_cast at hm1 ⊢; field_simp [hm0, hm1]; ring
  have herr : Tendsto (fun M : ℕ ↦
      (Real.log (M : ℝ))⁻¹ * ∑ k ∈ Finset.Ico 1 M, (u k - L) / ((k + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hb) (ε / 4) (by linarith)
    set K' : ℕ := max K 1
    set C : ℝ := ∑ k ∈ Finset.Ico 1 K', |u k - L| / ((k + 1 : ℕ) : ℝ)
    filter_upwards [(by simpa using hinv.mul_const C :
        Tendsto (fun M : ℕ ↦ (Real.log (M : ℝ))⁻¹ * C) atTop (𝓝 0)).eventually
        (Iio_mem_nhds (by linarith : 0 < ε / 2)),
      hharm.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      eventually_ge_atTop (max K' 2)] with M hM₁ hM₂ hM
    have hlog : 0 < Real.log (M : ℝ) := Real.log_pos <| by
      exact_mod_cast (show 1 < M by have := le_trans (le_max_right K' 2) hM; omega)
    have hpk (k : ℕ) : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_of_pos hlog]
    have hhead : |∑ k ∈ Finset.Ico 1 K', (u k - L) / ((k + 1 : ℕ) : ℝ)| ≤ C :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq <|
        Finset.sum_congr rfl fun k _ ↦ by rw [abs_div, abs_of_pos (hpk k)]
    have htail : |∑ k ∈ Finset.Ico K' M, (u k - L) / ((k + 1 : ℕ) : ℝ)| ≤
        (ε / 4) * ∑ k ∈ Finset.Ico 1 M, ((k + 1 : ℕ) : ℝ)⁻¹ :=
      calc |∑ k ∈ Finset.Ico K' M, (u k - L) / ((k + 1 : ℕ) : ℝ)|
          ≤ ∑ k ∈ Finset.Ico K' M, |(u k - L) / ((k + 1 : ℕ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Ico K' M, (ε / 4) * ((k + 1 : ℕ) : ℝ)⁻¹ := Finset.sum_le_sum fun k hk ↦ by
            rw [abs_div, abs_of_pos (hpk k), div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right (Real.dist_eq (u k) L ▸
              hK k (le_trans (le_max_left K 1) (Finset.mem_Ico.mp hk).1)).le
              (inv_nonneg.mpr (hpk k).le)
        _ = (ε / 4) * ∑ k ∈ Finset.Ico K' M, ((k + 1 : ℕ) : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ico_subset_Ico (le_max_right K 1) le_rfl)
            fun k _ _ ↦ inv_nonneg.mpr (hpk k).le) (by linarith)
    calc (Real.log (M : ℝ))⁻¹ * |∑ k ∈ Finset.Ico 1 M, (u k - L) / ((k + 1 : ℕ) : ℝ)|
        ≤ (Real.log (M : ℝ))⁻¹ * (C + (ε / 4) * ∑ k ∈ Finset.Ico 1 M, ((k + 1 : ℕ) : ℝ)⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlog.le)
          rw [← Finset.sum_Ico_consecutive _ (le_max_right K 1) (le_trans (le_max_left _ _) hM)]
          exact (abs_add_le _ _).trans (add_le_add hhead htail)
      _ = (Real.log (M : ℝ))⁻¹ * C +
            (ε / 4) * ((Real.log (M : ℝ))⁻¹ * ∑ k ∈ Finset.Ico 1 M, ((k + 1 : ℕ) : ℝ)⁻¹) := by
          ring
      _ < ε / 2 + (ε / 4) * 2 := by nlinarith
      _ = ε := by ring
  refine (show Tendsto (fun M : ℕ ↦ (Real.log (M : ℝ))⁻¹ * u M +
      L * ((Real.log (M : ℝ))⁻¹ * ∑ k ∈ Finset.Ico 1 M, ((k + 1 : ℕ) : ℝ)⁻¹) +
      (Real.log (M : ℝ))⁻¹ * ∑ k ∈ Finset.Ico 1 M, (u k - L) / ((k + 1 : ℕ) : ℝ))
      atTop (𝓝 L) by simpa using ((hinv.mul hb).add (hharm.const_mul L)).add herr).congr'
    ((eventually_ge_atTop 1).mono fun M hM ↦ ?_)
  dsimp only; rw [habel M hM, show ∑ k ∈ Finset.Ico 1 M, u k / ((k + 1 : ℕ) : ℝ) =
      L * (∑ k ∈ Finset.Ico 1 M, ((k + 1 : ℕ) : ℝ)⁻¹) +
        ∑ k ∈ Finset.Ico 1 M, (u k - L) / ((k + 1 : ℕ) : ℝ) by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring]; ring

/-- **Abel-summed logarithmic Wiener theorem** for a `1`-periodic BV function `g : ℝ → ℂ`:
`(log M)⁻¹ ∑_{k=1}^M k (‖f̂(k)‖² + ‖f̂(-k)‖²) → (∑' x, ‖periodicJump g x‖²) / (2π²)`. -/
theorem wiener_bv_abel_log_tendsto {g : ℝ → ℂ}
    (hg_per : Function.Periodic g 1) (hg_bv : BoundedVariationOn g (Set.Icc 0 1)) :
    Tendsto
      (fun M : ℕ ↦ (Real.log (M : ℝ))⁻¹ * ∑ k ∈ Finset.Icc 1 M,
        (k : ℝ) * (‖fourierCoeff (Function.Periodic.lift hg_per) k‖ ^ 2 +
          ‖fourierCoeff (Function.Periodic.lift hg_per) (-k)‖ ^ 2))
      atTop (𝓝 ((∑' x : UnitAddCircle, ‖periodicJump g x‖ ^ 2) / (2 * Real.pi ^ 2))) := by
  set b : ℕ → ℝ := fun k ↦ (k : ℝ) ^ 2 * (‖fourierCoeff (Function.Periodic.lift hg_per) k‖ ^ 2 +
    ‖fourierCoeff (Function.Periodic.lift hg_per) (-k)‖ ^ 2)
  have hces : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, b k) atTop
      (𝓝 ((∑' x : UnitAddCircle, ‖periodicJump g x‖ ^ 2) / (2 * Real.pi ^ 2))) := by
    refine ((wiener_bv_cesaro_tendsto hg_per hg_bv).div_const (2 * Real.pi ^ 2)).congr fun N ↦ ?_
    rw [show ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        ‖2 * Real.pi * (n : ℂ) * fourierCoeff (Function.Periodic.lift hg_per) n‖ ^ 2 =
        4 * Real.pi ^ 2 * ∑ k ∈ Finset.Icc 1 N, b k by
      simp_rw [show ∀ n : ℤ,
          ‖2 * Real.pi * (n : ℂ) * fourierCoeff (Function.Periodic.lift hg_per) n‖ ^ 2 =
            4 * Real.pi ^ 2 * ((n : ℝ) ^ 2 *
              ‖fourierCoeff (Function.Periodic.lift hg_per) n‖ ^ 2) from fun n ↦ by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, Complex.norm_intCast, mul_pow, mul_pow, mul_pow, sq_abs]; ring,
        ← Finset.mul_sum]; congr 1
      induction N with
      | zero => simp
      | succ m ih =>
        rw [show Finset.Icc (-((m + 1 : ℕ) : ℤ)) (m + 1 : ℕ) = insert (-((m + 1 : ℕ) : ℤ))
              (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) m)) by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
          Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
        simp only [b, Int.cast_neg, Int.cast_natCast, neg_sq]; ring]
    have hpi : (2 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hpi]; ring
  refine (abel_log_of_cesaro hces).congr fun M ↦ congrArg _ (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
  simp only [b]; field_simp [hk0]

/-- **One-sided Abel-summed logarithmic Wiener theorem** for a real-valued `1`-periodic BV function
`g : ℝ → ℝ` (lifted to `ℂ`):
`(log M)⁻¹ ∑_{k=1}^M k ‖f̂(k)‖² → (∑' x, ‖periodicJump (g · : ℂ) x‖²) / (4π²)`. -/
theorem wiener_bv_abel_log_tendsto_real {g : ℝ → ℝ}
    (hg_per : Function.Periodic g 1) (hg_bv : BoundedVariationOn g (Set.Icc 0 1)) :
    Tendsto
      (fun M : ℕ ↦ (Real.log (M : ℝ))⁻¹ * ∑ k ∈ Finset.Icc 1 M,
        (k : ℝ) * ‖fourierCoeff
          (Function.Periodic.lift
            (show Function.Periodic (fun t : ℝ ↦ (g t : ℂ)) 1 from
              fun t ↦ congrArg ((↑) : ℝ → ℂ) (hg_per t))) k‖ ^ 2)
      atTop
      (𝓝 ((∑' x : UnitAddCircle,
        ‖periodicJump (fun t : ℝ ↦ (g t : ℂ)) x‖ ^ 2) / (4 * Real.pi ^ 2))) := by
  have h1_fact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hgc_per : Function.Periodic (fun t : ℝ ↦ (g t : ℂ)) 1 :=
    fun t ↦ congrArg ((↑) : ℝ → ℂ) (hg_per t)
  have hsym (k : ℤ) : ‖fourierCoeff (Function.Periodic.lift hgc_per) (-k)‖ =
      ‖fourierCoeff (Function.Periodic.lift hgc_per) k‖ := by
    rw [show fourierCoeff (Function.Periodic.lift hgc_per) (-k) =
        conj (fourierCoeff (Function.Periodic.lift hgc_per) k) by
      rw [fourierCoeff, fourierCoeff, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      change fourier (- -k) (t : UnitAddCircle) •
          Function.Periodic.lift hgc_per (t : UnitAddCircle) =
        conj (fourier (-k) (t : UnitAddCircle) •
          Function.Periodic.lift hgc_per (t : UnitAddCircle))
      simp [Function.Periodic.lift_coe, smul_eq_mul], Complex.norm_conj]
  have hw := (wiener_bv_abel_log_tendsto hgc_per
    (Complex.isometry_ofReal.lipschitzWith.comp_boundedVariationOn hg_bv)).div_const 2
  rw [div_div, show 2 * Real.pi ^ 2 * 2 = 4 * Real.pi ^ 2 by ring] at hw
  refine hw.congr fun M ↦ ?_
  rw [show ∑ k ∈ Finset.Icc 1 M, (k : ℝ) *
      (‖fourierCoeff (Function.Periodic.lift hgc_per) k‖ ^ 2 +
        ‖fourierCoeff (Function.Periodic.lift hgc_per) (-k)‖ ^ 2) =
      2 * ∑ k ∈ Finset.Icc 1 M,
        (k : ℝ) * ‖fourierCoeff (Function.Periodic.lift hgc_per) k‖ ^ 2 by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hsym (k : ℤ)]; ring]; ring

end AddCircle
