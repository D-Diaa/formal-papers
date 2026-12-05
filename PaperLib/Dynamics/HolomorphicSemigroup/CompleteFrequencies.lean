module

public import PaperLib.Dynamics.HolomorphicSemigroup.CompleteFrequenciesStrip

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Connected.PathConnected

/-!
# Complete Exponential Frequencies on Koenigs Domains: Slit Strip Geometry

This module studies the slit horizontal strip `Complex.slitLogKoenigsDomain` in connection with
the Carathéodory regularity hypothesis `interior (closure Ω) = Ω` in the complete-frequencies
theory for Koenigs domains developed in
`PaperLib.Dynamics.HolomorphicSemigroup.CompleteFrequenciesBase` and
`PaperLib.Dynamics.HolomorphicSemigroup.CompleteFrequenciesStrip`.

Specifically, we show that `Complex.slitLogKoenigsDomain`, defined as
`{w : ℂ | |w.im| < Real.pi / 2} \ {w : ℂ | w.im = 0 ∧ w.re ≤ 0}`, is a Koenigs domain with
bounded imaginary projection whose closure is the closed strip `{w : ℂ | |w.im| ≤ Real.pi / 2}`.
In particular, it satisfies `HasAtMostTwoComplComponents (closure slitLogKoenigsDomain)` while
failing `interior (closure Ω) = Ω`, and its bounded exponential frequency set
`koenigsBoundedExpSet slitLogKoenigsDomain` consists precisely of the purely imaginary numbers
`{lam : ℂ | lam.re = 0}`.

## Main declarations

- `Complex.slitLogKoenigsDomain`: the slit horizontal strip.
- `Complex.slitLogKoenigsDomain_isKoenigsDomain`: `slitLogKoenigsDomain` is a Koenigs domain.
- `Complex.slitLogKoenigsDomain_bdd_koenigsImRange`: boundedness of its imaginary projection.
- `Complex.closure_slitLogKoenigsDomain_eq`: its closure is `{w : ℂ | |w.im| ≤ Real.pi / 2}`.
- `Complex.slitLogKoenigsDomain_sharpness_geometry`: its closure has at most two complement
  components, yet `interior (closure slitLogKoenigsDomain) ≠ slitLogKoenigsDomain`.
- `Complex.mem_koenigsBoundedExpSet_slitLogKoenigsDomain_iff`: membership in
  `koenigsBoundedExpSet slitLogKoenigsDomain` is equivalent to `lam.re = 0`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Complex

/-! ### Section 1: Slit Strip Sharpness Counterexample (Standard Axioms) -/

section SlitStripSharpness

/-- The slit horizontal strip
`{w : ℂ | |w.im| < Real.pi / 2} \ {w : ℂ | w.im = 0 ∧ w.re ≤ 0}`: a starlike Koenigs domain
with bounded imaginary projection and at most two complement components in its closure, witnessing
sharpness of the Carathéodory condition `interior (closure Ω) = Ω` in the
Bracci–Gallardo-Gutiérrez–Yakubovich complete-frequencies theorem. -/
@[expose] def slitLogKoenigsDomain : Set ℂ :=
  {w : ℂ | |w.im| < Real.pi / 2 ∧ ¬ (w.im = 0 ∧ w.re ≤ 0)}

/-- Definitional formula for `Complex.slitLogKoenigsDomain`. -/
theorem slitLogKoenigsDomain_def :
    slitLogKoenigsDomain = {w : ℂ | |w.im| < Real.pi / 2 ∧ ¬ (w.im = 0 ∧ w.re ≤ 0)} := rfl

/-- Membership characterization for `Complex.slitLogKoenigsDomain`. -/
@[simp, grind =]
theorem mem_slitLogKoenigsDomain_iff {w : ℂ} :
    w ∈ slitLogKoenigsDomain ↔ |w.im| < Real.pi / 2 ∧ ¬ (w.im = 0 ∧ w.re ≤ 0) := Iff.rfl

private lemma slitLogKoenigsDomain_starConvex : StarConvex ℝ (1 : ℂ) slitLogKoenigsDomain := by
  intro w hw a b ha hb hab
  rw [mem_slitLogKoenigsDomain_iff] at hw ⊢
  have him : (a • (1 : ℂ) + b • w).im = b * w.im := by simp
  have hre : (a • (1 : ℂ) + b • w).re = a + b * w.re := by simp
  refine ⟨?_, ?_⟩
  · rw [him, abs_mul, abs_of_nonneg hb]
    have hb1 : b ≤ 1 := by linarith
    calc b * |w.im| ≤ 1 * |w.im| := mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
      _ = |w.im| := one_mul _
      _ < Real.pi / 2 := hw.1
  · rintro ⟨h0, hle⟩
    rw [him] at h0; rw [hre] at hle
    rcases mul_eq_zero.mp h0 with rfl | hwim
    · have ha1 : a = 1 := by linarith
      linarith
    · have hwre : 0 < w.re := lt_of_not_ge fun h ↦ hw.2 ⟨hwim, h⟩
      have hpos : 0 < a + b * w.re := by
        rcases eq_or_lt_of_le hb with rfl | hbpos
        · linarith
        · nlinarith
      linarith

/-- `slitLogKoenigsDomain` is a genuine Koenigs domain (`IsKoenigsDomain`). -/
theorem slitLogKoenigsDomain_isKoenigsDomain : IsKoenigsDomain slitLogKoenigsDomain := by
  have h1_mem : (1 : ℂ) ∈ slitLogKoenigsDomain := by
    rw [mem_slitLogKoenigsDomain_iff]; simp [Real.pi_pos]
  have hopen : IsOpen slitLogKoenigsDomain := by
    have hstrip : IsOpen {w : ℂ | |w.im| < Real.pi / 2} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have hslit_closed : IsClosed {w : ℂ | w.im = 0 ∧ w.re ≤ 0} :=
      (isClosed_eq Complex.continuous_im continuous_const).inter
        (isClosed_le Complex.continuous_re continuous_const)
    exact hstrip.inter hslit_closed.isOpen_compl
  have hsc : IsSimplyConnected slitLogKoenigsDomain := by
    have : ContractibleSpace slitLogKoenigsDomain :=
      slitLogKoenigsDomain_starConvex.contractibleSpace ⟨(1 : ℂ), h1_mem⟩
    exact SimplyConnectedSpace.ofContractible _
  rw [isKoenigsDomain_iff]
  refine ⟨hopen, ⟨1, h1_mem⟩, hsc, fun huniv ↦ ?_, fun w hw t ht ↦ ?_⟩
  · have h0 : (0 : ℂ) ∈ slitLogKoenigsDomain := huniv ▸ mem_univ 0
    simp at h0
  · rw [mem_slitLogKoenigsDomain_iff] at hw ⊢
    refine ⟨by simpa using hw.1, ?_⟩
    rintro ⟨him, hle⟩
    simp only [add_im, ofReal_im, add_zero, add_re, ofReal_re] at him hle
    exact hw.2 ⟨him, by linarith⟩

/-- `slitLogKoenigsDomain` has bounded imaginary projection. -/
theorem slitLogKoenigsDomain_bdd_koenigsImRange :
    BddBelow (koenigsImRange slitLogKoenigsDomain) ∧
      BddAbove (koenigsImRange slitLogKoenigsDomain) :=
  ⟨⟨-(Real.pi / 2), by rintro _ ⟨w, hw, rfl⟩; exact (abs_lt.mp hw.1).1.le⟩,
    ⟨Real.pi / 2, by rintro _ ⟨w, hw, rfl⟩; exact (abs_lt.mp hw.1).2.le⟩⟩

/-- The closure of `slitLogKoenigsDomain` is the closed strip `{w : ℂ | |w.im| ≤ Real.pi / 2}`. -/
theorem closure_slitLogKoenigsDomain_eq :
    closure slitLogKoenigsDomain = {w : ℂ | |w.im| ≤ Real.pi / 2} := by
  apply Subset.antisymm
  · exact closure_minimal (fun _ hw ↦ hw.1.le)
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  · intro w hw
    have hw' : |w.im| ≤ Real.pi / 2 := hw
    let seq : ℕ → ℂ := fun n ↦
      (w.re : ℂ) +
        ((((1 - ((n : ℝ) + 2)⁻¹) * w.im + ((n : ℝ) + 2)⁻¹ * (Real.pi / 4)) : ℝ) : ℂ) * I
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have him : Tendsto (fun n : ℕ ↦
        (1 - ((n : ℝ) + 2)⁻¹) * w.im + ((n : ℝ) + 2)⁻¹ * (Real.pi / 4)) atTop (𝓝 w.im) := by
      have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const w.im).add
        (hinv.mul_const (Real.pi / 4))
      simpa only [sub_zero, one_mul, zero_mul, add_zero] using h
    have htend : Tendsto seq atTop (𝓝 w) := by
      have hc : Tendsto seq atTop (𝓝 ((w.re : ℂ) + (w.im : ℂ) * I)) :=
        tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto w.im).comp him |>.mul_const I)
      rwa [Complex.re_add_im] at hc
    refine mem_closure_of_tendsto htend ?_
    by_cases hwim0 : w.im = 0
    · refine Eventually.of_forall fun n ↦ ?_
      have ht : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
      have ht1 : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      rw [mem_slitLogKoenigsDomain_iff]
      have hseq_im : (seq n).im = ((n : ℝ) + 2)⁻¹ * (Real.pi / 4) := by
        dsimp only [seq]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add, hwim0]
      rw [hseq_im]
      have hpos : 0 < ((n : ℝ) + 2)⁻¹ * (Real.pi / 4) := by positivity
      refine ⟨by rw [abs_of_pos hpos]; nlinarith [Real.pi_pos], fun h ↦ hpos.ne' h.1⟩
    · have hne_ev : ∀ᶠ n : ℕ in atTop,
          (1 - ((n : ℝ) + 2)⁻¹) * w.im + ((n : ℝ) + 2)⁻¹ * (Real.pi / 4) ≠ 0 :=
        him.eventually_ne hwim0
      filter_upwards [hne_ev] with n hn
      have ht : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
      have ht1 : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      rw [mem_slitLogKoenigsDomain_iff]
      have hseq_im : (seq n).im =
          (1 - ((n : ℝ) + 2)⁻¹) * w.im + ((n : ℝ) + 2)⁻¹ * (Real.pi / 4) := by
        dsimp only [seq]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
      rw [hseq_im]
      refine ⟨?_, fun h ↦ hn h.1⟩
      have hab : -(Real.pi / 2) ≤ w.im ∧ w.im ≤ Real.pi / 2 := abs_le.mp hw'
      rw [abs_lt]; constructor <;> nlinarith [Real.pi_pos]

/-- `slitLogKoenigsDomain` satisfies `HasAtMostTwoComplComponents (closure slitLogKoenigsDomain)`
yet fails the Carathéodory condition `interior (closure Ω) = Ω` (since `0` lies on the slit
inside `interior (closure slitLogKoenigsDomain)`). -/
theorem slitLogKoenigsDomain_sharpness_geometry :
    HasAtMostTwoComplComponents (closure slitLogKoenigsDomain) ∧
      interior (closure slitLogKoenigsDomain) ≠ slitLogKoenigsDomain := by
  rw [closure_slitLogKoenigsDomain_eq]
  refine ⟨?_, fun heq ↦ ?_⟩
  · have hstrip : IsHorizontalStrip {w : ℂ | -(Real.pi / 2) < w.im ∧ w.im < Real.pi / 2} :=
      ⟨-(Real.pi / 2), Real.pi / 2, by linarith [Real.pi_pos], rfl⟩
    have hcl_eq : closure {w : ℂ | -(Real.pi / 2) < w.im ∧ w.im < Real.pi / 2} =
        {w : ℂ | |w.im| ≤ Real.pi / 2} := by
      apply Subset.antisymm
      · exact closure_minimal (fun _ hw ↦ abs_le.mpr ⟨hw.1.le, hw.2.le⟩)
          (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
      · rw [← closure_slitLogKoenigsDomain_eq]
        exact closure_mono fun _ hw ↦ abs_lt.mp hw.1
    rw [← hcl_eq]
    exact hstrip.hasAtMostTwoComplComponents_closure
  · have h0_int : (0 : ℂ) ∈ interior {w : ℂ | |w.im| ≤ Real.pi / 2} := by
      refine mem_interior.mpr ⟨{w : ℂ | |w.im| < Real.pi / 2},
        fun _ (hz : |_| < Real.pi / 2) ↦ le_of_lt hz,
        isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const,
        by simp [Real.pi_pos]⟩
    rw [heq, mem_slitLogKoenigsDomain_iff] at h0_int
    exact h0_int.2 ⟨rfl, le_rfl⟩

/-- A frequency `lam : ℂ` belongs to `koenigsBoundedExpSet slitLogKoenigsDomain` if and only if
`lam.re = 0` (i.e., `lam` is purely imaginary). -/
theorem mem_koenigsBoundedExpSet_slitLogKoenigsDomain_iff {lam : ℂ} :
    lam ∈ koenigsBoundedExpSet slitLogKoenigsDomain ↔ lam.re = 0 := by
  constructor
  · intro ⟨B, hB⟩
    by_contra hre_ne
    set x : ℝ := (max B 0 + 1 + |lam.im| * (Real.pi / 4)) / lam.re
    set w : ℂ := (x : ℂ) + ((Real.pi / 4 : ℝ) : ℂ) * I
    have hw : w ∈ slitLogKoenigsDomain := by
      rw [mem_slitLogKoenigsDomain_iff]
      have him : w.im = Real.pi / 4 := by simp [w]
      rw [him]
      exact ⟨by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos],
        fun h ↦ (by positivity : (0 : ℝ) < Real.pi / 4).ne' h.1⟩
    have hle : (lam * w).re ≤ B := hB ⟨w, hw, rfl⟩
    have hre_val : (lam * w).re = lam.re * x - lam.im * (Real.pi / 4) := by simp [w]
    rw [hre_val, show lam.re * x = max B 0 + 1 + |lam.im| * (Real.pi / 4) by
      dsimp [x]; exact mul_div_cancel₀ _ hre_ne] at hle
    have him_le : lam.im * (Real.pi / 4) ≤ |lam.im| * (Real.pi / 4) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    linarith [le_max_left B 0]
  · intro hre0
    have hlam : lam = (lam.im : ℂ) * I := by apply Complex.ext <;> simp [hre0]
    rw [hlam]
    exact imag_mem_koenigsBoundedExpSet_of_bdd_im slitLogKoenigsDomain_bdd_koenigsImRange lam.im

end SlitStripSharpness

end Complex
