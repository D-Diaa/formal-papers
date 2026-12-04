module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Order.Support

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.Interval

/-!
# Generalized Stieltjes Inverses, Defect Measures, and Pushforward Calculus

For a Borel measure `ν` on `ℝ`, the generalized Stieltjes inverse
`H_ν(ξ) = sSup {x : ℝ | x + (ν (Set.Iio x)).toReal < ξ}` and its complementary defect
`D_ν(ξ) = ξ - H_ν(ξ)` decompose the identity `ξ = H_ν(ξ) + D_ν(ξ)` into two `1`-Lipschitz
monotone functions whenever `ν` is finite. Pushing Lebesgue measure forward along `H_ν` yields
`volume + ν`, while weighting Lebesgue measure by the almost-everywhere derivatives `deriv H_ν`
and `deriv D_ν` pushes forward along `H_ν` to `volume` and `ν`, respectively.

All results in this module are proved under standard Lean axioms.

## Main definitions

- `PaperLib.MeasureTheory.stieltjesGenInv`: generalized Stieltjes inverse of a Borel measure on
  `ℝ`.
- `PaperLib.MeasureTheory.stieltjesDefect`: complementary Stieltjes defect
  `ξ - stieltjesGenInv ν ξ`.
- `PaperLib.MeasureTheory.heavyTailDiracMeasure`: heavy-tailed discrete probability measure
  `∑_{k ≥ 0} 2^{-(k + 1)} δ_{-4^k}` on `ℝ`.

## Main results

- `PaperLib.MeasureTheory.stieltjesGenInv_le_iff`,
  `PaperLib.MeasureTheory.le_stieltjesGenInv_iff`,
  `PaperLib.MeasureTheory.stieltjesGenInv_add_measure_Iic`: order-Galois characterizations and
  right-inverse identity.
- `PaperLib.MeasureTheory.sub_measure_univ_le_stieltjesGenInv`,
  `PaperLib.MeasureTheory.stieltjesGenInv_le`,
  `PaperLib.MeasureTheory.nonneg_stieltjesDefect`,
  `PaperLib.MeasureTheory.stieltjesDefect_le_measure_univ`,
  `PaperLib.MeasureTheory.monotone_stieltjesGenInv`,
  `PaperLib.MeasureTheory.monotone_stieltjesDefect`,
  `PaperLib.MeasureTheory.lipschitzWith_stieltjesGenInv`,
  `PaperLib.MeasureTheory.lipschitzWith_stieltjesDefect`: pointwise bounds, monotonicity, and
  `1`-Lipschitz regularity.
- `PaperLib.MeasureTheory.tendsto_stieltjesDefect_atBot`,
  `PaperLib.MeasureTheory.tendsto_stieltjesDefect_atTop`,
  `PaperLib.MeasureTheory.ae_deriv_stieltjesGenInv_add_stieltjesDefect`: asymptotic limits and
  a.e. derivative partition of unity.
- `PaperLib.MeasureTheory.map_stieltjesGenInv_volume`,
  `PaperLib.MeasureTheory.map_stieltjesGenInv_withDensity_deriv_genInv`,
  `PaperLib.MeasureTheory.map_stieltjesGenInv_withDensity_deriv_defect`,
  `PaperLib.MeasureTheory.lintegral_stieltjesGenInv_mul_deriv_defect`,
  `PaperLib.MeasureTheory.integral_stieltjesGenInv_mul_deriv_defect`,
  `PaperLib.MeasureTheory.integral_stieltjesGenInv_mul_deriv_defect_real`: Lebesgue--Stieltjes
  pushforward and change-of-variables identities.
- `PaperLib.MeasureTheory.memLp_stieltjesDefect_Iio_iff`,
  `PaperLib.MeasureTheory.memLp_sub_stieltjesDefect_Ioi_iff`: tail `L²`-integrability equivalences.
- `PaperLib.MeasureTheory.measure_eq_of_integral_contDiff_hasCompactSupport`: uniqueness of finite
  Borel measures on `ℝ` tested against smooth compactly supported functions.
- `PaperLib.MeasureTheory.stieltjesGenInv_dirac_zero`,
  `PaperLib.MeasureTheory.stieltjesDefect_dirac_zero`,
  `PaperLib.MeasureTheory.memLp_stieltjesDefect_dirac_zero_Iio`,
  `PaperLib.MeasureTheory.not_memLp_stieltjesDefect_heavyTailDiracMeasure_Iio`: Dirac and
  heavy-tailed counterexample results.

## References

- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, Springer, 1999,
  doi:10.1007/978-3-662-06400-9.
- V. I. Bogachev, *Measure Theory. Vol. I, II*, Springer-Verlag, Berlin, 2007,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  doi:10.1515/9781400873173.
- A. Bressan and A. Constantin, *Global Conservative Solutions of the Camassa--Holm Equation*,
  Arch. Ration. Mech. Anal. 183 (2007), 215--239, doi:10.1007/s00205-006-0010-z.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### Generalized Stieltjes inverse and defect -/

/-- Generalized Stieltjes inverse of a Borel measure `ν` on `ℝ`, defined at `ξ : ℝ` by
`sSup {x : ℝ | x + (ν (Set.Iio x)).toReal < ξ}`. -/
noncomputable def stieltjesGenInv (ν : Measure ℝ) (ξ : ℝ) : ℝ :=
  sSup {x : ℝ | x + (ν (Set.Iio x)).toReal < ξ}

/-- Defining formula for `PaperLib.MeasureTheory.stieltjesGenInv`. -/
theorem stieltjesGenInv_def (ν : Measure ℝ) (ξ : ℝ) :
    stieltjesGenInv ν ξ = sSup {x : ℝ | x + (ν (Set.Iio x)).toReal < ξ} := by rfl

/-- Complementary Stieltjes defect `ξ - stieltjesGenInv ν ξ` of a Borel measure `ν` on `ℝ`. -/
noncomputable def stieltjesDefect (ν : Measure ℝ) (ξ : ℝ) : ℝ :=
  ξ - stieltjesGenInv ν ξ

/-- Defining formula for `PaperLib.MeasureTheory.stieltjesDefect`. -/
theorem stieltjesDefect_def (ν : Measure ℝ) (ξ : ℝ) :
    stieltjesDefect ν ξ = ξ - stieltjesGenInv ν ξ := by rfl

@[simp, grind =]
theorem stieltjesGenInv_zero (ξ : ℝ) : stieltjesGenInv 0 ξ = ξ := by
  simp only [stieltjesGenInv_def, FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, add_zero]
  change sSup (Iio ξ) = ξ
  exact csSup_Iio

@[simp, grind =]
theorem stieltjesDefect_zero (ξ : ℝ) : stieltjesDefect 0 ξ = 0 := by
  simp [stieltjesDefect_def]

@[simp, grind =]
theorem stieltjesGenInv_add_stieltjesDefect (ν : Measure ℝ) (ξ : ℝ) :
    stieltjesGenInv ν ξ + stieltjesDefect ν ξ = ξ := by
  rw [stieltjesDefect_def, add_sub_cancel]

@[simp, grind =]
theorem stieltjesDefect_add_stieltjesGenInv (ν : Measure ℝ) (ξ : ℝ) :
    stieltjesDefect ν ξ + stieltjesGenInv ν ξ = ξ := by
  rw [stieltjesDefect_def, sub_add_cancel]

@[simp, grind =]
theorem sub_stieltjesDefect (ν : Measure ℝ) (ξ : ℝ) :
    ξ - stieltjesDefect ν ξ = stieltjesGenInv ν ξ := by
  rw [stieltjesDefect_def, sub_sub_cancel]

/-! ### Order-Galois equivalences, Lipschitz regularity, and asymptotics -/

private lemma bddAbove_stieltjesSet (ν : Measure ℝ) (ξ : ℝ) :
    BddAbove {x : ℝ | x + (ν (Iio x)).toReal < ξ} :=
  ⟨ξ, fun x hx ↦ by
    have hnn : 0 ≤ (ν (Iio x)).toReal := ENNReal.toReal_nonneg
    linarith [hx.out]⟩

section FiniteMeasure

variable {ν : Measure ℝ} [IsFiniteMeasure ν]

private lemma nonempty_stieltjesSet (ξ : ℝ) :
    {x : ℝ | x + (ν (Iio x)).toReal < ξ}.Nonempty := by
  refine ⟨ξ - (ν univ).toReal - 1, ?_⟩
  have hle : (ν (Iio (ξ - (ν univ).toReal - 1))).toReal ≤ (ν univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top ν univ) (measure_mono (subset_univ _))
  change (ξ - (ν univ).toReal - 1) + (ν (Iio (ξ - (ν univ).toReal - 1))).toReal < ξ
  linarith

private lemma strictMono_add_measure_Iio :
    StrictMono fun x : ℝ ↦ x + (ν (Iio x)).toReal := fun _ _ hxy ↦
  add_lt_add_of_lt_of_le hxy
    (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Iio_subset_Iio hxy.le)))

private lemma exists_lt_gt_add_measure_Iio {a ξ : ℝ}
    (h : ξ < a + (ν (Iio a)).toReal) : ∃ y < a, ξ < y + (ν (Iio y)).toReal := by
  let s : ℕ → Set ℝ := fun n ↦ Iio (a - ((n : ℝ) + 1)⁻¹)
  have hs_mono : Monotone s := fun _ _ hmn ↦ Iio_subset_Iio (by gcongr)
  have hs_union : ⋃ n : ℕ, s n = Iio a := by
    ext x
    simp only [s, mem_iUnion, mem_Iio]
    refine ⟨fun ⟨n, hn⟩ ↦ hn.trans (sub_lt_self a (by positivity)), fun hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
    exact ⟨n, by rw [one_div] at hn; linarith⟩
  have hlim_meas : Tendsto (fun n : ℕ ↦ ν (s n)) atTop (𝓝 (ν (Iio a))) := by
    rw [← hs_union]
    exact tendsto_measure_iUnion_atTop hs_mono
  have hlim_real : Tendsto (fun n : ℕ ↦ (a - ((n : ℝ) + 1)⁻¹) + (ν (s n)).toReal)
      atTop (𝓝 (a + (ν (Iio a)).toReal)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero, Function.comp_def] using ((tendsto_const_nhds (x := a)).sub hinv).add
      ((ENNReal.tendsto_toReal (measure_ne_top ν (Iio a))).comp hlim_meas)
  obtain ⟨n, hn⟩ := (hlim_real.eventually (Ioi_mem_nhds h)).exists
  exact ⟨a - ((n : ℝ) + 1)⁻¹, sub_lt_self a (by positivity), hn⟩

/-- Right-endpoint Galois equivalence for `stieltjesGenInv`: `stieltjesGenInv ν ξ ≤ a` if and only
if `ξ ≤ a + (ν (Set.Iic a)).toReal`. -/
theorem stieltjesGenInv_le_iff (ξ a : ℝ) :
    stieltjesGenInv ν ξ ≤ a ↔ ξ ≤ a + (ν (Iic a)).toReal := by
  rw [stieltjesGenInv_def]
  constructor
  · intro hle
    by_contra! hlt
    have hlim_meas : Tendsto (fun y ↦ ν (Iio y)) (𝓝[>] a) (𝓝 (ν (Iic a))) :=
      tendsto_measure_Iio_nhdsGT ⟨a + 1, lt_add_one a, measure_ne_top ν _⟩
    have hlim : Tendsto (fun y : ℝ ↦ y + (ν (Iio y)).toReal) (𝓝[>] a)
        (𝓝 (a + (ν (Iic a)).toReal)) :=
      continuousWithinAt_id.tendsto.add
        ((ENNReal.tendsto_toReal (measure_ne_top ν (Iic a))).comp hlim_meas)
    obtain ⟨y, hyξ, hya⟩ := ((hlim.eventually (Iio_mem_nhds hlt)).and self_mem_nhdsWithin).exists
    have hy_mem : y ∈ {x : ℝ | x + (ν (Iio x)).toReal < ξ} := hyξ
    have hy_le : y ≤ sSup {x : ℝ | x + (ν (Iio x)).toReal < ξ} :=
      le_csSup (bddAbove_stieltjesSet ν ξ) hy_mem
    exact (mem_Ioi.mp hya).not_ge (hy_le.trans hle)
  · intro hξ
    refine csSup_le (nonempty_stieltjesSet (ν := ν) ξ) fun x hx ↦ ?_
    by_contra! hax
    have hle : (ν (Iic a)).toReal ≤ (ν (Iio x)).toReal :=
      ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Iic_subset_Iio.mpr hax))
    have hx' : x + (ν (Iio x)).toReal < ξ := hx
    linarith

/-- Left-endpoint Galois equivalence for `stieltjesGenInv`: `a ≤ stieltjesGenInv ν ξ` if and only
if `a + (ν (Set.Iio a)).toReal ≤ ξ`. -/
theorem le_stieltjesGenInv_iff (a ξ : ℝ) :
    a ≤ stieltjesGenInv ν ξ ↔ a + (ν (Iio a)).toReal ≤ ξ := by
  rw [stieltjesGenInv_def]
  constructor
  · intro ha
    by_contra! hlt
    obtain ⟨y, hya, hyξ⟩ := exists_lt_gt_add_measure_Iio (ν := ν) hlt
    have hsup_le : sSup {x : ℝ | x + (ν (Iio x)).toReal < ξ} ≤ y := by
      refine csSup_le (nonempty_stieltjesSet (ν := ν) ξ) fun x hx ↦ ?_
      have hx' : x + (ν (Iio x)).toReal < ξ := hx
      exact ((strictMono_add_measure_Iio (ν := ν)).lt_iff_lt.mp (hx'.trans hyξ)).le
    exact hya.not_ge (ha.trans hsup_le)
  · intro hξ
    by_contra! hlt
    set y := (sSup {x : ℝ | x + (ν (Iio x)).toReal < ξ} + a) / 2
    have hsup_lt : sSup {x : ℝ | x + (ν (Iio x)).toReal < ξ} < y := by
      dsimp only [y]
      linarith
    have hya : y < a := by
      dsimp only [y]
      linarith
    have hy_le : y ≤ sSup {x : ℝ | x + (ν (Iio x)).toReal < ξ} :=
      le_csSup (bddAbove_stieltjesSet ν ξ)
        ((strictMono_add_measure_Iio (ν := ν) hya).trans_le hξ)
    exact hsup_lt.not_ge hy_le

theorem lt_stieltjesGenInv_iff (a ξ : ℝ) :
    a < stieltjesGenInv ν ξ ↔ a + (ν (Iic a)).toReal < ξ := by
  rw [← not_le, stieltjesGenInv_le_iff, not_le]

theorem stieltjesGenInv_lt_iff (ξ a : ℝ) :
    stieltjesGenInv ν ξ < a ↔ ξ < a + (ν (Iio a)).toReal := by
  rw [← not_le, le_stieltjesGenInv_iff, not_le]

/-- Right-inverse identity for `stieltjesGenInv` along the right-continuous cumulative map
`x ↦ x + (ν (Set.Iic x)).toReal`. -/
@[simp, grind =]
theorem stieltjesGenInv_add_measure_Iic (x : ℝ) :
    stieltjesGenInv ν (x + (ν (Iic x)).toReal) = x := by
  refine le_antisymm ((stieltjesGenInv_le_iff _ x).mpr le_rfl) ?_
  rw [le_stieltjesGenInv_iff]
  exact add_le_add_right
    (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono Iio_subset_Iic_self)) x

theorem stieltjesGenInv_add_measure_Iio_le (ξ : ℝ) :
    stieltjesGenInv ν ξ + (ν (Iio (stieltjesGenInv ν ξ))).toReal ≤ ξ :=
  (le_stieltjesGenInv_iff (stieltjesGenInv ν ξ) ξ).mp le_rfl

theorem le_stieltjesGenInv_add_measure_Iic (ξ : ℝ) :
    ξ ≤ stieltjesGenInv ν ξ + (ν (Iic (stieltjesGenInv ν ξ))).toReal :=
  (stieltjesGenInv_le_iff ξ (stieltjesGenInv ν ξ)).mp le_rfl

theorem measure_Iio_stieltjesGenInv_le_stieltjesDefect (ξ : ℝ) :
    (ν (Iio (stieltjesGenInv ν ξ))).toReal ≤ stieltjesDefect ν ξ := by
  rw [stieltjesDefect_def]
  linarith [stieltjesGenInv_add_measure_Iio_le (ν := ν) ξ]

theorem stieltjesDefect_le_measure_Iic_stieltjesGenInv (ξ : ℝ) :
    stieltjesDefect ν ξ ≤ (ν (Iic (stieltjesGenInv ν ξ))).toReal := by
  rw [stieltjesDefect_def]
  linarith [le_stieltjesGenInv_add_measure_Iic (ν := ν) ξ]

/-- Lower bound `ξ - (ν Set.univ).toReal ≤ stieltjesGenInv ν ξ`. -/
theorem sub_measure_univ_le_stieltjesGenInv (ξ : ℝ) :
    ξ - (ν univ).toReal ≤ stieltjesGenInv ν ξ := by
  rw [le_stieltjesGenInv_iff]
  have hle : (ν (Iio (ξ - (ν univ).toReal))).toReal ≤ (ν univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top ν univ) (measure_mono (subset_univ _))
  linarith

/-- Upper bound `stieltjesGenInv ν ξ ≤ ξ`. -/
theorem stieltjesGenInv_le (ξ : ℝ) : stieltjesGenInv ν ξ ≤ ξ := by
  rw [stieltjesGenInv_le_iff]
  linarith [ENNReal.toReal_nonneg (a := ν (Iic ξ))]

/-- Nonnegativity `0 ≤ stieltjesDefect ν ξ`. -/
theorem nonneg_stieltjesDefect (ξ : ℝ) : 0 ≤ stieltjesDefect ν ξ := by
  rw [stieltjesDefect_def, sub_nonneg]
  exact stieltjesGenInv_le ξ

/-- Upper bound `stieltjesDefect ν ξ ≤ (ν Set.univ).toReal`. -/
theorem stieltjesDefect_le_measure_univ (ξ : ℝ) :
    stieltjesDefect ν ξ ≤ (ν univ).toReal := by
  rw [stieltjesDefect_def]
  linarith [sub_measure_univ_le_stieltjesGenInv (ν := ν) ξ]

private lemma stieltjesGenInv_sub_le_of_le {ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ≤ ξ₂) :
    stieltjesGenInv ν ξ₂ - stieltjesGenInv ν ξ₁ ≤ ξ₂ - ξ₁ := by
  have h2 : stieltjesGenInv ν ξ₂ ≤ stieltjesGenInv ν ξ₁ + (ξ₂ - ξ₁) := by
    rw [stieltjesGenInv_le_iff]
    have hle : (ν (Iic (stieltjesGenInv ν ξ₁))).toReal ≤
        (ν (Iic (stieltjesGenInv ν ξ₁ + (ξ₂ - ξ₁)))).toReal :=
      ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Iic_subset_Iic.mpr (by linarith)))
    linarith [le_stieltjesGenInv_add_measure_Iic (ν := ν) ξ₁]
  linarith

/-- `stieltjesGenInv ν` is monotone on `ℝ`. -/
theorem monotone_stieltjesGenInv : Monotone (stieltjesGenInv ν) := by
  intro ξ₁ ξ₂ hξ
  rw [le_stieltjesGenInv_iff]
  exact (stieltjesGenInv_add_measure_Iio_le (ν := ν) ξ₁).trans hξ

/-- `stieltjesDefect ν` is monotone on `ℝ`. -/
theorem monotone_stieltjesDefect : Monotone (stieltjesDefect ν) := by
  intro ξ₁ ξ₂ hξ
  rw [stieltjesDefect_def, stieltjesDefect_def]
  linarith [stieltjesGenInv_sub_le_of_le (ν := ν) hξ]

/-- `stieltjesGenInv ν` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_stieltjesGenInv : LipschitzWith 1 (stieltjesGenInv ν) := by
  refine LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total ξ₁ ξ₂ with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (monotone_stieltjesGenInv (ν := ν) h)),
      abs_of_nonpos (sub_nonpos.mpr h), neg_sub, neg_sub]
    exact stieltjesGenInv_sub_le_of_le h
  · rw [abs_of_nonneg (sub_nonneg.mpr (monotone_stieltjesGenInv (ν := ν) h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact stieltjesGenInv_sub_le_of_le h

/-- `stieltjesDefect ν` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_stieltjesDefect : LipschitzWith 1 (stieltjesDefect ν) := by
  refine LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total ξ₁ ξ₂ with h | h
  · have hmono : stieltjesGenInv ν ξ₁ ≤ stieltjesGenInv ν ξ₂ := monotone_stieltjesGenInv h
    rw [abs_of_nonpos (sub_nonpos.mpr (monotone_stieltjesDefect (ν := ν) h)),
      abs_of_nonpos (sub_nonpos.mpr h), neg_sub, neg_sub, stieltjesDefect_def, stieltjesDefect_def]
    linarith
  · have hmono : stieltjesGenInv ν ξ₂ ≤ stieltjesGenInv ν ξ₁ := monotone_stieltjesGenInv h
    rw [abs_of_nonneg (sub_nonneg.mpr (monotone_stieltjesDefect (ν := ν) h)),
      abs_of_nonneg (sub_nonneg.mpr h), stieltjesDefect_def, stieltjesDefect_def]
    linarith

/-- `stieltjesGenInv ν` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_stieltjesGenInv : Continuous (stieltjesGenInv ν) :=
  (lipschitzWith_stieltjesGenInv (ν := ν)).continuous

/-- `stieltjesGenInv ν` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_stieltjesGenInv : Measurable (stieltjesGenInv ν) :=
  (continuous_stieltjesGenInv (ν := ν)).measurable

/-- `stieltjesDefect ν` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_stieltjesDefect : Continuous (stieltjesDefect ν) :=
  (lipschitzWith_stieltjesDefect (ν := ν)).continuous

/-- `stieltjesDefect ν` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_stieltjesDefect : Measurable (stieltjesDefect ν) :=
  (continuous_stieltjesDefect (ν := ν)).measurable

/-- Monotonicity congruence lemma for `stieltjesGenInv ν`. -/
@[gcongr]
theorem stieltjesGenInv_le_stieltjesGenInv {ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ≤ ξ₂) :
    stieltjesGenInv ν ξ₁ ≤ stieltjesGenInv ν ξ₂ :=
  monotone_stieltjesGenInv hξ

/-- Monotonicity congruence lemma for `stieltjesDefect ν`. -/
@[gcongr]
theorem stieltjesDefect_le_stieltjesDefect {ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ≤ ξ₂) :
    stieltjesDefect ν ξ₁ ≤ stieltjesDefect ν ξ₂ :=
  monotone_stieltjesDefect hξ

private lemma measure_Iio_sub_univ_le_stieltjesDefect (ξ : ℝ) :
    (ν (Iio (ξ - (ν univ).toReal))).toReal ≤ stieltjesDefect ν ξ :=
  (ENNReal.toReal_mono (measure_ne_top ν _)
    (measure_mono (Iio_subset_Iio (sub_measure_univ_le_stieltjesGenInv ξ)))).trans
    (measure_Iio_stieltjesGenInv_le_stieltjesDefect ξ)

private lemma stieltjesDefect_le_measure_Iic (ξ : ℝ) :
    stieltjesDefect ν ξ ≤ (ν (Iic ξ)).toReal :=
  (stieltjesDefect_le_measure_Iic_stieltjesGenInv ξ).trans
    (ENNReal.toReal_mono (measure_ne_top ν _)
      (measure_mono (Iic_subset_Iic.mpr (stieltjesGenInv_le ξ))))

/-- As `ξ → -∞`, `stieltjesDefect ν ξ → 0`. -/
theorem tendsto_stieltjesDefect_atBot :
    Tendsto (stieltjesDefect ν) atBot (𝓝 0) := by
  have hinter : ⋂ n : ℕ, Iic (-(n : ℝ)) = ∅ := by
    ext x
    simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false, not_forall, not_le]
    obtain ⟨n, hn⟩ := exists_nat_gt (-x)
    exact ⟨n, by linarith⟩
  have hlim_nat : Tendsto (fun n : ℕ ↦ ν (Iic (-(n : ℝ)))) atTop (𝓝 0) := by
    rw [← measure_empty (μ := ν), ← hinter]
    exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
      (fun _ _ hmn ↦ Iic_subset_Iic.mpr (by gcongr)) ⟨0, measure_ne_top ν _⟩
  have hlim_real : Tendsto (fun n : ℕ ↦ (ν (Iic (-(n : ℝ)))).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim_nat
  have hlim_Iic : Tendsto (fun ξ : ℝ ↦ (ν (Iic ξ)).toReal) atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_real) ε hε
    refine mem_atBot_sets.mpr ⟨-(N : ℝ), fun ξ hξ ↦ ?_⟩
    have hnn : 0 ≤ (ν (Iic ξ)).toReal := ENNReal.toReal_nonneg
    have hle : (ν (Iic ξ)).toReal ≤ (ν (Iic (-(N : ℝ)))).toReal :=
      ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Iic_subset_Iic.mpr hξ))
    have hN' := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hN'
    change dist (ν (Iic ξ)).toReal 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact hle.trans_lt hN'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_Iic
    nonneg_stieltjesDefect stieltjesDefect_le_measure_Iic

/-- As `ξ → +∞`, `stieltjesDefect ν ξ → (ν Set.univ).toReal`. -/
theorem tendsto_stieltjesDefect_atTop :
    Tendsto (stieltjesDefect ν) atTop (𝓝 (ν univ).toReal) := by
  have hsub1 : Tendsto (fun y : ℝ ↦ y - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-1 : ℝ) (tendsto_id (α := ℝ))
  have hIic : Tendsto (fun y : ℝ ↦ ν (Iic (y - 1))) atTop (𝓝 (ν univ)) :=
    (tendsto_measure_Iic_atTop ν).comp hsub1
  have hIio : Tendsto (fun y : ℝ ↦ ν (Iio y)) atTop (𝓝 (ν univ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hIic tendsto_const_nhds
      (fun y ↦ measure_mono (Iic_subset_Iio.mpr (sub_one_lt y)))
      (fun y ↦ measure_mono (subset_univ _))
  have hsubM : Tendsto (fun ξ : ℝ ↦ ξ - (ν univ).toReal) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-(ν univ).toReal) (tendsto_id (α := ℝ))
  have hlow : Tendsto (fun ξ : ℝ ↦ (ν (Iio (ξ - (ν univ).toReal))).toReal)
      atTop (𝓝 (ν univ).toReal) :=
    ((ENNReal.tendsto_toReal (measure_ne_top ν univ)).comp hIio).comp hsubM
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    measure_Iio_sub_univ_le_stieltjesDefect stieltjesDefect_le_measure_univ

/-- For Lebesgue-almost every `ξ : ℝ`,
`deriv (stieltjesGenInv ν) ξ + deriv (stieltjesDefect ν) ξ = 1`
and both derivatives lie in `[0, 1]`. -/
theorem ae_deriv_stieltjesGenInv_add_stieltjesDefect :
    ∀ᵐ ξ ∂volume, deriv (stieltjesGenInv ν) ξ + deriv (stieltjesDefect ν) ξ = 1 ∧
      0 ≤ deriv (stieltjesGenInv ν) ξ ∧ deriv (stieltjesGenInv ν) ξ ≤ 1 ∧
      0 ≤ deriv (stieltjesDefect ν) ξ ∧ deriv (stieltjesDefect ν) ξ ≤ 1 := by
  filter_upwards [(monotone_stieltjesGenInv (ν := ν)).ae_differentiableAt] with ξ hξ
  have hsub : HasDerivAt (stieltjesDefect ν) (1 - deriv (stieltjesGenInv ν) ξ) ξ :=
    (hasDerivAt_id ξ).sub hξ.hasDerivAt
  have hd : deriv (stieltjesDefect ν) ξ = 1 - deriv (stieltjesGenInv ν) ξ := hsub.deriv
  have h1 : 0 ≤ deriv (stieltjesGenInv ν) ξ := (monotone_stieltjesGenInv (ν := ν)).deriv_nonneg
  have h2 : 0 ≤ deriv (stieltjesDefect ν) ξ := (monotone_stieltjesDefect (ν := ν)).deriv_nonneg
  refine ⟨by linarith, h1, by linarith, h2, by linarith⟩

/-! ### Lebesgue--Stieltjes pushforward and change-of-variables identities -/

private lemma preimage_stieltjesGenInv_Ioc (a b : ℝ) :
    stieltjesGenInv ν ⁻¹' Ioc a b =
      Ioc (a + (ν (Iic a)).toReal) (b + (ν (Iic b)).toReal) := by
  ext ξ
  simp only [mem_preimage, mem_Ioc, stieltjesGenInv_le_iff,
    ← not_le (a := stieltjesGenInv ν ξ), not_le]

/-- Pushing Lebesgue measure forward along `stieltjesGenInv ν` yields `volume + ν`. -/
theorem map_stieltjesGenInv_volume :
    Measure.map (stieltjesGenInv ν) volume = volume + ν := by
  have hloc : IsLocallyFiniteMeasure (volume + ν) := by
    refine ⟨fun x ↦ ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
    rw [add_apply, Real.volume_Ioo]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, measure_lt_top ν _⟩
  refine (Measure.ext_of_Ioc (volume + ν) (Measure.map (stieltjesGenInv ν) volume) ?_).symm
  intro a b hab
  rw [Measure.map_apply (measurable_stieltjesGenInv (ν := ν)) measurableSet_Ioc,
    preimage_stieltjesGenInv_Ioc, Real.volume_Ioc, add_apply, Real.volume_Ioc]
  have hmono : (ν (Iic a)).toReal ≤ (ν (Iic b)).toReal :=
    ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Iic_subset_Iic.mpr hab.le))
  have hdiff : (ν (Iic b)).toReal - (ν (Iic a)).toReal = (ν (Ioc a b)).toReal := by
    rw [← Iic_sdiff_Iic, measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic
      (measure_ne_top ν _), ENNReal.toReal_sub_of_le (measure_mono (Iic_subset_Iic.mpr hab.le))
      (measure_ne_top ν _)]
  have hadd : b + (ν (Iic b)).toReal - (a + (ν (Iic a)).toReal) =
      (b - a) + ((ν (Iic b)).toReal - (ν (Iic a)).toReal) := by ring
  rw [hadd, ENNReal.ofReal_add (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hmono), hdiff,
    ENNReal.ofReal_toReal (measure_ne_top ν _)]

/-- Pushing `volume` weighted by `ENNReal.ofReal (deriv (stieltjesGenInv ν) ξ)` forward along
`stieltjesGenInv ν` recovers `volume`. -/
theorem map_stieltjesGenInv_withDensity_deriv_genInv :
    Measure.map (stieltjesGenInv ν)
      (volume.withDensity fun ξ ↦ ENNReal.ofReal (deriv (stieltjesGenInv ν) ξ)) = volume := by
  refine (Measure.ext_of_Ioc volume _ ?_).symm
  intro a b hab
  let H := stieltjesGenInv ν
  have hH_meas : Measurable H := measurable_stieltjesGenInv (ν := ν)
  rw [Measure.map_apply hH_meas measurableSet_Ioc,
    withDensity_apply _ (hH_meas measurableSet_Ioc), preimage_stieltjesGenInv_Ioc]
  set a' := a + (ν (Iic a)).toReal
  set b' := b + (ν (Iic b)).toReal
  have ha'b' : a' ≤ b' := add_le_add hab.le
    (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Iic_subset_Iic.mpr hab.le)))
  have hAC : AbsolutelyContinuousOnInterval H a' b' :=
    (lipschitzWith_stieltjesGenInv (ν := ν)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hint_on : IntegrableOn (deriv H) (Ioc a' b') volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha'b').mp hAC.intervalIntegrable_deriv
  have hftc : ∫ ξ in Ioc a' b', deriv H ξ = b - a := by
    rw [← intervalIntegral.integral_of_le ha'b', hAC.integral_deriv_eq_sub]
    simp [H, a', b']
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on
    (ae_of_all _ fun _ ↦ (monotone_stieltjesGenInv (ν := ν)).deriv_nonneg), hftc, Real.volume_Ioc]

/-- Pushing `volume` weighted by `ENNReal.ofReal (deriv (stieltjesDefect ν) ξ)` forward along
`stieltjesGenInv ν` recovers `ν`. -/
theorem map_stieltjesGenInv_withDensity_deriv_defect :
    Measure.map (stieltjesGenInv ν)
      (volume.withDensity fun ξ ↦ ENNReal.ofReal (deriv (stieltjesDefect ν) ξ)) = ν := by
  let H := stieltjesGenInv ν
  let D := stieltjesDefect ν
  let g₁ : ℝ → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal (deriv H ξ)
  let g₂ : ℝ → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal (deriv D ξ)
  have hg₁ : Measurable g₁ := (measurable_deriv H).ennreal_ofReal
  have hH_meas : Measurable H := measurable_stieltjesGenInv (ν := ν)
  have hsum_ae : g₁ + g₂ =ᵐ[volume] 1 := by
    filter_upwards [ae_deriv_stieltjesGenInv_add_stieltjesDefect (ν := ν)]
      with ξ ⟨hadd, h1, _, h2, _⟩
    change ENNReal.ofReal (deriv H ξ) + ENNReal.ofReal (deriv D ξ) = 1
    rw [← ENNReal.ofReal_add h1 h2, hadd, ENNReal.ofReal_one]
  have hwd_sum : volume.withDensity g₁ + volume.withDensity g₂ = volume := by
    rw [← withDensity_add_left hg₁, withDensity_congr_ae hsum_ae, withDensity_one]
  have hmap_sum : Measure.map H (volume.withDensity g₁) + Measure.map H (volume.withDensity g₂) =
      volume + ν := by
    rw [← Measure.map_add (volume.withDensity g₁) (volume.withDensity g₂) hH_meas, hwd_sum,
      map_stieltjesGenInv_volume]
  rw [map_stieltjesGenInv_withDensity_deriv_genInv] at hmap_sum
  refine (Measure.ext_of_Ioc ν (Measure.map H (volume.withDensity g₂)) fun a b _ ↦ ?_).symm
  have happ := congrArg (fun μ : Measure ℝ ↦ μ (Ioc a b)) hmap_sum
  simp only [add_apply] at happ
  exact WithTop.add_left_cancel (x := volume (Ioc a b))
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) happ.symm

section ChangeOfVariables

private def stieltjesAtomSet (ν : Measure ℝ) : Set ℝ := {x : ℝ | 0 < ν {x}}

private lemma countable_stieltjesAtomSet :
    (stieltjesAtomSet ν).Countable :=
  Measure.countable_meas_pos_of_disjoint_iUnion (fun x ↦ measurableSet_singleton x)
    (fun _ _ hxy ↦ disjoint_singleton.mpr hxy)

private noncomputable def stieltjesNonAtomEquiv :
    (stieltjesGenInv ν ⁻¹' (stieltjesAtomSet ν)ᶜ) ≃ᵐ ((stieltjesAtomSet ν)ᶜ : Set ℝ) where
  toFun ξ := ⟨stieltjesGenInv ν ξ, ξ.2⟩
  invFun x := ⟨x.1 + (ν (Iic x.1)).toReal, by
    rw [mem_preimage, stieltjesGenInv_add_measure_Iic]
    exact x.2⟩
  left_inv ξ := by
    ext
    change stieltjesGenInv ν ↑ξ + (ν (Iic (stieltjesGenInv ν ↑ξ))).toReal = ↑ξ
    have hnot : ¬ (0 < ν {stieltjesGenInv ν ↑ξ}) := ξ.2
    have hzero : ν {stieltjesGenInv ν ↑ξ} = 0 := le_antisymm (not_lt.mp hnot) bot_le
    have hIic : ν (Iic (stieltjesGenInv ν ↑ξ)) = ν (Iio (stieltjesGenInv ν ↑ξ)) := by
      rw [← Iio_union_right,
        measure_union (disjoint_singleton_right.mpr (lt_irrefl _)) (measurableSet_singleton _),
        hzero, add_zero]
    refine le_antisymm ?_ ?_
    · rw [hIic]
      exact stieltjesGenInv_add_measure_Iio_le (ν := ν) ↑ξ
    · exact le_stieltjesGenInv_add_measure_Iic (ν := ν) ↑ξ
  right_inv x := by
    ext
    exact stieltjesGenInv_add_measure_Iic x.1
  measurable_toFun :=
    ((measurable_stieltjesGenInv (ν := ν)).comp measurable_subtype_coe).subtype_mk
  measurable_invFun := by
    have hmono : Monotone fun x : ℝ ↦ x + (ν (Iic x)).toReal := fun x y hxy ↦
      add_le_add hxy
        (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Iic_subset_Iic.mpr hxy)))
    exact (hmono.measurable.comp measurable_subtype_coe).subtype_mk

private lemma map_stieltjesNonAtomEquiv
    (μ : Measure ℝ) (hmap : Measure.map (stieltjesGenInv ν) μ = ν) :
    Measure.map (stieltjesNonAtomEquiv (ν := ν)) (μ.comap Subtype.val) = ν.comap Subtype.val := by
  have hE : MeasurableSet (stieltjesAtomSet ν) :=
    (countable_stieltjesAtomSet (ν := ν)).measurableSet
  have hV : MeasurableSet (stieltjesAtomSet ν)ᶜ := hE.compl
  have hU : MeasurableSet (stieltjesGenInv ν ⁻¹' (stieltjesAtomSet ν)ᶜ) :=
    measurable_stieltjesGenInv (ν := ν) hV
  ext s hs
  have hs' : MeasurableSet (Subtype.val '' s) :=
    (MeasurableEmbedding.subtype_coe hV).measurableSet_image.mpr hs
  have hpre : stieltjesNonAtomEquiv (ν := ν) ⁻¹' s =
      Subtype.val ⁻¹' (stieltjesGenInv ν ⁻¹' (Subtype.val '' s)) := by
    ext ⟨ξ, hξ⟩
    simp only [mem_preimage, stieltjesNonAtomEquiv, mem_image, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun h ↦ ⟨hξ, h⟩, fun ⟨_, h⟩ ↦ h⟩
  rw [Measure.map_apply (stieltjesNonAtomEquiv (ν := ν)).measurable hs, hpre,
    (MeasurableEmbedding.subtype_coe hU).comap_apply,
    (MeasurableEmbedding.subtype_coe hV).comap_apply,
    Set.image_preimage_eq_inter_range, Subtype.range_coe_subtype]
  change μ (stieltjesGenInv ν ⁻¹' (Subtype.val '' s) ∩
      (stieltjesGenInv ν ⁻¹' (stieltjesAtomSet ν)ᶜ)) = ν (Subtype.val '' s)
  have hinter : stieltjesGenInv ν ⁻¹' (Subtype.val '' s) ∩
      (stieltjesGenInv ν ⁻¹' (stieltjesAtomSet ν)ᶜ) =
      stieltjesGenInv ν ⁻¹' (Subtype.val '' s) := by
    rw [← preimage_inter, inter_eq_left.mpr]
    rintro x ⟨y, _, rfl⟩
    exact y.2
  have hmap_app : Measure.map (stieltjesGenInv ν) μ (Subtype.val '' s) =
      μ (stieltjesGenInv ν ⁻¹' (Subtype.val '' s)) :=
    Measure.map_apply (measurable_stieltjesGenInv (ν := ν)) hs'
  rw [hinter, ← hmap_app, hmap]

private lemma lintegral_stieltjesGenInv_of_map_eq
    (μ : Measure ℝ) (hmap : Measure.map (stieltjesGenInv ν) μ = ν) (f : ℝ → ℝ≥0∞) :
    ∫⁻ ξ, f (stieltjesGenInv ν ξ) ∂μ = ∫⁻ x, f x ∂ν := by
  let H := stieltjesGenInv ν
  change ∫⁻ ξ, f (H ξ) ∂μ = ∫⁻ x, f x ∂ν
  have hH_meas : Measurable H := measurable_stieltjesGenInv (ν := ν)
  have hE : MeasurableSet (stieltjesAtomSet ν) :=
    (countable_stieltjesAtomSet (ν := ν)).measurableSet
  have hV : MeasurableSet (stieltjesAtomSet ν)ᶜ := hE.compl
  have hU : MeasurableSet (H ⁻¹' (stieltjesAtomSet ν)ᶜ) := hH_meas hV
  -- Step 1: match integrals on the atomless locus via `stieltjesNonAtomEquiv`.
  have hU_eq : ∫⁻ ξ in H ⁻¹' (stieltjesAtomSet ν)ᶜ, f (H ξ) ∂μ =
      ∫⁻ x in (stieltjesAtomSet ν)ᶜ, f x ∂ν := by
    rw [← lintegral_subtype_comap hU, ← lintegral_subtype_comap hV,
      ← map_stieltjesNonAtomEquiv (ν := ν) μ hmap,
      (stieltjesNonAtomEquiv (ν := ν)).measurableEmbedding.lintegral_map]
    rfl
  -- Step 2: match integrals over the countable atomic fibers `H ⁻¹' {x}` for `x ∈ stieltjesAtomSet
  -- ν`.
  have hUc_eq : ∫⁻ ξ in (H ⁻¹' (stieltjesAtomSet ν)ᶜ)ᶜ, f (H ξ) ∂μ =
      ∫⁻ x in stieltjesAtomSet ν, f x ∂ν := by
    have hpre_eq : (H ⁻¹' (stieltjesAtomSet ν)ᶜ)ᶜ = ⋃ x : stieltjesAtomSet ν, H ⁻¹' {x.1} := by
      ext ξ
      simp
    have hE_eq : stieltjesAtomSet ν = ⋃ x : stieltjesAtomSet ν, ({x.1} : Set ℝ) := by
      ext x
      simp
    have hdisj₁ : Pairwise fun x y : stieltjesAtomSet ν ↦
        Disjoint (H ⁻¹' {x.1}) (H ⁻¹' {y.1}) :=
      fun x y hxy ↦ (disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hxy)).preimage H
    have hdisj₂ : Pairwise fun x y : stieltjesAtomSet ν ↦
        Disjoint ({x.1} : Set ℝ) {y.1} :=
      fun x y hxy ↦ disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hxy)
    have : Countable (stieltjesAtomSet ν) := (countable_stieltjesAtomSet (ν := ν)).to_subtype
    rw [hpre_eq, Measure.restrict_iUnion hdisj₁ (fun x ↦ hH_meas (measurableSet_singleton x.1)),
      lintegral_sum_measure]
    conv_rhs => rw [hE_eq]
    rw [Measure.restrict_iUnion hdisj₂ (fun x ↦ measurableSet_singleton x.1),
      lintegral_sum_measure]
    refine tsum_congr fun x ↦ ?_
    have hcongr : EqOn (fun ξ ↦ f (H ξ)) (fun _ ↦ f x.1) (H ⁻¹' {x.1}) :=
      fun ξ hξ ↦ congrArg f (mem_singleton_iff.mp hξ)
    have hmap_pt : Measure.map H μ {x.1} = μ (H ⁻¹' {x.1}) :=
      Measure.map_apply hH_meas (measurableSet_singleton x.1)
    rw [setLIntegral_congr_fun (hH_meas (measurableSet_singleton x.1)) hcongr,
      setLIntegral_const, Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
      mul_comm, ← hmap_pt, hmap, smul_eq_mul, mul_comm]
  -- Step 3: combine the atomless and atomic contributions.
  rw [← lintegral_add_compl (μ := μ) (fun ξ ↦ f (H ξ)) hU, hU_eq, hUc_eq,
    ← lintegral_add_compl (μ := ν) f hE, add_comm]

/-- Extended-valued Lebesgue change-of-variables along `stieltjesGenInv ν` against
`ENNReal.ofReal (deriv (stieltjesDefect ν) ξ)`. -/
theorem lintegral_stieltjesGenInv_mul_deriv_defect (f : ℝ → ℝ≥0∞) :
    ∫⁻ ξ, f (stieltjesGenInv ν ξ) * ENNReal.ofReal (deriv (stieltjesDefect ν) ξ) =
      ∫⁻ x, f x ∂ν := by
  let g₂ : ℝ → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal (deriv (stieltjesDefect ν) ξ)
  have hg₂ : Measurable g₂ := (measurable_deriv (stieltjesDefect ν)).ennreal_ofReal
  have hlt : ∀ᵐ ξ ∂volume, g₂ ξ < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hmul : (fun ξ ↦ f (stieltjesGenInv ν ξ) * ENNReal.ofReal (deriv (stieltjesDefect ν) ξ)) =
      fun ξ ↦ (g₂ * fun ξ ↦ f (stieltjesGenInv ν ξ)) ξ :=
    funext fun ξ ↦ mul_comm _ _
  rw [hmul, ← lintegral_withDensity_eq_lintegral_mul_non_measurable volume hg₂ hlt
    (fun ξ ↦ f (stieltjesGenInv ν ξ))]
  exact lintegral_stieltjesGenInv_of_map_eq (ν := ν) _
    map_stieltjesGenInv_withDensity_deriv_defect f

private lemma aestronglyMeasurable_comp_stieltjesGenInv_iff {F : Type*}
    [NormedAddCommGroup F] (μ : Measure ℝ)
    (hmap : Measure.map (stieltjesGenInv ν) μ = ν) (f : ℝ → F) :
    AEStronglyMeasurable (fun ξ ↦ f (stieltjesGenInv ν ξ)) μ ↔ AEStronglyMeasurable f ν := by
  let H := stieltjesGenInv ν
  have hH_meas : Measurable H := measurable_stieltjesGenInv (ν := ν)
  constructor
  · intro hfH
    have hE : MeasurableSet (stieltjesAtomSet ν) :=
      (countable_stieltjesAtomSet (ν := ν)).measurableSet
    have hV : MeasurableSet (stieltjesAtomSet ν)ᶜ := hE.compl
    have hU : MeasurableSet (H ⁻¹' (stieltjesAtomSet ν)ᶜ) := hH_meas hV
    have hV_aem : AEStronglyMeasurable f (ν.restrict (stieltjesAtomSet ν)ᶜ) := by
      rw [← map_comap_subtype_coe hV,
        (MeasurableEmbedding.subtype_coe hV).aestronglyMeasurable_map_iff,
        ← map_stieltjesNonAtomEquiv (ν := ν) μ hmap,
        (stieltjesNonAtomEquiv (ν := ν)).measurableEmbedding.aestronglyMeasurable_map_iff]
      change AEStronglyMeasurable ((fun ξ ↦ f (H ξ)) ∘ Subtype.val) (Measure.comap Subtype.val μ)
      rw [← (MeasurableEmbedding.subtype_coe hU).aestronglyMeasurable_map_iff,
        map_comap_subtype_coe hU]
      exact hfH.restrict
    have hE_aem : AEStronglyMeasurable f (ν.restrict (stieltjesAtomSet ν)) := by
      rw [← map_comap_subtype_coe hE,
        (MeasurableEmbedding.subtype_coe hE).aestronglyMeasurable_map_iff]
      have : Countable (stieltjesAtomSet ν) := (countable_stieltjesAtomSet (ν := ν)).to_subtype
      exact AEStronglyMeasurable.of_discrete
    rw [← Measure.restrict_add_restrict_compl (μ := ν) hE, aestronglyMeasurable_add_measure_iff]
    exact ⟨hE_aem, hV_aem⟩
  · intro hf
    rw [← hmap] at hf
    exact hf.comp_measurable hH_meas

/-- Bochner integral change-of-variables along `stieltjesGenInv ν` against
`deriv (stieltjesDefect ν) ξ`. -/
theorem integral_stieltjesGenInv_mul_deriv_defect {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) :
    ∫ ξ, deriv (stieltjesDefect ν) ξ • f (stieltjesGenInv ν ξ) = ∫ x, f x ∂ν := by
  let H := stieltjesGenInv ν
  let D := stieltjesDefect ν
  let g₂ : ℝ → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal (deriv D ξ)
  let μ : Measure ℝ := volume.withDensity g₂
  have hg₂ : Measurable g₂ := (measurable_deriv D).ennreal_ofReal
  have hlt : ∀ᵐ ξ ∂volume, g₂ ξ < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hmap : Measure.map H μ = ν := map_stieltjesGenInv_withDensity_deriv_defect
  -- Step 1: rewrite the Bochner integrand against the weighted measure `volume.withDensity g₂`.
  have hae_smul : (fun ξ ↦ deriv D ξ • f (H ξ)) =ᵐ[volume]
      fun ξ ↦ (g₂ ξ).toReal • f (H ξ) := by
    filter_upwards [ae_deriv_stieltjesGenInv_add_stieltjesDefect (ν := ν)]
      with ξ ⟨_, _, _, h2, _⟩
    dsimp only [g₂, D, H]
    rw [ENNReal.toReal_ofReal h2]
  rw [integral_congr_ae hae_smul, ← integral_withDensity_eq_integral_toReal_smul hg₂ hlt]
  -- Step 2: handle measurable vs. non-a.e.-strongly-measurable `f` symmetrically.
  by_cases hf : AEStronglyMeasurable f ν
  · have hH_aem : AEMeasurable H μ := (measurable_stieltjesGenInv (ν := ν)).aemeasurable
    rw [← hmap, integral_map hH_aem (hmap ▸ hf)]
  · have hfH : ¬ AEStronglyMeasurable (fun ξ ↦ f (H ξ)) μ :=
      fun h ↦ hf ((aestronglyMeasurable_comp_stieltjesGenInv_iff (ν := ν) μ hmap f).mp h)
    rw [integral_non_aestronglyMeasurable hf, integral_non_aestronglyMeasurable hfH]

/-- Real-valued scalar-multiplication change-of-variables along `stieltjesGenInv ν` against
`deriv (stieltjesDefect ν) ξ`. -/
theorem integral_stieltjesGenInv_mul_deriv_defect_real (f : ℝ → ℝ) :
    ∫ ξ, f (stieltjesGenInv ν ξ) * deriv (stieltjesDefect ν) ξ = ∫ x, f x ∂ν := by
  simpa only [smul_eq_mul, mul_comm] using integral_stieltjesGenInv_mul_deriv_defect (ν := ν) f

end ChangeOfVariables

/-! ### Tail $L^2$-integrability equivalences -/

section TailLp

private lemma memLp_restrict_union_of_memLp {f : ℝ → ℝ} {p : ℝ≥0∞} {s t : Set ℝ}
    (hs : MemLp f p (volume.restrict s)) (ht : MemLp f p (volume.restrict t)) :
    MemLp f p (volume.restrict (s ∪ t)) :=
  (memLp_add_measure.mpr ⟨hs, ht⟩).mono_measure (Measure.restrict_union_le s t)

private lemma memLp_sub_right_iff {f : ℝ → ℝ} {p : ℝ≥0∞} (c : ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    MemLp (fun ξ ↦ f (ξ - c)) p (volume.restrict s) ↔
      MemLp f p (volume.restrict ((fun x ↦ x + c) ⁻¹' s)) := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight (-c)
  have he_mp : MeasurePreserving e volume volume := measurePreserving_add_right volume (-c)
  have hs' : MeasurableSet ((fun x ↦ x + c) ⁻¹' s) :=
    (measurable_id.add_const c) hs
  have hmap : Measure.map e (volume.restrict s) =
      volume.restrict ((fun x ↦ x + c) ⁻¹' s) := by
    ext t ht
    rw [Measure.map_apply e.measurable ht, Measure.restrict_apply (e.measurable ht),
      Measure.restrict_apply ht, ← he_mp.measure_preimage (ht.inter hs').nullMeasurableSet]
    congr 1
    ext x
    simp [e]
  have haem : AEStronglyMeasurable f (Measure.map e (volume.restrict s)) ↔
      AEStronglyMeasurable (fun ξ ↦ f (ξ - c)) (volume.restrict s) := by
    rw [e.measurableEmbedding.aestronglyMeasurable_map_iff]
    simp [e, Function.comp_def, sub_eq_add_neg]
  by_cases hf : AEStronglyMeasurable (fun ξ ↦ f (ξ - c)) (volume.restrict s)
  · have hf' : AEStronglyMeasurable f (Measure.map e (volume.restrict s)) := haem.mpr hf
    rw [← hmap, memLp_map_measure_iff hf' e.measurable.aemeasurable]
    simp [e, Function.comp_def, sub_eq_add_neg]
  · have hf' : ¬ AEStronglyMeasurable f (volume.restrict ((fun x ↦ x + c) ⁻¹' s)) :=
      fun h ↦ hf (haem.mp (hmap ▸ h))
    exact iff_of_false (fun h ↦ hf h.aestronglyMeasurable) (fun h ↦ hf' h.aestronglyMeasurable)

private lemma ae_measure_singleton_eq_zero : ∀ᵐ x ∂volume, ν {x} = 0 := by
  have hnull : volume (stieltjesAtomSet ν) = 0 :=
    (countable_stieltjesAtomSet (ν := ν)).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
  exact le_antisymm (not_lt.mp hx) bot_le

private lemma measure_toReal_le_univ (s : Set ℝ) : (ν s).toReal ≤ (ν univ).toReal :=
  ENNReal.toReal_mono (measure_ne_top ν univ) (measure_mono (subset_univ s))

private lemma memLp_bounded_on_finite_set {g : ℝ → ℝ} (hg_meas : Measurable g) (M : ℝ)
    (hg_bound : ∀ x, ‖g x‖ ≤ M) {s : Set ℝ} (hs : volume s < ∞) :
    MemLp g 2 (volume.restrict s) := by
  have : IsFiniteMeasure (volume.restrict s) := ⟨by simp [hs]⟩
  exact MemLp.of_bound hg_meas.aestronglyMeasurable M (ae_of_all _ hg_bound)

/-- Left-tail $L^2$-integrability equivalence: `stieltjesDefect ν` lies in
`L²(volume.restrict (Set.Iio 0))` if and only if `x ↦ (ν (Set.Iio x)).toReal` does. -/
theorem memLp_stieltjesDefect_Iio_iff :
    MemLp (stieltjesDefect ν) 2 (volume.restrict (Iio 0)) ↔
      MemLp (fun x ↦ (ν (Iio x)).toReal) 2 (volume.restrict (Iio 0)) := by
  set M := (ν univ).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hmono_minus : Monotone fun x ↦ (ν (Iio x)).toReal := fun x y hxy ↦
    ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Iio_subset_Iio hxy))
  -- Step 1: equate `ν (Iio x)` and `ν (Iic x)` Lebesgue-a.e. since atoms are countable.
  have hae_eq : (fun x ↦ (ν (Iio x)).toReal) =ᵐ[volume] fun x ↦ (ν (Iic x)).toReal := by
    filter_upwards [ae_measure_singleton_eq_zero (ν := ν)] with x hzero
    rw [← Iio_union_right,
      measure_union (disjoint_singleton_right.mpr (lt_irrefl x)) (measurableSet_singleton _),
      hzero, add_zero]
  have hae_iff : MemLp (fun x ↦ (ν (Iio x)).toReal) 2 (volume.restrict (Iio 0)) ↔
      MemLp (fun x ↦ (ν (Iic x)).toReal) 2 (volume.restrict (Iio 0)) :=
    memLp_congr_ae (ae_restrict_of_ae hae_eq)
  -- Step 2: transfer `L²` membership via `ν(Iio (ξ - M)) ≤ D_ν(ξ) ≤ ν(Iic ξ)` and translation.
  constructor
  · intro hD
    have hlow : MemLp (fun ξ ↦ (ν (Iio (ξ - M))).toReal) 2 (volume.restrict (Iio 0)) := by
      refine hD.mono' (hmono_minus.measurable.comp (measurable_id.sub_const M)).aestronglyMeasurable
        (ae_of_all _ fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact measure_Iio_sub_univ_le_stieltjesDefect ξ
    rw [memLp_sub_right_iff (f := fun x ↦ (ν (Iio x)).toReal) M measurableSet_Iio] at hlow
    have hpre : (fun x ↦ x + M) ⁻¹' Iio 0 = Iio (-M) := by
      ext x
      simp only [mem_preimage, mem_Iio]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hpre] at hlow
    have hmid : MemLp (fun x ↦ (ν (Iio x)).toReal) 2 (volume.restrict (Ico (-M) 0)) :=
      memLp_bounded_on_finite_set hmono_minus.measurable M
        (fun x ↦ by
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
          exact measure_toReal_le_univ (ν := ν) (Iio x))
        (by simp [Real.volume_Ico])
    have hunion : Iio (-M) ∪ Ico (-M) 0 = Iio 0 := by
      ext x
      simp only [mem_union, mem_Iio, mem_Ico]
      constructor
      · rintro (h | ⟨_, h⟩)
        · linarith
        · exact h
      · intro hx
        rcases lt_or_ge x (-M) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, hx⟩
    rw [← hunion]
    exact memLp_restrict_union_of_memLp hlow hmid
  · intro hminus
    have hplus : MemLp (fun x ↦ (ν (Iic x)).toReal) 2 (volume.restrict (Iio 0)) :=
      hae_iff.mp hminus
    refine hplus.mono' (measurable_stieltjesDefect (ν := ν)).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (nonneg_stieltjesDefect (ν := ν) ξ)]
    exact stieltjesDefect_le_measure_Iic ξ

/-- Right-tail $L^2$-integrability equivalence: `ξ ↦ (ν Set.univ).toReal - stieltjesDefect ν ξ`
lies in `L²(volume.restrict (Set.Ioi 0))` if and only if `x ↦ (ν (Set.Ioi x)).toReal` does. -/
theorem memLp_sub_stieltjesDefect_Ioi_iff :
    MemLp (fun ξ ↦ (ν univ).toReal - stieltjesDefect ν ξ) 2 (volume.restrict (Ioi 0)) ↔
      MemLp (fun x ↦ (ν (Ioi x)).toReal) 2 (volume.restrict (Ioi 0)) := by
  set M := (ν univ).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hanti_minus : Antitone fun x ↦ (ν (Ioi x)).toReal := fun x y hxy ↦
    ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Ioi_subset_Ioi hxy))
  have hanti_plus : Antitone fun x ↦ (ν (Ici x)).toReal := fun x y hxy ↦
    ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Ici_subset_Ici.mpr hxy))
  -- Step 1: express right-tail masses as `M - ν(Iic x)` / `M - ν(Iio x)` and equate a.e.
  have hGminus_eq : ∀ x : ℝ, (ν (Ioi x)).toReal = M - (ν (Iic x)).toReal := fun x ↦ by
    have huniv : Iic x ∪ Ioi x = univ := Iic_union_Ioi
    have hsum : (ν (Iic x)).toReal + (ν (Ioi x)).toReal = M := by
      rw [← ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _),
        ← measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, huniv]
    linarith
  have hGplus_eq : ∀ x : ℝ, (ν (Ici x)).toReal = M - (ν (Iio x)).toReal := fun x ↦ by
    have huniv : Iio x ∪ Ici x = univ := Iio_union_Ici
    have hsum : (ν (Iio x)).toReal + (ν (Ici x)).toReal = M := by
      rw [← ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _),
        ← measure_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici, huniv]
    linarith
  have hae_eq : (fun x ↦ (ν (Ioi x)).toReal) =ᵐ[volume] fun x ↦ (ν (Ici x)).toReal := by
    filter_upwards [ae_measure_singleton_eq_zero (ν := ν)] with x hzero
    have hunion : {x} ∪ Ioi x = Ici x := by
      ext y
      simp [le_iff_lt_or_eq]
    rw [← hunion,
      measure_union (disjoint_singleton_left.mpr (lt_irrefl x)) measurableSet_Ioi,
      hzero, zero_add]
  have hae_iff : MemLp (fun x ↦ (ν (Ioi x)).toReal) 2 (volume.restrict (Ioi 0)) ↔
      MemLp (fun x ↦ (ν (Ici x)).toReal) 2 (volume.restrict (Ioi 0)) :=
    memLp_congr_ae (ae_restrict_of_ae hae_eq)
  have hmeas_sub : Measurable fun ξ ↦ M - stieltjesDefect ν ξ :=
    measurable_const.sub (measurable_stieltjesDefect (ν := ν))
  -- Step 2: transfer `L²` membership via `ν(Ioi ξ) ≤ M - D_ν(ξ) ≤ ν(Ici (ξ - M))` and translation.
  constructor
  · intro hsub
    refine hsub.mono' hanti_minus.measurable.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, hGminus_eq]
    linarith [stieltjesDefect_le_measure_Iic (ν := ν) ξ]
  · intro hminus
    have hplus : MemLp (fun x ↦ (ν (Ici x)).toReal) 2 (volume.restrict (Ioi 0)) :=
      hae_iff.mp hminus
    have hmid : MemLp (fun x ↦ (ν (Ici x)).toReal) 2 (volume.restrict (Ioc (-M) 0)) :=
      memLp_bounded_on_finite_set hanti_plus.measurable M
        (fun x ↦ by
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
          exact measure_toReal_le_univ (ν := ν) (Ici x))
        (by simp [Real.volume_Ioc])
    have hunion : Ioc (-M) 0 ∪ Ioi 0 = Ioi (-M) := by
      ext x
      simp only [mem_union, mem_Ioc, mem_Ioi]
      constructor
      · rintro (⟨h, _⟩ | h)
        · exact h
        · linarith
      · intro hx
        rcases le_or_gt x 0 with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr h
    have hgt : MemLp (fun x ↦ (ν (Ici x)).toReal) 2 (volume.restrict (Ioi (-M))) := by
      rw [← hunion]
      exact memLp_restrict_union_of_memLp hmid hplus
    have hpre : (fun x ↦ x + M) ⁻¹' Ioi 0 = Ioi (-M) := by
      ext x
      simp only [mem_preimage, mem_Ioi]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [← hpre, ← memLp_sub_right_iff (f := fun x ↦ (ν (Ici x)).toReal) M measurableSet_Ioi]
      at hgt
    refine hgt.mono' hmeas_sub.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    have hnn : 0 ≤ M - stieltjesDefect ν ξ := sub_nonneg.mpr (stieltjesDefect_le_measure_univ ξ)
    rw [Real.norm_of_nonneg hnn, hGplus_eq]
    linarith [measure_Iio_sub_univ_le_stieltjesDefect (ν := ν) ξ]

end TailLp

/-! ### Smooth compactly supported uniqueness for finite Borel measures on `ℝ` -/

section SmoothUniqueness

private noncomputable def bumpIoc (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 2) * (x - a) / (b - a)) *
    Real.smoothTransition (1 - ((n : ℝ) + 1) * (x - b))

private lemma contDiff_bumpIoc {a b : ℝ} (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (bumpIoc a b n) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ ↦ ((n : ℝ) + 2) * (x - a) / (b - a) :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const (b - a)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ ↦ 1 - ((n : ℝ) + 1) * (x - b) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_id.sub contDiff_const))
  exact (Real.smoothTransition.contDiff.comp h1).mul (Real.smoothTransition.contDiff.comp h2)

private lemma hasCompactSupport_bumpIoc {a b : ℝ} (hab : a < b) (n : ℕ) :
    HasCompactSupport (bumpIoc a b n) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b + 1)) ?_
  intro x hx
  rw [Function.mem_support] at hx
  refine ⟨?_, ?_⟩
  · by_contra! hxa
    have hle : ((n : ℝ) + 2) * (x - a) / (b - a) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hxa.le))
        (sub_pos.mpr hab).le
    simp [bumpIoc, Real.smoothTransition.zero_of_nonpos hle] at hx
  · by_contra! hxb
    have hge : 1 ≤ ((n : ℝ) + 1) * (x - b) := by nlinarith
    have hle : 1 - ((n : ℝ) + 1) * (x - b) ≤ 0 := sub_nonpos.mpr hge
    simp [bumpIoc, Real.smoothTransition.zero_of_nonpos hle] at hx

private lemma norm_bumpIoc_le_one (a b : ℝ) (n : ℕ) (x : ℝ) :
    ‖bumpIoc a b n x‖ ≤ 1 := by
  have h1 : 0 ≤ Real.smoothTransition (((n : ℝ) + 2) * (x - a) / (b - a)) :=
    Real.smoothTransition.nonneg _
  have h2 : Real.smoothTransition (((n : ℝ) + 2) * (x - a) / (b - a)) ≤ 1 :=
    Real.smoothTransition.le_one _
  have h3 : 0 ≤ Real.smoothTransition (1 - ((n : ℝ) + 1) * (x - b)) :=
    Real.smoothTransition.nonneg _
  have h4 : Real.smoothTransition (1 - ((n : ℝ) + 1) * (x - b)) ≤ 1 :=
    Real.smoothTransition.le_one _
  dsimp only [bumpIoc]
  rw [Real.norm_of_nonneg (mul_nonneg h1 h3)]
  calc
    Real.smoothTransition (((n : ℝ) + 2) * (x - a) / (b - a)) *
        Real.smoothTransition (1 - ((n : ℝ) + 1) * (x - b))
        ≤ 1 * Real.smoothTransition (1 - ((n : ℝ) + 1) * (x - b)) :=
      mul_le_mul_of_nonneg_right h2 h3
    _ = Real.smoothTransition (1 - ((n : ℝ) + 1) * (x - b)) := one_mul _
    _ ≤ 1 := h4

private lemma tendsto_bumpIoc_indicator {a b : ℝ} (hab : a < b) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ bumpIoc a b n x) atTop
      (𝓝 ((Ioc a b).indicator (fun _ ↦ (1 : ℝ)) x)) := by
  by_cases hx : x ∈ Ioc a b
  · rw [indicator_of_mem hx]
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((b - a) / (x - a))
    refine tendsto_atTop_of_eventually_const (i₀ := N₁) fun n hn ↦ ?_
    have hn₁ : (b - a) / (x - a) < (n : ℝ) + 2 := by
      have : (N₁ : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    have hleft : 1 ≤ ((n : ℝ) + 2) * (x - a) / (b - a) := by
      rw [le_div_iff₀ (sub_pos.mpr hab), one_mul]
      have hxa : 0 < x - a := sub_pos.mpr hx.1
      calc
        b - a = ((b - a) / (x - a)) * (x - a) := (div_mul_cancel₀ _ hxa.ne').symm
        _ ≤ ((n : ℝ) + 2) * (x - a) := mul_le_mul_of_nonneg_right hn₁.le hxa.le
    have hright : 1 ≤ 1 - ((n : ℝ) + 1) * (x - b) := by
      have : ((n : ℝ) + 1) * (x - b) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx.2)
      linarith
    simp [bumpIoc, Real.smoothTransition.one_of_one_le hleft,
      Real.smoothTransition.one_of_one_le hright]
  · rw [indicator_of_notMem hx]
    simp only [mem_Ioc, not_and, not_le] at hx
    by_cases hxa : x ≤ a
    · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
      have hle : ((n : ℝ) + 2) * (x - a) / (b - a) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hxa))
          (sub_pos.mpr hab).le
      simp [bumpIoc, Real.smoothTransition.zero_of_nonpos hle]
    · push Not at hxa
      have hxb : b < x := hx hxa
      obtain ⟨N, hN⟩ := exists_nat_gt ((x - b)⁻¹)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hxb_pos : 0 < x - b := sub_pos.mpr hxb
      have hn' : (x - b)⁻¹ < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        linarith
      have hge : 1 ≤ ((n : ℝ) + 1) * (x - b) := by
        calc
          1 = (x - b)⁻¹ * (x - b) := (inv_mul_cancel₀ hxb_pos.ne').symm
          _ ≤ ((n : ℝ) + 1) * (x - b) := mul_le_mul_of_nonneg_right hn'.le hxb_pos.le
      have hle : 1 - ((n : ℝ) + 1) * (x - b) ≤ 0 := sub_nonpos.mpr hge
      simp [bumpIoc, Real.smoothTransition.zero_of_nonpos hle]

private lemma tendsto_integral_bumpIoc (μ : Measure ℝ) [IsFiniteMeasure μ] {a b : ℝ} (hab : a < b) :
    Tendsto (fun n : ℕ ↦ ∫ x, bumpIoc a b n x ∂μ) atTop
      (𝓝 (∫ x, (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) x ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (contDiff_bumpIoc n).continuous.aestronglyMeasurable) (integrable_const 1)
    (fun n ↦ ae_of_all _ (norm_bumpIoc_le_one a b n))
    (ae_of_all _ (tendsto_bumpIoc_indicator hab))

/-- Two finite Borel measures on `ℝ` that agree on all smooth compactly supported real
functions are equal. -/
theorem measure_eq_of_integral_contDiff_hasCompactSupport {μ₁ μ₂ : Measure ℝ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : ∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂) :
    μ₁ = μ₂ := by
  refine Measure.ext_of_Ioc μ₁ μ₂ fun a b hab ↦ ?_
  have hlim1 := tendsto_integral_bumpIoc μ₁ hab
  have hlim2 := tendsto_integral_bumpIoc μ₂ hab
  have heq : (fun n : ℕ ↦ ∫ x, bumpIoc a b n x ∂μ₁) = fun n : ℕ ↦ ∫ x, bumpIoc a b n x ∂μ₂ :=
    funext fun n ↦ h (bumpIoc a b n) (contDiff_bumpIoc n) (hasCompactSupport_bumpIoc hab n)
  have hint_eq := tendsto_nhds_unique (heq ▸ hlim1) hlim2
  simp only [integral_indicator measurableSet_Ioc, integral_const, Measure.restrict_apply_univ,
    smul_eq_mul, mul_one, measureReal_def] at hint_eq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ _) (measure_ne_top μ₂ _)).mp hint_eq

end SmoothUniqueness

/-! ### Positive and negative witnesses -/

section Witnesses

/-- Piecewise formula for `stieltjesGenInv (Measure.dirac 0)`. -/
theorem stieltjesGenInv_dirac_zero (ξ : ℝ) :
    stieltjesGenInv (Measure.dirac 0) ξ =
      if ξ ≤ 0 then ξ else if ξ ≤ 1 then 0 else ξ - 1 := by
  split_ifs with h0 h1
  · refine le_antisymm (stieltjesGenInv_le ξ) ?_
    rw [le_stieltjesGenInv_iff]
    have hnot : (0 : ℝ) ∉ Iio ξ := not_lt.mpr h0
    simp [Measure.dirac_apply' (0 : ℝ) measurableSet_Iio, hnot]
  · refine le_antisymm ?_ ?_
    · rw [stieltjesGenInv_le_iff]
      simpa [Measure.dirac_apply_of_mem (mem_Iic.mpr le_rfl)] using h1
    · rw [le_stieltjesGenInv_iff]
      have hnot : (0 : ℝ) ∉ Iio (0 : ℝ) := lt_irrefl 0
      simpa [Measure.dirac_apply' (0 : ℝ) measurableSet_Iio, hnot] using (not_le.mp h0).le
  · push Not at h0 h1
    refine le_antisymm ?_
      (by simpa using sub_measure_univ_le_stieltjesGenInv (ν := Measure.dirac 0) ξ)
    rw [stieltjesGenInv_le_iff]
    have hmem : (0 : ℝ) ∈ Iic (ξ - 1) := mem_Iic.mpr (by linarith)
    simp [Measure.dirac_apply_of_mem hmem]

/-- Piecewise formula for `stieltjesDefect (Measure.dirac 0)`. -/
theorem stieltjesDefect_dirac_zero (ξ : ℝ) :
    stieltjesDefect (Measure.dirac 0) ξ =
      if ξ ≤ 0 then 0 else if ξ ≤ 1 then ξ else 1 := by
  rw [stieltjesDefect_def, stieltjesGenInv_dirac_zero]
  split_ifs <;> ring

/-- Positive left-tail $L^2$-integrability witness: `stieltjesDefect (Measure.dirac 0)` lies in
`L²(volume.restrict (Set.Iio 0))`. -/
theorem memLp_stieltjesDefect_dirac_zero_Iio :
    MemLp (stieltjesDefect (Measure.dirac 0)) 2 (volume.restrict (Iio 0)) := by
  have hzero : (fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[volume.restrict (Iio 0)]
      stieltjesDefect (Measure.dirac 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Iio] with ξ hξ
    rw [stieltjesDefect_dirac_zero]
    split_ifs with h0 h1
    · rfl
    · exact (h0 (mem_Iio.mp hξ).le).elim
    · exact (h0 (mem_Iio.mp hξ).le).elim
  exact (MemLp.zero (p := 2) (μ := volume.restrict (Iio 0))).ae_eq hzero

/-- Heavy-tailed discrete probability measure `∑_{k ≥ 0} 2^{-(k + 1)} δ_{-4^k}` on `ℝ` whose
left-tail cumulative function fails $L^2$-integrability on `(-∞, 0)`. -/
noncomputable def heavyTailDiracMeasure : Measure ℝ :=
  Measure.sum fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1) • Measure.dirac (-(4 : ℝ) ^ k)

/-- Defining formula for `PaperLib.MeasureTheory.heavyTailDiracMeasure`. -/
theorem heavyTailDiracMeasure_def :
    heavyTailDiracMeasure =
      Measure.sum fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1) • Measure.dirac (-(4 : ℝ) ^ k) := by rfl

/-- `heavyTailDiracMeasure` is a probability measure (hence a finite measure) on `ℝ`. -/
instance instIsProbabilityMeasureHeavyTailDiracMeasure :
    IsProbabilityMeasure heavyTailDiracMeasure := by
  refine HasSum.isProbabilityMeasure_sum_dirac_ennreal ?_
  refine (Summable.hasSum_iff (CompleteLattice.summable (α := ℝ≥0∞))).mpr ?_
  simp_rw [pow_succ']
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

private lemma quarter_pow_le_heavyTail_Iio {k : ℕ} {x : ℝ} (hx : -(4 : ℝ) ^ (k + 1) < x) :
    (2⁻¹ : ℝ) ^ (k + 2) ≤ (heavyTailDiracMeasure (Iio x)).toReal := by
  have hterm : (2⁻¹ : ℝ≥0∞) ^ (k + 2) ≤ heavyTailDiracMeasure (Iio x) := by
    rw [heavyTailDiracMeasure_def, Measure.sum_apply _ measurableSet_Iio]
    refine le_trans ?_ (le_tsum _ (k + 1))
    simp [Measure.dirac_apply_of_mem (mem_Iio.mpr hx)]
  have hle := ENNReal.toReal_mono (measure_ne_top heavyTailDiracMeasure (Iio x)) hterm
  simpa using hle

/-- Negative left-tail $L^2$-integrability witness on the cumulative function:
`x ↦ (heavyTailDiracMeasure (Set.Iio x)).toReal` is not in `L²(volume.restrict (Set.Iio 0))`. -/
theorem not_memLp_heavyTailDiracMeasure_Iio :
    ¬ MemLp (fun x ↦ (heavyTailDiracMeasure (Iio x)).toReal) 2 (volume.restrict (Iio 0)) := by
  intro hmem
  set f : ℝ → ℝ := fun x ↦ (heavyTailDiracMeasure (Iio x)).toReal
  have hfin : ∫⁻ x in Iio 0, (‖f x‖₊ : ℝ≥0∞) ^ 2 < ∞ := by
    have hlt := hmem.eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      hmem.aestronglyMeasurable] at hlt
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two, eNorm_eq_nnNorm] using hlt
  -- Step 1: partition `(-∞, 0)` by disjoint dyadic slabs `J_k = (-4^{k+1}, -4^k]`.
  let J : ℕ → Set ℝ := fun k ↦ Ioc (-(4 : ℝ) ^ (k + 1)) (-(4 : ℝ) ^ k)
  have hJ_meas : ∀ k : ℕ, MeasurableSet (J k) := fun _ ↦ measurableSet_Ioc
  have hJ_sub : ∀ k : ℕ, J k ⊆ Iio 0 := fun k x hx ↦ by
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    exact mem_Iio.mpr (lt_of_le_of_lt hx.2 (by linarith))
  have hJ_disj : Pairwise fun j k ↦ Disjoint (J j) (J k) := by
    intro j k hjk
    wlog hlt : j < k generalizing j k
    · exact (this hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)).symm
    refine disjoint_left.mpr fun x hxj hxk ↦ ?_
    have hpow : (4 : ℝ) ^ (j + 1) ≤ (4 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) hlt
    linarith [hxj.1, hxk.2]
  -- Step 2: lower-bound the `L²` integral on each slab `J_k` by `3 / 16`.
  have hJ_lower : ∀ k : ℕ, ENNReal.ofReal (3 / 16 : ℝ) ≤
      ∫⁻ x in J k, (‖f x‖₊ : ℝ≥0∞) ^ 2 := by
    intro k
    have hpt : ∀ x ∈ J k, ENNReal.ofReal (1 / 16 * (4⁻¹ : ℝ) ^ k) ≤
        (‖f x‖₊ : ℝ≥0∞) ^ 2 := by
      intro x hx
      have hfx := quarter_pow_le_heavyTail_Iio hx.1
      have hnn : 0 ≤ f x := ENNReal.toReal_nonneg
      have hpow_nn : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (k + 2) := by positivity
      have hsq : (1 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k ≤ (f x) ^ 2 := by
        calc
          (1 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k = ((2⁻¹ : ℝ) ^ (k + 2)) ^ 2 := by
            rw [show (4⁻¹ : ℝ) = (2⁻¹ : ℝ) ^ 2 by norm_num, ← pow_mul]
            ring
          _ ≤ (f x) ^ 2 := sq_le_sq' (by linarith) hfx
      rw [← eNorm_eq_nnNorm, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn,
        ← ENNReal.ofReal_pow hnn 2]
      exact ENNReal.ofReal_le_ofReal hsq
    calc
      ENNReal.ofReal (3 / 16 : ℝ)
          = ENNReal.ofReal (1 / 16 * (4⁻¹ : ℝ) ^ k) * volume (J k) := by
        rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [pow_succ']
        have h4k : (4⁻¹ : ℝ) ^ k * (4 : ℝ) ^ k = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
        calc
          (3 / 16 : ℝ) = 1 / 16 * ((4⁻¹ : ℝ) ^ k * (4 : ℝ) ^ k) * 3 := by rw [h4k]; ring
          _ = 1 / 16 * (4⁻¹ : ℝ) ^ k * (-(4 : ℝ) ^ k - -(4 * (4 : ℝ) ^ k)) := by ring
      _ = ∫⁻ _ in J k, ENNReal.ofReal (1 / 16 * (4⁻¹ : ℝ) ^ k) :=
        (setLIntegral_const (J k) _).symm
      _ ≤ ∫⁻ x in J k, (‖f x‖₊ : ℝ≥0∞) ^ 2 := setLIntegral_mono' (hJ_meas k) hpt
  -- Step 3: sum over `N` slabs to contradict `hfin < ∞`.
  have hsum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, ENNReal.ofReal (3 / 16 : ℝ) ≤
      ∫⁻ x in Iio 0, (‖f x‖₊ : ℝ≥0∞) ^ 2 := by
    intro N
    calc
      ∑ k ∈ Finset.range N, ENNReal.ofReal (3 / 16 : ℝ)
          ≤ ∑ k ∈ Finset.range N, ∫⁻ x in J k, (‖f x‖₊ : ℝ≥0∞) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hJ_lower k
      _ = ∫⁻ x in ⋃ k ∈ Finset.range N, J k, (‖f x‖₊ : ℝ≥0∞) ^ 2 :=
        (lintegral_biUnion_finset (fun j _ k _ hjk ↦ hJ_disj hjk)
          (fun k _ ↦ hJ_meas k) _).symm
      _ ≤ ∫⁻ x in Iio 0, (‖f x‖₊ : ℝ≥0∞) ^ 2 :=
        lintegral_mono_set (iUnion₂_subset fun k _ ↦ hJ_sub k)
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt
    (by positivity : ENNReal.ofReal (3 / 16 : ℝ) ≠ 0) hfin.ne
  have hle := hsum_le N
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  exact hN.not_ge hle

/-- Negative left-tail $L^2$-integrability witness on the Stieltjes defect:
`stieltjesDefect heavyTailDiracMeasure` is not in `L²(volume.restrict (Set.Iio 0))`. -/
theorem not_memLp_stieltjesDefect_heavyTailDiracMeasure_Iio :
    ¬ MemLp (stieltjesDefect heavyTailDiracMeasure) 2 (volume.restrict (Iio 0)) := by
  rw [memLp_stieltjesDefect_Iio_iff]
  exact not_memLp_heavyTailDiracMeasure_Iio

end Witnesses

end FiniteMeasure

end PaperLib.MeasureTheory
