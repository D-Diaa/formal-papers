module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.LittlewoodPaley

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Forward Harmonic Carleson–Campanato Trace Bound (`\label{thm:uhc-harmonic-trace}`)

This module proves the forward direction of the harmonic Carleson–Campanato trace theorem
(`\label{thm:uhc-harmonic-trace}`, Theorem 1 of Xiao 2015) for every `α < 1` on an arbitrary
nontrivial finite-dimensional real inner product space `E`:

1. **Dyadic exterior tail bound** (`setIntegral_dyadic_tail_le_of_memSquareCampanato`):
   for `α < 1` and `f ∈ ℒ_{2, n + 2α}(E)`, the exterior Poisson tail outside `B(x₀, 2r)` obeys
   `∫_{y ∉ B(x₀, 2r)} ‖y - x₀‖^{-(n + 1)} |f y - f_{B(x₀, 2r)}| ≤ C r^{α - 1} ‖f‖_{ℒ_{2, n + 2α}}`.
2. **Forward Poisson Carleson bound** (`harmonicCarlesonSeminorm_poissonExtension_le`,
   `memHarmonicCarleson_poissonExtension`): if `f ∈ ℒ_{2, n + 2α}(E)` (`α < 1`), then
   `poissonExtension f` is harmonic on `E × (0, ∞)` and
   `harmonicCarlesonSeminorm α (poissonExtension f) ≤ C * squareCampanatoSeminorm α f`.

The converse Campanato bound and boundary trace existence are proved in `HarmonicTraceConverse`.

## Main declarations

* `MeasureTheory.setIntegral_dyadic_tail_le_of_memSquareCampanato`.
* `MeasureTheory.harmonicCarlesonSeminorm_poissonExtension_le`,
  `MeasureTheory.memHarmonicCarleson_poissonExtension`.
-/

@[expose] public section

noncomputable section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Dyadic tail bound outside `B(x₀, 2r)` and forward Carleson bound -/

section ForwardCarleson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Dyadic exterior tail bound for `ℒ_{2, n + 2α}` (`α < 1`)**: for any `x₀ : E` and `r > 0`,
`∫_{y ∉ B(x₀, 2r)} ‖y - x₀‖^{-(n + 1)} |f y - f_{B(x₀, 2r)}| dy ≤ C r^{α - 1} ‖f‖_{ℒ_{2, n + 2α}}`
with a constant `C > 0` depending only on `E` and `α`. -/
theorem setIntegral_dyadic_tail_le_of_memSquareCampanato [Nontrivial E] {α : ℝ} (hα : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : E → ℝ}, MemSquareCampanato α f → ∀ (x₀ : E) {r : ℝ}, 0 < r →
      ∫ y in (ball x₀ (2 * r))ᶜ,
          ‖y - x₀‖ ^ (-((finrank ℝ E : ℝ) + 1)) * |f y - ⨍ z in ball x₀ (2 * r), f z| ≤
        C * r ^ (α - 1) * (squareCampanatoSeminorm α f).toReal := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set vB : ℝ := volume.real (ball (0 : E) 1)
  have hvB : 0 < vB :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  set θ : ℝ := (max α 0 + 1) / 2
  have hθ_gt_α : α < θ := by dsimp [θ]; linarith [le_max_left α (0 : ℝ), max_lt hα zero_lt_one]
  have hθ_lt_1 : θ < 1 := by dsimp [θ]; linarith [max_lt hα zero_lt_one]
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith [le_max_right α (0 : ℝ)]
  set q₁ : ℝ := (2 : ℝ) ^ (-θ)
  have hq₁_lt : q₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set q₂ : ℝ := (2 : ℝ) ^ (θ - 1)
  have hq₂_lt : q₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set C₀ : ℝ := Real.sqrt vB * 2 ^ (n + 1) *
    (2 ^ α * (1 + 2 ^ (finrank ℝ E) * (2 ^ α / (1 - q₁)))) / (1 - q₂)
  have hC₀ : 0 < C₀ := by
    have h1q1 : 0 < 1 - q₁ := sub_pos.mpr hq₁_lt
    have h1q2 : 0 < 1 - q₂ := sub_pos.mpr hq₂_lt
    positivity
  refine ⟨C₀, hC₀, fun {f} hf x₀ {r} hr ↦ ?_⟩
  set c2B : ℝ := ⨍ z in ball x₀ (2 * r), f z
  set S : ℝ := (squareCampanatoSeminorm α f).toReal
  set Cf : ℝ := S / Real.sqrt vB
  have hCf : 0 ≤ Cf := by positivity
  -- Annular decomposition `(ball x₀ (2r))ᶜ ⊆ ⋃ j, (ball x₀ (2^{j+2} r) \ ball x₀ (2^{j+1} r))`.
  set A : ℕ → Set E := fun j ↦ ball x₀ ((2 : ℝ) ^ (j + 2) * r) \ ball x₀ ((2 : ℝ) ^ (j + 1) * r)
  have hcover : (ball x₀ (2 * r))ᶜ ⊆ ⋃ j : ℕ, A j := fun y hy ↦ by
    have hge : 2 * r ≤ ‖y - x₀‖ := by simpa [mem_ball, dist_eq_norm] using hy
    obtain ⟨m, hm⟩ := exists_nat_gt (‖y - x₀‖ / (2 * r))
    have hex : ∃ j : ℕ, ‖y - x₀‖ < (2 : ℝ) ^ (j + 2) * r := by
      refine ⟨m, ?_⟩
      have h1 : ‖y - x₀‖ < (m : ℝ) * (2 * r) := (div_lt_iff₀ (by positivity)).mp hm
      have h2 : (m : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
        exact_mod_cast le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right two_pos
          (Nat.le_succ m))
      have h3 : (m : ℝ) * (2 * r) ≤ (2 : ℝ) ^ (m + 2) * r := by
        rw [show (2 : ℝ) ^ (m + 2) * r = (2 : ℝ) ^ (m + 1) * (2 * r) by ring]
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
      linarith
    let j := Nat.find hex
    have hj : ‖y - x₀‖ < (2 : ℝ) ^ (j + 2) * r := Nat.find_spec hex
    have hj_low : (2 : ℝ) ^ (j + 1) * r ≤ ‖y - x₀‖ := by
      cases hj_eq : j with
      | zero => simpa using hge
      | succ k =>
        have hmin := Nat.find_min hex (m := k) (by omega)
        simpa [Nat.succ_eq_add_one] using le_of_not_gt hmin
    exact mem_iUnion.mpr ⟨j, by simpa [A, mem_ball, dist_eq_norm] using ⟨hj, hj_low⟩⟩
  -- Bound the integral on each annulus `A j`.
  have hann (j : ℕ) :
      ∫⁻ y in A j, ENNReal.ofReal (‖y - x₀‖ ^ (-(n + 1)) * |f y - c2B|) ≤
        ENNReal.ofReal (Real.sqrt vB * 2 ^ (n + 1) *
          (2 ^ α * (1 + 2 ^ (finrank ℝ E) * (2 ^ α / (1 - q₁)))) * r ^ (α - 1) * S * q₂ ^ j) := by
    set Rj : ℝ := (2 : ℝ) ^ (j + 2) * r
    have hRj : 0 < Rj := by positivity
    have hfi : IntegrableOn f (ball x₀ Rj) volume :=
      (hf.1.integrableOn_isCompact (isCompact_closedBall x₀ Rj)).mono_set ball_subset_closedBall
    have hfc : IntegrableOn (fun y ↦ |f y - c2B|) (ball x₀ Rj) volume :=
      (hfi.sub (integrableOn_const measure_ball_lt_top.ne)).norm
    have hlow : ∀ y ∈ A j, ‖y - x₀‖ ^ (-(n + 1)) ≤ ((2 : ℝ) ^ (j + 1) * r) ^ (-(n + 1)) :=
      fun y hy ↦ Real.rpow_le_rpow_of_nonpos (by positivity)
        (by simpa [A, mem_ball, dist_eq_norm] using hy.2)
        (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])
    have hstep1 : ∫⁻ y in A j, ENNReal.ofReal (‖y - x₀‖ ^ (-(n + 1)) * |f y - c2B|) ≤
        ENNReal.ofReal (((2 : ℝ) ^ (j + 1) * r) ^ (-(n + 1))) *
          ∫⁻ y in ball x₀ Rj, ENNReal.ofReal |f y - c2B| := by
      have hpos_j : 0 ≤ ((2 : ℝ) ^ (j + 1) * r) ^ (-(n + 1)) :=
        Real.rpow_nonneg (by positivity) _
      calc ∫⁻ y in A j, ENNReal.ofReal (‖y - x₀‖ ^ (-(n + 1)) * |f y - c2B|)
        _ ≤ ∫⁻ y in A j, ENNReal.ofReal (((2 : ℝ) ^ (j + 1) * r) ^ (-(n + 1)) * |f y - c2B|) :=
            setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun y hy ↦
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hlow y hy) (abs_nonneg _))
        _ = ENNReal.ofReal (((2 : ℝ) ^ (j + 1) * r) ^ (-(n + 1))) *
              ∫⁻ y in A j, ENNReal.ofReal |f y - c2B| := by
            simp_rw [ENNReal.ofReal_mul hpos_j, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono_set sdiff_subset)
    have hball_le : ∫ y in ball x₀ Rj, |f y - c2B| ≤
        vB * Rj ^ n * (Cf * Rj ^ α + 2 ^ (finrank ℝ E) * Cf *
          ∑ i ∈ Finset.range (j + 1), ((2 : ℝ) ^ (i + 1) * (2 * r)) ^ α) := by
      set cRj : ℝ := ⨍ z in ball x₀ Rj, f z
      have hvolRj : volume.real (ball x₀ Rj) = vB * Rj ^ n := by
        rw [measureReal_def, Measure.addHaar_ball_of_pos volume x₀ hRj, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity), ← measureReal_def, mul_comm, Real.rpow_natCast]
      have hvol_pos : 0 < volume.real (ball x₀ Rj) :=
        ENNReal.toReal_pos (measure_ball_pos volume x₀ hRj).ne' measure_ball_lt_top.ne
      have hfcR : IntegrableOn (fun y ↦ |f y - cRj|) (ball x₀ Rj) volume :=
        (hfi.sub (integrableOn_const measure_ball_lt_top.ne)).norm
      have hint_le : ∫ y in ball x₀ Rj, |f y - c2B| ≤
          (∫ y in ball x₀ Rj, |f y - cRj|) + volume.real (ball x₀ Rj) * |cRj - c2B| :=
        (integral_mono hfc (hfcR.add (integrableOn_const measure_ball_lt_top.ne))
          (fun _ ↦ abs_sub_le _ _ _)).trans_eq <| by
          change (∫ y in ball x₀ Rj, |f y - cRj| + |cRj - c2B|) = _
          rw [integral_add hfcR (integrableOn_const measure_ball_lt_top.ne),
            setIntegral_const, smul_eq_mul]
      have hosc : ∫ y in ball x₀ Rj, |f y - cRj| ≤ volume.real (ball x₀ Rj) * (Cf * Rj ^ α) := by
        have h := setAverage_abs_sub_ball_le_of_memSquareCampanato hf x₀ hRj
        rwa [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hvol_pos] at h
      have htele : |cRj - c2B| ≤ 2 ^ (finrank ℝ E) * Cf *
          ∑ i ∈ Finset.range (j + 1), ((2 : ℝ) ^ (i + 1) * (2 * r)) ^ α := by
        have h := abs_setAverage_ball_sub_setAverage_ball_two_pow_le hf x₀ (r := 2 * r)
          (by positivity) (j + 1)
        simpa [Rj, cRj, c2B,
          show (2 : ℝ) ^ (j + 1) * (2 * r) = (2 : ℝ) ^ (j + 2) * r by ring] using h
      have hmul := mul_le_mul_of_nonneg_left htele hvol_pos.le
      rw [hvolRj] at hosc hmul hint_le; linarith
    -- Bound the geometric telescoping sum by `(2^α / (1 - q₁)) * (2r)^α * (2^θ)^{j + 1}`.
    have hsum_le : ∑ i ∈ Finset.range (j + 1), ((2 : ℝ) ^ (i + 1) * (2 * r)) ^ α ≤
        (2 ^ α / (1 - q₁)) * (2 * r) ^ α * ((2 : ℝ) ^ θ) ^ (j + 1) := by
      have h1q1 : 0 < 1 - q₁ := sub_pos.mpr hq₁_lt
      have hterm : ∀ i ∈ Finset.range (j + 1),
          ((2 : ℝ) ^ (i + 1) * (2 * r)) ^ α ≤
            (2 : ℝ) ^ α * (2 * r) ^ α * ((2 : ℝ) ^ θ) ^ (j + 1) * q₁ ^ (j + 1 - i) := fun i hi ↦ by
        have hij : i ≤ j + 1 := le_of_lt (Finset.mem_range.mp hi)
        rw [Real.mul_rpow (by positivity) (by positivity), pow_succ',
          Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_natCast (2 : ℝ) i,
          ← Real.rpow_mul zero_le_two]
        have h3 : (2 : ℝ) ^ ((i : ℝ) * α) ≤ ((2 : ℝ) ^ θ) ^ (j + 1) * q₁ ^ (j + 1 - i) := by
          dsimp only [q₁]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ θ) (j + 1), ← Real.rpow_mul zero_le_two,
            ← Real.rpow_natCast ((2 : ℝ) ^ (-θ)) (j + 1 - i), ← Real.rpow_mul zero_le_two,
            ← Real.rpow_add two_pos, Nat.cast_sub hij]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          rw [show θ * ((j + 1 : ℕ) : ℝ) + -θ * (((j + 1 : ℕ) : ℝ) - i) = (i : ℝ) * θ by ring]
          exact mul_le_mul_of_nonneg_left hθ_gt_α.le (Nat.cast_nonneg i)
        calc (2 : ℝ) ^ α * (2 : ℝ) ^ ((i : ℝ) * α) * (2 * r) ^ α
          _ = (2 : ℝ) ^ α * (2 * r) ^ α * (2 : ℝ) ^ ((i : ℝ) * α) := by ring
          _ ≤ (2 : ℝ) ^ α * (2 * r) ^ α * (((2 : ℝ) ^ θ) ^ (j + 1) * q₁ ^ (j + 1 - i)) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = _ := by ring
      calc ∑ i ∈ Finset.range (j + 1), ((2 : ℝ) ^ (i + 1) * (2 * r)) ^ α
        _ ≤ (2 : ℝ) ^ α * (2 * r) ^ α * ((2 : ℝ) ^ θ) ^ (j + 1) *
              ∑ i ∈ Finset.range (j + 1), q₁ ^ (j + 1 - i) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ (2 : ℝ) ^ α * (2 * r) ^ α * ((2 : ℝ) ^ θ) ^ (j + 1) * (1 - q₁)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hbij : ∑ i ∈ Finset.range (j + 1), q₁ ^ (j + 1 - i) =
                ∑ m ∈ Finset.Icc 1 (j + 1), q₁ ^ m :=
              Finset.sum_bij (fun i _ ↦ j + 1 - i)
                (fun i hi ↦ Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt (Finset.mem_range.mp hi),
                  Nat.sub_le (j + 1) i⟩)
                (fun _ hi₁ _ hi₂ _ ↦ by
                  have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
                (fun m hm ↦ ⟨j + 1 - m, Finset.mem_range.mpr
                    (by have := Finset.mem_Icc.mp hm; omega),
                  by have := Finset.mem_Icc.mp hm; omega⟩) (fun _ _ ↦ rfl)
            have hgeom : ∑ i ∈ Finset.range (j + 1), q₁ ^ (j + 1 - i) ≤
                ∑ m ∈ Finset.range (j + 2), q₁ ^ m := by
              rw [hbij]
              exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ Finset.mem_range.mpr
                (by linarith [(Finset.mem_Icc.mp hm).2])) (fun _ _ _ ↦ by positivity)
            refine hgeom.trans ?_
            rw [geom_sum_eq hq₁_lt.ne, inv_eq_one_div,
              show (q₁ ^ (j + 2) - 1) / (q₁ - 1) = (1 - q₁ ^ (j + 2)) / (1 - q₁) by
                rw [← neg_div_neg_eq]; congr 1 <;> ring]
            exact div_le_div_of_nonneg_right
              (by linarith [pow_nonneg (Real.rpow_nonneg zero_le_two (-θ)) (j + 2)]) h1q1.le
        _ = _ := by ring
    have hRj_α : Rj ^ α ≤ (2 * r) ^ α * ((2 : ℝ) ^ θ) ^ (j + 1) := by
      have h1 : Rj = (2 : ℝ) ^ (j + 1) * (2 * r) := by dsimp [Rj]; ring
      rw [h1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ) (j + 1),
        ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ θ) (j + 1),
        ← Real.rpow_mul zero_le_two, mul_comm ((2 * r) ^ α)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two
        (by nlinarith [Nat.cast_nonneg (α := ℝ) (j + 1)])) (by positivity)
    refine hstep1.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hfc (.of_forall fun _ ↦ abs_nonneg _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcomb_in : Cf * Rj ^ α + 2 ^ (finrank ℝ E) * Cf *
        ∑ i ∈ Finset.range (j + 1), ((2 : ℝ) ^ (i + 1) * (2 * r)) ^ α ≤
        Cf * (1 + 2 ^ (finrank ℝ E) * (2 ^ α / (1 - q₁))) *
          ((2 * r) ^ α * ((2 : ℝ) ^ θ) ^ (j + 1)) := by
      have h1 := mul_le_mul_of_nonneg_left hRj_α hCf
      have h2 := mul_le_mul_of_nonneg_left hsum_le
        (mul_nonneg (pow_nonneg zero_le_two (finrank ℝ E)) hCf)
      linarith
    have hpref : ((2 : ℝ) ^ (j + 1) * r) ^ (-(n + 1)) * (vB * Rj ^ n) *
        ((2 * r) ^ α * ((2 : ℝ) ^ θ) ^ (j + 1)) ≤
        vB * 2 ^ (n + 1) * 2 ^ α * r ^ (α - 1) * q₂ ^ j := by
      have hRj_eq : Rj = 2 * ((2 : ℝ) ^ (j + 1) * r) := by dsimp [Rj]; ring
      rw [hRj_eq, Real.mul_rpow zero_le_two (by positivity),
        Real.mul_rpow zero_le_two hr.le]
      simp_rw [Real.mul_rpow (pow_nonneg zero_le_two (j + 1)) hr.le]
      have h2pow : ((2 : ℝ) ^ (j + 1)) ^ (-(n + 1)) * ((2 : ℝ) ^ (j + 1)) ^ n *
          ((2 : ℝ) ^ θ) ^ (j + 1) = (2 : ℝ) ^ (θ - 1) * q₂ ^ j := by
        dsimp only [q₂]
        rw [← Real.rpow_add (by positivity), show -(n + 1) + n = -1 by ring,
          ← Real.rpow_natCast (2 : ℝ) (j + 1), ← Real.rpow_mul zero_le_two,
          ← Real.rpow_natCast ((2 : ℝ) ^ θ) (j + 1), ← Real.rpow_mul zero_le_two,
          ← Real.rpow_add two_pos, ← Real.rpow_natCast ((2 : ℝ) ^ (θ - 1)) j,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
        congr 1; push_cast; ring
      have hrpow : r ^ (-(n + 1)) * r ^ n * r ^ α = r ^ (α - 1) := by
        rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
      have hq2_le1 : (2 : ℝ) ^ (θ - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
      have h2n : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      calc ((2 : ℝ) ^ (j + 1)) ^ (-(n + 1)) * r ^ (-(n + 1)) *
            (vB * (2 ^ n * (((2 : ℝ) ^ (j + 1)) ^ n * r ^ n))) *
            (2 ^ α * r ^ α * ((2 : ℝ) ^ θ) ^ (j + 1))
        _ = vB * 2 ^ n * 2 ^ α * (r ^ (-(n + 1)) * r ^ n * r ^ α) *
              (((2 : ℝ) ^ (j + 1)) ^ (-(n + 1)) * ((2 : ℝ) ^ (j + 1)) ^ n *
                ((2 : ℝ) ^ θ) ^ (j + 1)) := by ring
        _ = vB * 2 ^ n * 2 ^ α * r ^ (α - 1) * ((2 : ℝ) ^ (θ - 1) * q₂ ^ j) := by
            rw [hrpow, h2pow]
        _ ≤ vB * 2 ^ (n + 1) * 2 ^ α * r ^ (α - 1) * (1 * q₂ ^ j) := by
            gcongr
        _ = vB * 2 ^ (n + 1) * 2 ^ α * r ^ (α - 1) * q₂ ^ j := by ring
    have hvBCf : vB * Cf = Real.sqrt vB * S := by
      dsimp only [Cf]
      have hsq : Real.sqrt vB * Real.sqrt vB = vB := Real.mul_self_sqrt hvB.le
      have hpos : Real.sqrt vB ≠ 0 := (Real.sqrt_pos.mpr hvB).ne'
      calc vB * (S / Real.sqrt vB)
        _ = (Real.sqrt vB * Real.sqrt vB) * (S / Real.sqrt vB) := by rw [hsq]
        _ = Real.sqrt vB * S := by field_simp
    calc ((2 : ℝ) ^ (j + 1) * r) ^ (-(n + 1)) * ∫ y in ball x₀ Rj, |f y - c2B|
      _ ≤ ((2 : ℝ) ^ (j + 1) * r) ^ (-(n + 1)) *
            (vB * Rj ^ n * (Cf * (1 + 2 ^ (finrank ℝ E) * (2 ^ α / (1 - q₁))) *
              ((2 * r) ^ α * ((2 : ℝ) ^ θ) ^ (j + 1)))) :=
          mul_le_mul_of_nonneg_left (hball_le.trans (mul_le_mul_of_nonneg_left hcomb_in
            (by positivity))) (Real.rpow_nonneg (by positivity) _)
      _ = (((2 : ℝ) ^ (j + 1) * r) ^ (-(n + 1)) * (vB * Rj ^ n) *
            ((2 * r) ^ α * ((2 : ℝ) ^ θ) ^ (j + 1))) *
            (Cf * (1 + 2 ^ (finrank ℝ E) * (2 ^ α / (1 - q₁)))) := by ring
      _ ≤ (vB * 2 ^ (n + 1) * 2 ^ α * r ^ (α - 1) * q₂ ^ j) *
            (Cf * (1 + 2 ^ (finrank ℝ E) * (2 ^ α / (1 - q₁)))) :=
          mul_le_mul_of_nonneg_right hpref (by
            have : 0 < 1 - q₁ := sub_pos.mpr hq₁_lt; positivity)
      _ = (vB * Cf) * 2 ^ (n + 1) * (2 ^ α * (1 + 2 ^ (finrank ℝ E) * (2 ^ α / (1 - q₁)))) *
            r ^ (α - 1) * q₂ ^ j := by ring
      _ = _ := by rw [hvBCf]; ring
  -- Sum the annular bounds via `lintegral_iUnion_le` and convert back to Bochner integral.
  set K : ℝ := Real.sqrt vB * 2 ^ (n + 1) *
    (2 ^ α * (1 + 2 ^ (finrank ℝ E) * (2 ^ α / (1 - q₁)))) * r ^ (α - 1) * S
  have hK : 0 ≤ K := by
    have : 0 < 1 - q₁ := sub_pos.mpr hq₁_lt; positivity
  have hlint : ∫⁻ y in (ball x₀ (2 * r))ᶜ, ENNReal.ofReal (‖y - x₀‖ ^ (-(n + 1)) * |f y - c2B|) ≤
      ENNReal.ofReal (C₀ * r ^ (α - 1) * S) := by
    calc ∫⁻ y in (ball x₀ (2 * r))ᶜ, ENNReal.ofReal (‖y - x₀‖ ^ (-(n + 1)) * |f y - c2B|)
      _ ≤ ∫⁻ y in ⋃ j : ℕ, A j, ENNReal.ofReal (‖y - x₀‖ ^ (-(n + 1)) * |f y - c2B|) :=
          lintegral_mono_set hcover
      _ ≤ ∑' j : ℕ, ∫⁻ y in A j, ENNReal.ofReal (‖y - x₀‖ ^ (-(n + 1)) * |f y - c2B|) :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (K * q₂ ^ j) := tsum_le_tsum hann
      _ = ENNReal.ofReal K * ∑' j : ℕ, (ENNReal.ofReal q₂) ^ j := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun j ↦ ?_
          rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_pow (Real.rpow_nonneg zero_le_two _)]
      _ = ENNReal.ofReal K * (1 - ENNReal.ofReal q₂)⁻¹ := by rw [ENNReal.tsum_geometric]
      _ = ENNReal.ofReal (K / (1 - q₂)) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.rpow_nonneg zero_le_two _),
            ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq₂_lt), ← ENNReal.ofReal_mul hK,
            div_eq_mul_inv]
      _ = ENNReal.ofReal (C₀ * r ^ (α - 1) * S) := by congr 1; dsimp [C₀, K]; ring
  have hint_tail : IntegrableOn (fun y : E ↦ ‖y - x₀‖ ^ (-(n + 1)) * |f y - c2B|)
      (ball x₀ (2 * r))ᶜ volume := by
    have hcont_w : ContinuousOn (fun y : E ↦ ‖y - x₀‖ ^ (-(n + 1))) (ball x₀ (2 * r))ᶜ :=
      ((continuous_id.sub continuous_const).norm.continuousOn.rpow_const fun y hy ↦ Or.inl <| by
        have hge : 2 * r ≤ ‖y - x₀‖ := by simpa [mem_ball, dist_eq_norm] using hy
        change ‖y - x₀‖ ≠ 0
        linarith)
    have hmeas : AEStronglyMeasurable (fun y : E ↦ ‖y - x₀‖ ^ (-(n + 1)) * |f y - c2B|)
        (volume.restrict (ball x₀ (2 * r))ᶜ) :=
      (hcont_w.aestronglyMeasurable measurableSet_ball.compl).mul
        ((hf.1.aestronglyMeasurable.restrict.sub aestronglyMeasurable_const).norm)
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ by positivity)]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint_tail (.of_forall fun _ ↦ by positivity)]
  exact hlint

/-- **Forward direction of Theorem 1** (`\label{thm:uhc-harmonic-trace}`): for `[Nontrivial E]` and
`α < 1`, there exists a constant `C > 0` depending only on `E` and `α` such that every
`f ∈ ℒ_{2, n + 2α}(E)` satisfies
`harmonicCarlesonSeminorm α (poissonExtension f) ≤ ENNReal.ofReal C * squareCampanatoSeminorm α f`.
-/
theorem harmonicCarlesonSeminorm_poissonExtension_le [Nontrivial E] {α : ℝ} (hα_lt : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : E → ℝ}, MemSquareCampanato α f →
      harmonicCarlesonSeminorm α (poissonExtension f) ≤
        ENNReal.ofReal C * squareCampanatoSeminorm α f := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set vB : ℝ := volume.real (ball (0 : E) 1)
  have hvB : 0 < vB :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨C_d, hC_d, hbd_d⟩ := exists_norm_fderiv_poissonKernel_le (E := E)
  obtain ⟨C_t, hC_t, hbd_t⟩ := setIntegral_dyadic_tail_le_of_memSquareCampanato (E := E) hα_lt
  set C_sq : ℝ := 2 ^ (n + 2 * α) + vB * (C_d * 2 ^ (n + 1) * C_t) ^ 2
  have hC_sq : 0 < C_sq := by positivity
  refine ⟨Real.sqrt C_sq, Real.sqrt_pos.mpr hC_sq, fun {f} hf ↦ ?_⟩
  set S : ℝ := (squareCampanatoSeminorm α f).toReal
  have hS_eq : squareCampanatoSeminorm α f = ENNReal.ofReal S :=
    (ENNReal.ofReal_toReal hf.2.ne).symm
  rw [hS_eq, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), harmonicCarlesonSeminorm_def]
  refine (ENNReal.rpow_le_rpow (y := ENNReal.ofReal (C_sq * S ^ 2))
    (iSup₂_le fun x₀ r ↦ iSup_le fun hr ↦ ?_) (by positivity)).trans_eq ?_
  · -- Fix `B = ball x₀ r`, split `f - f_{2B} = f_loc + f_far` on `2B` and `(2B)ᶜ`.
    set c2B : ℝ := ⨍ z in ball x₀ (2 * r), f z
    set floc : E → ℝ := (ball x₀ (2 * r)).indicator (fun y ↦ f y - c2B)
    set ffar : E → ℝ := (ball x₀ (2 * r))ᶜ.indicator (fun y ↦ f y - c2B)
    have hf_tail := integrable_one_add_norm_rpow_mul_abs_of_memSquareCampanato hα_lt hf
    have hf_sub_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-(n + 1)) * |f y - c2B|) volume := by
      have hwt : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-(n + 1))) volume := by
        simpa only [add_comm (‖_‖) 1] using integrable_norm_add_rpow_neg (E := E) one_pos
      refine (hf_tail.add (hwt.const_mul |c2B|)).mono'
        (((continuous_const.add continuous_norm).rpow_const fun y ↦
          Or.inl (show (0 : ℝ) < 1 + ‖y‖ by positivity).ne').aestronglyMeasurable.mul
          (hf.1.aestronglyMeasurable.sub aestronglyMeasurable_const).norm) (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      change (1 + ‖y‖) ^ (-(n + 1)) * |f y - c2B| ≤
        (1 + ‖y‖) ^ (-(n + 1)) * |f y| + |c2B| * (1 + ‖y‖) ^ (-(n + 1))
      have htri : |f y - c2B| ≤ |f y| + |c2B| := abs_sub _ _
      have hpos : 0 ≤ (1 + ‖y‖) ^ (-(n + 1)) := Real.rpow_nonneg (by positivity) _
      nlinarith
    have hball_sq : ∫⁻ y in ball x₀ (2 * r), ENNReal.ofReal ((f y - c2B) ^ 2) ≤
        ENNReal.ofReal ((2 * r) ^ (n + 2 * α) * S ^ 2) := by
      have hle := le_squareCampanatoSeminorm_sq_ball (α := α) (f := f) x₀
        (by positivity : 0 < 2 * r)
      have hmul := mul_le_mul' (le_refl (ENNReal.ofReal ((2 * r) ^ (n + 2 * α)))) hle
      have hcancel : ENNReal.ofReal ((2 * r) ^ (n + 2 * α)) *
          ENNReal.ofReal ((2 * r) ^ (-(n + 2 * α))) = 1 := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
      rw [← mul_assoc, hcancel, one_mul, hS_eq, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)] at hmul
      refine (lintegral_mono fun y ↦ ?_).trans hmul
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
        Real.rpow_two, sq_abs]
    have hfloc_mem2 : MemLp floc 2 volume := by
      refine (memLp_two_iff_integrable_sq_norm
        ((hf.1.aestronglyMeasurable.sub aestronglyMeasurable_const).indicator
          measurableSet_ball)).mpr ?_
      refine ⟨(((hf.1.aestronglyMeasurable.sub aestronglyMeasurable_const).indicator
          measurableSet_ball).norm.pow 2), ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
      have heq : (fun y : E ↦ ENNReal.ofReal (‖floc y‖ ^ 2)) =
          (ball x₀ (2 * r)).indicator (fun y ↦ ENNReal.ofReal ((f y - c2B) ^ 2)) := by
        ext y; by_cases hy : y ∈ ball x₀ (2 * r)
        · simp [floc, hy, Real.norm_eq_abs, sq_abs]
        · simp [floc, hy]
      change ∫⁻ y : E, ENNReal.ofReal (‖floc y‖ ^ 2) < (⊤ : ℝ≥0∞)
      rw [heq, lintegral_indicator measurableSet_ball]
      exact lt_of_le_of_lt hball_sq ENNReal.ofReal_lt_top
    have hfloc_tail := integrable_poisson_tail_of_memLp_two hfloc_mem2
    have hffar_meas : AEStronglyMeasurable ffar volume :=
      (hf.1.aestronglyMeasurable.sub aestronglyMeasurable_const).indicator measurableSet_ball.compl
    have hffar_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-(n + 1)) * |ffar y|) volume := by
      refine hf_sub_tail.mono' (((continuous_const.add continuous_norm).rpow_const fun y ↦
        Or.inl (show (0 : ℝ) < 1 + ‖y‖ by positivity).ne').aestronglyMeasurable.mul
        hffar_meas.norm) (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (abs_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
      by_cases hy : y ∈ (ball x₀ (2 * r))ᶜ <;> simp [ffar, hy]
    -- Pointwise splitting: `|∇ P f|² ≤ 2 (|∇ P floc|² + |∇ P ffar|²)`.
    have hpt_split (x : E) {t : ℝ} (ht : 0 < t) :
        totalGradNormSq (poissonExtension f) x t ≤
          2 * totalGradNormSq (poissonExtension floc) x t +
            2 * totalGradNormSq (poissonExtension ffar) x t := by
      rw [← totalGradNormSq_poissonExtension_sub_const hf.1.aestronglyMeasurable hf_tail c2B x ht]
      have hsum_eq : toUpperHalfSpace (poissonExtension (fun y ↦ f y - c2B)) =ᶠ[
            𝓝 (WithLp.toLp 2 (x, t))]
          fun z ↦ toUpperHalfSpace (poissonExtension floc) z +
            toUpperHalfSpace (poissonExtension ffar) z := by
        filter_upwards [(isOpen_upperHalfSpaceSet E).mem_nhds (show 0 < t from ht)] with z hz
        simp only [toUpperHalfSpace_apply, poissonExtension_def]
        rw [← integral_add (integrable_poissonKernel_mul_of_tail hfloc_mem2.aestronglyMeasurable
            hfloc_tail z.fst hz)
          (integrable_poissonKernel_mul_of_tail hffar_meas hffar_tail z.fst hz)]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only
        rw [← mul_add]; congr 1
        by_cases hy : y ∈ ball x₀ (2 * r) <;> simp [floc, ffar, hy]
      have hd1 := (hasFDerivAt_poissonExtension_of_tail hfloc_mem2.aestronglyMeasurable hfloc_tail
        x ht).differentiableAt
      have hd2 := (hasFDerivAt_poissonExtension_of_tail hffar_meas hffar_tail x ht).differentiableAt
      rw [totalGradNormSq_def, totalGradNormSq_def, totalGradNormSq_def,
        hsum_eq.fderiv_eq, fderiv_fun_add hd1 hd2]
      set a := fderiv ℝ (toUpperHalfSpace (poissonExtension floc)) (WithLp.toLp 2 (x, t))
      set b := fderiv ℝ (toUpperHalfSpace (poissonExtension ffar)) (WithLp.toLp 2 (x, t))
      have hsq : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    -- Local Carleson energy via exact Littlewood–Paley identity.
    have hloc_le : ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
        ENNReal.ofReal (totalGradNormSq (poissonExtension floc) x t * t) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * (2 * r) ^ (n + 2 * α) * S ^ 2) := by
      have hlp := integral_totalGradNormSq_poissonExtension_mul hfloc_mem2
      have hlp_int := integrable_totalGradNormSq_poissonExtension_mul hfloc_mem2
      have hnn : ∀ᵐ p : E × ℝ ∂((volume : Measure E).prod (volume.restrict (Ioi 0))),
          0 ≤ totalGradNormSq (poissonExtension floc) p.1 p.2 * p.2 := by
        have hI : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), 0 < t := ae_restrict_mem measurableSet_Ioi
        have hprod : ∀ᵐ p : E × ℝ ∂((volume : Measure E).prod (volume.restrict (Ioi 0))),
            0 < p.2 := by
          change ∀ᵐ p : E × ℝ ∂((volume : Measure E).prod (volume.restrict (Ioi 0))),
            p.2 ∈ Ioi (0 : ℝ)
          rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_snd)]
          exact .of_forall fun _ ↦ hI
        exact hprod.mono fun p hp ↦ mul_nonneg (totalGradNormSq_nonneg _ _ _) hp.le
      have hfloc_L2 : ∫ x : E, floc x ^ 2 ≤ (2 * r) ^ (n + 2 * α) * S ^ 2 := by
        rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
          ofReal_integral_eq_lintegral_ofReal hfloc_mem2.integrable_sq
            (.of_forall fun _ ↦ sq_nonneg _)]
        have heq : (fun y : E ↦ ENNReal.ofReal (floc y ^ 2)) =
            (ball x₀ (2 * r)).indicator (fun y ↦ ENNReal.ofReal ((f y - c2B) ^ 2)) := by
          ext y; by_cases hy : y ∈ ball x₀ (2 * r) <;> simp [floc, hy]
        rw [heq, lintegral_indicator measurableSet_ball]
        exact hball_sq
      calc ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
              ENNReal.ofReal (totalGradNormSq (poissonExtension floc) x t * t)
        _ ≤ ∫⁻ x : E, ∫⁻ t in Ioi (0 : ℝ),
              ENNReal.ofReal (totalGradNormSq (poissonExtension floc) x t * t) :=
            (setLIntegral_le_lintegral _ _).trans
              (lintegral_mono fun x ↦ lintegral_mono_set Ioo_subset_Ioi_self)
        _ = ∫⁻ p : E × ℝ, ENNReal.ofReal (totalGradNormSq (poissonExtension floc) p.1 p.2 * p.2)
              ∂((volume : Measure E).prod (volume.restrict (Ioi 0))) :=
            (lintegral_prod _ hlp_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal).symm
        _ = ENNReal.ofReal (∫ p : E × ℝ, totalGradNormSq (poissonExtension floc) p.1 p.2 * p.2
              ∂((volume : Measure E).prod (volume.restrict (Ioi 0)))) :=
            (ofReal_integral_eq_lintegral_ofReal hlp_int hnn).symm
        _ = ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x : E, floc x ^ 2) := by
            rw [integral_prod _ hlp_int, hlp]
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (2 * r) ^ (n + 2 * α) * S ^ 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            linarith [mul_le_mul_of_nonneg_left hfloc_L2 (show (0 : ℝ) ≤ 1 / 2 by positivity)]
    -- Far Carleson energy via dyadic exterior tail bound.
    have hfar_pt (x : E) (hx : x ∈ ball x₀ r) {t : ℝ} (ht : 0 < t) :
        totalGradNormSq (poissonExtension ffar) x t ≤
          (C_d * 2 ^ (n + 1) * C_t * r ^ (α - 1) * S) ^ 2 := by
      rw [totalGradNormSq_def, fderiv_poissonExtension_of_tail hffar_meas hffar_tail x ht]
      have hnorm : ‖∫ y : E, ffar y •
          fderiv ℝ (toUpperHalfSpace (fun (a : E) (s : ℝ) ↦ poissonKernel s a))
            (WithLp.toLp 2 (x - y, t))‖ ≤ C_d * 2 ^ (n + 1) * C_t * r ^ (α - 1) * S := by
        have hint_tail : IntegrableOn (fun y : E ↦ ‖y - x₀‖ ^ (-(n + 1)) * |f y - c2B|)
            (ball x₀ (2 * r))ᶜ volume := by
          -- Directly dominated by `C * (1 + ‖y‖)^{-(n + 1)} * |f y - c2B|` on `(ball x₀ (2r))ᶜ`.
          set M : ℝ := (1 + ‖x₀‖ + 2 * r) / (2 * r)
          have hM : 0 < M := by positivity
          have hcont_w : ContinuousOn (fun y : E ↦ ‖y - x₀‖ ^ (-(n + 1))) (ball x₀ (2 * r))ᶜ :=
            ((continuous_id.sub continuous_const).norm.continuousOn.rpow_const fun y hy ↦
              Or.inl <| by
                have hge : 2 * r ≤ ‖y - x₀‖ := by simpa [mem_ball, dist_eq_norm] using hy
                change ‖y - x₀‖ ≠ 0
                linarith)
          refine ((hf_sub_tail.const_mul (M ^ (n + 1))).integrableOn).mono'
            ((hcont_w.aestronglyMeasurable measurableSet_ball.compl).mul
              ((hf.1.aestronglyMeasurable.restrict.sub aestronglyMeasurable_const).norm))
            (ae_restrict_of_forall_mem measurableSet_ball.compl fun y hy ↦ ?_)
          have hy2r : 2 * r ≤ ‖y - x₀‖ := by simpa [mem_ball, dist_eq_norm] using hy
          have h1y : 1 + ‖y‖ ≤ M * ‖y - x₀‖ := by
            have htri : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_le_norm_sub_add y x₀
            have hM1 : 1 ≤ M := (one_le_div (by positivity)).mpr (by linarith [norm_nonneg x₀])
            have hMr : 1 + ‖x₀‖ + 2 * r = M * (2 * r) := (div_mul_cancel₀ _ (by positivity)).symm
            nlinarith [norm_nonneg (y - x₀)]
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)),
            ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          refine (Real.rpow_le_rpow_of_nonpos (by positivity) ((inv_mul_le_iff₀ hM).mpr h1y)
            (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])).trans_eq ?_
          rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hM.le,
            ← Real.rpow_neg hM.le, neg_neg]
        calc ‖∫ y : E, ffar y •
              fderiv ℝ (toUpperHalfSpace (fun (a : E) (s : ℝ) ↦ poissonKernel s a))
                (WithLp.toLp 2 (x - y, t))‖
          _ ≤ ∫ y : E, ‖ffar y •
                fderiv ℝ (toUpperHalfSpace (fun (a : E) (s : ℝ) ↦ poissonKernel s a))
                  (WithLp.toLp 2 (x - y, t))‖ := norm_integral_le_integral_norm _
          _ = ∫ y in (ball x₀ (2 * r))ᶜ, |f y - c2B| *
                ‖fderiv ℝ (toUpperHalfSpace (fun (a : E) (s : ℝ) ↦ poissonKernel s a))
                  (WithLp.toLp 2 (x - y, t))‖ := by
              rw [← integral_indicator measurableSet_ball.compl]
              refine integral_congr_ae (.of_forall fun y ↦ ?_)
              by_cases hy : y ∈ (ball x₀ (2 * r))ᶜ
              · simp [ffar, hy, norm_smul]
              · simp [ffar, hy]
          _ ≤ ∫ y in (ball x₀ (2 * r))ᶜ,
                (C_d * 2 ^ (n + 1)) * (‖y - x₀‖ ^ (-(n + 1)) * |f y - c2B|) := by
              refine setIntegral_mono_on ?_ (hint_tail.const_mul _) measurableSet_ball.compl
                fun y hy ↦ ?_
              · have := (integrable_smul_fderiv_poissonKernel_of_tail
                  hffar_meas hffar_tail x ht).norm.integrableOn (s := (ball x₀ (2 * r))ᶜ)
                refine this.congr_fun (fun y hy ↦ ?_) measurableSet_ball.compl
                simp [ffar, hy, norm_smul]
              · have hy2r : 2 * r ≤ ‖y - x₀‖ := by simpa [mem_ball, dist_eq_norm] using hy
                have hy0 : 0 < ‖y - x₀‖ := by linarith
                have hxr : ‖x - x₀‖ < r := mem_ball_iff_norm.mp hx
                have hlow : (1 / 2 : ℝ) * ‖y - x₀‖ ≤ ‖x - y‖ + t := by
                  have htri := norm_le_norm_sub_add (y - x₀) (x - x₀)
                  rw [show y - x₀ - (x - x₀) = y - x by abel, norm_sub_rev y x] at htri
                  linarith
                have hker : ‖fderiv ℝ (toUpperHalfSpace (fun (a : E) (s : ℝ) ↦ poissonKernel s a))
                    (WithLp.toLp 2 (x - y, t))‖ ≤ C_d * 2 ^ (n + 1) * ‖y - x₀‖ ^ (-(n + 1)) := by
                  refine (hbd_d (x - y) ht).trans ?_
                  rw [mul_assoc]
                  refine mul_le_mul_of_nonneg_left ?_ hC_d.le
                  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hlow
                    (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])).trans_eq ?_
                  rw [Real.mul_rpow (by positivity) (by positivity), one_div,
                    Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg]
                calc |f y - c2B| *
                      ‖fderiv ℝ (toUpperHalfSpace (fun (a : E) (s : ℝ) ↦ poissonKernel s a))
                        (WithLp.toLp 2 (x - y, t))‖
                  _ ≤ |f y - c2B| * (C_d * 2 ^ (n + 1) * ‖y - x₀‖ ^ (-(n + 1))) :=
                      mul_le_mul_of_nonneg_left hker (abs_nonneg _)
                  _ = _ := by ring
          _ = (C_d * 2 ^ (n + 1)) * ∫ y in (ball x₀ (2 * r))ᶜ,
                ‖y - x₀‖ ^ (-(n + 1)) * |f y - c2B| := integral_const_mul _ _
          _ ≤ (C_d * 2 ^ (n + 1)) * (C_t * r ^ (α - 1) * S) :=
              mul_le_mul_of_nonneg_left (hbd_t hf x₀ hr) (by positivity)
          _ = _ := by ring
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hfar_le : ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
        ENNReal.ofReal (totalGradNormSq (poissonExtension ffar) x t * t) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * vB * (C_d * 2 ^ (n + 1) * C_t) ^ 2 *
          r ^ (n + 2 * α) * S ^ 2) := by
      set M_far : ℝ := (C_d * 2 ^ (n + 1) * C_t * r ^ (α - 1) * S) ^ 2
      have hM_far : 0 ≤ M_far := sq_nonneg _
      have ht_int : ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (M_far * t) =
          ENNReal.ofReal (M_far * (r ^ 2 / 2)) := by
        have hint : IntegrableOn (fun t : ℝ ↦ M_far * t) (Ioo 0 r) volume :=
          ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc).mono_set
            Ioo_subset_Icc_self
        rw [← ofReal_integral_eq_lintegral_ofReal hint
            (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ mul_nonneg hM_far ht.1.le),
          integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le hr.le, integral_id]
        ring_nf
      calc ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
              ENNReal.ofReal (totalGradNormSq (poissonExtension ffar) x t * t)
        _ ≤ ∫⁻ _ in ball x₀ r, ENNReal.ofReal (M_far * (r ^ 2 / 2)) :=
            setLIntegral_mono' measurableSet_ball fun x hx ↦
              (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_right (hfar_pt x hx ht.1) ht.1.le)).trans_eq ht_int
        _ = ENNReal.ofReal (M_far * (r ^ 2 / 2)) * volume (ball x₀ r) := setLIntegral_const _ _
        _ = ENNReal.ofReal ((1 / 2 : ℝ) * vB * (C_d * 2 ^ (n + 1) * C_t) ^ 2 *
              r ^ (n + 2 * α) * S ^ 2) := by
            have hvol : volume (ball x₀ r) = ENNReal.ofReal (r ^ n * vB) := by
              rw [Measure.addHaar_ball_of_pos volume x₀ hr, ENNReal.ofReal_mul (by positivity),
                show r ^ n = r ^ finrank ℝ E from Real.rpow_natCast r (finrank ℝ E),
                show ENNReal.ofReal vB = volume (ball (0 : E) 1) from by
                  dsimp only [vB]
                  rw [measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]]
            rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hrp : (r ^ (α - 1)) ^ 2 * r ^ 2 * r ^ n = r ^ (n + 2 * α) := by
              rw [← Real.rpow_natCast (r ^ (α - 1)) 2, ← Real.rpow_mul hr.le,
                ← Real.rpow_natCast r 2, ← Real.rpow_add hr, ← Real.rpow_add hr]
              congr 1; push_cast; ring
            calc M_far * (r ^ 2 / 2) * (r ^ n * vB)
              _ = (1 / 2 : ℝ) * vB * (C_d * 2 ^ (n + 1) * C_t) ^ 2 *
                    ((r ^ (α - 1)) ^ 2 * r ^ 2 * r ^ n) * S ^ 2 := by dsimp [M_far]; ring
              _ = _ := by rw [hrp]
    -- Combine local + far Carleson energy and cancel `r^{-(2α + n)}`.
    have hcomb : ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
        ENNReal.ofReal (totalGradNormSq (poissonExtension f) x t * t) ≤
        ENNReal.ofReal (C_sq * r ^ (n + 2 * α) * S ^ 2) := by
      have hmono : ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
          ENNReal.ofReal (totalGradNormSq (poissonExtension f) x t * t) ≤
          2 * (∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
            ENNReal.ofReal (totalGradNormSq (poissonExtension floc) x t * t)) +
          2 * (∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
            ENNReal.ofReal (totalGradNormSq (poissonExtension ffar) x t * t)) := by
        have hstep (x : E) : ∫⁻ t in Ioo (0 : ℝ) r,
            ENNReal.ofReal (totalGradNormSq (poissonExtension f) x t * t) ≤
            2 * (∫⁻ t in Ioo (0 : ℝ) r,
              ENNReal.ofReal (totalGradNormSq (poissonExtension floc) x t * t)) +
            2 * (∫⁻ t in Ioo (0 : ℝ) r,
              ENNReal.ofReal (totalGradNormSq (poissonExtension ffar) x t * t)) := by
          calc ∫⁻ t in Ioo (0 : ℝ) r,
                  ENNReal.ofReal (totalGradNormSq (poissonExtension f) x t * t)
            _ ≤ ∫⁻ t in Ioo (0 : ℝ) r,
                  (2 * ENNReal.ofReal (totalGradNormSq (poissonExtension floc) x t * t) +
                    2 * ENNReal.ofReal (totalGradNormSq (poissonExtension ffar) x t * t)) := by
                refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
                have h1 := mul_le_mul_of_nonneg_right (hpt_split x ht.1) ht.1.le
                have h2 : (2 * totalGradNormSq (poissonExtension floc) x t +
                    2 * totalGradNormSq (poissonExtension ffar) x t) * t =
                    2 * (totalGradNormSq (poissonExtension floc) x t * t) +
                    2 * (totalGradNormSq (poissonExtension ffar) x t * t) := by ring
                rw [h2] at h1
                refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
                have hnn1 : 0 ≤ 2 * (totalGradNormSq (poissonExtension floc) x t * t) :=
                  mul_nonneg zero_le_two (mul_nonneg (totalGradNormSq_nonneg _ _ _) ht.1.le)
                have hnn2 : 0 ≤ 2 * (totalGradNormSq (poissonExtension ffar) x t * t) :=
                  mul_nonneg zero_le_two (mul_nonneg (totalGradNormSq_nonneg _ _ _) ht.1.le)
                rw [ENNReal.ofReal_add hnn1 hnn2, ENNReal.ofReal_mul zero_le_two,
                  ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
            _ = _ := by
                rw [lintegral_add_left' ?_, lintegral_const_mul' _ _ (by norm_num),
                  lintegral_const_mul' _ _ (by norm_num)]
                -- measurability of `t ↦ 2 * ofReal (totalGradNormSq (P floc) x t * t)`
                have hcont : ContinuousOn (fun t : ℝ ↦
                    totalGradNormSq (poissonExtension floc) x t * t) (Ioo 0 r) :=
                  (((isHarmonicOnUpperHalfSpace_poissonExtension_of_tail
                      hfloc_mem2.aestronglyMeasurable
                      hfloc_tail).gradient.continuousOn.norm.pow 2).comp
                    ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
                      (continuous_const.prodMk continuous_id)).continuousOn
                    fun (t : ℝ) (ht : t ∈ Ioo 0 r) ↦ ht.1).congr
                      (fun t _ ↦ totalGradNormSq_eq_norm_gradient_sq _ x t)
                    |>.mul continuousOn_id
                exact (hcont.aestronglyMeasurable
                  measurableSet_Ioo).aemeasurable.ennreal_ofReal.const_mul 2
        calc ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r, _
          _ ≤ ∫⁻ x in ball x₀ r,
                (2 * (∫⁻ t in Ioo (0 : ℝ) r,
                  ENNReal.ofReal (totalGradNormSq (poissonExtension floc) x t * t)) +
                 2 * (∫⁻ t in Ioo (0 : ℝ) r,
                  ENNReal.ofReal (totalGradNormSq (poissonExtension ffar) x t * t))) :=
              setLIntegral_mono' measurableSet_ball fun x _ ↦ hstep x
          _ = _ := by
              rw [lintegral_add_left' ?_, lintegral_const_mul' _ _ (by norm_num),
                lintegral_const_mul' _ _ (by norm_num)]
              have hcont_p : ContinuousOn (fun p : E × ℝ ↦
                  totalGradNormSq (poissonExtension floc) p.1 p.2 * p.2) (Set.univ ×ˢ Ioo 0 r) :=
                (((isHarmonicOnUpperHalfSpace_poissonExtension_of_tail
                    hfloc_mem2.aestronglyMeasurable
                    hfloc_tail).gradient.continuousOn.norm.pow 2).comp
                  (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.continuousOn
                  fun (p : E × ℝ) (hp : p ∈ Set.univ ×ˢ Ioo (0 : ℝ) r) ↦ hp.2.1).congr
                    (fun p _ ↦ totalGradNormSq_eq_norm_gradient_sq _ p.1 p.2)
                  |>.mul continuousOn_snd
              have hmeas_p : AEMeasurable (fun p : E × ℝ ↦
                  ENNReal.ofReal (totalGradNormSq (poissonExtension floc) p.1 p.2 * p.2))
                  ((volume.restrict (ball x₀ r)).prod (volume.restrict (Ioo 0 r))) := by
                have h1 := (hcont_p.aestronglyMeasurable
                  (μ := (volume : Measure E).prod (volume : Measure ℝ))
                  (MeasurableSet.univ.prod measurableSet_Ioo)).aemeasurable.ennreal_ofReal
                rw [← Measure.prod_restrict, Measure.restrict_univ] at h1
                exact h1.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
              exact hmeas_p.lintegral_prod_right'.const_mul 2
      refine hmono.trans ?_
      have h2l := mul_le_mul' (le_refl (2 : ℝ≥0∞)) hloc_le
      have h2f := mul_le_mul' (le_refl (2 : ℝ≥0∞)) hfar_le
      refine (add_le_add h2l h2f).trans_eq ?_
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      rw [Real.mul_rpow zero_le_two hr.le]
      dsimp only [C_sq]; ring
    calc ENNReal.ofReal (r ^ (-(2 * α + n))) *
          ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
            ENNReal.ofReal (totalGradNormSq (poissonExtension f) x t * t)
      _ ≤ ENNReal.ofReal (r ^ (-(2 * α + n))) *
            ENNReal.ofReal (C_sq * r ^ (n + 2 * α) * S ^ 2) := mul_le_mul' le_rfl hcomb
      _ = ENNReal.ofReal (C_sq * S ^ 2) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
          congr 1
          have hcancel : r ^ (-(2 * α + n)) * r ^ (n + 2 * α) = 1 := by
            rw [← Real.rpow_add hr, show -(2 * α + n) + (n + 2 * α) = 0 by ring, Real.rpow_zero]
          calc r ^ (-(2 * α + n)) * (C_sq * r ^ (n + 2 * α) * S ^ 2)
            _ = C_sq * (r ^ (-(2 * α + n)) * r ^ (n + 2 * α)) * S ^ 2 := by ring
            _ = C_sq * S ^ 2 := by rw [hcancel, mul_one]
  · rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      Real.mul_rpow hC_sq.le (sq_nonneg S), ← Real.sqrt_eq_rpow,
      ← Real.rpow_natCast S 2, ← Real.rpow_mul ENNReal.toReal_nonneg]
    push_cast; norm_num; rfl

/-- **Forward membership**: for `[Nontrivial E]` and `α < 1`, `f ∈ ℒ_{2, n + 2α}(E)` implies
`poissonExtension f ∈ H^{α, 2}(E × (0, ∞))`. -/
theorem memHarmonicCarleson_poissonExtension [Nontrivial E] {α : ℝ}
    (hα_lt : α < 1) {f : E → ℝ} (hf : MemSquareCampanato α f) :
    MemHarmonicCarleson α (poissonExtension f) := by
  refine ⟨isHarmonicOnUpperHalfSpace_poissonExtension hα_lt hf, ?_⟩
  obtain ⟨C, _, hle⟩ := harmonicCarlesonSeminorm_poissonExtension_le (E := E) hα_lt
  exact lt_of_le_of_lt (hle hf) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)

end ForwardCarleson

end MeasureTheory
