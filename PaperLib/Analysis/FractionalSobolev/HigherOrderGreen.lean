module

public import PaperLib.Analysis.FractionalSobolev.FractionalLaplacian
public import TauCeti.Analysis.PDE.GreenFunction.Ball

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Higher-Order Fractional Laplacians and Polyharmonic Ball Kernels

For finite-dimensional real normed and inner product spaces `E`, this module develops higher-order
centered finite differences, the higher-order pointwise fractional Laplacian `(-Δ)^s` for any
order `s > 0`, and the explicit polyharmonic unit-ball Green, auxiliary, and Poisson kernels:

1. **Higher-order centered finite differences (`higherOrderCenteredDiff`)**:
   for `h : ℕ` and `u : E → F`, the symmetric `2h`-order difference
   `Δ_Y^h u(x) = ∑ k ∈ [-h, h], (-1)^k binom(2h, h - k) u(x + k Y)` satisfies linearity,
   vanishing on constants (`1 ≤ h`), directional evenness `Δ_{-Y}^h u(x) = Δ_Y^h u(x)`,
   translation equivariance, dilation equivariance, and reduces for `h = 1` to the classical
   second difference `2 u(x) - u(x + Y) - u(x - Y)`.
2. **Symbol normalization and higher-order fractional Laplacian (`higherOrderFracLaplacian`)**:
   for `1 ≤ n`, `1 ≤ h`, and `0 < s < h`, the Fourier symbol integral
   `∫ Y, 4^h sin(π Y_0)^{2h} / ‖Y‖^{n + 2s} dY` converges absolutely and is strictly positive,
   yielding a strictly positive normalization constant `higherOrderFracLaplacianConst n s h`
   matching `MeasureTheory.fractionalKernelConst n (2s) / 2` at `h = 1`. Consequently, for
   `0 < s < 1`, `higherOrderFracLaplacian s u x` coincides with
   `TauCeti.RealFracSobolev.fracLaplacianPointwise s u x`, while for all `s : ℝ` it enjoys
   linearity, vanishing on constants, translation equivariance, and `r^{2s}` dilation scaling.
3. **Polyharmonic unit-ball Green kernel (`polyharmonicBallGreen`)**:
   defined via the radial-boundary ratio
   `ρ(x, y) = max(0, 1 - ‖x‖²) max(0, 1 - ‖y‖²) / ‖x - y‖²` and the incomplete beta integral
   `∫ η ∈ (0, ρ(x, y)), η^{s - 1} (η + 1)^{-n/2} dη`. It is symmetric, nonnegative, strictly
   positive in the open ball off the diagonal (`Nontrivial E`, `s > 0`), vanishes outside the open
   unit ball, and at `s = 1` (`3 ≤ n`) agrees identically on the unit ball off the diagonal with
   `TauCeti.ballGreenKernel n x y`.
4. **Reflection bracket, auxiliary kernel, and Poisson kernel**:
   `polyharmonicBallBracket`, `polyharmonicBallAux`, `polyharmonicBallPoissonConst`, and
   `polyharmonicBallPoisson`, together with sharp Euclidean bracket lower bounds, support
   vanishing, and sign laws on `‖x‖ < 1 < ‖y‖` governed by `(-1)^{⌊s⌋}`.

## Main declarations

* `FractionalSobolev.higherOrderCenteredDiff`,
  `FractionalSobolev.higherOrderCenteredDiff_one`,
  `FractionalSobolev.higherOrderCenteredDiff_const`,
  `FractionalSobolev.higherOrderCenteredDiff_neg_dir`,
  `FractionalSobolev.higherOrderCenteredDiff_comp_smul`:
  higher-order centered finite differences and algebraic/symmetry identities.
* `FractionalSobolev.higherOrderCenteredDiffSymbolNorm`,
  `FractionalSobolev.higherOrderCenteredDiffSymbolNorm_pos`,
  `FractionalSobolev.higherOrderFracLaplacianConst`,
  `FractionalSobolev.higherOrderFracLaplacianConst_pos`,
  `FractionalSobolev.higherOrderFracLaplacian`,
  `FractionalSobolev.higherOrderFracLaplacian_eq_fracLaplacianPointwise`,
  `FractionalSobolev.higherOrderFracLaplacian_comp_smul`:
  symbol normalization, higher-order fractional Laplacian, agreement with `fracLaplacianPointwise`
  for `0 < s < 1`, and dilation scaling.
* `FractionalSobolev.polyharmonicBallGreenConst`,
  `FractionalSobolev.polyharmonicBallRatio`,
  `FractionalSobolev.one_add_polyharmonicBallRatio_eq`,
  `FractionalSobolev.polyharmonicBallGreen`,
  `FractionalSobolev.polyharmonicBallGreen_pos`,
  `FractionalSobolev.polyharmonicBallGreen_one_eq_ballGreenKernel`:
  polyharmonic unit-ball Green kernel and exact identification with `TauCeti.ballGreenKernel` at
  `s = 1` for `3 ≤ n`.
* `FractionalSobolev.polyharmonicBallBracket`,
  `FractionalSobolev.one_sub_norm_mul_le_polyharmonicBallBracket`,
  `FractionalSobolev.one_sub_radius_le_polyharmonicBallBracket`,
  `FractionalSobolev.polyharmonicBallAux`,
  `FractionalSobolev.polyharmonicBallPoissonConst`,
  `FractionalSobolev.polyharmonicBallPoisson`,
  `FractionalSobolev.polyharmonicBallPoisson_pos`:
  reflection bracket estimates, auxiliary kernel, and exterior polyharmonic Poisson kernel with
  alternating sign laws.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace FractionalSobolev

/-! ### Higher-Order Centered Finite Differences -/

section HigherOrderCenteredDiff

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Higher-order symmetric centered finite difference of order `h` of `u : E → F` at `x` in
direction `Y`:
`Δ_Y^h u(x) = ∑ k ∈ Finset.Icc (-h) h, (-1)^k binom(2h, h - k) • u(x + k • Y)`. -/
def higherOrderCenteredDiff (h : ℕ) (u : E → F) (x Y : E) : F :=
  ∑ k ∈ Finset.Icc (-(h : ℤ)) h,
    ((-1 : ℝ) ^ k * ((2 * h).choose (h - k).toNat : ℝ)) • u (x + (k : ℝ) • Y)

/-- Definitional formula for `higherOrderCenteredDiff`. -/
theorem higherOrderCenteredDiff_def (h : ℕ) (u : E → F) (x Y : E) :
    higherOrderCenteredDiff h u x Y =
      ∑ k ∈ Finset.Icc (-(h : ℤ)) h,
        ((-1 : ℝ) ^ k * ((2 * h).choose (h - k).toNat : ℝ)) • u (x + (k : ℝ) • Y) := by rfl

@[simp]
theorem higherOrderCenteredDiff_zero (u : E → F) (x Y : E) :
    higherOrderCenteredDiff 0 u x Y = u x := by
  rw [higherOrderCenteredDiff_def]
  simp

theorem higherOrderCenteredDiff_one (u : E → F) (x Y : E) :
    higherOrderCenteredDiff 1 u x Y = (2 : ℝ) • u x - u (x + Y) - u (x - Y) := by
  rw [higherOrderCenteredDiff_def]
  have hIcc : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Nat.cast_one]
  have h0 : ((-1 : ℝ) ^ (0 : ℤ) * ((2 * 1).choose (1 - 0 : ℤ).toNat : ℝ)) •
      u (x + ((0 : ℤ) : ℝ) • Y) = (2 : ℝ) • u x := by
    norm_num
  have hneg1 : ((-1 : ℝ) ^ (-1 : ℤ) * ((2 * 1).choose (1 - (-1 : ℤ)).toNat : ℝ)) •
      u (x + ((-1 : ℤ) : ℝ) • Y) = -u (x - Y) := by
    have hc : (1 - (-1 : ℤ)).toNat = 2 := by decide
    rw [hc]
    norm_num [sub_eq_add_neg]
  have hpos1 : ((-1 : ℝ) ^ (1 : ℤ) * ((2 * 1).choose (1 - (1 : ℤ)).toNat : ℝ)) •
      u (x + ((1 : ℤ) : ℝ) • Y) = -u (x + Y) := by
    have hc : (1 - (1 : ℤ)).toNat = 0 := by decide
    rw [hc]
    norm_num
  rw [hneg1, h0, hpos1]
  abel

@[simp]
theorem higherOrderCenteredDiff_zero_fun (h : ℕ) (x Y : E) :
    higherOrderCenteredDiff h (0 : E → F) x Y = 0 := by
  simp [higherOrderCenteredDiff_def]

/-- For `1 ≤ h`, `higherOrderCenteredDiff h` annihilates constant functions. -/
theorem higherOrderCenteredDiff_const {h : ℕ} (hh : 1 ≤ h) (c : F) (x Y : E) :
    higherOrderCenteredDiff h (fun _ ↦ c) x Y = 0 := by
  rw [higherOrderCenteredDiff_def, ← Finset.sum_smul]
  suffices hsum :
      ∑ k ∈ Finset.Icc (-(h : ℤ)) h,
        (-1 : ℝ) ^ k * ((2 * h).choose (h - k).toNat : ℝ) = 0 by
    rw [hsum, zero_smul]
  have hbij :
      ∑ k ∈ Finset.Icc (-(h : ℤ)) h,
          (-1 : ℝ) ^ k * ((2 * h).choose (h - k).toNat : ℝ) =
        ∑ m ∈ Finset.range (2 * h + 1),
          (-1 : ℝ) ^ ((h : ℤ) - m) * ((2 * h).choose m : ℝ) := by
    refine Finset.sum_nbij' (fun k : ℤ ↦ (h - k).toNat) (fun m : ℕ ↦ (h : ℤ) - m)
      ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · intro m hm
      rw [Finset.mem_range] at hm
      rw [Finset.mem_Icc]
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      omega
    · intro m _
      simp
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hkm : ((h : ℤ) - ↑(h - k).toNat) = k := by omega
      rw [hkm]
  rw [hbij]
  have hpow : ∀ m : ℕ,
      (-1 : ℝ) ^ ((h : ℤ) - m) * ((2 * h).choose m : ℝ) =
        (-1 : ℝ) ^ h * ((-1 : ℝ) ^ m * ((2 * h).choose m : ℝ)) := fun m ↦ by
    rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast, zpow_natCast,
      div_eq_mul_inv, show ((-1 : ℝ) ^ m)⁻¹ = (-1 : ℝ) ^ m by rw [← inv_pow]; norm_num]
    ring
  simp_rw [hpow, ← Finset.mul_sum]
  have halt :
      (∑ m ∈ Finset.range (2 * h + 1), (-1 : ℝ) ^ m * ((2 * h).choose m : ℝ)) = 0 := by
    have hz := Int.alternating_sum_range_choose_of_ne (n := 2 * h) (by omega)
    exact_mod_cast hz
  rw [halt, mul_zero]

@[simp]
theorem higherOrderCenteredDiff_neg (h : ℕ) (u : E → F) (x Y : E) :
    higherOrderCenteredDiff h (-u) x Y = -higherOrderCenteredDiff h u x Y := by
  simp only [higherOrderCenteredDiff_def, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]

theorem higherOrderCenteredDiff_add (h : ℕ) (u v : E → F) (x Y : E) :
    higherOrderCenteredDiff h (u + v) x Y =
      higherOrderCenteredDiff h u x Y + higherOrderCenteredDiff h v x Y := by
  simp only [higherOrderCenteredDiff_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem higherOrderCenteredDiff_sub (h : ℕ) (u v : E → F) (x Y : E) :
    higherOrderCenteredDiff h (u - v) x Y =
      higherOrderCenteredDiff h u x Y - higherOrderCenteredDiff h v x Y := by
  simp only [higherOrderCenteredDiff_def, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem higherOrderCenteredDiff_const_smul (h : ℕ) (c : ℝ) (u : E → F) (x Y : E) :
    higherOrderCenteredDiff h (c • u) x Y = c • higherOrderCenteredDiff h u x Y := by
  simp only [higherOrderCenteredDiff_def, Pi.smul_apply, smul_comm _ c, Finset.smul_sum]

theorem higherOrderCenteredDiff_finset_sum {ι : Type*} (s : Finset ι) (h : ℕ)
    (u : ι → E → F) (x Y : E) :
    higherOrderCenteredDiff h (∑ i ∈ s, u i) x Y =
      ∑ i ∈ s, higherOrderCenteredDiff h (u i) x Y := by
  simp only [higherOrderCenteredDiff_def, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_comm

/-- Directional symmetry: `Δ_{-Y}^h u(x) = Δ_Y^h u(x)`. -/
theorem higherOrderCenteredDiff_neg_dir (h : ℕ) (u : E → F) (x Y : E) :
    higherOrderCenteredDiff h u x (-Y) = higherOrderCenteredDiff h u x Y := by
  rw [higherOrderCenteredDiff_def, higherOrderCenteredDiff_def]
  refine Finset.sum_nbij' (fun k : ℤ ↦ -k) (fun k : ℤ ↦ -k) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  · intro k _; simp
  · intro k _; simp
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hle : (h - k).toNat ≤ 2 * h := by omega
    have hsub : 2 * h - (h - k).toNat = (h - (-k)).toNat := by omega
    have hchoose : (2 * h).choose (h - k).toNat = (2 * h).choose (h - (-k)).toNat := by
      rw [← Nat.choose_symm hle, hsub]
    have hzpow : (-1 : ℝ) ^ k = (-1 : ℝ) ^ (-k) := by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
    have hvec : x + (k : ℝ) • (-Y) = x + ((-k : ℤ) : ℝ) • Y := by
      push_cast
      rw [neg_smul, smul_neg]
    rw [hchoose, hzpow, hvec]

theorem higherOrderCenteredDiff_comp_add (h : ℕ) (u : E → F) (x Y z : E) :
    higherOrderCenteredDiff h (fun y ↦ u (y + z)) x Y =
      higherOrderCenteredDiff h u (x + z) Y := by
  simp only [higherOrderCenteredDiff_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_right_comm]

theorem higherOrderCenteredDiff_comp_smul (h : ℕ) (r : ℝ) (u : E → F) (x Y : E) :
    higherOrderCenteredDiff h (fun y ↦ u (r • y)) x Y =
      higherOrderCenteredDiff h u (r • x) (r • Y) := by
  simp only [higherOrderCenteredDiff_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_add, smul_comm r (k : ℝ) Y]

end HigherOrderCenteredDiff

/-! ### Symbol Normalization and Higher-Order Fractional Laplacian -/

section HigherOrderFracLaplacian

/-- Fourier symbol normalization integral `∫ Y : ℝⁿ, 4^h sin(π Y₀)^{2h} / ‖Y‖^{n + 2s} dY`
for the `h`-th order centered-difference realization of `(-Δ)^s` (returning `0` when `n = 0`). -/
def higherOrderCenteredDiffSymbolNorm (n : ℕ) (s : ℝ) (h : ℕ) : ℝ :=
  if hn : n = 0 then 0
  else ∫ Y : EuclideanSpace ℝ (Fin n),
    (4 : ℝ) ^ h * (Real.sin (Real.pi * Y ⟨0, Nat.pos_of_ne_zero hn⟩)) ^ (2 * h) /
      ‖Y‖ ^ ((n : ℝ) + 2 * s)

/-- Definitional formula for `higherOrderCenteredDiffSymbolNorm`. -/
theorem higherOrderCenteredDiffSymbolNorm_def (n : ℕ) (s : ℝ) (h : ℕ) :
    higherOrderCenteredDiffSymbolNorm n s h =
      if hn : n = 0 then 0
      else ∫ Y : EuclideanSpace ℝ (Fin n),
        (4 : ℝ) ^ h * (Real.sin (Real.pi * Y ⟨0, Nat.pos_of_ne_zero hn⟩)) ^ (2 * h) /
          ‖Y‖ ^ ((n : ℝ) + 2 * s) := by rfl

theorem higherOrderCenteredDiffSymbolNorm_nonneg (n : ℕ) (s : ℝ) (h : ℕ) :
    0 ≤ higherOrderCenteredDiffSymbolNorm n s h := by
  rw [higherOrderCenteredDiffSymbolNorm_def]
  split_ifs with hn
  · exact le_rfl
  · refine integral_nonneg fun Y ↦ ?_
    have hsin : 0 ≤ (Real.sin (Real.pi * Y ⟨0, Nat.pos_of_ne_zero hn⟩)) ^ (2 * h) := by
      rw [pow_mul]
      positivity
    positivity

private theorem integrable_higherOrderCenteredDiffSymbol_integrand {n h : ℕ} (hn : 1 ≤ n)
    (hh : 1 ≤ h) {s : ℝ} (hs₀ : 0 < s) (hs : s < h) :
    Integrable (fun Y : EuclideanSpace ℝ (Fin n) ↦
      (4 : ℝ) ^ h * (Real.sin (Real.pi * Y ⟨0, by omega⟩)) ^ (2 * h) /
        ‖Y‖ ^ ((n : ℝ) + 2 * s)) volume := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun Y ↦
    (4 : ℝ) ^ h * (Real.sin (Real.pi * Y i₀)) ^ (2 * h) / ‖Y‖ ^ ((n : ℝ) + 2 * s)
  have hm : AEStronglyMeasurable f volume := by
    have hc : Continuous (fun Y : EuclideanSpace ℝ (Fin n) ↦
        (4 : ℝ) ^ h * (Real.sin (Real.pi * Y i₀)) ^ (2 * h)) := by
      have hcoord : Continuous (fun Y : EuclideanSpace ℝ (Fin n) ↦ Y i₀) :=
        PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i₀
      fun_prop
    have hpow : Measurable (fun Y : EuclideanSpace ℝ (Fin n) ↦ (‖Y‖ ^ ((n : ℝ) + 2 * s))⁻¹) :=
      (measurable_norm.pow_const _).inv
    exact (hc.aestronglyMeasurable.mul hpow.aestronglyMeasurable).congr
      (.of_forall fun Y ↦ (div_eq_mul_inv _ _).symm)
  have hball : IntegrableOn f (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) volume := by
    have hdom : IntegrableOn (fun Y : EuclideanSpace ℝ (Fin n) ↦
        (4 : ℝ) ^ h * Real.pi ^ (2 * h) * ‖Y‖ ^ (2 * (h : ℝ) - (n : ℝ) - 2 * s))
        (ball (0 : EuclideanSpace ℝ (Fin n)) 2) volume := by
      refine (TauCeti.integrableOn_norm_rpow_ball (E := EuclideanSpace ℝ (Fin n)) (mu := volume)
        (R := 2) (s := 2 * (h : ℝ) - (n : ℝ) - 2 * s) ?_).const_mul _
      rw [finrank_euclideanSpace_fin]
      linarith
    refine (hdom.mono_set closedBall_subset_ball_two).mono' hm.restrict
      (.of_forall fun Y ↦ ?_)
    have hf_nn : 0 ≤ f Y := by
      have hsin : 0 ≤ (Real.sin (Real.pi * Y i₀)) ^ (2 * h) := by rw [pow_mul]; positivity
      dsimp only [f]
      positivity
    rw [Real.norm_of_nonneg hf_nn]
    by_cases hY : Y = 0
    · subst hY
      have h2h : 2 * h ≠ 0 := by omega
      simp only [f, PiLp.zero_apply, mul_zero, Real.sin_zero, zero_pow h2h, norm_zero, zero_div]
      positivity
    · have hYn : 0 < ‖Y‖ := norm_pos_iff.mpr hY
      have hcoord_le : |Y i₀| ≤ ‖Y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le Y i₀
      have hsin_le : |Real.sin (Real.pi * Y i₀)| ≤ Real.pi * ‖Y‖ :=
        Real.abs_sin_le_abs.trans <| by
          rw [abs_mul, abs_of_pos Real.pi_pos]
          gcongr
      have hsin_pow : (Real.sin (Real.pi * Y i₀)) ^ (2 * h) ≤ (Real.pi * ‖Y‖) ^ (2 * h) := by
        rw [pow_mul, ← sq_abs, ← pow_mul]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin_le (2 * h)
      have hexp : (2 * (h : ℝ)) - ((n : ℝ) + 2 * s) = 2 * (h : ℝ) - (n : ℝ) - 2 * s := by ring
      calc f Y
          ≤ (4 : ℝ) ^ h * (Real.pi * ‖Y‖) ^ (2 * h) / ‖Y‖ ^ ((n : ℝ) + 2 * s) := by
            dsimp only [f]; gcongr
        _ = (4 : ℝ) ^ h * Real.pi ^ (2 * h) *
              (‖Y‖ ^ (2 * (h : ℝ)) / ‖Y‖ ^ ((n : ℝ) + 2 * s)) := by
            rw [mul_pow, ← Real.rpow_natCast ‖Y‖ (2 * h), Nat.cast_mul, Nat.cast_ofNat]
            ring
        _ = (4 : ℝ) ^ h * Real.pi ^ (2 * h) * ‖Y‖ ^ (2 * (h : ℝ) - (n : ℝ) - 2 * s) := by
            rw [← Real.rpow_sub hYn, hexp]
  have hcompl : IntegrableOn f (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ volume := by
    have hdom : IntegrableOn (fun Y : EuclideanSpace ℝ (Fin n) ↦
        (4 : ℝ) ^ h * ‖Y‖ ^ (-((n : ℝ) + 2 * s)))
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ volume := by
      refine ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
        (E := EuclideanSpace ℝ (Fin n)) (mu := volume) (R := 1) zero_lt_one).mpr ?_).const_mul _
      rw [finrank_euclideanSpace_fin]
      linarith
    refine hdom.mono' hm.restrict (.of_forall fun Y ↦ ?_)
    have hf_nn : 0 ≤ f Y := by
      have hsin : 0 ≤ (Real.sin (Real.pi * Y i₀)) ^ (2 * h) := by rw [pow_mul]; positivity
      dsimp only [f]
      positivity
    rw [Real.norm_of_nonneg hf_nn]
    have hsin_le : (Real.sin (Real.pi * Y i₀)) ^ (2 * h) ≤ 1 := by
      rw [pow_mul, ← sq_abs, ← pow_mul]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
    calc f Y
        ≤ (4 : ℝ) ^ h * 1 / ‖Y‖ ^ ((n : ℝ) + 2 * s) := by dsimp only [f]; gcongr
      _ = (4 : ℝ) ^ h * ‖Y‖ ^ (-((n : ℝ) + 2 * s)) := by
          rw [mul_one, div_eq_mul_inv, Real.rpow_neg (norm_nonneg Y)]
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)]
  exact hball.union hcompl
where
  closedBall_subset_ball_two : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ ball 0 2 :=
    closedBall_subset_ball (by norm_num)

/-- For `1 ≤ n`, `1 ≤ h`, and `0 < s < h`, the symbol integral
`higherOrderCenteredDiffSymbolNorm n s h` is strictly positive. -/
theorem higherOrderCenteredDiffSymbolNorm_pos {n h : ℕ} (hn : 1 ≤ n) (hh : 1 ≤ h) {s : ℝ}
    (hs₀ : 0 < s) (hs : s < h) :
    0 < higherOrderCenteredDiffSymbolNorm n s h := by
  have hn0 : n ≠ 0 := by omega
  rw [higherOrderCenteredDiffSymbolNorm_def]
  split_ifs with h0
  · exact absurd h0 hn0
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun Y ↦
    (4 : ℝ) ^ h * (Real.sin (Real.pi * Y i₀)) ^ (2 * h) / ‖Y‖ ^ ((n : ℝ) + 2 * s)
  have hint : Integrable f volume :=
    integrable_higherOrderCenteredDiffSymbol_integrand hn hh hs₀ hs
  have hf_nn : ∀ Y : EuclideanSpace ℝ (Fin n), 0 ≤ f Y := fun Y ↦ by
    have hsin : 0 ≤ (Real.sin (Real.pi * Y i₀)) ^ (2 * h) := by rw [pow_mul]; positivity
    dsimp only [f]
    positivity
  let Y₀ : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • EuclideanSpace.single i₀ 1
  have hY₀_coord : Y₀ i₀ = 1 / 2 := by
    simp [Y₀, PiLp.smul_apply, EuclideanSpace.single]
  have hY₀_norm : ‖Y₀‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]
  let B : Set (EuclideanSpace ℝ (Fin n)) := ball Y₀ (1 / 4)
  have hB_meas : MeasurableSet B := isOpen_ball.measurableSet
  have hB_pos : 0 < volume.real B :=
    ENNReal.toReal_pos (measure_ball_pos volume Y₀ (by norm_num : (0 : ℝ) < 1 / 4)).ne'
      measure_ball_ne_top
  have hlower : ∀ Y ∈ B, (1 : ℝ) ≤ f Y := fun Y hY ↦ by
    have hdist : ‖Y - Y₀‖ < 1 / 4 := by simpa [B, mem_ball, dist_eq_norm] using hY
    have hcoord_diff : |Y i₀ - Y₀ i₀| < 1 / 4 := by
      have h1 : |Y i₀ - Y₀ i₀| ≤ ‖Y - Y₀‖ := by
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (Y - Y₀) i₀
      exact h1.trans_lt hdist
    have hcoord_bounds : 1 / 4 ≤ Y i₀ ∧ Y i₀ ≤ 3 / 4 := by
      rw [hY₀_coord, abs_lt] at hcoord_diff
      constructor <;> linarith
    have hsin_ge : 1 / 2 ≤ Real.sin (Real.pi * Y i₀) := by
      rcases le_total (Y i₀) (1 / 2) with hhalf | hhalf
      · have hj := Real.mul_le_sin (x := Real.pi * Y i₀)
          (mul_nonneg Real.pi_pos.le (by linarith [hcoord_bounds.1]))
          (by nlinarith [Real.pi_pos])
        calc (1 / 2 : ℝ) = (2 / Real.pi) * (Real.pi * (1 / 4)) := by field_simp; ring
          _ ≤ (2 / Real.pi) * (Real.pi * Y i₀) := by gcongr; exact hcoord_bounds.1
          _ ≤ Real.sin (Real.pi * Y i₀) := hj
      · have hsym : Real.sin (Real.pi * Y i₀) = Real.sin (Real.pi * (1 - Y i₀)) := by
          rw [mul_sub, mul_one, Real.sin_pi_sub]
        have hj := Real.mul_le_sin (x := Real.pi * (1 - Y i₀))
          (mul_nonneg Real.pi_pos.le (by linarith [hcoord_bounds.2]))
          (by nlinarith [Real.pi_pos])
        rw [hsym]
        calc (1 / 2 : ℝ) = (2 / Real.pi) * (Real.pi * (1 / 4)) := by field_simp; ring
          _ ≤ (2 / Real.pi) * (Real.pi * (1 - Y i₀)) := by
              gcongr; linarith [hcoord_bounds.2]
          _ ≤ Real.sin (Real.pi * (1 - Y i₀)) := hj
    have hnorm_le : ‖Y‖ ≤ 1 := by
      have h1 := norm_le_norm_sub_add Y Y₀
      linarith
    have hnorm_pos : 0 < ‖Y‖ := by
      have h1 := norm_sub_norm_le Y₀ Y
      rw [norm_sub_rev] at h1
      linarith
    have hpow_le : ‖Y‖ ^ ((n : ℝ) + 2 * s) ≤ 1 :=
      Real.rpow_le_one hnorm_pos.le hnorm_le (by positivity)
    have hsin_pow : (1 / 2 : ℝ) ^ (2 * h) ≤ (Real.sin (Real.pi * Y i₀)) ^ (2 * h) :=
      pow_le_pow_left₀ (by norm_num) hsin_ge (2 * h)
    have hnum_ge : (1 : ℝ) ≤ (4 : ℝ) ^ h * (Real.sin (Real.pi * Y i₀)) ^ (2 * h) := by
      have h4 : (4 : ℝ) ^ h * (1 / 2 : ℝ) ^ (2 * h) = 1 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← mul_pow]
        norm_num
      calc (1 : ℝ) = (4 : ℝ) ^ h * (1 / 2 : ℝ) ^ (2 * h) := h4.symm
        _ ≤ (4 : ℝ) ^ h * (Real.sin (Real.pi * Y i₀)) ^ (2 * h) := by gcongr
    have hden_pos : 0 < ‖Y‖ ^ ((n : ℝ) + 2 * s) := Real.rpow_pos_of_pos hnorm_pos _
    calc (1 : ℝ) = 1 / 1 := by norm_num
      _ ≤ (4 : ℝ) ^ h * (Real.sin (Real.pi * Y i₀)) ^ (2 * h) / ‖Y‖ ^ ((n : ℝ) + 2 * s) :=
          div_le_div₀ (by positivity) hnum_ge hden_pos hpow_le
  have hint_B : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) B volume :=
    integrableOn_const measure_ball_lt_top.ne
  calc (0 : ℝ) < volume.real B := hB_pos
    _ = ∫ _ in B, (1 : ℝ) := by simp
    _ ≤ ∫ Y in B, f Y := setIntegral_mono_on hint_B hint.integrableOn hB_meas hlower
    _ ≤ ∫ Y : EuclideanSpace ℝ (Fin n), f Y := setIntegral_le_integral hint (.of_forall hf_nn)

/-- Normalization constant `C_{n, s, h}` of the `h`-th order fractional Laplacian on `ℝⁿ`. At
`h = 1`, it equals `MeasureTheory.fractionalKernelConst n (2 * s) / 2`. -/
def higherOrderFracLaplacianConst (n : ℕ) (s : ℝ) (h : ℕ) : ℝ :=
  if h = 1 then MeasureTheory.fractionalKernelConst n (2 * s) / 2
  else (2 * Real.pi) ^ (2 * s) / higherOrderCenteredDiffSymbolNorm n s h

/-- Definitional formula for `higherOrderFracLaplacianConst`. -/
theorem higherOrderFracLaplacianConst_def (n : ℕ) (s : ℝ) (h : ℕ) :
    higherOrderFracLaplacianConst n s h =
      if h = 1 then MeasureTheory.fractionalKernelConst n (2 * s) / 2
      else (2 * Real.pi) ^ (2 * s) / higherOrderCenteredDiffSymbolNorm n s h := by rfl

@[simp]
theorem higherOrderFracLaplacianConst_one (n : ℕ) (s : ℝ) :
    higherOrderFracLaplacianConst n s 1 = MeasureTheory.fractionalKernelConst n (2 * s) / 2 := by
  simp [higherOrderFracLaplacianConst_def]

/-- For `1 ≤ n`, `1 ≤ h`, and `0 < s < h`, `higherOrderFracLaplacianConst n s h > 0`. -/
theorem higherOrderFracLaplacianConst_pos {n h : ℕ} (hn : 1 ≤ n) (hh : 1 ≤ h) {s : ℝ}
    (hs₀ : 0 < s) (hs : s < h) :
    0 < higherOrderFracLaplacianConst n s h := by
  rw [higherOrderFracLaplacianConst_def]
  split_ifs with h1
  · subst h1
    have h2s : 2 * s < 2 := by norm_num at hs; linarith
    have hk := MeasureTheory.fractionalKernelConst_pos n (by linarith) h2s
    linarith
  · have hpi : 0 < (2 * Real.pi) ^ (2 * s) :=
      Real.rpow_pos_of_pos (mul_pos zero_lt_two Real.pi_pos) (2 * s)
    have hsym := higherOrderCenteredDiffSymbolNorm_pos hn hh hs₀ hs
    exact div_pos hpi hsym

section PointwiseHigherOrderFracLaplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Higher-order pointwise fractional Laplacian `(-Δ)^s u(x)` on `E`, valid for any `s > 0` via
symmetric centered differences of order `h = ⌊s⌋ + 1`. -/
def higherOrderFracLaplacian (s : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  higherOrderFracLaplacianConst (Module.finrank ℝ E) s (Nat.floor s + 1) *
    ∫ Y : E, higherOrderCenteredDiff (Nat.floor s + 1) u x Y /
      ‖Y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)

/-- Definitional formula for `higherOrderFracLaplacian`. -/
theorem higherOrderFracLaplacian_def (s : ℝ) (u : E → ℝ) (x : E) :
    higherOrderFracLaplacian s u x =
      higherOrderFracLaplacianConst (Module.finrank ℝ E) s (Nat.floor s + 1) *
        ∫ Y : E, higherOrderCenteredDiff (Nat.floor s + 1) u x Y /
          ‖Y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := by rfl

/-- For `0 < s < 1`, `higherOrderFracLaplacian s u x` coincides with
`TauCeti.RealFracSobolev.fracLaplacianPointwise s u x`. -/
theorem higherOrderFracLaplacian_eq_fracLaplacianPointwise {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u : E → ℝ) (x : E) :
    higherOrderFracLaplacian s u x = TauCeti.RealFracSobolev.fracLaplacianPointwise s u x := by
  have hfloor : Nat.floor s = 0 :=
    (Nat.floor_eq_iff hs₀.le).mpr ⟨by simpa using hs₀.le, by simpa using hs₁⟩
  rw [higherOrderFracLaplacian_def, TauCeti.RealFracSobolev.fracLaplacianPointwise_def, hfloor,
    zero_add, higherOrderFracLaplacianConst_one]
  have hint :
      (∫ Y : E, higherOrderCenteredDiff 1 u x Y / ‖Y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) =
        -∫ Y : E, (u (x + Y) + u (x - Y) - 2 * u x) /
          ‖Y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := by
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun Y ↦ ?_)
    dsimp only
    rw [higherOrderCenteredDiff_one, smul_eq_mul, ← neg_div]
    ring_nf
  rw [hint, mul_neg, neg_mul]

@[simp]
theorem higherOrderFracLaplacian_zero_fun (s : ℝ) (x : E) :
    higherOrderFracLaplacian s (0 : E → ℝ) x = 0 := by
  simp [higherOrderFracLaplacian_def]

@[simp]
theorem higherOrderFracLaplacian_const (s c : ℝ) (x : E) :
    higherOrderFracLaplacian s (fun _ ↦ c) x = 0 := by
  rw [higherOrderFracLaplacian_def]
  simp_rw [higherOrderCenteredDiff_const (Nat.le_add_left 1 (Nat.floor s)), zero_div, integral_zero,
    mul_zero]

theorem higherOrderFracLaplacian_neg (s : ℝ) (u : E → ℝ) (x : E) :
    higherOrderFracLaplacian s (-u) x = -higherOrderFracLaplacian s u x := by
  rw [higherOrderFracLaplacian_def, higherOrderFracLaplacian_def]
  simp_rw [higherOrderCenteredDiff_neg, neg_div]
  rw [integral_neg, mul_neg]

theorem higherOrderFracLaplacian_const_smul (s c : ℝ) (u : E → ℝ) (x : E) :
    higherOrderFracLaplacian s (c • u) x = c * higherOrderFracLaplacian s u x := by
  rw [higherOrderFracLaplacian_def, higherOrderFracLaplacian_def]
  simp_rw [higherOrderCenteredDiff_const_smul, smul_eq_mul, mul_div_assoc, integral_const_mul]
  ring

theorem higherOrderFracLaplacian_add {s : ℝ} {u v : E → ℝ} {x : E}
    (hu : Integrable (fun Y : E ↦
      higherOrderCenteredDiff (Nat.floor s + 1) u x Y /
        ‖Y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume)
    (hv : Integrable (fun Y : E ↦
      higherOrderCenteredDiff (Nat.floor s + 1) v x Y /
        ‖Y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume) :
    higherOrderFracLaplacian s (u + v) x =
      higherOrderFracLaplacian s u x + higherOrderFracLaplacian s v x := by
  rw [higherOrderFracLaplacian_def, higherOrderFracLaplacian_def, higherOrderFracLaplacian_def]
  simp_rw [higherOrderCenteredDiff_add, add_div]
  rw [integral_add hu hv, mul_add]

theorem higherOrderFracLaplacian_comp_add (s : ℝ) (u : E → ℝ) (x z : E) :
    higherOrderFracLaplacian s (fun y ↦ u (y + z)) x = higherOrderFracLaplacian s u (x + z) := by
  simp only [higherOrderFracLaplacian_def, higherOrderCenteredDiff_comp_add]

/-- Dilation scaling of `higherOrderFracLaplacian`: for `r > 0`,
`(-Δ)^s (u(r ·))(x) = r^{2s} (-Δ)^s u(rx)`. -/
theorem higherOrderFracLaplacian_comp_smul {r : ℝ} (hr : 0 < r) (s : ℝ) (u : E → ℝ) (x : E) :
    higherOrderFracLaplacian s (fun y ↦ u (r • y)) x =
      r ^ (2 * s) * higherOrderFracLaplacian s u (r • x) := by
  rw [higherOrderFracLaplacian_def, higherOrderFracLaplacian_def]
  set n : ℕ := Module.finrank ℝ E
  set h : ℕ := Nat.floor s + 1
  set α : ℝ := (n : ℝ) + 2 * s
  have hrα_ne : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr α).ne'
  have hintegrand :
      (fun Y : E ↦ higherOrderCenteredDiff h (fun y ↦ u (r • y)) x Y / ‖Y‖ ^ α) =
        fun Y : E ↦ r ^ α * (higherOrderCenteredDiff h u (r • x) (r • Y) / ‖r • Y‖ ^ α) := by
    ext Y
    rw [higherOrderCenteredDiff_comp_smul, norm_smul, Real.norm_of_nonneg hr.le,
      Real.mul_rpow hr.le (norm_nonneg Y)]
    field_simp [hrα_ne]
  rw [hintegrand, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg (μ := volume)
      (fun Z : E ↦ higherOrderCenteredDiff h u (r • x) Z / ‖Z‖ ^ α) r (hR := hr.le),
    smul_eq_mul]
  have hpow : r ^ α * (r ^ n)⁻¹ = r ^ (2 * s) := by
    rw [← Real.rpow_natCast r n]
    have hadd : r ^ α = r ^ (n : ℝ) * r ^ (2 * s) := Real.rpow_add hr (n : ℝ) (2 * s)
    rw [hadd, mul_comm (r ^ (n : ℝ)) (r ^ (2 * s)), mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hr (n : ℝ)).ne', mul_one]
  calc higherOrderFracLaplacianConst n s h *
        (r ^ α * ((r ^ n)⁻¹ * ∫ Z : E, higherOrderCenteredDiff h u (r • x) Z / ‖Z‖ ^ α))
      = higherOrderFracLaplacianConst n s h *
          ((r ^ α * (r ^ n)⁻¹) * ∫ Z : E, higherOrderCenteredDiff h u (r • x) Z / ‖Z‖ ^ α) := by
        ring
    _ = r ^ (2 * s) * (higherOrderFracLaplacianConst n s h *
          ∫ Z : E, higherOrderCenteredDiff h u (r • x) Z / ‖Z‖ ^ α) := by
        rw [hpow]; ring

end PointwiseHigherOrderFracLaplacian

end HigherOrderFracLaplacian

/-! ### Polyharmonic Unit-Ball Green Kernel -/

section PolyharmonicBallGreen

/-- Constant `c_{n, s} = Γ(n / 2) / (π^{n / 2} 4^s Γ(s)^2)` in the polyharmonic unit-ball
Green kernel `G_s(x, y)`. -/
def polyharmonicBallGreenConst (n : ℕ) (s : ℝ) : ℝ :=
  Real.Gamma ((n : ℝ) / 2) / (Real.pi ^ ((n : ℝ) / 2) * 4 ^ s * Real.Gamma s ^ 2)

/-- Definitional formula for `polyharmonicBallGreenConst`. -/
theorem polyharmonicBallGreenConst_def (n : ℕ) (s : ℝ) :
    polyharmonicBallGreenConst n s =
      Real.Gamma ((n : ℝ) / 2) / (Real.pi ^ ((n : ℝ) / 2) * 4 ^ s * Real.Gamma s ^ 2) := by rfl

theorem polyharmonicBallGreenConst_nonneg (n : ℕ) (s : ℝ) :
    0 ≤ polyharmonicBallGreenConst n s := by
  rw [polyharmonicBallGreenConst_def]
  have hgamma : 0 ≤ Real.Gamma ((n : ℝ) / 2) := Real.Gamma_nonneg_of_nonneg (by positivity)
  positivity

theorem polyharmonicBallGreenConst_pos {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    0 < polyharmonicBallGreenConst n s := by
  rw [polyharmonicBallGreenConst_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have hg1 : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos hn_pos
  have hg2 : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  have hpi : 0 < Real.pi ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have h4 : 0 < (4 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  positivity

section BallRatio

variable {E : Type*} [NormedAddCommGroup E]

/-- Radial-boundary ratio `ρ(x, y) = max(0, 1 - ‖x‖²) max(0, 1 - ‖y‖²) / ‖x - y‖²` appearing in
the upper limit of the polyharmonic unit-ball Green kernel. -/
def polyharmonicBallRatio (x y : E) : ℝ :=
  max 0 (1 - ‖x‖ ^ 2) * max 0 (1 - ‖y‖ ^ 2) / ‖x - y‖ ^ 2

/-- Definitional formula for `polyharmonicBallRatio`. -/
theorem polyharmonicBallRatio_def (x y : E) :
    polyharmonicBallRatio x y = max 0 (1 - ‖x‖ ^ 2) * max 0 (1 - ‖y‖ ^ 2) / ‖x - y‖ ^ 2 := by rfl

theorem polyharmonicBallRatio_comm (x y : E) :
    polyharmonicBallRatio x y = polyharmonicBallRatio y x := by
  rw [polyharmonicBallRatio_def, polyharmonicBallRatio_def, mul_comm (max 0 (1 - ‖x‖ ^ 2)),
    norm_sub_rev]

theorem polyharmonicBallRatio_nonneg (x y : E) :
    0 ≤ polyharmonicBallRatio x y := by
  rw [polyharmonicBallRatio_def]
  positivity

theorem polyharmonicBallRatio_pos {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hxy : x ≠ y) :
    0 < polyharmonicBallRatio x y := by
  rw [polyharmonicBallRatio_def]
  have hx1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hy1 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hdist : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  positivity

theorem polyharmonicBallRatio_eq_zero_of_one_le_norm_left {x : E} (hx : 1 ≤ ‖x‖) (y : E) :
    polyharmonicBallRatio x y = 0 := by
  have hx0 : 1 - ‖x‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg x]
  rw [polyharmonicBallRatio_def, max_eq_left hx0, zero_mul, zero_div]

theorem polyharmonicBallRatio_eq_zero_of_one_le_norm_right (x : E) {y : E} (hy : 1 ≤ ‖y‖) :
    polyharmonicBallRatio x y = 0 := by
  rw [polyharmonicBallRatio_comm, polyharmonicBallRatio_eq_zero_of_one_le_norm_left hy]

end BallRatio

/-- Exact reflection identity on the closed unit ball: for `‖x‖ ≤ 1`, `‖y‖ ≤ 1`, and `x ≠ y`,
`1 + ρ(x, y) = (‖x‖² ‖y‖² - 2 ⟪x, y⟫ + 1) / ‖x - y‖²`. -/
theorem one_add_polyharmonicBallRatio_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : x ≠ y) :
    1 + polyharmonicBallRatio x y = (‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1) / ‖x - y‖ ^ 2 := by
  have hx1 : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hy1 : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hdist : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  rw [polyharmonicBallRatio_def, max_eq_right hx1, max_eq_right hy1]
  have hnorm : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
  field_simp [hdist]
  rw [hnorm]
  ring

section BallGreenKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Polyharmonic Green kernel of order `s` on the unit ball of `E`:
`G_s(x, y) = (c_{n, s} / ‖x - y‖^{n - 2s}) ∫₀^{ρ(x, y)} η^{s - 1} (η + 1)^{-n/2} dη` for `x ≠ y`
and `0` on the diagonal `x = y`. -/
def polyharmonicBallGreen (s : ℝ) (x y : E) : ℝ :=
  @ite ℝ (x = y) (Classical.propDecidable _) 0
    (polyharmonicBallGreenConst (Module.finrank ℝ E) s /
      ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) - 2 * s) *
      ∫ η in Ioo (0 : ℝ) (polyharmonicBallRatio x y),
        η ^ (s - 1) / (η + 1) ^ ((Module.finrank ℝ E : ℝ) / 2))

/-- Definitional formula for `polyharmonicBallGreen`. -/
theorem polyharmonicBallGreen_def (s : ℝ) (x y : E) :
    polyharmonicBallGreen s x y =
      @ite ℝ (x = y) (Classical.propDecidable _) 0
        (polyharmonicBallGreenConst (Module.finrank ℝ E) s /
          ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) - 2 * s) *
          ∫ η in Ioo (0 : ℝ) (polyharmonicBallRatio x y),
            η ^ (s - 1) / (η + 1) ^ ((Module.finrank ℝ E : ℝ) / 2)) := by rfl

theorem polyharmonicBallGreen_of_ne (s : ℝ) {x y : E} (hxy : x ≠ y) :
    polyharmonicBallGreen s x y =
      polyharmonicBallGreenConst (Module.finrank ℝ E) s /
        ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) - 2 * s) *
        ∫ η in Ioo (0 : ℝ) (polyharmonicBallRatio x y),
          η ^ (s - 1) / (η + 1) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  classical
  rw [polyharmonicBallGreen_def, ite_eq_right_iff.mpr fun h ↦ absurd h hxy]

@[simp]
theorem polyharmonicBallGreen_self (s : ℝ) (x : E) :
    polyharmonicBallGreen s x x = 0 := by
  classical
  simp [polyharmonicBallGreen_def]

theorem polyharmonicBallGreen_comm (s : ℝ) (x y : E) :
    polyharmonicBallGreen s x y = polyharmonicBallGreen s y x := by
  by_cases h : x = y
  · subst h; simp
  · rw [polyharmonicBallGreen_of_ne s h, polyharmonicBallGreen_of_ne s (Ne.symm h),
      norm_sub_rev, polyharmonicBallRatio_comm]

theorem polyharmonicBallGreen_nonneg (s : ℝ) (x y : E) :
    0 ≤ polyharmonicBallGreen s x y := by
  classical
  rw [polyharmonicBallGreen_def]
  split_ifs with h
  · exact le_rfl
  · refine mul_nonneg (div_nonneg (polyharmonicBallGreenConst_nonneg _ _)
      (Real.rpow_nonneg (norm_nonneg _) _)) ?_
    refine setIntegral_nonneg measurableSet_Ioo fun η hη ↦ ?_
    have hη0 : 0 ≤ η := hη.1.le
    have hη1 : 0 ≤ η + 1 := by linarith
    positivity

theorem polyharmonicBallGreen_pos [FiniteDimensional ℝ E] [Nontrivial E] {s : ℝ} (hs : 0 < s)
    {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hxy : x ≠ y) :
    0 < polyharmonicBallGreen s x y := by
  rw [polyharmonicBallGreen_of_ne s hxy]
  have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have hc_pos : 0 < polyharmonicBallGreenConst (Module.finrank ℝ E) s :=
    polyharmonicBallGreenConst_pos hd hs
  have hdist_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hpow_pos : 0 < ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) - 2 * s) :=
    Real.rpow_pos_of_pos hdist_pos _
  set R : ℝ := polyharmonicBallRatio x y
  have hR : 0 < R := polyharmonicBallRatio_pos hx hy hxy
  set g : ℝ → ℝ := fun η ↦ η ^ (s - 1) / (η + 1) ^ ((Module.finrank ℝ E : ℝ) / 2)
  have hm : AEStronglyMeasurable g (volume.restrict (Ioo (0 : ℝ) R)) := by
    have hm1 : Measurable (fun η : ℝ ↦ η ^ (s - 1)) := measurable_id.pow_const _
    have hm2 : Measurable (fun η : ℝ ↦ ((η + 1) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹) :=
      ((measurable_id.add measurable_const).pow_const _).inv
    exact (hm1.mul hm2).aestronglyMeasurable.congr
      (.of_forall fun η ↦ (div_eq_mul_inv _ _).symm) |>.restrict
  have hdom : IntegrableOn (fun η : ℝ ↦ η ^ (s - 1)) (Ioo (0 : ℝ) R) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr (by linarith)
  have hint : IntegrableOn g (Ioo (0 : ℝ) R) volume := by
    refine hdom.mono' hm ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun η hη ↦ ?_))
    have hη0 : 0 < η := hη.1
    have hge1 : (1 : ℝ) ≤ (η + 1) ^ ((Module.finrank ℝ E : ℝ) / 2) :=
      Real.one_le_rpow (by linarith) (by positivity)
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hη0.le _) (by positivity))]
    exact div_le_self (Real.rpow_nonneg hη0.le _) hge1
  set m : ℝ := min ((R / 2) ^ (s - 1)) (R ^ (s - 1)) / (R + 1) ^ ((Module.finrank ℝ E : ℝ) / 2)
  have hm_pos : 0 < m := by
    have h1 : 0 < (R / 2) ^ (s - 1) := Real.rpow_pos_of_pos (by linarith) _
    have h2 : 0 < R ^ (s - 1) := Real.rpow_pos_of_pos hR _
    have h3 : 0 < (R + 1) ^ ((Module.finrank ℝ E : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
    exact div_pos (lt_min h1 h2) h3
  have hsub : Ioo (R / 2) R ⊆ Ioo (0 : ℝ) R := fun η hη ↦ ⟨by linarith [hη.1], hη.2⟩
  have hvol : 0 < volume.real (Ioo (R / 2) R) := by
    rw [Real.volume_real_Ioo, max_eq_left (by linarith)]
    linarith
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ m) (Ioo (R / 2) R) volume :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hle_on : ∀ η ∈ Ioo (R / 2) R, m ≤ g η := fun η hη ↦ by
    have hnum : min ((R / 2) ^ (s - 1)) (R ^ (s - 1)) ≤ η ^ (s - 1) := by
      rcases le_total (s - 1) 0 with hs1 | hs1
      · refine (min_le_right _ _).trans ?_
        exact Real.rpow_le_rpow_of_nonpos (show 0 < η by linarith [hη.1]) hη.2.le hs1
      · refine (min_le_left _ _).trans ?_
        exact Real.rpow_le_rpow (by linarith) hη.1.le hs1
    have hden_le : (η + 1) ^ ((Module.finrank ℝ E : ℝ) / 2) ≤
        (R + 1) ^ ((Module.finrank ℝ E : ℝ) / 2) :=
      Real.rpow_le_rpow (by linarith [hη.1]) (by linarith [hη.2]) (by positivity)
    have hden_pos : 0 < (η + 1) ^ ((Module.finrank ℝ E : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by linarith [hη.1]) _
    have hη0 : 0 ≤ η := by linarith [hη.1]
    have hη1 : 0 ≤ η + 1 := by linarith [hη.1]
    exact div_le_div₀ (by positivity) hnum hden_pos hden_le
  have hint_pos : 0 < ∫ η in Ioo (0 : ℝ) R, g η := by
    calc (0 : ℝ) < volume.real (Ioo (R / 2) R) * m := mul_pos hvol hm_pos
      _ = ∫ _ in Ioo (R / 2) R, m := by simp [smul_eq_mul]
      _ ≤ ∫ η in Ioo (R / 2) R, g η :=
          setIntegral_mono_on hconst_int (hint.mono_set hsub) measurableSet_Ioo hle_on
      _ ≤ ∫ η in Ioo (0 : ℝ) R, g η :=
          setIntegral_mono_set hint ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall
            fun η hη ↦ by
              have hη1 : 0 ≤ η + 1 := by linarith [hη.1]
              exact div_nonneg (Real.rpow_nonneg hη.1.le _) (Real.rpow_nonneg hη1 _)))
            (.of_forall fun _ h ↦ hsub h)
  exact mul_pos (div_pos hc_pos hpow_pos) hint_pos

theorem polyharmonicBallGreen_eq_zero_of_one_le_norm_left (s : ℝ) {x : E} (hx : 1 ≤ ‖x‖)
    (y : E) :
    polyharmonicBallGreen s x y = 0 := by
  classical
  rw [polyharmonicBallGreen_def]
  split_ifs with h
  · rfl
  · simp [polyharmonicBallRatio_eq_zero_of_one_le_norm_left hx y]

theorem polyharmonicBallGreen_eq_zero_of_one_le_norm_right (s : ℝ) (x : E) {y : E}
    (hy : 1 ≤ ‖y‖) :
    polyharmonicBallGreen s x y = 0 := by
  rw [polyharmonicBallGreen_comm, polyharmonicBallGreen_eq_zero_of_one_le_norm_left s hy]

end BallGreenKernel

/-- **Exact order-one Green kernel identification**: for `n ≥ 3` and distinct points `x, y` in
the open Euclidean unit ball, `polyharmonicBallGreen 1 x y` coincides identically with
`TauCeti.ballGreenKernel n x y`. -/
theorem polyharmonicBallGreen_one_eq_ballGreenKernel {n : ℕ} (hn : 3 ≤ n)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hxy : x ≠ y) :
    polyharmonicBallGreen 1 x y = TauCeti.ballGreenKernel n x y := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn_div_ne : (n : ℝ) / 2 ≠ 0 := by positivity
  have hpi_pow : (√Real.pi) ^ n = Real.pi ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    ring_nf
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hvol_real :
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
        Real.pi ^ ((n : ℝ) / 2) / (((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2)) := by
    rw [Measure.real_def, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one,
      one_pow, one_mul, ENNReal.toReal_ofReal (by positivity), hpi_pow,
      Real.Gamma_add_one hn_div_ne]
  have hprefactor :
      ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ =
        polyharmonicBallGreenConst n 1 * (2 / ((n : ℝ) - 2)) := by
    rw [hvol_real, polyharmonicBallGreenConst_def, Real.rpow_one, Real.Gamma_one, one_pow, mul_one]
    have hg_ne : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hpi_ne : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    field_simp [hn_pos.ne', hn2_pos.ne', hg_ne, hpi_ne]
    ring
  set R : ℝ := polyharmonicBallRatio x y
  have hR_pos : 0 < R := polyharmonicBallRatio_pos hx1 hy1 hxy
  have hint_eval :
      (∫ η in Ioo (0 : ℝ) R, η ^ ((1 : ℝ) - 1) / (η + 1) ^ ((n : ℝ) / 2)) =
        (2 / ((n : ℝ) - 2)) * (1 - (1 + R) ^ ((2 - (n : ℝ)) / 2)) := by
    have hsub1 :
        (∫ η in Ioo (0 : ℝ) R, η ^ ((1 : ℝ) - 1) / (η + 1) ^ ((n : ℝ) / 2)) =
          ∫ η in (0 : ℝ)..R, (η + 1) ^ (-(n : ℝ) / 2) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR_pos.le]
      refine intervalIntegral.integral_congr_ae (.of_forall fun η hη ↦ ?_)
      have hη_mem : η ∈ Ioc 0 R := by rwa [uIoc_of_le hR_pos.le] at hη
      have hη_pos : 0 < η := hη_mem.1
      have hη1_pos : 0 < η + 1 := by linarith
      rw [sub_self, Real.rpow_zero, one_div, ← Real.rpow_neg hη1_pos.le]
      congr 1
      ring
    have hshift :
        (∫ η in (0 : ℝ)..R, (η + 1) ^ (-(n : ℝ) / 2)) =
          ∫ t in (1 : ℝ)..(R + 1), t ^ (-(n : ℝ) / 2) := by
      simpa using (intervalIntegral.integral_comp_add_right
        (fun t : ℝ ↦ t ^ (-(n : ℝ) / 2)) (1 : ℝ) (a := 0) (b := R))
    have hzero_notMem : (0 : ℝ) ∉ uIcc (1 : ℝ) (R + 1) := by
      rw [uIcc_of_le (by linarith)]
      intro hmem
      linarith [hmem.1]
    have hr_ne : -(n : ℝ) / 2 ≠ -1 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hrpow :
        (∫ t in (1 : ℝ)..(R + 1), t ^ (-(n : ℝ) / 2)) =
          ((R + 1) ^ (-(n : ℝ) / 2 + 1) - (1 : ℝ) ^ (-(n : ℝ) / 2 + 1)) /
            (-(n : ℝ) / 2 + 1) :=
      integral_rpow (Or.inr ⟨hr_ne, hzero_notMem⟩)
    rw [hsub1, hshift, hrpow, Real.one_rpow, add_comm R 1]
    have hexp : -(n : ℝ) / 2 + 1 = (2 - (n : ℝ)) / 2 := by ring
    have h2n_ne : (2 - (n : ℝ)) ≠ 0 := by linarith
    rw [hexp]
    field_simp [h2n_ne]
    ring
  have hdist_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hB_pos : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1 :=
    TauCeti.norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos (by
      have hmul : ‖x‖ * ‖y‖ < 1 := by
        calc ‖x‖ * ‖y‖ < 1 * 1 := mul_lt_mul'' hx1 hy1 (norm_nonneg x) (norm_nonneg y)
          _ = 1 := one_mul 1
      exact hmul.ne)
  have hpow_refl :
      (1 + R) ^ ((2 - (n : ℝ)) / 2) =
        (‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1) ^ ((2 - (n : ℝ)) / 2) *
          ‖x - y‖ ^ ((n : ℝ) - 2) := by
    rw [one_add_polyharmonicBallRatio_eq hx1.le hy1.le hxy,
      Real.div_rpow hB_pos.le (sq_nonneg _), div_eq_mul_inv,
      ← Real.rpow_natCast ‖x - y‖ 2, Nat.cast_ofNat, ← Real.rpow_mul (norm_nonneg _),
      show (2 : ℝ) * ((2 - (n : ℝ)) / 2) = -((n : ℝ) - 2) by ring,
      Real.rpow_neg (norm_nonneg _), inv_inv]
  have hdist_pow :
      (‖x - y‖ ^ ((n : ℝ) - 2))⁻¹ * (1 - (1 + R) ^ ((2 - (n : ℝ)) / 2)) =
        ‖y - x‖ ^ (2 - (n : ℝ)) -
          (‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1) ^ ((2 - (n : ℝ)) / 2) := by
    have h1 : (‖x - y‖ ^ ((n : ℝ) - 2))⁻¹ = ‖y - x‖ ^ (2 - (n : ℝ)) := by
      rw [← Real.rpow_neg (norm_nonneg _), norm_sub_rev]
      congr 1
      ring
    have h2 : (‖x - y‖ ^ ((n : ℝ) - 2))⁻¹ * ‖x - y‖ ^ ((n : ℝ) - 2) = 1 :=
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hdist_pos _).ne'
    have hterm2 :
        (‖x - y‖ ^ ((n : ℝ) - 2))⁻¹ *
          ((‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1) ^ ((2 - (n : ℝ)) / 2) *
            ‖x - y‖ ^ ((n : ℝ) - 2)) =
          (‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1) ^ ((2 - (n : ℝ)) / 2) := by
      calc (‖x - y‖ ^ ((n : ℝ) - 2))⁻¹ *
            ((‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1) ^ ((2 - (n : ℝ)) / 2) *
              ‖x - y‖ ^ ((n : ℝ) - 2))
          = (‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1) ^ ((2 - (n : ℝ)) / 2) *
              ((‖x - y‖ ^ ((n : ℝ) - 2))⁻¹ * ‖x - y‖ ^ ((n : ℝ) - 2)) := by ring
        _ = (‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1) ^ ((2 - (n : ℝ)) / 2) := by rw [h2, mul_one]
    rw [hpow_refl, mul_sub, mul_one, hterm2, h1]
  rw [polyharmonicBallGreen_of_ne 1 hxy, finrank_euclideanSpace_fin,
    TauCeti.ballGreenKernel_def, TauCeti.newtonianKernel_def, TauCeti.ballGreenCorrector_def,
    ← mul_sub, hprefactor, hint_eval]
  simp only [mul_one]
  calc polyharmonicBallGreenConst n 1 / ‖x - y‖ ^ ((n : ℝ) - 2) *
        (2 / ((n : ℝ) - 2) * (1 - (1 + R) ^ ((2 - (n : ℝ)) / 2)))
      = (polyharmonicBallGreenConst n 1 * (2 / ((n : ℝ) - 2))) *
          ((‖x - y‖ ^ ((n : ℝ) - 2))⁻¹ * (1 - (1 + R) ^ ((2 - (n : ℝ)) / 2))) := by
        rw [div_eq_mul_inv]; ring
    _ = polyharmonicBallGreenConst n 1 * (2 / ((n : ℝ) - 2)) *
          (‖y - x‖ ^ (2 - (n : ℝ)) -
            (‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1) ^ ((2 - (n : ℝ)) / 2)) := by
        rw [hdist_pow]

end PolyharmonicBallGreen

/-! ### Reflection Bracket, Auxiliary Kernel, and Polyharmonic Ball Poisson Kernel -/

section PolyharmonicBallPoisson

section ReflectionBracketAndAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reflection bracket `B(x, y) = √(‖x‖² ‖y‖² - 2 ⟪x, y⟫ + 1)`. -/
def polyharmonicBallBracket (x y : E) : ℝ :=
  Real.sqrt (‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1)

/-- Definitional formula for `polyharmonicBallBracket`. -/
theorem polyharmonicBallBracket_def (x y : E) :
    polyharmonicBallBracket x y = Real.sqrt (‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1) := by rfl

theorem polyharmonicBallBracket_comm (x y : E) :
    polyharmonicBallBracket x y = polyharmonicBallBracket y x := by
  rw [polyharmonicBallBracket_def, polyharmonicBallBracket_def, real_inner_comm, mul_comm (‖x‖ ^ 2)]

theorem polyharmonicBallBracket_nonneg (x y : E) :
    0 ≤ polyharmonicBallBracket x y := by
  rw [polyharmonicBallBracket_def]
  exact Real.sqrt_nonneg _

theorem polyharmonicBallBracket_pos {x y : E} (h : ‖x‖ * ‖y‖ ≠ 1) :
    0 < polyharmonicBallBracket x y := by
  rw [polyharmonicBallBracket_def]
  exact Real.sqrt_pos.mpr (TauCeti.norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos h)

theorem one_sub_norm_mul_le_polyharmonicBallBracket (x y : E) :
    1 - ‖x‖ * ‖y‖ ≤ polyharmonicBallBracket x y := by
  rw [polyharmonicBallBracket_def]
  exact Real.le_sqrt_of_sq_le (TauCeti.one_sub_norm_mul_norm_sq_le x y)

theorem one_sub_radius_le_polyharmonicBallBracket {x y : E} {r : ℝ} (hxr : ‖x‖ ≤ r)
    (hy : ‖y‖ ≤ 1) :
    1 - r ≤ polyharmonicBallBracket x y := by
  have hmul : ‖x‖ * ‖y‖ ≤ r := by
    calc ‖x‖ * ‖y‖ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left hy (norm_nonneg x)
      _ = ‖x‖ := mul_one _
      _ ≤ r := hxr
  exact (by linarith : 1 - r ≤ 1 - ‖x‖ * ‖y‖).trans
    (one_sub_norm_mul_le_polyharmonicBallBracket x y)

/-- Auxiliary kernel appearing in derivatives of the polyharmonic unit-ball Green kernel:
`A_s(x, y) = max(0, 1 - ‖x‖²)^{s - 2} max(0, 1 - ‖y‖²)^{s - 1} (1 - ‖x‖² ‖y‖²) / B(x, y)^n`. -/
def polyharmonicBallAux (s : ℝ) (x y : E) : ℝ :=
  max 0 (1 - ‖x‖ ^ 2) ^ (s - 2) * max 0 (1 - ‖y‖ ^ 2) ^ (s - 1) *
    (1 - ‖x‖ ^ 2 * ‖y‖ ^ 2) / polyharmonicBallBracket x y ^ (Module.finrank ℝ E)

/-- Definitional formula for `polyharmonicBallAux`. -/
theorem polyharmonicBallAux_def (s : ℝ) (x y : E) :
    polyharmonicBallAux s x y =
      max 0 (1 - ‖x‖ ^ 2) ^ (s - 2) * max 0 (1 - ‖y‖ ^ 2) ^ (s - 1) *
        (1 - ‖x‖ ^ 2 * ‖y‖ ^ 2) / polyharmonicBallBracket x y ^ (Module.finrank ℝ E) := by rfl

theorem polyharmonicBallAux_nonneg (s : ℝ) {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    0 ≤ polyharmonicBallAux s x y := by
  rw [polyharmonicBallAux_def]
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
  have hprod : 0 ≤ 1 - ‖x‖ ^ 2 * ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  have hb : 0 ≤ polyharmonicBallBracket x y := polyharmonicBallBracket_nonneg x y
  positivity

theorem polyharmonicBallAux_pos (s : ℝ) {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    0 < polyharmonicBallAux s x y := by
  rw [polyharmonicBallAux_def]
  have hx1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hy1 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hprod : 0 < 1 - ‖x‖ ^ 2 * ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  have hmul_ne : ‖x‖ * ‖y‖ ≠ 1 :=
    (by nlinarith [norm_nonneg x, norm_nonneg y] : ‖x‖ * ‖y‖ < 1).ne
  have hb : 0 < polyharmonicBallBracket x y := polyharmonicBallBracket_pos hmul_ne
  have hmax1 : 0 < max 0 (1 - ‖x‖ ^ 2) := lt_max_of_lt_right hx1
  have hmax2 : 0 < max 0 (1 - ‖y‖ ^ 2) := lt_max_of_lt_right hy1
  positivity

theorem polyharmonicBallAux_eq_zero_of_one_le_norm_right {s : ℝ} (hs : s ≠ 1) (x : E) {y : E}
    (hy : 1 ≤ ‖y‖) :
    polyharmonicBallAux s x y = 0 := by
  have hy0 : 1 - ‖y‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg y]
  rw [polyharmonicBallAux_def, max_eq_left hy0, Real.zero_rpow (sub_ne_zero.mpr hs),
    mul_zero, zero_mul, zero_div]

theorem polyharmonicBallAux_eq_zero_of_one_le_norm_left {s : ℝ} (hs : s ≠ 2) {x : E}
    (hx : 1 ≤ ‖x‖) (y : E) :
    polyharmonicBallAux s x y = 0 := by
  have hx0 : 1 - ‖x‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg x]
  rw [polyharmonicBallAux_def, max_eq_left hx0, Real.zero_rpow (sub_ne_zero.mpr hs),
    zero_mul, zero_mul, zero_div]

end ReflectionBracketAndAux

/-- Normalization constant `Γ(n / 2) / (π^{n / 2} Γ(σ) Γ(1 - σ))` of the polyharmonic
unit-ball Poisson kernel with fractional part `σ = s - ⌊s⌋`. -/
def polyharmonicBallPoissonConst (n : ℕ) (σ : ℝ) : ℝ :=
  Real.Gamma ((n : ℝ) / 2) / (Real.pi ^ ((n : ℝ) / 2) * Real.Gamma σ * Real.Gamma (1 - σ))

/-- Definitional formula for `polyharmonicBallPoissonConst`. -/
theorem polyharmonicBallPoissonConst_def (n : ℕ) (σ : ℝ) :
    polyharmonicBallPoissonConst n σ =
      Real.Gamma ((n : ℝ) / 2) / (Real.pi ^ ((n : ℝ) / 2) * Real.Gamma σ * Real.Gamma (1 - σ)) := by
  rfl

theorem polyharmonicBallPoissonConst_pos {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ₀ : 0 < σ)
    (hσ₁ : σ < 1) :
    0 < polyharmonicBallPoissonConst n σ := by
  rw [polyharmonicBallPoissonConst_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have hg0 : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos hn_pos
  have hg1 : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ₀
  have hg2 : 0 < Real.Gamma (1 - σ) := Real.Gamma_pos_of_pos (sub_pos.mpr hσ₁)
  have hpi : 0 < Real.pi ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  positivity

section ExteriorPoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exterior polyharmonic Poisson kernel of order `s` on the unit ball:
for `1 < ‖y‖`,
`P_s(x, y) = (-1)^{⌊s⌋} (c^P_{n, s - ⌊s⌋} / ‖x - y‖^n) (max(0, 1 - ‖x‖²)^s / (‖y‖² - 1)^s)`,
and `0` for `‖y‖ ≤ 1`. -/
def polyharmonicBallPoisson (s : ℝ) (x y : E) : ℝ :=
  if 1 < ‖y‖ then
    (-1 : ℝ) ^ (Nat.floor s) *
      (polyharmonicBallPoissonConst (Module.finrank ℝ E) (s - (Nat.floor s : ℝ)) /
        ‖x - y‖ ^ (Module.finrank ℝ E)) *
      (max 0 (1 - ‖x‖ ^ 2) ^ s / (‖y‖ ^ 2 - 1) ^ s)
  else 0

/-- Definitional formula for `polyharmonicBallPoisson`. -/
theorem polyharmonicBallPoisson_def (s : ℝ) (x y : E) :
    polyharmonicBallPoisson s x y =
      if 1 < ‖y‖ then
        (-1 : ℝ) ^ (Nat.floor s) *
          (polyharmonicBallPoissonConst (Module.finrank ℝ E) (s - (Nat.floor s : ℝ)) /
            ‖x - y‖ ^ (Module.finrank ℝ E)) *
          (max 0 (1 - ‖x‖ ^ 2) ^ s / (‖y‖ ^ 2 - 1) ^ s)
      else 0 := by rfl

theorem polyharmonicBallPoisson_eq_zero_of_one_le_norm_left (s : ℝ) {x : E} (hx : 1 ≤ ‖x‖)
    (y : E) :
    polyharmonicBallPoisson s x y = 0 := by
  rw [polyharmonicBallPoisson_def]
  split_ifs with hy
  · by_cases hs : s = 0
    · subst hs
      simp [polyharmonicBallPoissonConst_def]
    · have hx0 : 1 - ‖x‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg x]
      rw [max_eq_left hx0, Real.zero_rpow hs, zero_div, mul_zero]
  · rfl

theorem polyharmonicBallPoisson_eq_zero_of_norm_le_one_right (s : ℝ) (x : E) {y : E}
    (hy : ‖y‖ ≤ 1) :
    polyharmonicBallPoisson s x y = 0 := by
  rw [polyharmonicBallPoisson_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (not_lt.mpr hy)]

/-- Sign-stripped positivity of the polyharmonic Poisson kernel: for `s > 0`, `s ∉ ℕ`, `‖x‖ < 1`,
and `1 < ‖y‖`, `(-1)^{⌊s⌋} P_s(x, y) > 0`. -/
theorem neg_one_pow_mul_polyharmonicBallPoisson_pos [FiniteDimensional ℝ E] {s : ℝ} (hs : 0 < s)
    (hs_not_nat : ∀ k : ℕ, s ≠ k) {x y : E} (hx : ‖x‖ < 1) (hy : 1 < ‖y‖) :
    0 < (-1 : ℝ) ^ (Nat.floor s) * polyharmonicBallPoisson s x y := by
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hy
    linarith
  have hnt : Nontrivial E := ⟨⟨y, 0, hy_ne⟩⟩
  have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have hσ₀ : 0 < s - (Nat.floor s : ℝ) :=
    sub_pos.mpr (lt_of_le_of_ne (Nat.floor_le hs.le) (hs_not_nat (Nat.floor s)).symm)
  have hσ₁ : s - (Nat.floor s : ℝ) < 1 :=
    sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one s)
  have hc_pos : 0 < polyharmonicBallPoissonConst (Module.finrank ℝ E) (s - (Nat.floor s : ℝ)) :=
    polyharmonicBallPoissonConst_pos hd hσ₀ hσ₁
  have hdist_pos : 0 < ‖x - y‖ := by
    have hsub : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le y x
    linarith
  have hx1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hy1 : 0 < ‖y‖ ^ 2 - 1 := by nlinarith
  have hfactor :
      0 < (polyharmonicBallPoissonConst (Module.finrank ℝ E) (s - (Nat.floor s : ℝ)) /
          ‖x - y‖ ^ (Module.finrank ℝ E)) *
        (max 0 (1 - ‖x‖ ^ 2) ^ s / (‖y‖ ^ 2 - 1) ^ s) := by
    rw [max_eq_right hx1.le]
    positivity
  rw [polyharmonicBallPoisson_def, ite_eq_left_iff.mpr fun h0 ↦ absurd hy h0]
  have hsq : (-1 : ℝ) ^ (Nat.floor s) * (-1 : ℝ) ^ (Nat.floor s) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  refine lt_of_lt_of_eq hfactor ?_
  calc (polyharmonicBallPoissonConst (Module.finrank ℝ E) (s - (Nat.floor s : ℝ)) /
          ‖x - y‖ ^ (Module.finrank ℝ E)) *
        (max 0 (1 - ‖x‖ ^ 2) ^ s / (‖y‖ ^ 2 - 1) ^ s)
      = ((-1 : ℝ) ^ (Nat.floor s) * (-1 : ℝ) ^ (Nat.floor s)) *
          ((polyharmonicBallPoissonConst (Module.finrank ℝ E) (s - (Nat.floor s : ℝ)) /
            ‖x - y‖ ^ (Module.finrank ℝ E)) *
          (max 0 (1 - ‖x‖ ^ 2) ^ s / (‖y‖ ^ 2 - 1) ^ s)) := by rw [hsq, one_mul]
    _ = _ := by ring

theorem polyharmonicBallPoisson_pos_of_even_floor [FiniteDimensional ℝ E] {s : ℝ} (hs : 0 < s)
    (hs_not_nat : ∀ k : ℕ, s ≠ k) (heven : Even (Nat.floor s)) {x y : E} (hx : ‖x‖ < 1)
    (hy : 1 < ‖y‖) :
    0 < polyharmonicBallPoisson s x y := by
  have hpos := neg_one_pow_mul_polyharmonicBallPoisson_pos hs hs_not_nat hx hy
  rwa [heven.neg_one_pow, one_mul] at hpos

theorem polyharmonicBallPoisson_neg_of_odd_floor [FiniteDimensional ℝ E] {s : ℝ} (hs : 0 < s)
    (hs_not_nat : ∀ k : ℕ, s ≠ k) (hodd : Odd (Nat.floor s)) {x y : E} (hx : ‖x‖ < 1)
    (hy : 1 < ‖y‖) :
    polyharmonicBallPoisson s x y < 0 := by
  have hpos := neg_one_pow_mul_polyharmonicBallPoisson_pos hs hs_not_nat hx hy
  rw [hodd.neg_one_pow, neg_one_mul] at hpos
  linarith

theorem polyharmonicBallPoisson_pos [FiniteDimensional ℝ E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {x y : E} (hx : ‖x‖ < 1) (hy : 1 < ‖y‖) :
    0 < polyharmonicBallPoisson s x y := by
  have hfloor : Nat.floor s = 0 := Nat.floor_eq_zero.mpr hs₁
  refine polyharmonicBallPoisson_pos_of_even_floor hs₀ (fun k ↦ ?_) ?_ hx hy
  · intro hk
    rcases k with _ | k
    · norm_num at hk; linarith
    · have : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      linarith
  · rw [hfloor]
    exact Even.zero

end ExteriorPoisson

end PolyharmonicBallPoisson

end FractionalSobolev
