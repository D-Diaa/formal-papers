/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.Passivity.LtvRegularity
public import PaperLib.Optimization.Control.Passivity.LtvSystem
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.QuadraticForm.OfParallelogram
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Available Storage, Quadratic Representation, and $\mathrm{AUC}_{\mathrm{loc}}$ Rank Monotonicity

Willems-style available storage and quadratic storage structure for Carathéodory linear
time-varying (LTV) passive systems on arbitrary order-connected domains `T : Set ℝ` over `𝕜`
(`[RCLike 𝕜]`):

1. **Quadratic Form Representation on `EuclideanSpace 𝕜 ι`**: every nonnegative function
   `q : EuclideanSpace 𝕜 ι → ℝ` satisfying `q (c • h) = ‖c‖ ^ 2 * q h` and the parallelogram
   identity is induced by a unique Hermitian positive semidefinite matrix
   `PaperLib.Dynamics.hermitianMatrixOfQuadratic q : Matrix ι ι 𝕜` via
   `q h = (1 / 2) * RCLike.re ⟪h, Q.toEuclideanLin h⟫_𝕜`.
2. **Available Storage (`PaperLib.Dynamics.ltvAvailableStorage`)**: finiteness, nonnegativity,
   minimality below every passive storage functional `V`, vanishing at `0` (without requiring
   `V t 0 = 0`), passivity of `ltvAvailableStorage`, scaling, parallelogram identity, and induced
   minimal Hermitian positive semidefinite matrix family
   `PaperLib.Dynamics.ltvAvailableStorageMatrix`.
3. **$\mathrm{AUC}_{\mathrm{loc}}$ Regularity and Rank Monotonicity**: for any passive quadratic
   storage `V_Q` (`(Q t).PosSemidef`), conjugating by the Carathéodory fundamental transition
   matrix `PaperLib.Dynamics.ltvTransition` yields a Loewner-antitone Hermitian family, forcing
   `PaperLib.Dynamics.IsLocallyAUCOn T Q`, weakly decreasing `rank (Q t)`, and weakly increasing
   `finrank (ker (Q t).toEuclideanLin)` — and in particular for `ltvAvailableStorageMatrix`.
4. **Non-Vacuity and Sharpness Witnesses**: exact quadratic available storage for a strictly
   dissipative LTV system, an explicit passive quadratic witness with strict rank drop in
   $\mathrm{AUC}_{\mathrm{loc}}$, and unboundedness of available storage without passivity.

All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.Dynamics.hermitianMatrixOfQuadratic`,
  `PaperLib.Dynamics.posSemidef_hermitianMatrixOfQuadratic`,
  `PaperLib.Dynamics.re_inner_hermitianMatrixOfQuadratic`,
  `PaperLib.Dynamics.le_of_half_re_inner_le`,
  `PaperLib.Dynamics.eq_of_half_re_inner_eq`.
* `PaperLib.Dynamics.ltvAvailableStorage`, `PaperLib.Dynamics.ltvAvailableStorage_nonneg`,
  `PaperLib.Dynamics.ltvAvailableStorage_le`, `PaperLib.Dynamics.ltvAvailableStorage_zero`,
  `PaperLib.Dynamics.isLtvPassiveOn_ltvAvailableStorage`,
  `PaperLib.Dynamics.ltvAvailableStorage_smul`,
  `PaperLib.Dynamics.ltvAvailableStorage_parallelogram`.
* `PaperLib.Dynamics.ltvAvailableStorageMatrix`,
  `PaperLib.Dynamics.ltvAvailableStorageMatrix_posSemidef`,
  `PaperLib.Dynamics.ltvAvailableStorage_eq_quadratic`,
  `PaperLib.Dynamics.isLtvPassiveOn_ltvAvailableStorageMatrix`,
  `PaperLib.Dynamics.ltvAvailableStorageMatrix_le`,
  `PaperLib.Dynamics.ltvAvailableStorageMatrix_unique`.
* `PaperLib.Dynamics.isLocallyAUCOn_congr`,
  `PaperLib.Dynamics.isLocallyAUCOn_of_isLtvPassiveOn`,
  `PaperLib.Dynamics.antitoneOn_rank_of_isLtvPassiveOn`,
  `PaperLib.Dynamics.monotoneOn_finrank_ker_of_isLtvPassiveOn`,
  `PaperLib.Dynamics.isLocallyAUCOn_ltvAvailableStorageMatrix`,
  `PaperLib.Dynamics.antitoneOn_rank_ltvAvailableStorageMatrix`,
  `PaperLib.Dynamics.monotoneOn_finrank_ker_ltvAvailableStorageMatrix`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise
  MatrixOrder NNReal Topology Interval

namespace PaperLib.Dynamics

section QuadraticRepresentation

variable {𝕜 ι : Type*} [RCLike 𝕜]

private noncomputable def realPolarHalf (q : EuclideanSpace 𝕜 ι → ℝ)
    (x y : EuclideanSpace 𝕜 ι) : ℝ :=
  (1 / 2 : ℝ) * (q (x + y) - q x - q y)

/-- Explicit Hermitian matrix `Q` associated with a quadratic functional
`q : EuclideanSpace 𝕜 ι → ℝ` via real and complex polarization on standard basis vectors.
The entries carry a factor of `2` relative to the sesquilinear polarization form of `q` so that
`q h = (1 / 2) * RCLike.re ⟪h, Q.toEuclideanLin h⟫_𝕜`, matching the `(1 / 2) ⟨h, Q h⟩`
quadratic storage convention. -/
@[expose] noncomputable def hermitianMatrixOfQuadratic [DecidableEq ι]
    (q : EuclideanSpace 𝕜 ι → ℝ) : Matrix ι ι 𝕜 :=
  let s : EuclideanSpace 𝕜 ι → EuclideanSpace 𝕜 ι → ℝ :=
    fun x y ↦ (1 / 2 : ℝ) * (q (x + y) - q x - q y)
  let b : EuclideanSpace 𝕜 ι → EuclideanSpace 𝕜 ι → 𝕜 :=
    fun x y ↦ (s x y : 𝕜) + (s ((RCLike.I : 𝕜) • x) y : 𝕜) * RCLike.I
  Matrix.of fun i j ↦ (2 : 𝕜) * b (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

private lemma realPolarHalf_symm (q : EuclideanSpace 𝕜 ι → ℝ) (x y : EuclideanSpace 𝕜 ι) :
    realPolarHalf q x y = realPolarHalf q y x := by
  dsimp only [realPolarHalf]
  rw [add_comm x y]
  ring

private lemma para_nsmul {q : EuclideanSpace 𝕜 ι → ℝ}
    (hpara : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (u v : EuclideanSpace 𝕜 ι) :
    q (u + v) + q (u - v) = 2 • q u + 2 • q v := by
  simpa only [two_nsmul, two_mul] using hpara u v

private lemma realPolarHalf_add_left {q : EuclideanSpace 𝕜 ι → ℝ}
    (hpara : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (x x' y : EuclideanSpace 𝕜 ι) :
    realPolarHalf q (x + x') y = realPolarHalf q x y + realPolarHalf q x' y := by
  have hadd := TauCeti.QuadraticMap.polar_add_left_of_parallelogram
    (smul_right_injective ℝ two_ne_zero) (para_nsmul hpara) x x' y
  simp only [QuadraticMap.polar] at hadd
  dsimp only [realPolarHalf]; linarith

private lemma realPolarHalf_add_right {q : EuclideanSpace 𝕜 ι → ℝ}
    (hpara : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (x y y' : EuclideanSpace 𝕜 ι) :
    realPolarHalf q x (y + y') = realPolarHalf q x y + realPolarHalf q x y' := by
  rw [realPolarHalf_symm q x, realPolarHalf_add_left hpara,
    realPolarHalf_symm q y, realPolarHalf_symm q y']

private lemma realPolarHalf_zsmul_left {q : EuclideanSpace 𝕜 ι → ℝ}
    (hpara : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (n : ℤ) (x y : EuclideanSpace 𝕜 ι) :
    realPolarHalf q (n • x) y = (n : ℝ) * realPolarHalf q x y := by
  have hz := TauCeti.QuadraticMap.polar_zsmul_left_of_parallelogram
    (smul_right_injective ℝ two_ne_zero) (para_nsmul hpara) n x y
  simp only [QuadraticMap.polar, zsmul_eq_mul] at hz
  dsimp only [realPolarHalf]; linarith

private lemma realPolarHalf_zsmul_right {q : EuclideanSpace 𝕜 ι → ℝ}
    (hpara : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (n : ℤ) (x y : EuclideanSpace 𝕜 ι) :
    realPolarHalf q x (n • y) = (n : ℝ) * realPolarHalf q x y := by
  rw [realPolarHalf_symm q x, realPolarHalf_zsmul_left hpara, realPolarHalf_symm q y]

private lemma realPolarHalf_self {q : EuclideanSpace 𝕜 ι → ℝ}
    (hpara : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (x : EuclideanSpace 𝕜 ι) :
    realPolarHalf q x x = q x := by
  have h0 : q 0 = 0 :=
    TauCeti.QuadraticMap.map_zero_of_parallelogram (smul_right_injective ℝ two_ne_zero)
      (para_nsmul hpara)
  have hxx := hpara x x
  rw [sub_self, h0, add_zero] at hxx
  dsimp only [realPolarHalf]; linarith

private lemma realPolarHalf_rat_smul_left {q : EuclideanSpace 𝕜 ι → ℝ}
    (hpara : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (r : ℚ) (x y : EuclideanSpace 𝕜 ι) :
    realPolarHalf q ((r : ℝ) • x) y = (r : ℝ) * realPolarHalf q x y := by
  have hd_ne : (r.den : ℝ) ≠ 0 := (Nat.cast_pos.mpr r.den_pos).ne'
  have hvec : (r.den : ℤ) • ((r : ℝ) • x) = r.num • x := by
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, smul_smul,
      Int.cast_natCast, Rat.cast_def, mul_div_cancel₀ _ hd_ne]
  have hz := realPolarHalf_zsmul_left hpara (r.den : ℤ) ((r : ℝ) • x) y
  rw [hvec, realPolarHalf_zsmul_left hpara r.num x y, Int.cast_natCast] at hz
  refine mul_left_cancel₀ hd_ne ?_
  rw [← hz, ← mul_assoc, Rat.cast_def, mul_div_cancel₀ _ hd_ne]

private lemma realPolarHalf_sq_le {q : EuclideanSpace 𝕜 ι → ℝ}
    (hnn : ∀ h, 0 ≤ q h)
    (hpara : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (x y : EuclideanSpace 𝕜 ι) :
    (realPolarHalf q x y) ^ 2 ≤ q x * q y := by
  have hrat : ∀ r : ℚ, 0 ≤ (r : ℝ) ^ 2 * q x + 2 * (r : ℝ) * realPolarHalf q x y + q y := fun r ↦ by
    have hnn_z := hnn (r.num • x + (r.den : ℤ) • y)
    rw [← realPolarHalf_self hpara, realPolarHalf_add_left hpara,
      realPolarHalf_add_right hpara, realPolarHalf_add_right hpara,
      realPolarHalf_zsmul_left hpara, realPolarHalf_zsmul_right hpara,
      realPolarHalf_zsmul_left hpara, realPolarHalf_zsmul_right hpara,
      realPolarHalf_zsmul_left hpara, realPolarHalf_zsmul_right hpara,
      realPolarHalf_zsmul_left hpara, realPolarHalf_zsmul_right hpara,
      realPolarHalf_self hpara, realPolarHalf_self hpara, realPolarHalf_symm q y x,
      Int.cast_natCast] at hnn_z
    have hd_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.den_pos
    have hpoly : (r.num : ℝ) * ((r.num : ℝ) * q x) + (r.num : ℝ) * ((r.den : ℝ) *
        realPolarHalf q x y) + ((r.den : ℝ) * ((r.num : ℝ) * realPolarHalf q x y) +
        (r.den : ℝ) * ((r.den : ℝ) * q y)) =
        (r.den : ℝ) ^ 2 * ((r : ℝ) ^ 2 * q x + 2 * (r : ℝ) * realPolarHalf q x y + q y) := by
      rw [Rat.cast_def]; field_simp [hd_pos.ne']; ring
    rw [hpoly] at hnn_z
    exact nonneg_of_mul_nonneg_right hnn_z (sq_pos_of_pos hd_pos)
  have hreal : ∀ t : ℝ, 0 ≤ t ^ 2 * q x + 2 * t * realPolarHalf q x y + q y := fun t ↦ by
    let S : Set ℝ := { s : ℝ | 0 ≤ s ^ 2 * q x + 2 * s * realPolarHalf q x y + q y }
    have hcl : IsClosed S := isClosed_Ici.preimage (by fun_prop :
      Continuous fun s : ℝ ↦ s ^ 2 * q x + 2 * s * realPolarHalf q x y + q y)
    have hsub : range ((↑) : ℚ → ℝ) ⊆ S := by rintro _ ⟨r, rfl⟩; exact hrat r
    exact hcl.closure_subset_iff.mpr hsub (by rw [Rat.denseRange_cast.closure_range]; trivial)
  rcases (hnn x).eq_or_lt with hqx0 | hqx_pos
  · by_cases hs0 : realPolarHalf q x y = 0
    · simp [hs0, ← hqx0]
    · have hbad := hreal (-(q y + 1) / (2 * realPolarHalf q x y))
      rw [← hqx0, mul_zero, zero_add] at hbad
      have heq : 2 * (-(q y + 1) / (2 * realPolarHalf q x y)) * realPolarHalf q x y + q y = -1 := by
        field_simp [hs0]; ring
      linarith
  · have hopt := hreal (-realPolarHalf q x y / q x)
    have hopt' : q y - (realPolarHalf q x y) ^ 2 / q x =
        (-realPolarHalf q x y / q x) ^ 2 * q x +
          2 * (-realPolarHalf q x y / q x) * realPolarHalf q x y + q y := by
      field_simp [hqx_pos.ne']; ring
    rw [← hopt', sub_nonneg, div_le_iff₀ hqx_pos, mul_comm] at hopt
    exact hopt

private lemma realPolarHalf_real_smul_left {q : EuclideanSpace 𝕜 ι → ℝ}
    (hnn : ∀ h, 0 ≤ q h)
    (hsmul : ∀ (c : 𝕜) (h : EuclideanSpace 𝕜 ι), q (c • h) = ‖c‖ ^ 2 * q h)
    (hpara : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (t : ℝ) (x y : EuclideanSpace 𝕜 ι) :
    realPolarHalf q (t • x) y = t * realPolarHalf q x y := by
  have hrat := fun r : ℚ ↦ realPolarHalf_rat_smul_left hpara r x y
  by_contra hne
  let err := |realPolarHalf q (t • x) y - t * realPolarHalf q x y|
  have herr_pos : 0 < err := abs_pos.mpr (sub_ne_zero.mpr hne)
  let M : ℝ := Real.sqrt (q x * q y) + |realPolarHalf q x y| + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn (show t - err / M < t + err / M by
    linarith [div_pos herr_pos hM_pos])
  have hdiff_abs : |t - (r : ℝ)| < err / M := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hq_scale : q ((t - (r : ℝ)) • x) = (t - (r : ℝ)) ^ 2 * q x := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) (t - (r : ℝ)) x, hsmul, RCLike.norm_ofReal, sq_abs]
  have hcs := realPolarHalf_sq_le hnn hpara ((t - (r : ℝ)) • x) y
  rw [hq_scale, show (t - (r : ℝ)) ^ 2 * q x * q y =
      (|t - (r : ℝ)| * Real.sqrt (q x * q y)) ^ 2 by
    rw [mul_pow, sq_abs, Real.sq_sqrt (mul_nonneg (hnn x) (hnn y))]; ring] at hcs
  have hcs_abs : |realPolarHalf q ((t - (r : ℝ)) • x) y| ≤
      |t - (r : ℝ)| * Real.sqrt (q x * q y) :=
    abs_le.mpr (abs_le_of_sq_le_sq' hcs (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)))
  have hsplit : realPolarHalf q (t • x) y - t * realPolarHalf q x y =
      realPolarHalf q ((t - (r : ℝ)) • x) y - (t - (r : ℝ)) * realPolarHalf q x y := by
    have hneg : realPolarHalf q (-(r : ℝ) • x) y = -(r : ℝ) * realPolarHalf q x y := by
      have := realPolarHalf_zsmul_left hpara (-1) ((r : ℝ) • x) y
      simpa [neg_one_zsmul, hrat r] using this
    have h1 : realPolarHalf q ((t - (r : ℝ)) • x) y =
        realPolarHalf q (t • x) y - (r : ℝ) * realPolarHalf q x y := by
      rw [sub_smul, sub_eq_add_neg (t • x), realPolarHalf_add_left hpara, ← neg_smul, hneg]; ring
    rw [h1]; ring
  have hbound : err ≤ |t - (r : ℝ)| * (Real.sqrt (q x * q y) + |realPolarHalf q x y|) := by
    dsimp only [err]; rw [hsplit]
    calc |realPolarHalf q ((t - (r : ℝ)) • x) y - (t - (r : ℝ)) * realPolarHalf q x y|
        ≤ |realPolarHalf q ((t - (r : ℝ)) • x) y| + |(t - (r : ℝ)) * realPolarHalf q x y| :=
          abs_sub _ _
      _ ≤ |t - (r : ℝ)| * Real.sqrt (q x * q y) + |t - (r : ℝ)| * |realPolarHalf q x y| := by
          rw [abs_mul]; exact add_le_add hcs_abs le_rfl
      _ = |t - (r : ℝ)| * (Real.sqrt (q x * q y) + |realPolarHalf q x y|) := by ring
  have hstrict : |t - (r : ℝ)| * (Real.sqrt (q x * q y) + |realPolarHalf q x y|) < err := by
    have h1 : |t - (r : ℝ)| * (Real.sqrt (q x * q y) + |realPolarHalf q x y|) ≤ |t - (r : ℝ)| * M :=
      mul_le_mul_of_nonneg_left (by dsimp only [M]; linarith) (abs_nonneg _)
    have h2 : |t - (r : ℝ)| * M < (err / M) * M := mul_lt_mul_of_pos_right hdiff_abs hM_pos
    rw [div_mul_cancel₀ _ hM_pos.ne'] at h2
    exact h1.trans_lt h2
  linarith

private lemma realPolarHalf_I_symm {q : EuclideanSpace 𝕜 ι → ℝ}
    (hsmul : ∀ (c : 𝕜) (h : EuclideanSpace 𝕜 ι), q (c • h) = ‖c‖ ^ 2 * q h)
    (hpara : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (x y : EuclideanSpace 𝕜 ι) :
    realPolarHalf q ((RCLike.I : 𝕜) • y) x = -realPolarHalf q ((RCLike.I : 𝕜) • x) y := by
  rcases RCLike.I_mul_I (K := 𝕜) with hI0 | h1
  · have hz0 : ∀ z : EuclideanSpace 𝕜 ι, realPolarHalf q 0 z = 0 := fun z ↦ by
      simpa using realPolarHalf_zsmul_left hpara 0 x z
    simp [hI0, hz0]
  · have hnorm_sq : ‖(RCLike.I : 𝕜)‖ ^ 2 = 1 := by
      calc ‖(RCLike.I : 𝕜)‖ ^ 2 = ‖(RCLike.I : 𝕜) * RCLike.I‖ := by rw [sq, norm_mul]
        _ = ‖(-1 : 𝕜)‖ := by rw [h1]
        _ = 1 := by simp
    have hI_pres : ∀ u v : EuclideanSpace 𝕜 ι,
        realPolarHalf q ((RCLike.I : 𝕜) • u) ((RCLike.I : 𝕜) • v) = realPolarHalf q u v := by
      intro u v; dsimp only [realPolarHalf]
      rw [← smul_add, hsmul, hsmul, hsmul, hnorm_sq, one_mul, one_mul, one_mul]
    have hstep := hI_pres ((RCLike.I : 𝕜) • y) x
    rw [smul_smul, h1, show (-1 : 𝕜) • y = (-1 : ℤ) • y by simp,
      realPolarHalf_zsmul_left hpara (-1) y ((RCLike.I : 𝕜) • x), Int.cast_neg, Int.cast_one,
      neg_one_mul, realPolarHalf_symm q y] at hstep
    linarith

private noncomputable def sesquiPolar {q : EuclideanSpace 𝕜 ι → ℝ}
    (x y : EuclideanSpace 𝕜 ι) : 𝕜 :=
  (realPolarHalf q x y : 𝕜) + (realPolarHalf q ((RCLike.I : 𝕜) • x) y : 𝕜) * RCLike.I

private lemma sesquiPolar_conj_symm {q : EuclideanSpace 𝕜 ι → ℝ}
    (hsmul : ∀ (c : 𝕜) (h : EuclideanSpace 𝕜 ι), q (c • h) = ‖c‖ ^ 2 * q h)
    (hpara : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (x y : EuclideanSpace 𝕜 ι) :
    sesquiPolar (q := q) y x = star (sesquiPolar (q := q) x y) := by
  dsimp only [sesquiPolar]
  rw [realPolarHalf_symm q y x, realPolarHalf_I_symm hsmul hpara x y]
  simp only [RCLike.star_def, map_add, map_mul, RCLike.conj_ofReal, RCLike.conj_I (K := 𝕜),
    RCLike.ofReal_neg, neg_mul, mul_neg]

private lemma sesquiPolar_add_left {q : EuclideanSpace 𝕜 ι → ℝ}
    (hpara : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (x x' y : EuclideanSpace 𝕜 ι) :
    sesquiPolar (q := q) (x + x') y = sesquiPolar (q := q) x y + sesquiPolar (q := q) x' y := by
  dsimp only [sesquiPolar]
  rw [smul_add, realPolarHalf_add_left hpara, realPolarHalf_add_left hpara,
    RCLike.ofReal_add, RCLike.ofReal_add]
  ring

private lemma sesquiPolar_smul_left {q : EuclideanSpace 𝕜 ι → ℝ}
    (hnn : ∀ h, 0 ≤ q h)
    (hsmul : ∀ (c : 𝕜) (h : EuclideanSpace 𝕜 ι), q (c • h) = ‖c‖ ^ 2 * q h)
    (hpara : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (c : 𝕜) (x y : EuclideanSpace 𝕜 ι) :
    sesquiPolar (q := q) (c • x) y = star c * sesquiPolar (q := q) x y := by
  let a : ℝ := RCLike.re c
  let b : ℝ := RCLike.im c
  have hc : c = (a : 𝕜) + (b : 𝕜) * RCLike.I := (RCLike.re_add_im c).symm
  have hcx : c • x = a • x + b • ((RCLike.I : 𝕜) • x) := by
    rw [hc, add_smul, mul_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜) a x,
      RCLike.real_smul_eq_coe_smul (K := 𝕜) b ((RCLike.I : 𝕜) • x)]
  rcases RCLike.I_mul_I (K := 𝕜) with hI0 | h1
  · have hb0 : b = 0 := by
      have hcongr := congrArg RCLike.im hc
      simpa [b, hI0] using hcongr
    have hcx' : c • x = a • x := by rw [hcx, hb0, zero_smul, add_zero]
    dsimp only [sesquiPolar]
    rw [hcx', hI0, zero_smul, mul_zero, add_zero, mul_zero, add_zero,
      realPolarHalf_real_smul_left hnn hsmul hpara, RCLike.ofReal_mul]
    have hstar_c : star c = (a : 𝕜) := by
      rw [hc, hI0, mul_zero, add_zero, RCLike.star_def, RCLike.conj_ofReal]
    rw [hstar_c]
  · have hIcx : (RCLike.I : 𝕜) • (c • x) = a • ((RCLike.I : 𝕜) • x) + (-b) • x := by
      rw [hcx, smul_add, smul_comm, smul_comm (RCLike.I : 𝕜) b, smul_smul, h1,
        show (-1 : 𝕜) • x = (-1 : ℝ) • x by simp, smul_smul, mul_neg_one]
    have h1_re : realPolarHalf q (c • x) y =
        a * realPolarHalf q x y + b * realPolarHalf q ((RCLike.I : 𝕜) • x) y := by
      rw [hcx, realPolarHalf_add_left hpara, realPolarHalf_real_smul_left hnn hsmul hpara,
        realPolarHalf_real_smul_left hnn hsmul hpara]
    have h2_im : realPolarHalf q ((RCLike.I : 𝕜) • (c • x)) y =
        a * realPolarHalf q ((RCLike.I : 𝕜) • x) y - b * realPolarHalf q x y := by
      rw [hIcx, realPolarHalf_add_left hpara, realPolarHalf_real_smul_left hnn hsmul hpara,
        realPolarHalf_real_smul_left hnn hsmul hpara]
      ring
    have hstar_c : star c = (a : 𝕜) - (b : 𝕜) * RCLike.I := by
      rw [hc, RCLike.star_def, map_add, map_mul, RCLike.conj_ofReal, RCLike.conj_ofReal,
        RCLike.conj_I, mul_neg, sub_eq_add_neg]
    dsimp only [sesquiPolar]
    rw [h1_re, h2_im, hstar_c, RCLike.ofReal_add, RCLike.ofReal_mul, RCLike.ofReal_mul,
      RCLike.ofReal_sub, RCLike.ofReal_mul, RCLike.ofReal_mul]
    calc ((a : 𝕜) * (realPolarHalf q x y : 𝕜) +
            (b : 𝕜) * (realPolarHalf q ((RCLike.I : 𝕜) • x) y : 𝕜)) +
          ((a : 𝕜) * (realPolarHalf q ((RCLike.I : 𝕜) • x) y : 𝕜) -
            (b : 𝕜) * (realPolarHalf q x y : 𝕜)) * RCLike.I
        = ((a : 𝕜) - (b : 𝕜) * RCLike.I) *
            ((realPolarHalf q x y : 𝕜) +
              (realPolarHalf q ((RCLike.I : 𝕜) • x) y : 𝕜) * RCLike.I) +
          (b : 𝕜) * (realPolarHalf q ((RCLike.I : 𝕜) • x) y : 𝕜) *
            (RCLike.I * RCLike.I + 1) := by ring
      _ = ((a : 𝕜) - (b : 𝕜) * RCLike.I) *
            ((realPolarHalf q x y : 𝕜) +
              (realPolarHalf q ((RCLike.I : 𝕜) • x) y : 𝕜) * RCLike.I) := by
          rw [h1, neg_add_cancel, mul_zero, add_zero]

private lemma sesquiPolar_add_right {q : EuclideanSpace 𝕜 ι → ℝ}
    (hsmul : ∀ (c : 𝕜) (h : EuclideanSpace 𝕜 ι), q (c • h) = ‖c‖ ^ 2 * q h)
    (hpara : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (x y y' : EuclideanSpace 𝕜 ι) :
    sesquiPolar (q := q) x (y + y') = sesquiPolar (q := q) x y + sesquiPolar (q := q) x y' := by
  rw [sesquiPolar_conj_symm hsmul hpara (y + y') x, sesquiPolar_add_left hpara, star_add,
    ← sesquiPolar_conj_symm hsmul hpara y x, ← sesquiPolar_conj_symm hsmul hpara y' x]

private lemma sesquiPolar_smul_right {q : EuclideanSpace 𝕜 ι → ℝ}
    (hnn : ∀ h, 0 ≤ q h)
    (hsmul : ∀ (c : 𝕜) (h : EuclideanSpace 𝕜 ι), q (c • h) = ‖c‖ ^ 2 * q h)
    (hpara : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (c : 𝕜) (x y : EuclideanSpace 𝕜 ι) :
    sesquiPolar (q := q) x (c • y) = c * sesquiPolar (q := q) x y := by
  rw [sesquiPolar_conj_symm hsmul hpara (c • y) x, sesquiPolar_smul_left hnn hsmul hpara,
    star_mul', star_star, ← sesquiPolar_conj_symm hsmul hpara y x]

private lemma sesquiPolar_self {q : EuclideanSpace 𝕜 ι → ℝ}
    (hsmul : ∀ (c : 𝕜) (h : EuclideanSpace 𝕜 ι), q (c • h) = ‖c‖ ^ 2 * q h)
    (hpara : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (h : EuclideanSpace 𝕜 ι) :
    sesquiPolar (q := q) h h = (q h : 𝕜) := by
  have him : realPolarHalf q ((RCLike.I : 𝕜) • h) h = 0 := by
    have hs := realPolarHalf_I_symm hsmul hpara h h; linarith
  dsimp only [sesquiPolar]
  rw [realPolarHalf_self hpara, him, RCLike.ofReal_zero, zero_mul, add_zero]

private lemma sesquiPolar_sum_left {q : EuclideanSpace 𝕜 ι → ℝ}
    (hpara : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (s : Finset ι) (f : ι → EuclideanSpace 𝕜 ι) (y : EuclideanSpace 𝕜 ι) :
    sesquiPolar (q := q) (∑ i ∈ s, f i) y = ∑ i ∈ s, sesquiPolar (q := q) (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have hz := sesquiPolar_add_left hpara (0 : EuclideanSpace 𝕜 ι) 0 y
      rw [add_zero] at hz
      exact (add_left_cancel ((add_zero _).trans hz)).symm
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, sesquiPolar_add_left hpara, ih]

private lemma sesquiPolar_sum_right {q : EuclideanSpace 𝕜 ι → ℝ}
    (hsmul : ∀ (c : 𝕜) (h : EuclideanSpace 𝕜 ι), q (c • h) = ‖c‖ ^ 2 * q h)
    (hpara : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (x : EuclideanSpace 𝕜 ι) (s : Finset ι) (g : ι → EuclideanSpace 𝕜 ι) :
    sesquiPolar (q := q) x (∑ j ∈ s, g j) = ∑ j ∈ s, sesquiPolar (q := q) x (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have hz := sesquiPolar_add_right hsmul hpara x (0 : EuclideanSpace 𝕜 ι) 0
      rw [add_zero] at hz
      exact (add_left_cancel ((add_zero _).trans hz)).symm
  | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, sesquiPolar_add_right hsmul hpara, ih]

private lemma inner_single_toEuclideanLin_local [Fintype ι] [DecidableEq ι] (M : Matrix ι ι 𝕜)
    (i j : ι) :
    ⟪EuclideanSpace.single i (1 : 𝕜), M.toEuclideanLin (EuclideanSpace.single j (1 : 𝕜))⟫_𝕜 =
      M i j := by
  simp [EuclideanSpace.inner_single_left, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec_single]

private lemma inner_hermitianMatrixOfQuadratic [Fintype ι] [DecidableEq ι]
    {q : EuclideanSpace 𝕜 ι → ℝ} (hnn : ∀ h, 0 ≤ q h)
    (hsmul : ∀ (c : 𝕜) (h : EuclideanSpace 𝕜 ι), q (c • h) = ‖c‖ ^ 2 * q h)
    (hpara : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (x y : EuclideanSpace 𝕜 ι) :
    ⟪x, (hermitianMatrixOfQuadratic q).toEuclideanLin y⟫_𝕜 =
      (2 : 𝕜) * sesquiPolar (q := q) x y := by
  have hx : x = ∑ i : ι, x i • EuclideanSpace.single i (1 : 𝕜) := by
    ext k; simp [Finset.sum_apply, Pi.smul_apply, EuclideanSpace.single, Pi.single_apply]
  have hy : y = ∑ j : ι, y j • EuclideanSpace.single j (1 : 𝕜) := by
    ext k; simp [Finset.sum_apply, Pi.smul_apply, EuclideanSpace.single, Pi.single_apply]
  have hQ_eq : ∀ i j : ι,
      hermitianMatrixOfQuadratic q i j = (2 : 𝕜) * sesquiPolar (q := q)
        (EuclideanSpace.single i (1 : 𝕜)) (EuclideanSpace.single j (1 : 𝕜)) := fun i j ↦ by
    dsimp only [hermitianMatrixOfQuadratic, sesquiPolar, realPolarHalf]; rfl
  conv_lhs => rw [hx, sum_inner]
  conv_rhs => rw [hx, sesquiPolar_sum_left hpara, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hy, map_sum, inner_sum, sesquiPolar_sum_right hsmul hpara, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, inner_smul_left, inner_smul_right,
    sesquiPolar_smul_left hnn hsmul hpara, sesquiPolar_smul_right hnn hsmul hpara,
    inner_single_toEuclideanLin_local, hQ_eq, RCLike.star_def]
  ring

/-- The matrix `hermitianMatrixOfQuadratic q` is Hermitian positive semidefinite whenever `q ≥ 0`
is `‖·‖²`-homogeneous and satisfies the parallelogram law. -/
theorem posSemidef_hermitianMatrixOfQuadratic [Finite ι] [DecidableEq ι]
    {q : EuclideanSpace 𝕜 ι → ℝ} (hnn : ∀ h, 0 ≤ q h)
    (hsmul : ∀ (c : 𝕜) (h : EuclideanSpace 𝕜 ι), q (c • h) = ‖c‖ ^ 2 * q h)
    (hpara : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) :
    (hermitianMatrixOfQuadratic q).PosSemidef := by
  have : Fintype ι := Fintype.ofFinite ι
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v ↦ ?_⟩
  · ext i j
    change star ((2 : 𝕜) * sesquiPolar (q := q) (EuclideanSpace.single j (1 : 𝕜))
        (EuclideanSpace.single i (1 : 𝕜))) =
      (2 : 𝕜) * sesquiPolar (q := q) (EuclideanSpace.single i (1 : 𝕜))
        (EuclideanSpace.single j (1 : 𝕜))
    rw [star_mul', show star (2 : 𝕜) = 2 by simp, ← sesquiPolar_conj_symm hsmul hpara]
  · let h : EuclideanSpace 𝕜 ι := WithLp.toLp 2 v
    have hdot : star v ⬝ᵥ (hermitianMatrixOfQuadratic q) *ᵥ v =
        ⟪h, (hermitianMatrixOfQuadratic q).toEuclideanLin h⟫_𝕜 := by
      simp only [h, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, dotProduct_comm]
    rw [hdot, inner_hermitianMatrixOfQuadratic hnn hsmul hpara,
      sesquiPolar_self hsmul hpara, show (2 : 𝕜) = ((2 : ℝ) : 𝕜) from (RCLike.ofReal_ofNat 2).symm,
      ← RCLike.ofReal_mul, RCLike.ofReal_nonneg]
    exact mul_nonneg (by norm_num) (hnn h)

/-- Quadratic form identity: `(1 / 2) * RCLike.re ⟪h, (hermitianMatrixOfQuadratic q) h⟫ = q h`
for every `h : EuclideanSpace 𝕜 ι`. -/
theorem re_inner_hermitianMatrixOfQuadratic [Fintype ι] [DecidableEq ι]
    {q : EuclideanSpace 𝕜 ι → ℝ} (hnn : ∀ h, 0 ≤ q h)
    (hsmul : ∀ (c : 𝕜) (h : EuclideanSpace 𝕜 ι), q (c • h) = ‖c‖ ^ 2 * q h)
    (hpara : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (h : EuclideanSpace 𝕜 ι) :
    (1 / 2 : ℝ) * RCLike.re ⟪h, (hermitianMatrixOfQuadratic q).toEuclideanLin h⟫_𝕜 = q h := by
  rw [inner_hermitianMatrixOfQuadratic hnn hsmul hpara, sesquiPolar_self hsmul hpara,
    show (2 : 𝕜) = ((2 : ℝ) : 𝕜) from (RCLike.ofReal_ofNat 2).symm,
    ← RCLike.ofReal_mul, RCLike.ofReal_re]
  ring

/-- Loewner inequality from real-part quadratic form comparison on Hermitian matrices. -/
theorem le_of_half_re_inner_le [Fintype ι] [DecidableEq ι] {Q₁ Q₂ : Matrix ι ι 𝕜}
    (hQ₁ : Q₁.IsHermitian) (hQ₂ : Q₂.IsHermitian)
    (hle : ∀ h : EuclideanSpace 𝕜 ι,
      (1 / 2 : ℝ) * RCLike.re ⟪h, Q₁.toEuclideanLin h⟫_𝕜 ≤
        (1 / 2 : ℝ) * RCLike.re ⟪h, Q₂.toEuclideanLin h⟫_𝕜) :
    Q₁ ≤ Q₂ := by
  rw [Matrix.le_iff]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hQ₂.sub hQ₁, fun v ↦ ?_⟩
  let h : EuclideanSpace 𝕜 ι := WithLp.toLp 2 v
  have hdiff_herm : (Q₂ - Q₁).IsHermitian := hQ₂.sub hQ₁
  have hdot : star v ⬝ᵥ (Q₂ - Q₁) *ᵥ v = ⟪h, (Q₂ - Q₁).toEuclideanLin h⟫_𝕜 := by
    simp only [h, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, dotProduct_comm]
  have hconj : star ⟪h, (Q₂ - Q₁).toEuclideanLin h⟫_𝕜 = ⟪h, (Q₂ - Q₁).toEuclideanLin h⟫_𝕜 := by
    calc star ⟪h, (Q₂ - Q₁).toEuclideanLin h⟫_𝕜
        = ⟪(Q₂ - Q₁).toEuclideanLin h, h⟫_𝕜 := inner_conj_symm _ _
      _ = ⟪(Q₂ - Q₁).toEuclideanLin.adjoint h, h⟫_𝕜 := by
          rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hdiff_herm.eq]
      _ = ⟪h, (Q₂ - Q₁).toEuclideanLin h⟫_𝕜 := LinearMap.adjoint_inner_left _ _ _
  have him : RCLike.im ⟪h, (Q₂ - Q₁).toEuclideanLin h⟫_𝕜 = 0 := by
    have hstar := congrArg RCLike.im hconj
    rw [RCLike.star_def, RCLike.conj_im] at hstar
    linarith
  have hre : 0 ≤ RCLike.re ⟪h, (Q₂ - Q₁).toEuclideanLin h⟫_𝕜 := by
    rw [map_sub Matrix.toEuclideanLin Q₂ Q₁, LinearMap.sub_apply, inner_sub_right, map_sub]
    linarith [hle h]
  have heq : ⟪h, (Q₂ - Q₁).toEuclideanLin h⟫_𝕜 =
      (RCLike.re ⟪h, (Q₂ - Q₁).toEuclideanLin h⟫_𝕜 : 𝕜) := by
    have := RCLike.re_add_im ⟪h, (Q₂ - Q₁).toEuclideanLin h⟫_𝕜
    rw [him, RCLike.ofReal_zero, zero_mul, add_zero] at this
    exact this.symm
  rw [hdot, heq, RCLike.ofReal_nonneg]
  exact hre

/-- Uniqueness of the Hermitian matrix inducing a quadratic form on `EuclideanSpace 𝕜 ι`. -/
theorem eq_of_half_re_inner_eq [Fintype ι] [DecidableEq ι] {Q₁ Q₂ : Matrix ι ι 𝕜}
    (hQ₁ : Q₁.IsHermitian) (hQ₂ : Q₂.IsHermitian)
    (heq : ∀ h : EuclideanSpace 𝕜 ι,
      (1 / 2 : ℝ) * RCLike.re ⟪h, Q₁.toEuclideanLin h⟫_𝕜 =
        (1 / 2 : ℝ) * RCLike.re ⟪h, Q₂.toEuclideanLin h⟫_𝕜) :
    Q₁ = Q₂ :=
  le_antisymm (le_of_half_re_inner_le hQ₁ hQ₂ fun h ↦ (heq h).le)
    (le_of_half_re_inner_le hQ₂ hQ₁ fun h ↦ (heq h).ge)

end QuadraticRepresentation

section AvailableStorage

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Available storage `V_a(t₀, h₀)` of the Carathéodory LTV system `(A, B, C, D)` on `T`:
the supremum over future times `t₁ ≥ t₀` with `Icc t₀ t₁ ⊆ T` and locally `L²` controls `u`
of the extracted supply energy `- ∫ τ in t₀..t₁, RCLike.re ⟪u τ, y τ⟫_𝕜`. -/
@[expose] noncomputable def ltvAvailableStorage (T : Set ℝ) (A : ℝ → Matrix ι ι 𝕜)
    (B : ℝ → Matrix ι κ 𝕜) (C : ℝ → Matrix κ ι 𝕜) (D : ℝ → Matrix κ κ 𝕜)
    (t₀ : ℝ) (h₀ : EuclideanSpace 𝕜 ι) : ℝ :=
  sSup { r : ℝ | ∃ t₁ : ℝ, t₀ ≤ t₁ ∧ Icc t₀ t₁ ⊆ T ∧
    ∃ u : ℝ → EuclideanSpace 𝕜 κ, IsLocallyL2On T u ∧
      r = - ∫ τ in t₀..t₁,
        RCLike.re ⟪u τ, ltvOutput C D (ltvSol T A B u t₀ h₀) u τ⟫_𝕜 }

/-- Definitional unfolding of `PaperLib.Dynamics.ltvAvailableStorage`. -/
theorem ltvAvailableStorage_def (T : Set ℝ) (A : ℝ → Matrix ι ι 𝕜)
    (B : ℝ → Matrix ι κ 𝕜) (C : ℝ → Matrix κ ι 𝕜) (D : ℝ → Matrix κ κ 𝕜)
    (t₀ : ℝ) (h₀ : EuclideanSpace 𝕜 ι) :
    ltvAvailableStorage T A B C D t₀ h₀ =
      sSup { r : ℝ | ∃ t₁ : ℝ, t₀ ≤ t₁ ∧ Icc t₀ t₁ ⊆ T ∧
        ∃ u : ℝ → EuclideanSpace 𝕜 κ, IsLocallyL2On T u ∧
          r = - ∫ τ in t₀..t₁,
            RCLike.re ⟪u τ, ltvOutput C D (ltvSol T A B u t₀ h₀) u τ⟫_𝕜 } := rfl

private lemma zero_mem_ltvAvailableStorageSet (T : Set ℝ) (A : ℝ → Matrix ι ι 𝕜)
    (B : ℝ → Matrix ι κ 𝕜) (C : ℝ → Matrix κ ι 𝕜) (D : ℝ → Matrix κ κ 𝕜)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) (h₀ : EuclideanSpace 𝕜 ι) :
    (0 : ℝ) ∈ { r : ℝ | ∃ t₁ : ℝ, t₀ ≤ t₁ ∧ Icc t₀ t₁ ⊆ T ∧
      ∃ u : ℝ → EuclideanSpace 𝕜 κ, IsLocallyL2On T u ∧
        r = - ∫ τ in t₀..t₁,
          RCLike.re ⟪u τ, ltvOutput C D (ltvSol T A B u t₀ h₀) u τ⟫_𝕜 } :=
  ⟨t₀, le_rfl, by simpa only [Icc_self, singleton_subset_iff] using ht₀,
    0, isLocallyLpOn_zero 2 T, by simp⟩

private lemma bddAbove_ltvAvailableStorageSet_of_isLtvPassiveOn
    {T : Set ℝ} (hT : T.OrdConnected) {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜}
    {C : ℝ → Matrix κ ι 𝕜} {D : ℝ → Matrix κ κ 𝕜} {V : ℝ → EuclideanSpace 𝕜 ι → ℝ}
    (hReg : IsLtvRegularOn T A B C D) (hpas : IsLtvPassiveOn T A B C D V)
    {t₀ : ℝ} (h₀ : EuclideanSpace 𝕜 ι) :
    ∀ r ∈ { r : ℝ | ∃ t₁ : ℝ, t₀ ≤ t₁ ∧ Icc t₀ t₁ ⊆ T ∧
      ∃ u : ℝ → EuclideanSpace 𝕜 κ, IsLocallyL2On T u ∧
        r = - ∫ τ in t₀..t₁,
          RCLike.re ⟪u τ, ltvOutput C D (ltvSol T A B u t₀ h₀) u τ⟫_𝕜 },
      r ≤ V t₀ h₀ := by
  rintro r ⟨t₁, hle, hsub, u, hu, rfl⟩
  have ht₀ : t₀ ∈ T := hsub (left_mem_Icc.mpr hle)
  have ht₁ : t₁ ∈ T := hsub (right_mem_Icc.mpr hle)
  let h := ltvSol T A B u t₀ h₀
  have hsol : IsLtvSolutionOn T A B h u :=
    isLtvSolutionOn_ltvSol hT ht₀ hReg.isLocallyL1On_A hReg.isLocallyL2On_B hu h₀
  have hineq := hpas.2 t₀ t₁ hle hsub h u hu hsol
  have hV_t₁ : 0 ≤ V t₁ (h t₁) := hpas.1 t₁ ht₁ (h t₁)
  have hh0 : h t₀ = h₀ := ltvSol_self T A B u t₀ h₀
  rw [hh0] at hineq
  linarith

/-- Nonnegativity of `ltvAvailableStorage` when `t₀ ∈ T` and a passive storage functional exists. -/
theorem ltvAvailableStorage_nonneg {T : Set ℝ} (hT : T.OrdConnected)
    {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜} {C : ℝ → Matrix κ ι 𝕜}
    {D : ℝ → Matrix κ κ 𝕜} {V : ℝ → EuclideanSpace 𝕜 ι → ℝ}
    (hReg : IsLtvRegularOn T A B C D) (hpas : IsLtvPassiveOn T A B C D V)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) (h₀ : EuclideanSpace 𝕜 ι) :
    0 ≤ ltvAvailableStorage T A B C D t₀ h₀ :=
  le_csSup ⟨V t₀ h₀, bddAbove_ltvAvailableStorageSet_of_isLtvPassiveOn hT hReg hpas h₀⟩
    (zero_mem_ltvAvailableStorageSet T A B C D ht₀ h₀)

/-- Minimality upper bound: `ltvAvailableStorage ... t₀ h₀ ≤ V t₀ h₀` for every passive storage
functional `V`. -/
theorem ltvAvailableStorage_le {T : Set ℝ} (hT : T.OrdConnected)
    {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜} {C : ℝ → Matrix κ ι 𝕜}
    {D : ℝ → Matrix κ κ 𝕜} {V : ℝ → EuclideanSpace 𝕜 ι → ℝ}
    (hReg : IsLtvRegularOn T A B C D) (hpas : IsLtvPassiveOn T A B C D V)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) (h₀ : EuclideanSpace 𝕜 ι) :
    ltvAvailableStorage T A B C D t₀ h₀ ≤ V t₀ h₀ :=
  csSup_le ⟨0, zero_mem_ltvAvailableStorageSet T A B C D ht₀ h₀⟩
    (bddAbove_ltvAvailableStorageSet_of_isLtvPassiveOn hT hReg hpas h₀)

private lemma integral_supply_smul {T : Set ℝ} (hT : T.OrdConnected)
    {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜} {C : ℝ → Matrix κ ι 𝕜}
    {D : ℝ → Matrix κ κ 𝕜} (hReg : IsLtvRegularOn T A B C D)
    {t₀ t₁ : ℝ} (hsub : Icc t₀ t₁ ⊆ T) (hle : t₀ ≤ t₁)
    {u : ℝ → EuclideanSpace 𝕜 κ} (hu : IsLocallyL2On T u) (c : 𝕜)
    (h₀ : EuclideanSpace 𝕜 ι) :
    ∫ τ in t₀..t₁,
        RCLike.re ⟪c • u τ, ltvOutput C D (ltvSol T A B (fun t ↦ c • u t) t₀ (c • h₀))
          (fun t ↦ c • u t) τ⟫_𝕜 =
      ‖c‖ ^ 2 * ∫ τ in t₀..t₁,
        RCLike.re ⟪u τ, ltvOutput C D (ltvSol T A B u t₀ h₀) u τ⟫_𝕜 := by
  have ht₀ : t₀ ∈ T := hsub (left_mem_Icc.mpr hle)
  have hsol_sm := ltvSol_smul hT ht₀ hReg.isLocallyL1On_A hReg.isLocallyL2On_B hu c h₀
  have hcongr : EqOn (fun τ ↦ RCLike.re ⟪c • u τ,
      ltvOutput C D (ltvSol T A B (fun t ↦ c • u t) t₀ (c • h₀)) (fun t ↦ c • u t) τ⟫_𝕜)
      (fun τ ↦ ‖c‖ ^ 2 * RCLike.re ⟪u τ, ltvOutput C D (ltvSol T A B u t₀ h₀) u τ⟫_𝕜)
      (uIcc t₀ t₁) := by
    intro τ hτ
    have hτT : τ ∈ T := hsub (uIcc_of_le hle ▸ hτ)
    have hhτ : ltvSol T A B (fun t ↦ c • u t) t₀ (c • h₀) τ = c • ltvSol T A B u t₀ h₀ τ :=
      hsol_sm hτT
    have hyτ : ltvOutput C D (ltvSol T A B (fun t ↦ c • u t) t₀ (c • h₀))
        (fun t ↦ c • u t) τ = c • ltvOutput C D (ltvSol T A B u t₀ h₀) u τ := by
      simp only [ltvOutput_apply, hhτ, map_smul, smul_add]
    dsimp only
    rw [hyτ, inner_smul_left, inner_smul_right, ← mul_assoc, RCLike.conj_mul,
      ← RCLike.ofReal_pow, ← smul_eq_mul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.smul_re]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]

private lemma intervalIntegrable_supply_of_isLocallyL2On {T : Set ℝ} (hT : T.OrdConnected)
    {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜} {C : ℝ → Matrix κ ι 𝕜}
    {D : ℝ → Matrix κ κ 𝕜} (hReg : IsLtvRegularOn T A B C D) {t₀ a b : ℝ} (ht₀ : t₀ ∈ T)
    (hab : a ≤ b) (hsub : Icc a b ⊆ T) {w : ℝ → EuclideanSpace 𝕜 κ} (hw : IsLocallyL2On T w)
    (h₀ : EuclideanSpace 𝕜 ι) :
    IntervalIntegrable (fun τ ↦
      RCLike.re ⟪w τ, ltvOutput C D (ltvSol T A B w t₀ h₀) w τ⟫_𝕜) volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (integrableOn_inner_ltvOutput hReg.isLocallyL2On_C hReg.isLocallyLInfOn_D
      (fun x y hxy hs ↦ (isLtvSolutionOn_ltvSol hT ht₀ hReg.isLocallyL1On_A
        hReg.isLocallyL2On_B hw h₀).continuousOn hxy hs) hw hab hsub)

/-- The available storage always vanishes at the origin `h₀ = 0` under passivity (even without
assuming `V t₀ 0 = 0`). -/
theorem ltvAvailableStorage_zero {T : Set ℝ} (hT : T.OrdConnected)
    {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜} {C : ℝ → Matrix κ ι 𝕜}
    {D : ℝ → Matrix κ κ 𝕜} {V : ℝ → EuclideanSpace 𝕜 ι → ℝ}
    (hReg : IsLtvRegularOn T A B C D) (hpas : IsLtvPassiveOn T A B C D V)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    ltvAvailableStorage T A B C D t₀ 0 = 0 := by
  refine le_antisymm ?_ (ltvAvailableStorage_nonneg hT hReg hpas ht₀ 0)
  refine csSup_le ⟨0, zero_mem_ltvAvailableStorageSet T A B C D ht₀ 0⟩ ?_
  rintro r ⟨t₁, hle, hsub, u, hu, rfl⟩
  by_contra hlt
  push Not at hlt
  let r₀ := -∫ τ in t₀..t₁, RCLike.re ⟪u τ, ltvOutput C D (ltvSol T A B u t₀ 0) u τ⟫_𝕜
  have hr_pos : 0 < r₀ := hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.sqrt (max (V t₀ 0) 0 / r₀) + 1)
  let c : 𝕜 := (n : ℝ)
  have hscale := integral_supply_smul hT hReg hsub hle hu c 0
  rw [smul_zero] at hscale
  have hnorm_c : ‖c‖ = n := by simp [c]
  have heq : (n : ℝ) ^ 2 * r₀ = - ∫ τ in t₀..t₁, RCLike.re ⟪(fun t ↦ c • u t) τ,
      ltvOutput C D (ltvSol T A B (fun t ↦ c • u t) t₀ 0) (fun t ↦ c • u t) τ⟫_𝕜 := by
    dsimp only; rw [hscale, hnorm_c]; dsimp only [r₀]; ring
  have hupper := bddAbove_ltvAvailableStorageSet_of_isLtvPassiveOn hT hReg hpas 0 _
    ⟨t₁, hle, hsub, fun t ↦ c • u t, hu.smul c, heq⟩
  have hsq_gt : max (V t₀ 0) 0 / r₀ < (n : ℝ) ^ 2 := by
    calc max (V t₀ 0) 0 / r₀ = (Real.sqrt (max (V t₀ 0) 0 / r₀)) ^ 2 :=
          (Real.sq_sqrt (div_nonneg (le_max_right _ _) hr_pos.le)).symm
      _ < (n : ℝ) ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (max (V t₀ 0) 0 / r₀)])
          (by linarith)
  have hgt : V t₀ 0 < (n : ℝ) ^ 2 * r₀ :=
    (le_max_left _ _).trans_lt ((div_lt_iff₀ hr_pos).mp hsq_gt)
  linarith

/-- Passivity of the available storage `ltvAvailableStorage T A B C D` on `T`. -/
theorem isLtvPassiveOn_ltvAvailableStorage {T : Set ℝ} (hT : T.OrdConnected)
    {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜} {C : ℝ → Matrix κ ι 𝕜}
    {D : ℝ → Matrix κ κ 𝕜} {V : ℝ → EuclideanSpace 𝕜 ι → ℝ}
    (hReg : IsLtvRegularOn T A B C D) (hpas : IsLtvPassiveOn T A B C D V) :
    IsLtvPassiveOn T A B C D (ltvAvailableStorage T A B C D) := by
  refine ⟨fun t ht h ↦ ltvAvailableStorage_nonneg hT hReg hpas ht h, ?_⟩
  intro t₀ t₁ hle hsub h u hu hsol
  have ht₀ : t₀ ∈ T := hsub (left_mem_Icc.mpr hle)
  have ht₁ : t₁ ∈ T := hsub (right_mem_Icc.mpr hle)
  rw [sub_le_iff_le_add]
  refine csSup_le ⟨0, zero_mem_ltvAvailableStorageSet T A B C D ht₁ (h t₁)⟩ ?_
  rintro r₁ ⟨t₂, hle₂, hsub₂, u₂, hu₂, rfl⟩
  have ht₂ : t₂ ∈ T := hsub₂ (right_mem_Icc.mpr hle₂)
  have hle₀₂ : t₀ ≤ t₂ := hle.trans hle₂
  have hsub₀₂ : Icc t₀ t₂ ⊆ T := uIcc_of_le hle₀₂ ▸ hT.uIcc_subset ht₀ ht₂
  let uExt : ℝ → EuclideanSpace 𝕜 κ := fun t ↦ if t ≤ t₁ then u t else u₂ t
  have huExt : IsLocallyL2On T uExt := hu.piecewise t₁ hu₂
  let hExt := ltvSol T A B uExt t₀ (h t₀)
  have hpiece := ltvSol_piecewise_eq hT ht₀ ht₁ hle
    hReg.isLocallyL1On_A hReg.isLocallyL2On_B hu hu₂ (h t₀)
  have huniq : EqOn h (ltvSol T A B u t₀ (h t₀)) T :=
    eqOn_ltvSol_of_isLtvSolutionOn hT ht₀ hReg.isLocallyL1On_A hReg.isLocallyL2On_B hu hsol
  have h_eq1 : EqOn hExt h (Icc t₀ t₁) := fun τ hτ ↦
    (hpiece.1 ⟨hsub hτ, hτ.2⟩).trans (huniq (hsub hτ)).symm
  have h_eq2 : EqOn hExt (ltvSol T A B u₂ t₁ (h t₁)) (Icc t₁ t₂) := fun τ hτ ↦ by
    have h2 := hpiece.2 ⟨hsub₂ hτ, hτ.1⟩; rwa [← huniq ht₁] at h2
  have hint01 := intervalIntegrable_supply_of_isLocallyL2On hT hReg ht₀ hle hsub huExt (h t₀)
  have hint12 := intervalIntegrable_supply_of_isLocallyL2On hT hReg ht₀ hle₂ hsub₂ huExt (h t₀)
  have hcongr1 : EqOn (fun τ ↦ RCLike.re ⟪uExt τ, ltvOutput C D hExt uExt τ⟫_𝕜)
      (fun τ ↦ RCLike.re ⟪u τ, ltvOutput C D h u τ⟫_𝕜) (uIcc t₀ t₁) := fun τ hτ ↦ by
    have hτ' : τ ∈ Icc t₀ t₁ := uIcc_of_le hle ▸ hτ; dsimp only
    simp only [ltvOutput_apply, h_eq1 hτ', show uExt τ = u τ from ite_eq_left hτ'.2]
  have hcongr2 : ∀ᵐ τ ∂volume, τ ∈ uIoc t₁ t₂ →
      RCLike.re ⟪uExt τ, ltvOutput C D hExt uExt τ⟫_𝕜 =
        RCLike.re ⟪u₂ τ, ltvOutput C D (ltvSol T A B u₂ t₁ (h t₁)) u₂ τ⟫_𝕜 :=
    Eventually.of_forall fun τ hτ ↦ by
      have hτ' : τ ∈ Ioc t₁ t₂ := uIoc_of_le hle₂ ▸ hτ
      simp only [ltvOutput_apply, h_eq2 (Ioc_subset_Icc_self hτ'),
        show uExt τ = u₂ τ from ite_eq_right (not_le.mpr hτ'.1)]
  have hsplit : ∫ τ in t₀..t₂, RCLike.re ⟪uExt τ, ltvOutput C D hExt uExt τ⟫_𝕜 =
      (∫ τ in t₀..t₁, RCLike.re ⟪u τ, ltvOutput C D h u τ⟫_𝕜) +
        ∫ τ in t₁..t₂, RCLike.re ⟪u₂ τ, ltvOutput C D (ltvSol T A B u₂ t₁ (h t₁)) u₂ τ⟫_𝕜 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint01 hint12,
      intervalIntegral.integral_congr hcongr1, intervalIntegral.integral_congr_ae hcongr2]
  have hle_sup : -∫ τ in t₀..t₂, RCLike.re ⟪uExt τ, ltvOutput C D hExt uExt τ⟫_𝕜 ≤
      ltvAvailableStorage T A B C D t₀ (h t₀) :=
    le_csSup ⟨V t₀ (h t₀), bddAbove_ltvAvailableStorageSet_of_isLtvPassiveOn hT hReg hpas (h t₀)⟩
      ⟨t₂, hle₀₂, hsub₀₂, uExt, huExt, rfl⟩
  linarith

/-- Quadratic scaling of `ltvAvailableStorage`: `V_a(t₀, c • h₀) = ‖c‖² V_a(t₀, h₀)`. -/
theorem ltvAvailableStorage_smul {T : Set ℝ} (hT : T.OrdConnected)
    {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜} {C : ℝ → Matrix κ ι 𝕜}
    {D : ℝ → Matrix κ κ 𝕜} {V : ℝ → EuclideanSpace 𝕜 ι → ℝ}
    (hReg : IsLtvRegularOn T A B C D) (hpas : IsLtvPassiveOn T A B C D V)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) (c : 𝕜) (h₀ : EuclideanSpace 𝕜 ι) :
    ltvAvailableStorage T A B C D t₀ (c • h₀) = ‖c‖ ^ 2 * ltvAvailableStorage T A B C D t₀ h₀ := by
  by_cases hc : c = 0
  · subst hc; simp [ltvAvailableStorage_zero hT hReg hpas ht₀]
  · have hc_pos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
    have hcn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, zero_mem_ltvAvailableStorageSet T A B C D ht₀ (c • h₀)⟩ ?_
      rintro r ⟨t₁, hle, hsub, u, hu, rfl⟩
      have hscale := integral_supply_smul hT hReg hsub hle hu c⁻¹ (c • h₀)
      rw [inv_smul_smul₀ hc] at hscale
      have hsup : -∫ τ in t₀..t₁, RCLike.re ⟪c⁻¹ • u τ,
          ltvOutput C D (ltvSol T A B (fun t ↦ c⁻¹ • u t) t₀ h₀) (fun t ↦ c⁻¹ • u t) τ⟫_𝕜 ≤
          ltvAvailableStorage T A B C D t₀ h₀ :=
        le_csSup ⟨V t₀ h₀, bddAbove_ltvAvailableStorageSet_of_isLtvPassiveOn hT hReg hpas h₀⟩
          ⟨t₁, hle, hsub, fun t ↦ c⁻¹ • u t, hu.smul c⁻¹, rfl⟩
      have heq : -∫ τ in t₀..t₁, RCLike.re ⟪u τ, ltvOutput C D (ltvSol T A B u t₀ (c • h₀)) u τ⟫_𝕜 =
          ‖c‖ ^ 2 * (-∫ τ in t₀..t₁, RCLike.re ⟪c⁻¹ • u τ, ltvOutput C D
            (ltvSol T A B (fun t ↦ c⁻¹ • u t) t₀ h₀) (fun t ↦ c⁻¹ • u t) τ⟫_𝕜) := by
        rw [hscale, norm_inv]; field_simp [hcn]
      rw [heq]; exact mul_le_mul_of_nonneg_left hsup hc_pos.le
    · rw [← le_div_iff₀' hc_pos]
      refine csSup_le ⟨0, zero_mem_ltvAvailableStorageSet T A B C D ht₀ h₀⟩ ?_
      rintro r ⟨t₁, hle, hsub, u, hu, rfl⟩
      have hscale := integral_supply_smul hT hReg hsub hle hu c h₀
      have hsup : -∫ τ in t₀..t₁, RCLike.re ⟪c • u τ, ltvOutput C D
          (ltvSol T A B (fun t ↦ c • u t) t₀ (c • h₀)) (fun t ↦ c • u t) τ⟫_𝕜 ≤
          ltvAvailableStorage T A B C D t₀ (c • h₀) :=
        le_csSup
          ⟨V t₀ (c • h₀), bddAbove_ltvAvailableStorageSet_of_isLtvPassiveOn hT hReg hpas (c • h₀)⟩
          ⟨t₁, hle, hsub, fun t ↦ c • u t, hu.smul c, rfl⟩
      have hval : -∫ τ in t₀..t₁, RCLike.re ⟪u τ, ltvOutput C D (ltvSol T A B u t₀ h₀) u τ⟫_𝕜 =
          (-∫ τ in t₀..t₁, RCLike.re ⟪c • u τ, ltvOutput C D
            (ltvSol T A B (fun t ↦ c • u t) t₀ (c • h₀)) (fun t ↦ c • u t) τ⟫_𝕜) / ‖c‖ ^ 2 := by
        rw [hscale]; field_simp [hcn]
      rw [hval]; exact div_le_div_of_nonneg_right hsup hc_pos.le

private lemma integral_supply_zero_extend {T : Set ℝ} (hT : T.OrdConnected)
    {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜} {C : ℝ → Matrix κ ι 𝕜}
    {D : ℝ → Matrix κ κ 𝕜} (hReg : IsLtvRegularOn T A B C D)
    {t₀ t₁ tₘ : ℝ} (hle : t₀ ≤ t₁) (hleₘ : t₁ ≤ tₘ) (hsub : Icc t₀ tₘ ⊆ T)
    {u : ℝ → EuclideanSpace 𝕜 κ} (hu : IsLocallyL2On T u) (h₀ : EuclideanSpace 𝕜 ι) :
    let u' : ℝ → EuclideanSpace 𝕜 κ := fun t ↦ if t ≤ t₁ then u t else 0
    IsLocallyL2On T u' ∧
      ∫ τ in t₀..tₘ, RCLike.re ⟪u' τ, ltvOutput C D (ltvSol T A B u' t₀ h₀) u' τ⟫_𝕜 =
        ∫ τ in t₀..t₁, RCLike.re ⟪u τ, ltvOutput C D (ltvSol T A B u t₀ h₀) u τ⟫_𝕜 := by
  intro u'
  have hu' : IsLocallyL2On T u' := hu.piecewise t₁ (isLocallyLpOn_zero 2 T)
  refine ⟨hu', ?_⟩
  have ht₀ : t₀ ∈ T := hsub (left_mem_Icc.mpr (hle.trans hleₘ))
  have hpiece := ltvSol_piecewise_eq hT ht₀ (hsub ⟨hle, hleₘ⟩) hle
    hReg.isLocallyL1On_A hReg.isLocallyL2On_B hu (isLocallyLpOn_zero 2 T) h₀
  have hint01 := intervalIntegrable_supply_of_isLocallyL2On hT hReg ht₀ hle
    (fun _ hx ↦ hsub ⟨hx.1, hx.2.trans hleₘ⟩) hu' h₀
  have hint1m := intervalIntegrable_supply_of_isLocallyL2On hT hReg ht₀ hleₘ
    (fun _ hx ↦ hsub ⟨hle.trans hx.1, hx.2⟩) hu' h₀
  have hcongr1 : EqOn
      (fun τ ↦ RCLike.re ⟪u' τ, ltvOutput C D (ltvSol T A B u' t₀ h₀) u' τ⟫_𝕜)
      (fun τ ↦ RCLike.re ⟪u τ, ltvOutput C D (ltvSol T A B u t₀ h₀) u τ⟫_𝕜) (uIcc t₀ t₁) := by
    intro τ hτ
    have hτ' : τ ∈ Icc t₀ t₁ := uIcc_of_le hle ▸ hτ; dsimp only
    simp only [ltvOutput_apply, show u' τ = u τ from ite_eq_left hτ'.2,
      show ltvSol T A B u' t₀ h₀ τ = ltvSol T A B u t₀ h₀ τ from
        hpiece.1 ⟨hsub ⟨hτ'.1, hτ'.2.trans hleₘ⟩, hτ'.2⟩]
  have hcongr2 : ∀ᵐ τ ∂volume, τ ∈ uIoc t₁ tₘ →
      RCLike.re ⟪u' τ, ltvOutput C D (ltvSol T A B u' t₀ h₀) u' τ⟫_𝕜 = 0 :=
    Eventually.of_forall fun τ hτ ↦ by
      have hτ' : τ ∈ Ioc t₁ tₘ := uIoc_of_le hleₘ ▸ hτ
      simp only [show u' τ = 0 from ite_eq_right (not_le.mpr hτ'.1), inner_zero_left, map_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint01 hint1m,
    intervalIntegral.integral_congr hcongr1, intervalIntegral.integral_congr_ae hcongr2,
    intervalIntegral.integral_zero, add_zero]

private lemma ltvAvailableStorage_parallelogram_le {T : Set ℝ} (hT : T.OrdConnected)
    {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜} {C : ℝ → Matrix κ ι 𝕜}
    {D : ℝ → Matrix κ κ 𝕜} {V : ℝ → EuclideanSpace 𝕜 ι → ℝ}
    (hReg : IsLtvRegularOn T A B C D) (hpas : IsLtvPassiveOn T A B C D V)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) (x y : EuclideanSpace 𝕜 ι) :
    ltvAvailableStorage T A B C D t₀ (x + y) + ltvAvailableStorage T A B C D t₀ (x - y) ≤
      2 * ltvAvailableStorage T A B C D t₀ x + 2 * ltvAvailableStorage T A B C D t₀ y := by
  rw [← le_sub_iff_add_le]
  refine csSup_le ⟨0, zero_mem_ltvAvailableStorageSet T A B C D ht₀ (x + y)⟩ ?_
  rintro r₁ ⟨t₁, hle₁, hsub₁, u₁, hu₁, rfl⟩
  rw [le_sub_iff_add_le, add_comm _ (ltvAvailableStorage T A B C D t₀ (x - y)), ← le_sub_iff_add_le]
  refine csSup_le ⟨0, zero_mem_ltvAvailableStorageSet T A B C D ht₀ (x - y)⟩ ?_
  rintro r₂ ⟨t₂, hle₂, hsub₂, u₂, hu₂, rfl⟩
  rw [le_sub_iff_add_le, add_comm]
  let tₘ := max t₁ t₂
  have hle₁ₘ : t₁ ≤ tₘ := le_max_left _ _
  have hle₂ₘ : t₂ ≤ tₘ := le_max_right _ _
  have hle₀ₘ : t₀ ≤ tₘ := hle₁.trans hle₁ₘ
  have htₘ : tₘ ∈ T := by
    rcases le_total t₁ t₂ with h12 | h21
    · simpa only [tₘ, max_eq_right h12] using hsub₂ (right_mem_Icc.mpr hle₂)
    · simpa only [tₘ, max_eq_left h21] using hsub₁ (right_mem_Icc.mpr hle₁)
  have hsubₘ : Icc t₀ tₘ ⊆ T := uIcc_of_le hle₀ₘ ▸ hT.uIcc_subset ht₀ htₘ
  obtain ⟨hu₁', hint₁⟩ := integral_supply_zero_extend hT hReg hle₁ hle₁ₘ hsubₘ hu₁ (x + y)
  obtain ⟨hu₂', hint₂⟩ := integral_supply_zero_extend hT hReg hle₂ hle₂ₘ hsubₘ hu₂ (x - y)
  let u₁' : ℝ → EuclideanSpace 𝕜 κ := fun t ↦ if t ≤ t₁ then u₁ t else 0
  let u₂' : ℝ → EuclideanSpace 𝕜 κ := fun t ↦ if t ≤ t₂ then u₂ t else 0
  let half : 𝕜 := (2 : 𝕜)⁻¹
  let vₓ : ℝ → EuclideanSpace 𝕜 κ := fun t ↦ half • (u₁' t + u₂' t)
  let vᵧ : ℝ → EuclideanSpace 𝕜 κ := fun t ↦ half • (u₁' t - u₂' t)
  have hvₓ : IsLocallyL2On T vₓ := (hu₁'.add hu₂').smul half
  have hvᵧ : IsLocallyL2On T vᵧ := by
    have heq : vᵧ = fun t ↦ half • (u₁' t + (-1 : 𝕜) • u₂' t) := by
      funext t; simp [vᵧ, sub_eq_add_neg]
    rw [heq]; exact (hu₁'.add (hu₂'.smul (-1 : 𝕜))).smul half
  have h2ne : (2 : 𝕜) ≠ 0 := two_ne_zero
  let hx_sol := ltvSol T A B vₓ t₀ x
  let hy_sol := ltvSol T A B vᵧ t₀ y
  have hadd_sol := ltvSol_add hT ht₀ hReg.isLocallyL1On_A hReg.isLocallyL2On_B hvₓ hvᵧ x y
  have hsub_sol := ltvSol_add hT ht₀ hReg.isLocallyL1On_A hReg.isLocallyL2On_B
    hvₓ (hvᵧ.smul (-1 : 𝕜)) x (-y)
  have hu_sum : (fun t ↦ vₓ t + vᵧ t) = u₁' := funext fun t ↦ by
    dsimp only [vₓ, vᵧ]; rw [← smul_add, show (u₁' t + u₂' t) + (u₁' t - u₂' t) =
      (2 : 𝕜) • u₁' t by rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ h2ne, one_smul]
  have hu_diff : (fun t ↦ vₓ t + (-1 : 𝕜) • vᵧ t) = u₂' := funext fun t ↦ by
    dsimp only [vₓ, vᵧ]; rw [neg_one_smul, ← sub_eq_add_neg, ← smul_sub,
      show (u₁' t + u₂' t) - (u₁' t - u₂' t) = (2 : 𝕜) • u₂' t by rw [two_smul]; abel,
      smul_smul, inv_mul_cancel₀ h2ne, one_smul]
  have h1_eq : EqOn (ltvSol T A B u₁' t₀ (x + y)) (fun t ↦ hx_sol t + hy_sol t) T := fun t ht ↦ by
    have hadd := hadd_sol ht; rwa [hu_sum] at hadd
  have h2_eq : EqOn (ltvSol T A B u₂' t₀ (x - y)) (fun t ↦ hx_sol t - hy_sol t) T := fun t ht ↦ by
    have hsm := ltvSol_smul hT ht₀ hReg.isLocallyL1On_A hReg.isLocallyL2On_B hvᵧ (-1 : 𝕜) y ht
    have hsub' := hsub_sol ht
    rw [hu_diff, ← sub_eq_add_neg] at hsub'
    simp only [neg_one_smul] at hsub' hsm
    dsimp only at hsub' hsm ⊢
    rw [hsub', hsm, ← sub_eq_add_neg]
  have hint_id : EqOn
      (fun τ ↦ RCLike.re ⟪u₁' τ, ltvOutput C D (ltvSol T A B u₁' t₀ (x + y)) u₁' τ⟫_𝕜 +
        RCLike.re ⟪u₂' τ, ltvOutput C D (ltvSol T A B u₂' t₀ (x - y)) u₂' τ⟫_𝕜)
      (fun τ ↦ 2 * RCLike.re ⟪vₓ τ, ltvOutput C D hx_sol vₓ τ⟫_𝕜 +
        2 * RCLike.re ⟪vᵧ τ, ltvOutput C D hy_sol vᵧ τ⟫_𝕜) (uIcc t₀ tₘ) := fun τ hτ ↦ by
    dsimp only
    have hτT : τ ∈ T := hsubₘ (uIcc_of_le hle₀ₘ ▸ hτ)
    have hu1 : u₁' τ = vₓ τ + vᵧ τ := by rw [← hu_sum]
    have hu2 : u₂' τ = vₓ τ - vᵧ τ := by
      have h := congrFun hu_diff τ; simpa [sub_eq_add_neg] using h.symm
    have hy1 : ltvOutput C D (ltvSol T A B u₁' t₀ (x + y)) u₁' τ =
        ltvOutput C D hx_sol vₓ τ + ltvOutput C D hy_sol vᵧ τ := by
      simp only [ltvOutput_apply, h1_eq hτT, hu1, map_add]; abel
    have hy2 : ltvOutput C D (ltvSol T A B u₂' t₀ (x - y)) u₂' τ =
        ltvOutput C D hx_sol vₓ τ - ltvOutput C D hy_sol vᵧ τ := by
      simp only [ltvOutput_apply, h2_eq hτT, hu2, map_sub]; abel
    rw [hu1, hu2, hy1, hy2, inner_add_left, inner_add_right, inner_add_right,
      inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [map_add, map_sub]; ring
  have ii : ∀ {w : ℝ → EuclideanSpace 𝕜 κ} {h₀ : EuclideanSpace 𝕜 ι},
      IsLocallyL2On T w → IntervalIntegrable
        (fun τ ↦ RCLike.re ⟪w τ, ltvOutput C D (ltvSol T A B w t₀ h₀) w τ⟫_𝕜)
        volume t₀ tₘ := fun hw ↦
    intervalIntegrable_supply_of_isLocallyL2On hT hReg ht₀ hle₀ₘ hsubₘ hw _
  have hint_sum :
      (-∫ τ in t₀..t₁, RCLike.re ⟪u₁ τ, ltvOutput C D (ltvSol T A B u₁ t₀ (x + y)) u₁ τ⟫_𝕜) +
      (-∫ τ in t₀..t₂, RCLike.re ⟪u₂ τ, ltvOutput C D (ltvSol T A B u₂ t₀ (x - y)) u₂ τ⟫_𝕜) =
      2 * (-∫ τ in t₀..tₘ, RCLike.re ⟪vₓ τ, ltvOutput C D hx_sol vₓ τ⟫_𝕜) +
      2 * (-∫ τ in t₀..tₘ, RCLike.re ⟪vᵧ τ, ltvOutput C D hy_sol vᵧ τ⟫_𝕜) := by
    rw [← hint₁, ← hint₂, ← neg_add, ← intervalIntegral.integral_add (ii hu₁') (ii hu₂'),
      intervalIntegral.integral_congr hint_id,
      intervalIntegral.integral_add ((ii hvₓ).const_mul 2) ((ii hvᵧ).const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  have hmem_x : -∫ τ in t₀..tₘ, RCLike.re ⟪vₓ τ, ltvOutput C D hx_sol vₓ τ⟫_𝕜 ≤
      ltvAvailableStorage T A B C D t₀ x :=
    le_csSup ⟨V t₀ x, bddAbove_ltvAvailableStorageSet_of_isLtvPassiveOn hT hReg hpas x⟩
      ⟨tₘ, hle₀ₘ, hsubₘ, vₓ, hvₓ, rfl⟩
  have hmem_y : -∫ τ in t₀..tₘ, RCLike.re ⟪vᵧ τ, ltvOutput C D hy_sol vᵧ τ⟫_𝕜 ≤
      ltvAvailableStorage T A B C D t₀ y :=
    le_csSup ⟨V t₀ y, bddAbove_ltvAvailableStorageSet_of_isLtvPassiveOn hT hReg hpas y⟩
      ⟨tₘ, hle₀ₘ, hsubₘ, vᵧ, hvᵧ, rfl⟩
  linarith

/-- Parallelogram law for `ltvAvailableStorage`:
`V_a(t₀, x + y) + V_a(t₀, x - y) = 2 * V_a(t₀, x) + 2 * V_a(t₀, y)`. -/
theorem ltvAvailableStorage_parallelogram {T : Set ℝ} (hT : T.OrdConnected)
    {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜} {C : ℝ → Matrix κ ι 𝕜}
    {D : ℝ → Matrix κ κ 𝕜} {V : ℝ → EuclideanSpace 𝕜 ι → ℝ}
    (hReg : IsLtvRegularOn T A B C D) (hpas : IsLtvPassiveOn T A B C D V)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) (x y : EuclideanSpace 𝕜 ι) :
    ltvAvailableStorage T A B C D t₀ (x + y) + ltvAvailableStorage T A B C D t₀ (x - y) =
      2 * ltvAvailableStorage T A B C D t₀ x + 2 * ltvAvailableStorage T A B C D t₀ y := by
  refine le_antisymm (ltvAvailableStorage_parallelogram_le hT hReg hpas ht₀ x y) ?_
  have hrev := ltvAvailableStorage_parallelogram_le hT hReg hpas ht₀ (x + y) (x - y)
  have hsum : (x + y) + (x - y) = (2 : 𝕜) • x := by rw [two_smul]; abel
  have hdiff : (x + y) - (x - y) = (2 : 𝕜) • y := by rw [two_smul]; abel
  rw [hsum, hdiff, ltvAvailableStorage_smul hT hReg hpas ht₀ 2 x,
    ltvAvailableStorage_smul hT hReg hpas ht₀ 2 y] at hrev
  have hnorm2 : ‖(2 : 𝕜)‖ ^ 2 = 4 := by
    rw [← RCLike.ofReal_ofNat 2, RCLike.norm_ofReal, sq_abs]
    norm_num
  rw [hnorm2] at hrev
  linarith

/-- The canonical Hermitian matrix inducing the available storage
`ltvAvailableStorage T A B C D t`. -/
@[expose] noncomputable def ltvAvailableStorageMatrix (T : Set ℝ) (A : ℝ → Matrix ι ι 𝕜)
    (B : ℝ → Matrix ι κ 𝕜) (C : ℝ → Matrix κ ι 𝕜) (D : ℝ → Matrix κ κ 𝕜)
    (t : ℝ) : Matrix ι ι 𝕜 :=
  hermitianMatrixOfQuadratic (ltvAvailableStorage T A B C D t)

/-- Definitional unfolding of `PaperLib.Dynamics.ltvAvailableStorageMatrix`. -/
theorem ltvAvailableStorageMatrix_def (T : Set ℝ) (A : ℝ → Matrix ι ι 𝕜)
    (B : ℝ → Matrix ι κ 𝕜) (C : ℝ → Matrix κ ι 𝕜) (D : ℝ → Matrix κ κ 𝕜)
    (t : ℝ) :
    ltvAvailableStorageMatrix T A B C D t =
      hermitianMatrixOfQuadratic (ltvAvailableStorage T A B C D t) := rfl

/-- Entrywise unfolding of `PaperLib.Dynamics.ltvAvailableStorageMatrix`. -/
@[simp]
theorem ltvAvailableStorageMatrix_apply (T : Set ℝ) (A : ℝ → Matrix ι ι 𝕜)
    (B : ℝ → Matrix ι κ 𝕜) (C : ℝ → Matrix κ ι 𝕜) (D : ℝ → Matrix κ κ 𝕜)
    (t : ℝ) (i j : ι) :
    ltvAvailableStorageMatrix T A B C D t i j =
      hermitianMatrixOfQuadratic (ltvAvailableStorage T A B C D t) i j := rfl

/-- For every `t ∈ T`, `ltvAvailableStorageMatrix T A B C D t` is Hermitian
positive semidefinite. -/
theorem ltvAvailableStorageMatrix_posSemidef {T : Set ℝ} (hT : T.OrdConnected)
    {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜} {C : ℝ → Matrix κ ι 𝕜}
    {D : ℝ → Matrix κ κ 𝕜} {V : ℝ → EuclideanSpace 𝕜 ι → ℝ}
    (hReg : IsLtvRegularOn T A B C D) (hpas : IsLtvPassiveOn T A B C D V)
    {t : ℝ} (ht : t ∈ T) :
    (ltvAvailableStorageMatrix T A B C D t).PosSemidef :=
  posSemidef_hermitianMatrixOfQuadratic
    (ltvAvailableStorage_nonneg hT hReg hpas ht)
    (ltvAvailableStorage_smul hT hReg hpas ht)
    (ltvAvailableStorage_parallelogram hT hReg hpas ht)

/-- Quadratic representation of the available storage:
`V_a(t, h) = (1 / 2) * RCLike.re ⟪h, (ltvAvailableStorageMatrix ... t).toEuclideanLin h⟫_𝕜`. -/
theorem ltvAvailableStorage_eq_quadratic {T : Set ℝ} (hT : T.OrdConnected)
    {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜} {C : ℝ → Matrix κ ι 𝕜}
    {D : ℝ → Matrix κ κ 𝕜} {V : ℝ → EuclideanSpace 𝕜 ι → ℝ}
    (hReg : IsLtvRegularOn T A B C D) (hpas : IsLtvPassiveOn T A B C D V)
    {t : ℝ} (ht : t ∈ T) (h : EuclideanSpace 𝕜 ι) :
    ltvAvailableStorage T A B C D t h =
      (1 / 2 : ℝ) * RCLike.re ⟪h, (ltvAvailableStorageMatrix T A B C D t).toEuclideanLin h⟫_𝕜 :=
  (re_inner_hermitianMatrixOfQuadratic
    (ltvAvailableStorage_nonneg hT hReg hpas ht)
    (ltvAvailableStorage_smul hT hReg hpas ht)
    (ltvAvailableStorage_parallelogram hT hReg hpas ht) h).symm

/-- Passivity of the quadratic form induced by `ltvAvailableStorageMatrix`. -/
theorem isLtvPassiveOn_ltvAvailableStorageMatrix {T : Set ℝ} (hT : T.OrdConnected)
    {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜} {C : ℝ → Matrix κ ι 𝕜}
    {D : ℝ → Matrix κ κ 𝕜} {V : ℝ → EuclideanSpace 𝕜 ι → ℝ}
    (hReg : IsLtvRegularOn T A B C D) (hpas : IsLtvPassiveOn T A B C D V) :
    IsLtvPassiveOn T A B C D (fun t h ↦
      (1 / 2 : ℝ) * RCLike.re ⟪h, (ltvAvailableStorageMatrix T A B C D t).toEuclideanLin h⟫_𝕜) := by
  have hpas_a := isLtvPassiveOn_ltvAvailableStorage hT hReg hpas
  refine ⟨fun t ht h ↦ ?_, fun t₀ t₁ hle hsub h u hu hsol ↦ ?_⟩
  · dsimp only; rw [← ltvAvailableStorage_eq_quadratic hT hReg hpas ht h]; exact hpas_a.1 t ht h
  · have ht₀ : t₀ ∈ T := hsub (left_mem_Icc.mpr hle)
    have ht₁ : t₁ ∈ T := hsub (right_mem_Icc.mpr hle)
    dsimp only
    rw [← ltvAvailableStorage_eq_quadratic hT hReg hpas ht₁,
      ← ltvAvailableStorage_eq_quadratic hT hReg hpas ht₀]
    exact hpas_a.2 t₀ t₁ hle hsub h u hu hsol

/-- Loewner minimality of `ltvAvailableStorageMatrix` among all Hermitian passive quadratic
storages `Q`. -/
theorem ltvAvailableStorageMatrix_le {T : Set ℝ} (hT : T.OrdConnected)
    {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜} {C : ℝ → Matrix κ ι 𝕜}
    {D : ℝ → Matrix κ κ 𝕜} {Q : ℝ → Matrix ι ι 𝕜}
    (hReg : IsLtvRegularOn T A B C D)
    (hHerm : ∀ t ∈ T, (Q t).IsHermitian)
    (hpas : IsLtvPassiveOn T A B C D (fun t h ↦
      (1 / 2 : ℝ) * RCLike.re ⟪h, (Q t).toEuclideanLin h⟫_𝕜))
    {t : ℝ} (ht : t ∈ T) :
    ltvAvailableStorageMatrix T A B C D t ≤ Q t := by
  refine le_of_half_re_inner_le (ltvAvailableStorageMatrix_posSemidef hT hReg hpas ht).isHermitian
    (hHerm t ht) fun h ↦ ?_
  rw [← ltvAvailableStorage_eq_quadratic hT hReg hpas ht h]
  exact ltvAvailableStorage_le hT hReg hpas ht h

/-- Uniqueness of `ltvAvailableStorageMatrix`: any Hermitian family inducing
`ltvAvailableStorage` on `T` coincides pointwise on `T` with `ltvAvailableStorageMatrix`. -/
theorem ltvAvailableStorageMatrix_unique {T : Set ℝ} (hT : T.OrdConnected)
    {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜} {C : ℝ → Matrix κ ι 𝕜}
    {D : ℝ → Matrix κ κ 𝕜} {V : ℝ → EuclideanSpace 𝕜 ι → ℝ} {Q : ℝ → Matrix ι ι 𝕜}
    (hReg : IsLtvRegularOn T A B C D) (hpas : IsLtvPassiveOn T A B C D V)
    (hHerm : ∀ t ∈ T, (Q t).IsHermitian)
    (hquad : ∀ t ∈ T, ∀ h : EuclideanSpace 𝕜 ι,
      ltvAvailableStorage T A B C D t h = (1 / 2 : ℝ) * RCLike.re ⟪h, (Q t).toEuclideanLin h⟫_𝕜)
    {t : ℝ} (ht : t ∈ T) :
    Q t = ltvAvailableStorageMatrix T A B C D t :=
  eq_of_half_re_inner_eq (hHerm t ht)
    (ltvAvailableStorageMatrix_posSemidef hT hReg hpas ht).isHermitian fun h ↦
    (hquad t ht h).symm.trans (ltvAvailableStorage_eq_quadratic hT hReg hpas ht h)

end AvailableStorage

section RegularityAndRank

variable {𝕜 ι κ : Type*} [RCLike 𝕜]

/-- Congruence of `IsLocallyAUCOn T` under pointwise equality on `T`. -/
theorem isLocallyAUCOn_congr [DecidableEq ι] {T : Set ℝ} {Q₁ Q₂ : ℝ → Matrix ι ι 𝕜}
    (heq : EqOn Q₁ Q₂ T) (hQ₁ : IsLocallyAUCOn T Q₁) : IsLocallyAUCOn T Q₂ := by
  refine ⟨fun t ht ↦ heq ht ▸ hQ₁.isHermitian ht, fun a b hab hsub ↦ ⟨fun i j ↦ ?_, ?_⟩⟩
  · have hbv₁ := hQ₁.boundedVariationOn_apply hab hsub i j
    refine ne_top_of_le_ne_top hbv₁ (le_of_eq (eVariationOn.congr fun t ht ↦ ?_))
    exact congrArg (fun M : Matrix ι ι 𝕜 ↦ M i j) (heq (hsub ht)).symm
  · intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := (hQ₁.2 a b hab hsub).2 ε hε
    refine ⟨δ, hδ_pos, fun m aₖ bₖ hle hsubk hdisj hsum ↦ ?_⟩
    have hsum_eq : ∑ i : Fin m, (Q₂ (bₖ i) - Q₂ (aₖ i)) =
        ∑ i : Fin m, (Q₁ (bₖ i) - Q₁ (aₖ i)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [heq (hsub (hsubk i (right_mem_Icc.mpr (hle i)))),
          heq (hsub (hsubk i (left_mem_Icc.mpr (hle i))))]
    rw [hsum_eq]
    exact hδ m aₖ bₖ hle hsubk hdisj hsum

private lemma conjTranspose_mul_isHermitian [Fintype ι] {Φ Q : Matrix ι ι 𝕜}
    (hQ : Q.IsHermitian) : (Φᴴ * Q * Φ).IsHermitian := by
  change (Φᴴ * Q * Φ)ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hQ.eq, Matrix.mul_assoc]

/-- Congruence of a passive quadratic storage matrix `Q` by the fundamental state-transition
matrix `Φ t = ltvTransition T A t_* t` produces a Loewner-antitone matrix family
`Q̃ t = (Φ t)ᴴ * Q t * Φ t` on `T`. -/
theorem antitoneOn_conjTranspose_transition_mul_of_isLtvPassiveOn
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {T : Set ℝ} (hT : T.OrdConnected) {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜}
    {C : ℝ → Matrix κ ι 𝕜} {D : ℝ → Matrix κ κ 𝕜} {Q : ℝ → Matrix ι ι 𝕜}
    (hReg : IsLtvRegularOn T A B C D)
    (hPSD : ∀ t ∈ T, (Q t).PosSemidef)
    (hpas : IsLtvPassiveOn T A B C D (fun t h ↦
      (1 / 2 : ℝ) * RCLike.re ⟪h, (Q t).toEuclideanLin h⟫_𝕜))
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    AntitoneOn (fun t ↦ (ltvTransition T A t₀ t)ᴴ * Q t * ltvTransition T A t₀ t) T := by
  intro s hs t ht hst
  refine le_of_half_re_inner_le (conjTranspose_mul_isHermitian (hPSD t ht).isHermitian)
    (conjTranspose_mul_isHermitian (hPSD s hs).isHermitian) fun v ↦ ?_
  rw [← Matrix.inner_toEuclideanLin_toEuclideanLin, ← Matrix.inner_toEuclideanLin_toEuclideanLin,
    ltvTransition_mulVec hT B ht₀ hs hReg.isLocallyL1On_A v,
    ltvTransition_mulVec hT B ht₀ ht hReg.isLocallyL1On_A v]
  have hsol := isLtvSolutionOn_ltvSol hT ht₀ hReg.isLocallyL1On_A hReg.isLocallyL2On_B
    (isLocallyLpOn_zero 2 T) v
  have hineq := hpas.2 s t hst (uIcc_of_le hst ▸ hT.uIcc_subset hs ht) (ltvSol T A B 0 t₀ v) 0
    (isLocallyLpOn_zero 2 T) hsol
  simpa only [Pi.zero_apply, inner_zero_left, map_zero, intervalIntegral.integral_zero,
    sub_nonpos] using hineq

/-- Any passive Hermitian positive semidefinite quadratic storage matrix `Q` belongs to
`IsLocallyAUCOn T`. -/
theorem isLocallyAUCOn_of_isLtvPassiveOn
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {T : Set ℝ} (hT : T.OrdConnected) {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜}
    {C : ℝ → Matrix κ ι 𝕜} {D : ℝ → Matrix κ κ 𝕜} {Q : ℝ → Matrix ι ι 𝕜}
    (hReg : IsLtvRegularOn T A B C D)
    (hPSD : ∀ t ∈ T, (Q t).PosSemidef)
    (hpas : IsLtvPassiveOn T A B C D (fun t h ↦
      (1 / 2 : ℝ) * RCLike.re ⟪h, (Q t).toEuclideanLin h⟫_𝕜)) :
    IsLocallyAUCOn T Q := by
  by_cases hTne : T.Nonempty
  · rcases hTne with ⟨t₀, ht₀⟩
    let Φ : ℝ → Matrix ι ι 𝕜 := ltvTransition T A t₀
    let Ψ : ℝ → Matrix ι ι 𝕜 := ltvInvTransition T A t₀
    let QConj : ℝ → Matrix ι ι 𝕜 := fun t ↦ (Φ t)ᴴ * Q t * Φ t
    have hQ_anti : AntitoneOn QConj T :=
      antitoneOn_conjTranspose_transition_mul_of_isLtvPassiveOn hT hReg hPSD hpas ht₀
    have hQ_auc : IsLocallyAUCOn T QConj := IsLocallyAUCOn.of_antitoneOn
      (fun t ht ↦ conjTranspose_mul_isHermitian (hPSD t ht).isHermitian) hQ_anti
    refine isLocallyAUCOn_congr (fun t ht ↦ ?_) (hQ_auc.congr_locallyAC hQ_anti
      (isLocallyMatrixACOn_ltvInvTransition hT ht₀ hReg.isLocallyL1On_A))
    calc (Ψ t)ᴴ * QConj t * Ψ t
        = (Φ t * Ψ t)ᴴ * Q t * (Φ t * Ψ t) := by
          rw [Matrix.conjTranspose_mul]; simp only [QConj, Matrix.mul_assoc]
      _ = 1ᴴ * Q t * 1 := by rw [ltvTransition_mul_ltvInvTransition hT ht₀ ht hReg.isLocallyL1On_A]
      _ = Q t := by simp
  · rw [Set.not_nonempty_iff_eq_empty] at hTne; subst hTne
    exact ⟨fun _ h ↦ h.elim, fun a _ hab hsub ↦ False.elim (hsub (left_mem_Icc.mpr hab))⟩

/-- Weakly non-increasing rank for any passive positive semidefinite quadratic storage matrix
family `Q` on `T`. -/
theorem antitoneOn_rank_of_isLtvPassiveOn
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {T : Set ℝ} (hT : T.OrdConnected) {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜}
    {C : ℝ → Matrix κ ι 𝕜} {D : ℝ → Matrix κ κ 𝕜} {Q : ℝ → Matrix ι ι 𝕜}
    (hReg : IsLtvRegularOn T A B C D)
    (hPSD : ∀ t ∈ T, (Q t).PosSemidef)
    (hpas : IsLtvPassiveOn T A B C D (fun t h ↦
      (1 / 2 : ℝ) * RCLike.re ⟪h, (Q t).toEuclideanLin h⟫_𝕜)) :
    AntitoneOn (fun t ↦ (Q t).rank) T := by
  by_cases hTne : T.Nonempty
  · rcases hTne with ⟨t₀, ht₀⟩
    let Φ : ℝ → Matrix ι ι 𝕜 := ltvTransition T A t₀
    have hrank_anti := antitoneOn_rank_of_antitoneOn_posSemidef
      (fun t ht ↦ (hPSD t ht).conjTranspose_mul_mul_same (Φ t))
      (antitoneOn_conjTranspose_transition_mul_of_isLtvPassiveOn hT hReg hPSD hpas ht₀)
    have hrank_eq : ∀ t ∈ T, ((Φ t)ᴴ * Q t * Φ t).rank = (Q t).rank := fun t ht ↦ by
      have hdet : (Φ t).det ≠ 0 := ltvTransition_det_ne_zero hT ht₀ ht hReg.isLocallyL1On_A
      rw [Matrix.rank_mul_eq_left_of_det_ne_zero (Φ t) ((Φ t)ᴴ * Q t) hdet,
        Matrix.rank_mul_eq_right_of_det_ne_zero (Φ t)ᴴ (Q t)
          (by rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hdet)]
    intro s hs t ht hst; dsimp only
    rw [← hrank_eq s hs, ← hrank_eq t ht]; exact hrank_anti hs ht hst
  · rw [Set.not_nonempty_iff_eq_empty] at hTne; subst hTne; exact fun _ h ↦ h.elim

/-- Weakly non-decreasing kernel dimension for any passive positive semidefinite quadratic storage
matrix family `Q` on `T`. -/
theorem monotoneOn_finrank_ker_of_isLtvPassiveOn
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {T : Set ℝ} (hT : T.OrdConnected) {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜}
    {C : ℝ → Matrix κ ι 𝕜} {D : ℝ → Matrix κ κ 𝕜} {Q : ℝ → Matrix ι ι 𝕜}
    (hReg : IsLtvRegularOn T A B C D)
    (hPSD : ∀ t ∈ T, (Q t).PosSemidef)
    (hpas : IsLtvPassiveOn T A B C D (fun t h ↦
      (1 / 2 : ℝ) * RCLike.re ⟪h, (Q t).toEuclideanLin h⟫_𝕜)) :
    MonotoneOn (fun t ↦ Module.finrank 𝕜 (LinearMap.ker (Q t).toEuclideanLin)) T := by
  have hrank_anti := antitoneOn_rank_of_isLtvPassiveOn hT hReg hPSD hpas
  intro s hs t ht hst
  have hrs := (Q s).toEuclideanLin.finrank_range_add_finrank_ker
  have hrt := (Q t).toEuclideanLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank_eq_finrank_range_toEuclideanLin] at hrs hrt
  have hle : (Q t).rank ≤ (Q s).rank := hrank_anti hs ht hst
  dsimp only; omega

/-- The canonical minimal storage matrix `ltvAvailableStorageMatrix T A B C D` belongs to
`IsLocallyAUCOn T` whenever the system is passive. -/
theorem isLocallyAUCOn_ltvAvailableStorageMatrix
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {T : Set ℝ} (hT : T.OrdConnected) {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜}
    {C : ℝ → Matrix κ ι 𝕜} {D : ℝ → Matrix κ κ 𝕜} {V : ℝ → EuclideanSpace 𝕜 ι → ℝ}
    (hReg : IsLtvRegularOn T A B C D) (hpas : IsLtvPassiveOn T A B C D V) :
    IsLocallyAUCOn T (ltvAvailableStorageMatrix T A B C D) :=
  isLocallyAUCOn_of_isLtvPassiveOn hT hReg
    (fun _ ht ↦ ltvAvailableStorageMatrix_posSemidef hT hReg hpas ht)
    (isLtvPassiveOn_ltvAvailableStorageMatrix hT hReg hpas)

/-- Weakly non-increasing rank of `ltvAvailableStorageMatrix T A B C D` on `T`. -/
theorem antitoneOn_rank_ltvAvailableStorageMatrix
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {T : Set ℝ} (hT : T.OrdConnected) {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜}
    {C : ℝ → Matrix κ ι 𝕜} {D : ℝ → Matrix κ κ 𝕜} {V : ℝ → EuclideanSpace 𝕜 ι → ℝ}
    (hReg : IsLtvRegularOn T A B C D) (hpas : IsLtvPassiveOn T A B C D V) :
    AntitoneOn (fun t ↦ (ltvAvailableStorageMatrix T A B C D t).rank) T :=
  antitoneOn_rank_of_isLtvPassiveOn hT hReg
    (fun _ ht ↦ ltvAvailableStorageMatrix_posSemidef hT hReg hpas ht)
    (isLtvPassiveOn_ltvAvailableStorageMatrix hT hReg hpas)

/-- Weakly non-decreasing kernel dimension of `ltvAvailableStorageMatrix T A B C D` on `T`. -/
theorem monotoneOn_finrank_ker_ltvAvailableStorageMatrix
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {T : Set ℝ} (hT : T.OrdConnected) {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜}
    {C : ℝ → Matrix κ ι 𝕜} {D : ℝ → Matrix κ κ 𝕜} {V : ℝ → EuclideanSpace 𝕜 ι → ℝ}
    (hReg : IsLtvRegularOn T A B C D) (hpas : IsLtvPassiveOn T A B C D V) :
    MonotoneOn (fun t ↦
      Module.finrank 𝕜 (LinearMap.ker (ltvAvailableStorageMatrix T A B C D t).toEuclideanLin)) T :=
  monotoneOn_finrank_ker_of_isLtvPassiveOn hT hReg
    (fun _ ht ↦ ltvAvailableStorageMatrix_posSemidef hT hReg hpas ht)
    (isLtvPassiveOn_ltvAvailableStorageMatrix hT hReg hpas)

end RegularityAndRank

section Witnesses

private lemma fin1_toEuclideanLin (M : Matrix (Fin 1) (Fin 1) ℝ)
    (v : EuclideanSpace ℝ (Fin 1)) : M.toEuclideanLin v = M 0 0 • v := by
  ext i; fin_cases i; simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

private lemma isLtvSolutionOn_smul_const_witness {T : Set ℝ}
    {A B C D : ℝ → Matrix (Fin 1) (Fin 1) ℝ} (hReg : IsLtvRegularOn T A B C D) {φ φ' : ℝ → ℝ}
    {h₀ : EuclideanSpace ℝ (Fin 1)} {u : ℝ → EuclideanSpace ℝ (Fin 1)} (hu : IsLocallyL2On T u)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ'_cont : Continuous φ')
    (hode : ∀ τ, (A τ).toEuclideanLin (φ τ • h₀) + (B τ).toEuclideanLin (u τ) = φ' τ • h₀) :
    IsLtvSolutionOn T A B (fun t ↦ φ t • h₀) u := by
  intro a b hab hsub
  have h_cont : Continuous fun t ↦ φ t • h₀ :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hφ t).continuousAt).smul continuous_const
  have h_eq : ∀ s ∈ Icc a b, φ s • h₀ = φ a • h₀ +
      ∫ τ in a..s, ((A τ).toEuclideanLin (φ τ • h₀) + (B τ).toEuclideanLin (u τ)) := fun s _ ↦ by
    rw [intervalIntegral.integral_congr fun τ _ ↦ hode τ, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hφ τ)
        (hφ'_cont.intervalIntegrable a s), sub_smul, add_sub_cancel]
  have hg_int : IntegrableOn
      (fun τ ↦ (A τ).toEuclideanLin (φ τ • h₀) + (B τ).toEuclideanLin (u τ)) (Icc a b) :=
    (hReg.isLocallyL1On_A.integrableOn_toEuclideanLin_continuousOn hab hsub
      h_cont.continuousOn).add (hReg.isLocallyL2On_B.integrableOn_toEuclideanLin hu hab hsub)
  exact ⟨((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab hg_int).mpr h_eq).1, h_eq⟩

/-- **Positive exact available-storage witness:** on `T = [0, ∞)` for the 1D strictly
dissipative system `A = -1, B = 1, C = 1, D = 0`, the system is `IsLtvRegularOn`, its available
storage equals `(1 / 2) ‖h₀‖²`, and `ltvAvailableStorageMatrix T A B C D t₀ = 1` for `t₀ ≥ 0`. -/
private theorem ltvAvailableStorage_strictly_dissipative_witness :
    let T : Set ℝ := Ici 0
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ -1
    let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let C : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let D : ℝ → Matrix (Fin 1) (Fin 1) ℝ := 0
    IsLtvRegularOn T A B C D ∧
      ∀ t₀ : ℝ, 0 ≤ t₀ →
        (∀ h₀ : EuclideanSpace ℝ (Fin 1),
          ltvAvailableStorage T A B C D t₀ h₀ = (1 / 2 : ℝ) * ‖h₀‖ ^ 2) ∧
        ltvAvailableStorageMatrix T A B C D t₀ = 1 := by
  intro T A B C D
  have hReg : IsLtvRegularOn T A B C D :=
    ⟨isLocallyLpOn_const 1 T (-1), isLocallyLpOn_const 2 T 1,
      isLocallyLpOn_const 2 T 1, isLocallyLpOn_zero ⊤ T⟩
  let V : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ h ↦ (1 / 2 : ℝ) * ‖h‖ ^ 2
  have hpas : IsLtvPassiveOn T A B C D V := by
    refine ⟨fun _ _ _ ↦ by positivity, fun t₀ t₁ hle hsub h u hu hsol ↦ ?_⟩
    have hφ_ac : AbsolutelyContinuousOnInterval (fun t ↦ V t (h t)) t₀ t₁ := by
      have hn := (LipschitzWith.of_dist_le_mul (K := 1)
        (f := (norm : EuclideanSpace ℝ (Fin 1) → ℝ)) fun x y ↦ by
          simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y
        ).comp_absolutelyContinuousOnInterval (hsol.locallyACOn t₀ t₁ hle hsub)
      have hsq_ac := (LipschitzWith.of_dist_le_mul (K := 1) (f := fun x : ℝ ↦ (1 / 2 : ℝ) * x)
        fun x y ↦ by
          rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_one, one_mul,
            abs_of_nonneg (by positivity)]
          linarith [abs_nonneg (x - y)]).comp_absolutelyContinuousOnInterval (hn.mul hn)
      convert hsq_ac using 1; ext t; simp [V, sq]
    have hφ_deriv : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
        deriv (fun s ↦ V s (h s)) t ≤ RCLike.re ⟪u t, ltvOutput C D h u t⟫_ℝ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
        (hsol.ae_hasDerivAt ordConnected_Ici hReg.isLocallyL1On_A hReg.isLocallyL2On_B hu)] with
        t ht
      have hsq_fn : (fun s ↦ (1 / 2 : ℝ) * ‖h s‖ ^ 2) = fun s ↦ (1 / 2 : ℝ) * ⟪h s, h s⟫_ℝ := by
        ext s; rw [real_inner_self_eq_norm_sq]
      have hsq : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖h s‖ ^ 2)
          ⟪h t, (A t).toEuclideanLin (h t) + (B t).toEuclideanLin (u t)⟫_ℝ t := by
        rw [hsq_fn]
        refine ((ht.inner ℝ ht).const_mul (1 / 2 : ℝ)).congr_deriv ?_; rw [real_inner_comm]; ring
      rw [hsq.deriv, inner_add_right, ltvOutput_apply, fin1_toEuclideanLin (A t),
        fin1_toEuclideanLin (B t), fin1_toEuclideanLin (C t), fin1_toEuclideanLin (D t)]
      simp only [A, B, C, D, Matrix.neg_apply, Matrix.one_apply_eq, Pi.zero_apply,
        Matrix.zero_apply, neg_smul, one_smul, zero_smul, add_zero, RCLike.re_to_real,
        inner_neg_right, real_inner_self_eq_norm_sq, real_inner_comm (u t) (h t)]
      nlinarith [sq_nonneg ‖h t‖]
    rw [← hφ_ac.integral_deriv_eq_sub]
    exact intervalIntegral.integral_mono_ae_restrict hle hφ_ac.intervalIntegrable_deriv
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr
        (integrableOn_inner_ltvOutput hReg.isLocallyL2On_C hReg.isLocallyLInfOn_D
          (fun a b hab hs ↦ hsol.continuousOn hab hs) hu hle hsub)) hφ_deriv
  refine ⟨hReg, fun t₀ ht₀ ↦ ?_⟩
  have hval : ∀ h₀ : EuclideanSpace ℝ (Fin 1),
      ltvAvailableStorage T A B C D t₀ h₀ = (1 / 2 : ℝ) * ‖h₀‖ ^ 2 := fun h₀ ↦ by
    refine le_antisymm (ltvAvailableStorage_le ordConnected_Ici hReg hpas ht₀ h₀) ?_
    by_cases hh0 : ‖h₀‖ ^ 2 = 0
    · rw [hh0, mul_zero]; exact ltvAvailableStorage_nonneg ordConnected_Ici hReg hpas ht₀ h₀
    · have hnorm_pos : 0 < ‖h₀‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hh0)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let k : ℝ := ε / ‖h₀‖ ^ 2
      have hk_pos : 0 < k := div_pos hε hnorm_pos
      let α := max 1 (2 / k)
      let r := 1 + α
      let L := max 1 (-Real.log (k / 2) / (2 * r) + 1)
      have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hr_pos : 0 < r := by dsimp only [r]; linarith
      have hα_gt : 1 / 2 - k / 2 < α / (2 * r) := by
        have h1 : 1 / r < k := by
          rw [div_lt_iff₀ hr_pos]; dsimp only [r]
          calc (1 : ℝ) < 2 := by norm_num
            _ = k * (2 / k) := by field_simp [hk_pos.ne']
            _ ≤ k * α := mul_le_mul_of_nonneg_left (le_max_right _ _) hk_pos.le
            _ < k * (1 + α) := by linarith
        have heq : 1 / 2 - α / (2 * r) = (1 / r) / 2 := by
          dsimp only [r]; field_simp [hr_pos.ne']; ring
        linarith
      have hL_lt : Real.exp (-2 * r * L) < k / 2 := by
        have h1 := mul_le_mul_of_nonneg_left
          (le_max_right (1 : ℝ) (-Real.log (k / 2) / (2 * r) + 1)) (by linarith : 0 ≤ 2 * r)
        have heq' : 2 * r * (-Real.log (k / 2) / (2 * r) + 1) = -Real.log (k / 2) + 2 * r := by
          field_simp [hr_pos.ne']
        calc Real.exp (-2 * r * L) < Real.exp (Real.log (k / 2)) :=
              Real.exp_lt_exp.mpr (by linarith)
          _ = k / 2 := Real.exp_log (by linarith)
      let t₁ := t₀ + L
      have hle : t₀ ≤ t₁ := by
        have : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _); dsimp only [t₁]; linarith
      have hsub : Icc t₀ t₁ ⊆ T := fun s hs ↦ ht₀.trans hs.1
      let φ : ℝ → ℝ := fun t ↦ Real.exp (-r * (t - t₀))
      let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (-α * φ t) • h₀
      have hφ_cont : Continuous φ := by fun_prop
      have hu : IsLocallyL2On T u := IsLocallyL2On.of_continuousOn fun _ _ _ _ ↦
        ((continuous_const.mul hφ_cont).smul continuous_const).continuousOn
      have h_traj_sol : IsLtvSolutionOn T A B (fun t ↦ φ t • h₀) u :=
        isLtvSolutionOn_smul_const_witness (φ' := fun t ↦ -r * φ t) hReg hu
          (fun t ↦ by
            simpa [φ, mul_comm] using (((hasDerivAt_id t).sub_const t₀).const_mul (-r)).exp)
          (continuous_const.mul hφ_cont) fun τ ↦ by
          rw [fin1_toEuclideanLin (A τ), fin1_toEuclideanLin (B τ)]
          simp only [A, B, Matrix.neg_apply, Matrix.one_apply_eq, u, r, smul_smul, ← add_smul]
          congr 1; ring
      have huniq : EqOn (fun t ↦ φ t • h₀) (ltvSol T A B u t₀ h₀) T := fun t ht ↦ by
        have h0_eq : h₀ = φ t₀ • h₀ := by simp [φ]
        conv_rhs => rw [h0_eq]
        exact eqOn_ltvSol_of_isLtvSolutionOn ordConnected_Ici ht₀
          hReg.isLocallyL1On_A hReg.isLocallyL2On_B hu h_traj_sol ht
      have hint_val : -∫ τ in t₀..t₁,
          RCLike.re ⟪u τ, ltvOutput C D (ltvSol T A B u t₀ h₀) u τ⟫_ℝ =
          (α / (2 * r)) * (1 - Real.exp (-2 * r * L)) * ‖h₀‖ ^ 2 := by
        have hcongr : EqOn (fun τ ↦ RCLike.re ⟪u τ, ltvOutput C D (ltvSol T A B u t₀ h₀) u τ⟫_ℝ)
            (fun τ ↦ (-α * ‖h₀‖ ^ 2) * Real.exp (-2 * r * (τ - t₀))) (uIcc t₀ t₁) := fun τ hτ ↦ by
          dsimp only
          rw [ltvOutput_apply, ← huniq (hsub (uIcc_of_le hle ▸ hτ)),
            fin1_toEuclideanLin (C τ), fin1_toEuclideanLin (D τ)]
          simp only [C, D, Matrix.one_apply_eq, Pi.zero_apply, Matrix.zero_apply, one_smul,
            zero_smul, add_zero, u, φ, real_inner_smul_left, real_inner_smul_right,
            real_inner_self_eq_norm_sq, RCLike.re_to_real]
          rw [show Real.exp (-r * (τ - t₀)) * (-α * Real.exp (-r * (τ - t₀)) * ‖h₀‖ ^ 2) =
            (-α * ‖h₀‖ ^ 2) * (Real.exp (-r * (τ - t₀)) * Real.exp (-r * (τ - t₀))) by ring,
            ← Real.exp_add]
          congr 3; ring
        have hF : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt (fun z ↦ Real.exp (-2 * r * (z - t₀)) / (-2 * r))
            (Real.exp (-2 * r * (τ - t₀))) τ := fun τ _ ↦ by
          refine ((((hasDerivAt_id τ).sub_const t₀).const_mul (-2 * r)).exp.div_const
            (-2 * r)).congr_deriv ?_
          dsimp only [id]; field_simp [hr_pos.ne']
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt hF
            ((by fun_prop : Continuous fun z ↦ Real.exp (-2 * r * (z - t₀))).intervalIntegrable
              t₀ t₁)]
        dsimp only [t₁]; rw [sub_self, mul_zero, Real.exp_zero, add_sub_cancel_left]
        field_simp [hr_pos.ne']; ring
      have hsup : (α / (2 * r)) * (1 - Real.exp (-2 * r * L)) * ‖h₀‖ ^ 2 ≤
          ltvAvailableStorage T A B C D t₀ h₀ :=
        le_csSup ⟨V t₀ h₀, bddAbove_ltvAvailableStorageSet_of_isLtvPassiveOn ordConnected_Ici
          hReg hpas h₀⟩ ⟨t₁, hle, hsub, u, hu, hint_val.symm⟩
      have hαr : α / (2 * r) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) zero_lt_two]; dsimp only [r]; linarith
      have hprod := mul_le_mul hαr hL_lt.le (Real.exp_pos _).le (by positivity)
      have hk_mul := mul_le_mul_of_nonneg_right (show 1 / 2 ≤
        α / (2 * r) * (1 - Real.exp (-2 * r * L)) + k by linarith) hnorm_pos.le
      rw [add_mul, div_mul_cancel₀ ε hnorm_pos.ne'] at hk_mul; linarith
  refine ⟨hval, eq_of_half_re_inner_eq (ltvAvailableStorageMatrix_posSemidef ordConnected_Ici
    hReg hpas ht₀).isHermitian Matrix.isHermitian_one fun h ↦ ?_⟩
  rw [← ltvAvailableStorage_eq_quadratic ordConnected_Ici hReg hpas ht₀ h, hval h]
  simp [Matrix.toEuclideanLin]

/-- **Non-trivial rank-drop witness in `AUC_loc`:** on `T = [0, ∞)` with `(A, B, C, D) = 0`, the
piecewise-constant matrix `Q t = (if t < 1 then 1 else 0) • 1` is passive, belongs to
`IsLocallyAUCOn T Q`, and exhibits a strict rank drop `rank (Q 0) = 1 > 0 = rank (Q 1)`. -/
private theorem quadratic_passive_rank_drop_witness :
    let T : Set ℝ := Ici 0
    let Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
      fun t ↦ (if t < 1 then (1 : ℝ) else 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (∀ t ∈ T, (Q t).PosSemidef) ∧
      IsLtvPassiveOn T (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
        (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
        (fun t h ↦ (1 / 2 : ℝ) * RCLike.re ⟪h, (Q t).toEuclideanLin h⟫_ℝ) ∧
      IsLocallyAUCOn T Q ∧ (Q 0).rank = 1 ∧ (Q 1).rank = 0 := by
  intro T Q
  have hReg : IsLtvRegularOn T (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) :=
    ⟨isLocallyLpOn_zero 1 T, isLocallyLpOn_zero 2 T,
      isLocallyLpOn_zero 2 T, isLocallyLpOn_zero ⊤ T⟩
  have hPSD : ∀ t ∈ T, (Q t).PosSemidef := fun t _ ↦ by
    dsimp only [Q]; split_ifs
    · rw [one_smul]; exact Matrix.PosSemidef.one
    · rw [zero_smul]; exact Matrix.PosSemidef.zero
  have hpas : IsLtvPassiveOn T (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (fun t h ↦ (1 / 2 : ℝ) * RCLike.re ⟪h, (Q t).toEuclideanLin h⟫_ℝ) := by
    refine ⟨fun t ht h ↦ mul_nonneg (by positivity) ?_, fun t₀ t₁ hle hsub h u hu hsol ↦ ?_⟩
    · simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, dotProduct_comm] using (hPSD t ht).re_dotProduct_nonneg h.ofLp
    · have hconst : ∀ s ∈ Icc t₀ t₁, h s = h t₀ := fun s hs ↦ by
        simpa [Pi.zero_apply, add_zero, intervalIntegral.integral_zero] using
          (hsol t₀ t₁ hle hsub).2 s hs
      rw [hconst t₁ (right_mem_Icc.mpr hle), hconst t₀ (left_mem_Icc.mpr hle)]
      have hV_noninc : (1 / 2 : ℝ) * RCLike.re ⟪h t₀, (Q t₁).toEuclideanLin (h t₀)⟫_ℝ ≤
          (1 / 2 : ℝ) * RCLike.re ⟪h t₀, (Q t₀).toEuclideanLin (h t₀)⟫_ℝ := by
        dsimp only [Q]; by_cases ht₀ : t₀ < 1 <;> by_cases ht₁ : t₁ < 1
        · simp [ht₀, ht₁]
        · simp only [ite_eq_left ht₀, ite_eq_right ht₁, one_smul, zero_smul,
            map_zero, LinearMap.zero_apply, inner_zero_right, mul_zero]
          exact mul_nonneg (by positivity) (by simp)
        · exact absurd (lt_of_le_of_lt hle ht₁) ht₀
        · simp [ht₀, ht₁]
      simpa [ltvOutput_apply, Pi.zero_apply, intervalIntegral.integral_zero] using
        sub_nonpos.mpr hV_noninc
  refine ⟨hPSD, hpas, isLocallyAUCOn_of_isLtvPassiveOn ordConnected_Ici hReg hPSD hpas, ?_, ?_⟩
  · rw [show Q 0 = 1 by simp [Q], Matrix.rank_one, Fintype.card_fin]
  · rw [show Q 1 = 0 by simp [Q], Matrix.rank_zero]

/-- **Negative sharpness witness (unbounded available storage without passivity):** on `T = [0, ∞)`
with `A = 0, B = 1, C = -1, D = 0`, the system is `IsLtvRegularOn`, yet the available-storage set
from `h₀ = 0` at `t₀ = 0` is unbounded above (`¬ BddAbove ...`). -/
private theorem ltvAvailableStorage_unbounded_without_passivity_witness :
    let T : Set ℝ := Ici 0
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let C : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ -1
    let D : ℝ → Matrix (Fin 1) (Fin 1) ℝ := 0
    IsLtvRegularOn T A B C D ∧
      ¬ BddAbove { r : ℝ | ∃ t₁ : ℝ, 0 ≤ t₁ ∧ Icc 0 t₁ ⊆ T ∧
        ∃ u : ℝ → EuclideanSpace ℝ (Fin 1), IsLocallyL2On T u ∧
          r = - ∫ τ in (0 : ℝ)..t₁,
            RCLike.re ⟪u τ, ltvOutput C D (ltvSol T A B u 0 0) u τ⟫_ℝ } := by
  intro T A B C D
  have hReg : IsLtvRegularOn T A B C D :=
    ⟨isLocallyLpOn_zero 1 T, isLocallyLpOn_const 2 T 1,
      isLocallyLpOn_const 2 T (-1), isLocallyLpOn_zero ⊤ T⟩
  refine ⟨hReg, fun ⟨M, hM⟩ ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
  have hu : IsLocallyL2On T u := isLocallyLpOn_const 2 T e₀
  have h_traj_sol : IsLtvSolutionOn T A B (fun t ↦ t • e₀) u :=
    isLtvSolutionOn_smul_const_witness hReg hu (fun t ↦ hasDerivAt_id t) continuous_const fun τ ↦ by
      rw [fin1_toEuclideanLin (A τ), fin1_toEuclideanLin (B τ)]; simp [A, B, u, e₀]
  have huniq : EqOn (fun t ↦ t • e₀) (ltvSol T A B u 0 0) T := fun t ht ↦ by
    rw [← zero_smul ℝ e₀]
    exact eqOn_ltvSol_of_isLtvSolutionOn ordConnected_Ici (mem_Ici.mpr le_rfl)
      hReg.isLocallyL1On_A hReg.isLocallyL2On_B hu h_traj_sol ht
  let t₁ := max 0 (Real.sqrt (2 * max M 0) + 1)
  have ht₁_pos : 0 ≤ t₁ := le_max_left _ _
  have ht₁_gt : M < t₁ ^ 2 / 2 := by
    have hsr := Real.sqrt_nonneg (2 * max M 0)
    have h1 : Real.sqrt (2 * max M 0) < t₁ :=
      by linarith [le_max_right (0 : ℝ) (Real.sqrt (2 * max M 0) + 1)]
    have hsq : 2 * max M 0 < t₁ ^ 2 :=
      calc 2 * max M 0 = (Real.sqrt (2 * max M 0)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ < t₁ ^ 2 := sq_lt_sq' (by linarith) h1
    linarith [le_max_left M 0]
  have hint_val : -∫ τ in (0 : ℝ)..t₁,
      RCLike.re ⟪u τ, ltvOutput C D (ltvSol T A B u 0 0) u τ⟫_ℝ = t₁ ^ 2 / 2 := by
    have hcongr : EqOn (fun τ ↦ RCLike.re ⟪u τ, ltvOutput C D (ltvSol T A B u 0 0) u τ⟫_ℝ)
        (fun τ ↦ -τ) (uIcc 0 t₁) := fun τ hτ ↦ by
      dsimp only
      rw [ltvOutput_apply, ← huniq (uIcc_of_le ht₁_pos ▸ hτ).1,
        fin1_toEuclideanLin (C τ), fin1_toEuclideanLin (D τ)]
      simp [C, D, u, e₀, EuclideanSpace.inner_single_left]
    have hint_sq : ∫ τ in (0 : ℝ)..t₁, τ = t₁ ^ 2 / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ by
        simpa using (hasDerivAt_pow 2 τ).div_const 2)
        ((by fun_prop : Continuous fun τ : ℝ ↦ τ).intervalIntegrable 0 t₁)]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg, neg_neg, hint_sq]
  linarith [hM ⟨t₁, ht₁_pos, fun _ hx ↦ hx.1, u, hu, hint_val.symm⟩]

end Witnesses

end PaperLib.Dynamics
