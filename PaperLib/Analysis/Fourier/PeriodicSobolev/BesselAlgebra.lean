module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.BesselPotential

import Mathlib.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Fourier.Monomial

/-!
# Fractional Sobolev Banach Algebras, Leray Projection, and 3D Convective Bounds

Sobolev multiplication algebra structure on $H^\sigma_{\mathrm{per}}([0, L]^d)$ above the critical
embedding threshold $\sigma > d / 2$, spectral partial derivatives, divergence-free vector fields,
the periodic Helmholtz–Leray projection $P$, and bilinear/trilinear estimates for the 3D
incompressible convective nonlinearity $B(a, b) = P((a \cdot \nabla) b)$ on
$H^s_{\mathrm{per}}([0, L]^3)^3$ for $s > 5 / 2$.

## Main declarations

* `UnitAddTorus.PeriodicBesselSobolev.mul`,
  `UnitAddTorus.PeriodicBesselSobolev.mul_cosCoeff`,
  `UnitAddTorus.PeriodicBesselSobolev.mul_sinCoeff`,
  `UnitAddTorus.PeriodicBesselSobolev.mul_comm`,
  `UnitAddTorus.PeriodicBesselSobolev.exists_norm_mul_le`,
  `UnitAddTorus.PeriodicBesselSobolev.toContinuousMap_mul`: continuous bilinear pointwise
  multiplication on $H^\sigma_{\mathrm{per}}([0, L]^d)$ for $\sigma > d / 2$ and compatibility
  with Fourier series evaluation.
* `UnitAddTorus.PeriodicBesselSobolev.partialDeriv`,
  `UnitAddTorus.PeriodicBesselSobolev.norm_partialDeriv_le`,
  `UnitAddTorus.PeriodicBesselSobolev.partialDeriv_comm_ballTrunc`,
  `UnitAddTorus.PeriodicBesselSobolev.partialDeriv_comm_besselOp`,
  `UnitAddTorus.PeriodicBesselSobolev.partialDeriv_comm`,
  `UnitAddTorus.PeriodicBesselSobolev.inner_partialDeriv_add_eq_zero`,
  `UnitAddTorus.isSpectralDivFree`: spectral partial derivatives
  $\partial_i : H^s_{\mathrm{per}}([0, L]^d) \to H^{s-1}_{\mathrm{per}}([0, L]^d)$ and
  spectral divergence-free predicate on 3D periodic vector fields.
* `UnitAddTorus.periodicLerayProj`,
  `UnitAddTorus.sum_norm_sq_periodicLerayProj_le`,
  `UnitAddTorus.norm_periodicLerayProj_le`,
  `UnitAddTorus.isSpectralDivFree_periodicLerayProj`,
  `UnitAddTorus.periodicLerayProj_of_isSpectralDivFree`,
  `UnitAddTorus.periodicLerayProj_idempotent`,
  `UnitAddTorus.periodicLerayProj_comm_ballTrunc`,
  `UnitAddTorus.periodicLerayProj_comm_besselOp`,
  `UnitAddTorus.inner_periodicLerayProj_self_adjoint`,
  `UnitAddTorus.inner_periodicLerayProj_eq_of_isSpectralDivFree`: periodic Helmholtz–Leray
  projection onto divergence-free vector fields.
* `UnitAddTorus.periodicConvect`,
  `UnitAddTorus.exists_norm_periodicConvect_le`,
  `UnitAddTorus.exists_norm_periodicConvect_sub_le`,
  `UnitAddTorus.periodicConvectTrilinear`,
  `UnitAddTorus.periodicConvectTrilinear_add_swap_eq_zero`,
  `UnitAddTorus.periodicConvectTrilinear_self_eq_zero`,
  `UnitAddTorus.divFreeModeThree`: 3D convective operator $B(a, b) = P((a \cdot \nabla) b)$ for
  $s > 5 / 2$, bilinear and Lipschitz bounds, $L^2$ trilinear skew-symmetry, and nontrivial
  divergence-free witness.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology PaperLib
open scoped ENNReal InnerProductSpace NNReal Real

namespace UnitAddTorus

namespace PeriodicBesselSobolev

/-! ### 1. Fractional Sobolev Banach-Algebra Multiplication (`σ > d / 2`) -/

section SobolevAlgebra

variable {d : ℕ} {L : ℝ}

private def shiftAddEquiv (ι : Type*) [AddCommGroup ι] : ι × ι ≃ ι × ι where
  toFun p := (p.1 + p.2, p.2)
  invFun q := (q.1 - q.2, q.2)
  left_inv p := Prod.ext (add_sub_cancel_right p.1 p.2) rfl
  right_inv q := Prod.ext (sub_add_cancel q.1 q.2) rfl
private theorem summable_sub_mul_sq {ι : Type*} [AddCommGroup ι] {a b : ι → ℝ}
    (ha : Summable fun m : ι ↦ a m ^ 2) (hb : Summable fun j : ι ↦ b j ^ 2) :
    Summable fun p : ι × ι ↦ a (p.1 - p.2) ^ 2 * b p.2 ^ 2 := by
  have hprod := ha.mul_of_nonneg hb (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
  exact ((shiftAddEquiv ι).summable_iff (f := fun q : ι × ι ↦ a (q.1 - q.2) ^ 2 * b q.2 ^ 2)).1
    (hprod.congr fun p ↦ by simp [shiftAddEquiv])
private theorem tsum_sub_mul_sq {ι : Type*} [AddCommGroup ι] {a b : ι → ℝ}
    (ha : Summable fun m : ι ↦ a m ^ 2) (hb : Summable fun j : ι ↦ b j ^ 2) :
    ∑' p : ι × ι, a (p.1 - p.2) ^ 2 * b p.2 ^ 2 = (∑' m : ι, a m ^ 2) * (∑' j : ι, b j ^ 2) := by
  have hfn : Summable fun m : ι ↦ ‖a m ^ 2‖ :=
    ha.congr fun m ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm
  have hgn : Summable fun j : ι ↦ ‖b j ^ 2‖ :=
    hb.congr fun j ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm
  rw [← (shiftAddEquiv ι).tsum_eq fun q : ι × ι ↦ a (q.1 - q.2) ^ 2 * b q.2 ^ 2]
  simp only [shiftAddEquiv, Equiv.coe_fn_mk, add_sub_cancel_right]
  rw [tsum_mul_tsum_of_summable_norm hfn hgn]
private theorem tsum_complex_cauchy_prod {ι : Type*} [AddCommGroup ι] {f g : ι → ℂ}
    (hf : Summable fun m : ι ↦ ‖f m‖) (hg : Summable fun j : ι ↦ ‖g j‖) :
    (∑' m : ι, f m) * (∑' j : ι, g j) = ∑' k : ι, ∑' j : ι, f (k - j) * g j := by
  have hprod_norm : Summable fun q : ι × ι ↦ ‖f (q.1 - q.2) * g q.2‖ := by
    simp_rw [norm_mul]
    have h1 : Summable fun p : ι × ι ↦ ‖f p.1‖ * ‖g p.2‖ :=
      hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    exact ((shiftAddEquiv ι).summable_iff (f := fun q : ι × ι ↦ ‖f (q.1 - q.2)‖ * ‖g q.2‖)).1
      (h1.congr fun p ↦ by simp [shiftAddEquiv])
  calc (∑' m : ι, f m) * (∑' j : ι, g j)
      = ∑' q : ι × ι, f q.1 * g q.2 := tsum_mul_tsum_of_summable_norm hf hg
    _ = ∑' p : ι × ι, f (p.1 - p.2) * g p.2 :=
        ((shiftAddEquiv ι).symm.tsum_eq fun q : ι × ι ↦ f q.1 * g q.2).symm
    _ = ∑' k : ι, ∑' j : ι, f (k - j) * g j := (Summable.of_norm hprod_norm).tsum_prod
private theorem cauchy_schwarz_tsum_sq {ι : Type*} (f g : ι → ℝ)
    (hf : Summable fun j : ι ↦ f j ^ 2) (hg : Summable fun j : ι ↦ g j ^ 2)
    (hfg : Summable fun j : ι ↦ f j * g j) (hf0 : ∀ j, 0 ≤ f j) (hg0 : ∀ j, 0 ≤ g j) :
    (∑' j : ι, f j * g j) ^ 2 ≤ (∑' j : ι, f j ^ 2) * (∑' j : ι, g j ^ 2) := by
  have hS : 0 ≤ (∑' j : ι, f j ^ 2) * (∑' j : ι, g j ^ 2) :=
    mul_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)
  have h1 : ∑' j : ι, f j * g j ≤ Real.sqrt ((∑' j : ι, f j ^ 2) * (∑' j : ι, g j ^ 2)) :=
    hfg.tsum_le_of_sum_le fun F ↦ Real.le_sqrt_of_sq_le <|
      (Finset.sum_mul_sq_le_sq_mul_sq F f g).trans <|
        mul_le_mul (hf.sum_le_tsum F fun _ _ ↦ sq_nonneg _)
          (hg.sum_le_tsum F fun _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)
  exact (pow_le_pow_left₀ (tsum_nonneg fun j ↦ mul_nonneg (hf0 j) (hg0 j)) h1 2).trans
    (Real.sq_sqrt hS).le
private def sobolevWeight (L σ : ℝ) (k : Fin d → ℤ) : ℝ := (1 + periodicFreqSq L k) ^ (σ / 2)
private theorem sobolevWeight_pos (L σ : ℝ) (k : Fin d → ℤ) : 0 < sobolevWeight L σ k :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)) (σ / 2)
private theorem sobolevWeight_sq (L σ : ℝ) (k : Fin d → ℤ) :
    sobolevWeight L σ k ^ 2 = (1 + periodicFreqSq L k) ^ σ := by
  have hpos := lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
  rw [sobolevWeight, sq, ← Real.rpow_add hpos]; congr 1; ring
private theorem inv_sobolevWeight_sq (L σ : ℝ) (k : Fin d → ℤ) :
    (sobolevWeight L σ k)⁻¹ ^ 2 = (1 + periodicFreqSq L k) ^ (-σ) := by
  have hpos := lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
  rw [inv_pow, sobolevWeight_sq, Real.rpow_neg hpos.le]
private theorem rpow_neg_pos (L σ : ℝ) (k : Fin d → ℤ) : 0 < (1 + periodicFreqSq L k) ^ (-σ) :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)) (-σ)
private theorem peetre_rpow_le (L : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (k j : Fin d → ℤ) :
    (1 + periodicFreqSq L k) ^ σ ≤
      (9 : ℝ) ^ σ * ((1 + periodicFreqSq L (k - j)) ^ σ + (1 + periodicFreqSq L j) ^ σ) := by
  let a : ℝ := 1 + periodicFreqSq L (k - j)
  let b : ℝ := 1 + periodicFreqSq L j
  have ha1 : 1 ≤ a := one_le_one_add_periodicFreqSq L (k - j)
  have hb1 : 1 ≤ b := one_le_one_add_periodicFreqSq L j
  have htri : Fourier.euclidFreqNorm k ≤
      Fourier.euclidFreqNorm (k - j) + Fourier.euclidFreqNorm j := by
    simpa only [sub_add_cancel] using Fourier.euclidFreqNorm_add_le (k - j) j
  have htri_sq : Fourier.euclidFreqNorm k ^ 2 ≤
      2 * (Fourier.euclidFreqNorm (k - j) ^ 2 + Fourier.euclidFreqNorm j ^ 2) := by
    have h0 : 0 ≤ Fourier.euclidFreqNorm k := Fourier.euclidFreqNorm_nonneg k
    nlinarith [sq_nonneg (Fourier.euclidFreqNorm (k - j) - Fourier.euclidFreqNorm j)]
  have hbase : 1 + periodicFreqSq L k ≤ 9 * max a b := by
    rw [Fourier.periodicFreqSq_eq_mul_euclidFreqNorm_sq L k]
    have hfa : (2 * Real.pi / L) ^ 2 * Fourier.euclidFreqNorm (k - j) ^ 2 ≤ a := by
      dsimp [a]; rw [Fourier.periodicFreqSq_eq_mul_euclidFreqNorm_sq]; linarith
    have hfb : (2 * Real.pi / L) ^ 2 * Fourier.euclidFreqNorm j ^ 2 ≤ b := by
      dsimp [b]; rw [Fourier.periodicFreqSq_eq_mul_euclidFreqNorm_sq]; linarith
    have h1 : (2 * Real.pi / L) ^ 2 * Fourier.euclidFreqNorm k ^ 2 ≤ 2 * (a + b) := by
      nlinarith [sq_nonneg (2 * Real.pi / L)]
    have := le_max_left a b; have := le_max_right a b; linarith
  have hnonneg : 0 ≤ 1 + periodicFreqSq L k :=
    zero_le_one.trans (one_le_one_add_periodicFreqSq L k)
  have hmax_nonneg : 0 ≤ max a b := zero_le_one.trans (ha1.trans (le_max_left a b))
  have hrpow : (1 + periodicFreqSq L k) ^ σ ≤ (9 : ℝ) ^ σ * (max a b) ^ σ := by
    rw [← Real.mul_rpow (by norm_num) hmax_nonneg]; exact Real.rpow_le_rpow hnonneg hbase hσ
  have hmax_rpow : (max a b) ^ σ ≤ a ^ σ + b ^ σ := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; exact le_add_of_nonneg_left (Real.rpow_nonneg (by linarith) σ)
    · rw [max_eq_left hba]; exact le_add_of_nonneg_right (Real.rpow_nonneg (by linarith) σ)
  exact hrpow.trans (mul_le_mul_of_nonneg_left hmax_rpow (Real.rpow_nonneg (by norm_num) σ))
private theorem peetre_sobolevWeight_le (L : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (k j : Fin d → ℤ) :
    sobolevWeight L σ k ≤ (3 : ℝ) ^ σ * (sobolevWeight L σ (k - j) + sobolevWeight L σ j) := by
  have hsq : sobolevWeight L σ k ^ 2 ≤
      ((3 : ℝ) ^ σ * (sobolevWeight L σ (k - j) + sobolevWeight L σ j)) ^ 2 := by
    rw [sobolevWeight_sq, mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ σ) 2,
      ← Real.rpow_mul (by norm_num)]
    have h9 : (3 : ℝ) ^ (σ * (2 : ℕ)) = (9 : ℝ) ^ σ := by
      rw [show σ * (2 : ℕ) = (2 : ℕ) * σ by ring, Real.rpow_mul (by norm_num),
        Real.rpow_natCast]; norm_num
    rw [h9]
    refine (peetre_rpow_le L hσ k j).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← sobolevWeight_sq, ← sobolevWeight_sq]
    nlinarith [sobolevWeight_pos L σ (k - j), sobolevWeight_pos L σ j]
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.rpow_nonneg (by norm_num) σ)
    (add_nonneg (sobolevWeight_pos L σ (k - j)).le (sobolevWeight_pos L σ j).le))).2
private def modeAmp {σ : ℝ} (u : PeriodicBesselSobolev d L σ) (k : Fin d → ℤ) : ℝ :=
  Real.sqrt (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2)
private theorem modeAmp_nonneg {σ : ℝ} (u : PeriodicBesselSobolev d L σ) (k : Fin d → ℤ) :
    0 ≤ modeAmp u k := Real.sqrt_nonneg _
private theorem modeAmp_sq {σ : ℝ} (u : PeriodicBesselSobolev d L σ) (k : Fin d → ℤ) :
    modeAmp u k ^ 2 = u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
private def weightedAmp {σ : ℝ} (u : PeriodicBesselSobolev d L σ) (k : Fin d → ℤ) : ℝ :=
  sobolevWeight L σ k * modeAmp u k
private theorem weightedAmp_nonneg {σ : ℝ} (u : PeriodicBesselSobolev d L σ) (k : Fin d → ℤ) :
    0 ≤ weightedAmp u k := mul_nonneg (sobolevWeight_pos L σ k).le (modeAmp_nonneg u k)
private theorem weightedAmp_sq {σ : ℝ} (u : PeriodicBesselSobolev d L σ) (k : Fin d → ℤ) :
    weightedAmp u k ^ 2 =
      (1 + periodicFreqSq L k) ^ σ * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := by
  rw [weightedAmp, mul_pow, sobolevWeight_sq, modeAmp_sq]
private theorem summable_weightedAmp_sq {σ : ℝ} (u : PeriodicBesselSobolev d L σ) :
    Summable fun k : Fin d → ℤ ↦ weightedAmp u k ^ 2 :=
  u.summable_weighted_sq.congr fun k ↦ (weightedAmp_sq u k).symm
private theorem tsum_weightedAmp_sq [Fact (0 < L)] {σ : ℝ} (u : PeriodicBesselSobolev d L σ) :
    L ^ d * ∑' k : Fin d → ℤ, weightedAmp u k ^ 2 = ‖u‖ ^ 2 := by
  rw [norm_sq_eq_tsum u]; congr 1; exact tsum_congr fun k ↦ weightedAmp_sq u k
private theorem summable_weightedAmp_prod {σ : ℝ} (u v : PeriodicBesselSobolev d L σ) :
    Summable fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦
      weightedAmp u (p.1 - p.2) ^ 2 * weightedAmp v p.2 ^ 2 :=
  summable_sub_mul_sq (summable_weightedAmp_sq u) (summable_weightedAmp_sq v)
private theorem tsum_weightedAmp_prod [Fact (0 < L)] {σ : ℝ} (u v : PeriodicBesselSobolev d L σ) :
    (L ^ d) ^ 2 *
        ∑' p : (Fin d → ℤ) × (Fin d → ℤ), weightedAmp u (p.1 - p.2) ^ 2 * weightedAmp v p.2 ^ 2 =
      ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [tsum_sub_mul_sq (summable_weightedAmp_sq u) (summable_weightedAmp_sq v),
    ← tsum_weightedAmp_sq u, ← tsum_weightedAmp_sq v]; ring
private theorem summable_inv_sobolevWeight_sq [hL : Fact (0 < L)] {σ : ℝ} (hσ : (d : ℝ) / 2 < σ) :
    Summable fun j : Fin d → ℤ ↦ (sobolevWeight L σ j)⁻¹ ^ 2 :=
  (summable_inv_one_add_periodicFreqSq_rpow hL.out hσ).congr fun j ↦
    (inv_sobolevWeight_sq L σ j).symm
private theorem summable_weightedAmp_mul_modeAmp [Fact (0 < L)] {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    (u v : PeriodicBesselSobolev d L σ) (k : Fin d → ℤ) :
    Summable fun j : Fin d → ℤ ↦ weightedAmp u (k - j) * modeAmp v j := by
  have hj_sq : Summable fun j : Fin d → ℤ ↦ weightedAmp u (k - j) ^ 2 * weightedAmp v j ^ 2 :=
    ((summable_prod_of_nonneg (fun _ ↦ by positivity)).1 (summable_weightedAmp_prod u v)).1 k
  refine Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (weightedAmp_nonneg u _) (modeAmp_nonneg v j)) (fun j ↦ ?_)
    ((hj_sq.add (summable_inv_sobolevWeight_sq (L := L) hσ)).div_const 2)
  have hw_ne : sobolevWeight L σ j ≠ 0 := (sobolevWeight_pos L σ j).ne'
  have hfac : weightedAmp u (k - j) * modeAmp v j =
      (weightedAmp u (k - j) * weightedAmp v j) * (sobolevWeight L σ j)⁻¹ := by
    dsimp [weightedAmp]; field_simp [hw_ne]
  rw [hfac]
  nlinarith [sq_nonneg (weightedAmp u (k - j) * weightedAmp v j - (sobolevWeight L σ j)⁻¹)]
private theorem summable_modeAmp_mul_weightedAmp [Fact (0 < L)] {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    (u v : PeriodicBesselSobolev d L σ) (k : Fin d → ℤ) :
    Summable fun j : Fin d → ℤ ↦ modeAmp u (k - j) * weightedAmp v j := by
  have hj_sq : Summable fun j : Fin d → ℤ ↦ weightedAmp u (k - j) ^ 2 * weightedAmp v j ^ 2 :=
    ((summable_prod_of_nonneg (fun _ ↦ by positivity)).1 (summable_weightedAmp_prod u v)).1 k
  have hinv_shift : Summable fun j : Fin d → ℤ ↦ (sobolevWeight L σ (k - j))⁻¹ ^ 2 :=
    ((Equiv.subLeft k).summable_iff (f := fun m ↦ (sobolevWeight L σ m)⁻¹ ^ 2)).2
      (summable_inv_sobolevWeight_sq (L := L) hσ)
  refine Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (modeAmp_nonneg u _) (weightedAmp_nonneg v j)) (fun j ↦ ?_)
    ((hj_sq.add hinv_shift).div_const 2)
  have hw_ne : sobolevWeight L σ (k - j) ≠ 0 := (sobolevWeight_pos L σ (k - j)).ne'
  have hfac : modeAmp u (k - j) * weightedAmp v j =
      (weightedAmp u (k - j) * weightedAmp v j) * (sobolevWeight L σ (k - j))⁻¹ := by
    dsimp [weightedAmp]; field_simp [hw_ne]
  rw [hfac]
  nlinarith [sq_nonneg (weightedAmp u (k - j) * weightedAmp v j - (sobolevWeight L σ (k - j))⁻¹)]
private theorem summable_modeAmp_conv [Fact (0 < L)] {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    (u v : PeriodicBesselSobolev d L σ) (k : Fin d → ℤ) :
    Summable fun j : Fin d → ℤ ↦ modeAmp u (k - j) * modeAmp v j := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hσ0 : 0 ≤ σ := by linarith
  have hsum_rhs : Summable fun j : Fin d → ℤ ↦
      (sobolevWeight L σ k)⁻¹ * (3 : ℝ) ^ σ *
        (weightedAmp u (k - j) * modeAmp v j + modeAmp u (k - j) * weightedAmp v j) :=
    ((summable_weightedAmp_mul_modeAmp hσ u v k).add
      (summable_modeAmp_mul_weightedAmp hσ u v k)).mul_left _
  refine Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (modeAmp_nonneg u _) (modeAmp_nonneg v j)) (fun j ↦ ?_) hsum_rhs
  have hk_pos := sobolevWeight_pos L σ k
  have hp := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (peetre_sobolevWeight_le L hσ0 k j) (modeAmp_nonneg u (k - j)))
    (modeAmp_nonneg v j)
  have hp' : sobolevWeight L σ k * (modeAmp u (k - j) * modeAmp v j) ≤
      (3 : ℝ) ^ σ *
        (weightedAmp u (k - j) * modeAmp v j + modeAmp u (k - j) * weightedAmp v j) := by
    dsimp [weightedAmp] at hp ⊢; nlinarith [modeAmp_nonneg u (k - j), modeAmp_nonneg v j]
  calc modeAmp u (k - j) * modeAmp v j
      = (sobolevWeight L σ k)⁻¹ * (sobolevWeight L σ k * (modeAmp u (k - j) * modeAmp v j)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul]
    _ ≤ (sobolevWeight L σ k)⁻¹ * ((3 : ℝ) ^ σ *
          (weightedAmp u (k - j) * modeAmp v j + modeAmp u (k - j) * weightedAmp v j)) :=
          mul_le_mul_of_nonneg_left hp' (inv_nonneg.2 hk_pos.le)
    _ = _ := by ring
private def complexCoeff {σ : ℝ} (u : PeriodicBesselSobolev d L σ) (k : Fin d → ℤ) : ℂ :=
  (u.cosCoeff k : ℂ) + (u.sinCoeff k : ℂ) * I
private theorem norm_complexCoeff {σ : ℝ} (u : PeriodicBesselSobolev d L σ) (k : Fin d → ℤ) :
    ‖complexCoeff u k‖ = modeAmp u k := by
  rw [complexCoeff, modeAmp, ← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm,
    Complex.normSq_apply]; congr 1; simp [sq]
private theorem complexCoeff_neg {σ : ℝ} (u : PeriodicBesselSobolev d L σ) (k : Fin d → ℤ) :
    complexCoeff u (-k) = star (complexCoeff u k) := by
  apply Complex.ext <;> simp [complexCoeff, u.cosCoeff_neg, u.sinCoeff_neg]
private def cosProd {σ : ℝ} (u v : PeriodicBesselSobolev d L σ) (k : Fin d → ℤ) : ℝ :=
  ∑' j : Fin d → ℤ, (u.cosCoeff (k - j) * v.cosCoeff j - u.sinCoeff (k - j) * v.sinCoeff j)
private def sinProd {σ : ℝ} (u v : PeriodicBesselSobolev d L σ) (k : Fin d → ℤ) : ℝ :=
  ∑' j : Fin d → ℤ, (u.cosCoeff (k - j) * v.sinCoeff j + u.sinCoeff (k - j) * v.cosCoeff j)
private theorem summable_complexCoeff_conv [Fact (0 < L)] {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    (u v : PeriodicBesselSobolev d L σ) (k : Fin d → ℤ) :
    Summable fun j : Fin d → ℤ ↦ complexCoeff u (k - j) * complexCoeff v j :=
  Summable.of_norm_bounded (summable_modeAmp_conv hσ u v k) fun j ↦ by
    rw [norm_mul, norm_complexCoeff, norm_complexCoeff]
private theorem complexCoeff_conv_re_im [Fact (0 < L)] {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    (u v : PeriodicBesselSobolev d L σ) (k : Fin d → ℤ) :
    (∑' j : Fin d → ℤ, complexCoeff u (k - j) * complexCoeff v j).re = cosProd u v k ∧
      (∑' j : Fin d → ℤ, complexCoeff u (k - j) * complexCoeff v j).im = sinProd u v k := by
  have hz := summable_complexCoeff_conv hσ u v k
  refine ⟨?_, ?_⟩
  · rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hz]
    exact tsum_congr fun j ↦ by simp [complexCoeff, sub_eq_add_neg]
  · rw [← Complex.imCLM_apply, Complex.imCLM.map_tsum hz]
    exact tsum_congr fun j ↦ by simp [complexCoeff, add_comm]
private theorem cosProd_sq_add_sinProd_sq_le [Fact (0 < L)] {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    (u v : PeriodicBesselSobolev d L σ) (k : Fin d → ℤ) :
    cosProd u v k ^ 2 + sinProd u v k ^ 2 ≤
      (∑' j : Fin d → ℤ, modeAmp u (k - j) * modeAmp v j) ^ 2 := by
  obtain ⟨hre, him⟩ := complexCoeff_conv_re_im hσ u v k
  have hz_norm : Summable fun j : Fin d → ℤ ↦ ‖complexCoeff u (k - j) * complexCoeff v j‖ :=
    (summable_modeAmp_conv hσ u v k).congr fun j ↦ by
      rw [norm_mul, norm_complexCoeff, norm_complexCoeff]
  have hnorm_le : ‖∑' j : Fin d → ℤ, complexCoeff u (k - j) * complexCoeff v j‖ ≤
      ∑' j : Fin d → ℤ, modeAmp u (k - j) * modeAmp v j :=
    (norm_tsum_le_tsum_norm hz_norm).trans_eq
      (tsum_congr fun j ↦ by rw [norm_mul, norm_complexCoeff, norm_complexCoeff])
  have hsq_eq : cosProd u v k ^ 2 + sinProd u v k ^ 2 =
      ‖∑' j : Fin d → ℤ, complexCoeff u (k - j) * complexCoeff v j‖ ^ 2 := by
    rw [← hre, ← him, Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hsq_eq]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
private theorem cosProd_neg {σ : ℝ} (u v : PeriodicBesselSobolev d L σ) (k : Fin d → ℤ) :
    cosProd u v (-k) = cosProd u v k := by
  rw [cosProd, cosProd, ← (Equiv.neg (Fin d → ℤ)).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  have hsub : -k - (-j) = -(k - j) := by abel
  simp only [Equiv.neg_apply, hsub, u.cosCoeff_neg, v.cosCoeff_neg, u.sinCoeff_neg,
    v.sinCoeff_neg]; ring
private theorem sinProd_neg {σ : ℝ} (u v : PeriodicBesselSobolev d L σ) (k : Fin d → ℤ) :
    sinProd u v (-k) = -sinProd u v k := by
  rw [sinProd, sinProd, ← (Equiv.neg (Fin d → ℤ)).tsum_eq, ← tsum_neg]
  refine tsum_congr fun j ↦ ?_
  have hsub : -k - (-j) = -(k - j) := by abel
  simp only [Equiv.neg_apply, hsub, u.cosCoeff_neg, v.cosCoeff_neg, u.sinCoeff_neg,
    v.sinCoeff_neg]; ring
private theorem weighted_conv_bound_at [Fact (0 < L)] {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    (u v : PeriodicBesselSobolev d L σ) (k : Fin d → ℤ) :
    (1 + periodicFreqSq L k) ^ σ * (cosProd u v k ^ 2 + sinProd u v k ^ 2) ≤
      (2 * (3 : ℝ) ^ σ) ^ 2 * (∑' j : Fin d → ℤ, (1 + periodicFreqSq L j) ^ (-σ)) *
        (∑' j : Fin d → ℤ, weightedAmp u (k - j) ^ 2 * weightedAmp v j ^ 2) := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hσ0 : 0 ≤ σ := by linarith
  let Sσ : ℝ := ∑' j : Fin d → ℤ, (1 + periodicFreqSq L j) ^ (-σ)
  have hj_sq : Summable fun j : Fin d → ℤ ↦ weightedAmp u (k - j) ^ 2 * weightedAmp v j ^ 2 :=
    ((summable_prod_of_nonneg (fun _ ↦ by positivity)).1 (summable_weightedAmp_prod u v)).1 k
  have hinv_sum := summable_inv_sobolevWeight_sq (L := L) hσ
  have hinv_shift : Summable fun j : Fin d → ℤ ↦ (sobolevWeight L σ (k - j))⁻¹ ^ 2 :=
    ((Equiv.subLeft k).summable_iff (f := fun m ↦ (sobolevWeight L σ m)⁻¹ ^ 2)).2 hinv_sum
  have htsum_inv : ∑' j : Fin d → ℤ, (sobolevWeight L σ j)⁻¹ ^ 2 = Sσ :=
    tsum_congr fun j ↦ inv_sobolevWeight_sq L σ j
  have htsum_inv_shift : ∑' j : Fin d → ℤ, (sobolevWeight L σ (k - j))⁻¹ ^ 2 = Sσ :=
    ((Equiv.subLeft k).tsum_eq fun m ↦ (sobolevWeight L σ m)⁻¹ ^ 2).trans htsum_inv
  have hcs₁ : (∑' j : Fin d → ℤ, weightedAmp u (k - j) * modeAmp v j) ^ 2 ≤
      (∑' j : Fin d → ℤ, weightedAmp u (k - j) ^ 2 * weightedAmp v j ^ 2) * Sσ := by
    have hfac : (fun j : Fin d → ℤ ↦ weightedAmp u (k - j) * modeAmp v j) =
        fun j ↦ (weightedAmp u (k - j) * weightedAmp v j) * (sobolevWeight L σ j)⁻¹ :=
      funext fun j ↦ by
        have hw_ne := (sobolevWeight_pos L σ j).ne'; dsimp [weightedAmp]; field_simp [hw_ne]
    rw [hfac]
    refine (cauchy_schwarz_tsum_sq _ _ (hj_sq.congr fun j ↦ by ring) hinv_sum
      ((summable_weightedAmp_mul_modeAmp hσ u v k).congr fun j ↦ congrFun hfac j)
      (fun j ↦ mul_nonneg (weightedAmp_nonneg u _) (weightedAmp_nonneg v j))
      (fun j ↦ inv_nonneg.2 (sobolevWeight_pos L σ j).le)).trans_eq ?_
    rw [htsum_inv]; congr 1; exact tsum_congr fun j ↦ mul_pow _ _ 2
  have hcs₂ : (∑' j : Fin d → ℤ, modeAmp u (k - j) * weightedAmp v j) ^ 2 ≤
      (∑' j : Fin d → ℤ, weightedAmp u (k - j) ^ 2 * weightedAmp v j ^ 2) * Sσ := by
    have hfac : (fun j : Fin d → ℤ ↦ modeAmp u (k - j) * weightedAmp v j) =
        fun j ↦ (weightedAmp u (k - j) * weightedAmp v j) * (sobolevWeight L σ (k - j))⁻¹ :=
      funext fun j ↦ by
        have hw_ne := (sobolevWeight_pos L σ (k - j)).ne'; dsimp [weightedAmp]; field_simp [hw_ne]
    rw [hfac]
    refine (cauchy_schwarz_tsum_sq _ _ (hj_sq.congr fun j ↦ by ring) hinv_shift
      ((summable_modeAmp_mul_weightedAmp hσ u v k).congr fun j ↦ congrFun hfac j)
      (fun j ↦ mul_nonneg (weightedAmp_nonneg u _) (weightedAmp_nonneg v j))
      (fun j ↦ inv_nonneg.2 (sobolevWeight_pos L σ (k - j)).le)).trans_eq ?_
    rw [htsum_inv_shift]; congr 1; exact tsum_congr fun j ↦ mul_pow _ _ 2
  have hpeetre_sum : sobolevWeight L σ k *
      (∑' j : Fin d → ℤ, modeAmp u (k - j) * modeAmp v j) ≤
      (3 : ℝ) ^ σ * ((∑' j : Fin d → ℤ, weightedAmp u (k - j) * modeAmp v j) +
        (∑' j : Fin d → ℤ, modeAmp u (k - j) * weightedAmp v j)) := by
    rw [← tsum_mul_left, ← (summable_weightedAmp_mul_modeAmp hσ u v k).tsum_add
      (summable_modeAmp_mul_weightedAmp hσ u v k), ← tsum_mul_left]
    refine ((summable_modeAmp_conv hσ u v k).mul_left _).tsum_le_tsum (fun j ↦ ?_)
      (((summable_weightedAmp_mul_modeAmp hσ u v k).add
        (summable_modeAmp_mul_weightedAmp hσ u v k)).mul_left _)
    have hp := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (peetre_sobolevWeight_le L hσ0 k j) (modeAmp_nonneg u (k - j)))
      (modeAmp_nonneg v j)
    dsimp [weightedAmp] at hp ⊢
    nlinarith [sobolevWeight_pos L σ (k - j), sobolevWeight_pos L σ j,
      modeAmp_nonneg u (k - j), modeAmp_nonneg v j]
  have hsq_bound : (1 + periodicFreqSq L k) ^ σ *
      (∑' j : Fin d → ℤ, modeAmp u (k - j) * modeAmp v j) ^ 2 ≤
      (2 * (3 : ℝ) ^ σ) ^ 2 * Sσ *
        (∑' j : Fin d → ℤ, weightedAmp u (k - j) ^ 2 * weightedAmp v j ^ 2) := by
    rw [← sobolevWeight_sq, ← mul_pow]
    have hnonneg_sum : 0 ≤ ∑' j : Fin d → ℤ, modeAmp u (k - j) * modeAmp v j :=
      tsum_nonneg fun j ↦ mul_nonneg (modeAmp_nonneg u (k - j)) (modeAmp_nonneg v j)
    refine (pow_le_pow_left₀ (mul_nonneg (sobolevWeight_pos L σ k).le hnonneg_sum)
      hpeetre_sum 2).trans ?_
    rw [mul_pow]
    set A := ∑' j : Fin d → ℤ, weightedAmp u (k - j) * modeAmp v j
    set B := ∑' j : Fin d → ℤ, modeAmp u (k - j) * weightedAmp v j
    set W := ∑' j : Fin d → ℤ, weightedAmp u (k - j) ^ 2 * weightedAmp v j ^ 2
    have h2 : (A + B) ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) := by nlinarith [sq_nonneg (A - B)]
    calc ((3 : ℝ) ^ σ) ^ 2 * (A + B) ^ 2
        ≤ ((3 : ℝ) ^ σ) ^ 2 * (2 * (A ^ 2 + B ^ 2)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ ≤ ((3 : ℝ) ^ σ) ^ 2 * (2 * (W * Sσ + W * Sσ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (add_le_add hcs₁ hcs₂) (by norm_num)) (sq_nonneg _)
      _ = (2 * (3 : ℝ) ^ σ) ^ 2 * Sσ * W := by ring
  exact (mul_le_mul_of_nonneg_left (cosProd_sq_add_sinProd_sq_le hσ u v k)
    (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one
      (one_le_one_add_periodicFreqSq L k)) σ).le).trans hsq_bound
private theorem memPeriodicBesselSobolev_mul [Fact (0 < L)] {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    (u v : PeriodicBesselSobolev d L σ) :
    MemPeriodicBesselSobolev L σ (cosProd u v) (sinProd u v) := by
  rw [memPeriodicBesselSobolev_iff]
  refine ⟨cosProd_neg u v, sinProd_neg u v, ?_⟩
  have hprod_k : Summable fun k : Fin d → ℤ ↦
      ∑' j : Fin d → ℤ, weightedAmp u (k - j) ^ 2 * weightedAmp v j ^ 2 :=
    ((summable_prod_of_nonneg (fun _ ↦ by positivity)).1 (summable_weightedAmp_prod u v)).2
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg
      (Real.rpow_nonneg (zero_le_one.trans (one_le_one_add_periodicFreqSq L k)) σ)
      (by positivity))
    (weighted_conv_bound_at hσ u v) (hprod_k.mul_left _)
private def mulRaw [Fact (0 < L)] {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    (u v : PeriodicBesselSobolev d L σ) : PeriodicBesselSobolev d L σ where
  cosCoeff := cosProd u v
  sinCoeff := sinProd u v
  mem := memPeriodicBesselSobolev_mul hσ u v
private theorem norm_mulRaw_le [hL : Fact (0 < L)] {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    (u v : PeriodicBesselSobolev d L σ) :
    ‖mulRaw hσ u v‖ ≤
      2 * (3 : ℝ) ^ σ * (Real.sqrt (L ^ d))⁻¹ *
        Real.sqrt (∑' j : Fin d → ℤ, (1 + periodicFreqSq L j) ^ (-σ)) * ‖u‖ * ‖v‖ := by
  let Sσ : ℝ := ∑' j : Fin d → ℤ, (1 + periodicFreqSq L j) ^ (-σ)
  have hSσ_nonneg : 0 ≤ Sσ := tsum_nonneg fun j ↦ (rpow_neg_pos L σ j).le
  have hLd_pos : 0 < L ^ d := pow_pos hL.out d
  have hprod_k : Summable fun k : Fin d → ℤ ↦
      ∑' j : Fin d → ℤ, weightedAmp u (k - j) ^ 2 * weightedAmp v j ^ 2 :=
    ((summable_prod_of_nonneg (fun _ ↦ by positivity)).1 (summable_weightedAmp_prod u v)).2
  have hmem_sum := (memPeriodicBesselSobolev_iff L σ (cosProd u v) (sinProd u v)).1
    (memPeriodicBesselSobolev_mul hσ u v)
  have hsum_bound : ∑' k : Fin d → ℤ,
      (1 + periodicFreqSq L k) ^ σ * (cosProd u v k ^ 2 + sinProd u v k ^ 2) ≤
      (2 * (3 : ℝ) ^ σ) ^ 2 * Sσ *
        ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
          weightedAmp u (p.1 - p.2) ^ 2 * weightedAmp v p.2 ^ 2 := by
    rw [(summable_weightedAmp_prod u v).tsum_prod, ← tsum_mul_left]
    exact hmem_sum.2.2.tsum_le_tsum (weighted_conv_bound_at hσ u v) (hprod_k.mul_left _)
  have hnorm_sq : ‖mulRaw hσ u v‖ ^ 2 ≤
      (2 * (3 : ℝ) ^ σ * (Real.sqrt (L ^ d))⁻¹ * Real.sqrt Sσ * ‖u‖ * ‖v‖) ^ 2 := by
    rw [norm_sq_eq_tsum (mulRaw hσ u v)]
    calc L ^ d * ∑' k : Fin d → ℤ,
          (1 + periodicFreqSq L k) ^ σ * (cosProd u v k ^ 2 + sinProd u v k ^ 2)
        ≤ L ^ d * ((2 * (3 : ℝ) ^ σ) ^ 2 * Sσ *
            ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
              weightedAmp u (p.1 - p.2) ^ 2 * weightedAmp v p.2 ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_bound hLd_pos.le
      _ = (L ^ d)⁻¹ * (2 * (3 : ℝ) ^ σ) ^ 2 * Sσ * (‖u‖ ^ 2 * ‖v‖ ^ 2) := by
          rw [← tsum_weightedAmp_prod u v]; field_simp [hLd_pos.ne']
      _ = (2 * (3 : ℝ) ^ σ * (Real.sqrt (L ^ d))⁻¹ * Real.sqrt Sσ * ‖u‖ * ‖v‖) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, inv_pow,
            Real.sq_sqrt hLd_pos.le, Real.sq_sqrt hSσ_nonneg]; ring
  exact (abs_le_of_sq_le_sq' hnorm_sq (by positivity)).2
private theorem summable_cosProd_term [Fact (0 < L)] {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    (u v : PeriodicBesselSobolev d L σ) (k : Fin d → ℤ) :
    Summable fun j : Fin d → ℤ ↦
      u.cosCoeff (k - j) * v.cosCoeff j - u.sinCoeff (k - j) * v.sinCoeff j :=
  (Complex.reCLM.summable (summable_complexCoeff_conv hσ u v k)).congr fun j ↦ by
    simp [complexCoeff, sub_eq_add_neg]
private theorem summable_sinProd_term [Fact (0 < L)] {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    (u v : PeriodicBesselSobolev d L σ) (k : Fin d → ℤ) :
    Summable fun j : Fin d → ℤ ↦
      u.cosCoeff (k - j) * v.sinCoeff j + u.sinCoeff (k - j) * v.cosCoeff j :=
  (Complex.imCLM.summable (summable_complexCoeff_conv hσ u v k)).congr fun j ↦ by
    simp [complexCoeff, add_comm]

/-- **Sobolev algebra multiplication** on $H^\sigma_{\mathrm{per}}([0, L]^d)$ for
$\sigma > d / 2$, defined via discrete cosine/sine Fourier convolution. -/
def mul [Fact (0 < L)] {σ : ℝ} (hσ : (d : ℝ) / 2 < σ) :
    PeriodicBesselSobolev d L σ →L[ℝ] PeriodicBesselSobolev d L σ →L[ℝ]
      PeriodicBesselSobolev d L σ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ mulRaw hσ u v
          map_add' := fun v₁ v₂ ↦ by
            ext k
            · change cosProd u (v₁ + v₂) k = cosProd u v₁ k + cosProd u v₂ k
              rw [cosProd, cosProd, cosProd,
                ← (summable_cosProd_term hσ u v₁ k).tsum_add (summable_cosProd_term hσ u v₂ k)]
              exact tsum_congr fun j ↦ by simp only [add_cosCoeff, add_sinCoeff]; ring
            · change sinProd u (v₁ + v₂) k = sinProd u v₁ k + sinProd u v₂ k
              rw [sinProd, sinProd, sinProd,
                ← (summable_sinProd_term hσ u v₁ k).tsum_add (summable_sinProd_term hσ u v₂ k)]
              exact tsum_congr fun j ↦ by simp only [add_cosCoeff, add_sinCoeff]; ring
          map_smul' := fun c v ↦ by
            ext k
            · change cosProd u (c • v) k = c * cosProd u v k
              rw [cosProd, cosProd, ← tsum_mul_left]
              exact tsum_congr fun j ↦ by simp only [smul_cosCoeff, smul_sinCoeff]; ring
            · change sinProd u (c • v) k = c * sinProd u v k
              rw [sinProd, sinProd, ← tsum_mul_left]
              exact tsum_congr fun j ↦ by simp only [smul_cosCoeff, smul_sinCoeff]; ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v k
        · change cosProd (u₁ + u₂) v k = cosProd u₁ v k + cosProd u₂ v k
          rw [cosProd, cosProd, cosProd,
            ← (summable_cosProd_term hσ u₁ v k).tsum_add (summable_cosProd_term hσ u₂ v k)]
          exact tsum_congr fun j ↦ by simp only [add_cosCoeff, add_sinCoeff]; ring
        · change sinProd (u₁ + u₂) v k = sinProd u₁ v k + sinProd u₂ v k
          rw [sinProd, sinProd, sinProd,
            ← (summable_sinProd_term hσ u₁ v k).tsum_add (summable_sinProd_term hσ u₂ v k)]
          exact tsum_congr fun j ↦ by simp only [add_cosCoeff, add_sinCoeff]; ring
      map_smul' := fun c u ↦ by
        ext v k
        · change cosProd (c • u) v k = c * cosProd u v k
          rw [cosProd, cosProd, ← tsum_mul_left]
          exact tsum_congr fun j ↦ by simp only [smul_cosCoeff, smul_sinCoeff]; ring
        · change sinProd (c • u) v k = c * sinProd u v k
          rw [sinProd, sinProd, ← tsum_mul_left]
          exact tsum_congr fun j ↦ by simp only [smul_cosCoeff, smul_sinCoeff]; ring }
    (2 * (3 : ℝ) ^ σ * (Real.sqrt (L ^ d))⁻¹ *
      Real.sqrt (∑' j : Fin d → ℤ, (1 + periodicFreqSq L j) ^ (-σ)))
    (fun u v ↦ norm_mulRaw_le hσ u v)
/-- Cosine Fourier coefficients of `PeriodicBesselSobolev.mul hσ u v`. -/
@[simp] theorem mul_cosCoeff [Fact (0 < L)] {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    (u v : PeriodicBesselSobolev d L σ) (k : Fin d → ℤ) :
    (mul hσ u v).cosCoeff k =
      ∑' j : Fin d → ℤ,
        (u.cosCoeff (k - j) * v.cosCoeff j - u.sinCoeff (k - j) * v.sinCoeff j) := by rfl
/-- Sine Fourier coefficients of `PeriodicBesselSobolev.mul hσ u v`. -/
@[simp] theorem mul_sinCoeff [Fact (0 < L)] {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    (u v : PeriodicBesselSobolev d L σ) (k : Fin d → ℤ) :
    (mul hσ u v).sinCoeff k =
      ∑' j : Fin d → ℤ,
        (u.cosCoeff (k - j) * v.sinCoeff j + u.sinCoeff (k - j) * v.cosCoeff j) := by rfl
/-- Commutativity of `PeriodicBesselSobolev.mul`. -/
theorem mul_comm [Fact (0 < L)] {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    (u v : PeriodicBesselSobolev d L σ) : mul hσ u v = mul hσ v u := by
  ext k
  · simp only [mul_cosCoeff]; rw [← (Equiv.subLeft k).tsum_eq]
    exact tsum_congr fun j ↦ by simp only [Equiv.subLeft_apply, sub_sub_cancel]; ring
  · simp only [mul_sinCoeff]; rw [← (Equiv.subLeft k).tsum_eq]
    exact tsum_congr fun j ↦ by simp only [Equiv.subLeft_apply, sub_sub_cancel]; ring
/-- **Banach-algebra norm bound** on $H^\sigma_{\mathrm{per}}([0, L]^d)$ for $\sigma > d / 2$:
there exists $C > 0$ such that `‖mul hσ u v‖ ≤ C * ‖u‖ * ‖v‖`. -/
theorem exists_norm_mul_le [hL : Fact (0 < L)] {σ : ℝ} (hσ : (d : ℝ) / 2 < σ) :
    ∃ C > 0, ∀ u v : PeriodicBesselSobolev d L σ, ‖mul hσ u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  let Sσ : ℝ := ∑' j : Fin d → ℤ, (1 + periodicFreqSq L j) ^ (-σ)
  have hSσ_pos : 0 < Sσ :=
    (summable_inv_one_add_periodicFreqSq_rpow hL.out hσ).tsum_pos
      (fun j ↦ (rpow_neg_pos L σ j).le) 0 (rpow_neg_pos L σ 0)
  have hC_pos : 0 < 2 * (3 : ℝ) ^ σ * (Real.sqrt (L ^ d))⁻¹ * Real.sqrt Sσ :=
    mul_pos (mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos (by norm_num) σ))
      (inv_pos.2 (Real.sqrt_pos.2 (pow_pos hL.out d)))) (Real.sqrt_pos.2 hSσ_pos)
  exact ⟨2 * (3 : ℝ) ^ σ * (Real.sqrt (L ^ d))⁻¹ * Real.sqrt Sσ,
    hC_pos, fun u v ↦ norm_mulRaw_le hσ u v⟩

private theorem mFourier_add_mode (n m : Fin d → ℤ) (z : UnitAddTorus (Fin d)) :
    mFourier (n + m) z = mFourier n z * mFourier m z := by
  have hz : ∃ x : Fin d → ℝ, z = fun i ↦ (x i : UnitAddCircle) :=
    ⟨fun i ↦ Classical.choose (QuotientAddGroup.mk_surjective (z i)),
     funext fun i ↦ (Classical.choose_spec (QuotientAddGroup.mk_surjective (z i))).symm⟩
  rcases hz with ⟨x, rfl⟩
  rw [TauCeti.UnitAddTorus.mFourier_coe_apply, TauCeti.UnitAddTorus.mFourier_coe_apply,
    TauCeti.UnitAddTorus.mFourier_coe_apply, ← Complex.exp_add]
  congr 1; simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, mul_add]
private def complexMode {σ : ℝ} (u : PeriodicBesselSobolev d L σ)
    (x : UnitAddTorus (Fin d)) (k : Fin d → ℤ) : ℂ := complexCoeff u k * mFourier k x
private theorem norm_complexMode {σ : ℝ} (u : PeriodicBesselSobolev d L σ)
    (x : UnitAddTorus (Fin d)) (k : Fin d → ℤ) : ‖complexMode u x k‖ = modeAmp u k := by
  rw [complexMode, norm_mul, norm_complexCoeff, UnitAddTorus.norm_mFourier_apply, mul_one]
private theorem summable_norm_complexMode [Fact (0 < L)] {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    (u : PeriodicBesselSobolev d L σ) (x : UnitAddTorus (Fin d)) :
    Summable fun k : Fin d → ℤ ↦ ‖complexMode u x k‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (((summable_weightedAmp_sq u).add (summable_inv_sobolevWeight_sq (L := L) hσ)).div_const 2)
  rw [norm_complexMode]
  have hw_ne : sobolevWeight L σ k ≠ 0 := (sobolevWeight_pos L σ k).ne'
  have hfac : modeAmp u k = weightedAmp u k * (sobolevWeight L σ k)⁻¹ := by
    dsimp [weightedAmp]; field_simp [hw_ne]
  rw [hfac]; nlinarith [sq_nonneg (weightedAmp u k - (sobolevWeight L σ k)⁻¹)]
private theorem tsum_complexMode_eq_ofReal [Fact (0 < L)] {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    (u : PeriodicBesselSobolev d L σ) (x : UnitAddTorus (Fin d)) :
    ∑' k : Fin d → ℤ, complexMode u x k = ((toContinuousMap hσ u x : ℝ) : ℂ) := by
  have hsum := Summable.of_norm (summable_norm_complexMode hσ u x)
  apply Complex.ext
  · rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsum, Complex.ofReal_re,
      toContinuousMap_apply]
    exact tsum_congr fun k ↦ by simp [complexMode, complexCoeff, sub_eq_add_neg]
  · rw [← Complex.imCLM_apply, Complex.imCLM.map_tsum hsum, Complex.ofReal_im]
    simp_rw [Complex.imCLM_apply]
    have hneg : ∑' k : Fin d → ℤ, (complexMode u x k).im =
        -∑' k : Fin d → ℤ, (complexMode u x k).im := by
      conv_lhs => rw [← (Equiv.neg (Fin d → ℤ)).tsum_eq]
      rw [← tsum_neg]
      refine tsum_congr fun k ↦ ?_
      simp only [Equiv.neg_apply]
      calc (complexMode u x (-k)).im
          = (star (complexCoeff u k * mFourier k x)).im := by
              congr 1
              simp only [complexMode, complexCoeff_neg, UnitAddTorus.mFourier_neg, star_mul,
                RCLike.star_def]; ring
        _ = -(complexMode u x k).im := Complex.conj_im _
    linarith

/-- Pointwise compatibility of `PeriodicBesselSobolev.mul` with `toContinuousMap` for
$\sigma > d / 2$:
`toContinuousMap hσ (mul hσ u v) x = toContinuousMap hσ u x * toContinuousMap hσ v x`. -/
theorem toContinuousMap_mul [Fact (0 < L)] {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    (u v : PeriodicBesselSobolev d L σ) (x : UnitAddTorus (Fin d)) :
    toContinuousMap hσ (mul hσ u v) x = toContinuousMap hσ u x * toContinuousMap hσ v x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← tsum_complexMode_eq_ofReal hσ (mul hσ u v) x,
    ← tsum_complexMode_eq_ofReal hσ u x, ← tsum_complexMode_eq_ofReal hσ v x,
    tsum_complex_cauchy_prod (summable_norm_complexMode hσ u x)
      (summable_norm_complexMode hσ v x)]
  refine tsum_congr fun k ↦ ?_
  have hmode_mul : ∀ j : Fin d → ℤ,
      complexMode u x (k - j) * complexMode v x j =
        (complexCoeff u (k - j) * complexCoeff v j) * mFourier k x := fun j ↦ by
    dsimp [complexMode]
    have hmf : mFourier (k - j) x * mFourier j x = mFourier k x := by
      rw [← mFourier_add_mode, sub_add_cancel]
    calc (complexCoeff u (k - j) * mFourier (k - j) x) * (complexCoeff v j * mFourier j x)
        = (complexCoeff u (k - j) * complexCoeff v j) * (mFourier (k - j) x * mFourier j x) := by
          ring
      _ = _ := by rw [hmf]
  simp_rw [hmode_mul, tsum_mul_right]
  obtain ⟨hre, him⟩ := complexCoeff_conv_re_im hσ u v k
  have hZ : (∑' j : Fin d → ℤ, complexCoeff u (k - j) * complexCoeff v j) =
      complexCoeff (mul hσ u v) k := by
    apply Complex.ext
    · simp only [complexCoeff, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, mul_cosCoeff]; exact hre
    · simp only [complexCoeff, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
        mul_one, add_zero, zero_add, mul_sinCoeff]; exact him
  rw [hZ]; rfl

end SobolevAlgebra

/-! ### 2. Spectral Partial Derivatives and Divergence-Free Vector Fields -/

section PartialDerivAndDivFree

variable {d : ℕ} {L : ℝ}

private theorem partialDeriv_weight_le (L s : ℝ) (i : Fin d)
    (u : PeriodicBesselSobolev d L s) (k : Fin d → ℤ) :
    (1 + periodicFreqSq L k) ^ (s - 1) *
        (((2 * Real.pi * (k i : ℝ) / L) * u.sinCoeff k) ^ 2 +
          (-(2 * Real.pi * (k i : ℝ) / L) * u.cosCoeff k) ^ 2) ≤
      (1 + periodicFreqSq L k) ^ s * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := by
  have hw_pos : 0 < 1 + periodicFreqSq L k :=
    lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
  have hcoord_le : (2 * Real.pi * (k i : ℝ) / L) ^ 2 ≤ 1 + periodicFreqSq L k := by
    have hsum_le : (2 * Real.pi * (k i : ℝ) / L) ^ 2 ≤ periodicFreqSq L k := by
      rw [periodicFreqSq_def]
      exact Finset.single_le_sum (f := fun j : Fin d ↦ (2 * Real.pi * (k j : ℝ) / L) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    linarith
  have hsq_eq : ((2 * Real.pi * (k i : ℝ) / L) * u.sinCoeff k) ^ 2 +
      (-(2 * Real.pi * (k i : ℝ) / L) * u.cosCoeff k) ^ 2 =
      (2 * Real.pi * (k i : ℝ) / L) ^ 2 * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := by ring
  rw [hsq_eq]
  calc (1 + periodicFreqSq L k) ^ (s - 1) *
        ((2 * Real.pi * (k i : ℝ) / L) ^ 2 * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2))
      ≤ (1 + periodicFreqSq L k) ^ (s - 1) *
          ((1 + periodicFreqSq L k) * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcoord_le (by positivity))
          (Real.rpow_nonneg hw_pos.le (s - 1))
    _ = ((1 + periodicFreqSq L k) ^ (s - 1) * (1 + periodicFreqSq L k) ^ (1 : ℝ)) *
          (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := by rw [Real.rpow_one]; ring
    _ = (1 + periodicFreqSq L k) ^ s * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := by
        rw [← Real.rpow_add hw_pos]; congr 2; ring
private def partialDerivRaw (i : Fin d) (s : ℝ) (u : PeriodicBesselSobolev d L s) :
    PeriodicBesselSobolev d L (s - 1) where
  cosCoeff k := (2 * Real.pi * (k i : ℝ) / L) * u.sinCoeff k
  sinCoeff k := -(2 * Real.pi * (k i : ℝ) / L) * u.cosCoeff k
  mem := by
    rw [memPeriodicBesselSobolev_iff]
    exact ⟨fun k ↦ by simp only [Pi.neg_apply, Int.cast_neg, u.sinCoeff_neg]; ring,
      fun k ↦ by simp only [Pi.neg_apply, Int.cast_neg, u.cosCoeff_neg]; ring,
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg
          (Real.rpow_nonneg (zero_le_one.trans (one_le_one_add_periodicFreqSq L k)) (s - 1))
          (by positivity))
        (partialDeriv_weight_le L s i u) u.summable_weighted_sq⟩
private theorem norm_partialDerivRaw_le [hL : Fact (0 < L)] (i : Fin d) (s : ℝ)
    (u : PeriodicBesselSobolev d L s) : ‖partialDerivRaw i s u‖ ≤ ‖u‖ := by
  have hsq : ‖partialDerivRaw i s u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq_tsum (partialDerivRaw i s u), norm_sq_eq_tsum u]
    exact mul_le_mul_of_nonneg_left
      ((partialDerivRaw i s u).summable_weighted_sq.tsum_le_tsum
        (partialDeriv_weight_le L s i u) u.summable_weighted_sq) (pow_nonneg hL.out.le d)
  nlinarith [norm_nonneg (partialDerivRaw i s u), norm_nonneg u]

/-- **Spectral partial derivative** $\partial_i : H^s_{\mathrm{per}}([0, L]^d) \to
H^{s-1}_{\mathrm{per}}([0, L]^d)$ sending $(c_k, s_k)$ to
$((2\pi k_i / L) s_k, -(2\pi k_i / L) c_k)$. -/
def partialDeriv [Fact (0 < L)] (i : Fin d) (s : ℝ) :
    PeriodicBesselSobolev d L s →L[ℝ] PeriodicBesselSobolev d L (s - 1) :=
  LinearMap.mkContinuous
    { toFun := partialDerivRaw i s
      map_add' := fun u v ↦ by
        ext k <;> simp only [partialDerivRaw, add_cosCoeff, add_sinCoeff] <;> ring
      map_smul' := fun c u ↦ by
        ext k <;> simp only [partialDerivRaw, RingHom.id_apply, smul_cosCoeff, smul_sinCoeff] <;>
          ring }
    1 (fun u ↦ by rw [one_mul]; exact norm_partialDerivRaw_le i s u)

/-- Cosine Fourier coefficients of `partialDeriv i s u`. -/
@[simp] theorem partialDeriv_cosCoeff [Fact (0 < L)] (i : Fin d) (s : ℝ)
    (u : PeriodicBesselSobolev d L s) (k : Fin d → ℤ) :
    (partialDeriv i s u).cosCoeff k = (2 * Real.pi * (k i : ℝ) / L) * u.sinCoeff k := by rfl
/-- Sine Fourier coefficients of `partialDeriv i s u`. -/
@[simp] theorem partialDeriv_sinCoeff [Fact (0 < L)] (i : Fin d) (s : ℝ)
    (u : PeriodicBesselSobolev d L s) (k : Fin d → ℤ) :
    (partialDeriv i s u).sinCoeff k = -(2 * Real.pi * (k i : ℝ) / L) * u.cosCoeff k := by rfl
/-- `partialDeriv i s` is contractive from $H^s$ to $H^{s-1}$: `‖partialDeriv i s u‖ ≤ ‖u‖`. -/
theorem norm_partialDeriv_le [Fact (0 < L)] (i : Fin d) (s : ℝ)
    (u : PeriodicBesselSobolev d L s) : ‖partialDeriv i s u‖ ≤ ‖u‖ :=
  norm_partialDerivRaw_le i s u
/-- `partialDeriv i s` commutes with Euclidean spectral ball truncation `ballTrunc K`. -/
theorem partialDeriv_comm_ballTrunc [Fact (0 < L)] (i : Fin d) (s K : ℝ)
    (u : PeriodicBesselSobolev d L s) :
    partialDeriv i s (ballTrunc K u) = ballTrunc K (partialDeriv i s u) := by
  ext k <;> simp only [partialDeriv_cosCoeff, partialDeriv_sinCoeff, ballTrunc_cosCoeff,
    ballTrunc_sinCoeff] <;> split_ifs <;> ring
/-- `partialDeriv i s` commutes with the Bessel potential operator `besselOp r`. -/
theorem partialDeriv_comm_besselOp [Fact (0 < L)] (i : Fin d) (r s : ℝ)
    (u : PeriodicBesselSobolev d L s) :
    partialDeriv i (s - r) (besselOp r s u) =
      toLower (by linarith : s - r - 1 ≤ s - 1 - r)
        (besselOp r (s - 1) (partialDeriv i s u)) := by
  ext k <;> simp only [partialDeriv_cosCoeff, partialDeriv_sinCoeff, besselOp_cosCoeff,
    besselOp_sinCoeff, toLower_cosCoeff, toLower_sinCoeff] <;> ring
/-- Mixed spectral partial derivatives commute:
$\partial_i \partial_j u = \partial_j \partial_i u$. -/
theorem partialDeriv_comm [Fact (0 < L)] (i j : Fin d) (s : ℝ)
    (u : PeriodicBesselSobolev d L s) :
    partialDeriv i (s - 1) (partialDeriv j s u) =
      partialDeriv j (s - 1) (partialDeriv i s u) := by
  ext k <;> simp only [partialDeriv_cosCoeff, partialDeriv_sinCoeff] <;> ring
/-- $L^2$ integration-by-parts antisymmetry of `partialDeriv i`:
$\langle \partial_i u, v \rangle_{H^0} + \langle u, \partial_i v \rangle_{H^0} = 0$. -/
theorem inner_partialDeriv_add_eq_zero [Fact (0 < L)] (i : Fin d) {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁ - 1) (hs₂ : 0 ≤ s₂ - 1)
    (u : PeriodicBesselSobolev d L s₁) (v : PeriodicBesselSobolev d L s₂) :
    ⟪toLower hs₁ (partialDeriv i s₁ u), toLower (by linarith : (0 : ℝ) ≤ s₂) v⟫_ℝ +
      ⟪toLower (by linarith : (0 : ℝ) ≤ s₁) u, toLower hs₂ (partialDeriv i s₂ v)⟫_ℝ = 0 := by
  have h1 := hasSum_inner (toLower hs₁ (partialDeriv i s₁ u))
    (toLower (by linarith : (0 : ℝ) ≤ s₂) v)
  have h2 := hasSum_inner (toLower (by linarith : (0 : ℝ) ≤ s₁) u)
    (toLower hs₂ (partialDeriv i s₂ v))
  rw [← h1.tsum_eq, ← h2.tsum_eq, ← h1.summable.tsum_add h2.summable]
  convert tsum_zero with k
  simp only [toLower_cosCoeff, toLower_sinCoeff, partialDeriv_cosCoeff, partialDeriv_sinCoeff]
  ring

end PartialDerivAndDivFree

end PeriodicBesselSobolev

open PeriodicBesselSobolev

section SpectralDivFree

variable {L : ℝ}

/-- Spectral divergence-free predicate for 3D periodic vector fields
$u \in H^s_{\mathrm{per}}([0, L]^3)^3$: at every wavevector $k \in \mathbb{Z}^3$,
$\sum_{i=0}^2 k_i c_{u_i}(k) = 0$ and $\sum_{i=0}^2 k_i s_{u_i}(k) = 0$. -/
def isSpectralDivFree {s : ℝ} (u : Fin 3 → PeriodicBesselSobolev 3 L s) : Prop :=
  ∀ k : Fin 3 → ℤ,
    (∑ i : Fin 3, (k i : ℝ) * (u i).cosCoeff k = 0) ∧
      (∑ i : Fin 3, (k i : ℝ) * (u i).sinCoeff k = 0)
/-- Definitional unfolding of `isSpectralDivFree`. -/
theorem isSpectralDivFree_def {s : ℝ} (u : Fin 3 → PeriodicBesselSobolev 3 L s) :
    isSpectralDivFree u ↔
      ∀ k : Fin 3 → ℤ,
        (∑ i : Fin 3, (k i : ℝ) * (u i).cosCoeff k = 0) ∧
          (∑ i : Fin 3, (k i : ℝ) * (u i).sinCoeff k = 0) := by rfl
/-- Characterization of `isSpectralDivFree`. -/
@[simp] theorem isSpectralDivFree_iff {s : ℝ} (u : Fin 3 → PeriodicBesselSobolev 3 L s) :
    isSpectralDivFree u ↔
      ∀ k : Fin 3 → ℤ,
        (∑ i : Fin 3, (k i : ℝ) * (u i).cosCoeff k = 0) ∧
          (∑ i : Fin 3, (k i : ℝ) * (u i).sinCoeff k = 0) := by rfl
/-- The zero 3D vector field is spectrally divergence-free. -/
theorem isSpectralDivFree_zero (L s : ℝ) :
    isSpectralDivFree (0 : Fin 3 → PeriodicBesselSobolev 3 L s) := fun _ ↦ by simp
/-- `isSpectralDivFree` is closed under addition. -/
theorem isSpectralDivFree.add {s : ℝ} {u v : Fin 3 → PeriodicBesselSobolev 3 L s}
    (hu : isSpectralDivFree u) (hv : isSpectralDivFree v) :
    isSpectralDivFree (u + v) := fun k ↦ by
  rcases hu k with ⟨huc, hus⟩; rcases hv k with ⟨hvc, hvs⟩
  refine ⟨?_, ?_⟩
  · simp only [Pi.add_apply, add_cosCoeff, mul_add, Finset.sum_add_distrib, huc, hvc, add_zero]
  · simp only [Pi.add_apply, add_sinCoeff, mul_add, Finset.sum_add_distrib, hus, hvs, add_zero]
/-- `isSpectralDivFree` is closed under real scalar multiplication. -/
theorem isSpectralDivFree.smul {s : ℝ} (c : ℝ) {u : Fin 3 → PeriodicBesselSobolev 3 L s}
    (hu : isSpectralDivFree u) :
    isSpectralDivFree (c • u) := fun k ↦ by
  rcases hu k with ⟨huc, hus⟩
  refine ⟨?_, ?_⟩
  · simp only [Pi.smul_apply, smul_cosCoeff]; simp_rw [mul_left_comm _ c, ← Finset.mul_sum, huc]
    ring
  · simp only [Pi.smul_apply, smul_sinCoeff]; simp_rw [mul_left_comm _ c, ← Finset.mul_sum, hus]
    ring
/-- `isSpectralDivFree` is preserved by order-lowering `toLower`. -/
theorem isSpectralDivFree.toLower [Fact (0 < L)] {s₁ s₂ : ℝ} (h : s₁ ≤ s₂)
    {u : Fin 3 → PeriodicBesselSobolev 3 L s₂} (hu : isSpectralDivFree u) :
    isSpectralDivFree (fun i ↦ (u i).toLower h) := fun k ↦ by
  simp only [toLower_cosCoeff, toLower_sinCoeff]; exact hu k
/-- `isSpectralDivFree` is preserved by Euclidean spectral ball truncation `ballTrunc K`. -/
theorem isSpectralDivFree.ballTrunc [Fact (0 < L)] (K : ℝ) {s : ℝ}
    {u : Fin 3 → PeriodicBesselSobolev 3 L s} (hu : isSpectralDivFree u) :
    isSpectralDivFree (fun i ↦ ballTrunc K (u i)) := fun k ↦ by
  rcases hu k with ⟨huc, hus⟩
  simp only [ballTrunc_cosCoeff, ballTrunc_sinCoeff]
  by_cases hk : Fourier.euclidFreqNorm k ≤ K <;> simp [hk, huc, hus]

end SpectralDivFree

/-! ### 3. Periodic Leray Projection and 3D Convective Operator (`s > 5 / 2`) -/

section LerayProjection

private def lerayVec (k : Fin 3 → ℤ) (w : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  w j - ((∑ i : Fin 3, (k i : ℝ) * w i) / Fourier.euclidFreqNorm k ^ 2) * (k j : ℝ)
private theorem lerayVec_neg (k : Fin 3 → ℤ) (w : Fin 3 → ℝ) (j : Fin 3) :
    lerayVec (-k) w j = lerayVec k w j := by
  simp only [lerayVec, Pi.neg_apply, Int.cast_neg, Fourier.euclidFreqNorm_neg, neg_mul,
    Finset.sum_neg_distrib, neg_div, mul_neg]; ring
private theorem lerayVec_add (k : Fin 3 → ℤ) (w₁ w₂ : Fin 3 → ℝ) (j : Fin 3) :
    lerayVec k (w₁ + w₂) j = lerayVec k w₁ j + lerayVec k w₂ j := by
  simp only [lerayVec, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]; ring
private theorem lerayVec_smul (k : Fin 3 → ℤ) (c : ℝ) (w : Fin 3 → ℝ) (j : Fin 3) :
    lerayVec k (c • w) j = c * lerayVec k w j := by
  simp only [lerayVec, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm _ c, ← Finset.mul_sum]; ring
private theorem sum_dot_lerayVec (k : Fin 3 → ℤ) (w : Fin 3 → ℝ) :
    ∑ j : Fin 3, (k j : ℝ) * lerayVec k w j = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  have hne : Fourier.euclidFreqNorm k ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Fourier.euclidFreqNorm_pos_of_ne_zero hk).ne'
  simp only [lerayVec, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∀ j : Fin 3, (k j : ℝ) * (((∑ i : Fin 3, (k i : ℝ) * w i) /
      Fourier.euclidFreqNorm k ^ 2) * (k j : ℝ)) =
      ((∑ i : Fin 3, (k i : ℝ) * w i) / Fourier.euclidFreqNorm k ^ 2) * (k j : ℝ) ^ 2 :=
    fun _ ↦ by ring
  simp_rw [h1, ← Finset.mul_sum, ← Fourier.euclidFreqNorm_sq k, div_mul_cancel₀ _ hne, sub_self]
private theorem lerayVec_of_dot_eq_zero (k : Fin 3 → ℤ) (w : Fin 3 → ℝ)
    (hw : ∑ i : Fin 3, (k i : ℝ) * w i = 0) (j : Fin 3) :
    lerayVec k w j = w j := by simp [lerayVec, hw]
private theorem sum_lerayVec_mul_eq (k : Fin 3 → ℤ) (w₁ w₂ : Fin 3 → ℝ) :
    ∑ j : Fin 3, lerayVec k w₁ j * w₂ j = ∑ j : Fin 3, w₁ j * lerayVec k w₂ j := by
  have h1 (u v : Fin 3 → ℝ) : ∑ j : Fin 3, lerayVec k u j * v j =
      (∑ j : Fin 3, u j * v j) - ((∑ i : Fin 3, (k i : ℝ) * u i) /
        Fourier.euclidFreqNorm k ^ 2) * (∑ j : Fin 3, (k j : ℝ) * v j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [lerayVec]; ring
  have h2 : ∑ j : Fin 3, w₁ j * lerayVec k w₂ j = ∑ j : Fin 3, lerayVec k w₂ j * w₁ j :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [h1 w₁ w₂, h2, h1 w₂ w₁]; simp only [mul_comm (w₁ _)]; ring
private theorem sum_lerayVec_sq_le (k : Fin 3 → ℤ) (w : Fin 3 → ℝ) :
    ∑ j : Fin 3, lerayVec k w j ^ 2 ≤ ∑ j : Fin 3, w j ^ 2 := by
  have hsum : ∑ j : Fin 3, (lerayVec k w j ^ 2 - lerayVec k w j * w j) = 0 := by
    have hdiff : ∀ j : Fin 3, lerayVec k w j ^ 2 - lerayVec k w j * w j =
        -((∑ i : Fin 3, (k i : ℝ) * w i) / Fourier.euclidFreqNorm k ^ 2) *
          ((k j : ℝ) * lerayVec k w j) := fun j ↦ by dsimp [lerayVec]; ring
    simp_rw [hdiff, ← Finset.mul_sum, sum_dot_lerayVec, mul_zero]
  rw [Finset.sum_sub_distrib, sub_eq_zero] at hsum; rw [hsum]
  have hexp : ∑ j : Fin 3, lerayVec k w j * w j = (∑ j : Fin 3, w j ^ 2) -
      (∑ i : Fin 3, (k i : ℝ) * w i) ^ 2 / Fourier.euclidFreqNorm k ^ 2 := by
    have h1 : ∑ j : Fin 3, lerayVec k w j * w j =
        (∑ j : Fin 3, w j ^ 2) - ((∑ i : Fin 3, (k i : ℝ) * w i) /
          Fourier.euclidFreqNorm k ^ 2) * (∑ j : Fin 3, (k j : ℝ) * w j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [lerayVec]; ring
    rw [h1]; ring
  rw [hexp]; exact sub_le_self _ (div_nonneg (sq_nonneg _) (sq_nonneg _))
private def periodicLerayProjComp (L r : ℝ) (v : Fin 3 → PeriodicBesselSobolev 3 L r)
    (j : Fin 3) : PeriodicBesselSobolev 3 L r where
  cosCoeff k := lerayVec k (fun i ↦ (v i).cosCoeff k) j
  sinCoeff k := lerayVec k (fun i ↦ (v i).sinCoeff k) j
  mem := by
    rw [memPeriodicBesselSobolev_iff]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, ?_⟩
    · have hev : (fun i : Fin 3 ↦ (v i).cosCoeff (-k)) = fun i ↦ (v i).cosCoeff k :=
        funext fun i ↦ (v i).cosCoeff_neg k
      rw [hev, lerayVec_neg]
    · have hodd : (fun i : Fin 3 ↦ (v i).sinCoeff (-k)) =
          (-1 : ℝ) • fun i ↦ (v i).sinCoeff k := funext fun i ↦ by simp [(v i).sinCoeff_neg]
      rw [hodd, lerayVec_neg, lerayVec_smul]; ring
    · refine Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg
          (Real.rpow_nonneg (zero_le_one.trans (one_le_one_add_periodicFreqSq L k)) r)
          (by positivity))
        (fun k ↦ ?_) (summable_sum (s := Finset.univ) fun i _ ↦ (v i).summable_weighted_sq)
      have hw : 0 ≤ (1 + periodicFreqSq L k) ^ r :=
        Real.rpow_nonneg (zero_le_one.trans (one_le_one_add_periodicFreqSq L k)) r
      have hcos : lerayVec k (fun i ↦ (v i).cosCoeff k) j ^ 2 ≤
          ∑ i : Fin 3, (v i).cosCoeff k ^ 2 :=
        (Finset.single_le_sum (f := fun m : Fin 3 ↦ lerayVec k (fun i ↦ (v i).cosCoeff k) m ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans (sum_lerayVec_sq_le k _)
      have hsin : lerayVec k (fun i ↦ (v i).sinCoeff k) j ^ 2 ≤
          ∑ i : Fin 3, (v i).sinCoeff k ^ 2 :=
        (Finset.single_le_sum (f := fun m : Fin 3 ↦ lerayVec k (fun i ↦ (v i).sinCoeff k) m ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans (sum_lerayVec_sq_le k _)
      rw [← Finset.mul_sum]; conv_rhs => rw [Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add hcos hsin) hw
private theorem sum_norm_sq_periodicLerayProjComp_le {L : ℝ} [hL : Fact (0 < L)] (r : ℝ)
    (v : Fin 3 → PeriodicBesselSobolev 3 L r) :
    ∑ j : Fin 3, ‖periodicLerayProjComp L r v j‖ ^ 2 ≤ ∑ j : Fin 3, ‖v j‖ ^ 2 := by
  simp_rw [norm_sq_eq_tsum]; rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hL.out.le 3)
  rw [← (Summable.tsum_finsetSum fun j _ ↦ (periodicLerayProjComp L r v j).summable_weighted_sq),
    ← (Summable.tsum_finsetSum fun j _ ↦ (v j).summable_weighted_sq)]
  refine (summable_sum (s := Finset.univ) fun j _ ↦
    (periodicLerayProjComp L r v j).summable_weighted_sq).tsum_le_tsum (fun k ↦ ?_)
    (summable_sum (s := Finset.univ) fun j _ ↦ (v j).summable_weighted_sq)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_
    (Real.rpow_nonneg (zero_le_one.trans (one_le_one_add_periodicFreqSq L k)) r)
  simp only [periodicLerayProjComp, Finset.sum_add_distrib]
  exact add_le_add (sum_lerayVec_sq_le k _) (sum_lerayVec_sq_le k _)
private theorem norm_periodicLerayProjComp_le {L : ℝ} [Fact (0 < L)] (r : ℝ)
    (v : Fin 3 → PeriodicBesselSobolev 3 L r) :
    ‖periodicLerayProjComp L r v‖ ≤ Real.sqrt 3 * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
  have hsq : ‖periodicLerayProjComp L r v j‖ ^ 2 ≤ (Real.sqrt 3 * ‖v‖) ^ 2 := by
    calc ‖periodicLerayProjComp L r v j‖ ^ 2
        ≤ ∑ i : Fin 3, ‖periodicLerayProjComp L r v i‖ ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin 3 ↦ ‖periodicLerayProjComp L r v i‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i : Fin 3, ‖v i‖ ^ 2 := sum_norm_sq_periodicLerayProjComp_le r v
      _ ≤ 3 * ‖v‖ ^ 2 := (Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2).trans_eq (by simp)
      _ = (Real.sqrt 3 * ‖v‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- **Periodic Helmholtz–Leray projection** $P$ on $H^r_{\mathrm{per}}([0, L]^3)^3$, acting at
each nonzero wavevector $k \in \mathbb{Z}^3 \setminus \{0\}$ by orthogonal projection onto
$k^\perp$ in $\mathbb{R}^3$ and as the identity at $k = 0$. -/
def periodicLerayProj (L r : ℝ) [Fact (0 < L)] :
    (Fin 3 → PeriodicBesselSobolev 3 L r) →L[ℝ] (Fin 3 → PeriodicBesselSobolev 3 L r) :=
  LinearMap.mkContinuous
    { toFun := periodicLerayProjComp L r
      map_add' := fun u v ↦ by
        ext j k
        · exact lerayVec_add k (fun i ↦ (u i).cosCoeff k) (fun i ↦ (v i).cosCoeff k) j
        · exact lerayVec_add k (fun i ↦ (u i).sinCoeff k) (fun i ↦ (v i).sinCoeff k) j
      map_smul' := fun c v ↦ by
        ext j k
        · exact lerayVec_smul k c (fun i ↦ (v i).cosCoeff k) j
        · exact lerayVec_smul k c (fun i ↦ (v i).sinCoeff k) j }
    (Real.sqrt 3) (norm_periodicLerayProjComp_le r)
/-- Cosine Fourier coefficients of `periodicLerayProj L r v j` at wavevector `k`. -/
@[simp] theorem periodicLerayProj_cosCoeff (L r : ℝ) [Fact (0 < L)]
    (v : Fin 3 → PeriodicBesselSobolev 3 L r) (j : Fin 3) (k : Fin 3 → ℤ) :
    (periodicLerayProj L r v j).cosCoeff k =
      (v j).cosCoeff k -
        ((∑ i : Fin 3, (k i : ℝ) * (v i).cosCoeff k) / Fourier.euclidFreqNorm k ^ 2) *
          (k j : ℝ) := by rfl
/-- Sine Fourier coefficients of `periodicLerayProj L r v j` at wavevector `k`. -/
@[simp] theorem periodicLerayProj_sinCoeff (L r : ℝ) [Fact (0 < L)]
    (v : Fin 3 → PeriodicBesselSobolev 3 L r) (j : Fin 3) (k : Fin 3 → ℤ) :
    (periodicLerayProj L r v j).sinCoeff k =
      (v j).sinCoeff k -
        ((∑ i : Fin 3, (k i : ℝ) * (v i).sinCoeff k) / Fourier.euclidFreqNorm k ^ 2) *
          (k j : ℝ) := by rfl
/-- `periodicLerayProj` preserves the zero-frequency (`k = 0`) cosine mode. -/
theorem periodicLerayProj_cosCoeff_zero (L r : ℝ) [Fact (0 < L)]
    (v : Fin 3 → PeriodicBesselSobolev 3 L r) (j : Fin 3) :
    (periodicLerayProj L r v j).cosCoeff 0 = (v j).cosCoeff 0 := by simp
/-- `periodicLerayProj` preserves the zero-frequency (`k = 0`) sine mode. -/
theorem periodicLerayProj_sinCoeff_zero (L r : ℝ) [Fact (0 < L)]
    (v : Fin 3 → PeriodicBesselSobolev 3 L r) (j : Fin 3) :
    (periodicLerayProj L r v j).sinCoeff 0 = (v j).sinCoeff 0 := by simp
/-- Componentwise $\ell^2$ contraction of `periodicLerayProj`:
`∑ j, ‖periodicLerayProj L r v j‖ ^ 2 ≤ ∑ j, ‖v j‖ ^ 2`. -/
theorem sum_norm_sq_periodicLerayProj_le (L r : ℝ) [Fact (0 < L)]
    (v : Fin 3 → PeriodicBesselSobolev 3 L r) :
    ∑ j : Fin 3, ‖periodicLerayProj L r v j‖ ^ 2 ≤ ∑ j : Fin 3, ‖v j‖ ^ 2 :=
  sum_norm_sq_periodicLerayProjComp_le r v
/-- Pi-norm bound for `periodicLerayProj`: `‖periodicLerayProj L r v‖ ≤ Real.sqrt 3 * ‖v‖`. -/
theorem norm_periodicLerayProj_le (L r : ℝ) [Fact (0 < L)]
    (v : Fin 3 → PeriodicBesselSobolev 3 L r) :
    ‖periodicLerayProj L r v‖ ≤ Real.sqrt 3 * ‖v‖ :=
  norm_periodicLerayProjComp_le r v
/-- The image of `periodicLerayProj` is always spectrally divergence-free. -/
theorem isSpectralDivFree_periodicLerayProj (L r : ℝ) [Fact (0 < L)]
    (v : Fin 3 → PeriodicBesselSobolev 3 L r) :
    isSpectralDivFree (periodicLerayProj L r v) := fun k ↦
  ⟨sum_dot_lerayVec k (fun i ↦ (v i).cosCoeff k),
   sum_dot_lerayVec k (fun i ↦ (v i).sinCoeff k)⟩
/-- `periodicLerayProj` fixes every spectrally divergence-free vector field. -/
theorem periodicLerayProj_of_isSpectralDivFree {L r : ℝ} [Fact (0 < L)]
    {v : Fin 3 → PeriodicBesselSobolev 3 L r} (hv : isSpectralDivFree v) :
    periodicLerayProj L r v = v := by
  ext j k
  · exact lerayVec_of_dot_eq_zero k (fun i ↦ (v i).cosCoeff k) (hv k).1 j
  · exact lerayVec_of_dot_eq_zero k (fun i ↦ (v i).sinCoeff k) (hv k).2 j
/-- `periodicLerayProj` is idempotent: `P (P v) = P v`. -/
theorem periodicLerayProj_idempotent (L r : ℝ) [Fact (0 < L)]
    (v : Fin 3 → PeriodicBesselSobolev 3 L r) :
    periodicLerayProj L r (periodicLerayProj L r v) = periodicLerayProj L r v :=
  periodicLerayProj_of_isSpectralDivFree (isSpectralDivFree_periodicLerayProj L r v)
/-- `periodicLerayProj` commutes componentwise with Euclidean spectral ball truncation
`ballTrunc K`. -/
theorem periodicLerayProj_comm_ballTrunc (L r K : ℝ) [Fact (0 < L)]
    (v : Fin 3 → PeriodicBesselSobolev 3 L r) (j : Fin 3) :
    periodicLerayProj L r (fun i ↦ ballTrunc K (v i)) j =
      ballTrunc K (periodicLerayProj L r v j) := by
  ext k <;> simp only [periodicLerayProj_cosCoeff, periodicLerayProj_sinCoeff,
    ballTrunc_cosCoeff, ballTrunc_sinCoeff] <;>
    (by_cases hk : Fourier.euclidFreqNorm k ≤ K <;> simp [hk])
/-- `periodicLerayProj` commutes componentwise with the Bessel potential operator `besselOp r`. -/
theorem periodicLerayProj_comm_besselOp (L r s : ℝ) [Fact (0 < L)]
    (v : Fin 3 → PeriodicBesselSobolev 3 L s) (j : Fin 3) :
    periodicLerayProj L (s - r) (fun i ↦ besselOp r s (v i)) j =
      besselOp r s (periodicLerayProj L s v j) := by
  ext k
  · simp only [periodicLerayProj_cosCoeff, besselOp_cosCoeff]
    simp_rw [mul_left_comm _ ((1 + periodicFreqSq L k) ^ (r / 2)), ← Finset.mul_sum]; ring
  · simp only [periodicLerayProj_sinCoeff, besselOp_sinCoeff]
    simp_rw [mul_left_comm _ ((1 + periodicFreqSq L k) ^ (r / 2)), ← Finset.mul_sum]; ring
/-- `periodicLerayProj` commutes componentwise with order-lowering `toLower`. -/
theorem periodicLerayProj_comm_toLower {L s₁ s₂ : ℝ} [Fact (0 < L)] (h : s₁ ≤ s₂)
    (v : Fin 3 → PeriodicBesselSobolev 3 L s₂) (j : Fin 3) :
    periodicLerayProj L s₁ (fun i ↦ (v i).toLower h) j =
      (periodicLerayProj L s₂ v j).toLower h := by
  ext k <;> simp only [periodicLerayProj_cosCoeff, periodicLerayProj_sinCoeff, toLower_cosCoeff,
    toLower_sinCoeff]
/-- Symmetry of `periodicLerayProj L 0` with respect to the $L^2$ inner product:
$\sum_{j=0}^2 \langle (P v)_j, w_j \rangle_{H^0} =
\sum_{j=0}^2 \langle v_j, (P w)_j \rangle_{H^0}$. -/
theorem inner_periodicLerayProj_self_adjoint (L : ℝ) [Fact (0 < L)]
    (v w : Fin 3 → PeriodicBesselSobolev 3 L 0) :
    ∑ j : Fin 3, ⟪periodicLerayProj L 0 v j, w j⟫_ℝ =
      ∑ j : Fin 3, ⟪v j, periodicLerayProj L 0 w j⟫_ℝ := by
  have h1 := Summable.tsum_finsetSum (s := (Finset.univ : Finset (Fin 3)))
    fun j _ ↦ (hasSum_inner (periodicLerayProj L 0 v j) (w j)).summable
  have h2 := Summable.tsum_finsetSum (s := (Finset.univ : Finset (Fin 3)))
    fun j _ ↦ (hasSum_inner (v j) (periodicLerayProj L 0 w j)).summable
  simp_rw [inner_eq_tsum]; rw [← h1, ← h2]
  refine tsum_congr fun k ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]; congr 1
  simp only [Finset.sum_add_distrib]
  exact congrArg₂ (· + ·)
    (sum_lerayVec_mul_eq k (fun i ↦ (v i).cosCoeff k) (fun i ↦ (w i).cosCoeff k))
    (sum_lerayVec_mul_eq k (fun i ↦ (v i).sinCoeff k) (fun i ↦ (w i).sinCoeff k))
/-- $L^2$ orthogonality of $I - P$ against spectrally divergence-free vector fields:
if `isSpectralDivFree w`, then $\sum_{j=0}^2 \langle (P v)_j, w_j \rangle_{H^0} =
\sum_{j=0}^2 \langle v_j, w_j \rangle_{H^0}$. -/
theorem inner_periodicLerayProj_eq_of_isSpectralDivFree {L : ℝ} [Fact (0 < L)]
    (v : Fin 3 → PeriodicBesselSobolev 3 L 0)
    {w : Fin 3 → PeriodicBesselSobolev 3 L 0} (hw : isSpectralDivFree w) :
    ∑ j : Fin 3, ⟪periodicLerayProj L 0 v j, w j⟫_ℝ = ∑ j : Fin 3, ⟪v j, w j⟫_ℝ := by
  rw [inner_periodicLerayProj_self_adjoint, periodicLerayProj_of_isSpectralDivFree hw]

end LerayProjection

section PeriodicConvect

/-- **3D periodic incompressible convective operator** $B(a, b) = P((a \cdot \nabla) b)$ mapping
$H^s_{\mathrm{per}}([0, L]^3)^3 \times H^s_{\mathrm{per}}([0, L]^3)^3 \to
H^{s-1}_{\mathrm{per}}([0, L]^3)^3$ for $s > 5 / 2$. -/
def periodicConvect {L s : ℝ} [Fact (0 < L)] (hs : (5 : ℝ) / 2 < s)
    (a b : Fin 3 → PeriodicBesselSobolev 3 L s) :
    Fin 3 → PeriodicBesselSobolev 3 L (s - 1) :=
  periodicLerayProj L (s - 1) fun j ↦ ∑ i : Fin 3,
    PeriodicBesselSobolev.mul (by linarith : (3 : ℝ) / 2 < s - 1)
      ((a i).toLower (by linarith : s - 1 ≤ s)) (PeriodicBesselSobolev.partialDeriv i s (b j))
/-- Definitional unfolding of `periodicConvect`. -/
theorem periodicConvect_def {L s : ℝ} [Fact (0 < L)] (hs : (5 : ℝ) / 2 < s)
    (a b : Fin 3 → PeriodicBesselSobolev 3 L s) :
    periodicConvect hs a b = periodicLerayProj L (s - 1) fun j ↦ ∑ i : Fin 3,
      PeriodicBesselSobolev.mul (by linarith : (3 : ℝ) / 2 < s - 1)
        ((a i).toLower (by linarith : s - 1 ≤ s))
        (PeriodicBesselSobolev.partialDeriv i s (b j)) := by rfl
/-- Left additivity of `periodicConvect`. -/
theorem periodicConvect_add_left {L s : ℝ} [Fact (0 < L)] (hs : (5 : ℝ) / 2 < s)
    (a₁ a₂ b : Fin 3 → PeriodicBesselSobolev 3 L s) :
    periodicConvect hs (a₁ + a₂) b = periodicConvect hs a₁ b + periodicConvect hs a₂ b := by
  rw [periodicConvect_def, periodicConvect_def, periodicConvect_def, ← map_add]
  congr 1; funext j; simp only [Pi.add_apply, map_add, add_apply, Finset.sum_add_distrib]
/-- Right additivity of `periodicConvect`. -/
theorem periodicConvect_add_right {L s : ℝ} [Fact (0 < L)] (hs : (5 : ℝ) / 2 < s)
    (a b₁ b₂ : Fin 3 → PeriodicBesselSobolev 3 L s) :
    periodicConvect hs a (b₁ + b₂) = periodicConvect hs a b₁ + periodicConvect hs a b₂ := by
  rw [periodicConvect_def, periodicConvect_def, periodicConvect_def, ← map_add]
  congr 1; funext j; simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
/-- Left scalar linearity of `periodicConvect`. -/
theorem periodicConvect_smul_left {L s : ℝ} [Fact (0 < L)] (hs : (5 : ℝ) / 2 < s) (c : ℝ)
    (a b : Fin 3 → PeriodicBesselSobolev 3 L s) :
    periodicConvect hs (c • a) b = c • periodicConvect hs a b := by
  rw [periodicConvect_def, periodicConvect_def, ← map_smul]
  congr 1; funext j; simp only [Pi.smul_apply, map_smul, smul_apply, Finset.smul_sum]
/-- Right scalar linearity of `periodicConvect`. -/
theorem periodicConvect_smul_right {L s : ℝ} [Fact (0 < L)] (hs : (5 : ℝ) / 2 < s) (c : ℝ)
    (a b : Fin 3 → PeriodicBesselSobolev 3 L s) :
    periodicConvect hs a (c • b) = c • periodicConvect hs a b := by
  rw [periodicConvect_def, periodicConvect_def, ← map_smul]
  congr 1; funext j; simp only [Pi.smul_apply, map_smul, Finset.smul_sum]
/-- Left subtraction linearity of `periodicConvect`. -/
theorem periodicConvect_sub_left {L s : ℝ} [Fact (0 < L)] (hs : (5 : ℝ) / 2 < s)
    (a₁ a₂ b : Fin 3 → PeriodicBesselSobolev 3 L s) :
    periodicConvect hs (a₁ - a₂) b = periodicConvect hs a₁ b - periodicConvect hs a₂ b := by
  conv_lhs => rw [sub_eq_add_neg, ← neg_one_smul ℝ a₂]
  rw [periodicConvect_add_left, periodicConvect_smul_left, neg_one_smul, ← sub_eq_add_neg]
/-- Right subtraction linearity of `periodicConvect`. -/
theorem periodicConvect_sub_right {L s : ℝ} [Fact (0 < L)] (hs : (5 : ℝ) / 2 < s)
    (a b₁ b₂ : Fin 3 → PeriodicBesselSobolev 3 L s) :
    periodicConvect hs a (b₁ - b₂) = periodicConvect hs a b₁ - periodicConvect hs a b₂ := by
  conv_lhs => rw [sub_eq_add_neg, ← neg_one_smul ℝ b₂]
  rw [periodicConvect_add_right, periodicConvect_smul_right, neg_one_smul, ← sub_eq_add_neg]
/-- The output of `periodicConvect` is always spectrally divergence-free. -/
theorem isSpectralDivFree_periodicConvect {L s : ℝ} [Fact (0 < L)] (hs : (5 : ℝ) / 2 < s)
    (a b : Fin 3 → PeriodicBesselSobolev 3 L s) :
    isSpectralDivFree (periodicConvect hs a b) :=
  isSpectralDivFree_periodicLerayProj L (s - 1) _
/-- **Bilinear Sobolev bound** for the 3D convective operator $B(a, b) = P((a \cdot \nabla) b)$
for $s > 5 / 2$: there exists $C > 0$ such that
`‖periodicConvect hs a b‖ ≤ C * ‖a‖ * ‖b‖`. -/
theorem exists_norm_periodicConvect_le {L s : ℝ} [Fact (0 < L)] (hs : (5 : ℝ) / 2 < s) :
    ∃ C > 0, ∀ a b : Fin 3 → PeriodicBesselSobolev 3 L s,
      ‖periodicConvect hs a b‖ ≤ C * ‖a‖ * ‖b‖ := by
  obtain ⟨C_mul, hC_mul_pos, hmul⟩ :=
    PeriodicBesselSobolev.exists_norm_mul_le (d := 3) (L := L) (by linarith : (3 : ℝ) / 2 < s - 1)
  refine ⟨Real.sqrt 3 * (3 * C_mul), by positivity, fun a b ↦ ?_⟩
  let adv : Fin 3 → PeriodicBesselSobolev 3 L (s - 1) := fun j ↦
    ∑ i : Fin 3, PeriodicBesselSobolev.mul (by linarith : (3 : ℝ) / 2 < s - 1)
      ((a i).toLower (by linarith : s - 1 ≤ s)) (PeriodicBesselSobolev.partialDeriv i s (b j))
  have hadv_norm : ‖adv‖ ≤ 3 * C_mul * ‖a‖ * ‖b‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
    calc ‖adv j‖
        ≤ ∑ i : Fin 3, ‖PeriodicBesselSobolev.mul (by linarith : (3 : ℝ) / 2 < s - 1)
            ((a i).toLower (by linarith : s - 1 ≤ s))
            (PeriodicBesselSobolev.partialDeriv i s (b j))‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin 3, C_mul * ‖(a i).toLower (by linarith : s - 1 ≤ s)‖ *
            ‖PeriodicBesselSobolev.partialDeriv i s (b j)‖ := Finset.sum_le_sum fun i _ ↦ hmul _ _
      _ ≤ ∑ _i : Fin 3, C_mul * ‖a‖ * ‖b‖ := Finset.sum_le_sum fun i _ ↦
          mul_le_mul (mul_le_mul_of_nonneg_left
            ((PeriodicBesselSobolev.norm_toLower_le _ _).trans (norm_le_pi_norm a i))
            hC_mul_pos.le)
            ((PeriodicBesselSobolev.norm_partialDeriv_le i s (b j)).trans (norm_le_pi_norm b j))
            (norm_nonneg _) (mul_nonneg hC_mul_pos.le (norm_nonneg a))
      _ = 3 * C_mul * ‖a‖ * ‖b‖ := by simp [mul_assoc]
  calc ‖periodicConvect hs a b‖ = ‖periodicLerayProj L (s - 1) adv‖ := rfl
    _ ≤ Real.sqrt 3 * ‖adv‖ := norm_periodicLerayProj_le L (s - 1) adv
    _ ≤ Real.sqrt 3 * (3 * C_mul) * ‖a‖ * ‖b‖ := by nlinarith [Real.sqrt_nonneg 3]
/-- **Local Lipschitz difference bound** for the 3D convective operator $B(a, b)$ for $s > 5 / 2$:
there exists $C > 0$ such that
`‖periodicConvect hs a₁ b₁ - periodicConvect hs a₂ b₂‖ ≤`
`C * (‖a₁ - a₂‖ * ‖b₁‖ + ‖a₂‖ * ‖b₁ - b₂‖)`. -/
theorem exists_norm_periodicConvect_sub_le {L s : ℝ} [Fact (0 < L)] (hs : (5 : ℝ) / 2 < s) :
    ∃ C > 0, ∀ a₁ a₂ b₁ b₂ : Fin 3 → PeriodicBesselSobolev 3 L s,
      ‖periodicConvect hs a₁ b₁ - periodicConvect hs a₂ b₂‖ ≤
        C * (‖a₁ - a₂‖ * ‖b₁‖ + ‖a₂‖ * ‖b₁ - b₂‖) := by
  obtain ⟨C, hC_pos, hbound⟩ := exists_norm_periodicConvect_le (L := L) hs
  refine ⟨C, hC_pos, fun a₁ a₂ b₁ b₂ ↦ ?_⟩
  rw [show periodicConvect hs a₁ b₁ - periodicConvect hs a₂ b₂ =
      periodicConvect hs (a₁ - a₂) b₁ + periodicConvect hs a₂ (b₁ - b₂) by
    rw [periodicConvect_sub_left, periodicConvect_sub_right]; abel]
  calc ‖periodicConvect hs (a₁ - a₂) b₁ + periodicConvect hs a₂ (b₁ - b₂)‖
      ≤ ‖periodicConvect hs (a₁ - a₂) b₁‖ + ‖periodicConvect hs a₂ (b₁ - b₂)‖ := norm_add_le _ _
    _ ≤ C * ‖a₁ - a₂‖ * ‖b₁‖ + C * ‖a₂‖ * ‖b₁ - b₂‖ :=
        add_le_add (hbound (a₁ - a₂) b₁) (hbound a₂ (b₁ - b₂))
    _ = C * (‖a₁ - a₂‖ * ‖b₁‖ + ‖a₂‖ * ‖b₁ - b₂‖) := by ring

/-- **$L^2$ periodic convective trilinear form**
$b(a, b, c) = \sum_{j=0}^2 \langle B(a, b)_j, c_j \rangle_{H^0}$ on
$H^s_{\mathrm{per}}([0, L]^3)^3$ for $s > 5 / 2$. -/
def periodicConvectTrilinear {L s : ℝ} [Fact (0 < L)] (hs : (5 : ℝ) / 2 < s)
    (a b c : Fin 3 → PeriodicBesselSobolev 3 L s) : ℝ :=
  ∑ j : Fin 3, ⟪(periodicConvect hs a b j).toLower (by linarith : (0 : ℝ) ≤ s - 1),
    (c j).toLower (by linarith : (0 : ℝ) ≤ s)⟫_ℝ
/-- Definitional unfolding of `periodicConvectTrilinear`. -/
theorem periodicConvectTrilinear_def {L s : ℝ} [Fact (0 < L)] (hs : (5 : ℝ) / 2 < s)
    (a b c : Fin 3 → PeriodicBesselSobolev 3 L s) :
    periodicConvectTrilinear hs a b c =
      ∑ j : Fin 3, ⟪(periodicConvect hs a b j).toLower (by linarith : (0 : ℝ) ≤ s - 1),
        (c j).toLower (by linarith : (0 : ℝ) ≤ s)⟫_ℝ := by rfl

private theorem summable_norm_complexCoeff {L : ℝ} [Fact (0 < L)] {r : ℝ}
    (hr : (3 : ℝ) / 2 < r) (u : PeriodicBesselSobolev 3 L r) :
    Summable fun k : Fin 3 → ℤ ↦ ‖complexCoeff u k‖ :=
  (summable_norm_complexMode hr u 0).congr fun k ↦ by rw [norm_complexMode, norm_complexCoeff]
private theorem summable_xi_mul_complexCoeff {L : ℝ} [Fact (0 < L)] {s : ℝ} (hs : (5 : ℝ) / 2 < s)
    (i : Fin 3) (f : PeriodicBesselSobolev 3 L s) :
    Summable fun m : Fin 3 → ℤ ↦
      (((2 * Real.pi * (m i : ℝ) / L : ℝ) : ℂ) * complexCoeff f m) := by
  have h1 := summable_norm_complexCoeff (by linarith : (3 : ℝ) / 2 < s - 1)
    (PeriodicBesselSobolev.partialDeriv i s f)
  refine Summable.of_norm (h1.congr fun m ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_complexCoeff, norm_complexCoeff,
    modeAmp, modeAmp, PeriodicBesselSobolev.partialDeriv_cosCoeff,
    PeriodicBesselSobolev.partialDeriv_sinCoeff]
  have habs : |2 * Real.pi * (m i : ℝ) / L| ^ 2 = (2 * Real.pi * (m i : ℝ) / L) ^ 2 := sq_abs _
  have hsq : ((2 * Real.pi * (m i : ℝ) / L) * f.sinCoeff m) ^ 2 +
      (-(2 * Real.pi * (m i : ℝ) / L) * f.cosCoeff m) ^ 2 =
      (|2 * Real.pi * (m i : ℝ) / L| * Real.sqrt (f.cosCoeff m ^ 2 + f.sinCoeff m ^ 2)) ^ 2 := by
    symm; rw [mul_pow, habs, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]; ring
  rw [hsq, Real.sqrt_sq (by positivity)]
private theorem summable_convect_triple {L s : ℝ} [Fact (0 < L)] (hs : (5 : ℝ) / 2 < s)
    (i : Fin 3) (w u v : PeriodicBesselSobolev 3 L s) :
    Summable fun p : (Fin 3 → ℤ) × (Fin 3 → ℤ) ↦
      -(I * (((2 * Real.pi * (p.2 i : ℝ) / L : ℝ) : ℂ))) * complexCoeff w (p.1 - p.2) *
        complexCoeff u p.2 * complexCoeff v (-p.1) := by
  have hs_pos : (3 : ℝ) / 2 < s := by linarith
  let xi (m : Fin 3 → ℤ) : ℝ := 2 * Real.pi * (m i : ℝ) / L
  let Mv : ℝ := ∑' r : Fin 3 → ℤ, ‖complexCoeff v r‖
  have hv_le (r : Fin 3 → ℤ) : ‖complexCoeff v r‖ ≤ Mv :=
    (summable_norm_complexCoeff hs_pos v).le_tsum r fun _ _ ↦ norm_nonneg _
  have hprod_l1 : Summable fun q : (Fin 3 → ℤ) × (Fin 3 → ℤ) ↦
      Mv * (‖complexCoeff w q.1‖ * ‖((xi q.2 : ℝ) : ℂ) * complexCoeff u q.2‖) :=
    ((summable_norm_complexCoeff hs_pos w).mul_of_nonneg
      (summable_xi_mul_complexCoeff hs i u).norm (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)).mul_left Mv
  let e : (Fin 3 → ℤ) × (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) × (Fin 3 → ℤ) :=
    { toFun := fun p ↦ (p.1 - p.2, p.2), invFun := fun q ↦ (q.1 + q.2, q.2),
      left_inv := fun p ↦ Prod.ext (sub_add_cancel p.1 p.2) rfl,
      right_inv := fun q ↦ Prod.ext (add_sub_cancel_right q.1 q.2) rfl }
  refine Summable.of_norm_bounded ((e.summable_iff (f := fun q : (Fin 3 → ℤ) × (Fin 3 → ℤ) ↦
      Mv * (‖complexCoeff w q.1‖ * ‖((xi q.2 : ℝ) : ℂ) * complexCoeff u q.2‖))).2 hprod_l1)
    fun p ↦ ?_
  simp only [Function.comp_apply, e, Equiv.coe_fn_mk]
  have hnorm_eq : ‖-(I * ((xi p.2 : ℝ) : ℂ)) * complexCoeff w (p.1 - p.2) *
      complexCoeff u p.2 * complexCoeff v (-p.1)‖ =
      ‖complexCoeff v (-p.1)‖ *
        (‖complexCoeff w (p.1 - p.2)‖ * ‖((xi p.2 : ℝ) : ℂ) * complexCoeff u p.2‖) := by
    rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul]; ring
  rw [hnorm_eq]
  exact mul_le_mul_of_nonneg_right (hv_le (-p.1)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
private theorem scalar_convect_skew_sum {L s : ℝ} [Fact (0 < L)] (hs : (5 : ℝ) / 2 < s)
    {a : Fin 3 → PeriodicBesselSobolev 3 L s} (ha : isSpectralDivFree a)
    (f g : PeriodicBesselSobolev 3 L s) :
    ∑ i : Fin 3,
      (⟪(PeriodicBesselSobolev.mul (by linarith : (3 : ℝ) / 2 < s - 1)
            ((a i).toLower (by linarith : s - 1 ≤ s))
            (PeriodicBesselSobolev.partialDeriv i s f)).toLower (by linarith : (0 : ℝ) ≤ s - 1),
          g.toLower (by linarith : (0 : ℝ) ≤ s)⟫_ℝ +
        ⟪(PeriodicBesselSobolev.mul (by linarith : (3 : ℝ) / 2 < s - 1)
            ((a i).toLower (by linarith : s - 1 ≤ s))
            (PeriodicBesselSobolev.partialDeriv i s g)).toLower (by linarith : (0 : ℝ) ≤ s - 1),
          f.toLower (by linarith : (0 : ℝ) ≤ s)⟫_ℝ) = 0 := by
  have hs1 : (3 : ℝ) / 2 < s - 1 := by linarith
  let xi (i : Fin 3) (m : Fin 3 → ℤ) : ℝ := 2 * Real.pi * (m i : ℝ) / L
  let F (i : Fin 3) (p : (Fin 3 → ℤ) × (Fin 3 → ℤ)) : ℂ :=
    -(I * (xi i p.2 : ℂ)) * complexCoeff (a i) (p.1 - p.2) *
      complexCoeff f p.2 * complexCoeff g (-p.1)
  have hF_summable (i : Fin 3) : Summable (F i) := summable_convect_triple hs i (a i) f g
  have hterm_eq (i : Fin 3) (u v : PeriodicBesselSobolev 3 L s) :
      ⟪(PeriodicBesselSobolev.mul hs1 ((a i).toLower (by linarith : s - 1 ≤ s))
            (PeriodicBesselSobolev.partialDeriv i s u)).toLower (by linarith : (0 : ℝ) ≤ s - 1),
          v.toLower (by linarith : (0 : ℝ) ≤ s)⟫_ℝ =
        L ^ 3 * (∑' p : (Fin 3 → ℤ) × (Fin 3 → ℤ),
          -(I * (xi i p.2 : ℂ)) * complexCoeff (a i) (p.1 - p.2) *
            complexCoeff u p.2 * complexCoeff v (-p.1)).re := by
    rw [inner_eq_tsum]
    have hprod_sum : Summable fun p : (Fin 3 → ℤ) × (Fin 3 → ℤ) ↦
        -(I * (xi i p.2 : ℂ)) * complexCoeff (a i) (p.1 - p.2) *
          complexCoeff u p.2 * complexCoeff v (-p.1) := summable_convect_triple hs i (a i) u v
    let G : (Fin 3 → ℤ) → ℂ := fun k ↦ ∑' m : Fin 3 → ℤ,
      -(I * (xi i m : ℂ)) * complexCoeff (a i) (k - m) * complexCoeff u m * complexCoeff v (-k)
    have houter : Summable G := Summable.of_norm
      (((summable_prod_of_nonneg (fun _ ↦ by positivity)).1 hprod_sum.norm).2.of_nonneg_of_le
        (fun _ ↦ norm_nonneg _)
        (fun k ↦ norm_tsum_le_tsum_norm
          (((summable_prod_of_nonneg (fun _ ↦ by positivity)).1 hprod_sum.norm).1 k)))
    have hmap : (∑' p : (Fin 3 → ℤ) × (Fin 3 → ℤ), -(I * (xi i p.2 : ℂ)) *
        complexCoeff (a i) (p.1 - p.2) * complexCoeff u p.2 * complexCoeff v (-p.1)).re =
        ∑' k, (G k).re := by
      rw [hprod_sum.tsum_prod]; exact Complex.reCLM.map_tsum houter
    rw [hmap, ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    have hinner_eq : G k = (∑' m : Fin 3 → ℤ,
        complexCoeff ((a i).toLower (by linarith : s - 1 ≤ s)) (k - m) *
          complexCoeff (PeriodicBesselSobolev.partialDeriv i s u) m) *
        complexCoeff v (-k) := by
      dsimp [G]; rw [← tsum_mul_right]; refine tsum_congr fun m ↦ ?_
      have hderiv_c : complexCoeff (PeriodicBesselSobolev.partialDeriv i s u) m =
          -(I * (xi i m : ℂ)) * complexCoeff u m := by
        apply Complex.ext <;> simp [complexCoeff, xi, PeriodicBesselSobolev.partialDeriv_cosCoeff,
          PeriodicBesselSobolev.partialDeriv_sinCoeff]
      have hlow_c : complexCoeff ((a i).toLower (by linarith : s - 1 ≤ s)) (k - m) =
          complexCoeff (a i) (k - m) := by simp [complexCoeff]
      rw [hderiv_c, hlow_c]; ring
    rw [hinner_eq]
    obtain ⟨hre, him⟩ := complexCoeff_conv_re_im hs1
      ((a i).toLower (by linarith : s - 1 ≤ s)) (PeriodicBesselSobolev.partialDeriv i s u) k
    have hconv_eq : (∑' m : Fin 3 → ℤ,
        complexCoeff ((a i).toLower (by linarith : s - 1 ≤ s)) (k - m) *
          complexCoeff (PeriodicBesselSobolev.partialDeriv i s u) m) =
        complexCoeff (PeriodicBesselSobolev.mul hs1 ((a i).toLower (by linarith : s - 1 ≤ s))
          (PeriodicBesselSobolev.partialDeriv i s u)) k := by
      apply Complex.ext
      · simp only [complexCoeff, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.ofReal_im, Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_self, add_zero,
          PeriodicBesselSobolev.mul_cosCoeff]; exact hre
      · simp only [complexCoeff, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
          PeriodicBesselSobolev.mul_sinCoeff]; exact him
    rw [hconv_eq, complexCoeff_neg]
    simp only [toLower_cosCoeff, toLower_sinCoeff, complexCoeff, Real.rpow_zero]
    simp [sub_eq_add_neg]
  rw [Finset.sum_add_distrib]; simp_rw [hterm_eq]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, mul_eq_zero]; right
  let e_swap : (Fin 3 → ℤ) × (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) × (Fin 3 → ℤ) :=
    { toFun := fun p ↦ (-p.2, -p.1), invFun := fun q ↦ (-q.2, -q.1),
      left_inv := fun p ↦ Prod.ext (neg_neg p.1) (neg_neg p.2),
      right_inv := fun q ↦ Prod.ext (neg_neg q.1) (neg_neg q.2) }
  let F₂ (i : Fin 3) (p : (Fin 3 → ℤ) × (Fin 3 → ℤ)) : ℂ :=
    -(I * (xi i p.2 : ℂ)) * complexCoeff (a i) (p.1 - p.2) *
      complexCoeff g p.2 * complexCoeff f (-p.1)
  have hF₂_term (i : Fin 3) (p : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
      F₂ i (e_swap p) = (I * (xi i p.1 : ℂ)) * complexCoeff (a i) (p.1 - p.2) *
        complexCoeff f p.2 * complexCoeff g (-p.1) := by
    dsimp [F₂, e_swap, xi]; have hsub : -p.2 - -p.1 = p.1 - p.2 := by abel
    simp only [Int.cast_neg, neg_neg, hsub]; push_cast; ring
  have hF₂'_summable (i : Fin 3) : Summable fun p ↦ F₂ i (e_swap p) :=
    (e_swap.summable_iff (f := F₂ i)).2 (summable_convect_triple hs i (a i) g f)
  let G_diff (i : Fin 3) (p : (Fin 3 → ℤ) × (Fin 3 → ℤ)) : ℂ :=
    (I * (xi i (p.1 - p.2) : ℂ)) * complexCoeff (a i) (p.1 - p.2) *
      complexCoeff f p.2 * complexCoeff g (-p.1)
  have hFG_term (i : Fin 3) (p : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
      F i p + F₂ i (e_swap p) = G_diff i p := by
    rw [hF₂_term]; dsimp [F, G_diff, xi]; simp only [Int.cast_sub]; push_cast; ring
  have hterm_add_summable (i : Fin 3) : Summable (G_diff i) :=
    ((hF_summable i).add (hF₂'_summable i)).congr (hFG_term i)
  have hterm_add (i : Fin 3) : (∑' p, F i p) + (∑' p, F₂ i p) = ∑' p, G_diff i p := by
    rw [← e_swap.tsum_eq (F₂ i), ← (hF_summable i).tsum_add (hF₂'_summable i)]
    exact tsum_congr (hFG_term i)
  have hsum_zero : ∑ i : Fin 3, ((∑' p, F i p) + (∑' p, F₂ i p)) = 0 := by
    simp_rw [hterm_add]; rw [← Summable.tsum_finsetSum fun i _ ↦ hterm_add_summable i]
    convert tsum_zero with p
    rcases ha (p.1 - p.2) with ⟨hac, has⟩
    have hdiv_c :
        ∑ i : Fin 3, (((p.1 - p.2) i : ℤ) : ℂ) * complexCoeff (a i) (p.1 - p.2) = 0 := by
      apply Complex.ext
      · simp only [Complex.zero_re]; rw [Complex.re_sum]; convert hac with i; simp [complexCoeff]
      · simp only [Complex.zero_im]; rw [Complex.im_sum]; convert has with i; simp [complexCoeff]
    have hfac : ∀ i : Fin 3, G_diff i p =
        (I * ((2 * Real.pi / L : ℝ) : ℂ) * complexCoeff f p.2 * complexCoeff g (-p.1)) *
          ((((p.1 - p.2) i : ℤ) : ℂ) * complexCoeff (a i) (p.1 - p.2)) := fun i ↦ by
      dsimp [G_diff, xi]; push_cast; ring
    simp_rw [hfac, ← Finset.mul_sum, hdiv_c, mul_zero]
  simpa [F, F₂, Finset.sum_add_distrib, Complex.zero_re, Complex.add_re] using
    congrArg Complex.re hsum_zero

/-- **Skew-symmetry of the $L^2$ periodic convective trilinear form**: whenever $a, b, c \in
H^s_{\mathrm{per}}([0, L]^3)^3$ ($s > 5 / 2$) are spectrally divergence-free,
`periodicConvectTrilinear hs a b c + periodicConvectTrilinear hs a c b = 0`. -/
theorem periodicConvectTrilinear_add_swap_eq_zero {L s : ℝ} [Fact (0 < L)] (hs : (5 : ℝ) / 2 < s)
    {a b c : Fin 3 → PeriodicBesselSobolev 3 L s}
    (ha : isSpectralDivFree a) (hb : isSpectralDivFree b) (hc : isSpectralDivFree c) :
    periodicConvectTrilinear hs a b c + periodicConvectTrilinear hs a c b = 0 := by
  have hs1 : (3 : ℝ) / 2 < s - 1 := by linarith
  let adv (u v : Fin 3 → PeriodicBesselSobolev 3 L s) :
      Fin 3 → PeriodicBesselSobolev 3 L (s - 1) := fun j ↦
    ∑ i : Fin 3, PeriodicBesselSobolev.mul hs1 ((u i).toLower (by linarith : s - 1 ≤ s))
      (PeriodicBesselSobolev.partialDeriv i s (v j))
  have hproj (u v w : Fin 3 → PeriodicBesselSobolev 3 L s) (hw : isSpectralDivFree w) :
      periodicConvectTrilinear hs u v w =
        ∑ j : Fin 3, ⟪(adv u v j).toLower (by linarith : (0 : ℝ) ≤ s - 1),
          (w j).toLower (by linarith : (0 : ℝ) ≤ s)⟫_ℝ := by
    rw [periodicConvectTrilinear_def]
    have hcomm (j : Fin 3) : (periodicConvect hs u v j).toLower (by linarith : (0 : ℝ) ≤ s - 1) =
        periodicLerayProj L 0
          (fun m ↦ (adv u v m).toLower (by linarith : (0 : ℝ) ≤ s - 1)) j := by
      ext k <;> simp only [periodicConvect_def, periodicLerayProj_cosCoeff,
        periodicLerayProj_sinCoeff, toLower_cosCoeff, toLower_sinCoeff] <;> rfl
    simp_rw [hcomm]; exact inner_periodicLerayProj_eq_of_isSpectralDivFree _ (hw.toLower _)
  rw [hproj a b c hc, hproj a c b hb, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hlow (v : Fin 3 → PeriodicBesselSobolev 3 L s) :
      (adv a v j).toLower (by linarith : (0 : ℝ) ≤ s - 1) =
      ∑ i : Fin 3, (PeriodicBesselSobolev.mul hs1 ((a i).toLower (by linarith : s - 1 ≤ s))
        (PeriodicBesselSobolev.partialDeriv i s (v j))).toLower
        (by linarith : (0 : ℝ) ≤ s - 1) := by ext k <;> simp [adv]
  rw [hlow b, hlow c, sum_inner, sum_inner, ← Finset.sum_add_distrib]
  exact scalar_convect_skew_sum hs ha (b j) (c j)
/-- Energy-conservation identity for the 3D convective trilinear form: whenever $a, b \in
H^s_{\mathrm{per}}([0, L]^3)^3$ ($s > 5 / 2$) are spectrally divergence-free,
`periodicConvectTrilinear hs a b b = 0`. -/
theorem periodicConvectTrilinear_self_eq_zero {L s : ℝ} [Fact (0 < L)] (hs : (5 : ℝ) / 2 < s)
    {a b : Fin 3 → PeriodicBesselSobolev 3 L s}
    (ha : isSpectralDivFree a) (hb : isSpectralDivFree b) :
    periodicConvectTrilinear hs a b b = 0 := by
  have h := periodicConvectTrilinear_add_swap_eq_zero hs ha hb hb; linarith

private def unitModeCos (L s : ℝ) : PeriodicBesselSobolev 3 L s where
  cosCoeff k := if k = ![1, 0, 0] ∨ k = ![-1, 0, 0] then 1 else 0
  sinCoeff _ := 0
  mem := by
    rw [memPeriodicBesselSobolev_iff]
    refine ⟨fun k ↦ ?_, fun _ ↦ neg_zero.symm,
      summable_of_ne_finset_zero (s := {![1, 0, 0], ![-1, 0, 0]}) fun k hk ↦ ?_⟩
    · have h1 : (![-1, 0, 0] : Fin 3 → ℤ) = -![1, 0, 0] := by decide
      simp only [show (-k = ![1, 0, 0] ∨ -k = ![-1, 0, 0]) ↔ (k = ![1, 0, 0] ∨ k = ![-1, 0, 0]) by
        rw [h1, neg_eq_iff_eq_neg, neg_inj, or_comm]]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [hk.1, hk.2]
private def unitModeSin (L s : ℝ) : PeriodicBesselSobolev 3 L s where
  cosCoeff _ := 0
  sinCoeff k := if k = ![1, 0, 0] then 1 else if k = ![-1, 0, 0] then -1 else 0
  mem := by
    rw [memPeriodicBesselSobolev_iff]
    have h1neg : (-![1, 0, 0] : Fin 3 → ℤ) = ![-1, 0, 0] := by decide
    have h2neg : (-![-1, 0, 0] : Fin 3 → ℤ) = ![1, 0, 0] := by decide
    have hne : (![1, 0, 0] : Fin 3 → ℤ) ≠ ![-1, 0, 0] := by decide
    refine ⟨fun _ ↦ rfl, fun k ↦ ?_,
      summable_of_ne_finset_zero (s := {![1, 0, 0], ![-1, 0, 0]}) fun k hk ↦ ?_⟩
    · by_cases h1 : k = ![1, 0, 0]
      · subst h1; simp only [h1neg, ↓reduceIte, hne.symm]
      · by_cases h2 : k = ![-1, 0, 0]
        · subst h2; simp only [h2neg, ↓reduceIte, h1]; norm_num
        · have hn1 : -k ≠ ![1, 0, 0] := fun h ↦ h2 (by rw [← neg_neg k, h]; decide)
          have hn2 : -k ≠ ![-1, 0, 0] := fun h ↦ h1 (by rw [← neg_neg k, h]; decide)
          simp [h1, h2, hn1, hn2]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [hk.1, hk.2]

/-- Concrete nontrivial 3D spectrally divergence-free trigonometric velocity mode
$(0, \cos(2\pi x_1 / L), -\sin(2\pi x_1 / L))$ in $H^s_{\mathrm{per}}([0, L]^3)^3$. -/
def divFreeModeThree (L s : ℝ) : Fin 3 → PeriodicBesselSobolev 3 L s
  | 0 => 0
  | 1 => unitModeCos L s
  | 2 => unitModeSin L s
/-- `divFreeModeThree L s` is spectrally divergence-free for all `L, s : ℝ`. -/
theorem isSpectralDivFree_divFreeModeThree (L s : ℝ) :
    isSpectralDivFree (divFreeModeThree L s) := fun k ↦ by
  refine ⟨?_, ?_⟩
  · simp only [Fin.sum_univ_three, divFreeModeThree, zero_cosCoeff, mul_zero, zero_add]
    change (k 1 : ℝ) * (if k = ![1, 0, 0] ∨ k = ![-1, 0, 0] then 1 else 0) + (k 2 : ℝ) * 0 = 0
    simp only [mul_zero, add_zero, mul_ite, mul_one]; split_ifs with hk
    · rcases hk with rfl | rfl <;> norm_num
    · rfl
  · simp only [Fin.sum_univ_three, divFreeModeThree, zero_sinCoeff, mul_zero, zero_add]
    change (k 1 : ℝ) * 0 +
      (k 2 : ℝ) * (if k = ![1, 0, 0] then 1 else if k = ![-1, 0, 0] then -1 else 0) = 0
    simp only [mul_zero, zero_add]; split_ifs with h1 h2 <;> simp_all
/-- `divFreeModeThree L s` is nonzero. -/
theorem divFreeModeThree_ne_zero (L s : ℝ) : divFreeModeThree L s ≠ 0 := fun h ↦ by
  have hc := congrArg (fun v : Fin 3 → PeriodicBesselSobolev 3 L s ↦ (v 1).cosCoeff ![1, 0, 0]) h
  simp [divFreeModeThree, unitModeCos] at hc
/-- `divFreeModeThree L s` has strictly positive norm whenever `0 < L`. -/
theorem norm_divFreeModeThree_pos (L s : ℝ) [Fact (0 < L)] : 0 < ‖divFreeModeThree L s‖ :=
  norm_pos_iff.2 (divFreeModeThree_ne_zero L s)
end PeriodicConvect
end UnitAddTorus
