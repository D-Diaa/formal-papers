module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Advection
public import PaperLib.Analysis.Sobolev.PeriodicBox.LittlewoodPaley

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Lp.DiscreteConvolution

/-!
# Littlewood–Paley and Fractional-Gradient Commutators on Periodic Boxes

This module defines Littlewood–Paley and fractional-gradient commutator operators and proves
exact Fourier commutator compatibility identities on periodic box Sobolev spaces
`PeriodicBoxSobolev L s`:

1. **Dyadic annulus localization and `H⁰` convolution multipliers**: `InDyadicAnnulus` captures
   spectral support inside `2^(i - 1) * φ.rIn < ‖freqVec L k‖ < 2^i * φ.rOut` (automatically
   satisfied by `lpBlock` and implying `IsZeroMean`), `coeffConv` defines Fourier discrete
   convolution, `convProdL2` realizes pointwise multiplication by an `ℓ¹`-Fourier field on `H⁰`
   (with the `ℓ¹`–`L²` bound `norm_convProdL2_le` and compatibility with
   `inclusion _ (mul hr _ _)` and `mulByBounded _ (eval _)`), and `lpBlockLift` lifts `lpBlock`
   to arbitrary regularity.
2. **Fourier commutator pairings and operator compatibility**: `fracPartialCommInner` and
   `lpBlockCommInner` represent `⟨[Λ^{-s} ∂_ℓ, f₁] f₂, f₃⟩₀` and `⟨[Λ^σ Δ_i, f₁] f₂, f₃⟩₀`,
   with exact equality theorems connecting them to `partialDeriv`, `fracLaplacianL2`, `lpBlock`,
   `mul`, `mulByBounded`, and `perpGradAdvect`.

## Main declarations

* Annulus localization & convolution product: `PeriodicBox.InDyadicAnnulus`,
  `PeriodicBox.InDyadicAnnulus.lpBlock`, `PeriodicBox.InDyadicAnnulus.isZeroMean`,
  `PeriodicBox.coeffConv`, `PeriodicBox.convProdL2`, `PeriodicBox.norm_convProdL2_le`,
  `PeriodicBox.convProdL2_eq_inclusion_mul`, `PeriodicBox.mulByBounded_eval_eq_convProdL2`,
  `PeriodicBox.lpBlockLift`.
* Operator commutators & compatibility: `PeriodicBox.fracPartialCommMult`,
  `PeriodicBox.fracPartialCommInner`, `PeriodicBox.fracPartialCommInner_eq_inner`,
  `PeriodicBox.fracPartialCommInner_eq_inner_mul`,
  `PeriodicBox.fracPartialCommInner_eq_inner_mulByBounded`,
  `PeriodicBox.fracPartialCommInner_eq_inner_lpBlock`, `PeriodicBox.lpBlockCommMult`,
  `PeriodicBox.lpBlockCommInner`, `PeriodicBox.lpBlockCommInner_eq_inner_convProdL2`,
  `PeriodicBox.lpBlockCommInner_eq_inner`, `PeriodicBox.lpBlockCommInner_zero_eq_inner`,
  `PeriodicBox.inner_lpBlock_perpGradAdvect_sub_eq`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology PaperLib.PeriodicBox
open scoped ENNReal InnerProductSpace DiscreteConvolution

namespace PeriodicBox

/-! ### Private Foundation Helpers -/

private theorem norm_coeff_le_inv_sqrt_vol {d : ℕ} {L : Fin d → ℝ}
    (v : PeriodicBoxSobolev L 0) (k : Fin d → ℤ) :
    ‖v.coeff k‖ ≤ (Real.sqrt (boxVol L))⁻¹ * ‖v‖ := by
  rw [le_inv_mul_iff₀ (Real.sqrt_pos.2 (boxVol_pos L))]
  simpa only [normWeight_def, sobolevWeight_zero_left, mul_one] using norm_coeff_le v k

private theorem freqVec_sub_comm {d : ℕ} (L : Fin d → ℝ) (k m : Fin d → ℤ) :
    freqVec L (k - m) = freqVec L k - freqVec L m := by
  rw [sub_eq_add_neg, freqVec_add, freqVec_neg, sub_eq_add_neg]

private theorem abs_freq_le_norm_freqVec {d : ℕ} (L : Fin d → ℝ) (k : Fin d → ℤ)
    (ℓ : Fin d) : |freq L k ℓ| ≤ ‖freqVec L k‖ := by
  simpa only [freqVec_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (freqVec L k) ℓ

private theorem abs_fracLaplacianWeight_le_sobolev {d : ℕ} (L : Fin d → ℝ) (σ : ℝ)
    (k : Fin d → ℤ) :
    |fracLaplacianWeight L σ k| ≤ fracLaplacianConst L σ * sobolevWeight L σ k := by
  have h := normWeight_mul_abs_fracLaplacianWeight_le L σ σ k
  rw [sub_self, normWeight_def, sobolevWeight_zero_left, mul_one, normWeight_def] at h
  exact le_of_mul_le_mul_left (by linarith) (Real.sqrt_pos.2 (boxVol_pos L))

private theorem fracLaplacianWeight_eq_norm_rpow {d : ℕ} (L : Fin d → ℝ) (σ : ℝ)
    {k : Fin d → ℤ} (hk : k ≠ 0) : fracLaplacianWeight L σ k = ‖freqVec L k‖ ^ σ := by
  rw [fracLaplacianWeight_of_ne_zero L σ hk, ← norm_freqVec_sq L k,
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
  congr 1; push_cast; ring

private theorem fracLaplacianWeight_le_sobolevWeight_of_nonneg {d : ℕ} (L : Fin d → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (k : Fin d → ℤ) : fracLaplacianWeight L t k ≤ sobolevWeight L t k := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [fracLaplacianWeight_of_ne_zero L t hk, sobolevWeight_def]
    exact Real.rpow_le_rpow (freqSq_nonneg L k) (le_add_of_nonneg_left zero_le_one) (by linarith)

private theorem enorm_conj_eq (z : ℂ) : ‖starRingEnd ℂ z‖ₑ = ‖z‖ₑ := by
  rw [← ofReal_norm, Complex.norm_conj, ofReal_norm]

private theorem enorm_ofReal_eq (x : ℝ) : ‖(x : ℂ)‖ₑ = ENNReal.ofReal |x| := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]

private theorem enorm_I_mul_ofReal (x : ℝ) : ‖Complex.I * (x : ℂ)‖ₑ = ENNReal.ofReal |x| := by
  rw [← ofReal_norm, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

private theorem ofReal_fracLaplacianWeight_zero_mul_lp {d : ℕ} (L : Fin d → ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (i : ℤ) (k : Fin d → ℤ) :
    (fracLaplacianWeight L 0 k : ℂ) * (φ.littlewoodPaley i (freqVec L k) : ℂ) =
      (φ.littlewoodPaley i (freqVec L k) : ℂ) := by
  rw [← Complex.ofReal_mul]
  by_cases hk : k = 0
  · subst hk; simp [ContDiffBump.littlewoodPaley_apply]
  · rw [fracLaplacianWeight_zero_left_of_ne_zero L hk, one_mul]

private theorem abs_littlewoodPaley_le_one_comm {d : ℕ}
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (i : ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) : |φ.littlewoodPaley i ξ| ≤ 1 := by
  rw [ContDiffBump.littlewoodPaley_apply]
  have h1 := φ.nonneg (x := ((2 : ℝ) ^ i)⁻¹ • ξ)
  have h2 := φ.le_one (x := ((2 : ℝ) ^ i)⁻¹ • ξ)
  have h3 := φ.nonneg (x := ((2 : ℝ) ^ (i - 1))⁻¹ • ξ)
  have h4 := φ.le_one (x := ((2 : ℝ) ^ (i - 1))⁻¹ • ξ)
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

private theorem boxVol_mul_tsum_sq_enorm_eq_sq {d : ℕ} {L : Fin d → ℝ}
    (u : PeriodicBoxSobolev L 0) :
    ENNReal.ofReal (boxVol L) * ∑' k : Fin d → ℤ, ‖u.coeff k‖ₑ ^ 2 = ENNReal.ofReal (‖u‖ ^ 2) := by
  have hsum : HasSum (fun k ↦ boxVol L * ‖u.coeff k‖ ^ 2) (‖u‖ ^ 2) := by
    convert hasSum_norm_sq u using 2 with k; rw [Real.rpow_zero, mul_one]
  rw [← hsum.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (boxVol_pos L).le (sq_nonneg _))
      hsum.summable, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun k ↦ by
    rw [ENNReal.ofReal_mul (boxVol_pos L).le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem boxVol_mul_tsum_sq_enorm_eq {d : ℕ} {L : Fin d → ℝ}
    (u : PeriodicBoxSobolev L 0) :
    ENNReal.ofReal (boxVol L) ^ (1 / 2 : ℝ) *
        (∑' k : Fin d → ℤ, ‖u.coeff k‖ₑ ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal ‖u‖ := by
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), boxVol_mul_tsum_sq_enorm_eq_sq u,
    ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]

private theorem tsum_enorm_conv_mul_le_l1_l2 {d : ℕ} (A B C : (Fin d → ℤ) → ℝ≥0∞) :
    ∑' p : (Fin d → ℤ) × (Fin d → ℤ), A p.1 * B (p.2 - p.1) * C p.2 ≤
      (∑' u, A u) * (∑' w, B w ^ 2) ^ (1 / 2 : ℝ) * (∑' v, C v ^ 2) ^ (1 / 2 : ℝ) := by
  calc
    ∑' p : (Fin d → ℤ) × (Fin d → ℤ), A p.1 * B (p.2 - p.1) * C p.2
        = ∑' v : Fin d → ℤ, ∑' u : Fin d → ℤ, A u * B (v - u) * C v := by
          rw [CompleteLattice.summable.tsum_prod' (fun _ ↦ CompleteLattice.summable),
            _root_.tsum_comm]
    _ = ∑' v, (B ⋆ᵣ₊ A) v * C v := tsum_congr fun v ↦ by
          rw [ENNReal.tsum_mul_right, DiscreteConvolution.addRingConvolution_eq_tsum_sub]
          congr 1; exact tsum_congr fun u ↦ _root_.mul_comm _ _
    _ ≤ (∑' v, (B ⋆ᵣ₊ A) v ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          (∑' v, C v ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.inner_le_Lp_mul_Lq_tsum _ _ Real.HolderConjugate.two_two
    _ ≤ ((∑' u, A u) ^ 2 * ∑' w, B w ^ 2) ^ (1 / 2 : ℝ) * (∑' v, C v ^ 2) ^ (1 / 2 : ℝ) := by
          simp_rw [ENNReal.rpow_two]
          gcongr; exact DiscreteConvolution.tsum_addRingConvolution_sq_le B A
    _ = (∑' u, A u) * (∑' w, B w ^ 2) ^ (1 / 2 : ℝ) * (∑' v, C v ^ 2) ^ (1 / 2 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast _ 2,
            ← ENNReal.rpow_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
            ENNReal.rpow_one]

private theorem tsum_enorm_conv_mul_le_l2_l1 {d : ℕ} (A B C : (Fin d → ℤ) → ℝ≥0∞) :
    ∑' p : (Fin d → ℤ) × (Fin d → ℤ), A p.1 * B (p.2 - p.1) * C p.2 ≤
      (∑' w, B w) * (∑' u, A u ^ 2) ^ (1 / 2 : ℝ) * (∑' v, C v ^ 2) ^ (1 / 2 : ℝ) := by
  let e : (Fin d → ℤ) × (Fin d → ℤ) ≃ (Fin d → ℤ) × (Fin d → ℤ) :=
    { toFun := fun p ↦ (p.2 - p.1, p.2), invFun := fun p ↦ (p.2 - p.1, p.2)
      left_inv := fun ⟨u, v⟩ ↦ by ext <;> simp, right_inv := fun ⟨w, v⟩ ↦ by ext <;> simp }
  calc
    ∑' p : (Fin d → ℤ) × (Fin d → ℤ), A p.1 * B (p.2 - p.1) * C p.2 =
        ∑' p : (Fin d → ℤ) × (Fin d → ℤ), B p.1 * A (p.2 - p.1) * C p.2 := by
      rw [← e.tsum_eq]
      exact tsum_congr fun ⟨w, v⟩ ↦ by simp only [e, Equiv.coe_fn_mk, sub_sub_cancel]; ring
    _ ≤ _ := tsum_enorm_conv_mul_le_l1_l2 B A C

private theorem tsum_enorm_sobolevWeight_mul_lt_top {d : ℕ} {L : Fin d → ℝ} {t r : ℝ}
    (htr : t ≤ r) (u : PeriodicBoxSobolev L r) :
    (∑' k : Fin d → ℤ, (ENNReal.ofReal (sobolevWeight L t k) * ‖u.coeff k‖ₑ) ^ 2) < ⊤ := by
  have hsum : HasSum (fun k ↦ (normWeight L r k * ‖u.coeff k‖) ^ 2) (‖u‖ ^ 2) := by
    convert hasSum_norm_sq u using 2 with k; rw [mul_pow, normWeight_sq]
  have hsum' := hsum.mul_left (boxVol L)⁻¹
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := (boxVol L)⁻¹ * ‖u‖ ^ 2))
  rw [← hsum'.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun _ ↦ mul_nonneg (inv_nonneg.2 (boxVol_pos L).le) (sq_nonneg _)) hsum'.summable]
  refine _root_.tsum_le_tsum fun k ↦ ?_
  rw [ENNReal.ofReal_mul (inv_nonneg.2 (boxVol_pos L).le),
    ENNReal.ofReal_pow (mul_nonneg (normWeight_nonneg L r k) (norm_nonneg _)),
    ENNReal.ofReal_mul (normWeight_nonneg L r k), ofReal_norm, normWeight_def,
    ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_pow, mul_pow, mul_pow]
  have hsq : ENNReal.ofReal (Real.sqrt (boxVol L)) ^ 2 = ENNReal.ofReal (boxVol L) := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (boxVol_pos L).le]
  rw [hsq, ← _root_.mul_assoc, ← _root_.mul_assoc (ENNReal.ofReal (boxVol L)⁻¹),
    ← ENNReal.ofReal_mul (inv_nonneg.2 (boxVol_pos L).le),
    inv_mul_cancel₀ (boxVol_pos L).ne', ENNReal.ofReal_one, one_mul]
  gcongr; exact sobolevWeight_le_of_le L htr k

private theorem summable_norm_coeff_enorm_lt_top {d : ℕ} {L : Fin d → ℝ} {r : ℝ}
    (hr : (d : ℝ) / 2 < r) (u : PeriodicBoxSobolev L r) :
    (∑' k : Fin d → ℤ, ‖u.coeff k‖ₑ) < ⊤ := by
  have h : (∑' k : Fin d → ℤ, ‖u.coeff k‖ₑ) = ENNReal.ofReal (∑' k, ‖u.coeff k‖) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (summable_norm_coeff hr u)]
    exact tsum_congr fun k ↦ (ofReal_norm _).symm
  rw [h]; exact ENNReal.ofReal_lt_top

private theorem summable_of_enorm_conv_l1_l2 {d : ℕ}
    {f : (Fin d → ℤ) × (Fin d → ℤ) → ℂ} {A B C : (Fin d → ℤ) → ℝ≥0∞}
    (hA : ∑' u, A u < ⊤) (hB : ∑' w, B w ^ 2 < ⊤) (hC : ∑' v, C v ^ 2 < ⊤)
    (hle : ∀ p : (Fin d → ℤ) × (Fin d → ℤ), ‖f p‖ₑ ≤ A p.1 * B (p.2 - p.1) * C p.2) :
    Summable f := by
  refine Summable.of_norm <| tsum_eNorm_ne_top_iff_summable_norm.1 ?_
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hA.ne
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hB.ne).ne)
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hC.ne).ne)
    ((_root_.tsum_le_tsum hle).trans (tsum_enorm_conv_mul_le_l1_l2 A B C))

private theorem summable_norm_coeff_of_freqVec_mul {d : ℕ} (L : Fin d → ℝ) (hd : 0 < d)
    {c : (Fin d → ℤ) → ℂ} (hc : Summable fun u : Fin d → ℤ ↦ ‖freqVec L u‖ * ‖c u‖) :
    Summable fun u : Fin d → ℤ ↦ ‖c u‖ := by
  have hm : 0 < minFreq L := minFreq_pos L hd
  have h2 : Summable fun u : Fin d → ℤ ↦
      if u = 0 then ‖c 0‖ else (minFreq L)⁻¹ * (‖freqVec L u‖ * ‖c u‖) := by
    refine (hc.mul_left (minFreq L)⁻¹).congr_cofinite ?_
    filter_upwards [eventually_cofinite_ne (0 : Fin d → ℤ)] with u hu; simp [hu]
  refine h2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun u ↦ ?_
  by_cases hu : u = 0
  · subst hu; simp
  · simp only [hu, ↓reduceIte, le_inv_mul_iff₀ hm]
    exact mul_le_mul_of_nonneg_right (minFreq_le_norm_freqVec hu) (norm_nonneg _)

/-! ### 1. Dyadic Annulus Localization, Fourier Convolution, and `H⁰` Multiplier Product -/

section AnnulusAndConv

variable {d : ℕ}

/-- Predicate that every nonzero Fourier mode `k` of `u` lies in the open dyadic annulus
`2^(i - 1) * φ.rIn < ‖freqVec L k‖ < 2^i * φ.rOut`. -/
def InDyadicAnnulus {s : ℝ} (L : Fin d → ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (i : ℤ)
    (u : PeriodicBoxSobolev L s) : Prop :=
  ∀ k : Fin d → ℤ, u.coeff k ≠ 0 →
    (2 : ℝ) ^ (i - 1) * φ.rIn < ‖freqVec L k‖ ∧ ‖freqVec L k‖ < (2 : ℝ) ^ i * φ.rOut

theorem inDyadicAnnulus_def {s : ℝ} (L : Fin d → ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (i : ℤ)
    (u : PeriodicBoxSobolev L s) :
    InDyadicAnnulus L φ i u =
      (∀ k : Fin d → ℤ, u.coeff k ≠ 0 →
        (2 : ℝ) ^ (i - 1) * φ.rIn < ‖freqVec L k‖ ∧ ‖freqVec L k‖ < (2 : ℝ) ^ i * φ.rOut) := by
  rfl

theorem inDyadicAnnulus_iff {s : ℝ} (L : Fin d → ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (i : ℤ)
    (u : PeriodicBoxSobolev L s) :
    InDyadicAnnulus L φ i u ↔
      ∀ k : Fin d → ℤ, u.coeff k ≠ 0 →
        (2 : ℝ) ^ (i - 1) * φ.rIn < ‖freqVec L k‖ ∧ ‖freqVec L k‖ < (2 : ℝ) ^ i * φ.rOut :=
  Iff.rfl

/-- Every Littlewood–Paley dyadic block `lpBlock L s φ i u` is spectrally supported in the
open dyadic annulus `2^(i - 1) * φ.rIn < ‖freqVec L k‖ < 2^i * φ.rOut`. -/
theorem InDyadicAnnulus.lpBlock (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (i : ℤ)
    (u : PeriodicBoxSobolev L s) : InDyadicAnnulus L φ i (lpBlock L s φ i u) := fun k hk ↦ by
  by_contra hnot; exact hk (lpBlock_coeff_eq_zero_of_not_mem_annulus L s φ hnot u)

/-- Every field spectrally supported in a dyadic annulus is zero-mean. -/
theorem InDyadicAnnulus.isZeroMean {s : ℝ} {L : Fin d → ℝ}
    {φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))} {i : ℤ}
    {u : PeriodicBoxSobolev L s} (hu : InDyadicAnnulus L φ i u) : IsZeroMean u := by
  rw [isZeroMean_iff]; by_contra h0
  have h := (hu 0 h0).1; rw [freqVec_zero, norm_zero] at h
  linarith [mul_pos (zpow_pos (two_pos (α := ℝ)) (i - 1)) φ.rIn_pos]

theorem InDyadicAnnulus.inclusion {t s : ℝ} (h : t ≤ s) {L : Fin d → ℝ}
    {φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))} {i : ℤ}
    {u : PeriodicBoxSobolev L s} (hu : InDyadicAnnulus L φ i u) :
    InDyadicAnnulus L φ i (inclusion h u) := fun k hk ↦
  hu k (by simpa only [inclusion_coeff] using hk)

theorem InDyadicAnnulus.fracLaplacian {s : ℝ} (σ : ℝ) {L : Fin d → ℝ}
    {φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))} {i : ℤ}
    {u : PeriodicBoxSobolev L s} (hu : InDyadicAnnulus L φ i u) :
    InDyadicAnnulus L φ i (fracLaplacian L s σ u) := fun k hk ↦
  hu k fun h0 ↦ hk (by simp [h0])

theorem InDyadicAnnulus.fracLaplacianL2 {s : ℝ} (σ : ℝ) (hσ : σ ≤ s) {L : Fin d → ℝ}
    {φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))} {i : ℤ}
    {u : PeriodicBoxSobolev L s} (hu : InDyadicAnnulus L φ i u) :
    InDyadicAnnulus L φ i (fracLaplacianL2 L σ hσ u) := fun k hk ↦
  hu k fun h0 ↦ hk (by simp [h0])

theorem InDyadicAnnulus.partialDeriv {s : ℝ} (ℓ : Fin d) {L : Fin d → ℝ}
    {φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))} {i : ℤ}
    {u : PeriodicBoxSobolev L (s + 1)} (hu : InDyadicAnnulus L φ i u) :
    InDyadicAnnulus L φ i (partialDeriv L ℓ s u) := fun k hk ↦
  hu k fun h0 ↦ hk (by simp [h0])

theorem InDyadicAnnulus.conj {s : ℝ} {L : Fin d → ℝ}
    {φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))} {i : ℤ}
    {u : PeriodicBoxSobolev L s} (hu : InDyadicAnnulus L φ i u) :
    InDyadicAnnulus L φ i (conj u) := fun k hk ↦ by
  simpa only [conj_coeff, freqVec_neg, norm_neg] using hu (-k) fun h0 ↦ hk (by simp [h0])

theorem inDyadicAnnulus_zero {s : ℝ} (L : Fin d → ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (i : ℤ) :
    InDyadicAnnulus L φ i (0 : PeriodicBoxSobolev L s) := fun _ hk ↦ absurd rfl hk

theorem InDyadicAnnulus.add {s : ℝ} {L : Fin d → ℝ}
    {φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))} {i : ℤ}
    {u v : PeriodicBoxSobolev L s} (hu : InDyadicAnnulus L φ i u)
    (hv : InDyadicAnnulus L φ i v) : InDyadicAnnulus L φ i (u + v) := fun k hk ↦ by
  rw [add_coeff] at hk
  by_cases hu0 : u.coeff k = 0
  · rw [hu0, zero_add] at hk; exact hv k hk
  · exact hu k hu0

theorem InDyadicAnnulus.neg {s : ℝ} {L : Fin d → ℝ}
    {φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))} {i : ℤ}
    {u : PeriodicBoxSobolev L s} (hu : InDyadicAnnulus L φ i u) :
    InDyadicAnnulus L φ i (-u) := fun k hk ↦ hu k fun h0 ↦ hk (by simp [h0])

theorem InDyadicAnnulus.sub {s : ℝ} {L : Fin d → ℝ}
    {φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))} {i : ℤ}
    {u v : PeriodicBoxSobolev L s} (hu : InDyadicAnnulus L φ i u)
    (hv : InDyadicAnnulus L φ i v) : InDyadicAnnulus L φ i (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem InDyadicAnnulus.smul {s : ℝ} (c : ℂ) {L : Fin d → ℝ}
    {φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))} {i : ℤ}
    {u : PeriodicBoxSobolev L s} (hu : InDyadicAnnulus L φ i u) :
    InDyadicAnnulus L φ i (c • u) := fun k hk ↦ hu k fun h0 ↦ hk (by simp [h0])

/-- Discrete convolution of Fourier coefficient sequences on `ℤᵈ`:
`coeffConv a b v = ∑' u, a u * b (v - u)`. -/
def coeffConv (a b : (Fin d → ℤ) → ℂ) (v : Fin d → ℤ) : ℂ :=
  ∑' u : Fin d → ℤ, a u * b (v - u)

theorem coeffConv_def (a b : (Fin d → ℤ) → ℂ) :
    coeffConv a b = fun v ↦ ∑' u : Fin d → ℤ, a u * b (v - u) := by rfl

@[simp] theorem coeffConv_apply (a b : (Fin d → ℤ) → ℂ) (v : Fin d → ℤ) :
    coeffConv a b v = ∑' u : Fin d → ℤ, a u * b (v - u) := by rfl

/-- The Fourier coefficients of `mul hs u v` coincide with `coeffConv u.coeff v.coeff`. -/
theorem mul_coeff_eq_coeffConv {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (mul hs u v).coeff k = coeffConv u.coeff v.coeff k := by
  rw [mul_coeff, coeffConv_apply]

private theorem summable_coeff_mul_sub_of_l1 {L : Fin d → ℝ} {u : PeriodicBoxSobolev L 0}
    (hu : Summable fun k ↦ ‖u.coeff k‖) (v : PeriodicBoxSobolev L 0) (k : Fin d → ℤ) :
    Summable fun m ↦ u.coeff m * v.coeff (k - m) :=
  (hu.mul_right ((Real.sqrt (boxVol L))⁻¹ * ‖v‖)).of_norm_bounded fun m ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_coeff_le_inv_sqrt_vol v (k - m)) (norm_nonneg _)

private theorem tsum_sq_conv_enorm_le_l1 (L : Fin d → ℝ) (u : PeriodicBoxSobolev L 0)
    (hu : Summable fun k ↦ ‖u.coeff k‖) (v : PeriodicBoxSobolev L 0) :
    ∑' k : Fin d → ℤ, (ENNReal.ofReal (normWeight L 0 k) *
        ‖coeffConv u.coeff v.coeff k‖ₑ) ^ 2 ≤
      ENNReal.ofReal (((∑' m : Fin d → ℤ, ‖u.coeff m‖) * ‖v‖) ^ 2) := by
  let α : (Fin d → ℤ) → ℝ≥0∞ := fun m ↦ ‖u.coeff m‖ₑ
  let β : (Fin d → ℤ) → ℝ≥0∞ := fun m ↦ ‖v.coeff m‖ₑ
  have hpt (k : Fin d → ℤ) : ‖coeffConv u.coeff v.coeff k‖ₑ ≤ (β ⋆ᵣ₊ α) k := by
    rw [coeffConv_apply, DiscreteConvolution.addRingConvolution_eq_tsum_sub]
    refine eNorm_tsum_le_tsum_eNorm.trans (_root_.tsum_le_tsum fun m ↦ ?_)
    simp only [α, β, eNorm_mul]; rw [_root_.mul_comm]
  have hα : ∑' m, α m = ENNReal.ofReal (∑' m, ‖u.coeff m‖) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hu]
    exact tsum_congr fun m ↦ (ofReal_norm _).symm
  calc
    ∑' k, (ENNReal.ofReal (normWeight L 0 k) * ‖coeffConv u.coeff v.coeff k‖ₑ) ^ 2
        = ENNReal.ofReal (boxVol L) * ∑' k, ‖coeffConv u.coeff v.coeff k‖ₑ ^ 2 := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun k ↦ by
            rw [mul_pow, ← ENNReal.ofReal_pow (normWeight_nonneg L 0 k), normWeight_sq,
              Real.rpow_zero, mul_one]
    _ ≤ ENNReal.ofReal (boxVol L) * ∑' k, (β ⋆ᵣ₊ α) k ^ 2 := by gcongr with k; exact hpt k
    _ ≤ ENNReal.ofReal (boxVol L) * ((∑' m, α m) ^ 2 * ∑' m, β m ^ 2) := by
          gcongr; exact DiscreteConvolution.tsum_addRingConvolution_sq_le β α
    _ = (∑' m, α m) ^ 2 * (ENNReal.ofReal (boxVol L) * ∑' m, β m ^ 2) := by ring
    _ = ENNReal.ofReal (∑' m, ‖u.coeff m‖) ^ 2 * ENNReal.ofReal (‖v‖ ^ 2) := by
          rw [hα, boxVol_mul_tsum_sq_enorm_eq_sq v]
    _ = ENNReal.ofReal (((∑' m, ‖u.coeff m‖) * ‖v‖) ^ 2) := by
          rw [← ENNReal.ofReal_pow (tsum_nonneg fun _ ↦ norm_nonneg _),
            ← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring

/-- Multiplication on `PeriodicBoxSobolev L 0` by an `ℓ¹`-Fourier field `u`, defined via
discrete Fourier convolution `coeffConv u.coeff v.coeff`. -/
def convProdL2 (L : Fin d → ℝ) (u : PeriodicBoxSobolev L 0)
    (hu : Summable fun k ↦ ‖u.coeff k‖) (v : PeriodicBoxSobolev L 0) :
    PeriodicBoxSobolev L 0 where
  coeff := coeffConv u.coeff v.coeff
  memℓp := by
    rw [memℓp_gen_iff (by norm_num)]
    have hle : ∑' k, ENNReal.ofReal
        ((normWeight L 0 k * ‖coeffConv u.coeff v.coeff k‖) ^ 2) ≤
        ENNReal.ofReal (((∑' m, ‖u.coeff m‖) * ‖v‖) ^ 2) := by
      refine le_trans (le_of_eq (tsum_congr fun k ↦ ?_)) (tsum_sq_conv_enorm_le_l1 L u hu v)
      rw [ENNReal.ofReal_pow (mul_nonneg (normWeight_nonneg L 0 k) (norm_nonneg _)),
        ENNReal.ofReal_mul (normWeight_nonneg L 0 k), ofReal_norm]
    have hsum := (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)).congr
      fun _ ↦ ENNReal.toReal_ofReal (sq_nonneg _)
    convert hsum using 1
    ext k; simp [ENNReal.toReal_ofNat, Real.norm_of_nonneg (normWeight_nonneg L 0 k)]

theorem convProdL2_def (L : Fin d → ℝ) (u : PeriodicBoxSobolev L 0)
    (hu : Summable fun k ↦ ‖u.coeff k‖) (v : PeriodicBoxSobolev L 0) :
    (convProdL2 L u hu v).coeff = coeffConv u.coeff v.coeff := by rfl

@[simp] theorem convProdL2_coeff (L : Fin d → ℝ) (u : PeriodicBoxSobolev L 0)
    (hu : Summable fun k ↦ ‖u.coeff k‖) (v : PeriodicBoxSobolev L 0) (k : Fin d → ℤ) :
    (convProdL2 L u hu v).coeff k = coeffConv u.coeff v.coeff k := by rfl

/-- `ℓ¹`–`L²` norm bound for `convProdL2`:
`‖convProdL2 L u hu v‖ ≤ (∑' k, ‖u.coeff k‖) * ‖v‖`. -/
theorem norm_convProdL2_le (L : Fin d → ℝ) (u : PeriodicBoxSobolev L 0)
    (hu : Summable fun k ↦ ‖u.coeff k‖) (v : PeriodicBoxSobolev L 0) :
    ‖convProdL2 L u hu v‖ ≤ (∑' k : Fin d → ℤ, ‖u.coeff k‖) * ‖v‖ := by
  have hsum : HasSum (fun k ↦ (normWeight L 0 k * ‖(convProdL2 L u hu v).coeff k‖) ^ 2)
      (‖convProdL2 L u hu v‖ ^ 2) := by
    convert hasSum_norm_sq (convProdL2 L u hu v) using 2 with k; rw [mul_pow, normWeight_sq]
  have hsq : ENNReal.ofReal (‖convProdL2 L u hu v‖ ^ 2) ≤
      ENNReal.ofReal (((∑' m : Fin d → ℤ, ‖u.coeff m‖) * ‖v‖) ^ 2) := by
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum.summable]
    refine le_trans (le_of_eq (tsum_congr fun k ↦ ?_)) (tsum_sq_conv_enorm_le_l1 L u hu v)
    rw [ENNReal.ofReal_pow (mul_nonneg (normWeight_nonneg L 0 k) (norm_nonneg _)),
      ENNReal.ofReal_mul (normWeight_nonneg L 0 k), ofReal_norm, convProdL2_coeff]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg _)) two_ne_zero).1
    ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 hsq)

/-- Compatibility of `convProdL2` with `mul` for supercritical Sobolev fields (`s > d / 2`). -/
theorem convProdL2_eq_inclusion_mul {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : PeriodicBoxSobolev L s) :
    convProdL2 L (inclusion (nonneg_of_div_two_lt hs) u)
        (by simpa only [inclusion_coeff] using summable_norm_coeff hs u)
        (inclusion (nonneg_of_div_two_lt hs) v) =
      inclusion (nonneg_of_div_two_lt hs) (mul hs u v) := by
  ext k; simp [convProdL2_coeff, mul_coeff]

/-- Compatibility of `convProdL2` with physical-space `mulByBounded` by `eval a b w`. -/
theorem mulByBounded_eval_eq_convProdL2 (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (w : PeriodicBoxSobolev (fun j ↦ b j - a j) s)
    (hm : AEStronglyMeasurable (eval a b w) (volume.restrict (boxDomain a b)))
    (hb : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (boxDomain a b), ‖eval a b w x‖ ≤ M)
    (g : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) :
    mulByBounded a b hab (eval a b w) hm hb g =
      convProdL2 (fun j ↦ b j - a j) (inclusion (nonneg_of_div_two_lt hs) w)
        (by simpa only [inclusion_coeff] using summable_norm_coeff hs w) g := by
  let μ := volume.restrict (boxDomain a b)
  have : IsFiniteMeasure μ := isFiniteMeasure_boxDomain hab
  have hg_int : Integrable (toL2 a b hab g : (Fin d → ℝ) → ℂ) μ :=
    (Lp.memLp _).integrable one_le_two
  ext k
  have hmul_ae :
      (fun x ↦ (toL2 a b hab (mulByBounded a b hab (eval a b w) hm hb g) :
          (Fin d → ℝ) → ℂ) x * starRingEnd ℂ (boxChar a b k x)) =ᵐ[μ]
        fun x ↦ eval a b w x * (toL2 a b hab g) x * starRingEnd ℂ (boxChar a b k x) :=
    (toL2_mulByBounded_ae_eq a b hab (eval a b w) hm hb g).mono fun x hx ↦ by
      dsimp only; rw [hx]
  rw [← boxFourierCoeff_toL2 a b hab, boxFourierCoeff_def, integral_congr_ae hmul_ae,
    convProdL2_coeff, coeffConv_apply]
  let F : (Fin d → ℤ) → (Fin d → ℝ) → ℂ := fun m x ↦
    w.coeff m * ((toL2 a b hab g) x * starRingEnd ℂ (boxChar a b (k - m) x))
  have hF_int (m : Fin d → ℤ) : Integrable (F m) μ :=
    (hg_int.mul_bdd (c := 1)
      (Complex.continuous_conj.comp (continuous_boxChar a b (k - m))).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simp)).const_mul _
  have hF_sum : Summable fun m ↦ ∫ x, ‖F m x‖ ∂μ := by
    have hnorm (m : Fin d → ℤ) :
        ∫ x, ‖F m x‖ ∂μ = ‖w.coeff m‖ * ∫ x, ‖(toL2 a b hab g) x‖ ∂μ := by
      simp_rw [F, norm_mul, Complex.norm_conj, norm_boxChar, mul_one, integral_const_mul]
    simp_rw [hnorm]; exact (summable_norm_coeff hs w).mul_right _
  have heq : (fun x ↦ eval a b w x * (toL2 a b hab g) x * starRingEnd ℂ (boxChar a b k x)) =
      fun x ↦ ∑' m, F m x := funext fun x ↦ by
    rw [eval_def, ← tsum_mul_right, ← tsum_mul_right]
    refine tsum_congr fun m ↦ ?_
    have hch : starRingEnd ℂ (boxChar a b (k - m) x) =
        boxChar a b m x * starRingEnd ℂ (boxChar a b k x) := by
      rw [boxChar_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, _root_.mul_comm]
    simp only [F]; rw [hch]; ring
  rw [show (∫ x in boxDomain a b,
      eval a b w x * (toL2 a b hab g) x * starRingEnd ℂ (boxChar a b k x)) =
      ∫ x, (∑' m, F m x) ∂μ from congrArg (fun f ↦ ∫ x, f x ∂μ) heq,
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hmul : (∫ x, F m x ∂μ) =
      w.coeff m * ∫ x, (toL2 a b hab g) x * starRingEnd ℂ (boxChar a b (k - m) x) ∂μ :=
    integral_const_mul _ _
  rw [hmul, mul_left_comm, ← boxFourierCoeff_def, boxFourierCoeff_toL2, inclusion_coeff]

/-- Lift a Littlewood–Paley dyadic block `lpBlock L s φ i u` to arbitrary regularity `s'`
(using finite Fourier support in `modeBox`). -/
def lpBlockLift (L : Fin d → ℝ) (s s' : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (i : ℤ)
    (u : PeriodicBoxSobolev L s) : PeriodicBoxSobolev L s' :=
  let N : ℕ := 2 * Nat.floor (max ((2 : ℝ) ^ i * φ.rOut) 0 * maxLen L / (2 * Real.pi))
  ∑ k ∈ modeBox d N, single L s' k ((lpBlock L s φ i u).coeff k)

theorem lpBlockLift_def (L : Fin d → ℝ) (s s' : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (i : ℤ)
    (u : PeriodicBoxSobolev L s) :
    lpBlockLift L s s' φ i u =
      let N : ℕ := 2 * Nat.floor (max ((2 : ℝ) ^ i * φ.rOut) 0 * maxLen L / (2 * Real.pi))
      ∑ k ∈ modeBox d N, single L s' k ((lpBlock L s φ i u).coeff k) := by rfl

@[simp] theorem lpBlockLift_coeff (L : Fin d → ℝ) (s s' : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (i : ℤ)
    (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (lpBlockLift L s s' φ i u).coeff k = (lpBlock L s φ i u).coeff k := by
  dsimp only [lpBlockLift]; rw [sum_coeff]; simp only [single_coeff]
  by_cases hk : k ∈ modeBox d
      (2 * Nat.floor (max ((2 : ℝ) ^ i * φ.rOut) 0 * maxLen L / (2 * Real.pi)))
  · rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [Ne.symm hm]) (fun h ↦ absurd hk h)]; simp
  · rw [Finset.sum_eq_zero fun m hm ↦ by simp [show k ≠ m from fun h ↦ hk (h ▸ hm)]]
    symm
    by_cases hle : (2 : ℝ) ^ i * φ.rOut ≤ ‖freqVec L k‖
    · exact lpBlock_coeff_eq_zero_of_le_norm L s φ hle u
    · exfalso; apply hk
      have hlt : ‖freqVec L k‖ < (2 : ℝ) ^ i * φ.rOut := lt_of_not_ge hle
      have hκ : 0 ≤ (2 : ℝ) ^ i * φ.rOut := mul_nonneg (zpow_nonneg zero_le_two _) φ.rOut_pos.le
      rw [mem_modeBox]; intro j
      have hj_pos := safeLen_pos (L j)
      have hfj : |freq L k j| ≤ (2 : ℝ) ^ i * φ.rOut :=
        (abs_freq_le_norm_freqVec L k j).trans hlt.le
      rw [freq_def, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos, abs_of_pos hj_pos] at hfj
      have hkj : |(k j : ℝ)| ≤ max ((2 : ℝ) ^ i * φ.rOut) 0 * maxLen L / (2 * Real.pi) := by
        rw [max_eq_left hκ]
        exact (le_div_iff₀' (by positivity)).2 <|
          ((div_le_iff₀ hj_pos).1 hfj).trans (mul_le_mul_of_nonneg_left (le_maxLen L j) hκ)
      have hnat : (k j).natAbs ≤
          Nat.floor (max ((2 : ℝ) ^ i * φ.rOut) 0 * maxLen L / (2 * Real.pi)) :=
        Nat.le_floor (by rwa [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs])
      rw [Nat.mul_div_cancel_left _ two_pos, ← Int.natCast_natAbs]; exact_mod_cast hnat

@[simp] theorem lpBlockLift_same (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (i : ℤ)
    (u : PeriodicBoxSobolev L s) : lpBlockLift L s s φ i u = lpBlock L s φ i u := by ext k; simp

@[simp] theorem inclusion_lpBlockLift (L : Fin d → ℝ) {r s s' : ℝ} (h : r ≤ s')
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (i : ℤ)
    (u : PeriodicBoxSobolev L s) :
    inclusion h (lpBlockLift L s s' φ i u) = lpBlockLift L s r φ i u := by ext k; simp

theorem fracLaplacianL2_lpBlockLift_eq (L : Fin d → ℝ) {s : ℝ} (σ : ℝ) (hσ : σ ≤ s)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (i : ℤ)
    (u : PeriodicBoxSobolev L s) :
    fracLaplacianL2 L σ le_rfl (lpBlockLift L s σ φ i u) =
      fracLaplacianL2 L σ hσ (lpBlock L s φ i u) := by ext k; simp

theorem inDyadicAnnulus_lpBlockLift (L : Fin d → ℝ) (s s' : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (i : ℤ)
    (u : PeriodicBoxSobolev L s) : InDyadicAnnulus L φ i (lpBlockLift L s s' φ i u) :=
  fun k hk ↦ InDyadicAnnulus.lpBlock L s φ i u k (by rwa [lpBlockLift_coeff] at hk)

end AnnulusAndConv

/-! ### 2. Fourier Commutator Pairings and Operator Compatibility -/

section CommutatorDefinitionsAndCompat

/-- Shared Fourier commutator pairing identity: if `lhsOp` has Fourier coefficients
`m v * (f₁ ⋆ f₂)(v) - (f₁ ⋆ (m · f₂))(v)` with absolutely summable terms, then the double sum
with multiplier `m v - m (v - u)` equals `⟪lhsOp, f₃⟫_ℂ`. -/
private theorem fourier_comm_inner_eq {d : ℕ} (L : Fin d → ℝ) (m : (Fin d → ℤ) → ℂ)
    (f₁ f₂ f₃ lhsOp : PeriodicBoxSobolev L 0) (h1 : Summable fun u : Fin d → ℤ ↦ ‖f₁.coeff u‖)
    (hcoeff : ∀ v : Fin d → ℤ, lhsOp.coeff v =
      m v * coeffConv f₁.coeff f₂.coeff v - ∑' u, f₁.coeff u * (m (v - u) * f₂.coeff (v - u)))
    (h2_bd : ∀ v : Fin d → ℤ, Summable fun u ↦ f₁.coeff u * (m (v - u) * f₂.coeff (v - u)))
    (hsum1 : Summable fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦
      starRingEnd ℂ (m p.2 * f₁.coeff p.1 * f₂.coeff (p.2 - p.1)) * f₃.coeff p.2)
    (hsum2 : Summable fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦
      starRingEnd ℂ (m (p.2 - p.1) * f₁.coeff p.1 * f₂.coeff (p.2 - p.1)) * f₃.coeff p.2) :
    (boxVol L : ℂ) * ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
        starRingEnd ℂ ((m p.2 - m (p.2 - p.1)) * f₁.coeff p.1 * f₂.coeff (p.2 - p.1)) *
          f₃.coeff p.2 = ⟪lhsOp, f₃⟫_ℂ := by
  have h1_bd (v : Fin d → ℤ) : Summable fun u ↦ f₁.coeff u * f₂.coeff (v - u) :=
    summable_coeff_mul_sub_of_l1 h1 f₂ v
  have hc (v : Fin d → ℤ) :
      lhsOp.coeff v = ∑' u, (m v - m (v - u)) * f₁.coeff u * f₂.coeff (v - u) := by
    rw [hcoeff v, coeffConv_apply]
    have ht1 : m v * ∑' u, f₁.coeff u * f₂.coeff (v - u) =
        ∑' u, m v * f₁.coeff u * f₂.coeff (v - u) := by
      rw [← (h1_bd v).tsum_mul_left]; exact tsum_congr fun u ↦ by ring
    have hs1 : Summable fun u ↦ m v * f₁.coeff u * f₂.coeff (v - u) := by
      simpa only [_root_.mul_assoc] using (h1_bd v).mul_left (m v)
    have hs2 : Summable fun u ↦ m (v - u) * f₁.coeff u * f₂.coeff (v - u) :=
      (h2_bd v).congr fun u ↦ by ring
    rw [ht1, show (∑' u, f₁.coeff u * (m (v - u) * f₂.coeff (v - u))) =
        ∑' u, m (v - u) * f₁.coeff u * f₂.coeff (v - u) from tsum_congr fun u ↦ by ring,
      ← hs1.tsum_sub hs2]
    exact tsum_congr fun u ↦ by ring
  rw [← (hasSum_inner lhsOp f₃).tsum_eq]
  have hterm (v : Fin d → ℤ) :
      ((boxVol L * (1 + freqSq L v) ^ (0 : ℝ) : ℝ) : ℂ) * starRingEnd ℂ (lhsOp.coeff v) *
          f₃.coeff v =
        (boxVol L : ℂ) * ∑' u,
          starRingEnd ℂ ((m v - m (v - u)) * f₁.coeff u * f₂.coeff (v - u)) * f₃.coeff v := by
    rw [Real.rpow_zero, mul_one, hc v, ← Complex.conjCLE_apply, Complex.conjCLE.map_tsum,
      _root_.mul_assoc, ← tsum_mul_right]
    simp only [Complex.conjCLE_apply]
  rw [tsum_congr hterm, tsum_mul_left]
  congr 1
  have hsum_diff : Summable fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦
      starRingEnd ℂ ((m p.2 - m (p.2 - p.1)) * f₁.coeff p.1 * f₂.coeff (p.2 - p.1)) *
        f₃.coeff p.2 :=
    (hsum1.sub hsum2).congr fun p ↦ by
      rw [_root_.sub_mul, _root_.sub_mul, map_sub, _root_.sub_mul]
  have hsum_swap : Summable fun q : (Fin d → ℤ) × (Fin d → ℤ) ↦
      starRingEnd ℂ ((m q.1 - m (q.1 - q.2)) * f₁.coeff q.2 * f₂.coeff (q.1 - q.2)) *
        f₃.coeff q.1 :=
    (Equiv.prodComm (Fin d → ℤ) (Fin d → ℤ)).summable_iff.2 hsum_diff
  rw [← (Equiv.prodComm (Fin d → ℤ) (Fin d → ℤ)).tsum_eq]
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [← hsum_swap.tsum_prod' fun v ↦ hsum_swap.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2]

/-- Fourier multiplier of the fractional-gradient commutator `[Λ^{-s} ∂_ℓ, f₁] f₂`:
`i (|ξ_v|^{-s} (ξ_v)_ℓ - |ξ_{v-u}|^{-s} (ξ_{v-u})_ℓ)`. -/
def fracPartialCommMult (L : Fin 2 → ℝ) (s : ℝ) (ℓ : Fin 2) (u v : Fin 2 → ℤ) : ℂ :=
  Complex.I *
    ((fracLaplacianWeight L (-s) v * freq L v ℓ -
      fracLaplacianWeight L (-s) (v - u) * freq L (v - u) ℓ : ℝ) : ℂ)

theorem fracPartialCommMult_def (L : Fin 2 → ℝ) (s : ℝ) (ℓ : Fin 2) (u v : Fin 2 → ℤ) :
    fracPartialCommMult L s ℓ u v =
      Complex.I *
        ((fracLaplacianWeight L (-s) v * freq L v ℓ -
          fracLaplacianWeight L (-s) (v - u) * freq L (v - u) ℓ : ℝ) : ℂ) := by rfl

@[simp] theorem fracPartialCommMult_zero_left (L : Fin 2 → ℝ) (s : ℝ) (ℓ : Fin 2)
    (v : Fin 2 → ℤ) : fracPartialCommMult L s ℓ 0 v = 0 := by simp [fracPartialCommMult_def]

/-- Fourier-space inner product pairing for the fractional-gradient commutator
`⟨[Λ^{-s} ∂_ℓ, f₁] f₂, f₃⟩_{H⁰}` on `PeriodicBoxSobolev L 0`. -/
def fracPartialCommInner (L : Fin 2 → ℝ) (s : ℝ) (ℓ : Fin 2)
    (f₁ f₂ f₃ : PeriodicBoxSobolev L 0) : ℂ :=
  (boxVol L : ℂ) * ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ),
    starRingEnd ℂ (fracPartialCommMult L s ℓ p.1 p.2 * f₁.coeff p.1 * f₂.coeff (p.2 - p.1)) *
      f₃.coeff p.2

theorem fracPartialCommInner_def (L : Fin 2 → ℝ) (s : ℝ) (ℓ : Fin 2)
    (f₁ f₂ f₃ : PeriodicBoxSobolev L 0) :
    fracPartialCommInner L s ℓ f₁ f₂ f₃ =
      (boxVol L : ℂ) * ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ),
        starRingEnd ℂ (fracPartialCommMult L s ℓ p.1 p.2 * f₁.coeff p.1 *
          f₂.coeff (p.2 - p.1)) * f₃.coeff p.2 := by rfl

private theorem sobolevWeight_add_le_sum_comm {d : ℕ} (L : Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (k m : Fin d → ℤ) :
    sobolevWeight L t (k + m) ≤ (2 : ℝ) ^ t * (sobolevWeight L t k + sobolevWeight L t m) := by
  have hfreq : freqSq L (k + m) ≤ 2 * freqSq L k + 2 * freqSq L m := by
    rw [freqSq_def, freqSq_def, freqSq_def, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [freq_add]; nlinarith [sq_nonneg (freq L k j - freq L m j)]
  have hmax : 1 + freqSq L (k + m) ≤ 4 * max (1 + freqSq L k) (1 + freqSq L m) := by
    linarith [le_max_left (1 + freqSq L k) (1 + freqSq L m),
      le_max_right (1 + freqSq L k) (1 + freqSq L m), freqSq_nonneg L k, freqSq_nonneg L m]
  have h4 : (4 : ℝ) ^ (t / 2) = (2 : ℝ) ^ t := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    congr 1; ring
  have hk : 0 < 1 + freqSq L k := by linarith [freqSq_nonneg L k]
  calc
    sobolevWeight L t (k + m) ≤ (4 * max (1 + freqSq L k) (1 + freqSq L m)) ^ (t / 2) := by
      rw [sobolevWeight_def]
      exact Real.rpow_le_rpow (by linarith [freqSq_nonneg L (k + m)]) hmax (by linarith)
    _ = (2 : ℝ) ^ t * (max (1 + freqSq L k) (1 + freqSq L m)) ^ (t / 2) := by
      rw [Real.mul_rpow (by norm_num) (le_max_of_le_left hk.le), h4]
    _ ≤ (2 : ℝ) ^ t * (sobolevWeight L t k + sobolevWeight L t m) := by
      gcongr
      rcases le_total (1 + freqSq L k) (1 + freqSq L m) with hkm | hmk
      · rw [max_eq_right hkm, ← sobolevWeight_def]
        exact le_add_of_nonneg_left (sobolevWeight_nonneg L t k)
      · rw [max_eq_left hmk, ← sobolevWeight_def]
        exact le_add_of_nonneg_right (sobolevWeight_nonneg L t m)

private theorem summable_fracPartial_terms (L : Fin 2 → ℝ) {s r : ℝ}
    (hr : ((2 : ℕ) : ℝ) / 2 < r) (hs : 1 - s ≤ r) (ℓ : Fin 2)
    (f₁ f₂ : PeriodicBoxSobolev L r) (f₃ : PeriodicBoxSobolev L 0) :
    let m : (Fin 2 → ℤ) → ℂ := fun k ↦
      Complex.I * ((fracLaplacianWeight L (-s) k * freq L k ℓ : ℝ) : ℂ)
    Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) ↦
      starRingEnd ℂ (m p.2 * f₁.coeff p.1 * f₂.coeff (p.2 - p.1)) * f₃.coeff p.2) ∧
    Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) ↦
      starRingEnd ℂ (m (p.2 - p.1) * f₁.coeff p.1 * f₂.coeff (p.2 - p.1)) * f₃.coeff p.2) := by
  intro m
  set t : ℝ := max (1 - s) 0
  have ht0 : 0 ≤ t := le_max_right _ _
  have htr : t ≤ r := max_le hs (nonneg_of_div_two_lt hr)
  have h1_l1 := summable_norm_coeff_enorm_lt_top hr f₁
  have h2_l1 := summable_norm_coeff_enorm_lt_top hr f₂
  have h3_l2 : ∑' v : Fin 2 → ℤ, ‖f₃.coeff v‖ₑ ^ 2 < ⊤ := by
    simpa only [sobolevWeight_zero_left, ENNReal.ofReal_one, one_mul] using
      tsum_enorm_sobolevWeight_mul_lt_top (le_refl (0 : ℝ)) f₃
  have h1_t := tsum_enorm_sobolevWeight_mul_lt_top htr f₁
  have h2_t := tsum_enorm_sobolevWeight_mul_lt_top htr f₂
  have hw (k : Fin 2 → ℤ) :
      ‖m k‖ₑ ≤ ENNReal.ofReal (fracLaplacianConst L (-s)) *
        ENNReal.ofReal (sobolevWeight L t k) := by
    rw [enorm_I_mul_ofReal, ← ENNReal.ofReal_mul (fracLaplacianConst_nonneg L (-s))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hfreq : |freq L k ℓ| ≤ sobolevWeight L 1 k := by
      have hsq : |freq L k ℓ| ^ 2 ≤ sobolevWeight L 1 k ^ 2 := by
        rw [sq_abs, sobolevWeight_sq, Real.rpow_one, freqSq_def]
        linarith [Finset.single_le_sum (f := fun i ↦ freq L k i ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)]
      exact (pow_le_pow_iff_left₀ (abs_nonneg _) (sobolevWeight_nonneg L 1 k) two_ne_zero).1 hsq
    calc
      |fracLaplacianWeight L (-s) k * freq L k ℓ|
          ≤ (fracLaplacianConst L (-s) * sobolevWeight L (-s) k) * sobolevWeight L 1 k := by
            rw [abs_mul]; exact mul_le_mul (abs_fracLaplacianWeight_le_sobolev L (-s) k) hfreq
              (abs_nonneg _) (mul_nonneg (fracLaplacianConst_nonneg L (-s))
                (sobolevWeight_nonneg L (-s) k))
      _ = fracLaplacianConst L (-s) * sobolevWeight L (1 - s) k := by
            rw [_root_.mul_assoc, ← sobolevWeight_add, show -s + 1 = 1 - s by ring]
      _ ≤ fracLaplacianConst L (-s) * sobolevWeight L t k :=
            mul_le_mul_of_nonneg_left (sobolevWeight_le_of_le L (le_max_left _ _) k)
              (fracLaplacianConst_nonneg L (-s))
  refine ⟨Summable.of_norm (tsum_eNorm_ne_top_iff_summable_norm.1 ?_),
      summable_of_enorm_conv_l1_l2
        (A := fun u ↦ ENNReal.ofReal (fracLaplacianConst L (-s)) * ‖f₁.coeff u‖ₑ)
        (by rw [ENNReal.tsum_mul_left]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1_l1)
        h2_t h3_l2 fun p ↦ ?_⟩
  · let C : ℝ≥0∞ := ENNReal.ofReal (fracLaplacianConst L (-s) * (2 : ℝ) ^ t)
    let A₁ : (Fin 2 → ℤ) → ℝ≥0∞ := fun u ↦
      C * (ENNReal.ofReal (sobolevWeight L t u) * ‖f₁.coeff u‖ₑ)
    let B₁ : (Fin 2 → ℤ) → ℝ≥0∞ := fun w ↦ ‖f₂.coeff w‖ₑ
    let C₀ : (Fin 2 → ℤ) → ℝ≥0∞ := fun v ↦ ‖f₃.coeff v‖ₑ
    let A₂ : (Fin 2 → ℤ) → ℝ≥0∞ := fun u ↦ C * ‖f₁.coeff u‖ₑ
    let B₂ : (Fin 2 → ℤ) → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (sobolevWeight L t w) * ‖f₂.coeff w‖ₑ
    have hT₁ : ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), A₁ p.1 * B₁ (p.2 - p.1) * C₀ p.2 < ⊤ := by
      refine (tsum_enorm_conv_mul_le_l2_l1 A₁ B₁ C₀).trans_lt ?_
      refine ENNReal.mul_lt_top (ENNReal.mul_lt_top h2_l1
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_))
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) h3_l2.ne)
      rw [show (∑' u, A₁ u ^ 2) = C ^ 2 * ∑' u,
          (ENNReal.ofReal (sobolevWeight L t u) * ‖f₁.coeff u‖ₑ) ^ 2 from by
        rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun u ↦ mul_pow _ _ _]
      exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) h1_t).ne
    have hT₂ : ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), A₂ p.1 * B₂ (p.2 - p.1) * C₀ p.2 < ⊤ :=
      (tsum_enorm_conv_mul_le_l1_l2 A₂ B₂ C₀).trans_lt <|
        ENNReal.mul_lt_top (ENNReal.mul_lt_top
          (by rw [ENNReal.tsum_mul_left]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1_l1)
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) h2_t.ne))
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) h3_l2.ne)
    refine ne_top_of_le_ne_top (ENNReal.add_lt_top.2 ⟨hT₁, hT₂⟩).ne ?_
    rw [← (CompleteLattice.summable (f := fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) ↦
      A₁ p.1 * B₁ (p.2 - p.1) * C₀ p.2)).tsum_add CompleteLattice.summable]
    refine _root_.tsum_le_tsum fun p ↦ ?_
    have hsp : sobolevWeight L t p.2 ≤
        (2 : ℝ) ^ t * (sobolevWeight L t p.1 + sobolevWeight L t (p.2 - p.1)) := by
      simpa only [add_sub_cancel] using sobolevWeight_add_le_sum_comm L ht0 p.1 (p.2 - p.1)
    have hspe :
        ENNReal.ofReal (fracLaplacianConst L (-s)) * ENNReal.ofReal (sobolevWeight L t p.2) ≤
          C * ENNReal.ofReal (sobolevWeight L t p.1) +
            C * ENNReal.ofReal (sobolevWeight L t (p.2 - p.1)) := by
      refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hsp) _).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (sobolevWeight_nonneg L t _) (sobolevWeight_nonneg L t _),
        ← _root_.mul_assoc, ← ENNReal.ofReal_mul (fracLaplacianConst_nonneg L (-s))]
      simp only [C]; ring
    rw [eNorm_mul, enorm_conj_eq, eNorm_mul, eNorm_mul]
    calc
      ‖m p.2‖ₑ * ‖f₁.coeff p.1‖ₑ * ‖f₂.coeff (p.2 - p.1)‖ₑ * ‖f₃.coeff p.2‖ₑ
          ≤ (C * ENNReal.ofReal (sobolevWeight L t p.1) +
              C * ENNReal.ofReal (sobolevWeight L t (p.2 - p.1))) *
              ‖f₁.coeff p.1‖ₑ * ‖f₂.coeff (p.2 - p.1)‖ₑ * ‖f₃.coeff p.2‖ₑ := by
            gcongr; exact (hw p.2).trans hspe
      _ = A₁ p.1 * B₁ (p.2 - p.1) * C₀ p.2 + A₂ p.1 * B₂ (p.2 - p.1) * C₀ p.2 := by
            dsimp only [A₁, B₁, A₂, B₂, C₀]; ring
  · rw [eNorm_mul, enorm_conj_eq, eNorm_mul, eNorm_mul]
    calc
      ‖m (p.2 - p.1)‖ₑ * ‖f₁.coeff p.1‖ₑ * ‖f₂.coeff (p.2 - p.1)‖ₑ * ‖f₃.coeff p.2‖ₑ
          ≤ (ENNReal.ofReal (fracLaplacianConst L (-s)) *
              ENNReal.ofReal (sobolevWeight L t (p.2 - p.1))) *
              ‖f₁.coeff p.1‖ₑ * ‖f₂.coeff (p.2 - p.1)‖ₑ * ‖f₃.coeff p.2‖ₑ := by
            gcongr; exact hw (p.2 - p.1)
      _ = _ := by ring

/-- **Operator compatibility for `fracPartialCommInner`**: for `f₁, f₂ : PeriodicBoxSobolev L r`
with `1 < r` and `1 - s ≤ r`, and any `f₃ : PeriodicBoxSobolev L 0`, `fracPartialCommInner`
agrees with the `H⁰` inner product of the commutator `[Λ^{-s} ∂_ℓ, f₁] f₂` against `f₃`. -/
theorem fracPartialCommInner_eq_inner (L : Fin 2 → ℝ) {s r : ℝ}
    (hr : ((2 : ℕ) : ℝ) / 2 < r) (hs : 1 - s ≤ r) (ℓ : Fin 2)
    (f₁ f₂ : PeriodicBoxSobolev L r) (f₃ : PeriodicBoxSobolev L 0) :
    fracPartialCommInner L s ℓ (inclusion (nonneg_of_div_two_lt hr) f₁)
        (inclusion (nonneg_of_div_two_lt hr) f₂) f₃ =
      ⟪fracLaplacianL2 L (-s) (by linarith)
            (partialDeriv L ℓ (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) (mul hr f₁ f₂))) -
          convProdL2 L (inclusion (nonneg_of_div_two_lt hr) f₁)
            (by simpa only [inclusion_coeff] using summable_norm_coeff hr f₁)
            (fracLaplacianL2 L (-s) (by linarith)
              (partialDeriv L ℓ (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) f₂))), f₃⟫_ℂ := by
  obtain ⟨hsum1, hsum2⟩ := summable_fracPartial_terms L hr hs ℓ f₁ f₂ f₃
  have h0 := nonneg_of_div_two_lt hr
  have h1 : Summable fun u ↦ ‖(inclusion h0 f₁).coeff u‖ := by
    simpa only [inclusion_coeff] using summable_norm_coeff hr f₁
  let m : (Fin 2 → ℤ) → ℂ := fun k ↦
    Complex.I * ((fracLaplacianWeight L (-s) k * freq L k ℓ : ℝ) : ℂ)
  rw [fracPartialCommInner_def, show (∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ),
      starRingEnd ℂ (fracPartialCommMult L s ℓ p.1 p.2 * (inclusion h0 f₁).coeff p.1 *
        (inclusion h0 f₂).coeff (p.2 - p.1)) * f₃.coeff p.2) =
      ∑' p, starRingEnd ℂ ((m p.2 - m (p.2 - p.1)) * (inclusion h0 f₁).coeff p.1 *
        (inclusion h0 f₂).coeff (p.2 - p.1)) * f₃.coeff p.2 from
      tsum_congr fun p ↦ by
        rw [fracPartialCommMult_def]; dsimp only [m]
        rw [Complex.ofReal_sub, _root_.mul_sub]]
  refine fourier_comm_inner_eq L m (inclusion h0 f₁) (inclusion h0 f₂) f₃ _ h1 (fun v ↦ ?_)
    (fun v ↦ ?_) (by simpa only [inclusion_coeff] using hsum1)
    (by simpa only [inclusion_coeff] using hsum2)
  · rw [sub_coeff, fracLaplacianL2_coeff, partialDeriv_coeff, inclusion_coeff, mul_coeff,
      convProdL2_coeff, coeffConv_apply, coeffConv_apply]
    simp_rw [inclusion_coeff, fracLaplacianL2_coeff, partialDeriv_coeff, inclusion_coeff]
    dsimp only [m]; congr 1
    · push_cast; ring
    · exact tsum_congr fun u ↦ by push_cast; ring
  · refine (summable_coeff_mul_sub_of_l1 h1
      (fracLaplacianL2 L (-s) (by linarith)
        (partialDeriv L ℓ (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) f₂))) v).congr
      fun u ↦ ?_
    simp only [fracLaplacianL2_coeff, partialDeriv_coeff, inclusion_coeff]; dsimp only [m]
    push_cast; ring

/-- Pure Sobolev-algebra `mul` compatibility for `fracPartialCommInner` when `2 < r` and
`0 ≤ s`. -/
theorem fracPartialCommInner_eq_inner_mul (L : Fin 2 → ℝ) {s r : ℝ} (hs : 0 ≤ s) (hr : 2 < r)
    (ℓ : Fin 2) (f₁ f₂ : PeriodicBoxSobolev L r) (f₃ : PeriodicBoxSobolev L 0) :
    fracPartialCommInner L s ℓ (inclusion (by linarith) f₁) (inclusion (by linarith) f₂) f₃ =
      ⟪fracLaplacianL2 L (-s) (by linarith)
            (partialDeriv L ℓ (r - 1)
              (inclusion (by linarith : r - 1 + 1 ≤ r) (mul (by norm_num; linarith) f₁ f₂))) -
          inclusion (by linarith : (0 : ℝ) ≤ r - 1)
            (mul (by norm_num; linarith : ((2 : ℕ) : ℝ) / 2 < r - 1)
              (inclusion (by linarith : r - 1 ≤ r) f₁)
              (inclusion (by linarith : r - 1 ≤ r - 1 - (-s))
                (fracLaplacian L (r - 1) (-s)
                  (partialDeriv L ℓ (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) f₂))))),
        f₃⟫_ℂ := by
  rw [fracPartialCommInner_eq_inner L (by norm_num; linarith) (by linarith) ℓ f₁ f₂ f₃]
  congr 2; ext k
  simp [convProdL2_coeff, coeffConv_apply, mul_coeff, inclusion_coeff, fracLaplacianL2_coeff,
    fracLaplacian_coeff]

/-- Physical-space `mulByBounded` compatibility for `fracPartialCommInner`. -/
theorem fracPartialCommInner_eq_inner_mulByBounded (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    {s r : ℝ} (hr : ((2 : ℕ) : ℝ) / 2 < r) (hs : 1 - s ≤ r) (ℓ : Fin 2)
    (f₁ f₂ : PeriodicBoxSobolev (fun j ↦ b j - a j) r)
    (hm : AEStronglyMeasurable (eval a b f₁) (volume.restrict (boxDomain a b)))
    (hb : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (boxDomain a b), ‖eval a b f₁ x‖ ≤ M)
    (f₃ : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) :
    fracPartialCommInner (fun j ↦ b j - a j) s ℓ (inclusion (nonneg_of_div_two_lt hr) f₁)
        (inclusion (nonneg_of_div_two_lt hr) f₂) f₃ =
      ⟪fracLaplacianL2 (fun j ↦ b j - a j) (-s) (by linarith)
            (partialDeriv (fun j ↦ b j - a j) ℓ (r - 1)
              (inclusion (by linarith : r - 1 + 1 ≤ r) (mul hr f₁ f₂))) -
          mulByBounded a b hab (eval a b f₁) hm hb
            (fracLaplacianL2 (fun j ↦ b j - a j) (-s) (by linarith)
              (partialDeriv (fun j ↦ b j - a j) ℓ (r - 1)
                (inclusion (by linarith : r - 1 + 1 ≤ r) f₂))), f₃⟫_ℂ := by
  rw [fracPartialCommInner_eq_inner _ hr hs ℓ f₁ f₂ f₃, mulByBounded_eval_eq_convProdL2 a b hab hr]

/-- Specialization of `fracPartialCommInner_eq_inner` when the second factor is an arbitrary
`H⁰` dyadic block `lpBlock L 0 φ i g`. -/
theorem fracPartialCommInner_eq_inner_lpBlock (L : Fin 2 → ℝ) {s r : ℝ}
    (hr : ((2 : ℕ) : ℝ) / 2 < r) (hs : 1 - s ≤ r) (ℓ : Fin 2)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) (i : ℤ)
    (f₁ : PeriodicBoxSobolev L r) (g f₃ : PeriodicBoxSobolev L 0) :
    fracPartialCommInner L s ℓ (inclusion (nonneg_of_div_two_lt hr) f₁)
        (lpBlock L 0 φ i g) f₃ =
      ⟪fracLaplacianL2 L (-s) (by linarith)
            (partialDeriv L ℓ (r - 1)
              (inclusion (by linarith : r - 1 + 1 ≤ r) (mul hr f₁ (lpBlockLift L 0 r φ i g)))) -
          convProdL2 L (inclusion (nonneg_of_div_two_lt hr) f₁)
            (by simpa only [inclusion_coeff] using summable_norm_coeff hr f₁)
            (fracLaplacianL2 L (-s) (by linarith)
              (partialDeriv L ℓ (r - 1)
                (inclusion (by linarith : r - 1 + 1 ≤ r) (lpBlockLift L 0 r φ i g)))), f₃⟫_ℂ := by
  simpa only [inclusion_lpBlockLift, lpBlockLift_same] using
    fracPartialCommInner_eq_inner L hr hs ℓ f₁ (lpBlockLift L 0 r φ i g) f₃

/-- Fourier multiplier of the dyadic-block commutator `[Λ^σ Δ_i, f₁] f₂`:
`fracLaplacianWeight L σ v * φ.littlewoodPaley i (freqVec L v) -`
`fracLaplacianWeight L σ (v - u) * φ.littlewoodPaley i (freqVec L (v - u))`. -/
def lpBlockCommMult {d : ℕ} (L : Fin d → ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (σ : ℝ) (i : ℤ)
    (u v : Fin d → ℤ) : ℝ :=
  fracLaplacianWeight L σ v * φ.littlewoodPaley i (freqVec L v) -
    fracLaplacianWeight L σ (v - u) * φ.littlewoodPaley i (freqVec L (v - u))

theorem lpBlockCommMult_def {d : ℕ} (L : Fin d → ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (σ : ℝ) (i : ℤ)
    (u v : Fin d → ℤ) :
    lpBlockCommMult L φ σ i u v =
      fracLaplacianWeight L σ v * φ.littlewoodPaley i (freqVec L v) -
        fracLaplacianWeight L σ (v - u) * φ.littlewoodPaley i (freqVec L (v - u)) := by rfl

@[simp] theorem lpBlockCommMult_zero_left {d : ℕ} (L : Fin d → ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (σ : ℝ) (i : ℤ)
    (v : Fin d → ℤ) : lpBlockCommMult L φ σ i 0 v = 0 := by simp [lpBlockCommMult_def]

/-- Fourier-space inner product pairing for the Littlewood–Paley commutator
`⟨[Λ^σ Δ_i, f₁] f₂, f₃⟩_{H⁰}` on `PeriodicBoxSobolev L 0`. -/
def lpBlockCommInner {d : ℕ} (L : Fin d → ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (σ : ℝ) (i : ℤ)
    (f₁ f₂ f₃ : PeriodicBoxSobolev L 0) : ℂ :=
  (boxVol L : ℂ) * ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
    starRingEnd ℂ ((lpBlockCommMult L φ σ i p.1 p.2 : ℂ) * f₁.coeff p.1 *
      f₂.coeff (p.2 - p.1)) * f₃.coeff p.2

theorem lpBlockCommInner_def {d : ℕ} (L : Fin d → ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (σ : ℝ) (i : ℤ)
    (f₁ f₂ f₃ : PeriodicBoxSobolev L 0) :
    lpBlockCommInner L φ σ i f₁ f₂ f₃ =
      (boxVol L : ℂ) * ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
        starRingEnd ℂ ((lpBlockCommMult L φ σ i p.1 p.2 : ℂ) * f₁.coeff p.1 *
          f₂.coeff (p.2 - p.1)) * f₃.coeff p.2 := by rfl

private theorem abs_fracLaplacianWeight_mul_lp_le {d : ℕ} (L : Fin d → ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (σ : ℝ) (i : ℤ) (w : Fin d → ℤ) :
    |fracLaplacianWeight L σ w * φ.littlewoodPaley i (freqVec L w)| ≤
      max (((2 : ℝ) ^ (i - 1) * φ.rIn) ^ σ) (((2 : ℝ) ^ i * φ.rOut) ^ σ) := by
  let M := max (((2 : ℝ) ^ (i - 1) * φ.rIn) ^ σ) (((2 : ℝ) ^ i * φ.rOut) ^ σ)
  have hM : 0 ≤ M := le_max_of_le_left (Real.rpow_nonneg
    (mul_nonneg (zpow_nonneg zero_le_two _) φ.rIn_pos.le) _)
  by_cases hw : w = 0
  · subst hw; rw [fracLaplacianWeight_zero, MulZeroClass.zero_mul, abs_zero]; exact hM
  · by_cases hlp : φ.littlewoodPaley i (freqVec L w) = 0
    · rw [hlp, MulZeroClass.mul_zero, abs_zero]; exact hM
    · have hlo : (2 : ℝ) ^ (i - 1) * φ.rIn ≤ ‖freqVec L w‖ :=
        le_of_not_gt fun hlt ↦ hlp (φ.littlewoodPaley_eq_zero_of_norm_le hlt.le)
      have hhi : ‖freqVec L w‖ ≤ (2 : ℝ) ^ i * φ.rOut :=
        le_of_not_gt fun hlt ↦ hlp (φ.littlewoodPaley_eq_zero_of_le_norm hlt.le)
      have hbd : fracLaplacianWeight L σ w ≤ M := by
        rw [fracLaplacianWeight_eq_norm_rpow L σ hw]
        rcases le_total 0 σ with hσ | hσ
        · exact (Real.rpow_le_rpow (norm_nonneg _) hhi hσ).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos
            (mul_pos (zpow_pos two_pos _) φ.rIn_pos) hlo hσ).trans (le_max_left _ _)
      rw [abs_mul, abs_of_nonneg (fracLaplacianWeight_nonneg L σ w)]
      exact (mul_le_of_le_one_right (fracLaplacianWeight_nonneg L σ w)
        (abs_littlewoodPaley_le_one_comm φ i (freqVec L w))).trans hbd

/-- `H⁰` operator compatibility for `lpBlockCommInner` via `convProdL2` and `lpBlockLift`, valid
for any `f₁ : PeriodicBoxSobolev L 0` with `ℓ¹` Fourier coefficients and arbitrary `σ : ℝ`. -/
theorem lpBlockCommInner_eq_inner_convProdL2 {d : ℕ} (L : Fin d → ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (σ : ℝ) (i : ℤ)
    (f₁ : PeriodicBoxSobolev L 0) (h1 : Summable fun u : Fin d → ℤ ↦ ‖f₁.coeff u‖)
    (f₂ f₃ : PeriodicBoxSobolev L 0) :
    lpBlockCommInner L φ σ i f₁ f₂ f₃ =
      ⟪fracLaplacianL2 L σ le_rfl (lpBlockLift L 0 σ φ i (convProdL2 L f₁ h1 f₂)) -
          convProdL2 L f₁ h1 (fracLaplacianL2 L σ le_rfl (lpBlockLift L 0 σ φ i f₂)), f₃⟫_ℂ := by
  let M := max (((2 : ℝ) ^ (i - 1) * φ.rIn) ^ σ) (((2 : ℝ) ^ i * φ.rOut) ^ σ)
  let m : (Fin d → ℤ) → ℂ := fun w ↦
    ((fracLaplacianWeight L σ w * φ.littlewoodPaley i (freqVec L w) : ℝ) : ℂ)
  have h1_l1 : ∑' u : Fin d → ℤ, ‖f₁.coeff u‖ₑ < ⊤ := by
    rw [show (∑' u, ‖f₁.coeff u‖ₑ) = ENNReal.ofReal (∑' u, ‖f₁.coeff u‖) from by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) h1]
      exact tsum_congr fun u ↦ (ofReal_norm _).symm]
    exact ENNReal.ofReal_lt_top
  have h2_l2 : ∑' w : Fin d → ℤ, ‖f₂.coeff w‖ₑ ^ 2 < ⊤ := by
    simpa only [sobolevWeight_zero_left, ENNReal.ofReal_one, one_mul] using
      tsum_enorm_sobolevWeight_mul_lt_top (le_refl (0 : ℝ)) f₂
  have h3_l2 : ∑' v : Fin d → ℤ, ‖f₃.coeff v‖ₑ ^ 2 < ⊤ := by
    simpa only [sobolevWeight_zero_left, ENNReal.ofReal_one, one_mul] using
      tsum_enorm_sobolevWeight_mul_lt_top (le_refl (0 : ℝ)) f₃
  have hA : ∑' u : Fin d → ℤ, ENNReal.ofReal M * ‖f₁.coeff u‖ₑ < ⊤ := by
    rw [ENNReal.tsum_mul_left]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1_l1
  have hbd (w : Fin d → ℤ) : ‖m w‖ₑ ≤ ENNReal.ofReal M := by
    rw [enorm_ofReal_eq]
    exact ENNReal.ofReal_le_ofReal (abs_fracLaplacianWeight_mul_lp_le L φ σ i w)
  rw [lpBlockCommInner_def, show (∑' p : (Fin d → ℤ) × (Fin d → ℤ),
      starRingEnd ℂ ((lpBlockCommMult L φ σ i p.1 p.2 : ℂ) * f₁.coeff p.1 *
        f₂.coeff (p.2 - p.1)) * f₃.coeff p.2) =
      ∑' p, starRingEnd ℂ ((m p.2 - m (p.2 - p.1)) * f₁.coeff p.1 * f₂.coeff (p.2 - p.1)) *
        f₃.coeff p.2 from tsum_congr fun p ↦ by
          rw [lpBlockCommMult_def]; dsimp only [m]; push_cast; rfl]
  refine fourier_comm_inner_eq L m f₁ f₂ f₃ _ h1 (fun v ↦ ?_) (fun v ↦ ?_)
    (summable_of_enorm_conv_l1_l2 hA h2_l2 h3_l2 fun p ↦ by
      rw [eNorm_mul, enorm_conj_eq, eNorm_mul, eNorm_mul]; gcongr; exact hbd p.2)
    (summable_of_enorm_conv_l1_l2 hA h2_l2 h3_l2 fun p ↦ by
      rw [eNorm_mul, enorm_conj_eq, eNorm_mul, eNorm_mul]; gcongr; exact hbd (p.2 - p.1))
  · rw [sub_coeff, fracLaplacianL2_coeff, lpBlockLift_coeff, lpBlock_coeff, convProdL2_coeff,
      convProdL2_coeff, coeffConv_apply, coeffConv_apply]
    simp_rw [fracLaplacianL2_coeff, lpBlockLift_coeff, lpBlock_coeff]
    dsimp only [m]; congr 1
    · push_cast; ring
    · exact tsum_congr fun u ↦ by push_cast; ring
  · refine (summable_coeff_mul_sub_of_l1 h1
      (fracLaplacianL2 L σ le_rfl (lpBlockLift L 0 σ φ i f₂)) v).congr fun u ↦ ?_
    simp only [fracLaplacianL2_coeff, lpBlockLift_coeff, lpBlock_coeff]; dsimp only [m]
    push_cast; ring

/-- Operator compatibility for `lpBlockCommInner` on `PeriodicBoxSobolev L r` (`r > d / 2`)
for arbitrary `σ : ℝ` via `mul` and `lpBlockLift`. -/
theorem lpBlockCommInner_eq_inner {d : ℕ} (L : Fin d → ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (σ : ℝ) (i : ℤ) {r : ℝ}
    (hr : (d : ℝ) / 2 < r) (f₁ f₂ : PeriodicBoxSobolev L r) (f₃ : PeriodicBoxSobolev L 0) :
    lpBlockCommInner L φ σ i (inclusion (nonneg_of_div_two_lt hr) f₁)
        (inclusion (nonneg_of_div_two_lt hr) f₂) f₃ =
      ⟪fracLaplacianL2 L σ le_rfl (lpBlockLift L r σ φ i (mul hr f₁ f₂)) -
          convProdL2 L (inclusion (nonneg_of_div_two_lt hr) f₁)
            (by simpa only [inclusion_coeff] using summable_norm_coeff hr f₁)
            (fracLaplacianL2 L σ le_rfl (lpBlockLift L r σ φ i f₂)), f₃⟫_ℂ := by
  have h0 := nonneg_of_div_two_lt hr
  rw [lpBlockCommInner_eq_inner_convProdL2 L φ σ i (inclusion h0 f₁)
    (by simpa only [inclusion_coeff] using summable_norm_coeff hr f₁) (inclusion h0 f₂) f₃]
  congr 2
  · ext k; simp [convProdL2_coeff, coeffConv_apply, mul_coeff]
  · ext k; simp [lpBlockLift_coeff, lpBlock_coeff]

/-- Operator compatibility for `lpBlockCommInner` without `lpBlockLift` when `σ ≤ r`. -/
theorem lpBlockCommInner_eq_inner_of_le {d : ℕ} (L : Fin d → ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) {σ r : ℝ} (hσ : σ ≤ r)
    (hr : (d : ℝ) / 2 < r) (i : ℤ) (f₁ f₂ : PeriodicBoxSobolev L r)
    (f₃ : PeriodicBoxSobolev L 0) :
    lpBlockCommInner L φ σ i (inclusion (nonneg_of_div_two_lt hr) f₁)
        (inclusion (nonneg_of_div_two_lt hr) f₂) f₃ =
      ⟪fracLaplacianL2 L σ hσ (lpBlock L r φ i (mul hr f₁ f₂)) -
          convProdL2 L (inclusion (nonneg_of_div_two_lt hr) f₁)
            (by simpa only [inclusion_coeff] using summable_norm_coeff hr f₁)
            (fracLaplacianL2 L σ hσ (lpBlock L r φ i f₂)), f₃⟫_ℂ := by
  rw [lpBlockCommInner_eq_inner L φ σ i hr f₁ f₂ f₃,
    fracLaplacianL2_lpBlockLift_eq L σ hσ φ i (mul hr f₁ f₂),
    fracLaplacianL2_lpBlockLift_eq L σ hσ φ i f₂]

/-- Pure Sobolev-algebra `mul` compatibility for `lpBlockCommInner` when `r > d / 2` and
`r - σ > d / 2` (`0 ≤ σ`). -/
theorem lpBlockCommInner_eq_inner_mul {d : ℕ} (L : Fin d → ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) {σ r : ℝ} (hσ0 : 0 ≤ σ)
    (hσr : (d : ℝ) / 2 < r - σ) (i : ℤ) (f₁ f₂ : PeriodicBoxSobolev L r)
    (f₃ : PeriodicBoxSobolev L 0) :
    let hr : (d : ℝ) / 2 < r := by linarith
    lpBlockCommInner L φ σ i (inclusion (nonneg_of_div_two_lt hr) f₁)
        (inclusion (nonneg_of_div_two_lt hr) f₂) f₃ =
      ⟪fracLaplacianL2 L σ (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity])
            (lpBlock L r φ i (mul hr f₁ f₂)) -
          inclusion (nonneg_of_div_two_lt hσr)
            (mul hσr (inclusion (by linarith : r - σ ≤ r) f₁)
              (fracLaplacian L r σ (lpBlock L r φ i f₂))), f₃⟫_ℂ := by
  intro hr
  rw [lpBlockCommInner_eq_inner_of_le L φ
    (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity]) hr i f₁ f₂ f₃]
  congr 2; ext k
  simp [convProdL2_coeff, coeffConv_apply, mul_coeff, inclusion_coeff, fracLaplacianL2_coeff,
    fracLaplacian_coeff]

/-- Zero-order specialization (`σ = 0`) of `lpBlockCommInner_eq_inner` with `convProdL2`. -/
theorem lpBlockCommInner_zero_eq_inner_convProdL2 {d : ℕ} (L : Fin d → ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (i : ℤ)
    (f₁ : PeriodicBoxSobolev L 0) (h1 : Summable fun u : Fin d → ℤ ↦ ‖f₁.coeff u‖)
    (f₂ f₃ : PeriodicBoxSobolev L 0) :
    lpBlockCommInner L φ 0 i f₁ f₂ f₃ =
      ⟪lpBlock L 0 φ i (convProdL2 L f₁ h1 f₂) -
          convProdL2 L f₁ h1 (lpBlock L 0 φ i f₂), f₃⟫_ℂ := by
  rw [lpBlockCommInner_eq_inner_convProdL2 L φ 0 i f₁ h1 f₂ f₃]
  simp only [lpBlockLift_same, fracLaplacianL2_zero_lpBlock, inclusion_refl]

/-- Zero-order specialization (`σ = 0`) of `lpBlockCommInner_eq_inner` on `Hʳ` (`r > d / 2`). -/
theorem lpBlockCommInner_zero_eq_inner {d : ℕ} (L : Fin d → ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (i : ℤ) {r : ℝ}
    (hr : (d : ℝ) / 2 < r) (f₁ f₂ : PeriodicBoxSobolev L r) (f₃ : PeriodicBoxSobolev L 0) :
    lpBlockCommInner L φ 0 i (inclusion (nonneg_of_div_two_lt hr) f₁)
        (inclusion (nonneg_of_div_two_lt hr) f₂) f₃ =
      ⟪inclusion (nonneg_of_div_two_lt hr) (lpBlock L r φ i (mul hr f₁ f₂)) -
          inclusion (nonneg_of_div_two_lt hr) (mul hr f₁ (lpBlock L r φ i f₂)), f₃⟫_ℂ := by
  rw [lpBlockCommInner_eq_inner_of_le L φ (nonneg_of_div_two_lt hr) hr i f₁ f₂ f₃]
  simp only [fracLaplacianL2_zero_lpBlock]
  congr 2; ext k; simp [convProdL2_coeff, coeffConv_apply, mul_coeff]

/-- Physical-space `mulByBounded` compatibility for `lpBlockCommInner`. -/
theorem lpBlockCommInner_eq_inner_mulByBounded {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ j, a j < b j)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (σ : ℝ) (i : ℤ) {r : ℝ}
    (hr : (d : ℝ) / 2 < r) (f₁ : PeriodicBoxSobolev (fun j ↦ b j - a j) r)
    (hm : AEStronglyMeasurable (eval a b f₁) (volume.restrict (boxDomain a b)))
    (hb : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (boxDomain a b), ‖eval a b f₁ x‖ ≤ M)
    (f₂ f₃ : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) :
    lpBlockCommInner (fun j ↦ b j - a j) φ σ i
        (inclusion (nonneg_of_div_two_lt hr) f₁) f₂ f₃ =
      ⟪fracLaplacianL2 (fun j ↦ b j - a j) σ le_rfl
            (lpBlockLift (fun j ↦ b j - a j) 0 σ φ i
              (mulByBounded a b hab (eval a b f₁) hm hb f₂)) -
          mulByBounded a b hab (eval a b f₁) hm hb
            (fracLaplacianL2 (fun j ↦ b j - a j) σ le_rfl
              (lpBlockLift (fun j ↦ b j - a j) 0 σ φ i f₂)), f₃⟫_ℂ := by
  rw [lpBlockCommInner_eq_inner_convProdL2 _ φ σ i _
      (by simpa only [inclusion_coeff] using summable_norm_coeff hr f₁) f₂ f₃,
    mulByBounded_eval_eq_convProdL2 a b hab hr, mulByBounded_eval_eq_convProdL2 a b hab hr]

/-- Compatibility between `lpBlockCommInner` and the 2D skew-gradient advection commutator
`⟨Λ^σ Δ_i (∇⊥ψ · ∇θ) - ∇⊥ψ · ∇(Λ^σ Δ_i θ), f₃⟩₀` for `ψ, θ ∈ Hʳ` (`2 < r`). -/
theorem inner_lpBlock_perpGradAdvect_sub_eq (L : Fin 2 → ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) (σ : ℝ) (i : ℤ) {r : ℝ}
    (hr : 2 < r) (ψ θ : PeriodicBoxSobolev L r) (f₃ : PeriodicBoxSobolev L 0) :
    let h0r : (0 : ℝ) ≤ r - 1 := by linarith
    let hrr : r - 1 + 1 ≤ r := by linarith
    let θ_blk := inclusion (by linarith [le_abs_self σ] : r ≤ r + |σ| - σ)
      (fracLaplacian L (r + |σ|) σ (lpBlockLift L r (r + |σ|) φ i θ))
    ⟪fracLaplacianL2 L σ le_rfl (lpBlockLift L (r - 1) σ φ i (perpGradAdvect L hr ψ θ)) -
        perpGradAdvectL2 L hr ψ θ_blk, f₃⟫_ℂ =
      lpBlockCommInner L φ σ i
          (inclusion h0r (partialDeriv L 0 (r - 1) (inclusion hrr ψ)))
          (inclusion h0r (partialDeriv L 1 (r - 1) (inclusion hrr θ))) f₃ -
        lpBlockCommInner L φ σ i
          (inclusion h0r (partialDeriv L 1 (r - 1) (inclusion hrr ψ)))
          (inclusion h0r (partialDeriv L 0 (r - 1) (inclusion hrr θ))) f₃ := by
  intro h0r hrr θ_blk
  have hr1 : ((2 : ℕ) : ℝ) / 2 < r - 1 := by norm_num; linarith
  rw [lpBlockCommInner_eq_inner L φ σ i hr1
      (partialDeriv L 0 (r - 1) (inclusion hrr ψ))
      (partialDeriv L 1 (r - 1) (inclusion hrr θ)) f₃,
    lpBlockCommInner_eq_inner L φ σ i hr1
      (partialDeriv L 1 (r - 1) (inclusion hrr ψ))
      (partialDeriv L 0 (r - 1) (inclusion hrr θ)) f₃,
    ← inner_sub_left]
  congr 1; ext k
  have hc (w : PeriodicBoxSobolev L (r - 1)) :
      (fracLaplacianL2 L σ le_rfl (lpBlockLift L (r - 1) σ φ i w)).coeff k =
        (fracLaplacianWeight L σ k : ℂ) * (φ.littlewoodPaley i (freqVec L k) : ℂ) *
          w.coeff k := by simp [_root_.mul_assoc]
  simp only [sub_coeff, hc, perpGradAdvect_def, perpGradAdvectL2_coeff, convProdL2_coeff,
    coeffConv_apply, mul_coeff, inclusion_coeff, partialDeriv_coeff, fracLaplacianL2_coeff,
    lpBlockLift_coeff, lpBlock_coeff, fracLaplacian_coeff, θ_blk]
  have ht (j₁ j₂ : Fin 2) :
      ∑' m : Fin 2 → ℤ, (Complex.I * (freq L m j₁ : ℂ) * ψ.coeff m) *
          (Complex.I * (freq L (k - m) j₂ : ℂ) *
            ((fracLaplacianWeight L σ (k - m) : ℂ) *
              ((φ.littlewoodPaley i (freqVec L (k - m)) : ℂ) * θ.coeff (k - m)))) =
        ∑' m : Fin 2 → ℤ, (Complex.I * (freq L m j₁ : ℂ) * ψ.coeff m) *
          ((fracLaplacianWeight L σ (k - m) : ℂ) *
            ((φ.littlewoodPaley i (freqVec L (k - m)) : ℂ) *
              (Complex.I * (freq L (k - m) j₂ : ℂ) * θ.coeff (k - m)))) :=
    tsum_congr fun m ↦ by ring
  rw [ht 0 1, ht 1 0]; ring

/-- Zero-order specialization (`σ = 0`) of `inner_lpBlock_perpGradAdvect_sub_eq`. -/
theorem inner_lpBlock_zero_perpGradAdvect_sub_eq (L : Fin 2 → ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) (i : ℤ) {r : ℝ} (hr : 2 < r)
    (ψ θ : PeriodicBoxSobolev L r) (f₃ : PeriodicBoxSobolev L 0) :
    let h0r : (0 : ℝ) ≤ r - 1 := by linarith
    let hrr : r - 1 + 1 ≤ r := by linarith
    ⟪inclusion h0r (lpBlock L (r - 1) φ i (perpGradAdvect L hr ψ θ)) -
        perpGradAdvectL2 L hr ψ (lpBlock L r φ i θ), f₃⟫_ℂ =
      lpBlockCommInner L φ 0 i
          (inclusion h0r (partialDeriv L 0 (r - 1) (inclusion hrr ψ)))
          (inclusion h0r (partialDeriv L 1 (r - 1) (inclusion hrr θ))) f₃ -
        lpBlockCommInner L φ 0 i
          (inclusion h0r (partialDeriv L 1 (r - 1) (inclusion hrr ψ)))
          (inclusion h0r (partialDeriv L 0 (r - 1) (inclusion hrr θ))) f₃ := by
  intro h0r hrr
  have h1 : inclusion h0r (lpBlock L (r - 1) φ i (perpGradAdvect L hr ψ θ)) =
      fracLaplacianL2 L 0 le_rfl (lpBlockLift L (r - 1) 0 φ i (perpGradAdvect L hr ψ θ)) := by
    ext k; simp only [inclusion_coeff, lpBlock_coeff, fracLaplacianL2_coeff, lpBlockLift_coeff,
      ← _root_.mul_assoc, ofReal_fracLaplacianWeight_zero_mul_lp]
  have h2 : perpGradAdvectL2 L hr ψ (lpBlock L r φ i θ) =
      perpGradAdvectL2 L hr ψ (inclusion (by linarith [le_abs_self (0 : ℝ)] : r ≤ r + |0| - 0)
        (fracLaplacian L (r + |0|) 0 (lpBlockLift L r (r + |0|) φ i θ))) := by
    ext k
    have hw (m : Fin 2 → ℤ) :
        (inclusion (by linarith [le_abs_self (0 : ℝ)] : r ≤ r + |0| - 0)
          (fracLaplacian L (r + |0|) 0 (lpBlockLift L r (r + |0|) φ i θ))).coeff m =
          (lpBlock L r φ i θ).coeff m := by
      simp only [inclusion_coeff, fracLaplacian_coeff, lpBlockLift_coeff, lpBlock_coeff,
        ← _root_.mul_assoc, ofReal_fracLaplacianWeight_zero_mul_lp]
    simp only [perpGradAdvectL2_coeff, perpGradAdvect_def, sub_coeff, mul_coeff,
      partialDeriv_coeff, inclusion_coeff, hw]
  rw [h1, h2]; exact inner_lpBlock_perpGradAdvect_sub_eq L φ 0 i hr ψ θ f₃

end CommutatorDefinitionsAndCompat

end PeriodicBox
